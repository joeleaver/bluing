//! The WASI preview 1 functions (`wasi_snapshot_preview1`) a script's
//! module imports, for running it on wasmi: DESIGN.md, "Hosts". A
//! script is a WASI command; this gives the functions Bluing's `std`
//! calls, and those rustc's `wasm32-wasip1` modules import (the oracle
//! runs those on the same host): `proc_exit`, `fd_write` to stdout and
//! stderr, and an empty environment. A module importing anything else
//! fails to instantiate, naming the import.

use std::io::Write;

use wasmi::errors::LinkerError;
use wasmi::{Caller, Extern, Linker};

/// The module WASI preview 1's functions are imported from.
pub const MODULE: &str = "wasi_snapshot_preview1";

/// WASI's error numbers (`errno`) these functions give.
mod errno {
    pub const SUCCESS: i32 = 0;
    pub const BADF: i32 = 8;
    pub const FAULT: i32 = 21;
    pub const IO: i32 = 29;
}

/// Where a stream the script writes goes.
pub enum Output {
    /// To this process's own stream.
    Inherit,
    /// Into memory, for the host to read.
    Capture(Vec<u8>),
}

impl Output {
    fn write(&mut self, bytes: &[u8], inherit: &mut dyn Write) -> std::io::Result<()> {
        match self {
            Output::Inherit => inherit.write_all(bytes).and_then(|()| inherit.flush()),
            Output::Capture(captured) => {
                captured.extend_from_slice(bytes);
                Ok(())
            }
        }
    }

    /// What was captured (nothing for an inherited stream).
    pub fn captured(&self) -> &[u8] {
        match self {
            Output::Inherit => &[],
            Output::Capture(captured) => captured,
        }
    }
}

/// The state a script's WASI functions use: its standard output and
/// error.
pub struct Wasi {
    pub stdout: Output,
    pub stderr: Output,
}

impl Wasi {
    /// Writing to this process's own streams.
    pub fn inherit() -> Wasi {
        Wasi {
            stdout: Output::Inherit,
            stderr: Output::Inherit,
        }
    }

    /// Capturing both streams.
    pub fn capture() -> Wasi {
        Wasi {
            stdout: Output::Capture(Vec::new()),
            stderr: Output::Capture(Vec::new()),
        }
    }
}

/// The exit status a run ended with by `proc_exit`, if it did: `error`
/// is what calling into the module gave.
pub fn exit_status(error: &wasmi::Error) -> Option<i32> {
    error.i32_exit_status()
}

/// Defines the functions in `linker`, whose store's data `T` holds the
/// [`Wasi`] state `wasi` gives.
pub fn add_to_linker<T: 'static>(
    linker: &mut Linker<T>,
    wasi: fn(&mut T) -> &mut Wasi,
) -> Result<(), LinkerError> {
    linker.func_wrap(
        MODULE,
        "proc_exit",
        |rval: i32| -> Result<(), wasmi::Error> { Err(wasmi::Error::i32_exit(rval)) },
    )?;
    linker.func_wrap(
        MODULE,
        "fd_write",
        move |mut caller: Caller<'_, T>, fd: i32, iovs: i32, iovs_len: i32, nwritten: i32| {
            fd_write(&mut caller, wasi, fd, iovs, iovs_len, nwritten)
        },
    )?;
    linker.func_wrap(
        MODULE,
        "environ_sizes_get",
        |mut caller: Caller<'_, T>, count: i32, buf_size: i32| {
            // No variables, of no size.
            match write_u32s(&mut caller, &[(count, 0), (buf_size, 0)]) {
                Some(()) => errno::SUCCESS,
                None => errno::FAULT,
            }
        },
    )?;
    linker.func_wrap(MODULE, "environ_get", |_environ: i32, _buf: i32| {
        errno::SUCCESS
    })?;
    Ok(())
}

/// `fd_write`: writes the buffers of `iovs_len` `ciovec`s at `iovs` to
/// stdout (1) or stderr (2), and their total length at `nwritten`.
fn fd_write<T>(
    caller: &mut Caller<'_, T>,
    wasi: fn(&mut T) -> &mut Wasi,
    fd: i32,
    iovs: i32,
    iovs_len: i32,
    nwritten: i32,
) -> i32 {
    if fd != 1 && fd != 2 {
        return errno::BADF;
    }
    let Some(bytes) = gather(caller, iovs, iovs_len) else {
        return errno::FAULT;
    };
    let state = wasi(caller.data_mut());
    let written = if fd == 1 {
        state.stdout.write(&bytes, &mut std::io::stdout())
    } else {
        state.stderr.write(&bytes, &mut std::io::stderr())
    };
    if written.is_err() {
        return errno::IO;
    }
    match write_u32s(caller, &[(nwritten, bytes.len() as u32)]) {
        Some(()) => errno::SUCCESS,
        None => errno::FAULT,
    }
}

/// The bytes of `count` `ciovec`s (a pointer and a length, each a
/// little-endian `u32`) at `iovs` in the caller's memory, one after the
/// other; `None` if any is out of bounds.
fn gather<T>(caller: &mut Caller<'_, T>, iovs: i32, count: i32) -> Option<Vec<u8>> {
    let memory = memory(caller)?;
    let data = memory.data(&*caller);
    let mut bytes = Vec::new();
    for index in 0..count as u32 as usize {
        let at = (iovs as u32 as usize).checked_add(index.checked_mul(8)?)?;
        let buf = read_u32(data, at)? as usize;
        let len = read_u32(data, at.checked_add(4)?)? as usize;
        bytes.extend_from_slice(data.get(buf..buf.checked_add(len)?)?);
    }
    Some(bytes)
}

/// Writes each `(pointer, value)` to the caller's memory, little-endian;
/// `None` if one is out of bounds.
fn write_u32s<T>(caller: &mut Caller<'_, T>, values: &[(i32, u32)]) -> Option<()> {
    let memory = memory(caller)?;
    let data = memory.data_mut(&mut *caller);
    for &(at, value) in values {
        let at = at as u32 as usize;
        data.get_mut(at..at.checked_add(4)?)?
            .copy_from_slice(&value.to_le_bytes());
    }
    Some(())
}

fn read_u32(data: &[u8], at: usize) -> Option<u32> {
    let bytes = data.get(at..at.checked_add(4)?)?;
    Some(u32::from_le_bytes(bytes.try_into().ok()?))
}

/// The memory a command exports, which WASI's pointers point into.
fn memory<T>(caller: &Caller<'_, T>) -> Option<wasmi::Memory> {
    match caller.get_export("memory")? {
        Extern::Memory(memory) => Some(memory),
        _ => None,
    }
}
