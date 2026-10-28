//! Constants, as rustc prints them in MIR.

use bluing_ty::layout::{int_bits, uint_bits};
use bluing_ty::ty::{Const, FloatTy, IntTy, TyKind, UintTy};

use super::Printer;
use bluing_hir::body::BodyOwner;

use crate::check_consts::owner_name;
use crate::mir::{ConstDef, Constant, ConstantValue};

impl Printer<'_, '_> {
    pub(super) fn constant(&mut self, constant: &Constant) -> String {
        let kind = self.cx.interner.kind(constant.ty).clone();
        if let TyKind::FnDef(callable, substs) = kind {
            return self.callable_path(callable, substs);
        }
        let value = match &constant.value {
            ConstantValue::Scalar(bits) => scalar(*bits, &kind),
            ConstantValue::ZeroSized if self.cx.interner.is_unit(constant.ty) => "()".to_owned(),
            ConstantValue::ZeroSized => format!("ZeroSized: {}", self.ty(constant.ty)),
            ConstantValue::Str(s) => format!("{s:?}"),
            ConstantValue::ByteStr(bytes) => format!(
                "b\"{}\"",
                bytes.escape_ascii().to_string().replace('"', "\\\"")
            ),
            // rustc prints no arguments of an anonymous constant.
            ConstantValue::Unevaluated {
                def: ConstDef::Anon(id),
                ..
            } => owner_name(self.cx, BodyOwner::AnonConst(*id)),
            ConstantValue::Unevaluated {
                def: ConstDef::Item(id),
                substs,
            } => {
                let c = &self.cx.hir.consts[*id];
                let name = c
                    .name
                    .as_ref()
                    .map_or("_".to_owned(), |name| name.to_string());
                let prefix = self.container_prefix(c.container, *substs);
                format!("{prefix}{name}")
            }
            ConstantValue::Ty(Const::Value(value)) => scalar(*value, &kind),
            ConstantValue::Ty(Const::Param(index)) => self
                .generics
                .and_then(|g| g.name(*index))
                .map_or_else(|| format!("#{}", index.0), |name| name.to_string()),
            ConstantValue::Ty(other) => format!("{other:?}"),
            ConstantValue::StaticRef(id) => {
                format!("{{static {}}}", self.cx.hir.statics[*id].name)
            }
            ConstantValue::Promoted {
                owner,
                index,
                substs,
            } => format!(
                "{}::promoted[{}]",
                self.owner_path(*owner, *substs),
                index.0
            ),
        };
        format!("const {value}")
    }
}

/// A scalar constant of type `kind`, as rustc prints it.
fn scalar(bits: u128, kind: &TyKind) -> String {
    match kind {
        TyKind::Bool => (bits != 0).to_string(),
        TyKind::Char => format!("{:?}", char::from_u32(bits as u32).unwrap_or('\u{fffd}')),
        TyKind::Float(FloatTy::F32) => format!("{}f32", f32::from_bits(bits as u32)),
        TyKind::Float(FloatTy::F64) => format!("{}f64", f64::from_bits(bits as u64)),
        TyKind::Int(int) => {
            let width = int_bits(*int);
            let name = int_name(*int);
            let value = sign_extend(bits, width);
            let max = i128::MAX >> (128 - width);
            if value == max {
                format!("{name}::MAX")
            } else if value == -max - 1 {
                format!("{name}::MIN")
            } else {
                format!("{value}_{name}")
            }
        }
        TyKind::Uint(uint) => {
            let width = uint_bits(*uint);
            let name = uint_name(*uint);
            let max = if width == 128 {
                u128::MAX
            } else {
                (1 << width) - 1
            };
            if bits == max {
                format!("{name}::MAX")
            } else {
                format!("{bits}_{name}")
            }
        }
        other => format!("{bits:#x}: {other:?}"),
    }
}

fn sign_extend(bits: u128, width: u32) -> i128 {
    let shift = 128 - width;
    ((bits << shift) as i128) >> shift
}

fn int_name(int: IntTy) -> &'static str {
    match int {
        IntTy::I8 => "i8",
        IntTy::I16 => "i16",
        IntTy::I32 => "i32",
        IntTy::I64 => "i64",
        IntTy::I128 => "i128",
        IntTy::Isize => "isize",
    }
}

fn uint_name(uint: UintTy) -> &'static str {
    match uint {
        UintTy::U8 => "u8",
        UintTy::U16 => "u16",
        UintTy::U32 => "u32",
        UintTy::U64 => "u64",
        UintTy::U128 => "u128",
        UintTy::Usize => "usize",
    }
}
