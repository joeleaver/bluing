//! The bytes of the binary format: LEB128 integers, names, sections.

/// Bytes being written.
#[derive(Default)]
pub struct Sink {
    pub bytes: Vec<u8>,
}

impl Sink {
    pub fn push(&mut self, byte: u8) {
        self.bytes.push(byte);
    }

    pub fn extend(&mut self, bytes: &[u8]) {
        self.bytes.extend_from_slice(bytes);
    }

    /// A name: its length, then its UTF-8 bytes.
    pub fn name(&mut self, name: &str) {
        uleb(self, name.len() as u64);
        self.extend(name.as_bytes());
    }

    /// A section: its id, its size, then its contents.
    pub fn section(&mut self, id: u8, contents: &Sink) {
        self.push(id);
        uleb(self, contents.bytes.len() as u64);
        self.extend(&contents.bytes);
    }
}

/// An unsigned LEB128 integer.
pub fn uleb(sink: &mut Sink, mut value: u64) {
    loop {
        let byte = (value & 0x7F) as u8;
        value >>= 7;
        if value == 0 {
            sink.push(byte);
            return;
        }
        sink.push(byte | 0x80);
    }
}

/// A signed LEB128 integer.
pub fn sleb(sink: &mut Sink, mut value: i64) {
    loop {
        let byte = (value & 0x7F) as u8;
        value >>= 7;
        let done = (value == 0 && byte & 0x40 == 0) || (value == -1 && byte & 0x40 != 0);
        if done {
            sink.push(byte);
            return;
        }
        sink.push(byte | 0x80);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn u(value: u64) -> Vec<u8> {
        let mut sink = Sink::default();
        uleb(&mut sink, value);
        sink.bytes
    }

    fn s(value: i64) -> Vec<u8> {
        let mut sink = Sink::default();
        sleb(&mut sink, value);
        sink.bytes
    }

    #[test]
    fn leb128_is_the_specs() {
        assert_eq!(u(0), [0x00]);
        assert_eq!(u(127), [0x7F]);
        assert_eq!(u(128), [0x80, 0x01]);
        assert_eq!(u(624485), [0xE5, 0x8E, 0x26]);
        assert_eq!(s(0), [0x00]);
        assert_eq!(s(-1), [0x7F]);
        assert_eq!(s(63), [0x3F]);
        assert_eq!(s(64), [0xC0, 0x00]);
        assert_eq!(s(-64), [0x40]);
        assert_eq!(s(-65), [0xBF, 0x7F]);
        assert_eq!(s(-123456), [0xC0, 0xBB, 0x78]);
        assert_eq!(s(i64::MIN).len(), 10);
    }
}
