//! Small helpers on bits.

/// The bits of an integer of `size` bytes.
pub fn mask(size: u64) -> u128 {
    if size >= 16 {
        u128::MAX
    } else {
        (1u128 << (size * 8)) - 1
    }
}

/// `bits`, an integer of `size` bytes, sign-extended.
pub fn sign_extend(bits: u128, size: u64) -> i128 {
    bluing_ty::layout::abi::sign_extend(bits, size)
}
