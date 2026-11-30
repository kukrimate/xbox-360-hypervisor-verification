//! P-code operations as inline Dafny bv64 expressions (same meaning as lib/Pcode.dfy; the table of
//! inline_ops.py). Arguments are rendered expressions; sizes are in bytes.

pub fn mask(sz: u64) -> u64 {
    if sz >= 8 { u64::MAX } else { (1u64 << (8 * sz)) - 1 }
}
fn m(sz: u64) -> String {
    format!("0x{:x}", mask(sz))
}
pub fn konst(v: u64) -> String {
    format!("(0x{v:x} as bv64)")
}
pub fn trunc(sz: u64, a: &str) -> String {
    if sz >= 8 {
        return a.to_string();
    }
    format!("(({a}) & {})", m(sz))
}
/// + - * & | ^
pub fn bin(op: &str, sz: u64, a: &str, b: &str) -> String {
    if sz >= 8 {
        return format!("(({a}) {op} ({b}))");
    }
    format!("((({a}) {op} ({b})) & {})", m(sz))
}
pub fn div(sz: u64, a: &str, b: &str) -> String {
    format!("((({a}) & {M}) / (({b}) & {M}))", M = m(sz))
}
pub fn negate(sz: u64, a: &str) -> String {
    format!("((!({a})) & {})", m(sz))
}
pub fn twocomp(sz: u64, a: &str) -> String {
    format!("((0 - ({a})) & {})", m(sz))
}
/// == != <
pub fn cmp(op: &str, sz: u64, a: &str, b: &str) -> String {
    if sz >= 8 {
        return format!("(if ({a}) {op} ({b}) then 1 as bv64 else 0)");
    }
    format!("(if (({a}) & {M}) {op} (({b}) & {M}) then 1 as bv64 else 0)", M = m(sz))
}
pub fn sext(insz: u64, outsz: u64, a: &str) -> String {
    let sign = 1u64 << (8 * insz - 1);
    let hi = !mask(insz);
    format!(
        "(if ({a}) & 0x{sign:x} != 0 then ((({a}) & {mi}) | 0x{hi:x}) & {mo} else ({a}) & {mi} & {mo})",
        mi = m(insz),
        mo = m(outsz)
    )
}
pub fn sless(sz: u64, a: &str, b: &str) -> String {
    let f = |x: &str| format!("({} ^ 0x8000000000000000)", sext(sz, 8, x));
    format!("(if {} < {} then 1 as bv64 else 0)", f(a), f(b))
}
pub fn carry(sz: u64, a: &str, b: &str) -> String {
    if sz == 8 {
        format!("(if ({a}) + ({b}) < ({a}) then 1 as bv64 else 0)")
    } else {
        format!("(if ((({a}) & {M}) + (({b}) & {M})) >> {W} != 0 then 1 as bv64 else 0)", M = m(sz), W = 8 * sz)
    }
}
/// << >>
pub fn shift(op: &str, sz: u64, a: &str, n: &str) -> String {
    format!("(if ({n}) >= {W} then 0 else ((({a}) & {M}) {op} ({n})) & {M})", M = m(sz), W = 8 * sz)
}
pub fn sright(sz: u64, a: &str, n: &str) -> String {
    let x = sext(sz, 8, a);
    format!(
        "((if ({n}) >= 64 then (if {x} >> 63 == 1 then 0xffffffffffffffff else 0) else if {x} >> 63 == 1 then !((!{x}) >> ({n})) else {x} >> ({n})) & {})",
        m(sz)
    )
}
pub fn zext(insz: u64, outsz: u64, a: &str) -> String {
    format!("(({a}) & {})", m(insz.min(outsz)))
}
pub fn subpiece(insz: u64, c: u64, outsz: u64, a: &str) -> String {
    format!("(((({a}) & {}) >> {}) & {})", m(insz), 8 * c, m(outsz))
}
pub fn bool_negate(a: &str) -> String {
    format!("((({a}) ^ 1) & 0xff)")
}
/// & |
pub fn bool_bin(op: &str, a: &str, b: &str) -> String {
    format!("((({a}) {op} ({b})) & 0xff)")
}
/// read sz bytes at bit shift sh of a register
pub fn regrd(sh: u64, sz: u64, r: &str) -> String {
    format!("((({r}) >> {sh}) & {})", m(sz))
}
/// write sz bytes at bit shift sh of a register of rsz bytes
pub fn regwr(rsz: u64, sh: u64, sz: u64, r: &str, v: &str) -> String {
    let keep = mask(rsz) & !((mask(sz) as u128) << sh) as u64;
    format!("((({r}) & 0x{keep:x}) | ((({v}) & {}) << {sh}))", m(sz))
}
