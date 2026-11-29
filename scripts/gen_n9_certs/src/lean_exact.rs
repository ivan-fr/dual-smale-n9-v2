//! 100% bit-exact mirror of `DualSmale9/PureKernel.lean` using `num-bigint`.
//! Every single `Int.ediv`, `Nat.div`, `cdiv`, `cdivNat`, `isqrtU`, `schurCohnI*`,
//! `checkBounds5`, `checkCircle5`, `checkCircleGen`, `buildP1_9`, `buildP2_9`,
//! `buildQ3Pure_9`, `checkTwoVarLeaf9`, `checkTwoVarLeafQ3`, and Stage 1d/DC/1c
//! leaf checker matches Lean 4.36.0's C++ kernel bit-for-bit.

use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive, Zero};

pub const S_I: i128 = 1_048_576;
pub const CPLUS_XMY_I: i128 = 655_360;

#[inline]
pub fn bi(x: i128) -> BigInt { BigInt::from(x) }
#[inline]
pub fn bu(x: u128) -> BigUint { BigUint::from(x) }

/// Exact Lean 4 `Int.ediv` (Euclidean division: for `b > 0`, `a / b = floor(a / b)`).
#[inline]
pub fn lean_ediv(a: &BigInt, b: &BigInt) -> BigInt {
    let (q, r) = a.div_rem(b);
    if r.is_negative() {
        if b.is_positive() { q - 1 } else { q + 1 }
    } else {
        q
    }
}

/// Exact Lean 4 `cdiv (a b : Int) := (a + b - 1) / b` (with `Int.ediv`!).
#[inline]
pub fn cdiv_i(a: &BigInt, b: &BigInt) -> BigInt {
    lean_ediv(&(a + b - 1), b)
}

/// Exact Lean 4 `cdivNat (a b : Nat) := (a + b - 1) / b` (monus if `a + b < 1`).
#[inline]
pub fn cdiv_u(a: &BigUint, b: &BigUint) -> BigUint {
    let s = a + b;
    if s.is_zero() { BigUint::zero() } else { (s - 1u32) / b }
}

/// Exact Lean 4 `newtonStep (n x : Nat) := (x + n / x) / 2 + 1`.
#[inline]
fn newton_step(n: &BigUint, x: &BigUint) -> BigUint {
    let q = if x.is_zero() { BigUint::zero() } else { n / x };
    ((x + q) >> 1) + 1u32
}

/// Exact Lean 4 `isqrtU (a b : Nat) : Nat`.
pub fn isqrt_u(a: &BigUint, b: &BigUint) -> BigUint {
    let x0 = a + b;
    if x0.is_zero() { return BigUint::from(1u32); }
    let n = a * a + b * b;
    let x1 = newton_step(&n, &x0);
    let x2 = newton_step(&n, &x1);
    newton_step(&n, &x2)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GI {
    pub re: BigInt,
    pub im: BigInt,
}

impl GI {
    pub fn new(re: BigInt, im: BigInt) -> Self { Self { re, im } }
    pub fn from_i128(re: i128, im: i128) -> Self { Self { re: bi(re), im: bi(im) } }
    pub fn zero() -> Self { Self { re: BigInt::zero(), im: BigInt::zero() } }
    pub fn add(&self, o: &GI) -> GI { GI::new(&self.re + &o.re, &self.im + &o.im) }
    pub fn sub(&self, o: &GI) -> GI { GI::new(&self.re - &o.re, &self.im - &o.im) }
    pub fn mul(&self, o: &GI) -> GI {
        GI::new(&self.re * &o.re - &self.im * &o.im, &self.re * &o.im + &self.im * &o.re)
    }
    pub fn conj(&self) -> GI { GI::new(self.re.clone(), -&self.im) }
    pub fn scale(&self, k: &BigInt) -> GI { GI::new(k * &self.re, k * &self.im) }
    pub fn norm_sq(&self) -> BigInt { &self.re * &self.re + &self.im * &self.im }
    pub fn norm_sq_nat(&self) -> BigUint {
        let ra = self.re.magnitude();
        let ia = self.im.magnitude();
        ra * ra + ia * ia
    }
    pub fn l1_nat(&self) -> BigUint { self.re.magnitude() + self.im.magnitude() }
}

pub fn norm_upper(re: &BigInt, im: &BigInt) -> BigInt {
    if re.is_zero() && im.is_zero() {
        BigInt::zero()
    } else {
        BigInt::from(isqrt_u(re.magnitude(), im.magnitude()))
    }
}

pub fn norm_upper_checked(g: &GI) -> (bool, BigInt) {
    let n = norm_upper(&g.re, &g.im);
    let ok = !n.is_negative() && (&n * &n >= g.norm_sq());
    (ok, n)
}

pub fn schur_cohn4(c0: &GI, c1: &GI, c2: &GI, c3: &GI, c4: &GI) -> bool {
    if c0.norm_sq_nat() <= c4.norm_sq_nat() { return false; }
    let a0 = c0.conj();
    let b0 = a0.mul(c0).sub(&c4.mul(&c4.conj()));
    let b1 = a0.mul(c1).sub(&c4.mul(&c3.conj()));
    let b2 = a0.mul(c2).sub(&c4.mul(&c2.conj()));
    let b3 = a0.mul(c3).sub(&c4.mul(&c1.conj()));
    if b0.norm_sq_nat() <= b3.norm_sq_nat() { return false; }
    let b0c = b0.conj();
    let d0 = b0c.mul(&b0).sub(&b3.mul(&b3.conj()));
    let d1 = b0c.mul(&b1).sub(&b3.mul(&b2.conj()));
    let d2 = b0c.mul(&b2).sub(&b3.mul(&b1.conj()));
    if d0.norm_sq_nat() <= d2.norm_sq_nat() { return false; }
    let d0c = d0.conj();
    let e0 = d0c.mul(&d0).sub(&d2.mul(&d2.conj()));
    let e1 = d0c.mul(&d1).sub(&d2.mul(&d1.conj()));
    e0.norm_sq_nat() > e1.norm_sq_nat()
}

pub fn schur_cohn5(c: &[GI; 6]) -> bool {
    if c[0].norm_sq_nat() <= c[5].norm_sq_nat() { return false; }
    let a0 = c[0].conj();
    let b0 = a0.mul(&c[0]).sub(&c[5].mul(&c[5].conj()));
    let b1 = a0.mul(&c[1]).sub(&c[5].mul(&c[4].conj()));
    let b2 = a0.mul(&c[2]).sub(&c[5].mul(&c[3].conj()));
    let b3 = a0.mul(&c[3]).sub(&c[5].mul(&c[2].conj()));
    let b4 = a0.mul(&c[4]).sub(&c[5].mul(&c[1].conj()));
    schur_cohn4(&b0, &b1, &b2, &b3, &b4)
}

pub fn schur_cohn6(c: &[GI]) -> bool {
    if c[0].norm_sq_nat() <= c[6].norm_sq_nat() { return false; }
    let a0 = c[0].conj();
    let b = [
        a0.mul(&c[0]).sub(&c[6].mul(&c[6].conj())),
        a0.mul(&c[1]).sub(&c[6].mul(&c[5].conj())),
        a0.mul(&c[2]).sub(&c[6].mul(&c[4].conj())),
        a0.mul(&c[3]).sub(&c[6].mul(&c[3].conj())),
        a0.mul(&c[4]).sub(&c[6].mul(&c[2].conj())),
        a0.mul(&c[5]).sub(&c[6].mul(&c[1].conj())),
    ];
    schur_cohn5(&b)
}

pub fn schur_cohn_list(cc: &[GI]) -> bool {
    match cc.len() {
        6 => schur_cohn5(&[cc[0].clone(), cc[1].clone(), cc[2].clone(), cc[3].clone(), cc[4].clone(), cc[5].clone()]),
        7 => schur_cohn6(cc),
        _ => false,
    }
}

fn check_bounds5(
    p0r: &BigInt, p0i: &BigInt, d1r: &BigInt, d1i: &BigInt, d2r: &BigInt, d2i: &BigInt,
    g2r: &BigInt, g2i: &BigInt, g2d1r: &BigInt, g2d1i: &BigInt,
    g3r: &BigInt, g3i: &BigInt, g3d1r: &BigInt, g3d1i: &BigInt,
    cd: &BigUint, du: &BigUint, l3: &BigUint, l2_g2: &BigUint, l2_g3: &BigUint,
    hx2: &BigUint, hy2: &BigUint, r2_ub: &BigUint, hx3: &BigUint, hy3: &BigUint, r3_ub: &BigUint,
    rem_unif: &BigUint, target: &BigUint,
) -> (bool, bool) {
    let sn = bu(S_I as u128);
    let sn2 = &sn * &sn;
    let sn3 = &sn2 * &sn;
    let sn4 = &sn2 * &sn2;

    let p0ra = p0r.magnitude();
    let p0ia = p0i.magnitude();
    let p0ns = p0ra * p0ra + p0ia * p0ia;
    let r = isqrt_u(p0ra, p0ia);
    if r.is_zero() || p0ns > &r * &r { return (false, true); }

    let q2r = p0r * g2r + p0i * g2i;
    let q2i = p0r * g2i - p0i * g2r;
    let q3r = p0r * g3r + p0i * g3i;
    let q3i = p0r * g3i - p0i * g3r;
    let box_num = q2r.magnitude() * hx2 + q2i.magnitude() * hy2
                + q3r.magnitude() * hx3 + q3i.magnitude() * hy3;
    let base = &p0ns / &r;
    let need0 = (target + 1u32 + rem_unif) * cd;
    let ebox = cdiv_u(&box_num, &(&r * &sn));
    if base < &need0 + &ebox { return (false, true); }

    let z1r = p0r * d1r + p0i * d1i;
    let z1i = p0r * d1i - p0i * d1r;
    let z2r = p0r * d2r + p0i * d2i;
    let t1m = z1i.magnitude();
    let z12 = &z1r + &z2r;
    let t2m = if !z12.is_positive() { BigUint::zero() } else { z12.magnitude().clone() };
    let du2 = du * du;
    let du3 = &du2 * du;
    let du4 = &du2 * &du2;
    let e_r = cdiv_u(&(2u32 * &sn * (&box_num + t1m * du) + &t2m * &du2), &(2u32 * &r * &sn2));
    let e_s2 = cdiv_u(&(((g2d1r.magnitude() + g2d1i.magnitude()) * r2_ub
                       + (g3d1r.magnitude() + g3d1i.magnitude()) * r3_ub) * du), &sn2);
    let nd1 = d1r.magnitude() + d1i.magnitude();
    let nd2 = d2r.magnitude() + d2i.magnitude();
    let e_s3 = cdiv_u(&((3u32 * &nd2 + l3 * cd) * &du3
                      + 3u32 * (l2_g2 * r2_ub + l2_g3 * r3_ub) * cd * &du2), &(6u32 * &sn3));
    let e_s4 = cdiv_u(&((&nd1 + &nd2) * &du4), &(8u32 * &sn4));
    (need0 + e_r + e_s2 + e_s3 + e_s4 <= base, false)
}

fn check_arc_pt5(
    c: &[GI; 6], a: &[GI; 6], b: &[GI; 6],
    l3: &BigUint, l2_g2: &BigUint, l2_g3: &BigUint,
    hx2: &BigUint, hy2: &BigUint, r2_ub: &BigUint,
    hx3: &BigUint, hy3: &BigUint, r3_ub: &BigUint,
    rem_unif: &BigUint, target: &BigUint,
    neg_half: bool, p_neg: bool, p: u64, q: u64,
) -> (bool, bool) {
    let q2 = (q as u128) * (q as u128);
    let p2 = (p as u128) * (p as u128);
    let c_n = q2 + p2;
    let cv = bi(c_n as i128);
    let ur = if neg_half { -bi((q2 - p2) as i128) } else { bi((q2 - p2) as i128) };
    let ui = if neg_half != p_neg { -bi((2 * (p as u128) * (q as u128)) as i128) } else { bi((2 * (p as u128) * (q as u128)) as i128) };
    let pmin = if p == 0 { 0u128 } else { (p - 1) as u128 };
    let du = cdiv_u(&bu(2 * (q as u128) * (S_I as u128)), &bu(q2 + pmin * pmin));

    let t1r = &c[1].re * &ur - &c[1].im * &ui; let t1i = &c[1].re * &ui + &c[1].im * &ur;
    let p0r = &c[0].re * &cv + &t1r; let p0i = &c[0].im * &cv + &t1i;
    let d1r = t1r.clone(); let d1i = t1i.clone();
    let s1r = &a[1].re * &ur - &a[1].im * &ui; let s1i = &a[1].re * &ui + &a[1].im * &ur;
    let g2r = &a[0].re * &cv + &s1r; let g2i = &a[0].im * &cv + &s1i;
    let g2d1r = s1r.clone(); let g2d1i = s1i.clone();
    let r1r = &b[1].re * &ur - &b[1].im * &ui; let r1i = &b[1].re * &ui + &b[1].im * &ur;
    let g3r = &b[0].re * &cv + &r1r; let g3i = &b[0].im * &cv + &r1i;
    let g3d1r = r1r.clone(); let g3d1i = r1i.clone();

    let u2r = &ur * &ur - &ui * &ui; let u2i = 2 * &ur * &ui;
    let t2r = &c[2].re * &u2r - &c[2].im * &u2i; let t2i = &c[2].re * &u2i + &c[2].im * &u2r;
    let p0r = p0r * &cv + &t2r; let p0i = p0i * &cv + &t2i;
    let d1r = d1r * &cv + 2 * &t2r; let d1i = d1i * &cv + 2 * &t2i;
    let d2r = 2 * &t2r; let d2i = 2 * &t2i;
    let s2r = &a[2].re * &u2r - &a[2].im * &u2i; let s2i = &a[2].re * &u2i + &a[2].im * &u2r;
    let g2r = g2r * &cv + &s2r; let g2i = g2i * &cv + &s2i;
    let g2d1r = g2d1r * &cv + 2 * &s2r; let g2d1i = g2d1i * &cv + 2 * &s2i;
    let r2r = &b[2].re * &u2r - &b[2].im * &u2i; let r2i = &b[2].re * &u2i + &b[2].im * &u2r;
    let g3r = g3r * &cv + &r2r; let g3i = g3i * &cv + &r2i;
    let g3d1r = g3d1r * &cv + 2 * &r2r; let g3d1i = g3d1i * &cv + 2 * &r2i;

    let u3r = &u2r * &ur - &u2i * &ui; let u3i = &u2r * &ui + &u2i * &ur;
    let t3r = &c[3].re * &u3r - &c[3].im * &u3i; let t3i = &c[3].re * &u3i + &c[3].im * &u3r;
    let p0r = p0r * &cv + &t3r; let p0i = p0i * &cv + &t3i;
    let d1r = d1r * &cv + 3 * &t3r; let d1i = d1i * &cv + 3 * &t3i;
    let d2r = d2r * &cv + 6 * &t3r; let d2i = d2i * &cv + 6 * &t3i;
    let s3r = &a[3].re * &u3r - &a[3].im * &u3i; let s3i = &a[3].re * &u3i + &a[3].im * &u3r;
    let g2r = g2r * &cv + &s3r; let g2i = g2i * &cv + &s3i;
    let g2d1r = g2d1r * &cv + 3 * &s3r; let g2d1i = g2d1i * &cv + 3 * &s3i;
    let r3r = &b[3].re * &u3r - &b[3].im * &u3i; let r3i = &b[3].re * &u3i + &b[3].im * &u3r;
    let g3r = g3r * &cv + &r3r; let g3i = g3i * &cv + &r3i;
    let g3d1r = g3d1r * &cv + 3 * &r3r; let g3d1i = g3d1i * &cv + 3 * &r3i;

    let u4r = &u3r * &ur - &u3i * &ui; let u4i = &u3r * &ui + &u3i * &ur;
    let t4r = &c[4].re * &u4r - &c[4].im * &u4i; let t4i = &c[4].re * &u4i + &c[4].im * &u4r;
    let p0r = p0r * &cv + &t4r; let p0i = p0i * &cv + &t4i;
    let d1r = d1r * &cv + 4 * &t4r; let d1i = d1i * &cv + 4 * &t4i;
    let d2r = d2r * &cv + 12 * &t4r; let d2i = d2i * &cv + 12 * &t4i;
    let s4r = &a[4].re * &u4r - &a[4].im * &u4i; let s4i = &a[4].re * &u4i + &a[4].im * &u4r;
    let g2r = g2r * &cv + &s4r; let g2i = g2i * &cv + &s4i;
    let g2d1r = g2d1r * &cv + 4 * &s4r; let g2d1i = g2d1i * &cv + 4 * &s4i;
    let r4r = &b[4].re * &u4r - &b[4].im * &u4i; let r4i = &b[4].re * &u4i + &b[4].im * &u4r;
    let g3r = g3r * &cv + &r4r; let g3i = g3i * &cv + &r4i;
    let g3d1r = g3d1r * &cv + 4 * &r4r; let g3d1i = g3d1i * &cv + 4 * &r4i;

    let u5r = &u4r * &ur - &u4i * &ui; let u5i = &u4r * &ui + &u4i * &ur;
    let t5r = &c[5].re * &u5r - &c[5].im * &u5i; let t5i = &c[5].re * &u5i + &c[5].im * &u5r;
    let p0r = p0r * &cv + &t5r; let p0i = p0i * &cv + &t5i;
    let d1r = d1r * &cv + 5 * &t5r; let d1i = d1i * &cv + 5 * &t5i;
    let d2r = d2r * &cv + 20 * &t5r; let d2i = d2i * &cv + 20 * &t5i;
    let s5r = &a[5].re * &u5r - &a[5].im * &u5i; let s5i = &a[5].re * &u5i + &a[5].im * &u5r;
    let g2r = g2r * &cv + &s5r; let g2i = g2i * &cv + &s5i;
    let g2d1r = g2d1r * &cv + 5 * &s5r; let g2d1i = g2d1i * &cv + 5 * &s5i;
    let r5r = &b[5].re * &u5r - &b[5].im * &u5i; let r5i = &b[5].re * &u5i + &b[5].im * &u5r;
    let g3r = g3r * &cv + &r5r; let g3i = g3i * &cv + &r5i;
    let g3d1r = g3d1r * &cv + 5 * &r5r; let g3d1i = g3d1i * &cv + 5 * &r5i;

    let c_u = bu(c_n);
    let c2_u = &c_u * &c_u;
    let cd = &c2_u * &c2_u * &c_u;
    check_bounds5(
        &p0r, &p0i, &d1r, &d1i, &d2r, &d2i,
        &g2r, &g2i, &g2d1r, &g2d1i, &g3r, &g3i, &g3d1r, &g3d1i,
        &cd, &du, l3, l2_g2, l2_g3, hx2, hy2, r2_ub, hx3, hy3, r3_ub, rem_unif, target,
    )
}

/// Returns `Some(max_depth_used)` if arc passes within `max_fuel`, else `None`.
fn check_arc5_depth(
    c: &[GI; 6], a: &[GI; 6], b: &[GI; 6],
    l3: &BigUint, l2_g2: &BigUint, l2_g3: &BigUint,
    hx2: &BigUint, hy2: &BigUint, r2_ub: &BigUint,
    hx3: &BigUint, hy3: &BigUint, r3_ub: &BigUint,
    rem_unif: &BigUint, target: &BigUint,
    neg_half: bool, p_neg: bool, fuel: u32, p: u64, q: u64,
) -> Option<u32> {
    let (ok, abort) = check_arc_pt5(
        c, a, b, l3, l2_g2, l2_g3, hx2, hy2, r2_ub, hx3, hy3, r3_ub, rem_unif, target,
        neg_half, p_neg, p, q,
    );
    if ok { return Some(0); }
    if fuel == 0 || abort { return None; }
    let d1 = check_arc5_depth(
        c, a, b, l3, l2_g2, l2_g3, hx2, hy2, r2_ub, hx3, hy3, r3_ub, rem_unif, target,
        neg_half, p_neg, fuel - 1, 2 * p - 1, 2 * q,
    )?;
    let d2 = check_arc5_depth(
        c, a, b, l3, l2_g2, l2_g3, hx2, hy2, r2_ub, hx3, hy3, r3_ub, rem_unif, target,
        neg_half, p_neg, fuel - 1, 2 * p + 1, 2 * q,
    )?;
    Some(1 + d1.max(d2))
}

/// Exact bit-identical `checkCircle5`; returns `Some(min_fuel_needed)` on success!
pub fn check_circle5_exact(
    c: &[GI; 6], a: &[GI; 6], b: &[GI; 6],
    hx2: &BigUint, hy2: &BigUint, r2_ub: &BigUint,
    hx3: &BigUint, hy3: &BigUint, r3_ub: &BigUint,
    rem_unif: &BigUint, target: &BigUint, max_fuel: u32,
) -> Option<u32> {
    if !schur_cohn5(c) { return None; }
    let l3 = 6u32 * c[3].l1_nat() + 24u32 * c[4].l1_nat() + 60u32 * c[5].l1_nat();
    let l2_g2 = 2u32 * a[2].l1_nat() + 6u32 * a[3].l1_nat() + 12u32 * a[4].l1_nat() + 20u32 * a[5].l1_nat();
    let l2_g3 = 2u32 * b[2].l1_nat() + 6u32 * b[3].l1_nat() + 12u32 * b[4].l1_nat() + 20u32 * b[5].l1_nat();
    let mut best = 0u32;
    for &(nh, pn) in &[(false, false), (false, true), (true, false), (true, true)] {
        for &p in &[1u64, 3, 5, 7] {
            let d = check_arc5_depth(
                c, a, b, &l3, &l2_g2, &l2_g3, hx2, hy2, r2_ub, hx3, hy3, r3_ub, rem_unif, target,
                nh, pn, max_fuel, p, 8,
            )?;
            if d > best { best = d; }
        }
    }
    Some(best)
}

// ============================================================================
// GENERAL DEGREE 5/6/7 CHECKER (`checkCircleGen`)
// ============================================================================

fn eval_fused_gi(cc: &[GI], d2_cc: &[GI], u: &GI, cv: &BigInt) -> (GI, GI, GI, GI, GI, BigUint) {
    let c_n = cv.magnitude().clone();
    if cc.is_empty() {
        return (GI::zero(), GI::zero(), GI::zero(), GI::zero(), GI::zero(), bu(1));
    }
    let mut p0 = cc[0].clone();
    let mut ud1 = GI::zero();
    let mut u2d2 = GI::zero();
    let mut g2_0 = if d2_cc.is_empty() { GI::zero() } else { d2_cc[0].clone() };
    let mut g2_d1 = GI::zero();
    let mut upow = u.clone();
    let mut cd = bu(1);
    for k in 1..cc.len() {
        let term = cc[k].mul(&upow);
        p0 = p0.scale(cv).add(&term);
        ud1 = ud1.scale(cv).add(&term.scale(&bi(k as i128)));
        u2d2 = u2d2.scale(cv).add(&term.scale(&bi((k * (k - 1)) as i128)));
        if !d2_cc.is_empty() {
            let t2 = d2_cc[k].mul(&upow);
            g2_0 = g2_0.scale(cv).add(&t2);
            g2_d1 = g2_d1.scale(cv).add(&t2.scale(&bi(k as i128)));
        }
        cd = &cd * &c_n;
        if k + 1 < cc.len() {
            upow = upow.mul(u);
        }
    }
    (p0, ud1, u2d2, g2_0, g2_d1, cd)
}

fn compute_l3_gi(cc: &[GI]) -> BigUint {
    match cc.len() {
        6 => 6u32 * cc[3].l1_nat() + 24u32 * cc[4].l1_nat() + 60u32 * cc[5].l1_nat(),
        7 => 6u32 * cc[3].l1_nat() + 24u32 * cc[4].l1_nat() + 60u32 * cc[5].l1_nat() + 120u32 * cc[6].l1_nat(),
        8 => 6u32 * cc[3].l1_nat() + 24u32 * cc[4].l1_nat() + 60u32 * cc[5].l1_nat() + 120u32 * cc[6].l1_nat() + 210u32 * cc[7].l1_nat(),
        _ => BigUint::zero(),
    }
}

fn compute_l2_gi(d2: &[GI]) -> BigUint {
    match d2.len() {
        6 => 2u32 * d2[2].l1_nat() + 6u32 * d2[3].l1_nat() + 12u32 * d2[4].l1_nat() + 20u32 * d2[5].l1_nat(),
        7 => 2u32 * d2[2].l1_nat() + 6u32 * d2[3].l1_nat() + 12u32 * d2[4].l1_nat() + 20u32 * d2[5].l1_nat() + 30u32 * d2[6].l1_nat(),
        8 => 2u32 * d2[2].l1_nat() + 6u32 * d2[3].l1_nat() + 12u32 * d2[4].l1_nat() + 20u32 * d2[5].l1_nat() + 30u32 * d2[6].l1_nat() + 42u32 * d2[7].l1_nat(),
        _ => BigUint::zero(),
    }
}

fn check_gen_arc_pt(
    cc: &[GI], d2_cc: &[GI], l3: &BigUint, l2_g2: &BigUint,
    hx2: &BigUint, hy2: &BigUint, r2_ub: &BigUint, target: &BigUint,
    skip_near1: bool, disk_mode2: bool, neg_half: bool, p_neg: bool, p: u64, q: u64,
) -> (bool, bool) {
    let sn = bu(S_I as u128);
    let sn2 = &sn * &sn;
    let sn3 = &sn2 * &sn;
    let sn4 = &sn2 * &sn2;
    let q2 = (q as u128) * (q as u128);
    let p2 = (p as u128) * (p as u128);
    let c_n = q2 + p2;
    let c_u = bu(c_n);
    let cv = bi(c_n as i128);
    let ur = if neg_half { -bi((q2 - p2) as i128) } else { bi((q2 - p2) as i128) };
    let ui = if neg_half != p_neg { -bi((2 * (p as u128) * (q as u128)) as i128) } else { bi((2 * (p as u128) * (q as u128)) as i128) };
    let pmin = if p == 0 { 0u128 } else { (p - 1) as u128 };
    let du = cdiv_u(&bu(2 * (q as u128) * (S_I as u128)), &bu(q2 + pmin * pmin));

    let u1_re = (&ur - &cv).magnitude().clone();
    let u1_im = ui.magnitude().clone();
    let u1_nu = if skip_near1 { isqrt_u(&u1_re, &u1_im) } else { BigUint::zero() };
    if skip_near1 && (&u1_re * &u1_re + &u1_im * &u1_im <= &u1_nu * &u1_nu)
       && (5u32 * (&u1_nu * &sn + &du * &c_u) <= &sn * &c_u) {
        return (true, false);
    }
    let overlaps = skip_near1 && (5u32 * &u1_nu * &sn <= &sn * &c_u + 5u32 * &du * &c_u);
    let (p0, ud1, u2d2, g2_0, g2_d1, cd) = eval_fused_gi(cc, d2_cc, &GI::new(ur, ui), &cv);
    let p0ra = p0.re.magnitude();
    let p0ia = p0.im.magnitude();
    let p0ns = p0ra * p0ra + p0ia * p0ia;
    let r = isqrt_u(p0ra, p0ia);
    if r.is_zero() || p0ns > &r * &r || cd.is_zero() { return (false, !overlaps); }
    let p0c = p0.conj();
    let (ok_ng2, ebox2) = if d2_cc.is_empty() {
        (true, BigUint::zero())
    } else if disk_mode2 {
        let ng2 = isqrt_u(g2_0.re.magnitude(), g2_0.im.magnitude());
        (g2_0.norm_sq_nat() <= &ng2 * &ng2, cdiv_u(&(&ng2 * r2_ub), &sn))
    } else {
        let q2p = p0c.mul(&g2_0);
        (true, cdiv_u(&(q2p.re.magnitude() * hx2 + q2p.im.magnitude() * hy2), &(&r * &sn)))
    };
    if !ok_ng2 { return (false, !overlaps); }
    let base = &p0ns / &r;
    let need = (target + 1u32) * &cd + &ebox2;
    if base < need { return (false, !overlaps); }
    let z1 = p0c.mul(&ud1);
    let z2 = p0c.mul(&u2d2);
    let t1 = z1.im.magnitude();
    let z12 = &z1.re + &z2.re;
    let t2 = if !z12.is_positive() { BigUint::zero() } else { z12.magnitude().clone() };
    let du2 = &du * &du;
    let du3 = &du2 * &du;
    let du4 = &du2 * &du2;
    let e_r = cdiv_u(&(2u32 * &sn * (t1 * &du) + &t2 * &du2), &(2u32 * &r * &sn2));
    let nd1 = ud1.l1_nat();
    let nd2 = u2d2.l1_nat();
    let e_s3 = cdiv_u(&((3u32 * &nd2 + l3 * &cd) * &du3), &(6u32 * &sn3));
    let e_s4 = cdiv_u(&((&nd1 + &nd2) * &du4), &(8u32 * &sn4));
    let ec2 = if d2_cc.is_empty() {
        BigUint::zero()
    } else {
        cdiv_u(&(g2_d1.l1_nat() * r2_ub * &du), &sn2)
            + cdiv_u(&(l2_g2 * &cd * r2_ub * &du2), &(2u32 * &sn3))
    };
    (need + e_r + e_s3 + e_s4 + ec2 <= base, false)
}

fn check_gen_arc_depth(
    cc: &[GI], d2_cc: &[GI], l3: &BigUint, l2_g2: &BigUint,
    hx2: &BigUint, hy2: &BigUint, r2_ub: &BigUint, target: &BigUint,
    skip_near1: bool, disk_mode2: bool, neg_half: bool, p_neg: bool, fuel: u32, p: u64, q: u64,
) -> Option<u32> {
    let (ok, abort) = check_gen_arc_pt(
        cc, d2_cc, l3, l2_g2, hx2, hy2, r2_ub, target, skip_near1, disk_mode2, neg_half, p_neg, p, q,
    );
    if ok { return Some(0); }
    if fuel == 0 || abort { return None; }
    let d1 = check_gen_arc_depth(
        cc, d2_cc, l3, l2_g2, hx2, hy2, r2_ub, target, skip_near1, disk_mode2, neg_half, p_neg, fuel - 1, 2 * p - 1, 2 * q,
    )?;
    let d2 = check_gen_arc_depth(
        cc, d2_cc, l3, l2_g2, hx2, hy2, r2_ub, target, skip_near1, disk_mode2, neg_half, p_neg, fuel - 1, 2 * p + 1, 2 * q,
    )?;
    Some(1 + d1.max(d2))
}

pub fn check_circle_gen_exact(
    cc: &[GI], d2_cc: &[GI],
    hx2: &BigUint, hy2: &BigUint, r2_ub: &BigUint, target: &BigUint, max_fuel: u32,
    skip_near1: bool, disk_mode2: bool,
) -> Option<u32> {
    if !(d2_cc.is_empty() || d2_cc.len() == cc.len()) { return None; }
    if !schur_cohn_list(cc) { return None; }
    let l3 = compute_l3_gi(cc);
    let l2_g2 = compute_l2_gi(d2_cc);
    let mut best = 0u32;
    for &(nh, pn) in &[(false, false), (false, true), (true, false), (true, true)] {
        for &p in &[1u64, 3] {
            let d = check_gen_arc_depth(
                cc, d2_cc, &l3, &l2_g2, hx2, hy2, r2_ub, target, skip_near1, disk_mode2, nh, pn, max_fuel, p, 4,
            )?;
            if d > best { best = d; }
        }
    }
    Some(best)
}

// ============================================================================
// OUTER GEOMETRY & POLYNOMIAL BUILDERS (EXACT MIRROR OF PureKernel.lean)
// ============================================================================

pub fn box_rmin_sq_i(x: i128, y: i128, hx: i128, hy: i128) -> i128 {
    let mx = if x - hx <= 0 && 0 <= x + hx { 0 } else { (x - hx).abs().min((x + hx).abs()) };
    let my = if y - hy <= 0 && 0 <= y + hy { 0 } else { (y - hy).abs().min((y + hy).abs()) };
    mx * mx + my * my
}

pub fn box_rmax_sq_i(x: i128, y: i128, hx: i128, hy: i128) -> i128 {
    let mx = (x - hx).abs().max((x + hx).abs());
    let my = (y - hy).abs().max((y + hy).abs());
    (S_I * S_I).min(mx * mx + my * my)
}

pub fn box_in_r1d(x: i128, y: i128, hx: i128, hy: i128) -> bool {
    40000 * box_rmax_sq_i(x, y, hx, hy) <= 25921 * S_I * S_I
}
pub fn box_in_r1b(x: i128, y: i128, hx: i128, hy: i128) -> bool {
    40000 * box_rmax_sq_i(x, y, hx, hy) <= 27889 * S_I * S_I
}
pub fn box_in_stage0(x: i128, y: i128, hx: i128, hy: i128) -> bool {
    let dx = (x - S_I).abs() + hx;
    let dy = y.abs() + hy;
    900 * (dx * dx + dy * dy) <= S_I * S_I
}
pub fn box_outside_cplus9(x: i128, y: i128, hx: i128, hy: i128) -> bool {
    (S_I * S_I < box_rmin_sq_i(x, y, hx, hy))
        || (y + hy < 0)
        || box_in_r1d(x, y, hx, hy)
        || (CPLUS_XMY_I < (x - hx) - (y + hy))
}
pub fn box_outside_cminus9(x: i128, y: i128, hx: i128, hy: i128) -> bool {
    box_outside_cplus9(x, -y, hx, hy)
}
pub fn box_inside_cplus9(x: i128, y: i128, hx: i128, hy: i128) -> bool {
    (0 <= y - hy) && ((x + hx) - (y - hy) <= CPLUS_XMY_I)
}

pub fn rmin_lb_checked(x: i128, y: i128, hx: i128, hy: i128) -> (bool, BigInt) {
    let n = bi(box_rmin_sq_i(x, y, hx, hy));
    if !n.is_positive() { return (true, BigInt::zero()); }
    let mx = if x - hx <= 0 && 0 <= x + hx { 0 } else { (x - hx).abs().min((x + hx).abs()) };
    let my = if y - hy <= 0 && 0 <= y + hy { 0 } else { (y - hy).abs().min((y + hy).abs()) };
    let x0 = bi(mx + my);
    if !x0.is_positive() { return (false, BigInt::zero()); }
    let two = bi(2);
    let x1 = lean_ediv(&(&x0 + lean_ediv(&n, &x0)), &two);
    let x2 = if !x1.is_positive() { bi(1) } else { lean_ediv(&(&x1 + lean_ediv(&n, &x1)), &two) };
    let x3 = if !x2.is_positive() { bi(1) } else { lean_ediv(&(&x2 + lean_ediv(&n, &x2)), &two) };
    let r = if &x3 * &x3 > n {
        let xm1 = &x3 - 1;
        if &xm1 * &xm1 > n { &x3 - 2 } else { xm1 }
    } else { x3 };
    (!r.is_negative() && &r * &r <= n, r)
}

fn fp_mul(x: &GI, y: &GI) -> GI {
    let s = bi(S_I);
    GI::new(
        lean_ediv(&(&x.re * &y.re - &x.im * &y.im), &s),
        lean_ediv(&(&x.re * &y.im + &x.im * &y.re), &s),
    )
}

fn fp_pow(x: &GI, k: usize) -> (bool, GI, BigInt) {
    let s = bi(S_I);
    match k {
        0 => (true, GI::new(s, BigInt::zero()), BigInt::zero()),
        1 => (true, x.clone(), BigInt::zero()),
        _ => {
            let (okx, x_ub) = norm_upper_checked(x);
            let mut cur = x.clone();
            let mut err = BigInt::zero();
            for _ in 0..(k - 1) {
                cur = fp_mul(&cur, x);
                err = cdiv_i(&(&err * &x_ub), &s) + 2;
            }
            (okx, cur, err)
        }
    }
}

fn fp_real_pow(r: &BigInt, k: usize) -> (BigInt, BigInt) {
    let s = bi(S_I);
    match k {
        0 => (s, BigInt::zero()),
        1 => (r.clone(), BigInt::zero()),
        _ => {
            let mut cur = r.clone();
            let mut err = BigInt::zero();
            for _ in 0..(k - 1) {
                cur = lean_ediv(&(&cur * r), &s);
                err = cdiv_i(&(&err * r), &s) + 1;
            }
            (cur, err)
        }
    }
}

fn approx_inv(c: &GI) -> (bool, GI, BigInt) {
    let s = bi(S_I);
    let ss = &s * &s;
    let nsq = c.norm_sq();
    if !nsq.is_positive() { return (false, GI::zero(), BigInt::zero()); }
    let z0 = GI::new(lean_ediv(&(&c.re * &ss), &nsq), lean_ediv(&(-&c.im * &ss), &nsq));
    let prod = c.mul(&z0);
    let (ok, nu) = norm_upper_checked(&GI::new(&ss - &prod.re, -&prod.im));
    (ok, z0, cdiv_i(&nu, &s))
}

const A0_9: [i128; 6] = [1260, -2100, 2100, -1260, 420, -60];
const A1_9: [i128; 6] = [-420, 1050, -1260, 840, -300, 45];
const A2_9: [i128; 6] = [210, -630, 840, -600, 225, -35];

fn comb9(n: usize, k: usize) -> i128 {
    if k == 0 { 1 } else if n == 0 { 0 } else { comb9(n - 1, k - 1) + comb9(n - 1, k) }
}

fn build_p1_9(c2: &GI, c3: &GI, r3: &BigInt, r2_ub: &BigInt, r3_ub: &BigInt)
    -> (bool, [GI; 6], [GI; 6], [GI; 6], BigInt)
{
    let s = bi(S_I);
    let ss = &s * &s;
    let sum = c2.add(c3);
    let prod = fp_mul(c2, c3);
    let mut ok = true;
    let mut cc: [GI; 6] = std::array::from_fn(|_| GI::zero());
    let mut d2: [GI; 6] = std::array::from_fn(|_| GI::zero());
    let mut d3: [GI; 6] = std::array::from_fn(|_| GI::zero());
    let mut rem_tot = BigInt::zero();
    for k in 0..6 {
        let a0 = bi(A0_9[k]); let a1 = bi(A1_9[k]); let a2 = bi(A2_9[k]);
        let a2_abs = bi(A2_9[k].abs());
        let (rk, rk_err) = fp_real_pow(r3, k);
        let rk_ub = &rk + &rk_err;
        let ck0 = GI::new(&a0 * &s, BigInt::zero()).add(&sum.scale(&a1)).add(&prod.scale(&a2));
        let ck0_err = &a2_abs * 2;
        let ck = GI::new(lean_ediv(&(&ck0.re * &rk), &s), lean_ediv(&(&ck0.im * &rk), &s));
        let (ok1, n_ck0) = norm_upper_checked(&ck0);
        let rem1 = cdiv_i(&(&ck0_err * &rk_ub + &n_ck0 * &rk_err), &s) + 2;
        let g2_0 = GI::new(&a1 * &s, BigInt::zero()).add(&c3.scale(&a2));
        let g2 = GI::new(lean_ediv(&(&g2_0.re * &rk), &s), lean_ediv(&(&g2_0.im * &rk), &s));
        let (ok2, n_g2_0) = norm_upper_checked(&g2_0);
        let rem2 = cdiv_i(&(&(cdiv_i(&(&n_g2_0 * &rk_err), &s) + 2) * r2_ub), &s);
        let g3_0 = GI::new(&a1 * &s, BigInt::zero()).add(&c2.scale(&a2));
        let g3 = GI::new(lean_ediv(&(&g3_0.re * &rk), &s), lean_ediv(&(&g3_0.im * &rk), &s));
        let (ok3, n_g3_0) = norm_upper_checked(&g3_0);
        let rem3 = cdiv_i(&(&(cdiv_i(&(&n_g3_0 * &rk_err), &s) + 2) * r3_ub), &s);
        let rem4 = cdiv_i(&(&a2_abs * &rk_ub * r2_ub * r3_ub), &ss);
        ok = ok && ok1 && ok2 && ok3;
        cc[k] = ck; d2[k] = g2; d3[k] = g3;
        rem_tot += rem1 + rem2 + rem3 + rem4;
    }
    (ok, cc, d2, d3, rem_tot)
}

fn build_p2_term9(
    k: usize, j: usize, c3: &GI, c3p1: &GI, c3_ub: &BigInt, c3p1_ub: &BigInt, zp: &[(GI, BigInt); 8],
) -> (GI, BigInt, GI, BigInt) {
    let s = bi(S_I);
    let a0 = A0_9[k]; let a1 = A1_9[k]; let a2 = A2_9[k];
    let (tv0, te0) = if j <= k {
        let (zv, ze) = &zp[k - j]; let w = a0 * comb9(k, j);
        (zv.scale(&bi(w)), bi(w.abs()) * ze)
    } else { (GI::zero(), BigInt::zero()) };
    let (tv1, te1) = if j <= k + 1 {
        let (zv, ze) = &zp[k + 1 - j]; let w = a1 * comb9(k + 1, j);
        (fp_mul(c3p1, zv).scale(&bi(w)), bi(w.abs()) * (cdiv_i(&(c3p1_ub * ze), &s) + 2))
    } else { (GI::zero(), BigInt::zero()) };
    let (tv2, te2) = if j <= k + 2 {
        let (zv, ze) = &zp[k + 2 - j]; let w = a2 * comb9(k + 2, j);
        (fp_mul(c3, zv).scale(&bi(w)), bi(w.abs()) * (cdiv_i(&(c3_ub * ze), &s) + 2))
    } else { (GI::zero(), BigInt::zero()) };
    let (bv1, be1) = if j <= k + 1 {
        let (zv, ze) = &zp[k + 1 - j]; let w = a1 * comb9(k + 1, j);
        (zv.scale(&bi(w)), bi(w.abs()) * ze)
    } else { (GI::zero(), BigInt::zero()) };
    let (bv2, be2) = if j <= k + 2 {
        let (zv, ze) = &zp[k + 2 - j]; let w = a2 * comb9(k + 2, j);
        (zv.scale(&bi(w)), bi(w.abs()) * ze)
    } else { (GI::zero(), BigInt::zero()) };
    (tv0.add(&tv1).add(&tv2), te0 + te1 + te2, bv1.add(&bv2), be1 + be2)
}

fn build_p2_9(c2: &GI, c3: &GI, r3: &BigInt, r2_ub: &BigInt, r3_ub: &BigInt, r2_min: &BigInt)
    -> (bool, [GI; 6], [GI; 6], [GI; 6], BigInt)
{
    let s = bi(S_I);
    let ss = &s * &s;
    let z6 = || std::array::from_fn(|_| GI::zero());
    if !r2_min.is_positive() { return (false, z6(), z6(), z6(), BigInt::zero()); }
    let (ok_inv, z0, eta_ub) = approx_inv(c2);
    let (ok_z0, z0_ub) = norm_upper_checked(&z0);
    let xi_ub = &eta_ub + cdiv_i(&(r2_ub * &z0_ub), &s);
    let dz_max = cdiv_i(&(&xi_ub * &s), r2_min);
    let dz_quad = cdiv_i(&(&eta_ub * &z0_ub), &s) + cdiv_i(&(&xi_ub * &xi_ub), r2_min);
    let (ok_p2, z0_2, e_z0_2) = fp_pow(&z0, 2);
    let (ok_p3, z0_3, e_z0_3) = fp_pow(&z0, 3);
    let (ok_p4, z0_4, e_z0_4) = fp_pow(&z0, 4);
    let (ok_p5, z0_5, e_z0_5) = fp_pow(&z0, 5);
    let (ok_p6, z0_6, e_z0_6) = fp_pow(&z0, 6);
    let (ok_p7, z0_7, e_z0_7) = fp_pow(&z0, 7);
    let zp: [(GI, BigInt); 8] = [
        (GI::new(s.clone(), BigInt::zero()), BigInt::zero()),
        (z0.clone(), BigInt::zero()),
        (z0_2.clone(), e_z0_2.clone()),
        (z0_3, e_z0_3), (z0_4, e_z0_4), (z0_5, e_z0_5), (z0_6, e_z0_6), (z0_7, e_z0_7),
    ];
    let dz1 = dz_max.clone();
    let dz2 = cdiv_i(&(&dz1 * &dz_max), &s);
    let dz3 = cdiv_i(&(&dz2 * &dz_max), &s);
    let dz4 = cdiv_i(&(&dz3 * &dz_max), &s);
    let dz5 = cdiv_i(&(&dz4 * &dz_max), &s);
    let dz6 = cdiv_i(&(&dz5 * &dz_max), &s);
    let dz7 = cdiv_i(&(&dz6 * &dz_max), &s);
    let dzp: [BigInt; 8] = [s.clone(), dz1, dz2, dz3, dz4, dz5, dz6, dz7];
    let c3p1 = GI::new(s.clone(), BigInt::zero()).add(c3);
    let (ok_c3, c3_ub) = norm_upper_checked(c3);
    let (ok_c3p1, c3p1_ub) = norm_upper_checked(&c3p1);
    let (ok_z2, z0_sq_ub) = norm_upper_checked(&z0_2);
    let mut ok = ok_inv && ok_z0 && ok_p2 && ok_p3 && ok_p4 && ok_p5 && ok_p6 && ok_p7 && ok_c3 && ok_c3p1 && ok_z2;
    let mut cc = z6(); let mut d2 = z6(); let mut d3 = z6();
    let mut rem_tot = BigInt::zero();
    for k in 0..6 {
        let (rk, rk_err) = fp_real_pow(r3, k);
        let rk_ub = &rk + &rk_err;
        let (t0, te0, b0, be0) = build_p2_term9(k, 0, c3, &c3p1, &c3_ub, &c3p1_ub, &zp);
        let (t1, te1, _, _) = build_p2_term9(k, 1, c3, &c3p1, &c3_ub, &c3p1_ub, &zp);
        let ck = GI::new(lean_ediv(&(&t0.re * &rk), &s), lean_ediv(&(&t0.im * &rk), &s));
        let (ok_t0, n_t0) = norm_upper_checked(&t0);
        let rem_c = cdiv_i(&(&te0 * &rk_ub + &n_t0 * &rk_err), &s) + 2;
        let t1z2 = fp_mul(&t1.scale(&bi(-1)), &z0_2);
        let (ok_t1, t1_ub) = norm_upper_checked(&t1);
        let t1z2_err = cdiv_i(&(&te1 * &z0_sq_ub + (&t1_ub + &te1) * &e_z0_2), &s) + 2;
        let g2 = GI::new(lean_ediv(&(&t1z2.re * &rk), &s), lean_ediv(&(&t1z2.im * &rk), &s));
        let (ok_t1z2, n_t1z2) = norm_upper_checked(&t1z2);
        let rem_g2 = cdiv_i(&(&(cdiv_i(&(&t1z2_err * &rk_ub + &n_t1z2 * &rk_err), &s) + 2) * r2_ub), &s);
        let g3 = GI::new(lean_ediv(&(&b0.re * &rk), &s), lean_ediv(&(&b0.im * &rk), &s));
        let (ok_b0, n_b0) = norm_upper_checked(&b0);
        let rem_g3 = cdiv_i(&(&(cdiv_i(&(&be0 * &rk_ub + &n_b0 * &rk_err), &s) + 2) * r3_ub), &s);
        let mut ok_rem = true;
        let mut rem_hi = cdiv_i(&((&t1_ub + &te1) * &dz_quad), &s);
        for j in (1..=(k + 2)).rev() {
            let (tj, tej, bj, bej) = build_p2_term9(k, j, c3, &c3p1, &c3_ub, &c3p1_ub, &zp);
            let (ok_tj, ntj) = norm_upper_checked(&tj);
            let (ok_bj, nbj) = norm_upper_checked(&bj);
            let add_t = if j >= 2 { cdiv_i(&((&ntj + &tej) * &dzp[j]), &s) } else { BigInt::zero() };
            let add_b = cdiv_i(&((&nbj + &bej) * r3_ub * &dzp[j]), &ss);
            ok_rem = ok_rem && ok_tj && ok_bj;
            rem_hi += add_t + add_b;
        }
        let rk_tot = rem_c + rem_g2 + rem_g3 + cdiv_i(&(&rem_hi * &rk_ub), &s);
        ok = ok && ok_t0 && ok_t1 && ok_t1z2 && ok_b0 && ok_rem;
        cc[k] = ck; d2[k] = g2; d3[k] = g3;
        rem_tot += rk_tot;
    }
    (ok, cc, d2, d3, rem_tot)
}

fn build_q3_pure_9(c2: &GI, c3: &GI, r2_ub: &BigInt, r3_ub: &BigInt, r3_min: &BigInt)
    -> (bool, [GI; 6], [GI; 6], [GI; 6], BigInt)
{
    let s = bi(S_I);
    let z6 = || std::array::from_fn(|_| GI::zero());
    if !r3_min.is_positive() { return (false, z6(), z6(), z6(), BigInt::zero()); }
    let (ok_inv, z0, eta_ub) = approx_inv(c3);
    let (ok_z0, z0_ub) = norm_upper_checked(&z0);
    let xi_ub = &eta_ub + cdiv_i(&(r3_ub * &z0_ub), &s);
    let dz_max = cdiv_i(&(&xi_ub * &s), r3_min);
    let dz_quad = cdiv_i(&(&eta_ub * &z0_ub), &s) + cdiv_i(&(&xi_ub * &xi_ub), r3_min);
    let dz_sq = cdiv_i(&(&dz_max * &dz_max), &s);
    let (ok_p2, z0_2, e_z0_2) = fp_pow(&z0, 2);
    let (ok_z2, z0_2_ub) = norm_upper_checked(&z0_2);
    let c2p1 = GI::new(s.clone(), BigInt::zero()).add(c2);
    let (ok_c2, c2_ub) = norm_upper_checked(c2);
    let mut ok = ok_inv && ok_z0 && ok_p2 && ok_z2 && ok_c2;
    let mut cc = z6(); let mut d2 = z6(); let mut d3 = z6();
    let mut rem_tot = BigInt::zero();
    for k in 0..6 {
        let a0 = bi(A0_9[k]); let a1 = bi(A1_9[k]); let a2 = bi(A2_9[k]);
        let a1_abs = bi(A1_9[k].abs()); let a2_abs = bi(A2_9[k].abs());
        let t0 = GI::new(&a0 * &s, BigInt::zero())
            .add(&fp_mul(&c2p1, &z0).scale(&a1))
            .add(&fp_mul(c2, &z0_2).scale(&a2));
        let t0_err = &a1_abs * 2 + &a2_abs * (cdiv_i(&(&c2_ub * &e_z0_2), &s) + 2);
        let g2 = z0.scale(&a1).add(&z0_2.scale(&a2));
        let rem_g2 = cdiv_i(&(&a2_abs * &e_z0_2 * r2_ub), &s);
        let t1 = c2p1.scale(&a1).add(&fp_mul(c2, &z0).scale(&(2 * &a2)));
        let t1_err = 4 * &a2_abs;
        let (ok_t1, t1_ub) = norm_upper_checked(&t1);
        let g3 = fp_mul(&t1.scale(&bi(-1)), &z0_2);
        let rem_g3 = cdiv_i(&(&(cdiv_i(&(&t1_err * &z0_2_ub + (&t1_ub + &t1_err) * &e_z0_2), &s) + 2) * r3_ub), &s);
        let rem_q = cdiv_i(&((&t1_ub + &t1_err) * &dz_quad), &s);
        let rem_s = cdiv_i(&(&a2_abs * &c2_ub * &dz_sq), &s);
        let b1_ub = &a1_abs * &s + 2 * &a2_abs * &z0_ub;
        let rem_c1 = cdiv_i(&(cdiv_i(&(&b1_ub * r2_ub), &s) * &dz_max), &s);
        let rem_c2 = cdiv_i(&(&a2_abs * r2_ub * &dz_sq), &s);
        ok = ok && ok_t1;
        cc[k] = t0; d2[k] = g2; d3[k] = g3;
        rem_tot += t0_err + rem_g2 + rem_g3 + rem_q + rem_s + rem_c1 + rem_c2;
    }
    (ok, cc, d2, d3, rem_tot)
}

fn combine_arr(a: &GI, xs: &[GI; 6], ys: &[GI; 6]) -> [GI; 6] {
    std::array::from_fn(|k| xs[k].add(&a.mul(&ys[k])))
}

/// Exact bit-identical `checkTwoVarLeaf9`; returns `Some(min_fuel)` on success!
pub fn check_two_var_leaf9_exact(
    x2: i128, y2: i128, hx2: i128, hy2: i128,
    x3: i128, y3: i128, hx3: i128, hy3: i128,
    a1: (i128, i128), a2: (i128, i128), a3: (i128, i128), max_fuel: u32,
) -> Option<u32> {
    if hx2 < 0 || hy2 < 0 || hx3 < 0 || hy3 < 0 { return None; }
    let s = bi(S_I);
    let c2 = GI::from_i128(x2, y2);
    let c3 = GI::from_i128(x3, y3);
    let mx3 = (x3 - hx3).abs().max((x3 + hx3).abs());
    let my3 = (y3 - hy3).abs().max((y3 + hy3).abs());
    let (ok_r3, r3_raw) = norm_upper_checked(&GI::from_i128(mx3, my3));
    let r3 = s.clone().min(r3_raw);
    let (ok_r2u, r2_ub) = norm_upper_checked(&GI::from_i128(hx2, hy2));
    let (ok_r3u, r3_ub) = norm_upper_checked(&GI::from_i128(hx3, hy3));
    let (ok_r2m, r2_min) = rmin_lb_checked(x2, y2, hx2, hy2);
    let (ok_r3m, r3_min) = rmin_lb_checked(x3, y3, hx3, hy3);
    let nz1 = !(a1.0 == 0 && a1.1 == 0);
    let nz2 = !(a2.0 == 0 && a2.1 == 0);
    let nz3 = !(a3.0 == 0 && a3.1 == 0);
    if !(ok_r3 && ok_r2u && ok_r3u && ok_r2m && ok_r3m) || !r3.is_positive() { return None; }
    let half_s = bi(S_I / 2);
    if (nz2 && r2_min < half_s) || (nz3 && r3_min < half_s) { return None; }
    let a1g = GI::from_i128(a1.0, a1.1);
    let a2g = GI::from_i128(a2.0, a2.1);
    let a3g = GI::from_i128(a3.0, a3.1);
    let z6: [GI; 6] = std::array::from_fn(|_| GI::zero());
    let (ok1, cc1, d2_1, d3_1, rem1) = if nz1 {
        let (okp, c1, g2, g3, r1) = build_p1_9(&c2, &c3, &r3, &r2_ub, &r3_ub);
        let (oka, na) = norm_upper_checked(&a1g);
        (okp && oka, combine_arr(&a1g, &z6, &c1), combine_arr(&a1g, &z6, &g2), combine_arr(&a1g, &z6, &g3), na * r1)
    } else { (true, z6.clone(), z6.clone(), z6.clone(), BigInt::zero()) };
    let (ok2, cc2, d2_2, d3_2, rem2) = if nz2 {
        let (okp, c2p, g2, g3, r2) = build_p2_9(&c2, &c3, &r3, &r2_ub, &r3_ub, &r2_min);
        let (oka, na) = norm_upper_checked(&a2g);
        (okp && oka, combine_arr(&a2g, &cc1, &c2p), combine_arr(&a2g, &d2_1, &g2), combine_arr(&a2g, &d3_1, &g3), rem1 + na * r2)
    } else { (true, cc1, d2_1, d3_1, rem1) };
    let (ok3, cc3, d2_3, d3_3, rem3) = if nz3 {
        let (okp, c3p, g3, g2, r3m) = build_p2_9(&c3, &c2, &r3, &r3_ub, &r2_ub, &r3_min);
        let (oka, na) = norm_upper_checked(&a3g);
        (okp && oka, combine_arr(&a3g, &cc2, &c3p), combine_arr(&a3g, &d2_2, &g2), combine_arr(&a3g, &d3_2, &g3), rem2 + na * r3m)
    } else { (true, cc2, d2_2, d3_2, rem2) };
    let (ok_s1, a1s) = norm_upper_checked(&GI::from_i128(a1.0 * S_I, a1.1 * S_I));
    let (ok_s2, a2s) = norm_upper_checked(&GI::from_i128(a2.0 * S_I, a2.1 * S_I));
    let (ok_s3, a3s) = norm_upper_checked(&GI::from_i128(a3.0 * S_I, a3.1 * S_I));
    let target = bi(280) * (a1s + a2s + a3s);
    if !(ok1 && ok2 && ok3 && ok_s1 && ok_s2 && ok_s3 && !rem3.is_negative() && !target.is_negative()) {
        return None;
    }
    check_circle5_exact(
        &cc3, &d2_3, &d3_3,
        &bu(hx2 as u128), &bu(hy2 as u128), r2_ub.magnitude(),
        &bu(hx3 as u128), &bu(hy3 as u128), r3_ub.magnitude(),
        rem3.magnitude(), target.magnitude(), max_fuel,
    )
}

/// Exact bit-identical `checkTwoVarLeafQ3`; returns `Some(min_fuel)` on success!
pub fn check_two_var_leaf_q3_exact(
    x2: i128, y2: i128, hx2: i128, hy2: i128,
    x3: i128, y3: i128, hx3: i128, hy3: i128, max_fuel: u32,
) -> Option<u32> {
    if hx2 < 0 || hy2 < 0 || hx3 < 0 || hy3 < 0 { return None; }
    let (ok_r2u, r2_ub) = norm_upper_checked(&GI::from_i128(hx2, hy2));
    let (ok_r3u, r3_ub) = norm_upper_checked(&GI::from_i128(hx3, hy3));
    let (ok_r3m, r3_min) = rmin_lb_checked(x3, y3, hx3, hy3);
    if !(ok_r2u && ok_r3u && ok_r3m) || r3_min < bi(S_I / 2) { return None; }
    let (okp, cc, d2, d3, rem) = build_q3_pure_9(&GI::from_i128(x2, y2), &GI::from_i128(x3, y3), &r2_ub, &r3_ub, &r3_min);
    if !okp || rem.is_negative() { return None; }
    check_circle5_exact(
        &cc, &d2, &d3,
        &bu(hx2 as u128), &bu(hy2 as u128), r2_ub.magnitude(),
        &bu(hx3 as u128), &bu(hy3 as u128), r3_ub.magnitude(),
        rem.magnitude(), &bu(280 * (S_I as u128)), max_fuel,
    )
}

// ============================================================================
// STAGE 1d, DOUBLE-CRIT, STAGE 1c BIT-EXACT LEAF CHECKERS
// ============================================================================

const H9A: [i128; 7] = [1260, -2520, 3150, -2520, 1260, -360, 45];
const H9B: [i128; 7] = [-420, 1260, -1890, 1680, -900, 270, -35];

pub fn check_stage1d_leaf_exact(x: i128, y: i128, hx: i128, hy: i128, max_fuel: u32) -> Option<u32> {
    if hx < 0 || hy < 0 { return None; }
    let (okr, r2_ub) = norm_upper_checked(&GI::from_i128(hx, hy));
    if !okr { return None; }
    let mut cc = Vec::with_capacity(7);
    let mut d2 = Vec::with_capacity(7);
    let mut p161 = bi(1);
    let mut p200 = bi(200i128.pow(6));
    let s = bi(S_I);
    for k in 0..7 {
        let w = &p161 * &p200;
        let a = bi(H9A[k]); let b = bi(H9B[k]);
        cc.push(GI::new((&a * &s + &b * x) * &w, (&b * y) * &w));
        d2.push(GI::new(&b * &s * &w, BigInt::zero()));
        p161 *= 161;
        p200 /= 200;
    }
    let target = bu(280) * bu(200u128.pow(6)) * bu(S_I as u128);
    check_circle_gen_exact(&cc, &d2, &bu(hx as u128), &bu(hy as u128), r2_ub.magnitude(), &target, max_fuel, false, false)
}

pub fn check_double_crit_leaf_exact(x: i128, y: i128, hx: i128, hy: i128, max_fuel: u32) -> Option<u32> {
    if hx < 0 || hy < 0 { return None; }
    let (okr, r2_ub) = norm_upper_checked(&GI::from_i128(hx, hy));
    if !okr { return None; }
    let c0: [i128; 6] = [840, -1050, 840, -420, 120, -15];
    let c1: [i128; 6] = [-210, 420, -420, 240, -75, 10];
    let mut cc = Vec::with_capacity(6);
    let mut d2 = Vec::with_capacity(6);
    for k in 0..6 {
        cc.push(GI::from_i128(c0[k] * S_I + c1[k] * x, c1[k] * y));
        d2.push(GI::from_i128(c1[k] * S_I, 0));
    }
    check_circle_gen_exact(&cc, &d2, &bu(hx as u128), &bu(hy as u128), r2_ub.magnitude(), &bu(280 * S_I as u128), max_fuel, false, false)
}

pub fn check_stage1c_leaf_exact(x: i128, y: i128, hx: i128, hy: i128, max_fuel: u32) -> Option<u32> {
    if hx < 0 || hy < 0 { return None; }
    let (okr, r2_ub) = norm_upper_checked(&GI::from_i128(hx, hy));
    if !okr { return None; }
    let mut cc = Vec::with_capacity(7);
    let mut d2 = Vec::with_capacity(7);
    for k in 0..7 {
        cc.push(GI::from_i128(H9A[k] * S_I + H9B[k] * x, H9B[k] * y));
        d2.push(GI::from_i128(H9B[k] * S_I, 0));
    }
    check_circle_gen_exact(&cc, &d2, &bu(hx as u128), &bu(hy as u128), r2_ub.magnitude(), &bu(280 * S_I as u128), max_fuel, false, false)
}

#[allow(dead_code)]
pub fn _unused_to_u64(x: &BigInt) -> Option<u64> { x.to_u64() }
