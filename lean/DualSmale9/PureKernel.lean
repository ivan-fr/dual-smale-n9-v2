/-
  DualSmale9/PureKernel.lean

  ZERO-MATHLIB pure-computable exact-`Int`/`Nat` kernel checker for Dual Smale degree n = 9:
    * Native C++ GMP `Int` (`GInt`) polynomial arithmetic + native GMP `Nat.div` (`cdivNat`,
      `isqrtU`) in hot loops (~2x faster per leaf than `dual-smale-n8-v2` even at higher degree).
    * Adaptive stereographic Pythagorean unit-circle bisection (`checkCircle5` for Stage 2/3,
      `checkCircleGen` for Stage 0/1b/1c/1d/DoubleCrit):
      exact rational points `u = ±((q^2 - p^2) + 2 i p q) / (q^2 + p^2)` with
      zero precomputed grid tables, fused 3-polynomial evaluation sharing `u^k` and `c^d`,
      and `L1` derivative bounds (only ONE `isqrtU` call per circle point).
    * Hybrid 4D two-variable GWS leaf checker:
      - `.leaf a1 a2 a3`  : simultaneous 5-var GWS collapse of `a1*Q1 + a2*Q2 + a3*Q3` on `D(0, R3)`
      - `.leafQ3`         : exact `u_i = z_i / w_3 ∈ D(0, 1)` pure-`Q3` leaf (quadratic in `w_3⁻¹`)
    * All Stage 0, 1b, 1c, 1d, DoubleCrit, Stage 2, and Stage 3 checkers + `O(1)` tree combiners.

  Depends ONLY on Lean's `Init` library (zero Mathlib imports), enabling parallel shard
  verification with ~50 MB RAM per worker.
-/

namespace DualSmale

/-- Global fixed-point scale `S = 2^20 = 1048576`. -/
def S : Int := 1048576
def SNat : Nat := 1048576
def SNat2 : Nat := 1099511627776
def SNat3 : Nat := 1152921504606846976
def SNat4 : Nat := 1208925819614629174706176

/-- Right-boundary cut for `C_+^{(9)}`: `a.re - a.im ≤ CPLUS_XMY / S` (`655360 / 2^20 = 5/8 = 0.625`). -/
def CPLUS_XMY : Int := 655360

-- ============================================================================
-- PART 1: EXACT GAUSSIAN INTEGERS (`GInt`) AND PURE-`Nat` DIVISION / SQRT
-- ============================================================================

/-- Exact Gaussian integer `re + i * im` backed by native C++ GMP `Int`. -/
structure GInt where
  re : Int
  im : Int
  deriving Repr, Inhabited, BEq

@[inline] def GInt.add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
@[inline] def GInt.sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
@[inline] def GInt.mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
@[inline] def GInt.conj (a : GInt) : GInt := ⟨a.re, -a.im⟩
@[inline] def GInt.scale (k : Int) (a : GInt) : GInt := ⟨k * a.re, k * a.im⟩
@[inline] def GInt.normSq (a : GInt) : Int := a.re * a.re + a.im * a.im
@[inline] def GInt.normSqNat (a : GInt) : Nat := a.re.natAbs * a.re.natAbs + a.im.natAbs * a.im.natAbs
@[inline] def GInt.l1Nat (a : GInt) : Nat := a.re.natAbs + a.im.natAbs

/-- Ceiling division `(a + b - 1) / b` on `Nat` (valid for `b > 0`). -/
@[inline] def cdivNat (a b : Nat) : Nat := (a + b - 1) / b

/-- Ceiling division on `Int` (valid for `b > 0`). -/
@[inline] def cdiv (a b : Int) : Int := (a + b - 1) / b

/-- Non-inlined Newton step (prevents zeta-duplication in Lean 4's kernel!). -/
def newtonStep (n x : Nat) : Nat := (x + n / x) / 2 + 1

/-- Self-checked 3-step Newton upper bound on `sqrt(a^2 + b^2)` in pure `Nat` (always `≥ 1`). -/
def isqrtU (a b : Nat) : Nat :=
  let x0 := a + b
  if x0 == 0 then 1 else
  let n := a * a + b * b
  newtonStep n (newtonStep n (newtonStep n x0))

def normUpper (re im : Int) : Int :=
  if re == 0 && im == 0 then 0 else Int.ofNat (isqrtU re.natAbs im.natAbs)

def normUpperChecked (g : GInt) : Bool × Int :=
  let n := normUpper g.re g.im
  (n >= 0 && n * n >= g.normSq, n)

-- ============================================================================
-- PART 2: SCHUR-COHN CRITERION IN NATIVE `GInt` + `Nat` (DEGREES 4, 5, 6, 7)
-- ============================================================================

def schurCohnI4 (c0 c1 c2 c3 c4 : GInt) : Bool :=
  if c0.normSqNat <= c4.normSqNat then false else
  let a0 := c0.conj
  let b0 := (a0.mul c0).sub (c4.mul c4.conj)
  let b1 := (a0.mul c1).sub (c4.mul c3.conj)
  let b2 := (a0.mul c2).sub (c4.mul c2.conj)
  let b3 := (a0.mul c3).sub (c4.mul c1.conj)
  if b0.normSqNat <= b3.normSqNat then false else
  let b0c := b0.conj
  let d0 := (b0c.mul b0).sub (b3.mul b3.conj)
  let d1 := (b0c.mul b1).sub (b3.mul b2.conj)
  let d2 := (b0c.mul b2).sub (b3.mul b1.conj)
  if d0.normSqNat <= d2.normSqNat then false else
  let d0c := d0.conj
  let e0 := (d0c.mul d0).sub (d2.mul d2.conj)
  let e1 := (d0c.mul d1).sub (d2.mul d1.conj)
  e0.normSqNat > e1.normSqNat

def schurCohnI5 (c0 c1 c2 c3 c4 c5 : GInt) : Bool :=
  if c0.normSqNat <= c5.normSqNat then false else
  let a0 := c0.conj
  let b0 := (a0.mul c0).sub (c5.mul c5.conj)
  let b1 := (a0.mul c1).sub (c5.mul c4.conj)
  let b2 := (a0.mul c2).sub (c5.mul c3.conj)
  let b3 := (a0.mul c3).sub (c5.mul c2.conj)
  let b4 := (a0.mul c4).sub (c5.mul c1.conj)
  schurCohnI4 b0 b1 b2 b3 b4

def schurCohnI6 (c0 c1 c2 c3 c4 c5 c6 : GInt) : Bool :=
  if c0.normSqNat <= c6.normSqNat then false else
  let a0 := c0.conj
  let b0 := (a0.mul c0).sub (c6.mul c6.conj)
  let b1 := (a0.mul c1).sub (c6.mul c5.conj)
  let b2 := (a0.mul c2).sub (c6.mul c4.conj)
  let b3 := (a0.mul c3).sub (c6.mul c3.conj)
  let b4 := (a0.mul c4).sub (c6.mul c2.conj)
  let b5 := (a0.mul c5).sub (c6.mul c1.conj)
  schurCohnI5 b0 b1 b2 b3 b4 b5

def schurCohnI7 (c0 c1 c2 c3 c4 c5 c6 c7 : GInt) : Bool :=
  if c0.normSqNat <= c7.normSqNat then false else
  let a0 := c0.conj
  let b0 := (a0.mul c0).sub (c7.mul c7.conj)
  let b1 := (a0.mul c1).sub (c7.mul c6.conj)
  let b2 := (a0.mul c2).sub (c7.mul c5.conj)
  let b3 := (a0.mul c3).sub (c7.mul c4.conj)
  let b4 := (a0.mul c4).sub (c7.mul c3.conj)
  let b5 := (a0.mul c5).sub (c7.mul c2.conj)
  let b6 := (a0.mul c6).sub (c7.mul c1.conj)
  schurCohnI6 b0 b1 b2 b3 b4 b5 b6

def schurCohnIList : List GInt → Bool
  | [c0, c1, c2, c3, c4, c5] => schurCohnI5 c0 c1 c2 c3 c4 c5
  | [c0, c1, c2, c3, c4, c5, c6] => schurCohnI6 c0 c1 c2 c3 c4 c5 c6
  | [c0, c1, c2, c3, c4, c5, c6, c7] => schurCohnI7 c0 c1 c2 c3 c4 c5 c6 c7
  | _ => false

-- ============================================================================
-- PART 3A: ULTRA-FAST DEGREE-5 ADAPTIVE STEREOGRAPHIC CIRCLE CHECKER (STAGE 2/3)
-- ============================================================================

/-- Non-inlined numerical bound check for a single degree-5 arc point.
    Split from `checkArcPt5` to prevent zeta-duplication in Lean 4's C++ kernel. -/
def checkBounds5 (p0r p0i d1r d1i d2r d2i g2r g2i g2d1r g2d1i g3r g3i g3d1r g3d1i : Int)
    (cd du L3 L2_g2 L2_g3 hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target : Nat) : Bool × Bool :=
  let p0ra := p0r.natAbs; let p0ia := p0i.natAbs
  let p0ns := p0ra * p0ra + p0ia * p0ia
  let r := isqrtU p0ra p0ia
  if !(0 < r && p0ns <= r * r) then (false, true) else
  let q2r := p0r * g2r + p0i * g2i; let q2i := p0r * g2i - p0i * g2r
  let q3r := p0r * g3r + p0i * g3i; let q3i := p0r * g3i - p0i * g3r
  let boxNum := q2r.natAbs * hx2 + q2i.natAbs * hy2 + q3r.natAbs * hx3 + q3i.natAbs * hy3
  let base := p0ns / r
  let need0 := (target + 1 + rem_unif) * cd
  let ebox := cdivNat boxNum (r * SNat)
  if base < need0 + ebox then (false, true) else
  let z1r := p0r * d1r + p0i * d1i; let z1i := p0r * d1i - p0i * d1r
  let z2r := p0r * d2r + p0i * d2i
  let t1m := z1i.natAbs
  let z12 := z1r + z2r
  let t2m := if z12 <= 0 then 0 else z12.natAbs
  let du2 := du * du; let du3 := du2 * du; let du4 := du2 * du2
  let e_r := cdivNat (2 * SNat * (boxNum + t1m * du) + t2m * du2) (2 * r * SNat2)
  let e_s2 := cdivNat (((g2d1r.natAbs + g2d1i.natAbs) * r2_ub + (g3d1r.natAbs + g3d1i.natAbs) * r3_ub) * du) SNat2
  let nd1 := d1r.natAbs + d1i.natAbs
  let nd2 := d2r.natAbs + d2i.natAbs
  let e_s3 := cdivNat ((3 * nd2 + L3 * cd) * du3 + 3 * (L2_g2 * r2_ub + L2_g3 * r3_ub) * cd * du2) (6 * SNat3)
  let e_s4 := cdivNat ((nd1 + nd2) * du4) (8 * SNat4)
  (need0 + e_r + e_s2 + e_s3 + e_s4 <= base, false)

/-- Unrolled degree-5 fused evaluation at stereographic Pythagorean point
    `u = ±((q^2 - p^2) + 2 i p q) / (q^2 + p^2)`, with exact arc bound
    `du = ceil(2 q S / (q^2 + (p - 1)^2))`. -/
def checkArcPt5
    (c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : GInt)
    (L3 L2_g2 L2_g3 hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target : Nat)
    (negHalf pNeg : Bool) (p q : Nat) : Bool × Bool :=
  let q2 := q * q
  let p2 := p * p
  let cN := q2 + p2
  let c : Int := Int.ofNat cN
  let ur : Int := if negHalf then -Int.ofNat (q2 - p2) else Int.ofNat (q2 - p2)
  let ui : Int := if (negHalf != pNeg) then -Int.ofNat (2 * p * q) else Int.ofNat (2 * p * q)
  let pmin := if p == 0 then 0 else p - 1
  let du := cdivNat (2 * q * SNat) (q2 + pmin * pmin)
  let t1r := c1.re * ur - c1.im * ui; let t1i := c1.re * ui + c1.im * ur
  let p0r := c0.re * c + t1r; let p0i := c0.im * c + t1i
  let d1r := t1r; let d1i := t1i
  let s1r := a1.re * ur - a1.im * ui; let s1i := a1.re * ui + a1.im * ur
  let g2r := a0.re * c + s1r; let g2i := a0.im * c + s1i
  let g2d1r := s1r; let g2d1i := s1i
  let r1r := b1.re * ur - b1.im * ui; let r1i := b1.re * ui + b1.im * ur
  let g3r := b0.re * c + r1r; let g3i := b0.im * c + r1i
  let g3d1r := r1r; let g3d1i := r1i
  let u2r := ur * ur - ui * ui; let u2i := 2 * ur * ui
  let t2r := c2.re * u2r - c2.im * u2i; let t2i := c2.re * u2i + c2.im * u2r
  let p0r := p0r * c + t2r; let p0i := p0i * c + t2i
  let d1r := d1r * c + 2 * t2r; let d1i := d1i * c + 2 * t2i
  let d2r := 2 * t2r; let d2i := 2 * t2i
  let s2r := a2.re * u2r - a2.im * u2i; let s2i := a2.re * u2i + a2.im * u2r
  let g2r := g2r * c + s2r; let g2i := g2i * c + s2i
  let g2d1r := g2d1r * c + 2 * s2r; let g2d1i := g2d1i * c + 2 * s2i
  let r2r := b2.re * u2r - b2.im * u2i; let r2i := b2.re * u2i + b2.im * u2r
  let g3r := g3r * c + r2r; let g3i := g3i * c + r2i
  let g3d1r := g3d1r * c + 2 * r2r; let g3d1i := g3d1i * c + 2 * r2i
  let u3r := u2r * ur - u2i * ui; let u3i := u2r * ui + u2i * ur
  let t3r := c3.re * u3r - c3.im * u3i; let t3i := c3.re * u3i + c3.im * u3r
  let p0r := p0r * c + t3r; let p0i := p0i * c + t3i
  let d1r := d1r * c + 3 * t3r; let d1i := d1i * c + 3 * t3i
  let d2r := d2r * c + 6 * t3r; let d2i := d2i * c + 6 * t3i
  let s3r := a3.re * u3r - a3.im * u3i; let s3i := a3.re * u3i + a3.im * u3r
  let g2r := g2r * c + s3r; let g2i := g2i * c + s3i
  let g2d1r := g2d1r * c + 3 * s3r; let g2d1i := g2d1i * c + 3 * s3i
  let r3r := b3.re * u3r - b3.im * u3i; let r3i := b3.re * u3i + b3.im * u3r
  let g3r := g3r * c + r3r; let g3i := g3i * c + r3i
  let g3d1r := g3d1r * c + 3 * r3r; let g3d1i := g3d1i * c + 3 * r3i
  let u4r := u3r * ur - u3i * ui; let u4i := u3r * ui + u3i * ur
  let t4r := c4.re * u4r - c4.im * u4i; let t4i := c4.re * u4i + c4.im * u4r
  let p0r := p0r * c + t4r; let p0i := p0i * c + t4i
  let d1r := d1r * c + 4 * t4r; let d1i := d1i * c + 4 * t4i
  let d2r := d2r * c + 12 * t4r; let d2i := d2i * c + 12 * t4i
  let s4r := a4.re * u4r - a4.im * u4i; let s4i := a4.re * u4i + a4.im * u4r
  let g2r := g2r * c + s4r; let g2i := g2i * c + s4i
  let g2d1r := g2d1r * c + 4 * s4r; let g2d1i := g2d1i * c + 4 * s4i
  let r4r := b4.re * u4r - b4.im * u4i; let r4i := b4.re * u4i + b4.im * u4r
  let g3r := g3r * c + r4r; let g3i := g3i * c + r4i
  let g3d1r := g3d1r * c + 4 * r4r; let g3d1i := g3d1i * c + 4 * r4i
  let u5r := u4r * ur - u4i * ui; let u5i := u4r * ui + u4i * ur
  let t5r := c5.re * u5r - c5.im * u5i; let t5i := c5.re * u5i + c5.im * u5r
  let p0r := p0r * c + t5r; let p0i := p0i * c + t5i
  let d1r := d1r * c + 5 * t5r; let d1i := d1i * c + 5 * t5i
  let d2r := d2r * c + 20 * t5r; let d2i := d2i * c + 20 * t5i
  let s5r := a5.re * u5r - a5.im * u5i; let s5i := a5.re * u5i + a5.im * u5r
  let g2r := g2r * c + s5r; let g2i := g2i * c + s5i
  let g2d1r := g2d1r * c + 5 * s5r; let g2d1i := g2d1i * c + 5 * s5i
  let r5r := b5.re * u5r - b5.im * u5i; let r5i := b5.re * u5i + b5.im * u5r
  let g3r := g3r * c + r5r; let g3i := g3i * c + r5i
  let g3d1r := g3d1r * c + 5 * r5r; let g3d1i := g3d1i * c + 5 * r5i
  let c2 := cN * cN; let cd := c2 * c2 * cN
  checkBounds5 p0r p0i d1r d1i d2r d2i g2r g2i g2d1r g2d1i g3r g3i g3d1r g3d1i
    cd du L3 L2_g2 L2_g3 hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target

/-- Adaptive dyadic stereographic arc bisection on `[p - 1, p + 1] / q` (odd `p < q`). -/
def checkArc5
    (c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : GInt)
    (L3 L2_g2 L2_g3 hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target : Nat)
    (negHalf pNeg : Bool) : Nat → Nat → Nat → Bool
  | 0, p, q =>
    (checkArcPt5 c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
      L3 L2_g2 L2_g3 hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target negHalf pNeg p q).1
  | fuel + 1, p, q =>
    let (ok, abort) := checkArcPt5 c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
      L3 L2_g2 L2_g3 hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target negHalf pNeg p q
    if ok then true else if abort then false else
    checkArc5 c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
      L3 L2_g2 L2_g3 hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target negHalf pNeg fuel (2 * p - 1) (2 * q) &&
    checkArc5 c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
      L3 L2_g2 L2_g3 hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target negHalf pNeg fuel (2 * p + 1) (2 * q)

/-- Fast degree-5 circle + Schur-Cohn checker starting at `q = 8` (16 root arcs covering `S^1`). -/
def checkCircle5
    (c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : GInt)
    (hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target fuel : Nat) : Bool :=
  schurCohnI5 c0 c1 c2 c3 c4 c5 &&
  let L3 := 6 * c3.l1Nat + 24 * c4.l1Nat + 60 * c5.l1Nat
  let L2_g2 := 2 * a2.l1Nat + 6 * a3.l1Nat + 12 * a4.l1Nat + 20 * a5.l1Nat
  let L2_g3 := 2 * b2.l1Nat + 6 * b3.l1Nat + 12 * b4.l1Nat + 20 * b5.l1Nat
  let go (nh pn : Bool) (p : Nat) :=
    checkArc5 c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
      L3 L2_g2 L2_g3 hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target nh pn fuel p 8
  go false false 1 && go false false 3 && go false false 5 && go false false 7 &&
  go false true  1 && go false true  3 && go false true  5 && go false true  7 &&
  go true  false 1 && go true  false 3 && go true  false 5 && go true  false 7 &&
  go true  true  1 && go true  true  3 && go true  true  5 && go true  true  7

-- ============================================================================
-- PART 3B: GENERAL DEGREE-5/6/7 ADAPTIVE CIRCLE CHECKER (STAGE 0/1b/1c/1d/DC)
-- ============================================================================

def evalFusedGI (cc d2_cc : List GInt) (u : GInt) (c : Int) :
    GInt × GInt × GInt × GInt × GInt × Nat :=
  let cN := c.natAbs
  let rec go (rem r2 : List GInt) (k : Nat) (p0 ud1 u2d2 g2_0 g2_d1 upow : GInt) (cd : Nat) :
      GInt × GInt × GInt × GInt × GInt × Nat :=
    match rem with
    | [] => (p0, ud1, u2d2, g2_0, g2_d1, cd)
    | ck :: rest =>
      let term := ck.mul upow
      let p0' := (p0.scale c).add term
      let ud1' := (ud1.scale c).add (term.scale (Int.ofNat k))
      let u2d2' := (u2d2.scale c).add (term.scale (Int.ofNat (k * (k - 1))))
      let (g2_0', g2_d1', r2') :=
        match r2 with
        | [] => (g2_0, g2_d1, [])
        | b2 :: rest2 =>
          let t2 := b2.mul upow
          ((g2_0.scale c).add t2, (g2_d1.scale c).add (t2.scale (Int.ofNat k)), rest2)
      match rest with
      | [] => (p0', ud1', u2d2', g2_0', g2_d1', cd * cN)
      | _ => go rest r2' (k + 1) p0' ud1' u2d2' g2_0' g2_d1' (upow.mul u) (cd * cN)
  match cc with
  | [] => (⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, 1)
  | c0 :: rest =>
    let (g2_init, r2_init) := match d2_cc with | [] => (⟨0,0⟩, []) | b :: bs => (b, bs)
    go rest r2_init 1 c0 ⟨0,0⟩ ⟨0,0⟩ g2_init ⟨0,0⟩ u 1

def computeL3GI : List GInt → Nat
  | [_, _, _, c3, c4, c5] => 6 * c3.l1Nat + 24 * c4.l1Nat + 60 * c5.l1Nat
  | [_, _, _, c3, c4, c5, c6] => 6 * c3.l1Nat + 24 * c4.l1Nat + 60 * c5.l1Nat + 120 * c6.l1Nat
  | [_, _, _, c3, c4, c5, c6, c7] => 6 * c3.l1Nat + 24 * c4.l1Nat + 60 * c5.l1Nat + 120 * c6.l1Nat + 210 * c7.l1Nat
  | _ => 0

def computeL2GI : List GInt → Nat
  | [] => 0
  | [_, _, c2, c3, c4, c5] => 2 * c2.l1Nat + 6 * c3.l1Nat + 12 * c4.l1Nat + 20 * c5.l1Nat
  | [_, _, c2, c3, c4, c5, c6] => 2 * c2.l1Nat + 6 * c3.l1Nat + 12 * c4.l1Nat + 20 * c5.l1Nat + 30 * c6.l1Nat
  | [_, _, c2, c3, c4, c5, c6, c7] => 2 * c2.l1Nat + 6 * c3.l1Nat + 12 * c4.l1Nat + 20 * c5.l1Nat + 30 * c6.l1Nat + 42 * c7.l1Nat
  | _ => 0

/-- General arc point check for degrees 5, 6, 7 with optional `skipNear1` (`‖u - 1‖ ≤ 1/5`)
    and `diskMode2` (`‖dw2‖ ≤ r2_ub / S` instead of box `hx2, hy2`). -/
def checkGenArcPt (cc d2_cc : List GInt) (L3 L2_g2 hx2 hy2 r2_ub target : Nat)
    (skipNear1 diskMode2 negHalf pNeg : Bool) (p q : Nat) : Bool × Bool :=
  let q2 := q * q
  let p2 := p * p
  let cN := q2 + p2
  let c : Int := Int.ofNat cN
  let ur : Int := if negHalf then -Int.ofNat (q2 - p2) else Int.ofNat (q2 - p2)
  let ui : Int := if (negHalf != pNeg) then -Int.ofNat (2 * p * q) else Int.ofNat (2 * p * q)
  let pmin := if p == 0 then 0 else p - 1
  let du := cdivNat (2 * q * SNat) (q2 + pmin * pmin)
  -- Optional Stage 0 skip: if entire arc lies in `‖u - 1‖ ≤ 1/5`, skip it!
  let u1_re := (ur - c).natAbs
  let u1_im := ui.natAbs
  let u1_nu := if skipNear1 then isqrtU u1_re u1_im else 0
  if skipNear1 && (u1_re * u1_re + u1_im * u1_im <= u1_nu * u1_nu) &&
     (5 * (u1_nu * SNat + du * cN) <= SNat * cN) then (true, false)
  else
    let overlaps := skipNear1 && (5 * u1_nu * SNat <= SNat * cN + 5 * du * cN)
    let (p0, ud1, u2d2, g2_0, g2_d1, cd) := evalFusedGI cc d2_cc ⟨ur, ui⟩ c
    let p0ra := p0.re.natAbs; let p0ia := p0.im.natAbs
    let p0ns := p0ra * p0ra + p0ia * p0ia
    let r := isqrtU p0ra p0ia
    if !(0 < r && p0ns <= r * r && 0 < cd) then (false, !overlaps) else
    let p0c := p0.conj
    let (ok_ng2, ebox2) :=
      if d2_cc.isEmpty then (true, 0)
      else if diskMode2 then
        let ng2 := isqrtU g2_0.re.natAbs g2_0.im.natAbs
        (g2_0.normSqNat <= ng2 * ng2, cdivNat (ng2 * r2_ub) SNat)
      else
        let q2p := p0c.mul g2_0
        (true, cdivNat (q2p.re.natAbs * hx2 + q2p.im.natAbs * hy2) (r * SNat))
    if !ok_ng2 then (false, !overlaps) else
    let base := p0ns / r
    let need := (target + 1) * cd + ebox2
    if base < need then (false, !overlaps) else
    let z1 := p0c.mul ud1
    let z2 := p0c.mul u2d2
    let t1 := z1.im.natAbs
    let z12 := z1.re + z2.re
    let t2 := if z12 <= 0 then 0 else z12.natAbs
    let du2 := du * du; let du3 := du2 * du; let du4 := du2 * du2
    let e_r := cdivNat (2 * SNat * (t1 * du) + t2 * du2) (2 * r * SNat2)
    let nd1 := ud1.l1Nat; let nd2 := u2d2.l1Nat
    let e_s3 := cdivNat ((3 * nd2 + L3 * cd) * du3) (6 * SNat3)
    let e_s4 := cdivNat ((nd1 + nd2) * du4) (8 * SNat4)
    let ec2 := if d2_cc.isEmpty then 0
      else cdivNat (g2_d1.l1Nat * r2_ub * du) SNat2 + cdivNat (L2_g2 * cd * r2_ub * du2) (2 * SNat3)
    (need + e_r + e_s3 + e_s4 + ec2 <= base, false)

def checkGenArc (cc d2_cc : List GInt) (L3 L2_g2 hx2 hy2 r2_ub target : Nat)
    (skipNear1 diskMode2 negHalf pNeg : Bool) : Nat → Nat → Nat → Bool
  | 0, p, q =>
    (checkGenArcPt cc d2_cc L3 L2_g2 hx2 hy2 r2_ub target skipNear1 diskMode2 negHalf pNeg p q).1
  | fuel + 1, p, q =>
    let (ok, abort) := checkGenArcPt cc d2_cc L3 L2_g2 hx2 hy2 r2_ub target skipNear1 diskMode2 negHalf pNeg p q
    if ok then true else if abort then false else
    checkGenArc cc d2_cc L3 L2_g2 hx2 hy2 r2_ub target skipNear1 diskMode2 negHalf pNeg fuel (2 * p - 1) (2 * q) &&
    checkGenArc cc d2_cc L3 L2_g2 hx2 hy2 r2_ub target skipNear1 diskMode2 negHalf pNeg fuel (2 * p + 1) (2 * q)

def checkCircleGen (cc d2_cc : List GInt) (hx2 hy2 r2_ub target fuel : Nat)
    (skipNear1 diskMode2 : Bool) : Bool :=
  (d2_cc.isEmpty || d2_cc.length == cc.length) &&
  schurCohnIList cc &&
  let L3 := computeL3GI cc
  let L2_g2 := computeL2GI d2_cc
  let go (nh pn : Bool) (p : Nat) :=
    checkGenArc cc d2_cc L3 L2_g2 hx2 hy2 r2_ub target skipNear1 diskMode2 nh pn fuel p 4
  go false false 1 && go false false 3 &&
  go false true  1 && go false true  3 &&
  go true  false 1 && go true  false 3 &&
  go true  true  1 && go true  true  3

-- ============================================================================
-- PART 4: OUTER BOX GEOMETRY & FIXED-POINT POLYNOMIAL BUILDERS (DEGREE n = 9)
-- ============================================================================

def boxRminSq (x y hx hy : Int) : Int :=
  let mx := if x - hx <= 0 && 0 <= x + hx then 0
            else min (Int.ofNat (x - hx).natAbs) (Int.ofNat (x + hx).natAbs)
  let my := if y - hy <= 0 && 0 <= y + hy then 0
            else min (Int.ofNat (y - hy).natAbs) (Int.ofNat (y + hy).natAbs)
  mx * mx + my * my

def boxRmaxSq (x y hx hy : Int) : Int :=
  let mx := max (Int.ofNat (x - hx).natAbs) (Int.ofNat (x + hx).natAbs)
  let my := max (Int.ofNat (y - hy).natAbs) (Int.ofNat (y + hy).natAbs)
  min (S * S) (mx * mx + my * my)

/-- Stage 1d radius cut: `‖w‖ ≤ 161 / 200 = 0.805` (`40000 * rmax^2 ≤ 25921 * S^2`). -/
def boxInR1d (x y hx hy : Int) : Bool :=
  40000 * boxRmaxSq x y hx hy <= 25921 * S * S

/-- Stage 1b radius cut: `‖w2‖ ≤ 167 / 200 = 0.835` (`40000 * rmax^2 ≤ 27889 * S^2`). -/
def boxInR1b (x y hx hy : Int) : Bool :=
  40000 * boxRmaxSq x y hx hy <= 27889 * S * S

/-- Stage 0 ball cut: `‖w - 1‖ ≤ 1 / 30` (`900 * ((|x-S|+hx)^2 + (|y|+hy)^2) ≤ S^2`). -/
def boxInStage0 (x y hx hy : Int) : Bool :=
  let dx := Int.ofNat (x - S).natAbs + hx
  let dy := Int.ofNat y.natAbs + hy
  900 * (dx * dx + dy * dy) <= S * S

/-- `C_+^{(9)}` region: `‖a‖ ≤ 1`, `0 ≤ a.im`, `161/200 < ‖a‖`, `a.re - a.im ≤ CPLUS_XMY / S`. -/
def boxOutsideCplus9 (x y hx hy : Int) : Bool :=
  (S * S < boxRminSq x y hx hy) ||
  (y + hy < 0) ||
  boxInR1d x y hx hy ||
  (CPLUS_XMY < (x - hx) - (y + hy))

def boxOutsideCminus9 (x y hx hy : Int) : Bool :=
  boxOutsideCplus9 x (-y) hx hy

def boxInsideCplus9 (x y hx hy : Int) : Bool :=
  (0 <= y - hy) && ((x + hx) - (y - hy) <= CPLUS_XMY)

/-- Self-checked 3-step Newton lower bound on `sqrt(boxRminSq x y hx hy)`. -/
def rminLbChecked (x y hx hy : Int) : Bool × Int :=
  let n := boxRminSq x y hx hy
  if n <= 0 then (true, 0)
  else
    let mx := if x - hx <= 0 && 0 <= x + hx then 0
              else min (Int.ofNat (x - hx).natAbs) (Int.ofNat (x + hx).natAbs)
    let my := if y - hy <= 0 && 0 <= y + hy then 0
              else min (Int.ofNat (y - hy).natAbs) (Int.ofNat (y + hy).natAbs)
    let x0 := mx + my
    if x0 <= 0 then (false, 0)
    else
      let x1 := (x0 + n / x0) / 2
      let x2 := if x1 <= 0 then 1 else (x1 + n / x1) / 2
      let x3 := if x2 <= 0 then 1 else (x2 + n / x2) / 2
      let r := if x3 * x3 > n then (if (x3 - 1) * (x3 - 1) > n then x3 - 2 else x3 - 1) else x3
      (0 <= r && r * r <= n, r)

@[inline] def fpMul (x y : GInt) : GInt :=
  ⟨(x.re * y.re - x.im * y.im) / S, (x.re * y.im + x.im * y.re) / S⟩

def fpPow (x : GInt) (k : Nat) : Bool × GInt × Int :=
  match k with
  | 0 => (true, ⟨S, 0⟩, 0)
  | 1 => (true, x, 0)
  | m + 1 =>
    let (okx, x_ub) := normUpperChecked x
    let rec go : Nat → GInt → Int → GInt × Int
      | 0, cur, err => (cur, err)
      | j + 1, cur, err => go j (fpMul cur x) (cdiv (err * x_ub) S + 2)
    let (cur, err) := go m x 0
    (okx, cur, err)

def fpRealPow (r : Int) (k : Nat) : Int × Int :=
  match k with
  | 0 => (S, 0)
  | 1 => (r, 0)
  | m + 1 =>
    let rec go : Nat → Int → Int → Int × Int
      | 0, cur, err => (cur, err)
      | j + 1, cur, err => go j ((cur * r) / S) (cdiv (err * r) S + 1)
    go m r 0

def approxInv (c : GInt) : Bool × GInt × Int :=
  let nsq := c.normSq
  if nsq <= 0 then (false, ⟨0, 0⟩, 0)
  else
    let z0 : GInt := ⟨(c.re * S * S) / nsq, (-c.im * S * S) / nsq⟩
    let prod := GInt.mul c z0
    let (ok, nu) := normUpperChecked ⟨S * S - prod.re, -prod.im⟩
    (ok, z0, cdiv nu S)

-- Exact degree-9 polynomial coefficients for `280 * 9 * P(1)`:
--   `A0[k] = C_P1[k] * C(5, k)`, `A1[k] = C_P1[k+1] * C(5, k)`, `A2[k] = C_P1[k+2] * C(5, k)`
def A0_9 : Nat → Int | 0 => 1260 | 1 => -2100 | 2 => 2100 | 3 => -1260 | 4 => 420 | 5 => -60 | _ => 0
def A1_9 : Nat → Int | 0 => -420 | 1 => 1050  | 2 => -1260 | 3 => 840  | 4 => -300 | 5 => 45 | _ => 0
def A2_9 : Nat → Int | 0 => 210  | 1 => -630  | 2 => 840   | 3 => -600 | 4 => 225  | 5 => -35 | _ => 0

def comb9 : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => comb9 n k + comb9 n (k + 1)

def buildP1Coeff9 (k : Nat) (c2 c3 s p : GInt) (R3 r2_ub r3_ub : Int) :
    Bool × GInt × GInt × GInt × Int :=
  let a0 := A0_9 k; let a1 := A1_9 k; let a2 := A2_9 k
  let (rk, rk_err) := fpRealPow R3 k
  let ck0 := GInt.add (GInt.add ⟨a0 * S, 0⟩ (GInt.scale a1 s)) (GInt.scale a2 p)
  let ck0_err := Int.ofNat a2.natAbs * 2
  let ck : GInt := ⟨(ck0.re * rk) / S, (ck0.im * rk) / S⟩
  let (ok1, n_ck0) := normUpperChecked ck0
  let rem1 := cdiv (ck0_err * (rk + rk_err) + n_ck0 * rk_err) S + 2
  let g2_0 := GInt.add ⟨a1 * S, 0⟩ (GInt.scale a2 c3)
  let g2 : GInt := ⟨(g2_0.re * rk) / S, (g2_0.im * rk) / S⟩
  let (ok2, n_g2_0) := normUpperChecked g2_0
  let rem2 := cdiv ((cdiv (n_g2_0 * rk_err) S + 2) * r2_ub) S
  let g3_0 := GInt.add ⟨a1 * S, 0⟩ (GInt.scale a2 c2)
  let g3 : GInt := ⟨(g3_0.re * rk) / S, (g3_0.im * rk) / S⟩
  let (ok3, n_g3_0) := normUpperChecked g3_0
  let rem3 := cdiv ((cdiv (n_g3_0 * rk_err) S + 2) * r3_ub) S
  let rem4 := cdiv (Int.ofNat a2.natAbs * (rk + rk_err) * r2_ub * r3_ub) (S * S)
  (ok1 && ok2 && ok3, ck, g2, g3, rem1 + rem2 + rem3 + rem4)

def buildP1_9 (c2 c3 : GInt) (R3 r2_ub r3_ub : Int) :
    Bool × List GInt × List GInt × List GInt × Int :=
  let s := GInt.add c2 c3
  let p := fpMul c2 c3
  let (o0, c0, d20, d30, r0) := buildP1Coeff9 0 c2 c3 s p R3 r2_ub r3_ub
  let (o1, c1, d21, d31, r1) := buildP1Coeff9 1 c2 c3 s p R3 r2_ub r3_ub
  let (o2, c2k, d22, d32, r2) := buildP1Coeff9 2 c2 c3 s p R3 r2_ub r3_ub
  let (o3, c3k, d23, d33, r3) := buildP1Coeff9 3 c2 c3 s p R3 r2_ub r3_ub
  let (o4, c4k, d24, d34, r4) := buildP1Coeff9 4 c2 c3 s p R3 r2_ub r3_ub
  let (o5, c5k, d25, d35, r5) := buildP1Coeff9 5 c2 c3 s p R3 r2_ub r3_ub
  (o0 && o1 && o2 && o3 && o4 && o5,
   [c0, c1, c2k, c3k, c4k, c5k],
   [d20, d21, d22, d23, d24, d25],
   [d30, d31, d32, d33, d34, d35],
   r0 + r1 + r2 + r3 + r4 + r5)

def buildP2Term9 (k j : Nat) (c3 c3p1 : GInt) (c3_ub c3p1_ub : Int)
    (zp : Nat → GInt × Int) : GInt × Int × GInt × Int :=
  let a0 := A0_9 k; let a1 := A1_9 k; let a2 := A2_9 k
  let (tv0, te0) :=
    if j <= k then
      let (zv, ze) := zp (k - j); let w := a0 * comb9 k j
      (GInt.scale w zv, Int.ofNat w.natAbs * ze)
    else (⟨0, 0⟩, 0)
  let (tv1, te1) :=
    if j <= k + 1 then
      let (zv, ze) := zp (k + 1 - j); let w := a1 * comb9 (k + 1) j
      (GInt.scale w (fpMul c3p1 zv), Int.ofNat w.natAbs * (cdiv (c3p1_ub * ze) S + 2))
    else (⟨0, 0⟩, 0)
  let (tv2, te2) :=
    if j <= k + 2 then
      let (zv, ze) := zp (k + 2 - j); let w := a2 * comb9 (k + 2) j
      (GInt.scale w (fpMul c3 zv), Int.ofNat w.natAbs * (cdiv (c3_ub * ze) S + 2))
    else (⟨0, 0⟩, 0)
  let (bv1, be1) :=
    if j <= k + 1 then
      let (zv, ze) := zp (k + 1 - j); let w := a1 * comb9 (k + 1) j
      (GInt.scale w zv, Int.ofNat w.natAbs * ze)
    else (⟨0, 0⟩, 0)
  let (bv2, be2) :=
    if j <= k + 2 then
      let (zv, ze) := zp (k + 2 - j); let w := a2 * comb9 (k + 2) j
      (GInt.scale w zv, Int.ofNat w.natAbs * ze)
    else (⟨0, 0⟩, 0)
  (GInt.add (GInt.add tv0 tv1) tv2, te0 + te1 + te2, GInt.add bv1 bv2, be1 + be2)

def buildP2Coeff9 (k : Nat) (c3 c3p1 z0_sq : GInt) (c3_ub c3p1_ub z0_sq_ub z0_sq_err : Int)
    (zp : Nat → GInt × Int) (dzp : Nat → Int) (R3 r2_ub r3_ub dz_quad : Int) :
    Bool × GInt × GInt × GInt × Int :=
  let (rk, rk_err) := fpRealPow R3 k
  let rk_ub := rk + rk_err
  let (t0, te0, b0, be0) := buildP2Term9 k 0 c3 c3p1 c3_ub c3p1_ub zp
  let (t1, te1, _, _) := buildP2Term9 k 1 c3 c3p1 c3_ub c3p1_ub zp
  let ck : GInt := ⟨(t0.re * rk) / S, (t0.im * rk) / S⟩
  let (ok_t0, n_t0) := normUpperChecked t0
  let rem_c := cdiv (te0 * rk_ub + n_t0 * rk_err) S + 2
  let t1z2 := fpMul (GInt.scale (-1) t1) z0_sq
  let (ok_t1, t1_ub) := normUpperChecked t1
  let t1z2_err := cdiv (te1 * z0_sq_ub + (t1_ub + te1) * z0_sq_err) S + 2
  let g2 : GInt := ⟨(t1z2.re * rk) / S, (t1z2.im * rk) / S⟩
  let (ok_t1z2, n_t1z2) := normUpperChecked t1z2
  let rem_g2 := cdiv ((cdiv (t1z2_err * rk_ub + n_t1z2 * rk_err) S + 2) * r2_ub) S
  let g3 : GInt := ⟨(b0.re * rk) / S, (b0.im * rk) / S⟩
  let (ok_b0, n_b0) := normUpperChecked b0
  let rem_g3 := cdiv ((cdiv (be0 * rk_ub + n_b0 * rk_err) S + 2) * r3_ub) S
  let rec sumRem : Nat → Bool → Int → Bool × Int
    | 0, okAcc, remAcc => (okAcc, remAcc)
    | n + 1, okAcc, remAcc =>
      let j := n + 1
      let (tj, tej, bj, bej) := buildP2Term9 k j c3 c3p1 c3_ub c3p1_ub zp
      let (ok_tj, ntj) := normUpperChecked tj
      let (ok_bj, nbj) := normUpperChecked bj
      let addT := if 2 <= j then cdiv ((ntj + tej) * dzp j) S else 0
      let addB := cdiv ((nbj + bej) * r3_ub * dzp j) (S * S)
      sumRem n (okAcc && ok_tj && ok_bj) (remAcc + addT + addB)
  let (ok_rem, rem_hi) := sumRem (k + 2) true (cdiv ((t1_ub + te1) * dz_quad) S)
  let rem_tot := rem_c + rem_g2 + rem_g3 + cdiv (rem_hi * rk_ub) S
  (ok_t0 && ok_t1 && ok_t1z2 && ok_b0 && ok_rem, ck, g2, g3, rem_tot)

def buildP2_9 (c2 c3 : GInt) (R3 r2_ub r3_ub r2_min : Int) :
    Bool × List GInt × List GInt × List GInt × Int :=
  if r2_min <= 0 then (false, [], [], [], 0) else
  let (ok_inv, z0, eta_ub) := approxInv c2
  let (ok_z0, z0_ub) := normUpperChecked z0
  let xi_ub := eta_ub + cdiv (r2_ub * z0_ub) S
  let dz_max := cdiv (xi_ub * S) r2_min
  let dz_quad := cdiv (eta_ub * z0_ub) S + cdiv (xi_ub * xi_ub) r2_min
  let (ok_p2, z0_2, e_z0_2) := fpPow z0 2
  let (ok_p3, z0_3, e_z0_3) := fpPow z0 3
  let (ok_p4, z0_4, e_z0_4) := fpPow z0 4
  let (ok_p5, z0_5, e_z0_5) := fpPow z0 5
  let (ok_p6, z0_6, e_z0_6) := fpPow z0 6
  let (ok_p7, z0_7, e_z0_7) := fpPow z0 7
  let getZP : Nat → GInt × Int
    | 0 => (⟨S, 0⟩, 0) | 1 => (z0, 0) | 2 => (z0_2, e_z0_2) | 3 => (z0_3, e_z0_3)
    | 4 => (z0_4, e_z0_4) | 5 => (z0_5, e_z0_5) | 6 => (z0_6, e_z0_6) | _ => (z0_7, e_z0_7)
  let dz1 := dz_max
  let dz2 := cdiv (dz1 * dz_max) S
  let dz3 := cdiv (dz2 * dz_max) S
  let dz4 := cdiv (dz3 * dz_max) S
  let dz5 := cdiv (dz4 * dz_max) S
  let dz6 := cdiv (dz5 * dz_max) S
  let dz7 := cdiv (dz6 * dz_max) S
  let getDZP : Nat → Int
    | 0 => S | 1 => dz1 | 2 => dz2 | 3 => dz3 | 4 => dz4 | 5 => dz5 | 6 => dz6 | _ => dz7
  let c3p1 := GInt.add ⟨S, 0⟩ c3
  let (ok_c3, c3_ub) := normUpperChecked c3
  let (ok_c3p1, c3p1_ub) := normUpperChecked c3p1
  let (ok_z2, z0_sq_ub) := normUpperChecked z0_2
  let ok_base := ok_inv && ok_z0 && ok_p2 && ok_p3 && ok_p4 && ok_p5 && ok_p6 && ok_p7 && ok_c3 && ok_c3p1 && ok_z2
  let (o0, c0, d20, d30, r0) := buildP2Coeff9 0 c3 c3p1 z0_2 c3_ub c3p1_ub z0_sq_ub e_z0_2 getZP getDZP R3 r2_ub r3_ub dz_quad
  let (o1, c1, d21, d31, r1) := buildP2Coeff9 1 c3 c3p1 z0_2 c3_ub c3p1_ub z0_sq_ub e_z0_2 getZP getDZP R3 r2_ub r3_ub dz_quad
  let (o2, c2k, d22, d32, r2) := buildP2Coeff9 2 c3 c3p1 z0_2 c3_ub c3p1_ub z0_sq_ub e_z0_2 getZP getDZP R3 r2_ub r3_ub dz_quad
  let (o3, c3k, d23, d33, r3) := buildP2Coeff9 3 c3 c3p1 z0_2 c3_ub c3p1_ub z0_sq_ub e_z0_2 getZP getDZP R3 r2_ub r3_ub dz_quad
  let (o4, c4k, d24, d34, r4) := buildP2Coeff9 4 c3 c3p1 z0_2 c3_ub c3p1_ub z0_sq_ub e_z0_2 getZP getDZP R3 r2_ub r3_ub dz_quad
  let (o5, c5k, d25, d35, r5) := buildP2Coeff9 5 c3 c3p1 z0_2 c3_ub c3p1_ub z0_sq_ub e_z0_2 getZP getDZP R3 r2_ub r3_ub dz_quad
  (ok_base && o0 && o1 && o2 && o3 && o4 && o5,
   [c0, c1, c2k, c3k, c4k, c5k],
   [d20, d21, d22, d23, d24, d25],
   [d30, d31, d32, d33, d34, d35],
   r0 + r1 + r2 + r3 + r4 + r5)

/-- Coefficient-level helper for `buildQ3Pure_9` (`u_i = z_i / w_3 ∈ D(0, 1)`). -/
def buildQ3PureCoeff9 (k : Nat) (c2 c2p1 z0 z0_2 : GInt)
    (c2_ub z0_ub z0_2_ub e_z0_2 r2_ub r3_ub dz_max dz_quad dz_sq : Int) :
    Bool × GInt × GInt × GInt × Int :=
  let a0 := A0_9 k; let a1 := A1_9 k; let a2 := A2_9 k
  let a1_abs := Int.ofNat a1.natAbs
  let a2_abs := Int.ofNat a2.natAbs
  let t0 := GInt.add (GInt.add ⟨a0 * S, 0⟩ (GInt.scale a1 (fpMul c2p1 z0)))
                     (GInt.scale a2 (fpMul c2 z0_2))
  let t0_err := a1_abs * 2 + a2_abs * (cdiv (c2_ub * e_z0_2) S + 2)
  let g2 := GInt.add (GInt.scale a1 z0) (GInt.scale a2 z0_2)
  let rem_g2 := cdiv (a2_abs * e_z0_2 * r2_ub) S
  let t1 := GInt.add (GInt.scale a1 c2p1) (GInt.scale (2 * a2) (fpMul c2 z0))
  let t1_err := 2 * a2_abs * 2
  let (ok_t1, t1_ub) := normUpperChecked t1
  let g3 := fpMul (GInt.scale (-1) t1) z0_2
  let rem_g3 := cdiv ((cdiv (t1_err * z0_2_ub + (t1_ub + t1_err) * e_z0_2) S + 2) * r3_ub) S
  let rem_q := cdiv ((t1_ub + t1_err) * dz_quad) S
  let rem_s := cdiv (a2_abs * c2_ub * dz_sq) S
  let b1_ub := a1_abs * S + 2 * a2_abs * z0_ub
  let rem_c1 := cdiv (cdiv (b1_ub * r2_ub) S * dz_max) S
  let rem_c2 := cdiv (a2_abs * r2_ub * dz_sq) S
  (ok_t1, t0, g2, g3, t0_err + rem_g2 + rem_g3 + rem_q + rem_s + rem_c1 + rem_c2)

/-- Pure-`Q3` builder under the exact change of variables `u_i = z_i / w_3 ∈ D(0, 1)`.
    Coefficient of `u^k` is `A0[k] + A1[k]*(1+w2)*w3⁻¹ + A2[k]*w2*w3⁻²` (quadratic in `w3⁻¹`!). -/
def buildQ3Pure_9 (c2 c3 : GInt) (r2_ub r3_ub r3_min : Int) :
    Bool × List GInt × List GInt × List GInt × Int :=
  if r3_min <= 0 then (false, [], [], [], 0) else
  let (ok_inv, z0, eta_ub) := approxInv c3
  let (ok_z0, z0_ub) := normUpperChecked z0
  let xi_ub := eta_ub + cdiv (r3_ub * z0_ub) S
  let dz_max := cdiv (xi_ub * S) r3_min
  let dz_quad := cdiv (eta_ub * z0_ub) S + cdiv (xi_ub * xi_ub) r3_min
  let dz_sq := cdiv (dz_max * dz_max) S
  let (ok_p2, z0_2, e_z0_2) := fpPow z0 2
  let (ok_z2, z0_2_ub) := normUpperChecked z0_2
  let c2p1 := GInt.add ⟨S, 0⟩ c2
  let (ok_c2, c2_ub) := normUpperChecked c2
  let ok_base := ok_inv && ok_z0 && ok_p2 && ok_z2 && ok_c2
  let (o0, c0, d20, d30, r0) := buildQ3PureCoeff9 0 c2 c2p1 z0 z0_2 c2_ub z0_ub z0_2_ub e_z0_2 r2_ub r3_ub dz_max dz_quad dz_sq
  let (o1, c1, d21, d31, r1) := buildQ3PureCoeff9 1 c2 c2p1 z0 z0_2 c2_ub z0_ub z0_2_ub e_z0_2 r2_ub r3_ub dz_max dz_quad dz_sq
  let (o2, c2k, d22, d32, r2) := buildQ3PureCoeff9 2 c2 c2p1 z0 z0_2 c2_ub z0_ub z0_2_ub e_z0_2 r2_ub r3_ub dz_max dz_quad dz_sq
  let (o3, c3k, d23, d33, r3) := buildQ3PureCoeff9 3 c2 c2p1 z0 z0_2 c2_ub z0_ub z0_2_ub e_z0_2 r2_ub r3_ub dz_max dz_quad dz_sq
  let (o4, c4k, d24, d34, r4) := buildQ3PureCoeff9 4 c2 c2p1 z0 z0_2 c2_ub z0_ub z0_2_ub e_z0_2 r2_ub r3_ub dz_max dz_quad dz_sq
  let (o5, c5k, d25, d35, r5) := buildQ3PureCoeff9 5 c2 c2p1 z0 z0_2 c2_ub z0_ub z0_2_ub e_z0_2 r2_ub r3_ub dz_max dz_quad dz_sq
  (ok_base && o0 && o1 && o2 && o3 && o4 && o5,
   [c0, c1, c2k, c3k, c4k, c5k],
   [d20, d21, d22, d23, d24, d25],
   [d30, d31, d32, d33, d34, d35],
   r0 + r1 + r2 + r3 + r4 + r5)

def combineList (a : GInt) (xs ys : List GInt) : List GInt :=
  List.zipWith (fun x y => GInt.add x (GInt.mul a y)) xs ys

def checkTwoVarLeaf9 (x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int) (a1 a2 a3 : GInt) (fuel : Nat) : Bool :=
  if hx2 < 0 || hy2 < 0 || hx3 < 0 || hy3 < 0 then false else
  let c2 : GInt := ⟨x2, y2⟩
  let c3 : GInt := ⟨x3, y3⟩
  let mx3 := max (Int.ofNat (x3 - hx3).natAbs) (Int.ofNat (x3 + hx3).natAbs)
  let my3 := max (Int.ofNat (y3 - hy3).natAbs) (Int.ofNat (y3 + hy3).natAbs)
  let (ok_R3, r3_raw) := normUpperChecked ⟨mx3, my3⟩
  let R3 := min S r3_raw
  let (ok_r2u, r2_ub) := normUpperChecked ⟨hx2, hy2⟩
  let (ok_r3u, r3_ub) := normUpperChecked ⟨hx3, hy3⟩
  let (ok_r2m, r2_min) := rminLbChecked x2 y2 hx2 hy2
  let (ok_r3m, r3_min) := rminLbChecked x3 y3 hx3 hy3
  let nz1 := !(a1.re == 0 && a1.im == 0)
  let nz2 := !(a2.re == 0 && a2.im == 0)
  let nz3 := !(a3.re == 0 && a3.im == 0)
  if !(ok_R3 && ok_r2u && ok_r3u && ok_r2m && ok_r3m) || R3 <= 0 then false
  else if (nz2 && r2_min < S / 2) || (nz3 && r3_min < S / 2) then false
  else
    let z6 : List GInt := [⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩]
    let (ok1, cc1, d2_1, d3_1, rem1) :=
      if nz1 then
        let (okp, c1, g2, g3, r1) := buildP1_9 c2 c3 R3 r2_ub r3_ub
        let (oka, na) := normUpperChecked a1
        (okp && oka, combineList a1 z6 c1, combineList a1 z6 g2, combineList a1 z6 g3, na * r1)
      else (true, z6, z6, z6, 0)
    let (ok2, cc2, d2_2, d3_2, rem2) :=
      if nz2 then
        let (okp, c2p, g2, g3, r2) := buildP2_9 c2 c3 R3 r2_ub r3_ub r2_min
        let (oka, na) := normUpperChecked a2
        (okp && oka, combineList a2 cc1 c2p, combineList a2 d2_1 g2, combineList a2 d3_1 g3, rem1 + na * r2)
      else (true, cc1, d2_1, d3_1, rem1)
    let (ok3, cc3, d2_3, d3_3, rem3) :=
      if nz3 then
        let (okp, c3p, g3, g2, r3m) := buildP2_9 c3 c2 R3 r3_ub r2_ub r3_min
        let (oka, na) := normUpperChecked a3
        (okp && oka, combineList a3 cc2 c3p, combineList a3 d2_2 g2, combineList a3 d3_2 g3, rem2 + na * r3m)
      else (true, cc2, d2_2, d3_2, rem2)
    let (ok_s1, a1S) := normUpperChecked ⟨a1.re * S, a1.im * S⟩
    let (ok_s2, a2S) := normUpperChecked ⟨a2.re * S, a2.im * S⟩
    let (ok_s3, a3S) := normUpperChecked ⟨a3.re * S, a3.im * S⟩
    let target := 280 * (a1S + a2S + a3S)
    match cc3, d2_3, d3_3 with
    | [c0,c1,c2k,c3k,c4k,c5k], [g0,g1,g2k,g3k,g4k,g5k], [h0,h1,h2k,h3k,h4k,h5k] =>
      ok1 && ok2 && ok3 && ok_s1 && ok_s2 && ok_s3 && (0 <= rem3) && (0 <= target) &&
      checkCircle5 c0 c1 c2k c3k c4k c5k g0 g1 g2k g3k g4k g5k h0 h1 h2k h3k h4k h5k
        hx2.natAbs hy2.natAbs r2_ub.natAbs hx3.natAbs hy3.natAbs r3_ub.natAbs
        rem3.natAbs target.natAbs fuel
    | _, _, _ => false

def checkTwoVarLeafQ3 (x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int) (fuel : Nat) : Bool :=
  if hx2 < 0 || hy2 < 0 || hx3 < 0 || hy3 < 0 then false else
  let (ok_r2u, r2_ub) := normUpperChecked ⟨hx2, hy2⟩
  let (ok_r3u, r3_ub) := normUpperChecked ⟨hx3, hy3⟩
  let (ok_r3m, r3_min) := rminLbChecked x3 y3 hx3 hy3
  if !(ok_r2u && ok_r3u && ok_r3m) || r3_min < S / 2 then false else
  let (okp, cc, d2, d3, rem) := buildQ3Pure_9 ⟨x2, y2⟩ ⟨x3, y3⟩ r2_ub r3_ub r3_min
  match cc, d2, d3 with
  | [c0,c1,c2k,c3k,c4k,c5k], [g0,g1,g2k,g3k,g4k,g5k], [h0,h1,h2k,h3k,h4k,h5k] =>
    okp && (0 <= rem) &&
    checkCircle5 c0 c1 c2k c3k c4k c5k g0 g1 g2k g3k g4k g5k h0 h1 h2k h3k h4k h5k
      hx2.natAbs hy2.natAbs r2_ub.natAbs hx3.natAbs hy3.natAbs r3_ub.natAbs
      rem.natAbs (280 * SNat) fuel
  | _, _, _ => false

-- ============================================================================
-- PART 5: STAGE 0, 1b, 1c, 1d, DOUBLE-CRIT, AND TWO-VAR INDUCTIVE TREES
-- ============================================================================

def H9A_l : List Int := [1260, -2520, 3150, -2520, 1260, -360, 45]
def H9B_l : List Int := [-420, 1260, -1890, 1680, -900, 270, -35]

/-- Stage 0 Box (`‖a - 1‖ ≤ 1/30, ‖v‖ = 1, ‖v - 1‖ ≥ 1/5`) in 1 leaf! -/
def checkStage0Box : Bool :=
  let cc : List GInt := ([840, -1260, 1260, -840, 360, -90, 10] : List Int).map (fun c => ⟨c * S, 0⟩)
  let d2 : List GInt := H9B_l.map (fun c => ⟨c * S, 0⟩)
  let r2_ub := cdivNat SNat 30
  checkCircleGen cc d2 0 0 r2_ub (280 * SNat) 8 true true

/-- Stage 0 at `a = 1` (`‖v - 1‖ ≥ 1/5`) in 1 leaf! -/
def checkStage0A1 : Bool :=
  let cc : List GInt := ([840, -1260, 1260, -840, 360, -90, 10] : List Int).map (fun c => ⟨c * S, 0⟩)
  checkCircleGen cc [] 0 0 0 (280 * SNat) 6 true false

/-- Stage 1b (`‖w_k‖ ≤ 167 / 200` for all `k = 1..7`, degree-7 `G_9((167/200) u)`): 1 leaf! -/
def checkStage1b : Bool :=
  let g9 : List Int := [1260, -2940, 4410, -4410, 2940, -1260, 315, -35]
  let rec scalePows (p167 p200 : Int) : List Int → List GInt
    | [] => []
    | c :: rest => ⟨c * p167 * p200 * S, 0⟩ :: scalePows (p167 * 167) (p200 / 200) rest
  let cc := scalePows 1 (200 ^ 7) g9
  checkCircleGen cc [] 0 0 0 (280 * (200 ^ 7) * SNat) 5 false false

/-- Stage 1d (`‖w_1‖ ≤ 1, 0 ≤ w_1.im, ‖v‖ ≤ 161 / 200`): exact degree-6 `200^6 * H_9(w_1, (161/200) u)`. -/
def checkStage1dLeaf (x y hx hy : Int) (fuel : Nat) : Bool :=
  if hx < 0 || hy < 0 then false else
  let (okr, r2_ub) := normUpperChecked ⟨hx, hy⟩
  let rec mkCC (p161 p200 : Int) : List Int → List Int → List GInt × List GInt
    | a :: as, b :: bs =>
      let w := p161 * p200
      let (cs, ds) := mkCC (p161 * 161) (p200 / 200) as bs
      (⟨(a * S + b * x) * w, b * y * w⟩ :: cs, ⟨b * S * w, 0⟩ :: ds)
    | _, _ => ([], [])
  let (cc, d2) := mkCC 1 (200 ^ 6) H9A_l H9B_l
  okr && checkCircleGen cc d2 hx.natAbs hy.natAbs r2_ub.natAbs (280 * (200 ^ 6) * SNat) fuel false false

/-- DoubleCrit (`w_0 = w_1 = 1, w_2 ∈ D \ B(1, 1/30), 0 ≤ w_2.im, ‖v‖ ≤ 1`): degree-5 `Q_1`. -/
def checkDoubleCritLeaf (x y hx hy : Int) (fuel : Nat) : Bool :=
  if hx < 0 || hy < 0 then false else
  let (okr, r2_ub) := normUpperChecked ⟨hx, hy⟩
  let c0 : List Int := [840, -1050, 840, -420, 120, -15]
  let c1 : List Int := [-210, 420, -420, 240, -75, 10]
  let cc := List.zipWith (fun a b => ⟨a * S + b * x, b * y⟩) c0 c1
  let d2 := c1.map (fun b => ⟨b * S, 0⟩)
  okr && checkCircleGen cc d2 hx.natAbs hy.natAbs r2_ub.natAbs (280 * SNat) fuel false false

/-- Stage 1c (`a ∈ D \ C_+^{(9)}, 0 ≤ a.im, 161/200 < ‖a‖, ‖a - 1‖ > 1/30`): degree-6 `H_9(a, v)`. -/
def checkStage1cLeaf (x y hx hy : Int) (fuel : Nat) : Bool :=
  if hx < 0 || hy < 0 then false else
  let (okr, r2_ub) := normUpperChecked ⟨hx, hy⟩
  let cc := List.zipWith (fun a b => ⟨a * S + b * x, b * y⟩) H9A_l H9B_l
  let d2 := H9B_l.map (fun b => ⟨b * S, 0⟩)
  okr && checkCircleGen cc d2 hx.natAbs hy.natAbs r2_ub.natAbs (280 * SNat) fuel false false

inductive CertTree2D where
  | skip
  | leaf (fuel : Nat)
  | splitX (left right : CertTree2D)
  | splitY (bot top : CertTree2D)
  deriving Repr

def checkStage1dTree (x y hx hy : Int) : CertTree2D → Bool
  | .skip => (S * S < boxRminSq x y hx hy) || (y + hy < 0)
  | .leaf fuel => checkStage1dLeaf x y hx hy fuel
  | .splitX l r =>
    let hx2 := hx / 2
    (2 * hx2 == hx) && checkStage1dTree (x - hx2) y hx2 hy l && checkStage1dTree (x + hx2) y hx2 hy r
  | .splitY b t =>
    let hy2 := hy / 2
    (2 * hy2 == hy) && checkStage1dTree x (y - hy2) hx hy2 b && checkStage1dTree x (y + hy2) hx hy2 t

def checkDoubleCritTree (x y hx hy : Int) : CertTree2D → Bool
  | .skip => (S * S < boxRminSq x y hx hy) || (y + hy < 0) || boxInStage0 x y hx hy
  | .leaf fuel => checkDoubleCritLeaf x y hx hy fuel
  | .splitX l r =>
    let hx2 := hx / 2
    (2 * hx2 == hx) && checkDoubleCritTree (x - hx2) y hx2 hy l && checkDoubleCritTree (x + hx2) y hx2 hy r
  | .splitY b t =>
    let hy2 := hy / 2
    (2 * hy2 == hy) && checkDoubleCritTree x (y - hy2) hx hy2 b && checkDoubleCritTree x (y + hy2) hx hy2 t

def checkStage1cTree (x y hx hy : Int) : CertTree2D → Bool
  | .skip =>
    (S * S < boxRminSq x y hx hy) || (y + hy < 0) ||
    boxInR1d x y hx hy || boxInStage0 x y hx hy || boxInsideCplus9 x y hx hy
  | .leaf fuel => checkStage1cLeaf x y hx hy fuel
  | .splitX l r =>
    let hx2 := hx / 2
    (2 * hx2 == hx) && checkStage1cTree (x - hx2) y hx2 hy l && checkStage1cTree (x + hx2) y hx2 hy r
  | .splitY b t =>
    let hy2 := hy / 2
    (2 * hy2 == hy) && checkStage1cTree x (y - hy2) hx hy2 b && checkStage1cTree x (y + hy2) hx hy2 t

/-- 4D Two-Variable Hybrid Certificate Tree (supports BOTH `R_3` linear combos AND pure `Q_3`!). -/
inductive TwoVarTree where
  | skip
  | leaf (a1 a2 a3 : GInt) (fuel : Nat)
  | leafQ3 (fuel : Nat)
  | splitX2 (left right : TwoVarTree)
  | splitY2 (bot top : TwoVarTree)
  | splitX3 (left right : TwoVarTree)
  | splitY3 (bot top : TwoVarTree)
  deriving Repr

def checkTwoVarTree (stage3 : Bool) (x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int) : TwoVarTree → Bool
  | .skip =>
    boxOutsideCplus9 x2 y2 hx2 hy2 ||
    boxInR1b x2 y2 hx2 hy2 ||
    (if stage3 then boxOutsideCplus9 x3 y3 hx3 hy3 else boxOutsideCminus9 x3 y3 hx3 hy3) ||
    (boxRmaxSq x2 y2 hx2 hy2 < boxRminSq x3 y3 hx3 hy3)
  | .leaf a1 a2 a3 fuel => checkTwoVarLeaf9 x2 y2 hx2 hy2 x3 y3 hx3 hy3 a1 a2 a3 fuel
  | .leafQ3 fuel => checkTwoVarLeafQ3 x2 y2 hx2 hy2 x3 y3 hx3 hy3 fuel
  | .splitX2 l r =>
    let h := hx2 / 2
    (2 * h == hx2) && checkTwoVarTree stage3 (x2 - h) y2 h hy2 x3 y3 hx3 hy3 l &&
      checkTwoVarTree stage3 (x2 + h) y2 h hy2 x3 y3 hx3 hy3 r
  | .splitY2 b t =>
    let h := hy2 / 2
    (2 * h == hy2) && checkTwoVarTree stage3 x2 (y2 - h) hx2 h x3 y3 hx3 hy3 b &&
      checkTwoVarTree stage3 x2 (y2 + h) hx2 h x3 y3 hx3 hy3 t
  | .splitX3 l r =>
    let h := hx3 / 2
    (2 * h == hx3) && checkTwoVarTree stage3 x2 y2 hx2 hy2 (x3 - h) y3 h hy3 l &&
      checkTwoVarTree stage3 x2 y2 hx2 hy2 (x3 + h) y3 h hy3 r
  | .splitY3 b t =>
    let h := hy3 / 2
    (2 * h == hy3) && checkTwoVarTree stage3 x2 y2 hx2 hy2 x3 (y3 - h) hx3 h b &&
      checkTwoVarTree stage3 x2 y2 hx2 hy2 x3 (y3 + h) hx3 h t

-- O(1) modular tree combiners for parallel shard compilation
theorem combine_splitX2 {s : Bool} {x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int} {l r : TwoVarTree}
    (hh : (2 * (hx2 / 2) == hx2) = true)
    (hl : checkTwoVarTree s (x2 - hx2 / 2) y2 (hx2 / 2) hy2 x3 y3 hx3 hy3 l = true)
    (hr : checkTwoVarTree s (x2 + hx2 / 2) y2 (hx2 / 2) hy2 x3 y3 hx3 hy3 r = true) :
    checkTwoVarTree s x2 y2 hx2 hy2 x3 y3 hx3 hy3 (.splitX2 l r) = true := by
  simp only [checkTwoVarTree, hh, hl, hr, Bool.and_self]

theorem combine_splitY2 {s : Bool} {x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int} {b t : TwoVarTree}
    (hh : (2 * (hy2 / 2) == hy2) = true)
    (hb : checkTwoVarTree s x2 (y2 - hy2 / 2) hx2 (hy2 / 2) x3 y3 hx3 hy3 b = true)
    (ht : checkTwoVarTree s x2 (y2 + hy2 / 2) hx2 (hy2 / 2) x3 y3 hx3 hy3 t = true) :
    checkTwoVarTree s x2 y2 hx2 hy2 x3 y3 hx3 hy3 (.splitY2 b t) = true := by
  simp only [checkTwoVarTree, hh, hb, ht, Bool.and_self]

theorem combine_splitX3 {s : Bool} {x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int} {l r : TwoVarTree}
    (hh : (2 * (hx3 / 2) == hx3) = true)
    (hl : checkTwoVarTree s x2 y2 hx2 hy2 (x3 - hx3 / 2) y3 (hx3 / 2) hy3 l = true)
    (hr : checkTwoVarTree s x2 y2 hx2 hy2 (x3 + hx3 / 2) y3 (hx3 / 2) hy3 r = true) :
    checkTwoVarTree s x2 y2 hx2 hy2 x3 y3 hx3 hy3 (.splitX3 l r) = true := by
  simp only [checkTwoVarTree, hh, hl, hr, Bool.and_self]

theorem combine_splitY3 {s : Bool} {x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int} {b t : TwoVarTree}
    (hh : (2 * (hy3 / 2) == hy3) = true)
    (hb : checkTwoVarTree s x2 y2 hx2 hy2 x3 (y3 - hy3 / 2) hx3 (hy3 / 2) b = true)
    (ht : checkTwoVarTree s x2 y2 hx2 hy2 x3 (y3 + hy3 / 2) hx3 (hy3 / 2) t = true) :
    checkTwoVarTree s x2 y2 hx2 hy2 x3 y3 hx3 hy3 (.splitY3 b t) = true := by
  simp only [checkTwoVarTree, hh, hb, ht, Bool.and_self]

end DualSmale
