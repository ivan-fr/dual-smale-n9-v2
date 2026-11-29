/-
  DualSmale9/CertEngine.lean

  Formal complex semantics and ZERO-trigonometry soundness proofs for the pure-kernel
  checkers in `DualSmale9/PureKernel.lean`:
    * `schurCohnI4/5/6/7_sound`, `schurCohnIList_sound`
    * Pure-algebra stereographic unit-circle covering (`stereoMap`, `stereoMap_norm_one`,
      `stereoMap_chord_bound`, `unit_circle_eq_stereoMap`) — ZERO `sin`/`cos`/`arctan`!
    * `checkCircle5_sound`: universal soundness for Stage 2 & Stage 3 degree-5 leaves
      (both `.leaf` and `.leafQ3`), including homotopy zero-freeness onto `‖u‖ ≤ 1`.
    * `checkCircleGen_sound` & `checkCircleGen_bdy_sound`: universal soundness for Stage 0
      (`skipNear1`, `diskMode2`), Stage 1b (deg 7), Stage 1c (deg 6), Stage 1d (deg 6),
      and DoubleCrit (deg 5).
-/

import DualSmale9.PureKernel
import DualSmale9.SchurCohn

open scoped BigOperators
open Complex Metric Set

namespace DualSmale

lemma S_pos_R : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num
lemma S_ne_C : (S : ℂ) ≠ 0 := by unfold S; norm_num
lemma SNat_eq_S : (SNat : ℝ) = (S : ℝ) := by unfold SNat S; norm_num
lemma SNat_pos_R : (0 : ℝ) < (SNat : ℝ) := by unfold SNat; norm_num
lemma SNat_pos : (0 : Nat) < SNat := by unfold SNat; omega

-- ============================================================================
-- PART 1: GInt SEMANTICS AND INTEGER/NAT DIVISION LEMMAS
-- ============================================================================

noncomputable def GInt.toComplex (g : GInt) : ℂ :=
  ((g.re : ℝ) : ℂ) + ((g.im : ℝ) : ℂ) * Complex.I

noncomputable def GInt.toScaled (g : GInt) : ℂ :=
  g.toComplex / (S : ℂ)

@[simp] lemma GInt.toComplex_re (g : GInt) : g.toComplex.re = (g.re : ℝ) := by
  simp [GInt.toComplex]

@[simp] lemma GInt.toComplex_im (g : GInt) : g.toComplex.im = (g.im : ℝ) := by
  simp [GInt.toComplex]

lemma GInt.toScaled_re (g : GInt) : g.toScaled.re = (g.re : ℝ) / (S : ℝ) := by
  simp [GInt.toScaled, GInt.toComplex, Complex.div_ofReal_re]

lemma GInt.toScaled_im (g : GInt) : g.toScaled.im = (g.im : ℝ) / (S : ℝ) := by
  simp [GInt.toScaled, GInt.toComplex, Complex.div_ofReal_im]

lemma GInt.toComplex_add (a b : GInt) : (GInt.add a b).toComplex = a.toComplex + b.toComplex := by
  apply Complex.ext <;> simp [GInt.add, GInt.toComplex]

lemma GInt.toComplex_sub (a b : GInt) : (GInt.sub a b).toComplex = a.toComplex - b.toComplex := by
  apply Complex.ext <;> simp [GInt.sub, GInt.toComplex]

lemma GInt.toComplex_mul (a b : GInt) : (GInt.mul a b).toComplex = a.toComplex * b.toComplex := by
  apply Complex.ext <;> simp [GInt.mul, GInt.toComplex]

lemma GInt.toComplex_conj (a : GInt) : (GInt.conj a).toComplex = starRingEnd ℂ a.toComplex := by
  apply Complex.ext <;> simp [GInt.conj, GInt.toComplex]

lemma GInt.toComplex_scale (k : Int) (a : GInt) :
    (GInt.scale k a).toComplex = ((k : ℝ) : ℂ) * a.toComplex := by
  apply Complex.ext <;> simp [GInt.scale, GInt.toComplex]

lemma GInt.normSq_toReal (a : GInt) : (a.normSq : ℝ) = ‖a.toComplex‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [GInt.normSq, GInt.toComplex]

lemma GInt.normSqNat_toReal (a : GInt) : (a.normSqNat : ℝ) = ‖a.toComplex‖ ^ 2 := by
  rw [← GInt.normSq_toReal]
  unfold GInt.normSqNat GInt.normSq
  have hr : ((a.re.natAbs : ℝ)) ^ 2 = (a.re : ℝ) ^ 2 := by
    have h1 : (Int.ofNat a.re.natAbs : Int) ^ 2 = a.re ^ 2 := by
      simpa [sq] using Int.natAbs_mul_self (a := a.re)
    have h2 := congrArg (Int.cast (R := ℝ)) h1
    simpa using h2
  have hi : ((a.im.natAbs : ℝ)) ^ 2 = (a.im : ℝ) ^ 2 := by
    have h1 : (Int.ofNat a.im.natAbs : Int) ^ 2 = a.im ^ 2 := by
      simpa [sq] using Int.natAbs_mul_self (a := a.im)
    have h2 := congrArg (Int.cast (R := ℝ)) h1
    simpa using h2
  push_cast
  linear_combination hr + hi

lemma GInt.norm_lt_of_normSqNat_lt {a b : GInt} (h : a.normSqNat < b.normSqNat) :
    ‖a.toComplex‖ < ‖b.toComplex‖ := by
  have hR : (a.normSqNat : ℝ) < (b.normSqNat : ℝ) := Nat.cast_lt.mpr h
  rw [GInt.normSqNat_toReal, GInt.normSqNat_toReal] at hR
  nlinarith [norm_nonneg a.toComplex, norm_nonneg b.toComplex]

lemma GInt.norm_le_l1Nat (a : GInt) : ‖a.toComplex‖ ≤ (a.l1Nat : ℝ) := by
  have hsq : ‖a.toComplex‖ ^ 2 ≤ (a.l1Nat : ℝ) ^ 2 := by
    rw [← GInt.normSqNat_toReal]
    unfold GInt.normSqNat GInt.l1Nat
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) a.re.natAbs, Nat.cast_nonneg (α := ℝ) a.im.natAbs]
  nlinarith [norm_nonneg a.toComplex, Nat.cast_nonneg (α := ℝ) a.l1Nat]

lemma norm_toScaled (g : GInt) : ‖g.toScaled‖ = ‖g.toComplex‖ / (S : ℝ) := by
  unfold GInt.toScaled
  rw [norm_div]
  have hS : ‖(S : ℂ)‖ = (S : ℝ) := by
    have : (S : ℂ) = ((S : ℝ) : ℂ) := by norm_cast
    rw [this, Complex.norm_real, Real.norm_of_nonneg (le_of_lt S_pos_R)]
  rw [hS]

lemma normUpperChecked_sound {g : GInt} {n : Int}
    (h : (normUpperChecked g).1 = true) (hn : (normUpperChecked g).2 = n) :
    ‖g.toComplex‖ ≤ (n : ℝ) ∧ 0 ≤ (n : ℝ) := by
  unfold normUpperChecked at h hn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  subst hn
  have hnn : (0 : ℝ) ≤ (normUpper g.re g.im : ℝ) := by exact_mod_cast h.1
  have hsq : ‖g.toComplex‖ ^ 2 ≤ (normUpper g.re g.im : ℝ) ^ 2 := by
    rw [← GInt.normSq_toReal, sq]
    exact_mod_cast h.2
  exact ⟨by nlinarith [norm_nonneg g.toComplex], hnn⟩

lemma cdivNat_ge_div {a b : Nat} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (cdivNat a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  unfold cdivNat
  have hle : a ≤ ((a + b - 1) / b) * b := by
    cases a with
    | zero => exact Nat.zero_le _
    | succ a' =>
      have hmod := Nat.mod_lt (a' + b) hb
      have hdiv := Nat.div_add_mod (a' + b) b
      have h1 : a' + 1 + b - 1 = a' + b := by omega
      rw [h1]
      have h2 : (a' + b) / b * b = b * ((a' + b) / b) := Nat.mul_comm _ _
      omega
  exact_mod_cast hle

lemma nat_div_le_div {a b : Nat} (hb : 0 < b) : ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have hle : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  exact_mod_cast hle

lemma cdiv_ge_div {a b : Int} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  unfold cdiv
  have hmod := Int.emod_lt_of_pos (a + b - 1) hb
  have hdiv := Int.mul_ediv_add_emod (a + b - 1) b
  have hle : a ≤ b * ((a + b - 1) / b) := by omega
  have hR : (a : ℝ) ≤ ((b * ((a + b - 1) / b) : Int) : ℝ) := Int.cast_le.mpr hle
  push_cast at hR; linarith

lemma ediv_le_div {a b : Int} (hb : 0 < b) : ((a / b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have hmod := Int.emod_nonneg a (ne_of_gt hb)
  have hdiv := Int.mul_ediv_add_emod a b
  have hle : b * (a / b) ≤ a := by omega
  have hR : ((b * (a / b) : Int) : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr hle
  push_cast at hR; linarith

-- ============================================================================
-- PART 2: POLYNOMIAL EVALUATION AND SCHUR-COHN SOUNDNESS (DEGREES 5, 6, 7)
-- ============================================================================

noncomputable def polyEvalC : List GInt → ℂ → ℂ
  | [], _ => 0
  | c0 :: rest, u => c0.toScaled + u * polyEvalC rest u

lemma polyEvalC_len6 (c0 c1 c2 c3 c4 c5 : GInt) (u : ℂ) :
    polyEvalC [c0, c1, c2, c3, c4, c5] u =
      c0.toScaled + c1.toScaled * u + c2.toScaled * u ^ 2 +
      c3.toScaled * u ^ 3 + c4.toScaled * u ^ 4 + c5.toScaled * u ^ 5 := by
  simp [polyEvalC]; ring

lemma polyEvalC_len7 (c0 c1 c2 c3 c4 c5 c6 : GInt) (u : ℂ) :
    polyEvalC [c0, c1, c2, c3, c4, c5, c6] u =
      c0.toScaled + c1.toScaled * u + c2.toScaled * u ^ 2 +
      c3.toScaled * u ^ 3 + c4.toScaled * u ^ 4 + c5.toScaled * u ^ 5 + c6.toScaled * u ^ 6 := by
  simp [polyEvalC]; ring

lemma polyEvalC_len8 (c0 c1 c2 c3 c4 c5 c6 c7 : GInt) (u : ℂ) :
    polyEvalC [c0, c1, c2, c3, c4, c5, c6, c7] u =
      c0.toScaled + c1.toScaled * u + c2.toScaled * u ^ 2 +
      c3.toScaled * u ^ 3 + c4.toScaled * u ^ 4 + c5.toScaled * u ^ 5 +
      c6.toScaled * u ^ 6 + c7.toScaled * u ^ 7 := by
  simp [polyEvalC]; ring

lemma polyEvalC_differentiable : ∀ (cc : List GInt), Differentiable ℂ (polyEvalC cc)
  | [] => differentiable_const 0
  | c0 :: rest => (differentiable_const _).add (differentiable_id.mul (polyEvalC_differentiable rest))

noncomputable def polyEvalUnscaled : List GInt → ℂ → ℂ
  | [], _ => 0
  | c0 :: rest, u => c0.toComplex + u * polyEvalUnscaled rest u

lemma polyEvalC_eq_div_S : ∀ (cc : List GInt) (u : ℂ),
    polyEvalC cc u = polyEvalUnscaled cc u / (S : ℂ)
  | [], _ => by simp [polyEvalC, polyEvalUnscaled]
  | c0 :: rest, u => by
    simp only [polyEvalC, polyEvalUnscaled, GInt.toScaled, polyEvalC_eq_div_S rest u]
    field_simp [S_ne_C]

theorem schurCohnI4_sound {c0 c1 c2 c3 c4 : GInt} (h : schurCohnI4 c0 c1 c2 c3 c4 = true) :
    ∀ u : ℂ, ‖u‖ ≤ 1 →
      c0.toComplex + c1.toComplex * u + c2.toComplex * u ^ 2 +
      c3.toComplex * u ^ 3 + c4.toComplex * u ^ 4 ≠ 0 := by
  unfold schurCohnI4 at h
  by_cases h4 : c0.normSqNat ≤ c4.normSqNat
  · rw [if_pos h4] at h; simp at h
  · rw [if_neg h4] at h
    set a0 := c0.conj
    set b0 := (a0.mul c0).sub (c4.mul c4.conj)
    set b1 := (a0.mul c1).sub (c4.mul c3.conj)
    set b2 := (a0.mul c2).sub (c4.mul c2.conj)
    set b3 := (a0.mul c3).sub (c4.mul c1.conj)
    by_cases h3 : b0.normSqNat ≤ b3.normSqNat
    · rw [if_pos h3] at h; simp at h
    · rw [if_neg h3] at h
      set b0c := b0.conj
      set d0 := (b0c.mul b0).sub (b3.mul b3.conj)
      set d1 := (b0c.mul b1).sub (b3.mul b2.conj)
      set d2 := (b0c.mul b2).sub (b3.mul b1.conj)
      by_cases h2 : d0.normSqNat ≤ d2.normSqNat
      · rw [if_pos h2] at h; simp at h
      · rw [if_neg h2] at h
        simp only [gt_iff_lt, decide_eq_true_eq] at h
        apply schur_cohn_deg4 (GInt.norm_lt_of_normSqNat_lt (by omega))
        apply schur_cohn_deg3 (by
          simpa only [a0, b0, b3, GInt.toComplex_sub, GInt.toComplex_mul, GInt.toComplex_conj] using
            GInt.norm_lt_of_normSqNat_lt (by omega : b3.normSqNat < b0.normSqNat))
        apply schur_cohn_deg2 (by
          simpa only [a0, b0, b1, b2, b3, b0c, d0, d2, GInt.toComplex_sub, GInt.toComplex_mul, GInt.toComplex_conj] using
            GInt.norm_lt_of_normSqNat_lt (by omega : d2.normSqNat < d0.normSqNat))
        simpa only [a0, b0, b1, b2, b3, b0c, d0, d1, d2, GInt.toComplex_sub, GInt.toComplex_mul, GInt.toComplex_conj] using
          GInt.norm_lt_of_normSqNat_lt h

theorem schurCohnI5_sound {c0 c1 c2 c3 c4 c5 : GInt} (h : schurCohnI5 c0 c1 c2 c3 c4 c5 = true) :
    ∀ u : ℂ, ‖u‖ ≤ 1 →
      c0.toComplex + c1.toComplex * u + c2.toComplex * u ^ 2 +
      c3.toComplex * u ^ 3 + c4.toComplex * u ^ 4 + c5.toComplex * u ^ 5 ≠ 0 := by
  unfold schurCohnI5 at h
  by_cases h5 : c0.normSqNat ≤ c5.normSqNat
  · rw [if_pos h5] at h; simp at h
  · rw [if_neg h5] at h
    apply schur_cohn_deg5 (GInt.norm_lt_of_normSqNat_lt (by omega))
    simpa only [GInt.toComplex_sub, GInt.toComplex_mul, GInt.toComplex_conj] using schurCohnI4_sound h

theorem schurCohnI6_sound {c0 c1 c2 c3 c4 c5 c6 : GInt} (h : schurCohnI6 c0 c1 c2 c3 c4 c5 c6 = true) :
    ∀ u : ℂ, ‖u‖ ≤ 1 →
      c0.toComplex + c1.toComplex * u + c2.toComplex * u ^ 2 +
      c3.toComplex * u ^ 3 + c4.toComplex * u ^ 4 + c5.toComplex * u ^ 5 + c6.toComplex * u ^ 6 ≠ 0 := by
  unfold schurCohnI6 at h
  by_cases h6 : c0.normSqNat ≤ c6.normSqNat
  · rw [if_pos h6] at h; simp at h
  · rw [if_neg h6] at h
    apply schur_cohn_deg6 (GInt.norm_lt_of_normSqNat_lt (by omega))
    simpa only [GInt.toComplex_sub, GInt.toComplex_mul, GInt.toComplex_conj] using schurCohnI5_sound h

theorem schurCohnI7_sound {c0 c1 c2 c3 c4 c5 c6 c7 : GInt} (h : schurCohnI7 c0 c1 c2 c3 c4 c5 c6 c7 = true) :
    ∀ u : ℂ, ‖u‖ ≤ 1 →
      c0.toComplex + c1.toComplex * u + c2.toComplex * u ^ 2 +
      c3.toComplex * u ^ 3 + c4.toComplex * u ^ 4 + c5.toComplex * u ^ 5 +
      c6.toComplex * u ^ 6 + c7.toComplex * u ^ 7 ≠ 0 := by
  unfold schurCohnI7 at h
  by_cases h7 : c0.normSqNat ≤ c7.normSqNat
  · rw [if_pos h7] at h; simp at h
  · rw [if_neg h7] at h
    apply schur_cohn_deg7 (GInt.norm_lt_of_normSqNat_lt (by omega))
    simpa only [GInt.toComplex_sub, GInt.toComplex_mul, GInt.toComplex_conj] using schurCohnI6_sound h

theorem schurCohnIList_sound {cc : List GInt} (h : schurCohnIList cc = true) :
    ∀ u : ℂ, ‖u‖ ≤ 1 → polyEvalC cc u ≠ 0 := by
  intro u hu h0
  rw [polyEvalC_eq_div_S, div_eq_zero_iff] at h0
  rcases h0 with h0 | hS
  · match cc with
    | [c0, c1, c2, c3, c4, c5] =>
      have hne := schurCohnI5_sound h u hu
      apply hne; simp only [polyEvalUnscaled] at h0; linear_combination h0
    | [c0, c1, c2, c3, c4, c5, c6] =>
      have hne := schurCohnI6_sound h u hu
      apply hne; simp only [polyEvalUnscaled] at h0; linear_combination h0
    | [c0, c1, c2, c3, c4, c5, c6, c7] =>
      have hne := schurCohnI7_sound h u hu
      apply hne; simp only [polyEvalUnscaled] at h0; linear_combination h0
  · exact S_ne_C hS

-- ============================================================================
-- PART 3: PURE-ALGEBRA STEREOGRAPHIC UNIT-CIRCLE COVERING (ZERO TRIG!)
-- ============================================================================

noncomputable def stereoMap (negHalf : Bool) (t : ℝ) : ℂ :=
  (if negHalf then (-1 : ℂ) else 1) *
    ((((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) / ((1 + t ^ 2 : ℝ) : ℂ))

lemma stereoMap_norm_one (nh : Bool) (t : ℝ) : ‖stereoMap nh t‖ = 1 := by
  have hden_pos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  unfold stereoMap
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hden_pos)]
  have hsgn : ‖(if nh then (-1 : ℂ) else 1)‖ = 1 := by cases nh <;> simp
  rw [hsgn, one_mul]
  have hnum : ‖(((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)‖ = 1 + t ^ 2 := by
    have hsq : ‖(((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 = (1 + t ^ 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      ring
    nlinarith [norm_nonneg (((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)]
  rw [hnum, div_self (ne_of_gt hden_pos)]

lemma stereoMap_chord_sq (nh : Bool) (t t0 : ℝ) :
    ‖stereoMap nh t - stereoMap nh t0‖ ^ 2 =
      4 * (t - t0) ^ 2 / ((1 + t ^ 2) * (1 + t0 ^ 2)) := by
  have hd1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hd2 : (0 : ℝ) < 1 + t0 ^ 2 := by positivity
  have hfac : ‖stereoMap nh t - stereoMap nh t0‖ =
      ‖stereoMap false t - stereoMap false t0‖ := by
    cases nh
    · rfl
    · unfold stereoMap
      simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
      rw [show -((((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) / ((1 + t ^ 2 : ℝ) : ℂ)) -
             -((((1 - t0 ^ 2 : ℝ) : ℂ) + ((2 * t0 : ℝ) : ℂ) * Complex.I) / ((1 + t0 ^ 2 : ℝ) : ℂ)) =
             -((((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) / ((1 + t ^ 2 : ℝ) : ℂ) -
               (((1 - t0 ^ 2 : ℝ) : ℂ) + ((2 * t0 : ℝ) : ℂ) * Complex.I) / ((1 + t0 ^ 2 : ℝ) : ℂ)) by ring, norm_neg]
  rw [hfac, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold stereoMap
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Complex.sub_re, Complex.sub_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  field_simp [ne_of_gt hd1, ne_of_gt hd2]
  ring

theorem unit_circle_eq_stereoMap {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ (nh pNeg : Bool) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
      u = stereoMap nh (if pNeg then -t else t) := by
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq u; rw [hu, Complex.normSq_apply] at this; linarith
  have hright : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 = 1 → 0 ≤ w.re →
      ∃ (pNeg : Bool) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
        w = stereoMap false (if pNeg then -t else t) := by
    intro w hw hre
    set s : ℝ := w.im / (1 + w.re)
    have h1x : 0 < 1 + w.re := by linarith
    have hs_sq : s ^ 2 ≤ 1 ^ 2 := by
      dsimp only [s]; rw [one_pow, div_pow, div_le_one (sq_pos_of_pos h1x)]
      nlinarith [hw, hre]
    have hs_abs : |s| ≤ 1 := abs_le_of_sq_le_sq hs_sq zero_le_one
    have hmap : w = stereoMap false s := by
      unfold stereoMap
      have hden : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
      have h1x_ne : (1 + w.re : ℝ) ≠ 0 := ne_of_gt h1x
      apply Complex.ext
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Complex.div_ofReal_re,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_zero, add_zero]
        dsimp only [s]
        have hden2 : (1 + w.re) ^ 2 + w.im ^ 2 ≠ 0 := by positivity
        field_simp [h1x_ne, hden2]
        linear_combination (w.re + 1) * hw
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Complex.div_ofReal_im,
          Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
        dsimp only [s]
        have hden2 : (1 + w.re) ^ 2 + w.im ^ 2 ≠ 0 := by positivity
        field_simp [h1x_ne, hden2]
        linear_combination w.im * hw
    by_cases hs : 0 ≤ s
    · exact ⟨false, s, hs, (abs_le.mp hs_abs).2, by simpa using hmap⟩
    · exact ⟨true, -s, by linarith, by linarith [(abs_le.mp hs_abs).1], by simpa using hmap⟩
  by_cases hx : 0 ≤ u.re
  · rcases hright u hsq hx with ⟨pn, t, ht0, ht1, heq⟩
    exact ⟨false, pn, t, ht0, ht1, heq⟩
  · push Not at hx
    have hnsq : (-u).re ^ 2 + (-u).im ^ 2 = 1 := by simp; linarith
    rcases hright (-u) hnsq (by simp; linarith) with ⟨pn, t, ht0, ht1, heq⟩
    refine ⟨true, pn, t, ht0, ht1, ?_⟩
    have hneg : stereoMap true (if pn then -t else t) = -stereoMap false (if pn then -t else t) := by
      unfold stereoMap; simp
    rw [hneg, ← heq, neg_neg]

lemma stereoInt_eq_stereoMap (nh pn : Bool) {p q : Nat} (hp : p ≤ q) (hq : 0 < q) :
    let q2 := q * q; let p2 := p * p; let cN := q2 + p2
    let ur : Int := if nh then -Int.ofNat (q2 - p2) else Int.ofNat (q2 - p2)
    let ui : Int := if (nh != pn) then -Int.ofNat (2 * p * q) else Int.ofNat (2 * p * q)
    (((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I) / ((cN : ℝ) : ℂ) =
      stereoMap nh (if pn then -((p : ℝ) / (q : ℝ)) else (p : ℝ) / (q : ℝ)) := by
  intro q2 p2 cN ur ui
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hqR
  have hp2_le : p2 ≤ q2 := Nat.mul_le_mul hp hp
  have hcN_pos : (0 : ℝ) < (cN : ℝ) := by
    have : 0 < cN := by dsimp [cN, q2]; positivity
    exact Nat.cast_pos.mpr this
  have hcN_eq : (cN : ℝ) = (q : ℝ) ^ 2 + (p : ℝ) ^ 2 := by dsimp [cN, q2, p2]; push_cast; ring
  have hsub_eq : ((q2 - p2 : Nat) : ℝ) = (q : ℝ) ^ 2 - (p : ℝ) ^ 2 := by
    rw [Nat.cast_sub hp2_le]; dsimp [q2, p2]; push_cast; ring
  have hden_ne : (1 + ((p : ℝ) / (q : ℝ)) ^ 2 : ℝ) ≠ 0 := by positivity
  unfold stereoMap
  cases nh <;> cases pn <;>
  · dsimp only [ur, ui]
    apply Complex.ext <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_bne, Bool.true_bne,
        Bool.not_false, Bool.not_true, one_mul, neg_mul, Complex.neg_re, Complex.neg_im,
        Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Int.cast_neg, Int.ofNat_eq_natCast, Int.cast_natCast,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, neg_sq]
      rw [hcN_eq]
      try rw [hsub_eq]
      push_cast
      field_simp [hq_ne, ne_of_gt hcN_pos, hden_ne]
      try ring

lemma stereo_arc_chord_bound (nh pn : Bool) {p q : Nat} (hp1 : 1 ≤ p) (hpq : p ≤ q) (hq : 0 < q)
    {t : ℝ} (ht_lo : ((p - 1 : Nat) : ℝ) / (q : ℝ) ≤ t) (ht_hi : t ≤ ((p + 1 : Nat) : ℝ) / (q : ℝ)) :
    let pmin := if p == 0 then 0 else p - 1
    let du := cdivNat (2 * q * SNat) (q * q + pmin * pmin)
    ‖stereoMap nh (if pn then -t else t) -
     stereoMap nh (if pn then -((p : ℝ) / (q : ℝ)) else (p : ℝ) / (q : ℝ))‖ ≤
      (du : ℝ) / (SNat : ℝ) := by
  intro pmin du
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hS := SNat_pos_R
  have hpmin_eq : pmin = p - 1 := by
    dsimp [pmin]; have : (p == 0) = false := beq_false_of_ne (by omega); simp [this]
  have hden_pos : 0 < q * q + pmin * pmin := by positivity
  have hdiff : |t - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) := by
    rw [abs_le]
    have hlo' : ((p - 1 : Nat) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1]; simp
    have hhi' : ((p + 1 : Nat) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
    rw [hlo', sub_div] at ht_lo; rw [hhi', add_div] at ht_hi
    constructor <;> linarith
  have hpm_le_t : ((pmin : ℝ) / (q : ℝ)) ≤ t := by rw [hpmin_eq]; exact ht_lo
  have hpm_le_p : ((pmin : ℝ) / (q : ℝ)) ≤ (p : ℝ) / (q : ℝ) := by
    rw [hpmin_eq]; apply div_le_div_of_nonneg_right _ (le_of_lt hqR); exact_mod_cast (Nat.sub_le p 1)
  have ht_sq : ((pmin : ℝ) / (q : ℝ)) ^ 2 ≤ t ^ 2 := by
    nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) pmin) (le_of_lt hqR)]
  have hp_sq : ((pmin : ℝ) / (q : ℝ)) ^ 2 ≤ ((p : ℝ) / (q : ℝ)) ^ 2 := by
    nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) pmin) (le_of_lt hqR)]
  set t1 : ℝ := if pn then -t else t
  set t0 : ℝ := if pn then -((p : ℝ) / (q : ℝ)) else (p : ℝ) / (q : ℝ)
  have hdt_sq : (t1 - t0) ^ 2 ≤ (1 / (q : ℝ)) ^ 2 := by
    have heq : (t1 - t0) ^ 2 = (t - (p : ℝ) / (q : ℝ)) ^ 2 := by cases pn <;> dsimp [t1, t0] <;> ring
    rw [heq, ← sq_abs]; nlinarith [abs_nonneg (t - (p : ℝ) / (q : ℝ))]
  have ht1_sq : ((pmin : ℝ) / (q : ℝ)) ^ 2 ≤ t1 ^ 2 := by cases pn <;> simpa [t1] using ht_sq
  have ht0_sq : ((pmin : ℝ) / (q : ℝ)) ^ 2 ≤ t0 ^ 2 := by cases pn <;> simpa [t0] using hp_sq
  have hprod_ge : (1 + ((pmin : ℝ) / (q : ℝ)) ^ 2) ^ 2 ≤ (1 + t1 ^ 2) * (1 + t0 ^ 2) := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hchord_le : ‖stereoMap nh t1 - stereoMap nh t0‖ ≤
      (2 * (q : ℝ)) / ((q : ℝ) ^ 2 + (pmin : ℝ) ^ 2) := by
    have hsq := stereoMap_chord_sq nh t1 t0
    have h1 : ‖stereoMap nh t1 - stereoMap nh t0‖ ^ 2 ≤
        ((2 * (q : ℝ)) / ((q : ℝ) ^ 2 + (pmin : ℝ) ^ 2)) ^ 2 := by
      rw [hsq]
      have hnum_le : 4 * (t1 - t0) ^ 2 ≤ 4 * (1 / (q : ℝ)) ^ 2 := by linarith
      have h2 : 4 * (t1 - t0) ^ 2 / ((1 + t1 ^ 2) * (1 + t0 ^ 2)) ≤
          4 * (1 / (q : ℝ)) ^ 2 / (1 + ((pmin : ℝ) / (q : ℝ)) ^ 2) ^ 2 := by
        calc _ ≤ 4 * (1 / (q : ℝ)) ^ 2 / ((1 + t1 ^ 2) * (1 + t0 ^ 2)) :=
              div_le_div_of_nonneg_right hnum_le (by positivity)
          _ ≤ 4 * (1 / (q : ℝ)) ^ 2 / (1 + ((pmin : ℝ) / (q : ℝ)) ^ 2) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_ge
      have h3 : 4 * (1 / (q : ℝ)) ^ 2 / (1 + ((pmin : ℝ) / (q : ℝ)) ^ 2) ^ 2 =
          ((2 * (q : ℝ)) / ((q : ℝ) ^ 2 + (pmin : ℝ) ^ 2)) ^ 2 := by
        field_simp [ne_of_gt hqR, show (q : ℝ) ^ 2 + (pmin : ℝ) ^ 2 ≠ 0 by positivity]; ring
      linarith
    nlinarith [norm_nonneg (stereoMap nh t1 - stereoMap nh t0),
      div_nonneg (show (0 : ℝ) ≤ 2 * (q : ℝ) by positivity) (show (0 : ℝ) ≤ (q : ℝ) ^ 2 + (pmin : ℝ) ^ 2 by positivity)]
  refine hchord_le.trans ?_
  have hcd := cdivNat_ge_div (a := 2 * q * SNat) (b := q * q + pmin * pmin) hden_pos
  have hRHS : (2 * (q : ℝ)) / ((q : ℝ) ^ 2 + (pmin : ℝ) ^ 2) =
      (((2 * q * SNat : Nat) : ℝ) / ((q * q + pmin * pmin : Nat) : ℝ)) / (SNat : ℝ) := by
    push_cast; field_simp [ne_of_gt hS, show (q : ℝ) ^ 2 + (pmin : ℝ) ^ 2 ≠ 0 by positivity]
  rw [hRHS]
  exact div_le_div_of_nonneg_right hcd (le_of_lt hS)

-- ============================================================================
-- PART 4: SOUNDNESS OF `checkCircle5` (ULTRA-FAST STAGE 2 / STAGE 3 ENGINE)
-- ============================================================================

private lemma eval5_exact_identities
    (c0 c1 c2 c3 c4 c5 : GInt) (ur ui c : Int) (hc : c ≠ 0) :
    let u0 : ℂ := (((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I) / ((c : ℝ) : ℂ)
    let K : ℂ := (S : ℂ) * ((c : ℝ) : ℂ) ^ 5
    let t1r := c1.re * ur - c1.im * ui; let t1i := c1.re * ui + c1.im * ur
    let p0r := c0.re * c + t1r; let p0i := c0.im * c + t1i
    let d1r := t1r; let d1i := t1i
    let u2r := ur * ur - ui * ui; let u2i := 2 * ur * ui
    let t2r := c2.re * u2r - c2.im * u2i; let t2i := c2.re * u2i + c2.im * u2r
    let p0r := p0r * c + t2r; let p0i := p0i * c + t2i
    let d1r := d1r * c + 2 * t2r; let d1i := d1i * c + 2 * t2i
    let d2r := 2 * t2r; let d2i := 2 * t2i
    let u3r := u2r * ur - u2i * ui; let u3i := u2r * ui + u2i * ur
    let t3r := c3.re * u3r - c3.im * u3i; let t3i := c3.re * u3i + c3.im * u3r
    let p0r := p0r * c + t3r; let p0i := p0i * c + t3i
    let d1r := d1r * c + 3 * t3r; let d1i := d1i * c + 3 * t3i
    let d2r := d2r * c + 6 * t3r; let d2i := d2i * c + 6 * t3i
    let u4r := u3r * ur - u3i * ui; let u4i := u3r * ui + u3i * ur
    let t4r := c4.re * u4r - c4.im * u4i; let t4i := c4.re * u4i + c4.im * u4r
    let p0r := p0r * c + t4r; let p0i := p0i * c + t4i
    let d1r := d1r * c + 4 * t4r; let d1i := d1i * c + 4 * t4i
    let d2r := d2r * c + 12 * t4r; let d2i := d2i * c + 12 * t4i
    let u5r := u4r * ur - u4i * ui; let u5i := u4r * ui + u4i * ur
    let t5r := c5.re * u5r - c5.im * u5i; let t5i := c5.re * u5i + c5.im * u5r
    let p0r := p0r * c + t5r; let p0i := p0i * c + t5i
    let d1r := d1r * c + 5 * t5r; let d1i := d1i * c + 5 * t5i
    let d2r := d2r * c + 20 * t5r; let d2i := d2i * c + 20 * t5i
    let P0 := c0.toScaled + c1.toScaled * u0 + c2.toScaled * u0 ^ 2 +
              c3.toScaled * u0 ^ 3 + c4.toScaled * u0 ^ 4 + c5.toScaled * u0 ^ 5
    let D1 := c1.toScaled + 2 * c2.toScaled * u0 + 3 * c3.toScaled * u0 ^ 2 +
              4 * c4.toScaled * u0 ^ 3 + 5 * c5.toScaled * u0 ^ 4
    let D2 := 2 * c2.toScaled + 6 * c3.toScaled * u0 + 12 * c4.toScaled * u0 ^ 2 +
              20 * c5.toScaled * u0 ^ 3
    (⟨p0r, p0i⟩ : GInt).toComplex = K * P0 ∧
    (⟨d1r, d1i⟩ : GInt).toComplex = K * (u0 * D1) ∧
    (⟨d2r, d2i⟩ : GInt).toComplex = K * (u0 ^ 2 * D2) := by
  intro u0 K t1r t1i p0r1 p0i1 d1r1 d1i1 u2r u2i t2r t2i p0r2 p0i2 d1r2 d1i2 d2r2 d2i2
    u3r u3i t3r t3i p0r3 p0i3 d1r3 d1i3 d2r3 d2i3
    u4r u4i t4r t4i p0r4 p0i4 d1r4 d1i4 d2r4 d2i4
    u5r u5i t5r t5i p0r5 p0i5 d1r5 d1i5 d2r5 d2i5 P0 D1 D2
  have hcC : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
  have hSC : (S : ℂ) ≠ 0 := S_ne_C
  set u : ℂ := ((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I
  set cC : ℂ := ((c : ℝ) : ℂ)
  have hu1 : (⟨ur, ui⟩ : GInt).toComplex = u := rfl
  have hu2 : (⟨u2r, u2i⟩ : GInt).toComplex = u ^ 2 := by
    apply Complex.ext <;> simp [GInt.toComplex, u, u2r, u2i, sq] <;> ring
  have hu3 : (⟨u3r, u3i⟩ : GInt).toComplex = u ^ 3 := by
    have h := GInt.toComplex_mul ⟨u2r, u2i⟩ ⟨ur, ui⟩; rw [hu2, hu1] at h; simpa [GInt.mul, u3r, u3i, pow_succ] using h
  have hu4 : (⟨u4r, u4i⟩ : GInt).toComplex = u ^ 4 := by
    have h := GInt.toComplex_mul ⟨u3r, u3i⟩ ⟨ur, ui⟩; rw [hu3, hu1] at h; simpa [GInt.mul, u4r, u4i, pow_succ] using h
  have hu5 : (⟨u5r, u5i⟩ : GInt).toComplex = u ^ 5 := by
    have h := GInt.toComplex_mul ⟨u4r, u4i⟩ ⟨ur, ui⟩; rw [hu4, hu1] at h; simpa [GInt.mul, u5r, u5i, pow_succ] using h
  have ht1 : (⟨t1r, t1i⟩ : GInt).toComplex = c1.toComplex * u := GInt.toComplex_mul c1 ⟨ur, ui⟩
  have ht2 : (⟨t2r, t2i⟩ : GInt).toComplex = c2.toComplex * u ^ 2 := by
    simpa [GInt.mul, t2r, t2i, hu2] using GInt.toComplex_mul c2 ⟨u2r, u2i⟩
  have ht3 : (⟨t3r, t3i⟩ : GInt).toComplex = c3.toComplex * u ^ 3 := by
    simpa [GInt.mul, t3r, t3i, hu3] using GInt.toComplex_mul c3 ⟨u3r, u3i⟩
  have ht4 : (⟨t4r, t4i⟩ : GInt).toComplex = c4.toComplex * u ^ 4 := by
    simpa [GInt.mul, t4r, t4i, hu4] using GInt.toComplex_mul c4 ⟨u4r, u4i⟩
  have ht5 : (⟨t5r, t5i⟩ : GInt).toComplex = c5.toComplex * u ^ 5 := by
    simpa [GInt.mul, t5r, t5i, hu5] using GInt.toComplex_mul c5 ⟨u5r, u5i⟩
  have hlin : ∀ (xr xi yr yi k : Int),
      (⟨xr * c + k * yr, xi * c + k * yi⟩ : GInt).toComplex =
      (⟨xr, xi⟩ : GInt).toComplex * cC + ((k : ℝ) : ℂ) * (⟨yr, yi⟩ : GInt).toComplex := by
    intro xr xi yr yi k; apply Complex.ext <;> simp [GInt.toComplex, cC]
  have hlin1 : ∀ (xr xi yr yi : Int),
      (⟨xr * c + yr, xi * c + yi⟩ : GInt).toComplex =
      (⟨xr, xi⟩ : GInt).toComplex * cC + (⟨yr, yi⟩ : GInt).toComplex := by
    intro xr xi yr yi; apply Complex.ext <;> simp [GInt.toComplex, cC]
  have hp1 : (⟨p0r1, p0i1⟩ : GInt).toComplex = c0.toComplex * cC + c1.toComplex * u := by
    simpa [p0r1, p0i1, ht1] using hlin1 c0.re c0.im t1r t1i
  have hp2 : (⟨p0r2, p0i2⟩ : GInt).toComplex = (c0.toComplex * cC + c1.toComplex * u) * cC + c2.toComplex * u ^ 2 := by
    simpa [p0r2, p0i2, hp1, ht2] using hlin1 p0r1 p0i1 t2r t2i
  have hp3 : (⟨p0r3, p0i3⟩ : GInt).toComplex = ((c0.toComplex * cC + c1.toComplex * u) * cC + c2.toComplex * u ^ 2) * cC + c3.toComplex * u ^ 3 := by
    simpa [p0r3, p0i3, hp2, ht3] using hlin1 p0r2 p0i2 t3r t3i
  have hp4 : (⟨p0r4, p0i4⟩ : GInt).toComplex = (((c0.toComplex * cC + c1.toComplex * u) * cC + c2.toComplex * u ^ 2) * cC + c3.toComplex * u ^ 3) * cC + c4.toComplex * u ^ 4 := by
    simpa [p0r4, p0i4, hp3, ht4] using hlin1 p0r3 p0i3 t4r t4i
  have hp5 : (⟨p0r5, p0i5⟩ : GInt).toComplex = ((((c0.toComplex * cC + c1.toComplex * u) * cC + c2.toComplex * u ^ 2) * cC + c3.toComplex * u ^ 3) * cC + c4.toComplex * u ^ 4) * cC + c5.toComplex * u ^ 5 := by
    simpa [p0r5, p0i5, hp4, ht5] using hlin1 p0r4 p0i4 t5r t5i
  have hd1_2 : (⟨d1r2, d1i2⟩ : GInt).toComplex = c1.toComplex * u * cC + 2 * (c2.toComplex * u ^ 2) := by
    simpa [d1r2, d1i2, d1r1, d1i1, ht1, ht2] using hlin t1r t1i t2r t2i 2
  have hd1_3 : (⟨d1r3, d1i3⟩ : GInt).toComplex = (c1.toComplex * u * cC + 2 * (c2.toComplex * u ^ 2)) * cC + 3 * (c3.toComplex * u ^ 3) := by
    simpa [d1r3, d1i3, hd1_2, ht3] using hlin d1r2 d1i2 t3r t3i 3
  have hd1_4 : (⟨d1r4, d1i4⟩ : GInt).toComplex = ((c1.toComplex * u * cC + 2 * (c2.toComplex * u ^ 2)) * cC + 3 * (c3.toComplex * u ^ 3)) * cC + 4 * (c4.toComplex * u ^ 4) := by
    simpa [d1r4, d1i4, hd1_3, ht4] using hlin d1r3 d1i3 t4r t4i 4
  have hd1_5 : (⟨d1r5, d1i5⟩ : GInt).toComplex = (((c1.toComplex * u * cC + 2 * (c2.toComplex * u ^ 2)) * cC + 3 * (c3.toComplex * u ^ 3)) * cC + 4 * (c4.toComplex * u ^ 4)) * cC + 5 * (c5.toComplex * u ^ 5) := by
    simpa [d1r5, d1i5, hd1_4, ht5] using hlin d1r4 d1i4 t5r t5i 5
  have hd2_2 : (⟨d2r2, d2i2⟩ : GInt).toComplex = 2 * (c2.toComplex * u ^ 2) := by
    simpa [GInt.scale, d2r2, d2i2, ht2] using GInt.toComplex_scale 2 ⟨t2r, t2i⟩
  have hd2_3 : (⟨d2r3, d2i3⟩ : GInt).toComplex = 2 * (c2.toComplex * u ^ 2) * cC + 6 * (c3.toComplex * u ^ 3) := by
    simpa [d2r3, d2i3, hd2_2, ht3] using hlin d2r2 d2i2 t3r t3i 6
  have hd2_4 : (⟨d2r4, d2i4⟩ : GInt).toComplex = (2 * (c2.toComplex * u ^ 2) * cC + 6 * (c3.toComplex * u ^ 3)) * cC + 12 * (c4.toComplex * u ^ 4) := by
    simpa [d2r4, d2i4, hd2_3, ht4] using hlin d2r3 d2i3 t4r t4i 12
  have hd2_5 : (⟨d2r5, d2i5⟩ : GInt).toComplex = ((2 * (c2.toComplex * u ^ 2) * cC + 6 * (c3.toComplex * u ^ 3)) * cC + 12 * (c4.toComplex * u ^ 4)) * cC + 20 * (c5.toComplex * u ^ 5) := by
    simpa [d2r5, d2i5, hd2_4, ht5] using hlin d2r4 d2i4 t5r t5i 20
  refine ⟨?_, ?_, ?_⟩
  · rw [hp5]; dsimp only [K, P0, u0, GInt.toScaled]; change _ = (S : ℂ) * cC ^ 5 * _
    have hu0 : (((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I) / cC = u / cC := rfl
    rw [hu0]; field_simp [hSC, hcC]
  · rw [hd1_5]; dsimp only [K, D1, u0, GInt.toScaled]; change _ = (S : ℂ) * cC ^ 5 * _
    have hu0 : (((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I) / cC = u / cC := rfl
    rw [hu0]; field_simp [hSC, hcC]
  · rw [hd2_5]; dsimp only [K, D2, u0, GInt.toScaled]; change _ = (S : ℂ) * cC ^ 5 * _
    have hu0 : (((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I) / cC = u / cC := rfl
    rw [hu0]; field_simp [hSC, hcC]

set_option maxHeartbeats 1000000 in
private lemma checkBounds5_sound
    (c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : GInt)
    {p0r p0i d1r d1i d2r d2i g2r g2i g2d1r g2d1i g3r g3i g3d1r g3d1i : Int}
    {cd du hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target : Nat}
    {u0 u dw2 dw3 : ℂ}
    (hcd_pos : 0 < cd) (hu0 : ‖u0‖ = 1) (hu : ‖u‖ = 1)
    (hdist : ‖u - u0‖ ≤ (du : ℝ) / (SNat : ℝ))
    (hre2 : |dw2.re| ≤ (hx2 : ℝ) / (SNat : ℝ)) (him2 : |dw2.im| ≤ (hy2 : ℝ) / (SNat : ℝ))
    (hn2 : ‖dw2‖ ≤ (r2_ub : ℝ) / (SNat : ℝ))
    (hre3 : |dw3.re| ≤ (hx3 : ℝ) / (SNat : ℝ)) (him3 : |dw3.im| ≤ (hy3 : ℝ) / (SNat : ℝ))
    (hn3 : ‖dw3‖ ≤ (r3_ub : ℝ) / (SNat : ℝ))
    (hp0 : (⟨p0r, p0i⟩ : GInt).toComplex = ((S : ℂ) * ((cd : ℝ) : ℂ)) * polyEvalC [c0,c1,c2,c3,c4,c5] u0)
    (hd1 : (⟨d1r, d1i⟩ : GInt).toComplex = ((S : ℂ) * ((cd : ℝ) : ℂ)) * (u0 *
      (c1.toScaled + 2*c2.toScaled*u0 + 3*c3.toScaled*u0^2 + 4*c4.toScaled*u0^3 + 5*c5.toScaled*u0^4)))
    (hd2 : (⟨d2r, d2i⟩ : GInt).toComplex = ((S : ℂ) * ((cd : ℝ) : ℂ)) * (u0^2 *
      (2*c2.toScaled + 6*c3.toScaled*u0 + 12*c4.toScaled*u0^2 + 20*c5.toScaled*u0^3)))
    (hg2 : (⟨g2r, g2i⟩ : GInt).toComplex = ((S : ℂ) * ((cd : ℝ) : ℂ)) * polyEvalC [a0,a1,a2,a3,a4,a5] u0)
    (hg2d : (⟨g2d1r, g2d1i⟩ : GInt).toComplex = ((S : ℂ) * ((cd : ℝ) : ℂ)) * (u0 *
      (a1.toScaled + 2*a2.toScaled*u0 + 3*a3.toScaled*u0^2 + 4*a4.toScaled*u0^3 + 5*a5.toScaled*u0^4)))
    (hg3 : (⟨g3r, g3i⟩ : GInt).toComplex = ((S : ℂ) * ((cd : ℝ) : ℂ)) * polyEvalC [b0,b1,b2,b3,b4,b5] u0)
    (hg3d : (⟨g3d1r, g3d1i⟩ : GInt).toComplex = ((S : ℂ) * ((cd : ℝ) : ℂ)) * (u0 *
      (b1.toScaled + 2*b2.toScaled*u0 + 3*b3.toScaled*u0^2 + 4*b4.toScaled*u0^3 + 5*b5.toScaled*u0^4)))
    (hok : (checkBounds5 p0r p0i d1r d1i d2r d2i g2r g2i g2d1r g2d1i g3r g3i g3d1r g3d1i
      cd du (6*c3.l1Nat + 24*c4.l1Nat + 60*c5.l1Nat)
      (2*a2.l1Nat + 6*a3.l1Nat + 12*a4.l1Nat + 20*a5.l1Nat)
      (2*b2.l1Nat + 6*b3.l1Nat + 12*b4.l1Nat + 20*b5.l1Nat)
      hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target).1 = true) :
    ((target : ℝ) + 1 + (rem_unif : ℝ)) / (SNat : ℝ) ≤
      ‖polyEvalC [c0,c1,c2,c3,c4,c5] u + polyEvalC [a0,a1,a2,a3,a4,a5] u * dw2 +
       polyEvalC [b0,b1,b2,b3,b4,b5] u * dw3‖ := by
  set L3N := 6*c3.l1Nat + 24*c4.l1Nat + 60*c5.l1Nat
  set L2g2N := 2*a2.l1Nat + 6*a3.l1Nat + 12*a4.l1Nat + 20*a5.l1Nat
  set L2g3N := 2*b2.l1Nat + 6*b3.l1Nat + 12*b4.l1Nat + 20*b5.l1Nat
  unfold checkBounds5 at hok
  dsimp only at hok
  set p0ra := p0r.natAbs; set p0ia := p0i.natAbs
  set p0ns := p0ra * p0ra + p0ia * p0ia
  set r := isqrtU p0ra p0ia
  by_cases hr_ok : 0 < r ∧ p0ns ≤ r * r
  · simp only [hr_ok.1, hr_ok.2, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    set q2r := p0r * g2r + p0i * g2i; set q2i := p0r * g2i - p0i * g2r
    set q3r := p0r * g3r + p0i * g3i; set q3i := p0r * g3i - p0i * g3r
    set boxNum := q2r.natAbs * hx2 + q2i.natAbs * hy2 + q3r.natAbs * hx3 + q3i.natAbs * hy3
    set base := p0ns / r
    set need0 := (target + 1 + rem_unif) * cd
    set ebox := cdivNat boxNum (r * SNat)
    by_cases hbase : base < need0 + ebox
    · rw [if_pos hbase] at hok; simp at hok
    · rw [if_neg hbase] at hok
      simp only [decide_eq_true_eq] at hok
      set z1r := p0r * d1r + p0i * d1i; set z1i := p0r * d1i - p0i * d1r
      set z2r := p0r * d2r + p0i * d2i
      set t1m := z1i.natAbs
      set z12 := z1r + z2r
      set t2m := if z12 <= 0 then 0 else z12.natAbs
      set du2 := du * du; set du3 := du2 * du; set du4 := du2 * du2
      set e_r := cdivNat (2 * SNat * (boxNum + t1m * du) + t2m * du2) (2 * r * SNat2)
      set e_s2 := cdivNat (((g2d1r.natAbs + g2d1i.natAbs) * r2_ub + (g3d1r.natAbs + g3d1i.natAbs) * r3_ub) * du) SNat2
      set nd1 := d1r.natAbs + d1i.natAbs
      set nd2 := d2r.natAbs + d2i.natAbs
      set e_s3 := cdivNat ((3 * nd2 + L3N * cd) * du3 + 3 * (L2g2N * r2_ub + L2g3N * r3_ub) * cd * du2) (6 * SNat3)
      set e_s4 := cdivNat ((nd1 + nd2) * du4) (8 * SNat4)
      have hS := SNat_pos_R
      have hSeq := SNat_eq_S
      have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_ok.1
      have hcd_posR : (0 : ℝ) < (cd : ℝ) := Nat.cast_pos.mpr hcd_pos
      set K : ℝ := (SNat : ℝ) * (cd : ℝ)
      have hK_pos : 0 < K := mul_pos hS hcd_posR
      have hKC : ((S : ℂ) * ((cd : ℝ) : ℂ)) = ((K : ℝ) : ℂ) := by
        dsimp [K]; rw [hSeq]; push_cast; rfl
      set p0G : GInt := ⟨p0r, p0i⟩
      have hp0ns_eq : (p0ns : ℝ) = ‖p0G.toComplex‖ ^ 2 := by
        simpa [p0ns, p0ra, p0ia, GInt.normSqNat, p0G] using (GInt.normSqNat_toReal p0G)
      have hp0_le_r : ‖p0G.toComplex‖ ≤ (r : ℝ) := by
        have : ‖p0G.toComplex‖ ^ 2 ≤ (r : ℝ) ^ 2 := by rw [← hp0ns_eq, sq]; exact_mod_cast hr_ok.2
        nlinarith [norm_nonneg p0G.toComplex]
      set dir : ℂ := starRingEnd ℂ p0G.toComplex / ((r : ℝ) : ℂ)
      have hdir_norm : ‖dir‖ ≤ 1 := by
        dsimp only [dir]; rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_posR)]
        exact (div_le_one hr_posR).mpr hp0_le_r
      set P := polyEvalC [c0,c1,c2,c3,c4,c5]
      set G2 := polyEvalC [a0,a1,a2,a3,a4,a5]
      set G3 := polyEvalC [b0,b1,b2,b3,b4,b5]
      have hnorm_ge_re : (dir * (P u + G2 u * dw2 + G3 u * dw3)).re ≤ ‖P u + G2 u * dw2 + G3 u * dw3‖ := by
        calc (dir * (P u + G2 u * dw2 + G3 u * dw3)).re
            ≤ ‖dir * (P u + G2 u * dw2 + G3 u * dw3)‖ := Complex.re_le_norm _
          _ = ‖dir‖ * ‖P u + G2 u * dw2 + G3 u * dw3‖ := norm_mul _ _
          _ ≤ 1 * ‖P u + G2 u * dw2 + G3 u * dw3‖ := mul_le_mul_of_nonneg_right hdir_norm (norm_nonneg _)
          _ = ‖P u + G2 u * dw2 + G3 u * dw3‖ := one_mul _
      set dR : ℝ := (du : ℝ) / (SNat : ℝ)
      have hdR_nn : 0 ≤ dR := div_nonneg (Nat.cast_nonneg _) (le_of_lt hS)
      have hP_arc := poly7_arc_tangent_lower_bound
        c0.toScaled c1.toScaled c2.toScaled c3.toScaled c4.toScaled c5.toScaled 0 0
        dir u0 u hu0 hu hdir_norm hdist hdR_nn
      simp only [zero_mul, add_zero, norm_zero, mul_zero] at hP_arc
      have hPu : c0.toScaled + c1.toScaled * u + c2.toScaled * u ^ 2 +
          c3.toScaled * u ^ 3 + c4.toScaled * u ^ 4 + c5.toScaled * u ^ 5 = P u := (polyEvalC_len6 _ _ _ _ _ _ u).symm
      have hPu0 : c0.toScaled + c1.toScaled * u0 + c2.toScaled * u0 ^ 2 +
          c3.toScaled * u0 ^ 3 + c4.toScaled * u0 ^ 4 + c5.toScaled * u0 ^ 5 = P u0 := (polyEvalC_len6 _ _ _ _ _ _ u0).symm
      rw [hPu, hPu0] at hP_arc
      have hG2_arc := poly7_arc_deriv_bound a0.toScaled a1.toScaled a2.toScaled a3.toScaled a4.toScaled a5.toScaled 0 0 u0 u hu0 hu hdist hdR_nn
      have hG3_arc := poly7_arc_deriv_bound b0.toScaled b1.toScaled b2.toScaled b3.toScaled b4.toScaled b5.toScaled 0 0 u0 u hu0 hu hdist hdR_nn
      simp only [zero_mul, add_zero, norm_zero, mul_zero] at hG2_arc hG3_arc
      rw [← polyEvalC_len6 a0 a1 a2 a3 a4 a5 u, ← polyEvalC_len6 a0 a1 a2 a3 a4 a5 u0] at hG2_arc
      rw [← polyEvalC_len6 b0 b1 b2 b3 b4 b5 u, ← polyEvalC_len6 b0 b1 b2 b3 b4 b5 u0] at hG3_arc
      have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hr_ok.1)
      have hKC_ne : ((K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hK_pos)
      have hbase_le : (base : ℝ) / K ≤ (dir * P u0).re := by
        have h1 : dir * P u0 = (((p0ns : ℝ) / ((r : ℝ) * K) : ℝ) : ℂ) := by
          have hp0' : p0G.toComplex = ((K : ℝ) : ℂ) * P u0 := by rw [← hKC]; exact hp0
          have hP0_eq : P u0 = p0G.toComplex / ((K : ℝ) : ℂ) := by rw [hp0', mul_div_cancel_left₀ _ hKC_ne]
          rw [hP0_eq]; dsimp only [dir]
          have hmul : starRingEnd ℂ p0G.toComplex * p0G.toComplex = ((p0ns : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hp0ns_eq]
          calc starRingEnd ℂ p0G.toComplex / ((r : ℝ) : ℂ) * (p0G.toComplex / ((K : ℝ) : ℂ))
              = (starRingEnd ℂ p0G.toComplex * p0G.toComplex) / (((r : ℝ) : ℂ) * ((K : ℝ) : ℂ)) := by ring
            _ = ((p0ns : ℝ) : ℂ) / (((r : ℝ) : ℂ) * ((K : ℝ) : ℂ)) := by rw [hmul]
            _ = (((p0ns : ℝ) / ((r : ℝ) * K) : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, Complex.ofReal_re]
        have hdiv := nat_div_le_div (a := p0ns) (b := r) hr_ok.1
        calc (base : ℝ) / K ≤ ((p0ns : ℝ) / (r : ℝ)) / K := div_le_div_of_nonneg_right hdiv (le_of_lt hK_pos)
          _ = (p0ns : ℝ) / ((r : ℝ) * K) := div_div _ _ _
      have hq2_eq : (⟨q2r, q2i⟩ : GInt).toComplex = (((r : ℝ) * K : ℝ) : ℂ) * (dir * G2 u0) := by
        have hmul : (⟨q2r, q2i⟩ : GInt).toComplex = starRingEnd ℂ p0G.toComplex * (⟨g2r, g2i⟩ : GInt).toComplex := by
          apply Complex.ext <;> (simp only [GInt.toComplex, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
            mul_zero, mul_one, sub_zero, add_zero, zero_add]; dsimp [q2r, q2i, p0G]; push_cast; ring)
        rw [hmul, hg2, hKC]; dsimp only [dir, G2]; push_cast; field_simp [hrC]
      have hq3_eq : (⟨q3r, q3i⟩ : GInt).toComplex = (((r : ℝ) * K : ℝ) : ℂ) * (dir * G3 u0) := by
        have hmul : (⟨q3r, q3i⟩ : GInt).toComplex = starRingEnd ℂ p0G.toComplex * (⟨g3r, g3i⟩ : GInt).toComplex := by
          apply Complex.ext <;> (simp only [GInt.toComplex, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
            mul_zero, mul_one, sub_zero, add_zero, zero_add]; dsimp [q3r, q3i, p0G]; push_cast; ring)
        rw [hmul, hg3, hKC]; dsimp only [dir, G3]; push_cast; field_simp [hrC]
      have hbox_re : -((boxNum : ℝ) / ((r : ℝ) * (SNat : ℝ) * K)) ≤
          (dir * (G2 u0 * dw2)).re + (dir * (G3 u0 * dw3)).re := by
        have hdir_g2 : -((q2r.natAbs : ℝ) * (hx2 : ℝ) + (q2i.natAbs : ℝ) * (hy2 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K) ≤
            (dir * (G2 u0 * dw2)).re := by
          rw [show (dir * (G2 u0 * dw2)).re = (dir * G2 u0).re * dw2.re - (dir * G2 u0).im * dw2.im by rw [← mul_assoc, Complex.mul_re]]
          have hre_eq : (dir * G2 u0).re = (q2r : ℝ) / ((r : ℝ) * K) := by
            have := congrArg Complex.re hq2_eq
            simp only [GInt.toComplex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
            rw [eq_div_iff (by positivity : (r : ℝ) * K ≠ 0), mul_comm]; exact this.symm
          have him_eq : (dir * G2 u0).im = (q2i : ℝ) / ((r : ℝ) * K) := by
            have := congrArg Complex.im hq2_eq
            simp only [GInt.toComplex_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
            rw [eq_div_iff (by positivity : (r : ℝ) * K ≠ 0), mul_comm]; exact this.symm
          have ha : |(dir * G2 u0).re * dw2.re| ≤ ((q2r.natAbs : ℝ) * (hx2 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K) := by
            rw [abs_mul, hre_eq, abs_div, abs_of_pos (by positivity : 0 < (r : ℝ) * K)]
            have hna : |(q2r : ℝ)| = (q2r.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
            rw [hna]
            calc (q2r.natAbs : ℝ) / ((r : ℝ) * K) * |dw2.re|
                ≤ (q2r.natAbs : ℝ) / ((r : ℝ) * K) * ((hx2 : ℝ) / (SNat : ℝ)) := mul_le_mul_of_nonneg_left hre2 (by positivity)
              _ = _ := by ring
          have hb : |(dir * G2 u0).im * dw2.im| ≤ ((q2i.natAbs : ℝ) * (hy2 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K) := by
            rw [abs_mul, him_eq, abs_div, abs_of_pos (by positivity : 0 < (r : ℝ) * K)]
            have hna : |(q2i : ℝ)| = (q2i.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
            rw [hna]
            calc (q2i.natAbs : ℝ) / ((r : ℝ) * K) * |dw2.im|
                ≤ (q2i.natAbs : ℝ) / ((r : ℝ) * K) * ((hy2 : ℝ) / (SNat : ℝ)) := mul_le_mul_of_nonneg_left him2 (by positivity)
              _ = _ := by ring
          have hsp : -((q2r.natAbs : ℝ) * (hx2 : ℝ) + (q2i.natAbs : ℝ) * (hy2 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K) =
              -(((q2r.natAbs : ℝ) * (hx2 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K)) -
              (((q2i.natAbs : ℝ) * (hy2 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K)) := by ring
          rw [hsp]; linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]
        have hdir_g3 : -((q3r.natAbs : ℝ) * (hx3 : ℝ) + (q3i.natAbs : ℝ) * (hy3 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K) ≤
            (dir * (G3 u0 * dw3)).re := by
          rw [show (dir * (G3 u0 * dw3)).re = (dir * G3 u0).re * dw3.re - (dir * G3 u0).im * dw3.im by rw [← mul_assoc, Complex.mul_re]]
          have hre_eq : (dir * G3 u0).re = (q3r : ℝ) / ((r : ℝ) * K) := by
            have := congrArg Complex.re hq3_eq
            simp only [GInt.toComplex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
            rw [eq_div_iff (by positivity : (r : ℝ) * K ≠ 0), mul_comm]; exact this.symm
          have him_eq : (dir * G3 u0).im = (q3i : ℝ) / ((r : ℝ) * K) := by
            have := congrArg Complex.im hq3_eq
            simp only [GInt.toComplex_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
            rw [eq_div_iff (by positivity : (r : ℝ) * K ≠ 0), mul_comm]; exact this.symm
          have ha : |(dir * G3 u0).re * dw3.re| ≤ ((q3r.natAbs : ℝ) * (hx3 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K) := by
            rw [abs_mul, hre_eq, abs_div, abs_of_pos (by positivity : 0 < (r : ℝ) * K)]
            have hna : |(q3r : ℝ)| = (q3r.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
            rw [hna]
            calc (q3r.natAbs : ℝ) / ((r : ℝ) * K) * |dw3.re|
                ≤ (q3r.natAbs : ℝ) / ((r : ℝ) * K) * ((hx3 : ℝ) / (SNat : ℝ)) := mul_le_mul_of_nonneg_left hre3 (by positivity)
              _ = _ := by ring
          have hb : |(dir * G3 u0).im * dw3.im| ≤ ((q3i.natAbs : ℝ) * (hy3 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K) := by
            rw [abs_mul, him_eq, abs_div, abs_of_pos (by positivity : 0 < (r : ℝ) * K)]
            have hna : |(q3i : ℝ)| = (q3i.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
            rw [hna]
            calc (q3i.natAbs : ℝ) / ((r : ℝ) * K) * |dw3.im|
                ≤ (q3i.natAbs : ℝ) / ((r : ℝ) * K) * ((hy3 : ℝ) / (SNat : ℝ)) := mul_le_mul_of_nonneg_left him3 (by positivity)
              _ = _ := by ring
          have hsp : -((q3r.natAbs : ℝ) * (hx3 : ℝ) + (q3i.natAbs : ℝ) * (hy3 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K) =
              -(((q3r.natAbs : ℝ) * (hx3 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K)) -
              (((q3i.natAbs : ℝ) * (hy3 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K)) := by ring
          rw [hsp]; linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]
        have hbn : -((boxNum : ℝ) / ((r : ℝ) * (SNat : ℝ) * K)) =
            -((q2r.natAbs : ℝ) * (hx2 : ℝ) + (q2i.natAbs : ℝ) * (hy2 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K) +
            -((q3r.natAbs : ℝ) * (hx3 : ℝ) + (q3i.natAbs : ℝ) * (hy3 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K) := by
          dsimp [boxNum]; push_cast; ring
        rw [hbn]; linarith
      set D1C := c1.toScaled + 2*c2.toScaled*u0 + 3*c3.toScaled*u0^2 + 4*c4.toScaled*u0^3 + 5*c5.toScaled*u0^4
      set D2C := 2*c2.toScaled + 6*c3.toScaled*u0 + 12*c4.toScaled*u0^2 + 20*c5.toScaled*u0^3
      set G2D := a1.toScaled + 2*a2.toScaled*u0 + 3*a3.toScaled*u0^2 + 4*a4.toScaled*u0^3 + 5*a5.toScaled*u0^4
      set G3D := b1.toScaled + 2*b2.toScaled*u0 + 3*b3.toScaled*u0^2 + 4*b4.toScaled*u0^3 + 5*b5.toScaled*u0^4
      have hz1_eq : (⟨z1r, z1i⟩ : GInt).toComplex = (((r : ℝ) * K : ℝ) : ℂ) * (dir * u0 * D1C) := by
        have hmul : (⟨z1r, z1i⟩ : GInt).toComplex = starRingEnd ℂ p0G.toComplex * (⟨d1r, d1i⟩ : GInt).toComplex := by
          apply Complex.ext <;> (simp only [GInt.toComplex, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
            mul_zero, mul_one, sub_zero, add_zero, zero_add]; dsimp [z1r, z1i, p0G]; push_cast; ring)
        rw [hmul, hd1, hKC]; dsimp only [dir, D1C]; push_cast; field_simp [hrC]
      have hz2_re_eq : (z2r : ℝ) = ((r : ℝ) * K) * (dir * u0 ^ 2 * D2C).re := by
        have hmul : (⟨z2r, p0r * d2i - p0i * d2r⟩ : GInt).toComplex = starRingEnd ℂ p0G.toComplex * (⟨d2r, d2i⟩ : GInt).toComplex := by
          apply Complex.ext <;> (simp only [GInt.toComplex, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
            mul_zero, mul_one, sub_zero, add_zero, zero_add]; dsimp [z2r, p0G]; push_cast; ring)
        rw [hd2, hKC] at hmul
        have h2 : (⟨z2r, p0r * d2i - p0i * d2r⟩ : GInt).toComplex = (((r : ℝ) * K : ℝ) : ℂ) * (dir * u0 ^ 2 * D2C) := by
          rw [hmul]; dsimp only [dir, D2C]; push_cast; field_simp [hrC]
        have := congrArg Complex.re h2
        simp only [GInt.toComplex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
        exact this
      have ht1_eq : |(dir * u0 * D1C).im| = (t1m : ℝ) / ((r : ℝ) * K) := by
        have him : (z1i : ℝ) = ((r : ℝ) * K) * (dir * u0 * D1C).im := by
          have := congrArg Complex.im hz1_eq
          simp only [GInt.toComplex_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
          exact this
        have hna : |(z1i : ℝ)| = (t1m : ℝ) := by dsimp [t1m]; rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        rw [eq_div_iff (by positivity : (r : ℝ) * K ≠ 0), mul_comm, ← abs_of_pos (by positivity : 0 < (r : ℝ) * K),
            ← abs_mul, ← him, hna]
      have ht2_le : max 0 ((dir * u0 * D1C).re + (dir * u0 ^ 2 * D2C).re) ≤ (t2m : ℝ) / ((r : ℝ) * K) := by
        have hre1 : (z1r : ℝ) = ((r : ℝ) * K) * (dir * u0 * D1C).re := by
          have := congrArg Complex.re hz1_eq
          simp only [GInt.toComplex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
          exact this
        have hsum : ((z12 : Int) : ℝ) = ((r : ℝ) * K) * ((dir * u0 * D1C).re + (dir * u0 ^ 2 * D2C).re) := by
          dsimp [z12]; push_cast; linarith
        rw [max_le_iff]; refine ⟨by positivity, ?_⟩
        rw [le_div_iff₀ (by positivity : 0 < (r : ℝ) * K), mul_comm, ← hsum]
        by_cases hz : z12 ≤ 0
        · have : ((z12 : Int) : ℝ) ≤ 0 := by exact_mod_cast hz
          have : (0 : ℝ) ≤ (t2m : ℝ) := Nat.cast_nonneg _; linarith
        · push Not at hz
          have ht2e : t2m = z12.natAbs := by dsimp [t2m]; rw [if_neg (by omega)]
          rw [ht2e]
          have hzn : (z12 : ℝ) = (z12.natAbs : ℝ) := by
            have h1 : (Int.ofNat z12.natAbs : Int) = z12 := Int.ofNat_natAbs_of_nonneg (le_of_lt hz)
            have h2 := congrArg (Int.cast (R := ℝ)) h1
            simpa using h2.symm
          linarith
      have hnd1 : ‖D1C‖ ≤ (nd1 : ℝ) / K := by
        have h1 := congrArg norm hd1
        rw [hKC, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hK_pos), norm_mul, hu0, one_mul] at h1
        rw [le_div_iff₀ hK_pos, mul_comm, ← h1]
        simpa [nd1, GInt.l1Nat] using GInt.norm_le_l1Nat ⟨d1r, d1i⟩
      have hnd2 : ‖D2C‖ ≤ (nd2 : ℝ) / K := by
        have h1 := congrArg norm hd2
        rw [hKC, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hK_pos), norm_mul, norm_pow, hu0, one_pow, one_mul] at h1
        rw [le_div_iff₀ hK_pos, mul_comm, ← h1]
        simpa [nd2, GInt.l1Nat] using GInt.norm_le_l1Nat ⟨d2r, d2i⟩
      have hg2d_n : ‖G2D‖ ≤ ((g2d1r.natAbs + g2d1i.natAbs : Nat) : ℝ) / K := by
        have h1 := congrArg norm hg2d
        rw [hKC, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hK_pos), norm_mul, hu0, one_mul] at h1
        rw [le_div_iff₀ hK_pos, mul_comm, ← h1]
        simpa [GInt.l1Nat] using GInt.norm_le_l1Nat ⟨g2d1r, g2d1i⟩
      have hg3d_n : ‖G3D‖ ≤ ((g3d1r.natAbs + g3d1i.natAbs : Nat) : ℝ) / K := by
        have h1 := congrArg norm hg3d
        rw [hKC, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hK_pos), norm_mul, hu0, one_mul] at h1
        rw [le_div_iff₀ hK_pos, mul_comm, ← h1]
        simpa [GInt.l1Nat] using GInt.norm_le_l1Nat ⟨g3d1r, g3d1i⟩
      have hL3_le : 6 * ‖c3.toScaled‖ + 24 * ‖c4.toScaled‖ + 60 * ‖c5.toScaled‖ ≤ (L3N : ℝ) / (SNat : ℝ) := by
        simp only [norm_toScaled, ← hSeq, L3N]; push_cast
        have h3 := GInt.norm_le_l1Nat c3; have h4 := GInt.norm_le_l1Nat c4; have h5 := GInt.norm_le_l1Nat c5
        rw [show 6 * (‖c3.toComplex‖ / (SNat : ℝ)) + 24 * (‖c4.toComplex‖ / (SNat : ℝ)) + 60 * (‖c5.toComplex‖ / (SNat : ℝ)) =
          (6 * ‖c3.toComplex‖ + 24 * ‖c4.toComplex‖ + 60 * ‖c5.toComplex‖) / (SNat : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hS)
      have hL2g2_le : 2 * ‖a2.toScaled‖ + 6 * ‖a3.toScaled‖ + 12 * ‖a4.toScaled‖ + 20 * ‖a5.toScaled‖ ≤ (L2g2N : ℝ) / (SNat : ℝ) := by
        simp only [norm_toScaled, ← hSeq, L2g2N]; push_cast
        have h2 := GInt.norm_le_l1Nat a2; have h3 := GInt.norm_le_l1Nat a3; have h4 := GInt.norm_le_l1Nat a4; have h5 := GInt.norm_le_l1Nat a5
        rw [show 2 * (‖a2.toComplex‖ / (SNat : ℝ)) + 6 * (‖a3.toComplex‖ / (SNat : ℝ)) +
            12 * (‖a4.toComplex‖ / (SNat : ℝ)) + 20 * (‖a5.toComplex‖ / (SNat : ℝ)) =
          (2 * ‖a2.toComplex‖ + 6 * ‖a3.toComplex‖ + 12 * ‖a4.toComplex‖ + 20 * ‖a5.toComplex‖) / (SNat : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hS)
      have hL2g3_le : 2 * ‖b2.toScaled‖ + 6 * ‖b3.toScaled‖ + 12 * ‖b4.toScaled‖ + 20 * ‖b5.toScaled‖ ≤ (L2g3N : ℝ) / (SNat : ℝ) := by
        simp only [norm_toScaled, ← hSeq, L2g3N]; push_cast
        have h2 := GInt.norm_le_l1Nat b2; have h3 := GInt.norm_le_l1Nat b3; have h4 := GInt.norm_le_l1Nat b4; have h5 := GInt.norm_le_l1Nat b5
        rw [show 2 * (‖b2.toComplex‖ / (SNat : ℝ)) + 6 * (‖b3.toComplex‖ / (SNat : ℝ)) +
            12 * (‖b4.toComplex‖ / (SNat : ℝ)) + 20 * (‖b5.toComplex‖ / (SNat : ℝ)) =
          (2 * ‖b2.toComplex‖ + 6 * ‖b3.toComplex‖ + 12 * ‖b4.toComplex‖ + 20 * ‖b5.toComplex‖) / (SNat : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hS)
      have hSN2 : (SNat2 : ℝ) = (SNat : ℝ) ^ 2 := by unfold SNat2 SNat; norm_num
      have hSN3 : (SNat3 : ℝ) = (SNat : ℝ) ^ 3 := by unfold SNat3 SNat; norm_num
      have hSN4 : (SNat4 : ℝ) = (SNat : ℝ) ^ 4 := by unfold SNat4 SNat; norm_num
      have he_r_le : (boxNum : ℝ) / ((r : ℝ) * (SNat : ℝ) * K) +
          |(dir * u0 * D1C).im| * dR + max 0 ((dir * u0 * D1C).re + (dir * u0 ^ 2 * D2C).re) * (dR ^ 2 / 2) ≤
          (e_r : ℝ) / K := by
        have hcd := cdivNat_ge_div (a := 2 * SNat * (boxNum + t1m * du) + t2m * du2) (b := 2 * r * SNat2)
          (by have := hr_ok.1; unfold SNat2; positivity)
        have h1 : (boxNum : ℝ) / ((r : ℝ) * (SNat : ℝ) * K) +
            |(dir * u0 * D1C).im| * dR + max 0 ((dir * u0 * D1C).re + (dir * u0 ^ 2 * D2C).re) * (dR ^ 2 / 2) ≤
            (boxNum : ℝ) / ((r : ℝ) * (SNat : ℝ) * K) +
            ((t1m : ℝ) / ((r : ℝ) * K)) * dR + ((t2m : ℝ) / ((r : ℝ) * K)) * (dR ^ 2 / 2) := by
          rw [ht1_eq]; linarith [mul_le_mul_of_nonneg_right ht2_le (by positivity : 0 ≤ dR ^ 2 / 2)]
        have h2 : (boxNum : ℝ) / ((r : ℝ) * (SNat : ℝ) * K) +
            ((t1m : ℝ) / ((r : ℝ) * K)) * dR + ((t2m : ℝ) / ((r : ℝ) * K)) * (dR ^ 2 / 2) =
            (((2 * SNat * (boxNum + t1m * du) + t2m * du2 : Nat) : ℝ) / ((2 * r * SNat2 : Nat) : ℝ)) / K := by
          dsimp only [dR, du2]; push_cast; rw [hSN2]; field_simp [ne_of_gt hS, ne_of_gt hr_posR, ne_of_gt hK_pos]
        exact h1.trans (by rw [h2]; exact div_le_div_of_nonneg_right hcd (le_of_lt hK_pos))
      have he_s2_le : ‖G2D‖ * dR * ‖dw2‖ + ‖G3D‖ * dR * ‖dw3‖ ≤ (e_s2 : ℝ) / K := by
        have hcd := cdivNat_ge_div (a := ((g2d1r.natAbs + g2d1i.natAbs) * r2_ub + (g3d1r.natAbs + g3d1i.natAbs) * r3_ub) * du)
          (b := SNat2) (by unfold SNat2; omega)
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hg2d_n hdR_nn) hn2 (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hg3d_n hdR_nn) hn3 (norm_nonneg _) (by positivity)
        have h3 : (((g2d1r.natAbs + g2d1i.natAbs : Nat) : ℝ) / K) * dR * ((r2_ub : ℝ) / (SNat : ℝ)) +
            (((g3d1r.natAbs + g3d1i.natAbs : Nat) : ℝ) / K) * dR * ((r3_ub : ℝ) / (SNat : ℝ)) =
            (((((g2d1r.natAbs + g2d1i.natAbs) * r2_ub + (g3d1r.natAbs + g3d1i.natAbs) * r3_ub) * du : Nat) : ℝ) / (SNat2 : ℝ)) / K := by
          dsimp only [dR]; push_cast; rw [hSN2]; field_simp [ne_of_gt hS, ne_of_gt hK_pos]
        exact (add_le_add h1 h2).trans (by rw [h3]; exact div_le_div_of_nonneg_right hcd (le_of_lt hK_pos))
      have he_s3_le : ‖D2C‖ * (dR ^ 3 / 2) +
          (6 * ‖c3.toScaled‖ + 24 * ‖c4.toScaled‖ + 60 * ‖c5.toScaled‖) * (dR ^ 3 / 6) +
          ((2 * ‖a2.toScaled‖ + 6 * ‖a3.toScaled‖ + 12 * ‖a4.toScaled‖ + 20 * ‖a5.toScaled‖) / 2) * dR ^ 2 * ‖dw2‖ +
          ((2 * ‖b2.toScaled‖ + 6 * ‖b3.toScaled‖ + 12 * ‖b4.toScaled‖ + 20 * ‖b5.toScaled‖) / 2) * dR ^ 2 * ‖dw3‖ ≤
          (e_s3 : ℝ) / K := by
        have hcd := cdivNat_ge_div (a := (3 * nd2 + L3N * cd) * du3 + 3 * (L2g2N * r2_ub + L2g3N * r3_ub) * cd * du2)
          (b := 6 * SNat3) (by unfold SNat3; omega)
        have h1 := mul_le_mul_of_nonneg_right hnd2 (by positivity : 0 ≤ dR ^ 3 / 2)
        have h2 := mul_le_mul_of_nonneg_right hL3_le (by positivity : 0 ≤ dR ^ 3 / 6)
        have h3 := mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL2g2_le (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg dR))
          hn2 (norm_nonneg _) (by positivity)
        have h4 := mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL2g3_le (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg dR))
          hn3 (norm_nonneg _) (by positivity)
        have hsum : ((nd2 : ℝ) / K) * (dR ^ 3 / 2) + ((L3N : ℝ) / (SNat : ℝ)) * (dR ^ 3 / 6) +
            ((L2g2N : ℝ) / (SNat : ℝ) / 2) * dR ^ 2 * ((r2_ub : ℝ) / (SNat : ℝ)) +
            ((L2g3N : ℝ) / (SNat : ℝ) / 2) * dR ^ 2 * ((r3_ub : ℝ) / (SNat : ℝ)) =
            ((((3 * nd2 + L3N * cd) * du3 + 3 * (L2g2N * r2_ub + L2g3N * r3_ub) * cd * du2 : Nat) : ℝ) / ((6 * SNat3 : Nat) : ℝ)) / K := by
          dsimp only [K, dR, du2, du3]; push_cast; rw [hSN3]; field_simp [ne_of_gt hS, ne_of_gt hcd_posR]; ring
        have hcomb := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
        exact hcomb.trans (by rw [hsum]; exact div_le_div_of_nonneg_right hcd (le_of_lt hK_pos))
      have he_s4_le : ‖D1C‖ * (dR ^ 4 / 8) + ‖D2C‖ * (dR ^ 4 / 8) ≤ (e_s4 : ℝ) / K := by
        have hcd := cdivNat_ge_div (a := (nd1 + nd2) * du4) (b := 8 * SNat4) (by unfold SNat4; omega)
        have h1 := mul_le_mul_of_nonneg_right hnd1 (by positivity : 0 ≤ dR ^ 4 / 8)
        have h2 := mul_le_mul_of_nonneg_right hnd2 (by positivity : 0 ≤ dR ^ 4 / 8)
        have h3 : ((nd1 : ℝ) / K) * (dR ^ 4 / 8) + ((nd2 : ℝ) / K) * (dR ^ 4 / 8) =
            ((((nd1 + nd2) * du4 : Nat) : ℝ) / ((8 * SNat4 : Nat) : ℝ)) / K := by
          dsimp only [dR, du2, du4]; push_cast; rw [hSN4]; field_simp [ne_of_gt hS, ne_of_gt hK_pos]
        exact (add_le_add h1 h2).trans (by rw [h3]; exact div_le_div_of_nonneg_right hcd (le_of_lt hK_pos))
      have hG2_var : -(‖G2 u - G2 u0‖ * ‖dw2‖) ≤ (dir * ((G2 u - G2 u0) * dw2)).re := by
        have h1 : ‖dir * ((G2 u - G2 u0) * dw2)‖ ≤ ‖G2 u - G2 u0‖ * ‖dw2‖ := by
          rw [norm_mul, norm_mul]
          calc ‖dir‖ * (‖G2 u - G2 u0‖ * ‖dw2‖) ≤ 1 * (‖G2 u - G2 u0‖ * ‖dw2‖) := mul_le_mul_of_nonneg_right hdir_norm (by positivity)
            _ = _ := one_mul _
        linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans h1)).1]
      have hG3_var : -(‖G3 u - G3 u0‖ * ‖dw3‖) ≤ (dir * ((G3 u - G3 u0) * dw3)).re := by
        have h1 : ‖dir * ((G3 u - G3 u0) * dw3)‖ ≤ ‖G3 u - G3 u0‖ * ‖dw3‖ := by
          rw [norm_mul, norm_mul]
          calc ‖dir‖ * (‖G3 u - G3 u0‖ * ‖dw3‖) ≤ 1 * (‖G3 u - G3 u0‖ * ‖dw3‖) := mul_le_mul_of_nonneg_right hdir_norm (by positivity)
            _ = _ := one_mul _
        linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans h1)).1]
      have hG2_arc_m := mul_le_mul_of_nonneg_right hG2_arc (norm_nonneg dw2)
      have hG3_arc_m := mul_le_mul_of_nonneg_right hG3_arc (norm_nonneg dw3)
      have hsplit : (dir * (P u + G2 u * dw2 + G3 u * dw3)).re =
          (dir * P u).re + (dir * (G2 u0 * dw2)).re + (dir * (G3 u0 * dw3)).re +
          (dir * ((G2 u - G2 u0) * dw2)).re + (dir * ((G3 u - G3 u0) * dw3)).re := by
        have : dir * (P u + G2 u * dw2 + G3 u * dw3) =
            dir * P u + dir * (G2 u0 * dw2) + dir * (G3 u0 * dw3) +
            dir * ((G2 u - G2 u0) * dw2) + dir * ((G3 u - G3 u0) * dw3) := by ring
        rw [this]; simp only [Complex.add_re]
      have hokR : (need0 : ℝ) / K + (e_r : ℝ) / K + (e_s2 : ℝ) / K + (e_s3 : ℝ) / K + (e_s4 : ℝ) / K ≤ (base : ℝ) / K := by
        have hnat : ((need0 + e_r + e_s2 + e_s3 + e_s4 : Nat) : ℝ) ≤ (base : ℝ) := Nat.cast_le.mpr hok
        push_cast at hnat
        simpa only [add_div] using div_le_div_of_nonneg_right hnat (le_of_lt hK_pos)
      have hneed0_eq : (need0 : ℝ) / K = ((target : ℝ) + 1 + (rem_unif : ℝ)) / (SNat : ℝ) := by
        dsimp [need0, K]; push_cast; field_simp [ne_of_gt hS, ne_of_gt hcd_posR]
      rw [← hneed0_eq]
      have hd2_split : ‖D2C‖ * (dR ^ 3 / 2 + dR ^ 4 / 8) = ‖D2C‖ * (dR ^ 3 / 2) + ‖D2C‖ * (dR ^ 4 / 8) := by ring
      linarith [hnorm_ge_re, hsplit, hP_arc, hbase_le, hbox_re, hG2_var, hG3_var,
        hG2_arc_m, hG3_arc_m, he_r_le, he_s2_le, he_s3_le, he_s4_le, hokR, hd2_split]
  · have hfalse : (0 < r && p0ns <= r * r) = false := by
      rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto
    simp only [hfalse, Bool.not_false, ↓reduceIte] at hok; simp at hok

private lemma checkArc5_sound
    (c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : GInt)
    (hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target : Nat)
    (nh pn : Bool) (dw2 dw3 : ℂ)
    (hre2 : |dw2.re| ≤ (hx2 : ℝ) / (SNat : ℝ)) (him2 : |dw2.im| ≤ (hy2 : ℝ) / (SNat : ℝ))
    (hn2 : ‖dw2‖ ≤ (r2_ub : ℝ) / (SNat : ℝ))
    (hre3 : |dw3.re| ≤ (hx3 : ℝ) / (SNat : ℝ)) (him3 : |dw3.im| ≤ (hy3 : ℝ) / (SNat : ℝ))
    (hn3 : ‖dw3‖ ≤ (r3_ub : ℝ) / (SNat : ℝ)) :
    ∀ (fuel p q : Nat), 1 ≤ p → p < q → 0 < q →
      checkArc5 c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
        (6*c3.l1Nat + 24*c4.l1Nat + 60*c5.l1Nat)
        (2*a2.l1Nat + 6*a3.l1Nat + 12*a4.l1Nat + 20*a5.l1Nat)
        (2*b2.l1Nat + 6*b3.l1Nat + 12*b4.l1Nat + 20*b5.l1Nat)
        hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target nh pn fuel p q = true →
      ∀ t : ℝ, ((p - 1 : Nat) : ℝ) / (q : ℝ) ≤ t → t ≤ ((p + 1 : Nat) : ℝ) / (q : ℝ) →
        let u := stereoMap nh (if pn then -t else t)
        ((target : ℝ) + 1 + (rem_unif : ℝ)) / (SNat : ℝ) ≤
          ‖polyEvalC [c0,c1,c2,c3,c4,c5] u + polyEvalC [a0,a1,a2,a3,a4,a5] u * dw2 +
           polyEvalC [b0,b1,b2,b3,b4,b5] u * dw3‖ := by
  have hpt_sound : ∀ (p q : Nat), 1 ≤ p → p < q → 0 < q →
      (checkArcPt5 c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
        (6*c3.l1Nat + 24*c4.l1Nat + 60*c5.l1Nat)
        (2*a2.l1Nat + 6*a3.l1Nat + 12*a4.l1Nat + 20*a5.l1Nat)
        (2*b2.l1Nat + 6*b3.l1Nat + 12*b4.l1Nat + 20*b5.l1Nat)
        hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target nh pn p q).1 = true →
      ∀ t : ℝ, ((p - 1 : Nat) : ℝ) / (q : ℝ) ≤ t → t ≤ ((p + 1 : Nat) : ℝ) / (q : ℝ) →
        let u := stereoMap nh (if pn then -t else t)
        ((target : ℝ) + 1 + (rem_unif : ℝ)) / (SNat : ℝ) ≤
          ‖polyEvalC [c0,c1,c2,c3,c4,c5] u + polyEvalC [a0,a1,a2,a3,a4,a5] u * dw2 +
           polyEvalC [b0,b1,b2,b3,b4,b5] u * dw3‖ := by
    intro p q hp1 hpq hq hok t ht_lo ht_hi u
    set q2 := q * q; set p2 := p * p; set cN := q2 + p2
    have hcN_pos : 0 < cN := by dsimp [cN, q2]; positivity
    have hc_ne : (Int.ofNat cN : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (ne_of_gt hcN_pos)
    set ur : Int := if nh then -Int.ofNat (q2 - p2) else Int.ofNat (q2 - p2)
    set ui : Int := if (nh != pn) then -Int.ofNat (2 * p * q) else Int.ofNat (2 * p * q)
    set u0 : ℂ := stereoMap nh (if pn then -((p : ℝ) / (q : ℝ)) else (p : ℝ) / (q : ℝ))
    have hu0_eq : (((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I) / (((Int.ofNat cN : Int) : ℝ) : ℂ) = u0 := by
      have hst := stereoInt_eq_stereoMap nh pn (le_of_lt hpq) hq
      simpa [q2, p2, cN, ur, ui, u0] using hst
    have hcd_eq : (((cN * cN) * (cN * cN) * cN : Nat) : ℝ) = ((Int.ofNat cN : Int) : ℝ) ^ 5 := by
      simp only [Int.ofNat_eq_coe]; push_cast; ring
    have heP := eval5_exact_identities c0 c1 c2 c3 c4 c5 ur ui (Int.ofNat cN) hc_ne
    have heA := eval5_exact_identities a0 a1 a2 a3 a4 a5 ur ui (Int.ofNat cN) hc_ne
    have heB := eval5_exact_identities b0 b1 b2 b3 b4 b5 ur ui (Int.ofNat cN) hc_ne
    have hcd_pos : 0 < (cN * cN) * (cN * cN) * cN := by positivity
    have hK_rew : (S : ℂ) * ((((cN * cN) * (cN * cN) * cN : Nat) : ℝ) : ℂ) =
        (S : ℂ) * (((Int.ofNat cN : Int) : ℝ) : ℂ) ^ 5 := by
      rw [hcd_eq]; push_cast; rfl
    apply checkBounds5_sound c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
      (u0 := u0) hcd_pos (stereoMap_norm_one nh _) (stereoMap_norm_one nh _)
      (stereo_arc_chord_bound nh pn hp1 (le_of_lt hpq) hq ht_lo ht_hi)
      hre2 him2 hn2 hre3 him3 hn3
    · rw [hK_rew, polyEvalC_len6, ← hu0_eq]; exact heP.1
    · rw [hK_rew, ← hu0_eq]; exact heP.2.1
    · rw [hK_rew, ← hu0_eq]; exact heP.2.2
    · rw [hK_rew, polyEvalC_len6, ← hu0_eq]; exact heA.1
    · rw [hK_rew, ← hu0_eq]; exact heA.2.1
    · rw [hK_rew, polyEvalC_len6, ← hu0_eq]; exact heB.1
    · rw [hK_rew, ← hu0_eq]; exact heB.2.1
    · exact hok
  intro fuel
  induction fuel with
  | zero => intro p q hp1 hpq hq hok t ht_lo ht_hi; exact hpt_sound p q hp1 hpq hq hok t ht_lo ht_hi
  | succ f ih =>
    intro p q hp1 hpq hq hok t ht_lo ht_hi
    unfold checkArc5 at hok
    rcases hres : checkArcPt5 c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
      (6*c3.l1Nat + 24*c4.l1Nat + 60*c5.l1Nat)
      (2*a2.l1Nat + 6*a3.l1Nat + 12*a4.l1Nat + 20*a5.l1Nat)
      (2*b2.l1Nat + 6*b3.l1Nat + 12*b4.l1Nat + 20*b5.l1Nat)
      hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target nh pn p q with ⟨ok, abort⟩
    rw [hres] at hok
    cases ok
    · cases abort
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
        have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
        rcases le_or_gt t ((p : ℝ) / (q : ℝ)) with hle | hgt
        · apply ih (2 * p - 1) (2 * q) (by omega) (by omega) (by omega) hok.1 t
          · have h1e : ((2 * p - 1 - 1 : Nat) : ℝ) / ((2 * q : Nat) : ℝ) = ((p - 1 : Nat) : ℝ) / (q : ℝ) := by
              have : 2 * p - 1 - 1 = 2 * (p - 1) := by omega
              rw [this]; push_cast; field_simp [ne_of_gt hqR]
            rw [h1e]; exact ht_lo
          · have h2e : ((2 * p - 1 + 1 : Nat) : ℝ) / ((2 * q : Nat) : ℝ) = (p : ℝ) / (q : ℝ) := by
              have : 2 * p - 1 + 1 = 2 * p := by omega
              rw [this]; push_cast; field_simp [ne_of_gt hqR]
            rw [h2e]; exact hle
        · apply ih (2 * p + 1) (2 * q) (by omega) (by omega) (by omega) hok.2 t
          · have h1e : ((2 * p + 1 - 1 : Nat) : ℝ) / ((2 * q : Nat) : ℝ) = (p : ℝ) / (q : ℝ) := by
              have : 2 * p + 1 - 1 = 2 * p := by omega
              rw [this]; push_cast; field_simp [ne_of_gt hqR]
            rw [h1e]; exact le_of_lt hgt
          · have h2e : ((2 * p + 1 + 1 : Nat) : ℝ) / ((2 * q : Nat) : ℝ) = ((p + 1 : Nat) : ℝ) / (q : ℝ) := by
              have : 2 * p + 1 + 1 = 2 * (p + 1) := by omega
              rw [this]; push_cast; field_simp [ne_of_gt hqR]
            rw [h2e]; exact ht_hi
      · simp at hok
    · exact hpt_sound p q hp1 hpq hq (by rw [hres]) t ht_lo ht_hi

theorem checkCircle5_sound
    {c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : GInt}
    {hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target fuel : Nat}
    {dw2 dw3 : ℂ} {F_exact : ℂ → ℂ}
    (hok : checkCircle5 c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
      hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target fuel = true)
    (hre2 : |dw2.re| ≤ (hx2 : ℝ) / (SNat : ℝ)) (him2 : |dw2.im| ≤ (hy2 : ℝ) / (SNat : ℝ))
    (hn2 : ‖dw2‖ ≤ (r2_ub : ℝ) / (SNat : ℝ))
    (hre3 : |dw3.re| ≤ (hx3 : ℝ) / (SNat : ℝ)) (him3 : |dw3.im| ≤ (hy3 : ℝ) / (SNat : ℝ))
    (hn3 : ‖dw3‖ ≤ (r3_ub : ℝ) / (SNat : ℝ))
    (hF_diff : Differentiable ℂ F_exact)
    (hF_approx : ∀ u : ℂ, ‖u‖ = 1 →
      ‖F_exact u - (polyEvalC [c0,c1,c2,c3,c4,c5] u + polyEvalC [a0,a1,a2,a3,a4,a5] u * dw2 +
                    polyEvalC [b0,b1,b2,b3,b4,b5] u * dw3)‖ ≤ (rem_unif : ℝ) / (SNat : ℝ)) :
    ∀ u : ℂ, ‖u‖ ≤ 1 → (target : ℝ) / (SNat : ℝ) < ‖F_exact u‖ := by
  dsimp only [checkCircle5] at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨hsc, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩⟩
  set P := polyEvalC [c0,c1,c2,c3,c4,c5]
  set G2 := polyEvalC [a0,a1,a2,a3,a4,a5]
  set G3 := polyEvalC [b0,b1,b2,b3,b4,b5]
  have hS := SNat_pos_R
  have hbdy_lin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℂ, ‖u‖ = 1 →
      ((target : ℝ) + 1 + (rem_unif : ℝ)) / (SNat : ℝ) ≤
        ‖P u + G2 u * ((t : ℂ) * dw2) + G3 u * ((t : ℂ) * dw3)‖ := by
    intro t ht u hu
    have ht0 : 0 ≤ t := ht.1; have ht1 : t ≤ 1 := ht.2
    have hre2t : |((t : ℂ) * dw2).re| ≤ (hx2 : ℝ) / (SNat : ℝ) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_nonneg ht0]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans hre2
    have him2t : |((t : ℂ) * dw2).im| ≤ (hy2 : ℝ) / (SNat : ℝ) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul, abs_of_nonneg ht0]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans him2
    have hn2t : ‖(t : ℂ) * dw2‖ ≤ (r2_ub : ℝ) / (SNat : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans hn2
    have hre3t : |((t : ℂ) * dw3).re| ≤ (hx3 : ℝ) / (SNat : ℝ) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_nonneg ht0]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans hre3
    have him3t : |((t : ℂ) * dw3).im| ≤ (hy3 : ℝ) / (SNat : ℝ) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul, abs_of_nonneg ht0]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans him3
    have hn3t : ‖(t : ℂ) * dw3‖ ≤ (r3_ub : ℝ) / (SNat : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans hn3
    rcases unit_circle_eq_stereoMap hu with ⟨nh, pn, s, hs0, hs1, rfl⟩
    have hcover :
        checkArc5 c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
          (6*c3.l1Nat + 24*c4.l1Nat + 60*c5.l1Nat) (2*a2.l1Nat + 6*a3.l1Nat + 12*a4.l1Nat + 20*a5.l1Nat)
          (2*b2.l1Nat + 6*b3.l1Nat + 12*b4.l1Nat + 20*b5.l1Nat) hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target nh pn fuel 1 8 = true →
        checkArc5 c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
          (6*c3.l1Nat + 24*c4.l1Nat + 60*c5.l1Nat) (2*a2.l1Nat + 6*a3.l1Nat + 12*a4.l1Nat + 20*a5.l1Nat)
          (2*b2.l1Nat + 6*b3.l1Nat + 12*b4.l1Nat + 20*b5.l1Nat) hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target nh pn fuel 3 8 = true →
        checkArc5 c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
          (6*c3.l1Nat + 24*c4.l1Nat + 60*c5.l1Nat) (2*a2.l1Nat + 6*a3.l1Nat + 12*a4.l1Nat + 20*a5.l1Nat)
          (2*b2.l1Nat + 6*b3.l1Nat + 12*b4.l1Nat + 20*b5.l1Nat) hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target nh pn fuel 5 8 = true →
        checkArc5 c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
          (6*c3.l1Nat + 24*c4.l1Nat + 60*c5.l1Nat) (2*a2.l1Nat + 6*a3.l1Nat + 12*a4.l1Nat + 20*a5.l1Nat)
          (2*b2.l1Nat + 6*b3.l1Nat + 12*b4.l1Nat + 20*b5.l1Nat) hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target nh pn fuel 7 8 = true →
        ((target : ℝ) + 1 + (rem_unif : ℝ)) / (SNat : ℝ) ≤
          ‖P (stereoMap nh (if pn then -s else s)) +
           G2 (stereoMap nh (if pn then -s else s)) * ((t : ℂ) * dw2) +
           G3 (stereoMap nh (if pn then -s else s)) * ((t : ℂ) * dw3)‖ := by
      intro fa fb fc fd
      by_cases hs14 : s ≤ 2 / 8
      · exact checkArc5_sound c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
          hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target nh pn _ _ hre2t him2t hn2t hre3t him3t hn3t
          fuel 1 8 (by omega) (by omega) (by omega) fa s (by norm_num; exact hs0) (by norm_num; linarith)
      · by_cases hs24 : s ≤ 4 / 8
        · exact checkArc5_sound c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
            hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target nh pn _ _ hre2t him2t hn2t hre3t him3t hn3t
            fuel 3 8 (by omega) (by omega) (by omega) fb s (by norm_num; linarith) (by norm_num; linarith)
        · by_cases hs34 : s ≤ 6 / 8
          · exact checkArc5_sound c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
              hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target nh pn _ _ hre2t him2t hn2t hre3t him3t hn3t
              fuel 5 8 (by omega) (by omega) (by omega) fc s (by norm_num; linarith) (by norm_num; linarith)
          · exact checkArc5_sound c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
              hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target nh pn _ _ hre2t him2t hn2t hre3t him3t hn3t
              fuel 7 8 (by omega) (by omega) (by omega) fd s (by norm_num; linarith) (by norm_num; exact hs1)
    cases nh <;> cases pn
    · exact hcover h1 h2 h3 h4
    · exact hcover h5 h6 h7 h8
    · exact hcover h9 h10 h11 h12
    · exact hcover h13 h14 h15 h16
  set H1 : ℝ → ℂ → ℂ := fun t u => P u + G2 u * ((t : ℂ) * dw2) + G3 u * ((t : ℂ) * dw3)
  have hm1_pos : (0 : ℝ) < ((target : ℝ) + 1 + (rem_unif : ℝ)) / (SNat : ℝ) := by positivity
  have hP0_nz : ∀ u : ℂ, ‖u‖ ≤ 1 → H1 0 u ≠ 0 := by
    intro u hu; have h0 : H1 0 u = P u := by simp [H1]
    rw [h0]; exact schurCohnIList_sound (cc := [c0,c1,c2,c3,c4,c5]) hsc u hu
  have hH1_cont : Continuous (Function.uncurry H1) := by
    dsimp [Function.uncurry, H1]
    refine ((polyEvalC_differentiable _).continuous.comp continuous_snd).add ?_ |>.add ?_
    · exact ((polyEvalC_differentiable _).continuous.comp continuous_snd).mul
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
    · exact ((polyEvalC_differentiable _).continuous.comp continuous_snd).mul
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  have hH1_diff : ∀ t ∈ Icc (0 : ℝ) 1, Differentiable ℂ (H1 t) := fun t _ =>
    ((polyEvalC_differentiable _).add ((polyEvalC_differentiable _).mul (differentiable_const _))).add
      ((polyEvalC_differentiable _).mul (differentiable_const _))
  have hH1_all := zero_free_and_lower_bound_of_homotopy zero_lt_one hm1_pos hH1_cont hH1_diff hP0_nz hbdy_lin
  set H2 : ℝ → ℂ → ℂ := fun t u => (1 - (t : ℂ)) * H1 1 u + (t : ℂ) * F_exact u
  have hm2_pos : (0 : ℝ) < ((target : ℝ) + 1) / (SNat : ℝ) := by positivity
  have hH2_cont : Continuous (Function.uncurry H2) := by
    dsimp [Function.uncurry, H2]
    refine ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst)).mul
      ((hH1_diff 1 (right_mem_Icc.mpr zero_le_one)).continuous.comp continuous_snd)).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul (hF_diff.continuous.comp continuous_snd))
  have hH2_diff : ∀ t ∈ Icc (0 : ℝ) 1, Differentiable ℂ (H2 t) := fun t _ =>
    ((hH1_diff 1 (right_mem_Icc.mpr zero_le_one)).const_mul _).add (hF_diff.const_mul _)
  have hH2_0 : ∀ u : ℂ, ‖u‖ ≤ 1 → H2 0 u ≠ 0 := by
    intro u hu h0
    have heq : H2 0 u = H1 1 u := by simp [H2]
    rw [heq] at h0; have hge := hH1_all 1 (right_mem_Icc.mpr zero_le_one) u hu
    rw [h0, norm_zero] at hge; linarith
  have hH2_bdy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℂ, ‖u‖ = 1 → ((target : ℝ) + 1) / (SNat : ℝ) ≤ ‖H2 t u‖ := by
    intro t ht u hu
    have hrew : H2 t u = H1 1 u + (t : ℂ) * (F_exact u - H1 1 u) := by dsimp [H2]; ring
    rw [hrew]
    have htri := norm_sub_norm_le (H1 1 u) (-((t : ℂ) * (F_exact u - H1 1 u)))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at htri
    have h1 := hbdy_lin 1 (right_mem_Icc.mpr zero_le_one) u hu
    have h2 : H1 1 u = P u + G2 u * dw2 + G3 u * dw3 := by simp [H1]
    have h3 : ‖F_exact u - H1 1 u‖ ≤ (rem_unif : ℝ) / (SNat : ℝ) := by rw [h2]; exact hF_approx u hu
    have h4 : t * ‖F_exact u - H1 1 u‖ ≤ (rem_unif : ℝ) / (SNat : ℝ) :=
      (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h3
    have h1' : ((target : ℝ) + 1 + (rem_unif : ℝ)) / (SNat : ℝ) ≤ ‖H1 1 u‖ := by simpa [H1] using h1
    rw [add_div] at h1'; linarith
  have hH2_all := zero_free_and_lower_bound_of_homotopy zero_lt_one hm2_pos hH2_cont hH2_diff hH2_0 hH2_bdy
  intro u hu
  have h1 := hH2_all 1 (right_mem_Icc.mpr zero_le_one) u hu
  have hF : H2 1 u = F_exact u := by simp [H2]
  rw [hF] at h1
  have hstrict : (target : ℝ) / (SNat : ℝ) < ((target : ℝ) + 1) / (SNat : ℝ) := by
    rw [add_div]; linarith [div_pos zero_lt_one hS]
  linarith

-- ============================================================================
-- PART 5: SOUNDNESS OF `checkCircleGen` (STAGE 0, 1b, 1c, 1d, DOUBLE-CRIT)
-- ============================================================================

private def getC (l : List GInt) (i : Nat) : GInt := l.getD i ⟨0, 0⟩

/-- Exact fraction-free inductive specification of `evalFusedGI.go`! -/
private lemma evalFusedGI_go_exact (u : GInt) (cN : Nat) :
    let c : Int := Int.ofNat cN
    ∀ (rem r2 : List GInt) (k : Nat) (p0 ud1 u2d2 g2_0 g2_d1 upow : GInt) (cd : Nat),
      (r2 = [] ∨ r2.length = rem.length) →
      upow.toComplex = u.toComplex ^ k →
      let res := evalFusedGI.go u c cN rem r2 k p0 ud1 u2d2 g2_0 g2_d1 upow cd
      let d := rem.length
      res.2.2.2.2.2 = cd * cN ^ d ∧
      res.1.toComplex = ((cN : ℝ) : ℂ) ^ d * p0.toComplex +
        ∑ i ∈ Finset.range d, (rem.getD i ⟨0,0⟩).toComplex * u.toComplex ^ (k + i) * ((cN : ℝ) : ℂ) ^ (d - 1 - i) ∧
      res.2.1.toComplex = ((cN : ℝ) : ℂ) ^ d * ud1.toComplex +
        ∑ i ∈ Finset.range d, ((k + i : Nat) : ℂ) * (rem.getD i ⟨0,0⟩).toComplex * u.toComplex ^ (k + i) * ((cN : ℝ) : ℂ) ^ (d - 1 - i) ∧
      res.2.2.1.toComplex = ((cN : ℝ) : ℂ) ^ d * u2d2.toComplex +
        ∑ i ∈ Finset.range d, (((k + i) * (k + i - 1) : Nat) : ℂ) * (rem.getD i ⟨0,0⟩).toComplex * u.toComplex ^ (k + i) * ((cN : ℝ) : ℂ) ^ (d - 1 - i) ∧
      (r2.length = rem.length →
        res.2.2.2.1.toComplex = ((cN : ℝ) : ℂ) ^ d * g2_0.toComplex +
          ∑ i ∈ Finset.range d, (r2.getD i ⟨0,0⟩).toComplex * u.toComplex ^ (k + i) * ((cN : ℝ) : ℂ) ^ (d - 1 - i) ∧
        res.2.2.2.2.1.toComplex = ((cN : ℝ) : ℂ) ^ d * g2_d1.toComplex +
          ∑ i ∈ Finset.range d, ((k + i : Nat) : ℂ) * (r2.getD i ⟨0,0⟩).toComplex * u.toComplex ^ (k + i) * ((cN : ℝ) : ℂ) ^ (d - 1 - i)) := by
  intro c rem
  induction rem with
  | nil =>
    intro r2 k p0 ud1 u2d2 g2_0 g2_d1 upow cd _ _
    simp [evalFusedGI.go]
  | cons ck rest ih =>
    intro r2 k p0 ud1 u2d2 g2_0 g2_d1 upow cd hr2 hup
    cases rest with
    | nil =>
      cases r2 with
      | nil =>
        simp only [evalFusedGI.go, List.length_singleton, List.length_nil, pow_one, Finset.sum_range_one,
          add_zero, Nat.sub_self, pow_zero, mul_one, List.getD, List.getElem?_cons_zero, Option.getD_some,
          GInt.toComplex_add, GInt.toComplex_mul, GInt.toComplex_scale, hup]
        refine ⟨trivial, ?_, ?_, ?_, fun h => by simp at h⟩ <;>
        · dsimp [c]; push_cast; ring
      | cons b2 rest2 =>
        have hnil : rest2 = [] := by
          rcases hr2 with h | h
          · simp at h
          · simp at h; exact h
        subst hnil
        simp only [evalFusedGI.go, List.length_singleton, pow_one, Finset.sum_range_one,
          add_zero, Nat.sub_self, pow_zero, mul_one, List.getD, List.getElem?_cons_zero, Option.getD_some,
          GInt.toComplex_add, GInt.toComplex_mul, GInt.toComplex_scale, hup]
        refine ⟨trivial, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩ <;>
        · dsimp [c]; push_cast; ring
    | cons ck2 rest2 =>
      set tail := ck2 :: rest2
      have hup' : (upow.mul u).toComplex = u.toComplex ^ (k + 1) := by
        rw [GInt.toComplex_mul, hup, pow_succ]
      set term := ck.mul upow
      set p0' := (p0.scale c).add term
      set ud1' := (ud1.scale c).add (term.scale (Int.ofNat k))
      set u2d2' := (u2d2.scale c).add (term.scale (Int.ofNat (k * (k - 1))))
      have hterm : term.toComplex = ck.toComplex * u.toComplex ^ k := by rw [GInt.toComplex_mul, hup]
      have hp0' : p0'.toComplex = ((cN : ℝ) : ℂ) * p0.toComplex + ck.toComplex * u.toComplex ^ k := by
        simp [p0', GInt.toComplex_add, GInt.toComplex_scale, hterm, c]
      have hud1' : ud1'.toComplex = ((cN : ℝ) : ℂ) * ud1.toComplex + (k : ℂ) * ck.toComplex * u.toComplex ^ k := by
        simp [ud1', GInt.toComplex_add, GInt.toComplex_scale, hterm, c]; ring
      have hu2d2' : u2d2'.toComplex = ((cN : ℝ) : ℂ) * u2d2.toComplex + ((k * (k - 1) : Nat) : ℂ) * ck.toComplex * u.toComplex ^ k := by
        simp [u2d2', GInt.toComplex_add, GInt.toComplex_scale, hterm, c]; ring
      have hsum_step : ∀ (f : Nat → GInt → ℂ) (l : List GInt) (head : GInt),
          l.length = tail.length →
          ((cN : ℝ) : ℂ) ^ tail.length * f 0 head +
            ∑ i ∈ Finset.range tail.length, f (i + 1) (l.getD i ⟨0,0⟩) * ((cN : ℝ) : ℂ) ^ (tail.length - 1 - i) =
          ∑ i ∈ Finset.range (tail.length + 1), f i ((head :: l).getD i ⟨0,0⟩) * ((cN : ℝ) : ℂ) ^ (tail.length - i) := by
        intro f l head _
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        have hcongr : ∑ x ∈ Finset.range tail.length, f (x + 1) ((l[x]?).getD ⟨0,0⟩) * ((cN : ℝ) : ℂ) ^ (tail.length - (x + 1)) =
            ∑ i ∈ Finset.range tail.length, f (i + 1) (l.getD i ⟨0,0⟩) * ((cN : ℝ) : ℂ) ^ (tail.length - 1 - i) := by
          apply Finset.sum_congr rfl; intro i _
          simp only [List.getD, show tail.length - (i + 1) = tail.length - 1 - i by omega]
        rw [hcongr, mul_comm (f 0 head), add_comm (∑ _ ∈ _, _)]; rfl
      cases r2 with
      | nil =>
        have hrec := ih [] (k + 1) p0' ud1' u2d2' g2_0 g2_d1 (upow.mul u) (cd * cN) (Or.inl rfl) hup'
        rcases hrec with ⟨hcd_r, hp0_r, hud1_r, hu2d2_r, _⟩
        have hstep : evalFusedGI.go u c cN (ck :: tail) [] k p0 ud1 u2d2 g2_0 g2_d1 upow cd =
            evalFusedGI.go u c cN tail [] (k + 1) p0' ud1' u2d2' g2_0 g2_d1 (upow.mul u) (cd * cN) := rfl
        rw [hstep]
        refine ⟨by rw [hcd_r]; simp only [List.length_cons, pow_succ']; ring, ?_, ?_, ?_, fun h => by simp at h⟩
        · rw [hp0_r, hp0']
          have hs := hsum_step (fun i g => g.toComplex * u.toComplex ^ (k + i)) tail ck rfl
          simp only [add_zero] at hs
          have hidx : ∀ i, k + 1 + i = k + (i + 1) := fun i => by omega
          simp only [hidx, List.length_cons, Nat.add_sub_cancel]
          rw [pow_succ]; linear_combination hs
        · rw [hud1_r, hud1']
          have hs := hsum_step (fun i g => ((k + i : Nat) : ℂ) * g.toComplex * u.toComplex ^ (k + i)) tail ck rfl
          simp only [add_zero] at hs
          have hidx : ∀ i, k + 1 + i = k + (i + 1) := fun i => by omega
          simp only [hidx, List.length_cons, Nat.add_sub_cancel]
          rw [pow_succ]; linear_combination hs
        · rw [hu2d2_r, hu2d2']
          have hs := hsum_step (fun i g => (((k + i) * (k + i - 1) : Nat) : ℂ) * g.toComplex * u.toComplex ^ (k + i)) tail ck rfl
          simp only [add_zero] at hs
          have hidx : ∀ i, k + 1 + i = k + (i + 1) := fun i => by omega
          simp only [hidx, List.length_cons, Nat.add_sub_cancel]
          rw [pow_succ]; linear_combination hs
      | cons b2 brest =>
        have hblen : brest.length = tail.length := by
          rcases hr2 with h | h
          · simp at h
          · simp only [List.length_cons, Nat.succ.injEq] at h; exact h
        set t2 := b2.mul upow
        set g2_0' := (g2_0.scale c).add t2
        set g2_d1' := (g2_d1.scale c).add (t2.scale (Int.ofNat k))
        have ht2 : t2.toComplex = b2.toComplex * u.toComplex ^ k := by rw [GInt.toComplex_mul, hup]
        have hg2_0' : g2_0'.toComplex = ((cN : ℝ) : ℂ) * g2_0.toComplex + b2.toComplex * u.toComplex ^ k := by
          simp [g2_0', GInt.toComplex_add, GInt.toComplex_scale, ht2, c]
        have hg2_d1' : g2_d1'.toComplex = ((cN : ℝ) : ℂ) * g2_d1.toComplex + (k : ℂ) * b2.toComplex * u.toComplex ^ k := by
          simp [g2_d1', GInt.toComplex_add, GInt.toComplex_scale, ht2, c]; ring
        have hrec := ih brest (k + 1) p0' ud1' u2d2' g2_0' g2_d1' (upow.mul u) (cd * cN) (Or.inr hblen) hup'
        rcases hrec with ⟨hcd_r, hp0_r, hud1_r, hu2d2_r, hg2_r⟩
        rcases hg2_r hblen with ⟨hg2_0_r, hg2_d1_r⟩
        have hstep : evalFusedGI.go u c cN (ck :: tail) (b2 :: brest) k p0 ud1 u2d2 g2_0 g2_d1 upow cd =
            evalFusedGI.go u c cN tail brest (k + 1) p0' ud1' u2d2' g2_0' g2_d1' (upow.mul u) (cd * cN) := rfl
        rw [hstep]
        have hidx : ∀ i, k + 1 + i = k + (i + 1) := fun i => by omega
        refine ⟨by rw [hcd_r]; simp only [List.length_cons, pow_succ']; ring, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩
        · rw [hp0_r, hp0']
          have hs := hsum_step (fun i g => g.toComplex * u.toComplex ^ (k + i)) tail ck rfl
          simp only [add_zero] at hs
          simp only [hidx, List.length_cons, Nat.add_sub_cancel]; rw [pow_succ]; linear_combination hs
        · rw [hud1_r, hud1']
          have hs := hsum_step (fun i g => ((k + i : Nat) : ℂ) * g.toComplex * u.toComplex ^ (k + i)) tail ck rfl
          simp only [add_zero] at hs
          simp only [hidx, List.length_cons, Nat.add_sub_cancel]; rw [pow_succ]; linear_combination hs
        · rw [hu2d2_r, hu2d2']
          have hs := hsum_step (fun i g => (((k + i) * (k + i - 1) : Nat) : ℂ) * g.toComplex * u.toComplex ^ (k + i)) tail ck rfl
          simp only [add_zero] at hs
          simp only [hidx, List.length_cons, Nat.add_sub_cancel]; rw [pow_succ]; linear_combination hs
        · rw [hg2_0_r, hg2_0']
          have hs := hsum_step (fun i g => g.toComplex * u.toComplex ^ (k + i)) brest b2 hblen
          simp only [add_zero] at hs
          simp only [hidx, List.length_cons, Nat.add_sub_cancel]; rw [pow_succ]; linear_combination hs
        · rw [hg2_d1_r, hg2_d1']
          have hs := hsum_step (fun i g => ((k + i : Nat) : ℂ) * g.toComplex * u.toComplex ^ (k + i)) brest b2 hblen
          simp only [add_zero] at hs
          simp only [hidx, List.length_cons, Nat.add_sub_cancel]; rw [pow_succ]; linear_combination hs

private lemma evalFusedGI_len678 (cc d2_cc : List GInt) (ur ui : Int) (cN : Nat) (hcN : 0 < cN)
    (hclen : cc.length = 6 ∨ cc.length = 7 ∨ cc.length = 8)
    (hd2len : d2_cc.isEmpty = true ∨ d2_cc.length = cc.length) :
    let c : Int := Int.ofNat cN
    let ev := evalFusedGI cc d2_cc ⟨ur, ui⟩ c
    let u0 : ℂ := (((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I) / ((cN : ℝ) : ℂ)
    let K : ℂ := (S : ℂ) * ((ev.2.2.2.2.2 : ℝ) : ℂ)
    let c0 := (getC cc 0).toScaled; let c1 := (getC cc 1).toScaled
    let c2 := (getC cc 2).toScaled; let c3 := (getC cc 3).toScaled
    let c4 := (getC cc 4).toScaled; let c5 := (getC cc 5).toScaled
    let c6 := (getC cc 6).toScaled; let c7 := (getC cc 7).toScaled
    let a0 := (getC d2_cc 0).toScaled; let a1 := (getC d2_cc 1).toScaled
    let a2 := (getC d2_cc 2).toScaled; let a3 := (getC d2_cc 3).toScaled
    let a4 := (getC d2_cc 4).toScaled; let a5 := (getC d2_cc 5).toScaled
    let a6 := (getC d2_cc 6).toScaled; let a7 := (getC d2_cc 7).toScaled
    0 < ev.2.2.2.2.2 ∧
    (∀ z : ℂ, polyEvalC cc z = c0 + c1*z + c2*z^2 + c3*z^3 + c4*z^4 + c5*z^5 + c6*z^6 + c7*z^7) ∧
    (∀ z : ℂ, polyEvalC d2_cc z = a0 + a1*z + a2*z^2 + a3*z^3 + a4*z^4 + a5*z^5 + a6*z^6 + a7*z^7) ∧
    ev.1.toComplex = K * polyEvalC cc u0 ∧
    ev.2.1.toComplex = K * (u0 * (c1 + 2*c2*u0 + 3*c3*u0^2 + 4*c4*u0^3 + 5*c5*u0^4 + 6*c6*u0^5 + 7*c7*u0^6)) ∧
    ev.2.2.1.toComplex = K * (u0^2 * (2*c2 + 6*c3*u0 + 12*c4*u0^2 + 20*c5*u0^3 + 30*c6*u0^4 + 42*c7*u0^5)) ∧
    (d2_cc.isEmpty = false →
      ev.2.2.2.1.toComplex = K * polyEvalC d2_cc u0 ∧
      ev.2.2.2.2.1.toComplex = K * (u0 * (a1 + 2*a2*u0 + 3*a3*u0^2 + 4*a4*u0^3 + 5*a5*u0^4 + 6*a6*u0^5 + 7*a7*u0^6))) ∧
    6*‖c3‖ + 24*‖c4‖ + 60*‖c5‖ + 120*‖c6‖ + 210*‖c7‖ ≤ (computeL3GI cc : ℝ) / (SNat : ℝ) ∧
    2*‖a2‖ + 6*‖a3‖ + 12*‖a4‖ + 20*‖a5‖ + 30*‖a6‖ + 42*‖a7‖ ≤ (computeL2GI d2_cc : ℝ) / (SNat : ℝ) := by
  have hcC : ((cN : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hcN)
  have hSC : (S : ℂ) ≠ 0 := S_ne_C
  have hS := SNat_pos_R
  have hSeq := SNat_eq_S
  have hz0 : (⟨0, 0⟩ : GInt).toComplex = 0 := by simp [GInt.toComplex]
  have hz0s : (⟨0, 0⟩ : GInt).toScaled = 0 := by simp [GInt.toScaled, GInt.toComplex]
  have hu_eq : (⟨ur, ui⟩ : GInt).toComplex = ((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I := rfl
  have hpow_u0 : ∀ k d : Nat, k ≤ d →
      ((cN : ℝ) : ℂ) ^ d * ((((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I) / ((cN : ℝ) : ℂ)) ^ k =
      ((⟨ur, ui⟩ : GInt).toComplex) ^ k * ((cN : ℝ) : ℂ) ^ (d - k) := by
    intro k d hkd
    rw [div_pow, hu_eq]
    have hsplit : ((cN : ℝ) : ℂ) ^ d = ((cN : ℝ) : ℂ) ^ k * ((cN : ℝ) : ℂ) ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkd]
    rw [hsplit]
    field_simp [hcC]
  have hsc_mul : ∀ g : GInt, (S : ℂ) * g.toScaled = g.toComplex := fun g => by
    simp [GInt.toScaled, mul_div_cancel₀ _ hSC]
  -- Extract general `evalFusedGI` identities from `evalFusedGI_go_exact`!
  cases cc with
  | nil => simp at hclen
  | cons c0 crest =>
    have hr2_ok : (match d2_cc with | [] => [] | _ :: bs => bs) = [] ∨
        (match d2_cc with | [] => [] | _ :: bs => bs).length = crest.length := by
      cases d2_cc with
      | nil => exact Or.inl rfl
      | cons _ bs =>
        rcases hd2len with h | h
        · simp at h
        · right; simp only [List.length_cons, Nat.succ.injEq] at h; exact h
    have hterm_eq : ∀ (g : GInt) (k d : Nat), k ≤ d →
        (S : ℂ) * ((cN : ℝ) : ℂ) ^ d * (g.toScaled * ((((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I) / ((cN : ℝ) : ℂ)) ^ k) =
        g.toComplex * (⟨ur, ui⟩ : GInt).toComplex ^ k * ((cN : ℝ) : ℂ) ^ (d - k) := by
      intro g k d hkd
      calc (S : ℂ) * ((cN : ℝ) : ℂ) ^ d * (g.toScaled * ((((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I) / ((cN : ℝ) : ℂ)) ^ k)
          = ((S : ℂ) * g.toScaled) * (((cN : ℝ) : ℂ) ^ d * ((((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I) / ((cN : ℝ) : ℂ)) ^ k) := by ring
        _ = g.toComplex * ((⟨ur, ui⟩ : GInt).toComplex ^ k * ((cN : ℝ) : ℂ) ^ (d - k)) := by rw [hsc_mul, hpow_u0 k d hkd]
        _ = g.toComplex * (⟨ur, ui⟩ : GInt).toComplex ^ k * ((cN : ℝ) : ℂ) ^ (d - k) := by ring
    -- Helper to match polynomial evaluation & derivative sums for degrees 5, 6, 7!
    have hmain_cc : ∀ (l : List GInt), l.length = 6 ∨ l.length = 7 ∨ l.length = 8 →
        ∀ (u0 : ℂ), u0 = (((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I) / ((cN : ℝ) : ℂ) →
        (∀ z : ℂ, polyEvalC l z = (getC l 0).toScaled + (getC l 1).toScaled*z + (getC l 2).toScaled*z^2 +
          (getC l 3).toScaled*z^3 + (getC l 4).toScaled*z^4 + (getC l 5).toScaled*z^5 +
          (getC l 6).toScaled*z^6 + (getC l 7).toScaled*z^7) ∧
        (∀ h0 : l ≠ [],
          let hd := l.head h0; let tl := l.tail; let d := tl.length
          ((cN : ℝ) : ℂ) ^ d * hd.toComplex +
            ∑ i ∈ Finset.range d, (tl.getD i ⟨0,0⟩).toComplex * (⟨ur, ui⟩ : GInt).toComplex ^ (1 + i) * ((cN : ℝ) : ℂ) ^ (d - 1 - i) =
          (S : ℂ) * ((cN : ℝ) : ℂ) ^ d * polyEvalC l u0) ∧
        (∀ h0 : l ≠ [],
          let tl := l.tail; let d := tl.length
          ∑ i ∈ Finset.range d, ((1 + i : Nat) : ℂ) * (tl.getD i ⟨0,0⟩).toComplex * (⟨ur, ui⟩ : GInt).toComplex ^ (1 + i) * ((cN : ℝ) : ℂ) ^ (d - 1 - i) =
          (S : ℂ) * ((cN : ℝ) : ℂ) ^ d * (u0 * ((getC l 1).toScaled + 2*(getC l 2).toScaled*u0 +
            3*(getC l 3).toScaled*u0^2 + 4*(getC l 4).toScaled*u0^3 + 5*(getC l 5).toScaled*u0^4 +
            6*(getC l 6).toScaled*u0^5 + 7*(getC l 7).toScaled*u0^6))) ∧
        (∀ h0 : l ≠ [],
          let tl := l.tail; let d := tl.length
          ∑ i ∈ Finset.range d, (((1 + i) * (1 + i - 1) : Nat) : ℂ) * (tl.getD i ⟨0,0⟩).toComplex * (⟨ur, ui⟩ : GInt).toComplex ^ (1 + i) * ((cN : ℝ) : ℂ) ^ (d - 1 - i) =
          (S : ℂ) * ((cN : ℝ) : ℂ) ^ d * (u0^2 * (2*(getC l 2).toScaled + 6*(getC l 3).toScaled*u0 +
            12*(getC l 4).toScaled*u0^2 + 20*(getC l 5).toScaled*u0^3 + 30*(getC l 6).toScaled*u0^4 +
            42*(getC l 7).toScaled*u0^5))) := by
      intro l hl u0 hu0_d
      subst hu0_d
      set w0 := (((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I) / ((cN : ℝ) : ℂ)
      match l with
      | [x0,x1,x2,x3,x4,x5] =>
        refine ⟨fun z => by simp [getC, hz0s, polyEvalC_len6], fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
        · simp only [List.head_cons, List.tail_cons, List.length_cons, List.length_nil, polyEvalC_len6,
            Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have h0 := hsc_mul x0; have h1 := hterm_eq x1 1 5 (by omega); have h2 := hterm_eq x2 2 5 (by omega)
          have h3 := hterm_eq x3 3 5 (by omega); have h4 := hterm_eq x4 4 5 (by omega); have h5 := hterm_eq x5 5 5 (by omega)
          linear_combination -((cN : ℝ) : ℂ) ^ 5 * h0 - h1 - h2 - h3 - h4 - h5
        · simp only [List.tail_cons, List.length_cons, List.length_nil, getC, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some,
            Option.getD_none, hz0s, mul_zero, zero_mul, add_zero, Finset.sum_range_succ,
            Finset.range_zero, Finset.sum_empty, zero_add]
          have h1 := hterm_eq x1 1 5 (by omega); have h2 := hterm_eq x2 2 5 (by omega)
          have h3 := hterm_eq x3 3 5 (by omega); have h4 := hterm_eq x4 4 5 (by omega); have h5 := hterm_eq x5 5 5 (by omega)
          linear_combination -h1 - 2 * h2 - 3 * h3 - 4 * h4 - 5 * h5
        · simp only [List.tail_cons, List.length_cons, List.length_nil, getC, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some,
            Option.getD_none, hz0s, mul_zero, zero_mul, add_zero, Finset.sum_range_succ,
            Finset.range_zero, Finset.sum_empty, zero_add]
          have h2 := hterm_eq x2 2 5 (by omega); have h3 := hterm_eq x3 3 5 (by omega)
          have h4 := hterm_eq x4 4 5 (by omega); have h5 := hterm_eq x5 5 5 (by omega)
          linear_combination -2 * h2 - 6 * h3 - 12 * h4 - 20 * h5
      | [x0,x1,x2,x3,x4,x5,x6] =>
        refine ⟨fun z => by simp [getC, hz0s, polyEvalC_len7], fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
        · simp only [List.head_cons, List.tail_cons, List.length_cons, List.length_nil, polyEvalC_len7,
            Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have h0 := hsc_mul x0; have h1 := hterm_eq x1 1 6 (by omega); have h2 := hterm_eq x2 2 6 (by omega)
          have h3 := hterm_eq x3 3 6 (by omega); have h4 := hterm_eq x4 4 6 (by omega)
          have h5 := hterm_eq x5 5 6 (by omega); have h6 := hterm_eq x6 6 6 (by omega)
          linear_combination -((cN : ℝ) : ℂ) ^ 6 * h0 - h1 - h2 - h3 - h4 - h5 - h6
        · simp only [List.tail_cons, List.length_cons, List.length_nil, getC, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some,
            Option.getD_none, hz0s, mul_zero, zero_mul, add_zero, Finset.sum_range_succ,
            Finset.range_zero, Finset.sum_empty, zero_add]
          have h1 := hterm_eq x1 1 6 (by omega); have h2 := hterm_eq x2 2 6 (by omega)
          have h3 := hterm_eq x3 3 6 (by omega); have h4 := hterm_eq x4 4 6 (by omega)
          have h5 := hterm_eq x5 5 6 (by omega); have h6 := hterm_eq x6 6 6 (by omega)
          linear_combination -h1 - 2 * h2 - 3 * h3 - 4 * h4 - 5 * h5 - 6 * h6
        · simp only [List.tail_cons, List.length_cons, List.length_nil, getC, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some,
            Option.getD_none, hz0s, mul_zero, zero_mul, add_zero, Finset.sum_range_succ,
            Finset.range_zero, Finset.sum_empty, zero_add]
          have h2 := hterm_eq x2 2 6 (by omega); have h3 := hterm_eq x3 3 6 (by omega)
          have h4 := hterm_eq x4 4 6 (by omega); have h5 := hterm_eq x5 5 6 (by omega); have h6 := hterm_eq x6 6 6 (by omega)
          linear_combination -2 * h2 - 6 * h3 - 12 * h4 - 20 * h5 - 30 * h6
      | [x0,x1,x2,x3,x4,x5,x6,x7] =>
        refine ⟨fun z => by simp [getC, hz0s, polyEvalC_len8], fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
        · simp only [List.head_cons, List.tail_cons, List.length_cons, List.length_nil, polyEvalC_len8,
            Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have h0 := hsc_mul x0; have h1 := hterm_eq x1 1 7 (by omega); have h2 := hterm_eq x2 2 7 (by omega)
          have h3 := hterm_eq x3 3 7 (by omega); have h4 := hterm_eq x4 4 7 (by omega)
          have h5 := hterm_eq x5 5 7 (by omega); have h6 := hterm_eq x6 6 7 (by omega); have h7 := hterm_eq x7 7 7 (by omega)
          linear_combination -((cN : ℝ) : ℂ) ^ 7 * h0 - h1 - h2 - h3 - h4 - h5 - h6 - h7
        · simp only [List.tail_cons, List.length_cons, List.length_nil, getC, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some,
            Option.getD_none, hz0s, mul_zero, zero_mul, add_zero, Finset.sum_range_succ,
            Finset.range_zero, Finset.sum_empty, zero_add]
          have h1 := hterm_eq x1 1 7 (by omega); have h2 := hterm_eq x2 2 7 (by omega)
          have h3 := hterm_eq x3 3 7 (by omega); have h4 := hterm_eq x4 4 7 (by omega)
          have h5 := hterm_eq x5 5 7 (by omega); have h6 := hterm_eq x6 6 7 (by omega); have h7 := hterm_eq x7 7 7 (by omega)
          linear_combination -h1 - 2 * h2 - 3 * h3 - 4 * h4 - 5 * h5 - 6 * h6 - 7 * h7
        · simp only [List.tail_cons, List.length_cons, List.length_nil, getC, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some,
            Option.getD_none, hz0s, mul_zero, zero_mul, add_zero, Finset.sum_range_succ,
            Finset.range_zero, Finset.sum_empty, zero_add]
          have h2 := hterm_eq x2 2 7 (by omega); have h3 := hterm_eq x3 3 7 (by omega)
          have h4 := hterm_eq x4 4 7 (by omega); have h5 := hterm_eq x5 5 7 (by omega)
          have h6 := hterm_eq x6 6 7 (by omega); have h7 := hterm_eq x7 7 7 (by omega)
          linear_combination -2 * h2 - 6 * h3 - 12 * h4 - 20 * h5 - 30 * h6 - 42 * h7
      | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_ => simp at hl
    have hL3_bound : 6*‖(getC (c0 :: crest) 3).toScaled‖ + 24*‖(getC (c0 :: crest) 4).toScaled‖ +
        60*‖(getC (c0 :: crest) 5).toScaled‖ + 120*‖(getC (c0 :: crest) 6).toScaled‖ +
        210*‖(getC (c0 :: crest) 7).toScaled‖ ≤ (computeL3GI (c0 :: crest) : ℝ) / (SNat : ℝ) := by
      match c0 :: crest, hclen with
      | [_,_,_,x3,x4,x5], _ =>
        simp only [getC, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
          Option.getD_some, Option.getD_none, hz0s, norm_zero, mul_zero, add_zero, computeL3GI, norm_toScaled, ← hSeq]
        push_cast
        have h3 := GInt.norm_le_l1Nat x3; have h4 := GInt.norm_le_l1Nat x4; have h5 := GInt.norm_le_l1Nat x5
        rw [show 6*(‖x3.toComplex‖/(SNat:ℝ)) + 24*(‖x4.toComplex‖/(SNat:ℝ)) + 60*(‖x5.toComplex‖/(SNat:ℝ)) =
            (6*‖x3.toComplex‖ + 24*‖x4.toComplex‖ + 60*‖x5.toComplex‖)/(SNat:ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hS)
      | [_,_,_,x3,x4,x5,x6], _ =>
        simp only [getC, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
          Option.getD_some, Option.getD_none, hz0s, norm_zero, mul_zero, add_zero, computeL3GI, norm_toScaled, ← hSeq]
        push_cast
        have h3 := GInt.norm_le_l1Nat x3; have h4 := GInt.norm_le_l1Nat x4
        have h5 := GInt.norm_le_l1Nat x5; have h6 := GInt.norm_le_l1Nat x6
        rw [show 6*(‖x3.toComplex‖/(SNat:ℝ)) + 24*(‖x4.toComplex‖/(SNat:ℝ)) + 60*(‖x5.toComplex‖/(SNat:ℝ)) + 120*(‖x6.toComplex‖/(SNat:ℝ)) =
            (6*‖x3.toComplex‖ + 24*‖x4.toComplex‖ + 60*‖x5.toComplex‖ + 120*‖x6.toComplex‖)/(SNat:ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hS)
      | [_,_,_,x3,x4,x5,x6,x7], _ =>
        simp only [getC, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, computeL3GI, norm_toScaled, ← hSeq]
        push_cast
        have h3 := GInt.norm_le_l1Nat x3; have h4 := GInt.norm_le_l1Nat x4
        have h5 := GInt.norm_le_l1Nat x5; have h6 := GInt.norm_le_l1Nat x6; have h7 := GInt.norm_le_l1Nat x7
        rw [show 6*(‖x3.toComplex‖/(SNat:ℝ)) + 24*(‖x4.toComplex‖/(SNat:ℝ)) + 60*(‖x5.toComplex‖/(SNat:ℝ)) +
            120*(‖x6.toComplex‖/(SNat:ℝ)) + 210*(‖x7.toComplex‖/(SNat:ℝ)) =
            (6*‖x3.toComplex‖ + 24*‖x4.toComplex‖ + 60*‖x5.toComplex‖ + 120*‖x6.toComplex‖ + 210*‖x7.toComplex‖)/(SNat:ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hS)
    have hL2_bound : 2*‖(getC d2_cc 2).toScaled‖ + 6*‖(getC d2_cc 3).toScaled‖ +
        12*‖(getC d2_cc 4).toScaled‖ + 20*‖(getC d2_cc 5).toScaled‖ +
        30*‖(getC d2_cc 6).toScaled‖ + 42*‖(getC d2_cc 7).toScaled‖ ≤ (computeL2GI d2_cc : ℝ) / (SNat : ℝ) := by
      rcases hd2len with hemp | hlen
      · have hnil : d2_cc = [] := List.isEmpty_iff.mp hemp
        subst hnil; simp [getC, hz0s, computeL2GI]
      · have hd2_678 : d2_cc.length = 6 ∨ d2_cc.length = 7 ∨ d2_cc.length = 8 := by rw [hlen]; exact hclen
        match d2_cc, hd2_678 with
        | [_,_,x2,x3,x4,x5], _ =>
          simp only [getC, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
            Option.getD_some, Option.getD_none, hz0s, norm_zero, mul_zero, add_zero, computeL2GI, norm_toScaled, ← hSeq]
          push_cast
          have h2 := GInt.norm_le_l1Nat x2; have h3 := GInt.norm_le_l1Nat x3
          have h4 := GInt.norm_le_l1Nat x4; have h5 := GInt.norm_le_l1Nat x5
          rw [show 2*(‖x2.toComplex‖/(SNat:ℝ)) + 6*(‖x3.toComplex‖/(SNat:ℝ)) + 12*(‖x4.toComplex‖/(SNat:ℝ)) + 20*(‖x5.toComplex‖/(SNat:ℝ)) =
              (2*‖x2.toComplex‖ + 6*‖x3.toComplex‖ + 12*‖x4.toComplex‖ + 20*‖x5.toComplex‖)/(SNat:ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hS)
        | [_,_,x2,x3,x4,x5,x6], _ =>
          simp only [getC, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
            Option.getD_some, Option.getD_none, hz0s, norm_zero, mul_zero, add_zero, computeL2GI, norm_toScaled, ← hSeq]
          push_cast
          have h2 := GInt.norm_le_l1Nat x2; have h3 := GInt.norm_le_l1Nat x3
          have h4 := GInt.norm_le_l1Nat x4; have h5 := GInt.norm_le_l1Nat x5; have h6 := GInt.norm_le_l1Nat x6
          rw [show 2*(‖x2.toComplex‖/(SNat:ℝ)) + 6*(‖x3.toComplex‖/(SNat:ℝ)) + 12*(‖x4.toComplex‖/(SNat:ℝ)) +
              20*(‖x5.toComplex‖/(SNat:ℝ)) + 30*(‖x6.toComplex‖/(SNat:ℝ)) =
              (2*‖x2.toComplex‖ + 6*‖x3.toComplex‖ + 12*‖x4.toComplex‖ + 20*‖x5.toComplex‖ + 30*‖x6.toComplex‖)/(SNat:ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hS)
        | [_,_,x2,x3,x4,x5,x6,x7], _ =>
          simp only [getC, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, computeL2GI, norm_toScaled, ← hSeq]
          push_cast
          have h2 := GInt.norm_le_l1Nat x2; have h3 := GInt.norm_le_l1Nat x3; have h4 := GInt.norm_le_l1Nat x4
          have h5 := GInt.norm_le_l1Nat x5; have h6 := GInt.norm_le_l1Nat x6; have h7 := GInt.norm_le_l1Nat x7
          rw [show 2*(‖x2.toComplex‖/(SNat:ℝ)) + 6*(‖x3.toComplex‖/(SNat:ℝ)) + 12*(‖x4.toComplex‖/(SNat:ℝ)) +
              20*(‖x5.toComplex‖/(SNat:ℝ)) + 30*(‖x6.toComplex‖/(SNat:ℝ)) + 42*(‖x7.toComplex‖/(SNat:ℝ)) =
              (2*‖x2.toComplex‖ + 6*‖x3.toComplex‖ + 12*‖x4.toComplex‖ + 20*‖x5.toComplex‖ + 30*‖x6.toComplex‖ + 42*‖x7.toComplex‖)/(SNat:ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hS)
    rcases hmain_cc (c0 :: crest) hclen _ rfl with ⟨hP_poly, hP_s0, hP_s1, hP_s2⟩
    cases d2_cc with
    | nil =>
      have hex := evalFusedGI_go_exact ⟨ur, ui⟩ cN crest [] 1 c0 ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ ⟨ur, ui⟩ 1 (Or.inl rfl) (by rw [pow_one])
      rcases hex with ⟨hcd_eq, hp0_eq, hd1_eq, hd2_eq, _⟩
      have hev_eq : evalFusedGI (c0 :: crest) [] ⟨ur, ui⟩ (Int.ofNat cN) =
          evalFusedGI.go ⟨ur, ui⟩ (Int.ofNat cN) cN crest [] 1 c0 ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ ⟨ur, ui⟩ 1 := rfl
      have hcd_val : (evalFusedGI (c0 :: crest) [] ⟨ur, ui⟩ (Int.ofNat cN)).2.2.2.2.2 = cN ^ crest.length := by
        rw [hev_eq, hcd_eq, one_mul]
      have hcd_pos : 0 < (evalFusedGI (c0 :: crest) [] ⟨ur, ui⟩ (Int.ofNat cN)).2.2.2.2.2 := by
        rw [hcd_val]; positivity
      have hK_val : (S : ℂ) * (((evalFusedGI (c0 :: crest) [] ⟨ur, ui⟩ (Int.ofNat cN)).2.2.2.2.2 : ℝ) : ℂ) =
          (S : ℂ) * ((cN : ℝ) : ℂ) ^ crest.length := by rw [hcd_val]; push_cast; rfl
      refine ⟨hcd_pos, hP_poly, fun z => by simp [getC, hz0s, polyEvalC], ?_, ?_, ?_, fun h => by simp at h, hL3_bound, hL2_bound⟩
      · rw [hK_val, hev_eq, hp0_eq]; exact hP_s0 (List.cons_ne_nil _ _)
      · rw [hK_val, hev_eq, hd1_eq, hz0, mul_zero, zero_add]; exact hP_s1 (List.cons_ne_nil _ _)
      · rw [hK_val, hev_eq, hd2_eq, hz0, mul_zero, zero_add]; exact hP_s2 (List.cons_ne_nil _ _)
    | cons a0 arest =>
      have hlen : (a0 :: arest).length = (c0 :: crest).length := by
        rcases hd2len with h | h
        · simp at h
        · exact h
      have hal : arest.length = crest.length := by simp only [List.length_cons, Nat.succ.injEq] at hlen; exact hlen
      have hex := evalFusedGI_go_exact ⟨ur, ui⟩ cN crest arest 1 c0 ⟨0,0⟩ ⟨0,0⟩ a0 ⟨0,0⟩ ⟨ur, ui⟩ 1 (Or.inr hal) (by rw [pow_one])
      rcases hex with ⟨hcd_eq, hp0_eq, hd1_eq, hd2_eq, hg2_eq⟩
      rcases hg2_eq hal with ⟨hg0, hg1⟩
      rcases hmain_cc (a0 :: arest) (by rw [hlen]; exact hclen) _ rfl with ⟨hA_poly, hA_s0, hA_s1, _⟩
      have hev_eq : evalFusedGI (c0 :: crest) (a0 :: arest) ⟨ur, ui⟩ (Int.ofNat cN) =
          evalFusedGI.go ⟨ur, ui⟩ (Int.ofNat cN) cN crest arest 1 c0 ⟨0,0⟩ ⟨0,0⟩ a0 ⟨0,0⟩ ⟨ur, ui⟩ 1 := rfl
      have hcd_val : (evalFusedGI (c0 :: crest) (a0 :: arest) ⟨ur, ui⟩ (Int.ofNat cN)).2.2.2.2.2 = cN ^ crest.length := by
        rw [hev_eq, hcd_eq, one_mul]
      have hcd_pos : 0 < (evalFusedGI (c0 :: crest) (a0 :: arest) ⟨ur, ui⟩ (Int.ofNat cN)).2.2.2.2.2 := by
        rw [hcd_val]; positivity
      have hK_val : (S : ℂ) * (((evalFusedGI (c0 :: crest) (a0 :: arest) ⟨ur, ui⟩ (Int.ofNat cN)).2.2.2.2.2 : ℝ) : ℂ) =
          (S : ℂ) * ((cN : ℝ) : ℂ) ^ crest.length := by rw [hcd_val]; push_cast; rfl
      refine ⟨hcd_pos, hP_poly, hA_poly, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, hL3_bound, hL2_bound⟩
      · rw [hK_val, hev_eq, hp0_eq]; exact hP_s0 (List.cons_ne_nil _ _)
      · rw [hK_val, hev_eq, hd1_eq, hz0, mul_zero, zero_add]; exact hP_s1 (List.cons_ne_nil _ _)
      · rw [hK_val, hev_eq, hd2_eq, hz0, mul_zero, zero_add]; exact hP_s2 (List.cons_ne_nil _ _)
      · rw [hK_val, hev_eq, hg0, ← hal]; exact hA_s0 (List.cons_ne_nil _ _)
      · rw [hK_val, hev_eq, hg1, hz0, mul_zero, zero_add, ← hal]; exact hA_s1 (List.cons_ne_nil _ _)

set_option maxHeartbeats 1200000 in
private lemma checkGenArcPt_sound
    {cc d2_cc : List GInt} {hx2 hy2 r2_ub target p q : Nat}
    {skipNear1 diskMode2 nh pn : Bool} {dw2 : ℂ} {t : ℝ}
    (hclen : cc.length = 6 ∨ cc.length = 7 ∨ cc.length = 8)
    (hd2len : d2_cc.isEmpty = true ∨ d2_cc.length = cc.length)
    (hp1 : 1 ≤ p) (hpq : p ≤ q) (hq : 0 < q)
    (ht_lo : ((p - 1 : Nat) : ℝ) / (q : ℝ) ≤ t) (ht_hi : t ≤ ((p + 1 : Nat) : ℝ) / (q : ℝ))
    (hre2 : diskMode2 = false → |dw2.re| ≤ (hx2 : ℝ) / (SNat : ℝ))
    (him2 : diskMode2 = false → |dw2.im| ≤ (hy2 : ℝ) / (SNat : ℝ))
    (hn2 : ‖dw2‖ ≤ (r2_ub : ℝ) / (SNat : ℝ))
    (hskip : skipNear1 = true → (1 / 5 : ℝ) < ‖stereoMap nh (if pn then -t else t) - 1‖)
    (hok : (checkGenArcPt cc d2_cc (computeL3GI cc) (computeL2GI d2_cc) hx2 hy2 r2_ub target
      skipNear1 diskMode2 nh pn p q).1 = true) :
    ((target : ℝ) + 1) / (SNat : ℝ) ≤
      ‖polyEvalC cc (stereoMap nh (if pn then -t else t)) +
       polyEvalC d2_cc (stereoMap nh (if pn then -t else t)) * dw2‖ := by
  set u : ℂ := stereoMap nh (if pn then -t else t)
  set u0 : ℂ := stereoMap nh (if pn then -((p : ℝ) / (q : ℝ)) else (p : ℝ) / (q : ℝ))
  set q2 := q * q; set p2 := p * p; set cN := q2 + p2
  set c : Int := Int.ofNat cN
  set ur : Int := if nh then -Int.ofNat (q2 - p2) else Int.ofNat (q2 - p2)
  set ui : Int := if (nh != pn) then -Int.ofNat (2 * p * q) else Int.ofNat (2 * p * q)
  set pmin := if p == 0 then 0 else p - 1
  set du := cdivNat (2 * q * SNat) (q2 + pmin * pmin)
  have hcN_pos : 0 < cN := by dsimp [cN, q2]; positivity
  have hu : ‖u‖ = 1 := stereoMap_norm_one nh _
  have hu0 : ‖u0‖ = 1 := stereoMap_norm_one nh _
  have hdist : ‖u - u0‖ ≤ (du : ℝ) / (SNat : ℝ) := stereo_arc_chord_bound nh pn hp1 hpq hq ht_lo ht_hi
  have hu0_eq : (((ur : ℝ) : ℂ) + ((ui : ℝ) : ℂ) * Complex.I) / ((cN : ℝ) : ℂ) = u0 :=
    stereoInt_eq_stereoMap nh pn hpq hq
  have hS := SNat_pos_R
  have hSeq := SNat_eq_S
  unfold checkGenArcPt at hok
  dsimp only at hok
  set u1_re := (ur - c).natAbs
  set u1_im := ui.natAbs
  set u1_nu := if skipNear1 then isqrtU u1_re u1_im else 0
  by_cases hsk : (skipNear1 && (u1_re * u1_re + u1_im * u1_im <= u1_nu * u1_nu) &&
      (5 * (u1_nu * SNat + du * cN) <= SNat * cN)) = true
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsk
    rcases hsk with ⟨⟨hsk_true, hnu_sq⟩, h5le⟩
    have hgt := hskip hsk_true
    have hu0_sub : ‖u0 - 1‖ ≤ (u1_nu : ℝ) / (cN : ℝ) := by
      have hcN_R : (0 : ℝ) < (cN : ℝ) := Nat.cast_pos.mpr hcN_pos
      have heq : u0 - 1 = (⟨ur - c, ui⟩ : GInt).toComplex / ((cN : ℝ) : ℂ) := by
        rw [← hu0_eq]; dsimp [GInt.toComplex, c]
        have hcN_C : (cN : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hcN_pos)
        push_cast; field_simp [hcN_C]; ring
      rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hcN_R)]
      apply div_le_div_of_nonneg_right _ (le_of_lt hcN_R)
      have hsq : ‖(⟨ur - c, ui⟩ : GInt).toComplex‖ ^ 2 ≤ (u1_nu : ℝ) ^ 2 := by
        rw [← GInt.normSqNat_toReal, sq]
        exact_mod_cast hnu_sq
      nlinarith [norm_nonneg (⟨ur - c, ui⟩ : GInt).toComplex, Nat.cast_nonneg (α := ℝ) u1_nu]
    have htri : ‖u - 1‖ ≤ (u1_nu : ℝ) / (cN : ℝ) + (du : ℝ) / (SNat : ℝ) := by
      calc ‖u - 1‖ = ‖(u - u0) + (u0 - 1)‖ := by ring_nf
        _ ≤ ‖u - u0‖ + ‖u0 - 1‖ := norm_add_le _ _
        _ ≤ (du : ℝ) / (SNat : ℝ) + (u1_nu : ℝ) / (cN : ℝ) := add_le_add hdist hu0_sub
        _ = (u1_nu : ℝ) / (cN : ℝ) + (du : ℝ) / (SNat : ℝ) := add_comm _ _
    have hle5 : (u1_nu : ℝ) / (cN : ℝ) + (du : ℝ) / (SNat : ℝ) ≤ 1 / 5 := by
      have hR : (5 : ℝ) * ((u1_nu : ℝ) * (SNat : ℝ) + (du : ℝ) * (cN : ℝ)) ≤ (SNat : ℝ) * (cN : ℝ) := by
        exact_mod_cast h5le
      have hcNR : (0 : ℝ) < (cN : ℝ) := Nat.cast_pos.mpr hcN_pos
      rw [div_add_div _ _ (ne_of_gt hcNR) (ne_of_gt hS), div_le_div_iff₀ (mul_pos hcNR hS) (by norm_num)]
      linarith
    linarith
  · rw [if_neg hsk] at hok
    rcases evalFusedGI_len678 cc d2_cc ur ui cN hcN_pos hclen hd2len with
      ⟨hcd_pos, hP_eq, hG2_eq, hp0_eq, hd1_eq, hd2_eq, hg2_all, hL3_le, hL2_le⟩
    set ev := evalFusedGI cc d2_cc ⟨ur, ui⟩ c
    set p0 := ev.1; set ud1 := ev.2.1; set u2d2 := ev.2.2.1
    set g2_0 := ev.2.2.2.1; set g2_d1 := ev.2.2.2.2.1; set cd := ev.2.2.2.2.2
    set p0ra := p0.re.natAbs; set p0ia := p0.im.natAbs
    set p0ns := p0ra * p0ra + p0ia * p0ia
    set r := isqrtU p0ra p0ia
    by_cases hr_ok : 0 < r ∧ p0ns ≤ r * r ∧ 0 < cd
    · simp only [hr_ok.1, hr_ok.2.1, hr_ok.2.2, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      set p0c := p0.conj
      set boxRes := if d2_cc.isEmpty then (true, 0)
        else if diskMode2 then
          let ng2 := isqrtU g2_0.re.natAbs g2_0.im.natAbs
          (g2_0.normSqNat <= ng2 * ng2, cdivNat (ng2 * r2_ub) SNat)
        else
          let q2p := p0c.mul g2_0
          (true, cdivNat (q2p.re.natAbs * hx2 + q2p.im.natAbs * hy2) (r * SNat))
      by_cases hng2 : boxRes.1 = true
      · simp only [hng2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        set base := p0ns / r
        set need := (target + 1) * cd + boxRes.2
        by_cases hbase : base < need
        · rw [if_pos hbase] at hok; simp at hok
        · rw [if_neg hbase] at hok
          simp only [decide_eq_true_eq] at hok
          set z1 := p0c.mul ud1; set z2 := p0c.mul u2d2
          set t1 := z1.im.natAbs; set z12 := z1.re + z2.re
          set t2 := if z12 <= 0 then 0 else z12.natAbs
          set du2 := du * du; set du3 := du2 * du; set du4 := du2 * du2
          set e_r := cdivNat (2 * SNat * (t1 * du) + t2 * du2) (2 * r * SNat2)
          set nd1 := ud1.l1Nat; set nd2 := u2d2.l1Nat
          set e_s3 := cdivNat ((3 * nd2 + computeL3GI cc * cd) * du3) (6 * SNat3)
          set e_s4 := cdivNat ((nd1 + nd2) * du4) (8 * SNat4)
          set ec2 := if d2_cc.isEmpty then 0
            else cdivNat (g2_d1.l1Nat * r2_ub * du) SNat2 + cdivNat (computeL2GI d2_cc * cd * r2_ub * du2) (2 * SNat3)
          have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_ok.1
          have hcd_posR : (0 : ℝ) < (cd : ℝ) := Nat.cast_pos.mpr hcd_pos
          set K : ℝ := (SNat : ℝ) * (cd : ℝ)
          have hK_pos : 0 < K := mul_pos hS hcd_posR
          have hKC : ((S : ℂ) * ((cd : ℝ) : ℂ)) = ((K : ℝ) : ℂ) := by
            dsimp [K]; rw [hSeq]; push_cast; rfl
          have hp0ns_eq : (p0ns : ℝ) = ‖p0.toComplex‖ ^ 2 := by
            simpa [p0ns, p0ra, p0ia, GInt.normSqNat] using (GInt.normSqNat_toReal p0)
          have hp0_le_r : ‖p0.toComplex‖ ≤ (r : ℝ) := by
            have : ‖p0.toComplex‖ ^ 2 ≤ (r : ℝ) ^ 2 := by rw [← hp0ns_eq, sq]; exact_mod_cast hr_ok.2.1
            nlinarith [norm_nonneg p0.toComplex]
          set dir : ℂ := starRingEnd ℂ p0.toComplex / ((r : ℝ) : ℂ)
          have hdir_norm : ‖dir‖ ≤ 1 := by
            dsimp only [dir]; rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_posR)]
            exact (div_le_one hr_posR).mpr hp0_le_r
          have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hr_ok.1)
          have hKC_ne : ((K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hK_pos)
          have hnorm_ge_re : (dir * (polyEvalC cc u + polyEvalC d2_cc u * dw2)).re ≤
              ‖polyEvalC cc u + polyEvalC d2_cc u * dw2‖ := by
            calc (dir * (polyEvalC cc u + polyEvalC d2_cc u * dw2)).re
                ≤ ‖dir * (polyEvalC cc u + polyEvalC d2_cc u * dw2)‖ := Complex.re_le_norm _
              _ = ‖dir‖ * ‖polyEvalC cc u + polyEvalC d2_cc u * dw2‖ := norm_mul _ _
              _ ≤ 1 * ‖polyEvalC cc u + polyEvalC d2_cc u * dw2‖ := mul_le_mul_of_nonneg_right hdir_norm (norm_nonneg _)
              _ = ‖polyEvalC cc u + polyEvalC d2_cc u * dw2‖ := one_mul _
          set dR : ℝ := (du : ℝ) / (SNat : ℝ)
          have hdR_nn : 0 ≤ dR := div_nonneg (Nat.cast_nonneg _) (le_of_lt hS)
          have hP_arc := poly7_arc_tangent_lower_bound
            (getC cc 0).toScaled (getC cc 1).toScaled (getC cc 2).toScaled (getC cc 3).toScaled
            (getC cc 4).toScaled (getC cc 5).toScaled (getC cc 6).toScaled (getC cc 7).toScaled
            dir u0 u hu0 hu hdir_norm hdist hdR_nn
          rw [← hP_eq u, ← hP_eq u0] at hP_arc
          have hbase_le : (base : ℝ) / K ≤ (dir * polyEvalC cc u0).re := by
            have h1 : dir * polyEvalC cc u0 = (((p0ns : ℝ) / ((r : ℝ) * K) : ℝ) : ℂ) := by
              have hp0' : p0.toComplex = ((K : ℝ) : ℂ) * polyEvalC cc u0 := by
                rw [← hKC, ← hu0_eq]; exact hp0_eq
              have hP0_eq : polyEvalC cc u0 = p0.toComplex / ((K : ℝ) : ℂ) := by rw [hp0', mul_div_cancel_left₀ _ hKC_ne]
              rw [hP0_eq]; dsimp only [dir]
              have hmul : starRingEnd ℂ p0.toComplex * p0.toComplex = ((p0ns : ℝ) : ℂ) := by
                rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hp0ns_eq]
              calc starRingEnd ℂ p0.toComplex / ((r : ℝ) : ℂ) * (p0.toComplex / ((K : ℝ) : ℂ))
                  = (starRingEnd ℂ p0.toComplex * p0.toComplex) / (((r : ℝ) : ℂ) * ((K : ℝ) : ℂ)) := by ring
                _ = ((p0ns : ℝ) : ℂ) / (((r : ℝ) : ℂ) * ((K : ℝ) : ℂ)) := by rw [hmul]
                _ = (((p0ns : ℝ) / ((r : ℝ) * K) : ℝ) : ℂ) := by push_cast; rfl
            rw [h1, Complex.ofReal_re]
            have hdiv := nat_div_le_div (a := p0ns) (b := r) hr_ok.1
            calc (base : ℝ) / K ≤ ((p0ns : ℝ) / (r : ℝ)) / K := div_le_div_of_nonneg_right hdiv (le_of_lt hK_pos)
              _ = (p0ns : ℝ) / ((r : ℝ) * K) := div_div _ _ _
          set D1C := (getC cc 1).toScaled + 2*(getC cc 2).toScaled*u0 + 3*(getC cc 3).toScaled*u0^2 +
            4*(getC cc 4).toScaled*u0^3 + 5*(getC cc 5).toScaled*u0^4 + 6*(getC cc 6).toScaled*u0^5 + 7*(getC cc 7).toScaled*u0^6
          set D2C := 2*(getC cc 2).toScaled + 6*(getC cc 3).toScaled*u0 + 12*(getC cc 4).toScaled*u0^2 +
            20*(getC cc 5).toScaled*u0^3 + 30*(getC cc 6).toScaled*u0^4 + 42*(getC cc 7).toScaled*u0^5
          have hz1_eq : z1.toComplex = (((r : ℝ) * K : ℝ) : ℂ) * (dir * u0 * D1C) := by
            dsimp only [z1, p0c]; rw [GInt.toComplex_mul, GInt.toComplex_conj, hd1_eq, hKC, hu0_eq]
            dsimp only [dir, D1C]; push_cast; field_simp [hrC]
          have hz2_eq : z2.toComplex = (((r : ℝ) * K : ℝ) : ℂ) * (dir * u0 ^ 2 * D2C) := by
            dsimp only [z2, p0c]; rw [GInt.toComplex_mul, GInt.toComplex_conj, hd2_eq, hKC, hu0_eq]
            dsimp only [dir, D2C]; push_cast; field_simp [hrC]
          have ht1_eq : |(dir * u0 * D1C).im| = (t1 : ℝ) / ((r : ℝ) * K) := by
            have him : (z1.im : ℝ) = ((r : ℝ) * K) * (dir * u0 * D1C).im := by
              have := congrArg Complex.im hz1_eq
              simp only [GInt.toComplex_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
              exact this
            have hna : |(z1.im : ℝ)| = (t1 : ℝ) := by dsimp [t1]; rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
            rw [eq_div_iff (by positivity : (r : ℝ) * K ≠ 0), mul_comm, ← abs_of_pos (by positivity : 0 < (r : ℝ) * K),
                ← abs_mul, ← him, hna]
          have ht2_le : max 0 ((dir * u0 * D1C).re + (dir * u0 ^ 2 * D2C).re) ≤ (t2 : ℝ) / ((r : ℝ) * K) := by
            have hre1 : (z1.re : ℝ) = ((r : ℝ) * K) * (dir * u0 * D1C).re := by
              have := congrArg Complex.re hz1_eq
              simp only [GInt.toComplex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
              exact this
            have hre2' : (z2.re : ℝ) = ((r : ℝ) * K) * (dir * u0 ^ 2 * D2C).re := by
              have := congrArg Complex.re hz2_eq
              simp only [GInt.toComplex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
              exact this
            have hsum : ((z12 : Int) : ℝ) = ((r : ℝ) * K) * ((dir * u0 * D1C).re + (dir * u0 ^ 2 * D2C).re) := by
              dsimp [z12]; push_cast; linarith
            rw [max_le_iff]; refine ⟨by positivity, ?_⟩
            rw [le_div_iff₀ (by positivity : 0 < (r : ℝ) * K), mul_comm, ← hsum]
            by_cases hz : z12 ≤ 0
            · have : ((z12 : Int) : ℝ) ≤ 0 := by exact_mod_cast hz
              have : (0 : ℝ) ≤ (t2 : ℝ) := Nat.cast_nonneg _; linarith
            · push Not at hz
              have ht2e : t2 = z12.natAbs := by dsimp [t2]; rw [if_neg (by omega)]
              rw [ht2e]
              have hzn : (z12 : ℝ) = (z12.natAbs : ℝ) := by
                have h1 : (Int.ofNat z12.natAbs : Int) = z12 := Int.ofNat_natAbs_of_nonneg (le_of_lt hz)
                have h2 := congrArg (Int.cast (R := ℝ)) h1
                simpa using h2.symm
              linarith
          have hnd1 : ‖D1C‖ ≤ (nd1 : ℝ) / K := by
            have h1 := congrArg norm hd1_eq
            rw [hKC, hu0_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hK_pos), norm_mul, hu0, one_mul] at h1
            rw [le_div_iff₀ hK_pos, mul_comm, ← h1]; exact GInt.norm_le_l1Nat ud1
          have hnd2 : ‖D2C‖ ≤ (nd2 : ℝ) / K := by
            have h1 := congrArg norm hd2_eq
            rw [hKC, hu0_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hK_pos), norm_mul, norm_pow, hu0, one_pow, one_mul] at h1
            rw [le_div_iff₀ hK_pos, mul_comm, ← h1]; exact GInt.norm_le_l1Nat u2d2
          have hSN2 : (SNat2 : ℝ) = (SNat : ℝ) ^ 2 := by unfold SNat2 SNat; norm_num
          have hSN3 : (SNat3 : ℝ) = (SNat : ℝ) ^ 3 := by unfold SNat3 SNat; norm_num
          have hSN4 : (SNat4 : ℝ) = (SNat : ℝ) ^ 4 := by unfold SNat4 SNat; norm_num
          have he_r_le : |(dir * u0 * D1C).im| * dR + max 0 ((dir * u0 * D1C).re + (dir * u0 ^ 2 * D2C).re) * (dR ^ 2 / 2) ≤ (e_r : ℝ) / K := by
            have hcd := cdivNat_ge_div (a := 2 * SNat * (t1 * du) + t2 * du2) (b := 2 * r * SNat2)
              (by have := hr_ok.1; unfold SNat2; positivity)
            have h1 : |(dir * u0 * D1C).im| * dR + max 0 ((dir * u0 * D1C).re + (dir * u0 ^ 2 * D2C).re) * (dR ^ 2 / 2) ≤
                ((t1 : ℝ) / ((r : ℝ) * K)) * dR + ((t2 : ℝ) / ((r : ℝ) * K)) * (dR ^ 2 / 2) := by
              rw [ht1_eq]; linarith [mul_le_mul_of_nonneg_right ht2_le (by positivity : 0 ≤ dR ^ 2 / 2)]
            have h2 : ((t1 : ℝ) / ((r : ℝ) * K)) * dR + ((t2 : ℝ) / ((r : ℝ) * K)) * (dR ^ 2 / 2) =
                (((2 * SNat * (t1 * du) + t2 * du2 : Nat) : ℝ) / ((2 * r * SNat2 : Nat) : ℝ)) / K := by
              dsimp only [dR, du2]; push_cast; rw [hSN2]; field_simp [ne_of_gt hS, ne_of_gt hr_posR, ne_of_gt hK_pos]
            exact h1.trans (by rw [h2]; exact div_le_div_of_nonneg_right hcd (le_of_lt hK_pos))
          have he_s3_le : ‖D2C‖ * (dR ^ 3 / 2) +
              (6*‖(getC cc 3).toScaled‖ + 24*‖(getC cc 4).toScaled‖ + 60*‖(getC cc 5).toScaled‖ +
               120*‖(getC cc 6).toScaled‖ + 210*‖(getC cc 7).toScaled‖) * (dR ^ 3 / 6) ≤ (e_s3 : ℝ) / K := by
            have hcd := cdivNat_ge_div (a := (3 * nd2 + computeL3GI cc * cd) * du3) (b := 6 * SNat3) (by unfold SNat3; omega)
            have h1 := mul_le_mul_of_nonneg_right hnd2 (by positivity : 0 ≤ dR ^ 3 / 2)
            have h2 := mul_le_mul_of_nonneg_right hL3_le (by positivity : 0 ≤ dR ^ 3 / 6)
            have h3 : ((nd2 : ℝ) / K) * (dR ^ 3 / 2) + ((computeL3GI cc : ℝ) / (SNat : ℝ)) * (dR ^ 3 / 6) =
                ((((3 * nd2 + computeL3GI cc * cd) * du3 : Nat) : ℝ) / ((6 * SNat3 : Nat) : ℝ)) / K := by
              dsimp only [K, dR, du2, du3]; push_cast; rw [hSN3]; field_simp [ne_of_gt hS, ne_of_gt hcd_posR]; ring
            exact (add_le_add h1 h2).trans (by rw [h3]; exact div_le_div_of_nonneg_right hcd (le_of_lt hK_pos))
          have he_s4_le : ‖D1C‖ * (dR ^ 4 / 8) + ‖D2C‖ * (dR ^ 4 / 8) ≤ (e_s4 : ℝ) / K := by
            have hcd := cdivNat_ge_div (a := (nd1 + nd2) * du4) (b := 8 * SNat4) (by unfold SNat4; omega)
            have h1 := mul_le_mul_of_nonneg_right hnd1 (by positivity : 0 ≤ dR ^ 4 / 8)
            have h2 := mul_le_mul_of_nonneg_right hnd2 (by positivity : 0 ≤ dR ^ 4 / 8)
            have h3 : ((nd1 : ℝ) / K) * (dR ^ 4 / 8) + ((nd2 : ℝ) / K) * (dR ^ 4 / 8) =
                ((((nd1 + nd2) * du4 : Nat) : ℝ) / ((8 * SNat4 : Nat) : ℝ)) / K := by
              dsimp only [dR, du2, du4]; push_cast; rw [hSN4]; field_simp [ne_of_gt hS, ne_of_gt hK_pos]
            exact (add_le_add h1 h2).trans (by rw [h3]; exact div_le_div_of_nonneg_right hcd (le_of_lt hK_pos))
          have hd2_bound : -((boxRes.2 : ℝ) / K + (ec2 : ℝ) / K) ≤ (dir * (polyEvalC d2_cc u * dw2)).re := by
            cases hemp : d2_cc.isEmpty
            · rcases hg2_all hemp with ⟨hg2_eq, hg2d_eq⟩
              have hsplit_g : (dir * (polyEvalC d2_cc u * dw2)).re =
                  (dir * (polyEvalC d2_cc u0 * dw2)).re +
                  (dir * ((polyEvalC d2_cc u - polyEvalC d2_cc u0) * dw2)).re := by
                have : dir * (polyEvalC d2_cc u * dw2) = dir * (polyEvalC d2_cc u0 * dw2) +
                    dir * ((polyEvalC d2_cc u - polyEvalC d2_cc u0) * dw2) := by ring
                rw [this, Complex.add_re]
              have hG2_arc := poly7_arc_deriv_bound
                (getC d2_cc 0).toScaled (getC d2_cc 1).toScaled (getC d2_cc 2).toScaled (getC d2_cc 3).toScaled
                (getC d2_cc 4).toScaled (getC d2_cc 5).toScaled (getC d2_cc 6).toScaled (getC d2_cc 7).toScaled
                u0 u hu0 hu hdist hdR_nn
              rw [← hG2_eq u, ← hG2_eq u0] at hG2_arc
              set G2D := (getC d2_cc 1).toScaled + 2*(getC d2_cc 2).toScaled*u0 + 3*(getC d2_cc 3).toScaled*u0^2 +
                4*(getC d2_cc 4).toScaled*u0^3 + 5*(getC d2_cc 5).toScaled*u0^4 + 6*(getC d2_cc 6).toScaled*u0^5 + 7*(getC d2_cc 7).toScaled*u0^6
              have hg2d_n : ‖G2D‖ ≤ (g2_d1.l1Nat : ℝ) / K := by
                have h1 := congrArg norm hg2d_eq
                rw [hKC, hu0_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hK_pos), norm_mul, hu0, one_mul] at h1
                rw [le_div_iff₀ hK_pos, mul_comm, ← h1]; exact GInt.norm_le_l1Nat g2_d1
              have hec2_le : ‖polyEvalC d2_cc u - polyEvalC d2_cc u0‖ * ‖dw2‖ ≤ (ec2 : ℝ) / K := by
                have hec_eq : ec2 = cdivNat (g2_d1.l1Nat * r2_ub * du) SNat2 +
                    cdivNat (computeL2GI d2_cc * cd * r2_ub * du2) (2 * SNat3) := by simp [ec2, hemp]
                rw [hec_eq]; push_cast; rw [add_div]
                have h1 : ‖polyEvalC d2_cc u - polyEvalC d2_cc u0‖ ≤
                    ((g2_d1.l1Nat : ℝ) / K) * dR + ((computeL2GI d2_cc : ℝ) / (SNat : ℝ) / 2) * dR ^ 2 := by
                  linarith [mul_le_mul_of_nonneg_right hg2d_n hdR_nn,
                    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL2_le (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg dR)]
                have hprod := mul_le_mul h1 hn2 (norm_nonneg dw2) (by positivity)
                have hcd1 := cdivNat_ge_div (a := g2_d1.l1Nat * r2_ub * du) (b := SNat2) (by unfold SNat2; omega)
                have hcd2 := cdivNat_ge_div (a := computeL2GI d2_cc * cd * r2_ub * du2) (b := 2 * SNat3) (by unfold SNat3; omega)
                have hRHS : (((g2_d1.l1Nat : ℝ) / K) * dR + ((computeL2GI d2_cc : ℝ) / (SNat : ℝ) / 2) * dR ^ 2) *
                    ((r2_ub : ℝ) / (SNat : ℝ)) =
                    (((g2_d1.l1Nat * r2_ub * du : Nat) : ℝ) / (SNat2 : ℝ)) / K +
                    (((computeL2GI d2_cc * cd * r2_ub * du2 : Nat) : ℝ) / ((2 * SNat3 : Nat) : ℝ)) / K := by
                  dsimp [K, dR, du2]; push_cast; rw [hSN2, hSN3]; field_simp [ne_of_gt hS, ne_of_gt hcd_posR]
                exact hprod.trans (by rw [hRHS]; exact add_le_add (div_le_div_of_nonneg_right hcd1 (le_of_lt hK_pos)) (div_le_div_of_nonneg_right hcd2 (le_of_lt hK_pos)))
              have hvar_re : -((ec2 : ℝ) / K) ≤ (dir * ((polyEvalC d2_cc u - polyEvalC d2_cc u0) * dw2)).re := by
                have h1 : ‖dir * ((polyEvalC d2_cc u - polyEvalC d2_cc u0) * dw2)‖ ≤ (ec2 : ℝ) / K := by
                  rw [norm_mul, norm_mul]
                  calc ‖dir‖ * (‖polyEvalC d2_cc u - polyEvalC d2_cc u0‖ * ‖dw2‖)
                      ≤ 1 * (‖polyEvalC d2_cc u - polyEvalC d2_cc u0‖ * ‖dw2‖) := mul_le_mul_of_nonneg_right hdir_norm (by positivity)
                    _ = _ := one_mul _
                    _ ≤ _ := hec2_le
                linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans h1)).1]
              have hbox0_re : -((boxRes.2 : ℝ) / K) ≤ (dir * (polyEvalC d2_cc u0 * dw2)).re := by
                cases hd : diskMode2
                · have hre_le := hre2 hd; have him_le := him2 hd
                  have hb2_eq : boxRes.2 = cdivNat ((p0c.mul g2_0).re.natAbs * hx2 + (p0c.mul g2_0).im.natAbs * hy2) (r * SNat) := by
                    simp [boxRes, hemp, hd]
                  rw [hb2_eq]
                  set q2p := p0c.mul g2_0
                  have hq2_eq : q2p.toComplex = (((r : ℝ) * K : ℝ) : ℂ) * (dir * polyEvalC d2_cc u0) := by
                    dsimp only [q2p, p0c]; rw [GInt.toComplex_mul, GInt.toComplex_conj, hg2_eq, hKC, hu0_eq]
                    dsimp only [dir]; push_cast; field_simp [hrC]
                  have hre_eq : (dir * polyEvalC d2_cc u0).re = (q2p.re : ℝ) / ((r : ℝ) * K) := by
                    have := congrArg Complex.re hq2_eq
                    simp only [GInt.toComplex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
                    rw [eq_div_iff (by positivity : (r : ℝ) * K ≠ 0), mul_comm]; exact this.symm
                  have him_eq : (dir * polyEvalC d2_cc u0).im = (q2p.im : ℝ) / ((r : ℝ) * K) := by
                    have := congrArg Complex.im hq2_eq
                    simp only [GInt.toComplex_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
                    rw [eq_div_iff (by positivity : (r : ℝ) * K ≠ 0), mul_comm]; exact this.symm
                  rw [show (dir * (polyEvalC d2_cc u0 * dw2)).re =
                      (dir * polyEvalC d2_cc u0).re * dw2.re - (dir * polyEvalC d2_cc u0).im * dw2.im by rw [← mul_assoc, Complex.mul_re]]
                  have ha : |(dir * polyEvalC d2_cc u0).re * dw2.re| ≤ ((q2p.re.natAbs : ℝ) * (hx2 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K) := by
                    rw [abs_mul, hre_eq, abs_div, abs_of_pos (by positivity : 0 < (r : ℝ) * K)]
                    have hna : |(q2p.re : ℝ)| = (q2p.re.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
                    rw [hna]
                    calc _ ≤ (q2p.re.natAbs : ℝ) / ((r : ℝ) * K) * ((hx2 : ℝ) / (SNat : ℝ)) := mul_le_mul_of_nonneg_left hre_le (by positivity)
                      _ = _ := by ring
                  have hb : |(dir * polyEvalC d2_cc u0).im * dw2.im| ≤ ((q2p.im.natAbs : ℝ) * (hy2 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K) := by
                    rw [abs_mul, him_eq, abs_div, abs_of_pos (by positivity : 0 < (r : ℝ) * K)]
                    have hna : |(q2p.im : ℝ)| = (q2p.im.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
                    rw [hna]
                    calc _ ≤ (q2p.im.natAbs : ℝ) / ((r : ℝ) * K) * ((hy2 : ℝ) / (SNat : ℝ)) := mul_le_mul_of_nonneg_left him_le (by positivity)
                      _ = _ := by ring
                  have hcd := cdivNat_ge_div (a := q2p.re.natAbs * hx2 + q2p.im.natAbs * hy2) (b := r * SNat) (mul_pos hr_ok.1 SNat_pos)
                  have hRHS : ((q2p.re.natAbs : ℝ) * (hx2 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K) +
                      ((q2p.im.natAbs : ℝ) * (hy2 : ℝ)) / ((r : ℝ) * (SNat : ℝ) * K) =
                      (((q2p.re.natAbs * hx2 + q2p.im.natAbs * hy2 : Nat) : ℝ) / ((r * SNat : Nat) : ℝ)) / K := by
                    push_cast; field_simp [ne_of_gt hr_posR, ne_of_gt hS, ne_of_gt hK_pos]
                  have hcdK := div_le_div_of_nonneg_right hcd (le_of_lt hK_pos)
                  linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]
                · have hb1_ok : g2_0.normSqNat ≤ isqrtU g2_0.re.natAbs g2_0.im.natAbs * isqrtU g2_0.re.natAbs g2_0.im.natAbs := by
                    simpa only [boxRes, hemp, hd, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using hng2
                  have hb2_eq : boxRes.2 = cdivNat (isqrtU g2_0.re.natAbs g2_0.im.natAbs * r2_ub) SNat := by
                    simp only [boxRes, hemp, hd, Bool.false_eq_true, ↓reduceIte]
                  rw [hb2_eq]
                  generalize hng_eq : isqrtU g2_0.re.natAbs g2_0.im.natAbs = ng2 at hb1_ok ⊢
                  have hg2_le : ‖g2_0.toComplex‖ ≤ (ng2 : ℝ) := by
                    have hsq : ‖g2_0.toComplex‖ ^ 2 ≤ (ng2 : ℝ) ^ 2 := by rw [← GInt.normSqNat_toReal, sq]; exact_mod_cast hb1_ok
                    exact le_of_sq_le_sq hsq (Nat.cast_nonneg ng2)
                  have hg2u_le : ‖polyEvalC d2_cc u0‖ ≤ (ng2 : ℝ) / K := by
                    have h1 := congrArg norm hg2_eq
                    rw [hKC, hu0_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hK_pos)] at h1
                    rw [le_div_iff₀ hK_pos, mul_comm, ← h1]; exact hg2_le
                  have hbn : ‖dir * (polyEvalC d2_cc u0 * dw2)‖ ≤ (cdivNat (ng2 * r2_ub) SNat : ℝ) / K := by
                    rw [norm_mul, norm_mul]
                    have h1 : ‖dir‖ * (‖polyEvalC d2_cc u0‖ * ‖dw2‖) ≤ ((ng2 : ℝ) / K) * ((r2_ub : ℝ) / (SNat : ℝ)) := by
                      calc _ ≤ 1 * (‖polyEvalC d2_cc u0‖ * ‖dw2‖) := mul_le_mul_of_nonneg_right hdir_norm (by positivity)
                        _ = ‖polyEvalC d2_cc u0‖ * ‖dw2‖ := one_mul _
                        _ ≤ ((ng2 : ℝ) / K) * ((r2_ub : ℝ) / (SNat : ℝ)) := mul_le_mul hg2u_le hn2 (norm_nonneg _) (by positivity)
                    have hcd := cdivNat_ge_div (a := ng2 * r2_ub) (b := SNat) SNat_pos
                    have hRHS : ((ng2 : ℝ) / K) * ((r2_ub : ℝ) / (SNat : ℝ)) =
                        (((ng2 * r2_ub : Nat) : ℝ) / (SNat : ℝ)) / K := by push_cast; ring
                    exact h1.trans (by rw [hRHS]; exact div_le_div_of_nonneg_right hcd (le_of_lt hK_pos))
                  linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hbn)).1]
              linarith
            · have hnil : d2_cc = [] := List.isEmpty_iff.mp hemp
              subst hnil; simp [boxRes, ec2, polyEvalC]
          have hsplit : (dir * (polyEvalC cc u + polyEvalC d2_cc u * dw2)).re =
              (dir * polyEvalC cc u).re + (dir * (polyEvalC d2_cc u * dw2)).re := by
            rw [mul_add, Complex.add_re]
          have hokR : ((target : ℝ) + 1) / (SNat : ℝ) + (boxRes.2 : ℝ) / K + (e_r : ℝ) / K +
              (e_s3 : ℝ) / K + (e_s4 : ℝ) / K + (ec2 : ℝ) / K ≤ (base : ℝ) / K := by
            have hnat : (((target + 1) * cd + boxRes.2 + e_r + e_s3 + e_s4 + ec2 : Nat) : ℝ) ≤ (base : ℝ) :=
              Nat.cast_le.mpr hok
            push_cast at hnat
            have hdiv := div_le_div_of_nonneg_right hnat (le_of_lt hK_pos)
            have ht_eq : (((target : ℝ) + 1) * (cd : ℝ)) / K = ((target : ℝ) + 1) / (SNat : ℝ) := by
              dsimp [K]; field_simp [ne_of_gt hS, ne_of_gt hcd_posR]
            rw [add_div, add_div, add_div, add_div, add_div, ht_eq] at hdiv; exact hdiv
          have hd2_split : ‖D2C‖ * (dR ^ 3 / 2 + dR ^ 4 / 8) = ‖D2C‖ * (dR ^ 3 / 2) + ‖D2C‖ * (dR ^ 4 / 8) := by ring
          linarith [hnorm_ge_re, hsplit, hP_arc, hbase_le, hd2_bound, he_r_le, he_s3_le, he_s4_le, hokR, hd2_split]
      · have hfb : boxRes.1 = false := by cases h : boxRes.1 <;> simp_all
        simp only [hfb, Bool.not_false, ↓reduceIte] at hok; simp at hok
    · have hfalse : (0 < r && p0ns <= r * r && 0 < cd) = false := by
        rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto
      simp only [hfalse, Bool.not_false, ↓reduceIte] at hok; simp at hok

private lemma checkGenArc_sound
    {cc d2_cc : List GInt} {hx2 hy2 r2_ub target : Nat}
    {skipNear1 diskMode2 nh pn : Bool} {dw2 : ℂ}
    (hclen : cc.length = 6 ∨ cc.length = 7 ∨ cc.length = 8)
    (hd2len : d2_cc.isEmpty = true ∨ d2_cc.length = cc.length)
    (hre2 : diskMode2 = false → |dw2.re| ≤ (hx2 : ℝ) / (SNat : ℝ))
    (him2 : diskMode2 = false → |dw2.im| ≤ (hy2 : ℝ) / (SNat : ℝ))
    (hn2 : ‖dw2‖ ≤ (r2_ub : ℝ) / (SNat : ℝ)) :
    ∀ (fuel p q : Nat), 1 ≤ p → p < q → 0 < q →
      checkGenArc cc d2_cc (computeL3GI cc) (computeL2GI d2_cc) hx2 hy2 r2_ub target
        skipNear1 diskMode2 nh pn fuel p q = true →
      ∀ t : ℝ, ((p - 1 : Nat) : ℝ) / (q : ℝ) ≤ t → t ≤ ((p + 1 : Nat) : ℝ) / (q : ℝ) →
        (skipNear1 = true → (1 / 5 : ℝ) < ‖stereoMap nh (if pn then -t else t) - 1‖) →
        ((target : ℝ) + 1) / (SNat : ℝ) ≤
          ‖polyEvalC cc (stereoMap nh (if pn then -t else t)) +
           polyEvalC d2_cc (stereoMap nh (if pn then -t else t)) * dw2‖ := by
  intro fuel
  induction fuel with
  | zero =>
    intro p q hp1 hpq hq hok t ht_lo ht_hi hsk
    exact checkGenArcPt_sound hclen hd2len hp1 (le_of_lt hpq) hq ht_lo ht_hi hre2 him2 hn2 hsk hok
  | succ f ih =>
    intro p q hp1 hpq hq hok t ht_lo ht_hi hsk
    unfold checkGenArc at hok
    rcases hres : checkGenArcPt cc d2_cc (computeL3GI cc) (computeL2GI d2_cc) hx2 hy2 r2_ub target
      skipNear1 diskMode2 nh pn p q with ⟨ok, abort⟩
    rw [hres] at hok
    cases ok
    · cases abort
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
        have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
        rcases le_or_gt t ((p : ℝ) / (q : ℝ)) with hle | hgt
        · apply ih (2 * p - 1) (2 * q) (by omega) (by omega) (by omega) hok.1 t
          · have h1e : ((2 * p - 1 - 1 : Nat) : ℝ) / ((2 * q : Nat) : ℝ) = ((p - 1 : Nat) : ℝ) / (q : ℝ) := by
              have : 2 * p - 1 - 1 = 2 * (p - 1) := by omega
              rw [this]; push_cast; field_simp [ne_of_gt hqR]
            rw [h1e]; exact ht_lo
          · have h2e : ((2 * p - 1 + 1 : Nat) : ℝ) / ((2 * q : Nat) : ℝ) = (p : ℝ) / (q : ℝ) := by
              have : 2 * p - 1 + 1 = 2 * p := by omega
              rw [this]; push_cast; field_simp [ne_of_gt hqR]
            rw [h2e]; exact hle
          · exact hsk
        · apply ih (2 * p + 1) (2 * q) (by omega) (by omega) (by omega) hok.2 t
          · have h1e : ((2 * p + 1 - 1 : Nat) : ℝ) / ((2 * q : Nat) : ℝ) = (p : ℝ) / (q : ℝ) := by
              have : 2 * p + 1 - 1 = 2 * p := by omega
              rw [this]; push_cast; field_simp [ne_of_gt hqR]
            rw [h1e]; exact le_of_lt hgt
          · have h2e : ((2 * p + 1 + 1 : Nat) : ℝ) / ((2 * q : Nat) : ℝ) = ((p + 1 : Nat) : ℝ) / (q : ℝ) := by
              have : 2 * p + 1 + 1 = 2 * (p + 1) := by omega
              rw [this]; push_cast; field_simp [ne_of_gt hqR]
            rw [h2e]; exact ht_hi
          · exact hsk
      · simp at hok
    · exact checkGenArcPt_sound hclen hd2len hp1 (le_of_lt hpq) hq ht_lo ht_hi hre2 him2 hn2 hsk (by rw [hres])

private lemma schurCohnIList_len {cc : List GInt} (h : schurCohnIList cc = true) :
    cc.length = 6 ∨ cc.length = 7 ∨ cc.length = 8 := by
  match cc with
  | [_,_,_,_,_,_] => exact Or.inl rfl
  | [_,_,_,_,_,_,_] => exact Or.inr (Or.inl rfl)
  | [_,_,_,_,_,_,_,_] => exact Or.inr (Or.inr rfl)
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_ =>
    simp [schurCohnIList] at h

theorem checkCircleGen_bdy_sound
    {cc d2_cc : List GInt} {hx2 hy2 r2_ub target fuel : Nat}
    {skipNear1 diskMode2 : Bool} {dw2 : ℂ}
    (hok : checkCircleGen cc d2_cc hx2 hy2 r2_ub target fuel skipNear1 diskMode2 = true)
    (hre2 : diskMode2 = false → |dw2.re| ≤ (hx2 : ℝ) / (SNat : ℝ))
    (him2 : diskMode2 = false → |dw2.im| ≤ (hy2 : ℝ) / (SNat : ℝ))
    (hn2 : ‖dw2‖ ≤ (r2_ub : ℝ) / (SNat : ℝ)) :
    ∀ u : ℂ, ‖u‖ = 1 → (skipNear1 = true → (1 / 5 : ℝ) < ‖u - 1‖) →
      ((target : ℝ) + 1) / (SNat : ℝ) ≤ ‖polyEvalC cc u + polyEvalC d2_cc u * dw2‖ := by
  dsimp only [checkCircleGen] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨hd2len, hsc⟩, ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩⟩
  have hclen := schurCohnIList_len hsc
  intro u hu hsk
  rcases unit_circle_eq_stereoMap hu with ⟨nh, pn, s, hs0, hs1, rfl⟩
  have hcov :
      checkGenArc cc d2_cc (computeL3GI cc) (computeL2GI d2_cc) hx2 hy2 r2_ub target skipNear1 diskMode2 nh pn fuel 1 4 = true →
      checkGenArc cc d2_cc (computeL3GI cc) (computeL2GI d2_cc) hx2 hy2 r2_ub target skipNear1 diskMode2 nh pn fuel 3 4 = true →
      ((target : ℝ) + 1) / (SNat : ℝ) ≤
        ‖polyEvalC cc (stereoMap nh (if pn then -s else s)) +
         polyEvalC d2_cc (stereoMap nh (if pn then -s else s)) * dw2‖ := by
    intro fa fb
    by_cases hs12 : s ≤ 2 / 4
    · exact checkGenArc_sound hclen hd2len hre2 him2 hn2 fuel 1 4 (by omega) (by omega) (by omega)
        fa s (by norm_num; exact hs0) (by norm_num; linarith) hsk
    · exact checkGenArc_sound hclen hd2len hre2 him2 hn2 fuel 3 4 (by omega) (by omega) (by omega)
        fb s (by norm_num; linarith) (by norm_num; exact hs1) hsk
  cases nh <;> cases pn
  · exact hcov h1 h2
  · exact hcov h3 h4
  · exact hcov h5 h6
  · exact hcov h7 h8

theorem checkCircleGen_sound
    {cc d2_cc : List GInt} {hx2 hy2 r2_ub target fuel : Nat}
    {diskMode2 : Bool} {dw2 : ℂ}
    (hok : checkCircleGen cc d2_cc hx2 hy2 r2_ub target fuel false diskMode2 = true)
    (hre2 : diskMode2 = false → |dw2.re| ≤ (hx2 : ℝ) / (SNat : ℝ))
    (him2 : diskMode2 = false → |dw2.im| ≤ (hy2 : ℝ) / (SNat : ℝ))
    (hn2 : ‖dw2‖ ≤ (r2_ub : ℝ) / (SNat : ℝ)) :
    ∀ u : ℂ, ‖u‖ ≤ 1 → (target : ℝ) / (SNat : ℝ) < ‖polyEvalC cc u + polyEvalC d2_cc u * dw2‖ := by
  have hsc : schurCohnIList cc = true := by
    dsimp only [checkCircleGen] at hok; simp only [Bool.and_eq_true] at hok
    exact hok.1.2
  have hS := SNat_pos_R
  set H : ℝ → ℂ → ℂ := fun t u => polyEvalC cc u + polyEvalC d2_cc u * ((t : ℂ) * dw2)
  have hm_pos : (0 : ℝ) < ((target : ℝ) + 1) / (SNat : ℝ) := by positivity
  have hH_cont : Continuous (Function.uncurry H) := by
    dsimp [Function.uncurry, H]
    exact ((polyEvalC_differentiable _).continuous.comp continuous_snd).add
      (((polyEvalC_differentiable _).continuous.comp continuous_snd).mul
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
  have hH_diff : ∀ t ∈ Icc (0 : ℝ) 1, Differentiable ℂ (H t) := fun t _ =>
    (polyEvalC_differentiable _).add ((polyEvalC_differentiable _).mul (differentiable_const _))
  have hH0 : ∀ u : ℂ, ‖u‖ ≤ 1 → H 0 u ≠ 0 := by
    intro u hu; have : H 0 u = polyEvalC cc u := by simp [H]
    rw [this]; exact schurCohnIList_sound hsc u hu
  have hbdy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℂ, ‖u‖ = 1 → ((target : ℝ) + 1) / (SNat : ℝ) ≤ ‖H t u‖ := by
    intro t ht u hu
    apply checkCircleGen_bdy_sound hok
    · intro hd; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hre2 hd)
    · intro hd; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (him2 hd)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hn2
    · exact hu
    · intro h; simp at h
  have hall := zero_free_and_lower_bound_of_homotopy zero_lt_one hm_pos hH_cont hH_diff hH0 hbdy
  intro u hu
  have h1 := hall 1 (right_mem_Icc.mpr zero_le_one) u hu
  have hH1 : H 1 u = polyEvalC cc u + polyEvalC d2_cc u * dw2 := by simp [H]
  rw [hH1] at h1
  have hstrict : (target : ℝ) / (SNat : ℝ) < ((target : ℝ) + 1) / (SNat : ℝ) := by
    rw [add_div]; linarith [div_pos zero_lt_one hS]
  linarith

end DualSmale
