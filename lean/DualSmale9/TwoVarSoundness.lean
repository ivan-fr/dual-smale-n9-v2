/-
  DualSmale9/TwoVarSoundness.lean

  Formal soundness proofs for the Degree-9 Hybrid Two-Variable GWS exact-`Int`
  leaf and tree checkers (`buildP1_9`, `buildP2_9`, `buildQ3Pure_9`,
  `checkTwoVarLeaf9`, `checkTwoVarLeafQ3`, `checkTwoVarTree`) covering
  Stage 2 (`C_+^{(9)} × C_-^{(9)}`) and Stage 3 (`C_+^{(9)} × C_+^{(9)}`)
  in 100% pure Lean 4.
-/

import DualSmale9.CertSoundness

open scoped BigOperators
open Complex

namespace DualSmale

private lemma int_cast_nn' {n : Int} (h : 0 ≤ n) : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
private lemma S_pos_I' : (0 : Int) < S := by unfold S; omega

private lemma combineList_length (a : GInt) (xs ys : List GInt)
    (h : xs.length = ys.length) : (combineList a xs ys).length = xs.length := by
  rw [combineList, List.length_zipWith, h, min_self]

private lemma polyEvalC_combineList (a : GInt) : ∀ (xs ys : List GInt) (u : ℂ),
    xs.length = ys.length →
    polyEvalC (combineList a xs ys) u = polyEvalC xs u + a.toComplex * polyEvalC ys u
  | [], [], _, _ => by simp [combineList, polyEvalC]
  | x :: xs, y :: ys, u, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [combineList, List.zipWith_cons_cons, polyEvalC]
    rw [show List.zipWith (fun x y => x.add (a.mul y)) xs ys = combineList a xs ys from rfl,
        polyEvalC_combineList a xs ys u hlen]
    unfold GInt.toScaled
    rw [GInt.toComplex_add, GInt.toComplex_mul]
    ring
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen

private lemma polyEvalC_z6 (u : ℂ) :
    polyEvalC [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] u = 0 := by
  rw [polyEvalC_len6]; simp [GInt.toScaled, GInt.toComplex]

private lemma norm_toScaled_le {g : GInt} {n : Int} (h : (normUpperChecked g).1 = true)
    (hn : (normUpperChecked g).2 = n) :
    ‖g.toScaled‖ ≤ (n : ℝ) / (S : ℝ) ∧ 0 ≤ (n : ℝ) := by
  have hs := normUpperChecked_sound h hn
  have hS := S_pos_R
  refine ⟨?_, hs.2⟩
  rw [norm_toScaled]
  exact div_le_div_of_nonneg_right hs.1 (le_of_lt hS)

/-- Helper: error of `⟨(g.re * rk) / S, (g.im * rk) / S⟩.toScaled` approximating `exactVal * r_exact`. -/
private lemma fpScale_approx_err {g : GInt} {exactVal : ℂ} {rk rk_err : Int} {r_exact : ℝ}
    {g_err n_g : Int}
    (hg_err : ‖g.toScaled - exactVal‖ ≤ (g_err : ℝ) / (S : ℝ))
    (hg_err_nn : 0 ≤ (g_err : ℝ))
    (hn_g : ‖g.toScaled‖ ≤ (n_g : ℝ) / (S : ℝ))
    (hrk : |(rk : ℝ) / (S : ℝ) - r_exact| ≤ (rk_err : ℝ) / (S : ℝ))
    (hr_nn : 0 ≤ r_exact) (hr_le : r_exact ≤ ((rk + rk_err : Int) : ℝ) / (S : ℝ)) :
    ‖(⟨(g.re * rk) / S, (g.im * rk) / S⟩ : GInt).toScaled - exactVal * (r_exact : ℂ)‖ ≤
      ((cdiv (g_err * (rk + rk_err) + n_g * rk_err) S + 2 : Int) : ℝ) / (S : ℝ) := by
  have hS := S_pos_R
  have hSI := S_pos_I'
  have h1 := fpScaleReal_err g rk
  have hsplit : (⟨(g.re * rk) / S, (g.im * rk) / S⟩ : GInt).toScaled - exactVal * (r_exact : ℂ) =
      ((⟨(g.re * rk) / S, (g.im * rk) / S⟩ : GInt).toScaled - g.toScaled * ((rk : ℝ) / (S : ℝ))) +
      g.toScaled * ((((rk : ℝ) / (S : ℝ) - r_exact) : ℝ) : ℂ) +
      (g.toScaled - exactVal) * (r_exact : ℂ) := by push_cast; ring
  rw [hsplit]
  have htri1 := norm_add_le
    (((⟨(g.re * rk) / S, (g.im * rk) / S⟩ : GInt).toScaled - g.toScaled * ((rk : ℝ) / (S : ℝ))) +
     g.toScaled * ((((rk : ℝ) / (S : ℝ) - r_exact) : ℝ) : ℂ))
    ((g.toScaled - exactVal) * (r_exact : ℂ))
  have htri2 := norm_add_le
    ((⟨(g.re * rk) / S, (g.im * rk) / S⟩ : GInt).toScaled - g.toScaled * ((rk : ℝ) / (S : ℝ)))
    (g.toScaled * ((((rk : ℝ) / (S : ℝ) - r_exact) : ℝ) : ℂ))
  have h2 : ‖g.toScaled * ((((rk : ℝ) / (S : ℝ) - r_exact) : ℝ) : ℂ)‖ ≤
      ((n_g : ℝ) * (rk_err : ℝ) / (S : ℝ)) / (S : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖g.toScaled‖ * |(rk : ℝ) / (S : ℝ) - r_exact|
        ≤ ((n_g : ℝ) / (S : ℝ)) * ((rk_err : ℝ) / (S : ℝ)) :=
          mul_le_mul hn_g hrk (abs_nonneg _) (le_trans (norm_nonneg _) hn_g)
      _ = ((n_g : ℝ) * (rk_err : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
  have h3 : ‖(g.toScaled - exactVal) * (r_exact : ℂ)‖ ≤
      ((g_err : ℝ) * ((rk + rk_err : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn]
    calc ‖g.toScaled - exactVal‖ * r_exact
        ≤ ((g_err : ℝ) / (S : ℝ)) * (((rk + rk_err : Int) : ℝ) / (S : ℝ)) :=
          mul_le_mul hg_err hr_le hr_nn (div_nonneg hg_err_nn (le_of_lt hS))
      _ = ((g_err : ℝ) * ((rk + rk_err : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
  have hcdv := cdiv_ge_div (a := g_err * (rk + rk_err) + n_g * rk_err) hSI
  have hfin : (2 : ℝ) / (S : ℝ) + ((n_g : ℝ) * (rk_err : ℝ) / (S : ℝ)) / (S : ℝ) +
      ((g_err : ℝ) * ((rk + rk_err : Int) : ℝ) / (S : ℝ)) / (S : ℝ) ≤
      ((cdiv (g_err * (rk + rk_err) + n_g * rk_err) S + 2 : Int) : ℝ) / (S : ℝ) := by
    push_cast at hcdv ⊢
    rw [add_div]
    have hsum : ((n_g : ℝ) * (rk_err : ℝ) / (S : ℝ)) / (S : ℝ) +
        ((g_err : ℝ) * ((rk : ℝ) + (rk_err : ℝ)) / (S : ℝ)) / (S : ℝ) =
        (((g_err : ℝ) * ((rk : ℝ) + (rk_err : ℝ)) + (n_g : ℝ) * (rk_err : ℝ)) / (S : ℝ)) / (S : ℝ) := by ring
    linarith [div_le_div_of_nonneg_right hcdv (le_of_lt hS)]
  linarith

-- ============================================================================
-- PART 1: EXACT `buildP1_9` SOUNDNESS
-- ============================================================================

set_option maxHeartbeats 800000 in
lemma buildP1Coeff9_sound (k : Nat) (c2 c3 : GInt) (R3 r2_ub r3_ub : Int)
    (hR3 : 0 ≤ R3) (hr2_nn : 0 ≤ r2_ub) (hr3_nn : 0 ≤ r3_ub)
    {dw2 dw3 : ℂ} (hdw2 : ‖dw2‖ ≤ (r2_ub : ℝ) / (S : ℝ)) (hdw3 : ‖dw3‖ ≤ (r3_ub : ℝ) / (S : ℝ))
    (hok : (buildP1Coeff9 k c2 c3 (GInt.add c2 c3) (fpMul c2 c3) R3 r2_ub r3_ub).1 = true) :
    let res := buildP1Coeff9 k c2 c3 (GInt.add c2 c3) (fpMul c2 c3) R3 r2_ub r3_ub
    let w2 := c2.toScaled + dw2
    let w3 := c3.toScaled + dw3
    let exactCoeff : ℂ :=
      (((A0_9 k : ℝ) : ℂ) + ((A1_9 k : ℝ) : ℂ) * (w2 + w3) + ((A2_9 k : ℝ) : ℂ) * (w2 * w3)) *
        (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k
    0 ≤ (res.2.2.2.2 : ℝ) ∧
    ‖exactCoeff - (res.2.1.toScaled + res.2.2.1.toScaled * dw2 + res.2.2.2.1.toScaled * dw3)‖ ≤
      (res.2.2.2.2 : ℝ) / (S : ℝ) := by
  intro res w2 w3 exactCoeff
  have hS := S_pos_R
  have hSI := S_pos_I'
  have hR3_nn : 0 ≤ ((R3 : ℝ) / (S : ℝ)) ^ k := pow_nonneg (div_nonneg (int_cast_nn' hR3) (le_of_lt hS)) k
  rcases fpRealPow_err hR3 k with ⟨hrk_err_nn, hrk_err⟩
  set rk := (fpRealPow R3 k).1
  set rk_err := (fpRealPow R3 k).2
  have hr_le : ((R3 : ℝ) / (S : ℝ)) ^ k ≤ ((rk + rk_err : Int) : ℝ) / (S : ℝ) := by
    have := (abs_le.mp hrk_err).1
    push_cast; rw [add_div]; linarith
  unfold buildP1Coeff9 at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hok_ck0, hok_g2⟩, hok_g3⟩
  set s := GInt.add c2 c3
  set p := fpMul c2 c3
  set a0 := A0_9 k; set a1 := A1_9 k; set a2 := A2_9 k
  set ck0 := GInt.add (GInt.add ⟨a0 * S, 0⟩ (GInt.scale a1 s)) (GInt.scale a2 p)
  set g2_0 := GInt.add ⟨a1 * S, 0⟩ (GInt.scale a2 c3)
  set g3_0 := GInt.add ⟨a1 * S, 0⟩ (GInt.scale a2 c2)
  have hn_ck0 := norm_toScaled_le hok_ck0 rfl
  have hn_g2 := norm_toScaled_le hok_g2 rfl
  have hn_g3 := norm_toScaled_le hok_g3 rfl
  have hSC := S_ne_C
  set C0_ex : ℂ := ((a0 : ℝ) : ℂ) + ((a1 : ℝ) : ℂ) * (c2.toScaled + c3.toScaled) + ((a2 : ℝ) : ℂ) * (c2.toScaled * c3.toScaled)
  set G2_ex : ℂ := ((a1 : ℝ) : ℂ) + ((a2 : ℝ) : ℂ) * c3.toScaled
  set G3_ex : ℂ := ((a1 : ℝ) : ℂ) + ((a2 : ℝ) : ℂ) * c2.toScaled
  have hex_decomp : exactCoeff =
      (C0_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k) +
      (G2_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k) * dw2 +
      (G3_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k) * dw3 +
      ((a2 : ℝ) : ℂ) * (dw2 * dw3) * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k := by
    dsimp only [exactCoeff, C0_ex, G2_ex, G3_ex, w2, w3, a0, a1, a2]; ring
  have hck0_err : ‖ck0.toScaled - C0_ex‖ ≤ ((Int.ofNat a2.natAbs * 2 : Int) : ℝ) / (S : ℝ) := by
    have hdiff : ck0.toScaled - C0_ex = ((a2 : ℝ) : ℂ) * (p.toScaled - c2.toScaled * c3.toScaled) := by
      dsimp only [ck0, C0_ex, s, GInt.toScaled]
      rw [GInt.toComplex_add, GInt.toComplex_add, GInt.toComplex_scale, GInt.toComplex_scale, GInt.toComplex_add]
      have ha0 : (⟨a0 * S, 0⟩ : GInt).toComplex = ((a0 : ℝ) : ℂ) * (S : ℂ) := by simp [GInt.toComplex]
      rw [ha0]; field_simp [hSC]; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha2 : |(a2 : ℝ)| = (a2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [ha2]
    have hpa : ((Int.ofNat a2.natAbs * 2 : Int) : ℝ) / (S : ℝ) = (a2.natAbs : ℝ) * ((2 : ℝ) / (S : ℝ)) := by
      have h1 : ((Int.ofNat a2.natAbs : Int) : ℝ) = (a2.natAbs : ℝ) := rfl
      rw [Int.cast_mul, h1]; push_cast; ring
    rw [hpa]
    exact mul_le_mul_of_nonneg_left (fpMul_err c2 c3) (Nat.cast_nonneg _)
  have hck0_err_nn : 0 ≤ ((Int.ofNat a2.natAbs * 2 : Int) : ℝ) := by
    have h1 : ((Int.ofNat a2.natAbs : Int) : ℝ) = (a2.natAbs : ℝ) := rfl
    rw [Int.cast_mul, h1]; push_cast; positivity
  have hrem1 := fpScale_approx_err hck0_err hck0_err_nn hn_ck0.1 hrk_err hR3_nn hr_le
  have hg2_0_eq : g2_0.toScaled = G2_ex := by
    dsimp only [g2_0, G2_ex, GInt.toScaled]
    rw [GInt.toComplex_add, GInt.toComplex_scale]
    have ha1 : (⟨a1 * S, 0⟩ : GInt).toComplex = ((a1 : ℝ) : ℂ) * (S : ℂ) := by simp [GInt.toComplex]
    rw [ha1]; field_simp [hSC]
  have hg2_err_raw := fpScale_approx_err (g := g2_0) (exactVal := G2_ex) (g_err := 0)
    (by rw [hg2_0_eq, sub_self, norm_zero]; simp) (le_refl _) hn_g2.1 hrk_err hR3_nn hr_le
  simp only [zero_mul, zero_add] at hg2_err_raw
  set g2_err : Int := cdiv ((normUpperChecked g2_0).2 * rk_err) S + 2
  have hg2_err_nn : (0 : ℝ) ≤ (g2_err : ℝ) := by
    have h1 := cdiv_ge_div (a := (normUpperChecked g2_0).2 * rk_err) hSI
    have hnn : 0 ≤ (((normUpperChecked g2_0).2 * rk_err : Int) : ℝ) / (S : ℝ) := by
      push_cast; have := hn_g2.2; positivity
    dsimp only [g2_err]; push_cast; linarith
  have hrem2 : ‖(G2_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.1.toScaled) * dw2‖ ≤
      (cdiv (g2_err * r2_ub) S : ℝ) / (S : ℝ) := by
    rw [norm_mul, norm_sub_rev, ← Complex.ofReal_pow]
    have hcdv := cdiv_ge_div (a := g2_err * r2_ub) hSI
    have hres2 : res.2.2.1 = ⟨(g2_0.re * rk) / S, (g2_0.im * rk) / S⟩ := rfl
    rw [hres2]
    calc _ ≤ ((g2_err : ℝ) / (S : ℝ)) * ((r2_ub : ℝ) / (S : ℝ)) :=
          mul_le_mul hg2_err_raw hdw2 (norm_nonneg dw2) (div_nonneg hg2_err_nn (le_of_lt hS))
      _ = (((g2_err * r2_ub : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ (cdiv (g2_err * r2_ub) S : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcdv (le_of_lt hS)
  have hg3_0_eq : g3_0.toScaled = G3_ex := by
    dsimp only [g3_0, G3_ex, GInt.toScaled]
    rw [GInt.toComplex_add, GInt.toComplex_scale]
    have ha1 : (⟨a1 * S, 0⟩ : GInt).toComplex = ((a1 : ℝ) : ℂ) * (S : ℂ) := by simp [GInt.toComplex]
    rw [ha1]; field_simp [hSC]
  have hg3_err_raw := fpScale_approx_err (g := g3_0) (exactVal := G3_ex) (g_err := 0)
    (by rw [hg3_0_eq, sub_self, norm_zero]; simp) (le_refl _) hn_g3.1 hrk_err hR3_nn hr_le
  simp only [zero_mul, zero_add] at hg3_err_raw
  set g3_err : Int := cdiv ((normUpperChecked g3_0).2 * rk_err) S + 2
  have hg3_err_nn : (0 : ℝ) ≤ (g3_err : ℝ) := by
    have h1 := cdiv_ge_div (a := (normUpperChecked g3_0).2 * rk_err) hSI
    have hnn : 0 ≤ (((normUpperChecked g3_0).2 * rk_err : Int) : ℝ) / (S : ℝ) := by
      push_cast; have := hn_g3.2; positivity
    dsimp only [g3_err]; push_cast; linarith
  have hrem3 : ‖(G3_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.2.1.toScaled) * dw3‖ ≤
      (cdiv (g3_err * r3_ub) S : ℝ) / (S : ℝ) := by
    rw [norm_mul, norm_sub_rev, ← Complex.ofReal_pow]
    have hcdv := cdiv_ge_div (a := g3_err * r3_ub) hSI
    have hres3 : res.2.2.2.1 = ⟨(g3_0.re * rk) / S, (g3_0.im * rk) / S⟩ := rfl
    rw [hres3]
    calc _ ≤ ((g3_err : ℝ) / (S : ℝ)) * ((r3_ub : ℝ) / (S : ℝ)) :=
          mul_le_mul hg3_err_raw hdw3 (norm_nonneg dw3) (div_nonneg hg3_err_nn (le_of_lt hS))
      _ = (((g3_err * r3_ub : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ (cdiv (g3_err * r3_ub) S : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcdv (le_of_lt hS)
  have hrem4 : ‖((a2 : ℝ) : ℂ) * (dw2 * dw3) * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k‖ ≤
      (cdiv (Int.ofNat a2.natAbs * (rk + rk_err) * r2_ub * r3_ub) (S * S) : ℝ) / (S : ℝ) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (div_nonneg (int_cast_nn' hR3) (le_of_lt hS))]
    have ha2 : |(a2 : ℝ)| = (a2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [ha2]
    have hcdv := cdiv_ge_div (a := Int.ofNat a2.natAbs * (rk + rk_err) * r2_ub * r3_ub) (mul_pos hSI hSI)
    have hdw23 : ‖dw2‖ * ‖dw3‖ ≤ ((r2_ub : ℝ) / (S : ℝ)) * ((r3_ub : ℝ) / (S : ℝ)) :=
      mul_le_mul hdw2 hdw3 (norm_nonneg dw3) (div_nonneg (int_cast_nn' hr2_nn) (le_of_lt hS))
    have h1 : (a2.natAbs : ℝ) * (‖dw2‖ * ‖dw3‖) * ((R3 : ℝ) / (S : ℝ)) ^ k ≤
        (a2.natAbs : ℝ) * (((r2_ub : ℝ) / (S : ℝ)) * ((r3_ub : ℝ) / (S : ℝ))) * (((rk + rk_err : Int) : ℝ) / (S : ℝ)) := by
      have ha_nn : (0 : ℝ) ≤ (a2.natAbs : ℝ) := Nat.cast_nonneg _
      have hr23_nn : 0 ≤ ((r2_ub : ℝ) / (S : ℝ)) * ((r3_ub : ℝ) / (S : ℝ)) :=
        mul_nonneg (div_nonneg (int_cast_nn' hr2_nn) (le_of_lt hS)) (div_nonneg (int_cast_nn' hr3_nn) (le_of_lt hS))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdw23 ha_nn) hr_le hR3_nn (mul_nonneg ha_nn hr23_nn)
    have h2 : (a2.natAbs : ℝ) * (((r2_ub : ℝ) / (S : ℝ)) * ((r3_ub : ℝ) / (S : ℝ))) * (((rk + rk_err : Int) : ℝ) / (S : ℝ)) =
        (((Int.ofNat a2.natAbs * (rk + rk_err) * r2_ub * r3_ub : Int) : ℝ) / ((S * S : Int) : ℝ)) / (S : ℝ) := by
      have ha2' : ((Int.ofNat a2.natAbs : Int) : ℝ) = (a2.natAbs : ℝ) := rfl
      simp only [Int.cast_mul, ha2']; push_cast; ring
    exact h1.trans (by rw [h2]; exact div_le_div_of_nonneg_right hcdv (le_of_lt hS))
  have hnorm_total : ‖exactCoeff - (res.2.1.toScaled + res.2.2.1.toScaled * dw2 + res.2.2.2.1.toScaled * dw3)‖ ≤
      (res.2.2.2.2 : ℝ) / (S : ℝ) := by
    have hrew : exactCoeff - (res.2.1.toScaled + res.2.2.1.toScaled * dw2 + res.2.2.2.1.toScaled * dw3) =
        (C0_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.1.toScaled) +
        (G2_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.1.toScaled) * dw2 +
        (G3_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.2.1.toScaled) * dw3 +
        ((a2 : ℝ) : ℂ) * (dw2 * dw3) * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k := by
      rw [hex_decomp]; ring
    rw [hrew]
    have t1 := norm_add_le
      ((C0_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.1.toScaled) +
       (G2_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.1.toScaled) * dw2 +
       (G3_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.2.1.toScaled) * dw3)
      (((a2 : ℝ) : ℂ) * (dw2 * dw3) * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k)
    have t2 := norm_add_le
      ((C0_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.1.toScaled) +
       (G2_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.1.toScaled) * dw2)
      ((G3_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.2.1.toScaled) * dw3)
    have t3 := norm_add_le
      (C0_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.1.toScaled)
      ((G2_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.1.toScaled) * dw2)
    have hrem1' : ‖C0_ex * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.1.toScaled‖ ≤
        ((cdiv (Int.ofNat a2.natAbs * 2 * (rk + rk_err) + (normUpperChecked ck0).2 * rk_err) S + 2 : Int) : ℝ) / (S : ℝ) := by
      have hres1 : res.2.1 = ⟨(ck0.re * rk) / S, (ck0.im * rk) / S⟩ := rfl
      rw [hres1, norm_sub_rev, ← Complex.ofReal_pow]; exact hrem1
    have hsum : (res.2.2.2.2 : ℝ) / (S : ℝ) =
        ((cdiv (Int.ofNat a2.natAbs * 2 * (rk + rk_err) + (normUpperChecked ck0).2 * rk_err) S + 2 : Int) : ℝ) / (S : ℝ) +
        (cdiv (g2_err * r2_ub) S : ℝ) / (S : ℝ) +
        (cdiv (g3_err * r3_ub) S : ℝ) / (S : ℝ) +
        (cdiv (Int.ofNat a2.natAbs * (rk + rk_err) * r2_ub * r3_ub) (S * S) : ℝ) / (S : ℝ) := by
      have hres4 : res.2.2.2.2 =
          (cdiv (Int.ofNat a2.natAbs * 2 * (rk + rk_err) + (normUpperChecked ck0).2 * rk_err) S + 2) +
          cdiv (g2_err * r2_ub) S + cdiv (g3_err * r3_ub) S +
          cdiv (Int.ofNat a2.natAbs * (rk + rk_err) * r2_ub * r3_ub) (S * S) := rfl
      rw [hres4]; push_cast; ring
    linarith
  have hrem_nn : 0 ≤ (res.2.2.2.2 : ℝ) := by
    have h := (norm_nonneg _).trans hnorm_total
    rw [le_div_iff₀ hS] at h; linarith
  exact ⟨hrem_nn, hnorm_total⟩

lemma buildP1_9_sound (c2 c3 : GInt) (R3 r2_ub r3_ub : Int)
    (hR3 : 0 ≤ R3) (hr2_nn : 0 ≤ r2_ub) (hr3_nn : 0 ≤ r3_ub)
    {dw2 dw3 u : ℂ} (hdw2 : ‖dw2‖ ≤ (r2_ub : ℝ) / (S : ℝ)) (hdw3 : ‖dw3‖ ≤ (r3_ub : ℝ) / (S : ℝ))
    (hu : ‖u‖ = 1)
    (hok : (buildP1_9 c2 c3 R3 r2_ub r3_ub).1 = true) :
    let res := buildP1_9 c2 c3 R3 r2_ub r3_ub
    let w2 := c2.toScaled + dw2
    let w3 := c3.toScaled + dw3
    let v := (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u
    0 ≤ (res.2.2.2.2 : ℝ) ∧
    ‖Q1_9 w2 w3 v - (polyEvalC res.2.1 u + polyEvalC res.2.2.1 u * dw2 + polyEvalC res.2.2.2.1 u * dw3)‖ ≤
      (res.2.2.2.2 : ℝ) / (S : ℝ) := by
  intro res w2 w3 v
  unfold buildP1_9 at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  have s0 := buildP1Coeff9_sound 0 c2 c3 R3 r2_ub r3_ub hR3 hr2_nn hr3_nn hdw2 hdw3 h0
  have s1 := buildP1Coeff9_sound 1 c2 c3 R3 r2_ub r3_ub hR3 hr2_nn hr3_nn hdw2 hdw3 h1
  have s2 := buildP1Coeff9_sound 2 c2 c3 R3 r2_ub r3_ub hR3 hr2_nn hr3_nn hdw2 hdw3 h2
  have s3 := buildP1Coeff9_sound 3 c2 c3 R3 r2_ub r3_ub hR3 hr2_nn hr3_nn hdw2 hdw3 h3
  have s4 := buildP1Coeff9_sound 4 c2 c3 R3 r2_ub r3_ub hR3 hr2_nn hr3_nn hdw2 hdw3 h4
  have s5 := buildP1Coeff9_sound 5 c2 c3 R3 r2_ub r3_ub hR3 hr2_nn hr3_nn hdw2 hdw3 h5
  refine ⟨by dsimp only [res, buildP1_9]; push_cast; linarith [s0.1, s1.1, s2.1, s3.1, s4.1, s5.1], ?_⟩
  set f : Nat → ℂ := fun k =>
    ((((A0_9 k : ℝ) : ℂ) + ((A1_9 k : ℝ) : ℂ) * (w2 + w3) + ((A2_9 k : ℝ) : ℂ) * (w2 * w3)) *
      (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k -
     ((buildP1Coeff9 k c2 c3 (GInt.add c2 c3) (fpMul c2 c3) R3 r2_ub r3_ub).2.1.toScaled +
      (buildP1Coeff9 k c2 c3 (GInt.add c2 c3) (fpMul c2 c3) R3 r2_ub r3_ub).2.2.1.toScaled * dw2 +
      (buildP1Coeff9 k c2 c3 (GInt.add c2 c3) (fpMul c2 c3) R3 r2_ub r3_ub).2.2.2.1.toScaled * dw3))
  have hdiff : Q1_9 w2 w3 v - (polyEvalC res.2.1 u + polyEvalC res.2.2.1 u * dw2 + polyEvalC res.2.2.2.1 u * dw3) =
      f 0 + f 1 * u + f 2 * u ^ 2 + f 3 * u ^ 3 + f 4 * u ^ 4 + f 5 * u ^ 5 := by
    dsimp only [res, buildP1_9, Q1_9, J0_9, J1_9, J2_9, v, f, A0_9, A1_9, A2_9]
    rw [polyEvalC_len6, polyEvalC_len6, polyEvalC_len6]
    push_cast; ring
  rw [hdiff]
  have t0 := norm_add_le (f 0 + f 1 * u + f 2 * u ^ 2 + f 3 * u ^ 3 + f 4 * u ^ 4) (f 5 * u ^ 5)
  have t1 := norm_add_le (f 0 + f 1 * u + f 2 * u ^ 2 + f 3 * u ^ 3) (f 4 * u ^ 4)
  have t2 := norm_add_le (f 0 + f 1 * u + f 2 * u ^ 2) (f 3 * u ^ 3)
  have t3 := norm_add_le (f 0 + f 1 * u) (f 2 * u ^ 2)
  have t4 := norm_add_le (f 0) (f 1 * u)
  simp only [norm_mul, norm_pow, hu, one_pow, mul_one] at t0 t1 t2 t3 t4
  have hsum : (res.2.2.2.2 : ℝ) / (S : ℝ) =
      ((buildP1Coeff9 0 c2 c3 (GInt.add c2 c3) (fpMul c2 c3) R3 r2_ub r3_ub).2.2.2.2 : ℝ) / (S : ℝ) +
      ((buildP1Coeff9 1 c2 c3 (GInt.add c2 c3) (fpMul c2 c3) R3 r2_ub r3_ub).2.2.2.2 : ℝ) / (S : ℝ) +
      ((buildP1Coeff9 2 c2 c3 (GInt.add c2 c3) (fpMul c2 c3) R3 r2_ub r3_ub).2.2.2.2 : ℝ) / (S : ℝ) +
      ((buildP1Coeff9 3 c2 c3 (GInt.add c2 c3) (fpMul c2 c3) R3 r2_ub r3_ub).2.2.2.2 : ℝ) / (S : ℝ) +
      ((buildP1Coeff9 4 c2 c3 (GInt.add c2 c3) (fpMul c2 c3) R3 r2_ub r3_ub).2.2.2.2 : ℝ) / (S : ℝ) +
      ((buildP1Coeff9 5 c2 c3 (GInt.add c2 c3) (fpMul c2 c3) R3 r2_ub r3_ub).2.2.2.2 : ℝ) / (S : ℝ) := by
    dsimp only [res, buildP1_9]; push_cast; ring
  linarith [s0.2, s1.2, s2.2, s3.2, s4.2, s5.2]

-- ============================================================================
-- PART 2: EXACT `buildP2_9` SOUNDNESS (INVERSE APPROX + DEGREE-7 TAYLOR)
-- ============================================================================

lemma inv_approx_decomp {w c z0 : ℂ} (hw : w ≠ 0) :
    w⁻¹ - z0 = -(w - c) * z0 ^ 2 + (1 - c * z0) * z0 + (1 - w * z0) ^ 2 / w := by
  field_simp [hw]; ring

private lemma comb9_eq_choose : ∀ n k : Nat, (comb9 n k : ℂ) = (Nat.choose n k : ℂ)
  | _, 0 => by simp [comb9]
  | 0, k + 1 => by simp [comb9]
  | n + 1, k + 1 => by
    simp only [comb9, Nat.choose_succ_succ, Int.cast_add, Nat.cast_add]
    rw [comb9_eq_choose n k, comb9_eq_choose n (k + 1)]

private noncomputable def exactT9 (k j : Nat) (z0 c3 : ℂ) : ℂ :=
  (if j ≤ k then ((A0_9 k : ℝ) : ℂ) * (Nat.choose k j : ℂ) * z0 ^ (k - j) else 0) +
  (if j ≤ k + 1 then ((A1_9 k : ℝ) : ℂ) * (Nat.choose (k + 1) j : ℂ) * (1 + c3) * z0 ^ (k + 1 - j) else 0) +
  (if j ≤ k + 2 then ((A2_9 k : ℝ) : ℂ) * (Nat.choose (k + 2) j : ℂ) * c3 * z0 ^ (k + 2 - j) else 0)

private noncomputable def exactB9 (k j : Nat) (z0 : ℂ) : ℂ :=
  (if j ≤ k + 1 then ((A1_9 k : ℝ) : ℂ) * (Nat.choose (k + 1) j : ℂ) * z0 ^ (k + 1 - j) else 0) +
  (if j ≤ k + 2 then ((A2_9 k : ℝ) : ℂ) * (Nat.choose (k + 2) j : ℂ) * z0 ^ (k + 2 - j) else 0)

private lemma exact_Fk9_taylor (k : Nat) (z0 dz c3 dw3 : ℂ) :
    let z := z0 + dz
    let w3 := c3 + dw3
    ((A0_9 k : ℝ) : ℂ) * z ^ k + ((A1_9 k : ℝ) : ℂ) * (1 + w3) * z ^ (k + 1) +
      ((A2_9 k : ℝ) : ℂ) * w3 * z ^ (k + 2) =
    (∑ j ∈ Finset.range (k + 3), exactT9 k j z0 c3 * dz ^ j) +
      dw3 * (∑ j ∈ Finset.range (k + 3), exactB9 k j z0 * dz ^ j) := by
  intro z w3
  have hpow : ∀ m : Nat, m ≤ k + 2 →
      z ^ m = ∑ j ∈ Finset.range (k + 3), (if j ≤ m then (Nat.choose m j : ℂ) * z0 ^ (m - j) * dz ^ j else 0) := by
    intro m hm
    dsimp only [z]
    rw [add_comm, add_pow]
    have hsub : Finset.range (m + 1) ⊆ Finset.range (k + 3) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hjm, ↓reduceIte]; ring
    · intro j _ hnot
      have hgt : ¬ j ≤ m := fun h => hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp [hgt]
  rw [hpow k (by omega), hpow (k + 1) (by omega), hpow (k + 2) (by omega)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [exactT9, exactB9, w3]
  split_ifs <;> ring

private lemma buildP2Term9_sound (k j : Nat) (c3 z0 : GInt) (c3_ub c3p1_ub : Int)
    (zp : Nat → GInt × Int)
    (hc3_ub : ‖c3.toScaled‖ ≤ (c3_ub : ℝ) / (S : ℝ))
    (hc3p1_ub : ‖(GInt.add ⟨S, 0⟩ c3).toScaled‖ ≤ (c3p1_ub : ℝ) / (S : ℝ))
    (hzp : ∀ m ≤ k + 2, 0 ≤ ((zp m).2 : ℝ) ∧ ‖(zp m).1.toScaled - z0.toScaled ^ m‖ ≤ ((zp m).2 : ℝ) / (S : ℝ)) :
    let c3p1 := GInt.add ⟨S, 0⟩ c3
    let res := buildP2Term9 k j c3 c3p1 c3_ub c3p1_ub zp
    0 ≤ (res.2.1 : ℝ) ∧ 0 ≤ (res.2.2.2 : ℝ) ∧
    ‖res.1.toScaled - exactT9 k j z0.toScaled c3.toScaled‖ ≤ (res.2.1 : ℝ) / (S : ℝ) ∧
    ‖res.2.2.1.toScaled - exactB9 k j z0.toScaled‖ ≤ (res.2.2.2 : ℝ) / (S : ℝ) := by
  intro c3p1 res
  have hS := S_pos_R
  have hSI := S_pos_I'
  have hSC := S_ne_C
  have hc3p1_eq : c3p1.toScaled = 1 + c3.toScaled := by
    dsimp only [c3p1, GInt.toScaled]
    rw [GInt.toComplex_add]
    have h1 : (⟨S, 0⟩ : GInt).toComplex = (S : ℂ) := by simp [GInt.toComplex]
    rw [h1]; field_simp [hSC]
  have hscale_toS : ∀ (w : Int) (g : GInt), (GInt.scale w g).toScaled = ((w : ℝ) : ℂ) * g.toScaled := by
    intro w g; unfold GInt.toScaled; rw [GInt.toComplex_scale]; ring
  have hadd_toS : ∀ a b : GInt, (GInt.add a b).toScaled = a.toScaled + b.toScaled := by
    intro a b; unfold GInt.toScaled; rw [GInt.toComplex_add]; ring
  have hzero_toS : (⟨0, 0⟩ : GInt).toScaled = 0 := by simp [GInt.toScaled, GInt.toComplex]
  have hnorm_w : ∀ w : Int, ‖((w : ℝ) : ℂ)‖ = ((Int.ofNat w.natAbs : Int) : ℝ) := by
    intro w; rw [Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have hmul_term : ∀ (w : Int) (a : GInt) (a_ub : Int) (m : Nat),
      m ≤ k + 2 → ‖a.toScaled‖ ≤ (a_ub : ℝ) / (S : ℝ) →
      0 ≤ ((Int.ofNat w.natAbs * (cdiv (a_ub * (zp m).2) S + 2) : Int) : ℝ) ∧
      ‖(GInt.scale w (fpMul a (zp m).1)).toScaled - ((w : ℝ) : ℂ) * a.toScaled * z0.toScaled ^ m‖ ≤
        ((Int.ofNat w.natAbs * (cdiv (a_ub * (zp m).2) S + 2) : Int) : ℝ) / (S : ℝ) := by
    intro w a a_ub m hm ha_ub
    rcases hzp m hm with ⟨hze_nn, hze⟩
    have ha_nn : (0 : ℝ) ≤ (a_ub : ℝ) := by
      have := (norm_nonneg a.toScaled).trans ha_ub; rw [le_div_iff₀ hS] at this; linarith
    have hcdv := cdiv_ge_div (a := a_ub * (zp m).2) hSI
    have hcdv_nn : 0 ≤ (cdiv (a_ub * (zp m).2) S : ℝ) := by
      have : 0 ≤ ((a_ub * (zp m).2 : Int) : ℝ) / (S : ℝ) := by push_cast; positivity
      linarith
    have hw_nn : (0 : ℝ) ≤ ((Int.ofNat w.natAbs : Int) : ℝ) := int_cast_nn' (Int.natCast_nonneg _)
    refine ⟨by push_cast; positivity, ?_⟩
    rw [hscale_toS]
    have hfact : ((w : ℝ) : ℂ) * (fpMul a (zp m).1).toScaled - ((w : ℝ) : ℂ) * a.toScaled * z0.toScaled ^ m =
        ((w : ℝ) : ℂ) * (((fpMul a (zp m).1).toScaled - a.toScaled * (zp m).1.toScaled) +
          a.toScaled * ((zp m).1.toScaled - z0.toScaled ^ m)) := by ring
    rw [hfact, norm_mul, hnorm_w]
    have hinner : ‖((fpMul a (zp m).1).toScaled - a.toScaled * (zp m).1.toScaled) +
        a.toScaled * ((zp m).1.toScaled - z0.toScaled ^ m)‖ ≤
        ((cdiv (a_ub * (zp m).2) S + 2 : Int) : ℝ) / (S : ℝ) := by
      have htri := norm_add_le ((fpMul a (zp m).1).toScaled - a.toScaled * (zp m).1.toScaled)
        (a.toScaled * ((zp m).1.toScaled - z0.toScaled ^ m))
      have h1 := fpMul_err a (zp m).1
      have h2 : ‖a.toScaled * ((zp m).1.toScaled - z0.toScaled ^ m)‖ ≤
          (((a_ub * (zp m).2 : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by
        rw [norm_mul]
        calc _ ≤ ((a_ub : ℝ) / (S : ℝ)) * (((zp m).2 : ℝ) / (S : ℝ)) :=
              mul_le_mul ha_ub hze (norm_nonneg _) (div_nonneg ha_nn (le_of_lt hS))
          _ = (((a_ub * (zp m).2 : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      have h3 : (2 : ℝ) / (S : ℝ) + (((a_ub * (zp m).2 : Int) : ℝ) / (S : ℝ)) / (S : ℝ) ≤
          ((cdiv (a_ub * (zp m).2) S + 2 : Int) : ℝ) / (S : ℝ) := by
        push_cast at hcdv ⊢; rw [add_div]; linarith [div_le_div_of_nonneg_right hcdv (le_of_lt hS)]
      linarith
    calc _ ≤ ((Int.ofNat w.natAbs : Int) : ℝ) * (((cdiv (a_ub * (zp m).2) S + 2 : Int) : ℝ) / (S : ℝ)) :=
          mul_le_mul_of_nonneg_left hinner hw_nn
      _ = _ := by push_cast; ring
  have hlin_term : ∀ (w : Int) (m : Nat), m ≤ k + 2 →
      0 ≤ ((Int.ofNat w.natAbs * (zp m).2 : Int) : ℝ) ∧
      ‖(GInt.scale w (zp m).1).toScaled - ((w : ℝ) : ℂ) * z0.toScaled ^ m‖ ≤
        ((Int.ofNat w.natAbs * (zp m).2 : Int) : ℝ) / (S : ℝ) := by
    intro w m hm
    rcases hzp m hm with ⟨hze_nn, hze⟩
    have hw_nn : (0 : ℝ) ≤ ((Int.ofNat w.natAbs : Int) : ℝ) := int_cast_nn' (Int.natCast_nonneg _)
    refine ⟨by push_cast; positivity, ?_⟩
    rw [hscale_toS, ← mul_sub, norm_mul, hnorm_w]
    calc _ ≤ ((Int.ofNat w.natAbs : Int) : ℝ) * (((zp m).2 : ℝ) / (S : ℝ)) :=
          mul_le_mul_of_nonneg_left hze hw_nn
      _ = _ := by push_cast; ring
  dsimp only [res, buildP2Term9, exactT9, exactB9]
  have hc0 : ∀ m : Nat, (((A0_9 k * comb9 m j : Int) : ℝ) : ℂ) = ((A0_9 k : ℝ) : ℂ) * (Nat.choose m j : ℂ) := by
    intro m; push_cast; rw [comb9_eq_choose]
  have hc1 : ∀ m : Nat, (((A1_9 k * comb9 m j : Int) : ℝ) : ℂ) = ((A1_9 k : ℝ) : ℂ) * (Nat.choose m j : ℂ) := by
    intro m; push_cast; rw [comb9_eq_choose]
  have hc2 : ∀ m : Nat, (((A2_9 k * comb9 m j : Int) : ℝ) : ℂ) = ((A2_9 k : ℝ) : ℂ) * (Nat.choose m j : ℂ) := by
    intro m; push_cast; rw [comb9_eq_choose]
  have ht0 : 0 ≤ ((if j ≤ k then Int.ofNat (A0_9 k * comb9 k j).natAbs * (zp (k - j)).2 else 0 : Int) : ℝ) ∧
      ‖(if j ≤ k then GInt.scale (A0_9 k * comb9 k j) (zp (k - j)).1 else ⟨0, 0⟩).toScaled -
        (if j ≤ k then ((A0_9 k : ℝ) : ℂ) * (Nat.choose k j : ℂ) * z0.toScaled ^ (k - j) else 0)‖ ≤
      ((if j ≤ k then Int.ofNat (A0_9 k * comb9 k j).natAbs * (zp (k - j)).2 else 0 : Int) : ℝ) / (S : ℝ) := by
    split_ifs with h
    · simpa only [hc0 k] using hlin_term (A0_9 k * comb9 k j) (k - j) (by omega)
    · simp [hzero_toS]
  have ht1 : 0 ≤ ((if j ≤ k + 1 then Int.ofNat (A1_9 k * comb9 (k + 1) j).natAbs * (cdiv (c3p1_ub * (zp (k + 1 - j)).2) S + 2) else 0 : Int) : ℝ) ∧
      ‖(if j ≤ k + 1 then GInt.scale (A1_9 k * comb9 (k + 1) j) (fpMul c3p1 (zp (k + 1 - j)).1) else ⟨0, 0⟩).toScaled -
        (if j ≤ k + 1 then ((A1_9 k : ℝ) : ℂ) * (Nat.choose (k + 1) j : ℂ) * (1 + c3.toScaled) * z0.toScaled ^ (k + 1 - j) else 0)‖ ≤
      ((if j ≤ k + 1 then Int.ofNat (A1_9 k * comb9 (k + 1) j).natAbs * (cdiv (c3p1_ub * (zp (k + 1 - j)).2) S + 2) else 0 : Int) : ℝ) / (S : ℝ) := by
    split_ifs with h
    · simpa only [hc1 (k + 1), hc3p1_eq] using hmul_term (A1_9 k * comb9 (k + 1) j) c3p1 c3p1_ub (k + 1 - j) (by omega) hc3p1_ub
    · simp [hzero_toS]
  have ht2 : 0 ≤ ((if j ≤ k + 2 then Int.ofNat (A2_9 k * comb9 (k + 2) j).natAbs * (cdiv (c3_ub * (zp (k + 2 - j)).2) S + 2) else 0 : Int) : ℝ) ∧
      ‖(if j ≤ k + 2 then GInt.scale (A2_9 k * comb9 (k + 2) j) (fpMul c3 (zp (k + 2 - j)).1) else ⟨0, 0⟩).toScaled -
        (if j ≤ k + 2 then ((A2_9 k : ℝ) : ℂ) * (Nat.choose (k + 2) j : ℂ) * c3.toScaled * z0.toScaled ^ (k + 2 - j) else 0)‖ ≤
      ((if j ≤ k + 2 then Int.ofNat (A2_9 k * comb9 (k + 2) j).natAbs * (cdiv (c3_ub * (zp (k + 2 - j)).2) S + 2) else 0 : Int) : ℝ) / (S : ℝ) := by
    split_ifs with h
    · simpa only [hc2 (k + 2)] using hmul_term (A2_9 k * comb9 (k + 2) j) c3 c3_ub (k + 2 - j) (by omega) hc3_ub
    · simp [hzero_toS]
  have hb1 : 0 ≤ ((if j ≤ k + 1 then Int.ofNat (A1_9 k * comb9 (k + 1) j).natAbs * (zp (k + 1 - j)).2 else 0 : Int) : ℝ) ∧
      ‖(if j ≤ k + 1 then GInt.scale (A1_9 k * comb9 (k + 1) j) (zp (k + 1 - j)).1 else ⟨0, 0⟩).toScaled -
        (if j ≤ k + 1 then ((A1_9 k : ℝ) : ℂ) * (Nat.choose (k + 1) j : ℂ) * z0.toScaled ^ (k + 1 - j) else 0)‖ ≤
      ((if j ≤ k + 1 then Int.ofNat (A1_9 k * comb9 (k + 1) j).natAbs * (zp (k + 1 - j)).2 else 0 : Int) : ℝ) / (S : ℝ) := by
    split_ifs with h
    · simpa only [hc1 (k + 1)] using hlin_term (A1_9 k * comb9 (k + 1) j) (k + 1 - j) (by omega)
    · simp [hzero_toS]
  have hb2 : 0 ≤ ((if j ≤ k + 2 then Int.ofNat (A2_9 k * comb9 (k + 2) j).natAbs * (zp (k + 2 - j)).2 else 0 : Int) : ℝ) ∧
      ‖(if j ≤ k + 2 then GInt.scale (A2_9 k * comb9 (k + 2) j) (zp (k + 2 - j)).1 else ⟨0, 0⟩).toScaled -
        (if j ≤ k + 2 then ((A2_9 k : ℝ) : ℂ) * (Nat.choose (k + 2) j : ℂ) * z0.toScaled ^ (k + 2 - j) else 0)‖ ≤
      ((if j ≤ k + 2 then Int.ofNat (A2_9 k * comb9 (k + 2) j).natAbs * (zp (k + 2 - j)).2 else 0 : Int) : ℝ) / (S : ℝ) := by
    split_ifs with h
    · simpa only [hc2 (k + 2)] using hlin_term (A2_9 k * comb9 (k + 2) j) (k + 2 - j) (by omega)
    · simp [hzero_toS]
  have hadd2 : ∀ a b a' b' : ℂ, ‖(a + b) - (a' + b')‖ ≤ ‖a - a'‖ + ‖b - b'‖ := by
    intro a b a' b'; rw [show (a + b) - (a' + b') = (a - a') + (b - b') by ring]; exact norm_add_le _ _
  have hadd3 : ∀ a b c a' b' c' : ℂ, ‖(a + b + c) - (a' + b' + c')‖ ≤ ‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖ := by
    intro a b c a' b' c'; rw [show (a + b + c) - (a' + b' + c') = ((a - a') + (b - b')) + (c - c') by ring]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
  by_cases h0 : j ≤ k
  · have h1 : j ≤ k + 1 := by omega
    have h2 : j ≤ k + 2 := by omega
    simp only [h0, h1, h2, ↓reduceIte, hadd_toS, Int.cast_add, add_div] at ht0 ht1 ht2 hb1 hb2 ⊢
    exact ⟨by linarith [ht0.1, ht1.1, ht2.1], by linarith [hb1.1, hb2.1],
      (hadd3 _ _ _ _ _ _).trans (by linarith [ht0.2, ht1.2, ht2.2]),
      (hadd2 _ _ _ _).trans (by linarith [hb1.2, hb2.2])⟩
  · by_cases h1 : j ≤ k + 1
    · have h2 : j ≤ k + 2 := by omega
      simp only [h0, h1, h2, ↓reduceIte, hadd_toS, hzero_toS, zero_add, Int.cast_add, Int.cast_zero, add_div, zero_div] at ht0 ht1 ht2 hb1 hb2 ⊢
      exact ⟨by linarith [ht1.1, ht2.1], by linarith [hb1.1, hb2.1],
        (hadd2 _ _ _ _).trans (by linarith [ht1.2, ht2.2]),
        (hadd2 _ _ _ _).trans (by linarith [hb1.2, hb2.2])⟩
    · by_cases h2 : j ≤ k + 2
      · simp only [h0, h1, h2, ↓reduceIte, hadd_toS, hzero_toS, zero_add, Int.cast_add, Int.cast_zero, add_div, zero_div] at ht0 ht1 ht2 hb1 hb2 ⊢
        exact ⟨ht2.1, hb2.1, ht2.2, hb2.2⟩
      · simp only [h0, h1, h2, ↓reduceIte, hadd_toS, hzero_toS, zero_add, add_zero, sub_self, norm_zero, Int.cast_zero, zero_div]
        exact ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩

private lemma sumRem9_sound (k : Nat) (c3 c3p1 : GInt) (c3_ub c3p1_ub : Int)
    (zp : Nat → GInt × Int) (dzp : Nat → Int) (r3_ub : Int)
    {z0 : GInt} {dz dw3 : ℂ}
    (hc3_ub : ‖c3.toScaled‖ ≤ (c3_ub : ℝ) / (S : ℝ))
    (hc3p1_ub : ‖c3p1.toScaled‖ ≤ (c3p1_ub : ℝ) / (S : ℝ))
    (hc3p1_eq : c3p1 = GInt.add ⟨S, 0⟩ c3)
    (hzp : ∀ m ≤ k + 2, 0 ≤ ((zp m).2 : ℝ) ∧ ‖(zp m).1.toScaled - z0.toScaled ^ m‖ ≤ ((zp m).2 : ℝ) / (S : ℝ))
    (hdzp : ∀ j ≤ k + 2, 0 ≤ (dzp j : ℝ) ∧ ‖dz‖ ^ j ≤ (dzp j : ℝ) / (S : ℝ))
    (hdw3 : ‖dw3‖ ≤ (r3_ub : ℝ) / (S : ℝ)) (hr3_nn : 0 ≤ r3_ub) :
    ∀ (n : Nat), n ≤ k + 2 → ∀ (okAcc : Bool) (remAcc : Int),
      (buildP2Coeff9.sumRem k c3 c3p1 c3_ub c3p1_ub zp dzp r3_ub n okAcc remAcc).1 = true →
      okAcc = true ∧
      ((remAcc : ℝ) + ∑ j ∈ Finset.Icc 1 n,
          ((if 2 ≤ j then ‖exactT9 k j z0.toScaled c3.toScaled‖ * ‖dz‖ ^ j else 0) +
           ‖exactB9 k j z0.toScaled‖ * ‖dw3‖ * ‖dz‖ ^ j) * (S : ℝ)) ≤
        ((buildP2Coeff9.sumRem k c3 c3p1 c3_ub c3p1_ub zp dzp r3_ub n okAcc remAcc).2 : ℝ) := by
  have hS := S_pos_R
  have hSI := S_pos_I'
  intro n
  induction n with
  | zero =>
    intro _ okAcc remAcc hok
    simp only [buildP2Coeff9.sumRem] at hok ⊢
    exact ⟨hok, by simp⟩
  | succ n ih =>
    intro hn okAcc remAcc hok
    unfold buildP2Coeff9.sumRem at hok ⊢
    rcases ih (by omega) _ _ hok with ⟨hok_inner, hle_inner⟩
    rw [Bool.and_eq_true, Bool.and_eq_true] at hok_inner
    rcases hok_inner with ⟨⟨hokA, hok_tj⟩, hok_bj⟩
    refine ⟨hokA, ?_⟩
    subst hc3p1_eq
    set term := buildP2Term9 k (n + 1) c3 (GInt.add ⟨S, 0⟩ c3) c3_ub c3p1_ub zp
    have hterm : 0 ≤ (term.2.1 : ℝ) ∧ 0 ≤ (term.2.2.2 : ℝ) ∧
        ‖term.1.toScaled - exactT9 k (n + 1) z0.toScaled c3.toScaled‖ ≤ (term.2.1 : ℝ) / (S : ℝ) ∧
        ‖term.2.2.1.toScaled - exactB9 k (n + 1) z0.toScaled‖ ≤ (term.2.2.2 : ℝ) / (S : ℝ) :=
      buildP2Term9_sound k (n + 1) c3 z0 c3_ub c3p1_ub zp hc3_ub hc3p1_ub hzp
    have hntj : ‖term.1.toScaled‖ ≤ ((normUpperChecked term.1).2 : ℝ) / (S : ℝ) ∧
        0 ≤ ((normUpperChecked term.1).2 : ℝ) := norm_toScaled_le hok_tj rfl
    have hnbj : ‖term.2.2.1.toScaled‖ ≤ ((normUpperChecked term.2.2.1).2 : ℝ) / (S : ℝ) ∧
        0 ≤ ((normUpperChecked term.2.2.1).2 : ℝ) := norm_toScaled_le hok_bj rfl
    have hT_le : ‖exactT9 k (n + 1) z0.toScaled c3.toScaled‖ ≤ (((normUpperChecked term.1).2 + term.2.1 : Int) : ℝ) / (S : ℝ) := by
      have htri := norm_sub_le term.1.toScaled (term.1.toScaled - exactT9 k (n + 1) z0.toScaled c3.toScaled)
      rw [sub_sub_cancel] at htri; push_cast; rw [add_div]; linarith [hntj.1, hterm.2.2.1]
    have hB_le : ‖exactB9 k (n + 1) z0.toScaled‖ ≤ (((normUpperChecked term.2.2.1).2 + term.2.2.2 : Int) : ℝ) / (S : ℝ) := by
      have htri := norm_sub_le term.2.2.1.toScaled (term.2.2.1.toScaled - exactB9 k (n + 1) z0.toScaled)
      rw [sub_sub_cancel] at htri; push_cast; rw [add_div]; linarith [hnbj.1, hterm.2.2.2]
    rcases hdzp (n + 1) hn with ⟨hdz_nn, hdz_le⟩
    have haddT : (if 2 ≤ n + 1 then ‖exactT9 k (n + 1) z0.toScaled c3.toScaled‖ * ‖dz‖ ^ (n + 1) else 0) * (S : ℝ) ≤
        ((if 2 ≤ n + 1 then cdiv (((normUpperChecked term.1).2 + term.2.1) * dzp (n + 1)) S else 0 : Int) : ℝ) := by
      split_ifs with h2
      · have hcdv := cdiv_ge_div (a := ((normUpperChecked term.1).2 + term.2.1) * dzp (n + 1)) hSI
        have h1 : ‖exactT9 k (n + 1) z0.toScaled c3.toScaled‖ * ‖dz‖ ^ (n + 1) ≤
            ((((normUpperChecked term.1).2 + term.2.1 : Int) : ℝ) / (S : ℝ)) * ((dzp (n + 1) : ℝ) / (S : ℝ)) :=
          mul_le_mul hT_le hdz_le (pow_nonneg (norm_nonneg dz) _)
            (div_nonneg (by push_cast; linarith [hntj.2, hterm.1]) (le_of_lt hS))
        have h2' : ((((normUpperChecked term.1).2 + term.2.1 : Int) : ℝ) / (S : ℝ)) * ((dzp (n + 1) : ℝ) / (S : ℝ)) * (S : ℝ) =
            ((((normUpperChecked term.1).2 + term.2.1) * dzp (n + 1) : Int) : ℝ) / (S : ℝ) := by
          push_cast; field_simp [ne_of_gt hS]
        calc _ ≤ _ * (S : ℝ) := mul_le_mul_of_nonneg_right h1 (le_of_lt hS)
          _ = _ := h2'
          _ ≤ _ := hcdv
      · simp
    have haddB : ‖exactB9 k (n + 1) z0.toScaled‖ * ‖dw3‖ * ‖dz‖ ^ (n + 1) * (S : ℝ) ≤
        (cdiv (((normUpperChecked term.2.2.1).2 + term.2.2.2) * r3_ub * dzp (n + 1)) (S * S) : ℝ) := by
      have hcdv := cdiv_ge_div (a := ((normUpperChecked term.2.2.1).2 + term.2.2.2) * r3_ub * dzp (n + 1)) (mul_pos hSI hSI)
      have hB_nn : 0 ≤ (((normUpperChecked term.2.2.1).2 + term.2.2.2 : Int) : ℝ) / (S : ℝ) :=
        div_nonneg (by push_cast; linarith [hnbj.2, hterm.2.1]) (le_of_lt hS)
      have h1 : ‖exactB9 k (n + 1) z0.toScaled‖ * ‖dw3‖ ≤
          ((((normUpperChecked term.2.2.1).2 + term.2.2.2 : Int) : ℝ) / (S : ℝ)) * ((r3_ub : ℝ) / (S : ℝ)) :=
        mul_le_mul hB_le hdw3 (norm_nonneg dw3) hB_nn
      have h2 : (‖exactB9 k (n + 1) z0.toScaled‖ * ‖dw3‖) * ‖dz‖ ^ (n + 1) ≤
          (((((normUpperChecked term.2.2.1).2 + term.2.2.2 : Int) : ℝ) / (S : ℝ)) * ((r3_ub : ℝ) / (S : ℝ))) *
            ((dzp (n + 1) : ℝ) / (S : ℝ)) :=
        mul_le_mul h1 hdz_le (pow_nonneg (norm_nonneg dz) _)
          (mul_nonneg hB_nn (div_nonneg (int_cast_nn' hr3_nn) (le_of_lt hS)))
      have h3 : (((((normUpperChecked term.2.2.1).2 + term.2.2.2 : Int) : ℝ) / (S : ℝ)) * ((r3_ub : ℝ) / (S : ℝ))) *
          ((dzp (n + 1) : ℝ) / (S : ℝ)) * (S : ℝ) =
          ((((normUpperChecked term.2.2.1).2 + term.2.2.2) * r3_ub * dzp (n + 1) : Int) : ℝ) / ((S * S : Int) : ℝ) := by
        push_cast; field_simp [ne_of_gt hS]
      calc _ ≤ _ * (S : ℝ) := mul_le_mul_of_nonneg_right h2 (le_of_lt hS)
        _ = _ := h3
        _ ≤ _ := hcdv
    have hsplit_sum : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    set addT : Int := if 2 ≤ n + 1 then cdiv (((normUpperChecked term.1).2 + term.2.1) * dzp (n + 1)) S else 0
    set addB : Int := cdiv (((normUpperChecked term.2.2.1).2 + term.2.2.2) * r3_ub * dzp (n + 1)) (S * S)
    have hle' : ((remAcc + addT + addB : Int) : ℝ) +
        ∑ j ∈ Finset.Icc 1 n,
          ((if 2 ≤ j then ‖exactT9 k j z0.toScaled c3.toScaled‖ * ‖dz‖ ^ j else 0) +
           ‖exactB9 k j z0.toScaled‖ * ‖dw3‖ * ‖dz‖ ^ j) * (S : ℝ) ≤
        ((buildP2Coeff9.sumRem k c3 (GInt.add ⟨S, 0⟩ c3) c3_ub c3p1_ub zp dzp r3_ub n
            (okAcc && (normUpperChecked term.1).1 && (normUpperChecked term.2.2.1).1)
            (remAcc + addT + addB)).2 : ℝ) := hle_inner
    push_cast at hle'
    rw [hsplit_sum, Finset.sum_insert hnotmem, add_mul]
    have hstep : (remAcc : ℝ) +
        ((if 2 ≤ n + 1 then ‖exactT9 k (n + 1) z0.toScaled c3.toScaled‖ * ‖dz‖ ^ (n + 1) else 0) * (S : ℝ) +
         ‖exactB9 k (n + 1) z0.toScaled‖ * ‖dw3‖ * ‖dz‖ ^ (n + 1) * (S : ℝ) +
         ∑ j ∈ Finset.Icc 1 n,
           ((if 2 ≤ j then ‖exactT9 k j z0.toScaled c3.toScaled‖ * ‖dz‖ ^ j else 0) +
            ‖exactB9 k j z0.toScaled‖ * ‖dw3‖ * ‖dz‖ ^ j) * (S : ℝ)) ≤
        ((remAcc : ℝ) + (addT : ℝ) + (addB : ℝ)) +
        ∑ j ∈ Finset.Icc 1 n,
          ((if 2 ≤ j then ‖exactT9 k j z0.toScaled c3.toScaled‖ * ‖dz‖ ^ j else 0) +
           ‖exactB9 k j z0.toScaled‖ * ‖dw3‖ * ‖dz‖ ^ j) * (S : ℝ) := by
      linarith [haddT, haddB]
    exact hstep.trans hle'

set_option maxHeartbeats 800000 in
private lemma buildP2Coeff9_sound (k : Nat) (c3 z0 z0_sq : GInt)
    (c3_ub c3p1_ub z0_sq_ub z0_sq_err : Int)
    (zp : Nat → GInt × Int) (dzp : Nat → Int) (R3 r2_ub r3_ub dz_quad : Int)
    {dw2 dw3 dz : ℂ}
    (hR3 : 0 ≤ R3) (hr2_nn : 0 ≤ r2_ub) (hr3_nn : 0 ≤ r3_ub) (hdzq_nn : 0 ≤ dz_quad)
    (hc3_ub : ‖c3.toScaled‖ ≤ (c3_ub : ℝ) / (S : ℝ))
    (hc3p1_ub : ‖(GInt.add ⟨S, 0⟩ c3).toScaled‖ ≤ (c3p1_ub : ℝ) / (S : ℝ))
    (hz0_sq_ub : ‖z0_sq.toScaled‖ ≤ (z0_sq_ub : ℝ) / (S : ℝ))
    (hz0_sq_err : ‖z0_sq.toScaled - z0.toScaled ^ 2‖ ≤ (z0_sq_err : ℝ) / (S : ℝ))
    (hz0_sq_err_nn : 0 ≤ (z0_sq_err : ℝ))
    (hzp : ∀ m ≤ k + 2, 0 ≤ ((zp m).2 : ℝ) ∧ ‖(zp m).1.toScaled - z0.toScaled ^ m‖ ≤ ((zp m).2 : ℝ) / (S : ℝ))
    (hdzp : ∀ j ≤ k + 2, 0 ≤ (dzp j : ℝ) ∧ ‖dz‖ ^ j ≤ (dzp j : ℝ) / (S : ℝ))
    (hdw2 : ‖dw2‖ ≤ (r2_ub : ℝ) / (S : ℝ)) (hdw3 : ‖dw3‖ ≤ (r3_ub : ℝ) / (S : ℝ))
    (hdz_quad : ‖dz + dw2 * z0.toScaled ^ 2‖ ≤ (dz_quad : ℝ) / (S : ℝ))
    (hok : (buildP2Coeff9 k c3 (GInt.add ⟨S, 0⟩ c3) z0_sq c3_ub c3p1_ub z0_sq_ub z0_sq_err zp dzp R3 r2_ub r3_ub dz_quad).1 = true) :
    let res := buildP2Coeff9 k c3 (GInt.add ⟨S, 0⟩ c3) z0_sq c3_ub c3p1_ub z0_sq_ub z0_sq_err zp dzp R3 r2_ub r3_ub dz_quad
    let z := z0.toScaled + dz
    let w3 := c3.toScaled + dw3
    let exactCoeff : ℂ :=
      (((A0_9 k : ℝ) : ℂ) * z ^ k + ((A1_9 k : ℝ) : ℂ) * (1 + w3) * z ^ (k + 1) +
       ((A2_9 k : ℝ) : ℂ) * w3 * z ^ (k + 2)) * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k
    0 ≤ (res.2.2.2.2 : ℝ) ∧
    ‖exactCoeff - (res.2.1.toScaled + res.2.2.1.toScaled * dw2 + res.2.2.2.1.toScaled * dw3)‖ ≤
      (res.2.2.2.2 : ℝ) / (S : ℝ) := by
  intro res z w3 exactCoeff
  have hS := S_pos_R
  have hSI := S_pos_I'
  have hR3_nn : 0 ≤ ((R3 : ℝ) / (S : ℝ)) ^ k := pow_nonneg (div_nonneg (int_cast_nn' hR3) (le_of_lt hS)) k
  rcases fpRealPow_err hR3 k with ⟨hrk_err_nn, hrk_err⟩
  set rk := (fpRealPow R3 k).1
  set rk_err := (fpRealPow R3 k).2
  have hr_le : ((R3 : ℝ) / (S : ℝ)) ^ k ≤ ((rk + rk_err : Int) : ℝ) / (S : ℝ) := by
    have := (abs_le.mp hrk_err).1; push_cast; rw [add_div]; linarith
  unfold buildP2Coeff9 at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨hok_t0, hok_t1⟩, hok_g2⟩, hok_b0⟩, hok_rem⟩
  set c3p1 := GInt.add ⟨S, 0⟩ c3
  set term0 := buildP2Term9 k 0 c3 c3p1 c3_ub c3p1_ub zp
  set term1 := buildP2Term9 k 1 c3 c3p1 c3_ub c3p1_ub zp
  have ht0_s := buildP2Term9_sound k 0 c3 z0 c3_ub c3p1_ub zp hc3_ub hc3p1_ub hzp
  have ht1_s := buildP2Term9_sound k 1 c3 z0 c3_ub c3p1_ub zp hc3_ub hc3p1_ub hzp
  have hn_t0 := norm_toScaled_le hok_t0 rfl
  have hn_t1 := norm_toScaled_le hok_t1 rfl
  have hn_b0 := norm_toScaled_le hok_b0 rfl
  set t1z2 := fpMul (GInt.scale (-1) term1.1) z0_sq
  have hn_g2 := norm_toScaled_le hok_g2 rfl
  have hrem0 := fpScale_approx_err ht0_s.2.2.1 ht0_s.1 hn_t0.1 hrk_err hR3_nn hr_le
  set t1z2_err : Int := cdiv (term1.2.1 * z0_sq_ub + ((normUpperChecked term1.1).2 + term1.2.1) * z0_sq_err) S + 2
  have ht1z2_err_nn : (0 : ℝ) ≤ (t1z2_err : ℝ) := by
    have hcdv := cdiv_ge_div (a := term1.2.1 * z0_sq_ub + ((normUpperChecked term1.1).2 + term1.2.1) * z0_sq_err) hSI
    have hz_nn : (0 : ℝ) ≤ (z0_sq_ub : ℝ) := by
      have := (norm_nonneg z0_sq.toScaled).trans hz0_sq_ub; rw [le_div_iff₀ hS] at this; linarith
    have hnn : 0 ≤ ((term1.2.1 * z0_sq_ub + ((normUpperChecked term1.1).2 + term1.2.1) * z0_sq_err : Int) : ℝ) / (S : ℝ) := by
      push_cast; have := ht1_s.1; have := hn_t1.2; positivity
    dsimp only [t1z2_err]; push_cast; linarith
  have ht1z2_approx : ‖t1z2.toScaled - (-exactT9 k 1 z0.toScaled c3.toScaled * z0.toScaled ^ 2)‖ ≤ (t1z2_err : ℝ) / (S : ℝ) := by
    have hneg_t1 : (GInt.scale (-1) term1.1).toScaled = -term1.1.toScaled := by
      unfold GInt.toScaled; rw [GInt.toComplex_scale]; push_cast; ring
    have hsplit : t1z2.toScaled - (-exactT9 k 1 z0.toScaled c3.toScaled * z0.toScaled ^ 2) =
        (t1z2.toScaled - (GInt.scale (-1) term1.1).toScaled * z0_sq.toScaled) +
        (-(term1.1.toScaled - exactT9 k 1 z0.toScaled c3.toScaled) * z0_sq.toScaled) +
        (-exactT9 k 1 z0.toScaled c3.toScaled * (z0_sq.toScaled - z0.toScaled ^ 2)) := by
      rw [hneg_t1]; ring
    rw [hsplit]
    have h1 := fpMul_err (GInt.scale (-1) term1.1) z0_sq
    have h2 : ‖-(term1.1.toScaled - exactT9 k 1 z0.toScaled c3.toScaled) * z0_sq.toScaled‖ ≤
        ((term1.2.1 : ℝ) * (z0_sq_ub : ℝ) / (S : ℝ)) / (S : ℝ) := by
      rw [norm_mul, norm_neg]
      calc _ ≤ ((term1.2.1 : ℝ) / (S : ℝ)) * ((z0_sq_ub : ℝ) / (S : ℝ)) :=
            mul_le_mul ht1_s.2.2.1 hz0_sq_ub (norm_nonneg _) (div_nonneg ht1_s.1 (le_of_lt hS))
        _ = _ := by ring
    have hT1_le : ‖exactT9 k 1 z0.toScaled c3.toScaled‖ ≤ (((normUpperChecked term1.1).2 + term1.2.1 : Int) : ℝ) / (S : ℝ) := by
      have htri := norm_sub_le term1.1.toScaled (term1.1.toScaled - exactT9 k 1 z0.toScaled c3.toScaled)
      rw [sub_sub_cancel] at htri; push_cast; rw [add_div]; linarith [hn_t1.1, ht1_s.2.2.1]
    have h3 : ‖-exactT9 k 1 z0.toScaled c3.toScaled * (z0_sq.toScaled - z0.toScaled ^ 2)‖ ≤
        ((((normUpperChecked term1.1).2 + term1.2.1 : Int) : ℝ) * (z0_sq_err : ℝ) / (S : ℝ)) / (S : ℝ) := by
      rw [norm_mul, norm_neg]
      calc _ ≤ ((((normUpperChecked term1.1).2 + term1.2.1 : Int) : ℝ) / (S : ℝ)) * ((z0_sq_err : ℝ) / (S : ℝ)) :=
            mul_le_mul hT1_le hz0_sq_err (norm_nonneg _) (div_nonneg (by push_cast; linarith [hn_t1.2, ht1_s.1]) (le_of_lt hS))
        _ = _ := by ring
    have hcdv := cdiv_ge_div (a := term1.2.1 * z0_sq_ub + ((normUpperChecked term1.1).2 + term1.2.1) * z0_sq_err) hSI
    have htri1 := norm_add_le
      ((t1z2.toScaled - (GInt.scale (-1) term1.1).toScaled * z0_sq.toScaled) +
       (-(term1.1.toScaled - exactT9 k 1 z0.toScaled c3.toScaled) * z0_sq.toScaled))
      (-exactT9 k 1 z0.toScaled c3.toScaled * (z0_sq.toScaled - z0.toScaled ^ 2))
    have htri2 := norm_add_le
      (t1z2.toScaled - (GInt.scale (-1) term1.1).toScaled * z0_sq.toScaled)
      (-(term1.1.toScaled - exactT9 k 1 z0.toScaled c3.toScaled) * z0_sq.toScaled)
    have hfin : (2 : ℝ) / (S : ℝ) + ((term1.2.1 : ℝ) * (z0_sq_ub : ℝ) / (S : ℝ)) / (S : ℝ) +
        ((((normUpperChecked term1.1).2 + term1.2.1 : Int) : ℝ) * (z0_sq_err : ℝ) / (S : ℝ)) / (S : ℝ) ≤
        (t1z2_err : ℝ) / (S : ℝ) := by
      dsimp only [t1z2_err]; push_cast at hcdv ⊢; rw [add_div]
      have hsum : ((term1.2.1 : ℝ) * (z0_sq_ub : ℝ) / (S : ℝ)) / (S : ℝ) +
          (((normUpperChecked term1.1).2 : ℝ) + (term1.2.1 : ℝ)) * (z0_sq_err : ℝ) / (S : ℝ) / (S : ℝ) =
          (((term1.2.1 : ℝ) * (z0_sq_ub : ℝ) + (((normUpperChecked term1.1).2 : ℝ) + (term1.2.1 : ℝ)) * (z0_sq_err : ℝ)) / (S : ℝ)) / (S : ℝ) := by ring
      linarith [div_le_div_of_nonneg_right hcdv (le_of_lt hS)]
    exact (htri1.trans (add_le_add (htri2.trans (add_le_add h1 h2)) h3)).trans hfin
  have hg2_err_raw := fpScale_approx_err ht1z2_approx ht1z2_err_nn hn_g2.1 hrk_err hR3_nn hr_le
  set g2_err : Int := cdiv (t1z2_err * (rk + rk_err) + (normUpperChecked t1z2).2 * rk_err) S + 2
  have hg2_err_nn : (0 : ℝ) ≤ (g2_err : ℝ) := by
    have h := (norm_nonneg _).trans hg2_err_raw; rw [le_div_iff₀ hS] at h; linarith
  have hrem2 : ‖((-exactT9 k 1 z0.toScaled c3.toScaled * z0.toScaled ^ 2) * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.1.toScaled) * dw2‖ ≤
      (cdiv (g2_err * r2_ub) S : ℝ) / (S : ℝ) := by
    have hres2 : res.2.2.1 = ⟨(t1z2.re * rk) / S, (t1z2.im * rk) / S⟩ := rfl
    rw [hres2, norm_mul, norm_sub_rev, ← Complex.ofReal_pow]
    have hcdv := cdiv_ge_div (a := g2_err * r2_ub) hSI
    calc _ ≤ ((g2_err : ℝ) / (S : ℝ)) * ((r2_ub : ℝ) / (S : ℝ)) :=
          mul_le_mul hg2_err_raw hdw2 (norm_nonneg dw2) (div_nonneg hg2_err_nn (le_of_lt hS))
      _ = (((g2_err * r2_ub : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ (cdiv (g2_err * r2_ub) S : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcdv (le_of_lt hS)
  have hg3_err_raw := fpScale_approx_err ht0_s.2.2.2 ht0_s.2.1 hn_b0.1 hrk_err hR3_nn hr_le
  set g3_err : Int := cdiv (term0.2.2.2 * (rk + rk_err) + (normUpperChecked term0.2.2.1).2 * rk_err) S + 2
  have hg3_err_nn : (0 : ℝ) ≤ (g3_err : ℝ) := by
    have h := (norm_nonneg _).trans hg3_err_raw; rw [le_div_iff₀ hS] at h; linarith
  have hrem3 : ‖(exactB9 k 0 z0.toScaled * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.2.1.toScaled) * dw3‖ ≤
      (cdiv (g3_err * r3_ub) S : ℝ) / (S : ℝ) := by
    have hres3 : res.2.2.2.1 = ⟨(term0.2.2.1.re * rk) / S, (term0.2.2.1.im * rk) / S⟩ := rfl
    rw [hres3, norm_mul, norm_sub_rev, ← Complex.ofReal_pow]
    have hcdv := cdiv_ge_div (a := g3_err * r3_ub) hSI
    calc _ ≤ ((g3_err : ℝ) / (S : ℝ)) * ((r3_ub : ℝ) / (S : ℝ)) :=
          mul_le_mul hg3_err_raw hdw3 (norm_nonneg dw3) (div_nonneg hg3_err_nn (le_of_lt hS))
      _ = (((g3_err * r3_ub : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ (cdiv (g3_err * r3_ub) S : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcdv (le_of_lt hS)
  have hsr := sumRem9_sound k c3 c3p1 c3_ub c3p1_ub zp dzp r3_ub hc3_ub hc3p1_ub rfl hzp hdzp hdw3 hr3_nn
    (k + 2) (le_refl _) true (cdiv (((normUpperChecked term1.1).2 + term1.2.1) * dz_quad) S) hok_rem
  set rem_hi := (buildP2Coeff9.sumRem k c3 c3p1 c3_ub c3p1_ub zp dzp r3_ub (k + 2) true
      (cdiv (((normUpperChecked term1.1).2 + term1.2.1) * dz_quad) S)).2
  set tailC : ℂ := exactT9 k 1 z0.toScaled c3.toScaled * (dz + dw2 * z0.toScaled ^ 2) +
      (∑ j ∈ Finset.Icc 1 (k + 2), (if 2 ≤ j then exactT9 k j z0.toScaled c3.toScaled * dz ^ j else 0)) +
      dw3 * (∑ j ∈ Finset.Icc 1 (k + 2), exactB9 k j z0.toScaled * dz ^ j)
  have htail_eq : exactCoeff =
      (exactT9 k 0 z0.toScaled c3.toScaled * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k) +
      ((-exactT9 k 1 z0.toScaled c3.toScaled * z0.toScaled ^ 2) * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k) * dw2 +
      (exactB9 k 0 z0.toScaled * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k) * dw3 +
      tailC * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k := by
    dsimp only [exactCoeff]
    rw [exact_Fk9_taylor k z0.toScaled dz c3.toScaled dw3]
    have hsplit_range : ∀ f : Nat → ℂ, ∑ j ∈ Finset.range (k + 3), f j = f 0 + ∑ j ∈ Finset.Icc 1 (k + 2), f j := by
      intro f
      have hset : Finset.range (k + 3) = insert 0 (Finset.Icc 1 (k + 2)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
    rw [hsplit_range (fun j => exactT9 k j z0.toScaled c3.toScaled * dz ^ j),
        hsplit_range (fun j => exactB9 k j z0.toScaled * dz ^ j)]
    have hsplit1 : ∑ j ∈ Finset.Icc 1 (k + 2), exactT9 k j z0.toScaled c3.toScaled * dz ^ j =
        exactT9 k 1 z0.toScaled c3.toScaled * dz +
        ∑ j ∈ Finset.Icc 1 (k + 2), (if 2 ≤ j then exactT9 k j z0.toScaled c3.toScaled * dz ^ j else 0) := by
      have hset : Finset.Icc 1 (k + 2) = insert 1 (Finset.Icc 2 (k + 2)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_one, show ¬(2 ≤ 1) by omega, ↓reduceIte, zero_add]
      congr 1; apply Finset.sum_congr rfl; intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      simp [hj2]
    rw [hsplit1]; dsimp only [tailC]; simp only [pow_zero, mul_one]; ring
  have htail_norm : ‖tailC‖ ≤ (rem_hi : ℝ) / (S : ℝ) := by
    have hT1_le : ‖exactT9 k 1 z0.toScaled c3.toScaled‖ ≤ (((normUpperChecked term1.1).2 + term1.2.1 : Int) : ℝ) / (S : ℝ) := by
      have htri := norm_sub_le term1.1.toScaled (term1.1.toScaled - exactT9 k 1 z0.toScaled c3.toScaled)
      rw [sub_sub_cancel] at htri; push_cast; rw [add_div]; linarith [hn_t1.1, ht1_s.2.2.1]
    have h1 : ‖exactT9 k 1 z0.toScaled c3.toScaled * (dz + dw2 * z0.toScaled ^ 2)‖ * (S : ℝ) ≤
        (cdiv (((normUpperChecked term1.1).2 + term1.2.1) * dz_quad) S : ℝ) := by
      rw [norm_mul]
      have hcdv := cdiv_ge_div (a := ((normUpperChecked term1.1).2 + term1.2.1) * dz_quad) hSI
      have hp : ‖exactT9 k 1 z0.toScaled c3.toScaled‖ * ‖dz + dw2 * z0.toScaled ^ 2‖ ≤
          ((((normUpperChecked term1.1).2 + term1.2.1 : Int) : ℝ) / (S : ℝ)) * ((dz_quad : ℝ) / (S : ℝ)) :=
        mul_le_mul hT1_le hdz_quad (norm_nonneg _) (div_nonneg (by push_cast; linarith [hn_t1.2, ht1_s.1]) (le_of_lt hS))
      have heq : ((((normUpperChecked term1.1).2 + term1.2.1 : Int) : ℝ) / (S : ℝ)) * ((dz_quad : ℝ) / (S : ℝ)) * (S : ℝ) =
          ((((normUpperChecked term1.1).2 + term1.2.1) * dz_quad : Int) : ℝ) / (S : ℝ) := by
        push_cast; field_simp [ne_of_gt hS]
      exact (mul_le_mul_of_nonneg_right hp (le_of_lt hS)).trans (by rw [heq]; exact hcdv)
    have h2 : ‖∑ j ∈ Finset.Icc 1 (k + 2), (if 2 ≤ j then exactT9 k j z0.toScaled c3.toScaled * dz ^ j else 0)‖ ≤
        ∑ j ∈ Finset.Icc 1 (k + 2), (if 2 ≤ j then ‖exactT9 k j z0.toScaled c3.toScaled‖ * ‖dz‖ ^ j else 0) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      split_ifs <;> simp [norm_mul, norm_pow]
    have h3 : ‖dw3 * ∑ j ∈ Finset.Icc 1 (k + 2), exactB9 k j z0.toScaled * dz ^ j‖ ≤
        ∑ j ∈ Finset.Icc 1 (k + 2), ‖exactB9 k j z0.toScaled‖ * ‖dw3‖ * ‖dz‖ ^ j := by
      rw [norm_mul]
      calc ‖dw3‖ * ‖∑ j ∈ Finset.Icc 1 (k + 2), exactB9 k j z0.toScaled * dz ^ j‖
          ≤ ‖dw3‖ * ∑ j ∈ Finset.Icc 1 (k + 2), ‖exactB9 k j z0.toScaled * dz ^ j‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg dw3)
        _ = ∑ j ∈ Finset.Icc 1 (k + 2), ‖dw3‖ * (‖exactB9 k j z0.toScaled‖ * ‖dz‖ ^ j) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [norm_mul, norm_pow]
        _ = _ := by apply Finset.sum_congr rfl; intro j _; ring
    have htri := norm_add_le
      (exactT9 k 1 z0.toScaled c3.toScaled * (dz + dw2 * z0.toScaled ^ 2) +
       ∑ j ∈ Finset.Icc 1 (k + 2), (if 2 ≤ j then exactT9 k j z0.toScaled c3.toScaled * dz ^ j else 0))
      (dw3 * ∑ j ∈ Finset.Icc 1 (k + 2), exactB9 k j z0.toScaled * dz ^ j)
    have htri2 := norm_add_le
      (exactT9 k 1 z0.toScaled c3.toScaled * (dz + dw2 * z0.toScaled ^ 2))
      (∑ j ∈ Finset.Icc 1 (k + 2), (if 2 ≤ j then exactT9 k j z0.toScaled c3.toScaled * dz ^ j else 0))
    rw [le_div_iff₀ hS]
    have hcomb : ‖tailC‖ * (S : ℝ) ≤
        (cdiv (((normUpperChecked term1.1).2 + term1.2.1) * dz_quad) S : ℝ) +
        ∑ j ∈ Finset.Icc 1 (k + 2),
          ((if 2 ≤ j then ‖exactT9 k j z0.toScaled c3.toScaled‖ * ‖dz‖ ^ j else 0) +
           ‖exactB9 k j z0.toScaled‖ * ‖dw3‖ * ‖dz‖ ^ j) * (S : ℝ) := by
      have htail_le : ‖tailC‖ ≤ ‖exactT9 k 1 z0.toScaled c3.toScaled * (dz + dw2 * z0.toScaled ^ 2)‖ +
          (∑ j ∈ Finset.Icc 1 (k + 2), (if 2 ≤ j then ‖exactT9 k j z0.toScaled c3.toScaled‖ * ‖dz‖ ^ j else 0)) +
          ∑ j ∈ Finset.Icc 1 (k + 2), ‖exactB9 k j z0.toScaled‖ * ‖dw3‖ * ‖dz‖ ^ j :=
        htri.trans (add_le_add (htri2.trans (add_le_add (le_refl _) h2)) h3)
      calc ‖tailC‖ * (S : ℝ)
          ≤ (‖exactT9 k 1 z0.toScaled c3.toScaled * (dz + dw2 * z0.toScaled ^ 2)‖ +
             (∑ j ∈ Finset.Icc 1 (k + 2), (if 2 ≤ j then ‖exactT9 k j z0.toScaled c3.toScaled‖ * ‖dz‖ ^ j else 0)) +
             ∑ j ∈ Finset.Icc 1 (k + 2), ‖exactB9 k j z0.toScaled‖ * ‖dw3‖ * ‖dz‖ ^ j) * (S : ℝ) :=
            mul_le_mul_of_nonneg_right htail_le (le_of_lt hS)
        _ = ‖exactT9 k 1 z0.toScaled c3.toScaled * (dz + dw2 * z0.toScaled ^ 2)‖ * (S : ℝ) +
            ∑ j ∈ Finset.Icc 1 (k + 2),
              ((if 2 ≤ j then ‖exactT9 k j z0.toScaled c3.toScaled‖ * ‖dz‖ ^ j else 0) +
               ‖exactB9 k j z0.toScaled‖ * ‖dw3‖ * ‖dz‖ ^ j) * (S : ℝ) := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib]; ring
        _ ≤ _ := add_le_add h1 (le_refl _)
    exact hcomb.trans hsr.2
  have hrem_hi_nn : 0 ≤ (rem_hi : ℝ) := by
    have h := (norm_nonneg tailC).trans htail_norm; rw [le_div_iff₀ hS] at h; linarith
  have hrem4 : ‖tailC * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k‖ ≤ (cdiv (rem_hi * (rk + rk_err)) S : ℝ) / (S : ℝ) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (int_cast_nn' hR3) (le_of_lt hS))]
    have hcdv := cdiv_ge_div (a := rem_hi * (rk + rk_err)) hSI
    calc _ ≤ ((rem_hi : ℝ) / (S : ℝ)) * (((rk + rk_err : Int) : ℝ) / (S : ℝ)) :=
          mul_le_mul htail_norm hr_le hR3_nn (div_nonneg hrem_hi_nn (le_of_lt hS))
      _ = (((rem_hi * (rk + rk_err) : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right hcdv (le_of_lt hS)
  have hnorm_total : ‖exactCoeff - (res.2.1.toScaled + res.2.2.1.toScaled * dw2 + res.2.2.2.1.toScaled * dw3)‖ ≤
      (res.2.2.2.2 : ℝ) / (S : ℝ) := by
    have hrew : exactCoeff - (res.2.1.toScaled + res.2.2.1.toScaled * dw2 + res.2.2.2.1.toScaled * dw3) =
        (exactT9 k 0 z0.toScaled c3.toScaled * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.1.toScaled) +
        ((-exactT9 k 1 z0.toScaled c3.toScaled * z0.toScaled ^ 2) * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.1.toScaled) * dw2 +
        (exactB9 k 0 z0.toScaled * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.2.1.toScaled) * dw3 +
        tailC * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k := by
      rw [htail_eq]; ring
    rw [hrew]
    have t1 := norm_add_le
      ((exactT9 k 0 z0.toScaled c3.toScaled * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.1.toScaled) +
       ((-exactT9 k 1 z0.toScaled c3.toScaled * z0.toScaled ^ 2) * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.1.toScaled) * dw2 +
       (exactB9 k 0 z0.toScaled * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.2.1.toScaled) * dw3)
      (tailC * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k)
    have t2 := norm_add_le
      ((exactT9 k 0 z0.toScaled c3.toScaled * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.1.toScaled) +
       ((-exactT9 k 1 z0.toScaled c3.toScaled * z0.toScaled ^ 2) * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.1.toScaled) * dw2)
      ((exactB9 k 0 z0.toScaled * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.2.1.toScaled) * dw3)
    have t3 := norm_add_le
      (exactT9 k 0 z0.toScaled c3.toScaled * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.1.toScaled)
      (((-exactT9 k 1 z0.toScaled c3.toScaled * z0.toScaled ^ 2) * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.2.1.toScaled) * dw2)
    have hrem0' : ‖exactT9 k 0 z0.toScaled c3.toScaled * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k - res.2.1.toScaled‖ ≤
        ((cdiv (term0.2.1 * (rk + rk_err) + (normUpperChecked term0.1).2 * rk_err) S + 2 : Int) : ℝ) / (S : ℝ) := by
      have hres1 : res.2.1 = ⟨(term0.1.re * rk) / S, (term0.1.im * rk) / S⟩ := rfl
      rw [hres1, norm_sub_rev, ← Complex.ofReal_pow]; exact hrem0
    have hsum : (res.2.2.2.2 : ℝ) / (S : ℝ) =
        ((cdiv (term0.2.1 * (rk + rk_err) + (normUpperChecked term0.1).2 * rk_err) S + 2 : Int) : ℝ) / (S : ℝ) +
        (cdiv (g2_err * r2_ub) S : ℝ) / (S : ℝ) +
        (cdiv (g3_err * r3_ub) S : ℝ) / (S : ℝ) +
        (cdiv (rem_hi * (rk + rk_err)) S : ℝ) / (S : ℝ) := by
      have hres4 : res.2.2.2.2 =
          (cdiv (term0.2.1 * (rk + rk_err) + (normUpperChecked term0.1).2 * rk_err) S + 2) +
          cdiv (g2_err * r2_ub) S + cdiv (g3_err * r3_ub) S + cdiv (rem_hi * (rk + rk_err)) S := rfl
      rw [hres4]; push_cast; ring
    rw [hsum]
    exact t1.trans (add_le_add (t2.trans (add_le_add (t3.trans (add_le_add hrem0' hrem2)) hrem3)) hrem4)
  have hrem_nn : 0 ≤ (res.2.2.2.2 : ℝ) := by
    have h := (norm_nonneg _).trans hnorm_total; rw [le_div_iff₀ hS] at h; linarith
  exact ⟨hrem_nn, hnorm_total⟩

set_option maxHeartbeats 800000 in
lemma buildP2_9_sound (c2 c3 : GInt) (R3 r2_ub r3_ub r2_min : Int)
    (hR3 : 0 ≤ R3) (hr2_nn : 0 ≤ r2_ub) (hr3_nn : 0 ≤ r3_ub)
    {dw2 dw3 u : ℂ} (hdw2 : ‖dw2‖ ≤ (r2_ub : ℝ) / (S : ℝ)) (hdw3 : ‖dw3‖ ≤ (r3_ub : ℝ) / (S : ℝ))
    (hw2_min : (r2_min : ℝ) / (S : ℝ) ≤ ‖c2.toScaled + dw2‖) (hu : ‖u‖ = 1)
    (hok : (buildP2_9 c2 c3 R3 r2_ub r3_ub r2_min).1 = true) :
    let res := buildP2_9 c2 c3 R3 r2_ub r3_ub r2_min
    let w2 := c2.toScaled + dw2
    let w3 := c3.toScaled + dw3
    let v := (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u
    0 ≤ (res.2.2.2.2 : ℝ) ∧
    ‖Q2_9 w2 w3 v - (polyEvalC res.2.1 u + polyEvalC res.2.2.1 u * dw2 + polyEvalC res.2.2.2.1 u * dw3)‖ ≤
      (res.2.2.2.2 : ℝ) / (S : ℝ) := by
  intro res w2 w3 v
  have hS := S_pos_R
  have hSI := S_pos_I'
  have hr2_pos : 0 < r2_min := by
    by_contra hle; push Not at hle
    have hfalse : (buildP2_9 c2 c3 R3 r2_ub r3_ub r2_min).1 = false := by
      unfold buildP2_9; rw [if_pos hle]
    rw [hfalse] at hok; simp at hok
  have hres_eq : buildP2_9 c2 c3 R3 r2_ub r3_ub r2_min =
      (let (ok_inv, z0, eta_ub) := approxInv c2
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
        [c0, c1, c2k, c3k, c4k, c5k], [d20, d21, d22, d23, d24, d25], [d30, d31, d32, d33, d34, d35],
        r0 + r1 + r2 + r3 + r4 + r5)) := by
    unfold buildP2_9; rw [if_neg (by omega)]
    dsimp only; congr 1
  rw [hres_eq] at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok_inv, hok_z0⟩, hok_p2⟩, hok_p3⟩, hok_p4⟩, hok_p5⟩, hok_p6⟩, hok_p7⟩,
    hok_c3⟩, hok_c3p1⟩, hok_z2u⟩, hok0⟩, hok1⟩, hok2⟩, hok3⟩, hok4⟩, hok5⟩
  have hw2_ne : w2 ≠ 0 := by
    intro h0; dsimp only [w2] at h0; rw [h0, norm_zero] at hw2_min
    have : (0 : ℝ) < (r2_min : ℝ) / (S : ℝ) := div_pos (Int.cast_pos.mpr hr2_pos) hS
    linarith
  set z0 := (approxInv c2).2.1
  set eta_ub := (approxInv c2).2.2
  have hinv := approxInv_sound hok_inv
  have hz0_ub := norm_toScaled_le hok_z0 rfl
  set z0_ub := (normUpperChecked z0).2
  set xi_ub := eta_ub + cdiv (r2_ub * z0_ub) S
  set dz_max := cdiv (xi_ub * S) r2_min
  set dz_quad := cdiv (eta_ub * z0_ub) S + cdiv (xi_ub * xi_ub) r2_min
  set dz : ℂ := w2⁻¹ - z0.toScaled
  have hxi : ‖(1 : ℂ) - w2 * z0.toScaled‖ ≤ (xi_ub : ℝ) / (S : ℝ) := by
    have hrew : (1 : ℂ) - w2 * z0.toScaled = (1 - c2.toScaled * z0.toScaled) - dw2 * z0.toScaled := by
      dsimp only [w2]; ring
    rw [hrew]
    have htri := norm_sub_le (1 - c2.toScaled * z0.toScaled) (dw2 * z0.toScaled)
    have hcdv := cdiv_ge_div (a := r2_ub * z0_ub) hSI
    have hmul : ‖dw2 * z0.toScaled‖ ≤ (cdiv (r2_ub * z0_ub) S : ℝ) / (S : ℝ) := by
      rw [norm_mul]
      calc _ ≤ ((r2_ub : ℝ) / (S : ℝ)) * ((z0_ub : ℝ) / (S : ℝ)) :=
            mul_le_mul hdw2 hz0_ub.1 (norm_nonneg _) (div_nonneg (int_cast_nn' hr2_nn) (le_of_lt hS))
        _ = (((r2_ub * z0_ub : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
        _ ≤ _ := div_le_div_of_nonneg_right hcdv (le_of_lt hS)
    dsimp only [xi_ub]; push_cast; rw [add_div]; linarith [hinv.2, hmul]
  have hxi_nn : (0 : ℝ) ≤ (xi_ub : ℝ) := by
    have h := (norm_nonneg _).trans hxi; rw [le_div_iff₀ hS] at h; linarith
  have hr2_minR : (0 : ℝ) < (r2_min : ℝ) := Int.cast_pos.mpr hr2_pos
  have hdz_norm : ‖dz‖ ≤ (dz_max : ℝ) / (S : ℝ) := by
    have heq : dz = (1 - w2 * z0.toScaled) / w2 := by dsimp only [dz]; field_simp [hw2_ne]
    rw [heq, norm_div]
    have hcdv := cdiv_ge_div (a := xi_ub * S) hr2_pos
    calc ‖1 - w2 * z0.toScaled‖ / ‖w2‖
        ≤ ((xi_ub : ℝ) / (S : ℝ)) / ((r2_min : ℝ) / (S : ℝ)) :=
          div_le_div₀ (div_nonneg hxi_nn (le_of_lt hS)) hxi (div_pos hr2_minR hS) hw2_min
      _ = (((xi_ub * S : Int) : ℝ) / (r2_min : ℝ)) / (S : ℝ) := by push_cast; field_simp [ne_of_gt hS, ne_of_gt hr2_minR]
      _ ≤ (dz_max : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcdv (le_of_lt hS)
  have hdz_max_nn : 0 ≤ (dz_max : ℝ) := by
    have h := (norm_nonneg dz).trans hdz_norm; rw [le_div_iff₀ hS] at h; linarith
  have hdz_q : ‖dz + dw2 * z0.toScaled ^ 2‖ ≤ (dz_quad : ℝ) / (S : ℝ) := by
    have heq : dz + dw2 * z0.toScaled ^ 2 = (1 - c2.toScaled * z0.toScaled) * z0.toScaled +
        (1 - w2 * z0.toScaled) ^ 2 / w2 := by
      have h1 := inv_approx_decomp (w := w2) (c := c2.toScaled) (z0 := z0.toScaled) hw2_ne
      have hsub : w2 - c2.toScaled = dw2 := by dsimp only [w2]; ring
      rw [hsub] at h1; dsimp only [dz]; linear_combination h1
    rw [heq]
    have htri := norm_add_le ((1 - c2.toScaled * z0.toScaled) * z0.toScaled) ((1 - w2 * z0.toScaled) ^ 2 / w2)
    have hcdv1 := cdiv_ge_div (a := eta_ub * z0_ub) hSI
    have hcdv2 := cdiv_ge_div (a := xi_ub * xi_ub) hr2_pos
    have h1 : ‖(1 - c2.toScaled * z0.toScaled) * z0.toScaled‖ ≤ (cdiv (eta_ub * z0_ub) S : ℝ) / (S : ℝ) := by
      rw [norm_mul]
      calc _ ≤ ((eta_ub : ℝ) / (S : ℝ)) * ((z0_ub : ℝ) / (S : ℝ)) :=
            mul_le_mul hinv.2 hz0_ub.1 (norm_nonneg _) (div_nonneg hinv.1 (le_of_lt hS))
        _ = (((eta_ub * z0_ub : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
        _ ≤ _ := div_le_div_of_nonneg_right hcdv1 (le_of_lt hS)
    have h2 : ‖(1 - w2 * z0.toScaled) ^ 2 / w2‖ ≤ (cdiv (xi_ub * xi_ub) r2_min : ℝ) / (S : ℝ) := by
      rw [norm_div, norm_pow]
      have hsq : ‖1 - w2 * z0.toScaled‖ ^ 2 ≤ ((xi_ub : ℝ) / (S : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxi 2
      calc _ ≤ (((xi_ub : ℝ) / (S : ℝ)) ^ 2) / ((r2_min : ℝ) / (S : ℝ)) :=
            div_le_div₀ (sq_nonneg _) hsq (div_pos hr2_minR hS) hw2_min
        _ = (((xi_ub * xi_ub : Int) : ℝ) / (r2_min : ℝ)) / (S : ℝ) := by
            push_cast; field_simp [ne_of_gt hS, ne_of_gt hr2_minR]
        _ ≤ _ := div_le_div_of_nonneg_right hcdv2 (le_of_lt hS)
    dsimp only [dz_quad]; push_cast; rw [add_div]; linarith
  have hdz_q_nn : 0 ≤ dz_quad := by
    have h := (norm_nonneg _).trans hdz_q; rw [le_div_iff₀ hS] at h
    exact_mod_cast (by linarith : (0 : ℝ) ≤ (dz_quad : ℝ))
  have hp2 := fpPow_err z0 2 hok_p2
  have hp3 := fpPow_err z0 3 hok_p3
  have hp4 := fpPow_err z0 4 hok_p4
  have hp5 := fpPow_err z0 5 hok_p5
  have hp6 := fpPow_err z0 6 hok_p6
  have hp7 := fpPow_err z0 7 hok_p7
  let zp : Nat → GInt × Int
    | 0 => (⟨S, 0⟩, 0) | 1 => (z0, 0) | 2 => ((fpPow z0 2).2.1, (fpPow z0 2).2.2)
    | 3 => ((fpPow z0 3).2.1, (fpPow z0 3).2.2) | 4 => ((fpPow z0 4).2.1, (fpPow z0 4).2.2)
    | 5 => ((fpPow z0 5).2.1, (fpPow z0 5).2.2) | 6 => ((fpPow z0 6).2.1, (fpPow z0 6).2.2)
    | _ => ((fpPow z0 7).2.1, (fpPow z0 7).2.2)
  have hzp : ∀ m ≤ 7, 0 ≤ ((zp m).2 : ℝ) ∧ ‖(zp m).1.toScaled - z0.toScaled ^ m‖ ≤ ((zp m).2 : ℝ) / (S : ℝ) := by
    intro m hm
    interval_cases m
    · simp only [zp, pow_zero, Int.cast_zero, zero_div]
      have : (⟨S, 0⟩ : GInt).toScaled = 1 := by simp [GInt.toScaled, GInt.toComplex, div_self S_ne_C]
      rw [this, sub_self, norm_zero]; exact ⟨le_refl _, le_refl _⟩
    · simp [zp]
    · exact hp2
    · exact hp3
    · exact hp4
    · exact hp5
    · exact hp6
    · exact hp7
  set dz1 := dz_max
  set dz2 := cdiv (dz1 * dz_max) S
  set dz3 := cdiv (dz2 * dz_max) S
  set dz4 := cdiv (dz3 * dz_max) S
  set dz5 := cdiv (dz4 * dz_max) S
  set dz6 := cdiv (dz5 * dz_max) S
  set dz7 := cdiv (dz6 * dz_max) S
  have hstep_dz : ∀ (j : Nat) (prev : Int), 0 ≤ (prev : ℝ) → ‖dz‖ ^ j ≤ (prev : ℝ) / (S : ℝ) →
      0 ≤ (cdiv (prev * dz_max) S : ℝ) ∧ ‖dz‖ ^ (j + 1) ≤ (cdiv (prev * dz_max) S : ℝ) / (S : ℝ) := by
    intro j prev hpn hp_le
    have hcdv := cdiv_ge_div (a := prev * dz_max) hSI
    have hle : ‖dz‖ ^ (j + 1) ≤ (cdiv (prev * dz_max) S : ℝ) / (S : ℝ) := by
      rw [pow_succ]
      calc ‖dz‖ ^ j * ‖dz‖ ≤ ((prev : ℝ) / (S : ℝ)) * ((dz_max : ℝ) / (S : ℝ)) :=
            mul_le_mul hp_le hdz_norm (norm_nonneg dz) (div_nonneg hpn (le_of_lt hS))
        _ = (((prev * dz_max : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
        _ ≤ _ := div_le_div_of_nonneg_right hcdv (le_of_lt hS)
    have hnn : 0 ≤ (cdiv (prev * dz_max) S : ℝ) := by
      have h := (pow_nonneg (norm_nonneg dz) (j + 1)).trans hle; rw [le_div_iff₀ hS] at h; linarith
    exact ⟨hnn, hle⟩
  have hdz1 : 0 ≤ (dz1 : ℝ) ∧ ‖dz‖ ^ 1 ≤ (dz1 : ℝ) / (S : ℝ) := ⟨hdz_max_nn, by simpa using hdz_norm⟩
  have hdz2 := hstep_dz 1 dz1 hdz1.1 hdz1.2
  have hdz3 := hstep_dz 2 dz2 hdz2.1 hdz2.2
  have hdz4 := hstep_dz 3 dz3 hdz3.1 hdz3.2
  have hdz5 := hstep_dz 4 dz4 hdz4.1 hdz4.2
  have hdz6 := hstep_dz 5 dz5 hdz5.1 hdz5.2
  have hdz7 := hstep_dz 6 dz6 hdz6.1 hdz6.2
  let dzp : Nat → Int | 0 => S | 1 => dz1 | 2 => dz2 | 3 => dz3 | 4 => dz4 | 5 => dz5 | 6 => dz6 | _ => dz7
  have hdzp : ∀ j ≤ 7, 0 ≤ (dzp j : ℝ) ∧ ‖dz‖ ^ j ≤ (dzp j : ℝ) / (S : ℝ) := by
    intro j hj
    interval_cases j
    · simp [dzp, div_self (ne_of_gt hS), le_of_lt hS]
    · exact hdz1
    · exact hdz2
    · exact hdz3
    · exact hdz4
    · exact hdz5
    · exact hdz6
    · exact hdz7
  have hc3_ub := norm_toScaled_le hok_c3 rfl
  have hc3p1_ub := norm_toScaled_le hok_c3p1 rfl
  have hz2_ub := norm_toScaled_le hok_z2u rfl
  have s0 := buildP2Coeff9_sound 0 c3 z0 (fpPow z0 2).2.1 _ _ _ _ zp dzp R3 r2_ub r3_ub dz_quad
    hR3 hr2_nn hr3_nn hdz_q_nn hc3_ub.1 hc3p1_ub.1 hz2_ub.1 hp2.2 hp2.1
    (fun m hm => hzp m (by omega)) (fun j hj => hdzp j (by omega)) hdw2 hdw3 hdz_q hok0
  have s1 := buildP2Coeff9_sound 1 c3 z0 (fpPow z0 2).2.1 _ _ _ _ zp dzp R3 r2_ub r3_ub dz_quad
    hR3 hr2_nn hr3_nn hdz_q_nn hc3_ub.1 hc3p1_ub.1 hz2_ub.1 hp2.2 hp2.1
    (fun m hm => hzp m (by omega)) (fun j hj => hdzp j (by omega)) hdw2 hdw3 hdz_q hok1
  have s2 := buildP2Coeff9_sound 2 c3 z0 (fpPow z0 2).2.1 _ _ _ _ zp dzp R3 r2_ub r3_ub dz_quad
    hR3 hr2_nn hr3_nn hdz_q_nn hc3_ub.1 hc3p1_ub.1 hz2_ub.1 hp2.2 hp2.1
    (fun m hm => hzp m (by omega)) (fun j hj => hdzp j (by omega)) hdw2 hdw3 hdz_q hok2
  have s3 := buildP2Coeff9_sound 3 c3 z0 (fpPow z0 2).2.1 _ _ _ _ zp dzp R3 r2_ub r3_ub dz_quad
    hR3 hr2_nn hr3_nn hdz_q_nn hc3_ub.1 hc3p1_ub.1 hz2_ub.1 hp2.2 hp2.1
    (fun m hm => hzp m (by omega)) (fun j hj => hdzp j (by omega)) hdw2 hdw3 hdz_q hok3
  have s4 := buildP2Coeff9_sound 4 c3 z0 (fpPow z0 2).2.1 _ _ _ _ zp dzp R3 r2_ub r3_ub dz_quad
    hR3 hr2_nn hr3_nn hdz_q_nn hc3_ub.1 hc3p1_ub.1 hz2_ub.1 hp2.2 hp2.1
    (fun m hm => hzp m (by omega)) (fun j hj => hdzp j (by omega)) hdw2 hdw3 hdz_q hok4
  have s5 := buildP2Coeff9_sound 5 c3 z0 (fpPow z0 2).2.1 _ _ _ _ zp dzp R3 r2_ub r3_ub dz_quad
    hR3 hr2_nn hr3_nn hdz_q_nn hc3_ub.1 hc3p1_ub.1 hz2_ub.1 hp2.2 hp2.1
    (fun m hm => hzp m (by omega)) (fun j hj => hdzp j (by omega)) hdw2 hdw3 hdz_q hok5
  set cf := fun k => buildP2Coeff9 k c3 (GInt.add ⟨S, 0⟩ c3) (fpPow z0 2).2.1
    (normUpperChecked c3).2 (normUpperChecked (GInt.add ⟨S, 0⟩ c3)).2 (normUpperChecked (fpPow z0 2).2.1).2
    (fpPow z0 2).2.2 zp dzp R3 r2_ub r3_ub dz_quad
  have hres_rem : res.2.2.2.2 = (cf 0).2.2.2.2 + (cf 1).2.2.2.2 + (cf 2).2.2.2.2 + (cf 3).2.2.2.2 + (cf 4).2.2.2.2 + (cf 5).2.2.2.2 := by
    dsimp only [res]; rw [hres_eq]
  have hres_c : res.2.1 = [(cf 0).2.1, (cf 1).2.1, (cf 2).2.1, (cf 3).2.1, (cf 4).2.1, (cf 5).2.1] := by
    dsimp only [res]; rw [hres_eq]
  have hres_d2 : res.2.2.1 = [(cf 0).2.2.1, (cf 1).2.2.1, (cf 2).2.2.1, (cf 3).2.2.1, (cf 4).2.2.1, (cf 5).2.2.1] := by
    dsimp only [res]; rw [hres_eq]
  have hres_d3 : res.2.2.2.1 = [(cf 0).2.2.2.1, (cf 1).2.2.2.1, (cf 2).2.2.2.1, (cf 3).2.2.2.1, (cf 4).2.2.2.1, (cf 5).2.2.2.1] := by
    dsimp only [res]; rw [hres_eq]
  refine ⟨by rw [hres_rem]; push_cast; linarith [s0.1, s1.1, s2.1, s3.1, s4.1, s5.1], ?_⟩
  have hQ2_eq : Q2_9 w2 w3 v =
      ∑ k ∈ Finset.range 6,
        ((((A0_9 k : ℝ) : ℂ) * (z0.toScaled + dz) ^ k + ((A1_9 k : ℝ) : ℂ) * (1 + w3) * (z0.toScaled + dz) ^ (k + 1) +
          ((A2_9 k : ℝ) : ℂ) * w3 * (z0.toScaled + dz) ^ (k + 2)) * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k) * u ^ k := by
    have hzd : z0.toScaled + dz = w2⁻¹ := by dsimp only [dz]; ring
    rw [hzd]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, A0_9, A1_9, A2_9]
    unfold Q2_9 Q1_9 J0_9 J1_9 J2_9; dsimp only [v]
    push_cast; field_simp [hw2_ne]; ring
  set f : Nat → ℂ := fun k =>
    ((((A0_9 k : ℝ) : ℂ) * (z0.toScaled + dz) ^ k + ((A1_9 k : ℝ) : ℂ) * (1 + w3) * (z0.toScaled + dz) ^ (k + 1) +
      ((A2_9 k : ℝ) : ℂ) * w3 * (z0.toScaled + dz) ^ (k + 2)) * (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) ^ k -
     ((cf k).2.1.toScaled + (cf k).2.2.1.toScaled * dw2 + (cf k).2.2.2.1.toScaled * dw3))
  have hdiff : Q2_9 w2 w3 v - (polyEvalC res.2.1 u + polyEvalC res.2.2.1 u * dw2 + polyEvalC res.2.2.2.1 u * dw3) =
      f 0 + f 1 * u + f 2 * u ^ 2 + f 3 * u ^ 3 + f 4 * u ^ 4 + f 5 * u ^ 5 := by
    rw [hQ2_eq, hres_c, hres_d2, hres_d3]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [polyEvalC_len6, polyEvalC_len6, polyEvalC_len6]
    dsimp only [f]; ring
  rw [hdiff]
  have t0 := norm_add_le (f 0 + f 1 * u + f 2 * u ^ 2 + f 3 * u ^ 3 + f 4 * u ^ 4) (f 5 * u ^ 5)
  have t1 := norm_add_le (f 0 + f 1 * u + f 2 * u ^ 2 + f 3 * u ^ 3) (f 4 * u ^ 4)
  have t2 := norm_add_le (f 0 + f 1 * u + f 2 * u ^ 2) (f 3 * u ^ 3)
  have t3 := norm_add_le (f 0 + f 1 * u) (f 2 * u ^ 2)
  have t4 := norm_add_le (f 0) (f 1 * u)
  simp only [norm_mul, norm_pow, hu, one_pow, mul_one] at t0 t1 t2 t3 t4
  have hsum : (res.2.2.2.2 : ℝ) / (S : ℝ) =
      ((cf 0).2.2.2.2 : ℝ) / (S : ℝ) + ((cf 1).2.2.2.2 : ℝ) / (S : ℝ) +
      ((cf 2).2.2.2.2 : ℝ) / (S : ℝ) + ((cf 3).2.2.2.2 : ℝ) / (S : ℝ) +
      ((cf 4).2.2.2.2 : ℝ) / (S : ℝ) + ((cf 5).2.2.2.2 : ℝ) / (S : ℝ) := by
    rw [hres_rem]; push_cast; ring
  linarith [s0.2, s1.2, s2.2, s3.2, s4.2, s5.2]

-- ============================================================================
-- PART 3: EXACT `buildQ3Pure_9` SOUNDNESS (QUADRATIC IN `w_3⁻¹`!)
-- ============================================================================

set_option maxHeartbeats 800000 in
private lemma buildQ3PureCoeff9_sound (k : Nat) (c2 c2p1 z0 z0_2 : GInt)
    (c2_ub z0_ub z0_2_ub e_z0_2 r2_ub r3_ub dz_max dz_quad dz_sq : Int)
    {dw2 dw3 dz : ℂ}
    (hc2p1_eq : c2p1 = GInt.add ⟨S, 0⟩ c2)
    (hr2_nn : 0 ≤ r2_ub) (hr3_nn : 0 ≤ r3_ub)
    (hc2_ub : ‖c2.toScaled‖ ≤ (c2_ub : ℝ) / (S : ℝ))
    (hz0_ub : ‖z0.toScaled‖ ≤ (z0_ub : ℝ) / (S : ℝ))
    (hz0_2_ub : ‖z0_2.toScaled‖ ≤ (z0_2_ub : ℝ) / (S : ℝ))
    (he_z0_2_nn : 0 ≤ (e_z0_2 : ℝ))
    (he_z0_2 : ‖z0_2.toScaled - z0.toScaled ^ 2‖ ≤ (e_z0_2 : ℝ) / (S : ℝ))
    (hdw2 : ‖dw2‖ ≤ (r2_ub : ℝ) / (S : ℝ)) (hdw3 : ‖dw3‖ ≤ (r3_ub : ℝ) / (S : ℝ))
    (hdz_max : ‖dz‖ ≤ (dz_max : ℝ) / (S : ℝ))
    (hdz_quad : ‖dz + dw3 * z0.toScaled ^ 2‖ ≤ (dz_quad : ℝ) / (S : ℝ))
    (hdz_sq : ‖dz‖ ^ 2 ≤ (dz_sq : ℝ) / (S : ℝ))
    (hok : (buildQ3PureCoeff9 k c2 c2p1 z0 z0_2 c2_ub z0_ub z0_2_ub e_z0_2 r2_ub r3_ub dz_max dz_quad dz_sq).1 = true) :
    let res := buildQ3PureCoeff9 k c2 c2p1 z0 z0_2 c2_ub z0_ub z0_2_ub e_z0_2 r2_ub r3_ub dz_max dz_quad dz_sq
    let w2 := c2.toScaled + dw2
    let z := z0.toScaled + dz
    let exactCoeff : ℂ :=
      ((A0_9 k : ℝ) : ℂ) + ((A1_9 k : ℝ) : ℂ) * (1 + w2) * z + ((A2_9 k : ℝ) : ℂ) * w2 * z ^ 2
    0 ≤ (res.2.2.2.2 : ℝ) ∧
    ‖exactCoeff - (res.2.1.toScaled + res.2.2.1.toScaled * dw2 + res.2.2.2.1.toScaled * dw3)‖ ≤
      (res.2.2.2.2 : ℝ) / (S : ℝ) := by
  intro res w2 z exactCoeff
  have hS := S_pos_R
  have hSI := S_pos_I'
  have hSC := S_ne_C
  subst hc2p1_eq
  set a0 := A0_9 k; set a1 := A1_9 k; set a2 := A2_9 k
  set a1_abs : Int := Int.ofNat a1.natAbs
  set a2_abs : Int := Int.ofNat a2.natAbs
  have ha1_abs : ‖((a1 : ℝ) : ℂ)‖ = (a1_abs : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have ha2_abs : ‖((a2 : ℝ) : ℂ)‖ = (a2_abs : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have ha1_nn : (0 : ℝ) ≤ (a1_abs : ℝ) := int_cast_nn' (Int.natCast_nonneg _)
  have ha2_nn : (0 : ℝ) ≤ (a2_abs : ℝ) := int_cast_nn' (Int.natCast_nonneg _)
  have hc2_nn : (0 : ℝ) ≤ (c2_ub : ℝ) := by
    have := (norm_nonneg c2.toScaled).trans hc2_ub; rw [le_div_iff₀ hS] at this; linarith
  have hz0_nn : (0 : ℝ) ≤ (z0_ub : ℝ) := by
    have := (norm_nonneg z0.toScaled).trans hz0_ub; rw [le_div_iff₀ hS] at this; linarith
  have hz0_2_nn : (0 : ℝ) ≤ (z0_2_ub : ℝ) := by
    have := (norm_nonneg z0_2.toScaled).trans hz0_2_ub; rw [le_div_iff₀ hS] at this; linarith
  have hdz_max_nn : (0 : ℝ) ≤ (dz_max : ℝ) := by
    have := (norm_nonneg dz).trans hdz_max; rw [le_div_iff₀ hS] at this; linarith
  have hdz_sq_nn : (0 : ℝ) ≤ (dz_sq : ℝ) := by
    have := (sq_nonneg ‖dz‖).trans hdz_sq; rw [le_div_iff₀ hS] at this; linarith
  have hc2p1_toS : (GInt.add ⟨S, 0⟩ c2).toScaled = 1 + c2.toScaled := by
    unfold GInt.toScaled; rw [GInt.toComplex_add]
    have h1 : (⟨S, 0⟩ : GInt).toComplex = (S : ℂ) := by simp [GInt.toComplex]
    rw [h1]; field_simp [hSC]
  have hscale_toS : ∀ (w : Int) (g : GInt), (GInt.scale w g).toScaled = ((w : ℝ) : ℂ) * g.toScaled := by
    intro w g; unfold GInt.toScaled; rw [GInt.toComplex_scale]; ring
  have hadd_toS : ∀ a b : GInt, (GInt.add a b).toScaled = a.toScaled + b.toScaled := by
    intro a b; unfold GInt.toScaled; rw [GInt.toComplex_add]; ring
  set t0_ex : ℂ := ((a0 : ℝ) : ℂ) + ((a1 : ℝ) : ℂ) * (1 + c2.toScaled) * z0.toScaled + ((a2 : ℝ) : ℂ) * c2.toScaled * z0.toScaled ^ 2
  set g2_ex : ℂ := ((a1 : ℝ) : ℂ) * z0.toScaled + ((a2 : ℝ) : ℂ) * z0.toScaled ^ 2
  set t1_ex : ℂ := ((a1 : ℝ) : ℂ) * (1 + c2.toScaled) + 2 * ((a2 : ℝ) : ℂ) * c2.toScaled * z0.toScaled
  set g3_ex : ℂ := -t1_ex * z0.toScaled ^ 2
  set b1_ex : ℂ := ((a1 : ℝ) : ℂ) + 2 * ((a2 : ℝ) : ℂ) * z0.toScaled
  have hex_decomp : exactCoeff =
      t0_ex + g2_ex * dw2 + g3_ex * dw3 +
      t1_ex * (dz + dw3 * z0.toScaled ^ 2) +
      ((a2 : ℝ) : ℂ) * c2.toScaled * dz ^ 2 +
      b1_ex * dw2 * dz +
      ((a2 : ℝ) : ℂ) * dw2 * dz ^ 2 := by
    dsimp only [exactCoeff, t0_ex, g2_ex, t1_ex, g3_ex, b1_ex, w2, z]; ring
  set t0 := GInt.add (GInt.add ⟨a0 * S, 0⟩ (GInt.scale a1 (fpMul (GInt.add ⟨S, 0⟩ c2) z0))) (GInt.scale a2 (fpMul c2 z0_2))
  set g2 := GInt.add (GInt.scale a1 z0) (GInt.scale a2 z0_2)
  set t1 := GInt.add (GInt.scale a1 (GInt.add ⟨S, 0⟩ c2)) (GInt.scale (2 * a2) (fpMul c2 z0))
  set g3 := fpMul (GInt.scale (-1) t1) z0_2
  have hok_t1 : (normUpperChecked t1).1 = true := hok
  have hn_t1 := norm_toScaled_le hok_t1 rfl
  set t1_ub := (normUpperChecked t1).2
  set t1_err : Int := 2 * a2_abs * 2
  have ht0_err : ‖t0.toScaled - t0_ex‖ ≤ ((a1_abs * 2 + a2_abs * (cdiv (c2_ub * e_z0_2) S + 2) : Int) : ℝ) / (S : ℝ) := by
    have h1 : t0.toScaled - t0_ex =
        ((a1 : ℝ) : ℂ) * ((fpMul (GInt.add ⟨S, 0⟩ c2) z0).toScaled - (GInt.add ⟨S, 0⟩ c2).toScaled * z0.toScaled) +
        ((a2 : ℝ) : ℂ) * (((fpMul c2 z0_2).toScaled - c2.toScaled * z0_2.toScaled) +
          c2.toScaled * (z0_2.toScaled - z0.toScaled ^ 2)) := by
      dsimp only [t0, t0_ex]
      rw [hadd_toS, hadd_toS, hscale_toS, hscale_toS, hc2p1_toS]
      have ha0 : (⟨a0 * S, 0⟩ : GInt).toScaled = ((a0 : ℝ) : ℂ) := by
        simp [GInt.toScaled, GInt.toComplex, mul_div_cancel_right₀ _ hSC]
      rw [ha0]; ring
    rw [h1]
    have htri := norm_add_le
      (((a1 : ℝ) : ℂ) * ((fpMul (GInt.add ⟨S, 0⟩ c2) z0).toScaled - (GInt.add ⟨S, 0⟩ c2).toScaled * z0.toScaled))
      (((a2 : ℝ) : ℂ) * (((fpMul c2 z0_2).toScaled - c2.toScaled * z0_2.toScaled) +
        c2.toScaled * (z0_2.toScaled - z0.toScaled ^ 2)))
    have hb1 : ‖((a1 : ℝ) : ℂ) * ((fpMul (GInt.add ⟨S, 0⟩ c2) z0).toScaled - (GInt.add ⟨S, 0⟩ c2).toScaled * z0.toScaled)‖ ≤
        ((a1_abs * 2 : Int) : ℝ) / (S : ℝ) := by
      rw [norm_mul, ha1_abs]
      calc _ ≤ (a1_abs : ℝ) * ((2 : ℝ) / (S : ℝ)) := mul_le_mul_of_nonneg_left (fpMul_err _ _) ha1_nn
        _ = _ := by push_cast; ring
    have hb2 : ‖((a2 : ℝ) : ℂ) * (((fpMul c2 z0_2).toScaled - c2.toScaled * z0_2.toScaled) +
        c2.toScaled * (z0_2.toScaled - z0.toScaled ^ 2))‖ ≤
        ((a2_abs * (cdiv (c2_ub * e_z0_2) S + 2) : Int) : ℝ) / (S : ℝ) := by
      rw [norm_mul, ha2_abs]
      have hcdv := cdiv_ge_div (a := c2_ub * e_z0_2) hSI
      have hin : ‖((fpMul c2 z0_2).toScaled - c2.toScaled * z0_2.toScaled) +
          c2.toScaled * (z0_2.toScaled - z0.toScaled ^ 2)‖ ≤
          ((cdiv (c2_ub * e_z0_2) S + 2 : Int) : ℝ) / (S : ℝ) := by
        have htr := norm_add_le ((fpMul c2 z0_2).toScaled - c2.toScaled * z0_2.toScaled)
          (c2.toScaled * (z0_2.toScaled - z0.toScaled ^ 2))
        have hm1 := fpMul_err c2 z0_2
        have hm2 : ‖c2.toScaled * (z0_2.toScaled - z0.toScaled ^ 2)‖ ≤ ((c2_ub : ℝ) * (e_z0_2 : ℝ) / (S : ℝ)) / (S : ℝ) := by
          rw [norm_mul]
          calc _ ≤ ((c2_ub : ℝ) / (S : ℝ)) * ((e_z0_2 : ℝ) / (S : ℝ)) :=
                mul_le_mul hc2_ub he_z0_2 (norm_nonneg _) (div_nonneg hc2_nn (le_of_lt hS))
            _ = _ := by ring
        push_cast at hcdv ⊢; rw [add_div]
        linarith [div_le_div_of_nonneg_right hcdv (le_of_lt hS)]
      calc _ ≤ (a2_abs : ℝ) * (((cdiv (c2_ub * e_z0_2) S + 2 : Int) : ℝ) / (S : ℝ)) :=
            mul_le_mul_of_nonneg_left hin ha2_nn
        _ = _ := by push_cast; ring
    push_cast at htri hb1 hb2 ⊢; rw [add_div]; linarith
  have hg2_err : ‖(g2_ex - g2.toScaled) * dw2‖ ≤ (cdiv (a2_abs * e_z0_2 * r2_ub) S : ℝ) / (S : ℝ) := by
    have hdiff : g2_ex - g2.toScaled = -(((a2 : ℝ) : ℂ) * (z0_2.toScaled - z0.toScaled ^ 2)) := by
      dsimp only [g2, g2_ex]; rw [hadd_toS, hscale_toS, hscale_toS]; ring
    rw [hdiff, norm_mul, norm_neg, norm_mul, ha2_abs]
    have hcdv := cdiv_ge_div (a := a2_abs * e_z0_2 * r2_ub) hSI
    have h1 : (a2_abs : ℝ) * ‖z0_2.toScaled - z0.toScaled ^ 2‖ ≤ (a2_abs : ℝ) * ((e_z0_2 : ℝ) / (S : ℝ)) :=
      mul_le_mul_of_nonneg_left he_z0_2 ha2_nn
    calc _ ≤ ((a2_abs : ℝ) * ((e_z0_2 : ℝ) / (S : ℝ))) * ((r2_ub : ℝ) / (S : ℝ)) :=
          mul_le_mul h1 hdw2 (norm_nonneg dw2) (mul_nonneg ha2_nn (div_nonneg he_z0_2_nn (le_of_lt hS)))
      _ = (((a2_abs * e_z0_2 * r2_ub : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right hcdv (le_of_lt hS)
  have ht1_err : ‖t1.toScaled - t1_ex‖ ≤ (t1_err : ℝ) / (S : ℝ) := by
    have hdiff : t1.toScaled - t1_ex = (2 : ℂ) * ((a2 : ℝ) : ℂ) * ((fpMul c2 z0).toScaled - c2.toScaled * z0.toScaled) := by
      dsimp only [t1, t1_ex]; rw [hadd_toS, hscale_toS, hscale_toS, hc2p1_toS]; push_cast; ring
    rw [hdiff, norm_mul, norm_mul, ha2_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc _ ≤ (2 * (a2_abs : ℝ)) * ((2 : ℝ) / (S : ℝ)) := mul_le_mul_of_nonneg_left (fpMul_err c2 z0) (by positivity)
      _ = (t1_err : ℝ) / (S : ℝ) := by dsimp [t1_err]; push_cast; ring
  have ht1_ex_le : ‖t1_ex‖ ≤ ((t1_ub + t1_err : Int) : ℝ) / (S : ℝ) := by
    have htri := norm_sub_le t1.toScaled (t1.toScaled - t1_ex)
    rw [sub_sub_cancel] at htri; push_cast; rw [add_div]; linarith [hn_t1.1, ht1_err]
  have ht1_err_nn : (0 : ℝ) ≤ (t1_err : ℝ) := by dsimp [t1_err]; push_cast; positivity
  set g3_err : Int := cdiv (t1_err * z0_2_ub + (t1_ub + t1_err) * e_z0_2) S + 2
  have hg3_err_raw : ‖g3.toScaled - g3_ex‖ ≤ (g3_err : ℝ) / (S : ℝ) := by
    have hneg_t1 : (GInt.scale (-1) t1).toScaled = -t1.toScaled := by
      rw [hscale_toS]; push_cast; ring
    have hsplit : g3.toScaled - g3_ex =
        (g3.toScaled - (GInt.scale (-1) t1).toScaled * z0_2.toScaled) +
        (-(t1.toScaled - t1_ex) * z0_2.toScaled) +
        (-t1_ex * (z0_2.toScaled - z0.toScaled ^ 2)) := by
      dsimp only [g3, g3_ex]; rw [hneg_t1]; ring
    rw [hsplit]
    have h1 := fpMul_err (GInt.scale (-1) t1) z0_2
    have h2 : ‖-(t1.toScaled - t1_ex) * z0_2.toScaled‖ ≤ ((t1_err : ℝ) * (z0_2_ub : ℝ) / (S : ℝ)) / (S : ℝ) := by
      rw [norm_mul, norm_neg]
      calc _ ≤ ((t1_err : ℝ) / (S : ℝ)) * ((z0_2_ub : ℝ) / (S : ℝ)) :=
            mul_le_mul ht1_err hz0_2_ub (norm_nonneg _) (div_nonneg ht1_err_nn (le_of_lt hS))
        _ = _ := by ring
    have h3 : ‖-t1_ex * (z0_2.toScaled - z0.toScaled ^ 2)‖ ≤
        (((t1_ub + t1_err : Int) : ℝ) * (e_z0_2 : ℝ) / (S : ℝ)) / (S : ℝ) := by
      rw [norm_mul, norm_neg]
      calc _ ≤ (((t1_ub + t1_err : Int) : ℝ) / (S : ℝ)) * ((e_z0_2 : ℝ) / (S : ℝ)) :=
            mul_le_mul ht1_ex_le he_z0_2 (norm_nonneg _) (div_nonneg (by push_cast; linarith [hn_t1.2, ht1_err_nn]) (le_of_lt hS))
        _ = _ := by ring
    have hcdv := cdiv_ge_div (a := t1_err * z0_2_ub + (t1_ub + t1_err) * e_z0_2) hSI
    have htri1 := norm_add_le
      ((g3.toScaled - (GInt.scale (-1) t1).toScaled * z0_2.toScaled) + (-(t1.toScaled - t1_ex) * z0_2.toScaled))
      (-t1_ex * (z0_2.toScaled - z0.toScaled ^ 2))
    have htri2 := norm_add_le
      (g3.toScaled - (GInt.scale (-1) t1).toScaled * z0_2.toScaled)
      (-(t1.toScaled - t1_ex) * z0_2.toScaled)
    dsimp only [g3_err]; push_cast at hcdv h3 ⊢; rw [add_div]
    have hsum : ((t1_err : ℝ) * (z0_2_ub : ℝ) / (S : ℝ)) / (S : ℝ) +
        (((t1_ub : ℝ) + (t1_err : ℝ)) * (e_z0_2 : ℝ) / (S : ℝ)) / (S : ℝ) =
        (((t1_err : ℝ) * (z0_2_ub : ℝ) + ((t1_ub : ℝ) + (t1_err : ℝ)) * (e_z0_2 : ℝ)) / (S : ℝ)) / (S : ℝ) := by ring
    linarith [div_le_div_of_nonneg_right hcdv (le_of_lt hS)]
  have hg3_err_nn : (0 : ℝ) ≤ (g3_err : ℝ) := by
    have h := (norm_nonneg _).trans hg3_err_raw; rw [le_div_iff₀ hS] at h; linarith
  have hg3_err : ‖(g3_ex - g3.toScaled) * dw3‖ ≤ (cdiv (g3_err * r3_ub) S : ℝ) / (S : ℝ) := by
    rw [norm_mul, norm_sub_rev]
    have hcdv := cdiv_ge_div (a := g3_err * r3_ub) hSI
    calc _ ≤ ((g3_err : ℝ) / (S : ℝ)) * ((r3_ub : ℝ) / (S : ℝ)) :=
          mul_le_mul hg3_err_raw hdw3 (norm_nonneg dw3) (div_nonneg hg3_err_nn (le_of_lt hS))
      _ = (((g3_err * r3_ub : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right hcdv (le_of_lt hS)
  have hrem_q : ‖t1_ex * (dz + dw3 * z0.toScaled ^ 2)‖ ≤ (cdiv ((t1_ub + t1_err) * dz_quad) S : ℝ) / (S : ℝ) := by
    rw [norm_mul]
    have hcdv := cdiv_ge_div (a := (t1_ub + t1_err) * dz_quad) hSI
    calc _ ≤ (((t1_ub + t1_err : Int) : ℝ) / (S : ℝ)) * ((dz_quad : ℝ) / (S : ℝ)) :=
          mul_le_mul ht1_ex_le hdz_quad (norm_nonneg _) (div_nonneg (by push_cast; linarith [hn_t1.2, ht1_err_nn]) (le_of_lt hS))
      _ = ((((t1_ub + t1_err) * dz_quad : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right hcdv (le_of_lt hS)
  have hrem_s : ‖((a2 : ℝ) : ℂ) * c2.toScaled * dz ^ 2‖ ≤ (cdiv (a2_abs * c2_ub * dz_sq) S : ℝ) / (S : ℝ) := by
    rw [norm_mul, norm_mul, norm_pow, ha2_abs]
    have hcdv := cdiv_ge_div (a := a2_abs * c2_ub * dz_sq) hSI
    have h1 : (a2_abs : ℝ) * ‖c2.toScaled‖ ≤ (a2_abs : ℝ) * ((c2_ub : ℝ) / (S : ℝ)) :=
      mul_le_mul_of_nonneg_left hc2_ub ha2_nn
    calc _ ≤ ((a2_abs : ℝ) * ((c2_ub : ℝ) / (S : ℝ))) * ((dz_sq : ℝ) / (S : ℝ)) :=
          mul_le_mul h1 hdz_sq (sq_nonneg _) (mul_nonneg ha2_nn (div_nonneg hc2_nn (le_of_lt hS)))
      _ = (((a2_abs * c2_ub * dz_sq : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right hcdv (le_of_lt hS)
  set b1_ub : Int := a1_abs * S + 2 * a2_abs * z0_ub
  have hb1_le : ‖b1_ex‖ ≤ (b1_ub : ℝ) / (S : ℝ) := by
    have htri := norm_add_le ((a1 : ℝ) : ℂ) (2 * ((a2 : ℝ) : ℂ) * z0.toScaled)
    rw [ha1_abs, norm_mul, norm_mul, ha2_abs, show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
    have h2 : 2 * (a2_abs : ℝ) * ‖z0.toScaled‖ ≤ 2 * (a2_abs : ℝ) * ((z0_ub : ℝ) / (S : ℝ)) :=
      mul_le_mul_of_nonneg_left hz0_ub (by positivity)
    have hrew : (a1_abs : ℝ) + 2 * (a2_abs : ℝ) * ((z0_ub : ℝ) / (S : ℝ)) = (b1_ub : ℝ) / (S : ℝ) := by
      dsimp [b1_ub]; push_cast; field_simp [ne_of_gt hS]
    linarith
  have hb1_nn : (0 : ℝ) ≤ (b1_ub : ℝ) := by
    have h := (norm_nonneg b1_ex).trans hb1_le; rw [le_div_iff₀ hS] at h; linarith
  have hrem_c1 : ‖b1_ex * dw2 * dz‖ ≤ (cdiv (cdiv (b1_ub * r2_ub) S * dz_max) S : ℝ) / (S : ℝ) := by
    rw [norm_mul, norm_mul]
    have hcdv1 := cdiv_ge_div (a := b1_ub * r2_ub) hSI
    have hcdv2 := cdiv_ge_div (a := cdiv (b1_ub * r2_ub) S * dz_max) hSI
    have h1 : ‖b1_ex‖ * ‖dw2‖ ≤ (cdiv (b1_ub * r2_ub) S : ℝ) / (S : ℝ) := by
      calc _ ≤ ((b1_ub : ℝ) / (S : ℝ)) * ((r2_ub : ℝ) / (S : ℝ)) :=
            mul_le_mul hb1_le hdw2 (norm_nonneg dw2) (div_nonneg hb1_nn (le_of_lt hS))
        _ = (((b1_ub * r2_ub : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
        _ ≤ _ := div_le_div_of_nonneg_right hcdv1 (le_of_lt hS)
    have h1_nn : (0 : ℝ) ≤ (cdiv (b1_ub * r2_ub) S : ℝ) := by
      have h := (mul_nonneg (norm_nonneg b1_ex) (norm_nonneg dw2)).trans h1; rw [le_div_iff₀ hS] at h; linarith
    calc _ ≤ ((cdiv (b1_ub * r2_ub) S : ℝ) / (S : ℝ)) * ((dz_max : ℝ) / (S : ℝ)) :=
          mul_le_mul h1 hdz_max (norm_nonneg dz) (div_nonneg h1_nn (le_of_lt hS))
      _ = (((cdiv (b1_ub * r2_ub) S * dz_max : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right hcdv2 (le_of_lt hS)
  have hrem_c2 : ‖((a2 : ℝ) : ℂ) * dw2 * dz ^ 2‖ ≤ (cdiv (a2_abs * r2_ub * dz_sq) S : ℝ) / (S : ℝ) := by
    rw [norm_mul, norm_mul, norm_pow, ha2_abs]
    have hcdv := cdiv_ge_div (a := a2_abs * r2_ub * dz_sq) hSI
    have h1 : (a2_abs : ℝ) * ‖dw2‖ ≤ (a2_abs : ℝ) * ((r2_ub : ℝ) / (S : ℝ)) :=
      mul_le_mul_of_nonneg_left hdw2 ha2_nn
    calc _ ≤ ((a2_abs : ℝ) * ((r2_ub : ℝ) / (S : ℝ))) * ((dz_sq : ℝ) / (S : ℝ)) :=
          mul_le_mul h1 hdz_sq (sq_nonneg _) (mul_nonneg ha2_nn (div_nonneg (int_cast_nn' hr2_nn) (le_of_lt hS)))
      _ = (((a2_abs * r2_ub * dz_sq : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right hcdv (le_of_lt hS)
  have hnorm_total : ‖exactCoeff - (res.2.1.toScaled + res.2.2.1.toScaled * dw2 + res.2.2.2.1.toScaled * dw3)‖ ≤
      (res.2.2.2.2 : ℝ) / (S : ℝ) := by
    have hr1 : res.2.1 = t0 := rfl
    have hr2 : res.2.2.1 = g2 := rfl
    have hr3 : res.2.2.2.1 = g3 := rfl
    rw [hr1, hr2, hr3]
    have hrew : exactCoeff - (t0.toScaled + g2.toScaled * dw2 + g3.toScaled * dw3) =
        (t0_ex - t0.toScaled) + (g2_ex - g2.toScaled) * dw2 + (g3_ex - g3.toScaled) * dw3 +
        t1_ex * (dz + dw3 * z0.toScaled ^ 2) + ((a2 : ℝ) : ℂ) * c2.toScaled * dz ^ 2 +
        b1_ex * dw2 * dz + ((a2 : ℝ) : ℂ) * dw2 * dz ^ 2 := by rw [hex_decomp]; ring
    rw [hrew]
    have n1 := norm_add_le ((t0_ex - t0.toScaled) + (g2_ex - g2.toScaled) * dw2 + (g3_ex - g3.toScaled) * dw3 +
        t1_ex * (dz + dw3 * z0.toScaled ^ 2) + ((a2 : ℝ) : ℂ) * c2.toScaled * dz ^ 2 + b1_ex * dw2 * dz)
        (((a2 : ℝ) : ℂ) * dw2 * dz ^ 2)
    have n2 := norm_add_le ((t0_ex - t0.toScaled) + (g2_ex - g2.toScaled) * dw2 + (g3_ex - g3.toScaled) * dw3 +
        t1_ex * (dz + dw3 * z0.toScaled ^ 2) + ((a2 : ℝ) : ℂ) * c2.toScaled * dz ^ 2) (b1_ex * dw2 * dz)
    have n3 := norm_add_le ((t0_ex - t0.toScaled) + (g2_ex - g2.toScaled) * dw2 + (g3_ex - g3.toScaled) * dw3 +
        t1_ex * (dz + dw3 * z0.toScaled ^ 2)) (((a2 : ℝ) : ℂ) * c2.toScaled * dz ^ 2)
    have n4 := norm_add_le ((t0_ex - t0.toScaled) + (g2_ex - g2.toScaled) * dw2 + (g3_ex - g3.toScaled) * dw3)
        (t1_ex * (dz + dw3 * z0.toScaled ^ 2))
    have n5 := norm_add_le ((t0_ex - t0.toScaled) + (g2_ex - g2.toScaled) * dw2) ((g3_ex - g3.toScaled) * dw3)
    have n6 := norm_add_le (t0_ex - t0.toScaled) ((g2_ex - g2.toScaled) * dw2)
    have ht0_rev : ‖t0_ex - t0.toScaled‖ ≤ ((a1_abs * 2 + a2_abs * (cdiv (c2_ub * e_z0_2) S + 2) : Int) : ℝ) / (S : ℝ) := by
      rw [norm_sub_rev]; exact ht0_err
    have hsum : (res.2.2.2.2 : ℝ) / (S : ℝ) =
        ((a1_abs * 2 + a2_abs * (cdiv (c2_ub * e_z0_2) S + 2) : Int) : ℝ) / (S : ℝ) +
        (cdiv (a2_abs * e_z0_2 * r2_ub) S : ℝ) / (S : ℝ) +
        (cdiv (g3_err * r3_ub) S : ℝ) / (S : ℝ) +
        (cdiv ((t1_ub + t1_err) * dz_quad) S : ℝ) / (S : ℝ) +
        (cdiv (a2_abs * c2_ub * dz_sq) S : ℝ) / (S : ℝ) +
        (cdiv (cdiv (b1_ub * r2_ub) S * dz_max) S : ℝ) / (S : ℝ) +
        (cdiv (a2_abs * r2_ub * dz_sq) S : ℝ) / (S : ℝ) := by
      have hres4 : res.2.2.2.2 =
          (a1_abs * 2 + a2_abs * (cdiv (c2_ub * e_z0_2) S + 2)) +
          cdiv (a2_abs * e_z0_2 * r2_ub) S + cdiv (g3_err * r3_ub) S +
          cdiv ((t1_ub + t1_err) * dz_quad) S + cdiv (a2_abs * c2_ub * dz_sq) S +
          cdiv (cdiv (b1_ub * r2_ub) S * dz_max) S + cdiv (a2_abs * r2_ub * dz_sq) S := rfl
      rw [hres4]; push_cast; ring
    linarith
  have hrem_nn : 0 ≤ (res.2.2.2.2 : ℝ) := by
    have h := (norm_nonneg _).trans hnorm_total; rw [le_div_iff₀ hS] at h; linarith
  exact ⟨hrem_nn, hnorm_total⟩

set_option maxHeartbeats 800000 in
lemma buildQ3Pure_9_sound (c2 c3 : GInt) (r2_ub r3_ub r3_min : Int)
    (hr2_nn : 0 ≤ r2_ub) (hr3_nn : 0 ≤ r3_ub)
    {dw2 dw3 u : ℂ} (hdw2 : ‖dw2‖ ≤ (r2_ub : ℝ) / (S : ℝ)) (hdw3 : ‖dw3‖ ≤ (r3_ub : ℝ) / (S : ℝ))
    (hw3_min : (r3_min : ℝ) / (S : ℝ) ≤ ‖c3.toScaled + dw3‖) (hu : ‖u‖ = 1)
    (hok : (buildQ3Pure_9 c2 c3 r2_ub r3_ub r3_min).1 = true) :
    let res := buildQ3Pure_9 c2 c3 r2_ub r3_ub r3_min
    let w2 := c2.toScaled + dw2
    let w3 := c3.toScaled + dw3
    0 ≤ (res.2.2.2.2 : ℝ) ∧
    ‖Q1_9 w3⁻¹ (w2 / w3) u - (polyEvalC res.2.1 u + polyEvalC res.2.2.1 u * dw2 + polyEvalC res.2.2.2.1 u * dw3)‖ ≤
      (res.2.2.2.2 : ℝ) / (S : ℝ) := by
  intro res w2 w3
  have hS := S_pos_R
  have hSI := S_pos_I'
  have hr3_pos : 0 < r3_min := by
    by_contra hle; push Not at hle
    have hfalse : (buildQ3Pure_9 c2 c3 r2_ub r3_ub r3_min).1 = false := by
      unfold buildQ3Pure_9; rw [if_pos hle]
    rw [hfalse] at hok; simp at hok
  have hres_eq : buildQ3Pure_9 c2 c3 r2_ub r3_ub r3_min =
      (let (ok_inv, z0, eta_ub) := approxInv c3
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
        [c0, c1, c2k, c3k, c4k, c5k], [d20, d21, d22, d23, d24, d25], [d30, d31, d32, d33, d34, d35],
        r0 + r1 + r2 + r3 + r4 + r5)) := by
    unfold buildQ3Pure_9; rw [if_neg (by omega)]
  rw [hres_eq] at hok; dsimp only at hok; simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok_inv, hok_z0⟩, hok_p2⟩, hok_z2⟩, hok_c2⟩, hok0⟩, hok1⟩, hok2⟩, hok3⟩, hok4⟩, hok5⟩
  have hw3_ne : w3 ≠ 0 := by
    intro h0; dsimp only [w3] at h0; rw [h0, norm_zero] at hw3_min
    have : (0 : ℝ) < (r3_min : ℝ) / (S : ℝ) := div_pos (Int.cast_pos.mpr hr3_pos) hS
    linarith
  set z0 := (approxInv c3).2.1
  set eta_ub := (approxInv c3).2.2
  have hinv := approxInv_sound hok_inv
  have hz0_ub := norm_toScaled_le hok_z0 rfl
  set z0_ub := (normUpperChecked z0).2
  set xi_ub := eta_ub + cdiv (r3_ub * z0_ub) S
  set dz_max := cdiv (xi_ub * S) r3_min
  set dz_quad := cdiv (eta_ub * z0_ub) S + cdiv (xi_ub * xi_ub) r3_min
  set dz_sq := cdiv (dz_max * dz_max) S
  set dz : ℂ := w3⁻¹ - z0.toScaled
  have hxi : ‖(1 : ℂ) - w3 * z0.toScaled‖ ≤ (xi_ub : ℝ) / (S : ℝ) := by
    have hrew : (1 : ℂ) - w3 * z0.toScaled = (1 - c3.toScaled * z0.toScaled) - dw3 * z0.toScaled := by
      dsimp only [w3]; ring
    rw [hrew]
    have htri := norm_sub_le (1 - c3.toScaled * z0.toScaled) (dw3 * z0.toScaled)
    have hcdv := cdiv_ge_div (a := r3_ub * z0_ub) hSI
    have hmul : ‖dw3 * z0.toScaled‖ ≤ (cdiv (r3_ub * z0_ub) S : ℝ) / (S : ℝ) := by
      rw [norm_mul]
      calc _ ≤ ((r3_ub : ℝ) / (S : ℝ)) * ((z0_ub : ℝ) / (S : ℝ)) :=
            mul_le_mul hdw3 hz0_ub.1 (norm_nonneg _) (div_nonneg (int_cast_nn' hr3_nn) (le_of_lt hS))
        _ = (((r3_ub * z0_ub : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
        _ ≤ _ := div_le_div_of_nonneg_right hcdv (le_of_lt hS)
    dsimp only [xi_ub]; push_cast; rw [add_div]; linarith [hinv.2, hmul]
  have hxi_nn : (0 : ℝ) ≤ (xi_ub : ℝ) := by
    have h := (norm_nonneg _).trans hxi; rw [le_div_iff₀ hS] at h; linarith
  have hr3_minR : (0 : ℝ) < (r3_min : ℝ) := Int.cast_pos.mpr hr3_pos
  have hdz_norm : ‖dz‖ ≤ (dz_max : ℝ) / (S : ℝ) := by
    have heq : dz = (1 - w3 * z0.toScaled) / w3 := by dsimp only [dz]; field_simp [hw3_ne]
    rw [heq, norm_div]
    have hcdv := cdiv_ge_div (a := xi_ub * S) hr3_pos
    calc ‖1 - w3 * z0.toScaled‖ / ‖w3‖
        ≤ ((xi_ub : ℝ) / (S : ℝ)) / ((r3_min : ℝ) / (S : ℝ)) :=
          div_le_div₀ (div_nonneg hxi_nn (le_of_lt hS)) hxi (div_pos hr3_minR hS) hw3_min
      _ = (((xi_ub * S : Int) : ℝ) / (r3_min : ℝ)) / (S : ℝ) := by push_cast; field_simp [ne_of_gt hS, ne_of_gt hr3_minR]
      _ ≤ (dz_max : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcdv (le_of_lt hS)
  have hdz_q : ‖dz + dw3 * z0.toScaled ^ 2‖ ≤ (dz_quad : ℝ) / (S : ℝ) := by
    have heq : dz + dw3 * z0.toScaled ^ 2 = (1 - c3.toScaled * z0.toScaled) * z0.toScaled +
        (1 - w3 * z0.toScaled) ^ 2 / w3 := by
      have h1 := inv_approx_decomp (w := w3) (c := c3.toScaled) (z0 := z0.toScaled) hw3_ne
      have hsub : w3 - c3.toScaled = dw3 := by dsimp only [w3]; ring
      rw [hsub] at h1; dsimp only [dz]; linear_combination h1
    rw [heq]
    have htri := norm_add_le ((1 - c3.toScaled * z0.toScaled) * z0.toScaled) ((1 - w3 * z0.toScaled) ^ 2 / w3)
    have hcdv1 := cdiv_ge_div (a := eta_ub * z0_ub) hSI
    have hcdv2 := cdiv_ge_div (a := xi_ub * xi_ub) hr3_pos
    have h1 : ‖(1 - c3.toScaled * z0.toScaled) * z0.toScaled‖ ≤ (cdiv (eta_ub * z0_ub) S : ℝ) / (S : ℝ) := by
      rw [norm_mul]
      calc _ ≤ ((eta_ub : ℝ) / (S : ℝ)) * ((z0_ub : ℝ) / (S : ℝ)) :=
            mul_le_mul hinv.2 hz0_ub.1 (norm_nonneg _) (div_nonneg hinv.1 (le_of_lt hS))
        _ = (((eta_ub * z0_ub : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
        _ ≤ _ := div_le_div_of_nonneg_right hcdv1 (le_of_lt hS)
    have h2 : ‖(1 - w3 * z0.toScaled) ^ 2 / w3‖ ≤ (cdiv (xi_ub * xi_ub) r3_min : ℝ) / (S : ℝ) := by
      rw [norm_div, norm_pow]
      have hsq : ‖1 - w3 * z0.toScaled‖ ^ 2 ≤ ((xi_ub : ℝ) / (S : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxi 2
      calc _ ≤ (((xi_ub : ℝ) / (S : ℝ)) ^ 2) / ((r3_min : ℝ) / (S : ℝ)) :=
            div_le_div₀ (sq_nonneg _) hsq (div_pos hr3_minR hS) hw3_min
        _ = (((xi_ub * xi_ub : Int) : ℝ) / (r3_min : ℝ)) / (S : ℝ) := by
            push_cast; field_simp [ne_of_gt hS, ne_of_gt hr3_minR]
        _ ≤ _ := div_le_div_of_nonneg_right hcdv2 (le_of_lt hS)
    dsimp only [dz_quad]; push_cast; rw [add_div]; linarith
  have hdz_sq : ‖dz‖ ^ 2 ≤ (dz_sq : ℝ) / (S : ℝ) := by
    have hcdv := cdiv_ge_div (a := dz_max * dz_max) hSI
    have hsq := pow_le_pow_left₀ (norm_nonneg dz) hdz_norm 2
    have hrew : ((dz_max : ℝ) / (S : ℝ)) ^ 2 = (((dz_max * dz_max : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by
      push_cast; ring
    exact hsq.trans (by rw [hrew]; exact div_le_div_of_nonneg_right hcdv (le_of_lt hS))
  have hp2 := fpPow_err z0 2 hok_p2
  have hz2_ub := norm_toScaled_le hok_z2 rfl
  have hc2_ub := norm_toScaled_le hok_c2 rfl
  have s0 := buildQ3PureCoeff9_sound 0 c2 _ z0 (fpPow z0 2).2.1 _ _ _ _ r2_ub r3_ub dz_max dz_quad dz_sq
    rfl hr2_nn hr3_nn hc2_ub.1 hz0_ub.1 hz2_ub.1 hp2.1 hp2.2 hdw2 hdw3 hdz_norm hdz_q hdz_sq hok0
  have s1 := buildQ3PureCoeff9_sound 1 c2 _ z0 (fpPow z0 2).2.1 _ _ _ _ r2_ub r3_ub dz_max dz_quad dz_sq
    rfl hr2_nn hr3_nn hc2_ub.1 hz0_ub.1 hz2_ub.1 hp2.1 hp2.2 hdw2 hdw3 hdz_norm hdz_q hdz_sq hok1
  have s2 := buildQ3PureCoeff9_sound 2 c2 _ z0 (fpPow z0 2).2.1 _ _ _ _ r2_ub r3_ub dz_max dz_quad dz_sq
    rfl hr2_nn hr3_nn hc2_ub.1 hz0_ub.1 hz2_ub.1 hp2.1 hp2.2 hdw2 hdw3 hdz_norm hdz_q hdz_sq hok2
  have s3 := buildQ3PureCoeff9_sound 3 c2 _ z0 (fpPow z0 2).2.1 _ _ _ _ r2_ub r3_ub dz_max dz_quad dz_sq
    rfl hr2_nn hr3_nn hc2_ub.1 hz0_ub.1 hz2_ub.1 hp2.1 hp2.2 hdw2 hdw3 hdz_norm hdz_q hdz_sq hok3
  have s4 := buildQ3PureCoeff9_sound 4 c2 _ z0 (fpPow z0 2).2.1 _ _ _ _ r2_ub r3_ub dz_max dz_quad dz_sq
    rfl hr2_nn hr3_nn hc2_ub.1 hz0_ub.1 hz2_ub.1 hp2.1 hp2.2 hdw2 hdw3 hdz_norm hdz_q hdz_sq hok4
  have s5 := buildQ3PureCoeff9_sound 5 c2 _ z0 (fpPow z0 2).2.1 _ _ _ _ r2_ub r3_ub dz_max dz_quad dz_sq
    rfl hr2_nn hr3_nn hc2_ub.1 hz0_ub.1 hz2_ub.1 hp2.1 hp2.2 hdw2 hdw3 hdz_norm hdz_q hdz_sq hok5
  set cf := fun k => buildQ3PureCoeff9 k c2 (GInt.add ⟨S, 0⟩ c2) z0 (fpPow z0 2).2.1
    (normUpperChecked c2).2 z0_ub (normUpperChecked (fpPow z0 2).2.1).2 (fpPow z0 2).2.2
    r2_ub r3_ub dz_max dz_quad dz_sq
  have hres_rem : res.2.2.2.2 = (cf 0).2.2.2.2 + (cf 1).2.2.2.2 + (cf 2).2.2.2.2 + (cf 3).2.2.2.2 + (cf 4).2.2.2.2 + (cf 5).2.2.2.2 := by
    dsimp only [res]; rw [hres_eq]
  have hres_c : res.2.1 = [(cf 0).2.1, (cf 1).2.1, (cf 2).2.1, (cf 3).2.1, (cf 4).2.1, (cf 5).2.1] := by
    dsimp only [res]; rw [hres_eq]
  have hres_d2 : res.2.2.1 = [(cf 0).2.2.1, (cf 1).2.2.1, (cf 2).2.2.1, (cf 3).2.2.1, (cf 4).2.2.1, (cf 5).2.2.1] := by
    dsimp only [res]; rw [hres_eq]
  have hres_d3 : res.2.2.2.1 = [(cf 0).2.2.2.1, (cf 1).2.2.2.1, (cf 2).2.2.2.1, (cf 3).2.2.2.1, (cf 4).2.2.2.1, (cf 5).2.2.2.1] := by
    dsimp only [res]; rw [hres_eq]
  refine ⟨by rw [hres_rem]; push_cast; linarith [s0.1, s1.1, s2.1, s3.1, s4.1, s5.1], ?_⟩
  have hQ3_eq : Q1_9 w3⁻¹ (w2 / w3) u =
      ∑ k ∈ Finset.range 6,
        (((A0_9 k : ℝ) : ℂ) + ((A1_9 k : ℝ) : ℂ) * (1 + w2) * (z0.toScaled + dz) +
         ((A2_9 k : ℝ) : ℂ) * w2 * (z0.toScaled + dz) ^ 2) * u ^ k := by
    have hzd : z0.toScaled + dz = w3⁻¹ := by dsimp only [dz]; ring
    rw [hzd]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, A0_9, A1_9, A2_9]
    unfold Q1_9 J0_9 J1_9 J2_9
    push_cast; field_simp [hw3_ne]; ring
  set f : Nat → ℂ := fun k =>
    ((((A0_9 k : ℝ) : ℂ) + ((A1_9 k : ℝ) : ℂ) * (1 + w2) * (z0.toScaled + dz) +
      ((A2_9 k : ℝ) : ℂ) * w2 * (z0.toScaled + dz) ^ 2) -
     ((cf k).2.1.toScaled + (cf k).2.2.1.toScaled * dw2 + (cf k).2.2.2.1.toScaled * dw3))
  have hdiff : Q1_9 w3⁻¹ (w2 / w3) u - (polyEvalC res.2.1 u + polyEvalC res.2.2.1 u * dw2 + polyEvalC res.2.2.2.1 u * dw3) =
      f 0 + f 1 * u + f 2 * u ^ 2 + f 3 * u ^ 3 + f 4 * u ^ 4 + f 5 * u ^ 5 := by
    rw [hQ3_eq, hres_c, hres_d2, hres_d3]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [polyEvalC_len6, polyEvalC_len6, polyEvalC_len6]
    dsimp only [f]; ring
  rw [hdiff]
  have t0 := norm_add_le (f 0 + f 1 * u + f 2 * u ^ 2 + f 3 * u ^ 3 + f 4 * u ^ 4) (f 5 * u ^ 5)
  have t1 := norm_add_le (f 0 + f 1 * u + f 2 * u ^ 2 + f 3 * u ^ 3) (f 4 * u ^ 4)
  have t2 := norm_add_le (f 0 + f 1 * u + f 2 * u ^ 2) (f 3 * u ^ 3)
  have t3 := norm_add_le (f 0 + f 1 * u) (f 2 * u ^ 2)
  have t4 := norm_add_le (f 0) (f 1 * u)
  simp only [norm_mul, norm_pow, hu, one_pow, mul_one] at t0 t1 t2 t3 t4
  have hsum : (res.2.2.2.2 : ℝ) / (S : ℝ) =
      ((cf 0).2.2.2.2 : ℝ) / (S : ℝ) + ((cf 1).2.2.2.2 : ℝ) / (S : ℝ) +
      ((cf 2).2.2.2.2 : ℝ) / (S : ℝ) + ((cf 3).2.2.2.2 : ℝ) / (S : ℝ) +
      ((cf 4).2.2.2.2 : ℝ) / (S : ℝ) + ((cf 5).2.2.2.2 : ℝ) / (S : ℝ) := by
    rw [hres_rem]; push_cast; ring
  linarith [s0.2, s1.2, s2.2, s3.2, s4.2, s5.2]

-- ============================================================================
-- PART 4: `checkTwoVarLeaf9_sound`, `checkTwoVarLeafQ3_sound`, `checkTwoVarTree_sound`
-- ============================================================================

private lemma int_natAbs_cast_of_nonneg {n : Int} (h : 0 ≤ n) : (n.natAbs : ℝ) = (n : ℝ) := by
  have h1 : (Int.ofNat n.natAbs : Int) = n := Int.ofNat_natAbs_of_nonneg h
  have h2 := congrArg (Int.cast (R := ℝ)) h1
  simpa using h2

private lemma list_eq_6 {l : List GInt} (h : l.length = 6) :
    ∃ a0 a1 a2 a3 a4 a5, l = [a0, a1, a2, a3, a4, a5] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5], _ => exact ⟨a0, a1, a2, a3, a4, a5, rfl⟩

set_option maxHeartbeats 1200000 in
theorem checkTwoVarLeaf9_sound
    {x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int} {a1 a2 a3 : GInt} {fuel : Nat}
    (hchk : checkTwoVarLeaf9 x2 y2 hx2 hy2 x3 y3 hx3 hy3 a1 a2 a3 fuel = true)
    {w2 w3 : ℂ} (hw2 : InBox x2 y2 hx2 hy2 w2) (hw3 : InBox x3 y3 hx3 hy3 w3)
    (hw2_n : ‖w2‖ ≤ 1) (hw3_n : ‖w3‖ ≤ 1) (hw2_ne : w2 ≠ 0) (hw3_ne : w3 ≠ 0)
    (z : Fin 5 → ℂ) (hz : ∀ i, ‖z i‖ ≤ ‖w3‖) :
    ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 ![1, w2, w3, z 0, z 1, z 2, z 3, z 4] j‖ := by
  have hS := S_pos_R
  have hSeq := SNat_eq_S
  have hh_nn : 0 ≤ hx2 ∧ 0 ≤ hy2 ∧ 0 ≤ hx3 ∧ 0 ≤ hy3 := by
    by_contra hneg
    have hif : (hx2 < 0 || hy2 < 0 || hx3 < 0 || hy3 < 0) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    unfold checkTwoVarLeaf9 at hchk; rw [if_pos hif] at hchk; simp at hchk
  rcases hh_nn with ⟨hhx2, hhy2, hhx3, hhy3⟩
  have hif1 : (hx2 < 0 || hy2 < 0 || hx3 < 0 || hy3 < 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  unfold checkTwoVarLeaf9 at hchk
  rw [if_neg (by rw [hif1]; decide)] at hchk
  dsimp only at hchk
  set c2 : GInt := ⟨x2, y2⟩; set c3 : GInt := ⟨x3, y3⟩
  set mx3 := max (Int.ofNat (x3 - hx3).natAbs) (Int.ofNat (x3 + hx3).natAbs)
  set my3 := max (Int.ofNat (y3 - hy3).natAbs) (Int.ofNat (y3 + hy3).natAbs)
  set R3 := min S (normUpperChecked ⟨mx3, my3⟩).2
  set r2_ub := (normUpperChecked ⟨hx2, hy2⟩).2
  set r3_ub := (normUpperChecked ⟨hx3, hy3⟩).2
  set r2_min := (rminLbChecked x2 y2 hx2 hy2).2
  set r3_min := (rminLbChecked x3 y3 hx3 hy3).2
  set nz1 := !(a1.re == 0 && a1.im == 0)
  set nz2 := !(a2.re == 0 && a2.im == 0)
  set nz3 := !(a3.re == 0 && a3.im == 0)
  have hbase_ok : (normUpperChecked ⟨mx3, my3⟩).1 = true ∧ (normUpperChecked ⟨hx2, hy2⟩).1 = true ∧
      (normUpperChecked ⟨hx3, hy3⟩).1 = true ∧ (rminLbChecked x2 y2 hx2 hy2).1 = true ∧
      (rminLbChecked x3 y3 hx3 hy3).1 = true ∧ 0 < R3 := by
    by_contra hneg
    have hif2 : (!((normUpperChecked ⟨mx3, my3⟩).1 && (normUpperChecked ⟨hx2, hy2⟩).1 &&
        (normUpperChecked ⟨hx3, hy3⟩).1 && (rminLbChecked x2 y2 hx2 hy2).1 &&
        (rminLbChecked x3 y3 hx3 hy3).1) || R3 <= 0) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq]
      by_cases h1 : (normUpperChecked ⟨mx3, my3⟩).1 = true
      · by_cases h2 : (normUpperChecked ⟨hx2, hy2⟩).1 = true
        · by_cases h3 : (normUpperChecked ⟨hx3, hy3⟩).1 = true
          · by_cases h4 : (rminLbChecked x2 y2 hx2 hy2).1 = true
            · by_cases h5 : (rminLbChecked x3 y3 hx3 hy3).1 = true
              · right; by_contra hle; exact hneg ⟨h1, h2, h3, h4, h5, by omega⟩
              · left; right; exact Bool.eq_false_iff.mpr h5
            · left; left; right; exact Bool.eq_false_iff.mpr h4
          · left; left; left; right; exact Bool.eq_false_iff.mpr h3
        · left; left; left; left; right; exact Bool.eq_false_iff.mpr h2
      · left; left; left; left; left; exact Bool.eq_false_iff.mpr h1
    rw [if_pos hif2] at hchk; simp at hchk
  rcases hbase_ok with ⟨hokR3, hok_r2, hok_r3, hok_m2, hok_m3, hR3_pos⟩
  have hif2_f : (!((normUpperChecked ⟨mx3, my3⟩).1 && (normUpperChecked ⟨hx2, hy2⟩).1 &&
      (normUpperChecked ⟨hx3, hy3⟩).1 && (rminLbChecked x2 y2 hx2 hy2).1 &&
      (rminLbChecked x3 y3 hx3 hy3).1) || R3 <= 0) = false := by
    rw [hokR3, hok_r2, hok_r3, hok_m2, hok_m3]
    simp [show ¬(R3 ≤ 0) by omega]
  rw [if_neg (by rw [hif2_f]; decide)] at hchk
  have hrmin_ok : (nz2 = true → S / 2 ≤ r2_min) ∧ (nz3 = true → S / 2 ≤ r3_min) := by
    by_contra hneg
    have hif3 : ((nz2 && r2_min < S / 2) || (nz3 && r3_min < S / 2)) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      by_cases h1 : nz2 = true ∧ r2_min < S / 2
      · exact Or.inl h1
      · right; push Not at hneg
        have h2 : nz3 = true ∧ r3_min < S / 2 := hneg (fun hnz => by by_contra hlt; exact h1 ⟨hnz, by omega⟩)
        exact h2
    rw [if_pos hif3] at hchk; simp at hchk
  have hif3_f : ((nz2 && r2_min < S / 2) || (nz3 && r3_min < S / 2)) = false := by
    rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
    constructor
    · cases h : nz2; · left; rfl
      · right; simp [show ¬(r2_min < S / 2) by have := hrmin_ok.1 h; omega]
    · cases h : nz3; · left; rfl
      · right; simp [show ¬(r3_min < S / 2) by have := hrmin_ok.2 h; omega]
  rw [if_neg (by rw [hif3_f]; decide)] at hchk
  set dw2 : ℂ := w2 - c2.toScaled; set dw3 : ℂ := w3 - c3.toScaled
  have hw2_eq : w2 = c2.toScaled + dw2 := by dsimp [dw2]; ring
  have hw3_eq : w3 = c3.toScaled + dw3 := by dsimp [dw3]; ring
  have hdw2_b := inBox_dw_bounds hw2 hhx2 hhy2 hok_r2
  have hdw3_b := inBox_dw_bounds hw3 hhx3 hhy3 hok_r3
  have hm2 := rminLbChecked_sound hw2 hok_m2
  have hm3 := rminLbChecked_sound hw3 hok_m3
  have hR3_posR : (0 : ℝ) < (R3 : ℝ) / (S : ℝ) := div_pos (Int.cast_pos.mpr hR3_pos) hS
  have hw3_le_R3 : ‖w3‖ ≤ (R3 : ℝ) / (S : ℝ) := by
    have h1 : ‖w3‖ ≤ ((normUpperChecked ⟨mx3, my3⟩).2 : ℝ) / (S : ℝ) := by
      have hmx := interval_max_abs_ge hw3.1 hw3.2.1
      have hmy := interval_max_abs_ge hw3.2.2.1 hw3.2.2.2
      have hnr := normUpperChecked_sound hokR3 rfl
      have hsq : ‖w3‖ ^ 2 ≤ (((normUpperChecked ⟨mx3, my3⟩).2 : ℝ) / (S : ℝ)) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, div_pow]
        have hx2' : w3.re * w3.re ≤ ((mx3 : ℝ) / (S : ℝ)) ^ 2 := by
          have : |w3.re| ^ 2 = w3.re * w3.re := by rw [sq_abs, sq]
          nlinarith [abs_nonneg w3.re, hmx]
        have hy2' : w3.im * w3.im ≤ ((my3 : ℝ) / (S : ℝ)) ^ 2 := by
          have : |w3.im| ^ 2 = w3.im * w3.im := by rw [sq_abs, sq]
          nlinarith [abs_nonneg w3.im, hmy]
        have h3 : (mx3 : ℝ) ^ 2 + (my3 : ℝ) ^ 2 ≤ ((normUpperChecked ⟨mx3, my3⟩).2 : ℝ) ^ 2 := by
          have hg : ‖(⟨mx3, my3⟩ : GInt).toComplex‖ ^ 2 = (mx3 : ℝ) ^ 2 + (my3 : ℝ) ^ 2 := by
            rw [← GInt.normSq_toReal]; simp [GInt.normSq]; push_cast; ring
          nlinarith [hnr.1, hnr.2, norm_nonneg (⟨mx3, my3⟩ : GInt).toComplex]
        have hsum : ((mx3 : ℝ) / (S : ℝ)) ^ 2 + ((my3 : ℝ) / (S : ℝ)) ^ 2 =
            ((mx3 : ℝ) ^ 2 + (my3 : ℝ) ^ 2) / (S : ℝ) ^ 2 := by ring
        linarith [div_le_div_of_nonneg_right h3 (sq_nonneg (S : ℝ))]
      nlinarith [norm_nonneg w3, div_nonneg hnr.2 (le_of_lt hS)]
    dsimp only [R3]
    rcases le_total S (normUpperChecked ⟨mx3, my3⟩).2 with hle | hge
    · rw [min_eq_left hle, div_self (ne_of_gt hS)]; exact hw3_n
    · rw [min_eq_right hge]; exact h1
  set z6 : List GInt := [⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩]
  have hr2_ub_nn : 0 ≤ r2_ub := by exact_mod_cast (normUpperChecked_sound hok_r2 rfl).2
  have hr3_ub_nn : 0 ≤ r3_ub := by exact_mod_cast (normUpperChecked_sound hok_r3 rfl).2
  set t1 := if nz1 then
      let (okp, c1, g2, g3, r1) := buildP1_9 c2 c3 R3 r2_ub r3_ub
      let (oka, na) := normUpperChecked a1
      (okp && oka, combineList a1 z6 c1, combineList a1 z6 g2, combineList a1 z6 g3, na * r1)
    else (true, z6, z6, z6, (0 : Int))
  set t2 := if nz2 then
      let (okp, c2p, g2, g3, r2) := buildP2_9 c2 c3 R3 r2_ub r3_ub r2_min
      let (oka, na) := normUpperChecked a2
      (okp && oka, combineList a2 t1.2.1 c2p, combineList a2 t1.2.2.1 g2, combineList a2 t1.2.2.2.1 g3, t1.2.2.2.2 + na * r2)
    else (true, t1.2.1, t1.2.2.1, t1.2.2.2.1, t1.2.2.2.2)
  set t3 := if nz3 then
      let (okp, c3p, g3, g2, r3m) := buildP2_9 c3 c2 R3 r3_ub r2_ub r3_min
      let (oka, na) := normUpperChecked a3
      (okp && oka, combineList a3 t2.2.1 c3p, combineList a3 t2.2.2.1 g2, combineList a3 t2.2.2.2.1 g3, t2.2.2.2.2 + na * r3m)
    else (true, t2.2.1, t2.2.2.1, t2.2.2.2.1, t2.2.2.2.2)
  -- Check lengths of t1, t2, t3 are all 6!
  have hlen1 : t1.2.1.length = 6 ∧ t1.2.2.1.length = 6 ∧ t1.2.2.2.1.length = 6 := by
    dsimp only [t1]; split_ifs <;> simp [z6, buildP1_9, combineList]
  have hlen2 : t2.2.1.length = 6 ∧ t2.2.2.1.length = 6 ∧ t2.2.2.2.1.length = 6 := by
    dsimp only [t2]; split_ifs
    · have hp : (buildP2_9 c2 c3 R3 r2_ub r3_ub r2_min).2.1.length = 6 ∧
          (buildP2_9 c2 c3 R3 r2_ub r3_ub r2_min).2.2.1.length = 6 ∧
          (buildP2_9 c2 c3 R3 r2_ub r3_ub r2_min).2.2.2.1.length = 6 := by
        have hr2p : ¬(r2_min ≤ 0) := by
          have := hrmin_ok.1 ‹nz2 = true›; have := S_pos_I'; unfold S at *; omega
        unfold buildP2_9; rw [if_neg hr2p]; simp
      exact ⟨by rw [combineList_length _ _ _ (hlen1.1.trans hp.1.symm), hlen1.1],
             by rw [combineList_length _ _ _ (hlen1.2.1.trans hp.2.1.symm), hlen1.2.1],
             by rw [combineList_length _ _ _ (hlen1.2.2.trans hp.2.2.symm), hlen1.2.2]⟩
    · exact hlen1
  have hlen3 : t3.2.1.length = 6 ∧ t3.2.2.1.length = 6 ∧ t3.2.2.2.1.length = 6 := by
    dsimp only [t3]; split_ifs
    · have hp : (buildP2_9 c3 c2 R3 r3_ub r2_ub r3_min).2.1.length = 6 ∧
          (buildP2_9 c3 c2 R3 r3_ub r2_ub r3_min).2.2.1.length = 6 ∧
          (buildP2_9 c3 c2 R3 r3_ub r2_ub r3_min).2.2.2.1.length = 6 := by
        have hr3p : ¬(r3_min ≤ 0) := by
          have := hrmin_ok.2 ‹nz3 = true›; have := S_pos_I'; unfold S at *; omega
        unfold buildP2_9; rw [if_neg hr3p]; simp
      exact ⟨by rw [combineList_length _ _ _ (hlen2.1.trans hp.1.symm), hlen2.1],
             by rw [combineList_length _ _ _ (hlen2.2.1.trans hp.2.2.symm), hlen2.2.1],
             by rw [combineList_length _ _ _ (hlen2.2.2.trans hp.2.1.symm), hlen2.2.2]⟩
    · exact hlen2
  rcases list_eq_6 hlen3.1 with ⟨c0, c1, c2k, c3k, c4k, c5k, hcc_eq⟩
  rcases list_eq_6 hlen3.2.1 with ⟨g0, g1, g2k, g3k, g4k, g5k, hd2_eq⟩
  rcases list_eq_6 hlen3.2.2 with ⟨h0, h1, h2k, h3k, h4k, h5k, hd3_eq⟩
  rw [hcc_eq, hd2_eq, hd3_eq] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hok1, hok2⟩, hok3⟩, hokS1⟩, hokS2⟩, hokS3⟩, hrem_nn⟩, htarget_nn⟩, hcirc⟩
  let F : ℂ → ℂ := fun u =>
    a1.toComplex * Q1_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) +
    a2.toComplex * Q2_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) +
    a3.toComplex * Q3_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u)
  have hF_diff : Differentiable ℂ F := by dsimp only [F]; unfold Q3_9 Q2_9 Q1_9 J0_9 J1_9 J2_9; fun_prop
  have hnz_zero : ∀ a : GInt, (!(a.re == 0 && a.im == 0)) = false → a.toComplex = 0 := by
    intro a h; simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at h
    simp [GInt.toComplex, h.1, h.2]
  have hF_approx : ∀ u : ℂ, ‖u‖ = 1 →
      ‖F u - (polyEvalC [c0,c1,c2k,c3k,c4k,c5k] u + polyEvalC [g0,g1,g2k,g3k,g4k,g5k] u * dw2 +
              polyEvalC [h0,h1,h2k,h3k,h4k,h5k] u * dw3)‖ ≤ (t3.2.2.2.2.natAbs : ℝ) / (SNat : ℝ) := by
    intro u hu
    rw [← hcc_eq, ← hd2_eq, ← hd3_eq, int_natAbs_cast_of_nonneg hrem_nn, hSeq]
    have hs1 : ‖a1.toComplex * Q1_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) -
        (polyEvalC t1.2.1 u + polyEvalC t1.2.2.1 u * dw2 + polyEvalC t1.2.2.2.1 u * dw3)‖ ≤
        (t1.2.2.2.2 : ℝ) / (S : ℝ) := by
      cases hnz : nz1
      · have h0 := hnz_zero a1 hnz
        have ht1 : t1 = (true, z6, z6, z6, (0 : Int)) := by dsimp [t1]; rw [if_neg (by simp [hnz])]
        rw [ht1, h0]; simp [z6, polyEvalC_z6]
      · have ht1 : t1 = let (okp, c1, g2, g3, r1) := buildP1_9 c2 c3 R3 r2_ub r3_ub
            let (oka, na) := normUpperChecked a1
            (okp && oka, combineList a1 z6 c1, combineList a1 z6 g2, combineList a1 z6 g3, na * r1) := by
          dsimp [t1]; rw [if_pos hnz]
        have hok1' : ((buildP1_9 c2 c3 R3 r2_ub r3_ub).1 && (normUpperChecked a1).1) = true := by
          have : t1.1 = true := hok1; rw [ht1] at this; exact this
        rw [Bool.and_eq_true] at hok1'; rw [ht1]
        have hP1 := buildP1_9_sound c2 c3 R3 r2_ub r3_ub (le_of_lt hR3_pos) hr2_ub_nn hr3_ub_nn hdw2_b.2.2 hdw3_b.2.2 hu hok1'.1
        have hA1 := normUpperChecked_sound hok1'.2 rfl
        rw [polyEvalC_combineList a1 z6 _ u (by simp [z6, buildP1_9]),
            polyEvalC_combineList a1 z6 _ u (by simp [z6, buildP1_9]),
            polyEvalC_combineList a1 z6 _ u (by simp [z6, buildP1_9]),
            polyEvalC_z6, zero_add, zero_add, zero_add]
        have hfact : a1.toComplex * Q1_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) -
            (a1.toComplex * polyEvalC (buildP1_9 c2 c3 R3 r2_ub r3_ub).2.1 u +
             a1.toComplex * polyEvalC (buildP1_9 c2 c3 R3 r2_ub r3_ub).2.2.1 u * dw2 +
             a1.toComplex * polyEvalC (buildP1_9 c2 c3 R3 r2_ub r3_ub).2.2.2.1 u * dw3) =
            a1.toComplex * (Q1_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) -
              (polyEvalC (buildP1_9 c2 c3 R3 r2_ub r3_ub).2.1 u +
               polyEvalC (buildP1_9 c2 c3 R3 r2_ub r3_ub).2.2.1 u * dw2 +
               polyEvalC (buildP1_9 c2 c3 R3 r2_ub r3_ub).2.2.2.1 u * dw3)) := by ring
        rw [hfact, norm_mul, hw2_eq, hw3_eq]
        calc _ ≤ ((normUpperChecked a1).2 : ℝ) * (((buildP1_9 c2 c3 R3 r2_ub r3_ub).2.2.2.2 : ℝ) / (S : ℝ)) :=
              mul_le_mul hA1.1 hP1.2 (norm_nonneg _) hA1.2
          _ = _ := by push_cast; ring
    have hs2 : ‖(a1.toComplex * Q1_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) +
          a2.toComplex * Q2_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u)) -
          (polyEvalC t2.2.1 u + polyEvalC t2.2.2.1 u * dw2 + polyEvalC t2.2.2.2.1 u * dw3)‖ ≤
          (t2.2.2.2.2 : ℝ) / (S : ℝ) := by
      cases hnz : nz2
      · have h0 := hnz_zero a2 hnz
        have ht2 : t2 = (true, t1.2.1, t1.2.2.1, t1.2.2.2.1, t1.2.2.2.2) := by dsimp [t2]; rw [if_neg (by simp [hnz])]
        rw [ht2, h0, zero_mul, add_zero]; exact hs1
      · have ht2 : t2 = let (okp, c2p, g2, g3, r2) := buildP2_9 c2 c3 R3 r2_ub r3_ub r2_min
            let (oka, na) := normUpperChecked a2
            (okp && oka, combineList a2 t1.2.1 c2p, combineList a2 t1.2.2.1 g2, combineList a2 t1.2.2.2.1 g3, t1.2.2.2.2 + na * r2) := by
          dsimp [t2]; rw [if_pos hnz]
        have hok2' : ((buildP2_9 c2 c3 R3 r2_ub r3_ub r2_min).1 && (normUpperChecked a2).1) = true := by
          have : t2.1 = true := hok2; rw [ht2] at this; exact this
        rw [Bool.and_eq_true] at hok2'; rw [ht2]
        set p2 := buildP2_9 c2 c3 R3 r2_ub r3_ub r2_min
        have hP2 := buildP2_9_sound c2 c3 R3 r2_ub r3_ub r2_min (le_of_lt hR3_pos) hr2_ub_nn hr3_ub_nn
          hdw2_b.2.2 hdw3_b.2.2 (by rw [← hw2_eq]; exact hm2.2) hu hok2'.1
        have hA2 := normUpperChecked_sound hok2'.2 rfl
        have hr2p : ¬(r2_min ≤ 0) := by have := hrmin_ok.1 hnz; have := S_pos_I'; unfold S at *; omega
        have hp2_l1 : p2.2.1.length = 6 := by dsimp [p2]; unfold buildP2_9; rw [if_neg hr2p]; simp
        have hp2_l2 : p2.2.2.1.length = 6 := by dsimp [p2]; unfold buildP2_9; rw [if_neg hr2p]; simp
        have hp2_l3 : p2.2.2.2.1.length = 6 := by dsimp [p2]; unfold buildP2_9; rw [if_neg hr2p]; simp
        rw [polyEvalC_combineList a2 t1.2.1 _ u (hlen1.1.trans hp2_l1.symm),
            polyEvalC_combineList a2 t1.2.2.1 _ u (hlen1.2.1.trans hp2_l2.symm),
            polyEvalC_combineList a2 t1.2.2.2.1 _ u (hlen1.2.2.trans hp2_l3.symm)]
        have hsplit : (a1.toComplex * Q1_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) +
            a2.toComplex * Q2_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u)) -
            ((polyEvalC t1.2.1 u + a2.toComplex * polyEvalC p2.2.1 u) +
             (polyEvalC t1.2.2.1 u + a2.toComplex * polyEvalC p2.2.2.1 u) * dw2 +
             (polyEvalC t1.2.2.2.1 u + a2.toComplex * polyEvalC p2.2.2.2.1 u) * dw3) =
            (a1.toComplex * Q1_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) -
              (polyEvalC t1.2.1 u + polyEvalC t1.2.2.1 u * dw2 + polyEvalC t1.2.2.2.1 u * dw3)) +
            a2.toComplex * (Q2_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) -
              (polyEvalC p2.2.1 u + polyEvalC p2.2.2.1 u * dw2 + polyEvalC p2.2.2.2.1 u * dw3)) := by ring
        rw [hsplit]
        have htri := norm_add_le
          (a1.toComplex * Q1_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) -
            (polyEvalC t1.2.1 u + polyEvalC t1.2.2.1 u * dw2 + polyEvalC t1.2.2.2.1 u * dw3))
          (a2.toComplex * (Q2_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) -
            (polyEvalC p2.2.1 u + polyEvalC p2.2.2.1 u * dw2 + polyEvalC p2.2.2.2.1 u * dw3)))
        have h2 : ‖a2.toComplex * (Q2_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) -
            (polyEvalC p2.2.1 u + polyEvalC p2.2.2.1 u * dw2 + polyEvalC p2.2.2.2.1 u * dw3))‖ ≤
            (((normUpperChecked a2).2 * p2.2.2.2.2 : Int) : ℝ) / (S : ℝ) := by
          rw [norm_mul, hw2_eq, hw3_eq]
          calc _ ≤ ((normUpperChecked a2).2 : ℝ) * ((p2.2.2.2.2 : ℝ) / (S : ℝ)) :=
                mul_le_mul hA2.1 hP2.2 (norm_nonneg _) hA2.2
            _ = _ := by push_cast; ring
        have hadd_div : ((t1.2.2.2.2 + (normUpperChecked a2).2 * p2.2.2.2.2 : Int) : ℝ) / (S : ℝ) =
            (t1.2.2.2.2 : ℝ) / (S : ℝ) + (((normUpperChecked a2).2 * p2.2.2.2.2 : Int) : ℝ) / (S : ℝ) := by
          push_cast; ring
        rw [hadd_div]
        exact htri.trans (add_le_add hs1 h2)
    cases hnz : nz3
    · have h0 := hnz_zero a3 hnz
      have ht3 : t3 = (true, t2.2.1, t2.2.2.1, t2.2.2.2.1, t2.2.2.2.2) := by dsimp [t3]; rw [if_neg (by simp [hnz])]
      rw [ht3]; dsimp only [F]; rw [h0, zero_mul, add_zero]; exact hs2
    · have ht3 : t3 = let (okp, c3p, g3, g2, r3m) := buildP2_9 c3 c2 R3 r3_ub r2_ub r3_min
          let (oka, na) := normUpperChecked a3
          (okp && oka, combineList a3 t2.2.1 c3p, combineList a3 t2.2.2.1 g2, combineList a3 t2.2.2.2.1 g3, t2.2.2.2.2 + na * r3m) := by
        dsimp [t3]; rw [if_pos hnz]
      have hok3' : ((buildP2_9 c3 c2 R3 r3_ub r2_ub r3_min).1 && (normUpperChecked a3).1) = true := by
        have : t3.1 = true := hok3; rw [ht3] at this; exact this
      rw [Bool.and_eq_true] at hok3'; rw [ht3]
      set p3 := buildP2_9 c3 c2 R3 r3_ub r2_ub r3_min
      have hP3 := buildP2_9_sound c3 c2 R3 r3_ub r2_ub r3_min (le_of_lt hR3_pos) hr3_ub_nn hr2_ub_nn
        hdw3_b.2.2 hdw2_b.2.2 (by rw [← hw3_eq]; exact hm3.2) hu hok3'.1
      have hA3 := normUpperChecked_sound hok3'.2 rfl
      have hr3p : ¬(r3_min ≤ 0) := by have := hrmin_ok.2 hnz; have := S_pos_I'; unfold S at *; omega
      have hp3_l1 : p3.2.1.length = 6 := by dsimp [p3]; unfold buildP2_9; rw [if_neg hr3p]; simp
      have hp3_l2 : p3.2.2.1.length = 6 := by dsimp [p3]; unfold buildP2_9; rw [if_neg hr3p]; simp
      have hp3_l3 : p3.2.2.2.1.length = 6 := by dsimp [p3]; unfold buildP2_9; rw [if_neg hr3p]; simp
      rw [polyEvalC_combineList a3 t2.2.1 _ u (hlen2.1.trans hp3_l1.symm),
          polyEvalC_combineList a3 t2.2.2.1 _ u (hlen2.2.1.trans hp3_l3.symm),
          polyEvalC_combineList a3 t2.2.2.2.1 _ u (hlen2.2.2.trans hp3_l2.symm)]
      have hsplit : F u -
          ((polyEvalC t2.2.1 u + a3.toComplex * polyEvalC p3.2.1 u) +
           (polyEvalC t2.2.2.1 u + a3.toComplex * polyEvalC p3.2.2.2.1 u) * dw2 +
           (polyEvalC t2.2.2.2.1 u + a3.toComplex * polyEvalC p3.2.2.1 u) * dw3) =
          ((a1.toComplex * Q1_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) +
            a2.toComplex * Q2_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u)) -
            (polyEvalC t2.2.1 u + polyEvalC t2.2.2.1 u * dw2 + polyEvalC t2.2.2.2.1 u * dw3)) +
          a3.toComplex * (Q2_9 w3 w2 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) -
            (polyEvalC p3.2.1 u + polyEvalC p3.2.2.1 u * dw3 + polyEvalC p3.2.2.2.1 u * dw2)) := by
        dsimp only [F]; unfold Q3_9; ring
      rw [hsplit]
      have htri := norm_add_le
        ((a1.toComplex * Q1_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) +
          a2.toComplex * Q2_9 w2 w3 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u)) -
          (polyEvalC t2.2.1 u + polyEvalC t2.2.2.1 u * dw2 + polyEvalC t2.2.2.2.1 u * dw3))
        (a3.toComplex * (Q2_9 w3 w2 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) -
          (polyEvalC p3.2.1 u + polyEvalC p3.2.2.1 u * dw3 + polyEvalC p3.2.2.2.1 u * dw2)))
      have h3 : ‖a3.toComplex * (Q2_9 w3 w2 ((((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u) -
          (polyEvalC p3.2.1 u + polyEvalC p3.2.2.1 u * dw3 + polyEvalC p3.2.2.2.1 u * dw2))‖ ≤
          (((normUpperChecked a3).2 * p3.2.2.2.2 : Int) : ℝ) / (S : ℝ) := by
        rw [norm_mul, hw2_eq, hw3_eq]
        calc _ ≤ ((normUpperChecked a3).2 : ℝ) * ((p3.2.2.2.2 : ℝ) / (S : ℝ)) :=
              mul_le_mul hA3.1 hP3.2 (norm_nonneg _) hA3.2
          _ = _ := by push_cast; ring
      have hadd_div : ((t2.2.2.2.2 + (normUpperChecked a3).2 * p3.2.2.2.2 : Int) : ℝ) / (S : ℝ) =
          (t2.2.2.2.2 : ℝ) / (S : ℝ) + (((normUpperChecked a3).2 * p3.2.2.2.2 : Int) : ℝ) / (S : ℝ) := by
        push_cast; ring
      rw [hadd_div]
      exact htri.trans (add_le_add hs2 h3)
  have hcircle := checkCircle5_sound hcirc
    (by rw [int_natAbs_cast_of_nonneg hhx2, hSeq]; exact hdw2_b.1)
    (by rw [int_natAbs_cast_of_nonneg hhy2, hSeq]; exact hdw2_b.2.1)
    (by rw [int_natAbs_cast_of_nonneg hr2_ub_nn, hSeq]; exact hdw2_b.2.2)
    (by rw [int_natAbs_cast_of_nonneg hhx3, hSeq]; exact hdw3_b.1)
    (by rw [int_natAbs_cast_of_nonneg hhy3, hSeq]; exact hdw3_b.2.1)
    (by rw [int_natAbs_cast_of_nonneg hr3_ub_nn, hSeq]; exact hdw3_b.2.2)
    hF_diff hF_approx
  have haS : ∀ a : GInt, (normUpperChecked ⟨a.re * S, a.im * S⟩).1 = true →
      ‖a.toComplex‖ ≤ ((normUpperChecked ⟨a.re * S, a.im * S⟩).2 : ℝ) / (S : ℝ) := by
    intro a hok
    have hn := normUpperChecked_sound hok rfl
    have heq : (⟨a.re * S, a.im * S⟩ : GInt).toComplex = ((S : ℝ) : ℂ) * a.toComplex := by
      apply Complex.ext <;> simp [GInt.toComplex] <;> push_cast <;> ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hS)] at hn
    rw [le_div_iff₀ hS, mul_comm]; exact hn.1
  have ha1S := haS a1 hokS1; have ha2S := haS a2 hokS2; have ha3S := haS a3 hokS3
  apply two_var_gws_exceeds_one hw2_ne hw3_ne z hR3_posR (fun i => (hz i).trans hw3_le_R3)
    a1.toComplex a2.toComplex a3.toComplex
  intro v hvR
  set u : ℂ := v / (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ)
  have hu_le : ‖u‖ ≤ 1 := by
    dsimp only [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR3_posR)]
    exact (div_le_one hR3_posR).mpr hvR
  have hv_eq : (((R3 : ℝ) / (S : ℝ) : ℝ) : ℂ) * u = v := by
    dsimp only [u]; exact mul_div_cancel₀ v (Complex.ofReal_ne_zero.mpr (ne_of_gt hR3_posR))
  have hgt := hcircle u hu_le
  dsimp only [F] at hgt; rw [hv_eq, int_natAbs_cast_of_nonneg htarget_nn, hSeq] at hgt
  have htarget_ge : 280 * (‖a1.toComplex‖ + ‖a2.toComplex‖ + ‖a3.toComplex‖) ≤
      ((280 * ((normUpperChecked ⟨a1.re * S, a1.im * S⟩).2 +
               (normUpperChecked ⟨a2.re * S, a2.im * S⟩).2 +
               (normUpperChecked ⟨a3.re * S, a3.im * S⟩).2) : Int) : ℝ) / (S : ℝ) := by
    push_cast; rw [mul_div_assoc, add_div, add_div]; linarith
  exact lt_of_le_of_lt htarget_ge hgt

theorem checkTwoVarLeafQ3_sound
    {x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int} {fuel : Nat}
    (hchk : checkTwoVarLeafQ3 x2 y2 hx2 hy2 x3 y3 hx3 hy3 fuel = true)
    {w2 w3 : ℂ} (hw2 : InBox x2 y2 hx2 hy2 w2) (hw3 : InBox x3 y3 hx3 hy3 w3)
    (hw3_ne : w3 ≠ 0) (z : Fin 5 → ℂ) (hz : ∀ i, ‖z i‖ ≤ ‖w3‖) :
    ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 ![1, w2, w3, z 0, z 1, z 2, z 3, z 4] j‖ := by
  have hS := S_pos_R
  have hSeq := SNat_eq_S
  have hh_nn : 0 ≤ hx2 ∧ 0 ≤ hy2 ∧ 0 ≤ hx3 ∧ 0 ≤ hy3 := by
    by_contra hneg
    have hif : (hx2 < 0 || hy2 < 0 || hx3 < 0 || hy3 < 0) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    unfold checkTwoVarLeafQ3 at hchk; rw [if_pos hif] at hchk; simp at hchk
  rcases hh_nn with ⟨hhx2, hhy2, hhx3, hhy3⟩
  have hif1 : (hx2 < 0 || hy2 < 0 || hx3 < 0 || hy3 < 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  unfold checkTwoVarLeafQ3 at hchk
  rw [if_neg (by rw [hif1]; decide)] at hchk
  dsimp only at hchk
  set r2_ub := (normUpperChecked ⟨hx2, hy2⟩).2
  set r3_ub := (normUpperChecked ⟨hx3, hy3⟩).2
  set r3_min := (rminLbChecked x3 y3 hx3 hy3).2
  have hbase_ok : (normUpperChecked ⟨hx2, hy2⟩).1 = true ∧ (normUpperChecked ⟨hx3, hy3⟩).1 = true ∧
      (rminLbChecked x3 y3 hx3 hy3).1 = true ∧ S / 2 ≤ r3_min := by
    by_contra hneg
    have hif2 : (!((normUpperChecked ⟨hx2, hy2⟩).1 && (normUpperChecked ⟨hx3, hy3⟩).1 &&
        (rminLbChecked x3 y3 hx3 hy3).1) || r3_min < S / 2) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq]
      by_cases h1 : (normUpperChecked ⟨hx2, hy2⟩).1 = true
      · by_cases h2 : (normUpperChecked ⟨hx3, hy3⟩).1 = true
        · by_cases h3 : (rminLbChecked x3 y3 hx3 hy3).1 = true
          · right; by_contra hle; exact hneg ⟨h1, h2, h3, by omega⟩
          · left; right; exact Bool.eq_false_iff.mpr h3
        · left; left; right; exact Bool.eq_false_iff.mpr h2
      · left; left; left; exact Bool.eq_false_iff.mpr h1
    rw [if_pos hif2] at hchk; simp at hchk
  rcases hbase_ok with ⟨hok_r2, hok_r3, hok_m3, hr3_min_ge⟩
  have hif2_f : (!((normUpperChecked ⟨hx2, hy2⟩).1 && (normUpperChecked ⟨hx3, hy3⟩).1 &&
      (rminLbChecked x3 y3 hx3 hy3).1) || r3_min < S / 2) = false := by
    rw [hok_r2, hok_r3, hok_m3]; simp [show ¬(r3_min < S / 2) by omega]
  rw [if_neg (by rw [hif2_f]; decide)] at hchk
  have hr3_pos : ¬(r3_min ≤ 0) := by unfold S at *; omega
  set qres := buildQ3Pure_9 ⟨x2, y2⟩ ⟨x3, y3⟩ r2_ub r3_ub r3_min
  have hlen : qres.2.1.length = 6 ∧ qres.2.2.1.length = 6 ∧ qres.2.2.2.1.length = 6 := by
    dsimp only [qres]; unfold buildQ3Pure_9; rw [if_neg hr3_pos]; simp
  rcases list_eq_6 hlen.1 with ⟨c0, c1, c2k, c3k, c4k, c5k, hcc_eq⟩
  rcases list_eq_6 hlen.2.1 with ⟨g0, g1, g2k, g3k, g4k, g5k, hd2_eq⟩
  rcases list_eq_6 hlen.2.2 with ⟨h0, h1, h2k, h3k, h4k, h5k, hd3_eq⟩
  rw [hcc_eq, hd2_eq, hd3_eq] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hokp, hrem_nn⟩, hcirc⟩
  set c2 : GInt := ⟨x2, y2⟩; set c3 : GInt := ⟨x3, y3⟩
  set dw2 : ℂ := w2 - c2.toScaled; set dw3 : ℂ := w3 - c3.toScaled
  have hw2_eq : w2 = c2.toScaled + dw2 := by dsimp [dw2]; ring
  have hw3_eq : w3 = c3.toScaled + dw3 := by dsimp [dw3]; ring
  have hdw2_b := inBox_dw_bounds hw2 hhx2 hhy2 hok_r2
  have hdw3_b := inBox_dw_bounds hw3 hhx3 hhy3 hok_r3
  have hm3 := rminLbChecked_sound hw3 hok_m3
  have hr2_ub_nn : 0 ≤ r2_ub := by exact_mod_cast (normUpperChecked_sound hok_r2 rfl).2
  have hr3_ub_nn : 0 ≤ r3_ub := by exact_mod_cast (normUpperChecked_sound hok_r3 rfl).2
  let F : ℂ → ℂ := fun u => Q1_9 w3⁻¹ (w2 / w3) u
  have hF_diff : Differentiable ℂ F := by dsimp only [F]; unfold Q1_9 J0_9 J1_9 J2_9; fun_prop
  have hF_approx : ∀ u : ℂ, ‖u‖ = 1 →
      ‖F u - (polyEvalC [c0,c1,c2k,c3k,c4k,c5k] u + polyEvalC [g0,g1,g2k,g3k,g4k,g5k] u * dw2 +
              polyEvalC [h0,h1,h2k,h3k,h4k,h5k] u * dw3)‖ ≤ (qres.2.2.2.2.natAbs : ℝ) / (SNat : ℝ) := by
    intro u hu
    rw [← hcc_eq, ← hd2_eq, ← hd3_eq, int_natAbs_cast_of_nonneg hrem_nn, hSeq]
    dsimp only [F]; rw [hw2_eq, hw3_eq]
    exact (buildQ3Pure_9_sound c2 c3 r2_ub r3_ub r3_min hr2_ub_nn hr3_ub_nn hdw2_b.2.2 hdw3_b.2.2
      (by rw [← hw3_eq]; exact hm3.2) hu hokp).2
  have hcircle := checkCircle5_sound hcirc
    (by rw [int_natAbs_cast_of_nonneg hhx2, hSeq]; exact hdw2_b.1)
    (by rw [int_natAbs_cast_of_nonneg hhy2, hSeq]; exact hdw2_b.2.1)
    (by rw [int_natAbs_cast_of_nonneg hr2_ub_nn, hSeq]; exact hdw2_b.2.2)
    (by rw [int_natAbs_cast_of_nonneg hhx3, hSeq]; exact hdw3_b.1)
    (by rw [int_natAbs_cast_of_nonneg hhy3, hSeq]; exact hdw3_b.2.1)
    (by rw [int_natAbs_cast_of_nonneg hr3_ub_nn, hSeq]; exact hdw3_b.2.2)
    hF_diff hF_approx
  apply two_var_q3_pure_exceeds_one hw3_ne z hz
  intro u hu
  have hgt := hcircle u hu
  have h280 : ((280 * SNat : Nat) : ℝ) / (SNat : ℝ) = 280 := by
    push_cast; exact mul_div_cancel_right₀ 280 (ne_of_gt SNat_pos_R)
  rw [h280] at hgt
  exact hgt

/-- **4D Hybrid Two-Variable Tree Soundness (Stage 2 `stage3 = false` & Stage 3 `stage3 = true`)**:
    By structural induction on `t : TwoVarTree`, if `checkTwoVarTree` returns `true`,
    then every `(w2, w3, z)` in the box with `w2 ∈ C_+^{(9)}`, `w3 ∈ C_∓^{(9)}`,
    `‖w3‖ ≤ ‖w2‖`, `167/200 < ‖w2‖`, `‖z_i‖ ≤ ‖w3‖` satisfies
    `∃ j : Fin 8, 1 < ‖9 * dualSmaleQuotient 9 w j‖`! -/
theorem checkTwoVarTree_sound (t : TwoVarTree) :
    ∀ (stage3 : Bool) (x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int),
      checkTwoVarTree stage3 x2 y2 hx2 hy2 x3 y3 hx3 hy3 t = true →
      ∀ (w2 w3 : ℂ) (z : Fin 5 → ℂ),
        InBox x2 y2 hx2 hy2 w2 → InBox x3 y3 hx3 hy3 w3 →
        InCplus9 w2 → (if stage3 then InCplus9 w3 else InCminus9 w3) →
        ‖w3‖ ≤ ‖w2‖ → (167 / 200 : ℝ) < ‖w2‖ → (∀ i, ‖z i‖ ≤ ‖w3‖) →
        ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 ![1, w2, w3, z 0, z 1, z 2, z 3, z 4] j‖ := by
  induction t with
  | skip =>
    intro stage3 x2 y2 hx2 hy2 x3 y3 hx3 hy3 hchk w2 w3 _ hw2 hw3 hc2 hc3 hord hr1b _
    unfold checkTwoVarTree at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with (((h1 | h2) | h3) | h4)
    · exact absurd hc2 (boxOutsideCplus9_sound hw2 h1)
    · have := boxInR1b_sound hw2 hc2.1 h2; linarith
    · cases stage3
      · simp only [Bool.false_eq_true, ↓reduceIte] at h3 hc3
        exact absurd hc3 (boxOutsideCminus9_sound hw3 h3)
      · simp only [↓reduceIte] at h3 hc3
        exact absurd hc3 (boxOutsideCplus9_sound hw3 h3)
    · have hmax2 := boxRmaxSq_ge hw2 hc2.1
      have hmin3 := boxRminSq_le hw3
      have hlt : (boxRmaxSq x2 y2 hx2 hy2 : ℝ) / (S : ℝ) ^ 2 < (boxRminSq x3 y3 hx3 hy3 : ℝ) / (S : ℝ) ^ 2 :=
        div_lt_div_of_pos_right (Int.cast_lt.mpr h4) (sq_pos_of_pos S_pos_R)
      have hsq : ‖w3‖ ^ 2 ≤ ‖w2‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg w3) hord 2
      linarith
  | leaf a1 a2 a3 fuel =>
    intro stage3 x2 y2 hx2 hy2 x3 y3 hx3 hy3 hchk w2 w3 z hw2 hw3 hc2 hc3 _ _ hz
    have hw3_n : ‖w3‖ ≤ 1 := by
      cases stage3
      · simp only [Bool.false_eq_true, ↓reduceIte] at hc3; simpa [Complex.norm_conj] using hc3.1
      · simp only [↓reduceIte] at hc3; exact hc3.1
    have hw3_ne : w3 ≠ 0 := by
      cases stage3
      · simp only [Bool.false_eq_true, ↓reduceIte] at hc3; exact inCminus9_ne_zero hc3
      · simp only [↓reduceIte] at hc3; exact inCplus9_ne_zero hc3
    exact checkTwoVarLeaf9_sound hchk hw2 hw3 hc2.1 hw3_n (inCplus9_ne_zero hc2) hw3_ne z hz
  | leafQ3 fuel =>
    intro stage3 x2 y2 hx2 hy2 x3 y3 hx3 hy3 hchk w2 w3 z hw2 hw3 _ hc3 _ _ hz
    have hw3_ne : w3 ≠ 0 := by
      cases stage3
      · simp only [Bool.false_eq_true, ↓reduceIte] at hc3; exact inCminus9_ne_zero hc3
      · simp only [↓reduceIte] at hc3; exact inCplus9_ne_zero hc3
    exact checkTwoVarLeafQ3_sound hchk hw2 hw3 hw3_ne z hz
  | splitX2 l r ihL ihR =>
    intro stage3 x2 y2 hx2 hy2 x3 y3 hx3 hy3 hchk w2 w3 z hw2 hw3 hc2 hc3 hord hr1b hz
    unfold checkTwoVarTree at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨heq, hl⟩, hr⟩
    rcases inBox_splitX hw2 heq with h1 | h2
    · exact ihL stage3 _ _ _ _ _ _ _ _ hl w2 w3 z h1 hw3 hc2 hc3 hord hr1b hz
    · exact ihR stage3 _ _ _ _ _ _ _ _ hr w2 w3 z h2 hw3 hc2 hc3 hord hr1b hz
  | splitY2 b t ihB ihT =>
    intro stage3 x2 y2 hx2 hy2 x3 y3 hx3 hy3 hchk w2 w3 z hw2 hw3 hc2 hc3 hord hr1b hz
    unfold checkTwoVarTree at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨heq, hb⟩, ht⟩
    rcases inBox_splitY hw2 heq with h1 | h2
    · exact ihB stage3 _ _ _ _ _ _ _ _ hb w2 w3 z h1 hw3 hc2 hc3 hord hr1b hz
    · exact ihT stage3 _ _ _ _ _ _ _ _ ht w2 w3 z h2 hw3 hc2 hc3 hord hr1b hz
  | splitX3 l r ihL ihR =>
    intro stage3 x2 y2 hx2 hy2 x3 y3 hx3 hy3 hchk w2 w3 z hw2 hw3 hc2 hc3 hord hr1b hz
    unfold checkTwoVarTree at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨heq, hl⟩, hr⟩
    rcases inBox_splitX hw3 heq with h1 | h2
    · exact ihL stage3 _ _ _ _ _ _ _ _ hl w2 w3 z hw2 h1 hc2 hc3 hord hr1b hz
    · exact ihR stage3 _ _ _ _ _ _ _ _ hr w2 w3 z hw2 h2 hc2 hc3 hord hr1b hz
  | splitY3 b t ihB ihT =>
    intro stage3 x2 y2 hx2 hy2 x3 y3 hx3 hy3 hchk w2 w3 z hw2 hw3 hc2 hc3 hord hr1b hz
    unfold checkTwoVarTree at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨heq, hb⟩, ht⟩
    rcases inBox_splitY hw3 heq with h1 | h2
    · exact ihB stage3 _ _ _ _ _ _ _ _ hb w2 w3 z hw2 h1 hc2 hc3 hord hr1b hz
    · exact ihT stage3 _ _ _ _ _ _ _ _ ht w2 w3 z hw2 h2 hc2 hc3 hord hr1b hz

end DualSmale
