/-
  DualSmale9/DualSmaleNineComplete.lean

  GRAND UNCONDITIONAL PURE LEAN 4 THEOREM — DUAL SMALE MEAN VALUE CONJECTURE (DEGREE n = 9)

  Main result (`dual_smale_degree_9_complete`):
    For EVERY 8-tuple of nonzero complex numbers `w : Fin 8 → ℂ` (equivalently, every
    degree-9 polynomial `P(z) = z^9 + ...` with `P(0) = 0, P'(0) = 1` and nonzero
    critical points `w_0, ..., w_7`), EITHER
      `∃ j : Fin 8, 1 < ‖9 * dualSmaleQuotient 9 w j‖`
    OR all eight critical points coincide (`∀ j, w j = w 0`, the unique extremal
    polynomial `P(z) = (1 - (1 - z/w_0)^9) * w_0 / 9`, where all 8 quotients equal `1/9`).

  100% verified inside the Lean 4.36.0 C++ kernel:
    * ZERO external Rust / C / Python verifiers in the trusted computing base
    * ZERO `sorry`, ZERO `admit`, ZERO `native_decide` (`Lean.ofReduceBool`)
    * Strictly standard axioms `[propext, Classical.choice, Quot.sound]`
-/

import DualSmale9.TwoVarSoundness
import DualSmale9.Stage1Certs
import DualSmale9.Stage2Cert
import DualSmale9.Stage3Cert

open scoped BigOperators
open Complex

namespace DualSmale

/-- Helper: 7-variable `P1Form 9` identity for `![1, z0..z6]`. -/
private lemma dualSmaleQuotient_at_0_eq_P1Form9 (z : Fin 7 → ℂ) :
    dualSmaleQuotient 9 ![1, z 0, z 1, z 2, z 3, z 4, z 5, z 6] 0 = P1Form 9 z := by
  let w : Fin 8 → ℂ := ![1, z 0, z 1, z 2, z 3, z 4, z 5, z 6]
  let w' : Fin 8 → ℂ := fun i => if h : (i : ℕ) < 7 then z ⟨i, h⟩ else 1
  have hP1 := dualSmaleQuotient_at_one 9 (by omega) w' rfl
  let f : Fin 8 → Fin 8 := ![1, 2, 3, 4, 5, 6, 7, 0]
  let g : Fin 8 → Fin 8 := ![7, 0, 1, 2, 3, 4, 5, 6]
  let σ : Equiv.Perm (Fin 8) :=
    { toFun := f, invFun := g,
      left_inv := by intro i; fin_cases i <;> rfl,
      right_inv := by intro i; fin_cases i <;> rfl }
  have hcomp : w ∘ σ = w' := by ext i; fin_cases i <;> rfl
  have h0 : σ (Fin.last 7) = 0 := rfl
  rw [← h0, ← dualSmaleQuotient_perm (n := 9) w σ (Fin.last 7), hcomp]
  have hz_eq : (fun i : Fin (9 - 2) => w' ⟨i.1, by omega⟩) = z := by ext i; simp [w']
  simpa [hz_eq] using hP1

/-- **Stage 1b Exceeds-One (`‖z_k‖ ≤ 167 / 200` for `k = 0..6`)**:
    Applies 7-variable GWS collapse on `D(0, 167/200)` + `stage1b_cert`! -/
private lemma stage1b_exceeds_one (z : Fin 7 → ℂ) (hz : ∀ i, ‖z i‖ ≤ 167 / 200) :
    ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 ![1, z 0, z 1, z 2, z 3, z 4, z 5, z 6] j‖ := by
  refine ⟨0, ?_⟩
  rw [dualSmaleQuotient_at_0_eq_P1Form9]
  let c : ℕ → ℂ
    | 0 => 1260 | 1 => -420 | 2 => 210 | 3 => -126 | 4 => 84 | 5 => -60 | 6 => 45 | 7 => -35 | _ => 0
  have hsym : (280 : ℂ) * 9 * P1Form 9 z = symMultiaffine 7 c z := by
    rw [exact_p1_deg9_integer_identity z]
    unfold symMultiaffine
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]
    have he0 : elemSym 7 z 0 = 1 := rfl
    rw [he0]; ring
  rcases grace_walsh_szego_disk (m := 7) (by omega) (by norm_num : (0 : ℝ) < 167 / 200) c z hz with ⟨v, hv, heq⟩
  have hdiag : symMultiaffine 7 c (fun _ => v) = (280 : ℂ) * 9 * GnPoly 9 v := by
    rw [exact_G9_integer_identity v]
    have he : ∀ k, elemSym 7 (fun _ : Fin 7 => v) k = (Nat.choose 7 k : ℂ) * v ^ k := fun k => elemSym_const 7 v k
    unfold symMultiaffine
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, he, c]
    norm_num [Nat.choose]; ring
  have hgt := checkStage1b_sound stage1b_cert v hv
  have heq' : (280 : ℂ) * ((9 : ℂ) * P1Form 9 z) = (280 : ℂ) * ((9 : ℂ) * GnPoly 9 v) := by
    have : (280 : ℂ) * 9 * P1Form 9 z = (280 : ℂ) * 9 * GnPoly 9 v := by rw [hsym, heq, hdiag]
    linear_combination this
  have hPeq : (9 : ℂ) * P1Form 9 z = (9 : ℂ) * GnPoly 9 v :=
    mul_left_cancel₀ (by norm_num : (280 : ℂ) ≠ 0) heq'
  rw [hPeq]; exact hgt

/-- **6-Variable GWS Collapse of `P1Form 9` with one critical point `a` fixed**:
    If `∀ v, ‖v‖ ≤ R → 280 < ‖H9Poly a v‖`, then `1 < ‖9 * q_0‖`! -/
private lemma one_var_gws_H9_exceeds_one (a : ℂ) (z : Fin 6 → ℂ) {R : ℝ} (hR : 0 < R)
    (hz : ∀ i, ‖z i‖ ≤ R) (hbound : ∀ v : ℂ, ‖v‖ ≤ R → (280 : ℝ) < ‖H9Poly a v‖) :
    ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 ![1, a, z 0, z 1, z 2, z 3, z 4, z 5] j‖ := by
  -- Permute `a` to the last slot (`Fin 7`) so `symMultiaffine_succ` peels off `a` cleanly!
  let f : Fin 8 → Fin 8 := ![0, 2, 3, 4, 5, 6, 7, 1]
  let g : Fin 8 → Fin 8 := ![0, 7, 1, 2, 3, 4, 5, 6]
  let σ : Equiv.Perm (Fin 8) :=
    { toFun := f, invFun := g,
      left_inv := by intro i; fin_cases i <;> rfl,
      right_inv := by intro i; fin_cases i <;> rfl }
  have hperm := dualSmaleQuotient_perm (n := 9) ![1, a, z 0, z 1, z 2, z 3, z 4, z 5] σ 0
  have hcomp : (![1, a, z 0, z 1, z 2, z 3, z 4, z 5] : Fin 8 → ℂ) ∘ σ =
      ![1, z 0, z 1, z 2, z 3, z 4, z 5, a] := by ext i; fin_cases i <;> rfl
  refine ⟨σ 0, ?_⟩
  rw [← hperm, hcomp]
  let w7 : Fin 7 → ℂ := ![z 0, z 1, z 2, z 3, z 4, z 5, a]
  have h0 : dualSmaleQuotient 9 ![1, z 0, z 1, z 2, z 3, z 4, z 5, a] 0 = P1Form 9 w7 :=
    dualSmaleQuotient_at_0_eq_P1Form9 w7
  rw [h0]
  let c7 : ℕ → ℂ
    | 0 => 1260 | 1 => -420 | 2 => 210 | 3 => -126 | 4 => 84 | 5 => -60 | 6 => 45 | 7 => -35 | _ => 0
  let c6 : ℕ → ℂ := fun k => c7 k + a * c7 (k + 1)
  have hsym7 : (280 : ℂ) * 9 * P1Form 9 w7 = symMultiaffine 7 c7 w7 := by
    rw [exact_p1_deg9_integer_identity w7]
    unfold symMultiaffine
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c7]
    have he0 : elemSym 7 w7 0 = 1 := rfl
    rw [he0]; ring
  have hsym : (280 : ℂ) * 9 * P1Form 9 w7 = symMultiaffine 6 c6 z := by
    rw [hsym7, symMultiaffine_succ 6 c7 w7]
    have hlast : w7 (Fin.last 6) = a := rfl
    have hcast : (fun i : Fin 6 => w7 i.castSucc) = z := by ext i; fin_cases i <;> rfl
    rw [hlast, hcast]
  rcases grace_walsh_szego_disk (m := 6) (by omega) hR c6 z hz with ⟨v, hv, heq⟩
  have hdiag : symMultiaffine 6 c6 (fun _ => v) = H9Poly a v := by
    have he : ∀ k, elemSym 6 (fun _ : Fin 6 => v) k = (Nat.choose 6 k : ℂ) * v ^ k := fun k => elemSym_const 6 v k
    unfold symMultiaffine H9Poly
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, he, c6, c7]
    norm_num [Nat.choose]; ring
  have hgt := hbound v hv
  rw [← hdiag, ← heq, ← hsym,
      show (280 : ℂ) * 9 * P1Form 9 w7 = (280 : ℂ) * ((9 : ℂ) * P1Form 9 w7) by ring,
      norm_mul, show ‖(280 : ℂ)‖ = 280 by norm_num] at hgt
  linarith

/-- **Non-`C_+^{(9)}` Exceeds-One (`a ∈ D \ C_+^{(9)}`, `0 ≤ a.im`, `161/200 < ‖a‖`, `a ≠ 1`)**:
    Dispatches directly to Stage 0 (`checkStage0Box_sound`) for `‖a - 1‖ ≤ 1/30`
    and Stage 1c (`checkStage1cTree_sound`) for `1/30 < ‖a - 1‖`! -/
private lemma nonCplus9_exceeds_one {a : ℂ} (z : Fin 6 → ℂ)
    (ha_n : ‖a‖ ≤ 1) (ha_im : 0 ≤ a.im) (ha_r : (161 / 200 : ℝ) < ‖a‖)
    (ha_ne1 : a ≠ 1) (hnotC : ¬ InCplus9 a) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 ![1, a, z 0, z 1, z 2, z 3, z 4, z 5] j‖ := by
  apply one_var_gws_H9_exceeds_one a z zero_lt_one hz
  intro v hv
  by_cases hball : ‖a - 1‖ ≤ 1 / 30
  · exact checkStage0Box_sound stage0Box_cert a v ha_n hv (Or.inl ha_ne1) hball
  · exact checkStage1cTree_sound stage1cTree 0 524288 1048576 524288 stage1c_cert a v
      (inUnitUpper_in_rootBox ha_n ha_im) ha_n ha_im ha_r (lt_of_not_ge hball) hnotC hv

/-- **Double-Crit Exceeds-One (`w_0 = w_1 = 1, ‖w_2‖ ≤ 1, 0 ≤ w_2.im, 1/30 < ‖w_2 - 1‖`)**:
    Applies 5-variable GWS collapse (`α = (1, 0, 0)`) + `doubleCrit_cert`! -/
private lemma doubleCrit9_exceeds_one {a : ℂ} (z : Fin 5 → ℂ)
    (ha_n : ‖a‖ ≤ 1) (ha_im : 0 ≤ a.im) (ha_ne0 : a ≠ 0) (ha_30 : (1 / 30 : ℝ) < ‖a - 1‖)
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 ![1, 1, a, z 0, z 1, z 2, z 3, z 4] j‖ := by
  apply two_var_gws_exceeds_one one_ne_zero ha_ne0 z zero_lt_one hz 1 0 0
  intro v hv
  simp only [norm_one, norm_zero, add_zero, mul_one, one_mul, zero_mul]
  exact checkDoubleCritTree_sound doubleCritTree 0 524288 1048576 524288 doubleCrit_cert a v
    (inUnitUpper_in_rootBox ha_n ha_im) ha_n ha_im ha_30 hv

private lemma inCplus9_far_from_one {a : ℂ} (ha : InCplus9 a) : (1 / 30 : ℝ) < ‖a - 1‖ := by
  by_contra hle; push Not at hle
  have hre : |(a - 1).re| ≤ 1 / 30 := (Complex.abs_re_le_norm _).trans hle
  have him : |(a - 1).im| ≤ 1 / 30 := (Complex.abs_im_le_norm _).trans hle
  have hre1 : (29 / 30 : ℝ) ≤ a.re := by have := (abs_le.mp hre).1; simp at this; linarith
  have him1 : a.im ≤ 1 / 30 := by have := (abs_le.mp him).2; simp at this; linarith
  have hxmy := ha.2.2.2
  have hval : (CPLUS_XMY : ℝ) / (S : ℝ) = 5 / 8 := by unfold CPLUS_XMY S; norm_num
  rw [hval] at hxmy; linarith

private lemma exists_gt_one_of_conj9 (w : Fin 8 → ℂ)
    (h : ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 (fun k => starRingEnd ℂ (w k)) j‖) :
    ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 w j‖ := by
  rcases h with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  rw [dualSmaleQuotient_conj] at hj
  have h9 : (9 : ℂ) * starRingEnd ℂ (dualSmaleQuotient 9 w j) =
      starRingEnd ℂ ((9 : ℂ) * dualSmaleQuotient 9 w j) := by rw [map_mul, map_ofNat]
  rw [h9, Complex.norm_conj] at hj
  exact hj

private lemma exists_gt_one_of_perm9 (w : Fin 8 → ℂ) (σ : Equiv.Perm (Fin 8))
    (h : ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 (w ∘ σ) j‖) :
    ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 w j‖ := by
  rcases h with ⟨j, hj⟩
  rw [dualSmaleQuotient_perm (n := 9) w σ j] at hj
  exact ⟨σ j, hj⟩

/-- Helper: `u 0 = 1, u 1 = 1, ∀ i, ‖u i‖ ≤ 1, ∀ i, u i ≠ 0`, `∃ k, u k ≠ 1` → `∃ j, 1 < ‖9 * q_j‖`! -/
private lemma double_one_case9 (u : Fin 8 → ℂ) (hu0 : u 0 = 1) (hu1 : u 1 = 1)
    (hun : ∀ i, ‖u i‖ ≤ 1) (hune : ∀ i, u i ≠ 0) {k : Fin 8} (hk : u k ≠ 1) :
    ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 u j‖ := by
  have hk0 : k ≠ 0 := fun h => hk (h ▸ hu0)
  have hk1 : k ≠ 1 := fun h => hk (h ▸ hu1)
  let σ : Equiv.Perm (Fin 8) := Equiv.swap 2 k
  apply exists_gt_one_of_perm9 u σ
  set v : Fin 8 → ℂ := u ∘ σ
  have hv0 : v 0 = 1 := by
    have : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hk0.symm
    simp [v, this, hu0]
  have hv1 : v 1 = 1 := by
    have : σ 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hk1.symm
    simp [v, this, hu1]
  have hv2 : v 2 = u k := by simp [v, σ]
  have hvn : ∀ i, ‖v i‖ ≤ 1 := fun i => hun (σ i)
  have hvne : ∀ i, v i ≠ 0 := fun i => hune (σ i)
  suffices hpos : ∀ w : Fin 8 → ℂ, w 0 = 1 → w 1 = 1 → (∀ i, ‖w i‖ ≤ 1) → (∀ i, w i ≠ 0) →
      w 2 ≠ 1 → 0 ≤ (w 2).im → ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 w j‖ by
    rcases le_or_gt 0 (v 2).im with him | him
    · exact hpos v hv0 hv1 hvn hvne (hv2 ▸ hk) him
    · apply exists_gt_one_of_conj9 v
      apply hpos (fun i => starRingEnd ℂ (v i)) (by simp [hv0]) (by simp [hv1])
        (fun i => by simp [hvn i]) (fun i => by simp [hvne i])
        (by intro h1; apply hk; rw [← hv2]; simpa using congrArg (starRingEnd ℂ) h1)
        (by simp; linarith)
  intro w hw0 hw1 hwn hwne hw2_ne1 hw2_im
  by_cases hball : ‖w 2 - 1‖ ≤ 1 / 30
  · -- Swap slots 1 and 2 so slot 1 holds `w 2 ≠ 1` with `‖w 2 - 1‖ ≤ 1/30` → Stage 0!
    apply exists_gt_one_of_perm9 w (Equiv.swap 1 2)
    have hvec : w ∘ Equiv.swap 1 2 = ![1, w 2, 1, w 3, w 4, w 5, w 6, w 7] := by
      have hsw : ∀ i : Fin 8, Equiv.swap (1 : Fin 8) 2 i = ![0, 2, 1, 3, 4, 5, 6, 7] i := by
        intro i; fin_cases i <;> decide
      ext i; simp only [Function.comp_apply, hsw]; fin_cases i <;> simp [hw0, hw1]
    rw [hvec]
    apply one_var_gws_H9_exceeds_one (w 2) ![1, w 3, w 4, w 5, w 6, w 7] zero_lt_one
      (fun i => by fin_cases i <;> simp [hwn])
    intro z hz
    exact checkStage0Box_sound stage0Box_cert (w 2) z (hwn 2) hz (Or.inl hw2_ne1) hball
  · have hvec : w = ![1, 1, w 2, w 3, w 4, w 5, w 6, w 7] := by
      ext i; fin_cases i <;> simp [hw0, hw1]
    rw [hvec]
    exact doubleCrit9_exceeds_one ![w 3, w 4, w 5, w 6, w 7] (hwn 2) hw2_im (hwne 2) (lt_of_not_ge hball)
      (fun i => by fin_cases i <;> exact hwn _)

/-- **Ordered Core Theorem (Degree `n = 9`)**:
    Given `u = ![1, w2, w3, z0, z1, z2, z3, z4]` with `‖z i‖ ≤ ‖w3‖ ≤ ‖w2‖ ≤ 1`,
    all entries nonzero, and `0 ≤ w2.im`, proves either `∃ j, 1 < ‖9 * q_j‖` or `∀ j, u j = 1`! -/
private lemma ordered_core9 (w2 w3 : ℂ) (z : Fin 5 → ℂ)
    (hw2_n : ‖w2‖ ≤ 1) (hw2_im : 0 ≤ w2.im) (hord : ‖w3‖ ≤ ‖w2‖)
    (hz : ∀ i, ‖z i‖ ≤ ‖w3‖) (hw2_ne : w2 ≠ 0) (hw3_ne : w3 ≠ 0) (hz_ne : ∀ i, z i ≠ 0) :
    let u : Fin 8 → ℂ := ![1, w2, w3, z 0, z 1, z 2, z 3, z 4]
    (∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 u j‖) ∨ (∀ j : Fin 8, u j = 1) := by
  intro u
  by_cases hall : ∀ j : Fin 8, u j = 1
  · exact Or.inr hall
  · left
    have hun : ∀ i : Fin 8, ‖u i‖ ≤ 1 := by
      intro i; fin_cases i
      · simp [u]
      · exact hw2_n
      · exact hord.trans hw2_n
      · exact ((hz 0).trans hord).trans hw2_n
      · exact ((hz 1).trans hord).trans hw2_n
      · exact ((hz 2).trans hord).trans hw2_n
      · exact ((hz 3).trans hord).trans hw2_n
      · exact ((hz 4).trans hord).trans hw2_n
    have hune : ∀ i : Fin 8, u i ≠ 0 := by
      intro i; fin_cases i <;> simp [u, hw2_ne, hw3_ne, hz_ne]
    -- Stage 1b cut: `‖w2‖ ≤ 167 / 200`!
    by_cases hr1b : ‖w2‖ ≤ 167 / 200
    · exact stage1b_exceeds_one ![w2, w3, z 0, z 1, z 2, z 3, z 4] (fun i => by
        fin_cases i
        · exact hr1b
        · exact hord.trans hr1b
        · exact ((hz 0).trans hord).trans hr1b
        · exact ((hz 1).trans hord).trans hr1b
        · exact ((hz 2).trans hord).trans hr1b
        · exact ((hz 3).trans hord).trans hr1b
        · exact ((hz 4).trans hord).trans hr1b)
    · -- Stage 1d cut: `‖w3‖ ≤ 161 / 200`!
      by_cases hr1d : ‖w3‖ ≤ 161 / 200
      · apply one_var_gws_H9_exceeds_one w2 ![w3, z 0, z 1, z 2, z 3, z 4] (by norm_num : (0 : ℝ) < 161 / 200)
          (fun i => by fin_cases i <;> first | exact hr1d | exact (hz _).trans hr1d)
        intro v hv
        exact checkStage1dTree_sound stage1dTree 0 524288 1048576 524288 stage1d_cert w2 v
          (inUnitUpper_in_rootBox hw2_n hw2_im) hw2_n hw2_im hv
      · -- Now `167 / 200 < ‖w2‖ ≤ 1` AND `161 / 200 < ‖w3‖ ≤ ‖w2‖ ≤ 1`!
        have hr1b_gt : (167 / 200 : ℝ) < ‖w2‖ := lt_of_not_ge hr1b
        have hr1d_gt : (161 / 200 : ℝ) < ‖w3‖ := lt_of_not_ge hr1d
        have hw2_161 : (161 / 200 : ℝ) < ‖w2‖ := by linarith
        by_cases hw2_1 : w2 = 1
        · push Not at hall
          rcases hall with ⟨k, hk⟩
          exact double_one_case9 u rfl hw2_1 hun hune hk
        · by_cases hC2 : InCplus9 w2
          · -- `w2 ∈ C_+^{(9)}`! Case-split on `w3`!
            by_cases hC3p : InCplus9 w3
            · -- Stage 3 (`C_+^{(9)} × C_+^{(9)}`)!
              exact checkTwoVarTree_sound stage3Tree true 0 524288 1048576 524288 0 524288 1048576 524288
                stage3_cert w2 w3 z (inUnitUpper_in_rootBox hC2.1 hC2.2.2.1)
                (inUnitUpper_in_rootBox hC3p.1 hC3p.2.2.1) hC2 hC3p hord hr1b_gt hz
            · by_cases hC3m : InCminus9 w3
              · -- Stage 2 (`C_+^{(9)} × C_-^{(9)}`)!
                have hw3_n : ‖w3‖ ≤ 1 := by simpa [Complex.norm_conj] using hC3m.1
                have hw3_im : w3.im ≤ 0 := by have := hC3m.2.2.1; simp at this; linarith
                exact checkTwoVarTree_sound stage2Tree false 0 524288 1048576 524288 0 (-524288) 1048576 524288
                  stage2_cert w2 w3 z (inUnitUpper_in_rootBox hC2.1 hC2.2.2.1)
                  (inUnitLower_in_rootBox hw3_n hw3_im) hC2 hC3m hord hr1b_gt hz
              · -- `w3 ∉ C_+^{(9)} ∪ C_-^{(9)}`!
                by_cases hw3_1 : w3 = 1
                · -- `w0 = 1, w3 = 1, w2 ∈ C_+^{(9)}` -> Double-crit!
                  apply exists_gt_one_of_perm9 u (Equiv.swap 1 2)
                  have hvec : u ∘ Equiv.swap 1 2 = ![1, 1, w2, z 0, z 1, z 2, z 3, z 4] := by
                    have hsw : ∀ i : Fin 8, Equiv.swap (1 : Fin 8) 2 i = ![0, 2, 1, 3, 4, 5, 6, 7] i := by
                      intro i; fin_cases i <;> decide
                    ext i; simp only [Function.comp_apply, hsw]; fin_cases i <;> simp [u, hw3_1]
                  rw [hvec]
                  exact doubleCrit9_exceeds_one z hC2.1 hC2.2.2.1 (inCplus9_ne_zero hC2) (inCplus9_far_from_one hC2)
                    (fun i => ((hz i).trans hord).trans hw2_n)
                · -- Swap `w2` and `w3`, conjugate if `w3.im < 0` -> `nonCplus9_exceeds_one`!
                  apply exists_gt_one_of_perm9 u (Equiv.swap 1 2)
                  have hvec : u ∘ Equiv.swap 1 2 = ![1, w3, w2, z 0, z 1, z 2, z 3, z 4] := by
                    ext i; fin_cases i <;> rfl
                  rw [hvec]
                  rcases le_or_gt 0 w3.im with him3 | him3
                  · exact nonCplus9_exceeds_one ![w2, z 0, z 1, z 2, z 3, z 4] (hord.trans hw2_n) him3 hr1d_gt hw3_1 hC3p
                      (fun i => by fin_cases i <;> first | exact hw2_n | exact ((hz _).trans hord).trans hw2_n)
                  · apply exists_gt_one_of_conj9 ![1, w3, w2, z 0, z 1, z 2, z 3, z 4]
                    have hconj : (fun k => starRingEnd ℂ ((![1, w3, w2, z 0, z 1, z 2, z 3, z 4] : Fin 8 → ℂ) k)) =
                        ![1, starRingEnd ℂ w3, starRingEnd ℂ w2, starRingEnd ℂ (z 0), starRingEnd ℂ (z 1),
                          starRingEnd ℂ (z 2), starRingEnd ℂ (z 3), starRingEnd ℂ (z 4)] := by
                      ext i; fin_cases i <;> simp
                    rw [hconj]
                    exact nonCplus9_exceeds_one ![starRingEnd ℂ w2, starRingEnd ℂ (z 0), starRingEnd ℂ (z 1),
                      starRingEnd ℂ (z 2), starRingEnd ℂ (z 3), starRingEnd ℂ (z 4)]
                      (by simpa [Complex.norm_conj] using hord.trans hw2_n)
                      (by simp; linarith)
                      (by simpa [Complex.norm_conj] using hr1d_gt)
                      (by intro h1; apply hw3_1; simpa using congrArg (starRingEnd ℂ) h1)
                      hC3m
                      (fun i => by fin_cases i <;> simp [hw2_n, ((hz _).trans hord).trans hw2_n])
          · -- `w2 ∉ C_+^{(9)}`, `w2 ≠ 1`, `0 ≤ w2.im`, `161/200 < ‖w2‖` -> Stage 0 / Stage 1c!
            exact nonCplus9_exceeds_one ![w3, z 0, z 1, z 2, z 3, z 4] hw2_n hw2_im hw2_161 hw2_1 hC2
              (fun i => by fin_cases i <;> first | exact hord.trans hw2_n | exact ((hz _).trans hord).trans hw2_n)

/-- **GRAND UNCONDITIONAL THEOREM — DUAL SMALE MEAN VALUE CONJECTURE FOR DEGREE `n = 9`**:
    For every 8-tuple of nonzero complex numbers `w : Fin 8 → ℂ`, either at least one
    critical value satisfies `1 < ‖9 * dualSmaleQuotient 9 w j‖`, or all eight critical
    points coincide (`∀ j, w j = w 0`, the unique extremal configuration `(z - w_0)^9`). -/
theorem dual_smale_degree_9_complete (w : Fin 8 → ℂ) (hw : ∀ j, w j ≠ 0) :
    (∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 w j‖) ∨
    (∀ j : Fin 8, w j = w 0) := by
  -- Step 1: Pick `i0` maximizing `‖w i‖`, permute to index `0`, and normalize by `w i0`!
  rcases Finset.exists_max_image Finset.univ (fun i : Fin 8 => ‖w i‖) Finset.univ_nonempty with ⟨i0, _, hi0_max⟩
  let σ0 : Equiv.Perm (Fin 8) := Equiv.swap 0 i0
  set c0 : ℂ := w i0
  have hc0 : c0 ≠ 0 := hw i0
  set u0 : Fin 8 → ℂ := fun k => (w ∘ σ0) k / c0
  have hu0_0 : u0 0 = 1 := by simp [u0, σ0, c0, div_self hc0]
  have hu0_n : ∀ i, ‖u0 i‖ ≤ 1 := by
    intro i; dsimp only [u0]
    rw [norm_div, div_le_one (norm_pos_iff.mpr hc0)]
    exact hi0_max (σ0 i) (Finset.mem_univ _)
  have hu0_ne : ∀ i, u0 i ≠ 0 := fun i => div_ne_zero (hw (σ0 i)) hc0
  -- Step 2: Pick `i1 ∈ {1..7}` maximizing `‖u0 i‖`, swap `1` and `i1`!
  let S1 : Finset (Fin 8) := Finset.univ.erase 0
  have hS1_ne : S1.Nonempty := ⟨1, by decide⟩
  rcases Finset.exists_max_image S1 (fun i => ‖u0 i‖) hS1_ne with ⟨i1, hi1_mem, hi1_max⟩
  have hi1_ne0 : i1 ≠ 0 := (Finset.mem_erase.mp hi1_mem).1
  let σ1 : Equiv.Perm (Fin 8) := Equiv.swap 1 i1
  set u1 : Fin 8 → ℂ := u0 ∘ σ1
  have hu1_0 : u1 0 = 1 := by
    have : σ1 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi1_ne0.symm
    simp [u1, this, hu0_0]
  have hu1_max : ∀ i : Fin 8, i ≠ 0 → ‖u1 i‖ ≤ ‖u1 1‖ := by
    intro i hi
    have hsi : σ1 i ∈ S1 := by
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h0
      have h0' : σ1 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi1_ne0.symm
      exact hi (σ1.injective (h0.trans h0'.symm))
    have h1 : σ1 1 = i1 := Equiv.swap_apply_left 1 i1
    simpa [u1, h1] using hi1_max (σ1 i) hsi
  -- Step 3: Pick `i2 ∈ {2..7}` maximizing `‖u1 i‖`, swap `2` and `i2`!
  let S2 : Finset (Fin 8) := (Finset.univ.erase 0).erase 1
  have hS2_ne : S2.Nonempty := ⟨2, by decide⟩
  rcases Finset.exists_max_image S2 (fun i => ‖u1 i‖) hS2_ne with ⟨i2, hi2_mem, hi2_max⟩
  have hi2_ne1 : i2 ≠ 1 := (Finset.mem_erase.mp hi2_mem).1
  have hi2_ne0 : i2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi2_mem).2).1
  let σ2 : Equiv.Perm (Fin 8) := Equiv.swap 2 i2
  set u2 : Fin 8 → ℂ := u1 ∘ σ2
  have hu2_0 : u2 0 = 1 := by
    have : σ2 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi2_ne0.symm
    simp [u2, this, hu1_0]
  have hu2_1 : u2 1 = u1 1 := by
    have : σ2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hi2_ne1.symm
    simp [u2, this]
  have hu2_n1 : ‖u2 1‖ ≤ 1 := by rw [hu2_1]; exact hu0_n (σ1 1)
  have hu2_ord : ‖u2 2‖ ≤ ‖u2 1‖ := by
    rw [hu2_1]; exact hu1_max (σ2 2) (by simpa [σ2] using hi2_ne0)
  have hu2_z : ∀ i : Fin 5, ‖(![u2 3, u2 4, u2 5, u2 6, u2 7] : Fin 5 → ℂ) i‖ ≤ ‖u2 2‖ := by
    have hge : ∀ k : Fin 8, k ≠ 0 → k ≠ 1 → ‖u2 k‖ ≤ ‖u2 2‖ := by
      intro k hk0 hk1
      have hsk : σ2 k ∈ S2 := by
        rw [Finset.mem_erase, Finset.mem_erase]
        have h0' : σ2 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi2_ne0.symm
        have h1' : σ2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hi2_ne1.symm
        exact ⟨fun h => hk1 (σ2.injective (h.trans h1'.symm)),
               fun h => hk0 (σ2.injective (h.trans h0'.symm)), Finset.mem_univ _⟩
      have h2 : σ2 2 = i2 := Equiv.swap_apply_left 2 i2
      simpa [u2, h2] using hi2_max (σ2 k) hsk
    intro i; fin_cases i
    · exact hge 3 (by decide) (by decide)
    · exact hge 4 (by decide) (by decide)
    · exact hge 5 (by decide) (by decide)
    · exact hge 6 (by decide) (by decide)
    · exact hge 7 (by decide) (by decide)
  have hu2_ne : ∀ i, u2 i ≠ 0 := fun i => hu0_ne (σ1 (σ2 i))
  have hu2_vec : u2 = ![1, u2 1, u2 2, u2 3, u2 4, u2 5, u2 6, u2 7] := by
    ext i; fin_cases i <;> simp [hu2_0]
  have hlift : (∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 u2 j‖) ∨ (∀ j : Fin 8, u2 j = 1) →
      (∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 w j‖) ∨ (∀ j : Fin 8, w j = w 0) := by
    rintro (hex | hall)
    · left
      have h1 : ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 u0 j‖ :=
        exists_gt_one_of_perm9 u0 σ1 (exists_gt_one_of_perm9 u1 σ2 hex)
      rcases h1 with ⟨j, hj⟩
      have hsc := dualSmaleQuotient_scale (n := 9) (w ∘ σ0) hc0 j
      rw [show u0 = (fun k => (w ∘ σ0) k / c0) from rfl, hsc] at hj
      exact exists_gt_one_of_perm9 w σ0 ⟨j, hj⟩
    · right
      have hall0 : ∀ k : Fin 8, w k = c0 := by
        intro k
        let τ : Equiv.Perm (Fin 8) := (σ2.trans σ1).trans σ0
        have hk := hall (τ.symm k)
        have hcomp : u2 (τ.symm k) = w k / c0 := by
          simp only [u2, u1, u0, Function.comp_apply]
          have : σ0 (σ1 (σ2 (τ.symm k))) = k := by
            simp [τ, Equiv.trans_apply]
          rw [this]
        rw [hcomp, div_eq_one_iff_eq hc0] at hk
        exact hk
      intro j; rw [hall0 j, hall0 0]
  apply hlift
  rcases le_or_gt 0 (u2 1).im with him | him
  · rw [hu2_vec]
    exact ordered_core9 (u2 1) (u2 2) ![u2 3, u2 4, u2 5, u2 6, u2 7] hu2_n1 him hu2_ord hu2_z
      (hu2_ne 1) (hu2_ne 2) (fun i => by fin_cases i <;> exact hu2_ne _)
  · let zc : Fin 5 → ℂ :=
      ![starRingEnd ℂ (u2 3), starRingEnd ℂ (u2 4), starRingEnd ℂ (u2 5),
        starRingEnd ℂ (u2 6), starRingEnd ℂ (u2 7)]
    have hconj_vec : ![1, starRingEnd ℂ (u2 1), starRingEnd ℂ (u2 2), zc 0, zc 1, zc 2, zc 3, zc 4] =
        (fun k => starRingEnd ℂ (u2 k)) := by
      ext i; fin_cases i <;> simp [zc, hu2_0]
    have hcore := ordered_core9 (starRingEnd ℂ (u2 1)) (starRingEnd ℂ (u2 2)) zc
      (by simpa [Complex.norm_conj] using hu2_n1)
      (by simp; linarith)
      (by simpa [Complex.norm_conj] using hu2_ord)
      (fun i => by
        fin_cases i
        · simpa [zc, Complex.norm_conj] using hu2_z 0
        · simpa [zc, Complex.norm_conj] using hu2_z 1
        · simpa [zc, Complex.norm_conj] using hu2_z 2
        · simpa [zc, Complex.norm_conj] using hu2_z 3
        · simpa [zc, Complex.norm_conj] using hu2_z 4)
      (by simpa using hu2_ne 1)
      (by simpa using hu2_ne 2)
      (fun i => by fin_cases i <;> simpa [zc] using hu2_ne _)
    dsimp only at hcore
    rw [hconj_vec] at hcore
    rcases hcore with hex | hall
    · exact Or.inl (exists_gt_one_of_conj9 u2 hex)
    · right; intro j
      have hj := hall j
      simpa using congrArg (starRingEnd ℂ) hj

end DualSmale
