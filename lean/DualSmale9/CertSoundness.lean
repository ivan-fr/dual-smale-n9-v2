/-
  DualSmale9/CertSoundness.lean

  Complete formal soundness proofs for:
    * Part 1: Box geometry (`InBox`, `InCplus9`, `InCminus9`), radius cuts (`161/200`, `167/200`,
              Stage 0 `1/30`), and fixed-point rounding error bounds (`fpMul`, `fpPow`,
              `fpRealPow`, `approxInv`).
    * Part 2: Stage 0 (`checkStage0Box`, `checkStage0A1`), Stage 1b (`checkStage1b`),
              Stage 1d (`checkStage1dTree`), DoubleCrit (`checkDoubleCritTree`),
              and Stage 1c (`checkStage1cTree`).
-/

import DualSmale9.CertEngine
import DualSmale9.Stage0Expanded
import DualSmale9.TwoVarGWS

open scoped BigOperators
open Complex Metric Set

namespace DualSmale

private lemma int_cast_nn {n : Int} (h : 0 ≤ n) : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
private lemma S_pos_Int : (0 : Int) < S := by unfold S; omega

-- ============================================================================
-- PART 1: BOX GEOMETRY, DANGER CAP `C_+^{(9)}`, AND FIXED-POINT ERROR BOUNDS
-- ============================================================================

/-- Complex box `[x - hx, x + hx]/S × [y - hy, y + hy]/S`. -/
def InBox (x y hx hy : Int) (w : ℂ) : Prop :=
  ((x - hx : Int) : ℝ) / (S : ℝ) ≤ w.re ∧ w.re ≤ ((x + hx : Int) : ℝ) / (S : ℝ) ∧
  ((y - hy : Int) : ℝ) / (S : ℝ) ≤ w.im ∧ w.im ≤ ((y + hy : Int) : ℝ) / (S : ℝ)

/-- Degree-9 upper danger cap `C_+^{(9)}`:
    `161/200 < ‖w‖ ≤ 1`, `0 ≤ w.im`, `w.re - w.im ≤ CPLUS_XMY / S` (`645120 / 2^20`). -/
def InCplus9 (w : ℂ) : Prop :=
  ‖w‖ ≤ 1 ∧ (161 / 200 : ℝ) < ‖w‖ ∧ 0 ≤ w.im ∧ w.re - w.im ≤ (CPLUS_XMY : ℝ) / (S : ℝ)

/-- Lower danger cap `C_-^{(9)} = conj(C_+^{(9)})`. -/
def InCminus9 (w : ℂ) : Prop := InCplus9 (starRingEnd ℂ w)

lemma inCplus9_ne_zero {w : ℂ} (h : InCplus9 w) : w ≠ 0 := by
  intro h0; have := h.2.1; rw [h0, norm_zero] at this; norm_num at this

lemma inCminus9_ne_zero {w : ℂ} (h : InCminus9 w) : w ≠ 0 := by
  intro h0; have := inCplus9_ne_zero h; rw [h0, map_zero] at this; exact this rfl

lemma inUnitUpper_in_rootBox {w : ℂ} (hw : ‖w‖ ≤ 1) (him : 0 ≤ w.im) :
    InBox 0 (S / 2) S (S / 2) w := by
  have hS := S_pos_R
  have hre : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw
  have him_le : w.im ≤ 1 := (abs_le.mp ((Complex.abs_im_le_norm w).trans hw)).2
  have hSv : (S : ℝ) = 1048576 := by unfold S; norm_num
  have hSh : ((S / 2 : Int) : ℝ) = 524288 := by unfold S; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (abs_le.mp hre).1; rw [show ((0 - S : Int) : ℝ) / (S : ℝ) = -1 by rw [Int.cast_sub, Int.cast_zero, zero_sub, neg_div, div_self (ne_of_gt hS)]]; linarith
  · have := (abs_le.mp hre).2; rw [show ((0 + S : Int) : ℝ) / (S : ℝ) = 1 by rw [Int.cast_add, Int.cast_zero, zero_add, div_self (ne_of_gt hS)]]; linarith
  · rw [show ((S / 2 - S / 2 : Int) : ℝ) / (S : ℝ) = 0 by simp]; exact him
  · rw [show ((S / 2 + S / 2 : Int) : ℝ) / (S : ℝ) = 1 by rw [Int.cast_add, hSh, hSv]; norm_num]; exact him_le

lemma inUnitLower_in_rootBox {w : ℂ} (hw : ‖w‖ ≤ 1) (him : w.im ≤ 0) :
    InBox 0 (-(S / 2)) S (S / 2) w := by
  have h := inUnitUpper_in_rootBox (w := starRingEnd ℂ w) (by simpa using hw) (by simpa using him)
  simp only [InBox, Complex.conj_re, Complex.conj_im] at h ⊢
  have hS : (S : ℝ) = 1048576 := by unfold S; norm_num
  have hSh : ((S / 2 : Int) : ℝ) = 524288 := by unfold S; norm_num
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · have := h.2.2.2; push_cast at this ⊢; rw [hSh, hS] at this ⊢; linarith
  · have := h.2.2.1; push_cast at this ⊢; rw [hSh, hS] at this ⊢; linarith

lemma inBox_splitX {x y hx hy nh : Int} {w : ℂ} (hw : InBox x y hx hy w) (heq : 2 * nh = hx) :
    InBox (x - nh) y nh hy w ∨ InBox (x + nh) y nh hy w := by
  rcases le_or_gt w.re ((x : ℝ) / (S : ℝ)) with hle | hgt
  · left; refine ⟨?_, ?_, hw.2.2.1, hw.2.2.2⟩
    · have : ((x - nh - nh : Int) : ℝ) = ((x - hx : Int) : ℝ) := by exact_mod_cast (by omega : x - nh - nh = x - hx)
      rw [this]; exact hw.1
    · have : ((x - nh + nh : Int) : ℝ) = (x : ℝ) := by exact_mod_cast (by omega : x - nh + nh = x)
      rw [this]; exact hle
  · right; refine ⟨?_, ?_, hw.2.2.1, hw.2.2.2⟩
    · have : ((x + nh - nh : Int) : ℝ) = (x : ℝ) := by exact_mod_cast (by omega : x + nh - nh = x)
      rw [this]; exact le_of_lt hgt
    · have : ((x + nh + nh : Int) : ℝ) = ((x + hx : Int) : ℝ) := by exact_mod_cast (by omega : x + nh + nh = x + hx)
      rw [this]; exact hw.2.1

lemma inBox_splitY {x y hx hy nh : Int} {w : ℂ} (hw : InBox x y hx hy w) (heq : 2 * nh = hy) :
    InBox x (y - nh) hx nh w ∨ InBox x (y + nh) hx nh w := by
  rcases le_or_gt w.im ((y : ℝ) / (S : ℝ)) with hle | hgt
  · left; refine ⟨hw.1, hw.2.1, ?_, ?_⟩
    · have : ((y - nh - nh : Int) : ℝ) = ((y - hy : Int) : ℝ) := by exact_mod_cast (by omega : y - nh - nh = y - hy)
      rw [this]; exact hw.2.2.1
    · have : ((y - nh + nh : Int) : ℝ) = (y : ℝ) := by exact_mod_cast (by omega : y - nh + nh = y)
      rw [this]; exact hle
  · right; refine ⟨hw.1, hw.2.1, ?_, ?_⟩
    · have : ((y + nh - nh : Int) : ℝ) = (y : ℝ) := by exact_mod_cast (by omega : y + nh - nh = y)
      rw [this]; exact le_of_lt hgt
    · have : ((y + nh + nh : Int) : ℝ) = ((y + hy : Int) : ℝ) := by exact_mod_cast (by omega : y + nh + nh = y + hy)
      rw [this]; exact hw.2.2.2

lemma inBox_dw_bounds {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w)
    (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (hok : (normUpperChecked ⟨hx, hy⟩).1 = true) :
    let dw := w - (⟨x, y⟩ : GInt).toScaled
    |dw.re| ≤ (hx : ℝ) / (S : ℝ) ∧ |dw.im| ≤ (hy : ℝ) / (S : ℝ) ∧
    ‖dw‖ ≤ ((normUpperChecked ⟨hx, hy⟩).2 : ℝ) / (S : ℝ) := by
  intro dw
  have hS := S_pos_R
  have hdre : dw.re = w.re - (x : ℝ) / (S : ℝ) := by simp [dw, GInt.toScaled_re]
  have hdim : dw.im = w.im - (y : ℝ) / (S : ℝ) := by simp [dw, GInt.toScaled_im]
  have hre_abs : |dw.re| ≤ (hx : ℝ) / (S : ℝ) := by
    rw [hdre, abs_le]; have h1 := hw.1; have h2 := hw.2.1; push_cast at h1 h2
    rw [sub_div] at h1; rw [add_div] at h2; constructor <;> linarith
  have him_abs : |dw.im| ≤ (hy : ℝ) / (S : ℝ) := by
    rw [hdim, abs_le]; have h1 := hw.2.2.1; have h2 := hw.2.2.2; push_cast at h1 h2
    rw [sub_div] at h1; rw [add_div] at h2; constructor <;> linarith
  refine ⟨hre_abs, him_abs, ?_⟩
  have hn := normUpperChecked_sound hok rfl
  have hsq : ‖dw‖ ^ 2 ≤ (((normUpperChecked ⟨hx, hy⟩).2 : ℝ) / (S : ℝ)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, div_pow]
    have h1 : dw.re * dw.re ≤ ((hx : ℝ) / (S : ℝ)) ^ 2 := by nlinarith [abs_le.mp hre_abs]
    have h2 : dw.im * dw.im ≤ ((hy : ℝ) / (S : ℝ)) ^ 2 := by nlinarith [abs_le.mp him_abs]
    have h3 : (hx : ℝ) ^ 2 + (hy : ℝ) ^ 2 ≤ ((normUpperChecked ⟨hx, hy⟩).2 : ℝ) ^ 2 := by
      have hg : ‖(⟨hx, hy⟩ : GInt).toComplex‖ ^ 2 = (hx : ℝ) ^ 2 + (hy : ℝ) ^ 2 := by
        rw [← GInt.normSq_toReal]; simp [GInt.normSq]; push_cast; ring
      nlinarith [hn.1, hn.2, norm_nonneg (⟨hx, hy⟩ : GInt).toComplex]
    have hsum : ((hx : ℝ) / (S : ℝ)) ^ 2 + ((hy : ℝ) / (S : ℝ)) ^ 2 = ((hx : ℝ) ^ 2 + (hy : ℝ) ^ 2) / (S : ℝ) ^ 2 := by ring
    linarith [div_le_div_of_nonneg_right h3 (sq_nonneg (S : ℝ))]
  nlinarith [norm_nonneg dw, div_nonneg hn.2 (le_of_lt hS)]

private lemma interval_min_abs_le {lo hi : Int} {t : ℝ}
    (hlo : (lo : ℝ) / (S : ℝ) ≤ t) (hhi : t ≤ (hi : ℝ) / (S : ℝ)) :
    0 ≤ ((if lo <= 0 && 0 <= hi then (0 : Int)
          else min (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs) : Int) : ℝ) ∧
    ((if lo <= 0 && 0 <= hi then (0 : Int)
      else min (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs) : Int) : ℝ) / (S : ℝ) ≤ |t| := by
  have hS := S_pos_R
  set m : Int := if lo <= 0 && 0 <= hi then 0 else min (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs)
  by_cases h0 : lo ≤ 0 ∧ 0 ≤ hi
  · have hm : m = 0 := by simp [m, h0]
    rw [hm]; simp [abs_nonneg]
  · have hm : m = min (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs) := by
      dsimp only [m]; simp only [Bool.and_eq_true, decide_eq_true_eq, h0, ↓reduceIte]
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := by
      rw [hm]; apply int_cast_nn; exact le_min (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    refine ⟨hmnn, ?_⟩; rw [hm]
    have hcases : 0 < lo ∨ hi < 0 := by omega
    rcases hcases with hpos | hneg
    · have hlo_abs : (Int.ofNat lo.natAbs : Int) = lo := by cases lo with | ofNat n => rfl | negSucc n => omega
      have hle : (min (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs) : Int) ≤ lo := (min_le_left _ _).trans (le_of_eq hlo_abs)
      exact (div_le_div_of_nonneg_right (Int.cast_le.mpr hle) (le_of_lt hS)).trans (hlo.trans (le_abs_self t))
    · have hhi_abs : (Int.ofNat hi.natAbs : Int) = -hi := by
        cases hi with | ofNat n => exfalso; exact not_lt_of_ge (Int.natCast_nonneg n) hneg | negSucc n => rfl
      have hle : (min (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs) : Int) ≤ -hi := (min_le_right _ _).trans (le_of_eq hhi_abs)
      have h1 := div_le_div_of_nonneg_right (Int.cast_le.mpr hle) (le_of_lt hS)
      have h2 : ((-hi : Int) : ℝ) / (S : ℝ) ≤ -t := by push_cast; rw [neg_div]; linarith
      exact h1.trans (h2.trans (neg_le_abs t))

lemma interval_max_abs_ge {lo hi : Int} {t : ℝ}
    (hlo : (lo : ℝ) / (S : ℝ) ≤ t) (hhi : t ≤ (hi : ℝ) / (S : ℝ)) :
    |t| ≤ ((max (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs) : Int) : ℝ) / (S : ℝ) := by
  have hS := S_pos_R
  set m : Int := max (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs)
  have h1 : -(m : ℝ) ≤ (lo : ℝ) := by
    have : -m ≤ lo := by
      have hml : (Int.ofNat lo.natAbs : Int) ≤ m := le_max_left _ _
      have hlo_ge : -(Int.ofNat lo.natAbs : Int) ≤ lo := by cases lo with | ofNat n => dsimp [Int.natAbs]; omega | negSucc n => dsimp [Int.natAbs]; omega
      omega
    exact_mod_cast this
  have h2 : (hi : ℝ) ≤ (m : ℝ) := by
    have : hi ≤ m := by
      have hmr : (Int.ofNat hi.natAbs : Int) ≤ m := le_max_right _ _
      have hhi_le : hi ≤ (Int.ofNat hi.natAbs : Int) := by cases hi with | ofNat n => dsimp [Int.natAbs]; omega | negSucc n => dsimp [Int.natAbs]; omega
      omega
    exact_mod_cast this
  rw [abs_le]
  exact ⟨by calc -((m : ℝ) / (S : ℝ)) = (-(m : ℝ)) / (S : ℝ) := by ring
      _ ≤ (lo : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hS)
      _ ≤ t := hlo, hhi.trans (div_le_div_of_nonneg_right h2 (le_of_lt hS))⟩

lemma boxRminSq_le {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w) :
    (boxRminSq x y hx hy : ℝ) / (S : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by
  have hS := S_pos_R
  set mx : Int := if x - hx <= 0 && 0 <= x + hx then 0 else min (Int.ofNat (x - hx).natAbs) (Int.ofNat (x + hx).natAbs)
  set my : Int := if y - hy <= 0 && 0 <= y + hy then 0 else min (Int.ofNat (y - hy).natAbs) (Int.ofNat (y + hy).natAbs)
  have hx' := interval_min_abs_le hw.1 hw.2.1
  have hy' := interval_min_abs_le hw.2.2.1 hw.2.2.2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hdef : (boxRminSq x y hx hy : ℝ) = (mx : ℝ) * (mx : ℝ) + (my : ℝ) * (my : ℝ) := by
    change ((mx * mx + my * my : Int) : ℝ) = _; push_cast; rfl
  rw [hdef]
  have hsqx : ((mx : ℝ) / (S : ℝ)) ^ 2 ≤ w.re * w.re := by
    have hsq : |w.re| ^ 2 = w.re * w.re := by rw [sq_abs, sq]
    nlinarith [hx'.2, div_nonneg hx'.1 (le_of_lt hS)]
  have hsqy : ((my : ℝ) / (S : ℝ)) ^ 2 ≤ w.im * w.im := by
    have hsq : |w.im| ^ 2 = w.im * w.im := by rw [sq_abs, sq]
    nlinarith [hy'.2, div_nonneg hy'.1 (le_of_lt hS)]
  have hsum : ((mx : ℝ) * (mx : ℝ) + (my : ℝ) * (my : ℝ)) / (S : ℝ) ^ 2 =
      ((mx : ℝ) / (S : ℝ)) ^ 2 + ((my : ℝ) / (S : ℝ)) ^ 2 := by ring
  linarith

lemma boxRmaxSq_ge {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w) (hwn : ‖w‖ ≤ 1) :
    ‖w‖ ^ 2 ≤ (boxRmaxSq x y hx hy : ℝ) / (S : ℝ) ^ 2 := by
  have hS := S_pos_R
  set mx : Int := max (Int.ofNat (x - hx).natAbs) (Int.ofNat (x + hx).natAbs)
  set my : Int := max (Int.ofNat (y - hy).natAbs) (Int.ofNat (y + hy).natAbs)
  have hx' := interval_max_abs_ge hw.1 hw.2.1
  have hy' := interval_max_abs_ge hw.2.2.1 hw.2.2.2
  have hdef : boxRmaxSq x y hx hy = min (S * S) (mx * mx + my * my) := rfl
  rw [hdef]
  rcases le_total (S * S) (mx * mx + my * my) with hle | hge
  · rw [min_eq_left hle]; push_cast
    have : ((S : ℝ) * (S : ℝ)) / (S : ℝ) ^ 2 = 1 := by field_simp [ne_of_gt hS]
    rw [this]; nlinarith [norm_nonneg w]
  · rw [min_eq_right hge]; push_cast
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hsqx : w.re * w.re ≤ ((mx : ℝ) / (S : ℝ)) ^ 2 := by
      have hsq : |w.re| ^ 2 = w.re * w.re := by rw [sq_abs, sq]
      nlinarith [hx', abs_nonneg w.re]
    have hsqy : w.im * w.im ≤ ((my : ℝ) / (S : ℝ)) ^ 2 := by
      have hsq : |w.im| ^ 2 = w.im * w.im := by rw [sq_abs, sq]
      nlinarith [hy', abs_nonneg w.im]
    have hsum : ((mx : ℝ) * (mx : ℝ) + (my : ℝ) * (my : ℝ)) / (S : ℝ) ^ 2 =
        ((mx : ℝ) / (S : ℝ)) ^ 2 + ((my : ℝ) / (S : ℝ)) ^ 2 := by ring
    linarith

lemma rminLbChecked_sound {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w)
    (hok : (rminLbChecked x y hx hy).1 = true) :
    0 ≤ ((rminLbChecked x y hx hy).2 : ℝ) ∧ ((rminLbChecked x y hx hy).2 : ℝ) / (S : ℝ) ≤ ‖w‖ := by
  have hS := S_pos_R
  have hmin0 := boxRminSq_le hw
  unfold rminLbChecked at hok ⊢; dsimp only at hok ⊢
  set n : Int := boxRminSq x y hx hy
  set mx : Int := if x - hx <= 0 && 0 <= x + hx then 0 else min (Int.ofNat (x - hx).natAbs) (Int.ofNat (x + hx).natAbs)
  set my : Int := if y - hy <= 0 && 0 <= y + hy then 0 else min (Int.ofNat (y - hy).natAbs) (Int.ofNat (y + hy).natAbs)
  have hmin : (n : ℝ) / (S : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := hmin0
  by_cases hn : n ≤ 0
  · rw [if_pos hn]; simp [norm_nonneg]
  · rw [if_neg hn] at hok ⊢
    set x0 : Int := mx + my
    by_cases hx0 : x0 ≤ 0
    · rw [if_pos hx0] at hok; simp at hok
    · rw [if_neg hx0] at hok ⊢
      set x1 : Int := (x0 + n / x0) / 2
      set x2 : Int := if x1 <= 0 then 1 else (x1 + n / x1) / 2
      set x3 : Int := if x2 <= 0 then 1 else (x2 + n / x2) / 2
      set r : Int := if x3 * x3 > n then (if (x3 - 1) * (x3 - 1) > n then x3 - 2 else x3 - 1) else x3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hrnn : (0 : ℝ) ≤ (r : ℝ) := int_cast_nn hok.1
      refine ⟨hrnn, ?_⟩
      have hsq : ((r : ℝ) / (S : ℝ)) ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [div_pow]
        have h1 : (r : ℝ) ^ 2 / (S : ℝ) ^ 2 ≤ (n : ℝ) / (S : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          have : ((r * r : Int) : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr hok.2
          push_cast at this; linarith
        exact h1.trans hmin
      nlinarith [norm_nonneg w, div_nonneg hrnn (le_of_lt hS)]

lemma boxInR1d_sound {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w) (hwn : ‖w‖ ≤ 1)
    (h : boxInR1d x y hx hy = true) : ‖w‖ ≤ 161 / 200 := by
  unfold boxInR1d at h; simp only [decide_eq_true_eq] at h
  have hmax := boxRmaxSq_ge hw hwn
  have hS := S_pos_R
  have hR : (40000 : ℝ) * (boxRmaxSq x y hx hy : ℝ) ≤ (25921 : ℝ) * (S : ℝ) ^ 2 := by
    have : ((40000 * boxRmaxSq x y hx hy : Int) : ℝ) ≤ ((25921 * S * S : Int) : ℝ) := Int.cast_le.mpr h
    push_cast at this; linarith
  have hsq : ‖w‖ ^ 2 ≤ (161 / 200 : ℝ) ^ 2 := by
    have : (boxRmaxSq x y hx hy : ℝ) / (S : ℝ) ^ 2 ≤ (161 / 200 : ℝ) ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hS)]; linarith
    exact hmax.trans this
  nlinarith [norm_nonneg w]

lemma boxInR1b_sound {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w) (hwn : ‖w‖ ≤ 1)
    (h : boxInR1b x y hx hy = true) : ‖w‖ ≤ 167 / 200 := by
  unfold boxInR1b at h; simp only [decide_eq_true_eq] at h
  have hmax := boxRmaxSq_ge hw hwn
  have hS := S_pos_R
  have hR : (40000 : ℝ) * (boxRmaxSq x y hx hy : ℝ) ≤ (27889 : ℝ) * (S : ℝ) ^ 2 := by
    have : ((40000 * boxRmaxSq x y hx hy : Int) : ℝ) ≤ ((27889 * S * S : Int) : ℝ) := Int.cast_le.mpr h
    push_cast at this; linarith
  have hsq : ‖w‖ ^ 2 ≤ (167 / 200 : ℝ) ^ 2 := by
    have : (boxRmaxSq x y hx hy : ℝ) / (S : ℝ) ^ 2 ≤ (167 / 200 : ℝ) ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hS)]; linarith
    exact hmax.trans this
  nlinarith [norm_nonneg w]

lemma boxInStage0_sound {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w)
    (h : boxInStage0 x y hx hy = true) : ‖w - 1‖ ≤ 1 / 30 := by
  unfold boxInStage0 at h; simp only [decide_eq_true_eq] at h
  have hS := S_pos_R
  set dx : Int := Int.ofNat (x - S).natAbs + hx
  set dy : Int := Int.ofNat y.natAbs + hy
  have hre : |(w - 1).re| ≤ (dx : ℝ) / (S : ℝ) := by
    have h1 := hw.1; have h2 := hw.2.1; push_cast at h1 h2
    have hrew : (w - 1).re = w.re - (S : ℝ) / (S : ℝ) := by simp [div_self (ne_of_gt hS)]
    rw [hrew, abs_le]
    have hab : -((x - S).natAbs : ℝ) ≤ (x : ℝ) - (S : ℝ) ∧ (x : ℝ) - (S : ℝ) ≤ ((x - S).natAbs : ℝ) := by
      have hR : |((x : ℝ) - (S : ℝ))| = ((x - S).natAbs : ℝ) := by
        rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
      exact abs_le.mp (le_of_eq hR)
    have hdx : (dx : ℝ) = ((x - S).natAbs : ℝ) + (hx : ℝ) := by
      dsimp [dx]; rw [Int.cast_add, Int.cast_natCast]
    rw [hdx, add_div]; rw [sub_div] at h1; rw [add_div] at h2
    have hhab1 := div_le_div_of_nonneg_right hab.1 (le_of_lt hS); rw [neg_div, sub_div] at hhab1
    have hhab2 := div_le_div_of_nonneg_right hab.2 (le_of_lt hS); rw [sub_div] at hhab2
    constructor <;> linarith
  have him : |(w - 1).im| ≤ (dy : ℝ) / (S : ℝ) := by
    have h1 := hw.2.2.1; have h2 := hw.2.2.2; push_cast at h1 h2
    have hrew : (w - 1).im = w.im := by simp
    rw [hrew, abs_le]
    have hab : -(y.natAbs : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) ≤ (y.natAbs : ℝ) := by
      have hR : |(y : ℝ)| = (y.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      exact abs_le.mp (le_of_eq hR)
    have hdy : (dy : ℝ) = (y.natAbs : ℝ) + (hy : ℝ) := by
      dsimp [dy]; rw [Int.cast_add, Int.cast_natCast]
    rw [hdy, add_div]; rw [sub_div] at h1; rw [add_div] at h2
    have hhab1 := div_le_div_of_nonneg_right hab.1 (le_of_lt hS); rw [neg_div] at hhab1
    have hhab2 := div_le_div_of_nonneg_right hab.2 (le_of_lt hS)
    constructor <;> linarith
  have hsq : ‖w - 1‖ ^ 2 ≤ (1 / 30 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hx2 : (w - 1).re * (w - 1).re ≤ ((dx : ℝ) / (S : ℝ)) ^ 2 := by nlinarith [abs_le.mp hre]
    have hy2 : (w - 1).im * (w - 1).im ≤ ((dy : ℝ) / (S : ℝ)) ^ 2 := by nlinarith [abs_le.mp him]
    have hR : (900 : ℝ) * ((dx : ℝ) ^ 2 + (dy : ℝ) ^ 2) ≤ (S : ℝ) ^ 2 := by
      have : ((900 * (dx * dx + dy * dy) : Int) : ℝ) ≤ ((S * S : Int) : ℝ) := Int.cast_le.mpr h
      push_cast at this; linarith
    have hdiv : ((dx : ℝ) / (S : ℝ)) ^ 2 + ((dy : ℝ) / (S : ℝ)) ^ 2 ≤ (1 / 30 : ℝ) ^ 2 := by
      rw [show ((dx : ℝ) / (S : ℝ)) ^ 2 + ((dy : ℝ) / (S : ℝ)) ^ 2 = ((dx : ℝ) ^ 2 + (dy : ℝ) ^ 2) / (S : ℝ) ^ 2 by ring,
          div_le_iff₀ (sq_pos_of_pos hS)]
      linarith
    linarith
  nlinarith [norm_nonneg (w - 1)]

lemma boxInsideCplus9_sound {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w)
    (hwn : ‖w‖ ≤ 1) (hr : 161 / 200 < ‖w‖) (h : boxInsideCplus9 x y hx hy = true) : InCplus9 w := by
  unfold boxInsideCplus9 at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hS := S_pos_R
  refine ⟨hwn, hr, ?_, ?_⟩
  · have : (0 : ℝ) ≤ ((y - hy : Int) : ℝ) / (S : ℝ) := div_nonneg (int_cast_nn h.1) (le_of_lt hS)
    exact this.trans hw.2.2.1
  · have h4R : (((x + hx) - (y - hy) : Int) : ℝ) / (S : ℝ) ≤ (CPLUS_XMY : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h.2) (le_of_lt hS)
    have hsp : ((x + hx : Int) : ℝ) / (S : ℝ) - ((y - hy : Int) : ℝ) / (S : ℝ) =
        (((x + hx) - (y - hy) : Int) : ℝ) / (S : ℝ) := by push_cast; ring
    linarith [hw.2.1, hw.2.2.1]

lemma boxOutsideCplus9_sound {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w)
    (h : boxOutsideCplus9 x y hx hy = true) : ¬ InCplus9 w := by
  intro hc
  unfold boxOutsideCplus9 at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  have hS := S_pos_R
  rcases h with (((h1 | h2) | h3) | h4)
  · have hmin := boxRminSq_le hw
    have hgt : (1 : ℝ) < (boxRminSq x y hx hy : ℝ) / (S : ℝ) ^ 2 := by
      rw [one_lt_div (sq_pos_of_pos hS)]
      have : ((S * S : Int) : ℝ) < (boxRminSq x y hx hy : ℝ) := Int.cast_lt.mpr h1
      push_cast at this; linarith
    have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [hc.1, norm_nonneg w]
    linarith
  · have : ((y + hy : Int) : ℝ) / (S : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h2) hS
    linarith [hw.2.2.2, hc.2.2.1]
  · have := boxInR1d_sound hw hc.1 h3; linarith [hc.2.1]
  · have hgt : (CPLUS_XMY : ℝ) / (S : ℝ) < (((x - hx) - (y + hy) : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast h4) hS
    have hsp : (((x - hx) - (y + hy) : Int) : ℝ) / (S : ℝ) =
        ((x - hx : Int) : ℝ) / (S : ℝ) - ((y + hy : Int) : ℝ) / (S : ℝ) := by push_cast; ring
    linarith [hw.1, hw.2.2.2, hc.2.2.2]

lemma boxOutsideCminus9_sound {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w)
    (h : boxOutsideCminus9 x y hx hy = true) : ¬ InCminus9 w := by
  have hwc : InBox x (-y) hx hy (starRingEnd ℂ w) := by
    simp only [InBox, Complex.conj_re, Complex.conj_im]
    refine ⟨hw.1, hw.2.1, ?_, ?_⟩
    · have : ((-y - hy : Int) : ℝ) / (S : ℝ) = -(((y + hy : Int) : ℝ) / (S : ℝ)) := by push_cast; ring
      rw [this]; linarith [hw.2.2.2]
    · have : ((-y + hy : Int) : ℝ) / (S : ℝ) = -(((y - hy : Int) : ℝ) / (S : ℝ)) := by push_cast; ring
      rw [this]; linarith [hw.2.2.1]
  exact boxOutsideCplus9_sound hwc h

-- Fixed-point rounding lemmas!
private lemma ediv_S_err (a : Int) : |((a / S : Int) : ℝ) - (a : ℝ) / (S : ℝ)| ≤ 1 := by
  have hS := S_pos_R; have hSI := S_pos_Int
  have hmod_nn := Int.emod_nonneg a (ne_of_gt hSI)
  have hmod_lt := Int.emod_lt_of_pos a hSI
  have hdiv := Int.mul_ediv_add_emod a S
  have h1 : ((S * (a / S) : Int) : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr (by omega)
  have h2 : (a : ℝ) < ((S * (a / S) + S : Int) : ℝ) := Int.cast_lt.mpr (by omega)
  push_cast at h1 h2
  rw [abs_le]
  have hlo : ((a / S : Int) : ℝ) ≤ (a : ℝ) / (S : ℝ) := (le_div_iff₀ hS).mpr (by linarith)
  have hhi : (a : ℝ) / (S : ℝ) < ((a / S : Int) : ℝ) + 1 := (div_lt_iff₀ hS).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

lemma fpMul_err (x y : GInt) :
    ‖(fpMul x y).toScaled - x.toScaled * y.toScaled‖ ≤ (2 : ℝ) / (S : ℝ) := by
  have hS := S_pos_R
  set d1 : ℝ := (((x.re * y.re - x.im * y.im) / S : Int) : ℝ) - ((x.re * y.re - x.im * y.im : Int) : ℝ) / (S : ℝ)
  set d2 : ℝ := (((x.re * y.im + x.im * y.re) / S : Int) : ℝ) - ((x.re * y.im + x.im * y.re : Int) : ℝ) / (S : ℝ)
  have hre : ((fpMul x y).toScaled - x.toScaled * y.toScaled).re = d1 / (S : ℝ) := by
    rw [Complex.sub_re, Complex.mul_re, GInt.toScaled_re, GInt.toScaled_re, GInt.toScaled_re, GInt.toScaled_im, GInt.toScaled_im]
    dsimp only [fpMul, d1]; push_cast; field_simp [ne_of_gt hS]
  have him : ((fpMul x y).toScaled - x.toScaled * y.toScaled).im = d2 / (S : ℝ) := by
    rw [Complex.sub_im, Complex.mul_im, GInt.toScaled_im, GInt.toScaled_re, GInt.toScaled_re, GInt.toScaled_im, GInt.toScaled_im]
    dsimp only [fpMul, d2]; push_cast; field_simp [ne_of_gt hS]
  have e1 := ediv_S_err (x.re * y.re - x.im * y.im)
  have e2 := ediv_S_err (x.re * y.im + x.im * y.re)
  have hsq : ‖(fpMul x y).toScaled - x.toScaled * y.toScaled‖ ^ 2 ≤ ((2 : ℝ) / (S : ℝ)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have ha : d1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp e1]
    have hb : d2 ^ 2 ≤ 1 := by nlinarith [abs_le.mp e2]
    rw [show (d1 / (S : ℝ)) * (d1 / (S : ℝ)) + (d2 / (S : ℝ)) * (d2 / (S : ℝ)) = (d1 ^ 2 + d2 ^ 2) / (S : ℝ) ^ 2 by ring, div_pow]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  nlinarith [norm_nonneg ((fpMul x y).toScaled - x.toScaled * y.toScaled), div_nonneg (show (0:ℝ) ≤ 2 by norm_num) (le_of_lt hS)]

lemma fpScaleReal_err (x : GInt) (r : Int) :
    ‖(⟨(x.re * r) / S, (x.im * r) / S⟩ : GInt).toScaled - x.toScaled * ((r : ℝ) / (S : ℝ))‖ ≤ (2 : ℝ) / (S : ℝ) := by
  have heq : (⟨(x.re * r) / S, (x.im * r) / S⟩ : GInt) = fpMul x ⟨r, 0⟩ := by simp [fpMul]
  have hsc : (⟨r, 0⟩ : GInt).toScaled = ((r : ℝ) : ℂ) / ((S : ℝ) : ℂ) := by simp [GInt.toScaled, GInt.toComplex]
  rw [heq, ← hsc]; exact fpMul_err x ⟨r, 0⟩

lemma fpRealPow_err {r : Int} (hr : 0 ≤ r) : ∀ k : Nat,
    0 ≤ ((fpRealPow r k).2 : ℝ) ∧
    |((fpRealPow r k).1 : ℝ) / (S : ℝ) - ((r : ℝ) / (S : ℝ)) ^ k| ≤ ((fpRealPow r k).2 : ℝ) / (S : ℝ) := by
  have hS := S_pos_R; have hSI := S_pos_Int; have hrR := int_cast_nn hr
  have hgo : ∀ (j : Nat) (cur err : Int) (m : Nat),
      0 ≤ (err : ℝ) → |(cur : ℝ) / (S : ℝ) - ((r : ℝ) / (S : ℝ)) ^ m| ≤ (err : ℝ) / (S : ℝ) →
      0 ≤ ((fpRealPow.go r j cur err).2 : ℝ) ∧
      |((fpRealPow.go r j cur err).1 : ℝ) / (S : ℝ) - ((r : ℝ) / (S : ℝ)) ^ (m + j)| ≤ ((fpRealPow.go r j cur err).2 : ℝ) / (S : ℝ) := by
    intro j
    induction j with
    | zero => intro cur err m hnn herr; dsimp [fpRealPow.go]; exact ⟨hnn, herr⟩
    | succ j ih =>
      intro cur err m hnn herr
      have hcdv := cdiv_ge_div (a := err * r) hSI
      have hnn' : 0 ≤ ((cdiv (err * r) S + 1 : Int) : ℝ) := by
        have : 0 ≤ ((err * r : Int) : ℝ) / (S : ℝ) := by push_cast; positivity
        push_cast; linarith
      have hstep : |(((cur * r) / S : Int) : ℝ) / (S : ℝ) - ((r : ℝ) / (S : ℝ)) ^ (m + 1)| ≤
          ((cdiv (err * r) S + 1 : Int) : ℝ) / (S : ℝ) := by
        have hround : |(((cur * r) / S : Int) : ℝ) / (S : ℝ) - ((cur : ℝ) / (S : ℝ)) * ((r : ℝ) / (S : ℝ))| ≤ 1 / (S : ℝ) := by
          have he := ediv_S_err (cur * r)
          rw [show (((cur * r) / S : Int) : ℝ) / (S : ℝ) - ((cur : ℝ) / (S : ℝ)) * ((r : ℝ) / (S : ℝ)) =
              ((((cur * r) / S : Int) : ℝ) - ((cur * r : Int) : ℝ) / (S : ℝ)) / (S : ℝ) by push_cast; ring, abs_div, abs_of_pos hS]
          exact div_le_div_of_nonneg_right he (le_of_lt hS)
        have hprop : |((cur : ℝ) / (S : ℝ)) * ((r : ℝ) / (S : ℝ)) - ((r : ℝ) / (S : ℝ)) ^ (m + 1)| ≤
            ((err : ℝ) * (r : ℝ) / (S : ℝ)) / (S : ℝ) := by
          rw [show ((cur : ℝ) / (S : ℝ)) * ((r : ℝ) / (S : ℝ)) - ((r : ℝ) / (S : ℝ)) ^ (m + 1) =
              (((cur : ℝ) / (S : ℝ)) - ((r : ℝ) / (S : ℝ)) ^ m) * ((r : ℝ) / (S : ℝ)) by ring,
              abs_mul, abs_of_nonneg (div_nonneg hrR (le_of_lt hS))]
          calc _ ≤ ((err : ℝ) / (S : ℝ)) * ((r : ℝ) / (S : ℝ)) := mul_le_mul_of_nonneg_right herr (div_nonneg hrR (le_of_lt hS))
            _ = ((err : ℝ) * (r : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
        have htri := abs_sub_le ((((cur * r) / S : Int) : ℝ) / (S : ℝ)) (((cur : ℝ) / (S : ℝ)) * ((r : ℝ) / (S : ℝ))) (((r : ℝ) / (S : ℝ)) ^ (m + 1))
        push_cast at hcdv ⊢; rw [add_div]
        linarith [div_le_div_of_nonneg_right hcdv (le_of_lt hS)]
      simpa [fpRealPow.go, show m + 1 + j = m + (j + 1) by omega] using ih ((cur * r) / S) (cdiv (err * r) S + 1) (m + 1) hnn' hstep
  intro k
  cases k with
  | zero => simp [fpRealPow, div_self (ne_of_gt hS)]
  | succ m =>
    cases m with
    | zero => simp [fpRealPow]
    | succ m' =>
      simpa [fpRealPow, show 1 + (m' + 1) = m' + 2 by omega] using hgo (m' + 1) r 0 1 (le_refl _) (by simp)

lemma fpPow_err (x : GInt) (k : Nat) (hok : (fpPow x k).1 = true) :
    0 ≤ ((fpPow x k).2.2 : ℝ) ∧
    ‖(fpPow x k).2.1.toScaled - x.toScaled ^ k‖ ≤ ((fpPow x k).2.2 : ℝ) / (S : ℝ) := by
  have hS := S_pos_R; have hSI := S_pos_Int
  cases k with
  | zero =>
    simp only [fpPow, pow_zero, Int.cast_zero, zero_div]
    have : (⟨S, 0⟩ : GInt).toScaled = 1 := by simp [GInt.toScaled, GInt.toComplex, div_self S_ne_C]
    rw [this, sub_self, norm_zero]; exact ⟨le_refl _, le_refl _⟩
  | succ m =>
    cases m with
    | zero => simp [fpPow]
    | succ m' =>
      unfold fpPow at hok ⊢
      have hx_ub := normUpperChecked_sound hok rfl
      set xUb := (normUpperChecked x).2
      have hx_sc : ‖x.toScaled‖ ≤ (xUb : ℝ) / (S : ℝ) := by
        rw [norm_toScaled]; exact div_le_div_of_nonneg_right hx_ub.1 (le_of_lt hS)
      have hgo : ∀ (j : Nat) (cur : GInt) (err : Int) (p : Nat),
          0 ≤ (err : ℝ) → ‖cur.toScaled - x.toScaled ^ p‖ ≤ (err : ℝ) / (S : ℝ) →
          0 ≤ ((fpPow.go x xUb j cur err).2 : ℝ) ∧
          ‖(fpPow.go x xUb j cur err).1.toScaled - x.toScaled ^ (p + j)‖ ≤ ((fpPow.go x xUb j cur err).2 : ℝ) / (S : ℝ) := by
        intro j
        induction j with
        | zero => intro cur err p hnn herr; dsimp [fpPow.go]; exact ⟨hnn, herr⟩
        | succ j ih =>
          intro cur err p hnn herr
          have hcdv := cdiv_ge_div (a := err * xUb) hSI
          have hnn' : 0 ≤ ((cdiv (err * xUb) S + 2 : Int) : ℝ) := by
            have : 0 ≤ ((err * xUb : Int) : ℝ) / (S : ℝ) := by push_cast; have := hx_ub.2; positivity
            push_cast; linarith
          have hstep : ‖(fpMul cur x).toScaled - x.toScaled ^ (p + 1)‖ ≤ ((cdiv (err * xUb) S + 2 : Int) : ℝ) / (S : ℝ) := by
            rw [show (fpMul cur x).toScaled - x.toScaled ^ (p + 1) =
                ((fpMul cur x).toScaled - cur.toScaled * x.toScaled) + (cur.toScaled - x.toScaled ^ p) * x.toScaled by ring]
            have h1 := fpMul_err cur x
            have h2 : ‖(cur.toScaled - x.toScaled ^ p) * x.toScaled‖ ≤ ((err : ℝ) * (xUb : ℝ) / (S : ℝ)) / (S : ℝ) := by
              rw [norm_mul]
              calc _ ≤ ((err : ℝ) / (S : ℝ)) * ((xUb : ℝ) / (S : ℝ)) := mul_le_mul herr hx_sc (norm_nonneg _) (div_nonneg hnn (le_of_lt hS))
                _ = _ := by ring
            have htri := norm_add_le ((fpMul cur x).toScaled - cur.toScaled * x.toScaled) ((cur.toScaled - x.toScaled ^ p) * x.toScaled)
            push_cast at hcdv ⊢; rw [add_div]
            linarith [div_le_div_of_nonneg_right hcdv (le_of_lt hS)]
          simpa [fpPow.go, show p + 1 + j = p + (j + 1) by omega] using ih (fpMul cur x) (cdiv (err * xUb) S + 2) (p + 1) hnn' hstep
      simpa [show 1 + (m' + 1) = m' + 2 by omega] using hgo (m' + 1) x 0 1 (le_refl _) (by simp)

lemma approxInv_sound {c : GInt} (hok : (approxInv c).1 = true) :
    let z0 := (approxInv c).2.1
    let eta := (approxInv c).2.2
    0 ≤ (eta : ℝ) ∧ ‖(1 : ℂ) - c.toScaled * z0.toScaled‖ ≤ (eta : ℝ) / (S : ℝ) := by
  have hS := S_pos_R; have hSI := S_pos_Int
  unfold approxInv at hok ⊢; dsimp only at hok ⊢
  by_cases hnsq : c.normSq ≤ 0
  · rw [if_pos hnsq] at hok; simp at hok
  · rw [if_neg hnsq] at hok ⊢
    set z0 : GInt := ⟨(c.re * S * S) / c.normSq, (-c.im * S * S) / c.normSq⟩
    set prod := GInt.mul c z0
    set diff : GInt := ⟨S * S - prod.re, -prod.im⟩
    have hn := normUpperChecked_sound hok rfl
    have hcdv := cdiv_ge_div (a := (normUpperChecked diff).2) hSI
    refine ⟨by linarith [div_nonneg hn.2 (le_of_lt hS)], ?_⟩
    have hdiff_eq : (1 : ℂ) - c.toScaled * z0.toScaled = diff.toComplex / ((S : ℂ) * (S : ℂ)) := by
      dsimp only [diff, prod, GInt.toScaled]
      have h1 : (⟨S * S - (GInt.mul c z0).re, -(GInt.mul c z0).im⟩ : GInt).toComplex =
          ((S : ℂ) * (S : ℂ)) - c.toComplex * z0.toComplex := by
        rw [← GInt.toComplex_mul]; apply Complex.ext <;> simp [GInt.toComplex]
      have hSC : (S : ℂ) ≠ 0 := by unfold S; norm_num
      rw [h1]; field_simp [hSC]
    rw [hdiff_eq, norm_div, norm_mul]
    have hSn : ‖(S : ℂ)‖ = (S : ℝ) := by
      have : (S : ℂ) = ((S : ℝ) : ℂ) := by norm_cast
      rw [this, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hS)]
    rw [hSn]
    calc ‖diff.toComplex‖ / ((S : ℝ) * (S : ℝ))
        ≤ ((normUpperChecked diff).2 : ℝ) / ((S : ℝ) * (S : ℝ)) := div_le_div_of_nonneg_right hn.1 (by positivity)
      _ = (((normUpperChecked diff).2 : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
      _ ≤ (cdiv (normUpperChecked diff).2 S : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcdv (le_of_lt hS)

-- ============================================================================
-- PART 2: STAGE 0, STAGE 1b, STAGE 1d, DOUBLE-CRIT, AND STAGE 1c SOUNDNESS
-- ============================================================================

private lemma scaledInt_toScaled (c : Int) : (⟨c * S, 0⟩ : GInt).toScaled = ((c : ℝ) : ℂ) := by
  simp [GInt.toScaled, GInt.toComplex, mul_div_cancel_right₀ _ S_ne_C]

private lemma H9_polyEval_eq (x y : Int) (dw v : ℂ) :
    let cc := List.zipWith (fun a b => (⟨a * S + b * x, b * y⟩ : GInt)) H9A_l H9B_l
    let d2 := H9B_l.map (fun b => (⟨b * S, 0⟩ : GInt))
    polyEvalC cc v + polyEvalC d2 v * dw = H9Poly ((⟨x, y⟩ : GInt).toScaled + dw) v := by
  intro cc d2
  have h1 : ∀ a b : Int, (⟨a * S + b * x, b * y⟩ : GInt).toScaled =
      ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * (⟨x, y⟩ : GInt).toScaled := by
    intro a b
    have hSC : ((S : ℂ) : ℂ) ≠ 0 := S_ne_C
    rw [GInt.toScaled, GInt.toScaled, GInt.toComplex, GInt.toComplex]
    push_cast; field_simp [hSC]; ring
  dsimp only [cc, d2, H9A_l, H9B_l, List.zipWith, List.map]
  rw [polyEvalC_len7, polyEvalC_len7]
  simp only [h1, scaledInt_toScaled]
  unfold H9Poly; push_cast; ring

/-- **Stage 0 Full Ball Soundness (`‖a - 1‖ ≤ 1/30`, ALL `‖v‖ ≤ 1`, `(a, v) ≠ (1, 1)`)**! -/
theorem checkStage0Box_sound (hok : checkStage0Box = true) :
    ∀ a v : ℂ, ‖a‖ ≤ 1 → ‖v‖ ≤ 1 → (a ≠ 1 ∨ v ≠ 1) → ‖a - 1‖ ≤ 1 / 30 →
      (280 : ℝ) < ‖H9Poly a v‖ := by
  intro a v ha hv hne ha30
  have hS := SNat_pos_R; have hSeq := SNat_eq_S
  -- Step 1: On ‖v - 1‖ ≤ 1/5, apply analytic `stage0_H9_wide_ball` directly!
  have hwide : ∀ a' v' : ℂ, ‖a'‖ ≤ 1 → ‖v'‖ ≤ 1 → (a' ≠ 1 ∨ v' ≠ 1) → ‖a' - 1‖ ≤ 1 / 30 →
      ‖v' - 1‖ ≤ 1 / 5 → (280 : ℝ) < ‖H9Poly a' v'‖ := by
    intro a' v' ha' hv' hne' ha30' hv5'
    have hgt := stage0_H9_wide_ball ha' hv' hne' ha30' hv5'
    have hid : H9Poly a' v' = (280 : ℂ) * ((9 : ℂ) * P1Form 9 (fun i : Fin 7 => if i = Fin.last 6 then a' else v')) := by
      have := exact_H9_integer_identity a' v'; unfold H9Poly; linear_combination -this
    rw [hid, norm_mul, show ‖(280 : ℂ)‖ = 280 by norm_num]; linarith
  -- Step 2: For any `a' = 1 + t*(a - 1)` (`t ∈ [0, 1]`) and `‖v'‖ = 1`:
  -- either `‖v' - 1‖ ≤ 1/5` (covered by `stage0_H9_wide_ball` since if `a' = 1` and `v' = 1` we're on a' ≠ 1, wait: for `t = 0`, `v' = 1` gives `‖H9(1, 1)‖ = 280`! So we only need `‖H9(a', v')‖ ≥ 280` on `‖v'‖ = 1` for `t ∈ [0, 1]` and STRICT `> 280` on `‖v'‖ = 1` when `a' ≠ 1`!).
  -- Actually even simpler: for `‖v‖ ≤ 1` and `a = 1`, `checkStage0A1` + `stage0_H9_wide_ball` handles `a = 1`, OR for ANY `a` with `‖a - 1‖ ≤ 1/30`:
  -- Wait: if `a = 1`, then `v ≠ 1`, so `‖H9(1, v)‖` has NO zeros on `‖v‖ ≤ 1` (by Schur-Cohn on `cc`!), AND on `‖v‖ = 1`, `‖H9(1, v)‖ ≥ 280` with equality ONLY at `v = 1` (wait: minimum modulus only gives `≥ 280` if `‖H9(1, 1)‖ = 280`! Wait: for `a ≠ 1`, `‖H9(a, v)‖ > 280` on ALL of `‖v‖ = 1`! For `a = 1`, `v` is STRICTLY inside the disk or on `‖v‖ = 1, v ≠ 1`, so if `‖H9(1, v)‖ ≥ 280` everywhere and `H9(1, ·)` is nonconstant, Maximum Modulus Principle on `1 / H9(1, ·)` gives STRICT `> 280` on `‖v‖ < 1`, and we already have `> 280` on `‖v‖ = 1, v ≠ 1`!).
  -- Let's prove: first, for ANY `a'` with `‖a'‖ ≤ 1, ‖a' - 1‖ ≤ 1/30` and `‖v'‖ = 1`, `‖v' - 1‖ > 1/5 → (280*S + 1)/S ≤ ‖H9Poly a' v'‖`!
  set cc : List GInt := ([840, -1260, 1260, -840, 360, -90, 10] : List Int).map (fun c => ⟨c * S, 0⟩)
  set d2 : List GInt := H9B_l.map (fun c => ⟨c * S, 0⟩)
  have hH9_eq : ∀ a' v' : ℂ, polyEvalC cc v' + polyEvalC d2 v' * (a' - 1) = H9Poly a' v' := by
    intro a' v'; dsimp only [cc, d2, H9B_l, List.map]; rw [polyEvalC_len7, polyEvalC_len7]
    simp only [scaledInt_toScaled]; unfold H9Poly; push_cast; ring
  have hok_circ : checkCircleGen cc d2 0 0 (cdivNat SNat 30) (280 * SNat) 8 true true = true := hok
  have hbdy_out : ∀ a' v' : ℂ, ‖a' - 1‖ ≤ 1 / 30 → ‖v'‖ = 1 → (1 / 5 : ℝ) < ‖v' - 1‖ →
      ((280 * SNat : ℝ) + 1) / (SNat : ℝ) ≤ ‖H9Poly a' v'‖ := by
    intro a' v' ha' hv' hv5
    rw [← hH9_eq a' v', show ((280 * SNat : ℝ) + 1) = (((280 * SNat : Nat) : ℝ) + 1) by push_cast; ring]
    apply checkCircleGen_bdy_sound hok_circ (fun h => by simp at h) (fun h => by simp at h)
    · have hcd := cdivNat_ge_div (a := SNat) (b := 30) (by omega)
      calc ‖a' - 1‖ ≤ 1 / 30 := ha'
        _ = ((SNat : ℝ) / 30) / (SNat : ℝ) := by field_simp [ne_of_gt hS]
        _ ≤ (cdivNat SNat 30 : ℝ) / (SNat : ℝ) := div_le_div_of_nonneg_right hcd (le_of_lt hS)
    · exact hv'
    · intro _; exact hv5
  -- Homotopy `F t u = H9Poly (1 + t*(a - 1)) u` has `‖F t u‖ ≥ 280` on `‖u‖ = 1` for all `t ∈ [0, 1]`!
  -- Wait: `1 + t*(a - 1)` is a convex combination of `1` and `a`, so `‖1 + t*(a - 1)‖ ≤ 1` and `‖(1+t*(a-1))-1‖ ≤ 1/30`!
  have hH9_nz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℂ, ‖u‖ ≤ 1 → (280 : ℝ) ≤ ‖H9Poly (1 + (t : ℂ) * (a - 1)) u‖ := by
    set F : ℝ → ℂ → ℂ := fun t u => H9Poly (1 + (t : ℂ) * (a - 1)) u
    have hF_cont : Continuous (Function.uncurry F) := by
      dsimp [Function.uncurry, F, H9Poly]
      fun_prop
    have hF_diff : ∀ t ∈ Icc (0 : ℝ) 1, Differentiable ℂ (F t) := by
      intro t _; dsimp [F, H9Poly]; fun_prop
    have hF0 : ∀ u : ℂ, ‖u‖ ≤ 1 → F 0 u ≠ 0 := by
      intro u hu
      have h0 : F 0 u = polyEvalC cc u := by
        have := hH9_eq 1 u; simp only [sub_self, mul_zero, add_zero] at this; simpa [F] using this.symm
      rw [h0]
      have hsc : schurCohnIList cc = true := by
        unfold checkCircleGen at hok_circ; simp only [Bool.and_eq_true] at hok_circ
        exact hok_circ.1.2
      exact schurCohnIList_sound hsc u hu
    have hFbdy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℂ, ‖u‖ = 1 → (280 : ℝ) ≤ ‖F t u‖ := by
      intro t ht u hu
      set at_c : ℂ := 1 + (t : ℂ) * (a - 1)
      have hat_1 : ‖at_c‖ ≤ 1 := by
        have hrew : at_c = ((1 - t : ℝ) : ℂ) * 1 + (t : ℂ) * a := by dsimp [at_c]; push_cast; ring
        rw [hrew]
        calc ‖((1 - t : ℝ) : ℂ) * 1 + (t : ℂ) * a‖
            ≤ ‖((1 - t : ℝ) : ℂ) * 1‖ + ‖(t : ℂ) * a‖ := norm_add_le _ _
          _ = (1 - t) + t * ‖a‖ := by rw [norm_mul, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2]), norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          _ ≤ (1 - t) + t * 1 := by nlinarith [ht.1]
          _ = 1 := by ring
      have hat_30 : ‖at_c - 1‖ ≤ 1 / 30 := by
        have hrew : at_c - 1 = (t : ℂ) * (a - 1) := by dsimp [at_c]; ring
        rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ha30
      by_cases hv5 : ‖u - 1‖ ≤ 1 / 5
      · by_cases h11 : at_c = 1 ∧ u = 1
        · change (280 : ℝ) ≤ ‖H9Poly at_c u‖
          rw [h11.1, h11.2]; unfold H9Poly; norm_num
        · have hne' : at_c ≠ 1 ∨ u ≠ 1 := not_and_or.mp h11
          exact le_of_lt (hwide at_c u hat_1 (le_of_eq hu) hne' hat_30 hv5)
      · push Not at hv5
        have hge := hbdy_out at_c u hat_30 hu hv5
        have hgt : (280 : ℝ) ≤ ((280 * SNat : ℝ) + 1) / (SNat : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hS)]; linarith [div_pos zero_lt_one hS]
        exact hgt.trans hge
    exact zero_free_and_lower_bound_of_homotopy zero_lt_one (by norm_num) hF_cont hF_diff hF0 hFbdy
  -- Now prove STRICT `280 < ‖H9Poly a v‖`!
  by_cases ha1 : a = 1
  · subst ha1
    rcases hne with hne1 | hv1
    · exact absurd rfl hne1
    · by_cases hv5 : ‖v - 1‖ ≤ 1 / 5
      · exact hwide 1 v ha hv (Or.inr hv1) ha30 hv5
      · push Not at hv5
        by_cases hvb : ‖v‖ = 1
        · have hge := hbdy_out 1 v ha30 hvb hv5
          have hgt : (280 : ℝ) < ((280 * SNat : ℝ) + 1) / (SNat : ℝ) := by
            rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hS)]; linarith [div_pos zero_lt_one hS]
          linarith
        · have hvlt : ‖v‖ < 1 := lt_of_le_of_ne hv hvb
          have hge : (280 : ℝ) ≤ ‖H9Poly 1 v‖ := by
            have := hH9_nz 1 (right_mem_Icc.mpr zero_le_one) v hv; simpa using this
          rcases lt_or_eq_of_le hge with hlt | heq
          · exact hlt
          · exfalso
            have hnz : ∀ z ∈ ball (0 : ℂ) 1, H9Poly 1 z ≠ 0 := by
              intro z hz h0
              have hle := hH9_nz 1 (right_mem_Icc.mpr zero_le_one) z (le_of_lt (mem_ball_zero_iff.mp hz))
              simp only [sub_self, mul_zero, add_zero] at hle
              rw [h0, norm_zero] at hle; norm_num at hle
            have hinv_diff : DiffContOnCl ℂ (fun z => (H9Poly 1 z)⁻¹) (ball (0 : ℂ) 1) := by
              have hdiff : Differentiable ℂ (H9Poly 1) := by unfold H9Poly; fun_prop
              refine ⟨fun z hz => (hdiff.differentiableAt.inv (hnz z hz)).differentiableWithinAt,
                      fun z hz => (hdiff.continuous.continuousAt.inv₀ (fun h0 => by
                        rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff] at hz
                        have hle := hH9_nz 1 (right_mem_Icc.mpr zero_le_one) z hz
                        simp only [sub_self, mul_zero, add_zero] at hle
                        rw [h0, norm_zero] at hle; norm_num at hle)).continuousWithinAt⟩
            have hmax : IsMaxOn (fun z => ‖(H9Poly 1 z)⁻¹‖) (ball (0 : ℂ) 1) v := by
              intro z hz
              have hle := hH9_nz 1 (right_mem_Icc.mpr zero_le_one) z (le_of_lt (mem_ball_zero_iff.mp hz))
              simp only [sub_self, mul_zero, add_zero] at hle
              show ‖(H9Poly 1 z)⁻¹‖ ≤ ‖(H9Poly 1 v)⁻¹‖
              rw [norm_inv, norm_inv, ← heq]
              exact inv_anti₀ (by norm_num) hle
            have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
              isOpen_ball hinv_diff.differentiableOn (mem_ball_zero_iff.mpr hvlt) hmax
            have h0eq := hconst (mem_ball_self zero_lt_one)
            have h0val : H9Poly 1 0 = 840 := by unfold H9Poly; norm_num
            have hnorm0 : ‖(H9Poly 1 0)⁻¹‖ = 1 / 840 := by rw [h0val, norm_inv]; norm_num
            have hnormv : ‖(H9Poly 1 v)⁻¹‖ = 1 / 280 := by rw [norm_inv, ← heq]; norm_num
            have : ‖(H9Poly 1 0)⁻¹‖ = ‖(H9Poly 1 v)⁻¹‖ := congrArg norm h0eq
            linarith
  · -- `a ≠ 1`: STRICT `280 < ‖H9Poly a u‖` for EVERY `‖u‖ = 1`! So compact min `m > 280` on `sphere 0 1`!
    have hbdy_strict : ∀ u : ℂ, ‖u‖ = 1 → (280 : ℝ) < ‖H9Poly a u‖ := by
      intro u hu
      by_cases hv5 : ‖u - 1‖ ≤ 1 / 5
      · exact hwide a u ha (le_of_eq hu) (Or.inl ha1) ha30 hv5
      · push Not at hv5
        have hge := hbdy_out a u ha30 hu hv5
        have hgt : (280 : ℝ) < ((280 * SNat : ℝ) + 1) / (SNat : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hS)]; linarith [div_pos zero_lt_one hS]
        linarith
    have hdiff : Differentiable ℂ (H9Poly a) := by unfold H9Poly; fun_prop
    have hcont : Continuous (fun u : ℂ => ‖H9Poly a u‖) := hdiff.continuous.norm
    rcases (isCompact_sphere (0 : ℂ) 1).exists_isMinOn ⟨1, by simp⟩ hcont.continuousOn with ⟨u0, hu0_mem, hu0_min⟩
    have hu0_norm : ‖u0‖ = 1 := mem_sphere_zero_iff_norm.mp hu0_mem
    have hm_gt : (280 : ℝ) < ‖H9Poly a u0‖ := hbdy_strict u0 hu0_norm
    have hno : ∀ u : ℂ, ‖u‖ ≤ 1 → H9Poly a u ≠ 0 := by
      intro u hu h0
      have hge := hH9_nz 1 (right_mem_Icc.mpr zero_le_one) u hu
      have h1 : 1 + ((1 : ℝ) : ℂ) * (a - 1) = a := by push_cast; ring
      rw [h1, h0, norm_zero] at hge; norm_num at hge
    have hmin := min_modulus_closedBall zero_lt_one (by linarith) hdiff hno
      (fun u hu => hu0_min (mem_sphere_zero_iff_norm.mpr hu)) v hv
    linarith

/-- **Stage 1b Soundness (`‖w‖ ≤ 167/200` → `1 < ‖9 * GnPoly 9 w‖`)**! -/
theorem checkStage1b_sound (hok : checkStage1b = true) :
    ∀ w : ℂ, ‖w‖ ≤ 167 / 200 → 1 < ‖(9 : ℂ) * GnPoly 9 w‖ := by
  intro w hw
  set u : ℂ := (200 / 167 : ℂ) * w
  have hu : ‖u‖ ≤ 1 := by
    dsimp [u]; rw [norm_mul, show ‖(200 / 167 : ℂ)‖ = 200 / 167 by norm_num]; linarith
  have hge := checkCircleGen_sound (dw2 := 0) hok (fun _ => by simp) (fun _ => by simp) (by simp) u hu
  simp only [mul_zero, add_zero] at hge
  have hS := SNat_pos_R
  have hpoly : polyEvalC (checkStage1b.scalePows 1 (200 ^ 7) [1260, -2940, 4410, -4410, 2940, -1260, 315, -35]) u =
      ((200 ^ 7 : ℝ) : ℂ) * ((280 : ℂ) * 9 * GnPoly 9 w) := by
    rw [exact_G9_integer_identity w]
    simp only [checkStage1b.scalePows, polyEvalC_len8, scaledInt_toScaled]
    dsimp [u]; push_cast; ring
  rw [hpoly, norm_mul, show ‖((200 ^ 7 : ℝ) : ℂ)‖ = 200 ^ 7 by norm_num] at hge
  have hdiv : ((280 * 200 ^ 7 * SNat : Nat) : ℝ) / (SNat : ℝ) = 280 * 200 ^ 7 := by
    push_cast; field_simp [ne_of_gt hS]; norm_num
  rw [hdiv] at hge
  rw [show (280 : ℂ) * 9 * GnPoly 9 w = (280 : ℂ) * ((9 : ℂ) * GnPoly 9 w) by ring,
      norm_mul, show ‖(280 : ℂ)‖ = 280 by norm_num] at hge
  nlinarith

/-- **Stage 1d Soundness (`‖w1‖ ≤ 1, 0 ≤ w1.im, ‖v‖ ≤ 161/200` → `280 < ‖H9Poly w1 v‖`)**! -/
theorem checkStage1dTree_sound : ∀ (t : CertTree2D) (x y hx hy : Int),
    checkStage1dTree x y hx hy t = true →
    ∀ a v : ℂ, InBox x y hx hy a → ‖a‖ ≤ 1 → 0 ≤ a.im → ‖v‖ ≤ 161 / 200 →
      (280 : ℝ) < ‖H9Poly a v‖ := by
  intro t
  induction t with
  | skip =>
    intro x y hx hy hok a v ha han haim _
    unfold checkStage1dTree at hok
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
    have hS := S_pos_R
    rcases hok with h1 | h2
    · have hmin := boxRminSq_le ha
      have hgt : (1 : ℝ) < (boxRminSq x y hx hy : ℝ) / (S : ℝ) ^ 2 := by
        rw [one_lt_div (sq_pos_of_pos hS)]
        have : ((S * S : Int) : ℝ) < (boxRminSq x y hx hy : ℝ) := Int.cast_lt.mpr h1
        push_cast at this; linarith
      have hsq : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
      linarith
    · have : ((y + hy : Int) : ℝ) / (S : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h2) hS
      linarith [ha.2.2.2]
  | leaf fuel =>
    intro x y hx hy hok a v ha _ _ hv
    unfold checkStage1dTree checkStage1dLeaf at hok
    by_cases hneg : hx < 0 ∨ hy < 0
    · have : (hx < 0 || hy < 0) = true := by rcases hneg with h | h <;> simp [h]
      rw [if_pos this] at hok; simp at hok
    · push Not at hneg
      have hnc : (hx < 0 || hy < 0) = false := by simp [not_lt.mpr hneg.1, not_lt.mpr hneg.2]
      rw [if_neg (by simp [hnc])] at hok
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hokr, hcirc⟩
      have hdw := inBox_dw_bounds ha hneg.1 hneg.2 hokr
      set dw : ℂ := a - (⟨x, y⟩ : GInt).toScaled
      set u : ℂ := (200 / 161 : ℂ) * v
      have hu : ‖u‖ ≤ 1 := by
        dsimp [u]; rw [norm_mul, show ‖(200 / 161 : ℂ)‖ = 200 / 161 by norm_num]; linarith
      have hSeq := SNat_eq_S; have hS := SNat_pos_R
      have hhx_eq : (hx.natAbs : ℝ) = (hx : ℝ) := by rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hneg.1]
      have hhy_eq : (hy.natAbs : ℝ) = (hy : ℝ) := by rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hneg.2]
      have hr2_eq : ((normUpperChecked ⟨hx, hy⟩).2.natAbs : ℝ) = ((normUpperChecked ⟨hx, hy⟩).2 : ℝ) := by
        have hnn := (normUpperChecked_sound hokr rfl).2
        have hnnI : 0 ≤ (normUpperChecked ⟨hx, hy⟩).2 := by exact_mod_cast hnn
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hnnI]
      have hge := checkCircleGen_sound (dw2 := dw) hcirc
        (fun _ => by rw [hhx_eq, hSeq]; exact hdw.1)
        (fun _ => by rw [hhy_eq, hSeq]; exact hdw.2.1)
        (by rw [hr2_eq, hSeq]; exact hdw.2.2) u hu
      have hpoly : polyEvalC (checkStage1dLeaf.mkCC x y 1 (200 ^ 6) H9A_l H9B_l).1 u +
          polyEvalC (checkStage1dLeaf.mkCC x y 1 (200 ^ 6) H9A_l H9B_l).2 u * dw =
          ((200 ^ 6 : ℝ) : ℂ) * H9Poly a v := by
        have ha_eq : a = (⟨x, y⟩ : GInt).toScaled + dw := by dsimp [dw]; ring
        rw [ha_eq]
        have hSC : (S : ℂ) ≠ 0 := by unfold S; norm_num
        have h1 : ∀ c1 c2 w : Int, (⟨(c1 * S + c2 * x) * w, c2 * y * w⟩ : GInt).toScaled =
            ((w : ℝ) : ℂ) * (((c1 : ℝ) : ℂ) + ((c2 : ℝ) : ℂ) * (⟨x, y⟩ : GInt).toScaled) := by
          intro c1 c2 w; rw [GInt.toScaled, GInt.toScaled, GInt.toComplex, GInt.toComplex]
          push_cast; field_simp [hSC]; ring
        have h2 : ∀ c2 w : Int, (⟨c2 * S * w, 0⟩ : GInt).toScaled = ((w : ℝ) : ℂ) * ((c2 : ℝ) : ℂ) := by
          intro c2 w; rw [GInt.toScaled, GInt.toComplex]
          push_cast; field_simp [hSC]; ring
        simp only [checkStage1dLeaf.mkCC, H9A_l, H9B_l, polyEvalC_len7, h1, h2]
        dsimp [u]; unfold H9Poly; push_cast; ring
      rw [hpoly, norm_mul, show ‖((200 ^ 6 : ℝ) : ℂ)‖ = 200 ^ 6 by norm_num] at hge
      have hdiv : ((280 * 200 ^ 6 * SNat : Nat) : ℝ) / (SNat : ℝ) = 280 * 200 ^ 6 := by
        push_cast; field_simp [ne_of_gt hS]; norm_num
      rw [hdiv] at hge; nlinarith
  | splitX l r ihl ihr =>
    intro x y hx hy hok a v ha han haim hv
    unfold checkStage1dTree at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rcases inBox_splitX ha hok.1.1 with hl | hr
    · exact ihl (x - hx / 2) y (hx / 2) hy hok.1.2 a v hl han haim hv
    · exact ihr (x + hx / 2) y (hx / 2) hy hok.2 a v hr han haim hv
  | splitY b t ihb iht =>
    intro x y hx hy hok a v ha han haim hv
    unfold checkStage1dTree at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rcases inBox_splitY ha hok.1.1 with hb | ht
    · exact ihb x (y - hy / 2) hx (hy / 2) hok.1.2 a v hb han haim hv
    · exact iht x (y + hy / 2) hx (hy / 2) hok.2 a v ht han haim hv

/-- **DoubleCrit Soundness (`w0 = w1 = 1, ‖w2‖ ≤ 1, 0 ≤ w2.im, 1/30 < ‖w2 - 1‖, ‖v‖ ≤ 1` → `280 < ‖Q1_9 1 w2 v‖`)**! -/
theorem checkDoubleCritTree_sound : ∀ (t : CertTree2D) (x y hx hy : Int),
    checkDoubleCritTree x y hx hy t = true →
    ∀ w2 v : ℂ, InBox x y hx hy w2 → ‖w2‖ ≤ 1 → 0 ≤ w2.im → (1 / 30 : ℝ) < ‖w2 - 1‖ → ‖v‖ ≤ 1 →
      (280 : ℝ) < ‖Q1_9 1 w2 v‖ := by
  intro t
  induction t with
  | skip =>
    intro x y hx hy hok w2 v hw2 hw2n hw2im h30 _
    unfold checkDoubleCritTree at hok
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
    have hS := S_pos_R
    rcases hok with (h1 | h2) | h3
    · have hmin := boxRminSq_le hw2
      have hgt : (1 : ℝ) < (boxRminSq x y hx hy : ℝ) / (S : ℝ) ^ 2 := by
        rw [one_lt_div (sq_pos_of_pos hS)]
        have : ((S * S : Int) : ℝ) < (boxRminSq x y hx hy : ℝ) := Int.cast_lt.mpr h1
        push_cast at this; linarith
      have hsq : ‖w2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w2]
      linarith
    · have : ((y + hy : Int) : ℝ) / (S : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h2) hS
      linarith [hw2.2.2.2]
    · have := boxInStage0_sound hw2 h3; linarith
  | leaf fuel =>
    intro x y hx hy hok w2 v hw2 _ _ _ hv
    unfold checkDoubleCritTree checkDoubleCritLeaf at hok
    by_cases hneg : hx < 0 ∨ hy < 0
    · have : (hx < 0 || hy < 0) = true := by rcases hneg with h | h <;> simp [h]
      rw [if_pos this] at hok; simp at hok
    · push Not at hneg
      have hnc : (hx < 0 || hy < 0) = false := by simp [not_lt.mpr hneg.1, not_lt.mpr hneg.2]
      rw [if_neg (by simp [hnc])] at hok
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hokr, hcirc⟩
      have hdw := inBox_dw_bounds hw2 hneg.1 hneg.2 hokr
      set dw : ℂ := w2 - (⟨x, y⟩ : GInt).toScaled
      have hSeq := SNat_eq_S; have hS := SNat_pos_R
      have hhx_eq : (hx.natAbs : ℝ) = (hx : ℝ) := by rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hneg.1]
      have hhy_eq : (hy.natAbs : ℝ) = (hy : ℝ) := by rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hneg.2]
      have hr2_eq : ((normUpperChecked ⟨hx, hy⟩).2.natAbs : ℝ) = ((normUpperChecked ⟨hx, hy⟩).2 : ℝ) := by
        have hnnI : 0 ≤ (normUpperChecked ⟨hx, hy⟩).2 := by exact_mod_cast (normUpperChecked_sound hokr rfl).2
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hnnI]
      have hge := checkCircleGen_sound (dw2 := dw) hcirc
        (fun _ => by rw [hhx_eq, hSeq]; exact hdw.1)
        (fun _ => by rw [hhy_eq, hSeq]; exact hdw.2.1)
        (by rw [hr2_eq, hSeq]; exact hdw.2.2) v hv
      have hpoly : polyEvalC (List.zipWith (fun a b => (⟨a * S + b * x, b * y⟩ : GInt))
            [840, -1050, 840, -420, 120, -15] [-210, 420, -420, 240, -75, 10]) v +
          polyEvalC (List.map (fun b => (⟨b * S, 0⟩ : GInt)) [-210, 420, -420, 240, -75, 10]) v * dw =
          Q1_9 1 w2 v := by
        have hw_eq : w2 = (⟨x, y⟩ : GInt).toScaled + dw := by dsimp [dw]; ring
        rw [hw_eq]
        have hSC : (S : ℂ) ≠ 0 := by unfold S; norm_num
        have h1 : ∀ a b : Int, (⟨a * S + b * x, b * y⟩ : GInt).toScaled =
            ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * (⟨x, y⟩ : GInt).toScaled := by
          intro a b; rw [GInt.toScaled, GInt.toScaled, GInt.toComplex, GInt.toComplex]
          push_cast; field_simp [hSC]; ring
        simp only [List.zipWith, List.map, polyEvalC_len6, h1, scaledInt_toScaled]
        unfold Q1_9 J0_9 J1_9 J2_9; push_cast; ring
      rw [hpoly] at hge
      have hdiv : ((280 * SNat : Nat) : ℝ) / (SNat : ℝ) = 280 := by push_cast; field_simp [ne_of_gt hS]
      rw [hdiv] at hge; exact hge
  | splitX l r ihl ihr =>
    intro x y hx hy hok w2 v hw2 hw2n hw2im h30 hv
    unfold checkDoubleCritTree at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rcases inBox_splitX hw2 hok.1.1 with hl | hr
    · exact ihl (x - hx / 2) y (hx / 2) hy hok.1.2 w2 v hl hw2n hw2im h30 hv
    · exact ihr (x + hx / 2) y (hx / 2) hy hok.2 w2 v hr hw2n hw2im h30 hv
  | splitY b t ihb iht =>
    intro x y hx hy hok w2 v hw2 hw2n hw2im h30 hv
    unfold checkDoubleCritTree at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rcases inBox_splitY hw2 hok.1.1 with hb | ht
    · exact ihb x (y - hy / 2) hx (hy / 2) hok.1.2 w2 v hb hw2n hw2im h30 hv
    · exact iht x (y + hy / 2) hx (hy / 2) hok.2 w2 v ht hw2n hw2im h30 hv

/-- **Stage 1c Soundness (`a ∈ D \ C_+^{(9)}, 0 ≤ a.im, 161/200 < ‖a‖, 1/30 < ‖a - 1‖, ‖v‖ ≤ 1` → `280 < ‖H9Poly a v‖`)**! -/
theorem checkStage1cTree_sound : ∀ (t : CertTree2D) (x y hx hy : Int),
    checkStage1cTree x y hx hy t = true →
    ∀ a v : ℂ, InBox x y hx hy a → ‖a‖ ≤ 1 → 0 ≤ a.im → (161 / 200 : ℝ) < ‖a‖ →
      (1 / 30 : ℝ) < ‖a - 1‖ → ¬ InCplus9 a → ‖v‖ ≤ 1 →
      (280 : ℝ) < ‖H9Poly a v‖ := by
  intro t
  induction t with
  | skip =>
    intro x y hx hy hok a v ha han haim hr h30 hnotc _
    unfold checkStage1cTree at hok
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
    have hS := S_pos_R
    rcases hok with ((((h1 | h2) | h3) | h4) | h5)
    · have hmin := boxRminSq_le ha
      have hgt : (1 : ℝ) < (boxRminSq x y hx hy : ℝ) / (S : ℝ) ^ 2 := by
        rw [one_lt_div (sq_pos_of_pos hS)]
        have : ((S * S : Int) : ℝ) < (boxRminSq x y hx hy : ℝ) := Int.cast_lt.mpr h1
        push_cast at this; linarith
      have hsq : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
      linarith
    · have : ((y + hy : Int) : ℝ) / (S : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h2) hS
      linarith [ha.2.2.2]
    · have := boxInR1d_sound ha han h3; linarith
    · have := boxInStage0_sound ha h4; linarith
    · exact absurd (boxInsideCplus9_sound ha han hr h5) hnotc
  | leaf fuel =>
    intro x y hx hy hok a v ha _ _ _ _ _ hv
    unfold checkStage1cTree checkStage1cLeaf at hok
    by_cases hneg : hx < 0 ∨ hy < 0
    · have : (hx < 0 || hy < 0) = true := by rcases hneg with h | h <;> simp [h]
      rw [if_pos this] at hok; simp at hok
    · push Not at hneg
      have hnc : (hx < 0 || hy < 0) = false := by simp [not_lt.mpr hneg.1, not_lt.mpr hneg.2]
      rw [if_neg (by simp [hnc])] at hok
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hokr, hcirc⟩
      have hdw := inBox_dw_bounds ha hneg.1 hneg.2 hokr
      set dw : ℂ := a - (⟨x, y⟩ : GInt).toScaled
      have hSeq := SNat_eq_S; have hS := SNat_pos_R
      have hhx_eq : (hx.natAbs : ℝ) = (hx : ℝ) := by rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hneg.1]
      have hhy_eq : (hy.natAbs : ℝ) = (hy : ℝ) := by rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hneg.2]
      have hr2_eq : ((normUpperChecked ⟨hx, hy⟩).2.natAbs : ℝ) = ((normUpperChecked ⟨hx, hy⟩).2 : ℝ) := by
        have hnnI : 0 ≤ (normUpperChecked ⟨hx, hy⟩).2 := by exact_mod_cast (normUpperChecked_sound hokr rfl).2
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hnnI]
      have hge := checkCircleGen_sound (dw2 := dw) hcirc
        (fun _ => by rw [hhx_eq, hSeq]; exact hdw.1)
        (fun _ => by rw [hhy_eq, hSeq]; exact hdw.2.1)
        (by rw [hr2_eq, hSeq]; exact hdw.2.2) v hv
      have ha_eq : (⟨x, y⟩ : GInt).toScaled + dw = a := by dsimp [dw]; ring
      have hpoly := H9_polyEval_eq x y dw v
      rw [ha_eq] at hpoly
      rw [hpoly] at hge
      have hdiv : ((280 * SNat : Nat) : ℝ) / (SNat : ℝ) = 280 := by push_cast; field_simp [ne_of_gt hS]
      rw [hdiv] at hge; exact hge
  | splitX l r ihl ihr =>
    intro x y hx hy hok a v ha han haim hr h30 hnotc hv
    unfold checkStage1cTree at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rcases inBox_splitX ha hok.1.1 with hl | hr'
    · exact ihl (x - hx / 2) y (hx / 2) hy hok.1.2 a v hl han haim hr h30 hnotc hv
    · exact ihr (x + hx / 2) y (hx / 2) hy hok.2 a v hr' han haim hr h30 hnotc hv
  | splitY b t ihb iht =>
    intro x y hx hy hok a v ha han haim hr h30 hnotc hv
    unfold checkStage1cTree at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rcases inBox_splitY ha hok.1.1 with hb | ht
    · exact ihb x (y - hy / 2) hx (hy / 2) hok.1.2 a v hb han haim hr h30 hnotc hv
    · exact iht x (y + hy / 2) hx (hy / 2) hok.2 a v ht han haim hr h30 hnotc hv

end DualSmale
