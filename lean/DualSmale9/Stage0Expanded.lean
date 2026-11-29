/-
  DualSmale9/Stage0Expanded.lean

  Expanded Stage 0 Quantitative Local Ball Theorem for `H_9(a, v)`:
    For ALL `(a, v)` in the closed unit polydisk `‖a‖ ≤ 1, ‖v‖ ≤ 1` with `(a, v) ≠ (1, 1)`
    and `‖a - 1‖ ≤ 1 / 30`, `‖v - 1‖ ≤ 1 / 5`, we have STRICTLY:
      `1 < ‖(9 : ℂ) * H_9(a, v)‖`.

  Exact degree-9 Taylor expansion around `(1, 1)` (`a = 1 + d1`, `v = 1 + d2`):
    `Q2 = 1 - (1/8) d1 - (3/4) d2 + (3/14) d1 d2 + (15/28) d2^2`
    `C3 = -(5/14) d2^3 - (15/56) d1 d2^2`
    `R4 = (3/14) d2^4 - (3/28) d2^5 + (1/28) d2^6`
       `+ (2/7) d1 d2^3 - (15/56) d1 d2^4 + (3/14) d1 d2^5 - (1/8) d1 d2^6`
  Retaining the positive disk slack variables `u1 = -x1 - (x1^2+y1^2)/2 ≥ 0` and
  `u2 = -x2 - (x2^2+y2^2)/2 ≥ 0`, every degree-3/4/5 term is explicitly bounded,
  yielding `‖R4‖ ≤ (13/1000) * ‖d2‖^2` and `‖Q2 + C3‖ > 1 + (13/1000) * ‖d2‖^2`.
-/

import DualSmale9.PolynomialReduction

open scoped BigOperators
open Complex

namespace DualSmale

set_option maxHeartbeats 800000 in
/-- **Expanded Stage 0 Local Ball Theorem for `H_9(a, v)`**:
    For ALL `(a, v)` with `‖a‖ ≤ 1`, `‖v‖ ≤ 1`, `(a, v) ≠ (1, 1)`,
    `‖a - 1‖ ≤ 1 / 30`, and `‖v - 1‖ ≤ 1 / 5`, we have strictly:
      `1 < ‖(9 : ℂ) * H_9(a, v)‖`. -/
theorem stage0_H9_wide_ball {a v : ℂ} (ha : ‖a‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hne : a ≠ 1 ∨ v ≠ 1)
    (ha_ball : ‖a - 1‖ ≤ 1 / 30) (hv_ball : ‖v - 1‖ ≤ 1 / 5) :
    1 < ‖(9 : ℂ) * P1Form 9 (fun i : Fin 7 => if i = Fin.last 6 then a else v)‖ := by
  set d1 : ℂ := a - 1
  set d2 : ℂ := v - 1
  have ha_eq : a = 1 + d1 := by dsimp [d1]; ring
  have hv_eq : v = 1 + d2 := by dsimp [d2]; ring
  set Z : ℂ := (9 : ℂ) * P1Form 9 (fun i : Fin 7 => if i = Fin.last 6 then a else v)
  set Q2 : ℂ := 1 - (1 / 8 : ℂ) * d1 - (3 / 4 : ℂ) * d2 +
      (3 / 14 : ℂ) * d1 * d2 + (15 / 28 : ℂ) * d2 ^ 2
  set C3 : ℂ := (-5 / 14 : ℂ) * d2 ^ 3 - (15 / 56 : ℂ) * d1 * d2 ^ 2
  set R4 : ℂ := (3 / 14 : ℂ) * d2 ^ 4 - (3 / 28 : ℂ) * d2 ^ 5 + (1 / 28 : ℂ) * d2 ^ 6 +
      (2 / 7 : ℂ) * d1 * d2 ^ 3 - (15 / 56 : ℂ) * d1 * d2 ^ 4 +
      (3 / 14 : ℂ) * d1 * d2 ^ 5 - (1 / 8 : ℂ) * d1 * d2 ^ 6
  have hZ_eq : Z = (Q2 + C3) + R4 := by
    have h280 := exact_H9_integer_identity a v
    have h280_ne : (280 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h280_ne
    calc
      (280 : ℂ) * Z = (280 : ℂ) * 9 * P1Form 9 (fun i : Fin 7 => if i = Fin.last 6 then a else v) := by
        dsimp [Z]; ring
      _ = (1260 - 2520 * v + 3150 * v ^ 2 - 2520 * v ^ 3 + 1260 * v ^ 4 - 360 * v ^ 5 + 45 * v ^ 6) +
          a * (-420 + 1260 * v - 1890 * v ^ 2 + 1680 * v ^ 3 - 900 * v ^ 4 + 270 * v ^ 5 - 35 * v ^ 6) := h280
      _ = (280 : ℂ) * ((Q2 + C3) + R4) := by
        dsimp [Q2, C3, R4]; rw [ha_eq, hv_eq]; ring
  set x1 := d1.re; set y1 := d1.im
  set x2 := d2.re; set y2 := d2.im
  have hd1_sq : x1 ^ 2 + y1 ^ 2 = ‖d1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hd2_sq : x2 ^ 2 + y2 ^ 2 = ‖d2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h1_le : ‖d1‖ ≤ 1 / 30 := ha_ball
  have h2_le : ‖d2‖ ≤ 1 / 5 := hv_ball
  have h1_nn : 0 ≤ ‖d1‖ := norm_nonneg d1
  have h2_nn : 0 ≤ ‖d2‖ := norm_nonneg d2
  have hd1_sq_le : x1 ^ 2 + y1 ^ 2 ≤ 1 / 900 := by
    rw [hd1_sq]; nlinarith only [h1_le, h1_nn]
  have hd2_sq_le : x2 ^ 2 + y2 ^ 2 ≤ 1 / 25 := by
    rw [hd2_sq]; nlinarith only [h2_le, h2_nn]
  set u1 : ℝ := -x1 - (x1 ^ 2 + y1 ^ 2) / 2
  set u2 : ℝ := -x2 - (x2 ^ 2 + y2 ^ 2) / 2
  have hu1_nn : 0 ≤ u1 := by
    have hns : Complex.normSq a ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
    rw [ha_eq, Complex.normSq_apply] at hns
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at hns
    dsimp [u1, x1, y1]; linarith
  have hu2_nn : 0 ≤ u2 := by
    have hns : Complex.normSq v ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg v]
    rw [hv_eq, Complex.normSq_apply] at hns
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at hns
    dsimp [u2, x2, y2]; linarith
  have hx1_nonpos : x1 ≤ 0 := by dsimp [u1] at hu1_nn; nlinarith [sq_nonneg x1, sq_nonneg y1]
  have hx2_nonpos : x2 ≤ 0 := by dsimp [u2] at hu2_nn; nlinarith [sq_nonneg x2, sq_nonneg y2]
  have hx1_eq : x1 = -u1 - (x1 ^ 2 + y1 ^ 2) / 2 := by dsimp [u1]; ring
  have hx2_eq : x2 = -u2 - (x2 ^ 2 + y2 ^ 2) / 2 := by dsimp [u2]; ring
  have hpos_sum : 0 < x1 ^ 2 + y1 ^ 2 + x2 ^ 2 + y2 ^ 2 := by
    rcases hne with hne1 | hne2
    · have hpos : 0 < ‖d1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
      nlinarith [hd1_sq, sq_nonneg x2, sq_nonneg y2]
    · have hpos : 0 < ‖d2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne2)
      nlinarith [hd2_sq, sq_nonneg x1, sq_nonneg y1]
  -- Step 1: Bound ‖R4‖ ≤ (13 / 1000) * ‖d2‖^2 (exact at 1/30, 1/5: 0.011906 * ‖d2‖^2)!
  have hR4_bound : ‖R4‖ ≤ (13 / 1000 : ℝ) * ‖d2‖ ^ 2 := by
    have htri : ‖R4‖ ≤
        (3 / 14) * ‖d2‖ ^ 4 + (3 / 28) * ‖d2‖ ^ 5 + (1 / 28) * ‖d2‖ ^ 6 +
        (2 / 7) * ‖d1‖ * ‖d2‖ ^ 3 + (15 / 56) * ‖d1‖ * ‖d2‖ ^ 4 +
        (3 / 14) * ‖d1‖ * ‖d2‖ ^ 5 + (1 / 8) * ‖d1‖ * ‖d2‖ ^ 6 := by
      dsimp [R4]
      have t1 := norm_sub_le ((3/14:ℂ)*d2^4 - (3/28:ℂ)*d2^5 + (1/28:ℂ)*d2^6 + (2/7:ℂ)*d1*d2^3 - (15/56:ℂ)*d1*d2^4 + (3/14:ℂ)*d1*d2^5) ((1/8:ℂ)*d1*d2^6)
      have t2 := norm_add_le ((3/14:ℂ)*d2^4 - (3/28:ℂ)*d2^5 + (1/28:ℂ)*d2^6 + (2/7:ℂ)*d1*d2^3 - (15/56:ℂ)*d1*d2^4) ((3/14:ℂ)*d1*d2^5)
      have t3 := norm_sub_le ((3/14:ℂ)*d2^4 - (3/28:ℂ)*d2^5 + (1/28:ℂ)*d2^6 + (2/7:ℂ)*d1*d2^3) ((15/56:ℂ)*d1*d2^4)
      have t4 := norm_add_le ((3/14:ℂ)*d2^4 - (3/28:ℂ)*d2^5 + (1/28:ℂ)*d2^6) ((2/7:ℂ)*d1*d2^3)
      have t5 := norm_add_le ((3/14:ℂ)*d2^4 - (3/28:ℂ)*d2^5) ((1/28:ℂ)*d2^6)
      have t6 := norm_sub_le ((3/14:ℂ)*d2^4) ((3/28:ℂ)*d2^5)
      simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat, norm_one] at t1 t2 t3 t4 t5 t6
      linarith
    have h2sq : ‖d2‖ ^ 2 ≤ 1 / 25 := by nlinarith only [h2_le, h2_nn]
    have h24 : ‖d2‖ ^ 4 ≤ (1 / 25) * ‖d2‖ ^ 2 := by
      have : ‖d2‖ ^ 4 = ‖d2‖ ^ 2 * ‖d2‖ ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h2sq (sq_nonneg _)
    have h25 : ‖d2‖ ^ 5 ≤ (1 / 125) * ‖d2‖ ^ 2 := by
      have : ‖d2‖ ^ 5 = ‖d2‖ * ‖d2‖ ^ 4 := by ring
      rw [this]; calc ‖d2‖ * ‖d2‖ ^ 4 ≤ (1 / 5) * ((1 / 25) * ‖d2‖ ^ 2) :=
            mul_le_mul h2_le h24 (by positivity) (by norm_num)
        _ = (1 / 125) * ‖d2‖ ^ 2 := by ring
    have h26 : ‖d2‖ ^ 6 ≤ (1 / 625) * ‖d2‖ ^ 2 := by
      have : ‖d2‖ ^ 6 = ‖d2‖ * ‖d2‖ ^ 5 := by ring
      rw [this]; calc ‖d2‖ * ‖d2‖ ^ 5 ≤ (1 / 5) * ((1 / 125) * ‖d2‖ ^ 2) :=
            mul_le_mul h2_le h25 (by positivity) (by norm_num)
        _ = (1 / 625) * ‖d2‖ ^ 2 := by ring
    have h123 : ‖d1‖ * ‖d2‖ ^ 3 ≤ (1 / 150) * ‖d2‖ ^ 2 := by
      have : ‖d1‖ * ‖d2‖ ^ 3 = (‖d1‖ * ‖d2‖) * ‖d2‖ ^ 2 := by ring
      rw [this]
      have h12 : ‖d1‖ * ‖d2‖ ≤ 1 / 150 := by nlinarith only [h1_le, h2_le, h1_nn, h2_nn]
      exact mul_le_mul_of_nonneg_right h12 (sq_nonneg _)
    have h124 : ‖d1‖ * ‖d2‖ ^ 4 ≤ (1 / 750) * ‖d2‖ ^ 2 := by
      calc ‖d1‖ * ‖d2‖ ^ 4 ≤ (1 / 30) * ((1 / 25) * ‖d2‖ ^ 2) :=
            mul_le_mul h1_le h24 (by positivity) (by norm_num)
        _ = (1 / 750) * ‖d2‖ ^ 2 := by ring
    have h125 : ‖d1‖ * ‖d2‖ ^ 5 ≤ (1 / 3750) * ‖d2‖ ^ 2 := by
      calc ‖d1‖ * ‖d2‖ ^ 5 ≤ (1 / 30) * ((1 / 125) * ‖d2‖ ^ 2) :=
            mul_le_mul h1_le h25 (by positivity) (by norm_num)
        _ = (1 / 3750) * ‖d2‖ ^ 2 := by ring
    have h126 : ‖d1‖ * ‖d2‖ ^ 6 ≤ (1 / 18750) * ‖d2‖ ^ 2 := by
      calc ‖d1‖ * ‖d2‖ ^ 6 ≤ (1 / 30) * ((1 / 625) * ‖d2‖ ^ 2) :=
            mul_le_mul h1_le h26 (by positivity) (by norm_num)
        _ = (1 / 18750) * ‖d2‖ ^ 2 := by ring
    have ha1 : (2 / 7 : ℝ) * ‖d1‖ * ‖d2‖ ^ 3 = (2 / 7) * (‖d1‖ * ‖d2‖ ^ 3) := by ring
    have ha2 : (15 / 56 : ℝ) * ‖d1‖ * ‖d2‖ ^ 4 = (15 / 56) * (‖d1‖ * ‖d2‖ ^ 4) := by ring
    have ha3 : (3 / 14 : ℝ) * ‖d1‖ * ‖d2‖ ^ 5 = (3 / 14) * (‖d1‖ * ‖d2‖ ^ 5) := by ring
    have ha4 : (1 / 8 : ℝ) * ‖d1‖ * ‖d2‖ ^ 6 = (1 / 8) * (‖d1‖ * ‖d2‖ ^ 6) := by ring
    rw [ha1, ha2, ha3, ha4] at htri
    linarith only [htri, h24, h25, h26, h123, h124, h125, h126, sq_nonneg ‖d2‖]
  -- Step 2: Expand ‖Q2 + C3‖^2 ≥ ‖Q2‖^2 + 2 Re(Q2 * conj(C3)) and prove > (1 + (13/1000) * ‖d2‖^2)^2!
  have hQ2C3_lb : ‖Q2‖ ^ 2 + 2 * (Q2.re * C3.re + Q2.im * C3.im) ≤ ‖Q2 + C3‖ ^ 2 := by
    have h1 : ‖Q2 + C3‖ ^ 2 = (Q2.re + C3.re) ^ 2 + (Q2.im + C3.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have h2 : ‖Q2‖ ^ 2 = Q2.re ^ 2 + Q2.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [h1, h2]
    nlinarith [sq_nonneg C3.re, sq_nonneg C3.im]
  set r1sq : ℝ := x1 ^ 2 + y1 ^ 2
  set r2sq : ℝ := x2 ^ 2 + y2 ^ 2
  have hexact :
      (Q2.re ^ 2 + Q2.im ^ 2 + 2 * (Q2.re * C3.re + Q2.im * C3.im) - 1) =
      -- Group 1: Positive linear + quadratic core
      ((1 / 4 : ℝ) * u1 + (3 / 2 : ℝ) * u2 +
       (9 / 64 : ℝ) * x1 ^ 2 + (69 / 112 : ℝ) * x1 * x2 + (267 / 112 : ℝ) * x2 ^ 2 +
       (9 / 448 : ℝ) * y1 ^ 2 + (27 / 224 : ℝ) * y2 ^ 2 + (27 / 224 : ℝ) * (y1 - y2) ^ 2) +
      -- Group 2: Non-negative degree 3, 4, 5 terms (since x1 ≤ 0, x2 ≤ 0!)
      ((-85 / 56 : ℝ) * x2 ^ 3 + (-3 / 56 : ℝ) * x2 * r1sq + (-111 / 112 : ℝ) * x1 * x2 ^ 2 +
       (225 / 392 : ℝ) * x2 ^ 2 * y2 ^ 2 + (645 / 784 : ℝ) * x2 ^ 4 +
       (177 / 1568 : ℝ) * r1sq * x2 ^ 2 + (285 / 784 : ℝ) * x1 * x2 * y2 ^ 2 +
       (565 / 784 : ℝ) * x1 * x2 ^ 3 +
       (-75 / 196 : ℝ) * x2 * r2sq ^ 2 + (-15 / 112 : ℝ) * x1 * r2sq ^ 2 +
       (-45 / 392 : ℝ) * r1sq * x2 * r2sq + (-240 / 784 : ℝ) * x1 * x2 ^ 2 * r2sq) +
      -- Group 3: Potentially negative terms (8 terms, bounded below explicitly!)
      ((75 / 56 : ℝ) * x2 * y2 ^ 2 + (45 / 56 : ℝ) * x2 * y1 * y2 + (39 / 112 : ℝ) * x1 * y2 ^ 2 +
       (-195 / 784 : ℝ) * y2 ^ 4 + (-205 / 784 : ℝ) * y1 * y2 ^ 3 + (75 / 784 : ℝ) * y1 * y2 * x2 ^ 2 +
       (-33 / 1568 : ℝ) * r1sq * y2 ^ 2 + (-15 / 49 : ℝ) * x2 * y1 * y2 * r2sq) := by
    have hQ2re : Q2.re = 1 - x1 / 8 - 3 * x2 / 4 + (3 / 14) * (x1 * x2 - y1 * y2) +
        (15 / 28) * (x2 ^ 2 - y2 ^ 2) := by
      simp [Q2, x1, y1, x2, y2, sq]; ring
    have hQ2im : Q2.im = -y1 / 8 - 3 * y2 / 4 + (3 / 14) * (x1 * y2 + x2 * y1) +
        (15 / 14) * (x2 * y2) := by
      simp [Q2, x1, y1, x2, y2, sq]; ring
    have hC3re : C3.re = (-5 / 14) * (x2 ^ 3 - 3 * x2 * y2 ^ 2) -
        (15 / 56) * (x1 * (x2 ^ 2 - y2 ^ 2) - 2 * y1 * x2 * y2) := by
      simp [C3, x1, y1, x2, y2, pow_succ]; ring
    have hC3im : C3.im = (-5 / 14) * (3 * x2 ^ 2 * y2 - y2 ^ 3) -
        (15 / 56) * (2 * x1 * x2 * y2 + y1 * (x2 ^ 2 - y2 ^ 2)) := by
      simp [C3, x1, y1, x2, y2, pow_succ]; ring
    rw [hQ2re, hQ2im, hC3re, hC3im]
    dsimp [u1, u2, r1sq, r2sq]
    ring
  have hgrp2_nn : 0 ≤
      ((-85 / 56 : ℝ) * x2 ^ 3 + (-3 / 56 : ℝ) * x2 * r1sq + (-111 / 112 : ℝ) * x1 * x2 ^ 2 +
       (225 / 392 : ℝ) * x2 ^ 2 * y2 ^ 2 + (645 / 784 : ℝ) * x2 ^ 4 +
       (177 / 1568 : ℝ) * r1sq * x2 ^ 2 + (285 / 784 : ℝ) * x1 * x2 * y2 ^ 2 +
       (565 / 784 : ℝ) * x1 * x2 ^ 3 +
       (-75 / 196 : ℝ) * x2 * r2sq ^ 2 + (-15 / 112 : ℝ) * x1 * r2sq ^ 2 +
       (-45 / 392 : ℝ) * r1sq * x2 * r2sq + (-240 / 784 : ℝ) * x1 * x2 ^ 2 * r2sq) := by
    have hr1_nn : 0 ≤ r1sq := by dsimp [r1sq]; positivity
    have hr2_nn : 0 ≤ r2sq := by dsimp [r2sq]; positivity
    have hx1x2_nn : 0 ≤ x1 * x2 := mul_nonneg_of_nonpos_of_nonpos hx1_nonpos hx2_nonpos
    have h_a : 0 ≤ -(x2 ^ 3) := by
      have : -(x2 ^ 3) = (-x2) * x2 ^ 2 := by ring
      rw [this]; exact mul_nonneg (by linarith) (sq_nonneg _)
    have h_b : 0 ≤ -(x2 * r1sq) := by
      have : -(x2 * r1sq) = (-x2) * r1sq := by ring
      rw [this]; exact mul_nonneg (by linarith) hr1_nn
    have h_c : 0 ≤ -(x1 * x2 ^ 2) := by
      have : -(x1 * x2 ^ 2) = (-x1) * x2 ^ 2 := by ring
      rw [this]; exact mul_nonneg (by linarith) (sq_nonneg _)
    have h_d : 0 ≤ x2 ^ 2 * y2 ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h_e : 0 ≤ x2 ^ 4 := by positivity
    have h_f : 0 ≤ r1sq * x2 ^ 2 := mul_nonneg hr1_nn (sq_nonneg _)
    have h_g : 0 ≤ x1 * x2 * y2 ^ 2 := mul_nonneg hx1x2_nn (sq_nonneg _)
    have h_h : 0 ≤ x1 * x2 ^ 3 := by
      have : x1 * x2 ^ 3 = (x1 * x2) * x2 ^ 2 := by ring
      rw [this]; exact mul_nonneg hx1x2_nn (sq_nonneg _)
    have h_i : 0 ≤ -(x2 * r2sq ^ 2) := by
      have : -(x2 * r2sq ^ 2) = (-x2) * r2sq ^ 2 := by ring
      rw [this]; exact mul_nonneg (by linarith) (sq_nonneg _)
    have h_j : 0 ≤ -(x1 * r2sq ^ 2) := by
      have : -(x1 * r2sq ^ 2) = (-x1) * r2sq ^ 2 := by ring
      rw [this]; exact mul_nonneg (by linarith) (sq_nonneg _)
    have h_k : 0 ≤ -(r1sq * x2 * r2sq) := by
      have : -(r1sq * x2 * r2sq) = r1sq * (-x2) * r2sq := by ring
      rw [this]; exact mul_nonneg (mul_nonneg hr1_nn (by linarith)) hr2_nn
    have h_l : 0 ≤ -(x1 * x2 ^ 2 * r2sq) := by
      have : -(x1 * x2 ^ 2 * r2sq) = (-x1) * x2 ^ 2 * r2sq := by ring
      rw [this]; exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hr2_nn
    linarith only [h_a, h_b, h_c, h_d, h_e, h_f, h_g, h_h, h_i, h_j, h_k, h_l]
  -- Bound each of the 8 terms in group 3 explicitly on |d1| ≤ 1/30, |d2| ≤ 1/5!
  have hy1_sq : y1 ^ 2 ≤ 1 / 900 := by nlinarith only [hd1_sq_le, sq_nonneg x1]
  have hy2_sq : y2 ^ 2 ≤ 1 / 25 := by nlinarith only [hd2_sq_le, sq_nonneg x2]
  have hx2_sq : x2 ^ 2 ≤ 1 / 25 := by nlinarith only [hd2_sq_le, sq_nonneg y2]
  have hx2_abs : -x2 ≤ 1 / 5 := by nlinarith only [hx2_nonpos, hx2_sq]
  have hy1y2_amgm : |y1 * y2| ≤ y1 ^ 2 / 4 + y2 ^ 2 := by
    have h1 : 0 ≤ (|y1| / 2 - |y2|) ^ 2 := sq_nonneg _
    rw [abs_mul]; nlinarith only [h1, sq_abs y1, sq_abs y2]
  have hy1y2_abs_bound : |y1 * y2| ≤ 1 / 150 := by
    have hy1_le : |y1| ≤ 1 / 30 := by
      have : |y1| ^ 2 ≤ (1 / 30 : ℝ) ^ 2 := by rw [sq_abs]; linarith only [hy1_sq]
      nlinarith only [this, abs_nonneg y1]
    have hy2_le : |y2| ≤ 1 / 5 := by
      have : |y2| ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by rw [sq_abs]; linarith only [hy2_sq]
      nlinarith only [this, abs_nonneg y2]
    rw [abs_mul]
    calc |y1| * |y2| ≤ (1 / 30 : ℝ) * (1 / 5) :=
          mul_le_mul hy1_le hy2_le (abs_nonneg y2) (by norm_num)
      _ = 1 / 150 := by norm_num
  have ht1 : -((75 / 56 : ℝ) * (u2 / 25 + y2 ^ 2 / 50)) ≤ (75 / 56 : ℝ) * x2 * y2 ^ 2 := by
    rw [hx2_eq]
    have h1 : u2 * y2 ^ 2 ≤ u2 / 25 := by nlinarith only [hu2_nn, hy2_sq]
    have h2 : (r2sq / 2) * y2 ^ 2 ≤ y2 ^ 2 / 50 := by
      have : r2sq ≤ 1 / 25 := hd2_sq_le
      nlinarith only [this, sq_nonneg y2]
    nlinarith only [h1, h2]
  have ht2 : -((45 / 56 : ℝ) * (u2 / 150 + (y1 ^ 2 / 4 + y2 ^ 2) / 50)) ≤
      (45 / 56 : ℝ) * x2 * y1 * y2 := by
    have hmul : -x2 = u2 + r2sq / 2 := by linarith only [hx2_eq]
    have habs : |x2 * y1 * y2| ≤ (u2 + r2sq / 2) * |y1 * y2| := by
      rw [mul_assoc, abs_mul, abs_of_nonpos hx2_nonpos, hmul]
    have h1 : u2 * |y1 * y2| ≤ u2 / 150 := by nlinarith only [hu2_nn, hy1y2_abs_bound]
    have h2 : (r2sq / 2) * |y1 * y2| ≤ (y1 ^ 2 / 4 + y2 ^ 2) / 50 := by
      have hr2_le : r2sq / 2 ≤ 1 / 50 := by linarith only [hd2_sq_le]
      calc (r2sq / 2) * |y1 * y2| ≤ (1 / 50) * (y1 ^ 2 / 4 + y2 ^ 2) :=
            mul_le_mul hr2_le hy1y2_amgm (abs_nonneg _) (by norm_num)
        _ = (y1 ^ 2 / 4 + y2 ^ 2) / 50 := by ring
    have hle : |x2 * y1 * y2| ≤ u2 / 150 + (y1 ^ 2 / 4 + y2 ^ 2) / 50 := by linarith only [habs, h1, h2]
    linarith only [(abs_le.mp hle).1]
  have ht3 : -((39 / 112 : ℝ) * (u1 / 25 + y2 ^ 2 / 1800)) ≤ (39 / 112 : ℝ) * x1 * y2 ^ 2 := by
    rw [hx1_eq]
    have h1 : u1 * y2 ^ 2 ≤ u1 / 25 := by nlinarith only [hu1_nn, hy2_sq]
    have h2 : (r1sq / 2) * y2 ^ 2 ≤ y2 ^ 2 / 1800 := by
      have : r1sq ≤ 1 / 900 := hd1_sq_le
      nlinarith only [this, sq_nonneg y2]
    nlinarith only [h1, h2]
  have ht4 : -((195 / 784 : ℝ) * (y2 ^ 2 / 25)) ≤ (-195 / 784 : ℝ) * y2 ^ 4 := by
    nlinarith only [hy2_sq, sq_nonneg y2]
  have ht5 : -((205 / 784 : ℝ) * ((y1 ^ 2 / 4 + y2 ^ 2) / 25)) ≤ (-205 / 784 : ℝ) * y1 * y2 ^ 3 := by
    have habs : |y1 * y2 ^ 3| ≤ (y1 ^ 2 / 4 + y2 ^ 2) / 25 := by
      have : y1 * y2 ^ 3 = (y1 * y2) * y2 ^ 2 := by ring
      rw [this, abs_mul, abs_of_nonneg (sq_nonneg y2)]
      calc |y1 * y2| * y2 ^ 2 ≤ (y1 ^ 2 / 4 + y2 ^ 2) * (1 / 25) :=
            mul_le_mul hy1y2_amgm hy2_sq (sq_nonneg y2) (by positivity)
        _ = (y1 ^ 2 / 4 + y2 ^ 2) / 25 := by ring
    linarith only [(abs_le.mp habs).2]
  have ht6 : -((75 / 784 : ℝ) * ((y1 ^ 2 / 4 + y2 ^ 2) / 25)) ≤ (75 / 784 : ℝ) * y1 * y2 * x2 ^ 2 := by
    have habs : |y1 * y2 * x2 ^ 2| ≤ (y1 ^ 2 / 4 + y2 ^ 2) / 25 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x2)]
      calc |y1 * y2| * x2 ^ 2 ≤ (y1 ^ 2 / 4 + y2 ^ 2) * (1 / 25) :=
            mul_le_mul hy1y2_amgm hx2_sq (sq_nonneg x2) (by positivity)
        _ = (y1 ^ 2 / 4 + y2 ^ 2) / 25 := by ring
    linarith only [(abs_le.mp habs).1]
  have ht7 : -((33 / 1568 : ℝ) * (r1sq / 25)) ≤ (-33 / 1568 : ℝ) * r1sq * y2 ^ 2 := by
    have hr1_nn : 0 ≤ r1sq := by dsimp [r1sq]; positivity
    nlinarith only [hy2_sq, hr1_nn]
  have ht8 : -((15 / 49 : ℝ) * ((y1 ^ 2 / 4 + y2 ^ 2) / 125)) ≤
      (-15 / 49 : ℝ) * x2 * y1 * y2 * r2sq := by
    have hr2_nn : 0 ≤ r2sq := by dsimp [r2sq]; positivity
    have habs : |x2 * y1 * y2 * r2sq| ≤ (y1 ^ 2 / 4 + y2 ^ 2) / 125 := by
      have : x2 * y1 * y2 * r2sq = (y1 * y2) * (x2 * r2sq) := by ring
      rw [this, abs_mul (y1 * y2), abs_mul x2, abs_of_nonpos hx2_nonpos, abs_of_nonneg hr2_nn]
      have hxr : (-x2) * r2sq ≤ 1 / 125 := by nlinarith only [hx2_abs, hx2_nonpos, hd2_sq_le, hr2_nn]
      calc |y1 * y2| * ((-x2) * r2sq) ≤ (y1 ^ 2 / 4 + y2 ^ 2) * (1 / 125) :=
            mul_le_mul hy1y2_amgm hxr (mul_nonneg (by linarith) hr2_nn) (by positivity)
        _ = (y1 ^ 2 / 4 + y2 ^ 2) / 125 := by ring
    linarith only [(abs_le.mp habs).2]
  have hQ2C3_gt : (1 + (13 / 1000 : ℝ) * ‖d2‖ ^ 2) ^ 2 < ‖Q2 + C3‖ ^ 2 := by
    have hQ2_ns : ‖Q2‖ ^ 2 = Q2.re ^ 2 + Q2.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have h4 : r2sq ^ 2 ≤ (1 / 25) * r2sq := by
      have hr2_nn : 0 ≤ r2sq := by dsimp [r2sq]; positivity
      nlinarith only [hd2_sq_le, hr2_nn]
    have hexp : (1 + (13 / 1000 : ℝ) * r2sq) ^ 2 =
        1 + (26 / 1000 : ℝ) * r2sq + (169 / 1000000 : ℝ) * r2sq ^ 2 := by ring
    have hx1x2_nn : 0 ≤ x1 * x2 := mul_nonneg_of_nonpos_of_nonpos hx1_nonpos hx2_nonpos
    rw [← hd2_sq]
    have hcore : (26 / 1000 : ℝ) * r2sq + (169 / 1000000 : ℝ) * r2sq ^ 2 <
        Q2.re ^ 2 + Q2.im ^ 2 + 2 * (Q2.re * C3.re + Q2.im * C3.im) - 1 := by
      rw [hexact]
      have hy1_sq_nn : 0 ≤ y1 ^ 2 := sq_nonneg y1
      have hy2_sq_nn : 0 ≤ y2 ^ 2 := sq_nonneg y2
      have hx1_sq_nn : 0 ≤ x1 ^ 2 := sq_nonneg x1
      have hx2_sq_nn : 0 ≤ x2 ^ 2 := sq_nonneg x2
      have hdiff_sq : 0 ≤ (y1 - y2) ^ 2 := sq_nonneg (y1 - y2)
      dsimp [r1sq, r2sq] at ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 h4 ⊢
      linarith only [hgrp2_nn, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, h4,
        hu1_nn, hu2_nn, hx1x2_nn, hdiff_sq, hpos_sum, hx1_sq_nn, hy1_sq_nn, hx2_sq_nn, hy2_sq_nn]
    linarith only [hQ2C3_lb, hQ2_ns, hexp, hcore]
  have hQ2C3_lin : 1 + (13 / 1000 : ℝ) * ‖d2‖ ^ 2 < ‖Q2 + C3‖ := by
    nlinarith only [hQ2C3_gt, norm_nonneg (Q2 + C3), sq_nonneg ‖d2‖]
  have hrev : ‖Q2 + C3‖ - ‖R4‖ ≤ ‖Z‖ := by
    rw [hZ_eq]
    have h1 := norm_sub_le ((Q2 + C3) + R4) R4
    rw [add_sub_cancel_right] at h1
    linarith only [h1]
  linarith only [hQ2C3_lin, hR4_bound, hrev]

end DualSmale
