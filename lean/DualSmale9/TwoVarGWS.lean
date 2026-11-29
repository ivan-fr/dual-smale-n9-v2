/-
  DualSmale9/TwoVarGWS.lean

  The Three-Critical-Points / Two-Variable Grace-Walsh-Szego Collapse for degree n = 9:
    1. Exact scale, conjugation, and permutation symmetries of `dualSmaleQuotient`.
    2. Exact 5-variable symmetric multiaffine identities expressing
       `280 * 9 * dualSmaleQuotient 9 w j` (for `j = 0, 1, 2`) in terms of
       `w_1, w_2` and `(z_0, z_1, z_2, z_3, z_4)`.
    3. `two_var_gws_combo_collapse` & `two_var_gws_exceeds_one`:
       For any linear combination `α1 * Q1_9 + α2 * Q2_9 + α3 * Q3_9`, GWS on `D(0, R)`
       collapses `(z_0..z_4)` to a single variable `v` with `‖v‖ ≤ R`.
    4. `two_var_q3_pure_exceeds_one`:
       Exact change-of-variables `u_i = z_i / w_3 ∈ D(0, 1)` collapse for pure `Q3_9`,
       which is only QUADRATIC in `w_3⁻¹`!
    5. `inv_taylor_decomp` and `poly7_taylor_shift` (degree-7 Horner-Taylor shift identity).
-/

import DualSmale9.PolynomialReduction

open scoped BigOperators
open Complex

namespace DualSmale

/-- Scale invariance of `dualSmaleQuotient`: dividing all `w_k` by nonzero `c` leaves it unchanged. -/
theorem dualSmaleQuotient_scale {n : ℕ} (w : Fin (n - 1) → ℂ) {c : ℂ} (hc : c ≠ 0)
    (j : Fin (n - 1)) :
    dualSmaleQuotient n (fun k => w k / c) j = dualSmaleQuotient n w j := by
  unfold dualSmaleQuotient
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  have hfun : (fun k => (w k / c) / (w j / c)) = (fun k => w k / w j) := by
    ext k; exact div_div_div_cancel_right₀ hc (w k) (w j)
  rw [hfun]

/-- Conjugation symmetry of `elemSym`. -/
lemma elemSym_conj : ∀ (m : ℕ) (v : Fin m → ℂ) (k : ℕ),
    elemSym m (fun i => starRingEnd ℂ (v i)) k = starRingEnd ℂ (elemSym m v k) := by
  intro m
  induction m with
  | zero => intro v k; cases k <;> simp [elemSym]
  | succ m ih =>
    intro v k
    cases k with
    | zero => simp [elemSym]
    | succ k =>
      simp only [elemSym, map_add, map_mul]
      rw [ih (fun i => v i.castSucc) (k + 1), ih (fun i => v i.castSucc) k]

/-- Conjugation symmetry of `dualSmaleQuotient`. -/
theorem dualSmaleQuotient_conj {n : ℕ} (w : Fin (n - 1) → ℂ) (j : Fin (n - 1)) :
    dualSmaleQuotient n (fun k => starRingEnd ℂ (w k)) j =
      starRingEnd ℂ (dualSmaleQuotient n w j) := by
  unfold dualSmaleQuotient
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hfun : (fun k => starRingEnd ℂ (w k) / starRingEnd ℂ (w j)) =
      (fun k => starRingEnd ℂ (w k / w j)) := by
    ext k; exact (map_div₀ (starRingEnd ℂ) (w k) (w j)).symm
  rw [hfun, elemSym_conj, map_mul, map_div₀, map_pow, map_neg, map_one, map_natCast]

/-- Permutation invariance of `elemSym`. -/
lemma elemSym_perm {m : ℕ} (v : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) :
    ∀ k : ℕ, elemSym m (v ∘ σ) k = elemSym m v k := by
  have hpoly : ∀ z : ℂ,
      (∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ d * elemSym m (v ∘ σ) d * z ^ d) =
      (∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ d * elemSym m v d * z ^ d) := by
    intro z
    rw [← prod_one_sub_eq_sum_elemSym, ← prod_one_sub_eq_sum_elemSym]
    exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
  let P1 : Polynomial ℂ := ∑ d ∈ Finset.range (m + 1), Polynomial.C ((-1 : ℂ) ^ d * elemSym m (v ∘ σ) d) * Polynomial.X ^ d
  let P2 : Polynomial ℂ := ∑ d ∈ Finset.range (m + 1), Polynomial.C ((-1 : ℂ) ^ d * elemSym m v d) * Polynomial.X ^ d
  have hPeq : P1 = P2 := by
    apply Polynomial.funext
    intro z
    have hev : ∀ (f : ℕ → ℂ),
        (∑ d ∈ Finset.range (m + 1), Polynomial.C (f d) * Polynomial.X ^ d).eval z =
        ∑ d ∈ Finset.range (m + 1), f d * z ^ d := by
      intro f
      change (Polynomial.evalRingHom z) (∑ d ∈ Finset.range (m + 1), Polynomial.C (f d) * Polynomial.X ^ d) = _
      rw [map_sum]
      apply Finset.sum_congr rfl; intro d _; simp
    dsimp [P1, P2]; rw [hev, hev]; exact hpoly z
  intro k
  by_cases hk : k < m + 1
  · have hcoeff : P1.coeff k = P2.coeff k := by rw [hPeq]
    have hc : ∀ (f : ℕ → ℂ),
        (∑ d ∈ Finset.range (m + 1), Polynomial.C (f d) * Polynomial.X ^ d).coeff k = f k := by
      intro f
      change (Polynomial.lcoeff ℂ k) (∑ d ∈ Finset.range (m + 1), Polynomial.C (f d) * Polynomial.X ^ d) = f k
      rw [map_sum]
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Finset.mem_range.mpr hk]
    dsimp [P1, P2] at hcoeff
    rw [hc, hc] at hcoeff
    have hne : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    exact mul_left_cancel₀ hne hcoeff
  · rw [elemSym_eq_zero_of_lt m (v ∘ σ) k (by omega), elemSym_eq_zero_of_lt m v k (by omega)]

/-- Permutation invariance of `dualSmaleQuotient`. -/
theorem dualSmaleQuotient_perm {n : ℕ} (w : Fin (n - 1) → ℂ) (σ : Equiv.Perm (Fin (n - 1)))
    (j : Fin (n - 1)) :
    dualSmaleQuotient n (w ∘ σ) j = dualSmaleQuotient n w (σ j) := by
  unfold dualSmaleQuotient
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  exact elemSym_perm (fun k => w k / w (σ j)) σ m

/-- Exact degree-5 building blocks `J0_9, J1_9, J2_9` (scaled by `280 * 9 = 2520`). -/
def J0_9 (v : ℂ) : ℂ := 1260 - 2100 * v + 2100 * v ^ 2 - 1260 * v ^ 3 + 420 * v ^ 4 - 60 * v ^ 5
def J1_9 (v : ℂ) : ℂ := 420 - 1050 * v + 1260 * v ^ 2 - 840 * v ^ 3 + 300 * v ^ 4 - 45 * v ^ 5
def J2_9 (v : ℂ) : ℂ := 210 - 630 * v + 840 * v ^ 2 - 600 * v ^ 3 + 225 * v ^ 4 - 35 * v ^ 5

/-- Exact 2-variable collapsed polynomials `Q1_9, Q2_9, Q3_9` (scaled by `280 * 9 = 2520`). -/
def Q1_9 (w2 w3 v : ℂ) : ℂ := J0_9 v - (w2 + w3) * J1_9 v + w2 * w3 * J2_9 v
noncomputable def Q2_9 (w2 w3 v : ℂ) : ℂ := Q1_9 w2⁻¹ (w3 / w2) (v / w2)
noncomputable def Q3_9 (w2 w3 v : ℂ) : ℂ := Q2_9 w3 w2 v

/-- Exact `H_9` polynomial scaled by `280 * 9 = 2520`: `H9Poly a v = 280 * 9 * H_9(a, v)`. -/
def H9Poly (a v : ℂ) : ℂ :=
  (1260 - 2520 * v + 3150 * v ^ 2 - 2520 * v ^ 3 + 1260 * v ^ 4 - 360 * v ^ 5 + 45 * v ^ 6) +
  a * (-420 + 1260 * v - 1890 * v ^ 2 + 1680 * v ^ 3 - 900 * v ^ 4 + 270 * v ^ 5 - 35 * v ^ 6)

/-- Coefficients of `Q1_9` as a 5-variable symmetric multiaffine form in `(z_0, z_1, z_2, z_3, z_4)`. -/
def q1Coeffs9 (w2 w3 : ℂ) : ℕ → ℂ
  | 0 => 1260 - 420 * (w2 + w3) + 210 * (w2 * w3)
  | 1 => -420 + 210 * (w2 + w3) - 126 * (w2 * w3)
  | 2 => 210 - 126 * (w2 + w3) + 84 * (w2 * w3)
  | 3 => -126 + 84 * (w2 + w3) - 60 * (w2 * w3)
  | 4 => 84 - 60 * (w2 + w3) + 45 * (w2 * w3)
  | 5 => -60 + 45 * (w2 + w3) - 35 * (w2 * w3)
  | _ => 0

lemma symMultiaffine_q1Coeffs9_diag (w2 w3 v : ℂ) :
    symMultiaffine 5 (q1Coeffs9 w2 w3) (fun _ => v) = Q1_9 w2 w3 v := by
  have he : ∀ k : ℕ, elemSym 5 (fun _ : Fin 5 => v) k = (Nat.choose 5 k : ℂ) * v ^ k :=
    fun k => elemSym_const 5 v k
  unfold symMultiaffine
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, he, q1Coeffs9]
  norm_num [Nat.choose]
  unfold Q1_9 J0_9 J1_9 J2_9
  ring

/-- Splitting `elemSym 7 ![z0, z1, z2, z3, z4, a, b] k` in terms of `elemSym 5 z`. -/
lemma elemSym7_split (a b : ℂ) (z : Fin 5 → ℂ) :
    let u : Fin 7 → ℂ := ![z 0, z 1, z 2, z 3, z 4, a, b]
    elemSym 7 u 1 = elemSym 5 z 1 + (a + b) ∧
    elemSym 7 u 2 = elemSym 5 z 2 + (a + b) * elemSym 5 z 1 + a * b ∧
    elemSym 7 u 3 = elemSym 5 z 3 + (a + b) * elemSym 5 z 2 + a * b * elemSym 5 z 1 ∧
    elemSym 7 u 4 = elemSym 5 z 4 + (a + b) * elemSym 5 z 3 + a * b * elemSym 5 z 2 ∧
    elemSym 7 u 5 = elemSym 5 z 5 + (a + b) * elemSym 5 z 4 + a * b * elemSym 5 z 3 ∧
    elemSym 7 u 6 = (a + b) * elemSym 5 z 5 + a * b * elemSym 5 z 4 ∧
    elemSym 7 u 7 = a * b * elemSym 5 z 5 := by
  intro u
  have hu0 : ∀ i : Fin 5, u i.castSucc.castSucc = z i := by
    intro i; fin_cases i <;> rfl
  have h56 : elemSym 5 z 6 = 0 := elemSym_eq_zero_of_lt 5 z 6 (by omega)
  have h57 : elemSym 5 z 7 = 0 := elemSym_eq_zero_of_lt 5 z 7 (by omega)
  have h6_eq : ∀ k : ℕ, elemSym 6 (fun i : Fin 6 => u i.castSucc) k =
      if k = 0 then 1 else elemSym 5 z k + a * elemSym 5 z (k - 1) := by
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hcast : (fun i : Fin 5 => u i.castSucc.castSucc) = z := funext hu0
      have hlast : u (Fin.last 5).castSucc = a := rfl
      change elemSym 5 (fun i : Fin 5 => u i.castSucc.castSucc) (k + 1) +
        u (Fin.last 5).castSucc * elemSym 5 (fun i : Fin 5 => u i.castSucc.castSucc) k = _
      rw [hcast, hlast]
  have h7_step : ∀ k : ℕ, elemSym 7 u (k + 1) =
      elemSym 6 (fun i : Fin 6 => u i.castSucc) (k + 1) +
      b * elemSym 6 (fun i : Fin 6 => u i.castSucc) k := by
    intro k; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h7_step 0, h6_eq 1, h6_eq 0]; simp [elemSym]; ring
  · rw [h7_step 1, h6_eq 2, h6_eq 1]; simp [elemSym]; ring
  · rw [h7_step 2, h6_eq 3, h6_eq 2]; simp [elemSym]; ring
  · rw [h7_step 3, h6_eq 4, h6_eq 3]; simp [elemSym]; ring
  · rw [h7_step 4, h6_eq 5, h6_eq 4]; simp [elemSym]; ring
  · rw [h7_step 5, h6_eq 6, h6_eq 5]; simp [h56]; ring
  · rw [h7_step 6, h6_eq 7, h6_eq 6]; simp [h56, h57]; ring

lemma quotient0_eq_symMultiaffine9 (w2 w3 : ℂ) (z : Fin 5 → ℂ) :
    let w : Fin 8 → ℂ := ![1, w2, w3, z 0, z 1, z 2, z 3, z 4]
    (280 : ℂ) * 9 * dualSmaleQuotient 9 w 0 = symMultiaffine 5 (q1Coeffs9 w2 w3) z := by
  intro w
  let u : Fin 7 → ℂ := ![z 0, z 1, z 2, z 3, z 4, w2, w3]
  have hq : dualSmaleQuotient 9 w 0 = P1Form 9 u := by
    let w' : Fin 8 → ℂ := fun i => if h : (i : ℕ) < 7 then u ⟨i, h⟩ else 1
    have hP1 := dualSmaleQuotient_at_one 9 (by omega) w' rfl
    have hperm_eq : dualSmaleQuotient 9 w 0 = dualSmaleQuotient 9 w' (Fin.last 7) := by
      let f : Fin 8 → Fin 8 := ![3, 4, 5, 6, 7, 1, 2, 0]
      let g : Fin 8 → Fin 8 := ![7, 5, 6, 0, 1, 2, 3, 4]
      let σ : Equiv.Perm (Fin 8) :=
        { toFun := f, invFun := g,
          left_inv := by intro i; fin_cases i <;> rfl,
          right_inv := by intro i; fin_cases i <;> rfl }
      have hcomp : w ∘ σ = w' := by ext i; fin_cases i <;> rfl
      have h0 : σ (Fin.last 7) = 0 := rfl
      rw [← h0, ← dualSmaleQuotient_perm (n := 9) w σ (Fin.last 7), hcomp]
    rw [hperm_eq]
    have hu_eq : (fun i : Fin (9 - 2) => w' ⟨i.1, by omega⟩) = u := by
      ext i; simp [w']
    simpa [hu_eq] using hP1
  rw [hq, exact_p1_deg9_integer_identity u]
  rcases elemSym7_split w2 w3 z with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [h1, h2, h3, h4, h5, h6, h7]
  unfold symMultiaffine
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, q1Coeffs9]
  have he0 : elemSym 5 z 0 = 1 := rfl
  rw [he0]
  ring

noncomputable def q2Coeffs9 (w2 w3 : ℂ) (k : ℕ) : ℂ :=
  q1Coeffs9 w2⁻¹ (w3 / w2) k * (w2⁻¹) ^ k

lemma symMultiaffine_q2Coeffs9_diag (w2 w3 v : ℂ) :
    symMultiaffine 5 (q2Coeffs9 w2 w3) (fun _ => v) = Q2_9 w2 w3 v := by
  unfold Q2_9
  rw [← symMultiaffine_q1Coeffs9_diag]
  unfold symMultiaffine q2Coeffs9
  apply Finset.sum_congr rfl
  intro k _
  have hsc : elemSym 5 (fun _ : Fin 5 => v / w2) k = (w2⁻¹) ^ k * elemSym 5 (fun _ : Fin 5 => v) k := by
    rw [elemSym_const, elemSym_const, div_eq_mul_inv, mul_pow]; ring
  rw [hsc]; ring

lemma elemSym_scale_c : ∀ (n : ℕ) (v : Fin n → ℂ) (s : ℂ) (k : ℕ),
    elemSym n (fun i => s * v i) k = s ^ k * elemSym n v k := by
  intro n
  induction n with
  | zero => intro v s k; cases k <;> simp [elemSym]
  | succ n ih =>
    intro v s k
    cases k with
    | zero => simp [elemSym]
    | succ k => simp only [elemSym, ih]; ring

lemma quotient1_eq_symMultiaffine9 {w2 : ℂ} (hw2 : w2 ≠ 0) (w3 : ℂ) (z : Fin 5 → ℂ) :
    let w : Fin 8 → ℂ := ![1, w2, w3, z 0, z 1, z 2, z 3, z 4]
    (280 : ℂ) * 9 * dualSmaleQuotient 9 w 1 = symMultiaffine 5 (q2Coeffs9 w2 w3) z := by
  intro w
  let w_div : Fin 8 → ℂ := ![1, w2⁻¹, w3 / w2, z 0 / w2, z 1 / w2, z 2 / w2, z 3 / w2, z 4 / w2]
  have hq : dualSmaleQuotient 9 w 1 = dualSmaleQuotient 9 w_div 0 := by
    rw [← dualSmaleQuotient_scale (n := 9) w hw2 1]
    let σ : Equiv.Perm (Fin 8) := Equiv.swap 0 1
    have hcomp : (fun k => w k / w2) ∘ σ = w_div := by
      ext i
      fin_cases i <;>
        (dsimp only [Function.comp_apply, σ];
         try rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
         simp [w, w_div, div_self hw2, one_div])
    have h0 : σ 0 = 1 := by decide
    rw [← h0, ← dualSmaleQuotient_perm (n := 9) (fun k => w k / w2) σ 0, hcomp]
  rw [hq]
  have h0 := quotient0_eq_symMultiaffine9 w2⁻¹ (w3 / w2) (fun i => z i / w2)
  change (280 : ℂ) * 9 * dualSmaleQuotient 9 w_div 0 = _ at h0
  rw [h0]
  unfold symMultiaffine q2Coeffs9
  apply Finset.sum_congr rfl
  intro k _
  have hfun : (fun i : Fin 5 => z i / w2) = (fun i => w2⁻¹ * z i) := by
    ext i; rw [div_eq_mul_inv, mul_comm]
  rw [hfun, elemSym_scale_c]
  ring

lemma quotient2_eq_symMultiaffine9 (w2 : ℂ) {w3 : ℂ} (hw3 : w3 ≠ 0) (z : Fin 5 → ℂ) :
    let w : Fin 8 → ℂ := ![1, w2, w3, z 0, z 1, z 2, z 3, z 4]
    (280 : ℂ) * 9 * dualSmaleQuotient 9 w 2 = symMultiaffine 5 (q2Coeffs9 w3 w2) z := by
  intro w
  let w_sw : Fin 8 → ℂ := ![1, w3, w2, z 0, z 1, z 2, z 3, z 4]
  have hq : dualSmaleQuotient 9 w 2 = dualSmaleQuotient 9 w_sw 1 := by
    let σ : Equiv.Perm (Fin 8) := Equiv.swap 1 2
    have hcomp : w ∘ σ = w_sw := by ext i; fin_cases i <;> rfl
    have h1 : σ 1 = 2 := by decide
    rw [← h1, ← dualSmaleQuotient_perm (n := 9) w σ 1, hcomp]
  rw [hq]
  exact quotient1_eq_symMultiaffine9 hw3 w2 z

/-- **MAIN TWO-VARIABLE GWS COLLAPSE THEOREM (Degree `n = 9`)**:
    For ANY `w = ![1, w2, w3, z0, z1, z2, z3, z4]` with `w2 ≠ 0`, `w3 ≠ 0`, `‖z_i‖ ≤ R` (`R > 0`),
    and ANY complex weights `α1, α2, α3 : ℂ`, there exists `v` with `‖v‖ ≤ R` such that:
      `α1*(280*9*q0) + α2*(280*9*q1) + α3*(280*9*q2) = α1*Q1_9 + α2*Q2_9 + α3*Q3_9`. -/
theorem two_var_gws_combo_collapse {w2 w3 : ℂ} (hw2 : w2 ≠ 0) (hw3 : w3 ≠ 0)
    (z : Fin 5 → ℂ) {R : ℝ} (hR : 0 < R) (hz : ∀ i, ‖z i‖ ≤ R) (α1 α2 α3 : ℂ) :
    let w : Fin 8 → ℂ := ![1, w2, w3, z 0, z 1, z 2, z 3, z 4]
    ∃ v : ℂ, ‖v‖ ≤ R ∧
      α1 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 0) +
      α2 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 1) +
      α3 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 2) =
      α1 * Q1_9 w2 w3 v + α2 * Q2_9 w2 w3 v + α3 * Q3_9 w2 w3 v := by
  intro w
  rw [quotient0_eq_symMultiaffine9 w2 w3 z,
      quotient1_eq_symMultiaffine9 hw2 w3 z,
      quotient2_eq_symMultiaffine9 w2 hw3 z]
  let c : ℕ → ℂ := fun k => α1 * q1Coeffs9 w2 w3 k + α2 * q2Coeffs9 w2 w3 k + α3 * q2Coeffs9 w3 w2 k
  have hlin : ∀ u : Fin 5 → ℂ,
      α1 * symMultiaffine 5 (q1Coeffs9 w2 w3) u +
      α2 * symMultiaffine 5 (q2Coeffs9 w2 w3) u +
      α3 * symMultiaffine 5 (q2Coeffs9 w3 w2) u = symMultiaffine 5 c u := by
    intro u
    unfold symMultiaffine
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _; dsimp only [c]; ring
  rw [hlin z]
  rcases grace_walsh_szego_disk (m := 5) (by omega) hR c z hz with ⟨v, hvR, heq⟩
  refine ⟨v, hvR, ?_⟩
  rw [heq, ← hlin (fun _ => v), symMultiaffine_q1Coeffs9_diag,
      symMultiaffine_q2Coeffs9_diag, symMultiaffine_q2Coeffs9_diag]
  rfl

/-- **Two-Variable GWS Exceeds-One Criterion (Degree `n = 9`)**. -/
theorem two_var_gws_exceeds_one {w2 w3 : ℂ} (hw2 : w2 ≠ 0) (hw3 : w3 ≠ 0)
    (z : Fin 5 → ℂ) {R : ℝ} (hR : 0 < R) (hz : ∀ i, ‖z i‖ ≤ R) (α1 α2 α3 : ℂ)
    (hbound : ∀ v : ℂ, ‖v‖ ≤ R →
      280 * (‖α1‖ + ‖α2‖ + ‖α3‖) < ‖α1 * Q1_9 w2 w3 v + α2 * Q2_9 w2 w3 v + α3 * Q3_9 w2 w3 v‖) :
    let w : Fin 8 → ℂ := ![1, w2, w3, z 0, z 1, z 2, z 3, z 4]
    ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 w j‖ := by
  intro w
  rcases two_var_gws_combo_collapse hw2 hw3 z hR hz α1 α2 α3 with ⟨v, hvR, heq⟩
  have hgt := hbound v hvR
  rw [← heq] at hgt
  by_contra hle
  push Not at hle
  have h0 : ‖(9 : ℂ) * dualSmaleQuotient 9 w 0‖ ≤ 1 := hle 0
  have h1 : ‖(9 : ℂ) * dualSmaleQuotient 9 w 1‖ ≤ 1 := hle 1
  have h2 : ‖(9 : ℂ) * dualSmaleQuotient 9 w 2‖ ≤ 1 := hle 2
  have htri :
      ‖α1 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 0) +
       α2 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 1) +
       α3 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 2)‖ ≤
      280 * (‖α1‖ + ‖α2‖ + ‖α3‖) := by
    have ht1 := norm_add_le
      (α1 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 0) + α2 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 1))
      (α3 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 2))
    have ht2 := norm_add_le
      (α1 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 0))
      (α2 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 1))
    have hn0 : ‖α1 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 0)‖ ≤ 280 * ‖α1‖ := by
      rw [show α1 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 0) =
          (280 : ℂ) * α1 * ((9 : ℂ) * dualSmaleQuotient 9 w 0) by ring,
          norm_mul, norm_mul, show ‖(280 : ℂ)‖ = 280 by norm_num]
      nlinarith [norm_nonneg α1]
    have hn1 : ‖α2 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 1)‖ ≤ 280 * ‖α2‖ := by
      rw [show α2 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 1) =
          (280 : ℂ) * α2 * ((9 : ℂ) * dualSmaleQuotient 9 w 1) by ring,
          norm_mul, norm_mul, show ‖(280 : ℂ)‖ = 280 by norm_num]
      nlinarith [norm_nonneg α2]
    have hn2 : ‖α3 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 2)‖ ≤ 280 * ‖α3‖ := by
      rw [show α3 * ((280 : ℂ) * 9 * dualSmaleQuotient 9 w 2) =
          (280 : ℂ) * α3 * ((9 : ℂ) * dualSmaleQuotient 9 w 2) by ring,
          norm_mul, norm_mul, show ‖(280 : ℂ)‖ = 280 by norm_num]
      nlinarith [norm_nonneg α3]
    linarith
  linarith

/-- **Pure-`Q_3` Unit-Disk GWS Exceeds-One Criterion (Degree `n = 9`)**:
    Under `‖z_i‖ ≤ ‖w_3‖` (`w_3 ≠ 0`), dividing by `w_3` gives `u_i = z_i / w_3 ∈ D(0, 1)`.
    Since `280 * 9 * dualSmaleQuotient 9 w 2` collapses on `D(0, 1)` to
    `Q1_9 w3⁻¹ (w2 / w3) u` (only QUADRATIC in `w_3⁻¹`!), bounding it above `280`
    on `‖u‖ ≤ 1` directly yields `1 < ‖9 * dualSmaleQuotient 9 w 2‖`! -/
theorem two_var_q3_pure_exceeds_one {w2 w3 : ℂ} (hw3 : w3 ≠ 0)
    (z : Fin 5 → ℂ) (hz : ∀ i, ‖z i‖ ≤ ‖w3‖)
    (hbound : ∀ u : ℂ, ‖u‖ ≤ 1 → (280 : ℝ) < ‖Q1_9 w3⁻¹ (w2 / w3) u‖) :
    let w : Fin 8 → ℂ := ![1, w2, w3, z 0, z 1, z 2, z 3, z 4]
    ∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 w j‖ := by
  intro w
  let u_vec : Fin 5 → ℂ := fun i => z i / w3
  have hu_le : ∀ i : Fin 5, ‖u_vec i‖ ≤ 1 := by
    intro i; dsimp only [u_vec]; rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hw3)).mpr (hz i)
  have hq2 : (280 : ℂ) * 9 * dualSmaleQuotient 9 w 2 =
      symMultiaffine 5 (q1Coeffs9 w3⁻¹ (w2 / w3)) u_vec := by
    rw [quotient2_eq_symMultiaffine9 w2 hw3 z]
    unfold symMultiaffine q2Coeffs9
    apply Finset.sum_congr rfl; intro k _
    have hfun : u_vec = fun i => w3⁻¹ * z i := by
      ext i; dsimp only [u_vec]; rw [div_eq_mul_inv, mul_comm]
    rw [hfun, elemSym_scale_c]; ring
  rcases grace_walsh_szego_disk (m := 5) (by omega) zero_lt_one (q1Coeffs9 w3⁻¹ (w2 / w3)) u_vec hu_le with
    ⟨u, hu1, heq⟩
  rw [symMultiaffine_q1Coeffs9_diag] at heq
  have hgt := hbound u hu1
  rw [← heq, ← hq2] at hgt
  refine ⟨2, ?_⟩
  rw [show (280 : ℂ) * 9 * dualSmaleQuotient 9 w 2 =
      (280 : ℂ) * ((9 : ℂ) * dualSmaleQuotient 9 w 2) by ring,
      norm_mul, show ‖(280 : ℂ)‖ = 280 by norm_num] at hgt
  linarith

/-- **Exact `1/w` Taylor Decomposition**. -/
theorem inv_taylor_decomp {w c : ℂ} (hw : w ≠ 0) (hc : c ≠ 0) :
    w⁻¹ - c⁻¹ = -(w - c) * c⁻¹ ^ 2 + (w - c) ^ 2 * (c⁻¹ ^ 2 * w⁻¹) := by
  field_simp [hw, hc]; ring

/-- **Exact Degree-7 Polynomial Taylor Expansion Identity** (for `buildP2_9` soundness!). -/
theorem poly7_taylor_shift (a0 a1 a2 a3 a4 a5 a6 a7 z0 dz : ℂ) :
    let t0 := a0 + a1 * z0 + a2 * z0 ^ 2 + a3 * z0 ^ 3 + a4 * z0 ^ 4 + a5 * z0 ^ 5 + a6 * z0 ^ 6 + a7 * z0 ^ 7
    let t1 := a1 + 2 * a2 * z0 + 3 * a3 * z0 ^ 2 + 4 * a4 * z0 ^ 3 + 5 * a5 * z0 ^ 4 + 6 * a6 * z0 ^ 5 + 7 * a7 * z0 ^ 6
    let t2 := a2 + 3 * a3 * z0 + 6 * a4 * z0 ^ 2 + 10 * a5 * z0 ^ 3 + 15 * a6 * z0 ^ 4 + 21 * a7 * z0 ^ 5
    let t3 := a3 + 4 * a4 * z0 + 10 * a5 * z0 ^ 2 + 20 * a6 * z0 ^ 3 + 35 * a7 * z0 ^ 4
    let t4 := a4 + 5 * a5 * z0 + 15 * a6 * z0 ^ 2 + 35 * a7 * z0 ^ 3
    let t5 := a5 + 6 * a6 * z0 + 21 * a7 * z0 ^ 2
    let t6 := a6 + 7 * a7 * z0
    let t7 := a7
    a0 + a1 * (z0 + dz) + a2 * (z0 + dz) ^ 2 + a3 * (z0 + dz) ^ 3 +
      a4 * (z0 + dz) ^ 4 + a5 * (z0 + dz) ^ 5 + a6 * (z0 + dz) ^ 6 + a7 * (z0 + dz) ^ 7 =
    t0 + t1 * dz + t2 * dz ^ 2 + t3 * dz ^ 3 + t4 * dz ^ 4 + t5 * dz ^ 5 + t6 * dz ^ 6 + t7 * dz ^ 7 := by
  ring

end DualSmale
