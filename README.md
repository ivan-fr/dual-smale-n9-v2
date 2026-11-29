# Dual Smale Mean Value Conjecture for Degree $n = 9$ — 100% Pure Lean 4 Kernel Proof

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24646133.svg)](https://doi.org/10.5281/zenodo.24646133)

**Author:** Ivan Besevic (ESIEE-IT, France) — `ivan.besevic@edu.esiee-it.fr` — ORCID [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465)

**Zenodo Preprint & Archive:** [https://zenodo.org/records/24646133](https://zenodo.org/records/24646133) (DOI: `10.5281/zenodo.24646133`, Concept DOI: `10.5281/zenodo.24646132`)

Complete, unconditional, **100% pure Lean 4.36.0 kernel proof** of the **Dual Smale Mean Value Conjecture** for all complex polynomials `P : ℂ[X]` of degree $n = 9$, together with strict uniqueness of the extremal family $P_9(z) = \frac{1 - (1 - c z)^9}{9 c}$ — including the general all-degree ($n \ge 2$) Fundamental Theorem of Algebra factorization bridge `DualSmale.exists_invCrits_representation` (`DualSmale9/PolynomialBridge.lean`):

```lean
-- End-to-end literal Polynomial ℂ theorem (DualSmale9/PolynomialBridge.lean)
theorem DualSmale.dual_smale_degree_9_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 9) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 9 ≤ ‖P.eval ζ / ζ‖

-- Strict dichotomy with unique extremal characterization
theorem DualSmale.dual_smale_degree_9_polynomial_strict (P : ℂ[X])
    (hdeg : P.natDegree = 9) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    (∃ ζ : ℂ, ζ ≠ 0 ∧ (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 9 < ‖P.eval ζ / ζ‖) ∨
    (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 9) / (9 * c))

-- Underlying inverse-critical-point theorem (DualSmale9/DualSmaleNineComplete.lean)
theorem DualSmale.dual_smale_degree_9_complete (w : Fin 8 → ℂ) (hw : ∀ j, w j ≠ 0) :
    (∃ j : Fin 8, 1 < ‖(9 : ℂ) * dualSmaleQuotient 9 w j‖) ∨
    (∀ j : Fin 8, w j = w 0)
```

- **ZERO external Rust/C/Python verifiers** in the trusted computing base
- **ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`** (`Lean.ofReduceBool`)
- **Strictly standard axioms:** `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`)

> This repository is **Version 2** (100% pure Lean 4 kernel verification). The earlier Version 1 hybrid Lean 4 + outward-rounded Rust proof remains preserved separately in `dual-smale-n9`.

## Key Mathematical Breakthroughs (14D → 4D, 1,072× Smaller Certificate)

| Metric | Version 1 (Hybrid Lean + Rust) | Version 2 (100% Pure Lean 4) |
|---|---|---|
| Trusted Computing Base | Lean 4 kernel + 1,927-line Rust binary | **Lean 4.36.0 kernel only** |
| Global Search Dimension | 14 real dims ($w_1,\dots,w_7 \in \overline{\mathbb{D}}^7$) | **4 real dims** ($(w_2, w_3) \in C_+^{(9)} \times C_\pm^{(9)}$) |
| Origin Singularity Barrier | 2-Block Inversion GWS | **Stage 1d cut $\|w_3\| \le 161/200$ (26 leaves)** |
| Arithmetic & Circle Engine | IEEE-754 `f64` outward + trig | **Exact native `Int`/`Nat` ($S = 2^{20}$), adaptive stereographic bisection (zero trig, zero grid tables)** |
| Stage 0 Analytic Ball | $\max(\|a-1\|, \|v-1\|) \le 1/100$ | **$\|a-1\| \le 1/30,\; \|v-1\| \le 1/5$ (2 leaves)** |
| Total Certificate Leaves | 107,256,687 nodes | **100,006 exact-`Int` leaves (1,072× reduction)** |
| Proof Engine | 2,000 lines (28 theorems) | **9,601 lines + 520 zero-Mathlib cert modules** |
| Axioms | `[propext, Classical.choice, Quot.sound]` | **`[propext, Classical.choice, Quot.sound]`** |

1. **Hybrid Two-Variable Simultaneous Grace–Walsh–Szegő Collapse (`DualSmale9/TwoVarGWS.lean`)**: Fixing the three largest-reciprocal critical points $(1, w_2, w_3)$ and collapsing the remaining five variables $(z_0,\dots,z_4)$ simultaneously into a single degree-5 polynomial via either (a) complex linear combinations $\alpha_1 Q_1 + \alpha_2 Q_2 + \alpha_3 Q_3$ on $\overline{D}(0, |w_3|)$, or (b) the exact **pure-$Q_3$ unit-disk rescaling** $u_i = z_i / w_3 \in \overline{\mathbb{D}}$ (which is only quadratic in $w_3^{-1}$ and closes 16,780 leaves directly).
2. **Stage 1d Inner-Radius Cut (`DualSmale9/CertSoundness.lean`, `DualSmale9/Stage1Certs.lean`)**: Whenever $|w_3| \le 161/200$, 6-variable GWS on $\overline{D}(0, 161/200)$ certifies $|H_9(w_2, \frac{161}{200} u)| > 280$ uniformly over the entire upper unit disk in just 26 leaves, bypassing the $H_9(0, v) = G_8(v)$ singularity without needing inversion-GWS.
3. **Expanded Stage 0 Analytic Ball + 2-Leaf Homotopy Closure (`DualSmale9/Stage0Expanded.lean`)**: Proves $9|H_9(a, v)| > 1$ analytically on $|a-1| \le 1/30, |v-1| \le 1/5$ and closes the entire neighborhood $|a-1| \le 1/30, |v| \le 1$ in 2 leaves via affine homotopy and the strict Maximum Modulus Principle.
4. **Adaptive Zero-Trigonometry Stereographic Unit-Circle Bisector & Schur–Cohn Engine (`DualSmale9/PureKernel.lean`, `DualSmale9/SchurCohn.lean`, `DualSmale9/CertEngine.lean`)**: Exact rational Pythagorean points $u = \pm((q^2 - p^2) \pm 2ipq)/(q^2 + p^2)$ with zero precomputed grid tables, fused 3-polynomial + derivative evaluation, curvature-aware tangent bounds, and exact integer Schur–Cohn zero-freeness up to degree 7.

## Pure-Kernel Certificate Breakdown

| Stage | Certified Region | Leaves | Pure-$Q_3$ | Shards | Lean 4 Module(s) |
|---|---|---:|---:|---:|---|
| 0 | $\|a-1\| \le 1/30,\; \|v\| \le 1$ | 2 | — | — | `Stage0Expanded`, `Stage1Certs` |
| 1b | $\|w_k\| \le 167/200$ | 1 | — | — | `Stage1Certs` (`stage1b_cert`) |
| 1d | $\|w_2\| \le 161/200,\; w_1 \in \overline{\mathbb{D}}_+$ | 26 | — | — | `Stage1Certs` (`stage1d_cert`) |
| DC | $w_0 = w_1 = 1,\; \|w_2 - 1\| > 1/30$ | 90 | — | — | `Stage1Certs` (`doubleCrit_cert`) |
| 1c | $w_1 \in \overline{\mathbb{D}}_+ \setminus C_+^{(9)},\; \|w_1\| > 161/200$ | 102 | — | — | `Stage1Certs` (`stage1c_cert`) |
| 2 | $(w_1, w_2) \in C_+^{(9)} \times C_-^{(9)}$ | 20,782 | 1,406 | 120 | `Stage2Cert` (`S2_0`..`S2_119`) |
| 3 | $(w_1, w_2) \in C_+^{(9)} \times C_+^{(9)}$ | 79,003 | 15,374 | 399 | `Stage3Cert` (`S3_0`..`S3_398`) |
| **Total** | **All of $(\mathbb{C} \setminus \{0\})^8$** | **100,006** | **16,780** | **519** | **`DualSmaleNineComplete` (100% PASS)** |

## Reproducing the Pure Lean 4 Verification

All 520 certificate modules (`Stage1Certs` + 519 balanced shards) import only `DualSmale9.PureKernel` (**zero Mathlib dependency**, pure Lean `Init`), so each worker uses ~50 MB RAM and Lake verifies all 100,006 exact-`Int` leaves in parallel directly inside the Lean 4.36.0 C++ kernel (`by decide +kernel`, measured total build time **3h 30m** wall-clock at 801% CPU on a 10-core Apple M5).

```bash
cd lean
lake exe cache get
lake build DualSmale9
lake env lean check_axioms.lean
```

Verified output of `lake env lean check_axioms.lean`:
```text
'DualSmale.exists_invCrits_representation' depends on axioms: [propext, Classical.choice, Quot.sound]
'DualSmale.dual_smale_degree_9_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'DualSmale.dual_smale_degree_9_polynomial_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'DualSmale.dual_smale_degree_9_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'DualSmale.stage0Box_cert' depends on axioms: [propext]
'DualSmale.stage0A1_cert' depends on axioms: [propext]
'DualSmale.stage1b_cert' depends on axioms: [propext]
'DualSmale.stage1d_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'DualSmale.doubleCrit_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'DualSmale.stage1c_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'DualSmale.stage2_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'DualSmale.stage3_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No Rust compiler, Python interpreter, or external binary is required to verify the proof — `scripts/gen_n9_certs/` is included solely for transparency showing how the exact-integer certificate ASTs were discovered.

## Paper

- **Version 2 (Pure Lean 4):** [`paper/Dual_Smale_Degree_Nine_v2.pdf`](paper/Dual_Smale_Degree_Nine_v2.pdf) ([LaTeX source](paper/Dual_Smale_Degree_Nine_v2.tex))

## License

MIT License.
