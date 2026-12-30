/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi.BareDiracLogAsymptotic

/-!
# Carleman-Renormalized Continuum Massive Dirac Determinant (`det_2`) on `T²(L₁, L₂)`

Constructs the continuum Carleman-regularized massive 2D Dirac determinant
`Z^{ren}(m) = ∏'_{k ∈ ℤ²} (1 + m² / λ_k) exp(-m² / λ_k)` on the antiperiodic torus
`T²(L₁, L₂)` for ALL `m ∈ ℝ` (with zero small-mass restriction):

1. **Global existence, positivity & infinite product (`carlemanLogDet`, `carlemanDet`,
   `summable_carlemanLogTerm`, `carlemanDet_pos`, `hasProd_carlemanFactor`):**
   proves `0 < Z^{ren}(m) ≤ 1`, `Z^{ren}(0) = 1`, `Z^{ren}(-m) = Z^{ren}(m)`, and the exact
   infinite product identity `HasProd (carlemanFactor L₁ L₂ apTwist m) (carlemanDet L₁ L₂ m)`.
2. **Uniform convergence on compact sets of `m ∈ ℝ` at rate `O(1 / N²)`
   (`abs_carlemanLogDetCutoff_sub_le`, `abs_carlemanDetCutoff_sub_le`,
   `tendstoUniformlyOn_carlemanDetCutoff`):** explicit quantitative `O(M⁴ / N²)` error bound on
   `[-M, M]`.
3. **Exact Coleman mass-derivative / renormalized chiral-condensate identity
   (`chiralCondensateTerm`, `hasDerivAt_carlemanLogDet`, `hasDerivAt_carlemanDet`,
   `chiralCondensate_neg_of_pos`):** proves for every `m ∈ ℝ` that
   `∂_m log Z^{ren}(m) = ∑'_{k ∈ ℤ²} (2 m / (λ_k + m²) - 2 m / λ_k)` (absolutely convergent `O(|k|⁻⁴)`).
4. **Exact modular `S`-invariance (`carlemanLogDet_modular_S`, `carlemanDet_modular_S`,
   `bareDetCutoff_modular_S`, `carlemanDetCutoff_modular_S`):** invariance under `L₁ ↔ L₂`.
5. **Counterterm-renormalized fermionic Fredholm continuum limit
   (`renormalizedFermionicFredholmCutoff_eq_carlemanDetCutoff`,
   `tendstoUniformlyOn_renormalizedFermionicFredholm`):** combines the position-space Szegő
   Fredholm expansion with the exact `n = 1` counterterm subtraction to converge uniformly on
   compacts of `m ∈ ℝ` at rate `O(1 / N²)` to `carlemanDet L₁ L₂ m > 0`.

## Scope Honesty
The continuum limit constructed here is the Carleman-renormalized **fermionic** massive Dirac
determinant on `T²(L₁, L₂)` with antiperiodic spin structure `ν = (1/2, 1/2)`. On `T²`,
matching the bosonic `β² = 4π` Gaussian neutral gas requires averaging over flat boundary twists
weighted by `|ϑ₁/η|²` (not formalized here), and boson vs. fermion momentum cutoffs differ by
a finite renormalization factor `exp(c m²)`. No continuum non-Gaussian Radon probability measure
on distributions `𝒮'(T²)` is constructed in this module.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi

open scoped Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-! ### 1. Continuum Carleman Log-Determinant, Positivity & Infinite Product -/

/-- Continuum Carleman (`det_2`) log-determinant on the antiperiodic torus `T²(L₁, L₂)`:
`log Z^{ren}(m) = ∑'_{k ∈ ℤ²} (log(1 + m² / λ_k) - m² / λ_k)`. -/
def carlemanLogDet (L₁ L₂ m : ℝ) : ℝ :=
  ∑' k : ℤ × ℤ, carlemanLogTerm L₁ L₂ apTwist m k

/-- Continuum Carleman-renormalized massive Dirac partition function on `T²(L₁, L₂)`:
`Z^{ren}(m) = exp(∑'_{k ∈ ℤ²} (log(1 + m² / λ_k) - m² / λ_k))`. -/
def carlemanDet (L₁ L₂ m : ℝ) : ℝ :=
  Real.exp (carlemanLogDet L₁ L₂ m)

theorem carlemanLogTerm_nonpos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (m : ℝ) (k : ℤ × ℤ) :
    carlemanLogTerm L₁ L₂ apTwist m k ≤ 0 :=
  (log_one_add_sub_bounds (div_nonneg (sq_nonneg m) (apLapEig_pos hL₁ hL₂ k).le)).2

theorem abs_carlemanLogTerm_le {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (m : ℝ) (k : ℤ × ℤ) :
    |carlemanLogTerm L₁ L₂ apTwist m k| ≤ (m ^ 4 / 2) * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := by
  have hu : 0 ≤ m ^ 2 / apLapEig L₁ L₂ k := div_nonneg (sq_nonneg m) (apLapEig_pos hL₁ hL₂ k).le
  have hb := log_one_add_sub_bounds hu
  change |Real.log (1 + m ^ 2 / apLapEig L₁ L₂ k) - m ^ 2 / apLapEig L₁ L₂ k| ≤ _
  rw [abs_of_nonpos hb.2]
  have hsq : (m ^ 2 / apLapEig L₁ L₂ k) ^ 2 / 2 = (m ^ 4 / 2) * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_pow]; ring
  linarith

/-- Global absolute summability of `carlemanLogTerm` on `ℤ × ℤ` for ALL `m ∈ ℝ`. -/
theorem summable_carlemanLogTerm {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (m : ℝ) :
    Summable (fun k : ℤ × ℤ => carlemanLogTerm L₁ L₂ apTwist m k) :=
  Summable.of_norm_bounded (g := fun k => (m ^ 4 / 2) * (apLapEig L₁ L₂ k)⁻¹ ^ 2)
    ((summable_apLapEig_inv_sq hL₁ hL₂).mul_left (m ^ 4 / 2))
    (fun k => by simpa [Real.norm_eq_abs] using abs_carlemanLogTerm_le hL₁ hL₂ m k)

theorem carlemanLogDet_nonpos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (m : ℝ) :
    carlemanLogDet L₁ L₂ m ≤ 0 := by
  unfold carlemanLogDet
  have hnn : 0 ≤ ∑' k : ℤ × ℤ, -carlemanLogTerm L₁ L₂ apTwist m k :=
    tsum_nonneg fun k => neg_nonneg.mpr (carlemanLogTerm_nonpos hL₁ hL₂ m k)
  rw [tsum_neg] at hnn
  linarith

theorem carlemanDet_pos (L₁ L₂ m : ℝ) : 0 < carlemanDet L₁ L₂ m :=
  Real.exp_pos _

theorem carlemanDet_le_one {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (m : ℝ) :
    carlemanDet L₁ L₂ m ≤ 1 :=
  Real.exp_le_one_iff.mpr (carlemanLogDet_nonpos hL₁ hL₂ m)

theorem carlemanDet_zero (L₁ L₂ : ℝ) : carlemanDet L₁ L₂ 0 = 1 := by
  unfold carlemanDet carlemanLogDet carlemanLogTerm
  simp

theorem carlemanLogDet_neg (L₁ L₂ m : ℝ) : carlemanLogDet L₁ L₂ (-m) = carlemanLogDet L₁ L₂ m := by
  unfold carlemanLogDet carlemanLogTerm
  simp

theorem carlemanDet_neg (L₁ L₂ m : ℝ) : carlemanDet L₁ L₂ (-m) = carlemanDet L₁ L₂ m := by
  unfold carlemanDet
  rw [carlemanLogDet_neg]

/-- **Exact Infinite Product Identity (`HasProd`) for ALL `m ∈ ℝ`:**
`∏'_{k ∈ ℤ²} (1 + m² / λ_k) exp(-m² / λ_k) = carlemanDet L₁ L₂ m`. -/
theorem hasProd_carlemanFactor {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (m : ℝ) :
    HasProd (carlemanFactor L₁ L₂ apTwist m) (carlemanDet L₁ L₂ m) := by
  rw [HasProd]
  have hsum := (summable_carlemanLogTerm hL₁ hL₂ m).hasSum
  have hexp : Tendsto (fun s : Finset (ℤ × ℤ) => Real.exp (∑ k ∈ s, carlemanLogTerm L₁ L₂ apTwist m k))
      atTop (nhds (carlemanDet L₁ L₂ m)) :=
    (Real.continuous_exp.continuousAt.tendsto).comp hsum
  refine hexp.congr fun s => ?_
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun k _ => (carlemanFactor_eq_exp_carlemanLogTerm (apLapEig_pos hL₁ hL₂ k) m).symm

/-! ### 2. Quantitative `O(1 / N²)` Bounds & Uniform Convergence on Compact Sets of `m ∈ ℝ` -/

private lemma abs_exp_sub_exp_le_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have hordered : ∀ {x y : ℝ}, x ≤ y → y ≤ 0 → Real.exp y - Real.exp x ≤ y - x := fun {x y} hxy hy => by
    have hexp_le : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy
    have hdiff : 1 - Real.exp (x - y) ≤ y - x := by linarith [Real.add_one_le_exp (x - y)]
    have hnn : 0 ≤ 1 - Real.exp (x - y) := by
      have : Real.exp (x - y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hfac : Real.exp y - Real.exp x = Real.exp y * (1 - Real.exp (x - y)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show y + (x - y) = x by ring]
    rw [hfac]
    calc Real.exp y * (1 - Real.exp (x - y))
        ≤ 1 * (1 - Real.exp (x - y)) := mul_le_mul_of_nonneg_right hexp_le hnn
      _ = 1 - Real.exp (x - y) := one_mul _
      _ ≤ y - x := hdiff
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hordered hab hb
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hordered hba ha

/-- Quantitative `O(M⁴ / N²)` error bound for the Carleman log-determinant cutoff on `|m| ≤ M`. -/
theorem abs_carlemanLogDetCutoff_sub_le {L₁ L₂ M : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (_hM : 0 ≤ M) {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : |m| ≤ M) :
    |∑ k ∈ box2D N, carlemanLogTerm L₁ L₂ apTwist m k - carlemanLogDet L₁ L₂ m| ≤
      (M ^ 4 / 2) * (apTailConst L₁ L₂ / (N : ℝ) ^ 2) := by
  have hsum := summable_carlemanLogTerm hL₁ hL₂ m
  have hsplit := hsum.sum_add_tsum_compl (s := box2D N)
  have hsub : (∑ k ∈ box2D N, carlemanLogTerm L₁ L₂ apTwist m k) - carlemanLogDet L₁ L₂ m =
      -(∑' k : {k : ℤ × ℤ // k ∉ box2D N}, carlemanLogTerm L₁ L₂ apTwist m k.1) := by
    unfold carlemanLogDet
    have hcoe : (∑' k : ↑(box2D N : Set (ℤ × ℤ))ᶜ, carlemanLogTerm L₁ L₂ apTwist m k.1) =
        ∑' k : {k : ℤ × ℤ // k ∉ box2D N}, carlemanLogTerm L₁ L₂ apTwist m k.1 := rfl
    linarith
  rw [hsub, abs_neg]
  have hnorm_sum : Summable (fun k : {k : ℤ × ℤ // k ∉ box2D N} =>
      |carlemanLogTerm L₁ L₂ apTwist m k.1|) :=
    (hsum.abs).subtype _
  have htail_sum : Summable (fun k : {k : ℤ × ℤ // k ∉ box2D N} =>
      (M ^ 4 / 2) * (apLapEig L₁ L₂ k.1)⁻¹ ^ 2) :=
    ((summable_apLapEig_inv_sq hL₁ hL₂).mul_left (M ^ 4 / 2)).subtype _
  have hm4 : m ^ 4 ≤ M ^ 4 := by
    have h1 : |m| ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (abs_nonneg m) hm 4
    rwa [show |m| ^ 4 = m ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at h1
  have habs_tsum : |∑' k : {k : ℤ × ℤ // k ∉ box2D N}, carlemanLogTerm L₁ L₂ apTwist m k.1| ≤
      ∑' k : {k : ℤ × ℤ // k ∉ box2D N}, |carlemanLogTerm L₁ L₂ apTwist m k.1| := by
    simpa [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := fun k : {k : ℤ × ℤ // k ∉ box2D N} => carlemanLogTerm L₁ L₂ apTwist m k.1)
        (by simpa [Real.norm_eq_abs] using hnorm_sum)
  calc |∑' k : {k : ℤ × ℤ // k ∉ box2D N}, carlemanLogTerm L₁ L₂ apTwist m k.1|
      ≤ ∑' k : {k : ℤ × ℤ // k ∉ box2D N}, |carlemanLogTerm L₁ L₂ apTwist m k.1| := habs_tsum
    _ ≤ ∑' k : {k : ℤ × ℤ // k ∉ box2D N}, (M ^ 4 / 2) * (apLapEig L₁ L₂ k.1)⁻¹ ^ 2 :=
        hnorm_sum.tsum_le_tsum (fun k => (abs_carlemanLogTerm_le hL₁ hL₂ m k.1).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm4 (by norm_num)) (sq_nonneg _)))
          htail_sum
    _ = (M ^ 4 / 2) * ∑' k : {k : ℤ × ℤ // k ∉ box2D N}, (apLapEig L₁ L₂ k.1)⁻¹ ^ 2 := tsum_mul_left
    _ ≤ (M ^ 4 / 2) * (apTailConst L₁ L₂ / (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (tsum_apLapEig_inv_sq_tail_le hL₁ hL₂ hN) (by positivity)

/-- Quantitative `O(M⁴ / N²)` error bound for `carlemanDetCutoff L₁ L₂ apTwist N m` on `|m| ≤ M`. -/
theorem abs_carlemanDetCutoff_sub_le {L₁ L₂ M : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hM : 0 ≤ M) {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : |m| ≤ M) :
    |carlemanDetCutoff L₁ L₂ apTwist N m - carlemanDet L₁ L₂ m| ≤
      (M ^ 4 / 2) * (apTailConst L₁ L₂ / (N : ℝ) ^ 2) := by
  rw [carlemanDetCutoff_eq_exp_sum (fun k _ => apLapEig_pos hL₁ hL₂ k) m, carlemanDet]
  have h1 : ∑ k ∈ box2D N, carlemanLogTerm L₁ L₂ apTwist m k ≤ 0 :=
    Finset.sum_nonpos fun k _ => carlemanLogTerm_nonpos hL₁ hL₂ m k
  exact (abs_exp_sub_exp_le_of_nonpos h1 (carlemanLogDet_nonpos hL₁ hL₂ m)).trans
    (abs_carlemanLogDetCutoff_sub_le hL₁ hL₂ hM hN hm)

/-- **Uniform Convergence of `Z_N^{ren}(m)` on Compact Sets `[-M, M]` for ALL `M ≥ 0`:**
valid globally for all masses `m ∈ ℝ` with zero small-mass restriction. -/
theorem tendstoUniformlyOn_carlemanDetCutoff {L₁ L₂ M : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hM : 0 ≤ M) :
    TendstoUniformlyOn (fun N m => carlemanDetCutoff L₁ L₂ apTwist N m)
      (carlemanDet L₁ L₂) atTop (Set.Icc (-M) M) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set C : ℝ := (M ^ 4 / 2) * apTailConst L₁ L₂
  have hC : 0 ≤ C := mul_nonneg (by positivity) (apTailConst_pos hL₁ hL₂).le
  have hlim : Tendsto (fun N : ℕ => C / (N : ℝ) ^ 2) atTop (nhds 0) := by
    have hinv : Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using hinv.const_mul C
  have hev : ∀ᶠ N : ℕ in atTop, C / (N : ℝ) ^ 2 < ε :=
    hlim.eventually (gt_mem_nhds hε)
  filter_upwards [hev, eventually_ge_atTop 1] with N hNε hN1 m hm
  rw [Real.dist_eq, abs_sub_comm]
  have habs : |m| ≤ M := abs_le.mpr ⟨hm.1, hm.2⟩
  calc |carlemanDetCutoff L₁ L₂ apTwist N m - carlemanDet L₁ L₂ m|
      ≤ (M ^ 4 / 2) * (apTailConst L₁ L₂ / (N : ℝ) ^ 2) :=
        abs_carlemanDetCutoff_sub_le hL₁ hL₂ hM hN1 habs
    _ = C / (N : ℝ) ^ 2 := by dsimp [C]; ring
    _ < ε := hNε

/-! ### 3. Exact Coleman Mass-Derivative / Renormalized Chiral-Condensate Identity -/

/-- Single-mode renormalized chiral-condensate term `2 m / (λ_k + m²) - 2 m / λ_k`. -/
def chiralCondensateTerm (L₁ L₂ m : ℝ) (k : ℤ × ℤ) : ℝ :=
  2 * m / (apLapEig L₁ L₂ k + m ^ 2) - 2 * m / apLapEig L₁ L₂ k

theorem chiralCondensateTerm_eq {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (m : ℝ) (k : ℤ × ℤ) :
    chiralCondensateTerm L₁ L₂ m k =
      -(2 * m ^ 3) / (apLapEig L₁ L₂ k * (apLapEig L₁ L₂ k + m ^ 2)) := by
  have hlam : 0 < apLapEig L₁ L₂ k := apLapEig_pos hL₁ hL₂ k
  have hlamm : 0 < apLapEig L₁ L₂ k + m ^ 2 := by positivity
  unfold chiralCondensateTerm
  field_simp [hlam.ne', hlamm.ne']; ring

theorem abs_chiralCondensateTerm_le {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (m : ℝ) (k : ℤ × ℤ) :
    |chiralCondensateTerm L₁ L₂ m k| ≤ 2 * |m| ^ 3 * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := by
  have hlam : 0 < apLapEig L₁ L₂ k := apLapEig_pos hL₁ hL₂ k
  have hlamm : 0 < apLapEig L₁ L₂ k + m ^ 2 := by positivity
  rw [chiralCondensateTerm_eq hL₁ hL₂ m k, abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_pow, abs_of_pos (mul_pos hlam hlamm), div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show (apLapEig L₁ L₂ k)⁻¹ ^ 2 = (apLapEig L₁ L₂ k * apLapEig L₁ L₂ k)⁻¹ by rw [inv_pow, sq]]
  exact inv_anti₀ (mul_pos hlam hlam) (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg m]) hlam.le)

/-- Absolute `O(|k|⁻⁴)` summability of the renormalized chiral-condensate series for ALL `m ∈ ℝ`. -/
theorem summable_chiralCondensateTerm {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (m : ℝ) :
    Summable (chiralCondensateTerm L₁ L₂ m) :=
  Summable.of_norm_bounded (g := fun k => 2 * |m| ^ 3 * (apLapEig L₁ L₂ k)⁻¹ ^ 2)
    ((summable_apLapEig_inv_sq hL₁ hL₂).mul_left (2 * |m| ^ 3))
    (fun k => by simpa [Real.norm_eq_abs] using abs_chiralCondensateTerm_le hL₁ hL₂ m k)

theorem hasDerivAt_carlemanLogTerm {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (m : ℝ) (k : ℤ × ℤ) :
    HasDerivAt (fun x : ℝ => carlemanLogTerm L₁ L₂ apTwist x k) (chiralCondensateTerm L₁ L₂ m k) m := by
  have hlam : 0 < apLapEig L₁ L₂ k := apLapEig_pos hL₁ hL₂ k
  have hden : 1 + m ^ 2 / apLapEig L₁ L₂ k ≠ 0 := by positivity
  have hden2 : apLapEig L₁ L₂ k + m ^ 2 ≠ 0 := by positivity
  have hd_quad : HasDerivAt (fun x : ℝ => x ^ 2 / apLapEig L₁ L₂ k) (2 * m / apLapEig L₁ L₂ k) m := by
    simpa [pow_one] using (hasDerivAt_pow 2 m).div_const (apLapEig L₁ L₂ k)
  have hd_log : HasDerivAt (fun x : ℝ => Real.log (1 + x ^ 2 / apLapEig L₁ L₂ k))
      ((2 * m / apLapEig L₁ L₂ k) / (1 + m ^ 2 / apLapEig L₁ L₂ k)) m :=
    (hd_quad.const_add 1).log hden
  refine (hd_log.sub hd_quad).congr_deriv ?_
  unfold chiralCondensateTerm
  field_simp [hlam.ne', hden, hden2]

private lemma abs_chiralCondensateTerm_sub_le {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (m x : ℝ) (k : ℤ × ℤ) :
    |chiralCondensateTerm L₁ L₂ x k - chiralCondensateTerm L₁ L₂ m k| ≤
      2 * |x - m| * (x ^ 2 + |x| * |m| + 2 * m ^ 2) * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := by
  have hlam : 0 < apLapEig L₁ L₂ k := apLapEig_pos hL₁ hL₂ k
  have hlamx : 0 < apLapEig L₁ L₂ k + x ^ 2 := by positivity
  have hlamm : 0 < apLapEig L₁ L₂ k + m ^ 2 := by positivity
  rw [chiralCondensateTerm_eq hL₁ hL₂ x k, chiralCondensateTerm_eq hL₁ hL₂ m k]
  have hid : -(2 * x ^ 3) / (apLapEig L₁ L₂ k * (apLapEig L₁ L₂ k + x ^ 2)) -
      -(2 * m ^ 3) / (apLapEig L₁ L₂ k * (apLapEig L₁ L₂ k + m ^ 2)) =
      -(2 * (x - m)) * ((apLapEig L₁ L₂ k * (x ^ 2 + x * m + m ^ 2) + x ^ 2 * m ^ 2) /
        (apLapEig L₁ L₂ k * (apLapEig L₁ L₂ k + x ^ 2) * (apLapEig L₁ L₂ k + m ^ 2))) := by
    field_simp [hlam.ne', hlamx.ne', hlamm.ne']; ring
  rw [hid, abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div,
    abs_of_pos (mul_pos (mul_pos hlam hlamx) hlamm)]
  have hnum : |apLapEig L₁ L₂ k * (x ^ 2 + x * m + m ^ 2) + x ^ 2 * m ^ 2| ≤
      apLapEig L₁ L₂ k * (x ^ 2 + |x| * |m| + m ^ 2) + x ^ 2 * m ^ 2 := by
    have h1 : |apLapEig L₁ L₂ k * (x ^ 2 + x * m + m ^ 2)| ≤
        apLapEig L₁ L₂ k * (x ^ 2 + |x| * |m| + m ^ 2) := by
      rw [abs_mul, abs_of_pos hlam]
      refine mul_le_mul_of_nonneg_left ?_ hlam.le
      calc |x ^ 2 + x * m + m ^ 2| ≤ |x ^ 2 + x * m| + |m ^ 2| := abs_add_le _ _
        _ ≤ |x ^ 2| + |x * m| + |m ^ 2| := by linarith [abs_add_le (x ^ 2) (x * m)]
        _ = x ^ 2 + |x| * |m| + m ^ 2 := by rw [abs_of_nonneg (sq_nonneg x), abs_mul, abs_of_nonneg (sq_nonneg m)]
    calc |apLapEig L₁ L₂ k * (x ^ 2 + x * m + m ^ 2) + x ^ 2 * m ^ 2|
        ≤ |apLapEig L₁ L₂ k * (x ^ 2 + x * m + m ^ 2)| + |x ^ 2 * m ^ 2| := abs_add_le _ _
      _ ≤ apLapEig L₁ L₂ k * (x ^ 2 + |x| * |m| + m ^ 2) + x ^ 2 * m ^ 2 := by
          have habs_xm : |x ^ 2 * m ^ 2| = x ^ 2 * m ^ 2 :=
            abs_of_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg m))
          linarith
  have hfrac : (apLapEig L₁ L₂ k * (x ^ 2 + |x| * |m| + m ^ 2) + x ^ 2 * m ^ 2) /
      (apLapEig L₁ L₂ k * (apLapEig L₁ L₂ k + x ^ 2) * (apLapEig L₁ L₂ k + m ^ 2)) ≤
      (x ^ 2 + |x| * |m| + 2 * m ^ 2) * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := by
    rw [add_div]
    have ht1 : apLapEig L₁ L₂ k * (x ^ 2 + |x| * |m| + m ^ 2) /
        (apLapEig L₁ L₂ k * (apLapEig L₁ L₂ k + x ^ 2) * (apLapEig L₁ L₂ k + m ^ 2)) ≤
        (x ^ 2 + |x| * |m| + m ^ 2) * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := by
      have heq : apLapEig L₁ L₂ k * (x ^ 2 + |x| * |m| + m ^ 2) /
          (apLapEig L₁ L₂ k * (apLapEig L₁ L₂ k + x ^ 2) * (apLapEig L₁ L₂ k + m ^ 2)) =
          (x ^ 2 + |x| * |m| + m ^ 2) * ((apLapEig L₁ L₂ k + x ^ 2) * (apLapEig L₁ L₂ k + m ^ 2))⁻¹ := by
        field_simp [hlam.ne', hlamx.ne', hlamm.ne']
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [show (apLapEig L₁ L₂ k)⁻¹ ^ 2 = (apLapEig L₁ L₂ k * apLapEig L₁ L₂ k)⁻¹ by rw [inv_pow, sq]]
      exact inv_anti₀ (mul_pos hlam hlam) (mul_le_mul (by linarith [sq_nonneg x]) (by linarith [sq_nonneg m]) hlam.le hlamx.le)
    have ht2 : x ^ 2 * m ^ 2 /
        (apLapEig L₁ L₂ k * (apLapEig L₁ L₂ k + x ^ 2) * (apLapEig L₁ L₂ k + m ^ 2)) ≤
        m ^ 2 * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := by
      have hfac : x ^ 2 * m ^ 2 /
          (apLapEig L₁ L₂ k * (apLapEig L₁ L₂ k + x ^ 2) * (apLapEig L₁ L₂ k + m ^ 2)) =
          (x ^ 2 / (apLapEig L₁ L₂ k + x ^ 2)) * (m ^ 2 * (apLapEig L₁ L₂ k * (apLapEig L₁ L₂ k + m ^ 2))⁻¹) := by
        field_simp [hlam.ne', hlamx.ne', hlamm.ne']
      rw [hfac]
      have hle1 : x ^ 2 / (apLapEig L₁ L₂ k + x ^ 2) ≤ 1 := (div_le_one hlamx).mpr (by linarith)
      have hle2 : (apLapEig L₁ L₂ k * (apLapEig L₁ L₂ k + m ^ 2))⁻¹ ≤ (apLapEig L₁ L₂ k)⁻¹ ^ 2 := by
        rw [show (apLapEig L₁ L₂ k)⁻¹ ^ 2 = (apLapEig L₁ L₂ k * apLapEig L₁ L₂ k)⁻¹ by rw [inv_pow, sq]]
        exact inv_anti₀ (mul_pos hlam hlam) (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg m]) hlam.le)
      calc (x ^ 2 / (apLapEig L₁ L₂ k + x ^ 2)) * (m ^ 2 * (apLapEig L₁ L₂ k * (apLapEig L₁ L₂ k + m ^ 2))⁻¹)
          ≤ 1 * (m ^ 2 * (apLapEig L₁ L₂ k)⁻¹ ^ 2) :=
            mul_le_mul hle1 (mul_le_mul_of_nonneg_left hle2 (sq_nonneg m)) (by positivity) zero_le_one
        _ = m ^ 2 * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := one_mul _
    linarith
  calc 2 * |x - m| * (|apLapEig L₁ L₂ k * (x ^ 2 + x * m + m ^ 2) + x ^ 2 * m ^ 2| /
        (apLapEig L₁ L₂ k * (apLapEig L₁ L₂ k + x ^ 2) * (apLapEig L₁ L₂ k + m ^ 2)))
      ≤ 2 * |x - m| * ((apLapEig L₁ L₂ k * (x ^ 2 + |x| * |m| + m ^ 2) + x ^ 2 * m ^ 2) /
        (apLapEig L₁ L₂ k * (apLapEig L₁ L₂ k + x ^ 2) * (apLapEig L₁ L₂ k + m ^ 2))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (by positivity)) (by positivity)
    _ ≤ 2 * |x - m| * ((x ^ 2 + |x| * |m| + 2 * m ^ 2) * (apLapEig L₁ L₂ k)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = 2 * |x - m| * (x ^ 2 + |x| * |m| + 2 * m ^ 2) * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := by ring

/-- **Exact Coleman Mass-Derivative / Renormalized Chiral-Condensate Identity for ALL `m ∈ ℝ`:**
`∂_m log Z^{ren}(m) = ∑'_{k ∈ ℤ²} (2 m / (λ_k + m²) - 2 m / λ_k)`. -/
theorem hasDerivAt_carlemanLogDet {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (m : ℝ) :
    HasDerivAt (carlemanLogDet L₁ L₂) (∑' k : ℤ × ℤ, chiralCondensateTerm L₁ L₂ m k) m := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set C : ℝ := 8 * (|m| + 1) ^ 2 * ∑' k : ℤ × ℤ, (apLapEig L₁ L₂ k)⁻¹ ^ 2
  have hC : 0 ≤ C := mul_nonneg (by positivity) (tsum_nonneg fun _ => sq_nonneg _)
  have hbound : ∀ h : ℝ, h ≠ 0 → |h| ≤ 1 →
      ‖h⁻¹ • (carlemanLogDet L₁ L₂ (m + h) - carlemanLogDet L₁ L₂ m) -
        ∑' k : ℤ × ℤ, chiralCondensateTerm L₁ L₂ m k‖ ≤ C * |h| := fun h hh0 hh1 => by
    have hterm : ∀ k : ℤ × ℤ,
        |carlemanLogTerm L₁ L₂ apTwist (m + h) k - carlemanLogTerm L₁ L₂ apTwist m k -
          h * chiralCondensateTerm L₁ L₂ m k| ≤
        8 * (|m| + 1) ^ 2 * h ^ 2 * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := fun k => by
      let g : ℝ → ℝ := fun x => carlemanLogTerm L₁ L₂ apTwist x k - x * chiralCondensateTerm L₁ L₂ m k
      have hg_diff : ∀ x ∈ Set.uIcc m (m + h),
          HasDerivWithinAt g (chiralCondensateTerm L₁ L₂ x k - chiralCondensateTerm L₁ L₂ m k)
            (Set.uIcc m (m + h)) x := fun x _ =>
        ((hasDerivAt_carlemanLogTerm hL₁ hL₂ x k).sub
          (by simpa using (hasDerivAt_id x).mul_const (chiralCondensateTerm L₁ L₂ m k))).hasDerivWithinAt
      have hg_bd : ∀ x ∈ Set.uIcc m (m + h),
          ‖chiralCondensateTerm L₁ L₂ x k - chiralCondensateTerm L₁ L₂ m k‖ ≤
            8 * (|m| + 1) ^ 2 * |h| * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := fun x hx => by
        rw [Real.norm_eq_abs]
        have hxm : |x - m| ≤ |h| := by
          rw [Set.mem_uIcc] at hx
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        have hx_le : |x| ≤ |m| + 1 := by
          have : |x| - |m| ≤ |x - m| := abs_sub_abs_le_abs_sub x m
          linarith
        have hquad : x ^ 2 + |x| * |m| + 2 * m ^ 2 ≤ 4 * (|m| + 1) ^ 2 := by
          have h1 : x ^ 2 ≤ (|m| + 1) ^ 2 := by
            rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx_le 2
          have h2 : |x| * |m| ≤ (|m| + 1) ^ 2 := by nlinarith [abs_nonneg m]
          have h3 : m ^ 2 ≤ (|m| + 1) ^ 2 := by rw [← sq_abs m]; nlinarith [abs_nonneg m]
          linarith
        calc |chiralCondensateTerm L₁ L₂ x k - chiralCondensateTerm L₁ L₂ m k|
            ≤ 2 * |x - m| * (x ^ 2 + |x| * |m| + 2 * m ^ 2) * (apLapEig L₁ L₂ k)⁻¹ ^ 2 :=
              abs_chiralCondensateTerm_sub_le hL₁ hL₂ m x k
          _ ≤ 2 * |h| * (4 * (|m| + 1) ^ 2) * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hxm (by norm_num)) hquad (by positivity) (by positivity)
          _ = 8 * (|m| + 1) ^ 2 * |h| * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := by ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_diff hg_bd
        (convex_uIcc m (m + h)) Set.left_mem_uIcc Set.right_mem_uIcc
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show m + h - m = h by ring] at hmvt
      have hg_sub : g (m + h) - g m =
          carlemanLogTerm L₁ L₂ apTwist (m + h) k - carlemanLogTerm L₁ L₂ apTwist m k -
          h * chiralCondensateTerm L₁ L₂ m k := by dsimp [g]; ring
      rw [hg_sub] at hmvt
      calc |carlemanLogTerm L₁ L₂ apTwist (m + h) k - carlemanLogTerm L₁ L₂ apTwist m k -
              h * chiralCondensateTerm L₁ L₂ m k|
          ≤ 8 * (|m| + 1) ^ 2 * |h| * (apLapEig L₁ L₂ k)⁻¹ ^ 2 * |h| := hmvt
        _ = 8 * (|m| + 1) ^ 2 * h ^ 2 * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := by
            rw [show 8 * (|m| + 1) ^ 2 * |h| * (apLapEig L₁ L₂ k)⁻¹ ^ 2 * |h| =
                8 * (|m| + 1) ^ 2 * |h| ^ 2 * (apLapEig L₁ L₂ k)⁻¹ ^ 2 by ring, sq_abs]
    have hs1 := summable_carlemanLogTerm hL₁ hL₂ (m + h)
    have hs2 := summable_carlemanLogTerm hL₁ hL₂ m
    have hs3 := (summable_chiralCondensateTerm hL₁ hL₂ m).mul_left h
    have hdiff_eq : carlemanLogDet L₁ L₂ (m + h) - carlemanLogDet L₁ L₂ m -
        h * ∑' k : ℤ × ℤ, chiralCondensateTerm L₁ L₂ m k =
        ∑' k : ℤ × ℤ, (carlemanLogTerm L₁ L₂ apTwist (m + h) k -
          carlemanLogTerm L₁ L₂ apTwist m k - h * chiralCondensateTerm L₁ L₂ m k) := by
      unfold carlemanLogDet
      rw [← tsum_mul_left, ← hs1.tsum_sub hs2, ← (hs1.sub hs2).tsum_sub hs3]
    have hrem_sum : Summable (fun k : ℤ × ℤ =>
        |carlemanLogTerm L₁ L₂ apTwist (m + h) k - carlemanLogTerm L₁ L₂ apTwist m k -
          h * chiralCondensateTerm L₁ L₂ m k|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm
        ((summable_apLapEig_inv_sq hL₁ hL₂).mul_left (8 * (|m| + 1) ^ 2 * h ^ 2))
    have hsum_le : |carlemanLogDet L₁ L₂ (m + h) - carlemanLogDet L₁ L₂ m -
        h * ∑' k : ℤ × ℤ, chiralCondensateTerm L₁ L₂ m k| ≤ C * h ^ 2 := by
      rw [hdiff_eq]
      calc |∑' k : ℤ × ℤ, (carlemanLogTerm L₁ L₂ apTwist (m + h) k -
              carlemanLogTerm L₁ L₂ apTwist m k - h * chiralCondensateTerm L₁ L₂ m k)|
          ≤ ∑' k : ℤ × ℤ, |carlemanLogTerm L₁ L₂ apTwist (m + h) k -
              carlemanLogTerm L₁ L₂ apTwist m k - h * chiralCondensateTerm L₁ L₂ m k| := by
            simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
              (f := fun k : ℤ × ℤ => carlemanLogTerm L₁ L₂ apTwist (m + h) k -
                carlemanLogTerm L₁ L₂ apTwist m k - h * chiralCondensateTerm L₁ L₂ m k)
              (by simpa [Real.norm_eq_abs] using hrem_sum)
        _ ≤ ∑' k : ℤ × ℤ, 8 * (|m| + 1) ^ 2 * h ^ 2 * (apLapEig L₁ L₂ k)⁻¹ ^ 2 :=
            hrem_sum.tsum_le_tsum hterm ((summable_apLapEig_inv_sq hL₁ hL₂).mul_left _)
        _ = C * h ^ 2 := by rw [tsum_mul_left]; dsimp [C]; ring
    rw [Real.norm_eq_abs, smul_eq_mul]
    have hfac : h⁻¹ * (carlemanLogDet L₁ L₂ (m + h) - carlemanLogDet L₁ L₂ m) -
        ∑' k : ℤ × ℤ, chiralCondensateTerm L₁ L₂ m k =
        h⁻¹ * (carlemanLogDet L₁ L₂ (m + h) - carlemanLogDet L₁ L₂ m -
          h * ∑' k : ℤ × ℤ, chiralCondensateTerm L₁ L₂ m k) := by
      field_simp [hh0]
    rw [hfac, abs_mul, abs_inv]
    calc |h|⁻¹ * |carlemanLogDet L₁ L₂ (m + h) - carlemanLogDet L₁ L₂ m -
            h * ∑' k : ℤ × ℤ, chiralCondensateTerm L₁ L₂ m k|
        ≤ |h|⁻¹ * (C * h ^ 2) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = C * |h| := by rw [← sq_abs h]; field_simp [abs_ne_zero.mpr hh0]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun h : ℝ => C * |h|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h0 : Tendsto (fun h : ℝ => C * |h|) (nhds 0) (nhds (C * |0|)) :=
      (continuous_const.mul continuous_abs).continuousAt.tendsto
    simpa using h0.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one),
    hlim.eventually (gt_mem_nhds hε)] with h hh0 hh1 hhε
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hh0
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hh1
  rw [dist_eq_norm]
  exact (hbound h hh0 hh1).trans_lt hhε

/-- Exact mass-derivative of the continuum Carleman partition function `Z^{ren}(m)`. -/
theorem hasDerivAt_carlemanDet {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (m : ℝ) :
    HasDerivAt (carlemanDet L₁ L₂)
      (carlemanDet L₁ L₂ m * ∑' k : ℤ × ℤ, chiralCondensateTerm L₁ L₂ m k) m := by
  change HasDerivAt (fun x : ℝ => Real.exp (carlemanLogDet L₁ L₂ x))
    (Real.exp (carlemanLogDet L₁ L₂ m) * ∑' k : ℤ × ℤ, chiralCondensateTerm L₁ L₂ m k) m
  exact (hasDerivAt_carlemanLogDet hL₁ hL₂ m).exp

/-- Strict negativity of the renormalized chiral-condensate trace for `m > 0`. -/
theorem chiralCondensate_neg_of_pos {L₁ L₂ m : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hm : 0 < m) :
    (∑' k : ℤ × ℤ, chiralCondensateTerm L₁ L₂ m k) < 0 := by
  have hneg : ∀ k : ℤ × ℤ, chiralCondensateTerm L₁ L₂ m k < 0 := fun k => by
    rw [chiralCondensateTerm_eq hL₁ hL₂ m k]
    have hlam := apLapEig_pos hL₁ hL₂ k
    have hden : 0 < apLapEig L₁ L₂ k * (apLapEig L₁ L₂ k + m ^ 2) := by positivity
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hden
  have hpos : 0 < ∑' k : ℤ × ℤ, -chiralCondensateTerm L₁ L₂ m k :=
    lt_of_lt_of_le (neg_pos.mpr (hneg (0, 0)))
      ((summable_chiralCondensateTerm hL₁ hL₂ m).neg.le_tsum (0, 0) fun k _ => neg_nonneg.mpr (hneg k).le)
  rw [tsum_neg] at hpos
  linarith

/-! ### 4. Exact Modular `S`-Invariance (`L₁ ↔ L₂`) -/

theorem apLapEig_swap (L₁ L₂ : ℝ) (k : ℤ × ℤ) :
    apLapEig L₂ L₁ k.swap = apLapEig L₁ L₂ k := by
  unfold apLapEig apTwist
  simpa [Prod.swap] using torusLapEig_swap L₁ L₂ (1 / 2, 1 / 2) k

private lemma box2D_swap_mem {N : ℕ} {k : ℤ × ℤ} : k.swap ∈ box2D N ↔ k ∈ box2D N := by
  simp only [box2D, Prod.swap, Finset.mem_product, Finset.mem_Icc]
  tauto

theorem bareDetCutoff_modular_S (L₁ L₂ : ℝ) (N : ℕ) (m : ℝ) :
    bareDetCutoff L₂ L₁ apTwist N m = bareDetCutoff L₁ L₂ apTwist N m := by
  unfold bareDetCutoff
  exact Finset.prod_nbij' Prod.swap Prod.swap (fun _ h => box2D_swap_mem.mpr h)
    (fun _ h => box2D_swap_mem.mpr h) (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _)
    (fun k _ => by rw [show torusLapEig L₁ L₂ apTwist k.swap = torusLapEig L₂ L₁ apTwist k from
      apLapEig_swap L₂ L₁ k])

theorem carlemanDetCutoff_modular_S (L₁ L₂ : ℝ) (N : ℕ) (m : ℝ) :
    carlemanDetCutoff L₂ L₁ apTwist N m = carlemanDetCutoff L₁ L₂ apTwist N m := by
  unfold carlemanDetCutoff carlemanFactor
  exact Finset.prod_nbij' Prod.swap Prod.swap (fun _ h => box2D_swap_mem.mpr h)
    (fun _ h => box2D_swap_mem.mpr h) (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _)
    (fun k _ => by rw [show torusLapEig L₁ L₂ apTwist k.swap = torusLapEig L₂ L₁ apTwist k from
      apLapEig_swap L₂ L₁ k])

/-- **Exact Modular `S`-Invariance of the Continuum Carleman Log-Determinant (`L₁ ↔ L₂`).** -/
theorem carlemanLogDet_modular_S (L₁ L₂ m : ℝ) :
    carlemanLogDet L₂ L₁ m = carlemanLogDet L₁ L₂ m := by
  unfold carlemanLogDet
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq (fun k => carlemanLogTerm L₂ L₁ apTwist m k)]
  refine tsum_congr fun k => ?_
  unfold carlemanLogTerm
  rw [show torusLapEig L₂ L₁ apTwist (Equiv.prodComm ℤ ℤ k) = torusLapEig L₁ L₂ apTwist k from
    apLapEig_swap L₁ L₂ k]

/-- **Exact Modular `S`-Invariance of the Continuum Carleman Partition Function (`L₁ ↔ L₂`).** -/
theorem carlemanDet_modular_S (L₁ L₂ m : ℝ) :
    carlemanDet L₂ L₁ m = carlemanDet L₁ L₂ m := by
  unfold carlemanDet
  rw [carlemanLogDet_modular_S]

/-! ### 5. Counterterm-Renormalized Fermionic Fredholm Continuum Limit -/

/-- **Exact Identity: Counterterm-Renormalized Position-Space Fermionic Fredholm Expansion =
`carlemanDetCutoff`:** subtracting the `n = 1` single-pair Szegő integral from the UV-cutoff
antiperiodic fermionic Fredholm series reproduces `Z_N^{ren}(m)` identically for ALL `m ∈ ℝ`. -/
theorem renormalizedFermionicFredholmCutoff_eq_carlemanDetCutoff {L₁ L₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (N : ℕ) (m : ℝ) :
    Real.exp (-(m ^ 2 * ∫ x, ∫ y, ‖(Matrix.of fun i j : Fin 1 =>
        szegoKernelCutoff L₁ L₂ apTwist (box2D N) (x i) (y j)).det‖ ^ 2
        ∂torusPowMeasure L₁ L₂ 1 ∂torusPowMeasure L₁ L₂ 1)) *
      (∑ n ∈ Finset.range ((box2D N).card + 1),
        (m ^ (2 * n) / ((n.factorial : ℝ) ^ 2)) *
          ∫ x, ∫ y, ‖(Matrix.of fun i j : Fin n =>
            szegoKernelCutoff L₁ L₂ apTwist (box2D N) (x i) (y j)).det‖ ^ 2
            ∂torusPowMeasure L₁ L₂ n ∂torusPowMeasure L₁ L₂ n) =
      carlemanDetCutoff L₁ L₂ apTwist N m := by
  have hnz : ∀ k ∈ box2D N, torusLapEig L₁ L₂ apTwist k ≠ 0 := fun k _ => (apLapEig_pos hL₁ hL₂ k).ne'
  rw [single_pair_szego_integral_eq_counterterm hL₁ hL₂ apTwist (box2D N) hnz m,
    fermionicFredholmCutoff_eq_prod hL₁ hL₂ apTwist (box2D N) hnz m,
    carlemanDetCutoff_eq_bare_mul_exp, bareDetCutoff, vacuumCounterterm, mul_comm]

/-- **Uniform Continuum Convergence of the Renormalized Fermionic Fredholm Expansion on `[-M, M]`:**
for ALL `M ≥ 0` (zero small-mass restriction), the counterterm-renormalized antiperiodic
position-space Fredholm expansion converges uniformly on `[-M, M]` at rate `O(1 / N²)` to
`carlemanDet L₁ L₂ m > 0`. -/
theorem tendstoUniformlyOn_renormalizedFermionicFredholm {L₁ L₂ M : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hM : 0 ≤ M) :
    TendstoUniformlyOn
      (fun N m =>
        Real.exp (-(m ^ 2 * ∫ x, ∫ y, ‖(Matrix.of fun i j : Fin 1 =>
            szegoKernelCutoff L₁ L₂ apTwist (box2D N) (x i) (y j)).det‖ ^ 2
            ∂torusPowMeasure L₁ L₂ 1 ∂torusPowMeasure L₁ L₂ 1)) *
          (∑ n ∈ Finset.range ((box2D N).card + 1),
            (m ^ (2 * n) / ((n.factorial : ℝ) ^ 2)) *
              ∫ x, ∫ y, ‖(Matrix.of fun i j : Fin n =>
                szegoKernelCutoff L₁ L₂ apTwist (box2D N) (x i) (y j)).det‖ ^ 2
                ∂torusPowMeasure L₁ L₂ n ∂torusPowMeasure L₁ L₂ n))
      (carlemanDet L₁ L₂) atTop (Set.Icc (-M) M) := by
  refine (tendstoUniformlyOn_carlemanDetCutoff hL₁ hL₂ hM).congr ?_
  filter_upwards with N m _
  exact (renormalizedFermionicFredholmCutoff_eq_carlemanDetCutoff hL₁ hL₂ N m).symm

/-- Non-vacuity witness at `L₁ = L₂ = 1, m = 1`: verifies strict positivity, upper bound `≤ 1`,
`O(1 / N²)` convergence, negative chiral condensate, modular `S`-invariance, and bare divergence. -/
theorem carleman_massive_dirac_nonvacuity_check :
    0 < carlemanDet 1 1 1 ∧
    carlemanDet 1 1 1 ≤ 1 ∧
    carlemanDet 1 1 0 = 1 ∧
    (∑' k : ℤ × ℤ, chiralCondensateTerm 1 1 1 k) < 0 ∧
    carlemanDet 2 1 1 = carlemanDet 1 2 1 ∧
    Tendsto (fun N : ℕ => bareDetCutoff 1 1 apTwist N 1) atTop atTop :=
  ⟨carlemanDet_pos 1 1 1,
   carlemanDet_le_one zero_lt_one zero_lt_one 1,
   carlemanDet_zero 1 1,
   chiralCondensate_neg_of_pos zero_lt_one zero_lt_one zero_lt_one,
   carlemanDet_modular_S 1 2 1,
   tendsto_bareDetCutoff_atTop zero_lt_one zero_lt_one one_ne_zero⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi
