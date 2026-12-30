/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.Box4DTiling

/-!
# Gaussian Operator Split, Dual `C⁴` Positivity & Pointwise Log-Lower-Bound Transfer on `Λ_L`

Separates the long-range monopole Coulomb operator `2π² β G₃` on `W3 L = ker(d₃)` of the
contractible free-boundary box `Λ_L = ∏_{μ=0}^3 {0, ..., L_μ - 1}` (`H²(Λ_L; ℤ) = H³(Λ_L; ℤ) = 0`)
into a short-range diagonal mass `α I` (`α = π² β / 24`) plus a strictly positive-definite
Gaussian covariance `C̃ = β (G₃ - (1 / 48) I)`:

1. `monopole_action_split`: `2π² β ⟨ρ, G₃ ρ⟩ = α ‖ρ‖₂² + 2π² ⟨ρ, C̃ ρ⟩` with `C̃ ≥ (β / 48) I > 0`.
2. `monopoleGasF L α ψ`: local monopole partition function `∑_{ρ ∈ ker(d₃)} e^{-α ‖ρ‖₂²} cos(2π ⟨ρ, ψ⟩)`.
3. `monopoleGasF_pos`: strict positivity `0 < monopoleGasF L α ψ` for EVERY `α > 0` and EVERY
   `ψ : W3 L`, proved via the exact dual `C⁴(Λ_L)` Villain integral (`villainWeightU1_poisson_expansion`).
4. `monopoleExpect_eq_gauss3_ratio`: exact Gaussian-average ratio
   `M(β, q, S) = (∫ φ, g(φ) F(φ + φ_*)) / (∫ φ, g(φ) F(φ))`.
5. `monopoleExpect_ge_of_pointwise_log_bound`: if `½(log F(φ + φ_*) + log F(-φ + φ_*)) - log F(φ) ≥ -M`
   for all `φ : W3 L`, then `monopoleExpect L β q S ≥ Real.exp (-M)` via evenness + 2-term AM-GM.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real ENNReal BigOperators
open MeasureTheory SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain

noncomputable section

/-! ### 1. Positive-Definite Covariance Split & Centered Gaussian Density on `W3 L` -/

section OperatorSplit

/-- Short-range monopole mass parameter `α(β) := π² β / 24`. -/
def monopoleAlpha (β : ℝ) : ℝ := Real.pi ^ 2 * β / 24

lemma monopoleAlpha_pos {β : ℝ} (hβ : 0 < β) : 0 < monopoleAlpha β := by
  unfold monopoleAlpha; positivity

/-- Residual positive-definite monopole covariance `C̃ := β (G₃ - (1 / 48) I)` on `W3 L`. -/
def monopoleCovOp (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (β : ℝ) : W3 L →ₗ[ℝ] W3 L :=
  β • (op3Inv L - (1 / 48 : ℝ) • LinearMap.id)

lemma monopoleCovOp_isSymmetric (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (β : ℝ) :
    (monopoleCovOp L β).IsSymmetric := fun u v => by
  simp only [monopoleCovOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, conj_trivial]
  rw [op3Inv_isSymmetric L u v]

lemma monopoleCovOp_posDef (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β)
    {ρ : W3 L} (hρ : ρ ≠ 0) : 0 < inner ℝ ρ (monopoleCovOp L β ρ) := by
  simp only [monopoleCovOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    real_inner_smul_right, inner_sub_right]
  have hGe := inner_op3Inv_ge L ρ
  have hPos : 0 < inner ℝ ρ ρ := real_inner_self_pos.mpr hρ
  nlinarith

/-- Exact algebraic split `2π² β ⟨ρ, G₃ ρ⟩ = α(β) ‖ρ‖₂² + 2π² ⟨ρ, C̃ ρ⟩`. -/
lemma monopole_action_split (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (β : ℝ) (ρ : W3 L) :
    2 * Real.pi ^ 2 * β * inner ℝ ρ (op3Inv L ρ) =
      monopoleAlpha β * inner ℝ ρ ρ + 2 * Real.pi ^ 2 * inner ℝ ρ (monopoleCovOp L β ρ) := by
  simp only [monopoleAlpha, monopoleCovOp, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, real_inner_smul_right, inner_sub_right]
  ring

/-- Precision operator `C̃⁻¹` on `W3 L` (for `β > 0`). -/
def monopolePrecOp (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β) : W3 L →ₗ[ℝ] W3 L :=
  symmPosDefInv (monopoleCovOp_isSymmetric L β) (fun _ h => monopoleCovOp_posDef L hβ h)

lemma monopolePrecOp_isSymmetric (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β) :
    (monopolePrecOp L hβ).IsSymmetric :=
  symmPosDefInv_isSymmetric (monopoleCovOp_isSymmetric L β) (fun _ h => monopoleCovOp_posDef L hβ h)

lemma monopolePrecOp_posDef (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β)
    {φ : W3 L} (hφ : φ ≠ 0) : 0 < inner ℝ φ (monopolePrecOp L hβ φ) := by
  let ψ := monopolePrecOp L hβ φ
  have hEq : monopoleCovOp L β ψ = φ := symmPosDefInv_apply_left _ _ φ
  have hψ : ψ ≠ 0 := fun h => hφ (by rw [← hEq, h, map_zero])
  have hPos := monopoleCovOp_posDef L hβ hψ
  rwa [hEq, real_inner_comm] at hPos

/-- Unnormalized centered Gaussian density `exp(-½ ⟨φ, C̃⁻¹ φ⟩)` on `W3 L`. -/
def gauss3Density (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β) (φ : W3 L) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * inner ℝ φ (monopolePrecOp L hβ φ))

lemma gauss3Density_pos (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β) (φ : W3 L) :
    0 < gauss3Density L hβ φ := Real.exp_pos _

lemma gauss3Density_neg (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β) (φ : W3 L) :
    gauss3Density L hβ (-φ) = gauss3Density L hβ φ := by
  unfold gauss3Density; rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Integrability, positivity, and exact cosine Fourier transform of `gauss3Density` on `W3 L`. -/
theorem gauss3_integrable_and_cos_ratio (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β) :
    Integrable (gauss3Density L hβ) volume ∧
    (0 < ∫ φ : W3 L, gauss3Density L hβ φ) ∧
    ∀ ρ ψ : W3 L,
      (∫ φ : W3 L, gauss3Density L hβ φ * Real.cos (2 * Real.pi * inner ℝ ρ (φ + ψ))) /
        (∫ φ : W3 L, gauss3Density L hβ φ) =
        Real.exp (-2 * Real.pi ^ 2 * inner ℝ ρ (monopoleCovOp L β ρ)) *
          Real.cos (2 * Real.pi * inner ℝ ρ ψ) := by
  let hS := monopolePrecOp_isSymmetric L hβ; let d := Module.finrank ℝ (W3 L)
  let e := hS.eigenvectorBasis (n := d) rfl; let ev := hS.eigenvalues (n := d) rfl
  have hevPos : ∀ k : Fin d, 0 < ev k := fun k => by
    have h := monopolePrecOp_posDef L hβ (e.orthonormal.ne_zero k)
    rwa [hS.apply_eigenvectorBasis (n := d) rfl k, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, mul_one] at h
  let eqv : (Fin d → ℝ) ≃ᵐ W3 L := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans e.repr.symm.toMeasurableEquiv
  have hMP : MeasurePreserving eqv volume volume :=
    e.repr.symm.measurePreserving.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hCoord : ∀ y : Fin d → ℝ, eqv y = ∑ k : Fin d, y k • e k := fun y => by
    conv_lhs => rw [← e.sum_repr' (eqv y)]
    exact Finset.sum_congr rfl fun k _ => by
      rw [← e.repr_apply_apply, show e.repr (eqv y) = WithLp.toLp 2 y from e.repr.apply_symm_apply _]
  have hQuad : ∀ y : Fin d → ℝ, inner ℝ (eqv y) (monopolePrecOp L hβ (eqv y)) = ∑ k : Fin d, ev k * (y k) ^ 2 := fun y => by
    rw [hCoord y, map_sum, sum_inner]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum, Finset.sum_eq_single k (fun j _ hj => by
      rw [map_smul, hS.apply_eigenvectorBasis (n := d) rfl j, smul_smul,
        real_inner_smul_left (e k) _ (y k), real_inner_smul_right (e k) _ _,
        e.orthonormal.2 hj.symm]; ring) (fun h => absurd (Finset.mem_univ k) h),
      map_smul, hS.apply_eigenvectorBasis (n := d) rfl k, smul_smul,
      real_inner_smul_left (e k) _ (y k), real_inner_smul_right (e k) _ _,
      real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow]; dsimp only [ev]; simp only [RCLike.ofReal_real_eq_id, id_eq]; ring
  have hProdG : (fun y : Fin d → ℝ => gauss3Density L hβ (eqv y)) =
      fun y => ∏ k : Fin d, Real.exp (-(ev k / 2) * (y k) ^ 2) := funext fun y => by
    unfold gauss3Density; rw [hQuad y, ← Real.exp_sum, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hIntG : Integrable (gauss3Density L hβ) volume := by
    have hP : Integrable (fun y : Fin d → ℝ => ∏ k : Fin d, Real.exp (-(ev k / 2) * (y k) ^ 2)) volume :=
      Integrable.fintype_prod fun k => integrable_exp_neg_mul_sq (by have := hevPos k; positivity)
    exact (hMP.integrable_comp_emb eqv.measurableEmbedding).mp
      (show Integrable (fun y : Fin d → ℝ => gauss3Density L hβ (eqv y)) volume by rw [hProdG]; exact hP)
  have hPosG : 0 < ∫ φ : W3 L, gauss3Density L hβ φ := by
    rw [← hMP.integral_comp', hProdG, integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d => ℝ)
      (fun k t => Real.exp (-(ev k / 2) * t ^ 2))]
    exact Finset.prod_pos fun k _ => by rw [integral_gaussian (ev k / 2)]; exact Real.sqrt_pos.mpr (by have := hevPos k; positivity)
  refine ⟨hIntG, hPosG, fun ρ ψ => ?_⟩
  have h1d : ∀ (a c : ℝ), 0 < a →
      (∫ t : ℝ, (Real.exp (-(a / 2) * t ^ 2) : ℂ) * Complex.exp (Complex.I * (c : ℂ) * (t : ℂ))) /
        (∫ t : ℝ, (Real.exp (-(a / 2) * t ^ 2) : ℂ)) = (Real.exp (-(c ^ 2 / (2 * a))) : ℂ) := fun a c ha => by
    simpa only [Complex.ofReal_exp] using gaussian_1d_ratio' ha c
  have hLin : ∀ y : Fin d → ℝ, inner ℝ ρ (eqv y) = ∑ k : Fin d, inner ℝ ρ (e k) * y k := fun y => by
    rw [hCoord y, inner_sum]; exact Finset.sum_congr rfl fun k _ => (real_inner_smul_right ρ (e k) (y k)).trans (mul_comm _ _)
  have hComplexRatio :
      (∫ φ : W3 L, (gauss3Density L hβ φ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ρ φ : ℂ))) /
        (∫ φ : W3 L, (gauss3Density L hβ φ : ℂ)) =
      (Real.exp (-2 * Real.pi ^ 2 * inner ℝ ρ (monopoleCovOp L β ρ)) : ℂ) := by
    have hNum : (∫ φ : W3 L, (gauss3Density L hβ φ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ρ φ : ℂ))) =
        ∏ k : Fin d, ∫ t : ℝ, (Real.exp (-(ev k / 2) * t ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ρ (e k) : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← hMP.integral_comp']
      have hProd : (fun y : Fin d → ℝ => (gauss3Density L hβ (eqv y) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ρ (eqv y) : ℂ))) =
          fun y => ∏ k : Fin d, (Real.exp (-(ev k / 2) * (y k) ^ 2) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ρ (e k) : ℝ) : ℂ) * (y k : ℂ)) := funext fun y => by
        rw [congrFun hProdG y, hLin y, Complex.ofReal_prod, Finset.prod_mul_distrib, ← Complex.exp_sum]
        congr 2; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hProd]; exact integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d => ℝ)
        (fun k t => (Real.exp (-(ev k / 2) * t ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ρ (e k) : ℝ) : ℂ) * (t : ℂ)))
    have hDen : (∫ φ : W3 L, (gauss3Density L hβ φ : ℂ)) =
        ∏ k : Fin d, ∫ t : ℝ, (Real.exp (-(ev k / 2) * t ^ 2) : ℂ) := by
      rw [← hMP.integral_comp']
      have hProd : (fun y : Fin d → ℝ => (gauss3Density L hβ (eqv y) : ℂ)) =
          fun y => ∏ k : Fin d, (Real.exp (-(ev k / 2) * (y k) ^ 2) : ℂ) := funext fun y => by
        rw [congrFun hProdG y, Complex.ofReal_prod]
      rw [hProd]; exact integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d => ℝ)
        (fun k t => (Real.exp (-(ev k / 2) * t ^ 2) : ℂ))
    rw [hNum, hDen, ← Finset.prod_div_distrib]
    simp_rw [fun k => h1d (ev k) (2 * Real.pi * inner ℝ ρ (e k)) (hevPos k)]
    rw [← Complex.ofReal_prod, ← Real.exp_sum]; congr 2
    have hCovEig : ∀ k : Fin d, monopoleCovOp L β (e k) = (1 / ev k) • e k := fun k => by
      have h1 : monopoleCovOp L β (monopolePrecOp L hβ (e k)) = e k := symmPosDefInv_apply_left _ _ (e k)
      rw [hS.apply_eigenvectorBasis (n := d) rfl k, map_smul] at h1
      have h2 := congrArg ((1 / ev k) • ·) h1
      simp only [RCLike.ofReal_real_eq_id, id_eq] at h2
      rwa [smul_smul, one_div_mul_cancel (hevPos k).ne', one_smul] at h2
    have hCovDot : inner ℝ ρ (monopoleCovOp L β ρ) = ∑ k : Fin d, inner ℝ ρ (e k) ^ 2 / ev k := by
      conv_lhs => rhs; rw [← e.sum_repr' ρ]
      rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hCovEig k, smul_smul, real_inner_smul_right, real_inner_comm (e k) ρ]; ring
    rw [hCovDot, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by field_simp [(hevPos k).ne']
  have hReEq := congrArg Complex.re (congrArg (· * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ρ ψ : ℂ))) hComplexRatio)
  have hDenC : (∫ φ : W3 L, (gauss3Density L hβ φ : ℂ)) = ((∫ φ : W3 L, gauss3Density L hβ φ : ℝ) : ℂ) := integral_ofReal
  have hNumC : (∫ φ : W3 L, (gauss3Density L hβ φ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ρ φ : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ρ ψ : ℂ)) =
      ∫ φ : W3 L, (gauss3Density L hβ φ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ρ (φ + ψ) : ℂ)) := by
    rw [← integral_mul_const]; refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
    dsimp only; rw [mul_assoc, ← Complex.exp_add, inner_add_right]; push_cast; ring_nf
  rw [div_mul_eq_mul_div, hNumC, hDenC, Complex.div_ofReal_re] at hReEq
  have hIntC : Integrable (fun φ : W3 L => (gauss3Density L hβ φ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ρ (φ + ψ) : ℂ))) volume := by
    refine hIntG.mono (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall fun φ => ?_)
    · exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.inner (monopolePrecOp L hβ).continuous_of_finiteDimensional)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner (continuous_id.add continuous_const)))))
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gauss3Density_pos L hβ φ).le,
        show 2 * ↑Real.pi * Complex.I * (inner ℝ ρ (φ + ψ) : ℂ) =
          ((2 * Real.pi * inner ℝ ρ (φ + ψ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hIntRe : (∫ φ : W3 L, (gauss3Density L hβ φ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ρ (φ + ψ) : ℂ))).re =
      ∫ φ : W3 L, gauss3Density L hβ φ * Real.cos (2 * Real.pi * inner ℝ ρ (φ + ψ)) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hIntC]
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
    change ((gauss3Density L hβ φ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ρ (φ + ψ) : ℂ))).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show 2 * ↑Real.pi * Complex.I * (inner ℝ ρ (φ + ψ) : ℂ) =
        ((2 * Real.pi * inner ℝ ρ (φ + ψ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [hIntRe] at hReEq
  rw [hReEq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    show 2 * ↑Real.pi * Complex.I * (inner ℝ ρ ψ : ℂ) = ((2 * Real.pi * inner ℝ ρ ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

end OperatorSplit

/-! ### 2. Local Monopole Partition Function, Dual `C⁴` Positivity & AM-GM Lower Bound -/

section MonopoleGas

/-- Local short-range monopole partition function `F(ψ) = ∑_{ρ ∈ ker(d₃)} e^{-α ‖ρ‖₂²} cos(2π ⟨ρ, ψ⟩)`. -/
def monopoleGasF (L : Fin 4 → ℕ) (α : ℝ) (ψ : W3 L) : ℝ :=
  ∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
    Real.exp (-α * inner ℝ (intToW3 ρ) (intToW3 ρ)) * Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) ψ)

private lemma summable_exp_neg_bDot3 (L : Fin 4 → ℕ) {α : ℝ} (hα : 0 < α) :
    Summable (fun ρ : BCochain ℤ L 3 =>
      Real.exp (-α * bDot ℝ (fun c => (ρ c : ℝ)) (fun c => (ρ c : ℝ)))) := by
  have h := (tsum_finset_pi_prod (fun (_ : ℤ) => (Real.exp_pos _).le)
    (summable_exp_neg_mul_sq hα) (Finset.univ : Finset (BoxCell L 3))).1
  let eqvCell : (↑(Finset.univ : Finset (BoxCell L 3))) ≃ BoxCell L 3 :=
    { toFun := Subtype.val, invFun := fun c => ⟨c, Finset.mem_univ c⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eqv : (BoxCell L 3 → ℤ) ≃ (↑(Finset.univ : Finset (BoxCell L 3)) → ℤ) :=
    { toFun := fun f x => f x.1, invFun := fun f x => f ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine (h.comp_injective eqv.injective).congr fun ρ => ?_
  dsimp only [Function.comp_apply]; rw [← Real.exp_sum]; congr 1
  unfold bDot; rw [Finset.mul_sum]
  exact Fintype.sum_equiv eqvCell _ _ fun x => by dsimp only [eqv, eqvCell, Equiv.coe_fn_mk]; ring

lemma summable_monopoleGasF_weight (L : Fin 4 → ℕ) {α : ℝ} (hα : 0 < α) :
    Summable (fun ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 } =>
      Real.exp (-α * inner ℝ (intToW3 ρ) (intToW3 ρ))) :=
  ((summable_exp_neg_bDot3 L hα).comp_injective Subtype.val_injective).congr fun ρ => by
    rw [inner_w3_eq_bDot]; rfl

lemma monopoleGasF_continuous (L : Fin 4 → ℕ) {α : ℝ} (hα : 0 < α) :
    Continuous (monopoleGasF L α) := by
  refine continuous_tsum (fun ρ => continuous_const.mul (Real.continuous_cos.comp
    (continuous_const.mul (continuous_const.inner continuous_id)))) (summable_monopoleGasF_weight L hα) fun ρ ψ => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

lemma abs_monopoleGasF_le (L : Fin 4 → ℕ) {α : ℝ} (hα : 0 < α) (ψ : W3 L) :
    |monopoleGasF L α ψ| ≤ ∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
      Real.exp (-α * inner ℝ (intToW3 ρ) (intToW3 ρ)) := by
  have hS := summable_monopoleGasF_weight L hα
  have hNorm : ∀ ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
      ‖Real.exp (-α * inner ℝ (intToW3 ρ) (intToW3 ρ)) * Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) ψ)‖ ≤
        Real.exp (-α * inner ℝ (intToW3 ρ) (intToW3 ρ)) := fun ρ => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  exact (norm_tsum_le_tsum_norm (hS.of_nonneg_of_le (fun _ => norm_nonneg _) hNorm)).trans
    ((hS.of_nonneg_of_le (fun _ => norm_nonneg _) hNorm).tsum_le_tsum hNorm hS)

/-- **Strict Positivity of `monopoleGasF L α ψ` for EVERY `ψ : W3 L` and `α > 0`:**
Realizes `monopoleGasF L α ψ` as the Haar integral of a strictly positive Villain product over
dual 4-cell angles `A : BoxCell L 4 → U1` via `villainWeightU1_poisson_expansion`. -/
theorem monopoleGasF_pos (L : Fin 4 → ℕ) {α : ℝ} (hα : 0 < α) (ψ : W3 L) :
    0 < monopoleGasF L α ψ := by
  let μ4 : Measure (BoxCell L 4 → U1) := Measure.pi fun _ : BoxCell L 4 => u1HaarMeasure
  let β' : ℝ := 1 / (2 * α)
  have hβ' : 0 < β' := by positivity
  let lift4 (A : BoxCell L 4 → U1) : BCochain ℝ L 4 := fun q => (AddCircle.equivIco (2 * Real.pi) 0 (A q) : ℝ)
  let θ (A : BoxCell L 4 → U1) (c : BoxCell L 3) : U1 :=
    ((2 * Real.pi * ψ.1.ofLp c + bdAdj ℝ L 3 (lift4 A) c : ℝ) : U1)
  let Φ (A : BoxCell L 4 → U1) : ℝ :=
    ∏ c : BoxCell L 3, Real.sqrt (Real.pi / α) * villainWeightU1 β' (θ A c)
  -- Uniform strictly positive lower bound on `Φ A`.
  have hVilLo : ∀ u : U1, Real.exp (-(β' / 2) * (2 * Real.pi) ^ 2) ≤ villainWeightU1 β' u := fun u => by
    let x := AddCircle.equivIco (2 * Real.pi) 0 u
    have hCoe : u = ((x : ℝ) : U1) := ((AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply u).symm
    rw [hCoe, villainWeightU1_coe, villainWeight]
    refine le_trans ?_ ((summable_villainWeight hβ' (x : ℝ)).le_tsum (0 : ℤ) fun _ _ => (Real.exp_pos _).le)
    simp only [Int.cast_zero, mul_zero, sub_zero]
    refine Real.exp_le_exp.mpr ?_
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hx1 : (x : ℝ) ≤ 2 * Real.pi := by linarith [x.2.2]
    have hSq : (x : ℝ) ^ 2 ≤ (2 * Real.pi) ^ 2 := by nlinarith
    nlinarith
  have hΦLo : ∀ A : BoxCell L 4 → U1,
      (Real.sqrt (Real.pi / α) * Real.exp (-(β' / 2) * (2 * Real.pi) ^ 2)) ^ Fintype.card (BoxCell L 3) ≤ Φ A := fun A => by
    unfold Φ; rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun c _ =>
      mul_le_mul_of_nonneg_left (hVilLo (θ A c)) (Real.sqrt_nonneg _)
  have hEach : ∀ (A : BoxCell L 4 → U1) (c : BoxCell L 3),
      ((Real.sqrt (Real.pi / α) * villainWeightU1 β' (θ A c) : ℝ) : ℂ) =
      ∑' r : ℤ, (Real.exp (-α * (r : ℝ) ^ 2) : ℂ) * u1Char r (θ A c) := fun A c => by
    rw [Complex.ofReal_mul, villainWeightU1_poisson_expansion hβ' (θ A c)]
    have hSq : Real.sqrt (Real.pi / α) * Real.sqrt (1 / (2 * Real.pi * β')) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hEq : (Real.pi / α) * (1 / (2 * Real.pi * β')) = 1 := by unfold β'; field_simp [hα.ne', Real.pi_ne_zero]
      rw [hEq, Real.sqrt_one]
    rw [← mul_assoc, ← Complex.ofReal_mul, hSq, Complex.ofReal_one, one_mul]
    exact tsum_congr fun r => by
      congr 2; unfold β'; have : 2 * (1 / (2 * α)) = 1 / α := by field_simp [hα.ne']
      rw [this]; field_simp [hα.ne']
  have hΦEq : ∀ A : BoxCell L 4 → U1, (Φ A : ℂ) =
      ∑' ρ : BCochain ℤ L 3, (Real.exp (-α * bDot ℝ (fun c => (ρ c : ℝ)) (fun c => (ρ c : ℝ))) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (bDot ℝ (fun c => (ρ c : ℝ)) ψ.1.ofLp : ℂ)) *
        ∏ q : BoxCell L 4, u1Char (bd ℤ L 3 ρ q) (A q) := fun A => by
    unfold Φ; rw [Complex.ofReal_prod]; simp_rw [hEach A]
    rw [(prod_tsum_eq_tsum_pi_int (fun c r => (Real.exp (-α * (r : ℝ) ^ 2) : ℂ) * u1Char r (θ A c))
      (fun c => (summable_exp_neg_mul_sq hα).congr fun r => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]; congr 1; ring)).2]
    refine tsum_congr fun ρ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum]
    have hExp : (∑ c : BoxCell L 3, -α * (ρ c : ℝ) ^ 2) = -α * bDot ℝ (fun c => (ρ c : ℝ)) (fun c => (ρ c : ℝ)) := by
      unfold bDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    have hChar : (∏ c : BoxCell L 3, u1Char (ρ c) (θ A c)) =
        Complex.exp (2 * Real.pi * Complex.I * (bDot ℝ (fun c => (ρ c : ℝ)) ψ.1.ofLp : ℂ)) *
        ∏ q : BoxCell L 4, u1Char (bd ℤ L 3 ρ q) (A q) := by
      have hProdL : (∏ c : BoxCell L 3, u1Char (ρ c) (θ A c)) =
          Complex.exp (Complex.I * (2 * Real.pi * bDot ℝ (fun c => (ρ c : ℝ)) ψ.1.ofLp +
            bDot ℝ (fun c => (ρ c : ℝ)) (bdAdj ℝ L 3 (lift4 A)) : ℂ)) := by
        simp_rw [θ, u1Char_coe]; rw [← Complex.exp_sum]; congr 1
        unfold bDot; rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => by push_cast; ring
      have hProdR : (∏ q : BoxCell L 4, u1Char (bd ℤ L 3 ρ q) (A q)) =
          Complex.exp (Complex.I * (bDot ℝ (bd ℝ L 3 (fun c => (ρ c : ℝ))) (lift4 A) : ℂ)) := by
        have hCoe : ∀ q : BoxCell L 4, u1Char (bd ℤ L 3 ρ q) (A q) =
            Complex.exp (Complex.I * ((bd ℝ L 3 (fun c => (ρ c : ℝ)) q * lift4 A q : ℝ) : ℂ)) := fun q => by
          have hA : A q = ((lift4 A q : ℝ) : U1) := ((AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply (A q)).symm
          rw [hA, u1Char_coe]; congr 1
          have hCast : (bd ℤ L 3 ρ q : ℝ) = bd ℝ L 3 (fun c => (ρ c : ℝ)) q := by
            simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum]
            refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring
          rw [← hCast]; push_cast; ring
        simp_rw [hCoe]; rw [← Complex.exp_sum]; congr 1
        unfold bDot; rw [Complex.ofReal_sum, Finset.mul_sum]
      rw [hProdL, hProdR, ← Complex.exp_add, bDot_bd_eq_bdAdj]; congr 1; push_cast; ring
    rw [hExp, hChar]; ring
  have hSumAll := summable_exp_neg_bDot3 L hα
  have hΦCont : Continuous Φ := by
    have hC : Continuous (fun A : BoxCell L 4 → U1 => (Φ A : ℂ)) := by
      simp_rw [hΦEq]
      refine continuous_tsum (fun ρ => continuous_const.mul (continuous_finsetProd _ fun q _ =>
        (continuous_u1Char _).comp (continuous_apply q))) hSumAll fun ρ A => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show 2 * ↑Real.pi * Complex.I * (bDot ℝ (fun c => (ρ c : ℝ)) ψ.1.ofLp : ℂ) =
          ((2 * Real.pi * bDot ℝ (fun c => (ρ c : ℝ)) ψ.1.ofLp : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, norm_prod, Finset.prod_eq_one fun q _ => norm_u1Char _ _, mul_one]
    exact Complex.continuous_re.comp hC
  have hIntRe : (∫ A : BoxCell L 4 → U1, Φ A ∂μ4) = monopoleGasF L α ψ := by
    have hTermMeas : ∀ ρ : BCochain ℤ L 3, AEStronglyMeasurable (fun A : BoxCell L 4 → U1 =>
        (Real.exp (-α * bDot ℝ (fun c => (ρ c : ℝ)) (fun c => (ρ c : ℝ))) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (bDot ℝ (fun c => (ρ c : ℝ)) ψ.1.ofLp : ℂ)) *
          ∏ q : BoxCell L 4, u1Char (bd ℤ L 3 ρ q) (A q)) μ4 := fun ρ =>
      (Continuous.mul continuous_const (continuous_finsetProd _ fun q _ =>
        (continuous_u1Char _).comp (continuous_apply q))).aestronglyMeasurable
    have hLintTop : (∑' ρ : BCochain ℤ L 3, ∫⁻ A : BoxCell L 4 → U1,
        ‖(Real.exp (-α * bDot ℝ (fun c => (ρ c : ℝ)) (fun c => (ρ c : ℝ))) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (bDot ℝ (fun c => (ρ c : ℝ)) ψ.1.ofLp : ℂ)) *
          ∏ q : BoxCell L 4, u1Char (bd ℤ L 3 ρ q) (A q)‖ₑ ∂μ4) ≠ ⊤ := by
      have hEachL : ∀ ρ : BCochain ℤ L 3,
          (∫⁻ A : BoxCell L 4 → U1, ‖(Real.exp (-α * bDot ℝ (fun c => (ρ c : ℝ)) (fun c => (ρ c : ℝ))) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (bDot ℝ (fun c => (ρ c : ℝ)) ψ.1.ofLp : ℂ)) *
            ∏ q : BoxCell L 4, u1Char (bd ℤ L 3 ρ q) (A q)‖ₑ ∂μ4) =
          ENNReal.ofReal (Real.exp (-α * bDot ℝ (fun c => (ρ c : ℝ)) (fun c => (ρ c : ℝ)))) := fun ρ => by
        simp_rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show 2 * ↑Real.pi * Complex.I * (bDot ℝ (fun c => (ρ c : ℝ)) ψ.1.ofLp : ℂ) =
            ((2 * Real.pi * bDot ℝ (fun c => (ρ c : ℝ)) ψ.1.ofLp : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, norm_prod, Finset.prod_eq_one fun q _ => norm_u1Char _ _, mul_one]
        rw [lintegral_const, measure_univ, mul_one]
      simp_rw [hEachL, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hSumAll]
      exact ENNReal.ofReal_ne_top
    have hIntC : (∫ A : BoxCell L 4 → U1, (Φ A : ℂ) ∂μ4) =
        ∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
          (Real.exp (-α * inner ℝ (intToW3 ρ) (intToW3 ρ)) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) ψ : ℂ)) := by
      simp_rw [hΦEq]; rw [integral_tsum hTermMeas hLintTop]
      have hProj : ∀ ρ : BCochain ℤ L 3,
          (∫ A : BoxCell L 4 → U1, (∏ q : BoxCell L 4, u1Char (bd ℤ L 3 ρ q) (A q)) ∂μ4) =
          if bd ℤ L 3 ρ = 0 then (1 : ℂ) else 0 := fun ρ => by
        rw [integral_fintype_prod_eq_prod (f := fun q u => u1Char (bd ℤ L 3 ρ q) u)]
        simp_rw [integral_u1Char]
        by_cases h0 : bd ℤ L 3 ρ = 0
        · rw [if_pos h0]; exact Finset.prod_eq_one fun q _ => by rw [h0, Pi.zero_apply, if_pos rfl]
        · rw [if_neg h0]
          obtain ⟨q, hq⟩ : ∃ q, bd ℤ L 3 ρ q ≠ 0 := by by_contra h; push Not at h; exact h0 (funext h)
          exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)
      simp_rw [integral_const_mul, hProj, mul_ite, mul_one, mul_zero]
      rw [← tsum_subtype_eq_of_support_subset (s := { ρ : BCochain ℤ L 3 | bd ℤ L 3 ρ = 0 }) (fun ρ hρ => by
        by_contra hNot; exact hρ (if_neg hNot))]
      exact tsum_congr fun ρ => by
        have hρ : bd ℤ L 3 ρ.1 = 0 := ρ.2
        rw [if_pos hρ, inner_w3_eq_bDot, inner_w3_eq_bDot]; rfl
    have hSumP : Summable (fun ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 } =>
        (Real.exp (-α * inner ℝ (intToW3 ρ) (intToW3 ρ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) ψ : ℂ))) := by
      refine Summable.of_norm ((summable_monopoleGasF_weight L hα).congr fun ρ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show 2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) ψ : ℂ) =
          ((2 * Real.pi * inner ℝ (intToW3 ρ) ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hRe := congrArg Complex.re hIntC
    rw [show (∫ A : BoxCell L 4 → U1, (Φ A : ℂ) ∂μ4) = ((∫ A : BoxCell L 4 → U1, Φ A ∂μ4 : ℝ) : ℂ) from integral_ofReal,
      Complex.ofReal_re] at hRe
    rw [hRe, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hSumP, monopoleGasF]
    refine tsum_congr fun ρ => ?_
    change ((Real.exp (-α * inner ℝ (intToW3 ρ) (intToW3 ρ)) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) ψ : ℂ))).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show 2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) ψ : ℂ) =
        ((2 * Real.pi * inner ℝ (intToW3 ρ) ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [← hIntRe]
  have hΦInt : Integrable Φ μ4 := hΦCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace Φ)
  have hConstPos : 0 < (Real.sqrt (Real.pi / α) * Real.exp (-(β' / 2) * (2 * Real.pi) ^ 2)) ^ Fintype.card (BoxCell L 3) := by positivity
  calc 0 < (Real.sqrt (Real.pi / α) * Real.exp (-(β' / 2) * (2 * Real.pi) ^ 2)) ^ Fintype.card (BoxCell L 3) := hConstPos
    _ = ∫ _A : BoxCell L 4 → U1, (Real.sqrt (Real.pi / α) * Real.exp (-(β' / 2) * (2 * Real.pi) ^ 2)) ^ Fintype.card (BoxCell L 3) ∂μ4 := by
        rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ A : BoxCell L 4 → U1, Φ A ∂μ4 := integral_mono (integrable_const _) hΦInt hΦLo

private lemma gauss3_avg_monopoleGasF (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {β : ℝ} (hβ : 0 < β) (ψ : W3 L) :
    (∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L (monopoleAlpha β) (φ + ψ)) /
      (∫ φ : W3 L, gauss3Density L hβ φ) =
    ∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
      Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) ψ) := by
  obtain ⟨hIntG, _, hCosRatio⟩ := gauss3_integrable_and_cos_ratio L hβ
  have hα : 0 < monopoleAlpha β := monopoleAlpha_pos hβ
  let K3 := { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 }
  have hSwap : (∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L (monopoleAlpha β) (φ + ψ)) =
      ∑' ρ : K3, Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ)) *
        ∫ φ : W3 L, gauss3Density L hβ φ * Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (φ + ψ)) := by
    have hPt : ∀ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L (monopoleAlpha β) (φ + ψ) =
        ∑' ρ : K3, gauss3Density L hβ φ *
          (Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ)) *
            Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (φ + ψ))) := fun φ => by
      unfold monopoleGasF; rw [← tsum_mul_left]
    simp_rw [hPt]
    have hMeas : ∀ ρ : K3, AEStronglyMeasurable (fun φ : W3 L => gauss3Density L hβ φ *
        (Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ)) *
          Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (φ + ψ)))) volume := fun ρ =>
      (Continuous.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.inner (monopolePrecOp L hβ).continuous_of_finiteDimensional)))
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
          (continuous_const.inner (continuous_id.add continuous_const)))))).aestronglyMeasurable
    have hTop : (∑' ρ : K3, ∫⁻ φ : W3 L, ‖gauss3Density L hβ φ *
        (Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ)) *
          Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (φ + ψ)))‖ₑ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by have := (gauss3_integrable_and_cos_ratio L hβ).2.1; positivity)
          ((summable_monopoleGasF_weight L hα).mul_right (∫ φ : W3 L, gauss3Density L hβ φ))]
        exact ENNReal.ofReal_ne_top) (ENNReal.tsum_le_tsum fun ρ => by
          have hMeasG : Measurable (fun φ : W3 L => ENNReal.ofReal (gauss3Density L hβ φ)) :=
            (Real.continuous_exp.comp (continuous_const.mul
              (continuous_id.inner (monopolePrecOp L hβ).continuous_of_finiteDimensional))).measurable.ennreal_ofReal
          calc _ ≤ ∫⁻ φ : W3 L, ENNReal.ofReal (Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ))) *
                ENNReal.ofReal (gauss3Density L hβ φ) := lintegral_mono fun φ => by
                rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gauss3Density_pos L hβ φ),
                  abs_of_pos (Real.exp_pos _)]
                have hC := Real.abs_cos_le_one (2 * Real.pi * inner ℝ (intToW3 ρ) (φ + ψ))
                have hGpos := gauss3Density_pos L hβ φ
                have hEpos := Real.exp_pos (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ))
                calc gauss3Density L hβ φ * (Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ)) *
                      |Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (φ + ψ))|)
                    ≤ gauss3Density L hβ φ * (Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ)) * 1) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC hEpos.le) hGpos.le
                  _ = Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ)) * gauss3Density L hβ φ := by ring
            _ = ENNReal.ofReal (Real.exp (-monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ)) *
                  ∫ φ : W3 L, gauss3Density L hβ φ) := by
                rw [lintegral_const_mul _ hMeasG,
                  ← ofReal_integral_eq_lintegral_ofReal hIntG (Filter.Eventually.of_forall fun φ => (gauss3Density_pos L hβ φ).le),
                  ← ENNReal.ofReal_mul (Real.exp_pos _).le])
    rw [integral_tsum hMeas hTop]
    exact tsum_congr fun ρ => by rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  rw [hSwap, ← tsum_div_const]
  refine tsum_congr fun ρ => ?_
  rw [mul_div_assoc, hCosRatio (intToW3 ρ) ψ, ← mul_assoc, ← Real.exp_add]
  congr 2; have hSp := monopole_action_split L β (intToW3 ρ); linarith

/-- Exact Gaussian-average representation of `monopoleExpect L β q S` in terms of `monopoleGasF`. -/
theorem monopoleExpect_eq_gauss3_ratio (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {β : ℝ} (hβ : 0 < β) (q : ℤ) (S : BCochain ℤ L 2) :
    monopoleExpect L β q S =
      (∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L (monopoleAlpha β) (φ + monopolePhaseVec L q S)) /
        (∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L (monopoleAlpha β) φ) := by
  have hPosG := (gauss3_integrable_and_cos_ratio L hβ).2.1
  unfold monopoleExpect
  rw [← gauss3_avg_monopoleGasF L hβ (monopolePhaseVec L q S)]
  have hAvg0 := gauss3_avg_monopoleGasF L hβ 0
  simp only [add_zero, inner_zero_right, mul_zero, Real.cos_zero, mul_one] at hAvg0
  rw [← hAvg0, div_div_div_cancel_right₀ hPosG.ne']

/-- **Pointwise Log-Lower-Bound Transfer (Evenness + 2-Term AM-GM):**
If for some `M : ℝ`, for EVERY `φ : W3 L`,
`-M ≤ (1 / 2) * (Real.log (F(φ + φ_*)) + Real.log (F(-φ + φ_*))) - Real.log (F(φ))`,
then `Real.exp (-M) ≤ monopoleExpect L β q S`. -/
theorem monopoleExpect_ge_of_pointwise_log_bound (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {β : ℝ} (hβ : 0 < β) (q : ℤ) (S : BCochain ℤ L 2) {M : ℝ}
    (hLog : ∀ φ : W3 L, -M ≤
      (1 / 2 : ℝ) * (Real.log (monopoleGasF L (monopoleAlpha β) (φ + monopolePhaseVec L q S)) +
        Real.log (monopoleGasF L (monopoleAlpha β) (-φ + monopolePhaseVec L q S))) -
      Real.log (monopoleGasF L (monopoleAlpha β) φ)) :
    Real.exp (-M) ≤ monopoleExpect L β q S := by
  let α := monopoleAlpha β; let φs := monopolePhaseVec L q S
  have hα : 0 < α := monopoleAlpha_pos hβ
  obtain ⟨hIntG, hPosG, _⟩ := gauss3_integrable_and_cos_ratio L hβ
  let B : ℝ := ∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 }, Real.exp (-α * inner ℝ (intToW3 ρ) (intToW3 ρ))
  have hIntGF : ∀ ψ : W3 L, Integrable (fun φ : W3 L => gauss3Density L hβ φ * monopoleGasF L α (φ + ψ)) volume := fun ψ => by
    refine (hIntG.const_mul B).mono (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall fun φ => ?_)
    · exact (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.inner (monopolePrecOp L hβ).continuous_of_finiteDimensional))).mul
        ((monopoleGasF_continuous L hα).comp (continuous_id.add continuous_const))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss3Density_pos L hβ φ),
        Real.norm_of_nonneg (mul_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) (gauss3Density_pos L hβ φ).le), mul_comm B]
      exact mul_le_mul_of_nonneg_left (abs_monopoleGasF_le L hα _) (gauss3Density_pos L hβ φ).le
  have hIntGF0 : Integrable (fun φ : W3 L => gauss3Density L hβ φ * monopoleGasF L α φ) volume := by
    simpa using hIntGF 0
  have hIntGFneg : Integrable (fun φ : W3 L => gauss3Density L hβ φ * monopoleGasF L α (-φ + φs)) volume := by
    have hMP := Measure.measurePreserving_neg (volume : Measure (W3 L))
    have hEq : (fun φ : W3 L => gauss3Density L hβ φ * monopoleGasF L α (-φ + φs)) =
        fun φ => gauss3Density L hβ (-φ) * monopoleGasF L α (-φ + φs) := funext fun φ => by rw [gauss3Density_neg]
    rw [hEq]; exact (hMP.integrable_comp_emb (MeasurableEquiv.neg (W3 L)).measurableEmbedding).mpr (hIntGF φs)
  have hEvenInt : (∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α (φ + φs)) =
      ∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α (-φ + φs) := by
    have hMP := Measure.measurePreserving_neg (volume : Measure (W3 L))
    rw [← hMP.integral_comp' (f := MeasurableEquiv.neg (W3 L))
      (g := fun φ : W3 L => gauss3Density L hβ φ * monopoleGasF L α (φ + φs))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ => by simp [gauss3Density_neg])
  -- Pointwise 2-term AM-GM: `½ (F(φ + φ_*) + F(-φ + φ_*)) ≥ F(φ) * exp(-M)`.
  have hPtAMGM : ∀ φ : W3 L,
      Real.exp (-M) * (gauss3Density L hβ φ * monopoleGasF L α φ) ≤
      (1 / 2 : ℝ) * (gauss3Density L hβ φ * monopoleGasF L α (φ + φs) +
        gauss3Density L hβ φ * monopoleGasF L α (-φ + φs)) := fun φ => by
    have hp1 := monopoleGasF_pos L hα (φ + φs)
    have hp2 := monopoleGasF_pos L hα (-φ + φs)
    have hp0 := monopoleGasF_pos L hα φ
    have hExpLe : Real.exp (-M) * monopoleGasF L α φ ≤
        Real.sqrt (monopoleGasF L α (φ + φs) * monopoleGasF L α (-φ + φs)) := by
      have h1 := Real.exp_le_exp.mpr (hLog φ)
      have h2 : Real.exp ((1 / 2 : ℝ) * (Real.log (monopoleGasF L α (φ + φs)) + Real.log (monopoleGasF L α (-φ + φs))) -
          Real.log (monopoleGasF L α φ)) * monopoleGasF L α φ =
          Real.sqrt (monopoleGasF L α (φ + φs) * monopoleGasF L α (-φ + φs)) := by
        rw [Real.exp_sub, Real.exp_log hp0, div_mul_cancel₀ _ hp0.ne', ← Real.log_mul hp1.ne' hp2.ne',
          mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos (mul_pos hp1 hp2), Real.sqrt_eq_rpow]
      calc Real.exp (-M) * monopoleGasF L α φ
          ≤ Real.exp ((1 / 2 : ℝ) * (Real.log (monopoleGasF L α (φ + φs)) + Real.log (monopoleGasF L α (-φ + φs))) -
              Real.log (monopoleGasF L α φ)) * monopoleGasF L α φ := mul_le_mul_of_nonneg_right h1 hp0.le
        _ = Real.sqrt (monopoleGasF L α (φ + φs) * monopoleGasF L α (-φ + φs)) := h2
    have hAMGM : Real.sqrt (monopoleGasF L α (φ + φs) * monopoleGasF L α (-φ + φs)) ≤
        (1 / 2 : ℝ) * (monopoleGasF L α (φ + φs) + monopoleGasF L α (-φ + φs)) := by
      have hSq : 0 ≤ (Real.sqrt (monopoleGasF L α (φ + φs)) - Real.sqrt (monopoleGasF L α (-φ + φs))) ^ 2 := sq_nonneg _
      rw [Real.sqrt_mul hp1.le]
      nlinarith [Real.sq_sqrt hp1.le, Real.sq_sqrt hp2.le]
    have hMul := mul_le_mul_of_nonneg_left (hExpLe.trans hAMGM) (gauss3Density_pos L hβ φ).le
    linarith
  have hDenPos : 0 < ∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α φ := by
    have hAvg0 := gauss3_avg_monopoleGasF L hβ 0
    simp only [add_zero, inner_zero_right, mul_zero, Real.cos_zero, mul_one] at hAvg0
    have hSumPos : 0 < ∑' ρ : { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 },
        Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) :=
      lt_of_lt_of_le (Real.exp_pos _) ((summable_monopole_weight L hβ).le_tsum ⟨0, map_zero _⟩ fun _ _ => (Real.exp_pos _).le)
    rw [div_eq_iff hPosG.ne'] at hAvg0
    rw [show α = monopoleAlpha β from rfl, hAvg0]; exact mul_pos hSumPos hPosG
  rw [monopoleExpect_eq_gauss3_ratio L hβ q S, le_div_iff₀ hDenPos]
  calc Real.exp (-M) * ∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α φ
      = ∫ φ : W3 L, Real.exp (-M) * (gauss3Density L hβ φ * monopoleGasF L α φ) := (integral_const_mul _ _).symm
    _ ≤ ∫ φ : W3 L, (1 / 2 : ℝ) * (gauss3Density L hβ φ * monopoleGasF L α (φ + φs) +
          gauss3Density L hβ φ * monopoleGasF L α (-φ + φs)) :=
        integral_mono (hIntGF0.const_mul _) (((hIntGF φs).add hIntGFneg).const_mul _) hPtAMGM
    _ = (1 / 2 : ℝ) * ((∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α (φ + φs)) +
          ∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α (-φ + φs)) := by
        rw [integral_const_mul, integral_add (hIntGF φs) hIntGFneg]
    _ = ∫ φ : W3 L, gauss3Density L hβ φ * monopoleGasF L α (φ + φs) := by rw [← hEvenInt]; ring

end MonopoleGas

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
