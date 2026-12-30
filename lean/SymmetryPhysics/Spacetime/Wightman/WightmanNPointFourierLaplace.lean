/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.WightmanNPointFourierLaplaceSchwartz
import SymmetryPhysics.Spacetime.Wightman.WightmanNPointTube

/-!
# `n`-Point Fourier–Laplace Forward-Tube Holomorphy, Covariance, and Wightman Bridges

Proves the `n`-point Fourier–Laplace forward-tube holomorphy theorem from the Wightman spectral
condition for arbitrary `m : ℕ` difference variables on `WightmanTube.ForwardTube m`:

1. **Forward-Tube Holomorphy & Boundary Continuity (`differentiableOn_nPointLaplaceWightman`,
   `continuousOn_nPointLaplaceWightman`):** For any Laplace-tempered (in particular, polynomially
   tempered or Lebesgue) measure `μ` supported on `(V̄₊)^m` and polynomially-bounded density `f`,
   `nPointLaplaceWightman m μ f` is Fréchet holomorphic on `ForwardTube m`; when `f` is `L¹(μ)`,
   it is continuous on `ClosedForwardTube m` and equals the Minkowski Fourier transform on `(ℝ⁴)^m`.
2. **Real `SL(2, ℂ)` Invariance & Spinor Covariance (`nPointLaplaceWightman_sl2c_invariant`,
   `nPointLaplaceWightman_sl2c_covariant`):** Real Lorentz invariance/covariance of `(μ, f)` yields
   real `SL(2, ℂ)` invariance/covariance of `nPointLaplaceWightman` on `ForwardTube m`.
3. **Bridges to `WightmanNPointTube` & `ReehSchlieder4D`:** Discharges the forward-tube holomorphy
   and covariance hypotheses of `bhw_extend_scalar_of_path_connected`,
   `bhw_extend_of_real_sl2c_and_path_connected`, `forwardTube_bhw_cpt_wightman_equiv`, and
   `reeh_schlieder_wightman_cyclicity`.
4. **Concrete Non-Vacuous `m = 2` Witnesses (`twoPointConeW_witness`):** Nonzero, non-constant,
   real-`SL(2, ℂ)`-invariant Lebesgue spectral transform on `(V̄₊)²` (with Schwartz distributional
   boundary values and local complex covariance), plus `L¹` continuous-boundary exponential witness.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

/-! ### Section 1: Forward-Tube Holomorphy and Boundary Continuity -/

lemma nPointLaplaceWightman_eq_fourierLaplace (m : ℕ) (μ : Measure (Fin m → Momentum))
    (f : (Fin m → Momentum) → ℂ) :
    nPointLaplaceWightman m μ f = fourierLaplace m μ f := rfl

/-- **`n`-Point Fourier–Laplace Forward-Tube Holomorphy Theorem:** For any Laplace-tempered
measure `μ` supported on `(V̄₊)^m` and polynomially-bounded measurable density `f`,
`nPointLaplaceWightman m μ f` is Fréchet holomorphic (`DifferentiableOn ℂ`) on `ForwardTube m`. -/
theorem differentiableOn_nPointLaplaceWightman {m : ℕ} {μ : Measure (Fin m → Momentum)}
    {f : (Fin m → Momentum) → ℂ} (hμ : IsLaplaceTemperedSpectral m μ)
    (hf : IsPolyBoundedDensity μ f) :
    DifferentiableOn ℂ (nPointLaplaceWightman m μ f) (Spacetime.WightmanTube.ForwardTube m) := by
  intro z₀ hz₀
  have hsupp := hμ.1
  have htemp := hμ.2
  rcases hf with ⟨hmeas, C, hC, N, hbd⟩
  have hae_supp : ∀ᵐ p ∂μ, p ∈ ClosedForwardConeConfig m := by rwa [ae_iff]
  obtain ⟨r, hr, δ, hδ, _, hdecay⟩ := exists_forwardTube_ball_decay hz₀
  let Llin : (Fin m → Momentum) →ₗ[ℝ] ((Fin m → (Fin 4 → ℂ)) →L[ℂ] ℂ) :=
    { toFun := fun p => LinearMap.toContinuousLinearMap
        { toFun := fun h => I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (h k)
          map_add' := fun _ _ => by
            rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
            exact Finset.sum_congr rfl fun _ _ => by simp [minkowskiBilinC]; ring
          map_smul' := fun c h => by
            simp only [RingHom.id_apply, smul_eq_mul]
            calc I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) ((c • h) k)
                = I * ∑ k : Fin m, c * minkowskiBilinC (ofRealVec (p k)) (h k) := by
                  congr 1; exact Finset.sum_congr rfl fun _ _ => by simp [minkowskiBilinC]; ring
              _ = c * (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (h k)) := by
                  rw [← Finset.mul_sum]; ring }
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by
        change I * ∑ k : Fin m, _ = I * _ + I * _; rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
        exact Finset.sum_congr rfl fun _ _ => by simp [minkowskiBilinC, ofRealVec]; ring
      map_smul' := fun c p => ContinuousLinearMap.ext fun h => by
        change I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (c • p k)) (h k) =
          (c : ℂ) * (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (h k))
        calc I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (c • p k)) (h k)
            = I * ∑ k : Fin m, (c : ℂ) * minkowskiBilinC (ofRealVec (p k)) (h k) := by
              congr 1; exact Finset.sum_congr rfl fun _ _ => by simp [minkowskiBilinC, ofRealVec]; ring
          _ = (c : ℂ) * (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (h k)) := by
              rw [← Finset.mul_sum]; ring }
  have hL_norm : ∀ p : Fin m → Momentum, ‖Llin p‖ ≤ 4 * ∑ k : Fin m, ‖p k‖ := fun p => by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _)) fun h => ?_
    change ‖I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (h k)‖ ≤ _
    rw [norm_mul, Complex.norm_I, one_mul, Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hhk (μ : Fin 4) : ‖h k μ‖ ≤ ‖h‖ := (norm_le_pi_norm (h k) μ).trans (norm_le_pi_norm h k)
    have hpk (μ : Fin 4) : ‖(p k μ : ℂ)‖ ≤ ‖p k‖ := by
      rw [Complex.norm_real]; exact norm_le_pi_norm (p k) μ
    have htri : ‖minkowskiBilinC (ofRealVec (p k)) (h k)‖ ≤
        ‖(p k 0 : ℂ) * h k 0‖ + ‖(p k 1 : ℂ) * h k 1‖ +
        ‖(p k 2 : ℂ) * h k 2‖ + ‖(p k 3 : ℂ) * h k 3‖ := by
      unfold minkowskiBilinC ofRealVec
      linarith [norm_sub_le ((p k 0 : ℂ) * h k 0 - (p k 1 : ℂ) * h k 1 - (p k 2 : ℂ) * h k 2) ((p k 3 : ℂ) * h k 3),
        norm_sub_le ((p k 0 : ℂ) * h k 0 - (p k 1 : ℂ) * h k 1) ((p k 2 : ℂ) * h k 2),
        norm_sub_le ((p k 0 : ℂ) * h k 0) ((p k 1 : ℂ) * h k 1)]
    have hle : ‖(p k 0 : ℂ) * h k 0‖ + ‖(p k 1 : ℂ) * h k 1‖ +
        ‖(p k 2 : ℂ) * h k 2‖ + ‖(p k 3 : ℂ) * h k 3‖ ≤ 4 * ‖p k‖ * ‖h‖ := by
      simp only [norm_mul]
      linarith [mul_le_mul (hpk 0) (hhk 0) (norm_nonneg _) (norm_nonneg _),
        mul_le_mul (hpk 1) (hhk 1) (norm_nonneg _) (norm_nonneg _),
        mul_le_mul (hpk 2) (hhk 2) (norm_nonneg _) (norm_nonneg _),
        mul_le_mul (hpk 3) (hhk 3) (norm_nonneg _) (norm_nonneg _)]
    exact htri.trans hle
  let Mbound : ℝ := 4 * C * ((Nat.factorial (N + 1) : ℝ) * Real.exp (δ / 2) / (δ / 2) ^ (N + 1))
  let K : (Fin m → (Fin 4 → ℂ)) → (Fin m → Momentum) → ℂ := fun z p => f p * Complex.exp (Llin p z)
  let K' : (Fin m → (Fin 4 → ℂ)) → (Fin m → Momentum) → ((Fin m → (Fin 4 → ℂ)) →L[ℂ] ℂ) :=
    fun z p => K z p • Llin p
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (F := K) (F' := K')
    (bound := fun p => Mbound * Real.exp (-(δ / 2) * ∑ k : Fin m, ‖p k‖))
    (x₀ := z₀) (s := Metric.ball z₀ r) (Metric.ball_mem_nhds z₀ hr)
    (Filter.Eventually.of_forall fun z => hmeas.mul (continuous_exp_sum_minkowskiBilinC_p z).aestronglyMeasurable)
    (integrable_nPointLaplaceWightman_integrand hμ ⟨hmeas, C, hC, N, hbd⟩ hz₀)
    ((hmeas.mul (continuous_exp_sum_minkowskiBilinC_p z₀).aestronglyMeasurable).smul
      (LinearMap.continuous_of_finiteDimensional Llin).aestronglyMeasurable)
    (by
      filter_upwards [hae_supp, hbd] with p hp hfp z hz
      simp only [K', K, norm_smul, norm_mul]
      have hS : 0 ≤ ∑ k : Fin m, ‖p k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hexp : ‖Complex.exp (Llin p z)‖ ≤ Real.exp (-δ * ∑ k : Fin m, ‖p k‖) :=
        (hdecay z hz p hp).2
      have hsplit : Real.exp (-δ * ∑ k : Fin m, ‖p k‖) =
          Real.exp (-(δ / 2) * ∑ k : Fin m, ‖p k‖) * Real.exp (-(δ / 2) * ∑ k : Fin m, ‖p k‖) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpoly := poly_mul_exp_neg_le (half_pos hδ) hS (N + 1)
      calc ‖f p‖ * ‖Complex.exp (Llin p z)‖ * ‖Llin p‖
          ≤ (C * (1 + ∑ k : Fin m, ‖p k‖) ^ N) * Real.exp (-δ * ∑ k : Fin m, ‖p k‖) *
              (4 * ∑ k : Fin m, ‖p k‖) :=
            mul_le_mul (mul_le_mul hfp hexp (norm_nonneg _) (by positivity))
              (hL_norm p) (norm_nonneg _) (by positivity)
        _ ≤ (C * (1 + ∑ k : Fin m, ‖p k‖) ^ N) * Real.exp (-δ * ∑ k : Fin m, ‖p k‖) *
              (4 * (1 + ∑ k : Fin m, ‖p k‖)) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 4 * C * ((1 + ∑ k : Fin m, ‖p k‖) ^ (N + 1) * Real.exp (-(δ / 2) * ∑ k : Fin m, ‖p k‖)) *
              Real.exp (-(δ / 2) * ∑ k : Fin m, ‖p k‖) := by rw [hsplit, pow_succ]; ring
        _ ≤ Mbound * Real.exp (-(δ / 2) * ∑ k : Fin m, ‖p k‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (by positivity))
              (Real.exp_pos _).le)
    ((htemp (δ / 2) (half_pos hδ)).const_mul Mbound)
    (Filter.Eventually.of_forall fun p z _ => by
      simpa [K', K, smul_smul] using
        ((Complex.hasDerivAt_exp (Llin p z)).comp_hasFDerivAt z (Llin p).hasFDerivAt).const_mul (f p))).differentiableAt.differentiableWithinAt

/-- Holomorphy on `ForwardTube m` specialized to polynomially-tempered spectral measures
(including Lebesgue measure on `(V̄₊)^m`). -/
theorem differentiableOn_nPointLaplaceWightman_of_polyTempered {m : ℕ}
    {μ : Measure (Fin m → Momentum)} {f : (Fin m → Momentum) → ℂ}
    (hμ : IsPolyTemperedSpectral m μ) (hf : IsPolyBoundedDensity μ f) :
    DifferentiableOn ℂ (nPointLaplaceWightman m μ f) (Spacetime.WightmanTube.ForwardTube m) :=
  differentiableOn_nPointLaplaceWightman hμ.toLaplaceTempered hf

/-- Continuous boundary value on `ClosedForwardTube m` when `f` is `L¹(μ)`. -/
theorem continuousOn_nPointLaplaceWightman {m : ℕ} {μ : Measure (Fin m → Momentum)}
    {f : (Fin m → Momentum) → ℂ} (hsupp : μ (ClosedForwardConeConfig m)ᶜ = 0)
    (hf : Integrable f μ) :
    ContinuousOn (nPointLaplaceWightman m μ f) (ClosedForwardTube m) :=
  fourierLaplace_continuousOn_closedForwardTube hsupp hf

/-! ### Section 2: Real `SL(2, ℂ)` Lorentz Invariance and Spinor Covariance -/

private lemma minkowskiBilinC_real_sl2c (A : SL2C) (p : Momentum) (z : Fin 4 → ℂ) :
    minkowskiBilinC (ofRealVec (sl2Act A p))
      ((sl2cPairToComplexLorentz (A, sl2cConj A)).val *ᵥ z) =
      minkowskiBilinC (ofRealVec p) z := by
  have hof : ofRealVec (sl2Act A p) =
      (sl2cPairToComplexLorentz (A, sl2cConj A)).val *ᵥ ofRealVec p := by
    have h := congr_fun (complexLorentzActConfig_ofReal_sl2Act A (fun _ : Fin 1 => p)) 0
    simpa [complexLorentzActConfig, ofRealConfig] using h.symm
  rw [hof]
  exact complexLorentz_preserves_bilin (sl2cPairToComplexLorentz (A, sl2cConj A)) (ofRealVec p) z

/-- **Real `SL(2, ℂ)` Lorentz Invariance (Scalar):** If `μ` and `f` are invariant under
`p ↦ sl2ActConfig A p`, then `nPointLaplaceWightman m μ f` is invariant under
`sl2cPairToComplexLorentz (A, sl2cConj A)` everywhere on `(ℂ⁴)^m`. -/
theorem nPointLaplaceWightman_sl2c_invariant {m : ℕ} {μ : Measure (Fin m → Momentum)}
    {f : (Fin m → Momentum) → ℂ} (A : SL2C)
    (hμ_inv : Measure.map (sl2ActConfig A) μ = μ) (hmeas : AEStronglyMeasurable f μ)
    (hf_inv : ∀ᵐ p ∂μ, f (sl2ActConfig A p) = f p) (z : Fin m → (Fin 4 → ℂ)) :
    nPointLaplaceWightman m μ f
        (complexLorentzActConfig (sl2cPairToComplexLorentz (A, sl2cConj A)) z) =
      nPointLaplaceWightman m μ f z := by
  unfold nPointLaplaceWightman
  have hmeas_act : Measurable (sl2ActConfig (m := m) A) := (continuous_sl2ActConfig A).measurable
  have hchg := integral_map (μ := μ) (f := fun p : Fin m → Momentum =>
      f p * Complex.exp (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k))
        (complexLorentzActConfig (sl2cPairToComplexLorentz (A, sl2cConj A)) z k)))
    hmeas_act.aemeasurable (by
      rw [hμ_inv]
      exact hmeas.mul (continuous_exp_sum_minkowskiBilinC_p
        (complexLorentzActConfig (sl2cPairToComplexLorentz (A, sl2cConj A)) z)).aestronglyMeasurable)
  rw [hμ_inv] at hchg
  rw [hchg]
  refine integral_congr_ae ?_
  filter_upwards [hf_inv] with p hp
  rw [hp]
  congr 3
  exact Finset.sum_congr rfl fun k _ => minkowskiBilinC_real_sl2c A (p k) (z k)

/-- **Real `SL(2, ℂ)` Spinor Covariance:** If `μ` is `SL(2, ℂ)`-invariant and the spinor spectral
density `f` transforms in `ρ.holoRep (realSL2CEmbed A)`, then `nPointLaplaceWightman m μ (f ·)`
transforms covariantly under `sl2cPairActConfig (realSL2CEmbed A)` on `ForwardTube m`. -/
theorem nPointLaplaceWightman_sl2c_covariant {d m : ℕ} {ρ : SpinorRep d}
    {μ : Measure (Fin m → Momentum)} {f : (Fin (m + 1) → Fin d) → (Fin m → Momentum) → ℂ}
    (hμ : IsLaplaceTemperedSpectral m μ) (hf : ∀ α, IsPolyBoundedDensity μ (f α))
    (A : SL2C) (hμ_inv : Measure.map (sl2ActConfig A) μ = μ)
    (hcov : ∀ α, ∀ᵐ p ∂μ, f α (sl2ActConfig A p) =
      ∑ β : Fin (m + 1) → Fin d,
        (∏ k : Fin (m + 1), ρ.holoRep (realSL2CEmbed A) (α k) (β k)) * f β p)
    (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    nPointLaplaceWightman m μ (f α) (sl2cPairActConfig (realSL2CEmbed A) z) =
      spinorProdAction ρ (realSL2CEmbed A) (fun β => nPointLaplaceWightman m μ (f β)) α z := by
  have hact_eq : sl2cPairActConfig (realSL2CEmbed A) z =
      complexLorentzActConfig (sl2cPairToComplexLorentz (A, sl2cConj A)) z := by
    rw [sl2cPairActConfig_real, sl2cPairToComplexLorentz_real]
  rw [hact_eq]
  unfold nPointLaplaceWightman spinorProdAction
  have hmeas_act : Measurable (sl2ActConfig (m := m) A) := (continuous_sl2ActConfig A).measurable
  have hchg := integral_map (μ := μ) (f := fun p : Fin m → Momentum =>
      f α p * Complex.exp (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k))
        (complexLorentzActConfig (sl2cPairToComplexLorentz (A, sl2cConj A)) z k)))
    hmeas_act.aemeasurable (by
      rw [hμ_inv]
      exact (hf α).1.mul (continuous_exp_sum_minkowskiBilinC_p
        (complexLorentzActConfig (sl2cPairToComplexLorentz (A, sl2cConj A)) z)).aestronglyMeasurable)
  rw [hμ_inv] at hchg
  rw [hchg]
  have heq : (∫ p : Fin m → Momentum,
      f α (sl2ActConfig A p) * Complex.exp (I * ∑ k : Fin m,
        minkowskiBilinC (ofRealVec (sl2ActConfig A p k))
          (complexLorentzActConfig (sl2cPairToComplexLorentz (A, sl2cConj A)) z k)) ∂μ) =
      ∫ p : Fin m → Momentum,
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), ρ.holoRep (realSL2CEmbed A) (α k) (β k)) *
            (f β p * Complex.exp (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (z k))) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hcov α] with p hp
    rw [hp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_assoc]
    congr 4
    exact Finset.sum_congr rfl fun k _ => minkowskiBilinC_real_sl2c A (p k) (z k)
  rw [heq, integral_finsetSum _ fun β _ =>
    (integrable_nPointLaplaceWightman_integrand hμ (hf β) hz).const_mul _]
  exact Finset.sum_congr rfl fun β _ => integral_const_mul _ _

/-! ### Section 3: Bridges to `WightmanNPointTube` and `ReehSchlieder4D` -/

/-- **Bridge to Scalar BHW Continuation (`WightmanNPointTube`):** Any real-`SL(2, ℂ)`-invariant
Laplace-tempered `m`-point spectral measure + polynomially-bounded density extends holomorphically
and `SL(2, ℂ) × SL(2, ℂ)`-invariantly to `ExtendedTube m` (given fiber path-connectedness). -/
theorem nPointLaplaceWightman_bhw_extend_scalar {m : ℕ} {μ : Measure (Fin m → Momentum)}
    {f : (Fin m → Momentum) → ℂ} (hμ : IsLaplaceTemperedSpectral m μ)
    (hf : IsPolyBoundedDensity μ f)
    (hμ_inv : ∀ A : SL2C, Measure.map (sl2ActConfig A) μ = μ)
    (hf_inv : ∀ A : SL2C, ∀ᵐ p ∂μ, f (sl2ActConfig A p) = f p)
    (hconn : ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, IsPathConnected (sl2cForwardFiber m z)) :
    let W := nPointLaplaceWightman m μ f
    let W_ext := bhwExtendScalar W
    DifferentiableOn ℂ W_ext (Spacetime.WightmanTube.ExtendedTube m) ∧
    (∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W_ext z = W z) ∧
    (∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      W_ext (sl2cPairActConfig g z) = W_ext z) ∧
    (∀ W' : (Fin m → (Fin 4 → ℂ)) → ℂ,
      DifferentiableOn ℂ W' (Spacetime.WightmanTube.ExtendedTube m) →
      (∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W' z = W z) →
      ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' z = W_ext z) :=
  bhw_extend_scalar_of_path_connected (differentiableOn_nPointLaplaceWightman hμ hf)
    (fun A z _ => by
      rw [← sl2cPairToComplexLorentz_real]
      exact nPointLaplaceWightman_sl2c_invariant A (hμ_inv A) hf.1 (hf_inv A) z)
    hconn

/-- **Bridge to Spinor BHW Continuation (`WightmanNPointTube`):** Any real-`SL(2, ℂ)`-covariant
spinor spectral density with Laplace-tempered measure extends uniquely to `ExtendedTube m`. -/
theorem nPointLaplaceWightman_bhw_extend_spinor {d m : ℕ} {ρ : SpinorRep d}
    (hρ : IsHolomorphicSpinorRep ρ) {μ : Measure (Fin m → Momentum)}
    {f : (Fin (m + 1) → Fin d) → (Fin m → Momentum) → ℂ}
    (hμ : IsLaplaceTemperedSpectral m μ) (hf : ∀ α, IsPolyBoundedDensity μ (f α))
    (hμ_inv : ∀ A : SL2C, Measure.map (sl2ActConfig A) μ = μ)
    (hcov : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d), ∀ᵐ p ∂μ, f α (sl2ActConfig A p) =
      ∑ β : Fin (m + 1) → Fin d,
        (∏ k : Fin (m + 1), ρ.holoRep (realSL2CEmbed A) (α k) (β k)) * f β p)
    (hconn : ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, IsPathConnected (sl2cForwardFiber m z)) :
    let W := fun α => nPointLaplaceWightman m μ (f α)
    let W_ext := bhwExtendSpinor ρ W
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, ∀ g ∈ sl2cForwardFiber m z, ∀ α,
      W_ext α z = spinorProdAction ρ g⁻¹ W α (sl2cPairActConfig g z)) ∧
    (∀ α, DifferentiableOn ℂ (W_ext α) (Spacetime.WightmanTube.ExtendedTube m)) ∧
    (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W_ext α z = W α z) ∧
    (∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      ∀ α, W_ext α (sl2cPairActConfig g z) = spinorProdAction ρ g W_ext α z) ∧
    (∀ W' : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ,
      (∀ α, DifferentiableOn ℂ (W' α) (Spacetime.WightmanTube.ExtendedTube m)) →
      (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W' α z = W α z) →
      ∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' α z = W_ext α z) :=
  bhw_extend_of_real_sl2c_and_path_connected hρ
    (fun α => differentiableOn_nPointLaplaceWightman hμ (hf α))
    (fun A α _ hz => nPointLaplaceWightman_sl2c_covariant hμ hf A (hμ_inv A) (hcov A) α hz)
    hconn

/-- **Bridge to `ReehSchlieder4D`:** Direct discharge of `reeh_schlieder_wightman_cyclicity`
from difference-variable `nPointLaplaceWightman` representations of shifted `n`-point vacuum
correlations in `shiftGapConfig a = (a_0, a_1 - a_0, …, a_{n-1} - a_{n-2})`. -/
theorem reeh_schlieder_wightman_cyclicity_of_laplace {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : WightmanField4D ρ H) {𝒪 : Set Momentum}
    (hfl : ∀ (Ψ : H) (n : ℕ) (α : Fin n → Fin d) (f : Fin n → TestFn4D),
      (∀ k, Function.support (f k) ⊆ 𝒪) →
      ∃ (μ : Measure (Fin n → Momentum)) (g : (Fin n → Momentum) → ℂ),
        μ (ClosedForwardConeConfig n)ᶜ = 0 ∧ Integrable g μ ∧
        ∀ a : Fin n → Momentum,
          ⟪Ψ, ((List.ofFn fun k => (α k, poincareTestAct (poincareTrans (a k)) (f k))).foldr
            (fun p u => F.field p.1 p.2 u) ⟨F.Ω, F.Ω_mem_domain⟩ : F.domain).1⟫_ℂ =
          nPointLaplaceWightman n μ g (ofRealConfig (shiftGapConfig a)))
    (hglob_dense : Dense (Submodule.span ℂ
      { v : H | ∃ (n : ℕ) (α : Fin n → Fin d) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
        (∀ k, Function.support (f k) ⊆ 𝒪) ∧
        (∃ ε > 0, ∀ k, ∀ b : Momentum, ‖b‖ < ε → Function.support (poincareTestAct (poincareTrans b) (f k)) ⊆ 𝒪) ∧
        v = ((List.ofFn fun k => (α k, poincareTestAct (poincareTrans (a k)) (f k))).foldr
          (fun p u => F.field p.1 p.2 u) ⟨F.Ω, F.Ω_mem_domain⟩ : F.domain).1 } : Set H)) :
    Dense (Submodule.span ℂ (localFieldMonomials F 𝒪) : Set H) :=
  reeh_schlieder_wightman_cyclicity F hfl hglob_dense

/-! ### Section 4: Concrete Non-Vacuous `m = 2` Witnesses -/

/-- Explicit `m = 2` Lorentz-invariant Lebesgue spectral transform on `(V̄₊)²` (polynomially
tempered, non-`L¹`, holomorphic on `ForwardTube 2`). -/
def twoPointConeW (z : Fin 2 → (Fin 4 → ℂ)) : ℂ :=
  nPointLaplaceWightman 2 (volume.restrict (ClosedForwardConeConfig 2)) (fun _ => 1) z

/-- Explicit `m = 2` `L¹` exponential spectral transform on `(V̄₊)²` (holomorphic on `ForwardTube 2`
and continuous on `ClosedForwardTube 2`). -/
def twoPointExpW (z : Fin 2 → (Fin 4 → ℂ)) : ℂ :=
  nPointLaplaceWightman 2 (volume.restrict (ClosedForwardConeConfig 2))
    (fun p => ((Real.exp (-(p 0 0 + p 1 0)) : ℝ) : ℂ)) z

private def coneTestBox2 : Set (Fin 2 → Momentum) :=
  { p | ∀ k : Fin 2, p k 0 ∈ Set.Ioo (1 : ℝ) 2 ∧ p k 1 ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ∧
    p k 2 ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ∧ p k 3 ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) }

private lemma coneTestBox2_subset : coneTestBox2 ⊆ ClosedForwardConeConfig 2 := by
  intro p hp k
  rcases hp k with ⟨⟨h0l, _⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩⟩
  refine ⟨by linarith, ?_⟩
  simp only [minkowskiQuad]
  nlinarith

private lemma coneTestBox2_open_nonempty : IsOpen coneTestBox2 ∧ coneTestBox2.Nonempty := by
  have hopen : IsOpen coneTestBox2 := by
    rw [show coneTestBox2 = ⋂ k : Fin 2,
      ((fun p : Fin 2 → Momentum => p k 0) ⁻¹' Set.Ioo 1 2) ∩
      ((fun p : Fin 2 → Momentum => p k 1) ⁻¹' Set.Ioo (-(1 / 4)) (1 / 4)) ∩
      ((fun p : Fin 2 → Momentum => p k 2) ⁻¹' Set.Ioo (-(1 / 4)) (1 / 4)) ∩
      ((fun p : Fin 2 → Momentum => p k 3) ⁻¹' Set.Ioo (-(1 / 4)) (1 / 4)) by
      ext p; simp [coneTestBox2, and_assoc]]
    exact isOpen_iInter_of_finite fun k =>
      (((isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))).inter
        (isOpen_Ioo.preimage (by fun_prop))).inter (isOpen_Ioo.preimage (by fun_prop))
  refine ⟨hopen, ⟨fun _ => ![3 / 2, 0, 0, 0], fun _ => ?_⟩⟩
  simp; norm_num

private lemma twoPointConeW_imag_val (t : ℝ) (ht : 0 < t) :
    (twoPointConeW (fun _ => ![(t : ℂ) * I, 0, 0, 0])).re =
      ∫ p : Fin 2 → Momentum, Real.exp (-t * (p 0 0 + p 1 0))
        ∂(volume.restrict (ClosedForwardConeConfig 2)) := by
  have hμ := (isPolyTemperedSpectral_volume_restrict 2).toLaplaceTempered
  have hf : IsPolyBoundedDensity (volume.restrict (ClosedForwardConeConfig 2)) (fun _ => (1 : ℂ)) :=
    ⟨aestronglyMeasurable_const, 1, zero_le_one, 0, ae_of_all _ fun _ => by simp⟩
  have hzt : (fun _ : Fin 2 => ![(t : ℂ) * I, 0, 0, 0]) ∈ Spacetime.WightmanTube.ForwardTube 2 :=
    fun _ => ⟨by simp [imVec, ht], by simp [imVec, minkowskiQuad]; positivity⟩
  have hint := integrable_nPointLaplaceWightman_integrand hμ hf hzt
  unfold twoPointConeW nPointLaplaceWightman
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hexp : Complex.exp (I * ∑ k : Fin 2, minkowskiBilinC (ofRealVec (p k)) ![(t : ℂ) * I, 0, 0, 0]) =
      ((Real.exp (-t * (p 0 0 + p 1 0)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1
    simp [Fin.sum_univ_two, minkowskiBilinC, ofRealVec]
    linear_combination (t : ℂ) * ((p 0 0 : ℂ) + (p 1 0 : ℂ)) * Complex.I_sq
  dsimp only
  rw [one_mul, hexp, Complex.reCLM_apply, Complex.ofReal_re]

/-- **Concrete Non-Vacuous `m = 2` Witness:** `twoPointConeW` (Lebesgue spectral weight on
`(V̄₊)²`) is holomorphic on `ForwardTube 2`, strictly real-`SL(2, ℂ)`-invariant (hence obeys
`HasLocalComplexCovariance`), has Schwartz distributional boundary values along every `η ∈ (V₊)²`,
is nonzero and non-constant on `ForwardTube 2`; and `twoPointExpW` is additionally `L¹` and
continuous on `ClosedForwardTube 2`. -/
theorem twoPointConeW_witness :
    DifferentiableOn ℂ twoPointConeW (Spacetime.WightmanTube.ForwardTube 2) ∧
    (∀ (A : SL2C) (z : Fin 2 → (Fin 4 → ℂ)),
      twoPointConeW (complexLorentzActConfig (sl2cPairToComplexLorentz (A, sl2cConj A)) z) =
        twoPointConeW z) ∧
    HasLocalComplexCovariance scalarSpinorRep (fun (_ : Fin 3 → Fin 1) => twoPointConeW) ∧
    (∀ (η : Fin 2 → Momentum), (∀ k, η k ∈ Spacetime.WightmanTube.ForwardCone) →
      ∀ φ : SchwartzMap (Fin 2 → Momentum) ℂ,
        Tendsto (fun ε : ℝ => ∫ x, φ x * twoPointConeW (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η))
          (𝓝[>] (0 : ℝ))
          (𝓝 (∫ p, nPointMinkFourierPos 2 φ p ∂(volume.restrict (ClosedForwardConeConfig 2))))) ∧
    twoPointConeW (fun _ => ![I, 0, 0, 0]) ≠ 0 ∧
    twoPointConeW (fun _ => ![I, 0, 0, 0]) ≠ twoPointConeW (fun _ => ![(2 : ℂ) * I, 0, 0, 0]) ∧
    DifferentiableOn ℂ twoPointExpW (Spacetime.WightmanTube.ForwardTube 2) ∧
    ContinuousOn twoPointExpW (ClosedForwardTube 2) := by
  let μ₂ : Measure (Fin 2 → Momentum) := volume.restrict (ClosedForwardConeConfig 2)
  have hμ_poly : IsPolyTemperedSpectral 2 μ₂ := isPolyTemperedSpectral_volume_restrict 2
  have hμ_lap : IsLaplaceTemperedSpectral 2 μ₂ := hμ_poly.toLaplaceTempered
  have hf1 : IsPolyBoundedDensity μ₂ (fun _ => (1 : ℂ)) :=
    ⟨aestronglyMeasurable_const, 1, zero_le_one, 0, ae_of_all _ fun _ => by simp⟩
  have hdiff1 : DifferentiableOn ℂ twoPointConeW (Spacetime.WightmanTube.ForwardTube 2) :=
    differentiableOn_nPointLaplaceWightman hμ_lap hf1
  have hinv1 : ∀ (A : SL2C) (z : Fin 2 → (Fin 4 → ℂ)),
      twoPointConeW (complexLorentzActConfig (sl2cPairToComplexLorentz (A, sl2cConj A)) z) =
        twoPointConeW z := fun A z =>
    nPointLaplaceWightman_sl2c_invariant A (measure_map_sl2ActConfig_volume_restrict A)
      aestronglyMeasurable_const (ae_of_all _ fun _ => rfl) z
  have hloc1 : HasLocalComplexCovariance scalarSpinorRep (fun (_ : Fin 3 → Fin 1) => twoPointConeW) :=
    hasLocalComplexCovariance_of_real_sl2c isHolomorphicSpinorRep_scalar (fun _ => hdiff1)
      (fun A _ z _ => by
        rw [sl2cPairActConfig_real, spinorProdAction_scalar, ← sl2cPairToComplexLorentz_real]
        exact hinv1 A z)
  have hbdv : ∀ (η : Fin 2 → Momentum), (∀ k, η k ∈ Spacetime.WightmanTube.ForwardCone) →
      ∀ φ : SchwartzMap (Fin 2 → Momentum) ℂ,
        Tendsto (fun ε : ℝ => ∫ x, φ x * twoPointConeW (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η))
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ p, nPointMinkFourierPos 2 φ p ∂μ₂)) := fun η hη φ => by
    simpa [twoPointConeW] using tendsto_nPointLaplaceWightman_schwartz hμ_poly hf1 hη φ
  have hbox_meas : MeasurableSet coneTestBox2 := coneTestBox2_open_nonempty.1.measurableSet
  have hbox_pos : 0 < μ₂ coneTestBox2 := by
    rw [Measure.restrict_apply hbox_meas, Set.inter_eq_left.mpr coneTestBox2_subset]
    exact coneTestBox2_open_nonempty.1.measure_pos volume coneTestBox2_open_nonempty.2
  have hbox_lt_top : μ₂ coneTestBox2 < ⊤ := by
    have hsub_ball : coneTestBox2 ⊆ Metric.closedBall (0 : Fin 2 → Momentum) 2 := by
      intro p hp
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro k; rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro μ'
      rcases hp k with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩⟩
      rw [Real.norm_eq_abs]; fin_cases μ'
      · change |p k 0| ≤ 2; rw [abs_le]; constructor <;> linarith
      · change |p k 1| ≤ 2; rw [abs_le]; constructor <;> linarith
      · change |p k 2| ≤ 2; rw [abs_le]; constructor <;> linarith
      · change |p k 3| ≤ 2; rw [abs_le]; constructor <;> linarith
    exact lt_of_le_of_lt (measure_mono hsub_ball) (Measure.restrict_apply_le _ _ |>.trans_lt (measure_closedBall_lt_top))
  have hint_exp (t : ℝ) (ht : 0 < t) : Integrable (fun p : Fin 2 → Momentum => Real.exp (-t * (p 0 0 + p 1 0))) μ₂ := by
    refine (hμ_lap.2 t ht).congr ?_
    have hsupp₂ := hμ_lap.1
    have hae : ∀ᵐ p ∂μ₂, p ∈ ClosedForwardConeConfig 2 := by rwa [ae_iff]
    filter_upwards [hae] with p hp
    congr 2
    rw [Fin.sum_univ_two, norm_eq_coord_zero_of_mem_closedForwardCone (hp 0),
      norm_eq_coord_zero_of_mem_closedForwardCone (hp 1)]
  have hpos_val (c : ℝ) (hc : 0 < c) {g : (Fin 2 → Momentum) → ℝ} (hg : Integrable g μ₂)
      (hnn : ∀ᵐ p ∂μ₂, 0 ≤ g p) (hlow : ∀ p ∈ coneTestBox2, c ≤ g p) :
      0 < ∫ p, g p ∂μ₂ := by
    have hind : Integrable (coneTestBox2.indicator (fun _ => c)) μ₂ :=
      (integrable_indicator_iff hbox_meas).mpr (integrableOn_const hbox_lt_top.ne)
    have hle : ∫ p, coneTestBox2.indicator (fun _ => c) p ∂μ₂ ≤ ∫ p, g p ∂μ₂ := by
      refine integral_mono_ae hind hg ?_
      filter_upwards [hnn] with p hp
      by_cases hpb : p ∈ coneTestBox2
      · simp [Set.indicator_of_mem hpb, hlow p hpb]
      · simp [Set.indicator_of_notMem hpb, hp]
    rw [integral_indicator_const c hbox_meas, smul_eq_mul] at hle
    exact lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos hbox_pos.ne' hbox_lt_top.ne) hc) hle
  have hne0 : twoPointConeW (fun _ => ![I, 0, 0, 0]) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    have h1 := twoPointConeW_imag_val 1 zero_lt_one
    simp only [Complex.ofReal_one, one_mul, Complex.zero_re] at h1 hre
    have hpos := hpos_val (Real.exp (-4)) (Real.exp_pos _) (hint_exp 1 zero_lt_one)
      (ae_of_all _ fun _ => (Real.exp_pos _).le) fun p hp =>
        Real.exp_le_exp.mpr (by linarith [(hp 0).1.2, (hp 1).1.2])
    linarith
  have hnonconst : twoPointConeW (fun _ => ![I, 0, 0, 0]) ≠
      twoPointConeW (fun _ => ![(2 : ℂ) * I, 0, 0, 0]) := by
    intro hEq
    have hre := congr_arg Complex.re hEq
    have h1 := twoPointConeW_imag_val 1 zero_lt_one
    have h2 := twoPointConeW_imag_val 2 zero_lt_two
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ofNat] at h1 h2
    have hdiff_int : ∫ p, (Real.exp (-1 * (p 0 0 + p 1 0)) - Real.exp (-2 * (p 0 0 + p 1 0))) ∂μ₂ = 0 := by
      rw [integral_sub (hint_exp 1 zero_lt_one) (hint_exp 2 zero_lt_two)]; linarith
    have hsupp₂ := hμ_lap.1
    have hae : ∀ᵐ p ∂μ₂, p ∈ ClosedForwardConeConfig 2 := by rwa [ae_iff]
    have hnn : ∀ᵐ p ∂μ₂, 0 ≤ Real.exp (-1 * (p 0 0 + p 1 0)) - Real.exp (-2 * (p 0 0 + p 1 0)) := by
      filter_upwards [hae] with p hp
      have h0 : 0 ≤ p 0 0 + p 1 0 := add_nonneg (hp 0).1 (hp 1).1
      linarith [Real.exp_le_exp.mpr (show -2 * (p 0 0 + p 1 0) ≤ -1 * (p 0 0 + p 1 0) by linarith)]
    have hdiff_integrable : Integrable (fun p : Fin 2 → Momentum =>
        Real.exp (-1 * (p 0 0 + p 1 0)) - Real.exp (-2 * (p 0 0 + p 1 0))) μ₂ :=
      (hint_exp 1 zero_lt_one).sub (hint_exp 2 zero_lt_two)
    have hpos := hpos_val (Real.exp (-4) * (1 - Real.exp (-2)))
      (mul_pos (Real.exp_pos _) (by linarith [Real.exp_lt_one_iff.mpr (show (-2 : ℝ) < 0 by norm_num)]))
      hdiff_integrable hnn fun p hp => by
        set s : ℝ := p 0 0 + p 1 0
        have hs2 : 2 < s := by linarith [(hp 0).1.1, (hp 1).1.1]
        have hs4 : s < 4 := by linarith [(hp 0).1.2, (hp 1).1.2]
        have hfac : Real.exp (-1 * s) - Real.exp (-2 * s) = Real.exp (-s) * (1 - Real.exp (-s)) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 1 <;> congr 1 <;> ring
        rw [hfac]
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith))
          (by linarith [Real.exp_le_exp.mpr (show -s ≤ -2 by linarith)])
          (by linarith [Real.exp_lt_one_iff.mpr (show (-2 : ℝ) < 0 by norm_num)]) (Real.exp_pos _).le
    linarith
  have hf_exp_int : Integrable (fun p : Fin 2 → Momentum => ((Real.exp (-(p 0 0 + p 1 0)) : ℝ) : ℂ)) μ₂ :=
    Complex.ofRealCLM.integrable_comp
      ((hint_exp 1 zero_lt_one).congr (ae_of_all _ fun p => by dsimp only; congr 1; ring))
  exact ⟨hdiff1, hinv1, hloc1, hbdv, hne0, hnonconst,
    fourierLaplace_differentiableOn_forwardTube hμ_lap.1 hf_exp_int,
    continuousOn_nPointLaplaceWightman hμ_lap.1 hf_exp_int⟩

end
end SymmetryPhysics.Spacetime.Wightman
