/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanDiffDist

/-!
# Unconditional Tempered General-`n` BHW, Dynamical Jost CPT, and Antiunitary CPT Operator `Θ`

Discharges the positive-measure spectral-density hypothesis from general-`n` Bargmann–Hall–Wightman
analytic continuation, Dynamical Jost CPT equivalence, and the constructive antiunitary CPT
operator `Θ`, replacing it with arbitrary tempered distributions `T : SchwartzConfig m →L[ℂ] ℂ`
supported in `(V̄₊)^m` (`HasForwardConeFourierSupport m T`) — derived directly from the pure 4D
Wightman axioms via SNAG (`snag_diffDist_fourierSupport`):

1. **Unconditional Tempered BHW Continuation (`unconditional_tempered_bhw_spinor`,
   `unconditional_tempered_bhw_scalar`):**
   Every real-`SL(2, ℂ)`-covariant family of tempered distributions with forward-cone Fourier
   support extends uniquely to a globally holomorphic, `SL(2, ℂ) × SL(2, ℂ)`-covariant (`PT = -I₄`)
   function on `ExtendedTube m` with exponential-free polynomial growth on `ForwardTube m` and
   exact Schwartz boundary values `T α φ`.
2. **Unconditional Tempered General-`n` Dynamical CPT (`unconditional_tempered_dynamical_cpt_spinor`,
   `unconditional_tempered_dynamical_cpt_scalar`):**
   Full three-way equivalence between WLC at real Jost points for `W_ext`, global extended-tube CPT
   symmetry on `ExtendedTube m`, and global Schwartz distributional CPT symmetry for `T`.
3. **Pure-Wightman General-`n` BHW + Dynamical CPT (`unconditional_pureWightman_npt_bhw_and_cpt`):**
   Given `PureWightmanField4D ρ H` together with an explicit real-`SL(2, ℂ)`-covariant tempered
   difference distribution `W_diff` representing the `(m + 1)`-point vacuum expectations (`hrep`,
   `hcov`; existence of `W_diff` is an extra hypothesis beyond `PureWightmanField4D`), derives
   forward-cone Fourier support from SNAG (`snag_diffDist_fourierSupport`) and proves `ExtendedTube m`
   BHW holomorphy and 3-way Dynamical Jost CPT with no separate Fourier-support, positive-measure,
   forward-tube, or extended-tube holomorphy axioms.
4. **Constructive Antiunitary CPT Operator `Θ` (`unconditional_cpt_operator_from_tempered_wlc`):**
   Builds the antiunitary CPT involution `Θ : H ≃ₗᵢ⋆[ℂ] H` directly from tempered `(m + 1)`-point
   vacuum distributions + WLC at real Jost points (zero positive-measure spectral-density hypothesis).
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

/-! ### Section 1: Unconditional Tempered BHW Analytic Continuation -/

/-- **Unconditional Tempered BHW Theorem + Exponential-Free Polynomial Growth + Schwartz Boundary
Values (General Holomorphic Spinors):** For ANY holomorphic spinor representation `ρ` and ANY
real-`SL(2, ℂ)`-covariant family of tempered distributions `T α : SchwartzConfig m →L[ℂ] ℂ` with
forward-cone Fourier support (`HasForwardConeFourierSupport m (T α)`), `bhwExtendSpinor ρ (fun α =>
temperedLaplace m (T α))` is the unique globally holomorphic `SL(2, ℂ) × SL(2, ℂ)`-covariant
extension to `ExtendedTube m`, with exponential-free polynomial growth on `ForwardTube m` and exact
Schwartz boundary values `T α φ`. -/
theorem unconditional_tempered_bhw_spinor {d m : ℕ} {ρ : SpinorRep d}
    (hρ : IsHolomorphicSpinorRep ρ)
    (T : (Fin (m + 1) → Fin d) → (SchwartzConfig m →L[ℂ] ℂ))
    (hsupp : ∀ α, HasForwardConeFourierSupport m (T α))
    (hcov : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d) (φ : SchwartzConfig m),
      T α (sl2ActSchwartz m A φ) =
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), ρ.holoRep (realSL2CEmbed A) (α k) (β k)) * T β φ) :
    let W := fun α => temperedLaplace m (T α)
    let W_ext := bhwExtendSpinor ρ W
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, ∀ g ∈ sl2cForwardFiber m z, ∀ α,
      W_ext α z = spinorProdAction ρ g⁻¹ W α (sl2cPairActConfig g z)) ∧
    (∀ α, DifferentiableOn ℂ (W_ext α) (Spacetime.WightmanTube.ExtendedTube m)) ∧
    (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W_ext α z = W α z) ∧
    (∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      ∀ α, W_ext α (sl2cPairActConfig g z) = spinorProdAction ρ g W_ext α z) ∧
    (∀ (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      ∀ α, W_ext α (-z) = spinorProdAction ρ (-1, 1) W_ext α z) ∧
    (∀ W' : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ,
      (∀ α, DifferentiableOn ℂ (W' α) (Spacetime.WightmanTube.ExtendedTube m)) →
      (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W' α z = W α z) →
      ∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' α z = W_ext α z) ∧
    (∀ W' : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ,
      (∀ α, DifferentiableOn ℂ (W' α) (Spacetime.WightmanTube.ExtendedTube m)) →
      (∀ α, ∀ ξ : Fin m → Momentum, IsJostPoint m ξ → W' α (ofRealConfig ξ) = W_ext α (ofRealConfig ξ)) →
      ∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' α z = W_ext α z) ∧
    (∀ α, ∃ C : ℝ, 0 ≤ C ∧ ∃ P Q : ℕ, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m,
      ‖W_ext α z‖ ≤ C * (1 + ‖z‖) ^ P * (1 + (configConeMargin z)⁻¹) ^ Q) ∧
    (∀ (α : Fin (m + 1) → Fin d) (η : Fin m → Momentum), (∀ k, η k ∈ Spacetime.WightmanTube.ForwardCone) →
      ∀ φ : SchwartzConfig m,
        Tendsto (fun ε : ℝ => ∫ x, φ x * W_ext α (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η))
          (𝓝[>] (0 : ℝ)) (𝓝 (T α φ))) := by
  have hreal_cov : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d) (z : Fin m → (Fin 4 → ℂ)),
      z ∈ Spacetime.WightmanTube.ForwardTube m →
      temperedLaplace m (T α) (sl2cPairActConfig (realSL2CEmbed A) z) =
        spinorProdAction ρ (realSL2CEmbed A) (fun β => temperedLaplace m (T β)) α z :=
    fun A α _ hz => temperedLaplace_sl2c_covariant hsupp A (hcov A) α hz
  obtain ⟨hform, hdh, hft, hcov_ext, hpt, huniq_ft, huniq_jost⟩ :=
    bargmann_hall_wightman_npt hρ (fun α => differentiableOn_temperedLaplace (T α))
      (fun A α z hz => by rw [← sl2cPairActConfig_real]; exact hreal_cov A α z hz)
  refine ⟨hform, hdh, hft, hcov_ext, hpt, huniq_ft, huniq_jost, fun α => ?_, fun α η hη φ => ?_⟩
  · obtain ⟨C, P, Q, hC, hbd⟩ := temperedLaplace_poly_growth (hsupp α)
    exact ⟨C, hC, P, Q, fun z hz => by rw [hft α z hz]; exact hbd z hz⟩
  · exact (tendsto_temperedLaplace_schwartz (hsupp α) hη φ).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
        integral_congr_ae (ae_of_all _ fun x => by
          dsimp only; rw [hft α _ (ofReal_add_imag_mem_forwardTube x hη hε)]))

/-- **Unconditional Tempered BHW Theorem + Exponential-Free Polynomial Growth + Schwartz Boundary
Values (Scalar):** Scalar specialization of `unconditional_tempered_bhw_spinor`. -/
theorem unconditional_tempered_bhw_scalar {m : ℕ}
    (T : SchwartzConfig m →L[ℂ] ℂ)
    (hsupp : HasForwardConeFourierSupport m T)
    (hinv : ∀ (A : SL2C) (φ : SchwartzConfig m), T (sl2ActSchwartz m A φ) = T φ) :
    let W := temperedLaplace m T
    let W_ext := bhwExtendScalar W
    DifferentiableOn ℂ W_ext (Spacetime.WightmanTube.ExtendedTube m) ∧
    (∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W_ext z = W z) ∧
    (∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      W_ext (sl2cPairActConfig g z) = W_ext z) ∧
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W_ext (-z) = W_ext z) ∧
    (∀ W' : (Fin m → (Fin 4 → ℂ)) → ℂ, DifferentiableOn ℂ W' (Spacetime.WightmanTube.ExtendedTube m) →
      (∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W' z = W z) →
      ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' z = W_ext z) ∧
    (∀ W' : (Fin m → (Fin 4 → ℂ)) → ℂ, DifferentiableOn ℂ W' (Spacetime.WightmanTube.ExtendedTube m) →
      (∀ ξ : Fin m → Momentum, IsJostPoint m ξ → W' (ofRealConfig ξ) = W_ext (ofRealConfig ξ)) →
      ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' z = W_ext z) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ P Q : ℕ, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m,
      ‖W_ext z‖ ≤ C * (1 + ‖z‖) ^ P * (1 + (configConeMargin z)⁻¹) ^ Q) ∧
    (∀ (η : Fin m → Momentum), (∀ k, η k ∈ Spacetime.WightmanTube.ForwardCone) →
      ∀ φ : SchwartzConfig m,
        Tendsto (fun ε : ℝ => ∫ x, φ x * W_ext (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η))
          (𝓝[>] (0 : ℝ)) (𝓝 (T φ))) := by
  have hreal_inv : ∀ (A : SL2C) (z : Fin m → (Fin 4 → ℂ)),
      z ∈ Spacetime.WightmanTube.ForwardTube m →
      temperedLaplace m T (sl2cPairActConfig (realSL2CEmbed A) z) = temperedLaplace m T z := by
    intro A z hz
    have hcov : ∀ (B : SL2C) (α : Fin (m + 1) → Fin 1) (φ : SchwartzConfig m),
        T (sl2ActSchwartz m B φ) =
          ∑ β : Fin (m + 1) → Fin 1,
            (∏ k : Fin (m + 1), scalarSpinorRep.holoRep (realSL2CEmbed B) (α k) (β k)) * T φ :=
      fun B α φ => by
        have hα : α = fun _ => 0 := Subsingleton.elim α _; subst hα
        simpa [scalarSpinorRep] using hinv B φ
    have h1 := temperedLaplace_sl2c_covariant (ρ := scalarSpinorRep) (W := fun _ => T)
      (fun _ => hsupp) A (hcov A) (fun _ => 0) hz
    rw [h1]; simp [spinorProdAction, scalarSpinorRep]
  obtain ⟨hdh, hft, hcov_ext, hpt, huniq_ft, huniq_jost⟩ :=
    bargmann_hall_wightman_npt_scalar (differentiableOn_temperedLaplace T)
      (fun A z hz => by
        rw [← sl2cPairActConfig_real]
        exact hreal_inv A z hz)
  refine ⟨hdh, hft, hcov_ext, hpt, huniq_ft, huniq_jost, ?_, fun η hη φ => ?_⟩
  · obtain ⟨C, P, Q, hC, hbd⟩ := temperedLaplace_poly_growth hsupp
    exact ⟨C, hC, P, Q, fun z hz => by rw [hft z hz]; exact hbd z hz⟩
  · exact (tendsto_temperedLaplace_schwartz hsupp hη φ).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
        integral_congr_ae (ae_of_all _ fun x => by
          dsimp only; rw [hft _ (ofReal_add_imag_mem_forwardTube x hη hε)]))

/-! ### Section 2: Unconditional Tempered General-`n` Dynamical CPT -/

private lemma revConfig_mem_forwardTube' {m : ℕ} {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) : revConfig z ∈ Spacetime.WightmanTube.ForwardTube m :=
  fun k => hz (Fin.rev k)

private lemma revSchwartz_prodSchwartz' {m : ℕ} (h : Fin m → TestFn4D) :
    revSchwartz m (prodSchwartz h) = prodSchwartz (fun k => h (Fin.rev k)) := by
  ext x; rw [revSchwartz_apply]
  change (∏ k : Fin m, h k (x (Fin.rev k))) = ∏ k : Fin m, h (Fin.rev k) (x k)
  simpa [Fin.rev_rev] using (Equiv.prod_comp Fin.revPerm fun k : Fin m => h k (x (Fin.rev k))).symm

private lemma configConeMargin_ofReal_add_e0 {m : ℕ} (x : Fin m → Momentum) {ε : ℝ} :
    min 1 ε ≤ configConeMargin (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (fun _ : Fin m => ![1, 0, 0, 0])) := by
  unfold configConeMargin
  by_cases hm : m = 0
  · simp [hm]
  · simp only [dif_neg hm]
    refine Finset.le_inf' _ _ fun k _ => ?_
    have him : imVec ((ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (fun _ : Fin m => ![1, 0, 0, 0])) k) =
        ![ε, 0, 0, 0] := by
      ext μ; fin_cases μ <;> simp [imVec, ofRealConfig, ofRealVec]
    rw [him]; simp [coneMargin]

/-- **Unconditional Tempered General-`n` Dynamical CPT (General Holomorphic Spinors):**
For ANY holomorphic spinor representation `ρ` and ANY real-`SL(2, ℂ)`-covariant family of tempered
distributions `T α : SchwartzConfig m →L[ℂ] ℂ` with forward-cone Fourier support (zero positive-
measure spectral-density hypothesis!), establishes the full three-way equivalence between:
1. Spinor WLC at real Jost points for `W_ext = bhwExtendSpinor ρ (fun α => temperedLaplace m (T α))`;
2. Global extended-tube spinor CPT symmetry on `ExtendedTube m`;
3. Global Schwartz distributional spinor CPT symmetry for `T`. -/
theorem unconditional_tempered_dynamical_cpt_spinor {d m : ℕ} {ρ : SpinorRep d}
    (hρ : IsHolomorphicSpinorRep ρ)
    (T : (Fin (m + 1) → Fin d) → (SchwartzConfig m →L[ℂ] ℂ)) {η : ℂ}
    (hsupp : ∀ α, HasForwardConeFourierSupport m (T α))
    (hcov : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d) (φ : SchwartzConfig m),
      T α (sl2ActSchwartz m A φ) =
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), ρ.holoRep (realSL2CEmbed A) (α k) (β k)) * T β φ) :
    let W_ext := bhwExtendSpinor ρ (fun α => temperedLaplace m (T α))
    (SatisfiesSpinorWLC W_ext η ↔
      ∀ (α : Fin (m + 1) → Fin d), ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
        W_ext α z = η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig z)) ∧
    ((∀ (α : Fin (m + 1) → Fin d), ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
        W_ext α z = η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig z)) ↔
      ∀ (α : Fin (m + 1) → Fin d) (φ : SchwartzConfig m),
        T α φ = η * ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), ρ.holoRep (-1, 1) (α (Fin.rev k)) (β k)) * T β (revSchwartz m φ)) := by
  obtain ⟨_, hdh, hft, _, hpt, huniq_ft, _, hpoly, hsch⟩ :=
    unconditional_tempered_bhw_spinor hρ T hsupp hcov
  set W := fun α => temperedLaplace m (T α)
  set W_ext := bhwExtendSpinor ρ W
  have heqv1 : SatisfiesSpinorWLC W_ext η ↔
      ∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
        W_ext α z = η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig z) := by
    constructor
    · intro hwlc α z hz
      exact sub_eq_zero.mp (extendedTube_identity_of_jost_zero
        ((hdh α).sub ((DifferentiableOn.fun_sum fun β _ =>
          ((hdh β).comp (differentiable_revConfig m).differentiableOn fun _ hw =>
            revConfig_mem_extendedTube hw).const_mul _).const_mul η))
        (fun ξ hξ => by
          have h1 := hwlc α ξ hξ
          rw [ofRealConfig_neg, hpt _ (revRealConfig_mem_extendedTube hξ)] at h1
          exact sub_eq_zero.mpr h1) z hz)
    · intro hext α ξ hξ
      rw [ofRealConfig_neg, hpt _ (revRealConfig_mem_extendedTube hξ)]
      exact hext α _ ((mem_extendedTube_iff_isJostPoint ξ).mpr hξ)
  have heqv2 : (∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
        W_ext α z = η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig z)) ↔
      ∀ α (φ : SchwartzConfig m),
        T α φ = η * ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), ρ.holoRep (-1, 1) (α (Fin.rev k)) (β k)) * T β (revSchwartz m φ) := by
    constructor
    · intro hext α φ
      let e₀ : Fin m → Momentum := fun _ => ![1, 0, 0, 0]
      have he₀ : ∀ k, e₀ k ∈ Spacetime.WightmanTube.ForwardCone :=
        fun _ => ⟨by simp [e₀], by simp [e₀, minkowskiQuad]⟩
      have hhemb : MeasurableEmbedding (revRealConfig (m := m)) :=
        (revRealConfigCLE m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      refine tendsto_nhds_unique (hsch α e₀ he₀ φ)
        (((tendsto_finsetSum Finset.univ fun β _ => (hsch β e₀ he₀ (revSchwartz m φ)).const_mul _).const_mul η).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_))
      have hint_b (β : Fin (m + 1) → Fin d) :
          Integrable (fun x : Fin m → Momentum =>
            revSchwartz m φ x * W_ext β (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig e₀)) volume := by
        obtain ⟨C, hC, P, Q, hbd⟩ := hpoly β
        let K_ε : ℝ := C * (1 + (min 1 ε)⁻¹) ^ Q * (2 : ℝ) ^ P * (1 + ε) ^ P
        have hK_nn : 0 ≤ K_ε := by positivity
        have hcont : Continuous fun x : Fin m → Momentum =>
            W_ext β (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig e₀) :=
          (hdh β).continuousOn.comp_continuous ((continuous_ofRealConfig m).add continuous_const) fun x =>
            Spacetime.WightmanTube.forwardTube_subset_extendedTube m (ofReal_add_imag_mem_forwardTube x he₀ hε)
        have hdom : Integrable (fun x : Fin m → Momentum =>
            K_ε * (‖revSchwartz m φ x‖ + ‖x‖ ^ P * ‖revSchwartz m φ x‖)) volume :=
          ((schwartz_config_integrable (revSchwartz m φ)).norm.add
            (schwartz_config_integrable_pow_mul (revSchwartz m φ) P)).const_mul K_ε
        refine hdom.mono' ((revSchwartz m φ).continuous.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [norm_mul]
        set z_x := ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig e₀
        have hz_x := ofReal_add_imag_mem_forwardTube x he₀ hε
        have hnorm_z : ‖z_x‖ ≤ ‖x‖ + ε := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun k =>
              (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun μ => by
                simpa [ofRealConfig, ofRealVec] using (norm_le_pi_norm (x k) μ).trans (norm_le_pi_norm x k)
          · exact (pi_norm_le_iff_of_nonneg hε.le).mpr fun k =>
              (pi_norm_le_iff_of_nonneg hε.le).mpr fun μ => by
                fin_cases μ <;> simp [ofRealConfig, ofRealVec, e₀, abs_of_pos hε, hε.le]
        have hmarg : (configConeMargin z_x)⁻¹ ≤ (min 1 ε)⁻¹ :=
          inv_anti₀ (lt_min zero_lt_one hε) (configConeMargin_ofReal_add_e0 x)
        have h1 : (1 + ‖z_x‖) ^ P ≤ (1 + ε) ^ P * (2 : ℝ) ^ P * (1 + ‖x‖ ^ P) := by
          have hle : 1 + ‖z_x‖ ≤ (1 + ε) * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
          have h2 : (1 + ‖x‖) ^ P ≤ (2 : ℝ) ^ P * (1 + ‖x‖ ^ P) := by
            rcases le_total 1 ‖x‖ with h | h
            · have := (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2 * ‖x‖) P).trans_eq (mul_pow 2 _ P)
              nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) P]
            · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2) P
              nlinarith [pow_nonneg (norm_nonneg x) P, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) P]
          calc (1 + ‖z_x‖) ^ P ≤ ((1 + ε) * (1 + ‖x‖)) ^ P := pow_le_pow_left₀ (by positivity) hle P
            _ = (1 + ε) ^ P * (1 + ‖x‖) ^ P := mul_pow _ _ P
            _ ≤ (1 + ε) ^ P * ((2 : ℝ) ^ P * (1 + ‖x‖ ^ P)) := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := by ring
        have hW_bd : ‖W_ext β z_x‖ ≤ K_ε * (1 + ‖x‖ ^ P) := by
          have hmarg_pos : 0 < configConeMargin z_x := configConeMargin_pos hz_x
          have hmarg_nn : 0 ≤ 1 + (configConeMargin z_x)⁻¹ := by linarith [inv_pos.mpr hmarg_pos]
          calc ‖W_ext β z_x‖ ≤ C * (1 + ‖z_x‖) ^ P * (1 + (configConeMargin z_x)⁻¹) ^ Q := hbd z_x hz_x
            _ ≤ C * ((1 + ε) ^ P * (2 : ℝ) ^ P * (1 + ‖x‖ ^ P)) * (1 + (min 1 ε)⁻¹) ^ Q :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 hC)
                  (pow_le_pow_left₀ hmarg_nn (by linarith) Q) (pow_nonneg hmarg_nn Q)
                  (mul_nonneg hC (by positivity))
            _ = K_ε * (1 + ‖x‖ ^ P) := by dsimp only [K_ε]; ring
        calc ‖revSchwartz m φ x‖ * ‖W_ext β z_x‖
            ≤ ‖revSchwartz m φ x‖ * (K_ε * (1 + ‖x‖ ^ P)) := mul_le_mul_of_nonneg_left hW_bd (norm_nonneg _)
          _ = K_ε * (‖revSchwartz m φ x‖ + ‖x‖ ^ P * ‖revSchwartz m φ x‖) := by ring
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun β _ => (hint_b β).const_mul _, ← integral_const_mul,
        ← (measurePreserving_revRealConfig m).integral_comp hhemb]
      refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only [revSchwartz_apply]
      have hrev_x : revRealConfig (revRealConfig x) = x := by funext k; simp [revRealConfig]
      have hz_mem := Spacetime.WightmanTube.forwardTube_subset_extendedTube m
        (ofReal_add_imag_mem_forwardTube x he₀ hε)
      have hz_rev : revConfig (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig e₀) =
          ofRealConfig (revRealConfig x) + ((ε : ℂ) * I) • ofRealConfig e₀ := by
        funext k; simp [revConfig, ofRealConfig, revRealConfig, e₀]
      rw [hrev_x, hext α _ hz_mem, hz_rev, spinorProdAction, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    · intro hdist α z hz
      have hft_eq : ∀ α, ∀ w ∈ Spacetime.WightmanTube.ForwardTube m,
          W_ext α w = η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig w) := by
        intro α w hw
        have hW_eq : W α w = η * spinorProdAction ρ (-1, 1) W (fun k => α (Fin.rev k)) (revConfig w) :=
          tendsto_nhds_unique (tendsto_temperedDist_gaussProbe (hsupp α) hw)
            (((tendsto_finsetSum Finset.univ fun β _ =>
              (tendsto_temperedDist_gaussProbe (hsupp β) (revConfig_mem_forwardTube' hw)).const_mul _).const_mul η).congr'
              (Filter.eventually_of_mem self_mem_nhdsWithin fun ε _ => by
                have hrev_p : (prodSchwartz fun k => gaussProbe1 ε (revConfig w k)) =
                    revSchwartz m (prodSchwartz fun k => gaussProbe1 ε (w k)) :=
                  (revSchwartz_prodSchwartz' fun k => gaussProbe1 ε (w k)).symm
                dsimp only; rw [hrev_p]; exact (hdist α _).symm))
        rw [hft α w hw, hW_eq]; congr 1; unfold spinorProdAction
        exact Finset.sum_congr rfl fun β _ => by rw [hft β (revConfig w) (revConfig_mem_forwardTube' hw)]
      exact (huniq_ft (fun α w => η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig w))
        (fun α => (DifferentiableOn.fun_sum fun β _ =>
          ((hdh β).comp (differentiable_revConfig m).differentiableOn fun _ hw =>
            revConfig_mem_extendedTube hw).const_mul _).const_mul η)
        (fun α w hw => by rw [← hft α w hw, hft_eq α w hw]) α z hz).symm
  exact ⟨heqv1, heqv2⟩

/-- **Unconditional Tempered General-`n` Dynamical CPT (Scalar):** Scalar specialization of
`unconditional_tempered_dynamical_cpt_spinor` with zero positive-measure spectral-density hypothesis. -/
theorem unconditional_tempered_dynamical_cpt_scalar {m : ℕ}
    (T : SchwartzConfig m →L[ℂ] ℂ) {η : ℂ}
    (hsupp : HasForwardConeFourierSupport m T)
    (hinv : ∀ (A : SL2C) (φ : SchwartzConfig m), T (sl2ActSchwartz m A φ) = T φ) :
    let W_ext := bhwExtendScalar (temperedLaplace m T)
    (SatisfiesWLC m W_ext η ↔
      ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W_ext z = η * W_ext (revConfig z)) ∧
    ((∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W_ext z = η * W_ext (revConfig z)) ↔
      ∀ φ : SchwartzConfig m, T φ = η * T (revSchwartz m φ)) := by
  have hcov : ∀ (A : SL2C) (α : Fin (m + 1) → Fin 1) (φ : SchwartzConfig m),
      T (sl2ActSchwartz m A φ) =
        ∑ β : Fin (m + 1) → Fin 1,
          (∏ k : Fin (m + 1), scalarSpinorRep.holoRep (realSL2CEmbed A) (α k) (β k)) * T φ :=
    fun A α φ => by
      have hα : α = fun _ => 0 := Subsingleton.elim α _; subst hα
      simpa [scalarSpinorRep] using hinv A φ
  obtain ⟨h1, h2⟩ := unconditional_tempered_dynamical_cpt_spinor (η := η) isHolomorphicSpinorRep_scalar
    (fun _ => T) (fun _ => hsupp) hcov
  obtain ⟨_, _, _, _, huniq_sc, _, _, _⟩ := unconditional_tempered_bhw_scalar T hsupp hinv
  obtain ⟨_, hdh_sp, hft_sp, _, _, _, _, _, _⟩ :=
    unconditional_tempered_bhw_spinor isHolomorphicSpinorRep_scalar (fun _ => T) (fun _ => hsupp) hcov
  have heq_ext (α : Fin (m + 1) → Fin 1) (z : Fin m → (Fin 4 → ℂ)) (hz : z ∈ Spacetime.WightmanTube.ExtendedTube m) :
      bhwExtendSpinor scalarSpinorRep (fun _ => temperedLaplace m T) α z =
        bhwExtendScalar (temperedLaplace m T) z :=
    huniq_sc (bhwExtendSpinor scalarSpinorRep (fun _ => temperedLaplace m T) α) (hdh_sp α) (hft_sp α) z hz
  have hsp_eq (α : Fin (m + 1) → Fin 1) (z : Fin m → (Fin 4 → ℂ)) (hz : z ∈ Spacetime.WightmanTube.ExtendedTube m) :
      spinorProdAction scalarSpinorRep (-1, 1) (bhwExtendSpinor scalarSpinorRep fun _ => temperedLaplace m T)
        α (revConfig z) = bhwExtendScalar (temperedLaplace m T) (revConfig z) := by
    rw [spinorProdAction_scalar, heq_ext _ _ (revConfig_mem_extendedTube hz)]
  have hwlc_iff : SatisfiesWLC m (bhwExtendScalar (temperedLaplace m T)) η ↔
      SatisfiesSpinorWLC (bhwExtendSpinor scalarSpinorRep fun _ => temperedLaplace m T) η :=
    ⟨fun h α ξ hξ => by
      have hm1 := (mem_extendedTube_iff_isJostPoint ξ).mpr hξ
      have hm2 : ofRealConfig (-revRealConfig ξ) ∈ Spacetime.WightmanTube.ExtendedTube m := by
        rw [ofRealConfig_neg]; exact extendedTube_neg_invariant (revRealConfig_mem_extendedTube hξ)
      rw [heq_ext α _ hm1, heq_ext _ _ hm2]; exact h ξ hξ,
     fun h ξ hξ => by
      have hm1 := (mem_extendedTube_iff_isJostPoint ξ).mpr hξ
      have hm2 : ofRealConfig (-revRealConfig ξ) ∈ Spacetime.WightmanTube.ExtendedTube m := by
        rw [ofRealConfig_neg]; exact extendedTube_neg_invariant (revRealConfig_mem_extendedTube hξ)
      have := h (fun _ => 0) ξ hξ; rwa [heq_ext _ _ hm1, heq_ext _ _ hm2] at this⟩
  have hext_iff : (∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
        bhwExtendScalar (temperedLaplace m T) z = η * bhwExtendScalar (temperedLaplace m T) (revConfig z)) ↔
      (∀ (α : Fin (m + 1) → Fin 1), ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
        bhwExtendSpinor scalarSpinorRep (fun _ => temperedLaplace m T) α z =
          η * spinorProdAction scalarSpinorRep (-1, 1)
            (bhwExtendSpinor scalarSpinorRep fun _ => temperedLaplace m T) (fun k => α (Fin.rev k)) (revConfig z)) :=
    ⟨fun h α z hz => by rw [heq_ext α z hz, hsp_eq _ z hz]; exact h z hz,
     fun h z hz => by have := h (fun _ => 0) z hz; rwa [heq_ext _ z hz, hsp_eq _ z hz] at this⟩
  have hdist_iff : (∀ (α : Fin (m + 1) → Fin 1) (φ : SchwartzConfig m),
        T φ = η * ∑ β : Fin (m + 1) → Fin 1,
          (∏ k : Fin (m + 1), scalarSpinorRep.holoRep (-1, 1) (α (Fin.rev k)) (β k)) * T (revSchwartz m φ)) ↔
      (∀ φ : SchwartzConfig m, T φ = η * T (revSchwartz m φ)) :=
    ⟨fun h φ => by simpa [scalarSpinorRep] using h (fun _ => 0) φ,
     fun h α φ => by have hα : α = fun _ => 0 := Subsingleton.elim α _; subst hα; simpa [scalarSpinorRep] using h φ⟩
  exact ⟨hwlc_iff.trans (h1.trans hext_iff.symm), hext_iff.trans (h2.trans hdist_iff)⟩

/-! ### Section 3: Pure-Wightman General-`n` BHW + Dynamical CPT and Antiunitary CPT Operator `Θ` -/

/-- **Pure-Wightman General-`n` BHW + Dynamical Jost CPT from Tempered Difference Distributions:**
Given `PureWightmanField4D ρ H` (SNAG spectral condition, Poincaré covariance, invariant vacuum)
together with the explicit extra hypotheses `W_diff`, `hrep`, and `hcov` (a real-`SL(2, ℂ)`-covariant
tempered `(m + 1)`-point vacuum expectation distribution `W_diff α : SchwartzConfig m →L[ℂ] ℂ`
representing `⟪F.Ω, evalPureStarWord F ...⟫_ℂ = W_diff α (diffConvSchwartz f)`, which is not
derived from `PureWightmanField4D` alone), derives without any separate Fourier-support,
positive-measure, or holomorphy assumptions:
1. Distributional forward-cone Fourier support `HasForwardConeFourierSupport m (W_diff α)` from SNAG;
2. Global `ExtendedTube m` BHW holomorphy, `PT = -I₄` covariance, exponential-free polynomial growth,
   and exact Schwartz boundary values `W_diff α φ`;
3. The full three-way Dynamical Jost CPT equivalence between WLC at real Jost points, global
   extended-tube CPT symmetry, and global Schwartz distributional CPT symmetry. -/
theorem unconditional_pureWightman_npt_bhw_and_cpt {d m : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hρ : IsHolomorphicSpinorRep ρ)
    (F : PureWightmanField4D ρ H)
    (W_diff : (Fin (m + 1) → Fin d) → (SchwartzConfig m →L[ℂ] ℂ)) {η : ℂ}
    (hrep : ∀ (α : Fin (m + 1) → Fin d) (f : Fin (m + 1) → TestFn4D),
      ⟪F.Ω, (evalPureStarWord F (List.ofFn fun k => (false, α k, f k)) : H)⟫_ℂ =
        W_diff α (diffConvSchwartz f))
    (hcov : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d) (φ : SchwartzConfig m),
      W_diff α (sl2ActSchwartz m A φ) =
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), ρ.holoRep (realSL2CEmbed A) (α k) (β k)) * W_diff β φ) :
    let W_ext := bhwExtendSpinor ρ (fun α => temperedLaplace m (W_diff α))
    (∀ α, HasForwardConeFourierSupport m (W_diff α)) ∧
    (∀ α, DifferentiableOn ℂ (W_ext α) (Spacetime.WightmanTube.ExtendedTube m)) ∧
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, ∀ α,
      W_ext α (-z) = spinorProdAction ρ (-1, 1) W_ext α z) ∧
    (∀ α, ∃ C : ℝ, 0 ≤ C ∧ ∃ P Q : ℕ, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m,
      ‖W_ext α z‖ ≤ C * (1 + ‖z‖) ^ P * (1 + (configConeMargin z)⁻¹) ^ Q) ∧
    (∀ (α : Fin (m + 1) → Fin d) (η_v : Fin m → Momentum), (∀ k, η_v k ∈ Spacetime.WightmanTube.ForwardCone) →
      ∀ φ : SchwartzConfig m,
        Tendsto (fun ε : ℝ => ∫ x, φ x * W_ext α (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η_v))
          (𝓝[>] (0 : ℝ)) (𝓝 (W_diff α φ))) ∧
    (SatisfiesSpinorWLC W_ext η ↔
      ∀ (α : Fin (m + 1) → Fin d), ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
        W_ext α z = η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig z)) ∧
    ((∀ (α : Fin (m + 1) → Fin d), ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
        W_ext α z = η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig z)) ↔
      ∀ (α : Fin (m + 1) → Fin d) (φ : SchwartzConfig m),
        W_diff α φ = η * ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), ρ.holoRep (-1, 1) (α (Fin.rev k)) (β k)) * W_diff β (revSchwartz m φ)) := by
  have hsupp : ∀ α, HasForwardConeFourierSupport m (W_diff α) :=
    fun α => snag_diffDist_fourierSupport F α (W_diff α) (hrep α)
  obtain ⟨_, hdh, _, _, hpt, _, _, hpoly, hsch⟩ :=
    unconditional_tempered_bhw_spinor hρ W_diff hsupp hcov
  obtain ⟨heqv1, heqv2⟩ :=
    unconditional_tempered_dynamical_cpt_spinor hρ W_diff (η := η) hsupp hcov
  exact ⟨hsupp, hdh, hpt, hpoly, hsch, heqv1, heqv2⟩

private def negTestFn' (f : TestFn4D) : TestFn4D :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f
private lemma conjTestFn_invol' (f : TestFn4D) : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
private lemma conjTestFn_cptTestFn' (f : TestFn4D) : conjTestFn (cptTestFn f) = negTestFn' f := by
  ext x; simp [conjTestFn_apply, cptTestFn_apply, negTestFn']
private lemma negTestFn_conjTestFn' (f : TestFn4D) : negTestFn' (conjTestFn f) = cptTestFn f := by
  ext x; simp [conjTestFn_apply, cptTestFn_apply, negTestFn']
private def adjWord' {d : ℕ} (w : BorchersWord d) : BorchersWord d :=
  w.reverse.map fun p => (!p.1, p.2.1, conjTestFn p.2.2)
private def cptWord' (w : BorchersWord 1) : BorchersWord 1 := w.map fun p => (!p.1, 0, cptTestFn p.2.2)

private lemma inner_evalWord_eq_vac' {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : WightmanField4D ρ H) (w₂ w₁ : BorchersWord d) :
    ⟪(evalWord F w₂ : H), (evalWord F w₁ : H)⟫_ℂ = ⟪F.Ω, (evalWord F (adjWord' w₂ ++ w₁) : H)⟫_ℂ := by
  induction w₂ generalizing w₁ with
  | nil => simp [adjWord', evalWord]
  | cons p w₂' ih =>
    rcases p with ⟨b, α, f⟩
    simp only [evalWord, adjWord', List.reverse_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]
    have hadj (ψ χ : F.domain) :
        ⟪(fieldOrAdj F b α f ψ : H), (χ : H)⟫_ℂ = ⟪(ψ : H), (fieldOrAdj F (!b) α (conjTestFn f) χ : H)⟫_ℂ := by
      cases b
      · exact F.field_adj_inner α f ψ χ
      · rw [← inner_conj_symm, ← inner_conj_symm (x := (ψ : H))]; congr 1
        have h := F.field_adj_inner α (conjTestFn f) χ ψ; rw [conjTestFn_invol'] at h; exact h.symm
    rw [hadj]; exact ih ((!b, α, conjTestFn f) :: w₁)

private lemma cptWordEval_scalar_eq' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : WightmanField4D scalarSpinorRep H) {η : ℂ} (hη : η ^ 2 = 1) (w : BorchersWord 1) :
    (cptWordEval F η 1 w : H) = (η ^ w.length) • (evalWord F (cptWord' w) : H) := by
  have hη_star : star η = η := by rcases sq_eq_one_iff.mp hη with rfl | rfl <;> simp
  induction w with
  | nil => simp [cptWordEval, cptWord', evalWord]
  | cons p w' ih =>
    rcases p with ⟨b, α, f⟩; have hα : α = 0 := Subsingleton.elim α 0; subst hα
    have hdom : cptWordEval F η 1 w' = (η ^ w'.length) • evalWord F (cptWord' w') := Subtype.ext ih
    simp only [cptWordEval, cptWord', evalWord, List.map_cons, List.length_cons, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, hdom, map_smul,
      Submodule.coe_smul_of_tower, smul_smul]
    congr 1; cases b
    · change η * (1 * η ^ w'.length) = η ^ (w'.length + 1); rw [one_mul, pow_succ']
    · change star η * (1 * η ^ w'.length) = η ^ (w'.length + 1); rw [hη_star, one_mul, pow_succ']

private lemma evalWord_neutral_eq_ofFn' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : WightmanField4D scalarSpinorRep H) (hself : ∀ f, F.fieldAdj 0 f = F.field 0 f) (v : BorchersWord 1) :
    evalWord F v = evalWord F (List.ofFn fun k : Fin v.length => (false, (0 : Fin 1), v[k].2.2)) := by
  induction v with
  | nil => rfl
  | cons p v' ih =>
    rcases p with ⟨b, α, f⟩; have hα : α = 0 := Subsingleton.elim α 0; subst hα
    have htail : (fun i : Fin v'.length => (false, (0 : Fin 1), ((b, (0 : Fin 1), f) :: v')[i.succ].2.2)) =
        fun i : Fin v'.length => (false, (0 : Fin 1), v'[i].2.2) := rfl
    simp only [List.length_cons, List.ofFn_succ, htail, evalWord]
    change fieldOrAdj F b 0 f (evalWord F v') = F.field 0 f (evalWord F (List.ofFn fun i : Fin v'.length => (false, 0, v'[i].2.2)))
    rw [ih]; cases b
    · rfl
    · change F.fieldAdj 0 f _ = F.field 0 f _; rw [hself f]

/-- **Constructive Antiunitary CPT Operator `Θ` from Tempered `n`-Point Wightman Distributions + WLC:**
On ANY cyclic neutral scalar Wightman representation whose `(m + 1)`-point vacuum expectations arise
from real-`SL(2, ℂ)`-invariant tempered distributions `W_diff m : SchwartzConfig m →L[ℂ] ℂ` with
forward-cone Fourier support (zero positive-measure spectral-density hypothesis!) obeying WLC at
real Jost points with phase `η^(m + 1)` (`η^2 = 1`), the antiunitary CPT involution `Θ : H ≃ₗᵢ⋆[ℂ] H`
exists unconditionally with `Θ Ω = Ω`, `Θ (U(a, A) ψ) = U(-a, A) (Θ ψ)`, and the field CPT law. -/
theorem unconditional_cpt_operator_from_tempered_wlc {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : WightmanField4D scalarSpinorRep H) {η : ℂ} (hη : η ^ 2 = 1)
    (hcyc : Dense (borchersSubmodule F : Set H))
    (hself : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (W_diff : (m : ℕ) → (SchwartzConfig m →L[ℂ] ℂ))
    (hsupp : ∀ m, HasForwardConeFourierSupport m (W_diff m))
    (hinv : ∀ m (A : SL2C) (φ : SchwartzConfig m), W_diff m (sl2ActSchwartz m A φ) = W_diff m φ)
    (hrep : ∀ (m : ℕ) (f : Fin (m + 1) → TestFn4D),
      ⟪F.Ω, (evalWord F (List.ofFn fun k => (false, (0 : Fin 1), f k)) : H)⟫_ℂ =
        W_diff m (diffConvSchwartz f))
    (hwlc : ∀ m : ℕ, SatisfiesWLC m (bhwExtendScalar (temperedLaplace m (W_diff m))) (η ^ (m + 1))) :
    ∃ Θ : H ≃ₗᵢ⋆[ℂ] H,
      (∀ ψ, Θ (Θ ψ) = ψ) ∧ (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧ Θ F.Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : H), Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
      (∀ (f : TestFn4D) (w : BorchersWord 1),
        ∃ hmem : Θ (evalWord F w : H) ∈ F.domain,
          Θ (F.field 0 f (evalWord F w) : H) =
            η • (F.fieldAdj 0 (cptTestFn f) ⟨Θ (evalWord F w : H), hmem⟩ : H)) := by
  have hη_star : star η = η := by rcases sq_eq_one_iff.mp hη with rfl | rfl <;> simp
  have hinner : ∀ w₁ w₂ : BorchersWord 1,
      ⟪(cptWordEval F η 1 w₁ : H), (cptWordEval F η 1 w₂ : H)⟫_ℂ =
        ⟪(evalWord F w₂ : H), (evalWord F w₁ : H)⟫_ℂ := by
    intro w₁ w₂
    let u : BorchersWord 1 := adjWord' w₂ ++ w₁
    have hulen : u.length = w₂.length + w₁.length := by simp [u, adjWord']
    cases hu : u.length with
    | zero =>
      have hw1 : w₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hw2 : w₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw1; subst hw2; rfl
    | succ m =>
      let f : Fin (m + 1) → TestFn4D := fun k => (u[k.1]'(by omega)).2.2
      have hu_eq : evalWord F u = evalWord F (List.ofFn fun k : Fin (m + 1) => (false, (0 : Fin 1), f k)) := by
        rw [evalWord_neutral_eq_ofFn' F hself u]; congr 1
        refine List.ext_getElem (by simp [hu]) fun i h1 h2 => ?_
        rw [List.getElem_ofFn, List.getElem_ofFn]; rfl
      let v : BorchersWord 1 := adjWord' (cptWord' w₁) ++ cptWord' w₂
      have hv_eq_map : v = u.reverse.map fun p => (p.1, (0 : Fin 1), negTestFn' p.2.2) := by
        simp only [v, u, adjWord', cptWord', List.reverse_append, List.map_reverse, List.reverse_reverse,
          List.map_append, List.map_map]
        exact congr_arg₂ (· ++ ·)
          (congr_arg List.reverse (List.map_congr_left fun p _ => by simp [conjTestFn_cptTestFn']))
          (List.map_congr_left fun p _ => by simp [negTestFn_conjTestFn'])
      have hv_eval : evalWord F v =
          evalWord F (List.ofFn fun k : Fin (m + 1) => (false, (0 : Fin 1), negTestFn' (f (Fin.rev k)))) := by
        rw [evalWord_neutral_eq_ofFn' F hself v]; congr 1
        refine List.ext_getElem (by simp [hv_eq_map, hu]) fun i h1 h2 => ?_
        rw [List.getElem_ofFn, List.getElem_ofFn]
        simp [hv_eq_map, f, List.getElem_reverse, Fin.rev, hu]
      have hphase_mul : (starRingEnd ℂ) (η ^ w₁.length) * η ^ w₂.length = η ^ (m + 1) := by
        rw [map_pow, show (starRingEnd ℂ) η = η from hη_star, ← pow_add]; congr 1; omega
      have hcpt := unconditional_tempered_dynamical_cpt_scalar (W_diff m) (η := η ^ (m + 1)) (hsupp m) (hinv m)
      have hdist_cpt := hcpt.2.mp (hcpt.1.mp (hwlc m)) (diffConvSchwartz f)
      calc ⟪(cptWordEval F η 1 w₁ : H), (cptWordEval F η 1 w₂ : H)⟫_ℂ
          = (starRingEnd ℂ) (η ^ w₁.length) * (η ^ w₂.length *
              ⟪(evalWord F (cptWord' w₁) : H), (evalWord F (cptWord' w₂) : H)⟫_ℂ) := by
              rw [cptWordEval_scalar_eq' F hη w₁, cptWordEval_scalar_eq' F hη w₂, inner_smul_left, inner_smul_right]
        _ = η ^ (m + 1) * ⟪F.Ω, (evalWord F v : H)⟫_ℂ := by rw [← mul_assoc, hphase_mul, inner_evalWord_eq_vac']
        _ = η ^ (m + 1) * W_diff m (revSchwartz m (diffConvSchwartz f)) := by
              rw [hv_eval, hrep m, show (fun k : Fin (m + 1) => negTestFn' (f (Fin.rev k))) =
                fun k => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) (f (Fin.rev k)) from rfl,
                diffConvSchwartz_neg_rev]
        _ = W_diff m (diffConvSchwartz f) := hdist_cpt.symm
        _ = ⟪F.Ω, (evalWord F u : H)⟫_ℂ := by rw [hu_eq, hrep m]
        _ = ⟪(evalWord F w₂ : H), (evalWord F w₁ : H)⟫_ℂ := (inner_evalWord_eq_vac' F w₂ w₁).symm
  have hM_sq : (1 : Matrix (Fin 1) (Fin 1) ℂ) * 1 = 1 := by simp
  have hM_real : (1 : Matrix (Fin 1) (Fin 1) ℂ).map star = 1 := by ext i j; fin_cases i; fin_cases j; simp
  have hM_comm : ∀ A : SL2C, (1 : Matrix (Fin 1) (Fin 1) ℂ) * scalarSpinorRep.toRealRep A =
      scalarSpinorRep.toRealRep A * 1 := fun _ => by simp
  let Θ := cptAntiunitaryOp F η 1 hη hM_sq hM_real hcyc hinner
  have hprops := cptAntiunitaryOp_properties F η 1 hη hM_sq hM_real hM_comm hcyc hinner
  refine ⟨Θ, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1, fun f w => ?_⟩
  have hfld := hprops.2.2.2.2 0 f w
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, one_smul] at hfld
  exact ⟨_, hfld⟩

end
end SymmetryPhysics.Spacetime.Wightman
