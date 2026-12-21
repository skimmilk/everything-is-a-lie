/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.MackeyMasslessGauge
import EverythingIsALie.Spacetime.Wigner.ISO2IrredClassification
import EverythingIsALie.Spacetime.Wigner.PastEnergyExhaustiveness

/-!
# Irreducibility and Parameter Uniqueness of Massless Continuous-Spin `L²` Representations

Establishes the Mackey intertwiner classification for the infinite-dimensional massless
continuous-spin representations `wignerContinuousSpinL2Rep ρ ε` (`ρ > 0`, `ε : Fin 2`) on
`WignerContinuousSpinL2 = L²(ℝ³, d³p / 2‖p⃗‖; L²(S¹))`, and deduces:

1. **Continuous-Spin Covariant Momentum PVM (`wignerContinuousSpinL2PVM`):** Explicit covariant
   momentum PVM acting by indicator multiplication on `lorentzNullMeasure`.
2. **PVM Intertwining from Pure Unitary Equivalence & Invariant Subspaces:** Any unitary
   equivalence intertwines covariant momentum PVMs; any closed invariant subspace's orthogonal
   projection commutes with the PVM (via the unitary reflection `2P - 1`).
3. **Continuous-Spin Intertwiner Classification (`continuousSpin_intertwiner_eq_constMulCLM`):**
   Every bounded operator intertwining `wignerContinuousSpinL2Rep ρ₁ ε₁` and
   `wignerContinuousSpinL2Rep ρ₂ ε₂` and commuting with `indMulOp` is pointwise multiplication by
   a constant `ISO(2)`-intertwiner `T₀ : ContinuousSpinFiber →L[ℂ] ContinuousSpinFiber`.
4. **Full `(ρ, ε)` Uniqueness & Topological Irreducibility:**
   `continuousSpin_l2_equiv_imp_eq`, `continuousSpinEquiv_imp_eq`,
   `continuousSpinNeg_l2_equiv_imp_eq`, `wignerContinuousSpinL2_isTopologicallyIrreducible`, and
   `wignerContinuousSpinNegL2_isTopologicallyIrreducible`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function Filter TopologicalSpace MackeyPolar MackeyMassless
open scoped Matrix InnerProductSpace ENNReal Topology MackeyPolar MackeyMassless
noncomputable section

/-! ### Section 1: Continuous-Spin Covariant PVM & PVM Intertwining Bridge -/

private def iso2CSUnitary (ρ : ℝ) (ε : Fin 2) (h : ISO2) : ContinuousSpinFiber ≃ₗᵢ[ℂ] ContinuousSpinFiber where
  toLinearEquiv :=
    { toFun := iso2ContinuousSpinRep ρ ε h, invFun := iso2ContinuousSpinRep ρ ε h⁻¹
      map_add' := map_add _, map_smul' := map_smul _
      left_inv := fun v => by
        simpa using congr_arg (fun L : ContinuousSpinFiber →ₗᵢ[ℂ] ContinuousSpinFiber => L v)
          (by rw [← map_mul, inv_mul_cancel, map_one] : iso2ContinuousSpinRep ρ ε h⁻¹ * iso2ContinuousSpinRep ρ ε h = 1)
      right_inv := fun v => by
        simpa using congr_arg (fun L : ContinuousSpinFiber →ₗᵢ[ℂ] ContinuousSpinFiber => L v)
          (by rw [← map_mul, mul_inv_cancel, map_one] : iso2ContinuousSpinRep ρ ε h * iso2ContinuousSpinRep ρ ε h⁻¹ = 1) }
  norm_map' := (iso2ContinuousSpinRep ρ ε h).norm_map

lemma wignerContinuousSpinL2Rep_trans_ae (ρ : ℝ) (ε : Fin 2) (a : Momentum) (φ : WignerContinuousSpinL2) :
    wignerContinuousSpinL2Rep ρ ε (poincareTrans a) φ =ᵐ[lorentzNullMeasure]
      fun q => Complex.exp (I * (minkDot a (lightConeVec q) : ℂ)) • φ q := by
  filter_upwards [wignerContinuousSpinL2Op_coeFn ρ ε (poincareTrans a) φ, ae_ne_zero_null] with q hq hq0
  change (wignerContinuousSpinL2Op ρ ε (poincareTrans a) φ) q = _; rw [hq]
  have hfib : wignerCSFiberOp ρ ε (poincareTrans a) q (φ (boostSpatialNull (poincareTrans a).rot⁻¹ q)) =
      Complex.exp (I * (minkDot a (lightConeVec q) : ℂ)) •
        iso2ContinuousSpinRep ρ ε (wignerISO2Spatial 1 (boostSpatialNull (1 : SL2C)⁻¹ q)) (φ (boostSpatialNull (1 : SL2C)⁻¹ q)) := by
    simp only [wignerCSFiberOp, hq0, ↓reduceDIte, poincareTrans]; rfl
  rw [hfib]; simp only [inv_one, boostSpatialNull_one, id_eq, wignerISO2Spatial, hq0, ↓reduceDIte, masslessWignerISO2_one, map_one]; rfl

lemma wignerContinuousSpinL2Rep_rot_ae (ρ : ℝ) (ε : Fin 2) (A : SL2C) (φ : WignerContinuousSpinL2) :
    wignerContinuousSpinL2Rep ρ ε (poincareRot A) φ =ᵐ[lorentzNullMeasure]
      fun q => iso2CSUnitary ρ ε (wignerISO2Spatial A (boostSpatialNull A⁻¹ q)) (φ (boostSpatialNull A⁻¹ q)) := by
  filter_upwards [wignerContinuousSpinL2Op_coeFn ρ ε (poincareRot A) φ, ae_ne_zero_null] with q hq hq0
  change (wignerContinuousSpinL2Op ρ ε (poincareRot A) φ) q = _
  rw [hq]; change wignerCSFiberOp ρ ε (poincareRot A) q (φ (boostSpatialNull A⁻¹ q)) = _
  have hfib : wignerCSFiberOp ρ ε (poincareRot A) q (φ (boostSpatialNull A⁻¹ q)) =
      Complex.exp (I * (minkDot (0 : Momentum) (lightConeVec q) : ℂ)) •
        iso2ContinuousSpinRep ρ ε (wignerISO2Spatial A (boostSpatialNull A⁻¹ q)) (φ (boostSpatialNull A⁻¹ q)) := by
    simp only [wignerCSFiberOp, hq0, ↓reduceDIte, poincareRot]; rfl
  rw [hfib, minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]; rfl

/-- Explicit covariant momentum PVM for `wignerContinuousSpinL2Rep ρ ε` acting by `indMulOp`. -/
def wignerContinuousSpinL2PVM (ρ : ℝ) (ε : Fin 2) : CovariantMomentumPVM (wignerContinuousSpinL2Rep ρ ε) :=
  masslessCocyclePVM (wignerContinuousSpinL2Rep_trans_ae ρ ε) (wignerContinuousSpinL2Rep_rot_ae ρ ε)

lemma wignerContinuousSpinL2PVM_apply (ρ : ℝ) (ε : Fin 2) (s : Set Momentum) :
    (wignerContinuousSpinL2PVM ρ ε).E s = indMulOp (E := ContinuousSpinFiber) lorentzNullMeasure (lightConeVec ⁻¹' s) := rfl

section PVMPushforward
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private lemma lie_adjoint_eq_symm (W : H₁ ≃ₗᵢ[ℂ] H₂) :
    ContinuousLinearMap.adjoint W.toLinearIsometry.toContinuousLinearMap = W.symm.toLinearIsometry.toContinuousLinearMap :=
  ((ContinuousLinearMap.eq_adjoint_iff W.symm.toLinearIsometry.toContinuousLinearMap
    W.toLinearIsometry.toContinuousLinearMap).mpr fun x y => by simpa using (W.inner_map_map (W.symm x) y).symm).symm

private def pushforwardCovariantPVM {U₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)} {U₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)}
    (P₁ : CovariantMomentumPVM U₁) (e : PoincareUnitaryEquiv U₁ U₂) : CovariantMomentumPVM U₂ :=
  let W := e.1; let WC := W.toLinearIsometry.toContinuousLinearMap; let WCs := W.symm.toLinearIsometry.toContinuousLinearMap
  have hWs_U (g : PoincareCover) (y : H₂) : W.symm (U₂ g y) = U₁ g (W.symm y) :=
    W.injective (by rw [W.apply_symm_apply, e.2 g (W.symm y), W.apply_symm_apply])
  let base : MomentumPVM H₂ :=
    { E := fun s => WC ∘L P₁.E s ∘L WCs
      idem := fun hs => ContinuousLinearMap.ext fun ψ => by
        change W (P₁.E _ (W.symm (W (P₁.E _ (W.symm ψ))))) = W (P₁.E _ (W.symm ψ))
        rw [W.symm_apply_apply]; exact congr_arg W (congr_arg (fun L => L (W.symm ψ)) (P₁.idem hs))
      selfAdj := fun hs => by
        simp only [WC, WCs, ContinuousLinearMap.adjoint_comp, lie_adjoint_eq_symm,
          LinearIsometryEquiv.symm_symm, P₁.selfAdj hs, ContinuousLinearMap.comp_assoc]
      univ := ContinuousLinearMap.ext fun ψ => by change W (P₁.E Set.univ (W.symm ψ)) = ψ; rw [P₁.univ]; exact W.apply_symm_apply ψ
      empty := ContinuousLinearMap.ext fun ψ => by change W (P₁.E ∅ (W.symm ψ)) = 0; rw [P₁.empty]; exact map_zero W
      inter := fun hs ht => ContinuousLinearMap.ext fun ψ => by
        change W (P₁.E (_ ∩ _) (W.symm ψ)) = W (P₁.E _ (W.symm (W (P₁.E _ (W.symm ψ)))))
        rw [W.symm_apply_apply]; exact congr_arg W (congr_arg (fun L => L (W.symm ψ)) (P₁.inter hs ht))
      sUnion_hasSum := fun f hm hd ψ => by simpa [Function.comp_def, WC, WCs] using (P₁.sUnion_hasSum f hm hd (W.symm ψ)).map WC WC.continuous }
  { toMomentumPVM := base
    comm_trans := fun hs a => ContinuousLinearMap.ext fun ψ => by
      change W (P₁.E _ (W.symm (U₂ (poincareTrans a) ψ))) = U₂ (poincareTrans a) (W (P₁.E _ (W.symm ψ)))
      rw [hWs_U, ← e.2]; exact congr_arg W (congr_arg (fun L => L (W.symm ψ)) (P₁.comm_trans hs a))
    covariant := fun A {s} hs => ContinuousLinearMap.ext fun ψ => by
      change U₂ (poincareRot A) (W (P₁.E s (W.symm (U₂ (poincareRot A⁻¹) ψ)))) = W (P₁.E (sl2Act A '' s) (W.symm ψ))
      rw [hWs_U, ← e.2]; exact congr_arg W (congr_arg (fun L => L (W.symm ψ)) (P₁.covariant A hs))
    trans_spectral := fun a ψ => by
      have hmeas : base.spectralMeasure ψ = P₁.toMomentumPVM.spectralMeasure (W.symm ψ) := Measure.ext fun s hs => by
        rw [base.spectralMeasure_apply ψ hs, P₁.toMomentumPVM.spectralMeasure_apply (W.symm ψ) hs]
        change ENNReal.ofReal (‖W (P₁.E s (W.symm ψ))‖ ^ 2) = _; rw [W.norm_map]
      rw [hmeas, ← P₁.trans_spectral a (W.symm ψ), ← W.inner_map_map (W.symm ψ), W.apply_symm_apply, e.2 (poincareTrans a) (W.symm ψ), W.apply_symm_apply] }

private lemma intertwines_pvm_of_unitaryEquiv {U₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)} {U₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)}
    (P₁ : CovariantMomentumPVM U₁) (P₂ : CovariantMomentumPVM U₂) (e : PoincareUnitaryEquiv U₁ U₂)
    {s : Set Momentum} (hs : MeasurableSet s) :
    e.1.toLinearIsometry.toContinuousLinearMap ∘L P₁.E s = P₂.E s ∘L e.1.toLinearIsometry.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun ψ => by
    simpa [pushforwardCovariantPVM, e.1.symm_apply_apply] using
      congr_arg (fun L : H₂ →L[ℂ] H₂ => L (e.1 ψ)) (covariantMomentumPVM_unique (pushforwardCovariantPVM P₁ e) P₂ hs)

private lemma proj_comm_pvm_of_invariant {U : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)} (P : CovariantMomentumPVM U)
    (S : Submodule ℂ H₁) (hScl : IsClosed (S : Set H₁)) (hSinv : ∀ g : PoincareCover, ∀ ψ ∈ S, U g ψ ∈ S)
    {s : Set Momentum} (hs : MeasurableSet s) :
    have : CompleteSpace S := hScl.completeSpace_coe
    S.starProjection ∘L P.E s = P.E s ∘L S.starProjection := by
  have : CompleteSpace S := hScl.completeSpace_coe
  let Q : H₁ →L[ℂ] H₁ := S.starProjection
  have hQ_idem (x : H₁) : Q (Q x) = Q x := Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S x)
  have hQ_comm := (starProjection_comm_unitary U S).mp hSinv
  let Rclm : H₁ →L[ℂ] H₁ := (2 : ℂ) • Q - 1
  have hR_inv (x : H₁) : Rclm (Rclm x) = x := by
    simp only [Rclm, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, map_sub, map_smul, hQ_idem]; module
  have hR_norm (x : H₁) : ‖Rclm x‖ = ‖x‖ := by
    have horth : ⟪Q x, x - Q x⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem S x)
      (Submodule.sub_starProjection_mem_orthogonal (K := S) x)
    have hR_eq : Rclm x = Q x - (x - Q x) := by simp only [Rclm, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self]; module
    have hsq : ‖Rclm x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hR_eq, norm_sub_sq (𝕜 := ℂ), horth]; conv_rhs => rw [show x = Q x + (x - Q x) by abel, norm_add_sq (𝕜 := ℂ), horth]
      simp
    nlinarith [norm_nonneg (Rclm x), norm_nonneg x]
  let R : H₁ ≃ₗᵢ[ℂ] H₁ :=
    { toLinearEquiv := { toFun := Rclm, invFun := Rclm, map_add' := map_add Rclm, map_smul' := map_smul Rclm, left_inv := hR_inv, right_inv := hR_inv }
      norm_map' := hR_norm }
  have hR_pvm := intertwines_pvm_of_unitaryEquiv P P ⟨R, fun g ψ => by
    change (2 : ℂ) • Q (U g ψ) - U g ψ = U g ((2 : ℂ) • Q ψ - ψ)
    rw [map_sub, map_smul, show Q (U g ψ) = U g (Q ψ) from congr_arg (fun L => L ψ) (hQ_comm g)]⟩ hs
  refine ContinuousLinearMap.ext fun ψ => ?_
  have h1 := congr_arg (fun L : H₁ →L[ℂ] H₁ => L ψ) hR_pvm
  change (2 : ℂ) • Q (P.E s ψ) - P.E s ψ = P.E s ((2 : ℂ) • Q ψ - ψ) at h1; rw [map_sub, map_smul] at h1
  exact smul_right_injective H₁ (by norm_num : (2 : ℂ) ≠ 0) (by simpa using congr_arg (· + P.E s ψ) h1)

end PVMPushforward

private lemma lp_clm_eq_of_indicatorConstLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {μ : Measure (Fin 3 → ℝ)} (T S : Lp E 2 μ →L[ℂ] Lp E 2 μ)
    (h : ∀ (v : E) (s : Set (Fin 3 → ℝ)) (hs : MeasurableSet s) (hμs : μ s < ∞),
      T (indicatorConstLp 2 hs hμs.ne v) = S (indicatorConstLp 2 hs hμs.ne v)) : T = S :=
  ContinuousLinearMap.ext fun ψ =>
    Lp.induction (p := 2) (by norm_num) (motive := fun ψ => T ψ = S ψ)
      (fun v s hs hμs => h v s hs hμs) (fun _ _ _ _ _ hf hg => by rw [map_add, map_add, hf, hg])
      (isClosed_eq T.continuous S.continuous) ψ

private lemma constMulCLM_proj_dichotomy {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {μ : Measure (Fin 3 → ℝ)} {B : Set (Fin 3 → ℝ)} (hBm : MeasurableSet B) (hBpos : 0 < μ B) (hBfin : μ B < ∞)
    {G : Type*} [Group G] {σ : G →* (K →ₗᵢ[ℂ] K)} (hirr : IsUnitaryIrreducible σ)
    (S : Submodule ℂ (Lp K 2 μ)) (hScl : IsClosed (S : Set (Lp K 2 μ))) (Q₀ : K →L[ℂ] K)
    (hQ₀_int : ∀ g : G, Q₀ ∘L (σ g).toContinuousLinearMap = (σ g).toContinuousLinearMap ∘L Q₀)
    (hQ₀_eq : have : CompleteSpace S := hScl.completeSpace_coe; S.starProjection = constMulCLM μ Q₀) :
    S = ⊥ ∨ S = ⊤ := by
  have : CompleteSpace S := hScl.completeSpace_coe
  have hQ₀_idem : Q₀ ∘L Q₀ = Q₀ := constMulCLM_injective hBm hBpos hBfin (by
    rw [constMulCLM_comp, ← hQ₀_eq]
    exact ContinuousLinearMap.ext fun ψ => Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S ψ))
  have hQ₀_sa : ContinuousLinearMap.adjoint Q₀ = Q₀ := constMulCLM_injective hBm hBpos hBfin (by
    rw [← constMulCLM_adjoint, ← hQ₀_eq]; exact starProjection_selfAdj S)
  obtain ⟨hcl, hproj⟩ := range_proj_eq hQ₀_idem hQ₀_sa
  have : CompleteSpace (LinearMap.range Q₀.toLinearMap) := hcl.completeSpace_coe
  rcases hirr.2 (LinearMap.range Q₀.toLinearMap) hcl ((starProjection_comm_unitary σ _).mpr ((hproj inferInstance).symm ▸ hQ₀_int)) with hbot | htop
  · left; have h0 : Q₀ = 0 := ContinuousLinearMap.ext fun v => (Submodule.mem_bot ℂ).mp (hbot ▸ (⟨v, rfl⟩ : Q₀ v ∈ LinearMap.range Q₀.toLinearMap))
    exact eq_bot_iff.mpr fun ψ hψ => by
      have h0' : S.starProjection ψ = 0 := by rw [hQ₀_eq, h0, constMulCLM_zero]; rfl
      simpa [h0'] using (Submodule.starProjection_eq_self_iff.mpr hψ).symm
  · right; have h1 : Q₀ = 1 := ContinuousLinearMap.ext fun v => by
      obtain ⟨x, hx⟩ : v ∈ LinearMap.range Q₀.toLinearMap := htop ▸ trivial
      rw [← hx]; exact congr_arg (fun L : K →L[ℂ] K => L x) hQ₀_idem
    exact eq_top_iff.mpr fun ψ _ => Submodule.starProjection_eq_self_iff.mp (by rw [hQ₀_eq, h1, constMulCLM_one]; rfl)

/-! ### Section 2: Continuity of `wignerISO2Spatial` on `nullOpen` & Mackey Intertwiner Theorem -/

private lemma lorentzNullMeasure_open_pos_at_base {W : Set (Fin 3 → ℝ)} (hWo : IsOpen W)
    (hqW : nullBaseSpatial ∈ W) : 0 < lorentzNullMeasure W := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWo nullBaseSpatial hqW
  refine lt_of_lt_of_le ?_ (measure_mono hball); rw [lorentzNullMeasure, withDensity_apply _ Metric.isOpen_ball.measurableSet]
  refine (lintegral_pos_iff_support (measurable_invNullEnergyDensity.ennreal_ofReal.mono le_rfl le_rfl)).mpr ?_
  have hsup : Metric.ball nullBaseSpatial (min r (1 / 2)) ⊆
      Function.support (fun q => ENNReal.ofReal (invNullEnergyDensity q)) ∩ Metric.ball nullBaseSpatial r := fun q hq => by
    have hlt := Metric.mem_ball.mp hq
    have h2 : |q 2 - 1| < 1 / 2 := by
      have := (dist_pi_lt_iff (lt_min hr (by norm_num))).mp hlt 2; simp [Real.dist_eq, nullBaseSpatial] at this; linarith [this.2]
    exact ⟨(ENNReal.ofReal_pos.mpr (invNullEnergyDensity_pos fun h => by subst h; norm_num at h2)).ne', Metric.mem_ball.mpr (lt_of_lt_of_le hlt (min_le_left _ _))⟩
  rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume nullBaseSpatial (lt_min hr (by norm_num))) (measure_mono hsup)

private lemma continuousOn_wignerISO2Spatial_boost (A : SL2C) :
    ContinuousOn (fun q : Fin 3 → ℝ => wignerISO2Spatial A (boostSpatialNull A⁻¹ q))
      (nullOpen ∩ boostSpatialNull A⁻¹ ⁻¹' nullOpen) := by
  let U := nullOpen ∩ boostSpatialNull A⁻¹ ⁻¹' nullOpen; rw [continuousOn_iff_continuous_domRestrict]
  let α : (Fin 3 → ℝ) → ℂ := fun q => (Real.sqrt ((lightConeEnergy q + q 2) / 2) : ℂ)
  let Bmat : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun q => !![α q, 0; ((q 0 : ℂ) + (q 1 : ℂ) * I) / (2 * α q), (α q)⁻¹]
  have hα_pos (q : Fin 3 → ℝ) (hq : q ∈ nullOpen) : 0 < Real.sqrt ((lightConeEnergy q + q 2) / 2) :=
    Real.sqrt_pos.mpr (by have : 0 < lightConeEnergy q + q 2 := hq; linarith)
  have hα_cont : Continuous α :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((continuous_lightConeEnergy.add (continuous_apply 2)).div_const 2))
  have hB_cont {f : U → Fin 3 → ℝ} (hf : Continuous f) (hmem : ∀ x : U, f x ∈ nullOpen) :
      Continuous fun x : U => Bmat (f x) := continuous_pi fun i => continuous_pi fun j => by
    fin_cases i <;> fin_cases j
    · exact hα_cont.comp hf
    · exact continuous_const
    · exact ((Complex.continuous_ofReal.comp ((continuous_apply 0).comp hf)).add
        ((Complex.continuous_ofReal.comp ((continuous_apply 1).comp hf)).mul continuous_const)).div
        (continuous_const.mul (hα_cont.comp hf)) fun x => mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (hα_pos _ (hmem x)).ne')
    · exact (hα_cont.comp hf).inv₀ fun x => Complex.ofReal_ne_zero.mpr (hα_pos _ (hmem x)).ne'
  have hB1 : Continuous fun x : U => Bmat x.1 := hB_cont continuous_subtype_val fun x => x.2.1
  have hB2 : Continuous fun x : U => Bmat (boostSpatialNull A⁻¹ x.1) :=
    hB_cont ((continuous_boostSpatialNull A⁻¹).comp continuous_subtype_val) fun x => x.2.2
  have hAdj : Continuous fun x : U => Matrix.adjugate (Bmat x.1) := by
    have he (r c : Fin 2) : Continuous fun x : U => Bmat x.1 r c := (continuous_apply c).comp ((continuous_apply r).comp hB1)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j
    · exact (he 1 1).congr fun _ => by simp [Matrix.adjugate_fin_two]
    · exact (he 0 1).neg.congr fun _ => by simp [Matrix.adjugate_fin_two]
    · exact (he 1 0).neg.congr fun _ => by simp [Matrix.adjugate_fin_two]
    · exact (he 0 0).congr fun _ => by simp [Matrix.adjugate_fin_two]
  have hWmat : Continuous fun x : U => Matrix.adjugate (Bmat x.1) * A.1 * Bmat (boostSpatialNull A⁻¹ x.1) :=
    (hAdj.mul continuous_const).mul hB2
  have hWeq (x : U) : (masslessWigner A (lightConeChart (boostSpatialNull A⁻¹ x.1) (boostSpatialNull_ne_zero A⁻¹ (nullOpen_ne_zero x.2.1)))).1 =
      Matrix.adjugate (Bmat x.1) * A.1 * Bmat (boostSpatialNull A⁻¹ x.1) := by
    have hq0 := nullOpen_ne_zero x.2.1; have hq1 := boostSpatialNull_ne_zero A⁻¹ hq0
    have hact : sl2ActLightCone A (lightConeChart (boostSpatialNull A⁻¹ x.1) hq1) = lightConeChart x.1 hq0 := by
      rw [lightConeChart_boostSpatialNull A⁻¹ hq0, ← sl2ActLightCone_mul, mul_inv_cancel, sl2ActLightCone_one]
    change ((masslessBoost (sl2ActLightCone A (lightConeChart (boostSpatialNull A⁻¹ x.1) hq1)))⁻¹.1 * A.1 *
      (masslessBoost (lightConeChart (boostSpatialNull A⁻¹ x.1) hq1)).1) = _
    rw [hact, sl2_inv_val]
    have hb1 : (masslessBoost (lightConeChart x.1 hq0)).1 = Bmat x.1 := by
      have hpos : 0 < lightConeEnergy x.1 + x.1 2 := x.2.1; simp [masslessBoost, lightConeChart, lightConeVec, hpos, Bmat, α]
    have hb2 : (masslessBoost (lightConeChart (boostSpatialNull A⁻¹ x.1) hq1)).1 = Bmat (boostSpatialNull A⁻¹ x.1) := by
      have hpos : 0 < lightConeEnergy (boostSpatialNull A⁻¹ x.1) + (boostSpatialNull A⁻¹ x.1) 2 := x.2.2
      simp [masslessBoost, lightConeChart, lightConeVec, hpos, Bmat, α]
    rw [hb1, hb2]
  have h00 : Continuous fun x : U => (wignerISO2Spatial A (boostSpatialNull A⁻¹ x.1)).angle :=
    Continuous.subtype_mk (((continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hWmat)).congr fun x => by
      have hq1 := boostSpatialNull_ne_zero A⁻¹ (nullOpen_ne_zero x.2.1); simp only [wignerISO2Spatial, hq1, ↓reduceDIte]
      exact congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) (hWeq x).symm) _
  have h01 : Continuous fun x : U => (wignerISO2Spatial A (boostSpatialNull A⁻¹ x.1)).trans :=
    (((continuous_apply (1 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hWmat)).mul
      ((continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hWmat))).congr fun x => by
      have hq1 := boostSpatialNull_ne_zero A⁻¹ (nullOpen_ne_zero x.2.1); simp only [wignerISO2Spatial, hq1, ↓reduceDIte]
      change (Matrix.adjugate (Bmat x.1) * A.1 * Bmat (boostSpatialNull A⁻¹ x.1)) 0 1 *
        (Matrix.adjugate (Bmat x.1) * A.1 * Bmat (boostSpatialNull A⁻¹ x.1)) 0 0 =
        (masslessWigner A (lightConeChart (boostSpatialNull A⁻¹ x.1) hq1)).1 0 1 *
          (masslessWigner A (lightConeChart (boostSpatialNull A⁻¹ x.1) hq1)).1 0 0
      rw [hWeq x]
  exact (iso2Homeo.continuous.comp (h00.prodMk h01)).congr fun _ => rfl

private def nullShellPart (n : ℕ) : Set (Fin 3 → ℝ) := nullShell n \ ⋃ k < n, nullShell k
private lemma measurableSet_nullShellPart (n : ℕ) : MeasurableSet (nullShellPart n) :=
  (measurableSet_nullShell n).diff (MeasurableSet.biUnion (Set.to_countable _) fun k _ => measurableSet_nullShell k)
private lemma pairwise_disjoint_nullShellPart : Pairwise (Disjoint on nullShellPart) :=
  fun _ _ hij => Set.disjoint_left.mpr fun _ hi hj =>
    (lt_or_gt_of_ne hij).elim (fun hlt => hj.2 (Set.mem_biUnion hlt hi.1)) (fun hgt => hi.2 (Set.mem_biUnion hgt hj.1))
private lemma lorentzNullMeasure_nullShellPart_lt_top (n : ℕ) : lorentzNullMeasure (nullShellPart n) < ∞ :=
  lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lorentzNullMeasure_nullShell_lt_top n)
private lemma ae_exists_mem_nullShellPart : ∀ᵐ q ∂lorentzNullMeasure, ∃ n, q ∈ nullShellPart n :=
  ae_ne_zero_null.mono fun q hq0 => by
    classical
    obtain ⟨n, hn1⟩ := exists_nat_gt (max (lightConeEnergy q) (lightConeEnergy q)⁻¹)
    have hmem : ∃ m, q ∈ nullShell m := ⟨n, (div_le_iff₀ (by positivity)).mpr (by
      have := (inv_lt_iff_one_lt_mul₀ (lightConeEnergy_pos hq0)).mp (lt_of_le_of_lt (le_max_right _ _) hn1); nlinarith),
      by linarith [lt_of_le_of_lt (le_max_left _ _) hn1]⟩
    exact ⟨Nat.find hmem, Nat.find_spec hmem, fun h => by obtain ⟨k, hk, hqk⟩ := Set.mem_iUnion₂.mp h; exact Nat.find_min hmem hk hqk⟩
private lemma boostSpatialNull_cancel_left (A : SL2C) (q : Fin 3 → ℝ) : boostSpatialNull A (boostSpatialNull A⁻¹ q) = q := by
  rw [← Function.comp_apply (f := boostSpatialNull A), ← boostSpatialNull_mul, mul_inv_cancel, boostSpatialNull_one]; rfl

private lemma wignerCSFiberOp_bMat_eq_id (ρ : ℝ) (ε : Fin 2) (x : Fin 3 → ℝ) {q : Fin 3 → ℝ}
    (hq : q ∈ nullOpen) (v : ContinuousSpinFiber) : wignerCSFiberOp ρ ε (poincareRot (bMat x)) q v = v := by
  have hq0 := nullOpen_ne_zero hq; have hq1 := boostSpatialNull_ne_zero (bMat x)⁻¹ hq0
  have h1 := congr_arg (fun L : ContinuousSpinFiber →ₗᵢ[ℂ] ContinuousSpinFiber => L v) (inducedMasslessFiber_bMat (iso2ContinuousSpinRep ρ ε) x q hq)
  have hfib : wignerCSFiberOp ρ ε (poincareRot (bMat x)) q v =
      Complex.exp (I * (minkDot (0 : Momentum) (lightConeChart q hq0).1 : ℂ)) •
        iso2ContinuousSpinRep ρ ε (masslessWignerISO2 (bMat x) (lightConeChart (boostSpatialNull (bMat x)⁻¹ q) hq1)) v := by
    simp only [wignerCSFiberOp, hq0, ↓reduceDIte, poincareRot, wignerISO2Spatial, hq1]; rfl
  rw [hfib]; simpa only [inducedMasslessFiber, hq0, ↓reduceDIte, poincareRot, LinearIsometry.coe_mk,
    LinearIsometry.coe_toLinearMap, LinearMap.smul_apply, LinearIsometry.id_apply] using h1

private lemma continuousSpin_intertwiner_const_on_indicator (ρ₁ ρ₂ : ℝ) (ε₁ ε₂ : Fin 2)
    (T : WignerContinuousSpinL2 →L[ℂ] WignerContinuousSpinL2)
    (hT_U : ∀ g : PoincareCover, T ∘L (wignerContinuousSpinL2Rep ρ₁ ε₁ g).toContinuousLinearMap =
        (wignerContinuousSpinL2Rep ρ₂ ε₂ g).toContinuousLinearMap ∘L T)
    (hT_ind : ∀ t : Set (Fin 3 → ℝ), MeasurableSet t →
      T ∘L indMulOp (E := ContinuousSpinFiber) lorentzNullMeasure t = indMulOp (E := ContinuousSpinFiber) lorentzNullMeasure t ∘L T)
    (v : ContinuousSpinFiber) :
    ∃ w : ContinuousSpinFiber, ∀ (E : Set (Fin 3 → ℝ)) (hEm : MeasurableSet E) (hEfin : lorentzNullMeasure E < ∞),
      T (indicatorConstLp 2 hEm hEfin.ne v) = indicatorConstLp 2 hEm hEfin.ne w := by
  classical
  let μ := lorentzNullMeasure; have hDm := measurableSet_nullShellPart
  have hDd := pairwise_disjoint_nullShellPart; have hDfin := lorentzNullMeasure_nullShellPart_lt_top
  let gn (n : ℕ) := (Lp.aestronglyMeasurable (T (indicatorConstLp 2 (hDm n) (hDfin n).ne v))).mk _
  let F : (Fin 3 → ℝ) → ContinuousSpinFiber := fun q => if h : ∃ n, q ∈ nullShellPart n then gn (Nat.find h) q else 0
  have hF_eq (n : ℕ) {q : Fin 3 → ℝ} (hq : q ∈ nullShellPart n) : F q = gn n q := by
    have hex : ∃ k, q ∈ nullShellPart k := ⟨n, hq⟩
    simp [F, hex, show Nat.find hex = n by by_contra hne; exact Set.disjoint_left.mp (hDd hne) (Nat.find_spec hex) hq]
  have hF_sm : StronglyMeasurable F := stronglyMeasurable_of_tendsto atTop
    (fun N => Finset.stronglyMeasurable_fun_sum (Finset.range N) fun n _ => ((Lp.aestronglyMeasurable _).stronglyMeasurable_mk).indicator (hDm n))
    (tendsto_pi_nhds.mpr fun q => by
      by_cases hex : ∃ n, q ∈ nullShellPart n
      · obtain ⟨n, hqn⟩ := hex; exact tendsto_atTop_of_eventually_const (i₀ := n + 1) fun N hN => by
          rw [Finset.sum_eq_single n (fun k _ hkn => Set.indicator_of_notMem (Set.disjoint_left.mp (hDd hkn.symm) hqn) _)
            (fun hn => absurd (Finset.mem_range.mpr (by omega)) hn), Set.indicator_of_mem hqn, hF_eq n hqn]
      · exact tendsto_const_nhds.congr fun N => by
          simp only [F, hex, ↓reduceDIte]; exact (Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (fun hqk => hex ⟨k, hqk⟩) _).symm)
  have hT_indE (E : Set (Fin 3 → ℝ)) (hEm : MeasurableSet E) (hEfin : μ E < ∞) :
      T (indicatorConstLp 2 hEm hEfin.ne v) =ᵐ[μ] E.indicator F := by
    let ψ := indicatorConstLp 2 hEm hEfin.ne v
    have hpiece (n : ℕ) : (nullShellPart n).indicator (T ψ) =ᵐ[μ] (E ∩ nullShellPart n).indicator F := by
      have hs1 : indMulOp (E := ContinuousSpinFiber) μ (nullShellPart n) ψ =
          indMulOp (E := ContinuousSpinFiber) μ (E ∩ nullShellPart n) (indicatorConstLp 2 (hDm n) (hDfin n).ne v) := Lp.ext (by
        filter_upwards [indMulOp_coeFn (hDm n) ψ, indMulOp_coeFn (hEm.inter (hDm n)) (indicatorConstLp 2 (hDm n) (hDfin n).ne v),
          indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := v),
          indicatorConstLp_coeFn (p := 2) (hs := hDm n) (hμs := (hDfin n).ne) (c := v)] with q h1 h2 h3 h4
        rw [h1, h2]; by_cases hqD : q ∈ nullShellPart n <;> by_cases hqE : q ∈ E <;> simp [Set.indicator, hqD, hqE, ψ, h3, h4])
      have hs2 : indMulOp (E := ContinuousSpinFiber) μ (nullShellPart n) (T ψ) =
          indMulOp (E := ContinuousSpinFiber) μ (E ∩ nullShellPart n) (T (indicatorConstLp 2 (hDm n) (hDfin n).ne v)) :=
        (congr_arg (fun L : WignerContinuousSpinL2 →L[ℂ] WignerContinuousSpinL2 => L ψ) (hT_ind (nullShellPart n) (hDm n))).symm.trans
          ((congr_arg T hs1).trans (congr_arg (fun L : WignerContinuousSpinL2 →L[ℂ] WignerContinuousSpinL2 =>
            L (indicatorConstLp 2 (hDm n) (hDfin n).ne v)) (hT_ind (E ∩ nullShellPart n) (hEm.inter (hDm n)))))
      filter_upwards [indMulOp_coeFn (hDm n) (T ψ), indMulOp_coeFn (hEm.inter (hDm n)) (T (indicatorConstLp 2 (hDm n) (hDfin n).ne v)),
        (Lp.aestronglyMeasurable (T (indicatorConstLp 2 (hDm n) (hDfin n).ne v))).ae_eq_mk] with q h1 h2 h3
      have heq : (nullShellPart n).indicator (T ψ) q = (E ∩ nullShellPart n).indicator (T (indicatorConstLp 2 (hDm n) (hDfin n).ne v)) q := by
        rw [← h1, ← h2, hs2]
      rw [heq]; by_cases hq : q ∈ E ∩ nullShellPart n
      · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, h3, hF_eq n hq.2]
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
    filter_upwards [ae_exists_mem_nullShellPart, ae_all_iff.mpr hpiece] with q ⟨n, hqn⟩ hall
    have hn := hall n; rw [Set.indicator_of_mem hqn] at hn; rw [hn]; by_cases hqE : q ∈ E <;> simp [Set.indicator, hqE, hqn]
  have hFb_inv (x : Fin 3 → ℝ) : ∀ᵐ y ∂volume, F (nullBChart (bMul x y)) = F (nullBChart y) := by
    let A : SL2C := bMat (-x)
    have hF_shift : ∀ᵐ q ∂μ, F q = F (boostSpatialNull A⁻¹ q) := by
      have hpiece (n : ℕ) : ∀ᵐ q ∂μ, q ∈ nullShellPart n → F q = F (boostSpatialNull A⁻¹ q) := by
        let B := boostSpatialNull A ⁻¹' nullShellPart n
        have hBm : MeasurableSet B := (continuous_boostSpatialNull A).measurable (hDm n)
        have hBfin : μ B < ∞ := by
          change μ (boostSpatialNull A ⁻¹' nullShellPart n) < ∞
          rw [← Measure.map_apply (continuous_boostSpatialNull A).measurable (hDm n), lorentzNullMeasure_map_boostSpatialNull A]; exact hDfin n
        let ψ := indicatorConstLp 2 hBm hBfin.ne v
        have hU1_eq : wignerContinuousSpinL2Rep ρ₁ ε₁ (poincareRot A) ψ = indicatorConstLp 2 (hDm n) (hDfin n).ne v := Lp.ext (by
          filter_upwards [wignerContinuousSpinL2Op_coeFn ρ₁ ε₁ (poincareRot A) ψ, ae_mem_nullOpen,
            (measurePreserving_boostSpatialNull A⁻¹).quasiMeasurePreserving.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := v)),
            indicatorConstLp_coeFn (p := 2) (hs := hDm n) (hμs := (hDfin n).ne) (c := v)] with q h1 hqo h2 h3
          simp only [Function.comp_apply] at h2; change (wignerContinuousSpinL2Op ρ₁ ε₁ (poincareRot A) ψ) q = _
          rw [h1, wignerCSFiberOp_bMat_eq_id ρ₁ ε₁ (-x) hqo]; change (indicatorConstLp 2 hBm hBfin.ne v) (boostSpatialNull A⁻¹ q) = _; rw [h2, h3]
          have hmem : boostSpatialNull A⁻¹ q ∈ B ↔ q ∈ nullShellPart n := by simp only [B, Set.mem_preimage, boostSpatialNull_cancel_left]
          by_cases hqD : q ∈ nullShellPart n
          · rw [Set.indicator_of_mem (hmem.mpr hqD), Set.indicator_of_mem hqD]
          · rw [Set.indicator_of_notMem (mt hmem.mp hqD), Set.indicator_of_notMem hqD])
        have hEq := congr_arg (fun L => L ψ) (hT_U (poincareRot A))
        change T (wignerContinuousSpinL2Rep ρ₁ ε₁ (poincareRot A) ψ) = wignerContinuousSpinL2Rep ρ₂ ε₂ (poincareRot A) (T ψ) at hEq; rw [hU1_eq] at hEq
        filter_upwards [hT_indE (nullShellPart n) (hDm n) (hDfin n), wignerContinuousSpinL2Op_coeFn ρ₂ ε₂ (poincareRot A) (T ψ),
          (measurePreserving_boostSpatialNull A⁻¹).quasiMeasurePreserving.ae_eq_comp (hT_indE B hBm hBfin), ae_mem_nullOpen] with q h1 h2 h3 hqo hqD
        simp only [Function.comp_apply] at h3
        have hEq_q : (T (indicatorConstLp 2 (hDm n) (hDfin n).ne v)) q = (wignerContinuousSpinL2Op ρ₂ ε₂ (poincareRot A) (T ψ)) q :=
          congr_arg (fun χ : WignerContinuousSpinL2 => χ q) hEq
        rw [h1, Set.indicator_of_mem hqD, h2, wignerCSFiberOp_bMat_eq_id ρ₂ ε₂ (-x) hqo] at hEq_q
        change F q = (T (indicatorConstLp 2 hBm hBfin.ne v)) (boostSpatialNull A⁻¹ q) at hEq_q
        have hqB : boostSpatialNull A⁻¹ q ∈ B := by simp only [B, Set.mem_preimage, boostSpatialNull_cancel_left]; exact hqD
        rw [h3, Set.indicator_of_mem hqB] at hEq_q; exact hEq_q
      filter_upwards [ae_exists_mem_nullShellPart, ae_all_iff.mpr hpiece] with q ⟨n, hqn⟩ hall; exact hall n hqn
    let S : Set (Fin 3 → ℝ) := {q | F q ≠ F (boostSpatialNull A⁻¹ q)}
    have hSm : MeasurableSet S := by
      have hsm := (hF_sm.sub (hF_sm.comp_measurable (continuous_boostSpatialNull A⁻¹).measurable)).norm
      rw [show S = (fun q => ‖F q - F (boostSpatialNull A⁻¹ q)‖) ⁻¹' {(0 : ℝ)}ᶜ from Set.ext fun q => by simp [S, sub_eq_zero]]
      exact (measurableSet_singleton (0 : ℝ)).compl.preimage hsm.measurable
    exact (ae_iff.mpr ((nullBChart_null_iff hSm).mp (ae_iff.mp hF_shift))).mono fun y hy => by
      have hnb : boostSpatialNull A⁻¹ (nullBChart y) = nullBChart (bMul x y) := by dsimp only [A]; rw [bMat_inv, neg_neg, boostSpatialNull_bMat_nullBChart]
      rw [hnb] at hy; exact hy.symm
  obtain ⟨w, hw_vol⟩ := ae_const_of_bMul_invariant (hF_sm.comp_measurable continuous_nullBChart.measurable) hFb_inv
  let N : Set (Fin 3 → ℝ) := {q | F q ≠ w}
  have hNm : MeasurableSet N := by
    have hsm : StronglyMeasurable fun q : Fin 3 → ℝ => ‖F q - w‖ := (hF_sm.sub stronglyMeasurable_const).norm
    rw [show N = (fun q => ‖F q - w‖) ⁻¹' {(0 : ℝ)}ᶜ from Set.ext fun q => by simp [N, sub_eq_zero]]
    exact (measurableSet_singleton (0 : ℝ)).compl.preimage hsm.measurable
  have hF_ae : ∀ᵐ q ∂μ, F q = w := ae_iff.mpr ((nullBChart_null_iff hNm).mpr (by simpa [N, ae_iff] using hw_vol))
  refine ⟨w, fun E hEm hEfin => Lp.ext ?_⟩
  filter_upwards [hT_indE E hEm hEfin, indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := w), hF_ae] with q h1 h2 h3
  rw [h1, h2]; by_cases hqE : q ∈ E <;> simp [Set.indicator, hqE, h3]

private lemma constMulCLM_intertwines_iso2_of_cs (ρ₁ ρ₂ : ℝ) (ε₁ ε₂ : Fin 2)
    (T₀ : ContinuousSpinFiber →L[ℂ] ContinuousSpinFiber)
    (hU : ∀ g : PoincareCover, constMulCLM lorentzNullMeasure T₀ ∘L (wignerContinuousSpinL2Rep ρ₁ ε₁ g).toContinuousLinearMap =
        (wignerContinuousSpinL2Rep ρ₂ ε₂ g).toContinuousLinearMap ∘L constMulCLM lorentzNullMeasure T₀) :
    ∀ h : ISO2, T₀ ∘L (iso2ContinuousSpinRep ρ₁ ε₁ h).toContinuousLinearMap =
      (iso2ContinuousSpinRep ρ₂ ε₂ h).toContinuousLinearMap ∘L T₀ := fun h => ContinuousLinearMap.ext fun v => by
  let μ := lorentzNullMeasure; let A : SL2C := iso2ToSL2C h
  have hDm := measurableSet_nullShellPart; have hDfin := lorentzNullMeasure_nullShellPart_lt_top
  have hE₀ : lightConeEnergy nullBaseSpatial = 1 := by simp [lightConeEnergy, nullBaseSpatial, Fin.sum_univ_three]
  have hq₀_open : nullBaseSpatial ∈ nullOpen := by change 0 < lightConeEnergy nullBaseSpatial + nullBaseSpatial 2; rw [hE₀]; simp [nullBaseSpatial]
  have hboost_q₀ : boostSpatialNull A⁻¹ nullBaseSpatial = nullBaseSpatial := by
    rw [show A⁻¹ = iso2ToSL2C h⁻¹ from (map_inv iso2ToSL2C h).symm]; exact boostSpatialNull_iso2_base h⁻¹
  have hU_open : IsOpen (nullOpen ∩ boostSpatialNull A⁻¹ ⁻¹' nullOpen) :=
    isOpen_nullOpen.inter (isOpen_nullOpen.preimage (continuous_boostSpatialNull A⁻¹))
  have hw_contAt : ContinuousAt (fun q : Fin 3 → ℝ => wignerISO2Spatial A (boostSpatialNull A⁻¹ q)) nullBaseSpatial :=
    (continuousOn_wignerISO2Spatial_boost A).continuousAt (hU_open.mem_nhds ⟨hq₀_open, by rw [Set.mem_preimage, hboost_q₀]; exact hq₀_open⟩)
  have hf1 : ContinuousAt (fun q : Fin 3 → ℝ => T₀ (iso2ContinuousSpinRep ρ₁ ε₁ (wignerISO2Spatial A (boostSpatialNull A⁻¹ q)) v)) nullBaseSpatial :=
    T₀.continuous.continuousAt.comp ((iso2ContinuousSpinRep_continuous ρ₁ ε₁ v).continuousAt.comp hw_contAt)
  have hf2 : ContinuousAt (fun q : Fin 3 → ℝ => iso2ContinuousSpinRep ρ₂ ε₂ (wignerISO2Spatial A (boostSpatialNull A⁻¹ q)) (T₀ v)) nullBaseSpatial :=
    (iso2ContinuousSpinRep_continuous ρ₂ ε₂ (T₀ v)).continuousAt.comp hw_contAt
  have hae : ∀ᵐ q ∂μ, T₀ (iso2ContinuousSpinRep ρ₁ ε₁ (wignerISO2Spatial A (boostSpatialNull A⁻¹ q)) v) -
      iso2ContinuousSpinRep ρ₂ ε₂ (wignerISO2Spatial A (boostSpatialNull A⁻¹ q)) (T₀ v) = 0 := by
    have hpiece (n : ℕ) : ∀ᵐ q ∂μ, q ∈ nullShellPart n →
        T₀ (iso2ContinuousSpinRep ρ₁ ε₁ (wignerISO2Spatial A (boostSpatialNull A⁻¹ q)) v) =
          iso2ContinuousSpinRep ρ₂ ε₂ (wignerISO2Spatial A (boostSpatialNull A⁻¹ q)) (T₀ v) := by
      let B := boostSpatialNull A ⁻¹' nullShellPart n
      have hBm : MeasurableSet B := (continuous_boostSpatialNull A).measurable (hDm n)
      have hBfin : μ B < ∞ := by
        change μ (boostSpatialNull A ⁻¹' nullShellPart n) < ∞
        rw [← Measure.map_apply (continuous_boostSpatialNull A).measurable (hDm n), lorentzNullMeasure_map_boostSpatialNull A]; exact hDfin n
      let ψ := indicatorConstLp 2 hBm hBfin.ne v; have hEq := congr_arg (fun L => L ψ) (hU (poincareRot A))
      filter_upwards [constMulCLM_coeFn μ T₀ (wignerContinuousSpinL2Rep ρ₁ ε₁ (poincareRot A) ψ),
        wignerContinuousSpinL2Rep_rot_ae ρ₁ ε₁ A ψ, wignerContinuousSpinL2Rep_rot_ae ρ₂ ε₂ A (constMulCLM μ T₀ ψ),
        (measurePreserving_boostSpatialNull A⁻¹).quasiMeasurePreserving.ae_eq_comp (constMulCLM_coeFn μ T₀ ψ),
        (measurePreserving_boostSpatialNull A⁻¹).quasiMeasurePreserving.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := v))] with q h1 h2 h3 h4 h5 hqD
      simp only [Function.comp_apply] at h4 h5
      have hEq_q : (constMulCLM μ T₀ (wignerContinuousSpinL2Rep ρ₁ ε₁ (poincareRot A) ψ)) q =
          (wignerContinuousSpinL2Rep ρ₂ ε₂ (poincareRot A) (constMulCLM μ T₀ ψ)) q := congr_arg (fun χ : WignerContinuousSpinL2 => χ q) hEq
      have hqB : boostSpatialNull A⁻¹ q ∈ B := by simp only [B, Set.mem_preimage, boostSpatialNull_cancel_left]; exact hqD
      rw [h1, h2, h3, h4, h5, Set.indicator_of_mem hqB] at hEq_q; exact hEq_q
    filter_upwards [ae_exists_mem_nullShellPart, ae_all_iff.mpr hpiece] with q ⟨n, hqn⟩ hall; exact sub_eq_zero.mpr (hall n hqn)
  have h0 := sub_eq_zero.mp (eq_const_of_ae_eq_of_continuousAt (c := (0 : ContinuousSpinFiber)) (hf1.sub hf2) hae
    fun _ hWo hqW => lorentzNullMeasure_open_pos_at_base hWo hqW)
  have hwig : wignerISO2Spatial A (boostSpatialNull A⁻¹ nullBaseSpatial) = h := by
    rw [hboost_q₀]; simp only [wignerISO2Spatial, nullBaseSpatial_ne_zero, ↓reduceDIte, lightConeChart_nullBaseSpatial]
    apply iso2ToSL2C_injective; rw [iso2ToSL2C_masslessWignerISO2]; unfold masslessWigner; rw [sl2ActLightCone_iso2_base h, masslessBoost_base]; simp [A]
  simpa [hwig] using h0

/-- **Continuous-Spin Mackey Intertwiner Theorem:** Any bounded operator `T` intertwining
`wignerContinuousSpinL2Rep ρ₁ ε₁` and `wignerContinuousSpinL2Rep ρ₂ ε₂` and commuting with all
momentum-space indicator operators `indMulOp` is pointwise multiplication by a constant
`ISO(2)`-intertwiner `T₀ : ContinuousSpinFiber →L[ℂ] ContinuousSpinFiber`. -/
theorem continuousSpin_intertwiner_eq_constMulCLM (ρ₁ ρ₂ : ℝ) (ε₁ ε₂ : Fin 2)
    (T : WignerContinuousSpinL2 →L[ℂ] WignerContinuousSpinL2)
    (hT_U : ∀ g : PoincareCover, T ∘L (wignerContinuousSpinL2Rep ρ₁ ε₁ g).toContinuousLinearMap =
        (wignerContinuousSpinL2Rep ρ₂ ε₂ g).toContinuousLinearMap ∘L T)
    (hT_ind : ∀ t : Set (Fin 3 → ℝ), MeasurableSet t →
      T ∘L indMulOp (E := ContinuousSpinFiber) lorentzNullMeasure t = indMulOp (E := ContinuousSpinFiber) lorentzNullMeasure t ∘L T) :
    ∃ T₀ : ContinuousSpinFiber →L[ℂ] ContinuousSpinFiber,
      (∀ h : ISO2, T₀ ∘L (iso2ContinuousSpinRep ρ₁ ε₁ h).toContinuousLinearMap =
        (iso2ContinuousSpinRep ρ₂ ε₂ h).toContinuousLinearMap ∘L T₀) ∧
      T = constMulCLM lorentzNullMeasure T₀ := by
  let μ := lorentzNullMeasure
  choose T₀Fun hT₀Fun using continuousSpin_intertwiner_const_on_indicator ρ₁ ρ₂ ε₁ ε₂ T hT_U hT_ind
  have hB1m := measurableSet_nullShell 1; have hB1pos := lorentzNullMeasure_nullShell1_pos; have hB1fin := lorentzNullMeasure_nullShell_lt_top 1
  have hB1r_pos : 0 < (μ.real (nullShell 1)) ^ (1 / (2 : ℝ≥0∞).toReal) := Real.rpow_pos_of_pos (ENNReal.toReal_pos hB1pos.ne' hB1fin.ne) _
  have hind_inj {v₁ v₂ : ContinuousSpinFiber} (h : indicatorConstLp 2 hB1m hB1fin.ne v₁ = indicatorConstLp 2 hB1m hB1fin.ne v₂) : v₁ = v₂ := by
    by_contra hne
    exact hB1pos.ne' (measure_mono_null (fun q hqB => show ¬(q ∈ nullShell 1 → v₁ = v₂) from fun hf => hne (hf hqB)) (by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hB1m) (hμs := hB1fin.ne) (c := v₁),
        indicatorConstLp_coeFn (p := 2) (hs := hB1m) (hμs := hB1fin.ne) (c := v₂)] with q h1 h2 hqB
      have h0 : (indicatorConstLp 2 hB1m hB1fin.ne v₁) q = (indicatorConstLp 2 hB1m hB1fin.ne v₂) q := by rw [h]
      rwa [h1, h2, Set.indicator_of_mem hqB, Set.indicator_of_mem hqB] at h0))
  have hind_add (v₁ v₂ : ContinuousSpinFiber) :
      indicatorConstLp 2 hB1m hB1fin.ne (v₁ + v₂) = indicatorConstLp 2 hB1m hB1fin.ne v₁ + indicatorConstLp 2 hB1m hB1fin.ne v₂ := Lp.ext (by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hB1m) (hμs := hB1fin.ne) (c := v₁ + v₂),
      Lp.coeFn_add (indicatorConstLp 2 hB1m hB1fin.ne v₁) (indicatorConstLp 2 hB1m hB1fin.ne v₂),
      indicatorConstLp_coeFn (p := 2) (hs := hB1m) (hμs := hB1fin.ne) (c := v₁),
      indicatorConstLp_coeFn (p := 2) (hs := hB1m) (hμs := hB1fin.ne) (c := v₂)] with q h1 ha h2 h3
    rw [h1, ha, Pi.add_apply, h2, h3]; by_cases hq : q ∈ nullShell 1 <;> simp [Set.indicator, hq])
  have hind_smul (c : ℂ) (v : ContinuousSpinFiber) :
      indicatorConstLp 2 hB1m hB1fin.ne (c • v) = c • indicatorConstLp 2 hB1m hB1fin.ne v := Lp.ext (by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hB1m) (hμs := hB1fin.ne) (c := c • v),
      Lp.coeFn_smul c (indicatorConstLp 2 hB1m hB1fin.ne v),
      indicatorConstLp_coeFn (p := 2) (hs := hB1m) (hμs := hB1fin.ne) (c := v)] with q h1 hs h2
    rw [h1, hs, Pi.smul_apply, h2]; by_cases hq : q ∈ nullShell 1 <;> simp [Set.indicator, hq])
  let T₀LM : ContinuousSpinFiber →ₗ[ℂ] ContinuousSpinFiber :=
    { toFun := T₀Fun
      map_add' := fun v₁ v₂ => hind_inj (by rw [← hT₀Fun (v₁ + v₂) _ hB1m hB1fin, hind_add, map_add, hT₀Fun v₁ _ hB1m hB1fin, hT₀Fun v₂ _ hB1m hB1fin, ← hind_add])
      map_smul' := fun c v => hind_inj (by rw [RingHom.id_apply, ← hT₀Fun (c • v) _ hB1m hB1fin, hind_smul, map_smul, hT₀Fun v _ hB1m hB1fin, ← hind_smul]) }
  let T₀ : ContinuousSpinFiber →L[ℂ] ContinuousSpinFiber := T₀LM.mkContinuous ‖T‖ fun v => by
    have h1 := T.le_opNorm (indicatorConstLp 2 hB1m hB1fin.ne v)
    rw [hT₀Fun v _ hB1m hB1fin, norm_indicatorConstLp (by norm_num) (by norm_num), norm_indicatorConstLp (by norm_num) (by norm_num), ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 hB1r_pos
  have hT_eq : T = constMulCLM μ T₀ := lp_clm_eq_of_indicatorConstLp T (constMulCLM μ T₀) fun v E hEm hEfin => Lp.ext (by
    rw [hT₀Fun v E hEm hEfin]
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := T₀Fun v),
      constMulCLM_coeFn μ T₀ (indicatorConstLp 2 hEm hEfin.ne v),
      indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := v)] with q h1 h2 h3
    change (indicatorConstLp 2 hEm hEfin.ne (T₀Fun v)) q = (constMulCLM μ T₀ (indicatorConstLp 2 hEm hEfin.ne v)) q
    rw [h1, h2, h3]; by_cases hqE : q ∈ E
    · rw [Set.indicator_of_mem hqE, Set.indicator_of_mem hqE]; rfl
    · rw [Set.indicator_of_notMem hqE, Set.indicator_of_notMem hqE, map_zero])
  exact ⟨T₀, constMulCLM_intertwines_iso2_of_cs ρ₁ ρ₂ ε₁ ε₂ T₀ (hT_eq ▸ hT_U), hT_eq⟩

/-! ### Section 3: Full `(ρ, ε)` Uniqueness & Topological Irreducibility -/

private lemma preimage_lightConeVec_spatialProj (t : Set (Fin 3 → ℝ)) : lightConeVec ⁻¹' (spatialProj ⁻¹' t) = t :=
  Set.ext fun q => by
    have hsp : spatialProj (lightConeVec q) = q := by ext i; fin_cases i <;> rfl
    simp only [Set.mem_preimage, hsp]

/-- **Full `(ρ, ε)` Parameter Uniqueness (Positive-Energy Continuous-Spin):** Any unitary
equivalence `PoincareUnitaryEquiv` between `wignerContinuousSpinL2Rep ρ₁ ε₁` and
`wignerContinuousSpinL2Rep ρ₂ ε₂` (`ρ₁, ρ₂ > 0`) forces `ρ₁ = ρ₂ ∧ ε₁ = ε₂`. -/
theorem continuousSpin_l2_equiv_imp_eq {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) {ε₁ ε₂ : Fin 2}
    (e : PoincareUnitaryEquiv (wignerContinuousSpinL2Rep ρ₁ ε₁) (wignerContinuousSpinL2Rep ρ₂ ε₂)) :
    ρ₁ = ρ₂ ∧ ε₁ = ε₂ := by
  have hT_ind (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) :
      e.1.toLinearIsometry.toContinuousLinearMap ∘L indMulOp (E := ContinuousSpinFiber) lorentzNullMeasure t =
        indMulOp (E := ContinuousSpinFiber) lorentzNullMeasure t ∘L e.1.toLinearIsometry.toContinuousLinearMap := by
    simpa only [wignerContinuousSpinL2PVM_apply, preimage_lightConeVec_spatialProj] using
      intertwines_pvm_of_unitaryEquiv (wignerContinuousSpinL2PVM ρ₁ ε₁) (wignerContinuousSpinL2PVM ρ₂ ε₂) e (continuous_spatialProj.measurable ht)
  obtain ⟨T₀, hT₀_int, hT₀_eq⟩ := continuousSpin_intertwiner_eq_constMulCLM ρ₁ ρ₂ ε₁ ε₂
    e.1.toLinearIsometry.toContinuousLinearMap (fun g => ContinuousLinearMap.ext fun ψ => e.2 g ψ) hT_ind
  obtain ⟨W₀, rfl⟩ := (constMulCLM_unitary_iff (measurableSet_nullShell 1) lorentzNullMeasure_nullShell1_pos
    (lorentzNullMeasure_nullShell_lt_top 1) T₀).mp ⟨e.1, hT₀_eq⟩
  exact iso2ContinuousSpinRep_equiv_imp_eq hρ₁ hρ₂ ε₁ ε₂ W₀ fun h v =>
    congr_arg (fun L : ContinuousSpinFiber →L[ℂ] ContinuousSpinFiber => L v) (hT₀_int h)

/-- `ContinuousSpinEquiv` wrapper for `continuousSpin_l2_equiv_imp_eq`. -/
theorem continuousSpinEquiv_imp_eq {ρ₁ ρ₂ : ℝ} {hρ₁ : 0 < ρ₁} {hρ₂ : 0 < ρ₂} {ε₁ ε₂ : Fin 2}
    (e : ContinuousSpinEquiv ρ₁ hρ₁ ε₁ ρ₂ hρ₂ ε₂) : ρ₁ = ρ₂ ∧ ε₁ = ε₂ :=
  continuousSpin_l2_equiv_imp_eq hρ₁ hρ₂ ⟨e.toEquiv, e.intertwine⟩

/-- **Full `(ρ, ε)` Parameter Uniqueness (Past-Energy Continuous-Spin):** Any unitary equivalence
between `wignerContinuousSpinNegL2Rep ρ₁ ε₁` and `wignerContinuousSpinNegL2Rep ρ₂ ε₂`
(`ρ₁, ρ₂ > 0`) forces `ρ₁ = ρ₂ ∧ ε₁ = ε₂`. -/
theorem continuousSpinNeg_l2_equiv_imp_eq {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) {ε₁ ε₂ : Fin 2}
    (e : PoincareUnitaryEquiv (wignerContinuousSpinNegL2Rep ρ₁ ε₁) (wignerContinuousSpinNegL2Rep ρ₂ ε₂)) :
    ρ₁ = ρ₂ ∧ ε₁ = ε₂ :=
  continuousSpin_l2_equiv_imp_eq hρ₁ hρ₂
    ⟨e.1, fun g ψ => by simpa [wignerContinuousSpinNegL2Rep, MonoidHom.comp_apply] using e.2 (poincareNegTransAut g) ψ⟩

/-- **Topological Irreducibility of Positive-Energy Continuous-Spin `L²` Representations:** For
every `ρ > 0` and `ε : Fin 2`, `wignerContinuousSpinL2Rep ρ ε` is topologically irreducible on
`WignerContinuousSpinL2`. -/
theorem wignerContinuousSpinL2_isTopologicallyIrreducible {ρ : ℝ} (hρ : 0 < ρ) (ε : Fin 2) :
    IsTopologicallyIrreducible (wignerContinuousSpinL2Rep ρ ε) := by
  refine ⟨⟨⟨continuousSpinWavepacket, 0, continuousSpinWavepacket_ne_zero⟩⟩, fun S hScl hSinv => ?_⟩
  have : CompleteSpace S := hScl.completeSpace_coe
  have hQ_ind (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) :
      S.starProjection ∘L indMulOp (E := ContinuousSpinFiber) lorentzNullMeasure t =
        indMulOp (E := ContinuousSpinFiber) lorentzNullMeasure t ∘L S.starProjection := by
    simpa only [wignerContinuousSpinL2PVM_apply, preimage_lightConeVec_spatialProj] using
      proj_comm_pvm_of_invariant (wignerContinuousSpinL2PVM ρ ε) S hScl hSinv (continuous_spatialProj.measurable ht)
  obtain ⟨Q₀, hQ₀_int, hQ₀_eq⟩ := continuousSpin_intertwiner_eq_constMulCLM ρ ρ ε ε S.starProjection
    ((starProjection_comm_unitary (wignerContinuousSpinL2Rep ρ ε) S).mp hSinv) hQ_ind
  exact constMulCLM_proj_dichotomy (measurableSet_nullShell 1) lorentzNullMeasure_nullShell1_pos
    (lorentzNullMeasure_nullShell_lt_top 1) (iso2ContinuousSpinRep_isIrreducible hρ ε) S hScl Q₀ hQ₀_int hQ₀_eq

/-- **Topological Irreducibility of Past-Energy Continuous-Spin `L²` Representations:** For
every `ρ > 0` and `ε : Fin 2`, `wignerContinuousSpinNegL2Rep ρ ε` is topologically irreducible on
`WignerContinuousSpinL2`. -/
theorem wignerContinuousSpinNegL2_isTopologicallyIrreducible {ρ : ℝ} (hρ : 0 < ρ) (ε : Fin 2) :
    IsTopologicallyIrreducible (wignerContinuousSpinNegL2Rep ρ ε) :=
  (isTopologicallyIrreducible_comp_negTransAut _).mp (wignerContinuousSpinL2_isTopologicallyIrreducible hρ ε)

end
end EverythingIsALie.Spacetime.Wigner