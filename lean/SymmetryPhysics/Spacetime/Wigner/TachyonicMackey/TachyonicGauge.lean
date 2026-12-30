/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicMackey.TachyonicCocycleReduction

/-!
# Tachyonic Fiberwise Gauge Unitary, Conjugation & Irreducibility Inheritance

1. **Fiberwise Gauge Unitary (`gaugeMulOpTachyon`, `gaugeMulLIETachyon`):** Applies a
   SOT-measurable unitary field `u : TachyonChart → (K ≃ₗᵢ[ℂ] K)` fiberwise on
   `TachyonicInducedL2 μ K`, commuting with all indicator multiplications `tachyonIndMulOp`.
2. **Gauge Conjugation (`tachyonic_cocycle_gauge_conjugation`):** Conjugates any direct-integral
   tachyonic `PoincareCover` representation into the exact Mackey-induced form
   `wignerTachyonicInducedRep μ hμ ρ hρ_cont`.
3. **Irreducibility Inheritance (`su11_rep_irreducible_of_tachyonic_induced`):** Transfers
   topological irreducibility of `wignerTachyonicInducedRep μ hμ ρ hρ_cont` on
   `TachyonicInducedL2 μ K` to `ρ` on `K`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner.TachyonicMackey
open Complex Matrix MeasureTheory Function Filter TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology TachyonicMackey
noncomputable section

namespace TachyonicMackey

section TachyonicGauge
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
private lemma memLp_gaugeMulTachyon (μ : ℝ) {u : TachyonChart → (K ≃ₗᵢ[ℂ] K)}
    (hu : ∀ v : K, StronglyMeasurable fun x => u x v) (φ : TachyonicInducedL2 μ K) :
    MemLp (fun x => u x (φ x)) 2 (lorentzTachyonicMeasure μ) := by
  let φm := (Lp.aestronglyMeasurable φ).mk φ
  refine ⟨(stronglyMeasurable_unitary_apply hu (Lp.aestronglyMeasurable φ).stronglyMeasurable_mk).aestronglyMeasurable.congr
    ((Lp.aestronglyMeasurable φ).ae_eq_mk.symm.mono fun x hx => by dsimp only [φm]; rw [hx]), ?_⟩
  rw [eLpNorm_congr_norm_ae (ae_of_all _ fun x => (u x).norm_map (φ x))]; exact Lp.eLpNorm_lt_top φ

/-- Pointwise unitary gauge multiplication `φ ↦ (x ↦ u x (φ x))` on `TachyonicInducedL2 μ K`. -/
def gaugeMulOpTachyon (μ : ℝ) (u : TachyonChart → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun x => u x v) :
    TachyonicInducedL2 μ K →ₗᵢ[ℂ] TachyonicInducedL2 μ K where
  toLinearMap :=
    { toFun := fun φ => (memLp_gaugeMulTachyon μ hu φ).toLp _
      map_add' := fun φ₁ φ₂ => Lp.ext (by
        filter_upwards [(memLp_gaugeMulTachyon μ hu (φ₁ + φ₂)).coeFn_toLp, (memLp_gaugeMulTachyon μ hu φ₁).coeFn_toLp,
          (memLp_gaugeMulTachyon μ hu φ₂).coeFn_toLp, Lp.coeFn_add φ₁ φ₂,
          Lp.coeFn_add ((memLp_gaugeMulTachyon μ hu φ₁).toLp _) ((memLp_gaugeMulTachyon μ hu φ₂).toLp _)] with x h12 h1 h2 ha1 ha2
        rw [h12, ha2, Pi.add_apply, ha1, Pi.add_apply, map_add, h1, h2])
      map_smul' := fun c φ => Lp.ext (by
        filter_upwards [(memLp_gaugeMulTachyon μ hu (c • φ)).coeFn_toLp, (memLp_gaugeMulTachyon μ hu φ).coeFn_toLp,
          Lp.coeFn_smul c φ, Lp.coeFn_smul c ((memLp_gaugeMulTachyon μ hu φ).toLp _)] with x h1 h2 hs1 hs2
        rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, hs1, Pi.smul_apply, map_smul, h2]) }
  norm_map' φ := by
    change ‖(memLp_gaugeMulTachyon μ hu φ).toLp _‖ = ‖φ‖; rw [Lp.norm_toLp, Lp.norm_def]
    exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (ae_of_all _ fun x => (u x).norm_map (φ x)))

omit [CompleteSpace K] in
lemma gaugeMulOpTachyon_coeFn (μ : ℝ) (u : TachyonChart → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun x => u x v) (φ : TachyonicInducedL2 μ K) :
    gaugeMulOpTachyon μ u hu φ =ᵐ[lorentzTachyonicMeasure μ] fun x => u x (φ x) :=
  (memLp_gaugeMulTachyon μ hu φ).coeFn_toLp

/-- Unitary gauge equivalence `M_u` on `TachyonicInducedL2 μ K` acting a.e. by `(u x)⁻¹ (φ x)`. -/
def gaugeMulLIETachyon [SeparableSpace K] (μ : ℝ) (u : TachyonChart → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun x => u x v) :
    TachyonicInducedL2 μ K ≃ₗᵢ[ℂ] TachyonicInducedL2 μ K :=
  let hu_inv := stronglyMeasurable_unitary_inv hu
  { toLinearEquiv :=
      { toFun := gaugeMulOpTachyon μ (fun x => (u x)⁻¹) hu_inv
        invFun := gaugeMulOpTachyon μ u hu
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun φ => Lp.ext (by
          filter_upwards [gaugeMulOpTachyon_coeFn μ u hu (gaugeMulOpTachyon μ (fun x => (u x)⁻¹) hu_inv φ),
            gaugeMulOpTachyon_coeFn μ (fun x => (u x)⁻¹) hu_inv φ] with x h1 h2
          rw [h1, h2]; exact (u x).apply_symm_apply (φ x))
        right_inv := fun φ => Lp.ext (by
          filter_upwards [gaugeMulOpTachyon_coeFn μ (fun x => (u x)⁻¹) hu_inv (gaugeMulOpTachyon μ u hu φ),
            gaugeMulOpTachyon_coeFn μ u hu φ] with x h1 h2
          rw [h1, h2]; exact (u x).symm_apply_apply (φ x)) }
    norm_map' := (gaugeMulOpTachyon μ (fun x => (u x)⁻¹) hu_inv).norm_map }

lemma gaugeMulLIETachyon_coeFn [SeparableSpace K] (μ : ℝ) (u : TachyonChart → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun x => u x v) (φ : TachyonicInducedL2 μ K) :
    gaugeMulLIETachyon μ u hu φ =ᵐ[lorentzTachyonicMeasure μ] fun x => (u x)⁻¹ (φ x) :=
  gaugeMulOpTachyon_coeFn μ (fun x => (u x)⁻¹) (stronglyMeasurable_unitary_inv hu) φ

lemma gaugeMulLIETachyon_symm_coeFn [SeparableSpace K] (μ : ℝ) (u : TachyonChart → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun x => u x v) (φ : TachyonicInducedL2 μ K) :
    (gaugeMulLIETachyon μ u hu).symm φ =ᵐ[lorentzTachyonicMeasure μ] fun x => u x (φ x) :=
  gaugeMulOpTachyon_coeFn μ u hu φ

lemma gaugeMulLIETachyon_comm_indMul [SeparableSpace K] (μ : ℝ) (u : TachyonChart → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun x => u x v) {t : Set TachyonChart} (ht : MeasurableSet t) :
    (gaugeMulLIETachyon μ u hu).toLinearIsometry.toContinuousLinearMap ∘L tachyonIndMulOp (E := K) μ t =
      tachyonIndMulOp (E := K) μ t ∘L (gaugeMulLIETachyon μ u hu).toLinearIsometry.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun φ => Lp.ext (by
    filter_upwards [gaugeMulLIETachyon_coeFn μ u hu (tachyonIndMulOp (E := K) μ t φ),
      tachyonIndMulOp_coeFn ht φ, tachyonIndMulOp_coeFn ht (gaugeMulLIETachyon μ u hu φ),
      gaugeMulLIETachyon_coeFn μ u hu φ] with x h1 h2 h3 h4
    change (gaugeMulLIETachyon μ u hu (tachyonIndMulOp (E := K) μ t φ)) x =
      (tachyonIndMulOp (E := K) μ t (gaugeMulLIETachyon μ u hu φ)) x
    rw [h1, h2, h3]; by_cases hx : x ∈ t
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, map_zero])

omit [CompleteSpace K] in
private lemma cocycle_full_coeFn_tm {μ : ℝ}
    {U' : PoincareCover →* (TachyonicInducedL2 μ K →ₗᵢ[ℂ] TachyonicInducedL2 μ K)}
    {α : SL2C → TachyonChart → (K ≃ₗᵢ[ℂ] K)}
    (hU'_trans : ∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzTachyonicMeasure μ]
      fun x => Complex.exp (I * (minkDot a (tachyonVec μ x) : ℂ)) • φ x)
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzTachyonicMeasure μ]
      fun x => α A x (φ (boostTachyon μ A⁻¹ x))) (g : PoincareCover) (φ : TachyonicInducedL2 μ K) :
    U' g φ =ᵐ[lorentzTachyonicMeasure μ] fun x =>
      Complex.exp (I * (minkDot g.trans (tachyonVec μ x) : ℂ)) • α g.rot x (φ (boostTachyon μ g.rot⁻¹ x)) := by
  have hg : U' g φ = U' (poincareTrans g.trans) (U' (poincareRot g.rot) φ) :=
    congr_arg (fun L : TachyonicInducedL2 μ K →ₗᵢ[ℂ] TachyonicInducedL2 μ K => L φ)
      (show U' g = U' (poincareTrans g.trans) * U' (poincareRot g.rot) by
        rw [← map_mul, ← poincareCover_eq_trans_mul_rot])
  rw [hg]; filter_upwards [hU'_trans g.trans (U' (poincareRot g.rot) φ), hU'_rot g.rot φ] with x h1 h2
  rw [h1, h2]

/-- Conjugating `U'` by `M = gaugeMulLIETachyon μ u hu` turns it into the exact Mackey-induced
representation `wignerTachyonicInducedRep μ hμ ρ hρ_cont`. -/
theorem tachyonic_cocycle_gauge_conjugation [SeparableSpace K] {μ : ℝ} (hμ : 0 < μ)
    {U' : PoincareCover →* (TachyonicInducedL2 μ K →ₗᵢ[ℂ] TachyonicInducedL2 μ K)}
    (hU'_cont : ∀ φ, Continuous fun A : SL2C => U' (poincareRot A) φ)
    (hU'_trans : ∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzTachyonicMeasure μ]
      fun x => Complex.exp (I * (minkDot a (tachyonVec μ x) : ℂ)) • φ x)
    {α : SL2C → TachyonChart → (K ≃ₗᵢ[ℂ] K)}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzTachyonicMeasure μ]
      fun x => α A x (φ (boostTachyon μ A⁻¹ x)))
    (hα_coc : ∀ A B, ∀ᵐ x ∂(lorentzTachyonicMeasure μ), α (A * B) x = α A x * α B (boostTachyon μ A⁻¹ x)) :
    ∃ (ρ : SU11 →* (K →ₗᵢ[ℂ] K)) (hρ_cont : ∀ v : K, Continuous fun h : SU11 => ρ h v)
      (M : TachyonicInducedL2 μ K ≃ₗᵢ[ℂ] TachyonicInducedL2 μ K),
      (∀ t : Set TachyonChart, MeasurableSet t →
        M.toLinearIsometry.toContinuousLinearMap ∘L tachyonIndMulOp (E := K) μ t =
          tachyonIndMulOp (E := K) μ t ∘L M.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ g : PoincareCover, ∀ ψ : TachyonicInducedL2 μ K,
        M (U' g ψ) = wignerTachyonicInducedRep μ hμ ρ hρ_cont g (M ψ)) := by
  obtain ⟨ρ₀, u, hρ₀_cont, hu_sm, hred⟩ := tachyonic_unitary_cocycle_reduction hμ hU'_cont hU'_rot hα_coc
  let ρ : SU11 →* (K →ₗᵢ[ℂ] K) :=
    MonoidHom.comp { toFun := fun e : K ≃ₗᵢ[ℂ] K => e.toLinearIsometry, map_one' := rfl, map_mul' := fun _ _ => rfl } ρ₀
  let M := gaugeMulLIETachyon μ u hu_sm
  refine ⟨ρ, hρ₀_cont, M, fun t ht => gaugeMulLIETachyon_comm_indMul μ u hu_sm ht, fun g ψ => Lp.ext ?_⟩
  filter_upwards [gaugeMulLIETachyon_coeFn μ u hu_sm (U' g ψ),
    cocycle_full_coeFn_tm hU'_trans hU'_rot g ψ,
    wignerTachyonicInducedRep_coeFn μ hμ ρ hρ₀_cont g (M ψ),
    (measurePreserving_boostTachyon μ g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (gaugeMulLIETachyon_coeFn μ u hu_sm ψ),
    hred g.rot] with x h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h4
  change (M (U' g ψ)) x = (wignerTachyonicInducedRep μ hμ ρ hρ₀_cont g (M ψ)) x
  rw [h1, h2, h3, h4, map_smul, h5]
  congr 1; change ((u x)⁻¹ * (u x * ρ₀ (tachyonCocycle μ hμ g.rot x) * (u (boostTachyon μ g.rot⁻¹ x))⁻¹)) (ψ (boostTachyon μ g.rot⁻¹ x)) =
    (ρ₀ (tachyonCocycle μ hμ g.rot x) * (u (boostTachyon μ g.rot⁻¹ x))⁻¹) (ψ (boostTachyon μ g.rot⁻¹ x))
  rw [mul_assoc, inv_mul_cancel_left]

/-- **Irreducibility Inheritance:** If `wignerTachyonicInducedRep μ hμ ρ hρ_cont` is topologically
irreducible on `TachyonicInducedL2 μ K`, then `ρ : SU11 →* (K →ₗᵢ[ℂ] K)` is topologically
irreducible on `K`. -/
theorem su11_rep_irreducible_of_tachyonic_induced {μ : ℝ} (hμ : 0 < μ)
    {ρ : SU11 →* (K →ₗᵢ[ℂ] K)} (hρ_cont : ∀ v : K, Continuous fun h : SU11 => ρ h v)
    (hirr : IsTopologicallyIrreducible (wignerTachyonicInducedRep μ hμ ρ hρ_cont)) :
    IsUnitaryIrreducible ρ := by
  refine ⟨(nontrivial_tachyonLp_iff hμ).mp hirr.1, fun S hScl hSinv => ?_⟩
  have : CompleteSpace S := hScl.completeSpace_coe
  let Q₀ : K →L[ℂ] K := S.starProjection
  have hQ₀_idem : Q₀ ∘L Q₀ = Q₀ :=
    ContinuousLinearMap.ext fun v => Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S v)
  have hQ₀_sa : ContinuousLinearMap.adjoint Q₀ = Q₀ := starProjection_selfAdj S
  have hQ₀_comm : ∀ h : SU11, Q₀ ∘L (ρ h).toContinuousLinearMap = (ρ h).toContinuousLinearMap ∘L Q₀ :=
    (starProjection_comm_unitary ρ S).mp hSinv
  let Q : TachyonicInducedL2 μ K →L[ℂ] TachyonicInducedL2 μ K := tachyonConstMulCLM μ Q₀
  have hQ_idem : Q ∘L Q = Q := by rw [← tachyonConstMulCLM_comp, hQ₀_idem]
  have hQ_sa : ContinuousLinearMap.adjoint Q = Q := by rw [tachyonConstMulCLM_adjoint, hQ₀_sa]
  have hQ_commU (g : PoincareCover) :
      Q ∘L (wignerTachyonicInducedRep μ hμ ρ hρ_cont g).toContinuousLinearMap =
        (wignerTachyonicInducedRep μ hμ ρ hρ_cont g).toContinuousLinearMap ∘L Q :=
    ContinuousLinearMap.ext fun φ => Lp.ext (by
      filter_upwards [tachyonConstMulCLM_coeFn μ Q₀ (wignerTachyonicInducedRep μ hμ ρ hρ_cont g φ),
        wignerTachyonicInducedRep_coeFn μ hμ ρ hρ_cont g φ,
        wignerTachyonicInducedRep_coeFn μ hμ ρ hρ_cont g (Q φ),
        (measurePreserving_boostTachyon μ g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp
          (tachyonConstMulCLM_coeFn μ Q₀ φ)] with x h1 h2 h3 h4
      simp only [Function.comp_apply] at h4
      change (Q (wignerTachyonicInducedRep μ hμ ρ hρ_cont g φ)) x = (wignerTachyonicInducedRep μ hμ ρ hρ_cont g (Q φ)) x
      rw [h1, h2, h3, h4, map_smul]; congr 1
      exact congr_arg (fun L : K →L[ℂ] K => L _) (hQ₀_comm _))
  obtain ⟨hcl, hproj⟩ := range_proj_eq hQ_idem hQ_sa
  have : CompleteSpace (LinearMap.range Q.toLinearMap) := hcl.completeSpace_coe
  rcases hirr.2 (LinearMap.range Q.toLinearMap) hcl
      ((starProjection_comm_unitary (wignerTachyonicInducedRep μ hμ ρ hρ_cont) _).mpr
        ((hproj inferInstance).symm ▸ hQ_commU)) with hbot | htop
  · left
    have hQ0 : Q = 0 := ContinuousLinearMap.ext fun ψ =>
      (Submodule.mem_bot ℂ).mp (hbot ▸ (⟨ψ, rfl⟩ : Q ψ ∈ LinearMap.range Q.toLinearMap))
    have hQ₀0 : Q₀ = 0 := tachyonConstMulCLM_injective hμ (by rw [tachyonConstMulCLM_zero]; exact hQ0)
    exact eq_bot_iff.mpr fun v hv => by simpa [Q₀, hQ₀0] using (Submodule.starProjection_eq_self_iff.mpr hv).symm
  · right
    have hQ1 : Q = 1 := ContinuousLinearMap.ext fun ψ => by
      obtain ⟨x, hx⟩ : ψ ∈ LinearMap.range Q.toLinearMap := htop ▸ trivial
      change Q ψ = ψ; rw [← hx]; exact congr_arg (fun L : TachyonicInducedL2 μ K →L[ℂ] TachyonicInducedL2 μ K => L x) hQ_idem
    have hQ₀1 : Q₀ = 1 := tachyonConstMulCLM_injective hμ (by rw [tachyonConstMulCLM_one]; exact hQ1)
    exact eq_top_iff.mpr fun v _ => Submodule.starProjection_eq_self_iff.mp (congr_arg (fun L : K →L[ℂ] K => L v) hQ₀1)

end TachyonicGauge
end TachyonicMackey
end
end SymmetryPhysics.Spacetime.Wigner
