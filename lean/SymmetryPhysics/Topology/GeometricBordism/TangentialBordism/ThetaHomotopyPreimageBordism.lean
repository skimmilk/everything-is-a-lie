/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaOpenHomotopyManifold

/-!
# Collared Homotopy Preimage `θ`-Bordism

Proves the collared homotopy `θ`-bordism theorem `collaredHomotopyThetaBordant`: given a collared,
ball-supported transverse homotopy `G : ℝ × ℝ^{n+k} → HalfSmash X (Mθ θ)` between `h₀` and `h₁`
(`1 ≤ k`, `n + k + 2 ≤ N`), their zero-section preimage `θ`-manifolds are `θ`-bordant for any
choices of good perturbation matrices `P₀, P₁`.

The proof constructs a single sharp-dimension Sard matrix `P_W` on the compact `[0, 1]`-slab of
`D.OpenPreimage`, restricts it to `P_W0` on both collars, lifts the resulting Grassmannian homotopy
to `SO(N)` on the compact slab via Kato's operator, pulls it back along the collar-clamping map
`collarClamp` so the `θ`-lift is strictly constant on both `1/32`-collars, and chains with
`SO(N)`-lift independence and matrix-choice independence.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Transversality
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

section Helpers

private lemma A_W_normal_properties {n k N : ℕ} {θ : TangentialStructure k N} {X : Type*}
    [TopologicalSpace X] (D : CollaredThetaHomotopyData n k N θ X) (z : D.OpenPreimage) :
    letI := D.chartedSpaceOpenPreimage
    (∀ v ∈ normalSubspace (n + 1) D.E_a z, D.A_W z v = 0 → v = 0) ∧
    ∀ w : EuclideanSpace ℝ (Fin N),
      w ∈ Submodule.map (D.A_W z).toLinearMap (normalSubspace (n + 1) D.E_a z) ↔
        (D.Dext.baseProj (snocSwapEquiv (n + k) z.1)
          (D.Dext.zero_subset ⟨D.openDomain_subset z.2.1, z.2.2⟩)).1 *ᵥ w = (w : Fin N → ℝ) := by
  let _ := D.chartedSpaceOpenPreimage; have _ := D.isManifold_openPreimage
  have hzD := D.Dext.zero_subset ⟨D.openDomain_subset z.2.1, z.2.2⟩
  let P := D.Dext.baseProj (snocSwapEquiv (n + k) z.1) hzD
  obtain ⟨e, he⟩ := grChart_exists_mem P
  have hfib_diff : DifferentiableAt ℝ (D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) z.1 :=
    ((D.Dext.contDiffOn_fiber.comp (snocSwapEquiv (n + k)).contDiff.contDiffOn (mapsTo_preimage _ _)).contDiffAt
      ((D.Dext.isOpen_nbhd.preimage (snocSwapEquiv (n + k)).continuous).mem_nhds hzD)).differentiableAt (by simp)
  have hmem_P : ∀ u, P.1 *ᵥ (D.A_W z u) = (D.A_W z u : Fin N → ℝ) := fun u => by
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + k + 1)) := fun t => z.1 + t • (assocIso n k).symm u
    have hγ0 : γ 0 = z.1 := by simp [γ]
    have hγ : HasDerivAt γ ((assocIso n k).symm u) 0 := by
      rw [show γ = fun t => z.1 + t • (assocIso n k).symm u from rfl, hasDerivAt_const_add_iff]
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((assocIso n k).symm u)
    have hfib_at : HasFDerivAt (D.Dext.fiberVec ∘ snocSwapEquiv (n + k))
        (fderiv ℝ (D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) z.1) (γ 0) := by
      rw [hγ0]; exact hfib_diff.hasFDerivAt
    have hchain : HasDerivAt ((D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) ∘ γ) (D.A_W z u) 0 :=
      hfib_at.comp_hasDerivAt 0 hγ
    have hbase_diff : DifferentiableAt ℝ (D.Dext.baseEmb ∘ snocSwapEquiv (n + k)) z.1 :=
      ((D.Dext.contDiffOn_base.comp (snocSwapEquiv (n + k)).contDiff.contDiffOn (mapsTo_preimage _ _)).contDiffAt
        ((D.Dext.isOpen_nbhd.preimage (snocSwapEquiv (n + k)).continuous).mem_nhds hzD)).differentiableAt (by simp)
    have hbase_at : HasFDerivAt (D.Dext.baseEmb ∘ snocSwapEquiv (n + k))
        (fderiv ℝ (D.Dext.baseEmb ∘ snocSwapEquiv (n + k)) z.1) (γ 0) := by
      rw [hγ0]; exact hbase_diff.hasFDerivAt
    have hbase_g : HasDerivAt ((D.Dext.baseEmb ∘ snocSwapEquiv (n + k)) ∘ γ)
        (fderiv ℝ (D.Dext.baseEmb ∘ snocSwapEquiv (n + k)) z.1 ((assocIso n k).symm u)) 0 :=
      hbase_at.comp_hasDerivAt 0 hγ
    have h0v : (D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) (γ 0) = 0 := by
      rw [hγ0]; exact (D.Dext.mem_zeroSection_iff hzD).mp z.2.2
    have h0m : euclidToMat (D.Dext.baseEmb (snocSwapEquiv (n + k) (γ 0))) = P.1 := by
      rw [hγ0, D.Dext.baseEmb_eq (snocSwapEquiv (n + k) z.1) hzD, euclidToMat_grEmbed]
    funext i
    have hterm : ∀ j : Fin N, HasDerivAt
        (fun t => euclidToMat (D.Dext.baseEmb (snocSwapEquiv (n + k) (γ t))) i j *
          ((D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) (γ t)) j)
        (P.1 i j * (D.A_W z u) j) 0 := fun j => by
      have hm : HasDerivAt (fun t => (D.Dext.baseEmb (snocSwapEquiv (n + k) (γ t))) (finProdFinEquiv (j, i)))
          ((fderiv ℝ (D.Dext.baseEmb ∘ snocSwapEquiv (n + k)) z.1 ((assocIso n k).symm u)) (finProdFinEquiv (j, i))) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (j, i))).hasFDerivAt.comp_hasDerivAt 0 hbase_g
      have hv : HasDerivAt (fun t => ((D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) (γ t)) j) ((D.A_W z u) j) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 hchain
      have hmul := hm.fun_mul hv
      have hv0j : (D.Dext.fiberVec (snocSwapEquiv (n + k) (γ 0))) j = 0 := by
        change ((D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) (γ 0)) j = 0; rw [h0v]; rfl
      have hm0ij : (D.Dext.baseEmb (snocSwapEquiv (n + k) (γ 0))) (finProdFinEquiv (j, i)) = P.1 i j :=
        congrFun (congrFun h0m i) j
      change HasDerivAt (fun t => (D.Dext.baseEmb (snocSwapEquiv (n + k) (γ t))) (finProdFinEquiv (j, i)) *
        ((D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) (γ t)) j) (P.1 i j * (D.A_W z u) j) 0
      simpa [hv0j, hm0ij] using hmul
    have hsum : HasDerivAt (fun t => (euclidToMat (D.Dext.baseEmb (snocSwapEquiv (n + k) (γ t))) *ᵥ
        ((D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) (γ t))) i) ((P.1 *ᵥ D.A_W z u) i) 0 := by
      simpa [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hterm j
    have hev : (fun t => ((D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) (γ t)) i) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => (euclidToMat (D.Dext.baseEmb (snocSwapEquiv (n + k) (γ t))) *ᵥ
          ((D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) (γ t))) i) := by
      filter_upwards [hγ.continuousAt.preimage_mem_nhds
        ((D.Dext.isOpen_nbhd.preimage (snocSwapEquiv (n + k)).continuous).mem_nhds (by simpa [γ] using hzD))] with t ht
      rw [D.Dext.baseEmb_eq (snocSwapEquiv (n + k) (γ t)) ht, euclidToMat_grEmbed]
      exact (congrFun (D.Dext.fiberVec_mem (snocSwapEquiv (n + k) (γ t)) ht) i).symm
    exact (hsum.congr_of_eventuallyEq hev).unique
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hchain)
  have hsurj_proj : Surjective ((tautProjCLM e).comp (D.A_W z)) := by
    have hsurj0 := (D.Dext.transverse (snocSwapEquiv (n + k) z.1) (D.openDomain_subset z.2.1) z.2.2).2
      ((D.Dext.mem_zeroSection_iff hzD).mp z.2.2) e he
    have hfd1 : fderiv ℝ (tautProjCLM e ∘ D.Dext.fiberVec) (snocSwapEquiv (n + k) z.1) =
        (tautProjCLM e).comp (fderiv ℝ D.Dext.fiberVec (snocSwapEquiv (n + k) z.1)) :=
      ((tautProjCLM e).hasFDerivAt.comp (snocSwapEquiv (n + k) z.1)
        ((D.Dext.contDiffOn_fiber.contDiffAt (D.Dext.isOpen_nbhd.mem_nhds hzD)).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hfd2 : fderiv ℝ (D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) z.1 =
        (fderiv ℝ D.Dext.fiberVec (snocSwapEquiv (n + k) z.1)).comp (snocSwapEquiv (n + k)).toContinuousLinearMap :=
      (((D.Dext.contDiffOn_fiber.contDiffAt (D.Dext.isOpen_nbhd.mem_nhds hzD)).differentiableAt (by simp)).hasFDerivAt.comp
        z.1 (snocSwapEquiv (n + k)).toContinuousLinearMap.hasFDerivAt).fderiv
    intro y; obtain ⟨u, hu⟩ := hsurj0 y
    refine ⟨assocIso n k ((snocSwapEquiv (n + k)).symm u), ?_⟩
    change tautProjCLM e (fderiv ℝ (D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) z.1
      ((assocIso n k).symm (assocIso n k ((snocSwapEquiv (n + k)).symm u)))) = y
    rw [(assocIso n k).symm_apply_apply, hfd2]; simpa [hfd1] using hu
  let KP : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    { carrier := {w | P.1 *ᵥ w = (w : Fin N → ℝ)},
      add_mem' := fun {a b} ha hb => by
        change P.1 *ᵥ ((a : Fin N → ℝ) + (b : Fin N → ℝ)) = _; rw [Matrix.mulVec_add, ha, hb]; rfl
      zero_mem' := by simp,
      smul_mem' := fun c {a} ha => by
        change P.1 *ᵥ (c • (a : Fin N → ℝ)) = _; rw [Matrix.mulVec_smul, ha]; rfl }
  have hmap_le : Submodule.map (D.A_W z).toLinearMap (normalSubspace (n + 1) D.E_a z) ≤ KP :=
    fun _ ⟨v, _, hv⟩ => hv ▸ hmem_P v
  have hsurj_KP : ∀ w ∈ KP, w ∈ Submodule.map (D.A_W z).toLinearMap (normalSubspace (n + 1) D.E_a z) := fun w hw => by
    obtain ⟨u, hu⟩ := hsurj_proj (tautProjCLM e w)
    have hdecomp := (tangentSubspace (n + 1) D.E_a z).starProjection_add_starProjection_orthogonal u
    let v := normalProj (n + 1) D.E_a z u
    have hv_eq : D.A_W z v = D.A_W z u := by
      have h := congrArg (D.A_W z) hdecomp
      rw [map_add, D.A_W_tangent_eq_zero z (Submodule.starProjection_apply_mem _ u), zero_add] at h; exact h
    refine ⟨v, normalProj_mem D.E_a z u, ?_⟩
    have h1 : (⟨D.A_W z v, hmem_P v⟩ : TautFiber k N P) = ⟨w, hw⟩ := by
      rw [← tautLift_tautProj e he ⟨D.A_W z v, hmem_P v⟩, ← tautLift_tautProj e he ⟨w, hw⟩]
      exact congrArg (tautLift e P) (by change tautProjCLM e (D.A_W z v) = tautProjCLM e w; rw [hv_eq]; exact hu)
    exact congrArg Subtype.val h1
  have hrange_eq : Submodule.map (D.A_W z).toLinearMap (normalSubspace (n + 1) D.E_a z) = KP :=
    le_antisymm hmap_le hsurj_KP
  have hdim_KP : Module.finrank ℝ KP = k := by
    let eqF : KP ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
      { toFun := fun w => tautProjCLM e w.1
        invFun := fun y => ⟨(tautLift e P y).1, (tautLift e P y).2⟩
        map_add' := fun _ _ => map_add _ _ _, map_smul' := fun _ _ => map_smul _ _ _
        left_inv := fun w => Subtype.ext (congrArg Subtype.val (tautLift_tautProj e he ⟨w.1, w.2⟩))
        right_inv := fun y => tautProj_tautLift e he y }
    rw [LinearEquiv.finrank_eq eqF, finrank_euclideanSpace_fin]
  refine ⟨fun v hv h0 => ?_, fun w => by rw [hrange_eq]; rfl⟩
  let fN : normalSubspace (n + 1) D.E_a z →ₗ[ℝ] KP :=
    { toFun := fun x => ⟨D.A_W z x.1, hmem_P x.1⟩,
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _),
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  have hfN_surj : Surjective fN := fun ⟨w, hw⟩ => by
    obtain ⟨x, hx, hxw⟩ := hsurj_KP w hw; exact ⟨⟨x, hx⟩, Subtype.ext hxw⟩
  have hfin : Module.finrank ℝ (normalSubspace (n + 1) D.E_a z) = Module.finrank ℝ KP := by
    rw [finrank_normalSubspace (D.mfderiv_E_a_injective z), hdim_KP]; omega
  exact congrArg Subtype.val ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hfN_surj
    (show fN ⟨v, hv⟩ = fN 0 from Subtype.ext (by simpa [fN] using h0)))

private lemma grassmannianOfSubmodule_eq_of_submodule_eq {k N : ℕ}
    {S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h₁ : Module.finrank ℝ S₁ = k) (h₂ : Module.finrank ℝ S₂ = k) (hS : S₁ = S₂) :
    grassmannianOfSubmodule S₁ h₁ = grassmannianOfSubmodule S₂ h₂ := by
  subst hS; rfl

end Helpers

/-- **Collared homotopy `θ`-bordism theorem (`1 ≤ k`, `n + k + 2 ≤ N`):**
given a collared ball-supported transverse homotopy `G : ℝ × ℝ^{n+k} → HalfSmash X (Mθ θ)`
between `h₀` and `h₁`, their zero-section preimage `θ`-manifolds are `θ`-bordant for any choices
of good perturbation matrices `P₀, P₁`. -/
theorem collaredHomotopyThetaBordant {n k N : ℕ} (hk : 1 ≤ k) (hN2 : n + k + 2 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    {h₀ h₁ : BallSupportedTheta (n + k) k N θ X}
    (T₀ : TransverseZeroData h₀.toMO.toContinuousMap Set.univ)
    (T₁ : TransverseZeroData h₁.toMO.toContinuousMap Set.univ)
    {R : ℝ} (G : C(ℝ × EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ)))
    (hGL : ∀ t x, t ≤ 1 / 16 → G (t, x) = h₀.toContinuousMap x)
    (hGR : ∀ t x, 15 / 16 ≤ t → G (t, x) = h₁.toContinuousMap x)
    (hGRball : ∀ t x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) R →
      G (t, x) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ))
    (TG : TransverseZeroData ((halfSmashToMO X θ).comp G) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (P₀ P₁ : EuclideanSpace ℝ (Fin ((n + k) * N)))
    (hP₀ : letI := chartedSpaceZeroPreimage h₀.toMO T₀
      IsGoodPerturbMatrix (by omega : n + k ≤ N)
        (Subtype.val : ZeroPreimage h₀.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T₀.fiberVec x.1) Set.univ P₀)
    (hP₁ : letI := chartedSpaceZeroPreimage h₁.toMO T₁
      IsGoodPerturbMatrix (by omega : n + k ≤ N)
        (Subtype.val : ZeroPreimage h₁.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T₁.fiberVec x.1) Set.univ P₁) :
    ThetaBordant (by omega)
      (zeroPreimageThetaManifoldWithMatrix h₀ T₀ (by omega) P₀ hP₀)
      (zeroPreimageThetaManifoldWithMatrix h₁ T₁ (by omega) P₁ hP₁) := by
  have hN0 : n + k ≤ N := by omega
  have hN1 : n + k + 1 ≤ N := by omega
  have hN1' : (n + 1) + k ≤ N := by omega
  let D : CollaredThetaHomotopyData n k N θ X := ⟨h₀, h₁, T₀, T₁, R, G, hGL, hGR, hGRball, TG⟩
  let _ := D.chartedSpaceOpenPreimage
  have _ := D.isManifold_openPreimage
  let _ := chartedSpaceZeroPreimage h₀.toMO T₀; have _ := isManifold_zeroPreimage h₀.toMO T₀
  let _ := chartedSpaceZeroPreimage h₁.toMO T₁; have _ := isManifold_zeroPreimage h₁.toMO T₁
  let A_iso := assocIso n k
  obtain ⟨P_W, hPW⟩ := exists_goodMatrix_on_compact hk (by omega : (n + 1) + k + 1 ≤ N)
    D.contMDiff_E_a D.mfderiv_E_a_injective D.isCompact_slabSet D.contMDiff_A_W
  let P_W0 : EuclideanSpace ℝ (Fin ((n + k) * N)) := restrictMatrix P_W
  have hPW0_norm : ‖P_W0‖ < 1 / 2 := lt_of_le_of_lt (norm_restrictMatrix_le P_W) hPW.1
  -- Unified collar matching lemma for `normalSubspace` and `D.A_W` on any constant collar `(a, b)`:
  have hcol_match : ∀ {h_s : BallSupportedTheta (n + k) k N θ X}
      (T_s : TransverseZeroData h_s.toMO.toContinuousMap Set.univ) (a b : ℝ)
      (hab : ∀ r ∈ Set.Ioo a b, -1 / 32 < r ∧ r < 1 + 1 / 32)
      (hGs : ∀ r ∈ Set.Ioo a b, ∀ x, D.G (r, x) = h_s.toContinuousMap x)
      (hDf : ∀ r ∈ Set.Ioo a b, ∀ x ∈ T_s.nbhd, (r, x) ∈ D.Dext.nbhd ∧ D.Dext.fiberVec (r, x) = T_s.fiberVec x)
      (O_U : TopologicalSpace.Opens D.OpenPreimage)
      (hO_iff : ∀ z : D.OpenPreimage, z ∈ O_U ↔ z.1 (Fin.last (n + k)) ∈ Set.Ioo a b)
      (x : ZeroPreimage h_s.toMO) (r : (⟨Set.Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)),
      letI := chartedSpaceZeroPreimage h_s.toMO T_s
      let z := (D.mkCollar T_s a b hab hGs O_U hO_iff (x, r)).1
      (∀ v, v ∈ normalSubspace (n + 1) D.E_a z ↔
        (A_iso.symm v) (Fin.last (n + k)) = 0 ∧ projVec (Nat.le_succ (n + k)) (A_iso.symm v) ∈ normalSubspace n Subtype.val x) ∧
      (∀ w, D.A_W z (A_iso (snocVec (n + k) (w, 0))) = fderiv ℝ T_s.fiberVec x.1 w) := by
    intro h_s T_s a b hab hGs hDf O_U hO_iff x r
    let _ := chartedSpaceZeroPreimage h_s.toMO T_s; have _ := isManifold_zeroPreimage h_s.toMO T_s
    let col := D.mkCollar T_s a b hab hGs O_U hO_iff
    refine ⟨fun v => (D.mem_normalSubspace_E_a_iff (col (x, r)).1 v).trans
      (collar_normalSubspace col (contMDiff_zeroPreimage_val h_s.toMO T_s) D.contMDiff_openPreimage_val
        (fun _ _ => rfl) x r (A_iso.symm v)), fun w => ?_⟩
    have hxT : x.1 ∈ T_s.nbhd := T_s.zero_subset ⟨mem_univ _, x.2⟩
    have hev : (D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) =ᶠ[𝓝 (col (x, r)).1.1]
        (T_s.fiberVec ∘ projVec (Nat.le_succ (n + k))) := by
      have hopen : IsOpen (snocSwapEquiv (n + k) ⁻¹' (Set.Ioo a b ×ˢ T_s.nbhd)) :=
        (isOpen_Ioo.prod T_s.isOpen_nbhd).preimage (snocSwapEquiv (n + k)).continuous
      have hmem : (col (x, r)).1.1 ∈ snocSwapEquiv (n + k) ⁻¹' (Set.Ioo a b ×ˢ T_s.nbhd) := by
        show snocSwapEquiv (n + k) (snocVec (n + k) (x.1, r.1)) ∈ (Set.Ioo a b ×ˢ T_s.nbhd)
        rw [snocSwapEquiv_snocVec]; exact ⟨r.2, hxT⟩
      filter_upwards [hopen.mem_nhds hmem] with q hq
      exact (hDf (snocSwapEquiv (n + k) q).1 hq.1 (snocSwapEquiv (n + k) q).2 hq.2).2
    have hdiff : DifferentiableAt ℝ T_s.fiberVec x.1 :=
      (T_s.contDiffOn_fiber.contDiffAt (T_s.isOpen_nbhd.mem_nhds hxT)).differentiableAt (by simp)
    have hdiff_at : HasFDerivAt T_s.fiberVec (fderiv ℝ T_s.fiberVec x.1)
        (projVec (Nat.le_succ (n + k)) (col (x, r)).1.1) := by
      have hp : projVec (Nat.le_succ (n + k)) (col (x, r)).1.1 = x.1 := by
        change projVec (Nat.le_succ (n + k)) (snocVec (n + k) (x.1, r.1)) = x.1; simp
      rw [hp]; exact hdiff.hasFDerivAt
    change fderiv ℝ (D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) (col (x, r)).1.1
      (A_iso.symm (A_iso (snocVec (n + k) (w, 0)))) = _
    rw [A_iso.symm_apply_apply, hev.fderiv_eq,
      (hdiff_at.comp (col (x, r)).1.1 (projVec (Nat.le_succ (n + k))).hasFDerivAt).fderiv]
    simp
  have hDfL16 : ∀ r ∈ Set.Ioo (-(1 / 32 : ℝ)) (1 / 16), ∀ x ∈ T₀.nbhd,
      (r, x) ∈ D.Dext.nbhd ∧ D.Dext.fiberVec (r, x) = T₀.fiberVec x := fun r hr x hx => by
    have hL : (r, x) ∈ {p : ℝ × EuclideanSpace ℝ (Fin (n + k)) | p.1 < 1 / 16} ∩ Prod.snd ⁻¹' T₀.nbhd := ⟨hr.2, hx⟩
    have hmem : (r, x) ∈ D.Dext.nbhd := Or.inl (Or.inl hL)
    refine ⟨hmem, ?_⟩
    have h1 := liftOpenDisk_of_smoothNearZero D.Dext.toSmoothNearZeroData hmem
    have h2 := liftOpenDisk_of_smoothNearZero T₀.toSmoothNearZeroData hx
    have hmid : liftOpenDisk (D.Dext.mapsTo_openDisk hmem) = liftOpenDisk (T₀.mapsTo_openDisk hx) :=
      (isOpenEmbedding_openDiskToMO k N).injective (by
        rw [openDiskToMO_liftOpenDisk, openDiskToMO_liftOpenDisk, D.hGOL r x hr.2.le])
    exact congrArg (fun d : OpenDiskBundle k N => (tautEmbed k N d.1).2) (h1.symm.trans (hmid.trans h2))
  have hDfR16 : ∀ r ∈ Set.Ioo (15 / 16 : ℝ) (1 + 1 / 32), ∀ x ∈ T₁.nbhd,
      (r, x) ∈ D.Dext.nbhd ∧ D.Dext.fiberVec (r, x) = T₁.fiberVec x := fun r hr x hx => by
    have hR : (r, x) ∈ {p : ℝ × EuclideanSpace ℝ (Fin (n + k)) | 15 / 16 < p.1} ∩ Prod.snd ⁻¹' T₁.nbhd := ⟨hr.1, hx⟩
    have hmem : (r, x) ∈ D.Dext.nbhd := Or.inr hR
    refine ⟨hmem, ?_⟩
    have h1 := liftOpenDisk_of_smoothNearZero D.Dext.toSmoothNearZeroData hmem
    have h2 := liftOpenDisk_of_smoothNearZero T₁.toSmoothNearZeroData hx
    have hmid : liftOpenDisk (D.Dext.mapsTo_openDisk hmem) = liftOpenDisk (T₁.mapsTo_openDisk hx) :=
      (isOpenEmbedding_openDiskToMO k N).injective (by
        rw [openDiskToMO_liftOpenDisk, openDiskToMO_liftOpenDisk, D.hGOR r x hr.1.le])
    exact congrArg (fun d : OpenDiskBundle k N => (tautEmbed k N d.1).2) (h1.symm.trans (hmid.trans h2))
  let leftO : TopologicalSpace.Opens D.OpenPreimage :=
    ⟨{z | z.1 (Fin.last (n + k)) < 1 / 32},
      isOpen_lt ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp D.contMDiff_openPreimage_val.continuous) continuous_const⟩
  let rightO : TopologicalSpace.Opens D.OpenPreimage :=
    ⟨{z | 1 - 1 / 32 < z.1 (Fin.last (n + k))},
      isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp D.contMDiff_openPreimage_val.continuous)⟩
  have hz_lo : ∀ z : D.OpenPreimage, -(1 / 32 : ℝ) < z.1 (Fin.last (n + k)) := fun z => by
    have h := z.2.1.1.1; change -1 / 32 < z.1 (Fin.last (n + k)) at h; linarith
  let leftCol := D.mkCollar T₀ (-(1 / 32)) (1 / 32) (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
    (fun r h x => hGL r x (by linarith [h.2])) leftO (fun z => ⟨fun h => ⟨hz_lo z, h⟩, fun h => h.2⟩)
  let rightCol := D.mkCollar T₁ (1 - 1 / 32) (1 + 1 / 32) (fun _ h => ⟨by linarith [h.1], h.2⟩)
    (fun r h x => hGR r x (by linarith [h.1])) rightO (fun z => ⟨fun h => ⟨h, z.2.1.1.2⟩, fun h => h.1⟩)
  -- `P_W0` is good on both `ZeroPreimage h₀` and `ZeroPreimage h₁`, and `P_W` is good on all of `D.OpenPreimage`:
  have hPW0_L : IsGoodPerturbMatrix hN0 (Subtype.val : ZeroPreimage h₀.toMO → EuclideanSpace ℝ (Fin (n + k)))
      (fun x => fderiv ℝ T₀.fiberVec x.1) Set.univ P_W0 :=
    ⟨hPW0_norm, fun x _ w hw hne r hr hEq => by
      let r0 : (⟨Set.Ioo (-(1 / 32 : ℝ)) (1 / 32), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) := ⟨0, by norm_num, by norm_num⟩
      have hm := hcol_match T₀ (-(1 / 32)) (1 / 32) (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
        (fun r' h' x' => hGL r' x' (by linarith [h'.2]))
        (fun r' h' => hDfL16 r' ⟨h'.1, by linarith [h'.2]⟩) leftO
        (fun z => ⟨fun h => ⟨hz_lo z, h⟩, fun h => h.2⟩) x r0
      have hv_n : A_iso (snocVec (n + k) (w, 0)) ∈ normalSubspace (n + 1) D.E_a (leftCol (x, r0)).1 :=
        (hm.1 _).mpr ⟨by simp [A_iso], by simpa [A_iso] using hw⟩
      have hv_ne : A_iso (snocVec (n + k) (w, 0)) ≠ 0 := fun h0 => hne <| by
        simpa [A_iso] using congrArg (fun v => projVec (Nat.le_succ (n + k)) (A_iso.symm v)) h0
      have hzK : (leftCol (x, r0)).1 ∈ D.slabSet := by
        show 0 ≤ (snocVec (n + k) (x.1, 0)) (Fin.last (n + k)) ∧ (snocVec (n + k) (x.1, 0)) (Fin.last (n + k)) ≤ 1; simp
      exact hPW.2 (leftCol (x, r0)).1 hzK _ hv_n hv_ne r hr
        (by rw [← vecToCLM_restrictMatrix P_W w, hm.2 w, padVec_assocIso_snoc hN0 hN1' w]; exact hEq)⟩
  have hPW0_R : IsGoodPerturbMatrix hN0 (Subtype.val : ZeroPreimage h₁.toMO → EuclideanSpace ℝ (Fin (n + k)))
      (fun x => fderiv ℝ T₁.fiberVec x.1) Set.univ P_W0 :=
    ⟨hPW0_norm, fun y _ w hw hne r hr hEq => by
      let r1 : (⟨Set.Ioo (1 - 1 / 32 : ℝ) (1 + 1 / 32), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) := ⟨1, by norm_num, by norm_num⟩
      have hm := hcol_match T₁ (1 - 1 / 32) (1 + 1 / 32) (fun _ h => ⟨by linarith [h.1], h.2⟩)
        (fun r' h' x' => hGR r' x' (by linarith [h'.1]))
        (fun r' h' => hDfR16 r' ⟨by linarith [h'.1], h'.2⟩) rightO
        (fun z => ⟨fun h => ⟨h, z.2.1.1.2⟩, fun h => h.1⟩) y r1
      have hv_n : A_iso (snocVec (n + k) (w, 0)) ∈ normalSubspace (n + 1) D.E_a (rightCol (y, r1)).1 :=
        (hm.1 _).mpr ⟨by simp [A_iso], by simpa [A_iso] using hw⟩
      have hv_ne : A_iso (snocVec (n + k) (w, 0)) ≠ 0 := fun h0 => hne <| by
        simpa [A_iso] using congrArg (fun v => projVec (Nat.le_succ (n + k)) (A_iso.symm v)) h0
      have hzK : (rightCol (y, r1)).1 ∈ D.slabSet := by
        show 0 ≤ (snocVec (n + k) (y.1, 1)) (Fin.last (n + k)) ∧ (snocVec (n + k) (y.1, 1)) (Fin.last (n + k)) ≤ 1; simp
      exact hPW.2 (rightCol (y, r1)).1 hzK _ hv_n hv_ne r hr
        (by rw [← vecToCLM_restrictMatrix P_W w, hm.2 w, padVec_assocIso_snoc hN0 hN1' w]; exact hEq)⟩
  have hPW_all : IsGoodPerturbMatrix hN1' D.E_a D.A_W Set.univ P_W :=
    ⟨hPW.1, fun z _ v hv hne r hr hEq => by
      by_cases hz : z ∈ D.slabSet
      · exact hPW.2 z hz v hv hne r hr hEq
      · by_cases hlt : z.1 (Fin.last (n + k)) < 0
        · have hzL : z ∈ leftO := by show z.1 (Fin.last (n + k)) < 1 / 32; linarith
          let p := leftCol.symm ⟨z, hzL⟩
          have hp_eq : (leftCol p).1 = z := congrArg Subtype.val (leftCol.apply_symm_apply ⟨z, hzL⟩)
          have hm := hcol_match T₀ (-(1 / 32)) (1 / 32) (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
            (fun r' h' x' => hGL r' x' (by linarith [h'.2]))
            (fun r' h' => hDfL16 r' ⟨h'.1, by linarith [h'.2]⟩) leftO
            (fun z' => ⟨fun h => ⟨hz_lo z', h⟩, fun h => h.2⟩) p.1 p.2
          obtain ⟨hv_last, hv_n⟩ := (hm.1 v).mp (hp_eq.symm ▸ hv)
          have hv_eq : A_iso (snocVec (n + k) (projVec (Nat.le_succ (n + k)) (A_iso.symm v), 0)) = v := by
            rw [← hv_last]
            change A_iso (snocVec (n + k) ((snocVec (n + k)).symm (A_iso.symm v))) = v
            rw [(snocVec (n + k)).apply_symm_apply, A_iso.apply_symm_apply]
          have hw_ne : projVec (Nat.le_succ (n + k)) (A_iso.symm v) ≠ 0 := fun h0 => hne (by rw [← hv_eq, h0]; simp)
          refine hPW0_L.2 p.1 (mem_univ _) _ hv_n hw_ne r hr ?_
          rw [vecToCLM_restrictMatrix, ← hm.2, ← padVec_assocIso_snoc hN0 hN1', hv_eq, hp_eq]; exact hEq
        · have hgt : 1 < z.1 (Fin.last (n + k)) := lt_of_not_ge fun hle => hz ⟨not_lt.mp hlt, hle⟩
          have hzR : z ∈ rightO := by show 1 - 1 / 32 < z.1 (Fin.last (n + k)); linarith
          let p := rightCol.symm ⟨z, hzR⟩
          have hp_eq : (rightCol p).1 = z := congrArg Subtype.val (rightCol.apply_symm_apply ⟨z, hzR⟩)
          have hm := hcol_match T₁ (1 - 1 / 32) (1 + 1 / 32) (fun _ h => ⟨by linarith [h.1], h.2⟩)
            (fun r' h' x' => hGR r' x' (by linarith [h'.1]))
            (fun r' h' => hDfR16 r' ⟨by linarith [h'.1], h'.2⟩) rightO
            (fun z' => ⟨fun h => ⟨h, z'.2.1.1.2⟩, fun h => h.1⟩) p.1 p.2
          obtain ⟨hv_last, hv_n⟩ := (hm.1 v).mp (hp_eq.symm ▸ hv)
          have hv_eq : A_iso (snocVec (n + k) (projVec (Nat.le_succ (n + k)) (A_iso.symm v), 0)) = v := by
            rw [← hv_last]
            change A_iso (snocVec (n + k) ((snocVec (n + k)).symm (A_iso.symm v))) = v
            rw [(snocVec (n + k)).apply_symm_apply, A_iso.apply_symm_apply]
          have hw_ne : projVec (Nat.le_succ (n + k)) (A_iso.symm v) ≠ 0 := fun h0 => hne (by rw [← hv_eq, h0]; simp)
          refine hPW0_R.2 p.1 (mem_univ _) _ hv_n hw_ne r hr ?_
          rw [vecToCLM_restrictMatrix, ← hm.2, ← padVec_assocIso_snoc hN0 hN1', hv_eq, hp_eq]; exact hEq⟩
  have hLW_cont : Continuous (fun p : unitInterval × D.OpenPreimage => matrixNormalHomotopy hN1' D.A_W P_W p) :=
    (continuous_matrixNormalHomotopy hN1' D.contMDiff_A_W.continuous (continuous_const (y := P_W))).comp
      (continuous_const.prodMk continuous_id : Continuous (fun p : unitInterval × D.OpenPreimage => ((), p)))
  have hLW_inj_all : ∀ p : unitInterval × D.OpenPreimage, ∀ v ∈ normalSubspace (n + 1) D.E_a p.2,
      matrixNormalHomotopy hN1' D.A_W P_W p v = 0 → v = 0 := fun p v hv h0 =>
    matrixNormalHomotopy_injective hN1' (fun z _ w hw h => (A_W_normal_properties D z).1 w hw h) hPW_all (mem_univ p.2) hv h0
  let P_U : C(unitInterval × D.OpenPreimage, Grassmannian k N) :=
    ⟨fun p => grassmannianOfSubmodule
        (Submodule.map (matrixNormalHomotopy hN1' D.A_W P_W p).toLinearMap (normalSubspace (n + 1) D.E_a p.2))
        (finrank_map_normalSubspace D.mfderiv_E_a_injective _ (hLW_inj_all p)),
      continuous_grassmannianOfNormalFamily D.contMDiff_E_a D.mfderiv_E_a_injective hLW_cont hLW_inj_all⟩
  have _ : CompactSpace D.slabSet := isCompact_iff_compactSpace.mp D.isCompact_slabSet
  let P_slab : C(unitInterval × D.slabSet, Grassmannian k N) :=
    ⟨fun p => P_U (p.1, p.2.1), P_U.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  obtain ⟨A_slab, hAslab_0, hAslab_act, _⟩ := exists_soLift_of_homotopy P_slab
  let clampU : C(D.OpenPreimage, D.slabSet) :=
    ⟨fun z =>
      ⟨⟨snocVec (n + k) (projVec (Nat.le_succ (n + k)) z.1, collarClamp (z.1 (Fin.last (n + k)))),
        ⟨⟨by have hc := collarClamp_mem_Icc (z.1 (Fin.last (n + k)))
             show (snocSwapEquiv (n + k) (snocVec (n + k) _)).1 ∈ Set.Ioo (-1 / 32 : ℝ) (1 + 1 / 32)
             rw [snocSwapEquiv_snocVec]; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩,
          mem_univ _⟩,
          by
            rw [snocSwapEquiv_snocVec]
            have hz := z.2.2
            change D.GO (z.1 (Fin.last (n + k)), projVec (Nat.le_succ (n + k)) z.1) ∈ zeroSection k N at hz
            by_cases h1 : z.1 (Fin.last (n + k)) < 1 / 16
            · rw [D.hGOL _ _ (collarClamp_lt_left h1).le]; rwa [D.hGOL _ _ h1.le] at hz
            · by_cases h2 : 15 / 16 < z.1 (Fin.last (n + k))
              · rw [D.hGOR _ _ (collarClamp_gt_right h2).le]; rwa [D.hGOR _ _ h2.le] at hz
              · rwa [collarClamp_eq_self_mid (not_lt.mp h1) (not_lt.mp h2)]⟩⟩,
        by have hc := collarClamp_mem_Icc (z.1 (Fin.last (n + k)))
           exact ⟨by simpa using hc.1, by simpa using hc.2⟩⟩,
      continuous_induced_rng.mpr (continuous_induced_rng.mpr
        ((snocVec (n + k)).continuous.comp
          (((projVec (Nat.le_succ (n + k))).continuous.comp continuous_subtype_val).prodMk
            (continuous_collarClamp.comp ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp continuous_subtype_val)))))⟩
  have hPU_0 : ∀ z : D.OpenPreimage, P_U (0, z) = θ.map (D.B_U z) := fun z => by
    rw [D.B_U_map z]; dsimp only [P_U, ContinuousMap.coe_mk]
    refine grassmannianOfSubmodule_eq_of_mem_iff _ _ fun w => ?_
    rw [matrixNormalHomotopy_zero]; exact (A_W_normal_properties D z).2 w
  have hPU_1 : ∀ z : D.OpenPreimage, P_U (1, z) = bordismNormalGaussMap n Subtype.val D.mfderiv_openPreimage_val_injective hN1 z := fun z => by
    dsimp only [P_U, ContinuousMap.coe_mk]
    refine grassmannianOfSubmodule_eq_of_mem_iff _ _ fun w => ?_
    rw [matrixNormalHomotopy_one]; constructor
    · rintro ⟨v, hv, rfl⟩
      have hvn := (D.mem_normalSubspace_E_a_iff z v).mp hv
      change bordismNormalProjMatrix n Subtype.val hN1 z *ᵥ padVec hN1' v = _
      rw [bordismNormalProjMatrix_mulVec]
      have hpad : padVec hN1' v = padVec hN1 (A_iso.symm v) := by
        ext i; by_cases hi : i.1 < n + k + 1
        · rw [padVec_apply_lt hN1' _ (by omega), padVec_apply_lt hN1 _ hi]; rfl
        · rw [padVec_apply_ge hN1' _ (by omega), padVec_apply_ge hN1 _ (not_lt.mp hi)]
      rw [hpad]; simp only [bordismNormalProjOp, ContinuousLinearMap.comp_apply, projVec_padVec]
      rw [normalProj_eq_self hvn]; exact congrArg WithLp.ofLp hpad.symm
    · intro hw
      have hmul : bordismNormalProjMatrix n Subtype.val hN1 z *ᵥ w = (w : Fin N → ℝ) := hw
      rw [bordismNormalProjMatrix_mulVec] at hmul
      refine ⟨A_iso (normalProj (n + 1) Subtype.val z (projVec hN1 w)),
        (D.mem_normalSubspace_E_a_iff z _).mpr (by rw [A_iso.symm_apply_apply]; exact normalProj_mem _ z _), ?_⟩
      ext i; have hi := congrFun hmul i
      change (padVec hN1 (normalProj (n + 1) Subtype.val z (projVec hN1 w))) i = w i at hi
      rw [← hi]; change (padVec hN1' (A_iso (normalProj (n + 1) Subtype.val z (projVec hN1 w)))) i = _
      by_cases hlt : i.1 < n + k + 1
      · rw [padVec_apply_lt hN1' _ (by omega), padVec_apply_lt hN1 _ hlt]; rfl
      · rw [padVec_apply_ge hN1' _ (by omega), padVec_apply_ge hN1 _ (not_lt.mp hlt)]
  -- Single unified collar-independence lemma for `P_U` on any constant collar `(a, b)`:
  have hPU_collar : ∀ {h_s : BallSupportedTheta (n + k) k N θ X}
      (T_s : TransverseZeroData h_s.toMO.toContinuousMap Set.univ)
      (hP_s : letI := chartedSpaceZeroPreimage h_s.toMO T_s
        IsGoodPerturbMatrix hN0 (Subtype.val : ZeroPreimage h_s.toMO → EuclideanSpace ℝ (Fin (n + k)))
          (fun x => fderiv ℝ T_s.fiberVec x.1) Set.univ P_W0)
      (a b : ℝ) (hab : ∀ r ∈ Set.Ioo a b, -1 / 32 < r ∧ r < 1 + 1 / 32)
      (hGs : ∀ r ∈ Set.Ioo a b, ∀ x, D.G (r, x) = h_s.toContinuousMap x)
      (hDf : ∀ r ∈ Set.Ioo a b, ∀ x ∈ T_s.nbhd, (r, x) ∈ D.Dext.nbhd ∧ D.Dext.fiberVec (r, x) = T_s.fiberVec x)
      (O_U : TopologicalSpace.Opens D.OpenPreimage)
      (hO_iff : ∀ z : D.OpenPreimage, z ∈ O_U ↔ z.1 (Fin.last (n + k)) ∈ Set.Ioo a b)
      (s : unitInterval) (x : ZeroPreimage h_s.toMO) (r : (⟨Set.Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)),
      P_U (s, (D.mkCollar T_s a b hab hGs O_U hO_iff (x, r)).1) =
        zeroPreimagePlanePath h_s T_s hN0 P_W0 hP_s (s, x) := by
    intro h_s T_s hP_s a b hab hGs hDf O_U hO_iff s x r
    let _ := chartedSpaceZeroPreimage h_s.toMO T_s; have _ := isManifold_zeroPreimage h_s.toMO T_s
    have hm := hcol_match T_s a b hab hGs hDf O_U hO_iff x r
    dsimp only [P_U, zeroPreimagePlanePath, ContinuousMap.coe_mk]
    refine grassmannianOfSubmodule_eq_of_submodule_eq _ _ ?_
    ext y0; constructor
    · rintro ⟨v, hv, rfl⟩; obtain ⟨hv_last, hv_n⟩ := (hm.1 v).mp hv
      have hv_eq : A_iso (snocVec (n + k) (projVec (Nat.le_succ (n + k)) (A_iso.symm v), 0)) = v := by
        rw [← hv_last]
        change A_iso (snocVec (n + k) ((snocVec (n + k)).symm (A_iso.symm v))) = v
        rw [(snocVec (n + k)).apply_symm_apply, A_iso.apply_symm_apply]
      refine ⟨projVec (Nat.le_succ (n + k)) (A_iso.symm v), hv_n, ?_⟩
      rw [← hv_eq]; dsimp only [matrixNormalHomotopy]; split_ifs <;>
        simp [hm.2, A_iso, P_W0, padVec_assocIso_snoc hN0 hN1', vecToCLM_restrictMatrix]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨A_iso (snocVec (n + k) (v, 0)), (hm.1 _).mpr ⟨by simp [A_iso], by simpa [A_iso] using hv⟩, ?_⟩
      dsimp only [matrixNormalHomotopy]; split_ifs <;>
        simp [hm.2, A_iso, P_W0, padVec_assocIso_snoc hN0 hN1', vecToCLM_restrictMatrix]
  have hPU_leftCol : ∀ s x r, P_U (s, (leftCol (x, r)).1) = zeroPreimagePlanePath h₀ T₀ hN0 P_W0 hPW0_L (s, x) :=
    fun s x r => hPU_collar T₀ hPW0_L (-(1 / 32)) (1 / 32) (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
      (fun r' h' x' => hGL r' x' (by linarith [h'.2]))
      (fun r' h' => hDfL16 r' ⟨h'.1, by linarith [h'.2]⟩) leftO
      (fun z' => ⟨fun h => ⟨hz_lo z', h⟩, fun h => h.2⟩) s x r
  have hPU_rightCol : ∀ s y r, P_U (s, (rightCol (y, r)).1) = zeroPreimagePlanePath h₁ T₁ hN0 P_W0 hPW0_R (s, y) :=
    fun s y r => hPU_collar T₁ hPW0_R (1 - 1 / 32) (1 + 1 / 32) (fun _ h => ⟨by linarith [h.1], h.2⟩)
      (fun r' h' x' => hGR r' x' (by linarith [h'.1]))
      (fun r' h' => hDfR16 r' ⟨by linarith [h'.1], h'.2⟩) rightO
      (fun z' => ⟨fun h => ⟨h, z'.2.1.1.2⟩, fun h => h.1⟩) s y r
  have hPU_clamp : ∀ s (z : D.OpenPreimage), P_slab (s, clampU z) = P_U (s, z) := fun s z => by
    change P_U (s, (clampU z).1) = P_U (s, z)
    by_cases h1 : z.1 (Fin.last (n + k)) < 1 / 16
    · have hz_x : projVec (Nat.le_succ (n + k)) z.1 ∈ h₀.toMO.toContinuousMap ⁻¹' zeroSection k N := by
        have hz := z.2.2; change D.GO (z.1 (Fin.last (n + k)), projVec (Nat.le_succ (n + k)) z.1) ∈ _ at hz
        rwa [D.hGOL _ _ h1.le] at hz
      let x : ZeroPreimage h₀.toMO := ⟨projVec (Nat.le_succ (n + k)) z.1, hz_x⟩
      let O16 : TopologicalSpace.Opens D.OpenPreimage :=
        ⟨{w | w.1 (Fin.last (n + k)) < 1 / 16},
          isOpen_lt ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp D.contMDiff_openPreimage_val.continuous) continuous_const⟩
      let col16 := D.mkCollar T₀ (-(1 / 32)) (1 / 16) (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
        (fun r' h' y' => hGL r' y' h'.2.le) O16 (fun w => ⟨fun h => ⟨hz_lo w, h⟩, fun h => h.2⟩)
      have hz_eq : z = (col16 (x, ⟨z.1 (Fin.last (n + k)), hz_lo z, h1⟩)).1 :=
        Subtype.ext ((snocVec (n + k)).apply_symm_apply z.1).symm
      have hcz_eq : (clampU z).1 = (col16 (x, ⟨collarClamp (z.1 (Fin.last (n + k))),
          by linarith [(collarClamp_mem_Icc (z.1 (Fin.last (n + k)))).1], collarClamp_lt_left h1⟩)).1 :=
        Subtype.ext rfl
      rw [hcz_eq, hPU_collar T₀ hPW0_L _ _ _ _ hDfL16 O16 _, hz_eq, hPU_collar T₀ hPW0_L _ _ _ _ hDfL16 O16 _]
    · by_cases h2 : 15 / 16 < z.1 (Fin.last (n + k))
      · have hz_y : projVec (Nat.le_succ (n + k)) z.1 ∈ h₁.toMO.toContinuousMap ⁻¹' zeroSection k N := by
          have hz := z.2.2; change D.GO (z.1 (Fin.last (n + k)), projVec (Nat.le_succ (n + k)) z.1) ∈ _ at hz
          rwa [D.hGOR _ _ h2.le] at hz
        let y : ZeroPreimage h₁.toMO := ⟨projVec (Nat.le_succ (n + k)) z.1, hz_y⟩
        let O15 : TopologicalSpace.Opens D.OpenPreimage :=
          ⟨{w | 15 / 16 < w.1 (Fin.last (n + k))},
            isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp D.contMDiff_openPreimage_val.continuous)⟩
        let col15 := D.mkCollar T₁ (15 / 16) (1 + 1 / 32) (fun _ h => ⟨by linarith [h.1], h.2⟩)
          (fun r' h' y' => hGR r' y' h'.1.le) O15 (fun w => ⟨fun h => ⟨h, w.2.1.1.2⟩, fun h => h.1⟩)
        have hz_eq : z = (col15 (y, ⟨z.1 (Fin.last (n + k)), h2, z.2.1.1.2⟩)).1 :=
          Subtype.ext ((snocVec (n + k)).apply_symm_apply z.1).symm
        have hcz_eq : (clampU z).1 = (col15 (y, ⟨collarClamp (z.1 (Fin.last (n + k))),
            collarClamp_gt_right h2, by linarith [(collarClamp_mem_Icc (z.1 (Fin.last (n + k)))).2]⟩)).1 :=
          Subtype.ext rfl
        rw [hcz_eq, hPU_collar T₁ hPW0_R _ _ _ _ hDfR16 O15 _, hz_eq, hPU_collar T₁ hPW0_R _ _ _ _ hDfR16 O15 _]
      · have hcz_eq : (clampU z).1 = z := Subtype.ext <| by
          change snocVec (n + k) (projVec (Nat.le_succ (n + k)) z.1, collarClamp (z.1 (Fin.last (n + k)))) = z.1
          rw [collarClamp_eq_self_mid (not_lt.mp h1) (not_lt.mp h2)]; exact (snocVec (n + k)).apply_symm_apply z.1
        rw [hcz_eq]
  -- Assemble the collared `ThetaBordism` and chain with lift/matrix independence:
  let r0_col : (⟨Set.Ioo (-(1 / 32 : ℝ)) (1 / 32), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) := ⟨0, by norm_num, by norm_num⟩
  let r1_col : (⟨Set.Ioo (1 - 1 / 32 : ℝ) (1 + 1 / 32), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) := ⟨1, by norm_num, by norm_num⟩
  let A_left : C(unitInterval × ZeroPreimage h₀.toMO, Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
    ⟨fun p => A_slab (p.1, clampU (leftCol (p.2, r0_col)).1),
      A_slab.continuous.comp (continuous_fst.prodMk (clampU.continuous.comp
        (continuous_subtype_val.comp (leftCol.continuous.comp (continuous_snd.prodMk continuous_const)))))⟩
  let A_right : C(unitInterval × ZeroPreimage h₁.toMO, Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
    ⟨fun p => A_slab (p.1, clampU (rightCol (p.2, r1_col)).1),
      A_slab.continuous.comp (continuous_fst.prodMk (clampU.continuous.comp
        (continuous_subtype_val.comp (rightCol.continuous.comp (continuous_snd.prodMk continuous_const)))))⟩
  have hAleft_act : ∀ s x, A_left (s, x) • zeroPreimagePlanePath h₀ T₀ hN0 P_W0 hPW0_L (0, x) =
      zeroPreimagePlanePath h₀ T₀ hN0 P_W0 hPW0_L (s, x) := fun s x => by
    rw [← hPU_leftCol 0 x r0_col, ← hPU_leftCol s x r0_col, ← hPU_clamp 0, ← hPU_clamp s]
    exact hAslab_act s (clampU (leftCol (x, r0_col)).1)
  have hAright_act : ∀ s y, A_right (s, y) • zeroPreimagePlanePath h₁ T₁ hN0 P_W0 hPW0_R (0, y) =
      zeroPreimagePlanePath h₁ T₁ hN0 P_W0 hPW0_R (s, y) := fun s y => by
    rw [← hPU_rightCol 0 y r1_col, ← hPU_rightCol s y r1_col, ← hPU_clamp 0, ← hPU_clamp s]
    exact hAslab_act s (clampU (rightCol (y, r1_col)).1)
  have hFU_L : ∀ x r, D.F_U (leftCol (x, r)).1 = zeroPreimageX h₀ x := fun x r =>
    congrArg Prod.fst ((isOpenEmbedding_openDiskToHalfSmash θ).injective (by
      rw [openDiskToHalfSmash_liftHalfSmashOpen, openDiskToHalfSmash_liftHalfSmashOpen]
      show D.G (snocSwapEquiv (n + k) (snocVec (n + k) (x.1, r.1))) = h₀.toContinuousMap x.1
      rw [snocSwapEquiv_snocVec]; exact hGL r.1 x.1 (by linarith [r.2.2])))
  have hFU_R : ∀ y r, D.F_U (rightCol (y, r)).1 = zeroPreimageX h₁ y := fun y r =>
    congrArg Prod.fst ((isOpenEmbedding_openDiskToHalfSmash θ).injective (by
      rw [openDiskToHalfSmash_liftHalfSmashOpen, openDiskToHalfSmash_liftHalfSmashOpen]
      show D.G (snocSwapEquiv (n + k) (snocVec (n + k) (y.1, r.1))) = h₁.toContinuousMap y.1
      rw [snocSwapEquiv_snocVec]; exact hGR r.1 y.1 (by linarith [r.2.1])))
  have hBU_L : ∀ x r, D.B_U (leftCol (x, r)).1 = zeroPreimageB h₀ x := fun x r =>
    congrArg (fun p : X × OpenDiskTheta θ => p.2.1.1) ((isOpenEmbedding_openDiskToHalfSmash θ).injective (by
      rw [openDiskToHalfSmash_liftHalfSmashOpen, openDiskToHalfSmash_liftHalfSmashOpen]
      show D.G (snocSwapEquiv (n + k) (snocVec (n + k) (x.1, r.1))) = h₀.toContinuousMap x.1
      rw [snocSwapEquiv_snocVec]; exact hGL r.1 x.1 (by linarith [r.2.2])))
  have hBU_R : ∀ y r, D.B_U (rightCol (y, r)).1 = zeroPreimageB h₁ y := fun y r =>
    congrArg (fun p : X × OpenDiskTheta θ => p.2.1.1) ((isOpenEmbedding_openDiskToHalfSmash θ).injective (by
      rw [openDiskToHalfSmash_liftHalfSmashOpen, openDiskToHalfSmash_liftHalfSmashOpen]
      show D.G (snocSwapEquiv (n + k) (snocVec (n + k) (y.1, r.1))) = h₁.toContinuousMap y.1
      rw [snocSwapEquiv_snocVec]; exact hGR r.1 y.1 (by linarith [r.2.1])))
  let s₀' := zeroPreimageThetaManifoldOfSOLift h₀ T₀ hN0 P_W0 hPW0_L A_left hAleft_act
  let s₁' := zeroPreimageThetaManifoldOfSOLift h₁ T₁ hN0 P_W0 hPW0_R A_right hAright_act
  let B_main : ThetaBordism hN1 s₀' s₁' :=
    { L := 1, L_pos := zero_lt_one, δ := 1 / 32, δ_pos := by norm_num, δ_lt := by norm_num
      U := D.OpenPreimage, E := Subtype.val, E_smooth := D.contMDiff_openPreimage_val
      E_inj := Subtype.val_injective, E_imm := D.mfderiv_openPreimage_val_injective
      tau_bounds := fun z => ⟨by linarith [show -1 / 32 < z.1 (Fin.last (n + k)) from z.2.1.1.1],
        show z.1 (Fin.last (n + k)) < 1 + 1 / 32 from z.2.1.1.2⟩
      slab_compact := D.isCompact_slabSet
      leftCollar := leftCol, rightCollar := rightCol
      leftCollar_E := fun _ _ => rfl, rightCollar_E := fun _ _ => rfl
      F := D.F_U, leftCollar_F := hFU_L, rightCollar_F := hFU_R
      lift := ⟨⟨fun z => SOEquivariantStructure.act (A_slab (1, clampU z)) (D.B_U z),
          SOEquivariantStructure.continuous_act.comp
            ((A_slab.continuous.comp (continuous_const.prodMk clampU.continuous)).prodMk D.B_U.continuous)⟩,
        fun z => by
          change θ.map (SOEquivariantStructure.act (A_slab (1, clampU z)) (D.B_U z)) =
            bordismNormalGaussMap n Subtype.val D.mfderiv_openPreimage_val_injective hN1 z
          rw [SOEquivariantStructure.map_act, ← hPU_0 z, ← hPU_clamp 0 z, hAslab_act 1 (clampU z),
            hPU_clamp 1 z, hPU_1 z]⟩
      leftCollar_lift := fun x r => by
        change SOEquivariantStructure.act (A_slab (1, clampU (leftCol (x, r)).1)) (D.B_U (leftCol (x, r)).1) = _
        have hc : clampU (leftCol (x, r)).1 = clampU (leftCol (x, r0_col)).1 := by
          apply Subtype.ext; apply Subtype.ext
          show snocVec (n + k) (projVec (Nat.le_succ (n + k)) (snocVec (n + k) (x.1, r.1)), collarClamp ((snocVec (n + k) (x.1, r.1)) (Fin.last (n + k)))) =
            snocVec (n + k) (projVec (Nat.le_succ (n + k)) (snocVec (n + k) (x.1, 0)), collarClamp ((snocVec (n + k) (x.1, 0)) (Fin.last (n + k))))
          simp [collarClamp_eq_zero r.2.2.le, collarClamp_eq_zero (show (0 : ℝ) ≤ 1 / 32 by norm_num)]
        rw [hc, hBU_L x r]; rfl
      rightCollar_lift := fun y r => by
        change SOEquivariantStructure.act (A_slab (1, clampU (rightCol (y, r)).1)) (D.B_U (rightCol (y, r)).1) = _
        have hc : clampU (rightCol (y, r)).1 = clampU (rightCol (y, r1_col)).1 := by
          apply Subtype.ext; apply Subtype.ext
          show snocVec (n + k) (projVec (Nat.le_succ (n + k)) (snocVec (n + k) (y.1, r.1)), collarClamp ((snocVec (n + k) (y.1, r.1)) (Fin.last (n + k)))) =
            snocVec (n + k) (projVec (Nat.le_succ (n + k)) (snocVec (n + k) (y.1, 1)), collarClamp ((snocVec (n + k) (y.1, 1)) (Fin.last (n + k))))
          have hr1 : 31 / 32 ≤ r.1 := by have h := r.2.1; change (1 : ℝ) - 1 / 32 < r.1 at h; linarith
          simp [collarClamp_eq_one hr1, collarClamp_eq_one (show (31 / 32 : ℝ) ≤ 1 by norm_num)]
        rw [hc, hBU_R y r]; rfl }
  obtain ⟨BL1⟩ := zeroPreimageThetaManifoldWithMatrix_bordant hk hN2 h₀ T₀ P₀ P_W0 hP₀ hPW0_L
  obtain ⟨BL2⟩ := zeroPreimageThetaManifoldOfSOLift_bordant hN1 h₀ T₀ P_W0 hPW0_L
    _ A_left
    (exists_soLift_of_homotopy (zeroPreimagePlanePath h₀ T₀ hN0 P_W0 hPW0_L)).choose_spec.1
    (fun x => hAslab_0 (clampU (leftCol (x, r0_col)).1))
    (exists_soLift_of_homotopy (zeroPreimagePlanePath h₀ T₀ hN0 P_W0 hPW0_L)).choose_spec.2.1 hAleft_act
  obtain ⟨BR1⟩ := zeroPreimageThetaManifoldOfSOLift_bordant hN1 h₁ T₁ P_W0 hPW0_R
    A_right _
    (fun y => hAslab_0 (clampU (rightCol (y, r1_col)).1))
    (exists_soLift_of_homotopy (zeroPreimagePlanePath h₁ T₁ hN0 P_W0 hPW0_R)).choose_spec.1
    hAright_act (exists_soLift_of_homotopy (zeroPreimagePlanePath h₁ T₁ hN0 P_W0 hPW0_R)).choose_spec.2.1
  obtain ⟨BR2⟩ := zeroPreimageThetaManifoldWithMatrix_bordant hk hN2 h₁ T₁ P_W0 P₁ hPW0_R hP₁
  exact ⟨(((BL1.trans BL2).trans B_main).trans BR1).trans BR2⟩

end SymmetryPhysics.Topology.GeometricBordism.Theta
