/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralThomSpaceAndFiniteness
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.DetTautLineBundle

/-!
# Oriented Tautological Bundle Orientation and Finite-Type Homology

Establishes the orientation and finite-type integral homology of oriented Grassmannians
and oriented Thom spaces:

1. **`orientedTautOrientation`:** canonical `OrientedVectorBundle k (orientedStructure k N).tautBundle`
   constructed from Kato frames and `gl_action_intStdThomClass`.
2. **`orientedGrChartedSpace`, `orientedGr_intHomology_finite`, `orientedSphereBundle_intHomology_finite`,
   `mso_intHomology_finite`:** topological manifold structure on `Gr̃_k(ℝ^N)` via `DetTautFiber k N`
   and finitely generated integral singular homology for `Gr̃_k(ℝ^N)`, `S(γ_k)`, and `MSO(k, N)`.
3. **`orientedGr_intTensorRatToRat_bijective`, `mso_intTensorRatToRat_bijective`:** rational
   universal-coefficient isomorphisms `ℚ ⊗_ℤ H^m(-; ℤ) ≃ₗ[ℚ] H^m(-; ℚ)` for `Gr̃_k(ℝ^N)` and `MSO(k, N)`.
-/

noncomputable section

open CategoryTheory Matrix Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.RationalTopology

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.OrientedGrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

private instance instNonemptyTautFiber (k N : ℕ) (P : Grassmannian k N) :
    Nonempty (TautFiber k N P) := ⟨0⟩

/-! ### 1. Canonical Orientation on `(orientedStructure k N).tautBundle` -/

section OrientedTautOrientation

private def ogBaseSet {k N : ℕ} (F₀ : Stiefel k N) : Set (Grassmannian k N) :=
  (fun P : Grassmannian k N => matToCLM P.1) ⁻¹' Metric.ball (matToCLM (stiefelToGr F₀).1) (katoDelta N)

private def ogFrame {k N : ℕ} (F₀ : Stiefel k N) (P : Grassmannian k N) : Stiefel k N :=
  stiefelLeftMul (katoRot (stiefelToGr F₀) P) F₀

private lemma ogFrame_gr {k N : ℕ} {F₀ : Stiefel k N} {P : Grassmannian k N} (hP : P ∈ ogBaseSet F₀) :
    stiefelToGr (ogFrame F₀ P) = P := by
  rw [ogFrame, stiefelToGr_leftMul,
    katoRot_smul (by simpa [ogBaseSet, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hP)]

private def stiefelCoord {k N : ℕ} (F : Stiefel k N) : C(TautFiber k N (stiefelToGr F), Fin k → ℝ) :=
  ⟨fun v => F.1ᵀ *ᵥ v.1.ofLp, continuous_pi fun i => by
    have hval : Continuous (fun v : TautFiber k N (stiefelToGr F) => v.1) :=
      continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp
        (FiberBundle.continuous_totalSpaceMk (EuclideanSpace ℝ (Fin k)) (TautFiber k N) (stiefelToGr F)))
    simpa [Matrix.mulVec, dotProduct] using continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul ((EuclideanSpace.proj j).continuous.comp hval)⟩

private lemma stiefelCoord_nz {k N : ℕ} (F : Stiefel k N) :
    Set.MapsTo (stiefelCoord F) {v | v ≠ 0} (finNonzero k) := fun v hv h0 => hv <| by
  apply Subtype.ext; apply PiLp.ext; intro j
  change F.1ᵀ *ᵥ v.1.ofLp = 0 at h0
  have hvP : (F.1 * F.1ᵀ) *ᵥ v.1.ofLp = v.1.ofLp := v.2
  rw [← hvP, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]; rfl

private lemma stiefel_ori_smul {k N : ℕ} (A : Matrix.specialOrthogonalGroup (Fin k) ℝ)
    (F G : Stiefel k N) (hG : A • F = G) (hgr : stiefelToGr G = stiefelToGr F) :
    cast (congrArg (fun P => IntTopRelCohomology (TautFiber k N P) {v | v ≠ 0} k) hgr)
      (intTopRelCohomologyMap (stiefelCoord G) (stiefelCoord_nz G) k (intStdThomClass k)) =
    intTopRelCohomologyMap (stiefelCoord F) (stiefelCoord_nz F) k (intStdThomClass k) := by
  subst hG
  let castCont : ∀ {P₁ P₂ : Grassmannian k N} (h : P₁ = P₂), C(TautFiber k N P₂, TautFiber k N P₁) :=
    fun h => ⟨fun v => cast (congrArg (TautFiber k N) h.symm) v, by subst h; exact continuous_id⟩
  have hcast_map : ∀ {P₁ P₂ : Grassmannian k N} (h : P₁ = P₂)
      (u : IntTopRelCohomology (TautFiber k N P₁) {v | v ≠ 0} k),
      cast (congrArg (fun P => IntTopRelCohomology (TautFiber k N P) {v | v ≠ 0} k) h) u =
        intTopRelCohomologyMap (castCont h) (fun v hv => by subst h; exact hv) k u := by
    rintro _ _ rfl u; exact Quotient.inductionOn' u fun _ => rfl
  rw [hcast_map hgr]
  have hval : ∀ v : TautFiber k N (stiefelToGr F), (castCont hgr v).1 = v.1 := fun v => by
    have : ∀ {P₁ P₂ : Grassmannian k N} (h : P₁ = P₂) (w : TautFiber k N P₂), (castCont h w).1 = w.1 := by
      rintro _ _ rfl _; rfl
    exact this hgr v
  have hpt : ∀ v : TautFiber k N (stiefelToGr F),
      stiefelCoord (A • F) (castCont hgr v) = (matMulVecCont A.1).comp (stiefelCoord F) v := fun v => by
    change (F.1 * A.1ᵀ)ᵀ *ᵥ (castCont hgr v).1.ofLp = A.1 *ᵥ (F.1ᵀ *ᵥ v.1.ofLp)
    rw [hval v, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
  have hdet1 : A.1.det = 1 := A.2.2
  have hdet : A.1.det ≠ 0 := by rw [hdet1]; norm_num
  have hcast_nz : ∀ {P₁ P₂ : Grassmannian k N} (h : P₁ = P₂) (v : TautFiber k N P₂), v ≠ 0 → castCont h v ≠ 0 := by
    rintro _ _ rfl _ hv; exact hv
  have hcomp := intTopRelCohomologyMap_comp_eq_rg (f := castCont hgr) (g := stiefelCoord (A • F))
    (h := (matMulVecCont A.1).comp (stiefelCoord F))
    (hf := fun v hv => hcast_nz hgr v hv) (hg := stiefelCoord_nz (A • F))
    (hh := fun v hv => matMulVec_mapsTo_finNonzero hdet (stiefelCoord_nz F hv))
    hpt k (intStdThomClass k)
  have hcomp2 := intTopRelCohomologyMap_comp_eq_rg (f := stiefelCoord F) (g := matMulVecCont A.1)
    (h := (matMulVecCont A.1).comp (stiefelCoord F)) (hf := stiefelCoord_nz F)
    (hg := matMulVec_mapsTo_finNonzero hdet)
    (hh := fun v hv => matMulVec_mapsTo_finNonzero hdet (stiefelCoord_nz F hv))
    (fun _ => rfl) k (intStdThomClass k)
  rw [hcomp, ← hcomp2, gl_action_intStdThomClass A.1 hdet]; simp [intMatSign, hdet1]

/-- Canonical orientation on the tautological `k`-plane bundle over `Gr̃_k(ℝ^N)`. -/
def orientedTautOrientation (k N : ℕ) : OrientedVectorBundle k (orientedStructure k N).tautBundle := by
  let oriRaw : ∀ F : Stiefel k N, IntTopRelCohomology (TautFiber k N (stiefelToGr F)) {v | v ≠ 0} k :=
    fun F => intTopRelCohomologyMap (stiefelCoord F) (stiefelCoord_nz F) k (intStdThomClass k)
  let oriFun : ∀ q : (orientedStructure k N).B,
      IntTopRelCohomology ((orientedStructure k N).tautBundle q) {v | v ≠ 0} k := fun q =>
    let F := Classical.choose (Quotient.exists_rep (q : OrientedGrassmannian k N))
    let hF : stiefelToGr F = (orientedStructure k N).map q := by
      have hq := Classical.choose_spec (Quotient.exists_rep (q : OrientedGrassmannian k N))
      change stiefelToGr F = orientedGrProj k N q; rw [← hq]; rfl
    cast (congrArg (fun P => IntTopRelCohomology (TautFiber k N P) {v | v ≠ 0} k) hF) (oriRaw F)
  have hori_eq : ∀ F : Stiefel k N, oriFun (Quotient.mk _ F : OrientedGrassmannian k N) = oriRaw F := fun F => by
    dsimp only [oriFun]
    rcases Quotient.exact (Classical.choose_spec (Quotient.exists_rep (Quotient.mk _ F : OrientedGrassmannian k N))) with ⟨A, hA⟩
    dsimp only at hA
    exact stiefel_ori_smul A F (Classical.choose (Quotient.exists_rep (Quotient.mk _ F : OrientedGrassmannian k N))) hA
      (by rw [← hA]; exact stiefelToGr_smul ⟨A.1, A.2.1⟩ F)
  refine ⟨oriFun, fun q₀ => ?_⟩
  obtain ⟨F₀, rfl⟩ := Quotient.exists_rep (q₀ : OrientedGrassmannian k N)
  let signRaw : Stiefel k N → ℝ := fun F => ((ogFrame F₀ (stiefelToGr F)).1ᵀ * F.1).det
  have hsign_inv : ∀ F₁ F₂,
      MulAction.orbitRel (Matrix.specialOrthogonalGroup (Fin k) ℝ) (Stiefel k N) F₁ F₂ →
      signRaw F₁ = signRaw F₂ := by
    rintro _ F₂ ⟨A, rfl⟩
    have hgr : stiefelToGr (A • F₂) = stiefelToGr F₂ := stiefelToGr_smul ⟨A.1, A.2.1⟩ F₂
    have hdetA : A.1.det = 1 := A.2.2
    change ((ogFrame F₀ (stiefelToGr (A • F₂))).1ᵀ * (F₂.1 * A.1ᵀ)).det = _
    rw [hgr, ← Matrix.mul_assoc, Matrix.det_mul, Matrix.det_transpose, hdetA, mul_one]
  let signQ : OrientedGrassmannian k N → ℝ := Quotient.lift signRaw hsign_inv
  let U₀ : Set (orientedStructure k N).B := {q | (orientedStructure k N).map q ∈ ogBaseSet F₀ ∧ 0 < signQ q}
  have hBaseOpen : IsOpen (ogBaseSet F₀) :=
    Metric.isOpen_ball.preimage ((continuous_matToCLM N).comp continuous_grassmannian_val)
  have hFrameCont : ContinuousOn (ogFrame F₀) (ogBaseSet F₀) := (continuous_stiefelLeftMul k N).comp_continuousOn
    (((continuousOn_katoRot k N).comp (continuousOn_const.prodMk continuousOn_id)
      (fun P hP => by
        change ‖matToCLM (stiefelToGr F₀).1 - matToCLM P.1‖ < katoDelta N
        rw [ogBaseSet, Set.mem_preimage, Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hP
        exact hP)).prodMk continuousOn_const)
  have hU₀_open : IsOpen U₀ := by
    change IsOpen (Quotient.mk _ ⁻¹' U₀)
    have hpre : Quotient.mk _ ⁻¹' U₀ = (stiefelToGr ⁻¹' ogBaseSet F₀) ∩ signRaw ⁻¹' Set.Ioi 0 := rfl
    rw [hpre]
    have hS : ContinuousOn signRaw (stiefelToGr ⁻¹' ogBaseSet F₀) :=
      continuous_id.matrix_det.comp_continuousOn ((continuous_fst.matrix_mul continuous_snd).comp_continuousOn
        ((continuous_subtype_val.matrix_transpose.comp_continuousOn
          (hFrameCont.comp (continuous_stiefelToGr k N).continuousOn (fun _ h => h))).prodMk continuous_subtype_val.continuousOn))
    exact hS.isOpen_inter_preimage (hBaseOpen.preimage (continuous_stiefelToGr k N)) isOpen_Ioi
  have hq₀_mem : (Quotient.mk _ F₀ : OrientedGrassmannian k N) ∈ U₀ := by
    have hmem : stiefelToGr F₀ ∈ ogBaseSet F₀ := by simp [ogBaseSet, katoDelta_pos]
    refine ⟨hmem, ?_⟩
    change 0 < ((stiefelLeftMul (katoRot (stiefelToGr F₀) (stiefelToGr F₀)) F₀).1ᵀ * F₀.1).det
    rw [katoRot_self]; simp [stiefelLeftMul, F₀.2]
  let toEuc (q : (orientedStructure k N).B) (v : (orientedStructure k N).tautBundle q) : EuclideanSpace ℝ (Fin k) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm ((ogFrame F₀ ((orientedStructure k N).map q)).1ᵀ *ᵥ v.1.ofLp)
  let toFn : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle →
      (orientedStructure k N).B × EuclideanSpace ℝ (Fin k) := fun x => (x.1, toEuc x.1 x.2)
  let invFn : (orientedStructure k N).B × EuclideanSpace ℝ (Fin k) →
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle :=
    fun p => if hp : (orientedStructure k N).map p.1 ∈ ogBaseSet F₀ then
      Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) p.1
        ⟨(EuclideanSpace.equiv (Fin N) ℝ).symm ((ogFrame F₀ ((orientedStructure k N).map p.1)).1 *ᵥ p.2.ofLp), by
          let G := ogFrame F₀ ((orientedStructure k N).map p.1)
          have hP : G.1 * G.1ᵀ = ((orientedStructure k N).map p.1).1 := congrArg Subtype.val (ogFrame_gr hp)
          change ((orientedStructure k N).map p.1).1 *ᵥ (G.1 *ᵥ p.2.ofLp) = G.1 *ᵥ p.2.ofLp
          rw [← hP, Matrix.mulVec_mulVec, Matrix.mul_assoc, G.2, Matrix.mul_one]⟩
      else Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) p.1 0
  have ht_cont : ContinuousOn toFn (Bundle.TotalSpace.proj ⁻¹' U₀) := by
    refine (FiberBundle.continuous_proj _ _).continuousOn.prodMk ?_
    refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
    have hsum : ContinuousOn (fun x : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle =>
        ∑ j : Fin N, (ogFrame F₀ ((orientedStructure k N).map x.1)).1 j i * x.2.1.ofLp j)
        (Bundle.TotalSpace.proj ⁻¹' U₀) :=
      continuousOn_finsetSum Finset.univ fun j _ =>
        (((continuous_apply i).comp ((continuous_apply j).comp
            (continuous_subtype_val : Continuous (fun F : Stiefel k N => F.1)))).comp_continuousOn
          (hFrameCont.comp ((orientedStructure k N).map.continuous.comp (FiberBundle.continuous_proj _ _)).continuousOn
            (fun _ hx => hx.1))).mul
        ((EuclideanSpace.proj j).continuous.comp (continuous_snd.comp
          ((isInducing_tautEmbed k N).continuous.comp (Pullback.continuous_lift _ _ _)))).continuousOn
    simpa [toFn, toEuc, Matrix.mulVec, dotProduct] using hsum
  have hinv_cont : ContinuousOn invFn (U₀ ×ˢ Set.univ) := by
    rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k)) (TautFiber k N) (orientedStructure k N).map).continuousOn_iff]
    refine (continuous_fst.continuousOn.congr fun p hp => by dsimp only [invFn, Function.comp_def]; rw [dif_pos hp.1.1]).prodMk ?_
    rw [(isInducing_tautEmbed k N).continuousOn_iff]
    refine (((orientedStructure k N).map.continuous.comp continuous_fst).continuousOn.congr fun p hp => by
      dsimp only [invFn, Function.comp_def]; rw [dif_pos hp.1.1]).prodMk ?_
    have hvec : ContinuousOn (fun p : (orientedStructure k N).B × EuclideanSpace ℝ (Fin k) =>
        (EuclideanSpace.equiv (Fin N) ℝ).symm ((ogFrame F₀ ((orientedStructure k N).map p.1)).1 *ᵥ p.2.ofLp))
        (U₀ ×ˢ Set.univ) :=
      (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => by
        have hsum : ContinuousOn (fun p : (orientedStructure k N).B × EuclideanSpace ℝ (Fin k) =>
            ∑ j : Fin k, (ogFrame F₀ ((orientedStructure k N).map p.1)).1 i j * p.2.ofLp j) (U₀ ×ˢ Set.univ) :=
          continuousOn_finsetSum Finset.univ fun j _ =>
            (((continuous_apply j).comp ((continuous_apply i).comp
                (continuous_subtype_val : Continuous (fun F : Stiefel k N => F.1)))).comp_continuousOn
              (hFrameCont.comp ((orientedStructure k N).map.continuous.comp continuous_fst).continuousOn
                (fun _ hp => hp.1.1))).mul
            ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
        simpa [Matrix.mulVec, dotProduct] using hsum)
    exact hvec.congr fun p hp => by dsimp only [invFn, Function.comp_def, tautEmbed, Bundle.Pullback.lift]; rw [dif_pos hp.1.1]
  let t : Bundle.Trivialization (EuclideanSpace ℝ (Fin k))
      (Bundle.TotalSpace.proj : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle → (orientedStructure k N).B) :=
    { toFun := toFn, invFun := invFn, source := Bundle.TotalSpace.proj ⁻¹' U₀, target := U₀ ×ˢ Set.univ
      map_source' := fun _ hx => ⟨hx, trivial⟩
      map_target' := fun p hp => by change (invFn p).1 ∈ U₀; dsimp only [invFn]; rw [dif_pos hp.1.1]; exact hp.1
      left_inv' := fun x hx => by
        dsimp only [toFn, invFn]; rw [dif_pos hx.1]
        exact Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext (PiLp.ext fun j => by
          have hG : (ogFrame F₀ ((orientedStructure k N).map x.1)).1 * (ogFrame F₀ ((orientedStructure k N).map x.1)).1ᵀ =
              ((orientedStructure k N).map x.1).1 := congrArg Subtype.val (ogFrame_gr hx.1)
          change ((ogFrame F₀ _).1 *ᵥ ((ogFrame F₀ _).1ᵀ *ᵥ x.2.1.ofLp)) j = x.2.1.ofLp j
          rw [Matrix.mulVec_mulVec, hG]; exact congrFun x.2.2 j)))
      right_inv' := fun p hp => by
        dsimp only [toFn, invFn]; rw [dif_pos hp.1.1]
        exact Prod.ext rfl (PiLp.ext fun i => by
          change ((ogFrame F₀ _).1ᵀ *ᵥ ((ogFrame F₀ _).1 *ᵥ p.2.ofLp)) i = p.2.ofLp i
          rw [Matrix.mulVec_mulVec, (ogFrame F₀ _).2, Matrix.one_mulVec])
      open_source := hU₀_open.preimage (FiberBundle.continuous_proj _ _), open_target := hU₀_open.prod isOpen_univ
      continuousOn_toFun := ht_cont, continuousOn_invFun := hinv_cont, baseSet := U₀, open_baseSet := hU₀_open
      source_eq := rfl, target_eq := rfl, proj_toFun := fun _ _ => rfl }
  have ht_lin : t.IsLinear ℝ := ⟨fun q _ =>
    { map_add := fun v w => PiLp.ext fun i => by change ((ogFrame F₀ _).1ᵀ *ᵥ (v.1.ofLp + w.1.ofLp)) i = _; rw [Matrix.mulVec_add]; rfl
      map_smul := fun c v => PiLp.ext fun i => by change ((ogFrame F₀ _).1ᵀ *ᵥ (c • v.1.ofLp)) i = _; rw [Matrix.mulVec_smul]; rfl }⟩
  refine ⟨t, ht_lin, 1, hq₀_mem, Or.inl rfl, fun q hq => ?_⟩
  obtain ⟨F, rfl⟩ := Quotient.exists_rep (q : OrientedGrassmannian k N); rw [hori_eq F, one_zsmul]
  let G := ogFrame F₀ (stiefelToGr F); let M := G.1ᵀ * F.1
  have hMdet : 0 < M.det := hq.2
  have hMf : ∀ v : TautFiber k N (stiefelToGr F),
      eucEquivFin k (t (Bundle.TotalSpace.mk' _ (Quotient.mk _ F : OrientedGrassmannian k N) v)).2 =
        M *ᵥ stiefelCoord F v := fun v => by
    change G.1ᵀ *ᵥ v.1.ofLp = (G.1ᵀ * F.1) *ᵥ (F.1ᵀ *ᵥ v.1.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]; have hP : (F.1 * F.1ᵀ) *ᵥ v.1.ofLp = v.1.ofLp := v.2
    rw [← Matrix.mulVec_mulVec, hP]
  let qF : (orientedStructure k N).B := Quotient.mk _ F
  have hc1 := intTopRelCohomologyMap_comp_eq_rg (f := stiefelCoord F) (g := matMulVecCont M)
    (h := ⟨fun v => eucEquivFin k (t (Bundle.TotalSpace.mk' _ qF v)).2,
      (eucEquivFin k).continuous.comp ((continuous_snd.comp_continuousOn t.continuousOn_toFun).comp_continuous
        (FiberBundle.continuous_totalSpaceMk (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle qF)
        (fun _ => by rw [t.mem_source]; exact hq))⟩)
    (hf := stiefelCoord_nz F) (hg := matMulVec_mapsTo_finNonzero hMdet.ne')
    (hh := fun v hv => by
      change eucEquivFin k (t _).2 ≠ 0; rw [hMf v]
      exact matMulVec_mapsTo_finNonzero hMdet.ne' (stiefelCoord_nz F hv))
    (fun v => (hMf v).symm) k (intStdThomClass k)
  rw [gl_action_intStdThomClass M hMdet.ne'] at hc1
  simp only [intMatSign, hMdet, ↓reduceIte, one_zsmul] at hc1
  exact hc1

end OrientedTautOrientation

/-! ### 2. Topological Manifold Structure and Finite-Type Homology on `Gr̃_k` and `MSO(k, N)` -/

section FiniteTypeHomology

/-- `OrientedGrassmannian k N` carries a topological manifold `ChartedSpace` for `1 ≤ k`. -/
@[instance_reducible]
def orientedGrChartedSpace {k N : ℕ} (hk : 1 ≤ k) :
    ChartedSpace (EuclideanSpace ℝ (Fin (k * (N - k) + 0))) (OrientedGrassmannian k N) :=
  letI := sphereBundleChartedSpace (d := k * (N - k)) (r := 0) (DetTautFiber k N) (continuous_detTautFiber_norm k N)
  (orientedGrHomeoDetSphere hk).symm.chartedSpace

theorem orientedGr_intHomology_finite {k N : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Module.Finite ℤ (IntTopHomology (OrientedGrassmannian k N) m) := by
  let _ := orientedGrChartedSpace (k := k) (N := N) hk
  exact intManifold_homology_finite (k * (N - k) + 0) (OrientedGrassmannian k N) m

theorem orientedSphereBundle_intHomology_finite {k N : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Module.Finite ℤ (IntTopHomology (SphereBundle (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle) m) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin ((r + 1) * (N - (r + 1)) + 0))) (orientedStructure (r + 1) N).B :=
    orientedGrChartedSpace (k := r + 1) (N := N) hk
  have : CompactSpace (orientedStructure (r + 1) N).B := instCompactSpaceOrientedGrassmannian (r + 1) N
  have : T2Space (Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r + 1))) (orientedStructure (r + 1) N).tautBundle) := by
    have hemb : Topology.IsEmbedding (Bundle.pullbackTotalSpaceEmbedding
        (F := EuclideanSpace ℝ (Fin (r + 1))) (E := TautFiber (r + 1) N) (orientedStructure (r + 1) N).map) :=
      ⟨inducing_pullbackTotalSpaceEmbedding _ _ _, fun ⟨b₁, v₁⟩ ⟨b₂, v₂⟩ h => by
        have hb : b₁ = b₂ := congrArg Prod.fst h
        subst hb
        exact Bundle.TotalSpace.ext rfl (Bundle.TotalSpace.mk.inj (congrArg Prod.snd h)).2⟩
    exact hemb.t2Space
  have : CompactSpace (SphereBundle (EuclideanSpace ℝ (Fin (r + 1))) (orientedStructure (r + 1) N).tautBundle) := by
    let Ssub : Set ((orientedStructure (r + 1) N).B × EuclideanSpace ℝ (Fin N)) :=
      fun p => ((orientedStructure (r + 1) N).map p.1).1 *ᵥ p.2.ofLp = p.2.ofLp ∧ ‖p.2‖ = 1
    let eS : SphereBundle (EuclideanSpace ℝ (Fin (r + 1))) (orientedStructure (r + 1) N).tautBundle ≃ₜ ↥Ssub :=
      { toFun := fun s => ⟨(s.1.1, s.1.2.1), s.1.2.2, s.2⟩
        invFun := fun p => ⟨Bundle.TotalSpace.mk' _ p.1.1 ⟨p.1.2, p.2.1⟩, p.2.2⟩
        left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
        continuous_toFun := (((FiberBundle.continuous_proj _ _).comp continuous_subtype_val).prodMk
          (continuous_snd.comp ((isInducing_tautEmbed (r + 1) N).continuous.comp
            ((Pullback.continuous_lift _ _ _).comp continuous_subtype_val)))).subtype_mk _
        continuous_invFun := continuous_induced_rng.mpr ((inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.mpr
          ((continuous_fst.comp continuous_subtype_val).prodMk ((isInducing_tautEmbed (r + 1) N).continuous_iff.mpr
            (((orientedStructure (r + 1) N).map.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
              (continuous_snd.comp continuous_subtype_val))))) }
    let Pset : Set ((orientedStructure (r + 1) N).B × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
      fun p => ((orientedStructure (r + 1) N).map p.1).1 *ᵥ p.2.1.ofLp = p.2.1.ofLp
    have hcl : IsClosed Pset :=
      isClosed_eq (continuous_pi fun i => by
        have hsum : Continuous (fun p : (orientedStructure (r + 1) N).B × ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) =>
            ∑ j : Fin N, ((orientedStructure (r + 1) N).map p.1).1 i j * p.2.1.ofLp j) :=
          continuous_finsetSum Finset.univ fun j _ =>
            (((continuous_apply j).comp ((continuous_apply i).comp
              (continuous_grassmannian_val.comp (orientedStructure (r + 1) N).map.continuous))).comp continuous_fst).mul
              ((EuclideanSpace.proj j).continuous.comp (continuous_subtype_val.comp continuous_snd))
        exact hsum)
        (continuous_pi fun i => (EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_snd))
    have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    have : CompactSpace ↥Pset := isCompact_iff_compactSpace.mp hcl.isCompact
    let eS2 : ↥Ssub ≃ₜ ↥Pset :=
      { toFun := fun p => ⟨(p.1.1, ⟨p.1.2, by rw [Metric.mem_sphere, dist_zero_right]; exact p.2.2⟩), p.2.1⟩
        invFun := fun p => ⟨(p.1.1, p.1.2.1), p.2, by rw [← dist_zero_right]; exact Metric.mem_sphere.mp p.1.2.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        continuous_toFun := by
          refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
            (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)) _
        continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _ }
    exact (eS.trans eS2).symm.compactSpace
  exact sphereBundle_intHomology_finite (B := (orientedStructure (r + 1) N).B)
    (d := (r + 1) * (N - (r + 1)) + 0) (r := r)
    (orientedStructure (r + 1) N).tautBundle (orientedStructure (r + 1) N).continuous_norm m

theorem mso_intHomology_finite {k N : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Module.Finite ℤ (IntTopHomology (Mθ (orientedStructure k N)) m) := by
  have hB : ∀ n, Module.Finite ℤ (IntTopHomology (orientedStructure k N).B n) :=
    orientedGr_intHomology_finite hk
  exact thomSpace_intHomology_finite (B := (orientedStructure k N).B) (orientedStructure k N).tautBundle
    (orientedStructure k N).continuous_norm hB (orientedSphereBundle_intHomology_finite hk) m

theorem orientedGr_intTensorRatToRat_bijective {k N : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Function.Bijective (intTensorRatToRat (topSSet (OrientedGrassmannian k N)) m) :=
  intTensorRatToRat_bijective _ m (orientedGr_intHomology_finite hk m) (Or.inr (orientedGr_intHomology_finite hk (m - 1)))

theorem mso_intTensorRatToRat_bijective {k N : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Function.Bijective (intTensorRatToRat (topSSet (Mθ (orientedStructure k N))) m) :=
  intTensorRatToRat_bijective _ m (mso_intHomology_finite hk m) (Or.inr (mso_intHomology_finite hk (m - 1)))

/-- Concrete non-vacuous sanity check: `ℚ ⊗_ℤ H^0(Gr̃_1(ℝ^3); ℤ) ≃ₗ[ℚ] H^0(Gr̃_1(ℝ^3); ℚ)`. -/
theorem orientedGrassmannianBundle_sanity :
    Function.Bijective (intTensorRatToRat (topSSet (OrientedGrassmannian 1 3)) 0) :=
  orientedGr_intTensorRatToRat_bijective le_rfl 0

end FiniteTypeHomology

end SymmetryPhysics.Topology.GeometricBordism.RationalTopology
