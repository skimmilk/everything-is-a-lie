/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.GrassmannianWuStiefel

/-!
# Orientation Determinant Line Bundle over Real Grassmannians

Constructs the rank-1 real orientation determinant line bundle `DetTautFiber k N → Gr_k(ℝ^N)`
whose unit sphere bundle is canonically homeomorphic to `OrientedGrassmannian k N`:

1. **`detBundleCore`, `DetTautFiber`:** `VectorBundleCore` over `Grassmannian k N` with Kato
   frame transition scalars `det(F₀(P)ᵀ F₁(P)) ∈ {±1}` and continuous Euclidean fiber norm
   `continuous_detTautFiber_norm`.
2. **`orientedGrHomeoDetSphere`:** for `1 ≤ k`, canonical homeomorphism
   `OrientedGrassmannian k N ≃ₜ SphereBundle (EuclideanSpace ℝ (Fin 1)) (DetTautFiber k N)`
   intertwining `sphereBundleProj 1 (DetTautFiber k N)` with `orientedGrProj k N`
   (`sphereBundleProj_orientedGrHomeo`).
-/

noncomputable section

open CategoryTheory Matrix Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.OrientedGrassmannianCohomology

open SymmetryPhysics.Topology.GeometricBordism.FlagCohomology
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Orientation Determinant Line Bundle `DetTautFiber k N → Gr_k(ℝ^N)` -/

private lemma exists_stiefel_of_grassmannian {k N : ℕ} (P : Grassmannian k N) :
    ∃ F : Stiefel k N, stiefelToGr F = P := by
  rcases exists_frame_of_grassmannian k N P with ⟨V, hVtV, hVVt⟩
  exact ⟨⟨V, hVtV⟩, Subtype.ext hVVt⟩

private def detBaseSet {k N : ℕ} (F₀ : Stiefel k N) : Set (Grassmannian k N) :=
  (fun P : Grassmannian k N => matToCLM P.1) ⁻¹' Metric.ball (matToCLM (stiefelToGr F₀).1) (katoDelta N)

private lemma isOpen_detBaseSet {k N : ℕ} (F₀ : Stiefel k N) : IsOpen (detBaseSet F₀) :=
  Metric.isOpen_ball.preimage ((continuous_matToCLM N).comp continuous_grassmannian_val)

private lemma mem_detBaseSet_iff {k N : ℕ} {F₀ : Stiefel k N} {P : Grassmannian k N} :
    P ∈ detBaseSet F₀ ↔ ‖matToCLM (stiefelToGr F₀).1 - matToCLM P.1‖ < katoDelta N := by
  simp only [detBaseSet, Set.mem_preimage, Metric.mem_ball, dist_eq_norm, norm_sub_rev]

private def detFrame {k N : ℕ} (F₀ : Stiefel k N) (P : Grassmannian k N) : Stiefel k N :=
  stiefelLeftMul (katoRot (stiefelToGr F₀) P) F₀

private lemma stiefelToGr_detFrame {k N : ℕ} {F₀ : Stiefel k N} {P : Grassmannian k N}
    (hP : P ∈ detBaseSet F₀) : stiefelToGr (detFrame F₀ P) = P := by
  rw [detFrame, stiefelToGr_leftMul, katoRot_smul (mem_detBaseSet_iff.mp hP)]

private lemma continuousOn_detFrame {k N : ℕ} (F₀ : Stiefel k N) :
    ContinuousOn (detFrame F₀) (detBaseSet F₀) := by
  have hk : ContinuousOn (fun P : Grassmannian k N => katoRot (stiefelToGr F₀) P) (detBaseSet F₀) :=
    (continuousOn_katoRot k N).comp (f := fun P => (stiefelToGr F₀, P))
      (continuousOn_const.prodMk continuousOn_id) (fun P hP => mem_detBaseSet_iff.mp hP)
  exact (continuous_stiefelLeftMul k N).comp_continuousOn (hk.prodMk continuousOn_const)

private lemma stiefel_trans_orth {k N : ℕ} {F G : Stiefel k N} (h : stiefelToGr F = stiefelToGr G) :
    F.1ᵀ * G.1 ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hP : F.1 * F.1ᵀ = G.1 * G.1ᵀ := congrArg Subtype.val h
  calc (F.1ᵀ * G.1)ᵀ * (F.1ᵀ * G.1) = G.1ᵀ * (F.1 * F.1ᵀ) * G.1 := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = G.1ᵀ * (G.1 * G.1ᵀ) * G.1 := by rw [hP]
    _ = (G.1ᵀ * G.1) * (G.1ᵀ * G.1) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [G.2, Matrix.one_mul]

private lemma stiefel_trans_det_sq {k N : ℕ} {F G : Stiefel k N} (h : stiefelToGr F = stiefelToGr G) :
    (F.1ᵀ * G.1).det ^ 2 = 1 := by
  have h1 := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp (stiefel_trans_orth h))
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h1; exact h1

private lemma stiefel_trans_mul {k N : ℕ} {F G H : Stiefel k N} (h2 : stiefelToGr G = stiefelToGr H) :
    (F.1ᵀ * G.1) * (G.1ᵀ * H.1) = F.1ᵀ * H.1 := by
  have hGH : G.1 * G.1ᵀ = H.1 * H.1ᵀ := congrArg Subtype.val h2
  calc (F.1ᵀ * G.1) * (G.1ᵀ * H.1) = F.1ᵀ * (G.1 * G.1ᵀ) * H.1 := by simp only [Matrix.mul_assoc]
    _ = F.1ᵀ * (H.1 * (H.1ᵀ * H.1)) := by rw [hGH]; simp only [Matrix.mul_assoc]
    _ = F.1ᵀ * H.1 := by rw [H.2, Matrix.mul_one]

private def detSign {k N : ℕ} (F₀ F₁ : Stiefel k N) (P : Grassmannian k N) : ℝ :=
  ((detFrame F₀ P).1ᵀ * (detFrame F₁ P).1).det

private lemma detSign_self {k N : ℕ} (F₀ : Stiefel k N) (P : Grassmannian k N) : detSign F₀ F₀ P = 1 := by
  simp only [detSign, (detFrame F₀ P).2, Matrix.det_one]

private lemma detSign_symm {k N : ℕ} (F₀ F₁ : Stiefel k N) (P : Grassmannian k N) :
    detSign F₀ F₁ P = detSign F₁ F₀ P := by
  rw [detSign, detSign, ← Matrix.det_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma detSign_sq {k N : ℕ} {F₀ F₁ : Stiefel k N} {P : Grassmannian k N}
    (h0 : P ∈ detBaseSet F₀) (h1 : P ∈ detBaseSet F₁) : detSign F₀ F₁ P ^ 2 = 1 :=
  stiefel_trans_det_sq ((stiefelToGr_detFrame h0).trans (stiefelToGr_detFrame h1).symm)

private lemma detSign_mul {k N : ℕ} {F₀ F₁ F₂ : Stiefel k N} {P : Grassmannian k N}
    (h1 : P ∈ detBaseSet F₁) (h2 : P ∈ detBaseSet F₂) :
    detSign F₀ F₁ P * detSign F₁ F₂ P = detSign F₀ F₂ P := by
  rw [detSign, detSign, detSign, ← Matrix.det_mul,
    stiefel_trans_mul ((stiefelToGr_detFrame h1).trans (stiefelToGr_detFrame h2).symm)]

private lemma continuousOn_detSign {k N : ℕ} (F₀ F₁ : Stiefel k N) :
    ContinuousOn (detSign F₀ F₁) (detBaseSet F₀ ∩ detBaseSet F₁) := by
  have h0 : ContinuousOn (fun P => (detFrame F₀ P).1ᵀ) (detBaseSet F₀ ∩ detBaseSet F₁) :=
    continuous_subtype_val.matrix_transpose.comp_continuousOn ((continuousOn_detFrame F₀).mono inter_subset_left)
  have h1 : ContinuousOn (fun P => (detFrame F₁ P).1) (detBaseSet F₀ ∩ detBaseSet F₁) :=
    continuous_subtype_val.comp_continuousOn ((continuousOn_detFrame F₁).mono inter_subset_right)
  exact continuous_id.matrix_det.comp_continuousOn
    ((continuous_fst.matrix_mul continuous_snd).comp_continuousOn (h0.prodMk h1))

/-- `VectorBundleCore` for the real orientation determinant line bundle over `Grassmannian k N`. -/
def detBundleCore (k N : ℕ) :
    VectorBundleCore ℝ (Grassmannian k N) (EuclideanSpace ℝ (Fin 1)) (Stiefel k N) where
  baseSet := detBaseSet
  isOpen_baseSet := isOpen_detBaseSet
  indexAt P := (exists_stiefel_of_grassmannian P).choose
  mem_baseSet_at P := by
    rw [mem_detBaseSet_iff, (exists_stiefel_of_grassmannian P).choose_spec, sub_self, norm_zero]
    exact katoDelta_pos N
  coordChange F₀ F₁ P := detSign F₀ F₁ P • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  coordChange_self F₀ P _ v := by simp [detSign_self]
  continuousOn_coordChange F₀ F₁ := (continuousOn_detSign F₀ F₁).smul continuousOn_const
  coordChange_comp F₀ F₁ F₂ P hP v := by
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    rw [mul_comm, detSign_mul hP.1.2 hP.2]

/-- Fiber family of the orientation determinant line bundle over `Grassmannian k N`. -/
abbrev DetTautFiber (k N : ℕ) : Grassmannian k N → Type := (detBundleCore k N).Fiber

instance instTopTotalDetTaut (k N : ℕ) :
    TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (DetTautFiber k N)) :=
  (detBundleCore k N).toTopologicalSpace

instance instFiberBundleDetTaut (k N : ℕ) :
    FiberBundle (EuclideanSpace ℝ (Fin 1)) (DetTautFiber k N) := (detBundleCore k N).fiberBundle

instance instVectorBundleDetTaut (k N : ℕ) :
    VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) (DetTautFiber k N) := (detBundleCore k N).vectorBundle

instance instNormedAddCommGroupDetTaut (k N : ℕ) (P : Grassmannian k N) :
    NormedAddCommGroup (DetTautFiber k N P) := inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 1)))

instance instNormedSpaceDetTaut (k N : ℕ) (P : Grassmannian k N) :
    NormedSpace ℝ (DetTautFiber k N P) := inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin 1)))

lemma continuous_detTautFiber_norm (k N : ℕ) :
    Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (DetTautFiber k N) => ‖p.2‖) := by
  rw [continuous_iff_continuousAt]; intro p
  let Z := detBundleCore k N; let F₀ := Z.indexAt p.1
  have hmem : p ∈ (Z.localTriv F₀).source := Z.mem_baseSet_at p.1
  have heq : (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (DetTautFiber k N) => ‖q.2‖) =ᶠ[nhds p]
      fun q => ‖((Z.localTriv F₀) q).2‖ := by
    refine Filter.eventually_of_mem ((Z.localTriv F₀).open_source.mem_nhds hmem) fun q hq => ?_
    change ‖(q.2 : EuclideanSpace ℝ (Fin 1))‖ = ‖detSign (Z.indexAt q.1) F₀ q.1 • (q.2 : EuclideanSpace ℝ (Fin 1))‖
    have hsq := detSign_sq (Z.mem_baseSet_at q.1) hq
    have habs : |detSign (Z.indexAt q.1) F₀ q.1| = 1 := by
      nlinarith [sq_abs (detSign (Z.indexAt q.1) F₀ q.1), abs_nonneg (detSign (Z.indexAt q.1) F₀ q.1)]
    rw [norm_smul, Real.norm_eq_abs, habs, one_mul]
  exact ((continuous_norm.comp continuous_snd).continuousAt.comp
    ((Z.localTriv F₀).continuousOn.continuousAt ((Z.localTriv F₀).open_source.mem_nhds hmem))).congr heq.symm

/-! ### 2. Homeomorphism `OrientedGrassmannian k N ≃ₜ SphereBundle (DetTautFiber k N)` -/

private def detE0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
private lemma norm_detE0 : ‖detE0‖ = 1 := by simp [detE0]

private lemma detSphere_ext {k N : ℕ} {x y : SphereBundle (EuclideanSpace ℝ (Fin 1)) (DetTautFiber k N)}
    (hb : x.1.1 = y.1.1) (hv : (x.1.2 : EuclideanSpace ℝ (Fin 1)) = (y.1.2 : EuclideanSpace ℝ (Fin 1))) : x = y := by
  rcases x with ⟨⟨P, u⟩, hu⟩; rcases y with ⟨⟨Q, v⟩, hv'⟩; dsimp only at hb hv; subst hb; subst hv; rfl

private def flipOrth {k : ℕ} : Matrix.orthogonalGroup (Fin k) ℝ :=
  ⟨Matrix.diagonal (fun i : Fin k => if i.1 = 0 then (-1 : ℝ) else 1), by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j; simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> norm_num⟩

private lemma det_flipOrth {k : ℕ} (hk : 1 ≤ k) : (flipOrth (k := k)).1.det = -1 := by
  rw [flipOrth, Matrix.det_diagonal]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hk⟩ : Fin k)), if_pos rfl,
    Finset.prod_eq_one fun i hi => if_neg fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h), mul_one]

instance instT2SpaceDetTotal (k N : ℕ) :
    T2Space (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (DetTautFiber k N)) := by
  let Z := detBundleCore k N
  refine ⟨fun x y hxy => ?_⟩
  by_cases hbase : x.1 = y.1
  · let F₀ := Z.indexAt x.1
    have hx : x ∈ (Z.localTriv F₀).source := Z.mem_baseSet_at x.1
    have hy : y ∈ (Z.localTriv F₀).source := by change y.1 ∈ detBaseSet F₀; rw [← hbase]; exact Z.mem_baseSet_at x.1
    have hne : (Z.localTriv F₀ x).2 ≠ (Z.localTriv F₀ y).2 := fun h => hxy <|
      (Z.localTriv F₀).injOn hx hy (Prod.ext (by change x.1 = y.1; exact hbase) h)
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hne
    exact ⟨(Z.localTriv F₀).source ∩ (Z.localTriv F₀) ⁻¹' (univ ×ˢ U),
      (Z.localTriv F₀).source ∩ (Z.localTriv F₀) ⁻¹' (univ ×ˢ V),
      (Z.localTriv F₀).continuousOn.isOpen_inter_preimage (Z.localTriv F₀).open_source (isOpen_univ.prod hUo),
      (Z.localTriv F₀).continuousOn.isOpen_inter_preimage (Z.localTriv F₀).open_source (isOpen_univ.prod hVo),
      ⟨hx, trivial, hxU⟩, ⟨hy, trivial, hyV⟩, Set.disjoint_left.mpr fun z hzU hzV => Set.disjoint_left.mp hUV hzU.2.2 hzV.2.2⟩
  · obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hbase
    exact ⟨Z.proj ⁻¹' U, Z.proj ⁻¹' V, hUo.preimage (FiberBundle.continuous_proj _ _),
      hVo.preimage (FiberBundle.continuous_proj _ _), hxU, hyV, hUV.preimage _⟩

private def stiefelToDetSphere (k N : ℕ) (F : Stiefel k N) :
    SphereBundle (EuclideanSpace ℝ (Fin 1)) (DetTautFiber k N) :=
  let Z := detBundleCore k N; let P := stiefelToGr F
  let s : ℝ := ((detFrame (Z.indexAt P) P).1ᵀ * F.1).det
  ⟨Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) P (s • detE0), by
    change ‖s • detE0‖ = 1
    have hsq : s ^ 2 = 1 := stiefel_trans_det_sq (stiefelToGr_detFrame (Z.mem_baseSet_at P))
    have habs : |s| = 1 := by nlinarith [sq_abs s, abs_nonneg s]
    rw [norm_smul, Real.norm_eq_abs, habs, one_mul, norm_detE0]⟩

private lemma stiefelToDetSphere_inv (k N : ℕ) (F₁ F₂ : Stiefel k N)
    (h : MulAction.orbitRel (Matrix.specialOrthogonalGroup (Fin k) ℝ) (Stiefel k N) F₁ F₂) :
    stiefelToDetSphere k N F₁ = stiefelToDetSphere k N F₂ := by
  rcases h with ⟨A, hA⟩; dsimp only at hA; subst hA
  have hgr : stiefelToGr (A • F₂) = stiefelToGr F₂ := stiefelToGr_smul ⟨A.1, A.2.1⟩ F₂
  refine detSphere_ext hgr ?_
  change (((detFrame ((detBundleCore k N).indexAt (stiefelToGr (A • F₂))) (stiefelToGr (A • F₂))).1ᵀ * (F₂.1 * A.1ᵀ)).det • detE0) =
    (((detFrame ((detBundleCore k N).indexAt (stiefelToGr F₂)) (stiefelToGr F₂)).1ᵀ * F₂.1).det • detE0)
  have hdetA : A.1.det = 1 := A.2.2
  rw [hgr, ← Matrix.mul_assoc, Matrix.det_mul, Matrix.det_transpose, hdetA, mul_one]

private def orientedGrToDetSphere (k N : ℕ) :
    OrientedGrassmannian k N → SphereBundle (EuclideanSpace ℝ (Fin 1)) (DetTautFiber k N) :=
  Quotient.lift (stiefelToDetSphere k N) (stiefelToDetSphere_inv k N)

private lemma continuous_orientedGrToDetSphere (k N : ℕ) :
    Continuous (orientedGrToDetSphere k N) := by
  let Z := detBundleCore k N
  have hval_cont : Continuous (fun F : Stiefel k N => (stiefelToDetSphere k N F).1) := by
    rw [continuous_iff_continuousAt]; intro F
    have hF_mem : stiefelToGr F ∈ detBaseSet F := by rw [mem_detBaseSet_iff, sub_self, norm_zero]; exact katoDelta_pos N
    have hU : stiefelToGr ⁻¹' detBaseSet F ∈ nhds F := ((isOpen_detBaseSet F).preimage (continuous_stiefelToGr k N)).mem_nhds hF_mem
    have htriv : ContinuousAt (fun F' : Stiefel k N => (Z.localTriv F) (stiefelToDetSphere k N F').1) F := by
      have heq : (fun F' : Stiefel k N => (Z.localTriv F) (stiefelToDetSphere k N F').1) =ᶠ[nhds F]
          fun F' => (stiefelToGr F', ((detFrame F (stiefelToGr F')).1ᵀ * F'.1).det • detE0) := by
        refine Filter.eventually_of_mem hU fun F' _ => ?_
        have hF'0 : stiefelToGr F' ∈ detBaseSet (Z.indexAt (stiefelToGr F')) := Z.mem_baseSet_at _
        change (stiefelToGr F', detSign (Z.indexAt (stiefelToGr F')) F (stiefelToGr F') •
          (((detFrame (Z.indexAt (stiefelToGr F')) (stiefelToGr F')).1ᵀ * F'.1).det • detE0)) = _
        rw [smul_smul, detSign_symm, detSign, ← Matrix.det_mul, stiefel_trans_mul (stiefelToGr_detFrame hF'0)]
      have hdf : ContinuousAt (fun F' : Stiefel k N => (detFrame F (stiefelToGr F')).1ᵀ) F :=
        continuous_subtype_val.matrix_transpose.continuousAt.comp
          (((continuousOn_detFrame F).continuousAt ((isOpen_detBaseSet F).mem_nhds hF_mem)).comp
            (continuous_stiefelToGr k N).continuousAt)
      exact ((continuous_stiefelToGr k N).continuousAt.prodMk
        ((continuous_id.matrix_det.continuousAt.comp
          ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp
            (hdf.prodMk continuous_subtype_val.continuousAt))).smul continuousAt_const)).congr heq.symm
    have hmem_tgt : (Z.localTriv F) (stiefelToDetSphere k N F).1 ∈ (Z.localTriv F).target := (Z.localTriv F).map_source hF_mem
    have hsymm_c : ContinuousAt (Z.localTriv F).toOpenPartialHomeomorph.symm ((Z.localTriv F) (stiefelToDetSphere k N F).1) :=
      (Z.localTriv F).toOpenPartialHomeomorph.continuousOn_symm.continuousAt ((Z.localTriv F).open_target.mem_nhds hmem_tgt)
    exact (ContinuousAt.comp (g := (Z.localTriv F).toOpenPartialHomeomorph.symm)
      (f := fun F' : Stiefel k N => (Z.localTriv F) (stiefelToDetSphere k N F').1) hsymm_c htriv).congr
      (Filter.eventually_of_mem hU fun F' hF' => (Z.localTriv F).toOpenPartialHomeomorph.left_inv hF')
  exact Continuous.quotient_lift (hval_cont.subtype_mk _) (stiefelToDetSphere_inv k N)

private lemma bijective_orientedGrToDetSphere {k N : ℕ} (hk : 1 ≤ k) :
    Function.Bijective (orientedGrToDetSphere k N) := by
  let Z := detBundleCore k N
  constructor
  · intro q₁ q₂; refine Quotient.inductionOn₂' q₁ q₂ fun F₁ F₂ h => ?_
    have hgr : stiefelToGr F₁ = stiefelToGr F₂ := congrArg (fun x => x.1.1) h
    have hfib : (((detFrame (Z.indexAt (stiefelToGr F₁)) (stiefelToGr F₁)).1ᵀ * F₁.1).det • detE0) =
        (((detFrame (Z.indexAt (stiefelToGr F₁)) (stiefelToGr F₁)).1ᵀ * F₂.1).det • detE0) := by
      have h1 : ∀ {P₁ P₂ : Grassmannian k N} (hP : P₁ = P₂) {v₁ : DetTautFiber k N P₁} {v₂ : DetTautFiber k N P₂},
          Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) P₁ v₁ = Bundle.TotalSpace.mk' _ P₂ v₂ →
          (v₁ : EuclideanSpace ℝ (Fin 1)) = (v₂ : EuclideanSpace ℝ (Fin 1)) := by
        rintro _ _ rfl _ _ he; exact eq_of_heq (Bundle.TotalSpace.mk.inj he).2
      have h2 := h1 hgr (congrArg Subtype.val h); simp only [hgr] at h2 ⊢; exact h2
    have hdet_eq : ((detFrame (Z.indexAt (stiefelToGr F₁)) (stiefelToGr F₁)).1ᵀ * F₁.1).det =
        ((detFrame (Z.indexAt (stiefelToGr F₁)) (stiefelToGr F₁)).1ᵀ * F₂.1).det := by
      simpa [detE0] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hfib
    let M := F₁.1ᵀ * F₂.1
    have hM_det : M.det = 1 := by
      let G₀ := detFrame (Z.indexAt (stiefelToGr F₁)) (stiefelToGr F₁)
      have hG₀ : stiefelToGr G₀ = stiefelToGr F₁ := stiefelToGr_detFrame (Z.mem_baseSet_at _)
      have hm1 : (F₁.1ᵀ * G₀.1) * (G₀.1ᵀ * F₂.1) = M := stiefel_trans_mul (hG₀.trans hgr)
      rw [← hm1, Matrix.det_mul, ← hdet_eq, show (F₁.1ᵀ * G₀.1).det = (G₀.1ᵀ * F₁.1).det by
        rw [← Matrix.det_transpose, Matrix.transpose_mul, Matrix.transpose_transpose], ← sq]
      exact stiefel_trans_det_sq hG₀
    refine Quotient.sound ⟨⟨M, stiefel_trans_orth hgr, hM_det⟩, Subtype.ext ?_⟩
    change F₂.1 * (F₁.1ᵀ * F₂.1)ᵀ = F₁.1
    have hP : F₂.1 * F₂.1ᵀ = F₁.1 * F₁.1ᵀ := (congrArg Subtype.val hgr).symm
    calc F₂.1 * (F₁.1ᵀ * F₂.1)ᵀ = (F₂.1 * F₂.1ᵀ) * F₁.1 := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = F₁.1 * (F₁.1ᵀ * F₁.1) := by rw [hP, Matrix.mul_assoc]
      _ = F₁.1 := by rw [F₁.2, Matrix.mul_one]
  · intro s; let P := s.1.1; let G := detFrame (Z.indexAt P) P; let v : EuclideanSpace ℝ (Fin 1) := s.1.2
    have hG : stiefelToGr G = P := stiefelToGr_detFrame (Z.mem_baseSet_at P)
    have hv_sq : (v 0) ^ 2 = 1 := by
      have h : ‖v‖ ^ 2 = 1 := by have h0 := congrArg (· ^ 2) s.2; change ‖v‖ ^ 2 = 1 ^ 2 at h0; rwa [one_pow] at h0
      rw [EuclideanSpace.norm_sq_eq] at h; simpa using h
    have hv_eq : v = (v 0) • detE0 := by ext i; fin_cases i; simp [detE0]
    rcases sq_eq_one_iff.mp hv_sq with hpos | hneg
    · refine ⟨Quotient.mk _ G, detSphere_ext hG ?_⟩
      change (((detFrame (Z.indexAt (stiefelToGr G)) (stiefelToGr G)).1ᵀ * G.1).det • detE0) = v
      rw [hG, G.2, Matrix.det_one, hv_eq, hpos]
    · let G' := flipOrth (k := k) • G
      have hG' : stiefelToGr G' = P := (stiefelToGr_smul flipOrth G).trans hG
      refine ⟨Quotient.mk _ G', detSphere_ext hG' ?_⟩
      change (((detFrame (Z.indexAt (stiefelToGr G')) (stiefelToGr G')).1ᵀ * (G.1 * (flipOrth (k := k)).1ᵀ)).det • detE0) = v
      rw [hG', ← Matrix.mul_assoc, G.2, Matrix.one_mul, Matrix.det_transpose, det_flipOrth hk, hv_eq, hneg]

/-- Canonical homeomorphism `Gr̃_k(ℝ^N) ≃ₜ S(DetTautFiber k N)` over `Gr_k(ℝ^N)` (`1 ≤ k`). -/
def orientedGrHomeoDetSphere {k N : ℕ} (hk : 1 ≤ k) :
    OrientedGrassmannian k N ≃ₜ SphereBundle (EuclideanSpace ℝ (Fin 1)) (DetTautFiber k N) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (orientedGrToDetSphere k N) (bijective_orientedGrToDetSphere hk))
    (continuous_orientedGrToDetSphere k N)

lemma sphereBundleProj_orientedGrHomeo {k N : ℕ} (hk : 1 ≤ k) (q : OrientedGrassmannian k N) :
    sphereBundleProj 1 (DetTautFiber k N) (orientedGrHomeoDetSphere hk q) = orientedGrProj k N q :=
  Quotient.inductionOn' q fun _ => rfl

/-- Concrete non-vacuous sanity check: `Gr̃_1(ℝ^3) ≃ₜ S(DetTautFiber 1 3)` over `Gr_1(ℝ^3)`. -/
theorem detTautLineBundle_sanity :
    ∀ q : OrientedGrassmannian 1 3,
      sphereBundleProj 1 (DetTautFiber 1 3) (orientedGrHomeoDetSphere le_rfl q) = orientedGrProj 1 3 q :=
  sphereBundleProj_orientedGrHomeo le_rfl

end SymmetryPhysics.Topology.GeometricBordism.OrientedGrassmannianCohomology
