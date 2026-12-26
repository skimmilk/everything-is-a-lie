/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.NormalSOOrientation
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismSlab
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.BoundaryManifoldLefschetzDuality

/-!
# Ambient Interior Orientation and Collar Charts of `ThetaBordism.Slab`

Equips the open interior of a collared `SO`-bordism `B : ThetaBordism hN1 s t` with its canonical
integral manifold orientation and evaluates its local homology generator in a collar chart:

1. `bordismBdyHomeo`: `s.M ⊕ t.M ≃ₜ ∂(B.Slab)`.
2. `bordismInteriorHomeo`: `∂(B.Slab)ᶜ ≃ₜ {u : B.U | 0 < τ u < B.L}`.
3. `bordismAmbientOrientation` and `bordismIntOrientation`: integral orientations on `B.U` and on
   `∂(B.Slab)ᶜ`.
4. `collarChart`, `collarChart_mem_maximalAtlas`, and `bordismAmbientOrientation_collarChart_localGen`:
   computes the sign of `bordismAmbientOrientation B` in a product collar chart.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix CategoryTheory Opposite
open scoped Classical ContDiff RealInnerProductSpace BigOperators
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta

namespace SymmetryPhysics.Topology.GeometricBordism

/-- Coordinate reindexing isometry `ℝ^{d+k+1} ≃ₗᵢ[ℝ] ℝ^{(d+1)+k}`. -/
def bordismEmbedEquiv (d k : ℕ) :
    EuclideanSpace ℝ (Fin (d + k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((d + 1) + k)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega))

@[simp] lemma bordismEmbedEquiv_apply (d k : ℕ) (v : EuclideanSpace ℝ (Fin (d + k + 1)))
    (i : Fin ((d + 1) + k)) :
    bordismEmbedEquiv d k v i = v ⟨i.1, by omega⟩ := rfl

/-- Determinant change when inserting a unit normal-height direction after `d` tangent vectors. -/
lemma det_frameMatrix_snoc {d k : ℕ}
    (T : Fin d → EuclideanSpace ℝ (Fin (d + k))) (N : Fin k → EuclideanSpace ℝ (Fin (d + k))) :
    let T' : Fin (d + 1) → EuclideanSpace ℝ (Fin ((d + 1) + k)) :=
      Fin.snoc (fun a => bordismEmbedEquiv d k (snocVec (d + k) (T a, 0)))
        (bordismEmbedEquiv d k (snocVec (d + k) (0, 1)))
    let N' : Fin k → EuclideanSpace ℝ (Fin ((d + 1) + k)) :=
      fun b => bordismEmbedEquiv d k (snocVec (d + k) (N b, 0))
    (frameMatrix T' N').det = (-1 : ℝ) ^ k * (frameMatrix T N).det := by
  intro T' N'
  let eq1 : Fin ((d + 1) + k) ≃ Fin ((d + k) + 1) := finCongr (by omega)
  let M : Matrix (Fin ((d + k) + 1)) (Fin ((d + k) + 1)) ℝ := Matrix.reindex eq1 eq1 (frameMatrix T' N')
  have hdetM : M.det = (frameMatrix T' N').det := Matrix.det_reindex_self eq1 _
  rw [← hdetM, Matrix.det_succ_row M (Fin.last (d + k))]
  let j0 : Fin ((d + k) + 1) := ⟨d, by omega⟩
  have hlast : ∀ j : Fin ((d + k) + 1), M (Fin.last (d + k)) j = if j = j0 then 1 else 0 := fun j => by
    change (frameMatrix T' N') (eq1.symm (Fin.last (d + k))) (eq1.symm j) = _
    unfold frameMatrix
    by_cases hj : j.1 < d
    · have hne : j ≠ j0 := fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega
      rw [if_neg hne]
      have hc : eq1.symm j = Fin.castAdd k ⟨j.1, by omega⟩ := Fin.ext rfl
      rw [hc, Fin.addCases_left, show (⟨j.1, by omega⟩ : Fin (d + 1)) = (⟨j.1, hj⟩ : Fin d).castSucc from Fin.ext rfl]
      change (T' (⟨j.1, hj⟩ : Fin d).castSucc) (eq1.symm (Fin.last (d + k))) = 0
      rw [show T' (⟨j.1, hj⟩ : Fin d).castSucc = bordismEmbedEquiv d k (snocVec (d + k) (T ⟨j.1, hj⟩, 0)) from Fin.snoc_castSucc _ _ _,
        bordismEmbedEquiv_apply]
      exact snocVec_last (T ⟨j.1, hj⟩) 0
    · by_cases hjeq : j.1 = d
      · have hEq : j = j0 := Fin.ext hjeq; rw [if_pos hEq]
        have hc : eq1.symm j = Fin.castAdd k (Fin.last d) := Fin.ext hjeq
        rw [hc, Fin.addCases_left]
        change (T' (Fin.last d)) (eq1.symm (Fin.last (d + k))) = 1
        rw [show T' (Fin.last d) = bordismEmbedEquiv d k (snocVec (d + k) (0, 1)) from Fin.snoc_last _ _,
          bordismEmbedEquiv_apply]
        exact snocVec_last 0 1
      · have hne : j ≠ j0 := fun h => hjeq (congrArg Fin.val h)
        rw [if_neg hne]
        have hc : eq1.symm j = Fin.natAdd (d + 1) ⟨j.1 - (d + 1), by omega⟩ := Fin.ext (by change j.1 = d + 1 + (j.1 - (d + 1)); omega)
        rw [hc, Fin.addCases_right]
        change (N' ⟨j.1 - (d + 1), by omega⟩) (eq1.symm (Fin.last (d + k))) = 0
        rw [bordismEmbedEquiv_apply]
        exact snocVec_last (N _) 0
  rw [Finset.sum_eq_single j0 (fun j _ hne => by rw [hlast j, if_neg hne, mul_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [hlast j0, if_pos rfl, mul_one]
  have hpow : (-1 : ℝ) ^ ((Fin.last (d + k) : Fin ((d + k) + 1)).1 + j0.1) = (-1 : ℝ) ^ k := by
    change (-1 : ℝ) ^ ((d + k) + d) = (-1 : ℝ) ^ k
    rw [show d + k + d = 2 * d + k by omega, pow_add, pow_mul]; norm_num
  have hsub : M.submatrix (Fin.last (d + k)).succAbove j0.succAbove = frameMatrix T N := by
    ext r c
    change (frameMatrix T' N') (eq1.symm ((Fin.last (d + k)).succAbove r)) (eq1.symm (j0.succAbove c)) = frameMatrix T N r c
    have hr : eq1.symm ((Fin.last (d + k)).succAbove r) = ⟨r.1, by omega⟩ := Fin.ext (by simp [eq1, Fin.succAbove_last])
    rw [hr]; unfold frameMatrix
    by_cases hc : c.1 < d
    · have hc1 : j0.succAbove c = ⟨c.1, by omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (show c.castSucc < j0 from hc)]; rfl
      have hc2 : eq1.symm (j0.succAbove c) = Fin.castAdd k (⟨c.1, hc⟩ : Fin d).castSucc := Fin.ext (by simp [hc1, eq1])
      have hc3 : c = Fin.castAdd k ⟨c.1, hc⟩ := Fin.ext rfl
      rw [hc2, Fin.addCases_left]; conv_rhs => rw [hc3]; rw [Fin.addCases_left]
      change (T' (⟨c.1, hc⟩ : Fin d).castSucc) ⟨r.1, by omega⟩ = T ⟨c.1, hc⟩ r
      rw [show T' (⟨c.1, hc⟩ : Fin d).castSucc = bordismEmbedEquiv d k (snocVec (d + k) (T ⟨c.1, hc⟩, 0)) from Fin.snoc_castSucc _ _ _,
        bordismEmbedEquiv_apply]
      exact snocVec_castSucc (T ⟨c.1, hc⟩) 0 r
    · have hc1 : j0.succAbove c = ⟨c.1 + 1, by omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc _ _ (show j0 ≤ c.castSucc from not_lt.mp hc)]; rfl
      have hc2 : eq1.symm (j0.succAbove c) = Fin.natAdd (d + 1) ⟨c.1 - d, by omega⟩ :=
        Fin.ext (by simp only [hc1, eq1, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega)
      have hc3 : c = Fin.natAdd d ⟨c.1 - d, by omega⟩ := Fin.ext (by simp only [Fin.val_natAdd]; omega)
      rw [hc2, Fin.addCases_right]; conv_rhs => rw [hc3]; rw [Fin.addCases_right]
      change (N' ⟨c.1 - d, by omega⟩) ⟨r.1, by omega⟩ = N ⟨c.1 - d, by omega⟩ r
      rw [bordismEmbedEquiv_apply]
      exact snocVec_castSucc (N ⟨c.1 - d, by omega⟩) 0 r
  rw [hpow, hsub]

section BordismOrientation

variable {d k N : ℕ} {hN : d + k ≤ N} {hN1 : d + k + 1 ≤ N} {X : Type*} [TopologicalSpace X]
  {s t : ThetaSingularManifold d k N hN (orientedStructure k N) X}

private lemma hinfty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by decide

/-- Canonical homeomorphism `s.M ⊕ t.M ≃ₜ ∂(B.Slab)` combining the left and right boundary embeddings. -/
def bordismBdyHomeo (B : ThetaBordism hN1 s t) :
    s.M ⊕ t.M ≃ₜ ↥(((𝓡 d).prod (𝓡∂ 1)).boundary B.Slab) := by
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary B.Slab
  let cL := ThetaBordism.Slab.slabLeftCollar B
  let cR := ThetaBordism.Slab.slabRightCollar B
  have hL_mem : ∀ x : s.M, cL.bdy x ∈ bdy := fun x => cL.bdy_mem_boundary hinfty_ne_zero x
  have hR_mem : ∀ y : t.M, cR.bdy y ∈ bdy := fun y => cR.bdy_mem_boundary hinfty_ne_zero y
  let f : s.M ⊕ t.M → ↥bdy := Sum.elim (fun x => ⟨cL.bdy x, hL_mem x⟩) (fun y => ⟨cR.bdy y, hR_mem y⟩)
  have hf_cont : Continuous f :=
    (cL.continuous_bdy.subtype_mk hL_mem).sumElim (cR.continuous_bdy.subtype_mk hR_mem)
  have hf_inj : Injective f := by
    rintro (x₁ | y₁) (x₂ | y₂) h
    · have hval : cL.bdy x₁ = cL.bdy x₂ := congrArg (fun p : ↥bdy => p.1) h
      have hdiff : cL.toDiffeomorph ⟨(x₁, 0), by change (0 : ℝ) < 1; norm_num⟩ =
          cL.toDiffeomorph ⟨(x₂, 0), by change (0 : ℝ) < 1; norm_num⟩ := Subtype.ext hval
      exact congrArg Sum.inl (congrArg (fun p => p.1.1) (cL.toDiffeomorph.injective hdiff))
    · exfalso
      have hval : cL.bdy x₁ = cR.bdy y₂ := congrArg (fun p : ↥bdy => p.1) h
      exact Set.disjoint_left.mp B.toSmoothBordism.disjoint_collars
        (cL.bdy_mem_target x₁) (hval ▸ cR.bdy_mem_target y₂)
    · exfalso
      have hval : cR.bdy y₁ = cL.bdy x₂ := congrArg (fun p : ↥bdy => p.1) h
      exact Set.disjoint_left.mp B.toSmoothBordism.disjoint_collars
        (hval.symm ▸ cL.bdy_mem_target x₂) (cR.bdy_mem_target y₁)
    · have hval : cR.bdy y₁ = cR.bdy y₂ := congrArg (fun p : ↥bdy => p.1) h
      have hdiff : cR.toDiffeomorph ⟨(y₁, 0), by change (0 : ℝ) < 1; norm_num⟩ =
          cR.toDiffeomorph ⟨(y₂, 0), by change (0 : ℝ) < 1; norm_num⟩ := Subtype.ext hval
      exact congrArg Sum.inr (congrArg (fun p => p.1.1) (cR.toDiffeomorph.injective hdiff))
  have hf_surj : Surjective f := fun ⟨z, hz⟩ => by
    change z ∈ ((𝓡 d).prod (𝓡∂ 1)).boundary B.Slab at hz
    rw [ThetaBordism.Slab.boundary_slab B] at hz
    rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr y, rfl⟩
  haveI : CompactSpace (s.M ⊕ t.M) := inferInstance
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩) hf_cont

/-- Open subset `{u : B.U | 0 < τ u < B.L}` of `B.U`. -/
def bordismInteriorSet (B : ThetaBordism hN1 s t) : Set B.U :=
  {u : B.U | 0 < B.E u (Fin.last (d + k)) ∧ B.E u (Fin.last (d + k)) < B.L}

lemma isOpen_bordismInteriorSet (B : ThetaBordism hN1 s t) : IsOpen (bordismInteriorSet B) :=
  (isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (d + k))).continuous.comp B.E_smooth.continuous)).inter
    (isOpen_lt ((EuclideanSpace.proj (Fin.last (d + k))).continuous.comp B.E_smooth.continuous) continuous_const)

/-- Canonical homeomorphism `∂(B.Slab)ᶜ ≃ₜ {u : B.U | 0 < τ u < B.L}`. -/
def bordismInteriorHomeo (B : ThetaBordism hN1 s t) :
    ↥((((𝓡 d).prod (𝓡∂ 1)).boundary B.Slab)ᶜ : Set B.Slab) ≃ₜ ↥(bordismInteriorSet B) := by
  have hmem : ∀ z : B.Slab, z ∈ (((𝓡 d).prod (𝓡∂ 1)).boundary B.Slab)ᶜ ↔ z.1 ∈ bordismInteriorSet B := fun z => by
    change z ∉ ((𝓡 d).prod (𝓡∂ 1)).boundary B.Slab ↔ 0 < B.E z.1 (Fin.last (d + k)) ∧ B.E z.1 (Fin.last (d + k)) < B.L
    rw [ThetaBordism.Slab.boundary_slab B]; constructor
    · intro hnot
      refine ⟨lt_of_le_of_ne z.2.1 fun h0 => hnot (Or.inl ?_), lt_of_le_of_ne z.2.2 fun hL => hnot (Or.inr ?_)⟩
      · have hzL : B.E z.1 (Fin.last (d + k)) < B.δ := by rw [← h0]; exact B.δ_pos
        refine ⟨(B.leftCollar.symm ⟨z.1, hzL⟩).1, Subtype.ext ?_⟩
        rw [ThetaBordism.Slab.slabLeftCollar_bdy_val]
        have hs : (B.leftCollar.symm ⟨z.1, hzL⟩).2.1 = 0 := by
          have hE := B.leftCollar_E (B.leftCollar.symm ⟨z.1, hzL⟩).1 (B.leftCollar.symm ⟨z.1, hzL⟩).2
          have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + k + 1)) => v (Fin.last (d + k))) hE
          have hap : (B.leftCollar (B.leftCollar.symm ⟨z.1, hzL⟩)).1 = z.1 :=
            congrArg Subtype.val (B.leftCollar.apply_symm_apply ⟨z.1, hzL⟩)
          rw [hap, snocVec_last] at h1; exact h1.symm.trans h0.symm
        have hp : ((B.leftCollar.symm ⟨z.1, hzL⟩).1, (⟨0, by linarith [B.δ_pos], B.δ_pos⟩ : (⟨Set.Ioo (-B.δ) B.δ, isOpen_Ioo⟩ : Opens ℝ))) =
            B.leftCollar.symm ⟨z.1, hzL⟩ := Prod.ext rfl (Subtype.ext hs.symm)
        rw [hp]; exact congrArg Subtype.val (B.leftCollar.apply_symm_apply ⟨z.1, hzL⟩)
      · have hzR : B.L - B.δ < B.E z.1 (Fin.last (d + k)) := by rw [hL]; linarith [B.δ_pos]
        refine ⟨(B.rightCollar.symm ⟨z.1, hzR⟩).1, Subtype.ext ?_⟩
        rw [ThetaBordism.Slab.slabRightCollar_bdy_val]
        have hs : (B.rightCollar.symm ⟨z.1, hzR⟩).2.1 = B.L := by
          have hE := B.rightCollar_E (B.rightCollar.symm ⟨z.1, hzR⟩).1 (B.rightCollar.symm ⟨z.1, hzR⟩).2
          have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + k + 1)) => v (Fin.last (d + k))) hE
          have hap : (B.rightCollar (B.rightCollar.symm ⟨z.1, hzR⟩)).1 = z.1 :=
            congrArg Subtype.val (B.rightCollar.apply_symm_apply ⟨z.1, hzR⟩)
          rw [hap, snocVec_last] at h1; exact h1.symm.trans hL
        have hp : ((B.rightCollar.symm ⟨z.1, hzR⟩).1, (⟨B.L, by linarith [B.δ_pos], by linarith [B.δ_pos]⟩ : (⟨Set.Ioo (B.L - B.δ) (B.L + B.δ), isOpen_Ioo⟩ : Opens ℝ))) =
            B.rightCollar.symm ⟨z.1, hzR⟩ := Prod.ext rfl (Subtype.ext hs.symm)
        rw [hp]; exact congrArg Subtype.val (B.rightCollar.apply_symm_apply ⟨z.1, hzR⟩)
    · rintro ⟨h0, hL⟩ (⟨x, hx⟩ | ⟨y, hy⟩)
      · have hval : z.1 = (B.leftCollar (x, ⟨0, by linarith [B.δ_pos], B.δ_pos⟩)).1 :=
          (congrArg Subtype.val hx).symm.trans (ThetaBordism.Slab.slabLeftCollar_bdy_val B x)
        rw [hval, B.leftCollar_E, snocVec_last] at h0; exact lt_irrefl 0 h0
      · have hval : z.1 = (B.rightCollar (y, ⟨B.L, by linarith [B.δ_pos], by linarith [B.δ_pos]⟩)).1 :=
          (congrArg Subtype.val hy).symm.trans (ThetaBordism.Slab.slabRightCollar_bdy_val B y)
        rw [hval, B.rightCollar_E, snocVec_last] at hL; exact lt_irrefl B.L hL
  exact
    { toFun := fun z => ⟨z.1.1, (hmem z.1).mp z.2⟩
      invFun := fun u => ⟨⟨u.1, u.2.1.le, u.2.2.le⟩, (hmem ⟨u.1, u.2.1.le, u.2.2.le⟩).mpr u.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

/-- Reindexed bordism embedding `B.U → ℝ^{(d+1)+k}`. -/
def bordismEmbedE (B : ThetaBordism hN1 s t) : B.U → EuclideanSpace ℝ (Fin ((d + 1) + k)) :=
  fun u => bordismEmbedEquiv d k (B.E u)

lemma bordismEmbedE_smooth (B : ThetaBordism hN1 s t) :
    ContMDiff (𝓡 (d + 1)) (𝓡 ((d + 1) + k)) ∞ (bordismEmbedE B) :=
  (bordismEmbedEquiv d k).toContinuousLinearEquiv.contDiff.contMDiff.comp B.E_smooth

lemma bordismEmbedE_mfderiv (B : ThetaBordism hN1 s t) (z : B.U) (v : TangentSpace (𝓡 (d + 1)) z) :
    (mfderiv (𝓡 (d + 1)) (𝓡 ((d + 1) + k)) (bordismEmbedE B) z v : EuclideanSpace ℝ (Fin ((d + 1) + k))) =
      bordismEmbedEquiv d k (mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) B.E z v) := by
  let L := (bordismEmbedEquiv d k).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : MDifferentiableAt (𝓡 (d + k + 1)) (𝓡 ((d + 1) + k)) L (B.E z) :=
    (L.contDiff (n := ∞)).contMDiff.mdifferentiable hinfty_ne_zero (B.E z)
  have hE : MDifferentiableAt (𝓡 (d + 1)) (𝓡 (d + k + 1)) B.E z :=
    (B.E_smooth z).mdifferentiableAt hinfty_ne_zero
  have hcomp : mfderiv (𝓡 (d + 1)) (𝓡 ((d + 1) + k)) (L ∘ B.E) z =
      (mfderiv (𝓡 (d + k + 1)) (𝓡 ((d + 1) + k)) L (B.E z)).comp (mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) B.E z) :=
    mfderiv_comp z hL hE
  have hLmf : mfderiv (𝓡 (d + k + 1)) (𝓡 ((d + 1) + k)) L (B.E z) = L := by
    rw [mfderiv_eq_fderiv]; exact L.fderiv
  exact (DFunLike.congr_fun hcomp v).trans (by rw [hLmf]; rfl)

lemma bordismEmbedE_imm (B : ThetaBordism hN1 s t) (z : B.U) :
    Injective (mfderiv (𝓡 (d + 1)) (𝓡 ((d + 1) + k)) (bordismEmbedE B) z) := fun v₁ v₂ h =>
  B.E_imm z ((bordismEmbedEquiv d k).injective ((bordismEmbedE_mfderiv B z v₁).symm.trans (h.trans (bordismEmbedE_mfderiv B z v₂))))

lemma bordismEmbedEquiv_normalGaussMap (B : ThetaBordism hN1 s t) :
    normalGaussMap (d + 1) (bordismEmbedE B) (bordismEmbedE_imm B) (by omega) =
      bordismNormalGaussMap d B.E B.E_imm hN1 := by
  funext z; apply Subtype.ext; ext a b
  have hconj : ∀ w, normalProj (d + 1) (bordismEmbedE B) z (bordismEmbedEquiv d k w) =
      bordismEmbedEquiv d k (normalProj (d + 1) B.E z w) := fun w => by
    have hmem : bordismEmbedEquiv d k (normalProj (d + 1) B.E z w) ∈ normalSubspace (d + 1) (bordismEmbedE B) z := by
      rintro u ⟨v, hu⟩
      let tv : EuclideanSpace ℝ (Fin (d + k + 1)) := mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) B.E z v
      have hu' : u = bordismEmbedEquiv d k tv := hu.symm.trans (bordismEmbedE_mfderiv B z v)
      rw [hu', (bordismEmbedEquiv d k).inner_map_map]
      have htv : tv ∈ tangentSubspace (d + 1) B.E z := ⟨v, rfl⟩
      exact Submodule.inner_right_of_mem_orthogonal htv (normalProj_mem B.E z w)
    have horth : bordismEmbedEquiv d k (w - normalProj (d + 1) B.E z w) ∈ (normalSubspace (d + 1) (bordismEmbedE B) z)ᗮ := by
      have htan : w - normalProj (d + 1) B.E z w ∈ tangentSubspace (d + 1) B.E z := by
        have hsp := (tangentSubspace (d + 1) B.E z).starProjection_add_starProjection_orthogonal w
        change w - (tangentSubspace (d + 1) B.E z)ᗮ.starProjection w ∈ _; rw [sub_eq_of_eq_add hsp.symm]; exact Submodule.starProjection_apply_mem _ w
      rcases htan with ⟨v, hv⟩; intro u hu
      have hmemT : bordismEmbedEquiv d k (w - normalProj (d + 1) B.E z w) ∈ tangentSubspace (d + 1) (bordismEmbedE B) z :=
        ⟨v, (bordismEmbedE_mfderiv B z v).trans (congrArg (bordismEmbedEquiv d k) hv)⟩
      exact Submodule.inner_left_of_mem_orthogonal hmemT hu
    have hd : bordismEmbedEquiv d k w = bordismEmbedEquiv d k (normalProj (d + 1) B.E z w) +
        bordismEmbedEquiv d k (w - normalProj (d + 1) B.E z w) := by rw [← map_add, add_sub_cancel]
    conv_lhs => rw [hd]; rw [map_add, normalProj_eq_self hmem]
    have h0 : normalProj (d + 1) (bordismEmbedE B) z (bordismEmbedEquiv d k (w - normalProj (d + 1) B.E z w)) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp; rw [normalProj, Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
      exact Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _) horth
    rw [h0, add_zero]
  have hproj_eq : projVec (by omega : (d + 1) + k ≤ N) (EuclideanSpace.single b (1 : ℝ)) =
      bordismEmbedEquiv d k (projVec hN1 (EuclideanSpace.single b (1 : ℝ))) := by
    ext i; simp [projVec]
  change (padVec (by omega : (d + 1) + k ≤ N) (normalProj (d + 1) (bordismEmbedE B) z (projVec (by omega) (EuclideanSpace.single b 1)))) a =
    (padVec hN1 (normalProj (d + 1) B.E z (projVec hN1 (EuclideanSpace.single b 1)))) a
  rw [hproj_eq, hconj]
  by_cases ha : a.1 < d + k + 1
  · rw [padVec_apply_lt (by omega) _ (by omega), padVec_apply_lt hN1 _ ha]; rfl
  · rw [padVec_apply_ge (by omega) _ (by omega), padVec_apply_ge hN1 _ (not_lt.mp ha)]

/-- Ambient orientation on `B.U` induced by `B.lift`. -/
def bordismAmbientOrientation (B : ThetaBordism hN1 s t) : IntManifoldOrientation (d + 1) B.U :=
  let S' : NormalThetaStructure (orientedStructure k N)
      ⟨normalGaussMap (d + 1) (bordismEmbedE B) (bordismEmbedE_imm B) (by omega),
        continuous_normalGaussMap (bordismEmbedE_smooth B) (bordismEmbedE_imm B) (by omega)⟩ :=
    ⟨B.lift.lift, fun z => (B.lift.map_lift z).trans (congrFun (bordismEmbedEquiv_normalGaussMap B) z).symm⟩
  normalSOToIntManifoldOrientation (by omega) (bordismEmbedE B) (bordismEmbedE_smooth B) (bordismEmbedE_imm B) S'

/-- Canonical interior orientation on `∂(B.Slab)ᶜ` aligned so that the induced boundary orientation
on `s.M ⊕ t.M` is `O_s ⊕ O_t.reverse`. -/
def bordismIntOrientation (B : ThetaBordism hN1 s t) :
    IntManifoldOrientation (d + 1) ↥((((𝓡 d).prod (𝓡∂ 1)).boundary B.Slab)ᶜ : Set B.Slab) :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) ↥(bordismInteriorSet B) :=
    intOpenChartedSpace (isOpen_bordismInteriorSet B)
  (((bordismAmbientOrientation B).restrictOpen (isOpen_bordismInteriorSet B)).comapHomeo
    (bordismInteriorHomeo B)).smulUnit (((-1 : ℤˣ) ^ k) * boundaryStdSign d)

/-- Product collar chart on `B.U` built from a collar diffeomorphism `col : M × I ≃^∞ Ocol` and a
chart `cx` on `M`. -/
def collarChart (B : ThetaBordism hN1 s t)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    {I : Opens ℝ} {Ocol : Opens B.U}
    (col : Diffeomorph ((𝓡 d).prod 𝓘(ℝ, ℝ)) (𝓡 (d + 1)) (M × I) Ocol ∞)
    (cx : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) (u₀ : B.U) :
    OpenPartialHomeomorph B.U (EuclideanSpace ℝ (Fin (d + 1))) where
  toFun u := if hu : u ∈ Ocol then snocVec d (cx (col.symm ⟨u, hu⟩).1, (col.symm ⟨u, hu⟩).2.1) else 0
  invFun v :=
    let p := (snocVec d).symm v
    if hp : p.2 ∈ I then (col (cx.symm p.1, ⟨p.2, hp⟩)).1 else u₀
  source := {u | ∃ hu : u ∈ Ocol, (col.symm ⟨u, hu⟩).1 ∈ cx.source}
  target := (snocVec d) '' (cx.target ×ˢ (I : Set ℝ))
  map_source' u := fun ⟨hu, hsrc⟩ => by
    simp only [dif_pos hu]
    exact ⟨(cx (col.symm ⟨u, hu⟩).1, (col.symm ⟨u, hu⟩).2.1), ⟨cx.map_source hsrc, (col.symm ⟨u, hu⟩).2.2⟩, rfl⟩
  map_target' := by
    rintro _ ⟨⟨w, τ⟩, ⟨hw, hτ⟩, rfl⟩
    have hp : ((snocVec d).symm (snocVec d (w, τ))).2 ∈ I := by simpa using hτ
    simp only [dif_pos hp]; refine ⟨(col _).2, ?_⟩
    have heq : (⟨(col (cx.symm ((snocVec d).symm (snocVec d (w, τ))).1, ⟨_, hp⟩)).1, (col _).2⟩ : Ocol) =
        col (cx.symm ((snocVec d).symm (snocVec d (w, τ))).1, ⟨_, hp⟩) := Subtype.ext rfl
    rw [heq, col.symm_apply_apply]; simp [cx.map_target hw]
  left_inv' u := fun ⟨hu, hsrc⟩ => by
    have hp : ((snocVec d).symm (snocVec d (cx (col.symm ⟨u, hu⟩).1, (col.symm ⟨u, hu⟩).2.1))).2 ∈ I := by
      simp [(col.symm ⟨u, hu⟩).2.2]
    have h1 : (col (cx.symm ((snocVec d).symm (snocVec d (cx (col.symm ⟨u, hu⟩).1, (col.symm ⟨u, hu⟩).2.1))).1, ⟨_, hp⟩)).1 =
        (col (col.symm ⟨u, hu⟩)).1 := congrArg (fun p => (col p).1) (Prod.ext (by simp [cx.left_inv hsrc]) (Subtype.ext (by simp)))
    change (if hp' : ((snocVec d).symm (if hu' : u ∈ Ocol then _ else _)).2 ∈ I then _ else u₀) = u
    simp only [dif_pos hu, dif_pos hp]; rw [h1]; exact congrArg Subtype.val (col.apply_symm_apply ⟨u, hu⟩)
  right_inv' := by
    rintro _ ⟨⟨w, τ⟩, ⟨hw, hτ⟩, rfl⟩
    have hp : ((snocVec d).symm (snocVec d (w, τ))).2 ∈ I := by simpa using hτ
    simp only [dif_pos hp, dif_pos (col _).2]
    have heq : (⟨(col (cx.symm ((snocVec d).symm (snocVec d (w, τ))).1, ⟨_, hp⟩)).1, (col _).2⟩ : Ocol) =
        col (cx.symm ((snocVec d).symm (snocVec d (w, τ))).1, ⟨_, hp⟩) := Subtype.ext rfl
    rw [heq, col.symm_apply_apply]; simp [cx.right_inv hw]
  open_source := by
    have hEq : {u : B.U | ∃ hu : u ∈ Ocol, (col.symm ⟨u, hu⟩).1 ∈ cx.source} =
        Subtype.val '' ((fun w : Ocol => (col.symm w).1) ⁻¹' cx.source) := by
      ext u; exact ⟨fun ⟨hu, hs⟩ => ⟨⟨u, hu⟩, hs, rfl⟩, by rintro ⟨⟨u, hu⟩, hs, rfl⟩; exact ⟨hu, hs⟩⟩
    rw [hEq]; exact Ocol.isOpen.isOpenMap_subtype_val _ (cx.open_source.preimage (continuous_fst.comp col.symm.continuous))
  open_target := by
    have hEq : (snocVec d) '' (cx.target ×ˢ (I : Set ℝ)) = (snocVec d).symm ⁻¹' (cx.target ×ˢ (I : Set ℝ)) := by
      ext v; exact ⟨by rintro ⟨p, hp, rfl⟩; simpa using hp, fun hv => ⟨(snocVec d).symm v, hv, (snocVec d).apply_symm_apply v⟩⟩
    rw [hEq]; exact (cx.open_target.prod I.isOpen).preimage (snocVec d).symm.continuous
  continuousOn_toFun := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have h1 : Continuous (fun w : ↥{u : B.U | ∃ hu : u ∈ Ocol, (col.symm ⟨u, hu⟩).1 ∈ cx.source} =>
        snocVec d (cx (col.symm ⟨w.1, w.2.1⟩).1, (col.symm ⟨w.1, w.2.1⟩).2.1)) :=
      (snocVec d).continuous.comp ((cx.continuousOn.comp_continuous (continuous_fst.comp (col.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun w => w.2.1))) fun w => w.2.2).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp (col.symm.continuous.comp
          (continuous_subtype_val.subtype_mk fun w => w.2.1)))))
    exact h1.congr fun w => by change _ = if hu : w.1 ∈ Ocol then _ else 0; rw [dif_pos w.2.1]
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have hv1 : ∀ v : ↥((snocVec d) '' (cx.target ×ˢ (I : Set ℝ))), ((snocVec d).symm v.1).1 ∈ cx.target := fun v => by
      rcases v.2 with ⟨p, hp, h⟩; rw [← h]; simpa using hp.1
    have hv2 : ∀ v : ↥((snocVec d) '' (cx.target ×ˢ (I : Set ℝ))), ((snocVec d).symm v.1).2 ∈ I := fun v => by
      rcases v.2 with ⟨p, hp, h⟩; rw [← h]; simpa using hp.2
    have h1 : Continuous (fun v : ↥((snocVec d) '' (cx.target ×ˢ (I : Set ℝ))) =>
        (col (cx.symm ((snocVec d).symm v.1).1, ⟨((snocVec d).symm v.1).2, hv2 v⟩)).1) :=
      continuous_subtype_val.comp (col.continuous.comp
        ((cx.continuousOn_symm.comp_continuous (continuous_fst.comp ((snocVec d).symm.continuous.comp continuous_subtype_val)) hv1).prodMk
          ((continuous_snd.comp ((snocVec d).symm.continuous.comp continuous_subtype_val)).subtype_mk hv2)))
    exact h1.congr fun v => by change _ = if hp : _ ∈ I then _ else u₀; rw [dif_pos (hv2 v)]

/-- `collarChart` belongs to the smooth maximal atlas of `B.U`. -/
lemma collarChart_mem_maximalAtlas (B : ThetaBordism hN1 s t)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {I : Opens ℝ} {Ocol : Opens B.U}
    (col : Diffeomorph ((𝓡 d).prod 𝓘(ℝ, ℝ)) (𝓡 (d + 1)) (M × I) Ocol ∞)
    {cx : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))} (hcx : cx ∈ atlas (EuclideanSpace ℝ (Fin d)) M)
    (u₀ : B.U) :
    collarChart B col cx u₀ ∈ maximalAtlas (𝓡 (d + 1)) ∞ B.U := by
  let cCol := collarChart B col cx u₀
  have hfwd : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin (d + 1))) B.U,
      ContDiffOn ℝ ∞ (e ∘ cCol.symm) (cCol.symm ≫ₕ e).source := fun e he v hv => by
    rcases hv.1 with ⟨⟨w, τ⟩, ⟨hw, hτ⟩, rfl⟩
    have hcd_inv : ContMDiffAt (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ cCol.symm (snocVec d (w, τ)) := by
      let g : EuclideanSpace ℝ (Fin (d + 1)) → M × I := fun z =>
        (cx.symm ((snocVec d).symm z).1, ⟨if h : ((snocVec d).symm z).2 ∈ I then ((snocVec d).symm z).2 else τ,
          by split_ifs with h; exact h; exact hτ⟩)
      have hI_nhds : {z | ((snocVec d).symm z).2 ∈ I} ∈ 𝓝 (snocVec d (w, τ)) :=
        (I.isOpen.preimage (continuous_snd.comp (snocVec d).symm.continuous)).mem_nhds (by simpa using hτ)
      have hg_md : ContMDiffAt (𝓡 (d + 1)) ((𝓡 d).prod 𝓘(ℝ, ℝ)) ∞ g (snocVec d (w, τ)) := by
        have h1 : ContMDiffAt (𝓡 (d + 1)) (𝓡 d) ∞ (fun z => cx.symm ((snocVec d).symm z).1) (snocVec d (w, τ)) :=
          ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 d) (n := ∞) (IsManifold.subset_maximalAtlas hcx)).contMDiffAt
            (cx.open_target.mem_nhds (by simpa using hw))).comp (snocVec d (w, τ))
            ((contDiff_fst.comp (snocVec d).symm.toContinuousLinearEquiv.contDiff).contMDiff.contMDiffAt)
        have h2_val : ContMDiffAt (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ (fun z => (g z).2.1) (snocVec d (w, τ)) :=
          (contDiff_snd.comp (snocVec d).symm.toContinuousLinearEquiv.contDiff).contMDiff.contMDiffAt.congr_of_eventuallyEq
            (Filter.Eventually.mono hI_nhds fun z hz => by simp [g, hz])
        have h2 : ContMDiffAt (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ (fun z => (g z).2) (snocVec d (w, τ)) :=
          contMDiffAt_iff_target.mpr ⟨(Topology.IsInducing.subtypeVal.continuousAt_iff).mpr h2_val.continuousAt, h2_val⟩
        exact h1.prodMk h2
      exact ((contMDiff_subtype_val.contMDiffAt.comp _ col.contMDiff.contMDiffAt).comp (snocVec d (w, τ)) hg_md).congr_of_eventuallyEq
        (Filter.Eventually.mono hI_nhds fun z hz => by
          change (if hp : ((snocVec d).symm z).2 ∈ I then _ else u₀) = (col (g z)).1
          simp only [dif_pos hz, g])
    have he_md : ContMDiffAt (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ e (cCol.symm (snocVec d (w, τ))) :=
      (contMDiffOn_of_mem_maximalAtlas (I := 𝓡 (d + 1)) (n := ∞) (IsManifold.subset_maximalAtlas he)).contMDiffAt
        (e.open_source.mem_nhds hv.2)
    exact (contMDiffAt_iff_contDiffAt.mp (he_md.comp _ hcd_inv)).contDiffWithinAt
  have hbwd : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin (d + 1))) B.U,
      ContDiffOn ℝ ∞ (cCol ∘ e.symm) (e.symm ≫ₕ cCol).source := fun e he v hv => by
    have he_inv : ContMDiffAt (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ e.symm v :=
      (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 (d + 1)) (n := ∞) (IsManifold.subset_maximalAtlas he)).contMDiffAt
        (e.open_target.mem_nhds hv.1)
    have hcCol_md : ContMDiffAt (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ cCol (e.symm v) := by
      have hsub : ContMDiffAt (𝓡 (d + 1)) (𝓡 (d + 1)) ∞
          (fun w : Ocol => snocVec d (cx (col.symm w).1, (col.symm w).2.1)) ⟨e.symm v, hv.2.1⟩ := by
        have h1 : ContMDiffAt (𝓡 (d + 1)) (𝓡 d) ∞ (fun w : Ocol => cx (col.symm w).1) ⟨e.symm v, hv.2.1⟩ :=
          ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 d) (n := ∞) (IsManifold.subset_maximalAtlas hcx)).contMDiffAt
            (cx.open_source.mem_nhds hv.2.2)).comp (⟨e.symm v, hv.2.1⟩ : Ocol)
            (contMDiff_fst.contMDiffAt.comp (⟨e.symm v, hv.2.1⟩ : Ocol) col.symm.contMDiff.contMDiffAt)
        have h2 : ContMDiffAt (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ (fun w : Ocol => (col.symm w).2.1) ⟨e.symm v, hv.2.1⟩ :=
          contMDiff_subtype_val.contMDiffAt.comp (⟨e.symm v, hv.2.1⟩ : Ocol)
            (contMDiff_snd.contMDiffAt.comp (⟨e.symm v, hv.2.1⟩ : Ocol) col.symm.contMDiff.contMDiffAt)
        exact (snocVec d).toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp (⟨e.symm v, hv.2.1⟩ : Ocol) (h1.prodMk_space h2)
      exact (contMDiffAt_subtype_iff (U := Ocol) (x := ⟨e.symm v, hv.2.1⟩)).mp
        (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by change cCol w.1 = snocVec d _; simp [cCol, collarChart, w.2]))
    exact (contMDiffAt_iff_contDiffAt.mp (hcCol_md.comp v he_inv)).contDiffWithinAt
  refine IsManifold.mem_maximalAtlas_iff.mpr fun e he => ⟨?_, ?_⟩
  · exact ⟨(hfwd e he).mono Set.inter_subset_left, (hbwd e he).mono Set.inter_subset_left⟩
  · exact ⟨(hbwd e he).mono Set.inter_subset_left, (hfwd e he).mono Set.inter_subset_left⟩

/-- Local generator of `bordismAmbientOrientation B` in a product collar chart. -/
lemma bordismAmbientOrientation_collarChart_localGen (B : ThetaBordism hN1 s t)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (eM : M → EuclideanSpace ℝ (Fin (d + k))) (heM : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ eM)
    (himmM : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) eM x))
    (SM : NormalThetaStructure (orientedStructure k N) ⟨normalGaussMap d eM himmM hN, continuous_normalGaussMap heM himmM hN⟩)
    {I : Opens ℝ} {Ocol : Opens B.U}
    (col : Diffeomorph ((𝓡 d).prod 𝓘(ℝ, ℝ)) (𝓡 (d + 1)) (M × I) Ocol ∞)
    (hcol_E : ∀ (x : M) (r : I), B.E (col (x, r)).1 = snocVec (d + k) (eM x, r.1))
    (hcol_lift : ∀ (x : M) (r : I), B.lift.lift (col (x, r)).1 = SM.lift x)
    {cx : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))} (hcx : cx ∈ atlas (EuclideanSpace ℝ (Fin d)) M)
    {x : M} (hx : x ∈ cx.source) (τ : I) (u₀ : B.U) (hu₀_eq : u₀ = (col (x, τ)).1) :
    have hu₀_src : u₀ ∈ (collarChart B col cx u₀).source := by
      refine ⟨hu₀_eq ▸ (col _).2, ?_⟩
      have heq : (⟨u₀, hu₀_eq ▸ (col _).2⟩ : Ocol) = col (x, τ) := Subtype.ext hu₀_eq
      rw [heq, col.symm_apply_apply]; exact hx
    (bordismAmbientOrientation B).localGen u₀ =
      (((-1 : ℤˣ) ^ k * normalSODetSign hN SM cx x : ℤˣ) : ℤ) • intLocalChartGen (collarChart B col cx u₀) hu₀_src := by
  intro hu₀_src
  let cCol := collarChart B col cx u₀
  have hcCol_max : cCol ∈ maximalAtlas (𝓡 (d + 1)) ∞ B.U := collarChart_mem_maximalAtlas B col hcx u₀
  let S' : NormalThetaStructure (orientedStructure k N)
      ⟨normalGaussMap (d + 1) (bordismEmbedE B) (bordismEmbedE_imm B) (by omega),
        continuous_normalGaussMap (bordismEmbedE_smooth B) (bordismEmbedE_imm B) (by omega)⟩ :=
    ⟨B.lift.lift, fun z => (B.lift.map_lift z).trans (congrFun (bordismEmbedEquiv_normalGaussMap B) z).symm⟩
  change (normalSOToIntManifoldOrientation (by omega) (bordismEmbedE B) (bordismEmbedE_smooth B) (bordismEmbedE_imm B) S').localGen u₀ = _
  rw [normalSOToIntManifoldOrientation_localGen_eq_chart (by omega) (bordismEmbedE B) (bordismEmbedE_smooth B) (bordismEmbedE_imm B) S' hcCol_max hu₀_src]
  congr 1; apply congrArg Units.val
  let F := Quotient.out (SM.lift x)
  have hF_M : (Quotient.mk _ F : OrientedGrassmannian k N) = SM.lift x := Quotient.out_eq _
  have hF_U : (Quotient.mk _ F : OrientedGrassmannian k N) = S'.lift u₀ := by
    change (Quotient.mk _ F : OrientedGrassmannian k N) = B.lift.lift u₀; rw [hu₀_eq, hcol_lift]; exact hF_M
  have hF_det : chartNormalDet (by omega) (bordismEmbedE B) cCol u₀ F = (-1 : ℝ) ^ k * chartNormalDet hN eM cx x F := by
    have hcCol_u₀ : cCol u₀ = snocVec d (cx x, τ.1) := by
      have heq : (⟨u₀, hu₀_src.1⟩ : Ocol) = col (x, τ) := Subtype.ext hu₀_eq
      change (if hu : u₀ ∈ Ocol then _ else _) = _; rw [dif_pos hu₀_src.1, heq, col.symm_apply_apply]
    have hEv : (bordismEmbedE B ∘ cCol.symm) =ᶠ[𝓝 (cCol u₀)] fun v =>
        bordismEmbedEquiv d k (snocVec (d + k) (eM (cx.symm ((snocVec d).symm v).1), ((snocVec d).symm v).2)) :=
      Filter.eventuallyEq_of_mem (cCol.open_target.mem_nhds (cCol.map_source hu₀_src)) fun v hv => by
        rcases hv with ⟨⟨w, t'⟩, ⟨hw, ht'⟩, rfl⟩
        have hp : ((snocVec d).symm (snocVec d (w, t'))).2 ∈ I := by simpa using ht'
        change bordismEmbedEquiv d k (B.E (if hp' : _ ∈ I then _ else u₀)) = _
        rw [dif_pos hp, hcol_E]
    have hT_eq : chartTangentFrame (bordismEmbedE B) cCol u₀ =
        Fin.snoc (fun a => bordismEmbedEquiv d k (snocVec (d + k) (chartTangentFrame eM cx x a, 0)))
          (bordismEmbedEquiv d k (snocVec (d + k) (0, 1))) := by
      have hcd_eM : HasFDerivAt (eM ∘ cx.symm) (fderiv ℝ (eM ∘ cx.symm) (cx x)) (cx x) :=
        (((contMDiffOn_iff_contDiffOn.mp (heM.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas hcx)))).contDiffAt (cx.open_target.mem_nhds (cx.map_source hx))).differentiableAt (by simp)).hasFDerivAt
      let L_eM := fderiv ℝ (eM ∘ cx.symm) (cx x)
      have hcomp_fd : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (d + 1)) =>
          bordismEmbedEquiv d k (snocVec (d + k) (eM (cx.symm ((snocVec d).symm v).1), ((snocVec d).symm v).2)))
          (((bordismEmbedEquiv d k).toContinuousLinearEquiv.toContinuousLinearMap.comp
            (snocVec (d + k)).toContinuousLinearEquiv.toContinuousLinearMap).comp
            ((L_eM.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)) |>.comp
            (snocVec d).symm.toContinuousLinearEquiv.toContinuousLinearMap) (cCol u₀) := by
        have hf1 := HasFDerivAt.comp (cx x, τ.1) hcd_eM
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).hasFDerivAt
        have hf2 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).hasFDerivAt (x := (cx x, τ.1))
        have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ => (eM (cx.symm p.1), p.2))
            ((L_eM.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ)).prod
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) (cx x, τ.1) :=
          hf1.prodMk hf2
        have hpt : (snocVec d).symm (cCol u₀) = (cx x, τ.1) := by rw [hcCol_u₀]; simp
        have hA := (bordismEmbedEquiv d k).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp (cx x, τ.1)
          ((snocVec (d + k)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp (cx x, τ.1) h1)
        rw [← hpt] at hA
        exact hA.comp (cCol u₀) (snocVec d).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      have hfd := (hcomp_fd.congr_of_eventuallyEq hEv).fderiv
      have hsnoc_last_e : (snocVec d).symm (EuclideanSpace.single (Fin.last d) (1 : ℝ)) = (0, 1) := by
        apply (snocVec d).injective; rw [(snocVec d).apply_symm_apply]; ext j
        refine Fin.lastCases ?_ (fun a => ?_) j
        · rw [snocVec_last]; simp
        · rw [snocVec_castSucc]; simp [Fin.castSucc_ne_last a]
      have hsnoc_cast_e : ∀ a : Fin d, (snocVec d).symm (EuclideanSpace.single a.castSucc (1 : ℝ)) = (EuclideanSpace.single a 1, 0) := fun a => by
        apply (snocVec d).injective; rw [(snocVec d).apply_symm_apply]; ext j
        refine Fin.lastCases ?_ (fun b => ?_) j
        · rw [snocVec_last]; simp [(Fin.castSucc_ne_last a).symm]
        · rw [snocVec_castSucc]; simp [PiLp.single_apply, Fin.castSucc_inj]
      funext i; refine Fin.lastCases ?_ (fun a => ?_) i
      · unfold chartTangentFrame; rw [hfd, Fin.snoc_last]; simp [ContinuousLinearMap.comp_apply, hsnoc_last_e]
      · unfold chartTangentFrame; rw [hfd, Fin.snoc_castSucc]; simp [ContinuousLinearMap.comp_apply, hsnoc_cast_e, L_eM]
    have hN_eq : (fun b => projVec (by omega : (d + 1) + k ≤ N) (stiefelCol F b)) =
        fun b => bordismEmbedEquiv d k (snocVec (d + k) (projVec hN (stiefelCol F b), 0)) := funext fun b => by
      have hGr : stiefelToGr F = normalGaussMap d eM himmM hN x := by have := SM.map_lift x; rwa [← hF_M] at this
      have hlast0 : F.1 ⟨d + k, by omega⟩ b = 0 := by
        have h1 : (F.1 * F.1ᵀ) ⟨d + k, by omega⟩ ⟨d + k, by omega⟩ = 0 := by
          have := congrFun (congrFun (congrArg Subtype.val hGr) ⟨d + k, by omega⟩) ⟨d + k, by omega⟩
          exact this.trans (normalGaussMap_entry_eq_zero_of_ge himmM hN x le_rfl _)
        rw [Matrix.mul_apply] at h1
        have hsq : F.1 ⟨d + k, by omega⟩ b * F.1 ⟨d + k, by omega⟩ b = 0 := by
          have hle := Finset.single_le_sum (f := fun m : Fin k => F.1 ⟨d + k, by omega⟩ m * F.1 ⟨d + k, by omega⟩ m)
            (fun m _ => mul_self_nonneg _) (Finset.mem_univ b)
          have hle0 : F.1 ⟨d + k, by omega⟩ b * F.1 ⟨d + k, by omega⟩ b ≤ 0 := hle.trans h1.le
          exact le_antisymm hle0 (mul_self_nonneg _)
        exact mul_self_eq_zero.mp hsq
      ext r; rw [bordismEmbedEquiv_apply]; by_cases hr : r.1 < d + k
      · change F.1 ⟨r.1, by omega⟩ b = _
        have h1 : (⟨r.1, by omega⟩ : Fin (d + k + 1)) = (⟨r.1, hr⟩ : Fin (d + k)).castSucc := Fin.ext rfl
        rw [h1, snocVec_castSucc]; rfl
      · have hr_eq : r.1 = d + k := by omega
        change F.1 ⟨r.1, by omega⟩ b = _
        have h1 : (⟨r.1, by omega⟩ : Fin (d + k + 1)) = Fin.last (d + k) := Fin.ext hr_eq
        rw [h1, snocVec_last, show (⟨r.1, by omega⟩ : Fin N) = ⟨d + k, by omega⟩ from Fin.ext hr_eq, hlast0]
    unfold chartNormalDet; rw [hT_eq, hN_eq]; exact det_frameMatrix_snoc _ _
  rw [normalSODetSign_eq_of_rep (by omega) S' cCol u₀ hF_U, normalSODetSign_eq_of_rep hN SM cx x hF_M, hF_det]
  have hne : chartNormalDet hN eM cx x F ≠ 0 := chartNormalDet_ne_zero hN heM himmM
    (IsManifold.subset_maximalAtlas hcx) hx (by have := SM.map_lift x; rwa [← hF_M] at this)
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, one_mul, hk.neg_one_pow, one_mul]
  · rw [hk.neg_one_pow, neg_one_mul, hk.neg_one_pow, neg_one_mul]
    by_cases hp : 0 < chartNormalDet hN eM cx x F
    · have hneg : -(chartNormalDet hN eM cx x F) < 0 := neg_neg_of_pos hp
      simp [hp, not_lt.mpr hneg.le]
    · have hneg : chartNormalDet hN eM cx x F < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
      simp [hp, neg_pos.mpr hneg]

end BordismOrientation

end SymmetryPhysics.Topology.GeometricBordism
