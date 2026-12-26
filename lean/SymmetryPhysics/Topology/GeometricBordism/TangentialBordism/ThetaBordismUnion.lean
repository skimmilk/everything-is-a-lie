/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismUTurn

/-!
# Shrinking Collars, Disjoint Unions, and Sliding of Collared `θ`-Bordisms

This file builds the geometric union and sliding primitives for `ThetaBordism`:
- `ThetaBordism.exists_coord_bounds`: global coordinate bounds across `B.U` (combining the
  compact slab with the straight collars).
- `ThetaBordism.shrinkDelta`: restricts `B` to an open slab `(-δ', B.L + δ')` for `0 < δ' ≤ B.δ`.
- `ThetaBordism.disjointUnionSame`: disjoint union `B₁.U ⊕ B₂.U` of two same-height,
  same-collar-width bordisms with disjoint embeddings.
- `ThetaBordism.cylUnionAxisTranslate`: translates one summand along axis `j` while keeping the
  other summand fixed on a cylinder, separated in a perpendicular coordinate `i ≠ j`.
- `ThetaBordism.slideSecond`: slides the second summand of a disjoint sum along coordinate `0`
  (passing around the first summand via coordinate `1` when `2 ≤ n + k`).
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Global coordinate bounds and collar shrinking -/

section BoundsAndShrink

lemma exists_compact_bounds {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (g : M → ℝ) (hg : Continuous g) :
    ∃ a b : ℝ, ∀ x : M, a ≤ g x ∧ g x ≤ b := by
  by_cases hne : Nonempty M
  · obtain ⟨xmin, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
    obtain ⟨xmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
    exact ⟨g xmin, g xmax, fun x => ⟨hmin (mem_univ x), hmax (mem_univ x)⟩⟩
  · exact ⟨0, 0, fun x => (hne ⟨x⟩).elim⟩

/-- Every coordinate `j : Fin (n + k)` is globally bounded on `B.U` (combining the compact slab
with the straight collars over compact `s.M` and `t.M`). -/
lemma ThetaBordism.exists_coord_bounds {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold n k N hN θ X}
    (B : ThetaBordism hN1 s t) (j : Fin (n + k)) :
    ∃ a b : ℝ, ∀ z : B.U, a ≤ (B.E z) j.castSucc ∧ (B.E z) j.castSucc ≤ b := by
  obtain ⟨as, bs, hs⟩ := exists_compact_bounds (fun x : s.M => (s.e x) j)
    ((EuclideanSpace.proj j).continuous.comp s.e_smooth.continuous)
  obtain ⟨at_, bt, ht⟩ := exists_compact_bounds (fun y : t.M => (t.e y) j)
    ((EuclideanSpace.proj j).continuous.comp t.e_smooth.continuous)
  let slab : Set B.U := {z : B.U | 0 ≤ B.E z (Fin.last (n + k)) ∧ B.E z (Fin.last (n + k)) ≤ B.L}
  have hcm : ∃ am bm : ℝ, ∀ z ∈ slab, am ≤ (B.E z) j.castSucc ∧ (B.E z) j.castSucc ≤ bm := by
    by_cases hne : slab.Nonempty
    · have hcont : ContinuousOn (fun z : B.U => (B.E z) j.castSucc) slab :=
        ((EuclideanSpace.proj j.castSucc).continuous.comp B.E_smooth.continuous).continuousOn
      obtain ⟨zmin, _, hmin⟩ := B.slab_compact.exists_isMinOn hne hcont
      obtain ⟨zmax, _, hmax⟩ := B.slab_compact.exists_isMaxOn hne hcont
      exact ⟨(B.E zmin) j.castSucc, (B.E zmax) j.castSucc, fun z hz => ⟨hmin hz, hmax hz⟩⟩
    · exact ⟨0, 0, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨am, bm, hm⟩ := hcm
  refine ⟨min as (min at_ am), max bs (max bt bm), fun z => ?_⟩
  by_cases hL : B.E z (Fin.last (n + k)) < B.δ
  · set p := B.leftCollar.symm ⟨z, hL⟩
    have hz : (B.leftCollar p).1 = z := congrArg Subtype.val (B.leftCollar.apply_symm_apply ⟨z, hL⟩)
    have hE : (B.E z) j.castSucc = (s.e p.1) j := by
      rw [← hz, B.leftCollar_E p.1 p.2, snocVec_castSucc]
    rw [hE]
    exact ⟨(min_le_left _ _).trans (hs p.1).1, (hs p.1).2.trans (le_max_left _ _)⟩
  · by_cases hR : B.L - B.δ < B.E z (Fin.last (n + k))
    · set q := B.rightCollar.symm ⟨z, hR⟩
      have hz : (B.rightCollar q).1 = z := congrArg Subtype.val (B.rightCollar.apply_symm_apply ⟨z, hR⟩)
      have hE : (B.E z) j.castSucc = (t.e q.1) j := by
        rw [← hz, B.rightCollar_E q.1 q.2, snocVec_castSucc]
      rw [hE]
      exact ⟨((min_le_right _ _).trans (min_le_left _ _)).trans (ht q.1).1,
        (ht q.1).2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · have hmem : z ∈ slab := ⟨by linarith [not_lt.mp hL, B.δ_pos], by linarith [not_lt.mp hR, B.δ_pos]⟩
      exact ⟨((min_le_right _ _).trans (min_le_right _ _)).trans (hm z hmem).1,
        (hm z hmem).2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private def shrinkCollarDiffeo {n : ℕ} {M U : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U] [IsManifold (𝓡 (n + 1)) ∞ U]
    {I₀ I₁ : Opens ℝ} (hI : ∀ r, r ∈ I₁ → r ∈ I₀)
    {W₀ V : Opens U} {W₁ : Opens V}
    (c : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) (M × I₀) W₀ ∞)
    (hmap : ∀ (x : M) (r : I₁), (c (x, ⟨r.1, hI r.1 r.2⟩)).1 ∈ V)
    (hmem : ∀ (x : M) (r : I₁), (⟨(c (x, ⟨r.1, hI r.1 r.2⟩)).1, hmap x r⟩ : V) ∈ W₁)
    (hsub : ∀ (z : V), z ∈ W₁ → z.1 ∈ W₀)
    (hinv : ∀ (z : V) (hz : z ∈ W₁), (c.symm ⟨z.1, hsub z hz⟩).2.1 ∈ I₁) :
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) (M × I₁) W₁ ∞ where
  toEquiv :=
    { toFun := fun ⟨x, r⟩ => ⟨⟨(c (x, ⟨r.1, hI r.1 r.2⟩)).1, hmap x r⟩, hmem x r⟩
      invFun := fun ⟨z, hz⟩ =>
        let p := c.symm ⟨z.1, hsub z hz⟩
        (p.1, ⟨p.2.1, hinv z hz⟩)
      left_inv := fun ⟨x, r⟩ => by
        have heq : (⟨(c (x, ⟨r.1, hI r.1 r.2⟩)).1, hsub _ (hmem x r)⟩ : W₀) = c (x, ⟨r.1, hI r.1 r.2⟩) :=
          Subtype.ext rfl
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change (c.symm ⟨(c (x, ⟨r.1, hI r.1 r.2⟩)).1, hsub _ (hmem x r)⟩).1 = x
          rw [heq, c.symm_apply_apply]
        · change (c.symm ⟨(c (x, ⟨r.1, hI r.1 r.2⟩)).1, hsub _ (hmem x r)⟩).2.1 = r.1
          rw [heq, c.symm_apply_apply]
      right_inv := fun ⟨z, hz⟩ => by
        have heq : ((c.symm ⟨z.1, hsub z hz⟩).1, (⟨(c.symm ⟨z.1, hsub z hz⟩).2.1, hI _ (hinv z hz)⟩ : I₀)) =
            c.symm ⟨z.1, hsub z hz⟩ := Prod.ext rfl (Subtype.ext rfl)
        refine Subtype.ext (Subtype.ext ?_)
        change (c ((c.symm ⟨z.1, hsub z hz⟩).1, ⟨(c.symm ⟨z.1, hsub z hz⟩).2.1, hI _ (hinv z hz)⟩)).1 = z.1
        rw [heq, c.apply_symm_apply] }
  contMDiff_toFun := by
    have h1 : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : M × I₁ => p.2.1) :=
      contMDiff_subtype_val.comp contMDiff_snd
    have hinc : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : M × I₁ => (p.1, (⟨p.2.1, hI p.2.1 p.2.2⟩ : I₀))) :=
      contMDiff_fst.prodMk (contMDiff_opens_mk h1)
    have h2 : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ (fun p : M × I₁ => (c (p.1, ⟨p.2.1, hI p.2.1 p.2.2⟩)).1) :=
      contMDiff_subtype_val.comp (c.contMDiff.comp hinc)
    exact contMDiff_opens_mk (contMDiff_opens_mk h2)
  contMDiff_invFun := by
    have hval : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (fun z : W₁ => z.1.1) :=
      contMDiff_subtype_val.comp contMDiff_subtype_val
    have hinc : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (fun z : W₁ => (⟨z.1.1, hsub z.1 z.2⟩ : W₀)) :=
      contMDiff_opens_mk hval
    have hcomp := c.symm.contMDiff.comp hinc
    have h2 : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun z : W₁ => (c.symm ⟨z.1.1, hsub z.1 z.2⟩).2.1) :=
      contMDiff_subtype_val.comp (contMDiff_snd.comp hcomp)
    exact (contMDiff_fst.comp hcomp).prodMk (contMDiff_opens_mk h2)

/-- Restrict a collared `θ`-bordism `B` to a smaller collar width `0 < δ' ≤ B.δ` by restricting
`B.U` to the open slab `{-δ' < τ < B.L + δ'}`. -/
def ThetaBordism.shrinkDelta {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold n k N hN θ X}
    (B : ThetaBordism hN1 s t) (δ' : ℝ) (hδ'0 : 0 < δ') (hδ'le : δ' ≤ B.δ) :
    ThetaBordism hN1 s t := by
  let V : Opens B.U :=
    ⟨{z : B.U | -δ' < B.E z (Fin.last (n + k)) ∧ B.E z (Fin.last (n + k)) < B.L + δ'},
      (isOpen_lt continuous_const B.continuous_tau).inter (isOpen_lt B.continuous_tau continuous_const)⟩
  let E' : V → EuclideanSpace ℝ (Fin (n + k + 1)) := fun z => B.E z.1
  have hE'_smooth : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E' := B.E_smooth.comp contMDiff_subtype_val
  have hE'_imm : ∀ z : V, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E' z) := fun z => by
    have hcomp := (((B.E_smooth z.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      ((contMDiff_subtype_val (U := V) (n := ∞) z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    change Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (B.E ∘ Subtype.val) z)
    rw [hcomp]
    exact (B.E_imm z.1).comp (mfderiv_opens_subtype_val_bijective (m := n + 1) V z).1
  have hE'_norm : ∀ z : V, normalSubspace (n + 1) E' z = normalSubspace (n + 1) B.E z.1 := fun z => by
    have hcomp := (((B.E_smooth z.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      ((contMDiff_subtype_val (U := V) (n := ∞) z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have hbij := mfderiv_opens_subtype_val_bijective (m := n + 1) V z
    have htan : tangentSubspace (n + 1) E' z = tangentSubspace (n + 1) B.E z.1 := by
      ext v; constructor
      · rintro ⟨w, rfl⟩
        refine ⟨mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (Subtype.val : V → B.U) z w, ?_⟩
        exact (DFunLike.congr_fun hcomp w).symm
      · rintro ⟨u, rfl⟩
        obtain ⟨w, rfl⟩ := hbij.2 u
        exact ⟨w, DFunLike.congr_fun hcomp w⟩
    exact congrArg Submodule.orthogonal htan
  let Wleft : Opens V :=
    ⟨{z : V | E' z (Fin.last (n + k)) < δ'},
      isOpen_lt ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE'_smooth.continuous) continuous_const⟩
  let Wright : Opens V :=
    ⟨{z : V | B.L - δ' < E' z (Fin.last (n + k))},
      isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE'_smooth.continuous)⟩
  let leftC := shrinkCollarDiffeo (I₀ := ⟨Set.Ioo (-B.δ) B.δ, isOpen_Ioo⟩)
    (I₁ := ⟨Set.Ioo (-δ') δ', isOpen_Ioo⟩)
    (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (V := V) (W₁ := Wleft) B.leftCollar
    (fun x r => by
      change -δ' < B.E (B.leftCollar (x, _)).1 (Fin.last (n + k)) ∧
        B.E (B.leftCollar (x, _)).1 (Fin.last (n + k)) < B.L + δ'
      rw [B.leftCollar_E, snocVec_last]; exact ⟨r.2.1, by linarith [r.2.2, B.L_pos]⟩)
    (fun x r => by
      change B.E (B.leftCollar (x, _)).1 (Fin.last (n + k)) < δ'
      rw [B.leftCollar_E, snocVec_last]; exact r.2.2)
    (fun z hz => by change B.E z.1 (Fin.last (n + k)) < B.δ; exact lt_of_lt_of_le hz hδ'le)
    (fun z hz => by
      set p := B.leftCollar.symm ⟨z.1, lt_of_lt_of_le hz hδ'le⟩
      have heq : (B.leftCollar p).1 = z.1 := congrArg Subtype.val (B.leftCollar.apply_symm_apply _)
      have hτ : B.E z.1 (Fin.last (n + k)) = p.2.1 := by rw [← heq, B.leftCollar_E, snocVec_last]
      exact ⟨by linarith [z.2.1], by linarith [show B.E z.1 (Fin.last (n + k)) < δ' from hz]⟩)
  let rightC := shrinkCollarDiffeo (I₀ := ⟨Set.Ioo (B.L - B.δ) (B.L + B.δ), isOpen_Ioo⟩)
    (I₁ := ⟨Set.Ioo (B.L - δ') (B.L + δ'), isOpen_Ioo⟩)
    (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (V := V) (W₁ := Wright) B.rightCollar
    (fun y r => by
      change -δ' < B.E (B.rightCollar (y, _)).1 (Fin.last (n + k)) ∧
        B.E (B.rightCollar (y, _)).1 (Fin.last (n + k)) < B.L + δ'
      rw [B.rightCollar_E, snocVec_last]; exact ⟨by linarith [r.2.1, B.δ_lt], r.2.2⟩)
    (fun y r => by
      change B.L - δ' < B.E (B.rightCollar (y, _)).1 (Fin.last (n + k))
      rw [B.rightCollar_E, snocVec_last]; exact r.2.1)
    (fun z hz => by change B.L - B.δ < B.E z.1 (Fin.last (n + k)); linarith [show B.L - δ' < B.E z.1 (Fin.last (n + k)) from hz])
    (fun z hz => by
      set q := B.rightCollar.symm ⟨z.1, by change B.L - B.δ < B.E z.1 (Fin.last (n + k)); linarith [show B.L - δ' < B.E z.1 (Fin.last (n + k)) from hz]⟩
      have heq : (B.rightCollar q).1 = z.1 := congrArg Subtype.val (B.rightCollar.apply_symm_apply _)
      have hτ : B.E z.1 (Fin.last (n + k)) = q.2.1 := by rw [← heq, B.rightCollar_E, snocVec_last]
      exact ⟨by linarith [show B.L - δ' < B.E z.1 (Fin.last (n + k)) from hz], by linarith [z.2.2]⟩)
  exact
    { L := B.L, L_pos := B.L_pos, δ := δ', δ_pos := hδ'0, δ_lt := by linarith [B.δ_lt]
      U := V, E := E', E_smooth := hE'_smooth
      E_inj := fun z₁ z₂ h => Subtype.ext (B.E_inj h)
      E_imm := hE'_imm
      tau_bounds := fun z => z.2
      slab_compact := by
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        have hEq : (Subtype.val : V → B.U) '' {z : V | 0 ≤ E' z (Fin.last (n + k)) ∧ E' z (Fin.last (n + k)) ≤ B.L} =
            {z : B.U | 0 ≤ B.E z (Fin.last (n + k)) ∧ B.E z (Fin.last (n + k)) ≤ B.L} := by
          ext z; constructor
          · rintro ⟨w, hw, rfl⟩; exact hw
          · intro hz; exact ⟨⟨z, ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩, hz, rfl⟩
        exact hEq.symm ▸ B.slab_compact
      F := ⟨fun z => B.F z.1, B.F.continuous.comp continuous_subtype_val⟩
      leftCollar := leftC, rightCollar := rightC
      leftCollar_E := fun x r => by change B.E (B.leftCollar (x, _)).1 = _; exact B.leftCollar_E x _
      rightCollar_E := fun y r => by change B.E (B.rightCollar (y, _)).1 = _; exact B.rightCollar_E y _
      leftCollar_F := fun x r => by change B.F (B.leftCollar (x, _)).1 = _; exact B.leftCollar_F x _
      rightCollar_F := fun y r => by change B.F (B.rightCollar (y, _)).1 = _; exact B.rightCollar_F y _
      lift := ⟨⟨fun z => B.lift.lift z.1, B.lift.lift.continuous.comp continuous_subtype_val⟩, fun z => by
        change θ.map (B.lift.lift z.1) = bordismNormalGaussMap n E' hE'_imm hN1 z
        rw [B.lift.map_lift]
        exact (bordismNormalGaussMap_eq_of_normalSubspace_eq hE'_imm B.E_imm hN1 (hE'_norm z)).symm⟩
      leftCollar_lift := fun x r => by change B.lift.lift (B.leftCollar (x, _)).1 = _; exact B.leftCollar_lift x _
      rightCollar_lift := fun y r => by change B.lift.lift (B.rightCollar (y, _)).1 = _; exact B.rightCollar_lift y _ }

lemma ThetaBordism.shrinkDelta_L {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold n k N hN θ X}
    (B : ThetaBordism hN1 s t) (δ' : ℝ) (hδ'0 : 0 < δ') (hδ'le : δ' ≤ B.δ) :
    (B.shrinkDelta δ' hδ'0 hδ'le).L = B.L := rfl

lemma ThetaBordism.shrinkDelta_δ {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold n k N hN θ X}
    (B : ThetaBordism hN1 s t) (δ' : ℝ) (hδ'0 : 0 < δ') (hδ'le : δ' ≤ B.δ) :
    (B.shrinkDelta δ' hδ'0 hδ'le).δ = δ' := rfl

lemma ThetaBordism.shrinkDelta_E_mem {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold n k N hN θ X}
    (B : ThetaBordism hN1 s t) (δ' : ℝ) (hδ'0 : 0 < δ') (hδ'le : δ' ≤ B.δ)
    (z : (B.shrinkDelta δ' hδ'0 hδ'le).U) :
    ∃ z₀ : B.U, (B.shrinkDelta δ' hδ'0 hδ'le).E z = B.E z₀ :=
  ⟨z.1, rfl⟩

end BoundsAndShrink

/-! ### 2. Disjoint union of same-height bordisms -/

section DisjointUnion

private def sumCollarDiffeo {n : ℕ} {M₁ M₂ U₁ U₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [IsManifold (𝓡 n) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂] [IsManifold (𝓡 n) ∞ M₂]
    [TopologicalSpace U₁] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U₁] [IsManifold (𝓡 (n + 1)) ∞ U₁]
    [TopologicalSpace U₂] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U₂] [IsManifold (𝓡 (n + 1)) ∞ U₂]
    {I : Opens ℝ} {W₁ : Opens U₁} {W₂ : Opens U₂} {W : Opens (U₁ ⊕ U₂)}
    (c₁ : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) (M₁ × I) W₁ ∞)
    (c₂ : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) (M₂ × I) W₂ ∞)
    (hL : ∀ u₁ : U₁, (.inl u₁ : U₁ ⊕ U₂) ∈ W ↔ u₁ ∈ W₁)
    (hR : ∀ u₂ : U₂, (.inr u₂ : U₁ ⊕ U₂) ∈ W ↔ u₂ ∈ W₂) :
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ((M₁ ⊕ M₂) × I) W ∞ where
  toEquiv :=
    { toFun := fun ⟨z, r⟩ =>
        match z with
        | .inl x => ⟨.inl (c₁ (x, r)).1, (hL _).mpr (c₁ (x, r)).2⟩
        | .inr y => ⟨.inr (c₂ (y, r)).1, (hR _).mpr (c₂ (y, r)).2⟩
      invFun := fun ⟨u, hu⟩ =>
        match u with
        | .inl u₁ => let p := c₁.symm ⟨u₁, (hL u₁).mp hu⟩; (.inl p.1, p.2)
        | .inr u₂ => let q := c₂.symm ⟨u₂, (hR u₂).mp hu⟩; (.inr q.1, q.2)
      left_inv := fun ⟨z, r⟩ => by
        cases z with
        | inl x =>
          dsimp only
          have heq : (⟨(c₁ (x, r)).1, (hL _).mp ((hL _).mpr (c₁ (x, r)).2)⟩ : W₁) = c₁ (x, r) := Subtype.ext rfl
          rw [heq, c₁.symm_apply_apply]
        | inr y =>
          dsimp only
          have heq : (⟨(c₂ (y, r)).1, (hR _).mp ((hR _).mpr (c₂ (y, r)).2)⟩ : W₂) = c₂ (y, r) := Subtype.ext rfl
          rw [heq, c₂.symm_apply_apply]
      right_inv := fun ⟨u, hu⟩ => by
        cases u with
        | inl u₁ =>
          dsimp only
          exact Subtype.ext (congrArg (fun z : W₁ => (Sum.inl z.1 : U₁ ⊕ U₂)) (c₁.apply_symm_apply ⟨u₁, (hL u₁).mp hu⟩))
        | inr u₂ =>
          dsimp only
          exact Subtype.ext (congrArg (fun z : W₂ => (Sum.inr z.1 : U₁ ⊕ U₂)) (c₂.apply_symm_apply ⟨u₂, (hR u₂).mp hu⟩)) }
  contMDiff_toFun := by
    refine contMDiff_opens_mk ?_
    rintro ⟨x | y, r⟩
    · refine ContMDiffAt.congr_of_eventuallyEq
        (f := fun p : (M₁ ⊕ M₂) × I => (Sum.inl (c₁ (Sum.elim id (fun _ => x) p.1, p.2)).1 : U₁ ⊕ U₂)) ?_ ?_
      · have h1 : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
            (fun p : (M₁ ⊕ M₂) × I => (Sum.elim id (fun _ => x) p.1, p.2)) :=
          ((contMDiff_id.sumElim contMDiff_const).comp contMDiff_fst).prodMk contMDiff_snd
        exact (ContMDiff.inl.comp (contMDiff_subtype_val.comp (c₁.contMDiff.comp h1))).contMDiffAt
      · filter_upwards [(isOpen_range_inl.preimage continuous_fst).mem_nhds ⟨x, rfl⟩] with p hp
        rcases hp with ⟨a, ha⟩; cases p with | mk z s => dsimp at ha; subst ha; rfl
    · refine ContMDiffAt.congr_of_eventuallyEq
        (f := fun p : (M₁ ⊕ M₂) × I => (Sum.inr (c₂ (Sum.elim (fun _ => y) id p.1, p.2)).1 : U₁ ⊕ U₂)) ?_ ?_
      · have h1 : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
            (fun p : (M₁ ⊕ M₂) × I => (Sum.elim (fun _ => y) id p.1, p.2)) :=
          ((contMDiff_const.sumElim contMDiff_id).comp contMDiff_fst).prodMk contMDiff_snd
        exact (ContMDiff.inr.comp (contMDiff_subtype_val.comp (c₂.contMDiff.comp h1))).contMDiffAt
      · filter_upwards [(isOpen_range_inr.preimage continuous_fst).mem_nhds ⟨y, rfl⟩] with p hp
        rcases hp with ⟨b, hb⟩; cases p with | mk z s => dsimp at hb; subst hb; rfl
  contMDiff_invFun := by
    rintro ⟨u₁ | u₂, hu⟩
    · have hu₁ : u₁ ∈ W₁ := (hL u₁).mp hu
      have hopen : IsOpen {z : W | z.1 ∈ Set.range (Sum.inl : U₁ → U₁ ⊕ U₂)} :=
        isOpen_range_inl.preimage continuous_subtype_val
      let g : W → U₁ := fun z => Sum.elim id (fun _ => u₁) z.1
      have hg : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ g :=
        (contMDiff_id.sumElim contMDiff_const).comp contMDiff_subtype_val
      have hopen2 : IsOpen {z : W | g z ∈ W₁} := W₁.isOpen.preimage hg.continuous
      let V : Opens W := ⟨{z : W | z.1 ∈ Set.range (Sum.inl : U₁ → U₁ ⊕ U₂)} ∩ {z : W | g z ∈ W₁},
        hopen.inter hopen2⟩
      have hpt : (⟨.inl u₁, hu⟩ : W) ∈ V := ⟨⟨u₁, rfl⟩, hu₁⟩
      have hmap : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
          (fun v : V => (⟨g v.1, v.2.2⟩ : W₁)) ⟨⟨.inl u₁, hu⟩, hpt⟩ :=
        contMDiffAt_opens_mk (hg.contMDiffAt.comp _ contMDiff_subtype_val.contMDiffAt)
      have hcdV : ContMDiffAt (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
          (fun v : V => let p := c₁.symm ⟨g v.1, v.2.2⟩; ((Sum.inl p.1 : M₁ ⊕ M₂), p.2)) ⟨⟨.inl u₁, hu⟩, hpt⟩ :=
        (((ContMDiff.inl (I := 𝓡 n) (M' := M₂)).comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt.comp _
          (c₁.symm.contMDiff.contMDiffAt.comp _ hmap)
      let back : W → V := fun w => if hw : w ∈ V then ⟨w, hw⟩ else ⟨⟨.inl u₁, hu⟩, hpt⟩
      have hback : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ back ⟨.inl u₁, hu⟩ := by
        refine contMDiffAt_opens_mk (contMDiffAt_id.congr_of_eventuallyEq ?_)
        filter_upwards [V.isOpen.mem_nhds hpt] with w hw
        have hw' : w ∈ V := hw
        change (if h' : w ∈ V then (⟨w, h'⟩ : V) else ⟨⟨.inl u₁, hu⟩, hpt⟩).1 = w
        rw [dif_pos hw']
      have hback_pt : back ⟨.inl u₁, hu⟩ = ⟨⟨.inl u₁, hu⟩, hpt⟩ := dif_pos hpt
      have hcdV' : ContMDiffAt (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
          (fun v : V => let p := c₁.symm ⟨g v.1, v.2.2⟩; ((Sum.inl p.1 : M₁ ⊕ M₂), p.2))
          (back ⟨.inl u₁, hu⟩) := hback_pt.symm ▸ hcdV
      refine (hcdV'.comp (⟨.inl u₁, hu⟩ : W) hback).congr_of_eventuallyEq ?_
      filter_upwards [V.isOpen.mem_nhds hpt] with ⟨z, hz⟩ hzv
      rcases hzv.1 with ⟨a, ha⟩; dsimp only at ha; subst ha
      have hzv' : (⟨.inl a, hz⟩ : W) ∈ V := hzv
      have hbk : back ⟨.inl a, hz⟩ = ⟨⟨.inl a, hz⟩, hzv'⟩ := dif_pos hzv'
      change (let p := c₁.symm ⟨a, (hL a).mp hz⟩; ((Sum.inl p.1 : M₁ ⊕ M₂), p.2)) =
        (let p := c₁.symm ⟨g (back ⟨.inl a, hz⟩).1, (back ⟨.inl a, hz⟩).2.2⟩; ((Sum.inl p.1 : M₁ ⊕ M₂), p.2))
      rw [hbk]
      have hsub : (⟨g ⟨.inl a, hz⟩, hzv'.2⟩ : W₁) = ⟨a, (hL a).mp hz⟩ := Subtype.ext rfl
      rw [hsub]
    · have hu₂ : u₂ ∈ W₂ := (hR u₂).mp hu
      have hopen : IsOpen {z : W | z.1 ∈ Set.range (Sum.inr : U₂ → U₁ ⊕ U₂)} :=
        isOpen_range_inr.preimage continuous_subtype_val
      let g : W → U₂ := fun z => Sum.elim (fun _ => u₂) id z.1
      have hg : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ g :=
        (contMDiff_const.sumElim contMDiff_id).comp contMDiff_subtype_val
      have hopen2 : IsOpen {z : W | g z ∈ W₂} := W₂.isOpen.preimage hg.continuous
      let V : Opens W := ⟨{z : W | z.1 ∈ Set.range (Sum.inr : U₂ → U₁ ⊕ U₂)} ∩ {z : W | g z ∈ W₂},
        hopen.inter hopen2⟩
      have hpt : (⟨.inr u₂, hu⟩ : W) ∈ V := ⟨⟨u₂, rfl⟩, hu₂⟩
      have hmap : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
          (fun v : V => (⟨g v.1, v.2.2⟩ : W₂)) ⟨⟨.inr u₂, hu⟩, hpt⟩ :=
        contMDiffAt_opens_mk (hg.contMDiffAt.comp _ contMDiff_subtype_val.contMDiffAt)
      have hcdV : ContMDiffAt (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
          (fun v : V => let q := c₂.symm ⟨g v.1, v.2.2⟩; ((Sum.inr q.1 : M₁ ⊕ M₂), q.2)) ⟨⟨.inr u₂, hu⟩, hpt⟩ :=
        (((ContMDiff.inr (I := 𝓡 n) (M := M₁)).comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt.comp _
          (c₂.symm.contMDiff.contMDiffAt.comp _ hmap)
      let back : W → V := fun w => if hw : w ∈ V then ⟨w, hw⟩ else ⟨⟨.inr u₂, hu⟩, hpt⟩
      have hback : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ back ⟨.inr u₂, hu⟩ := by
        refine contMDiffAt_opens_mk (contMDiffAt_id.congr_of_eventuallyEq ?_)
        filter_upwards [V.isOpen.mem_nhds hpt] with w hw
        have hw' : w ∈ V := hw
        change (if h' : w ∈ V then (⟨w, h'⟩ : V) else ⟨⟨.inr u₂, hu⟩, hpt⟩).1 = w
        rw [dif_pos hw']
      have hback_pt : back ⟨.inr u₂, hu⟩ = ⟨⟨.inr u₂, hu⟩, hpt⟩ := dif_pos hpt
      have hcdV' : ContMDiffAt (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
          (fun v : V => let q := c₂.symm ⟨g v.1, v.2.2⟩; ((Sum.inr q.1 : M₁ ⊕ M₂), q.2))
          (back ⟨.inr u₂, hu⟩) := hback_pt.symm ▸ hcdV
      refine (hcdV'.comp (⟨.inr u₂, hu⟩ : W) hback).congr_of_eventuallyEq ?_
      filter_upwards [V.isOpen.mem_nhds hpt] with ⟨z, hz⟩ hzv
      rcases hzv.1 with ⟨b, hb⟩; dsimp only at hb; subst hb
      have hzv' : (⟨.inr b, hz⟩ : W) ∈ V := hzv
      have hbk : back ⟨.inr b, hz⟩ = ⟨⟨.inr b, hz⟩, hzv'⟩ := dif_pos hzv'
      change (let q := c₂.symm ⟨b, (hR b).mp hz⟩; ((Sum.inr q.1 : M₁ ⊕ M₂), q.2)) =
        (let q := c₂.symm ⟨g (back ⟨.inr b, hz⟩).1, (back ⟨.inr b, hz⟩).2.2⟩; ((Sum.inr q.1 : M₁ ⊕ M₂), q.2))
      rw [hbk]
      have hsub : (⟨g ⟨.inr b, hz⟩, hzv'.2⟩ : W₂) = ⟨b, (hR b).mp hz⟩ := Subtype.ext rfl
      rw [hsub]

/-- Disjoint union of two collared `θ`-bordisms of the same height `L` and collar width `δ`
whose ambient embeddings in `ℝ^{n+k+1}` have disjoint images. -/
def ThetaBordism.disjointUnionSame {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s₁ s₂ t₁ t₂ : ThetaSingularManifold n k N hN θ X}
    (B₁ : ThetaBordism hN1 s₁ t₁) (B₂ : ThetaBordism hN1 s₂ t₂)
    (hL : B₁.L = B₂.L) (hδ : B₁.δ = B₂.δ)
    (hdisjU : ∀ z₁ z₂, B₁.E z₁ ≠ B₂.E z₂)
    (hdisjS : ∀ x₁ x₂, s₁.e x₁ ≠ s₂.e x₂) (hdisjT : ∀ y₁ y₂, t₁.e y₁ ≠ t₂.e y₂) :
    ThetaBordism hN1 (s₁.disjointSum s₂ hdisjS) (t₁.disjointSum t₂ hdisjT) := by
  rcases B₁ with ⟨L₁, hL₁, δ₁, hδ₁, hδlt₁, U₁, E₁, hE₁s, hE₁inj, hE₁imm, htau₁, hslab₁, lc₁, rc₁, lcE₁, rcE₁, F₁, lcF₁, rcF₁, lft₁, lcL₁, rcL₁⟩
  rcases B₂ with ⟨L₂, hL₂, δ₂, hδ₂, hδlt₂, U₂, E₂, hE₂s, hE₂inj, hE₂imm, htau₂, hslab₂, lc₂, rc₂, lcE₂, rcE₂, F₂, lcF₂, rcF₂, lft₂, lcL₂, rcL₂⟩
  dsimp only at hL hδ hdisjU
  subst hL; subst hδ
  let E : U₁ ⊕ U₂ → EuclideanSpace ℝ (Fin (n + k + 1)) := Sum.elim E₁ E₂
  have hE_smooth : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E := hE₁s.sumElim hE₂s
  have hE_imm : ∀ z : U₁ ⊕ U₂, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z) := by
    rintro (z₁ | z₂)
    · exact (mfderiv_sumElim_inl hE₁s hE₂s z₁).mpr (hE₁imm z₁)
    · exact (mfderiv_sumElim_inr hE₁s hE₂s z₂).mpr (hE₂imm z₂)
  let Wleft : Opens (U₁ ⊕ U₂) :=
    ⟨{z : U₁ ⊕ U₂ | E z (Fin.last (n + k)) < δ₁},
      isOpen_lt ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE_smooth.continuous) continuous_const⟩
  let Wright : Opens (U₁ ⊕ U₂) :=
    ⟨{z : U₁ ⊕ U₂ | L₁ - δ₁ < E z (Fin.last (n + k))},
      isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE_smooth.continuous)⟩
  let leftC := sumCollarDiffeo lc₁ lc₂ (W := Wleft) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  let rightC := sumCollarDiffeo rc₁ rc₂ (W := Wright) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  exact
    { L := L₁, L_pos := hL₁, δ := δ₁, δ_pos := hδ₁, δ_lt := hδlt₁
      U := U₁ ⊕ U₂, E := E, E_smooth := hE_smooth
      E_inj := by
        rintro (z₁ | z₂) (w₁ | w₂) h
        · exact congrArg Sum.inl (hE₁inj h)
        · exact absurd h (hdisjU z₁ w₂)
        · exact absurd h.symm (hdisjU w₁ z₂)
        · exact congrArg Sum.inr (hE₂inj h)
      E_imm := hE_imm
      tau_bounds := by
        rintro (z₁ | z₂)
        · exact htau₁ z₁
        · exact htau₂ z₂
      slab_compact := by
        have hEq : {z : U₁ ⊕ U₂ | 0 ≤ E z (Fin.last (n + k)) ∧ E z (Fin.last (n + k)) ≤ L₁} =
            Sum.inl '' {z : U₁ | 0 ≤ E₁ z (Fin.last (n + k)) ∧ E₁ z (Fin.last (n + k)) ≤ L₁} ∪
            Sum.inr '' {z : U₂ | 0 ≤ E₂ z (Fin.last (n + k)) ∧ E₂ z (Fin.last (n + k)) ≤ L₁} := by
          ext z; cases z <;> simp [E]
        rw [hEq]
        exact (hslab₁.image continuous_inl).union (hslab₂.image continuous_inr)
      F := ⟨Sum.elim F₁ F₂, F₁.continuous.sumElim F₂.continuous⟩
      leftCollar := leftC, rightCollar := rightC
      leftCollar_E := by rintro (x | y) r; exacts [lcE₁ x r, lcE₂ y r]
      rightCollar_E := by rintro (x | y) r; exacts [rcE₁ x r, rcE₂ y r]
      leftCollar_F := by rintro (x | y) r; exacts [lcF₁ x r, lcF₂ y r]
      rightCollar_F := by rintro (x | y) r; exacts [rcF₁ x r, rcF₂ y r]
      lift := ⟨⟨Sum.elim lft₁.lift lft₂.lift, lft₁.lift.continuous.sumElim lft₂.lift.continuous⟩, by
        rintro (z₁ | z₂)
        · change θ.map (lft₁.lift z₁) = bordismNormalGaussMap n E hE_imm hN1 (.inl z₁)
          rw [lft₁.map_lift]
          exact (bordismNormalGaussMap_eq_of_normalSubspace_eq hE_imm hE₁imm hN1
            (normalSubspace_sumElim_inl hE₁s hE₂s z₁)).symm
        · change θ.map (lft₂.lift z₂) = bordismNormalGaussMap n E hE_imm hN1 (.inr z₂)
          rw [lft₂.map_lift]
          exact (bordismNormalGaussMap_eq_of_normalSubspace_eq hE_imm hE₂imm hN1
            (normalSubspace_sumElim_inr hE₁s hE₂s z₂)).symm⟩
      leftCollar_lift := by rintro (x | y) r; exacts [lcL₁ x r, lcL₂ y r]
      rightCollar_lift := by rintro (x | y) r; exacts [rcL₁ x r, rcL₂ y r] }

end DisjointUnion

/-! ### 3. Cylinder-plus-translation and horizontal sliding -/

section Sliding

lemma cylOfLength_E_coord {n k N : ℕ} {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (L : ℝ) (hL : 0 < L) (s : ThetaSingularManifold n k N hN θ X)
    (i : Fin (n + k)) (z : (ThetaBordism.cylOfLength hN1 L hL s).U) :
    ∃ x : s.M, ((ThetaBordism.cylOfLength hN1 L hL s).E z) i.castSucc = (s.e x) i := by
  unfold ThetaBordism.cylOfLength ThetaBordism.ofDiffeomorphWithHeight
  exact ⟨z.1.1, snocVec_castSucc _ _ _⟩

lemma cylOfLength_L {n k N : ℕ} {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (L : ℝ) (hL : 0 < L) (s : ThetaSingularManifold n k N hN θ X) :
    (ThetaBordism.cylOfLength hN1 L hL s).L = L := rfl

private lemma cylUnionOfCoordSep {n k N : ℕ} {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s₁ s₂ t₂ : ThetaSingularManifold n k N hN θ X}
    (B₂ : ThetaBordism hN1 s₂ t₂) (i : Fin (n + k))
    (hB₂ : ∀ z : B₂.U, ∃ x : s₂.M, (B₂.E z) i.castSucc = (s₂.e x) i)
    (hsep : ∀ x₁ x₂, (s₁.e x₁) i ≠ (s₂.e x₂) i)
    (hdisjT : ∀ x₁ y₂, s₁.e x₁ ≠ t₂.e y₂) :
    Nonempty (ThetaBordism hN1
      (s₁.disjointSum s₂ (fun x₁ x₂ h => hsep x₁ x₂ (congrArg (fun v => v i) h)))
      (s₁.disjointSum t₂ hdisjT)) := by
  let B₁ := ThetaBordism.cylOfLength hN1 B₂.L B₂.L_pos s₁
  let δ' := min B₁.δ B₂.δ
  have hδ'0 : 0 < δ' := lt_min B₁.δ_pos B₂.δ_pos
  have hL : (B₁.shrinkDelta δ' hδ'0 (min_le_left _ _)).L = (B₂.shrinkDelta δ' hδ'0 (min_le_right _ _)).L :=
    (B₁.shrinkDelta_L _ _ _).trans ((cylOfLength_L hN1 B₂.L B₂.L_pos s₁).trans (B₂.shrinkDelta_L _ _ _).symm)
  have hδ : (B₁.shrinkDelta δ' hδ'0 (min_le_left _ _)).δ = (B₂.shrinkDelta δ' hδ'0 (min_le_right _ _)).δ :=
    (B₁.shrinkDelta_δ _ _ _).trans (B₂.shrinkDelta_δ _ _ _).symm
  exact ⟨ThetaBordism.disjointUnionSame
    (B₁.shrinkDelta δ' hδ'0 (min_le_left _ _))
    (B₂.shrinkDelta δ' hδ'0 (min_le_right _ _))
    hL hδ
    (fun z₁ z₂ hEq => by
      obtain ⟨w₁, hw₁⟩ := B₁.shrinkDelta_E_mem δ' hδ'0 (min_le_left _ _) z₁
      obtain ⟨w₂, hw₂⟩ := B₂.shrinkDelta_E_mem δ' hδ'0 (min_le_right _ _) z₂
      obtain ⟨x₁, hx₁⟩ := cylOfLength_E_coord hN1 B₂.L B₂.L_pos s₁ i w₁
      obtain ⟨x₂, hx₂⟩ := hB₂ w₂
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v i.castSucc) hEq
      rw [hw₁, hw₂, hx₁, hx₂] at hi
      exact hsep x₁ x₂ hi) _ hdisjT⟩

/-- Translate `s₂` along axis `j` by `d` while keeping `s₁` fixed on a cylinder, whenever `s₁` and
`s₂` are separated in some perpendicular coordinate `i ≠ j`. -/
theorem ThetaBordism.cylUnionAxisTranslate {n k N : ℕ} {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (s₁ s₂ : ThetaSingularManifold n k N hN θ X)
    (j : Fin (n + k)) (d : ℝ) (i : Fin (n + k)) (hne : i ≠ j)
    (hsep : ∀ x₁ x₂, (s₁.e x₁) i ≠ (s₂.e x₂) i) :
    Nonempty (ThetaBordism hN1
      (s₁.disjointSum s₂ (fun x₁ x₂ h => hsep x₁ x₂ (congrArg (fun v => v i) h)))
      (s₁.disjointSum (s₂.shift (d • EuclideanSpace.single j 1)) (fun x₁ x₂ h => by
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v i) h
        simp only [ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          hne, ↓reduceIte, smul_eq_mul, mul_zero, add_zero] at hi
        exact hsep x₁ x₂ hi))) :=
  cylUnionOfCoordSep hN1 (axisTranslateBordism (hN1 := hN1) j d s₂) i
    (axisTranslateBordism_E_coord_ne (hN1 := hN1) j d s₂ hne) hsep _

end Sliding

end SymmetryPhysics.Topology.GeometricBordism.Theta
