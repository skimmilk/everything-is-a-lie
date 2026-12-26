/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismExcisionTools

/-!
# Zero-Dimensional Bordism Excision and Regular-Level Smoothness Helpers

Defines the excision homomorphism `bordismExcisionMap` for all dimensions `n : ℕ`, proves
zero-dimensional excision (`bordismExcision_zero_bijective`), and provides reusable smoothness
transfer lemmas for `ClosedAsHalf` and regular level sets equipped with a `TwoSidedCollarData`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism

/-- The excision homomorphism `𝔑_n(X \ U, A \ U) →+ 𝔑_n(X, A)` induced by pair inclusion. -/
def bordismExcisionMap (n : ℕ) (X : Type) [TopologicalSpace X] (A U : Set X) :
    UnorientedRelBordismGroup n (↥(Uᶜ)) (Subtype.val ⁻¹' A) →+ UnorientedRelBordismGroup n X A :=
  relBordismMap n ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hx ↦ hx)

namespace RelBordismAux

/-! ### 1. Interior Collar Points and Regular-Level / `ClosedAsHalf` Smoothness -/

section SmoothHelpers

lemma collar_val_notMem_bdy_of_pos {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    [TopologicalSpace M] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
    (c : BoundaryCollar (𝓡 d) ∞ N M) {p : collarOpen N} (hp : 0 < p.1.2.1 0) :
    c.val p ∉ ((𝓡 d).prod (𝓡∂ 1)).boundary M := by
  intro hb
  have hb_open : (⟨c.val p, c.val_mem_target p⟩ : c.targetOpen) ∈
      ((𝓡 d).prod (𝓡∂ 1)).boundary c.targetOpen := by
    change ((𝓡 d).prod (𝓡∂ 1)).IsBoundaryPoint (⟨c.val p, c.val_mem_target p⟩ : c.targetOpen)
    change ((𝓡 d).prod (𝓡∂ 1)).IsBoundaryPoint (c.val p) at hb
    rw [isBoundaryPoint_iff_chart_snd_eq_zero (chart_mem_atlas _ _) (mem_chart_source _ _)] at hb ⊢
    exact hb
  have hb_col : p ∈ ((𝓡 d).prod (𝓡∂ 1)).boundary (collarOpen N) := by
    have hpre := c.toDiffeomorph.symm.image_boundary (n := ∞) enatTop_ne_zero
    rw [← c.toDiffeomorph.symm_apply_apply p, ← hpre]
    exact ⟨⟨c.val p, c.val_mem_target p⟩, hb_open, rfl⟩
  have hb_prod : ((𝓡 d).prod (𝓡∂ 1)).IsBoundaryPoint p.1 := by
    change ((𝓡 d).prod (𝓡∂ 1)).IsBoundaryPoint p at hb_col
    rw [isBoundaryPoint_iff_chart_snd_eq_zero (chart_mem_atlas _ _) (mem_chart_source _ _)] at hb_col ⊢
    exact hb_col
  rw [isBoundaryPoint_iff_chart_snd_eq_zero (chart_mem_atlas _ p.1) (mem_chart_source _ p.1)] at hb_prod
  change p.1.2 = 0 at hb_prod
  rw [hb_prod] at hp; exact lt_irrefl 0 hp

lemma contMDiff_into_closedAsHalf_iff {d : ℕ} {E' H' Q M : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold I' ∞ Q]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M] [IsManifold (𝓡 (d + 1)) ∞ M]
    {h : Q → ClosedAsHalf d M} :
    ContMDiff I' ((𝓡 d).prod (𝓡∂ 1)) ∞ h ↔ ContMDiff I' (𝓡 (d + 1)) ∞ (fun q ↦ (h q).val) := by
  rw [← EmptyBdyClosed.contMDiff_to_iff (hbdy := ClosedAsHalf.boundary_eq_empty (d := d) (M := M))]
  exact ⟨fun hh ↦ (ClosedAsHalf.equivSelf (d := d) (M := M)).contMDiff.comp hh,
    fun hh ↦ (ClosedAsHalf.equivSelf (d := d) (M := M)).symm.contMDiff.comp hh⟩

lemma contMDiff_from_closedAsHalf_iff {d : ℕ} {E' H' Q M : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold I' ∞ Q]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M] [IsManifold (𝓡 (d + 1)) ∞ M]
    {h : ClosedAsHalf d M → Q} :
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) I' ∞ h ↔ ContMDiff (𝓡 (d + 1)) I' ∞ (fun m : M ↦ h ⟨m⟩) := by
  have hiff := EmptyBdyClosed.contMDiff_from_iff (I' := I')
    (hbdy := ClosedAsHalf.boundary_eq_empty (d := d) (M := M)) (g := fun p ↦ h p.val)
  rw [← hiff]
  exact ⟨fun hh ↦ hh.comp (ClosedAsHalf.equivSelf (d := d) (M := M)).symm.contMDiff,
    fun hh ↦ hh.comp (ClosedAsHalf.equivSelf (d := d) (M := M)).contMDiff⟩

/-- Smoothness of a map into a regular level set `S` equipped with a two-sided collar `D` in `W`
is equivalent to smoothness of the ambient map into `W`. -/
lemma contMDiff_into_twoSidedSeam_iff {d : ℕ} {E' H' Q : Type*} {S W : Type}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold I' ∞ Q]
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S]
    [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]
    (D : TwoSidedCollarData d S W) {ι : S → W}
    (hι : ∀ p : S, (D.ψ ⟨(p, mkHalfClamped 1), by
      change 0 < (mkHalfClamped 1).1 0 ∧ (mkHalfClamped 1).1 0 < 2
      simp [mkHalfClamped_val_zero]⟩).1 = ι p)
    {h : Q → S} :
    ContMDiff I' (𝓡 d) ∞ h ↔ ContMDiff I' ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun q ↦ ι (h q)) := by
  have h1mem : ∀ p : S, (p, mkHalfClamped 1) ∈ seamOpen S := fun p ↦ by
    change 0 < (mkHalfClamped 1).1 0 ∧ (mkHalfClamped 1).1 0 < 2; simp [mkHalfClamped_val_zero]
  constructor
  · intro hh
    have htoSeam : ContMDiff I' ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun q : Q ↦ (⟨(h q, mkHalfClamped 1), h1mem (h q)⟩ : seamOpen S)) := by
      rw [BoundaryCollar.contMDiff_opens_iff]; exact hh.prodMk contMDiff_const
    exact (contMDiff_subtype_val.comp (D.ψ.contMDiff.comp htoSeam)).congr fun q ↦ (hι (h q)).symm
  · intro hW
    have hmemU : ∀ q : Q, ι (h q) ∈ D.U := fun q ↦ hι (h q) ▸ (D.ψ ⟨(h q, mkHalfClamped 1), h1mem (h q)⟩).2
    have htoU : ContMDiff I' ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun q : Q ↦ (⟨ι (h q), hmemU q⟩ : D.U)) :=
      BoundaryCollar.contMDiff_opens_iff.mpr hW
    have hcomp := contMDiff_fst.comp (contMDiff_subtype_val.comp (D.ψ.symm.contMDiff.comp htoU))
    refine hcomp.congr fun q ↦ ?_
    have hEq : (⟨ι (h q), hmemU q⟩ : D.U) = D.ψ ⟨(h q, mkHalfClamped 1), h1mem (h q)⟩ :=
      Subtype.ext (hι (h q)).symm
    change h q = (D.ψ.symm ⟨ι (h q), hmemU q⟩).1.1
    rw [hEq, D.ψ.symm_apply_apply]

end SmoothHelpers

/-! ### 2. Zero-Dimensional Manifolds and Excision at `n = 0` -/

section ZeroDimExcision

lemma discreteTopology_zero_manifold {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] : DiscreteTopology M := by
  rw [discreteTopology_iff_isOpen_singleton]; intro x
  have hsrc : (chartAt (EuclideanSpace ℝ (Fin 0)) x).source = {x} := Set.ext fun y ↦
    ⟨fun hy ↦ (chartAt _ x).injOn hy (mem_chart_source _ x) (Subsingleton.elim _ _),
     fun hy ↦ by rw [mem_singleton_iff.mp hy]; exact mem_chart_source _ x⟩
  exact hsrc ▸ (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source

lemma contMDiff_from_zero {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    (g : M → N) : ContMDiff (𝓡 0) I' ∞ g := by
  have _ := discreteTopology_zero_manifold (M := M)
  intro x; rw [contMDiffAt_iff]
  refine ⟨continuous_of_discreteTopology.continuousAt, contDiffWithinAt_const.congr (fun v _ ↦ ?_) rfl⟩
  have hv : v = extChartAt (𝓡 0) x x := Subsingleton.elim _ _
  rw [hv]

/-- Every bijection between smooth `0`-manifolds is a `C^∞` diffeomorphism. -/
def diffeoOfEquivZero {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] (e : M ≃ N) :
    Diffeomorph (𝓡 0) (𝓡 0) M N ∞ where
  toEquiv := e
  contMDiff_toFun := contMDiff_from_zero e
  contMDiff_invFun := contMDiff_from_zero e.symm

/-- Split a compact smooth `0`-manifold into clopen submanifolds `{x | P x}` and `{x | ¬ P x}`. -/
def splitZeroSingular {X : Type} [TopologicalSpace X] (s : HausdorffSingularManifold.{0} X ∞ (𝓡 0))
    (P : Set s.M) :
    HausdorffSingularManifold.{0} X ∞ (𝓡 0) × HausdorffSingularManifold.{0} X ∞ (𝓡 0) :=
  letI := discreteTopology_zero_manifold (M := s.M)
  let U₁ : Opens s.M := ⟨P, isOpen_discrete P⟩
  let U₂ : Opens s.M := ⟨Pᶜ, isOpen_discrete Pᶜ⟩
  haveI : CompactSpace U₁ := isCompact_iff_compactSpace.mp (isClosed_discrete P).isCompact
  haveI : CompactSpace U₂ := isCompact_iff_compactSpace.mp (isClosed_discrete Pᶜ).isCompact
  (⟨U₁, s.f ∘ Subtype.val, s.hf.comp continuous_subtype_val⟩,
   ⟨U₂, s.f ∘ Subtype.val, s.hf.comp continuous_subtype_val⟩)

lemma splitZeroSingular_eq {X : Type} [TopologicalSpace X]
    (s : HausdorffSingularManifold.{0} X ∞ (𝓡 0)) (P : Set s.M) :
    (UnorientedBordismGroupK.mk s : UnorientedBordismGroup 0 X) =
      UnorientedBordismGroupK.mk (splitZeroSingular s P).1 +
        UnorientedBordismGroupK.mk (splitZeroSingular s P).2 := by
  have _ := discreteTopology_zero_manifold (M := s.M)
  let e : s.M ≃ (splitZeroSingular s P).1.M ⊕ (splitZeroSingular s P).2.M :=
    { toFun := fun x ↦ if hx : x ∈ P then .inl ⟨x, hx⟩ else .inr ⟨x, hx⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun
        | .inl ⟨x, hx⟩ => by dsimp only; exact dif_pos hx
        | .inr ⟨x, hx⟩ => by dsimp only; exact dif_neg hx }
  exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph (diffeoOfEquivZero e) fun x ↦ by
    change Sum.elim (s.f ∘ Subtype.val) (s.f ∘ Subtype.val) (e x) = s.f x
    dsimp only [e, Equiv.coe_fn_mk]; split_ifs <;> rfl⟩

lemma bordismExcision_zero_surjective {X : Type} [TopologicalSpace X] {A U : Set X}
    (hU : closure U ⊆ interior A) : Function.Surjective (bordismExcisionMap 0 X A U) := by
  intro y; refine Quotient.inductionOn' y fun s ↦ ?_
  let s₁ := (splitZeroSingular s (s.f ⁻¹' Uᶜ)).1
  let s₂ := (splitZeroSingular s (s.f ⁻¹' Uᶜ)).2
  let s₁' : HausdorffSingularManifold.{0} (↥(Uᶜ)) ∞ (𝓡 0) :=
    ⟨s₁.M, fun x ↦ ⟨s.f x.1, x.2⟩, s₁.hf.subtype_mk _⟩
  let V : HausdorffSingularManifold.{0} (↥A) ∞ (𝓡 0) :=
    ⟨s₂.M, fun x ↦ ⟨s.f x.1, interior_subset (hU (subset_closure (not_not.mp x.2)))⟩, s₂.hf.subtype_mk _⟩
  refine ⟨UnorientedRelBordismGroup.mk s₁', Quotient.sound ⟨V, ?_⟩⟩
  change (UnorientedBordismGroupK.mk (s₁'.map continuous_subtype_val) : UnorientedBordismGroup 0 X) +
    UnorientedBordismGroupK.mk s = UnorientedBordismGroupK.mk (V.map continuous_subtype_val)
  have h1 : (UnorientedBordismGroupK.mk (s₁'.map continuous_subtype_val) : UnorientedBordismGroup 0 X) =
      UnorientedBordismGroupK.mk s₁ :=
    Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 0) _ ∞) (fun _ ↦ rfl)⟩
  have h2 : (UnorientedBordismGroupK.mk (V.map continuous_subtype_val) : UnorientedBordismGroup 0 X) =
      UnorientedBordismGroupK.mk s₂ :=
    Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 0) _ ∞) (fun _ ↦ rfl)⟩
  rw [h1, h2, splitZeroSingular_eq s (s.f ⁻¹' Uᶜ), ← add_assoc,
    UnorientedBordismGroupK.add_self_eq_zero, zero_add]

private lemma zero_bordism_of_collar_split {X : Type} [TopologicalSpace X] {A U : Set X}
    (s₁ : HausdorffSingularManifold.{0} (↥(Uᶜ)) ∞ (𝓡 0))
    {S W' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) S] [IsManifold (𝓡 0) ∞ S]
    [CompactSpace S] [T2Space S]
    [TopologicalSpace W'] [T2Space W'] [CompactSpace W']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) W']
    [IsManifold ((𝓡 0).prod (𝓡∂ 1)) ∞ W']
    (cS : BoundaryCollar (𝓡 0) ∞ S W') (hcS : Set.range cS.bdy = ((𝓡 0).prod (𝓡∂ 1)).boundary W')
    (F : W' → ↥(Uᶜ)) (hF : Continuous F)
    {V' : Type} [TopologicalSpace V'] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) V'] [IsManifold (𝓡 0) ∞ V']
    [CompactSpace V'] [T2Space V']
    (φS : Diffeomorph (𝓡 0) (𝓡 0) (s₁.M ⊕ V') S ∞)
    (gV' : V' → ↥(Subtype.val ⁻¹' A : Set ↥(Uᶜ))) (hgV' : Continuous gV')
    (hL : ∀ x : s₁.M, F (cS.bdy (φS (.inl x))) = s₁.f x)
    (hR : ∀ y : V', F (cS.bdy (φS (.inr y))) = (gV' y).1) :
    (UnorientedRelBordismGroup.mk s₁ : UnorientedRelBordismGroup 0 (↥(Uᶜ)) (Subtype.val ⁻¹' A)) = 0 := by
  let V'_sm : HausdorffSingularManifold.{0} (↥(Subtype.val ⁻¹' A : Set ↥(Uᶜ))) ∞ (𝓡 0) := ⟨V', gV', hgV'⟩
  let cW' := cS.preComp φS
  have hcW'_bdy : Set.range cW'.bdy = ((𝓡 0).prod (𝓡∂ 1)).boundary W' :=
    (range_preComp_bdy cS φS).trans hcS
  refine Quotient.sound ⟨V'_sm, ?_⟩
  have h0' : (UnorientedBordismGroupK.mk (HausdorffSingularManifold.empty (↥(Uᶜ)) PEmpty (𝓡 0)) :
      UnorientedBordismGroup 0 (↥(Uᶜ))) = 0 :=
    Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 0) PEmpty ∞) (fun e ↦ e.elim)⟩
  rw [h0', add_zero]
  refine Quotient.sound ⟨{
    W := W', F := F, hF := hF
    leftCollar := cW'.splitSumLeft, rightCollar := cW'.splitSumRight
    disjoint_collars := cW'.disjoint_splitSum
    boundary_eq := by
      rw [← hcW'_bdy]; ext w; constructor
      · rintro ⟨x | y, rfl⟩; exact Or.inl ⟨x, rfl⟩; exact Or.inr ⟨y, rfl⟩
      · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩); exact ⟨.inl x, rfl⟩; exact ⟨.inr y, rfl⟩
    left_compat := fun x ↦ hL x
    right_compat := fun y ↦ hR y }⟩

private lemma zero_split_regularLevel {X : Type} [TopologicalSpace X] {A U : Set X}
    {s₁ : HausdorffSingularManifold.{0} (↥(Uᶜ)) ∞ (𝓡 0)}
    {V : HausdorffSingularManifold.{0} (↥A) ∞ (𝓡 0)}
    (B : SmoothBordism (s₁.map continuous_subtype_val) (V.map continuous_subtype_val))
    {ρ : B.W → ℝ} {O₁ O₂ K₁ K₂ : Set B.W}
    (hK₁O₁ : K₁ ⊆ O₁) (hK₂O₂ : K₂ ⊆ O₂) (hρO₁ : ∀ x ∈ O₁, ρ x = 0) (hρO₂ : ∀ x ∈ O₂, ρ x = 1)
    (hK₁_eq : K₁ = (B.F ∘ collarRetract (B.leftCollar.sumDisjoint B.rightCollar B.disjoint_collars)) ⁻¹' closure U)
    (hK₂_eq : K₂ = ((B.F ∘ collarRetract (B.leftCollar.sumDisjoint B.rightCollar B.disjoint_collars)) ⁻¹' (interior A)ᶜ \
      (shrinkCollar (B.leftCollar.sumDisjoint B.rightCollar B.disjoint_collars) (1 / 8) (by norm_num) (by norm_num)).target) ∪
      collarSlab B.leftCollar (1 / 8))
    (hnotK₂_A : ∀ w ∉ K₂, (B.F ∘ collarRetract (B.leftCollar.sumDisjoint B.rightCollar B.disjoint_collars)) w ∈ A)
    {c₀ s₀ : ℝ} (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) (hs₀ : s₀ ∈ Ioo ((1 : ℝ) / 32) (1 / 16))
    (hstep_s₀ : smoothStep (1 / 32) (1 / 16) s₀ = c₀)
    (hstep_uniq : ∀ s : ℝ, smoothStep (1 / 32) (1 / 16) s = c₀ ↔ s = s₀)
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) S] [IsManifold (𝓡 0) ∞ S]
    [CompactSpace S] [T2Space S]
    (ιS : S → B.W) (hιS_cont : Continuous ιS) (hιS_inj : Function.Injective ιS)
    (hS_G : ∀ p : S, collarStep (B.leftCollar.sumDisjoint B.rightCollar B.disjoint_collars) (ιS p) * ρ (ιS p) = c₀)
    (hS_surj : ∀ w : B.W, w ∉ ((𝓡 0).prod (𝓡∂ 1)).boundary B.W →
      collarStep (B.leftCollar.sumDisjoint B.rightCollar B.disjoint_collars) w * ρ w = c₀ → ∃ p : S, ιS p = w)
    (D_W : TwoSidedCollarData 0 S B.W)
    (hPhi : D_W.P_hi = {w | c₀ ≤ collarStep (B.leftCollar.sumDisjoint B.rightCollar B.disjoint_collars) w * ρ w})
    (hDψ : ∀ p : S, (D_W.ψ ⟨(p, mkHalfClamped 1), by
      change 0 < (mkHalfClamped 1).1 0 ∧ (mkHalfClamped 1).1 0 < 2; simp [mkHalfClamped_val_zero]⟩).1 = ιS p) :
    (UnorientedRelBordismGroup.mk s₁ : UnorientedRelBordismGroup 0 (↥(Uᶜ)) (Subtype.val ⁻¹' A)) = 0 := by
  let cW := B.leftCollar.sumDisjoint B.rightCollar B.disjoint_collars
  have hcW_bdy : Set.range cW.bdy = ((𝓡 0).prod (𝓡∂ 1)).boundary B.W := by
    rw [B.boundary_eq]; ext w; constructor
    · rintro ⟨q | r, rfl⟩; exact Or.inl ⟨q, rfl⟩; exact Or.inr ⟨r, rfl⟩
    · rintro (⟨q, rfl⟩ | ⟨r, rfl⟩); exact ⟨.inl q, rfl⟩; exact ⟨.inr r, rfl⟩
  let F' : B.W → X := B.F ∘ collarRetract cW
  have hF' : Continuous F' := B.hF.comp (continuous_collarRetract cW)
  let c18 := shrinkCollar cW (1 / 8) (by norm_num) (by norm_num)
  let cL18 := shrinkCollar B.leftCollar (1 / 8) (by norm_num) (by norm_num)
  let W' := CutHi D_W
  have hW'_ge : ∀ w : W', c₀ ≤ collarStep cW w.val * ρ w.val := fun w ↦ by simpa [W', hPhi] using w.mem
  have hW'_notK₁ : ∀ w : W', w.val ∉ K₁ := fun w hK ↦ by
    have hρ0 : ρ w.val = 0 := hρO₁ w.val (hK₁O₁ hK)
    linarith [hW'_ge w, hc₀.1, show collarStep cW w.val * ρ w.val = 0 by rw [hρ0, mul_zero]]
  have hW'_bdy : Set.range (CutHi.collar D_W).bdy = ((𝓡 0).prod (𝓡∂ 1)).boundary W' := by
    rw [CutHi.boundary_eq D_W]; ext w; simp only [mem_union, mem_ofPred_eq]
    exact ⟨Or.inl, fun h ↦ h.elim id fun hb ↦ by
      rw [← hcW_bdy] at hb; rcases hb with ⟨q, hq⟩
      have hG0 : collarStep cW w.val * ρ w.val = 0 := by
        rw [← hq, collarStep_eq_zero_of_le cW (bdy_mem_collarSlab cW (by norm_num) q), zero_mul]
      linarith [hW'_ge w, hc₀.1]⟩
  have _ := discreteTopology_zero_manifold (M := S)
  let P_S : Set S := {p | ιS p ∈ cL18.target}
  let U_V' : Opens S := ⟨P_Sᶜ, isOpen_discrete P_Sᶜ⟩
  have _ : CompactSpace U_V' := isCompact_iff_compactSpace.mp (isClosed_discrete P_Sᶜ).isCompact
  have hstep_val : ∀ (p : collarOpen (s₁.M ⊕ V.M)),
      collarStep cW (cW.val p) = smoothStep (1 / 32) (1 / 16) (p.1.2.1 0) := fun p ↦ by
    unfold collarStep; rw [dif_pos (cW.val_mem_target p), cW.symmVal_val p]
  have hs₀_mem : ∀ x : s₁.M, (x, mkHalfClamped s₀) ∈ collarOpen s₁.M := fun x ↦ by
    change (mkHalfClamped s₀).1 0 < 1; rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; linarith [hs₀.2]
  have hs₀_pos : 0 < (mkHalfClamped s₀).1 0 := by
    rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; linarith [hs₀.1]
  have hemb_ex : ∀ x : s₁.M, ∃ p : S, ιS p = B.leftCollar.val ⟨(x, mkHalfClamped s₀), hs₀_mem x⟩ := fun x ↦ by
    refine hS_surj _ (collar_val_notMem_bdy_of_pos B.leftCollar hs₀_pos) ?_
    have hw_slab : B.leftCollar.val ⟨(x, mkHalfClamped s₀), hs₀_mem x⟩ ∈ collarSlab B.leftCollar (1 / 8) :=
      ⟨B.leftCollar.val_mem_target _, by
        rw [B.leftCollar.symmVal_val, mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; linarith [hs₀.2]⟩
    have hK₂m : B.leftCollar.val ⟨(x, mkHalfClamped s₀), hs₀_mem x⟩ ∈ K₂ := hK₂_eq ▸ Or.inr hw_slab
    change collarStep cW (cW.val ⟨(.inl x, mkHalfClamped s₀), hs₀_mem x⟩) * ρ _ = c₀
    rw [hρO₂ _ (hK₂O₂ hK₂m), mul_one, hstep_val, mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]
    exact hstep_s₀
  let embM₁ : s₁.M → S := fun x ↦ Classical.choose (hemb_ex x)
  have hemb_val : ∀ x : s₁.M, ιS (embM₁ x) = B.leftCollar.val ⟨(x, mkHalfClamped s₀), hs₀_mem x⟩ :=
    fun x ↦ Classical.choose_spec (hemb_ex x)
  have hembM₁_mem : ∀ x : s₁.M, embM₁ x ∈ P_S := fun x ↦ by
    change ιS (embM₁ x) ∈ cL18.target; rw [hemb_val x]
    exact ⟨B.leftCollar.val_mem_target _, by
      rw [B.leftCollar.symmVal_val, mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; linarith [hs₀.2]⟩
  have hS₁_inv : ∀ p : S, p ∈ P_S → ∃ x : s₁.M, embM₁ x = p := fun p ⟨htL, hltL⟩ ↦ by
    set q := B.leftCollar.symmVal ⟨ιS p, htL⟩
    have hwEq : ιS p = B.leftCollar.val ⟨q, B.leftCollar.symmVal_mem_collar ⟨ιS p, htL⟩⟩ :=
      (B.leftCollar.val_symmVal ⟨ιS p, htL⟩).symm
    have hstep_eq : smoothStep (1 / 32) (1 / 16) (q.2.1 0) = c₀ := by
      have hGp := hS_G p
      rw [hρO₂ _ (hK₂O₂ (hK₂_eq ▸ Or.inr ⟨htL, hltL.le⟩)), mul_one] at hGp
      have hwC : ιS p = cW.val ⟨(.inl q.1, q.2), B.leftCollar.symmVal_mem_collar ⟨ιS p, htL⟩⟩ := hwEq
      rw [hwC, hstep_val] at hGp; exact hGp
    have hqs₀ : q.2.1 0 = s₀ := (hstep_uniq (q.2.1 0)).mp hstep_eq
    refine ⟨q.1, hιS_inj ?_⟩
    rw [hemb_val q.1, hwEq]; congr 1; apply Subtype.ext; refine Prod.ext rfl ?_
    ext i; rw [Subsingleton.elim i 0]; rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1]), hqs₀]
  have hembM₁_inj : Function.Injective embM₁ := fun x₁ x₂ h ↦ by
    have hv : B.leftCollar.val ⟨(x₁, mkHalfClamped s₀), hs₀_mem x₁⟩ =
        B.leftCollar.val ⟨(x₂, mkHalfClamped s₀), hs₀_mem x₂⟩ := by
      rw [← hemb_val x₁, ← hemb_val x₂, h]
    exact congrArg Prod.fst (congrArg Subtype.val (B.leftCollar.toDiffeomorph.injective (Subtype.ext hv)))
  let φS : Diffeomorph (𝓡 0) (𝓡 0) (s₁.M ⊕ U_V') S ∞ := diffeoOfEquivZero
    { toFun := Sum.elim embM₁ Subtype.val
      invFun := fun p ↦ if hp : p ∈ P_S then .inl (Classical.choose (hS₁_inv p hp)) else .inr ⟨p, hp⟩
      left_inv := fun
        | .inl x => by
            dsimp only [Sum.elim_inl]; rw [dif_pos (hembM₁_mem x)]
            exact congrArg Sum.inl (hembM₁_inj (Classical.choose_spec (hS₁_inv (embM₁ x) (hembM₁_mem x))))
        | .inr ⟨p, hp⟩ => by dsimp only [Sum.elim_inr]; exact dif_neg hp
      right_inv := fun p ↦ by
        by_cases hp : p ∈ P_S
        · simp only [dif_pos hp, Sum.elim_inl]; exact Classical.choose_spec (hS₁_inv p hp)
        · simp only [dif_neg hp, Sum.elim_inr] }
  have hV'_A : ∀ p : U_V', F' (ιS p.1) ∈ A := fun p ↦ by
    by_cases hK : ιS p.1 ∈ K₂
    · exfalso
      have hGp := hS_G p.1; rw [hρO₂ _ (hK₂O₂ hK), mul_one] at hGp
      have hslab : ιS p.1 ∈ collarSlab cW (1 / 16) := by
        by_contra hnot; rw [collarStep_eq_one_of_notMem_slab cW hnot] at hGp; linarith [hc₀.2]
      have h18 : ιS p.1 ∈ c18.target := ⟨hslab.1, lt_of_le_of_lt hslab.2 (by norm_num)⟩
      rw [hK₂_eq] at hK; rcases hK with ⟨_, hnot18⟩ | ⟨htL, _⟩
      · exact hnot18 h18
      · refine p.2 ⟨htL, ?_⟩
        set q := B.leftCollar.symmVal ⟨ιS p.1, htL⟩
        have hwC : ιS p.1 = cW.val ⟨(.inl q.1, q.2), B.leftCollar.symmVal_mem_collar ⟨ιS p.1, htL⟩⟩ :=
          (B.leftCollar.val_symmVal ⟨ιS p.1, htL⟩).symm
        rw [hwC, hstep_val] at hGp
        have hqs₀ : q.2.1 0 = s₀ := (hstep_uniq (q.2.1 0)).mp hGp
        linarith [hs₀.2]
    · exact hnotK₂_A _ hK
  have hS_notU : ∀ p : S, F' (ιS p) ∉ U := fun p hU_mem ↦ by
    have hK₁p : ιS p ∈ K₁ := hK₁_eq ▸ subset_closure hU_mem
    have hGp := hS_G p; rw [hρO₁ _ (hK₁O₁ hK₁p), mul_zero] at hGp; linarith [hc₀.1]
  exact zero_bordism_of_collar_split s₁ (CutHi.collar D_W) hW'_bdy
    (fun w ↦ ⟨F' w.val, fun hUm ↦ hW'_notK₁ w (hK₁_eq ▸ subset_closure hUm)⟩)
    ((hF'.comp (CutHi.continuous_val D_W)).subtype_mk _)
    φS (fun p ↦ ⟨⟨F' (ιS p.1), hS_notU p.1⟩, hV'_A p⟩)
    (((hF'.comp (hιS_cont.comp continuous_subtype_val)).subtype_mk _).subtype_mk _)
    (fun x ↦ Subtype.ext <| by
      change F' ((CutHi.collar D_W).bdy (embM₁ x)).val = (s₁.f x).1
      rw [CutHi.collar_bdy_val D_W (embM₁ x), hDψ (embM₁ x), hemb_val x]
      change B.F (collarRetract cW (cW.val ⟨(.inl x, mkHalfClamped s₀), hs₀_mem x⟩)) = (s₁.f x).1
      rw [collarRetract_eq_bdy_of_le cW (by rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; linarith [hs₀.2])]
      exact B.left_compat x)
    (fun p ↦ Subtype.ext <| by
      change F' ((CutHi.collar D_W).bdy p.1).val = F' (ιS p.1)
      rw [CutHi.collar_bdy_val D_W p.1, hDψ p.1])

private lemma bordismExcision_zero_injective_avoiding {X : Type} [TopologicalSpace X] {A U : Set X}
    (hU : closure U ⊆ interior A)
    (s₁ : HausdorffSingularManifold.{0} (↥(Uᶜ)) ∞ (𝓡 0))
    (hs₁_av : ∀ x : s₁.M, (s₁.f x).1 ∉ closure U)
    (hs : bordismExcisionMap 0 X A U (UnorientedRelBordismGroup.mk s₁) = 0) :
    (UnorientedRelBordismGroup.mk s₁ : UnorientedRelBordismGroup 0 (↥(Uᶜ)) (Subtype.val ⁻¹' A)) = 0 := by
  obtain ⟨V, hVeq⟩ := Quotient.exact hs
  have hV_bord : (UnorientedBordismGroupK.mk (s₁.map continuous_subtype_val) : UnorientedBordismGroup 0 X) =
      UnorientedBordismGroupK.mk (V.map continuous_subtype_val) := by
    have := hVeq
    change (UnorientedBordismGroupK.mk (s₁.map continuous_subtype_val) : UnorientedBordismGroup 0 X) + 0 =
      UnorientedBordismGroupK.mk (V.map continuous_subtype_val) at this
    rwa [add_zero] at this
  obtain ⟨B⟩ := Quotient.exact hV_bord
  let cW := B.leftCollar.sumDisjoint B.rightCollar B.disjoint_collars
  have hcW_bdy : Set.range cW.bdy = ((𝓡 0).prod (𝓡∂ 1)).boundary B.W := by
    rw [B.boundary_eq]; ext w; constructor
    · rintro ⟨q | r, rfl⟩; exact Or.inl ⟨q, rfl⟩; exact Or.inr ⟨r, rfl⟩
    · rintro (⟨q, rfl⟩ | ⟨r, rfl⟩); exact ⟨.inl q, rfl⟩; exact ⟨.inr r, rfl⟩
  let F' : B.W → X := B.F ∘ collarRetract cW
  have hF' : Continuous F' := B.hF.comp (continuous_collarRetract cW)
  let c18 := shrinkCollar cW (1 / 8) (by norm_num) (by norm_num)
  let K₁ : Set B.W := F' ⁻¹' closure U
  let K₂ : Set B.W := (F' ⁻¹' (interior A)ᶜ \ c18.target) ∪ collarSlab B.leftCollar (1 / 8)
  have hK₁ : IsClosed K₁ := isClosed_closure.preimage hF'
  have hK₂ : IsClosed K₂ := ((isOpen_interior.isClosed_compl.preimage hF').sdiff c18.isOpen_target).union
    (isClosed_collarSlab B.leftCollar (by norm_num) (by norm_num))
  have hdisjK : Disjoint K₁ K₂ := Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
    rcases hw₂ with ⟨hnotI, _⟩ | ⟨htL, _⟩
    · exact hnotI (hU hw₁)
    · set q := B.leftCollar.symmVal ⟨w, htL⟩
      have hwEq : w = cW.val ⟨(.inl q.1, q.2), B.leftCollar.symmVal_mem_collar ⟨w, htL⟩⟩ :=
        (B.leftCollar.val_symmVal ⟨w, htL⟩).symm
      have hF'w : F' w = (s₁.f q.1).1 := by
        change B.F (collarRetract cW w) = _
        rw [hwEq, collarRetract_eq_bdy_of_le cW (by linarith : q.2.1 0 ≤ 1 / 4)]
        exact B.left_compat q.1
      exact hs₁_av q.1 (hF'w ▸ hw₁)
  have hnotK₂_A : ∀ w ∉ K₂, F' w ∈ A := fun w hw ↦ by
    by_cases h18 : w ∈ c18.target
    · rcases h18 with ⟨ht, hlt⟩
      rcases hq : cW.symmVal ⟨w, ht⟩ with ⟨x | y, t⟩
      · exfalso; refine hw (Or.inr ?_)
        have ht1 : t.1 0 < 1 := by have := cW.symmVal_mem_collar ⟨w, ht⟩; rwa [hq] at this
        have hlt_t : t.1 0 < 1 / 8 := by rwa [hq] at hlt
        have hwL : w = B.leftCollar.val ⟨(x, t), ht1⟩ := by
          have := (cW.val_symmVal ⟨w, ht⟩).symm
          have hEq : (⟨cW.symmVal ⟨w, ht⟩, cW.symmVal_mem_collar ⟨w, ht⟩⟩ : collarOpen _) = ⟨(.inl x, t), ht1⟩ :=
            Subtype.ext hq
          rw [hEq] at this; exact this
        refine ⟨hwL ▸ B.leftCollar.val_mem_target _, ?_⟩
        have hs : B.leftCollar.symmVal ⟨w, hwL ▸ B.leftCollar.val_mem_target _⟩ = (x, t) := by
          have := B.leftCollar.symmVal_val ⟨(x, t), ht1⟩
          convert this using 2; exact Subtype.ext hwL
        rw [hs]; exact hlt_t.le
      · have ht1 : t.1 0 < 1 := by have := cW.symmVal_mem_collar ⟨w, ht⟩; rwa [hq] at this
        have hlt_t : t.1 0 < 1 / 8 := by rwa [hq] at hlt
        have hwR : w = cW.val ⟨(.inr y, t), ht1⟩ := by
          have := (cW.val_symmVal ⟨w, ht⟩).symm
          have hEq : (⟨cW.symmVal ⟨w, ht⟩, cW.symmVal_mem_collar ⟨w, ht⟩⟩ : collarOpen _) = ⟨(.inr y, t), ht1⟩ :=
            Subtype.ext hq
          rw [hEq] at this; exact this
        change B.F (collarRetract cW w) ∈ A
        rw [hwR, collarRetract_eq_bdy_of_le cW (by linarith : t.1 0 ≤ 1 / 4)]
        change B.F (B.rightCollar.bdy y) ∈ A; rw [B.right_compat y]; exact (V.f y).2
    · by_contra hnotA; exact hw (Or.inl ⟨fun hI ↦ hnotA (interior_subset hI), h18⟩)
  obtain ⟨ρ, _, O₁, O₂, _, _, hK₁O₁, hK₂O₂, hρO₁, hρO₂⟩ :=
    exists_smooth_zero_one_on_bdy_manifold (d := 0) hK₁ hK₂ hdisjK
  let G : B.W → ℝ := fun w ↦ collarStep cW w * ρ w
  have hG : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ G := (contMDiff_collarStep cW).mul ρ.contMDiff
  obtain ⟨c₀, hc₀, hreg⟩ := exists_regular_level_value hG (by norm_num : (0 : ℝ) < 1)
  obtain ⟨s₀, hs₀, hstep_s₀, hstep_uniq⟩ := exists_unique_smoothStep_eq hc₀
  have hbdyG : ∀ w ∈ ((𝓡 0).prod (𝓡∂ 1)).boundary B.W, G w ≠ c₀ := fun w hw ↦ by
    rw [← hcW_bdy] at hw; rcases hw with ⟨q, rfl⟩
    change collarStep cW (cW.bdy q) * ρ (cW.bdy q) ≠ c₀
    rw [collarStep_eq_zero_of_le cW (bdy_mem_collarSlab cW (by norm_num) q), zero_mul]; exact hc₀.1.ne
  let S := Transversality.ManifoldRegularLevelSet (toEuclid1 0 G) (levelTarget c₀)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) S :=
    Transversality.chartedSpaceManifoldRegularLevelSet (Nat.succ_le_succ (Nat.zero_le 0)) (contMDiff_toEuclid1 hG) hreg
  have _ : IsManifold (𝓡 0) ∞ S :=
    Transversality.isManifold_manifoldRegularLevelSet (Nat.succ_le_succ (Nat.zero_le 0)) (contMDiff_toEuclid1 hG) hreg
  have _ : CompactSpace S := compactSpace_regularLevel hG.continuous hbdyG
  obtain ⟨D_W, _, hPhi, hDψ⟩ := exists_twoSidedCollar_of_regularLevel hG hbdyG hreg
  exact zero_split_regularLevel B hK₁O₁ hK₂O₂ hρO₁ hρO₂ rfl rfl hnotK₂_A hc₀ hs₀ hstep_s₀ hstep_uniq
    (fun p : S ↦ p.1.val.1)
    (continuous_subtype_val.comp (EmptyBdyClosed.toHomeomorph.continuous.comp continuous_subtype_val))
    (fun _ _ h ↦ Subtype.ext (EmptyBdyClosed.ext (Subtype.ext h)))
    (fun p ↦ congrFun (congrArg WithLp.ofLp p.2) 0)
    (fun w hw hGw ↦ ⟨⟨⟨⟨w, hw⟩⟩, by ext i; rw [Subsingleton.elim i 0]; exact hGw⟩, rfl⟩)
    D_W hPhi hDψ

lemma bordismExcision_zero_injective {X : Type} [TopologicalSpace X] {A U : Set X}
    (hU : closure U ⊆ interior A) : Function.Injective (bordismExcisionMap 0 X A U) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  refine Quotient.inductionOn' x (fun s hs ↦ ?_) hx
  let P₁ : Set s.M := {p | (s.f p).1 ∉ closure U}
  let s₁ := (splitZeroSingular s P₁).1
  let s₂ := (splitZeroSingular s P₁).2
  have hs₁_eq : (UnorientedRelBordismGroup.mk s : UnorientedRelBordismGroup 0 (↥(Uᶜ)) (Subtype.val ⁻¹' A)) =
      UnorientedRelBordismGroup.mk s₁ := by
    let V₀ : HausdorffSingularManifold.{0} (↥(Subtype.val ⁻¹' A : Set ↥(Uᶜ))) ∞ (𝓡 0) :=
      ⟨s₂.M, fun p ↦ ⟨s.f p.1, interior_subset (s := A) (hU (not_not.mp p.2))⟩, s₂.hf.subtype_mk _⟩
    refine Quotient.sound ⟨V₀, ?_⟩
    have hV₀ : (UnorientedBordismGroupK.mk (V₀.map continuous_subtype_val) : UnorientedBordismGroup 0 (↥(Uᶜ))) =
        UnorientedBordismGroupK.mk s₂ :=
      Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 0) _ ∞) (fun _ ↦ rfl)⟩
    rw [splitZeroSingular_eq s P₁, hV₀, add_comm, ← add_assoc,
      UnorientedBordismGroupK.add_self_eq_zero, zero_add]
  change UnorientedRelBordismGroup.mk s = 0
  change (bordismExcisionMap 0 X A U) (UnorientedRelBordismGroup.mk s) = 0 at hs
  rw [hs₁_eq] at hs ⊢
  exact bordismExcision_zero_injective_avoiding hU s₁ (fun p ↦ p.2) hs

end ZeroDimExcision

end RelBordismAux

/-- Zero-dimensional excision for smooth unoriented bordism. -/
theorem bordismExcision_zero_bijective {X : Type} [TopologicalSpace X] {A U : Set X}
    (hU : closure U ⊆ interior A) : Function.Bijective (bordismExcisionMap 0 X A U) :=
  ⟨RelBordismAux.bordismExcision_zero_injective hU, RelBordismAux.bordismExcision_zero_surjective hU⟩

end SymmetryPhysics.Topology.GeometricBordism
