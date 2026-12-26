/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.TopCoverAndPushUT

/-!
# Disjoint Union of 2-Dimensional Spin Structures

Constructs `SpinStructure2.sum` on `W₁ ⊕ W₂` using `SmoothDoubleCover.ofTopDoubleCover` and proves
boundary restriction isomorphisms `SpinStructure2.sum_restrictLeft_iso` and
`SpinStructure2.sum_restrictRight_iso`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

namespace SpinStructure2

private def inlDiffeo (W₁ W₂ : Type u) [TopologicalSpace W₁] [ChartedSpace H2 W₁] [IsManifold J2 ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace H2 W₂] [IsManifold J2 ∞ W₂] :
    Diffeomorph J2 J2 (⊤ : Opens W₁) (⟨Set.range (@Sum.inl W₁ W₂), isOpen_range_inl⟩ : Opens (W₁ ⊕ W₂)) ∞ where
  toEquiv :=
    { toFun := fun w ↦ ⟨.inl w.1, ⟨w.1, rfl⟩⟩, invFun := fun z ↦ ⟨z.2.choose, trivial⟩
      left_inv := fun w ↦ Subtype.ext (Sum.inl_injective (⟨w.1, rfl⟩ : Sum.inl w.1 ∈ Set.range Sum.inl).choose_spec)
      right_inv := fun z ↦ Subtype.ext z.2.choose_spec }
  contMDiff_toFun := by rw [BoundaryCollar.contMDiff_opens_iff]; exact ContMDiff.inl.comp contMDiff_subtype_val
  contMDiff_invFun := by
    rw [BoundaryCollar.contMDiff_opens_iff]; rintro ⟨_, ⟨w, rfl⟩⟩
    refine ((contMDiffAt_subtype_iff (U := (⟨Set.range (@Sum.inl W₁ W₂), isOpen_range_inl⟩ : Opens (W₁ ⊕ W₂)))
      (x := ⟨.inl w, ⟨w, rfl⟩⟩)).mpr ((contMDiff_id (I := J2)).sumElim
        (contMDiff_const : ContMDiff J2 J2 ∞ (fun _ : W₂ ↦ w))).contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun ⟨z, ⟨a, ha⟩⟩ ↦ by
        have hch := Sum.inl_injective ((⟨a, ha⟩ : z ∈ Set.range Sum.inl).choose_spec.trans ha.symm)
        subst ha; exact hch)

private def inrDiffeo (W₁ W₂ : Type u) [TopologicalSpace W₁] [ChartedSpace H2 W₁] [IsManifold J2 ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace H2 W₂] [IsManifold J2 ∞ W₂] :
    Diffeomorph J2 J2 (⊤ : Opens W₂) (⟨Set.range (@Sum.inr W₁ W₂), isOpen_range_inr⟩ : Opens (W₁ ⊕ W₂)) ∞ where
  toEquiv :=
    { toFun := fun w ↦ ⟨.inr w.1, ⟨w.1, rfl⟩⟩, invFun := fun z ↦ ⟨z.2.choose, trivial⟩
      left_inv := fun w ↦ Subtype.ext (Sum.inr_injective (⟨w.1, rfl⟩ : Sum.inr w.1 ∈ Set.range Sum.inr).choose_spec)
      right_inv := fun z ↦ Subtype.ext z.2.choose_spec }
  contMDiff_toFun := by rw [BoundaryCollar.contMDiff_opens_iff]; exact ContMDiff.inr.comp contMDiff_subtype_val
  contMDiff_invFun := by
    rw [BoundaryCollar.contMDiff_opens_iff]; rintro ⟨_, ⟨w, rfl⟩⟩
    refine ((contMDiffAt_subtype_iff (U := (⟨Set.range (@Sum.inr W₁ W₂), isOpen_range_inr⟩ : Opens (W₁ ⊕ W₂)))
      (x := ⟨.inr w, ⟨w, rfl⟩⟩)).mpr ((contMDiff_const : ContMDiff J2 J2 ∞ (fun _ : W₁ ↦ w)).sumElim
        (contMDiff_id (I := J2))).contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun ⟨z, ⟨b, hb⟩⟩ ↦ by
        have hch := Sum.inr_injective ((⟨b, hb⟩ : z ∈ Set.range Sum.inr).choose_spec.trans hb.symm)
        subst hb; exact hch)

private def embedSumHomeo {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Y]
    (ι : A → B) (hι_cont : Continuous ι) (hι_open : IsOpenMap ι) (r : B → A) (hr_cont : Continuous r)
    (hrι : ∀ a, r (ι a) = a) (hP : OpenPartialHomeomorph A X) (φ : OpenPartialHomeomorph X Y) (hsrc : φ.source = univ) :
    OpenPartialHomeomorph B Y where
  toFun := φ ∘ hP ∘ r; invFun := ι ∘ hP.symm ∘ φ.symm
  source := ι '' hP.source; target := φ '' hP.target
  map_source' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨hP a, hP.map_source ha, by simp [hrι]⟩
  map_target' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨hP.symm x, hP.map_target hx, by simp [φ.left_inv (by rw [hsrc]; trivial)]⟩
  left_inv' := by rintro _ ⟨a, ha, rfl⟩; simp [hrι, φ.left_inv (by rw [hsrc]; trivial), hP.left_inv ha]
  right_inv' := by rintro _ ⟨x, hx, rfl⟩; simp [hrι, φ.left_inv (by rw [hsrc]; trivial), hP.right_inv hx]
  open_source := hι_open _ hP.open_source
  open_target := by
    have hpre : φ '' hP.target = φ.target ∩ φ.symm ⁻¹' hP.target := by
      ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨h ▸ φ.map_source (by rw [hsrc]; trivial), by subst h; simpa [φ.left_inv (by rw [hsrc]; trivial)] using hx⟩,
        fun ⟨hy, hxy⟩ ↦ ⟨φ.symm y, hxy, φ.right_inv hy⟩⟩
    rw [hpre]; exact φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target hP.open_target
  continuousOn_toFun := (φ.continuousOn_toFun.comp hP.continuousOn_toFun (fun _ _ ↦ by rw [hsrc]; trivial)).comp
    hr_cont.continuousOn (by rintro _ ⟨a, ha, rfl⟩; simpa [hrι] using ha)
  continuousOn_invFun := hι_cont.comp_continuousOn (hP.continuousOn_invFun.comp
    (φ.continuousOn_invFun.mono (by rintro _ ⟨_, _, rfl⟩; exact φ.map_source (by rw [hsrc]; trivial)))
    (by rintro _ ⟨x, hx, rfl⟩; simpa [φ.left_inv (by rw [hsrc]; trivial)] using hx))

private def sumProj {W₁ W₂ : Type u} [TopologicalSpace W₁] [T2Space W₁] [CompactSpace W₁] [ChartedSpace H2 W₁] [IsManifold J2 ∞ W₁]
    [TopologicalSpace W₂] [T2Space W₂] [CompactSpace W₂] [ChartedSpace H2 W₂] [IsManifold J2 ∞ W₂]
    (Q₁ : SpinStructure2.{u} W₁) (Q₂ : SpinStructure2.{u} W₂) :
    Q₁.toCover.Total ⊕ Q₂.toCover.Total → UnitTangentBundle2 (W₁ ⊕ W₂) :=
  Sum.elim (pushUT Sum.inl ∘ Q₁.toCover.proj) (pushUT Sum.inr ∘ Q₂.toCover.proj)

private def sumDeck {W₁ W₂ : Type u} [TopologicalSpace W₁] [T2Space W₁] [CompactSpace W₁] [ChartedSpace H2 W₁] [IsManifold J2 ∞ W₁]
    [TopologicalSpace W₂] [T2Space W₂] [CompactSpace W₂] [ChartedSpace H2 W₂] [IsManifold J2 ∞ W₂]
    (Q₁ : SpinStructure2.{u} W₁) (Q₂ : SpinStructure2.{u} W₂) :
    Q₁.toCover.Total ⊕ Q₂.toCover.Total → Q₁.toCover.Total ⊕ Q₂.toCover.Total :=
  Sum.map Q₁.toCover.deck Q₂.toCover.deck

private lemma pushUT_inl_homeo {W₁ W₂ : Type u} [TopologicalSpace W₁] [ChartedSpace H2 W₁] [IsManifold J2 ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace H2 W₂] [IsManifold J2 ∞ W₂] (w₀ : W₁) :
    ∃ φ : OpenPartialHomeomorph (UnitTangentBundle2 W₁) (UnitTangentBundle2 (W₁ ⊕ W₂)),
      φ.source = univ ∧ φ.target = UnitTangentBundle2.baseProj ⁻¹' Set.range Sum.inl ∧ ∀ z, φ z = pushUT Sum.inl z :=
  ⟨pushUTOpenHomeo (inlDiffeo W₁ W₂) Sum.inl (Sum.elim id (fun _ ↦ w₀)) (fun _ ↦ rfl) (fun ⟨_, ⟨a, ha⟩⟩ ↦ by
    subst ha; exact (Sum.inl_injective (⟨a, rfl⟩ : Sum.inl a ∈ Set.range Sum.inl).choose_spec).symm), rfl, rfl, fun _ ↦ rfl⟩

private lemma pushUT_inr_homeo {W₁ W₂ : Type u} [TopologicalSpace W₁] [ChartedSpace H2 W₁] [IsManifold J2 ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace H2 W₂] [IsManifold J2 ∞ W₂] (w₀ : W₂) :
    ∃ φ : OpenPartialHomeomorph (UnitTangentBundle2 W₂) (UnitTangentBundle2 (W₁ ⊕ W₂)),
      φ.source = univ ∧ φ.target = UnitTangentBundle2.baseProj ⁻¹' Set.range Sum.inr ∧ ∀ z, φ z = pushUT Sum.inr z :=
  ⟨pushUTOpenHomeo (inrDiffeo W₁ W₂) Sum.inr (Sum.elim (fun _ ↦ w₀) id) (fun _ ↦ rfl) (fun ⟨_, ⟨b, hb⟩⟩ ↦ by
    subst hb; exact (Sum.inr_injective (⟨b, rfl⟩ : Sum.inr b ∈ Set.range Sum.inr).choose_spec).symm), rfl, rfl, fun _ ↦ rfl⟩

private def sumCover {W₁ W₂ : Type u} [TopologicalSpace W₁] [T2Space W₁] [CompactSpace W₁] [ChartedSpace H2 W₁] [IsManifold J2 ∞ W₁]
    [TopologicalSpace W₂] [T2Space W₂] [CompactSpace W₂] [ChartedSpace H2 W₂] [IsManifold J2 ∞ W₂]
    (Q₁ : SpinStructure2.{u} W₁) (Q₂ : SpinStructure2.{u} W₂) :
    SmoothDoubleCover I_UT (UnitTangentBundle2 (W₁ ⊕ W₂)) := by
  have hcont_inl : Continuous (pushUT (@Sum.inl W₁ W₂)) := continuous_iff_continuousAt.mpr fun z ↦ by
    obtain ⟨φ, hsrc, _, heq⟩ := pushUT_inl_homeo (W₂ := W₂) z.proj
    exact (φ.continuousOn_toFun.continuousAt (by rw [hsrc]; exact univ_mem)).congr (Eventually.of_forall heq)
  have hcont_inr : Continuous (pushUT (@Sum.inr W₁ W₂)) := continuous_iff_continuousAt.mpr fun z ↦ by
    obtain ⟨φ, hsrc, _, heq⟩ := pushUT_inr_homeo (W₁ := W₁) z.proj
    exact (φ.continuousOn_toFun.continuousAt (by rw [hsrc]; exact univ_mem)).congr (Eventually.of_forall heq)
  have hinj_inl : Injective (pushUT (@Sum.inl W₁ W₂)) := fun z₁ z₂ h ↦ by
    obtain ⟨φ, hsrc, _, heq⟩ := pushUT_inl_homeo (W₂ := W₂) z₁.proj
    exact φ.injOn (by rw [hsrc]; trivial) (by rw [hsrc]; trivial) (by rw [heq, heq]; exact h)
  have hinj_inr : Injective (pushUT (@Sum.inr W₁ W₂)) := fun z₁ z₂ h ↦ by
    obtain ⟨φ, hsrc, _, heq⟩ := pushUT_inr_homeo (W₁ := W₁) z₁.proj
    exact φ.injOn (by rw [hsrc]; trivial) (by rw [hsrc]; trivial) (by rw [heq, heq]; exact h)
  exact SmoothDoubleCover.ofTopDoubleCover I_UT (Q₁.toCover.Total ⊕ Q₂.toCover.Total)
    (sumProj Q₁ Q₂) (sumDeck Q₁ Q₂)
    ((hcont_inl.comp Q₁.toCover.continuous_proj).sumElim (hcont_inr.comp Q₂.toCover.continuous_proj))
    (Q₁.toCover.contMDiff_deck.continuous.sumMap Q₂.toCover.contMDiff_deck.continuous)
    (fun | .inl q => congrArg Sum.inl (Q₁.toCover.deck_deck q) | .inr q => congrArg Sum.inr (Q₂.toCover.deck_deck q))
    (fun | .inl q => fun h ↦ Q₁.toCover.deck_ne q (Sum.inl_injective h)
         | .inr q => fun h ↦ Q₂.toCover.deck_ne q (Sum.inr_injective h))
    (fun | .inl q => by simp [sumProj, sumDeck, Q₁.toCover.proj_deck]
         | .inr q => by simp [sumProj, sumDeck, Q₂.toCover.proj_deck])
    (fun ⟨w, u⟩ ↦ by
      cases w with
      | inl w₁ =>
        obtain ⟨φ, _, htgt, heq⟩ := pushUT_inl_homeo (W₂ := W₂) w₁
        have hz : (⟨.inl w₁, u⟩ : UnitTangentBundle2 (W₁ ⊕ W₂)) ∈ φ.target := by rw [htgt]; exact ⟨w₁, rfl⟩
        obtain ⟨q₁, hq₁⟩ := Q₁.toCover.proj_surjective (φ.symm ⟨.inl w₁, u⟩)
        exact ⟨.inl q₁, by simp [sumProj, hq₁, ← heq, φ.right_inv hz]⟩
      | inr w₂ =>
        obtain ⟨φ, _, htgt, heq⟩ := pushUT_inr_homeo (W₁ := W₁) w₂
        have hz : (⟨.inr w₂, u⟩ : UnitTangentBundle2 (W₁ ⊕ W₂)) ∈ φ.target := by rw [htgt]; exact ⟨w₂, rfl⟩
        obtain ⟨q₂, hq₂⟩ := Q₂.toCover.proj_surjective (φ.symm ⟨.inr w₂, u⟩)
        exact ⟨.inr q₂, by simp [sumProj, hq₂, ← heq, φ.right_inv hz]⟩)
    (fun q₁ q₂ h ↦ by
      cases q₁ <;> cases q₂
      · rcases Q₁.toCover.fiber_two _ _ (hinj_inl h) with rfl | rfl <;> simp [sumDeck]
      · exact False.elim (Sum.inl_ne_inr (congrArg Bundle.TotalSpace.proj h))
      · exact False.elim (Sum.inr_ne_inl (congrArg Bundle.TotalSpace.proj h))
      · rcases Q₂.toCover.fiber_two _ _ (hinj_inr h) with rfl | rfl <;> simp [sumDeck])
    (fun
      | .inl q₁ => by
        obtain ⟨hP, hq₁, hhP⟩ := Q₁.toCover.isLocalDiffeomorph_proj q₁
        obtain ⟨φ, hsrc, _, heq⟩ := pushUT_inl_homeo (W₂ := W₂) (Q₁.toCover.proj q₁).proj
        exact ⟨embedSumHomeo Sum.inl continuous_inl isOpenMap_inl (Sum.elim id (fun _ ↦ q₁))
          (continuous_id.sumElim continuous_const) (fun _ ↦ rfl) hP.toOpenPartialHomeomorph φ hsrc,
          ⟨q₁, hq₁, rfl⟩, by
            rintro _ ⟨a, ha, rfl⟩
            change pushUT Sum.inl (Q₁.toCover.proj a) = φ (hP.toOpenPartialHomeomorph a)
            rw [heq, hhP ha]; rfl⟩
      | .inr q₂ => by
        obtain ⟨hP, hq₂, hhP⟩ := Q₂.toCover.isLocalDiffeomorph_proj q₂
        obtain ⟨φ, hsrc, _, heq⟩ := pushUT_inr_homeo (W₁ := W₁) (Q₂.toCover.proj q₂).proj
        exact ⟨embedSumHomeo Sum.inr continuous_inr isOpenMap_inr (Sum.elim (fun _ ↦ q₂) id)
          (continuous_const.sumElim continuous_id) (fun _ ↦ rfl) hP.toOpenPartialHomeomorph φ hsrc,
          ⟨q₂, hq₂, rfl⟩, by
            rintro _ ⟨a, ha, rfl⟩
            change pushUT Sum.inr (Q₂.toCover.proj a) = φ (hP.toOpenPartialHomeomorph a)
            rw [heq, hhP ha]; rfl⟩)

/-- Disjoint union of two 2-dimensional spin structures on `W₁ ⊕ W₂`. -/
def sum {W₁ W₂ : Type u} [TopologicalSpace W₁] [T2Space W₁] [CompactSpace W₁] [ChartedSpace H2 W₁] [IsManifold J2 ∞ W₁]
    [TopologicalSpace W₂] [T2Space W₂] [CompactSpace W₂] [ChartedSpace H2 W₂] [IsManifold J2 ∞ W₂]
    (Q₁ : SpinStructure2.{u} W₁) (Q₂ : SpinStructure2.{u} W₂) :
    SpinStructure2.{u} (W₁ ⊕ W₂) where
  toCover := sumCover Q₁ Q₂
  fiber_connected := fun
    | .inl w₁ => by
      have heq : (sumProj Q₁ Q₂) ⁻¹' {z : UnitTangentBundle2 (W₁ ⊕ W₂) | z.proj = .inl w₁} =
          Sum.inl '' (Q₁.toCover.proj ⁻¹' {z : UnitTangentBundle2 W₁ | z.proj = w₁}) := by
        ext (q₁ | q₂) <;> simp [sumProj, pushUT]
      exact heq ▸ (Q₁.fiber_connected w₁).image Sum.inl continuous_inl.continuousOn
    | .inr w₂ => by
      have heq : (sumProj Q₁ Q₂) ⁻¹' {z : UnitTangentBundle2 (W₁ ⊕ W₂) | z.proj = .inr w₂} =
          Sum.inr '' (Q₂.toCover.proj ⁻¹' {z : UnitTangentBundle2 W₂ | z.proj = w₂}) := by
        ext (q₁ | q₂) <;> simp [sumProj, pushUT]
      exact heq ▸ (Q₂.fiber_connected w₂).image Sum.inr continuous_inr.continuousOn

private lemma collarNormalSection_sum_aux {A B WA WB : Type u}
    [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) A] [IsManifold (𝓡 1) ∞ A]
    [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B] [IsManifold (𝓡 1) ∞ B]
    [TopologicalSpace WA] [ChartedSpace H2 WA] [IsManifold J2 ∞ WA]
    [TopologicalSpace WB] [ChartedSpace H2 WB] [IsManifold J2 ∞ WB]
    (cA : BoundaryCollar (𝓡 1) ∞ A WA) (cB : BoundaryCollar (𝓡 1) ∞ B WB)
    (ιM : A → B) (rM : B → A) (hrM : ContMDiff (𝓡 1) (𝓡 1) ∞ rM) {x : A}
    (hrιM : rM (ιM x) = x) (ιW : WA → WB) (hιW : ContMDiff J2 J2 ∞ ιW)
    {s : ℝ} (hs : s ≠ 0)
    (heq : cB.extendVal (cB.bdy (ιM x)) =ᶠ[𝓝 (ιM x, (0 : EuclideanHalfSpace 1))]
      fun p ↦ ιW (cA.extendVal (cA.bdy x) (rM p.1, p.2)))
    (hbdy : cB.bdy (ιM x) = ιW (cA.bdy x)) :
    collarNormalSection cB s (ιM x) = pushUT ιW (collarNormalSection cA s x) := by
  have h1_mf : HasMFDerivAt J2 J2 (fun p : B × EuclideanHalfSpace 1 ↦ (rM p.1, p.2)) (ιM x, 0)
      (((mfderiv (𝓡 1) (𝓡 1) rM (ιM x)).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))).prod
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) :=
    (((hrM.mdifferentiableAt (by simp)).hasMFDerivAt).comp (ιM x, (0 : EuclideanHalfSpace 1))
      (hasMFDerivAt_fst (I := 𝓡 1) (I' := 𝓡∂ 1) (ιM x, (0 : EuclideanHalfSpace 1)))).prodMk
      (hasMFDerivAt_snd (I := 𝓡 1) (I' := 𝓡∂ 1) (ιM x, (0 : EuclideanHalfSpace 1)))
  have h1 : MDifferentiableAt J2 J2 (fun p : B × EuclideanHalfSpace 1 ↦ (rM p.1, p.2)) (ιM x, 0) :=
    h1_mf.mdifferentiableAt
  have h2 : MDifferentiableAt J2 J2 (cA.extendVal (cA.bdy x)) (x, 0) :=
    ((cA.contMDiffOn_extendVal (cA.bdy x)).contMDiffAt
      ((isOpen_collarDomain A).mem_nhds (mem_collarDomain_zero x))).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt J2 J2 ιW (cA.bdy x) := hιW.mdifferentiableAt (by simp)
  let v0 : E2 := e2ToR2.symm (normalizeR2 (e2ToR2 (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))).1
  have hv0_fst : v0.1 = 0 := by
    have h00 : (e2ToR2 (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0 = 0 := rfl
    have h01 : (e2ToR2 (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 1 = s := by
      change (s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = s; simp
    have hne0 : e2ToR2 (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ 0 :=
      fun h ↦ hs (h01.symm.trans (by rw [h]; rfl))
    ext i; rw [Subsingleton.elim i 0]
    change (normalizeR2 (e2ToR2 (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))).1 0 = 0
    rw [normalizeR2, dif_pos hne0]
    change ‖_‖⁻¹ * (e2ToR2 (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0 = 0
    rw [h00, mul_zero]
  have hv0_fix : mfderiv J2 J2 (fun p : B × EuclideanHalfSpace 1 ↦ (rM p.1, p.2)) (ιM x, 0) v0 = v0 := by
    rw [h1_mf.mfderiv]
    refine Prod.ext ?_ rfl
    change mfderiv (𝓡 1) (𝓡 1) rM (ιM x) v0.1 = v0.1
    rw [hv0_fst]
    exact map_zero (mfderiv (𝓡 1) (𝓡 1) rM (ιM x))
  let Lc : E2 →L[ℝ] E2 := mfderiv J2 J2 (cA.extendVal (cA.bdy x)) (x, 0)
  let Lι : E2 →L[ℝ] E2 := mfderiv J2 J2 ιW (cA.bdy x)
  have h0val : cA.extendVal (cA.bdy x) (x, 0) = cA.bdy x := cA.extendVal_of_lt _ (mem_collarDomain_zero x)
  have hne : Lc v0 ≠ 0 := by
    have hcomp_id : cA.extendSymmVal (x, 0) ∘ cA.extendVal (cA.bdy x) =ᶠ[𝓝 (x, 0)] id := by
      filter_upwards [(isOpen_collarDomain A).mem_nhds (mem_collarDomain_zero x)] with p hp
      simp [cA.extendVal_of_lt _ hp, cA.extendSymmVal_of_mem _ (cA.val_mem_target _), cA.symmVal_val]
    have hg_at : MDifferentiableAt J2 J2 (cA.extendSymmVal (x, 0)) (cA.extendVal (cA.bdy x) (x, 0)) :=
      h0val.symm ▸ ((cA.contMDiffOn_extendSymmVal (x, 0)).contMDiffAt
        (cA.isOpen_target.mem_nhds (cA.bdy_mem_target x))).mdifferentiableAt (by simp)
    have hlinv := (mfderiv_comp (I := J2) (I' := J2) (I'' := J2) (x, (0 : EuclideanHalfSpace 1)) hg_at h2).symm.trans
      (hcomp_id.mfderiv_eq.trans mfderiv_id)
    intro h0
    have h2' : ((mfderiv J2 J2 (cA.extendSymmVal (x, 0)) (cA.extendVal (cA.bdy x) (x, 0))).comp
        (mfderiv J2 J2 (cA.extendVal (cA.bdy x)) (x, 0))) v0 = 0 :=
      (congrArg (mfderiv J2 J2 (cA.extendSymmVal (x, 0)) (cA.extendVal (cA.bdy x) (x, 0))) h0).trans (map_zero _)
    rw [hlinv] at h2'
    exact ne_zero_of_mem_unit_sphere (normalizeR2 (e2ToR2 (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))
      (e2ToR2.symm.injective ((show v0 = 0 from h2').trans (map_zero _).symm))
  have hval : mfderiv J2 J2 (cB.extendVal (cB.bdy (ιM x))) (ιM x, 0) v0 = Lι (Lc v0) := by
    rw [heq.mfderiv_eq]
    have h2' : MDifferentiableAt J2 J2 (cA.extendVal (cA.bdy x)) (rM (ιM x), 0) := by rwa [hrιM]
    have h3' : MDifferentiableAt J2 J2 ιW (cA.extendVal (cA.bdy x) (rM (ιM x), 0)) := by rwa [hrιM, h0val]
    have hcmp1 := congrArg (fun L ↦ L v0) (mfderiv_comp (I := J2) (I' := J2) (I'' := J2) (ιM x, (0 : EuclideanHalfSpace 1)) h3'
      (h2'.comp (ιM x, (0 : EuclideanHalfSpace 1)) h1))
    have hcmp2 := congrArg (fun L ↦ L v0) (mfderiv_comp (I := J2) (I' := J2) (I'' := J2) (ιM x, (0 : EuclideanHalfSpace 1)) h2' h1)
    change mfderiv J2 J2 (ιW ∘ (cA.extendVal (cA.bdy x) ∘ fun p : B × EuclideanHalfSpace 1 ↦ (rM p.1, p.2))) (ιM x, 0) v0 = Lι (Lc v0)
    rw [hcmp1]
    change (mfderiv J2 J2 ιW (cA.extendVal (cA.bdy x) (rM (ιM x), 0)))
      ((mfderiv J2 J2 (cA.extendVal (cA.bdy x) ∘ fun p : B × EuclideanHalfSpace 1 ↦ (rM p.1, p.2)) (ιM x, 0)) v0) = _
    rw [hcmp2]
    change (mfderiv J2 J2 ιW (cA.extendVal (cA.bdy x) (rM (ιM x), 0)))
      ((mfderiv J2 J2 (cA.extendVal (cA.bdy x)) (rM (ιM x), 0))
        ((mfderiv J2 J2 (fun p : B × EuclideanHalfSpace 1 ↦ (rM p.1, p.2)) (ιM x, 0)) v0)) = _
    rw [hv0_fix, hrιM, h0val]; rfl
  refine Bundle.TotalSpace.ext hbdy (heq_of_eq ?_)
  have h1' : actUnit (mfderiv J2 J2 (cB.extendVal (cB.bdy (ιM x))) (ιM x, 0) : E2 →L[ℝ] E2)
      (normalizeR2 (e2ToR2 (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))) =
      normalizeR2 (e2ToR2 (Lι (Lc v0))) := by
    unfold actUnit; exact congrArg (fun w ↦ normalizeR2 (e2ToR2 w)) hval
  have h2' : actUnit Lι (actUnit Lc (normalizeR2 (e2ToR2 (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))) =
      normalizeR2 (e2ToR2 (Lι (Lc v0))) := by
    rw [actUnit_comp hne]; rfl
  exact h1'.trans h2'.symm

private def sum_restrictNormal_iso {M₁ M₂ W₁ W₂ : Type u}
    [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₁] [IsManifold (𝓡 1) ∞ M₁]
    [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₂] [IsManifold (𝓡 1) ∞ M₂]
    [TopologicalSpace W₁] [T2Space W₁] [CompactSpace W₁] [ChartedSpace H2 W₁] [IsManifold J2 ∞ W₁]
    [TopologicalSpace W₂] [T2Space W₂] [CompactSpace W₂] [ChartedSpace H2 W₂] [IsManifold J2 ∞ W₂]
    (Q₁ : SpinStructure2.{u} W₁) (Q₂ : SpinStructure2.{u} W₂)
    (c₁ : BoundaryCollar (𝓡 1) ∞ M₁ W₁) (c₂ : BoundaryCollar (𝓡 1) ∞ M₂ W₂) {s : ℝ} (hs : s ≠ 0) :
    SpinStructure1Iso ((Q₁.sum Q₂).toCover.pullback (contMDiff_collarNormalSection (c₁.sum c₂) hs))
      ((Q₁.toCover.pullback (contMDiff_collarNormalSection c₁ hs)).sum
        (Q₂.toCover.pullback (contMDiff_collarNormalSection c₂ hs))) :=
  SmoothDoubleCover.isoSymm (SmoothDoubleCover.isoOfContinuousMap
    (Sum.elim
      (fun p ↦ ⟨(.inl p.1.1, .inl p.1.2), by
        change collarNormalSection (c₁.sum c₂) s (.inl p.1.1) = pushUT Sum.inl (Q₁.toCover.proj p.1.2)
        rw [← p.2]
        exact collarNormalSection_sum_aux c₁ (c₁.sum c₂) Sum.inl (Sum.elim id (fun _ ↦ p.1.1))
          ((contMDiff_id (I := 𝓡 1)).sumElim (contMDiff_const : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun _ : M₂ ↦ p.1.1)))
          rfl Sum.inl ContMDiff.inl hs (by
            filter_upwards [((isOpen_collarDomain _).inter (isOpen_range_inl.preimage continuous_fst)).mem_nhds
              ⟨mem_collarDomain_zero _, ⟨p.1.1, rfl⟩⟩] with q ⟨hq, ⟨a, ha⟩⟩
            cases q with | mk m t =>
            dsimp only at ha; subst ha
            rw [BoundaryCollar.extendVal_of_lt _ _ hq]
            change (c₁.sum c₂).val ⟨(.inl a, t), hq⟩ = Sum.inl (c₁.extendVal (c₁.bdy p.1.1) (a, t))
            rw [BoundaryCollar.extendVal_of_lt _ _ (show (a, t) ∈ collarDomain M₁ from hq)]; rfl) rfl⟩)
      (fun p ↦ ⟨(.inr p.1.1, .inr p.1.2), by
        change collarNormalSection (c₁.sum c₂) s (.inr p.1.1) = pushUT Sum.inr (Q₂.toCover.proj p.1.2)
        rw [← p.2]
        exact collarNormalSection_sum_aux c₂ (c₁.sum c₂) Sum.inr (Sum.elim (fun _ ↦ p.1.1) id)
          ((contMDiff_const : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun _ : M₁ ↦ p.1.1)).sumElim (contMDiff_id (I := 𝓡 1)))
          rfl Sum.inr ContMDiff.inr hs (by
            filter_upwards [((isOpen_collarDomain _).inter (isOpen_range_inr.preimage continuous_fst)).mem_nhds
              ⟨mem_collarDomain_zero _, ⟨p.1.1, rfl⟩⟩] with q ⟨hq, ⟨b, hb⟩⟩
            cases q with | mk m t =>
            dsimp only at hb; subst hb
            rw [BoundaryCollar.extendVal_of_lt _ _ hq]
            change (c₁.sum c₂).val ⟨(.inr b, t), hq⟩ = Sum.inr (c₂.extendVal (c₂.bdy p.1.1) (b, t))
            rw [BoundaryCollar.extendVal_of_lt _ _ (show (b, t) ∈ collarDomain M₂ from hq)]; rfl) rfl⟩))
    (Continuous.sumElim
      (Continuous.subtype_mk ((continuous_inl.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_inl.comp (continuous_snd.comp continuous_subtype_val))) _)
      (Continuous.subtype_mk ((continuous_inr.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_inr.comp (continuous_snd.comp continuous_subtype_val))) _))
    (fun | .inl _ => rfl | .inr _ => rfl)
    (fun | .inl _ => rfl | .inr _ => rfl))

/-- Left boundary restriction of `Q₁.sum Q₂` along `c₁.sum c₂`. -/
def sum_restrictLeft_iso {M₁ M₂ W₁ W₂ : Type u}
    [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₁] [IsManifold (𝓡 1) ∞ M₁]
    [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₂] [IsManifold (𝓡 1) ∞ M₂]
    [TopologicalSpace W₁] [T2Space W₁] [CompactSpace W₁] [ChartedSpace H2 W₁] [IsManifold J2 ∞ W₁]
    [TopologicalSpace W₂] [T2Space W₂] [CompactSpace W₂] [ChartedSpace H2 W₂] [IsManifold J2 ∞ W₂]
    (Q₁ : SpinStructure2.{u} W₁) (Q₂ : SpinStructure2.{u} W₂)
    (c₁ : BoundaryCollar (𝓡 1) ∞ M₁ W₁) (c₂ : BoundaryCollar (𝓡 1) ∞ M₂ W₂) :
    SpinStructure1Iso ((Q₁.sum Q₂).restrictLeft (c₁.sum c₂))
      ((Q₁.restrictLeft c₁).sum (Q₂.restrictLeft c₂)) :=
  sum_restrictNormal_iso Q₁ Q₂ c₁ c₂ (by norm_num)

/-- Right boundary restriction of `Q₁.sum Q₂` along `c₁.sum c₂`. -/
def sum_restrictRight_iso {M₁ M₂ W₁ W₂ : Type u}
    [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₁] [IsManifold (𝓡 1) ∞ M₁]
    [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₂] [IsManifold (𝓡 1) ∞ M₂]
    [TopologicalSpace W₁] [T2Space W₁] [CompactSpace W₁] [ChartedSpace H2 W₁] [IsManifold J2 ∞ W₁]
    [TopologicalSpace W₂] [T2Space W₂] [CompactSpace W₂] [ChartedSpace H2 W₂] [IsManifold J2 ∞ W₂]
    (Q₁ : SpinStructure2.{u} W₁) (Q₂ : SpinStructure2.{u} W₂)
    (c₁ : BoundaryCollar (𝓡 1) ∞ M₁ W₁) (c₂ : BoundaryCollar (𝓡 1) ∞ M₂ W₂) :
    SpinStructure1Iso ((Q₁.sum Q₂).restrictRight (c₁.sum c₂))
      ((Q₁.restrictRight c₁).sum (Q₂.restrictRight c₂)) :=
  sum_restrictNormal_iso Q₁ Q₂ c₁ c₂ one_ne_zero

end SpinStructure2

end SymmetryPhysics.Topology.GeometricBordism
