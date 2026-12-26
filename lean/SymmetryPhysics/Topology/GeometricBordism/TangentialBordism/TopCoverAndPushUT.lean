/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothDoubleCoverLift
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.OrientedCylinder

/-!
# Topological Double Cover Upgrade, Tangent Ray Pushforward, and Empty `SpinStructure2`

Provides:
1. `SmoothDoubleCover.ofTopDoubleCover`: upgrades a topological 2-sheeted covering space over a
   compact Hausdorff smooth manifold into a full `SmoothDoubleCover`.
2. `pushUT`, `pushUTOpenHomeo`, and `collarNormalSection_postCompOpen`: pushforward of oriented
   tangent rays along smooth open embeddings and naturality on boundary collar normal sections.
3. `SpinStructure2.empty`: the unique 2-dimensional spin structure on `PEmpty`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Topological-to-Smooth Double Cover Upgrade -/

namespace SmoothDoubleCover

/-- Upgrade a topological 2-sheeted covering space `proj : Q → M` over a compact Hausdorff smooth
manifold `M` into a full `SmoothDoubleCover I M`. -/
def ofTopDoubleCover {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (Q : Type u) [TopologicalSpace Q]
    (proj : Q → M) (deck : Q → Q)
    (hproj_cont : Continuous proj) (hdeck_cont : Continuous deck)
    (hdeck_deck : ∀ q, deck (deck q) = q) (hdeck_ne : ∀ q, deck q ≠ q)
    (hproj_deck : ∀ q, proj (deck q) = proj q)
    (hproj_surj : Surjective proj)
    (hfiber_two : ∀ q₁ q₂, proj q₁ = proj q₂ → q₂ = q₁ ∨ q₂ = deck q₁)
    (hlocal : ∀ q₀ : Q, ∃ φ : OpenPartialHomeomorph Q M, q₀ ∈ φ.source ∧ EqOn proj φ φ.source) :
    SmoothDoubleCover.{u} I M := by
  letI : T2Space Q := ⟨fun q₁ q₂ hne ↦ by
    by_cases hp : proj q₁ = proj q₂
    · have hq₂ : q₂ = deck q₁ := (hfiber_two q₁ q₂ hp).resolve_left hne.symm
      obtain ⟨φ, hq₁, hφ⟩ := hlocal q₁
      refine ⟨φ.source, deck ⁻¹' φ.source, φ.open_source, φ.open_source.preimage hdeck_cont, hq₁, ?_, ?_⟩
      · show deck q₂ ∈ φ.source; rw [hq₂, hdeck_deck]; exact hq₁
      · refine disjoint_left.mpr fun q h1 h2 ↦ hdeck_ne q ?_
        exact φ.injOn h2 h1 ((hφ h2).symm.trans ((hproj_deck q).trans (hφ h1)))
    · obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ := t2_separation hp
      exact ⟨proj ⁻¹' U, proj ⁻¹' V, hUo.preimage hproj_cont, hVo.preimage hproj_cont, h1, h2,
        hdisj.preimage proj⟩⟩
  letI : CompactSpace Q := ⟨by
    have hcov : ∀ m : M, ∃ K : Set M, IsCompact K ∧ K ∈ 𝓝 m ∧ IsCompact (proj ⁻¹' K) := fun m ↦ by
      obtain ⟨q₁, hq₁⟩ := hproj_surj m
      obtain ⟨φ, hq₁s, hφ⟩ := hlocal q₁
      have hmU : m ∈ φ.target := hq₁ ▸ (hφ hq₁s ▸ φ.map_source hq₁s)
      obtain ⟨K, hKc, hK_int, hKU⟩ := exists_compact_subset φ.open_target hmU
      refine ⟨K, hKc, mem_interior_iff_mem_nhds.mp hK_int, ?_⟩
      have hpre : proj ⁻¹' K = φ.symm '' K ∪ (deck ∘ φ.symm) '' K := by
        ext q; constructor
        · intro hqK
          have hqT : proj q ∈ φ.target := hKU hqK
          let q' := φ.symm (proj q)
          have hpq' : proj q' = proj q := (hφ (φ.map_target hqT)).trans (φ.right_inv hqT)
          rcases hfiber_two q' q hpq' with hqeq | hqeq
          · exact Or.inl ⟨proj q, hqK, hqeq.symm⟩
          · exact Or.inr ⟨proj q, hqK, hqeq.symm⟩
        · rintro (⟨y, hyK, rfl⟩ | ⟨y, hyK, rfl⟩)
          · change proj (φ.symm y) ∈ K
            rw [hφ (φ.map_target (hKU hyK)), φ.right_inv (hKU hyK)]; exact hyK
          · change proj (deck (φ.symm y)) ∈ K
            rw [hproj_deck, hφ (φ.map_target (hKU hyK)), φ.right_inv (hKU hyK)]; exact hyK
      rw [hpre]
      exact (hKc.image_of_continuousOn (φ.continuousOn_invFun.mono hKU)).union
        (hKc.image_of_continuousOn (hdeck_cont.comp_continuousOn (φ.continuousOn_invFun.mono hKU)))
    choose K hKc hKnhds hKpre using hcov
    obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover K (fun m _ ↦ hKnhds m)
    have huniv : (univ : Set Q) ⊆ ⋃ m ∈ t, proj ⁻¹' K m := fun q _ ↦ by
      have hm : proj q ∈ ⋃ m ∈ t, K m := ht.2 (mem_univ _)
      simpa using hm
    exact (t.isCompact_biUnion fun m _ ↦ hKpre m).of_isClosed_subset isClosed_univ huniv⟩
  letI : ChartedSpace H Q :=
    { atlas := {ψ | ∃ (φ : OpenPartialHomeomorph Q M) (c : OpenPartialHomeomorph M H),
        EqOn proj φ φ.source ∧ c ∈ atlas H M ∧ ψ = φ.trans c}
      chartAt := fun q ↦ (hlocal q).choose.trans (chartAt H (proj q))
      mem_chart_source := fun q ↦
        ⟨(hlocal q).choose_spec.1, by
          show (hlocal q).choose q ∈ (chartAt H (proj q)).source
          rw [← (hlocal q).choose_spec.2 (hlocal q).choose_spec.1]; exact mem_chart_source H (proj q)⟩
      chart_mem_atlas := fun q ↦ ⟨_, _, (hlocal q).choose_spec.2, chart_mem_atlas H (proj q), rfl⟩ }
  letI : IsManifold I ∞ Q := isManifold_of_contDiffOn I ∞ Q (by
    rintro _ _ ⟨φ₁, c₁, hφ₁, hc₁, rfl⟩ ⟨φ₂, c₂, hφ₂, hc₂, rfl⟩
    have hcomp := ((contDiffGroupoid ∞ I).compatible hc₁ hc₂).1
    refine (hcomp.mono ?_).congr ?_
    · rintro x ⟨⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩, hxr⟩
      have hqeq : φ₂ (φ₁.symm (c₁.symm (I.symm x))) = c₁.symm (I.symm x) :=
        (hφ₂ hx3).symm.trans ((hφ₁ (φ₁.map_target hx2)).trans (φ₁.right_inv hx2))
      exact ⟨⟨hx1, by change c₁.symm (I.symm x) ∈ c₂.source; rw [← hqeq]; exact hx4⟩, hxr⟩
    · rintro x ⟨⟨⟨_, hx2⟩, ⟨hx3, _⟩⟩, _⟩
      have hqeq : φ₂ (φ₁.symm (c₁.symm (I.symm x))) = c₁.symm (I.symm x) :=
        (hφ₂ hx3).symm.trans ((hφ₁ (φ₁.map_target hx2)).trans (φ₁.right_inv hx2))
      change I (c₂ (φ₂ (φ₁.symm (c₁.symm (I.symm x))))) = I (c₂ (c₁.symm (I.symm x)))
      rw [hqeq])
  let deckH : Q ≃ₜ Q :=
    { toFun := deck, invFun := deck, left_inv := hdeck_deck, right_inv := hdeck_deck
      continuous_toFun := hdeck_cont, continuous_invFun := hdeck_cont }
  refine
    { Total := Q, proj := proj, deck := deck
      deck_deck := hdeck_deck, deck_ne := hdeck_ne, proj_deck := hproj_deck
      proj_surjective := hproj_surj, fiber_two := hfiber_two
      contMDiff_deck := fun q₀ ↦ by
        obtain ⟨φ, hq₀φ, hφ⟩ := hlocal (deck q₀)
        let φ' : OpenPartialHomeomorph Q M := deckH.toOpenPartialHomeomorph.trans φ
        have hφ' : EqOn proj φ' φ'.source := fun q hq ↦ (hproj_deck q).symm.trans (hφ hq.2)
        let c := chartAt H (proj q₀)
        have h1 : φ'.trans c ∈ (contDiffGroupoid ∞ I).maximalAtlas Q :=
          IsManifold.subset_maximalAtlas (show φ'.trans c ∈ atlas H Q from ⟨φ', c, hφ', chart_mem_atlas H _, rfl⟩)
        have h2 : φ.trans c ∈ (contDiffGroupoid ∞ I).maximalAtlas Q :=
          IsManifold.subset_maximalAtlas (show φ.trans c ∈ atlas H Q from ⟨φ, c, hφ, chart_mem_atlas H _, rfl⟩)
        have hmd : ContMDiffOn I I ∞ deck (φ'.trans c).source := by
          refine (contMDiffOn_iff_of_mem_maximalAtlas' (e := φ'.trans c) (e' := φ.trans c)
            h1 h2 Subset.rfl fun q hq ↦ ⟨hq.1.2, hq.2⟩).mpr ?_
          refine contDiffOn_id.congr ?_
          rintro _ ⟨q, hq, rfl⟩
          have hinv : ((φ'.trans c).extend I).symm (I ((φ'.trans c) q)) = q :=
            (φ'.trans c).extend_left_inv (I := I) hq
          simp only [comp_apply, OpenPartialHomeomorph.extend_coe]; rw [hinv]; rfl
        have hmem : q₀ ∈ (φ'.trans c).source :=
          ⟨⟨mem_univ _, hq₀φ⟩, by
            change φ (deck q₀) ∈ c.source; rw [← hφ hq₀φ, hproj_deck]; exact mem_chart_source H _⟩
        exact (hmd q₀ hmem).contMDiffAt ((φ'.trans c).open_source.mem_nhds hmem)
      isLocalDiffeomorph_proj := fun q₀ ↦ by
        obtain ⟨φ, hq₀φ, hφ⟩ := hlocal q₀
        refine ⟨{
          toFun := φ, invFun := φ.symm, source := φ.source, target := φ.target
          map_source' := φ.map_source', map_target' := φ.map_target'
          left_inv' := φ.left_inv', right_inv' := φ.right_inv'
          open_source := φ.open_source, open_target := φ.open_target
          contMDiffOn_toFun := fun q hq ↦ by
            let c := chartAt H (proj q)
            have h1 : φ.trans c ∈ (contDiffGroupoid ∞ I).maximalAtlas Q :=
              IsManifold.subset_maximalAtlas (show φ.trans c ∈ atlas H Q from ⟨φ, c, hφ, chart_mem_atlas H _, rfl⟩)
            have hmd : ContMDiffOn I I ∞ φ (φ.trans c).source := by
              refine (contMDiffOn_iff_of_mem_maximalAtlas' (e := φ.trans c) (e' := c)
                h1 (IsManifold.subset_maximalAtlas (chart_mem_atlas H _)) Subset.rfl fun _ h ↦ h.2).mpr ?_
              refine contDiffOn_id.congr ?_
              rintro _ ⟨q', hq', rfl⟩
              have hinv : ((φ.trans c).extend I).symm (I ((φ.trans c) q')) = q' :=
                (φ.trans c).extend_left_inv (I := I) hq'
              simp only [comp_apply, OpenPartialHomeomorph.extend_coe]; rw [hinv]; rfl
            have hmem : q ∈ (φ.trans c).source := ⟨hq, by change φ q ∈ c.source; rw [← hφ hq]; exact mem_chart_source H _⟩
            exact (hmd q hmem).mono_of_mem_nhdsWithin (nhdsWithin_le_nhds ((φ.trans c).open_source.mem_nhds hmem))
          contMDiffOn_invFun := fun m hm ↦ by
            let c := chartAt H m
            have h2 : φ.trans c ∈ (contDiffGroupoid ∞ I).maximalAtlas Q :=
              IsManifold.subset_maximalAtlas (show φ.trans c ∈ atlas H Q from ⟨φ, c, hφ, chart_mem_atlas H _, rfl⟩)
            have hmd : ContMDiffOn I I ∞ φ.symm (φ.target ∩ c.source) := by
              refine (contMDiffOn_iff_of_mem_maximalAtlas' (e := c) (e' := φ.trans c)
                (IsManifold.subset_maximalAtlas (chart_mem_atlas H _)) h2 inter_subset_right
                fun y hy ↦ ⟨φ.map_target hy.1, by change φ (φ.symm y) ∈ c.source; rw [φ.right_inv hy.1]; exact hy.2⟩).mpr ?_
              refine contDiffOn_id.congr ?_
              rintro _ ⟨y, hy, rfl⟩
              have hinv : (c.extend I).symm (I (c y)) = y := c.extend_left_inv (I := I) hy.2
              simp only [comp_apply, OpenPartialHomeomorph.extend_coe]; rw [hinv]
              change I (c (φ (φ.symm y))) = I (c y); rw [φ.right_inv hy.1]
            exact (hmd m ⟨hm, mem_chart_source H m⟩).mono_of_mem_nhdsWithin
              (nhdsWithin_le_nhds ((φ.open_target.inter c.open_source).mem_nhds ⟨hm, mem_chart_source H m⟩)) },
          hq₀φ, hφ⟩ }

end SmoothDoubleCover

/-! ### 2. Pushforward on `UnitTangentBundle2` Along Smooth Local Diffeomorphisms -/

section PushUT

variable {W₁ W₂ W₃ : Type u}
  [TopologicalSpace W₁] [ChartedSpace H2 W₁] [IsManifold J2 ∞ W₁]
  [TopologicalSpace W₂] [ChartedSpace H2 W₂] [IsManifold J2 ∞ W₂]
  [TopologicalSpace W₃] [ChartedSpace H2 W₃] [IsManifold J2 ∞ W₃]

/-- Pushforward of tangent rays along a map `f : W₁ → W₂` via its manifold derivative `mfderiv`. -/
def pushUT (f : W₁ → W₂) (z : UnitTangentBundle2 W₁) : UnitTangentBundle2 W₂ :=
  ⟨f z.proj, actUnit (mfderiv J2 J2 f z.proj) z.2⟩

lemma pushUT_id (z : UnitTangentBundle2 W₁) : pushUT id z = z := by
  cases z with | mk w u =>
    let u' : SmoothSphere 1 := u
    have hid : (mfderiv J2 J2 id w : E2 →L[ℝ] E2) = ContinuousLinearMap.id ℝ E2 := mfderiv_id
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (by
      change actUnit (mfderiv J2 J2 id w : E2 →L[ℝ] E2) u' = u'; rw [hid, actUnit_id]))

lemma pushUT_congr {f g : W₁ → W₂} {z : UnitTangentBundle2 W₁} (h : f =ᶠ[𝓝 z.proj] g) :
    pushUT f z = pushUT g z := by
  have h0 : f z.proj = g z.proj := h.self_of_nhds
  have hd : mfderiv J2 J2 f z.proj = mfderiv J2 J2 g z.proj := h.mfderiv_eq
  refine Bundle.TotalSpace.ext h0 ?_
  change HEq (actUnit (mfderiv J2 J2 f z.proj) z.2) (actUnit (mfderiv J2 J2 g z.proj) z.2)
  rw [hd]

lemma pushUT_comp {f : W₁ → W₂} {g : W₂ → W₃} {z : UnitTangentBundle2 W₁}
    (hf : MDifferentiableAt J2 J2 f z.proj) (hg : MDifferentiableAt J2 J2 g (f z.proj))
    (hinj : Injective (mfderiv J2 J2 f z.proj)) :
    pushUT (g ∘ f) z = pushUT g (pushUT f z) := by
  let Lf : E2 →L[ℝ] E2 := mfderiv J2 J2 f z.proj
  let Lg : E2 →L[ℝ] E2 := mfderiv J2 J2 g (f z.proj)
  have hne : Lf (e2ToR2.symm (z.2 : SmoothSphere 1).1) ≠ 0 := fun h0 ↦ by
    have h1 : e2ToR2.symm (z.2 : SmoothSphere 1).1 = 0 := hinj (h0.trans (map_zero Lf).symm)
    exact ne_zero_of_mem_unit_sphere (z.2 : SmoothSphere 1) (e2ToR2.symm.injective (h1.trans (map_zero _).symm))
  have hcmp : (mfderiv J2 J2 (g ∘ f) z.proj : E2 →L[ℝ] E2) = Lg.comp Lf := mfderiv_comp z.proj hg hf
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change actUnit (mfderiv J2 J2 (g ∘ f) z.proj : E2 →L[ℝ] E2) z.2 = actUnit Lg (actUnit Lf z.2)
  rw [hcmp, actUnit_comp hne]

private lemma extend_image_inter_J2' {W : Type u} [TopologicalSpace W] [ChartedSpace H2 W]
    (e : OpenPartialHomeomorph W H2) (A : Set W) :
    e.extend J2 '' (e.source ∩ A) = range J2 ∩ J2.symm ⁻¹' (e.target ∩ e.symm ⁻¹' A) := by
  ext q; constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    exact ⟨mem_range_self _, by change J2.symm (J2 (e w)) ∈ e.target; rw [J2.left_inv]; exact e.map_source hw1,
      by change e.symm (J2.symm (J2 (e w))) ∈ A; rw [J2.left_inv, e.left_inv hw1]; exact hw2⟩
  · rintro ⟨hq, h1, h2⟩
    refine ⟨e.symm (J2.symm q), ⟨e.map_target h1, h2⟩, ?_⟩
    change J2 (e (e.symm (J2.symm q))) = q; rw [e.right_inv h1, J2.right_inv hq]

lemma continuousOn_pushUT {f : W₁ → W₂} {U : Set W₁} (hUo : IsOpen U)
    (hf : ContMDiffOn J2 J2 ∞ f U) (hinj : ∀ w ∈ U, Injective (mfderiv J2 J2 f w)) :
    ContinuousOn (pushUT f) (UnitTangentBundle2.baseProj ⁻¹' U) := by
  intro z₀ hz₀
  let w₀ := z₀.proj
  let e₁ := chartAt H2 w₀; let e₂ := chartAt H2 (f w₀)
  let i₁ : atlas H2 W₁ := achart H2 w₀; let i₂ : atlas H2 W₂ := achart H2 (f w₀)
  let O : Set W₁ := e₁.source ∩ (U ∩ f ⁻¹' e₂.source)
  have hOo : IsOpen O := e₁.open_source.inter (hf.continuousOn.isOpen_inter_preimage hUo e₂.open_source)
  have hw₀O : w₀ ∈ O := ⟨mem_chart_source _ w₀, hz₀, mem_chart_source _ (f w₀)⟩
  let g : E2 → E2 := e₂.extend J2 ∘ f ∘ (e₁.extend J2).symm
  have hcd : ContDiffOn ℝ ∞ g (e₁.extend J2 '' O) :=
    (contMDiffOn_iff_of_mem_maximalAtlas' (e := e₁) (e' := e₂)
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ w₀))
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (f w₀)))
      inter_subset_left (fun _ h ↦ h.2.2)).mp (hf.mono (fun _ h ↦ h.2.1))
  have himg_eq : e₁.extend J2 '' O = range J2 ∩ J2.symm ⁻¹' (e₁.target ∩ e₁.symm ⁻¹' (U ∩ f ⁻¹' e₂.source)) :=
    extend_image_inter_J2' e₁ _
  have hOp_open : IsOpen (J2.symm ⁻¹' (e₁.target ∩ e₁.symm ⁻¹' (U ∩ f ⁻¹' e₂.source))) :=
    (e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target
      (hf.continuousOn.isOpen_inter_preimage hUo e₂.open_source)).preimage J2.continuous_symm
  have hfd_cont : ContinuousOn (fderivWithin ℝ g (e₁.extend J2 '' O)) (e₁.extend J2 '' O) :=
    (hcd.fderivWithin (m := 0) (himg_eq ▸ J2.uniqueDiffOn.inter hOp_open) (by simp)).continuousOn
  have hfd_eq : ∀ w ∈ O, fderivWithin ℝ g (e₁.extend J2 '' O) (e₁.extend J2 w) =
      ((tangentBundleCore J2 W₂).coordChange (achart H2 (f w)) i₂ (f w)).comp
      ((mfderiv J2 J2 f w : E2 →L[ℝ] E2).comp ((tangentBundleCore J2 W₁).coordChange i₁ (achart H2 w) w)) := fun w hw ↦ by
    have hnb : e₁.extend J2 '' O ∈ 𝓝[range J2] (e₁.extend J2 w) := by
      rw [himg_eq]; exact inter_mem_nhdsWithin _ (hOp_open.mem_nhds
        ⟨by change J2.symm (J2 (e₁ w)) ∈ e₁.target; rw [J2.left_inv]; exact e₁.map_source hw.1,
         by change e₁.symm (J2.symm (J2 (e₁ w))) ∈ U ∩ f ⁻¹' e₂.source; rw [J2.left_inv, e₁.left_inv hw.1]; exact hw.2⟩)
    have hset : e₁.extend J2 '' O =ᶠ[𝓝 (e₁.extend J2 w)] range J2 := nhdsWithin_eq_iff_eventuallyEq.mp (by
      have h := nhdsWithin_inter_of_mem hnb
      rwa [inter_eq_self_of_subset_left (by rw [himg_eq]; exact inter_subset_left)] at h)
    rw [fderivWithin_congr_set hset]
    have h2 : MDifferentiableAt J2 J2 f w := ((hf w hw.2.1).contMDiffAt (hUo.mem_nhds hw.2.1)).mdifferentiableAt (by simp)
    have hc1 : HasFDerivWithinAt ((extChartAt J2 w) ∘ (e₁.extend J2).symm)
        ((tangentBundleCore J2 W₁).coordChange i₁ (achart H2 w) w) (range J2) (e₁.extend J2 w) := by
      have hsm := (contMDiffOn_iff_of_mem_maximalAtlas' (I := J2) (I' := J2) (n := ∞) (f := id) (e := e₁) (e' := chartAt H2 w)
        (IsManifold.subset_maximalAtlas (chart_mem_atlas _ w₀)) (IsManifold.subset_maximalAtlas (chart_mem_atlas _ w))
        inter_subset_left inter_subset_right).mp (contMDiffOn_id (I := J2) (n := ∞))
      have hm : e₁.extend J2 w ∈ e₁.extend J2 '' (e₁.source ∩ (chartAt H2 w).source) := ⟨w, ⟨hw.1, mem_chart_source _ w⟩, rfl⟩
      have hnb1 : e₁.extend J2 '' (e₁.source ∩ (chartAt H2 w).source) ∈ 𝓝[range J2] (e₁.extend J2 w) := by
        rw [extend_image_inter_J2' e₁]
        exact inter_mem_nhdsWithin _
          (((e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target (chartAt H2 w).open_source).preimage J2.continuous_symm).mem_nhds
            ⟨by change J2.symm (J2 (e₁ w)) ∈ e₁.target; rw [J2.left_inv]; exact e₁.map_source hw.1,
             by change e₁.symm (J2.symm (J2 (e₁ w))) ∈ (chartAt H2 w).source; rw [J2.left_inv, e₁.left_inv hw.1]; exact mem_chart_source _ w⟩)
      exact ((hsm.differentiableOn (by simp) _ hm).mono_of_mem_nhdsWithin hnb1).hasFDerivWithinAt
    have hc3 : HasFDerivWithinAt (e₂.extend J2 ∘ (extChartAt J2 (f w)).symm)
        ((tangentBundleCore J2 W₂).coordChange (achart H2 (f w)) i₂ (f w)) (range J2) (extChartAt J2 (f w) (f w)) := by
      have hsm := (contMDiffOn_iff_of_mem_maximalAtlas' (I := J2) (I' := J2) (n := ∞) (f := id) (e := chartAt H2 (f w)) (e' := e₂)
        (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (f w))) (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (f w₀)))
        inter_subset_left inter_subset_right).mp (contMDiffOn_id (I := J2) (n := ∞))
      have hm : extChartAt J2 (f w) (f w) ∈ (chartAt H2 (f w)).extend J2 '' ((chartAt H2 (f w)).source ∩ e₂.source) :=
        ⟨f w, ⟨mem_chart_source _ _, hw.2.2⟩, rfl⟩
      have hnb2 : (chartAt H2 (f w)).extend J2 '' ((chartAt H2 (f w)).source ∩ e₂.source) ∈ 𝓝[range J2] (extChartAt J2 (f w) (f w)) := by
        rw [extend_image_inter_J2' (chartAt H2 (f w))]
        exact inter_mem_nhdsWithin _
          ((((chartAt H2 (f w)).continuousOn_invFun.isOpen_inter_preimage (chartAt H2 (f w)).open_target e₂.open_source).preimage
            J2.continuous_symm).mem_nhds ⟨by change J2.symm (J2 (chartAt H2 (f w) (f w))) ∈ _; rw [J2.left_inv]; exact (chartAt H2 (f w)).map_source (mem_chart_source _ _),
              by change (chartAt H2 (f w)).symm (J2.symm (J2 (chartAt H2 (f w) (f w)))) ∈ e₂.source
                 rw [J2.left_inv, (chartAt H2 (f w)).left_inv (mem_chart_source _ _)]; exact hw.2.2⟩)
      exact ((hsm.differentiableOn (by simp) _ hm).mono_of_mem_nhdsWithin hnb2).hasFDerivWithinAt
    have hpt1 : ((extChartAt J2 w) ∘ (e₁.extend J2).symm) (e₁.extend J2 w) = extChartAt J2 w w := by
      change extChartAt J2 w ((e₁.extend J2).symm (e₁.extend J2 w)) = _
      rw [e₁.extend_left_inv (I := J2) hw.1]
    have hpt2 : writtenInExtChartAt J2 J2 w f (extChartAt J2 w w) = extChartAt J2 (f w) (f w) := by
      change extChartAt J2 (f w) (f ((extChartAt J2 w).symm (extChartAt J2 w w))) = _
      rw [(extChartAt J2 w).left_inv (mem_extChartAt_source _)]
    have hc32 : HasFDerivWithinAt ((e₂.extend J2 ∘ (extChartAt J2 (f w)).symm) ∘ writtenInExtChartAt J2 J2 w f)
        (((tangentBundleCore J2 W₂).coordChange (achart H2 (f w)) i₂ (f w)).comp (mfderiv J2 J2 f w : E2 →L[ℝ] E2))
        (range J2) (extChartAt J2 w w) :=
      (hpt2.symm ▸ hc3).comp (extChartAt J2 w w) h2.hasMFDerivAt.2 (fun _ _ ↦ mem_range_self _)
    have hcomp := (hpt1.symm ▸ hc32).comp (e₁.extend J2 w) hc1 (fun _ _ ↦ mem_range_self _)
    have hcongr : g =ᶠ[𝓝[range J2] (e₁.extend J2 w)]
        (e₂.extend J2 ∘ (extChartAt J2 (f w)).symm) ∘ (writtenInExtChartAt J2 J2 w f ∘ ((extChartAt J2 w) ∘ (e₁.extend J2).symm)) := by
      let O' := (O ∩ f ⁻¹' (chartAt H2 (f w)).source) ∩ (chartAt H2 w).source
      have hO'o : IsOpen O' :=
        ((hf.continuousOn.mono (fun _ h ↦ h.2.1)).isOpen_inter_preimage hOo (chartAt H2 (f w)).open_source).inter (chartAt H2 w).open_source
      have hnb' : J2.symm ⁻¹' (e₁.target ∩ e₁.symm ⁻¹' O') ∈ 𝓝 (e₁.extend J2 w) :=
        ((e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target hO'o).preimage J2.continuous_symm).mem_nhds
          ⟨by change J2.symm (J2 (e₁ w)) ∈ e₁.target; rw [J2.left_inv]; exact e₁.map_source hw.1,
           by change e₁.symm (J2.symm (J2 (e₁ w))) ∈ O'; rw [J2.left_inv, e₁.left_inv hw.1]; exact ⟨⟨hw, mem_chart_source _ (f w)⟩, mem_chart_source _ w⟩⟩
      filter_upwards [inter_mem_nhdsWithin _ hnb'] with q ⟨_, _, hq2⟩
      simp only [g, comp_apply, writtenInExtChartAt]
      rw [(extChartAt J2 w).left_inv (by simpa [extChartAt] using (show (e₁.extend J2).symm q ∈ (chartAt H2 w).source from hq2.2)),
        (extChartAt J2 (f w)).left_inv (by simpa [extChartAt] using (show f ((e₁.extend J2).symm q) ∈ (chartAt H2 (f w)).source from hq2.1.2))]
    exact (hcomp.congr_of_eventuallyEq hcongr (by
      simp only [g, comp_apply, writtenInExtChartAt, OpenPartialHomeomorph.extend_left_inv e₁ hw.1,
        (extChartAt J2 w).left_inv (mem_extChartAt_source _), (extChartAt J2 (f w)).left_inv (mem_extChartAt_source _)])).fderivWithin
      (J2.uniqueDiffOn _ (mem_range_self _))
  let triv₁ := (unitTangentCore W₁).localTriv i₁
  let triv₂ := (unitTangentCore W₂).localTriv i₂
  have hlocal_eq : ∀ z : UnitTangentBundle2 W₁, z.proj ∈ O →
      pushUT f z = triv₂.toOpenPartialHomeomorph.symm
        (f z.proj, actUnit (fderivWithin ℝ g (e₁.extend J2 '' O) (e₁.extend J2 z.proj)) (triv₁ z).2) := fun z hz ↦ by
    have htr : triv₂ (pushUT f z) = (f z.proj, actUnit (fderivWithin ℝ g (e₁.extend J2 '' O) (e₁.extend J2 z.proj)) (triv₁ z).2) := by
      refine Prod.ext rfl ?_
      rw [hfd_eq z.proj hz]
      let A := (tangentBundleCore J2 W₁).coordChange i₁ (achart H2 z.proj) z.proj
      let B := (tangentBundleCore J2 W₁).coordChange (achart H2 z.proj) i₁ z.proj
      let L : E2 →L[ℝ] E2 := mfderiv J2 J2 f z.proj
      let C := (tangentBundleCore J2 W₂).coordChange (achart H2 (f z.proj)) i₂ (f z.proj)
      have hBA : ∀ v, A (B v) = v := fun v ↦ by
        have := (tangentBundleCore J2 W₁).coordChange_comp (achart H2 z.proj) i₁ (achart H2 z.proj) z.proj
          ⟨⟨mem_chart_source _ _, hz.1⟩, mem_chart_source _ _⟩ v
        rwa [(tangentBundleCore J2 W₁).coordChange_self _ _ (mem_chart_source _ _)] at this
      have hBne : B (e2ToR2.symm (z.2 : SmoothSphere 1).1) ≠ 0 := fun h0 ↦
        ne_zero_of_mem_unit_sphere (z.2 : SmoothSphere 1) (e2ToR2.symm.injective (by simpa [hBA] using congrArg A h0))
      have hLne : L (e2ToR2.symm (z.2 : SmoothSphere 1).1) ≠ 0 := fun h0 ↦
        ne_zero_of_mem_unit_sphere (z.2 : SmoothSphere 1)
          (e2ToR2.symm.injective ((hinj z.proj hz.2.1 (h0.trans (map_zero L).symm)).trans (map_zero _).symm))
      have hAB : (C.comp (L.comp A)).comp B = C.comp L :=
        ContinuousLinearMap.ext fun v ↦ by simp [ContinuousLinearMap.comp_apply, hBA]
      change actUnit C (actUnit L z.2) = actUnit (C.comp (L.comp A)) (actUnit B z.2)
      rw [actUnit_comp hLne, actUnit_comp hBne, hAB]
    rw [← htr]; exact (triv₂.left_inv hz.2.2).symm
  have hcont_rhs : ContinuousAt (fun z : UnitTangentBundle2 W₁ ↦
      triv₂.toOpenPartialHomeomorph.symm
        (f z.proj, actUnit (fderivWithin ℝ g (e₁.extend J2 '' O) (e₁.extend J2 z.proj)) (triv₁ z).2)) z₀ := by
    have hL_cont : ContinuousOn (fun z : UnitTangentBundle2 W₁ ↦
        fderivWithin ℝ g (e₁.extend J2 '' O) (e₁.extend J2 z.proj)) (UnitTangentBundle2.baseProj ⁻¹' O) :=
      hfd_cont.comp ((J2.continuous.comp_continuousOn (e₁.continuousOn_toFun.mono inter_subset_left)).comp
        UnitTangentBundle2.continuous_baseProj.continuousOn (fun _ h ↦ h)) (fun _ h ↦ ⟨_, h, rfl⟩)
    have hact_cont : ContinuousOn (fun z : UnitTangentBundle2 W₁ ↦
        actUnit (fderivWithin ℝ g (e₁.extend J2 '' O) (e₁.extend J2 z.proj)) (triv₁ z).2)
        (UnitTangentBundle2.baseProj ⁻¹' O) :=
      contMDiffOn_normalizeR2.continuousOn.comp
        (e2ToR2.continuous.comp_continuousOn (hL_cont.clm_apply
          (e2ToR2.symm.continuous.comp_continuousOn (continuous_subtype_val.comp_continuousOn
            (continuous_snd.comp_continuousOn (triv₁.continuousOn_toFun.mono (fun _ h ↦ h.1)))))))
        fun z hz h0 ↦ by
          have hv0 : fderivWithin ℝ g (e₁.extend J2 '' O) (e₁.extend J2 z.proj) (e2ToR2.symm (triv₁ z).2.1) = 0 :=
            e2ToR2.injective (by simpa using h0)
          rw [hfd_eq z.proj hz] at hv0
          let A := (tangentBundleCore J2 W₁).coordChange i₁ (achart H2 z.proj) z.proj
          let B := (tangentBundleCore J2 W₁).coordChange (achart H2 z.proj) i₁ z.proj
          let C := (tangentBundleCore J2 W₂).coordChange (achart H2 (f z.proj)) i₂ (f z.proj)
          let Cinv := (tangentBundleCore J2 W₂).coordChange i₂ (achart H2 (f z.proj)) (f z.proj)
          have hCinv : ∀ v, Cinv (C v) = v := fun v ↦ by
            have := (tangentBundleCore J2 W₂).coordChange_comp (achart H2 (f z.proj)) i₂ (achart H2 (f z.proj)) (f z.proj)
              ⟨⟨mem_chart_source _ _, hz.2.2⟩, mem_chart_source _ _⟩ v
            rwa [(tangentBundleCore J2 W₂).coordChange_self _ _ (mem_chart_source _ _)] at this
          have hv0' : C ((mfderiv J2 J2 f z.proj : E2 →L[ℝ] E2) (A (e2ToR2.symm (triv₁ z).2.1))) = 0 := hv0
          have h1 : (mfderiv J2 J2 f z.proj : E2 →L[ℝ] E2) (A (e2ToR2.symm (triv₁ z).2.1)) = 0 :=
            (hCinv _).symm.trans ((congrArg Cinv hv0').trans (map_zero Cinv))
          have h2 : A (e2ToR2.symm (triv₁ z).2.1) = 0 := hinj z.proj hz.2.1 (h1.trans (map_zero _).symm)
          have hBA : ∀ v, B (A v) = v := fun v ↦ by
            have := (tangentBundleCore J2 W₁).coordChange_comp i₁ (achart H2 z.proj) i₁ z.proj
              ⟨⟨hz.1, mem_chart_source _ _⟩, hz.1⟩ v
            rwa [(tangentBundleCore J2 W₁).coordChange_self _ _ hz.1] at this
          exact ne_zero_of_mem_unit_sphere (triv₁ z).2
            (e2ToR2.symm.injective ((by simpa [hBA] using congrArg B h2 : e2ToR2.symm (triv₁ z).2.1 = 0).trans (map_zero _).symm))
    have hpair : ContinuousAt (fun z : UnitTangentBundle2 W₁ ↦
        (f z.proj, actUnit (fderivWithin ℝ g (e₁.extend J2 '' O) (e₁.extend J2 z.proj)) (triv₁ z).2)) z₀ :=
      (((hf w₀ hz₀).continuousWithinAt.continuousAt (hUo.mem_nhds hz₀)).comp
        UnitTangentBundle2.continuous_baseProj.continuousAt).prodMk
        (hact_cont.continuousAt ((hOo.preimage UnitTangentBundle2.continuous_baseProj).mem_nhds hw₀O))
    exact (triv₂.continuousOn_invFun.continuousAt (triv₂.open_target.mem_nhds ⟨mem_chart_source _ _, mem_univ _⟩)).comp hpair
  refine (hcont_rhs.congr ?_).continuousWithinAt
  filter_upwards [(hOo.preimage UnitTangentBundle2.continuous_baseProj).mem_nhds hw₀O] with z hz
  exact (hlocal_eq z hz).symm

/-- Open partial homeomorphism on `UnitTangentBundle2` induced by a diffeomorphism between opens. -/
def pushUTOpenHomeo {U₁ : Opens W₁} {U₂ : Opens W₂} (e : Diffeomorph J2 J2 U₁ U₂ ∞)
    (f : W₁ → W₂) (g : W₂ → W₁)
    (hf : ∀ w : U₁, f w.1 = (e w).1) (hg : ∀ w : U₂, g w.1 = (e.symm w).1) :
    OpenPartialHomeomorph (UnitTangentBundle2 W₁) (UnitTangentBundle2 W₂) := by
  have hf_md : ContMDiffOn J2 J2 ∞ f U₁ := fun w hw ↦
    ((contMDiffAt_subtype_iff (U := U₁) (x := ⟨w, hw⟩)).mp
      ((contMDiff_subtype_val.comp e.contMDiff).contMDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall fun x : U₁ ↦ hf x))).contMDiffWithinAt
  have hg_md : ContMDiffOn J2 J2 ∞ g U₂ := fun w hw ↦
    ((contMDiffAt_subtype_iff (U := U₂) (x := ⟨w, hw⟩)).mp
      ((contMDiff_subtype_val.comp e.symm.contMDiff).contMDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall fun x : U₂ ↦ hg x))).contMDiffWithinAt
  have hgf : ∀ w ∈ (U₁ : Set W₁), g ∘ f =ᶠ[𝓝 w] id := fun w hw ↦ by
    filter_upwards [U₁.isOpen.mem_nhds hw] with x hx
    change g (f x) = x; rw [hf ⟨x, hx⟩, hg (e ⟨x, hx⟩), e.symm_apply_apply]
  have hfg : ∀ w ∈ (U₂ : Set W₂), f ∘ g =ᶠ[𝓝 w] id := fun w hw ↦ by
    filter_upwards [U₂.isOpen.mem_nhds hw] with x hx
    change f (g x) = x; rw [hg ⟨x, hx⟩, hf (e.symm ⟨x, hx⟩), e.apply_symm_apply]
  have hinj_f : ∀ w ∈ (U₁ : Set W₁), Injective (mfderiv J2 J2 f w) := fun w hw ↦ by
    have h1 := ((hf_md w hw).contMDiffAt (U₁.isOpen.mem_nhds hw)).mdifferentiableAt (by simp)
    have h2 := ((hg_md (f w) (hf ⟨w, hw⟩ ▸ (e ⟨w, hw⟩).2)).contMDiffAt
      (U₂.isOpen.mem_nhds (hf ⟨w, hw⟩ ▸ (e ⟨w, hw⟩).2))).mdifferentiableAt (by simp)
    have hc : (mfderiv J2 J2 g (f w)).comp (mfderiv J2 J2 f w) = ContinuousLinearMap.id ℝ (TangentSpace J2 w) := by
      rw [← mfderiv_comp w h2 h1, (hgf w hw).mfderiv_eq, mfderiv_id]
    intro v₁ v₂ h
    have hv := fun v : E2 ↦ congrArg (fun L : TangentSpace J2 w →L[ℝ] TangentSpace J2 w ↦ L v) hc
    exact (hv v₁).symm.trans ((congrArg (mfderiv J2 J2 g (f w)) h).trans (hv v₂))
  have hinj_g : ∀ w ∈ (U₂ : Set W₂), Injective (mfderiv J2 J2 g w) := fun w hw ↦ by
    have h1 := ((hg_md w hw).contMDiffAt (U₂.isOpen.mem_nhds hw)).mdifferentiableAt (by simp)
    have h2 := ((hf_md (g w) (hg ⟨w, hw⟩ ▸ (e.symm ⟨w, hw⟩).2)).contMDiffAt
      (U₁.isOpen.mem_nhds (hg ⟨w, hw⟩ ▸ (e.symm ⟨w, hw⟩).2))).mdifferentiableAt (by simp)
    have hc : (mfderiv J2 J2 f (g w)).comp (mfderiv J2 J2 g w) = ContinuousLinearMap.id ℝ (TangentSpace J2 w) := by
      rw [← mfderiv_comp w h2 h1, (hfg w hw).mfderiv_eq, mfderiv_id]
    intro v₁ v₂ h
    have hv := fun v : E2 ↦ congrArg (fun L : TangentSpace J2 w →L[ℝ] TangentSpace J2 w ↦ L v) hc
    exact (hv v₁).symm.trans ((congrArg (mfderiv J2 J2 f (g w)) h).trans (hv v₂))
  exact
    { toFun := pushUT f, invFun := pushUT g
      source := UnitTangentBundle2.baseProj ⁻¹' U₁, target := UnitTangentBundle2.baseProj ⁻¹' U₂
      map_source' := fun z hz ↦ by change f z.proj ∈ (U₂ : Set W₂); rw [hf ⟨z.proj, hz⟩]; exact (e ⟨z.proj, hz⟩).2
      map_target' := fun z hz ↦ by change g z.proj ∈ (U₁ : Set W₁); rw [hg ⟨z.proj, hz⟩]; exact (e.symm ⟨z.proj, hz⟩).2
      left_inv' := fun z hz ↦ by
        rw [← pushUT_comp (((hf_md z.proj hz).contMDiffAt (U₁.isOpen.mem_nhds hz)).mdifferentiableAt (by simp))
          (((hg_md (f z.proj) (hf ⟨z.proj, hz⟩ ▸ (e ⟨z.proj, hz⟩).2)).contMDiffAt
            (U₂.isOpen.mem_nhds (hf ⟨z.proj, hz⟩ ▸ (e ⟨z.proj, hz⟩).2))).mdifferentiableAt (by simp)) (hinj_f z.proj hz),
          pushUT_congr (hgf z.proj hz), pushUT_id]
      right_inv' := fun z hz ↦ by
        rw [← pushUT_comp (((hg_md z.proj hz).contMDiffAt (U₂.isOpen.mem_nhds hz)).mdifferentiableAt (by simp))
          (((hf_md (g z.proj) (hg ⟨z.proj, hz⟩ ▸ (e.symm ⟨z.proj, hz⟩).2)).contMDiffAt
            (U₁.isOpen.mem_nhds (hg ⟨z.proj, hz⟩ ▸ (e.symm ⟨z.proj, hz⟩).2))).mdifferentiableAt (by simp)) (hinj_g z.proj hz),
          pushUT_congr (hfg z.proj hz), pushUT_id]
      open_source := U₁.isOpen.preimage UnitTangentBundle2.continuous_baseProj
      open_target := U₂.isOpen.preimage UnitTangentBundle2.continuous_baseProj
      continuousOn_toFun := continuousOn_pushUT U₁.isOpen hf_md hinj_f
      continuousOn_invFun := continuousOn_pushUT U₂.isOpen hg_md hinj_g }

lemma collarNormalSection_postCompOpen {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    {U₁ : Opens W₁} {U₂ : Opens W₂} (e : Diffeomorph J2 J2 U₁ U₂ ∞)
    (c : BoundaryCollar (𝓡 1) ∞ M W₁) (hsub : c.target ⊆ U₁)
    (f : W₁ → W₂) (hf : ∀ w : U₁, f w.1 = (e w).1) (s : ℝ) (x : M) :
    collarNormalSection (c.postCompOpen e hsub) s x = pushUT f (collarNormalSection c s x) := by
  have hmem : c.bdy x ∈ (U₁ : Set W₁) := hsub (c.bdy_mem_target x)
  have hf_at : MDifferentiableAt J2 J2 f (c.bdy x) :=
    ((contMDiffAt_subtype_iff (U := U₁) (x := ⟨c.bdy x, hmem⟩)).mp
      ((contMDiff_subtype_val.comp e.contMDiff).contMDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall fun w : U₁ ↦ hf w))).mdifferentiableAt (by simp)
  have hc_at : MDifferentiableAt J2 J2 (c.extendVal (c.bdy x)) (x, 0) :=
    ((c.contMDiffOn_extendVal (c.bdy x)).contMDiffAt
      ((isOpen_collarDomain M).mem_nhds (mem_collarDomain_zero x))).mdifferentiableAt (by simp)
  have heq : (c.postCompOpen e hsub).extendVal ((c.postCompOpen e hsub).bdy x) =ᶠ[𝓝 (x, 0)]
      f ∘ c.extendVal (c.bdy x) := by
    filter_upwards [(isOpen_collarDomain M).mem_nhds (mem_collarDomain_zero x)] with p hp
    rw [BoundaryCollar.extendVal_of_lt _ _ hp, comp_apply, BoundaryCollar.extendVal_of_lt _ _ hp]
    exact (hf ⟨c.val ⟨p, hp⟩, hsub (c.val_mem_target _)⟩).symm
  have h0val : c.extendVal (c.bdy x) (x, 0) = c.bdy x := c.extendVal_of_lt (c.bdy x) (mem_collarDomain_zero x)
  have hf_at' : MDifferentiableAt J2 J2 f (c.extendVal (c.bdy x) (x, 0)) := h0val.symm ▸ hf_at
  let Lf : E2 →L[ℝ] E2 := mfderiv J2 J2 f (c.bdy x)
  let Lc : E2 →L[ℝ] E2 := mfderiv J2 J2 (c.extendVal (c.bdy x)) (x, 0)
  have hne : Lc (e2ToR2.symm (normalizeR2 (e2ToR2 (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))).1) ≠ 0 := by
    let v : E2 := (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hcomp_id : c.extendSymmVal (x, 0) ∘ c.extendVal (c.bdy x) =ᶠ[𝓝 (x, 0)] id := by
      filter_upwards [(isOpen_collarDomain M).mem_nhds (mem_collarDomain_zero x)] with p hp
      simp [c.extendVal_of_lt _ hp, c.extendSymmVal_of_mem _ (c.val_mem_target _), c.symmVal_val]
    have hg_at : MDifferentiableAt J2 J2 (c.extendSymmVal (x, 0)) (c.extendVal (c.bdy x) (x, 0)) :=
      h0val.symm ▸ ((c.contMDiffOn_extendSymmVal (x, 0)).contMDiffAt
        (c.isOpen_target.mem_nhds (c.bdy_mem_target x))).mdifferentiableAt (by simp)
    have hlinv := (mfderiv_comp (I := J2) (I' := J2) (I'' := J2) (x, (0 : EuclideanHalfSpace 1)) hg_at hc_at).symm.trans
      (hcomp_id.mfderiv_eq.trans mfderiv_id)
    intro h0
    have h1 := congrArg (mfderiv J2 J2 (c.extendSymmVal (x, 0)) (c.extendVal (c.bdy x) (x, 0))) h0
    have h2 : ((mfderiv J2 J2 (c.extendSymmVal (x, 0)) (c.extendVal (c.bdy x) (x, 0))).comp
        (mfderiv J2 J2 (c.extendVal (c.bdy x)) (x, 0))) (e2ToR2.symm (normalizeR2 (e2ToR2 v)).1) = 0 :=
      h1.trans (map_zero _)
    rw [hlinv] at h2
    have h2' : e2ToR2.symm (normalizeR2 (e2ToR2 v)).1 = 0 := h2
    exact ne_zero_of_mem_unit_sphere (normalizeR2 (e2ToR2 v)) (e2ToR2.symm.injective (h2'.trans (map_zero _).symm))
  have hcmp : (mfderiv J2 J2 ((c.postCompOpen e hsub).extendVal ((c.postCompOpen e hsub).bdy x)) (x, 0) : E2 →L[ℝ] E2) =
      Lf.comp Lc := by
    rw [heq.mfderiv_eq]
    have h1 := mfderiv_comp (I := J2) (I' := J2) (I'' := J2) (x, (0 : EuclideanHalfSpace 1)) hf_at' hc_at
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change mfderiv J2 J2 (f ∘ c.extendVal (c.bdy x)) (x, 0) v = Lf (Lc v)
    rw [h1, ContinuousLinearMap.comp_apply]; dsimp only [Lf, Lc]; rw [h0val]; rfl
  refine Bundle.TotalSpace.ext (hf ⟨c.bdy x, hmem⟩).symm (heq_of_eq ?_)
  change actUnit (mfderiv J2 J2 ((c.postCompOpen e hsub).extendVal _) (x, 0) : E2 →L[ℝ] E2) _ =
    actUnit Lf (actUnit Lc _)
  rw [hcmp, actUnit_comp hne]

end PushUT

/-! ### 3. Empty `SpinStructure2` -/

namespace SpinStructure2

/-- The unique 2-dimensional spin structure on `PEmpty`. -/
def empty : SpinStructure2.{u} PEmpty.{u + 1} where
  toCover := SmoothDoubleCover.ofTopDoubleCover I_UT PEmpty.{u + 1}
    (fun q ↦ q.elim) (fun q ↦ q.elim) continuous_of_discreteTopology continuous_of_discreteTopology
    (fun q ↦ q.elim) (fun q ↦ q.elim) (fun q ↦ q.elim)
    (fun z ↦ z.proj.elim) (fun q ↦ q.elim) (fun q ↦ q.elim)
  fiber_connected w := w.elim

end SpinStructure2

end SymmetryPhysics.Topology.GeometricBordism
