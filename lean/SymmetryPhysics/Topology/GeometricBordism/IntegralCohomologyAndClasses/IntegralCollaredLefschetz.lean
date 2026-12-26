/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralPoincareDuality
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.CollarCompactCohomology

/-!
# Integral Collared Lefschetz Duality

For any compact Hausdorff smooth `(d + 1)`-manifold with boundary `W` modelled on
`(𝓡 d).prod (𝓡∂ 1)`, equipped with a `TopologicalBoundaryCollar W ∂W` and an integral orientation
`O_int` on its open interior `∂Wᶜ`, this module constructs:

1. **Collar homotopy and excision equivalences over `ℤ`:**
   `intCollarInteriorHomologyEquiv`, `intCollarRetractHomologyEquiv`,
   `intCollarRetractCohomologyEquiv`, and `intCollarCompactCohomologyEquiv`.
2. **Relative integral fundamental class and Lefschetz duality:**
   `intCollaredFundRel C O_int ∈ H_{d+1}(W, ∂W; ℤ)`, collar-radius independence
   `intCollaredFundRel_eq_of_eps`, cap-product compatibility `intCollaredFundRel_cap_compat`,
   and the Lefschetz duality isomorphism
   `intCollaredManifold_lefschetzDualityEquiv : H^k(W, ∂W; ℤ) ≃ₗ[ℤ] H_{d+1-k}(W; ℤ)`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff CategoryTheory Opposite
open scoped Classical BigOperators
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

/-- Canonical `SSet` isomorphism between `subspaceSubcomplex X A` and `topSSet ↥A`. -/
def intSubspaceSSetIso (X : Type) [TopologicalSpace X] (A : Set X) :
    (subspaceSubcomplex X A : SSet.{0}) ≅ topSSet ↥A :=
  (subspaceSSetIso X A).symm

/-- Integral top-degree Kronecker pairing `⟨α, z⟩ ∈ ℤ` on a topological space `X`. -/
abbrev intTopKronecker {X : Type} [TopologicalSpace X] (n : ℕ)
    (α : IntTopCohomology X n) (z : IntTopHomology X n) : ℤ :=
  intHomologyKronecker (topSSet X) n α z

/-! ### 1. Integral Collar Homotopy and Retraction Equivalences -/

section CollarRetraction

variable {W : Type} [TopologicalSpace W] [T2Space W] {bdy : Set W}
  (C : TopologicalBoundaryCollar W bdy)

private lemma continuous_collarGluedHomotopy {m : ℝ} (hm1 : m < 1)
    (coord : unitInterval → Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1)
    (hcoordCont : Continuous (fun p : unitInterval × Set.Ico (0 : ℝ) 1 => coord p.1 p.2))
    (hself : ∀ s (t : Set.Ico (0 : ℝ) 1), m ≤ t.1 → coord s t = t) :
    Continuous (fun p : unitInterval × W =>
      if h : p.2 ∈ C.collarSet then
        let q := C.collarHomeo.symm ⟨p.2, h⟩
        (C.collarHomeo (q.1, coord p.1 q.2) : W)
      else p.2) := by
  let mIco : Set (Set.Ico (0 : ℝ) 1) := {t | t.1 ≤ m}
  have hmComp : IsCompact mIco := by
    have himg : mIco = (fun x : Set.Icc (0 : ℝ) m =>
        (⟨x.1, x.2.1, lt_of_le_of_lt x.2.2 hm1⟩ : Set.Ico (0 : ℝ) 1)) '' Set.univ := by
      ext t; exact ⟨fun ht => ⟨⟨t.1, t.2.1, ht⟩, trivial, rfl⟩, by rintro ⟨x, _, rfl⟩; exact x.2.2⟩
    rw [himg]; exact isCompact_univ.image (continuous_subtype_val.subtype_mk _)
  let K : Set W := (fun p : C.B × Set.Ico (0 : ℝ) 1 => (C.collarHomeo p : W)) '' (Set.univ ×ˢ mIco)
  have hKclosed : IsClosed K :=
    ((isCompact_univ.prod hmComp).image (continuous_subtype_val.comp C.collarHomeo.continuous)).isClosed
  let F : unitInterval × W → W := fun p =>
    if h : p.2 ∈ C.collarSet then (C.collarHomeo ((C.collarHomeo.symm ⟨p.2, h⟩).1, coord p.1 (C.collarHomeo.symm ⟨p.2, h⟩).2) : W)
    else p.2
  let hq : Continuous (fun x : ↥((Set.univ : Set unitInterval) ×ˢ C.collarSet) => C.collarHomeo.symm ⟨x.1.2, x.2.2⟩) :=
    C.collarHomeo.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  have hCont₁ : ContinuousOn F ((Set.univ : Set unitInterval) ×ˢ C.collarSet) :=
    continuousOn_iff_continuous_domRestrict.mpr <| (continuous_subtype_val.comp (C.collarHomeo.continuous.comp
      ((continuous_fst.comp hq).prodMk (hcoordCont.comp ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_snd.comp hq)))))).congr
      fun ⟨⟨s, w⟩, ⟨_, hw⟩⟩ => by change _ = F (s, w); simp [F, hw]
  have hCont₂ : ContinuousOn F ((Set.univ : Set unitInterval) ×ˢ Kᶜ) := continuous_snd.continuousOn.congr fun ⟨s, w⟩ ⟨_, hw⟩ => by
    by_cases h : w ∈ C.collarSet
    · simp only [F, dif_pos h]; let q := C.collarHomeo.symm ⟨w, h⟩
      rw [hself s q.2 (le_of_not_ge fun hle => hw ⟨q, ⟨trivial, hle⟩, congrArg Subtype.val (C.collarHomeo.apply_symm_apply ⟨w, h⟩)⟩)]
      exact congrArg Subtype.val (C.collarHomeo.apply_symm_apply ⟨w, h⟩)
    · exact dif_neg h
  rw [continuous_iff_continuousAt]; intro p
  by_cases h : p.2 ∈ C.collarSet
  · exact hCont₁.continuousAt ((isOpen_univ.prod C.isOpen_collarSet).mem_nhds ⟨trivial, h⟩)
  · exact hCont₂.continuousAt ((isOpen_univ.prod hKclosed.isOpen_compl).mem_nhds ⟨trivial, fun ⟨q, _, hq⟩ => h (hq ▸ (C.collarHomeo q).2)⟩)

private def intCollarPushCoord (s : unitInterval) (t : Set.Ico (0 : ℝ) 1) : Set.Ico (0 : ℝ) 1 :=
  ⟨(1 - (s : ℝ)) * t.1 + (s : ℝ) * max (1 / 4 + t.1 / 2) t.1, by
    have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t.2.1; have ht1 := t.2.2
    have hm0 : 0 ≤ max (1 / 4 + t.1 / 2) t.1 := le_trans ht0 (le_max_right _ _)
    have hm1 : max (1 / 4 + t.1 / 2) t.1 < 1 := max_lt (by linarith) ht1
    refine ⟨by nlinarith, ?_⟩
    by_cases hs : (s : ℝ) = 0; · simp [hs, ht1]
    · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hs); nlinarith⟩

/-- Inclusion of the open interior `bdyᶜ ↪ W` induces `H_m(bdyᶜ; ℤ) ≃ₗ[ℤ] H_m(W; ℤ)`. -/
def intCollarInteriorHomologyEquiv (m : ℕ) :
    IntTopHomology ↥(bdyᶜ : Set W) m ≃ₗ[ℤ] IntTopHomology W m := by
  let pushF : unitInterval × W → W := fun p =>
    if h : p.2 ∈ C.collarSet then
      (C.collarHomeo ((C.collarHomeo.symm ⟨p.2, h⟩).1, intCollarPushCoord p.1 (C.collarHomeo.symm ⟨p.2, h⟩).2) : W)
    else p.2
  have hContH : Continuous pushF := continuous_collarGluedHomotopy C (m := 1 / 2) (by norm_num)
    intCollarPushCoord
    (Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const 2)).max
          (continuous_subtype_val.comp continuous_snd)))) _)
    (fun s t ht => Subtype.ext (by
      have hm : max (1 / 4 + t.1 / 2) t.1 = t.1 := max_eq_right (by linarith)
      change (1 - (s : ℝ)) * t.1 + (s : ℝ) * max (1 / 4 + t.1 / 2) t.1 = t.1; rw [hm]; ring))
  have h0 : ∀ w : W, pushF (0, w) = w := fun w => by
    by_cases h : w ∈ C.collarSet
    · simp only [pushF, dif_pos h]
      have hc : intCollarPushCoord 0 (C.collarHomeo.symm ⟨w, h⟩).2 = (C.collarHomeo.symm ⟨w, h⟩).2 :=
        Subtype.ext (by change (1 - (0 : ℝ)) * _ + (0 : ℝ) * _ = _; ring)
      rw [hc]; exact congrArg Subtype.val (C.collarHomeo.apply_symm_apply ⟨w, h⟩)
    · exact dif_neg h
  have h1_mem : ∀ w : W, pushF (1, w) ∈ bdyᶜ := fun w => by
    by_cases h : w ∈ C.collarSet
    · simp only [pushF, dif_pos h, Set.mem_compl_iff, C.mem_bdy_iff]
      have ht0 := (C.collarHomeo.symm ⟨w, h⟩).2.2.1
      have hm : 1 / 4 ≤ max (1 / 4 + (C.collarHomeo.symm ⟨w, h⟩).2.1 / 2) (C.collarHomeo.symm ⟨w, h⟩).2.1 :=
        le_trans (by linarith) (le_max_left _ _)
      change (1 - (1 : ℝ)) * _ + (1 : ℝ) * _ ≠ 0; linarith
    · simp only [pushF, dif_neg h]; exact fun hw => h (C.bdy_subset_collar hw)
  have hpres : ∀ (s : unitInterval) (w : ↥(bdyᶜ : Set W)), pushF (s, w.1) ∈ bdyᶜ := fun s w => by
    by_cases h : w.1 ∈ C.collarSet
    · simp only [pushF, dif_pos h, Set.mem_compl_iff, C.mem_bdy_iff]
      let q := C.collarHomeo.symm ⟨w.1, h⟩
      have hqpos : 0 < q.2.1 := lt_of_le_of_ne q.2.2.1 fun h0' => w.2 (by
        have := (C.mem_bdy_iff q).mpr h0'.symm; rwa [congrArg Subtype.val (C.collarHomeo.apply_symm_apply ⟨w.1, h⟩)] at this)
      have hm : q.2.1 ≤ max (1 / 4 + q.2.1 / 2) q.2.1 := le_max_right _ _
      have hs0 := s.2.1
      change (1 - (s : ℝ)) * q.2.1 + (s : ℝ) * max (1 / 4 + q.2.1 / 2) q.2.1 ≠ 0; nlinarith
    · simp only [pushF, dif_neg h]; exact w.2
  let r : C(W, ↥(bdyᶜ : Set W)) :=
    ⟨fun w => ⟨pushF (1, w), h1_mem w⟩, (hContH.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hW : ContinuousMap.Homotopy (ContinuousMap.id W) ((collarIncl bdy).comp r) := ⟨⟨pushF, hContH⟩, h0, fun _ => rfl⟩
  have hInt : ContinuousMap.Homotopy (ContinuousMap.id ↥(bdyᶜ : Set W)) (r.comp (collarIncl bdy)) :=
    ⟨⟨fun p => ⟨pushF (p.1, p.2.1), hpres p.1 p.2⟩,
      (hContH.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
      fun w => Subtype.ext (h0 w.1), fun _ => rfl⟩
  have hcomp_id : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (g : C(Y, X)),
      ContinuousMap.Homotopy (ContinuousMap.id X) (g.comp f) →
      (intTopHomologyMap g m).comp (intTopHomologyMap f m) = LinearMap.id := fun f g H =>
    LinearMap.ext fun z => by
      have hc : intTopHomologyMap g m (intTopHomologyMap f m z) = intTopHomologyMap (g.comp f) m z :=
        Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ m) (Subtype.ext (by
          change intChainMap (topSSetMap g) m (intChainMap (topSSetMap f) m c.1) = _
          rw [← intChainMap_comp, ← TopCat.toSSet.map_comp]; rfl))
      rw [LinearMap.comp_apply, LinearMap.id_apply, hc, ← intTopHomologyMap_eq_of_homotopy H m]
      exact Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ m) (Subtype.ext (by
        change intChainMap (topSSetMap (ContinuousMap.id _)) m c.1 = c.1
        rw [show topSSetMap (ContinuousMap.id _) = 𝟙 _ from TopCat.toSSet.map_id _, intChainMap_id]))
  exact LinearEquiv.ofLinearMap (intTopHomologyMap (collarIncl bdy) m) (intTopHomologyMap r m)
    (hcomp_id r (collarIncl bdy) hW) (hcomp_id (collarIncl bdy) r hInt)

@[simp] lemma intCollarInteriorHomologyEquiv_apply (m : ℕ) (z : IntTopHomology ↥(bdyᶜ : Set W) m) :
    intCollarInteriorHomologyEquiv C m z = intTopHomologyMap (collarIncl bdy) m z := rfl

private def collarSquashStep {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (s : unitInterval) (t : Set.Ico (0 : ℝ) 1) : Set.Ico (0 : ℝ) 1 :=
  let m : ℝ := (1 + ε) / 2
  let sq : ℝ := max 0 (min t.1 (m * (t.1 - ε) / (m - ε)))
  ⟨(1 - (s : ℝ)) * t.1 + (s : ℝ) * sq, by
    have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t.2.1; have ht1 := t.2.2
    have hsq0 : 0 ≤ sq := le_max_left _ _; have hsqle : sq ≤ t.1 := max_le ht0 (min_le_left _ _)
    exact ⟨by nlinarith, by nlinarith⟩⟩

private lemma collarSquash_pairHomotopy {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ r : C(W, W), Set.MapsTo r (collarNbhd C ε) bdy ∧
      ∃ H : ContinuousMap.Homotopy (ContinuousMap.id W) r,
        (∀ t w, w ∈ bdy → H (t, w) ∈ bdy) ∧ (∀ t w, w ∈ collarNbhd C ε → H (t, w) ∈ collarNbhd C ε) := by
  let m : ℝ := (1 + ε) / 2
  have hm_sub : 0 < m - ε := by dsimp [m]; linarith
  have hsq_zero : ∀ {t : ℝ}, t ≤ ε → max 0 (min t (m * (t - ε) / (m - ε))) = 0 := fun ht =>
    max_eq_left (le_trans (min_le_right _ _)
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by dsimp [m]; linarith) (by linarith)) hm_sub.le))
  let F : unitInterval × W → W := fun p =>
    if h : p.2 ∈ C.collarSet then
      (C.collarHomeo ((C.collarHomeo.symm ⟨p.2, h⟩).1, collarSquashStep hε hε1 p.1 (C.collarHomeo.symm ⟨p.2, h⟩).2) : W)
    else p.2
  have hC : Continuous F := continuous_collarGluedHomotopy C (m := m) (by dsimp [m]; linarith) (collarSquashStep hε hε1)
    (Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.max ((continuous_subtype_val.comp continuous_snd).min
        ((continuous_const.mul ((continuous_subtype_val.comp continuous_snd).sub continuous_const)).div_const _))))) _)
    (fun s t ht => Subtype.ext (by
      have hge : t.1 ≤ m * (t.1 - ε) / (m - ε) := by rw [le_div_iff₀ hm_sub]; dsimp [m] at ht ⊢; nlinarith
      have hsq : max 0 (min t.1 (m * (t.1 - ε) / (m - ε))) = t.1 := by rw [min_eq_left hge, max_eq_right t.2.1]
      change (1 - (s : ℝ)) * t.1 + (s : ℝ) * max 0 (min t.1 (m * (t.1 - ε) / (m - ε))) = t.1; rw [hsq]; ring))
  let r : C(W, W) := ⟨fun w => F (1, w), hC.comp (continuous_const.prodMk continuous_id)⟩
  have h0 : ∀ w, F (0, w) = w := fun w => by
    by_cases h : w ∈ C.collarSet
    · simp only [F, dif_pos h]
      have hst : collarSquashStep hε hε1 0 (C.collarHomeo.symm ⟨w, h⟩).2 = (C.collarHomeo.symm ⟨w, h⟩).2 :=
        Subtype.ext (by change (1 - (0 : ℝ)) * _ + (0 : ℝ) * _ = _; ring)
      rw [hst]; exact congrArg Subtype.val (C.collarHomeo.apply_symm_apply ⟨w, h⟩)
    · exact dif_neg h
  have hNbhd : ∀ (s : unitInterval) (w : W), w ∈ collarNbhd C ε → F (s, w) ∈ collarNbhd C ε := by
    rintro s _ ⟨q, hq, rfl⟩
    have hmem : (C.collarHomeo q : W) ∈ C.collarSet := (C.collarHomeo q).2
    simp only [F, dif_pos hmem]
    have hsym : C.collarHomeo.symm ⟨(C.collarHomeo q : W), hmem⟩ = q := C.collarHomeo.symm_apply_apply q
    refine ⟨(q.1, collarSquashStep hε hε1 s q.2), ?_, by rw [hsym]⟩
    change (1 - (s : ℝ)) * q.2.1 + (s : ℝ) * max 0 (min q.2.1 (m * (q.2.1 - ε) / (m - ε))) < ε
    rw [hsq_zero (le_of_lt hq), mul_zero, add_zero]
    have hq_lt : q.2.1 < ε := hq; have hs0 := s.2.1; have hq0 := q.2.2.1; nlinarith
  have hr_maps : Set.MapsTo r (collarNbhd C ε) bdy := by
    rintro _ ⟨q, hq, rfl⟩
    have hmem : (C.collarHomeo q : W) ∈ C.collarSet := (C.collarHomeo q).2
    change F (1, (C.collarHomeo q : W)) ∈ bdy; simp only [F, dif_pos hmem, C.mem_bdy_iff]
    have hsym : C.collarHomeo.symm ⟨(C.collarHomeo q : W), hmem⟩ = q := C.collarHomeo.symm_apply_apply q
    change (1 - (1 : ℝ)) * (C.collarHomeo.symm ⟨_, hmem⟩).2.1 +
      (1 : ℝ) * max 0 (min (C.collarHomeo.symm ⟨_, hmem⟩).2.1 (m * ((C.collarHomeo.symm ⟨_, hmem⟩).2.1 - ε) / (m - ε))) = 0
    rw [hsym, hsq_zero (le_of_lt hq)]; ring
  have hbdy : ∀ (s : unitInterval) (w : W), w ∈ bdy → F (s, w) ∈ bdy := fun s w hw => by
    have hmem : w ∈ C.collarSet := C.bdy_subset_collar hw
    simp only [F, dif_pos hmem, C.mem_bdy_iff]; let q := C.collarHomeo.symm ⟨w, hmem⟩
    have hq0 : q.2.1 = 0 := (C.mem_bdy_iff q).mp (by rwa [congrArg Subtype.val (C.collarHomeo.apply_symm_apply ⟨w, hmem⟩)])
    change (1 - (s : ℝ)) * q.2.1 + (s : ℝ) * max 0 (min q.2.1 (m * (q.2.1 - ε) / (m - ε))) = 0
    rw [hq0, hsq_zero hε.le]; ring
  exact ⟨r, hr_maps, ⟨⟨F, hC⟩, h0, fun _ => rfl⟩, hbdy, hNbhd⟩

/-- Pair homotopy equivalence `(W, bdy) ↪ (W, collarNbhd C ε)` on integral relative homology. -/
def intCollarRetractHomologyEquiv {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (m : ℕ) :
    IntTopRelHomology W bdy m ≃ₗ[ℤ] IntTopRelHomology W (collarNbhd C ε) m := by
  let r := (collarSquash_pairHomotopy C hε hε1).choose
  have hr : Set.MapsTo r (collarNbhd C ε) bdy := (collarSquash_pairHomotopy C hε hε1).choose_spec.1
  let H := (collarSquash_pairHomotopy C hε hε1).choose_spec.2.choose
  have hH := (collarSquash_pairHomotopy C hε hε1).choose_spec.2.choose_spec
  have hsub : Set.MapsTo (ContinuousMap.id W) bdy (collarNbhd C ε) := fun _ hw => bdy_subset_collarNbhd C hε hw
  have hrN : Set.MapsTo r (collarNbhd C ε) (collarNbhd C ε) := fun _ hw => hsub (hr hw)
  have hrB : Set.MapsTo r bdy bdy := fun _ hw => hr (hsub hw)
  refine LinearEquiv.ofLinearMap (intTopRelHomologyMap (ContinuousMap.id W) hsub m) (intTopRelHomologyMap r hr m) ?_ ?_
  · refine LinearMap.ext fun z => ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, intTopRelHomologyMap_comp_apply (h := r) (hh := hrN) (fun _ => rfl) m z,
      ← intTopRelHomologyMap_eq_of_pairHomotopy (f := ContinuousMap.id W) (g := r) (hf := fun _ h => h) ⟨H, hH.2⟩ m,
      intTopRelHomologyMap_id_apply]
  · refine LinearMap.ext fun z => ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, intTopRelHomologyMap_comp_apply (h := r) (hh := hrB) (fun _ => rfl) m z,
      ← intTopRelHomologyMap_eq_of_pairHomotopy (f := ContinuousMap.id W) (g := r) (hf := fun _ h => h) ⟨H, hH.1⟩ m,
      intTopRelHomologyMap_id_apply]

/-- Pair homotopy equivalence `(W, bdy) ↪ (W, collarNbhd C ε)` on integral relative cohomology. -/
def intCollarRetractCohomologyEquiv {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (m : ℕ) :
    IntTopRelCohomology W (collarNbhd C ε) m ≃ₗ[ℤ] IntTopRelCohomology W bdy m := by
  let r := (collarSquash_pairHomotopy C hε hε1).choose
  have hr : Set.MapsTo r (collarNbhd C ε) bdy := (collarSquash_pairHomotopy C hε hε1).choose_spec.1
  let H := (collarSquash_pairHomotopy C hε hε1).choose_spec.2.choose
  have hH := (collarSquash_pairHomotopy C hε hε1).choose_spec.2.choose_spec
  have hsub : Set.MapsTo (ContinuousMap.id W) bdy (collarNbhd C ε) := fun _ hw => bdy_subset_collarNbhd C hε hw
  have hrN : Set.MapsTo r (collarNbhd C ε) (collarNbhd C ε) := fun _ hw => hsub (hr hw)
  have hrB : Set.MapsTo r bdy bdy := fun _ hw => hr (hsub hw)
  have hcomp : ∀ {A B C' : Set W} (f g : C(W, W)) (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C')
      (h : C(W, W)) (hh : Set.MapsTo h A C'), (∀ w, g (f w) = h w) →
      ∀ α, intTopRelCohomologyMap f hf m (intTopRelCohomologyMap g hg m α) = intTopRelCohomologyMap h hh m α :=
    fun f g hf hg h hh hfg α => Quotient.inductionOn' α fun c => congrArg (intRelCohomologyMk _ _ m)
      (Subtype.ext (funext fun _ => congrArg c.1 (((TopCat.of W).toSSetObjEquiv _).injective (by ext _; exact hfg _))))
  have hid : ∀ {A : Set W} (α : IntTopRelCohomology W A m),
      intTopRelCohomologyMap (ContinuousMap.id W) (fun _ h => h) m α = α := fun α =>
    Quotient.inductionOn' α fun c => congrArg (intRelCohomologyMk _ _ m) (Subtype.ext (funext fun _ =>
      congrArg c.1 (((TopCat.of W).toSSetObjEquiv _).injective (by ext _; rfl))))
  refine LinearEquiv.ofLinearMap (intTopRelCohomologyMap (ContinuousMap.id W) hsub m) (intTopRelCohomologyMap r hr m) ?_ ?_
  · refine LinearMap.ext fun α => ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, hcomp _ _ _ _ r hrB (fun _ => rfl) α,
      ← intTopRelCohomologyMap_eq_of_pairHomotopy (f := ContinuousMap.id W) (g := r) (hf := fun _ h => h) ⟨H, hH.1⟩ m, hid]
  · refine LinearMap.ext fun α => ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, hcomp _ _ _ _ r hrN (fun _ => rfl) α,
      ← intTopRelCohomologyMap_eq_of_pairHomotopy (f := ContinuousMap.id W) (g := r) (hf := fun _ h => h) ⟨H, hH.2⟩ m, hid]

end CollarRetraction

/-! ### 2. Compactly Supported Cohomology, Relative Fundamental Class, and Lefschetz Duality -/

section IntegralLefschetz

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W] {bdy : Set W}
  (C : TopologicalBoundaryCollar W bdy)

omit [T2Space W] [CompactSpace W] in
private lemma collar_excision_cond {ε : ℝ} (hε : 0 < ε) : (bdyᶜ : Set W)ᶜ ⊆ interior (collarNbhd C ε) := by
  rw [compl_compl, (isOpen_collarNbhd C ε).interior_eq]; exact bdy_subset_collarNbhd C hε

omit [CompactSpace W] in
private lemma collar_closure_bdy_subset {ε : ℝ} (hε : 0 < ε) : closure bdy ⊆ interior (collarNbhd C ε) := by
  have hcl : IsClosed bdy := compl_compl bdy ▸ C.isOpen_bdyCompl.isClosed_compl
  rw [hcl.closure_eq, (isOpen_collarNbhd C ε).interior_eq]; exact bdy_subset_collarNbhd C hε

/-- Open excision `H_m(bdyᶜ, bdyᶜ ∩ collarNbhd C ε; ℤ) ≃ₗ H_m(W, collarNbhd C ε; ℤ)`. -/
def intCollarExcisionHomologyEquiv {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    IntTopRelHomology ↥(bdyᶜ : Set W) (Subtype.val ⁻¹' collarNbhd C ε) m ≃ₗ[ℤ] IntTopRelHomology W (collarNbhd C ε) m :=
  intTopRelHomology_excision_open C.isOpen_bdyCompl (collar_excision_cond C hε) m

/-- Open excision `H^m(W, collarNbhd C ε; ℤ) ≃ₗ H^m(bdyᶜ, bdyᶜ ∩ collarNbhd C ε; ℤ)`. -/
def intCollarExcisionCohomologyEquiv {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    IntTopRelCohomology W (collarNbhd C ε) m ≃ₗ[ℤ] IntTopRelCohomology ↥(bdyᶜ : Set W) (Subtype.val ⁻¹' collarNbhd C ε) m :=
  intTopRelCohomology_excision (collar_closure_bdy_subset C hε) m

def intCollarUnivHomologyEquiv {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    IntTopRelHomology ↥(Set.univ : Set ↥(bdyᶜ : Set W)) (uCompl (Set.univ : Set ↥(bdyᶜ : Set W)) (collarCompact C hε)) m ≃ₗ[ℤ]
      IntTopRelHomology ↥(bdyᶜ : Set W) (Subtype.val ⁻¹' collarNbhd C ε) m :=
  intTopRelHomologyEquivOfPairHomeomorph (Homeomorph.Set.univ ↥(bdyᶜ : Set W)) (fun u => mem_uCompl_collarCompact_iff C hε u) m

private def intCollarUnivCohomologyEquiv {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    IntTopRelCohomology ↥(bdyᶜ : Set W) (Subtype.val ⁻¹' collarNbhd C ε) m ≃ₗ[ℤ]
      IntTopRelCohomology ↥(Set.univ : Set ↥(bdyᶜ : Set W)) (uCompl (Set.univ : Set ↥(bdyᶜ : Set W)) (collarCompact C hε)) m :=
  let φ := Homeomorph.Set.univ ↥(bdyᶜ : Set W)
  LinearEquiv.ofLinearMap
    (intTopRelCohomologyMap ⟨φ, φ.continuous⟩ (fun u hu => (mem_uCompl_collarCompact_iff C hε u).mp hu) m)
    (intTopRelCohomologyMap ⟨φ.symm, φ.symm.continuous⟩ (fun x hx => (mem_uCompl_collarCompact_iff C hε _).mpr (by simpa [φ] using hx)) m)
    (LinearMap.ext fun α => Quotient.inductionOn' α fun c => congrArg (intRelCohomologyMk _ _ m)
      (Subtype.ext (funext fun _ => congrArg c.1 (((TopCat.of _).toSSetObjEquiv _).injective (by ext _; rfl)))))
    (LinearMap.ext fun α => Quotient.inductionOn' α fun c => congrArg (intRelCohomologyMk _ _ m)
      (Subtype.ext (funext fun _ => congrArg c.1 (((TopCat.of _).toSSetObjEquiv _).injective (by ext _; rfl)))))

/-- Combined collar-level homology equivalence `H_m(univ, uCompl (collarCompact C ε); ℤ) ≃ₗ H_m(W, bdy; ℤ)`. -/
def intCollarLevelHomologyEquiv {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (m : ℕ) :
    IntTopRelHomology ↥(Set.univ : Set ↥(bdyᶜ : Set W)) (uCompl (Set.univ : Set ↥(bdyᶜ : Set W)) (collarCompact C hε)) m ≃ₗ[ℤ]
      IntTopRelHomology W bdy m :=
  (intCollarUnivHomologyEquiv C hε m).trans ((intCollarExcisionHomologyEquiv C hε m).trans (intCollarRetractHomologyEquiv C hε hε1 m).symm)

/-- Combined collar-level cohomology equivalence `H^m(W, bdy; ℤ) ≃ₗ H^m(univ, uCompl (collarCompact C ε); ℤ)`. -/
def intCollarLevelCohomologyEquiv {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (m : ℕ) :
    IntTopRelCohomology W bdy m ≃ₗ[ℤ]
      IntTopRelCohomology ↥(Set.univ : Set ↥(bdyᶜ : Set W)) (uCompl (Set.univ : Set ↥(bdyᶜ : Set W)) (collarCompact C hε)) m :=
  (intCollarRetractCohomologyEquiv C hε hε1 m).symm.trans ((intCollarExcisionCohomologyEquiv C hε m).trans (intCollarUnivCohomologyEquiv C hε m))

private lemma intCollarLevelCohomologyEquiv_compat {ε₁ ε₂ : ℝ}
    (h₁ : 0 < ε₁) (h₁1 : ε₁ < 1) (h₂ : 0 < ε₂) (h₂1 : ε₂ < 1) (hle : ε₁ ≤ ε₂) (k : ℕ)
    (α : IntTopRelCohomology W bdy k) :
    intCompactRes (Set.univ : Set ↥(bdyᶜ : Set W)) k (collarCompact C h₂) (collarCompact C h₁)
        (collarCompact_antitone C h₁ h₂ hle) (intCollarLevelCohomologyEquiv C h₂ h₂1 k α) =
      intCollarLevelCohomologyEquiv C h₁ h₁1 k α := by
  let β₂ := (intCollarRetractCohomologyEquiv C h₂ h₂1 k).symm α
  let β₁ := (intCollarRetractCohomologyEquiv C h₁ h₁1 k).symm α
  have hβ : intTopRelCohomologyMap (ContinuousMap.id W) (fun _ h => collarNbhd_mono C hle h) k β₂ = β₁ := by
    apply (intCollarRetractCohomologyEquiv C h₁ h₁1 k).injective; rw [LinearEquiv.apply_symm_apply]
    exact (Quotient.inductionOn' β₂ fun _ => rfl :
      intTopRelCohomologyMap (ContinuousMap.id W) (fun _ h => bdy_subset_collarNbhd C h₁ h) k
        (intTopRelCohomologyMap (ContinuousMap.id W) (fun _ h => collarNbhd_mono C hle h) k β₂) =
        intTopRelCohomologyMap (ContinuousMap.id W) (fun _ h => bdy_subset_collarNbhd C h₂ h) k β₂).trans
      ((intCollarRetractCohomologyEquiv C h₂ h₂1 k).apply_symm_apply α)
  dsimp only [intCollarLevelCohomologyEquiv, LinearEquiv.trans_apply]
  change intCompactRes _ k _ _ _ (intCollarUnivCohomologyEquiv C h₂ k (intCollarExcisionCohomologyEquiv C h₂ k β₂)) =
    intCollarUnivCohomologyEquiv C h₁ k (intCollarExcisionCohomologyEquiv C h₁ k β₁)
  rw [← hβ]; exact Quotient.inductionOn' β₂ fun _ => rfl

lemma half_lt_one_real : (1 / 2 : ℝ) < 1 := by norm_num

/-- Canonical isomorphism `IntCompactCohomology Set.univ k ≃ₗ[ℤ] IntTopRelCohomology W bdy k`. -/
def intCollarCompactCohomologyEquiv (k : ℕ) :
    IntCompactCohomology (Set.univ : Set ↥(bdyᶜ : Set W)) k ≃ₗ[ℤ] IntTopRelCohomology W bdy k := by
  have hResBij : ∀ {ε₁ ε₂ : ℝ} (h₁ : 0 < ε₁) (h₁1 : ε₁ < 1) (h₂ : 0 < ε₂) (h₂1 : ε₂ < 1) (hle : ε₁ ≤ ε₂),
      Function.Bijective (intCompactRes (Set.univ : Set ↥(bdyᶜ : Set W)) k
        (collarCompact C h₂) (collarCompact C h₁) (collarCompact_antitone C h₁ h₂ hle)) := fun h₁ h₁1 h₂ h₂1 hle => by
    have hEq : (intCompactRes (Set.univ : Set ↥(bdyᶜ : Set W)) k
        (collarCompact C h₂) (collarCompact C h₁) (collarCompact_antitone C h₁ h₂ hle) : _ → _) =
        intCollarLevelCohomologyEquiv C h₁ h₁1 k ∘ (intCollarLevelCohomologyEquiv C h₂ h₂1 k).symm :=
      funext fun x => by
        have h := intCollarLevelCohomologyEquiv_compat C h₁ h₁1 h₂ h₂1 hle k ((intCollarLevelCohomologyEquiv C h₂ h₂1 k).symm x)
        rwa [LinearEquiv.apply_symm_apply] at h
    rw [hEq]; exact (intCollarLevelCohomologyEquiv C h₁ h₁1 k).bijective.comp (intCollarLevelCohomologyEquiv C h₂ h₂1 k).symm.bijective
  have hOfBij : Function.Bijective
      (intCompactCohomologyOf (Set.univ : Set ↥(bdyᶜ : Set W)) k (collarCompact C half_pos_real)) := by
    refine ⟨fun a b hab => ?_, fun x => ?_⟩
    · have h0 : intCompactCohomologyOf (Set.univ : Set ↥(bdyᶜ : Set W)) k (collarCompact C half_pos_real) (a - b) = 0 := by
        rw [map_sub, hab, sub_self]
      obtain ⟨K, hK0, hres⟩ := intCompactCohomologyOf_eq_zero_iff.mp h0
      obtain ⟨ε, hε, _, hKε⟩ := exists_collarCompact_ge C K
      let ε' := min ε (1 / 2)
      have hε' : 0 < ε' := lt_min hε half_pos_real
      have hε'_le : ε' ≤ 1 / 2 := min_le_right _ _
      have hKε' : K ≤ collarCompact C hε' := hKε.trans (collarCompact_antitone C hε' hε (min_le_left _ _))
      have hres' : intCompactRes _ k (collarCompact C half_pos_real) (collarCompact C hε')
          (collarCompact_antitone C hε' half_pos_real hε'_le) (a - b) = 0 := by
        rw [← intCompactRes_comp hK0 hKε' (a - b), hres, map_zero]
      exact sub_eq_zero.mp ((hResBij hε' (lt_of_le_of_lt hε'_le half_lt_one_real) half_pos_real half_lt_one_real hε'_le).1
        (hres'.trans (map_zero _).symm))
    · obtain ⟨K, β, rfl⟩ := intCompactCohomology_exists_of (Set.univ : Set ↥(bdyᶜ : Set W)) k x
      obtain ⟨ε, hε, _, hKε⟩ := exists_collarCompact_ge C K
      let ε' := min ε (1 / 2)
      have hε' : 0 < ε' := lt_min hε half_pos_real
      have hε'_le : ε' ≤ 1 / 2 := min_le_right _ _
      have hKε' : K ≤ collarCompact C hε' := hKε.trans (collarCompact_antitone C hε' hε (min_le_left _ _))
      obtain ⟨α, hα⟩ := (hResBij hε' (lt_of_le_of_lt hε'_le half_lt_one_real) half_pos_real half_lt_one_real hε'_le).2
        (intCompactRes _ k K (collarCompact C hε') hKε' β)
      exact ⟨α, by rw [← intCompactCohomologyOf_res (collarCompact_antitone C hε' half_pos_real hε'_le), hα, intCompactCohomologyOf_res hKε']⟩
  exact (LinearEquiv.ofBijective _ hOfBij).symm.trans (intCollarLevelCohomologyEquiv C half_pos_real half_lt_one_real k).symm

variable {d : ℕ} [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]

/-- Canonical relative integral fundamental class `[W, ∂W]_ℤ ∈ H_{d+1}(W, ∂W; ℤ)` associated to
an integral orientation `O_int` on the open interior `∂Wᶜ`. -/
def intCollaredFundRel
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    (O_int : IntManifoldOrientation (d + 1) ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W)) :
    IntTopRelHomology W (((𝓡 d).prod (𝓡∂ 1)).boundary W) (d + 1) :=
  intCollarLevelHomologyEquiv C half_pos_real half_lt_one_real (d + 1)
    ((intManifoldOrientationSystem O_int).fundClass Set.univ isOpen_univ (collarCompact C half_pos_real))

/-- Independence of `intCollaredFundRel C O_int` from the collar radius `ε ∈ (0, 1)`. -/
theorem intCollaredFundRel_eq_of_eps
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    (O_int : IntManifoldOrientation (d + 1) ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    intCollaredFundRel C O_int =
      intCollarLevelHomologyEquiv C hε hε1 (d + 1)
        ((intManifoldOrientationSystem O_int).fundClass Set.univ isOpen_univ (collarCompact C hε)) := by
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary W; let intW := ↥(bdyᶜ : Set W)
  have hstep : ∀ {ε₁ ε₂ : ℝ} (h₁ : 0 < ε₁) (h₁1 : ε₁ < 1) (h₂ : 0 < ε₂) (h₂1 : ε₂ < 1) (hle : ε₁ ≤ ε₂),
      intCollarLevelHomologyEquiv C h₁ h₁1 (d + 1) ((intManifoldOrientationSystem O_int).fundClass Set.univ isOpen_univ (collarCompact C h₁)) =
        intCollarLevelHomologyEquiv C h₂ h₂1 (d + 1) ((intManifoldOrientationSystem O_int).fundClass Set.univ isOpen_univ (collarCompact C h₂)) := by
    intro ε₁ ε₂ h₁ h₁1 h₂ h₂1 hle
    apply (intCollarRetractHomologyEquiv C h₂ h₂1 (d + 1)).injective
    dsimp only [intCollarLevelHomologyEquiv, LinearEquiv.trans_apply]; rw [LinearEquiv.apply_symm_apply]
    let μ₁ := (intManifoldOrientationSystem O_int).fundClass Set.univ isOpen_univ (collarCompact C h₁)
    let z := (intCollarRetractHomologyEquiv C h₁ h₁1 (d + 1)).symm
      (intCollarExcisionHomologyEquiv C h₁ (d + 1) (intCollarUnivHomologyEquiv C h₁ (d + 1) μ₁))
    have hsub1 : Set.MapsTo (ContinuousMap.id W) bdy (collarNbhd C ε₁) := fun _ hw => bdy_subset_collarNbhd C h₁ hw
    have hsub2 : Set.MapsTo (ContinuousMap.id W) bdy (collarNbhd C ε₂) := fun _ hw => bdy_subset_collarNbhd C h₂ hw
    have hz : intTopRelHomologyMap (ContinuousMap.id W) hsub1 (d + 1) z =
        intCollarExcisionHomologyEquiv C h₁ (d + 1) (intCollarUnivHomologyEquiv C h₁ (d + 1) μ₁) :=
      (intCollarRetractHomologyEquiv C h₁ h₁1 (d + 1)).apply_symm_apply _
    change intTopRelHomologyMap (ContinuousMap.id W) hsub2 (d + 1) z = _
    rw [← intTopRelHomologyMap_comp_apply (f := ContinuousMap.id W) (hf := hsub1)
      (g := ContinuousMap.id W) (hg := fun _ h => collarNbhd_mono C hle h) (fun _ => rfl) (d + 1) z, hz,
      ← (intManifoldOrientationSystem O_int).compat_compact Set.univ isOpen_univ
        (collarCompact C h₂) (collarCompact C h₁) (collarCompact_antitone C h₁ h₂ hle)]
    let uVal : C(↥(Set.univ : Set intW), intW) := ⟨Homeomorph.Set.univ intW, (Homeomorph.Set.univ intW).continuous⟩
    let jAll : C(↥(Set.univ : Set intW), W) := (collarIncl bdy).comp uVal
    have hAll : Set.MapsTo jAll (uCompl Set.univ (collarCompact C h₁)) (collarNbhd C ε₂) :=
      fun u hu => collarNbhd_mono C hle ((mem_uCompl_collarCompact_iff C h₁ u).mp hu)
    have hmono : Set.MapsTo (ContinuousMap.id W) (collarNbhd C ε₁) (collarNbhd C ε₂) := fun _ h => collarNbhd_mono C hle h
    have hu1 : Set.MapsTo uVal (uCompl Set.univ (collarCompact C h₁)) (Subtype.val ⁻¹' collarNbhd C ε₁) :=
      fun u hu => (mem_uCompl_collarCompact_iff C h₁ u).mp hu
    have hu2 : Set.MapsTo uVal (uCompl Set.univ (collarCompact C h₂)) (Subtype.val ⁻¹' collarNbhd C ε₂) :=
      fun u hu => (mem_uCompl_collarCompact_iff C h₂ u).mp hu
    have hj1 : Set.MapsTo jAll (uCompl Set.univ (collarCompact C h₁)) (collarNbhd C ε₁) :=
      fun u hu => (mem_uCompl_collarCompact_iff C h₁ u).mp hu
    have hu12 : Set.MapsTo uVal (uCompl Set.univ (collarCompact C h₁)) (Subtype.val ⁻¹' collarNbhd C ε₂) :=
      fun u hu => collarNbhd_mono C hle ((mem_uCompl_collarCompact_iff C h₁ u).mp hu)
    have hinc1 : Set.MapsTo (collarIncl bdy) (Subtype.val ⁻¹' collarNbhd C ε₁) (collarNbhd C ε₁) := fun _ h => h
    have hinc2 : Set.MapsTo (collarIncl bdy) (Subtype.val ⁻¹' collarNbhd C ε₂) (collarNbhd C ε₂) := fun _ h => h
    have hL : intTopRelHomologyMap (ContinuousMap.id W) hmono (d + 1)
        (intCollarExcisionHomologyEquiv C h₁ (d + 1) (intCollarUnivHomologyEquiv C h₁ (d + 1) μ₁)) =
        intTopRelHomologyMap jAll hAll (d + 1) μ₁ := by
      change intTopRelHomologyMap (ContinuousMap.id W) hmono (d + 1)
        (intTopRelHomologyMap (collarIncl bdy) hinc1 (d + 1) (intTopRelHomologyMap uVal hu1 (d + 1) μ₁)) = _
      rw [intTopRelHomologyMap_comp_apply (h := jAll) (hh := hj1) (fun _ => rfl),
        intTopRelHomologyMap_comp_apply (h := jAll) (hh := hAll) (fun _ => rfl)]
    have hR : intCollarExcisionHomologyEquiv C h₂ (d + 1) (intCollarUnivHomologyEquiv C h₂ (d + 1)
          (intTopRelHomologyMap (ContinuousMap.id _) (uCompl_mapsTo _ (collarCompact_antitone C h₁ h₂ hle)) (d + 1) μ₁)) =
        intTopRelHomologyMap jAll hAll (d + 1) μ₁ := by
      change intTopRelHomologyMap (collarIncl bdy) hinc2 (d + 1) (intTopRelHomologyMap uVal hu2 (d + 1)
        (intTopRelHomologyMap (ContinuousMap.id _) (uCompl_mapsTo _ (collarCompact_antitone C h₁ h₂ hle)) (d + 1) μ₁)) = _
      rw [intTopRelHomologyMap_comp_apply (h := uVal) (hh := hu12) (fun _ => rfl),
        intTopRelHomologyMap_comp_apply (h := jAll) (hh := hAll) (fun _ => rfl)]
    exact hL.trans hR.symm
  let ε' := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε half_pos_real
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) half_lt_one_real
  exact (hstep hε' hε'1 half_pos_real half_lt_one_real (min_le_right _ _)).symm.trans (hstep hε' hε'1 hε hε1 (min_le_left _ _))

/-- Cap-product compatibility intertwining interior Poincaré duality with capping against
`intCollaredFundRel C O_int`. -/
theorem intCollaredFundRel_cap_compat
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    (O_int : IntManifoldOrientation (d + 1) ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W))
    {k : ℕ} (hk : k ≤ d + 1)
    (α : IntTopRelCohomology W (((𝓡 d).prod (𝓡∂ 1)).boundary W) k) :
    intCollarInteriorHomologyEquiv C (d + 1 - k)
      (intTopHomologyEquivOfHomeomorph
        (Homeomorph.Set.univ ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W)) (d + 1 - k)
        (intZHomologySubEquiv ↥(Set.univ : Set ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W)) hk
          (intDualityMap (intManifoldOrientationSystem O_int) Set.univ isOpen_univ k
            ((intCollarCompactCohomologyEquiv C k).symm α)))) =
      intRelCapRel (topSSet W) (subspaceSubcomplex W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
        (intRelHomologyCast _ _ (Nat.sub_add_cancel hk).symm (intCollaredFundRel C O_int)) α := by
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary W; let intW := ↥(bdyᶜ : Set W)
  let K₀ := collarCompact C half_pos_real
  let μ₀ := (intManifoldOrientationSystem O_int).fundClass Set.univ isOpen_univ K₀
  let β := (intCollarRetractCohomologyEquiv C half_pos_real half_lt_one_real k).symm α
  have hEval : intZHomologySubEquiv ↥(Set.univ : Set intW) hk
      (intDualityMap (intManifoldOrientationSystem O_int) Set.univ isOpen_univ k
        ((intCollarCompactCohomologyEquiv C k).symm α)) =
      intRelCapRel (topSSet ↥(Set.univ : Set intW)) (subspaceSubcomplex ↥(Set.univ : Set intW) (uCompl Set.univ K₀))
        (intRelHomologyCast _ _ (Nat.sub_add_cancel hk).symm μ₀)
        (intCollarUnivCohomologyEquiv C half_pos_real k (intCollarExcisionCohomologyEquiv C half_pos_real k β)) := by
    change intZHomologySubEquiv ↥(Set.univ : Set intW) hk
      (intDualityMap (intManifoldOrientationSystem O_int) Set.univ isOpen_univ k
        (intCompactCohomologyOf Set.univ k K₀ (intCollarLevelCohomologyEquiv C half_pos_real half_lt_one_real k α))) = _
    simp only [intDualityMap, hk, ↓reduceDIte, LinearMap.comp_apply, intCompactCohomologyLift_of]
    exact (intZHomologySubEquiv ↥(Set.univ : Set intW) hk).apply_symm_apply _
  rw [hEval]
  have hcastMap : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
      (f : C(X, Y)) (hAB : Set.MapsTo f A B) {m n : ℕ} (heq : m = n) (z : IntTopRelHomology X A m),
      intTopRelHomologyMap f hAB n (intRelHomologyCast _ _ heq z) = intRelHomologyCast _ _ heq (intTopRelHomologyMap f hAB m z) := by
    rintro X Y _ _ A B f hAB m _ rfl z; rfl
  let uVal : C(↥(Set.univ : Set intW), intW) := ⟨Homeomorph.Set.univ intW, (Homeomorph.Set.univ intW).continuous⟩
  have huMaps : Set.MapsTo uVal (uCompl Set.univ K₀) (Subtype.val ⁻¹' collarNbhd C (1 / 2)) :=
    fun u hu => (mem_uCompl_collarCompact_iff C half_pos_real u).mp hu
  have hStep1 : intTopHomologyEquivOfHomeomorph (Homeomorph.Set.univ intW) (d + 1 - k)
      (intRelCapRel (topSSet ↥(Set.univ : Set intW)) (subspaceSubcomplex ↥(Set.univ : Set intW) (uCompl Set.univ K₀))
        (intRelHomologyCast _ _ (Nat.sub_add_cancel hk).symm μ₀)
        (intCollarUnivCohomologyEquiv C half_pos_real k (intCollarExcisionCohomologyEquiv C half_pos_real k β))) =
      intRelCapRel (topSSet intW) (subspaceSubcomplex intW (Subtype.val ⁻¹' collarNbhd C (1 / 2)))
        (intRelHomologyCast _ _ (Nat.sub_add_cancel hk).symm (intCollarUnivHomologyEquiv C half_pos_real (d + 1) μ₀))
        (intCollarExcisionCohomologyEquiv C half_pos_real k β) := by
    change intTopHomologyMap uVal (d + 1 - k) (intRelCapRel _ _ (intRelHomologyCast _ _ (Nat.sub_add_cancel hk).symm μ₀)
      (intTopRelCohomologyMap uVal huMaps k (intCollarExcisionCohomologyEquiv C half_pos_real k β))) = _
    rw [intTopRelCapRel_natural uVal huMaps, hcastMap uVal huMaps]; rfl
  rw [hStep1]
  have hIncMaps : Set.MapsTo (collarIncl bdy) (Subtype.val ⁻¹' collarNbhd C (1 / 2)) (collarNbhd C (1 / 2)) := fun _ h => h
  have hExcPull : intCollarExcisionCohomologyEquiv C half_pos_real k β = intTopRelCohomologyMap (collarIncl bdy) hIncMaps k β :=
    Quotient.inductionOn' β fun _ => rfl
  have hStep2 : intCollarInteriorHomologyEquiv C (d + 1 - k)
      (intRelCapRel (topSSet intW) (subspaceSubcomplex intW (Subtype.val ⁻¹' collarNbhd C (1 / 2)))
        (intRelHomologyCast _ _ (Nat.sub_add_cancel hk).symm (intCollarUnivHomologyEquiv C half_pos_real (d + 1) μ₀))
        (intCollarExcisionCohomologyEquiv C half_pos_real k β)) =
      intRelCapRel (topSSet W) (subspaceSubcomplex W (collarNbhd C (1 / 2)))
        (intRelHomologyCast _ _ (Nat.sub_add_cancel hk).symm
          (intCollarExcisionHomologyEquiv C half_pos_real (d + 1) (intCollarUnivHomologyEquiv C half_pos_real (d + 1) μ₀))) β := by
    rw [intCollarInteriorHomologyEquiv_apply, hExcPull]
    have hnat := intTopRelCapRel_natural (collarIncl bdy) hIncMaps
      (intRelHomologyCast _ _ (Nat.sub_add_cancel hk).symm (intCollarUnivHomologyEquiv C half_pos_real (d + 1) μ₀)) β
    rw [hcastMap (collarIncl bdy) hIncMaps] at hnat; exact hnat
  rw [hStep2]
  have hsubH : Set.MapsTo (ContinuousMap.id W) bdy (collarNbhd C (1 / 2)) := fun _ hw => bdy_subset_collarNbhd C half_pos_real hw
  have hFundPush : intTopRelHomologyMap (ContinuousMap.id W) hsubH (d + 1) (intCollaredFundRel C O_int) =
      intCollarExcisionHomologyEquiv C half_pos_real (d + 1) (intCollarUnivHomologyEquiv C half_pos_real (d + 1) μ₀) :=
    (intCollarRetractHomologyEquiv C half_pos_real half_lt_one_real (d + 1)).apply_symm_apply _
  have hBetaPull : intTopRelCohomologyMap (ContinuousMap.id W) hsubH k β = α :=
    (intCollarRetractCohomologyEquiv C half_pos_real half_lt_one_real k).apply_symm_apply α
  have hStep3 := intTopRelCapRel_natural (ContinuousMap.id W) hsubH
    (intRelHomologyCast (topSSet W) (subspaceSubcomplex W bdy) (Nat.sub_add_cancel hk).symm (intCollaredFundRel C O_int)) β
  have hid : ∀ z : IntTopHomology W (d + 1 - k), intTopHomologyMap (ContinuousMap.id W) (d + 1 - k) z = z :=
    fun z => Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ _) (Subtype.ext (by
      change intChainMap (topSSetMap (ContinuousMap.id W)) _ c.1 = c.1
      rw [show topSSetMap (ContinuousMap.id W) = 𝟙 _ from TopCat.toSSet.map_id _, intChainMap_id]))
  rw [hid, hBetaPull, hcastMap (ContinuousMap.id W) hsubH, hFundPush] at hStep3; exact hStep3.symm

/-- **Unconditional Integral Lefschetz Duality (`H^k(W, ∂W; ℤ) ≃ₗ[ℤ] H_{d+1-k}(W; ℤ)`):**
capping with `intCollaredFundRel C O_int` is a `ℤ`-linear equivalence for every `k ≤ d + 1`. -/
def intCollaredManifold_lefschetzDualityEquiv
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    (O_int : IntManifoldOrientation (d + 1) ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W))
    {k : ℕ} (hk : k ≤ d + 1) :
    IntTopRelCohomology W (((𝓡 d).prod (𝓡∂ 1)).boundary W) k ≃ₗ[ℤ] IntTopHomology W (d + 1 - k) := by
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary W
  let f : IntTopRelCohomology W bdy k →ₗ[ℤ] IntTopHomology W (d + 1 - k) :=
    intRelCapRel (topSSet W) (subspaceSubcomplex W bdy)
      (intRelHomologyCast _ _ (Nat.sub_add_cancel hk).symm (intCollaredFundRel C O_int))
  have hbij : Function.Bijective f := by
    let eH := intCollarInteriorHomologyEquiv C (d + 1 - k)
    let eU := intTopHomologyEquivOfHomeomorph (Homeomorph.Set.univ ↥(bdyᶜ : Set W)) (d + 1 - k)
    let eDeg := intZHomologySubEquiv ↥(Set.univ : Set ↥(bdyᶜ : Set W)) hk
    have hcomp : (f : IntTopRelCohomology W bdy k → IntTopHomology W (d + 1 - k)) =
        eH ∘ eU ∘ eDeg ∘ intDualityMap (intManifoldOrientationSystem O_int) Set.univ isOpen_univ k ∘
          (intCollarCompactCohomologyEquiv C k).symm :=
      funext fun α => (intCollaredFundRel_cap_compat C O_int hk α).symm
    rw [hcomp]
    exact eH.bijective.comp (eU.bijective.comp (eDeg.bijective.comp
      ((intManifold_dualityMap_bijective (intManifoldOrientationSystem O_int) Set.univ isOpen_univ k).comp
        (intCollarCompactCohomologyEquiv C k).symm.bijective)))
  exact LinearEquiv.ofBijective f hbij

@[simp] lemma intCollaredManifold_lefschetzDualityEquiv_apply
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    (O_int : IntManifoldOrientation (d + 1) ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W))
    {k : ℕ} (hk : k ≤ d + 1) (α : IntTopRelCohomology W (((𝓡 d).prod (𝓡∂ 1)).boundary W) k) :
    intCollaredManifold_lefschetzDualityEquiv C O_int hk α =
      intRelCapRel (topSSet W) (subspaceSubcomplex W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
        (intRelHomologyCast _ _ (Nat.sub_add_cancel hk).symm (intCollaredFundRel C O_int)) α := rfl

end IntegralLefschetz

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
