/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomSpaces
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomIsomorphism

/-!
# Pair-Cohomology Comparison for Thom Spaces `(Th(E), {∞}) ≃ (E, E \ 0)`

For any real normed vector bundle `E → B` with continuous fiber norm `hnorm`:
1. Radial retraction of `(E, E \ 0)` onto `(D(E), D(E) \ 0)` induces `diskBundleRelEquiv`;
2. Radial deformation retraction of `D(E) \ 0` onto `S(E)` induces `diskSphereRelEquiv` via the
   Five Lemma on pair long exact sequences;
3. Radial collar deformation and excision on `{‖v‖ < 3/4}` show that the quotient map
   `thomMk : (D(E), S(E)) → (Th(E), {∞})` induces an isomorphism `thomQuotRelEquiv`.

Composing these yields `thomSpaceRelCohomologyEquiv` (commuting with relative Steenrod squares
`relSq`) and the Thom-space version of the mod-2 Thom isomorphism `thomSpaceIso`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.Thom

/-- Nonzero locus inside the closed unit disk bundle `D(E)`. -/
def diskNonzeroSet {B : Type} (F : Type) (E : B → Type) [∀ b, Norm (E b)] [∀ b, Zero (E b)] :
    Set (DiskBundle F E) := {p | p.1.2 ≠ 0}

/-- Unit sphere boundary inside the closed unit disk bundle `D(E)`. -/
def diskSphereSet {B : Type} (F : Type) (E : B → Type) [∀ b, Norm (E b)] :
    Set (DiskBundle F E) := {p | ‖p.1.2‖ = 1}

section RadialComparison

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Fiberwise continuous scalar multiplication on `Bundle.TotalSpace F E`. -/
lemma continuous_bundle_smul {X : Type} [TopologicalSpace X] {c : X → ℝ} {g : X → Bundle.TotalSpace F E}
    (hc : Continuous c) (hg : Continuous g) :
    Continuous (fun x => Bundle.TotalSpace.mk' F (g x).1 (c x • (g x).2)) := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨((FiberBundle.continuous_proj F E).comp hg).continuousAt, ?_⟩
  set t := trivializationAt F E (g x₀).1
  have hmem : ∀ᶠ x in 𝓝 x₀, (g x).1 ∈ t.baseSet :=
    (((FiberBundle.continuous_proj F E).isOpen_preimage _ t.open_baseSet).preimage hg).mem_nhds
      (mem_baseSet_trivializationAt F E (g x₀).1)
  have ht_snd : ContinuousAt (fun x => (t (g x)).2) x₀ :=
    (((FiberBundle.continuousAt_totalSpace (F := F) (E := E) id).mp continuousAt_id).2).comp hg.continuousAt
  refine (hc.continuousAt.smul ht_snd).congr ?_
  filter_upwards [hmem] with x hx
  have h1 : (t.linearMapAt ℝ (g x).1) (c x • (g x).2) = (t (Bundle.TotalSpace.mk' F (g x).1 (c x • (g x).2))).2 := by
    rw [Bundle.Trivialization.linearMapAt_apply, if_pos hx]
  have h2 : (t.linearMapAt ℝ (g x).1) (g x).2 = (t (g x)).2 := by
    rw [Bundle.Trivialization.linearMapAt_apply, if_pos hx]
  rw [← h1, map_smul, h2]; rfl

private lemma pos_convex_comb {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : 0 < a) :
    0 < (1 - s) + s * a := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · linarith
  · have : 0 < s * a := mul_pos hs_pos ha
    linarith

private lemma norm_radial_le_one (v : ℝ) (c : ℝ) (hc : 0 < c) :
    |(1 : ℝ) / max c v| * v ≤ 1 := by
  have hm : 0 < max c v := lt_of_lt_of_le hc (le_max_left c v)
  rw [abs_of_pos (one_div_pos.mpr hm), one_div_mul_eq_div]
  exact (div_le_one hm).mpr (le_max_right c v)

private def subspaceSubcomplexIso' (X : Type) [TopologicalSpace X] (A : Set X) :
    ((subspaceSubcomplex X A : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet ↥A where
  hom :=
    { app := fun m => TypeCat.ofHom fun σ =>
        ((TopCat.of ↥A).toSSetObjEquiv m).symm <|
          ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv m σ.1) t, σ.2 ⟨t, rfl⟩⟩,
            ((TopCat.of X).toSSetObjEquiv m σ.1).continuous.subtype_mk _⟩
      naturality := fun _ _ _ => by ext σ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext t; rfl }
  inv :=
    { app := fun m => TypeCat.ofHom fun τ =>
        ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m τ,
          by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥A).toSSetObjEquiv m τ) t).2⟩
      naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext t; rfl }
  hom_inv_id := by ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
  inv_hom_id := by ext m τ; apply ((TopCat.of ↥A).toSSetObjEquiv m).injective; ext t; rfl

/-- Step 1: Radial deformation retraction `(E, E \ 0) ≃ (D(E), D(E) \ 0)`. -/
def diskBundleRelEquiv
    (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) (m : ℕ) :
    topRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) m ≃ₗ[ZMod 2]
      topRelCohomology (DiskBundle F E) (diskNonzeroSet F E) m := by
  let incl : C(DiskBundle F E, Bundle.TotalSpace F E) := ⟨Subtype.val, continuous_subtype_val⟩
  have hincl_m : Set.MapsTo incl (diskNonzeroSet F E) (nonzeroSet F E) := fun _ h => h
  let retr : C(Bundle.TotalSpace F E, DiskBundle F E) :=
    ⟨fun p => ⟨Bundle.TotalSpace.mk' F p.1 ((1 / max 1 ‖p.2‖) • p.2), by
      change ‖(1 / max 1 ‖p.2‖) • p.2‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs]; exact norm_radial_le_one ‖p.2‖ 1 zero_lt_one⟩,
      (continuous_bundle_smul E (continuous_const.div (continuous_const.max hnorm)
        (fun p => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))) continuous_id).subtype_mk (fun p => by
        change ‖(1 / max 1 ‖p.2‖) • p.2‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs]; exact norm_radial_le_one ‖p.2‖ 1 zero_lt_one)⟩
  have hretr_m : Set.MapsTo retr (nonzeroSet F E) (diskNonzeroSet F E) := fun p hp => by
    change (1 / max 1 ‖p.2‖) • p.2 ≠ 0
    exact smul_ne_zero (ne_of_gt (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))) hp
  have hleft : ∀ p : DiskBundle F E, retr (incl p) = p := fun ⟨⟨b, v⟩, hv⟩ =>
    Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by
      change (1 / max 1 ‖v‖) • v = v; rw [max_eq_left hv, div_one, one_smul])))
  let H : Mod2RelativeHomology.PairHomotopy
      (⟨ContinuousMap.id _, fun _ h => h⟩ : Mod2RelativeHomology.PairMap _ (nonzeroSet F E) _ (nonzeroSet F E))
      ⟨incl.comp retr, fun _ h => hincl_m (hretr_m h)⟩ :=
    { toHomotopy :=
      { toFun := fun q => Bundle.TotalSpace.mk' F q.2.1 (((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (1 / max 1 ‖q.2.2‖)) • q.2.2)
        continuous_toFun := continuous_bundle_smul E
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
            ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_const.div (continuous_const.max (hnorm.comp continuous_snd))
                (fun q => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))))))
          continuous_snd
        map_zero_left := fun ⟨b, v⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))
        map_one_left := fun ⟨b, v⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [incl, retr])) }
      mapsTo := fun s p hp => by
        change ((1 - (s : ℝ)) + (s : ℝ) * (1 / max 1 ‖p.2‖)) • p.2 ≠ 0
        exact smul_ne_zero (ne_of_gt (pos_convex_comb s.2.1 s.2.2
          (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))))) hp }
  exact
    { toFun := topRelCohomologyMap incl hincl_m m
      invFun := topRelCohomologyMap retr hretr_m m
      map_add' := map_add _, map_smul' := map_smul _
      left_inv := fun z => by
        have h1 := topRelCohomologyMap_comp_eq_t (f := retr) (g := incl) (h := incl.comp retr)
          (hf := hretr_m) (hg := hincl_m) (hh := fun _ h => hincl_m (hretr_m h)) (fun _ => rfl) m z
        have h2 := LinearMap.congr_fun (topRelCohomologyMap_eq_of_pairHomotopy H m) z
        rw [h1, ← h2]; exact Quotient.inductionOn' z fun _ => rfl
      right_inv := fun z =>
        (topRelCohomologyMap_comp_eq_t (f := incl) (g := retr) (h := ContinuousMap.id _)
          (hf := hincl_m) (hg := hretr_m) (hh := fun _ h => h) hleft m z).trans (Quotient.inductionOn' z fun _ => rfl) }

lemma diskBundleRelEquiv_apply (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖))
    (m : ℕ) (x : topRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) m) :
    diskBundleRelEquiv E hnorm m x =
      topRelCohomologyMap (A := diskNonzeroSet F E) (B := nonzeroSet F E) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) m x := rfl

/-- Step 2: Deformation retraction `D(E) \ 0 ≃ S(E)` induces `H^m(D(E), D(E) \ 0) ≃ₗ H^m(D(E), S(E))`. -/
def diskSphereRelEquiv
    (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) (m : ℕ) :
    topRelCohomology (DiskBundle F E) (diskNonzeroSet F E) m ≃ₗ[ZMod 2]
      topRelCohomology (DiskBundle F E) (diskSphereSet F E) m := by
  have hSph_sub : Set.MapsTo (ContinuousMap.id (DiskBundle F E)) (diskSphereSet F E) (diskNonzeroSet F E) :=
    fun p hp hv => by change ‖p.1.2‖ = 1 at hp; change p.1.2 = 0 at hv; rw [hv, norm_zero] at hp; exact zero_ne_one hp
  have hbij : Function.Bijective (topRelCohomologyMap (ContinuousMap.id (DiskBundle F E)) hSph_sub m) := by
    let jS : C(↥(diskSphereSet F E), ↥(diskNonzeroSet F E)) := ⟨fun p => ⟨p.1, hSph_sub p.2⟩, continuous_subtype_val.subtype_mk _⟩
    let rS : C(↥(diskNonzeroSet F E), ↥(diskSphereSet F E)) :=
      { toFun := fun p => ⟨⟨Bundle.TotalSpace.mk' F p.1.1.1 ((1 / ‖p.1.1.2‖) • p.1.1.2), by
          change ‖(1 / ‖p.1.1.2‖) • p.1.1.2‖ ≤ 1
          have hpos : 0 < ‖p.1.1.2‖ := norm_pos_iff.mpr p.2
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos), one_div_mul_cancel (ne_of_gt hpos)]⟩,
        by change ‖(1 / ‖p.1.1.2‖) • p.1.1.2‖ = 1
           have hpos : 0 < ‖p.1.1.2‖ := norm_pos_iff.mpr p.2
           rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos), one_div_mul_cancel (ne_of_gt hpos)]⟩
        continuous_toFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_bundle_smul E
          (continuous_const.div (hnorm.comp (continuous_subtype_val.comp continuous_subtype_val)) (fun p => norm_ne_zero_iff.mpr p.2))
          (continuous_subtype_val.comp continuous_subtype_val))) }
    have hrj : ∀ p : ↥(diskSphereSet F E), rS (jS p) = p := fun ⟨⟨⟨b, v⟩, hv1⟩, hveq⟩ =>
      Subtype.ext (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by change (1 / ‖v‖) • v = v; rw [hveq, div_one, one_smul]))))
    let H : ContinuousMap.Homotopy (ContinuousMap.id ↥(diskNonzeroSet F E)) (jS.comp rS) :=
      { toFun := fun q => ⟨⟨Bundle.TotalSpace.mk' F q.2.1.1.1 (((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (1 / ‖q.2.1.1.2‖)) • q.2.1.1.2), by
          change ‖((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (1 / ‖q.2.1.1.2‖)) • q.2.1.1.2‖ ≤ 1
          have hpos : 0 < ‖q.2.1.1.2‖ := norm_pos_iff.mpr q.2.2
          have hcoeff : 0 < (1 - (q.1 : ℝ)) + (q.1 : ℝ) * (1 / ‖q.2.1.1.2‖) :=
            pos_convex_comb q.1.2.1 q.1.2.2 (one_div_pos.mpr hpos)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff, add_mul, mul_assoc, one_div_mul_cancel (ne_of_gt hpos), mul_one]
          have hle : ‖q.2.1.1.2‖ ≤ 1 := q.2.1.2
          nlinarith [q.1.2.1, q.1.2.2]⟩, by
          change ((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (1 / ‖q.2.1.1.2‖)) • q.2.1.1.2 ≠ 0
          exact smul_ne_zero (ne_of_gt (pos_convex_comb q.1.2.1 q.1.2.2 (one_div_pos.mpr (norm_pos_iff.mpr q.2.2)))) q.2.2⟩
        continuous_toFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_bundle_smul E
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
            ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_const.div (hnorm.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
                (fun q => norm_ne_zero_iff.mpr q.2.2))))
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
        map_zero_left := fun ⟨⟨⟨b, v⟩, _⟩, _⟩ => Subtype.ext (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))))
        map_one_left := fun ⟨⟨⟨b, v⟩, _⟩, _⟩ => Subtype.ext (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [jS, rS])))) }
    have hjS_bij : ∀ k, Function.Bijective (Mod2CapProduct.cohomologyMap (topSSetMap jS) k) := fun k => by
      refine Function.bijective_iff_has_inverse.mpr ⟨Mod2CapProduct.cohomologyMap (topSSetMap rS) k, ?_, ?_⟩
      · intro z; rw [topCohomologyMap_comp_eq_t (h := jS.comp rS) (fun _ => rfl), ← topCohomologyMap_eq_of_homotopy H k, topCohomologyMap_id_t (fun _ => rfl)]
      · intro z; rw [topCohomologyMap_comp_eq_t (h := ContinuousMap.id _) hrj, topCohomologyMap_id_t (fun _ => rfl)]
    have hA_bij : ∀ k, Function.Bijective (Mod2CapProduct.cohomologyMap
        (subcomplexRestrictHom (topSSetMap (ContinuousMap.id (DiskBundle F E)))
          (A₁ := subspaceSubcomplex (DiskBundle F E) (diskSphereSet F E))
          (A₂ := subspaceSubcomplex (DiskBundle F E) (diskNonzeroSet F E))
          (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hSph_sub (hσ ⟨t, rfl⟩))) k) := fun k => by
      let eS := subspaceSubcomplexIso' (DiskBundle F E) (diskSphereSet F E)
      let eN := subspaceSubcomplexIso' (DiskBundle F E) (diskNonzeroSet F E)
      have hfac : subcomplexRestrictHom (topSSetMap (ContinuousMap.id (DiskBundle F E)))
          (A₁ := subspaceSubcomplex (DiskBundle F E) (diskSphereSet F E))
          (A₂ := subspaceSubcomplex (DiskBundle F E) (diskNonzeroSet F E))
          (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hSph_sub (hσ ⟨t, rfl⟩)) =
          eS.hom ≫ topSSetMap jS ≫ eN.inv := by
        ext n σ; apply Subtype.ext; apply ((TopCat.of (DiskBundle F E)).toSSetObjEquiv n).injective; exact ContinuousMap.ext fun _ => rfl
      have hc : (Mod2CapProduct.cohomologyMap (subcomplexRestrictHom (topSSetMap (ContinuousMap.id (DiskBundle F E)))
            (A₁ := subspaceSubcomplex (DiskBundle F E) (diskSphereSet F E))
            (A₂ := subspaceSubcomplex (DiskBundle F E) (diskNonzeroSet F E))
            (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hSph_sub (hσ ⟨t, rfl⟩))) k : _ → _) =
          Mod2CapProduct.cohomologyMap eS.hom k ∘ Mod2CapProduct.cohomologyMap (topSSetMap jS) k ∘ Mod2CapProduct.cohomologyMap eN.inv k :=
        funext fun z => Quotient.inductionOn' z fun _ => congrArg (cohomologyMk _ k) (Subtype.ext (by rw [hfac]; rfl))
      rw [hc]
      exact (cohomologyMap_bijective_of_iso eS k).comp ((hjS_bij k).comp (cohomologyMap_bijective_of_iso eN.symm k))
    exact relCohomologyMap_bijective_of_pair (topSSetMap (ContinuousMap.id (DiskBundle F E)))
      (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hSph_sub (hσ ⟨t, rfl⟩))
      (fun k => by convert Function.bijective_id; ext z; exact topCohomologyMap_id_t (fun _ => rfl) k z) hA_bij m
  exact LinearEquiv.ofBijective (topRelCohomologyMap (ContinuousMap.id (DiskBundle F E)) hSph_sub m) hbij

lemma diskSphereRelEquiv_apply (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖))
    (m : ℕ) (x : topRelCohomology (DiskBundle F E) (diskNonzeroSet F E) m) :
    diskSphereRelEquiv E hnorm m x =
      topRelCohomologyMap (A := diskSphereSet F E) (B := diskNonzeroSet F E) (ContinuousMap.id (DiskBundle F E))
        (fun p hp hv => by change ‖p.1.2‖ = 1 at hp; change p.1.2 = 0 at hv; rw [hv, norm_zero] at hp; exact zero_ne_one hp) m x := rfl

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ b, NormedSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E] in
private lemma isOpen_thomCollar (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) (c : ℝ) (hc : c < 1) :
    IsOpen ({x | ∀ p : DiskBundle F E, thomMk p = x → c < ‖p.1.2‖} : Set (ThomSpace F E)) := by
  change IsOpen (Quotient.mk (thomSetoid F E) ⁻¹' ({x | ∀ p : DiskBundle F E, thomMk p = x → c < ‖p.1.2‖} : Set (ThomSpace F E)))
  rw [isOpen_sum_iff]; refine ⟨?_, ?_⟩
  · have heq : Sum.inl ⁻¹' (Quotient.mk (thomSetoid F E) ⁻¹'
        ({x | ∀ p : DiskBundle F E, thomMk p = x → c < ‖p.1.2‖} : Set (ThomSpace F E))) =
        ({p | c < ‖p.1.2‖} : Set (DiskBundle F E)) := by
      ext p; change (∀ q : DiskBundle F E, thomMk q = thomMk p → c < ‖q.1.2‖) ↔ c < ‖p.1.2‖
      refine ⟨fun h => h p rfl, fun hp q hq => ?_⟩
      rcases (thomMk_eq_thomMk_iff q p).mp hq with rfl | ⟨hq1, _⟩ <;> [exact hp; linarith]
    rw [heq]; exact isOpen_lt continuous_const (hnorm.comp continuous_subtype_val)
  · convert isOpen_univ; ext u; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    intro p hp; have h1 : ‖p.1.2‖ = 1 := (thomMk_eq_basepoint_iff p).mp hp; linarith

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ b, NormedSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E] in
private lemma isClosed_thomOuter (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) (c : ℝ) (hc : c < 1) :
    IsClosed ({x | ∀ p : DiskBundle F E, thomMk p = x → c ≤ ‖p.1.2‖} : Set (ThomSpace F E)) := by
  rw [← isOpen_compl_iff]
  change IsOpen (Quotient.mk (thomSetoid F E) ⁻¹'
    ({x | ∀ p : DiskBundle F E, thomMk p = x → c ≤ ‖p.1.2‖} : Set (ThomSpace F E))ᶜ)
  rw [isOpen_sum_iff]; refine ⟨?_, ?_⟩
  · have heq : Sum.inl ⁻¹' (Quotient.mk (thomSetoid F E) ⁻¹'
        ({x | ∀ p : DiskBundle F E, thomMk p = x → c ≤ ‖p.1.2‖} : Set (ThomSpace F E))ᶜ) =
        ({p | ‖p.1.2‖ < c} : Set (DiskBundle F E)) := by
      ext p; change (¬ ∀ q : DiskBundle F E, thomMk q = thomMk p → c ≤ ‖q.1.2‖) ↔ ‖p.1.2‖ < c
      push Not; refine ⟨fun ⟨q, hq, hqc⟩ => ?_, fun hp => ⟨p, rfl, hp⟩⟩
      rcases (thomMk_eq_thomMk_iff q p).mp hq with rfl | ⟨hq1, _⟩ <;> [exact hqc; linarith]
    rw [heq]; exact isOpen_lt (hnorm.comp continuous_subtype_val) continuous_const
  · convert isOpen_empty; ext u
    change (¬ ∀ p : DiskBundle F E, thomMk p = thomBasepoint F E → c ≤ ‖p.1.2‖) ↔ False
    exact ⟨fun h => h fun p hp => by have h1 := (thomMk_eq_basepoint_iff p).mp hp; linarith, False.elim⟩

/-- Step 3: The quotient map `thomMk : (D(E), S(E)) → (Th(E), {∞})` induces a cohomology
isomorphism `H^m(Th(E), {∞}; 𝔽₂) ≃ₗ H^m(D(E), S(E); 𝔽₂)`. -/
def thomQuotRelEquiv
    (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) (m : ℕ) :
    topRelCohomology (ThomSpace F E) {thomBasepoint F E} m ≃ₗ[ZMod 2]
      topRelCohomology (DiskBundle F E) (diskSphereSet F E) m := by
  let q : C(DiskBundle F E, ThomSpace F E) := ⟨thomMk, continuous_thomMk⟩
  have hq_sph : Set.MapsTo q (diskSphereSet F E) {thomBasepoint F E} := fun p hp =>
    thomMk_eq_basepoint_of_norm_eq_one p hp
  let UD : Set (DiskBundle F E) := {p | (1 / 2 : ℝ) < ‖p.1.2‖}
  let UT : Set (ThomSpace F E) := {x | ∀ p : DiskBundle F E, thomMk p = x → (1 / 2 : ℝ) < ‖p.1.2‖}
  let ZD : Set (DiskBundle F E) := {p | (3 / 4 : ℝ) ≤ ‖p.1.2‖}
  let ZT : Set (ThomSpace F E) := {x | ∀ p : DiskBundle F E, thomMk p = x → (3 / 4 : ℝ) ≤ ‖p.1.2‖}
  have hUD_open : IsOpen UD := isOpen_lt continuous_const (hnorm.comp continuous_subtype_val)
  have hUT_open : IsOpen UT := isOpen_thomCollar E hnorm (1 / 2) (by norm_num)
  have hZD_closed : IsClosed ZD := isClosed_le continuous_const (hnorm.comp continuous_subtype_val)
  have hZT_closed : IsClosed ZT := isClosed_thomOuter E hnorm (3 / 4) (by norm_num)
  have hZD_sub : closure ZD ⊆ interior UD := by
    rw [hZD_closed.closure_eq, hUD_open.interior_eq]; intro p hp; change (1 / 2 : ℝ) < ‖p.1.2‖; change (3 / 4 : ℝ) ≤ ‖p.1.2‖ at hp; linarith
  have hZT_sub : closure ZT ⊆ interior UT := by
    rw [hZT_closed.closure_eq, hUT_open.interior_eq]; intro x hx p hp; have := hx p hp; linarith
  have hq_U : Set.MapsTo q UD UT := fun p hp p' hp' => by
    rcases (thomMk_eq_thomMk_iff p' p).mp hp' with rfl | ⟨h1, _⟩
    · exact hp
    · linarith
  have hSph_U : Set.MapsTo (ContinuousMap.id (DiskBundle F E)) (diskSphereSet F E) UD := fun p hp => by
    change (1 / 2 : ℝ) < ‖p.1.2‖; change ‖p.1.2‖ = 1 at hp; linarith
  have hBase_U : Set.MapsTo (ContinuousMap.id (ThomSpace F E)) {thomBasepoint F E} UT := fun x hx p hp => by
    rw [Set.mem_singleton_iff.mp hx] at hp; have h1 := (thomMk_eq_basepoint_iff p).mp hp; linarith
  -- Radial collar homotopy on D(E)
  let hD_fn : unitInterval × DiskBundle F E → DiskBundle F E := fun sp =>
    ⟨Bundle.TotalSpace.mk' F sp.2.1.1 (((1 - (sp.1 : ℝ)) + (sp.1 : ℝ) * (1 / max (1 / 2) ‖sp.2.1.2‖)) • sp.2.1.2), by
      change ‖((1 - (sp.1 : ℝ)) + (sp.1 : ℝ) * (1 / max (1 / 2) ‖sp.2.1.2‖)) • sp.2.1.2‖ ≤ 1
      have hm : 0 < max (1 / 2 : ℝ) ‖sp.2.1.2‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hpos : 0 < (1 - (sp.1 : ℝ)) + (sp.1 : ℝ) * (1 / max (1 / 2) ‖sp.2.1.2‖) :=
        pos_convex_comb sp.1.2.1 sp.1.2.2 (one_div_pos.mpr hm)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, add_mul, mul_assoc, one_div_mul_eq_div]
      have hdiv : ‖sp.2.1.2‖ / max (1 / 2) ‖sp.2.1.2‖ ≤ 1 := (div_le_one hm).mpr (le_max_right _ _)
      nlinarith [sp.1.2.1, sp.1.2.2, sp.2.2]⟩
  have hD_cont : Continuous hD_fn :=
    (continuous_bundle_smul E
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_const.div (continuous_const.max (hnorm.comp (continuous_subtype_val.comp continuous_snd)))
            (fun sp => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))))))
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hD_norm : ∀ (s : unitInterval) (p : DiskBundle F E),
      ‖(hD_fn (s, p)).1.2‖ = (1 - (s : ℝ)) * ‖p.1.2‖ + (s : ℝ) * (‖p.1.2‖ / max (1 / 2) ‖p.1.2‖) := fun s p => by
    have hm : 0 < max (1 / 2 : ℝ) ‖p.1.2‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hpos : 0 < (1 - (s : ℝ)) + (s : ℝ) * (1 / max (1 / 2) ‖p.1.2‖) :=
      pos_convex_comb s.2.1 s.2.2 (one_div_pos.mpr hm)
    change ‖((1 - (s : ℝ)) + (s : ℝ) * (1 / max (1 / 2) ‖p.1.2‖)) • p.1.2‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, add_mul, mul_assoc, one_div_mul_eq_div]
  have hD_sph : ∀ (s : unitInterval) (p : DiskBundle F E), ‖p.1.2‖ = 1 → ‖(hD_fn (s, p)).1.2‖ = 1 := fun s p hp => by
    rw [hD_norm, hp, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1), div_one]; ring
  have hD_UD : ∀ (s : unitInterval) (p : DiskBundle F E), p ∈ UD → hD_fn (s, p) ∈ UD := fun s p hp => by
    change (1 / 2 : ℝ) < ‖(hD_fn (s, p)).1.2‖; change (1 / 2 : ℝ) < ‖p.1.2‖ at hp
    rw [hD_norm, max_eq_right (le_of_lt hp), div_self (by linarith)]
    have hdiff : (1 - (s : ℝ)) * ‖p.1.2‖ + (s : ℝ) * 1 - 1 / 2 =
        (1 - (s : ℝ)) * (‖p.1.2‖ - 1 / 2) + (s : ℝ) * (1 / 2) := by ring
    by_cases hs : (s : ℝ) = 0
    · rw [hs] at hdiff ⊢; linarith
    · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs)
      have hterm1 : 0 ≤ (1 - (s : ℝ)) * (‖p.1.2‖ - 1 / 2) := mul_nonneg (sub_nonneg.mpr s.2.2) (by linarith)
      linarith
  have hD_one_UD : ∀ p : DiskBundle F E, p ∈ UD → hD_fn (1, p) ∈ diskSphereSet F E := fun p hp => by
    change ‖(hD_fn (1, p)).1.2‖ = 1; change (1 / 2 : ℝ) < ‖p.1.2‖ at hp
    have hne : ‖p.1.2‖ ≠ 0 := by linarith
    rw [hD_norm, max_eq_right (le_of_lt hp), div_self hne]; simp
  let fD : C(DiskBundle F E, DiskBundle F E) := ⟨fun p => hD_fn (1, p), hD_cont.comp (continuous_const.prodMk continuous_id)⟩
  have hinclD_bij : Function.Bijective (topRelCohomologyMap (ContinuousMap.id (DiskBundle F E)) hSph_U m) := by
    let HD1 : Mod2RelativeHomology.PairHomotopy
        (⟨ContinuousMap.id _, fun _ h => h⟩ : Mod2RelativeHomology.PairMap _ UD _ UD)
        ⟨fD, fun p hp => hSph_U (hD_one_UD p hp)⟩ :=
      { toHomotopy := ⟨⟨hD_fn, hD_cont⟩, fun ⟨⟨b, v⟩, _⟩ => Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [hD_fn]))), fun _ => rfl⟩
        mapsTo := fun s p hp => hD_UD s p hp }
    let HD2 : Mod2RelativeHomology.PairHomotopy
        (⟨ContinuousMap.id _, fun _ h => h⟩ : Mod2RelativeHomology.PairMap _ (diskSphereSet F E) _ (diskSphereSet F E))
        ⟨fD, fun p hp => hD_sph 1 p hp⟩ :=
      { toHomotopy := ⟨⟨hD_fn, hD_cont⟩, fun ⟨⟨b, v⟩, _⟩ => Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [hD_fn]))), fun _ => rfl⟩
        mapsTo := fun s p hp => hD_sph s p hp }
    refine Function.bijective_iff_has_inverse.mpr ⟨topRelCohomologyMap fD hD_one_UD m, ?_, ?_⟩
    · intro z
      have h1 := topRelCohomologyMap_comp_eq_t (f := fD) (g := ContinuousMap.id _) (h := fD)
        (hf := hD_one_UD) (hg := hSph_U) (hh := fun p hp => hSph_U (hD_one_UD p hp)) (fun _ => rfl) m z
      rw [h1, ← LinearMap.congr_fun (topRelCohomologyMap_eq_of_pairHomotopy HD1 m) z]; exact Quotient.inductionOn' z fun _ => rfl
    · intro z
      have h1 := topRelCohomologyMap_comp_eq_t (f := ContinuousMap.id _) (g := fD) (h := fD)
        (hf := hSph_U) (hg := hD_one_UD) (hh := fun p hp => hD_sph 1 p hp) (fun _ => rfl) m z
      rw [h1, ← LinearMap.congr_fun (topRelCohomologyMap_eq_of_pairHomotopy HD2 m) z]; exact Quotient.inductionOn' z fun _ => rfl
  -- Induced collar homotopy on Th(E)
  let hT_raw : (DiskBundle F E ⊕ PUnit.{1}) × unitInterval → ThomSpace F E := fun ps =>
    match ps with
    | (Sum.inl p, s) => thomMk (hD_fn (s, p))
    | (Sum.inr _, _) => thomBasepoint F E
  have hT_raw_cont : Continuous hT_raw := by
    have heq : hT_raw = Sum.elim (fun ps : DiskBundle F E × unitInterval => thomMk (hD_fn (ps.2, ps.1)))
        (fun _ => thomBasepoint F E) ∘ (Homeomorph.sumProdDistrib (X := DiskBundle F E) (Y := PUnit.{1}) (Z := unitInterval)) := by
      ext ⟨p | u, s⟩ <;> rfl
    rw [heq]; exact (Continuous.sumElim (continuous_thomMk.comp (hD_cont.comp continuous_swap)) continuous_const).comp
      (Homeomorph.sumProdDistrib (X := DiskBundle F E) (Y := PUnit.{1}) (Z := unitInterval)).continuous
  have hT_resp : ∀ (s : unitInterval) (a b : DiskBundle F E ⊕ PUnit.{1}),
      thomSetoid F E a b → hT_raw (a, s) = hT_raw (b, s) := fun s a b hab => by
    rcases hab with rfl | ⟨ha, hb⟩; · rfl
    cases a with
    | inl p => cases b with
      | inl p' => exact (thomMk_eq_basepoint_of_norm_eq_one _ (hD_sph s p ha)).trans (thomMk_eq_basepoint_of_norm_eq_one _ (hD_sph s p' hb)).symm
      | inr _ => exact thomMk_eq_basepoint_of_norm_eq_one _ (hD_sph s p ha)
    | inr _ => cases b with
      | inl p' => exact (thomMk_eq_basepoint_of_norm_eq_one _ (hD_sph s p' hb)).symm
      | inr _ => rfl
  let hT_swap : ThomSpace F E × unitInterval → ThomSpace F E := fun xs =>
    Quotient.liftOn xs.1 (fun a => hT_raw (a, xs.2)) (fun a b hab => hT_resp xs.2 a b hab)
  have hT_swap_cont : Continuous hT_swap :=
    isQuotientMap_quotient_mk'.continuous_lift_prod_left hT_raw_cont
  let hT_fn : unitInterval × ThomSpace F E → ThomSpace F E := fun sx => hT_swap (sx.2, sx.1)
  have hT_cont : Continuous hT_fn := hT_swap_cont.comp continuous_swap
  have hT_UT : ∀ (s : unitInterval) (x : ThomSpace F E), x ∈ UT → hT_fn (s, x) ∈ UT := fun s x hx => by
    refine Quotient.inductionOn x (fun a ha => ?_) hx
    cases a with
    | inr _ => exact hBase_U rfl
    | inl p => exact hq_U (hD_UD s p (ha p rfl))
  have hT_one_UT : ∀ x : ThomSpace F E, x ∈ UT → hT_fn (1, x) ∈ ({thomBasepoint F E} : Set (ThomSpace F E)) := fun x hx => by
    refine Quotient.inductionOn x (fun a ha => ?_) hx
    cases a with
    | inr _ => rfl
    | inl p => exact thomMk_eq_basepoint_of_norm_eq_one _ (hD_one_UD p (ha p rfl))
  let fT : C(ThomSpace F E, ThomSpace F E) := ⟨fun x => hT_fn (1, x), hT_cont.comp (continuous_const.prodMk continuous_id)⟩
  have hT_zero : ∀ x : ThomSpace F E, hT_fn (0, x) = x := fun x =>
    Quotient.inductionOn x fun a => match a with
      | Sum.inl ⟨⟨b, v⟩, hv⟩ => congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [hD_fn]))))
      | Sum.inr _ => rfl
  have hinclT_bij : Function.Bijective (topRelCohomologyMap (ContinuousMap.id (ThomSpace F E)) hBase_U m) := by
    let HT1 : Mod2RelativeHomology.PairHomotopy
        (⟨ContinuousMap.id _, fun _ h => h⟩ : Mod2RelativeHomology.PairMap _ UT _ UT)
        ⟨fT, fun x hx => hBase_U (hT_one_UT x hx)⟩ :=
      { toHomotopy := ⟨⟨hT_fn, hT_cont⟩, hT_zero, fun _ => rfl⟩
        mapsTo := fun s x hx => hT_UT s x hx }
    let HT2 : Mod2RelativeHomology.PairHomotopy
        (⟨ContinuousMap.id _, fun _ h => h⟩ : Mod2RelativeHomology.PairMap _ {thomBasepoint F E} _ {thomBasepoint F E})
        ⟨fT, fun x hx => by rw [Set.mem_singleton_iff.mp hx]; rfl⟩ :=
      { toHomotopy := ⟨⟨hT_fn, hT_cont⟩, hT_zero, fun _ => rfl⟩
        mapsTo := fun s x hx => by rw [Set.mem_singleton_iff.mp hx]; rfl }
    refine Function.bijective_iff_has_inverse.mpr ⟨topRelCohomologyMap fT hT_one_UT m, ?_, ?_⟩
    · intro z
      have h1 := topRelCohomologyMap_comp_eq_t (f := fT) (g := ContinuousMap.id _) (h := fT)
        (hf := hT_one_UT) (hg := hBase_U) (hh := fun x hx => hBase_U (hT_one_UT x hx)) (fun _ => rfl) m z
      rw [h1, ← LinearMap.congr_fun (topRelCohomologyMap_eq_of_pairHomotopy HT1 m) z]; exact Quotient.inductionOn' z fun _ => rfl
    · intro z
      have h1 := topRelCohomologyMap_comp_eq_t (f := ContinuousMap.id _) (g := fT) (h := fT)
        (hf := hBase_U) (hg := hT_one_UT) (hh := fun x hx => by rw [Set.mem_singleton_iff.mp hx]; rfl) (fun _ => rfl) m z
      rw [h1, ← LinearMap.congr_fun (topRelCohomologyMap_eq_of_pairHomotopy HT2 m) z]; exact Quotient.inductionOn' z fun _ => rfl
  -- Excision homeomorphism between Z_Dᶜ and Z_Tᶜ
  have hmem_ZT : ∀ p : DiskBundle F E, p ∈ (ZDᶜ : Set (DiskBundle F E)) → thomMk p ∈ (ZTᶜ : Set (ThomSpace F E)) :=
    fun p hp h => hp (h p rfl)
  have hq_exc_bij : Function.Bijective (fun p : ↥(ZDᶜ : Set (DiskBundle F E)) => (⟨thomMk p.1, hmem_ZT p.1 p.2⟩ : ↥(ZTᶜ : Set (ThomSpace F E)))) := by
    constructor
    · intro p₁ p₂ h
      have hlt₁ : ‖p₁.1.1.2‖ < 3 / 4 := not_le.mp p₁.2
      rcases (thomMk_eq_thomMk_iff p₁.1 p₂.1).mp (congrArg Subtype.val h) with heq | ⟨h1, _⟩
      · exact Subtype.ext heq
      · linarith
    · rintro ⟨x, hx⟩
      have hex : ∃ p : DiskBundle F E, thomMk p = x ∧ ‖p.1.2‖ < 3 / 4 := by
        refine Quotient.inductionOn x (fun a ha => ?_) hx
        cases a with
        | inr _ => exact absurd (fun p hp => by have h1 := (thomMk_eq_basepoint_iff p).mp hp; linarith) ha
        | inl p => exact ⟨p, rfl, not_le.mp fun hle => ha fun p' hp' => by
            rcases (thomMk_eq_thomMk_iff p' p).mp hp' with rfl | ⟨h1, _⟩
            · exact hle
            · linarith⟩
      rcases hex with ⟨p, rfl, hlt⟩
      exact ⟨⟨p, not_le.mpr hlt⟩, rfl⟩
  have hq_exc_open : IsOpenMap (fun p : ↥(ZDᶜ : Set (DiskBundle F E)) => (⟨thomMk p.1, hmem_ZT p.1 p.2⟩ : ↥(ZTᶜ : Set (ThomSpace F E)))) := by
    intro W hW
    rcases isOpen_induced_iff.mp hW with ⟨V, hV, rfl⟩
    let W0 : Set (DiskBundle F E) := V ∩ (ZDᶜ : Set (DiskBundle F E))
    have hW0_open : IsOpen W0 := hV.inter hZD_closed.isOpen_compl
    have hT_open : IsOpen (thomMk '' W0) := by
      change IsOpen (Quotient.mk (thomSetoid F E) ⁻¹' (thomMk '' W0))
      rw [isOpen_sum_iff]; refine ⟨?_, ?_⟩
      · have heq : Sum.inl ⁻¹' (Quotient.mk (thomSetoid F E) ⁻¹' (thomMk '' W0)) = W0 := by
          ext p; simp only [Set.mem_preimage]; constructor
          · rintro ⟨p', hp', hp'p⟩
            have hlt' : ‖p'.1.2‖ < 3 / 4 := not_le.mp hp'.2
            rcases (thomMk_eq_thomMk_iff p' p).mp hp'p with rfl | ⟨h1, _⟩
            · exact hp'
            · linarith
          · intro hp; exact ⟨p, hp, rfl⟩
        rw [heq]; exact hW0_open
      · convert isOpen_empty; ext u; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨p, hp, hpeq⟩; have hlt : ‖p.1.2‖ < 3 / 4 := not_le.mp hp.2; have h1 := (thomMk_eq_basepoint_iff p).mp hpeq; linarith
    refine isOpen_induced_iff.mpr ⟨thomMk '' W0, hT_open, ?_⟩
    ext ⟨x, hx⟩; simp only [Set.mem_preimage, Set.mem_image]; constructor
    · rintro ⟨p, ⟨hpV, hpZ⟩, rfl⟩; exact ⟨⟨p, hpZ⟩, hpV, rfl⟩
    · rintro ⟨⟨p, hpZ⟩, hpV, hpx⟩; exact ⟨p, ⟨hpV, hpZ⟩, congrArg Subtype.val hpx⟩
  let eExc : ↥(ZDᶜ : Set (DiskBundle F E)) ≃ₜ ↥(ZTᶜ : Set (ThomSpace F E)) :=
    (Equiv.ofBijective _ hq_exc_bij).toHomeomorphOfContinuousOpen (continuous_thomMk.comp continuous_subtype_val |>.subtype_mk _) hq_exc_open
  have heExc : ∀ p : ↥(ZDᶜ : Set (DiskBundle F E)), p ∈ Subtype.val ⁻¹' UD ↔ eExc p ∈ Subtype.val ⁻¹' UT := fun p => by
    change p.1 ∈ UD ↔ thomMk p.1 ∈ UT
    exact ⟨fun hp => hq_U hp, fun hp => hp p.1 rfl⟩
  have hqU_bij : Function.Bijective (topRelCohomologyMap q hq_U m) := by
    have hsq : ∀ z : topRelCohomology (ThomSpace F E) UT m,
        topRelCohomology_excision hZD_sub m (topRelCohomologyMap q hq_U m z) =
          topPairHomeomorphEquiv eExc heExc m (topRelCohomology_excision hZT_sub m z) := fun z =>
      (topRelCohomologyMap_comp_eq_t (f := ⟨Subtype.val, continuous_subtype_val⟩) (g := q)
        (h := q.comp ⟨Subtype.val, continuous_subtype_val⟩)
        (hf := fun _ h => h) (hg := hq_U) (hh := fun p hp => hq_U hp) (fun _ => rfl) m z).trans
        (topRelCohomologyMap_comp_eq_t (f := ⟨eExc, eExc.continuous⟩) (g := ⟨Subtype.val, continuous_subtype_val⟩)
          (h := q.comp ⟨Subtype.val, continuous_subtype_val⟩)
          (hf := fun p hp => (heExc p).mp hp) (hg := fun _ h => h) (hh := fun p hp => hq_U hp)
          (fun _ => rfl) m z).symm
    have hcomp : (topRelCohomologyMap q hq_U m : _ → _) =
        (topRelCohomology_excision hZD_sub m).symm ∘ topPairHomeomorphEquiv eExc heExc m ∘ topRelCohomology_excision hZT_sub m :=
      funext fun z => (topRelCohomology_excision hZD_sub m).injective (by simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]; exact hsq z)
    rw [hcomp]
    exact (topRelCohomology_excision hZD_sub m).symm.bijective.comp
      ((topPairHomeomorphEquiv eExc heExc m).bijective.comp (topRelCohomology_excision hZT_sub m).bijective)
  have hq_bij : Function.Bijective (topRelCohomologyMap q hq_sph m) := by
    have hsq : ∀ z : topRelCohomology (ThomSpace F E) UT m,
        topRelCohomologyMap q hq_sph m (topRelCohomologyMap (ContinuousMap.id _) hBase_U m z) =
          topRelCohomologyMap (ContinuousMap.id _) hSph_U m (topRelCohomologyMap q hq_U m z) := fun z =>
      (topRelCohomologyMap_comp_eq_t (h := q) (hh := fun p hp => hBase_U (hq_sph hp)) (fun _ => rfl) m z).trans
        (topRelCohomologyMap_comp_eq_t (fun _ => rfl) m z).symm
    let eT := LinearEquiv.ofBijective (topRelCohomologyMap (ContinuousMap.id _) hBase_U m) hinclT_bij
    have hcomp : (topRelCohomologyMap q hq_sph m : _ → _) =
        topRelCohomologyMap (ContinuousMap.id _) hSph_U m ∘ topRelCohomologyMap q hq_U m ∘ eT.symm :=
      funext fun z => by simpa [eT] using hsq (eT.symm z)
    rw [hcomp]; exact hinclD_bij.comp (hqU_bij.comp eT.symm.bijective)
  exact LinearEquiv.ofBijective (topRelCohomologyMap q hq_sph m) hq_bij

lemma thomQuotRelEquiv_apply (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖))
    (m : ℕ) (x : topRelCohomology (ThomSpace F E) {thomBasepoint F E} m) :
    thomQuotRelEquiv E hnorm m x =
      topRelCohomologyMap (A := diskSphereSet F E) (B := {thomBasepoint F E})
        ⟨thomMk, continuous_thomMk⟩ (fun p hp => thomMk_eq_basepoint_of_norm_eq_one p hp) m x := rfl

end RadialComparison

/-- **Pair-cohomology comparison between `(Th(E), {∞})` and `(E, E \ 0)`** for any real Euclidean
vector bundle `E → B` over compact `B` with continuous fiber norm `hnorm`. -/
def thomSpaceRelCohomologyEquiv
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    {r : ℕ} (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖))
    (m : ℕ) :
    topRelCohomology (ThomSpace (EuclideanSpace ℝ (Fin r)) E)
      {thomBasepoint (EuclideanSpace ℝ (Fin r)) E} m ≃ₗ[ZMod 2]
    topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)
      (nonzeroSet (EuclideanSpace ℝ (Fin r)) E) m :=
  (thomQuotRelEquiv E hnorm m).trans
    ((diskSphereRelEquiv E hnorm m).symm.trans (diskBundleRelEquiv E hnorm m).symm)

/-- `thomSpaceRelCohomologyEquiv` commutes with relative Steenrod squares `relSq`. -/
theorem thomSpaceRelCohomologyEquiv_relSq
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    {r : ℕ} (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖))
    (m k : ℕ)
    (x : topRelCohomology (ThomSpace (EuclideanSpace ℝ (Fin r)) E)
      {thomBasepoint (EuclideanSpace ℝ (Fin r)) E} m) :
    thomSpaceRelCohomologyEquiv E hnorm (m + k)
      (relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ E}) m k x) =
    relSq (topSSet _) (subspaceSubcomplex _ (nonzeroSet _ E)) m k
      (thomSpaceRelCohomologyEquiv E hnorm m x) := by
  have hq : thomQuotRelEquiv E hnorm (m + k) (relSq _ _ m k x) =
      relSq _ _ m k (thomQuotRelEquiv E hnorm m x) := by
    rw [thomQuotRelEquiv_apply, thomQuotRelEquiv_apply]
    exact topRelCohomologyMap_relSq (A := diskSphereSet _ E) (B := {thomBasepoint _ E})
      ⟨thomMk, continuous_thomMk⟩ (fun p hp => thomMk_eq_basepoint_of_norm_eq_one p hp) m k x
  have hs : diskSphereRelEquiv E hnorm (m + k) (relSq _ _ m k
        (diskBundleRelEquiv E hnorm m (thomSpaceRelCohomologyEquiv E hnorm m x))) =
      relSq _ _ m k (diskSphereRelEquiv E hnorm m
        (diskBundleRelEquiv E hnorm m (thomSpaceRelCohomologyEquiv E hnorm m x))) := by
    rw [diskSphereRelEquiv_apply, diskSphereRelEquiv_apply]
    exact topRelCohomologyMap_relSq (A := diskSphereSet _ E) (B := diskNonzeroSet _ E) (ContinuousMap.id _)
      (fun p hp hv => by change ‖p.1.2‖ = 1 at hp; change p.1.2 = 0 at hv; rw [hv, norm_zero] at hp; exact zero_ne_one hp) m k _
  have hd : diskBundleRelEquiv E hnorm (m + k) (relSq _ _ m k (thomSpaceRelCohomologyEquiv E hnorm m x)) =
      relSq _ _ m k (diskBundleRelEquiv E hnorm m (thomSpaceRelCohomologyEquiv E hnorm m x)) := by
    rw [diskBundleRelEquiv_apply, diskBundleRelEquiv_apply]
    exact topRelCohomologyMap_relSq (A := diskNonzeroSet _ E) (B := nonzeroSet _ E)
      ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) m k _
  apply (diskBundleRelEquiv E hnorm (m + k)).injective
  apply (diskSphereRelEquiv E hnorm (m + k)).injective
  have hlhs : ∀ (n : ℕ) (y : topRelCohomology (ThomSpace (EuclideanSpace ℝ (Fin r)) E)
      {thomBasepoint (EuclideanSpace ℝ (Fin r)) E} n),
      diskSphereRelEquiv E hnorm n (diskBundleRelEquiv E hnorm n (thomSpaceRelCohomologyEquiv E hnorm n y)) =
      thomQuotRelEquiv E hnorm n y := fun n y => by
    change diskSphereRelEquiv E hnorm n (diskBundleRelEquiv E hnorm n
      ((diskBundleRelEquiv E hnorm n).symm ((diskSphereRelEquiv E hnorm n).symm (thomQuotRelEquiv E hnorm n y)))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [hlhs (m + k), hq, hd, hs, hlhs m]

/-- Mod-2 Thom isomorphism on `(Th(E), {∞})`: `H^m(B; 𝔽₂) ≃ₗ H^{m+r}(Th(E), {∞}; 𝔽₂)`. -/
def thomSpaceIso
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    {r : ℕ} (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖))
    (m : ℕ) :
    topCohomology B m ≃ₗ[ZMod 2]
      topRelCohomology (ThomSpace (EuclideanSpace ℝ (Fin r)) E)
        {thomBasepoint (EuclideanSpace ℝ (Fin r)) E} (m + r) :=
  (thomCupEquiv r E m).trans (thomSpaceRelCohomologyEquiv E hnorm (m + r)).symm

/-- Non-vacuous sanity check: on the trivial line bundle over `PUnit`, the Thom space class in
`H^1(Th(ℝ → pt), {∞}; 𝔽₂)` is nonzero. -/
theorem thomSpaceCohomology_punit_sanity :
    thomSpaceIso (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1)))
      (continuous_iff_continuousAt.mpr fun _ => continuous_norm.continuousAt.comp
        ((FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 1))
          (E := Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) id).mp continuousAt_id).2)
      0 (cohomologyOne (topSSet PUnit.{1})) ≠ 0 := fun h0 => by
  have h1 := (thomSpaceIso (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1)))
    (continuous_iff_continuousAt.mpr fun _ => continuous_norm.continuousAt.comp
      ((FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 1))
        (E := Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) id).mp continuousAt_id).2)
    0).injective (h0.trans (map_zero _).symm)
  have h2 : cochainOne (topSSet PUnit.{1}) = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp h1)
  exact one_ne_zero (congrFun h2 (((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩))

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
