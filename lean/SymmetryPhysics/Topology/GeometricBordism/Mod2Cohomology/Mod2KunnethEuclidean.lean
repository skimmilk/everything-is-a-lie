/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2KunnethGlue
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.TrivialBundleThom
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.ClosedManifoldPoincareDuality

/-!
# Euclidean Base Case for Compactly Supported Mod-2 Künneth

This module establishes the Euclidean base case of the compactly supported mod-2 Künneth theorem:
1. Rational open boxes `openBox a b` and coordinatewise homeomorphisms `openBoxHomeoFin` onto
   `Fin d → ℝ`.
2. Radial retraction homotopy invariance (`finReal_radial_res_bijective`) showing that compact
   subsets of `(Fin d → ℝ) × Z` reduce to `{0} × Z` (`finReal_of_zero_bijective`).
3. Bijectivity of `kunnethCompactMap (Set.univ : Set (Fin d → ℝ)) Y n`
   (`kunnethCompactMap_finReal_bijective`) by identifying the single nonzero degree-`d` summand
   with the trivial-bundle Thom isomorphism `trivialBundleThomIso Y d (n - d)`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.Kunneth

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open scoped BigOperators TensorProduct

section BaseCase

private def openUnitIntervalHomeoReal : ↥(Set.Ioo (-1 : ℝ) 1) ≃ₜ ℝ where
  toFun u := u.1 / (1 - |u.1|)
  invFun y := ⟨y / (1 + |y|), by
    have hpos : 0 < 1 + |y| := by positivity
    rw [Set.mem_Ioo, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
    constructor <;> linarith [neg_abs_le y, le_abs_self y]⟩
  left_inv u := Subtype.ext <| by
    have hu : abs u.1 < 1 := abs_lt.mpr u.2
    have hpos : 0 < 1 - abs u.1 := by linarith
    have habs : abs (u.1 / (1 - abs u.1)) = abs u.1 / (1 - abs u.1) := by rw [abs_div, abs_of_pos hpos]
    dsimp only; rw [habs]; field_simp [hpos.ne']; ring
  right_inv y := by
    have hpos : 0 < 1 + abs y := by positivity
    have habs : abs (y / (1 + abs y)) = abs y / (1 + abs y) := by rw [abs_div, abs_of_pos hpos]
    dsimp only; rw [habs]; field_simp [hpos.ne']; ring
  continuous_toFun := continuous_subtype_val.div (continuous_const.sub continuous_subtype_val.abs)
    fun u => ne_of_gt (by linarith [abs_lt.mpr u.2])
  continuous_invFun := (continuous_id.div (continuous_const.add continuous_abs)
    fun y => (by positivity : (0 : ℝ) < 1 + abs y).ne').subtype_mk fun y => by
      have hpos : 0 < 1 + abs y := by positivity
      change y / (1 + abs y) ∈ Set.Ioo (-1) 1
      rw [Set.mem_Ioo, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
      constructor <;> linarith [neg_abs_le y, le_abs_self y]

private def openIntervalHomeoReal (a b : ℝ) (hab : a < b) : ↥(Set.Ioo a b) ≃ₜ ℝ :=
  ({ toFun := fun t => ⟨(2 * t.1 - (a + b)) / (b - a), by
        have hpos : 0 < b - a := sub_pos.mpr hab
        rw [Set.mem_Ioo, lt_div_iff₀ hpos, div_lt_iff₀ hpos]; constructor <;> linarith [t.2.1, t.2.2]⟩
     invFun := fun u => ⟨(a + b) / 2 + u.1 * (b - a) / 2, by
        constructor <;> nlinarith [u.2.1, u.2.2, hab]⟩
     left_inv := fun t => Subtype.ext (by have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'; field_simp [hne]; ring)
     right_inv := fun u => Subtype.ext (by have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'; field_simp [hne]; ring)
     continuous_toFun := (((continuous_const.mul continuous_subtype_val).sub continuous_const).div_const _).subtype_mk _
     continuous_invFun := (continuous_const.add ((continuous_subtype_val.mul continuous_const).div_const _)).subtype_mk _ } :
    ↥(Set.Ioo a b) ≃ₜ ↥(Set.Ioo (-1 : ℝ) 1)).trans openUnitIntervalHomeoReal

/-- Open coordinate box `∏ i, (a i, b i)` inside `EuclideanSpace ℝ (Fin d)`. -/
def openBox {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, a i < x.ofLp i ∧ x.ofLp i < b i}

lemma isOpen_openBox {d : ℕ} (a b : Fin d → ℝ) : IsOpen (openBox a b) := by
  have heq : openBox a b = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) => x.ofLp i) ⁻¹' Set.Ioo (a i) (b i) := by
    ext x; simp [openBox, Set.mem_Ioo]
  rw [heq]; exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage ((EuclideanSpace.proj i).continuous)

/-- Coordinatewise homeomorphism from any nonempty open box to `Fin d → ℝ`. -/
def openBoxHomeoFin {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    ↥(openBox a b) ≃ₜ (Fin d → ℝ) where
  toFun x i := openIntervalHomeoReal (a i) (b i) (hab i) ⟨x.1.ofLp i, x.2 i⟩
  invFun y := ⟨WithLp.toLp 2 fun i => ((openIntervalHomeoReal (a i) (b i) (hab i)).symm (y i)).1,
    fun i => ((openIntervalHomeoReal (a i) (b i) (hab i)).symm (y i)).2⟩
  left_inv x := Subtype.ext (by ext i; exact congrArg Subtype.val ((openIntervalHomeoReal (a i) (b i) (hab i)).symm_apply_apply _))
  right_inv y := funext fun i => (openIntervalHomeoReal (a i) (b i) (hab i)).apply_symm_apply _
  continuous_toFun := continuous_pi fun i => (openIntervalHomeoReal (a i) (b i) (hab i)).continuous.comp
    (((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    (continuous_pi fun i => continuous_subtype_val.comp
      ((openIntervalHomeoReal (a i) (b i) (hab i)).symm.continuous.comp (continuous_apply i)))).subtype_mk _

private def subspaceTopIso' (X : Type) [TopologicalSpace X] (A : Set X) :
    ((subspaceSubcomplex X A : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet ↥A where
  hom :=
    { app := fun m => TypeCat.ofHom fun σ => ((TopCat.of ↥A).toSSetObjEquiv m).symm <|
        ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv m σ.1) t, σ.2 ⟨t, rfl⟩⟩,
          ((TopCat.of X).toSSetObjEquiv m σ.1).continuous.subtype_mk _⟩
      naturality := fun _ _ _ => by ext σ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext t; rfl }
  inv :=
    { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m τ,
        by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥A).toSSetObjEquiv m τ) t).2⟩
      naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext t; rfl }
  hom_inv_id := by ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
  inv_hom_id := by ext m τ; apply ((TopCat.of ↥A).toSSetObjEquiv m).injective; ext t; rfl

private lemma finReal_radial_res_bijective (d : ℕ) (Z : Type) [TopologicalSpace Z] (R : ℝ) (hR : 1 ≤ R) (k : ℕ) :
    Function.Bijective (topRelCohomologyMap (ContinuousMap.id ((Fin d → ℝ) × Z))
      (A := (Metric.closedBall (0 : Fin d → ℝ) R)ᶜ ×ˢ (Set.univ : Set Z))
      (B := finNonzero d ×ˢ (Set.univ : Set Z))
      (fun p hp => ⟨fun h0 => hp.1 (by change p.1 = 0 at h0; rw [h0]; exact Metric.mem_closedBall_self (by linarith)), trivial⟩) k) := by
  let S₁ : Set ((Fin d → ℝ) × Z) := (Metric.closedBall (0 : Fin d → ℝ) R)ᶜ ×ˢ Set.univ
  let S₂ : Set ((Fin d → ℝ) × Z) := finNonzero d ×ˢ Set.univ
  have hsub : S₁ ⊆ S₂ := fun p hp => ⟨fun h0 => hp.1 (by rw [h0]; exact Metric.mem_closedBall_self (by linarith)), trivial⟩
  let ι : C(↥S₁, ↥S₂) := ⟨fun p => ⟨p.1, hsub p.2⟩, continuous_subtype_val.subtype_mk _⟩
  let sc : ↥S₂ → ℝ := fun p => max 1 ((R + 1) / ‖p.1.1‖)
  have hsc_cont : Continuous sc := continuous_const.max (continuous_const.div
    ((continuous_fst.comp continuous_subtype_val).norm) fun p => norm_ne_zero_iff.mpr p.2.1)
  have hsc_ge : ∀ p, 1 ≤ sc p := fun _ => le_max_left _ _
  let ρ : C(↥S₂, ↥S₁) := ⟨fun p => ⟨(sc p • p.1.1, p.1.2), ⟨by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    have hnp : 0 < ‖p.1.1‖ := norm_pos_iff.mpr p.2.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hsc_ge p])]
    have hle : (R + 1) / ‖p.1.1‖ ≤ sc p := le_max_right _ _
    have hmul : R + 1 ≤ sc p * ‖p.1.1‖ := by rwa [div_le_iff₀ hnp] at hle
    linarith, trivial⟩⟩, ((hsc_cont.smul (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  have hH1 : ContinuousMap.Homotopy (ContinuousMap.id ↥S₁) (ρ.comp ι) :=
    { toFun := fun q => ⟨(((1 - (q.1 : ℝ) + (q.1 : ℝ) * sc (ι q.2)) • q.2.1.1), q.2.1.2), ⟨by
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at q ⊢
        have hc : 1 ≤ 1 - (q.1 : ℝ) + (q.1 : ℝ) * sc (ι q.2) := by nlinarith [q.1.2.1, hsc_ge (ι q.2)]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        have hgt : R < ‖q.2.1.1‖ := by simpa [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using q.2.2.1
        nlinarith [norm_nonneg q.2.1.1], trivial⟩⟩
      continuous_toFun := ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul (hsc_cont.comp (ι.continuous.comp continuous_snd)))).smul
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun p => Subtype.ext (Prod.ext (by simp) rfl)
      map_one_left := fun p => Subtype.ext (Prod.ext (by simp [ρ, ι]) rfl) }
  have hH2 : ContinuousMap.Homotopy (ContinuousMap.id ↥S₂) (ι.comp ρ) :=
    { toFun := fun q => ⟨(((1 - (q.1 : ℝ) + (q.1 : ℝ) * sc q.2) • q.2.1.1), q.2.1.2), ⟨by
        have hc : 1 ≤ 1 - (q.1 : ℝ) + (q.1 : ℝ) * sc q.2 := by nlinarith [q.1.2.1, hsc_ge q.2]
        exact smul_ne_zero (by linarith) q.2.2.1, trivial⟩⟩
      continuous_toFun := ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul (hsc_cont.comp continuous_snd))).smul
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun p => Subtype.ext (Prod.ext (by simp) rfl)
      map_one_left := fun p => Subtype.ext (Prod.ext (by simp [ρ, ι]) rfl) }
  have hι_bij : ∀ m, Function.Bijective (Mod2CapProduct.cohomologyMap (topSSetMap ι) m) := fun m => by
    have h1 := topCohomologyMap_eq_of_homotopy hH1 m
    have h2 := topCohomologyMap_eq_of_homotopy hH2 m
    have hcomp_id : ∀ {A : Type} [TopologicalSpace A] (x : topCohomology A m),
        Mod2CapProduct.cohomologyMap (topSSetMap (ContinuousMap.id A)) m x = x := fun x =>
      Quotient.inductionOn' x fun _ => rfl
    have hcomp2 : ∀ {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
        (f : C(A, B)) (g : C(B, C)) (x : topCohomology C m),
        Mod2CapProduct.cohomologyMap (topSSetMap f) m (Mod2CapProduct.cohomologyMap (topSSetMap g) m x) =
          Mod2CapProduct.cohomologyMap (topSSetMap (g.comp f)) m x := fun _ _ x =>
      Quotient.inductionOn' x fun _ => rfl
    refine ⟨fun a b hab => ?_, fun y => ⟨Mod2CapProduct.cohomologyMap (topSSetMap ρ) m y, ?_⟩⟩
    · have ha : a = Mod2CapProduct.cohomologyMap (topSSetMap ρ) m (Mod2CapProduct.cohomologyMap (topSSetMap ι) m a) := by
        rw [hcomp2, ← LinearMap.congr_fun h2 a, hcomp_id]
      have hb : b = Mod2CapProduct.cohomologyMap (topSSetMap ρ) m (Mod2CapProduct.cohomologyMap (topSSetMap ι) m b) := by
        rw [hcomp2, ← LinearMap.congr_fun h2 b, hcomp_id]
      rw [ha, hb, hab]
    · rw [hcomp2, ← LinearMap.congr_fun h1 y, hcomp_id]
  have hmaps : ∀ m (σ : (topSSet ((Fin d → ℝ) × Z)).obj m),
      σ ∈ (subspaceSubcomplex _ S₁).obj m → (topSSetMap (ContinuousMap.id _)).app m σ ∈ (subspaceSubcomplex _ S₂).obj m :=
    fun _ _ h => h.trans hsub
  refine relCohomologyMap_bijective_of_pair (topSSetMap (ContinuousMap.id _)) hmaps
    (fun m => by convert Function.bijective_id; ext z; exact Quotient.inductionOn' z fun _ => rfl)
    (fun m => ?_) k
  let e1 := subspaceTopIso' ((Fin d → ℝ) × Z) S₁
  let e2 := subspaceTopIso' ((Fin d → ℝ) × Z) S₂
  have hfac : subcomplexRestrictHom (topSSetMap (ContinuousMap.id _)) hmaps =
      e1.hom ≫ topSSetMap ι ≫ e2.inv := by
    ext j σ; apply Subtype.ext; apply ((TopCat.of _).toSSetObjEquiv j).injective; ext t <;> rfl
  have hc : (Mod2CapProduct.cohomologyMap (subcomplexRestrictHom (topSSetMap (ContinuousMap.id _)) hmaps) m : _ → _) =
      Mod2CapProduct.cohomologyMap e1.hom m ∘ Mod2CapProduct.cohomologyMap (topSSetMap ι) m ∘
        Mod2CapProduct.cohomologyMap e2.inv m :=
    funext fun z => Quotient.inductionOn' z fun _ => congrArg (cohomologyMk _ m) (Subtype.ext (by rw [hfac]; rfl))
  rw [hc]; exact (cohomologyMap_bijective_of_iso e1 m).comp ((hι_bij m).comp (cohomologyMap_bijective_of_iso e2.symm m))

private lemma finReal_of_zero_bijective (d : ℕ) (Z : Type) [TopologicalSpace Z] [CompactSpace Z] (k : ℕ) :
    Function.Bijective (compactCohomologyOf ((Set.univ : Set (Fin d → ℝ)) ×ˢ (Set.univ : Set Z)) k
      ⟨{(0 : Fin d → ℝ)} ×ˢ Set.univ, isCompact_singleton.prod isCompact_univ, Set.prod_mono (Set.subset_univ _) Set.Subset.rfl⟩) := by
  let U : Set ((Fin d → ℝ) × Z) := Set.univ ×ˢ Set.univ
  let K₀ : CompactIn U := ⟨{(0 : Fin d → ℝ)} ×ˢ Set.univ, isCompact_singleton.prod isCompact_univ, Set.prod_mono (Set.subset_univ _) Set.Subset.rfl⟩
  let eU : ↥U ≃ₜ (Fin d → ℝ) × Z :=
    { toFun := Subtype.val, invFun := fun p => ⟨p, ⟨trivial, trivial⟩⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := continuous_subtype_val, continuous_invFun := continuous_id.subtype_mk _ }
  have hres_ball : ∀ (R : ℝ) (hR : 1 ≤ R),
      Function.Bijective (compactRes U k K₀ ⟨Metric.closedBall 0 R ×ˢ Set.univ,
        (isCompact_closedBall (0 : Fin d → ℝ) R).prod isCompact_univ, Set.prod_mono (Set.subset_univ _) Set.Subset.rfl⟩
        (fun p hp => ⟨by rw [Set.mem_singleton_iff.mp hp.1]; exact Metric.mem_closedBall_self (by linarith), trivial⟩)) := by
    intro R hR
    let KR : CompactIn U := ⟨Metric.closedBall 0 R ×ˢ Set.univ, (isCompact_closedBall (0 : Fin d → ℝ) R).prod isCompact_univ, Set.prod_mono (Set.subset_univ _) Set.Subset.rfl⟩
    have hK0 : ∀ x : ↥U, x ∈ uCompl U K₀ ↔ eU x ∈ finNonzero d ×ˢ (Set.univ : Set Z) := fun _ => by simp [uCompl, K₀, finNonzero, eU]
    have hKR : ∀ x : ↥U, x ∈ uCompl U KR ↔ eU x ∈ (Metric.closedBall (0 : Fin d → ℝ) R)ᶜ ×ˢ (Set.univ : Set Z) := fun _ => by simp [uCompl, KR, eU]
    have hEq : (compactRes U k K₀ KR (fun p hp => ⟨by rw [Set.mem_singleton_iff.mp hp.1]; exact Metric.mem_closedBall_self (by linarith), trivial⟩) : _ → _) =
        (topPairHomeomorphEquiv eU hKR k) ∘
          topRelCohomologyMap (ContinuousMap.id ((Fin d → ℝ) × Z))
            (A := (Metric.closedBall (0 : Fin d → ℝ) R)ᶜ ×ˢ (Set.univ : Set Z))
            (B := finNonzero d ×ˢ (Set.univ : Set Z))
            (fun p hp => ⟨fun h0 => hp.1 (by change p.1 = 0 at h0; rw [h0]; exact Metric.mem_closedBall_self (by linarith)), trivial⟩) k ∘
          (topPairHomeomorphEquiv eU hK0 k).symm := funext fun α =>
      Quotient.inductionOn' α fun a => congrArg (relCohomologyMk _ _ k) (Subtype.ext rfl)
    rw [hEq]; exact (topPairHomeomorphEquiv eU hKR k).bijective.comp
      ((finReal_radial_res_bijective d Z R hR k).comp (topPairHomeomorphEquiv eU hK0 k).symm.bijective)
  have hcofinal : ∀ K : CompactIn U, ∃ R : ℝ, 1 ≤ R ∧ K.1 ⊆ Metric.closedBall (0 : Fin d → ℝ) R ×ˢ Set.univ := fun K => by
    obtain ⟨R₀, hR₀⟩ := (K.2.1.image continuous_fst).isBounded.subset_closedBall (0 : Fin d → ℝ)
    exact ⟨max 1 R₀, le_max_left _ _, fun p hp =>
      ⟨Metric.closedBall_subset_closedBall (le_max_right _ _) (hR₀ ⟨p, hp, rfl⟩), trivial⟩⟩
  refine ⟨fun α β hab => ?_, fun y => ?_⟩
  · have hsum : compactCohomologyOf U k K₀ (α + β) = 0 := by
      rw [map_add, hab]; have := congrArg (· • compactCohomologyOf U k K₀ β) (show (1 : ZMod 2) + 1 = 0 by decide); simpa [add_smul] using this
    obtain ⟨K₁, hK01, hres0⟩ := compactCohomologyOf_eq_zero_iff.mp hsum
    obtain ⟨R, hR, hK1R⟩ := hcofinal K₁
    let KR : CompactIn U := ⟨Metric.closedBall 0 R ×ˢ Set.univ, (isCompact_closedBall (0 : Fin d → ℝ) R).prod isCompact_univ, Set.prod_mono (Set.subset_univ _) Set.Subset.rfl⟩
    have h0R : compactRes U k K₀ KR (hK01.trans hK1R) (α + β) = 0 := by
      rw [← compactRes_comp hK01 hK1R, hres0, map_zero]
    have hab0 : α + β = 0 := (hres_ball R hR).1 (h0R.trans (map_zero _).symm)
    have hself : β + β = 0 := by
      have := congrArg (· • β) (show (1 : ZMod 2) + 1 = 0 by decide); simpa [add_smul] using this
    calc α = α + (β + β) := by rw [hself, add_zero]
      _ = (α + β) + β := (add_assoc α β β).symm
      _ = β := by rw [hab0, zero_add]
  · obtain ⟨K, β, rfl⟩ := compactCohomology_exists_of U k y
    obtain ⟨R, hR, hKR⟩ := hcofinal K
    let KR : CompactIn U := ⟨Metric.closedBall 0 R ×ˢ Set.univ, (isCompact_closedBall (0 : Fin d → ℝ) R).prod isCompact_univ, Set.prod_mono (Set.subset_univ _) Set.Subset.rfl⟩
    obtain ⟨α, hα⟩ := (hres_ball R hR).2 (compactRes U k K KR hKR β)
    exact ⟨α, by rw [← compactCohomologyOf_res (K₂ := KR) (fun p hp => ⟨by rw [Set.mem_singleton_iff.mp hp.1]; exact Metric.mem_closedBall_self (by linarith), trivial⟩), hα, compactCohomologyOf_res hKR]⟩

private def relCohomologyCastEquiv {X : Type} [TopologicalSpace X] {A : Set X} {a b : ℕ} (h : a = b) :
    topRelCohomology X A a ≃ₗ[ZMod 2] topRelCohomology X A b where
  toFun := relCohomologyCast (topSSet X) (subspaceSubcomplex X A) h
  invFun := relCohomologyCast (topSSet X) (subspaceSubcomplex X A) h.symm
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv z := by subst h; rfl
  right_inv z := by subst h; rfl

private lemma punit_cohomology_pos_subsingleton (m : ℕ) (hm : 0 < m) :
    Subsingleton (topCohomology PUnit.{1} m) := by
  have hsub : Subsingleton (topCohomology (EuclideanSpace ℝ (Fin 0)) m) :=
    poincareDuality_above_dim (manifoldOrientationSystem 0 (EuclideanSpace ℝ (Fin 0)))
      (fun k => manifold_dualityMap_bijective (EuclideanSpace ℝ (Fin 0)) isOpen_univ k) hm
  let e : PUnit.{1} ≃ₜ EuclideanSpace ℝ (Fin 0) :=
    { toFun := fun _ => 0, invFun := fun _ => PUnit.unit, left_inv := fun _ => rfl,
      right_inv := fun x => Subsingleton.elim 0 x, continuous_toFun := continuous_const, continuous_invFun := continuous_const }
  exact (topCohomologyEquivOfHomeomorph e m).toEquiv.subsingleton_congr.mpr hsub

private lemma finReal_relCohomology_ne_subsingleton (d k : ℕ) (hk : k ≠ d) :
    Subsingleton (topRelCohomology (Fin d → ℝ) (finNonzero d) k) := by
  let e : (Fin d → ℝ) ≃ₜ PUnit.{1} × (Fin d → ℝ) :=
    { toFun := fun v => (PUnit.unit, v), invFun := Prod.snd, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := continuous_const.prodMk continuous_id, continuous_invFun := continuous_snd }
  have he : ∀ v, v ∈ finNonzero d ↔ e v ∈ Set.univ ×ˢ finNonzero d := fun _ => by simp [e]
  refine (topPairHomeomorphEquiv e he k).toEquiv.subsingleton_congr.mp ?_
  by_cases hlt : k < d
  · exact trivialBundle_relCohomology_lt_subsingleton PUnit.{1} d k hlt
  · have hge : d ≤ k := Nat.le_of_not_lt hlt
    have hpos : 0 < k - d := by omega
    have hsub := punit_cohomology_pos_subsingleton (k - d) hpos
    exact ((trivialBundleThomIso PUnit.{1} d (k - d)).trans
      (relCohomologyCastEquiv (Nat.sub_add_cancel hge))).toEquiv.subsingleton_congr.mp hsub

set_option maxHeartbeats 400000 in
/-- Base case: `kunnethCompactMap (Set.univ : Set (Fin d → ℝ)) Y n` is bijective for every `d, n`
and every compact space `Y`. -/
theorem kunnethCompactMap_finReal_bijective (d : ℕ) {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (n : ℕ) :
    Function.Bijective (kunnethCompactMap (Set.univ : Set (Fin d → ℝ)) Y n) := by
  let X := Fin d → ℝ
  let K₀ : CompactIn (Set.univ : Set X) := ⟨{0}, isCompact_singleton, Set.subset_univ _⟩
  let K₀pt : CompactIn ((Set.univ : Set X) ×ˢ (Set.univ : Set PUnit.{1})) :=
    ⟨{(0 : X)} ×ˢ Set.univ, isCompact_singleton.prod isCompact_univ, Set.prod_mono (Set.subset_univ _) Set.Subset.rfl⟩
  let eX_pt : ↥((Set.univ : Set X) ×ˢ (Set.univ : Set PUnit.{1})) ≃ₜ ↥(Set.univ : Set X) :=
    { toFun := fun p => ⟨p.1.1, trivial⟩, invFun := fun x => ⟨(x.1, PUnit.unit), ⟨trivial, trivial⟩⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _,
      continuous_invFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ }
  have hOfX : ∀ k, Function.Bijective (compactCohomologyOf (Set.univ : Set X) k K₀) := fun k => by
    let h1 := finReal_of_zero_bijective d PUnit.{1} k
    let eC := compactCohomologyEquivOfHomeo eX_pt k
    let eR := topPairHomeomorphEquiv eX_pt (A := uCompl _ K₀pt) (B := uCompl Set.univ K₀) (fun _ => by simp [uCompl, K₀, K₀pt, eX_pt]) k
    have hfac : (compactCohomologyOf (Set.univ : Set X) k K₀ : _ → _) =
        eC.symm ∘ compactCohomologyOf _ k K₀pt ∘ eR := funext fun α => by
      apply eC.injective; dsimp only [Function.comp_apply]; rw [LinearEquiv.apply_symm_apply]
      change compactCohomologyPullHomeo eX_pt k (compactCohomologyOf _ k K₀ α) = _
      have hK : mapCompactHomeo eX_pt.symm K₀ = K₀pt := by
        apply Subtype.ext; ext ⟨v, ⟨⟩⟩; simp [mapCompactHomeo, K₀, K₀pt, eX_pt, eq_comm]
      rw [compactCohomologyPullHomeo_of, ← compactCohomologyOf_res (K₂ := K₀pt) (le_of_eq hK)]
      congr 1; exact Quotient.inductionOn' α fun a => congrArg (relCohomologyMk _ _ k) (Subtype.ext rfl)
    rw [hfac]; exact eC.symm.bijective.comp (h1.comp eR.bijective)
  let eU : ↥(Set.univ : Set X) ≃ₜ X := Homeomorph.Set.univ X
  have heU : ∀ x : ↥(Set.univ : Set X), x ∈ uCompl Set.univ K₀ ↔ eU x ∈ finNonzero d := fun _ => by simp [uCompl, K₀, finNonzero, eU]; rfl
  let eX : ∀ k, CompactCohomology (Set.univ : Set X) k ≃ₗ[ZMod 2] topRelCohomology X (finNonzero d) k := fun k =>
    (LinearEquiv.ofBijective (compactCohomologyOf (Set.univ : Set X) k K₀) (hOfX k)).symm.trans
      (topPairHomeomorphEquiv eU heU k).symm
  let eSwap : ↥((Set.univ : Set X) ×ˢ (Set.univ : Set Y)) ≃ₜ Y × X :=
    { toFun := fun p => (p.1.2, p.1.1), invFun := fun q => ⟨(q.2, q.1), ⟨trivial, trivial⟩⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := (continuous_snd.comp continuous_subtype_val).prodMk (continuous_fst.comp continuous_subtype_val),
      continuous_invFun := (continuous_snd.prodMk continuous_fst).subtype_mk _ }
  have heSwap : ∀ p : ↥((Set.univ : Set X) ×ˢ (Set.univ : Set Y)),
      p ∈ uCompl _ (compactProd (Y := Y) K₀) ↔ eSwap p ∈ Set.univ ×ˢ finNonzero d := fun _ => by
    simp [uCompl, compactProd, K₀, finNonzero, eSwap]
  let eXY : CompactCohomology ((Set.univ : Set X) ×ˢ (Set.univ : Set Y)) n ≃ₗ[ZMod 2]
      topRelCohomology (Y × X) (Set.univ ×ˢ finNonzero d) n :=
    (LinearEquiv.ofBijective (compactCohomologyOf _ n (compactProd (Y := Y) K₀)) (finReal_of_zero_bijective d Y n)).symm.trans
      (topPairHomeomorphEquiv eSwap heSwap n).symm
  by_cases hlt : n < d
  · have hDom : Subsingleton (KunnethCompactDomain (Set.univ : Set X) Y n) := ⟨fun f g => funext fun i => by
      have hsub := (eX i.val).toEquiv.subsingleton_congr.mpr (finReal_relCohomology_ne_subsingleton d i.val (by omega))
      have h0 : ∀ w : CompactCohomology (Set.univ : Set X) i.val ⊗[ZMod 2] topCohomology Y (n - i.val), w = 0 := fun w =>
        TensorProduct.induction_on w rfl (fun a b => by rw [hsub.elim a 0, TensorProduct.zero_tmul])
          (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
      rw [h0 (f i), h0 (g i)]⟩
    have hCod : Subsingleton (CompactCohomology ((Set.univ : Set X) ×ˢ (Set.univ : Set Y)) n) :=
      eXY.toEquiv.subsingleton_congr.mpr (trivialBundle_relCohomology_lt_subsingleton Y d n hlt)
    exact ⟨fun a b _ => hDom.elim a b, fun y => ⟨0, hCod.elim _ y⟩⟩
  · have hge : d ≤ n := Nat.le_of_not_lt hlt
    let dFin : Fin (n + 1) := ⟨d, by omega⟩
    let u₀ : CompactCohomology (Set.univ : Set X) d := (eX d).symm (finRealThomClass d)
    have hdom_eq : ∀ (x : KunnethCompactDomain (Set.univ : Set X) Y n) (i : Fin (n + 1)), i ≠ dFin → x i = 0 := fun x i hi => by
      have hne : i.val ≠ d := fun h => hi (Fin.ext h)
      have hsub := (eX i.val).toEquiv.subsingleton_congr.mpr (finReal_relCohomology_ne_subsingleton d i.val hne)
      exact TensorProduct.induction_on (x i) rfl (fun a b => by rw [hsub.elim a 0, TensorProduct.zero_tmul])
        (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
    let eOne : CompactCohomology (Set.univ : Set X) d ≃ₗ[ZMod 2] ZMod 2 := (eX d).trans (finRealThomEquivZMod2 d)
    have hu₀ : eOne u₀ = 1 := by
      have hne : eOne u₀ ≠ 0 := fun h0 => finRealThomClass_ne_zero d <|
        (eX d).symm.injective (eOne.injective (by rw [h0, map_zero, map_zero]))
      generalize hc : eOne u₀ = c at hne ⊢
      fin_cases c
      · exact (hne rfl).elim
      · rfl
    let eSlice : topCohomology Y (n - d) ≃ₗ[ZMod 2] CompactCohomology (Set.univ : Set X) d ⊗[ZMod 2] topCohomology Y (n - d) :=
      (TensorProduct.lid (ZMod 2) (topCohomology Y (n - d))).symm.trans
        (LinearEquiv.rTensor (topCohomology Y (n - d)) eOne.symm)
    let eDom : topCohomology Y (n - d) ≃ₗ[ZMod 2] KunnethCompactDomain (Set.univ : Set X) Y n :=
      LinearEquiv.ofLinearMap
        { toFun := fun β i => if h : i = dFin then h ▸ (u₀ ⊗ₜ[ZMod 2] β) else 0
          map_add' := fun β₁ β₂ => funext fun i => by
            by_cases h : i = dFin
            · subst h; simp [TensorProduct.tmul_add]
            · simp [dif_neg h]
          map_smul' := fun r β => funext fun i => by
            by_cases h : i = dFin
            · subst h; simp [TensorProduct.tmul_smul]
            · simp [dif_neg h] }
        { toFun := fun x => eSlice.symm (x dFin)
          map_add' := fun x y => map_add eSlice.symm (x dFin) (y dFin)
          map_smul' := fun r x => by
            change eSlice.symm (r • x dFin) = r • eSlice.symm (x dFin)
            exact map_smul eSlice.symm r (x dFin) }
        (LinearMap.ext fun x => funext fun i => by
          by_cases h : i = dFin
          · subst h; simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, dite_true, LinearMap.id_apply]
            have h1 : ∀ β, u₀ ⊗ₜ[ZMod 2] β = eSlice β := fun β => by
              change u₀ ⊗ₜ β = (eOne.symm 1) ⊗ₜ β
              have : eOne.symm 1 = u₀ := eOne.injective (by rw [LinearEquiv.apply_symm_apply, hu₀])
              rw [this]
            rw [h1, LinearEquiv.apply_symm_apply]
          · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h, LinearMap.id_apply]
            exact (hdom_eq x i h).symm)
        (LinearMap.ext fun β => by
          simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, dite_true, LinearMap.id_apply]
          have h1 : u₀ ⊗ₜ[ZMod 2] β = eSlice β := by
            change u₀ ⊗ₜ β = (eOne.symm 1) ⊗ₜ β
            have : eOne.symm 1 = u₀ := eOne.injective (by rw [LinearEquiv.apply_symm_apply, hu₀])
            rw [this]
          rw [h1, LinearEquiv.symm_apply_apply])
    let eCast : topRelCohomology (Y × X) (Set.univ ×ˢ finNonzero d) ((n - d) + d) ≃ₗ[ZMod 2]
        topRelCohomology (Y × X) (Set.univ ×ˢ finNonzero d) n :=
      relCohomologyCastEquiv (Nat.sub_add_cancel hge)
    have hcomp : (kunnethCompactMap (Set.univ : Set X) Y n ∘ eDom : topCohomology Y (n - d) → _) =
        eXY.symm ∘ eCast ∘ trivialBundleThomIso Y d (n - d) := funext fun β => by
      have hkm : kunnethCompactMap (Set.univ : Set X) Y n (eDom β) =
          compactCohomologyCast (Nat.add_sub_of_le hge) (compactCrossProd (Set.univ : Set X) Y u₀ β) := by
        change ∑ i : Fin (n + 1), compactCohomologyCast _ (TensorProduct.lift (compactCrossProd _ Y) (eDom β i)) = _
        rw [Finset.sum_eq_single dFin (fun i _ hi => by
              have : eDom β i = 0 := dif_neg hi
              rw [this, map_zero, map_zero]) (fun h => (h (Finset.mem_univ _)).elim)]
        have hed : eDom β dFin = u₀ ⊗ₜ[ZMod 2] β := dif_pos rfl
        rw [hed, TensorProduct.lift.tmul]
      have hu0_def : u₀ = compactCohomologyOf (Set.univ : Set X) d K₀ (topPairHomeomorphEquiv eU heU d (finRealThomClass d)) := rfl
      have hcast_of : ∀ {k l : ℕ} (hk : k = l) (z : topRelCohomology _ (uCompl _ (compactProd (Y := Y) K₀)) k),
          compactCohomologyCast hk (compactCohomologyOf _ k (compactProd (Y := Y) K₀) z) =
            compactCohomologyOf _ l (compactProd (Y := Y) K₀) (relCohomologyCast _ _ hk z) := by
        rintro _ _ rfl _; rfl
      have hcast_pair : ∀ {k l : ℕ} (hk : k = l) (z : topRelCohomology (Y × X) (Set.univ ×ˢ finNonzero d) k),
          topPairHomeomorphEquiv eSwap heSwap l (relCohomologyCast _ _ hk z) =
            relCohomologyCast _ _ hk (topPairHomeomorphEquiv eSwap heSwap k z) := by rintro _ _ rfl _; rfl
      have hct : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c)
          (z : topRelCohomology _ (uCompl _ (compactProd (Y := Y) K₀)) a),
          relCohomologyCast _ _ h2 (relCohomologyCast _ _ h1 z) = relCohomologyCast _ _ (h1.trans h2) z := by
        rintro _ _ _ rfl rfl _; rfl
      dsimp only [Function.comp_apply]
      rw [hkm, hu0_def, compactCrossProd_of, hcast_of]
      change compactCohomologyOf _ n (compactProd (Y := Y) K₀) _ =
        compactCohomologyOf _ n (compactProd (Y := Y) K₀) (topPairHomeomorphEquiv eSwap heSwap n (eCast (trivialBundleThomIso Y d (n - d) β)))
      congr 1
      dsimp only [relCrossProdRight, LinearMap.coe_mk, AddHom.coe_mk, eCast, relCohomologyCastEquiv, LinearEquiv.coe_mk]
      rw [hct, hcast_pair, trivialBundleThomIso_apply]
      congr 1
      exact Quotient.inductionOn₂' β (finRealThomClass d) fun γ δ =>
        congrArg (relCohomologyMk _ _ (n - d + d)) (Subtype.ext rfl)
    have h2 : Function.Bijective (kunnethCompactMap (Set.univ : Set X) Y n ∘ eDom) := by
      rw [hcomp]; exact eXY.symm.bijective.comp (eCast.bijective.comp (trivialBundleThomIso Y d (n - d)).bijective)
    have hfac : (kunnethCompactMap (Set.univ : Set X) Y n : _ → _) =
        (kunnethCompactMap (Set.univ : Set X) Y n ∘ eDom) ∘ eDom.symm := funext fun x => by
      change _ = kunnethCompactMap (Set.univ : Set X) Y n (eDom (eDom.symm x))
      rw [eDom.apply_symm_apply]
    rw [hfac]; exact h2.comp eDom.symm.bijective

end BaseCase

end

end SymmetryPhysics.Topology.GeometricBordism.Kunneth
