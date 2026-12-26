/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SingSpectrumBridge
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomSpaceCohomology
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodRelativeCoboundary

/-!
# Reduced-to-Relative Cohomology Bridge and Pointed Collars

Establishes the topological bridge between reduced simplicial cohomology and relative topological
cohomology together with well-pointed collar excision infrastructure:

1. **Basepoint simplices (`topPt`, `topSSetObjEquiv_constSimplex`, `topSSetMap_topPt`):**
   basepoint `0`-simplices of `topSSet X` matching `(singSpectrum E).base n`.
2. **Reduced-to-relative comparison (`reducedCohomologyEquivTopRel`):** cochain-level linear
   equivalence `ReducedCohomology (topSSet X) (topPt x₀) m ≃ₗ topRelCohomology X {x₀} m`
   compatible with pullback maps, degree casts, `reducedToAbs`/`relToAbs`, and Steenrod squares.
3. **Pointed collars (`PointedCollar`, `pairDeform_relCoh_bijective`,
   `relCoh_bijective_of_excision_collar`):** well-pointedness data `(U, Z, H)` and
   excision-collar bijectivity for relative mod-2 cohomology.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Set Function Filter Topology Metric
open scoped BigOperators unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
  SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
  SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
  SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
  SymmetryPhysics.Topology.GeometricBordism.ReducedSSetCohomology
  SymmetryPhysics.Topology.GeometricBordism.Thom
  SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
  SymmetryPhysics.Topology.GeometricBordism.KanLoop
  SymmetryPhysics.Topology.GeometricBordism.SingSpectrum
  SymmetryPhysics.Topology.GeometricBordism.StableHomotopy

namespace SymmetryPhysics.Topology.GeometricBordism.ConeSuspCohomology

/-- Basepoint `0`-simplex of `topSSet X`, definitionally equal to `(singSpectrum E).base n`. -/
abbrev topPt {X : Type} [TopologicalSpace X] (x₀ : X) : (topSSet X) _⦋0⦌ :=
  (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm x₀

lemma topSSetObjEquiv_constSimplex {X : Type} [TopologicalSpace X] (x₀ : X) (m : ℕ)
    (t : stdSimplex ℝ (Fin (m + 1))) :
    ((TopCat.of X).toSSetObjEquiv (op ⦋m⦌) (constSimplex (topSSet X) (topPt x₀) ⦋m⦌)) t = x₀ := by
  change ((TopCat.of X).toSSetObjEquiv (op ⦋m⦌) ((topSSet X).map (toZero ⦋m⦌).op (topPt x₀))) t = x₀
  rw [TopCat.toSSetObjEquiv_naturality_apply,
    show stdSimplex.map (⇑(ConcreteCategory.hom (toZero ⦋m⦌))) t = default from Subsingleton.elim _ _]
  exact (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).apply_symm_apply x₀

lemma topSSetMap_topPt {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀) :
    (topSSetMap f).app (op ⦋0⦌) (topPt x₀) = topPt y₀ := by
  apply (TopCat.toSSetObj₀Equiv (X := TopCat.of Y)).injective; rw [Equiv.apply_symm_apply]
  change f ((TopCat.toSSetObj₀Equiv (X := TopCat.of X)) (topPt x₀)) = y₀
  rw [Equiv.apply_symm_apply, hf]

/-! ### 1. Cochain-Level Identification `ReducedCohomology ≃ₗ topRelCohomology _ {x₀}` -/

section ReducedToRelative

lemma mem_subspaceSubcomplex_singleton_iff {X : Type} [TopologicalSpace X] (x₀ : X) (m : ℕ)
    (sim : (topSSet X) _⦋m⦌) :
    sim ∈ (subspaceSubcomplex X ({x₀} : Set X)).obj (op ⦋m⦌) ↔
      sim = constSimplex (topSSet X) (topPt x₀) ⦋m⦌ :=
  ⟨fun hsim => ((TopCat.of X).toSSetObjEquiv (op ⦋m⦌)).injective
      (ContinuousMap.ext fun t => (Set.mem_singleton_iff.mp (hsim ⟨t, rfl⟩)).trans
        (topSSetObjEquiv_constSimplex x₀ m t).symm),
   fun h _ ⟨t, ht⟩ => ht ▸ (h ▸ Set.mem_singleton_iff.mpr (topSSetObjEquiv_constSimplex x₀ m t))⟩

private lemma reducedCochain_iff_relCochain {X : Type} [TopologicalSpace X] (x₀ : X) (m : ℕ)
    (α : (topSSet X) _⦋m⦌ → ZMod 2) :
    α ∈ ReducedCochain (topSSet X) (topPt x₀) m ↔
      α ∈ relCochains (topSSet X) (subspaceSubcomplex X ({x₀} : Set X)) m := by
  rw [relCochains_mem_iff]
  exact ⟨fun h sim hsim => by rw [(mem_subspaceSubcomplex_singleton_iff x₀ m sim).mp hsim]; exact h,
    fun h => h _ ((mem_subspaceSubcomplex_singleton_iff x₀ m _).mpr rfl)⟩

/-- Cochain-level linear equivalence `H̃^m(topSSet X, topPt x₀; 𝔽₂) ≃ₗ H^m(X, {x₀}; 𝔽₂)`. -/
def reducedCohomologyEquivTopRel (X : Type) [TopologicalSpace X] (x₀ : X) (m : ℕ) :
    ReducedCohomology (topSSet X) (topPt x₀) m ≃ₗ[ZMod 2] topRelCohomology X ({x₀} : Set X) m :=
  let toZ : ReducedCocycle (topSSet X) (topPt x₀) m →ₗ[ZMod 2]
      relCocycles (topSSet X) (subspaceSubcomplex X ({x₀} : Set X)) m :=
    ⟨⟨fun α => ⟨α.1, (reducedCochain_iff_relCochain x₀ m α.1).mp α.2.1, α.2.2⟩, fun _ _ => rfl⟩,
      fun _ _ => rfl⟩
  let invZ : relCocycles (topSSet X) (subspaceSubcomplex X ({x₀} : Set X)) m →ₗ[ZMod 2]
      ReducedCocycle (topSSet X) (topPt x₀) m :=
    ⟨⟨fun α => ⟨α.1, (reducedCochain_iff_relCochain x₀ m α.1).mpr α.2.1, α.2.2⟩, fun _ _ => rfl⟩,
      fun _ _ => rfl⟩
  let toH : ReducedCohomology (topSSet X) (topPt x₀) m →ₗ[ZMod 2] topRelCohomology X {x₀} m :=
    Submodule.liftQ _ ((Mod2CapProduct.relCohomologyMk _ _ m).comp toZ) fun α hα => by
      rw [LinearMap.mem_ker]; cases m with
      | zero => rw [ReducedCoboundaryInCocycle, Submodule.mem_bot] at hα; rw [hα, map_zero]
      | succ k =>
        rw [ReducedCoboundaryInCocycle, LinearMap.mem_range] at hα; rcases hα with ⟨β, hβ⟩
        change Mod2CapProduct.relCohomologyMk _ _ (k + 1) _ = 0
        rw [Mod2CapProduct.relCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          relCoboundaries, LinearMap.mem_range]
        exact ⟨⟨β.1, (reducedCochain_iff_relCochain x₀ k β.1).mp β.2⟩,
          Subtype.ext (funext fun sim => congrFun (congrArg Subtype.val hβ) sim)⟩
  let invH : topRelCohomology X {x₀} m →ₗ[ZMod 2] ReducedCohomology (topSSet X) (topPt x₀) m :=
    Submodule.liftQ _ ((reducedCohomologyMk _ _ m).comp invZ) fun α hα => by
      rw [LinearMap.mem_ker]; cases m with
      | zero => rw [relCoboundaries, Submodule.mem_bot] at hα; rw [hα, map_zero]
      | succ k =>
        rw [relCoboundaries, LinearMap.mem_range] at hα; rcases hα with ⟨β, hβ⟩
        change reducedCohomologyMk _ _ (k + 1) _ = 0
        rw [reducedCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          ReducedCoboundaryInCocycle, LinearMap.mem_range]
        exact ⟨⟨β.1, (reducedCochain_iff_relCochain x₀ k β.1).mpr β.2⟩,
          Subtype.ext (funext fun sim => congrFun (congrArg Subtype.val hβ) sim)⟩
  LinearEquiv.ofLinearMap toH invH
    (LinearMap.ext fun z => Quotient.inductionOn' z fun _ => rfl)
    (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun _ => rfl)

lemma reducedCohomologyEquivTopRel_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀) (m : ℕ)
    (z : ReducedCohomology (topSSet Y) (topPt y₀) m) :
    reducedCohomologyEquivTopRel X x₀ m
        (reducedCohomologyMap (topSSetMap f) (topSSetMap_topPt f hf) m z) =
      topRelCohomologyMap f (fun _ hx => by rw [Set.mem_singleton_iff.mp hx, hf]; rfl) m
        (reducedCohomologyEquivTopRel Y y₀ m z) :=
  Submodule.Quotient.induction_on _ z fun _ => rfl

lemma reducedCohomologyEquivTopRel_cast {X : Type} [TopologicalSpace X] (x₀ : X) {m₁ m₂ : ℕ}
    (h : m₁ = m₂) (z : ReducedCohomology (topSSet X) (topPt x₀) m₁) :
    reducedCohomologyEquivTopRel X x₀ m₂
        (gradCast (M := ReducedCohomology (topSSet X) (topPt x₀)) h z) =
      relCohomologyCast (topSSet X) (subspaceSubcomplex X {x₀}) h
        (reducedCohomologyEquivTopRel X x₀ m₁ z) := by subst h; rfl

lemma relToAbs_reducedCohomologyEquivTopRel {X : Type} [TopologicalSpace X] (x₀ : X) (m : ℕ)
    (z : ReducedCohomology (topSSet X) (topPt x₀) m) :
    relToAbs (topSSet X) (subspaceSubcomplex X {x₀}) m (reducedCohomologyEquivTopRel X x₀ m z) =
      (ssetCohomologyEquiv (topSSet X) m).symm (reducedToAbs (topSSet X) (topPt x₀) m z) :=
  Submodule.Quotient.induction_on _ z fun _ => rfl

lemma reducedCohomologyEquivTopRel_sq {X : Type} [TopologicalSpace X] (x₀ : X) (m k : ℕ)
    (z : ReducedCohomology (topSSet X) (topPt x₀) m) :
    reducedCohomologyEquivTopRel X x₀ (m + k) (reducedSq (topSSet X) (topPt x₀) m k z) =
      relSq (topSSet X) (subspaceSubcomplex X {x₀}) m k (reducedCohomologyEquivTopRel X x₀ m z) := by
  have hinj : Function.Injective (relToAbs (topSSet X) (subspaceSubcomplex X {x₀}) (m + k)) := fun a b hab => by
    apply (reducedCohomologyEquivTopRel X x₀ (m + k)).symm.injective
    apply reducedToAbs_injective (topSSet X) (topPt x₀) (m + k)
    apply (ssetCohomologyEquiv (topSSet X) (m + k)).symm.injective
    rw [← relToAbs_reducedCohomologyEquivTopRel, ← relToAbs_reducedCohomologyEquivTopRel,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hab]
  apply hinj; rw [relToAbs_reducedCohomologyEquivTopRel, reducedToAbs_reducedSq]
  have hrel : relToAbs (topSSet X) (subspaceSubcomplex X {x₀}) (m + k)
      (relSq (topSSet X) (subspaceSubcomplex X {x₀}) m k (reducedCohomologyEquivTopRel X x₀ m z)) =
      ssetSq (topSSet X) m k (relToAbs (topSSet X) (subspaceSubcomplex X {x₀}) m
        (reducedCohomologyEquivTopRel X x₀ m z)) := by
    refine Submodule.Quotient.induction_on _ z fun α => ?_
    let αR : relCocycles (topSSet X) (subspaceSubcomplex X {x₀}) m :=
      ⟨α.1, (reducedCochain_iff_relCochain x₀ m α.1).mp α.2.1, α.2.2⟩
    change relToAbs _ _ (m + k) (relSq _ _ m k (Mod2CapProduct.relCohomologyMk _ _ m αR)) = _
    by_cases hkm : k ≤ m
    · rw [relSq_mk_of_le _ _ hkm]; exact (ssetSq_mk_of_le (topSSet X) hkm ⟨α.1, α.2.2⟩).symm
    · rw [relSq_of_gt (topSSet X) _ (Nat.lt_of_not_ge hkm), map_zero]
      exact (ssetSq_of_gt (topSSet X) (Nat.lt_of_not_ge hkm) _).symm
  rw [hrel, relToAbs_reducedCohomologyEquivTopRel]
  simp only [ssetSq, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

end ReducedToRelative

/-! ### 2. Pointed Collars and Excision-Collar Bijectivity -/

section PointedCollars

/-- A well-pointed collar at `y₀ ∈ Y`: open `U ⊇ Z ∋ y₀` (`Z` closed) and global homotopy `H`
fixing `y₀`, preserving `U`, and collapsing `U` to `y₀` at `1`. -/
structure PointedCollar (Y : Type) [TopologicalSpace Y] (y₀ : Y) where
  U : Set Y
  Z : Set Y
  H : C(I × Y, Y)
  isOpen_U : IsOpen U
  isClosed_Z : IsClosed Z
  base_mem_Z : y₀ ∈ Z
  Z_sub_U : Z ⊆ U
  H_zero : ∀ y, H (0, y) = y
  H_base : ∀ u, H (u, y₀) = y₀
  H_maps_U : ∀ u y, y ∈ U → H (u, y) ∈ U
  H_one_U : ∀ y, y ∈ U → H (1, y) = y₀

lemma pairDeform_relCoh_bijective {X : Type} [TopologicalSpace X] {B A : Set X}
    (hBA : B ⊆ A) (H : C(I × X, X)) (h0 : ∀ x, H (0, x) = x)
    (hA : ∀ u x, x ∈ A → H (u, x) ∈ A) (hB : ∀ u x, x ∈ B → H (u, x) ∈ B)
    (h1A : ∀ x, x ∈ A → H (1, x) ∈ B) (m : ℕ) :
    Function.Bijective (topRelCohomologyMap (ContinuousMap.id X) hBA m) := by
  let f : C(X, X) := ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let H1 : PairHomotopy (⟨ContinuousMap.id X, fun _ h => h⟩ : PairMap X A X A)
      ⟨f, fun x hx => hBA (h1A x hx)⟩ := ⟨⟨H, h0, fun _ => rfl⟩, hA⟩
  let H2 : PairHomotopy (⟨ContinuousMap.id X, fun _ h => h⟩ : PairMap X B X B)
      ⟨f, fun x hx => hB 1 x hx⟩ := ⟨⟨H, h0, fun _ => rfl⟩, hB⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨topRelCohomologyMap f h1A m, fun z => ?_, fun z => ?_⟩
  · rw [topRelCohomologyMap_comp_eq_t (f := f) (g := ContinuousMap.id X) (h := f) (hf := h1A)
        (hg := hBA) (hh := fun x hx => hBA (h1A x hx)) (fun _ => rfl) m z,
      ← LinearMap.congr_fun (topRelCohomologyMap_eq_of_pairHomotopy H1 m) z]
    exact Quotient.inductionOn' z fun _ => rfl
  · rw [topRelCohomologyMap_comp_eq_t (f := ContinuousMap.id X) (g := f) (h := f) (hf := hBA)
        (hg := h1A) (hh := fun x hx => hB 1 x hx) (fun _ => rfl) m z,
      ← LinearMap.congr_fun (topRelCohomologyMap_eq_of_pairHomotopy H2 m) z]
    exact Quotient.inductionOn' z fun _ => rfl

lemma relCoh_bijective_of_excision_collar {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A UX ZX : Set X} {B UY ZY : Set Y} (q : C(X, Y))
    (hqAB : Set.MapsTo q A B) (hqU : Set.MapsTo q UX UY)
    (hAU : A ⊆ UX) (hBU : B ⊆ UY) (hZX : closure ZX ⊆ interior UX) (hZY : closure ZY ⊆ interior UY)
    (hinclX : Function.Bijective (topRelCohomologyMap (ContinuousMap.id X) hAU m))
    (hinclY : Function.Bijective (topRelCohomologyMap (ContinuousMap.id Y) hBU m))
    (eExc : ↥(ZXᶜ : Set X) ≃ₜ ↥(ZYᶜ : Set Y)) (heVal : ∀ p, (eExc p).1 = q p.1)
    (heU : ∀ p : ↥(ZXᶜ : Set X), p ∈ Subtype.val ⁻¹' UX ↔ eExc p ∈ Subtype.val ⁻¹' UY) :
    Function.Bijective (topRelCohomologyMap q hqAB m) := by
  have hqU_bij : Function.Bijective (topRelCohomologyMap q hqU m) := by
    have hcomp : (topRelCohomologyMap q hqU m : _ → _) =
        (topRelCohomology_excision hZX m).symm ∘ topPairHomeomorphEquiv eExc heU m ∘
          topRelCohomology_excision hZY m :=
      funext fun z => (topRelCohomology_excision hZX m).injective <| by
        simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
        exact (topRelCohomologyMap_comp_eq_t (f := ⟨Subtype.val, continuous_subtype_val⟩) (g := q)
          (h := q.comp ⟨Subtype.val, continuous_subtype_val⟩) (hf := fun _ h => h) (hg := hqU)
          (hh := fun _ h => hqU h) (fun _ => rfl) m z).trans
          (topRelCohomologyMap_comp_eq_t (f := ⟨eExc, eExc.continuous⟩)
            (g := ⟨Subtype.val, continuous_subtype_val⟩)
            (h := q.comp ⟨Subtype.val, continuous_subtype_val⟩) (hf := fun p hp => (heU p).mp hp)
            (hg := fun _ h => h) (hh := fun _ h => hqU h) (fun p => heVal p) m z).symm
    rw [hcomp]
    exact (topRelCohomology_excision hZX m).symm.bijective.comp
      ((topPairHomeomorphEquiv eExc heU m).bijective.comp (topRelCohomology_excision hZY m).bijective)
  let eY := LinearEquiv.ofBijective (topRelCohomologyMap (ContinuousMap.id Y) hBU m) hinclY
  have hcomp : (topRelCohomologyMap q hqAB m : _ → _) =
      topRelCohomologyMap (ContinuousMap.id X) hAU m ∘ topRelCohomologyMap q hqU m ∘ eY.symm :=
    funext fun z => by
      simpa [eY] using (topRelCohomologyMap_comp_eq_t (f := q) (g := ContinuousMap.id Y) (h := q)
        (hf := hqAB) (hg := hBU) (hh := fun _ h => hBU (hqAB h)) (fun _ => rfl) m (eY.symm z)).trans
        (topRelCohomologyMap_comp_eq_t (f := ContinuousMap.id X) (g := q) (h := q)
          (hf := hAU) (hg := hqU) (hh := fun _ h => hBU (hqAB h)) (fun _ => rfl) m (eY.symm z)).symm
  rw [hcomp]; exact hinclX.comp (hqU_bij.comp eY.symm.bijective)

def collarDeform (u s : I) : I :=
  ⟨(1 - u.1) * s.1 + u.1 * max 0 (min 1 (4 * s.1 - 2)),
    by have : 0 ≤ max (0 : ℝ) (min 1 (4 * s.1 - 2)) := le_max_left _ _; nlinarith [u.2.1, u.2.2, s.2.1],
    by have : max (0 : ℝ) (min 1 (4 * s.1 - 2)) ≤ 1 := max_le zero_le_one (min_le_left _ _); nlinarith [u.2.1, u.2.2, s.2.2]⟩
lemma collarDeform_cont : Continuous (fun p : I × I => collarDeform p.1 p.2) :=
  Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.max (continuous_const.min ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))))) _
lemma collarDeform_zero (s : I) : collarDeform 0 s = s := Subtype.ext (by simp [collarDeform])
lemma collarDeform_at0 (u : I) : collarDeform u 0 = 0 := Subtype.ext (by
  change (1 - u.1) * 0 + u.1 * max 0 (min 1 (4 * 0 - 2)) = 0; rw [max_eq_left (le_trans (min_le_right _ _) (by norm_num))]; ring)
lemma collarDeform_at1 (u : I) : collarDeform u 1 = 1 := Subtype.ext (by
  change (1 - u.1) * 1 + u.1 * max 0 (min 1 (4 * 1 - 2)) = 1; rw [show max (0 : ℝ) (min 1 (4 * 1 - 2)) = 1 by norm_num]; ring)
lemma collarDeform_lt_half (u s : I) (hs : s.1 < 1 / 2) : (collarDeform u s).1 < 1 / 2 := by
  change (1 - u.1) * s.1 + u.1 * max 0 (min 1 (4 * s.1 - 2)) < 1 / 2
  rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]; nlinarith [u.2.1, u.2.2, s.2.1]
lemma collarDeform_gt_34 (u s : I) (hs : 3 / 4 < s.1) : 3 / 4 < (collarDeform u s).1 := by
  change 3 / 4 < (1 - u.1) * s.1 + u.1 * max 0 (min 1 (4 * s.1 - 2))
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]; nlinarith [u.2.1, u.2.2, s.2.2]
lemma collarDeform_one_lt_half (s : I) (hs : s.1 < 1 / 2) : collarDeform 1 s = 0 := Subtype.ext <| by
  change (1 - 1) * s.1 + 1 * max 0 (min 1 (4 * s.1 - 2)) = 0; rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]; ring
lemma collarDeform_one_gt_34 (s : I) (hs : 3 / 4 < s.1) : collarDeform 1 s = 1 := Subtype.ext <| by
  change (1 - 1) * s.1 + 1 * max 0 (min 1 (4 * s.1 - 2)) = 1; rw [min_eq_left (by linarith), max_eq_right zero_le_one]; ring

/-- A `PointedCollar` on `(Y, y₀)` yields a `PointedCollar` on `ReducedSuspension Y y₀`. -/
def suspPointedCollar {Y : Type} [TopologicalSpace Y] {y₀ : Y} (c : PointedCollar Y y₀) :
    PointedCollar (ReducedSuspension Y y₀) (suspBasepoint y₀) := by
  let hRaw : (Y × I) × I → ReducedSuspension Y y₀ := fun q => suspMk y₀ (c.H (q.2, q.1.1)) (collarDeform q.2 q.1.2)
  have hRaw_cont : Continuous hRaw := (continuous_quotient_mk' (s := suspSetoid Y y₀)).comp <|
    (c.H.continuous.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).prodMk
      (collarDeform_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  let hSwap : ReducedSuspension Y y₀ × I → ReducedSuspension Y y₀ := fun xu =>
    Quotient.liftOn xu.1 (fun p => hRaw (p, xu.2)) fun p q h => h.elim (congrArg (fun r => hRaw (r, xu.2))) fun ⟨hp, hq⟩ => by
      have hbd : ∀ r : Y × I, isSuspBoundary y₀ r → hRaw (r, xu.2) = suspBasepoint y₀ := fun r hr =>
        suspMk_eq_basepoint (x₀ := y₀) (hr.imp (fun h1 => by rw [h1, c.H_base])
          (fun h2 => h2.imp (fun a => by rw [a, collarDeform_at0]) (fun b => by rw [b, collarDeform_at1])))
      rw [hbd p hp, hbd q hq]
  have hSwap_cont : Continuous hSwap := (isQuotientMap_quotient_mk' (s := suspSetoid Y y₀)).continuous_lift_prod_left hRaw_cont
  let US : Set (ReducedSuspension Y y₀) := Set.ofPred fun x => ∀ y s, suspMk y₀ y s = x → y ∈ c.U ∨ s.1 < 1 / 2 ∨ 3 / 4 < s.1
  let ZS : Set (ReducedSuspension Y y₀) := Set.ofPred fun x => ∀ y s, suspMk y₀ y s = x → y ∈ c.Z ∨ s.1 ≤ 1 / 4 ∨ 7 / 8 ≤ s.1
  have hbdU : ∀ {y : Y} {s : I}, isSuspBoundary y₀ (y, s) → y ∈ c.U ∨ s.1 < 1 / 2 ∨ 3 / 4 < s.1 := fun h => by
    rcases h with rfl | rfl | rfl; exact Or.inl (c.Z_sub_U c.base_mem_Z); exact Or.inr (Or.inl (by norm_num)); exact Or.inr (Or.inr (by norm_num))
  have hbdZ : ∀ {y : Y} {s : I}, isSuspBoundary y₀ (y, s) → y ∈ c.Z ∨ s.1 ≤ 1 / 4 ∨ 7 / 8 ≤ s.1 := fun h => by
    rcases h with rfl | rfl | rfl; exact Or.inl c.base_mem_Z; exact Or.inr (Or.inl (by norm_num)); exact Or.inr (Or.inr (by norm_num))
  refine ⟨US, ZS, ⟨fun ux => hSwap (ux.2, ux.1), hSwap_cont.comp continuous_swap⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change IsOpen (Quotient.mk (suspSetoid Y y₀) ⁻¹' US)
    rw [show Quotient.mk (suspSetoid Y y₀) ⁻¹' US = (Prod.fst ⁻¹' c.U) ∪ Set.ofPred (fun p : Y × I => p.2.1 < (1 / 2 : ℝ)) ∪ Set.ofPred (fun p : Y × I => (3 / 4 : ℝ) < p.2.1) from
      Set.ext fun ⟨y, s⟩ => ⟨fun h => by rcases h y s rfl with h1 | h2 | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3,
        fun h y' s' h' => (Quotient.exact h').elim (fun heq => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3))
          fun ⟨h1, _⟩ => hbdU h1⟩]
    exact ((c.isOpen_U.preimage continuous_fst).union (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)).union
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
  · rw [← isOpen_compl_iff]
    change IsOpen (Quotient.mk (suspSetoid Y y₀) ⁻¹' (ZSᶜ : Set (ReducedSuspension Y y₀)))
    have hpre : Quotient.mk (suspSetoid Y y₀) ⁻¹' (ZSᶜ : Set (ReducedSuspension Y y₀)) =
        (Quotient.mk (suspSetoid Y y₀) ⁻¹' ZS)ᶜ := rfl
    rw [hpre, isOpen_compl_iff]
    rw [show Quotient.mk (suspSetoid Y y₀) ⁻¹' ZS = (Prod.fst ⁻¹' c.Z) ∪ Set.ofPred (fun p : Y × I => p.2.1 ≤ (1 / 4 : ℝ)) ∪ Set.ofPred (fun p : Y × I => (7 / 8 : ℝ) ≤ p.2.1) from
      Set.ext fun ⟨y, s⟩ => ⟨fun h => by rcases h y s rfl with h1 | h2 | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3,
        fun h y' s' h' => (Quotient.exact h').elim (fun heq => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3))
          fun ⟨h1, _⟩ => hbdZ h1⟩]
    exact ((c.isClosed_Z.preimage continuous_fst).union (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)).union
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))
  · exact fun y s h => (Quotient.exact h).elim (fun heq => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Or.inl c.base_mem_Z) fun ⟨h1, _⟩ => hbdZ h1
  · exact fun x hx y s h => (hx y s h).imp (fun h1 => c.Z_sub_U h1) (fun h2 => h2.imp (fun a => by linarith) (fun b => by linarith))
  · exact fun x => Quotient.inductionOn x fun ⟨y, s⟩ => by change suspMk y₀ (c.H (0, y)) (collarDeform 0 s) = suspMk y₀ y s; rw [c.H_zero, collarDeform_zero]
  · exact fun u => suspMk_eq_basepoint (x₀ := y₀) (Or.inl (c.H_base u))
  · intro u x; refine Quotient.inductionOn x fun p ha y' s' h' => ?_
    obtain ⟨y, s⟩ := p
    exact (Quotient.exact h').elim (fun heq => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact (ha y s rfl).imp (c.H_maps_U u y) (fun h => h.imp (collarDeform_lt_half u s) (collarDeform_gt_34 u s))) fun ⟨h1, _⟩ => hbdU h1
  · intro x; refine Quotient.inductionOn x fun p ha => ?_
    obtain ⟨y, s⟩ := p
    change suspMk y₀ (c.H (1, y)) (collarDeform 1 s) = suspBasepoint y₀
    exact suspMk_eq_basepoint (x₀ := y₀) ((ha y s rfl).imp (c.H_one_U y) (fun h => h.imp (collarDeform_one_lt_half s) (collarDeform_one_gt_34 s)))

/-- Collapsing a closed subset `A` of a compact Hausdorff space `Z` yields a `T2Space`. -/
lemma t2Space_of_collapseClosed {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {A : Set Z} (hA : IsClosed A) {s : Setoid Z}
    (hs : ∀ x y, s.r x y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) :
    T2Space (Quotient s) := by
  have hsat : ∀ U : Set Z, IsOpen U → (A ⊆ U ∨ Disjoint A U) → IsOpen (Quotient.mk s '' U) := fun U hU hAU => by
    change IsOpen (Quotient.mk s ⁻¹' (Quotient.mk s '' U))
    rw [show Quotient.mk s ⁻¹' (Quotient.mk s '' U) = U from Set.ext fun z =>
      ⟨fun ⟨w, hw, hwz⟩ => ((hs w z).mp (Quotient.exact hwz)).elim (fun h => h ▸ hw)
        fun ⟨hwA, hzA⟩ => hAU.elim (fun hsub => hsub hzA) fun hdisj => False.elim (Set.disjoint_left.mp hdisj hwA hw),
       fun hz => ⟨z, hz, rfl⟩⟩]; exact hU
  refine ⟨fun q₁ q₂ hne => Quotient.inductionOn₂ q₁ q₂ (fun x y hne => ?_) hne⟩
  by_cases hx : x ∈ A
  · have hy : y ∉ A := fun hy => hne (Quotient.sound ((hs x y).mpr (Or.inr ⟨hx, hy⟩)))
    obtain ⟨U, V, hU, hV, hAU, hyV, hUV⟩ := normal_separation hA isClosed_singleton (Set.disjoint_singleton_right.mpr hy)
    refine ⟨Quotient.mk s '' U, Quotient.mk s '' V, hsat U hU (Or.inl hAU),
      hsat V hV (Or.inr (Set.disjoint_of_subset_left hAU hUV)), ⟨x, hAU hx, rfl⟩, ⟨y, hyV rfl, rfl⟩, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rcases (hs a b).mp (Quotient.exact hab.symm) with rfl | ⟨_, hbA⟩
    · exact Set.disjoint_left.mp hUV ha hb
    · exact Set.disjoint_left.mp hUV (hAU hbA) hb
  · by_cases hy : y ∈ A
    · obtain ⟨U, V, hU, hV, hxU, hAV, hUV⟩ := normal_separation isClosed_singleton hA (Set.disjoint_singleton_left.mpr hx)
      refine ⟨Quotient.mk s '' U, Quotient.mk s '' V, hsat U hU (Or.inr (Set.disjoint_of_subset_right hAV hUV).symm),
        hsat V hV (Or.inl hAV), ⟨x, hxU rfl, rfl⟩, ⟨y, hAV hy, rfl⟩, ?_⟩
      rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      rcases (hs a b).mp (Quotient.exact hab.symm) with rfl | ⟨haA, _⟩
      · exact Set.disjoint_left.mp hUV ha hb
      · exact Set.disjoint_left.mp hUV ha (hAV haA)
    · have hxy : x ≠ y := fun h => hne (congrArg _ h)
      obtain ⟨U, V, hU, hV, hxU, hAyV, hUV⟩ := normal_separation isClosed_singleton (hA.union isClosed_singleton)
        (Set.disjoint_singleton_left.mpr fun h => h.elim hx fun hxy' => hxy (Set.mem_singleton_iff.mp hxy'))
      obtain ⟨W, T, hW, hT, hyW, hAT, hWT⟩ := normal_separation isClosed_singleton hA (Set.disjoint_singleton_left.mpr hy)
      refine ⟨Quotient.mk s '' U, Quotient.mk s '' (V ∩ W),
        hsat U hU (Or.inr (Set.disjoint_of_subset_right (Set.subset_union_left.trans hAyV) hUV).symm),
        hsat (V ∩ W) (hV.inter hW) (Or.inr (Set.disjoint_of_subset_right Set.inter_subset_right
          (Set.disjoint_of_subset_left hAT hWT.symm))),
        ⟨x, hxU rfl, rfl⟩, ⟨y, ⟨hAyV (Or.inr rfl), hyW rfl⟩, rfl⟩, ?_⟩
      rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, ⟨hbV, _⟩, hab⟩
      rcases (hs a b).mp (Quotient.exact hab.symm) with rfl | ⟨haA, _⟩
      · exact Set.disjoint_left.mp hUV ha hbV
      · exact Set.disjoint_left.mp hUV ha (hAyV (Or.inl haA))

end PointedCollars

end SymmetryPhysics.Topology.GeometricBordism.ConeSuspCohomology
