/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.LefschetzDualityCap

/-!
# Concrete Non-Vacuous Sanity Checks for Mod-2 Poincaré and Lefschetz Duality

This module provides concrete, unconditional, non-vacuous witnesses exercising
`CompactCohomology`, `PoincareDualityCap`, and `LefschetzDualityCap`:

1. **Closed `0`-manifold `PUnit`:** explicit `Mod2OrientationSystem PUnit 0`
   (`punitOrientationSystem`), unconditional `punit_dualityMap_univ_bijective`, and non-vanishing
   Poincaré duality pairing `⟨1 ⌣ 1, [PUnit]⟩ = 1 ≠ 0` (`punit_poincare_duality_sanity`).
2. **Collared `1`-manifold `([0, 1], {0, 1})`:** explicit `TopologicalBoundaryCollar`
   (`intervalBoundaryCollar` using `Bool × [0, 1) ≃ₜ [0, 1/3) ∪ (2/3, 1]`) and unconditional
   interior homology equivalence `H_m((0, 1); 𝔽₂) ≃ₗ[𝔽₂] H_m([0, 1]; 𝔽₂)`
   (`interval_collar_homology_sanity`).
3. **Empty-boundary Lefschetz duality on `(PUnit, ∅)`:** explicit `punitEmptyCollar` and
   unconditional instantiation of `lefschetzDualityEquiv` with non-vanishing class
   (`punit_lefschetz_duality_sanity`).
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

/-! ### 1. Closed `0`-Manifold `PUnit` Orientation System and Poincaré Duality Check -/

private noncomputable def punitZeroSimplex {U : Set PUnit} (hU : U.Nonempty) : (topSSet U) _⦋0⦌ :=
  ((TopCat.of U).toSSetObjEquiv (.op ⦋0⦌)).symm
    (ContinuousMap.const _ ⟨PUnit.unit, by rcases hU with ⟨⟨⟩, hu⟩; exact hu⟩)

private noncomputable def punitPtSimplex : (topSSet PUnit) _⦋0⦌ :=
  ((TopCat.of PUnit).toSSetObjEquiv (.op ⦋0⦌)).symm (ContinuousMap.const _ PUnit.unit)

private noncomputable def punitCohomologyZeroEquiv : topCohomology PUnit 0 ≃ₗ[ZMod 2] ZMod 2 where
  toFun α := homologyKronecker (topSSet PUnit) 0 α
    (homologyMk (topSSet PUnit) 0 ⟨simplexChain (topSSet PUnit) punitPtSimplex, trivial⟩)
  invFun c := c • cohomologyOne (topSSet PUnit)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv α := Quotient.inductionOn' α fun α => by
    change _ • cohomologyMk _ 0 _ = cohomologyMk _ 0 α
    rw [← map_smul]; congr 1; apply Subtype.ext; funext σ
    have hσ : σ = punitPtSimplex :=
      ((TopCat.of PUnit).toSSetObjEquiv (.op ⦋0⦌)).injective (by ext t)
    subst hσ; change kronecker (topSSet PUnit) 0 α.1 (simplexChain _ punitPtSimplex) * 1 = _
    rw [kronecker_simplexChain, mul_one]
  right_inv c := by
    change homologyKronecker _ 0 (c • cohomologyOne _) _ = c
    rw [map_smul, LinearMap.smul_apply]
    change c * kronecker (topSSet PUnit) 0 (cochainOne _) (simplexChain _ punitPtSimplex) = c
    rw [kronecker_simplexChain]; exact mul_one c

private lemma punitCohomologyZeroEquiv_one :
    punitCohomologyZeroEquiv (cohomologyOne (topSSet PUnit)) = 1 := by
  change kronecker (topSSet PUnit) 0 (cochainOne _) (simplexChain _ punitPtSimplex) = 1
  rw [kronecker_simplexChain]; rfl

open Classical in
/-- Explicit `0`-dimensional mod-2 orientation system on `PUnit`. -/
noncomputable def punitOrientationSystem : Mod2OrientationSystem PUnit 0 where
  fundClass U _ K :=
    if hK : K.1.Nonempty then
      relHomologyMk (topSSet U) (subspaceSubcomplex U (uCompl U K)) 0
        ⟨simplexChain (topSSet U) (punitZeroSimplex (hK.mono K.2.2)), trivial⟩
    else 0
  compat_compact U _ K₁ K₂ h := by
    by_cases h₁ : K₁.1.Nonempty
    · have h₂ : K₂.1.Nonempty := h₁.mono h
      simp only [dif_pos h₁, dif_pos h₂]
      change relHomologyMk _ _ 0 _ = relHomologyMk _ _ 0 _
      congr 1; apply Subtype.ext
      change chainMap (topSSetMap (ContinuousMap.id U)) 0 (simplexChain _ _) = simplexChain _ _
      rw [show topSSetMap (ContinuousMap.id U) = 𝟙 (topSSet U) from TopCat.toSSet.map_id _,
        chainMap_id]
    · by_cases h₂ : K₂.1.Nonempty
      · simp only [dif_neg h₁, dif_pos h₂]
        have hu : uCompl U K₁ = Set.univ := by
          ext ⟨⟨⟩, _⟩; exact ⟨fun _ => trivial, fun _ hmem => h₁ ⟨PUnit.unit, hmem⟩⟩
        have hmem : punitZeroSimplex (h₂.mono K₂.2.2) ∈
            (subspaceSubcomplex U (uCompl U K₁)).obj (op ⦋0⦌) := fun _ _ => by rw [hu]; trivial
        refine (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right
          ⟨simplexChain _ ⟨punitZeroSimplex (h₂.mono K₂.2.2), hmem⟩, Subtype.ext ?_⟩)
        change chainMap _ 0 (simplexChain _ _) = chainMap (topSSetMap (ContinuousMap.id U)) 0 _
        rw [show topSSetMap (ContinuousMap.id U) = 𝟙 (topSSet U) from TopCat.toSSet.map_id _,
          chainMap_id]
        exact chainMap_single (subspaceSubcomplex U (uCompl U K₁)).ι 0
          ⟨punitZeroSimplex (h₂.mono K₂.2.2), hmem⟩ 1
      · simp only [dif_neg h₁, dif_neg h₂, map_zero]
  compat_open U V _ _ hUV K := by
    by_cases hK : K.1.Nonempty
    · simp only [dif_pos hK]
      change relHomologyMk _ _ 0 _ = relHomologyMk _ _ 0 _
      congr 1; apply Subtype.ext
      change chainMap (topSSetMap (openIncl hUV)) 0 (simplexChain _ _) = simplexChain _ _
      simp only [simplexChain, chainMap_single]
      exact congrArg (fun σ => Finsupp.single σ (1 : ZMod 2))
        (((TopCat.of V).toSSetObjEquiv (.op ⦋0⦌)).injective (by ext t))
    · simp only [dif_neg hK, map_zero]
  fundClass_singleton_ne_zero U _ x hx h0 := by
    have hne : ({x} : Set PUnit).Nonempty := ⟨x, rfl⟩
    simp only [dif_pos hne] at h0
    let K : CompactIn U := ⟨{x}, isCompact_singleton, Set.singleton_subset_iff.mpr hx⟩
    let α : relCocycles (topSSet U) (subspaceSubcomplex U (uCompl U K)) 0 :=
      ⟨cochainOne (topSSet U), ⟨funext fun ⟨σ, hσ⟩ => by
        exfalso
        have hmem := hσ (Set.mem_range_self (⟨fun _ => 1, fun _ => zero_le_one, by simp⟩ :
          stdSimplex ℝ (Fin 1)))
        exact hmem (Subsingleton.elim _ x),
        coboundary_cochainOne (topSSet U)⟩⟩
    have h1 := congrArg (relKronecker (topSSet U) (subspaceSubcomplex U (uCompl U K)) 0
      (relCohomologyMk _ _ 0 α)) h0
    rw [map_zero] at h1
    change kronecker (topSSet U) 0 (cochainOne (topSSet U)) (simplexChain _ _) = 0 at h1
    rw [kronecker_simplexChain] at h1
    exact one_ne_zero h1

/-- On `PUnit`, `dualityMap punitOrientationSystem Set.univ` is unconditionally bijective for all `k`. -/
theorem punit_dualityMap_univ_bijective (k : ℕ) :
    Function.Bijective (dualityMap punitOrientationSystem Set.univ isOpen_univ k) := by
  cases k with
  | zero =>
    have hH0 : topHomology PUnit 0 ≃ₗ[ZMod 2] ZMod 2 :=
      (isoToLinearEquiv (singularHomologyIsoMathlib (TopCat.of PUnit) 0)).trans HMod2ZeroPUnitEquiv
    have hpair : homologyKronecker (topSSet PUnit) 0 (cohomologyOne (topSSet PUnit))
        (cap (topSSet PUnit) (globalFundClass punitOrientationSystem)
          (cohomologyOne (topSSet PUnit))) = 1 := by
      rw [kronecker_cap, cup_one_right]
      have hne : (univCompact PUnit).1.Nonempty := ⟨PUnit.unit, trivial⟩
      simp only [globalFundClass, punitOrientationSystem, dif_pos hne]
      have hCast : ∀ (A : Set (Set.univ : Set PUnit)) (hA : A = ∅)
          (σ : (topSSet (Set.univ : Set PUnit)) _⦋0⦌),
          homologyKronecker (topSSet PUnit) 0 (cohomologyOne (topSSet PUnit))
            (topHomologyEquivOfHomeomorph (Homeomorph.Set.univ PUnit) 0
              (topRelHomologyEmptyEquiv (Set.univ : Set PUnit) 0
                (hA ▸ relHomologyMk (topSSet (Set.univ : Set PUnit))
                  (subspaceSubcomplex _ A) 0 ⟨simplexChain _ σ, trivial⟩))) = 1 := by
        rintro _ rfl σ
        change kronecker (topSSet PUnit) 0 (cochainOne _)
          (chainMap (topSSetMap ⟨Homeomorph.Set.univ PUnit, (Homeomorph.Set.univ PUnit).continuous⟩)
            0 (simplexChain _ σ)) = 1
        rw [simplexChain, chainMap_single, kronecker_single]; rfl
      exact hCast _ (by ext x; simp [uCompl, univCompact]) _
    have hne0 : cap (topSSet PUnit) (globalFundClass punitOrientationSystem)
        (cohomologyOne (topSSet PUnit)) ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hpair; exact zero_ne_one hpair
    have hbijCap := bijective_of_ne_zero_f2 punitCohomologyZeroEquiv hH0
      (cap (topSSet PUnit) (globalFundClass punitOrientationSystem)) hne0
    let eH := topHomologyEquivOfHomeomorph (Homeomorph.Set.univ PUnit) 0
    let eDeg := zHomologySubEquiv (Set.univ : Set PUnit) (le_refl 0)
    have heq : (dualityMap punitOrientationSystem Set.univ isOpen_univ 0 :
        CompactCohomology (Set.univ : Set PUnit) 0 → ZHomology (Set.univ : Set PUnit) 0) =
        eDeg.symm ∘ eH.symm ∘ cap (topSSet PUnit) (globalFundClass punitOrientationSystem) ∘
          compactCohomologyUnivEquiv PUnit 0 := funext fun x => by
      have h1 := dualityMap_univ_eq_cap punitOrientationSystem (le_refl 0)
        (compactCohomologyUnivEquiv PUnit 0 x)
      rw [LinearEquiv.symm_apply_apply] at h1
      have hcast0 : homologyCast (topSSet PUnit) (Nat.sub_add_cancel (le_refl 0)).symm
          (globalFundClass punitOrientationSystem) = globalFundClass punitOrientationSystem := rfl
      rw [hcast0] at h1
      apply eDeg.injective; apply eH.injective
      simpa [Function.comp_apply] using h1
    rw [heq]
    exact eDeg.symm.bijective.comp (eH.symm.bijective.comp
      (hbijCap.comp (compactCohomologyUnivEquiv PUnit 0).bijective))
  | succ m =>
    have hcod : Subsingleton (ZHomology (Set.univ : Set PUnit) ((0 : ℤ) - (m + 1 : ℕ))) := by
      rw [show ((0 : ℤ) - (m + 1 : ℕ)) = Int.negSucc m by omega]
      exact zHomologyNeg_subsingleton _ m
    have hHmath : Subsingleton ((HMod2 (m + 1)).obj (TopCat.of PUnit)) :=
      HMod2SubsingletonPUnit (Nat.succ_ne_zero m)
    have hHsub : Subsingleton (topHomology PUnit (m + 1)) :=
      (isoToLinearEquiv (singularHomologyIsoMathlib (TopCat.of PUnit) (m + 1))).injective.subsingleton
    have hCsub : Subsingleton (topCohomology PUnit (m + 1)) :=
      (kronecker_injective (topSSet PUnit) (m + 1)).subsingleton
    have hdom : Subsingleton (CompactCohomology (Set.univ : Set PUnit) (m + 1)) :=
      (compactCohomologyUnivEquiv PUnit (m + 1)).injective.subsingleton
    exact ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩

/-- Concrete non-vacuous Poincaré duality sanity check on `PUnit`: `⟨1 ⌣ 1, [PUnit]⟩ = 1 ≠ 0`
and `poincareDualityEquiv` sends `1` to `[PUnit] ≠ 0`. -/
theorem punit_poincare_duality_sanity :
    homologyKronecker (topSSet PUnit) 0
      (cup (topSSet PUnit) (cohomologyOne (topSSet PUnit)) (cohomologyOne (topSSet PUnit)))
      (globalFundClass punitOrientationSystem) = 1 ∧
      poincareDualityEquiv punitOrientationSystem punit_dualityMap_univ_bijective (le_refl 0)
        (cohomologyOne (topSSet PUnit)) ≠ 0 := by
  have h1 : cohomologyOne (topSSet PUnit) ≠ 0 := fun h0 => by
    have h := congrArg punitCohomologyZeroEquiv h0
    rw [punitCohomologyZeroEquiv_one, map_zero] at h
    exact one_ne_zero h
  have hpdne : poincareDualityEquiv punitOrientationSystem punit_dualityMap_univ_bijective
      (le_refl 0) (cohomologyOne (topSSet PUnit)) ≠ 0 := fun h0 =>
    h1 ((poincareDualityEquiv punitOrientationSystem punit_dualityMap_univ_bijective
      (le_refl 0)).injective (by rw [h0, map_zero]))
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a => by revert a; decide
  refine ⟨(h2 _).resolve_left fun hzero => h1 <|
    poincare_duality_cup_nondeg punitOrientationSystem punit_dualityMap_univ_bijective
      (le_refl 0) (cohomologyOne (topSSet PUnit)) fun y => ?_, hpdne⟩
  rcases h2 (punitCohomologyZeroEquiv y) with hy0 | hy1
  · have : y = 0 := punitCohomologyZeroEquiv.injective (by simpa using hy0)
    rw [this, map_zero, map_zero, LinearMap.zero_apply]
  · have : y = cohomologyOne (topSSet PUnit) :=
      punitCohomologyZeroEquiv.injective (by rw [hy1, punitCohomologyZeroEquiv_one])
    rw [this]; exact hzero

/-! ### 2. Collared `1`-Manifold `([0, 1], {0, 1})` Interior Deformation Retraction Check -/

/-- Boundary `{0, 1}` of the closed unit interval `[0, 1]`. -/
def intervalBdy : Set (Set.Icc (0 : ℝ) 1) := {x | x.1 = 0 ∨ x.1 = 1}

/-- Open collar neighborhood `[0, 1/3) ∪ (2/3, 1]` inside `[0, 1]`. -/
private abbrev intervalCollarSet : Set (Set.Icc (0 : ℝ) 1) :=
  {x | x.1 < 1 / 3 ∨ 2 / 3 < x.1}

/-- Concrete `TopologicalBoundaryCollar` on `[0, 1]` with boundary `{0, 1}`,
using `Bool × [0, 1) ≃ₜ [0, 1/3) ∪ (2/3, 1]`. -/
noncomputable def intervalBoundaryCollar :
    TopologicalBoundaryCollar (Set.Icc (0 : ℝ) 1) intervalBdy where
  B := Bool
  collarSet := intervalCollarSet
  isOpen_collarSet :=
    (isOpen_lt continuous_subtype_val continuous_const).union
      (isOpen_lt continuous_const continuous_subtype_val)
  bdy_subset_collar x hx := by
    rcases hx with h0 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  collarHomeo :=
    { toFun := fun p =>
        if p.1 then ⟨⟨1 - p.2.1 / 3, by linarith [p.2.2.1, p.2.2.2], by linarith [p.2.2.1]⟩,
          Or.inr (by linarith [p.2.2.2])⟩
        else ⟨⟨p.2.1 / 3, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩,
          Or.inl (by linarith [p.2.2.2])⟩
      invFun := fun x =>
        if h : x.1.1 < 1 / 3 then (false, ⟨3 * x.1.1, by linarith [x.1.2.1], by linarith⟩)
        else (true, ⟨3 * (1 - x.1.1), by linarith [x.1.2.2], by linarith [x.2.resolve_left h]⟩)
      left_inv := fun ⟨b, t⟩ => by
        cases b
        · have h : t.1 / 3 < 1 / 3 := by linarith [t.2.2]
          simp only [Bool.false_eq_true, ↓reduceIte, dif_pos h]
          exact Prod.ext rfl (Subtype.ext (by ring))
        · have h : ¬ (1 - t.1 / 3 < 1 / 3) := by linarith [t.2.2]
          simp only [↓reduceIte, dif_neg h]
          exact Prod.ext rfl (Subtype.ext (by ring))
      right_inv := fun ⟨x, hx⟩ => by
        by_cases h : x.1 < 1 / 3
        · simp only [dif_pos h, Bool.false_eq_true, ↓reduceIte]
          exact Subtype.ext (Subtype.ext (by ring))
        · simp only [dif_neg h, ↓reduceIte]
          exact Subtype.ext (Subtype.ext (by ring))
      continuous_toFun := by
        refine continuous_iff_continuousAt.mpr fun ⟨b, t⟩ => ?_
        have hopen : IsOpen ({b} ×ˢ (Set.univ : Set (Set.Ico (0 : ℝ) 1))) :=
          (isOpen_discrete {b}).prod isOpen_univ
        refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds ⟨rfl, trivial⟩)
        cases b
        · have hf : Continuous (fun p : Bool × Set.Ico (0 : ℝ) 1 =>
              (⟨⟨p.2.1 / 3, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩,
                Or.inl (by linarith [p.2.2.2])⟩ : intervalCollarSet)) :=
            (((continuous_subtype_val.comp continuous_snd).div_const 3).subtype_mk _).subtype_mk _
          exact hf.continuousOn.congr fun ⟨b', _⟩ ⟨hb', _⟩ => by cases hb'; rfl
        · have hf : Continuous (fun p : Bool × Set.Ico (0 : ℝ) 1 =>
              (⟨⟨1 - p.2.1 / 3, by linarith [p.2.2.1, p.2.2.2], by linarith [p.2.2.1]⟩,
                Or.inr (by linarith [p.2.2.2])⟩ : intervalCollarSet)) :=
            ((continuous_const.sub
              ((continuous_subtype_val.comp continuous_snd).div_const 3)).subtype_mk _).subtype_mk _
          exact hf.continuousOn.congr fun ⟨b', _⟩ ⟨hb', _⟩ => by cases hb'; rfl
      continuous_invFun := by
        refine continuous_iff_continuousAt.mpr fun ⟨x, hx⟩ => ?_
        by_cases h : x.1 < 1 / 3
        · let U : Set intervalCollarSet := {y | y.1.1 < 1 / 3}
          have hU : IsOpen U :=
            isOpen_lt (continuous_subtype_val.comp continuous_subtype_val) continuous_const
          refine ContinuousOn.continuousAt ?_ (hU.mem_nhds h)
          rw [continuousOn_iff_continuous_domRestrict]
          have hf : Continuous (fun y : U =>
              ((false : Bool), (⟨3 * y.1.1.1, by linarith [y.1.1.2.1],
                by linarith [show y.1.1.1 < 1 / 3 from y.2]⟩ : Set.Ico (0 : ℝ) 1))) :=
            continuous_const.prodMk ((continuous_const.mul
              (continuous_subtype_val.comp
                (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _)
          exact hf.congr fun ⟨y, hy⟩ => by
            change _ = if h : y.1.1 < 1 / 3 then _ else _
            rw [dif_pos (show y.1.1 < 1 / 3 from hy)]
        · have h2 : 2 / 3 < x.1 := hx.resolve_left h
          let U : Set intervalCollarSet := {y | 2 / 3 < y.1.1}
          have hU : IsOpen U :=
            isOpen_lt continuous_const (continuous_subtype_val.comp continuous_subtype_val)
          refine ContinuousOn.continuousAt ?_ (hU.mem_nhds h2)
          rw [continuousOn_iff_continuous_domRestrict]
          have hf : Continuous (fun y : U =>
              ((true : Bool), (⟨3 * (1 - y.1.1.1), by linarith [y.1.1.2.2],
                by linarith [show 2 / 3 < y.1.1.1 from y.2]⟩ : Set.Ico (0 : ℝ) 1))) :=
            continuous_const.prodMk ((continuous_const.mul (continuous_const.sub
              (continuous_subtype_val.comp
                (continuous_subtype_val.comp continuous_subtype_val)))).subtype_mk _)
          exact hf.congr fun ⟨y, hy⟩ => by
            change _ = if h : y.1.1 < 1 / 3 then _ else _
            rw [dif_neg (by linarith [show 2 / 3 < y.1.1 from hy] : ¬ (y.1.1 < 1 / 3))] }
  mem_bdy_iff := fun ⟨b, t⟩ => by
    cases b
    · change (t.1 / 3 = 0 ∨ t.1 / 3 = 1) ↔ t.1 = 0
      exact ⟨fun h => h.elim (fun h0 => by linarith) (fun h1 => by linarith [t.2.2]),
        fun ht => Or.inl (by linarith)⟩
    · change (1 - t.1 / 3 = 0 ∨ 1 - t.1 / 3 = 1) ↔ t.1 = 0
      exact ⟨fun h => h.elim (fun h0 => by linarith [t.2.2]) (fun h1 => by linarith),
        fun ht => Or.inr (by linarith)⟩

/-- Concrete non-vacuous collar interior homology equivalence on `([0, 1], {0, 1})`:
`H_m((0, 1); 𝔽₂) ≃ₗ[ZMod 2] H_m([0, 1]; 𝔽₂)` unconditionally for all `m`. -/
noncomputable def interval_collar_homology_sanity (m : ℕ) :
    topHomology (intervalBdyᶜ : Set (Set.Icc (0 : ℝ) 1)) m ≃ₗ[ZMod 2]
      topHomology (Set.Icc (0 : ℝ) 1) m :=
  collarInteriorHomologyEquiv intervalBoundaryCollar m

/-! ### 3. Empty-Boundary Lefschetz Duality Check on `(PUnit, ∅)` -/

/-- Empty boundary collar on `PUnit` (`bdy = ∅`, `B = Empty`). -/
def punitEmptyCollar : TopologicalBoundaryCollar PUnit (∅ : Set PUnit) where
  B := Empty
  collarSet := ∅
  isOpen_collarSet := isOpen_empty
  bdy_subset_collar := Set.Subset.rfl
  collarHomeo :=
    { toFun := fun p => p.1.elim
      invFun := fun x => x.2.elim
      left_inv := fun p => p.1.elim
      right_inv := fun x => x.2.elim
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  mem_bdy_iff := fun p => p.1.elim

private lemma topRelCapRel_empty_eq_cap_aux {X : Type} [TopologicalSpace X] {p q : ℕ}
    (z : topRelHomology X ∅ (p + q)) (α : topRelCohomology X ∅ q) :
    relCapRel (topSSet X) (subspaceSubcomplex X ∅) z α =
      cap (topSSet X) (topRelHomologyEmptyEquiv X (p + q) z)
        (topRelCohomologyEmptyEquiv X q α) :=
  Quotient.inductionOn' z fun _ => Quotient.inductionOn' α fun _ => rfl

private lemma punit_lefschetz_aux (U : Set PUnit) (hU : IsOpen U) (hEq : U = Set.univ) :
    (∀ k, Function.Bijective (dualityMap punitOrientationSystem U hU k)) ∧
    ∃ (eComp : ∀ k, CompactCohomology U k ≃ₗ[ZMod 2] topRelCohomology PUnit ∅ k),
      ∀ {k : ℕ} (hk : k ≤ 0) (α : topRelCohomology PUnit ∅ k),
        homologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) (0 - k)
          (zHomologySubEquiv U hk (dualityMap punitOrientationSystem U hU k ((eComp k).symm α))) =
        relCapRel (topSSet PUnit) (subspaceSubcomplex PUnit ∅)
          (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm
            ((topRelHomologyEmptyEquiv PUnit 0).symm (globalFundClass punitOrientationSystem))) α := by
  subst hEq
  refine ⟨punit_dualityMap_univ_bijective,
    fun k => (compactCohomologyUnivEquiv PUnit k).trans (topRelCohomologyEmptyEquiv PUnit k).symm,
    ?_⟩
  intro k hk α
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
  have h1 := dualityMap_univ_eq_cap punitOrientationSystem (le_refl 0)
    (topRelCohomologyEmptyEquiv PUnit 0 α)
  have hcastH : ∀ (h : 0 = 0) (z : topHomology PUnit 0), homologyCast (topSSet PUnit) h z = z :=
    fun _ _ => rfl
  have hcastR : ∀ (h : 0 = 0) (z : topRelHomology PUnit ∅ 0),
      relHomologyCast (topSSet PUnit) (subspaceSubcomplex PUnit ∅) h z = z :=
    fun _ _ => rfl
  have htop : ∀ z, topHomologyEquivOfHomeomorph (Homeomorph.Set.univ PUnit) 0 z =
      homologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) 0 z := fun _ => rfl
  rw [hcastH _ _, htop] at h1
  rw [hcastR _ _, topRelCapRel_empty_eq_cap_aux (p := 0) (q := 0), LinearEquiv.apply_symm_apply]
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  exact h1

/-- Concrete non-vacuous Lefschetz duality check on `(PUnit, ∅)`:
`lefschetzDualityEquiv` is unconditionally instantiated with non-vanishing class. -/
theorem punit_lefschetz_duality_sanity :
    ∃ (e : topRelCohomology PUnit ∅ 0 ≃ₗ[ZMod 2] topHomology PUnit 0),
      e ((topRelCohomologyEmptyEquiv PUnit 0).symm (cohomologyOne (topSSet PUnit))) ≠ 0 := by
  let fundRel : topRelHomology PUnit ∅ 0 :=
    (topRelHomologyEmptyEquiv PUnit 0).symm (globalFundClass punitOrientationSystem)
  obtain ⟨hPD, eComp, hCompat⟩ :=
    punit_lefschetz_aux ((∅ : Set PUnit)ᶜ) punitEmptyCollar.isOpen_bdyCompl Set.compl_empty
  refine ⟨lefschetzDualityEquiv punitEmptyCollar punitOrientationSystem fundRel eComp
    (fun hk α => by rw [collarInteriorHomologyEquiv_apply]; exact hCompat hk α) hPD (le_refl 0), ?_⟩
  rw [lefschetzDualityEquiv_apply]
  have hcastR : ∀ (h : 0 = 0) (z : topRelHomology PUnit ∅ 0),
      relHomologyCast (topSSet PUnit) (subspaceSubcomplex PUnit ∅) h z = z :=
    fun _ _ => rfl
  have hcastH : ∀ (h : 0 = 0) (z : topHomology PUnit 0), homologyCast (topSSet PUnit) h z = z :=
    fun _ _ => rfl
  rw [hcastR _ _, topRelCapRel_empty_eq_cap_aux (p := 0) (q := 0),
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hne := punit_poincare_duality_sanity.2
  rw [poincareDualityEquiv_apply, hcastH _ _] at hne
  exact hne

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
