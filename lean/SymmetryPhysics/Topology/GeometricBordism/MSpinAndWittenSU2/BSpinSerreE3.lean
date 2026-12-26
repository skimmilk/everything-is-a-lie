/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.OrientedGrModW2

/-!
# `E_2` Differential `d_2` and Complete `E_3` Page for `ℝℙ^D`-Fibrations and `BSpin`

Develops the multiplicative `d_2` differential and `E_3` page for any simplex-trivial fibration
`T : SimplexTrivialFibration p (topSSet (RealProjManifold D))` with transgression
`d_2(1 ⊗ x) = w₂ ⊗ 1`, and specializes to `BSpin(k, N, m) → Gr̃_k(ℝ^N)`:

1. **Filtered Mod-2 DGA helpers:** page casting, multiplicativity of `pageSuccEquiv r` on any
   page `E_r → E_{r+1}`, and multiplicativity/compatibility of `baseClassEr`.
2. **Abstract `ℝℙ^D`-fibration `E_2` and `E_3` (`rpSerreE2Equiv`, `rpSerre_d2_even`,
   `rpSerre_d2_odd`, `rpSerre_E3_odd_subsingleton`, `rpSerreE3EvenMap`):** proves
   `d_2(b ⊗ x^{2j}) = 0`, `d_2(b ⊗ x^{2j+1}) = (b ⌣ w₂) ⊗ x^{2j}`, vanishing of odd rows on
   `E_3`, and the multiplicative quotient map `H^r(B) →ₗ E_3^{r, q}` on even rows.
3. **Specialization to `BSpin(k, N, m) → Gr̃_k(ℝ^N)`:** deduces vanishing of odd rows and
   columns `1, 2` on `E_3` in the stable range `8 ≤ k`, `k + 10 ≤ N`, with a concrete sanity
   check at `(k, N, m) = (8, 18, 8)`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators Classical TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism.BSpinCohomology

open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianFull
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open SymmetryPhysics.Topology.GeometricBordism.OrientedGrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Filtered Mod-2 DGA Helpers -/

lemma simplicial_cohomologyOne_eq (S : SSet.{0}) :
    SimplicialSerre.cohomologyOne S = Mod2CapProduct.cohomologyOne S := rfl

lemma dga_pageCast_rfl (C : FilteredMod2DGA.{0}) {r p n : ℕ} (x : C.Page r p n) : C.pageCast r rfl rfl x = x :=
  Quotient.inductionOn' x fun _ => by change C.pageCast r rfl rfl (C.pageMk r p n _) = _; rw [FilteredMod2DGA.pageCast_mk]; rfl

lemma dga_pageCast_trans (C : FilteredMod2DGA.{0}) {r p₁ p₂ p₃ n₁ n₂ n₃ : ℕ}
    (hp₁ : p₁ = p₂) (hp₂ : p₂ = p₃) (hn₁ : n₁ = n₂) (hn₂ : n₂ = n₃) (x : C.Page r p₁ n₁) :
    C.pageCast r hp₂ hn₂ (C.pageCast r hp₁ hn₁ x) = C.pageCast r (hp₁.trans hp₂) (hn₁.trans hn₂) x := by
  subst hp₁; subst hp₂; subst hn₁; subst hn₂; rw [dga_pageCast_rfl, dga_pageCast_rfl]

lemma dga_pageCast_diff (C : FilteredMod2DGA.{0}) {r p₁ p₂ n₁ n₂ : ℕ} (hp : p₁ = p₂) (hn : n₁ = n₂) (x : C.Page r p₁ n₁) :
    C.diff r p₂ n₂ (C.pageCast r hp hn x) = C.pageCast r (congrArg (· + r) hp) (congrArg (· + 1) hn) (C.diff r p₁ n₁ x) := by
  subst hp; subst hn; rw [dga_pageCast_rfl, dga_pageCast_rfl]

lemma dga_pageMul_pageCast_left (C : FilteredMod2DGA.{0}) {r p₁ p₁' n₁ n₁' p₂ n₂ : ℕ}
    (hp : p₁ = p₁') (hn : n₁ = n₁') (x : C.Page r p₁ n₁) (y : C.Page r p₂ n₂) :
    C.pageMul r (C.pageCast r hp hn x) y = C.pageCast r (congrArg (· + p₂) hp) (congrArg (· + n₂) hn) (C.pageMul r x y) := by
  subst hp; subst hn; rw [dga_pageCast_rfl, dga_pageCast_rfl]

lemma dga_pageMul_pageCast_right (C : FilteredMod2DGA.{0}) {r p₁ n₁ p₂ p₂' n₂ n₂' : ℕ}
    (hp : p₂ = p₂') (hn : n₂ = n₂') (x : C.Page r p₁ n₁) (y : C.Page r p₂ n₂) :
    C.pageMul r x (C.pageCast r hp hn y) = C.pageCast r (congrArg (p₁ + ·) hp) (congrArg (n₁ + ·) hn) (C.pageMul r x y) := by
  subst hp; subst hn; rw [dga_pageCast_rfl, dga_pageCast_rfl]

lemma dga_eMul_mk (C : FilteredMod2DGA.{0}) (r : ℕ) {p₁ q₁ p₂ q₂ : ℕ}
    (z₁ : C.Z r p₁ (p₁ + q₁)) (z₂ : C.Z r p₂ (p₂ + q₂)) :
    C.eMul r (C.pageMk r p₁ (p₁ + q₁) z₁) (C.pageMk r p₂ (p₂ + q₂) z₂) =
      C.pageMk r (p₁ + p₂) ((p₁ + p₂) + (q₁ + q₂))
        ⟨C.castA (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂)) (C.mul z₁.1 z₂.1),
          C.castA_mem_Z (by omega) (C.mul_mem_Z z₁.2 z₂.2)⟩ := by
  unfold FilteredMod2DGA.eMul
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe,
    FilteredMod2DGA.pageMul_mk, FilteredMod2DGA.pageCast_mk]

private lemma dga_pageCast_mem_incomingRange (C : FilteredMod2DGA.{0}) {r p p' n n' : ℕ}
    (hp : p = p') (hn : n = n') {x : C.Page r p n} (hx : x ∈ C.incomingRange r p n) :
    C.pageCast r hp hn x ∈ C.incomingRange r p' n' := by
  subst hp; subst hn; rwa [dga_pageCast_rfl]

private lemma dga_pageMul_mem_incomingRange_right (C : FilteredMod2DGA.{0}) {r p₁ n₁ p₂ n₂ : ℕ}
    {x : C.Page r p₁ n₁} (hx : C.diff r p₁ n₁ x = 0) {y : C.Page r p₂ n₂} (hy : y ∈ C.incomingRange r p₂ n₂) :
    C.pageMul r x y ∈ C.incomingRange r (p₁ + p₂) (n₁ + n₂) := by
  unfold FilteredMod2DGA.incomingRange at hy ⊢; split_ifs at hy with h₂
  · rw [dif_pos ⟨by omega, by omega⟩]; rcases hy with ⟨w, hw⟩; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hw
    have hdw : C.diff r (p₂ - r) (n₂ - 1) w = C.pageCast r (Nat.sub_add_cancel h₂.1).symm (Nat.sub_add_cancel h₂.2).symm y := by
      rw [← hw, dga_pageCast_trans, dga_pageCast_rfl]
    refine ⟨C.pageCast r (by omega) (by omega) (C.pageMul r x w), ?_⟩
    change C.pageCast r (Nat.sub_add_cancel (by omega : r ≤ p₁ + p₂)) (Nat.sub_add_cancel (by omega : 1 ≤ n₁ + n₂))
      (C.diff r _ _ (C.pageCast r _ _ (C.pageMul r x w))) = C.pageMul r x y
    rw [dga_pageCast_diff, dga_pageCast_trans, FilteredMod2DGA.diff_pageMul, hx, hdw,
      map_zero (C.pageMul r), LinearMap.zero_apply, map_zero (C.pageCast r (Nat.add_right_comm p₁ r (p₂ - r)) _),
      zero_add, dga_pageCast_trans, dga_pageMul_pageCast_right, dga_pageCast_trans, dga_pageCast_rfl]
  · rw [Submodule.mem_bot] at hy; rw [hy, map_zero (C.pageMul r x)]; exact Submodule.zero_mem _

private lemma dga_pageMul_mem_incomingRange_left (C : FilteredMod2DGA.{0}) {r p₁ n₁ p₂ n₂ : ℕ}
    {x : C.Page r p₁ n₁} (hx : x ∈ C.incomingRange r p₁ n₁) {y : C.Page r p₂ n₂} (hy : C.diff r p₂ n₂ y = 0) :
    C.pageMul r x y ∈ C.incomingRange r (p₁ + p₂) (n₁ + n₂) := by
  unfold FilteredMod2DGA.incomingRange at hx ⊢; split_ifs at hx with h₁
  · rw [dif_pos ⟨by omega, by omega⟩]; rcases hx with ⟨w, hw⟩; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hw
    have hdw : C.diff r (p₁ - r) (n₁ - 1) w = C.pageCast r (Nat.sub_add_cancel h₁.1).symm (Nat.sub_add_cancel h₁.2).symm x := by
      rw [← hw, dga_pageCast_trans, dga_pageCast_rfl]
    refine ⟨C.pageCast r (by omega) (by omega) (C.pageMul r w y), ?_⟩
    change C.pageCast r (Nat.sub_add_cancel (by omega : r ≤ p₁ + p₂)) (Nat.sub_add_cancel (by omega : 1 ≤ n₁ + n₂))
      (C.diff r _ _ (C.pageCast r _ _ (C.pageMul r w y))) = C.pageMul r x y
    rw [dga_pageCast_diff, dga_pageCast_trans, FilteredMod2DGA.diff_pageMul, hy, hdw,
      map_zero (C.pageMul r w), map_zero (C.pageCast r (Nat.add_assoc (p₁ - r) p₂ r).symm rfl),
      add_zero, dga_pageCast_trans, dga_pageMul_pageCast_left, dga_pageCast_trans, dga_pageCast_rfl]
  · rw [Submodule.mem_bot] at hx; rw [hx, map_zero (C.pageMul r), LinearMap.zero_apply]; exact Submodule.zero_mem _

lemma dga_eMul_mem_ker_diff (C : FilteredMod2DGA.{0}) (r : ℕ) {p₁ q₁ p₂ q₂ : ℕ}
    {y₁ : C.E r p₁ q₁} {y₂ : C.E r p₂ q₂}
    (hy₁ : y₁ ∈ LinearMap.ker (C.diff r p₁ (p₁ + q₁))) (hy₂ : y₂ ∈ LinearMap.ker (C.diff r p₂ (p₂ + q₂))) :
    C.eMul r y₁ y₂ ∈ LinearMap.ker (C.diff r (p₁ + p₂) ((p₁ + p₂) + (q₁ + q₂))) := by
  rw [LinearMap.mem_ker]; change C.diff r _ _ (C.pageCast r rfl _ (C.pageMul r y₁ y₂)) = 0
  rw [dga_pageCast_diff, FilteredMod2DGA.diff_pageMul, show C.diff r p₁ (p₁ + q₁) y₁ = 0 from hy₁,
    show C.diff r p₂ (p₂ + q₂) y₂ = 0 from hy₂, map_zero (C.pageMul r), LinearMap.zero_apply,
    map_zero (C.pageMul r y₁), map_zero (C.pageCast r (Nat.add_right_comm p₁ r p₂) _),
    map_zero (C.pageCast r (Nat.add_assoc p₁ p₂ r).symm rfl), add_zero, map_zero (C.pageCast r rfl _)]

/-- Multiplicativity of `pageSuccEquiv r` on any page `E_r → E_{r+1}`. -/
lemma dga_pageSuccEquiv_eMul (C : FilteredMod2DGA.{0}) (r : ℕ) {p₁ q₁ p₂ q₂ : ℕ}
    (x₁ : C.E (r + 1) p₁ q₁) (x₂ : C.E (r + 1) p₂ q₂) (y₁ : C.E r p₁ q₁) (y₂ : C.E r p₂ q₂)
    (hy₁ : y₁ ∈ LinearMap.ker (C.diff r p₁ (p₁ + q₁))) (hy₂ : y₂ ∈ LinearMap.ker (C.diff r p₂ (p₂ + q₂)))
    (hx₁ : C.pageSuccEquiv r p₁ (p₁ + q₁) x₁ = (Submodule.comap _ (C.incomingRange r p₁ (p₁ + q₁))).mkQ ⟨y₁, hy₁⟩)
    (hx₂ : C.pageSuccEquiv r p₂ (p₂ + q₂) x₂ = (Submodule.comap _ (C.incomingRange r p₂ (p₂ + q₂))).mkQ ⟨y₂, hy₂⟩) :
    C.pageSuccEquiv r (p₁ + p₂) ((p₁ + p₂) + (q₁ + q₂)) (C.eMul (r + 1) x₁ x₂) =
      (Submodule.comap _ (C.incomingRange r (p₁ + p₂) ((p₁ + p₂) + (q₁ + q₂)))).mkQ
        ⟨C.eMul r y₁ y₂, dga_eMul_mem_ker_diff C r hy₁ hy₂⟩ := by
  refine Quotient.inductionOn' x₁ (fun z₁ h₁ => Quotient.inductionOn' x₂ (fun z₂ h₂ => ?_) hx₂) hx₁
  change C.pageSuccEquiv r p₁ (p₁ + q₁) (C.pageMk (r + 1) p₁ (p₁ + q₁) z₁) = _ at h₁
  change C.pageSuccEquiv r p₂ (p₂ + q₂) (C.pageMk (r + 1) p₂ (p₂ + q₂) z₂) = _ at h₂
  rw [FilteredMod2DGA.pageSuccEquiv_mk] at h₁ h₂
  let u₁ := C.pageMk r p₁ (p₁ + q₁) ⟨z₁.1, C.Z_antitone_r (Nat.le_succ r) _ _ z₁.2⟩
  let u₂ := C.pageMk r p₂ (p₂ + q₂) ⟨z₂.1, C.Z_antitone_r (Nat.le_succ r) _ _ z₂.2⟩
  have h1 : u₁ - y₁ ∈ C.incomingRange r p₁ (p₁ + q₁) :=
    (Submodule.Quotient.eq (Submodule.comap (LinearMap.ker (C.diff r p₁ (p₁ + q₁))).subtype (C.incomingRange r p₁ (p₁ + q₁)))).mp h₁
  have h2 : u₂ - y₂ ∈ C.incomingRange r p₂ (p₂ + q₂) :=
    (Submodule.Quotient.eq (Submodule.comap (LinearMap.ker (C.diff r p₂ (p₂ + q₂))).subtype (C.incomingRange r p₂ (p₂ + q₂)))).mp h₂
  change C.pageSuccEquiv r _ _ (C.eMul (r + 1) (C.pageMk (r + 1) p₁ (p₁ + q₁) z₁) (C.pageMk (r + 1) p₂ (p₂ + q₂) z₂)) = _
  rw [dga_eMul_mk C (r + 1) z₁ z₂, FilteredMod2DGA.pageSuccEquiv_mk]
  refine (Submodule.Quotient.eq (Submodule.comap (LinearMap.ker (C.diff r (p₁ + p₂) ((p₁ + p₂) + (q₁ + q₂)))).subtype
    (C.incomingRange r (p₁ + p₂) ((p₁ + p₂) + (q₁ + q₂))))).mpr ?_
  change C.pageMk r (p₁ + p₂) ((p₁ + p₂) + (q₁ + q₂))
      ⟨C.castA (by omega : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂)) (C.mul z₁.1 z₂.1),
        C.castA_mem_Z (by omega) (C.mul_mem_Z (C.Z_antitone_r (Nat.le_succ r) _ _ z₁.2) (C.Z_antitone_r (Nat.le_succ r) _ _ z₂.2))⟩ -
      C.eMul r y₁ y₂ ∈ C.incomingRange r (p₁ + p₂) ((p₁ + p₂) + (q₁ + q₂))
  rw [(dga_eMul_mk C r ⟨z₁.1, C.Z_antitone_r (Nat.le_succ r) _ _ z₁.2⟩ ⟨z₂.1, C.Z_antitone_r (Nat.le_succ r) _ _ z₂.2⟩).symm]
  rw [show C.eMul r u₁ u₂ - C.eMul r y₁ y₂ = C.eMul r u₁ (u₂ - y₂) + C.eMul r (u₁ - y₁) y₂ by
    rw [map_sub (C.eMul r u₁) u₂ y₂, map_sub (C.eMul r) u₁ y₁, LinearMap.sub_apply, sub_add_sub_cancel]]
  exact (C.incomingRange r _ _).add_mem
    (dga_pageCast_mem_incomingRange C rfl _ (dga_pageMul_mem_incomingRange_right C (C.pageSuccIncl r p₁ (p₁ + q₁) z₁).2 h2))
    (dga_pageCast_mem_incomingRange C rfl _ (dga_pageMul_mem_incomingRange_left C h1 hy₂))

lemma dga_diff_zero_of_lt (C : FilteredMod2DGA.{0}) {r p n : ℕ} (h : n + 1 < p + r) (x : C.Page r p n) :
    C.diff r p n x = 0 :=
  Quotient.inductionOn' x fun z => by
    change C.diff r p n (C.pageMk r p n z) = 0
    rw [FilteredMod2DGA.diff_mk, FilteredMod2DGA.pageMk_eq_zero_iff]
    change C.d n z.1 ∈ C.denom r (p + r) (n + 1)
    rw [C.eq_zero_of_mem_F_of_lt h z.2.2]; exact (C.denom r (p + r) (n + 1)).zero_mem

private lemma dga_pageCast_diff_eq_zero (C : FilteredMod2DGA.{0}) {r p₁ p₂ n₁ n₂ : ℕ}
    (hp : p₁ = p₂) (hn : n₁ = n₂) {x : C.Page r p₁ n₁} (hx : C.diff r p₁ n₁ x = 0) :
    C.diff r p₂ n₂ (C.pageCast r hp hn x) = 0 := by rw [dga_pageCast_diff, hx, map_zero]

private lemma dga_diff_pageMul_zero_both (C : FilteredMod2DGA.{0}) {r p₁ n₁ p₂ n₂ : ℕ}
    {x : C.Page r p₁ n₁} {y : C.Page r p₂ n₂} (hx : C.diff r p₁ n₁ x = 0) (hy : C.diff r p₂ n₂ y = 0) :
    C.diff r (p₁ + p₂) (n₁ + n₂) (C.pageMul r x y) = 0 := by
  rw [FilteredMod2DGA.diff_pageMul, hx, hy, map_zero (C.pageMul r), LinearMap.zero_apply,
    map_zero (C.pageMul r x), map_zero, map_zero, add_zero]

private lemma dga_diff_pageMul_zero_left (C : FilteredMod2DGA.{0}) {r p₁ n₁ p₂ n₂ : ℕ}
    {x : C.Page r p₁ n₁} {y : C.Page r p₂ n₂} (hx : C.diff r p₁ n₁ x = 0) :
    C.diff r (p₁ + p₂) (n₁ + n₂) (C.pageMul r x y) =
      C.pageCast r (Nat.add_assoc p₁ p₂ r).symm rfl (C.pageMul r x (C.diff r p₂ n₂ y)) := by
  rw [FilteredMod2DGA.diff_pageMul, hx, map_zero (C.pageMul r), LinearMap.zero_apply, map_zero, zero_add]

private lemma dga_diff_pageMul_cancel (C : FilteredMod2DGA.{0}) {r p₁ p₂ n₁ n₂ : ℕ}
    {x : C.Page r p₁ n₁} {y : C.Page r p₂ n₂} {z : C.Page r (p₁ + p₂ + r) (n₁ + n₂ + 1)}
    (h1 : C.pageCast r (Nat.add_right_comm p₁ r p₂) (Nat.add_right_comm n₁ 1 n₂) (C.pageMul r (C.diff r p₁ n₁ x) y) = z)
    (h2 : C.pageCast r (Nat.add_assoc p₁ p₂ r).symm rfl (C.pageMul r x (C.diff r p₂ n₂ y)) = z) :
    C.diff r (p₁ + p₂) (n₁ + n₂) (C.pageMul r x y) = 0 := by
  rw [FilteredMod2DGA.diff_pageMul, h1, h2, ← two_smul (ZMod 2) z, (by decide : (2 : ZMod 2) = 0), zero_smul]

private lemma baseClassEr_eq_mk {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) (hr : 2 ≤ r) (α : normCocycles B n) :
    baseClassEr p r n hr (normCohomologyEquiv B n (normCohomologyMk B n α)) =
      (serreDGA p).pageMk r n n ⟨normCochainMap p n α.1, pullback_mem_Z α⟩ := by
  simp only [baseClassEr, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl

/-- Every base-line class `baseClassEr p r n hr x` has zero `d_r`-differential. -/
lemma baseClassEr_diff_zero {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) (hr : 2 ≤ r)
    (x : Mod2CapProduct.Cohomology B n) : (serreDGA p).diff r n n (baseClassEr p r n hr x) = 0 :=
  dga_diff_zero_of_lt (serreDGA p) (by omega) _

/-- Compatibility of `baseClassEr` across adjacent pages `E_r → E_{r+1}`. -/
lemma pageSuccEquiv_baseClassEr {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) (hr : 2 ≤ r)
    (x : Mod2CapProduct.Cohomology B n) :
    (serreDGA p).pageSuccEquiv r n n (baseClassEr p (r + 1) n (by omega) x) =
      (Submodule.comap (LinearMap.ker ((serreDGA p).diff r n n)).subtype ((serreDGA p).incomingRange r n n)).mkQ
        ⟨baseClassEr p r n hr x, baseClassEr_diff_zero p r n hr x⟩ := by
  obtain ⟨y, rfl⟩ := (normCohomologyEquiv B n).surjective x; refine Quotient.inductionOn' y fun α => ?_
  change (serreDGA p).pageSuccEquiv r n n (baseClassEr p (r + 1) n (by omega) (normCohomologyEquiv B n (normCohomologyMk B n α))) =
    (Submodule.comap _ ((serreDGA p).incomingRange r n n)).mkQ
      ⟨baseClassEr p r n hr (normCohomologyEquiv B n (normCohomologyMk B n α)), _⟩
  rw [baseClassEr_eq_mk, FilteredMod2DGA.pageSuccEquiv_mk]
  congr 1; exact Subtype.ext (baseClassEr_eq_mk p r n hr α).symm

/-- Multiplicativity of `baseClassEr` on every page `E_r` (`2 ≤ r`). -/
lemma baseClassEr_mul {E B : SSet.{0}} (p : E ⟶ B) (r : ℕ) (hr : 2 ≤ r) {n₁ n₂ : ℕ}
    (x₁ : Mod2CapProduct.Cohomology B n₁) (x₂ : Mod2CapProduct.Cohomology B n₂) :
    (serreDGA p).pageMul r (baseClassEr p r n₁ hr x₁) (baseClassEr p r n₂ hr x₂) =
      baseClassEr p r (n₁ + n₂) hr (Mod2CapProduct.cup B x₁ x₂) := by
  obtain ⟨y₁, rfl⟩ := (normCohomologyEquiv B n₁).surjective x₁
  obtain ⟨y₂, rfl⟩ := (normCohomologyEquiv B n₂).surjective x₂
  refine Quotient.inductionOn' y₁ fun α₁ => Quotient.inductionOn' y₂ fun α₂ => ?_
  have hcup : Mod2CapProduct.cup B (normCohomologyEquiv B n₁ (normCohomologyMk B n₁ α₁))
      (normCohomologyEquiv B n₂ (normCohomologyMk B n₂ α₂)) =
      normCohomologyEquiv B (n₁ + n₂) (normCohomologyCup B (normCohomologyMk B n₁ α₁) (normCohomologyMk B n₂ α₂)) := by
    simp only [normCohomologyCup, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
  change (serreDGA p).pageMul r (baseClassEr p r n₁ hr (normCohomologyEquiv B n₁ (normCohomologyMk B n₁ α₁)))
      (baseClassEr p r n₂ hr (normCohomologyEquiv B n₂ (normCohomologyMk B n₂ α₂))) =
    baseClassEr p r (n₁ + n₂) hr (Mod2CapProduct.cup B (normCohomologyEquiv B n₁ (normCohomologyMk B n₁ α₁))
      (normCohomologyEquiv B n₂ (normCohomologyMk B n₂ α₂)))
  rw [hcup, normCohomologyCup_mk, baseClassEr_eq_mk, baseClassEr_eq_mk, baseClassEr_eq_mk, FilteredMod2DGA.pageMul_mk]
  congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
  exact congrArg₂ (· * ·) (congrArg α₁.1.1 (ConcreteCategory.congr_hom (p.naturality (frontFace n₁ n₂).op) σ))
    (congrArg α₂.1.1 (ConcreteCategory.congr_hom (p.naturality (backFace n₁ n₂).op) σ))

/-! ### 2. Abstract `ℝℙ^D`-Fibration `E_2` and `E_3` Pages -/

instance rpCohomologyFinite (D q : ℕ) :
    Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (topSSet (RealProjManifold D)) q) :=
  (rp_cohomology_finrank_le_one D q).1

private lemma cup_one_right_sset (B : SSet.{0}) {n : ℕ} (x : Mod2CapProduct.Cohomology B n) :
    Mod2CapProduct.cup B x (SimplicialSerre.cohomologyOne B) = x :=
  Quotient.inductionOn' x fun α => by
    change Mod2CapProduct.cohomologyMk B (n + 0) ⟨cochainCup B α.1 (fun _ => 1), _⟩ = Mod2CapProduct.cohomologyMk B n α
    congr 1; apply Subtype.ext; funext σ
    change α.1 (B.map (frontFace n 0).op σ) * 1 = α.1 σ
    rw [mul_one, show frontFace n 0 = 𝟙 ⦋n⦌ from by ext k; rfl, op_id]
    exact congrArg α.1 (ConcreteCategory.congr_hom (B.map_id (op ⦋n⦌)) σ)

private lemma cohomologyCast_refl_eq (B : SSet.{0}) {n : ℕ} (x : Mod2CapProduct.Cohomology B n) :
    cohomologyCast B rfl x = x :=
  Quotient.inductionOn' x fun α => by
    change cohomologyCast B rfl (Mod2CapProduct.cohomologyMk B n α) = Mod2CapProduct.cohomologyMk B n α
    rw [cohomologyCast_mk]; congr 1; exact Subtype.ext (cochainCast_refl B n α.1)

private lemma cup_one_left_sset (B : SSet.{0}) {n : ℕ} (x : Mod2CapProduct.Cohomology B n) :
    Mod2CapProduct.cup B (SimplicialSerre.cohomologyOne B) x = cohomologyCast B (Nat.zero_add n).symm x :=
  Quotient.inductionOn' x fun α => by
    change Mod2CapProduct.cohomologyMk B (0 + n) ⟨cochainCup B (fun _ => 1) α.1, _⟩ =
      cohomologyCast B (Nat.zero_add n).symm (Mod2CapProduct.cohomologyMk B n α)
    rw [cohomologyCast_mk]; congr 1; apply Subtype.ext; funext σ
    change (1 : ZMod 2) * α.1 (B.map (backFace 0 n).op σ) = cochainCast B (Nat.zero_add n).symm α.1 σ
    rw [one_mul]
    exact (show ∀ (M : ℕ) (h : n = M) (ι : ⦋n⦌ ⟶ ⦋M⦌) (_ : ∀ k : Fin (n + 1), (ι.toOrderHom k).1 = k.1) (s : B _⦋M⦌),
        α.1 (B.map ι.op s) = cochainCast B h α.1 s by
      rintro _ rfl ι hι s; rw [cochainCast_refl, show ι = 𝟙 ⦋n⦌ from by ext k; exact hι k, op_id, B.map_id]; rfl)
      (0 + n) (Nat.zero_add n).symm (backFace 0 n) (fun k => Nat.zero_add k.1) σ

private lemma rpGenPow_cup_add (D q₁ q₂ : ℕ) :
    Mod2CapProduct.cup (topSSet (RealProjManifold D)) (rpGenPow D q₁) (rpGenPow D q₂) = rpGenPow D (q₁ + q₂) := by
  induction q₂ with
  | zero => exact cup_one_right_sset _ (rpGenPow D q₁)
  | succ q₂ ih =>
    apply topToRing_injective _ (q₁ + (q₂ + 1))
    rw [← topToRing_mul (RealProjManifold D) (p := q₁) (q := q₂ + 1), rpGenPow_succ,
      ← topToRing_mul (RealProjManifold D) (p := q₂) (q := 1), ← mul_assoc,
      topToRing_mul (RealProjManifold D) (p := q₁) (q := q₂), ih,
      topToRing_mul (RealProjManifold D) (p := q₁ + q₂) (q := 1)]; rfl

section AbstractRP

variable {E B : SSet.{0}} {p : E ⟶ B} {D : ℕ} (T : SimplexTrivialFibration p (topSSet (RealProjManifold D)))

/-- Canonical `𝔽₂`-linear equivalence `H^r(B; 𝔽₂) ≃ₗ E_2^{r, q}` sending `b ↦ b ⊗ x^q` (`q ≤ D`). -/
def rpSerreE2Equiv (r q : ℕ) (hq : q ≤ D) :
    Mod2CapProduct.Cohomology B r ≃ₗ[ZMod 2] (serreDGA p).E 2 r q :=
  ((TensorProduct.rid (ZMod 2) (Mod2CapProduct.Cohomology B r)).symm.trans
    (TensorProduct.congr (LinearEquiv.refl (ZMod 2) _) (rpCohomologyEquivZMod2 D q hq).symm)).trans
    (serreE2Equiv T r q (rp_cohomology_finrank_le_one D q).2).symm

lemma rpSerreE2Equiv_apply (r q : ℕ) (hq : q ≤ D) (b : Mod2CapProduct.Cohomology B r) :
    rpSerreE2Equiv T r q hq b =
      (serreE2Equiv T r q (rp_cohomology_finrank_le_one D q).2).symm (b ⊗ₜ[ZMod 2] rpGenPow D q) := by
  dsimp only [rpSerreE2Equiv, LinearEquiv.trans_apply]; congr 1
  change (TensorProduct.congr (LinearEquiv.refl (ZMod 2) _) (rpCohomologyEquivZMod2 D q hq).symm)
    (b ⊗ₜ[ZMod 2] (1 : ZMod 2)) = _
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, rpCohomologyEquivZMod2_symm_apply, one_smul]

lemma rpSerreE2Equiv_zero (r : ℕ) (b : Mod2CapProduct.Cohomology B r) :
    rpSerreE2Equiv T r 0 (Nat.zero_le D) b = baseClassEr p 2 r (le_refl 2) b := by
  rw [rpSerreE2Equiv_apply, rpGenPow_zero]
  exact serreE2Equiv_symm_base T r (rp_cohomology_finrank_le_one D 0).2 b

lemma rpSerreE2Equiv_mul {r₁ q₁ r₂ q₂ : ℕ} (hq₁ : q₁ ≤ D) (hq₂ : q₂ ≤ D) (hq₁₂ : q₁ + q₂ ≤ D)
    (b₁ : Mod2CapProduct.Cohomology B r₁) (b₂ : Mod2CapProduct.Cohomology B r₂) :
    (serreDGA p).eMul 2 (rpSerreE2Equiv T r₁ q₁ hq₁ b₁) (rpSerreE2Equiv T r₂ q₂ hq₂ b₂) =
      rpSerreE2Equiv T (r₁ + r₂) (q₁ + q₂) hq₁₂ (Mod2CapProduct.cup B b₁ b₂) := by
  apply (serreE2Equiv T (r₁ + r₂) (q₁ + q₂) (rp_cohomology_finrank_le_one D _).2).injective
  rw [rpSerreE2Equiv_apply, rpSerreE2Equiv_apply, rpSerreE2Equiv_apply,
    serreE2Equiv_mul T r₁ q₁ r₂ q₂ (rp_cohomology_finrank_le_one D _).2 (rp_cohomology_finrank_le_one D _).2
      (rp_cohomology_finrank_le_one D _).2,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    tensorCup_tmul, rpGenPow_cup_add]

private lemma rpSerreE2Equiv_pageMul {r₁ q₁ r₂ q₂ : ℕ} (hq₁ : q₁ ≤ D) (hq₂ : q₂ ≤ D) (hq₁₂ : q₁ + q₂ ≤ D)
    (b₁ : Mod2CapProduct.Cohomology B r₁) (b₂ : Mod2CapProduct.Cohomology B r₂) :
    (serreDGA p).pageMul 2 (rpSerreE2Equiv T r₁ q₁ hq₁ b₁) (rpSerreE2Equiv T r₂ q₂ hq₂ b₂) =
      (serreDGA p).pageCast 2 rfl (by omega)
        (rpSerreE2Equiv T (r₁ + r₂) (q₁ + q₂) hq₁₂ (Mod2CapProduct.cup B b₁ b₂)) := by
  rw [← rpSerreE2Equiv_mul T hq₁ hq₂ hq₁₂ b₁ b₂]
  change _ = (serreDGA p).pageCast 2 rfl _ ((serreDGA p).pageCast 2 rfl _ ((serreDGA p).pageMul 2 _ _))
  rw [dga_pageCast_trans, dga_pageCast_rfl]

private lemma rpSerreE2Equiv_cast {r₁ r₂ q₁ q₂ : ℕ} (hr : r₁ = r₂) (hq : q₁ = q₂)
    (h1 : q₁ ≤ D) (h2 : q₂ ≤ D) (b₁ : Mod2CapProduct.Cohomology B r₁) (b₂ : Mod2CapProduct.Cohomology B r₂)
    (hb : cohomologyCast B hr b₁ = b₂) :
    (serreDGA p).pageCast 2 hr (by omega) (rpSerreE2Equiv T r₁ q₁ h1 b₁) = rpSerreE2Equiv T r₂ q₂ h2 b₂ := by
  subst hr; subst hq; rw [dga_pageCast_rfl]; exact congrArg _ (by rwa [cohomologyCast_refl_eq] at hb)

private lemma rpSerre_d2_x {w₂ : Mod2CapProduct.Cohomology B 2} (h1 : 1 ≤ D)
    (hd2 : (serreDGA p).diff 2 0 1 ((serreE2Equiv T 0 1 (rp_cohomology_finrank_le_one D 1).2).symm
        (SimplicialSerre.cohomologyOne B ⊗ₜ[ZMod 2] rpGen D)) =
      (serreE2Equiv T 2 0 (rp_cohomology_finrank_le_one D 0).2).symm
        (w₂ ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne _)) :
    (serreDGA p).diff 2 0 (0 + 1) (rpSerreE2Equiv T 0 1 h1 (SimplicialSerre.cohomologyOne B)) =
      rpSerreE2Equiv T 2 0 (Nat.zero_le D) w₂ := by
  have hrp1 : rpGenPow D 1 = rpGen D := by
    rw [rpGenPow_succ, rpGenPow_zero]; exact (cup_one_left_sset _ (rpGen D)).trans (by rfl)
  rw [rpSerreE2Equiv_apply, rpSerreE2Equiv_apply, rpGenPow_zero, hrp1]; exact hd2

/-- Multiplicative `d_2` on even fiber rows: `d_2(b ⊗ x^{2j}) = 0`. -/
theorem rpSerre_d2_even {w₂ : Mod2CapProduct.Cohomology B 2}
    (hd2 : (serreDGA p).diff 2 0 1 ((serreE2Equiv T 0 1 (rp_cohomology_finrank_le_one D 1).2).symm
        (SimplicialSerre.cohomologyOne B ⊗ₜ[ZMod 2] rpGen D)) =
      (serreE2Equiv T 2 0 (rp_cohomology_finrank_le_one D 0).2).symm
        (w₂ ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne _))
    (r q : ℕ) (hq : q ≤ D) (heven : q % 2 = 0) (b : Mod2CapProduct.Cohomology B r) :
    (serreDGA p).diff 2 r (r + q) (rpSerreE2Equiv T r q hq b) = 0 := by
  let oneB := SimplicialSerre.cohomologyOne B
  have h11 : Mod2CapProduct.cup B oneB oneB = oneB := cup_one_right_sset B oneB
  have h1w : Mod2CapProduct.cup B oneB w₂ = w₂ := (cup_one_left_sset B w₂).trans rfl
  have hw1 : Mod2CapProduct.cup B w₂ oneB = w₂ := cup_one_right_sset B w₂
  have hfib : ∀ (j : ℕ) (hj : 2 * j ≤ D), (serreDGA p).diff 2 0 (0 + 2 * j) (rpSerreE2Equiv T 0 (2 * j) hj oneB) = 0 := by
    intro j; induction j with
    | zero => intro hj; rw [rpSerreE2Equiv_zero]; exact baseClassEr_diff_zero p 2 0 (le_refl 2) oneB
    | succ j ih =>
      intro hj
      have h1 : rpSerreE2Equiv T 0 (2 * j + 1) (by omega) oneB =
          (serreDGA p).pageCast 2 rfl (by omega)
            ((serreDGA p).pageMul 2 (rpSerreE2Equiv T 0 (2 * j) (by omega) oneB) (rpSerreE2Equiv T 0 1 (by omega) oneB)) := by
        rw [rpSerreE2Equiv_pageMul T (by omega) (by omega) (by omega), h11, dga_pageCast_trans, dga_pageCast_rfl]
      have hd_odd : (serreDGA p).diff 2 0 (0 + (2 * j + 1)) (rpSerreE2Equiv T 0 (2 * j + 1) (by omega) oneB) =
          (serreDGA p).pageCast 2 rfl (by omega) (rpSerreE2Equiv T 2 (2 * j) (by omega) w₂) := by
        rw [h1, dga_pageCast_diff, dga_diff_pageMul_zero_left _ (ih (by omega)), rpSerre_d2_x T (by omega) hd2,
          rpSerreE2Equiv_pageMul T (by omega) (Nat.zero_le _) (by omega), h1w, dga_pageCast_trans, dga_pageCast_trans]; rfl
      have h2 : rpSerreE2Equiv T 0 (2 * (j + 1)) hj oneB =
          (serreDGA p).pageCast 2 rfl (by omega)
            ((serreDGA p).pageMul 2 (rpSerreE2Equiv T 0 (2 * j + 1) (by omega) oneB) (rpSerreE2Equiv T 0 1 (by omega) oneB)) := by
        rw [rpSerreE2Equiv_pageMul T (by omega) (by omega) (by omega), h11, dga_pageCast_trans,
          rpSerreE2Equiv_cast T rfl (by omega : (2 * j + 1) + 1 = 2 * (j + 1)) (by omega) hj oneB oneB (cohomologyCast_refl_eq B oneB)]
      rw [h2]; refine dga_pageCast_diff_eq_zero _ _ _ (dga_diff_pageMul_cancel _
        (z := (serreDGA p).pageCast 2 rfl (by omega) (rpSerreE2Equiv T 2 (2 * j + 1) (by omega) w₂)) ?_ ?_)
      · rw [hd_odd, dga_pageMul_pageCast_left, rpSerreE2Equiv_pageMul T (by omega) (by omega) (by omega), hw1,
          dga_pageCast_trans, dga_pageCast_trans]
      · rw [rpSerre_d2_x T (by omega) hd2, rpSerreE2Equiv_pageMul T (by omega) (Nat.zero_le _) (by omega), h1w, dga_pageCast_trans]
  obtain ⟨j, rfl⟩ : ∃ j, q = 2 * j := ⟨q / 2, by omega⟩
  have hmul_zero : (serreDGA p).diff 2 (r + 0) (r + 0 + (0 + 2 * j))
      ((serreDGA p).pageMul 2 (rpSerreE2Equiv T r 0 (Nat.zero_le D) b) (rpSerreE2Equiv T 0 (2 * j) hq oneB)) = 0 :=
    dga_diff_pageMul_zero_both (serreDGA p) (dga_diff_zero_of_lt (serreDGA p) (by omega) _) (hfib j hq)
  have hpm := rpSerreE2Equiv_pageMul T (r₁ := r) (q₁ := 0) (r₂ := 0) (q₂ := 2 * j) (Nat.zero_le D) hq (by omega) b oneB
  have hfac : rpSerreE2Equiv T r (2 * j) hq b =
      (serreDGA p).pageCast 2 (Nat.add_zero r) (by omega : r + 0 + (0 + 2 * j) = r + 2 * j)
        ((serreDGA p).pageMul 2 (rpSerreE2Equiv T r 0 (Nat.zero_le D) b) (rpSerreE2Equiv T 0 (2 * j) hq oneB)) := by
    rw [hpm, cup_one_right_sset, dga_pageCast_trans]
    exact (rpSerreE2Equiv_cast T (Nat.add_zero r) (Nat.zero_add (2 * j)) (by omega) hq b b (cohomologyCast_refl_eq B b)).symm
  rw [hfac]
  exact dga_pageCast_diff_eq_zero (serreDGA p) (Nat.add_zero r) (by omega : r + 0 + (0 + 2 * j) = r + 2 * j) hmul_zero

/-- Multiplicative `d_2` on odd fiber rows: `d_2(b ⊗ x^{2j+1}) = (b ⌣ w₂) ⊗ x^{2j}`. -/
theorem rpSerre_d2_odd {w₂ : Mod2CapProduct.Cohomology B 2}
    (hd2 : (serreDGA p).diff 2 0 1 ((serreE2Equiv T 0 1 (rp_cohomology_finrank_le_one D 1).2).symm
        (SimplicialSerre.cohomologyOne B ⊗ₜ[ZMod 2] rpGen D)) =
      (serreE2Equiv T 2 0 (rp_cohomology_finrank_le_one D 0).2).symm
        (w₂ ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne _))
    (r j : ℕ) (hj : 2 * j + 1 ≤ D) (b : Mod2CapProduct.Cohomology B r) :
    (serreDGA p).dPage 2 r (2 * j + 1) (by omega) (rpSerreE2Equiv T r (2 * j + 1) hj b) =
      rpSerreE2Equiv T (r + 2) (2 * j) (by omega) (Mod2CapProduct.cup B b w₂) := by
  let oneB := SimplicialSerre.cohomologyOne B
  have hfac : rpSerreE2Equiv T r (2 * j + 1) hj b =
      (serreDGA p).pageCast 2 rfl (by omega : r + 2 * j + (0 + 1) = r + (2 * j + 1))
        ((serreDGA p).pageMul 2 (rpSerreE2Equiv T r (2 * j) (by omega) b) (rpSerreE2Equiv T 0 1 (by omega) oneB)) := by
    rw [rpSerreE2Equiv_pageMul T (by omega) (by omega) (by omega), cup_one_right_sset, dga_pageCast_trans, dga_pageCast_rfl]; rfl
  unfold FilteredMod2DGA.dPage; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hfac, dga_pageCast_diff, dga_diff_pageMul_zero_left _ (rpSerre_d2_even T hd2 r (2 * j) (by omega) (by omega) b),
    rpSerre_d2_x T (by omega) hd2, rpSerreE2Equiv_pageMul T (by omega) (Nat.zero_le D) (by omega),
    dga_pageCast_trans, dga_pageCast_trans, dga_pageCast_trans, dga_pageCast_rfl]; rfl

/-- Odd rows vanish on `E_3` whenever cup product with `w₂` is injective on `H^r(B)`. -/
theorem rpSerre_E3_odd_subsingleton {w₂ : Mod2CapProduct.Cohomology B 2}
    (hd2 : (serreDGA p).diff 2 0 1 ((serreE2Equiv T 0 1 (rp_cohomology_finrank_le_one D 1).2).symm
        (SimplicialSerre.cohomologyOne B ⊗ₜ[ZMod 2] rpGen D)) =
      (serreE2Equiv T 2 0 (rp_cohomology_finrank_le_one D 0).2).symm
        (w₂ ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne _))
    (r j : ℕ) (hj : 2 * j + 1 ≤ D) (hinj_w2 : Function.Injective (fun b : Mod2CapProduct.Cohomology B r => Mod2CapProduct.cup B b w₂)) :
    Subsingleton ((serreDGA p).E 3 r (2 * j + 1)) := by
  have hinj : Function.Injective ((serreDGA p).diff 2 r (r + (2 * j + 1))) := fun x₁ x₂ h => by
    obtain ⟨b₁, rfl⟩ := (rpSerreE2Equiv T r (2 * j + 1) hj).surjective x₁
    obtain ⟨b₂, rfl⟩ := (rpSerreE2Equiv T r (2 * j + 1) hj).surjective x₂
    have hd : (serreDGA p).dPage 2 r (2 * j + 1) (by omega) (rpSerreE2Equiv T r (2 * j + 1) hj b₁) =
        (serreDGA p).dPage 2 r (2 * j + 1) (by omega) (rpSerreE2Equiv T r (2 * j + 1) hj b₂) :=
      congrArg ((serreDGA p).pageCast 2 rfl _) h
    rw [rpSerre_d2_odd T hd2, rpSerre_d2_odd T hd2] at hd
    rw [hinj_w2 ((rpSerreE2Equiv T (r + 2) (2 * j) (by omega)).injective hd)]
  let _ : Subsingleton (LinearMap.ker ((serreDGA p).diff 2 r (r + (2 * j + 1)))) :=
    ⟨fun ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ => Subtype.ext (hinj (h₁.trans h₂.symm))⟩
  exact ((serreDGA p).pageSuccEquiv 2 r (r + (2 * j + 1))).toEquiv.subsingleton

/-- Canonical surjective quotient map `H^r(B; 𝔽₂) →ₗ E_3^{r, q}` on every even fiber row `q ≤ D`. -/
def rpSerreE3EvenMap {w₂ : Mod2CapProduct.Cohomology B 2}
    (hd2 : (serreDGA p).diff 2 0 1 ((serreE2Equiv T 0 1 (rp_cohomology_finrank_le_one D 1).2).symm
        (SimplicialSerre.cohomologyOne B ⊗ₜ[ZMod 2] rpGen D)) =
      (serreE2Equiv T 2 0 (rp_cohomology_finrank_le_one D 0).2).symm
        (w₂ ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne _))
    (r q : ℕ) (hq : q ≤ D) (heven : q % 2 = 0) :
    Mod2CapProduct.Cohomology B r →ₗ[ZMod 2] (serreDGA p).E 3 r q :=
  ((serreDGA p).pageSuccEquiv 2 r (r + q)).symm.toLinearMap.comp
    ((Submodule.comap (LinearMap.ker ((serreDGA p).diff 2 r (r + q))).subtype ((serreDGA p).incomingRange 2 r (r + q))).mkQ.comp
      ((rpSerreE2Equiv T r q hq).toLinearMap.codRestrict _ fun b => rpSerre_d2_even T hd2 r q hq heven b))

lemma rpSerreE3EvenMap_surjective {w₂ : Mod2CapProduct.Cohomology B 2}
    (hd2 : (serreDGA p).diff 2 0 1 ((serreE2Equiv T 0 1 (rp_cohomology_finrank_le_one D 1).2).symm
        (SimplicialSerre.cohomologyOne B ⊗ₜ[ZMod 2] rpGen D)) =
      (serreE2Equiv T 2 0 (rp_cohomology_finrank_le_one D 0).2).symm
        (w₂ ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne _))
    (r q : ℕ) (hq : q ≤ D) (heven : q % 2 = 0) : Function.Surjective (rpSerreE3EvenMap T hd2 r q hq heven) := fun z => by
  obtain ⟨⟨y, _⟩, hyz⟩ := Quotient.exists_rep ((serreDGA p).pageSuccEquiv 2 r (r + q) z)
  obtain ⟨b, rfl⟩ := (rpSerreE2Equiv T r q hq).surjective y
  exact ⟨b, ((serreDGA p).pageSuccEquiv 2 r (r + q)).injective (by
    change (serreDGA p).pageSuccEquiv 2 r (r + q) (((serreDGA p).pageSuccEquiv 2 r (r + q)).symm _) = _
    rw [LinearEquiv.apply_symm_apply]; exact hyz)⟩

lemma rpSerreE3EvenMap_zero {w₂ : Mod2CapProduct.Cohomology B 2}
    (hd2 : (serreDGA p).diff 2 0 1 ((serreE2Equiv T 0 1 (rp_cohomology_finrank_le_one D 1).2).symm
        (SimplicialSerre.cohomologyOne B ⊗ₜ[ZMod 2] rpGen D)) =
      (serreE2Equiv T 2 0 (rp_cohomology_finrank_le_one D 0).2).symm
        (w₂ ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne _))
    (r : ℕ) (b : Mod2CapProduct.Cohomology B r) :
    rpSerreE3EvenMap T hd2 r 0 (Nat.zero_le D) rfl b = baseClassEr p 3 r (by omega) b := by
  apply ((serreDGA p).pageSuccEquiv 2 r r).injective
  have hL : (serreDGA p).pageSuccEquiv 2 r r (rpSerreE3EvenMap T hd2 r 0 (Nat.zero_le D) rfl b) =
      (Submodule.comap (LinearMap.ker ((serreDGA p).diff 2 r r)).subtype ((serreDGA p).incomingRange 2 r r)).mkQ
        ⟨rpSerreE2Equiv T r 0 (Nat.zero_le D) b, rpSerre_d2_even T hd2 r 0 (Nat.zero_le D) rfl b⟩ :=
    LinearEquiv.apply_symm_apply _ _
  rw [hL, pageSuccEquiv_baseClassEr p 2 r (le_refl 2) b]
  congr 1; exact Subtype.ext (rpSerreE2Equiv_zero T r b)

lemma rpSerreE3EvenMap_eq_zero_iff {w₂ : Mod2CapProduct.Cohomology B 2}
    (hd2 : (serreDGA p).diff 2 0 1 ((serreE2Equiv T 0 1 (rp_cohomology_finrank_le_one D 1).2).symm
        (SimplicialSerre.cohomologyOne B ⊗ₜ[ZMod 2] rpGen D)) =
      (serreE2Equiv T 2 0 (rp_cohomology_finrank_le_one D 0).2).symm
        (w₂ ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne _))
    (r q : ℕ) (hq1 : q + 1 ≤ D) (heven : q % 2 = 0) (b : Mod2CapProduct.Cohomology B r) :
    rpSerreE3EvenMap T hd2 r q (by omega) heven b = 0 ↔
      if hr : 2 ≤ r then
        ∃ a : Mod2CapProduct.Cohomology B (r - 2), cohomologyCast B (Nat.sub_add_cancel hr) (Mod2CapProduct.cup B a w₂) = b
      else b = 0 := by
  have hiff : rpSerreE3EvenMap T hd2 r q (by omega) heven b = 0 ↔
      rpSerreE2Equiv T r q (by omega) b ∈ (serreDGA p).incomingRange 2 r (r + q) := by
    change ((serreDGA p).pageSuccEquiv 2 r (r + q)).symm _ = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff]
    change (Submodule.comap (LinearMap.ker ((serreDGA p).diff 2 r (r + q))).subtype
      ((serreDGA p).incomingRange 2 r (r + q))).mkQ ⟨rpSerreE2Equiv T r q (by omega) b, _⟩ = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl
  rw [hiff]; unfold FilteredMod2DGA.incomingRange
  by_cases hr : 2 ≤ r
  · rw [dif_pos hr, dif_pos ⟨hr, by omega⟩]
    obtain ⟨j, rfl⟩ : ∃ j, q = 2 * j := ⟨q / 2, by omega⟩
    have hnat : ∀ {r₁ r₂ : ℕ} (h : r₁ = r₂) (x : Mod2CapProduct.Cohomology B r₁),
        (serreDGA p).pageCast 2 h (by omega) (rpSerreE2Equiv T r₁ (2 * j) (by omega) x) =
          rpSerreE2Equiv T r₂ (2 * j) (by omega) (cohomologyCast B h x) := fun h x =>
      rpSerreE2Equiv_cast T h rfl (by omega) (by omega) x _ rfl
    constructor
    · rintro ⟨y, hy⟩
      have hcast_eq : r - 2 + (2 * j + 1) = r + 2 * j - 1 := by omega
      obtain ⟨a, ha⟩ := (rpSerreE2Equiv T (r - 2) (2 * j + 1) hq1).surjective ((serreDGA p).pageCast 2 rfl hcast_eq.symm y)
      refine ⟨a, ?_⟩
      have hy' : y = (serreDGA p).pageCast 2 rfl hcast_eq (rpSerreE2Equiv T (r - 2) (2 * j + 1) hq1 a) := by
        rw [ha, dga_pageCast_trans, dga_pageCast_rfl]
      rw [hy'] at hy; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hy
      rw [dga_pageCast_diff, dga_pageCast_trans] at hy
      have hd := rpSerre_d2_odd T hd2 (r - 2) j hq1 a
      unfold FilteredMod2DGA.dPage at hd; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hd
      have hEq : (serreDGA p).pageCast 2 (Nat.sub_add_cancel hr) (by omega)
          (rpSerreE2Equiv T (r - 2 + 2) (2 * j) (by omega) (Mod2CapProduct.cup B a w₂)) =
          rpSerreE2Equiv T r (2 * j) (by omega) b := by rw [← hd, dga_pageCast_trans]; exact hy
      rw [hnat (Nat.sub_add_cancel hr)] at hEq
      exact (rpSerreE2Equiv T r (2 * j) (by omega)).injective hEq
    · rintro ⟨a, rfl⟩
      refine ⟨(serreDGA p).pageCast 2 rfl (by omega) (rpSerreE2Equiv T (r - 2) (2 * j + 1) hq1 a), ?_⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [dga_pageCast_diff, dga_pageCast_trans]
      have hd := rpSerre_d2_odd T hd2 (r - 2) j hq1 a
      unfold FilteredMod2DGA.dPage at hd; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hd
      rw [← hnat (Nat.sub_add_cancel hr), ← hd, dga_pageCast_trans]
  · rw [dif_neg hr, dif_neg (fun h => hr h.1), Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]

lemma rpSerreE3EvenMap_mul {w₂ : Mod2CapProduct.Cohomology B 2}
    (hd2 : (serreDGA p).diff 2 0 1 ((serreE2Equiv T 0 1 (rp_cohomology_finrank_le_one D 1).2).symm
        (SimplicialSerre.cohomologyOne B ⊗ₜ[ZMod 2] rpGen D)) =
      (serreE2Equiv T 2 0 (rp_cohomology_finrank_le_one D 0).2).symm
        (w₂ ⊗ₜ[ZMod 2] SimplicialSerre.cohomologyOne _))
    {r₁ q₁ r₂ q₂ : ℕ} (hq₁ : q₁ ≤ D) (he₁ : q₁ % 2 = 0) (hq₂ : q₂ ≤ D) (he₂ : q₂ % 2 = 0) (hq₁₂ : q₁ + q₂ ≤ D)
    (b₁ : Mod2CapProduct.Cohomology B r₁) (b₂ : Mod2CapProduct.Cohomology B r₂) :
    (serreDGA p).eMul 3 (rpSerreE3EvenMap T hd2 r₁ q₁ hq₁ he₁ b₁) (rpSerreE3EvenMap T hd2 r₂ q₂ hq₂ he₂ b₂) =
      rpSerreE3EvenMap T hd2 (r₁ + r₂) (q₁ + q₂) hq₁₂ (by omega) (Mod2CapProduct.cup B b₁ b₂) := by
  apply ((serreDGA p).pageSuccEquiv 2 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))).injective
  have h1 : (serreDGA p).pageSuccEquiv 2 r₁ (r₁ + q₁) (rpSerreE3EvenMap T hd2 r₁ q₁ hq₁ he₁ b₁) =
      (Submodule.comap _ ((serreDGA p).incomingRange 2 r₁ (r₁ + q₁))).mkQ ⟨rpSerreE2Equiv T r₁ q₁ hq₁ b₁, rpSerre_d2_even T hd2 r₁ q₁ hq₁ he₁ b₁⟩ :=
    LinearEquiv.apply_symm_apply _ _
  have h2 : (serreDGA p).pageSuccEquiv 2 r₂ (r₂ + q₂) (rpSerreE3EvenMap T hd2 r₂ q₂ hq₂ he₂ b₂) =
      (Submodule.comap _ ((serreDGA p).incomingRange 2 r₂ (r₂ + q₂))).mkQ ⟨rpSerreE2Equiv T r₂ q₂ hq₂ b₂, rpSerre_d2_even T hd2 r₂ q₂ hq₂ he₂ b₂⟩ :=
    LinearEquiv.apply_symm_apply _ _
  have h3 : (serreDGA p).pageSuccEquiv 2 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂))
      (rpSerreE3EvenMap T hd2 (r₁ + r₂) (q₁ + q₂) hq₁₂ (by omega) (Mod2CapProduct.cup B b₁ b₂)) =
      (Submodule.comap _ ((serreDGA p).incomingRange 2 (r₁ + r₂) ((r₁ + r₂) + (q₁ + q₂)))).mkQ
        ⟨rpSerreE2Equiv T (r₁ + r₂) (q₁ + q₂) hq₁₂ (Mod2CapProduct.cup B b₁ b₂), _⟩ :=
    LinearEquiv.apply_symm_apply _ _
  rw [dga_pageSuccEquiv_eMul (serreDGA p) 2 _ _ _ _ _ _ h1 h2, h3]
  congr 1; exact Subtype.ext (rpSerreE2Equiv_mul T hq₁ hq₂ hq₁₂ b₁ b₂)

end AbstractRP

/-! ### 3. Specialization to `BSpin(k, N, m) → Gr̃_k(ℝ^N)` -/

lemma bSpinFiberDim_ge_seven {k m : ℕ} (hk : 8 ≤ k) : 7 ≤ bSpinFiberDim k m := by
  have h8 : 8 ≤ 2 ^ k := le_trans (by decide : 8 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by omega) hk)
  have h1 : 8 ≤ (m + 1) * 2 ^ k := by nlinarith
  unfold bSpinFiberDim; omega

/-- All odd rows vanish on `E_3` for `BSpin(k, N, m) → Gr̃_k(ℝ^N)` (`2 ≤ k`, `k + 4 ≤ N`). -/
theorem bSpin_E3_odd_subsingleton {k N m : ℕ} (hk : 2 ≤ k) (hN : k + 4 ≤ N) (r j : ℕ)
    (hj : 2 * j + 1 ≤ bSpinFiberDim k m) (hr : r + 2 < N - k - 1) :
    Subsingleton ((serreDGA (topSSetMap (spinToOriented k N m).toFun)).E 3 r (2 * j + 1)) :=
  rpSerre_E3_odd_subsingleton (bSpinTrivialFibration k N m (by omega))
    (bSpin_d2_x_eq_w2_and_w2_zero hk hN).1 r j hj (oriented_cup_w2_injective hk hr)

/-- Vanishing of `E_3^{1, q}` and `E_3^{2, q}` on all even rows `q ≤ 6` (`8 ≤ k`, `k + 10 ≤ N`). -/
theorem bSpin_E3_even_col12_subsingleton {k N m : ℕ} (hk : 8 ≤ k) (hN : k + 10 ≤ N)
    (q : ℕ) (hq : q ≤ 6) (heven : q % 2 = 0) :
    Subsingleton ((serreDGA (topSSetMap (spinToOriented k N m).toFun)).E 3 1 q) ∧
    Subsingleton ((serreDGA (topSSetMap (spinToOriented k N m).toFun)).E 3 2 q) := by
  let T := bSpinTrivialFibration k N m (by omega : 1 ≤ k)
  have hd2 := (bSpin_d2_x_eq_w2_and_w2_zero (m := m) (by omega : 2 ≤ k) (by omega : k + 4 ≤ N)).1
  have hD : q + 1 ≤ bSpinFiberDim k m := le_trans (by omega) (bSpinFiberDim_ge_seven hk)
  have hcl := oriented_mod_w2_classif hk hN
  refine ⟨⟨fun x y => ?_⟩, ⟨fun x y => ?_⟩⟩
  · have hz : ∀ z : (serreDGA _).E 3 1 q, z = 0 := fun z => by
      obtain ⟨b, rfl⟩ := rpSerreE3EvenMap_surjective T hd2 1 q (by omega) heven z
      exact (congrArg (rpSerreE3EvenMap T hd2 1 q (by omega) heven) (hcl.1 b)).trans (map_zero _)
    rw [hz x, hz y]
  · have hz : ∀ z : (serreDGA _).E 3 2 q, z = 0 := fun z => by
      obtain ⟨b, rfl⟩ := rpSerreE3EvenMap_surjective T hd2 2 q (by omega) heven z
      rw [rpSerreE3EvenMap_eq_zero_iff T hd2 2 q hD heven b, dif_pos (le_refl 2)]
      obtain ⟨a, ha⟩ := hcl.2.1 b; exact ⟨a, (cohomologyCast_refl_eq _ _).trans ha⟩
    rw [hz x, hz y]

/-- Concrete non-vacuous sanity check on `BSpin(8, 18, 8)`: `E_3^{0, 1} = 0`, `E_3^{2, 0} = 0`,
and `[w₃ w₅] ≠ 0` in `E_3^{8, 0}`. -/
theorem bSpinSerreE3_sanity :
    Subsingleton ((serreDGA (topSSetMap (spinToOriented 8 18 8).toFun)).E 3 0 1) ∧
    Subsingleton ((serreDGA (topSSetMap (spinToOriented 8 18 8).toFun)).E 3 2 0) ∧
    baseClassEr (topSSetMap (spinToOriented 8 18 8).toFun) 3 8 (by omega)
      (Mod2CapProduct.cup (topSSet (OrientedGrassmannian 8 18)) (orientedSWClass 8 18 3) (orientedSWClass 8 18 5)) ≠ 0 := by
  let T := bSpinTrivialFibration 8 18 8 (by omega)
  have hd2 := (bSpin_d2_x_eq_w2_and_w2_zero (k := 8) (N := 18) (m := 8) (by omega) (by omega)).1
  refine ⟨bSpin_E3_odd_subsingleton (by omega) (by omega) 0 0 (by have := bSpinFiberDim_ge_seven (k := 8) (m := 8) (by omega); omega) (by omega),
    (bSpin_E3_even_col12_subsingleton (by omega) (by omega) 0 (by omega) rfl).2, fun h0 => ?_⟩
  let w35 : Mod2CapProduct.Cohomology (topSSet (orientedStructure 8 18).B) 8 :=
    Mod2CapProduct.cup (topSSet (OrientedGrassmannian 8 18)) (orientedSWClass 8 18 3) (orientedSWClass 8 18 5)
  have h0' : rpSerreE3EvenMap T hd2 8 0 (Nat.zero_le _) rfl w35 = 0 := (rpSerreE3EvenMap_zero T hd2 8 w35).trans h0
  rw [rpSerreE3EvenMap_eq_zero_iff T hd2 8 0
    (by have := bSpinFiberDim_ge_seven (k := 8) (m := 8) (by omega); omega) rfl, dif_pos (by omega)] at h0'
  rcases h0' with ⟨a, ha⟩
  exact (oriented_not_mem_w2_mul (k := 8) (N := 18) (by omega) (by omega)).2.2.2.2.2 a ((cohomologyCast_refl_eq _ _).symm.trans ha)

end SymmetryPhysics.Topology.GeometricBordism.BSpinCohomology
