/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.KoszulSpectralSequence

/-!
# Multiplicative Page Algebra and Transgressive Generators for Filtered Mod-2 DGAs

Algebraic page machinery bridging `FilteredMod2DGA` and `KoszulSpectralSequence`:

1. **Base projections (`baseProj`):** canonical quotient map `E_2^{p, 0} →ₗ E_r^{p, 0}` (`r ≥ 2`),
   multiplicativity `baseProj_mul`, and `dPage_eMul` (Leibniz rule in Serre `(p, q)` bidegrees).
2. **`SuccLift` and `PageAlgLaws`:** compatibility of `C.eMul r` with `pageSuccEquiv`, proving
   by induction on `r ≥ 2` that `HomogE C r` is a commutative monoid whenever `E_2 ≃ B ⊗ F` is
   multiplicative.
3. **`TransgressiveSystem` and `extProdDeg`:** squarefree products `∏_{i ∈ S} genPage ht r i`
   on page `r` and their exact Koszul differential `dPage_extProdDeg`.
-/

noncomputable section

universe u v

namespace SymmetryPhysics.Topology.GeometricBordism.BorelSS

open FilteredDGASS
open scoped BigOperators TensorProduct

/-! ### 1. Base Projections, `SuccLift`, and Multiplicative Structure on `E_r` (`r ≥ 2`) -/

section PageAlgebra

variable (C : FilteredMod2DGA.{v})

private lemma Z_base_eq (r p : ℕ) (hr : 2 ≤ r) : C.Z r p (p + 0) = C.Z 2 p (p + 0) := by
  rw [C.Z_eq_ZInf (by omega), C.Z_eq_ZInf (by omega)]

private lemma denom_base_le (r p : ℕ) (hr : 2 ≤ r) : C.denom 2 p (p + 0) ≤ C.denom r p (p + 0) := by
  cases r with
  | zero => omega
  | succ k =>
    intro x hx; rcases Submodule.mem_sup.mp hx with ⟨u, hu, b, hb, rfl⟩
    rw [C.eq_zero_of_mem_F_of_lt (by omega) hu.1, zero_add]
    exact Submodule.mem_sup_right (C.B_monotone_r (show 1 ≤ k by omega) p (p + 0) hb)

/-- Canonical base projection `E_2^{p, 0} →ₗ E_r^{p, 0}` for `r ≥ 2`. -/
def baseProj (r p : ℕ) (hr : 2 ≤ r) : C.E 2 p 0 →ₗ[ZMod 2] C.E r p 0 :=
  Submodule.mapQ (C.denomInZ 2 p (p + 0)) (C.denomInZ r p (p + 0))
    (LinearEquiv.ofEq _ _ (Z_base_eq C r p hr).symm).toLinearMap
    (fun _ hx => denom_base_le C r p hr hx)

@[simp] lemma baseProj_mk (r p : ℕ) (hr : 2 ≤ r) (z : C.Z 2 p (p + 0)) :
    baseProj C r p hr (C.pageMk 2 p (p + 0) z) =
      C.pageMk r p (p + 0) ⟨z.1, (Z_base_eq C r p hr).symm ▸ z.2⟩ := rfl

lemma baseProj_two (p : ℕ) (x : C.E 2 p 0) : baseProj C 2 p (le_refl 2) x = x := by
  refine Quotient.inductionOn' x fun _ => rfl

lemma baseProj_mul (r : ℕ) (hr : 2 ≤ r) {p₁ p₂ : ℕ} (x : C.E 2 p₁ 0) (y : C.E 2 p₂ 0) :
    baseProj C r (p₁ + p₂) hr (C.eMul 2 x y) = C.eMul r (baseProj C r p₁ hr x) (baseProj C r p₂ hr y) := by
  refine Quotient.inductionOn' x fun a => Quotient.inductionOn' y fun b => ?_
  change baseProj C r (p₁ + p₂) hr (C.eMul 2 (C.pageMk 2 p₁ (p₁ + 0) a) (C.pageMk 2 p₂ (p₂ + 0) b)) =
    C.eMul r (baseProj C r p₁ hr (C.pageMk 2 p₁ (p₁ + 0) a)) (baseProj C r p₂ hr (C.pageMk 2 p₂ (p₂ + 0) b))
  simp only [FilteredMod2DGA.eMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_coe, FilteredMod2DGA.pageMul_mk, FilteredMod2DGA.pageCast_mk, baseProj_mk]

private lemma pageCast_trans (r : ℕ) {p₁ n₁ p₂ n₂ p₃ n₃ : ℕ}
    (hp₁ : p₁ = p₂) (hn₁ : n₁ = n₂) (hp₂ : p₂ = p₃) (hn₂ : n₂ = n₃) (u : C.Page r p₁ n₁) :
    C.pageCast r hp₂ hn₂ (C.pageCast r hp₁ hn₁ u) = C.pageCast r (hp₁.trans hp₂) (hn₁.trans hn₂) u := by
  subst hp₁; subst hn₁; subst hp₂; subst hn₂; rfl

/-- Leibniz rule for `C.dPage` and `C.eMul` in Serre `(p, q)` bidegrees. -/
lemma dPage_eMul (r : ℕ) {p₁ q₁ p₂ q₂ : ℕ} (hr : r ≤ q₁ + q₂ + 1)
    (x : C.E r p₁ q₁) (y : C.E r p₂ q₂) :
    C.dPage r (p₁ + p₂) (q₁ + q₂) hr (C.eMul r x y) =
      (if h₁ : r ≤ q₁ + 1 then bidegCast (E := C.E r) (by omega) (by omega)
        (C.eMul r (C.dPage r p₁ q₁ h₁ x) y) else 0) +
      (if h₂ : r ≤ q₂ + 1 then bidegCast (E := C.E r) (by omega) (by omega)
        (C.eMul r x (C.dPage r p₂ q₂ h₂ y)) else 0) := by
  have hcast : ∀ {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (u : C.E r a₁ b₁),
      bidegCast (E := C.E r) ha hb u = C.pageCast r ha (by omega : a₁ + b₁ = a₂ + b₂) u := by
    rintro _ _ _ _ rfl rfl _; rfl
  refine Quotient.inductionOn' x fun a => Quotient.inductionOn' y fun b => ?_
  change C.pageCast r rfl _ (C.diff r (p₁ + p₂) _ (C.pageCast r rfl _
    (C.pageMul r (C.pageMk r p₁ (p₁ + q₁) a) (C.pageMk r p₂ (p₂ + q₂) b)))) =
    (if h₁ : r ≤ q₁ + 1 then bidegCast (E := C.E r) (by omega) (by omega)
      (C.eMul r (C.dPage r p₁ q₁ h₁ (C.pageMk r p₁ (p₁ + q₁) a)) (C.pageMk r p₂ (p₂ + q₂) b)) else 0) +
    (if h₂ : r ≤ q₂ + 1 then bidegCast (E := C.E r) (by omega) (by omega)
      (C.eMul r (C.pageMk r p₁ (p₁ + q₁) a) (C.dPage r p₂ q₂ h₂ (C.pageMk r p₂ (p₂ + q₂) b))) else 0)
  have h1 : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : C.Page r (p₁ + p₂) n₁),
      C.diff r (p₁ + p₂) n₂ (C.pageCast r rfl h u) = C.pageCast r rfl (congrArg (· + 1) h) (C.diff r (p₁ + p₂) n₁ u) := by
    rintro _ _ rfl _; rfl
  rw [h1, C.diff_pageMul r, map_add, map_add]
  congr 1
  · split_ifs with h₁
    · rw [hcast]; simp only [FilteredMod2DGA.dPage, FilteredMod2DGA.eMul, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.comp_apply, LinearEquiv.coe_coe, FilteredMod2DGA.diff_mk, FilteredMod2DGA.pageMul_mk, FilteredMod2DGA.pageCast_mk]
      congr 1; apply Subtype.ext
      change C.castA _ (C.castA _ (C.castA _ (C.mul (C.d _ a.1) b.1))) = C.castA _ (C.castA _ (C.mul (C.castA _ (C.d _ a.1)) b.1))
      have hm : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : C.A m₁), C.mul (C.castA h u) b.1 = C.castA (congrArg (· + _) h) (C.mul u b.1) := by rintro _ _ rfl _; rfl
      rw [hm, C.castA_trans, C.castA_trans, C.castA_trans, C.castA_trans]
    · simp only [FilteredMod2DGA.diff_mk, FilteredMod2DGA.pageMul_mk, FilteredMod2DGA.pageCast_mk]
      have hd0 : C.d (p₁ + q₁) a.1 = 0 := C.eq_zero_of_mem_F_of_lt (by omega) a.2.2
      rw [C.pageMk_eq_zero_iff]; simp [hd0]
  · split_ifs with h₂
    · rw [hcast]; simp only [FilteredMod2DGA.dPage, FilteredMod2DGA.eMul, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.comp_apply, LinearEquiv.coe_coe, FilteredMod2DGA.diff_mk, FilteredMod2DGA.pageMul_mk, pageCast_trans]
      erw [FilteredMod2DGA.pageCast_mk]; rw [FilteredMod2DGA.pageCast_mk, FilteredMod2DGA.pageMul_mk, FilteredMod2DGA.pageCast_mk]
      congr 1; apply Subtype.ext
      change C.castA _ (C.mul a.1 (C.d _ b.1)) = C.castA _ (C.mul a.1 (C.castA _ (C.d _ b.1)))
      have hm : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (v : C.A m₁), C.mul a.1 (C.castA h v) = C.castA (congrArg (_ + ·) h) (C.mul a.1 v) := by rintro _ _ rfl _; rfl
      rw [hm, C.castA_trans]
    · simp only [FilteredMod2DGA.diff_mk, FilteredMod2DGA.pageMul_mk, pageCast_trans]
      have hd0 : C.d (p₂ + q₂) b.1 = 0 := C.eq_zero_of_mem_F_of_lt (by omega) b.2.2
      erw [FilteredMod2DGA.pageCast_mk]; rw [C.pageMk_eq_zero_iff]; simp [hd0]

private lemma bidegCast_dPage {r p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (h1 : r ≤ q₁ + 1) (h2 : r ≤ q₂ + 1) (z : C.E r p₁ q₁) :
    C.dPage r p₂ q₂ h2 (bidegCast (E := C.E r) hp hq z) =
      bidegCast (E := C.E r) (congrArg (· + r) hp) (congrArg (fun t => t + 1 - r) hq) (C.dPage r p₁ q₁ h1 z) := by
  subst hp; subst hq; rfl

private lemma bidegCast_eMul_left {r p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (u : C.E r p₁ q₁) (v : C.E r p₃ q₃) :
    C.eMul r (bidegCast (E := C.E r) hp hq u) v =
      bidegCast (E := C.E r) (congrArg (· + p₃) hp) (congrArg (· + q₃) hq) (C.eMul r u v) := by
  subst hp; subst hq; rfl

private lemma bidegCast_eMul_right {r p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} (hp : p₂ = p₃) (hq : q₂ = q₃)
    (u : C.E r p₁ q₁) (v : C.E r p₂ q₂) :
    C.eMul r u (bidegCast (E := C.E r) hp hq v) =
      bidegCast (E := C.E r) (congrArg (p₁ + ·) hp) (congrArg (q₁ + ·) hq) (C.eMul r u v) := by
  subst hp; subst hq; rfl

private lemma eMul_mem_kerD {r p₁ q₁ p₂ q₂ : ℕ} {x : C.E r p₁ q₁} {y : C.E r p₂ q₂}
    (hx : x ∈ (FilteredDGABridge.toMod2SpecSeq C).kerD r p₁ q₁)
    (hy : y ∈ (FilteredDGABridge.toMod2SpecSeq C).kerD r p₂ q₂) :
    C.eMul r x y ∈ (FilteredDGABridge.toMod2SpecSeq C).kerD r (p₁ + p₂) (q₁ + q₂) :=
  ((FilteredDGABridge.toMod2SpecSeq C).mem_kerD_iff r _ _ _).mpr fun hr => by
    change C.dPage r _ _ hr (C.eMul r x y) = 0; rw [dPage_eMul C r hr x y]
    have h1 : ∀ h₁, C.dPage r p₁ q₁ h₁ x = 0 := fun h₁ => ((FilteredDGABridge.toMod2SpecSeq C).mem_kerD_iff r p₁ q₁ x).mp hx h₁
    have h2 : ∀ h₂, C.dPage r p₂ q₂ h₂ y = 0 := fun h₂ => ((FilteredDGABridge.toMod2SpecSeq C).mem_kerD_iff r p₂ q₂ y).mp hy h₂
    split_ifs with h₁ h₂ <;> simp [h1, h2]

private lemma eMul_mem_imD_left {r p₁ q₁ p₂ q₂ : ℕ} (hr : 2 ≤ r) {x : C.E r p₁ q₁} {y : C.E r p₂ q₂}
    (hx : x ∈ (FilteredDGABridge.toMod2SpecSeq C).imD r p₁ q₁)
    (hy : y ∈ (FilteredDGABridge.toMod2SpecSeq C).kerD r p₂ q₂) :
    C.eMul r x y ∈ (FilteredDGABridge.toMod2SpecSeq C).imD r (p₁ + p₂) (q₁ + q₂) := by
  rcases ((FilteredDGABridge.toMod2SpecSeq C).mem_imD_iff r p₁ q₁ x).mp hx with rfl | ⟨h, u, rfl⟩
  · have h0 : C.eMul r (0 : C.E r p₁ q₁) y = 0 := by simp
    exact h0.symm ▸ ((FilteredDGABridge.toMod2SpecSeq C).imD r (p₁ + p₂) (q₁ + q₂)).zero_mem
  · refine ((FilteredDGABridge.toMod2SpecSeq C).mem_imD_iff r _ _ _).mpr (Or.inr ⟨⟨by omega, by omega⟩,
      bidegCast (E := C.E r) (by omega) (by omega) (C.eMul r u y), ?_⟩)
    change bidegCast (E := C.E r) _ _ (C.dPage r _ _ (by omega) (bidegCast (E := C.E r) _ _ (C.eMul r u y))) = _
    rw [bidegCast_dPage C _ _ (by omega) (by omega), dPage_eMul C r (by omega) u y, dif_pos (by omega)]
    have hy0 : (if h₂ : r ≤ q₂ + 1 then bidegCast (E := C.E r) (show p₁ - r + (p₂ + r) = p₁ - r + p₂ + r by omega)
        (show q₁ + r - 1 + (q₂ + 1 - r) = q₁ + r - 1 + q₂ + 1 - r by omega) (C.eMul r u (C.dPage r p₂ q₂ h₂ y)) else 0) = 0 := by
      split_ifs with h₂
      · have hy' : C.dPage r p₂ q₂ h₂ y = 0 := ((FilteredDGABridge.toMod2SpecSeq C).mem_kerD_iff r p₂ q₂ y).mp hy h₂
        let u' : C.E r (p₁ - r) (q₁ + r - 1) := u
        change bidegCast (E := C.E r) _ _ (C.eMul r u' (C.dPage r p₂ q₂ h₂ y)) = 0
        rw [hy', map_zero, map_zero]
      · rfl
    rw [hy0, add_zero, bidegCast_trans, bidegCast_trans, ← bidegCast_eMul_left C (Nat.sub_add_cancel h.1) (by omega)]; rfl

private lemma eMul_mem_imD_right {r p₁ q₁ p₂ q₂ : ℕ} (hr : 2 ≤ r) {x : C.E r p₁ q₁} {y : C.E r p₂ q₂}
    (hx : x ∈ (FilteredDGABridge.toMod2SpecSeq C).kerD r p₁ q₁)
    (hy : y ∈ (FilteredDGABridge.toMod2SpecSeq C).imD r p₂ q₂) :
    C.eMul r x y ∈ (FilteredDGABridge.toMod2SpecSeq C).imD r (p₁ + p₂) (q₁ + q₂) := by
  rcases ((FilteredDGABridge.toMod2SpecSeq C).mem_imD_iff r p₂ q₂ y).mp hy with rfl | ⟨h, v, rfl⟩
  · have h0 : C.eMul r x (0 : C.E r p₂ q₂) = 0 := by simp
    exact h0.symm ▸ ((FilteredDGABridge.toMod2SpecSeq C).imD r (p₁ + p₂) (q₁ + q₂)).zero_mem
  · refine ((FilteredDGABridge.toMod2SpecSeq C).mem_imD_iff r _ _ _).mpr (Or.inr ⟨⟨by omega, by omega⟩,
      bidegCast (E := C.E r) (by omega) (by omega) (C.eMul r x v), ?_⟩)
    change bidegCast (E := C.E r) _ _ (C.dPage r _ _ (by omega) (bidegCast (E := C.E r) _ _ (C.eMul r x v))) = _
    rw [bidegCast_dPage C _ _ (by omega) (by omega), dPage_eMul C r (by omega) x v]
    have hx0 : (if h₁ : r ≤ q₁ + 1 then bidegCast (E := C.E r) (show p₁ + r + (p₂ - r) = p₁ + (p₂ - r) + r by omega)
        (show q₁ + 1 - r + (q₂ + r - 1) = q₁ + (q₂ + r - 1) + 1 - r by omega) (C.eMul r (C.dPage r p₁ q₁ h₁ x) v) else 0) = 0 := by
      split_ifs with h₁
      · have hx' : C.dPage r p₁ q₁ h₁ x = 0 := ((FilteredDGABridge.toMod2SpecSeq C).mem_kerD_iff r p₁ q₁ x).mp hx h₁
        let v' : C.E r (p₂ - r) (q₂ + r - 1) := v
        change bidegCast (E := C.E r) _ _ (C.eMul r (C.dPage r p₁ q₁ h₁ x) v') = 0
        rw [hx', map_zero, LinearMap.zero_apply, map_zero]
      · rfl
    rw [hx0, zero_add, dif_pos (by omega), bidegCast_trans, bidegCast_trans, ← bidegCast_eMul_right C (Nat.sub_add_cancel h.1) (by omega)]; rfl

/-- `SuccLift C r hr x y` means `succEquiv r x = [y]` in `H(E_r, d_r)`. -/
def SuccLift (r : ℕ) (hr : 2 ≤ r) {p q : ℕ} (x : C.E (r + 1) p q) (y : C.E r p q) : Prop :=
  ∃ hy : y ∈ (FilteredDGABridge.toMod2SpecSeq C).kerD r p q,
    (FilteredDGABridge.toMod2SpecSeq C).succEquiv r p q hr x = Submodule.Quotient.mk ⟨y, hy⟩

lemma succLift_unique {r p q : ℕ} (hr : 2 ≤ r) {x₁ x₂ : C.E (r + 1) p q} {y : C.E r p q}
    (h₁ : SuccLift C r hr x₁ y) (h₂ : SuccLift C r hr x₂ y) : x₁ = x₂ := by
  rcases h₁ with ⟨_, heq₁⟩; rcases h₂ with ⟨_, heq₂⟩
  exact ((FilteredDGABridge.toMod2SpecSeq C).succEquiv r p q hr).injective (heq₁.trans heq₂.symm)

lemma succLift_mk {r p q : ℕ} (hr : 2 ≤ r) (z : C.Z (r + 1) p (p + q)) :
    SuccLift C r hr (C.pageMk (r + 1) p (p + q) z)
      (C.pageMk r p (p + q) ⟨z.1, C.Z_antitone_r (Nat.le_succ r) p (p + q) z.2⟩) := by
  refine ⟨((FilteredDGABridge.toMod2SpecSeq C).mem_kerD_iff r p q _).mpr fun h => ?_, rfl⟩
  change C.pageCast r rfl _ (C.diff r p (p + q) (C.pageMk r p (p + q) _)) = 0
  have hmem := (C.pageSuccIncl r p (p + q) z).2
  rw [LinearMap.mem_ker] at hmem; change C.diff r p (p + q) (C.pageMk r p (p + q) _) = 0 at hmem
  rw [hmem, map_zero]

lemma succLift_cast {r p₁ q₁ p₂ q₂ : ℕ} (hr : 2 ≤ r) (hp : p₁ = p₂) (hq : q₁ = q₂)
    {x : C.E (r + 1) p₁ q₁} {y : C.E r p₁ q₁} (h : SuccLift C r hr x y) :
    SuccLift C r hr (bidegCast (E := C.E (r + 1)) hp hq x) (bidegCast (E := C.E r) hp hq y) := by
  subst hp; subst hq; exact h

lemma succLift_baseProj {r p : ℕ} (hr : 2 ≤ r) (x : C.E 2 p 0) :
    SuccLift C r hr (baseProj C (r + 1) p (by omega) x) (baseProj C r p hr x) := by
  refine Quotient.inductionOn' x fun z => ?_
  exact succLift_mk C hr ⟨z.1, (Z_base_eq C (r + 1) p (by omega)).symm ▸ z.2⟩

lemma succLift_mul {r p₁ q₁ p₂ q₂ : ℕ} (hr : 2 ≤ r)
    {x₁ : C.E (r + 1) p₁ q₁} {y₁ : C.E r p₁ q₁} {x₂ : C.E (r + 1) p₂ q₂} {y₂ : C.E r p₂ q₂}
    (h₁ : SuccLift C r hr x₁ y₁) (h₂ : SuccLift C r hr x₂ y₂) :
    SuccLift C r hr (C.eMul (r + 1) x₁ x₂) (C.eMul r y₁ y₂) := by
  rcases h₁ with ⟨hy₁, heq₁⟩; rcases h₂ with ⟨hy₂, heq₂⟩
  refine ⟨eMul_mem_kerD C hy₁ hy₂, ?_⟩
  refine Quotient.inductionOn' x₁ (fun a ha => Quotient.inductionOn' x₂ (fun b hb => ?_) heq₂) heq₁
  let a_r : C.E r p₁ q₁ := C.pageMk r p₁ (p₁ + q₁) ⟨a.1, C.Z_antitone_r (Nat.le_succ r) _ _ a.2⟩
  let b_r : C.E r p₂ q₂ := C.pageMk r p₂ (p₂ + q₂) ⟨b.1, C.Z_antitone_r (Nat.le_succ r) _ _ b.2⟩
  rcases succLift_mk C hr a with ⟨_, ha_eq⟩; rcases succLift_mk C hr b with ⟨hb_ker, hb_eq⟩
  have hda : a_r - y₁ ∈ (FilteredDGABridge.toMod2SpecSeq C).imD r p₁ q₁ := by
    have h := (Submodule.Quotient.eq _).mp (ha_eq.symm.trans ha); exact h
  have hdb : b_r - y₂ ∈ (FilteredDGABridge.toMod2SpecSeq C).imD r p₂ q₂ := by
    have h := (Submodule.Quotient.eq _).mp (hb_eq.symm.trans hb); exact h
  let ab : C.Z (r + 1) (p₁ + p₂) (p₁ + p₂ + (q₁ + q₂)) :=
    ⟨C.castA (by omega) (C.mul a.1 b.1), C.castA_mem_Z _ (C.mul_mem_Z a.2 b.2)⟩
  have hmul_eq : C.eMul (r + 1) (C.pageMk (r + 1) _ _ a) (C.pageMk (r + 1) _ _ b) =
      C.pageMk (r + 1) (p₁ + p₂) (p₁ + p₂ + (q₁ + q₂)) ab := by
    simp only [FilteredMod2DGA.eMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearEquiv.coe_coe, FilteredMod2DGA.pageMul_mk, FilteredMod2DGA.pageCast_mk]; rfl
  change (FilteredDGABridge.toMod2SpecSeq C).succEquiv r _ _ hr
    (C.eMul (r + 1) (C.pageMk (r + 1) _ _ a) (C.pageMk (r + 1) _ _ b)) = _
  rw [hmul_eq]
  rcases succLift_mk C hr ab with ⟨_, hab_eq⟩; rw [hab_eq, Submodule.Quotient.eq]
  have hab_r : C.pageMk r (p₁ + p₂) (p₁ + p₂ + (q₁ + q₂))
      ⟨ab.1, C.Z_antitone_r (Nat.le_succ r) _ _ ab.2⟩ = C.eMul r a_r b_r := by
    simp only [a_r, b_r, ab, FilteredMod2DGA.eMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearEquiv.coe_coe, FilteredMod2DGA.pageMul_mk, FilteredMod2DGA.pageCast_mk]
  change C.pageMk r _ _ ⟨ab.1, C.Z_antitone_r (Nat.le_succ r) _ _ ab.2⟩ - C.eMul r y₁ y₂ ∈
    (FilteredDGABridge.toMod2SpecSeq C).imD r (p₁ + p₂) (q₁ + q₂)
  rw [hab_r, show C.eMul r a_r b_r - C.eMul r y₁ y₂ = C.eMul r (a_r - y₁) b_r + C.eMul r y₁ (b_r - y₂) by
    simp [map_sub, sub_add_sub_cancel]]
  exact ((FilteredDGABridge.toMod2SpecSeq C).imD r (p₁ + p₂) (q₁ + q₂)).add_mem
    (eMul_mem_imD_left C hr hda hb_ker) (eMul_mem_imD_right C hr hy₁ hdb)

/-- Degree-cast linear equivalence on a graded `ZMod 2`-module family. -/
def degCastEquiv {A : ℕ → Type v} [∀ n, AddCommGroup (A n)] [∀ n, Module (ZMod 2) (A n)]
    {m n : ℕ} (h : m = n) : A m ≃ₗ[ZMod 2] A n := by
  subst h; exact LinearEquiv.refl (ZMod 2) _

/-- Inductive algebraic laws for `C.eMul r` on every page `r ≥ 2`, transported from `E_2 ≃ B ⊗ F`. -/
structure PageAlgLaws (B F : GradedCommMod2Alg.{v})
    (e2 : ∀ p q, C.E 2 p q ≃ₗ[ZMod 2] B.A p ⊗[ZMod 2] F.A q) (r : ℕ) (hr : 2 ≤ r) : Prop where
  one_mul : ∀ {p q} (x : C.E r p q),
    bidegCast (E := C.E r) (Nat.zero_add p) (Nat.zero_add q)
      (C.eMul r (baseProj C r 0 hr ((e2 0 0).symm (B.one ⊗ₜ[ZMod 2] F.one))) x) = x
  mul_one : ∀ {p q} (x : C.E r p q),
    C.eMul r x (baseProj C r 0 hr ((e2 0 0).symm (B.one ⊗ₜ[ZMod 2] F.one))) = x
  mul_assoc : ∀ {p₁ q₁ p₂ q₂ p₃ q₃} (x : C.E r p₁ q₁) (y : C.E r p₂ q₂) (z : C.E r p₃ q₃),
    bidegCast (E := C.E r) (Nat.add_assoc p₁ p₂ p₃) (Nat.add_assoc q₁ q₂ q₃)
      (C.eMul r (C.eMul r x y) z) = C.eMul r x (C.eMul r y z)
  mul_comm : ∀ {p₁ q₁ p₂ q₂} (x : C.E r p₁ q₁) (y : C.E r p₂ q₂),
    bidegCast (E := C.E r) (Nat.add_comm p₁ p₂) (Nat.add_comm q₁ q₂)
      (C.eMul r x y) = C.eMul r y x

lemma pageAlgLaws_of_e2 (B F : GradedCommMod2Alg.{v})
    (e2 : ∀ p q, C.E 2 p q ≃ₗ[ZMod 2] B.A p ⊗[ZMod 2] F.A q)
    (he2_mul : ∀ {p₁ q₁ p₂ q₂} (x : C.E 2 p₁ q₁) (y : C.E 2 p₂ q₂),
      e2 (p₁ + p₂) (q₁ + q₂) (C.eMul 2 x y) = tensorAlgMul B F (e2 p₁ q₁ x) (e2 p₂ q₂ y)) :
    ∀ r (hr : 2 ≤ r), PageAlgLaws C B F e2 r hr := by
  intro r hr; obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  induction k with
  | zero =>
    have he2_cast : ∀ {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (x : C.E 2 p₁ q₁),
        e2 p₂ q₂ (bidegCast (E := C.E 2) hp hq x) =
          TensorProduct.map (degCastEquiv hp).toLinearMap (degCastEquiv hq).toLinearMap (e2 p₁ q₁ x) := by
      rintro _ _ _ _ rfl rfl _; simp [degCastEquiv]
    have hdc : ∀ {A : ℕ → Type v} [∀ n, AddCommGroup (A n)] [∀ n, Module (ZMod 2) (A n)]
        {m n : ℕ} (h : m = n) (x : A m), degCastEquiv h x = degCast h x := by rintro _ _ _ _ _ rfl _; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q x; apply (e2 p q).injective
      rw [he2_cast, he2_mul, baseProj_two, LinearEquiv.apply_symm_apply]
      induction e2 p q x using TensorProduct.induction_on with
      | zero => simp
      | tmul b f => simp only [tensorAlgMul_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe, hdc, B.one_mul, F.one_mul]
      | add _ _ h1 h2 => simp only [map_add, h1, h2]
    · intro p q x; apply (e2 p q).injective
      change e2 (p + 0) (q + 0) (C.eMul 2 x (baseProj C 2 0 (le_refl 2) ((e2 0 0).symm (B.one ⊗ₜ[ZMod 2] F.one)))) = e2 p q x
      rw [he2_mul, baseProj_two, LinearEquiv.apply_symm_apply]
      induction e2 p q x using TensorProduct.induction_on with
      | zero => simp | tmul b f => rw [tensorAlgMul_tmul, B.mul_one, F.mul_one] | add _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]
    · intro p₁ q₁ p₂ q₂ p₃ q₃ x y z; apply (e2 _ _).injective
      rw [he2_cast, he2_mul, he2_mul, he2_mul, he2_mul]
      induction e2 p₁ q₁ x using TensorProduct.induction_on with
      | zero => simp | add _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]
      | tmul b₁ f₁ => induction e2 p₂ q₂ y using TensorProduct.induction_on with
        | zero => simp | add _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]
        | tmul b₂ f₂ => induction e2 p₃ q₃ z using TensorProduct.induction_on with
          | zero => simp | add _ _ h1 h2 => simp only [map_add, h1, h2]
          | tmul b₃ f₃ => simp only [tensorAlgMul_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe, hdc, B.mul_assoc, F.mul_assoc]
    · intro p₁ q₁ p₂ q₂ x y; apply (e2 _ _).injective
      rw [he2_cast, he2_mul, he2_mul]
      induction e2 p₁ q₁ x using TensorProduct.induction_on with
      | zero => simp | add _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]
      | tmul b₁ f₁ => induction e2 p₂ q₂ y using TensorProduct.induction_on with
        | zero => simp | add _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]
        | tmul b₂ f₂ => simp only [tensorAlgMul_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe, hdc, B.mul_comm, F.mul_comm]
  | succ k ih =>
    have hlaw := ih (by omega); have hr' : 2 ≤ k + 2 := by omega
    have hlift_ex : ∀ {p q} (x : C.E (k + 3) p q), ∃ y : C.E (k + 2) p q, SuccLift C (k + 2) hr' x y := fun x =>
      Quotient.inductionOn' x fun z => ⟨_, succLift_mk C hr' z⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q x; rcases hlift_ex x with ⟨y, hy⟩
      have h1 := succLift_cast C hr' (Nat.zero_add p) (Nat.zero_add q) (succLift_mul C hr' (succLift_baseProj C hr' ((e2 0 0).symm (B.one ⊗ₜ[ZMod 2] F.one))) hy)
      rw [hlaw.one_mul y] at h1; exact succLift_unique C hr' h1 hy
    · intro p q x; rcases hlift_ex x with ⟨y, hy⟩
      have h1 := succLift_mul C hr' hy (succLift_baseProj C hr' ((e2 0 0).symm (B.one ⊗ₜ[ZMod 2] F.one)))
      rw [hlaw.mul_one y] at h1; exact succLift_unique C hr' h1 hy
    · intro p₁ q₁ p₂ q₂ p₃ q₃ x y z
      rcases hlift_ex x with ⟨x', hx'⟩; rcases hlift_ex y with ⟨y', hy'⟩; rcases hlift_ex z with ⟨z', hz'⟩
      have h1 := succLift_cast C hr' (Nat.add_assoc p₁ p₂ p₃) (Nat.add_assoc q₁ q₂ q₃)
        (succLift_mul C hr' (succLift_mul C hr' hx' hy') hz')
      rw [hlaw.mul_assoc x' y' z'] at h1
      exact succLift_unique C hr' h1 (succLift_mul C hr' hx' (succLift_mul C hr' hy' hz'))
    · intro p₁ q₁ p₂ q₂ x y; rcases hlift_ex x with ⟨x', hx'⟩; rcases hlift_ex y with ⟨y', hy'⟩
      have h1 := succLift_cast C hr' (Nat.add_comm p₁ p₂) (Nat.add_comm q₁ q₂) (succLift_mul C hr' hx' hy')
      rw [hlaw.mul_comm x' y'] at h1; exact succLift_unique C hr' h1 (succLift_mul C hr' hy' hx')

/-- Homogeneous elements `Σ pq : ℕ × ℕ, C.E r pq.1 pq.2` of page `r`. -/
abbrev HomogE (r : ℕ) : Type v := Σ pq : ℕ × ℕ, C.E r pq.1 pq.2

private lemma heq_of_bidegCast {E : ℕ → ℕ → Type v} [∀ p q, AddCommGroup (E p q)]
    [∀ p q, Module (ZMod 2) (E p q)] {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (x : E p₁ q₁) :
    HEq x (bidegCast (E := E) hp hq x) := by subst hp; subst hq; rfl

/-- `CommMonoid` structure on `HomogE C r` derived from `PageAlgLaws`. -/
@[instance_reducible]
def homogECommMonoid {B F : GradedCommMod2Alg.{v}}
    {e2 : ∀ p q, C.E 2 p q ≃ₗ[ZMod 2] B.A p ⊗[ZMod 2] F.A q} {r : ℕ} {hr : 2 ≤ r}
    (hlaw : PageAlgLaws C B F e2 r hr) : CommMonoid (HomogE C r) where
  one := ⟨(0, 0), baseProj C r 0 hr ((e2 0 0).symm (B.one ⊗ₜ[ZMod 2] F.one))⟩
  mul x y := ⟨(x.1.1 + y.1.1, x.1.2 + y.1.2), C.eMul r x.2 y.2⟩
  one_mul x := Sigma.ext (Prod.ext (Nat.zero_add x.1.1) (Nat.zero_add x.1.2))
    ((heq_of_bidegCast (Nat.zero_add x.1.1) (Nat.zero_add x.1.2) _).trans (heq_of_eq (hlaw.one_mul x.2)))
  mul_one x := Sigma.ext (Prod.ext (Nat.add_zero x.1.1) (Nat.add_zero x.1.2)) (heq_of_eq (hlaw.mul_one x.2))
  mul_assoc x y z := Sigma.ext (Prod.ext (Nat.add_assoc x.1.1 y.1.1 z.1.1) (Nat.add_assoc x.1.2 y.1.2 z.1.2))
    ((heq_of_bidegCast (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) _).trans (heq_of_eq (hlaw.mul_assoc x.2 y.2 z.2)))
  mul_comm x y := Sigma.ext (Prod.ext (Nat.add_comm x.1.1 y.1.1) (Nat.add_comm x.1.2 y.1.2))
    ((heq_of_bidegCast (Nat.add_comm _ _) (Nat.add_comm _ _) _).trans (heq_of_eq (hlaw.mul_comm x.2 y.2)))

private lemma homogE_finsetProd_fst {ι : Type*} {B F : GradedCommMod2Alg.{v}}
    {e2 : ∀ p q, C.E 2 p q ≃ₗ[ZMod 2] B.A p ⊗[ZMod 2] F.A q} {r : ℕ} {hr : 2 ≤ r}
    (hlaw : PageAlgLaws C B F e2 r hr) (s : Finset ι) (f : ι → HomogE C r) :
    (@Finset.prod ι (HomogE C r) (homogECommMonoid C hlaw) s f).1 = (∑ i ∈ s, (f i).1.1, ∑ i ∈ s, (f i).1.2) := by
  classical
  let _ := homogECommMonoid C hlaw
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    change (∏ i ∈ insert a s, f i).1 = _
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact Prod.ext (congrArg ((f a).1.1 + ·) (congrArg Prod.fst ih)) (congrArg ((f a).1.2 + ·) (congrArg Prod.snd ih))

end PageAlgebra

/-! ### 2. Transgressive Systems and Exterior Products on Page `r` -/

/-- A family `{x_i ∈ F.A (d i)}` is transgressive to `{y_i ∈ B.A (d i + 1)}` in a filtered mod-2
DGA `C` with `E_2 ≃ B ⊗ F` if each `x_i` is represented by a `(d i + 1)`-cycle `rep i` whose
`E_2`-class is `1 ⊗ x_i` and whose `d_{d i + 1}`-differential hits `y_i ⊗ 1`. -/
structure TransgressiveSystem {I : Type u} (C : FilteredMod2DGA.{v})
    (B F : GradedCommMod2Alg.{v})
    (e2 : ∀ p q, C.E 2 p q ≃ₗ[ZMod 2] B.A p ⊗[ZMod 2] F.A q)
    (d : I → ℕ) (x : ∀ i, F.A (d i)) (y : ∀ i, B.A (d i + 1)) where
  deg_pos : ∀ i, 0 < d i
  rep : ∀ i, C.Z (d i + 1) 0 (0 + d i)
  rep_e2 : ∀ i, e2 0 (d i) (C.pageMk 2 0 (0 + d i)
      ⟨(rep i).1, C.Z_antitone_r (by have := deg_pos i; omega) 0 (0 + d i) (rep i).2⟩) =
    B.one ⊗ₜ[ZMod 2] x i
  rep_transgress : ∀ i,
    C.dPage (d i + 1) 0 (d i) (le_refl _) (C.pageMk (d i + 1) 0 (0 + d i) (rep i)) =
      bidegCast (E := C.E (d i + 1)) (Nat.zero_add (d i + 1)).symm (Nat.sub_self (d i + 1)).symm
        (baseProj C (d i + 1) (d i + 1) (by have := deg_pos i; omega) ((e2 (d i + 1) 0).symm (y i ⊗ₜ[ZMod 2] F.one)))

section ExtProd

variable {I : Type u} {C : FilteredMod2DGA.{v}} {B F : GradedCommMod2Alg.{v}}
  {e2 : ∀ p q, C.E 2 p q ≃ₗ[ZMod 2] B.A p ⊗[ZMod 2] F.A q}
  {d : I → ℕ} {x : ∀ i, F.A (d i)} {y : ∀ i, B.A (d i + 1)}

/-- Representative of generator `x_i` on page `r` (when `r ≤ d i + 1`). -/
def genPage (ht : TransgressiveSystem C B F e2 d x y) (r : ℕ) (i : I) (h : r ≤ d i + 1) :
    C.E r 0 (d i) :=
  C.pageMk r 0 (0 + d i) ⟨(ht.rep i).1, C.Z_antitone_r h 0 (0 + d i) (ht.rep i).2⟩

lemma genPage_dPage (ht : TransgressiveSystem C B F e2 d x y) (r : ℕ) (i : I)
    (h : r ≤ d i + 1) (hr2 : 2 ≤ r) :
    C.dPage r 0 (d i) h (genPage ht r i h) =
      if heq : d i + 1 = r then
        bidegCast (E := C.E r) (by omega) (by omega)
          (baseProj C r (d i + 1) hr2 ((e2 (d i + 1) 0).symm (y i ⊗ₜ[ZMod 2] F.one)))
      else 0 := by
  split_ifs with heq
  · subst heq; exact ht.rep_transgress i
  · change C.pageCast r rfl _ (C.diff r 0 (0 + d i) (C.pageMk r 0 (0 + d i) _)) = 0
    simp only [FilteredMod2DGA.diff_mk, FilteredMod2DGA.pageCast_mk, C.pageMk_eq_zero_iff]
    cases r with
    | zero => omega
    | succ k =>
      refine Submodule.mem_sup_left ?_
      have hF : C.d (0 + d i) (ht.rep i).1 ∈ C.F (0 + (k + 1) + 1) (0 + d i + 1) :=
        C.F_le (by omega) _ (ht.rep i).2.2
      refine ⟨C.castA_mem_F _ hF, ?_⟩
      change C.d _ (C.castA _ (C.d _ (ht.rep i).1)) ∈ C.F _ _
      rw [C.castA_d, C.d_d, map_zero]; exact Submodule.zero_mem _

/-- Product `∏_{i ∈ S} genPage ht r i` in `HomogE C r` for `S` with `∀ i ∈ S, r ≤ d i + 1`. -/
def extProdE (hlaw : ∀ r (hr : 2 ≤ r), PageAlgLaws C B F e2 r hr)
    (ht : TransgressiveSystem C B F e2 d x y) (r : ℕ) (hr : 2 ≤ r)
    (S : Finset I) (hS : ∀ i ∈ S, r ≤ d i + 1) : HomogE C r :=
  letI := homogECommMonoid C (hlaw r hr)
  ∏ i ∈ S.attach, (⟨(0, d i.1), genPage ht r i.1 (hS i.1 i.2)⟩ : HomogE C r)

lemma extProdE_fst (hlaw : ∀ r (hr : 2 ≤ r), PageAlgLaws C B F e2 r hr)
    (ht : TransgressiveSystem C B F e2 d x y) (r : ℕ) (hr : 2 ≤ r)
    (S : Finset I) (hS : ∀ i ∈ S, r ≤ d i + 1) :
    (extProdE hlaw ht r hr S hS).1 = (0, ∑ i ∈ S, d i) := by
  unfold extProdE; rw [homogE_finsetProd_fst C (hlaw r hr)]
  exact Prod.ext Finset.sum_const_zero (Finset.sum_attach S d)

/-- Cast `extProdE` to `C.E r 0 q` given `∑ i ∈ S, d i = q`. -/
def extProdDeg (hlaw : ∀ r (hr : 2 ≤ r), PageAlgLaws C B F e2 r hr)
    (ht : TransgressiveSystem C B F e2 d x y) (r : ℕ) (hr : 2 ≤ r)
    (S : Finset I) (hS : ∀ i ∈ S, r ≤ d i + 1) {q : ℕ} (hq : ∑ i ∈ S, d i = q) : C.E r 0 q :=
  bidegCast (E := C.E r) (congrArg Prod.fst (extProdE_fst hlaw ht r hr S hS))
    ((congrArg Prod.snd (extProdE_fst hlaw ht r hr S hS)).trans hq) (extProdE hlaw ht r hr S hS).2

lemma extProdDeg_empty (hlaw : ∀ r (hr : 2 ≤ r), PageAlgLaws C B F e2 r hr)
    (ht : TransgressiveSystem C B F e2 d x y) (r : ℕ) (hr : 2 ≤ r) :
    extProdDeg hlaw ht r hr ∅ (by simp) (q := 0) Finset.sum_empty =
      baseProj C r 0 hr ((e2 0 0).symm (B.one ⊗ₜ[ZMod 2] F.one)) := by
  have h1 : extProdE hlaw ht r hr ∅ (by simp) = ⟨(0, 0), baseProj C r 0 hr ((e2 0 0).symm (B.one ⊗ₜ[ZMod 2] F.one))⟩ := by
    simp only [extProdE, Finset.attach_empty, Finset.prod_empty]; rfl
  have haux : ∀ (u : HomogE C r) (hf : u.1 = (0, ∑ i ∈ (∅ : Finset I), d i)),
      u = ⟨(0, 0), baseProj C r 0 hr ((e2 0 0).symm (B.one ⊗ₜ[ZMod 2] F.one))⟩ →
      bidegCast (E := C.E r) (congrArg Prod.fst hf) ((congrArg Prod.snd hf).trans (Finset.sum_empty (f := d))) u.2 =
        baseProj C r 0 hr ((e2 0 0).symm (B.one ⊗ₜ[ZMod 2] F.one)) := by rintro _ _ rfl; rfl
  exact haux _ (extProdE_fst hlaw ht r hr ∅ (by simp)) h1

lemma extProdDeg_congr (hlaw : ∀ r (hr : 2 ≤ r), PageAlgLaws C B F e2 r hr)
    (ht : TransgressiveSystem C B F e2 d x y) (r : ℕ) (hr : 2 ≤ r)
    {S₁ S₂ : Finset I} (h : S₁ = S₂) (h₁ : ∀ i ∈ S₁, r ≤ d i + 1) (h₂ : ∀ i ∈ S₂, r ≤ d i + 1)
    {q₁ q₂ : ℕ} (hq₁ : ∑ i ∈ S₁, d i = q₁) (hq₂ : ∑ i ∈ S₂, d i = q₂) (hq : q₁ = q₂) :
    bidegCast (E := C.E r) rfl hq (extProdDeg hlaw ht r hr S₁ h₁ hq₁) =
      extProdDeg hlaw ht r hr S₂ h₂ hq₂ := by
  subst h; subst hq; rw [bidegCast_rfl]

private lemma extProdE_insert [DecidableEq I] (hlaw : ∀ r (hr : 2 ≤ r), PageAlgLaws C B F e2 r hr)
    (ht : TransgressiveSystem C B F e2 d x y) (r : ℕ) (hr : 2 ≤ r)
    {a : I} {S : Finset I} (ha : a ∉ S) (hS : ∀ i ∈ insert a S, r ≤ d i + 1) :
    extProdE hlaw ht r hr (insert a S) hS =
      ⟨(0 + (extProdE hlaw ht r hr S (fun i hi => hS i (Finset.mem_insert_of_mem hi))).1.1,
        d a + (extProdE hlaw ht r hr S (fun i hi => hS i (Finset.mem_insert_of_mem hi))).1.2),
       C.eMul r (genPage ht r a (hS a (Finset.mem_insert_self a S)))
         (extProdE hlaw ht r hr S (fun i hi => hS i (Finset.mem_insert_of_mem hi))).2⟩ := by
  let _ := homogECommMonoid C (hlaw r hr)
  change extProdE hlaw ht r hr (insert a S) hS =
    (⟨(0, d a), genPage ht r a (hS a (Finset.mem_insert_self a S))⟩ : HomogE C r) *
      extProdE hlaw ht r hr S (fun i hi => hS i (Finset.mem_insert_of_mem hi))
  unfold extProdE
  have hmem : (⟨a, Finset.mem_insert_self a S⟩ : {i // i ∈ insert a S}) ∈ (insert a S).attach := Finset.mem_attach _ _
  rw [← Finset.mul_prod_erase _ _ hmem]; congr 1
  refine Finset.prod_bij (fun i hi => ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left (fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h))⟩)
    (fun _ _ => Finset.mem_attach _ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
    (fun i _ => ⟨⟨i.1, Finset.mem_insert_of_mem i.2⟩,
      Finset.mem_erase.mpr ⟨fun h => ha (by rw [← Subtype.mk.inj h]; exact i.2), Finset.mem_attach _ _⟩, rfl⟩)
    (fun _ _ => rfl)

private lemma extProdDeg_insert_aux {E : ℕ → ℕ → Type v}
    [∀ p q, AddCommGroup (E p q)] [∀ p q, Module (ZMod 2) (E p q)]
    (mul : ∀ {p₁ q₁ p₂ q₂}, E p₁ q₁ → E p₂ q₂ → E (p₁ + p₂) (q₁ + q₂))
    {da qS q : ℕ} (hq : da + qS = q) (g : E 0 da)
    (u v : Σ pq : ℕ × ℕ, E pq.1 pq.2)
    (hfu : u.1 = (0, q)) (hfv : v.1 = (0, qS))
    (huv : u = ⟨(0 + v.1.1, da + v.1.2), mul g v.2⟩) :
    bidegCast (E := E) (congrArg Prod.fst hfu) (congrArg Prod.snd hfu) u.2 =
      bidegCast (E := E) rfl hq (mul g (bidegCast (E := E) (congrArg Prod.fst hfv) (congrArg Prod.snd hfv) v.2)) := by
  subst huv; rcases v with ⟨⟨_, _⟩, _⟩; rcases Prod.mk.inj hfv with ⟨rfl, rfl⟩; rw [bidegCast_rfl]

lemma extProdDeg_insert [DecidableEq I] (hlaw : ∀ r (hr : 2 ≤ r), PageAlgLaws C B F e2 r hr)
    (ht : TransgressiveSystem C B F e2 d x y) (r : ℕ) (hr : 2 ≤ r)
    {a : I} {S : Finset I} (ha : a ∉ S) (hS : ∀ i ∈ insert a S, r ≤ d i + 1)
    {q : ℕ} (hq : ∑ i ∈ insert a S, d i = q) :
    extProdDeg hlaw ht r hr (insert a S) hS hq =
      bidegCast (E := C.E r) rfl (by rw [← hq, Finset.sum_insert ha])
        (C.eMul r (genPage ht r a (hS a (Finset.mem_insert_self a S)))
          (extProdDeg hlaw ht r hr S (fun i hi => hS i (Finset.mem_insert_of_mem hi)) rfl)) :=
  extProdDeg_insert_aux (E := C.E r) (fun x y => C.eMul r x y)
    (by rw [← hq, Finset.sum_insert ha]) (genPage ht r a (hS a (Finset.mem_insert_self a S)))
    (extProdE hlaw ht r hr (insert a S) hS) (extProdE hlaw ht r hr S _)
    (by rw [extProdE_fst, hq]) (extProdE_fst hlaw ht r hr S _) (extProdE_insert hlaw ht r hr ha hS)

private lemma dPage_extProdDeg_tail [DecidableEq I] (hlaw : ∀ r (hr : 2 ≤ r), PageAlgLaws C B F e2 r hr)
    (ht : TransgressiveSystem C B F e2 d x y) (r : ℕ) (hr : 2 ≤ r)
    {a : I} {S : Finset I} (ha : a ∉ S) (hS : ∀ i ∈ insert a S, r ≤ d i + 1)
    {q : ℕ} (hq : ∑ i ∈ insert a S, d i = q) (hq_eq : d a + ∑ i ∈ S, d i = q)
    (ih : ∀ (hrq' : r ≤ (∑ i ∈ S, d i) + 1),
      C.dPage r 0 (∑ i ∈ S, d i) hrq' (extProdDeg hlaw ht r hr S (fun i hi => hS i (Finset.mem_insert_of_mem hi)) rfl) =
        ∑ i ∈ (S.filter fun i => d i + 1 = r).attach,
          bidegCast (E := C.E r) (show d i.1 + 1 + 0 = 0 + r by have := (Finset.mem_filter.mp i.2).2; omega)
            (show 0 + ∑ j ∈ S.erase i.1, d j = (∑ j ∈ S, d j) + 1 - r by have := (Finset.mem_filter.mp i.2).2; have := Finset.add_sum_erase S d (Finset.mem_filter.mp i.2).1; omega)
            (C.eMul r (baseProj C r (d i.1 + 1) hr ((e2 (d i.1 + 1) 0).symm (y i.1 ⊗ₜ[ZMod 2] F.one)))
              (extProdDeg hlaw ht r hr (S.erase i.1) (fun j hj => hS j (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hj))) rfl))) :
    bidegCast (E := C.E r) rfl (congrArg (fun t => t + 1 - r) hq_eq)
        (if h₂ : r ≤ (∑ i ∈ S, d i) + 1 then bidegCast (E := C.E r) (show 0 + (0 + r) = 0 + r by omega)
            (show d a + ((∑ i ∈ S, d i) + 1 - r) = (d a + ∑ i ∈ S, d i) + 1 - r by omega)
          (C.eMul r (genPage ht r a (hS a (Finset.mem_insert_self a S)))
            (C.dPage r 0 (∑ i ∈ S, d i) h₂ (extProdDeg hlaw ht r hr S (fun i hi => hS i (Finset.mem_insert_of_mem hi)) rfl))) else 0) =
      ∑ i ∈ (S.filter fun i => d i + 1 = r).attach,
        bidegCast (E := C.E r) (show d i.1 + 1 + 0 = 0 + r by have := (Finset.mem_filter.mp i.2).2; omega)
          (show 0 + ∑ j ∈ (insert a S).erase i.1, d j = q + 1 - r by have := (Finset.mem_filter.mp i.2).2; have := Finset.add_sum_erase (insert a S) d (Finset.mem_insert_of_mem (Finset.mem_filter.mp i.2).1); omega)
          (C.eMul r (baseProj C r (d i.1 + 1) hr ((e2 (d i.1 + 1) 0).symm (y i.1 ⊗ₜ[ZMod 2] F.one)))
            (extProdDeg hlaw ht r hr ((insert a S).erase i.1) (fun j hj => hS j (Finset.mem_of_mem_erase hj)) rfl)) := by
  have hS_sub : ∀ i ∈ S, r ≤ d i + 1 := fun i hi => hS i (Finset.mem_insert_of_mem hi)
  split_ifs with h₂
  · rw [ih h₂, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : i.1 ≠ a := fun h => ha (h ▸ (Finset.mem_filter.mp i.2).1)
    have herase : (insert a S).erase i.1 = insert a (S.erase i.1) := Finset.erase_insert_of_ne hne.symm
    have ha' : a ∉ S.erase i.1 := fun h => ha (Finset.mem_of_mem_erase h)
    let g := genPage ht r a (hS a (Finset.mem_insert_self a S))
    let b := baseProj C r (d i.1 + 1) hr ((e2 (d i.1 + 1) 0).symm (y i.1 ⊗ₜ[ZMod 2] F.one))
    let e := extProdDeg hlaw ht r hr (S.erase i.1) (fun j hj => hS_sub j (Finset.mem_of_mem_erase hj)) rfl
    have hswap : bidegCast (E := C.E r) (show 0 + (d i.1 + 1 + 0) = d i.1 + 1 + (0 + 0) by omega)
        (show d a + (0 + ∑ j ∈ S.erase i.1, d j) = 0 + (d a + ∑ j ∈ S.erase i.1, d j) by omega)
        (C.eMul r g (C.eMul r b e)) = C.eMul r b (C.eMul r g e) := by
      rw [← (hlaw r hr).mul_assoc g b e, ← (hlaw r hr).mul_assoc b g e, ← (hlaw r hr).mul_comm g b, bidegCast_eMul_left C, bidegCast_trans, bidegCast_trans]
    have heq_ext : extProdDeg hlaw ht r hr ((insert a S).erase i.1) (fun j hj => hS j (Finset.mem_of_mem_erase hj)) rfl =
        bidegCast (E := C.E r) rfl (by rw [herase, Finset.sum_insert ha']) (C.eMul r g e) := by
      have : ∀ (T : Finset I) (hTeq : T = insert a (S.erase i.1)) (hT : ∀ j ∈ T, r ≤ d j + 1),
          extProdDeg hlaw ht r hr T hT rfl = bidegCast (E := C.E r) rfl (by rw [hTeq, Finset.sum_insert ha']) (C.eMul r g e) := by
        rintro _ rfl hT; exact extProdDeg_insert hlaw ht r hr ha' hT rfl
      exact this _ herase _
    rw [heq_ext, bidegCast_eMul_right C, bidegCast_trans, bidegCast_eMul_right C, bidegCast_trans, bidegCast_trans, ← hswap, bidegCast_trans]
  · rw [map_zero]; symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have := (Finset.mem_filter.mp i.2).2; have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mp i.2).1; omega

/-- Exact page-`r` differential of a squarefree product of transgressive generators. -/
lemma dPage_extProdDeg (hlaw : ∀ r (hr : 2 ≤ r), PageAlgLaws C B F e2 r hr)
    (ht : TransgressiveSystem C B F e2 d x y) (r : ℕ) (hr : 2 ≤ r)
    (S : Finset I) (hS : ∀ i ∈ S, r ≤ d i + 1) {q : ℕ} (hq : ∑ i ∈ S, d i = q) (hrq : r ≤ q + 1) :
    C.dPage r 0 q hrq (extProdDeg hlaw ht r hr S hS hq) = by
      classical
      exact ∑ i ∈ (S.filter fun i => d i + 1 = r).attach,
        bidegCast (E := C.E r) (show d i.1 + 1 + 0 = 0 + r by have := (Finset.mem_filter.mp i.2).2; omega)
          (show 0 + ∑ j ∈ S.erase i.1, d j = q + 1 - r by have := (Finset.mem_filter.mp i.2).2; have := Finset.add_sum_erase S d (Finset.mem_filter.mp i.2).1; omega)
          (C.eMul r (baseProj C r (d i.1 + 1) hr ((e2 (d i.1 + 1) 0).symm (y i.1 ⊗ₜ[ZMod 2] F.one)))
            (extProdDeg hlaw ht r hr (S.erase i.1) (fun j hj => hS j (Finset.mem_of_mem_erase hj)) rfl)) := by
  classical
  induction S using Finset.induction_on generalizing q with
  | empty => subst hq; simp only [Finset.sum_empty] at hrq; omega
  | insert a S ha ih =>
    rw [extProdDeg_insert hlaw ht r hr ha hS hq]
    have hq_eq : d a + ∑ i ∈ S, d i = q := by rw [← Finset.sum_insert ha]; exact hq
    rw [bidegCast_dPage C rfl hq_eq (by omega) hrq, dPage_eMul C r (p₁ := 0) (p₂ := 0) (by omega),
      dif_pos (hS a (Finset.mem_insert_self a S)), genPage_dPage ht r a (hS a (Finset.mem_insert_self a S)) hr, map_add]
    have hfilt := Finset.filter_insert (p := fun i => d i + 1 = r) a S
    have hS_sub : ∀ i ∈ S, r ≤ d i + 1 := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    rw [dPage_extProdDeg_tail hlaw ht r hr ha hS hq hq_eq (fun hrq' => ih hS_sub rfl hrq')]
    by_cases hda : d a + 1 = r
    · rw [if_pos hda] at hfilt; rw [dif_pos hda]
      have haF : a ∈ (insert a S).filter fun i => d i + 1 = r := Finset.mem_filter.mpr ⟨Finset.mem_insert_self a S, hda⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨a, haF⟩)]
      congr 1
      · have her : (insert a S).erase a = S := Finset.erase_insert ha
        rw [(extProdDeg_congr hlaw ht r hr her.symm hS_sub _ rfl rfl (by rw [her])).symm,
          bidegCast_eMul_left C, bidegCast_eMul_right C, bidegCast_trans, bidegCast_trans, bidegCast_trans]
      · refine (Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_insert.mp (hfilt ▸ i.2)).resolve_left fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h)⟩)
          (fun _ _ => Finset.mem_attach _ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun i _ => ⟨⟨i.1, hfilt.symm ▸ Finset.mem_insert_of_mem i.2⟩,
            Finset.mem_erase.mpr ⟨fun h => ha (by rw [← Subtype.mk.inj h]; exact (Finset.mem_filter.mp i.2).1), Finset.mem_attach _ _⟩, rfl⟩)
          (fun _ _ => rfl)).symm
    · rw [if_neg hda] at hfilt; rw [dif_neg hda]
      simp only [map_zero, LinearMap.zero_apply, zero_add]
      refine (Finset.sum_bij (fun i _ => ⟨i.1, hfilt ▸ i.2⟩) (fun _ _ => Finset.mem_attach _ _)
        (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun i _ => ⟨⟨i.1, hfilt.symm ▸ i.2⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ => rfl)).symm

end ExtProd

end SymmetryPhysics.Topology.GeometricBordism.BorelSS
