/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction.WightmanDistSystem
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Borchers Algebra, GNS Hilbert Space Completion, and Reconstructed Smeared Field Operators

Given any `S : WightmanDistSystem ρ` (arbitrary spinor dimension `d` and representation
`ρ : SpinorRep d`), constructs the GNS Hilbert space and smeared field operators of Streater–
Wightman Theorem 3-7:

1. **Borchers Algebra & Sesquilinear Form (`BorchersAlg`, `borchersInner`):**
   Formal finite `ℂ`-linear combinations of mixed words `ReconWord d`, equipped with the
   Hermitian positive-semidefinite sesquilinear form `borchersInner S` satisfying Cauchy–Schwarz.
2. **GNS Quotient & Hilbert Completion (`gnsNullSpace`, `GNSQuot`, `ReconstructedHilbert`):**
   Quotients `BorchersAlg d` by the null space `{ x | borchersInner S x x = 0 }` (proved a left
   ideal via Cauchy–Schwarz) and completes to the complex Hilbert space `ReconstructedHilbert S`
   with unit vacuum `reconstructedΩ S` and dense Borchers domain `reconstructedDomain S`.
3. **Smeared Field & Adjoint Operators (`reconstructedField`, `reconstructedFieldAdj`):**
   Left multiplication by `(false, α, f)` and `(true, α, f)` descends cleanly to `ℂ`-linear
   operators on `reconstructedDomain S` satisfying exact adjointness (`reconstructedField_adj_inner`),
   weak Schwartz continuity (`reconstructedField_weak_continuous`), and strong vacuum Schwartz
   continuity (`reconstructedField_vac_continuous`, `reconstructedFieldAdj_vac_continuous`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open Filter Topology Metric Complex
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Borchers Algebra and Positive-Semidefinite Sesquilinear Form -/

/-- The Borchers vector space of finite formal `ℂ`-linear combinations of mixed field/adjoint words. -/
abbrev BorchersAlg (d : ℕ) := ReconWord d →₀ ℂ

/-- Single basis word element in `BorchersAlg d`. -/
def wordSingle {d : ℕ} (w : ReconWord d) : BorchersAlg d := Finsupp.single w 1

/-- Left multiplication by a single letter `(b, α, f)` on `BorchersAlg d`. -/
def leftMulAlg {d : ℕ} (b : Bool) (α : Fin d) (f : TestFn4D) :
    BorchersAlg d →ₗ[ℂ] BorchersAlg d :=
  Finsupp.lmapDomain ℂ ℂ (fun w : ReconWord d => (b, α, f) :: w)

lemma leftMulAlg_single {d : ℕ} (b : Bool) (α : Fin d) (f : TestFn4D)
    (w : ReconWord d) (c : ℂ) :
    leftMulAlg b α f (Finsupp.single w c) = Finsupp.single ((b, α, f) :: w) c :=
  Finsupp.mapDomain_single

/-- Borchers sesquilinear form `⟪x, y⟫_W` (conjugate-linear in `x`, linear in `y`). -/
def borchersInner {d : ℕ} {ρ : SpinorRep d} (S : WightmanDistSystem ρ)
    (x y : BorchersAlg d) : ℂ :=
  x.sum fun w₁ c₁ => y.sum fun w₂ c₂ => star c₁ * c₂ * evalWordDist S.W (wordAdj w₁ ++ w₂)

section BorchersForm

variable {d : ℕ} {ρ : SpinorRep d} (S : WightmanDistSystem ρ)

lemma borchersInner_single_single (w₁ w₂ : ReconWord d) (c₁ c₂ : ℂ) :
    borchersInner S (Finsupp.single w₁ c₁) (Finsupp.single w₂ c₂) =
      star c₁ * c₂ * evalWordDist S.W (wordAdj w₁ ++ w₂) := by
  unfold borchersInner
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

lemma borchersInner_wordSingle (w₁ w₂ : ReconWord d) :
    borchersInner S (wordSingle w₁) (wordSingle w₂) = evalWordDist S.W (wordAdj w₁ ++ w₂) := by
  simp [wordSingle, borchersInner_single_single]

lemma borchersInner_zero_left (y : BorchersAlg d) : borchersInner S 0 y = 0 := by
  simp [borchersInner]

lemma borchersInner_zero_right (x : BorchersAlg d) : borchersInner S x 0 = 0 := by
  simp [borchersInner]

lemma borchersInner_add_left (x₁ x₂ y : BorchersAlg d) :
    borchersInner S (x₁ + x₂) y = borchersInner S x₁ y + borchersInner S x₂ y := by
  unfold borchersInner
  rw [Finsupp.sum_add_index']
  · intro w; simp
  · intro w c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun w₂ _ => ?_
    simp only [star_add]; ring

lemma borchersInner_add_right (x y₁ y₂ : BorchersAlg d) :
    borchersInner S x (y₁ + y₂) = borchersInner S x y₁ + borchersInner S x y₂ := by
  unfold borchersInner
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun w₁ _ => ?_
  rw [Finsupp.sum_add_index']
  · intro w; simp
  · intro w c₁ c₂; ring

lemma borchersInner_smul_left (c : ℂ) (x y : BorchersAlg d) :
    borchersInner S (c • x) y = star c * borchersInner S x y := by
  unfold borchersInner
  rw [Finsupp.sum_smul_index' (by intro w; simp [Finsupp.sum]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun w₁ _ => ?_
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun w₂ _ => ?_
  simp only [smul_eq_mul, star_mul']; ring

lemma borchersInner_smul_right (c : ℂ) (x y : BorchersAlg d) :
    borchersInner S x (c • y) = c * borchersInner S x y := by
  unfold borchersInner
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun w₁ _ => ?_
  rw [Finsupp.sum_smul_index' (by intro w; simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun w₂ _ => ?_
  ring

lemma borchersInner_sub_left (x₁ x₂ y : BorchersAlg d) :
    borchersInner S (x₁ - x₂) y = borchersInner S x₁ y - borchersInner S x₂ y := by
  rw [sub_eq_add_neg, borchersInner_add_left, ← neg_one_smul ℂ x₂, borchersInner_smul_left]
  simp [sub_eq_add_neg]

lemma borchersInner_sub_right (x y₁ y₂ : BorchersAlg d) :
    borchersInner S x (y₁ - y₂) = borchersInner S x y₁ - borchersInner S x y₂ := by
  rw [sub_eq_add_neg, borchersInner_add_right, ← neg_one_smul ℂ y₂, borchersInner_smul_right]
  simp [sub_eq_add_neg]

lemma borchersInner_conj_symm (x y : BorchersAlg d) :
    star (borchersInner S x y) = borchersInner S y x := by
  unfold borchersInner
  simp only [Finsupp.sum, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun w₁ _ => ?_
  rw [S.evalWordDist_wordAdj, wordAdj_append, wordAdj_wordAdj]
  ring

lemma borchersInner_self_im_re (x : BorchersAlg d) :
    (borchersInner S x x).im = 0 ∧ 0 ≤ (borchersInner S x x).re := by
  let N : ℕ := x.support.card
  let e : Fin N ≃ x.support := (Fintype.equivFinOfCardEq (Fintype.card_coe x.support)).symm
  let w : Fin N → ReconWord d := fun i => (e i).1
  let c : Fin N → ℂ := fun i => x (e i).1
  have hsum : borchersInner S x x =
      ∑ i : Fin N, ∑ j : Fin N, star (c i) * c j * evalWordDist S.W (wordAdj (w i) ++ w j) := by
    unfold borchersInner
    simp only [Finsupp.sum]
    rw [← Finset.sum_attach x.support]
    refine (Equiv.sum_comp e (fun a : x.support =>
      ∑ w₂ ∈ x.support, star (x a.1) * x w₂ * evalWordDist S.W (wordAdj a.1 ++ w₂))).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_attach x.support]
    exact (Equiv.sum_comp e (fun b : x.support =>
      star (c i) * x b.1 * evalWordDist S.W (wordAdj (w i) ++ b.1))).symm
  rw [hsum]
  exact S.positivity N w c

lemma borchersInner_self_eq_re (x : BorchersAlg d) :
    borchersInner S x x = ((borchersInner S x x).re : ℂ) :=
  Complex.ext rfl (borchersInner_self_im_re S x).1

/-- Cauchy–Schwarz inequality for the positive-semidefinite Borchers sesquilinear form. -/
theorem borchersInner_cauchy_schwarz (x y : BorchersAlg d) :
    ‖borchersInner S x y‖ ^ 2 ≤ (borchersInner S x x).re * (borchersInner S y y).re := by
  set a : ℝ := (borchersInner S x x).re
  set b : ℝ := (borchersInner S y y).re
  set z : ℂ := borchersInner S x y
  have ha : 0 ≤ a := (borchersInner_self_im_re S x).2
  have hb : 0 ≤ b := (borchersInner_self_im_re S y).2
  have hquad (t : ℝ) : 0 ≤ b * t ^ 2 - 2 * ‖z‖ ^ 2 * t + a * ‖z‖ ^ 2 := by
    have hnn := (borchersInner_self_im_re S ((z • x) - ((t : ℂ) • y))).2
    have hexp : borchersInner S ((z • x) - ((t : ℂ) • y)) ((z • x) - ((t : ℂ) • y)) =
        (((b * t ^ 2 - 2 * ‖z‖ ^ 2 * t + a * ‖z‖ ^ 2) : ℝ) : ℂ) := by
      rw [borchersInner_sub_left, borchersInner_sub_right, borchersInner_sub_right,
        borchersInner_smul_left, borchersInner_smul_right, borchersInner_smul_left,
        borchersInner_smul_right, borchersInner_smul_left, borchersInner_smul_right,
        borchersInner_smul_left, borchersInner_smul_right]
      have hyx : borchersInner S y x = star z := (borchersInner_conj_symm S x y).symm
      rw [hyx, borchersInner_self_eq_re S x, borchersInner_self_eq_re S y]
      have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hst : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
      rw [hst]
      push_cast at hzz ⊢
      linear_combination (a : ℂ) * hzz - 2 * (t : ℂ) * hzz
    rw [hexp, Complex.ofReal_re] at hnn
    exact hnn
  by_cases hz : ‖z‖ = 0
  · rw [hz, zero_pow (by norm_num : 2 ≠ 0)]; exact mul_nonneg ha hb
  · have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz))
    by_cases hb0 : b = 0
    · have hlin : ∀ t : ℝ, 0 ≤ -2 * ‖z‖ ^ 2 * t + a * ‖z‖ ^ 2 := fun t => by
        simpa [hb0] using hquad t
      have hcontra := hlin (a + 1)
      nlinarith
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hmin := hquad (‖z‖ ^ 2 / b)
      have hsimpl : b * (‖z‖ ^ 2 / b) ^ 2 - 2 * ‖z‖ ^ 2 * (‖z‖ ^ 2 / b) + a * ‖z‖ ^ 2 =
          ‖z‖ ^ 2 * (a * b - ‖z‖ ^ 2) / b := by
        field_simp [hb_pos.ne']; ring
      rw [hsimpl] at hmin
      have hnum : 0 ≤ ‖z‖ ^ 2 * (a * b - ‖z‖ ^ 2) :=
        (div_nonneg_iff.mp hmin).elim (fun h => h.1) (fun h => by linarith [h.2])
      nlinarith

lemma borchersInner_leftMul (b : Bool) (α : Fin d) (f : TestFn4D) (x y : BorchersAlg d) :
    borchersInner S (leftMulAlg b α f x) y =
      borchersInner S x (leftMulAlg (!b) α (conjTestFn f) y) := by
  unfold borchersInner leftMulAlg
  simp only [Finsupp.lmapDomain_apply]
  rw [Finsupp.sum_mapDomain_index (by intro w; simp) (by
    intro w c₁ c₂; rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun _ _ => by simp [star_add]; ring)]
  refine Finsupp.sum_congr fun w₁ _ => ?_
  rw [Finsupp.sum_mapDomain_index (by intro w; simp) (by intro w c₁ c₂; ring)]
  refine Finsupp.sum_congr fun w₂ _ => ?_
  simp only [wordAdj_cons, List.append_assoc, List.singleton_append]

lemma borchersInner_leftMul_add (b : Bool) (α : Fin d) (f₁ f₂ : TestFn4D) (x y : BorchersAlg d) :
    borchersInner S x (leftMulAlg b α (f₁ + f₂) y) =
      borchersInner S x (leftMulAlg b α f₁ y + leftMulAlg b α f₂ y) := by
  rw [borchersInner_add_right]
  unfold borchersInner leftMulAlg
  simp only [Finsupp.lmapDomain_apply]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun w₁ _ => ?_
  rw [Finsupp.sum_mapDomain_index (by intro w; simp) (by intro w c₁ c₂; ring),
    Finsupp.sum_mapDomain_index (by intro w; simp) (by intro w c₁ c₂; ring),
    Finsupp.sum_mapDomain_index (by intro w; simp) (by intro w c₁ c₂; ring),
    ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun w₂ _ => ?_
  rw [S.evalWordDist_append_add, mul_add]

lemma borchersInner_leftMul_smul (b : Bool) (α : Fin d) (c : ℂ) (f : TestFn4D)
    (x y : BorchersAlg d) :
    borchersInner S x (leftMulAlg b α (c • f) y) =
      borchersInner S x (c • leftMulAlg b α f y) := by
  rw [borchersInner_smul_right]
  unfold borchersInner leftMulAlg
  simp only [Finsupp.lmapDomain_apply]
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun w₁ _ => ?_
  rw [Finsupp.sum_mapDomain_index (by intro w; simp) (by intro w c₁ c₂; ring),
    Finsupp.sum_mapDomain_index (by intro w; simp) (by intro w c₁ c₂; ring),
    Finsupp.mul_sum]
  refine Finsupp.sum_congr fun w₂ _ => ?_
  rw [S.evalWordDist_append_smul]; ring

/-! ### Section 2: GNS Null Space, Pre-Hilbert Quotient, and Hilbert Completion -/

/-- The GNS null subspace `N_S = { x ∈ BorchersAlg d | ∀ y, borchersInner S y x = 0 }`. -/
def gnsNullSpace : Submodule ℂ (BorchersAlg d) where
  carrier := { x | ∀ y : BorchersAlg d, borchersInner S y x = 0 }
  zero_mem' := fun y => borchersInner_zero_right S y
  add_mem' := fun hx hy z => by rw [borchersInner_add_right, hx z, hy z, add_zero]
  smul_mem' := fun c _ hx z => by rw [borchersInner_smul_right, hx z, mul_zero]

lemma mem_gnsNullSpace_iff (x : BorchersAlg d) :
    x ∈ gnsNullSpace S ↔ borchersInner S x x = 0 := by
  refine ⟨fun h => h x, fun h y => ?_⟩
  have hcs := borchersInner_cauchy_schwarz S y x
  rw [h, Complex.zero_re, mul_zero] at hcs
  have hnorm0 : ‖borchersInner S y x‖ = 0 := by nlinarith [norm_nonneg (borchersInner S y x)]
  exact norm_eq_zero.mp hnorm0

lemma leftMulAlg_mem_gnsNullSpace (b : Bool) (α : Fin d) (f : TestFn4D)
    {x : BorchersAlg d} (hx : x ∈ gnsNullSpace S) :
    leftMulAlg b α f x ∈ gnsNullSpace S := fun y => by
  have hconj : conjTestFn (conjTestFn f) = f := by ext u; simp [conjTestFn_apply]
  have h := borchersInner_leftMul S (!b) α (conjTestFn f) y x
  rw [Bool.not_not, hconj] at h
  rw [← h]; exact hx _

/-- The pre-Hilbert GNS quotient `BorchersAlg d ⧸ gnsNullSpace S`. -/
def GNSQuot := BorchersAlg d ⧸ gnsNullSpace S

instance instAddCommGroupGNSQuot : AddCommGroup (GNSQuot S) :=
  inferInstanceAs (AddCommGroup (BorchersAlg d ⧸ gnsNullSpace S))

instance instModuleGNSQuot : Module ℂ (GNSQuot S) :=
  inferInstanceAs (Module ℂ (BorchersAlg d ⧸ gnsNullSpace S))

/-- Canonical quotient map `BorchersAlg d →ₗ[ℂ] GNSQuot S`. -/
def gnsQuotMk : BorchersAlg d →ₗ[ℂ] GNSQuot S := (gnsNullSpace S).mkQ

lemma gnsQuotMk_surjective : Function.Surjective (gnsQuotMk S) := Submodule.mkQ_surjective _

lemma gnsQuotMk_eq_zero_iff (x : BorchersAlg d) :
    gnsQuotMk S x = 0 ↔ x ∈ gnsNullSpace S := Submodule.Quotient.mk_eq_zero _

/-- Well-defined inner product on `GNSQuot S`. -/
def gnsQuotInner : GNSQuot S → GNSQuot S → ℂ :=
  Quotient.lift₂ (borchersInner S) fun x₁ y₁ x₂ y₂ hx hy => by
    have hx' : x₁ - x₂ ∈ gnsNullSpace S := (Submodule.quotientRel_def _).mp hx
    have hy' : y₁ - y₂ ∈ gnsNullSpace S := (Submodule.quotientRel_def _).mp hy
    have h1 : borchersInner S x₁ y₁ - borchersInner S x₁ y₂ = 0 := by
      rw [← borchersInner_sub_right]; exact hy' x₁
    have h2 : borchersInner S x₁ y₂ - borchersInner S x₂ y₂ = 0 := by
      rw [← borchersInner_sub_left, ← star_eq_zero, borchersInner_conj_symm]; exact hx' y₂
    linear_combination h1 + h2

lemma gnsQuotInner_mk (x y : BorchersAlg d) :
    gnsQuotInner S (gnsQuotMk S x) (gnsQuotMk S y) = borchersInner S x y := rfl

/-- `InnerProductSpace.Core ℂ` structure on `GNSQuot S`. -/
@[instance_reducible]
def gnsQuotCore : InnerProductSpace.Core ℂ (GNSQuot S) where
  inner := gnsQuotInner S
  conj_inner_symm x y := by
    obtain ⟨x, rfl⟩ := gnsQuotMk_surjective S x
    obtain ⟨y, rfl⟩ := gnsQuotMk_surjective S y
    exact borchersInner_conj_symm S y x
  re_inner_nonneg x := by
    obtain ⟨x, rfl⟩ := gnsQuotMk_surjective S x
    exact (borchersInner_self_im_re S x).2
  definite x hx := by
    obtain ⟨x, rfl⟩ := gnsQuotMk_surjective S x
    exact (gnsQuotMk_eq_zero_iff S x).mpr ((mem_gnsNullSpace_iff S x).mpr hx)
  add_left x y z := by
    obtain ⟨x, rfl⟩ := gnsQuotMk_surjective S x
    obtain ⟨y, rfl⟩ := gnsQuotMk_surjective S y
    obtain ⟨z, rfl⟩ := gnsQuotMk_surjective S z
    exact borchersInner_add_left S x y z
  smul_left x y c := by
    obtain ⟨x, rfl⟩ := gnsQuotMk_surjective S x
    obtain ⟨y, rfl⟩ := gnsQuotMk_surjective S y
    exact borchersInner_smul_left S c x y

instance instNormedAddCommGroupGNSQuot : NormedAddCommGroup (GNSQuot S) :=
  (gnsQuotCore S).toNormedAddCommGroup

instance instInnerProductSpaceGNSQuot : InnerProductSpace ℂ (GNSQuot S) :=
  InnerProductSpace.ofCore (gnsQuotCore S).toCore

lemma gnsQuot_inner_mk (x y : BorchersAlg d) :
    ⟪gnsQuotMk S x, gnsQuotMk S y⟫_ℂ = borchersInner S x y := rfl

/-- The reconstructed complex GNS Hilbert space `H_W := Completion (BorchersAlg d ⧸ N_W)`. -/
abbrev ReconstructedHilbert := UniformSpace.Completion (GNSQuot S)

/-- Isometric embedding of the pre-Hilbert quotient into the complete Hilbert space. -/
def gnsToHilbert : GNSQuot S →ₗᵢ[ℂ] ReconstructedHilbert S where
  toLinearMap := (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := GNSQuot S)).toLinearMap
  norm_map' x := UniformSpace.Completion.norm_coe x

/-- Canonical linear map from the Borchers algebra into `ReconstructedHilbert S`. -/
def gnsEmbed : BorchersAlg d →ₗ[ℂ] ReconstructedHilbert S :=
  (gnsToHilbert S).toLinearMap.comp (gnsQuotMk S)

/-- Image of a single Borchers word in `ReconstructedHilbert S`. -/
def gnsWordVec (w : ReconWord d) : ReconstructedHilbert S :=
  gnsEmbed S (wordSingle w)

/-- Reconstructed vacuum vector `Ω_W = [1] ∈ ReconstructedHilbert S`. -/
def reconstructedΩ : ReconstructedHilbert S := gnsWordVec S []

/-- Dense Borchers domain `D_W = range (gnsEmbed S) ⊆ ReconstructedHilbert S`. -/
def reconstructedDomain : Submodule ℂ (ReconstructedHilbert S) :=
  LinearMap.range (gnsEmbed S)

lemma gnsEmbed_inner (x y : BorchersAlg d) :
    ⟪gnsEmbed S x, gnsEmbed S y⟫_ℂ = borchersInner S x y :=
  (gnsToHilbert S).inner_map_map (gnsQuotMk S x) (gnsQuotMk S y)

lemma gnsWordVec_inner (w₁ w₂ : ReconWord d) :
    ⟪gnsWordVec S w₁, gnsWordVec S w₂⟫_ℂ = evalWordDist S.W (wordAdj w₁ ++ w₂) := by
  rw [gnsWordVec, gnsWordVec, gnsEmbed_inner, borchersInner_wordSingle]

lemma reconstructedΩ_norm : ‖reconstructedΩ S‖ = 1 := by
  have hsq : ‖reconstructedΩ S‖ ^ 2 = 1 := by
    have h := congrArg Complex.re (gnsWordVec_inner S [] [])
    simp only [wordAdj_nil, List.append_nil, S.evalWordDist_nil, Complex.one_re] at h
    simpa only [reconstructedΩ, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using h
  nlinarith [norm_nonneg (reconstructedΩ S)]

lemma reconstructedΩ_mem_domain : reconstructedΩ S ∈ reconstructedDomain S :=
  ⟨wordSingle [], rfl⟩

lemma gnsEmbed_mem_domain (x : BorchersAlg d) : gnsEmbed S x ∈ reconstructedDomain S :=
  ⟨x, rfl⟩

lemma reconstructedDomain_dense : Dense (reconstructedDomain S : Set (ReconstructedHilbert S)) := by
  have hrange : (reconstructedDomain S : Set (ReconstructedHilbert S)) =
      Set.range ((↑) : GNSQuot S → ReconstructedHilbert S) := by
    ext v
    simp only [SetLike.mem_coe, reconstructedDomain, LinearMap.mem_range, gnsEmbed,
      LinearMap.comp_apply, Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨gnsQuotMk S x, rfl⟩
    · rintro ⟨q, rfl⟩; obtain ⟨x, rfl⟩ := gnsQuotMk_surjective S q; exact ⟨x, rfl⟩
  rw [hrange]
  exact UniformSpace.Completion.denseRange_coe

/-! ### Section 3: Reconstructed Smeared Field & Adjoint Operators on `reconstructedDomain S` -/

/-- Lift `leftMulAlg b α f` to an endomorphism of `GNSQuot S`. -/
def gnsQuotFieldOrAdj (b : Bool) (α : Fin d) (f : TestFn4D) : GNSQuot S →ₗ[ℂ] GNSQuot S :=
  Submodule.mapQ (gnsNullSpace S) (gnsNullSpace S) (leftMulAlg b α f)
    (fun _ hx => leftMulAlg_mem_gnsNullSpace S b α f hx)

lemma gnsQuotFieldOrAdj_mk (b : Bool) (α : Fin d) (f : TestFn4D) (x : BorchersAlg d) :
    gnsQuotFieldOrAdj S b α f (gnsQuotMk S x) = gnsQuotMk S (leftMulAlg b α f x) := rfl

/-- Linear isomorphism between `GNSQuot S` and `reconstructedDomain S` induced by `gnsToHilbert S`. -/
def gnsQuotDomEquiv : GNSQuot S ≃ₗ[ℂ] reconstructedDomain S :=
  LinearEquiv.ofBijective
    ({ toFun := fun q => ⟨gnsToHilbert S q, by
        obtain ⟨x, rfl⟩ := gnsQuotMk_surjective S q; exact ⟨x, rfl⟩⟩
       map_add' := fun q₁ q₂ => Subtype.ext ((gnsToHilbert S).map_add q₁ q₂)
       map_smul' := fun c q => Subtype.ext ((gnsToHilbert S).map_smul c q) } :
       GNSQuot S →ₗ[ℂ] reconstructedDomain S)
    ⟨fun q₁ q₂ h => (gnsToHilbert S).injective (congrArg Subtype.val h), fun ⟨v, hv⟩ => by
      rcases hv with ⟨x, rfl⟩
      exact ⟨gnsQuotMk S x, rfl⟩⟩

lemma gnsQuotDomEquiv_mk (x : BorchersAlg d) :
    (gnsQuotDomEquiv S (gnsQuotMk S x) : ReconstructedHilbert S) = gnsEmbed S x := rfl

/-- Unified reconstructed smeared field (`false`) / adjoint (`true`) operator on `reconstructedDomain S`,
`ℂ`-linear in `f : TestFn4D`. -/
def reconstructedFieldOrAdj (b : Bool) (α : Fin d) :
    TestFn4D →ₗ[ℂ] (reconstructedDomain S →ₗ[ℂ] reconstructedDomain S) where
  toFun f :=
    (gnsQuotDomEquiv S).toLinearMap.comp
      ((gnsQuotFieldOrAdj S b α f).comp (gnsQuotDomEquiv S).symm.toLinearMap)
  map_add' f₁ f₂ := by
    refine LinearMap.ext fun ψ => Subtype.ext ?_
    obtain ⟨x, hx⟩ := ψ.2
    have hψ : ψ = gnsQuotDomEquiv S (gnsQuotMk S x) := Subtype.ext hx.symm
    rw [hψ]
    simp only [LinearMap.add_apply, Submodule.coe_add, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, gnsQuotFieldOrAdj_mk, gnsQuotDomEquiv_mk, gnsEmbed]
    rw [← map_add, ← map_add, ← sub_eq_zero, ← map_sub, ← map_sub]
    have hnull : leftMulAlg b α (f₁ + f₂) x - (leftMulAlg b α f₁ x + leftMulAlg b α f₂ x) ∈
        gnsNullSpace S := fun y => by
      rw [borchersInner_sub_right, borchersInner_leftMul_add, sub_self]
    rw [(gnsQuotMk_eq_zero_iff S _).mpr hnull, map_zero]
  map_smul' c f := by
    refine LinearMap.ext fun ψ => Subtype.ext ?_
    obtain ⟨x, hx⟩ := ψ.2
    have hψ : ψ = gnsQuotDomEquiv S (gnsQuotMk S x) := Subtype.ext hx.symm
    rw [hψ]
    simp only [RingHom.id_apply, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      gnsQuotFieldOrAdj_mk, gnsQuotDomEquiv_mk, gnsEmbed]
    rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub, ← map_sub]
    have hnull : leftMulAlg b α (c • f) x - c • leftMulAlg b α f x ∈ gnsNullSpace S := fun y => by
      rw [borchersInner_sub_right, borchersInner_leftMul_smul, sub_self]
    rw [(gnsQuotMk_eq_zero_iff S _).mpr hnull, map_zero]

/-- Reconstructed smeared field operator `φ_α(f)` on `reconstructedDomain S`. -/
def reconstructedField : Fin d → TestFn4D →ₗ[ℂ] (reconstructedDomain S →ₗ[ℂ] reconstructedDomain S) :=
  reconstructedFieldOrAdj S false

/-- Reconstructed smeared adjoint field operator `φ_α†(f)` on `reconstructedDomain S`. -/
def reconstructedFieldAdj : Fin d → TestFn4D →ₗ[ℂ] (reconstructedDomain S →ₗ[ℂ] reconstructedDomain S) :=
  reconstructedFieldOrAdj S true

lemma reconstructedFieldOrAdj_embed (b : Bool) (α : Fin d) (f : TestFn4D) (x : BorchersAlg d) :
    (reconstructedFieldOrAdj S b α f ⟨gnsEmbed S x, gnsEmbed_mem_domain S x⟩ :
      ReconstructedHilbert S) = gnsEmbed S (leftMulAlg b α f x) := by
  have hψ : (⟨gnsEmbed S x, gnsEmbed_mem_domain S x⟩ : reconstructedDomain S) =
      gnsQuotDomEquiv S (gnsQuotMk S x) := rfl
  rw [hψ]
  simp [reconstructedFieldOrAdj, gnsQuotFieldOrAdj_mk, gnsQuotDomEquiv_mk]

lemma reconstructedFieldOrAdj_wordVec (b : Bool) (α : Fin d) (f : TestFn4D) (w : ReconWord d) :
    (reconstructedFieldOrAdj S b α f ⟨gnsWordVec S w, gnsEmbed_mem_domain S _⟩ :
      ReconstructedHilbert S) = gnsWordVec S ((b, α, f) :: w) := by
  dsimp only [gnsWordVec]
  rw [reconstructedFieldOrAdj_embed]
  simp [wordSingle, leftMulAlg_single]

lemma reconstructedField_adj_inner (α : Fin d) (f : TestFn4D) (ψ χ : reconstructedDomain S) :
    ⟪(reconstructedField S α f ψ : ReconstructedHilbert S), (χ : ReconstructedHilbert S)⟫_ℂ =
      ⟪(ψ : ReconstructedHilbert S),
        (reconstructedFieldAdj S α (conjTestFn f) χ : ReconstructedHilbert S)⟫_ℂ := by
  obtain ⟨x, hx⟩ := ψ.2
  obtain ⟨y, hy⟩ := χ.2
  have hψ : ψ = ⟨gnsEmbed S x, gnsEmbed_mem_domain S x⟩ := Subtype.ext hx.symm
  have hχ : χ = ⟨gnsEmbed S y, gnsEmbed_mem_domain S y⟩ := Subtype.ext hy.symm
  rw [hψ, hχ, reconstructedField, reconstructedFieldAdj, reconstructedFieldOrAdj_embed,
    reconstructedFieldOrAdj_embed, gnsEmbed_inner, gnsEmbed_inner]
  exact borchersInner_leftMul S false α f x y

lemma reconstructedField_weak_continuous (α : Fin d) (φ ψ : reconstructedDomain S) :
    Continuous fun f : TestFn4D =>
      ⟪(φ : ReconstructedHilbert S), (reconstructedField S α f ψ : ReconstructedHilbert S)⟫_ℂ := by
  obtain ⟨x, hx⟩ := φ.2
  obtain ⟨y, hy⟩ := ψ.2
  have hφ : φ = ⟨gnsEmbed S x, gnsEmbed_mem_domain S x⟩ := Subtype.ext hx.symm
  have hψ : ψ = ⟨gnsEmbed S y, gnsEmbed_mem_domain S y⟩ := Subtype.ext hy.symm
  rw [hφ, hψ]
  have heq : (fun f : TestFn4D =>
      ⟪gnsEmbed S x, (reconstructedField S α f ⟨gnsEmbed S y, gnsEmbed_mem_domain S y⟩ :
        ReconstructedHilbert S)⟫_ℂ) =
      fun f => ∑ w₁ ∈ x.support, ∑ w₂ ∈ y.support,
        star (x w₁) * y w₂ * evalWordDist S.W (wordAdj w₁ ++ (false, α, f) :: w₂) := by
    funext f
    rw [reconstructedField, reconstructedFieldOrAdj_embed, gnsEmbed_inner]
    unfold borchersInner leftMulAlg
    simp only [Finsupp.lmapDomain_apply]
    change ∑ w₁ ∈ x.support, _ = _
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    dsimp only
    rw [Finsupp.sum_mapDomain_index (by intro w; simp) (by intro w c₁ c₂; ring)]
    rfl
  rw [heq]
  refine continuous_finsetSum x.support fun w₁ _ => continuous_finsetSum y.support fun w₂ _ => ?_
  exact continuous_const.mul (S.continuous_evalWordDist_append (wordAdj w₁) w₂ false α)

lemma reconstructedFieldOrAdj_vac_continuous (b : Bool) (α : Fin d) :
    Continuous fun f : TestFn4D =>
      (reconstructedFieldOrAdj S b α f ⟨reconstructedΩ S, reconstructedΩ_mem_domain S⟩ :
        ReconstructedHilbert S) := by
  let T : TestFn4D →ₗ[ℂ] ReconstructedHilbert S :=
    { toFun := fun f =>
        (reconstructedFieldOrAdj S b α f ⟨reconstructedΩ S, reconstructedΩ_mem_domain S⟩ :
          ReconstructedHilbert S)
      map_add' := fun f₁ f₂ => by rw [map_add]; rfl
      map_smul' := fun c f => by rw [map_smul]; rfl }
  have hnorm_sq : Continuous fun f : TestFn4D => ‖T f‖ ^ 2 := by
    have heq : (fun f : TestFn4D => ‖T f‖ ^ 2) = fun f =>
        (S.W ![!b, b] ![α, α] (prodSchwartz ![conjTestFn f, f])).re := by
      funext f
      have h1 : ⟪T f, T f⟫_ℂ = S.W ![!b, b] ![α, α] (prodSchwartz ![conjTestFn f, f]) := by
        have hTf : T f = gnsWordVec S [(b, α, f)] :=
          reconstructedFieldOrAdj_wordVec S b α f []
        rw [hTf, gnsWordVec_inner]
        have hw : wordAdj [(b, α, f)] ++ [(b, α, f)] =
            List.ofFn fun k : Fin 2 => ((![!b, b] : Fin 2 → Bool) k, (![α, α] : Fin 2 → Fin d) k,
              (![conjTestFn f, f] : Fin 2 → TestFn4D) k) := by
          simp [wordAdj]
        rw [hw, evalWordDist_ofFn]
      have hre := congrArg Complex.re h1
      simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using hre
    rw [heq]
    refine Complex.continuous_re.comp ((continuous_temperedDist_prodSchwartz (S.W ![!b, b] ![α, α])).comp ?_)
    exact continuous_pi fun k => by fin_cases k; exacts [continuous_conjTestFn, continuous_id]
  refine continuous_of_continuousAt_zero T.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have h0 : ContinuousAt (fun f : TestFn4D => ‖T f‖ ^ 2) 0 := hnorm_sq.continuousAt
  rw [ContinuousAt, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at h0
  have hsqrt : Tendsto (fun f : TestFn4D => Real.sqrt (‖T f‖ ^ 2)) (𝓝 0) (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h0
  change Tendsto (fun f : TestFn4D => ‖T f‖) (𝓝 0) (𝓝 0)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end BorchersForm

end
end SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
