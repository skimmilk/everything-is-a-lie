/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E8.DominantUniqueness
import EverythingIsALie.CompactLie.E8.WeylAndSubgroups
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# `E₈` Positive Roots, Simple Reflections, Dominant Orbits, and Weyl Denominator Product Identity

Foundational root-system and group-ring infrastructure for the all-weight `E₈` character ring:
1. Polymorphic `Fintype` wrappers preventing kernel reduction of the `696,729,600`-element Weyl
   group `W(E₈)`.
2. Weight geometry (`e8Inner`, `e8Height`, `e8NormSq`, fundamental weights `e8FundWeight`,
   `e8DomWeight`, `e8AdjFundWt`), the `120` positive roots `e8PosRoots` (`∑ α = 2 ρ`), the `8`
   simple reflections `e8Refl` generating `W(E₈)`, central inversion `e8NegOne = -1 ∈ W(E₈)`,
   dominant-orbit existence and uniqueness (reusing `e8_weyl_dominant_unique`), and strict
   dominant height maximality.
3. The group ring `E8Alg = ℤ[P(E₈)]`, the exact **120-root Weyl denominator product identity**
   `e8WeylDenom θ = ∏_{α ∈ Φ⁺} (e^{i α·θ/2} - e^{-i α·θ/2}) = 2^{120} ∏_{α ∈ Φ⁺} sin(α·θ/2)`,
   regularity `‖e8WeylDenom θ‖² > 0`, and dense cancellation on `T⁸`.
-/

namespace EverythingIsALie.CompactLie.E8Chars
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.E8 EverythingIsALie.CompactLie.E8Group
noncomputable section

abbrev E8Alg := AddMonoidAlgebra ℤ (Fin 8 → ℤ)

/-! ### 0. Polymorphic `Fintype` Helpers (Preventing `696,729,600`-Element Enumeration Reduction) -/

def e8FrozenUniv (α : Type*) [Fintype α] : Finset α :=
  Classical.choose (⟨Finset.univ, rfl⟩ : ∃ s : Finset α, s = Finset.univ)
lemma e8FrozenUniv_eq (α : Type*) [Fintype α] : e8FrozenUniv α = Finset.univ :=
  Classical.choose_spec (⟨Finset.univ, rfl⟩ : ∃ s : Finset α, s = Finset.univ)
lemma mem_e8FrozenUniv {α : Type*} [Fintype α] (a : α) : a ∈ e8FrozenUniv α := by
  rw [e8FrozenUniv_eq]; exact Finset.mem_univ a
lemma sum_e8FrozenUniv {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M] (f : α → M) :
    ∑ a ∈ e8FrozenUniv α, f a = ∑ a : α, f a := by rw [e8FrozenUniv_eq]

def e8WeylSet : Finset E8Weyl := e8FrozenUniv E8Weyl
lemma mem_e8WeylSet (w : E8Weyl) : w ∈ e8WeylSet := mem_e8FrozenUniv w
lemma e8WeylSet_sum_eq {M : Type*} [AddCommMonoid M] (f : E8Weyl → M) :
    ∑ w ∈ e8WeylSet, f w = ∑ w : E8Weyl, f w := sum_e8FrozenUniv f

lemma e8Fintype_exists_max {α : Type*} [Fintype α] [Nonempty α] (f : α → ℤ) :
    ∃ a : α, ∀ b : α, f b ≤ f a :=
  let ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset α) f Finset.univ_nonempty
  ⟨a, fun b => ha b (Finset.mem_univ b)⟩

lemma e8Fintype_sum_equiv_of {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M]
    (e : α ≃ α) (f g : α → M) (h : ∀ a, f a = g (e a)) :
    ∑ a : α, f a = ∑ a : α, g a := Fintype.sum_equiv e f g h

lemma e8Fintype_prod_equiv_of {α : Type*} [Fintype α] {M : Type*} [CommMonoid M]
    (e : α ≃ α) (f g : α → M) (h : ∀ a, f a = g (e a)) :
    ∏ a : α, f a = ∏ a : α, g a := Fintype.prod_equiv e f g h

lemma e8Fintype_prod_eq_zero_of {α : Type*} [Fintype α] {M : Type*} [CommMonoidWithZero M]
    (a : α) (f : α → M) (ha : f a = 0) : ∏ b : α, f b = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ a) ha

lemma e8Fintype_prod_pos_of {α : Type*} [Fintype α] (f : α → ℝ) (h : ∀ b : α, 0 < f b) :
    0 < ∏ b : α, f b := Finset.prod_pos fun b _ => h b

lemma e8Fintype_prod_congr_of {α : Type*} [Fintype α] {M : Type*} [CommMonoid M]
    {f g : α → M} (h : ∀ a : α, f a = g a) : ∏ a : α, f a = ∏ a : α, g a :=
  Finset.prod_congr rfl fun a _ => h a

/-! ### 1. Weight Geometry, Positive Roots, Simple Reflections, and Dominant Orbits -/

def e8Inner (x y : Fin 8 → ℤ) : ℤ := x ⬝ᵥ (e8Gram *ᵥ y)
def e8Height (c : Fin 8 → ℤ) : ℤ := e8Inner c e8Rho
def e8NormSq (c : Fin 8 → ℤ) : ℤ := e8Inner c c

lemma e8Gram_symm (i j : Fin 8) : e8Gram i j = e8Gram j i := by
  fin_cases i <;> fin_cases j <;> decide

lemma e8Cartan_symm (i j : Fin 8) : e8Cartan i j = e8Cartan j i := by
  fin_cases i <;> fin_cases j <;> decide

lemma e8Inner_comm (x y : Fin 8 → ℤ) : e8Inner x y = e8Inner y x := by
  simp only [e8Inner, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [e8Gram_symm i j]; ring

lemma e8Inner_add_left (a b c : Fin 8 → ℤ) : e8Inner (a + b) c = e8Inner a c + e8Inner b c := add_dotProduct a b _
lemma e8Inner_add_right (a b c : Fin 8 → ℤ) : e8Inner a (b + c) = e8Inner a b + e8Inner a c := by
  rw [e8Inner, Matrix.mulVec_add, dotProduct_add]; rfl
lemma e8Inner_neg_left (a b : Fin 8 → ℤ) : e8Inner (-a) b = -e8Inner a b := neg_dotProduct a _
lemma e8Inner_smul_left (k : ℤ) (a b : Fin 8 → ℤ) : e8Inner (k • a) b = k * e8Inner a b := smul_dotProduct k a _
lemma e8Inner_smul (w : E8Weyl) (a b : Fin 8 → ℤ) : e8Inner (w • a) (w • b) = e8Inner a b := e8Gram_smul_dot w a b

lemma e8Height_add (a b : Fin 8 → ℤ) : e8Height (a + b) = e8Height a + e8Height b := e8Inner_add_left a b e8Rho
lemma e8Height_neg (a : Fin 8 → ℤ) : e8Height (-a) = -e8Height a := e8Inner_neg_left a e8Rho
lemma e8Height_smul (k : ℤ) (a : Fin 8 → ℤ) : e8Height (k • a) = k * e8Height a := e8Inner_smul_left k a e8Rho
lemma e8Height_zero : e8Height 0 = 0 := by decide

lemma e8Gram_mulVec_simpleRoot (i : Fin 8) : e8Gram *ᵥ e8SimpleRoot i = Pi.single i 1 := by
  ext j
  have h := congrFun (congrFun e8Gram_mul_e8Cartan j) i
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.mulVec, dotProduct, e8SimpleRoot,
    Pi.single_apply, e8Cartan_symm i] at h ⊢
  exact h

lemma e8Height_simpleRoot (i : Fin 8) : e8Height (e8SimpleRoot i) = 1 := by
  rw [e8Height, e8Inner_comm, e8Inner, e8Gram_mulVec_simpleRoot, dotProduct_single, mul_one]
  fin_cases i <;> rfl

lemma e8NormSq_nonneg (c : Fin 8 → ℤ) : 0 ≤ e8NormSq c := (e8Gram_pos_def c).1
lemma e8NormSq_smul (w : E8Weyl) (c : Fin 8 → ℤ) : e8NormSq (w • c) = e8NormSq c := e8Inner_smul w c c
lemma e8NormSq_rho_add (x : Fin 8 → ℤ) :
    e8NormSq (e8Rho + x) = e8NormSq e8Rho + 2 * e8Height x + e8NormSq x := by
  rw [e8NormSq, e8Inner_add_left, e8Inner_add_right, e8Inner_add_right, e8Inner_comm e8Rho x]
  unfold e8Height e8NormSq; ring

def e8FundWeight (i : Fin 8) : Fin 8 → ℤ := Pi.single i 1
def e8DomWeight (lam : Fin 8 → ℕ) : Fin 8 → ℤ := fun i => (lam i : ℤ)
def e8IsDom (c : Fin 8 → ℤ) : Prop := ∀ i : Fin 8, 0 ≤ c i
def e8AdjFundWt : Fin 8 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 1]

lemma e8DomWeight_eq_sum (lam : Fin 8 → ℕ) : e8DomWeight lam = ∑ i : Fin 8, (lam i : ℤ) • e8FundWeight i := by
  ext j; simp [e8DomWeight, e8FundWeight, Finset.sum_apply, Pi.single_apply]
lemma e8DomWeight_injective : Function.Injective e8DomWeight := fun _ _ h => funext fun i => Int.ofNat.inj (congrFun h i)
lemma e8DomWeight_zero : e8DomWeight 0 = 0 := rfl
lemma e8_coroot_domWeight (lam : Fin 8 → ℕ) (i : Fin 8) : e8SimpleCoroots i ⬝ᵥ e8DomWeight lam = (lam i : ℤ) := by
  simp [e8SimpleCoroots, e8DomWeight]
lemma e8_rho_add_domWeight_strictDom (lam : Fin 8 → ℕ) : e8CompactWeylData.IsStrictDom (e8Rho + e8DomWeight lam) := fun i => by
  change 0 < e8SimpleCoroots i ⬝ᵥ (e8Rho + e8DomWeight lam)
  rw [dotProduct_add, e8_coroot_domWeight, show e8SimpleCoroots i ⬝ᵥ e8Rho = 1 by fin_cases i <;> decide]; omega
lemma e8_eq_domWeight_of_isDom {c : Fin 8 → ℤ} (hc : e8IsDom c) : c = e8DomWeight (fun i => (c i).toNat) :=
  funext fun i => (Int.toNat_of_nonneg (hc i)).symm
lemma e8_strictDom_iff_exists_domWeight (s : Fin 8 → ℤ) :
    e8CompactWeylData.IsStrictDom s ↔ ∃ lam : Fin 8 → ℕ, s = e8Rho + e8DomWeight lam := by
  refine ⟨fun hs => ⟨fun i => (s i - 1).toNat, funext fun i => ?_⟩, fun ⟨lam, h⟩ => h ▸ e8_rho_add_domWeight_strictDom lam⟩
  have hi : 0 < s i := by simpa [e8CompactWeylData, e8SimpleCoroots] using hs i
  have hr : e8Rho i = 1 := by fin_cases i <;> rfl
  simp only [Pi.add_apply, hr, e8DomWeight]; omega
lemma e8Height_nonneg_of_isDom {c : Fin 8 → ℤ} (hc : e8IsDom c) : 0 ≤ e8Height c := by
  have hpos (i : Fin 8) : 0 < (e8Gram *ᵥ e8Rho) i := by fin_cases i <;> decide
  unfold e8Height e8Inner dotProduct; exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (le_of_lt (hpos i))
lemma e8Height_domWeight_nonneg (lam : Fin 8 → ℕ) : 0 ≤ e8Height (e8DomWeight lam) :=
  e8Height_nonneg_of_isDom fun i => Int.natCast_nonneg (lam i)

lemma e8Refl_mul_self (i : Fin 8) : e8Refl i * e8Refl i = 1 := E8Weyl.ext (by fin_cases i <;> decide)
lemma e8Refl_inv' (i : Fin 8) : (e8Refl i)⁻¹ = e8Refl i := inv_eq_of_mul_eq_one_left (e8Refl_mul_self i)
lemma e8NegOne_mul_self : e8NegOne * e8NegOne = 1 :=
  E8Weyl.ext (by change (-1 : Matrix (Fin 8) (Fin 8) ℤ) * (-1) = 1; simp)
lemma e8NegOne_inv : e8NegOne⁻¹ = e8NegOne := inv_eq_of_mul_eq_one_left e8NegOne_mul_self
lemma e8NegOne_det : e8NegOne.val.det = 1 := by
  change (-1 : Matrix (Fin 8) (Fin 8) ℤ).det = 1
  rw [Matrix.det_neg, Fintype.card_fin, Matrix.det_one]; norm_num
lemma e8NegOne_sign : e8WeylSign e8NegOne = 1 := by simp [e8WeylSign, e8NegOne_det]
lemma e8_sign_sq (w : E8Weyl) : (e8WeylSign w : ℤ) * (e8WeylSign w : ℤ) = 1 := by
  rcases Int.units_eq_one_or (e8WeylSign w) with h | h <;> simp [h]

lemma e8Height_refl_smul (i : Fin 8) (c : Fin 8 → ℤ) : e8Height (e8Refl i • c) = e8Height c - c i := by
  rw [e8Refl_mulVec, sub_eq_add_neg, e8Height_add, e8Height_neg, e8Height_smul, e8Height_simpleRoot]; ring

/-- Every positive `E₈` root has strictly positive height (purely algebraic from `e8_root_partition_and_positivity`). -/
lemma e8_posRoots_height_pos : ∀ α ∈ e8PosRoots, 0 < e8Height α := fun α hα => by
  have hge := e8_root_partition_and_positivity.2.2.2.2.2.2.1 α hα
  have hmem : α ∈ CompactE8.e8Roots := by
    rw [← e8_root_partition_and_positivity.2.2.2.2.1]; exact Finset.mem_union_left _ hα
  have hnorm : α ⬝ᵥ (e8Gram *ᵥ α) = 2 := (e8_mem_roots_of_norm2 α).mpr hmem
  have hne : e8Gram *ᵥ α ≠ 0 := fun h0 => by rw [h0, dotProduct_zero] at hnorm; norm_num at hnorm
  obtain ⟨j, hj⟩ : ∃ j : Fin 8, 0 < (e8Gram *ᵥ α) j := by
    by_contra hall; push Not at hall; exact hne (funext fun i => le_antisymm (hall i) (hge i))
  rw [e8Height, e8Inner_comm, e8Inner, dotProduct]
  have hrho (i : Fin 8) : e8Rho i = 1 := by fin_cases i <;> rfl
  simp_rw [hrho, one_mul]
  exact Finset.sum_pos' (fun i _ => hge i) ⟨j, Finset.mem_univ j, hj⟩

/-- Simple reflections negate `α_i`, shift `ρ ↦ ρ - α_i`, and permute `e8PosRoots \ {α_i}`
(proved purely algebraically with zero enumeration of the `120` roots). -/
lemma e8Refl_posRoots (i : Fin 8) :
    e8Refl i • e8SimpleRoot i = -e8SimpleRoot i ∧ e8Refl i • e8Rho = e8Rho - e8SimpleRoot i ∧
    e8SimpleRoot i ∈ e8PosRoots ∧ ∀ α ∈ e8PosRoots, α ≠ e8SimpleRoot i → e8Refl i • α ∈ e8PosRoots := by
  have hdiag : e8SimpleRoot i i = 2 := by fin_cases i <;> decide
  have hrhoi : e8Rho i = 1 := by fin_cases i <;> rfl
  have hself : e8Refl i • e8SimpleRoot i = -e8SimpleRoot i := by
    rw [e8Refl_mulVec, hdiag]; ext j; simp; ring
  have hrho : e8Refl i • e8Rho = e8Rho - e8SimpleRoot i := by
    rw [e8Refl_mulVec, hrhoi, one_smul]
  have hroot_mem : e8SimpleRoot i ∈ CompactE8.e8Roots :=
    (e8_mem_roots_of_norm2 _).mp (by rw [e8Gram_mulVec_simpleRoot, dotProduct_single, mul_one, hdiag])
  have hpos_mem : e8SimpleRoot i ∈ e8PosRoots := by
    rw [← e8_root_partition_and_positivity.2.2.2.2.1] at hroot_mem
    rcases Finset.mem_union.mp hroot_mem with hp | hn
    · exact hp
    · have hle := e8_root_partition_and_positivity.2.2.2.2.2.2.2 _ hn i
      rw [e8Gram_mulVec_simpleRoot, Pi.single_eq_same] at hle; omega
  refine ⟨hself, hrho, hpos_mem, fun α hα hne => ?_⟩
  have hα_root : α ∈ CompactE8.e8Roots := by
    rw [← e8_root_partition_and_positivity.2.2.2.2.1]; exact Finset.mem_union_left _ hα
  have hr_root : e8Refl i • α ∈ CompactE8.e8Roots := e8Weyl_mem_roots (e8Refl i) hα_root
  rw [← e8_root_partition_and_positivity.2.2.2.2.1] at hr_root
  rcases Finset.mem_union.mp hr_root with hp | hn
  · exact hp
  · exfalso
    have hge := e8_root_partition_and_positivity.2.2.2.2.2.2.1 α hα
    have hgram_refl (j : Fin 8) (hji : j ≠ i) : (e8Gram *ᵥ (e8Refl i • α)) j = (e8Gram *ᵥ α) j := by
      rw [e8Refl_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, e8Gram_mulVec_simpleRoot]
      simp [Pi.single_eq_of_ne hji]
    have hzero_ne (j : Fin 8) (hji : j ≠ i) : (e8Gram *ᵥ α) j = 0 := by
      have h1 := hge j
      have h2 := e8_root_partition_and_positivity.2.2.2.2.2.2.2 _ hn j
      rw [hgram_refl j hji] at h2; omega
    set k : ℤ := (e8Gram *ᵥ α) i
    have hvec : e8Gram *ᵥ α = k • Pi.single i 1 := funext fun j => by
      by_cases hji : j = i
      · subst hji; simp [k]
      · simp [hzero_ne j hji, Pi.single_eq_of_ne hji]
    have hα_eq : α = k • e8SimpleRoot i := by
      have hm := congrArg (e8Cartan *ᵥ ·) hvec
      rw [Matrix.mulVec_mulVec, e8Cartan_mul_e8Gram, Matrix.one_mulVec, Matrix.mulVec_smul] at hm
      rw [hm]; congr 1; ext j; simp [e8SimpleRoot, Matrix.mulVec_single, e8Cartan_symm j i]
    have hnorm : α ⬝ᵥ (e8Gram *ᵥ α) = 2 := (e8_mem_roots_of_norm2 α).mpr hα_root
    rw [hvec, hα_eq, smul_dotProduct, dotProduct_smul, dotProduct_single, mul_one, hdiag, smul_eq_mul, smul_eq_mul] at hnorm
    have hk_nn : 0 ≤ k := hge i
    have hk1 : k = 1 := by nlinarith
    rw [hk1, one_smul] at hα_eq
    exact hne hα_eq

/-- Every weight in `P(E₈)` has a dominant representative in its `W(E₈)`-orbit. -/
theorem e8_exists_dom_in_orbit (c : Fin 8 → ℤ) : ∃ w : E8Weyl, e8IsDom (w • c) := by
  have : Nonempty E8Weyl := ⟨1⟩
  obtain ⟨w, hmax⟩ := e8Fintype_exists_max (fun w : E8Weyl => e8Height (w • c))
  refine ⟨w, fun i => ?_⟩; by_contra hlt; push Not at hlt
  have hle := hmax (e8Refl i * w); rw [mul_smul, e8Height_refl_smul] at hle; omega

/-- **Uniqueness of the dominant weight in every `W(E₈)`-orbit** (directly reusing
`e8_weyl_dominant_unique` from `CompactE8DominantUniqueness`). -/
theorem e8_dominant_orbit_unique {c₁ c₂ : Fin 8 → ℤ} (h1 : e8IsDom c₁) (h2 : e8IsDom c₂)
    (w : E8Weyl) (hw : w • c₁ = c₂) : c₁ = c₂ := by
  let x₁ : Fin 8 → ℝ := fun i => (c₁ i : ℝ)
  let x₂ : Fin 8 → ℝ := fun i => (c₂ i : ℝ)
  let φ₁ : Fin 8 → ℝ := e8AngleFromCartan (e8GramR *ᵥ x₁)
  let φ₂ : Fin 8 → ℝ := e8AngleFromCartan (e8GramR *ᵥ x₂)
  have hp1 : e8SimpleRootPair φ₁ = x₁ := by
    rw [e8SimpleRootPair_angleFromCartan, Matrix.mulVec_mulVec, e8CartanR_mul_e8GramR, Matrix.one_mulVec]
  have hp2 : e8SimpleRootPair φ₂ = x₂ := by
    rw [e8SimpleRootPair_angleFromCartan, Matrix.mulVec_mulVec, e8CartanR_mul_e8GramR, Matrix.one_mulVec]
  have hd1 : IsDominantE8Cartan φ₁ := fun i => by
    change 0 ≤ e8SimpleRootPair φ₁ i; rw [hp1]; dsimp only [x₁]; exact_mod_cast h1 i
  have hd2 : IsDominantE8Cartan φ₂ := fun i => by
    change 0 ≤ e8SimpleRootPair φ₂ i; rw [hp2]; dsimp only [x₂]; exact_mod_cast h2 i
  have hact : e8WeylCartanAct w φ₁ = φ₂ := e8SimpleRootPair_injective <| by
    rw [e8SimpleRootPair_weylCartanAct, hp1, hp2]
    funext i
    have hi := congrFun hw i
    change ∑ j : Fin 8, (w.val i j : ℝ) * (c₁ j : ℝ) = (c₂ i : ℝ)
    change ∑ j : Fin 8, w.val i j * c₁ j = c₂ i at hi
    exact_mod_cast hi
  have hφeq : φ₁ = φ₂ := e8_weyl_dominant_unique hd1 hd2 hact
  funext i
  have hi : x₁ i = x₂ i := by rw [← hp1, ← hp2, hφeq]
  exact Int.cast_injective hi

/-- Every dominant weight `c` strictly maximizes `e8Height` on its `W(E₈)`-orbit. -/
theorem e8_dom_strict_max_height {c : Fin 8 → ℤ} (hc : e8IsDom c) (w : E8Weyl) :
    w • c = c ∨ e8Height (w • c) < e8Height c := by
  have : Nonempty E8Weyl := ⟨1⟩
  obtain ⟨u, hmax⟩ := e8Fintype_exists_max (fun u : E8Weyl => e8Height (u • c))
  have hdom_of_max (z : E8Weyl) (hz : ∀ y : E8Weyl, e8Height (y • c) ≤ e8Height (z • c)) : e8IsDom (z • c) := fun i => by
    by_contra hlt; push Not at hlt; have hle := hz (e8Refl i * z); rw [mul_smul, e8Height_refl_smul] at hle; omega
  have huc : u • c = c := e8_dominant_orbit_unique (hdom_of_max u hmax) hc u⁻¹ (by rw [inv_smul_smul])
  have hle : e8Height (w • c) ≤ e8Height c := by simpa [huc] using hmax w
  by_cases heq : e8Height (w • c) = e8Height c
  · left; exact e8_dominant_orbit_unique (hdom_of_max w fun y => (hmax y).trans (by rw [huc, heq])) hc w⁻¹ (by rw [inv_smul_smul])
  · exact Or.inr (lt_of_le_of_ne hle heq)

/-! ### 2. Group Ring `ℤ[P(E₈)]`, Exact 120-Root Weyl Denominator Product Identity, and Dense Cancellation -/

def e8AlgAct (w : E8Weyl) : E8Alg →+* E8Alg :=
  AddMonoidAlgebra.mapDomainRingHom ℤ ⟨⟨(w • ·), Matrix.mulVec_zero _⟩, fun a b => Matrix.mulVec_add w.val a b⟩
def e8AlgEval (θ : Fin 8 → ℝ) : E8Alg →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift (R := ℤ) (M := Fin 8 → ℤ) (A := ℂ)
    ⟨⟨fun x => torusChar 8 (Multiplicative.toAdd x) θ, by simp [torusChar]⟩, fun a b => (torusChar_add 8 _ _ θ).symm⟩
def e8AlgAlt (s : Fin 8 → ℤ) : E8Alg := ∑ w ∈ e8WeylSet, (e8WeylSign w : ℤ) • AddMonoidAlgebra.single (w • s) 1
def e8AlgDenom : E8Alg := e8AlgAlt e8Rho
def e8AlgDenomProd : E8Alg := AddMonoidAlgebra.single e8Rho 1 * ∏ α ∈ e8PosRoots, (1 - AddMonoidAlgebra.single (-α) 1)
def e8WeylAlt (s : Fin 8 → ℤ) (θ : Fin 8 → ℝ) : ℂ := weylAlt e8CompactWeylData s θ
def e8WeylDenomProd (θ : Fin 8 → ℝ) : ℂ := torusChar 8 e8Rho θ * ∏ α ∈ e8PosRoots, (1 - torusChar 8 (-α) θ)

lemma e8AlgAct_coeff (w : E8Weyl) (p : E8Alg) (c : Fin 8 → ℤ) : (e8AlgAct w p).coeff c = p.coeff (w⁻¹ • c) := by
  have hinj : Function.Injective (fun x : Fin 8 → ℤ => w • x) := fun _ _ h => by simpa [inv_smul_smul] using congrArg (w⁻¹ • ·) h
  change (Finsupp.mapDomain (w • ·) p.coeff) c = p.coeff (w⁻¹ • c)
  simpa [smul_inv_smul] using Finsupp.mapDomain_apply hinj p.coeff (w⁻¹ • c)
lemma e8AlgAct_single (w : E8Weyl) (c : Fin 8 → ℤ) (m : ℤ) :
    e8AlgAct w (AddMonoidAlgebra.single c m) = AddMonoidAlgebra.single (w • c) m := AddMonoidAlgebra.mapDomain_single
lemma e8AlgAct_one (p : E8Alg) : e8AlgAct 1 p = p := AddMonoidAlgebra.ext (Finsupp.ext fun c => by simp [e8AlgAct_coeff])
lemma e8AlgAct_mul_act (w₁ w₂ : E8Weyl) (p : E8Alg) : e8AlgAct (w₁ * w₂) p = e8AlgAct w₁ (e8AlgAct w₂ p) :=
  AddMonoidAlgebra.ext (Finsupp.ext fun c => by simp [e8AlgAct_coeff, mul_smul])
lemma e8AlgAct_smul (w : E8Weyl) (k : ℤ) (p : E8Alg) : e8AlgAct w (k • p) = k • e8AlgAct w p :=
  AddMonoidAlgebra.ext (Finsupp.ext fun c => by simp)
lemma e8AlgEval_single (θ : Fin 8 → ℝ) (c : Fin 8 → ℤ) (m : ℤ) :
    e8AlgEval θ (AddMonoidAlgebra.single c m) = (m : ℂ) * torusChar 8 c θ := by simp [e8AlgEval]
lemma e8AlgEval_smul (θ : Fin 8 → ℝ) (k : ℤ) (p : E8Alg) : e8AlgEval θ (k • p) = (k : ℂ) * e8AlgEval θ p := by
  simp [zsmul_eq_mul]
lemma e8AlgEval_algAlt (s : Fin 8 → ℤ) (θ : Fin 8 → ℝ) : e8AlgEval θ (e8AlgAlt s) = e8WeylAlt s θ := by
  rw [e8AlgAlt, map_sum, e8WeylAlt, weylAlt, ← sum_e8FrozenUniv]
  exact Finset.sum_congr rfl fun w _ => by rw [e8AlgEval_smul, e8AlgEval_single, Int.cast_one, one_mul]; rfl

lemma e8AlgAlt_coeff (s c : Fin 8 → ℤ) :
    (e8AlgAlt s).coeff c = ∑ w ∈ e8WeylSet, (e8WeylSign w : ℤ) * (AddMonoidAlgebra.single (w • s) (1 : ℤ)).coeff c := by
  simp only [e8AlgAlt, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

lemma e8AlgAlt_smul (w₀ : E8Weyl) (s : Fin 8 → ℤ) : e8AlgAlt (w₀ • s) = (e8WeylSign w₀ : ℤ) • e8AlgAlt s := by
  unfold e8AlgAlt; rw [Finset.smul_sum]
  refine Finset.sum_bij (fun w _ => w * w₀) (fun _ _ => mem_e8WeylSet _) (fun _ _ _ _ h => mul_right_cancel h)
    (fun u _ => ⟨u * w₀⁻¹, mem_e8WeylSet _, by simp⟩) (fun w _ => ?_)
  rw [map_mul, Units.val_mul, ← smul_smul, show (w * w₀) • s = w • w₀ • s from mul_smul w w₀ s]
  rcases Int.units_eq_one_or (e8WeylSign w₀) with h | h <;> simp [h, mul_comm]

lemma e8AlgAct_algAlt (w₀ : E8Weyl) (s : Fin 8 → ℤ) : e8AlgAct w₀ (e8AlgAlt s) = (e8WeylSign w₀ : ℤ) • e8AlgAlt s := by
  unfold e8AlgAlt; rw [map_sum, Finset.smul_sum]; simp_rw [e8AlgAct_smul, e8AlgAct_single]
  refine Finset.sum_bij (fun w _ => w₀ * w) (fun _ _ => mem_e8WeylSet _) (fun _ _ _ _ h => mul_left_cancel h)
    (fun u _ => ⟨w₀⁻¹ * u, mem_e8WeylSet _, by simp⟩) (fun w _ => ?_)
  rw [map_mul, Units.val_mul, ← smul_smul, show (w₀ * w) • s = w₀ • w • s from mul_smul w₀ w s]
  rcases Int.units_eq_one_or (e8WeylSign w₀) with h | h <;> simp [h]

lemma e8AlgAlt_eq_zero_of_odd_fix {w : E8Weyl} {s : Fin 8 → ℤ} (hfix : w • s = s) (hodd : e8WeylSign w = -1) :
    e8AlgAlt s = 0 := by
  have h := e8AlgAlt_smul w s; rw [hfix, hodd] at h
  refine AddMonoidAlgebra.ext (Finsupp.ext fun c => ?_)
  have hc := congrArg (fun p : E8Alg => p.coeff c) h
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, Units.val_neg, Units.val_one, neg_one_mul] at hc
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; omega

/-- **Exact Algebraic `E₈` Weyl Denominator Product Identity** in `ℤ[P(E₈)]`:
`Δ = e^ρ ∏_{α ∈ Φ⁺} (1 - e^{-α})` (`120` positive roots, proved algebraically with zero enumeration). -/
theorem e8_algDenom_eq_prod : e8AlgDenom = e8AlgDenomProd := by
  have hskew_refl (i : Fin 8) : e8AlgAct (e8Refl i) e8AlgDenomProd = -e8AlgDenomProd := by
    obtain ⟨hself, hrho, hmem, hperm⟩ := e8Refl_posRoots i
    let r := e8Refl i; let α₀ := e8SimpleRoot i; let S := e8PosRoots.erase α₀
    have hmul_S : e8AlgDenomProd = (AddMonoidAlgebra.single e8Rho 1 * (1 - AddMonoidAlgebra.single (-α₀) 1)) *
        ∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) 1) := by
      rw [e8AlgDenomProd, ← Finset.mul_prod_erase e8PosRoots _ hmem, mul_assoc]
    have hhead : e8AlgAct r (AddMonoidAlgebra.single e8Rho 1 * (1 - AddMonoidAlgebra.single (-α₀) 1)) =
        -(AddMonoidAlgebra.single e8Rho 1 * (1 - AddMonoidAlgebra.single (-α₀) 1)) := by
      rw [map_mul, map_sub, e8AlgAct_single, map_one, e8AlgAct_single, hrho,
        show r • (-α₀) = α₀ from by rw [show r • (-α₀) = -(r • α₀) from Matrix.mulVec_neg _ _, hself, neg_neg],
        mul_sub, mul_one, mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        show e8Rho - α₀ + α₀ = e8Rho by abel, show e8Rho + -α₀ = e8Rho - α₀ by abel, mul_one, neg_sub]
    have htail : e8AlgAct r (∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) 1)) = ∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) 1) := by
      rw [map_prod]
      have hact (α : Fin 8 → ℤ) : e8AlgAct r (1 - AddMonoidAlgebra.single (-α) 1) = 1 - AddMonoidAlgebra.single (-(r • α)) 1 := by
        rw [map_sub, map_one, e8AlgAct_single, show r • (-α) = -(r • α) from Matrix.mulVec_neg _ _]
      simp_rw [hact]
      have hne_α₀ (α : Fin 8 → ℤ) (hα : α ∈ S) : r • α ≠ α₀ := fun heq => by
        have h1 := congrArg (r • ·) heq; rw [← mul_smul, e8Refl_mul_self, one_smul, hself] at h1
        have hpos1 := e8_posRoots_height_pos α (Finset.mem_of_mem_erase hα)
        have hpos2 := e8_posRoots_height_pos α₀ hmem
        rw [h1, e8Height_neg] at hpos1; dsimp [α₀] at hpos2; omega
      refine Finset.prod_bij (fun α _ => r • α) (fun α hα => Finset.mem_erase.mpr ⟨hne_α₀ α hα, hperm α (Finset.mem_of_mem_erase hα) (Finset.ne_of_mem_erase hα)⟩)
        (fun a _ b _ h => by simpa [← mul_smul, e8Refl_mul_self] using congrArg (r • ·) h)
        (fun β hβ => ⟨r • β, Finset.mem_erase.mpr ⟨hne_α₀ β hβ, hperm β (Finset.mem_of_mem_erase hβ) (Finset.ne_of_mem_erase hβ)⟩,
          by rw [← mul_smul, e8Refl_mul_self, one_smul]⟩) (fun _ _ => rfl)
    rw [hmul_S, map_mul, hhead, htail, neg_mul]
  have hskew (w : E8Weyl) : e8AlgAct w e8AlgDenomProd = (e8WeylSign w : ℤ) • e8AlgDenomProd := by
    have hw : w ∈ Subgroup.closure (Set.range e8Refl) := by rw [e8Weyl_generated_by_simple_refls]; trivial
    refine Subgroup.closure_induction (p := fun w _ => e8AlgAct w e8AlgDenomProd = (e8WeylSign w : ℤ) • e8AlgDenomProd)
      (by rintro _ ⟨i, rfl⟩; rw [hskew_refl i, e8Refl_sign i]; simp) (by rw [e8AlgAct_one, map_one]; simp)
      (fun a b _ _ ha hb => by rw [e8AlgAct_mul_act, hb, e8AlgAct_smul, ha, smul_smul, map_mul, Units.val_mul, mul_comm])
      (fun a _ ha => by
        have hsq := e8_sign_sq a
        have h1 := congrArg (e8AlgAct a⁻¹) ha; rw [← e8AlgAct_mul_act, inv_mul_cancel, e8AlgAct_one, e8AlgAct_smul] at h1
        have h2 := congrArg ((e8WeylSign a : ℤ) • ·) h1.symm; rw [smul_smul, hsq, one_smul] at h2
        have hinv : (e8WeylSign a⁻¹ : ℤ) = (e8WeylSign a : ℤ) := by rw [map_inv]; rcases Int.units_eq_one_or (e8WeylSign a) with h | h <;> simp [h]
        rwa [hinv]) hw
  have hshift_single (a : Fin 8 → ℤ) (Q : E8Alg) (c : Fin 8 → ℤ) : (AddMonoidAlgebra.single a (1 : ℤ) * Q).coeff c = Q.coeff (c - a) := by
    simp [AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]
  have hprod_lead : e8AlgDenomProd.coeff e8Rho = 1 ∧ ∀ c, e8AlgDenomProd.coeff c ≠ 0 → c = e8Rho ∨ e8Height c < e8Height e8Rho := by
    have hprod_sub (S : Finset (Fin 8 → ℤ)) (hS : ∀ α ∈ S, 0 < e8Height α) :
        (∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) 1 : E8Alg)).coeff 0 = 1 ∧
        ∀ c, (∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) 1 : E8Alg)).coeff c ≠ 0 → c = 0 ∨ e8Height c < 0 := by
      induction S using Finset.induction_on with
      | empty => refine ⟨by simp [AddMonoidAlgebra.one_def], fun c hc => Or.inl (by by_contra hne; exact hc (by rw [Finset.prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]))⟩
      | insert α T hα ih =>
        obtain ⟨h0, hsupp⟩ := ih fun β hβ => hS β (Finset.mem_insert_of_mem hβ)
        set Q : E8Alg := ∏ β ∈ T, (1 - AddMonoidAlgebra.single (-β) 1)
        have hposα : 0 < e8Height α := hS α (Finset.mem_insert_self α T)
        rw [Finset.prod_insert hα, show (1 - AddMonoidAlgebra.single (-α) 1 : E8Alg) * Q = Q - AddMonoidAlgebra.single (-α) 1 * Q by rw [sub_mul, one_mul]]
        have hsub_c (c : Fin 8 → ℤ) : (Q - AddMonoidAlgebra.single (-α) (1 : ℤ) * Q).coeff c = Q.coeff c - Q.coeff (c + α) := by
          rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hshift_single, sub_neg_eq_add]
        refine ⟨?_, fun c hc => ?_⟩
        · rw [hsub_c, h0, zero_add]
          have hα0 : Q.coeff α = 0 := by
            by_contra hne; rcases hsupp α hne with rfl | hlt
            · rw [e8Height_zero] at hposα; omega
            · omega
          omega
        · rw [hsub_c] at hc
          by_cases h1 : Q.coeff c ≠ 0
          · exact hsupp c h1
          · have h2 : Q.coeff (c + α) ≠ 0 := fun hz => hc (by rw [not_ne_iff.mp h1, hz, sub_self])
            rcases hsupp (c + α) h2 with heq | hlt
            · right; have hht := congrArg e8Height heq; rw [e8Height_add, e8Height_zero] at hht; omega
            · right; rw [e8Height_add] at hlt; omega
    have hlead_of (S : Finset (Fin 8 → ℤ)) (hS : ∀ α ∈ S, 0 < e8Height α) :
        (AddMonoidAlgebra.single e8Rho (1 : ℤ) * ∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) (1 : ℤ) : E8Alg)).coeff e8Rho = 1 ∧
        ∀ c, (AddMonoidAlgebra.single e8Rho (1 : ℤ) * ∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) (1 : ℤ) : E8Alg)).coeff c ≠ 0 →
          c = e8Rho ∨ e8Height c < e8Height e8Rho := by
      obtain ⟨h0, hsupp⟩ := hprod_sub S hS
      refine ⟨by rw [hshift_single, sub_self]; exact h0, fun c hc => ?_⟩
      rw [hshift_single] at hc
      rcases hsupp (c - e8Rho) hc with heq | hlt
      · exact Or.inl (sub_eq_zero.mp heq)
      · right; rw [sub_eq_add_neg, e8Height_add, e8Height_neg] at hlt; omega
    exact hlead_of e8PosRoots e8_posRoots_height_pos
  have hrho_st : e8CompactWeylData.IsStrictDom e8Rho := by simpa [e8DomWeight_zero] using e8_rho_add_domWeight_strictDom 0
  have hval (c : Fin 8 → ℤ) : e8AlgDenomProd.coeff c = e8AlgDenom.coeff c := by
    obtain ⟨w, hw_dom⟩ := e8_exists_dom_in_orbit c
    have hinv : (e8WeylSign w⁻¹ : ℤ) = (e8WeylSign w : ℤ) := by rw [map_inv]; rcases Int.units_eq_one_or (e8WeylSign w) with h | h <;> simp [h]
    have hact_c (p : E8Alg) (hp : e8AlgAct w⁻¹ p = (e8WeylSign w⁻¹ : ℤ) • p) : p.coeff c = (e8WeylSign w : ℤ) * p.coeff (w • c) := by
      have h1 := congrArg (fun q : E8Alg => q.coeff c) hp
      rw [e8AlgAct_coeff, inv_inv, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, hinv] at h1
      have hsq := e8_sign_sq w; linear_combination -(p.coeff c) * hsq + (e8WeylSign w : ℤ) * h1.symm
    rw [hact_c e8AlgDenomProd (hskew w⁻¹), hact_c e8AlgDenom (e8AlgAct_algAlt w⁻¹ e8Rho)]
    apply congrArg ((e8WeylSign w : ℤ) * ·)
    by_cases hst : e8CompactWeylData.IsStrictDom (w • c)
    · obtain ⟨lam, hlam⟩ := (e8_strictDom_iff_exists_domWeight _).mp hst
      have hht_ge : e8Height e8Rho ≤ e8Height (w • c) := by rw [hlam, e8Height_add]; linarith [e8Height_domWeight_nonneg lam]
      by_cases hrho : w • c = e8Rho
      · rw [hrho, hprod_lead.1, e8AlgDenom, e8AlgAlt_coeff]
        rw [Finset.sum_eq_single (1 : E8Weyl) (fun u _ hu => by
          have hne : u • e8Rho ≠ e8Rho := fun h => hu (e8_chamber_disjoint e8Rho e8Rho hrho_st hrho_st u h).2
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm, mul_zero])
          (fun hn => (hn (mem_e8WeylSet 1)).elim),
          one_smul, map_one, Units.val_one, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · have hL : e8AlgDenomProd.coeff (w • c) = 0 := by by_contra hne; rcases hprod_lead.2 _ hne with he | hlt; exact hrho he; omega
        have hR : e8AlgDenom.coeff (w • c) = 0 := by
          rw [e8AlgDenom, e8AlgAlt_coeff]
          exact Finset.sum_eq_zero fun u _ => by
            have hne : u • e8Rho ≠ w • c := fun h => hrho (e8_chamber_disjoint e8Rho (w • c) hrho_st hst u h).1.symm
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm, mul_zero]
        rw [hL, hR]
    · obtain ⟨i, hi⟩ : ∃ i : Fin 8, (w • c) i = 0 := by
        by_contra hall; push Not at hall
        exact hst fun i => by simpa [e8CompactWeylData, e8SimpleCoroots] using lt_of_le_of_ne (hw_dom i) (Ne.symm (hall i))
      have hfix : e8Refl i • (w • c) = w • c := by rw [e8Refl_mulVec, hi, zero_smul, sub_zero]
      have hzero (p : E8Alg) (hp : e8AlgAct (e8Refl i) p = (e8WeylSign (e8Refl i) : ℤ) • p) : p.coeff (w • c) = 0 := by
        have h1 := congrArg (fun q : E8Alg => q.coeff (w • c)) hp
        rw [e8AlgAct_coeff, e8Refl_inv', hfix, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, e8Refl_sign i] at h1
        change p.coeff (w • c) = (-1 : ℤ) * p.coeff (w • c) at h1; omega
      rw [hzero e8AlgDenomProd (hskew (e8Refl i)), hzero e8AlgDenom (e8AlgAct_algAlt (e8Refl i) e8Rho)]
  exact (AddMonoidAlgebra.ext (Finsupp.ext hval)).symm

/-- **Exact `E₈` Weyl Denominator Product, Symmetric Exponential, and Trigonometric Formulas** on `T⁸`. -/
theorem e8_weylDenom_eq_prod (θ : Fin 8 → ℝ) : e8WeylDenom θ = e8WeylDenomProd θ := by
  calc e8WeylDenom θ = e8AlgEval θ e8AlgDenom := (e8AlgEval_algAlt e8Rho θ).symm
    _ = e8AlgEval θ e8AlgDenomProd := congrArg (e8AlgEval θ) e8_algDenom_eq_prod
    _ = e8WeylDenomProd θ := by
      rw [e8AlgDenomProd, map_mul, e8AlgEval_single, map_prod, e8WeylDenomProd]; simp only [Int.cast_one, one_mul]
      apply congrArg (torusChar 8 e8Rho θ * ·)
      exact Finset.prod_congr rfl fun α _ => by rw [map_sub, map_one, e8AlgEval_single]; simp

theorem e8_weylDenom_eq_exp_prod (θ : Fin 8 → ℝ) :
    e8WeylDenom θ = ∏ α ∈ e8PosRoots,
      (Complex.exp ((((∑ i : Fin 8, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((((∑ i : Fin 8, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I))) := by
  rw [e8_weylDenom_eq_prod, e8WeylDenomProd]
  have htc (c : Fin 8 → ℤ) (φ : Fin 8 → ℝ) : torusChar 8 c φ = Complex.exp ((((∑ i : Fin 8, (c i : ℝ) * φ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_eight, Fin.sum_univ_eight, ← Complex.exp_add]; congr 1; push_cast; ring
  have hrho : torusChar 8 e8Rho θ = ∏ α ∈ e8PosRoots, Complex.exp ((((∑ i : Fin 8, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [htc, ← Complex.exp_sum]; apply congrArg Complex.exp
    have hsum : ∑ α ∈ e8PosRoots, (∑ i : Fin 8, (α i : ℝ) * θ i) = 2 * ∑ i : Fin 8, (e8Rho i : ℝ) * θ i := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]; have hi := congrFun e8_char_dims_and_weylDims.2.2 i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hir : (∑ α ∈ e8PosRoots, (α i : ℝ)) = 2 * (e8Rho i : ℝ) := by exact_mod_cast hi
      rw [hir]; ring
    simp only [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, hsum]; push_cast; ring
  rw [hrho, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  set x : ℝ := (∑ i : Fin 8, (α i : ℝ) * θ i) / 2
  have hneg : torusChar 8 (-α) θ = Complex.exp (-(2 * (x : ℂ) * Complex.I)) := by
    rw [htc]; congr 1; simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, x]; push_cast; ring
  rw [hneg, mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring

theorem e8_weylDenom_eq_trig (θ : Fin 8 → ℝ) :
    e8WeylDenom θ = (2 ^ 120 : ℂ) * ∏ α ∈ e8PosRoots, (Real.sin ((∑ i : Fin 8, (α i : ℝ) * θ i) / 2) : ℂ) := by
  rw [e8_weylDenom_eq_exp_prod]
  have hfac (α : Fin 8 → ℤ) :
      Complex.exp ((((∑ i : Fin 8, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((((∑ i : Fin 8, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I)) =
      (2 * Complex.I) * (Real.sin ((∑ i : Fin 8, (α i : ℝ) * θ i) / 2) : ℂ) := by
    set x : ℝ := (∑ i : Fin 8, (α i : ℝ) * θ i) / 2
    rw [Complex.ofReal_sin, Complex.sin, show -(x : ℂ) * Complex.I = -((x : ℂ) * Complex.I) by ring]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [Complex.I_ne_zero]
    linear_combination -(Complex.exp (-((x : ℂ) * Complex.I)) - Complex.exp ((x : ℂ) * Complex.I)) * hI
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, card_e8PosRoots]
  rw [show (Complex.I : ℂ) ^ 120 = 1 by rw [show (120 : ℕ) = 4 * 30 by rfl, pow_mul, Complex.I_pow_four, one_pow], mul_one]

theorem e8WeylDenom_norm_sq_pos_of_regular {θ : Fin 8 → ℝ}
    (hreg : ∀ α ∈ e8PosRoots, Real.sin ((∑ i : Fin 8, (α i : ℝ) * θ i) / 2) ≠ 0) : 0 < ‖e8WeylDenom θ‖ ^ 2 := by
  have hne : e8WeylDenom θ ≠ 0 := by
    rw [e8_weylDenom_eq_trig]
    exact mul_ne_zero (pow_ne_zero 120 two_ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun α hα => Complex.ofReal_ne_zero.mpr (hreg α hα))
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- **Dense Cancellation on `T⁸`:** continuous functions agreeing after multiplying by `e8WeylDenom` are equal everywhere. -/
theorem eq_of_e8WeylDenom_mul_eq {f g : (Fin 8 → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ : Fin 8 → ℝ, e8WeylDenom θ * f θ = e8WeylDenom θ * g θ) (θ : Fin 8 → ℝ) : f θ = g θ := by
  let v : Fin 8 → ℝ := fun i => ((e8Gram *ᵥ e8Rho) i : ℝ)
  have hv_pos (α : Fin 8 → ℤ) (hα : α ∈ e8PosRoots) : 0 < (∑ i : Fin 8, (α i : ℝ) * v i) / 2 := by
    have hdot : ∑ i : Fin 8, (α i : ℝ) * v i = (e8Height α : ℝ) := by
      dsimp [v]; exact_mod_cast (rfl : α ⬝ᵥ (e8Gram *ᵥ e8Rho) = e8Height α)
    rw [hdot]; exact div_pos (Int.cast_pos.mpr (e8_posRoots_height_pos α hα)) two_pos
  have hpos (a c : ℝ) (hc : 0 < c) : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → Real.sin (a + c * t) ≠ 0 := by
    let k : ℤ := Int.floor (a / Real.pi)
    have hlo : (k : ℝ) * Real.pi ≤ a := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
    have hhi : a < ((k : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
    refine ⟨(((k : ℝ) + 1) * Real.pi - a) / c, div_pos (by linarith) hc, fun t ht0 htd h0 => ?_⟩
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
    have hk1 : k < m := by exact_mod_cast lt_of_mul_lt_mul_right (by nlinarith : (k : ℝ) * Real.pi < (m : ℝ) * Real.pi) Real.pi_pos.le
    have hk2 : m < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (by have := (lt_div_iff₀ hc).mp htd; linarith : (m : ℝ) * Real.pi < ((k : ℝ) + 1) * Real.pi) Real.pi_pos.le
    omega
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ e8PosRoots, ∀ t : ℝ, 0 < t → t < δ →
      Real.sin ((∑ i : Fin 8, (α i : ℝ) * (θ i + t * v i)) / 2) ≠ 0 := by
    have hall : ∀ α : e8PosRoots, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
        Real.sin ((∑ i : Fin 8, (α.1 i : ℝ) * (θ i + t * v i)) / 2) ≠ 0 := fun ⟨α, hα⟩ => by
      obtain ⟨δ, hδ, hs⟩ := hpos ((∑ i : Fin 8, (α i : ℝ) * θ i) / 2) ((∑ i : Fin 8, (α i : ℝ) * v i) / 2) (hv_pos α hα)
      exact ⟨δ, hδ, fun t ht0 htd => by
        rw [show (∑ i : Fin 8, (α i : ℝ) * (θ i + t * v i)) / 2 = (∑ i : Fin 8, (α i : ℝ) * θ i) / 2 + ((∑ i : Fin 8, (α i : ℝ) * v i) / 2) * t by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; ring]; exact hs t ht0 htd⟩
    choose δf hδf_pos hδf_sin using hall
    obtain ⟨αm, _, hmin⟩ := Finset.exists_min_image Finset.univ δf ⟨⟨e8SimpleRoot 0, (e8Refl_posRoots 0).2.2.1⟩, Finset.mem_univ _⟩
    exact ⟨δf αm, hδf_pos αm, fun α hα t ht0 htd => hδf_sin ⟨α, hα⟩ t ht0 (lt_of_lt_of_le htd (hmin ⟨α, hα⟩ (Finset.mem_univ _)))⟩
  obtain ⟨δ, hδ, hsin⟩ := hδ_ex
  let u : ℕ → (Fin 8 → ℝ) := fun n i => θ i + (δ / ((n : ℝ) + 2)) * v i
  have heq (n : ℕ) : f (u n) = g (u n) := by
    refine mul_left_cancel₀ ?_ (h (u n))
    rw [e8_weylDenom_eq_trig]
    exact mul_ne_zero (pow_ne_zero 120 two_ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun α hα => Complex.ofReal_ne_zero.mpr
        (hsin α hα _ (div_pos hδ (by positivity)) ((div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by nlinarith))))
  have htend : Filter.Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu : Filter.Tendsto u Filter.atTop (nhds θ) := tendsto_pi_nhds.mpr fun i => by simpa [u] using tendsto_const_nhds.add (htend.mul tendsto_const_nhds)
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp hu) ((hg.continuousAt.tendsto.comp hu).congr fun n => (heq n).symm)

end
end EverythingIsALie.CompactLie.E8Chars
