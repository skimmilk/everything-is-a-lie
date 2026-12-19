/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.CompactE7TorusOrthogonality
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# `E₇` Positive Roots, Simple Reflections, Dominant Orbits, and Weyl Denominator Product Identity

Foundational root-system and group-ring infrastructure for the all-weight `E₇` character ring:
1. Polymorphic `Fintype` wrappers preventing kernel reduction of the `2,903,040`-element Weyl
   group `W(E₇)`.
2. Weight geometry (`e7Inner`, `e7Height`, `e7NormSq`, fundamental weights `e7FundWeight`,
   `e7DomWeight`, `e7IsDom`), the `63` positive roots `e7PosRoots` (`∑ α = 2 ρ`), the `7`
   simple reflections `e7Refl` generating `W(E₇)` (`|W(E₇)| = 2,903,040`), the central
   inversion `-1 ∈ W(E₇)` (`e7WeylSign e7NegOne = -1`), and existence, uniqueness, and strict
   height maximality of dominant representatives in every `W(E₇)`-orbit.
3. The group ring `E7Alg = ℤ[P(E₇)]`, the exact **63-root Weyl denominator product identity**
   `e7WeylDenom θ = ∏_{α ∈ Φ⁺} (e^{i α·θ/2} - e^{-i α·θ/2}) = -i · 2^{63} ∏_{α ∈ Φ⁺} sin(α·θ/2)`,
   positivity of `‖e7WeylDenom θ‖²` on regular points, and dense cancellation on `T⁷`.
-/

namespace EverythingIsALie.Lie.CompactE7Chars

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.Lie.CompactE6 EverythingIsALie.Lie.CompactE7
noncomputable section

abbrev E7Alg := AddMonoidAlgebra ℤ (Fin 7 → ℤ)

/-! ### 0. Polymorphic `Fintype` Helpers (Preventing `2,903,040`-Element Enumeration Reduction) -/

def e7FrozenUniv (α : Type*) [Fintype α] : Finset α :=
  Classical.choose (⟨Finset.univ, rfl⟩ : ∃ s : Finset α, s = Finset.univ)
lemma e7FrozenUniv_eq (α : Type*) [Fintype α] : e7FrozenUniv α = Finset.univ :=
  Classical.choose_spec (⟨Finset.univ, rfl⟩ : ∃ s : Finset α, s = Finset.univ)
lemma mem_e7FrozenUniv {α : Type*} [Fintype α] (a : α) : a ∈ e7FrozenUniv α := by
  rw [e7FrozenUniv_eq]; exact Finset.mem_univ a
lemma sum_e7FrozenUniv {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M] (f : α → M) :
    ∑ a ∈ e7FrozenUniv α, f a = ∑ a : α, f a := by rw [e7FrozenUniv_eq]

def e7WeylSet : Finset E7Weyl := e7FrozenUniv E7Weyl
lemma mem_e7WeylSet (w : E7Weyl) : w ∈ e7WeylSet := mem_e7FrozenUniv w
lemma e7WeylSet_sum_eq {M : Type*} [AddCommMonoid M] (f : E7Weyl → M) :
    ∑ w ∈ e7WeylSet, f w = ∑ w : E7Weyl, f w := sum_e7FrozenUniv f

lemma e7Fintype_exists_max {α : Type*} [Fintype α] [Nonempty α] (f : α → ℤ) : ∃ a : α, ∀ b : α, f b ≤ f a :=
  let ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset α) f Finset.univ_nonempty
  ⟨a, fun b => ha b (Finset.mem_univ b)⟩
lemma e7Fintype_exists_max_pred {α : Type*} [Fintype α] (P : α → Prop) {a₀ : α} (h₀ : P a₀) (f : α → ℤ) :
    ∃ a : α, P a ∧ ∀ b : α, P b → f b ≤ f a := by
  classical
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image (Finset.univ.filter P) f ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, h₀⟩⟩
  exact ⟨a, (Finset.mem_filter.mp ha).2, fun b hb => hm b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)⟩
lemma e7Fintype_sum_equiv_of {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M] (e : α ≃ α) (f g : α → M) (h : ∀ a, f a = g (e a)) :
    ∑ a : α, f a = ∑ a : α, g a := Fintype.sum_equiv e f g h

/-! ### 1. Weight Geometry, `-1 ∈ W(E₇)`, Positive Roots, and Simple-Reflection Generation -/

def e7Inner (x y : Fin 7 → ℤ) : ℤ := x ⬝ᵥ (e7Gram *ᵥ y)
def e7Height (c : Fin 7 → ℤ) : ℤ := e7Inner c e7Rho
def e7NormSq (c : Fin 7 → ℤ) : ℤ := e7Inner c c

lemma e7Gram_symm (i j : Fin 7) : e7Gram i j = e7Gram j i := by fin_cases i <;> fin_cases j <;> decide
lemma e7Inner_comm (x y : Fin 7 → ℤ) : e7Inner x y = e7Inner y x := by
  simp only [e7Inner, dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [e7Gram_symm i j]; ring
lemma e7Inner_add_left (a b c : Fin 7 → ℤ) : e7Inner (a + b) c = e7Inner a c + e7Inner b c := add_dotProduct a b _
lemma e7Inner_add_right (a b c : Fin 7 → ℤ) : e7Inner a (b + c) = e7Inner a b + e7Inner a c := by rw [e7Inner, Matrix.mulVec_add, dotProduct_add]; rfl
lemma e7Inner_neg_left (a b : Fin 7 → ℤ) : e7Inner (-a) b = -e7Inner a b := neg_dotProduct a _
lemma e7Inner_smul_left (k : ℤ) (a b : Fin 7 → ℤ) : e7Inner (k • a) b = k * e7Inner a b := smul_dotProduct k a _
lemma e7Inner_smul (w : E7Weyl) (a b : Fin 7 → ℤ) : e7Inner (w • a) (w • b) = e7Inner a b := e7Gram_smul_dot w a b
lemma e7Height_add (a b : Fin 7 → ℤ) : e7Height (a + b) = e7Height a + e7Height b := e7Inner_add_left a b e7Rho
lemma e7Height_neg (a : Fin 7 → ℤ) : e7Height (-a) = -e7Height a := e7Inner_neg_left a e7Rho
lemma e7Height_smul (k : ℤ) (a : Fin 7 → ℤ) : e7Height (k • a) = k * e7Height a := e7Inner_smul_left k a e7Rho
lemma e7Height_zero : e7Height 0 = 0 := by decide
lemma e7Height_simpleRoot (i : Fin 7) : e7Height (e7SimpleRoot i) = 2 := by fin_cases i <;> decide
lemma e7NormSq_nonneg (c : Fin 7 → ℤ) : 0 ≤ e7NormSq c := by
  have hsc := e7Gram_schur c c; have h6 := (e6Gram_pos_def (e7Proj6 c)).1
  have hq : 0 ≤ e7ChargeQ c * e7ChargeQ c := mul_self_nonneg _; change 0 ≤ c ⬝ᵥ (e7Gram *ᵥ c); linarith
lemma e7NormSq_smul (w : E7Weyl) (c : Fin 7 → ℤ) : e7NormSq (w • c) = e7NormSq c := e7Inner_smul w c c
lemma e7NormSq_rho_add (x : Fin 7 → ℤ) : e7NormSq (e7Rho + x) = e7NormSq e7Rho + 2 * e7Height x + e7NormSq x := by
  rw [e7NormSq, e7Inner_add_left, e7Inner_add_right, e7Inner_add_right, e7Inner_comm e7Rho x]; unfold e7Height e7NormSq; ring
def e7FundWeight (i : Fin 7) : Fin 7 → ℤ := Pi.single i 1
def e7DomWeight (lam : Fin 7 → ℕ) : Fin 7 → ℤ := fun i => (lam i : ℤ)
def e7IsDom (c : Fin 7 → ℤ) : Prop := ∀ i : Fin 7, 0 ≤ c i
lemma e7DomWeight_eq_sum (lam : Fin 7 → ℕ) : e7DomWeight lam = ∑ i : Fin 7, (lam i : ℤ) • e7FundWeight i := by
  ext j; simp [e7DomWeight, e7FundWeight, Finset.sum_apply, Pi.single_apply]
lemma e7DomWeight_injective : Function.Injective e7DomWeight := fun _ _ h => funext fun i => Int.ofNat.inj (congrFun h i)
lemma e7DomWeight_zero : e7DomWeight 0 = 0 := rfl
lemma e7_coroot_domWeight (lam : Fin 7 → ℕ) (i : Fin 7) : e7SimpleCoroots i ⬝ᵥ e7DomWeight lam = (lam i : ℤ) := by simp [e7SimpleCoroots, e7DomWeight]
lemma e7_rho_add_domWeight_strictDom (lam : Fin 7 → ℕ) : e7CompactWeylData.IsStrictDom (e7Rho + e7DomWeight lam) := fun i => by
  change 0 < e7SimpleCoroots i ⬝ᵥ (e7Rho + e7DomWeight lam)
  rw [dotProduct_add, e7_coroot_domWeight, show e7SimpleCoroots i ⬝ᵥ e7Rho = 1 by fin_cases i <;> decide]; omega
lemma e7_eq_domWeight_of_isDom {c : Fin 7 → ℤ} (hc : e7IsDom c) : c = e7DomWeight (fun i => (c i).toNat) := funext fun i => (Int.toNat_of_nonneg (hc i)).symm
lemma e7_strictDom_iff_exists_domWeight (s : Fin 7 → ℤ) : e7CompactWeylData.IsStrictDom s ↔ ∃ lam : Fin 7 → ℕ, s = e7Rho + e7DomWeight lam := by
  refine ⟨fun hs => ⟨fun i => (s i - 1).toNat, funext fun i => ?_⟩, fun ⟨lam, h⟩ => h ▸ e7_rho_add_domWeight_strictDom lam⟩
  have hi : 0 < s i := by simpa [e7CompactWeylData, e7SimpleCoroots] using hs i
  have hr : e7Rho i = 1 := by fin_cases i <;> rfl
  simp only [Pi.add_apply, hr, e7DomWeight]; omega
lemma e7Height_nonneg_of_isDom {c : Fin 7 → ℤ} (hc : e7IsDom c) : 0 ≤ e7Height c := by
  have hpos (i : Fin 7) : 0 < (e7Gram *ᵥ e7Rho) i := by fin_cases i <;> decide
  unfold e7Height e7Inner dotProduct; exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (le_of_lt (hpos i))
lemma e7Height_domWeight_nonneg (lam : Fin 7 → ℕ) : 0 ≤ e7Height (e7DomWeight lam) := e7Height_nonneg_of_isDom fun i => Int.natCast_nonneg (lam i)

/-- The central inversion `-1 ∈ W(E₇)` has determinant `-1` (rank `7` is odd, length `63`). -/
lemma e7NegOne_det : CompactE7.e7NegOne.val.det = -1 := by
  change (-1 : Matrix (Fin 7) (Fin 7) ℤ).det = -1
  rw [Matrix.det_neg, Fintype.card_fin, Matrix.det_one]; norm_num
lemma e7NegOne_sign : e7WeylSign CompactE7.e7NegOne = -1 := by simp [e7WeylSign, e7NegOne_det]
lemma e7NegOne_mul_self : CompactE7.e7NegOne * CompactE7.e7NegOne = 1 := E7Weyl.ext (by decide)

lemma e7_posRoots_height_pos : ∀ α ∈ e7PosRoots, 0 < e7Height α := fun α hα => by
  rw [e7PosRoots, List.mem_toFinset, e7PosRootsList] at hα
  rcases List.mem_append.mp hα with h0 | hp
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h0
    exact (show ∀ x ∈ e6PosRootsList, 0 < e7Height (e7FromE6Q x 0) by decide) a ha
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact (show ∀ y ∈ e6Weights27List, 0 < e7Height (e7FromE6Q y 2) by decide) x hx

lemma e7Refl_mul_self' (i : Fin 7) : e7Refl i * e7Refl i = 1 := E7Weyl.ext (by fin_cases i <;> decide)

lemma e7Refl_posRoots (i : Fin 7) :
    e7Refl i • e7SimpleRoot i = -e7SimpleRoot i ∧ e7Refl i • e7Rho = e7Rho - e7SimpleRoot i ∧
    e7SimpleRoot i ∈ e7PosRoots ∧ ∀ α ∈ e7PosRoots, α ≠ e7SimpleRoot i → e7Refl i • α ∈ e7PosRoots := by
  have h1 : e7Refl i • e7SimpleRoot i = -e7SimpleRoot i := by fin_cases i <;> decide
  have h2 : e7Refl i • e7Rho = e7Rho - e7SimpleRoot i := by fin_cases i <;> decide
  have h3 : e7SimpleRoot i ∈ e7PosRoots := List.mem_toFinset.mpr (by fin_cases i <;> decide)
  refine ⟨h1, h2, h3, fun α hα hne => ?_⟩
  have hmemR := e7Weyl_mem_roots (e7Refl i) (e7_root_and_weight_cards.2.2.2.2.1 ▸ Finset.mem_union_left _ hα)
  rw [← e7_root_and_weight_cards.2.2.2.2.1, Finset.mem_union] at hmemR
  refine hmemR.resolve_right fun hneg => hne ?_
  have hα_ge := e7_root_and_weight_cards.2.2.2.2.2.2.2.2.1 α hα
  have hr_le := e7_root_and_weight_cards.2.2.2.2.2.2.2.2.2 _ hneg
  have hGsr : e7Gram *ᵥ e7SimpleRoot i = (2 : ℤ) • Pi.single i 1 := by fin_cases i <;> decide
  have hGr (j : Fin 7) : (e7Gram *ᵥ (e7Refl i • α)) j = (e7Gram *ᵥ α) j - if j = i then 2 * α i else 0 := by
    rw [e7Refl_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, hGsr]; by_cases hji : j = i <;> simp [hji]; ring
  have hvec : e7Gram *ᵥ α = (e7Gram *ᵥ α) i • Pi.single i 1 := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · have h1' := hα_ge j; have h2' := hr_le j; rw [hGr j, if_neg hj, sub_zero] at h2'; simp [hj]; omega
  have h2α : (2 : ℤ) • α = (e7Gram *ᵥ α) i • e7SimpleRoot i := by
    have hm := congrArg (e7Cartan *ᵥ ·) hvec
    rw [Matrix.mulVec_mulVec, e7Cartan_mul_e7Gram, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul] at hm
    rwa [show e7Cartan *ᵥ (Pi.single i (1 : ℤ) : Fin 7 → ℤ) = e7SimpleRoot i by fin_cases i <;> decide] at hm
  have hnorm := (e7_root_and_weight_cards.2.2.2.2.2.2.1 α (e7_root_and_weight_cards.2.2.2.2.1 ▸ Finset.mem_union_left _ hα)).1
  have h2i := congrFun h2α i; simp only [Pi.smul_apply, smul_eq_mul, show e7SimpleRoot i i = 2 by fin_cases i <;> decide] at h2i
  have hdot : α ⬝ᵥ (e7Gram *ᵥ α) = α i * (e7Gram *ᵥ α) i := by rw [hvec, dotProduct_smul, dotProduct_single]; simp; ring
  have hgei := hα_ge i
  have heq2 : (e7Gram *ᵥ α) i = 2 := by nlinarith
  rw [heq2] at h2α
  exact funext fun j => by have := congrFun h2α j; simp only [Pi.smul_apply, smul_eq_mul] at this; omega

lemma e7Height_refl_smul (i : Fin 7) (c : Fin 7 → ℤ) : e7Height (e7Refl i • c) = e7Height c - 2 * c i := by
  rw [e7Refl_mulVec, sub_eq_add_neg, e7Height_add, e7Height_neg, e7Height_smul, e7Height_simpleRoot]; ring

/-- The `7` simple reflections `e7Refl 0, …, e7Refl 6` generate the entire `2,903,040`-element Weyl group `W(E₇)`. -/
theorem e7Refl_closure_eq_top : Subgroup.closure (Set.range e7Refl) = ⊤ := by
  set G := Subgroup.closure (Set.range e7Refl)
  have hrho : ∀ i : Fin 7, 0 < e7SimpleCoroots i ⬝ᵥ e7Rho := fun i => by fin_cases i <;> decide
  rw [eq_top_iff]; intro M _
  obtain ⟨u, hu, hmax⟩ := e7Fintype_exists_max_pred (· ∈ G) G.one_mem (fun u : E7Weyl => e7Height (u • (M • e7Rho)))
  have hdom (i : Fin 7) : 0 ≤ ((u * M) • e7Rho) i := by
    by_contra hlt; push Not at hlt
    have hle := hmax (e7Refl i * u) (G.mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) hu)
    rw [mul_smul, e7Height_refl_smul] at hle; rw [mul_smul] at hlt; omega
  have hst (i : Fin 7) : 0 < e7SimpleCoroots i ⬝ᵥ ((u * M) • e7Rho) := by
    have hge := hdom i; simp only [e7SimpleCoroots, single_dotProduct, one_mul]
    by_contra hle; have h0 : ((u * M) • e7Rho) i = 0 := by omega
    have hfix : ((u * M)⁻¹ * e7Refl i * (u * M)) • e7Rho = e7Rho := by
      rw [mul_smul, mul_smul, e7Refl_mulVec, h0, zero_smul, sub_zero, inv_smul_smul]
    have h1 : e7Refl i = 1 := by
      have := congrArg (fun x => (u * M) * x * (u * M)⁻¹) (e7_chamber_disjoint e7Rho e7Rho hrho hrho _ hfix).2
      simpa [mul_assoc] using this
    have hsg := congrArg e7WeylSign h1; rw [e7Refl_sign i, map_one] at hsg; exact absurd hsg (by decide)
  have huM : u * M = 1 := (e7_chamber_disjoint e7Rho ((u * M) • e7Rho) hrho hst (u * M) rfl).2
  rw [← inv_eq_of_mul_eq_one_right huM]; exact G.inv_mem hu

/-! ### 2. Dominant Orbit Existence, Uniqueness, and Strict Height Maximality -/

theorem e7_exists_dom_in_orbit (c : Fin 7 → ℤ) : ∃ w : E7Weyl, e7IsDom (w • c) := by
  obtain ⟨w, hmax⟩ := e7Fintype_exists_max (fun w : E7Weyl => e7Height (w • c))
  refine ⟨w, fun i => ?_⟩; by_contra hlt; push Not at hlt
  have hle := hmax (e7Refl i * w); rw [mul_smul, e7Height_refl_smul] at hle; omega

/-- **Uniqueness of the dominant weight in every `W(E₇)`-orbit** (parabolic-perturbation reduction
to `e7_chamber_disjoint`). -/
theorem e7_dominant_orbit_unique {c₁ c₂ : Fin 7 → ℤ} (h1 : e7IsDom c₁) (h2 : e7IsDom c₂)
    (w : E7Weyl) (hw : w • c₁ = c₂) : c₁ = c₂ := by
  let H : Subgroup E7Weyl := Subgroup.closure { r : E7Weyl | ∃ i : Fin 7, c₂ i = 0 ∧ r = e7Refl i }
  have hH_fix : ∀ h ∈ H, h • c₂ = c₂ := fun h hh =>
    Subgroup.closure_induction (p := fun u _ => u • c₂ = c₂)
      (by rintro _ ⟨i, hi, rfl⟩; rw [e7Refl_mulVec, hi, zero_smul, sub_zero])
      (one_smul _ _) (fun _ _ _ _ ha hb => by rw [mul_smul, hb, ha])
      (fun a _ ha => by rw [inv_smul_eq_iff, ha]) hh
  obtain ⟨h, hh, hmax⟩ := e7Fintype_exists_max_pred (· ∈ H) H.one_mem (fun u : E7Weyl => e7Height (u • (w • e7Rho)))
  have hpos_wall (i : Fin 7) (hi : c₂ i = 0) : 0 ≤ (h • (w • e7Rho)) i := by
    by_contra hlt; push Not at hlt
    have hle := hmax (e7Refl i * h) (H.mul_mem (Subgroup.subset_closure ⟨i, hi, rfl⟩) hh)
    rw [mul_smul, e7Height_refl_smul] at hle; omega
  let N : ℕ := 1 + ∑ i : Fin 7, ((h • (w • e7Rho)) i).natAbs
  have hN_gt (i : Fin 7) : -((h • (w • e7Rho)) i) < (N : ℤ) := by
    have hle : ((h • (w • e7Rho)) i).natAbs ≤ ∑ j : Fin 7, ((h • (w • e7Rho)) j).natAbs :=
      Finset.single_le_sum (f := fun j : Fin 7 => ((h • (w • e7Rho)) j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have habs : -((h • (w • e7Rho)) i) ≤ (((h • (w • e7Rho)) i).natAbs : ℤ) := by omega
    dsimp only [N]; omega
  let s : Fin 7 → ℤ := e7Rho + (N : ℤ) • c₁
  have hs : ∀ i : Fin 7, 0 < e7SimpleCoroots i ⬝ᵥ s := fun i => by
    have hr : e7Rho i = 1 := by fin_cases i <;> rfl
    have hc := h1 i; simp only [e7SimpleCoroots, single_dotProduct, one_mul, s, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]; nlinarith
  let z : Fin 7 → ℤ := (h * w) • s
  have hz_eq : z = h • (w • e7Rho) + (N : ℤ) • c₂ := by
    change (h * w).val *ᵥ (e7Rho + (N : ℤ) • c₁) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]; change (h * w) • e7Rho + (N : ℤ) • ((h * w) • c₁) = _
    rw [mul_smul, mul_smul, hw, hH_fix h hh]
  have hz : ∀ i : Fin 7, 0 < e7SimpleCoroots i ⬝ᵥ z := fun i => by
    simp only [e7SimpleCoroots, single_dotProduct, one_mul]; rw [hz_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hc0 : c₂ i = 0
    · rw [hc0, mul_zero, add_zero]; have hge := hpos_wall i hc0
      by_contra hle; have hzi0 : z i = 0 := by rw [hz_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc0, mul_zero, add_zero]; omega
      have hfix_s : ((h * w)⁻¹ * e7Refl i * (h * w)) • s = s := by
        rw [mul_smul, mul_smul, show (h * w) • s = z from rfl, e7Refl_mulVec, hzi0, zero_smul, sub_zero, inv_smul_smul]
      have hrefl1 : e7Refl i = 1 := by
        have := congrArg (fun u => (h * w) * u * (h * w)⁻¹) (e7_chamber_disjoint s s hs hs _ hfix_s).2; simpa [mul_assoc] using this
      have hsg := congrArg e7WeylSign hrefl1; rw [e7Refl_sign i, map_one] at hsg; exact absurd hsg (by decide)
    · have hc1 : 1 ≤ c₂ i := lt_of_le_of_ne (h2 i) (Ne.symm hc0); have hgt := hN_gt i; nlinarith
  have hhw : h * w = 1 := (e7_chamber_disjoint s z hs hz (h * w) rfl).2
  calc c₁ = w⁻¹ • c₂ := by rw [← hw, inv_smul_smul]
    _ = h • c₂ := by rw [inv_eq_of_mul_eq_one_left hhw]
    _ = c₂ := hH_fix h hh

/-- Every dominant weight `c` strictly maximizes `e7Height` on its `W(E₇)`-orbit. -/
theorem e7_dom_strict_max_height {c : Fin 7 → ℤ} (hc : e7IsDom c) (w : E7Weyl) :
    w • c = c ∨ e7Height (w • c) < e7Height c := by
  obtain ⟨u, hmax⟩ := e7Fintype_exists_max (fun u : E7Weyl => e7Height (u • c))
  have hdom_of_max (z : E7Weyl) (hz : ∀ y : E7Weyl, e7Height (y • c) ≤ e7Height (z • c)) : e7IsDom (z • c) := fun i => by
    by_contra hlt; push Not at hlt; have hle := hz (e7Refl i * z); rw [mul_smul, e7Height_refl_smul] at hle; omega
  have huc : u • c = c := e7_dominant_orbit_unique (hdom_of_max u hmax) hc u⁻¹ (by rw [inv_smul_smul])
  have hle : e7Height (w • c) ≤ e7Height c := by simpa [huc] using hmax w
  by_cases heq : e7Height (w • c) = e7Height c
  · left; exact e7_dominant_orbit_unique (hdom_of_max w fun y => (hmax y).trans (by rw [huc, heq])) hc w⁻¹ (by rw [inv_smul_smul])
  · exact Or.inr (lt_of_le_of_ne hle heq)

/-! ### 3. Group Ring `ℤ[P(E₇)]`, Exact 63-Root Weyl Denominator Product Identity, and Dense Cancellation -/

def e7AlgAct (w : E7Weyl) : E7Alg →+* E7Alg :=
  AddMonoidAlgebra.mapDomainRingHom ℤ ⟨⟨(w • ·), Matrix.mulVec_zero _⟩, fun a b => Matrix.mulVec_add w.val a b⟩
def e7AlgNeg : E7Alg →+* E7Alg :=
  AddMonoidAlgebra.mapDomainRingHom ℤ ⟨⟨(-·), neg_zero⟩, neg_add⟩
def e7AlgEval (θ : Fin 7 → ℝ) : E7Alg →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift (R := ℤ) (M := Fin 7 → ℤ) (A := ℂ)
    ⟨⟨fun x => torusChar 7 (Multiplicative.toAdd x) θ, by simp [torusChar]⟩, fun a b => (torusChar_add 7 _ _ θ).symm⟩
def e7AlgAlt (s : Fin 7 → ℤ) : E7Alg := ∑ w ∈ e7WeylSet, (e7WeylSign w : ℤ) • AddMonoidAlgebra.single (w • s) 1
def e7AlgDenom : E7Alg := e7AlgAlt e7Rho
def e7AlgDenomProd : E7Alg := AddMonoidAlgebra.single e7Rho 1 * ∏ α ∈ e7PosRoots, (1 - AddMonoidAlgebra.single (-α) 1)
def e7WeylAlt (s : Fin 7 → ℤ) (θ : Fin 7 → ℝ) : ℂ := weylAlt e7CompactWeylData s θ
def e7WeylDenomProd (θ : Fin 7 → ℝ) : ℂ := torusChar 7 e7Rho θ * ∏ α ∈ e7PosRoots, (1 - torusChar 7 (-α) θ)

lemma e7AlgAct_coeff (w : E7Weyl) (p : E7Alg) (c : Fin 7 → ℤ) : (e7AlgAct w p).coeff c = p.coeff (w⁻¹ • c) := by
  have hinj : Function.Injective (fun x : Fin 7 → ℤ => w • x) := fun _ _ h => by simpa [inv_smul_smul] using congrArg (w⁻¹ • ·) h
  change (Finsupp.mapDomain (w • ·) p.coeff) c = p.coeff (w⁻¹ • c)
  simpa [smul_inv_smul] using Finsupp.mapDomain_apply hinj p.coeff (w⁻¹ • c)
lemma e7AlgAct_single (w : E7Weyl) (c : Fin 7 → ℤ) (m : ℤ) : e7AlgAct w (AddMonoidAlgebra.single c m) = AddMonoidAlgebra.single (w • c) m := AddMonoidAlgebra.mapDomain_single
lemma e7AlgAct_one (p : E7Alg) : e7AlgAct 1 p = p := AddMonoidAlgebra.ext (Finsupp.ext fun c => by simp [e7AlgAct_coeff])
lemma e7AlgAct_mul_act (w₁ w₂ : E7Weyl) (p : E7Alg) : e7AlgAct (w₁ * w₂) p = e7AlgAct w₁ (e7AlgAct w₂ p) := AddMonoidAlgebra.ext (Finsupp.ext fun c => by simp [e7AlgAct_coeff, mul_smul])
lemma e7AlgAct_smul (w : E7Weyl) (k : ℤ) (p : E7Alg) : e7AlgAct w (k • p) = k • e7AlgAct w p := AddMonoidAlgebra.ext (Finsupp.ext fun c => by simp)
lemma e7AlgNeg_single (c : Fin 7 → ℤ) (m : ℤ) : e7AlgNeg (AddMonoidAlgebra.single c m) = AddMonoidAlgebra.single (-c) m := AddMonoidAlgebra.mapDomain_single
lemma e7AlgNeg_smul (k : ℤ) (p : E7Alg) : e7AlgNeg (k • p) = k • e7AlgNeg p := AddMonoidAlgebra.ext (Finsupp.ext fun c => by simp)
lemma e7AlgEval_single (θ : Fin 7 → ℝ) (c : Fin 7 → ℤ) (m : ℤ) : e7AlgEval θ (AddMonoidAlgebra.single c m) = (m : ℂ) * torusChar 7 c θ := by simp [e7AlgEval]
lemma e7AlgEval_smul (θ : Fin 7 → ℝ) (k : ℤ) (p : E7Alg) : e7AlgEval θ (k • p) = (k : ℂ) * e7AlgEval θ p := by simp [zsmul_eq_mul]
lemma e7AlgEval_algAlt (s : Fin 7 → ℤ) (θ : Fin 7 → ℝ) : e7AlgEval θ (e7AlgAlt s) = e7WeylAlt s θ := by
  rw [e7AlgAlt, map_sum, e7WeylAlt, weylAlt, ← sum_e7FrozenUniv]
  exact Finset.sum_congr rfl fun w _ => by rw [e7AlgEval_smul, e7AlgEval_single, Int.cast_one, one_mul]; rfl
lemma e7_sign_sq (w : E7Weyl) : (e7WeylSign w : ℤ) * (e7WeylSign w : ℤ) = 1 := by rcases Int.units_eq_one_or (e7WeylSign w) with h | h <;> simp [h]

lemma e7AlgAlt_coeff (s c : Fin 7 → ℤ) :
    (e7AlgAlt s).coeff c = ∑ w ∈ e7WeylSet, (e7WeylSign w : ℤ) * (AddMonoidAlgebra.single (w • s) (1 : ℤ)).coeff c := by
  simp only [e7AlgAlt, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

lemma e7AlgAlt_smul (w₀ : E7Weyl) (s : Fin 7 → ℤ) : e7AlgAlt (w₀ • s) = (e7WeylSign w₀ : ℤ) • e7AlgAlt s := by
  unfold e7AlgAlt; rw [Finset.smul_sum]
  refine Finset.sum_bij (fun w _ => w * w₀) (fun _ _ => mem_e7WeylSet _) (fun _ _ _ _ h => mul_right_cancel h)
    (fun u _ => ⟨u * w₀⁻¹, mem_e7WeylSet _, by simp⟩) (fun w _ => ?_)
  rw [map_mul, Units.val_mul, ← smul_smul, show (w * w₀) • s = w • w₀ • s from mul_smul w w₀ s]
  rcases Int.units_eq_one_or (e7WeylSign w₀) with h | h <;> simp [h, mul_comm]

lemma e7AlgAct_algAlt (w₀ : E7Weyl) (s : Fin 7 → ℤ) : e7AlgAct w₀ (e7AlgAlt s) = (e7WeylSign w₀ : ℤ) • e7AlgAlt s := by
  unfold e7AlgAlt; rw [map_sum, Finset.smul_sum]; simp_rw [e7AlgAct_smul, e7AlgAct_single]
  refine Finset.sum_bij (fun w _ => w₀ * w) (fun _ _ => mem_e7WeylSet _) (fun _ _ _ _ h => mul_left_cancel h)
    (fun u _ => ⟨w₀⁻¹ * u, mem_e7WeylSet _, by simp⟩) (fun w _ => ?_)
  rw [map_mul, Units.val_mul, ← smul_smul, show (w₀ * w) • s = w₀ • w • s from mul_smul w₀ w s]
  rcases Int.units_eq_one_or (e7WeylSign w₀) with h | h <;> simp [h]

lemma e7AlgNeg_algAlt (s : Fin 7 → ℤ) : e7AlgNeg (e7AlgAlt s) = e7AlgAlt (-s) := by
  rw [e7AlgAlt, e7AlgAlt, map_sum]
  exact Finset.sum_congr rfl fun w _ => by
    rw [e7AlgNeg_smul, e7AlgNeg_single, show -(w • s) = w • (-s) by change -(w.val *ᵥ s) = w.val *ᵥ (-s); rw [Matrix.mulVec_neg]]

lemma e7AlgAlt_eq_zero_of_odd_fix {w : E7Weyl} {s : Fin 7 → ℤ} (hfix : w • s = s) (hodd : e7WeylSign w = -1) : e7AlgAlt s = 0 := by
  have h := e7AlgAlt_smul w s; rw [hfix, hodd] at h
  refine AddMonoidAlgebra.ext (Finsupp.ext fun c => ?_)
  have hc := congrArg (fun p : E7Alg => p.coeff c) h
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, Units.val_neg, Units.val_one, neg_one_mul] at hc
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; omega

/-- **Exact Algebraic `E₇` Weyl Denominator Product Identity** in `ℤ[P(E₇)]`: `Δ = e^ρ ∏_{α ∈ Φ⁺} (1 - e^{-α})`. -/
theorem e7_algDenom_eq_prod : e7AlgDenom = e7AlgDenomProd := by
  have hskew_refl (i : Fin 7) : e7AlgAct (e7Refl i) e7AlgDenomProd = -e7AlgDenomProd := by
    obtain ⟨hself, hrho, hmem, hperm⟩ := e7Refl_posRoots i
    let r := e7Refl i; let α₀ := e7SimpleRoot i; let S := e7PosRoots.erase α₀
    have hmul_S : e7AlgDenomProd = (AddMonoidAlgebra.single e7Rho 1 * (1 - AddMonoidAlgebra.single (-α₀) 1)) *
        ∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) 1) := by rw [e7AlgDenomProd, ← Finset.mul_prod_erase e7PosRoots _ hmem, mul_assoc]
    have hhead : e7AlgAct r (AddMonoidAlgebra.single e7Rho 1 * (1 - AddMonoidAlgebra.single (-α₀) 1)) =
        -(AddMonoidAlgebra.single e7Rho 1 * (1 - AddMonoidAlgebra.single (-α₀) 1)) := by
      rw [map_mul, map_sub, e7AlgAct_single, map_one, e7AlgAct_single, hrho,
        show r • (-α₀) = α₀ from by rw [show r • (-α₀) = -(r • α₀) from Matrix.mulVec_neg _ _, hself, neg_neg],
        mul_sub, mul_one, mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        show e7Rho - α₀ + α₀ = e7Rho by abel, show e7Rho + -α₀ = e7Rho - α₀ by abel, mul_one, neg_sub]
    have htail : e7AlgAct r (∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) 1)) = ∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) 1) := by
      rw [map_prod]
      have hact (α : Fin 7 → ℤ) : e7AlgAct r (1 - AddMonoidAlgebra.single (-α) 1) = 1 - AddMonoidAlgebra.single (-(r • α)) 1 := by
        rw [map_sub, map_one, e7AlgAct_single, show r • (-α) = -(r • α) from Matrix.mulVec_neg _ _]
      simp_rw [hact]
      have hne_α₀ (α : Fin 7 → ℤ) (hα : α ∈ S) : r • α ≠ α₀ := fun heq => by
        have h1 := congrArg (r • ·) heq; rw [← mul_smul, e7Refl_mul_self', one_smul, hself] at h1
        have hpos1 := e7_posRoots_height_pos α (Finset.mem_of_mem_erase hα)
        have hpos2 := e7_posRoots_height_pos α₀ hmem
        rw [h1, e7Height_neg] at hpos1; dsimp [α₀] at hpos2; omega
      refine Finset.prod_bij (fun α _ => r • α) (fun α hα => Finset.mem_erase.mpr ⟨hne_α₀ α hα, hperm α (Finset.mem_of_mem_erase hα) (Finset.ne_of_mem_erase hα)⟩)
        (fun a _ b _ h => by simpa [← mul_smul, e7Refl_mul_self'] using congrArg (r • ·) h)
        (fun β hβ => ⟨r • β, Finset.mem_erase.mpr ⟨hne_α₀ β hβ, hperm β (Finset.mem_of_mem_erase hβ) (Finset.ne_of_mem_erase hβ)⟩,
          by rw [← mul_smul, e7Refl_mul_self', one_smul]⟩) (fun _ _ => rfl)
    rw [hmul_S, map_mul, hhead, htail, neg_mul]
  have hskew (w : E7Weyl) : e7AlgAct w e7AlgDenomProd = (e7WeylSign w : ℤ) • e7AlgDenomProd := by
    have hw : w ∈ Subgroup.closure (Set.range e7Refl) := by rw [e7Refl_closure_eq_top]; trivial
    refine Subgroup.closure_induction (p := fun w _ => e7AlgAct w e7AlgDenomProd = (e7WeylSign w : ℤ) • e7AlgDenomProd)
      (by rintro _ ⟨i, rfl⟩; rw [hskew_refl i, e7Refl_sign i]; simp) (by rw [e7AlgAct_one, map_one]; simp)
      (fun a b _ _ ha hb => by rw [e7AlgAct_mul_act, hb, e7AlgAct_smul, ha, smul_smul, map_mul, Units.val_mul, mul_comm])
      (fun a _ ha => by
        have hsq := e7_sign_sq a
        have h1 := congrArg (e7AlgAct a⁻¹) ha; rw [← e7AlgAct_mul_act, inv_mul_cancel, e7AlgAct_one, e7AlgAct_smul] at h1
        have h2 := congrArg ((e7WeylSign a : ℤ) • ·) h1.symm; rw [smul_smul, hsq, one_smul] at h2
        have hinv : (e7WeylSign a⁻¹ : ℤ) = (e7WeylSign a : ℤ) := by rw [map_inv]; rcases Int.units_eq_one_or (e7WeylSign a) with h | h <;> simp [h]
        rwa [hinv]) hw
  have hshift_single (a : Fin 7 → ℤ) (Q : E7Alg) (c : Fin 7 → ℤ) : (AddMonoidAlgebra.single a (1 : ℤ) * Q).coeff c = Q.coeff (c - a) := by
    simp [AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]
  have hprod_lead : e7AlgDenomProd.coeff e7Rho = 1 ∧ ∀ c, e7AlgDenomProd.coeff c ≠ 0 → c = e7Rho ∨ e7Height c < e7Height e7Rho := by
    have hprod_sub (S : Finset (Fin 7 → ℤ)) (hS : ∀ α ∈ S, 0 < e7Height α) :
        (∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) (1 : ℤ) : E7Alg)).coeff 0 = 1 ∧
        ∀ c, (∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) (1 : ℤ) : E7Alg)).coeff c ≠ 0 → c = 0 ∨ e7Height c < 0 := by
      induction S using Finset.induction_on with
      | empty => refine ⟨by simp [AddMonoidAlgebra.one_def], fun c hc => Or.inl (by by_contra hne; exact hc (by rw [Finset.prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]))⟩
      | insert α T hα ih =>
        obtain ⟨h0, hsupp⟩ := ih fun β hβ => hS β (Finset.mem_insert_of_mem hβ)
        set Q : E7Alg := ∏ β ∈ T, (1 - AddMonoidAlgebra.single (-β) (1 : ℤ))
        have hposα : 0 < e7Height α := hS α (Finset.mem_insert_self α T)
        rw [Finset.prod_insert hα, show (1 - AddMonoidAlgebra.single (-α) (1 : ℤ)) * Q = Q - AddMonoidAlgebra.single (-α) 1 * Q by rw [sub_mul, one_mul]]
        have hsub_c (c : Fin 7 → ℤ) : (Q - AddMonoidAlgebra.single (-α) (1 : ℤ) * Q).coeff c = Q.coeff c - Q.coeff (c + α) := by
          rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hshift_single, sub_neg_eq_add]
        refine ⟨?_, fun c hc => ?_⟩
        · rw [hsub_c, h0, zero_add]
          have hα0 : Q.coeff α = 0 := by
            by_contra hne; rcases hsupp α hne with rfl | hlt
            · rw [e7Height_zero] at hposα; omega
            · omega
          omega
        · rw [hsub_c] at hc
          by_cases h1 : Q.coeff c ≠ 0
          · exact hsupp c h1
          · have h2 : Q.coeff (c + α) ≠ 0 := fun hz => hc (by rw [not_ne_iff.mp h1, hz, sub_self])
            rcases hsupp (c + α) h2 with heq | hlt
            · right; have hht := congrArg e7Height heq; rw [e7Height_add, e7Height_zero] at hht; omega
            · right; rw [e7Height_add] at hlt; omega
    obtain ⟨h0, hsupp⟩ := hprod_sub e7PosRoots e7_posRoots_height_pos
    refine ⟨by rw [e7AlgDenomProd, hshift_single, sub_self, h0], fun c hc => ?_⟩
    rw [e7AlgDenomProd, hshift_single] at hc
    rcases hsupp (c - e7Rho) hc with heq | hlt
    · exact Or.inl (sub_eq_zero.mp heq)
    · right; rw [sub_eq_add_neg, e7Height_add, e7Height_neg] at hlt; omega
  have hrho_st : e7CompactWeylData.IsStrictDom e7Rho := by simpa [e7DomWeight_zero] using e7_rho_add_domWeight_strictDom 0
  have hval (c : Fin 7 → ℤ) : e7AlgDenomProd.coeff c = e7AlgDenom.coeff c := by
    obtain ⟨w, hw_dom⟩ := e7_exists_dom_in_orbit c
    have hinv : (e7WeylSign w⁻¹ : ℤ) = (e7WeylSign w : ℤ) := by rw [map_inv]; rcases Int.units_eq_one_or (e7WeylSign w) with h | h <;> simp [h]
    have hact_c (p : E7Alg) (hp : e7AlgAct w⁻¹ p = (e7WeylSign w⁻¹ : ℤ) • p) : p.coeff c = (e7WeylSign w : ℤ) * p.coeff (w • c) := by
      have h1 := congrArg (fun q : E7Alg => q.coeff c) hp
      rw [e7AlgAct_coeff, inv_inv, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, hinv] at h1
      have hsq := e7_sign_sq w; linear_combination -(p.coeff c) * hsq + (e7WeylSign w : ℤ) * h1.symm
    rw [hact_c e7AlgDenomProd (hskew w⁻¹), hact_c e7AlgDenom (e7AlgAct_algAlt w⁻¹ e7Rho)]
    apply congrArg ((e7WeylSign w : ℤ) * ·)
    by_cases hst : e7CompactWeylData.IsStrictDom (w • c)
    · obtain ⟨lam, hlam⟩ := (e7_strictDom_iff_exists_domWeight _).mp hst
      have hht_ge : e7Height e7Rho ≤ e7Height (w • c) := by rw [hlam, e7Height_add]; linarith [e7Height_domWeight_nonneg lam]
      by_cases hrho : w • c = e7Rho
      · rw [hrho, hprod_lead.1, e7AlgDenom, e7AlgAlt_coeff]
        rw [Finset.sum_eq_single (1 : E7Weyl) (fun u _ hu => by
          have hne : u • e7Rho ≠ e7Rho := fun h => hu (e7_chamber_disjoint e7Rho e7Rho hrho_st hrho_st u h).2
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm, mul_zero])
          (fun hn => (hn (mem_e7WeylSet 1)).elim),
          one_smul, map_one, Units.val_one, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · have hL : e7AlgDenomProd.coeff (w • c) = 0 := by by_contra hne; rcases hprod_lead.2 _ hne with he | hlt; exact hrho he; omega
        have hR : e7AlgDenom.coeff (w • c) = 0 := by
          rw [e7AlgDenom, e7AlgAlt_coeff]
          exact Finset.sum_eq_zero fun u _ => by
            have hne : u • e7Rho ≠ w • c := fun h => hrho (e7_chamber_disjoint e7Rho (w • c) hrho_st hst u h).1.symm
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm, mul_zero]
        rw [hL, hR]
    · obtain ⟨i, hi⟩ : ∃ i : Fin 7, (w • c) i = 0 := by
        by_contra hall; push Not at hall
        exact hst fun i => by simpa [e7CompactWeylData, e7SimpleCoroots] using lt_of_le_of_ne (hw_dom i) (Ne.symm (hall i))
      have hfix : e7Refl i • (w • c) = w • c := by rw [e7Refl_mulVec, hi, zero_smul, sub_zero]
      have hinvr : (e7Refl i)⁻¹ = e7Refl i := inv_eq_of_mul_eq_one_left (e7Refl_mul_self' i)
      have hzero (p : E7Alg) (hp : e7AlgAct (e7Refl i) p = (e7WeylSign (e7Refl i) : ℤ) • p) : p.coeff (w • c) = 0 := by
        have h1 := congrArg (fun q : E7Alg => q.coeff (w • c)) hp
        rw [e7AlgAct_coeff, hinvr, hfix, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, e7Refl_sign i] at h1
        change p.coeff (w • c) = (-1 : ℤ) * p.coeff (w • c) at h1; omega
      rw [hzero e7AlgDenomProd (hskew (e7Refl i)), hzero e7AlgDenom (e7AlgAct_algAlt (e7Refl i) e7Rho)]
  exact (AddMonoidAlgebra.ext (Finsupp.ext hval)).symm

/-- **Exact `E₇` Weyl Denominator Product, Symmetric Exponential, and Trigonometric Formulas** on `T⁷`. -/
theorem e7_weylDenom_eq_prod (θ : Fin 7 → ℝ) : e7WeylDenom θ = e7WeylDenomProd θ := by
  calc e7WeylDenom θ = e7AlgEval θ e7AlgDenom := (e7AlgEval_algAlt e7Rho θ).symm
    _ = e7AlgEval θ e7AlgDenomProd := congrArg (e7AlgEval θ) e7_algDenom_eq_prod
    _ = e7WeylDenomProd θ := by
      rw [e7AlgDenomProd, map_mul, e7AlgEval_single, map_prod, e7WeylDenomProd]; simp only [Int.cast_one, one_mul]; congr 1
      exact Finset.prod_congr rfl fun α _ => by rw [map_sub, map_one, e7AlgEval_single]; simp

theorem e7_weylDenom_eq_exp_prod (θ : Fin 7 → ℝ) :
    e7WeylDenom θ = ∏ α ∈ e7PosRoots,
      (Complex.exp ((((∑ i : Fin 7, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((((∑ i : Fin 7, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I))) := by
  rw [e7_weylDenom_eq_prod, e7WeylDenomProd]
  have htc (c : Fin 7 → ℤ) (φ : Fin 7 → ℝ) : torusChar 7 c φ = Complex.exp ((((∑ i : Fin 7, (c i : ℝ) * φ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_seven, Fin.sum_univ_seven, ← Complex.exp_add]; congr 1; push_cast; ring
  have hrho : torusChar 7 e7Rho θ = ∏ α ∈ e7PosRoots, Complex.exp ((((∑ i : Fin 7, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [htc, ← Complex.exp_sum]; congr 1
    have hsum : ∑ α ∈ e7PosRoots, (∑ i : Fin 7, (α i : ℝ) * θ i) = 2 * ∑ i : Fin 7, (e7Rho i : ℝ) * θ i := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]; have hi := congrFun e7_char_dims_and_weylDims.2.2 i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hir : (∑ α ∈ e7PosRoots, (α i : ℝ)) = 2 * (e7Rho i : ℝ) := by exact_mod_cast hi
      rw [hir]; ring
    simp only [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, hsum]; push_cast; ring
  rw [hrho, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  set x : ℝ := (∑ i : Fin 7, (α i : ℝ) * θ i) / 2
  have hneg : torusChar 7 (-α) θ = Complex.exp (-(2 * (x : ℂ) * Complex.I)) := by
    rw [htc]; congr 1; simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, x]; push_cast; ring
  rw [hneg, mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring

theorem e7_weylDenom_eq_trig (θ : Fin 7 → ℝ) :
    e7WeylDenom θ = (-(2 ^ 63 : ℂ) * Complex.I) * ∏ α ∈ e7PosRoots, (Real.sin ((∑ i : Fin 7, (α i : ℝ) * θ i) / 2) : ℂ) := by
  rw [e7_weylDenom_eq_exp_prod]
  have hfac (α : Fin 7 → ℤ) :
      Complex.exp ((((∑ i : Fin 7, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((((∑ i : Fin 7, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I)) =
      (2 * Complex.I) * (Real.sin ((∑ i : Fin 7, (α i : ℝ) * θ i) / 2) : ℂ) := by
    set x : ℝ := (∑ i : Fin 7, (α i : ℝ) * θ i) / 2
    rw [Complex.ofReal_sin, Complex.sin, show -(x : ℂ) * Complex.I = -((x : ℂ) * Complex.I) by ring]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [Complex.I_ne_zero]
    linear_combination -(Complex.exp (-((x : ℂ) * Complex.I)) - Complex.exp ((x : ℂ) * Complex.I)) * hI
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, e7_root_and_weight_cards.2.1]
  rw [show (Complex.I : ℂ) ^ 63 = -Complex.I by
    rw [show (63 : ℕ) = 4 * 15 + 3 by rfl, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul, Complex.I_pow_three]]
  ring

theorem e7WeylDenom_norm_sq_pos_of_regular {θ : Fin 7 → ℝ}
    (hreg : ∀ α ∈ e7PosRoots, Real.sin ((∑ i : Fin 7, (α i : ℝ) * θ i) / 2) ≠ 0) : 0 < ‖e7WeylDenom θ‖ ^ 2 := by
  have hpre : (-(2 ^ 63 : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hne : e7WeylDenom θ ≠ 0 := by
    rw [e7_weylDenom_eq_trig]; exact mul_ne_zero hpre (Finset.prod_ne_zero_iff.mpr fun α hα => Complex.ofReal_ne_zero.mpr (hreg α hα))
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- **Dense Cancellation on `T⁷`:** continuous functions agreeing after multiplying by `e7WeylDenom` are equal everywhere. -/
theorem eq_of_e7WeylDenom_mul_eq {f g : (Fin 7 → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ : Fin 7 → ℝ, e7WeylDenom θ * f θ = e7WeylDenom θ * g θ) (θ : Fin 7 → ℝ) : f θ = g θ := by
  let v : Fin 7 → ℝ := fun i => ((e7Gram *ᵥ e7Rho) i : ℝ)
  have hv_pos (α : Fin 7 → ℤ) (hα : α ∈ e7PosRoots) : 0 < (∑ i : Fin 7, (α i : ℝ) * v i) / 2 := by
    have hdot : ∑ i : Fin 7, (α i : ℝ) * v i = (e7Height α : ℝ) := by dsimp [v]; exact_mod_cast (rfl : α ⬝ᵥ (e7Gram *ᵥ e7Rho) = e7Height α)
    rw [hdot]; exact div_pos (Int.cast_pos.mpr (e7_posRoots_height_pos α hα)) two_pos
  have hpos (a c : ℝ) (hc : 0 < c) : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → Real.sin (a + c * t) ≠ 0 := by
    let k : ℤ := Int.floor (a / Real.pi)
    have hlo : (k : ℝ) * Real.pi ≤ a := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
    have hhi : a < ((k : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
    refine ⟨(((k : ℝ) + 1) * Real.pi - a) / c, div_pos (by linarith) hc, fun t ht0 htd h0 => ?_⟩
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
    have hk1 : k < m := by exact_mod_cast lt_of_mul_lt_mul_right (by nlinarith : (k : ℝ) * Real.pi < (m : ℝ) * Real.pi) Real.pi_pos.le
    have hk2 : m < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (by have := (lt_div_iff₀ hc).mp htd; linarith : (m : ℝ) * Real.pi < ((k : ℝ) + 1) * Real.pi) Real.pi_pos.le
    omega
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ e7PosRoots, ∀ t : ℝ, 0 < t → t < δ →
      Real.sin ((∑ i : Fin 7, (α i : ℝ) * (θ i + t * v i)) / 2) ≠ 0 := by
    have hall : ∀ α : e7PosRoots, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
        Real.sin ((∑ i : Fin 7, (α.1 i : ℝ) * (θ i + t * v i)) / 2) ≠ 0 := fun ⟨α, hα⟩ => by
      obtain ⟨δ, hδ, hs⟩ := hpos ((∑ i : Fin 7, (α i : ℝ) * θ i) / 2) ((∑ i : Fin 7, (α i : ℝ) * v i) / 2) (hv_pos α hα)
      exact ⟨δ, hδ, fun t ht0 htd => by
        rw [show (∑ i : Fin 7, (α i : ℝ) * (θ i + t * v i)) / 2 = (∑ i : Fin 7, (α i : ℝ) * θ i) / 2 + ((∑ i : Fin 7, (α i : ℝ) * v i) / 2) * t by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; ring]; exact hs t ht0 htd⟩
    choose δf hδf_pos hδf_sin using hall
    obtain ⟨αm, _, hmin⟩ := Finset.exists_min_image Finset.univ δf ⟨⟨e7SimpleRoot 0, (e7Refl_posRoots 0).2.2.1⟩, Finset.mem_univ _⟩
    exact ⟨δf αm, hδf_pos αm, fun α hα t ht0 htd => hδf_sin ⟨α, hα⟩ t ht0 (lt_of_lt_of_le htd (hmin ⟨α, hα⟩ (Finset.mem_univ _)))⟩
  obtain ⟨δ, hδ, hsin⟩ := hδ_ex
  let u : ℕ → (Fin 7 → ℝ) := fun n i => θ i + (δ / ((n : ℝ) + 2)) * v i
  have heq (n : ℕ) : f (u n) = g (u n) := by
    refine mul_left_cancel₀ ?_ (h (u n))
    rw [e7_weylDenom_eq_trig]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun α hα => Complex.ofReal_ne_zero.mpr
        (hsin α hα _ (div_pos hδ (by positivity)) ((div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by nlinarith))))
  have htend : Filter.Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu : Filter.Tendsto u Filter.atTop (nhds θ) := tendsto_pi_nhds.mpr fun i => by simpa [u] using tendsto_const_nhds.add (htend.mul tendsto_const_nhds)
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp hu) ((hg.continuousAt.tendsto.comp hu).congr fun n => (heq n).symm)

end
end EverythingIsALie.Lie.CompactE7Chars
