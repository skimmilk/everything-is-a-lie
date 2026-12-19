/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.CompactE6TorusOrthogonality
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# `E₆` Positive Roots, Simple Reflections, Dominant Orbits, and Weyl Denominator Product Identity

Foundational root-system and group-ring infrastructure for the all-weight `E₆` character ring:
1. The `36` positive roots `e6PosRoots` (`∑ α = 2 ρ`), the `6` simple reflections `e6Refl`
   generating `W(E₆)` (`|W(E₆)| = 51,840`), the longest element `e6W0 ∈ W(E₆)` acting as
   `-e6ChargeConj` (`e6WeylSign e6W0 = 1`), and existence, uniqueness, and strict height
   maximality of dominant representatives in every `W(E₆)`-orbit.
2. The group ring `E6Alg = ℤ[P(E₆)]`, the exact **Weyl denominator product identity**
   `e6WeylDenom θ = ∏_{α ∈ Φ⁺} (e^{i α·θ/2} - e^{-i α·θ/2}) = 2^36 ∏_{α ∈ Φ⁺} sin(α·θ/2)`,
   positivity of `‖e6WeylDenom θ‖²` on regular points, and dense cancellation on `T⁶`.
-/

namespace EverythingIsALie.Lie.CompactE6Chars

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.Lie.CompactE6
noncomputable section

abbrev E6Alg := AddMonoidAlgebra ℤ (Fin 6 → ℤ)

/-! ### 0. Polymorphic `Fintype` Helpers (Preventing `51,840`-Element Enumeration Reduction) -/

def frozenUniv (α : Type*) [Fintype α] : Finset α := Classical.choose (⟨Finset.univ, rfl⟩ : ∃ s : Finset α, s = Finset.univ)
lemma frozenUniv_eq (α : Type*) [Fintype α] : frozenUniv α = Finset.univ := Classical.choose_spec (⟨Finset.univ, rfl⟩ : ∃ s : Finset α, s = Finset.univ)
lemma mem_frozenUniv {α : Type*} [Fintype α] (a : α) : a ∈ frozenUniv α := by rw [frozenUniv_eq]; exact Finset.mem_univ a
lemma sum_frozenUniv {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M] (f : α → M) : ∑ a ∈ frozenUniv α, f a = ∑ a : α, f a := by rw [frozenUniv_eq]
def e6WeylSet : Finset E6Weyl := frozenUniv E6Weyl
lemma mem_e6WeylSet (w : E6Weyl) : w ∈ e6WeylSet := mem_frozenUniv w
lemma e6WeylSet_sum_eq {M : Type*} [AddCommMonoid M] (f : E6Weyl → M) : ∑ w ∈ e6WeylSet, f w = ∑ w : E6Weyl, f w := sum_frozenUniv f
lemma fintype_exists_max {α : Type*} [Fintype α] [Nonempty α] (f : α → ℤ) : ∃ a : α, ∀ b : α, f b ≤ f a :=
  let ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset α) f Finset.univ_nonempty; ⟨a, fun b => ha b (Finset.mem_univ b)⟩
lemma fintype_exists_max_pred {α : Type*} [Fintype α] (P : α → Prop) {a₀ : α} (h₀ : P a₀) (f : α → ℤ) : ∃ a : α, P a ∧ ∀ b : α, P b → f b ≤ f a := by
  classical
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image (Finset.univ.filter P) f ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, h₀⟩⟩
  exact ⟨a, (Finset.mem_filter.mp ha).2, fun b hb => hm b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)⟩
lemma fintype_sum_equiv_of {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M] (e : α ≃ α) (f g : α → M) (h : ∀ a, f a = g (e a)) :
    ∑ a : α, f a = ∑ a : α, g a := Fintype.sum_equiv e f g h

/-! ### 1. Weight Geometry, Longest Element `w₀`, Positive Roots, and Simple-Reflection Generation -/

def e6Inner (x y : Fin 6 → ℤ) : ℤ := x ⬝ᵥ (e6Gram *ᵥ y)
def e6Height (c : Fin 6 → ℤ) : ℤ := e6Inner c e6Rho
def e6NormSq (c : Fin 6 → ℤ) : ℤ := e6Inner c c

lemma e6Inner_comm (x y : Fin 6 → ℤ) : e6Inner x y = e6Inner y x := by
  simp only [e6Inner, e6Gram, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
lemma e6Inner_add_left (a b c : Fin 6 → ℤ) : e6Inner (a + b) c = e6Inner a c + e6Inner b c := add_dotProduct a b _
lemma e6Inner_add_right (a b c : Fin 6 → ℤ) : e6Inner a (b + c) = e6Inner a b + e6Inner a c := by rw [e6Inner, Matrix.mulVec_add, dotProduct_add]; rfl
lemma e6Inner_neg_left (a b : Fin 6 → ℤ) : e6Inner (-a) b = -e6Inner a b := neg_dotProduct a _
lemma e6Inner_smul_left (k : ℤ) (a b : Fin 6 → ℤ) : e6Inner (k • a) b = k * e6Inner a b := smul_dotProduct k a _
lemma e6Inner_smul (w : E6Weyl) (a b : Fin 6 → ℤ) : e6Inner (w • a) (w • b) = e6Inner a b := e6Gram_smul_dot w a b
lemma e6Height_add (a b : Fin 6 → ℤ) : e6Height (a + b) = e6Height a + e6Height b := e6Inner_add_left a b e6Rho
lemma e6Height_neg (a : Fin 6 → ℤ) : e6Height (-a) = -e6Height a := e6Inner_neg_left a e6Rho
lemma e6Height_smul (k : ℤ) (a : Fin 6 → ℤ) : e6Height (k • a) = k * e6Height a := e6Inner_smul_left k a e6Rho
lemma e6Height_zero : e6Height 0 = 0 := by decide
lemma e6Height_simpleRoot (i : Fin 6) : e6Height (e6SimpleRoot i) = 3 := by fin_cases i <;> decide
lemma e6NormSq_nonneg (c : Fin 6 → ℤ) : 0 ≤ e6NormSq c := by
  have h4 : 4 * e6NormSq c = e6UDot (e6ToU c) (e6ToU c) := (e6UDot_e6ToU c c).symm
  have hnn : 0 ≤ e6UDot (e6ToU c) (e6ToU c) := by
    unfold e6UDot; nlinarith [mul_self_nonneg (e6ToU c 0), mul_self_nonneg (e6ToU c 1), mul_self_nonneg (e6ToU c 2), mul_self_nonneg (e6ToU c 3), mul_self_nonneg (e6ToU c 4), mul_self_nonneg (e6ToU c 5)]
  omega
lemma e6NormSq_smul (w : E6Weyl) (c : Fin 6 → ℤ) : e6NormSq (w • c) = e6NormSq c := e6Inner_smul w c c
lemma e6NormSq_rho_add (x : Fin 6 → ℤ) : e6NormSq (e6Rho + x) = e6NormSq e6Rho + 2 * e6Height x + e6NormSq x := by
  rw [e6NormSq, e6Inner_add_left, e6Inner_add_right, e6Inner_add_right, e6Inner_comm e6Rho x]; unfold e6Height e6NormSq; ring
def e6FundWeight (i : Fin 6) : Fin 6 → ℤ := Pi.single i 1
def e6DomWeight (lam : Fin 6 → ℕ) : Fin 6 → ℤ := fun i => (lam i : ℤ)
def e6IsDom (c : Fin 6 → ℤ) : Prop := ∀ i : Fin 6, 0 ≤ c i
def e6ConjWt (lam : Fin 6 → ℕ) : Fin 6 → ℕ := ![lam 5, lam 1, lam 4, lam 3, lam 2, lam 0]
lemma e6ConjWt_invol (lam : Fin 6 → ℕ) : e6ConjWt (e6ConjWt lam) = lam := by funext i; fin_cases i <;> rfl
lemma e6DomWeight_eq_sum (lam : Fin 6 → ℕ) : e6DomWeight lam = ∑ i : Fin 6, (lam i : ℤ) • e6FundWeight i := by
  ext j; simp [e6DomWeight, e6FundWeight, Finset.sum_apply, Pi.single_apply]
lemma e6DomWeight_injective : Function.Injective e6DomWeight := fun _ _ h => funext fun i => Int.ofNat.inj (congrFun h i)
lemma e6DomWeight_zero : e6DomWeight 0 = 0 := rfl
lemma e6_coroot_domWeight (lam : Fin 6 → ℕ) (i : Fin 6) : e6SimpleCoroots i ⬝ᵥ e6DomWeight lam = (lam i : ℤ) := by simp [e6SimpleCoroots, e6DomWeight]
lemma e6_rho_add_domWeight_strictDom (lam : Fin 6 → ℕ) : e6CompactWeylData.IsStrictDom (e6Rho + e6DomWeight lam) := fun i => by
  change 0 < e6SimpleCoroots i ⬝ᵥ (e6Rho + e6DomWeight lam); rw [dotProduct_add, e6_coroot_domWeight, show e6SimpleCoroots i ⬝ᵥ e6Rho = 1 by fin_cases i <;> decide]; omega
lemma e6_eq_domWeight_of_isDom {c : Fin 6 → ℤ} (hc : e6IsDom c) : c = e6DomWeight (fun i => (c i).toNat) := funext fun i => (Int.toNat_of_nonneg (hc i)).symm
lemma e6_strictDom_iff_exists_domWeight (s : Fin 6 → ℤ) : e6CompactWeylData.IsStrictDom s ↔ ∃ lam : Fin 6 → ℕ, s = e6Rho + e6DomWeight lam := by
  refine ⟨fun hs => ⟨fun i => (s i - 1).toNat, funext fun i => ?_⟩, fun ⟨lam, h⟩ => h ▸ e6_rho_add_domWeight_strictDom lam⟩
  have hi : 0 < s i := by simpa [e6CompactWeylData, e6SimpleCoroots] using hs i
  have hr : e6Rho i = 1 := by fin_cases i <;> rfl
  simp only [Pi.add_apply, hr, e6DomWeight]; omega
lemma e6Height_nonneg_of_isDom {c : Fin 6 → ℤ} (hc : e6IsDom c) : 0 ≤ e6Height c := by
  have hpos (i : Fin 6) : 0 < (e6Gram *ᵥ e6Rho) i := by fin_cases i <;> decide
  unfold e6Height e6Inner dotProduct; exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (le_of_lt (hpos i))
lemma e6Height_domWeight_nonneg (lam : Fin 6 → ℕ) : 0 ≤ e6Height (e6DomWeight lam) := e6Height_nonneg_of_isDom fun i => Int.natCast_nonneg (lam i)

/-- The longest element `w₀ ∈ W(E₆)` (`w₀ = -e6ChargeConjMat`, length `36`, `e6WeylSign w₀ = 1`). -/
def e6W0 : E6Weyl := ⟨-e6ChargeConjMat, by decide, by decide⟩

lemma e6W0_det : e6W0.val.det = 1 := by
  let σ : Equiv.Perm (Fin 6) := Equiv.swap 0 5 * Equiv.swap 2 4
  have hM : e6ChargeConjMat = (1 : Matrix (Fin 6) (Fin 6) ℤ).submatrix σ id := by ext i j; fin_cases i <;> fin_cases j <;> decide
  change (-e6ChargeConjMat).det = 1
  rw [Matrix.det_neg, Fintype.card_fin, hM, Matrix.det_permute, Matrix.det_one, mul_one, show Equiv.Perm.sign σ = 1 by decide]; norm_num
lemma e6W0_sign : e6WeylSign e6W0 = 1 := by simp [e6WeylSign, e6W0_det]
lemma e6W0_mul_self : e6W0 * e6W0 = 1 := E6Weyl.ext (by decide)
lemma e6W0_inv : e6W0⁻¹ = e6W0 := inv_eq_of_mul_eq_one_right e6W0_mul_self
lemma e6W0_smul (c : Fin 6 → ℤ) : e6W0 • c = -e6ChargeConj c := Matrix.neg_mulVec _ _
lemma e6W0_smul_rho : e6W0 • e6Rho = -e6Rho := by decide
lemma e6W0_smul_conjWt (lam : Fin 6 → ℕ) : e6W0 • e6DomWeight (e6ConjWt lam) = -e6DomWeight lam := by
  ext i; rw [e6W0_smul]; fin_cases i <;> simp [e6ChargeConj, e6ChargeConjMat, e6DomWeight, e6ConjWt, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
lemma e6_posRoots_height_pos : ∀ α ∈ e6PosRoots, 0 < e6Height α := fun α hα => (show ∀ β ∈ e6PosRootsList, 0 < e6Height β by decide) α (List.mem_toFinset.mp hα)
lemma e6Refl_mul_self' (i : Fin 6) : e6Refl i * e6Refl i = 1 := E6Weyl.ext (by fin_cases i <;> decide)
lemma e6Refl_posRoots (i : Fin 6) :
    e6Refl i • e6SimpleRoot i = -e6SimpleRoot i ∧ e6Refl i • e6Rho = e6Rho - e6SimpleRoot i ∧
    e6SimpleRoot i ∈ e6PosRoots ∧ ∀ α ∈ e6PosRoots, α ≠ e6SimpleRoot i → e6Refl i • α ∈ e6PosRoots :=
  ⟨by fin_cases i <;> decide, by fin_cases i <;> decide, List.mem_toFinset.mpr (by fin_cases i <;> decide),
    fun α hα hne => List.mem_toFinset.mpr ((show ∀ β ∈ e6PosRootsList, β ≠ e6SimpleRoot i → e6Refl i • β ∈ e6PosRootsList by fin_cases i <;> decide) α (List.mem_toFinset.mp hα) hne)⟩

private lemma e6_even_false5 : Even (Finset.univ.filter fun _ : Fin 5 => false = true).card := by decide
private def e6EspSwap (a b : Fin 5) : EvenSignedPerm 5 := ⟨(Equiv.swap a b, fun _ => false), e6_even_false5⟩
private def e6EspFlip0 (k : Fin 4) : EvenSignedPerm 5 := ⟨(1, fun m => decide (m = 0 ∨ m = k.succ)), by fin_cases k <;> decide⟩
private def e6TenStab' (j : Fin 5) (b : Bool) : EvenSignedPerm 5 :=
  ⟨(Equiv.swap (0 : Fin 5) j, if b then fun _ => false else fun k => decide (k = j ∨ k = if j = 0 then 1 else 0)),
   by fin_cases j <;> cases b <;> decide⟩

/-- The `6` simple reflections `e6Refl 0, …, e6Refl 5` generate the entire `51,840`-element Weyl group `W(E₆)`. -/
theorem e6Refl_closure_eq_top : Subgroup.closure (Set.range e6Refl) = ⊤ := by
  set G := Subgroup.closure (Set.range e6Refl)
  have hr (i : Fin 6) : e6Refl i ∈ G := Subgroup.subset_closure ⟨i, rfl⟩
  have hstab_id : e6Stab ⟨(1, fun _ => false), e6_even_false5⟩ = 1 :=
    E6Weyl.ext <| Matrix.ext_of_mulVec_single fun j => e6ToU_injective <| by
      change e6ToU (e6StabMat _ *ᵥ Pi.single j 1) = e6ToU ((1 : Matrix (Fin 6) (Fin 6) ℤ) *ᵥ Pi.single j 1)
      rw [e6ToU_stabMat, Matrix.one_mulVec]
      ext i; refine Fin.lastCases rfl (fun k => by simp [e6UStabAct, show (1 : Equiv.Perm (Fin 5)).symm k = k from rfl]) i
  have hstab_comp (a b c : EvenSignedPerm 5)
      (hσ : a.1.1 = b.1.1 * c.1.1) (hε : ∀ k, a.1.2 k = xor (b.1.2 k) (c.1.2 (b.1.1.symm k))) :
      e6Stab a = e6Stab b * e6Stab c :=
    E6Weyl.ext <| Matrix.ext_of_mulVec_single fun j => e6ToU_injective <| by
      change e6ToU (e6StabMat a *ᵥ Pi.single j 1) = e6ToU ((e6StabMat b * e6StabMat c) *ᵥ Pi.single j 1)
      rw [← Matrix.mulVec_mulVec, e6ToU_stabMat, e6ToU_stabMat, e6ToU_stabMat]
      ext i; refine Fin.lastCases rfl (fun k => ?_) i
      simp only [e6UStabAct, Fin.lastCases_castSucc, hσ, hε, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
      cases b.1.2 k <;> cases c.1.2 (b.1.1.symm k) <;> simp
  have hconj {a b : E6Weyl} (ha : a ∈ G) (hb : b ∈ G) : a * b * a ∈ G := mul_mem (mul_mem ha hb) ha
  have h0_1 : e6Stab (e6EspSwap 0 1) ∈ G := by rw [show e6Stab (e6EspSwap 0 1) = e6Refl 2 by decide]; exact hr 2
  have h1_2 : e6Stab (e6EspSwap 1 2) ∈ G := by rw [show e6Stab (e6EspSwap 1 2) = e6Refl 3 by decide]; exact hr 3
  have h2_3 : e6Stab (e6EspSwap 2 3) ∈ G := by rw [show e6Stab (e6EspSwap 2 3) = e6Refl 4 by decide]; exact hr 4
  have h3_4 : e6Stab (e6EspSwap 3 4) ∈ G := by rw [show e6Stab (e6EspSwap 3 4) = e6Refl 5 by decide]; exact hr 5
  have h0_2 : e6Stab (e6EspSwap 0 2) ∈ G := by rw [show e6Stab (e6EspSwap 0 2) = e6Refl 3 * e6Refl 2 * e6Refl 3 by decide]; exact hconj (hr 3) (hr 2)
  have h0_3 : e6Stab (e6EspSwap 0 3) ∈ G := by rw [show e6Stab (e6EspSwap 0 3) = e6Refl 4 * e6Stab (e6EspSwap 0 2) * e6Refl 4 by decide]; exact hconj (hr 4) h0_2
  have h0_4 : e6Stab (e6EspSwap 0 4) ∈ G := by rw [show e6Stab (e6EspSwap 0 4) = e6Refl 5 * e6Stab (e6EspSwap 0 3) * e6Refl 5 by decide]; exact hconj (hr 5) h0_3
  have h1_3 : e6Stab (e6EspSwap 1 3) ∈ G := by rw [show e6Stab (e6EspSwap 1 3) = e6Refl 4 * e6Refl 3 * e6Refl 4 by decide]; exact hconj (hr 4) (hr 3)
  have h1_4 : e6Stab (e6EspSwap 1 4) ∈ G := by rw [show e6Stab (e6EspSwap 1 4) = e6Refl 5 * e6Stab (e6EspSwap 1 3) * e6Refl 5 by decide]; exact hconj (hr 5) h1_3
  have h2_4 : e6Stab (e6EspSwap 2 4) ∈ G := by rw [show e6Stab (e6EspSwap 2 4) = e6Refl 5 * e6Refl 4 * e6Refl 5 by decide]; exact hconj (hr 5) (hr 4)
  have hrefl (a : Fin 5) : e6Stab (e6EspSwap a a) ∈ G := by rw [show e6EspSwap a a = ⟨(1, fun _ => false), e6_even_false5⟩ from Subtype.ext (Prod.ext (Equiv.swap_self a) rfl), hstab_id]; exact one_mem _
  have hsym {a b : Fin 5} (h : e6Stab (e6EspSwap a b) ∈ G) : e6Stab (e6EspSwap b a) ∈ G := by rwa [show e6EspSwap b a = e6EspSwap a b from Subtype.ext (Prod.ext (Equiv.swap_comm b a) rfl)]
  have hswap (a b : Fin 5) : e6Stab (e6EspSwap a b) ∈ G := by
    fin_cases a <;> fin_cases b <;> [ exact hrefl 0; exact h0_1; exact h0_2; exact h0_3; exact h0_4; exact hsym h0_1; exact hrefl 1; exact h1_2; exact h1_3; exact h1_4;
      exact hsym h0_2; exact hsym h1_2; exact hrefl 2; exact h2_3; exact h2_4; exact hsym h0_3; exact hsym h1_3; exact hsym h2_3; exact hrefl 3; exact h3_4;
      exact hsym h0_4; exact hsym h1_4; exact hsym h2_4; exact hsym h3_4; exact hrefl 4 ]
  have hperm (σ : Equiv.Perm (Fin 5)) : e6Stab ⟨(σ, fun _ => false), e6_even_false5⟩ ∈ G := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => rw [hstab_id]; exact one_mem _
    | swap_mul f x y _ ih => rw [hstab_comp ⟨(Equiv.swap x y * f, fun _ => false), e6_even_false5⟩ (e6EspSwap x y) ⟨(f, fun _ => false), e6_even_false5⟩ rfl (fun _ => rfl)]; exact mul_mem (hswap x y) ih
  have hf01 : e6Stab (e6EspFlip0 0) ∈ G := by rw [show e6Stab (e6EspFlip0 0) = e6Refl 1 * e6Refl 2 by decide]; exact mul_mem (hr 1) (hr 2)
  have hf0 (k : Fin 4) : e6Stab (e6EspFlip0 k) ∈ G := by
    rw [show e6Stab (e6EspFlip0 k) = e6Stab (e6EspSwap 1 k.succ) * e6Stab (e6EspFlip0 0) * e6Stab (e6EspSwap 1 k.succ) by fin_cases k <;> decide]; exact hconj (hswap 1 k.succ) hf01
  have hstab (s : EvenSignedPerm 5) : e6Stab s ∈ G := by
    rcases s with ⟨⟨σ, ε⟩, hε⟩
    rw [hstab_comp ⟨(σ, ε), hε⟩ ⟨(1, ε), hε⟩ ⟨(σ, fun _ => false), e6_even_false5⟩ (by simp) (fun _ => by simp)]
    refine mul_mem ?_ (hperm σ)
    let gF (k : Fin 4) : E6Weyl := if ε k.succ then e6Stab (e6EspFlip0 k) else 1
    have hgF (k : Fin 4) : gF k ∈ G := by dsimp only [gF]; split_ifs; exact hf0 k; exact one_mem _
    have hpar : ε 0 = xor (xor (ε 1) (ε 2)) (xor (ε 3) (ε 4)) := by
      rw [Finset.card_filter, Fin.sum_univ_five] at hε
      cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3 <;> cases h4 : ε 4 <;>
        simp [h0, h1, h2, h3, h4] at hε ⊢ <;> exact absurd hε (by decide)
    have hact (k : Fin 4) (c : Fin 6 → ℤ) : e6ToU ((gF k) • c) =
        Fin.lastCases (e6ToU c 5) (fun m => (if ε k.succ && (m == 0 || m == k.succ) then -1 else 1) * e6ToU c m.castSucc) := by
      dsimp only [gF]; split_ifs with hk
      · change e6ToU (e6StabMat (e6EspFlip0 k) *ᵥ c) = _; rw [e6ToU_stabMat]
        ext i; refine Fin.lastCases rfl (fun m => by simp [e6UStabAct, e6EspFlip0, hk, show (1 : Equiv.Perm (Fin 5)).symm m = m from rfl]) i
      · rw [one_smul]; ext i; refine Fin.lastCases rfl (fun m => by simp [hk]) i
    have hprod : e6Stab ⟨(1, ε), hε⟩ = gF 0 * gF 1 * gF 2 * gF 3 := by
      apply E6Weyl.ext; apply Matrix.ext_of_mulVec_single; intro j; apply e6ToU_injective
      change e6ToU (e6StabMat ⟨(1, ε), hε⟩ *ᵥ Pi.single j 1) = e6ToU ((gF 0 * gF 1 * gF 2 * gF 3) • Pi.single j 1)
      rw [e6ToU_stabMat, mul_smul, mul_smul, mul_smul, hact 0, hact 1, hact 2, hact 3]
      ext i; refine Fin.lastCases rfl (fun m => ?_) i
      simp only [e6UStabAct, Fin.lastCases_castSucc, show (1 : Equiv.Perm (Fin 5)).symm m = m from rfl]
      fin_cases m <;> (cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3 <;> cases h4 : ε 4 <;> simp [hpar, h1, h2, h3, h4])
    rw [hprod]; exact mul_mem (mul_mem (mul_mem (hgF 0) (hgF 1)) (hgF 2)) (hgF 3)
  rw [eq_top_iff]; intro M _
  have hmem := e6Weyl_mem_weights27 M (List.mem_toFinset.mpr (by decide) : e6Omega0 ∈ e6Weights27)
  have hcases : ∀ x ∈ e6Weights27List, e6ToU x = ![0, 0, 0, 0, 0, 4] ∨
      (e6ToU x 5 = 1 ∧ ∀ k : Fin 5, e6ToU x k.castSucc = -1 ∨ e6ToU x k.castSucc = 1) ∨ (∃ j b, e6ToU x = e6TenU j b) := by decide
  rcases hcases _ (List.mem_toFinset.mp hmem) with h4 | ⟨h1, hpm⟩ | ⟨j, b, hj⟩
  · obtain ⟨w, rfl⟩ := e6Weyl_eq_stab_of_fix_omega0 (e6ToU_injective (h4.trans (by decide))); exact hstab w
  · let f : Fin 4 → Bool := fun j => decide (e6ToU (M • e6Omega0) j.succ.castSucc = -1)
    let oddBit : Bool := decide (Odd (Finset.univ.filter fun j : Fin 4 => f j = true).card)
    let s : EvenSignedPerm 5 := ⟨(1, Fin.cons oddBit f), by
      have hc : (Finset.univ.filter fun i : Fin 5 => (Fin.cons oddBit f : Fin 5 → Bool) i = true).card =
          (if oddBit = true then 1 else 0) + (Finset.univ.filter fun j : Fin 4 => f j = true).card := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]; rfl
      rw [hc]; by_cases ho : Odd (Finset.univ.filter fun j : Fin 4 => f j = true).card
      · rw [show oddBit = true from decide_eq_true ho, if_pos rfl]; exact Odd.add_odd odd_one ho
      · rw [show oddBit = false from decide_eq_false ho]; simpa using Nat.not_odd_iff_even.mp ho⟩
    let C : E6Weyl := e6Stab s * e6Refl 0
    have hCo : C • e6Omega0 = M • e6Omega0 := e6ToU_injective <| by
      have hs0 : e6ToU ((e6Refl 0) • e6Omega0) = ![-1, 1, 1, 1, 1, 1] := by decide
      have hCu : e6ToU (C • e6Omega0) = e6UStabAct s ![-1, 1, 1, 1, 1, 1] := by
        simp only [C, mul_smul]; change e6ToU (e6StabMat s *ᵥ _) = _; rw [e6ToU_stabMat, hs0]
      have hrest (j : Fin 4) : e6ToU (C • e6Omega0) j.succ.castSucc = e6ToU (M • e6Omega0) j.succ.castSucc := by
        rw [hCu]; dsimp only [s]; simp only [e6UStabAct, Fin.lastCases_castSucc, Fin.cons_succ]
        have h1j : (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) ((1 : Equiv.Perm (Fin 5)).symm j.succ).castSucc = 1 := by fin_cases j <;> rfl
        rw [h1j, mul_one]; rcases hpm j.succ with hp | hp
        · rw [if_pos (by simp only [f, decide_eq_true_eq]; exact hp), hp]
        · rw [if_neg (by simp only [f, decide_eq_true_eq]; omega), hp]
      have h5 : e6ToU (C • e6Omega0) 5 = 1 := by rw [hCu]; rfl
      have h0 : e6ToU (C • e6Omega0) 0 = e6ToU (M • e6Omega0) 0 := by
        obtain ⟨q1, hq1⟩ := (isE6U_e6ToU (C • e6Omega0)).2; obtain ⟨q2, hq2⟩ := (isE6U_e6ToU (M • e6Omega0)).2
        have h0c : e6ToU (C • e6Omega0) 0 = -1 ∨ e6ToU (C • e6Omega0) 0 = 1 := by
          change e6ToU (C • e6Omega0) (0 : Fin 5).castSucc = -1 ∨ e6ToU (C • e6Omega0) (0 : Fin 5).castSucc = 1
          rw [hCu]; dsimp only [s]; simp only [e6UStabAct, Fin.lastCases_castSucc, Fin.cons_zero]
          have h10 : (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) ((1 : Equiv.Perm (Fin 5)).symm 0).castSucc = -1 := rfl
          rw [h10]; by_cases ho : oddBit = true <;> simp [ho]
        have hpm0 : e6ToU (M • e6Omega0) 0 = -1 ∨ e6ToU (M • e6Omega0) 0 = 1 := hpm 0
        rw [show e6ToU (C • e6Omega0) 1 = e6ToU (M • e6Omega0) 1 from hrest 0,
          show e6ToU (C • e6Omega0) 2 = e6ToU (M • e6Omega0) 2 from hrest 1,
          show e6ToU (C • e6Omega0) 3 = e6ToU (M • e6Omega0) 3 from hrest 2,
          show e6ToU (C • e6Omega0) 4 = e6ToU (M • e6Omega0) 4 from hrest 3, h5] at hq1; rw [h1] at hq2
        rcases h0c with ha | ha <;> rcases hpm0 with hb | hb <;> omega
      ext i; fin_cases i; exact h0; exact hrest 0; exact hrest 1; exact hrest 2; exact hrest 3; exact h5.trans h1.symm
    obtain ⟨w, hw⟩ := e6Weyl_eq_stab_of_fix_omega0 (N := C⁻¹ * M) (by rw [mul_smul, ← hCo, inv_smul_smul])
    rw [show M = C * e6Stab w by rw [← hw, mul_inv_cancel_left]]
    exact mul_mem (mul_mem (hstab s) (hr 0)) (hstab w)
  · let sFlip4 : EvenSignedPerm 5 := ⟨(1, ![false, true, true, true, true]), by decide⟩
    let g10 : E6Weyl := e6Refl 0 * e6Stab sFlip4 * e6Refl 0
    let C : E6Weyl := e6Stab (e6TenStab' j b) * g10
    have hCo : C • e6Omega0 = M • e6Omega0 := e6ToU_injective <| by
      have hg : e6ToU (g10 • e6Omega0) = ![-2, 0, 0, 0, 0, -2] := by decide
      have hact : e6UStabAct (e6TenStab' j b) ![-2, 0, 0, 0, 0, -2] = e6TenU j b := by ext i; fin_cases j <;> cases b <;> fin_cases i <;> decide
      rw [hj]; simp only [C, mul_smul]; change e6ToU (e6StabMat (e6TenStab' j b) *ᵥ _) = _; rw [e6ToU_stabMat, hg, hact]
    obtain ⟨w, hw⟩ := e6Weyl_eq_stab_of_fix_omega0 (N := C⁻¹ * M) (by rw [mul_smul, ← hCo, inv_smul_smul])
    rw [show M = C * e6Stab w by rw [← hw, mul_inv_cancel_left]]
    exact mul_mem (mul_mem (hstab (e6TenStab' j b)) (mul_mem (mul_mem (hr 0) (hstab sFlip4)) (hr 0))) (hstab w)

/-! ### 2. Dominant Orbit Existence, Uniqueness, and Strict Height Maximality -/

lemma e6Height_refl_smul (i : Fin 6) (c : Fin 6 → ℤ) : e6Height (e6Refl i • c) = e6Height c - 3 * c i := by
  rw [e6Refl_mulVec, sub_eq_add_neg, e6Height_add, e6Height_neg, e6Height_smul, e6Height_simpleRoot]; ring

theorem e6_exists_dom_in_orbit (c : Fin 6 → ℤ) : ∃ w : E6Weyl, e6IsDom (w • c) := by
  obtain ⟨w, hmax⟩ := fintype_exists_max (fun w : E6Weyl => e6Height (w • c))
  refine ⟨w, fun i => ?_⟩; by_contra hlt; push Not at hlt
  have hle := hmax (e6Refl i * w); rw [mul_smul, e6Height_refl_smul] at hle; omega

/-- **Uniqueness of the dominant weight in every `W(E₆)`-orbit** (parabolic-perturbation reduction
to `e6_chamber_disjoint`). -/
theorem e6_dominant_orbit_unique {c₁ c₂ : Fin 6 → ℤ} (h1 : e6IsDom c₁) (h2 : e6IsDom c₂)
    (w : E6Weyl) (hw : w • c₁ = c₂) : c₁ = c₂ := by
  let H : Subgroup E6Weyl := Subgroup.closure { r : E6Weyl | ∃ i : Fin 6, c₂ i = 0 ∧ r = e6Refl i }
  have hH_fix : ∀ h ∈ H, h • c₂ = c₂ := fun h hh =>
    Subgroup.closure_induction (p := fun u _ => u • c₂ = c₂)
      (by rintro _ ⟨i, hi, rfl⟩; rw [e6Refl_mulVec, hi, zero_smul, sub_zero])
      (one_smul _ _) (fun _ _ _ _ ha hb => by rw [mul_smul, hb, ha])
      (fun a _ ha => by rw [inv_smul_eq_iff, ha]) hh
  obtain ⟨h, hh, hmax⟩ := fintype_exists_max_pred (· ∈ H) H.one_mem (fun u : E6Weyl => e6Height (u • (w • e6Rho)))
  have hpos_wall (i : Fin 6) (hi : c₂ i = 0) : 0 ≤ (h • (w • e6Rho)) i := by
    by_contra hlt; push Not at hlt
    have hle := hmax (e6Refl i * h) (H.mul_mem (Subgroup.subset_closure ⟨i, hi, rfl⟩) hh)
    rw [mul_smul, e6Height_refl_smul] at hle; omega
  let N : ℕ := 1 + ∑ i : Fin 6, ((h • (w • e6Rho)) i).natAbs
  have hN_gt (i : Fin 6) : -((h • (w • e6Rho)) i) < (N : ℤ) := by
    have hle : ((h • (w • e6Rho)) i).natAbs ≤ ∑ j : Fin 6, ((h • (w • e6Rho)) j).natAbs :=
      Finset.single_le_sum (f := fun j : Fin 6 => ((h • (w • e6Rho)) j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have habs : -((h • (w • e6Rho)) i) ≤ (((h • (w • e6Rho)) i).natAbs : ℤ) := by omega
    dsimp only [N]; omega
  let s : Fin 6 → ℤ := e6Rho + (N : ℤ) • c₁
  have hs : ∀ i : Fin 6, 0 < e6SimpleCoroots i ⬝ᵥ s := fun i => by
    have hr : e6Rho i = 1 := by fin_cases i <;> rfl
    have hc := h1 i; simp only [e6SimpleCoroots, single_dotProduct, one_mul, s, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]; nlinarith
  let z : Fin 6 → ℤ := (h * w) • s
  have hz_eq : z = h • (w • e6Rho) + (N : ℤ) • c₂ := by
    change (h * w).val *ᵥ (e6Rho + (N : ℤ) • c₁) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]; change (h * w) • e6Rho + (N : ℤ) • ((h * w) • c₁) = _
    rw [mul_smul, mul_smul, hw, hH_fix h hh]
  have hz : ∀ i : Fin 6, 0 < e6SimpleCoroots i ⬝ᵥ z := fun i => by
    simp only [e6SimpleCoroots, single_dotProduct, one_mul]; rw [hz_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hc0 : c₂ i = 0
    · rw [hc0, mul_zero, add_zero]; have hge := hpos_wall i hc0
      by_contra hle; have hzi0 : z i = 0 := by rw [hz_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc0, mul_zero, add_zero]; omega
      have hfix_s : ((h * w)⁻¹ * e6Refl i * (h * w)) • s = s := by
        rw [mul_smul, mul_smul, show (h * w) • s = z from rfl, e6Refl_mulVec, hzi0, zero_smul, sub_zero, inv_smul_smul]
      have hrefl1 : e6Refl i = 1 := by
        have := congrArg (fun u => (h * w) * u * (h * w)⁻¹) (e6_chamber_disjoint s s hs hs _ hfix_s).2; simpa [mul_assoc] using this
      have hsg := congrArg e6WeylSign hrefl1; rw [e6Refl_sign i, map_one] at hsg; exact absurd hsg (by decide)
    · have hc1 : 1 ≤ c₂ i := lt_of_le_of_ne (h2 i) (Ne.symm hc0); have hgt := hN_gt i; nlinarith
  have hhw : h * w = 1 := (e6_chamber_disjoint s z hs hz (h * w) rfl).2
  calc c₁ = w⁻¹ • c₂ := by rw [← hw, inv_smul_smul]
    _ = h • c₂ := by rw [inv_eq_of_mul_eq_one_left hhw]
    _ = c₂ := hH_fix h hh

/-- Every dominant weight `c` strictly maximizes `e6Height` on its `W(E₆)`-orbit. -/
theorem e6_dom_strict_max_height {c : Fin 6 → ℤ} (hc : e6IsDom c) (w : E6Weyl) :
    w • c = c ∨ e6Height (w • c) < e6Height c := by
  obtain ⟨u, hmax⟩ := fintype_exists_max (fun u : E6Weyl => e6Height (u • c))
  have hdom_of_max (z : E6Weyl) (hz : ∀ y : E6Weyl, e6Height (y • c) ≤ e6Height (z • c)) : e6IsDom (z • c) := fun i => by
    by_contra hlt; push Not at hlt; have hle := hz (e6Refl i * z); rw [mul_smul, e6Height_refl_smul] at hle; omega
  have huc : u • c = c := e6_dominant_orbit_unique (hdom_of_max u hmax) hc u⁻¹ (by rw [inv_smul_smul])
  have hle : e6Height (w • c) ≤ e6Height c := by simpa [huc] using hmax w
  by_cases heq : e6Height (w • c) = e6Height c
  · left; exact e6_dominant_orbit_unique (hdom_of_max w fun y => (hmax y).trans (by rw [huc, heq])) hc w⁻¹ (by rw [inv_smul_smul])
  · exact Or.inr (lt_of_le_of_ne hle heq)

/-! ### 3. Group Ring `ℤ[P(E₆)]`, Exact Weyl Denominator Product Identity, and Dense Cancellation -/

def e6AlgAct (w : E6Weyl) : E6Alg →+* E6Alg :=
  AddMonoidAlgebra.mapDomainRingHom ℤ ⟨⟨(w • ·), Matrix.mulVec_zero _⟩, fun a b => Matrix.mulVec_add w.val a b⟩
def e6AlgNeg : E6Alg →+* E6Alg :=
  AddMonoidAlgebra.mapDomainRingHom ℤ ⟨⟨(-·), neg_zero⟩, neg_add⟩
def e6AlgEval (θ : Fin 6 → ℝ) : E6Alg →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift (R := ℤ) (M := Fin 6 → ℤ) (A := ℂ)
    ⟨⟨fun x => torusChar 6 (Multiplicative.toAdd x) θ, by simp [torusChar]⟩, fun a b => (torusChar_add 6 _ _ θ).symm⟩
def e6AlgAlt (s : Fin 6 → ℤ) : E6Alg := ∑ w ∈ e6WeylSet, (e6WeylSign w : ℤ) • AddMonoidAlgebra.single (w • s) 1
def e6AlgDenom : E6Alg := e6AlgAlt e6Rho
def e6AlgDenomProd : E6Alg := AddMonoidAlgebra.single e6Rho 1 * ∏ α ∈ e6PosRoots, (1 - AddMonoidAlgebra.single (-α) 1)
def e6WeylAlt (s : Fin 6 → ℤ) (θ : Fin 6 → ℝ) : ℂ := weylAlt e6CompactWeylData s θ
def e6WeylDenomProd (θ : Fin 6 → ℝ) : ℂ := torusChar 6 e6Rho θ * ∏ α ∈ e6PosRoots, (1 - torusChar 6 (-α) θ)

lemma e6AlgAct_coeff (w : E6Weyl) (p : E6Alg) (c : Fin 6 → ℤ) : (e6AlgAct w p).coeff c = p.coeff (w⁻¹ • c) := by
  have hinj : Function.Injective (fun x : Fin 6 → ℤ => w • x) := fun _ _ h => by simpa [inv_smul_smul] using congrArg (w⁻¹ • ·) h
  change (Finsupp.mapDomain (w • ·) p.coeff) c = p.coeff (w⁻¹ • c)
  simpa [smul_inv_smul] using Finsupp.mapDomain_apply hinj p.coeff (w⁻¹ • c)
lemma e6AlgAct_single (w : E6Weyl) (c : Fin 6 → ℤ) (m : ℤ) : e6AlgAct w (AddMonoidAlgebra.single c m) = AddMonoidAlgebra.single (w • c) m := AddMonoidAlgebra.mapDomain_single
lemma e6AlgAct_one (p : E6Alg) : e6AlgAct 1 p = p := AddMonoidAlgebra.ext (Finsupp.ext fun c => by simp [e6AlgAct_coeff])
lemma e6AlgAct_mul_act (w₁ w₂ : E6Weyl) (p : E6Alg) : e6AlgAct (w₁ * w₂) p = e6AlgAct w₁ (e6AlgAct w₂ p) := AddMonoidAlgebra.ext (Finsupp.ext fun c => by simp [e6AlgAct_coeff, mul_smul])
lemma e6AlgAct_smul (w : E6Weyl) (k : ℤ) (p : E6Alg) : e6AlgAct w (k • p) = k • e6AlgAct w p := AddMonoidAlgebra.ext (Finsupp.ext fun c => by simp)
lemma e6AlgNeg_single (c : Fin 6 → ℤ) (m : ℤ) : e6AlgNeg (AddMonoidAlgebra.single c m) = AddMonoidAlgebra.single (-c) m := AddMonoidAlgebra.mapDomain_single
lemma e6AlgNeg_smul (k : ℤ) (p : E6Alg) : e6AlgNeg (k • p) = k • e6AlgNeg p := AddMonoidAlgebra.ext (Finsupp.ext fun c => by simp)
lemma e6AlgEval_single (θ : Fin 6 → ℝ) (c : Fin 6 → ℤ) (m : ℤ) : e6AlgEval θ (AddMonoidAlgebra.single c m) = (m : ℂ) * torusChar 6 c θ := by simp [e6AlgEval]
lemma e6AlgEval_smul (θ : Fin 6 → ℝ) (k : ℤ) (p : E6Alg) : e6AlgEval θ (k • p) = (k : ℂ) * e6AlgEval θ p := by simp [zsmul_eq_mul]
lemma e6AlgEval_algAlt (s : Fin 6 → ℤ) (θ : Fin 6 → ℝ) : e6AlgEval θ (e6AlgAlt s) = e6WeylAlt s θ := by
  rw [e6AlgAlt, map_sum, e6WeylAlt, weylAlt, ← sum_frozenUniv]
  exact Finset.sum_congr rfl fun w _ => by rw [e6AlgEval_smul, e6AlgEval_single, Int.cast_one, one_mul]; rfl
lemma e6_sign_sq (w : E6Weyl) : (e6WeylSign w : ℤ) * (e6WeylSign w : ℤ) = 1 := by rcases Int.units_eq_one_or (e6WeylSign w) with h | h <;> simp [h]

lemma e6AlgAlt_coeff (s c : Fin 6 → ℤ) :
    (e6AlgAlt s).coeff c = ∑ w ∈ e6WeylSet, (e6WeylSign w : ℤ) * (AddMonoidAlgebra.single (w • s) (1 : ℤ)).coeff c := by
  simp only [e6AlgAlt, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

lemma e6AlgAlt_smul (w₀ : E6Weyl) (s : Fin 6 → ℤ) : e6AlgAlt (w₀ • s) = (e6WeylSign w₀ : ℤ) • e6AlgAlt s := by
  unfold e6AlgAlt; rw [Finset.smul_sum]
  refine Finset.sum_bij (fun w _ => w * w₀) (fun _ _ => mem_e6WeylSet _) (fun _ _ _ _ h => mul_right_cancel h)
    (fun u _ => ⟨u * w₀⁻¹, mem_e6WeylSet _, by simp⟩) (fun w _ => ?_)
  rw [map_mul, Units.val_mul, ← smul_smul, show (w * w₀) • s = w • w₀ • s from mul_smul w w₀ s]
  rcases Int.units_eq_one_or (e6WeylSign w₀) with h | h <;> simp [h, mul_comm]

lemma e6AlgAct_algAlt (w₀ : E6Weyl) (s : Fin 6 → ℤ) : e6AlgAct w₀ (e6AlgAlt s) = (e6WeylSign w₀ : ℤ) • e6AlgAlt s := by
  unfold e6AlgAlt; rw [map_sum, Finset.smul_sum]; simp_rw [e6AlgAct_smul, e6AlgAct_single]
  refine Finset.sum_bij (fun w _ => w₀ * w) (fun _ _ => mem_e6WeylSet _) (fun _ _ _ _ h => mul_left_cancel h)
    (fun u _ => ⟨w₀⁻¹ * u, mem_e6WeylSet _, by simp⟩) (fun w _ => ?_)
  rw [map_mul, Units.val_mul, ← smul_smul, show (w₀ * w) • s = w₀ • w • s from mul_smul w₀ w s]
  rcases Int.units_eq_one_or (e6WeylSign w₀) with h | h <;> simp [h]

lemma e6AlgNeg_algAlt (s : Fin 6 → ℤ) : e6AlgNeg (e6AlgAlt s) = e6AlgAlt (-s) := by
  rw [e6AlgAlt, e6AlgAlt, map_sum]
  exact Finset.sum_congr rfl fun w _ => by
    rw [e6AlgNeg_smul, e6AlgNeg_single, show -(w • s) = w • (-s) by change -(w.val *ᵥ s) = w.val *ᵥ (-s); rw [Matrix.mulVec_neg]]

lemma e6AlgAlt_eq_zero_of_odd_fix {w : E6Weyl} {s : Fin 6 → ℤ} (hfix : w • s = s) (hodd : e6WeylSign w = -1) : e6AlgAlt s = 0 := by
  have h := e6AlgAlt_smul w s; rw [hfix, hodd] at h
  refine AddMonoidAlgebra.ext (Finsupp.ext fun c => ?_)
  have hc := congrArg (fun p : E6Alg => p.coeff c) h
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, Units.val_neg, Units.val_one, neg_one_mul] at hc
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; omega

/-- **Exact Algebraic `E₆` Weyl Denominator Product Identity** in `ℤ[P(E₆)]`: `Δ = e^ρ ∏_{α ∈ Φ⁺} (1 - e^{-α})`. -/
theorem e6_algDenom_eq_prod : e6AlgDenom = e6AlgDenomProd := by
  have hskew_refl (i : Fin 6) : e6AlgAct (e6Refl i) e6AlgDenomProd = -e6AlgDenomProd := by
    obtain ⟨hself, hrho, hmem, hperm⟩ := e6Refl_posRoots i
    let r := e6Refl i; let α₀ := e6SimpleRoot i; let S := e6PosRoots.erase α₀
    have hmul_S : e6AlgDenomProd = (AddMonoidAlgebra.single e6Rho 1 * (1 - AddMonoidAlgebra.single (-α₀) 1)) *
        ∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) 1) := by rw [e6AlgDenomProd, ← Finset.mul_prod_erase e6PosRoots _ hmem, mul_assoc]
    have hhead : e6AlgAct r (AddMonoidAlgebra.single e6Rho 1 * (1 - AddMonoidAlgebra.single (-α₀) 1)) =
        -(AddMonoidAlgebra.single e6Rho 1 * (1 - AddMonoidAlgebra.single (-α₀) 1)) := by
      rw [map_mul, map_sub, e6AlgAct_single, map_one, e6AlgAct_single, hrho,
        show r • (-α₀) = α₀ from by rw [show r • (-α₀) = -(r • α₀) from Matrix.mulVec_neg _ _, hself, neg_neg],
        mul_sub, mul_one, mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        show e6Rho - α₀ + α₀ = e6Rho by abel, show e6Rho + -α₀ = e6Rho - α₀ by abel, mul_one, neg_sub]
    have htail : e6AlgAct r (∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) 1)) = ∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) 1) := by
      rw [map_prod]
      have hact (α : Fin 6 → ℤ) : e6AlgAct r (1 - AddMonoidAlgebra.single (-α) 1) = 1 - AddMonoidAlgebra.single (-(r • α)) 1 := by
        rw [map_sub, map_one, e6AlgAct_single, show r • (-α) = -(r • α) from Matrix.mulVec_neg _ _]
      simp_rw [hact]
      have hne_α₀ (α : Fin 6 → ℤ) (hα : α ∈ S) : r • α ≠ α₀ := fun heq => by
        have h1 := congrArg (r • ·) heq; rw [← mul_smul, e6Refl_mul_self', one_smul, hself] at h1
        have hpos1 := e6_posRoots_height_pos α (Finset.mem_of_mem_erase hα)
        have hpos2 := e6_posRoots_height_pos α₀ hmem
        rw [h1, e6Height_neg] at hpos1; dsimp [α₀] at hpos2; omega
      refine Finset.prod_bij (fun α _ => r • α) (fun α hα => Finset.mem_erase.mpr ⟨hne_α₀ α hα, hperm α (Finset.mem_of_mem_erase hα) (Finset.ne_of_mem_erase hα)⟩)
        (fun a _ b _ h => by simpa [← mul_smul, e6Refl_mul_self'] using congrArg (r • ·) h)
        (fun β hβ => ⟨r • β, Finset.mem_erase.mpr ⟨hne_α₀ β hβ, hperm β (Finset.mem_of_mem_erase hβ) (Finset.ne_of_mem_erase hβ)⟩,
          by rw [← mul_smul, e6Refl_mul_self', one_smul]⟩) (fun _ _ => rfl)
    rw [hmul_S, map_mul, hhead, htail, neg_mul]
  have hskew (w : E6Weyl) : e6AlgAct w e6AlgDenomProd = (e6WeylSign w : ℤ) • e6AlgDenomProd := by
    have hw : w ∈ Subgroup.closure (Set.range e6Refl) := by rw [e6Refl_closure_eq_top]; trivial
    refine Subgroup.closure_induction (p := fun w _ => e6AlgAct w e6AlgDenomProd = (e6WeylSign w : ℤ) • e6AlgDenomProd)
      (by rintro _ ⟨i, rfl⟩; rw [hskew_refl i, e6Refl_sign i]; simp) (by rw [e6AlgAct_one, map_one]; simp)
      (fun a b _ _ ha hb => by rw [e6AlgAct_mul_act, hb, e6AlgAct_smul, ha, smul_smul, map_mul, Units.val_mul, mul_comm])
      (fun a _ ha => by
        have hsq := e6_sign_sq a
        have h1 := congrArg (e6AlgAct a⁻¹) ha; rw [← e6AlgAct_mul_act, inv_mul_cancel, e6AlgAct_one, e6AlgAct_smul] at h1
        have h2 := congrArg ((e6WeylSign a : ℤ) • ·) h1.symm; rw [smul_smul, hsq, one_smul] at h2
        have hinv : (e6WeylSign a⁻¹ : ℤ) = (e6WeylSign a : ℤ) := by rw [map_inv]; rcases Int.units_eq_one_or (e6WeylSign a) with h | h <;> simp [h]
        rwa [hinv]) hw
  have hshift_single (a : Fin 6 → ℤ) (Q : E6Alg) (c : Fin 6 → ℤ) : (AddMonoidAlgebra.single a (1 : ℤ) * Q).coeff c = Q.coeff (c - a) := by
    simp [AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]
  have hprod_lead : e6AlgDenomProd.coeff e6Rho = 1 ∧ ∀ c, e6AlgDenomProd.coeff c ≠ 0 → c = e6Rho ∨ e6Height c < e6Height e6Rho := by
    have hprod_sub (S : Finset (Fin 6 → ℤ)) (hS : ∀ α ∈ S, 0 < e6Height α) :
        (∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) (1 : ℤ) : E6Alg)).coeff 0 = 1 ∧
        ∀ c, (∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) (1 : ℤ) : E6Alg)).coeff c ≠ 0 → c = 0 ∨ e6Height c < 0 := by
      induction S using Finset.induction_on with
      | empty => refine ⟨by simp [AddMonoidAlgebra.one_def], fun c hc => Or.inl (by by_contra hne; exact hc (by rw [Finset.prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]))⟩
      | insert α T hα ih =>
        obtain ⟨h0, hsupp⟩ := ih fun β hβ => hS β (Finset.mem_insert_of_mem hβ)
        set Q : E6Alg := ∏ β ∈ T, (1 - AddMonoidAlgebra.single (-β) (1 : ℤ))
        have hposα : 0 < e6Height α := hS α (Finset.mem_insert_self α T)
        rw [Finset.prod_insert hα, show (1 - AddMonoidAlgebra.single (-α) (1 : ℤ)) * Q = Q - AddMonoidAlgebra.single (-α) 1 * Q by rw [sub_mul, one_mul]]
        have hsub_c (c : Fin 6 → ℤ) : (Q - AddMonoidAlgebra.single (-α) (1 : ℤ) * Q).coeff c = Q.coeff c - Q.coeff (c + α) := by
          rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hshift_single, sub_neg_eq_add]
        refine ⟨?_, fun c hc => ?_⟩
        · rw [hsub_c, h0, zero_add]
          have hα0 : Q.coeff α = 0 := by by_contra hne; exact (hsupp α hne).elim (fun h => by rw [h, e6Height_zero] at hposα; omega) (fun _ => by omega)
          omega
        · rw [hsub_c] at hc
          by_cases h1 : Q.coeff c ≠ 0
          · exact hsupp c h1
          · rcases hsupp (c + α) (fun hz => hc (by rw [not_ne_iff.mp h1, hz, sub_self])) with heq | hlt
            · right; have hht := congrArg e6Height heq; rw [e6Height_add, e6Height_zero] at hht; omega
            · right; rw [e6Height_add] at hlt; omega
    obtain ⟨h0, hsupp⟩ := hprod_sub e6PosRoots e6_posRoots_height_pos
    refine ⟨by rw [e6AlgDenomProd, hshift_single, sub_self, h0], fun c hc => ?_⟩
    rw [e6AlgDenomProd, hshift_single] at hc
    rcases hsupp (c - e6Rho) hc with heq | hlt
    · exact Or.inl (sub_eq_zero.mp heq)
    · right; rw [sub_eq_add_neg, e6Height_add, e6Height_neg] at hlt; omega
  have hrho_st : e6CompactWeylData.IsStrictDom e6Rho := by simpa [e6DomWeight_zero] using e6_rho_add_domWeight_strictDom 0
  have hval (c : Fin 6 → ℤ) : e6AlgDenomProd.coeff c = e6AlgDenom.coeff c := by
    obtain ⟨w, hw_dom⟩ := e6_exists_dom_in_orbit c
    have hinv : (e6WeylSign w⁻¹ : ℤ) = (e6WeylSign w : ℤ) := by rw [map_inv]; rcases Int.units_eq_one_or (e6WeylSign w) with h | h <;> simp [h]
    have hact_c (p : E6Alg) (hp : e6AlgAct w⁻¹ p = (e6WeylSign w⁻¹ : ℤ) • p) : p.coeff c = (e6WeylSign w : ℤ) * p.coeff (w • c) := by
      have h1 := congrArg (fun q : E6Alg => q.coeff c) hp
      rw [e6AlgAct_coeff, inv_inv, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, hinv] at h1
      have hsq := e6_sign_sq w; linear_combination -(p.coeff c) * hsq + (e6WeylSign w : ℤ) * h1.symm
    rw [hact_c e6AlgDenomProd (hskew w⁻¹), hact_c e6AlgDenom (e6AlgAct_algAlt w⁻¹ e6Rho)]
    apply congrArg ((e6WeylSign w : ℤ) * ·)
    by_cases hst : e6CompactWeylData.IsStrictDom (w • c)
    · obtain ⟨lam, hlam⟩ := (e6_strictDom_iff_exists_domWeight _).mp hst
      have hht_ge : e6Height e6Rho ≤ e6Height (w • c) := by rw [hlam, e6Height_add]; linarith [e6Height_domWeight_nonneg lam]
      by_cases hrho : w • c = e6Rho
      · rw [hrho, hprod_lead.1, e6AlgDenom, e6AlgAlt_coeff]
        rw [Finset.sum_eq_single (1 : E6Weyl) (fun u _ hu => by
          have hne : u • e6Rho ≠ e6Rho := fun h => hu (e6_chamber_disjoint e6Rho e6Rho hrho_st hrho_st u h).2
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm, mul_zero])
          (fun hn => (hn (mem_e6WeylSet 1)).elim),
          one_smul, map_one, Units.val_one, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · have hL : e6AlgDenomProd.coeff (w • c) = 0 := by by_contra hne; rcases hprod_lead.2 _ hne with he | hlt; exact hrho he; omega
        have hR : e6AlgDenom.coeff (w • c) = 0 := by
          rw [e6AlgDenom, e6AlgAlt_coeff]
          exact Finset.sum_eq_zero fun u _ => by
            have hne : u • e6Rho ≠ w • c := fun h => hrho (e6_chamber_disjoint e6Rho (w • c) hrho_st hst u h).1.symm
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm, mul_zero]
        rw [hL, hR]
    · obtain ⟨i, hi⟩ : ∃ i : Fin 6, (w • c) i = 0 := by
        by_contra hall; push Not at hall
        exact hst fun i => by simpa [e6CompactWeylData, e6SimpleCoroots] using lt_of_le_of_ne (hw_dom i) (Ne.symm (hall i))
      have hfix : e6Refl i • (w • c) = w • c := by rw [e6Refl_mulVec, hi, zero_smul, sub_zero]
      have hinvr : (e6Refl i)⁻¹ = e6Refl i := inv_eq_of_mul_eq_one_left (e6Refl_mul_self' i)
      have hzero (p : E6Alg) (hp : e6AlgAct (e6Refl i) p = (e6WeylSign (e6Refl i) : ℤ) • p) : p.coeff (w • c) = 0 := by
        have h1 := congrArg (fun q : E6Alg => q.coeff (w • c)) hp
        rw [e6AlgAct_coeff, hinvr, hfix, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, e6Refl_sign i] at h1
        change p.coeff (w • c) = (-1 : ℤ) * p.coeff (w • c) at h1; omega
      rw [hzero e6AlgDenomProd (hskew (e6Refl i)), hzero e6AlgDenom (e6AlgAct_algAlt (e6Refl i) e6Rho)]
  exact (AddMonoidAlgebra.ext (Finsupp.ext hval)).symm

/-- **Exact `E₆` Weyl Denominator Product, Symmetric Exponential, and Trigonometric Formulas** on `T⁶`. -/
theorem e6_weylDenom_eq_prod (θ : Fin 6 → ℝ) : e6WeylDenom θ = e6WeylDenomProd θ := by
  calc e6WeylDenom θ = e6AlgEval θ e6AlgDenom := (e6AlgEval_algAlt e6Rho θ).symm
    _ = e6AlgEval θ e6AlgDenomProd := congrArg (e6AlgEval θ) e6_algDenom_eq_prod
    _ = e6WeylDenomProd θ := by
      rw [e6AlgDenomProd, map_mul, e6AlgEval_single, map_prod, e6WeylDenomProd]; simp only [Int.cast_one, one_mul]; congr 1
      exact Finset.prod_congr rfl fun α _ => by rw [map_sub, map_one, e6AlgEval_single]; simp

theorem e6_weylDenom_eq_exp_prod (θ : Fin 6 → ℝ) :
    e6WeylDenom θ = ∏ α ∈ e6PosRoots,
      (Complex.exp ((((∑ i : Fin 6, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((((∑ i : Fin 6, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I))) := by
  rw [e6_weylDenom_eq_prod, e6WeylDenomProd]
  have htc (c : Fin 6 → ℤ) (φ : Fin 6 → ℝ) : torusChar 6 c φ = Complex.exp ((((∑ i : Fin 6, (c i : ℝ) * φ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_six, Fin.sum_univ_six, ← Complex.exp_add]; congr 1; push_cast; ring
  have hrho : torusChar 6 e6Rho θ = ∏ α ∈ e6PosRoots, Complex.exp ((((∑ i : Fin 6, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [htc, ← Complex.exp_sum]; congr 1
    have hsum : ∑ α ∈ e6PosRoots, (∑ i : Fin 6, (α i : ℝ) * θ i) = 2 * ∑ i : Fin 6, (e6Rho i : ℝ) * θ i := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]; have hi := congrFun e6_char_dims_and_weylDims.2.2 i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hir : (∑ α ∈ e6PosRoots, (α i : ℝ)) = 2 * (e6Rho i : ℝ) := by exact_mod_cast hi
      rw [hir]; ring
    simp only [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, hsum]; push_cast; ring
  rw [hrho, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  set x : ℝ := (∑ i : Fin 6, (α i : ℝ) * θ i) / 2
  have hneg : torusChar 6 (-α) θ = Complex.exp (-(2 * (x : ℂ) * Complex.I)) := by
    rw [htc]; congr 1; simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, x]; push_cast; ring
  rw [hneg, mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring

theorem e6_weylDenom_eq_trig (θ : Fin 6 → ℝ) :
    e6WeylDenom θ = (2 ^ 36 : ℂ) * ∏ α ∈ e6PosRoots, (Real.sin ((∑ i : Fin 6, (α i : ℝ) * θ i) / 2) : ℂ) := by
  rw [e6_weylDenom_eq_exp_prod]
  have hfac (α : Fin 6 → ℤ) :
      Complex.exp ((((∑ i : Fin 6, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((((∑ i : Fin 6, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I)) =
      (2 * Complex.I) * (Real.sin ((∑ i : Fin 6, (α i : ℝ) * θ i) / 2) : ℂ) := by
    set x : ℝ := (∑ i : Fin 6, (α i : ℝ) * θ i) / 2
    rw [Complex.ofReal_sin, Complex.sin, show -(x : ℂ) * Complex.I = -((x : ℂ) * Complex.I) by ring]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [Complex.I_ne_zero]
    linear_combination -(Complex.exp (-((x : ℂ) * Complex.I)) - Complex.exp ((x : ℂ) * Complex.I)) * hI
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, e6_root_and_weight_cards.2.1]
  rw [show (Complex.I : ℂ) ^ 36 = 1 by rw [show (36 : ℕ) = 4 * 9 by rfl, pow_mul, Complex.I_pow_four, one_pow], mul_one]

theorem e6WeylDenom_norm_sq_pos_of_regular {θ : Fin 6 → ℝ}
    (hreg : ∀ α ∈ e6PosRoots, Real.sin ((∑ i : Fin 6, (α i : ℝ) * θ i) / 2) ≠ 0) : 0 < ‖e6WeylDenom θ‖ ^ 2 := by
  have hne : e6WeylDenom θ ≠ 0 := by
    rw [e6_weylDenom_eq_trig]; exact mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun α hα => Complex.ofReal_ne_zero.mpr (hreg α hα))
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- **Dense Cancellation on `T⁶`:** continuous functions agreeing after multiplying by `e6WeylDenom` are equal everywhere. -/
theorem eq_of_e6WeylDenom_mul_eq {f g : (Fin 6 → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ : Fin 6 → ℝ, e6WeylDenom θ * f θ = e6WeylDenom θ * g θ) (θ : Fin 6 → ℝ) : f θ = g θ := by
  let v : Fin 6 → ℝ := fun i => ((e6Gram *ᵥ e6Rho) i : ℝ)
  have hv_pos (α : Fin 6 → ℤ) (hα : α ∈ e6PosRoots) : 0 < (∑ i : Fin 6, (α i : ℝ) * v i) / 2 := by
    have hdot : ∑ i : Fin 6, (α i : ℝ) * v i = (e6Height α : ℝ) := by dsimp [v]; exact_mod_cast (rfl : α ⬝ᵥ (e6Gram *ᵥ e6Rho) = e6Height α)
    rw [hdot]; exact div_pos (Int.cast_pos.mpr (e6_posRoots_height_pos α hα)) two_pos
  have hpos (a c : ℝ) (hc : 0 < c) : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → Real.sin (a + c * t) ≠ 0 := by
    let k : ℤ := Int.floor (a / Real.pi)
    have hlo : (k : ℝ) * Real.pi ≤ a := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
    have hhi : a < ((k : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
    refine ⟨(((k : ℝ) + 1) * Real.pi - a) / c, div_pos (by linarith) hc, fun t ht0 htd h0 => ?_⟩
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
    have hk1 : k < m := by exact_mod_cast lt_of_mul_lt_mul_right (by nlinarith : (k : ℝ) * Real.pi < (m : ℝ) * Real.pi) Real.pi_pos.le
    have hk2 : m < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (by have := (lt_div_iff₀ hc).mp htd; linarith : (m : ℝ) * Real.pi < ((k : ℝ) + 1) * Real.pi) Real.pi_pos.le
    omega
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ e6PosRoots, ∀ t : ℝ, 0 < t → t < δ →
      Real.sin ((∑ i : Fin 6, (α i : ℝ) * (θ i + t * v i)) / 2) ≠ 0 := by
    have hall : ∀ α : e6PosRoots, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
        Real.sin ((∑ i : Fin 6, (α.1 i : ℝ) * (θ i + t * v i)) / 2) ≠ 0 := fun ⟨α, hα⟩ => by
      obtain ⟨δ, hδ, hs⟩ := hpos ((∑ i : Fin 6, (α i : ℝ) * θ i) / 2) ((∑ i : Fin 6, (α i : ℝ) * v i) / 2) (hv_pos α hα)
      exact ⟨δ, hδ, fun t ht0 htd => by
        rw [show (∑ i : Fin 6, (α i : ℝ) * (θ i + t * v i)) / 2 = (∑ i : Fin 6, (α i : ℝ) * θ i) / 2 + ((∑ i : Fin 6, (α i : ℝ) * v i) / 2) * t by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; ring]; exact hs t ht0 htd⟩
    choose δf hδf_pos hδf_sin using hall
    obtain ⟨αm, _, hmin⟩ := Finset.exists_min_image Finset.univ δf ⟨⟨e6SimpleRoot 0, (e6Refl_posRoots 0).2.2.1⟩, Finset.mem_univ _⟩
    exact ⟨δf αm, hδf_pos αm, fun α hα t ht0 htd => hδf_sin ⟨α, hα⟩ t ht0 (lt_of_lt_of_le htd (hmin ⟨α, hα⟩ (Finset.mem_univ _)))⟩
  obtain ⟨δ, hδ, hsin⟩ := hδ_ex
  let u : ℕ → (Fin 6 → ℝ) := fun n i => θ i + (δ / ((n : ℝ) + 2)) * v i
  have heq (n : ℕ) : f (u n) = g (u n) := by
    refine mul_left_cancel₀ ?_ (h (u n))
    rw [e6_weylDenom_eq_trig]; exact mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun α hα => Complex.ofReal_ne_zero.mpr
      (hsin α hα _ (div_pos hδ (by positivity)) ((div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by nlinarith))))
  have htend : Filter.Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu : Filter.Tendsto u Filter.atTop (nhds θ) := tendsto_pi_nhds.mpr fun i => by simpa [u] using tendsto_const_nhds.add (htend.mul tendsto_const_nhds)
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp hu) ((hg.continuousAt.tendsto.comp hu).congr fun n => (heq n).symm)

end
end EverythingIsALie.Lie.CompactE6Chars
