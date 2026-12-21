/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E8.WeylRealization

/-!
# Concrete `Spin(16)/ℤ₂` (`248 = 120 ⊕ 128`) & `(E₆ × SU(3))/ℤ₃` (`248 = 86 ⊕ 162`) Centralizer Branchings Inside `CompactE8`

Builds on `CompactE8WeylRealization` to construct two maximal-rank centralizer subgroups inside
the concrete compact exceptional Lie group `CompactE8 = Aut(e₈^{comp}) ⊂ O(248)`:
1. **`Spin(16)/ℤ₂` Involution `e8SO16Inv`** (`g² = 1`, `g ≠ 1`, `tr = -8`): exact `248 = 120 ⊕ 128`
   eigenspace decomposition into the `120`-dimensional `so(16)` subalgebra and the `128`-dimensional
   chiral spinor space, preserved by `e8SO16Centralizer` (global form `Spin(16)/ℤ₂`), with
   `e8Exp x t ∈ e8SO16Centralizer` for every `x` in the `120`D `+1` eigenspace.
2. **`(E₆ × SU(3))/ℤ₃` Order-3 Element `e8E6SU3Ord3`** (`g³ = 1`, `g ≠ 1`, `tr = 5`): exact `248 = 86 ⊕ 162`
   decomposition into the `86`-dimensional `e₆ ⊕ su(3)` fixed subalgebra (`78 + 8`) and the
   `162`-dimensional complementary rotation space (`2 · 81`, corresponding to `(27, 3) ⊕ (27̄, 3̄)`),
   preserved by `e8E6SU3Centralizer` (global form `(E₆ × SU(3))/ℤ₃`), with
   `e8Exp x t ∈ e8E6SU3Centralizer` for every `x` in the `86`D fixed subspace.
3. Master theorem `compact_e8_weyl_and_subgroups_master` combining all `W(E₈)` realization,
   class-function invariance, and centralizer branching results.
-/

namespace EverythingIsALie.CompactLie.E8Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.Lie.E8AdjointRepBridge
open EverythingIsALie.Lie.SOEvenSpinorRepBridge
noncomputable section

private lemma finrank_e8CoordSubspace (P0 : Prop) [Decidable P0] (PR : E8PosRoot → Prop) [DecidablePred PR]
    (S : Submodule ℝ Vec248R)
    (hS : ∀ x : Vec248R, x ∈ S ↔ (¬P0 → e8CartanPart x = 0) ∧
      ∀ r : E8PosRoot, ¬PR r → e8UPart x r = 0 ∧ e8VPart x r = 0) :
    Module.finrank ℝ S = (if P0 then 8 else 0) + 2 * Fintype.card {r : E8PosRoot // PR r} := by
  let P : Fin 248 → Prop := fun idx => match e8IdxEquiv248.symm idx with
    | Sum.inl _ => P0 | Sum.inr (Sum.inl r) => PR r | Sum.inr (Sum.inr r) => PR r
  let _ : DecidablePred P := fun idx => by
    dsimp only [P]; cases e8IdxEquiv248.symm idx with | inl _ => infer_instance | inr p => cases p <;> infer_instance
  have hP (x : Vec248R) : x ∈ S ↔ ∀ i : Fin 248, ¬P i → x i = 0 := by
    rw [hS]
    constructor
    · rintro ⟨hc, hr⟩ i hni
      cases h : e8IdxEquiv248.symm i with
      | inl k =>
        have hi : i = e8IdxEquiv248 (Sum.inl k) := by rw [← h, Equiv.apply_symm_apply]
        have hnp : ¬P0 := by simpa [P, h] using hni
        simpa [e8CartanPart, hi] using congrFun (hc hnp) k
      | inr p =>
        have hi : i = e8IdxEquiv248 (Sum.inr p) := by rw [← h, Equiv.apply_symm_apply]
        cases p with
        | inl r => simpa [e8UPart, hi] using (hr r (by simpa [P, h] using hni)).1
        | inr r => simpa [e8VPart, hi] using (hr r (by simpa [P, h] using hni)).2
    · intro hx
      refine ⟨fun hnp => funext fun k => hx _ (by simp [P, hnp]), fun r hnr =>
        ⟨hx _ (by simp [P, hnr]), hx _ (by simp [P, hnr])⟩⟩
  let eLin : S ≃ₗ[ℝ] ({i : Fin 248 // P i} → ℝ) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun f => ⟨fun i => if h : P i then f ⟨i, h⟩ else 0, (hP _).mpr fun i hi => by simp [hi]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext <| funext fun i => by dsimp only; split_ifs with h; rfl; exact ((hP x.1).mp x.2 i h).symm
      right_inv := fun f => funext fun ⟨i, hi⟩ => by simp [hi] }
  rw [eLin.finrank_eq, Module.finrank_fintype_fun_eq_card]
  let Q : Fin 8 ⊕ (E8PosRoot ⊕ E8PosRoot) → Prop
    | Sum.inl _ => P0 | Sum.inr (Sum.inl r) => PR r | Sum.inr (Sum.inr r) => PR r
  let e1 : {i : Fin 248 // P i} ≃ {y // Q y} := Equiv.subtypeEquiv e8IdxEquiv248.symm fun _ => Iff.rfl
  let e2 : {y // Q y} ≃ ({_k : Fin 8 // P0} ⊕ ({r : E8PosRoot // PR r} ⊕ {r : E8PosRoot // PR r})) :=
    { toFun := fun ⟨y, hy⟩ => match y, hy with
        | Sum.inl k, h => Sum.inl ⟨k, h⟩
        | Sum.inr (Sum.inl r), h => Sum.inr (Sum.inl ⟨r, h⟩)
        | Sum.inr (Sum.inr r), h => Sum.inr (Sum.inr ⟨r, h⟩)
      invFun := Sum.elim (fun k => ⟨Sum.inl k.1, k.2⟩)
        (Sum.elim (fun r => ⟨Sum.inr (Sum.inl r.1), r.2⟩) (fun r => ⟨Sum.inr (Sum.inr r.1), r.2⟩))
      left_inv := fun ⟨y, _⟩ => by rcases y with k | (r | r) <;> rfl
      right_inv := fun y => by rcases y with k | (r | r) <;> rfl }
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_sum, Fintype.card_sum, two_mul]
  congr 1; by_cases h0 : P0 <;> simp [h0]

/-! ### 1. Concrete `Spin(16)/ℤ₂` Centralizer Subgroup Inside `CompactE8` (`248 = 120 ⊕ 128`, `tr = -8`) -/

def e8SO16Phi : Fin 8 → ℝ := Pi.single 0 (2 * Real.pi)
/-- Concrete order-2 element in `T⁸ ⊂ CompactE8` whose centralizer has Lie algebra `so(16)` (global form `Spin(16)/ℤ₂`, `120 ⊕ 128`). -/
def e8SO16Inv : CompactE8 := e8TorusRaw e8SO16Phi

def e8SO16Sign (idx : Fin 248) : ℝ :=
  match e8IdxEquiv248.symm idx with
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl r) => if r.1.1 0 % 2 = 0 then 1 else -1
  | Sum.inr (Sum.inr r) => if r.1.1 0 % 2 = 0 then 1 else -1

private lemma e8SO16_dot_trig (r : E8PosRoot) :
    Real.cos (dotProduct (halfVec ℝ r.1.1) e8SO16Phi) = (if r.1.1 0 % 2 = 0 then 1 else -1) ∧
    Real.sin (dotProduct (halfVec ℝ r.1.1) e8SO16Phi) = 0 := by
  have hd : dotProduct (halfVec ℝ r.1.1) e8SO16Phi = (r.1.1 0 : ℝ) * Real.pi := by
    simp only [e8SO16Phi, dotProduct_single, halfVec]; ring
  rw [hd]
  have hb := isE8Vec_bounds r.1.2.1 0
  rcases (by omega : r.1.1 0 = -2 ∨ r.1.1 0 = -1 ∨ r.1.1 0 = 0 ∨ r.1.1 0 = 1 ∨ r.1.1 0 = 2) with h | h | h | h | h <;>
    simp [h, neg_mul, Real.cos_neg, Real.sin_neg, Real.cos_two_pi, Real.sin_two_pi, Real.cos_pi, Real.sin_pi]

theorem e8SO16Inv_val : e8SO16Inv.1.1 = Matrix.diagonal e8SO16Sign := by
  apply Matrix.ext_of_mulVec_single; intro j
  change e8TorusRawMat e8SO16Phi *ᵥ Pi.single j 1 = Matrix.diagonal e8SO16Sign *ᵥ Pi.single j 1
  rw [e8TorusRawMat_mulVec]
  apply e8Vec_ext <;> funext i
  · rw [e8TorusAct, e8CartanPart_mk]; simp [e8CartanPart, Matrix.mulVec_diagonal, e8SO16Sign]
  · obtain ⟨hc, hs⟩ := e8SO16_dot_trig i
    rw [e8TorusAct, e8UPart_mk, hc, hs]; simp [e8UPart, Matrix.mulVec_diagonal, e8SO16Sign]
  · obtain ⟨hc, hs⟩ := e8SO16_dot_trig i
    rw [e8TorusAct, e8VPart_mk, hc, hs]; simp [e8VPart, Matrix.mulVec_diagonal, e8SO16Sign]

theorem e8SO16Inv_sq : e8SO16Inv ^ 2 = 1 := by
  rw [sq]; apply Subtype.ext; apply Subtype.ext
  change e8SO16Inv.1.1 * e8SO16Inv.1.1 = 1
  rw [e8SO16Inv_val, Matrix.diagonal_mul_diagonal]
  ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs
  · simp only [e8SO16Sign]; cases e8IdxEquiv248.symm i with
    | inl _ => norm_num | inr p => cases p <;> dsimp only <;> split_ifs <;> norm_num
  · rfl

private lemma card_e8PosRoot_even : Fintype.card {r : E8PosRoot // r.1.1 0 % 2 = 0} = 56 := by
  have heq : ∀ r : E8PosRoot, (r.1.1 0 % 2 = 0) ↔ (e8PosSplitEquiv r).isLeft = true := fun r => by
    cases h : e8PosSplitEquiv r with
    | inl x =>
      have hr : r = e8PosSplitEquiv.symm (Sum.inl x) := (e8PosSplitEquiv.symm_apply_eq.mpr h.symm).symm
      have hv : r.1.1 = d8Vec (x.1, x.2, true) := congrArg (fun u : E8PosRoot => u.1.1) hr
      simp [hv, (d8Vec_isE8Vec (x.1, x.2, true)).2]
    | inr t =>
      have hr : r = e8PosSplitEquiv.symm (Sum.inr t) := (e8PosSplitEquiv.symm_apply_eq.mpr h.symm).symm
      have hv : r.1.1 = spinorVec (Fin.snoc t.1 true) := congrArg (fun u : E8PosRoot => u.1.1) hr
      have hne : spinorVec (Fin.snoc t.1 true) 0 % 2 ≠ 0 := by unfold spinorVec; cases (Fin.snoc t.1 true : FockState 8) 0 <;> decide
      simp [hv, hne]
  let e1 : {r : E8PosRoot // r.1.1 0 % 2 = 0} ≃ {y : (D8Pair × Bool) ⊕ NegChiralState 7 // y.isLeft = true} :=
    Equiv.subtypeEquiv e8PosSplitEquiv heq
  let e2 : {y : (D8Pair × Bool) ⊕ NegChiralState 7 // y.isLeft = true} ≃ D8Pair × Bool :=
    { toFun := fun ⟨y, hy⟩ => match y, hy with | Sum.inl x, _ => x | Sum.inr _, h => absurd h (by simp)
      invFun := fun x => ⟨Sum.inl x, rfl⟩
      left_inv := fun ⟨y, hy⟩ => by cases y with | inl _ => rfl | inr _ => exact absurd hy (by simp)
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_prod, (by decide : Fintype.card D8Pair = 28), Fintype.card_bool]

private lemma card_e8PosRoot_odd : Fintype.card {r : E8PosRoot // r.1.1 0 % 2 ≠ 0} = 64 := by
  have htot := Fintype.card_subtype_compl (fun r : E8PosRoot => r.1.1 0 % 2 = 0)
  rw [card_e8PosRoot, card_e8PosRoot_even] at htot; omega

theorem e8SO16Inv_trace : e8SO16Inv.1.1.trace = -8 := by
  rw [e8SO16Inv_val, Matrix.trace_diagonal, ← Equiv.sum_comp e8IdxEquiv248]
  simp only [Fintype.sum_sum_type, e8SO16Sign, Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum : (∑ r : E8PosRoot, if r.1.1 0 % 2 = 0 then (1 : ℝ) else -1) = -8 := by
    rw [show (∑ r : E8PosRoot, if r.1.1 0 % 2 = 0 then (1 : ℝ) else -1) =
        ((Finset.univ.filter fun r : E8PosRoot => r.1.1 0 % 2 = 0).card : ℝ) -
        ((Finset.univ.filter fun r : E8PosRoot => r.1.1 0 % 2 ≠ 0).card : ℝ) by
      rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_; by_cases h0 : r.1.1 0 % 2 = 0 <;> simp [h0]]
    rw [show (Finset.univ.filter fun r : E8PosRoot => r.1.1 0 % 2 = 0).card = 56 by rw [← Fintype.card_subtype]; exact card_e8PosRoot_even,
      show (Finset.univ.filter fun r : E8PosRoot => r.1.1 0 % 2 ≠ 0).card = 64 by rw [← Fintype.card_subtype]; exact card_e8PosRoot_odd]
    norm_num
  rw [hsum]; norm_num

theorem e8SO16Inv_ne_one : e8SO16Inv ≠ 1 := fun h => by
  have ht := congrArg (fun g : CompactE8 => g.1.1.trace) h
  rw [e8SO16Inv_trace] at ht; simp [Matrix.trace_one] at ht; norm_num at ht

/-- Exact `+1` (`so(16)`, `dim = 120`) and `-1` (`Spin(16)` chiral `128`, `dim = 128`) eigenspaces of `e8SO16Inv`. -/
def e8SO16PlusSubspace : Submodule ℝ Vec248R := LinearMap.ker (Matrix.toLin' (e8SO16Inv.1.1 - 1))
def e8SO16MinusSubspace : Submodule ℝ Vec248R := LinearMap.ker (Matrix.toLin' (e8SO16Inv.1.1 + 1))

lemma mem_e8SO16PlusSubspace_iff (x : Vec248R) : x ∈ e8SO16PlusSubspace ↔ e8SO16Inv.1.1 *ᵥ x = x := by
  simp only [e8SO16PlusSubspace, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

lemma mem_e8SO16MinusSubspace_iff (x : Vec248R) : x ∈ e8SO16MinusSubspace ↔ e8SO16Inv.1.1 *ᵥ x = -x := by
  simp only [e8SO16MinusSubspace, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec, add_eq_zero_iff_eq_neg]

theorem finrank_e8SO16PlusSubspace : Module.finrank ℝ e8SO16PlusSubspace = 120 := by
  rw [finrank_e8CoordSubspace True (fun r => r.1.1 0 % 2 = 0) e8SO16PlusSubspace, if_pos trivial, card_e8PosRoot_even]
  intro x; rw [mem_e8SO16PlusSubspace_iff, e8SO16Inv_val]
  constructor
  · intro hx; refine ⟨fun h => absurd trivial h, fun r hr => ?_⟩
    have hu := congrFun hx (e8IdxEquiv248 (Sum.inr (Sum.inl r)))
    have hv := congrFun hx (e8IdxEquiv248 (Sum.inr (Sum.inr r)))
    simp only [Matrix.mulVec_diagonal, e8SO16Sign, Equiv.symm_apply_apply, if_neg hr] at hu hv
    exact ⟨by simp only [e8UPart]; linarith, by simp only [e8VPart]; linarith⟩
  · rintro ⟨_, hr⟩; apply e8Vec_ext <;> funext i
    · simp [e8CartanPart, Matrix.mulVec_diagonal, e8SO16Sign]
    · simp only [e8UPart, Matrix.mulVec_diagonal, e8SO16Sign, Equiv.symm_apply_apply]
      by_cases h0 : i.1.1 0 % 2 = 0; · simp [h0]
      · simp [h0, show x (e8IdxEquiv248 (Sum.inr (Sum.inl i))) = 0 from (hr i h0).1]
    · simp only [e8VPart, Matrix.mulVec_diagonal, e8SO16Sign, Equiv.symm_apply_apply]
      by_cases h0 : i.1.1 0 % 2 = 0; · simp [h0]
      · simp [h0, show x (e8IdxEquiv248 (Sum.inr (Sum.inr i))) = 0 from (hr i h0).2]

theorem finrank_e8SO16MinusSubspace : Module.finrank ℝ e8SO16MinusSubspace = 128 := by
  rw [finrank_e8CoordSubspace False (fun r => r.1.1 0 % 2 ≠ 0) e8SO16MinusSubspace, if_neg id, card_e8PosRoot_odd]
  intro x; rw [mem_e8SO16MinusSubspace_iff, e8SO16Inv_val]
  constructor
  · intro hx; refine ⟨fun _ => funext fun k => ?_, fun r hr => ?_⟩
    · have hk := congrFun hx (e8IdxEquiv248 (Sum.inl k))
      simp only [Matrix.mulVec_diagonal, e8SO16Sign, Equiv.symm_apply_apply, one_mul, Pi.neg_apply] at hk
      simp only [e8CartanPart, Pi.zero_apply]; linarith
    · have h0 : r.1.1 0 % 2 = 0 := not_not.mp hr
      have hu := congrFun hx (e8IdxEquiv248 (Sum.inr (Sum.inl r)))
      have hv := congrFun hx (e8IdxEquiv248 (Sum.inr (Sum.inr r)))
      simp only [Matrix.mulVec_diagonal, e8SO16Sign, Equiv.symm_apply_apply, if_pos h0, one_mul, Pi.neg_apply] at hu hv
      exact ⟨by simp only [e8UPart]; linarith, by simp only [e8VPart]; linarith⟩
  · rintro ⟨hc, hr⟩; apply e8Vec_ext <;> funext i
    · have hi : x (e8IdxEquiv248 (Sum.inl i)) = 0 := congrFun (hc id) i
      simp [e8CartanPart, Matrix.mulVec_diagonal, e8SO16Sign, hi]
    · simp only [e8UPart, Matrix.mulVec_diagonal, e8SO16Sign, Equiv.symm_apply_apply, Pi.neg_apply]
      by_cases h0 : i.1.1 0 % 2 = 0
      · simp [h0, show x (e8IdxEquiv248 (Sum.inr (Sum.inl i))) = 0 from (hr i (not_not.mpr h0)).1]
      · simp [h0]
    · simp only [e8VPart, Matrix.mulVec_diagonal, e8SO16Sign, Equiv.symm_apply_apply, Pi.neg_apply]
      by_cases h0 : i.1.1 0 % 2 = 0
      · simp [h0, show x (e8IdxEquiv248 (Sum.inr (Sum.inr i))) = 0 from (hr i (not_not.mpr h0)).2]
      · simp [h0]

theorem isCompl_e8SO16Subspaces : IsCompl e8SO16PlusSubspace e8SO16MinusSubspace := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨eq_bot_iff.mpr fun x ⟨h1, h2⟩ => ?_, eq_top_iff.mpr fun x _ => ?_⟩
  · simp only [SetLike.mem_coe, mem_e8SO16PlusSubspace_iff] at h1
    simp only [SetLike.mem_coe, mem_e8SO16MinusSubspace_iff] at h2
    rw [Submodule.mem_bot]; ext i; have := congrFun (h1.symm.trans h2) i; simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢; linarith
  · have hsq : e8SO16Inv.1.1 *ᵥ (e8SO16Inv.1.1 *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec]; have h := congrArg (fun g : CompactE8 => g.1.1 *ᵥ x) e8SO16Inv_sq
      simpa [sq, Matrix.one_mulVec] using h
    have hx : x = ((1 / 2 : ℝ) • (x + e8SO16Inv.1.1 *ᵥ x)) + ((1 / 2 : ℝ) • (x - e8SO16Inv.1.1 *ᵥ x)) := by
      ext i; simp; ring
    rw [hx]; refine Submodule.add_mem_sup ?_ ?_
    · rw [mem_e8SO16PlusSubspace_iff, Matrix.mulVec_smul, Matrix.mulVec_add, hsq, add_comm]
    · rw [mem_e8SO16MinusSubspace_iff, Matrix.mulVec_smul, Matrix.mulVec_sub, hsq]; ext i; simp; ring

theorem e8SO16PlusSubspace_bracket_mem {x y : Vec248R}
    (hx : x ∈ e8SO16PlusSubspace) (hy : y ∈ e8SO16PlusSubspace) :
    e8Bracket x y ∈ e8SO16PlusSubspace := by
  rw [mem_e8SO16PlusSubspace_iff] at hx hy ⊢; rw [← e8SO16Inv.2, hx, hy]

/-- Concrete centralizer subgroup `C_{CompactE8}(e8SO16Inv)` (Lie algebra `so(16)`, global form `Spin(16)/ℤ₂`, `120 ⊕ 128`). -/
def e8SO16Centralizer : Subgroup CompactE8 where
  carrier := { g | g * e8SO16Inv = e8SO16Inv * g }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by change a * b * e8SO16Inv = e8SO16Inv * (a * b); rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' {a} ha := by
    change a⁻¹ * e8SO16Inv = e8SO16Inv * a⁻¹
    have := congrArg (fun x => a⁻¹ * x * a⁻¹) ha.symm; simpa [mul_assoc] using this

theorem e8SO16Centralizer_preserves_subspaces {g : CompactE8} (hg : g ∈ e8SO16Centralizer) :
    (∀ x ∈ e8SO16PlusSubspace, g.1.1 *ᵥ x ∈ e8SO16PlusSubspace) ∧
    (∀ x ∈ e8SO16MinusSubspace, g.1.1 *ᵥ x ∈ e8SO16MinusSubspace) := by
  have hcomm (x : Vec248R) : e8SO16Inv.1.1 *ᵥ (g.1.1 *ᵥ x) = g.1.1 *ᵥ (e8SO16Inv.1.1 *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (fun u : CompactE8 => u.1.1 *ᵥ x) hg.symm
  exact ⟨fun x hx => by rw [mem_e8SO16PlusSubspace_iff] at hx ⊢; rw [hcomm, hx],
    fun x hx => by rw [mem_e8SO16MinusSubspace_iff] at hx ⊢; rw [hcomm, hx, Matrix.mulVec_neg]⟩

theorem e8Exp_mem_e8SO16Centralizer {x : Vec248R} (hx : x ∈ e8SO16PlusSubspace) (t : ℝ) :
    e8Exp x t ∈ e8SO16Centralizer := by
  change e8Exp x t * e8SO16Inv = e8SO16Inv * e8Exp x t
  have hc := e8Exp_conj e8SO16Inv x t
  rw [(mem_e8SO16PlusSubspace_iff x).mp hx] at hc
  have := congrArg (· * e8SO16Inv) hc; simpa [mul_assoc] using this.symm

/-! ### 2. Concrete `(E₆ × SU(3))/ℤ₃` Centralizer Subgroup Inside `CompactE8` (`248 = 86 ⊕ 162`, `tr = 5`) -/

def e8E6SU3Phi : Fin 8 → ℝ :=
  ![0, 0, 0, 0, 0, 2 * Real.pi / 3, -(4 * Real.pi / 3), -(2 * Real.pi / 3)]

/-- Concrete order-3 element in `T⁸ ⊂ CompactE8` whose centralizer has Lie algebra `e₆ ⊕ su(3)` (global form `(E₆ × SU(3))/ℤ₃`, `86 ⊕ 162`). -/
def e8E6SU3Ord3 : CompactE8 := e8TorusRaw e8E6SU3Phi

def e8E6SU3Grade (v : Fin 8 → ℤ) : ℤ := v 5 - 2 * v 6 - v 7
def e8E6SU3FixedRoot (r : E8PosRoot) : Prop := e8E6SU3Grade r.1.1 % 6 = 0
instance : DecidablePred e8E6SU3FixedRoot := fun r => inferInstanceAs (Decidable (e8E6SU3Grade r.1.1 % 6 = 0))

private lemma e8E6SU3Grade_even {v : Fin 8 → ℤ} (hv : isE8Vec v) : e8E6SU3Grade v % 2 = 0 := by
  have h5 := hv.2.1 5; have h7 := hv.2.1 7; simp only [e8E6SU3Grade]; omega

private lemma e8E6SU3_dot (v : Fin 8 → ℤ) :
    dotProduct (halfVec ℝ v) e8E6SU3Phi = (e8E6SU3Grade v : ℝ) * (Real.pi / 3) := by
  simp only [dotProduct, halfVec, e8E6SU3Phi, e8E6SU3Grade, Fin.sum_univ_eight,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

private lemma e8E6SU3_dot_trig (r : E8PosRoot) :
    (e8E6SU3FixedRoot r →
      Real.cos (dotProduct (halfVec ℝ r.1.1) e8E6SU3Phi) = 1 ∧
      Real.sin (dotProduct (halfVec ℝ r.1.1) e8E6SU3Phi) = 0) ∧
    (¬e8E6SU3FixedRoot r →
      Real.cos (dotProduct (halfVec ℝ r.1.1) e8E6SU3Phi) = -(1 / 2) ∧
      (Real.sin (dotProduct (halfVec ℝ r.1.1) e8E6SU3Phi) = Real.sqrt 3 / 2 ∨
       Real.sin (dotProduct (halfVec ℝ r.1.1) e8E6SU3Phi) = -(Real.sqrt 3 / 2))) := by
  rw [e8E6SU3_dot]
  have hev := e8E6SU3Grade_even r.1.2.1
  set m : ℤ := e8E6SU3Grade r.1.1 / 6
  set rem : ℤ := e8E6SU3Grade r.1.1 % 6
  have hq : e8E6SU3Grade r.1.1 = 6 * m + rem := by omega
  have hangle : (e8E6SU3Grade r.1.1 : ℝ) * (Real.pi / 3) = (rem : ℝ) * (Real.pi / 3) + m * (2 * Real.pi) := by
    have : (e8E6SU3Grade r.1.1 : ℝ) = 6 * (m : ℝ) + (rem : ℝ) := by exact_mod_cast hq
    rw [this]; ring
  rw [hangle, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hrem : rem = 0 ∨ rem = 2 ∨ rem = 4 := by omega
  refine ⟨fun hfix => ?_, fun hnfix => ?_⟩
  · have h0 : rem = 0 := hfix; simp [h0]
  · rcases hrem with h0 | h2 | h4
    · exact absurd h0 hnfix
    · rw [h2]; push_cast
      rw [show (2 : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      exact ⟨rfl, Or.inl rfl⟩
    · rw [h4]; push_cast
      rw [show (4 : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring,
        Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
      exact ⟨rfl, Or.inr rfl⟩

private lemma card_e8E6SU3FixedRoot : Fintype.card {r : E8PosRoot // e8E6SU3FixedRoot r} = 39 := by
  obtain ⟨hcov, hdisj, h72, h6, _, _⟩ := e8_e6_su3_root_partition
  have hiff (v : E8Root) : e8E6SU3Grade v.1 % 6 = 0 ↔ isE6RootVec v.1 ∨ isA2RootVec v.1 := by
    constructor
    · intro h0
      rcases hcov v with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; change e8E6SU3Grade v.1 % 6 = 2 at h; omega
      · exfalso; change e8E6SU3Grade v.1 % 6 = 4 at h; omega
    · rintro (⟨h56, h67⟩ | ⟨⟨h0, h1, h2, h3, h4⟩, h567⟩)
      · simp only [e8E6SU3Grade]; omega
      · have hd := v.2.1.1; simp only [dotZ, Fin.sum_univ_eight, h0, h1, h2, h3, h4] at hd
        have hp5 := v.2.1.2.1 5; have hp6 := v.2.1.2.1 6; rw [h0] at hp5 hp6
        have hb5 := isE8Vec_bounds v.2.1 5; have hb6 := isE8Vec_bounds v.2.1 6
        rcases (by omega : v.1 5 = -2 ∨ v.1 5 = 0 ∨ v.1 5 = 2) with h5 | h5 | h5 <;>
          rcases (by omega : v.1 6 = -2 ∨ v.1 6 = 0 ∨ v.1 6 = 2) with h6 | h6 | h6 <;>
          simp only [e8E6SU3Grade, h5, h6] at hd h567 ⊢ <;> omega
  have h78 : Fintype.card {v : E8Root // e8E6SU3Grade v.1 % 6 = 0} = 78 := by
    let e : {v : E8Root // e8E6SU3Grade v.1 % 6 = 0} ≃
        {v : E8Root // isE6RootVec v.1} ⊕ {v : E8Root // isA2RootVec v.1} :=
      { toFun := fun ⟨v, hv⟩ => if h : isE6RootVec v.1 then Sum.inl ⟨v, h⟩
          else Sum.inr ⟨v, ((hiff v).mp hv).resolve_left h⟩
        invFun := fun
          | Sum.inl u => ⟨u.1, (hiff u.1).mpr (Or.inl u.2)⟩
          | Sum.inr u => ⟨u.1, (hiff u.1).mpr (Or.inr u.2)⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext <| by dsimp only; split_ifs <;> rfl
        right_inv := fun y => by
          rcases y with ⟨v, hv⟩ | ⟨v, hv⟩
          · dsimp only; rw [dif_pos hv]
          · dsimp only; rw [dif_neg (fun h => (hdisj v).1 ⟨h, hv⟩)] }
    rw [Fintype.card_congr e, Fintype.card_sum, h72, h6]
  have hneg (v : E8Root) : e8E6SU3Grade (negE8Root v).1 % 6 = 0 ↔ e8E6SU3Grade v.1 % 6 = 0 := by
    have : e8E6SU3Grade (negE8Root v).1 = -e8E6SU3Grade v.1 := by simp [e8E6SU3Grade]; ring
    rw [this]; omega
  let e2 : {v : E8Root // e8E6SU3Grade v.1 % 6 = 0} ≃ Bool × {r : E8PosRoot // e8E6SU3FixedRoot r} :=
    { toFun := fun ⟨v, hv⟩ =>
        if hpos : isPosE8Root v then (true, ⟨⟨v, hpos⟩, hv⟩)
        else (false, ⟨⟨negE8Root v, isPosE8Root_neg_of_not hpos⟩, (hneg v).mpr hv⟩)
      invFun := fun ⟨b, ⟨r, hr⟩⟩ => ⟨if b then r.1 else negE8Root r.1, by cases b; exact (hneg r.1).mpr hr; exact hr⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext <| by
        dsimp only; by_cases hpos : isPosE8Root v
        · simp [dif_pos hpos]
        · simp [dif_neg hpos]
      right_inv := fun ⟨b, ⟨r, _⟩⟩ => by
        cases b
        · dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, dif_neg (isPosE8Root_not_neg r.2), negE8Root_negE8Root]
        · dsimp only; simp only [↓reduceIte, dif_pos r.2] }
  have hmul : 78 = 2 * Fintype.card {r : E8PosRoot // e8E6SU3FixedRoot r} := by
    rw [← h78, Fintype.card_congr e2, Fintype.card_prod, Fintype.card_bool]
  omega

private lemma card_e8E6SU3RotRoot : Fintype.card {r : E8PosRoot // ¬e8E6SU3FixedRoot r} = 81 := by
  have htot := Fintype.card_subtype_compl e8E6SU3FixedRoot
  rw [card_e8PosRoot, card_e8E6SU3FixedRoot] at htot; omega

theorem e8E6SU3Ord3_cube : e8E6SU3Ord3 ^ 3 = 1 := by
  have h3 : e8E6SU3Ord3 ^ 3 = e8TorusRaw ((3 : ℝ) • e8E6SU3Phi) := by
    rw [pow_three, e8E6SU3Ord3, e8TorusRaw_eq_e8Exp, e8TorusRaw_eq_e8Exp]
    have hmul : ∀ a b : ℝ, e8Exp (e8OfCartan e8E6SU3Phi) a * e8Exp (e8OfCartan e8E6SU3Phi) b =
        e8Exp (e8OfCartan e8E6SU3Phi) (a + b) := fun a b => (e8Exp_add _ a b).symm
    rw [hmul, hmul, show (1 : ℝ) + (1 + 1) = 3 by norm_num]
    have had : adCLM ((3 : ℝ) • e8OfCartan e8E6SU3Phi) = (3 : ℝ) • adCLM (e8OfCartan e8E6SU3Phi) :=
      ContinuousLinearMap.ext fun y => e8Bracket_smul_left 3 _ y
    apply Subtype.ext; apply Subtype.ext; apply Matrix.ext_of_mulVec_single; intro j
    change e8ExpMat (e8OfCartan e8E6SU3Phi) 3 *ᵥ Pi.single j 1 = e8ExpMat (e8OfCartan ((3 : ℝ) • e8E6SU3Phi)) 1 *ᵥ Pi.single j 1
    rw [e8ExpMat_mulVec, e8ExpMat_mulVec, e8ExpCLM, e8ExpCLM, one_smul, e8OfCartan_smul, had]
  rw [h3]; apply Subtype.ext; apply Subtype.ext; apply Matrix.ext_of_mulVec_single; intro j
  change e8TorusRawMat ((3 : ℝ) • e8E6SU3Phi) *ᵥ Pi.single j 1 = (1 : Mat248R) *ᵥ Pi.single j 1
  rw [e8TorusRawMat_mulVec, Matrix.one_mulVec]
  apply e8Vec_ext <;> funext i
  · simp [e8TorusAct]
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, e8E6SU3Grade i.1.1 = 2 * k := Int.dvd_of_emod_eq_zero (e8E6SU3Grade_even i.1.2.1)
    have hd : dotProduct (halfVec ℝ i.1.1) ((3 : ℝ) • e8E6SU3Phi) = 0 + k * (2 * Real.pi) := by
      rw [dotProduct_smul, smul_eq_mul, e8E6SU3_dot, hk]; push_cast; ring
    rw [e8TorusAct, e8UPart_mk, hd, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]; simp
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, e8E6SU3Grade i.1.1 = 2 * k := Int.dvd_of_emod_eq_zero (e8E6SU3Grade_even i.1.2.1)
    have hd : dotProduct (halfVec ℝ i.1.1) ((3 : ℝ) • e8E6SU3Phi) = 0 + k * (2 * Real.pi) := by
      rw [dotProduct_smul, smul_eq_mul, e8E6SU3_dot, hk]; push_cast; ring
    rw [e8TorusAct, e8VPart_mk, hd, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]; simp

theorem e8E6SU3Ord3_trace : e8E6SU3Ord3.1.1.trace = 5 := by
  rw [e8E6SU3Ord3, e8TorusRaw_trace]
  have hsum : (∑ r : E8PosRoot, 2 * Real.cos (dotProduct (halfVec ℝ r.1.1) e8E6SU3Phi)) = -3 := by
    rw [show (∑ r : E8PosRoot, 2 * Real.cos (dotProduct (halfVec ℝ r.1.1) e8E6SU3Phi)) =
        2 * ((Finset.univ.filter e8E6SU3FixedRoot).card : ℝ) -
        ((Finset.univ.filter fun r : E8PosRoot => ¬e8E6SU3FixedRoot r).card : ℝ) by
      rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hf : e8E6SU3FixedRoot r
      · rw [(e8E6SU3_dot_trig r).1 hf |>.1]; simp [hf]
      · rw [(e8E6SU3_dot_trig r).2 hf |>.1]; simp [hf]]
    rw [show (Finset.univ.filter e8E6SU3FixedRoot).card = 39 by rw [← Fintype.card_subtype]; exact card_e8E6SU3FixedRoot,
      show (Finset.univ.filter fun r : E8PosRoot => ¬e8E6SU3FixedRoot r).card = 81 by rw [← Fintype.card_subtype]; exact card_e8E6SU3RotRoot]
    norm_num
  rw [hsum]; norm_num

theorem e8E6SU3Ord3_ne_one : e8E6SU3Ord3 ≠ 1 := fun h => by
  have ht := congrArg (fun g : CompactE8 => g.1.1.trace) h
  rw [e8E6SU3Ord3_trace] at ht; simp [Matrix.trace_one] at ht

/-- Exact `+1` fixed subspace (`e₆ ⊕ su(3)`, `dim = 86`) and complementary order-3 rotation
subspace (`(27, 3) ⊕ (27̄, 3̄)`, `dim = 162`) of `e8E6SU3Ord3`. -/
def e8E6SU3FixedSubspace : Submodule ℝ Vec248R := LinearMap.ker (Matrix.toLin' (e8E6SU3Ord3.1.1 - 1))
def e8E6SU3RotSubspace : Submodule ℝ Vec248R := LinearMap.ker (Matrix.toLin' (1 + e8E6SU3Ord3.1.1 + (e8E6SU3Ord3 ^ 2).1.1))

lemma mem_e8E6SU3FixedSubspace_iff (x : Vec248R) : x ∈ e8E6SU3FixedSubspace ↔ e8E6SU3Ord3.1.1 *ᵥ x = x := by
  simp only [e8E6SU3FixedSubspace, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

lemma mem_e8E6SU3RotSubspace_iff (x : Vec248R) :
    x ∈ e8E6SU3RotSubspace ↔ x + e8E6SU3Ord3.1.1 *ᵥ x + (e8E6SU3Ord3 ^ 2).1.1 *ᵥ x = 0 := by
  simp only [e8E6SU3RotSubspace, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec]

theorem finrank_e8E6SU3FixedSubspace : Module.finrank ℝ e8E6SU3FixedSubspace = 86 := by
  rw [finrank_e8CoordSubspace True e8E6SU3FixedRoot e8E6SU3FixedSubspace, if_pos trivial, card_e8E6SU3FixedRoot]
  intro x; rw [mem_e8E6SU3FixedSubspace_iff]
  change e8TorusRawMat e8E6SU3Phi *ᵥ x = x ↔ _; rw [e8TorusRawMat_mulVec]
  constructor
  · intro hx; refine ⟨fun h => absurd trivial h, fun r hr => ?_⟩
    obtain ⟨hc, hs⟩ := (e8E6SU3_dot_trig r).2 hr
    have hu := congrFun (congrArg e8UPart hx) r; have hv := congrFun (congrArg e8VPart hx) r
    simp only [e8TorusAct, e8UPart_mk, e8VPart_mk, hc] at hu hv
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rcases hs with hs | hs
    · rw [hs] at hu hv
      have hu0 : (12 : ℝ) * e8UPart x r = 0 := by linear_combination -6 * hu + 2 * Real.sqrt 3 * hv - e8UPart x r * hsq3
      have hv0 : (12 : ℝ) * e8VPart x r = 0 := by linear_combination -2 * Real.sqrt 3 * hu - 6 * hv - e8VPart x r * hsq3
      exact ⟨by linarith, by linarith⟩
    · rw [hs] at hu hv
      have hu0 : (12 : ℝ) * e8UPart x r = 0 := by linear_combination -6 * hu - 2 * Real.sqrt 3 * hv - e8UPart x r * hsq3
      have hv0 : (12 : ℝ) * e8VPart x r = 0 := by linear_combination 2 * Real.sqrt 3 * hu - 6 * hv - e8VPart x r * hsq3
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨_, hr⟩; apply e8Vec_ext <;> funext i
    · simp [e8TorusAct]
    · by_cases hf : e8E6SU3FixedRoot i
      · obtain ⟨hc, hs⟩ := (e8E6SU3_dot_trig i).1 hf; simp [e8TorusAct, hc, hs]
      · simp [e8TorusAct, (hr i hf).1, (hr i hf).2]
    · by_cases hf : e8E6SU3FixedRoot i
      · obtain ⟨hc, hs⟩ := (e8E6SU3_dot_trig i).1 hf; simp [e8TorusAct, hc, hs]
      · simp [e8TorusAct, (hr i hf).1, (hr i hf).2]

theorem finrank_e8E6SU3RotSubspace : Module.finrank ℝ e8E6SU3RotSubspace = 162 := by
  rw [finrank_e8CoordSubspace False (fun r => ¬e8E6SU3FixedRoot r) e8E6SU3RotSubspace, if_neg id, card_e8E6SU3RotRoot]
  intro x; rw [mem_e8E6SU3RotSubspace_iff]
  have hsq : (e8E6SU3Ord3 ^ 2).1.1 *ᵥ x = e8TorusAct e8E6SU3Phi (e8TorusAct e8E6SU3Phi x) := by
    rw [sq]; change (e8TorusRawMat e8E6SU3Phi * e8TorusRawMat e8E6SU3Phi) *ᵥ x = _
    rw [← Matrix.mulVec_mulVec, e8TorusRawMat_mulVec, e8TorusRawMat_mulVec]
  rw [hsq]; change x + e8TorusRawMat e8E6SU3Phi *ᵥ x + e8TorusAct e8E6SU3Phi (e8TorusAct e8E6SU3Phi x) = 0 ↔ _
  rw [e8TorusRawMat_mulVec]
  constructor
  · intro hx; refine ⟨fun _ => funext fun k => ?_, fun r hr => ?_⟩
    · have hk := congrFun (congrArg e8CartanPart hx) k
      change e8CartanPart x k + e8CartanPart (e8TorusAct e8E6SU3Phi x) k +
        e8CartanPart (e8TorusAct e8E6SU3Phi (e8TorusAct e8E6SU3Phi x)) k = 0 at hk
      simp only [e8TorusAct, e8CartanPart_mk] at hk; simp only [Pi.zero_apply]; linarith
    · have hf : e8E6SU3FixedRoot r := not_not.mp hr
      obtain ⟨hc, hs⟩ := (e8E6SU3_dot_trig r).1 hf
      have hu := congrFun (congrArg e8UPart hx) r; have hv := congrFun (congrArg e8VPart hx) r
      change e8UPart x r + e8UPart (e8TorusAct e8E6SU3Phi x) r + e8UPart (e8TorusAct e8E6SU3Phi (e8TorusAct e8E6SU3Phi x)) r = 0 at hu
      change e8VPart x r + e8VPart (e8TorusAct e8E6SU3Phi x) r + e8VPart (e8TorusAct e8E6SU3Phi (e8TorusAct e8E6SU3Phi x)) r = 0 at hv
      simp only [e8TorusAct, e8UPart_mk, e8VPart_mk, hc, hs, one_mul, zero_mul, sub_zero, zero_add] at hu hv
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨hc, hr⟩; apply e8Vec_ext <;> funext i
    · change e8CartanPart x i + e8CartanPart (e8TorusAct e8E6SU3Phi x) i +
        e8CartanPart (e8TorusAct e8E6SU3Phi (e8TorusAct e8E6SU3Phi x)) i = 0
      simp [e8TorusAct, congrFun (hc id) i]
    · change e8UPart x i + e8UPart (e8TorusAct e8E6SU3Phi x) i + e8UPart (e8TorusAct e8E6SU3Phi (e8TorusAct e8E6SU3Phi x)) i = 0
      by_cases hf : e8E6SU3FixedRoot i
      · simp [e8TorusAct, (hr i (not_not.mpr hf)).1, (hr i (not_not.mpr hf)).2]
      · obtain ⟨hc', hs⟩ := (e8E6SU3_dot_trig i).2 hf
        have hsqrt3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        simp only [e8TorusAct, e8UPart_mk, e8VPart_mk, hc']
        rcases hs with hs | hs <;> rw [hs] <;> linear_combination -(e8UPart x i / 4) * hsqrt3
    · change e8VPart x i + e8VPart (e8TorusAct e8E6SU3Phi x) i + e8VPart (e8TorusAct e8E6SU3Phi (e8TorusAct e8E6SU3Phi x)) i = 0
      by_cases hf : e8E6SU3FixedRoot i
      · simp [e8TorusAct, (hr i (not_not.mpr hf)).1, (hr i (not_not.mpr hf)).2]
      · obtain ⟨hc', hs⟩ := (e8E6SU3_dot_trig i).2 hf
        have hsqrt3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        simp only [e8TorusAct, e8UPart_mk, e8VPart_mk, hc']
        rcases hs with hs | hs <;> rw [hs] <;> linear_combination -(e8VPart x i / 4) * hsqrt3

theorem isCompl_e8E6SU3Subspaces : IsCompl e8E6SU3FixedSubspace e8E6SU3RotSubspace := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  have hsq (y : Vec248R) : (e8E6SU3Ord3 ^ 2).1.1 *ᵥ y = e8E6SU3Ord3.1.1 *ᵥ (e8E6SU3Ord3.1.1 *ᵥ y) := by
    rw [sq]; change (e8E6SU3Ord3.1.1 * e8E6SU3Ord3.1.1) *ᵥ y = _; rw [← Matrix.mulVec_mulVec]
  refine ⟨eq_bot_iff.mpr fun x ⟨h1, h2⟩ => ?_, eq_top_iff.mpr fun x _ => ?_⟩
  · simp only [SetLike.mem_coe, mem_e8E6SU3FixedSubspace_iff] at h1
    simp only [SetLike.mem_coe, mem_e8E6SU3RotSubspace_iff] at h2
    rw [hsq, h1, h1] at h2; rw [Submodule.mem_bot]; ext i; have := congrFun h2 i; simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; linarith
  · have hcube : e8E6SU3Ord3.1.1 *ᵥ ((e8E6SU3Ord3 ^ 2).1.1 *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec]
      have h := congrArg (fun g : CompactE8 => g.1.1 *ᵥ x) e8E6SU3Ord3_cube
      simpa [pow_succ', Matrix.one_mulVec] using h
    have hx : x = ((1 / 3 : ℝ) • (x + e8E6SU3Ord3.1.1 *ᵥ x + (e8E6SU3Ord3 ^ 2).1.1 *ᵥ x)) +
        ((1 / 3 : ℝ) • ((2 : ℝ) • x - e8E6SU3Ord3.1.1 *ᵥ x - (e8E6SU3Ord3 ^ 2).1.1 *ᵥ x)) := by
      ext i; simp; ring
    rw [hx]; refine Submodule.add_mem_sup ?_ ?_
    · rw [mem_e8E6SU3FixedSubspace_iff, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_add, hcube, ← hsq]
      congr 1; abel
    · rw [mem_e8E6SU3RotSubspace_iff, Matrix.mulVec_smul, Matrix.mulVec_smul]
      set w : Vec248R := (2 : ℝ) • x - e8E6SU3Ord3.1.1 *ᵥ x - (e8E6SU3Ord3 ^ 2).1.1 *ᵥ x
      have h1 : e8E6SU3Ord3.1.1 *ᵥ w = (2 : ℝ) • (e8E6SU3Ord3.1.1 *ᵥ x) - (e8E6SU3Ord3 ^ 2).1.1 *ᵥ x - x := by
        simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, ← hsq, hcube]
      have h2 : (e8E6SU3Ord3 ^ 2).1.1 *ᵥ w = (2 : ℝ) • ((e8E6SU3Ord3 ^ 2).1.1 *ᵥ x) - x - e8E6SU3Ord3.1.1 *ᵥ x := by
        rw [hsq, h1, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, ← hsq, hcube]
      rw [h1, h2]; ext i; simp [w]; ring

theorem e8E6SU3FixedSubspace_bracket_mem {x y : Vec248R}
    (hx : x ∈ e8E6SU3FixedSubspace) (hy : y ∈ e8E6SU3FixedSubspace) :
    e8Bracket x y ∈ e8E6SU3FixedSubspace := by
  rw [mem_e8E6SU3FixedSubspace_iff] at hx hy ⊢; rw [← e8E6SU3Ord3.2, hx, hy]

/-- Concrete centralizer subgroup `C_{CompactE8}(e8E6SU3Ord3)` (Lie algebra `e₆ ⊕ su(3)`, global form `(E₆ × SU(3))/ℤ₃`, `86 ⊕ 162`). -/
def e8E6SU3Centralizer : Subgroup CompactE8 where
  carrier := { g | g * e8E6SU3Ord3 = e8E6SU3Ord3 * g }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by change a * b * e8E6SU3Ord3 = e8E6SU3Ord3 * (a * b); rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' {a} ha := by
    change a⁻¹ * e8E6SU3Ord3 = e8E6SU3Ord3 * a⁻¹
    have := congrArg (fun x => a⁻¹ * x * a⁻¹) ha.symm; simpa [mul_assoc] using this

theorem e8E6SU3Centralizer_preserves_subspaces {g : CompactE8} (hg : g ∈ e8E6SU3Centralizer) :
    (∀ x ∈ e8E6SU3FixedSubspace, g.1.1 *ᵥ x ∈ e8E6SU3FixedSubspace) ∧
    (∀ x ∈ e8E6SU3RotSubspace, g.1.1 *ᵥ x ∈ e8E6SU3RotSubspace) := by
  have hcomm1 (x : Vec248R) : e8E6SU3Ord3.1.1 *ᵥ (g.1.1 *ᵥ x) = g.1.1 *ᵥ (e8E6SU3Ord3.1.1 *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (fun u : CompactE8 => u.1.1 *ᵥ x) hg.symm
  have hcomm2 (x : Vec248R) : (e8E6SU3Ord3 ^ 2).1.1 *ᵥ (g.1.1 *ᵥ x) = g.1.1 *ᵥ ((e8E6SU3Ord3 ^ 2).1.1 *ᵥ x) := by
    have h2 : g * e8E6SU3Ord3 ^ 2 = e8E6SU3Ord3 ^ 2 * g := by
      rw [sq, ← mul_assoc, hg, mul_assoc, hg, ← mul_assoc]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (fun u : CompactE8 => u.1.1 *ᵥ x) h2.symm
  refine ⟨fun x hx => by rw [mem_e8E6SU3FixedSubspace_iff] at hx ⊢; rw [hcomm1, hx],
    fun x hx => by
      rw [mem_e8E6SU3RotSubspace_iff] at hx ⊢
      rw [hcomm1, hcomm2, ← Matrix.mulVec_add, ← Matrix.mulVec_add, hx, Matrix.mulVec_zero]⟩

theorem e8Exp_mem_e8E6SU3Centralizer {x : Vec248R} (hx : x ∈ e8E6SU3FixedSubspace) (t : ℝ) :
    e8Exp x t ∈ e8E6SU3Centralizer := by
  change e8Exp x t * e8E6SU3Ord3 = e8E6SU3Ord3 * e8Exp x t
  have hc := e8Exp_conj e8E6SU3Ord3 x t
  rw [(mem_e8E6SU3FixedSubspace_iff x).mp hx] at hc
  have := congrArg (· * e8E6SU3Ord3) hc; simpa [mul_assoc] using this.symm

/-! ### 3. Master Summary Theorem -/

/-- **Master Summary Theorem for Concrete `W(E₈) ⊂ N_{CompactE8}(T⁸)` and `Spin(16)/ℤ₂` & `(E₆ × SU(3))/ℤ₃` Centralizers.** -/
theorem compact_e8_weyl_and_subgroups_master :
    (∀ (g : CompactE8) (x : Vec248R) (t : ℝ), g * e8Exp x t * g⁻¹ = e8Exp (g.1.1 *ᵥ x) t) ∧
    (∀ (r : E8PosRoot) (φ : Fin 8 → ℝ), e8RootRefl r * e8TorusRaw φ * (e8RootRefl r)⁻¹ = e8TorusRaw (e8RootReflect r φ)) ∧
    (Fintype.card CompactE8.E8Weyl = 696729600 ∧
      ∀ w : CompactE8.E8Weyl, ∃ g : CompactE8, ∀ θ : Fin 8 → ℝ, g * e8Torus θ * g⁻¹ = e8Torus (e8WeylAngleAct w θ)) ∧
    (∀ w₁ w₂ : CompactE8.E8Weyl, (∀ θ : Fin 8 → ℝ, e8Torus (e8WeylAngleAct w₁ θ) = e8Torus (e8WeylAngleAct w₂ θ)) → w₁ = w₂) ∧
    (∀ (f : CompactE8 → ℂ), (∀ g h : CompactE8, f (g * h * g⁻¹) = f h) →
      ∀ (w : CompactE8.E8Weyl) (θ : Fin 8 → ℝ), f (e8Torus (e8WeylAngleAct w θ)) = f (e8Torus θ)) ∧
    (∀ (w : CompactE8.E8Weyl) (θ : Fin 8 → ℝ), CompactE8.e8Char248 (e8WeylAngleAct w θ) = CompactE8.e8Char248 θ) ∧
    (e8SO16Inv ^ 2 = 1 ∧ e8SO16Inv ≠ 1 ∧ e8SO16Inv.1.1.trace = -8 ∧
      Module.finrank ℝ e8SO16PlusSubspace = 120 ∧ Module.finrank ℝ e8SO16MinusSubspace = 128 ∧
      IsCompl e8SO16PlusSubspace e8SO16MinusSubspace ∧
      (∀ g ∈ e8SO16Centralizer, (∀ x ∈ e8SO16PlusSubspace, g.1.1 *ᵥ x ∈ e8SO16PlusSubspace) ∧
        (∀ x ∈ e8SO16MinusSubspace, g.1.1 *ᵥ x ∈ e8SO16MinusSubspace)) ∧
      (∀ x ∈ e8SO16PlusSubspace, ∀ t : ℝ, e8Exp x t ∈ e8SO16Centralizer)) ∧
    (e8E6SU3Ord3 ^ 3 = 1 ∧ e8E6SU3Ord3 ≠ 1 ∧ e8E6SU3Ord3.1.1.trace = 5 ∧
      Module.finrank ℝ e8E6SU3FixedSubspace = 86 ∧ Module.finrank ℝ e8E6SU3RotSubspace = 162 ∧
      IsCompl e8E6SU3FixedSubspace e8E6SU3RotSubspace ∧
      (∀ g ∈ e8E6SU3Centralizer, (∀ x ∈ e8E6SU3FixedSubspace, g.1.1 *ᵥ x ∈ e8E6SU3FixedSubspace) ∧
        (∀ x ∈ e8E6SU3RotSubspace, g.1.1 *ᵥ x ∈ e8E6SU3RotSubspace)) ∧
      (∀ x ∈ e8E6SU3FixedSubspace, ∀ t : ℝ, e8Exp x t ∈ e8E6SU3Centralizer)) :=
  ⟨e8Exp_conj, e8RootRefl_conj_e8TorusRaw, ⟨CompactE8.card_e8Weyl, compactE8_realizes_all_weyl⟩,
   fun _ _ h => e8Weyl_action_faithful_on_e8Torus h, e8_classFn_weyl_invariant, e8_char248_realized_weyl_invariant,
   ⟨e8SO16Inv_sq, e8SO16Inv_ne_one, e8SO16Inv_trace, finrank_e8SO16PlusSubspace, finrank_e8SO16MinusSubspace,
    isCompl_e8SO16Subspaces, fun _ hg => e8SO16Centralizer_preserves_subspaces hg, fun _ hx t => e8Exp_mem_e8SO16Centralizer hx t⟩,
   ⟨e8E6SU3Ord3_cube, e8E6SU3Ord3_ne_one, e8E6SU3Ord3_trace, finrank_e8E6SU3FixedSubspace, finrank_e8E6SU3RotSubspace,
    isCompl_e8E6SU3Subspaces, fun _ hg => e8E6SU3Centralizer_preserves_subspaces hg, fun _ hx t => e8Exp_mem_e8E6SU3Centralizer hx t⟩⟩

end
end EverythingIsALie.CompactLie.E8Group
