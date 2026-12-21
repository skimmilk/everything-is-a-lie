/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.Lie.Algebras.SimpleLieData

/-!
# Root-System Level-1 Classification, Conformal Weights & Central Charges for `B_r`, `D_r`, `A_1`

Derives the level-1 Kac–Moody integrable weight classifications, exact Casimir conformal weights,
and Sugawara central charges for `B_r` (`SO(2r+1)`, `r ≥ 2`), `D_r` (`SO(2r)`, `r ≥ 2`), and
`A_1` at level `k = 2` (`Spin(3)_1 ≅ SU(2)_2`) directly from Euclidean orthonormal root/weight
coordinates in `ℚ^r`:

1. **Universal Level-1 Classification (`level1_sum_le_one_iff`):** For any positive dual Kac labels
   `a_i ≥ 1`, `∑_i a_i λ_i ≤ 1 ↔ λ = 0 ∨ ∃ i, a_i = 1 ∧ λ = ω_i`.
2. **Type `B_r` (`r ≥ 2`, `N = 2r + 1`):** Simple roots/coroots, dual fundamental weights, highest
   root `θ_B = e₁ + e₂`, comarks `(1, 2, …, 2, 1)`, `h∨ = 2r - 1 = 1 + ∑ a_i∨`, `2ρ_B = 2 ∑ ω_i`,
   3 level-1 primaries `{0, ω₁, ω_r}`, conformal weights `(0, 1/2, (2r+1)/16)`, and `c = (2r+1)/2`.
3. **Type `D_r` (`r ≥ 2`, `N = 2r`):** Simple roots, dual fundamental weights, highest root
   `θ_D = e₁ + e₂` (`r ≥ 3`), comarks `(1, 2, …, 2, 1, 1)`, `h∨ = 2r - 2 = 1 + ∑ a_i∨`,
   `2ρ_D = 2 ∑ ω_i`, 4 level-1 primaries `{0, v, c, s}`, conformal weights `(0, 1/2, r/8, r/8)`,
   and `c = r`.
-/

namespace EverythingIsALie.TQFT.SpinNLevelOne
open EverythingIsALie.Lie.Algebras

open scoped BigOperators
open EverythingIsALie.Lie

/-! ### 0. Shared Euclidean & Level-1 Weight Classification Helpers -/

/-- Orthonormal basis vector `e_i ∈ ℚ^r`. -/
def eVec (r : ℕ) (i : Fin r) : Fin r → ℚ := Pi.single i 1

lemma dotProduct_eVec_right {r : ℕ} (v : Fin r → ℚ) (i : Fin r) : v ⬝ᵥ eVec r i = v i := by
  simp [eVec, dotProduct, Pi.single_apply]

lemma eVec_dot_eVec {r : ℕ} (i j : Fin r) : eVec r i ⬝ᵥ eVec r j = if i = j then 1 else 0 := by
  simp [eVec, dotProduct, Pi.single_apply, eq_comm]

lemma sum_smul_dotProduct {r : ℕ} (c : Fin r → ℚ) (v : Fin r → Fin r → ℚ) (w : Fin r → ℚ) :
    (∑ i : Fin r, c i • v i) ⬝ᵥ w = ∑ i : Fin r, c i * (v i ⬝ᵥ w) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- Universal level-1 classification lemma: if all dual Kac labels satisfy `a_i ≥ 1`, then
`∑_i a_i λ_i ≤ 1` holds iff `λ = 0` or `λ = ω_i` for some comark-1 node `i` (`a_i = 1`). -/
theorem level1_sum_le_one_iff {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) (lam : Fin n → ℕ) :
    (∑ i : Fin n, a i * lam i) ≤ 1 ↔ lam = 0 ∨ ∃ i : Fin n, a i = 1 ∧ lam = Pi.single i 1 := by
  constructor
  · intro hle
    by_cases h0 : lam = 0
    · exact Or.inl h0
    · right
      obtain ⟨i, hi⟩ : ∃ i : Fin n, lam i ≠ 0 := by
        by_contra hall; push Not at hall; exact h0 (funext hall)
      have hterm : a i * lam i ≤ 1 := le_trans (Finset.single_le_sum (f := fun j => a j * lam j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hle
      have hli_pos : 1 ≤ lam i := Nat.pos_of_ne_zero hi
      have hai1 : a i = 1 := by have := ha i; nlinarith
      have hli1 : lam i = 1 := by nlinarith
      refine ⟨i, hai1, funext fun j => ?_⟩
      by_cases hij : j = i
      · subst hij; simp [hli1]
      · rw [Pi.single_eq_of_ne hij]
        have hs : ∑ k ∈ ({i, j} : Finset (Fin n)), a k * lam k ≤ ∑ k : Fin n, a k * lam k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hij)] at hs; have := ha j; nlinarith
  · rintro (rfl | ⟨i, hai, rfl⟩)
    · simp
    · rw [Finset.sum_eq_single i]
      · simp [hai]
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h

lemma sum_fin_val_eq {α : Type*} [AddCommMonoid α] (r a : ℕ) (ha : a < r) (c : α) :
    (∑ i : Fin r, if i.val = a then c else 0) = c := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro i _ hi; simp [show i.val ≠ a from fun h => hi (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma card_fin_interval_lt (r m a : ℕ) (hm : m ≤ r) (ha : a ≤ m) :
    (Finset.univ.filter fun i : Fin r => i.val < m ∧ a ≤ i.val).card = m - a := by
  let f : Fin (m - a) → Fin r := fun t => ⟨a + t.val, by omega⟩
  have hf : Finset.univ.image f = Finset.univ.filter (fun i : Fin r => i.val < m ∧ a ≤ i.val) := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨by rintro ⟨t, rfl⟩; have := t.isLt; exact ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩,
      by rintro ⟨h1, h2⟩; exact ⟨⟨i.val - a, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩⟩
  rw [← hf, Finset.card_image_of_injective _ (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega))]
  simp

private lemma sum_fin_val_rat (r : ℕ) : (∑ k : Fin r, (k.val : ℚ)) = (r : ℚ) * ((r : ℚ) - 1) / 2 := by
  have hN : 2 * ∑ k : Fin r, k.val = r * (r - 1) := by
    rw [mul_comm, Fin.sum_univ_eq_sum_range (fun n => n), Finset.sum_range_id_mul_two]
  have hQ : (2 : ℚ) * ∑ k : Fin r, (k.val : ℚ) = (r : ℚ) * ((r : ℚ) - 1) := by
    cases r with
    | zero => simp
    | succ m =>
      have hc : ((2 * ∑ k : Fin (m + 1), k.val : ℕ) : ℚ) = (((m + 1) * m : ℕ) : ℚ) := by exact_mod_cast hN
      push_cast at hc ⊢; linarith
  linarith

/-! ### 1. Type `B_r` (`SO(2r+1)`, `r ≥ 2`) Root/Weight Lattice & Level-1 Classification -/

def bDim (r : ℕ) : ℕ := r * (2 * r + 1)
def bDualCoxeter (r : ℕ) : ℕ := 2 * r - 1

def bSimpleRoot (r : ℕ) (i : Fin r) : Fin r → ℚ :=
  if h : i.val + 1 < r then eVec r i - eVec r ⟨i.val + 1, h⟩ else eVec r i

def bSimpleCoroot (r : ℕ) (i : Fin r) : Fin r → ℚ :=
  if h : i.val + 1 < r then eVec r i - eVec r ⟨i.val + 1, h⟩ else (2 : ℚ) • eVec r i

def bFundWeight (r : ℕ) (i : Fin r) : Fin r → ℚ :=
  if i.val + 1 < r then (fun k => if k.val ≤ i.val then 1 else 0) else (fun _ => 1 / 2)

/-- First-principles duality: `⟨ω_i, α_j∨⟩ = δ_{ij}` for all `i, j : Fin r`. -/
theorem bFundWeight_pairing_simpleCoroot (r : ℕ) (i j : Fin r) :
    bFundWeight r i ⬝ᵥ bSimpleCoroot r j = if i = j then 1 else 0 := by
  have hiLt := i.isLt; have hjLt := j.isLt; unfold bSimpleCoroot
  by_cases hj : j.val + 1 < r
  · rw [dif_pos hj, dotProduct_sub, dotProduct_eVec_right, dotProduct_eVec_right]; unfold bFundWeight
    by_cases hi : i.val + 1 < r
    · rw [if_pos hi]
      by_cases h1 : j.val ≤ i.val <;> by_cases h2 : j.val + 1 ≤ i.val
      · simp [h1, h2, show i ≠ j from fun h => by subst h; omega]
      · simp [show i = j from Fin.ext (by omega)]
      · omega
      · simp [h1, h2, show i ≠ j from fun h => by subst h; omega]
    · rw [if_neg hi]; simp [show i ≠ j from fun h => by subst h; omega]
  · rw [dif_neg hj, dotProduct_smul, dotProduct_eVec_right, smul_eq_mul]; unfold bFundWeight
    by_cases hi : i.val + 1 < r
    · rw [if_pos hi]; simp [show ¬ j.val ≤ i.val by omega, show i ≠ j from fun h => by subst h; omega]
    · rw [if_neg hi]; simp [show i = j from Fin.ext (by omega)]

def bHighestRoot (r : ℕ) (hr : 2 ≤ r) : Fin r → ℚ := eVec r ⟨0, by omega⟩ + eVec r ⟨1, by omega⟩
def bDualKacLabel (r : ℕ) (i : Fin r) : ℕ := if i.val = 0 ∨ i.val + 1 = r then 1 else 2

/-- Exact pairing `⟨ω_i, θ_B∨⟩ = a_i∨` directly from orthonormal coordinates. -/
theorem bFundWeight_dot_highestRoot (r : ℕ) (hr : 2 ≤ r) (i : Fin r) :
    bFundWeight r i ⬝ᵥ bHighestRoot r hr = (bDualKacLabel r i : ℚ) := by
  have hiLt := i.isLt; rw [bHighestRoot, dotProduct_add, dotProduct_eVec_right, dotProduct_eVec_right]
  unfold bFundWeight bDualKacLabel
  by_cases hi : i.val + 1 < r
  · rw [if_pos hi]; by_cases h0 : i.val = 0
    · simp [h0]
    · simp [show 1 ≤ i.val by omega, show ¬ (i.val = 0 ∨ i.val + 1 = r) by omega]; norm_num
  · rw [if_neg hi]; simp [show i.val + 1 = r by omega]; norm_num

/-- Exact dual Coxeter number identity `h∨(B_r) = 1 + ∑_i a_i∨` for all `r ≥ 2`. -/
theorem bDualCoxeter_eq_one_add_sum_kacLabels (r : ℕ) (hr : 2 ≤ r) :
    bDualCoxeter r = 1 + ∑ i : Fin r, bDualKacLabel r i := by
  have h2 : ∑ i : Fin r, (2 - bDualKacLabel r i) = 2 := by
    have hterm : ∀ i : Fin r, 2 - bDualKacLabel r i =
        (if i.val = 0 then 1 else 0) + (if i.val = r - 1 then 1 else 0) := fun i => by
      have := i.isLt; unfold bDualKacLabel; split_ifs <;> omega
    simp only [hterm, Finset.sum_add_distrib, sum_fin_val_eq r 0 (by omega), sum_fin_val_eq r (r - 1) (by omega)]
  have hts := Finset.sum_tsub_distrib Finset.univ (fun i _ => show bDualKacLabel r i ≤ 2 by unfold bDualKacLabel; split_ifs <;> omega)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hts
  unfold bDualCoxeter; omega

def bWeightVec (r : ℕ) (lam : Fin r → ℕ) : Fin r → ℚ := ∑ i : Fin r, (lam i : ℚ) • bFundWeight r i
def bTwoRho (r : ℕ) : Fin r → ℚ := fun k => 2 * (r : ℚ) - 2 * (k.val : ℚ) - 1

/-- First-principles Weyl vector identity: `2ρ_B = 2 ∑_i ω_i`. -/
theorem bTwoRho_eq_two_sum_fundWeights (r : ℕ) (hr : 1 ≤ r) :
    bTwoRho r = (2 : ℚ) • ∑ i : Fin r, bFundWeight r i := by
  ext k; have hkLt := k.isLt; simp only [bTwoRho, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hterm : ∀ i : Fin r, bFundWeight r i k =
      (if i.val < r - 1 ∧ k.val ≤ i.val then (1 : ℚ) else 0) +
      (if i.val = r - 1 then (1 / 2 : ℚ) else 0) := fun i => by
    have hiLt := i.isLt; unfold bFundWeight
    by_cases hi : i.val + 1 < r
    · by_cases hk : k.val ≤ i.val <;> simp [hi, hk, show i.val < r - 1 by omega, show i.val ≠ r - 1 by omega]
    · rw [if_neg hi]; simp [show i.val = r - 1 by omega]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_boole,
    card_fin_interval_lt r (r - 1) k.val (by omega) (by omega), sum_fin_val_eq r (r - 1) (by omega)]
  rw [Nat.cast_sub (by omega : k.val ≤ r - 1), Nat.cast_sub hr]; push_cast; ring

def bLevel (r : ℕ) (lam : Fin r → ℕ) : ℕ := ∑ i : Fin r, bDualKacLabel r i * lam i

theorem bLevel_eq_dot_highestRoot (r : ℕ) (hr : 2 ≤ r) (lam : Fin r → ℕ) :
    (bLevel r lam : ℚ) = bWeightVec r lam ⬝ᵥ bHighestRoot r hr := by
  unfold bLevel bWeightVec; rw [sum_smul_dotProduct]; push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [bFundWeight_dot_highestRoot r hr i, mul_comm]

/-- **Exact Level-1 Integrable Weight Classification for `B_r` (`r ≥ 2`):**
`bLevel r lam ≤ 1 ↔ lam ∈ {0, ω₁, ω_r}` (exactly 3 primaries: vacuum, vector, spinor). -/
theorem bType_level1_weights_classify (r : ℕ) (hr : 2 ≤ r) (lam : Fin r → ℕ) :
    bLevel r lam ≤ 1 ↔
      lam = 0 ∨ lam = Pi.single ⟨0, by omega⟩ 1 ∨ lam = Pi.single ⟨r - 1, by omega⟩ 1 := by
  unfold bLevel
  rw [level1_sum_le_one_iff (bDualKacLabel r) (fun i => by unfold bDualKacLabel; split_ifs <;> omega)]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact Or.inl rfl
    · have hiLt := i.isLt; unfold bDualKacLabel at hi
      by_cases h0 : i.val = 0
      · exact Or.inr (Or.inl (by rw [show i = ⟨0, by omega⟩ from Fin.ext h0]))
      · by_cases hl : i.val + 1 = r
        · exact Or.inr (Or.inr (by rw [show i = ⟨r - 1, by omega⟩ from Fin.ext (by dsimp; omega)]))
        · simp [h0, hl] at hi
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨0, by omega⟩, by simp [bDualKacLabel], rfl⟩
    · exact Or.inr ⟨⟨r - 1, by omega⟩, by unfold bDualKacLabel; simp [show r - 1 + 1 = r by omega], rfl⟩

theorem bType_level1_weights_distinct (r : ℕ) (hr : 2 ≤ r) :
    (0 : Fin r → ℕ) ≠ Pi.single ⟨0, by omega⟩ 1 ∧
    (0 : Fin r → ℕ) ≠ Pi.single ⟨r - 1, by omega⟩ 1 ∧
    (Pi.single ⟨0, by omega⟩ 1 : Fin r → ℕ) ≠ Pi.single ⟨r - 1, by omega⟩ 1 :=
  ⟨fun h => by have := congrFun h ⟨0, by omega⟩; simp at this,
   fun h => by have := congrFun h ⟨r - 1, by omega⟩; simp at this,
   fun h => by
     have := congrFun h ⟨0, by omega⟩
     have h01 : (⟨0, by omega⟩ : Fin r) ≠ ⟨r - 1, by omega⟩ := fun h' => by have := congrArg Fin.val h'; dsimp at this; omega
     simp [Pi.single_eq_of_ne h01] at this⟩

def bConformalWeight (r k : ℕ) (lam : Fin r → ℕ) : ℚ :=
  let w := bWeightVec r lam; (w ⬝ᵥ (w + bTwoRho r)) / (2 * ((k : ℚ) + (bDualCoxeter r : ℚ)))

def bCentralCharge (r k : ℕ) : ℚ := ((k : ℚ) * (bDim r : ℚ)) / ((k : ℚ) + (bDualCoxeter r : ℚ))

/-- **Exact Level-1 Conformal Weights of `B_r` (`r ≥ 2`):**
`h_B(0) = 0`, `h_B(ω₁) = 1/2`, and `h_B(ω_r) = (2r + 1) / 16` by exact rational cancellation. -/
theorem bType_level1_conformal_weights (r : ℕ) (hr : 2 ≤ r) :
    bConformalWeight r 1 0 = 0 ∧
    bConformalWeight r 1 (Pi.single ⟨0, by omega⟩ 1) = 1 / 2 ∧
    bConformalWeight r 1 (Pi.single ⟨r - 1, by omega⟩ 1) = (2 * (r : ℚ) + 1) / 16 := by
  have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : (1 : ℚ) + (bDualCoxeter r : ℚ) = 2 * (r : ℚ) := by
    unfold bDualCoxeter; rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
  have hvec : bWeightVec r (Pi.single ⟨0, by omega⟩ 1) = eVec r ⟨0, by omega⟩ := by
    ext k; unfold bWeightVec; rw [Finset.sum_apply, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [Pi.smul_apply, Pi.single_eq_same, Nat.cast_one, one_smul, bFundWeight,
        show (0 : ℕ) + 1 < r by omega, ↓reduceIte, eVec, Pi.single_apply]
      by_cases hk : k = ⟨0, by omega⟩; · subst hk; simp
      · simp [hk, show ¬ k.val ≤ 0 from fun h => hk (Fin.ext (Nat.eq_zero_of_le_zero h))]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hspin : bWeightVec r (Pi.single ⟨r - 1, by omega⟩ 1) = fun _ => (1 / 2 : ℚ) := by
    ext k; unfold bWeightVec; rw [Finset.sum_apply, Finset.sum_eq_single ⟨r - 1, by omega⟩]
    · simp [bFundWeight, show ¬ (r - 1 + 1 < r) by omega]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨by unfold bConformalWeight bWeightVec; simp, ?_, ?_⟩
  · unfold bConformalWeight; simp only [Nat.cast_one, hden, hvec]
    rw [dotProduct_add, eVec_dot_eVec, dotProduct_comm, dotProduct_eVec_right]
    simp only [↓reduceIte, bTwoRho, Nat.cast_zero, mul_zero, sub_zero]; field_simp [hrQ]; ring
  · unfold bConformalWeight; simp only [Nat.cast_one, hden, hspin]
    have hnum : (fun _ : Fin r => (1 / 2 : ℚ)) ⬝ᵥ ((fun _ : Fin r => (1 / 2 : ℚ)) + bTwoRho r) =
        (r : ℚ) * (2 * (r : ℚ) + 1) / 4 := by
      simp only [dotProduct, Pi.add_apply, bTwoRho]
      have hstep : ∀ k : Fin r, (1 / 2 : ℚ) * (1 / 2 + (2 * (r : ℚ) - 2 * (k.val : ℚ) - 1)) =
          ((r : ℚ) - 1 / 4) - (k.val : ℚ) := fun k => by ring
      simp only [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sum_fin_val_rat r]; ring
    rw [hnum]; field_simp [hrQ]; ring

/-- **Exact Sugawara Central Charge of `B_r` at Level 1 (`r ≥ 2`):** `c(B_r, 1) = (2r + 1) / 2`. -/
theorem bType_level1_central_charge (r : ℕ) (hr : 2 ≤ r) :
    bCentralCharge r 1 = (2 * (r : ℚ) + 1) / 2 ∧
    bDim r = (SimpleLieType.B r hr).dim ∧ bDualCoxeter r = (SimpleLieType.B r hr).dualCoxeter := by
  refine ⟨?_, rfl, rfl⟩
  have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold bCentralCharge bDim bDualCoxeter
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast
  rw [show (1 : ℚ) + (2 * (r : ℚ) - 1) = 2 * (r : ℚ) by ring]; field_simp [hrQ]

/-- `Spin(3)_1 ≅ SU(2)_2` (`A_1` at level `k = 2` via embedding index 2). -/
def a1Level2ConformalWeight (lam : ℕ) : ℚ := ((lam : ℚ) * ((lam : ℚ) + 2)) / 16
def a1Level2CentralCharge : ℚ := (2 * (3 : ℚ)) / (2 + 2)

theorem spin3_level1_su2_level2_data :
    (∀ lam : ℕ, lam ≤ 2 ↔ lam = 0 ∨ lam = 2 ∨ lam = 1) ∧
    a1Level2ConformalWeight 0 = 0 ∧ a1Level2ConformalWeight 2 = 1 / 2 ∧
    a1Level2ConformalWeight 1 = 3 / 16 ∧ a1Level2CentralCharge = 3 / 2 := by
  refine ⟨fun lam => by omega, ?_, ?_, ?_, ?_⟩ <;> norm_num [a1Level2ConformalWeight, a1Level2CentralCharge]

/-! ### 2. Type `D_r` (`SO(2r)`, `r ≥ 2`) Root/Weight Lattice & Level-1 Classification -/

def dDim (r : ℕ) : ℕ := r * (2 * r - 1)
def dDualCoxeter (r : ℕ) : ℕ := 2 * r - 2

def dSimpleRoot (r : ℕ) (hr : 2 ≤ r) (i : Fin r) : Fin r → ℚ :=
  if h : i.val + 1 < r then eVec r i - eVec r ⟨i.val + 1, h⟩
  else eVec r ⟨r - 2, by omega⟩ + eVec r ⟨r - 1, by omega⟩

def dFundWeight (r : ℕ) (i : Fin r) : Fin r → ℚ :=
  if i.val + 2 < r then (fun k => if k.val ≤ i.val then 1 else 0)
  else if i.val + 2 = r then (fun k => if k.val + 1 = r then -(1 / 2) else 1 / 2)
  else (fun _ => 1 / 2)

/-- First-principles duality: `⟨ω_i, α_j⟩ = δ_{ij}` for all `r ≥ 2` and `i, j : Fin r`. -/
theorem dFundWeight_pairing_simpleRoot (r : ℕ) (hr : 2 ≤ r) (i j : Fin r) :
    dFundWeight r i ⬝ᵥ dSimpleRoot r hr j = if i = j then 1 else 0 := by
  have hiLt := i.isLt; have hjLt := j.isLt; unfold dSimpleRoot
  by_cases hj : j.val + 1 < r
  · rw [dif_pos hj, dotProduct_sub, dotProduct_eVec_right, dotProduct_eVec_right]; unfold dFundWeight
    by_cases hi1 : i.val + 2 < r
    · rw [if_pos hi1]
      by_cases h1 : j.val ≤ i.val <;> by_cases h2 : j.val + 1 ≤ i.val
      · simp [h1, h2, show i ≠ j from fun h => by subst h; omega]
      · simp [show i = j from Fin.ext (by omega)]
      · omega
      · simp [h1, h2, show i ≠ j from fun h => by subst h; omega]
    · by_cases hi2 : i.val + 2 = r
      · rw [if_neg hi1, if_pos hi2]
        by_cases hj2 : j.val + 2 = r
        · simp [show ¬ j.val + 1 = r by omega, show j.val + 1 + 1 = r by omega, show i = j from Fin.ext (by omega)]; norm_num
        · simp [show ¬ j.val + 1 = r by omega, show ¬ j.val + 1 + 1 = r by omega, show i ≠ j from fun h => hj2 (by subst h; exact hi2)]
      · rw [if_neg hi1, if_neg hi2]; simp [show i ≠ j from fun h => by subst h; omega]
  · rw [dif_neg hj, dotProduct_add, dotProduct_eVec_right, dotProduct_eVec_right]; unfold dFundWeight
    by_cases hi1 : i.val + 2 < r
    · rw [if_pos hi1]; simp [show ¬ r - 2 ≤ i.val by omega, show ¬ r - 1 ≤ i.val by omega, show i ≠ j from fun h => by subst h; omega]
    · by_cases hi2 : i.val + 2 = r
      · rw [if_neg hi1, if_pos hi2]; simp [show ¬ r - 2 + 1 = r by omega, show r - 1 + 1 = r by omega, show i ≠ j from fun h => by subst h; omega]
      · rw [if_neg hi1, if_neg hi2]; simp [show i = j from Fin.ext (by omega)]; norm_num

def dHighestRoot (r : ℕ) (hr : 2 ≤ r) : Fin r → ℚ := eVec r ⟨0, by omega⟩ + eVec r ⟨1, by omega⟩
def dDualKacLabel (r : ℕ) (i : Fin r) : ℕ := if i.val = 0 ∨ i.val + 2 = r ∨ i.val + 1 = r then 1 else 2

/-- Exact pairing `⟨ω_i, θ_D⟩ = a_i∨` directly from orthonormal coordinates (`r ≥ 3`). -/
theorem dFundWeight_dot_highestRoot (r : ℕ) (hr : 3 ≤ r) (i : Fin r) :
    dFundWeight r i ⬝ᵥ dHighestRoot r (by omega) = (dDualKacLabel r i : ℚ) := by
  have hiLt := i.isLt; rw [dHighestRoot, dotProduct_add, dotProduct_eVec_right, dotProduct_eVec_right]
  unfold dFundWeight dDualKacLabel
  by_cases hi1 : i.val + 2 < r
  · rw [if_pos hi1]; by_cases h0 : i.val = 0
    · simp [h0]
    · simp [show 1 ≤ i.val by omega, show ¬ (i.val = 0 ∨ i.val + 2 = r ∨ i.val + 1 = r) by omega]; norm_num
  · by_cases hi2 : i.val + 2 = r
    · rw [if_neg hi1, if_pos hi2]; simp [hi2, show ¬ (0 : ℕ) + 1 = r by omega, show ¬ (1 : ℕ) + 1 = r by omega]; norm_num
    · rw [if_neg hi1, if_neg hi2]; simp [show i.val + 1 = r by omega]; norm_num

/-- Exact dual Coxeter number identity `h∨(D_r) = 1 + ∑_i a_i∨` for all `r ≥ 3`. -/
theorem dDualCoxeter_eq_one_add_sum_kacLabels (r : ℕ) (hr : 3 ≤ r) :
    dDualCoxeter r = 1 + ∑ i : Fin r, dDualKacLabel r i := by
  have h2 : ∑ i : Fin r, (2 - dDualKacLabel r i) = 3 := by
    have hterm : ∀ i : Fin r, 2 - dDualKacLabel r i =
        (if i.val = 0 then 1 else 0) + (if i.val = r - 2 then 1 else 0) + (if i.val = r - 1 then 1 else 0) := fun i => by
      have := i.isLt; unfold dDualKacLabel; split_ifs <;> omega
    simp only [hterm, Finset.sum_add_distrib, sum_fin_val_eq r 0 (by omega),
      sum_fin_val_eq r (r - 2) (by omega), sum_fin_val_eq r (r - 1) (by omega)]
  have hts := Finset.sum_tsub_distrib Finset.univ (fun i _ => show dDualKacLabel r i ≤ 2 by unfold dDualKacLabel; split_ifs <;> omega)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hts
  unfold dDualCoxeter; omega

def dWeightVec (r : ℕ) (lam : Fin r → ℕ) : Fin r → ℚ := ∑ i : Fin r, (lam i : ℚ) • dFundWeight r i
def dTwoRho (r : ℕ) : Fin r → ℚ := fun k => 2 * ((r : ℚ) - 1 - (k.val : ℚ))

/-- First-principles Weyl vector identity: `2ρ_D = 2 ∑_i ω_i` for all `r ≥ 2`. -/
theorem dTwoRho_eq_two_sum_fundWeights (r : ℕ) (hr : 2 ≤ r) :
    dTwoRho r = (2 : ℚ) • ∑ i : Fin r, dFundWeight r i := by
  ext k; have hkLt := k.isLt; simp only [dTwoRho, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  by_cases hklast : k.val + 1 = r
  · have hterm : ∀ i : Fin r, dFundWeight r i k =
        (if i.val = r - 2 then (-(1 / 2) : ℚ) else 0) + (if i.val = r - 1 then (1 / 2 : ℚ) else 0) := fun i => by
      have hiLt := i.isLt; unfold dFundWeight
      by_cases hi1 : i.val + 2 < r
      · simp [hi1, show ¬ k.val ≤ i.val by omega, show i.val ≠ r - 2 by omega, show i.val ≠ r - 1 by omega]
      · by_cases hi2 : i.val + 2 = r
        · rw [if_neg hi1, if_pos hi2]; simp [hklast, show i.val = r - 2 by omega]; omega
        · rw [if_neg hi1, if_neg hi2]; simp [show i.val = r - 1 by omega]; omega
    simp only [hterm, Finset.sum_add_distrib, sum_fin_val_eq r (r - 2) (by omega), sum_fin_val_eq r (r - 1) (by omega)]
    rw [show (k.val : ℚ) = (r : ℚ) - 1 by rw [show k.val = r - 1 by omega, Nat.cast_sub (by omega : 1 ≤ r)]; simp]; ring
  · have hterm : ∀ i : Fin r, dFundWeight r i k =
        (if i.val < r - 2 ∧ k.val ≤ i.val then (1 : ℚ) else 0) +
        (if i.val = r - 2 then (1 / 2 : ℚ) else 0) + (if i.val = r - 1 then (1 / 2 : ℚ) else 0) := fun i => by
      have hiLt := i.isLt; unfold dFundWeight
      by_cases hi1 : i.val + 2 < r
      · by_cases hk : k.val ≤ i.val <;>
          simp [hi1, hk, show i.val < r - 2 by omega, show i.val ≠ r - 2 by omega, show i.val ≠ r - 1 by omega]
      · by_cases hi2 : i.val + 2 = r
        · rw [if_neg hi1, if_pos hi2]; simp [hklast, show i.val = r - 2 by omega]; omega
        · rw [if_neg hi1, if_neg hi2]; simp [show i.val = r - 1 by omega, show ¬ r - 1 < r - 2 by omega, show r - 1 ≠ r - 2 by omega]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_boole,
      card_fin_interval_lt r (r - 2) k.val (by omega) (by omega),
      sum_fin_val_eq r (r - 2) (by omega), sum_fin_val_eq r (r - 1) (by omega)]
    rw [Nat.cast_sub (by omega : k.val ≤ r - 2), Nat.cast_sub hr]; push_cast; ring

def dLevel (r : ℕ) (lam : Fin r → ℕ) : ℕ := ∑ i : Fin r, dDualKacLabel r i * lam i

theorem dLevel_eq_dot_highestRoot (r : ℕ) (hr : 3 ≤ r) (lam : Fin r → ℕ) :
    (dLevel r lam : ℚ) = dWeightVec r lam ⬝ᵥ dHighestRoot r (by omega) := by
  unfold dLevel dWeightVec; rw [sum_smul_dotProduct]; push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [dFundWeight_dot_highestRoot r hr i, mul_comm]

/-- **Exact Level-1 Integrable Weight Classification for `D_r` (`r ≥ 3`):**
`dLevel r lam ≤ 1 ↔ lam ∈ {0, ω₁, ω_{r-1}, ω_r}` (exactly 4 primaries: `0, v, c, s`). -/
theorem dType_level1_weights_classify (r : ℕ) (hr : 3 ≤ r) (lam : Fin r → ℕ) :
    dLevel r lam ≤ 1 ↔
      lam = 0 ∨ lam = Pi.single ⟨0, by omega⟩ 1 ∨
      lam = Pi.single ⟨r - 2, by omega⟩ 1 ∨ lam = Pi.single ⟨r - 1, by omega⟩ 1 := by
  unfold dLevel
  rw [level1_sum_le_one_iff (dDualKacLabel r) (fun i => by unfold dDualKacLabel; split_ifs <;> omega)]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact Or.inl rfl
    · have hiLt := i.isLt; unfold dDualKacLabel at hi
      by_cases h0 : i.val = 0
      · exact Or.inr (Or.inl (by rw [show i = ⟨0, by omega⟩ from Fin.ext h0]))
      · by_cases h2 : i.val + 2 = r
        · exact Or.inr (Or.inr (Or.inl (by rw [show i = ⟨r - 2, by omega⟩ from Fin.ext (by dsimp; omega)])))
        · by_cases h1 : i.val + 1 = r
          · exact Or.inr (Or.inr (Or.inr (by rw [show i = ⟨r - 1, by omega⟩ from Fin.ext (by dsimp; omega)])))
          · simp [h0, h2, h1] at hi
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨0, by omega⟩, by simp [dDualKacLabel], rfl⟩
    · exact Or.inr ⟨⟨r - 2, by omega⟩, by unfold dDualKacLabel; simp [show r - 2 + 2 = r by omega], rfl⟩
    · exact Or.inr ⟨⟨r - 1, by omega⟩, by unfold dDualKacLabel; simp [show r - 1 + 1 = r by omega], rfl⟩

def dVecDynkin (r : ℕ) (hr : 2 ≤ r) : Fin r → ℕ := if 3 ≤ r then Pi.single ⟨0, by omega⟩ 1 else fun _ => 1

theorem d2_level1_weights_classify (lam : Fin 2 → ℕ) :
    (lam 0 ≤ 1 ∧ lam 1 ≤ 1) ↔
      lam = 0 ∨ lam = dVecDynkin 2 (by omega) ∨ lam = Pi.single 0 1 ∨ lam = Pi.single 1 1 := by
  constructor
  · rintro ⟨h0, h1⟩
    interval_cases h0' : lam 0 <;> interval_cases h1' : lam 1
    · left; ext i; fin_cases i <;> simp [h0', h1']
    · right; right; right; ext i; fin_cases i <;> simp [h0', h1']
    · right; right; left; ext i; fin_cases i <;> simp [h0', h1']
    · right; left; ext i; fin_cases i <;> simp [dVecDynkin, h0', h1']
  · rintro (rfl | rfl | rfl | rfl) <;> simp [dVecDynkin]

def dConformalWeight (r k : ℕ) (lam : Fin r → ℕ) : ℚ :=
  let w := dWeightVec r lam; (w ⬝ᵥ (w + dTwoRho r)) / (2 * ((k : ℚ) + (dDualCoxeter r : ℚ)))

def dCentralCharge (r k : ℕ) : ℚ := ((k : ℚ) * (dDim r : ℚ)) / ((k : ℚ) + (dDualCoxeter r : ℚ))

lemma dWeightVec_dVecDynkin (r : ℕ) (hr : 2 ≤ r) : dWeightVec r (dVecDynkin r hr) = eVec r ⟨0, by omega⟩ := by
  ext k; unfold dWeightVec dVecDynkin
  split_ifs with h3
  · rw [Finset.sum_apply, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [Pi.smul_apply, Pi.single_eq_same, Nat.cast_one, one_smul, dFundWeight,
        show (0 : ℕ) + 2 < r by omega, ↓reduceIte, eVec, Pi.single_apply]
      by_cases hk : k = ⟨0, by omega⟩; · subst hk; simp
      · simp [hk, show ¬ k.val ≤ 0 from fun h => hk (Fin.ext (Nat.eq_zero_of_le_zero h))]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hr2 : r = 2 := by omega
    subst hr2; rw [Finset.sum_apply, Fin.sum_univ_two]; fin_cases k <;> (simp [dFundWeight, eVec]; try norm_num)

lemma dWeightVec_single (r : ℕ) (j : Fin r) : dWeightVec r (Pi.single j 1) = dFundWeight r j := by
  ext k; unfold dWeightVec; rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact Level-1 Conformal Weights of `D_r` (`r ≥ 2`):**
`h_D(0) = 0`, `h_D(v) = 1/2`, and `h_D(c) = h_D(s) = (2r) / 16 = r / 8` by exact cancellation. -/
theorem dType_level1_conformal_weights (r : ℕ) (hr : 2 ≤ r) :
    dConformalWeight r 1 0 = 0 ∧
    dConformalWeight r 1 (dVecDynkin r hr) = 1 / 2 ∧
    dConformalWeight r 1 (Pi.single ⟨r - 2, by omega⟩ 1) = (2 * (r : ℚ)) / 16 ∧
    dConformalWeight r 1 (Pi.single ⟨r - 1, by omega⟩ 1) = (2 * (r : ℚ)) / 16 := by
  have h2r1 : (2 * (r : ℚ) - 1) ≠ 0 := by have : (2 : ℚ) ≤ (r : ℚ) := Nat.ofNat_le_cast.mpr hr; linarith
  have hden : (1 : ℚ) + (dDualCoxeter r : ℚ) = 2 * (r : ℚ) - 1 := by
    unfold dDualCoxeter; rw [Nat.cast_sub (by omega : 2 ≤ 2 * r)]; push_cast; ring
  have hspin : ∀ (w : Fin r → ℚ), (∀ k : Fin r, w k * w k = 1 / 4) →
      (∀ k : Fin r, k.val + 1 < r → w k = 1 / 2) → w ⬝ᵥ (w + dTwoRho r) = (r : ℚ) * (2 * (r : ℚ) - 1) / 4 := by
    intro w hsq hhalf
    have hterm : ∀ k : Fin r, w k * (w k + dTwoRho r k) = ((r : ℚ) - 3 / 4) - (k.val : ℚ) := fun k => by
      have hkLt := k.isLt
      by_cases hkl : k.val + 1 < r
      · rw [mul_add, hsq k, hhalf k hkl]; unfold dTwoRho; ring
      · have hkQ : (k.val : ℚ) = (r : ℚ) - 1 := by rw [show k.val = r - 1 by omega, Nat.cast_sub (by omega : 1 ≤ r)]; simp
        rw [mul_add, hsq k]; unfold dTwoRho; rw [hkQ]; ring
    simp only [dotProduct, Pi.add_apply, hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_fin_val_rat r]; ring
  refine ⟨by unfold dConformalWeight dWeightVec; simp, ?_, ?_, ?_⟩
  · unfold dConformalWeight; simp only [Nat.cast_one, hden, dWeightVec_dVecDynkin r hr]
    rw [dotProduct_add, eVec_dot_eVec, dotProduct_comm, dotProduct_eVec_right]
    simp only [↓reduceIte, dTwoRho, Nat.cast_zero, sub_zero]; field_simp [h2r1]; ring
  · unfold dConformalWeight; simp only [Nat.cast_one, hden, dWeightVec_single]
    rw [hspin _
      (fun k => by unfold dFundWeight; rw [if_neg (show ¬ (r - 2 + 2 < r) by omega), if_pos (show r - 2 + 2 = r by omega)]; split_ifs <;> norm_num)
      (fun k hk => by unfold dFundWeight; rw [if_neg (show ¬ (r - 2 + 2 < r) by omega), if_pos (show r - 2 + 2 = r by omega)]; simp [show ¬ k.val + 1 = r by omega])]
    rw [div_div, show (4 : ℚ) * (2 * (2 * (r : ℚ) - 1)) = 8 * (2 * (r : ℚ) - 1) by ring, mul_div_mul_right _ _ h2r1]; ring
  · unfold dConformalWeight; simp only [Nat.cast_one, hden, dWeightVec_single]
    rw [hspin _
      (fun k => by unfold dFundWeight; rw [if_neg (show ¬ (r - 1 + 2 < r) by omega), if_neg (show ¬ (r - 1 + 2 = r) by omega)]; norm_num)
      (fun k _ => by unfold dFundWeight; rw [if_neg (show ¬ (r - 1 + 2 < r) by omega), if_neg (show ¬ (r - 1 + 2 = r) by omega)])]
    rw [div_div, show (4 : ℚ) * (2 * (2 * (r : ℚ) - 1)) = 8 * (2 * (r : ℚ) - 1) by ring, mul_div_mul_right _ _ h2r1]; ring

/-- **Exact Sugawara Central Charge of `D_r` at Level 1 (`r ≥ 2`):** `c(D_r, 1) = (2r) / 2 = r`. -/
theorem dType_level1_central_charge (r : ℕ) (hr : 2 ≤ r) :
    dCentralCharge r 1 = (2 * (r : ℚ)) / 2 ∧
    (∀ hr4 : 4 ≤ r, dDim r = (SimpleLieType.D r hr4).dim ∧ dDualCoxeter r = (SimpleLieType.D r hr4).dualCoxeter) := by
  refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩
  have h2r1 : (2 * (r : ℚ) - 1) ≠ 0 := by have : (2 : ℚ) ≤ (r : ℚ) := Nat.ofNat_le_cast.mpr hr; linarith
  unfold dCentralCharge dDim dDualCoxeter
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_sub (by omega : 2 ≤ 2 * r)]; push_cast
  rw [show (1 : ℚ) + (2 * (r : ℚ) - 2) = 2 * (r : ℚ) - 1 by ring, one_mul, mul_div_cancel_right₀ _ h2r1]; ring

end EverythingIsALie.TQFT.SpinNLevelOne
