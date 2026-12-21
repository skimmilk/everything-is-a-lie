/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.ComplexRootSystemBase

/-!
# Orthonormal Real Basis `e7RealU133`, Unitary Witt Matrix `e7WittU133`, and 126 Root Weights

Builds the structural foundation for the 133D Witt diagonalization of `𝔢₇(ℂ)`:
1. Explicit integer root weights `e7PairWt : E7PairIdx → (Fin 7 → ℤ)` and
   `e7Wt133Int : Fin 133 → (Fin 7 → ℤ)`, proving `(Finset.univ.image e7Wt133Int).erase 0 = CompactE7.e7Roots`.
2. Orthonormal real basis `e7RealB : E7RealIdx → E7ParamR`, real orthogonal matrix
   `e7RealU133` (`e7RealU133ᵀ * e7RealU133 = 1`), block unitary `e7BlockU133`, and full
   `133 × 133` complex unitary Witt matrix `e7WittU133` (`e7WittU133ᴴ * e7WittU133 = 1`,
   `e7WittU133 * e7WittU133ᴴ = 1`).
-/

namespace EverythingIsALie.CompactLie.E7Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group
open EverythingIsALie.CompactLie.E7Weyl EverythingIsALie.CompactLie.E7Lie

/-! ### 1. Exact Integer Weights `e7Wt133Int` for the `7 + 63 × 2` Decomposition -/

/-- Index type for the 63 root pairs: `9` in `su(3)³`, `27` in `ℂ³⊗ℂ³⊗ℂ³`, and `27` in `TriC`. -/
abbrev E7PairIdx := Fin 9 ⊕ (Fin 3 × Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3 × Fin 3)
/-- Index type for the 133 real orthonormal basis vectors: `7` Cartan + `63 × 2` root pairs. -/
abbrev E7RealIdx := Fin 7 ⊕ (E7PairIdx × Fin 2)

/-- Computable equivalence `E7PairIdx ≃ Fin 63`. -/
def e7PairEquiv : E7PairIdx ≃ Fin 63 :=
  let e27 : (Fin 3 × Fin 3 × Fin 3) ≃ Fin 27 :=
    ((Equiv.refl (Fin 3)).prodCongr finProdFinEquiv).trans finProdFinEquiv
  (Equiv.sumCongr (Equiv.refl (Fin 9))
    ((Equiv.sumCongr e27 e27).trans finSumFinEquiv)).trans finSumFinEquiv

/-- Computable equivalence `E7RealIdx ≃ Fin 133`. -/
def e7Idx133 : E7RealIdx ≃ Fin 133 :=
  (Equiv.sumCongr (Equiv.refl (Fin 7))
    ((e7PairEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Exact `3×`-scaled integer fundamental-weight vectors for `e7CartanA, B, C` and `e7AngleToU1`. -/
def e7A3 : Fin 3 → (Fin 7 → ℤ) :=
  ![![0, 1, 1, 0, 0, -1, -1], ![0, -2, 1, 0, 0, -1, 2], ![0, 1, -2, 0, 0, 2, -1]]
def e7B3 : Fin 3 → (Fin 7 → ℤ) :=
  ![![-3, 1, 1, 0, 0, -1, 1], ![0, -2, 1, 0, 0, 2, -2], ![3, 1, -2, 0, 0, -1, 1]]
def e7C3 : Fin 3 → (Fin 7 → ℤ) :=
  ![![0, -2, -2, 3, 0, -1, 0], ![0, 1, 1, -3, 3, -1, 0], ![0, 1, 1, 0, -3, 2, 0]]
def e7U3 : Fin 7 → ℤ := ![0, 0, 0, 0, 0, 0, -1]

/-- Exact integer root weight `e7PairWt p : Fin 7 → ℤ` for each of the 63 root pairs. -/
def e7PairWt : E7PairIdx → (Fin 7 → ℤ)
  | Sum.inl 0 => fun k => (e7A3 0 k - e7A3 1 k) / 3
  | Sum.inl 1 => fun k => (e7A3 0 k - e7A3 2 k) / 3
  | Sum.inl 2 => fun k => (e7A3 1 k - e7A3 2 k) / 3
  | Sum.inl 3 => fun k => (e7B3 0 k - e7B3 1 k) / 3
  | Sum.inl 4 => fun k => (e7B3 0 k - e7B3 2 k) / 3
  | Sum.inl 5 => fun k => (e7B3 1 k - e7B3 2 k) / 3
  | Sum.inl 6 => fun k => (e7C3 0 k - e7C3 1 k) / 3
  | Sum.inl 7 => fun k => (e7C3 0 k - e7C3 2 k) / 3
  | Sum.inl 8 => fun k => (e7C3 1 k - e7C3 2 k) / 3
  | Sum.inr (Sum.inl (a, b, c)) => fun k => (e7A3 a k + e7B3 b k + e7C3 c k) / 3
  | Sum.inr (Sum.inr (0, i, j)) => fun k => (e7A3 i k - e7B3 j k - 2 * e7U3 k) / 3
  | Sum.inr (Sum.inr (1, i, j)) => fun k => (e7B3 i k - e7C3 j k - 2 * e7U3 k) / 3
  | Sum.inr (Sum.inr (2, i, j)) => fun k => (e7C3 i k - e7A3 j k - 2 * e7U3 k) / 3

/-- Exact weight `e7Wt133Int k : Fin 7 → ℤ` on all 133 Witt basis coordinates. -/
def e7Wt133Int (k : Fin 133) : Fin 7 → ℤ :=
  match e7Idx133.symm k with
  | Sum.inl _ => 0
  | Sum.inr (p, s) => if s = 0 then e7PairWt p else -e7PairWt p

private lemma e7PairWt_norm4 (p : E7PairIdx) : e7PairWt p ⬝ᵥ (CompactE7.e7Gram *ᵥ e7PairWt p) = 4 := by
  revert p; decide

lemma e7PairWt_mem_roots (p : E7PairIdx) : e7PairWt p ∈ CompactE7.e7Roots :=
  CompactE7.e7_mem_roots_of_norm4 (e7PairWt_norm4 p)

lemma e7PairWt_ne_zero (p : E7PairIdx) : e7PairWt p ≠ 0 := by
  intro h; have h4 := e7PairWt_norm4 p; rw [h, Matrix.mulVec_zero, dotProduct_zero] at h4; norm_num at h4

private lemma e7_cov_roots0 : ∀ a ∈ e6RootsList,
    (∃ n : Fin 9, ∀ k : Fin 7, e7PairWt (Sum.inl n) k = e7FromE6Q a 0 k) ∨
    (∃ n : Fin 9, ∀ k : Fin 7, -e7PairWt (Sum.inl n) k = e7FromE6Q a 0 k) ∨
    (∃ i j l : Fin 3, ∀ k : Fin 7, e7PairWt (Sum.inr (Sum.inl (i, j, l))) k = e7FromE6Q a 0 k) ∨
    (∃ i j l : Fin 3, ∀ k : Fin 7, -e7PairWt (Sum.inr (Sum.inl (i, j, l))) k = e7FromE6Q a 0 k) := by
  decide

private lemma e7_cov_rootsP2 : ∀ x ∈ e6Weights27List,
    ∃ m i j : Fin 3, ∀ k : Fin 7, e7PairWt (Sum.inr (Sum.inr (m, i, j))) k = e7FromE6Q x 2 k := by
  decide

private lemma e7_cov_rootsM2 : ∀ x ∈ e6Weights27List,
    ∃ m i j : Fin 3, ∀ k : Fin 7, -e7PairWt (Sum.inr (Sum.inr (m, i, j))) k = e7FromE6Q (-x) (-2) k := by
  decide

lemma e7Wt133Int_mem_roots_of_ne_zero {k : Fin 133} (hk : e7Wt133Int k ≠ 0) :
    e7Wt133Int k ∈ CompactE7.e7Roots := by
  unfold e7Wt133Int at hk ⊢
  generalize e7Idx133.symm k = x at hk ⊢
  rcases x with _ | ⟨p, s⟩
  · exact absurd rfl hk
  · by_cases hs : s = 0
    · simp only [hs, ↓reduceIte]; exact e7PairWt_mem_roots p
    · simp only [hs, ↓reduceIte]
      exact CompactE7.e7_mem_roots_of_norm4 (by simpa [Matrix.mulVec_neg] using e7PairWt_norm4 p)

/-- Exact identification of the 126 nonzero weights of `e7Wt133Int` with `CompactE7.e7Roots`. -/
theorem e7Wt133Int_image_erase_zero :
    (Finset.univ.image e7Wt133Int).erase 0 = CompactE7.e7Roots := by
  ext c; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, k, rfl⟩; exact e7Wt133Int_mem_roots_of_ne_zero hne
  · intro hc
    have hne : c ≠ 0 := fun h0 => by
      have h4 := (CompactE7.e7_root_and_weight_cards.2.2.2.2.2.2.1 c hc).1
      rw [h0, Matrix.mulVec_zero, dotProduct_zero] at h4; norm_num at h4
    refine ⟨hne, ?_⟩
    rw [CompactE7.e7Roots, List.mem_toFinset, e7RootsList] at hc
    rcases List.mem_append.mp hc with h0p | hm
    · rcases List.mem_append.mp h0p with h0 | hp
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h0
        rcases e7_cov_roots0 a ha with ⟨n, hn⟩ | ⟨n, hn⟩ | ⟨i, j, l, h⟩ | ⟨i, j, l, h⟩
        · exact ⟨e7Idx133 (Sum.inr (Sum.inl n, 0)), by simp only [e7Wt133Int, Equiv.symm_apply_apply, ↓reduceIte]; exact funext hn⟩
        · exact ⟨e7Idx133 (Sum.inr (Sum.inl n, 1)), by simp [e7Wt133Int]; exact funext hn⟩
        · exact ⟨e7Idx133 (Sum.inr (Sum.inr (Sum.inl (i, j, l)), 0)), by simp [e7Wt133Int]; exact funext h⟩
        · exact ⟨e7Idx133 (Sum.inr (Sum.inr (Sum.inl (i, j, l)), 1)), by simp [e7Wt133Int]; exact funext h⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        obtain ⟨m, i, j, h⟩ := e7_cov_rootsP2 x hx
        exact ⟨e7Idx133 (Sum.inr (Sum.inr (Sum.inr (m, i, j)), 0)), by simp [e7Wt133Int]; exact funext h⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      obtain ⟨m, i, j, h⟩ := e7_cov_rootsM2 x hx
      exact ⟨e7Idx133 (Sum.inr (Sum.inr (Sum.inr (m, i, j)), 1)), by simp [e7Wt133Int]; exact funext h⟩

noncomputable section

/-! ### 2. Orthonormal Real Basis `e7RealB`, Orthogonal `e7RealU133`, and Unitary `e7WittU133` -/

def su3DiagB0 : SU3Alg := su3DiagAlg ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0] (by simp)
def su3DiagB1 : SU3Alg := su3DiagAlg ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -(2 / Real.sqrt 6)] (by simp; ring)

def su3OffB (r c : Fin 3) (hrc : r < c) (s : Fin 2) : SU3Alg :=
  let t : ℝ := 1 / Real.sqrt 2
  ⟨Matrix.of fun i j => if i = r ∧ j = c then (if s = 0 then (t : ℂ) else (t : ℂ) * Complex.I)
     else if i = c ∧ j = r then (if s = 0 then -(t : ℂ) else (t : ℂ) * Complex.I) else 0,
   ⟨by ext i j; by_cases h1 : i = r ∧ j = c
       · rcases h1 with ⟨rfl, rfl⟩; fin_cases s <;> simp [Matrix.conjTranspose_apply, (ne_of_lt hrc).symm]
       · by_cases h2 : i = c ∧ j = r
         · rcases h2 with ⟨rfl, rfl⟩; fin_cases s <;> simp [Matrix.conjTranspose_apply, ne_of_lt hrc, (ne_of_lt hrc).symm]
         · have h3 : ¬(j = r ∧ i = c) := fun h => h2 ⟨h.2, h.1⟩
           have h4 : ¬(j = c ∧ i = r) := fun h => h1 ⟨h.2, h.1⟩
           simp [Matrix.conjTranspose_apply, h1, h2, h3, h4],
    by have h0 (i : Fin 3) : ¬(i = r ∧ i = c) ∧ ¬(i = c ∧ i = r) :=
         ⟨fun h => ne_of_lt hrc (h.1.symm.trans h.2), fun h => ne_of_lt hrc (h.2.symm.trans h.1)⟩
       simp [Matrix.trace, Matrix.diag_apply, h0]⟩⟩

def tenB (abc : Fin 3 × Fin 3 × Fin 3) (s : Fin 2) : TriTensorC :=
  fun a b c => if (a, b, c) = abc then
    (if s = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) else 0

def triB (mij : Fin 3 × Fin 3 × Fin 3) (s : Fin 2) : TriC :=
  (Matrix.of fun i j => tenB mij s 0 i j, Matrix.of fun i j => tenB mij s 1 i j, Matrix.of fun i j => tenB mij s 2 i j)

def e7CartanRealB : Fin 7 → E7ParamR
  | 0 => ((su3DiagB0, 0, 0, 0), 0, 0) | 1 => ((su3DiagB1, 0, 0, 0), 0, 0)
  | 2 => ((0, su3DiagB0, 0, 0), 0, 0) | 3 => ((0, su3DiagB1, 0, 0), 0, 0)
  | 4 => ((0, 0, su3DiagB0, 0), 0, 0) | 5 => ((0, 0, su3DiagB1, 0), 0, 0)
  | 6 => ((0, 0, 0, 0), 1 / Real.sqrt 6, 0)

def e7PairRealB (p : E7PairIdx) (s : Fin 2) : E7ParamR :=
  match p with
  | Sum.inl 0 => ((su3OffB 0 1 (by decide) s, 0, 0, 0), 0, 0)
  | Sum.inl 1 => ((su3OffB 0 2 (by decide) s, 0, 0, 0), 0, 0)
  | Sum.inl 2 => ((su3OffB 1 2 (by decide) s, 0, 0, 0), 0, 0)
  | Sum.inl 3 => ((0, su3OffB 0 1 (by decide) s, 0, 0), 0, 0)
  | Sum.inl 4 => ((0, su3OffB 0 2 (by decide) s, 0, 0), 0, 0)
  | Sum.inl 5 => ((0, su3OffB 1 2 (by decide) s, 0, 0), 0, 0)
  | Sum.inl 6 => ((0, 0, su3OffB 0 1 (by decide) s, 0), 0, 0)
  | Sum.inl 7 => ((0, 0, su3OffB 0 2 (by decide) s, 0), 0, 0)
  | Sum.inl 8 => ((0, 0, su3OffB 1 2 (by decide) s, 0), 0, 0)
  | Sum.inr (Sum.inl abc) => ((0, 0, 0, tenB abc s), 0, 0)
  | Sum.inr (Sum.inr mij) => ((0, 0, 0, 0), 0, triB mij s)

/-- Orthonormal real basis `e7RealB : E7RealIdx → E7ParamR` for `E7LieAlg`. -/
def e7RealB : E7RealIdx → E7ParamR
  | Sum.inl k => e7CartanRealB k
  | Sum.inr (p, s) => e7PairRealB p s

private lemma tr_star_mul_re' (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    (Aᴴ * B).trace.re = ∑ i : Fin 3, ∑ j : Fin 3, (star (A i j) * B i j).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  exact Finset.sum_comm

private lemma su3Diag_orth :
    ((su3DiagB0.1ᴴ * su3DiagB0.1).trace.re = 1) ∧ ((su3DiagB1.1ᴴ * su3DiagB1.1).trace.re = 1) ∧
    ((su3DiagB0.1ᴴ * su3DiagB1.1).trace.re = 0) ∧ ((su3DiagB1.1ᴴ * su3DiagB0.1).trace.re = 0) := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h6 : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = 1 / 6 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hd (a b : Fin 3 → ℝ) (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0) :
      ((su3DiagAlg a ha).1ᴴ * (su3DiagAlg b hb).1).trace.re = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    simp only [su3DiagAlg, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_three, Pi.star_apply, Complex.star_def, Complex.add_re]
    simp only [show ∀ (x y : ℝ), (starRingEnd ℂ ((x : ℂ) * Complex.I) * ((y : ℂ) * Complex.I)).re = x * y from fun x y => by simp [Complex.conj_I]]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [su3DiagB0, hd]; simp [div_eq_mul_inv, h2]; norm_num
  · rw [su3DiagB1, hd]; simp [div_eq_mul_inv, mul_assoc, mul_left_comm, h6]; norm_num
  · rw [su3DiagB0, su3DiagB1, hd]; simp
  · rw [su3DiagB1, su3DiagB0, hd]; simp

private lemma tr_su3Diag_offB (a : Fin 3 → ℝ) (ha : a 0 + a 1 + a 2 = 0)
    (r c : Fin 3) (hrc : r < c) (s : Fin 2) :
    ((su3DiagAlg a ha).1ᴴ * (su3OffB r c hrc s).1).trace.re = 0 ∧
    ((su3OffB r c hrc s).1ᴴ * (su3DiagAlg a ha).1).trace.re = 0 := by
  have h0 (i : Fin 3) : ¬(i = r ∧ i = c) ∧ ¬(i = c ∧ i = r) :=
    ⟨fun h => ne_of_lt hrc (h.1.symm.trans h.2), fun h => ne_of_lt hrc (h.2.symm.trans h.1)⟩
  constructor
  · rw [tr_star_mul_re']; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j; · subst hij; simp [su3OffB, h0]
    · simp [su3DiagAlg, hij]
  · rw [tr_star_mul_re']; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j; · subst hij; simp [su3OffB, h0]
    · simp [su3DiagAlg, hij]

private lemma tr_su3OffB_orth (r₁ c₁ : Fin 3) (h₁ : r₁ < c₁) (s₁ : Fin 2)
    (r₂ c₂ : Fin 3) (h₂ : r₂ < c₂) (s₂ : Fin 2) :
    ((su3OffB r₁ c₁ h₁ s₁).1ᴴ * (su3OffB r₂ c₂ h₂ s₂).1).trace.re =
      if r₁ = r₂ ∧ c₁ = c₂ ∧ s₁ = s₂ then 1 else 0 := by
  rw [tr_star_mul_re']
  have hsum : ∀ f : Fin 3 → Fin 3 → ℝ,
      (∀ i j, ¬(i = r₁ ∧ j = c₁) → ¬(i = c₁ ∧ j = r₁) → f i j = 0) →
      ∑ i : Fin 3, ∑ j : Fin 3, f i j = f r₁ c₁ + f c₁ r₁ := fun f hf => by
    rw [Finset.sum_eq_add r₁ c₁ (ne_of_lt h₁) (fun i _ hi => Finset.sum_eq_zero fun j _ => hf i j (fun h => hi.1 h.1) (fun h => hi.2 h.1))
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single c₁ (fun j _ hj => hf r₁ j (fun h => hj h.2) (fun h => ne_of_lt h₁ h.1)) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single r₁ (fun j _ hj => hf c₁ j (fun h => (ne_of_lt h₁).symm h.1) (fun h => hj h.2)) (fun h => absurd (Finset.mem_univ _) h)]
  rw [hsum _ fun i j hA hB => by simp [su3OffB, hA, hB]]
  have hne1 : ¬(c₁ = r₁ ∧ r₁ = c₁) := fun h => (ne_of_lt h₁).symm h.1
  by_cases hrc : r₁ = r₂ ∧ c₁ = c₂
  · rcases hrc with ⟨rfl, rfl⟩
    fin_cases s₁ <;> fin_cases s₂ <;> (simp [su3OffB, hne1]; try nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
  · have hnB : ¬(r₁ = c₂ ∧ c₁ = r₂) := fun h => not_lt.mpr (le_of_lt h₁) (h.1 ▸ h.2 ▸ h₂)
    have hnC : ¬(c₁ = r₂ ∧ r₁ = c₂) := fun h => not_lt.mpr (le_of_lt h₁) (h.1 ▸ h.2 ▸ h₂)
    have hnD : ¬(c₁ = c₂ ∧ r₁ = r₂) := fun h => hrc ⟨h.2, h.1⟩
    simp [su3OffB, hrc, hnB, hnC, hnD]; exact fun h1 h2 _ => hrc ⟨h1, h2⟩

private lemma tenB_orth (p₁ p₂ : Fin 3 × Fin 3 × Fin 3) (s₁ s₂ : Fin 2) :
    2 * ∑ a, ∑ b, ∑ c, (star (tenB p₁ s₁ a b c) * tenB p₂ s₂ a b c).re = if p₁ = p₂ ∧ s₁ = s₂ then 1 else 0 := by
  have h2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rcases p₁ with ⟨a1, b1, c1⟩; rcases p₂ with ⟨a2, b2, c2⟩
  rw [Finset.sum_eq_single a1, Finset.sum_eq_single b1, Finset.sum_eq_single c1]
  · by_cases h1 : (a1, b1, c1) = (a2, b2, c2)
    · rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
      fin_cases s₁ <;> fin_cases s₂ <;> (simp [tenB, h2]; try norm_num)
    · simp [tenB, h1]
  · intro c _ hc; simp [tenB, hc]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; exact Finset.sum_eq_zero fun c _ => by simp [tenB, hb]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [tenB, ha]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma triB_orth (p₁ p₂ : Fin 3 × Fin 3 × Fin 3) (s₁ s₂ : Fin 2) :
    2 * (((triB p₁ s₁).1ᴴ * (triB p₂ s₂).1).trace.re + ((triB p₁ s₁).2.1ᴴ * (triB p₂ s₂).2.1).trace.re +
      ((triB p₁ s₁).2.2ᴴ * (triB p₂ s₂).2.2).trace.re) = if p₁ = p₂ ∧ s₁ = s₂ then 1 else 0 := by
  rw [tr_star_mul_re', tr_star_mul_re', tr_star_mul_re', ← tenB_orth p₁ p₂ s₁ s₂]
  congr 1; conv_rhs => rw [Fin.sum_univ_three]
  simp only [triB, Matrix.of_apply]

private lemma e7Cartan_pairInl_orth (k : Fin 7) (q : Fin 9) (t : Fin 2) :
    e7ParamInner (e7CartanRealB k) (e7PairRealB (Sum.inl q) t) = 0 ∧
    e7ParamInner (e7PairRealB (Sum.inl q) t) (e7CartanRealB k) = 0 := by
  have hdo0 (r c : Fin 3) (hrc : r < c) : ((su3DiagB0.1ᴴ * (su3OffB r c hrc t).1).trace.re = 0) ∧
      (((su3OffB r c hrc t).1ᴴ * su3DiagB0.1).trace.re = 0) := tr_su3Diag_offB _ _ r c hrc t
  have hdo1 (r c : Fin 3) (hrc : r < c) : ((su3DiagB1.1ᴴ * (su3OffB r c hrc t).1).trace.re = 0) ∧
      (((su3OffB r c hrc t).1ᴴ * su3DiagB1.1).trace.re = 0) := tr_su3Diag_offB _ _ r c hrc t
  fin_cases k <;> fin_cases q <;>
    simp [e7CartanRealB, e7PairRealB, e7ParamInner, hdo0, hdo1]

private lemma e7PairRealB_inl_orth (p q : Fin 9) (s t : Fin 2) :
    e7ParamInner (e7PairRealB (Sum.inl p) s) (e7PairRealB (Sum.inl q) t) = if p = q ∧ s = t then 1 else 0 := by
  fin_cases p <;> fin_cases q <;>
    simp [e7PairRealB, e7ParamInner, tr_su3OffB_orth]

private lemma e7RealB_orth (k l : E7RealIdx) : e7ParamInner (e7RealB k) (e7RealB l) = if k = l then 1 else 0 := by
  have h6 : 6 * ((Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rcases k with k | ⟨p, s⟩ <;> rcases l with l | ⟨q, t⟩
  · fin_cases k <;> fin_cases l <;> simp [e7RealB, e7CartanRealB, e7ParamInner, su3Diag_orth, h6]
  · rcases q with q | q | q
    · simpa [e7RealB] using (e7Cartan_pairInl_orth k q t).1
    · fin_cases k <;> simp [e7RealB, e7CartanRealB, e7PairRealB, e7ParamInner]
    · fin_cases k <;> simp [e7RealB, e7CartanRealB, e7PairRealB, e7ParamInner]
  · rcases p with p | p | p
    · simpa [e7RealB] using (e7Cartan_pairInl_orth l p s).2
    · fin_cases l <;> simp [e7RealB, e7CartanRealB, e7PairRealB, e7ParamInner]
    · fin_cases l <;> simp [e7RealB, e7CartanRealB, e7PairRealB, e7ParamInner]
  · rcases p with p | p | p <;> rcases q with q | q | q
    · simpa [e7RealB] using e7PairRealB_inl_orth p q s t
    · fin_cases p <;> simp [e7RealB, e7PairRealB, e7ParamInner]
    · fin_cases p <;> simp [e7RealB, e7PairRealB, e7ParamInner]
    · fin_cases q <;> simp [e7RealB, e7PairRealB, e7ParamInner]
    · simp only [e7RealB, e7PairRealB, e7ParamInner, ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero,
        Matrix.conjTranspose_zero, Matrix.trace_zero, Complex.zero_re,
        mul_zero, add_zero, zero_add, tenB_orth, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
    · simp [e7RealB, e7PairRealB, e7ParamInner]
    · fin_cases q <;> simp [e7RealB, e7PairRealB, e7ParamInner]
    · simp [e7RealB, e7PairRealB, e7ParamInner]
    · simp [e7RealB, e7PairRealB, e7ParamInner, triB_orth]

/-- Real orthogonal `133 × 133` matrix with columns `e7Coord (e7ParamMap (e7RealB (e7Idx133.symm j)))`. -/
def e7RealU133 : Mat133R :=
  Matrix.of fun i j => e7Coord (e7ParamMap (e7RealB (e7Idx133.symm j))) i

lemma e7RealU133_transpose_mul : e7RealU133ᵀ * e7RealU133 = 1 := by
  ext j₁ j₂
  have hdot : (e7RealU133ᵀ * e7RealU133) j₁ j₂ =
      dotProduct (e7Coord (e7ParamMap (e7RealB (e7Idx133.symm j₁)))) (e7Coord (e7ParamMap (e7RealB (e7Idx133.symm j₂)))) := rfl
  rw [hdot, dotProduct_e7Coord, e7Inner_param, e7RealB_orth]
  simp [Matrix.one_apply, e7Idx133.symm.injective.eq_iff]

/-- Block unitary `I₇ ⊕ 63 · U₂` mapping real pairs `(e₀, e₁)` to Witt eigenvectors. -/
def e7BlockU133 : Mat133C :=
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  Matrix.of fun i j =>
    match e7Idx133.symm i, e7Idx133.symm j with
    | Sum.inl k₁, Sum.inl k₂ => if k₁ = k₂ then 1 else 0
    | Sum.inr (p₁, s₁), Sum.inr (p₂, s₂) =>
        if p₁ = p₂ then
          if s₁ = 0 then s else if s₂ = 0 then -s * Complex.I else s * Complex.I
        else 0
    | _, _ => 0

lemma e7BlockU133_conjTranspose_mul : e7BlockU133ᴴ * e7BlockU133 = 1 := by
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp e7Idx133]
  simp only [e7BlockU133, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.symm_apply_apply,
    Fintype.sum_sum_type, Matrix.one_apply]
  rcases hi : e7Idx133.symm i with k₁ | ⟨p₁, s₁⟩ <;> rcases hj : e7Idx133.symm j with k₂ | ⟨p₂, s₂⟩
  · have hsum2 : ∑ _ : E7PairIdx × Fin 2, star (0 : ℂ) * 0 = 0 := by simp
    rw [hsum2, add_zero]
    have hij : i = j ↔ k₁ = k₂ := by rw [← e7Idx133.symm.injective.eq_iff, hi, hj]; simp
    simp only [hij]; by_cases h : k₁ = k₂ <;> simp [h, eq_comm]
  · have hij : i ≠ j := fun h => by rw [h, hj] at hi; exact Sum.inl_ne_inr hi.symm
    simp [hij]
  · have hij : i ≠ j := fun h => by rw [h, hj] at hi; exact Sum.inl_ne_inr hi
    simp [hij]
  · have hsum1 : ∑ _ : Fin 7, star (0 : ℂ) * 0 = 0 := by simp
    rw [hsum1, zero_add]
    have hij : i = j ↔ p₁ = p₂ ∧ s₁ = s₂ := by rw [← e7Idx133.symm.injective.eq_iff, hi, hj]; simp
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p₁ (fun p _ hp => by simp [hp]) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hp : p₁ = p₂
    · subst hp; simp only [hij, true_and, ↓reduceIte, Fin.sum_univ_two]
      fin_cases s₁ <;> fin_cases s₂ <;> (simp [Complex.conj_I]; ring_nf; simp [Complex.I_sq, hs2]; try norm_num)
    · simp [hij, hp]

/-- **133D Complex Unitary Witt Basis Matrix `e7WittU133` for `𝔢₇(ℂ)`.** -/
def e7WittU133 : Mat133C := e7RealU133.map Complex.ofReal * e7BlockU133

theorem e7WittU133_conjTranspose_mul : e7WittU133ᴴ * e7WittU133 = 1 := by
  have hR : (e7RealU133.map Complex.ofReal)ᴴ * e7RealU133.map Complex.ofReal = 1 := by
    have heq : (e7RealU133.map Complex.ofReal)ᴴ * e7RealU133.map Complex.ofReal = (e7RealU133ᵀ * e7RealU133).map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq, e7RealU133_transpose_mul]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e7WittU133, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (e7RealU133.map Complex.ofReal),
    hR, Matrix.one_mul, e7BlockU133_conjTranspose_mul]

theorem e7WittU133_mul_conjTranspose : e7WittU133 * e7WittU133ᴴ = 1 :=
  mul_eq_one_comm.mp e7WittU133_conjTranspose_mul

end
end EverythingIsALie.CompactLie.E7Haar
