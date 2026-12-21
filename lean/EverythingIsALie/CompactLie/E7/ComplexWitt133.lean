/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.ComplexWitt133Base

/-!
# Simultaneous 133D Unitary Diagonalization of `ad (e7CartanC)` and `e7AdO133 (e7TorusAngle ψ)`

Builds on `E7ComplexWitt133Base` to prove that `e7WittU133` simultaneously diagonalizes:
1. `ad (e7CartanH v)` for all `v : Fin 7 → ℂ` (`e7StdLie133_cartanH`), with eigenvalues
   `(fun i => (e7Wt133Int k i : ℂ)) ⬝ᵥ v`;
2. `e7AdO133 (e7TorusAngle ψ)` for all `ψ : Fin 7 → ℝ` (`e7StdMat133_torus`), with eigenvalues
   `torusChar 7 (e7Wt133Int k) ψ`.
-/

namespace EverythingIsALie.CompactLie.E7Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group
open EverythingIsALie.CompactLie.E7Weyl EverythingIsALie.CompactLie.E7Lie
noncomputable section

private lemma e7CartanA_eq (ψ : Fin 7 → ℝ) (i : Fin 3) :
    e7CartanA ψ i = (1 / 3 : ℝ) * ∑ k : Fin 7, (e7A3 i k : ℝ) * ψ k := by
  fin_cases i <;> simp [e7CartanA, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, e7A3, Fin.sum_univ_seven] <;> ring

private lemma e7CartanB_eq (ψ : Fin 7 → ℝ) (i : Fin 3) :
    e7CartanB ψ i = (1 / 3 : ℝ) * ∑ k : Fin 7, (e7B3 i k : ℝ) * ψ k := by
  fin_cases i <;> simp [e7CartanB, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, e7B3, Fin.sum_univ_seven] <;> ring

private lemma e7CartanC_eq (ψ : Fin 7 → ℝ) (i : Fin 3) :
    CompactE7Lie.e7CartanC ψ i = (1 / 3 : ℝ) * ∑ k : Fin 7, (e7C3 i k : ℝ) * ψ k := by
  fin_cases i <;> simp [CompactE7Lie.e7CartanC, e6TriC, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, e7C3, Fin.sum_univ_seven] <;> ring

private lemma e7AngleToU1_eq (ψ : Fin 7 → ℝ) :
    e7AngleToU1 ψ = (1 / 3 : ℝ) * ∑ k : Fin 7, (e7U3 k : ℝ) * ψ k := by
  simp [e7AngleToU1, e7U3, Fin.sum_univ_seven]; ring

private lemma e7CartanBracketParam_realB_cartan (ψ : Fin 7 → ℝ) (k : Fin 7) :
    e7CartanBracketParam ψ (e7CartanRealB k) = 0 := by
  have hdiag (d a : Fin 3 → ℝ) (ha : a 0 + a 1 + a 2 = 0) : su3CartanBr d (su3DiagAlg a ha) = 0 :=
    Subtype.ext <| by ext i j; by_cases h : i = j <;> simp [su3CartanBr, su3DiagAlg, h]
  have h0 (d : Fin 3 → ℝ) : su3CartanBr d 0 = 0 := Subtype.ext <| by ext i j; simp [su3CartanBr]
  have hzM : (Matrix.of fun _ _ : Fin 3 => (0 : ℂ)) = 0 := rfl
  have hzT : (fun _ _ _ : Fin 3 => (0 : ℂ)) = (0 : TriTensorC) := rfl
  fin_cases k <;>
    exact Prod.ext (Prod.ext (by simp [e7CartanRealB, e7CartanBracketParam, su3DiagB0, su3DiagB1, hdiag, h0])
      (Prod.ext (by simp [e7CartanRealB, e7CartanBracketParam, su3DiagB0, su3DiagB1, hdiag, h0])
        (Prod.ext (by simp [e7CartanRealB, e7CartanBracketParam, su3DiagB0, su3DiagB1, hdiag, h0])
          (by simp [e7CartanRealB, e7CartanBracketParam, hzT]))))
      (Prod.ext rfl (Prod.ext (by simp [e7CartanRealB, e7CartanBracketParam, hzM])
        (Prod.ext (by simp [e7CartanRealB, e7CartanBracketParam, hzM]) (by simp [e7CartanRealB, e7CartanBracketParam, hzM]))))

private lemma e7PairFreq_eq (p : E7PairIdx) (ψ : Fin 7 → ℝ) :
    let ω : ℝ := ∑ k : Fin 7, (e7PairWt p k : ℝ) * ψ k
    e7CartanBracketParam ψ (e7PairRealB p 0) = ω • e7PairRealB p 1 ∧
    e7CartanBracketParam ψ (e7PairRealB p 1) = (-ω) • e7PairRealB p 0 := by
  have hdiv3 (f : Fin 7 → ℤ) (h3 : ∀ k : Fin 7, 3 ∣ f k) :
      ((1 / 3 : ℝ) * ∑ k : Fin 7, (f k : ℝ) * ψ k) = ∑ k : Fin 7, ((f k / 3 : ℤ) : ℝ) * ψ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨m, hm⟩ := h3 k; have hq : f k / 3 = m := by rw [hm]; omega
    rw [hq, hm]; push_cast; ring
  have hsu3 (d : Fin 3 → ℝ) (r c : Fin 3) (hrc : r < c) :
      su3CartanBr d (su3OffB r c hrc 0) = (d r - d c) • su3OffB r c hrc 1 ∧
      su3CartanBr d (su3OffB r c hrc 1) = (-(d r - d c)) • su3OffB r c hrc 0 := by
    have hne : ¬(c = r ∧ r = c) := fun h => (ne_of_lt hrc).symm h.1
    constructor
    · refine Subtype.ext <| Matrix.ext fun i j => ?_
      by_cases h1 : i = r ∧ j = c
      · rcases h1 with ⟨rfl, rfl⟩; simp [su3CartanBr, su3OffB, Complex.real_smul]; ring
      · by_cases h2 : i = c ∧ j = r
        · rcases h2 with ⟨rfl, rfl⟩; simp [su3CartanBr, su3OffB, hne, Complex.real_smul]; ring
        · simp [su3CartanBr, su3OffB, h1, h2]
    · refine Subtype.ext <| Matrix.ext fun i j => ?_
      by_cases h1 : i = r ∧ j = c
      · rcases h1 with ⟨rfl, rfl⟩; simp [su3CartanBr, su3OffB, Complex.real_smul]; ring_nf; simp [Complex.I_sq]
      · by_cases h2 : i = c ∧ j = r
        · rcases h2 with ⟨rfl, rfl⟩; simp [su3CartanBr, su3OffB, hne, Complex.real_smul]; ring_nf; simp [Complex.I_sq]
        · simp [su3CartanBr, su3OffB, h1, h2]
  have hten (a b c : Fin 3) (ω : ℝ) :
      (fun i j k => ((ω : ℂ) * Complex.I) * tenB (a, b, c) 0 i j k) = ω • tenB (a, b, c) 1 ∧
      (fun i j k => ((ω : ℂ) * Complex.I) * tenB (a, b, c) 1 i j k) = (-ω) • tenB (a, b, c) 0 := by
    constructor
    · funext i j k; by_cases h : (i, j, k) = (a, b, c)
      · simp [tenB, h, Complex.real_smul]; ring
      · simp [tenB, h]
    · funext i j k; by_cases h : (i, j, k) = (a, b, c)
      · simp [tenB, h, Complex.real_smul]; ring_nf; simp [Complex.I_sq]
      · simp [tenB, h]
  have h3A (r c : Fin 3) (k : Fin 7) : 3 ∣ (e7A3 r k - e7A3 c k) := by revert r c k; decide
  have h3B (r c : Fin 3) (k : Fin 7) : 3 ∣ (e7B3 r k - e7B3 c k) := by revert r c k; decide
  have h3C (r c : Fin 3) (k : Fin 7) : 3 ∣ (e7C3 r k - e7C3 c k) := by revert r c k; decide
  have h3T (a b c : Fin 3) (k : Fin 7) : 3 ∣ (e7A3 a k + e7B3 b k + e7C3 c k) := by revert a b c k; decide
  have h3W0 (i j : Fin 3) (k : Fin 7) : 3 ∣ (e7A3 i k - e7B3 j k - 2 * e7U3 k) := by revert i j k; decide
  have h3W1 (i j : Fin 3) (k : Fin 7) : 3 ∣ (e7B3 i k - e7C3 j k - 2 * e7U3 k) := by revert i j k; decide
  have h3W2 (i j : Fin 3) (k : Fin 7) : 3 ∣ (e7C3 i k - e7A3 j k - 2 * e7U3 k) := by revert i j k; decide
  have hsubA (r c : Fin 3) : e7CartanA ψ r - e7CartanA ψ c = ∑ k : Fin 7, (((e7A3 r k - e7A3 c k) / 3 : ℤ) : ℝ) * ψ k := by
    rw [e7CartanA_eq, e7CartanA_eq, ← hdiv3 _ (h3A r c), ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  have hsubB (r c : Fin 3) : e7CartanB ψ r - e7CartanB ψ c = ∑ k : Fin 7, (((e7B3 r k - e7B3 c k) / 3 : ℤ) : ℝ) * ψ k := by
    rw [e7CartanB_eq, e7CartanB_eq, ← hdiv3 _ (h3B r c), ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  have hsubC (r c : Fin 3) : CompactE7Lie.e7CartanC ψ r - CompactE7Lie.e7CartanC ψ c =
      ∑ k : Fin 7, (((e7C3 r k - e7C3 c k) / 3 : ℤ) : ℝ) * ψ k := by
    rw [e7CartanC_eq, e7CartanC_eq, ← hdiv3 _ (h3C r c), ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  have h0 (d : Fin 3 → ℝ) : su3CartanBr d 0 = 0 := Subtype.ext <| by ext r s; simp [su3CartanBr]
  have hzM : (Matrix.of fun _ _ : Fin 3 => (0 : ℂ)) = 0 := rfl
  have hzT : (fun _ _ _ : Fin 3 => (0 : ℂ)) = (0 : TriTensorC) := rfl
  rcases p with n | ⟨a, b, c⟩ | ⟨m, i, j⟩
  · fin_cases n <;>
      (simp only [e7PairWt, e7PairRealB, e7CartanBracketParam, smul_zero, Prod.smul_mk, h0,
         Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Matrix.zero_apply, mul_zero, hzM, hzT];
       constructor
       · refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))) (Prod.ext rfl rfl) <;>
           simp [hsu3, hsubA, hsubB, hsubC]
       · refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))) (Prod.ext rfl rfl) <;>
           simp [hsu3, hsubA, hsubB, hsubC])
  · have hω : e7CartanA ψ a + e7CartanB ψ b + CompactE7Lie.e7CartanC ψ c =
        ∑ k : Fin 7, (e7PairWt (Sum.inr (Sum.inl (a, b, c))) k : ℝ) * ψ k := by
      rw [e7CartanA_eq, e7CartanB_eq, e7CartanC_eq, e7PairWt, ← hdiv3 _ (h3T a b c), ← mul_add, ← mul_add,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    have hT0 (s : Fin 2) : (fun i j k => ((e7CartanA ψ i + e7CartanB ψ j + CompactE7Lie.e7CartanC ψ k : ℝ) : ℂ) * Complex.I * tenB (a, b, c) s i j k) =
        fun i j k => ((e7CartanA ψ a + e7CartanB ψ b + CompactE7Lie.e7CartanC ψ c : ℝ) : ℂ) * Complex.I * tenB (a, b, c) s i j k := by
      funext i j k; by_cases h : (i, j, k) = (a, b, c)
      · rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; rfl
      · simp [tenB, h]
    constructor
    · simp only [e7PairRealB, e7CartanBracketParam, h0, hT0, hω, Prod.fst_zero, Prod.snd_zero,
        Matrix.zero_apply, mul_zero, hzM, Prod.smul_mk, smul_zero]
      rw [(hten a b c _).1]; rfl
    · simp only [e7PairRealB, e7CartanBracketParam, h0, hT0, hω, Prod.fst_zero, Prod.snd_zero,
        Matrix.zero_apply, mul_zero, hzM, Prod.smul_mk, smul_zero]
      rw [(hten a b c _).2]; rfl
  · have hmat_eq (m₀ : Fin 3) (ω : Fin 3 → Fin 3 → ℝ) (ω₀ : ℝ) (hω₀ : ω i j = ω₀) (s : Fin 2) :
        (Matrix.of fun r c => ((ω r c : ℝ) : ℂ) * Complex.I * tenB (m₀, i, j) s m₀ r c) =
          if s = 0 then ω₀ • Matrix.of (fun r c => tenB (m₀, i, j) 1 m₀ r c)
          else (-ω₀) • Matrix.of (fun r c => tenB (m₀, i, j) 0 m₀ r c) := by
      ext r c; by_cases h : r = i ∧ c = j
      · rcases h with ⟨rfl, rfl⟩
        fin_cases s
        · simp [tenB, hω₀, Complex.real_smul]; ring
        · simp [tenB, hω₀, Complex.real_smul]; ring_nf; simp [Complex.I_sq]
      · fin_cases s <;> simp [tenB, h]
    have htri_ne (m₁ m₀ : Fin 3) (hm : m₀ ≠ m₁) (s : Fin 2) :
        (Matrix.of fun r c => tenB (m₁, i, j) s m₀ r c) = 0 := by
      ext r c; simp [tenB, hm]
    fin_cases m
    · have hω : e7CartanA ψ i - e7CartanB ψ j - 2 * e7AngleToU1 ψ = ∑ k : Fin 7, (e7PairWt (Sum.inr (Sum.inr (0, i, j))) k : ℝ) * ψ k := by
        rw [e7CartanA_eq, e7CartanB_eq, e7AngleToU1_eq, e7PairWt, ← hdiv3 _ (h3W0 i j)]
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      constructor <;> (simp only [Fin.zero_eta, e7PairRealB, e7CartanBracketParam, triB, h0, Prod.smul_mk, smul_zero, Matrix.of_apply,
        Pi.zero_apply, mul_zero, hzT,
        hmat_eq 0 (fun r c => e7CartanA ψ r - e7CartanB ψ c - 2 * e7AngleToU1 ψ) _ hω,
        htri_ne 0 1 (by decide), htri_ne 0 2 (by decide), Matrix.zero_apply, hzM]; simp)
    · have hω : e7CartanB ψ i - CompactE7Lie.e7CartanC ψ j - 2 * e7AngleToU1 ψ = ∑ k : Fin 7, (e7PairWt (Sum.inr (Sum.inr (1, i, j))) k : ℝ) * ψ k := by
        rw [e7CartanB_eq, e7CartanC_eq, e7AngleToU1_eq, e7PairWt, ← hdiv3 _ (h3W1 i j)]
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      constructor <;> (simp only [Fin.mk_one, e7PairRealB, e7CartanBracketParam, triB, h0, Prod.smul_mk, smul_zero, Matrix.of_apply,
        Pi.zero_apply, mul_zero, hzT,
        hmat_eq 1 (fun r c => e7CartanB ψ r - CompactE7Lie.e7CartanC ψ c - 2 * e7AngleToU1 ψ) _ hω,
        htri_ne 1 0 (by decide), htri_ne 1 2 (by decide), Matrix.zero_apply, hzM]; simp)
    · have hω : CompactE7Lie.e7CartanC ψ i - e7CartanA ψ j - 2 * e7AngleToU1 ψ = ∑ k : Fin 7, (e7PairWt (Sum.inr (Sum.inr (2, i, j))) k : ℝ) * ψ k := by
        rw [e7CartanC_eq, e7CartanA_eq, e7AngleToU1_eq, e7PairWt, ← hdiv3 _ (h3W2 i j)]
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      constructor <;> (simp only [Fin.reduceFinMk, e7PairRealB, e7CartanBracketParam, triB, h0, Prod.smul_mk, smul_zero, Matrix.of_apply,
        Pi.zero_apply, mul_zero, hzT,
        hmat_eq 2 (fun r c => CompactE7Lie.e7CartanC ψ r - e7CartanA ψ c - 2 * e7AngleToU1 ψ) _ hω,
        htri_ne 2 0 (by decide), htri_ne 2 1 (by decide), Matrix.zero_apply, hzM]; simp)

private lemma e7AdMat_ofCartan_mul_wittU133 (ψ : Fin 7 → ℝ) :
    (e7AdMat (e7OfCartan ψ)).map Complex.ofReal * e7WittU133 =
      e7WittU133 * Matrix.diagonal (fun k => ((∑ i : Fin 7, (e7Wt133Int k i : ℝ) * ψ i : ℝ) : ℂ) * Complex.I) := by
  let M : Mat133R := Matrix.of fun a b =>
    match e7Idx133.symm a, e7Idx133.symm b with
    | Sum.inr (p₁, s₁), Sum.inr (p₂, s₂) =>
        if p₁ = p₂ then
          if s₁ = 1 ∧ s₂ = 0 then ∑ i : Fin 7, (e7PairWt p₁ i : ℝ) * ψ i
          else if s₁ = 0 ∧ s₂ = 1 then -(∑ i : Fin 7, (e7PairWt p₁ i : ℝ) * ψ i)
          else 0
        else 0
    | _, _ => 0
  have hmulR : e7AdMat (e7OfCartan ψ) * e7RealU133 = e7RealU133 * M := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    have hL : e7AdMat (e7OfCartan ψ) *ᵥ e7RealU133.col j =
        e7Coord (e7ParamMap (e7CartanBracketParam ψ (e7RealB (e7Idx133.symm j)))) := by
      have h1 : e7RealU133.col j = e7Coord (e7ParamMap (e7RealB (e7Idx133.symm j))) := rfl
      rw [h1, e7AdMat_mulVec, LinearEquiv.symm_apply_apply, e7Bracket_ofCartan_param]
    rw [hL]
    rcases hj : e7Idx133.symm j with k | ⟨p, s⟩
    · simp only [e7RealB, e7CartanBracketParam_realB_cartan, map_zero]
      rw [Matrix.mulVec_single_one]
      funext i; simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, M, Matrix.of_apply, hj]
      refine (Finset.sum_eq_zero fun a _ => ?_).symm
      rcases e7Idx133.symm a with _ | ⟨_, _⟩ <;> simp
    · have hs : s = 0 ∨ s = 1 := by omega
      rcases hs with rfl | rfl
      · rw [e7RealB, (e7PairFreq_eq p ψ).1, map_smul, map_smul, Matrix.mulVec_single_one]
        funext i; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.col_apply, M, Matrix.of_apply, hj]
        rw [← Equiv.sum_comp e7Idx133, Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply]
        rw [show ∑ x : Fin 7, e7RealU133 i (e7Idx133 (Sum.inl x)) * 0 = 0 by simp, zero_add, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [e7RealU133, e7RealB, mul_comm]
      · rw [e7RealB, (e7PairFreq_eq p ψ).2, map_smul, map_smul, Matrix.mulVec_single_one]
        funext i; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.col_apply, M, Matrix.of_apply, hj]
        rw [← Equiv.sum_comp e7Idx133, Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply]
        rw [show ∑ x : Fin 7, e7RealU133 i (e7Idx133 (Sum.inl x)) * 0 = 0 by simp, zero_add, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [e7RealU133, e7RealB, mul_comm]
  have hmap (A B : Mat133R) : A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  rw [e7WittU133, ← Matrix.mul_assoc, hmap, hmulR, ← hmap, Matrix.mul_assoc, Matrix.mul_assoc]; congr 1
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_diagonal, ← Equiv.sum_comp e7Idx133, Fintype.sum_sum_type]
  simp only [M, Matrix.map_apply, Matrix.of_apply, e7BlockU133, e7Wt133Int, Equiv.symm_apply_apply]
  rcases ha : e7Idx133.symm a with k₁ | ⟨p₁, s₁⟩ <;> rcases hb : e7Idx133.symm b with k₂ | ⟨p₂, s₂⟩
  · simp
  · simp
  · simp
  · dsimp only
    rw [show ∑ _ : Fin 7, ((0 : ℝ) : ℂ) * 0 = 0 by simp, zero_add, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p₁ (fun q _ hq => by simp [hq.symm]) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hp : p₁ = p₂
    · subst hp; simp only [↓reduceIte, Fin.sum_univ_two]
      fin_cases s₁ <;> fin_cases s₂ <;> (simp [Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul]; ring_nf; try simp [Complex.I_sq])
    · simp [hp]

/-- **Complex Cartan Diagonalization (`e7StdLie133_cartanH`):** `e7WittU133` unitarily diagonalizes
`ad (e7CartanH v)` for every `v : Fin 7 → ℂ` with eigenvalues `(e7Wt133Int k) ⬝ᵥ v`. -/
theorem e7StdLie133_cartanH (v : Fin 7 → ℂ) :
    e7WittU133ᴴ * e7AdMatC (e7CartanH v) * e7WittU133 =
      Matrix.diagonal (fun k => (fun i => (e7Wt133Int k i : ℂ)) ⬝ᵥ v) := by
  have hofR (ψ : Fin 7 → ℝ) :
      e7AdMatC (e7OfReal (e7OfCartan ψ)) = (e7AdMat (e7OfCartan ψ)).map Complex.ofReal := by
    simp [e7AdMatC, show e7AdMat 0 = 0 from Matrix.ext_of_mulVec_single fun j => by
      rw [e7AdMat_mulVec, Matrix.zero_mulVec, show e7Bracket 0 _ = 0 from Subtype.ext <| by change (0 : Mat56C) * _ - _ * 0 = 0; simp, map_zero]]
  have hreal (ψ : Fin 7 → ℝ) :
      e7WittU133ᴴ * e7AdMatC (e7CartanH (fun i => (ψ i : ℂ))) * e7WittU133 =
        Matrix.diagonal (fun k => (fun i => (e7Wt133Int k i : ℂ)) ⬝ᵥ (fun i => (ψ i : ℂ))) := by
    have hH : e7CartanH (fun i => (ψ i : ℂ)) = (-Complex.I) • e7OfReal (e7OfCartan ψ) := by
      rw [e7OfReal_e7OfCartan, smul_smul]; simp
    rw [hH, e7AdMatC_smul, hofR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      e7AdMat_ofCartan_mul_wittU133, ← Matrix.mul_assoc, e7WittU133_conjTranspose_mul, Matrix.one_mul]
    ext a b; by_cases hab : a = b
    · subst hab; simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, dotProduct,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
      ring_nf; simp [Complex.I_sq]
    · simp [hab]
  have hv : v = (fun i => ((v i).re : ℂ)) + Complex.I • (fun i => ((v i).im : ℂ)) :=
    funext fun i => by apply Complex.ext <;> simp
  conv_lhs => rw [hv, e7CartanH_add, e7CartanH_smul, e7AdMatC_add, e7AdMatC_smul]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hreal, hreal]
  ext a b; by_cases hab : a = b
  · subst hab; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; apply Complex.ext <;> simp
  · simp [hab]

/-- **Maximal-Torus Adjoint Diagonalization (`e7StdMat133_torus`):** `e7WittU133` unitarily
diagonalizes `e7AdO133 (e7TorusAngle ψ)` with eigenvalues `torusChar 7 (e7Wt133Int k) ψ`. -/
theorem e7StdMat133_torus (ψ : Fin 7 → ℝ) :
    e7WittU133ᴴ * (e7AdO133 (e7TorusAngle ψ)).1.map Complex.ofReal * e7WittU133 =
      Matrix.diagonal (fun k => torusChar 7 (e7Wt133Int k) ψ) := by
  have hcol (k : Fin 133) :
      (e7AdO133 (e7TorusAngle ψ)).1.map Complex.ofReal *ᵥ e7WittU133.col k =
        torusChar 7 (e7Wt133Int k) ψ • e7WittU133.col k := by
    let A := e7AdMat (e7OfCartan ψ)
    let ω : ℝ := ∑ i : Fin 7, (e7Wt133Int k i : ℝ) * ψ i
    let w : Vec133C := e7WittU133.col k
    have hAw : A.map Complex.ofReal *ᵥ w = ((ω : ℂ) * Complex.I) • w := funext fun i => by
      have hi := congrFun (congrFun (e7AdMat_ofCartan_mul_wittU133 ψ) i) k
      rw [Matrix.mul_diagonal] at hi
      simpa [A, ω, w, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply, mul_comm] using hi
    let F : ℝ → Vec133C := fun t =>
      Complex.exp (-((t * ω : ℝ) : ℂ) * Complex.I) • ((e7AdO133 (e7TorusAngle (t • ψ))).1.map Complex.ofReal *ᵥ w)
    have hF_deriv (s : ℝ) : HasDerivAt F 0 s := by
      let adψ := adCLMOf e7CoordBracket e7CoordBracket_add_right e7CoordBracket_smul_right (e7Coord (e7OfCartan ψ))
      have hExp_eq (t : ℝ) (u : Vec133R) : (e7AdO133 (e7TorusAngle (t • ψ))).1 *ᵥ u = NormedSpace.exp (t • adψ) u := by
        rw [← e7Exp_ofCartan_eq_torus, e7AdO133_e7Exp_eq_exp_ad]
      have hmat_deriv (u : Vec133R) (i : Fin 133) :
          HasDerivAt (fun t : ℝ => ((e7AdO133 (e7TorusAngle (t • ψ))).1 *ᵥ u) i)
            ((A *ᵥ ((e7AdO133 (e7TorusAngle (s • ψ))).1 *ᵥ u)) i) s := by
        simp_rw [hExp_eq]
        have hd := ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.apply ℝ Vec133R u)).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_exp_smul_const' adψ s)
        refine hd.congr_deriv ?_; change (adψ (NormedSpace.exp (s • adψ) u)) i = _
        have had (v : Vec133R) : adψ v = A *ᵥ v := by
          change e7CoordBracket (e7Coord (e7OfCartan ψ)) v = _; unfold e7CoordBracket; rw [LinearEquiv.symm_apply_apply, e7AdMat_mulVec]
        rw [had]
      have hC_deriv (i : Fin 133) :
          HasDerivAt (fun t : ℝ => ((e7AdO133 (e7TorusAngle (t • ψ))).1.map Complex.ofReal *ᵥ w) i)
            ((A.map Complex.ofReal *ᵥ ((e7AdO133 (e7TorusAngle (s • ψ))).1.map Complex.ofReal *ᵥ w)) i) s := by
        have hsplit (M : Mat133R) : (M.map Complex.ofReal *ᵥ w) i =
            ((M *ᵥ (fun j => (w j).re)) i : ℂ) + Complex.I * ((M *ᵥ (fun j => (w j).im)) i : ℂ) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_; apply Complex.ext <;> simp
        simp_rw [hsplit]
        have hd1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hmat_deriv (fun j => (w j).re) i)
        have hd2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hmat_deriv (fun j => (w j).im) i)).const_mul Complex.I
        refine (hd1.fun_add hd2).congr_deriv ?_
        rw [show (A.map Complex.ofReal *ᵥ ((e7AdO133 (e7TorusAngle (s • ψ))).1.map Complex.ofReal *ᵥ w)) i =
            ((A * (e7AdO133 (e7TorusAngle (s • ψ))).1).map Complex.ofReal *ᵥ w) i by
          rw [Matrix.mulVec_mulVec]; congr 1; ext a b; simp [Matrix.mul_apply]]
        rw [hsplit, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; rfl
      have hcomm (t : ℝ) : A.map Complex.ofReal * (e7AdO133 (e7TorusAngle (t • ψ))).1.map Complex.ofReal =
          (e7AdO133 (e7TorusAngle (t • ψ))).1.map Complex.ofReal * A.map Complex.ofReal := by
        have hR : A * (e7AdO133 (e7TorusAngle (t • ψ))).1 = (e7AdO133 (e7TorusAngle (t • ψ))).1 * A :=
          Matrix.ext_of_mulVec_single fun j => by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hExp_eq, hExp_eq]
            have had (v : Vec133R) : A *ᵥ v = adψ v := by
              change _ = e7CoordBracket (e7Coord (e7OfCartan ψ)) v; unfold e7CoordBracket; rw [LinearEquiv.symm_apply_apply, e7AdMat_mulVec]
            rw [had, had]
            exact congrArg (fun f : Vec133R →L[ℝ] Vec133R => f (Pi.single j 1)) ((Commute.refl adψ).smul_right t).exp_right.eq
        have hm (M N : Mat133R) : M.map Complex.ofReal * N.map Complex.ofReal = (M * N).map Complex.ofReal := by
          ext a b; simp [Matrix.mul_apply]
        rw [hm, hm, hR]
      have hexp_d : HasDerivAt (fun t : ℝ => Complex.exp (-((t * ω : ℝ) : ℂ) * Complex.I))
          ((-(ω : ℂ) * Complex.I) * Complex.exp (-((s * ω : ℝ) : ℂ) * Complex.I)) s := by
        have hlin : HasDerivAt (fun t : ℝ => -((t * ω : ℝ) : ℂ) * Complex.I) (-(ω : ℂ) * Complex.I) s := by
          simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).mul_const ω)).neg.mul_const Complex.I
        simpa [mul_comm] using hlin.cexp
      refine hasDerivAt_pi.mpr fun i => (hexp_d.fun_mul (hC_deriv i)).congr_deriv ?_
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_smul]
      simp [Pi.smul_apply, smul_eq_mul]; ring
    have hF1 : F 1 = F 0 := is_const_of_deriv_eq_zero (fun s => (hF_deriv s).differentiableAt) (fun s => (hF_deriv s).deriv) 1 0
    have hT0 : e7TorusAngle 0 = 1 := by
      rw [← e7Exp_ofCartan_one 0, map_zero, show (0 : E7LieAlg) = (0 : ℝ) • 0 by simp, e7Exp_smul, zero_mul, e7Exp_zero]
    have h0 : F 0 = w := by simp [F, hT0]
    rw [h0] at hF1
    have hmul := congrArg (fun v : Vec133C => Complex.exp (((ω : ℝ) : ℂ) * Complex.I) • v) hF1
    simp only [F, one_smul, one_mul, smul_smul, ← Complex.exp_add] at hmul
    rw [show ((ω : ℝ) : ℂ) * Complex.I + -((ω : ℝ) : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, one_smul] at hmul
    have htc : torusChar 7 (e7Wt133Int k) ψ = Complex.exp (((ω : ℝ) : ℂ) * Complex.I) := by
      simp only [torusChar, ω, Fin.prod_univ_seven, Fin.sum_univ_seven, ← Complex.exp_add]
      congr 1; push_cast; ring
    rwa [htc]
  have hmul : (e7AdO133 (e7TorusAngle ψ)).1.map Complex.ofReal * e7WittU133 =
      e7WittU133 * Matrix.diagonal (fun k => torusChar 7 (e7Wt133Int k) ψ) := by
    ext i k; rw [Matrix.mul_diagonal]
    have hi := congrFun (hcol k) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply, mul_comm] using hi
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, e7WittU133_conjTranspose_mul, Matrix.one_mul]

end
end EverythingIsALie.CompactLie.E7Haar
