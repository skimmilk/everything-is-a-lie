/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.LieAlgebra

/-!
# Exact Trace Metric and Orthonormal `ℝ¹³³` Coordinates on `E7LieAlg`

Builds on `CompactE7LieAlgebra` to prove:
1. Exact orthogonal trace formula `-Re Tr₅₆(X * Y) = 12 * e7ParamInner p q` (`e7LieAlg_trace_mul`)
   and Ad-invariant, ad-skew-symmetric Euclidean inner product `e7Inner X Y = -Re Tr₅₆(X * Y) / 12`.
2. Orthonormal coordinate equivalence `e7Coord : E7LieAlg ≃ₗ[ℝ] (Fin 133 → ℝ)` satisfying
   `dotProduct (e7Coord X) (e7Coord Y) = e7Inner X Y`.
-/

namespace EverythingIsALie.CompactLie.E7Lie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.CompactLie.E6GUT EverythingIsALie.CompactLie.E7Group
noncomputable section

/-! ### 1. Exact Trace Inner Product `-Re Tr₅₆(X * Y) = 12 * e7ParamInner p q` -/

def e7ParamInner (p q : E7ParamR) : ℝ :=
  ((p.1.1.1ᴴ * q.1.1.1).trace.re + (p.1.2.1.1ᴴ * q.1.2.1.1).trace.re + (p.1.2.2.1.1ᴴ * q.1.2.2.1.1).trace.re) +
  2 * (∑ a, ∑ b, ∑ c, (star (p.1.2.2.2 a b c) * q.1.2.2.2 a b c).re) +
  6 * (p.2.1 * q.2.1) +
  2 * ((p.2.2.1ᴴ * q.2.2.1).trace.re + (p.2.2.2.1ᴴ * q.2.2.2.1).trace.re + (p.2.2.2.2ᴴ * q.2.2.2.2).trace.re)

private lemma trace_triEndMat (f : TriC → TriC)
    (hadd : ∀ M N, f (M + N) = f M + f N) (hsmul : ∀ (c : ℂ) M, f (c • M) = c • f M) :
    (triEndMat f).trace = ∑ i : Fin 3, ∑ j : Fin 3,
      ((f (Matrix.single i j 1, 0, 0)).1 i j + (f (0, Matrix.single i j 1, 0)).2.1 i j +
        (f (0, 0, Matrix.single i j 1)).2.2 i j) := by
  let E (i j : Fin 3) : Mat3C := Matrix.single i j 1
  let e : (Fin 3 × Fin 3 ⊕ Fin 3 × Fin 3 ⊕ Fin 3 × Fin 3) ≃ Fin 27 :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.sumCongr finProdFinEquiv finProdFinEquiv)).trans
      ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)
  let B (s : Fin 3 × Fin 3 ⊕ Fin 3 × Fin 3 ⊕ Fin 3 × Fin 3) : TriC := match s with
    | Sum.inl p => (E p.1 p.2, 0, 0) | Sum.inr (Sum.inl p) => (0, E p.1 p.2, 0) | Sum.inr (Sum.inr p) => (0, 0, E p.1 p.2)
  let P : Mat27C := Matrix.of fun i k => triToAlbert (B (e.symm k)) i
  let Q : Mat27C := Matrix.of fun k j => match e.symm k with
    | Sum.inl p => (albertToTri (Pi.single j 1)).1 p.1 p.2
    | Sum.inr (Sum.inl p) => (albertToTri (Pi.single j 1)).2.1 p.1 p.2
    | Sum.inr (Sum.inr p) => (albertToTri (Pi.single j 1)).2.2 p.1 p.2
  have hq (k : Fin 27) (X : Vec27C) : ∑ j : Fin 27, Q k j * X j = match e.symm k with
      | Sum.inl p => (albertToTri X).1 p.1 p.2 | Sum.inr (Sum.inl p) => (albertToTri X).2.1 p.1 p.2
      | Sum.inr (Sum.inr p) => (albertToTri X).2.2 p.1 p.2 := by
    have hX : X = ∑ j : Fin 27, X j • Pi.single j (1 : ℂ) := funext fun _ => by simp [Finset.sum_apply, Pi.single_apply]
    have hsum : ∀ (s : Finset (Fin 27)) (g : Fin 27 → Vec27C), albertToTri (∑ j ∈ s, g j) = ∑ j ∈ s, albertToTri (g j) := fun s g =>
      Finset.induction_on s (by simpa using albertToTri_smul 0 0) fun a r ha ih => by rw [Finset.sum_insert ha, albertToTri_add, ih, Finset.sum_insert ha]
    have hpf1 (s : Finset (Fin 27)) (g : Fin 27 → TriC) : (∑ j ∈ s, g j).1 = ∑ j ∈ s, (g j).1 := Finset.induction_on s rfl fun a r ha ih => by simp [Finset.sum_insert ha, ih]
    have hpf2 (s : Finset (Fin 27)) (g : Fin 27 → TriC) : (∑ j ∈ s, g j).2.1 = ∑ j ∈ s, (g j).2.1 := Finset.induction_on s rfl fun a r ha ih => by simp [Finset.sum_insert ha, ih]
    have hpf3 (s : Finset (Fin 27)) (g : Fin 27 → TriC) : (∑ j ∈ s, g j).2.2 = ∑ j ∈ s, (g j).2.2 := Finset.induction_on s rfl fun a r ha ih => by simp [Finset.sum_insert ha, ih]
    conv_rhs => rw [hX, hsum]
    cases h : e.symm k with
    | inl p => rw [hpf1]; simp [Q, h, albertToTri_smul, Matrix.sum_apply, mul_comm]
    | inr r => cases r with
      | inl p => rw [hpf2]; simp [Q, h, albertToTri_smul, Matrix.sum_apply, mul_comm]
      | inr p => rw [hpf3]; simp [Q, h, albertToTri_smul, Matrix.sum_apply, mul_comm]
  have hPQ : P * Q = 1 := Matrix.ext_of_mulVec_single fun j => by
    have hdecomp (M : TriC) : M = ∑ s, (match s with | Sum.inl p => M.1 p.1 p.2 | Sum.inr (Sum.inl p) => M.2.1 p.1 p.2 | Sum.inr (Sum.inr p) => M.2.2 p.1 p.2) • B s := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
      refine Prod.ext (by ext r c; fin_cases r <;> fin_cases c <;> simp [B, E, Matrix.single, Fin.sum_univ_three])
        (Prod.ext (by ext r c; fin_cases r <;> fin_cases c <;> simp [B, E, Matrix.single, Fin.sum_univ_three])
          (by ext r c; fin_cases r <;> fin_cases c <;> simp [B, E, Matrix.single, Fin.sum_univ_three]))
    have hsumT : ∀ (s : Finset (Fin 27)) (g : Fin 27 → TriC), triToAlbert (∑ k ∈ s, g k) = ∑ k ∈ s, triToAlbert (g k) := fun s g =>
      Finset.induction_on s (by simpa using triToAlbert_smul 0 0) fun a r ha ih => by rw [Finset.sum_insert ha, triToAlbert_add, ih, Finset.sum_insert ha]
    have hmv : (P * Q) *ᵥ Pi.single j 1 = ∑ k : Fin 27, (match e.symm k with
        | Sum.inl p => (albertToTri (Pi.single j 1)).1 p.1 p.2 | Sum.inr (Sum.inl p) => (albertToTri (Pi.single j 1)).2.1 p.1 p.2
        | Sum.inr (Sum.inr p) => (albertToTri (Pi.single j 1)).2.2 p.1 p.2) • triToAlbert (B (e.symm k)) := by
      funext i; rw [← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := hq k (Pi.single j 1); rw [hk, mul_comm]
    rw [hmv, Matrix.one_mulVec]
    have h1 := congrArg triToAlbert (hdecomp (albertToTri (Pi.single j 1)))
    rw [triToAlbert_albertToTri, ← Equiv.sum_comp e.symm, hsumT] at h1
    conv_rhs => rw [h1]
    exact Finset.sum_congr rfl fun k _ => (triToAlbert_smul _ _).symm
  have htr : (triEndMat f).trace = (Q * triEndMat f * P).trace := by rw [Matrix.trace_mul_cycle, hPQ, Matrix.one_mul]
  rw [htr]; unfold Matrix.trace Matrix.diag; rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib]
  have hdiag (s : Fin 3 × Fin 3 ⊕ Fin 3 × Fin 3 ⊕ Fin 3 × Fin 3) : (Q * triEndMat f * P) (e s) (e s) = match s with
      | Sum.inl p => (f (B s)).1 p.1 p.2 | Sum.inr (Sum.inl p) => (f (B s)).2.1 p.1 p.2 | Sum.inr (Sum.inr p) => (f (B s)).2.2 p.1 p.2 := by
    have hmul : (Q * triEndMat f * P) (e s) (e s) = ∑ j : Fin 27, Q (e s) j * (triEndMat f *ᵥ triToAlbert (B s)) j := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, Matrix.of_apply, e.symm_apply_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hmul, hq, triEndMat_mulVec f hadd hsmul, albertToTri_triToAlbert, albertToTri_triToAlbert, e.symm_apply_apply]
  simp_rw [hdiag]; ring

private lemma triEndMat_comp (f g : TriC → TriC)
    (hf1 : ∀ M N, f (M + N) = f M + f N) (hf2 : ∀ (c : ℂ) M, f (c • M) = c • f M)
    (hg1 : ∀ M N, g (M + N) = g M + g N) (hg2 : ∀ (c : ℂ) M, g (c • M) = c • g M) :
    triEndMat f * triEndMat g = triEndMat (f ∘ g) := Matrix.ext_of_mulVec_single fun j => by
  rw [← Matrix.mulVec_mulVec, triEndMat_mulVec g hg1 hg2, triEndMat_mulVec f hf1 hf2, albertToTri_triToAlbert,
    triEndMat_mulVec (f ∘ g) (fun M N => by simp [hg1, hf1]) (fun c M => by simp [hg2, hf2])]; rfl

private lemma e6TriD1_add (S : TriTensorC) (M N : TriC) : e6TriD1 S (M + N) = e6TriD1 S M + e6TriD1 S N := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp [e6TriD1, mul_add, Finset.sum_add_distrib])
private lemma e6TriD1_smul (S : TriTensorC) (c : ℂ) (M : TriC) : e6TriD1 S (c • M) = c • e6TriD1 S M := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp [e6TriD1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
private lemma e6TriD2_add (T : TriTensorC) (M N : TriC) : e6TriD2 T (M + N) = e6TriD2 T M + e6TriD2 T N := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp [e6TriD2, mul_add, Finset.sum_add_distrib]; ring)
private lemma e6TriD2_smul (T : TriTensorC) (c : ℂ) (M : TriC) : e6TriD2 T (c • M) = c • e6TriD2 T M := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp [e6TriD2, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

private lemma trace_e6ParamMat_zero (a : E6ParamR) : (e6ParamMat a).trace = 0 := by
  let E (i j : Fin 3) : Mat3C := Matrix.single i j 1
  rw [e6ParamMat, trace_triEndMat _ (e6TriOp_add a) (e6TriOp_smul a)]
  have hsu (U V : SU3Alg) : ∑ i : Fin 3, ∑ j : Fin 3, (U.1 * E i j - E i j * V.1) i j = 0 := by
    have h1 (i j : Fin 3) : (U.1 * E i j - E i j * V.1) i j = U.1 i i - V.1 j j := by
      fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Matrix.single]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, show (∑ i, U.1 i i) = 0 from U.2.2, show (∑ j, V.1 j j) = 0 from V.2.2]; ring
  simp only [e6TriOp, e6TriSu3, e6TriD1, e6TriD2, Prod.fst_add, Prod.snd_add, Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply,
    mul_zero, Finset.sum_const_zero, neg_zero, add_zero, Finset.sum_add_distrib]
  rw [hsu a.1 a.2.1, hsu a.2.1 a.2.2.1, hsu a.2.2.1 a.1]; ring

private lemma trace_d1_b1 (S T : TriTensorC) :
    ∑ i : Fin 3, ∑ j : Fin 3, (e6TriD1 S (e6TriD2 T (Matrix.single i j 1, 0, 0))).1 i j =
      -2 * ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, S a b c * star (T a b c) := by
  have heps (b b' : Fin 3) : ∑ p : Fin 3, ∑ k : Fin 3, eps3 p b k * eps3 p b' k = if b = b' then 2 else 0 := by
    fin_cases b <;> fin_cases b' <;> (simp [Fin.sum_univ_three, eps3]; try norm_num)
  have hterm (i j : Fin 3) : (e6TriD1 S (e6TriD2 T (Matrix.single i j 1, 0, 0))).1 i j =
      -∑ b, ∑ c, ∑ k, ∑ b', eps3 j b k * eps3 j b' k * (S i b c * star (T i b' c)) := by
    simp only [e6TriD1, e6TriD2, Matrix.of_apply, Matrix.single, mul_neg, Finset.sum_neg_distrib,
      Finset.mul_sum, mul_ite, mul_one, mul_zero]
    congr 1; refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
    rw [show (∑ x : Fin 3, ∑ y : Fin 3, ∑ b' : Fin 3, if i = x ∧ j = y then eps3 j b k * S i b c * (eps3 y b' k * star (T x b' c)) else 0) =
        ∑ b' : Fin 3, eps3 j b k * S i b c * (eps3 j b' k * star (T i b' c)) by
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]]
    exact Finset.sum_congr rfl fun b' _ => by ring
  simp_rw [hterm, Finset.sum_neg_distrib]
  rw [show (∑ a : Fin 3, ∑ j : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ k : Fin 3, ∑ b' : Fin 3, eps3 j b k * eps3 j b' k * (S a b c * star (T a b' c))) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ b' : Fin 3, (∑ j : Fin 3, ∑ k : Fin 3, eps3 j b k * eps3 j b' k) * (S a b c * star (T a b' c)) by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b' _ => Finset.sum_comm]
  simp only [heps, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]; ring

private lemma trace_d12 (S T : TriTensorC) :
    (triEndMat (e6TriD1 S) * triEndMat (e6TriD2 T)).trace = -6 * ∑ a, ∑ b, ∑ c, S a b c * star (T a b c) := by
  rw [triEndMat_comp _ _ (e6TriD1_add S) (e6TriD1_smul S) (e6TriD2_add T) (e6TriD2_smul T),
    trace_triEndMat _ (fun _ _ => by simp [e6TriD1_add, e6TriD2_add]) (fun _ _ => by simp [e6TriD1_smul, e6TriD2_smul])]
  simp only [Function.comp_apply, Finset.sum_add_distrib]
  have hb2 : (∑ i, ∑ j, (e6TriD1 S (e6TriD2 T (0, Matrix.single i j 1, 0))).2.1 i j) = -2 * ∑ a, ∑ b, ∑ c, S a b c * star (T a b c) := by
    have h := trace_d1_b1 (fun b c a => S a b c) (fun b c a => T a b c)
    rw [show (∑ i, ∑ j, (e6TriD1 S (e6TriD2 T (0, Matrix.single i j 1, 0))).2.1 i j) =
        ∑ i, ∑ j, (e6TriD1 (fun b c a => S a b c) (e6TriD2 (fun b c a => T a b c) (Matrix.single i j 1, 0, 0))).1 i j from rfl, h]
    congr 1; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hb3 : (∑ i, ∑ j, (e6TriD1 S (e6TriD2 T (0, 0, Matrix.single i j 1))).2.2 i j) = -2 * ∑ a, ∑ b, ∑ c, S a b c * star (T a b c) := by
    have h := trace_d1_b1 (fun c a b => S a b c) (fun c a b => T a b c)
    rw [show (∑ i, ∑ j, (e6TriD1 S (e6TriD2 T (0, 0, Matrix.single i j 1))).2.2 i j) =
        ∑ i, ∑ j, (e6TriD1 (fun c a b => S a b c) (e6TriD2 (fun c a b => T a b c) (Matrix.single i j 1, 0, 0))).1 i j from rfl, h]
    congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [trace_d1_b1, hb2, hb3]; ring

private lemma trace_e6ParamMat_mul (a b : E6ParamR) :
    (e6ParamMat a * e6ParamMat b).trace =
      -6 * ((a.1.1ᴴ * b.1.1).trace + (a.2.1.1ᴴ * b.2.1.1).trace + (a.2.2.1.1ᴴ * b.2.2.1.1).trace) -
      12 * ((∑ i, ∑ j, ∑ k, (star (a.2.2.2 i j k) * b.2.2.2 i j k).re : ℝ) : ℂ) := by
  rw [e6ParamMat, e6ParamMat, triEndMat_comp _ _ (e6TriOp_add a) (e6TriOp_smul a) (e6TriOp_add b) (e6TriOp_smul b),
    trace_triEndMat _ (fun _ _ => by simp [e6TriOp_add]) (fun _ _ => by simp [e6TriOp_smul])]
  let E (i j : Fin 3) : Mat3C := Matrix.single i j 1
  have hsu2 (U₁ U₂ V₁ V₂ : SU3Alg) :
      ∑ i : Fin 3, ∑ j : Fin 3, (U₁.1 * (V₁.1 * E i j - E i j * V₂.1) -
        (V₁.1 * E i j - E i j * V₂.1) * U₂.1) i j =
        -3 * ((U₁.1ᴴ * V₁.1).trace + (U₂.1ᴴ * V₂.1).trace) := by
    have h1 (i j : Fin 3) : (U₁.1 * (V₁.1 * E i j - E i j * V₂.1) -
        (V₁.1 * E i j - E i j * V₂.1) * U₂.1) i j =
        (U₁.1 * V₁.1) i i - U₁.1 i i * V₂.1 j j - V₁.1 i i * U₂.1 j j + (V₂.1 * U₂.1) j j := by
      fin_cases i <;> fin_cases j <;> (simp [E, Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]; ring)
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, show (∑ x : Fin 3, ∑ y : Fin 3, U₁.1 x x * V₂.1 y y) = (∑ x, U₁.1 x x) * (∑ y, V₂.1 y y) by simp_rw [← Finset.mul_sum, ← Finset.sum_mul],
      show (∑ x : Fin 3, ∑ y : Fin 3, V₁.1 x x * U₂.1 y y) = (∑ x, V₁.1 x x) * (∑ y, U₂.1 y y) by simp_rw [← Finset.mul_sum, ← Finset.sum_mul],
      show (∑ x, U₁.1 x x) = 0 from U₁.2.2, show (∑ x, V₁.1 x x) = 0 from V₁.2.2,
      U₁.2.1, U₂.2.1, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_neg]
    change (3 : ℂ) * (U₁.1 * V₁.1).trace - 0 * _ - 0 * _ + 3 * (V₂.1 * U₂.1).trace = -3 * (-(U₁.1 * V₁.1).trace + -(U₂.1 * V₂.1).trace)
    rw [Matrix.trace_mul_comm V₂.1 U₂.1]; ring
  have hd21_tr (S T : TriTensorC) :
      (∑ i : Fin 3, ∑ j : Fin 3, (e6TriD1 S (e6TriD2 T (E i j, 0, 0))).1 i j) +
      (∑ i : Fin 3, ∑ j : Fin 3, (e6TriD2 S (e6TriD1 T (E i j, 0, 0))).1 i j) +
      (∑ i : Fin 3, ∑ j : Fin 3, (e6TriD1 S (e6TriD2 T (0, E i j, 0))).2.1 i j) +
      (∑ i : Fin 3, ∑ j : Fin 3, (e6TriD2 S (e6TriD1 T (0, E i j, 0))).2.1 i j) +
      (∑ i : Fin 3, ∑ j : Fin 3, (e6TriD1 S (e6TriD2 T (0, 0, E i j))).2.2 i j) +
      (∑ i : Fin 3, ∑ j : Fin 3, (e6TriD2 S (e6TriD1 T (0, 0, E i j))).2.2 i j) =
      -12 * ((∑ i, ∑ j, ∑ k, (star (S i j k) * T i j k).re : ℝ) : ℂ) := by
    have htr1 := trace_d12 S T
    have htr2 : (triEndMat (e6TriD2 S) * triEndMat (e6TriD1 T)).trace = -6 * ∑ a, ∑ b, ∑ c, T a b c * star (S a b c) := by
      rw [Matrix.trace_mul_comm]; exact trace_d12 T S
    rw [triEndMat_comp _ _ (e6TriD1_add S) (e6TriD1_smul S) (e6TriD2_add T) (e6TriD2_smul T),
      trace_triEndMat _ (fun _ _ => by simp [e6TriD1_add, e6TriD2_add]) (fun _ _ => by simp [e6TriD1_smul, e6TriD2_smul])] at htr1
    rw [triEndMat_comp _ _ (e6TriD2_add S) (e6TriD2_smul S) (e6TriD1_add T) (e6TriD1_smul T),
      trace_triEndMat _ (fun _ _ => by simp [e6TriD1_add, e6TriD2_add]) (fun _ _ => by simp [e6TriD1_smul, e6TriD2_smul])] at htr2
    have hre (z w : ℂ) : z * star w + w * star z = ((2 * (star z * w).re : ℝ) : ℂ) := by
      apply Complex.ext <;> (simp [Complex.mul_re, Complex.mul_im]; ring)
    simp only [Function.comp_apply, Finset.sum_add_distrib] at htr1 htr2
    have hcomb : -6 * ((∑ a, ∑ b, ∑ c, S a b c * star (T a b c)) + ∑ a, ∑ b, ∑ c, T a b c * star (S a b c)) =
        -12 * ((∑ i, ∑ j, ∑ k, (star (S i j k) * T i j k).re : ℝ) : ℂ) := by
      simp_rw [← Finset.sum_add_distrib, hre, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Finset.mul_sum]; push_cast; ring
    linear_combination htr1 + htr2 + hcomb
  have hdiag (i j : Fin 3) :
      ((e6TriOp a (e6TriOp b (E i j, 0, 0))).1 i j + (e6TriOp a (e6TriOp b (0, E i j, 0))).2.1 i j +
        (e6TriOp a (e6TriOp b (0, 0, E i j))).2.2 i j) =
      ((a.1.1 * (b.1.1 * E i j - E i j * b.2.1.1) - (b.1.1 * E i j - E i j * b.2.1.1) * a.2.1.1) i j +
       (a.2.1.1 * (b.2.1.1 * E i j - E i j * b.2.2.1.1) - (b.2.1.1 * E i j - E i j * b.2.2.1.1) * a.2.2.1.1) i j +
       (a.2.2.1.1 * (b.2.2.1.1 * E i j - E i j * b.1.1) - (b.2.2.1.1 * E i j - E i j * b.1.1) * a.1.1) i j) +
      ((e6TriD1 a.2.2.2 (e6TriD2 b.2.2.2 (E i j, 0, 0))).1 i j + (e6TriD2 a.2.2.2 (e6TriD1 b.2.2.2 (E i j, 0, 0))).1 i j +
       (e6TriD1 a.2.2.2 (e6TriD2 b.2.2.2 (0, E i j, 0))).2.1 i j + (e6TriD2 a.2.2.2 (e6TriD1 b.2.2.2 (0, E i j, 0))).2.1 i j +
       (e6TriD1 a.2.2.2 (e6TriD2 b.2.2.2 (0, 0, E i j))).2.2 i j + (e6TriD2 a.2.2.2 (e6TriD1 b.2.2.2 (0, 0, E i j))).2.2 i j) := by
    have hm0 : (Matrix.of fun (_ _ : Fin 3) => (0 : ℂ)) = 0 := rfl
    simp only [e6TriOp, e6TriSu3, e6TriD1, e6TriD2, Prod.fst_add, Prod.snd_add, Matrix.add_apply, Matrix.sub_apply,
      Matrix.of_apply, Matrix.zero_apply, Matrix.zero_mul, sub_zero, add_zero, zero_add, mul_zero, Finset.sum_const_zero, neg_zero, hm0]; ring
  simp only [Function.comp_apply]
  change ∑ i, ∑ j, ((e6TriOp a (e6TriOp b (E i j, 0, 0))).1 i j + (e6TriOp a (e6TriOp b (0, E i j, 0))).2.1 i j +
    (e6TriOp a (e6TriOp b (0, 0, E i j))).2.2 i j) = _
  simp only [hdiag, Finset.sum_add_distrib, hsu2 a.1 a.2.1 b.1 b.2.1, hsu2 a.2.1 a.2.2.1 b.2.1 b.2.2.1,
    hsu2 a.2.2.1 a.1 b.2.2.1 b.1]
  linear_combination hd21_tr a.2.2.2 b.2.2.2

private lemma trace_albertCross_comp (A B : Vec27C) :
    (Matrix.of fun i j => albertCrossC A (albertCrossC B (Pi.single j 1)) i).trace = 10 * dotProduct A B := by
  let adjC (P Q : Mat3C) : Mat3C := (P + Q).adjugate - P.adjugate - Q.adjugate
  let crossT (M N : TriC) : TriC := (adjC M.1 N.1 - M.2.1 * N.2.2 - N.2.1 * M.2.2,
    adjC M.2.2 N.2.2 - M.1 * N.2.1 - N.1 * M.2.1, adjC M.2.1 N.2.1 - M.2.2 * N.1 - N.2.2 * M.1)
  have hcrossT (X Y : Vec27C) : albertToTri (albertCrossC X Y) = crossT (albertToTri X) (albertToTri Y) := by
    unfold albertCrossC
    have hsub (U V : Vec27C) : albertToTri (U - V) = albertToTri U - albertToTri V := by
      rw [sub_eq_add_neg, albertToTri_add, show albertToTri (-V) = -albertToTri V by simpa using albertToTri_smul (-1) V, ← sub_eq_add_neg]
    rw [hsub, hsub, albertToTri_albertSharpC, albertToTri_albertSharpC, albertToTri_albertSharpC, albertToTri_add]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp [crossT, adjC, Matrix.add_mul, Matrix.mul_add]; ring)
  let f : TriC → TriC := fun M => crossT (albertToTri A) (crossT (albertToTri B) M)
  have hf_eq (X : Vec27C) : triToAlbert (f (albertToTri X)) = albertCrossC A (albertCrossC B X) := by
    rw [show f (albertToTri X) = albertToTri (albertCrossC A (albertCrossC B X)) by simp [f, hcrossT], triToAlbert_albertToTri]
  have hmat : (Matrix.of fun i j => albertCrossC A (albertCrossC B (Pi.single j 1)) i) = triEndMat f := by ext i j; simp [triEndMat, hf_eq]
  have hf_add (M N : TriC) : f (M + N) = f M + f N := by
    have h := congrArg albertToTri (show albertCrossC A (albertCrossC B (triToAlbert (M + N))) =
        albertCrossC A (albertCrossC B (triToAlbert M)) + albertCrossC A (albertCrossC B (triToAlbert N)) by
      rw [triToAlbert_add, albertCrossC_add_right, albertCrossC_add_right])
    simpa [f, hcrossT, albertToTri_triToAlbert, albertToTri_add] using h
  have hf_smul (c : ℂ) (M : TriC) : f (c • M) = c • f M := by
    have h := congrArg albertToTri (show albertCrossC A (albertCrossC B (triToAlbert (c • M))) =
        c • albertCrossC A (albertCrossC B (triToAlbert M)) by
      rw [triToAlbert_smul, albertCrossC_smul_right, albertCrossC_smul_right])
    simpa [f, hcrossT, albertToTri_triToAlbert, albertToTri_smul] using h
  rw [hmat, trace_triEndMat f hf_add hf_smul, dotProduct_eq_tri]
  have hadj2 (P Q : Mat3C) : ∑ i : Fin 3, ∑ j : Fin 3, (adjC P (adjC Q (Matrix.single i j (1 : ℂ)))) i j = 4 * (P * Q).trace := by
    simp [adjC, Matrix.adjugate_fin_three, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]; ring
  have hmulL (P Q : Mat3C) : ∑ i : Fin 3, ∑ j : Fin 3, (P * (Q * Matrix.single i j (1 : ℂ))) i j = 3 * (P * Q).trace := by
    have h1 (i j : Fin 3) : (P * (Q * Matrix.single i j (1 : ℂ))) i j = (P * Q) i i := by
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  have hmulR (P Q : Mat3C) : ∑ i : Fin 3, ∑ j : Fin 3, ((Matrix.single i j (1 : ℂ) * P) * Q) i j = 3 * (P * Q).trace := by
    have h1 (i j : Fin 3) : ((Matrix.single i j (1 : ℂ) * P) * Q) i j = (P * Q) j j := by
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  have hadj_zero (P : Mat3C) : adjC P 0 = 0 := by simp [adjC, Matrix.adjugate_zero]
  have h1 (i j : Fin 3) : (f (Matrix.single i j (1 : ℂ), 0, 0)).1 i j =
      (adjC (albertToTri A).1 (adjC (albertToTri B).1 (Matrix.single i j (1 : ℂ)))) i j +
      ((albertToTri A).2.1 * ((albertToTri B).2.2 * Matrix.single i j (1 : ℂ))) i j +
      ((Matrix.single i j (1 : ℂ) * (albertToTri B).2.1) * (albertToTri A).2.2) i j := by simp [f, crossT, hadj_zero]
  have h2 (i j : Fin 3) : (f (0, Matrix.single i j (1 : ℂ), 0)).2.1 i j =
      (adjC (albertToTri A).2.2 (adjC (albertToTri B).2.1 (Matrix.single i j (1 : ℂ)))) i j +
      ((albertToTri A).1 * ((albertToTri B).1 * Matrix.single i j (1 : ℂ))) i j +
      ((Matrix.single i j (1 : ℂ) * (albertToTri B).2.2) * (albertToTri A).2.1) i j := by simp [f, crossT, hadj_zero]
  have h3 (i j : Fin 3) : (f (0, 0, Matrix.single i j (1 : ℂ))).2.2 i j =
      (adjC (albertToTri A).2.1 (adjC (albertToTri B).2.2 (Matrix.single i j (1 : ℂ)))) i j +
      ((albertToTri A).2.2 * ((albertToTri B).2.1 * Matrix.single i j (1 : ℂ))) i j +
      ((Matrix.single i j (1 : ℂ) * (albertToTri B).1) * (albertToTri A).1) i j := by simp [f, crossT, hadj_zero]
  simp_rw [h1, h2, h3, Finset.sum_add_distrib, hadj2, hmulL, hmulR]
  rw [Matrix.trace_mul_comm (albertToTri B).2.1 (albertToTri A).2.2, Matrix.trace_mul_comm (albertToTri B).2.2 (albertToTri A).2.1,
    Matrix.trace_mul_comm (albertToTri B).1 (albertToTri A).1, Matrix.trace_mul_comm (albertToTri A).2.2 (albertToTri B).2.1]; ring

/-- **Exact Orthogonal Trace Inner Product on `E7LieAlg`:** `-Re Tr₅₆(X * Y) = 12 * e7ParamInner p q`. -/
theorem e7LieAlg_trace_mul (p q : E7ParamR) :
    -((e7ParamMap p).1 * (e7ParamMap q).1).trace.re = 12 * e7ParamInner p q := by
  have htr56 (M : Mat56C) : M.trace = (toFreud56 (M *ᵥ ofFreud56 (1, 0, 0, 0))).1 +
      (∑ i : Fin 27, (toFreud56 (M *ᵥ ofFreud56 (0, Pi.single i 1, 0, 0))).2.1 i) +
      (∑ i : Fin 27, (toFreud56 (M *ᵥ ofFreud56 (0, 0, Pi.single i 1, 0))).2.2.1 i) +
      (toFreud56 (M *ᵥ ofFreud56 (0, 0, 0, 1))).2.2.2 := by
    unfold Matrix.trace Matrix.diag; rw [← Equiv.sum_comp freudEquiv]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
    have hbas (s : Unit ⊕ (Fin 27 ⊕ (Fin 27 ⊕ Unit))) : (Pi.single (freudEquiv s) (1 : ℂ) : Vec56C) = match s with
        | Sum.inl () => ofFreud56 (1, 0, 0, 0) | Sum.inr (Sum.inl j) => ofFreud56 (0, Pi.single j 1, 0, 0)
        | Sum.inr (Sum.inr (Sum.inl j)) => ofFreud56 (0, 0, Pi.single j 1, 0) | Sum.inr (Sum.inr (Sum.inr ())) => ofFreud56 (0, 0, 0, 1) := by
      rcases s with ⟨⟩ | j | j | ⟨⟩ <;> exact freud56_ext (by simp only [toFreud56_ofFreud56]; exact Prod.ext (by simp [toFreud56, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toFreud56, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toFreud56, Pi.single_apply]) (by simp [toFreud56, Pi.single_apply]))))
    have hdiag (s : Unit ⊕ (Fin 27 ⊕ (Fin 27 ⊕ Unit))) : M (freudEquiv s) (freudEquiv s) = (M *ᵥ Pi.single (freudEquiv s) 1) (freudEquiv s) := by simp
    simp only [hdiag, hbas]; rfl
  have htr_block (a b : ℂ) (A B : Mat27C) : (blockFreud56 a A B b).trace = a + A.trace + B.trace + b := by
    rw [htr56]; simp [toFreud56_blockFreud56_mulVec, Matrix.trace, Matrix.diag_apply]
  have htr_cross (a b : ℂ) (A B : Mat27C) (W : Vec27C) : (blockFreud56 a A B b * e7OffMat W).trace = 0 := by
    rw [htr56]
    simp [← Matrix.mulVec_mulVec, e7OffMat_mulVec, e7EMinusAct, e7EPlusAct, toFreud56_blockFreud56_mulVec, Matrix.mulVec_sub, toFreud56_sub, albertCrossC_zero_right]
  have htr_off (W₁ W₂ : TriC) : (e7OffMat (triToAlbert W₁) * e7OffMat (triToAlbert W₂)).trace =
      -12 * (dotProduct (triToAlbert W₁) (vecConj (triToAlbert W₂)) + dotProduct (vecConj (triToAlbert W₁)) (triToAlbert W₂)) := by
    set A := triToAlbert W₁; set B := triToAlbert W₂
    rw [htr56]
    have h1 : (toFreud56 ((e7OffMat A * e7OffMat B) *ᵥ ofFreud56 (1, 0, 0, 0))).1 = -dotProduct A (vecConj B) := by
      rw [← Matrix.mulVec_mulVec, e7OffMat_mulVec, e7OffMat_mulVec, toFreud56_sub]; simp [e7EMinusAct, e7EPlusAct, toFreud56_sub, dotProduct_neg, albertCrossC_zero_right]
    have h4 : (toFreud56 ((e7OffMat A * e7OffMat B) *ᵥ ofFreud56 (0, 0, 0, 1))).2.2.2 = -dotProduct (vecConj A) B := by
      rw [← Matrix.mulVec_mulVec, e7OffMat_mulVec, e7OffMat_mulVec, toFreud56_sub]; simp [e7EMinusAct, e7EPlusAct, toFreud56_sub, albertCrossC_zero_right]
    have h2 : (∑ i : Fin 27, (toFreud56 ((e7OffMat A * e7OffMat B) *ᵥ ofFreud56 (0, Pi.single i 1, 0, 0))).2.1 i) =
        -dotProduct (vecConj B) A - 10 * dotProduct (vecConj A) B := by
      have hterm (i : Fin 27) : (toFreud56 ((e7OffMat A * e7OffMat B) *ᵥ ofFreud56 (0, Pi.single i 1, 0, 0))).2.1 i =
          -(vecConj B i * A i) - albertCrossC (vecConj A) (albertCrossC B (Pi.single i 1)) i := by
        rw [← Matrix.mulVec_mulVec, e7OffMat_mulVec, e7OffMat_mulVec, toFreud56_sub]
        simp [e7EMinusAct, e7EPlusAct, toFreud56_sub, dotProduct_single]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have htrC := trace_albertCross_comp (vecConj A) B; simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply] at htrC; rw [htrC]; rfl
    have h3 : (∑ i : Fin 27, (toFreud56 ((e7OffMat A * e7OffMat B) *ᵥ ofFreud56 (0, 0, Pi.single i 1, 0))).2.2.1 i) =
        -dotProduct B (vecConj A) - 10 * dotProduct A (vecConj B) := by
      have hterm (i : Fin 27) : (toFreud56 ((e7OffMat A * e7OffMat B) *ᵥ ofFreud56 (0, 0, Pi.single i 1, 0))).2.2.1 i =
          -(B i * vecConj A i) - albertCrossC A (albertCrossC (vecConj B) (Pi.single i 1)) i := by
        rw [← Matrix.mulVec_mulVec, e7OffMat_mulVec, e7OffMat_mulVec, toFreud56_sub]
        simp [e7EMinusAct, e7EPlusAct, toFreud56_sub, dotProduct_single, show ∀ x y, albertCrossC x (-y) = -albertCrossC x y from fun x y => by simpa using albertCrossC_smul_right (-1) x y]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have htrC := trace_albertCross_comp A (vecConj B); simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply] at htrC; rw [htrC]; rfl
    rw [h1, h2, h3, h4, dotProduct_comm (vecConj B) A, dotProduct_comm B (vecConj A)]; ring
  let Dp := e6ParamMat p.1; let Dq := e6ParamMat q.1
  let cp : ℂ := (p.2.1 : ℂ) * Complex.I; let cq : ℂ := (q.2.1 : ℂ) * Complex.I
  let Bp := blockFreud56 (-3 * cp) (Dp + cp • 1) (Dp.map (starRingEnd ℂ) - cp • 1) (3 * cp)
  let Bq := blockFreud56 (-3 * cq) (Dq + cq • 1) (Dq.map (starRingEnd ℂ) - cq • 1) (3 * cq)
  have hp_eq : (e7ParamMap p).1 = Bp + e7OffMat (triToAlbert p.2.2) := by
    change blockFreud56 0 Dp (Dp.map (starRingEnd ℂ)) 0 + blockFreud56 (-3 * cp) (cp • 1) (-cp • 1) (3 * cp) + e7OffMat (triToAlbert p.2.2) = _
    congr 1; exact Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
      rw [Matrix.add_mulVec, toFreud56_add, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec]
      simp [Matrix.add_mulVec, sub_eq_add_neg]
  have hq_eq : (e7ParamMap q).1 = Bq + e7OffMat (triToAlbert q.2.2) := by
    change blockFreud56 0 Dq (Dq.map (starRingEnd ℂ)) 0 + blockFreud56 (-3 * cq) (cq • 1) (-cq • 1) (3 * cq) + e7OffMat (triToAlbert q.2.2) = _
    congr 1; exact Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
      rw [Matrix.add_mulVec, toFreud56_add, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec]
      simp [Matrix.add_mulVec, sub_eq_add_neg]
  have htr_BB : (Bp * Bq).trace = (Dp * Dq).trace + ((Dp * Dq).map (starRingEnd ℂ)).trace - 72 * ((p.2.1 * q.2.1 : ℝ) : ℂ) := by
    have hmul : Bp * Bq = blockFreud56 ((-3 * cp) * (-3 * cq)) ((Dp + cp • 1) * (Dq + cq • 1))
        ((Dp.map (starRingEnd ℂ) - cp • 1) * (Dq.map (starRingEnd ℂ) - cq • 1)) ((3 * cp) * (3 * cq)) :=
      Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
        rw [← Matrix.mulVec_mulVec, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec]
        simp [mul_assoc, Matrix.mulVec_mulVec]
    have hmap_mul : Dp.map (starRingEnd ℂ) * Dq.map (starRingEnd ℂ) = (Dp * Dq).map (starRingEnd ℂ) := by ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    have htrD : Dp.trace = 0 ∧ Dq.trace = 0 := ⟨trace_e6ParamMat_zero p.1, trace_e6ParamMat_zero q.1⟩
    have hmap_tr : (Dp.map (starRingEnd ℂ)).trace = 0 ∧ (Dq.map (starRingEnd ℂ)).trace = 0 :=
      ⟨by rw [show (Dp.map (starRingEnd ℂ)).trace = star Dp.trace by simp [Matrix.trace, Matrix.diag_apply], htrD.1, star_zero],
       by rw [show (Dq.map (starRingEnd ℂ)).trace = star Dq.trace by simp [Matrix.trace, Matrix.diag_apply], htrD.2, star_zero]⟩
    rw [hmul, htr_block]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, htrD.1, htrD.2, hmap_mul, hmap_tr.1, hmap_tr.2, smul_eq_mul]
    simp only [cp, cq, Complex.ofReal_mul]; ring_nf; rw [Complex.I_sq]; ring
  rw [hp_eq, hq_eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    htr_cross, Matrix.trace_mul_comm (e7OffMat _), htr_cross, add_zero, zero_add, htr_BB, htr_off]
  have htr_conj (M : Mat27C) : (M.trace + (M.map (starRingEnd ℂ)).trace).re = 2 * M.trace.re := by
    rw [show (M.map (starRingEnd ℂ)).trace = star M.trace by simp [Matrix.trace, Matrix.diag_apply]]; simp; ring
  have hoff_re (W₁ W₂ : TriC) : (dotProduct (triToAlbert W₁) (vecConj (triToAlbert W₂)) + dotProduct (vecConj (triToAlbert W₁)) (triToAlbert W₂)).re =
      2 * ((W₁.1ᴴ * W₂.1).trace.re + (W₁.2.1ᴴ * W₂.2.1).trace.re + (W₁.2.2ᴴ * W₂.2.2).trace.re) := by
    have h1 := dotProduct_eq_tri (vecConj (triToAlbert W₁)) (triToAlbert W₂)
    rw [albertToTri_vecConj, albertToTri_triToAlbert, albertToTri_triToAlbert] at h1
    have h2 : dotProduct (triToAlbert W₁) (vecConj (triToAlbert W₂)) = star (dotProduct (vecConj (triToAlbert W₁)) (triToAlbert W₂)) := by
      simp [dotProduct, vecConj, star_sum, star_mul', mul_comm]
    rw [h2, h1]; simp; ring
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, htr_conj, hoff_re, Complex.re_ofNat, Complex.im_ofNat, neg_zero, zero_mul]
  rw [show (Dp * Dq).trace.re = -6 * ((p.1.1.1ᴴ * q.1.1.1).trace.re + (p.1.2.1.1ᴴ * q.1.2.1.1).trace.re + (p.1.2.2.1.1ᴴ * q.1.2.2.1.1).trace.re) -
      12 * (∑ a, ∑ b, ∑ c, (star (p.1.2.2.2 a b c) * q.1.2.2.2 a b c).re) by
    have h := congrArg Complex.re (trace_e6ParamMat_mul p.1 q.1); simpa [Dp, Dq] using h]
  unfold e7ParamInner; ring

/-- **Ad-Invariant Euclidean Inner Product on `E7LieAlg`:** `e7Inner X Y = -Re Tr₅₆(X * Y) / 12`. -/
def e7Inner (X Y : E7LieAlg) : ℝ := -((X.1 * Y.1).trace.re) / 12

lemma e7Inner_param (p q : E7ParamR) : e7Inner (e7ParamMap p) (e7ParamMap q) = e7ParamInner p q := by
  unfold e7Inner; rw [e7LieAlg_trace_mul]; ring

lemma e7Inner_symm (X Y : E7LieAlg) : e7Inner X Y = e7Inner Y X := by
  unfold e7Inner; rw [Matrix.trace_mul_comm]

lemma e7Inner_ad_invariant (g : CompactE7) (X Y : E7LieAlg) : e7Inner (e7AdAct g X) (e7AdAct g Y) = e7Inner X Y := by
  unfold e7Inner; congr 2
  have hm : (e7AdAct g X).1 * (e7AdAct g Y).1 = g.1.1 * (X.1 * Y.1) * g.1.1ᴴ := by
    change (g.1.1 * X.1 * g.1.1ᴴ) * (g.1.1 * Y.1 * g.1.1ᴴ) = _
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g.1.1ᴴ g.1.1, unit56_h_mul g.1, Matrix.one_mul]
  rw [hm, Matrix.trace_mul_cycle, unit56_h_mul g.1, Matrix.one_mul]

lemma e7Inner_bracket_skew (X Y Z : E7LieAlg) : e7Inner (e7Bracket X Y) Z = -e7Inner Y (e7Bracket X Z) := by
  unfold e7Inner
  have h : ((X.1 * Y.1 - Y.1 * X.1) * Z.1).trace = -(Y.1 * (X.1 * Z.1 - Z.1 * X.1)).trace := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.mul_assoc, Matrix.trace_mul_comm X.1 (Y.1 * Z.1), Matrix.mul_assoc Y.1 X.1 Z.1, Matrix.mul_assoc Y.1 Z.1 X.1]
    ring
  change -(((X.1 * Y.1 - Y.1 * X.1) * Z.1).trace.re) / 12 = -(-((Y.1 * (X.1 * Z.1 - Z.1 * X.1)).trace.re) / 12)
  rw [h, Complex.neg_re]; ring

/-! ### 2. Orthonormal Coordinates `e7Coord : E7LieAlg ≃ₗ[ℝ] (Fin 133 → ℝ)` & `e7AdO133` -/

private def su3OrthoTo (X : SU3Alg) : Fin 8 → ℝ :=
  let s2 := Real.sqrt 2; let s6 := Real.sqrt 6
  ![s2 * ((X.1 0 0).im - (X.1 1 1).im) / 2, s6 * ((X.1 0 0).im + (X.1 1 1).im) / 2,
    s2 * (X.1 0 1).re, s2 * (X.1 0 1).im, s2 * (X.1 0 2).re, s2 * (X.1 0 2).im, s2 * (X.1 1 2).re, s2 * (X.1 1 2).im]

private def su3OrthoInvMat (v : Fin 8 → ℝ) : Mat3C :=
  let s2 := Real.sqrt 2; let s6 := Real.sqrt 6
  let a := s2 * v 0 / 2 + s6 * v 1 / 6; let b := -(s2 * v 0 / 2) + s6 * v 1 / 6
  !![(a : ℂ) * Complex.I, ((s2 * v 2 / 2 : ℝ) : ℂ) + ((s2 * v 3 / 2 : ℝ) : ℂ) * Complex.I, ((s2 * v 4 / 2 : ℝ) : ℂ) + ((s2 * v 5 / 2 : ℝ) : ℂ) * Complex.I;
     (-((s2 * v 2 / 2 : ℝ) : ℂ)) + ((s2 * v 3 / 2 : ℝ) : ℂ) * Complex.I, (b : ℂ) * Complex.I, ((s2 * v 6 / 2 : ℝ) : ℂ) + ((s2 * v 7 / 2 : ℝ) : ℂ) * Complex.I;
     (-((s2 * v 4 / 2 : ℝ) : ℂ)) + ((s2 * v 5 / 2 : ℝ) : ℂ) * Complex.I, (-((s2 * v 6 / 2 : ℝ) : ℂ)) + ((s2 * v 7 / 2 : ℝ) : ℂ) * Complex.I, ((-(a + b) : ℝ) : ℂ) * Complex.I]

private def su3OrthoCoord : SU3Alg ≃ₗ[ℝ] (Fin 8 → ℝ) :=
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hmem (v : Fin 8 → ℝ) : su3OrthoInvMat v ∈ SU3Alg :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [su3OrthoInvMat, Matrix.conjTranspose_apply]),
     by apply Complex.ext
        · simp [su3OrthoInvMat, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
        · simp [su3OrthoInvMat, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]; ring⟩
  { toFun := su3OrthoTo
    map_add' := fun X Y => by ext k; fin_cases k <;> (simp [su3OrthoTo]; ring)
    map_smul' := fun c X => by ext k; fin_cases k <;> (simp [su3OrthoTo]; ring)
    invFun := fun v => ⟨su3OrthoInvMat v, hmem v⟩
    left_inv := fun X => Subtype.ext <| by
      have hsk (i j : Fin 3) : (X.1 j i).re = -(X.1 i j).re ∧ (X.1 j i).im = (X.1 i j).im := by
        have h := congrFun (congrFun X.2.1 i) j
        exact ⟨by have hr := congrArg Complex.re h; simp [Matrix.conjTranspose_apply] at hr; linarith,
               by have hi := congrArg Complex.im h; simp [Matrix.conjTranspose_apply] at hi; linarith⟩
      have htr : (X.1 0 0).im + (X.1 1 1).im + (X.1 2 2).im = 0 := by
        have h := congrArg Complex.im X.2.2; simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using h
      have hs2 : ∀ r : ℝ, Real.sqrt 2 * (Real.sqrt 2 * r) = 2 * r := fun r => by linear_combination r * h2
      have hs2' : ∀ r : ℝ, Real.sqrt 2 * (Real.sqrt 2 * r / 2) = r := fun r => by linear_combination (r / 2) * h2
      have hs6' : ∀ r : ℝ, Real.sqrt 6 * (Real.sqrt 6 * r / 2) = 3 * r := fun r => by linear_combination (r / 2) * h6
      ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [su3OrthoInvMat, su3OrthoTo, hs2, hs2', hs6'] <;>
        linarith [(hsk 0 0).1, (hsk 1 1).1, (hsk 2 2).1, (hsk 0 1).1, (hsk 0 1).2, (hsk 0 2).1, (hsk 0 2).2, (hsk 1 2).1, (hsk 1 2).2, htr]
    right_inv := fun v => by
      have hs2 : ∀ r : ℝ, Real.sqrt 2 * (Real.sqrt 2 * r / 2) = r := fun r => by linear_combination (r / 2) * h2
      have h2s : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h6s : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      ext k; fin_cases k <;> simp [su3OrthoTo, su3OrthoInvMat, hs2] <;> ring_nf <;> simp [h2s, h6s] <;> ring }

private lemma su3OrthoCoord_dot (X Y : SU3Alg) : dotProduct (su3OrthoCoord X) (su3OrthoCoord Y) = (X.1ᴴ * Y.1).trace.re := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hsk (A : SU3Alg) (i j : Fin 3) : (A.1 j i).re = -(A.1 i j).re ∧ (A.1 j i).im = (A.1 i j).im := by
    have h := congrFun (congrFun A.2.1 i) j
    exact ⟨by have hr := congrArg Complex.re h; simp [Matrix.conjTranspose_apply] at hr; linarith,
           by have hi := congrArg Complex.im h; simp [Matrix.conjTranspose_apply] at hi; linarith⟩
  have htr (A : SU3Alg) : (A.1 0 0).im + (A.1 1 1).im + (A.1 2 2).im = 0 := by
    have h := congrArg Complex.im A.2.2; simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using h
  change dotProduct (su3OrthoTo X) (su3OrthoTo Y) = _
  simp only [dotProduct, Fin.sum_univ_eight, su3OrthoTo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
    Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  rw [(hsk X 0 1).1, (hsk X 0 1).2, (hsk X 0 2).1, (hsk X 0 2).2, (hsk X 1 2).1, (hsk X 1 2).2,
    (hsk Y 0 1).1, (hsk Y 0 1).2, (hsk Y 0 2).1, (hsk Y 0 2).2, (hsk Y 1 2).1, (hsk Y 1 2).2,
    show (X.1 0 0).re = 0 by linarith [(hsk X 0 0).1], show (X.1 1 1).re = 0 by linarith [(hsk X 1 1).1], show (X.1 2 2).re = 0 by linarith [(hsk X 2 2).1],
    show (Y.1 0 0).re = 0 by linarith [(hsk Y 0 0).1], show (Y.1 1 1).re = 0 by linarith [(hsk Y 1 1).1], show (Y.1 2 2).re = 0 by linarith [(hsk Y 2 2).1],
    show (X.1 2 2).im = -((X.1 0 0).im + (X.1 1 1).im) by linarith [htr X],
    show (Y.1 2 2).im = -((Y.1 0 0).im + (Y.1 1 1).im) by linarith [htr Y]]
  linear_combination (((X.1 0 0).im - (X.1 1 1).im) * ((Y.1 0 0).im - (Y.1 1 1).im) / 4 +
      (X.1 0 1).re * (Y.1 0 1).re + (X.1 0 1).im * (Y.1 0 1).im +
      (X.1 0 2).re * (Y.1 0 2).re + (X.1 0 2).im * (Y.1 0 2).im +
      (X.1 1 2).re * (Y.1 1 2).re + (X.1 1 2).im * (Y.1 1 2).im) * h2 +
    (((X.1 0 0).im + (X.1 1 1).im) * ((Y.1 0 0).im + (Y.1 1 1).im) / 4) * h6

private def e54 : (Fin 3 × Fin 3 × Fin 3) × Fin 2 ≃ Fin 54 :=
  (((Equiv.refl (Fin 3)).prodCongr finProdFinEquiv).trans finProdFinEquiv).prodCongr (Equiv.refl (Fin 2)) |>.trans finProdFinEquiv

private def triTensorOrthoCoord : TriTensorC ≃ₗ[ℝ] (Fin 54 → ℝ) :=
  let s2 := Real.sqrt 2
  have h2 : s2 * s2 = 2 := Real.mul_self_sqrt (by norm_num)
  { toFun := fun T k => let p := e54.symm k; s2 * (if p.2 = 0 then (T p.1.1 p.1.2.1 p.1.2.2).re else (T p.1.1 p.1.2.1 p.1.2.2).im)
    map_add' := fun S T => funext fun k => by dsimp only; by_cases h : (e54.symm k).2 = 0 <;> simp [h, mul_add]
    map_smul' := fun c T => funext fun k => by dsimp only; by_cases h : (e54.symm k).2 = 0 <;> (simp [h]; ring)
    invFun := fun v a b c => ⟨s2 * v (e54 ((a, b, c), 0)) / 2, s2 * v (e54 ((a, b, c), 1)) / 2⟩
    left_inv := fun T => funext fun a => funext fun b => funext fun c => by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      apply Complex.ext
      · simp only [e54.symm_apply_apply, ↓reduceIte]; linear_combination ((T a b c).re / 2) * h2
      · simp only [e54.symm_apply_apply, h10, ↓reduceIte]; linear_combination ((T a b c).im / 2) * h2
    right_inv := fun v => funext fun k => by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rcases h : e54.symm k with ⟨⟨a, b, c⟩, idx⟩
      have hk : e54 ((a, b, c), idx) = k := by rw [← h, e54.apply_symm_apply]
      by_cases hi : idx = 0
      · subst hi; dsimp only; rw [h]; simp only [↓reduceIte]; rw [hk]; linear_combination (v k / 2) * h2
      · have hi1 : idx = 1 := by omega
        subst hi1; dsimp only; rw [h]; simp only [h10, ↓reduceIte]; rw [hk]; linear_combination (v k / 2) * h2 }

private lemma triTensorOrthoCoord_dot (S T : TriTensorC) :
    dotProduct (triTensorOrthoCoord S) (triTensorOrthoCoord T) = 2 * ∑ a, ∑ b, ∑ c, (star (S a b c) * T a b c).re := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  unfold dotProduct; rw [← Equiv.sum_comp e54]; simp only [Fintype.sum_prod_type]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
  simp only [triTensorOrthoCoord, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, e54.symm_apply_apply,
    Fin.sum_univ_two, ↓reduceIte, h10, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  linear_combination ((S a b c).re * (T a b c).re + (S a b c).im * (T a b c).im) * h2

private def triToTensor : TriC ≃ₗ[ℝ] TriTensorC where
  toFun W k i j := match k with | 0 => W.1 i j | 1 => W.2.1 i j | 2 => W.2.2 i j
  map_add' W₁ W₂ := funext fun k => funext fun i => funext fun j => by fin_cases k <;> rfl
  map_smul' c W := funext fun k => funext fun i => funext fun j => by fin_cases k <;> rfl
  invFun T := (Matrix.of fun i j => T 0 i j, Matrix.of fun i j => T 1 i j, Matrix.of fun i j => T 2 i j)
  left_inv W := Prod.ext (by ext i j; rfl) (Prod.ext (by ext i j; rfl) (by ext i j; rfl))
  right_inv T := funext fun k => funext fun i => funext fun j => by fin_cases k <;> rfl

private lemma triToTensor_inner (W₁ W₂ : TriC) :
    ∑ k, ∑ i, ∑ j, (star (triToTensor W₁ k i j) * triToTensor W₂ k i j).re =
      (W₁.1ᴴ * W₂.1).trace.re + (W₁.2.1ᴴ * W₂.2.1).trace.re + (W₁.2.2ᴴ * W₂.2.2).trace.re := by
  have htr (A B : Mat3C) : ∑ i : Fin 3, ∑ j : Fin 3, (star (A i j) * B i j).re = (Aᴴ * B).trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]; exact Finset.sum_comm
  rw [Fin.sum_univ_three]; simp only [triToTensor, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, htr]

private def e133 : (Fin 8 ⊕ Fin 8 ⊕ Fin 8 ⊕ Fin 54 ⊕ Fin 1 ⊕ Fin 54) ≃ Fin 133 :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv |>.trans finSumFinEquiv) |>.trans finSumFinEquiv) |>.trans finSumFinEquiv)).trans finSumFinEquiv

private def paramOrthoCoord : E7ParamR ≃ₗ[ℝ] (Fin 133 → ℝ) :=
  let s6 := Real.sqrt 6
  have h6 : s6 * s6 = 6 := Real.mul_self_sqrt (by norm_num)
  { toFun := fun p k => match e133.symm k with
      | Sum.inl i => su3OrthoCoord p.1.1 i
      | Sum.inr (Sum.inl i) => su3OrthoCoord p.1.2.1 i
      | Sum.inr (Sum.inr (Sum.inl i)) => su3OrthoCoord p.1.2.2.1 i
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => triTensorOrthoCoord p.1.2.2.2 i
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => s6 * p.2.1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => triTensorOrthoCoord (triToTensor p.2.2) i
    map_add' := fun p q => funext fun k => by
      cases h : e133.symm k with
      | inl i => simp [h, map_add]
      | inr r => rcases r with i | i | i | i | i <;> simp [h, map_add, mul_add]
    map_smul' := fun c p => funext fun k => by
      cases h : e133.symm k with
      | inl i => simp [h, map_smul]
      | inr r => rcases r with i | i | i | i | i <;> (simp [h, map_smul]; try ring)
    invFun := fun v =>
      ((su3OrthoCoord.symm fun i => v (e133 (Sum.inl i)), su3OrthoCoord.symm fun i => v (e133 (Sum.inr (Sum.inl i))),
        su3OrthoCoord.symm fun i => v (e133 (Sum.inr (Sum.inr (Sum.inl i)))),
        triTensorOrthoCoord.symm fun i => v (e133 (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))),
       s6 * v (e133 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))) / 6,
       triToTensor.symm (triTensorOrthoCoord.symm fun i => v (e133 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))))
    left_inv := fun p => Prod.ext (Prod.ext (by simp [e133.symm_apply_apply])
        (Prod.ext (by simp [e133.symm_apply_apply]) (Prod.ext (by simp [e133.symm_apply_apply]) (by simp [e133.symm_apply_apply]))))
      (Prod.ext (by simp only [e133.symm_apply_apply]; linear_combination (p.2.1 / 6) * h6) (by simp [e133.symm_apply_apply]))
    right_inv := fun v => funext fun k => by
      have hk_eq : e133 (e133.symm k) = k := e133.apply_symm_apply k
      rcases h : e133.symm k with i | i | i | i | i | i
      · rw [h] at hk_eq; simp [h, hk_eq]
      · rw [h] at hk_eq; simp [h, hk_eq]
      · rw [h] at hk_eq; simp [h, hk_eq]
      · rw [h] at hk_eq; simp [h, hk_eq]
      · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0; rw [h] at hk_eq; simp only [h, hk_eq]; linear_combination (v k / 6) * h6
      · rw [h] at hk_eq; simp [h, hk_eq] }

private lemma paramOrthoCoord_dot (p q : E7ParamR) :
    dotProduct (paramOrthoCoord p) (paramOrthoCoord q) = e7ParamInner p q := by
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  unfold dotProduct; rw [← Equiv.sum_comp e133]
  simp only [Fintype.sum_sum_type, paramOrthoCoord, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, e133.symm_apply_apply, Fintype.sum_unique]
  change dotProduct (su3OrthoCoord p.1.1) (su3OrthoCoord q.1.1) +
    (dotProduct (su3OrthoCoord p.1.2.1) (su3OrthoCoord q.1.2.1) +
    (dotProduct (su3OrthoCoord p.1.2.2.1) (su3OrthoCoord q.1.2.2.1) +
    (dotProduct (triTensorOrthoCoord p.1.2.2.2) (triTensorOrthoCoord q.1.2.2.2) +
    ((Real.sqrt 6 * p.2.1) * (Real.sqrt 6 * q.2.1) +
     dotProduct (triTensorOrthoCoord (triToTensor p.2.2)) (triTensorOrthoCoord (triToTensor q.2.2)))))) = _
  rw [su3OrthoCoord_dot, su3OrthoCoord_dot, su3OrthoCoord_dot, triTensorOrthoCoord_dot, triTensorOrthoCoord_dot, triToTensor_inner]
  unfold e7ParamInner; linear_combination (p.2.1 * q.2.1) * h6

/-- **Orthonormal Coordinate Isomorphism `e7Coord : E7LieAlg ≃ₗ[ℝ] (Fin 133 → ℝ)`** identifying
`e7Inner X Y = -Re Tr₅₆(X * Y) / 12` with the standard Euclidean dot product on `ℝ¹³³`. -/
def e7Coord : E7LieAlg ≃ₗ[ℝ] (Fin 133 → ℝ) := e7ParamEquiv.symm.trans paramOrthoCoord

theorem dotProduct_e7Coord (X Y : E7LieAlg) : dotProduct (e7Coord X) (e7Coord Y) = e7Inner X Y := by
  obtain ⟨p, rfl⟩ := e7ParamMap_surjective X; obtain ⟨q, rfl⟩ := e7ParamMap_surjective Y
  change dotProduct (paramOrthoCoord (e7ParamEquiv.symm (e7ParamEquiv p))) (paramOrthoCoord (e7ParamEquiv.symm (e7ParamEquiv q))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, paramOrthoCoord_dot, e7Inner_param]

end
end EverythingIsALie.CompactLie.E7Lie
