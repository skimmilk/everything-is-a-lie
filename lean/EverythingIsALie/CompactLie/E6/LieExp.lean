/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.LieAlgebra
import EverythingIsALie.CompactLie.E6.WeylAndGUT
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lie Exponential `e6Exp : E6LieAlg → ℝ → CompactE6` and Rank-6 Euclidean Cartan Subalgebra

Builds on `CompactE6LieAlgebra` and `CompactE6WeylAndGUT` to establish:
1. Exact `su(3)³ ⊕ (3, 3, 3)` Ad-invariant inner product formula `e6Inner_e6ParamMat`.
2. Concrete Lie exponential `e6Exp : E6LieAlg → ℝ → CompactE6` (`t ↦ exp(t • X)`) via
   `NormedSpace.exp`, proving unitarity, Freudenthal cubic-form invariance, `e6Exp_zero`,
   `e6Exp_add`, `e6Exp_conj`, and `hasDerivAt_e6Exp_entry`.
3. Euclidean rank-6 Cartan subalgebra `e6OfCartan : (Fin 6 → ℝ) → E6LieAlg` matching `e6TorusV`,
   `e6TorusAngle`, and `e6Torus`, together with concrete `CompactE6` realization of all `51,840`
   elements of `W(E₆)` on `e6OfCartan` (`compactE6_realizes_all_weyl_cartan`).
-/

namespace EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.F4Weyl
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6GUT
noncomputable section

/-! ### 1. Exact Inner Product Formula on `su(3)³ ⊕ (3, 3, 3)` -/

private lemma su3_comp_trace (X₁ X₂ X₃ Y₁ Y₂ Y₃ : Mat3C) (hX1 : X₁.trace = 0) (hX2 : X₂.trace = 0)
    (hX3 : X₃.trace = 0) (hY1 : Y₁.trace = 0) (hY2 : Y₂.trace = 0) (hY3 : Y₃.trace = 0) :
    (∑ a : Fin 3, ∑ b : Fin 3, (X₁ * (Y₁ * (Matrix.single a b (1 : ℂ) : Mat3C) - (Matrix.single a b (1 : ℂ) : Mat3C) * Y₂) -
        (Y₁ * (Matrix.single a b (1 : ℂ) : Mat3C) - (Matrix.single a b (1 : ℂ) : Mat3C) * Y₂) * X₂) a b) +
    (∑ a : Fin 3, ∑ b : Fin 3, (X₂ * (Y₂ * (Matrix.single a b (1 : ℂ) : Mat3C) - (Matrix.single a b (1 : ℂ) : Mat3C) * Y₃) -
        (Y₂ * (Matrix.single a b (1 : ℂ) : Mat3C) - (Matrix.single a b (1 : ℂ) : Mat3C) * Y₃) * X₃) a b) +
    (∑ a : Fin 3, ∑ b : Fin 3, (X₃ * (Y₃ * (Matrix.single a b (1 : ℂ) : Mat3C) - (Matrix.single a b (1 : ℂ) : Mat3C) * Y₁) -
        (Y₃ * (Matrix.single a b (1 : ℂ) : Mat3C) - (Matrix.single a b (1 : ℂ) : Mat3C) * Y₁) * X₁) a b) =
      6 * ((X₁ * Y₁).trace + (X₂ * Y₂).trace + (X₃ * Y₃).trace) := by
  have hblk (P Q R S : Mat3C) (hP : P.trace = 0) (hQ : Q.trace = 0) (hR : R.trace = 0) (hS : S.trace = 0) :
      ∑ a : Fin 3, ∑ b : Fin 3, (P * (R * (Matrix.single a b (1 : ℂ) : Mat3C) - (Matrix.single a b (1 : ℂ) : Mat3C) * S) -
        (R * (Matrix.single a b (1 : ℂ) : Mat3C) - (Matrix.single a b (1 : ℂ) : Mat3C) * S) * Q) a b =
        3 * (P * R).trace + 3 * (Q * S).trace := by
    have hE (A B : Mat3C) (a b : Fin 3) : (A * (Matrix.single a b (1 : ℂ) : Mat3C) * B) a b = A a a * B b b := by
      simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single b (fun k _ hk => by simp [Finset.sum_eq_zero, hk.symm]) (fun h => (h (Finset.mem_univ _)).elim),
        Finset.sum_eq_single a (fun k _ hk => by simp [hk.symm]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
    have hL (A : Mat3C) (a b : Fin 3) : (A * (Matrix.single a b (1 : ℂ) : Mat3C)) a b = A a a := by
      simpa only [Matrix.mul_one, Matrix.one_apply_eq, mul_one] using hE A 1 a b
    have hR' (B : Mat3C) (a b : Fin 3) : ((Matrix.single a b (1 : ℂ) : Mat3C) * B) a b = B b b := by
      simpa only [Matrix.one_mul, Matrix.one_apply_eq, one_mul] using hE 1 B a b
    have hterm (a b : Fin 3) :
        (P * (R * (Matrix.single a b (1 : ℂ) : Mat3C) - (Matrix.single a b (1 : ℂ) : Mat3C) * S) -
          (R * (Matrix.single a b (1 : ℂ) : Mat3C) - (Matrix.single a b (1 : ℂ) : Mat3C) * S) * Q) a b =
          (P * R) a a - P a a * S b b - R a a * Q b b + (S * Q) b b := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply,
        ← Matrix.mul_assoc P R, ← Matrix.mul_assoc P, Matrix.mul_assoc _ S,
        hL (P * R), hE P S, hE R Q, hR' (S * Q)]; ring
    simp_rw [hterm]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    change 3 * (P * R).trace + -(P.trace * S.trace) + -(R.trace * Q.trace) + 3 * (S * Q).trace = _
    rw [hP, hQ, hR, hS, Matrix.trace_mul_comm S Q]; ring
  rw [hblk X₁ X₂ Y₁ Y₂ hX1 hX2 hY1 hY2, hblk X₂ X₃ Y₂ Y₃ hX2 hX3 hY2 hY3, hblk X₃ X₁ Y₃ Y₁ hX3 hX1 hY3 hY1]; ring

private lemma triTensor_comp_trace (T S : TriTensor) :
    (∑ a : Fin 3, ∑ b : Fin 3, (triTensorMap T (triTensorMap S (Matrix.single a b 1, 0, 0))).1 a b) +
    (∑ a : Fin 3, ∑ b : Fin 3, (triTensorMap T (triTensorMap S (0, Matrix.single a b 1, 0))).2.1 a b) +
    (∑ a : Fin 3, ∑ b : Fin 3, (triTensorMap T (triTensorMap S (0, 0, Matrix.single a b 1))).2.2 a b) =
      -6 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (star (T i j k) * S i j k + T i j k * star (S i j k)) := by
  have heps_sq (p q : Fin 3) : ∑ x : Fin 3, ∑ y : Fin 3, triEps x p y * triEps x q y = if p = q then 2 else 0 := by
    fin_cases p <;> fin_cases q <;> (simp [Fin.sum_univ_three, triEps, triEpsZ]; try norm_num)
  have hLH (U V : TriTensor) :
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 3, ∑ c : Fin 3, ∑ k : Fin 3,
        triEps b r c * U a r k * (∑ x : Fin 3, ∑ y : Fin 3, ∑ z : Fin 3, triEps y x c * star (V z x k) * (Matrix.single a b (1 : ℂ) : Mat3C) z y) =
      2 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, U i j k * star (V i j k) := by
    have hstep (a b : Fin 3) :
        ∑ r : Fin 3, ∑ c : Fin 3, ∑ k : Fin 3,
          triEps b r c * U a r k * (∑ x : Fin 3, ∑ y : Fin 3, ∑ z : Fin 3, triEps y x c * star (V z x k) * (Matrix.single a b (1 : ℂ) : Mat3C) z y) =
        ∑ r : Fin 3, ∑ c : Fin 3, ∑ k : Fin 3, ∑ x : Fin 3, triEps b r c * triEps b x c * (U a r k * star (V a x k)) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single b (fun y _ hy => Finset.sum_eq_zero fun z _ => by simp [hy.symm]) (fun h => (h (Finset.mem_univ _)).elim),
        Finset.sum_eq_single a (fun z _ hz => by simp [hz.symm]) (fun h => (h (Finset.mem_univ _)).elim)]
      simp only [and_self, ↓reduceIte, mul_one]; ring
    simp_rw [hstep]
    calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 3, ∑ c : Fin 3, ∑ k : Fin 3, ∑ x : Fin 3,
          triEps b r c * triEps b x c * (U a r k * star (V a x k))
        = ∑ a : Fin 3, ∑ r : Fin 3, ∑ k : Fin 3, ∑ x : Fin 3,
            (∑ b : Fin 3, ∑ c : Fin 3, triEps b r c * triEps b x c) * (U a r k * star (V a x k)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
          simp_rw [Finset.sum_mul]
      _ = 2 * ∑ a : Fin 3, ∑ r : Fin 3, ∑ k : Fin 3, U a r k * star (V a r k) := by
          simp only [heps_sq, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  have hHL (U V : TriTensor) :
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 3, ∑ c : Fin 3, ∑ k : Fin 3,
        triEps c r a * star (U k r b) * (∑ x : Fin 3, ∑ y : Fin 3, ∑ z : Fin 3, triEps c x y * V k x z * (Matrix.single a b (1 : ℂ) : Mat3C) y z) =
      2 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, star (U i j k) * V i j k := by
    have hstep (a b : Fin 3) :
        ∑ r : Fin 3, ∑ c : Fin 3, ∑ k : Fin 3,
          triEps c r a * star (U k r b) * (∑ x : Fin 3, ∑ y : Fin 3, ∑ z : Fin 3, triEps c x y * V k x z * (Matrix.single a b (1 : ℂ) : Mat3C) y z) =
        ∑ r : Fin 3, ∑ c : Fin 3, ∑ k : Fin 3, ∑ x : Fin 3, triEps c r a * triEps c x a * (star (U k r b) * V k x b) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single a (fun y _ hy => Finset.sum_eq_zero fun z _ => by simp [hy.symm]) (fun h => (h (Finset.mem_univ _)).elim),
        Finset.sum_eq_single b (fun z _ hz => by simp [hz.symm]) (fun h => (h (Finset.mem_univ _)).elim)]
      simp only [and_self, ↓reduceIte, mul_one]; ring
    simp_rw [hstep]
    calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 3, ∑ c : Fin 3, ∑ k : Fin 3, ∑ x : Fin 3,
          triEps c r a * triEps c x a * (star (U k r b) * V k x b)
        = ∑ k : Fin 3, ∑ r : Fin 3, ∑ b : Fin 3, ∑ x : Fin 3,
            (∑ c : Fin 3, ∑ a : Fin 3, triEps c r a * triEps c x a) * (star (U k r b) * V k x b) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; arg 2; ext r; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; arg 2; ext r; arg 2; ext c; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; arg 2; ext r; arg 2; ext c; arg 2; ext k; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; arg 2; ext r; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; arg 2; ext r; arg 2; ext k; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = 2 * ∑ k : Fin 3, ∑ r : Fin 3, ∑ b : Fin 3, star (U k r b) * V k r b := by
          simp only [heps_sq, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  have hcyc1 (f : Fin 3 → Fin 3 → Fin 3 → ℂ) :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, f k i j) = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, f i j k := by
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hcyc2 (f : Fin 3 → Fin 3 → Fin 3 → ℂ) :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, f j k i) = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, f i j k := by
    rw [← hcyc1 f]; exact hcyc1 (fun a b c => f c a b)
  have h1 : ∑ a : Fin 3, ∑ b : Fin 3, (triTensorMap T (triTensorMap S (Matrix.single a b 1, 0, 0))).1 a b =
      -2 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (star (T i j k) * S i j k + T i j k * star (S i j k)) := by
    simp only [triTensorMap, triTensorL, triTensorH, Prod.fst_sub, Prod.snd_sub, Matrix.sub_apply, Matrix.of_apply,
      Matrix.zero_apply, zero_sub, sub_zero, mul_neg, Finset.sum_neg_distrib, Finset.sum_sub_distrib, mul_zero, Finset.sum_const_zero]
    have ha := hLH T S; have hb := hHL (fun i j k => T j k i) (fun i j k => S j k i)
    rw [hcyc2 (fun i j k => star (T i j k) * S i j k)] at hb
    rw [ha, hb]; simp only [Finset.sum_add_distrib]; ring
  have h2 : ∑ a : Fin 3, ∑ b : Fin 3, (triTensorMap T (triTensorMap S (0, Matrix.single a b 1, 0))).2.1 a b =
      -2 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (star (T i j k) * S i j k + T i j k * star (S i j k)) := by
    simp only [triTensorMap, triTensorL, triTensorH, Prod.fst_sub, Prod.snd_sub, Matrix.sub_apply, Matrix.of_apply,
      Matrix.zero_apply, zero_sub, sub_zero, mul_neg, Finset.sum_neg_distrib, Finset.sum_sub_distrib, mul_zero, Finset.sum_const_zero]
    have ha := hLH (fun i j k => T k i j) (fun i j k => S k i j); have hb := hHL T S
    rw [hcyc1 (fun i j k => T i j k * star (S i j k))] at ha
    rw [ha, hb]; simp only [Finset.sum_add_distrib]; ring
  have h3 : ∑ a : Fin 3, ∑ b : Fin 3, (triTensorMap T (triTensorMap S (0, 0, Matrix.single a b 1))).2.2 a b =
      -2 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (star (T i j k) * S i j k + T i j k * star (S i j k)) := by
    simp only [triTensorMap, triTensorL, triTensorH, Prod.fst_sub, Prod.snd_sub, Matrix.sub_apply, Matrix.of_apply,
      Matrix.zero_apply, zero_sub, sub_zero, mul_neg, Finset.sum_neg_distrib, Finset.sum_sub_distrib, mul_zero, Finset.sum_const_zero]
    have ha := hLH (fun i j k => T j k i) (fun i j k => S j k i); have hb := hHL (fun i j k => T k i j) (fun i j k => S k i j)
    rw [hcyc2 (fun i j k => T i j k * star (S i j k))] at ha; rw [hcyc1 (fun i j k => star (T i j k) * S i j k)] at hb
    rw [ha, hb]; simp only [Finset.sum_add_distrib]; ring
  rw [h1, h2, h3]; ring

/-- **Exact Ad-Invariant Inner Product Formula on `E6LieAlg = su(3)³ ⊕ (3, 3, 3)`:**
`e6Inner X Y = -Re(Tr(X₁ Y₁) + Tr(X₂ Y₂) + Tr(X₃ Y₃)) + 2 ∑ Re(T*_{ijk} S_{ijk})`. -/
theorem e6Inner_e6ParamMat (X₁ X₂ X₃ Y₁ Y₂ Y₃ : su3Submodule) (T S : TriTensor) :
    e6Inner (e6ParamMat X₁.1 X₂.1 X₃.1 T) (e6ParamMat Y₁.1 Y₂.1 Y₃.1 S) =
      -((X₁.1 * Y₁.1).trace + (X₂.1 * Y₂.1).trace + (X₃.1 * Y₃.1).trace).re +
        2 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (star (T i j k) * S i j k).re := by
  have hcomp : e6ParamMat X₁.1 X₂.1 X₃.1 T * e6ParamMat Y₁.1 Y₂.1 Y₃.1 S =
      triEndMat (e6ParamTri X₁.1 X₂.1 X₃.1 T ∘ e6ParamTri Y₁.1 Y₂.1 Y₃.1 S) :=
    (triEndMat_comp (e6ParamTri_add _ _ _ _) (e6ParamTri_smul _ _ _ _) (e6ParamTri_add _ _ _ _) (e6ParamTri_smul _ _ _ _)).symm
  have htr := triEndMat_trace (f := e6ParamTri X₁.1 X₂.1 X₃.1 T ∘ e6ParamTri Y₁.1 Y₂.1 Y₃.1 S)
    (fun M N => by simp only [Function.comp_apply, e6ParamTri_add])
    (fun c M => by simp only [Function.comp_apply, e6ParamTri_smul])
  rw [e6Inner, hcomp, htr]
  have h0m : (Matrix.of fun _ _ : Fin 3 => (0 : ℂ)) = 0 := by ext; rfl
  have hcross1 (a b : Fin 3) : (e6ParamTri X₁.1 X₂.1 X₃.1 T (e6ParamTri Y₁.1 Y₂.1 Y₃.1 S (Matrix.single a b 1, 0, 0))).1 a b =
      (su3TriMap X₁.1 X₂.1 X₃.1 (su3TriMap Y₁.1 Y₂.1 Y₃.1 (Matrix.single a b 1, 0, 0))).1 a b + (triTensorMap T (triTensorMap S (Matrix.single a b 1, 0, 0))).1 a b := by
    simp only [e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply, Matrix.zero_mul, mul_zero, Finset.sum_const_zero, h0m, sub_zero, zero_add, add_zero]
  have hcross2 (a b : Fin 3) : (e6ParamTri X₁.1 X₂.1 X₃.1 T (e6ParamTri Y₁.1 Y₂.1 Y₃.1 S (0, Matrix.single a b 1, 0))).2.1 a b =
      (su3TriMap X₁.1 X₂.1 X₃.1 (su3TriMap Y₁.1 Y₂.1 Y₃.1 (0, Matrix.single a b 1, 0))).2.1 a b + (triTensorMap T (triTensorMap S (0, Matrix.single a b 1, 0))).2.1 a b := by
    simp only [e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply, Matrix.zero_mul, mul_zero, Finset.sum_const_zero, h0m, sub_zero, zero_add, add_zero]
  have hcross3 (a b : Fin 3) : (e6ParamTri X₁.1 X₂.1 X₃.1 T (e6ParamTri Y₁.1 Y₂.1 Y₃.1 S (0, 0, Matrix.single a b 1))).2.2 a b =
      (su3TriMap X₁.1 X₂.1 X₃.1 (su3TriMap Y₁.1 Y₂.1 Y₃.1 (0, 0, Matrix.single a b 1))).2.2 a b + (triTensorMap T (triTensorMap S (0, 0, Matrix.single a b 1))).2.2 a b := by
    simp only [e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply, Matrix.zero_mul, mul_zero, Finset.sum_const_zero, h0m, sub_zero, zero_add, add_zero]
  simp only [Function.comp_apply, hcross1, hcross2, hcross3, Finset.sum_add_distrib]
  have hsu := su3_comp_trace X₁.1 X₂.1 X₃.1 Y₁.1 Y₂.1 Y₃.1 X₁.2.2 X₂.2.2 X₃.2.2 Y₁.2.2 Y₂.2.2 Y₃.2.2
  have hten := triTensor_comp_trace T S
  have hcomb :
      ((∑ a, ∑ b, (su3TriMap X₁.1 X₂.1 X₃.1 (su3TriMap Y₁.1 Y₂.1 Y₃.1 (Matrix.single a b 1, 0, 0))).1 a b) +
        (∑ a, ∑ b, (triTensorMap T (triTensorMap S (Matrix.single a b 1, 0, 0))).1 a b)) +
      ((∑ a, ∑ b, (su3TriMap X₁.1 X₂.1 X₃.1 (su3TriMap Y₁.1 Y₂.1 Y₃.1 (0, Matrix.single a b 1, 0))).2.1 a b) +
        (∑ a, ∑ b, (triTensorMap T (triTensorMap S (0, Matrix.single a b 1, 0))).2.1 a b)) +
      ((∑ a, ∑ b, (su3TriMap X₁.1 X₂.1 X₃.1 (su3TriMap Y₁.1 Y₂.1 Y₃.1 (0, 0, Matrix.single a b 1))).2.2 a b) +
        (∑ a, ∑ b, (triTensorMap T (triTensorMap S (0, 0, Matrix.single a b 1))).2.2 a b)) =
      6 * ((X₁.1 * Y₁.1).trace + (X₂.1 * Y₂.1).trace + (X₃.1 * Y₃.1).trace) -
      6 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (star (T i j k) * S i j k + T i j k * star (S i j k)) := by
    simp only [su3TriMap] at *; linear_combination hsu + hten
  rw [hcomb]
  have hre (z w : ℂ) : (star z * w + z * star w).re = 2 * (star z * w).re := by simp; ring
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.re_sum, hre, ← Finset.mul_sum]; ring

/-! ### 2. Concrete Lie Exponential `e6Exp : E6LieAlg → ℝ → CompactE6` -/

/-- Continuous `ℝ`-linear endomorphism of `Vec27C` given by left multiplication by `X : Mat27C`. -/
def mat27CLM (X : Mat27C) : Vec27C →L[ℝ] Vec27C := ((Matrix.mulVecLin X).restrictScalars ℝ).toContinuousLinearMap
@[simp] lemma mat27CLM_apply (X : Mat27C) (v : Vec27C) : mat27CLM X v = X *ᵥ v := rfl

/-- Operator exponential `t ↦ exp(t • X)` on `Vec27C`. -/
def e6ExpCLM (X : Mat27C) (t : ℝ) : Vec27C →L[ℝ] Vec27C := NormedSpace.exp (t • mat27CLM X)

lemma e6ExpCLM_zero (X : Mat27C) : e6ExpCLM X 0 = 1 := by
  rw [e6ExpCLM, show (0 : ℝ) • mat27CLM X = 0 by ext w; simp, NormedSpace.exp_zero]

private lemma e6ExpCLM_comm_mat (X : Mat27C) (s : ℝ) : e6ExpCLM X s * mat27CLM X = mat27CLM X * e6ExpCLM X s :=
  (Commute.exp_left (show Commute (s • mat27CLM X) (mat27CLM X) by ext v; simp [map_smul])).eq

private lemma hasDerivAt_e6ExpCLM (X : Mat27C) (s : ℝ) :
    HasDerivAt (e6ExpCLM X) (mat27CLM X * e6ExpCLM X s) s :=
  hasDerivAt_exp_smul_const' (mat27CLM X) s

lemma hasDerivAt_e6ExpCLM_apply (X : Mat27C) (v : Vec27C) (s : ℝ) :
    HasDerivAt (fun t : ℝ => e6ExpCLM X t v) (X *ᵥ e6ExpCLM X s v) s :=
  (ContinuousLinearMap.apply ℝ Vec27C v).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_e6ExpCLM X s)

lemma hasDerivAt_e6ExpCLM_neg (X : Mat27C) (s : ℝ) :
    HasDerivAt (fun t : ℝ => e6ExpCLM X (-t)) (-(e6ExpCLM X (-s) * mat27CLM X)) s :=
  ((hasDerivAt_e6ExpCLM X (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by rw [← e6ExpCLM_comm_mat, neg_one_smul])

lemma e6ExpCLM_add (X : Mat27C) (s t : ℝ) : e6ExpCLM X (s + t) = e6ExpCLM X s * e6ExpCLM X t := by
  let F : ℝ → (Vec27C →L[ℝ] Vec27C) := fun u => e6ExpCLM X (s + u) * e6ExpCLM X (t - u)
  have h1 (u : ℝ) : HasDerivAt (fun r => e6ExpCLM X (s + r)) (e6ExpCLM X (s + u) * mat27CLM X) u :=
    ((hasDerivAt_e6ExpCLM X (s + u)).scomp u ((hasDerivAt_id u).const_add s)).congr_deriv (by rw [one_smul, e6ExpCLM_comm_mat])
  have h2 (u : ℝ) : HasDerivAt (fun r => e6ExpCLM X (t - r)) (-(mat27CLM X * e6ExpCLM X (t - u))) u :=
    ((hasDerivAt_e6ExpCLM X (t - u)).scomp u ((hasDerivAt_id u).const_sub t)).congr_deriv (by simp)
  have hF (u : ℝ) : HasDerivAt F 0 u := ((h1 u).mul (h2 u)).congr_deriv (by rw [mul_assoc, ← mul_add, add_neg_cancel, mul_zero])
  simpa [F, e6ExpCLM_zero] using is_const_of_deriv_eq_zero (fun u => (hF u).differentiableAt) (fun u => (hF u).deriv) t 0

private lemma e6ExpCLM_smul_complex (X : Mat27C) (t : ℝ) (c : ℂ) (v : Vec27C) :
    e6ExpCLM X t (c • v) = c • e6ExpCLM X t v := by
  let G (s : ℝ) : Vec27C := e6ExpCLM X (-s) (c • e6ExpCLM X s v)
  let hsmul : Vec27C →L[ℝ] Vec27C :=
    ({ toFun := fun w => c • w, map_add' := fun a b => smul_add c a b,
       map_smul' := fun r w => by funext i; simp [Complex.real_smul]; ring } : Vec27C →ₗ[ℝ] Vec27C).toContinuousLinearMap
  have hG (s : ℝ) : HasDerivAt G 0 s := by
    have hc : HasDerivAt (fun r => c • e6ExpCLM X r v) (c • (X *ᵥ e6ExpCLM X s v)) s :=
      hsmul.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_e6ExpCLM_apply X v s)
    refine ((hasDerivAt_e6ExpCLM_neg X s).clm_apply hc).congr_deriv ?_
    change -(e6ExpCLM X (-s) (X *ᵥ (c • e6ExpCLM X s v))) + e6ExpCLM X (-s) (c • (X *ᵥ e6ExpCLM X s v)) = 0
    rw [Matrix.mulVec_smul, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hG s).differentiableAt) (fun s => (hG s).deriv) t 0
  rw [show G 0 = c • v by simp [G, e6ExpCLM_zero]] at hconst
  have h1 := congrArg (e6ExpCLM X t) hconst
  rw [show e6ExpCLM X t (G t) = c • e6ExpCLM X t v by
    change (e6ExpCLM X t * e6ExpCLM X (-t)) _ = _; rw [← e6ExpCLM_add, add_neg_cancel, e6ExpCLM_zero]; rfl] at h1
  exact h1.symm

private lemma hasDerivAt_star_real {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun t => star (f t)) (star f') s :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s h

private lemma hasDerivAt_det3 (A A' : ℝ → Mat3C) {s : ℝ}
    (h : ∀ i j : Fin 3, HasDerivAt (fun t => A t i j) (A' s i j) s) :
    HasDerivAt (fun t => (A t).det) (((A s).adjugate * A' s).trace) s := by
  have hmul3 (a b c : ℝ → ℂ) (a' b' c' : ℂ) (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) (hc : HasDerivAt c c' s) :
      HasDerivAt (fun t => a t * b t * c t) (a' * b s * c s + a s * b' * c s + a s * b s * c') s :=
    ((ha.mul hb).mul hc).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hd : (fun t => (A t).det) = fun t =>
      A t 0 0 * A t 1 1 * A t 2 2 - A t 0 0 * A t 1 2 * A t 2 1 - A t 0 1 * A t 1 0 * A t 2 2 +
      A t 0 1 * A t 1 2 * A t 2 0 + A t 0 2 * A t 1 0 * A t 2 1 - A t 0 2 * A t 1 1 * A t 2 0 :=
    funext fun t => by simp [Matrix.det_fin_three]
  rw [hd]
  have h1 := (((((hmul3 _ _ _ _ _ _ (h 0 0) (h 1 1) (h 2 2)).sub (hmul3 _ _ _ _ _ _ (h 0 0) (h 1 2) (h 2 1))).sub
    (hmul3 _ _ _ _ _ _ (h 0 1) (h 1 0) (h 2 2))).add (hmul3 _ _ _ _ _ _ (h 0 1) (h 1 2) (h 2 0))).add
    (hmul3 _ _ _ _ _ _ (h 0 2) (h 1 0) (h 2 1))).sub (hmul3 _ _ _ _ _ _ (h 0 2) (h 1 1) (h 2 0))
  refine h1.congr_deriv ?_
  simp [Matrix.trace, Matrix.diag_apply, Matrix.adjugate_fin_three, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; ring

private lemma hasDerivAt_trace_mul3 (A B C A' B' C' : ℝ → Mat3C) {s : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' s i j) s)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (B' s i j) s)
    (hC : ∀ i j, HasDerivAt (fun t => C t i j) (C' s i j) s) :
    HasDerivAt (fun t => (A t * B t * C t).trace)
      ((B s * C s * A' s).trace + (C s * A s * B' s).trace + (A s * B s * C' s).trace) s := by
  have heq : (fun t => (A t * B t * C t).trace) = fun t =>
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A t i j * B t j k * C t k i := funext fun t => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  rw [heq]
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ => ((hA i j).mul (hB j k)).mul (hC k i)
  refine hd.congr_deriv ?_
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring

def e6ExpMat (X : Mat27C) (t : ℝ) : Mat27C := Matrix.of fun i j => e6ExpCLM X t (Pi.single j 1) i

lemma e6ExpMat_mulVec (X : Mat27C) (t : ℝ) (v : Vec27C) : e6ExpMat X t *ᵥ v = e6ExpCLM X t v := by
  have hv : v = ∑ j : Fin 27, v j • Pi.single j (1 : ℂ) := funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp_rw [e6ExpCLM_smul_complex]; funext i; simp [e6ExpMat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma e6ExpMat_mem_unitary (X : E6LieAlg) (t : ℝ) : e6ExpMat X.1 t ∈ Matrix.unitaryGroup (Fin 27) ℂ := by
  have hdot (u v : Vec27C) : dotProduct (vecConj (e6ExpCLM X.1 t u)) (e6ExpCLM X.1 t v) = dotProduct (vecConj u) v := by
    let f (s : ℝ) : ℂ := dotProduct (vecConj (e6ExpCLM X.1 s u)) (e6ExpCLM X.1 s v)
    have hf (s : ℝ) : HasDerivAt f 0 s := by
      have hc (w : Vec27C) (i : Fin 27) : HasDerivAt (fun r => e6ExpCLM X.1 r w i) ((X.1 *ᵥ e6ExpCLM X.1 s w) i) s :=
        hasDerivAt_pi.mp (hasDerivAt_e6ExpCLM_apply X.1 w s) i
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivAt_star_real (hc u i)).mul (hc v i)
      refine hs.congr_deriv ?_; rw [Finset.sum_add_distrib]
      have hskew : ∀ a b : Vec27C, dotProduct (vecConj (X.1 *ᵥ a)) b + dotProduct (vecConj a) (X.1 *ᵥ b) = 0 := fun a b => by
        have h1 : dotProduct (vecConj (X.1 *ᵥ a)) b = dotProduct (vecConj a) (X.1ᴴ *ᵥ b) := by
          simp only [dotProduct, vecConj, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, X.2.1, Matrix.neg_mulVec, dotProduct_neg, neg_add_cancel]
      exact hskew (e6ExpCLM X.1 s u) (e6ExpCLM X.1 s v)
    simpa [f, e6ExpCLM_zero] using is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
  rw [Matrix.mem_unitaryGroup_iff']; ext i j
  have h := hdot (Pi.single i 1) (Pi.single j 1)
  rw [← e6ExpMat_mulVec, ← e6ExpMat_mulVec] at h
  have hL : dotProduct (vecConj (e6ExpMat X.1 t *ᵥ Pi.single i 1)) (e6ExpMat X.1 t *ᵥ Pi.single j 1) =
      ((e6ExpMat X.1 t)ᴴ * e6ExpMat X.1 t) i j := by
    simp [dotProduct, vecConj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec_single]
  have hR : dotProduct (vecConj (Pi.single i 1 : Vec27C)) (Pi.single j 1) = (1 : Mat27C) i j := by
    simp [dotProduct, vecConj, Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [hL, hR] at h; exact h

private lemma e6ExpMat_preserves_albertDetC (X : E6LieAlg) (t : ℝ) (v : Vec27C) :
    albertDetC (e6ExpMat X.1 t *ᵥ v) = albertDetC v := by
  rw [albertDetC_eq_triCubic, albertDetC_eq_triCubic, e6ExpMat_mulVec]
  let M (s : ℝ) : TriC := albertToTri (e6ExpCLM X.1 s v)
  let M' (s : ℝ) : TriC := matToTriOp X.1 (M s)
  have hM (s : ℝ) :
      (∀ i j, HasDerivAt (fun r => (M r).1 i j) ((M' s).1 i j) s) ∧
      (∀ i j, HasDerivAt (fun r => (M r).2.1 i j) ((M' s).2.1 i j) s) ∧
      (∀ i j, HasDerivAt (fun r => (M r).2.2 i j) ((M' s).2.2 i j) s) := by
    have hcomp (L : Vec27C →ₗ[ℝ] ℂ) : HasDerivAt (fun r => L (e6ExpCLM X.1 r v)) (L (X.1 *ᵥ e6ExpCLM X.1 s v)) s :=
      L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_e6ExpCLM_apply X.1 v s)
    have hM' : M' s = albertToTri (X.1 *ᵥ e6ExpCLM X.1 s v) := by simp [M', M, matToTriOp, triToAlbert_albertToTri]
    have hsm (r : ℝ) (w : Vec27C) : albertToTri (r • w) = (r : ℂ) • albertToTri w := by
      have h := albertToTri_smul (r : ℂ) w; simpa [Complex.real_smul] using h
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · let L1 : Vec27C →ₗ[ℝ] ℂ := LinearMap.mk (AddHom.mk (fun w => (albertToTri w).1 i j) fun a b => by simp [albertToTri_add]) fun r a => by simp [hsm, Complex.real_smul]
      rw [hM']; exact hcomp L1
    · let L2 : Vec27C →ₗ[ℝ] ℂ := LinearMap.mk (AddHom.mk (fun w => (albertToTri w).2.1 i j) fun a b => by simp [albertToTri_add]) fun r a => by simp [hsm, Complex.real_smul]
      rw [hM']; exact hcomp L2
    · let L3 : Vec27C →ₗ[ℝ] ℂ := LinearMap.mk (AddHom.mk (fun w => (albertToTri w).2.2 i j) fun a b => by simp [albertToTri_add]) fun r a => by simp [hsm, Complex.real_smul]
      rw [hM']; exact hcomp L3
  have hf (s : ℝ) : HasDerivAt (fun r => triCubic (M r)) 0 s := by
    obtain ⟨h1, h2, h3⟩ := hM s
    have hd := (((hasDerivAt_det3 (fun r => (M r).1) (fun r => (M' r).1) h1).add
      (hasDerivAt_det3 (fun r => (M r).2.1) (fun r => (M' r).2.1) h2)).add
      (hasDerivAt_det3 (fun r => (M r).2.2) (fun r => (M' r).2.2) h3)).sub
      (hasDerivAt_trace_mul3 (fun r => (M r).1) (fun r => (M r).2.1) (fun r => (M r).2.2)
        (fun r => (M' r).1) (fun r => (M' r).2.1) (fun r => (M' r).2.2) h1 h2 h3)
    refine hd.congr_deriv ?_
    have hzero := ((mem_E6LieAlg_iff_tri X.1).mp X.2).2 (M s)
    simp only [triCubicDeriv, Matrix.sub_mul, Matrix.trace_sub] at hzero
    dsimp only [M']; linear_combination hzero
  have hc := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
  change triCubic (albertToTri (e6ExpCLM X.1 t v)) = triCubic (albertToTri v)
  simpa only [M, e6ExpCLM_zero, one_apply_eq_self] using hc

/-- **Concrete Lie Exponential `e6Exp : E6LieAlg → ℝ → CompactE6`** (`t ↦ exp(t • X)`). -/
def e6Exp (X : E6LieAlg) (t : ℝ) : CompactE6 :=
  ⟨⟨e6ExpMat X.1 t, e6ExpMat_mem_unitary X t⟩, e6ExpMat_preserves_albertDetC X t⟩

theorem e6Exp_zero (X : E6LieAlg) : e6Exp X 0 = 1 :=
  Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change e6ExpMat X.1 0 *ᵥ Pi.single j 1 = (1 : Mat27C) *ᵥ Pi.single j 1
    rw [e6ExpMat_mulVec, e6ExpCLM_zero, Matrix.one_mulVec]; rfl

theorem e6Exp_add (X : E6LieAlg) (s t : ℝ) : e6Exp X (s + t) = e6Exp X s * e6Exp X t :=
  Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change e6ExpMat X.1 (s + t) *ᵥ Pi.single j 1 = (e6ExpMat X.1 s * e6ExpMat X.1 t) *ᵥ Pi.single j 1
    rw [← Matrix.mulVec_mulVec, e6ExpMat_mulVec, e6ExpMat_mulVec, e6ExpMat_mulVec, e6ExpCLM_add]; rfl

theorem e6Exp_conj (g : CompactE6) (X : E6LieAlg) (t : ℝ) :
    g * e6Exp X t * g⁻¹ = e6Exp (e6Ad g X) t :=
  Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change (g.1.1 * e6ExpMat X.1 t * (g.1⁻¹).1) *ᵥ Pi.single j 1 = e6ExpMat (e6Ad g X).1 t *ᵥ Pi.single j 1
    rw [unit_inv_val g.1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e6ExpMat_mulVec, e6ExpMat_mulVec]
    set v : Vec27C := g.1.1ᴴ *ᵥ Pi.single j 1
    let G (s : ℝ) : Vec27C := e6ExpCLM (e6Ad g X).1 (-s) (g.1.1 *ᵥ e6ExpCLM X.1 s v)
    have hG (s : ℝ) : HasDerivAt G 0 s := by
      have hg : HasDerivAt (fun r => g.1.1 *ᵥ e6ExpCLM X.1 r v) (g.1.1 *ᵥ (X.1 *ᵥ e6ExpCLM X.1 s v)) s :=
        (mat27CLM g.1.1).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_e6ExpCLM_apply X.1 v s)
      refine ((hasDerivAt_e6ExpCLM_neg (e6Ad g X).1 s).clm_apply hg).congr_deriv ?_
      change -(e6ExpCLM (e6Ad g X).1 (-s) ((e6Ad g X).1 *ᵥ (g.1.1 *ᵥ e6ExpCLM X.1 s v))) +
        e6ExpCLM (e6Ad g X).1 (-s) (g.1.1 *ᵥ (X.1 *ᵥ e6ExpCLM X.1 s v)) = 0
      have hAd : (e6Ad g X).1 *ᵥ (g.1.1 *ᵥ e6ExpCLM X.1 s v) = g.1.1 *ᵥ (X.1 *ᵥ e6ExpCLM X.1 s v) := by
        change (g.1.1 * X.1 * g.1.1ᴴ) *ᵥ _ = _
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, unit_h_mul g.1, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      rw [hAd, neg_add_cancel]
    have hconst := is_const_of_deriv_eq_zero (fun s => (hG s).differentiableAt) (fun s => (hG s).deriv) t 0
    have h0 : G 0 = Pi.single j 1 := by
      simp only [G, neg_zero, e6ExpCLM_zero, one_apply_eq_self, v, Matrix.mulVec_mulVec, unit_mul_h g.1, Matrix.one_mulVec]
    rw [h0] at hconst
    have h1 := congrArg (e6ExpCLM (e6Ad g X).1 t) hconst
    rw [show e6ExpCLM (e6Ad g X).1 t (G t) = g.1.1 *ᵥ e6ExpCLM X.1 t v by
      change (e6ExpCLM (e6Ad g X).1 t * e6ExpCLM (e6Ad g X).1 (-t)) _ = _
      rw [← e6ExpCLM_add, add_neg_cancel, e6ExpCLM_zero]; rfl] at h1
    exact h1

lemma hasDerivAt_e6Exp_entry (X : E6LieAlg) (i j : Fin 27) :
    HasDerivAt (fun t : ℝ => (e6Exp X t).1.1 i j) (X.1 i j) 0 := by
  have h := hasDerivAt_pi.mp (hasDerivAt_e6ExpCLM_apply X.1 (Pi.single j 1) 0) i
  simpa [e6Exp, e6ExpMat, e6ExpCLM_zero, Matrix.mulVec_single] using h

/-! ### 3. Rank-6 Euclidean Cartan `e6OfCartan`, Torus Match & Concrete `W(E₆)` Conjugation -/

/-- Euclidean rank-6 Cartan coordinates `φ : Fin 6 → ℝ` (`e6Inner (e6OfCartan φ) (e6OfCartan ψ) = φ ⬝ᵥ ψ`). -/
def e6CartanToV (φ : Fin 6 → ℝ) : Fin 6 → ℝ := ![φ 0, φ 1, φ 2, φ 3, φ 4, φ 5 / Real.sqrt 3]
def e6VToCartan (v : Fin 6 → ℝ) : Fin 6 → ℝ := ![v 0, v 1, v 2, v 3, v 4, Real.sqrt 3 * v 5]
def e6CartanToAngle (φ : Fin 6 → ℝ) : Fin 6 → ℝ := e6VToAngle (e6CartanToV φ)
def e6AngleToCartan (θ : Fin 6 → ℝ) : Fin 6 → ℝ := e6VToCartan (e6AngleToV θ)
def e6WeylCartanAct (w : E6Weyl) (φ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  e6AngleToCartan (e6WeylAngleAct w (e6CartanToAngle φ))

lemma e6VToCartan_e6CartanToV (φ : Fin 6 → ℝ) : e6VToCartan (e6CartanToV φ) = φ := by
  ext i; fin_cases i <;> simp [e6VToCartan, e6CartanToV]
  exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))
lemma e6CartanToV_e6VToCartan (v : Fin 6 → ℝ) : e6CartanToV (e6VToCartan v) = v := by
  ext i; fin_cases i <;> simp [e6VToCartan, e6CartanToV]
lemma e6AngleToCartan_e6CartanToAngle (φ : Fin 6 → ℝ) : e6AngleToCartan (e6CartanToAngle φ) = φ := by
  rw [e6AngleToCartan, e6CartanToAngle, e6AngleToV_e6VToAngle, e6VToCartan_e6CartanToV]
lemma e6CartanToAngle_e6AngleToCartan (θ : Fin 6 → ℝ) : e6CartanToAngle (e6AngleToCartan θ) = θ := by
  rw [e6CartanToAngle, e6AngleToCartan, e6CartanToV_e6VToCartan, e6VToAngle_e6AngleToV]

lemma e6WeylCartanAct_one (φ : Fin 6 → ℝ) : e6WeylCartanAct 1 φ = φ := by
  rw [e6WeylCartanAct, e6WeylAngleAct_one, e6AngleToCartan_e6CartanToAngle]
lemma e6WeylCartanAct_mul (w₁ w₂ : E6Weyl) (φ : Fin 6 → ℝ) :
    e6WeylCartanAct (w₁ * w₂) φ = e6WeylCartanAct w₁ (e6WeylCartanAct w₂ φ) := by
  simp only [e6WeylCartanAct, e6CartanToAngle_e6AngleToCartan, e6WeylAngleAct_mul]

/-- Diagonal traceless skew-Hermitian `su(3)` matrix `diag(i a₀, i a₁, i a₂)` for `a₀ + a₁ + a₂ = 0`. -/
def su3DiagLie (a : Fin 3 → ℝ) (hsum : a 0 + a 1 + a 2 = 0) : su3Submodule :=
  ⟨Matrix.diagonal fun k => Complex.I * (a k : ℂ),
   ⟨by rw [Matrix.diagonal_conjTranspose]; ext i j; by_cases h : i = j
       · subst h; simp [Complex.conj_I]
       · simp [Matrix.diagonal_apply_ne _ h],
    by rw [Matrix.trace_diagonal, Fin.sum_univ_three, ← mul_add, ← mul_add]
       exact_mod_cast (show Complex.I * ((a 0 + a 1 + a 2 : ℝ) : ℂ) = 0 by rw [hsum]; simp)⟩⟩

/-- Concrete rank-6 Cartan subalgebra embedding `e6OfCartan : ℝ⁶ → E6LieAlg`. -/
def e6OfCartan (φ : Fin 6 → ℝ) : E6LieAlg :=
  let v := e6CartanToV φ
  ⟨e6ParamMat (su3DiagLie (e6TriA v) (e6TriA_sum v)).1
      (su3DiagLie (e6TriB v) (e6TriB_sum v)).1
      (su3DiagLie (e6TriC v) (e6TriC_sum v)).1 0,
   e6ParamMat_mem_E6LieAlg (su3DiagLie _ _).2 (su3DiagLie _ _).2 (su3DiagLie _ _).2 0⟩

lemma e6Inner_ofCartan (φ ψ : Fin 6 → ℝ) :
    e6Inner (e6OfCartan φ).1 (e6OfCartan ψ).1 = dotProduct φ ψ := by
  rw [e6OfCartan, e6OfCartan, e6Inner_e6ParamMat]
  simp only [su3DiagLie, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three,
    Pi.zero_apply, star_zero, Complex.zero_re, Finset.sum_const_zero, mul_zero, add_zero]
  have hre (x y : ℝ) : (Complex.I * (x : ℂ) * (Complex.I * (y : ℂ))).re = -(x * y) := by
    rw [show Complex.I * (x : ℂ) * (Complex.I * (y : ℂ)) = -(x * y : ℂ) by linear_combination (x * y : ℂ) * Complex.I_sq]; simp
  simp only [Complex.add_re, hre, e6TriC, e6TriB, e6TriA, e6CartanToV, dotProduct, Fin.sum_univ_six,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
  ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

/-- Exact match between the Lie exponential of `e6OfCartan φ` and `e6TorusV (t • e6CartanToV φ)`. -/
theorem e6Exp_ofCartan_eq_torusV (φ : Fin 6 → ℝ) (t : ℝ) :
    e6Exp (e6OfCartan φ) t = e6TorusV (t • e6CartanToV φ) := by
  refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => ?_
  set v : Fin 6 → ℝ := e6CartanToV φ
  have hlinA (s : ℝ) (k : Fin 3) : e6TriA (s • v) k = s * e6TriA v k := by fin_cases k <;> (simp [e6TriA]; ring)
  have hlinB (s : ℝ) (k : Fin 3) : e6TriB (s • v) k = s * e6TriB v k := by fin_cases k <;> (simp [e6TriB, e6TriA]; ring)
  have hlinC (s : ℝ) (k : Fin 3) : e6TriC (s • v) k = s * e6TriC v k := by fin_cases k <;> (simp [e6TriC, e6TriB, e6TriA]; ring)
  let W (s : ℝ) : Vec27C := (e6TorusV (s • v)).1.1 *ᵥ Pi.single j 1
  have hW_deriv (s : ℝ) : HasDerivAt W ((e6OfCartan φ).1 *ᵥ W s) s := by
    set M₀ : TriC := albertToTri (Pi.single j 1)
    have htri (r : ℝ) : albertToTri (W r) =
        (Matrix.of fun a b => phaseC (r * (e6TriA v a - e6TriB v b)) * M₀.1 a b,
         Matrix.of fun a b => phaseC (r * (e6TriB v a - e6TriC v b)) * M₀.2.1 a b,
         Matrix.of fun a b => phaseC (r * (e6TriC v a - e6TriA v b)) * M₀.2.2 a b) := by
      dsimp only [W]; rw [e6TorusV_eq_su3Cubed]
      change albertToTri (triEndMat (su3CubedTri _ _ _) *ᵥ Pi.single j 1) = _
      rw [triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), albertToTri_triToAlbert]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      all_goals
        ext a b
        simp only [su3CubedTri, su3Diag, Matrix.of_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
          Matrix.mul_diagonal, Pi.star_apply, ← phaseC_neg, hlinA, hlinB, hlinC, M₀]
        rw [mul_right_comm, ← phaseC_add]; congr 2; ring
    have htri' : albertToTri ((e6OfCartan φ).1 *ᵥ W s) =
        (Matrix.of fun a b => (Complex.I * ((e6TriA v a - e6TriB v b : ℝ) : ℂ) * phaseC (s * (e6TriA v a - e6TriB v b))) * M₀.1 a b,
         Matrix.of fun a b => (Complex.I * ((e6TriB v a - e6TriC v b : ℝ) : ℂ) * phaseC (s * (e6TriB v a - e6TriC v b))) * M₀.2.1 a b,
         Matrix.of fun a b => (Complex.I * ((e6TriC v a - e6TriA v b : ℝ) : ℂ) * phaseC (s * (e6TriC v a - e6TriA v b))) * M₀.2.2 a b) := by
      simp only [e6OfCartan, e6ParamMat, triEndMat_mulVec _ (e6ParamTri_add _ _ _ _) (e6ParamTri_smul _ _ _ _),
        albertToTri_triToAlbert, e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Pi.zero_apply,
        star_zero, mul_zero, zero_mul, Finset.sum_const_zero, su3DiagLie, htri s]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext a b; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring)
    have hph (c : ℝ) (z : ℂ) : HasDerivAt (fun r : ℝ => phaseC (r * c) * z) ((Complex.I * (c : ℂ) * phaseC (s * c)) * z) s := by
      have h1 : HasDerivAt (fun r : ℝ => ((r * c : ℝ) : ℂ) * Complex.I) (Complex.I * (c : ℂ)) s := by
        have hr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
        have h2 := hr.mul_const ((c : ℂ) * Complex.I)
        exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by push_cast; ring) |>.congr_deriv (by ring)
      have h2 := (h1.cexp).mul_const z
      simpa [phaseC, mul_comm, mul_assoc] using h2
    have hW_eq (r : ℝ) : W r = triToAlbert (albertToTri (W r)) := (triToAlbert_albertToTri _).symm
    have hW'_eq : (e6OfCartan φ).1 *ᵥ W s = triToAlbert (albertToTri ((e6OfCartan φ).1 *ᵥ W s)) := (triToAlbert_albertToTri _).symm
    have hsum : ∀ (M : TriC) (i : Fin 27), triToAlbert M i =
        (∑ a : Fin 3, ∑ b : Fin 3, M.1 a b * triToAlbert (Matrix.single a b 1, 0, 0) i) +
        (∑ a : Fin 3, ∑ b : Fin 3, M.2.1 a b * triToAlbert (0, Matrix.single a b 1, 0) i) +
        (∑ a : Fin 3, ∑ b : Fin 3, M.2.2 a b * triToAlbert (0, 0, Matrix.single a b 1) i) := fun M i => by
      have hM : M = (∑ a : Fin 3, ∑ b : Fin 3, M.1 a b • (Matrix.single a b (1 : ℂ), (0 : Mat3C), (0 : Mat3C))) +
          (∑ a : Fin 3, ∑ b : Fin 3, M.2.1 a b • ((0 : Mat3C), Matrix.single a b (1 : ℂ), (0 : Mat3C))) +
          (∑ a : Fin 3, ∑ b : Fin 3, M.2.2 a b • ((0 : Mat3C), (0 : Mat3C), Matrix.single a b (1 : ℂ))) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext a b; fin_cases a <;> fin_cases b <;>
          simp [Matrix.single, Fin.sum_univ_three])
      have hts : ∀ (t : Finset (Fin 3)) (g : Fin 3 → TriC), triToAlbert (∑ k ∈ t, g k) = ∑ k ∈ t, triToAlbert (g k) :=
        fun t => Finset.induction_on t (fun _ => by simpa using triToAlbert_smul 0 0) fun a s ha ih g => by rw [Finset.sum_insert ha, triToAlbert_add, ih, Finset.sum_insert ha]
      conv_lhs => rw [hM, triToAlbert_add, triToAlbert_add]
      simp_rw [hts, triToAlbert_smul]; simp [Finset.sum_apply]
    refine hasDerivAt_pi.mpr fun i => ?_
    have hWi : (fun r => W r i) = fun r =>
        (∑ a : Fin 3, ∑ b : Fin 3, (phaseC (r * (e6TriA v a - e6TriB v b)) * M₀.1 a b) * triToAlbert (Matrix.single a b 1, 0, 0) i) +
        (∑ a : Fin 3, ∑ b : Fin 3, (phaseC (r * (e6TriB v a - e6TriC v b)) * M₀.2.1 a b) * triToAlbert (0, Matrix.single a b 1, 0) i) +
        (∑ a : Fin 3, ∑ b : Fin 3, (phaseC (r * (e6TriC v a - e6TriA v b)) * M₀.2.2 a b) * triToAlbert (0, 0, Matrix.single a b 1) i) :=
      funext fun r => by rw [hW_eq r, hsum, htri r]; rfl
    rw [hWi, hW'_eq, hsum, htri']
    exact ((HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (hph _ _).mul_const _).add
      (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (hph _ _).mul_const _)).add
      (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (hph _ _).mul_const _)
  let G (s : ℝ) : Vec27C := e6ExpCLM (e6OfCartan φ).1 (-s) (W s)
  have hG (s : ℝ) : HasDerivAt G 0 s :=
    ((hasDerivAt_e6ExpCLM_neg (e6OfCartan φ).1 s).clm_apply (hW_deriv s)).congr_deriv
      (by change -(e6ExpCLM (e6OfCartan φ).1 (-s) ((e6OfCartan φ).1 *ᵥ W s)) + e6ExpCLM (e6OfCartan φ).1 (-s) ((e6OfCartan φ).1 *ᵥ W s) = 0; simp)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hG s).differentiableAt) (fun s => (hG s).deriv) t 0
  have h0 : G 0 = Pi.single j 1 := by
    have ht0 : e6TorusV (0 : Fin 6 → ℝ) = 1 := by
      refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun k => ?_
      have h1 : albertToTri ((e6TorusV 0).1.1 *ᵥ Pi.single k 1) = albertToTri (Pi.single k 1) := by
        rw [e6TorusV_eq_su3Cubed]; change albertToTri (triEndMat (su3CubedTri _ _ _) *ᵥ _) = _
        rw [triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), albertToTri_triToAlbert]
        have hdiag0 : ∀ a : Fin 3 → ℝ, (∀ r, a r = 0) → Matrix.diagonal (fun r => phaseC (a r)) = 1 := fun a ha => by
          ext r c; by_cases h : r = c
          · subst h; simp [ha, phaseC_zero]
          · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
        have hA0 : (su3Diag (e6TriA 0) (e6TriA_sum 0)).1 = 1 := hdiag0 _ fun r => by fin_cases r <;> simp [e6TriA]
        have hB0 : (su3Diag (e6TriB 0) (e6TriB_sum 0)).1 = 1 := hdiag0 _ fun r => by fin_cases r <;> simp [e6TriB, e6TriA]
        have hC0 : (su3Diag (e6TriC 0) (e6TriC_sum 0)).1 = 1 := hdiag0 _ fun r => by fin_cases r <;> simp [e6TriC, e6TriB, e6TriA]
        simp [su3CubedTri, hA0, hB0, hC0]
      change (e6TorusV 0).1.1 *ᵥ Pi.single k 1 = (1 : Mat27C) *ᵥ Pi.single k 1
      rw [Matrix.one_mulVec, ← triToAlbert_albertToTri ((e6TorusV 0).1.1 *ᵥ _), h1, triToAlbert_albertToTri]
    simp only [G, W, zero_smul, neg_zero, e6ExpCLM_zero, one_apply_eq_self, ht0]; exact Matrix.one_mulVec _
  rw [h0] at hconst
  have h1 := congrArg (e6ExpCLM (e6OfCartan φ).1 t) hconst
  rw [show e6ExpCLM (e6OfCartan φ).1 t (G t) = W t by
    change (e6ExpCLM (e6OfCartan φ).1 t * e6ExpCLM (e6OfCartan φ).1 (-t)) (W t) = W t
    rw [← e6ExpCLM_add, add_neg_cancel, e6ExpCLM_zero]; rfl] at h1
  change e6ExpMat (e6OfCartan φ).1 t *ᵥ Pi.single j 1 = W t; rw [e6ExpMat_mulVec, h1]

theorem e6Exp_ofCartan_one_eq_torusAngle (φ : Fin 6 → ℝ) :
    e6Exp (e6OfCartan φ) 1 = e6TorusAngle (e6CartanToAngle φ) := by
  rw [e6Exp_ofCartan_eq_torusV, one_smul, e6TorusAngle_eq_e6TorusV, e6CartanToAngle, e6AngleToV_e6VToAngle]

theorem e6Exp_ofCartan_one_eq_torus (α₁ α₂ : ℝ) (θ : Fin 4 → ℝ) :
    e6Exp (e6OfCartan (e6AngleToCartan (e6TorusToAngle α₁ α₂ θ))) 1 = e6Torus α₁ α₂ θ := by
  rw [e6Exp_ofCartan_one_eq_torusAngle, e6CartanToAngle_e6AngleToCartan, e6TorusAngle]
  rw [show (e6AngleToTorus (e6TorusToAngle α₁ α₂ θ)).1 = α₁ by simp [e6AngleToTorus, e6TorusToAngle],
      show (e6AngleToTorus (e6TorusToAngle α₁ α₂ θ)).2.1 = α₂ by simp [e6AngleToTorus, e6TorusToAngle]; ring,
      show (e6AngleToTorus (e6TorusToAngle α₁ α₂ θ)).2.2 = θ from funext fun k => by fin_cases k <;> (simp [e6AngleToTorus, e6TorusToAngle]; try ring)]

/-- **Concrete `51,840`-Element Weyl Action on the Cartan Subalgebra `e6OfCartan`:**
every `w : E6Weyl` is realized by an explicit `g : CompactE6` conjugating `e6OfCartan φ` to `e6OfCartan (e6WeylCartanAct w φ)`. -/
theorem compactE6_realizes_all_weyl_cartan (w : E6Weyl) :
    ∃ g : CompactE6, ∀ φ : Fin 6 → ℝ, e6Ad g (e6OfCartan φ) = e6OfCartan (e6WeylCartanAct w φ) := by
  obtain ⟨g, hg⟩ := compactE6_realizes_all_weyl w
  refine ⟨g, fun φ => Subtype.ext <| Matrix.ext fun i j => ?_⟩
  have hexp (t : ℝ) : e6Exp (e6Ad g (e6OfCartan φ)) t = e6Exp (e6OfCartan (e6WeylCartanAct w φ)) t := by
    have hsm1 : e6CartanToAngle (t • φ) = t • e6CartanToAngle φ := funext fun k => by
      fin_cases k <;> (simp [e6CartanToAngle, e6VToAngle, e6TorusToAngle, f4SO8ToTorus, e6CartanToV]; ring)
    have hsm2 : t • e6CartanToV φ = e6CartanToV (t • φ) := funext fun k => by
      fin_cases k <;> (simp [e6CartanToV]; try ring)
    have hsm3 : e6WeylAngleAct w (t • e6CartanToAngle φ) = t • e6WeylAngleAct w (e6CartanToAngle φ) := by
      simp [e6WeylAngleAct, Matrix.mulVec_smul]
    have hsm4 : e6AngleToV (t • e6WeylAngleAct w (e6CartanToAngle φ)) = t • e6CartanToV (e6WeylCartanAct w φ) := by
      funext k; fin_cases k <;> (simp [e6AngleToV, e6CartanToV, e6WeylCartanAct, e6AngleToCartan, e6VToCartan]; ring)
    rw [← e6Exp_conj, e6Exp_ofCartan_eq_torusV, hsm2, ← e6AngleToV_e6VToAngle (e6CartanToV (t • φ)),
      ← e6TorusAngle_eq_e6TorusV, hg, show e6VToAngle (e6CartanToV (t • φ)) = e6CartanToAngle (t • φ) from rfl,
      hsm1, hsm3, e6TorusAngle_eq_e6TorusV, hsm4, ← e6Exp_ofCartan_eq_torusV]
  have hL := hasDerivAt_e6Exp_entry (e6Ad g (e6OfCartan φ)) i j
  have hR := hasDerivAt_e6Exp_entry (e6OfCartan (e6WeylCartanAct w φ)) i j
  exact hL.unique (by simpa [hexp] using hR)

end
end EverythingIsALie.CompactLie.E6Group
