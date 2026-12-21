/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.E7.LieBase

/-!
# Concrete `su(3)³ ⊕ ℂ²⁷` Parameterization of `e₆^{comp} ⊂ u(27)`

Parameterizes the 78-dimensional compact subalgebra `E6LieAlg ⊂ u(27)` in the
`TriC = M₃(ℂ)³` coordinates of `J₃(𝕆)_ℂ`, proves surjectivity onto `E6LieAlg`,
and computes the exact orthogonal trace form on `E6ParamR`.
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

private lemma triEndMat_skew {f : TriC → TriC} (hadd : ∀ M N, f (M + N) = f M + f N) (hsmul : ∀ (c : ℂ) M, f (c • M) = c • f M)
    (hskew : ∀ M N : TriC, ((f M).1ᴴ * N.1 + M.1ᴴ * (f N).1 + (f M).2.1ᴴ * N.2.1 + M.2.1ᴴ * (f N).2.1 +
      (f M).2.2ᴴ * N.2.2 + M.2.2ᴴ * (f N).2.2).trace = 0) :
    (triEndMat f)ᴴ = -triEndMat f := by
  have hherm (X Y : Vec27C) : (∑ i : Fin 27, star (X i) * Y i) =
      ((albertToTri X).1ᴴ * (albertToTri Y).1 + (albertToTri X).2.1ᴴ * (albertToTri Y).2.1 +
       (albertToTri X).2.2ᴴ * (albertToTri Y).2.2).trace := by
    have hpol := dotProduct_eq_tri (vecConj X) Y; rw [albertToTri_vecConj] at hpol
    simp only [dotProduct, vecConj, Matrix.trace_add] at hpol ⊢; linear_combination hpol
  ext i j
  have h := hherm (triEndMat f *ᵥ Pi.single i 1) (Pi.single j 1)
  have h2 := hherm (Pi.single i 1) (triEndMat f *ᵥ Pi.single j 1)
  rw [show (∑ k : Fin 27, star ((triEndMat f *ᵥ Pi.single i 1) k) * (Pi.single j (1 : ℂ) : Vec27C) k) =
      star (triEndMat f j i) by simp [Pi.single_apply]] at h
  rw [show (∑ k : Fin 27, star ((Pi.single i (1 : ℂ) : Vec27C) k) * (triEndMat f *ᵥ Pi.single j 1) k) =
      triEndMat f i j by simp [Pi.single_apply]] at h2
  rw [triEndMat_mulVec f hadd hsmul, albertToTri_triToAlbert] at h h2
  have hsum := hskew (albertToTri (Pi.single i 1)) (albertToTri (Pi.single j 1))
  simp only [Matrix.trace_add] at h h2 hsum
  change star (triEndMat f j i) = -triEndMat f i j; linear_combination h + h2 + hsum

private lemma tri_adj_eps_cancel (A B : Mat3C) (T : TriTensorC) :
    (A.adjugate * (e6TriD1 T (A, B, 0)).1).trace - (A * B * (e6TriD1 T (A, B, 0)).2.2).trace = 0 := by
  have hcoeff (a b j : Fin 3) : ∑ p : Fin 3, A.adjugate p a * eps3 p b j = ∑ r : Fin 3, ∑ i : Fin 3, A r j * eps3 r a i * A i b := by
    fin_cases a <;> fin_cases b <;> fin_cases j <;> (simp [Matrix.adjugate_fin_three, Fin.sum_univ_three, eps3]; ring)
  have hL : (A.adjugate * (e6TriD1 T (A, B, 0)).1).trace =
      ∑ a, ∑ b, ∑ c, ∑ j, (∑ p, A.adjugate p a * eps3 p b j) * (T a b c * B j c) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, e6TriD1, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => by ring
  have hR : (A * B * (e6TriD1 T (A, B, 0)).2.2).trace =
      ∑ a, ∑ b, ∑ c, ∑ j, (∑ r, ∑ i, A r j * eps3 r a i * A i b) * (T a b c * B j c) := by
    have h1 : (A * B * (e6TriD1 T (A, B, 0)).2.2).trace =
        ∑ r, ∑ c, ∑ j, ∑ a, ∑ b, ∑ i, (A r j * eps3 r a i * A i b) * (T a b c * B j c) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, e6TriD1, Matrix.of_apply]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h1]; rw [Finset.sum_comm]
    have h2 : ∀ c, (∑ r, ∑ j, ∑ a, ∑ b, ∑ i, (A r j * eps3 r a i * A i b) * (T a b c * B j c)) =
        ∑ j, ∑ a, ∑ b, ∑ r, ∑ i, (A r j * eps3 r a i * A i b) * (T a b c * B j c) := fun c => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_comm]
    simp_rw [h2]; conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
  rw [hL, hR]; simp_rw [hcoeff]; rw [sub_self]

lemma e6ParamMat_mem (p : E6ParamR) : e6ParamMat p ∈ E6LieAlg := by
  refine ⟨triEndMat_skew (e6TriOp_add p) (e6TriOp_smul p) fun M N => ?_, fun X => ?_⟩
  · have hs1 := p.1.2.1; have hs2 := p.2.1.2.1; have hs3 := p.2.2.1.2.1
    have hsu_all : ((p.1.1 * M.1 - M.1 * p.2.1.1)ᴴ * N.1 + M.1ᴴ * (p.1.1 * N.1 - N.1 * p.2.1.1) +
        (p.2.1.1 * M.2.1 - M.2.1 * p.2.2.1.1)ᴴ * N.2.1 + M.2.1ᴴ * (p.2.1.1 * N.2.1 - N.2.1 * p.2.2.1.1) +
        (p.2.2.1.1 * M.2.2 - M.2.2 * p.1.1)ᴴ * N.2.2 + M.2.2ᴴ * (p.2.2.1.1 * N.2.2 - N.2.2 * p.1.1)).trace = 0 := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hs1, hs2, hs3, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, Matrix.mul_assoc]
      have hc1 : (p.2.1.1 * (M.1ᴴ * N.1)).trace = (M.1ᴴ * (N.1 * p.2.1.1)).trace := by rw [Matrix.trace_mul_comm p.2.1.1, Matrix.mul_assoc]
      have hc2 : (p.2.2.1.1 * (M.2.1ᴴ * N.2.1)).trace = (M.2.1ᴴ * (N.2.1 * p.2.2.1.1)).trace := by rw [Matrix.trace_mul_comm p.2.2.1.1, Matrix.mul_assoc]
      have hc3 : (p.1.1 * (M.2.2ᴴ * N.2.2)).trace = (M.2.2ᴴ * (N.2.2 * p.1.1)).trace := by rw [Matrix.trace_mul_comm p.1.1, Matrix.mul_assoc]
      linear_combination hc1 + hc2 + hc3
    have hd_all (T : TriTensorC) :
        ((e6TriD1 T M).1ᴴ * N.1 + M.2.1ᴴ * (e6TriD2 T N).2.1).trace = 0 ∧ ((e6TriD1 T M).2.1ᴴ * N.2.1 + M.2.2ᴴ * (e6TriD2 T N).2.2).trace = 0 ∧
        ((e6TriD1 T M).2.2ᴴ * N.2.2 + M.1ᴴ * (e6TriD2 T N).1).trace = 0 ∧ ((e6TriD2 T M).1ᴴ * N.1 + M.2.2ᴴ * (e6TriD1 T N).2.2).trace = 0 ∧
        ((e6TriD2 T M).2.1ᴴ * N.2.1 + M.1ᴴ * (e6TriD1 T N).1).trace = 0 ∧ ((e6TriD2 T M).2.2ᴴ * N.2.2 + M.2.1ᴴ * (e6TriD1 T N).2.1).trace = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [e6TriD1, e6TriD2, Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply, star_neg, star_sum, star_mul', eps3_star, star_star, neg_mul, mul_neg, Finset.sum_add_distrib]
         simp [Fin.sum_univ_three, eps3]; ring)
    have ⟨h1, h2, h3, h4, h5, h6⟩ := hd_all p.2.2.2
    simp only [e6TriOp, e6TriSu3, Prod.fst_add, Prod.snd_add, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add] at hsu_all h1 h2 h3 h4 h5 h6 ⊢
    linear_combination hsu_all + h1 + h2 + h3 + h4 + h5 + h6
  · rw [dotProduct_albertSharpC_eq_tri, e6ParamMat, triEndMat_mulVec _ (e6TriOp_add p) (e6TriOp_smul p), albertToTri_triToAlbert]
    generalize albertToTri X = M; rcases M with ⟨A, B, C⟩
    have hsu : ((A.adjugate - B * C) * (p.1.1 * A - A * p.2.1.1)).trace + ((B.adjugate - C * A) * (p.2.1.1 * B - B * p.2.2.1.1)).trace +
        ((C.adjugate - A * B) * (p.2.2.1.1 * C - C * p.1.1)).trace = 0 := by
      have hadj (U V W : Mat3C) (hU : U.trace = 0) (hV : V.trace = 0) : (W.adjugate * (U * W - W * V)).trace = 0 := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm W.adjugate (U * W), Matrix.mul_assoc U W W.adjugate,
          Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hU, smul_zero, ← Matrix.mul_assoc W.adjugate W V,
          Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hV, smul_zero, sub_self]
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        hadj p.1.1 p.2.1.1 A p.1.2.2 p.2.1.2.2, hadj p.2.1.1 p.2.2.1.1 B p.2.1.2.2 p.2.2.1.2.2, hadj p.2.2.1.1 p.1.1 C p.2.2.1.2.2 p.1.2.2]
      simp only [zero_sub, Matrix.mul_sub, Matrix.trace_sub]
      have hc1 : (B * C * (p.1.1 * A)).trace = (A * B * (C * p.1.1)).trace := by rw [show B * C * (p.1.1 * A) = (B * C * p.1.1) * A by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      have hc2 : (B * C * (A * p.2.1.1)).trace = (C * A * (p.2.1.1 * B)).trace := by rw [show B * C * (A * p.2.1.1) = B * (C * A * p.2.1.1) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      have hc3 : (C * A * (B * p.2.2.1.1)).trace = (A * B * (p.2.2.1.1 * C)).trace := by rw [show C * A * (B * p.2.2.1.1) = C * (A * B * p.2.2.1.1) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      linear_combination -hc1 + hc2 + hc3
    have hc1 := tri_adj_eps_cancel A B p.2.2.2; have hc2 := tri_adj_eps_cancel B C (fun b c a => p.2.2.2 a b c); have hc3 := tri_adj_eps_cancel C A (fun c a b => p.2.2.2 a b c)
    have hd1 : ((A.adjugate - B * C) * (e6TriD1 p.2.2.2 (A, B, C)).1).trace + ((B.adjugate - C * A) * (e6TriD1 p.2.2.2 (A, B, C)).2.1).trace +
        ((C.adjugate - A * B) * (e6TriD1 p.2.2.2 (A, B, C)).2.2).trace = 0 := by
      simp only [Matrix.sub_mul, Matrix.trace_sub]
      rw [show (e6TriD1 p.2.2.2 (A, B, 0)).1 = (e6TriD1 p.2.2.2 (A, B, C)).1 from rfl, show (e6TriD1 p.2.2.2 (A, B, 0)).2.2 = (e6TriD1 p.2.2.2 (A, B, C)).2.2 from rfl] at hc1
      rw [show (e6TriD1 (fun b c a => p.2.2.2 a b c) (B, C, 0)).1 = (e6TriD1 p.2.2.2 (A, B, C)).2.1 from rfl, show (e6TriD1 (fun b c a => p.2.2.2 a b c) (B, C, 0)).2.2 = (e6TriD1 p.2.2.2 (A, B, C)).1 from rfl] at hc2
      rw [show (e6TriD1 (fun c a b => p.2.2.2 a b c) (C, A, 0)).1 = (e6TriD1 p.2.2.2 (A, B, C)).2.2 from rfl, show (e6TriD1 (fun c a b => p.2.2.2 a b c) (C, A, 0)).2.2 = (e6TriD1 p.2.2.2 (A, B, C)).2.1 from rfl] at hc3
      linear_combination hc1 + hc2 + hc3
    have hd2 : ((A.adjugate - B * C) * (e6TriD2 p.2.2.2 (A, B, C)).1).trace + ((B.adjugate - C * A) * (e6TriD2 p.2.2.2 (A, B, C)).2.1).trace +
        ((C.adjugate - A * B) * (e6TriD2 p.2.2.2 (A, B, C)).2.2).trace = 0 := by
      let S₁ : TriTensorC := fun b a c => star (p.2.2.2 a b c); let S₂ : TriTensorC := fun a c b => star (p.2.2.2 a b c); let S₃ : TriTensorC := fun c b a => star (p.2.2.2 a b c)
      have hs1 := tri_adj_eps_cancel Aᵀ Cᵀ S₁; have hs2 := tri_adj_eps_cancel Cᵀ Bᵀ S₂; have hs3 := tri_adj_eps_cancel Bᵀ Aᵀ S₃
      have htrT (P Q : Mat3C) : (Pᵀ * Qᵀ).trace = (P * Q).trace := by rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
      have htrT3 (P Q R : Mat3C) : (Pᵀ * Qᵀ * Rᵀ).trace = (Q * P * R).trace := by rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
      have heps_rev (x y z : Fin 3) : eps3 x y z = -eps3 z y x := by fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [eps3]
      have h1a : (e6TriD1 S₁ (Aᵀ, Cᵀ, 0)).1 = ((e6TriD2 p.2.2.2 (A, B, C)).1)ᵀ := by
        ext b i; simp only [e6TriD1, e6TriD2, S₁, Matrix.of_apply, Matrix.transpose_apply, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => by rw [heps_rev i a r]; ring
      have h1b : (e6TriD1 S₁ (Aᵀ, Cᵀ, 0)).2.2 = ((e6TriD2 p.2.2.2 (A, B, C)).2.1)ᵀ := by
        ext c j; simp only [e6TriD1, e6TriD2, S₁, Matrix.of_apply, Matrix.transpose_apply, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => by rw [heps_rev j b p]; ring
      have h2a : (e6TriD1 S₂ (Cᵀ, Bᵀ, 0)).1 = ((e6TriD2 p.2.2.2 (A, B, C)).2.2)ᵀ := by
        ext a k; simp only [e6TriD1, e6TriD2, S₂, Matrix.of_apply, Matrix.transpose_apply, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun c _ => by rw [heps_rev k c q]; ring
      have h2b : (e6TriD1 S₂ (Cᵀ, Bᵀ, 0)).2.2 = ((e6TriD2 p.2.2.2 (A, B, C)).1)ᵀ := by
        ext b i; simp only [e6TriD1, e6TriD2, S₂, Matrix.of_apply, Matrix.transpose_apply, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => by rw [heps_rev i a r]; ring
      have h3a : (e6TriD1 S₃ (Bᵀ, Aᵀ, 0)).1 = ((e6TriD2 p.2.2.2 (A, B, C)).2.1)ᵀ := by
        ext c j; simp only [e6TriD1, e6TriD2, S₃, Matrix.of_apply, Matrix.transpose_apply, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => by rw [heps_rev j b p]; ring
      have h3b : (e6TriD1 S₃ (Bᵀ, Aᵀ, 0)).2.2 = ((e6TriD2 p.2.2.2 (A, B, C)).2.2)ᵀ := by
        ext a k; simp only [e6TriD1, e6TriD2, S₃, Matrix.of_apply, Matrix.transpose_apply, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun c _ => by rw [heps_rev k c q]; ring
      rw [h1a, h1b, ← Matrix.adjugate_transpose, htrT, htrT3] at hs1
      rw [h2a, h2b, ← Matrix.adjugate_transpose, htrT, htrT3] at hs2
      rw [h3a, h3b, ← Matrix.adjugate_transpose, htrT, htrT3] at hs3
      simp only [Matrix.sub_mul, Matrix.trace_sub]; linear_combination hs1 + hs2 + hs3
    simp only [e6TriOp, e6TriSu3, Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.trace_add]
    linear_combination hsu + hd1 + hd2

def e6ParamMap : E6ParamR →ₗ[ℝ] E6LieAlg where
  toFun p := ⟨e6ParamMat p, e6ParamMat_mem p⟩
  map_add' p q := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change triEndMat (e6TriOp (p + q)) *ᵥ Pi.single j 1 = (triEndMat (e6TriOp p) + triEndMat (e6TriOp q)) *ᵥ Pi.single j 1
    rw [Matrix.add_mulVec, triEndMat_mulVec _ (e6TriOp_add _) (e6TriOp_smul _),
      triEndMat_mulVec _ (e6TriOp_add _) (e6TriOp_smul _), triEndMat_mulVec _ (e6TriOp_add _) (e6TriOp_smul _), ← triToAlbert_add]
    congr 1; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (ext a b; simp [e6TriOp, e6TriSu3, e6TriD1, e6TriD2, add_mul, mul_add, Finset.sum_add_distrib]; ring)
  map_smul' c p := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change triEndMat (e6TriOp (c • p)) *ᵥ Pi.single j 1 = ((c : ℂ) • triEndMat (e6TriOp p)) *ᵥ Pi.single j 1
    rw [Matrix.smul_mulVec, triEndMat_mulVec _ (e6TriOp_add _) (e6TriOp_smul _), triEndMat_mulVec _ (e6TriOp_add _) (e6TriOp_smul _), ← triToAlbert_smul]
    congr 1; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (ext a b; simp only [e6TriOp, e6TriSu3, e6TriD1, e6TriD2, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
        Pi.smul_apply, smul_eq_mul, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal];
       ring_nf; simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc])

private lemma mat3_adj_two_singles (a b c d e f : Fin 3) (ha : e ≠ a) (hb : f ≠ b)
    (hc1 : c ≠ a) (hc2 : c ≠ e) (hd1 : d ≠ b) (hd2 : d ≠ f) (s : ℂ) :
    (Matrix.single a b (1 : ℂ) + s • Matrix.single c d 1).adjugate = (s * eps3 e a c * eps3 f b d) • Matrix.single f e 1 := by
  let E (i j : Fin 3) : Mat3C := Matrix.single i j 1; set M : Mat3C := E a b + s • E c d
  have hMv : M e f = 0 ∧ M e b = 0 ∧ M e d = 0 ∧ M a f = 0 ∧ M a b = 1 ∧ M a d = 0 ∧ M c f = 0 ∧ M c b = 0 ∧ M c d = s := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [M, E, Matrix.single, ha.symm, hb.symm, hc1, hc1.symm, hc2, hd1, hd1.symm, hd2]
  have hrow (r : Fin 3) : r = e ∨ r = a ∨ r = c := by fin_cases a <;> fin_cases e <;> fin_cases c <;> fin_cases r <;> first | exact absurd rfl ha | exact absurd rfl hc1 | exact absurd rfl hc2 | simp
  have hcol (t : Fin 3) : t = f ∨ t = b ∨ t = d := by fin_cases b <;> fin_cases f <;> fin_cases d <;> fin_cases t <;> first | exact absurd rfl hb | exact absurd rfl hd1 | exact absurd rfl hd2 | simp
  ext t r; rcases hrow r with hr | hr | hr <;> rcases hcol t with ht | ht | ht <;> rw [hr, ht]
  · rw [mat3_adjugate_cofactor M e a c f b d ha.symm hc2 hc1 hb.symm hd2 hd1]; simp [Matrix.single, hMv]; ring
  · rw [mat3_adjugate_cofactor M e a c b f d ha.symm hc2 hc1 hb hd1 hd2]; simp [Matrix.single, hMv, hb]
  · rw [mat3_adjugate_cofactor M e a c d f b ha.symm hc2 hc1 hd2.symm hd1.symm hb.symm]; simp [Matrix.single, hMv, hd2.symm]
  · rw [mat3_adjugate_cofactor M a e c f b d ha hc1 hc2 hb.symm hd2 hd1]; simp [Matrix.single, hMv, ha]
  · rw [mat3_adjugate_cofactor M a e c b f d ha hc1 hc2 hb hd1 hd2]; simp [Matrix.single, hMv, ha]
  · rw [mat3_adjugate_cofactor M a e c d f b ha hc1 hc2 hd2.symm hd1.symm hb.symm]; simp [Matrix.single, hMv, ha]
  · rw [mat3_adjugate_cofactor M c e a f b d hc2.symm hc1.symm ha.symm hb.symm hd2 hd1]; simp [Matrix.single, hMv, hc2.symm]
  · rw [mat3_adjugate_cofactor M c e a b f d hc2.symm hc1.symm ha.symm hb hd1 hd2]; simp [Matrix.single, hMv, hc2.symm]
  · rw [mat3_adjugate_cofactor M c e a d f b hc2.symm hc1.symm ha.symm hd2.symm hd1.symm hb.symm]; simp [Matrix.single, hMv, hc2.symm]

private lemma mat3_adj_five_elem (a e c b₁ b₂ d : Fin 3) (hae : a ≠ e) (hb : b₁ ≠ b₂)
    (hc1 : c ≠ a) (hc2 : c ≠ e) (hd1 : d ≠ b₁) (hd2 : d ≠ b₂) (u v w z : ℂ) :
    let E (i j : Fin 3) : Mat3C := Matrix.single i j 1
    (E c d + u • E a b₁ + v • E a b₂ + w • E e b₁ + z • E e b₂).adjugate =
      (eps3 c a e * eps3 d b₁ b₂) • ((u * z - v * w) • E d c + z • E b₁ a - v • E b₁ e - w • E b₂ a + u • E b₂ e) := by
  dsimp only; set E : Fin 3 → Fin 3 → Mat3C := fun i j => Matrix.single i j 1
  set A : Mat3C := E c d + u • E a b₁ + v • E a b₂ + w • E e b₁ + z • E e b₂
  have hrow (r : Fin 3) : r = c ∨ r = a ∨ r = e := by fin_cases a <;> fin_cases e <;> fin_cases c <;> fin_cases r <;> first | exact absurd rfl hae | exact absurd rfl hc1 | exact absurd rfl hc2 | simp
  have hcol (t : Fin 3) : t = d ∨ t = b₁ ∨ t = b₂ := by fin_cases b₁ <;> fin_cases b₂ <;> fin_cases d <;> fin_cases t <;> first | exact absurd rfl hb | exact absurd rfl hd1 | exact absurd rfl hd2 | simp
  have he1 : eps3 a c e = -eps3 c a e ∧ eps3 e c a = eps3 c a e := by
    fin_cases a <;> fin_cases e <;> fin_cases c <;> first | exact absurd rfl hae | exact absurd rfl hc1 | exact absurd rfl hc2 | simp [eps3]
  have he2 : eps3 b₁ d b₂ = -eps3 d b₁ b₂ ∧ eps3 b₂ d b₁ = eps3 d b₁ b₂ := by
    fin_cases b₁ <;> fin_cases b₂ <;> fin_cases d <;> first | exact absurd rfl hb | exact absurd rfl hd1 | exact absurd rfl hd2 | simp [eps3]
  have hAv : A c d = 1 ∧ A c b₁ = 0 ∧ A c b₂ = 0 ∧ A a d = 0 ∧ A a b₁ = u ∧ A a b₂ = v ∧ A e d = 0 ∧ A e b₁ = w ∧ A e b₂ = z := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [A, E, Matrix.single, hae, hae.symm, hb, hb.symm, hc1, hc1.symm, hc2, hc2.symm, hd1, hd1.symm, hd2, hd2.symm]
  have hR (r t : Fin 3) (hr' : r = c ∨ r = a ∨ r = e) (ht' : t = d ∨ t = b₁ ∨ t = b₂) :
      ((eps3 c a e * eps3 d b₁ b₂) • ((u * z - v * w) • E d c + z • E b₁ a - v • E b₁ e - w • E b₂ a + u • E b₂ e)) t r =
        (eps3 c a e * eps3 d b₁ b₂) *
          (if t = d ∧ r = c then u * z - v * w else if t = b₁ ∧ r = a then z else if t = b₁ ∧ r = e then -v
           else if t = b₂ ∧ r = a then -w else if t = b₂ ∧ r = e then u else 0) := by
    rcases hr' with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl <;>
      simp [E, Matrix.single, hae, hae.symm, hb, hb.symm, hc1, hc1.symm, hc2, hc2.symm, hd1, hd1.symm, hd2, hd2.symm]
  ext t r; rw [hR r t (hrow r) (hcol t)]
  rcases hrow r with hr | hr | hr <;> rcases hcol t with ht | ht | ht <;> rw [hr, ht]
  · rw [mat3_adjugate_cofactor A c a e d b₁ b₂ hc1.symm hc2.symm hae.symm hd1.symm hd2.symm hb.symm]; simp [hAv]
  · rw [mat3_adjugate_cofactor A c a e b₁ d b₂ hc1.symm hc2.symm hae.symm hd1 hb.symm hd2.symm]; simp [hAv, hc1, hc2, hd1.symm]
  · rw [mat3_adjugate_cofactor A c a e b₂ d b₁ hc1.symm hc2.symm hae.symm hd2 hb hd1.symm]; simp [hAv, hc1, hc2, hd2.symm]
  · rw [mat3_adjugate_cofactor A a c e d b₁ b₂ hc1 hae.symm hc2.symm hd1.symm hd2.symm hb.symm]; simp [hAv, hc1.symm, hd1, hd2]
  · rw [mat3_adjugate_cofactor A a c e b₁ d b₂ hc1 hae.symm hc2.symm hd1 hb.symm hd2.symm]; simp [hAv, he1, he2, hd1.symm]
  · rw [mat3_adjugate_cofactor A a c e b₂ d b₁ hc1 hae.symm hc2.symm hd2 hb hd1.symm]; simp [hAv, he1, he2, hd2.symm, hb.symm]
  · rw [mat3_adjugate_cofactor A e c a d b₁ b₂ hc2 hae hc1.symm hd1.symm hd2.symm hb.symm]; simp [hAv, hc2.symm, hd1, hd2]
  · rw [mat3_adjugate_cofactor A e c a b₁ d b₂ hc2 hae hc1.symm hd1 hb.symm hd2.symm]; simp [hAv, he1, he2, hd1.symm, hae.symm]
  · rw [mat3_adjugate_cofactor A e c a b₂ d b₁ hc2 hae hc1.symm hd2 hb hd1.symm]; simp [hAv, he1, he2, hd2.symm, hb.symm, hae.symm]

private lemma mat3_det_deriv_class (L : Mat3C →ₗ[ℂ] Mat3C) (hdet : ∀ A : Mat3C, (A.adjugate * L A).trace = 0) :
    ∃ X₁ X₂ : Mat3C, X₁.trace = 0 ∧ X₂.trace = 0 ∧ ∀ A : Mat3C, L A = X₁ * A - A * X₂ := by
  let E (i j : Fin 3) : Mat3C := Matrix.single i j 1
  have htr (p q : Fin 3) (M : Mat3C) : (E p q * M).trace = M q p := mat3_trace_single p q M
  have hzero (a b e f : Fin 3) (ha : e ≠ a) (hb : f ≠ b) : L (E a b) e f = 0 := by
    have ⟨c, hc1, hc2⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ e := by fin_cases a <;> fin_cases e <;> first | exact absurd rfl ha | decide
    have ⟨d, hd1, hd2⟩ : ∃ d : Fin 3, d ≠ b ∧ d ≠ f := by fin_cases b <;> fin_cases f <;> first | exact absurd rfl hb | decide
    have heps : eps3 e a c * eps3 f b d ≠ 0 := by
      have h1 : eps3 e a c ≠ 0 := by fin_cases a <;> fin_cases e <;> fin_cases c <;> first | exact absurd rfl ha | exact absurd rfl hc1 | exact absurd rfl hc2 | simp [eps3]
      have h2 : eps3 f b d ≠ 0 := by fin_cases b <;> fin_cases f <;> fin_cases d <;> first | exact absurd rfl hb | exact absurd rfl hd1 | exact absurd rfl hd2 | simp [eps3]
      exact mul_ne_zero h1 h2
    have h1 := hdet (E a b + E c d); have h2 := hdet (E a b - E c d)
    have hp := mat3_adj_two_singles a b c d e f ha hb hc1 hc2 hd1 hd2 1
    have hm := mat3_adj_two_singles a b c d e f ha hb hc1 hc2 hd1 hd2 (-1)
    rw [one_smul] at hp; rw [neg_one_smul, ← sub_eq_add_neg] at hm
    rw [hp, map_add, Matrix.smul_mul, Matrix.trace_smul, htr] at h1
    rw [hm, map_sub, Matrix.smul_mul, Matrix.trace_smul, htr] at h2
    simp only [smul_eq_mul, one_mul, neg_one_mul, Matrix.add_apply, Matrix.sub_apply] at h1 h2
    exact (mul_eq_zero.mp (by linear_combination h1 - h2 : (2 : ℂ) * (eps3 e a c * eps3 f b d) * L (E a b) e f = 0)).resolve_left
      (mul_ne_zero (by norm_num) heps)
  have h2x2 (a e b₁ b₂ : Fin 3) (hae : a ≠ e) (hb : b₁ ≠ b₂) :
      L (E a b₁) e b₁ = L (E a b₂) e b₂ ∧ L (E a b₁) a b₂ = L (E e b₁) e b₂ ∧
      L (E a b₁) a b₁ - L (E a b₂) a b₂ = L (E e b₁) e b₁ - L (E e b₂) e b₂ := by
    have ⟨c, hc1, hc2⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ e := by fin_cases a <;> fin_cases e <;> first | exact absurd rfl hae | decide
    have ⟨d, hd1, hd2⟩ : ∃ d : Fin 3, d ≠ b₁ ∧ d ≠ b₂ := by fin_cases b₁ <;> fin_cases b₂ <;> first | exact absurd rfl hb | decide
    have heval (u v w z : ℂ) : (z * (u * L (E a b₁) a b₁ + v * L (E a b₂) a b₁ + w * L (E e b₁) a b₁) -
        v * (u * L (E a b₁) e b₁ + w * L (E e b₁) e b₁ + z * L (E e b₂) e b₁) -
        w * (u * L (E a b₁) a b₂ + v * L (E a b₂) a b₂ + z * L (E e b₂) a b₂) +
        u * (v * L (E a b₂) e b₂ + w * L (E e b₁) e b₂ + z * L (E e b₂) e b₂) +
        (u * z - v * w) * L (E c d) c d) = 0 := by
      let A := E c d + u • E a b₁ + v • E a b₂ + w • E e b₁ + z • E e b₂
      have hA := hdet A
      have hε : eps3 c a e * eps3 d b₁ b₂ ≠ 0 := by
        have h1 : eps3 c a e ≠ 0 := by fin_cases a <;> fin_cases e <;> fin_cases c <;> first | exact absurd rfl hae | exact absurd rfl hc1 | exact absurd rfl hc2 | simp [eps3]
        have h2 : eps3 d b₁ b₂ ≠ 0 := by fin_cases b₁ <;> fin_cases b₂ <;> fin_cases d <;> first | exact absurd rfl hb | exact absurd rfl hd1 | exact absurd rfl hd2 | simp [eps3]
        exact mul_ne_zero h1 h2
      have hadj : A.adjugate = (eps3 c a e * eps3 d b₁ b₂) • ((u * z - v * w) • E d c + z • E b₁ a - v • E b₁ e - w • E b₂ a + u • E b₂ e) :=
        mat3_adj_five_elem a e c b₁ b₂ d hae hb hc1 hc2 hd1 hd2 u v w z
      rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hA
      have h0 := (mul_eq_zero.mp hA).resolve_left hε
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, htr, A, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply] at h0
      rw [hzero c d a b₁ hc1.symm hd1.symm, hzero c d e b₁ hc2.symm hd1.symm, hzero c d a b₂ hc1.symm hd2.symm, hzero c d e b₂ hc2.symm hd2.symm,
        hzero a b₁ c d hc1 hd1, hzero a b₂ c d hc1 hd2, hzero e b₁ c d hc2 hd1, hzero e b₂ c d hc2 hd2,
        hzero a b₁ e b₂ hae.symm hb.symm, hzero a b₂ e b₁ hae.symm hb, hzero e b₁ a b₂ hae hb.symm, hzero e b₂ a b₁ hae hb] at h0
      linear_combination h0
    exact ⟨by linear_combination -heval 1 1 0 0, by linear_combination -heval 1 0 1 0, by linear_combination heval 1 0 0 1 + heval 0 1 1 0⟩
  have htr0 : L (E 0 0) 0 0 + L (E 1 1) 1 1 + L (E 2 2) 2 2 = 0 := by
    have h := hdet (1 : Mat3C)
    rw [Matrix.adjugate_one, Matrix.one_mul, show (1 : Mat3C) = E 0 0 + E 1 1 + E 2 2 by ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.single], map_add, map_add] at h
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Fin.sum_univ_three,
      hzero 1 1 0 0 (by decide) (by decide), hzero 2 2 0 0 (by decide) (by decide),
      hzero 0 0 1 1 (by decide) (by decide), hzero 2 2 1 1 (by decide) (by decide),
      hzero 0 0 2 2 (by decide) (by decide), hzero 1 1 2 2 (by decide) (by decide), add_zero, zero_add] at h
    exact h
  let Y₁ : Mat3C := Matrix.of fun e a => L (E a 0) e 0
  let Y₂ : Mat3C := Matrix.of fun b f => if b = f then L (E 0 0) 0 0 - L (E 0 b) 0 b else -L (E 0 b) 0 f
  let c : ℂ := Y₁.trace / 3
  refine ⟨Y₁ - c • 1, Y₂ - c • 1, by simp [c, Matrix.trace_sub, Matrix.trace_smul], ?_, fun A => ?_⟩
  · have htrY : Y₁.trace = Y₂.trace := by
      simp only [Y₁, Y₂, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fin.sum_univ_three, ↓reduceIte]
      linear_combination htr0 - (h2x2 0 1 0 1 (by decide) (by decide)).2.2 - (h2x2 0 2 0 2 (by decide) (by decide)).2.2
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, ← htrY]; simp [c]
  · have hE (a b : Fin 3) : L (E a b) = Y₁ * E a b - E a b * Y₂ := by
      ext e f
      rw [show (Y₁ * E a b - E a b * Y₂) e f = (if f = b then Y₁ e a else 0) - (if e = a then Y₂ b f else 0) by
        fin_cases a <;> fin_cases b <;> fin_cases e <;> fin_cases f <;> simp [E, Matrix.mul_apply, Matrix.single]]
      by_cases hea : e = a <;> by_cases hfb : f = b
      · rw [hea, hfb]; simp only [↓reduceIte, Y₁, Y₂, Matrix.of_apply]
        by_cases ha0 : a = 0; · subst ha0; ring
        · by_cases hb0 : b = 0; · subst hb0; ring
          · linear_combination (h2x2 0 a 0 b (Ne.symm ha0) (Ne.symm hb0)).2.2
      · rw [hea]; simp only [hfb, ↓reduceIte, zero_sub, Y₂, Matrix.of_apply, Ne.symm hfb, neg_neg]
        by_cases ha0 : a = 0; · subst ha0; rfl
        · exact (h2x2 0 a b f (Ne.symm ha0) (Ne.symm hfb)).2.1.symm
      · rw [hfb]; simp only [hea, ↓reduceIte, sub_zero, Y₁, Matrix.of_apply]
        by_cases hb0 : b = 0; · subst hb0; rfl
        · exact (h2x2 a e 0 b (Ne.symm hea) (Ne.symm hb0)).1.symm
      · simp only [hea, hfb, ↓reduceIte, sub_zero]; exact hzero a b e f hea hfb
    have hA : A = ∑ a : Fin 3, ∑ b : Fin 3, A a b • E a b := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.single, Fin.sum_univ_three]
    have hL : L A = Y₁ * A - A * Y₂ := by
      conv_lhs => rw [hA]; simp only [map_sum, map_smul, hE]
      conv_rhs => rw [hA]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_sub_distrib, smul_sub]
    rw [hL, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]; abel

private lemma e6Param_diag_part (D : E6LieAlg) :
    ∃ S₁ S₂ S₃ : SU3Alg,
      let g : TriC → TriC := fun M => albertToTri ((D - e6ParamMap (S₁, S₂, S₃, 0)).1 *ᵥ triToAlbert M)
      (∀ A, (g (A, 0, 0)).1 = 0) ∧ (∀ B, (g (0, B, 0)).2.1 = 0) ∧ (∀ C, (g (0, 0, C)).2.2 = 0) := by
  let E (i j : Fin 3) : Mat3C := Matrix.single i j 1
  let f : TriC →ₗ[ℂ] TriC := ⟨⟨fun M => albertToTri (D.1 *ᵥ triToAlbert M),
    fun M N => by rw [triToAlbert_add, Matrix.mulVec_add, albertToTri_add]⟩,
    fun c M => by dsimp only; rw [triToAlbert_smul, Matrix.mulVec_smul, albertToTri_smul]; rfl⟩
  have hcub (A B C : Mat3C) : ((A.adjugate - B * C) * (f (A, B, C)).1).trace +
      ((B.adjugate - C * A) * (f (A, B, C)).2.1).trace + ((C.adjugate - A * B) * (f (A, B, C)).2.2).trace = 0 := by
    have h := D.2.2 (triToAlbert (A, B, C)); rwa [dotProduct_albertSharpC_eq_tri, albertToTri_triToAlbert] at h
  obtain ⟨X₁, X₂, hX₁t, hX₂t, hf11⟩ := mat3_det_deriv_class
    ⟨⟨fun A => (f (A, 0, 0)).1, fun A B => by have h := congrArg Prod.fst (f.map_add (A, 0, 0) (B, 0, 0)); simpa using h⟩,
     fun c A => by dsimp only; have h := congrArg Prod.fst (f.map_smul c (A, 0, 0)); simpa using h⟩
    (fun A => by simpa [Matrix.adjugate_zero] using hcub A 0 0)
  obtain ⟨Y₂, Y₃, hY₂t, hY₃t, hf22⟩ := mat3_det_deriv_class
    ⟨⟨fun B => (f (0, B, 0)).2.1, fun A B => by have h := congrArg (fun p : TriC => p.2.1) (f.map_add (0, A, 0) (0, B, 0)); simpa using h⟩,
     fun c B => by dsimp only; have h := congrArg (fun p : TriC => p.2.1) (f.map_smul c (0, B, 0)); simpa using h⟩
    (fun B => by simpa [Matrix.adjugate_zero] using hcub 0 B 0)
  obtain ⟨Z₃, Z₁, hZ₃t, hZ₁t, hf33⟩ := mat3_det_deriv_class
    ⟨⟨fun C => (f (0, 0, C)).2.2, fun A B => by have h := congrArg (fun p : TriC => p.2.2) (f.map_add (0, 0, A) (0, 0, B)); simpa using h⟩,
     fun c C => by dsimp only; have h := congrArg (fun p : TriC => p.2.2) (f.map_smul c (0, 0, C)); simpa using h⟩
    (fun C => by simpa [Matrix.adjugate_zero] using hcub 0 0 C)
  have hskew (M N : TriC) : ((f M).1ᴴ * N.1 + M.1ᴴ * (f N).1 + (f M).2.1ᴴ * N.2.1 + M.2.1ᴴ * (f N).2.1 +
      (f M).2.2ᴴ * N.2.2 + M.2.2ᴴ * (f N).2.2).trace = 0 := e6LieAlg_tri_skew D M N
  have hsu_skew (U V : Mat3C) (hUt : U.trace = 0) (hVt : V.trace = 0)
      (hsk : ∀ A B : Mat3C, ((U * A - A * V)ᴴ * B + Aᴴ * (U * B - B * V)).trace = 0) : Uᴴ = -U ∧ Vᴴ = -V := by
    have h0 (A B : Mat3C) : ((Uᴴ + U) * (B * Aᴴ) - (Vᴴ + V) * (Aᴴ * B)).trace = 0 := by
      have h := hsk A B
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.trace_add, Matrix.trace_sub] at h ⊢
      have h1 : (Aᴴ * Uᴴ * B).trace = (Uᴴ * (B * Aᴴ)).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm Aᴴ, Matrix.mul_assoc]
      have h2 : (Aᴴ * (U * B)).trace = (U * (B * Aᴴ)).trace := by rw [Matrix.trace_mul_comm Aᴴ, Matrix.mul_assoc]
      have h3 : (Vᴴ * Aᴴ * B).trace = (Vᴴ * (Aᴴ * B)).trace := by rw [Matrix.mul_assoc]
      have h4 : (Aᴴ * (B * V)).trace = (V * (Aᴴ * B)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Aᴴ * B)]
      linear_combination h - h1 - h2 + h3 + h4
    have hUoff (i k : Fin 3) (hik : i ≠ k) : (Uᴴ + U) i k = 0 := by
      have h := h0 (E i 0) (E k 0); fin_cases i <;> fin_cases k <;>
        first | exact absurd rfl hik | simpa [E, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single, Fin.sum_univ_three] using h
    have hVoff (j l : Fin 3) (hjl : j ≠ l) : (Vᴴ + V) l j = 0 := by
      have h := h0 (E 0 j) (E 0 l); fin_cases j <;> fin_cases l <;>
        first | exact absurd rfl hjl | (simp [E, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single, Fin.sum_univ_three] at h ⊢; linear_combination -h)
    have hdiag (i j : Fin 3) : (Uᴴ + U) i i = (Vᴴ + V) j j := by
      have h := h0 (E i j) (E i j); fin_cases i <;> fin_cases j <;>
        (simp [E, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single, Fin.sum_univ_three] at h ⊢; linear_combination h)
    have hUt2 : (Uᴴ + U).trace = 0 := by rw [Matrix.trace_add, Matrix.trace_conjTranspose, hUt, star_zero, add_zero]
    have hV0 (j : Fin 3) : (Vᴴ + V) j j = 0 := by
      have h := hUt2; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, hdiag _ j] at h; linear_combination (1 / 3 : ℂ) * h
    have hU0 (i : Fin 3) : (Uᴴ + U) i i = 0 := by rw [hdiag i 0, hV0 0]
    refine ⟨?_, ?_⟩
    · ext i j; by_cases h : i = j
      · subst h; exact eq_neg_of_add_eq_zero_left (by simpa using hU0 i)
      · exact eq_neg_of_add_eq_zero_left (by simpa using hUoff i j h)
    · ext i j; by_cases h : i = j
      · subst h; exact eq_neg_of_add_eq_zero_left (by simpa using hV0 i)
      · exact eq_neg_of_add_eq_zero_left (by simpa using hVoff j i (Ne.symm h))
  have h1sk := hsu_skew X₁ X₂ hX₁t hX₂t fun A B => by
    have h := hskew (A, 0, 0) (B, 0, 0)
    have hA : (f (A, 0, 0)).1 = X₁ * A - A * X₂ := hf11 A
    have hB : (f (B, 0, 0)).1 = X₁ * B - B * X₂ := hf11 B
    rw [hA, hB] at h; simpa only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero] using h
  have h2sk := hsu_skew Y₂ Y₃ hY₂t hY₃t fun A B => by
    have h := hskew (0, A, 0) (0, B, 0)
    have hA : (f (0, A, 0)).2.1 = Y₂ * A - A * Y₃ := hf22 A
    have hB : (f (0, B, 0)).2.1 = Y₂ * B - B * Y₃ := hf22 B
    rw [hA, hB] at h; simpa only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] using h
  have h3sk := hsu_skew Z₃ Z₁ hZ₃t hZ₁t fun A B => by
    have h := hskew (0, 0, A) (0, 0, B)
    have hA : (f (0, 0, A)).2.2 = Z₃ * A - A * Z₁ := hf33 A
    have hB : (f (0, 0, B)).2.2 = Z₃ * B - B * Z₁ := hf33 B
    rw [hA, hB] at h; simpa only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] using h
  have hmatch : Y₂ = X₂ ∧ Z₃ = Y₃ ∧ Z₁ = X₁ := by
    have htri (A B C : Mat3C) : (A * (X₂ - Y₂) * B * C + B * (Y₃ - Z₃) * C * A + C * (Z₁ - X₁) * A * B).trace = 0 := by
      have hp1 := hcub A B C; have hp2 := hcub A B (-C); have hp3 := hcub A (-B) C; have hp4 := hcub A (-B) (-C)
      have hlin_s (b c : ℂ) : f (A, b • B, c • C) = f (A, 0, 0) + b • f (0, B, 0) + c • f (0, 0, C) := by
        rw [← map_smul, ← map_smul, ← map_add, ← map_add]; congr 1; ext <;> simp
      have hneg (M : Mat3C) : (-M).adjugate = M.adjugate := by rw [show -M = (-1 : ℂ) • M by simp, Matrix.adjugate_smul]; simp
      have h1' := hlin_s 1 1; have h2' := hlin_s 1 (-1); have h3' := hlin_s (-1) 1; have h4' := hlin_s (-1) (-1)
      simp only [one_smul, neg_one_smul] at h1' h2' h3' h4'
      rw [h1'] at hp1; rw [h2', hneg] at hp2; rw [h3', hneg] at hp3; rw [h4', hneg, hneg] at hp4
      have hnfst (M : TriC) : (-M).1 = -M.1 := rfl
      have hnsnd (M : TriC) : (-M).2 = -M.2 := rfl
      have hnfst2 (M : Mat3C × Mat3C) : (-M).1 = -M.1 := rfl
      have hnsnd2 (M : Mat3C × Mat3C) : (-M).2 = -M.2 := rfl
      simp only [Prod.fst_add, Prod.snd_add, hnfst, hnsnd, hnfst2, hnsnd2, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
        Matrix.sub_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg] at hp1 hp2 hp3 hp4
      have hsum : -4 * ((B * C * (f (A, 0, 0)).1).trace + (C * A * (f (0, B, 0)).2.1).trace + (A * B * (f (0, 0, C)).2.2).trace) = 0 := by
        linear_combination hp1 - hp2 - hp3 + hp4
      have h0 := (mul_eq_zero.mp hsum).resolve_left (by norm_num)
      rw [show (f (A, 0, 0)).1 = X₁ * A - A * X₂ from hf11 A, show (f (0, B, 0)).2.1 = Y₂ * B - B * Y₃ from hf22 B,
        show (f (0, 0, C)).2.2 = Z₃ * C - C * Z₁ from hf33 C] at h0
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.mul_assoc] at h0 ⊢
      have hc1 : (B * (C * (X₁ * A))).trace = (C * (X₁ * (A * B))).trace := by rw [Matrix.trace_mul_comm B, Matrix.mul_assoc, Matrix.mul_assoc]
      have hc2 : (B * (C * (A * X₂))).trace = (A * (X₂ * (B * C))).trace := by rw [← Matrix.mul_assoc B C, Matrix.trace_mul_comm (B * C), Matrix.mul_assoc]
      have hc3 : (C * (A * (Y₂ * B))).trace = (A * (Y₂ * (B * C))).trace := by rw [Matrix.trace_mul_comm C, Matrix.mul_assoc, Matrix.mul_assoc]
      have hc4 : (C * (A * (B * Y₃))).trace = (B * (Y₃ * (C * A))).trace := by rw [← Matrix.mul_assoc C A, Matrix.trace_mul_comm (C * A), Matrix.mul_assoc]
      have hc5 : (A * (B * (Z₃ * C))).trace = (B * (Z₃ * (C * A))).trace := by rw [Matrix.trace_mul_comm A, Matrix.mul_assoc, Matrix.mul_assoc]
      have hc6 : (A * (B * (C * Z₁))).trace = (C * (Z₁ * (A * B))).trace := by rw [← Matrix.mul_assoc A B, Matrix.trace_mul_comm (A * B), Matrix.mul_assoc]
      linear_combination -h0 + hc1 - hc2 + hc3 - hc4 + hc5 - hc6
    have hoff (P Q R : Mat3C) (hP : ∀ A B C, (A * P * B * C + B * Q * C * A + C * R * A * B).trace = 0)
        (hPt : P.trace = 0) (hQt : Q.trace = 0) (hRt : R.trace = 0) : P = 0 := by
      have ho (b c : Fin 3) (hbc : b ≠ c) : P b c = 0 := by
        have h := hP (E 0 b) (E c 0) (E 0 0)
        rw [Matrix.trace_add, Matrix.trace_add, mat3_trace_single_mul, mat3_trace_single_mul, mat3_trace_single_mul] at h
        simpa [hbc, hbc.symm] using h
      have hd (a b d : Fin 3) : P b b + Q d d + R a a = 0 := by
        have h := hP (E a b) (E b d) (E d a)
        rw [Matrix.trace_add, Matrix.trace_add, mat3_trace_single_mul, mat3_trace_single_mul, mat3_trace_single_mul] at h
        simpa using h
      have hd0 (b : Fin 3) : P b b = 0 := by
        have h1 := hd 0 b 0; have h2 := hd 1 b 1; have h3 := hd 2 b 2
        have hQ : Q 0 0 + Q 1 1 + Q 2 2 = 0 := by simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using hQt
        have hR : R 0 0 + R 1 1 + R 2 2 = 0 := by simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using hRt
        linear_combination (1 / 3 : ℂ) * (h1 + h2 + h3 - hQ - hR)
      ext i j; by_cases h : i = j
      · subst h; exact hd0 i
      · exact ho i j h
    have hP1 : X₂ - Y₂ = 0 := hoff (X₂ - Y₂) (Y₃ - Z₃) (Z₁ - X₁) htri (by simp [hX₂t, hY₂t]) (by simp [hY₃t, hZ₃t]) (by simp [hZ₁t, hX₁t])
    have hP2 : Y₃ - Z₃ = 0 := hoff (Y₃ - Z₃) (Z₁ - X₁) (X₂ - Y₂) (fun A B C => by have h := htri C A B; simp only [Matrix.trace_add] at h ⊢; linear_combination h) (by simp [hY₃t, hZ₃t]) (by simp [hZ₁t, hX₁t]) (by simp [hX₂t, hY₂t])
    have hP3 : Z₁ - X₁ = 0 := hoff (Z₁ - X₁) (X₂ - Y₂) (Y₃ - Z₃) (fun A B C => by have h := htri B C A; simp only [Matrix.trace_add] at h ⊢; linear_combination h) (by simp [hZ₁t, hX₁t]) (by simp [hX₂t, hY₂t]) (by simp [hY₃t, hZ₃t])
    exact ⟨(sub_eq_zero.mp hP1).symm, (sub_eq_zero.mp hP2).symm, sub_eq_zero.mp hP3⟩
  let S₁ : SU3Alg := ⟨X₁, h1sk.1, hX₁t⟩; let S₂ : SU3Alg := ⟨X₂, h1sk.2, hX₂t⟩; let S₃ : SU3Alg := ⟨Y₃, h2sk.2, hY₃t⟩
  refine ⟨S₁, S₂, S₃, ?_⟩
  have hg_eq (M : TriC) : albertToTri ((D - e6ParamMap (S₁, S₂, S₃, 0)).1 *ᵥ triToAlbert M) = f M - e6TriSu3 S₁ S₂ S₃ M := by
    change albertToTri ((D.1 - e6ParamMat (S₁, S₂, S₃, 0)) *ᵥ triToAlbert M) = _
    rw [Matrix.sub_mulVec, sub_eq_add_neg, albertToTri_add,
      show albertToTri (-(e6ParamMat (S₁, S₂, S₃, 0) *ᵥ triToAlbert M)) = -albertToTri (e6ParamMat (S₁, S₂, S₃, 0) *ᵥ triToAlbert M) by simpa using albertToTri_smul (-1) _,
      e6ParamMat, triEndMat_mulVec _ (e6TriOp_add _) (e6TriOp_smul _), albertToTri_triToAlbert, albertToTri_triToAlbert, ← sub_eq_add_neg]
    congr 1; simp [e6TriOp, e6TriD1, e6TriD2]; ext <;> simp
  refine ⟨fun A => ?_, fun B => ?_, fun C => ?_⟩
  · have hA : (f (A, 0, 0)).1 = X₁ * A - A * X₂ := hf11 A
    dsimp only; rw [hg_eq]; simp [e6TriSu3, S₁, S₂, hA]
  · have hB : (f (0, B, 0)).2.1 = Y₂ * B - B * Y₃ := hf22 B
    dsimp only; rw [hg_eq]; simp [e6TriSu3, S₂, S₃, hB, hmatch.1]
  · have hC : (f (0, 0, C)).2.2 = Z₃ * C - C * Z₁ := hf33 C
    dsimp only; rw [hg_eq]; simp [e6TriSu3, S₃, S₁, hC, hmatch.2.1, hmatch.2.2]

private lemma e6Param_h12_h23 (D₂ : E6LieAlg)
    (hh_diag : let h (M : TriC) := albertToTri (D₂.1 *ᵥ triToAlbert M)
      (∀ A, (h (A, 0, 0)).1 = 0) ∧ (∀ B, (h (0, B, 0)).2.1 = 0) ∧ (∀ C, (h (0, 0, C)).2.2 = 0)) :
    let h (M : TriC) := albertToTri (D₂.1 *ᵥ triToAlbert M)
    (∀ A B, (A.adjugate * (h (0, B, 0)).1).trace = (A * B * (h (A, 0, 0)).2.2).trace) ∧
    (∀ B C, (B.adjugate * (h (0, 0, C)).2.1).trace = (B * C * (h (0, B, 0)).1).trace) := by
  let h : TriC →ₗ[ℂ] TriC := ⟨⟨fun M => albertToTri (D₂.1 *ᵥ triToAlbert M), fun M N => by rw [triToAlbert_add, Matrix.mulVec_add, albertToTri_add]⟩,
    fun c M => by dsimp only; rw [triToAlbert_smul, Matrix.mulVec_smul, albertToTri_smul]; rfl⟩
  have hgcub (A B C : Mat3C) : ((A.adjugate - B * C) * (h (A, B, C)).1).trace +
      ((B.adjugate - C * A) * (h (A, B, C)).2.1).trace + ((C.adjugate - A * B) * (h (A, B, C)).2.2).trace = 0 := by
    have h0 := D₂.2.2 (triToAlbert (A, B, C)); rwa [dotProduct_albertSharpC_eq_tri, albertToTri_triToAlbert] at h0
  have hnfst (M : TriC) : (-M).1 = -M.1 := rfl; have hnsnd (M : TriC) : (-M).2 = -M.2 := rfl
  have hnfst2 (M : Mat3C × Mat3C) : (-M).1 = -M.1 := rfl; have hnsnd2 (M : Mat3C × Mat3C) : (-M).2 = -M.2 := rfl
  refine ⟨fun A B => ?_, fun B C => ?_⟩
  · have hp := hgcub A B 0; have hm := hgcub (-A) B 0
    have hlin (s : ℂ) : h (s • A, B, 0) = s • h (A, 0, 0) + h (0, B, 0) := by rw [← map_smul, ← map_add]; congr 1; ext <;> simp
    have h1 := hlin 1; have h2 := hlin (-1); simp only [one_smul, neg_one_smul] at h1 h2
    have hneg : (-A).adjugate = A.adjugate := by rw [show -A = (-1 : ℂ) • A by simp, Matrix.adjugate_smul]; simp
    rw [h1] at hp; rw [h2, hneg] at hm
    simp only [Matrix.adjugate_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_sub, Matrix.neg_mul, Matrix.mul_neg,
      Prod.fst_add, Prod.snd_add, hnfst, hnsnd, hnfst2, hnsnd2, show (h (A, 0, 0)).1 = 0 from hh_diag.1 A,
      show (h (0, B, 0)).2.1 = 0 from hh_diag.2.1 B, add_zero, zero_add, neg_zero, Matrix.mul_add, Matrix.trace_add, Matrix.trace_neg] at hp hm
    linear_combination (1 / 2 : ℂ) * (hp + hm)
  · have hp := hgcub 0 B C; have hm := hgcub 0 (-B) C
    have hlin (s : ℂ) : h (0, s • B, C) = s • h (0, B, 0) + h (0, 0, C) := by rw [← map_smul, ← map_add]; congr 1; ext <;> simp
    have h1 := hlin 1; have h2 := hlin (-1); simp only [one_smul, neg_one_smul] at h1 h2
    have hneg : (-B).adjugate = B.adjugate := by rw [show -B = (-1 : ℂ) • B by simp, Matrix.adjugate_smul]; simp
    rw [h1] at hp; rw [h2, hneg] at hm
    simp only [Matrix.adjugate_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_sub, Matrix.neg_mul, Matrix.mul_neg,
      Prod.fst_add, Prod.snd_add, hnfst, hnsnd, hnfst2, hnsnd2, show (h (0, B, 0)).2.1 = 0 from hh_diag.2.1 B,
      show (h (0, 0, C)).2.2 = 0 from hh_diag.2.2 C, add_zero, zero_add, neg_zero, Matrix.mul_add, Matrix.trace_add, Matrix.trace_neg] at hp hm
    linear_combination (1 / 2 : ℂ) * (hp + hm)

private lemma e6Param_hh12 (D₂ : E6LieAlg)
    (h12_31 : ∀ A B, (A.adjugate * (albertToTri (D₂.1 *ᵥ triToAlbert (0, B, 0))).1).trace =
      (A * B * (albertToTri (D₂.1 *ᵥ triToAlbert (A, 0, 0))).2.2).trace)
    (hh12_canon : ∀ a b c : Fin 3, (albertToTri (D₂.1 *ᵥ triToAlbert (0, Matrix.single (b + 1) c 1, 0))).1 a (b + 2) = 0)
    (B : Mat3C) : (albertToTri (D₂.1 *ᵥ triToAlbert (0, B, 0))).1 = 0 := by
  let E (i j : Fin 3) : Mat3C := Matrix.single i j 1
  let h : TriC →ₗ[ℂ] TriC := ⟨⟨fun M => albertToTri (D₂.1 *ᵥ triToAlbert M), fun M N => by rw [triToAlbert_add, Matrix.mulVec_add, albertToTri_add]⟩,
    fun c M => by dsimp only; rw [triToAlbert_smul, Matrix.mulVec_smul, albertToTri_smul]; rfl⟩
  have hh12_zero (j c a p : Fin 3) : (h (0, E j c, 0)).1 a p = 0 := by
    by_cases hpj : p = j
    · subst hpj; have h0 := h12_31 (E (a + 1) (p + 1) + E (a + 2) (p + 2)) (E p c)
      rw [show (E (a + 1) (p + 1) + E (a + 2) (p + 2)).adjugate = E p a by simpa [E] using (mat3_adj_two_elem a p 1).2,
        mat3_trace_single, Matrix.add_mul, mat3_single_mul, mat3_single_mul, if_neg (by fin_cases p <;> decide), if_neg (by fin_cases p <;> decide)] at h0; simpa [h] using h0
    · by_cases h1 : p = j + 1
      · subst h1; have h0 := hh12_canon a (j + 2) c; fin_cases j <;> simpa [h, E] using h0
      · have h2 : p = j + 2 := by fin_cases j <;> fin_cases p <;> simp_all
        subst h2
        have hrel (u : Fin 3) : (h (0, E u c, 0)).1 a (u + 2) = -(h (0, E (u + 2) c, 0)).1 a u := by
          have ha := h12_31 (E (a + 1) (u + 1) + (1 : ℂ) • E (a + 2) u) (E u c)
          have hb := h12_31 (E (a + 1) (u + 1) + (-1 : ℂ) • E (a + 2) u) (E u c)
          have hc := h12_31 (E (a + 1) (u + 1) + (1 : ℂ) • E (a + 2) (u + 2)) (E (u + 2) c)
          have hd := h12_31 (E (a + 1) (u + 1) + (-1 : ℂ) • E (a + 2) (u + 2)) (E (u + 2) c)
          rw [(mat3_adj_two_elem a u 1).1, Matrix.smul_mul, Matrix.trace_smul, mat3_trace_single, Matrix.add_mul, Matrix.smul_mul, mat3_single_mul, mat3_single_mul, if_neg (by fin_cases u <;> decide), if_pos rfl] at ha
          rw [(mat3_adj_two_elem a u (-1)).1, Matrix.smul_mul, Matrix.trace_smul, mat3_trace_single, Matrix.add_mul, Matrix.smul_mul, mat3_single_mul, mat3_single_mul, if_neg (by fin_cases u <;> decide), if_pos rfl] at hb
          rw [(mat3_adj_two_elem a u 1).2, Matrix.smul_mul, Matrix.trace_smul, mat3_trace_single, Matrix.add_mul, Matrix.smul_mul, mat3_single_mul, mat3_single_mul, if_neg (by fin_cases u <;> decide), if_pos rfl] at hc
          rw [(mat3_adj_two_elem a u (-1)).2, Matrix.smul_mul, Matrix.trace_smul, mat3_trace_single, Matrix.add_mul, Matrix.smul_mul, mat3_single_mul, mat3_single_mul, if_neg (by fin_cases u <;> decide), if_pos rfl] at hd
          have hadd (M N : Mat3C) (s : ℂ) : (h (M + s • N, 0, 0)).2.2 = (h (M, 0, 0)).2.2 + s • (h (N, 0, 0)).2.2 := by
            rw [show (M + s • N, (0 : Mat3C), (0 : Mat3C)) = (M, 0, 0) + s • (N, 0, 0) by ext <;> simp, map_add, map_smul]; rfl
          simp only [show ∀ P, albertToTri (D₂.1 *ᵥ triToAlbert P) = h P from fun _ => rfl,
            hadd, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, zero_add, smul_eq_mul, one_mul, neg_one_mul, neg_neg] at ha hb hc hd
          linear_combination (1 / 2 : ℂ) * (-ha + hb + hc - hd)
        have hc0 : (h (0, E (j + 1 + 1) c, 0)).1 a (j + 1 + 2) = 0 := hh12_canon a (j + 1) c
        rw [show j + 1 + 1 = j + 2 by fin_cases j <;> decide, show j + 1 + 2 = j by fin_cases j <;> decide] at hc0
        rw [hrel j, hc0, neg_zero]
  exact mat3_lin_zero_of_single ⟨⟨fun B => (h (0, B, 0)).1, fun A B => by have h0 := congrArg Prod.fst (h.map_add (0, A, 0) (0, B, 0)); simpa using h0⟩,
    fun c B => by dsimp only; have h0 := congrArg Prod.fst (h.map_smul c (0, B, 0)); simpa using h0⟩ (fun j c => by ext a p; exact hh12_zero j c a p) B

private lemma e6Param_zero_of_diag_canon (D₂ : E6LieAlg)
    (hh_diag : let h (M : TriC) := albertToTri (D₂.1 *ᵥ triToAlbert M)
      (∀ A, (h (A, 0, 0)).1 = 0) ∧ (∀ B, (h (0, B, 0)).2.1 = 0) ∧ (∀ C, (h (0, 0, C)).2.2 = 0))
    (hh12_canon : ∀ a b c : Fin 3, (albertToTri (D₂.1 *ᵥ triToAlbert (0, Matrix.single (b + 1) c 1, 0))).1 a (b + 2) = 0) :
    D₂ = 0 := by
  let E (i j : Fin 3) : Mat3C := Matrix.single i j 1
  let h : TriC →ₗ[ℂ] TriC := ⟨⟨fun M => albertToTri (D₂.1 *ᵥ triToAlbert M), fun M N => by rw [triToAlbert_add, Matrix.mulVec_add, albertToTri_add]⟩,
    fun c M => by dsimp only; rw [triToAlbert_smul, Matrix.mulVec_smul, albertToTri_smul]; rfl⟩
  have ⟨h12_31, h23_12⟩ := e6Param_h12_h23 D₂ hh_diag
  have hh12 : ∀ B, (h (0, B, 0)).1 = 0 := e6Param_hh12 D₂ h12_31 hh12_canon
  have hh31 (A : Mat3C) : (h (A, 0, 0)).2.2 = 0 :=
    mat3_lin_zero_of_single ⟨⟨fun A => (h (A, 0, 0)).2.2, fun A B => by have h0 := congrArg (fun p : TriC => p.2.2) (h.map_add (A, 0, 0) (B, 0, 0)); simpa using h0⟩,
      fun c A => by dsimp only; have h0 := congrArg (fun p : TriC => p.2.2) (h.map_smul c (A, 0, 0)); simpa using h0⟩
      (fun i b => by
        ext c r; by_cases hri : r = i
        · subst hri; have h0 := h12_31 (E r b) (E b c); rw [show (albertToTri (D₂.1 *ᵥ triToAlbert (0, E b c, 0))).1 = 0 from hh12 _, Matrix.mul_zero, Matrix.trace_zero, mat3_single_mul, if_pos rfl, mat3_trace_single] at h0; exact h0.symm
        · have hp := h12_31 (E i b + E r (b + 1)) (E (b + 1) c); have hm := h12_31 (E i b - E r (b + 1)) (E (b + 1) c)
          rw [show (albertToTri (D₂.1 *ᵥ triToAlbert (0, E (b + 1) c, 0))).1 = 0 from hh12 _, Matrix.mul_zero, Matrix.trace_zero, Matrix.add_mul, mat3_single_mul, mat3_single_mul, if_neg (by fin_cases b <;> decide), if_pos rfl, zero_add] at hp
          rw [show (albertToTri (D₂.1 *ᵥ triToAlbert (0, E (b + 1) c, 0))).1 = 0 from hh12 _, Matrix.mul_zero, Matrix.trace_zero, Matrix.sub_mul, mat3_single_mul, mat3_single_mul, if_neg (by fin_cases b <;> decide), if_pos rfl, zero_sub, Matrix.neg_mul, Matrix.trace_neg] at hm
          have hadd : (h (E i b + E r (b + 1), 0, 0)).2.2 = (h (E i b, 0, 0)).2.2 + (h (E r (b + 1), 0, 0)).2.2 := by
            rw [show (E i b + E r (b + 1), (0 : Mat3C), (0 : Mat3C)) = (E i b, 0, 0) + (E r (b + 1), 0, 0) by ext <;> simp, map_add]; rfl
          have hsub : (h (E i b - E r (b + 1), 0, 0)).2.2 = (h (E i b, 0, 0)).2.2 - (h (E r (b + 1), 0, 0)).2.2 := by
            rw [show (E i b - E r (b + 1), (0 : Mat3C), (0 : Mat3C)) = (E i b, 0, 0) - (E r (b + 1), 0, 0) by ext <;> simp, map_sub]; rfl
          change 0 = (E r c * (h (E i b + E r (b + 1), 0, 0)).2.2).trace at hp
          change 0 = -(E r c * (h (E i b - E r (b + 1), 0, 0)).2.2).trace at hm
          rw [hadd, Matrix.mul_add, Matrix.trace_add, mat3_trace_single, mat3_trace_single] at hp
          rw [hsub, Matrix.mul_sub, Matrix.trace_sub, mat3_trace_single, mat3_trace_single] at hm
          rw [Matrix.zero_apply]; linear_combination -(1 / 2 : ℂ) * (hp - hm)) A
  have hh23 (C : Mat3C) : (h (0, 0, C)).2.1 = 0 :=
    mat3_lin_zero_of_single ⟨⟨fun C => (h (0, 0, C)).2.1, fun A B => by have h0 := congrArg (fun p : TriC => p.2.1) (h.map_add (0, 0, A) (0, 0, B)); simpa using h0⟩,
      fun c C => by dsimp only; have h0 := congrArg (fun p : TriC => p.2.1) (h.map_smul c (0, 0, C)); simpa using h0⟩
      (fun k a => by
        ext b q; have h0 := h23_12 (E (b + 1) (q + 1) + E (b + 2) (q + 2)) (E k a)
        rw [show (albertToTri (D₂.1 *ᵥ triToAlbert (0, _, 0))).1 = 0 from hh12 _, Matrix.mul_zero, Matrix.trace_zero,
          show (E (b + 1) (q + 1) + E (b + 2) (q + 2)).adjugate = E q b by simpa [E] using (mat3_adj_two_elem b q 1).2, mat3_trace_single] at h0; exact h0) C
  have hhsk (M N : TriC) : ((h M).1ᴴ * N.1 + M.1ᴴ * (h N).1 + (h M).2.1ᴴ * N.2.1 + M.2.1ᴴ * (h N).2.1 +
      (h M).2.2ᴴ * N.2.2 + M.2.2ᴴ * (h N).2.2).trace = 0 := e6LieAlg_tri_skew D₂ M N
  have h21 (A : Mat3C) : (h (A, 0, 0)).2.1 = 0 := by
    ext i j; have h0 := hhsk (A, 0, 0) (0, E i j, 0); rw [hh12] at h0
    simp only [Matrix.mul_zero, Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero, zero_add] at h0
    rw [Matrix.trace_mul_comm, mat3_trace_single] at h0; exact star_eq_zero.mp (by simpa [Matrix.conjTranspose_apply] using h0)
  have h32 (B : Mat3C) : (h (0, B, 0)).2.2 = 0 := by
    ext i j; have h0 := hhsk (0, B, 0) (0, 0, E i j); rw [hh23] at h0
    simp only [Matrix.mul_zero, Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero, zero_add] at h0
    rw [Matrix.trace_mul_comm, mat3_trace_single] at h0; exact star_eq_zero.mp (by simpa [Matrix.conjTranspose_apply] using h0)
  have h13 (C : Mat3C) : (h (0, 0, C)).1 = 0 := by
    ext i j; have h0 := hhsk (0, 0, C) (E i j, 0, 0); rw [hh31] at h0
    simp only [Matrix.mul_zero, Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero] at h0
    rw [Matrix.trace_mul_comm, mat3_trace_single] at h0; exact star_eq_zero.mp (by simpa [Matrix.conjTranspose_apply] using h0)
  have hh_zero (M : TriC) : h M = 0 := by
    rw [show M = (M.1, 0, 0) + (0, M.2.1, 0) + (0, 0, M.2.2) by ext <;> simp, map_add, map_add]
    exact Prod.ext (by simp [show (h (M.1, 0, 0)).1 = 0 from hh_diag.1 M.1, hh12, h13])
      (Prod.ext (by simp [h21, show (h (0, M.2.1, 0)).2.1 = 0 from hh_diag.2.1 M.2.1, hh23])
        (by simp [hh31, h32, show (h (0, 0, M.2.2)).2.2 = 0 from hh_diag.2.2 M.2.2]))
  exact Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change D₂.1 *ᵥ Pi.single j 1 = (0 : Mat27C) *ᵥ Pi.single j 1; rw [Matrix.zero_mulVec]
    have h1 := congrArg triToAlbert (hh_zero (albertToTri (Pi.single j 1)))
    simpa [h, triToAlbert_albertToTri, show triToAlbert 0 = 0 by simpa using triToAlbert_smul 0 0] using h1

/-- **Surjectivity of `e6ParamMap` (`E6LieAlg = su(3)³ ⊕ ℂ²⁷`).** -/
theorem e6ParamMap_surjective : Function.Surjective e6ParamMap := fun D => by
  let E (i j : Fin 3) : Mat3C := Matrix.single i j 1
  obtain ⟨S₁, S₂, S₃, hg_diag⟩ := e6Param_diag_part D
  let D₁ : E6LieAlg := D - e6ParamMap (S₁, S₂, S₃, 0)
  let g : TriC → TriC := fun M => albertToTri (D₁.1 *ᵥ triToAlbert M)
  let T : TriTensorC := fun a b c => (g (0, E (b + 1) c, 0)).1 a (b + 2)
  let D₂ : E6LieAlg := D₁ - e6ParamMap (0, 0, 0, T)
  have hh_eq (M : TriC) : albertToTri (D₂.1 *ᵥ triToAlbert M) = g M - (e6TriD1 T M + e6TriD2 T M) := by
    change albertToTri ((D₁.1 - e6ParamMat (0, 0, 0, T)) *ᵥ triToAlbert M) = _
    rw [Matrix.sub_mulVec, sub_eq_add_neg, albertToTri_add,
      show albertToTri (-(e6ParamMat (0, 0, 0, T) *ᵥ triToAlbert M)) = -albertToTri (e6ParamMat (0, 0, 0, T) *ᵥ triToAlbert M) by simpa using albertToTri_smul (-1) _,
      e6ParamMat, triEndMat_mulVec _ (e6TriOp_add _) (e6TriOp_smul _), albertToTri_triToAlbert, albertToTri_triToAlbert, ← sub_eq_add_neg]
    congr 1; simp [e6TriOp, e6TriSu3]
  have h1 := e6Param_zero_of_diag_canon D₂
    ⟨fun A => by dsimp only; rw [hh_eq]; ext i j; simp [e6TriD1, e6TriD2, show (g (A, 0, 0)).1 = 0 from hg_diag.1 A],
     fun B => by dsimp only; rw [hh_eq]; ext i j; simp [e6TriD1, e6TriD2, show (g (0, B, 0)).2.1 = 0 from hg_diag.2.1 B],
     fun C => by dsimp only; rw [hh_eq]; ext i j; simp [e6TriD1, e6TriD2, show (g (0, 0, C)).2.2 = 0 from hg_diag.2.2 C]⟩
    fun a b c => by
      rw [hh_eq]; simp only [Prod.fst_sub, Prod.fst_add, Matrix.sub_apply, Matrix.add_apply, e6TriD1, e6TriD2, Matrix.of_apply,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, add_zero]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [T, E, Matrix.single, Fin.sum_univ_three, eps3]
  refine ⟨(S₁, S₂, S₃, T), ?_⟩
  rw [show e6ParamMap (S₁, S₂, S₃, T) = e6ParamMap (S₁, S₂, S₃, 0) + e6ParamMap (0, 0, 0, T) by rw [← map_add]; congr 1; ext <;> simp]
  exact (eq_of_sub_eq_zero (by rw [← h1]; dsimp only [D₂, D₁]; abel)).symm

end
end EverythingIsALie.CompactLie.E7Lie