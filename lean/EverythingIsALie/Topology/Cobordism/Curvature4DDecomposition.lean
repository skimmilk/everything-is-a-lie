/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.Cobordism.Curvature4DBivector

/-!
# 4D Algebraic Curvature `SO(4) = SU(2)_+ × SU(2)_-` Irreducible Decomposition

Derives the complete irreducible `SO(4) = SU(2)_+ × SU(2)_-` decomposition of any 4D algebraic
curvature tensor `R : AlgRiemann4D` into `(W⁺, W⁻, B, s)` (`5 ⊕ 5 ⊕ 9 ⊕ 1`):

1. First Bianchi identity implies `tr(A) = tr(C) = R_sc / 4`.
2. Traceless symmetric `3 × 3` Weyl blocks `W⁺ = A - (R_sc / 12) I₃` and `W⁻ = C - (R_sc / 12) I₃`.
3. Exact traceless-Ricci bijection `Ric₀_{jl} = ∑_{a,b} B_{ab} E_{ab}(j, l)`, `|Ric₀|² = 4 |B|²`,
   and `IsEinstein R ↔ blockB R = 0`.
4. Exact Frobenius norm decomposition `|R|² = 4(|W⁺|² + |W⁻|²) + 2|Ric₀|² + R_sc² / 6`.
5. Constructive inverse `mkFromBlocks` proving an exact bijection between `AlgRiemann4D` and
   irreducible `(W⁺, W⁻, B, s)` data.
-/

noncomputable section

namespace EverythingIsALie.Topology.Curvature4D

open EverythingIsALie.Gauge.BPSTInstanton4D Matrix
open scoped BigOperators Matrix

/-! ## Section 1: First Bianchi Identity and Ricci Block Decomposition -/

private lemma eps4_sum_cyc_eq (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * (T i j k l + T i k l j + T i l j k) =
      3 * ∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * T i j k l := by
  have hperm1 : ∀ i j k l : Fin 4, eps4 i k l j = eps4 i j k l := by
    have h : ∀ i j k l : Fin 4, eps4Int i k l j = eps4Int i j k l := by decide
    intro i j k l; unfold eps4; rw [h i j k l]
  have hperm2 : ∀ i j k l : Fin 4, eps4 i l j k = eps4 i j k l := by
    have h : ∀ i j k l : Fin 4, eps4Int i l j k = eps4Int i j k l := by decide
    intro i j k l; unfold eps4; rw [h i j k l]
  have h1 : ∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * T i k l j =
      ∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * T i j k l :=
    Finset.sum_congr rfl fun i _ => by
      let e : (Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4) :=
        ⟨fun ⟨j, k, l⟩ => (k, l, j), fun ⟨k, l, j⟩ => (j, k, l), fun _ => rfl, fun _ => rfl⟩
      let f : Fin 4 × Fin 4 × Fin 4 → ℝ := fun x => eps4 i x.1 x.2.1 x.2.2 * T i x.1 x.2.1 x.2.2
      calc ∑ j, ∑ k, ∑ l, eps4 i j k l * T i k l j
          = ∑ x : Fin 4 × Fin 4 × Fin 4, f (e x) := by
              simp only [Fintype.sum_prod_type, f, e, Equiv.coe_fn_mk, hperm1]
        _ = ∑ x : Fin 4 × Fin 4 × Fin 4, f x := Equiv.sum_comp e f
        _ = _ := by simp only [Fintype.sum_prod_type, f]
  have h2 : ∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * T i l j k =
      ∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * T i j k l :=
    Finset.sum_congr rfl fun i _ => by
      let e : (Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4) :=
        ⟨fun ⟨j, k, l⟩ => (l, j, k), fun ⟨l, j, k⟩ => (j, k, l), fun _ => rfl, fun _ => rfl⟩
      let f : Fin 4 × Fin 4 × Fin 4 → ℝ := fun x => eps4 i x.1 x.2.1 x.2.2 * T i x.1 x.2.1 x.2.2
      calc ∑ j, ∑ k, ∑ l, eps4 i j k l * T i l j k
          = ∑ x : Fin 4 × Fin 4 × Fin 4, f (e x) := by
              simp only [Fintype.sum_prod_type, f, e, Equiv.coe_fn_mk, hperm2]
        _ = ∑ x : Fin 4 × Fin 4 × Fin 4, f x := Equiv.sum_comp e f
        _ = _ := by simp only [Fintype.sum_prod_type, f]
  have hadd :
      ∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * (T i j k l + T i k l j + T i l j k) =
      (∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * T i j k l) +
      (∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * T i k l j) +
      (∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * T i l j k) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- Contraction of `ε_{ijkl}` with `R_{ijkl}` vanishes by the first Bianchi identity. -/
theorem eps4_contract_riemann (R : AlgRiemann4D) :
    ∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * R.val i j k l = 0 := by
  have h := eps4_sum_cyc_eq R.val
  simp_rw [R.bianchi, mul_zero, Finset.sum_const_zero] at h; linarith

/-- First Bianchi forces `tr(A) = tr(C)`. -/
theorem trace_blockA_eq_trace_blockC (R : AlgRiemann4D) :
    Matrix.trace (blockA R) = Matrix.trace (blockC R) := by
  have h := eps4_contract_riemann R
  simp_rw [riemann_eq_mkBivectorTensor R] at h
  rw [eps4_contract_mkBivectorTensor, Fintype.sum_sum_type] at h
  simp only [bivSign, bivectorMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
    one_mul, neg_mul, Finset.sum_neg_distrib] at h
  change ∑ a, blockA R a a = ∑ a, blockC R a a; linarith

/-- Explicit Ricci decomposition `Ric_{jl} = ((tr A + tr C) / 2) δ_{jl} + ∑_{a,b} B_{ab} E_{ab}(j, l)`. -/
theorem ricci_eq_blocks (R : AlgRiemann4D) (j l : Fin 4) :
    ricci R j l =
      ((Matrix.trace (blockA R) + Matrix.trace (blockC R)) / 2) * (if j = l then 1 else 0) +
        ∑ a : Fin 3, ∑ b : Fin 3, blockB R a b * ricciBasis a b j l := by
  have hsym : ∀ (sd : Bool) (M : Matrix (Fin 3) (Fin 3) ℝ), M.IsSymm →
      ∑ a : Fin 3, ∑ b : Fin 3, M a b * (∑ i : Fin 4, thooftTensor sd a i j * thooftTensor sd b i l) =
        Matrix.trace M * (if j = l then 1 else 0) := fun sd M hM => by
    have hsw : ∑ a, ∑ b, M a b * (∑ i, thooftTensor sd a i j * thooftTensor sd b i l) =
        ∑ a, ∑ b, M a b * (∑ i, thooftTensor sd b i j * thooftTensor sd a i l) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        have hba : M b a = M a b := hM.apply a b
        rw [hba]
    have hdup : 2 * ∑ a, ∑ b, M a b * (∑ i, thooftTensor sd a i j * thooftTensor sd b i l) =
        ∑ a, ∑ b, M a b * ((if a = b then (2 : ℝ) else 0) * (if j = l then 1 else 0)) := by
      simp_rw [← thooftTensor_symm_contract sd _ _ j l, Finset.sum_add_distrib, mul_add,
        Finset.sum_add_distrib]; linarith
    have hdiag : ∑ a, ∑ b, M a b * ((if a = b then (2 : ℝ) else 0) * (if j = l then 1 else 0)) =
        2 * Matrix.trace M * (if j = l then 1 else 0) := by
      simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp only [↓reduceIte]; ring
    linarith
  unfold ricci; simp_rw [riemann_reconstruct R _ j _ l]; rw [← Finset.mul_sum]
  have hcomm :
      ∑ i, ∑ a, ∑ b, (blockA R a b * thooftEta a i j * thooftEta b i l +
        blockC R a b * thooftEtaBar a i j * thooftEtaBar b i l +
        blockB R a b * (thooftEta a i j * thooftEtaBar b i l + thooftEtaBar b i j * thooftEta a i l)) =
      (∑ a, ∑ b, blockA R a b * ∑ i, thooftEta a i j * thooftEta b i l) +
      (∑ a, ∑ b, blockC R a b * ∑ i, thooftEtaBar a i j * thooftEtaBar b i l) +
      2 * (∑ a, ∑ b, blockB R a b * ricciBasis a b j l) := by
    calc _ = ∑ i : Fin 4, ∑ ab : Fin 3 × Fin 3,
              (blockA R ab.1 ab.2 * thooftEta ab.1 i j * thooftEta ab.2 i l +
               blockC R ab.1 ab.2 * thooftEtaBar ab.1 i j * thooftEtaBar ab.2 i l +
               blockB R ab.1 ab.2 * (thooftEta ab.1 i j * thooftEtaBar ab.2 i l +
                 thooftEtaBar ab.2 i j * thooftEta ab.1 i l)) := by simp only [Fintype.sum_prod_type]
      _ = ∑ ab : Fin 3 × Fin 3, ∑ i : Fin 4,
              (blockA R ab.1 ab.2 * thooftEta ab.1 i j * thooftEta ab.2 i l +
               blockC R ab.1 ab.2 * thooftEtaBar ab.1 i j * thooftEtaBar ab.2 i l +
               blockB R ab.1 ab.2 * (thooftEta ab.1 i j * thooftEtaBar ab.2 i l +
                 thooftEtaBar ab.2 i j * thooftEta ab.1 i l)) := Finset.sum_comm
      _ = _ := by
            simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · congr 1
              · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
              · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              have hrb : ∑ i, (thooftEta a i j * thooftEtaBar b i l + thooftEtaBar b i j * thooftEta a i l) =
                  2 * ricciBasis a b j l := by
                rw [Finset.sum_add_distrib]
                have h2 : ∑ i, thooftEtaBar b i j * thooftEta a i l = ricciBasis a b l j :=
                  Finset.sum_congr rfl fun _ _ => mul_comm _ _
                change ricciBasis a b j l + _ = _; rw [h2, ricciBasis_symm]; ring
              calc ∑ i, blockB R a b * (thooftEta a i j * thooftEtaBar b i l + thooftEtaBar b i j * thooftEta a i l)
                  = blockB R a b * ∑ i, (thooftEta a i j * thooftEtaBar b i l + thooftEtaBar b i j * thooftEta a i l) :=
                      (Finset.mul_sum _ _ _).symm
                _ = 2 * (blockB R a b * ricciBasis a b j l) := by rw [hrb]; ring
  rw [hcomm]; simp only [thooftEta, thooftEtaBar]
  rw [hsym true _ (blockA_isSymm R), hsym false _ (blockC_isSymm R)]; ring

theorem trace_blockA_eq (R : AlgRiemann4D) : Matrix.trace (blockA R) = scalarCurv R / 4 := by
  have hsc : scalarCurv R = 2 * (Matrix.trace (blockA R) + Matrix.trace (blockC R)) := by
    unfold scalarCurv
    simp_rw [ricci_eq_blocks]
    simp only [↓reduceIte, mul_one, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hB0 : ∑ j : Fin 4, ∑ a : Fin 3, ∑ b : Fin 3, blockB R a b * ricciBasis a b j j = 0 := by
      calc _ = ∑ j : Fin 4, ∑ ab : Fin 3 × Fin 3, blockB R ab.1 ab.2 * ricciBasis ab.1 ab.2 j j := by
                simp only [Fintype.sum_prod_type]
        _ = ∑ ab : Fin 3 × Fin 3, ∑ j : Fin 4, blockB R ab.1 ab.2 * ricciBasis ab.1 ab.2 j j :=
                Finset.sum_comm
        _ = 0 := by simp [← Finset.mul_sum, ricciBasis_trace]
    rw [hB0]; norm_num; ring
  linarith [trace_blockA_eq_trace_blockC R]

theorem trace_blockC_eq (R : AlgRiemann4D) : Matrix.trace (blockC R) = scalarCurv R / 4 := by
  rw [← trace_blockA_eq_trace_blockC R, trace_blockA_eq R]

/-! ## Section 2: Irreducible `(W⁺, W⁻, B, s)` Decomposition and Norm Identities -/

/-- Scalar curvature block `s = R_sc / 12` (`A = W⁺ + s I₃`, `C = W⁻ + s I₃`). -/
def scalarBlock (R : AlgRiemann4D) : ℝ := scalarCurv R / 12

/-- Self-dual traceless symmetric `3 × 3` Weyl block `W⁺`. -/
def weylPlus (R : AlgRiemann4D) : Matrix (Fin 3) (Fin 3) ℝ :=
  blockA R - scalarBlock R • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Anti-self-dual traceless symmetric `3 × 3` Weyl block `W⁻`. -/
def weylMinus (R : AlgRiemann4D) : Matrix (Fin 3) (Fin 3) ℝ :=
  blockC R - scalarBlock R • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Frobenius norm squared of a `3 × 3` matrix. -/
def matNormSq (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, (M a b) ^ 2

def weylPlusNormSq (R : AlgRiemann4D) : ℝ := matNormSq (weylPlus R)
def weylMinusNormSq (R : AlgRiemann4D) : ℝ := matNormSq (weylMinus R)
def blockBNormSq (R : AlgRiemann4D) : ℝ := matNormSq (blockB R)

theorem weylPlus_isSymm (R : AlgRiemann4D) : (weylPlus R).IsSymm := by
  rw [Matrix.IsSymm, weylPlus, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    (blockA_isSymm R).eq]

theorem weylMinus_isSymm (R : AlgRiemann4D) : (weylMinus R).IsSymm := by
  rw [Matrix.IsSymm, weylMinus, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    (blockC_isSymm R).eq]

theorem weylPlus_trace (R : AlgRiemann4D) : Matrix.trace (weylPlus R) = 0 := by
  simp only [weylPlus, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, trace_blockA_eq, scalarBlock]; norm_num; ring

theorem weylMinus_trace (R : AlgRiemann4D) : Matrix.trace (weylMinus R) = 0 := by
  simp only [weylMinus, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, trace_blockC_eq, scalarBlock]; norm_num; ring

theorem blockA_eq_weylPlus_add (R : AlgRiemann4D) :
    blockA R = weylPlus R + scalarBlock R • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by simp [weylPlus]

theorem blockC_eq_weylMinus_add (R : AlgRiemann4D) :
    blockC R = weylMinus R + scalarBlock R • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by simp [weylMinus]

theorem matNormSq_nonneg (M : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ matNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem matNormSq_eq_zero_iff (M : Matrix (Fin 3) (Fin 3) ℝ) : matNormSq M = 0 ↔ M = 0 := by
  constructor
  · intro h; ext a b
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _)).mp h a (Finset.mem_univ a)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp ha b (Finset.mem_univ b)
    exact sq_eq_zero_iff.mp hb
  · rintro rfl; simp [matNormSq]

theorem ricci0_eq_blockB (R : AlgRiemann4D) (j l : Fin 4) :
    ricci0 R j l = ∑ a : Fin 3, ∑ b : Fin 3, blockB R a b * ricciBasis a b j l := by
  rw [ricci0, ricci_eq_blocks, trace_blockA_eq, trace_blockC_eq]; ring

theorem ricci0NormSq_eq_four_blockBNormSq (R : AlgRiemann4D) :
    ricci0NormSq R = 4 * blockBNormSq R := by
  unfold ricci0NormSq blockBNormSq matNormSq; simp_rw [ricci0_eq_blockB, sq]
  have h1 : ∀ j l, (∑ a, ∑ b, blockB R a b * ricciBasis a b j l) *
      (∑ c, ∑ d, blockB R c d * ricciBasis c d j l) =
      ∑ ab : Fin 3 × Fin 3, ∑ cd : Fin 3 × Fin 3, (blockB R ab.1 ab.2 * blockB R cd.1 cd.2) *
        (ricciBasis ab.1 ab.2 j l * ricciBasis cd.1 cd.2 j l) := fun j l => by
    rw [sum2_mul_sum2]; simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h1]
  have hcomm : ∑ j, ∑ l, ∑ ab : Fin 3 × Fin 3, ∑ cd : Fin 3 × Fin 3,
      (blockB R ab.1 ab.2 * blockB R cd.1 cd.2) * (ricciBasis ab.1 ab.2 j l * ricciBasis cd.1 cd.2 j l) =
      ∑ ab : Fin 3 × Fin 3, ∑ cd : Fin 3 × Fin 3, (blockB R ab.1 ab.2 * blockB R cd.1 cd.2) *
        (∑ j, ∑ l, ricciBasis ab.1 ab.2 j l * ricciBasis cd.1 cd.2 j l) := by
    calc _ = ∑ jl : Fin 4 × Fin 4, ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
              (blockB R p.1.1 p.1.2 * blockB R p.2.1 p.2.2) *
                (ricciBasis p.1.1 p.1.2 jl.1 jl.2 * ricciBasis p.2.1 p.2.2 jl.1 jl.2) := by
              simp only [Fintype.sum_prod_type]
      _ = ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3), ∑ jl : Fin 4 × Fin 4,
              (blockB R p.1.1 p.1.2 * blockB R p.2.1 p.2.2) *
                (ricciBasis p.1.1 p.1.2 jl.1 jl.2 * ricciBasis p.2.1 p.2.2 jl.1 jl.2) := Finset.sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type, Finset.mul_sum]
  rw [hcomm]; simp_rw [ricciBasis_inner]
  rw [← Fintype.sum_prod_type (f := fun ab : Fin 3 × Fin 3 => blockB R ab.1 ab.2 * blockB R ab.1 ab.2),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [Finset.sum_eq_single ab (fun cd _ hcd => by
    have : ¬ (ab.1 = cd.1 ∧ ab.2 = cd.2) := fun ⟨h1, h2⟩ => hcd (Prod.ext h1.symm h2.symm)
    simp [this]) (by simp)]
  simp; ring

theorem isEinstein_iff_blockB_eq_zero (R : AlgRiemann4D) : IsEinstein R ↔ blockB R = 0 := by
  rw [isEinstein_iff_ricci0NormSq_eq_zero, ricci0NormSq_eq_four_blockBNormSq]
  constructor
  · intro h; unfold blockBNormSq at h; exact (matNormSq_eq_zero_iff (blockB R)).mp (by linarith)
  · intro h; rw [blockBNormSq, (matNormSq_eq_zero_iff (blockB R)).mpr h, mul_zero]

theorem block_norm_decomp (W : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) (hW : Matrix.trace W = 0) :
    matNormSq (W + s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = matNormSq W + 3 * s ^ 2 := by
  have h := normSq_add_diag (fun a b => W a b) s hW
  simpa [matNormSq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h

/-- **Exact 4D Curvature Norm Decomposition:**
`|R|² = 4(|W⁺|² + |W⁻|²) + 2|Ric₀|² + R_sc² / 6`. -/
theorem riemannNormSq_eq_decomp (R : AlgRiemann4D) :
    riemannNormSq R =
      4 * (weylPlusNormSq R + weylMinusNormSq R) + 2 * ricci0NormSq R + (scalarCurv R) ^ 2 / 6 := by
  have h1 : riemannNormSq R = 4 * (matNormSq (blockA R) + matNormSq (blockC R) + 2 * blockBNormSq R) := by
    unfold riemannNormSq; simp_rw [sq, riemann_eq_mkBivectorTensor R, mkBivectorTensor_inner]
    congr 1
    simp only [Fintype.sum_sum_type, bivectorMatrix, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.transpose_apply, blockBNormSq, matNormSq, sq, Finset.sum_add_distrib]
    have hBT : ∑ a : Fin 3, ∑ b : Fin 3, blockB R b a * blockB R b a =
        ∑ a : Fin 3, ∑ b : Fin 3, blockB R a b * blockB R a b := Finset.sum_comm
    rw [hBT]; ring
  have hA : matNormSq (blockA R) = weylPlusNormSq R + 3 * (scalarBlock R) ^ 2 := by
    rw [blockA_eq_weylPlus_add, block_norm_decomp _ _ (weylPlus_trace R)]; rfl
  have hC : matNormSq (blockC R) = weylMinusNormSq R + 3 * (scalarBlock R) ^ 2 := by
    rw [blockC_eq_weylMinus_add, block_norm_decomp _ _ (weylMinus_trace R)]; rfl
  rw [h1, hA, hC, show blockBNormSq R = ricci0NormSq R / 4 by linarith [ricci0NormSq_eq_four_blockBNormSq R]]
  unfold scalarBlock; ring

/-! ## Section 3: Constructive Inverse `mkFromBlocks` (20D `5 ⊕ 5 ⊕ 9 ⊕ 1` Bijection) -/

private lemma eps4_swap12' (i j k l : Fin 4) : eps4 j i k l = -eps4 i j k l := by
  have h : ∀ i j k l : Fin 4, eps4Int j i k l = -eps4Int i j k l := by decide
  unfold eps4; rw [h i j k l, Int.cast_neg]

private lemma eps4_swap23' (i j k l : Fin 4) : eps4 i k j l = -eps4 i j k l := by
  have h : ∀ i j k l : Fin 4, eps4Int i k j l = -eps4Int i j k l := by decide
  unfold eps4; rw [h i j k l, Int.cast_neg]

private lemma eps4_swap34' (i j k l : Fin 4) : eps4 i j l k = -eps4 i j k l := by
  have h : ∀ i j k l : Fin 4, eps4Int i j l k = -eps4Int i j k l := by decide
  unfold eps4; rw [h i j k l, Int.cast_neg]

private lemma alt4_eq_eps4_mul (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h12 : ∀ i j k l, C j i k l = -C i j k l)
    (h23 : ∀ i j k l, C i k j l = -C i j k l)
    (h34 : ∀ i j k l, C i j l k = -C i j k l) (i j k l : Fin 4) :
    C i j k l = eps4 i j k l * C 0 1 2 3 := by
  have heq : ∀ i j k l, (i = j ∨ j = k ∨ k = l) → C i j k l = eps4 i j k l * C 0 1 2 3 := by
    rintro i j k l (rfl | rfl | rfl)
    · rw [show C i i k l = 0 by linarith [h12 i i k l],
          show eps4 i i k l = 0 by linarith [eps4_swap12' i i k l], zero_mul]
    · rw [show C i j j l = 0 by linarith [h23 i j j l],
          show eps4 i j j l = 0 by linarith [eps4_swap23' i j j l], zero_mul]
    · rw [show C i j k k = 0 by linarith [h34 i j k k],
          show eps4 i j k k = 0 by linarith [eps4_swap34' i j k k], zero_mul]
  have hsorted : ∀ i j k l : Fin 4, i < j → j < k → k < l → C i j k l = eps4 i j k l * C 0 1 2 3 := by
    intro i j k l hij hjk hkl
    obtain rfl : i = 0 := Fin.ext (by omega)
    obtain rfl : j = 1 := Fin.ext (by omega)
    obtain rfl : k = 2 := Fin.ext (by omega)
    obtain rfl : l = 3 := Fin.ext (by omega)
    have h1 : eps4 0 1 2 3 = 1 := by
      have h : eps4Int 0 1 2 3 = 1 := by decide
      unfold eps4; rw [h]; norm_num
    rw [h1, one_mul]
  have step3 : ∀ i j k l : Fin 4, j < k → k < l → C i j k l = eps4 i j k l * C 0 1 2 3 := by
    intro i j k l hjk hkl
    rcases lt_trichotomy i j with h | rfl | h
    · exact hsorted i j k l h hjk hkl
    · exact heq i i k l (Or.inl rfl)
    · rw [h12 j i k l, eps4_swap12' j i k l, neg_mul]; congr 1
      rcases lt_trichotomy i k with h2 | rfl | h2
      · exact hsorted j i k l h h2 hkl
      · exact heq j i i l (Or.inr (Or.inl rfl))
      · rw [h23 j k i l, eps4_swap23' j k i l, neg_mul]; congr 1
        rcases lt_trichotomy i l with h3 | rfl | h3
        · exact hsorted j k i l hjk h2 h3
        · exact heq j k i i (Or.inr (Or.inr rfl))
        · rw [h34 j k l i, eps4_swap34' j k l i, neg_mul]; congr 1
          exact hsorted j k l i hjk hkl h3
  have step2 : ∀ i j k l : Fin 4, k < l → C i j k l = eps4 i j k l * C 0 1 2 3 := by
    intro i j k l hkl
    rcases lt_trichotomy j k with h | rfl | h
    · exact step3 i j k l h hkl
    · exact heq i j j l (Or.inr (Or.inl rfl))
    · rw [h23 i k j l, eps4_swap23' i k j l, neg_mul]; congr 1
      rcases lt_trichotomy j l with h2 | rfl | h2
      · exact step3 i k j l h h2
      · exact heq i k j j (Or.inr (Or.inr rfl))
      · rw [h34 i k l j, eps4_swap34' i k l j, neg_mul]; congr 1
        exact step3 i k l j hkl h2
  rcases lt_trichotomy k l with h | rfl | h
  · exact step2 i j k l h
  · exact heq i j k k (Or.inr (Or.inr rfl))
  · rw [h34 i j l k, eps4_swap34' i j l k, neg_mul]; congr 1
    exact step2 i j l k h

/-- In 4D, a pairwise skew-symmetric, pair-symmetric tensor satisfies the first Bianchi identity
iff its `ε_{ijkl}` contraction vanishes. -/
theorem bianchi_of_eps4_contract_zero (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h12 : ∀ i j k l, T j i k l = -T i j k l)
    (h34 : ∀ i j k l, T i j l k = -T i j k l)
    (hpair : ∀ i j k l, T k l i j = T i j k l)
    (heps : ∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * T i j k l = 0) :
    ∀ i j k l : Fin 4, T i j k l + T i k l j + T i l j k = 0 := by
  let C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j k l => T i j k l + T i k l j + T i l j k
  have hc12 : ∀ i j k l, C j i k l = -C i j k l := fun i j k l => by
    dsimp only [C]
    have e1 : T j i k l = -T i j k l := h12 i j k l
    have e2 : T j k l i = -T i l j k := by rw [hpair l i j k, h12 i l j k]
    have e3 : T j l i k = -T i k l j := by rw [hpair i k j l, h34 i k l j]
    linarith
  have hc23 : ∀ i j k l, C i k j l = -C i j k l := fun i j k l => by
    dsimp only [C]; linarith [h34 i k l j, h34 i j k l, h34 i l j k]
  have hc34 : ∀ i j k l, C i j l k = -C i j k l := fun i j k l => by
    dsimp only [C]; linarith [h34 i j k l, h34 i l j k, h34 i k l j]
  have h0123 : C 0 1 2 3 = 0 := by
    have hsum : ∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * C i j k l = 24 * C 0 1 2 3 := by
      have hC : ∀ i j k l, eps4 i j k l * C i j k l = (eps4 i j k l) ^ 2 * C 0 1 2 3 :=
        fun i j k l => by rw [alt4_eq_eps4_mul C hc12 hc23 hc34 i j k l]; ring
      have hsq : ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (eps4 i j k l) ^ 2 = 24 := by
        have h : ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (eps4Int i j k l) ^ 2 = 24 := by decide
        have hR := congrArg (Int.cast (R := ℝ)) h
        simp only [Int.cast_sum, Int.cast_pow, Int.cast_ofNat] at hR; exact hR
      calc ∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * C i j k l
          = ∑ i, ∑ j, ∑ k, ∑ l, (eps4 i j k l) ^ 2 * C 0 1 2 3 := by simp_rw [hC]
        _ = (∑ i, ∑ j, ∑ k, ∑ l, (eps4 i j k l) ^ 2) * C 0 1 2 3 := by
              simp only [Finset.sum_mul]
        _ = 24 * C 0 1 2 3 := by rw [hsq]
    have hcyc := eps4_sum_cyc_eq T; linarith
  intro i j k l; change C i j k l = 0; rw [alt4_eq_eps4_mul C hc12 hc23 hc34, h0123, mul_zero]

/-- Constructive inverse: build an `AlgRiemann4D` from any irreducible `SO(4)` data
`(W⁺, W⁻, B, s)` with `W⁺, W⁻` symmetric traceless. -/
def mkFromBlocks (Wp Wm B : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ)
    (hWpS : Wp.IsSymm) (hWpT : Matrix.trace Wp = 0)
    (hWmS : Wm.IsSymm) (hWmT : Matrix.trace Wm = 0) : AlgRiemann4D :=
  let A : Matrix (Fin 3) (Fin 3) ℝ := Wp + s • 1
  let C : Matrix (Fin 3) (Fin 3) ℝ := Wm + s • 1
  let M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := Matrix.fromBlocks A B Bᵀ C
  have hMS : M.IsSymm := by
    have hAS : A.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hWpS.eq]
    have hCS : C.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hWmS.eq]
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_transpose, hAS.eq, hCS.eq]
  have h12 : ∀ i j k l, mkBivectorTensor M j i k l = -mkBivectorTensor M i j k l := fun i j k l => by
    unfold mkBivectorTensor; rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun p _ => by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun q _ => by
        rw [bivBasis_skew p i j]; ring
  have h34 : ∀ i j k l, mkBivectorTensor M i j l k = -mkBivectorTensor M i j k l := fun i j k l => by
    unfold mkBivectorTensor; rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun p _ => by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun q _ => by
        rw [bivBasis_skew q k l]; ring
  have hpair : ∀ i j k l, mkBivectorTensor M k l i j = mkBivectorTensor M i j k l := fun i j k l => by
    unfold mkBivectorTensor; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      have hqp : M q p = M p q := hMS.apply p q
      rw [hqp]; ring
  have heps : ∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * mkBivectorTensor M i j k l = 0 := by
    rw [eps4_contract_mkBivectorTensor, Fintype.sum_sum_type]
    simp only [bivSign, M, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, one_mul, neg_mul,
      Finset.sum_neg_distrib]
    change 4 * (Matrix.trace A + -Matrix.trace C) = 0
    have hA : Matrix.trace A = 3 * s := by
      simp [A, Matrix.trace_add, Matrix.trace_smul, hWpT, Matrix.trace_one]; ring
    have hC : Matrix.trace C = 3 * s := by
      simp [C, Matrix.trace_add, Matrix.trace_smul, hWmT, Matrix.trace_one]; ring
    rw [hA, hC]; ring
  { val := mkBivectorTensor M, skew12 := h12, skew34 := h34, pair_symm := hpair,
    bianchi := bianchi_of_eps4_contract_zero _ h12 h34 hpair heps }

/-- Exact recovery of `(W⁺, W⁻, B, s)` from `mkFromBlocks` (bijection with `5 ⊕ 5 ⊕ 9 ⊕ 1`). -/
theorem blocks_mkFromBlocks (Wp Wm B : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ)
    (hWpS : Wp.IsSymm) (hWpT : Matrix.trace Wp = 0)
    (hWmS : Wm.IsSymm) (hWmT : Matrix.trace Wm = 0) :
    let R := mkFromBlocks Wp Wm B s hWpS hWpT hWmS hWmT
    weylPlus R = Wp ∧ weylMinus R = Wm ∧ blockB R = B ∧ scalarCurv R = 12 * s := by
  intro R
  let M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
    Matrix.fromBlocks (Wp + s • 1) B Bᵀ (Wm + s • 1)
  have hbiv : bivectorMatrix R = M := by
    ext r t; rw [bivectorMatrix_eq_inner]
    have hpt : ∀ i j, bivBasis r i j * curvatureOp R (bivBasis t) i j =
        ∑ k, ∑ l, ∑ p, ∑ q, M p q *
          ((bivBasis r i j * bivBasis p i j) * (bivBasis q k l * bivBasis t k l)) := fun i j => by
      simp only [curvatureOp, R, mkFromBlocks, mkBivectorTensor, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hpt, sum4_sum2_comm]
    have hfac : ∀ p q, ∑ i, ∑ j, ∑ k, ∑ l, M p q *
        ((bivBasis r i j * bivBasis p i j) * (bivBasis q k l * bivBasis t k l)) =
        M p q * ((∑ i, ∑ j, bivBasis r i j * bivBasis p i j) *
          (∑ k, ∑ l, bivBasis q k l * bivBasis t k l)) := fun _ _ => by
      rw [sum2_mul_sum2, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hfac, bivBasis_orthonormal]
    rw [Finset.sum_eq_single r (fun p _ hp => by simp [Ne.symm hp]) (by simp),
        Finset.sum_eq_single t (fun q _ hq => by simp [hq]) (by simp)]; simp
  have hA : blockA R = Wp + s • 1 := by
    ext a b; simpa [bivectorMatrix, M] using congrFun (congrFun hbiv (Sum.inl a)) (Sum.inl b)
  have hC : blockC R = Wm + s • 1 := by
    ext a b; simpa [bivectorMatrix, M] using congrFun (congrFun hbiv (Sum.inr a)) (Sum.inr b)
  have hB : blockB R = B := by
    ext a b; simpa [bivectorMatrix, M] using congrFun (congrFun hbiv (Sum.inl a)) (Sum.inr b)
  have hsc : scalarCurv R = 12 * s := by
    have htr := trace_blockA_eq R
    rw [hA, Matrix.trace_add, Matrix.trace_smul, hWpT, Matrix.trace_one, Fintype.card_fin] at htr
    simp only [zero_add, smul_eq_mul, Nat.cast_ofNat] at htr; linarith
  exact ⟨by simp [weylPlus, hA, scalarBlock, hsc], by simp [weylMinus, hC, scalarBlock, hsc], hB, hsc⟩

/-- Left inverse: reconstructing from `(weylPlus R, weylMinus R, blockB R, scalarBlock R)` recovers `R`. -/
theorem mkFromBlocks_of_decomp (R : AlgRiemann4D) :
    mkFromBlocks (weylPlus R) (weylMinus R) (blockB R) (scalarBlock R)
      (weylPlus_isSymm R) (weylPlus_trace R) (weylMinus_isSymm R) (weylMinus_trace R) = R := by
  ext i j k l; rw [riemann_eq_mkBivectorTensor R i j k l]
  simp only [mkFromBlocks, ← blockA_eq_weylPlus_add, ← blockC_eq_weylMinus_add, bivectorMatrix]

end EverythingIsALie.Topology.Curvature4D
