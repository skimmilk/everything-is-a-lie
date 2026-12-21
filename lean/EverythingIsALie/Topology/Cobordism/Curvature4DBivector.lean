/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Gauge.Solitons.ThooftTensorsAndBogomolny
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# 4D Algebraic Curvature Tensors and Self-Dual / Anti-Self-Dual Bivector Representation

First-principles foundation for 4D algebraic curvature on Euclidean `ℝ⁴`:

1. `AlgRiemann4D`: algebraic Riemann curvature tensors `R_{ijkl}` satisfying pairwise
   skew-symmetry, pair symmetry, and the first Bianchi identity, with Ricci tensor `ricci`,
   scalar curvature `scalarCurv`, traceless Ricci `ricci0`, and `IsEinstein`.
2. Orthonormal self-dual / anti-self-dual basis `bivBasis` of `Λ²ℝ⁴ = Λ²_+ ⊕ Λ²_-` built from
   the 't Hooft tensors `thooftEta` and `thooftEtaBar`, with completeness, Hodge-star eigenbasis
   property `hodgeStar2_bivBasis`, and traceless-symmetric Ricci basis `ricciBasis`.
3. Curvature operator `curvatureOp : Λ²ℝ⁴ → Λ²ℝ⁴`, its symmetric `6 × 6` block matrix
   `bivectorMatrix = fromBlocks A B Bᵀ C` in `bivBasis`, and the reconstruction map
   `mkBivectorTensor` with exact inner-product and Levi-Civita contraction formulas.
-/

noncomputable section

namespace EverythingIsALie.Topology.Curvature4D

open EverythingIsALie.Gauge.BPSTInstanton4D Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Algebraic 4D Riemann Curvature Tensors and Basic Invariants -/

/-- An algebraic 4D Riemann curvature tensor on Euclidean `ℝ⁴`. -/
@[ext]
structure AlgRiemann4D where
  val : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
  skew12 : ∀ i j k l, val j i k l = -val i j k l
  skew34 : ∀ i j k l, val i j l k = -val i j k l
  pair_symm : ∀ i j k l, val k l i j = val i j k l
  bianchi : ∀ i j k l, val i j k l + val i k l j + val i l j k = 0

/-- Ricci tensor `Ric_{jl} = ∑_i R_{ijil}` (positive on round spheres). -/
def ricci (R : AlgRiemann4D) (j l : Fin 4) : ℝ := ∑ i : Fin 4, R.val i j i l

/-- Scalar curvature `R_sc = ∑_j Ric_{jj}`. -/
def scalarCurv (R : AlgRiemann4D) : ℝ := ∑ j : Fin 4, ricci R j j

/-- Traceless Ricci tensor `(Ric₀)_{jl} = Ric_{jl} - (R_sc / 4) δ_{jl}`. -/
def ricci0 (R : AlgRiemann4D) (j l : Fin 4) : ℝ :=
  ricci R j l - (scalarCurv R / 4) * (if j = l then 1 else 0)

/-- An algebraic 4D curvature tensor is Einstein iff its traceless Ricci tensor vanishes. -/
def IsEinstein (R : AlgRiemann4D) : Prop := ∀ j l : Fin 4, ricci0 R j l = 0

/-- Full Frobenius norm squared `|R|² = ∑_{i,j,k,l} R_{ijkl}²`. -/
def riemannNormSq (R : AlgRiemann4D) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (R.val i j k l) ^ 2

/-- Ricci Frobenius norm squared `|Ric|² = ∑_{j,l} Ric_{jl}²`. -/
def ricciNormSq (R : AlgRiemann4D) : ℝ := ∑ j : Fin 4, ∑ l : Fin 4, (ricci R j l) ^ 2

/-- Traceless Ricci Frobenius norm squared `|Ric₀|² = ∑_{j,l} (Ric₀)_{jl}²`. -/
def ricci0NormSq (R : AlgRiemann4D) : ℝ := ∑ j : Fin 4, ∑ l : Fin 4, (ricci0 R j l) ^ 2

theorem AlgRiemann4D.isSkew2Form_right (R : AlgRiemann4D) (i j : Fin 4) :
    IsSkew2Form (fun k l => R.val i j k l) := fun k l => R.skew34 i j k l

theorem AlgRiemann4D.isSkew2Form_left (R : AlgRiemann4D) (k l : Fin 4) :
    IsSkew2Form (fun i j => R.val i j k l) := fun i j => R.skew12 i j k l

theorem ricci_symm (R : AlgRiemann4D) (j l : Fin 4) : ricci R l j = ricci R j l :=
  Finset.sum_congr rfl fun i _ => R.pair_symm i j i l

theorem ricci0_trace (R : AlgRiemann4D) : ∑ j : Fin 4, ricci0 R j j = 0 := by
  simp only [ricci0, scalarCurv, ↓reduceIte, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem normSq_add_diag {n : ℕ} (M : Fin n → Fin n → ℝ) (s : ℝ)
    (hM : ∑ i : Fin n, M i i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, (M i j + s * (if i = j then 1 else 0)) ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) + (n : ℝ) * s ^ 2 := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, M i j * (s * (if i = j then (1 : ℝ) else 0)) = 0 := by
    have hr : ∀ i : Fin n, ∑ j : Fin n, M i j * (s * (if i = j then (1 : ℝ) else 0)) = s * M i i :=
      fun i => by rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]; simp; ring
    simp_rw [hr, ← Finset.mul_sum, hM, mul_zero]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (s * (if i = j then (1 : ℝ) else 0)) ^ 2 = (n : ℝ) * s ^ 2 := by
    have hr : ∀ i : Fin n, ∑ j : Fin n, (s * (if i = j then (1 : ℝ) else 0)) ^ 2 = s ^ 2 := fun i => by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]; simp
    simp_rw [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hexp :
      ∑ i : Fin n, ∑ j : Fin n, (M i j + s * (if i = j then 1 else 0)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          ((M i j) ^ 2 + 2 * (M i j * (s * (if i = j then (1 : ℝ) else 0))) +
            (s * (if i = j then (1 : ℝ) else 0)) ^ 2) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hexp]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2]; ring

theorem ricciNormSq_eq (R : AlgRiemann4D) :
    ricciNormSq R = ricci0NormSq R + (scalarCurv R) ^ 2 / 4 := by
  have h := normSq_add_diag (ricci0 R) (scalarCurv R / 4) (ricci0_trace R)
  have hEq : ∀ j l, ricci R j l = ricci0 R j l + (scalarCurv R / 4) * (if j = l then 1 else 0) :=
    fun j l => by simp [ricci0]
  unfold ricciNormSq ricci0NormSq; simp_rw [hEq]; rw [h]; norm_num; ring

theorem isEinstein_iff_ricci0NormSq_eq_zero (R : AlgRiemann4D) :
    IsEinstein R ↔ ricci0NormSq R = 0 := by
  constructor
  · intro h; simp [ricci0NormSq, show ∀ j l, ricci0 R j l = 0 from h]
  · intro h j l
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg _)).mp h j (Finset.mem_univ j)
    have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp hj l (Finset.mem_univ l)
    exact sq_eq_zero_iff.mp hl

/-! ## Section 2: Orthonormal Self-Dual / Anti-Self-Dual Bivector Basis -/

/-- Frobenius-orthonormal basis of `Λ²ℝ⁴ = Λ²_+ ⊕ Λ²_-`: `u^+_a = (1/2) η^a`, `u^-_a = (1/2) η̄^a`. -/
def bivBasis (idx : Fin 3 ⊕ Fin 3) (i j : Fin 4) : ℝ :=
  match idx with
  | Sum.inl a => (1 / 2 : ℝ) * thooftEta a i j
  | Sum.inr a => (1 / 2 : ℝ) * thooftEtaBar a i j

/-- Hodge-star eigenvalue `+1` on `Λ²_+` and `-1` on `Λ²_-`. -/
def bivSign (idx : Fin 3 ⊕ Fin 3) : ℝ :=
  match idx with | Sum.inl _ => 1 | Sum.inr _ => -1

/-- Basis `E_{ab}(j, l) = ∑_i η^a_{ij} η̄^b_{il}` of 9-dimensional traceless symmetric `4 × 4`
tensors, realizing `Λ²_+ ⊗ Λ²_- ≅ Sym²₀(ℝ⁴)`. -/
def ricciBasis (a b : Fin 3) (j l : Fin 4) : ℝ :=
  ∑ i : Fin 4, thooftEta a i j * thooftEtaBar b i l

theorem thooftTensor_completeness (sd : Bool) (i j p q : Fin 4) :
    ∑ a : Fin 3, thooftTensor sd a i j * thooftTensor sd a p q =
      (if i = p ∧ j = q then (1 : ℝ) else 0) - (if i = q ∧ j = p then (1 : ℝ) else 0) +
        (if sd then (1 : ℝ) else -1) * eps4 i j p q := by
  have h : ∀ sd : Bool, ∀ i j p q : Fin 4,
      ∑ a : Fin 3, thooftInt sd a i j * thooftInt sd a p q =
        (if i = p ∧ j = q then (1 : ℤ) else 0) - (if i = q ∧ j = p then (1 : ℤ) else 0) +
          (if sd then (1 : ℤ) else -1) * eps4Int i j p q := by decide
  simpa [thooftTensor, eps4] using congrArg (Int.cast (R := ℝ)) (h sd i j p q)

theorem thooftTensor_inner (sd : Bool) (a b : Fin 3) :
    ∑ i : Fin 4, ∑ j : Fin 4, thooftTensor sd a i j * thooftTensor sd b i j =
      if a = b then (4 : ℝ) else 0 := by
  have h : ∀ sd : Bool, ∀ a b : Fin 3,
      ∑ i : Fin 4, ∑ j : Fin 4, thooftInt sd a i j * thooftInt sd b i j =
        if a = b then (4 : ℤ) else 0 := by decide
  simpa [thooftTensor] using congrArg (Int.cast (R := ℝ)) (h sd a b)

theorem thooftTensor_symm_contract (sd : Bool) (a b : Fin 3) (j l : Fin 4) :
    ∑ i : Fin 4, (thooftTensor sd a i j * thooftTensor sd b i l +
        thooftTensor sd b i j * thooftTensor sd a i l) =
      (if a = b then (2 : ℝ) else 0) * (if j = l then 1 else 0) := by
  have h : ∀ sd : Bool, ∀ a b : Fin 3, ∀ j l : Fin 4,
      ∑ i : Fin 4, (thooftInt sd a i j * thooftInt sd b i l +
          thooftInt sd b i j * thooftInt sd a i l) =
        (if a = b then (2 : ℤ) else 0) * (if j = l then 1 else 0) := by decide
  simpa [thooftTensor] using congrArg (Int.cast (R := ℝ)) (h sd a b j l)

theorem ricciBasis_symm (a b : Fin 3) (j l : Fin 4) :
    ricciBasis a b l j = ricciBasis a b j l := by
  have h : ∀ a b : Fin 3, ∀ j l : Fin 4,
      ∑ i : Fin 4, thooftInt true a i l * thooftInt false b i j =
        ∑ i : Fin 4, thooftInt true a i j * thooftInt false b i l := by decide
  simpa [ricciBasis, thooftEta, thooftEtaBar, thooftTensor] using
    congrArg (Int.cast (R := ℝ)) (h a b j l)

theorem ricciBasis_trace (a b : Fin 3) : ∑ j : Fin 4, ricciBasis a b j j = 0 := by
  have h : ∀ a b : Fin 3,
      ∑ j : Fin 4, ∑ i : Fin 4, thooftInt true a i j * thooftInt false b i j = 0 := by decide
  simpa [ricciBasis, thooftEta, thooftEtaBar, thooftTensor] using
    congrArg (Int.cast (R := ℝ)) (h a b)

theorem ricciBasis_inner (a b c d : Fin 3) :
    ∑ j : Fin 4, ∑ l : Fin 4, ricciBasis a b j l * ricciBasis c d j l =
      if a = c ∧ b = d then (4 : ℝ) else 0 := by
  have h : ∀ a b c d : Fin 3,
      ∑ j : Fin 4, ∑ l : Fin 4,
        (∑ i : Fin 4, thooftInt true a i j * thooftInt false b i l) *
        (∑ p : Fin 4, thooftInt true c p j * thooftInt false d p l) =
      if a = c ∧ b = d then (4 : ℤ) else 0 := by decide
  simpa [ricciBasis, thooftEta, thooftEtaBar, thooftTensor] using
    congrArg (Int.cast (R := ℝ)) (h a b c d)

theorem bivBasis_skew (p : Fin 3 ⊕ Fin 3) : IsSkew2Form (bivBasis p) := by
  intro i j
  cases p with
  | inl a => dsimp only [bivBasis]; rw [thooftEta_skew a i j]; ring
  | inr a => dsimp only [bivBasis]; rw [thooftEtaBar_skew a i j]; ring

theorem hodgeStar2_bivBasis (p : Fin 3 ⊕ Fin 3) :
    hodgeStar2 (bivBasis p) = fun i j => bivSign p * bivBasis p i j := by
  cases p with
  | inl a =>
    change hodgeStar2 (fun i j => (1 / 2 : ℝ) * thooftEta a i j) = _
    rw [hodgeStar2_smul, hodgeStar2_thooftEta]; funext i j; simp [bivBasis, bivSign]
  | inr a =>
    change hodgeStar2 (fun i j => (1 / 2 : ℝ) * thooftEtaBar a i j) = _
    rw [hodgeStar2_smul, hodgeStar2_thooftEtaBar]; funext i j; simp [bivBasis, bivSign]

theorem eps4_contract_bivBasis (p : Fin 3 ⊕ Fin 3) (i j : Fin 4) :
    ∑ k : Fin 4, ∑ l : Fin 4, eps4 i j k l * bivBasis p k l = 2 * bivSign p * bivBasis p i j := by
  have h := congrFun (congrFun (hodgeStar2_bivBasis p) i) j
  unfold hodgeStar2 at h; linarith

theorem bivBasis_orthonormal (p q : Fin 3 ⊕ Fin 3) :
    ∑ i : Fin 4, ∑ j : Fin 4, bivBasis p i j * bivBasis q i j = if p = q then 1 else 0 := by
  have hmul : ∀ F G : Fin 4 → Fin 4 → ℝ,
      ∑ i : Fin 4, ∑ j : Fin 4, ((1 / 2 : ℝ) * F i j) * ((1 / 2 : ℝ) * G i j) =
        (1 / 4 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, F i j * G i j := fun F G => by
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  cases p with
  | inl a =>
    cases q with
    | inl b =>
      dsimp only [bivBasis]; rw [hmul]
      change (1 / 4 : ℝ) * ∑ i, ∑ j, thooftTensor true a i j * thooftTensor true b i j = _
      rw [thooftTensor_inner]; split_ifs <;> simp_all
    | inr b =>
      dsimp only [bivBasis]; rw [hmul, thooftEta_thooftEtaBar_orthogonal, mul_zero]; simp
  | inr a =>
    cases q with
    | inl b =>
      dsimp only [bivBasis]; rw [hmul]
      have h0 : ∑ i, ∑ j, thooftEtaBar a i j * thooftEta b i j = 0 := by
        simpa [mul_comm] using thooftEta_thooftEtaBar_orthogonal b a
      rw [h0, mul_zero]; simp
    | inr b =>
      dsimp only [bivBasis]; rw [hmul]
      change (1 / 4 : ℝ) * ∑ i, ∑ j, thooftTensor false a i j * thooftTensor false b i j = _
      rw [thooftTensor_inner]; split_ifs <;> simp_all

theorem bivBasis_completeness (i j p q : Fin 4) :
    ∑ r : Fin 3 ⊕ Fin 3, bivBasis r i j * bivBasis r p q =
      (1 / 2 : ℝ) * ((if i = p ∧ j = q then (1 : ℝ) else 0) -
        (if i = q ∧ j = p then (1 : ℝ) else 0)) := by
  rw [Fintype.sum_sum_type]
  have hA : ∑ a : Fin 3, bivBasis (Sum.inl a) i j * bivBasis (Sum.inl a) p q =
      (1 / 4 : ℝ) * ∑ a : Fin 3, thooftTensor true a i j * thooftTensor true a p q := by
    simp only [bivBasis, thooftEta, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hB : ∑ a : Fin 3, bivBasis (Sum.inr a) i j * bivBasis (Sum.inr a) p q =
      (1 / 4 : ℝ) * ∑ a : Fin 3, thooftTensor false a i j * thooftTensor false a p q := by
    simp only [bivBasis, thooftEtaBar, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hA, hB, thooftTensor_completeness true, thooftTensor_completeness false]
  simp only [↓reduceIte, Bool.false_eq_true]; ring

/-- Expanding any skew 2-form `F` in the orthonormal basis `bivBasis` of `Λ²_+ ⊕ Λ²_-`. -/
theorem skew2Form_expand {F : Fin 4 → Fin 4 → ℝ} (hF : IsSkew2Form F) (i j : Fin 4) :
    F i j = ∑ r : Fin 3 ⊕ Fin 3, (∑ u : Fin 4, ∑ v : Fin 4, bivBasis r u v * F u v) * bivBasis r i j := by
  have hcomm :
      ∑ r : Fin 3 ⊕ Fin 3, (∑ u, ∑ v, bivBasis r u v * F u v) * bivBasis r i j =
      ∑ u, ∑ v, (∑ r : Fin 3 ⊕ Fin 3, bivBasis r i j * bivBasis r u v) * F u v := by
    calc _ = ∑ r : Fin 3 ⊕ Fin 3, ∑ uv : Fin 4 × Fin 4,
              (bivBasis r i j * bivBasis r uv.1 uv.2) * F uv.1 uv.2 :=
            Finset.sum_congr rfl fun r _ => by
              simp only [Fintype.sum_prod_type, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ uv : Fin 4 × Fin 4, ∑ r : Fin 3 ⊕ Fin 3,
              (bivBasis r i j * bivBasis r uv.1 uv.2) * F uv.1 uv.2 := Finset.sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type, Finset.sum_mul]
  rw [hcomm]; simp_rw [bivBasis_completeness]
  have h1 : ∑ u, ∑ v, (if i = u ∧ j = v then (1 : ℝ) else 0) * F u v = F i j := by
    rw [Finset.sum_eq_single i (fun u _ hu => by simp [Ne.symm hu]) (by simp),
        Finset.sum_eq_single j (fun v _ hv => by simp [Ne.symm hv]) (by simp)]; simp
  have h2 : ∑ u, ∑ v, (if i = v ∧ j = u then (1 : ℝ) else 0) * F u v = F j i := by
    rw [Finset.sum_eq_single j (fun u _ hu => by simp [Ne.symm hu]) (by simp),
        Finset.sum_eq_single i (fun v _ hv => by simp [Ne.symm hv]) (by simp)]; simp
  have hsplit : ∑ u, ∑ v, (1 / 2 : ℝ) * ((if i = u ∧ j = v then (1 : ℝ) else 0) -
      (if i = v ∧ j = u then (1 : ℝ) else 0)) * F u v = (1 / 2 : ℝ) * (F i j - F j i) := by
    calc _ = (1 / 2 : ℝ) * ((∑ u, ∑ v, (if i = u ∧ j = v then (1 : ℝ) else 0) * F u v) -
              (∑ u, ∑ v, (if i = v ∧ j = u then (1 : ℝ) else 0) * F u v)) := by
            simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = (1 / 2 : ℝ) * (F i j - F j i) := by rw [h1, h2]
  rw [hsplit, hF i j]; ring

/-! ## Section 3: Curvature Operator `Λ²ℝ⁴ → Λ²ℝ⁴` and `6 × 6` Block Matrix -/

/-- Curvature operator `ℛ : Λ²ℝ⁴ → Λ²ℝ⁴`: `(ℛ F)_{ij} = (1 / 2) ∑_{k,l} R_{ijkl} F_{kl}`,
normalized so `ℛ = id` on the unit 4-sphere. -/
def curvatureOp (R : AlgRiemann4D) (F : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin 4, ∑ l : Fin 4, R.val i j k l * F k l

/-- Self-dual `3 × 3` block `A : Λ²_+ → Λ²_+`. -/
def blockA (R : AlgRiemann4D) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b =>
    (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l, thooftEta a i j * R.val i j k l * thooftEta b k l

/-- Anti-self-dual `3 × 3` block `C : Λ²_- → Λ²_-`. -/
def blockC (R : AlgRiemann4D) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b =>
    (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l, thooftEtaBar a i j * R.val i j k l * thooftEtaBar b k l

/-- Mixed `3 × 3` traceless-Ricci block `B : Λ²_- → Λ²_+`. -/
def blockB (R : AlgRiemann4D) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b =>
    (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l, thooftEta a i j * R.val i j k l * thooftEtaBar b k l

/-- The `6 × 6` bivector matrix representation of `ℛ` in `bivBasis`. -/
def bivectorMatrix (R : AlgRiemann4D) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (blockA R) (blockB R) (blockB R)ᵀ (blockC R)

/-- Build a 4-tensor on `ℝ⁴` from any `6 × 6` bivector matrix `M` in `bivBasis`. -/
def mkBivectorTensor (M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) (i j k l : Fin 4) : ℝ :=
  2 * ∑ p : Fin 3 ⊕ Fin 3, ∑ q : Fin 3 ⊕ Fin 3, M p q * bivBasis p i j * bivBasis q k l

theorem sum2_mul_sum2 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → ℝ) (g : γ → δ → ℝ) :
    (∑ a, ∑ b, f a b) * (∑ c, ∑ d, g c d) = ∑ a, ∑ b, ∑ c, ∑ d, f a b * g c d := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _

theorem sum4_sum2_comm {α β : Type*} [Fintype α] [Fintype β]
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → α → β → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, f i j k l a b =
      ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, f i j k l a b := by
  calc _ = ∑ x : (Fin 4 × Fin 4) × (Fin 4 × Fin 4), ∑ y : α × β,
            f x.1.1 x.1.2 x.2.1 x.2.2 y.1 y.2 := by simp only [Fintype.sum_prod_type]
    _ = ∑ y : α × β, ∑ x : (Fin 4 × Fin 4) × (Fin 4 × Fin 4),
            f x.1.1 x.1.2 x.2.1 x.2.2 y.1 y.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

private lemma block_symm_aux (R : AlgRiemann4D) (F G : Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, F i j * R.val i j k l * G k l =
      ∑ i, ∑ j, ∑ k, ∑ l, G i j * R.val i j k l * F k l := by
  calc _ = ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, F p.1 p.2 * R.val p.1 p.2 q.1 q.2 * G q.1 q.2 := by
            simp only [Fintype.sum_prod_type]
    _ = ∑ q : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4, F p.1 p.2 * R.val p.1 p.2 q.1 q.2 * G q.1 q.2 :=
            Finset.sum_comm
    _ = _ := by
            simp only [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [R.pair_symm]; ring

theorem blockA_isSymm (R : AlgRiemann4D) : (blockA R).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, blockA, Matrix.of_apply]
  congr 1; exact block_symm_aux R (thooftEta b) (thooftEta a)

theorem blockC_isSymm (R : AlgRiemann4D) : (blockC R).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, blockC, Matrix.of_apply]
  congr 1; exact block_symm_aux R (thooftEtaBar b) (thooftEtaBar a)

theorem bivectorMatrix_isSymm (R : AlgRiemann4D) : (bivectorMatrix R).IsSymm := by
  rw [Matrix.IsSymm, bivectorMatrix, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
    (blockA_isSymm R).eq, (blockC_isSymm R).eq]

theorem bivectorMatrix_eq_inner (R : AlgRiemann4D) (p q : Fin 3 ⊕ Fin 3) :
    bivectorMatrix R p q = ∑ i, ∑ j, bivBasis p i j * curvatureOp R (bivBasis q) i j := by
  have hrhs : ∀ F G : Fin 4 → Fin 4 → ℝ,
      ∑ i, ∑ j, ((1 / 2 : ℝ) * F i j) * curvatureOp R (fun k l => (1 / 2 : ℝ) * G k l) i j =
        (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l, F i j * R.val i j k l * G k l := fun F G => by
    simp only [curvatureOp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  cases p with
  | inl a =>
    cases q with
    | inl b => exact (hrhs (thooftEta a) (thooftEta b)).symm
    | inr b => exact (hrhs (thooftEta a) (thooftEtaBar b)).symm
  | inr a =>
    cases q with
    | inl b =>
      change (1 / 8 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l, thooftEta b i j * R.val i j k l * thooftEtaBar a k l = _
      rw [block_symm_aux R (thooftEta b) (thooftEtaBar a)]
      exact (hrhs (thooftEtaBar a) (thooftEta b)).symm
    | inr b => exact (hrhs (thooftEtaBar a) (thooftEtaBar b)).symm

theorem curvatureOp_on_bivBasis (R : AlgRiemann4D) (q : Fin 3 ⊕ Fin 3) (i j : Fin 4) :
    curvatureOp R (bivBasis q) i j = ∑ p : Fin 3 ⊕ Fin 3, bivectorMatrix R p q * bivBasis p i j := by
  have hskew : IsSkew2Form (curvatureOp R (bivBasis q)) := fun u v => by
    simp only [curvatureOp, R.skew12 u v, neg_mul, Finset.sum_neg_distrib, mul_neg]
  rw [skew2Form_expand hskew i j]
  exact Finset.sum_congr rfl fun p _ => by rw [bivectorMatrix_eq_inner R p q]

/-- Exact reconstruction of `R` from its `6 × 6` bivector matrix in `bivBasis`. -/
theorem riemann_eq_mkBivectorTensor (R : AlgRiemann4D) (i j k l : Fin 4) :
    R.val i j k l = mkBivectorTensor (bivectorMatrix R) i j k l := by
  have h1 := skew2Form_expand (R.isSkew2Form_right i j) k l
  have h2 : ∀ q : Fin 3 ⊕ Fin 3, ∑ u, ∑ v, bivBasis q u v * R.val i j u v =
      2 * curvatureOp R (bivBasis q) i j := fun q => by
    simp only [curvatureOp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1]; simp_rw [h2, curvatureOp_on_bivBasis, mkBivectorTensor, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Exact reconstruction of `R` in terms of `(blockA, blockC, blockB)` and 't Hooft tensors. -/
theorem riemann_reconstruct (R : AlgRiemann4D) (i j k l : Fin 4) :
    R.val i j k l =
      (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
        (blockA R a b * thooftEta a i j * thooftEta b k l +
         blockC R a b * thooftEtaBar a i j * thooftEtaBar b k l +
         blockB R a b * (thooftEta a i j * thooftEtaBar b k l +
           thooftEtaBar b i j * thooftEta a k l)) := by
  rw [riemann_eq_mkBivectorTensor R i j k l, mkBivectorTensor]
  simp only [Fintype.sum_sum_type, bivectorMatrix, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.transpose_apply, bivBasis, Finset.sum_add_distrib]
  have hcomm :
      ∑ a : Fin 3, ∑ b : Fin 3, blockB R b a * ((1 / 2 : ℝ) * thooftEtaBar a i j) * ((1 / 2 : ℝ) * thooftEta b k l) =
      ∑ a : Fin 3, ∑ b : Fin 3, blockB R a b * ((1 / 2 : ℝ) * thooftEtaBar b i j) * ((1 / 2 : ℝ) * thooftEta a k l) :=
    Finset.sum_comm
  rw [hcomm]
  have hmul : ∀ (c : ℝ) (f g : Fin 3 → Fin 3 → ℝ),
      c * (∑ a, ∑ b, f a b + ∑ a, ∑ b, g a b) =
        ∑ a, ∑ b, (c * f a b + c * g a b) := fun c f g => by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Inner product of two `mkBivectorTensor`s is `4` times the Frobenius inner product of their `6 × 6`
matrices. -/
theorem mkBivectorTensor_inner (M N : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, mkBivectorTensor M i j k l * mkBivectorTensor N i j k l =
      4 * ∑ p : Fin 3 ⊕ Fin 3, ∑ q : Fin 3 ⊕ Fin 3, M p q * N p q := by
  have hpt : ∀ i j k l : Fin 4, mkBivectorTensor M i j k l * mkBivectorTensor N i j k l =
      4 * ∑ pq : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3), ∑ rs : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3),
        M pq.1 pq.2 * N rs.1 rs.2 *
          ((bivBasis pq.1 i j * bivBasis rs.1 i j) * (bivBasis pq.2 k l * bivBasis rs.2 k l)) := by
    intro i j k l; unfold mkBivectorTensor
    calc (2 * ∑ p, ∑ q, M p q * bivBasis p i j * bivBasis q k l) *
         (2 * ∑ r, ∑ s, N r s * bivBasis r i j * bivBasis s k l)
        = 4 * ((∑ p, ∑ q, M p q * bivBasis p i j * bivBasis q k l) *
               (∑ r, ∑ s, N r s * bivBasis r i j * bivBasis s k l)) := by ring
      _ = 4 * ∑ p, ∑ q, ∑ r, ∑ s, (M p q * bivBasis p i j * bivBasis q k l) *
            (N r s * bivBasis r i j * bivBasis s k l) := by rw [sum2_mul_sum2]
      _ = _ := by
            congr 1; simp only [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hpt, ← Finset.mul_sum, sum4_sum2_comm]; congr 1
  have hfac : ∀ pq rs : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3),
      ∑ i, ∑ j, ∑ k, ∑ l, M pq.1 pq.2 * N rs.1 rs.2 *
        ((bivBasis pq.1 i j * bivBasis rs.1 i j) * (bivBasis pq.2 k l * bivBasis rs.2 k l)) =
      M pq.1 pq.2 * N rs.1 rs.2 *
        ((∑ i, ∑ j, bivBasis pq.1 i j * bivBasis rs.1 i j) *
         (∑ k, ∑ l, bivBasis pq.2 k l * bivBasis rs.2 k l)) := fun _ _ => by
    rw [sum2_mul_sum2, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  simp_rw [hfac, bivBasis_orthonormal, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single p (fun r _ hr => by simp [Ne.symm hr]) (by simp),
      Finset.sum_eq_single q (fun s _ hs => by simp [Ne.symm hs]) (by simp)]
  simp

theorem eps4_contract_mkBivectorTensor (M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, eps4 i j k l * mkBivectorTensor M i j k l =
      4 * ∑ p : Fin 3 ⊕ Fin 3, bivSign p * M p p := by
  have hpt : ∀ i j k l, eps4 i j k l * mkBivectorTensor M i j k l =
      2 * ∑ p : Fin 3 ⊕ Fin 3, ∑ q : Fin 3 ⊕ Fin 3,
        M p q * (bivBasis p i j * (eps4 i j k l * bivBasis q k l)) := fun i j k l => by
    simp only [mkBivectorTensor, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hpt, ← Finset.mul_sum, sum4_sum2_comm]
  have hfac : ∀ p q : Fin 3 ⊕ Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, M p q * (bivBasis p i j * (eps4 i j k l * bivBasis q k l)) =
      2 * bivSign q * M p q * (if p = q then 1 else 0) := fun p q => by
    rw [← bivBasis_orthonormal p q]
    have h1 : ∀ i j, ∑ k, ∑ l, M p q * (bivBasis p i j * (eps4 i j k l * bivBasis q k l)) =
        2 * bivSign q * M p q * (bivBasis p i j * bivBasis q i j) := fun i j => by
      have hc := eps4_contract_bivBasis q i j
      calc _ = M p q * (bivBasis p i j * ∑ k, ∑ l, eps4 i j k l * bivBasis q k l) := by
                simp only [Finset.mul_sum]
        _ = _ := by rw [hc]; ring
    simp_rw [h1, ← Finset.mul_sum]
  simp_rw [hfac, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p (fun q _ hq => by simp [Ne.symm hq]) (by simp)]; simp; ring

end EverythingIsALie.Topology.Curvature4D
