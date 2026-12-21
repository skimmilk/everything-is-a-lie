/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Gauge.Solitons.ChernSimonsWindingBase

/-!
# Exact 3D `SU(2)` Chern–Simons Gauge Variation and Polyakov–Wiegmann Identity

First-principles pointwise gauge-transformation identities for the 3D `SU(2)`
Chern–Simons 3-form on Euclidean three-space `Fin 3 → ℝ`:

1. Definition of the 3D Chern–Simons 3-form density
   `csDensity A x = ∑ ε_{ijk} Tr(A_i ∂_j A_k + (2/3) A_i A_j A_k)` matching `F = dA + A ∧ A`,
   the gauge transformation `gaugeTransform g A i x = gᴴ A_i g + gᴴ ∂_i g`, and the
   boundary current `csBoundaryCurrent g A i x = ∑ ε_{ijk} Tr((∂_j g) gᴴ A_k)`.
2. Exact pointwise Chern–Simons large gauge transformation identity `csDensity_gaugeTransform`:
   `CS(A^g) - CS(A) = -(1/3) ∑ ε_{ijk} Tr((gᴴ ∂_i g)(gᴴ ∂_j g)(gᴴ ∂_k g)) - ∑_i ∂_i K_i(g, A)`.
3. Pure-gauge specialization `csDensity_pureGauge` and real-part bridge
   `-(Re CS(gᴴ dg)) = 8 π² wzDensity g`.
4. Exact Polyakov–Wiegmann / product additivity identity `wzDensity_mul` expressing
   `wzDensity (g * h)` as `wzDensity g + wzDensity h` plus an explicit total divergence.
-/

noncomputable section

namespace EverythingIsALie.Gauge.ChernSimonsGaugeVariation

open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.Elementwise
open Matrix EverythingIsALie.Gauge.ChernSimonsWindingBase

/-- 3D Chern–Simons 3-form density `∑ ε_{ijk} Tr(A_i ∂_j A_k + (2/3) A_i A_j A_k)`
corresponding to curvature `F = dA + A ∧ A`. -/
def csDensity (A : Fin 3 → (Fin 3 → ℝ) → Mat2C) (x : Fin 3 → ℝ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    (eps3 i j k : ℂ) *
      (A i x * partialDeriv (A k) j x + (2 / 3 : ℂ) • (A i x * A j x * A k x)).trace

/-- Gauge-transformed `su(2)` connection `A^g_i = gᴴ A_i g + gᴴ ∂_i g`. -/
def gaugeTransform (g : (Fin 3 → ℝ) → Mat2C) (A : Fin 3 → (Fin 3 → ℝ) → Mat2C)
    (i : Fin 3) (x : Fin 3 → ℝ) : Mat2C :=
  (g x)ᴴ * A i x * g x + (g x)ᴴ * partialDeriv g i x

/-- Boundary current `K_i = ∑_{j,k} ε_{ijk} Tr((∂_j g) gᴴ A_k)` whose divergence accounts
for the boundary term in the Chern–Simons gauge variation. -/
def csBoundaryCurrent (g : (Fin 3 → ℝ) → Mat2C) (A : Fin 3 → (Fin 3 → ℝ) → Mat2C)
    (i : Fin 3) (x : Fin 3 → ℝ) : ℂ :=
  ∑ j : Fin 3, ∑ k : Fin 3,
    (eps3 i j k : ℂ) * (partialDeriv g j x * (g x)ᴴ * A k x).trace

private lemma sum_eps3_symm23 {F : Fin 3 → Fin 3 → Fin 3 → ℂ}
    (hF : ∀ i j k, F i k j = F i j k) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * F i j k = 0 := by
  have hneg :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * F i j k =
        -(∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * F i j k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [eps3_swap23, Complex.ofReal_neg, neg_mul, hF]
  have h2 : (2 : ℂ) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * F i j k) = 0 := by
    calc (2 : ℂ) * _ = _ + _ := by ring
      _ = 0 := by nth_rw 2 [hneg]; exact add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma sum_eps3_symm12 {F : Fin 3 → Fin 3 → Fin 3 → ℂ}
    (hF : ∀ i j k, F j i k = F i j k) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * F i j k = 0 := by
  have hneg :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * F i j k =
        -(∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * F i j k) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [eps3_swap12, Complex.ofReal_neg, neg_mul, hF]
  have h2 : (2 : ℂ) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * F i j k) = 0 := by
    calc (2 : ℂ) * _ = _ + _ := by ring
      _ = 0 := by nth_rw 2 [hneg]; exact add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma sum_eps3_trace_cyclic (X Y Z : Fin 3 → Mat2C) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (X i * Y j * Z k).trace =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (Y i * Z j * X k).trace := by
  calc _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 j k i : ℂ) * (Y j * Z k * X i).trace := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          rw [← eps3_cycle i j k, Matrix.mul_assoc (X i), Matrix.trace_mul_comm]
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

private lemma sum_eps3_trace_swap23 (X Y Z : Fin 3 → Mat2C) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (X i * Z k * Y j).trace =
      -(∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (X i * Z j * Y k).trace) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [eps3_swap23, Complex.ofReal_neg, neg_mul]

private lemma sum_eps3_trace_swap12 (X Y Z : Fin 3 → Mat2C) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (X j * Y i * Z k).trace =
      -(∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (X i * Y j * Z k).trace) := by
  rw [← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [eps3_swap12, Complex.ofReal_neg, neg_mul]

/-- Exact pointwise 3D Chern–Simons gauge-variation identity:
`CS(A^g) - CS(A) = -(1/3) ∑ ε_{ijk} Tr((gᴴ ∂_i g)(gᴴ ∂_j g)(gᴴ ∂_k g)) - ∑_i ∂_i K_i(g, A)`. -/
theorem csDensity_gaugeTransform
    {g : (Fin 3 → ℝ) → Mat2C} {A : Fin 3 → (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (hg_unit : ∀ y, (g y)ᴴ * g y = 1)
    (hg_diff : DifferentiableAt ℝ g x)
    (hg_d2 : ∀ k : Fin 3, DifferentiableAt ℝ (partialDeriv g k) x)
    (hg_symm : ∀ j k : Fin 3,
      partialDeriv (partialDeriv g k) j x = partialDeriv (partialDeriv g j) k x)
    (hA_diff : ∀ k : Fin 3, DifferentiableAt ℝ (A k) x) :
    csDensity (gaugeTransform g A) x - csDensity A x =
      -(1 / 3 : ℂ) * wzTraceSum g x -
        ∑ i : Fin 3, partialDeriv (csBoundaryCurrent g A i) i x := by
  have hg_adj := differentiableAt_mat_conjTranspose hg_diff
  have hgL : (g x)ᴴ * g x = 1 := hg_unit x
  have hgR : g x * (g x)ᴴ = 1 := mul_eq_one_comm.mp hgL
  let B : Fin 3 → Mat2C := fun i => (g x)ᴴ * A i x * g x
  let L : Fin 3 → Mat2C := fun i => mcForm g i x
  let R : Fin 3 → Mat2C := fun i => partialDeriv g i x * (g x)ᴴ
  have hdConj : ∀ j, partialDeriv (fun y => (g y)ᴴ) j x = -L j * (g x)ᴴ := fun j => by
    simpa [L, mcForm, Matrix.neg_mul] using partialDeriv_unitary_conjTranspose hg_unit hg_diff j
  have hdA' : ∀ j k,
      partialDeriv (gaugeTransform g A k) j x =
        -L j * B k + (g x)ᴴ * partialDeriv (A k) j x * g x + B k * L j -
          L j * L k + (g x)ᴴ * partialDeriv (partialDeriv g k) j x := by
    intro j k
    have hB_diff := differentiableAt_mat_mul (differentiableAt_mat_mul hg_adj (hA_diff k)) hg_diff
    have hL_diff := differentiableAt_mat_mul hg_adj (hg_d2 k)
    change partialDeriv (fun y => (g y)ᴴ * A k y * g y + (g y)ᴴ * partialDeriv g k y) j x = _
    rw [partialDeriv_add hB_diff hL_diff j,
      partialDeriv_mat_mul (differentiableAt_mat_mul hg_adj (hA_diff k)) hg_diff j,
      partialDeriv_mat_mul hg_adj (hA_diff k) j,
      partialDeriv_mat_mul hg_adj (hg_d2 k) j, hdConj j]
    have hterm1 : (g x)ᴴ * A k x * partialDeriv g j x = B k * L j := by
      simp only [B, L, mcForm, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (g x), hgR, Matrix.one_mul]
    simp only [B, L, mcForm, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg] at hterm1 ⊢
    rw [hterm1]; abel
  have hdiv :
      ∑ i : Fin 3, partialDeriv (csBoundaryCurrent g A i) i x =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (L i * L j * B k).trace -
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          (eps3 i j k : ℂ) * (R i * partialDeriv (A k) j x).trace := by
    have hK : ∀ i,
        partialDeriv (csBoundaryCurrent g A i) i x =
          ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) *
            ((partialDeriv (partialDeriv g j) i x * (g x)ᴴ * A k x).trace -
             (R j * R i * A k x).trace + (R j * partialDeriv (A k) i x).trace) := by
      intro i; unfold csBoundaryCurrent
      have hd2 : ∀ j k : Fin 3, DifferentiableAt ℝ
          (fun y => (eps3 i j k : ℂ) * (partialDeriv g j y * (g y)ᴴ * A k y).trace) x := fun j k =>
        (differentiableAt_const _).mul (differentiableAt_mat_trace
          (differentiableAt_mat_mul (differentiableAt_mat_mul (hg_d2 j) hg_adj) (hA_diff k)))
      rw [partialDeriv_finset_sum Finset.univ (fun j _ => DifferentiableAt.fun_sum fun k _ => hd2 j k) i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [partialDeriv_finset_sum Finset.univ (fun k _ => hd2 j k) i]
      refine Finset.sum_congr rfl fun k _ => ?_
      have htr_diff := differentiableAt_mat_trace
        (differentiableAt_mat_mul (differentiableAt_mat_mul (hg_d2 j) hg_adj) (hA_diff k))
      rw [partialDeriv_const_mul_complex _ htr_diff i,
        partialDeriv_mat_trace (differentiableAt_mat_mul
          (differentiableAt_mat_mul (hg_d2 j) hg_adj) (hA_diff k)) i,
        partialDeriv_mat_mul (differentiableAt_mat_mul (hg_d2 j) hg_adj) (hA_diff k) i,
        partialDeriv_mat_mul (hg_d2 j) hg_adj i, hdConj i]
      congr 1
      have hmid : partialDeriv g j x * (-L i * (g x)ᴴ) * A k x = -(R j * R i * A k x) := by
        simp only [R, L, mcForm, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      rw [Matrix.add_mul, hmid, Matrix.trace_add, Matrix.trace_add, Matrix.trace_neg]
      simp only [R, sub_eq_add_neg]
    simp_rw [hK, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsym0 := sum_eps3_symm12 (F := fun i j k =>
      (partialDeriv (partialDeriv g j) i x * (g x)ᴴ * A k x).trace) (fun i j k => by rw [hg_symm j i])
    have htermR : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (R j * R i * A k x).trace =
        -(∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (L i * L j * B k).trace) := by
      have htr : ∀ i j k, (R j * R i * A k x).trace = (L j * L i * B k).trace := fun i j k => by
        have hdg : ∀ l, partialDeriv g l x = g x * L l := fun l => by
          simp [L, mcForm, ← Matrix.mul_assoc, hgR]
        calc (R j * R i * A k x).trace
            = (g x * (L j * ((g x)ᴴ * g x) * L i * (g x)ᴴ * A k x)).trace := by
                simp only [R, hdg, Matrix.mul_assoc]
          _ = (L j * L i * B k).trace := by
                rw [hgL, Matrix.mul_one, Matrix.trace_mul_comm]; simp only [B, Matrix.mul_assoc]
      simp_rw [htr]; exact sum_eps3_trace_swap12 L L B
    have htermD : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (eps3 i j k : ℂ) * (R j * partialDeriv (A k) i x).trace =
        -(∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          (eps3 i j k : ℂ) * (R i * partialDeriv (A k) j x).trace) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [eps3_swap12, Complex.ofReal_neg, neg_mul]
    rw [hsym0, htermR, htermD]; ring
  let S_AdA := ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (A i x * partialDeriv (A k) j x).trace
  let S_AAA := ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (A i x * A j x * A k x).trace
  let S_BBL := ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (B i * B j * L k).trace
  let S_LLB := ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (L i * L j * B k).trace
  let S_RdA := ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (R i * partialDeriv (A k) j x).trace
  have hCS_A : csDensity A x = S_AdA + (2 / 3 : ℂ) * S_AAA := by
    simp only [csDensity, S_AdA, S_AAA, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hTr_BdA : ∀ i j k, (B i * ((g x)ᴴ * (partialDeriv (A k) j x * g x))).trace =
      (A i x * partialDeriv (A k) j x).trace := fun i j k => by
    calc _ = ((g x)ᴴ * (A i x * (g x * (g x)ᴴ) * partialDeriv (A k) j x * g x)).trace := by
              simp only [B, Matrix.mul_assoc]
      _ = ((A i x * partialDeriv (A k) j x) * (g x * (g x)ᴴ)).trace := by
              rw [hgR, Matrix.mul_one, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc, hgR, Matrix.mul_one]
      _ = _ := by rw [hgR, Matrix.mul_one]
  have hTr_LdA : ∀ i j k, (L i * ((g x)ᴴ * (partialDeriv (A k) j x * g x))).trace =
      (R i * partialDeriv (A k) j x).trace := fun i j k => by
    calc _ = ((g x)ᴴ * (partialDeriv g i x * (g x)ᴴ * partialDeriv (A k) j x * g x)).trace := by
              simp only [L, mcForm, Matrix.mul_assoc]
      _ = ((R i * partialDeriv (A k) j x) * (g x * (g x)ᴴ)).trace := by
              rw [Matrix.trace_mul_comm]; simp only [R, Matrix.mul_assoc, hgR, Matrix.mul_one]
      _ = _ := by rw [hgR, Matrix.mul_one]
  have hTr_BBB : ∀ i j k, (B i * B j * B k).trace = (A i x * A j x * A k x).trace := fun i j k => by
    calc _ = ((g x)ᴴ * (A i x * (g x * (g x)ᴴ) * A j x * (g x * (g x)ᴴ) * A k x * g x)).trace := by
              simp only [B, Matrix.mul_assoc]
      _ = ((A i x * A j x * A k x) * (g x * (g x)ᴴ)).trace := by
              rw [hgR, Matrix.mul_one, Matrix.mul_one, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc, hgR, Matrix.mul_one]
      _ = _ := by rw [hgR, Matrix.mul_one]
  have hBLB : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (B i * L j * B k).trace = S_BBL := by
    rw [sum_eps3_trace_cyclic B L B, sum_eps3_trace_cyclic L B B]
  have hLBB : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (L i * B j * B k).trace = S_BBL :=
    sum_eps3_trace_cyclic L B B
  have hBLL : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (B i * L j * L k).trace = S_LLB :=
    sum_eps3_trace_cyclic B L L
  have hLBL : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * (L i * B j * L k).trace = S_LLB := by
    rw [sum_eps3_trace_cyclic L B L, sum_eps3_trace_cyclic B L L]
  have hQuad : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      (eps3 i j k : ℂ) * (gaugeTransform g A i x * partialDeriv (gaugeTransform g A k) j x).trace =
      S_AdA - 2 * S_BBL - 3 * S_LLB - wzTraceSum g x + S_RdA := by
    have hpt : ∀ i j k, (gaugeTransform g A i x * partialDeriv (gaugeTransform g A k) j x).trace =
        (A i x * partialDeriv (A k) j x).trace - (B i * L j * B k).trace +
        (B i * B k * L j).trace - (B i * L j * L k).trace +
        (B i * ((g x)ᴴ * partialDeriv (partialDeriv g k) j x)).trace +
        (R i * partialDeriv (A k) j x).trace - (L i * L j * B k).trace +
        (L i * B k * L j).trace - (L i * L j * L k).trace +
        (L i * ((g x)ᴴ * partialDeriv (partialDeriv g k) j x)).trace := fun i j k => by
      change ((B i + L i) * partialDeriv (gaugeTransform g A k) j x).trace = _
      rw [hdA' j k]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, Matrix.mul_assoc]
      rw [hTr_BdA i j k, hTr_LdA i j k]
      ring
    simp_rw [hpt]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hBLB, sum_eps3_trace_swap23 B L B, hBLL, sum_eps3_trace_swap23 L L B, hLBL,
      sum_eps3_symm23 (F := fun i j k => (B i * ((g x)ᴴ * partialDeriv (partialDeriv g k) j x)).trace)
        (fun i j k => by rw [hg_symm j k]),
      sum_eps3_symm23 (F := fun i j k => (L i * ((g x)ᴴ * partialDeriv (partialDeriv g k) j x)).trace)
        (fun i j k => by rw [hg_symm j k])]
    change S_AdA - S_BBL + -S_BBL - S_LLB + 0 + S_RdA - S_LLB + -S_LLB - wzTraceSum g x + 0 = _
    ring
  have hCubic : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      (eps3 i j k : ℂ) * ((2 / 3 : ℂ) • (gaugeTransform g A i x * gaugeTransform g A j x *
        gaugeTransform g A k x)).trace =
      (2 / 3 : ℂ) * S_AAA + 2 * S_BBL + 2 * S_LLB + (2 / 3 : ℂ) * wzTraceSum g x := by
    have hpt : ∀ i j k,
        ((2 / 3 : ℂ) • (gaugeTransform g A i x * gaugeTransform g A j x *
          gaugeTransform g A k x)).trace = (2 / 3 : ℂ) *
          ((A i x * A j x * A k x).trace + (B i * B j * L k).trace + (B i * L j * B k).trace +
           (L i * B j * B k).trace + (B i * L j * L k).trace + (L i * B j * L k).trace +
           (L i * L j * B k).trace + (L i * L j * L k).trace) := fun i j k => by
      rw [Matrix.trace_smul, smul_eq_mul]; congr 1
      change ((B i + L i) * (B j + L j) * (B k + L k)).trace = _
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
      rw [hTr_BBB i j k]; ring
    simp_rw [hpt]
    have hpull : ∀ f : Fin 3 → Fin 3 → Fin 3 → ℂ,
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * ((2 / 3 : ℂ) * f i j k) =
          (2 / 3 : ℂ) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps3 i j k : ℂ) * f i j k := fun f => by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [hpull]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hBLB, hLBB, hBLL, hLBL]
    change (2 / 3 : ℂ) * S_AAA + (2 / 3 : ℂ) * S_BBL + (2 / 3 : ℂ) * S_BBL + (2 / 3 : ℂ) * S_BBL +
      (2 / 3 : ℂ) * S_LLB + (2 / 3 : ℂ) * S_LLB + (2 / 3 : ℂ) * S_LLB +
      (2 / 3 : ℂ) * wzTraceSum g x = _
    ring
  have hCS_A' : csDensity (gaugeTransform g A) x =
      (S_AdA - 2 * S_BBL - 3 * S_LLB - wzTraceSum g x + S_RdA) +
        ((2 / 3 : ℂ) * S_AAA + 2 * S_BBL + 2 * S_LLB + (2 / 3 : ℂ) * wzTraceSum g x) := by
    simp only [csDensity, Matrix.trace_add, mul_add, Finset.sum_add_distrib]
    rw [hQuad, hCubic]
  rw [hCS_A', hCS_A, hdiv]; ring

/-- Pure-gauge Chern–Simons density equals `-(1/3)` times the Maurer–Cartan 3-form trace. -/
theorem csDensity_pureGauge {g : (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (hg_unit : ∀ y, (g y)ᴴ * g y = 1)
    (hg_diff : DifferentiableAt ℝ g x)
    (hg_d2 : ∀ k : Fin 3, DifferentiableAt ℝ (partialDeriv g k) x)
    (hg_symm : ∀ j k : Fin 3,
      partialDeriv (partialDeriv g k) j x = partialDeriv (partialDeriv g j) k x) :
    csDensity (gaugeTransform g 0) x = -(1 / 3 : ℂ) * wzTraceSum g x := by
  have h := csDensity_gaugeTransform (A := 0) hg_unit hg_diff hg_d2 hg_symm
    (fun _ => differentiableAt_const _)
  have hcs0 : csDensity 0 x = 0 := by simp [csDensity]
  have hdiv0 : ∑ i : Fin 3, partialDeriv (csBoundaryCurrent g 0 i) i x = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [show csBoundaryCurrent g 0 i = fun _ => 0 from funext fun _ => by simp [csBoundaryCurrent]]
      simp [partialDeriv]
  rw [hcs0, sub_zero, hdiv0, sub_zero] at h
  exact h

/-- Exact link between the negated real part of the pure-gauge Chern–Simons density and the
normalized Maurer–Cartan winding density: `-(Re CS(gᴴ dg)) = 8 π² wzDensity g`. -/
theorem neg_re_csDensity_pureGauge {g : (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (hg_unit : ∀ y, (g y)ᴴ * g y = 1)
    (hg_diff : DifferentiableAt ℝ g x)
    (hg_d2 : ∀ k : Fin 3, DifferentiableAt ℝ (partialDeriv g k) x)
    (hg_symm : ∀ j k : Fin 3,
      partialDeriv (partialDeriv g k) j x = partialDeriv (partialDeriv g j) k x) :
    -(csDensity (gaugeTransform g 0) x).re = 8 * Real.pi ^ 2 * wzDensity g x := by
  rw [csDensity_pureGauge hg_unit hg_diff hg_d2 hg_symm, wzDensity]
  have hre : (-(1 / 3 : ℂ) * wzTraceSum g x).re = -(1 / 3 : ℝ) * (wzTraceSum g x).re := by
    rw [neg_mul, Complex.neg_re, show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  rw [hre]
  field_simp [Real.pi_ne_zero]; ring

/-- Polyakov–Wiegmann / product additivity identity for the Maurer–Cartan winding density:
`wzDensity (g * h) = wzDensity g + wzDensity h + (1 / (8 π²)) Re(div K(h, L(g)))`. -/
theorem wzDensity_mul {g h : (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (hg_unit : ∀ y, (g y)ᴴ * g y = 1)
    (hh_unit : ∀ y, (h y)ᴴ * h y = 1)
    (hg_all : ∀ y, DifferentiableAt ℝ g y)
    (hh_all : ∀ y, DifferentiableAt ℝ h y)
    (hg_c2 : ContDiffAt ℝ 2 g x)
    (hh_c2 : ContDiffAt ℝ 2 h x) :
    wzDensity (fun y => g y * h y) x =
      wzDensity g x + wzDensity h x +
        (1 / (8 * Real.pi ^ 2)) *
          (∑ i : Fin 3, partialDeriv (csBoundaryCurrent h (mcForm g) i) i x).re := by
  have hgh_unit : ∀ y, (g y * h y)ᴴ * (g y * h y) = 1 := fun y => by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (g y)ᴴ (g y),
      hg_unit y, Matrix.one_mul, hh_unit y]
  have hmc_mul : gaugeTransform h (mcForm g) = mcForm (fun y => g y * h y) := by
    funext i y
    simp only [gaugeTransform, mcForm, partialDeriv_mat_mul (hg_all y) (hh_all y) i,
      Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (g y)ᴴ (g y), hg_unit y, Matrix.one_mul]
  have hgh_c2 : ContDiffAt ℝ 2 (fun y => g y * h y) x := by
    change ContDiffAt ℝ 2 ((fun p : Mat2C × Mat2C => matMulBL p.1 p.2) ∘ fun y => (g y, h y)) x
    exact (matMulBL.isBoundedBilinearMap.contDiff.contDiffAt (x := (g x, h x))).comp x
      (hg_c2.prodMk hh_c2)
  have hmc_eq : ∀ f : (Fin 3 → ℝ) → Mat2C, gaugeTransform f 0 = mcForm f := fun f => by
    funext i y; simp [gaugeTransform, mcForm]
  have hcs_gh : csDensity (mcForm (fun y => g y * h y)) x =
      -(1 / 3 : ℂ) * wzTraceSum (fun y => g y * h y) x := by
    rw [← hmc_eq]
    exact csDensity_pureGauge hgh_unit (differentiableAt_mat_mul (hg_all x) (hh_all x))
      (differentiableAt_partialDeriv_of_contDiffAt hgh_c2) (partialDeriv_comm_of_contDiffAt hgh_c2)
  have hcs_g : csDensity (mcForm g) x = -(1 / 3 : ℂ) * wzTraceSum g x := by
    rw [← hmc_eq]
    exact csDensity_pureGauge hg_unit (hg_all x)
      (differentiableAt_partialDeriv_of_contDiffAt hg_c2) (partialDeriv_comm_of_contDiffAt hg_c2)
  have hmc_diff : ∀ k : Fin 3, DifferentiableAt ℝ (mcForm g k) x := fun k =>
    differentiableAt_mat_mul (differentiableAt_mat_conjTranspose (hg_all x))
      (differentiableAt_partialDeriv_of_contDiffAt hg_c2 k)
  have hgv := csDensity_gaugeTransform (A := mcForm g) hh_unit (hh_all x)
    (differentiableAt_partialDeriv_of_contDiffAt hh_c2) (partialDeriv_comm_of_contDiffAt hh_c2)
    hmc_diff
  rw [hmc_mul, hcs_gh, hcs_g] at hgv
  have hre := congrArg Complex.re hgv
  have hre_mul : ∀ z : ℂ, (-(1 / 3 : ℂ) * z).re = -(1 / 3 : ℝ) * z.re := fun z => by
    rw [neg_mul, Complex.neg_re, show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  simp only [Complex.sub_re, hre_mul] at hre
  simp only [wzDensity]
  field_simp [Real.pi_ne_zero]; linarith

end EverythingIsALie.Gauge.ChernSimonsGaugeVariation
