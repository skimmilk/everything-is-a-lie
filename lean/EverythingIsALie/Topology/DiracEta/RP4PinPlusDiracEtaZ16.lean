/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Matrix.Basic

/-!
# 4D `ℝℙ⁴ = S⁴ / ℤ₂` `Pin⁺` Dirac Spectrum, Quaternionic Kramers Doubling, `η = ±1/8`, and `ℤ₁₆` Phase

1. Explicit `4×4` Hermitian Euclidean `Cl(5)` matrices `γ_0, …, γ_4` (`γ_0 γ_1 γ_2 γ_3 γ_4 = I₄`) and real
   quaternionic charge-conjugation matrix `K = diag(ε, ε)` (`K² = -I₄`, `K γ̄_μ = γ_μ K`); antilinear
   `𝒥(ψ) = K ψ̄` satisfies `𝒥² = -1`, `⟨ψ, 𝒥(ψ)⟩ = 0`, forcing even complex dimension on `𝒥`-invariant subspaces.
2. Algebraic 5D Dirac operator `D_k : P_k(ℝ⁵) ⊗ ℂ⁴ → P_{k-1}(ℝ⁵) ⊗ ℂ⁴`, surjectivity via `Δ₅`, exact `S⁴`
   harmonic spinor multiplicity `dim_ℂ(ker D_k) = 4 C(k + 3, 3)`, and `[D_k, 𝒥] = 0` (`2 C(k + 3, 3)` pairs).
3. Spherical Dirac operator `D_{S⁴}` with eigenvalues `±(k + 2)` on `ker D_k` and `γ_r (ker D_k)`, antipodal
   `Pin⁺` lifts `P̃_±(φ)(x) = ±φ(-x)`, complex Abel `η`-invariant `±1/4`, and Kramers-halved `Pin⁺` `η`-invariant `±1/8`.
4. Defines `etaPinPlusRP4` directly as the Abel limit (`= 1/8`) and proves that the Dai–Freed phase
   `exp(2πi N (η_{Pin⁺} / 2))` of `N` Majorana fermions on `ℝℙ⁴` equals `1` iff `16 ∣ N`. That this phase
   is a bordism invariant on `Ω₄^{Pin⁺}` (yielding a lower bound of order 16) is taken from the Dai–Freed /
   Atiyah–Patodi–Singer literature (Stolz 1988; Witten 2016, RMP 88, 035001 §III.C), and bordism completeness remains open.
-/

noncomputable section
namespace EverythingIsALie.Topology.RP4PinPlusDiracEta
open Complex Real Filter _root_.Topology Matrix MvPolynomial BigOperators

/-! ## Part 1: Explicit 5D Euclidean `Cl(5)` Gamma Matrices & Quaternionic Kramers Structure -/

private def sigmaBlock : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1] | 1 => !![0, I; I, 0] | 2 => !![0, 1; -1, 0] | 3 => !![I, 0; 0, -I]
private def sigmaBarBlock : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1] | 1 => !![0, -I; -I, 0] | 2 => !![0, -1; 1, 0] | 3 => !![-I, 0; 0, I]
private def epsBlock : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
private abbrev blockTo4 (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := 2) (n := 2)) M
private lemma sigma_anticomm (μ ν : Fin 4) :
    sigmaBlock μ * sigmaBarBlock ν + sigmaBlock ν * sigmaBarBlock μ = (if μ = ν then (2 : ℂ) else 0) • 1 ∧
    sigmaBarBlock μ * sigmaBlock ν + sigmaBarBlock ν * sigmaBlock μ = (if μ = ν then (2 : ℂ) else 0) • 1 := by
  constructor <;> (fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [sigmaBlock, sigmaBarBlock] <;> ring_nf)
private lemma sigma_conjTranspose (μ : Fin 4) : (sigmaBlock μ)ᴴ = sigmaBarBlock μ ∧ (sigmaBarBlock μ)ᴴ = sigmaBlock μ := by
  constructor <;> (fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [sigmaBlock, sigmaBarBlock, Matrix.conjTranspose_apply])
private lemma eps_comm_conj_sigma (μ : Fin 4) :
    epsBlock * (sigmaBlock μ).map (starRingEnd ℂ) = sigmaBlock μ * epsBlock ∧
    epsBlock * (sigmaBarBlock μ).map (starRingEnd ℂ) = sigmaBarBlock μ * epsBlock := by
  constructor <;> (fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [epsBlock, sigmaBlock, sigmaBarBlock, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two])
private lemma blockTo4_map (f : ℂ → ℂ) (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) : (blockTo4 M).map f = blockTo4 (M.map f) := by ext i j; simp [blockTo4, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
private lemma blockTo4_conjTranspose (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) : (blockTo4 M)ᴴ = blockTo4 Mᴴ := by ext i j; simp [blockTo4, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
private lemma fromBlocks_map (f : ℂ → ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) : (Matrix.fromBlocks A B C D).map f = Matrix.fromBlocks (A.map f) (B.map f) (C.map f) (D.map f) := by ext (i | i) (j | j) <;> rfl

/-- Explicit `4×4` Hermitian Euclidean `Cl(5)` gamma matrices `γ_0, …, γ_4`. -/
def gamma5D : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => blockTo4 (Matrix.fromBlocks 0 (sigmaBlock 0) (sigmaBarBlock 0) 0) | 1 => blockTo4 (Matrix.fromBlocks 0 (sigmaBlock 1) (sigmaBarBlock 1) 0)
  | 2 => blockTo4 (Matrix.fromBlocks 0 (sigmaBlock 2) (sigmaBarBlock 2) 0) | 3 => blockTo4 (Matrix.fromBlocks 0 (sigmaBlock 3) (sigmaBarBlock 3) 0)
  | 4 => blockTo4 (Matrix.fromBlocks 1 0 0 (-1))
theorem gamma5D_hermitian (μ : Fin 5) : (gamma5D μ)ᴴ = gamma5D μ := by fin_cases μ <;> simp [gamma5D, blockTo4_conjTranspose, Matrix.fromBlocks_conjTranspose, sigma_conjTranspose]

/-- Exact 5D Euclidean `Cl(5)` Clifford anticommutation `γ_μ γ_ν + γ_ν γ_μ = 2 δ_{μν} I₄` and volume element `γ_0⋯γ_4 = I₄`. -/
theorem gamma5D_anticomm (μ ν : Fin 5) :
    gamma5D μ * gamma5D ν + gamma5D ν * gamma5D μ = (if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h44 : ∀ i j : Fin 4, gamma5D ⟨i.1, by omega⟩ * gamma5D ⟨j.1, by omega⟩ + gamma5D ⟨j.1, by omega⟩ * gamma5D ⟨i.1, by omega⟩ = (if i = j then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := fun i j => by
    rw [show gamma5D ⟨i.1, by omega⟩ = blockTo4 (Matrix.fromBlocks 0 (sigmaBlock i) (sigmaBarBlock i) 0) by fin_cases i <;> rfl,
        show gamma5D ⟨j.1, by omega⟩ = blockTo4 (Matrix.fromBlocks 0 (sigmaBlock j) (sigmaBarBlock j) 0) by fin_cases j <;> rfl,
        ← map_mul, ← map_mul, ← map_add, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, (sigma_anticomm i j).1, (sigma_anticomm i j).2]
    conv_lhs => arg 2; rw [show (0 : Matrix (Fin 2) (Fin 2) ℂ) = (if i = j then (2 : ℂ) else 0) • 0 by simp]
    rw [← Matrix.fromBlocks_smul, Matrix.fromBlocks_one, map_smul, map_one]
  have h45 : ∀ i : Fin 4, gamma5D ⟨i.1, by omega⟩ * gamma5D 4 + gamma5D 4 * gamma5D ⟨i.1, by omega⟩ = 0 := fun i => by
    rw [show gamma5D ⟨i.1, by omega⟩ = blockTo4 (Matrix.fromBlocks 0 (sigmaBlock i) (sigmaBarBlock i) 0) by fin_cases i <;> rfl, gamma5D, ← map_mul, ← map_mul, ← map_add, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]; simp
  by_cases hμ : μ = 4 <;> by_cases hν : ν = 4
  · subst hμ hν; simp only [↓reduceIte, gamma5D, ← map_mul, ← map_add, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero, add_zero, zero_add]
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℂ) + 1 = (2 : ℂ) • 1 by rw [two_smul], show (0 : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ) • 0 by simp, ← Matrix.fromBlocks_smul, Matrix.fromBlocks_one, map_smul, map_one]
  · subst hμ; rw [if_neg (Ne.symm hν), zero_smul, add_comm]; exact h45 ⟨ν.1, by omega⟩
  · subst hν; rw [if_neg hμ, zero_smul]; exact h45 ⟨μ.1, by omega⟩
  · simpa [Fin.ext_iff] using h44 ⟨μ.1, by omega⟩ ⟨ν.1, by omega⟩
theorem gamma5D_volume_element : gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3 * gamma5D 4 = 1 := by
  simp only [gamma5D, ← map_mul, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [show sigmaBlock 0 * sigmaBarBlock 1 * sigmaBlock 2 * sigmaBarBlock 3 * 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) by ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaBlock, sigmaBarBlock, Matrix.mul_apply, Fin.sum_univ_two],
      show sigmaBarBlock 0 * sigmaBlock 1 * sigmaBarBlock 2 * sigmaBlock 3 * (-1) = (1 : Matrix (Fin 2) (Fin 2) ℂ) by ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaBlock, sigmaBarBlock, Matrix.mul_apply, Fin.sum_univ_two], Matrix.fromBlocks_one, map_one]

/-- Explicit real `4×4` quaternionic charge-conjugation matrix `K = diag(ε, ε)` (`K² = -I₄`, `K γ̄_μ = γ_μ K`). -/
def kramersMat : Matrix (Fin 4) (Fin 4) ℂ := blockTo4 (Matrix.fromBlocks epsBlock 0 0 epsBlock)
theorem kramersMat_real : kramersMat.map (starRingEnd ℂ) = kramersMat := by
  rw [kramersMat, blockTo4_map, fromBlocks_map, show epsBlock.map (starRingEnd ℂ) = epsBlock by ext i j; fin_cases i <;> fin_cases j <;> simp [epsBlock], show (0 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) = 0 by ext i j; simp]
theorem kramersMat_sq : kramersMat * kramersMat = -1 := by
  rw [kramersMat, ← map_mul, Matrix.fromBlocks_multiply]; simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, show epsBlock * epsBlock = (-1 : Matrix (Fin 2) (Fin 2) ℂ) by ext i j; fin_cases i <;> fin_cases j <;> simp [epsBlock, Matrix.mul_apply, Fin.sum_univ_two]]
  rw [show (0 : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • 0 by simp, show (-1 : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • 1 by simp, ← Matrix.fromBlocks_smul, Matrix.fromBlocks_one, map_smul, map_one]; simp
private lemma kramersMat_transpose : kramersMatᵀ = -kramersMat := by
  have hT : ∀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, (blockTo4 M)ᵀ = blockTo4 Mᵀ := fun M => by ext i j; simp [blockTo4, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [kramersMat, hT, Matrix.fromBlocks_transpose, Matrix.transpose_zero, show epsBlockᵀ = -epsBlock by ext i j; fin_cases i <;> fin_cases j <;> simp [epsBlock], show Matrix.fromBlocks (-epsBlock) (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (-epsBlock) = -Matrix.fromBlocks epsBlock 0 0 epsBlock by rw [Matrix.fromBlocks_neg, neg_zero], blockTo4, map_neg]
private lemma kramersMat_conjTranspose_mul : kramersMatᴴ * kramersMat = 1 := by
  have hH : kramersMatᴴ = -kramersMat := by ext i j; rw [Matrix.conjTranspose_apply, show star (kramersMat j i) = kramersMat j i from congrFun (congrFun kramersMat_real j) i]; exact congrFun (congrFun kramersMat_transpose i) j
  rw [hH, neg_mul, kramersMat_sq, neg_neg]
theorem kramersMat_comm_conj_gamma5D (μ : Fin 5) : kramersMat * (gamma5D μ).map (starRingEnd ℂ) = gamma5D μ * kramersMat := by
  fin_cases μ <;> simp only [kramersMat, gamma5D, blockTo4_map, fromBlocks_map, ← map_mul, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, neg_zero, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, eps_comm_conj_sigma,
    show (0 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) = 0 by ext i j; simp, show (1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp, show (-1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) = -1 by ext i j; fin_cases i <;> fin_cases j <;> simp]

/-- Antilinear quaternionic Kramers operator `𝒥(ψ) = K ψ̄` and Hermitian inner product on `Fin 4 → ι → ℂ`. -/
def kramersOp {ι : Type*} (ψ : Fin 4 → ι → ℂ) : Fin 4 → ι → ℂ := fun a i => ∑ b : Fin 4, kramersMat a b * star (ψ b i)
def hermitianInner {ι : Type*} [Fintype ι] (ψ φ : Fin 4 → ι → ℂ) : ℂ := ∑ a : Fin 4, ∑ i : ι, star (ψ a i) * φ a i
theorem kramersOp_sq {ι : Type*} (ψ : Fin 4 → ι → ℂ) : kramersOp (kramersOp ψ) = -ψ := by
  ext a i; simp only [kramersOp, Pi.neg_apply, star_sum, star_mul', star_star, Finset.mul_sum]
  simp_rw [show ∀ b c : Fin 4, star (kramersMat b c) = kramersMat b c from fun b c => congrFun (congrFun kramersMat_real b) c, ← mul_assoc]
  rw [Finset.sum_comm]; simp_rw [show ∀ c : Fin 4, ∑ b : Fin 4, kramersMat a b * kramersMat b c * ψ c i = (kramersMat * kramersMat) a c * ψ c i from fun c => by rw [← Finset.sum_mul, Matrix.mul_apply], kramersMat_sq]; simp [Matrix.one_apply]
theorem kramersOp_orthogonal {ι : Type*} [Fintype ι] (ψ : Fin 4 → ι → ℂ) : hermitianInner ψ (kramersOp ψ) = 0 := by
  have hneg : hermitianInner ψ (kramersOp ψ) = -hermitianInner ψ (kramersOp ψ) := calc
    hermitianInner ψ (kramersOp ψ) = ∑ i : ι, ∑ a : Fin 4, ∑ b : Fin 4, star (ψ a i) * (kramersMat a b * star (ψ b i)) := by simp only [hermitianInner, kramersOp, Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ i : ι, ∑ b : Fin 4, ∑ a : Fin 4, -(star (ψ b i) * (kramersMat b a * star (ψ a i))) := Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [show kramersMat b a = -kramersMat a b from congrFun (congrFun kramersMat_transpose a) b]; ring
    _ = -hermitianInner ψ (kramersOp ψ) := by simp only [Finset.sum_neg_distrib, hermitianInner, kramersOp, Finset.mul_sum]; rw [Finset.sum_comm]
  linear_combination hneg / 2
theorem kramersOp_antiunitary {ι : Type*} [Fintype ι] (ψ φ : Fin 4 → ι → ℂ) : hermitianInner (kramersOp ψ) (kramersOp φ) = hermitianInner φ ψ := by
  have hH : ∀ b c : Fin 4, ∑ a : Fin 4, star (kramersMat a b) * kramersMat a c = if b = c then 1 else 0 := fun b c => by simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun kramersMat_conjTranspose_mul b) c
  calc hermitianInner (kramersOp ψ) (kramersOp φ) = ∑ a : Fin 4, ∑ i : ι, ∑ b : Fin 4, ∑ c : Fin 4, (star (kramersMat a b) * ψ b i) * (kramersMat a c * star (φ c i)) := by
          simp only [hermitianInner, kramersOp, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : ι, ∑ b : Fin 4, ∑ c : Fin 4, (∑ a : Fin 4, star (kramersMat a b) * kramersMat a c) * (star (φ c i) * ψ b i) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    _ = hermitianInner φ ψ := by simp_rw [hH]; simp [hermitianInner]; rw [Finset.sum_comm]
private lemma hermitianInner_self_eq_zero {ι : Type*} [Fintype ι] {ψ : Fin 4 → ι → ℂ} : hermitianInner ψ ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [hermitianInner]⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun i _ => by positivity).mp (show ∑ a : Fin 4, ∑ i : ι, ((ψ a i).re ^ 2 + (ψ a i).im ^ 2) = 0 by simpa [hermitianInner, Complex.mul_re, sq] using congrArg Complex.re h)
  ext a i; have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).mp (h1 a (Finset.mem_univ a)) i (Finset.mem_univ i)
  exact Complex.ext (by simp only [Pi.zero_apply, Complex.zero_re]; nlinarith) (by simp only [Pi.zero_apply, Complex.zero_im]; nlinarith)
private lemma hermitianInner_conj_symm {ι : Type*} [Fintype ι] (ψ φ : Fin 4 → ι → ℂ) : star (hermitianInner ψ φ) = hermitianInner φ ψ := by simp [hermitianInner, mul_comm]

/-- Kramers Linear Independence and Even-Dimension Theorem for `𝒥`-invariant finite-dimensional complex subspaces. -/
theorem kramersOp_linearIndependent {ι : Type*} [Fintype ι] {ψ : Fin 4 → ι → ℂ} (hψ : ψ ≠ 0) : LinearIndependent ℂ ![ψ, kramersOp ψ] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i; have hsum : g 0 • ψ + g 1 • kramersOp ψ = 0 := by simpa [Fin.sum_univ_two] using hg
  have hinner : g 0 * hermitianInner ψ ψ + g 1 * hermitianInner ψ (kramersOp ψ) = 0 := by
    rw [show g 0 * hermitianInner ψ ψ + g 1 * hermitianInner ψ (kramersOp ψ) = hermitianInner ψ (g 0 • ψ + g 1 • kramersOp ψ) by
      simp only [hermitianInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1 <;> (refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring), hsum]; simp [hermitianInner]
  rw [kramersOp_orthogonal, mul_zero, add_zero] at hinner
  have hg0 : g 0 = 0 := (mul_eq_zero.mp hinner).resolve_right (mt hermitianInner_self_eq_zero.mp hψ); rw [hg0, zero_smul, zero_add] at hsum
  have hg1 : g 1 = 0 := (smul_eq_zero.mp hsum).resolve_right fun h => hψ (by have h0 := kramersOp_sq ψ; rw [h, show kramersOp (0 : Fin 4 → ι → ℂ) = 0 by ext; simp [kramersOp]] at h0; exact neg_eq_zero.mp h0.symm)
  fin_cases i <;> assumption

theorem even_finrank_of_kramers_invariant {ι : Type*} [Fintype ι] (V : Submodule ℂ (Fin 4 → ι → ℂ)) (hV : ∀ v ∈ V, kramersOp v ∈ V) : Even (Module.finrank ℂ V) := by
  induction hn : Module.finrank ℂ V using Nat.strongRecOn generalizing V with
  | ind n ih =>
    by_cases hn0 : n = 0
    · exact hn0 ▸ Even.zero
    · obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show V ≠ ⊥ from fun h => hn0 (by rw [← hn, h, finrank_bot]))
      let φ : V →ₗ[ℂ] (ℂ × ℂ) :=
        { toFun := fun w => (hermitianInner u w.1, hermitianInner (kramersOp u) w.1),
          map_add' := fun x y => by ext <;> simp [hermitianInner, mul_add, Finset.sum_add_distrib],
          map_smul' := fun c x => by ext <;> simp [hermitianInner, Finset.mul_sum, mul_left_comm] }
      have hsurj : Function.Surjective φ := fun ⟨α, β⟩ => by
        let r : ℂ := hermitianInner u u; have hr : r ≠ 0 := mt hermitianInner_self_eq_zero.mp hu0
        have h12 : hermitianInner u (kramersOp u) = 0 := kramersOp_orthogonal u; have h21 : hermitianInner (kramersOp u) u = 0 := by rw [← hermitianInner_conj_symm, h12, star_zero]
        refine ⟨(α * r⁻¹) • ⟨u, hu⟩ + (β * r⁻¹) • ⟨kramersOp u, hV u hu⟩, ?_⟩; rw [map_add, map_smul, map_smul]; ext <;> simp [φ, r, h12, h21, kramersOp_antiunitary u u, mul_assoc, inv_mul_cancel₀ hr]
      have hrk := LinearMap.finrank_range_add_finrank_ker φ; rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self, hn] at hrk
      let W : Submodule ℂ (Fin 4 → ι → ℂ) := (LinearMap.ker φ).map V.subtype; have hW_fin : Module.finrank ℂ W = Module.finrank ℂ (LinearMap.ker φ) := Submodule.finrank_map_subtype_eq V _
      have hW_inv : ∀ w ∈ W, kramersOp w ∈ W := by
        rintro _ ⟨⟨w, hwV⟩, hwK, rfl⟩; have h1 : hermitianInner u w = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hwK); have h2 : hermitianInner (kramersOp u) w = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hwK)
        refine ⟨⟨kramersOp w, hV w hwV⟩, LinearMap.mem_ker.mpr (Prod.ext ?_ ?_), rfl⟩
        · change hermitianInner u (kramersOp w) = 0; rw [← kramersOp_antiunitary (kramersOp w) u, kramersOp_sq, show hermitianInner (-w) (kramersOp u) = -hermitianInner w (kramersOp u) by simp [hermitianInner, ← Finset.sum_neg_distrib], ← hermitianInner_conj_symm, h2, star_zero, neg_zero]
        · change hermitianInner (kramersOp u) (kramersOp w) = 0; rw [kramersOp_antiunitary, ← hermitianInner_conj_symm, h1, star_zero]
      rw [show n = Module.finrank ℂ W + 2 by omega]; exact (ih (Module.finrank ℂ W) (by omega) W hW_inv rfl).add ⟨1, rfl⟩

/-- Specialization of Kramers doubling to `ℂ⁴` (`Fin 4 → ℂ`). -/
def kramersVec (ψ : Fin 4 → ℂ) : Fin 4 → ℂ := fun a => ∑ b : Fin 4, kramersMat a b * star (ψ b)
theorem kramersVec_sq (ψ : Fin 4 → ℂ) : kramersVec (kramersVec ψ) = -ψ := by ext a; exact congrFun (congrFun (kramersOp_sq (fun b (_ : Unit) => ψ b)) a) ()
theorem kramersVec_orthogonal (ψ : Fin 4 → ℂ) : (∑ a : Fin 4, star (ψ a) * kramersVec ψ a) = 0 := by simpa [hermitianInner, kramersOp, kramersVec] using kramersOp_orthogonal (fun b (_ : Unit) => ψ b)

/-! ## Part 2: Algebraic 5D Euclidean Dirac Operator, Surjectivity, `S⁴` Harmonic Spinors & Kramers Invariance -/

abbrev HomPoly5 (k : ℕ) := MvPolynomial.homogeneousSubmodule (Fin 5) ℂ k
private def degN (n k : ℕ) : Finset (Fin (n + 1) → ℕ) := (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (k + 1)).filter fun d => ∑ i, d i = k
def deg5 (k : ℕ) : Finset (Fin 5 → ℕ) := degN 4 k
private abbrev toM5 (d : Fin 5 → ℕ) : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm d
private lemma mem_degN_iff {n k : ℕ} {d : Fin (n + 1) → ℕ} : d ∈ degN n k ↔ ∑ i, d i = k := by
  simp only [degN, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]; intro h i; have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
private lemma mem_deg5_iff {k : ℕ} {d : Fin 5 → ℕ} : d ∈ deg5 k ↔ d 0 + d 1 + d 2 + d 3 + d 4 = k := by rw [deg5, mem_degN_iff, Fin.sum_univ_five]
private lemma deg_eq_sum5 (d : Fin 5 →₀ ℕ) : d.degree = d 0 + d 1 + d 2 + d 3 + d 4 := by
  rw [Finsupp.degree_apply, ← Fin.sum_univ_five]; exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
private lemma weight1_eq_deg5 (d : Fin 5 →₀ ℕ) : Finsupp.weight (1 : Fin 5 → ℕ) d = d.degree := DFunLike.congr_fun Finsupp.degree_eq_weight_one.symm d
private def homMonom5 {k : ℕ} (d : { d // d ∈ deg5 k }) : HomPoly5 k := ⟨MvPolynomial.monomial (toM5 d.1) 1, MvPolynomial.isHomogeneous_monomial 1 (by rw [deg_eq_sum5]; exact mem_deg5_iff.mp d.2)⟩
private lemma coeff_sum_homMonom5 {k : ℕ} (f : { d // d ∈ deg5 k } → ℂ) (m : Fin 5 →₀ ℕ) :
    MvPolynomial.coeff m (∑ d : { d // d ∈ deg5 k }, f d • homMonom5 d).1 = if hm : (fun i => m i) ∈ deg5 k then f ⟨fun i => m i, hm⟩ else 0 := by
  simp only [homMonom5, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hm
  · exact (Finset.sum_eq_single ⟨fun i => m i, hm⟩ (fun b _ hbm => by simp [show toM5 b.1 ≠ m from fun h => hbm (Subtype.ext (by ext i; exact congrArg (fun f => f i) h))]) (fun h => (h (Finset.mem_univ _)).elim)).trans (by simp [show toM5 (fun i => m i) = m by ext i; rfl])
  · exact Finset.sum_eq_zero fun b _ => by simp [show toM5 b.1 ≠ m from fun h => hm (by rw [show (fun i => m i) = b.1 by ext i; exact (congrArg (fun f => f i) h).symm]; exact b.2)]

def homPoly5Equiv (k : ℕ) : HomPoly5 k ≃ₗ[ℂ] ({ d // d ∈ deg5 k } → ℂ) where
  toFun p d := MvPolynomial.coeff (toM5 d.1) p.1
  invFun f := ∑ d : { d // d ∈ deg5 k }, f d • homMonom5 d
  map_add' _ _ := funext fun _ => MvPolynomial.coeff_add _ _ _
  map_smul' _ _ := funext fun _ => MvPolynomial.coeff_smul _ _ _
  left_inv p := Subtype.ext <| MvPolynomial.ext _ _ fun m => by
    dsimp only; rw [coeff_sum_homMonom5]; split_ifs with hm
    · rw [show toM5 (fun i => m i) = m by ext i; rfl]
    · symm; by_contra hc; exact hm (mem_deg5_iff.mpr (by rw [← deg_eq_sum5, ← weight1_eq_deg5]; exact ((MvPolynomial.mem_homogeneousSubmodule k p.1).mp p.2) hc))
  right_inv f := funext fun d => by dsimp only; rw [coeff_sum_homMonom5]; change (if hm : d.1 ∈ deg5 k then f ⟨d.1, hm⟩ else 0) = f d; rw [dif_pos d.2]
def homPoly5Basis (k : ℕ) : Module.Basis { d // d ∈ deg5 k } ℂ (HomPoly5 k) := (Pi.basisFun ℂ { d // d ∈ deg5 k }).map (homPoly5Equiv k).symm
private lemma homPoly5Basis_apply {k : ℕ} (d : { d // d ∈ deg5 k }) : homPoly5Basis k d = homMonom5 d := by simp [homPoly5Basis, homPoly5Equiv, Pi.single_apply]
instance (k : ℕ) : Module.Finite ℂ (HomPoly5 k) := Module.Finite.of_basis (homPoly5Basis k)
private lemma sum_choose_hockey (n k : ℕ) : ∑ j ∈ Finset.range (k + 1), Nat.choose (j + n) n = Nat.choose (k + n + 1) (n + 1) := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih, show k + 1 + n + 1 = (k + n + 1) + 1 by omega, Nat.choose_succ_succ (k + n + 1) n, show k + 1 + n = k + n + 1 by omega, add_comm]
private lemma card_degN (n k : ℕ) : (degN n k).card = Nat.choose (k + n) n := by
  induction n generalizing k with
  | zero => rw [show degN 0 k = {fun _ : Fin 1 => k} by ext d; simp only [mem_degN_iff, Finset.mem_singleton]; exact ⟨fun h => funext fun i => by fin_cases i; simpa using h, fun h => by subst h; simp⟩, Finset.card_singleton, Nat.choose_zero_right]
  | succ n ih =>
    let snocN : ℕ → (Fin (n + 1) → ℕ) → (Fin (n + 2) → ℕ) := fun m f => Fin.snoc (α := fun _ => ℕ) f m
    have hpart : degN (n + 1) k = (Finset.range (k + 1)).biUnion fun m => (degN n (k - m)).image (snocN m) := by
      ext d; simp only [mem_degN_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      refine ⟨fun hd => ⟨d (Fin.last (n + 1)), by have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last (n + 1))); omega, Fin.init d, by rw [Fin.sum_univ_castSucc] at hd; change ∑ i : Fin (n + 1), d i.castSucc = k - d (Fin.last (n + 1)); omega, Fin.snoc_init_self d⟩,
        fun ⟨m, hm, f, hf, hEq⟩ => by subst hEq; rw [Fin.sum_univ_castSucc]; simp only [snocN, Fin.snoc_castSucc, Fin.snoc_last]; omega⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ) fun m => (degN n (k - m)).image (snocN m) := fun m₁ _ m₂ _ hne => by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro d h1 h2; rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩; have := congrFun hEq (Fin.last (n + 1)); simp [snocN] at this; exact hne this.symm
    rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl fun m _ => Finset.card_image_of_injective _ fun f g h => funext fun i => by simpa [snocN] using congrFun h (Fin.castSucc i), Finset.sum_congr rfl fun m _ => ih (k - m),
      show ∑ m ∈ Finset.range (k + 1), Nat.choose (k - m + n) n = ∑ m ∈ Finset.range (k + 1), Nat.choose (k + 1 - 1 - m + n) n from rfl, Finset.sum_range_reflect (fun j => Nat.choose (j + n) n) (k + 1), sum_choose_hockey]; rfl
theorem finrank_homPoly5 (k : ℕ) : Module.finrank ℂ (HomPoly5 k) = Nat.choose (k + 4) 4 := by rw [Module.finrank_eq_card_basis (homPoly5Basis k), Fintype.card_coe]; exact card_degN 4 k

private lemma pderiv_mem_homPoly5 {k : ℕ} (μ : Fin 5) {p : MvPolynomial (Fin 5) ℂ} (hp : p ∈ HomPoly5 (k + 1)) : MvPolynomial.pderiv μ p ∈ HomPoly5 k := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢; intro m hm; rw [MvPolynomial.coeff_pderiv] at hm; have hdeg : (m + Finsupp.single μ 1).degree = k + 1 := by rw [← weight1_eq_deg5]; exact hp (left_ne_zero_of_mul hm)
  rw [weight1_eq_deg5, deg_eq_sum5]; rw [deg_eq_sum5] at hdeg; fin_cases μ <;> simp at hdeg <;> omega

/-- Partial derivative `∂_μ`, 5D Euclidean Dirac operator `D_k`, and 5D Laplacian `Δ₅`. -/
def pderivHom5 (μ : Fin 5) (k : ℕ) : HomPoly5 (k + 1) →ₗ[ℂ] HomPoly5 k where
  toFun p := ⟨MvPolynomial.pderiv μ p.1, pderiv_mem_homPoly5 μ p.2⟩
  map_add' p q := Subtype.ext (map_add (MvPolynomial.pderiv μ) p.1 q.1)
  map_smul' c p := Subtype.ext ((MvPolynomial.pderiv μ).toLinearMap.map_smul c p.1)
private lemma pderivHom5_comm (μ ν : Fin 5) (k : ℕ) (p : HomPoly5 (k + 2)) : pderivHom5 μ k (pderivHom5 ν (k + 1) p) = pderivHom5 ν k (pderivHom5 μ (k + 1) p) :=
  Subtype.ext <| MvPolynomial.ext _ _ fun m => by
    simp only [pderivHom5, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_pderiv]
    by_cases h : μ = ν
    · subst h; rfl
    · simp [h, Ne.symm h, add_assoc, add_comm (Finsupp.single μ 1)]; ring
def dirac5D : (k : ℕ) → (Fin 4 → HomPoly5 k) →ₗ[ℂ] (Fin 4 → HomPoly5 (k - 1))
  | 0 => 0
  | k + 1 =>
    { toFun := fun ψ a => ∑ μ : Fin 5, ∑ b : Fin 4, gamma5D μ a b • pderivHom5 μ k (ψ b),
      map_add' := fun _ _ => by ext; simp [smul_add, Finset.sum_add_distrib], map_smul' := fun c _ => by ext; simp [smul_comm c, Finset.smul_sum] }
def laplacian5D (k : ℕ) : HomPoly5 (k + 2) →ₗ[ℂ] HomPoly5 k := ∑ μ : Fin 5, (pderivHom5 μ k).comp (pderivHom5 μ (k + 1))
private lemma clifford_comp_eq_diag {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Fin 5 → Fin 5 → Fin 4 → V) (hcomm : ∀ μ ν c, T μ ν c = T ν μ c) (a : Fin 4) :
    (∑ μ : Fin 5, ∑ ν : Fin 5, ∑ c : Fin 4, (gamma5D μ * gamma5D ν) a c • T μ ν c) = ∑ μ : Fin 5, T μ μ a := by
  have hswap : (∑ μ, ∑ ν, ∑ c, (gamma5D μ * gamma5D ν) a c • T μ ν c) = ∑ μ, ∑ ν, ∑ c, (gamma5D ν * gamma5D μ) a c • T μ ν c := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun c _ => by rw [hcomm]
  exact smul_right_injective V (by norm_num : (2 : ℂ) ≠ 0) (calc
    (2 : ℂ) • (∑ μ, ∑ ν, ∑ c, (gamma5D μ * gamma5D ν) a c • T μ ν c) = (∑ μ, ∑ ν, ∑ c, (gamma5D μ * gamma5D ν) a c • T μ ν c) + (∑ μ, ∑ ν, ∑ c, (gamma5D ν * gamma5D μ) a c • T μ ν c) := by rw [two_smul, ← hswap]
    _ = ∑ μ, ∑ ν, ∑ c, ((gamma5D μ * gamma5D ν + gamma5D ν * gamma5D μ) a c) • T μ ν c := by simp_rw [← Finset.sum_add_distrib, ← add_smul, ← Matrix.add_apply]
    _ = (2 : ℂ) • ∑ μ, T μ μ a := by simp_rw [gamma5D_anticomm]; simp [Matrix.one_apply, Finset.smul_sum, mul_ite, ite_smul])
theorem dirac5D_sq_eq_laplacian5D (k : ℕ) (ψ : Fin 4 → HomPoly5 (k + 2)) (a : Fin 4) : dirac5D (k + 1) (dirac5D (k + 2) ψ) a = laplacian5D k (ψ a) := by
  have hexp : dirac5D (k + 1) (dirac5D (k + 2) ψ) a = ∑ μ : Fin 5, ∑ ν : Fin 5, ∑ c : Fin 4, (gamma5D μ * gamma5D ν) a c • pderivHom5 μ k (pderivHom5 ν (k + 1) (ψ c)) := by
    simp only [dirac5D, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.smul_sum, smul_smul]; refine Finset.sum_congr rfl fun μ _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_; rw [← Finset.sum_smul, Matrix.mul_apply]
  rw [hexp, clifford_comp_eq_diag (fun μ ν c => pderivHom5 μ k (pderivHom5 ν (k + 1) (ψ c))) (fun μ ν c => pderivHom5_comm μ ν k (ψ c))]; simp [laplacian5D]
private lemma toM5_sub_single (d : Fin 5 → ℕ) (μ : Fin 5) : toM5 d - Finsupp.single μ 1 = toM5 (Function.update d μ (d μ - 1)) := by ext j; by_cases h : j = μ <;> simp [h]
private lemma pderiv_sq_homMonom5 {k : ℕ} (μ : Fin 5) (d : { d // d ∈ deg5 (k + 2) }) :
    (pderivHom5 μ k (pderivHom5 μ (k + 1) (homMonom5 d))).1 = if 2 ≤ d.1 μ then (((d.1 μ * (d.1 μ - 1) : ℕ) : ℂ)) • MvPolynomial.monomial (toM5 (Function.update d.1 μ (d.1 μ - 2))) 1 else 0 := by
  simp only [pderivHom5, homMonom5, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.pderiv_monomial, toM5_sub_single]
  rw [show Function.update (Function.update d.1 μ (d.1 μ - 1)) μ (Function.update d.1 μ (d.1 μ - 1) μ - 1) = Function.update d.1 μ (d.1 μ - 2) by ext j; by_cases h : j = μ <;> simp [h]; omega]
  split_ifs with h2
  · simp [MvPolynomial.smul_monomial, show toM5 d.1 μ = d.1 μ from rfl, show toM5 (Function.update d.1 μ (d.1 μ - 1)) μ = d.1 μ - 1 by simp]
  · rcases (show d.1 μ = 0 ∨ d.1 μ = 1 by omega) with h | h <;> simp [show toM5 d.1 μ = d.1 μ from rfl, h]

/-- Surjectivity of `Δ₅`, `D_{k+1}`, and exact `S⁴` harmonic spinor multiplicity `4 C(k + 3, 3)`. -/
theorem laplacian5D_surjective (k : ℕ) : Function.Surjective (laplacian5D k) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (homPoly5Basis k).span_eq, Submodule.span_le]; rintro _ ⟨d, rfl⟩
  suffices ∀ n : ℕ, ∀ d : { d // d ∈ deg5 k }, d.1 1 + d.1 2 + d.1 3 + d.1 4 = n → homMonom5 d ∈ LinearMap.range (laplacian5D k) by rw [homPoly5Basis_apply]; exact this (d.1 1 + d.1 2 + d.1 3 + d.1 4) d rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d hsum; let d' : Fin 5 → ℕ := Function.update d.1 0 (d.1 0 + 2); have hd' : d' ∈ deg5 (k + 2) := mem_deg5_iff.mpr (by have := mem_deg5_iff.mp d.2; simp [d']; omega)
    let c : ℂ := (((d.1 0 + 2) * (d.1 0 + 1) : ℕ) : ℂ); have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))
    have h0 : pderivHom5 0 k (pderivHom5 0 (k + 1) (homMonom5 ⟨d', hd'⟩)) = c • homMonom5 d := Subtype.ext (by rw [pderiv_sq_homMonom5 0 ⟨d', hd'⟩]; simp [d', c, homMonom5, Function.update_idem, Function.update_eq_self])
    have htail : ∀ μ : Fin 5, μ ≠ 0 → pderivHom5 μ k (pderivHom5 μ (k + 1) (homMonom5 ⟨d', hd'⟩)) ∈ LinearMap.range (laplacian5D k) := fun μ hμ => by
      by_cases h2 : 2 ≤ d' μ
      · let d'' : Fin 5 → ℕ := Function.update d' μ (d' μ - 2); have hd'' : d'' ∈ deg5 k := mem_deg5_iff.mpr (by have := mem_deg5_iff.mp hd'; fin_cases μ <;> simp_all [d''] <;> omega)
        have hlt : d'' 1 + d'' 2 + d'' 3 + d'' 4 < n := by fin_cases μ <;> simp_all [d'', d'] <;> omega
        rw [show pderivHom5 μ k (pderivHom5 μ (k + 1) (homMonom5 ⟨d', hd'⟩)) = (((d' μ * (d' μ - 1) : ℕ) : ℂ)) • homMonom5 ⟨d'', hd''⟩ from Subtype.ext (by rw [pderiv_sq_homMonom5 μ ⟨d', hd'⟩, if_pos h2]; rfl)]
        exact Submodule.smul_mem _ _ (ih _ hlt ⟨d'', hd''⟩ rfl)
      · rw [show pderivHom5 μ k (pderivHom5 μ (k + 1) (homMonom5 ⟨d', hd'⟩)) = 0 from Subtype.ext (by rw [pderiv_sq_homMonom5 μ ⟨d', hd'⟩, if_neg h2]; rfl)]; exact Submodule.zero_mem _
    have hlap : laplacian5D k (homMonom5 ⟨d', hd'⟩) = c • homMonom5 d + ∑ μ ∈ Finset.univ.erase (0 : Fin 5), pderivHom5 μ k (pderivHom5 μ (k + 1) (homMonom5 ⟨d', hd'⟩)) := by simp only [laplacian5D, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5)), h0]
    have hrem : ∑ μ ∈ Finset.univ.erase (0 : Fin 5), pderivHom5 μ k (pderivHom5 μ (k + 1) (homMonom5 ⟨d', hd'⟩)) ∈ LinearMap.range (laplacian5D k) := Submodule.sum_mem _ fun μ hμ => htail μ (Finset.ne_of_mem_erase hμ)
    have hmem := Submodule.sub_mem _ (LinearMap.mem_range_self (laplacian5D k) (homMonom5 ⟨d', hd'⟩)) hrem; rw [hlap, add_sub_cancel_right] at hmem; simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ c⁻¹ hmem
theorem dirac5D_surjective (k : ℕ) : Function.Surjective (dirac5D (k + 1)) := fun φ => by choose ψ hψ using fun a => laplacian5D_surjective k (φ a); exact ⟨dirac5D (k + 2) ψ, funext fun a => by rw [dirac5D_sq_eq_laplacian5D, hψ a]⟩
theorem finrank_ker_dirac5D (k : ℕ) : Module.finrank ℂ (LinearMap.ker (dirac5D k)) = 4 * Nat.choose (k + 3) 3 := by
  have hpi : ∀ m : ℕ, Module.finrank ℂ (Fin 4 → HomPoly5 m) = 4 * Nat.choose (m + 4) 4 := fun m => by rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, finrank_homPoly5]
  cases k with
  | zero => rw [show LinearMap.ker (dirac5D 0) = ⊤ from LinearMap.ker_eq_top.mpr rfl, finrank_top, hpi 0]; decide
  | succ k =>
    have hrk := LinearMap.finrank_range_add_finrank_ker (dirac5D (k + 1)); rw [LinearMap.range_eq_top.mpr (dirac5D_surjective k), finrank_top, hpi (k + 1 - 1), hpi (k + 1)] at hrk
    change 4 * Nat.choose (k + 4) 4 + Module.finrank ℂ (LinearMap.ker (dirac5D (k + 1))) = 4 * Nat.choose (k + 1 + 4) 4 at hrk
    have hpas : Nat.choose (k + 1 + 4) 4 = Nat.choose (k + 4) 3 + Nat.choose (k + 4) 4 := by simpa [add_assoc] using Nat.choose_succ_succ (k + 4) 3
    rw [show k + 1 + 3 = k + 4 by omega]; omega

/-- Coefficientwise complex conjugation and Kramers operator `𝒥` on `Fin 4 → HomPoly5 k`. -/
def conjPoly5 (k : ℕ) (p : HomPoly5 k) : HomPoly5 k :=
  ⟨MvPolynomial.map (starRingEnd ℂ) p.1, by rw [MvPolynomial.mem_homogeneousSubmodule]; intro m hm; rw [MvPolynomial.coeff_map] at hm; exact ((MvPolynomial.mem_homogeneousSubmodule k p.1).mp p.2) (fun h => hm (by rw [h, map_zero]))⟩
def kramersPoly5 (k : ℕ) (ψ : Fin 4 → HomPoly5 k) : Fin 4 → HomPoly5 k := fun a => ∑ b : Fin 4, kramersMat a b • conjPoly5 k (ψ b)
private lemma conjPoly5_smul (k : ℕ) (c : ℂ) (p : HomPoly5 k) : conjPoly5 k (c • p) = star c • conjPoly5 k p := Subtype.ext (by ext m; simp [conjPoly5, MvPolynomial.coeff_map, MvPolynomial.coeff_smul])
private lemma pderivHom5_conjPoly5 (μ : Fin 5) (k : ℕ) (p : HomPoly5 (k + 1)) : pderivHom5 μ k (conjPoly5 (k + 1) p) = conjPoly5 k (pderivHom5 μ k p) :=
  Subtype.ext <| MvPolynomial.ext _ _ fun m => by simp [pderivHom5, conjPoly5, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map]
private lemma gammaOp_comm_kramers {m n : ℕ} (op : Fin 5 → (HomPoly5 m →ₗ[ℂ] HomPoly5 n))
    (hop : ∀ μ p, op μ (conjPoly5 m p) = conjPoly5 n (op μ p)) (ψ : Fin 4 → HomPoly5 m) (a : Fin 4) :
    (∑ μ : Fin 5, ∑ b : Fin 4, gamma5D μ a b • op μ (kramersPoly5 m ψ b)) = kramersPoly5 n (fun b => ∑ μ : Fin 5, ∑ c : Fin 4, gamma5D μ b c • op μ (ψ c)) a := by
  have hconj : ∀ b : Fin 4, conjPoly5 n (∑ μ : Fin 5, ∑ c : Fin 4, gamma5D μ b c • op μ (ψ c)) =
      ∑ μ : Fin 5, ∑ c : Fin 4, star (gamma5D μ b c) • conjPoly5 n (op μ (ψ c)) := fun b => Subtype.ext (by ext x; simp [conjPoly5, MvPolynomial.coeff_map, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul])
  calc ∑ μ : Fin 5, ∑ b : Fin 4, gamma5D μ a b • op μ (kramersPoly5 m ψ b)
      = ∑ μ : Fin 5, ∑ c : Fin 4, (gamma5D μ * kramersMat) a c • conjPoly5 n (op μ (ψ c)) := Finset.sum_congr rfl fun μ _ => by
          simp only [kramersPoly5, map_sum, map_smul, hop, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => by rw [← Finset.sum_smul, Matrix.mul_apply]
    _ = ∑ μ : Fin 5, ∑ c : Fin 4, (kramersMat * (gamma5D μ).map (starRingEnd ℂ)) a c • conjPoly5 n (op μ (ψ c)) := Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun c _ => by rw [kramersMat_comm_conj_gamma5D]
    _ = kramersPoly5 n (fun b => ∑ μ : Fin 5, ∑ c : Fin 4, gamma5D μ b c • op μ (ψ c)) a := by
          simp only [kramersPoly5, hconj, Finset.smul_sum, smul_smul]; conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ => ?_; conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_apply, Finset.sum_smul]; exact Finset.sum_congr rfl fun b _ => by simp only [Matrix.map_apply]; rfl
theorem dirac5D_comm_kramersPoly5 (k : ℕ) (ψ : Fin 4 → HomPoly5 k) : dirac5D k (kramersPoly5 k ψ) = kramersPoly5 (k - 1) (dirac5D k ψ) := by
  cases k with
  | zero => funext a; exact Subtype.ext (by simp [dirac5D, kramersPoly5, conjPoly5])
  | succ k => funext a; exact gammaOp_comm_kramers (fun μ => pderivHom5 μ k) (fun μ p => pderivHom5_conjPoly5 μ k p) ψ a
theorem kramersPoly5_mem_ker_dirac5D (k : ℕ) {ψ : Fin 4 → HomPoly5 k} (hψ : ψ ∈ LinearMap.ker (dirac5D k)) : kramersPoly5 k ψ ∈ LinearMap.ker (dirac5D k) := by
  rw [LinearMap.mem_ker] at hψ ⊢; rw [dirac5D_comm_kramersPoly5, hψ]; funext a; exact Subtype.ext (by simp [kramersPoly5, conjPoly5])
private def spinorCoordEquiv (k : ℕ) : (Fin 4 → HomPoly5 k) ≃ₗ[ℂ] (Fin 4 → { d // d ∈ deg5 k } → ℂ) := LinearEquiv.piCongrRight fun _ => homPoly5Equiv k
private lemma spinorCoordEquiv_kramers (k : ℕ) (ψ : Fin 4 → HomPoly5 k) : spinorCoordEquiv k (kramersPoly5 k ψ) = kramersOp (spinorCoordEquiv k ψ) := by
  ext a d; simp [spinorCoordEquiv, homPoly5Equiv, kramersPoly5, kramersOp, conjPoly5, MvPolynomial.coeff_smul, MvPolynomial.coeff_map]
theorem even_finrank_of_kramersPoly5_invariant (k : ℕ) (V : Submodule ℂ (Fin 4 → HomPoly5 k)) (hV : ∀ v ∈ V, kramersPoly5 k v ∈ V) : Even (Module.finrank ℂ V) := by
  rw [LinearEquiv.finrank_eq ((spinorCoordEquiv k).submoduleMap V)]; refine even_finrank_of_kramers_invariant _ ?_
  rintro _ ⟨v, hv, rfl⟩; exact ⟨kramersPoly5 k v, hV v hv, (spinorCoordEquiv_kramers k v).symm⟩
theorem kramers_pairs_ker_dirac5D (k : ℕ) : Even (Module.finrank ℂ (LinearMap.ker (dirac5D k))) ∧ Module.finrank ℂ (LinearMap.ker (dirac5D k)) = 2 * (2 * Nat.choose (k + 3) 3) :=
  ⟨even_finrank_of_kramersPoly5_invariant k _ fun _ h => kramersPoly5_mem_ker_dirac5D k h, by rw [finrank_ker_dirac5D]; ring⟩

/-! ## Part 3: Spherical Dirac Operator, Antipodal `Pin⁺` Quotient `ℝℙ⁴`, and Exact Abel `η`-Invariants -/

def mulXHom5 (μ : Fin 5) (k : ℕ) : HomPoly5 k →ₗ[ℂ] HomPoly5 (k + 1) where
  toFun p := ⟨MvPolynomial.X μ * p.1, by rw [show k + 1 = 1 + k by omega]; exact MvPolynomial.IsHomogeneous.mul (MvPolynomial.isHomogeneous_X ℂ μ) p.2⟩
  map_add' p q := Subtype.ext (mul_add _ p.1 q.1)
  map_smul' c p := Subtype.ext (mul_smul_comm c _ p.1)
def gammaRadial (k : ℕ) : (Fin 4 → HomPoly5 k) →ₗ[ℂ] (Fin 4 → HomPoly5 (k + 1)) where
  toFun ψ a := ∑ μ : Fin 5, ∑ b : Fin 4, gamma5D μ a b • mulXHom5 μ k (ψ b)
  map_add' _ _ := by ext; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c _ := by ext; simp [smul_comm c, Finset.smul_sum]
theorem gammaRadial_comm_kramersPoly5 (k : ℕ) (ψ : Fin 4 → HomPoly5 k) : gammaRadial k (kramersPoly5 k ψ) = kramersPoly5 (k + 1) (gammaRadial k ψ) :=
  funext fun a => gammaOp_comm_kramers (fun μ => mulXHom5 μ k) (fun μ p => Subtype.ext (by simp [mulXHom5, conjPoly5, map_mul, MvPolynomial.map_X])) ψ a
theorem gammaRadial_injective (k : ℕ) : Function.Injective (gammaRadial k) := by
  let rSq : MvPolynomial (Fin 5) ℂ := ∑ μ : Fin 5, (MvPolynomial.X μ) ^ 2
  have hrSq_ne : rSq ≠ 0 := fun h => by have h0 := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 5) 2)) h; simp [rSq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, Finsupp.single_eq_single_iff, Fin.sum_univ_five] at h0
  have hsq : ∀ (ψ : Fin 4 → HomPoly5 k) (a : Fin 4), (gammaRadial (k + 1) (gammaRadial k ψ) a).1 = rSq * (ψ a).1 := fun ψ a => by
    have hexp : (gammaRadial (k + 1) (gammaRadial k ψ) a).1 = ∑ μ : Fin 5, ∑ ν : Fin 5, ∑ c : Fin 4, (gamma5D μ * gamma5D ν) a c • (MvPolynomial.X μ * (MvPolynomial.X ν * (ψ c).1)) := by
      simp only [gammaRadial, mulXHom5, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun μ _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_; rw [← Finset.sum_smul, Matrix.mul_apply]
    rw [hexp, clifford_comp_eq_diag (fun μ ν c => MvPolynomial.X μ * (MvPolynomial.X ν * (ψ c).1)) (fun μ ν c => mul_left_comm _ _ _)]; simp [rSq, sq, Finset.sum_mul, mul_assoc]
  rw [injective_iff_map_eq_zero]; intro ψ hψ; funext a; exact Subtype.ext (by have h0 := hsq ψ a; rw [hψ, map_zero] at h0; exact (mul_eq_zero.mp h0.symm).resolve_left hrSq_ne)

private lemma homPoly5_val_eq_sum {k : ℕ} (p : HomPoly5 k) : p.1 = ∑ d : { d // d ∈ deg5 k }, (homPoly5Equiv k p d) • (homMonom5 d).1 := by
  have h : p.1 = (∑ d : { d // d ∈ deg5 k }, (homPoly5Equiv k p d) • homMonom5 d).1 := congrArg Subtype.val ((homPoly5Equiv k).left_inv p).symm
  simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h
private lemma pderiv_smul_eq (μ : Fin 5) (c : ℂ) (q : MvPolynomial (Fin 5) ℂ) : MvPolynomial.pderiv μ (c • q) = c • MvPolynomial.pderiv μ q := (MvPolynomial.pderiv μ).toLinearMap.map_smul c q
private lemma euler_identity_homPoly5 (k : ℕ) (p : HomPoly5 k) : ∑ μ : Fin 5, MvPolynomial.X μ * MvPolynomial.pderiv μ p.1 = (k : ℂ) • p.1 := by
  have hmon : ∀ d : { d // d ∈ deg5 k }, ∑ μ : Fin 5, MvPolynomial.X μ * MvPolynomial.pderiv μ (homMonom5 d).1 = (k : ℂ) • (homMonom5 d).1 := fun d => by
    have hterm : ∀ μ : Fin 5, MvPolynomial.X μ * MvPolynomial.pderiv μ (MvPolynomial.monomial (toM5 d.1) (1 : ℂ)) = (d.1 μ : ℂ) • MvPolynomial.monomial (toM5 d.1) 1 := fun μ => by
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, one_mul]
      by_cases h0 : d.1 μ = 0
      · simp [show toM5 d.1 μ = 0 from h0, h0]
      · rw [add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (by change 1 ≤ d.1 μ; omega)), MvPolynomial.smul_monomial, smul_eq_mul, mul_one]; rfl
    simp_rw [homMonom5, hterm, ← Finset.sum_smul]; congr 1; rw [Fin.sum_univ_five]; exact_mod_cast mem_deg5_iff.mp d.2
  conv_lhs => rw [homPoly5_val_eq_sum p]
  conv_rhs => rw [homPoly5_val_eq_sum p]
  simp only [map_sum, pderiv_smul_eq, Finset.mul_sum, mul_smul_comm, Finset.smul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => by rw [← Finset.smul_sum, hmon d, smul_comm]

private lemma dirac5D_gammaRadial (k : ℕ) (ψ : Fin 4 → HomPoly5 k) (hψ : ψ ∈ LinearMap.ker (dirac5D k)) : dirac5D (k + 1) (gammaRadial k ψ) = ((2 * k + 5 : ℕ) : ℂ) • ψ := by
  funext a; refine Subtype.ext ?_
  have hleib : ∀ (μ ν : Fin 5) (q : MvPolynomial (Fin 5) ℂ), MvPolynomial.pderiv μ (MvPolynomial.X ν * q) = (if μ = ν then q else 0) + MvPolynomial.X ν * MvPolynomial.pderiv μ q := fun μ ν q => by
    rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply]; by_cases h : μ = ν
    · subst h; simp [smul_eq_mul, add_comm]
    · simp [h, Ne.symm h, smul_eq_mul]
  have hD0 : ∀ b : Fin 4, ∑ μ : Fin 5, ∑ c : Fin 4, gamma5D μ b c • MvPolynomial.pderiv μ (ψ c).1 = 0 := fun b => by
    cases k with
    | zero =>
      refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun c _ => ?_
      have h0 : MvPolynomial.pderiv μ (ψ c).1 = 0 := by
        ext m; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]; refine mul_eq_zero_of_left ?_ _; by_contra hc
        have hdeg : (m + Finsupp.single μ 1).degree = 0 := by rw [← weight1_eq_deg5]; exact ((MvPolynomial.mem_homogeneousSubmodule 0 (ψ c).1).mp (ψ c).2) hc
        rw [deg_eq_sum5] at hdeg; fin_cases μ <;> simp at hdeg
      simp [h0]
    | succ k' => simpa [dirac5D, pderivHom5] using congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hψ) b)
  have h1 : (dirac5D (k + 1) (gammaRadial k ψ) a).1 = ∑ μ : Fin 5, ∑ ν : Fin 5, ∑ c : Fin 4, (gamma5D μ * gamma5D ν) a c • ((if μ = ν then (ψ c).1 else 0) + MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1) := by
    simp only [dirac5D, gammaRadial, pderivHom5, mulXHom5, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, pderiv_smul_eq, Finset.smul_sum, smul_smul, hleib]
    refine Finset.sum_congr rfl fun μ _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_; rw [← Finset.sum_smul, Matrix.mul_apply]
  have hanti : ∀ μ ν : Fin 5, gamma5D μ * gamma5D ν = (if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - gamma5D ν * gamma5D μ := fun μ ν => eq_sub_of_add_eq (gamma5D_anticomm μ ν)
  have hdiag : ∀ μ : Fin 5, gamma5D μ * gamma5D μ = 1 := fun μ => smul_right_injective (Matrix (Fin 4) (Fin 4) ℂ) (by norm_num : (2 : ℂ) ≠ 0) (by simpa [two_smul] using gamma5D_anticomm μ μ)
  rw [h1]; simp_rw [smul_add, Finset.sum_add_distrib]
  have hpart1 : ∑ μ : Fin 5, ∑ ν : Fin 5, ∑ c : Fin 4, (gamma5D μ * gamma5D ν) a c • (if μ = ν then (ψ c).1 else 0) = (5 : ℂ) • (ψ a).1 := by simp [hdiag, Matrix.one_apply, Finset.sum_const, Algebra.smul_def, map_ofNat]
  have hpart2 : ∑ μ : Fin 5, ∑ ν : Fin 5, ∑ c : Fin 4, (gamma5D μ * gamma5D ν) a c • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1) = (2 * k : ℂ) • (ψ a).1 := by
    have hsplit : ∑ μ : Fin 5, ∑ ν : Fin 5, ∑ c : Fin 4, (gamma5D μ * gamma5D ν) a c • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1) =
        (∑ μ : Fin 5, ∑ ν : Fin 5, ∑ c : Fin 4, (((if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) a c) • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1)) -
        (∑ μ : Fin 5, ∑ ν : Fin 5, ∑ c : Fin 4, (gamma5D ν * gamma5D μ) a c • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1)) := by
      simp_rw [← Finset.sum_sub_distrib, ← sub_smul]; exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun c _ => by rw [hanti μ ν, Matrix.sub_apply]
    have hA : ∑ μ : Fin 5, ∑ ν : Fin 5, ∑ c : Fin 4, (((if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) a c) • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1) = (2 * k : ℂ) • (ψ a).1 := by
      simp_rw [show ∀ μ ν : Fin 5, ∑ c : Fin 4, (((if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) a c) • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1) = (if μ = ν then (2 : ℂ) else 0) • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ a).1) from fun μ ν => by simp [Matrix.one_apply, mul_ite, ite_smul], ite_smul, zero_smul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rw [← Finset.smul_sum, euler_identity_homPoly5, smul_smul]
    have hB : ∑ μ : Fin 5, ∑ ν : Fin 5, ∑ c : Fin 4, (gamma5D ν * gamma5D μ) a c • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1) = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun ν _ => ?_
      rw [show ∑ μ : Fin 5, ∑ c : Fin 4, (gamma5D ν * gamma5D μ) a c • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1) = ∑ b : Fin 4, gamma5D ν a b • (MvPolynomial.X ν * ∑ μ : Fin 5, ∑ c : Fin 4, gamma5D μ b c • MvPolynomial.pderiv μ (ψ c).1) by
        symm; simp_rw [Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_; rw [← Finset.sum_smul, Matrix.mul_apply]]
      simp_rw [hD0, mul_zero, smul_zero, Finset.sum_const_zero]
    rw [hsplit, hA, hB, sub_zero]
  rw [hpart1, hpart2, ← add_smul]; change _ = (((2 * k + 5 : ℕ) : ℂ) • (ψ a).1); congr 1; push_cast; ring

/-- Algebraic spherical Dirac operator `D_{S⁴} = (m + 2) I - γ_r D` on `P_m(ℝ⁵) ⊗ ℂ⁴`. -/
def sphericalDirac : (m : ℕ) → (Fin 4 → HomPoly5 m) →ₗ[ℂ] (Fin 4 → HomPoly5 m)
  | 0 => (2 : ℂ) • LinearMap.id
  | m + 1 => (((m + 1 + 2 : ℕ) : ℂ) • LinearMap.id) - (gammaRadial m).comp (dirac5D (m + 1))
theorem sphericalDirac_on_ker (k : ℕ) {ψ : Fin 4 → HomPoly5 k} (hψ : ψ ∈ LinearMap.ker (dirac5D k)) : sphericalDirac k ψ = ((k + 2 : ℕ) : ℂ) • ψ := by cases k <;> simp [sphericalDirac, LinearMap.mem_ker.mp hψ]
theorem sphericalDirac_on_gammaRadial_ker (k : ℕ) {ψ : Fin 4 → HomPoly5 k} (hψ : ψ ∈ LinearMap.ker (dirac5D k)) : sphericalDirac (k + 1) (gammaRadial k ψ) = -(((k + 2 : ℕ) : ℂ)) • gammaRadial k ψ := by
  simp only [sphericalDirac, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply, dirac5D_gammaRadial k ψ hψ, map_smul, ← sub_smul]; congr 1; push_cast; ring
theorem sphericalDirac_comm_kramersPoly5 (m : ℕ) (ψ : Fin 4 → HomPoly5 m) : sphericalDirac m (kramersPoly5 m ψ) = kramersPoly5 m (sphericalDirac m ψ) := by
  have hk_sub : ∀ φ₁ φ₂ : Fin 4 → HomPoly5 m, kramersPoly5 m (φ₁ - φ₂) = kramersPoly5 m φ₁ - kramersPoly5 m φ₂ := fun φ₁ φ₂ => by funext a; exact Subtype.ext (by simp [kramersPoly5, conjPoly5, map_sub, smul_sub, Finset.sum_sub_distrib])
  have hk_nat : ∀ (n : ℕ) (φ : Fin 4 → HomPoly5 m), kramersPoly5 m ((n : ℂ) • φ) = (n : ℂ) • kramersPoly5 m φ := fun n φ => by funext a; simp only [kramersPoly5, Pi.smul_apply, conjPoly5_smul, star_natCast, Finset.smul_sum, smul_smul, mul_comm]
  cases m with
  | zero => simpa [sphericalDirac] using (hk_nat 2 ψ).symm
  | succ m =>
    simp only [sphericalDirac, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply, hk_sub, hk_nat, dirac5D_comm_kramersPoly5]
    exact congrArg (((m + 1 + 2 : ℕ) : ℂ) • kramersPoly5 (m + 1) ψ - ·) (gammaRadial_comm_kramersPoly5 m (dirac5D (m + 1) ψ))

/-- Antipodal pullback `x ↦ -x` and the two `Pin⁺` lifts `P̃_±(φ)(x) = ±φ(-x)` (`true` = `P̃_+`, `false` = `P̃_-`). -/
private def antipodalAlgHom : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] MvPolynomial (Fin 5) ℂ := MvPolynomial.aeval (fun μ : Fin 5 => -(MvPolynomial.X μ))
private lemma antipodalAlgHom_on_homPoly5 (k : ℕ) (p : HomPoly5 k) : antipodalAlgHom p.1 = ((-1 : ℂ) ^ k) • p.1 := by
  have hmon : ∀ d : { d // d ∈ deg5 k }, antipodalAlgHom (homMonom5 d).1 = ((-1 : ℂ) ^ k) • (homMonom5 d).1 := fun d => by
    change antipodalAlgHom (MvPolynomial.monomial (toM5 d.1) 1) = ((-1 : ℂ) ^ k) • MvPolynomial.monomial (toM5 d.1) 1
    rw [antipodalAlgHom, MvPolynomial.aeval_monomial, map_one, one_mul, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
    simp_rw [show ∀ μ : Fin 5, (-(MvPolynomial.X μ : MvPolynomial (Fin 5) ℂ)) ^ (toM5 d.1 μ) = MvPolynomial.C ((-1 : ℂ) ^ (toM5 d.1 μ)) * (MvPolynomial.X μ) ^ (toM5 d.1 μ) from fun μ => by rw [neg_pow, map_pow, map_neg, map_one]]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    congr 3; rw [← Finsupp.degree_apply, deg_eq_sum5]; exact mem_deg5_iff.mp d.2
  conv_lhs => rw [homPoly5_val_eq_sum p]
  conv_rhs => rw [homPoly5_val_eq_sum p]
  simp only [map_sum, map_smul, hmon, Finset.smul_sum]; exact Finset.sum_congr rfl fun d _ => smul_comm _ _ _
def antipodalPoly5 (k : ℕ) : (Fin 4 → HomPoly5 k) →ₗ[ℂ] (Fin 4 → HomPoly5 k) where
  toFun ψ a := ⟨antipodalAlgHom (ψ a).1, by rw [antipodalAlgHom_on_homPoly5]; exact Submodule.smul_mem _ _ (ψ a).2⟩
  map_add' _ _ := by ext; simp [map_add]
  map_smul' _ _ := by ext; simp [map_smul]
theorem antipodalPoly5_eq_smul (k : ℕ) : antipodalPoly5 k = ((-1 : ℂ) ^ k) • LinearMap.id := LinearMap.ext fun ψ => funext fun a => Subtype.ext (antipodalAlgHom_on_homPoly5 k (ψ a))
def pinPlusLift (s : Bool) (k : ℕ) : (Fin 4 → HomPoly5 k) →ₗ[ℂ] (Fin 4 → HomPoly5 k) := (if s then (1 : ℂ) else -1) • antipodalPoly5 k
theorem pinPlusLift_sq (s : Bool) (k : ℕ) : (pinPlusLift s k).comp (pinPlusLift s k) = LinearMap.id :=
  LinearMap.ext fun ψ => funext fun a => by
    simp only [pinPlusLift, antipodalPoly5_eq_smul, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
    rw [show ((if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ k) * ((if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ k) = 1 by cases s <;> simp [← mul_pow], one_smul]
theorem pinPlusLift_comm_kramersPoly5 (s : Bool) (k : ℕ) (ψ : Fin 4 → HomPoly5 k) : pinPlusLift s k (kramersPoly5 k ψ) = kramersPoly5 k (pinPlusLift s k ψ) := by
  funext a; simp only [pinPlusLift, antipodalPoly5_eq_smul, LinearMap.smul_apply, LinearMap.id_apply, kramersPoly5, Pi.smul_apply, conjPoly5_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ => ?_; rw [show star ((if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ k) = (if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ k by cases s <;> simp]; congr 1; ring

/-- Surviving `+(k + 2)` and `-(k + 2)` Dirac eigenspaces on `ℝℙ⁴ = S⁴ / ℤ₂` under `P̃_±`. -/
def posSurviving (s : Bool) (k : ℕ) : Submodule ℂ (Fin 4 → HomPoly5 k) := LinearMap.ker (dirac5D k) ⊓ LinearMap.ker (pinPlusLift s k - LinearMap.id)
def negSurviving (s : Bool) (k : ℕ) : Submodule ℂ (Fin 4 → HomPoly5 (k + 1)) := (LinearMap.ker (dirac5D k)).map (gammaRadial k) ⊓ LinearMap.ker (pinPlusLift s (k + 1) - LinearMap.id)
private lemma ker_pinPlusLift_sub_id (s : Bool) (m : ℕ) : LinearMap.ker (pinPlusLift s m - LinearMap.id) = if s = decide (Even m) then ⊤ else ⊥ := by
  have hc : pinPlusLift s m - LinearMap.id = (((if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ m - 1)) • LinearMap.id :=
    LinearMap.ext fun ψ => funext fun a => by cases s <;> simp [pinPlusLift, antipodalPoly5_eq_smul, sub_smul, smul_smul]
  rw [hc]; rcases Nat.even_or_odd m with he | ho
  · cases s <;> simp [he, he.neg_one_pow, LinearMap.ker_smul _ _ (by norm_num : (-1 - 1 : ℂ) ≠ 0)]
  · have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr ho
    cases s <;> simp [hnot, ho.neg_one_pow, LinearMap.ker_smul _ _ (by norm_num : (-1 - 1 : ℂ) ≠ 0)]
theorem finrank_posSurviving (s : Bool) (k : ℕ) : Module.finrank ℂ (posSurviving s k) = if s = decide (Even k) then 4 * Nat.choose (k + 3) 3 else 0 := by
  rw [posSurviving, ker_pinPlusLift_sub_id]; by_cases h : s = decide (Even k)
  · rw [if_pos h, if_pos h, inf_top_eq, finrank_ker_dirac5D]
  · rw [if_neg h, if_neg h, inf_bot_eq, finrank_bot]
theorem finrank_negSurviving (s : Bool) (k : ℕ) : Module.finrank ℂ (negSurviving s k) = if s = decide (Even (k + 1)) then 4 * Nat.choose (k + 3) 3 else 0 := by
  have hmap : Module.finrank ℂ ((LinearMap.ker (dirac5D k)).map (gammaRadial k)) = 4 * Nat.choose (k + 3) 3 := by
    rw [← finrank_ker_dirac5D k, show (LinearMap.ker (dirac5D k)).map (gammaRadial k) = LinearMap.range ((gammaRadial k).comp (LinearMap.ker (dirac5D k)).subtype) by rw [LinearMap.range_comp, Submodule.range_subtype]]
    exact LinearEquiv.finrank_eq (LinearEquiv.ofInjective ((gammaRadial k).comp (LinearMap.ker (dirac5D k)).subtype) ((gammaRadial_injective k).comp (LinearMap.ker (dirac5D k)).injective_subtype)).symm
  rw [negSurviving, ker_pinPlusLift_sub_id]; by_cases h : s = decide (Even (k + 1))
  · rw [if_pos h, if_pos h, inf_top_eq, hmap]
  · rw [if_neg h, if_neg h, inf_bot_eq, finrank_bot]
theorem even_finrank_rp4_surviving (s : Bool) (k : ℕ) : Even (Module.finrank ℂ (posSurviving s k)) ∧ Even (Module.finrank ℂ (negSurviving s k)) := by
  have hker_inv : ∀ m (ψ : Fin 4 → HomPoly5 m), ψ ∈ LinearMap.ker (pinPlusLift s m - LinearMap.id) → kramersPoly5 m ψ ∈ LinearMap.ker (pinPlusLift s m - LinearMap.id) := fun m ψ hψ => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hψ ⊢; rw [pinPlusLift_comm_kramersPoly5, hψ]
  refine ⟨even_finrank_of_kramersPoly5_invariant k _ fun v hv => ⟨kramersPoly5_mem_ker_dirac5D k hv.1, hker_inv k v hv.2⟩,
          even_finrank_of_kramersPoly5_invariant (k + 1) _ fun v hv => ⟨?_, hker_inv (k + 1) v hv.2⟩⟩
  rcases hv.1 with ⟨ψ, hψ, rfl⟩; exact ⟨kramersPoly5 k ψ, kramersPoly5_mem_ker_dirac5D k hψ, gammaRadial_comm_kramersPoly5 k ψ⟩

/-- Exact signed complex and Kramers-halved (`Pin⁺`) spectral asymmetries and Abel `η`-invariants on `ℝℙ⁴`. -/
def rp4ComplexAsym (s : Bool) (k : ℕ) : ℂ := (Module.finrank ℂ (posSurviving s k) : ℂ) - (Module.finrank ℂ (negSurviving s k) : ℂ)
def rp4PinPlusAsym (s : Bool) (k : ℕ) : ℂ := ((Module.finrank ℂ (posSurviving s k) / 2 : ℕ) : ℂ) - ((Module.finrank ℂ (negSurviving s k) / 2 : ℕ) : ℂ)
theorem rp4PinPlusAsym_eq_half (s : Bool) (k : ℕ) : rp4PinPlusAsym s k = rp4ComplexAsym s k / 2 := by
  obtain ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ := even_finrank_rp4_surviving s k
  rw [rp4PinPlusAsym, rp4ComplexAsym, hm₁, hm₂, show (m₁ + m₁) / 2 = m₁ by omega, show (m₂ + m₂) / 2 = m₂ by omega]; push_cast; ring
theorem rp4ComplexAsym_eq (s : Bool) (k : ℕ) : rp4ComplexAsym s k = (if s then (1 : ℂ) else -1) * ((-1 : ℂ) ^ k) * (4 * Nat.choose (k + 3) 3 : ℂ) := by
  rw [rp4ComplexAsym, finrank_posSurviving, finrank_negSurviving]; rcases Nat.even_or_odd k with he | ho
  · have ho1 : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr (he.add_odd odd_one); cases s <;> simp [he, ho1, he.neg_one_pow]
  · have hnot : ¬ Even k := Nat.not_even_iff_odd.mpr ho; have he1 : Even (k + 1) := ho.add_odd odd_one; cases s <;> simp [hnot, he1, ho.neg_one_pow]
theorem rp4PinPlusAsym_eq (s : Bool) (k : ℕ) : rp4PinPlusAsym s k = (if s then (1 : ℂ) else -1) * ((-1 : ℂ) ^ k) * (2 * Nat.choose (k + 3) 3 : ℂ) := by rw [rp4PinPlusAsym_eq_half, rp4ComplexAsym_eq]; ring
theorem hasSum_rp4ComplexAsym (s : Bool) {t : ℝ} (ht : |t| < 1) : HasSum (fun k : ℕ => rp4ComplexAsym s k * (t : ℂ) ^ k) ((if s then (4 : ℂ) else -4) / (1 + (t : ℂ)) ^ 4) := by
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one 3 (show ‖-(t : ℂ)‖ < 1 by simpa [norm_neg, Complex.norm_real] using ht)).mul_left (if s then (4 : ℂ) else -4)
  rwa [show (fun k : ℕ => (if s then (4 : ℂ) else -4) * (↑((k + 3).choose 3) * (-(t : ℂ)) ^ k)) = fun k : ℕ => rp4ComplexAsym s k * (t : ℂ) ^ k from funext fun k => by rw [rp4ComplexAsym_eq, neg_pow]; cases s <;> simp <;> ring,
       show (if s then (4 : ℂ) else -4) * (1 / (1 - -(t : ℂ)) ^ (3 + 1)) = (if s then (4 : ℂ) else -4) / (1 + (t : ℂ)) ^ 4 by rw [sub_neg_eq_add]; ring] at hs
theorem hasSum_rp4PinPlusAsym (s : Bool) {t : ℝ} (ht : |t| < 1) : HasSum (fun k : ℕ => rp4PinPlusAsym s k * (t : ℂ) ^ k) ((if s then (2 : ℂ) else -2) / (1 + (t : ℂ)) ^ 4) := by
  have hs := (hasSum_rp4ComplexAsym s ht).mul_right ((2 : ℂ)⁻¹)
  rwa [show (fun k : ℕ => rp4ComplexAsym s k * (t : ℂ) ^ k * (2 : ℂ)⁻¹) = fun k : ℕ => rp4PinPlusAsym s k * (t : ℂ) ^ k from funext fun k => by rw [rp4PinPlusAsym_eq_half]; ring,
       show (if s then (4 : ℂ) else -4) / (1 + (t : ℂ)) ^ 4 * (2 : ℂ)⁻¹ = (if s then (2 : ℂ) else -2) / (1 + (t : ℂ)) ^ 4 by cases s <;> simp <;> ring] at hs
theorem hasSum_rp4PinPlusAsym_eig (s : Bool) {t : ℝ} (ht : |t| < 1) : HasSum (fun k : ℕ => rp4PinPlusAsym s k * (t : ℂ) ^ (k + 2)) ((if s then (2 : ℂ) else -2) * (t : ℂ) ^ 2 / (1 + (t : ℂ)) ^ 4) := by
  have hs := (hasSum_rp4PinPlusAsym s ht).mul_right ((t : ℂ) ^ 2)
  rwa [show (fun k : ℕ => rp4PinPlusAsym s k * (t : ℂ) ^ k * (t : ℂ) ^ 2) = fun k : ℕ => rp4PinPlusAsym s k * (t : ℂ) ^ (k + 2) from funext fun k => by rw [pow_add, mul_assoc],
       show (if s then (2 : ℂ) else -2) / (1 + (t : ℂ)) ^ 4 * (t : ℂ) ^ 2 = (if s then (2 : ℂ) else -2) * (t : ℂ) ^ 2 / (1 + (t : ℂ)) ^ 4 by ring] at hs
private lemma tendsto_rp4_abel (f : ℕ → ℂ) (c : ℂ) (hsum : ∀ {t : ℝ}, |t| < 1 → HasSum (fun k : ℕ => f k * (t : ℂ) ^ k) (c / (1 + (t : ℂ)) ^ 4)) :
    Tendsto (fun t : ℝ => ∑' k : ℕ, f k * (t : ℂ) ^ k) (nhdsWithin 1 (Set.Iio 1)) (nhds (c / 16)) ∧
    Tendsto (fun t : ℝ => ∑' k : ℕ, f k * (t : ℂ) ^ (k + 2)) (nhdsWithin 1 (Set.Iio 1)) (nhds (c / 16)) := by
  have hioo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := by rw [show Set.Ioo (0 : ℝ) 1 = Set.Iio 1 ∩ Set.Ioi 0 by ext x; simp [and_comm]]; exact inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds zero_lt_one)
  have hbase : Tendsto (fun t : ℝ => c / (1 + (t : ℂ)) ^ 4) (nhdsWithin 1 (Set.Iio 1)) (nhds (c / 16)) := by
    have hcont : ContinuousAt (fun t : ℝ => c / (1 + (t : ℂ)) ^ 4) 1 := continuousAt_const.div ((continuousAt_const.add Complex.continuous_ofReal.continuousAt).pow 4) (by norm_num)
    simpa [show (1 + (1 : ℂ)) ^ 4 = 16 by norm_num] using hcont.continuousWithinAt.tendsto
  refine ⟨hbase.congr' (by filter_upwards [hioo] with t ⟨ht0, ht1⟩; exact (hsum (abs_lt.mpr ⟨by linarith, ht1⟩)).tsum_eq.symm), ?_⟩
  have hmul : Tendsto (fun t : ℝ => (c / (1 + (t : ℂ)) ^ 4) * (t : ℂ) ^ 2) (nhdsWithin 1 (Set.Iio 1)) (nhds (c / 16)) := by simpa using hbase.mul ((Complex.continuous_ofReal.continuousAt.pow 2).continuousWithinAt.tendsto)
  exact hmul.congr' (by filter_upwards [hioo] with t ⟨ht0, ht1⟩; have hs := (hsum (abs_lt.mpr ⟨by linarith, ht1⟩)).mul_right ((t : ℂ) ^ 2); rw [show (fun k : ℕ => f k * (t : ℂ) ^ k * (t : ℂ) ^ 2) = fun k : ℕ => f k * (t : ℂ) ^ (k + 2) from funext fun k => by rw [pow_add, mul_assoc]] at hs; exact hs.tsum_eq.symm)
theorem rp4_complex_eta_abel_limit (s : Bool) :
    Tendsto (fun t : ℝ => ∑' k : ℕ, rp4ComplexAsym s k * (t : ℂ) ^ k) (nhdsWithin 1 (Set.Iio 1)) (nhds (if s then (1 / 4 : ℂ) else -(1 / 4 : ℂ))) ∧
    Tendsto (fun t : ℝ => ∑' k : ℕ, rp4ComplexAsym s k * (t : ℂ) ^ (k + 2)) (nhdsWithin 1 (Set.Iio 1)) (nhds (if s then (1 / 4 : ℂ) else -(1 / 4 : ℂ))) := by
  simpa [show (if s then (4 : ℂ) else -4) / 16 = (if s then (1 / 4 : ℂ) else -(1 / 4 : ℂ)) by cases s <;> norm_num] using tendsto_rp4_abel (rp4ComplexAsym s) (if s then (4 : ℂ) else -4) (fun ht => hasSum_rp4ComplexAsym s ht)
theorem rp4_pinPlus_eta_abel_limit (s : Bool) :
    Tendsto (fun t : ℝ => ∑' k : ℕ, rp4PinPlusAsym s k * (t : ℂ) ^ k) (nhdsWithin 1 (Set.Iio 1)) (nhds (if s then (1 / 8 : ℂ) else -(1 / 8 : ℂ))) ∧
    Tendsto (fun t : ℝ => ∑' k : ℕ, rp4PinPlusAsym s k * (t : ℂ) ^ (k + 2)) (nhdsWithin 1 (Set.Iio 1)) (nhds (if s then (1 / 8 : ℂ) else -(1 / 8 : ℂ))) := by
  simpa [show (if s then (2 : ℂ) else -2) / 16 = (if s then (1 / 8 : ℂ) else -(1 / 8 : ℂ)) by cases s <;> norm_num] using tendsto_rp4_abel (rp4PinPlusAsym s) (if s then (2 : ℂ) else -2) (fun ht => hasSum_rp4PinPlusAsym s ht)

/-! ## Part 4: Dai–Freed / Witten `ℤ₁₆` Phase Periodicity on `ℝℙ⁴` & Master Theorem -/

/-- Kramers-halved `Pin⁺` `η`-invariant on `ℝℙ⁴` (`P̃_+`), defined directly as the Abel limit `t → 1⁻`. -/
def etaPinPlusRP4 : ℂ :=
  limUnder (nhdsWithin (1 : ℝ) (Set.Iio 1)) (fun t : ℝ => ∑' k : ℕ, rp4PinPlusAsym true k * (t : ℂ) ^ (k + 2))
theorem etaPinPlusRP4_eq : etaPinPlusRP4 = 1 / 8 := by
  have : (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (show (1 : ℝ) ∈ closure (Set.Iio (1 : ℝ)) by rw [closure_Iio]; exact le_refl (1 : ℝ))
  simpa [etaPinPlusRP4] using (rp4_pinPlus_eta_abel_limit true).2.limUnder_eq
theorem tendsto_etaPinPlusRP4 :
    Tendsto (fun t : ℝ => ∑' k : ℕ, rp4PinPlusAsym true k * (t : ℂ) ^ (k + 2)) (nhdsWithin 1 (Set.Iio 1)) (nhds etaPinPlusRP4) := by
  rw [etaPinPlusRP4_eq]; simpa using (rp4_pinPlus_eta_abel_limit true).2
/-- Dai–Freed / Witten partition-function phase `exp(2πi N (η_{Pin⁺} / 2))` of `N` Majorana fermions on `ℝℙ⁴`. -/
def rp4PinPlusDaiFreedPhase (N : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (etaPinPlusRP4 / 2)))
/-- Exact `ℤ₁₆` phase triviality criterion (`rp4PinPlusDaiFreedPhase N = 1 ↔ 16 ∣ N`) from `etaPinPlusRP4 = 1/8`. -/
theorem rp4_pinPlus_z16_anomaly_iff (N : ℤ) : rp4PinPlusDaiFreedPhase N = 1 ↔ (16 : ℤ) ∣ N := by
  rw [rp4PinPlusDaiFreedPhase, etaPinPlusRP4_eq, Complex.exp_eq_one_iff]
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  constructor
  · rintro ⟨k, hk⟩; have hq : (N : ℂ) * ((1 / 8 : ℂ) / 2) = (k : ℂ) := mul_right_cancel₀ h2piI (by linear_combination hk)
    exact ⟨k, Int.cast_injective (show (N : ℂ) = ((16 * k : ℤ) : ℂ) by push_cast; linear_combination 16 * hq)⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩
theorem rp4_pinPlus_order_16_lower_bound : (∀ N : ℤ, 1 ≤ N → N < 16 → rp4PinPlusDaiFreedPhase N ≠ 1) ∧ rp4PinPlusDaiFreedPhase 16 = 1 :=
  ⟨fun N h1 h16 h => by obtain ⟨k, hk⟩ := (rp4_pinPlus_z16_anomaly_iff N).mp h; omega, (rp4_pinPlus_z16_anomaly_iff 16).mpr (dvd_refl 16)⟩
/-- Master theorem bundling `Cl(5)`, quaternionic Kramers doubling, `S⁴` harmonic spinor multiplicities,
`ℝℙ⁴` Abel `η`-invariants `±1/4` (complex) and `±1/8` (`Pin⁺`), `etaPinPlusRP4 = 1/8`, and exact order-16
Dai–Freed phase periodicity (bordism invariance of the phase on `Ω₄^{Pin⁺}` is from the literature). -/
theorem rp4_pin_plus_dirac_eta_z16_master :
    (∀ μ ν : Fin 5, gamma5D μ * gamma5D ν + gamma5D ν * gamma5D μ = (if μ = ν then (2 : ℂ) else 0) • 1) ∧
    (kramersMat * kramersMat = -1 ∧ ∀ μ : Fin 5, kramersMat * (gamma5D μ).map (starRingEnd ℂ) = gamma5D μ * kramersMat) ∧
    (∀ k : ℕ, Module.finrank ℂ (LinearMap.ker (dirac5D k)) = 4 * Nat.choose (k + 3) 3 ∧ Even (Module.finrank ℂ (LinearMap.ker (dirac5D k)))) ∧
    (∀ s : Bool, Tendsto (fun t : ℝ => ∑' k : ℕ, rp4ComplexAsym s k * (t : ℂ) ^ (k + 2)) (nhdsWithin 1 (Set.Iio 1)) (nhds (if s then (1 / 4 : ℂ) else -(1 / 4 : ℂ))) ∧
      Tendsto (fun t : ℝ => ∑' k : ℕ, rp4PinPlusAsym s k * (t : ℂ) ^ (k + 2)) (nhdsWithin 1 (Set.Iio 1)) (nhds (if s then (1 / 8 : ℂ) else -(1 / 8 : ℂ)))) ∧
    (etaPinPlusRP4 = 1 / 8 ∧ (∀ N : ℤ, rp4PinPlusDaiFreedPhase N = 1 ↔ (16 : ℤ) ∣ N) ∧ (∀ N : ℤ, 1 ≤ N → N < 16 → rp4PinPlusDaiFreedPhase N ≠ 1) ∧ rp4PinPlusDaiFreedPhase 16 = 1) :=
  ⟨gamma5D_anticomm, ⟨kramersMat_sq, kramersMat_comm_conj_gamma5D⟩, fun k => ⟨finrank_ker_dirac5D k, (kramers_pairs_ker_dirac5D k).1⟩,
   fun s => ⟨(rp4_complex_eta_abel_limit s).2, (rp4_pinPlus_eta_abel_limit s).2⟩, ⟨etaPinPlusRP4_eq, rp4_pinPlus_z16_anomaly_iff, rp4_pinPlus_order_16_lower_bound.1, rp4_pinPlus_order_16_lower_bound.2⟩⟩

/-! ### Sanity Checks -/
example : Module.finrank ℂ (LinearMap.ker (dirac5D 0)) = 4 ∧ Module.finrank ℂ (LinearMap.ker (dirac5D 1)) = 16 ∧
    Module.finrank ℂ (LinearMap.ker (dirac5D 2)) = 40 ∧ rp4PinPlusAsym true 0 = 2 ∧ rp4PinPlusAsym true 1 = -8 ∧
    rp4PinPlusAsym true 2 = 20 ∧ rp4PinPlusDaiFreedPhase 8 = -1 ∧ rp4PinPlusDaiFreedPhase 16 = 1 := by
  refine ⟨by rw [finrank_ker_dirac5D]; decide, by rw [finrank_ker_dirac5D]; decide, by rw [finrank_ker_dirac5D]; decide,
    by rw [rp4PinPlusAsym_eq]; norm_num [Nat.choose], by rw [rp4PinPlusAsym_eq]; norm_num [Nat.choose], by rw [rp4PinPlusAsym_eq]; norm_num [Nat.choose],
    by rw [rp4PinPlusDaiFreedPhase, etaPinPlusRP4_eq, show (2 : ℂ) * Real.pi * Complex.I * ((8 : ℤ) * ((1 / 8 : ℂ) / 2)) = Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I],
    rp4_pinPlus_order_16_lower_bound.2⟩

end EverythingIsALie.Topology.RP4PinPlusDiracEta
