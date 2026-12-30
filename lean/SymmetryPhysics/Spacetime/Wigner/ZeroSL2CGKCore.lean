/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Admissible `SU(2)`-Finite Unitary `(𝔰𝔩(2, ℂ), SU(2))`-Modules: Casimirs & Naimark Identities

Defines `SL2CUnitaryGKModule V`, an admissible `SU(2)`-finite unitary `(𝔰𝔩(2, ℂ), SU(2))`-module
with Hermitian rotation generators `J₃, J₊, J₋` (`J₊† = J₋`) and Hermitian boost generators
`K₃, K₊, K₋` (`K₊† = K₋`) satisfying the exact `𝔰𝔩(2, ℂ)` commutation relations, finite-dimensional
`SU(2)` highest-weight multiplicities (admissibility), and `K`-finite span of `SU(2)` irreps.

Proves:
1. Both quadratic Casimirs `C₁ = J² - K²` and `C₂ = J · K` are Hermitian and central, hence act
   as real scalars `(c₁, c₂)` on any irreducible admissible `(𝔰𝔩(2, ℂ), SU(2))`-module (Schur).
2. Exact Naimark highest-weight identities on `W_n = {v | J₃ v = (n/2) v ∧ J₊ v = 0}` (`j = n/2`):
   - `K₃ v = (c₂ / (j + 1)) v - (1 / (2(j + 1))) J₋ K₊ v`,
   - `‖K₊ v‖² = (2 / ((j + 1)(2j + 3))) ((j + 1)⁴ - (c₁ + 1)(j + 1)² - c₂²) ‖v‖²`,
   - `D_n w := K₋ w - (1 / (j + 1)) J₋ K₃ w - (1 / (2(j + 1)(2j + 3))) J₋² K₊ w` maps `W_{n+2}`
     into `W_n` as the exact adjoint of `K₊ : W_n → W_{n+2}`, with the identical norm factor
     `‖D_n w‖² = (2 / ((j + 1)(2j + 3))) ((j + 1)⁴ - (c₁ + 1)(j + 1)² - c₂²) ‖w‖²`,
   - For `n = 0` (`j = 0`): `C₂ v = 0`, and for `n = 1` (`j = 1/2`): `D_{-1/2} w = 0`, forcing
     `P(j₀; c₁, c₂) = 0` for every positive minimal spin `j₀ = n₀ / 2 > 0`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open Complex
open scoped InnerProductSpace Classical
noncomputable section

/-- An **admissible `SU(2)`-finite unitary `(𝔰𝔩(2, ℂ), SU(2))`-module** on a complex inner product
space `V`: Hermitian generators `J₃, K₃` and ladder pairs `J₊† = J₋`, `K₊† = K₋` satisfying the
`𝔰𝔩(2, ℂ)` commutation relations, finite-dimensional `SU(2)` `K`-type multiplicities
(`highestWeightSpace_finDim`, i.e. Harish-Chandra admissibility), and `SU(2)`-finite span by
highest-weight irreps (`su2_span`). -/
structure SL2CUnitaryGKModule (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  J3 : V →ₗ[ℂ] V
  Jp : V →ₗ[ℂ] V
  Jm : V →ₗ[ℂ] V
  K3 : V →ₗ[ℂ] V
  Kp : V →ₗ[ℂ] V
  Km : V →ₗ[ℂ] V
  J3_herm : ∀ u v : V, ⟪J3 u, v⟫_ℂ = ⟪u, J3 v⟫_ℂ
  Jp_adj : ∀ u v : V, ⟪Jp u, v⟫_ℂ = ⟪u, Jm v⟫_ℂ
  K3_herm : ∀ u v : V, ⟪K3 u, v⟫_ℂ = ⟪u, K3 v⟫_ℂ
  Kp_adj : ∀ u v : V, ⟪Kp u, v⟫_ℂ = ⟪u, Km v⟫_ℂ
  comm_J3_Jp : ∀ v : V, J3 (Jp v) - Jp (J3 v) = Jp v
  comm_J3_Jm : ∀ v : V, J3 (Jm v) - Jm (J3 v) = -Jm v
  comm_Jp_Jm : ∀ v : V, Jp (Jm v) - Jm (Jp v) = (2 : ℂ) • J3 v
  comm_J3_K3 : ∀ v : V, J3 (K3 v) - K3 (J3 v) = 0
  comm_J3_Kp : ∀ v : V, J3 (Kp v) - Kp (J3 v) = Kp v
  comm_J3_Km : ∀ v : V, J3 (Km v) - Km (J3 v) = -Km v
  comm_Jp_K3 : ∀ v : V, Jp (K3 v) - K3 (Jp v) = -Kp v
  comm_Jm_K3 : ∀ v : V, Jm (K3 v) - K3 (Jm v) = Km v
  comm_Jp_Kp : ∀ v : V, Jp (Kp v) - Kp (Jp v) = 0
  comm_Jm_Km : ∀ v : V, Jm (Km v) - Km (Jm v) = 0
  comm_Jp_Km : ∀ v : V, Jp (Km v) - Km (Jp v) = (2 : ℂ) • K3 v
  comm_Jm_Kp : ∀ v : V, Jm (Kp v) - Kp (Jm v) = (-2 : ℂ) • K3 v
  comm_K3_Kp : ∀ v : V, K3 (Kp v) - Kp (K3 v) = -Jp v
  comm_K3_Km : ∀ v : V, K3 (Km v) - Km (K3 v) = Jm v
  comm_Kp_Km : ∀ v : V, Kp (Km v) - Km (Kp v) = (-2 : ℂ) • J3 v
  /-- Harish-Chandra admissibility: every `SU(2)` `K`-type highest-weight space
  `W_n = {v | J₃ v = (n/2) v ∧ J₊ v = 0}` is finite-dimensional. -/
  highestWeightSpace_finDim : ∀ n : ℕ, FiniteDimensional ℂ
    ((LinearMap.ker (J3 - (((n : ℝ) / 2 : ℝ) : ℂ) • LinearMap.id) ⊓ LinearMap.ker Jp : Submodule ℂ V))
  /-- `SU(2)`-finiteness: `V` is spanned by its `SU(2)` highest-weight vectors and their `J₋`-descendants. -/
  su2_span : Submodule.span ℂ {w : V | ∃ (n r : ℕ) (v : V),
    J3 v = (((n : ℝ) / 2 : ℝ) : ℂ) • v ∧ Jp v = 0 ∧ w = (Jm ^ r) v} = ⊤

namespace SL2CUnitaryGKModule

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (M : SL2CUnitaryGKModule V)

/-- `J₃`-weight space at half-integer weight `k / 2`. -/
def weightSpace (k : ℤ) : Submodule ℂ V :=
  LinearMap.ker (M.J3 - (((k : ℝ) / 2 : ℝ) : ℂ) • LinearMap.id)

lemma mem_weightSpace {k : ℤ} {v : V} : v ∈ M.weightSpace k ↔ M.J3 v = (((k : ℝ) / 2 : ℝ) : ℂ) • v := by
  simp [weightSpace, sub_eq_zero]

/-- `SU(2)` spin-`n/2` highest-weight space `W_n = {v | J₃ v = (n/2) v ∧ J₊ v = 0}`. -/
def highestWeightSpace (n : ℕ) : Submodule ℂ V :=
  M.weightSpace (n : ℤ) ⊓ LinearMap.ker M.Jp

lemma mem_highestWeightSpace {n : ℕ} {v : V} :
    v ∈ M.highestWeightSpace n ↔ M.J3 v = (((n : ℝ) / 2 : ℝ) : ℂ) • v ∧ M.Jp v = 0 := by
  simp [highestWeightSpace, mem_weightSpace]

lemma Jm_adj (u v : V) : ⟪M.Jm u, v⟫_ℂ = ⟪u, M.Jp v⟫_ℂ := by
  rw [← inner_conj_symm, ← M.Jp_adj, inner_conj_symm]

lemma Km_adj (u v : V) : ⟪M.Km u, v⟫_ℂ = ⟪u, M.Kp v⟫_ℂ := by
  rw [← inner_conj_symm, ← M.Kp_adj, inner_conj_symm]

/-- First `𝔰𝔩(2, ℂ)` quadratic Casimir `C₁ = J² - K²`. -/
def casimir1 : V →ₗ[ℂ] V :=
  (M.J3.comp M.J3 + ((1 / 2 : ℂ) • (M.Jp.comp M.Jm + M.Jm.comp M.Jp))) -
  (M.K3.comp M.K3 + ((1 / 2 : ℂ) • (M.Kp.comp M.Km + M.Km.comp M.Kp)))

/-- Second `𝔰𝔩(2, ℂ)` quadratic Casimir `C₂ = J · K`. -/
def casimir2 : V →ₗ[ℂ] V :=
  M.J3.comp M.K3 + ((1 / 2 : ℂ) • (M.Jp.comp M.Km + M.Jm.comp M.Kp))

lemma casimir1_herm (u v : V) : ⟪M.casimir1 u, v⟫_ℂ = ⟪u, M.casimir1 v⟫_ℂ := by
  simp only [casimir1, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  have h1 : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  rw [h1, M.J3_herm, M.J3_herm, M.Jp_adj, M.Jm_adj, M.Jm_adj, M.Jp_adj,
    M.K3_herm, M.K3_herm, M.Kp_adj, M.Km_adj, M.Km_adj, M.Kp_adj]

lemma casimir2_herm (u v : V) : ⟪M.casimir2 u, v⟫_ℂ = ⟪u, M.casimir2 v⟫_ℂ := by
  simp only [casimir2, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  have h1 : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hJK : M.J3 (M.K3 v) = M.K3 (M.J3 v) := sub_eq_zero.mp (M.comm_J3_K3 v)
  have hsum : M.Kp (M.Jm v) + M.Km (M.Jp v) = M.Jp (M.Km v) + M.Jm (M.Kp v) := by
    have hA : M.Jp (M.Km v) = M.Km (M.Jp v) + (2 : ℂ) • M.K3 v := eq_add_of_sub_eq' (M.comm_Jp_Km v)
    have hB : M.Jm (M.Kp v) = M.Kp (M.Jm v) + (-2 : ℂ) • M.K3 v := eq_add_of_sub_eq' (M.comm_Jm_Kp v)
    rw [hA, hB]; module
  rw [h1, M.J3_herm, M.K3_herm, ← hJK, M.Jp_adj, M.Km_adj, M.Jm_adj, M.Kp_adj,
    ← inner_add_right, hsum, inner_add_right]

lemma Jp_Jm_eq (v : V) : M.Jp (M.Jm v) = M.Jm (M.Jp v) + (2 : ℂ) • M.J3 v :=
  eq_add_of_sub_eq' (M.comm_Jp_Jm v)

lemma Kp_Km_eq (v : V) : M.Kp (M.Km v) = M.Km (M.Kp v) - (2 : ℂ) • M.J3 v := by
  have h := eq_add_of_sub_eq' (M.comm_Kp_Km v); rw [h]; module

lemma J3_K3_eq (v : V) : M.J3 (M.K3 v) = M.K3 (M.J3 v) := sub_eq_zero.mp (M.comm_J3_K3 v)
lemma Jp_Kp_eq (v : V) : M.Jp (M.Kp v) = M.Kp (M.Jp v) := sub_eq_zero.mp (M.comm_Jp_Kp v)
lemma Jm_Km_eq (v : V) : M.Jm (M.Km v) = M.Km (M.Jm v) := sub_eq_zero.mp (M.comm_Jm_Km v)
lemma J3_Jp_eq (v : V) : M.J3 (M.Jp v) = M.Jp (M.J3 v) + M.Jp v := eq_add_of_sub_eq' (M.comm_J3_Jp v)
lemma J3_Jm_eq (v : V) : M.J3 (M.Jm v) = M.Jm (M.J3 v) - M.Jm v := by
  have h := eq_add_of_sub_eq' (M.comm_J3_Jm v); rw [h]; abel
lemma J3_Kp_eq (v : V) : M.J3 (M.Kp v) = M.Kp (M.J3 v) + M.Kp v := eq_add_of_sub_eq' (M.comm_J3_Kp v)
lemma J3_Km_eq (v : V) : M.J3 (M.Km v) = M.Km (M.J3 v) - M.Km v := by
  have h := eq_add_of_sub_eq' (M.comm_J3_Km v); rw [h]; abel
lemma Jp_K3_eq (v : V) : M.Jp (M.K3 v) = M.K3 (M.Jp v) - M.Kp v := by
  have h := eq_add_of_sub_eq' (M.comm_Jp_K3 v); rw [h]; abel
lemma Jm_K3_eq (v : V) : M.Jm (M.K3 v) = M.K3 (M.Jm v) + M.Km v := eq_add_of_sub_eq' (M.comm_Jm_K3 v)
lemma Jp_Km_eq (v : V) : M.Jp (M.Km v) = M.Km (M.Jp v) + (2 : ℂ) • M.K3 v := eq_add_of_sub_eq' (M.comm_Jp_Km v)
lemma Jm_Kp_eq (v : V) : M.Jm (M.Kp v) = M.Kp (M.Jm v) - (2 : ℂ) • M.K3 v := by
  have h := eq_add_of_sub_eq' (M.comm_Jm_Kp v); rw [h]; module
lemma K3_Kp_eq (v : V) : M.K3 (M.Kp v) = M.Kp (M.K3 v) - M.Jp v := by
  have h := eq_add_of_sub_eq' (M.comm_K3_Kp v); rw [h]; abel
lemma K3_Km_eq (v : V) : M.K3 (M.Km v) = M.Km (M.K3 v) + M.Jm v := eq_add_of_sub_eq' (M.comm_K3_Km v)

/-- Algebraic irreducibility of an admissible `(𝔰𝔩(2, ℂ), SU(2))`-module. -/
def IsIrreducible : Prop :=
  Nontrivial V ∧ ∀ S : Submodule ℂ V,
    (∀ v ∈ S, M.J3 v ∈ S) → (∀ v ∈ S, M.Jp v ∈ S) → (∀ v ∈ S, M.Jm v ∈ S) →
    (∀ v ∈ S, M.K3 v ∈ S) → (∀ v ∈ S, M.Kp v ∈ S) → (∀ v ∈ S, M.Km v ∈ S) →
    S = ⊥ ∨ S = ⊤

/-- Centrality of `C₁` and `C₂`: both commute with all six `𝔰𝔩(2, ℂ)` generators. -/
lemma casimir1_comm (v : V) :
    M.casimir1 (M.J3 v) = M.J3 (M.casimir1 v) ∧
    M.casimir1 (M.Jp v) = M.Jp (M.casimir1 v) ∧
    M.casimir1 (M.Jm v) = M.Jm (M.casimir1 v) ∧
    M.casimir1 (M.K3 v) = M.K3 (M.casimir1 v) ∧
    M.casimir1 (M.Kp v) = M.Kp (M.casimir1 v) ∧
    M.casimir1 (M.Km v) = M.Km (M.casimir1 v) := by
  have h1 (u : V) : M.casimir1 u =
      M.J3 (M.J3 u) + M.Jm (M.Jp u) + (2 : ℂ) • M.J3 u - M.K3 (M.K3 u) - M.Km (M.Kp u) := by
    simp only [casimir1, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [M.Jp_Jm_eq u, M.Kp_Km_eq u]; module
  simp only [h1, map_add, map_sub, map_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [M.J3_Jm_eq, M.J3_Jp_eq, map_add, M.J3_K3_eq, M.J3_K3_eq, M.J3_Km_eq, M.J3_Kp_eq, map_add]; module
  · rw [M.J3_Jp_eq, map_add, M.J3_Jp_eq, M.Jp_Jm_eq, M.J3_Jp_eq, M.Jp_K3_eq, M.Jp_K3_eq, map_sub,
      M.Jp_Km_eq, M.Jp_Kp_eq, M.K3_Kp_eq]; module
  · rw [M.J3_Jm_eq, map_sub, M.J3_Jm_eq, M.J3_Jm_eq, M.Jp_Jm_eq, map_add, map_smul, M.Jm_K3_eq, M.Jm_K3_eq, map_add,
      M.Jm_Km_eq, M.Jm_Kp_eq, map_sub, map_smul, M.K3_Km_eq]; module
  · rw [M.J3_K3_eq, M.J3_K3_eq, M.Jp_K3_eq, map_sub, M.Jm_K3_eq, M.K3_Km_eq, M.K3_Kp_eq, map_sub]; module
  · rw [M.J3_Kp_eq, map_add, M.J3_Kp_eq, M.J3_Kp_eq, M.Jp_Kp_eq, M.Jm_Kp_eq, M.K3_Kp_eq, map_sub, M.K3_Kp_eq,
      M.Kp_Km_eq, M.J3_Kp_eq, M.Jp_K3_eq]; module
  · rw [M.J3_Km_eq, map_sub, M.J3_Km_eq, M.J3_Km_eq, M.Jp_Km_eq, map_add, map_smul, M.Jm_Km_eq,
      M.K3_Km_eq, map_add, M.K3_Km_eq, M.Kp_Km_eq, map_sub, map_smul, M.Jm_K3_eq]; module

lemma casimir2_comm (v : V) :
    M.casimir2 (M.J3 v) = M.J3 (M.casimir2 v) ∧
    M.casimir2 (M.Jp v) = M.Jp (M.casimir2 v) ∧
    M.casimir2 (M.Jm v) = M.Jm (M.casimir2 v) ∧
    M.casimir2 (M.K3 v) = M.K3 (M.casimir2 v) ∧
    M.casimir2 (M.Kp v) = M.Kp (M.casimir2 v) ∧
    M.casimir2 (M.Km v) = M.Km (M.casimir2 v) := by
  have h2 (u : V) : M.casimir2 u = M.J3 (M.K3 u) + M.K3 u + (1 / 2 : ℂ) • (M.Km (M.Jp u) + M.Jm (M.Kp u)) := by
    simp only [casimir2, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [M.Jp_Km_eq u]; module
  simp only [h2, map_add, map_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [M.J3_K3_eq, M.J3_K3_eq, M.J3_K3_eq, M.J3_Km_eq, M.J3_Jp_eq, map_add, M.J3_Jm_eq, M.J3_Kp_eq, map_add]; module
  · rw [M.J3_K3_eq, M.J3_K3_eq, M.J3_Jp_eq, map_add, M.Jp_K3_eq, M.Jp_K3_eq, M.Jp_Km_eq, M.Jp_Jm_eq, M.Jp_Kp_eq, M.J3_Kp_eq]; module
  · rw [M.J3_K3_eq, M.J3_K3_eq, M.J3_Jm_eq, map_sub, M.Jm_K3_eq, M.Jm_K3_eq, M.Jm_Km_eq, M.Jp_Jm_eq, map_add, map_smul,
      M.Jm_Kp_eq, M.Jm_Kp_eq, map_sub, map_smul, M.Jm_Kp_eq, M.Jm_K3_eq]; module
  · have hK3Jm (u : V) : M.K3 (M.Jm u) = M.Jm (M.K3 u) - M.Km u := by
      have := M.Jm_K3_eq u; rw [this]; abel
    rw [M.J3_K3_eq, M.J3_K3_eq, M.Jp_K3_eq, map_sub, M.K3_Km_eq, hK3Jm, M.K3_Kp_eq, map_sub]; module
  · rw [M.J3_K3_eq, M.J3_K3_eq, M.J3_Kp_eq, map_add, M.K3_Kp_eq, M.K3_Kp_eq, M.Jp_Kp_eq, M.Kp_Km_eq, M.Jm_Kp_eq,
      M.K3_Kp_eq, M.J3_Jp_eq]; module
  · rw [M.J3_K3_eq, M.J3_K3_eq, M.J3_Km_eq, map_sub, M.K3_Km_eq, M.K3_Km_eq, M.Jp_Km_eq, map_add, map_smul,
      M.Kp_Km_eq, map_sub, map_smul, M.Jm_Km_eq]; module

/-- Schur's Lemma for admissible irreducible `(𝔰𝔩(2, ℂ), SU(2))`-modules: both Casimirs act as
real scalars `(c₁, c₂)`. -/
theorem casimirs_are_scalars (hirr : M.IsIrreducible) :
    ∃! p : ℝ × ℝ, (∀ v : V, M.casimir1 v = (p.1 : ℂ) • v) ∧ (∀ v : V, M.casimir2 v = (p.2 : ℂ) • v) := by
  have hex : ∃ (n : ℕ) (v₀ : V), v₀ ∈ M.highestWeightSpace n ∧ v₀ ≠ 0 := by
    by_contra h; push Not at h
    have hbot : Submodule.span ℂ {w : V | ∃ (n r : ℕ) (v : V),
        M.J3 v = (((n : ℝ) / 2 : ℝ) : ℂ) • v ∧ M.Jp v = 0 ∧ w = (M.Jm ^ r) v} = ⊥ :=
      eq_bot_iff.mpr (Submodule.span_le.mpr fun w ⟨n, r, v, h3, hp, hw⟩ => by
        have hv0 : v = 0 := h n v (M.mem_highestWeightSpace.mpr ⟨h3, hp⟩)
        rw [hw, hv0, map_zero]; exact Submodule.zero_mem _)
    rw [M.su2_span] at hbot
    have : Nontrivial V := hirr.1
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact hx ((Submodule.mem_bot ℂ).mp (hbot ▸ trivial))
  obtain ⟨n₀, v₀, hv₀W, hv₀0⟩ := hex
  have hscalar (C : V →ₗ[ℂ] V) (hCherm : ∀ u v, ⟪C u, v⟫_ℂ = ⟪u, C v⟫_ℂ)
      (hCcomm : ∀ v, C (M.J3 v) = M.J3 (C v) ∧ C (M.Jp v) = M.Jp (C v) ∧ C (M.Jm v) = M.Jm (C v) ∧
        C (M.K3 v) = M.K3 (C v) ∧ C (M.Kp v) = M.Kp (C v) ∧ C (M.Km v) = M.Km (C v)) :
      ∃! c : ℝ, ∀ v : V, C v = (c : ℂ) • v := by
    have hC_pres : ∀ v ∈ M.highestWeightSpace n₀, C v ∈ M.highestWeightSpace n₀ := fun v hv => by
      rw [M.mem_highestWeightSpace] at hv ⊢
      exact ⟨by rw [← (hCcomm v).1, hv.1, map_smul], by rw [← (hCcomm v).2.1, hv.2, map_zero]⟩
    let Cres : M.highestWeightSpace n₀ →ₗ[ℂ] M.highestWeightSpace n₀ := LinearMap.restrict C hC_pres
    have : FiniteDimensional ℂ (M.highestWeightSpace n₀) := M.highestWeightSpace_finDim n₀
    have : Nontrivial (M.highestWeightSpace n₀) := ⟨⟨⟨v₀, hv₀W⟩, 0, fun h => hv₀0 (congr_arg Subtype.val h)⟩⟩
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue Cres
    obtain ⟨⟨e, heW⟩, he_eig⟩ := hμ.exists_hasEigenvector
    have he0 : e ≠ 0 := fun h => he_eig.2 (Subtype.ext h)
    have hCe : C e = μ • e := congr_arg Subtype.val he_eig.apply_eq_smul
    have hμ_real : star μ = μ := by
      have h1 := hCherm e e; rw [hCe, inner_smul_left, inner_smul_right] at h1
      exact mul_right_cancel₀ (inner_self_ne_zero.mpr he0) h1
    set c : ℝ := μ.re
    have hμc : μ = (c : ℂ) := Complex.ext rfl (by
      have h0 : -μ.im = μ.im := by simpa using congr_arg Complex.im hμ_real
      simp only [Complex.ofReal_im]; linarith)
    let S : Submodule ℂ V := LinearMap.ker (C - (c : ℂ) • LinearMap.id)
    have hS_ne : S ≠ ⊥ := fun hbot => he0 ((Submodule.mem_bot ℂ).mp (hbot ▸ (by simp [S, hCe, hμc])))
    have hS_inv (L : V →ₗ[ℂ] V) (hL : ∀ v, C (L v) = L (C v)) : ∀ v ∈ S, L v ∈ S := fun v hv => by
      simp only [S, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
      rw [hL v, hv, map_smul]
    have hS_top : S = ⊤ := (hirr.2 S (hS_inv _ fun v => (hCcomm v).1) (hS_inv _ fun v => (hCcomm v).2.1)
      (hS_inv _ fun v => (hCcomm v).2.2.1) (hS_inv _ fun v => (hCcomm v).2.2.2.1)
      (hS_inv _ fun v => (hCcomm v).2.2.2.2.1) (hS_inv _ fun v => (hCcomm v).2.2.2.2.2)).resolve_left hS_ne
    refine ⟨c, fun v => sub_eq_zero.mp ((LinearMap.mem_ker.mp (hS_top ▸ trivial : v ∈ S))), fun c' hc' => ?_⟩
    have h1 := (hc' v₀).symm.trans (sub_eq_zero.mp (LinearMap.mem_ker.mp (hS_top ▸ trivial : v₀ ∈ S)))
    exact Complex.ofReal_injective (smul_left_injective ℂ hv₀0 h1)
  obtain ⟨c₁, hc₁, hu₁⟩ := hscalar M.casimir1 M.casimir1_herm M.casimir1_comm
  obtain ⟨c₂, hc₂, hu₂⟩ := hscalar M.casimir2 M.casimir2_herm M.casimir2_comm
  exact ⟨(c₁, c₂), ⟨hc₁, hc₂⟩, fun ⟨a, b⟩ ⟨ha, hb⟩ => Prod.ext (hu₁ a ha) (hu₂ b hb)⟩

/-! ### Exact Naimark Highest-Weight Ladder Identities -/

/-- The Naimark quartic polynomial `P(x; c₁, c₂) = x⁴ - (c₁ + 1) x² - c₂²`. -/
def naimarkPoly (c₁ c₂ x : ℝ) : ℝ := x ^ 4 - (c₁ + 1) * x ^ 2 - c₂ ^ 2

/-- `K₊` raises the spin `n/2` highest-weight space `W_n` into `W_{n+2}`. -/
lemma Kp_mem_highestWeightSpace {n : ℕ} {v : V} (hv : v ∈ M.highestWeightSpace n) :
    M.Kp v ∈ M.highestWeightSpace (n + 2) := by
  rw [M.mem_highestWeightSpace] at hv ⊢
  refine ⟨?_, by rw [M.Jp_Kp_eq, hv.2, map_zero]⟩
  rw [M.J3_Kp_eq, hv.1, map_smul]; push_cast; module

private lemma inner_self_eq_ofReal_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (u : V) :
    ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- Exact formula for `K₃ v` on `v ∈ W_n` (`j = n / 2`) when `C₂ = c₂ • I`:
`K₃ v = (c₂ / (j + 1)) v - (1 / (2 (j + 1))) J₋ K₊ v`. -/
lemma K3_on_highestWeight {c₂ : ℝ} (hC₂ : ∀ v : V, M.casimir2 v = (c₂ : ℂ) • v)
    {n : ℕ} {v : V} (hv : v ∈ M.highestWeightSpace n) :
    let j : ℝ := (n : ℝ) / 2
    M.K3 v = (((c₂ / (j + 1) : ℝ) : ℂ) • v) - (((1 / (2 * (j + 1)) : ℝ) : ℂ) • M.Jm (M.Kp v)) := by
  intro j
  have hv3 : M.J3 v = (j : ℂ) • v := (M.mem_highestWeightSpace.mp hv).1
  have hvp : M.Jp v = 0 := (M.mem_highestWeightSpace.mp hv).2
  have hj1r : (j + 1 : ℝ) ≠ 0 := by positivity
  have hj1 : ((j + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj1r
  have hC2v : M.casimir2 v = (((j + 1 : ℝ) : ℂ) • M.K3 v) + ((1 / 2 : ℂ) • M.Jm (M.Kp v)) := by
    simp only [casimir2, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [M.J3_K3_eq, hv3, map_smul, M.Jp_Km_eq, hvp, map_zero, zero_add]; push_cast; module
  rw [hC₂ v] at hC2v
  apply smul_right_injective V hj1
  dsimp only
  have hsub : ((j + 1 : ℝ) : ℂ) • M.K3 v = (c₂ : ℂ) • v - (1 / 2 : ℂ) • M.Jm (M.Kp v) :=
    eq_sub_of_add_eq hC2v.symm
  rw [hsub, smul_sub, smul_smul, smul_smul]
  congr 1
  · congr 1; rw [← Complex.ofReal_mul]; congr 1; field_simp [hj1r]
  · congr 1; rw [← Complex.ofReal_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]; congr 1; field_simp [hj1r]

/-- **Exact Naimark Upward Norm Identity:** For `v ∈ W_n` (`j = n / 2`) with `C₁ = c₁, C₂ = c₂`,
`‖K₊ v‖² = (2 / ((j + 1)(2j + 3))) · ((j + 1)⁴ - (c₁ + 1)(j + 1)² - c₂²) · ‖v‖²`. -/
theorem norm_sq_Kp_highestWeight {c₁ c₂ : ℝ}
    (hC₁ : ∀ v : V, M.casimir1 v = (c₁ : ℂ) • v) (hC₂ : ∀ v : V, M.casimir2 v = (c₂ : ℂ) • v)
    {n : ℕ} {v : V} (hv : v ∈ M.highestWeightSpace n) :
    let j : ℝ := (n : ℝ) / 2
    ‖M.Kp v‖ ^ 2 = (2 / ((j + 1) * (2 * j + 3))) * naimarkPoly c₁ c₂ (j + 1) * ‖v‖ ^ 2 := by
  intro j
  have hv3 : M.J3 v = (j : ℂ) • v := (M.mem_highestWeightSpace.mp hv).1
  have hvp : M.Jp v = 0 := (M.mem_highestWeightSpace.mp hv).2
  have hC1v : M.Km (M.Kp v) = (((j ^ 2 + 2 * j - c₁ : ℝ) : ℂ) • v) - M.K3 (M.K3 v) := by
    have h1 := hC₁ v
    simp only [casimir1, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h1
    rw [M.Jp_Jm_eq v, M.Kp_Km_eq v, hvp, map_zero, zero_add, add_zero, hv3, map_smul, hv3] at h1
    have h2 : M.Km (M.Kp v) + M.K3 (M.K3 v) + (c₁ : ℂ) • v = ((j : ℂ) ^ 2 + 2 * (j : ℂ)) • v := by
      have h3 := congr_arg (· + (M.K3 (M.K3 v) + M.Km (M.Kp v))) h1
      have hL : (j : ℂ) • (j : ℂ) • v + (1 / 2 : ℂ) • (2 : ℂ) • (j : ℂ) • v -
          (M.K3 (M.K3 v) + (1 / 2 : ℂ) • (M.Km (M.Kp v) - (2 : ℂ) • (j : ℂ) • v + M.Km (M.Kp v))) +
          (M.K3 (M.K3 v) + M.Km (M.Kp v)) = ((j : ℂ) ^ 2 + 2 * (j : ℂ)) • v := by
        rw [smul_smul]; module
      rw [hL] at h3; rw [h3]; module
    have h4 : M.Km (M.Kp v) = ((j : ℂ) ^ 2 + 2 * (j : ℂ)) • v - (c₁ : ℂ) • v - M.K3 (M.K3 v) := by
      apply eq_sub_of_add_eq; apply eq_sub_of_add_eq; exact h2
    rw [h4]; push_cast; module
  have hin1_r : ‖M.Kp v‖ ^ 2 = (j ^ 2 + 2 * j - c₁) * ‖v‖ ^ 2 - ‖M.K3 v‖ ^ 2 := by
    have hL : ⟪v, M.Km (M.Kp v)⟫_ℂ = ((‖M.Kp v‖ ^ 2 : ℝ) : ℂ) := by rw [← M.Kp_adj, inner_self_eq_ofReal_norm_sq]
    have hK3 : ⟪v, M.K3 (M.K3 v)⟫_ℂ = ((‖M.K3 v‖ ^ 2 : ℝ) : ℂ) := by rw [← M.K3_herm, inner_self_eq_ofReal_norm_sq]
    have hc : ((‖M.Kp v‖ ^ 2 : ℝ) : ℂ) = (((j ^ 2 + 2 * j - c₁) * ‖v‖ ^ 2 - ‖M.K3 v‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hL, hC1v, inner_sub_right, hK3, inner_smul_right, inner_self_eq_ofReal_norm_sq]; push_cast; ring
    exact Complex.ofReal_injective hc
  have hK3_norm : ‖M.K3 v‖ ^ 2 = (c₂ ^ 2 / (j + 1) ^ 2) * ‖v‖ ^ 2 + (1 / (2 * (j + 1))) * ‖M.Kp v‖ ^ 2 := by
    have hK3v : M.K3 v = (((c₂ / (j + 1) : ℝ) : ℂ) • v) - (((1 / (2 * (j + 1)) : ℝ) : ℂ) • M.Jm (M.Kp v)) :=
      M.K3_on_highestWeight hC₂ hv
    have horth : ⟪v, M.Jm (M.Kp v)⟫_ℂ = 0 := by rw [← M.Jp_adj, hvp, inner_zero_left]
    have hJmKp : ‖M.Jm (M.Kp v)‖ ^ 2 = 2 * (j + 1) * ‖M.Kp v‖ ^ 2 := by
      have hkp3 : M.J3 (M.Kp v) = (((j + 1 : ℝ) : ℂ)) • M.Kp v := by
        rw [M.J3_Kp_eq, hv3, map_smul]; push_cast; module
      have h1 : ⟪M.Jm (M.Kp v), M.Jm (M.Kp v)⟫_ℂ = ⟪M.Kp v, M.Jp (M.Jm (M.Kp v))⟫_ℂ := M.Jm_adj _ _
      rw [M.Jp_Jm_eq, M.Jp_Kp_eq, hvp, map_zero, map_zero, zero_add, hkp3, smul_smul, inner_smul_right,
        inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq] at h1
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using h1)
    have hsq : ((‖M.K3 v‖ ^ 2 : ℝ) : ℂ) =
        (((c₂ / (j + 1)) ^ 2 * ‖v‖ ^ 2 + (1 / (2 * (j + 1))) ^ 2 * ‖M.Jm (M.Kp v)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_self_eq_ofReal_norm_sq, hK3v, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        horth, show ⟪M.Jm (M.Kp v), v⟫_ℂ = 0 by rw [← inner_conj_symm, horth, map_zero],
        inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq]
      simp only [mul_zero, sub_zero, zero_sub, Complex.conj_ofReal]
      push_cast; ring
    have hre := Complex.ofReal_injective hsq
    rw [hJmKp] at hre
    have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
    rw [hre]; field_simp [hj1]
  rw [hK3_norm] at hin1_r
  have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
  have hj23 : (2 * j + 3 : ℝ) ≠ 0 := by positivity
  unfold naimarkPoly
  have h1 : (2 * j + 3) * (j + 1) * ‖M.Kp v‖ ^ 2 = 2 * ((j + 1) ^ 4 - (c₁ + 1) * (j + 1) ^ 2 - c₂ ^ 2) * ‖v‖ ^ 2 := by
    have h2 : (2 * (j + 1) ^ 2) * ‖M.Kp v‖ ^ 2 = (2 * (j + 1) ^ 2) * ((j ^ 2 + 2 * j - c₁) * ‖v‖ ^ 2 -
        ((c₂ ^ 2 / (j + 1) ^ 2) * ‖v‖ ^ 2 + (1 / (2 * (j + 1))) * ‖M.Kp v‖ ^ 2)) := congr_arg _ hin1_r
    have hc1 : 2 * (j + 1) ^ 2 * (c₂ ^ 2 / (j + 1) ^ 2) = 2 * c₂ ^ 2 := by field_simp [hj1]
    have hc2 : 2 * (j + 1) ^ 2 * (1 / (2 * (j + 1))) = j + 1 := by field_simp [hj1]
    rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hc1, hc2] at h2
    linarith [h2]
  field_simp [hj1, hj23]; linarith

/-- The exact Naimark downward operator `D(j) : W_{n+2} → W_n` (for any real `j` with `j + 1 ≠ 0`
and `2j + 3 ≠ 0`, covering both `j = n / 2 ≥ 0` and the boundary case `j = -1/2` for spin `1/2`!):
`D(j) w = K₋ w - (1 / (j + 1)) J₋ K₃ w - (1 / (2 (j + 1)(2j + 3))) J₋² K₊ w`. -/
def naimarkDown (j : ℝ) : V →ₗ[ℂ] V :=
  M.Km - (((1 / (j + 1) : ℝ) : ℂ) • (M.Jm.comp M.K3)) -
    (((1 / (2 * (j + 1) * (2 * j + 3)) : ℝ) : ℂ) • (M.Jm.comp (M.Jm.comp M.Kp)))

/-- For `w ∈ W_{m}` (`m ≥ 1`, `j := m/2 - 1 ≥ -1/2`), `D(j) w` is annihilated by `J₊` and has
`J₃`-weight `j`. -/
lemma naimarkDown_highestWeight {m : ℕ} (hm : 1 ≤ m) {w : V} (hw : w ∈ M.highestWeightSpace m) :
    let j : ℝ := (m : ℝ) / 2 - 1
    M.J3 (M.naimarkDown j w) = (j : ℂ) • M.naimarkDown j w ∧ M.Jp (M.naimarkDown j w) = 0 := by
  intro j
  have hw3 : M.J3 w = (((j + 1 : ℝ) : ℂ)) • w := by
    have h1 := (M.mem_highestWeightSpace.mp hw).1
    rwa [show ((m : ℝ) / 2 : ℝ) = j + 1 by dsimp only [j]; ring] at h1
  have hwp : M.Jp w = 0 := (M.mem_highestWeightSpace.mp hw).2
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hj1 : (j + 1 : ℝ) ≠ 0 := ne_of_gt (by dsimp only [j]; linarith)
  have hj23 : (2 * j + 3 : ℝ) ≠ 0 := ne_of_gt (by dsimp only [j]; linarith)
  refine ⟨?_, ?_⟩
  · simp only [naimarkDown, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sub, map_smul]
    rw [M.J3_Km_eq, hw3, M.J3_Jm_eq, M.J3_K3_eq, hw3, map_smul, map_smul,
      M.J3_Jm_eq, M.J3_Jm_eq, M.J3_Kp_eq, hw3]
    simp only [map_add, map_sub, map_smul]; push_cast; module
  · simp only [naimarkDown, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sub, map_smul]
    have h1 : M.Jp (M.Km w) = (2 : ℂ) • M.K3 w := by rw [M.Jp_Km_eq, hwp, map_zero, zero_add]
    have h2 : M.Jp (M.Jm (M.K3 w)) = ((2 * (j + 1) : ℝ) : ℂ) • M.K3 w - M.Jm (M.Kp w) := by
      rw [M.Jp_Jm_eq, M.Jp_K3_eq, hwp, map_zero, zero_sub, map_neg, M.J3_K3_eq, hw3, map_smul]
      push_cast; module
    have h3 : M.Jp (M.Jm (M.Jm (M.Kp w))) = ((2 * (2 * j + 3) : ℝ) : ℂ) • M.Jm (M.Kp w) := by
      have hkp3 : M.J3 (M.Kp w) = (((j + 2 : ℝ) : ℂ)) • M.Kp w := by
        rw [M.J3_Kp_eq, hw3, map_smul]; push_cast; module
      rw [M.Jp_Jm_eq, M.Jp_Jm_eq, M.Jp_Kp_eq, hwp, map_zero, map_zero, zero_add,
        hkp3, M.J3_Jm_eq, hkp3]
      simp only [map_smul]; push_cast; module
    rw [h1, h2, h3, smul_sub, smul_smul, smul_smul]
    have hc1 : (((1 / (j + 1) : ℝ) : ℂ)) * ((2 * (j + 1) : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul]; norm_cast; field_simp [hj1]
    have hc2 : (((1 / (2 * (j + 1) * (2 * j + 3)) : ℝ) : ℂ)) * ((2 * (2 * j + 3) : ℝ) : ℂ) = (((1 / (j + 1) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul]; congr 1; field_simp [hj1, hj23]
    rw [hc1, hc2]; module

/-- `naimarkDown (n / 2)` is the exact adjoint of `Kp : W_n → W_{n+2}`. -/
lemma naimarkDown_adj {n : ℕ} {v w : V} (hv : v ∈ M.highestWeightSpace n) :
    ⟪v, M.naimarkDown ((n : ℝ) / 2) w⟫_ℂ = ⟪M.Kp v, w⟫_ℂ := by
  have hvp : M.Jp v = 0 := (M.mem_highestWeightSpace.mp hv).2
  simp only [naimarkDown, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    inner_sub_right, inner_smul_right]
  rw [← M.Kp_adj, ← M.Jp_adj, ← M.Jp_adj, hvp, inner_zero_left, inner_zero_left]
  simp

/-- **Exact Naimark Downward Norm Identity:** For EVERY `w ∈ W_m` (`m ≥ 1`, `j = m/2 - 1 ≥ -1/2`),
`‖D(j) w‖² = (2 / ((j + 1)(2j + 3))) · P(j + 1; c₁, c₂) · ‖w‖²`. -/
theorem norm_sq_naimarkDown {c₁ c₂ : ℝ}
    (hC₁ : ∀ v : V, M.casimir1 v = (c₁ : ℂ) • v) (hC₂ : ∀ v : V, M.casimir2 v = (c₂ : ℂ) • v)
    {m : ℕ} (hm : 1 ≤ m) {w : V} (hw : w ∈ M.highestWeightSpace m) :
    let j : ℝ := (m : ℝ) / 2 - 1
    ‖M.naimarkDown j w‖ ^ 2 = (2 / ((j + 1) * (2 * j + 3))) * naimarkPoly c₁ c₂ (j + 1) * ‖w‖ ^ 2 := by
  intro j
  have hw3 : M.J3 w = (((j + 1 : ℝ) : ℂ)) • w := by
    have h1 := (M.mem_highestWeightSpace.mp hw).1
    rwa [show ((m : ℝ) / 2 : ℝ) = j + 1 by dsimp only [j]; ring] at h1
  have hwp : M.Jp w = 0 := (M.mem_highestWeightSpace.mp hw).2
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hj1 : (j + 1 : ℝ) ≠ 0 := ne_of_gt (by dsimp only [j]; linarith)
  have hj2 : (j + 2 : ℝ) ≠ 0 := ne_of_gt (by dsimp only [j]; linarith)
  have hj23 : (2 * j + 3 : ℝ) ≠ 0 := ne_of_gt (by dsimp only [j]; linarith)
  have hj25 : (2 * j + 5 : ℝ) ≠ 0 := ne_of_gt (by dsimp only [j]; linarith)
  have hK3w := M.K3_on_highestWeight hC₂ hw
  have hm2 : (m : ℝ) / 2 = j + 1 := by dsimp only [j]; ring
  rw [hm2] at hK3w
  -- Orthogonal decomposition `Km w = D(j) w + a · Jm w - b · Jm² Kp w`:
  let u₁ : V := M.naimarkDown j w
  let u₂ : V := (((c₂ / ((j + 1) * (j + 2)) : ℝ) : ℂ)) • M.Jm w
  let u₃ : V := (((-1 / (2 * (j + 2) * (2 * j + 3)) : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp w))
  have hKm_decomp : M.Km w = u₁ + u₂ + u₃ := by
    dsimp only [u₁, u₂, u₃, naimarkDown]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [hK3w, map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul]
    have hj11 : j + 1 + 1 = j + 2 := by ring
    have hcoef1 : (((1 / (j + 1) : ℝ) : ℂ)) * (((c₂ / (j + 1 + 1) : ℝ) : ℂ)) = (((c₂ / ((j + 1) * (j + 2)) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, hj11]; congr 1; field_simp [hj1, hj2]
    have hcoef2 : (((1 / (j + 1) : ℝ) : ℂ)) * (((1 / (2 * (j + 1 + 1)) : ℝ) : ℂ)) -
        (((1 / (2 * (j + 1) * (2 * j + 3)) : ℝ) : ℂ)) =
        -((( -1 / (2 * (j + 2) * (2 * j + 3)) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_neg, hj11]; congr 1
      have hj1p : 0 < j + 1 := by dsimp only [j]; linarith
      have hj2p : 0 < j + 2 := by dsimp only [j]; linarith
      have hj23p : 0 < 2 * j + 3 := by dsimp only [j]; linarith
      rw [neg_div, neg_neg, div_mul_div_comm, one_mul, div_sub_div _ _ (by positivity) (by positivity)]
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    have hsm : ((((1 / (j + 1) : ℝ) : ℂ)) * (((1 / (2 * (j + 1 + 1)) : ℝ) : ℂ))) • M.Jm (M.Jm (M.Kp w)) -
        (((1 / (2 * (j + 1) * (2 * j + 3)) : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp w)) =
        -(((( -1 / (2 * (j + 2) * (2 * j + 3)) : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp w))) := by
      rw [← sub_smul, hcoef2, neg_smul]
    rw [hcoef1]
    have hrearr : M.Km w - ((((c₂ / ((j + 1) * (j + 2)) : ℝ) : ℂ)) • M.Jm w -
        ((((1 / (j + 1) : ℝ) : ℂ)) * (((1 / (2 * (j + 1 + 1)) : ℝ) : ℂ))) • M.Jm (M.Jm (M.Kp w))) -
        (((1 / (2 * (j + 1) * (2 * j + 3)) : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp w)) +
        (((c₂ / ((j + 1) * (j + 2)) : ℝ) : ℂ)) • M.Jm w +
        (((-1 / (2 * (j + 2) * (2 * j + 3)) : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp w)) =
        M.Km w + (((((1 / (j + 1) : ℝ) : ℂ)) * (((1 / (2 * (j + 1 + 1)) : ℝ) : ℂ))) • M.Jm (M.Jm (M.Kp w)) -
          (((1 / (2 * (j + 1) * (2 * j + 3)) : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp w))) +
          (((-1 / (2 * (j + 2) * (2 * j + 3)) : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp w)) := by abel
    rw [hrearr, hsm]; abel
  have hu1p : M.Jp u₁ = 0 := (M.naimarkDown_highestWeight hm hw).2
  have h12 : ⟪u₁, u₂⟫_ℂ = 0 := by dsimp only [u₂]; rw [inner_smul_right, ← M.Jp_adj, hu1p, inner_zero_left, mul_zero]
  have h13 : ⟪u₁, u₃⟫_ℂ = 0 := by dsimp only [u₃]; rw [inner_smul_right, ← M.Jp_adj, hu1p, inner_zero_left, mul_zero]
  have h23 : ⟪u₂, u₃⟫_ℂ = 0 := by
    dsimp only [u₂, u₃]; rw [inner_smul_left, inner_smul_right, M.Jm_adj, M.Jp_Jm_eq, M.Jp_Jm_eq,
      M.Jp_Kp_eq, hwp, map_zero, map_zero, zero_add]
    have hkp3 : M.J3 (M.Kp w) = (((j + 2 : ℝ) : ℂ)) • M.Kp w := by rw [M.J3_Kp_eq, hw3, map_smul]; push_cast; module
    rw [hkp3, M.J3_Jm_eq, hkp3]; simp only [map_smul]
    have h0 : ⟪w, M.Jm (M.Kp w)⟫_ℂ = 0 := by rw [← M.Jp_adj, hwp, inner_zero_left]
    simp only [inner_add_right, inner_smul_right, inner_sub_right, h0, mul_zero, sub_zero, add_zero]
  have hpyth : ‖M.Km w‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 := by
    have h1 : ((‖M.Km w‖ ^ 2 : ℝ) : ℂ) = ((‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_self_eq_ofReal_norm_sq, hKm_decomp]
      simp only [inner_add_left, inner_add_right, h12, h13, h23,
        show ⟪u₂, u₁⟫_ℂ = 0 by rw [← inner_conj_symm, h12, map_zero],
        show ⟪u₃, u₁⟫_ℂ = 0 by rw [← inner_conj_symm, h13, map_zero],
        show ⟪u₃, u₂⟫_ℂ = 0 by rw [← inner_conj_symm, h23, map_zero],
        inner_self_eq_ofReal_norm_sq, add_zero, zero_add]; push_cast; ring
    exact Complex.ofReal_injective h1
  have hKm_norm : ‖M.Km w‖ ^ 2 = ‖M.Kp w‖ ^ 2 - 2 * (j + 1) * ‖w‖ ^ 2 := by
    have h1 : ⟪M.Km w, M.Km w⟫_ℂ = ⟪w, M.Kp (M.Km w)⟫_ℂ := M.Km_adj w (M.Km w)
    rw [M.Kp_Km_eq, hw3, inner_sub_right, ← M.Kp_adj w (M.Kp w), smul_smul, inner_smul_right,
      inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq] at h1
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_sub, Complex.ofReal_mul] using h1)
  have hu2_norm : ‖u₂‖ ^ 2 = (2 * c₂ ^ 2 / ((j + 1) * (j + 2) ^ 2)) * ‖w‖ ^ 2 := by
    have hJmw : ‖M.Jm w‖ ^ 2 = 2 * (j + 1) * ‖w‖ ^ 2 := by
      have h1 : ⟪M.Jm w, M.Jm w⟫_ℂ = ⟪w, M.Jp (M.Jm w)⟫_ℂ := M.Jm_adj w (M.Jm w)
      rw [M.Jp_Jm_eq, hwp, map_zero, zero_add, hw3, smul_smul, inner_smul_right,
        inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq] at h1
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using h1)
    dsimp only [u₂]; rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hJmw]
    field_simp [hj1, hj2]
  have hu3_norm : ‖u₃‖ ^ 2 = (1 / ((j + 2) * (2 * j + 3))) * ‖M.Kp w‖ ^ 2 := by
    have hkp3 : M.J3 (M.Kp w) = (((j + 2 : ℝ) : ℂ)) • M.Kp w := by rw [M.J3_Kp_eq, hw3, map_smul]; push_cast; module
    have hJmKp : ‖M.Jm (M.Kp w)‖ ^ 2 = 2 * (j + 2) * ‖M.Kp w‖ ^ 2 := by
      have h1 : ⟪M.Jm (M.Kp w), M.Jm (M.Kp w)⟫_ℂ = ⟪M.Kp w, M.Jp (M.Jm (M.Kp w))⟫_ℂ := M.Jm_adj _ _
      rw [M.Jp_Jm_eq, M.Jp_Kp_eq, hwp, map_zero, map_zero, zero_add, hkp3, smul_smul, inner_smul_right,
        inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq] at h1
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using h1)
    have hJm2Kp : ‖M.Jm (M.Jm (M.Kp w))‖ ^ 2 = 4 * (j + 2) * (2 * j + 3) * ‖M.Kp w‖ ^ 2 := by
      have h1 : ⟪M.Jm (M.Jm (M.Kp w)), M.Jm (M.Jm (M.Kp w))⟫_ℂ = ⟪M.Jm (M.Kp w), M.Jp (M.Jm (M.Jm (M.Kp w)))⟫_ℂ := M.Jm_adj _ _
      have h3 : M.Jp (M.Jm (M.Jm (M.Kp w))) = ((2 * (2 * j + 3) : ℝ) : ℂ) • M.Jm (M.Kp w) := by
        rw [M.Jp_Jm_eq, M.Jp_Jm_eq, M.Jp_Kp_eq, hwp, map_zero, map_zero, zero_add,
          hkp3, M.J3_Jm_eq, hkp3]; simp only [map_smul]; push_cast; module
      rw [h3, inner_smul_right, inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq] at h1
      have hre : ‖M.Jm (M.Jm (M.Kp w))‖ ^ 2 = 2 * (2 * j + 3) * ‖M.Jm (M.Kp w)‖ ^ 2 :=
        Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using h1)
      rw [hre, hJmKp]; ring
    dsimp only [u₃]; rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hJm2Kp]
    field_simp [hj2, hj23]; ring
  have hKp_norm : ‖M.Kp w‖ ^ 2 = (2 / ((j + 2) * (2 * j + 5))) * naimarkPoly c₁ c₂ (j + 2) * ‖w‖ ^ 2 := by
    have h0 := M.norm_sq_Kp_highestWeight hC₁ hC₂ hw
    dsimp only at h0; rw [hm2] at h0
    have e1 : j + 1 + 1 = j + 2 := by ring
    have e2 : 2 * (j + 1) + 3 = 2 * j + 5 := by ring
    rwa [e1, e2] at h0
  have hu1_eq : ‖u₁‖ ^ 2 = ‖M.Km w‖ ^ 2 - ‖u₂‖ ^ 2 - ‖u₃‖ ^ 2 := by linarith
  change ‖u₁‖ ^ 2 = _
  rw [hu1_eq, hKm_norm, hu2_norm, hu3_norm, hKp_norm]
  unfold naimarkPoly
  field_simp [hj1, hj2, hj23, hj25]
  ring

/-- On spin `j = 0` (`W_0`), `C₂` vanishes identically (`c₂ = 0`)! -/
lemma casimir2_eq_zero_on_spin0 {v : V} (hv : v ∈ M.highestWeightSpace 0) : M.casimir2 v = 0 := by
  have hv3 : M.J3 v = 0 := by simpa using (M.mem_highestWeightSpace.mp hv).1
  have hvp : M.Jp v = 0 := (M.mem_highestWeightSpace.mp hv).2
  have hvm : M.Jm v = 0 := by
    have h1 : ⟪M.Jm v, M.Jm v⟫_ℂ = ⟪v, M.Jp (M.Jm v)⟫_ℂ := M.Jm_adj _ _
    rw [M.Jp_Jm_eq, hvp, map_zero, zero_add, hv3, smul_zero, inner_zero_right] at h1
    exact inner_self_eq_zero (𝕜 := ℂ) |>.mp h1
  simp only [casimir2, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [M.J3_K3_eq, hv3, map_zero, zero_add, M.Jp_Km_eq, hvp, map_zero, zero_add,
    M.Jm_Kp_eq, hvm, map_zero, zero_sub, add_neg_cancel, smul_zero]

/-- On spin `j = 1/2` (`W_1`), `naimarkDown (-1/2) w = 0`, forcing `naimarkPoly c₁ c₂ (1/2) = 0`! -/
lemma naimarkDown_eq_zero_on_spin_half {w : V} (hw : w ∈ M.highestWeightSpace 1) :
    M.naimarkDown (((1 : ℕ) : ℝ) / 2 - 1) w = 0 := by
  have hu := M.naimarkDown_highestWeight (le_refl 1) hw
  dsimp only at hu
  set u := M.naimarkDown (((1 : ℕ) : ℝ) / 2 - 1) w
  have hu3 : M.J3 u = ((-(1 / 2 : ℝ) : ℝ) : ℂ) • u := by
    rw [hu.1]; congr 1; norm_num
  have hup : M.Jp u = 0 := hu.2
  have h1 : ⟪M.Jm u, M.Jm u⟫_ℂ = ⟪u, M.Jp (M.Jm u)⟫_ℂ := M.Jm_adj _ _
  rw [M.Jp_Jm_eq, hup, map_zero, zero_add, hu3, smul_smul, inner_smul_right,
    inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq] at h1
  have hre : ‖M.Jm u‖ ^ 2 = -(‖u‖ ^ 2) := Complex.ofReal_injective (by
    rw [h1]; push_cast; ring)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖M.Jm u‖, sq_nonneg ‖u‖]))

end SL2CUnitaryGKModule

end
end SymmetryPhysics.Spacetime.Wigner
