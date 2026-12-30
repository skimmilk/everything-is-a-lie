/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Real.Sqrt

/-!
# Admissible `U(1)`-Finite Unitary `(𝔰𝔲(1, 1), U(1))`-Modules & Casimir Schur Lemma

1. **Admissible `U(1)`-Finite Unitary `(𝔰𝔲(1, 1), U(1))`-Modules (`SU11UnitaryGKModule`):**
   Complex inner product spaces carrying `H, Ep, Em` with `H† = H`, `Ep† = -Em`, `[H, Ep] = Ep`,
   `[H, Em] = -Em`, `[Ep, Em] = 2 H`, half-integer `U(1)`-weight span (`weight_span`,
   `K`-finiteness), and finite-dimensional `U(1)` weight spaces (`weight_finDim`, Harish-Chandra
   admissibility).
2. **Casimir Schur Lemma & Ladder Norm Identities:** Proves `Q := H² + (1/2)(Ep Em + Em Ep)` is
   central, Hermitian, and scalar `q ∈ ℝ` on every irreducible admissible module, with exact
   transition norms `‖Ep v‖² = (m(m + 1) - q) ‖v‖²` and `‖Em v‖² = (m(m - 1) - q) ‖v‖²`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open Complex
open scoped InnerProductSpace Classical
noncomputable section

/-! ### Section 1: Admissible `U(1)`-Finite Unitary `(𝔰𝔲(1, 1), U(1))`-Modules & Casimir Schur Lemma -/

/-- An **admissible `U(1)`-finite unitary `(𝔰𝔲(1, 1), U(1))`-module** on a complex inner product
space `V`: `weight_span` encodes `K`-finiteness (`U(1)`-finiteness) and `weight_finDim` encodes
Harish-Chandra admissibility (finite `U(1)` weight multiplicities). -/
structure SU11UnitaryGKModule (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  H : V →ₗ[ℂ] V
  Ep : V →ₗ[ℂ] V
  Em : V →ₗ[ℂ] V
  H_herm : ∀ u v : V, ⟪u, H v⟫_ℂ = ⟪H u, v⟫_ℂ
  Ep_adj : ∀ u v : V, ⟪u, Ep v⟫_ℂ = -⟪Em u, v⟫_ℂ
  comm_H_Ep : ∀ v : V, H (Ep v) - Ep (H v) = Ep v
  comm_H_Em : ∀ v : V, H (Em v) - Em (H v) = -Em v
  comm_Ep_Em : ∀ v : V, Ep (Em v) - Em (Ep v) = (2 : ℂ) • H v
  /-- `K`-finiteness (`U(1)`-finiteness): `V` is spanned by its half-integer `U(1)` weight vectors. -/
  weight_span : Submodule.span ℂ {v : V | ∃ k : ℤ, H v = (((k : ℝ) / 2 : ℝ) : ℂ) • v} = ⊤
  /-- Harish-Chandra admissibility: each half-integer `U(1)` weight space is finite-dimensional. -/
  weight_finDim : ∀ k : ℤ, FiniteDimensional ℂ (LinearMap.ker (H - ((((k : ℝ) / 2 : ℝ) : ℂ) • LinearMap.id)))

namespace SU11UnitaryGKModule
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (M : SU11UnitaryGKModule V)

/-- Weight space of half-integer weight `k / 2` (`k : ℤ`). -/
def weightSpace (k : ℤ) : Submodule ℂ V :=
  LinearMap.ker (M.H - ((((k : ℝ) / 2 : ℝ) : ℂ) • LinearMap.id))

lemma mem_weightSpace {k : ℤ} {v : V} :
    v ∈ M.weightSpace k ↔ M.H v = (((k : ℝ) / 2 : ℝ) : ℂ) • v := by
  simp only [weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- Quadratic Casimir operator `Q = H² + (1/2)(Ep Em + Em Ep)` of `𝔰𝔲(1, 1)`. -/
def casimir : V →ₗ[ℂ] V :=
  M.H.comp M.H + ((1 / 2 : ℂ) • (M.Ep.comp M.Em + M.Em.comp M.Ep))

/-- Algebraic irreducibility of a `(𝔰𝔲(1, 1), U(1))`-module. -/
def IsIrreducible : Prop :=
  Nontrivial V ∧ ∀ S : Submodule ℂ V,
    (∀ v ∈ S, M.H v ∈ S) → (∀ v ∈ S, M.Ep v ∈ S) → (∀ v ∈ S, M.Em v ∈ S) → S = ⊥ ∨ S = ⊤

lemma Em_adj (u v : V) : ⟪u, M.Em v⟫_ℂ = -⟪M.Ep u, v⟫_ℂ := by
  have h := congr_arg (starRingEnd ℂ) (M.Ep_adj v u)
  rw [inner_conj_symm, map_neg, inner_conj_symm] at h
  exact neg_eq_iff_eq_neg.mp h.symm

lemma H_Ep_eq (v : V) : M.H (M.Ep v) = M.Ep (M.H v) + M.Ep v := by
  have h := M.comm_H_Ep v; rw [sub_eq_iff_eq_add] at h; rw [h, add_comm]

lemma H_Em_eq (v : V) : M.H (M.Em v) = M.Em (M.H v) - M.Em v := by
  have h := M.comm_H_Em v; rw [sub_eq_iff_eq_add] at h; rw [h, sub_eq_add_neg, add_comm]

lemma Ep_mem_weightSpace {k : ℤ} {v : V} (hv : v ∈ M.weightSpace k) :
    M.Ep v ∈ M.weightSpace (k + 2) := by
  rw [mem_weightSpace] at hv ⊢
  rw [M.H_Ep_eq, hv, map_smul]
  have h1 : (((k : ℝ) / 2 : ℝ) : ℂ) • M.Ep v + M.Ep v = ((((k : ℝ) / 2 : ℝ) : ℂ) + 1) • M.Ep v := by
    rw [add_smul, one_smul]
  rw [h1]; congr 1; push_cast; ring

lemma Em_mem_weightSpace {k : ℤ} {v : V} (hv : v ∈ M.weightSpace k) :
    M.Em v ∈ M.weightSpace (k - 2) := by
  rw [mem_weightSpace] at hv ⊢
  rw [M.H_Em_eq, hv, map_smul]
  have h1 : (((k : ℝ) / 2 : ℝ) : ℂ) • M.Em v - M.Em v = ((((k : ℝ) / 2 : ℝ) : ℂ) - 1) • M.Em v := by
    rw [sub_smul, one_smul]
  rw [h1]; congr 1; push_cast; ring

lemma weightSpace_orth {k₁ k₂ : ℤ} (hne : k₁ ≠ k₂) {u v : V}
    (hu : u ∈ M.weightSpace k₁) (hv : v ∈ M.weightSpace k₂) : ⟪u, v⟫_ℂ = 0 := by
  have h1 : ⟪u, M.H v⟫_ℂ = (((k₂ : ℝ) / 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ := by
    rw [M.mem_weightSpace.mp hv, inner_smul_right]
  have h2 : ⟪M.H u, v⟫_ℂ = (((k₁ : ℝ) / 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ := by
    rw [M.mem_weightSpace.mp hu, inner_smul_left, Complex.conj_ofReal]
  have hsub : ((((k₂ : ℝ) / 2 : ℝ) : ℂ) - (((k₁ : ℝ) / 2 : ℝ) : ℂ)) * ⟪u, v⟫_ℂ = 0 := by
    linear_combination h1.symm.trans ((M.H_herm u v).trans h2)
  refine (mul_eq_zero.mp hsub).resolve_left fun hc => hne ?_
  have hr : ((k₂ : ℝ) / 2) = ((k₁ : ℝ) / 2) := Complex.ofReal_injective (sub_eq_zero.mp hc)
  exact_mod_cast (by linarith : (k₁ : ℝ) = (k₂ : ℝ))

lemma casimir_eq_pos (v : V) : M.casimir v = M.H (M.H v) + M.H v + M.Em (M.Ep v) := by
  have hEpEm : M.Ep (M.Em v) = M.Em (M.Ep v) + (2 : ℂ) • M.H v := by
    have h := M.comm_Ep_Em v; rw [sub_eq_iff_eq_add] at h; rw [h, add_comm]
  simp only [casimir, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, hEpEm]
  rw [smul_add, smul_add, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  have h1 : (1 / 2 : ℂ) • M.Em (M.Ep v) + M.H v + (1 / 2 : ℂ) • M.Em (M.Ep v) = M.H v + M.Em (M.Ep v) := by
    rw [add_right_comm, ← add_smul]; norm_num; abel
  rw [h1, add_assoc]

lemma casimir_eq_neg (v : V) : M.casimir v = M.H (M.H v) - M.H v + M.Ep (M.Em v) := by
  have hEmEp : M.Em (M.Ep v) = M.Ep (M.Em v) - (2 : ℂ) • M.H v := by
    have h := M.comm_Ep_Em v; exact eq_sub_of_add_eq (by rw [← h]; abel)
  simp only [casimir, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, hEmEp]
  rw [smul_add, smul_sub, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  have h1 : (1 / 2 : ℂ) • M.Ep (M.Em v) + ((1 / 2 : ℂ) • M.Ep (M.Em v) - M.H v) = M.Ep (M.Em v) - M.H v := by
    rw [← add_sub_assoc, ← add_smul]; norm_num
  rw [h1]; abel

lemma casimir_herm (u v : V) : ⟪u, M.casimir v⟫_ℂ = ⟪M.casimir u, v⟫_ℂ := by
  simp only [casimir, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    inner_add_right, inner_add_left, inner_smul_right, inner_smul_left]
  rw [M.H_herm, M.H_herm, M.Ep_adj, M.Em_adj, M.Em_adj, M.Ep_adj]
  simp only [neg_neg, map_div₀, map_one, map_ofNat]

lemma casimir_comm_H (v : V) : M.casimir (M.H v) = M.H (M.casimir v) := by
  have hEmEp : M.H (M.Em (M.Ep v)) = M.Em (M.Ep (M.H v)) := by
    rw [M.H_Em_eq (M.Ep v), M.H_Ep_eq v, map_add]; abel
  rw [M.casimir_eq_pos, M.casimir_eq_pos, map_add, map_add, hEmEp]

lemma casimir_comm_Ep (v : V) : M.casimir (M.Ep v) = M.Ep (M.casimir v) := by
  have h2 : M.H (M.H (M.Ep v)) = M.Ep (M.H (M.H v)) + M.Ep (M.H v) + M.Ep (M.H v) + M.Ep v := by
    rw [M.H_Ep_eq v, map_add, M.H_Ep_eq (M.H v), M.H_Ep_eq v]; abel
  rw [M.casimir_eq_neg (M.Ep v), M.casimir_eq_pos v, h2, M.H_Ep_eq v, map_add, map_add]; abel

lemma casimir_comm_Em (v : V) : M.casimir (M.Em v) = M.Em (M.casimir v) := by
  have h2 : M.H (M.H (M.Em v)) = M.Em (M.H (M.H v)) - M.Em (M.H v) - M.Em (M.H v) + M.Em v := by
    rw [M.H_Em_eq v, map_sub, M.H_Em_eq (M.H v), M.H_Em_eq v]; abel
  rw [M.casimir_eq_pos (M.Em v), M.casimir_eq_neg v, h2, M.H_Em_eq v, map_add, map_sub]; abel

/-- **Casimir Schur's Lemma:** On any irreducible unitary `K`-finite `(𝔰𝔲(1, 1), U(1))`-module,
the Casimir `Q` acts as multiplication by a unique real scalar `q : ℝ`. -/
theorem casimir_is_scalar (hirr : M.IsIrreducible) :
    ∃! q : ℝ, ∀ v : V, M.casimir v = (q : ℂ) • v := by
  have hnt : Nontrivial V := hirr.1
  obtain ⟨k₀, v₀, hv₀_mem, hv₀_ne⟩ : ∃ (k₀ : ℤ) (v₀ : V), v₀ ∈ M.weightSpace k₀ ∧ v₀ ≠ 0 := by
    by_contra h; push Not at h
    have hbot : Submodule.span ℂ {v : V | ∃ k : ℤ, M.H v = (((k : ℝ) / 2 : ℝ) : ℂ) • v} = ⊥ :=
      Submodule.span_eq_bot.mpr fun v ⟨k, hk⟩ => h k v (M.mem_weightSpace.mpr hk)
    rw [M.weight_span] at hbot
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact hx ((Submodule.mem_bot ℂ).mp (hbot ▸ trivial))
  have : FiniteDimensional ℂ (M.weightSpace k₀) := M.weight_finDim k₀
  have : Nontrivial (M.weightSpace k₀) := ⟨⟨⟨v₀, hv₀_mem⟩, 0, fun h => hv₀_ne (congr_arg Subtype.val h)⟩⟩
  let Qrest : Module.End ℂ (M.weightSpace k₀) := M.casimir.restrict fun v hv => by
    rw [M.mem_weightSpace] at hv ⊢; rw [← M.casimir_comm_H, hv, map_smul]
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue Qrest
  obtain ⟨⟨e, he_mem⟩, he_eig⟩ := hμ.exists_hasEigenvector
  have he_nz : e ≠ 0 := fun h0 => he_eig.2 (Subtype.ext h0)
  have he_Q : M.casimir e = μ • e := congr_arg Subtype.val he_eig.apply_eq_smul
  have hμ_real : star μ = μ := by
    have h1 := M.casimir_herm e e
    rw [he_Q, inner_smul_right, inner_smul_left] at h1
    exact mul_right_cancel₀ (inner_self_ne_zero.mpr he_nz) (by simpa [Complex.star_def] using h1.symm)
  set q : ℝ := μ.re
  have hμ_eq : μ = (q : ℂ) := Complex.ext rfl (by
    have := congr_arg Complex.im hμ_real; simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]; linarith)
  rw [hμ_eq] at he_Q
  let S : Submodule ℂ V := LinearMap.ker (M.casimir - ((q : ℂ) • LinearMap.id))
  have hS_ne : S ≠ ⊥ := fun hbot => he_nz ((Submodule.mem_bot ℂ).mp (hbot ▸ by simp [S, LinearMap.mem_ker, he_Q]))
  have hS_top : S = ⊤ := (hirr.2 S
    (fun v hv => by simp only [S, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢; rw [M.casimir_comm_H, hv, map_smul])
    (fun v hv => by simp only [S, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢; rw [M.casimir_comm_Ep, hv, map_smul])
    (fun v hv => by simp only [S, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢; rw [M.casimir_comm_Em, hv, map_smul])).resolve_left hS_ne
  refine ⟨q, fun v => ?_, fun q' hq' => ?_⟩
  · have hv : v ∈ S := hS_top ▸ trivial; simpa [S, LinearMap.mem_ker, sub_eq_zero] using hv
  · have h1 := hq' e; rw [he_Q] at h1; exact Complex.ofReal_injective (smul_left_injective ℂ he_nz h1.symm)

lemma Em_Ep_weight {q : ℝ} (hQ : ∀ v : V, M.casimir v = (q : ℂ) • v) {k : ℤ} {v : V}
    (hv : v ∈ M.weightSpace k) :
    M.Em (M.Ep v) = (((q - ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) : ℝ) : ℂ)) • v := by
  have hHv := M.mem_weightSpace.mp hv
  have hc := M.casimir_eq_pos v; rw [hQ v, hHv, map_smul, hHv, smul_smul] at hc
  have hsub : M.Em (M.Ep v) = ((q : ℂ) - (((k : ℝ) / 2 : ℝ) : ℂ) * (((k : ℝ) / 2 : ℝ) : ℂ) - (((k : ℝ) / 2 : ℝ) : ℂ)) • v := by
    rw [sub_smul, sub_smul, hc]; abel
  rw [hsub]; congr 1; push_cast; ring

lemma Ep_Em_weight {q : ℝ} (hQ : ∀ v : V, M.casimir v = (q : ℂ) • v) {k : ℤ} {v : V}
    (hv : v ∈ M.weightSpace k) :
    M.Ep (M.Em v) = (((q - ((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) : ℝ) : ℂ)) • v := by
  have hHv := M.mem_weightSpace.mp hv
  have hc := M.casimir_eq_neg v; rw [hQ v, hHv, map_smul, hHv, smul_smul] at hc
  have hsub : M.Ep (M.Em v) = ((q : ℂ) - (((k : ℝ) / 2 : ℝ) : ℂ) * (((k : ℝ) / 2 : ℝ) : ℂ) + (((k : ℝ) / 2 : ℝ) : ℂ)) • v := by
    rw [add_smul, sub_smul, hc]; abel
  rw [hsub]; congr 1; push_cast; ring

/-- Exact transition norm squared for `Ep` on `v ∈ W_k`: `‖Ep v‖² = (m(m + 1) - q) ‖v‖²`. -/
lemma norm_sq_Ep_weight {q : ℝ} (hQ : ∀ v : V, M.casimir v = (q : ℂ) • v) {k : ℤ} {v : V}
    (hv : v ∈ M.weightSpace k) :
    ‖M.Ep v‖ ^ 2 = (((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - q) * ‖v‖ ^ 2 := by
  have hin : ⟪M.Ep v, M.Ep v⟫_ℂ = -⟪v, M.Em (M.Ep v)⟫_ℂ := by rw [M.Em_adj, neg_neg]
  rw [M.Em_Ep_weight hQ hv, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hin
  have hcast : ((‖M.Ep v‖ ^ 2 : ℝ) : ℂ) = (((-(q - ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1)) * ‖v‖ ^ 2 : ℝ) : ℂ)) := by
    have hin' : ((‖M.Ep v‖ : ℂ) ^ 2) = -((((q - ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) : ℝ) : ℂ)) * ((‖v‖ : ℂ) ^ 2)) := hin
    rw [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, hin']; ring
  linarith [Complex.ofReal_injective hcast]

/-- Exact transition norm squared for `Em` on `v ∈ W_k`: `‖Em v‖² = (m(m - 1) - q) ‖v‖²`. -/
lemma norm_sq_Em_weight {q : ℝ} (hQ : ∀ v : V, M.casimir v = (q : ℂ) • v) {k : ℤ} {v : V}
    (hv : v ∈ M.weightSpace k) :
    ‖M.Em v‖ ^ 2 = (((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) - q) * ‖v‖ ^ 2 := by
  have hin : ⟪M.Em v, M.Em v⟫_ℂ = -⟪v, M.Ep (M.Em v)⟫_ℂ := by rw [M.Ep_adj, neg_neg]
  rw [M.Ep_Em_weight hQ hv, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hin
  have hcast : ((‖M.Em v‖ ^ 2 : ℝ) : ℂ) = (((-(q - ((k : ℝ) / 2) * ((k : ℝ) / 2 - 1)) * ‖v‖ ^ 2 : ℝ) : ℂ)) := by
    have hin' : ((‖M.Em v‖ : ℂ) ^ 2) = -((((q - ((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) : ℝ) : ℂ)) * ((‖v‖ : ℂ) ^ 2)) := hin
    rw [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, hin']; ring
  linarith [Complex.ofReal_injective hcast]

end SU11UnitaryGKModule

end
end SymmetryPhysics.Spacetime.Wigner
