/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SU11GKOps
import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11BargmannClass
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Unconditional Hilbert-Space Classification & Global Unitary Rigidity for `SU(1, 1)`

Completes the Harish-Chandra bridge for `SU(1, 1)` via real-analytic vector bounds (`analytic_eq_zero_of_derivs_zero`):
1. **Uniform Cauchy Analytic Bound (`su11_boost_iter_bound`):**
   On any `H, Ep, Em`-invariant subspace `S₀` where the Casimir `Q` acts as a real scalar `q`,
   every vector `v ∈ S₀` satisfies `‖(Ep + Em)^[n] v‖ ≤ B^n * n! * ‖v‖` for an explicit `B ≥ 0`.
2. **Algebraic Irreducibility (`su11IrredToGKModule_isIrreducible`):**
   For EVERY strongly continuous topologically irreducible unitary representation `(H, U)` of
   `SU(1, 1)`, the canonical admissible `(𝔰𝔲(1, 1), U(1))`-module `su11IrredToGKModule U hU hirr`
   is algebraically irreducible.
3. **Unconditional Bargmann Classification (`su11_unconditional_gk_classification`):**
   Every strongly continuous topologically irreducible unitary representation `(H, U)` of
   `SU(1, 1)` has `dim_ℂ H(k) ≤ 1` for all `k : ℤ` and its canonical `(𝔰𝔲(1, 1), U(1))`-module is
   unitarily `(𝔤, K)`-isomorphic to `bargmannModel F` for a **unique** `F : BargmannFamily`.
4. **Global Hilbert-Space Unitary Rigidity (`su11_global_unitary_equiv_of_same_family`):**
   Any two strongly continuous topologically irreducible unitary Hilbert-space representations of
   `SU(1, 1)` classified by the same `F : BargmannFamily` are **globally unitarily equivalent**
   as group representations (`∃ V : H₁ ≃ₗᵢ[ℂ] H₂, ∀ g x, V (U₁ g x) = U₂ g (V x)`).

Note on scope: This completes the unconditional unitary Hilbert-space classification of `SU(1, 1)`.
For the full tachyonic `PoincareCover` orbit (`p² < 0`), establishing that every spacelike
`PoincareCover` representation is induced from `SU(1, 1)` remains a separate Mackey imprimitivity step.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory Filter Topology
open scoped Matrix InnerProductSpace
noncomputable section

section SU11Bridge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Section 1: Weight Decomposition & Uniform Cauchy Analytic Vector Bound -/

private lemma su11_weight_decomp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SU11UnitaryGKModule V) (v : V) :
    ∃ (R : ℕ) (w : ℤ → V), (∀ k : ℤ, w k ∈ M.weightSpace k) ∧
      v = ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), w k := by
  have hmem : v ∈ Submodule.span ℂ {x : V | ∃ k : ℤ, M.H x = (((k : ℝ) / 2 : ℝ) : ℂ) • x} :=
    M.weight_span ▸ trivial
  refine Submodule.span_induction (p := fun y _ => ∃ (R : ℕ) (w : ℤ → V),
      (∀ k : ℤ, w k ∈ M.weightSpace k) ∧ y = ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), w k) ?_ ?_ ?_ ?_ hmem
  · rintro x ⟨k, hk⟩
    refine ⟨k.natAbs, fun j => if j = k then x else 0, fun j => by
      dsimp only; split_ifs with hjk
      · subst hjk; exact M.mem_weightSpace.mpr hk
      · exact Submodule.zero_mem _, ?_⟩
    have hk_mem : k ∈ Finset.Icc (-(k.natAbs : ℤ)) (k.natAbs : ℤ) := Finset.mem_Icc.mpr (by omega)
    rw [Finset.sum_eq_single k (fun j _ hjk => if_neg hjk) (fun h => absurd hk_mem h), if_pos rfl]
  · exact ⟨0, fun _ => 0, fun _ => Submodule.zero_mem _, by simp⟩
  · rintro a b _ _ ⟨Ra, wa, hwa, rfl⟩ ⟨Rb, wb, hwb, rfl⟩
    let R := max Ra Rb
    refine ⟨R, fun k => (if k ∈ Finset.Icc (-(Ra : ℤ)) (Ra : ℤ) then wa k else 0) +
        (if k ∈ Finset.Icc (-(Rb : ℤ)) (Rb : ℤ) then wb k else 0),
      fun k => Submodule.add_mem _ (by split_ifs; exact hwa k; exact Submodule.zero_mem _)
        (by split_ifs; exact hwb k; exact Submodule.zero_mem _), ?_⟩
    rw [Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.Icc_subset_Icc (by omega) (by omega))]
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.Icc_subset_Icc (by omega) (by omega))]
  · rintro c a _ ⟨Ra, wa, hwa, rfl⟩
    exact ⟨Ra, fun k => c • wa k, fun k => Submodule.smul_mem _ c (hwa k), Finset.smul_sum⟩

/-- Lagrange projection: if `S` is `H`-invariant, every weight component of any `v ∈ S` lies in `S`. -/
private lemma su11_weight_components_mem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SU11UnitaryGKModule V) {S : Submodule ℂ V} (hS_H : ∀ v ∈ S, M.H v ∈ S) :
    ∀ (t : Finset ℤ) (w : ℤ → V), (∀ j ∈ t, w j ∈ M.weightSpace j) →
      (∑ j ∈ t, w j) ∈ S → ∀ j ∈ t, w j ∈ S := by
  intro t; induction t using Finset.induction_on with
  | empty => intro _ _ _ j hj; exact absurd hj (Finset.notMem_empty _)
  | insert a t ha ih =>
    intro w hw hsum j hj
    let w' : ℤ → V := fun m => ((((m : ℝ) / 2 : ℝ) : ℂ) - (((a : ℝ) / 2 : ℝ) : ℂ)) • w m
    have hw' : ∀ m ∈ t, w' m ∈ M.weightSpace m := fun m hm =>
      Submodule.smul_mem _ _ (hw m (Finset.mem_insert_of_mem hm))
    have hsum' : ∑ m ∈ t, w' m ∈ S := by
      have heq : ∑ m ∈ t, w' m = M.H (∑ m ∈ insert a t, w m) - (((a : ℝ) / 2 : ℝ) : ℂ) • ∑ m ∈ insert a t, w m := by
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha,
          M.mem_weightSpace.mp (hw a (Finset.mem_insert_self a t)), sub_self, zero_add]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [M.mem_weightSpace.mp (hw m (Finset.mem_insert_of_mem hm)), ← sub_smul]
      rw [heq]; exact S.sub_mem (hS_H _ hsum) (S.smul_mem _ hsum)
    have ht_mem : ∀ m ∈ t, w m ∈ S := fun m hm => by
      have hwm' := ih w' hw' hsum' m hm
      let c : ℂ := (((m : ℝ) / 2 : ℝ) : ℂ) - (((a : ℝ) / 2 : ℝ) : ℂ)
      have hne : c ≠ 0 := fun h0 => (ne_of_mem_of_not_mem hm ha) <| by
        have hr := Complex.ofReal_injective (sub_eq_zero.mp h0)
        exact_mod_cast (by linarith : (m : ℝ) = (a : ℝ))
      have hsmul := S.smul_mem c⁻¹ hwm'
      have heq' : c⁻¹ • w' m = w m := by dsimp [w', c]; rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      rwa [heq'] at hsmul
    rcases Finset.mem_insert.mp hj with hja | hjt
    · subst hja
      have hrest : ∑ m ∈ t, w m ∈ S := S.sum_mem ht_mem
      rw [Finset.sum_insert ha] at hsum
      have hwa : w j = (w j + ∑ m ∈ t, w m) - ∑ m ∈ t, w m := by abel
      rw [hwa]; exact S.sub_mem hsum hrest
    · exact ht_mem j hjt

private lemma su11_orth_norm_sq_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SU11UnitaryGKModule V) (s : Finset ℤ) (w : ℤ → V) (hw : ∀ k ∈ s, w k ∈ M.weightSpace k) :
    ‖∑ k ∈ s, w k‖ ^ 2 = ∑ k ∈ s, ‖w k‖ ^ 2 := by
  have h1 : ⟪∑ k ∈ s, w k, ∑ k ∈ s, w k⟫_ℂ = ∑ k ∈ s, ⟪w k, w k⟫_ℂ := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun k hk => ?_
    rw [inner_sum, Finset.sum_eq_single k
      (fun j hj hjk => M.weightSpace_orth (Ne.symm hjk) (hw k hk) (hw j hj))
      (fun h => absurd hk h)]
  have h2 := congr_arg Complex.re h1
  simpa [inner_self_eq_norm_sq_to_K, Complex.re_sum, sq, RCLike.ofReal_eq_complex_ofReal] using h2

/-- **Uniform Cauchy Bound for `(Ep + Em)^[n]`:**
On any `SU11UnitaryGKModule V` and any `H, Ep, Em`-invariant subspace `S₀` where `M.casimir = q • id`,
every vector `v ∈ S₀` satisfies `‖(M.Ep + M.Em)^[n] v‖ ≤ B^n * n! * ‖v‖` for all `n : ℕ`. -/
theorem su11_boost_iter_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SU11UnitaryGKModule V) (S₀ : Submodule ℂ V) (q : ℝ)
    (hS_H : ∀ v ∈ S₀, M.H v ∈ S₀) (hS_Ep : ∀ v ∈ S₀, M.Ep v ∈ S₀) (hS_Em : ∀ v ∈ S₀, M.Em v ∈ S₀)
    (hQ : ∀ v ∈ S₀, M.casimir v = (q : ℂ) • v) {v : V} (hv : v ∈ S₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖((M.Ep + M.Em : V →ₗ[ℂ] V)^[n]) v‖ ≤ B ^ n * (n.factorial : ℝ) * ‖v‖ := by
  let C : ℝ := |q| + 2
  have hC : 2 ≤ C := by dsimp [C]; linarith [abs_nonneg q]
  -- One-step norm bound on vectors in `S₀` supported on `[-R, R]`.
  have hstep : ∀ (R : ℕ) (x : V), x ∈ S₀ →
      (∃ w : ℤ → V, (∀ k : ℤ, w k ∈ M.weightSpace k) ∧ x = ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), w k) →
      (M.Ep + M.Em) x ∈ S₀ ∧
      (∃ w' : ℤ → V, (∀ k : ℤ, w' k ∈ M.weightSpace k) ∧
        (M.Ep + M.Em) x = ∑ k ∈ Finset.Icc (-((R + 2 : ℕ) : ℤ)) ((R + 2 : ℕ) : ℤ), w' k) ∧
      ‖(M.Ep + M.Em) x‖ ≤ (2 * ((R : ℝ) + C)) * ‖x‖ := by
    intro R x hxS ⟨w, hw, hx_eq⟩
    have hw_S₀ : ∀ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), w k ∈ S₀ :=
      su11_weight_components_mem M hS_H _ w (fun k _ => hw k) (hx_eq ▸ hxS)
    have hEp_sq : ‖M.Ep x‖ ^ 2 ≤ ((R : ℝ) + C) ^ 2 * ‖x‖ ^ 2 := by
      have hEp_sum : M.Ep x = ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), M.Ep (w k) := by rw [hx_eq, map_sum]
      have hEp_orth : ‖M.Ep x‖ ^ 2 = ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ‖M.Ep (w k)‖ ^ 2 := by
        rw [hEp_sum]
        have h1 : ⟪∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), M.Ep (w k), ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), M.Ep (w k)⟫_ℂ =
            ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ⟪M.Ep (w k), M.Ep (w k)⟫_ℂ := by
          rw [sum_inner]; refine Finset.sum_congr rfl fun k hk => ?_
          rw [inner_sum, Finset.sum_eq_single k
            (fun j hj hjk => M.weightSpace_orth (by omega : k + 2 ≠ j + 2)
              (M.Ep_mem_weightSpace (hw k)) (M.Ep_mem_weightSpace (hw j)))
            (fun h => absurd hk h)]
        have h2 := congr_arg Complex.re h1
        simpa [inner_self_eq_norm_sq_to_K, Complex.re_sum, sq, RCLike.ofReal_eq_complex_ofReal] using h2
      rw [hEp_orth, hx_eq, su11_orth_norm_sq_sum M _ w (fun k _ => hw k), Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkw := hw k; have hkS := hw_S₀ k hk
      have hnorm_wk : ‖M.Ep (w k)‖ ^ 2 = (((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - q) * ‖w k‖ ^ 2 := by
        have hin : ⟪M.Ep (w k), M.Ep (w k)⟫_ℂ = -⟪w k, M.Em (M.Ep (w k))⟫_ℂ := by rw [M.Em_adj, neg_neg]
        have hEmEp : M.Em (M.Ep (w k)) = (((q - ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) : ℝ) : ℂ)) • w k := by
          have hHv := M.mem_weightSpace.mp hkw
          have hc := M.casimir_eq_pos (w k); rw [hQ (w k) hkS, hHv, map_smul, hHv, smul_smul] at hc
          have hsub : M.Em (M.Ep (w k)) = ((q : ℂ) - (((k : ℝ) / 2 : ℝ) : ℂ) * (((k : ℝ) / 2 : ℝ) : ℂ) - (((k : ℝ) / 2 : ℝ) : ℂ)) • w k := by
            rw [sub_smul, sub_smul, hc]; abel
          rw [hsub]; congr 1; push_cast; ring
        rw [hEmEp, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hin
        have hcast : ((‖M.Ep (w k)‖ ^ 2 : ℝ) : ℂ) = (((-(q - ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1)) * ‖w k‖ ^ 2 : ℝ) : ℂ)) := by
          have hin' : ((‖M.Ep (w k)‖ : ℂ) ^ 2) = -((((q - ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) : ℝ) : ℂ)) * ((‖w k‖ : ℂ) ^ 2)) := hin
          rw [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, hin']; ring
        linarith [Complex.ofReal_injective hcast]
      rw [hnorm_wk]
      have hk_le : |(k : ℝ)| ≤ (R : ℝ) := by
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
      have hfac : ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - q ≤ ((R : ℝ) + C) ^ 2 := by
        have hk1 : (k : ℝ) / 2 ≤ (R : ℝ) := by linarith [(abs_le.mp hk_le).2, Nat.cast_nonneg (α := ℝ) R]
        have hk2 : -((R : ℝ)) ≤ (k : ℝ) / 2 := by linarith [(abs_le.mp hk_le).1, Nat.cast_nonneg (α := ℝ) R]
        have hsq : ((k : ℝ) / 2) ^ 2 ≤ (R : ℝ) ^ 2 := by nlinarith
        have hq : -q ≤ |q| := neg_le_abs q
        dsimp [C]; nlinarith [Nat.cast_nonneg (α := ℝ) R, abs_nonneg q]
      exact mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
    have hEm_sq : ‖M.Em x‖ ^ 2 ≤ ((R : ℝ) + C) ^ 2 * ‖x‖ ^ 2 := by
      have hEm_sum : M.Em x = ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), M.Em (w k) := by rw [hx_eq, map_sum]
      have hEm_orth : ‖M.Em x‖ ^ 2 = ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ‖M.Em (w k)‖ ^ 2 := by
        rw [hEm_sum]
        have h1 : ⟪∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), M.Em (w k), ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), M.Em (w k)⟫_ℂ =
            ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ⟪M.Em (w k), M.Em (w k)⟫_ℂ := by
          rw [sum_inner]; refine Finset.sum_congr rfl fun k hk => ?_
          rw [inner_sum, Finset.sum_eq_single k
            (fun j hj hjk => M.weightSpace_orth (by omega : k - 2 ≠ j - 2)
              (M.Em_mem_weightSpace (hw k)) (M.Em_mem_weightSpace (hw j)))
            (fun h => absurd hk h)]
        have h2 := congr_arg Complex.re h1
        simpa [inner_self_eq_norm_sq_to_K, Complex.re_sum, sq, RCLike.ofReal_eq_complex_ofReal] using h2
      rw [hEm_orth, hx_eq, su11_orth_norm_sq_sum M _ w (fun k _ => hw k), Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkw := hw k; have hkS := hw_S₀ k hk
      have hnorm_wk : ‖M.Em (w k)‖ ^ 2 = (((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) - q) * ‖w k‖ ^ 2 := by
        have hin : ⟪M.Em (w k), M.Em (w k)⟫_ℂ = -⟪w k, M.Ep (M.Em (w k))⟫_ℂ := by rw [M.Ep_adj, neg_neg]
        have hEpEm : M.Ep (M.Em (w k)) = (((q - ((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) : ℝ) : ℂ)) • w k := by
          have hHv := M.mem_weightSpace.mp hkw
          have hc := M.casimir_eq_neg (w k); rw [hQ (w k) hkS, hHv, map_smul, hHv, smul_smul] at hc
          have hsub : M.Ep (M.Em (w k)) = ((q : ℂ) - (((k : ℝ) / 2 : ℝ) : ℂ) * (((k : ℝ) / 2 : ℝ) : ℂ) + (((k : ℝ) / 2 : ℝ) : ℂ)) • w k := by
            rw [add_smul, sub_smul, hc]; abel
          rw [hsub]; congr 1; push_cast; ring
        rw [hEpEm, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hin
        have hcast : ((‖M.Em (w k)‖ ^ 2 : ℝ) : ℂ) = (((-(q - ((k : ℝ) / 2) * ((k : ℝ) / 2 - 1)) * ‖w k‖ ^ 2 : ℝ) : ℂ)) := by
          have hin' : ((‖M.Em (w k)‖ : ℂ) ^ 2) = -((((q - ((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) : ℝ) : ℂ)) * ((‖w k‖ : ℂ) ^ 2)) := hin
          rw [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, hin']; ring
        linarith [Complex.ofReal_injective hcast]
      rw [hnorm_wk]
      have hk_le : |(k : ℝ)| ≤ (R : ℝ) := by
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
      have hfac : ((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) - q ≤ ((R : ℝ) + C) ^ 2 := by
        have hk1 : (k : ℝ) / 2 ≤ (R : ℝ) := by linarith [(abs_le.mp hk_le).2, Nat.cast_nonneg (α := ℝ) R]
        have hk2 : -((R : ℝ)) ≤ (k : ℝ) / 2 := by linarith [(abs_le.mp hk_le).1, Nat.cast_nonneg (α := ℝ) R]
        have hsq : ((k : ℝ) / 2) ^ 2 ≤ (R : ℝ) ^ 2 := by nlinarith
        have hq : -q ≤ |q| := neg_le_abs q
        dsimp [C]; nlinarith [Nat.cast_nonneg (α := ℝ) R, abs_nonneg q]
      exact mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
    have hRC_nn : 0 ≤ (R : ℝ) + C := by linarith [Nat.cast_nonneg (α := ℝ) R]
    have hEp_le : ‖M.Ep x‖ ≤ ((R : ℝ) + C) * ‖x‖ := by
      have h1 : ‖M.Ep x‖ ^ 2 ≤ (((R : ℝ) + C) * ‖x‖) ^ 2 := by rw [mul_pow]; exact hEp_sq
      nlinarith [norm_nonneg (M.Ep x), mul_nonneg hRC_nn (norm_nonneg x)]
    have hEm_le : ‖M.Em x‖ ≤ ((R : ℝ) + C) * ‖x‖ := by
      have h1 : ‖M.Em x‖ ^ 2 ≤ (((R : ℝ) + C) * ‖x‖) ^ 2 := by rw [mul_pow]; exact hEm_sq
      nlinarith [norm_nonneg (M.Em x), mul_nonneg hRC_nn (norm_nonneg x)]
    refine ⟨S₀.add_mem (hS_Ep x hxS) (hS_Em x hxS), ?_, ?_⟩
    · refine ⟨fun j => (if j - 2 ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) then M.Ep (w (j - 2)) else 0) +
          (if j + 2 ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) then M.Em (w (j + 2)) else 0), fun j => ?_, ?_⟩
      · refine Submodule.add_mem _ ?_ ?_
        · split_ifs
          · simpa [sub_add_cancel] using M.Ep_mem_weightSpace (hw (j - 2))
          · exact Submodule.zero_mem _
        · split_ifs
          · simpa [add_sub_cancel_right] using M.Em_mem_weightSpace (hw (j + 2))
          · exact Submodule.zero_mem _
      · rw [LinearMap.add_apply, hx_eq, map_sum, map_sum, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_bij (fun k _ => k + 2) (fun k hk => ?_) (fun _ _ _ _ h => by omega)
            (fun j hj => ⟨j - 2, (Finset.mem_filter.mp hj).2, by omega⟩) (fun k _ => by simp)
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩; omega), by simpa using hk⟩
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_bij (fun k _ => k - 2) (fun k hk => ?_) (fun _ _ _ _ h => by omega)
            (fun j hj => ⟨j + 2, (Finset.mem_filter.mp hj).2, by omega⟩) (fun k _ => by simp)
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩; omega), by simpa using hk⟩
    · calc ‖(M.Ep + M.Em) x‖ = ‖M.Ep x + M.Em x‖ := rfl
        _ ≤ ‖M.Ep x‖ + ‖M.Em x‖ := norm_add_le _ _
        _ ≤ ((R : ℝ) + C) * ‖x‖ + ((R : ℝ) + C) * ‖x‖ := add_le_add hEp_le hEm_le
        _ = 2 * ((R : ℝ) + C) * ‖x‖ := by ring
  obtain ⟨R₀, w₀, hw₀, hv_eq⟩ := su11_weight_decomp M v
  let B : ℝ := 2 * ((R₀ : ℝ) + C + 2)
  have hB_nn : 0 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) R₀]
  have hind : ∀ n : ℕ, ((M.Ep + M.Em : V →ₗ[ℂ] V)^[n]) v ∈ S₀ ∧
      (∃ w : ℤ → V, (∀ k : ℤ, w k ∈ M.weightSpace k) ∧
        ((M.Ep + M.Em : V →ₗ[ℂ] V)^[n]) v = ∑ k ∈ Finset.Icc (-((R₀ + 2 * n : ℕ) : ℤ)) ((R₀ + 2 * n : ℕ) : ℤ), w k) ∧
      ‖((M.Ep + M.Em : V →ₗ[ℂ] V)^[n]) v‖ ≤ B ^ n * (n.factorial : ℝ) * ‖v‖ := fun n => by
    induction n with
    | zero => exact ⟨hv, ⟨w₀, hw₀, by simpa using hv_eq⟩, by simp⟩
    | succ n ih =>
      rcases ih with ⟨hS_n, hdec_n, hnorm_n⟩
      rw [Function.iterate_succ_apply']
      rcases hstep (R₀ + 2 * n) _ hS_n hdec_n with ⟨hS_s, hdec_s, hnorm_s⟩
      refine ⟨hS_s, ?_, ?_⟩
      · simpa only [show R₀ + 2 * (n + 1) = R₀ + 2 * n + 2 by omega] using hdec_s
      · have hfac : 2 * (((R₀ + 2 * n : ℕ) : ℝ) + C) ≤ B * ((n + 1 : ℕ) : ℝ) := by
          dsimp [B]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) R₀, Nat.cast_nonneg (α := ℝ) n]
        calc ‖(M.Ep + M.Em) (((M.Ep + M.Em : V →ₗ[ℂ] V)^[n]) v)‖
            ≤ 2 * (((R₀ + 2 * n : ℕ) : ℝ) + C) * ‖((M.Ep + M.Em : V →ₗ[ℂ] V)^[n]) v‖ := hnorm_s
          _ ≤ (B * ((n + 1 : ℕ) : ℝ)) * (B ^ n * (n.factorial : ℝ) * ‖v‖) :=
              mul_le_mul hfac hnorm_n (norm_nonneg _) (mul_nonneg hB_nn (Nat.cast_nonneg _))
          _ = B ^ (n + 1) * ((n + 1).factorial : ℝ) * ‖v‖ := by
              rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
  exact ⟨B, hB_nn, fun n => (hind n).2.2⟩

/-! ### Section 2: Algebraic Irreducibility of `su11IrredToGKModule` -/

/-- **Algebraic Irreducibility Theorem for `SU(1, 1)`:**
For EVERY strongly continuous topologically irreducible unitary representation `(H, U)` of
`SU(1, 1)`, the canonical admissible `(𝔰𝔲(1, 1), U(1))`-module `su11IrredToGKModule U hU hirr`
is algebraically irreducible. -/
theorem su11IrredToGKModule_isIrreducible (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) :
    (su11IrredToGKModule U hU hirr).IsIrreducible := by
  let M := su11IrredToGKModule U hU hirr
  have hnt : Nontrivial (SU11KFinite U) := by
    have : Nontrivial H := hirr.1
    obtain ⟨x, hx0⟩ := exists_ne (0 : H)
    obtain ⟨k, hk⟩ := su11_exists_weightProj_ne_zero U hU hx0
    exact ⟨⟨⟨su11WeightProj U hU k x, Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, su11WeightProj_mem U hU k x⟩)⟩,
      0, fun h => hk (congr_arg Subtype.val h)⟩⟩
  refine ⟨hnt, fun S hS_H hS_Ep hS_Em => ?_⟩
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨x₀, hx₀S, hx₀0⟩ : ∃ x ∈ S, x ≠ 0 := by
      by_contra h; push Not at h; exact hbot (eq_bot_iff.mpr h)
    obtain ⟨k₀, v₀, hv₀S, hv₀W, hv₀0⟩ := exists_weight_vec_of_H_inv M hS_H hx₀S hx₀0
    have hdim_le1 : ∀ k : ℤ, Module.finrank ℂ (M.weightSpace k) ≤ 1 := fun k => by
      have : FiniteDimensional ℂ (su11WeightSpace U k) := (su11_irred_weightSpace_finrank_le_one U hU hirr k).1
      let f : M.weightSpace k →ₗ[ℂ] su11WeightSpace U k :=
        { toFun := fun v => ⟨v.1.1, (su11IrredToGKModule_weightSpace_iff U hU hirr k v.1).mp v.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective f := fun a b hab =>
        Subtype.ext (Subtype.ext (congr_arg (Subtype.val : su11WeightSpace U k → H) hab))
      exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (su11_irred_weightSpace_finrank_le_one U hU hirr k).2
    -- `M.casimir` preserves the 1D space `M.weightSpace k₀`, so `M.casimir v₀ = q • v₀` for some `q : ℝ`.
    have hQv₀W : M.casimir v₀ ∈ M.weightSpace k₀ := by
      rw [M.mem_weightSpace, ← M.casimir_comm_H, M.mem_weightSpace.mp hv₀W, map_smul]
    have hspan_v₀ : Submodule.span ℂ ({(⟨v₀, hv₀W⟩ : M.weightSpace k₀)} : Set (M.weightSpace k₀)) = ⊤ := by
      have : FiniteDimensional ℂ (M.weightSpace k₀) := M.weight_finDim k₀
      have hpos : 0 < Module.finrank ℂ (M.weightSpace k₀) :=
        Module.finrank_pos_iff.mpr ⟨⟨⟨v₀, hv₀W⟩, 0, fun h => hv₀0 (congr_arg Subtype.val h)⟩⟩
      exact Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_singleton (fun h => hv₀0 (congr_arg Subtype.val h))]; have := hdim_le1 k₀; omega)
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp
      (hspan_v₀.symm ▸ Submodule.mem_top : (⟨M.casimir v₀, hQv₀W⟩ : M.weightSpace k₀) ∈ _)
    have hQv₀ : M.casimir v₀ = μ • v₀ := (congr_arg Subtype.val hμ).symm
    have hμ_real : star μ = μ := by
      have h1 := M.casimir_herm v₀ v₀; rw [hQv₀, inner_smul_right, inner_smul_left] at h1
      exact mul_right_cancel₀ (inner_self_ne_zero.mpr hv₀0) (by simpa [Complex.star_def] using h1.symm)
    set q : ℝ := μ.re
    have hμq : μ = (q : ℂ) := Complex.ext rfl (by
      have := congr_arg Complex.im hμ_real; simp only [Complex.star_def, Complex.conj_im] at this
      simp only [Complex.ofReal_im]; linarith)
    rw [hμq] at hQv₀
    let Qop : SU11KFinite U →ₗ[ℂ] SU11KFinite U := M.casimir - (q : ℂ) • LinearMap.id
    let S₀ : Submodule ℂ (SU11KFinite U) := S ⊓ LinearMap.ker Qop
    have hS₀_Q : ∀ v ∈ S₀, M.casimir v = (q : ℂ) • v := fun v hv => sub_eq_zero.mp hv.2
    have hS₀_H : ∀ v ∈ S₀, M.H v ∈ S₀ := fun v hv =>
      ⟨hS_H v hv.1, by change Qop (M.H v) = 0; simp [Qop, M.casimir_comm_H, hS₀_Q v hv]⟩
    have hS₀_Ep : ∀ v ∈ S₀, M.Ep v ∈ S₀ := fun v hv =>
      ⟨hS_Ep v hv.1, by change Qop (M.Ep v) = 0; simp [Qop, M.casimir_comm_Ep, hS₀_Q v hv]⟩
    have hS₀_Em : ∀ v ∈ S₀, M.Em v ∈ S₀ := fun v hv =>
      ⟨hS_Em v hv.1, by change Qop (M.Em v) = 0; simp [Qop, M.casimir_comm_Em, hS₀_Q v hv]⟩
    have hv₀_S₀ : v₀ ∈ S₀ := ⟨hv₀S, by change Qop v₀ = 0; simp [Qop, hQv₀]⟩
    -- Take the Hilbert-space closure `Kcl` of `S₀` inside `H` and prove `U(G)`-invariance via `KAK`.
    let Kcl : Submodule ℂ H := (S₀.map (SU11KFinite U).subtype).topologicalClosure
    have hKcl_cl : IsClosed (Kcl : Set H) := Submodule.isClosed_topologicalClosure _
    have : CompleteSpace Kcl := hKcl_cl.completeSpace_coe
    have hKcl_rot : ∀ (θ : ℝ) (x : H), x ∈ Kcl → U (su11Rot θ) x ∈ Kcl := fun θ x hx => by
      have hsub : ∀ y ∈ S₀.map (SU11KFinite U).subtype, U (su11Rot θ) y ∈ Kcl := by
        rintro _ ⟨v, hvS₀, rfl⟩
        obtain ⟨R, w, hw, hv_eq⟩ := su11_weight_decomp M v
        have hw_S₀ := su11_weight_components_mem M hS₀_H _ w (fun k _ => hw k) (hv_eq ▸ hvS₀)
        have hv1 : v.1 = ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (w k).1 := by
          rw [hv_eq, AddSubmonoidClass.coe_finsetSum]
        change U (su11Rot θ) v.1 ∈ Kcl; rw [hv1, map_sum]
        refine Kcl.sum_mem fun k hk => ?_
        have hwk : (w k).1 ∈ su11WeightSpace U k := (su11IrredToGKModule_weightSpace_iff U hU hirr k (w k)).mp (hw k)
        rw [hwk θ]
        exact Kcl.smul_mem _ (Submodule.le_topologicalClosure _ ⟨w k, hw_S₀ k hk, rfl⟩)
      exact (hKcl_cl.preimage (U (su11Rot θ)).continuous).closure_subset_iff.mpr hsub hx
    have hKcl_boost : ∀ (t : ℝ) (x : H), x ∈ Kcl → U (su11Boost t) x ∈ Kcl := fun t x hx => by
      have hsub : ∀ y ∈ S₀.map (SU11KFinite U).subtype, U (su11Boost t) y ∈ Kcl := by
        rintro _ ⟨v, hvS₀, rfl⟩
        rw [← Submodule.orthogonal_orthogonal Kcl]
        intro u hu
        obtain ⟨B, hB_nn, hbound⟩ := su11_boost_iter_bound M S₀ q hS₀_H hS₀_Ep hS₀_Em hS₀_Q hvS₀
        let D : SU11KFinite U →ₗ[ℂ] SU11KFinite U := M.Ep + M.Em
        have hD_S₀ : ∀ n : ℕ, (D^[n]) v ∈ S₀ := fun n => by
          induction n with
          | zero => exact hvS₀
          | succ n ih => rw [Function.iterate_succ_apply']; exact S₀.add_mem (hS₀_Ep _ ih) (hS₀_Em _ ih)
        let f : ℕ → ℝ → ℂ := fun n s => ⟪u, U (su11Boost s) ((D^[n]) v).1⟫_ℂ
        have hf_deriv : ∀ n s, HasDerivAt (f n) (f (n + 1) s) s := fun n s => by
          have hd := su11IrredToGKModule_hasDerivAt_boost U hU hirr ((D^[n]) v) s
          exact (((innerSL ℂ u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hd).congr_deriv
            (by dsimp only [f, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply]; rw [Function.iterate_succ_apply']; rfl)
        have hf_zero : ∀ n, f n 0 = 0 := fun n => by
          simp only [f, su11Boost_zero, map_one, LinearIsometry.coe_one, id_eq]
          exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hu _
            (Submodule.le_topologicalClosure _ ⟨(D^[n]) v, hD_S₀ n, rfl⟩))
        have hf_bound : ∀ n s, ‖f n s‖ ≤ (‖u‖ * ‖v‖) * (B + 1) ^ n * (n.factorial : ℝ) := fun n s => by
          calc ‖⟪u, U (su11Boost s) ((D^[n]) v).1⟫_ℂ‖
              ≤ ‖u‖ * ‖U (su11Boost s) ((D^[n]) v).1‖ := norm_inner_le_norm _ _
            _ = ‖u‖ * ‖((D^[n]) v)‖ := by rw [(U (su11Boost s)).norm_map]; rfl
            _ ≤ ‖u‖ * (B ^ n * (n.factorial : ℝ) * ‖v‖) := mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg u)
            _ ≤ ‖u‖ * ((B + 1) ^ n * (n.factorial : ℝ) * ‖v‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ hB_nn (by linarith) n) (Nat.cast_nonneg _)) (norm_nonneg v)) (norm_nonneg u)
            _ = (‖u‖ * ‖v‖) * (B + 1) ^ n * (n.factorial : ℝ) := by ring
        have hzero_t := analytic_eq_zero_of_derivs_zero f hf_deriv
          (by linarith : 0 < B + 1) (mul_nonneg (norm_nonneg u) (norm_nonneg v)) hf_bound hf_zero t
        simpa only [f, Function.iterate_zero, id_eq, Submodule.coe_subtype] using hzero_t
      exact (hKcl_cl.preimage (U (su11Boost t)).continuous).closure_subset_iff.mpr hsub hx
    have hKcl_inv : ∀ g : SU11, ∀ x ∈ Kcl, U g x ∈ Kcl := fun g x hx => by
      obtain ⟨θ₁, t, θ₂, rfl⟩ := su11_exists_KAK g
      simp only [map_mul, LinearIsometry.coe_mul, Function.comp_apply]
      exact hKcl_rot θ₁ _ (hKcl_boost t _ (hKcl_rot θ₂ x hx))
    have hKcl_ne : Kcl ≠ ⊥ := fun hbot => hv₀0 (Subtype.ext ((Submodule.mem_bot ℂ).mp
      (hbot ▸ Submodule.le_topologicalClosure _ ⟨v₀, hv₀_S₀, rfl⟩)))
    have hKcl_top : Kcl = ⊤ := (hirr.2 Kcl hKcl_cl hKcl_inv).resolve_left hKcl_ne
    -- Every weight vector `w ∈ M.weightSpace k` lies in `S₀` because `S₀ ∩ W_k` is dense in 1D `W_k`!
    have hW_le : ∀ (k : ℤ) (w : SU11KFinite U), w ∈ M.weightSpace k → w ∈ S₀ := fun k w hw => by
      by_cases hw0 : w = 0
      · rw [hw0]; exact S₀.zero_mem
      · have hex_ne : ∃ z ∈ S₀, z ∈ M.weightSpace k ∧ z ≠ 0 := by
          by_contra hall; push Not at hall
          have horth : ∀ y ∈ S₀.map (SU11KFinite U).subtype, ⟪w.1, y⟫_ℂ = 0 := by
            rintro _ ⟨v, hvS₀, rfl⟩
            obtain ⟨R, f, hf, hv_eq⟩ := su11_weight_decomp M v
            have hf_S₀ := su11_weight_components_mem M hS₀_H _ f (fun j _ => hf j) (hv_eq ▸ hvS₀)
            have hv1 : v.1 = ∑ j ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (f j).1 := by
              rw [hv_eq, AddSubmonoidClass.coe_finsetSum]
            change ⟪w.1, v.1⟫_ℂ = 0; rw [hv1, inner_sum]
            refine Finset.sum_eq_zero fun j hj => ?_
            by_cases hjk : j = k
            · subst hjk; rw [hall (f j) (hf_S₀ j hj) (hf j)]; simp
            · exact su11WeightSpace_orth (Ne.symm hjk)
                ((su11IrredToGKModule_weightSpace_iff U hU hirr k w).mp hw)
                ((su11IrredToGKModule_weightSpace_iff U hU hirr j (f j)).mp (hf j))
          have hcl_orth : ∀ y ∈ Kcl, ⟪w.1, y⟫_ℂ = 0 :=
            (isClosed_eq (innerSL ℂ w.1).continuous continuous_const).closure_subset_iff.mpr horth
          have hw_zero : ⟪w.1, w.1⟫_ℂ = 0 := hcl_orth w.1 (hKcl_top ▸ Submodule.mem_top)
          exact hw0 (Subtype.ext (inner_self_eq_zero (𝕜 := ℂ) |>.mp hw_zero))
        obtain ⟨z, hzS₀, hzW, hz0⟩ := hex_ne
        have : FiniteDimensional ℂ (M.weightSpace k) := M.weight_finDim k
        have hpos_k : 0 < Module.finrank ℂ (M.weightSpace k) :=
          Module.finrank_pos_iff.mpr ⟨⟨⟨z, hzW⟩, 0, fun h => hz0 (congr_arg Subtype.val h)⟩⟩
        have hspan_z : Submodule.span ℂ ({(⟨z, hzW⟩ : M.weightSpace k)} : Set (M.weightSpace k)) = ⊤ :=
          Submodule.eq_top_of_finrank_eq
            (by rw [finrank_span_singleton (fun h => hz0 (congr_arg Subtype.val h))]; have := hdim_le1 k; omega)
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (hspan_z.symm ▸ Submodule.mem_top : (⟨w, hw⟩ : M.weightSpace k) ∈ _)
        have hwc : c • z = w := congr_arg Subtype.val hc
        rw [← hwc]; exact S₀.smul_mem c hzS₀
    refine eq_top_iff.mpr fun v _ => ?_
    obtain ⟨R, w, hw, hv_eq⟩ := su11_weight_decomp M v
    rw [hv_eq]
    exact S.sum_mem fun k _ => (hW_le k (w k) (hw k)).1

/-! ### Section 3: Unconditional Bargmann Classification & Global Unitary Equivalence Rigidity -/

/-- **Unconditional Bargmann Classification for `SU(1, 1)` Hilbert-Space Representations:**
For EVERY strongly continuous topologically irreducible unitary representation `(H, U)` of
`SU(1, 1)` on ANY complex Hilbert space `H`:
1. every `U(1)` weight space `su11WeightSpace U k` has `FiniteDimensional` and `dim_ℂ ≤ 1`,
2. its canonical `(𝔰𝔲(1, 1), U(1))`-module `su11IrredToGKModule U hU hirr` is irreducible and
   unitarily `(𝔤, K)`-isomorphic to `bargmannModel F` for a **unique** `F : BargmannFamily`. -/
theorem su11_unconditional_gk_classification (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) :
    (∀ k : ℤ, FiniteDimensional ℂ (su11WeightSpace U k) ∧ Module.finrank ℂ (su11WeightSpace U k) ≤ 1) ∧
    ∃! F : BargmannFamily, Nonempty (SU11GKUnitaryEquiv (su11IrredToGKModule U hU hirr) (bargmannModel F)) :=
  ⟨su11_irred_weightSpace_finrank_le_one U hU hirr,
    (su11_bargmann_classification (su11IrredToGKModule U hU hirr)
      (su11IrredToGKModule_isIrreducible U hU hirr)).2⟩

/-- **Global Hilbert-Space Unitary Equivalence from `(𝔤, K)`-Equivalence (`SU(1, 1)`):**
If two strongly continuous topologically irreducible unitary Hilbert-space representations
`(H₁, U₁)` and `(H₂, U₂)` of `SU(1, 1)` have unitarily isomorphic `(𝔰𝔲(1, 1), U(1))`-modules, then
they are **globally unitarily equivalent** as `SU(1, 1)` group representations. -/
theorem su11_global_unitary_equiv_of_gk_equiv
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U₁ : SU11 →* (H₁ →ₗᵢ[ℂ] H₁)) (hU₁ : ∀ v : H₁, Continuous fun g : SU11 => U₁ g v)
    (hirr₁ : IsUnitaryIrreducible U₁)
    (U₂ : SU11 →* (H₂ →ₗᵢ[ℂ] H₂)) (hU₂ : ∀ v : H₂, Continuous fun g : SU11 => U₂ g v)
    (hirr₂ : IsUnitaryIrreducible U₂)
    (e : SU11GKUnitaryEquiv (su11IrredToGKModule U₁ hU₁ hirr₁) (su11IrredToGKModule U₂ hU₂ hirr₂)) :
    ∃ V : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (g : SU11) (x : H₁), V (U₁ g x) = U₂ g (V x) := by
  let M₁ := su11IrredToGKModule U₁ hU₁ hirr₁
  let M₂ := su11IrredToGKModule U₂ hU₂ hirr₂
  have hd₁ : DenseRange (SU11KFinite U₁).subtype := fun x => by
    change x ∈ closure (Set.range (Subtype.val : SU11KFinite U₁ → H₁))
    rw [Subtype.range_coe]
    show x ∈ (SU11KFinite U₁).topologicalClosure
    rw [SU11KFinite, su11KFinite_dense U₁ hU₁]; trivial
  have hd₂ : DenseRange (SU11KFinite U₂).subtype := fun y => by
    change y ∈ closure (Set.range (Subtype.val : SU11KFinite U₂ → H₂))
    rw [Subtype.range_coe]
    show y ∈ (SU11KFinite U₂).topologicalClosure
    rw [SU11KFinite, su11KFinite_dense U₂ hU₂]; trivial
  let V : H₁ ≃ₗᵢ[ℂ] H₂ :=
    e.toEquiv.toLinearEquiv.extendOfIsometry (SU11KFinite U₁).subtype (SU11KFinite U₂).subtype
      hd₁ hd₂ (fun v => e.toEquiv.norm_map v)
  have hV_coe (v : SU11KFinite U₁) : V v.1 = (e.toEquiv v).1 :=
    e.toEquiv.toLinearEquiv.extendOfIsometry_eq (SU11KFinite U₁).subtype (SU11KFinite U₂).subtype
      hd₁ hd₂ (fun w => e.toEquiv.norm_map w) v
  -- Intertwining on `su11Rot θ` for all `v : SU11KFinite U₁`.
  have hV_rot : ∀ (θ : ℝ) (v : SU11KFinite U₁), V (U₁ (su11Rot θ) v.1) = U₂ (su11Rot θ) (V v.1) := fun θ v => by
    obtain ⟨R, w, hw, hv_eq⟩ := su11_weight_decomp M₁ v
    have hv1 : v.1 = ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (w k).1 := by rw [hv_eq, AddSubmonoidClass.coe_finsetSum]
    rw [hv1, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hwk1 : (w k).1 ∈ su11WeightSpace U₁ k := (su11IrredToGKModule_weightSpace_iff U₁ hU₁ hirr₁ k (w k)).mp (hw k)
    have hwk2 : (e.toEquiv (w k)).1 ∈ su11WeightSpace U₂ k := by
      rw [← su11IrredToGKModule_weightSpace_iff U₂ hU₂ hirr₂ k, M₂.mem_weightSpace,
        ← e.map_H, M₁.mem_weightSpace.mp (hw k), map_smul]
    rw [hwk1 θ, map_smul, hV_coe (w k), hwk2 θ]
  -- Intertwining on `su11Boost t` via `analytic_eq_zero_of_derivs_zero`.
  obtain ⟨q, hQ₁, _⟩ := M₁.casimir_is_scalar (su11IrredToGKModule_isIrreducible U₁ hU₁ hirr₁)
  have hV_boost : ∀ (t : ℝ) (v : SU11KFinite U₁), V (U₁ (su11Boost t) v.1) = U₂ (su11Boost t) (V v.1) := fun t v => by
    refine sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℂ) |>.mp ?_)
    set u : H₂ := V (U₁ (su11Boost t) v.1) - U₂ (su11Boost t) (V v.1)
    obtain ⟨B, hB_nn, hbound⟩ := su11_boost_iter_bound M₁ ⊤ q
      (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun x _ => hQ₁ x) (v := v) trivial
    let D₁ : SU11KFinite U₁ →ₗ[ℂ] SU11KFinite U₁ := M₁.Ep + M₁.Em
    let D₂ : SU11KFinite U₂ →ₗ[ℂ] SU11KFinite U₂ := M₂.Ep + M₂.Em
    have he_D (n : ℕ) : e.toEquiv ((D₁^[n]) v) = (D₂^[n]) (e.toEquiv v) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        simp only [D₁, D₂, LinearMap.add_apply, map_add]; rw [e.map_Ep, e.map_Em]
    let f : ℕ → ℝ → ℂ := fun n s =>
      ⟪u, V (U₁ (su11Boost s) ((D₁^[n]) v).1) - U₂ (su11Boost s) (V ((D₁^[n]) v).1)⟫_ℂ
    have hf_deriv : ∀ n s, HasDerivAt (f n) (f (n + 1) s) s := fun n s => by
      have hd1 := ((V.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt s
        (su11IrredToGKModule_hasDerivAt_boost U₁ hU₁ hirr₁ ((D₁^[n]) v) s)
      have hd2 := su11IrredToGKModule_hasDerivAt_boost U₂ hU₂ hirr₂ (e.toEquiv ((D₁^[n]) v)) s
      have hval_n : V ((D₁^[n]) v).1 = (e.toEquiv ((D₁^[n]) v)).1 := hV_coe _
      have hval_s : V ((D₁^[n + 1]) v).1 = (M₂.Ep (e.toEquiv ((D₁^[n]) v)) + M₂.Em (e.toEquiv ((D₁^[n]) v))).1 := by
        rw [hV_coe, Function.iterate_succ_apply']
        simp only [D₁, LinearMap.add_apply, map_add]
        rw [e.map_Ep, e.map_Em]
      have hd2' : HasDerivAt (fun r => U₂ (su11Boost r) (V ((D₁^[n]) v).1))
          (U₂ (su11Boost s) (V ((D₁^[n + 1]) v).1)) s := by
        rw [hval_n, hval_s]; exact hd2
      have hsub := hd1.fun_sub hd2'
      exact (((innerSL ℂ u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hsub).congr_deriv
        (by dsimp only [f, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply]; rw [Function.iterate_succ_apply']; rfl)
    have hf_zero : ∀ n, f n 0 = 0 := fun n => by simp [f, su11Boost_zero]
    have hf_bound : ∀ n s, ‖f n s‖ ≤ (2 * ‖u‖ * ‖v‖) * (B + 1) ^ n * (n.factorial : ℝ) := fun n s => by
      have htr : ‖V (U₁ (su11Boost s) ((D₁^[n]) v).1) - U₂ (su11Boost s) (V ((D₁^[n]) v).1)‖ ≤
          2 * ‖((D₁^[n]) v)‖ := by
        calc ‖V (U₁ (su11Boost s) ((D₁^[n]) v).1) - U₂ (su11Boost s) (V ((D₁^[n]) v).1)‖
            ≤ ‖V (U₁ (su11Boost s) ((D₁^[n]) v).1)‖ + ‖U₂ (su11Boost s) (V ((D₁^[n]) v).1)‖ := norm_sub_le _ _
          _ = ‖((D₁^[n]) v)‖ + ‖((D₁^[n]) v)‖ := by
              rw [V.norm_map, (U₁ _).norm_map, (U₂ _).norm_map, V.norm_map]; rfl
          _ = 2 * ‖((D₁^[n]) v)‖ := by ring
      calc ‖f n s‖ ≤ ‖u‖ * ‖V (U₁ (su11Boost s) ((D₁^[n]) v).1) - U₂ (su11Boost s) (V ((D₁^[n]) v).1)‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖u‖ * (2 * ‖((D₁^[n]) v)‖) := mul_le_mul_of_nonneg_left htr (norm_nonneg u)
        _ ≤ ‖u‖ * (2 * (B ^ n * (n.factorial : ℝ) * ‖v‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound n) zero_le_two) (norm_nonneg u)
        _ ≤ ‖u‖ * (2 * ((B + 1) ^ n * (n.factorial : ℝ) * ‖v‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB_nn (by linarith) n) (Nat.cast_nonneg _))
              (norm_nonneg v)) zero_le_two) (norm_nonneg u)
        _ = (2 * ‖u‖ * ‖v‖) * (B + 1) ^ n * (n.factorial : ℝ) := by ring
    have h0 := analytic_eq_zero_of_derivs_zero f hf_deriv
      (by linarith : 0 < B + 1) (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg u)) (norm_nonneg v))
      hf_bound hf_zero t
    simpa only [f, Function.iterate_zero, id_eq] using h0
  -- Extend from `SU11KFinite U₁` to `H₁` on `su11Rot` and `su11Boost`, then conclude via `su11_exists_KAK`!
  have hV_rot_all (θ : ℝ) (x : H₁) : V (U₁ (su11Rot θ) x) = U₂ (su11Rot θ) (V x) :=
    congr_fun (hd₁.equalizer (V.continuous.comp (U₁ (su11Rot θ)).continuous)
      ((U₂ (su11Rot θ)).continuous.comp V.continuous) (funext fun v => hV_rot θ v)) x
  have hV_boost_all (t : ℝ) (x : H₁) : V (U₁ (su11Boost t) x) = U₂ (su11Boost t) (V x) :=
    congr_fun (hd₁.equalizer (V.continuous.comp (U₁ (su11Boost t)).continuous)
      ((U₂ (su11Boost t)).continuous.comp V.continuous) (funext fun v => hV_boost t v)) x
  refine ⟨V, fun g x => ?_⟩
  obtain ⟨θ₁, t, θ₂, rfl⟩ := su11_exists_KAK g
  simp only [map_mul, LinearIsometry.coe_mul, Function.comp_apply]
  rw [hV_rot_all θ₁, hV_boost_all t, hV_rot_all θ₂]

/-- **Global Unitary Equivalence by Bargmann Family (`SU(1, 1)`):**
Any two strongly continuous topologically irreducible unitary Hilbert-space representations of
`SU(1, 1)` classified by the same `F : BargmannFamily` are globally unitarily equivalent. -/
theorem su11_global_unitary_equiv_of_same_family
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U₁ : SU11 →* (H₁ →ₗᵢ[ℂ] H₁)) (hU₁ : ∀ v : H₁, Continuous fun g : SU11 => U₁ g v)
    (hirr₁ : IsUnitaryIrreducible U₁)
    (U₂ : SU11 →* (H₂ →ₗᵢ[ℂ] H₂)) (hU₂ : ∀ v : H₂, Continuous fun g : SU11 => U₂ g v)
    (hirr₂ : IsUnitaryIrreducible U₂)
    {F : BargmannFamily}
    (e₁ : SU11GKUnitaryEquiv (su11IrredToGKModule U₁ hU₁ hirr₁) (bargmannModel F))
    (e₂ : SU11GKUnitaryEquiv (su11IrredToGKModule U₂ hU₂ hirr₂) (bargmannModel F)) :
    ∃ V : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (g : SU11) (x : H₁), V (U₁ g x) = U₂ g (V x) := by
  let e : SU11GKUnitaryEquiv (su11IrredToGKModule U₁ hU₁ hirr₁) (su11IrredToGKModule U₂ hU₂ hirr₂) :=
    { toEquiv := e₁.toEquiv.trans e₂.toEquiv.symm
      map_H := fun v => by
        apply e₂.toEquiv.injective
        simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, e₁.map_H, e₂.map_H]
      map_Ep := fun v => by
        apply e₂.toEquiv.injective
        simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, e₁.map_Ep, e₂.map_Ep]
      map_Em := fun v => by
        apply e₂.toEquiv.injective
        simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, e₁.map_Em, e₂.map_Em] }
  exact su11_global_unitary_equiv_of_gk_equiv U₁ hU₁ hirr₁ U₂ hU₂ hirr₂ e

end SU11Bridge

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
