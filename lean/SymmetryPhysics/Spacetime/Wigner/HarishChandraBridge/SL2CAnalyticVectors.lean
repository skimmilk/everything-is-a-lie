/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CGKCore
import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.CommutativeSchur

/-!
# Spin Decomposition & Real-Analytic Vector Bounds on `(𝔰𝔩(2, ℂ), SU(2))`-Modules

Establishes uniform Cauchy-Taylor bounds for the generators of any admissible
`SL2CUnitaryGKModule V`, used to prove algebraic irreducibility and global Hilbert-space unitary
rigidity via `analytic_eq_zero_of_derivs_zero`:
1. `SU(2)` Casimir `su2Cas M`, spin-`n/2` subspaces `spinSub M n`, orthogonality, finite
   dimensionality, and Lagrange spin-component projection (`spin_components_mem`).
2. Exact spin-shift bound `spinSub_K3_Km_shift`: `M.K3` and `M.Km` map `spinSub M n` into
   `⨆ m < n + 3, spinSub M m`.
3. Uniform Cauchy bound `sl2c_boost3_iter_bound`: on any `𝔤`-invariant subspace `S₀` where
   `M.casimir1 = c₁ • id`, `‖((-I) • M.K3)^[n] v‖ ≤ B^n * n! * ‖v‖`.
4. Bounded rotation bounds `sl2c_rot3_iter_bound` and `sl2c_rot2_iter_bound`: `(-I) • M.J3` and
   `(-(1/2)) • (M.Jp - M.Jm)` preserve every bounded-spin subspace with uniform exponential growth.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner Complex
open scoped InnerProductSpace
noncomputable section

section SL2CAnalytic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The `SU(2)` quadratic Casimir `J² = J₃² + (1/2)(J₊ J₋ + J₋ J₊)` on an `SL2CUnitaryGKModule`. -/
def su2Cas (M : SL2CUnitaryGKModule V) : V →ₗ[ℂ] V :=
  M.J3.comp M.J3 + ((1 / 2 : ℂ) • (M.Jp.comp M.Jm + M.Jm.comp M.Jp))

/-- The spin-`n/2` subspace spanned by `M.highestWeightSpace n` and its `M.Jm`-descendants. -/
def spinSub (M : SL2CUnitaryGKModule V) (n : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {w : V | ∃ (r : ℕ) (v : V), v ∈ M.highestWeightSpace n ∧ w = (M.Jm ^ r) v}

lemma su2Cas_eq (M : SL2CUnitaryGKModule V) (u : V) :
    su2Cas M u = M.J3 (M.J3 u) + M.Jm (M.Jp u) + M.J3 u := by
  simp only [su2Cas, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [M.Jp_Jm_eq u]; module

lemma su2Cas_herm (M : SL2CUnitaryGKModule V) (u v : V) :
    ⟪su2Cas M u, v⟫_ℂ = ⟪u, su2Cas M v⟫_ℂ := by
  simp only [su2Cas, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  rw [hhalf, M.J3_herm, M.J3_herm, M.Jp_adj, M.Jm_adj, M.Jm_adj, M.Jp_adj]

lemma su2Cas_comm_J (M : SL2CUnitaryGKModule V) (v : V) :
    su2Cas M (M.J3 v) = M.J3 (su2Cas M v) ∧
    su2Cas M (M.Jp v) = M.Jp (su2Cas M v) ∧
    su2Cas M (M.Jm v) = M.Jm (su2Cas M v) := by
  simp only [su2Cas_eq, map_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [M.J3_Jm_eq, M.J3_Jp_eq, map_add]; module
  · simp only [M.J3_Jp_eq, M.Jp_Jm_eq, map_add]; module
  · simp only [M.J3_Jm_eq, M.Jp_Jm_eq, map_add, map_sub, map_smul]; module

lemma su2_ladder_on_hw (M : SL2CUnitaryGKModule V) {n : ℕ} {v : V} (hv : v ∈ M.highestWeightSpace n) :
    ∀ r : ℕ, M.J3 ((M.Jm ^ r) v) = ((((n : ℝ) / 2 - (r : ℝ) : ℝ) : ℂ)) • ((M.Jm ^ r) v) ∧
      M.Jp ((M.Jm ^ (r + 1)) v) = (((((r + 1 : ℕ) : ℝ) * ((n : ℝ) - (r : ℝ)) : ℝ) : ℂ)) • ((M.Jm ^ r) v) := by
  rcases M.mem_highestWeightSpace.mp hv with ⟨h3, hp⟩
  intro r; induction r with
  | zero =>
    refine ⟨by simpa using h3, ?_⟩
    rw [pow_one, M.Jp_Jm_eq, hp, map_zero, zero_add, h3, smul_smul]; congr 1; push_cast; ring
  | succ r ih =>
    have hstep : (M.Jm ^ (r + 1)) v = M.Jm ((M.Jm ^ r) v) := by rw [pow_succ']; rfl
    have h3s : M.J3 ((M.Jm ^ (r + 1)) v) = ((((n : ℝ) / 2 - ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ)) • ((M.Jm ^ (r + 1)) v) := by
      rw [hstep, M.J3_Jm_eq, ih.1, map_smul]; push_cast; module
    refine ⟨h3s, ?_⟩
    have hstep2 : (M.Jm ^ (r + 1 + 1)) v = M.Jm ((M.Jm ^ (r + 1)) v) := by rw [pow_succ']; rfl
    rw [hstep2, M.Jp_Jm_eq, ih.2, map_smul, h3s, smul_smul, hstep]
    push_cast; module

lemma su2Cas_on_spinSub (M : SL2CUnitaryGKModule V) {n : ℕ} {w : V} (hw : w ∈ spinSub M n) :
    su2Cas M w = (((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) : ℝ) : ℂ)) • w := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, smul_add])
    (fun c _ _ ha => by rw [map_smul, ha, smul_comm]) hw
  rintro _ ⟨r, v, hv, rfl⟩
  induction r with
  | zero =>
    rcases M.mem_highestWeightSpace.mp hv with ⟨h3, hp⟩
    simp only [pow_zero, Module.End.one_apply, su2Cas_eq, h3, hp, map_zero, map_smul, add_zero, smul_smul]
    rw [← add_smul, show (((n : ℝ) / 2 : ℝ) : ℂ) * (((n : ℝ) / 2 : ℝ) : ℂ) + (((n : ℝ) / 2 : ℝ) : ℂ) =
      ((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) : ℝ) : ℂ) by push_cast; ring]
  | succ r ih =>
    have hstep : (M.Jm ^ (r + 1)) v = M.Jm ((M.Jm ^ r) v) := by rw [pow_succ']; rfl
    rw [hstep, (su2Cas_comm_J M _).2.2, ih, map_smul]

lemma spinSub_orth (M : SL2CUnitaryGKModule V) {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂)
    {w₁ w₂ : V} (h1 : w₁ ∈ spinSub M n₁) (h2 : w₂ ∈ spinSub M n₂) :
    ⟪w₁, w₂⟫_ℂ = 0 := by
  have hH := su2Cas_herm M w₁ w₂
  rw [su2Cas_on_spinSub M h1, su2Cas_on_spinSub M h2, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hH
  have hneC : (((((n₁ : ℝ) / 2) * ((n₁ : ℝ) / 2 + 1) : ℝ) : ℂ) -
      ((((n₂ : ℝ) / 2) * ((n₂ : ℝ) / 2 + 1) : ℝ) : ℂ)) ≠ 0 := fun h0 => by
    have hr := Complex.ofReal_injective (sub_eq_zero.mp h0)
    have hfac : ((n₁ : ℝ) - (n₂ : ℝ)) * ((n₁ : ℝ) + (n₂ : ℝ) + 2) = 0 := by linarith
    have hpos : (n₁ : ℝ) + (n₂ : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n₁, Nat.cast_nonneg (α := ℝ) n₂]
    exact hne (Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos)))
  exact mul_left_cancel₀ hneC (by linear_combination hH)

lemma spinSub_J_inv (M : SL2CUnitaryGKModule V) (n : ℕ) {w : V} (hw : w ∈ spinSub M n) :
    M.J3 w ∈ spinSub M n ∧ M.Jp w ∈ spinSub M n ∧ M.Jm w ∈ spinSub M n := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => ⟨by rw [map_add]; exact Submodule.add_mem _ ha.1 hb.1,
      by rw [map_add]; exact Submodule.add_mem _ ha.2.1 hb.2.1,
      by rw [map_add]; exact Submodule.add_mem _ ha.2.2 hb.2.2⟩)
    (fun c _ _ ha => ⟨by rw [map_smul]; exact Submodule.smul_mem _ c ha.1,
      by rw [map_smul]; exact Submodule.smul_mem _ c ha.2.1,
      by rw [map_smul]; exact Submodule.smul_mem _ c ha.2.2⟩) hw
  rintro _ ⟨r, v, hv, rfl⟩
  refine ⟨?_, ?_, Submodule.subset_span ⟨r + 1, v, hv, by rw [pow_succ']; rfl⟩⟩
  · rw [(su2_ladder_on_hw M hv r).1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, v, hv, rfl⟩)
  · cases r with
    | zero => simp [(M.mem_highestWeightSpace.mp hv).2]
    | succ r =>
      rw [(su2_ladder_on_hw M hv r).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, v, hv, rfl⟩)

lemma spinSub_finDim (M : SL2CUnitaryGKModule V) (n : ℕ) : FiniteDimensional ℂ (spinSub M n) := by
  have : FiniteDimensional ℂ (M.highestWeightSpace n) := M.highestWeightSpace_finDim n
  have hvan : ∀ (v : V), v ∈ M.highestWeightSpace n → ∀ r : ℕ, n < r → (M.Jm ^ r) v = 0 := fun v hv r hr => by
    have hsucc : (M.Jm ^ (n + 1)) v = 0 := by
      have hself : ⟪(M.Jm ^ (n + 1)) v, (M.Jm ^ (n + 1)) v⟫_ℂ = 0 := by
        rw [show (M.Jm ^ (n + 1)) v = M.Jm ((M.Jm ^ n) v) from by rw [pow_succ']; rfl,
          M.Jm_adj, show M.Jm ((M.Jm ^ n) v) = (M.Jm ^ (n + 1)) v from by rw [pow_succ']; rfl,
          (su2_ladder_on_hw M hv n).2]; simp
      exact inner_self_eq_zero (𝕜 := ℂ) |>.mp hself
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    induction k with
    | zero => simpa using hsucc
    | succ k ih =>
      rw [show n.succ + (k + 1) = (n.succ + k) + 1 by omega, pow_succ', Module.End.mul_apply,
        ih (by omega), map_zero]
  have hle : spinSub M n ≤ ⨆ r ∈ Finset.range (n + 1),
      (M.highestWeightSpace n).map (M.Jm ^ r) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, v, hv, rfl⟩
    by_cases hr : r < n + 1
    · exact le_iSup₂ (f := fun r (_ : r ∈ Finset.range (n + 1)) => (M.highestWeightSpace n).map (M.Jm ^ r))
        r (Finset.mem_range.mpr hr) ⟨v, hv, rfl⟩
    · rw [hvan v hv r (by omega)]; exact Submodule.zero_mem _
  have hfin_sup : ∀ s : Finset ℕ, FiniteDimensional ℂ
      (⨆ r ∈ s, (M.highestWeightSpace n).map (M.Jm ^ r) : Submodule ℂ V) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have : (⨆ r ∈ (∅ : Finset ℕ), (M.highestWeightSpace n).map (M.Jm ^ r) : Submodule ℂ V) = ⊥ := by simp
      rw [this]; infer_instance
    | insert a s ha ih =>
      have heq : (⨆ r ∈ insert a s, (M.highestWeightSpace n).map (M.Jm ^ r) : Submodule ℂ V) =
          (M.highestWeightSpace n).map (M.Jm ^ a) ⊔ ⨆ r ∈ s, (M.highestWeightSpace n).map (M.Jm ^ r) := by
        simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      rw [heq]; exact Submodule.finiteDimensional_sup _ _
  have := hfin_sup (Finset.range (n + 1))
  exact Submodule.finiteDimensional_of_le hle

lemma spin_decomp (M : SL2CUnitaryGKModule V) (v : V) :
    ∃ (R : ℕ) (w : ℕ → V), (∀ n, w n ∈ spinSub M n) ∧ v = ∑ n ∈ Finset.range R, w n := by
  have hmem : v ∈ Submodule.span ℂ {w : V | ∃ (n r : ℕ) (u : V),
      M.J3 u = (((n : ℝ) / 2 : ℝ) : ℂ) • u ∧ M.Jp u = 0 ∧ w = (M.Jm ^ r) u} := M.su2_span ▸ trivial
  refine Submodule.span_induction (p := fun y _ => ∃ (R : ℕ) (w : ℕ → V),
      (∀ n, w n ∈ spinSub M n) ∧ y = ∑ n ∈ Finset.range R, w n) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨n, r, u, h3, hp, rfl⟩
    refine ⟨n + 1, fun m => if m = n then (M.Jm ^ r) u else 0, fun m => by
      dsimp only; split_ifs with hmn
      · subst hmn; exact Submodule.subset_span ⟨r, u, M.mem_highestWeightSpace.mpr ⟨h3, hp⟩, rfl⟩
      · exact Submodule.zero_mem _, ?_⟩
    rw [Finset.sum_eq_single n (fun m _ hmn => if_neg hmn) (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h), if_pos rfl]
  · exact ⟨0, fun _ => 0, fun _ => Submodule.zero_mem _, by simp⟩
  · rintro a b _ _ ⟨Ra, wa, hwa, rfl⟩ ⟨Rb, wb, hwb, rfl⟩
    refine ⟨max Ra Rb, fun n => (if n < Ra then wa n else 0) + (if n < Rb then wb n else 0),
      fun n => Submodule.add_mem _ (by split_ifs; exact hwa n; exact Submodule.zero_mem _)
        (by split_ifs; exact hwb n; exact Submodule.zero_mem _), ?_⟩
    rw [Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr (by ext n; simp; omega) (fun _ _ => rfl)
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr (by ext n; simp; omega) (fun _ _ => rfl)
  · rintro c a _ ⟨Ra, wa, hwa, rfl⟩
    exact ⟨Ra, fun n => c • wa n, fun n => Submodule.smul_mem _ c (hwa n), Finset.smul_sum⟩

/-- Lagrange projection onto spin subspaces for any `J₃, J₊, J₋`-invariant submodule `S`. -/
lemma spin_components_mem (M : SL2CUnitaryGKModule V) {S : Submodule ℂ V}
    (hJ3 : ∀ v ∈ S, M.J3 v ∈ S) (hJp : ∀ v ∈ S, M.Jp v ∈ S) (hJm : ∀ v ∈ S, M.Jm v ∈ S) :
    ∀ (t : Finset ℕ) (w : ℕ → V), (∀ n ∈ t, w n ∈ spinSub M n) →
      (∑ n ∈ t, w n) ∈ S → ∀ n ∈ t, w n ∈ S := by
  have hCas : ∀ v ∈ S, su2Cas M v ∈ S := fun v hv => by
    rw [su2Cas_eq]; exact S.add_mem (S.add_mem (hJ3 _ (hJ3 v hv)) (hJm _ (hJp v hv))) (hJ3 v hv)
  intro t; induction t using Finset.induction_on with
  | empty => intro _ _ _ n hn; exact absurd hn (Finset.notMem_empty _)
  | insert a t ha ih =>
    intro w hw hsum n hn
    let lam (m : ℕ) : ℂ := ((((m : ℝ) / 2) * ((m : ℝ) / 2 + 1) : ℝ) : ℂ)
    let w' : ℕ → V := fun m => (lam m - lam a) • w m
    have hw' : ∀ m ∈ t, w' m ∈ spinSub M m := fun m hm =>
      Submodule.smul_mem _ _ (hw m (Finset.mem_insert_of_mem hm))
    have hsum' : ∑ m ∈ t, w' m ∈ S := by
      have heq : ∑ m ∈ t, w' m = su2Cas M (∑ m ∈ insert a t, w m) - lam a • ∑ m ∈ insert a t, w m := by
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha,
          su2Cas_on_spinSub M (hw a (Finset.mem_insert_self a t)), sub_self, zero_add]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [su2Cas_on_spinSub M (hw m (Finset.mem_insert_of_mem hm)), ← sub_smul]
      rw [heq]; exact S.sub_mem (hCas _ hsum) (S.smul_mem _ hsum)
    have ht_mem : ∀ m ∈ t, w m ∈ S := fun m hm => by
      have hwm' := ih w' hw' hsum' m hm
      have hne : lam m - lam a ≠ 0 := fun h0 => (ne_of_mem_of_not_mem hm ha) <| by
        have hr := Complex.ofReal_injective (sub_eq_zero.mp h0)
        have hfac : ((m : ℝ) - (a : ℝ)) * ((m : ℝ) + (a : ℝ) + 2) = 0 := by linarith
        have hpos : (m : ℝ) + (a : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) a]
        exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos))
      have hsm := S.smul_mem (lam m - lam a)⁻¹ hwm'
      have heq' : (lam m - lam a)⁻¹ • w' m = w m := by dsimp [w']; rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      rwa [heq'] at hsm
    rcases Finset.mem_insert.mp hn with hna | hnt
    · subst hna
      rw [Finset.sum_insert ha] at hsum
      have hwn : w n = (w n + ∑ m ∈ t, w m) - ∑ m ∈ t, w m := by abel
      rw [hwn]; exact S.sub_mem hsum (S.sum_mem ht_mem)
    · exact ht_mem n hnt

lemma spin_orth_norm_sq_sum (M : SL2CUnitaryGKModule V) (s : Finset ℕ) (w : ℕ → V)
    (hw : ∀ n ∈ s, w n ∈ spinSub M n) :
    ‖∑ n ∈ s, w n‖ ^ 2 = ∑ n ∈ s, ‖w n‖ ^ 2 := by
  have h1 : ⟪∑ n ∈ s, w n, ∑ n ∈ s, w n⟫_ℂ = ∑ n ∈ s, ⟪w n, w n⟫_ℂ := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun n hn => ?_
    rw [inner_sum, Finset.sum_eq_single n
      (fun m hm hmn => spinSub_orth M (Ne.symm hmn) (hw n hn) (hw m hm)) (fun h => absurd hn h)]
  have h2 := congr_arg Complex.re h1
  simpa [inner_self_eq_norm_sq_to_K, Complex.re_sum, sq, RCLike.ofReal_eq_complex_ofReal] using h2

/-- Exact spin-shift bound: `M.K3` and `M.Km` map `spinSub M n` into `⨆ m < n + 3, spinSub M m`. -/
lemma spinSub_K3_Km_shift (M : SL2CUnitaryGKModule V) (n : ℕ) {w : V} (hw : w ∈ spinSub M n) :
    M.K3 w ∈ (⨆ m ∈ Finset.range (n + 3), spinSub M m : Submodule ℂ V) ∧
    M.Km w ∈ (⨆ m ∈ Finset.range (n + 3), spinSub M m : Submodule ℂ V) := by
  let Bnd : Submodule ℂ V := ⨆ m ∈ Finset.range (n + 3), spinSub M m
  have hBnd_Jm : ∀ x ∈ Bnd, M.Jm x ∈ Bnd := by
    have hle : Bnd ≤ Bnd.comap M.Jm := iSup₂_le fun m hm y hy =>
      le_iSup₂ (f := fun k (_ : k ∈ Finset.range (n + 3)) => spinSub M k) m hm (spinSub_J_inv M m hy).2.2
    exact fun x hx => hle hx
  have hcomp_bound (z : V) (μ : ℝ) (hμ_ge : -1 ≤ μ) (hμ : μ ≤ (n : ℝ) / 2 + 1)
      (hJ3z : M.J3 z = (μ : ℂ) • z) (hJpz : M.Jp z ∈ Bnd) : z ∈ Bnd := by
    obtain ⟨R, u, hu, hz_eq⟩ := spin_decomp M z
    rw [hz_eq]; refine Bnd.sum_mem fun m hm => ?_
    by_cases hlt : m < n + 3
    · exact le_iSup₂ (f := fun k (_ : k ∈ Finset.range (n + 3)) => spinSub M k) m (Finset.mem_range.mpr hlt) (hu m)
    · have hJp_um : M.Jp (u m) = 0 := by
        have hle_orth : Bnd ≤ LinearMap.ker (innerSL ℂ (M.Jp (u m))).toLinearMap :=
          iSup₂_le fun k hk y hy => spinSub_orth M (by have := Finset.mem_range.mp hk; omega) (spinSub_J_inv M m (hu m)).2.1 hy
        have hself : ⟪M.Jp (u m), M.Jp (u m)⟫_ℂ = 0 := by
          have hsum : ⟪M.Jp (u m), M.Jp z⟫_ℂ = 0 := hle_orth hJpz
          rw [hz_eq, map_sum, inner_sum, Finset.sum_eq_single m
            (fun k _ hkm => spinSub_orth M (Ne.symm hkm) (spinSub_J_inv M m (hu m)).2.1 (spinSub_J_inv M k (hu k)).2.1)
            (fun h => absurd hm h)] at hsum
          exact hsum
        exact inner_self_eq_zero (𝕜 := ℂ) |>.mp hself
      have hJ3_um : M.J3 (u m) = (μ : ℂ) • u m := by
        have hdiff : M.J3 (u m) - (μ : ℂ) • u m ∈ spinSub M m :=
          Submodule.sub_mem _ (spinSub_J_inv M m (hu m)).1 (Submodule.smul_mem _ _ (hu m))
        have hself : ⟪M.J3 (u m) - (μ : ℂ) • u m, M.J3 (u m) - (μ : ℂ) • u m⟫_ℂ = 0 := by
          have h0 : ∑ k ∈ Finset.range R, (M.J3 (u k) - (μ : ℂ) • u k) = 0 := by
            rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum, ← hz_eq, hJ3z, sub_self]
          have hin : ⟪M.J3 (u m) - (μ : ℂ) • u m, ∑ k ∈ Finset.range R, (M.J3 (u k) - (μ : ℂ) • u k)⟫_ℂ = 0 := by
            rw [h0, inner_zero_right]
          rw [inner_sum, Finset.sum_eq_single m
            (fun k _ hkm => spinSub_orth M (Ne.symm hkm) hdiff
              (Submodule.sub_mem _ (spinSub_J_inv M k (hu k)).1 (Submodule.smul_mem _ _ (hu k))))
            (fun h => absurd hm h)] at hin
          exact hin
        exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℂ) |>.mp hself)
      have hcas1 := su2Cas_on_spinSub M (hu m)
      have hcas2 : su2Cas M (u m) = (((μ * (μ + 1) : ℝ) : ℂ)) • u m := by
        rw [su2Cas_eq, hJ3_um, hJp_um, map_zero, map_smul, hJ3_um, add_zero, smul_smul, ← add_smul]
        congr 1; push_cast; ring
      have hne : (((((m : ℝ) / 2) * ((m : ℝ) / 2 + 1) : ℝ) : ℂ) - ((μ * (μ + 1) : ℝ) : ℂ)) ≠ 0 := fun h0 => by
        have hr := Complex.ofReal_injective (sub_eq_zero.mp h0)
        have hm_ge : (n : ℝ) / 2 + 3 / 2 ≤ (m : ℝ) / 2 := by
          have : (n + 3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show n + 3 ≤ m by omega)
          linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hum0 : u m = 0 := (smul_eq_zero.mp (by rw [sub_smul, ← hcas1, ← hcas2, sub_self])).resolve_left hne
      rw [hum0]; exact Bnd.zero_mem
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => ⟨by rw [map_add]; exact Bnd.add_mem ha.1 hb.1, by rw [map_add]; exact Bnd.add_mem ha.2 hb.2⟩)
    (fun c _ _ ha => ⟨by rw [map_smul]; exact Bnd.smul_mem c ha.1, by rw [map_smul]; exact Bnd.smul_mem c ha.2⟩) hw
  rintro _ ⟨r, v, hv, rfl⟩
  have hK3_v : M.K3 v ∈ Bnd := by
    rcases M.mem_highestWeightSpace.mp hv with ⟨h3, hp⟩
    refine hcomp_bound (M.K3 v) ((n : ℝ) / 2) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
      (by rw [M.J3_K3_eq, h3, map_smul]) ?_
    rw [M.Jp_K3_eq, hp, map_zero, zero_sub]
    exact Bnd.neg_mem (le_iSup₂ (f := fun k (_ : k ∈ Finset.range (n + 3)) => spinSub M k)
      (n + 2) (Finset.mem_range.mpr (by omega)) (Submodule.subset_span ⟨0, M.Kp v, M.Kp_mem_highestWeightSpace hv, by simp⟩))
  have hKm_v : M.Km v ∈ Bnd := by
    rcases M.mem_highestWeightSpace.mp hv with ⟨h3, hp⟩
    refine hcomp_bound (M.Km v) ((n : ℝ) / 2 - 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith) ?_ ?_
    · rw [M.J3_Km_eq, h3, map_smul]; push_cast; module
    · rw [M.Jp_Km_eq, hp, map_zero, zero_add]; exact Bnd.smul_mem 2 hK3_v
  induction r with
  | zero => exact ⟨by simpa only [pow_zero, Module.End.one_apply] using hK3_v,
      by simpa only [pow_zero, Module.End.one_apply] using hKm_v⟩
  | succ r ih =>
    have hstep : (M.Jm ^ (r + 1)) v = M.Jm ((M.Jm ^ r) v) := by rw [pow_succ']; rfl
    have hK3s : M.K3 ((M.Jm ^ (r + 1)) v) ∈ Bnd := by
      rw [hstep, show M.K3 (M.Jm ((M.Jm ^ r) v)) = M.Jm (M.K3 ((M.Jm ^ r) v)) - M.Km ((M.Jm ^ r) v) from
        eq_sub_of_add_eq (M.Jm_K3_eq ((M.Jm ^ r) v)).symm]
      exact Bnd.sub_mem (hBnd_Jm _ ih.1) ih.2
    have hKms : M.Km ((M.Jm ^ (r + 1)) v) ∈ Bnd := by
      rw [hstep, ← M.Jm_Km_eq]; exact hBnd_Jm _ ih.2
    exact ⟨hK3s, hKms⟩

/-- Decompose any vector in `⨆ m < R, spinSub M m` explicitly as `∑ m ∈ Finset.range R, w m`. -/
private lemma spin_decomp_of_mem_iSup (M : SL2CUnitaryGKModule V) {R : ℕ} {x : V}
    (hx : x ∈ (⨆ m ∈ Finset.range R, spinSub M m : Submodule ℂ V)) :
    ∃ w : ℕ → V, (∀ m, w m ∈ spinSub M m) ∧ x = ∑ m ∈ Finset.range R, w m := by
  obtain ⟨R', w, hw, hx_eq⟩ := spin_decomp M x
  refine ⟨fun m => if m < R' then w m else 0, fun m => by dsimp only; split_ifs; exact hw m; exact Submodule.zero_mem _, ?_⟩
  have hzero (m : ℕ) (hm' : m ∈ Finset.range R') (hm : ¬m < R) : w m = 0 := by
    have hle_orth : (⨆ k ∈ Finset.range R, spinSub M k : Submodule ℂ V) ≤
        LinearMap.ker (innerSL ℂ (w m)).toLinearMap :=
      iSup₂_le fun k hk y hy => spinSub_orth M (by have := Finset.mem_range.mp hk; omega) (hw m) hy
    have hin : ⟪w m, x⟫_ℂ = 0 := hle_orth hx
    rw [hx_eq, inner_sum, Finset.sum_eq_single m (fun k _ hkm => spinSub_orth M (Ne.symm hkm) (hw m) (hw k))
      (fun h => absurd hm' h)] at hin
    exact inner_self_eq_zero (𝕜 := ℂ) |>.mp hin
  rw [hx_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine (Finset.sum_subset (fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2) ?_).symm
  intro m hm' hnot
  refine hzero m hm' fun hmR => hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmR, Finset.mem_range.mp hm'⟩)

/-- Upper bound on the real part of `⟪x, su2Cas M x⟫_ℂ` for `x ∈ ⨆ m < R, spinSub M m`. -/
private lemma re_inner_su2Cas_le (M : SL2CUnitaryGKModule V) {R : ℕ} {x : V}
    (hx : x ∈ (⨆ m ∈ Finset.range R, spinSub M m : Submodule ℂ V)) :
    (⟪x, su2Cas M x⟫_ℂ).re ≤ ((R : ℝ) + 1) ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨w, hw, hx_eq⟩ := spin_decomp_of_mem_iSup M hx
  have hin : ⟪x, su2Cas M x⟫_ℂ =
      ∑ m ∈ Finset.range R, (((((m : ℝ) / 2) * ((m : ℝ) / 2 + 1) : ℝ) : ℂ)) * ⟪w m, w m⟫_ℂ := by
    rw [hx_eq, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [inner_sum, Finset.sum_eq_single m
      (fun k _ hkm => by rw [su2Cas_on_spinSub M (hw k), inner_smul_right, spinSub_orth M (Ne.symm hkm) (hw m) (hw k), mul_zero])
      (fun h => absurd hm h), su2Cas_on_spinSub M (hw m), inner_smul_right]
  have hre : (⟪x, su2Cas M x⟫_ℂ).re =
      ∑ m ∈ Finset.range R, (((m : ℝ) / 2) * ((m : ℝ) / 2 + 1)) * ‖w m‖ ^ 2 := by
    rw [hin, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [inner_self_eq_norm_sq_to_K, sq]
  rw [hre, hx_eq, spin_orth_norm_sq_sum M _ w (fun m _ => hw m), Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hmR : (m : ℝ) ≤ (R : ℝ) := by exact_mod_cast (Finset.mem_range.mp hm).le
  nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) R]

/-- **Uniform Cauchy Bound for `((-I) • M.K3)^[n]`:** on any `𝔤`-invariant subspace `S₀` where
`M.casimir1 = c₁ • id`, every `v ∈ S₀` satisfies `‖((-I) • M.K3)^[n] v‖ ≤ B^n * n! * ‖v‖`. -/
theorem sl2c_boost3_iter_bound (M : SL2CUnitaryGKModule V) (S₀ : Submodule ℂ V) (c₁ : ℝ)
    (hK3 : ∀ v ∈ S₀, M.K3 v ∈ S₀) (hC₁ : ∀ v ∈ S₀, M.casimir1 v = (c₁ : ℂ) • v)
    {v : V} (hv : v ∈ S₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ‖((((-I : ℂ) • M.K3 : V →ₗ[ℂ] V)^[n]) v)‖ ≤ B ^ n * (n.factorial : ℝ) * ‖v‖ := by
  let C : ℝ := |c₁| + 3
  have hC : 3 ≤ C := by dsimp [C]; linarith [abs_nonneg c₁]
  have hstep : ∀ (R : ℕ) (x : V), x ∈ S₀ → x ∈ (⨆ m ∈ Finset.range R, spinSub M m : Submodule ℂ V) →
      ((-I : ℂ) • M.K3) x ∈ S₀ ∧
      ((-I : ℂ) • M.K3) x ∈ (⨆ m ∈ Finset.range (R + 2), spinSub M m : Submodule ℂ V) ∧
      ‖((-I : ℂ) • M.K3) x‖ ≤ ((R : ℝ) + C) * ‖x‖ := by
    intro R x hxS hxR
    have hK3_shift : M.K3 x ∈ (⨆ m ∈ Finset.range (R + 2), spinSub M m : Submodule ℂ V) := by
      have hle : (⨆ m ∈ Finset.range R, spinSub M m : Submodule ℂ V) ≤
          (⨆ m ∈ Finset.range (R + 2), spinSub M m : Submodule ℂ V).comap M.K3 :=
        iSup₂_le fun m hm y hy =>
          (iSup₂_le fun k hk => le_iSup₂ (f := fun k (_ : k ∈ Finset.range (R + 2)) => spinSub M k) k
            (Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; have := Finset.mem_range.mp hk; omega)))
          (spinSub_K3_Km_shift M m hy).1
      exact hle hxR
    have hK3_norm : ‖M.K3 x‖ ^ 2 ≤ ((R : ℝ) + C) ^ 2 * ‖x‖ ^ 2 := by
      have hid : ⟪x, su2Cas M x⟫_ℂ - (c₁ : ℂ) * ⟪x, x⟫_ℂ =
          ⟪M.K3 x, M.K3 x⟫_ℂ + (1 / 2 : ℂ) * ⟪M.Km x, M.Km x⟫_ℂ + (1 / 2 : ℂ) * ⟪M.Kp x, M.Kp x⟫_ℂ := by
        have h1 : ⟪x, su2Cas M x - M.casimir1 x⟫_ℂ = ⟪x, su2Cas M x⟫_ℂ - (c₁ : ℂ) * ⟪x, x⟫_ℂ := by
          rw [inner_sub_right, hC₁ x hxS, inner_smul_right]
        rw [← h1]
        have h2 : su2Cas M x - M.casimir1 x = M.K3 (M.K3 x) + (1 / 2 : ℂ) • (M.Kp (M.Km x) + M.Km (M.Kp x)) := by
          simp only [su2Cas, SL2CUnitaryGKModule.casimir1, LinearMap.sub_apply, LinearMap.add_apply,
            LinearMap.comp_apply, LinearMap.smul_apply]; abel
        rw [h2, inner_add_right, inner_smul_right, inner_add_right, ← M.K3_herm, ← M.Kp_adj, ← M.Km_adj]; ring
      have hre := congr_arg Complex.re hid
      have hre_lhs : (⟪x, su2Cas M x⟫_ℂ - (c₁ : ℂ) * ⟪x, x⟫_ℂ).re = (⟪x, su2Cas M x⟫_ℂ).re - c₁ * ‖x‖ ^ 2 := by
        simp [inner_self_eq_norm_sq_to_K, sq]
      have hre_rhs : (⟪M.K3 x, M.K3 x⟫_ℂ + (1 / 2 : ℂ) * ⟪M.Km x, M.Km x⟫_ℂ + (1 / 2 : ℂ) * ⟪M.Kp x, M.Kp x⟫_ℂ).re =
          ‖M.K3 x‖ ^ 2 + (1 / 2 : ℝ) * ‖M.Km x‖ ^ 2 + (1 / 2 : ℝ) * ‖M.Kp x‖ ^ 2 := by
        simp [inner_self_eq_norm_sq_to_K, sq]
      rw [hre_lhs, hre_rhs] at hre
      have hle_cas := re_inner_su2Cas_le M hxR
      have hc1 : -c₁ ≤ |c₁| := neg_le_abs c₁
      have hfac : ((R : ℝ) + 1) ^ 2 - c₁ ≤ ((R : ℝ) + C) ^ 2 := by
        dsimp [C]; nlinarith [Nat.cast_nonneg (α := ℝ) R, abs_nonneg c₁]
      nlinarith [sq_nonneg ‖M.Km x‖, sq_nonneg ‖M.Kp x‖, sq_nonneg ‖x‖]
    have hnorm_eq : ‖((-I : ℂ) • M.K3) x‖ = ‖M.K3 x‖ := by
      simp [LinearMap.smul_apply, norm_smul]
    refine ⟨S₀.smul_mem _ (hK3 x hxS), Submodule.smul_mem _ _ hK3_shift, ?_⟩
    rw [hnorm_eq]
    have hRC_nn : 0 ≤ (R : ℝ) + C := by linarith [Nat.cast_nonneg (α := ℝ) R]
    nlinarith [norm_nonneg (M.K3 x), mul_nonneg hRC_nn (norm_nonneg x),
      show ‖M.K3 x‖ ^ 2 ≤ (((R : ℝ) + C) * ‖x‖) ^ 2 by rw [mul_pow]; exact hK3_norm]
  obtain ⟨R₀, w₀, hw₀, hv_eq⟩ := spin_decomp M v
  have hv_R₀ : v ∈ (⨆ m ∈ Finset.range R₀, spinSub M m : Submodule ℂ V) := by
    rw [hv_eq]; exact Submodule.sum_mem _ fun m hm =>
      le_iSup₂ (f := fun k (_ : k ∈ Finset.range R₀) => spinSub M k) m hm (hw₀ m)
  let B : ℝ := (R₀ : ℝ) + C + 2
  have hB_pos : 0 < B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) R₀]
  have hind : ∀ n : ℕ, ((((-I : ℂ) • M.K3 : V →ₗ[ℂ] V)^[n]) v) ∈ S₀ ∧
      ((((-I : ℂ) • M.K3 : V →ₗ[ℂ] V)^[n]) v) ∈ (⨆ m ∈ Finset.range (R₀ + 2 * n), spinSub M m : Submodule ℂ V) ∧
      ‖((((-I : ℂ) • M.K3 : V →ₗ[ℂ] V)^[n]) v)‖ ≤ B ^ n * (n.factorial : ℝ) * ‖v‖ := fun n => by
    induction n with
    | zero => exact ⟨hv, by simpa using hv_R₀, by simp⟩
    | succ n ih =>
      rcases ih with ⟨hS_n, hR_n, hnorm_n⟩
      rw [Function.iterate_succ_apply']
      rcases hstep (R₀ + 2 * n) _ hS_n hR_n with ⟨hS_s, hR_s, hnorm_s⟩
      refine ⟨hS_s, by simpa only [show R₀ + 2 * (n + 1) = R₀ + 2 * n + 2 by omega] using hR_s, ?_⟩
      have hfac : ((R₀ + 2 * n : ℕ) : ℝ) + C ≤ B * ((n + 1 : ℕ) : ℝ) := by
        dsimp [B]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) R₀, Nat.cast_nonneg (α := ℝ) n]
      calc ‖((-I : ℂ) • M.K3) ((((-I : ℂ) • M.K3 : V →ₗ[ℂ] V)^[n]) v)‖
          ≤ (((R₀ + 2 * n : ℕ) : ℝ) + C) * ‖((((-I : ℂ) • M.K3 : V →ₗ[ℂ] V)^[n]) v)‖ := hnorm_s
        _ ≤ (B * ((n + 1 : ℕ) : ℝ)) * (B ^ n * (n.factorial : ℝ) * ‖v‖) :=
            mul_le_mul hfac hnorm_n (norm_nonneg _) (mul_nonneg hB_pos.le (Nat.cast_nonneg _))
        _ = B ^ (n + 1) * ((n + 1).factorial : ℝ) * ‖v‖ := by
            rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
  exact ⟨B, hB_pos, fun n => (hind n).2.2⟩

/-- Bounded exponential growth for `(-I) • M.J3` and `(-(1/2)) • (M.Jp - M.Jm)` on any `v : V`. -/
theorem sl2c_rot_iter_bounds (M : SL2CUnitaryGKModule V) (v : V) :
    (∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ‖((((-I : ℂ) • M.J3 : V →ₗ[ℂ] V)^[n]) v)‖ ≤ B ^ n * (n.factorial : ℝ) * ‖v‖) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      ‖((((-(1 / 2 : ℂ)) • (M.Jp - M.Jm) : V →ₗ[ℂ] V)^[n]) v)‖ ≤ B ^ n * (n.factorial : ℝ) * ‖v‖) := by
  obtain ⟨R, w, hw, hv_eq⟩ := spin_decomp M v
  let Bnd : Submodule ℂ V := ⨆ m ∈ Finset.range R, spinSub M m
  have hv_Bnd : v ∈ Bnd := by
    rw [hv_eq]; exact Bnd.sum_mem fun m hm => le_iSup₂ (f := fun k (_ : k ∈ Finset.range R) => spinSub M k) m hm (hw m)
  have hBnd_J : ∀ x ∈ Bnd, M.J3 x ∈ Bnd ∧ M.Jp x ∈ Bnd ∧ M.Jm x ∈ Bnd := by
    have h3 : Bnd ≤ Bnd.comap M.J3 := iSup₂_le fun m hm y hy =>
      le_iSup₂ (f := fun k (_ : k ∈ Finset.range R) => spinSub M k) m hm (spinSub_J_inv M m hy).1
    have hp : Bnd ≤ Bnd.comap M.Jp := iSup₂_le fun m hm y hy =>
      le_iSup₂ (f := fun k (_ : k ∈ Finset.range R) => spinSub M k) m hm (spinSub_J_inv M m hy).2.1
    have hm' : Bnd ≤ Bnd.comap M.Jm := iSup₂_le fun m hm y hy =>
      le_iSup₂ (f := fun k (_ : k ∈ Finset.range R) => spinSub M k) m hm (spinSub_J_inv M m hy).2.2
    exact fun x hx => ⟨h3 hx, hp hx, hm' hx⟩
  have hnorms : ∀ x ∈ Bnd, ‖M.J3 x‖ ≤ ((R : ℝ) + 1) * ‖x‖ ∧
      ‖M.Jp x‖ ≤ (2 * ((R : ℝ) + 1)) * ‖x‖ ∧ ‖M.Jm x‖ ≤ (2 * ((R : ℝ) + 1)) * ‖x‖ := fun x hx => by
    have hid : ⟪x, su2Cas M x⟫_ℂ = ⟪M.J3 x, M.J3 x⟫_ℂ + (1 / 2 : ℂ) * ⟪M.Jm x, M.Jm x⟫_ℂ + (1 / 2 : ℂ) * ⟪M.Jp x, M.Jp x⟫_ℂ := by
      simp only [su2Cas, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        inner_add_right, inner_smul_right, ← M.J3_herm, ← M.Jp_adj, ← M.Jm_adj]; ring
    have hre := congr_arg Complex.re hid
    have hre_rhs : (⟪M.J3 x, M.J3 x⟫_ℂ + (1 / 2 : ℂ) * ⟪M.Jm x, M.Jm x⟫_ℂ + (1 / 2 : ℂ) * ⟪M.Jp x, M.Jp x⟫_ℂ).re =
        ‖M.J3 x‖ ^ 2 + (1 / 2 : ℝ) * ‖M.Jm x‖ ^ 2 + (1 / 2 : ℝ) * ‖M.Jp x‖ ^ 2 := by
      simp [inner_self_eq_norm_sq_to_K, sq]
    rw [hre_rhs] at hre
    have hle := re_inner_su2Cas_le M hx
    have hR1 : 0 ≤ (R : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) R]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [norm_nonneg (M.J3 x), mul_nonneg hR1 (norm_nonneg x), sq_nonneg ‖M.Jp x‖, sq_nonneg ‖M.Jm x‖]
    · nlinarith [norm_nonneg (M.Jp x), mul_nonneg hR1 (norm_nonneg x), sq_nonneg ‖M.J3 x‖, sq_nonneg ‖M.Jm x‖]
    · nlinarith [norm_nonneg (M.Jm x), mul_nonneg hR1 (norm_nonneg x), sq_nonneg ‖M.J3 x‖, sq_nonneg ‖M.Jp x‖]
  have hgen (T : V →ₗ[ℂ] V) (B : ℝ) (hB : 0 < B)
      (hT_mem : ∀ x ∈ Bnd, T x ∈ Bnd) (hT_norm : ∀ x ∈ Bnd, ‖T x‖ ≤ B * ‖x‖) :
      ∃ B' : ℝ, 0 < B' ∧ ∀ n : ℕ, ‖(T^[n]) v‖ ≤ B' ^ n * (n.factorial : ℝ) * ‖v‖ := by
    refine ⟨B, hB, fun n => ?_⟩
    have hind : ∀ k : ℕ, (T^[k]) v ∈ Bnd ∧ ‖(T^[k]) v‖ ≤ B ^ k * ‖v‖ := fun k => by
      induction k with
      | zero => exact ⟨hv_Bnd, by simp⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨hT_mem _ ih.1, (hT_norm _ ih.1).trans ?_⟩
        calc B * ‖(T^[k]) v‖ ≤ B * (B ^ k * ‖v‖) := mul_le_mul_of_nonneg_left ih.2 hB.le
          _ = B ^ (k + 1) * ‖v‖ := by rw [pow_succ]; ring
    have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    calc ‖(T^[n]) v‖ ≤ B ^ n * ‖v‖ := (hind n).2
      _ = B ^ n * 1 * ‖v‖ := by ring
      _ ≤ B ^ n * (n.factorial : ℝ) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (pow_nonneg hB.le n)) (norm_nonneg v)
  refine ⟨hgen ((-I : ℂ) • M.J3) ((R : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) R])
      (fun x hx => Bnd.smul_mem _ (hBnd_J x hx).1)
      (fun x hx => by simpa [LinearMap.smul_apply, norm_smul] using (hnorms x hx).1),
    hgen ((-(1 / 2 : ℂ)) • (M.Jp - M.Jm)) (2 * ((R : ℝ) + 1)) (by linarith [Nat.cast_nonneg (α := ℝ) R])
      (fun x hx => Bnd.smul_mem _ (Bnd.sub_mem (hBnd_J x hx).2.1 (hBnd_J x hx).2.2))
      (fun x hx => ?_)⟩
  calc ‖((-(1 / 2 : ℂ)) • (M.Jp - M.Jm)) x‖
      = (1 / 2 : ℝ) * ‖M.Jp x - M.Jm x‖ := by
        rw [LinearMap.smul_apply, LinearMap.sub_apply, norm_smul, norm_neg]; norm_num
    _ ≤ (1 / 2 : ℝ) * (‖M.Jp x‖ + ‖M.Jm x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (2 * ((R : ℝ) + 1) * ‖x‖ + 2 * ((R : ℝ) + 1) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (hnorms x hx).2.1 (hnorms x hx).2.2) (by norm_num)
    _ = 2 * ((R : ℝ) + 1) * ‖x‖ := by ring

end SL2CAnalytic

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
