/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SL2CGKOps
import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SL2CAnalyticVectors
import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CGKModelsEquiv
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Unconditional Hilbert-Space Classification & Global Unitary Rigidity for `SL(2, ℂ)`

Completes the Harish-Chandra bridge for `SL(2, ℂ)` (the zero-momentum `p = 0` sector of 4D
Poincaré `PoincareCover`):
1. **Algebraic Irreducibility (`sl2cIrredToGKModule_isIrreducible`):**
   For EVERY strongly continuous topologically irreducible unitary representation `(H, U)` of
   `SL(2, ℂ)`, the canonical admissible `(𝔰𝔩(2, ℂ), SU(2))`-module `sl2cIrredToGKModule U hU hirr`
   is algebraically irreducible (proved via real-analytic vector bounds on `su2Rot3`, `su2Rot2`,
   `sl2cBoost3` + `su2_exists_ZYZ` + `sl2c_exists_KAK`).
2. **Unconditional Gel'fand–Naimark Classification (`sl2c_unconditional_gk_classification`):**
   Every strongly continuous topologically irreducible unitary representation `(H, U)` of
   `SL(2, ℂ)` has `dim_ℂ H(j, top) ≤ 1`, `dim_ℂ H(j) ≤ j + 1`, and its canonical
   `(𝔰𝔩(2, ℂ), SU(2))`-module is unitarily `(𝔤, K)`-isomorphic to `sl2cGKModel F` for a **unique**
   `F : SL2CUnitaryFamily`.
3. **Global Hilbert-Space Unitary Rigidity (`sl2c_global_unitary_equiv_of_same_family`):**
   Any two strongly continuous topologically irreducible unitary Hilbert-space representations of
   `SL(2, ℂ)` classified by the same `F : SL2CUnitaryFamily` are **globally unitarily equivalent**
   as `SL(2, ℂ)` group representations (`∃ V : H₁ ≃ₗᵢ[ℂ] H₂, ∀ g x, V (U₁ g x) = U₂ g (V x)`).
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory MackeyPolar Filter Topology
open scoped Matrix InnerProductSpace ContDiff MackeyPolar
noncomputable section

section SL2CBridge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Section 1: Analytic-Vector Invariance & Intertwining Helpers -/

/-- If `D` preserves `S₀`, differentiates `t ↦ U (γ t) v.1`, and satisfies a uniform Cauchy bound
on `v ∈ S₀`, then `U (γ t)` preserves the Hilbert-space closure `Kcl` of `S₀`. -/
private lemma sl2c_closure_oneParam_inv (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (S₀ : Submodule ℂ (SL2CKFinite U hU))
    (γ : ℝ → SL2C) (hγ0 : γ 0 = 1)
    (D : SL2CKFinite U hU →ₗ[ℂ] SL2CKFinite U hU) (hD_S₀ : ∀ v ∈ S₀, D v ∈ S₀)
    (hderiv : ∀ (v : SL2CKFinite U hU) (t₀ : ℝ), HasDerivAt (fun t => U (γ t) v.1) (U (γ t₀) (D v).1) t₀)
    (hbound : ∀ v ∈ S₀, ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ‖((D^[n]) v)‖ ≤ B ^ n * (n.factorial : ℝ) * ‖v‖)
    (t : ℝ) {x : H} (hx : x ∈ (S₀.map (SL2CKFinite U hU).subtype).topologicalClosure) :
    U (γ t) x ∈ (S₀.map (SL2CKFinite U hU).subtype).topologicalClosure := by
  let Kcl : Submodule ℂ H := (S₀.map (SL2CKFinite U hU).subtype).topologicalClosure
  have hKcl_cl : IsClosed (Kcl : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace Kcl := hKcl_cl.completeSpace_coe
  have hsub : ∀ y ∈ S₀.map (SL2CKFinite U hU).subtype, U (γ t) y ∈ Kcl := by
    rintro _ ⟨v, hvS₀, rfl⟩
    rw [← Submodule.orthogonal_orthogonal Kcl]; intro u hu
    obtain ⟨B, hB_pos, hB⟩ := hbound v hvS₀
    have hDn : ∀ n : ℕ, (D^[n]) v ∈ S₀ := fun n => by
      induction n with
      | zero => exact hvS₀
      | succ n ih => rw [Function.iterate_succ_apply']; exact hD_S₀ _ ih
    let f : ℕ → ℝ → ℂ := fun n s => ⟪u, U (γ s) ((D^[n]) v).1⟫_ℂ
    have hf_deriv : ∀ n s, HasDerivAt (f n) (f (n + 1) s) s := fun n s =>
      (((innerSL ℂ u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hderiv ((D^[n]) v) s)).congr_deriv
        (by dsimp only [f, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply]; rw [Function.iterate_succ_apply'])
    have hf_zero : ∀ n, f n 0 = 0 := fun n => by
      simp only [f, hγ0, map_one, LinearIsometry.coe_one, id_eq]
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hu _
        (Submodule.le_topologicalClosure _ ⟨(D^[n]) v, hDn n, rfl⟩))
    have hf_bound : ∀ n s, ‖f n s‖ ≤ (‖u‖ * ‖v‖) * B ^ n * (n.factorial : ℝ) := fun n s => by
      calc ‖⟪u, U (γ s) ((D^[n]) v).1⟫_ℂ‖
          ≤ ‖u‖ * ‖U (γ s) ((D^[n]) v).1‖ := norm_inner_le_norm _ _
        _ = ‖u‖ * ‖((D^[n]) v)‖ := by rw [(U (γ s)).norm_map]; rfl
        _ ≤ ‖u‖ * (B ^ n * (n.factorial : ℝ) * ‖v‖) := mul_le_mul_of_nonneg_left (hB n) (norm_nonneg u)
        _ = (‖u‖ * ‖v‖) * B ^ n * (n.factorial : ℝ) := by ring
    have h0 := analytic_eq_zero_of_derivs_zero f hf_deriv hB_pos
      (mul_nonneg (norm_nonneg u) (norm_nonneg v)) hf_bound hf_zero t
    simpa only [f, Function.iterate_zero, id_eq, Submodule.coe_subtype] using h0
  exact (hKcl_cl.preimage (U (γ t)).continuous).closure_subset_iff.mpr hsub hx

/-- If a unitary map `V : H₁ ≃ₗᵢ[ℂ] H₂` extends `e` on `K`-finite vectors, and `e` intertwines
generators `D₁, D₂` satisfying a uniform Cauchy bound, then `V` intertwines `U₁ (γ t)` and `U₂ (γ t)`. -/
private lemma sl2c_unitary_intertwine_oneParam
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U₁ : SL2C →* (H₁ →ₗᵢ[ℂ] H₁)) (hU₁ : ∀ v : H₁, Continuous fun g : SL2C => U₁ g v)
    (U₂ : SL2C →* (H₂ →ₗᵢ[ℂ] H₂)) (hU₂ : ∀ v : H₂, Continuous fun g : SL2C => U₂ g v)
    (V : H₁ ≃ₗᵢ[ℂ] H₂) (e : SL2CKFinite U₁ hU₁ ≃ₗᵢ[ℂ] SL2CKFinite U₂ hU₂)
    (hV_coe : ∀ v : SL2CKFinite U₁ hU₁, V v.1 = (e v).1)
    (γ : ℝ → SL2C) (hγ0 : γ 0 = 1)
    (D₁ : SL2CKFinite U₁ hU₁ →ₗ[ℂ] SL2CKFinite U₁ hU₁) (D₂ : SL2CKFinite U₂ hU₂ →ₗ[ℂ] SL2CKFinite U₂ hU₂)
    (he_D : ∀ v, e (D₁ v) = D₂ (e v))
    (hd₁ : ∀ (v : SL2CKFinite U₁ hU₁) (t₀ : ℝ), HasDerivAt (fun t => U₁ (γ t) v.1) (U₁ (γ t₀) (D₁ v).1) t₀)
    (hd₂ : ∀ (w : SL2CKFinite U₂ hU₂) (t₀ : ℝ), HasDerivAt (fun t => U₂ (γ t) w.1) (U₂ (γ t₀) (D₂ w).1) t₀)
    (hbound : ∀ v : SL2CKFinite U₁ hU₁, ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ‖((D₁^[n]) v)‖ ≤ B ^ n * (n.factorial : ℝ) * ‖v‖)
    (t : ℝ) (x : H₁) :
    V (U₁ (γ t) x) = U₂ (γ t) (V x) := by
  have hd_dense : DenseRange (SL2CKFinite U₁ hU₁).subtype := fun y => by
    change y ∈ closure (Set.range (Subtype.val : SL2CKFinite U₁ hU₁ → H₁))
    rw [Subtype.range_coe]
    show y ∈ (SL2CKFinite U₁ hU₁).topologicalClosure
    rw [SL2CKFinite, sl2cKFinite_dense U₁ hU₁]; trivial
  have hfin (v : SL2CKFinite U₁ hU₁) : V (U₁ (γ t) v.1) = U₂ (γ t) (V v.1) := by
    refine sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℂ) |>.mp ?_)
    set u : H₂ := V (U₁ (γ t) v.1) - U₂ (γ t) (V v.1)
    obtain ⟨B, hB_pos, hB⟩ := hbound v
    let f : ℕ → ℝ → ℂ := fun n s =>
      ⟪u, V (U₁ (γ s) ((D₁^[n]) v).1) - U₂ (γ s) (V ((D₁^[n]) v).1)⟫_ℂ
    have hf_deriv : ∀ n s, HasDerivAt (f n) (f (n + 1) s) s := fun n s => by
      have h1 := ((V.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt s
        (hd₁ ((D₁^[n]) v) s)
      have h2 := hd₂ (e ((D₁^[n]) v)) s
      have hval_n : V ((D₁^[n]) v).1 = (e ((D₁^[n]) v)).1 := hV_coe _
      have hval_s : V ((D₁^[n + 1]) v).1 = (D₂ (e ((D₁^[n]) v))).1 := by
        rw [hV_coe, Function.iterate_succ_apply', he_D]
      have h2' : HasDerivAt (fun r => U₂ (γ r) (V ((D₁^[n]) v).1))
          (U₂ (γ s) (V ((D₁^[n + 1]) v).1)) s := by rw [hval_n, hval_s]; exact h2
      exact (((innerSL ℂ u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (h1.fun_sub h2')).congr_deriv
        (by dsimp only [f, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply]; rw [Function.iterate_succ_apply']; rfl)
    have hf_zero : ∀ n, f n 0 = 0 := fun n => by simp [f, hγ0]
    have hf_bound : ∀ n s, ‖f n s‖ ≤ (2 * ‖u‖ * ‖v‖) * B ^ n * (n.factorial : ℝ) := fun n s => by
      have htr : ‖V (U₁ (γ s) ((D₁^[n]) v).1) - U₂ (γ s) (V ((D₁^[n]) v).1)‖ ≤ 2 * ‖((D₁^[n]) v)‖ := by
        calc ‖V (U₁ (γ s) ((D₁^[n]) v).1) - U₂ (γ s) (V ((D₁^[n]) v).1)‖
            ≤ ‖V (U₁ (γ s) ((D₁^[n]) v).1)‖ + ‖U₂ (γ s) (V ((D₁^[n]) v).1)‖ := norm_sub_le _ _
          _ = ‖((D₁^[n]) v)‖ + ‖((D₁^[n]) v)‖ := by rw [V.norm_map, (U₁ _).norm_map, (U₂ _).norm_map, V.norm_map]; rfl
          _ = 2 * ‖((D₁^[n]) v)‖ := by ring
      calc ‖f n s‖ ≤ ‖u‖ * ‖V (U₁ (γ s) ((D₁^[n]) v).1) - U₂ (γ s) (V ((D₁^[n]) v).1)‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * (2 * ‖((D₁^[n]) v)‖) := mul_le_mul_of_nonneg_left htr (norm_nonneg u)
        _ ≤ ‖u‖ * (2 * (B ^ n * (n.factorial : ℝ) * ‖v‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB n) zero_le_two) (norm_nonneg u)
        _ = (2 * ‖u‖ * ‖v‖) * B ^ n * (n.factorial : ℝ) := by ring
    have h0 := analytic_eq_zero_of_derivs_zero f hf_deriv hB_pos
      (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg u)) (norm_nonneg v)) hf_bound hf_zero t
    simpa only [f, Function.iterate_zero, id_eq] using h0
  exact congr_fun (hd_dense.equalizer (V.continuous.comp (U₁ (γ t)).continuous)
    ((U₂ (γ t)).continuous.comp V.continuous) (funext hfin)) x

/-! ### Section 2: Algebraic Irreducibility of `sl2cIrredToGKModule` -/

/-- Every nonzero `J₃, J₊, J₋`-invariant subspace of an `SL2CUnitaryGKModule` contains a nonzero
highest-weight vector. -/
private lemma exists_hw_vec_of_J_inv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) {S : Submodule ℂ V}
    (hJ3 : ∀ v ∈ S, M.J3 v ∈ S) (hJp : ∀ v ∈ S, M.Jp v ∈ S) (hJm : ∀ v ∈ S, M.Jm v ∈ S)
    {x₀ : V} (hx₀S : x₀ ∈ S) (hx₀0 : x₀ ≠ 0) :
    ∃ (n₀ : ℕ) (v₀ : V), v₀ ∈ S ∧ v₀ ∈ M.highestWeightSpace n₀ ∧ v₀ ≠ 0 := by
  obtain ⟨R, w, hw, hx_eq⟩ := spin_decomp M x₀
  have hw_S := spin_components_mem M hJ3 hJp hJm _ w (fun n _ => hw n) (hx_eq ▸ hx₀S)
  obtain ⟨n₀, hn₀R, hwn₀_ne⟩ : ∃ n ∈ Finset.range R, w n ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx₀0 (by rw [hx_eq, Finset.sum_eq_zero hall])
  set y₀ := w n₀
  have hy₀_spin : y₀ ∈ spinSub M n₀ := hw n₀
  have hy₀_S : y₀ ∈ S := hw_S n₀ hn₀R
  have hnilp : (M.Jp ^ (n₀ + 1)) y₀ = 0 := by
    have hpow : ∀ (r : ℕ) (u : V), u ∈ M.highestWeightSpace n₀ → (M.Jp ^ (r + 1)) ((M.Jm ^ r) u) = 0 := by
      intro r; induction r with
      | zero => intro u hu; simp [(M.mem_highestWeightSpace.mp hu).2]
      | succ r ih =>
        intro u hu
        have h1 : (M.Jp ^ (r + 2)) ((M.Jm ^ (r + 1)) u) = (M.Jp ^ (r + 1)) (M.Jp ((M.Jm ^ (r + 1)) u)) := by
          rw [pow_succ]; rfl
        rw [h1, (su2_ladder_on_hw M hu r).2, map_smul, ih u hu, smul_zero]
    have hvan_all : ∀ (u : V), u ∈ M.highestWeightSpace n₀ → ∀ r : ℕ, (M.Jp ^ (n₀ + 1)) ((M.Jm ^ r) u) = 0 := fun u hu r => by
      by_cases hr : r ≤ n₀
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
        have hpow_add : (M.Jp ^ (n₀ + 1)) ((M.Jm ^ r) u) = (M.Jp ^ d) ((M.Jp ^ (r + 1)) ((M.Jm ^ r) u)) := by
          rw [show n₀ + 1 = d + (r + 1) by omega, pow_add]; rfl
        rw [hpow_add, hpow r u hu, map_zero]
      · have hjm0 : (M.Jm ^ r) u = 0 := by
          have hsucc : (M.Jm ^ (n₀ + 1)) u = 0 := inner_self_eq_zero (𝕜 := ℂ) |>.mp <| by
            have hstep : (M.Jm ^ (n₀ + 1)) u = M.Jm ((M.Jm ^ n₀) u) := by rw [pow_succ']; rfl
            conv_lhs => rw [hstep]
            rw [M.Jm_adj, ← hstep, (su2_ladder_on_hw M hu n₀).2]; simp
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show n₀ + 1 ≤ r by omega)
          induction d with
          | zero => simpa using hsucc
          | succ d ihd =>
            rw [show n₀ + 1 + (d + 1) = (n₀ + 1 + d) + 1 by omega, pow_succ']
            change M.Jm ((M.Jm ^ (n₀ + 1 + d)) u) = 0; rw [ihd (by omega), map_zero]
        rw [hjm0, map_zero]
    exact Submodule.span_induction (p := fun y _ => (M.Jp ^ (n₀ + 1)) y = 0)
      (by rintro _ ⟨r, u, hu, rfl⟩; exact hvan_all u hu r) (by simp)
      (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun c _ _ ha => by rw [map_smul, ha, smul_zero]) hy₀_spin
  classical
  let k := Nat.find (⟨n₀ + 1, hnilp⟩ : ∃ m, (M.Jp ^ m) y₀ = 0)
  have hk_eq : (M.Jp ^ k) y₀ = 0 := Nat.find_spec (⟨n₀ + 1, hnilp⟩ : ∃ m, (M.Jp ^ m) y₀ = 0)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 => hwn₀_ne (by simpa [hk0] using hk_eq)
  set z₀ := (M.Jp ^ (k - 1)) y₀
  have hz₀_ne : z₀ ≠ 0 := Nat.find_min (⟨n₀ + 1, hnilp⟩ : ∃ m, (M.Jp ^ m) y₀ = 0) (by omega)
  have hz₀_Jp : M.Jp z₀ = 0 := by
    have h1 : M.Jp z₀ = (M.Jp ^ k) y₀ := by rw [show k = (k - 1) + 1 by omega, pow_succ']; rfl
    rw [h1, hk_eq]
  have hz₀_S : z₀ ∈ S := by
    have hiter : ∀ m : ℕ, (M.Jp ^ m) y₀ ∈ S := fun m => by
      induction m with
      | zero => exact hy₀_S
      | succ m ih => rw [pow_succ']; exact hJp _ ih
    exact hiter (k - 1)
  have hz₀_spin : z₀ ∈ spinSub M n₀ := by
    have hiter : ∀ m : ℕ, (M.Jp ^ m) y₀ ∈ spinSub M n₀ := fun m => by
      induction m with
      | zero => exact hy₀_spin
      | succ m ih => rw [pow_succ']; exact (spinSub_J_inv M n₀ ih).2.1
    exact hiter (k - 1)
  have hz₀_J3 : M.J3 z₀ = (((n₀ : ℝ) / 2 : ℝ) : ℂ) • z₀ := by
    let diff := M.J3 z₀ - (((n₀ : ℝ) / 2 : ℝ) : ℂ) • z₀
    have hdiff_spin : diff ∈ spinSub M n₀ := Submodule.sub_mem _ (spinSub_J_inv M n₀ hz₀_spin).1 (Submodule.smul_mem _ _ hz₀_spin)
    have hJ3_diff : M.J3 diff = (-(((n₀ : ℝ) / 2 + 1 : ℝ) : ℂ)) • diff := by
      have hcas := su2Cas_on_spinSub M hz₀_spin
      rw [su2Cas_eq, hz₀_Jp, map_zero, add_zero] at hcas
      dsimp only [diff]; rw [map_sub, map_smul]
      have hsub : M.J3 (M.J3 z₀) = (((((n₀ : ℝ) / 2) * ((n₀ : ℝ) / 2 + 1) : ℝ) : ℂ)) • z₀ - M.J3 z₀ := eq_sub_of_add_eq hcas
      rw [hsub]; push_cast; module
    have horth : ∀ y ∈ spinSub M n₀, ⟪diff, y⟫_ℂ = 0 := fun y hy =>
      Submodule.span_induction (p := fun y _ => ⟪diff, y⟫_ℂ = 0)
        (by
          rintro _ ⟨r, u, hu, rfl⟩
          by_cases hr : r ≤ n₀
          · have hH := M.J3_herm diff ((M.Jm ^ r) u)
            rw [hJ3_diff, (su2_ladder_on_hw M hu r).1, inner_smul_left, inner_smul_right,
              map_neg, Complex.conj_ofReal] at hH
            have hne : (-(((n₀ : ℝ) / 2 + 1 : ℝ) : ℂ) - (((n₀ : ℝ) / 2 - (r : ℝ) : ℝ) : ℂ)) ≠ 0 := fun h0 => by
              have hle : (r : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hr
              have h2 : (((-((n₀ : ℝ) / 2 + 1) : ℝ) : ℂ)) = (((n₀ : ℝ) / 2 - (r : ℝ) : ℝ) : ℂ) := by
                rw [Complex.ofReal_neg]; exact sub_eq_zero.mp h0
              have h1 := Complex.ofReal_injective h2
              linarith
            exact mul_left_cancel₀ hne (by linear_combination hH)
          · have hjm0 : (M.Jm ^ r) u = 0 := by
              have hsucc : (M.Jm ^ (n₀ + 1)) u = 0 := inner_self_eq_zero (𝕜 := ℂ) |>.mp <| by
                have hstep : (M.Jm ^ (n₀ + 1)) u = M.Jm ((M.Jm ^ n₀) u) := by rw [pow_succ']; rfl
                conv_lhs => rw [hstep]
                rw [M.Jm_adj, ← hstep, (su2_ladder_on_hw M hu n₀).2]; simp
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show n₀ + 1 ≤ r by omega)
              induction d with
              | zero => simpa using hsucc
              | succ d ihd =>
                rw [show n₀ + 1 + (d + 1) = (n₀ + 1 + d) + 1 by omega, pow_succ']
                change M.Jm ((M.Jm ^ (n₀ + 1 + d)) u) = 0; rw [ihd (by omega), map_zero]
            rw [hjm0, inner_zero_right])
        (by simp) (fun _ _ _ _ ha hb => by simp [inner_add_right, ha, hb])
        (fun c _ _ ha => by simp [inner_smul_right, ha]) hy
    exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℂ) |>.mp (horth diff hdiff_spin))
  exact ⟨n₀, z₀, hz₀_S, M.mem_highestWeightSpace.mpr ⟨hz₀_J3, hz₀_Jp⟩, hz₀_ne⟩

/-- **Algebraic Irreducibility Theorem for `SL(2, ℂ)`:**
For EVERY strongly continuous topologically irreducible unitary representation `(H, U)` of
`SL(2, ℂ)`, the canonical admissible `(𝔰𝔩(2, ℂ), SU(2))`-module `sl2cIrredToGKModule U hU hirr`
is algebraically irreducible. -/
theorem sl2cIrredToGKModule_isIrreducible (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (hirr : IsUnitaryIrreducible U) :
    (sl2cIrredToGKModule U hU hirr).IsIrreducible := by
  let M := sl2cIrredToGKModule U hU hirr
  have hnt : Nontrivial (SL2CKFinite U hU) := by
    have : Nontrivial H := hirr.1
    obtain ⟨j, hj_ne⟩ := su2_exists_isotypicOp_ne_zero (su2Restrict U) (su2Restrict_continuous U hU)
    obtain ⟨x, hx⟩ : ∃ x : H, su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) j x ≠ 0 := by
      by_contra h; push Not at h; exact hj_ne (ContinuousLinearMap.ext h)
    exact ⟨⟨⟨su2IsotypicOp (su2Restrict U) (su2Restrict_continuous U hU) j x,
      Submodule.subset_span (Set.mem_iUnion.mpr ⟨j, ⟨x, rfl⟩⟩)⟩, 0, fun h => hx (congr_arg Subtype.val h)⟩⟩
  refine ⟨hnt, fun S hS_J3 hS_Jp hS_Jm hS_K3 hS_Kp hS_Km => ?_⟩
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨x₀, hx₀S, hx₀0⟩ : ∃ x ∈ S, x ≠ 0 := by
      by_contra h; push Not at h; exact hbot (eq_bot_iff.mpr h)
    obtain ⟨n₀, w₀, hw₀S, hw₀W, hw₀0⟩ := exists_hw_vec_of_J_inv M hS_J3 hS_Jp hS_Jm hx₀S hx₀0
    -- `M.casimir1` preserves the finite-dim nonzero space `S ⊓ M.highestWeightSpace n₀`, giving a real eigenvalue `c₁`.
    let SW : Submodule ℂ (SL2CKFinite U hU) := S ⊓ M.highestWeightSpace n₀
    have : FiniteDimensional ℂ (M.highestWeightSpace n₀) := M.highestWeightSpace_finDim n₀
    have : FiniteDimensional ℂ SW := Submodule.finiteDimensional_of_le inf_le_right
    have : Nontrivial SW := ⟨⟨⟨w₀, hw₀S, hw₀W⟩, 0, fun h => hw₀0 (congr_arg Subtype.val h)⟩⟩
    have hC₁_SW : ∀ v ∈ SW, M.casimir1 v ∈ SW := fun v ⟨hvS, hvW⟩ => by
      have hS_cas : M.casimir1 v ∈ S := by
        simp only [SL2CUnitaryGKModule.casimir1, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.comp_apply, LinearMap.smul_apply]
        exact S.sub_mem (S.add_mem (hS_J3 _ (hS_J3 v hvS)) (S.smul_mem _ (S.add_mem (hS_Jp _ (hS_Jm v hvS)) (hS_Jm _ (hS_Jp v hvS)))))
          (S.add_mem (hS_K3 _ (hS_K3 v hvS)) (S.smul_mem _ (S.add_mem (hS_Kp _ (hS_Km v hvS)) (hS_Km _ (hS_Kp v hvS)))))
      refine ⟨hS_cas, M.mem_highestWeightSpace.mpr ?_⟩
      rcases M.mem_highestWeightSpace.mp hvW with ⟨h3, hp⟩
      exact ⟨by rw [← (M.casimir1_comm v).1, h3, map_smul], by rw [← (M.casimir1_comm v).2.1, hp, map_zero]⟩
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (LinearMap.restrict M.casimir1 hC₁_SW)
    obtain ⟨⟨v₀, hv₀S, hv₀W⟩, hv₀_eig⟩ := hμ.exists_hasEigenvector
    have hv₀0 : v₀ ≠ 0 := fun h => hv₀_eig.2 (Subtype.ext h)
    have hC₁v₀ : M.casimir1 v₀ = μ • v₀ := congr_arg Subtype.val hv₀_eig.apply_eq_smul
    have hμ_real : star μ = μ := by
      have h1 := M.casimir1_herm v₀ v₀; rw [hC₁v₀, inner_smul_left, inner_smul_right] at h1
      exact mul_right_cancel₀ (inner_self_ne_zero.mpr hv₀0) h1
    set c₁ : ℝ := μ.re
    have hμc : μ = (c₁ : ℂ) := Complex.ext rfl (by
      have h0 : -μ.im = μ.im := by simpa using congr_arg Complex.im hμ_real
      simp only [Complex.ofReal_im]; linarith)
    rw [hμc] at hC₁v₀
    let Qop : SL2CKFinite U hU →ₗ[ℂ] SL2CKFinite U hU := M.casimir1 - (c₁ : ℂ) • LinearMap.id
    let S₀ : Submodule ℂ (SL2CKFinite U hU) := S ⊓ LinearMap.ker Qop
    have hS₀_C₁ : ∀ v ∈ S₀, M.casimir1 v = (c₁ : ℂ) • v := fun v hv => sub_eq_zero.mp hv.2
    have hS₀_J3 : ∀ v ∈ S₀, M.J3 v ∈ S₀ := fun v hv => ⟨hS_J3 v hv.1, by change Qop (M.J3 v) = 0; simp [Qop, (M.casimir1_comm v).1, hS₀_C₁ v hv]⟩
    have hS₀_Jp : ∀ v ∈ S₀, M.Jp v ∈ S₀ := fun v hv => ⟨hS_Jp v hv.1, by change Qop (M.Jp v) = 0; simp [Qop, (M.casimir1_comm v).2.1, hS₀_C₁ v hv]⟩
    have hS₀_Jm : ∀ v ∈ S₀, M.Jm v ∈ S₀ := fun v hv => ⟨hS_Jm v hv.1, by change Qop (M.Jm v) = 0; simp [Qop, (M.casimir1_comm v).2.2.1, hS₀_C₁ v hv]⟩
    have hS₀_K3 : ∀ v ∈ S₀, M.K3 v ∈ S₀ := fun v hv => ⟨hS_K3 v hv.1, by change Qop (M.K3 v) = 0; simp [Qop, (M.casimir1_comm v).2.2.2.1, hS₀_C₁ v hv]⟩
    have hv₀_S₀ : v₀ ∈ S₀ := ⟨hv₀S, by change Qop v₀ = 0; simp [Qop, hC₁v₀]⟩
    -- Prove `Kcl = (S₀.map subtype).topologicalClosure` is `U(SL(2, ℂ))`-invariant via `ZYZ` + `KAK`!
    let Kcl : Submodule ℂ H := (S₀.map (SL2CKFinite U hU).subtype).topologicalClosure
    have hKcl_cl : IsClosed (Kcl : Set H) := Submodule.isClosed_topologicalClosure _
    have hKcl_rot3 (t : ℝ) {x : H} (hx : x ∈ Kcl) : U (su2Rot3 t).1 x ∈ Kcl :=
      sl2c_closure_oneParam_inv U hU S₀ (fun s => (su2Rot3 s).1) su2Rot3_zero ((-I : ℂ) • M.J3)
        (fun v hv => S₀.smul_mem _ (hS₀_J3 v hv)) (sl2cIrredToGKModule_hasDerivAt_rot3 U hU hirr)
        (fun v _ => (sl2c_rot_iter_bounds M v).1) t hx
    have hKcl_rot2 (t : ℝ) {x : H} (hx : x ∈ Kcl) : U (su2Rot2 t).1 x ∈ Kcl :=
      sl2c_closure_oneParam_inv U hU S₀ (fun s => (su2Rot2 s).1) su2Rot2_zero ((-(1 / 2 : ℂ)) • (M.Jp - M.Jm))
        (fun v hv => S₀.smul_mem _ (S₀.sub_mem (hS₀_Jp v hv) (hS₀_Jm v hv))) (sl2cIrredToGKModule_hasDerivAt_rot2 U hU hirr)
        (fun v _ => (sl2c_rot_iter_bounds M v).2) t hx
    have hKcl_boost3 (t : ℝ) {x : H} (hx : x ∈ Kcl) : U (sl2cBoost3 t) x ∈ Kcl :=
      sl2c_closure_oneParam_inv U hU S₀ sl2cBoost3 sl2cBoost3_zero ((-I : ℂ) • M.K3)
        (fun v hv => S₀.smul_mem _ (hS₀_K3 v hv)) (sl2cIrredToGKModule_hasDerivAt_boost3 U hU hirr)
        (fun v hv => sl2c_boost3_iter_bound M S₀ c₁ hS₀_K3 hS₀_C₁ hv) t hx
    have hKcl_su2 (k : SU2) {x : H} (hx : x ∈ Kcl) : U k.1 x ∈ Kcl := by
      obtain ⟨α, β, γ, hk⟩ := su2_exists_ZYZ k
      rw [hk]; simp only [map_mul, LinearIsometry.coe_mul, Function.comp_apply]
      exact hKcl_rot3 α (hKcl_rot2 β (hKcl_rot3 γ hx))
    have hKcl_inv (g : SL2C) (x : H) (hx : x ∈ Kcl) : U g x ∈ Kcl := by
      obtain ⟨k₁, k₂, t, rfl⟩ := sl2c_exists_KAK g
      have hdb : sl2cDiagBoost t = sl2cBoost3 (2 * t) := by rw [sl2cBoost3, mul_div_cancel_left₀ _ two_ne_zero]
      rw [hdb]; simp only [map_mul, LinearIsometry.coe_mul, Function.comp_apply]
      exact hKcl_su2 k₁ (hKcl_boost3 (2 * t) (hKcl_su2 k₂ hx))
    have hKcl_ne : Kcl ≠ ⊥ := fun hbot => hv₀0 (Subtype.ext ((Submodule.mem_bot ℂ).mp
      (hbot ▸ Submodule.le_topologicalClosure _ ⟨v₀, hv₀_S₀, rfl⟩)))
    have hKcl_top : Kcl = ⊤ := (hirr.2 Kcl hKcl_cl hKcl_inv).resolve_left hKcl_ne
    -- Every finite-dim `spinSub M n` lies in `S₀` (since `(S₀ ⊓ spinSub M n)` has zero orth complement in `spinSub M n`)!
    have hspin_le (n : ℕ) : spinSub M n ≤ S₀ := by
      let U_sub : Submodule ℂ (spinSub M n) := S₀.comap (spinSub M n).subtype
      have : FiniteDimensional ℂ (spinSub M n) := spinSub_finDim M n
      have : CompleteSpace (spinSub M n) := FiniteDimensional.complete ℂ _
      have : CompleteSpace U_sub := (Submodule.closed_of_finiteDimensional U_sub).completeSpace_coe
      have horth_bot : U_subᗮ = ⊥ := eq_bot_iff.mpr fun w hw => by
        have horth_S₀ : ∀ y ∈ S₀.map (SL2CKFinite U hU).subtype, ⟪w.1.1, y⟫_ℂ = 0 := by
          rintro _ ⟨v, hvS₀, rfl⟩
          obtain ⟨R, f, hf, hv_eq⟩ := spin_decomp M v
          have hf_S₀ := spin_components_mem M hS₀_J3 hS₀_Jp hS₀_Jm _ f (fun m _ => hf m) (hv_eq ▸ hvS₀)
          have hv1 : v.1 = ∑ m ∈ Finset.range R, (f m).1 := by rw [hv_eq, AddSubmonoidClass.coe_finsetSum]
          change ⟪w.1.1, v.1⟫_ℂ = 0; rw [hv1, inner_sum]
          refine Finset.sum_eq_zero fun m hm => ?_
          by_cases hmn : m = n
          · subst hmn
            have hmemU : (⟨f m, hf m⟩ : spinSub M m) ∈ U_sub := hf_S₀ m hm
            exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal U_sub w).mp hw _ hmemU)
          · exact spinSub_orth M (Ne.symm hmn) w.2 (hf m)
        have hcl_orth : ∀ y ∈ Kcl, ⟪w.1.1, y⟫_ℂ = 0 :=
          (isClosed_eq (innerSL ℂ w.1.1).continuous continuous_const).closure_subset_iff.mpr horth_S₀
        exact Subtype.ext (Subtype.ext (inner_self_eq_zero (𝕜 := ℂ) |>.mp (hcl_orth w.1.1 (hKcl_top ▸ Submodule.mem_top))))
      have hU_top : U_sub = ⊤ := (Submodule.orthogonal_eq_bot_iff).mp horth_bot
      intro v hv; exact (hU_top ▸ Submodule.mem_top : (⟨v, hv⟩ : spinSub M n) ∈ U_sub)
    refine eq_top_iff.mpr fun v _ => ?_
    obtain ⟨R, w, hw, hv_eq⟩ := spin_decomp M v
    rw [hv_eq]; exact S.sum_mem fun n _ => (hspin_le n (hw n)).1

/-! ### Section 3: Unconditional Gel'fand–Naimark Classification & Global Unitary Rigidity -/

/-- **Unconditional Gel'fand–Naimark Classification for `SL(2, ℂ)` Hilbert-Space Representations:**
For EVERY strongly continuous topologically irreducible unitary representation `(H, U)` of
`SL(2, ℂ)` on ANY complex Hilbert space `H`:
1. every spin-`j/2` highest-weight space has `dim_ℂ ≤ 1` and every `SU(2)` isotypic space has
   `dim_ℂ ≤ j + 1`,
2. its canonical `(𝔰𝔩(2, ℂ), SU(2))`-module `sl2cIrredToGKModule U hU hirr` is irreducible and
   unitarily `(𝔤, K)`-isomorphic to `sl2cGKModel F` for a **unique** `F : SL2CUnitaryFamily`. -/
theorem sl2c_unconditional_gk_classification (U : SL2C →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (hirr : IsUnitaryIrreducible U) :
    (∀ j : ℕ, FiniteDimensional ℂ (sl2cHighestWeightSubspace U hU j) ∧
      Module.finrank ℂ (sl2cHighestWeightSubspace U hU j) ≤ 1) ∧
    (∀ j : ℕ, FiniteDimensional ℂ (sl2cIsotypicSubspace U hU j) ∧
      Module.finrank ℂ (sl2cIsotypicSubspace U hU j) ≤ j + 1) ∧
    ∃! F : SL2CUnitaryFamily, Nonempty (SL2CGKUnitaryEquiv (sl2cIrredToGKModule U hU hirr) (sl2cGKModel F)) :=
  ⟨sl2c_irred_highestWeight_finrank_le_one U hU hirr,
   sl2c_irred_isotypic_finrank_le U hU hirr,
   sl2c_gk_equiv_model (sl2cIrredToGKModule U hU hirr) (sl2cIrredToGKModule_isIrreducible U hU hirr)⟩

/-- **Global Hilbert-Space Unitary Equivalence from `(𝔤, K)`-Equivalence (`SL(2, ℂ)`):**
If two strongly continuous topologically irreducible unitary Hilbert-space representations
`(H₁, U₁)` and `(H₂, U₂)` of `SL(2, ℂ)` have unitarily isomorphic `(𝔰𝔩(2, ℂ), SU(2))`-modules,
then they are **globally unitarily equivalent** as `SL(2, ℂ)` group representations. -/
theorem sl2c_global_unitary_equiv_of_gk_equiv
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U₁ : SL2C →* (H₁ →ₗᵢ[ℂ] H₁)) (hU₁ : ∀ v : H₁, Continuous fun g : SL2C => U₁ g v)
    (hirr₁ : IsUnitaryIrreducible U₁)
    (U₂ : SL2C →* (H₂ →ₗᵢ[ℂ] H₂)) (hU₂ : ∀ v : H₂, Continuous fun g : SL2C => U₂ g v)
    (hirr₂ : IsUnitaryIrreducible U₂)
    (e : SL2CGKUnitaryEquiv (sl2cIrredToGKModule U₁ hU₁ hirr₁) (sl2cIrredToGKModule U₂ hU₂ hirr₂)) :
    ∃ V : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (g : SL2C) (x : H₁), V (U₁ g x) = U₂ g (V x) := by
  let M₁ := sl2cIrredToGKModule U₁ hU₁ hirr₁
  let M₂ := sl2cIrredToGKModule U₂ hU₂ hirr₂
  have hd₁ : DenseRange (SL2CKFinite U₁ hU₁).subtype := fun x => by
    change x ∈ closure (Set.range (Subtype.val : SL2CKFinite U₁ hU₁ → H₁))
    rw [Subtype.range_coe]; show x ∈ (SL2CKFinite U₁ hU₁).topologicalClosure
    rw [SL2CKFinite, sl2cKFinite_dense U₁ hU₁]; trivial
  have hd₂ : DenseRange (SL2CKFinite U₂ hU₂).subtype := fun y => by
    change y ∈ closure (Set.range (Subtype.val : SL2CKFinite U₂ hU₂ → H₂))
    rw [Subtype.range_coe]; show y ∈ (SL2CKFinite U₂ hU₂).topologicalClosure
    rw [SL2CKFinite, sl2cKFinite_dense U₂ hU₂]; trivial
  let V : H₁ ≃ₗᵢ[ℂ] H₂ :=
    e.toEquiv.toLinearEquiv.extendOfIsometry (SL2CKFinite U₁ hU₁).subtype (SL2CKFinite U₂ hU₂).subtype
      hd₁ hd₂ (fun v => e.toEquiv.norm_map v)
  have hV_coe (v : SL2CKFinite U₁ hU₁) : V v.1 = (e.toEquiv v).1 :=
    e.toEquiv.toLinearEquiv.extendOfIsometry_eq (SL2CKFinite U₁ hU₁).subtype (SL2CKFinite U₂ hU₂).subtype
      hd₁ hd₂ (fun w => e.toEquiv.norm_map w) v
  obtain ⟨⟨c₁, _⟩, ⟨hC₁, _⟩, _⟩ := M₁.casimirs_are_scalars (sl2cIrredToGKModule_isIrreducible U₁ hU₁ hirr₁)
  have hV_rot3 (t : ℝ) (x : H₁) : V (U₁ (su2Rot3 t).1 x) = U₂ (su2Rot3 t).1 (V x) :=
    sl2c_unitary_intertwine_oneParam U₁ hU₁ U₂ hU₂ V e.toEquiv hV_coe (fun s => (su2Rot3 s).1) su2Rot3_zero
      ((-I : ℂ) • M₁.J3) ((-I : ℂ) • M₂.J3)
      (fun v => by simp only [LinearMap.smul_apply, map_smul]; dsimp only [M₁, M₂]; rw [e.map_J3])
      (sl2cIrredToGKModule_hasDerivAt_rot3 U₁ hU₁ hirr₁) (sl2cIrredToGKModule_hasDerivAt_rot3 U₂ hU₂ hirr₂)
      (fun v => (sl2c_rot_iter_bounds M₁ v).1) t x
  have hV_rot2 (t : ℝ) (x : H₁) : V (U₁ (su2Rot2 t).1 x) = U₂ (su2Rot2 t).1 (V x) :=
    sl2c_unitary_intertwine_oneParam U₁ hU₁ U₂ hU₂ V e.toEquiv hV_coe (fun s => (su2Rot2 s).1) su2Rot2_zero
      ((-(1 / 2 : ℂ)) • (M₁.Jp - M₁.Jm)) ((-(1 / 2 : ℂ)) • (M₂.Jp - M₂.Jm))
      (fun v => by simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub]; dsimp only [M₁, M₂]; rw [e.map_Jp, e.map_Jm])
      (sl2cIrredToGKModule_hasDerivAt_rot2 U₁ hU₁ hirr₁) (sl2cIrredToGKModule_hasDerivAt_rot2 U₂ hU₂ hirr₂)
      (fun v => (sl2c_rot_iter_bounds M₁ v).2) t x
  have hV_boost3 (t : ℝ) (x : H₁) : V (U₁ (sl2cBoost3 t) x) = U₂ (sl2cBoost3 t) (V x) :=
    sl2c_unitary_intertwine_oneParam U₁ hU₁ U₂ hU₂ V e.toEquiv hV_coe sl2cBoost3 sl2cBoost3_zero
      ((-I : ℂ) • M₁.K3) ((-I : ℂ) • M₂.K3)
      (fun v => by simp only [LinearMap.smul_apply, map_smul]; dsimp only [M₁, M₂]; rw [e.map_K3])
      (sl2cIrredToGKModule_hasDerivAt_boost3 U₁ hU₁ hirr₁) (sl2cIrredToGKModule_hasDerivAt_boost3 U₂ hU₂ hirr₂)
      (fun v => sl2c_boost3_iter_bound M₁ ⊤ c₁ (fun _ _ => trivial) (fun w _ => hC₁ w) (v := v) trivial) t x
  have hV_su2 (k : SU2) (x : H₁) : V (U₁ k.1 x) = U₂ k.1 (V x) := by
    obtain ⟨α, β, γ, hk⟩ := su2_exists_ZYZ k
    rw [hk]; simp only [map_mul, LinearIsometry.coe_mul, Function.comp_apply]
    rw [hV_rot3 α, hV_rot2 β, hV_rot3 γ]
  refine ⟨V, fun g x => ?_⟩
  obtain ⟨k₁, k₂, t, rfl⟩ := sl2c_exists_KAK g
  have hdb : sl2cDiagBoost t = sl2cBoost3 (2 * t) := by rw [sl2cBoost3, mul_div_cancel_left₀ _ two_ne_zero]
  rw [hdb]; simp only [map_mul, LinearIsometry.coe_mul, Function.comp_apply]
  rw [hV_su2 k₁, hV_boost3 (2 * t), hV_su2 k₂]

/-- **Global Unitary Equivalence by Gel'fand–Naimark Family (`SL(2, ℂ)`):**
Any two strongly continuous topologically irreducible unitary Hilbert-space representations of
`SL(2, ℂ)` classified by the same `F : SL2CUnitaryFamily` are globally unitarily equivalent. -/
theorem sl2c_global_unitary_equiv_of_same_family
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U₁ : SL2C →* (H₁ →ₗᵢ[ℂ] H₁)) (hU₁ : ∀ v : H₁, Continuous fun g : SL2C => U₁ g v)
    (hirr₁ : IsUnitaryIrreducible U₁)
    (U₂ : SL2C →* (H₂ →ₗᵢ[ℂ] H₂)) (hU₂ : ∀ v : H₂, Continuous fun g : SL2C => U₂ g v)
    (hirr₂ : IsUnitaryIrreducible U₂)
    {F : SL2CUnitaryFamily}
    (e₁ : SL2CGKUnitaryEquiv (sl2cIrredToGKModule U₁ hU₁ hirr₁) (sl2cGKModel F))
    (e₂ : SL2CGKUnitaryEquiv (sl2cIrredToGKModule U₂ hU₂ hirr₂) (sl2cGKModel F)) :
    ∃ V : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (g : SL2C) (x : H₁), V (U₁ g x) = U₂ g (V x) :=
  sl2c_global_unitary_equiv_of_gk_equiv U₁ hU₁ hirr₁ U₂ hU₂ hirr₂ (e₁.trans e₂.symm)

/-- **Converse of Global Unitary Rigidity (`SL(2, ℂ)`):**
Any global unitary intertwiner between two strongly continuous topologically irreducible unitary
representations of `SL(2, ℂ)` restricts to a `(𝔰𝔩(2, ℂ), SU(2))`-module unitary equivalence, hence
both representations belong to the exact same `SL2CUnitaryFamily`. -/
theorem sl2c_same_family_of_unitary_equiv
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U₁ : SL2C →* (H₁ →ₗᵢ[ℂ] H₁)) (hU₁ : ∀ v : H₁, Continuous fun g : SL2C => U₁ g v)
    (hirr₁ : IsUnitaryIrreducible U₁)
    (U₂ : SL2C →* (H₂ →ₗᵢ[ℂ] H₂)) (hU₂ : ∀ v : H₂, Continuous fun g : SL2C => U₂ g v)
    (hirr₂ : IsUnitaryIrreducible U₂)
    {F₁ F₂ : SL2CUnitaryFamily}
    (e₁ : SL2CGKUnitaryEquiv (sl2cIrredToGKModule U₁ hU₁ hirr₁) (sl2cGKModel F₁))
    (e₂ : SL2CGKUnitaryEquiv (sl2cIrredToGKModule U₂ hU₂ hirr₂) (sl2cGKModel F₂))
    (V : H₁ ≃ₗᵢ[ℂ] H₂) (hV : ∀ (g : SL2C) (x : H₁), V (U₁ g x) = U₂ g (V x)) :
    F₁ = F₂ := by
  have hV_mat (j : ℕ) (r s : Fin (j + 1)) (x : H₁) :
      V (su2MatUnit U₁ hU₁ j r s x) = su2MatUnit U₂ hU₂ j r s (V x) := by
    have hint : Integrable (fun k : SU2 => star (su2MatCoeff j r s k) • U₁ k.1 x) su2Haar :=
      ((continuous_star.comp (continuous_su2MatCoeff j r s)).smul
        ((hU₁ x).comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change V (((j + 1 : ℕ) : ℂ) • ∫ k : SU2, star (su2MatCoeff j r s k) • U₁ k.1 x ∂su2Haar) =
      ((j + 1 : ℕ) : ℂ) • ∫ k : SU2, star (su2MatCoeff j r s k) • U₂ k.1 (V x) ∂su2Haar
    rw [map_smul]; congr 1
    have hcomm := (V.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).integral_comp_comm hint
    change (V.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
      (∫ k : SU2, star (su2MatCoeff j r s k) • U₁ k.1 x ∂su2Haar) = _
    rw [← hcomm]; refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change V (star (su2MatCoeff j r s k) • U₁ k.1 x) = _
    rw [map_smul, hV k.1 x]
  have hV_iso (j : ℕ) {x : H₁} (hx : x ∈ sl2cIsotypicSubspace U₁ hU₁ j) :
      V x ∈ sl2cIsotypicSubspace U₂ hU₂ j := by
    rw [mem_sl2cIsotypicSubspace, ← sum_su2MatUnit_diag_eq_isotypic U₁ hU₁] at hx
    rw [mem_sl2cIsotypicSubspace, ← sum_su2MatUnit_diag_eq_isotypic U₂ hU₂]
    conv_rhs => rw [← hx]
    rw [map_sum]; exact Finset.sum_congr rfl fun r _ => (hV_mat j r r x).symm
  have hV_inv_iso (j : ℕ) {y : H₂} (hy : y ∈ sl2cIsotypicSubspace U₂ hU₂ j) :
      V.symm y ∈ sl2cIsotypicSubspace U₁ hU₁ j := by
    rw [mem_sl2cIsotypicSubspace, ← sum_su2MatUnit_diag_eq_isotypic U₂ hU₂] at hy
    rw [mem_sl2cIsotypicSubspace, ← sum_su2MatUnit_diag_eq_isotypic U₁ hU₁]
    apply V.injective; rw [map_sum, LinearIsometryEquiv.apply_symm_apply]
    conv_rhs => rw [← hy]
    exact Finset.sum_congr rfl fun r _ => by rw [hV_mat j r r, LinearIsometryEquiv.apply_symm_apply]
  have hV_kfin {x : H₁} (hx : x ∈ SL2CKFinite U₁ hU₁) : V x ∈ SL2CKFinite U₂ hU₂ :=
    Submodule.span_induction (by rintro _ ⟨_, ⟨j, rfl⟩, h⟩; exact Submodule.subset_span ⟨_, ⟨j, rfl⟩, hV_iso j h⟩)
      (by rw [map_zero]; exact Submodule.zero_mem _) (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
  have hV_inv_kfin {y : H₂} (hy : y ∈ SL2CKFinite U₂ hU₂) : V.symm y ∈ SL2CKFinite U₁ hU₁ :=
    Submodule.span_induction (by rintro _ ⟨_, ⟨j, rfl⟩, h⟩; exact Submodule.subset_span ⟨_, ⟨j, rfl⟩, hV_inv_iso j h⟩)
      (by rw [map_zero]; exact Submodule.zero_mem _) (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hy
  let eK : SL2CKFinite U₁ hU₁ ≃ₗᵢ[ℂ] SL2CKFinite U₂ hU₂ :=
    { toFun := fun v => ⟨V v.1, hV_kfin v.2⟩, invFun := fun w => ⟨V.symm w.1, hV_inv_kfin w.2⟩
      left_inv := fun v => Subtype.ext (V.symm_apply_apply v.1), right_inv := fun w => Subtype.ext (V.apply_symm_apply w.1)
      map_add' := fun u v => Subtype.ext (V.map_add u.1 v.1), map_smul' := fun c v => Subtype.ext (V.map_smul c v.1)
      norm_map' := fun v => V.norm_map v.1 }
  have hV_deriv (γ : ℝ → SL2C) (hγ0 : γ 0 = 1) (hγa : ∀ s t, γ (s + t) = γ s * γ t)
      (hγc : ContDiff ℝ ∞ fun t => matOfSL2C (γ t)) {X : Mat2}
      (hγd : HasDerivAt (fun t => matOfSL2C (γ t)) X 0) (v : SL2CKFinite U₁ hU₁) :
      V (oneParamDeriv U₁ γ v.1) = oneParamDeriv U₂ γ (V v.1) := by
    have hd1 := sl2cGardingSmooth_hasDerivAt_zero U₁ hU₁ hγ0 hγa hγc hγd (sl2cKFinite_le_gardingSmooth U₁ hU₁ hirr₁ v.2)
    have hd2 := ((V.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt 0 hd1
    have hfun : (fun t => V (U₁ (γ t) v.1)) = (fun t => U₂ (γ t) (V v.1)) := funext fun t => hV (γ t) v.1
    change V (oneParamDeriv U₁ γ v.1) = deriv (fun t => U₂ (γ t) (V v.1)) 0
    rw [← hfun]; exact hd2.deriv.symm
  let eGK : SL2CGKUnitaryEquiv (sl2cIrredToGKModule U₁ hU₁ hirr₁) (sl2cIrredToGKModule U₂ hU₂ hirr₂) :=
    { toEquiv := eK
      map_J3 := fun v => Subtype.ext <| by
        change V (I • oneParamDeriv U₁ (fun t => (su2Rot3 t).1) v.1) = I • oneParamDeriv U₂ (fun t => (su2Rot3 t).1) (V v.1)
        rw [map_smul, hV_deriv _ su2Rot3_zero su2Rot3_add su2Rot3_contDiff su2Rot3_hasDerivAt v]
      map_Jp := fun v => Subtype.ext <| by
        change V (I • oneParamDeriv U₁ (fun t => (su2Rot1 t).1) v.1 + I • (I • oneParamDeriv U₁ (fun t => (su2Rot2 t).1) v.1)) =
          I • oneParamDeriv U₂ (fun t => (su2Rot1 t).1) (V v.1) + I • (I • oneParamDeriv U₂ (fun t => (su2Rot2 t).1) (V v.1))
        rw [map_add, map_smul, map_smul, map_smul,
          hV_deriv _ su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt v,
          hV_deriv _ su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt v]
      map_Jm := fun v => Subtype.ext <| by
        change V (I • oneParamDeriv U₁ (fun t => (su2Rot1 t).1) v.1 - I • (I • oneParamDeriv U₁ (fun t => (su2Rot2 t).1) v.1)) =
          I • oneParamDeriv U₂ (fun t => (su2Rot1 t).1) (V v.1) - I • (I • oneParamDeriv U₂ (fun t => (su2Rot2 t).1) (V v.1))
        rw [map_sub, map_smul, map_smul, map_smul,
          hV_deriv _ su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt v,
          hV_deriv _ su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt v]
      map_K3 := fun v => Subtype.ext <| by
        change V (I • oneParamDeriv U₁ sl2cBoost3 v.1) = I • oneParamDeriv U₂ sl2cBoost3 (V v.1)
        rw [map_smul, hV_deriv _ sl2cBoost3_zero sl2cBoost3_add sl2cBoost3_contDiff sl2cBoost3_hasDerivAt v]
      map_Kp := fun v => Subtype.ext <| by
        change V (I • oneParamDeriv U₁ sl2cBoost1 v.1 + I • (I • oneParamDeriv U₁ sl2cBoost2 v.1)) =
          I • oneParamDeriv U₂ sl2cBoost1 (V v.1) + I • (I • oneParamDeriv U₂ sl2cBoost2 (V v.1))
        rw [map_add, map_smul, map_smul, map_smul,
          hV_deriv _ sl2cBoost1_zero sl2cBoost1_add sl2cBoost1_contDiff sl2cBoost1_hasDerivAt v,
          hV_deriv _ sl2cBoost2_zero sl2cBoost2_add sl2cBoost2_contDiff sl2cBoost2_hasDerivAt v]
      map_Km := fun v => Subtype.ext <| by
        change V (I • oneParamDeriv U₁ sl2cBoost1 v.1 - I • (I • oneParamDeriv U₁ sl2cBoost2 v.1)) =
          I • oneParamDeriv U₂ sl2cBoost1 (V v.1) - I • (I • oneParamDeriv U₂ sl2cBoost2 (V v.1))
        rw [map_sub, map_smul, map_smul, map_smul,
          hV_deriv _ sl2cBoost1_zero sl2cBoost1_add sl2cBoost1_contDiff sl2cBoost1_hasDerivAt v,
          hV_deriv _ sl2cBoost2_zero sl2cBoost2_add sl2cBoost2_contDiff sl2cBoost2_hasDerivAt v] }
  obtain ⟨F, _, huniq⟩ := (sl2c_unconditional_gk_classification U₁ hU₁ hirr₁).2.2
  exact (huniq F₁ ⟨e₁⟩).trans (huniq F₂ ⟨eGK.trans e₂⟩).symm

/-- **Exact Unitary Equivalence Bijection Criterion (`SL(2, ℂ)`):**
Two strongly continuous topologically irreducible unitary Hilbert-space representations of
`SL(2, ℂ)` are globally unitarily equivalent if and only if they have the same `SL2CUnitaryFamily`. -/
theorem sl2c_unitary_equiv_iff_same_family
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U₁ : SL2C →* (H₁ →ₗᵢ[ℂ] H₁)) (hU₁ : ∀ v : H₁, Continuous fun g : SL2C => U₁ g v)
    (hirr₁ : IsUnitaryIrreducible U₁)
    (U₂ : SL2C →* (H₂ →ₗᵢ[ℂ] H₂)) (hU₂ : ∀ v : H₂, Continuous fun g : SL2C => U₂ g v)
    (hirr₂ : IsUnitaryIrreducible U₂)
    {F₁ F₂ : SL2CUnitaryFamily}
    (e₁ : SL2CGKUnitaryEquiv (sl2cIrredToGKModule U₁ hU₁ hirr₁) (sl2cGKModel F₁))
    (e₂ : SL2CGKUnitaryEquiv (sl2cIrredToGKModule U₂ hU₂ hirr₂) (sl2cGKModel F₂)) :
    (∃ V : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (g : SL2C) (x : H₁), V (U₁ g x) = U₂ g (V x)) ↔ F₁ = F₂ :=
  ⟨fun ⟨V, hV⟩ => sl2c_same_family_of_unitary_equiv U₁ hU₁ hirr₁ U₂ hU₂ hirr₂ e₁ e₂ V hV,
   fun h => by subst h; exact sl2c_global_unitary_equiv_of_same_family U₁ hU₁ hirr₁ U₂ hU₂ hirr₂ e₁ e₂⟩

end SL2CBridge

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
