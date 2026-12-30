/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CGKModelsIrred

/-!
# Canonical Orthonormal `SU(2)` `K`-Type Basis Construction for `(𝔰𝔩(2, ℂ), SU(2))`-Modules

Constructs the canonical orthonormal `SU(2)` basis `sl2cDescVec M F v₀ k r` inside any irreducible
admissible `SU(2)`-finite unitary `(𝔰𝔩(2, ℂ), SU(2))`-module `M` with family `F : SL2CUnitaryFamily`,
and defines the isometric linear map `sl2cEquivMap M F v₀ : SL2CModelCarrier F →ₗ[ℂ] V` intertwining
all `SU(2)` generators (`J₃`, `J₊`, `J₋`).
-/

namespace SymmetryPhysics.Spacetime.Wigner
open Complex SL2CUnitaryGKModule
open scoped InnerProductSpace Classical
noncomputable section

/-- Inverse and composition of `SL2CGKUnitaryEquiv`. -/
def SL2CGKUnitaryEquiv.symm {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    {M₁ : SL2CUnitaryGKModule V₁} {M₂ : SL2CUnitaryGKModule V₂}
    (e : SL2CGKUnitaryEquiv M₁ M₂) : SL2CGKUnitaryEquiv M₂ M₁ where
  toEquiv := e.toEquiv.symm
  map_J3 v := by apply e.toEquiv.injective; rw [e.toEquiv.apply_symm_apply, e.map_J3, e.toEquiv.apply_symm_apply]
  map_Jp v := by apply e.toEquiv.injective; rw [e.toEquiv.apply_symm_apply, e.map_Jp, e.toEquiv.apply_symm_apply]
  map_Jm v := by apply e.toEquiv.injective; rw [e.toEquiv.apply_symm_apply, e.map_Jm, e.toEquiv.apply_symm_apply]
  map_K3 v := by apply e.toEquiv.injective; rw [e.toEquiv.apply_symm_apply, e.map_K3, e.toEquiv.apply_symm_apply]
  map_Kp v := by apply e.toEquiv.injective; rw [e.toEquiv.apply_symm_apply, e.map_Kp, e.toEquiv.apply_symm_apply]
  map_Km v := by apply e.toEquiv.injective; rw [e.toEquiv.apply_symm_apply, e.map_Km, e.toEquiv.apply_symm_apply]

def SL2CGKUnitaryEquiv.trans {V₁ V₂ V₃ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    [NormedAddCommGroup V₃] [InnerProductSpace ℂ V₃]
    {M₁ : SL2CUnitaryGKModule V₁} {M₂ : SL2CUnitaryGKModule V₂} {M₃ : SL2CUnitaryGKModule V₃}
    (e₁ : SL2CGKUnitaryEquiv M₁ M₂) (e₂ : SL2CGKUnitaryEquiv M₂ M₃) : SL2CGKUnitaryEquiv M₁ M₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_J3 v := by simp [e₁.map_J3, e₂.map_J3]
  map_Jp v := by simp [e₁.map_Jp, e₂.map_Jp]
  map_Jm v := by simp [e₁.map_Jm, e₂.map_Jm]
  map_K3 v := by simp [e₁.map_K3, e₂.map_K3]
  map_Kp v := by simp [e₁.map_Kp, e₂.map_Kp]
  map_Km v := by simp [e₁.map_Km, e₂.map_Km]

def su2Cas {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) : V →ₗ[ℂ] V :=
  M.J3.comp M.J3 + (1 / 2 : ℂ) • (M.Jp.comp M.Jm + M.Jm.comp M.Jp)

lemma su2Cas_herm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) (u v : V) : ⟪su2Cas M u, v⟫_ℂ = ⟪u, su2Cas M v⟫_ℂ := by
  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num, Complex.conj_ofReal]
  simp only [su2Cas, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hhalf]
  rw [M.J3_herm, M.J3_herm, M.Jp_adj, M.Jm_adj, M.Jm_adj, M.Jp_adj]

lemma su2Cas_comm_Jm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) (v : V) : su2Cas M (M.Jm v) = M.Jm (su2Cas M v) := by
  have h4 := M.comm_Jp_Jm (M.Jm v)
  have h5 := congr_arg M.Jm (M.comm_Jp_Jm v); simp only [map_sub, map_smul] at h5
  simp only [su2Cas, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add, map_smul]
  have hJ3Jm (x : V) : M.J3 (M.Jm x) = M.Jm (M.J3 x) - M.Jm x := by
    calc M.J3 (M.Jm x) = (M.J3 (M.Jm x) - M.Jm (M.J3 x)) + M.Jm (M.J3 x) := by abel
      _ = -M.Jm x + M.Jm (M.J3 x) := by rw [M.comm_J3_Jm]
      _ = M.Jm (M.J3 x) - M.Jm x := by abel
  have hJ3sq : M.J3 (M.J3 (M.Jm v)) - M.Jm (M.J3 (M.J3 v)) = (-2 : ℂ) • M.Jm (M.J3 v) + M.Jm v := by
    rw [hJ3Jm v, map_sub, hJ3Jm (M.J3 v), hJ3Jm v]; module
  have hJpJm : M.Jp (M.Jm (M.Jm v)) + M.Jm (M.Jp (M.Jm v)) -
      (M.Jm (M.Jp (M.Jm v)) + M.Jm (M.Jm (M.Jp v))) =
      (2 : ℂ) • M.J3 (M.Jm v) + (2 : ℂ) • M.Jm (M.J3 v) := by
    calc _ = (M.Jp (M.Jm (M.Jm v)) - M.Jm (M.Jp (M.Jm v))) + (M.Jm (M.Jp (M.Jm v)) - M.Jm (M.Jm (M.Jp v))) := by abel
      _ = _ := by rw [h4, h5]
  apply sub_eq_zero.mp
  calc (M.J3 (M.J3 (M.Jm v)) + (1 / 2 : ℂ) • (M.Jp (M.Jm (M.Jm v)) + M.Jm (M.Jp (M.Jm v)))) -
        (M.Jm (M.J3 (M.J3 v)) + (1 / 2 : ℂ) • (M.Jm (M.Jp (M.Jm v)) + M.Jm (M.Jm (M.Jp v))))
      = (M.J3 (M.J3 (M.Jm v)) - M.Jm (M.J3 (M.J3 v))) +
        (1 / 2 : ℂ) • ((M.Jp (M.Jm (M.Jm v)) + M.Jm (M.Jp (M.Jm v))) -
          (M.Jm (M.Jp (M.Jm v)) + M.Jm (M.Jm (M.Jp v)))) := by module
    _ = ((-2 : ℂ) • M.Jm (M.J3 v) + M.Jm v) +
        (1 / 2 : ℂ) • ((2 : ℂ) • (M.Jm (M.J3 v) - M.Jm v) + (2 : ℂ) • M.Jm (M.J3 v)) := by rw [hJ3sq, hJpJm, hJ3Jm v]
    _ = 0 := by module

lemma su2Cas_on_hw {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) {n : ℕ} {v : V} (hv : v ∈ M.highestWeightSpace n) :
    su2Cas M v = ((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) : ℝ) : ℂ) • v := by
  have h3 := (M.mem_highestWeightSpace.mp hv).1; have hp := (M.mem_highestWeightSpace.mp hv).2
  have hpm : M.Jp (M.Jm v) = (2 : ℂ) • M.J3 v := by
    calc M.Jp (M.Jm v) = (M.Jp (M.Jm v) - M.Jm (M.Jp v)) + M.Jm (M.Jp v) := by abel
      _ = (2 : ℂ) • M.J3 v + M.Jm 0 := by rw [M.comm_Jp_Jm, hp]
      _ = (2 : ℂ) • M.J3 v := by simp
  simp only [su2Cas, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    h3, map_smul, hp, map_zero, add_zero, hpm, smul_smul]
  rw [← add_smul]; congr 1; push_cast; ring

def kpAmp (F : SL2CUnitaryFamily) (m : ℕ) : ℝ :=
  gnC F (m + 2) * (Real.sqrt ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 4)) / 2)

lemma kpAmp_sq (F : SL2CUnitaryFamily) {m : ℕ} (hm : F.hasKType m) (hnt : F ≠ .trivial) :
    kpAmp F m ^ 2 = (2 / (((m : ℝ) / 2 + 1) * (2 * ((m : ℝ) / 2) + 3))) *
      naimarkPoly F.casimir1Val F.casimir2Val ((m : ℝ) / 2 + 1) ∧ 0 < kpAmp F m := by
  have hm2 : F.hasKType (m + 2) := by
    cases F with
    | trivial => exact absurd rfl hnt
    | principal _ _ _ => rcases hm with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
    | complementary _ _ _ => rcases hm with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have hC2 := gnC_sq_eq F hm2 (Nat.lt_of_le_of_lt (F.minSpinTwo_le_of_hasKType hm) (by omega))
  refine ⟨?_, mul_pos hC2.2 (div_pos (Real.sqrt_pos.mpr (by positivity)) two_pos)⟩
  dsimp only [kpAmp]
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), hC2.1,
    show ((m + 2 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 by push_cast; ring,
    show ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 by push_cast; ring,
    show ((m + 2 : ℕ) : ℝ) + 1 = (m : ℝ) + 3 by push_cast; ring,
    show 2 * ((m : ℝ) / 2) + 3 = (m : ℝ) + 3 by ring]
  have h1 : (m : ℝ) / 2 + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (m : ℝ) + 3 ≠ 0 := by positivity
  field_simp [h1, h2, h3]; ring

def sl2cHWVec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) (F : SL2CUnitaryFamily) (v₀ : V) : ℕ → V
  | 0 => v₀
  | k + 1 => if F = .trivial then 0 else
      ((kpAmp F (F.minSpinTwo + 2 * k) : ℝ) : ℂ)⁻¹ • M.Kp (sl2cHWVec M F v₀ k)

def sl2cDescVec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) (F : SL2CUnitaryFamily) (v₀ : V) (k : ℕ) : ℕ → V
  | 0 => sl2cHWVec M F v₀ k
  | r + 1 => if r < F.minSpinTwo + 2 * k then
      ((su2JmAmp (F.minSpinTwo + 2 * k) (((F.minSpinTwo + 2 * k : ℕ) : ℤ) - 2 * (r : ℤ)) : ℝ) : ℂ)⁻¹ •
        M.Jm (sl2cDescVec M F v₀ k r) else 0

lemma sl2cHWVec_props {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) {F : SL2CUnitaryFamily}
    (hC₁ : ∀ v : V, M.casimir1 v = (F.casimir1Val : ℂ) • v)
    (hC₂ : ∀ v : V, M.casimir2 v = (F.casimir2Val : ℂ) • v)
    {v₀ : V} (hv₀_mem : v₀ ∈ M.highestWeightSpace F.minSpinTwo) (hv₀_norm : ‖v₀‖ = 1) :
    ∀ k : ℕ, F.hasKType (F.minSpinTwo + 2 * k) →
      sl2cHWVec M F v₀ k ∈ M.highestWeightSpace (F.minSpinTwo + 2 * k) ∧
      ‖sl2cHWVec M F v₀ k‖ = 1 ∧
      M.Kp (sl2cHWVec M F v₀ k) = ((kpAmp F (F.minSpinTwo + 2 * k) : ℝ) : ℂ) • sl2cHWVec M F v₀ (k + 1) := by
  intro k; induction k with
  | zero =>
    intro _; refine ⟨by simpa [sl2cHWVec] using hv₀_mem, hv₀_norm, ?_⟩
    by_cases htriv : F = .trivial
    · subst htriv
      have hKp0 : M.Kp v₀ = 0 := by
        have h1 := M.norm_sq_Kp_highestWeight hC₁ hC₂ hv₀_mem
        dsimp only [naimarkPoly, SL2CUnitaryFamily.casimir1Val, SL2CUnitaryFamily.casimir2Val] at h1
        simp [SL2CUnitaryFamily.minSpinTwo] at h1; exact h1
      have hC0 : gnC .trivial (SL2CUnitaryFamily.trivial.minSpinTwo + 2 * 0 + 2) = 0 := by unfold gnC; rw [if_pos (Or.inr rfl)]
      simp [sl2cHWVec, kpAmp, hC0, hKp0]
    · have hne : ((kpAmp F F.minSpinTwo : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kpAmp_sq F F.hasKType_minSpinTwo htriv).2.ne'
      simp only [sl2cHWVec, htriv, ↓reduceIte, mul_zero, add_zero, smul_smul, mul_inv_cancel₀ hne, one_smul]
  | succ k ih =>
    intro hk1
    have hnt : F ≠ .trivial := fun h => by subst h; simp [SL2CUnitaryFamily.hasKType, SL2CUnitaryFamily.minSpinTwo] at hk1
    have hk : F.hasKType (F.minSpinTwo + 2 * k) := by
      cases F with
      | trivial => exact absurd rfl hnt
      | principal _ _ _ => exact ⟨k, rfl⟩
      | complementary _ _ _ => exact ⟨k, by simp [SL2CUnitaryFamily.minSpinTwo]⟩
    rcases ih hk with ⟨hmem_k, hnorm_k, _⟩
    have hamp := kpAmp_sq F hk hnt
    have hKp_mem : M.Kp (sl2cHWVec M F v₀ k) ∈ M.highestWeightSpace (F.minSpinTwo + 2 * k + 2) := by
      rw [M.mem_highestWeightSpace]; rcases M.mem_highestWeightSpace.mp hmem_k with ⟨h3, hp⟩
      refine ⟨?_, ?_⟩
      · calc M.J3 (M.Kp (sl2cHWVec M F v₀ k))
            = (M.J3 (M.Kp (sl2cHWVec M F v₀ k)) - M.Kp (M.J3 (sl2cHWVec M F v₀ k))) + M.Kp (M.J3 (sl2cHWVec M F v₀ k)) := by abel
          _ = M.Kp (sl2cHWVec M F v₀ k) + M.Kp (((((F.minSpinTwo + 2 * k : ℕ) : ℝ) / 2 : ℝ) : ℂ) • sl2cHWVec M F v₀ k) := by rw [M.comm_J3_Kp, h3]
          _ = (((((F.minSpinTwo + 2 * k + 2 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) • M.Kp (sl2cHWVec M F v₀ k) := by
              rw [map_smul]; nth_rw 1 [← one_smul ℂ (M.Kp (sl2cHWVec M F v₀ k))]; rw [← add_smul]; congr 1; push_cast; ring
      · calc M.Jp (M.Kp (sl2cHWVec M F v₀ k))
            = (M.Jp (M.Kp (sl2cHWVec M F v₀ k)) - M.Kp (M.Jp (sl2cHWVec M F v₀ k))) + M.Kp (M.Jp (sl2cHWVec M F v₀ k)) := by abel
          _ = 0 := by rw [M.comm_Jp_Kp, hp, map_zero, add_zero]
    have hmem1 : sl2cHWVec M F v₀ (k + 1) ∈ M.highestWeightSpace (F.minSpinTwo + 2 * (k + 1)) := by
      simp only [sl2cHWVec, hnt, ↓reduceIte]
      rw [show F.minSpinTwo + 2 * (k + 1) = F.minSpinTwo + 2 * k + 2 by omega]
      exact (M.highestWeightSpace _).smul_mem _ hKp_mem
    have hnorm1 : ‖sl2cHWVec M F v₀ (k + 1)‖ = 1 := by
      simp only [sl2cHWVec, hnt, ↓reduceIte, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hamp.2.le]
      have hnsq := M.norm_sq_Kp_highestWeight hC₁ hC₂ hmem_k
      dsimp only at hnsq; rw [hnorm_k, one_pow, mul_one, ← hamp.1] at hnsq
      rw [(sq_eq_sq₀ (norm_nonneg _) hamp.2.le).mp hnsq, inv_mul_cancel₀ hamp.2.ne']
    refine ⟨hmem1, hnorm1, ?_⟩
    have hne1 : ((kpAmp F (F.minSpinTwo + 2 * (k + 1)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (kpAmp_sq F hk1 hnt).2.ne'
    simp only [sl2cHWVec, hnt, ↓reduceIte, smul_smul, mul_inv_cancel₀ hne1, one_smul]

lemma sl2cDescVec_props {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) {F : SL2CUnitaryFamily}
    (hC₁ : ∀ v : V, M.casimir1 v = (F.casimir1Val : ℂ) • v)
    (hC₂ : ∀ v : V, M.casimir2 v = (F.casimir2Val : ℂ) • v)
    {v₀ : V} (hv₀_mem : v₀ ∈ M.highestWeightSpace F.minSpinTwo) (hv₀_norm : ‖v₀‖ = 1)
    (k : ℕ) (hk : F.hasKType (F.minSpinTwo + 2 * k)) : ∀ r ≤ F.minSpinTwo + 2 * k,
    let m := F.minSpinTwo + 2 * k; let d : ℤ := (m : ℤ) - 2 * (r : ℤ)
    M.J3 (sl2cDescVec M F v₀ k r) = (((d : ℝ) / 2 : ℝ) : ℂ) • sl2cDescVec M F v₀ k r ∧
    M.Jp (sl2cDescVec M F v₀ k r) = (if r = 0 then 0 else ((su2JpAmp m d : ℝ) : ℂ) • sl2cDescVec M F v₀ k (r - 1)) ∧
    ‖sl2cDescVec M F v₀ k r‖ = 1 ∧
    M.Jm (sl2cDescVec M F v₀ k r) = (if r < m then ((su2JmAmp m d : ℝ) : ℂ) • sl2cDescVec M F v₀ k (r + 1) else 0) ∧
    su2Cas M (sl2cDescVec M F v₀ k r) = ((((m : ℝ) / 2) * ((m : ℝ) / 2 + 1) : ℝ) : ℂ) • sl2cDescVec M F v₀ k r := by
  set m := F.minSpinTwo + 2 * k with hm_def
  have hamp_pos (r : ℕ) (hr : r < m) : 0 < su2JmAmp m ((m : ℤ) - 2 * (r : ℤ)) := by
    unfold su2JmAmp; apply div_pos (Real.sqrt_pos.mpr (mul_pos _ _)) two_pos
    · push_cast; linarith [show (r : ℝ) + 1 ≤ (m : ℝ) by exact_mod_cast hr]
    · push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hJpJm_step (r : ℕ) (hr : r ≤ m)
      (h3r : M.J3 (sl2cDescVec M F v₀ k r) = (((((m : ℤ) - 2 * (r : ℤ) : ℤ) : ℝ) / 2 : ℝ) : ℂ) • sl2cDescVec M F v₀ k r)
      (hpr : M.Jp (sl2cDescVec M F v₀ k r) = if r = 0 then 0 else ((su2JpAmp m ((m : ℤ) - 2 * (r : ℤ)) : ℝ) : ℂ) • sl2cDescVec M F v₀ k (r - 1)) :
      M.Jp (M.Jm (sl2cDescVec M F v₀ k r)) = ((su2JmAmp m ((m : ℤ) - 2 * (r : ℤ)) ^ 2 : ℝ) : ℂ) • sl2cDescVec M F v₀ k r := by
    rw [eq_add_of_sub_eq' (M.comm_Jp_Jm _), h3r, hpr]
    by_cases hr0 : r = 0
    · subst hr0; simp only [↓reduceIte, map_zero, zero_add, smul_smul]
      congr 1; unfold su2JmAmp; rw [div_pow, Real.sq_sqrt (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m])]; push_cast; ring
    · rw [if_neg hr0, map_smul]
      have hr_lt : r - 1 < m := by omega
      have hne_p : ((su2JmAmp m ((m : ℤ) - 2 * ((r - 1 : ℕ) : ℤ)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hamp_pos (r - 1) hr_lt).ne'
      have hprev_jm : M.Jm (sl2cDescVec M F v₀ k (r - 1)) = ((su2JmAmp m ((m : ℤ) - 2 * ((r - 1 : ℕ) : ℤ)) : ℝ) : ℂ) • sl2cDescVec M F v₀ k r := by
        have hd_p : sl2cDescVec M F v₀ k r = ((su2JmAmp m ((m : ℤ) - 2 * ((r - 1 : ℕ) : ℤ)) : ℝ) : ℂ)⁻¹ • M.Jm (sl2cDescVec M F v₀ k (r - 1)) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega]; dsimp only [sl2cDescVec]
          rw [← hm_def, if_pos hr_lt]
        rw [hd_p, smul_smul, mul_inv_cancel₀ hne_p, one_smul]
      rw [hprev_jm, smul_smul, smul_smul, ← add_smul]; congr 1
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hr0)]; norm_num
      have hsame : su2JmAmp m ((m : ℤ) - 2 * ((r - 1 : ℕ) : ℤ)) = su2JpAmp m ((m : ℤ) - 2 * (r : ℤ)) := by
        unfold su2JmAmp su2JpAmp; congr 2; push_cast; rw [hcast]; ring
      rw [hsame, ← Complex.ofReal_mul, ← sq, show (2 : ℂ) * (((((m : ℤ) - 2 * (r : ℤ) : ℤ) : ℝ) / 2 : ℝ) : ℂ) =
        (((m : ℝ) - 2 * (r : ℝ) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_add]
      congr 1; unfold su2JpAmp su2JmAmp
      rw [div_pow, div_pow, Real.sq_sqrt (by push_cast; nlinarith [show (r : ℝ) ≤ (m : ℝ) by exact_mod_cast hr, Nat.cast_nonneg (α := ℝ) r]),
        Real.sq_sqrt (by push_cast; nlinarith [show (r : ℝ) ≤ (m : ℝ) by exact_mod_cast hr, Nat.cast_nonneg (α := ℝ) r])]
      push_cast; ring
  have hJm_step (r : ℕ) (hr : r ≤ m)
      (hJpJm : M.Jp (M.Jm (sl2cDescVec M F v₀ k r)) = ((su2JmAmp m ((m : ℤ) - 2 * (r : ℤ)) ^ 2 : ℝ) : ℂ) • sl2cDescVec M F v₀ k r) :
      M.Jm (sl2cDescVec M F v₀ k r) = (if r < m then ((su2JmAmp m ((m : ℤ) - 2 * (r : ℤ)) : ℝ) : ℂ) • sl2cDescVec M F v₀ k (r + 1) else 0) := by
    by_cases hrm : r < m
    · have hne : ((su2JmAmp m ((m : ℤ) - 2 * (r : ℤ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hamp_pos r hrm).ne'
      rw [if_pos hrm]
      have hsucc : sl2cDescVec M F v₀ k (r + 1) = ((su2JmAmp m ((m : ℤ) - 2 * (r : ℤ)) : ℝ) : ℂ)⁻¹ • M.Jm (sl2cDescVec M F v₀ k r) := by
        conv_lhs => dsimp only [sl2cDescVec]
        rw [← hm_def, if_pos hrm]
      rw [hsucc, smul_smul, mul_inv_cancel₀ hne, one_smul]
    · rw [if_neg hrm]
      have hrm_eq : r = m := by omega
      rw [hrm_eq] at hJpJm ⊢
      have h1 : ⟪M.Jm (sl2cDescVec M F v₀ k m), M.Jm (sl2cDescVec M F v₀ k m)⟫_ℂ =
          ⟪sl2cDescVec M F v₀ k m, M.Jp (M.Jm (sl2cDescVec M F v₀ k m))⟫_ℂ := M.Jm_adj _ _
      rw [hJpJm, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      have hamp0 : su2JmAmp m ((m : ℤ) - 2 * (m : ℤ)) = 0 := by unfold su2JmAmp; push_cast; ring_nf; simp
      rw [hamp0] at h1; simp at h1; exact h1
  intro r; induction r with
  | zero =>
    intro _; rcases sl2cHWVec_props M hC₁ hC₂ hv₀_mem hv₀_norm k hk with ⟨hmem, hnorm, _⟩
    have h3 : M.J3 (sl2cDescVec M F v₀ k 0) = (((((m : ℤ) - 2 * ((0 : ℕ) : ℤ) : ℤ) : ℝ) / 2 : ℝ) : ℂ) • sl2cDescVec M F v₀ k 0 := by
      simpa [sl2cDescVec, m] using (M.mem_highestWeightSpace.mp hmem).1
    have hp : M.Jp (sl2cDescVec M F v₀ k 0) = 0 := (M.mem_highestWeightSpace.mp hmem).2
    exact ⟨h3, by simpa using hp, hnorm, hJm_step 0 (Nat.zero_le m) (hJpJm_step 0 (Nat.zero_le m) h3 (by simpa using hp)),
      by simpa [sl2cDescVec, m] using su2Cas_on_hw M hmem⟩
  | succ r ih =>
    intro hr1; rcases ih (by omega) with ⟨h3r, hpr, hnr, _, hcasr⟩
    have hrm : r < m := by omega
    have hamp_p := hamp_pos r hrm
    have hne : ((su2JmAmp m ((m : ℤ) - 2 * (r : ℤ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hamp_p.ne'
    have hdef : sl2cDescVec M F v₀ k (r + 1) = ((su2JmAmp m ((m : ℤ) - 2 * (r : ℤ)) : ℝ) : ℂ)⁻¹ • M.Jm (sl2cDescVec M F v₀ k r) := by
      conv_lhs => dsimp only [sl2cDescVec]
      rw [← hm_def, if_pos hrm]
    have h3 : M.J3 (sl2cDescVec M F v₀ k (r + 1)) = (((((m : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) : ℤ) : ℝ) / 2 : ℝ) : ℂ) • sl2cDescVec M F v₀ k (r + 1) := by
      rw [hdef, map_smul, show M.J3 (M.Jm (sl2cDescVec M F v₀ k r)) = M.Jm (M.J3 (sl2cDescVec M F v₀ k r)) - M.Jm (sl2cDescVec M F v₀ k r) by
        calc M.J3 (M.Jm (sl2cDescVec M F v₀ k r)) = (M.J3 (M.Jm (sl2cDescVec M F v₀ k r)) - M.Jm (M.J3 (sl2cDescVec M F v₀ k r))) + M.Jm (M.J3 (sl2cDescVec M F v₀ k r)) := by abel
          _ = -M.Jm (sl2cDescVec M F v₀ k r) + M.Jm (M.J3 (sl2cDescVec M F v₀ k r)) := by rw [M.comm_J3_Jm]
          _ = _ := by abel, h3r, map_smul, smul_sub, smul_smul, smul_smul, ← sub_smul]
      congr 1; push_cast; ring
    have hJpJm_r := hJpJm_step r (by omega) h3r hpr
    have hp : M.Jp (sl2cDescVec M F v₀ k (r + 1)) = ((su2JpAmp m ((m : ℤ) - 2 * ((r + 1 : ℕ) : ℤ)) : ℝ) : ℂ) • sl2cDescVec M F v₀ k r := by
      rw [hdef, map_smul, hJpJm_r, smul_smul]
      have hamp_eq : su2JpAmp m ((m : ℤ) - 2 * ((r + 1 : ℕ) : ℤ)) = su2JmAmp m ((m : ℤ) - 2 * (r : ℤ)) := by
        unfold su2JpAmp su2JmAmp; congr 2; push_cast; ring
      rw [hamp_eq, Complex.ofReal_pow, sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hn : ‖sl2cDescVec M F v₀ k (r + 1)‖ = 1 := by
      rw [hdef, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hamp_p.le]
      have h1 : ⟪M.Jm (sl2cDescVec M F v₀ k r), M.Jm (sl2cDescVec M F v₀ k r)⟫_ℂ = ⟪sl2cDescVec M F v₀ k r, M.Jp (M.Jm (sl2cDescVec M F v₀ k r))⟫_ℂ := M.Jm_adj _ _
      rw [hJpJm_r, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnr] at h1
      have hsq : ‖M.Jm (sl2cDescVec M F v₀ k r)‖ ^ 2 = su2JmAmp m ((m : ℤ) - 2 * (r : ℤ)) ^ 2 :=
        Complex.ofReal_injective (by simpa using h1)
      rw [(sq_eq_sq₀ (norm_nonneg _) hamp_p.le).mp hsq, inv_mul_cancel₀ hamp_p.ne']
    have hcas : su2Cas M (sl2cDescVec M F v₀ k (r + 1)) = ((((m : ℝ) / 2) * ((m : ℝ) / 2 + 1) : ℝ) : ℂ) • sl2cDescVec M F v₀ k (r + 1) := by
      rw [hdef, map_smul, su2Cas_comm_Jm, hcasr, map_smul, smul_comm]
    exact ⟨h3, by simp [hp], hn, hJm_step (r + 1) hr1 (hJpJm_step (r + 1) hr1 h3 (by simp [hp])), hcas⟩

lemma sl2cIdx_decode (F : SL2CUnitaryFamily) {n : ℕ} {d : ℤ} (h : (n, d) ∈ sl2cModelIndices F) :
    F.minSpinTwo + 2 * ((n - F.minSpinTwo) / 2) = n ∧ ((n : ℤ) - d).toNat / 2 ≤ n ∧
    (n : ℤ) - 2 * ((((n : ℤ) - d).toNat / 2 : ℕ) : ℤ) = d := by
  have hk : F.minSpinTwo + 2 * ((n - F.minSpinTwo) / 2) = n := by
    cases F with
    | trivial => have := h.1; simp [SL2CUnitaryFamily.hasKType] at this; simp [SL2CUnitaryFamily.minSpinTwo, this]
    | principal _ _ _ => rcases h.1 with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo]; omega
    | complementary _ _ _ => rcases h.1 with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo]; omega
  rcases h.2 with ⟨r, hr, hdeq⟩; dsimp only at hr hdeq
  have hr_eq : ((n : ℤ) - d).toNat / 2 = r := by omega
  exact ⟨hk, hr_eq ▸ hr, by omega⟩

def sl2cEquivMap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) (F : SL2CUnitaryFamily) (v₀ : V) : SL2CModelCarrier F →ₗ[ℂ] V :=
  sl2cLiftLinear F fun p => if p ∈ sl2cModelIndices F then
    sl2cDescVec M F v₀ ((p.1 - F.minSpinTwo) / 2) (((p.1 : ℤ) - p.2).toNat / 2) else 0

lemma sl2cEquivMap_basis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) (F : SL2CUnitaryFamily) (v₀ : V) {p : ℕ × ℤ} (hp : p ∈ sl2cModelIndices F) :
    sl2cEquivMap M F v₀ (sl2cBasis F p hp) =
      sl2cDescVec M F v₀ ((p.1 - F.minSpinTwo) / 2) (((p.1 : ℤ) - p.2).toNat / 2) := by
  change sl2cLiftLinear F _ (sl2cBasis F p hp) = _; rw [sl2cLiftLinear_basis, if_pos hp]

lemma sl2cEquivMap_boz {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) (F : SL2CUnitaryFamily) (v₀ : V) (p : ℕ × ℤ) :
    sl2cEquivMap M F v₀ (sl2cBasisOrZero F p) =
      if p ∈ sl2cModelIndices F then sl2cDescVec M F v₀ ((p.1 - F.minSpinTwo) / 2) (((p.1 : ℤ) - p.2).toNat / 2) else 0 := by
  by_cases hp : p ∈ sl2cModelIndices F
  · rw [show sl2cBasisOrZero F p = sl2cBasis F p hp from dif_pos hp, if_pos hp, sl2cEquivMap_basis]
  · rw [show sl2cBasisOrZero F p = 0 from dif_neg hp, if_neg hp, map_zero]

lemma sl2cEquivMap_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) {F : SL2CUnitaryFamily}
    (hC₁ : ∀ v : V, M.casimir1 v = (F.casimir1Val : ℂ) • v)
    (hC₂ : ∀ v : V, M.casimir2 v = (F.casimir2Val : ℂ) • v)
    {v₀ : V} (hv₀_mem : v₀ ∈ M.highestWeightSpace F.minSpinTwo) (hv₀_norm : ‖v₀‖ = 1)
    (u v : SL2CModelCarrier F) :
    ⟪sl2cEquivMap M F v₀ u, sl2cEquivMap M F v₀ v⟫_ℂ = ⟪u, v⟫_ℂ := by
  let Φ := sl2cEquivMap M F v₀
  have hbasis {p q : ℕ × ℤ} (hp : p ∈ sl2cModelIndices F) (hq : q ∈ sl2cModelIndices F) :
      ⟪Φ (sl2cBasis F p hp), Φ (sl2cBasis F q hq)⟫_ℂ = ⟪sl2cBasis F p hp, sl2cBasis F q hq⟫_ℂ := by
    rw [sl2cEquivMap_basis M F v₀ hp, sl2cEquivMap_basis M F v₀ hq, sl2cBasis_inner F hp hq]
    rcases sl2cIdx_decode F hp with ⟨hp1, hp2, hp3⟩; rcases sl2cIdx_decode F hq with ⟨hq1, hq2, hq3⟩
    have hdp := sl2cDescVec_props M hC₁ hC₂ hv₀_mem hv₀_norm ((p.1 - F.minSpinTwo) / 2) (hp1.symm ▸ hp.1) (((p.1 : ℤ) - p.2).toNat / 2) (hp1.symm ▸ hp2)
    have hdq := sl2cDescVec_props M hC₁ hC₂ hv₀_mem hv₀_norm ((q.1 - F.minSpinTwo) / 2) (hq1.symm ▸ hq.1) (((q.1 : ℤ) - q.2).toNat / 2) (hq1.symm ▸ hq2)
    by_cases hpq : p = q
    · subst hpq; rw [if_pos rfl, inner_self_eq_norm_sq_to_K, hdp.2.2.1]; simp
    · rw [if_neg hpq]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1 h)
        have hJ := M.J3_herm (sl2cDescVec M F v₀ ((p.1 - F.minSpinTwo) / 2) (((p.1 : ℤ) - p.2).toNat / 2))
          (sl2cDescVec M F v₀ ((q.1 - F.minSpinTwo) / 2) (((q.1 : ℤ) - q.2).toNat / 2))
        rw [hdp.1, hdq.1, hp1, hp3, hq1, hq3, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hJ
        have hne : (((p.2 : ℝ) / 2 : ℝ) : ℂ) ≠ (((q.2 : ℝ) / 2 : ℝ) : ℂ) := fun h => h2 (by
          have := Complex.ofReal_injective h; exact_mod_cast (show (p.2 : ℝ) = (q.2 : ℝ) by linarith))
        exact (mul_eq_zero.mp (by rw [sub_mul]; exact sub_eq_zero.mpr hJ)).resolve_left (sub_ne_zero.mpr hne)
      · have hC := su2Cas_herm M (sl2cDescVec M F v₀ ((p.1 - F.minSpinTwo) / 2) (((p.1 : ℤ) - p.2).toNat / 2))
          (sl2cDescVec M F v₀ ((q.1 - F.minSpinTwo) / 2) (((q.1 : ℤ) - q.2).toNat / 2))
        rw [hdp.2.2.2.2, hdq.2.2.2.2, hp1, hq1, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hC
        have hne : ((((p.1 : ℝ) / 2) * ((p.1 : ℝ) / 2 + 1) : ℝ) : ℂ) ≠ ((((q.1 : ℝ) / 2) * ((q.1 : ℝ) / 2 + 1) : ℝ) : ℂ) := fun h => h1 (by
          have hr := Complex.ofReal_injective h
          have hfac : ((p.1 : ℝ) - (q.1 : ℝ)) * ((p.1 : ℝ) + (q.1 : ℝ) + 2) = 0 := by linarith
          exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by positivity)))
        exact (mul_eq_zero.mp (by rw [sub_mul]; exact sub_eq_zero.mpr hC)).resolve_left (sub_ne_zero.mpr hne)
  have h_right (p : ℕ × ℤ) (hp : p ∈ sl2cModelIndices F) (w : SL2CModelCarrier F) :
      ⟪Φ (sl2cBasis F p hp), Φ w⟫_ℂ = ⟪sl2cBasis F p hp, w⟫_ℂ := by
    let L₁ : SL2CModelCarrier F →ₗ[ℂ] ℂ :=
      { toFun := fun x => ⟪Φ (sl2cBasis F p hp), Φ x⟫_ℂ
        map_add' := fun a b => by rw [map_add, inner_add_right]
        map_smul' := fun c a => by rw [map_smul, inner_smul_right]; rfl }
    let L₂ : SL2CModelCarrier F →ₗ[ℂ] ℂ :=
      { toFun := fun x => ⟪sl2cBasis F p hp, x⟫_ℂ
        map_add' := fun a b => inner_add_right _ a b
        map_smul' := fun c a => inner_smul_right _ a c }
    exact LinearMap.congr_fun (sl2cModel_linear_eq F (L₁ := L₁) (L₂ := L₂) fun q hq => hbasis hp hq) w
  let R₁ : SL2CModelCarrier F →ₗ[ℂ] ℂ :=
    { toFun := fun x => starRingEnd ℂ ⟪Φ x, Φ v⟫_ℂ
      map_add' := fun a b => by rw [map_add, inner_add_left, map_add]
      map_smul' := fun c a => by rw [map_smul, inner_smul_left, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; simp }
  let R₂ : SL2CModelCarrier F →ₗ[ℂ] ℂ :=
    { toFun := fun x => starRingEnd ℂ ⟪x, v⟫_ℂ
      map_add' := fun a b => by rw [inner_add_left, map_add]
      map_smul' := fun c a => by rw [inner_smul_left, map_mul]; simp }
  exact (starRingEnd ℂ).injective (LinearMap.congr_fun (sl2cModel_linear_eq F (L₁ := R₁) (L₂ := R₂)
    fun p hp => congr_arg (starRingEnd ℂ) (h_right p hp v)) u)

lemma sl2cEquivMap_intertwines_J {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) {F : SL2CUnitaryFamily}
    (hC₁ : ∀ v : V, M.casimir1 v = (F.casimir1Val : ℂ) • v)
    (hC₂ : ∀ v : V, M.casimir2 v = (F.casimir2Val : ℂ) • v)
    {v₀ : V} (hv₀_mem : v₀ ∈ M.highestWeightSpace F.minSpinTwo) (hv₀_norm : ‖v₀‖ = 1) :
    (∀ u, M.J3 (sl2cEquivMap M F v₀ u) = sl2cEquivMap M F v₀ (gnJ3 F u)) ∧
    (∀ u, M.Jp (sl2cEquivMap M F v₀ u) = sl2cEquivMap M F v₀ (gnJp F u)) ∧
    (∀ u, M.Jm (sl2cEquivMap M F v₀ u) = sl2cEquivMap M F v₀ (gnJm F u)) := by
  let Φ := sl2cEquivMap M F v₀
  refine ⟨LinearMap.congr_fun (sl2cModel_linear_eq F (L₁ := M.J3.comp Φ) (L₂ := Φ.comp (gnJ3 F)) fun ⟨n, d⟩ h => by
    simp only [LinearMap.comp_apply]; rw [sl2cEquivMap_basis M F v₀ h, show sl2cBasis F (n, d) h = sl2cBasisOrZero F (n, d) from (dif_pos h).symm,
      gnJ3_basisOrZero, map_smul, sl2cEquivMap_boz, if_pos h]
    rcases sl2cIdx_decode F h with ⟨h1, h2, h3⟩
    have hdp := (sl2cDescVec_props M hC₁ hC₂ hv₀_mem hv₀_norm _ (h1.symm ▸ h.1) _ (h1.symm ▸ h2)).1
    rwa [h1, h3] at hdp),
    LinearMap.congr_fun (sl2cModel_linear_eq F (L₁ := M.Jp.comp Φ) (L₂ := Φ.comp (gnJp F)) fun ⟨n, d⟩ h => by
      simp only [LinearMap.comp_apply]; rw [sl2cEquivMap_basis M F v₀ h, show sl2cBasis F (n, d) h = sl2cBasisOrZero F (n, d) from (dif_pos h).symm,
        gnJp_basisOrZero, map_smul, sl2cEquivMap_boz]
      rcases sl2cIdx_decode F h with ⟨h1, h2, h3⟩
      have hdp := (sl2cDescVec_props M hC₁ hC₂ hv₀_mem hv₀_norm _ (h1.symm ▸ h.1) _ (h1.symm ▸ h2)).2.1
      rw [h1, h3] at hdp; rw [hdp]
      by_cases hr0 : ((n : ℤ) - d).toNat / 2 = 0
      · rw [if_pos hr0, if_neg (fun hm => by have := sl2cModelIndices_bounds hm; omega), smul_zero]
      · rw [if_neg hr0, if_pos (sl2cModelIndices_add_two_d h (by omega)),
          show ((n : ℤ) - (d + 2)).toNat / 2 = ((n : ℤ) - d).toNat / 2 - 1 by omega]),
    LinearMap.congr_fun (sl2cModel_linear_eq F (L₁ := M.Jm.comp Φ) (L₂ := Φ.comp (gnJm F)) fun ⟨n, d⟩ h => by
      simp only [LinearMap.comp_apply]; rw [sl2cEquivMap_basis M F v₀ h, show sl2cBasis F (n, d) h = sl2cBasisOrZero F (n, d) from (dif_pos h).symm,
        gnJm_basisOrZero, map_smul, sl2cEquivMap_boz]
      rcases sl2cIdx_decode F h with ⟨h1, h2, h3⟩
      have hdp := (sl2cDescVec_props M hC₁ hC₂ hv₀_mem hv₀_norm _ (h1.symm ▸ h.1) _ (h1.symm ▸ h2)).2.2.2.1
      rw [h1, h3] at hdp; rw [hdp]
      by_cases hrm : ((n : ℤ) - d).toNat / 2 < n
      · rw [if_pos hrm, if_pos (sl2cModelIndices_sub_two_d h (by omega)),
          show ((n : ℤ) - (d - 2)).toNat / 2 = ((n : ℤ) - d).toNat / 2 + 1 by omega]
      · rw [if_neg hrm, if_neg (fun hm => by have := sl2cModelIndices_bounds hm; omega), smul_zero])⟩

end
end SymmetryPhysics.Spacetime.Wigner
