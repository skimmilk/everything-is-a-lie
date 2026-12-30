/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.HalfSpaceLaplaceDensity4D

/-!
# Coordinate Multipliers, Matrix Pullbacks, and Infinitesimal Generators on `SchwartzConfig m`

Provides the differential-operator toolkit for smooth matrix-group actions on `SchwartzConfig m`:

1. `coordMulCLM`, `matConfigCLE`, `matConfigSchwartz`, `matGenCLM`: coordinate multiplication,
   diagonal invertible `4 × 4` matrix pullback, and infinitesimal generator
   `Φ ↦ ∑ j, ∑ ν, ∑ ρ, X ν ρ * x j ρ * ∂_{j, ν} Φ`.
2. `coordDerivCLM_comm`, `iterCoordDeriv`, and `norm_iteratedFDeriv_le_sum_iterCoordDeriv`:
   Schwarz symmetry of partial derivatives on `SchwartzConfig m` and multilinear basis expansion
   bounding `‖iteratedFDeriv ℝ N Φ x‖` by the sum of all `N`-th iterated coordinate derivatives.
3. `coordDerivCLM_matConfigSchwartz`, `coordDerivCLM_coordMulCLM`, and `coordDerivCLM_matGenCLM`:
   exact commutation identities for partial derivatives with matrix pullbacks and generators.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped Matrix BigOperators Classical

noncomputable section

/-! ### Coordinate Multipliers, Matrix Pullbacks, and Infinitesimal Generators -/

/-- Continuous `ℝ`-linear coordinate projection `x ↦ (x j μ : ℂ)`. -/
def coordProjC (m : ℕ) (j : Fin m) (μ : Fin 4) (x : Fin m → Momentum) : ℂ :=
  (x j μ : ℂ)

lemma hasTemperateGrowth_coordProjC (m : ℕ) (j : Fin m) (μ : Fin 4) :
    Function.HasTemperateGrowth (coordProjC m j μ) := by
  let L : (Fin m → Momentum) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Momentum) j))
  exact L.hasTemperateGrowth

/-- Continuous linear multiplication operator `Φ ↦ (x ↦ (x j μ : ℂ) * Φ x)` on `SchwartzConfig m`. -/
def coordMulCLM (m : ℕ) (j : Fin m) (μ : Fin 4) : SchwartzConfig m →L[ℂ] SchwartzConfig m :=
  SchwartzMap.smulLeftCLM ℂ (coordProjC m j μ)

lemma coordMulCLM_apply {m : ℕ} (j : Fin m) (μ : Fin 4) (Φ : SchwartzConfig m)
    (x : Fin m → Momentum) :
    coordMulCLM m j μ Φ x = (x j μ : ℂ) * Φ x := by
  change SchwartzMap.smulLeftCLM ℂ (coordProjC m j μ) Φ x = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coordProjC m j μ), smul_eq_mul]
  rfl

/-- Diagonal matrix action `x ↦ (fun j => M *ᵥ x j)` as a continuous linear equivalence. -/
def matConfigCLE (m : ℕ) (M Minv : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : Minv * M = 1) (hR : M * Minv = 1) :
    (Fin m → Momentum) ≃L[ℝ] (Fin m → Momentum) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x j => M *ᵥ x j
      invFun := fun x j => Minv *ᵥ x j
      map_add' := fun x y => funext fun j => Matrix.mulVec_add M (x j) (y j)
      map_smul' := fun c x => funext fun j => Matrix.mulVec_smul M c (x j)
      left_inv := fun x => funext fun j => by simp [Matrix.mulVec_mulVec, hL]
      right_inv := fun x => funext fun j => by simp [Matrix.mulVec_mulVec, hR] }

/-- Pullback of `SchwartzConfig m` along a diagonal invertible `4 × 4` real matrix `M`:
`(matConfigSchwartz m M Minv hL hR Φ) x = Φ (fun j => M *ᵥ x j)`. -/
def matConfigSchwartz (m : ℕ) (M Minv : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : Minv * M = 1) (hR : M * Minv = 1) :
    SchwartzConfig m ≃L[ℂ] SchwartzConfig m :=
  schwartzCompCLE (matConfigCLE m M Minv hL hR)

lemma matConfigSchwartz_apply {m : ℕ} (M Minv : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : Minv * M = 1) (hR : M * Minv = 1) (Φ : SchwartzConfig m) (x : Fin m → Momentum) :
    matConfigSchwartz m M Minv hL hR Φ x = Φ (fun j => M *ᵥ x j) := rfl

/-- Infinitesimal generator CLM associated to a `4 × 4` real matrix `X`:
`(matGenCLM m X Φ) x = ∑ j, ∑ ν, ∑ ρ, (X ν ρ : ℂ) * (x j ρ : ℂ) * ∂_{j, ν} Φ x`. -/
def matGenCLM (m : ℕ) (X : Matrix (Fin 4) (Fin 4) ℝ) :
    SchwartzConfig m →L[ℂ] SchwartzConfig m :=
  ∑ j : Fin m, ∑ ν : Fin 4, ∑ ρ : Fin 4,
    ((X ν ρ : ℝ) : ℂ) • (coordMulCLM m j ρ).comp (coordDerivCLM m j ν)

lemma matGenCLM_apply {m : ℕ} (X : Matrix (Fin 4) (Fin 4) ℝ) (Φ : SchwartzConfig m)
    (x : Fin m → Momentum) :
    matGenCLM m X Φ x =
      ∑ j : Fin m, ∑ ν : Fin 4, ∑ ρ : Fin 4,
        ((X ν ρ : ℝ) : ℂ) * (x j ρ : ℂ) * coordDerivCLM m j ν Φ x := by
  unfold matGenCLM
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    coordMulCLM_apply, smul_eq_mul, mul_assoc]

lemma basisVec4D_expand {m : ℕ} (v : Fin m → Momentum) :
    v = ∑ j : Fin m, ∑ μ : Fin 4, (v j μ) • basisVec4D m j μ := by
  funext k ν
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec4D]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne (Ne.symm hj)])
    (fun h => absurd (Finset.mem_univ k) h)]
  simp only [Pi.single_eq_same]
  rw [Finset.sum_eq_single ν (fun μ _ hμ => by simp [Pi.single_eq_of_ne (Ne.symm hμ)])
    (fun h => absurd (Finset.mem_univ ν) h)]
  simp

lemma matGenCLM_apply_eq_fderiv {m : ℕ} (X : Matrix (Fin 4) (Fin 4) ℝ) (Φ : SchwartzConfig m)
    (x : Fin m → Momentum) :
    matGenCLM m X Φ x = fderiv ℝ (⇑Φ) x (fun j => X *ᵥ x j) := by
  conv_rhs => rw [basisVec4D_expand (fun j => X *ᵥ x j)]
  simp only [map_sum, map_smul, Complex.real_smul, ← coordDerivCLM_apply]
  rw [matGenCLM_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  push_cast; ring

lemma matGenCLM_eq_zero_of_eventually_zero {m : ℕ} (X : Matrix (Fin 4) (Fin 4) ℝ)
    {Φ : SchwartzConfig m} {x : Fin m → Momentum}
    (h : (⇑Φ : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 x] fun _ => (0 : ℂ)) :
    matGenCLM m X Φ x = 0 := by
  rw [matGenCLM_apply]
  exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun ρ _ => by
    rw [coordDerivCLM_eq_zero_of_eventually_zero j ν h, mul_zero]

/-! ### Schwarz Symmetry, Iterated Coordinate Derivatives, and Basis Expansion -/

lemma coordDerivCLM_comm {m : ℕ} (j₁ : Fin m) (μ₁ : Fin 4) (j₂ : Fin m) (μ₂ : Fin 4)
    (Φ : SchwartzConfig m) :
    coordDerivCLM m j₁ μ₁ (coordDerivCLM m j₂ μ₂ Φ) =
      coordDerivCLM m j₂ μ₂ (coordDerivCLM m j₁ μ₁ Φ) := by
  ext x
  have hcd : ContDiffAt ℝ (2 : WithTop ℕ∞) (⇑Φ) x :=
    (Φ.smooth ⊤).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hsym := hcd.isSymmSndFDerivAt (by simp)
  have hstep (a : Fin m) (α : Fin 4) (b : Fin m) (β : Fin 4) :
      coordDerivCLM m a α (coordDerivCLM m b β Φ) x =
        fderiv ℝ (fderiv ℝ (⇑Φ)) x (basisVec4D m a α) (basisVec4D m b β) := by
    rw [coordDerivCLM_apply]
    have hfn : (⇑(coordDerivCLM m b β Φ) : (Fin m → Momentum) → ℂ) =
        fun y => fderiv ℝ (⇑Φ) y (basisVec4D m b β) := funext fun y => coordDerivCLM_apply b β Φ y
    rw [hfn]
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (⇑Φ)) x :=
      (hcd.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt (by norm_num)
    have hclm := (ContinuousLinearMap.apply ℝ ℂ (basisVec4D m b β)).hasFDerivAt.comp x hdiff.hasFDerivAt
    exact congrArg (fun L => L (basisVec4D m a α)) hclm.fderiv
  rw [hstep j₁ μ₁ j₂ μ₂, hstep j₂ μ₂ j₁ μ₁]
  exact hsym.eq (basisVec4D m j₁ μ₁) (basisVec4D m j₂ μ₂)

/-- Iterated coordinate derivative operator along a multi-index `α : Fin N → Fin m × Fin 4`,
applying the last slot first so it matches `iteratedFDeriv_succ_apply_right`. -/
def iterCoordDeriv (m : ℕ) : ∀ {N : ℕ}, (Fin N → Fin m × Fin 4) → (SchwartzConfig m →L[ℂ] SchwartzConfig m)
  | 0, _ => ContinuousLinearMap.id ℂ (SchwartzConfig m)
  | N + 1, α => (iterCoordDeriv m (Fin.init α)).comp (coordDerivCLM m (α (Fin.last N)).1 (α (Fin.last N)).2)

lemma iterCoordDeriv_zero {m : ℕ} (α : Fin 0 → Fin m × Fin 4) (Φ : SchwartzConfig m) :
    iterCoordDeriv m α Φ = Φ := rfl

lemma iterCoordDeriv_succ {m N : ℕ} (α : Fin (N + 1) → Fin m × Fin 4) (Φ : SchwartzConfig m) :
    iterCoordDeriv m α Φ =
      iterCoordDeriv m (Fin.init α) (coordDerivCLM m (α (Fin.last N)).1 (α (Fin.last N)).2 Φ) := rfl

lemma iterCoordDeriv_apply_eq_iteratedFDeriv {m : ℕ} :
    ∀ {N : ℕ} (α : Fin N → Fin m × Fin 4) (Φ : SchwartzConfig m) (x : Fin m → Momentum),
      iterCoordDeriv m α Φ x =
        iteratedFDeriv ℝ N (⇑Φ) x (fun r => basisVec4D m (α r).1 (α r).2)
  | 0, α, Φ, x => by
    rw [iterCoordDeriv_zero, iteratedFDeriv_zero_apply]
  | N + 1, α, Φ, x => by
    rw [iterCoordDeriv_succ, iterCoordDeriv_apply_eq_iteratedFDeriv (Fin.init α)]
    have hfn : (⇑(coordDerivCLM m (α (Fin.last N)).1 (α (Fin.last N)).2 Φ) : (Fin m → Momentum) → ℂ) =
        (ContinuousLinearMap.apply ℝ ℂ (basisVec4D m (α (Fin.last N)).1 (α (Fin.last N)).2)) ∘ fderiv ℝ (⇑Φ) :=
      funext fun y => coordDerivCLM_apply (α (Fin.last N)).1 (α (Fin.last N)).2 Φ y
    rw [hfn]
    have hclm := (ContinuousLinearMap.apply ℝ ℂ
        (basisVec4D m (α (Fin.last N)).1 (α (Fin.last N)).2)).iteratedFDeriv_comp_left
      (f := fderiv ℝ (⇑Φ)) (x := x) (i := N)
      (((Φ.smooth ⊤).fderiv_right (by simp)).contDiffAt) (WithTop.coe_le_coe.mpr le_top)
    rw [hclm]
    change iteratedFDeriv ℝ N (fderiv ℝ (⇑Φ)) x
      (Fin.init (fun r => basisVec4D m (α r).1 (α r).2))
      (basisVec4D m (α (Fin.last N)).1 (α (Fin.last N)).2) = _
    rw [iteratedFDeriv_succ_apply_right]

lemma norm_iteratedFDeriv_le_sum_iterCoordDeriv {m : ℕ} (N : ℕ) (Φ : SchwartzConfig m)
    (x : Fin m → Momentum) :
    ‖iteratedFDeriv ℝ N (⇑Φ) x‖ ≤ ∑ α : Fin N → Fin m × Fin 4, ‖iterCoordDeriv m α Φ x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv (r : Fin N) : v r = ∑ p : Fin m × Fin 4, (v r p.1 p.2) • basisVec4D m p.1 p.2 := by
    rw [Fintype.sum_prod_type]; exact basisVec4D_expand (v r)
  have hexp : iteratedFDeriv ℝ N (⇑Φ) x v =
      ∑ α : Fin N → Fin m × Fin 4,
        (∏ r : Fin N, ((v r (α r).1 (α r).2 : ℝ) : ℂ)) * iterCoordDeriv m α Φ x := by
    have hlhs : iteratedFDeriv ℝ N (⇑Φ) x v =
        (iteratedFDeriv ℝ N (⇑Φ) x).toMultilinearMap
          (fun r => ∑ p ∈ (Finset.univ : Finset (Fin m × Fin 4)), (v r p.1 p.2) • basisVec4D m p.1 p.2) :=
      congrArg (iteratedFDeriv ℝ N (⇑Φ) x) (funext hv)
    rw [hlhs, MultilinearMap.map_sum_finset]
    have huni : Fintype.piFinset (fun _ : Fin N => (Finset.univ : Finset (Fin m × Fin 4))) = Finset.univ := by
      ext α; simp
    rw [huni]
    refine Finset.sum_congr rfl fun α _ => ?_
    change iteratedFDeriv ℝ N (⇑Φ) x (fun r => (v r (α r).1 (α r).2) • basisVec4D m (α r).1 (α r).2) = _
    rw [ContinuousMultilinearMap.map_smul_univ, Complex.real_smul, Complex.ofReal_prod,
      iterCoordDeriv_apply_eq_iteratedFDeriv]
  rw [hexp, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [norm_mul, norm_prod, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r _ => ?_
  rw [Complex.norm_real]
  exact (norm_le_pi_norm (v r (α r).1) (α r).2).trans (norm_le_pi_norm (v r) (α r).1)

/-! ### Commutation Laws of `coordDerivCLM` with Matrix Pullbacks and Generators -/

lemma coordDerivCLM_matConfigSchwartz {m : ℕ} (M Minv : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : Minv * M = 1) (hR : M * Minv = 1) (j : Fin m) (μ : Fin 4) (Φ : SchwartzConfig m) :
    coordDerivCLM m j μ (matConfigSchwartz m M Minv hL hR Φ) =
      ∑ ν : Fin 4, ((M ν μ : ℝ) : ℂ) •
        matConfigSchwartz m M Minv hL hR (coordDerivCLM m j ν Φ) := by
  ext x
  rw [coordDerivCLM_apply]
  have hfn : (⇑(matConfigSchwartz m M Minv hL hR Φ) : (Fin m → Momentum) → ℂ) =
      (⇑Φ) ∘ ⇑(matConfigCLE m M Minv hL hR).toContinuousLinearMap := rfl
  rw [hfn]
  have hf := ((Φ.smooth ⊤).differentiable (by simp) _).hasFDerivAt.comp x
    (matConfigCLE m M Minv hL hR).toContinuousLinearMap.hasFDerivAt
  rw [hf.fderiv, ContinuousLinearMap.comp_apply]
  have hmv : (matConfigCLE m M Minv hL hR).toContinuousLinearMap (basisVec4D m j μ) =
      ∑ ν : Fin 4, (M ν μ) • basisVec4D m j ν := by
    funext k ρ
    change (M *ᵥ basisVec4D m j μ k) ρ = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec4D]
    by_cases hk : k = j
    · subst hk
      simp only [Pi.single_eq_same, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single μ (fun a _ ha => by simp [Pi.single_eq_of_ne ha])
        (fun h => absurd (Finset.mem_univ μ) h)]
      rw [Finset.sum_eq_single ρ (fun ν _ hν => by simp [Pi.single_eq_of_ne (Ne.symm hν)])
        (fun h => absurd (Finset.mem_univ ρ) h)]
      simp
    · simp [Pi.single_eq_of_ne hk]
  rw [hmv]
  simp only [map_sum, map_smul, Complex.real_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, matConfigSchwartz_apply, coordDerivCLM_apply]
  rfl

lemma coordDerivCLM_coordMulCLM {m : ℕ} (j : Fin m) (μ : Fin 4) (k : Fin m) (ρ : Fin 4)
    (Φ : SchwartzConfig m) :
    coordDerivCLM m j μ (coordMulCLM m k ρ Φ) =
      (if j = k ∧ μ = ρ then Φ else 0) + coordMulCLM m k ρ (coordDerivCLM m j μ Φ) := by
  ext x
  rw [coordDerivCLM_apply]
  have h1 : HasDerivAt (fun t : ℝ => coordMulCLM m k ρ Φ (x + t • basisVec4D m j μ))
      ((if j = k ∧ μ = ρ then Φ x else 0) + (x k ρ : ℂ) * coordDerivCLM m j μ Φ x) 0 := by
    have hfun : (fun t : ℝ => coordMulCLM m k ρ Φ (x + t • basisVec4D m j μ)) =
        fun t => (((x + t • basisVec4D m j μ) k ρ : ℝ) : ℂ) * Φ (x + t • basisVec4D m j μ) :=
      funext fun t => coordMulCLM_apply k ρ Φ _
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ => (((x + t • basisVec4D m j μ) k ρ : ℝ) : ℂ))
        (if j = k ∧ μ = ρ then (1 : ℂ) else 0) 0 := by
      have hcoord : (fun t : ℝ => (((x + t • basisVec4D m j μ) k ρ : ℝ) : ℂ)) =
          fun t : ℝ => (x k ρ : ℂ) + (t : ℂ) * (if j = k ∧ μ = ρ then (1 : ℂ) else 0) := funext fun t => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec4D]
        by_cases hjk : j = k
        · subst hjk
          by_cases hμρ : μ = ρ
          · subst hμρ; simp
          · simp [hμρ]
        · simp [hjk]
      rw [hcoord]
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        (if j = k ∧ μ = ρ then (1 : ℂ) else 0)).const_add (x k ρ : ℂ)
    have hΦ := hasDerivAt_slice_coordDerivCLM j μ Φ x
    have hprod := hlin.mul hΦ
    simp only [zero_smul, add_zero] at hprod
    refine hprod.congr_deriv ?_
    split_ifs <;> ring
  have h2 := hasDerivAt_slice_coordDerivCLM j μ (coordMulCLM m k ρ Φ) x
  rw [coordDerivCLM_apply] at h2
  have heq := h2.unique h1
  rw [heq, _root_.add_apply, coordMulCLM_apply]
  split_ifs <;> simp

lemma coordDerivCLM_matGenCLM {m : ℕ} (X : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin m) (μ : Fin 4)
    (Φ : SchwartzConfig m) :
    coordDerivCLM m j μ (matGenCLM m X Φ) =
      matGenCLM m X (coordDerivCLM m j μ Φ) +
        ∑ ν : Fin 4, ((X ν μ : ℝ) : ℂ) • coordDerivCLM m j ν Φ := by
  unfold matGenCLM
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul]
  simp_rw [coordDerivCLM_coordMulCLM, smul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun ρ _ => ?_
    rw [coordDerivCLM_comm j μ k ν]
  · rw [Finset.sum_eq_single j (fun k _ hkj => Finset.sum_eq_zero fun ν _ =>
        Finset.sum_eq_zero fun ρ _ => by simp [Ne.symm hkj])
      (fun h => absurd (Finset.mem_univ j) h)]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_eq_single μ (fun ρ _ hρμ => by simp [Ne.symm hρμ])
      (fun h => absurd (Finset.mem_univ μ) h)]
    simp

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
