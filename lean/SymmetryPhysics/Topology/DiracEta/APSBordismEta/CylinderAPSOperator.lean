/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.DiracEta.APSBordismEta.SpectralFlowReducedEta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Unconditional Cylinder APS Boundary-Value Operator `D_L = ∂_u + A(u)`

First-principles analytic analysis of the cylinder Dirac operator `D_L = ∂_u + A(u)` on `[0, L] × M`
with global Atiyah–Patodi–Singer (APS) spectral boundary projections on a finite-mode discrete
spectrum `A(u) = diag(μ_0(u), ..., μ_{n-1}(u))`:

1. **Green's Integration-by-Parts Identity:** exact boundary pairing
   `∫_0^L ⟨D_L ψ, φ⟩ - ∫_0^L ⟨ψ, D_L^* φ⟩ = ⟨ψ(L), φ(L)⟩ - ⟨ψ(0), φ(0)⟩`
   and vanishing under complementary APS boundary projections.
2. **Exact Kernel & Adjoint Kernel Dimensions:** explicit `LinearEquiv` identifications of
   `ker(D_L)` and `ker(D_L^*)` via integrating factors `exp(∓ ∫_0^u μ_i(s) ds)`.
3. **Exact Fredholm Solvability (Variation of Parameters):**
   `f ∈ range(D_L)` if and only if `∫_0^L ⟨f(u), φ(u)⟩ du = 0` for all `φ ∈ ker(D_L^*)`.
4. **Exact Fredholm Index Formulas:**
   - Under spectral-flow APS boundary conditions (`P_{≥ 0}(A_0) ψ(0) = 0`, `P_{< 0}(A_1) ψ(L) = 0`):
     `ind(D_L) = spectralFlow(A_0, A_1) = ξ(A_1) - ξ(A_0)`.
   - Under symmetric APS boundary conditions (`P_{≥ 0}(A_0) ψ(0) = 0`, `P_{≥ 0}(-A_1) ψ(L) = 0`):
     `ind(D_L) = -(ξ(A_0) + ξ(-A_1))`, specializing for constant `A` to `ind(D_L) = -h(A)`.
-/

namespace SymmetryPhysics.Topology.DiracEta.APSBordismEta

open scoped BigOperators
open MeasureTheory intervalIntegral

noncomputable section

/-! ## Part 1: Integrating Factor, Cylinder Operator `D_L`, and Green's Identity -/

/-- Integrated spectral phase `M_i(u) = ∫_0^u μ_i(s) ds`. -/
def modePhase {n : ℕ} (μ : Fin n → ℝ → ℝ) (i : Fin n) (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, μ i s

lemma modePhase_zero {n : ℕ} (μ : Fin n → ℝ → ℝ) (i : Fin n) : modePhase μ i 0 = 0 := by
  simp [modePhase]

lemma hasDerivAt_modePhase {n : ℕ} {μ : Fin n → ℝ → ℝ} (hμ : ∀ i, Continuous (μ i))
    (i : Fin n) (u : ℝ) : HasDerivAt (modePhase μ i) (μ i u) u :=
  intervalIntegral.integral_hasDerivAt_right
    ((hμ i).intervalIntegrable 0 u)
    ((hμ i).stronglyMeasurableAtFilter volume (nhds u))
    (hμ i).continuousAt

lemma hasDerivAt_exp_modePhase {n : ℕ} {μ : Fin n → ℝ → ℝ} (hμ : ∀ i, Continuous (μ i))
    (i : Fin n) (u : ℝ) :
    HasDerivAt (fun t => Real.exp (modePhase μ i t)) (Real.exp (modePhase μ i u) * μ i u) u :=
  (hasDerivAt_modePhase hμ i u).exp

lemma hasDerivAt_exp_neg_modePhase {n : ℕ} {μ : Fin n → ℝ → ℝ} (hμ : ∀ i, Continuous (μ i))
    (i : Fin n) (u : ℝ) :
    HasDerivAt (fun t => Real.exp (-modePhase μ i t))
      (Real.exp (-modePhase μ i u) * (-μ i u)) u :=
  (hasDerivAt_modePhase hμ i u).neg.exp

/-- Inhomogeneous cylinder Dirac equation `(∂_u + A(u)) ψ = f` on `ℝ`, expressed via `HasDerivAt`. -/
def IsCylinderSol {n : ℕ} (μ ψ f : Fin n → ℝ → ℝ) : Prop :=
  ∀ i u, HasDerivAt (ψ i) (f i u - μ i u * ψ i u) u

/-- Inhomogeneous formal adjoint equation `(-∂_u + A(u)) φ = g` on `ℝ`, expressed via `HasDerivAt`. -/
def IsCylinderAdjointSol {n : ℕ} (μ φ g : Fin n → ℝ → ℝ) : Prop :=
  ∀ i u, HasDerivAt (φ i) (μ i u * φ i u - g i u) u

/-- Global boundary condition on `[0, L]`: vanish at `u = 0` on modes with `bc₀ i = true` and at
`u = L` on modes with `bc₁ i = true`. -/
def SatisfiesBC {n : ℕ} (bc₀ bc₁ : Fin n → Bool) (L : ℝ) (ψ : Fin n → ℝ → ℝ) : Prop :=
  (∀ i, bc₀ i = true → ψ i 0 = 0) ∧ (∀ i, bc₁ i = true → ψ i L = 0)

/-- Complementary formal adjoint boundary condition (`bc₀ ↦ !bc₀`, `bc₁ ↦ !bc₁`). -/
def SatisfiesAdjointBC {n : ℕ} (bc₀ bc₁ : Fin n → Bool) (L : ℝ) (φ : Fin n → ℝ → ℝ) : Prop :=
  SatisfiesBC (fun i => !(bc₀ i)) (fun i => !(bc₁ i)) L φ

/-- **Green's Integration-by-Parts Identity on `[0, L]`:**
`∫_0^L ⟨(∂_u + A) ψ, φ⟩ - ∫_0^L ⟨ψ, (-∂_u + A) φ⟩ = ⟨ψ(L), φ(L)⟩ - ⟨ψ(0), φ(0)⟩`. -/
theorem cylinder_green_identity {n : ℕ} {μ ψ φ f g : Fin n → ℝ → ℝ} (L : ℝ)
    (hψ : IsCylinderSol μ ψ f) (hφ : IsCylinderAdjointSol μ φ g)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    (∑ i : Fin n, ∫ u in (0 : ℝ)..L, f i u * φ i u) -
      (∑ i : Fin n, ∫ u in (0 : ℝ)..L, ψ i u * g i u) =
    (∑ i : Fin n, ψ i L * φ i L) - (∑ i : Fin n, ψ i 0 * φ i 0) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hψc : Continuous (ψ i) := continuous_iff_continuousAt.mpr fun u => (hψ i u).continuousAt
  have hφc : Continuous (φ i) := continuous_iff_continuousAt.mpr fun u => (hφ i u).continuousAt
  have hint1 : IntervalIntegrable (fun u => f i u * φ i u) volume 0 L :=
    ((hf i).mul hφc).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable (fun u => ψ i u * g i u) volume 0 L :=
    (hψc.mul (hg i)).intervalIntegrable 0 L
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun t => ψ i t * φ i t) (f i u * φ i u - ψ i u * g i u) u := by
    intro u _
    have hmul := (hψ i u).mul (hφ i u)
    have heq : (f i u - μ i u * ψ i u) * φ i u + ψ i u * (μ i u * φ i u - g i u) =
        f i u * φ i u - ψ i u * g i u := by ring
    rwa [heq] at hmul
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)

/-- Under complementary APS boundary conditions, the boundary pairing vanishes identically. -/
theorem cylinder_green_vanishes_of_bc {n : ℕ} {μ ψ φ f g : Fin n → ℝ → ℝ}
    {bc₀ bc₁ : Fin n → Bool} (L : ℝ)
    (hψ : IsCylinderSol μ ψ f) (hφ : IsCylinderAdjointSol μ φ g)
    (hbcψ : SatisfiesBC bc₀ bc₁ L ψ) (hbcφ : SatisfiesAdjointBC bc₀ bc₁ L φ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    (∑ i : Fin n, ∫ u in (0 : ℝ)..L, f i u * φ i u) =
      (∑ i : Fin n, ∫ u in (0 : ℝ)..L, ψ i u * g i u) := by
  have hgreen := cylinder_green_identity L hψ hφ hf hg
  have hbL : ∑ i : Fin n, ψ i L * φ i L = 0 := Finset.sum_eq_zero fun i _ => by
    cases h : bc₁ i
    · rw [hbcφ.2 i (by simp [h]), mul_zero]
    · rw [hbcψ.2 i h, zero_mul]
  have hb0 : ∑ i : Fin n, ψ i 0 * φ i 0 = 0 := Finset.sum_eq_zero fun i _ => by
    cases h : bc₀ i
    · rw [hbcφ.1 i (by simp [h]), mul_zero]
    · rw [hbcψ.1 i h, zero_mul]
  rw [hbL, hb0, sub_self] at hgreen
  linarith

/-! ## Part 2: Exact Kernel and Adjoint Kernel Subspaces and Dimensions -/

/-- Homogeneous kernel subspace `ker(D_L)` subject to global APS boundary conditions `(bc₀, bc₁)`. -/
def apsKernelSubspace {n : ℕ} (μ : Fin n → ℝ → ℝ) (bc₀ bc₁ : Fin n → Bool) (L : ℝ) :
    Submodule ℝ (Fin n → ℝ → ℝ) where
  carrier := { ψ | IsCylinderSol μ ψ 0 ∧ SatisfiesBC bc₀ bc₁ L ψ }
  zero_mem' := ⟨fun i u => by simp, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  add_mem' := fun {ψ₁ ψ₂} h₁ h₂ =>
    ⟨fun i u => by
       have hadd := (h₁.1 i u).add (h₂.1 i u)
       have heq : (0 - μ i u * ψ₁ i u) + (0 - μ i u * ψ₂ i u) =
           0 - μ i u * (ψ₁ i u + ψ₂ i u) := by ring
       exact heq ▸ hadd,
     ⟨fun i hi => by simp [Pi.add_apply, h₁.2.1 i hi, h₂.2.1 i hi],
      fun i hi => by simp [Pi.add_apply, h₁.2.2 i hi, h₂.2.2 i hi]⟩⟩
  smul_mem' := fun c {ψ} h =>
    ⟨fun i u => by
       have hsm := (h.1 i u).const_mul c
       have heq : c * (0 - μ i u * ψ i u) = 0 - μ i u * (c * ψ i u) := by ring
       exact heq ▸ hsm,
     ⟨fun i hi => by simp [Pi.smul_apply, h.2.1 i hi],
      fun i hi => by simp [Pi.smul_apply, h.2.2 i hi]⟩⟩

/-- Formal adjoint kernel subspace `ker(D_L^*)` subject to adjoint APS boundary conditions. -/
def apsAdjointKernelSubspace {n : ℕ} (μ : Fin n → ℝ → ℝ) (bc₀ bc₁ : Fin n → Bool) (L : ℝ) :
    Submodule ℝ (Fin n → ℝ → ℝ) where
  carrier := { φ | IsCylinderAdjointSol μ φ 0 ∧ SatisfiesAdjointBC bc₀ bc₁ L φ }
  zero_mem' := ⟨fun i u => by simp, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  add_mem' := fun {φ₁ φ₂} h₁ h₂ =>
    ⟨fun i u => by
       have hadd := (h₁.1 i u).add (h₂.1 i u)
       have heq : (μ i u * φ₁ i u - 0) + (μ i u * φ₂ i u - 0) =
           μ i u * (φ₁ i u + φ₂ i u) - 0 := by ring
       exact heq ▸ hadd,
     ⟨fun i hi => by simp [Pi.add_apply, h₁.2.1 i hi, h₂.2.1 i hi],
      fun i hi => by simp [Pi.add_apply, h₁.2.2 i hi, h₂.2.2 i hi]⟩⟩
  smul_mem' := fun c {φ} h =>
    ⟨fun i u => by
       have hsm := (h.1 i u).const_mul c
       have heq : c * (μ i u * φ i u - 0) = μ i u * (c * φ i u) - 0 := by ring
       exact heq ▸ hsm,
     ⟨fun i hi => by simp [Pi.smul_apply, h.2.1 i hi],
      fun i hi => by simp [Pi.smul_apply, h.2.2 i hi]⟩⟩

private lemma sol_zero_eq_exp_neg {n : ℕ} {μ ψ : Fin n → ℝ → ℝ} (hμ : ∀ i, Continuous (μ i))
    (hψ : IsCylinderSol μ ψ 0) (i : Fin n) (u : ℝ) :
    ψ i u = ψ i 0 * Real.exp (-modePhase μ i u) := by
  have hconst : ∀ t, ψ i t * Real.exp (modePhase μ i t) = ψ i 0 * Real.exp (modePhase μ i 0) := by
    intro t
    refine is_const_of_deriv_eq_zero (fun x => ((hψ i x).mul (hasDerivAt_exp_modePhase hμ i x)).differentiableAt)
      (fun x => ?_) t 0
    have hd := (hψ i x).mul (hasDerivAt_exp_modePhase hμ i x)
    rw [hd.deriv]; simp; ring
  have h1 := hconst u
  rw [modePhase_zero, Real.exp_zero, mul_one] at h1
  calc ψ i u = (ψ i u * Real.exp (modePhase μ i u)) * Real.exp (-modePhase μ i u) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = ψ i 0 * Real.exp (-modePhase μ i u) := by rw [h1]

private lemma adjSol_zero_eq_exp_pos {n : ℕ} {μ φ : Fin n → ℝ → ℝ} (hμ : ∀ i, Continuous (μ i))
    (hφ : IsCylinderAdjointSol μ φ 0) (i : Fin n) (u : ℝ) :
    φ i u = φ i 0 * Real.exp (modePhase μ i u) := by
  have hconst : ∀ t, φ i t * Real.exp (-modePhase μ i t) = φ i 0 * Real.exp (-modePhase μ i 0) := by
    intro t
    refine is_const_of_deriv_eq_zero
      (fun x => ((hφ i x).mul (hasDerivAt_exp_neg_modePhase hμ i x)).differentiableAt)
      (fun x => ?_) t 0
    have hd := (hφ i x).mul (hasDerivAt_exp_neg_modePhase hμ i x)
    rw [hd.deriv]; simp; ring
  have h1 := hconst u
  rw [modePhase_zero, neg_zero, Real.exp_zero, mul_one] at h1
  calc φ i u = (φ i u * Real.exp (-modePhase μ i u)) * Real.exp (modePhase μ i u) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = φ i 0 * Real.exp (modePhase μ i u) := by rw [h1]

/-- Explicit linear isomorphism identifying `ker(D_L)` with free modes `{i | bc₀ i = false ∧ bc₁ i = false}`. -/
def apsKernelEquiv {n : ℕ} {μ : Fin n → ℝ → ℝ} (hμ : ∀ i, Continuous (μ i))
    (bc₀ bc₁ : Fin n → Bool) (L : ℝ) :
    apsKernelSubspace μ bc₀ bc₁ L ≃ₗ[ℝ] ({ i : Fin n // bc₀ i = false ∧ bc₁ i = false } → ℝ) where
  toFun ψ i := ψ.1 i.1 0
  invFun c :=
    ⟨fun i u => (if h : bc₀ i = false ∧ bc₁ i = false then c ⟨i, h⟩ else 0) * Real.exp (-modePhase μ i u),
     ⟨fun i u => by
        change HasDerivAt (fun t => (if h : bc₀ i = false ∧ bc₁ i = false then c ⟨i, h⟩ else 0) *
          Real.exp (-modePhase μ i t)) (0 - μ i u * ((if h : bc₀ i = false ∧ bc₁ i = false then c ⟨i, h⟩ else 0) *
          Real.exp (-modePhase μ i u))) u
        have hd := (hasDerivAt_exp_neg_modePhase hμ i u).const_mul
          (if h : bc₀ i = false ∧ bc₁ i = false then c ⟨i, h⟩ else 0)
        have heq : (if h : bc₀ i = false ∧ bc₁ i = false then c ⟨i, h⟩ else 0) *
            (Real.exp (-modePhase μ i u) * -μ i u) =
            0 - μ i u * ((if h : bc₀ i = false ∧ bc₁ i = false then c ⟨i, h⟩ else 0) *
              Real.exp (-modePhase μ i u)) := by ring
        rwa [heq] at hd,
      ⟨fun i hi => by simp [hi], fun i hi => by simp [hi]⟩⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ψ := Subtype.ext <| funext fun i => funext fun u => by
    dsimp only
    rw [sol_zero_eq_exp_neg hμ ψ.2.1 i u]
    by_cases h : bc₀ i = false ∧ bc₁ i = false
    · rw [dif_pos h]
    · rw [dif_neg h, zero_mul]
      have h0 : ψ.1 i 0 = 0 := by
        cases h0b : bc₀ i with
        | true => exact ψ.2.2.1 i h0b
        | false =>
          cases h1b : bc₁ i with
          | false => exact absurd ⟨h0b, h1b⟩ h
          | true =>
            have hL := ψ.2.2.2 i h1b
            rw [sol_zero_eq_exp_neg hμ ψ.2.1 i L] at hL
            exact (mul_eq_zero.mp hL).resolve_right (Real.exp_ne_zero _)
      rw [h0, zero_mul]
  right_inv c := funext fun ⟨i, hi⟩ => by
    simp [dif_pos hi, modePhase_zero]

/-- Explicit linear isomorphism identifying `ker(D_L^*)` with modes `{i | bc₀ i = true ∧ bc₁ i = true}`. -/
def apsAdjointKernelEquiv {n : ℕ} {μ : Fin n → ℝ → ℝ} (hμ : ∀ i, Continuous (μ i))
    (bc₀ bc₁ : Fin n → Bool) (L : ℝ) :
    apsAdjointKernelSubspace μ bc₀ bc₁ L ≃ₗ[ℝ] ({ i : Fin n // bc₀ i = true ∧ bc₁ i = true } → ℝ) where
  toFun φ i := φ.1 i.1 0
  invFun d :=
    ⟨fun i u => (if h : bc₀ i = true ∧ bc₁ i = true then d ⟨i, h⟩ else 0) * Real.exp (modePhase μ i u),
     ⟨fun i u => by
        change HasDerivAt (fun t => (if h : bc₀ i = true ∧ bc₁ i = true then d ⟨i, h⟩ else 0) *
          Real.exp (modePhase μ i t)) (μ i u * ((if h : bc₀ i = true ∧ bc₁ i = true then d ⟨i, h⟩ else 0) *
          Real.exp (modePhase μ i u)) - 0) u
        have hd := (hasDerivAt_exp_modePhase hμ i u).const_mul
          (if h : bc₀ i = true ∧ bc₁ i = true then d ⟨i, h⟩ else 0)
        have heq : (if h : bc₀ i = true ∧ bc₁ i = true then d ⟨i, h⟩ else 0) *
            (Real.exp (modePhase μ i u) * μ i u) =
            μ i u * ((if h : bc₀ i = true ∧ bc₁ i = true then d ⟨i, h⟩ else 0) *
              Real.exp (modePhase μ i u)) - 0 := by ring
        rwa [heq] at hd,
      ⟨fun i hi => by
         have hf : bc₀ i = false := by cases h : bc₀ i <;> simp_all
         simp [hf],
       fun i hi => by
         have hf : bc₁ i = false := by cases h : bc₁ i <;> simp_all
         simp [hf]⟩⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| funext fun i => funext fun u => by
    dsimp only
    rw [adjSol_zero_eq_exp_pos hμ φ.2.1 i u]
    by_cases h : bc₀ i = true ∧ bc₁ i = true
    · rw [dif_pos h]
    · rw [dif_neg h, zero_mul]
      have h0 : φ.1 i 0 = 0 := by
        cases h0b : bc₀ i with
        | false => exact φ.2.2.1 i (by simp [h0b])
        | true =>
          cases h1b : bc₁ i with
          | true => exact absurd ⟨h0b, h1b⟩ h
          | false =>
            have hL := φ.2.2.2 i (by simp [h1b])
            rw [adjSol_zero_eq_exp_pos hμ φ.2.1 i L] at hL
            exact (mul_eq_zero.mp hL).resolve_right (Real.exp_ne_zero _)
      rw [h0, zero_mul]
  right_inv d := funext fun ⟨i, hi⟩ => by
    simp [dif_pos hi, modePhase_zero]

/-- Exact dimension of `ker(D_L)` under global APS boundary conditions `(bc₀, bc₁)`. -/
theorem finrank_apsKernel {n : ℕ} {μ : Fin n → ℝ → ℝ} (hμ : ∀ i, Continuous (μ i))
    (bc₀ bc₁ : Fin n → Bool) (L : ℝ) :
    Module.finrank ℝ (apsKernelSubspace μ bc₀ bc₁ L) =
      (Finset.univ.filter (fun i : Fin n => bc₀ i = false ∧ bc₁ i = false)).card := by
  rw [LinearEquiv.finrank_eq (apsKernelEquiv hμ bc₀ bc₁ L), Module.finrank_pi,
    Fintype.card_subtype]

/-- Exact dimension of `ker(D_L^*)` under adjoint APS boundary conditions. -/
theorem finrank_apsAdjointKernel {n : ℕ} {μ : Fin n → ℝ → ℝ} (hμ : ∀ i, Continuous (μ i))
    (bc₀ bc₁ : Fin n → Bool) (L : ℝ) :
    Module.finrank ℝ (apsAdjointKernelSubspace μ bc₀ bc₁ L) =
      (Finset.univ.filter (fun i : Fin n => bc₀ i = true ∧ bc₁ i = true)).card := by
  rw [LinearEquiv.finrank_eq (apsAdjointKernelEquiv hμ bc₀ bc₁ L), Module.finrank_pi,
    Fintype.card_subtype]

/-! ## Part 3: Exact Fredholm Solvability (Variation of Parameters) -/

/-- **Fredholm Alternative for the Cylinder APS Boundary-Value Problem:**
For every continuous right-hand side `f : Fin n → ℝ → ℝ`, the boundary-value problem
`(∂_u + A(u)) ψ = f` with boundary conditions `(bc₀, bc₁)` admits a `C¹` solution `ψ` if and only
if `f` is `L²([0, L])`-orthogonal to every element of `ker(D_L^*)`. -/
theorem cylinder_aps_fredholm_solvability {n : ℕ} {μ f : Fin n → ℝ → ℝ}
    (hμ : ∀ i, Continuous (μ i)) (hf : ∀ i, Continuous (f i))
    (bc₀ bc₁ : Fin n → Bool) (L : ℝ) :
    (∃ ψ, IsCylinderSol μ ψ f ∧ SatisfiesBC bc₀ bc₁ L ψ) ↔
    (∀ φ ∈ apsAdjointKernelSubspace μ bc₀ bc₁ L,
      ∑ i : Fin n, ∫ u in (0 : ℝ)..L, f i u * φ i u = 0) := by
  constructor
  · rintro ⟨ψ, hψ, hbcψ⟩ φ hφ
    have hgreen := cylinder_green_vanishes_of_bc L hψ hφ.1 hbcψ hφ.2 hf (fun _ => continuous_const)
    simpa using hgreen
  · intro horth
    have hexp_cont : ∀ i, Continuous (fun s => f i s * Real.exp (modePhase μ i s)) := fun i =>
      (hf i).mul (Real.continuous_exp.comp
        (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_modePhase hμ i u).continuousAt))
    let anchor : Fin n → ℝ := fun i => if bc₀ i = false ∧ bc₁ i = true then L else 0
    let ψ : Fin n → ℝ → ℝ := fun i u =>
      Real.exp (-modePhase μ i u) * ∫ s in anchor i..u, f i s * Real.exp (modePhase μ i s)
    refine ⟨ψ, fun i u => ?_, ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · have hint : HasDerivAt (fun t => ∫ s in anchor i..t, f i s * Real.exp (modePhase μ i s))
          (f i u * Real.exp (modePhase μ i u)) u :=
        intervalIntegral.integral_hasDerivAt_right
          ((hexp_cont i).intervalIntegrable (anchor i) u)
          ((hexp_cont i).stronglyMeasurableAtFilter volume (nhds u))
          (hexp_cont i).continuousAt
      have hprod := (hasDerivAt_exp_neg_modePhase hμ i u).mul hint
      have hcancel : Real.exp (-modePhase μ i u) * Real.exp (modePhase μ i u) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have heq : Real.exp (-modePhase μ i u) * -μ i u *
            (∫ s in anchor i..u, f i s * Real.exp (modePhase μ i s)) +
            Real.exp (-modePhase μ i u) * (f i u * Real.exp (modePhase μ i u)) =
          f i u - μ i u * ψ i u := by
        dsimp only [ψ]
        calc Real.exp (-modePhase μ i u) * -μ i u *
              (∫ s in anchor i..u, f i s * Real.exp (modePhase μ i s)) +
              Real.exp (-modePhase μ i u) * (f i u * Real.exp (modePhase μ i u))
            = f i u * (Real.exp (-modePhase μ i u) * Real.exp (modePhase μ i u)) -
              μ i u * (Real.exp (-modePhase μ i u) * ∫ s in anchor i..u, f i s * Real.exp (modePhase μ i s)) := by ring
          _ = f i u - μ i u * (Real.exp (-modePhase μ i u) * ∫ s in anchor i..u, f i s * Real.exp (modePhase μ i s)) := by
              rw [hcancel, mul_one]
      rwa [heq] at hprod
    · have ha : anchor i = 0 := by simp [anchor, hi]
      simp [ψ, ha]
    · cases h0 : bc₀ i with
      | false =>
        have ha : anchor i = L := by simp [anchor, h0, hi]
        simp [ψ, ha]
      | true =>
        have ha : anchor i = 0 := by simp [anchor, h0]
        let d : { j : Fin n // bc₀ j = true ∧ bc₁ j = true } → ℝ :=
          fun j => if j.1 = i then 1 else 0
        let φ := (apsAdjointKernelEquiv hμ bc₀ bc₁ L).symm d
        have hzero := horth φ.1 φ.2
        have hsum_single : ∑ j : Fin n, ∫ u in (0 : ℝ)..L, f j u * φ.1 j u =
            ∫ u in (0 : ℝ)..L, f i u * Real.exp (modePhase μ i u) := by
          rw [Finset.sum_eq_single i]
          · congr 1; funext u; simp [φ, apsAdjointKernelEquiv, d, h0, hi]
          · intro j _ hji
            have hφj : ∀ u, f j u * φ.1 j u = 0 := fun u => by
              simp [φ, apsAdjointKernelEquiv, d, hji]
            simp [hφj]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hsum_single] at hzero
        simp [ψ, ha, hzero]

/-! ## Part 4: Exact Fredholm Index Formulas and Spectral-Flow / APS Identities -/

/-- Exact analytic Fredholm index `dim ker(D_L) - dim ker(D_L^*)` of the cylinder APS operator. -/
def apsFredholmIndex {n : ℕ} (μ : Fin n → ℝ → ℝ) (bc₀ bc₁ : Fin n → Bool) (L : ℝ) : ℤ :=
  (Module.finrank ℝ (apsKernelSubspace μ bc₀ bc₁ L) : ℤ) -
  (Module.finrank ℝ (apsAdjointKernelSubspace μ bc₀ bc₁ L) : ℤ)

/-- **Cylinder Spectral-Flow APS Index Theorem:**
For `D_L = ∂_u + A(u)` with `P_{≥ 0}(A_0) ψ(0) = 0` and `P_{< 0}(A_1) ψ(L) = 0`, the exact
Fredholm index equals the spectral flow `SF(A_0, A_1) = ξ(A_1) - ξ(A_0)`. -/
theorem cylinder_spectralFlow_aps_index {n : ℕ} {μ : Fin n → ℝ → ℝ} (hμ : ∀ i, Continuous (μ i))
    (L : ℝ) :
    let bc₀ : Fin n → Bool := fun i => decide (0 ≤ μ i 0)
    let bc₁ : Fin n → Bool := fun i => decide (μ i L < 0)
    apsFredholmIndex μ bc₀ bc₁ L = spectralFlow (fun i => μ i 0) (fun i => μ i L) ∧
    ((apsFredholmIndex μ bc₀ bc₁ L : ℤ) : ℝ) =
      finiteXi (fun i => μ i L) - finiteXi (fun i => μ i 0) := by
  intro bc₀ bc₁
  have h1 : apsFredholmIndex μ bc₀ bc₁ L = spectralFlow (fun i => μ i 0) (fun i => μ i L) := by
    unfold apsFredholmIndex spectralFlow
    rw [finrank_apsKernel hμ, finrank_apsAdjointKernel hμ]
    have hker : Finset.univ.filter (fun i : Fin n => bc₀ i = false ∧ bc₁ i = false) =
        Finset.univ.filter (fun i : Fin n => μ i 0 < 0 ∧ 0 ≤ μ i L) := by
      ext i; simp [bc₀, bc₁]
    have hcoker : Finset.univ.filter (fun i : Fin n => bc₀ i = true ∧ bc₁ i = true) =
        Finset.univ.filter (fun i : Fin n => 0 ≤ μ i 0 ∧ μ i L < 0) := by
      ext i; simp [bc₀, bc₁]
    rw [hker, hcoker]
  refine ⟨h1, ?_⟩
  rw [h1, ← finiteXi_sub_eq_spectralFlow]

/-- **Cylinder Symmetric APS Index Theorem:**
For `D_L = ∂_u + A(u)` with `P_{≥ 0}(A_0) ψ(0) = 0` at `u = 0` and `P_{≥ 0}(-A_1) ψ(L) = 0`
(i.e. `P_{≤ 0}(A_1) ψ(L) = 0`) at `u = L`, the exact Fredholm index equals
`-(ξ(A_0) + ξ(-A_1))`. -/
theorem cylinder_symmetric_aps_index {n : ℕ} {μ : Fin n → ℝ → ℝ} (hμ : ∀ i, Continuous (μ i))
    (L : ℝ) :
    let bc₀ : Fin n → Bool := fun i => decide (0 ≤ μ i 0)
    let bc₁ : Fin n → Bool := fun i => decide (μ i L ≤ 0)
    ((apsFredholmIndex μ bc₀ bc₁ L : ℤ) : ℝ) =
      -(finiteXi (fun i => μ i 0) + finiteXi (fun i => -(μ i L))) := by
  intro bc₀ bc₁
  unfold apsFredholmIndex
  rw [finrank_apsKernel hμ, finrank_apsAdjointKernel hμ, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib, finiteXi_eq_sum_singleModeXi, finiteXi_eq_sum_singleModeXi,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [singleModeXi_eq, singleModeXi_eq]
  by_cases h0 : 0 ≤ μ i 0 <;> by_cases h1 : μ i L ≤ 0
  · simp [bc₀, bc₁, h0, h1, neg_nonneg.mpr h1]; norm_num
  · have h1gt : 0 < μ i L := lt_of_not_ge h1
    simp [bc₀, bc₁, h0, h1, not_le_of_gt (neg_neg_of_pos h1gt)]
  · have h0lt : μ i 0 < 0 := lt_of_not_ge h0
    simp [bc₀, bc₁, h0, h1, neg_nonneg.mpr h1]
  · have h0lt : μ i 0 < 0 := lt_of_not_ge h0
    have h1gt : 0 < μ i L := lt_of_not_ge h1
    simp [bc₀, bc₁, h0, h1, not_le_of_gt (neg_neg_of_pos h1gt)]; norm_num

/-- **Constant-Spectrum Cylinder APS Index:**
For `D_L = ∂_u + A` on `[0, L] × M` with constant spectrum `lam : Fin n → ℝ`:
- Under spectral-flow BCs (`P_{≥ 0}` at `0`, `P_{< 0}` at `L`): `ker = 0`, `coker = 0`, `ind = 0`.
- Under symmetric APS BCs (`P_{≥ 0}(A)` at `0`, `P_{≥ 0}(-A)` at `L`): `ker = 0`,
  `dim ker(D_L^*) = h(A)`, and `ind(D_L) = -h(A) = -(ξ(A) + ξ(-A))`. -/
theorem cylinder_constant_aps_index {n : ℕ} (lam : Fin n → ℝ) (L : ℝ) :
    let μ : Fin n → ℝ → ℝ := fun i _ => lam i
    (Module.finrank ℝ (apsKernelSubspace μ (fun i => decide (0 ≤ lam i)) (fun i => decide (lam i < 0)) L) = 0 ∧
     Module.finrank ℝ (apsAdjointKernelSubspace μ (fun i => decide (0 ≤ lam i)) (fun i => decide (lam i < 0)) L) = 0 ∧
     apsFredholmIndex μ (fun i => decide (0 ≤ lam i)) (fun i => decide (lam i < 0)) L = 0) ∧
    (Module.finrank ℝ (apsKernelSubspace μ (fun i => decide (0 ≤ lam i)) (fun i => decide (lam i ≤ 0)) L) = 0 ∧
     Module.finrank ℝ (apsAdjointKernelSubspace μ (fun i => decide (0 ≤ lam i)) (fun i => decide (lam i ≤ 0)) L) =
       finiteZeroDim lam ∧
     apsFredholmIndex μ (fun i => decide (0 ≤ lam i)) (fun i => decide (lam i ≤ 0)) L =
       -(finiteZeroDim lam : ℤ)) := by
  intro μ
  have hμ : ∀ i, Continuous (μ i) := fun _ => continuous_const
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [finrank_apsKernel hμ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; simp
  · rw [finrank_apsAdjointKernel hμ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; simp
  · unfold apsFredholmIndex
    rw [finrank_apsKernel hμ, finrank_apsAdjointKernel hμ]
    have h1 : (Finset.univ.filter (fun i : Fin n => decide (0 ≤ lam i) = false ∧ decide (lam i < 0) = false)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; simp
    have h2 : (Finset.univ.filter (fun i : Fin n => decide (0 ≤ lam i) = true ∧ decide (lam i < 0) = true)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; simp
    rw [h1, h2]; norm_num
  · rw [finrank_apsKernel hμ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; simp only [decide_eq_false_iff_not, not_and, not_not]; intro h1; linarith
  · rw [finrank_apsAdjointKernel hμ]
    unfold finiteZeroDim
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨le_of_eq h.symm, le_of_eq h⟩⟩
  · unfold apsFredholmIndex
    rw [finrank_apsKernel hμ, finrank_apsAdjointKernel hμ]
    have h1 : (Finset.univ.filter (fun i : Fin n => decide (0 ≤ lam i) = false ∧ decide (lam i ≤ 0) = false)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; simp only [decide_eq_false_iff_not, not_and, not_not]; intro h1; linarith
    have h2 : (Finset.univ.filter (fun i : Fin n => decide (0 ≤ lam i) = true ∧ decide (lam i ≤ 0) = true)) =
        Finset.univ.filter (fun i : Fin n => lam i = 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨le_of_eq h.symm, le_of_eq h⟩⟩
    rw [h1, h2]; unfold finiteZeroDim; simp

/-- Non-vacuous analytic witnesses on `[0, 1]`:
1. Single crossing mode `μ(u) = 2u - 1` (`-1 → +1`) has `dim ker = 1`, `dim coker = 0`, `ind = 1`.
2. Constant zero mode `μ(u) = 0` under symmetric APS BCs has `dim ker = 0`, `dim coker = 1`, `ind = -1`. -/
theorem cylinder_aps_witnesses :
    (let μ : Fin 1 → ℝ → ℝ := fun _ u => 2 * u - 1
     Module.finrank ℝ (apsKernelSubspace μ (fun i => decide (0 ≤ μ i 0)) (fun i => decide (μ i 1 < 0)) 1) = 1 ∧
     Module.finrank ℝ (apsAdjointKernelSubspace μ (fun i => decide (0 ≤ μ i 0)) (fun i => decide (μ i 1 < 0)) 1) = 0 ∧
     apsFredholmIndex μ (fun i => decide (0 ≤ μ i 0)) (fun i => decide (μ i 1 < 0)) 1 = 1) ∧
    (let μ0 : Fin 1 → ℝ → ℝ := fun _ _ => 0
     Module.finrank ℝ (apsKernelSubspace μ0 (fun i => decide (0 ≤ μ0 i 0)) (fun i => decide (μ0 i 1 ≤ 0)) 1) = 0 ∧
     Module.finrank ℝ (apsAdjointKernelSubspace μ0 (fun i => decide (0 ≤ μ0 i 0)) (fun i => decide (μ0 i 1 ≤ 0)) 1) = 1 ∧
     apsFredholmIndex μ0 (fun i => decide (0 ≤ μ0 i 0)) (fun i => decide (μ0 i 1 ≤ 0)) 1 = -1) := by
  constructor
  · intro μ
    have hμ : ∀ i : Fin 1, Continuous (μ i) := fun _ => by fun_prop
    have hk : Module.finrank ℝ (apsKernelSubspace μ (fun i => decide (0 ≤ μ i 0)) (fun i => decide (μ i 1 < 0)) 1) = 1 := by
      rw [finrank_apsKernel hμ]; simp [μ]
    have hc : Module.finrank ℝ (apsAdjointKernelSubspace μ (fun i => decide (0 ≤ μ i 0)) (fun i => decide (μ i 1 < 0)) 1) = 0 := by
      rw [finrank_apsAdjointKernel hμ]; simp [μ]
    exact ⟨hk, hc, by unfold apsFredholmIndex; rw [hk, hc]; norm_num⟩
  · intro μ0
    have h := (cylinder_constant_aps_index (fun _ : Fin 1 => (0 : ℝ)) 1).2
    simpa [μ0, finiteZeroDim] using h

end

end SymmetryPhysics.Topology.DiracEta.APSBordismEta
