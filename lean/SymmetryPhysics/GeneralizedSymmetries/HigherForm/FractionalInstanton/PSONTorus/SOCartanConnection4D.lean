/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.PSONTorus.SpinBlockLift

/-!
# General `𝔰𝔬(M)` Cartan Connections, `Spin(M)` Cocycles, and 4D Curvature Integrals on `T⁴`

This module provides the unified smooth connection and 4D Lebesgue curvature-integral framework on
`T⁴ = ℝ⁴ / ℤ⁴` shared by all four orthogonal families (`SO(3)`, `SO(2k + 1)`, `PSO(4k + 2)`,
`PSO(4k)`) and the untwisted `Spin(M)` normalization witnesses:

1. **Smooth `𝔰𝔬(M)` Cartan Potential & Full Yang–Mills Curvature:** For any antisymmetric block
   fluxes `Φ : Fin m → Fin 4 → Fin 4 → ℝ` (`2m ≤ M`), defines `soCartanPotential hM Φ ν x ∈ 𝔰𝔬(M)`
   and proves via Mathlib `deriv` that the full non-abelian curvature
   `F_{μν}(x) = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]` equals `-∑_a Φ_a(μ, ν) J_a`.
2. **Smooth `SO(M)` & Clifford `CompactSpin M` Transition Functions:** Constructs `Ω_μ(x) ∈ SO(M)`
   and its Clifford double-cover lift `Ω̃_μ(x) ∈ CompactSpin M` (`spinCoverHom M Ω̃_μ(x) = Ω_μ(x)`),
   proving the exact gauge transformation law
   `A_ν(x + e_μ) = Ω_μ(x) A_ν(x) Ω_μ(x)⁻¹ - (∂_ν Ω_μ(x)) Ω_μ(x)⁻¹` and exact cocycle identities
   in both `SO(M)` and `CompactSpin M`.
3. **4D Lebesgue Instanton Integrals & Bilinear Levi-Civita Pairing:** Defines `so3InstantonIntegral`
   (`1 / (128 π²)`) and `soInstantonIntegral` (`1 / (64 π²)`), and proves the bilinear contraction
   `∑ ε_{μνρσ} n₁_{μν} n₂_{ρσ} = 4 · intersectionPairing t4Form B₁ B₂`.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton

open Matrix Real MeasureTheory SymmetryPhysics.CompactLie.Spin
open SymmetryPhysics.GeneralizedSymmetries.GKKSAnomaly4D
open scoped Matrix BigOperators Real

noncomputable section

/-! ### 1. Real Coordinate Derivative & General Cartan `T⁴` Connections -/

/-- Entrywise directional coordinate derivative `(∂_μ M(x))_{ij} = d/dt|_{t=0} M(x + t e_μ)_{ij}`
for real matrix-valued functions on `ℝ⁴`. -/
def coordDerivReal {M : ℕ} (f : (Fin 4 → ℝ) → Matrix (Fin M) (Fin M) ℝ) (μ : Fin 4)
    (x : Fin 4 → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  fun i j => deriv (fun t : ℝ => f (Function.update x μ (x μ + t)) i j) 0

private lemma sum_update_shift_real (a : Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) (t : ℝ) :
    (∑ ρ : Fin 4, a ρ * Function.update x μ (x μ + t) ρ) =
      (∑ ρ : Fin 4, a ρ * x ρ) + a μ * t := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun ρ : Fin 4 => a ρ * Function.update x μ (x μ + t) ρ) (Finset.mem_univ μ)
  have h2 := Finset.add_sum_erase Finset.univ (fun ρ : Fin 4 => a ρ * x ρ) (Finset.mem_univ μ)
  have hrest : ∑ ρ ∈ Finset.univ.erase μ, a ρ * Function.update x μ (x μ + t) ρ =
      ∑ ρ ∈ Finset.univ.erase μ, a ρ * x ρ := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hρ)]
  rw [← h1, ← h2, hrest, Function.update_self]; ring

private lemma hasDerivAt_linear_real (c₀ c₁ : ℝ) :
    HasDerivAt (fun t : ℝ => c₀ + c₁ * t) c₁ 0 := by
  simpa [mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul c₁).const_add c₀

/-- Linear Cartan `𝔰𝔬(M)` gauge potential on `ℝ⁴`:
`A_ν(x) = -(1 / 2) ∑_a (∑_ρ Φ_a(ρ, ν) x_ρ) J_a ∈ 𝔰𝔬(M)`. -/
def soCartanPotential {m M : ℕ} (hM : 2 * m ≤ M) (Φ : Fin m → Fin 4 → Fin 4 → ℝ)
    (ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  -(1 / 2 : ℝ) • soCartanElem hM (fun a => ∑ ρ : Fin 4, Φ a ρ ν * x ρ)

/-- Full non-abelian real Yang–Mills curvature `F_{μν}(x) = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]`. -/
def soCartanCurvature {m M : ℕ} (hM : 2 * m ≤ M) (Φ : Fin m → Fin 4 → Fin 4 → ℝ)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  coordDerivReal (soCartanPotential hM Φ ν) μ x -
    coordDerivReal (soCartanPotential hM Φ μ) ν x +
    (soCartanPotential hM Φ μ x * soCartanPotential hM Φ ν x -
      soCartanPotential hM Φ ν x * soCartanPotential hM Φ μ x)

/-- Smooth `SO(M)` transition matrix `Ω_μ(x) = exp((1 / 2) ∑_a (∑_ρ Φ_a(μ, ρ) x_ρ) J_a)`. -/
def soCartanTransition {m M : ℕ} (hM : 2 * m ≤ M) (Φ : Fin m → Fin 4 → Fin 4 → ℝ)
    (μ : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  NormedSpace.exp (soCartanElem hM (fun a => (1 / 2 : ℝ) * ∑ ρ : Fin 4, Φ a μ ρ * x ρ))

/-- Explicit inverse transition matrix `Ω_μ(x)⁻¹ = exp(-(1 / 2) ∑_a (∑_ρ Φ_a(μ, ρ) x_ρ) J_a)`. -/
def soCartanTransitionInv {m M : ℕ} (hM : 2 * m ≤ M) (Φ : Fin m → Fin 4 → Fin 4 → ℝ)
    (μ : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  NormedSpace.exp (soCartanElem hM (fun a => -(1 / 2 : ℝ) * ∑ ρ : Fin 4, Φ a μ ρ * x ρ))

/-- Explicit Clifford `CompactSpin M` lift of `soCartanTransition hM Φ μ x`. -/
def soCartanSpinTransition {m M : ℕ} (hM : 2 * m ≤ M) (Φ : Fin m → Fin 4 → Fin 4 → ℝ)
    (μ : Fin 4) (x : Fin 4 → ℝ) : CompactSpin M :=
  spinBlockRot hM (fun a => (1 / 2 : ℝ) * ∑ ρ : Fin 4, Φ a μ ρ * x ρ)

theorem soCartanPotential_skew {m M : ℕ} (hM : 2 * m ≤ M) (Φ : Fin m → Fin 4 → Fin 4 → ℝ)
    (ν : Fin 4) (x : Fin 4 → ℝ) :
    (soCartanPotential hM Φ ν x)ᵀ = -soCartanPotential hM Φ ν x := by
  unfold soCartanPotential
  rw [Matrix.transpose_smul, soCartanElem_transpose, smul_neg]

theorem soCartanPotential_coordDerivReal {m M : ℕ} (hM : 2 * m ≤ M)
    (Φ : Fin m → Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    coordDerivReal (soCartanPotential hM Φ ν) μ x =
      -(1 / 2 : ℝ) • soCartanElem hM (fun a => Φ a μ ν) := by
  ext i j
  unfold coordDerivReal soCartanPotential
  have hfn : (fun t : ℝ =>
      (-(1 / 2 : ℝ) • soCartanElem hM
        (fun a => ∑ ρ : Fin 4, Φ a ρ ν * Function.update x μ (x μ + t) ρ)) i j) =
      fun t : ℝ =>
        ((-(1 / 2 : ℝ) • soCartanElem hM (fun a => ∑ ρ : Fin 4, Φ a ρ ν * x ρ)) i j) +
        ((-(1 / 2 : ℝ) • soCartanElem hM (fun a => Φ a μ ν)) i j) * t := by
    funext t
    simp only [Matrix.smul_apply, smul_eq_mul, soCartanElem_eq_mkBlockDiag, mkBlockDiag]
    by_cases hi : i.1 / 2 < m
    · rw [dif_pos hi, dif_pos hi, dif_pos hi]
      by_cases hdiv : j.1 / 2 = i.1 / 2
      · rw [if_pos hdiv, if_pos hdiv, if_pos hdiv]
        simp only [sum_update_shift_real]; ring
      · rw [if_neg hdiv, if_neg hdiv, if_neg hdiv]; ring
    · rw [dif_neg hi, dif_neg hi, dif_neg hi]; split_ifs <;> ring
  rw [hfn, (hasDerivAt_linear_real _ _).deriv]

/-- **Constant Non-Abelian `𝔰𝔬(M)` Yang–Mills Curvature:**
`F_{μν}(x) = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν] = -∑_a Φ_a(μ, ν) J_a`. -/
theorem soCartanCurvature_eq_const {m M : ℕ} (hM : 2 * m ≤ M)
    (Φ : Fin m → Fin 4 → Fin 4 → ℝ) (hskew : ∀ a μ ν, Φ a ν μ = -Φ a μ ν)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    soCartanCurvature hM Φ μ ν x = -soCartanElem hM (fun a => Φ a μ ν) := by
  unfold soCartanCurvature
  rw [soCartanPotential_coordDerivReal, soCartanPotential_coordDerivReal]
  have hcomm : soCartanPotential hM Φ μ x * soCartanPotential hM Φ ν x -
      soCartanPotential hM Φ ν x * soCartanPotential hM Φ μ x = 0 := by
    unfold soCartanPotential
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      soCartanElem_commute, sub_self]
  rw [hcomm, add_zero]
  have hneg : soCartanElem hM (fun a => Φ a ν μ) = -soCartanElem hM (fun a => Φ a μ ν) := by
    rw [soCartanElem_eq_mkBlockDiag, soCartanElem_eq_mkBlockDiag, mkBlockDiag_neg, neg_zero]
    congr 1; funext a; rw [hskew, neg_smul]
  rw [hneg, smul_neg, sub_neg_eq_add, ← add_smul]
  norm_num

lemma soCartanTransition_eq_rot {m M : ℕ} (hM : 2 * m ≤ M) (Φ : Fin m → Fin 4 → Fin 4 → ℝ)
    (μ : Fin 4) (x : Fin 4 → ℝ) :
    soCartanTransition hM Φ μ x =
      soBlockRot hM (fun a => (1 / 2 : ℝ) * ∑ ρ : Fin 4, Φ a μ ρ * x ρ) :=
  exp_soCartanElem hM _

lemma soCartanTransitionInv_eq_rot {m M : ℕ} (hM : 2 * m ≤ M) (Φ : Fin m → Fin 4 → Fin 4 → ℝ)
    (μ : Fin 4) (x : Fin 4 → ℝ) :
    soCartanTransitionInv hM Φ μ x =
      soBlockRot hM (-(fun a => (1 / 2 : ℝ) * ∑ ρ : Fin 4, Φ a μ ρ * x ρ)) := by
  unfold soCartanTransitionInv
  rw [exp_soCartanElem]
  congr 1; funext a; simp

theorem soCartanTransition_mem_SO {m M : ℕ} (hM : 2 * m ≤ M) (Φ : Fin m → Fin 4 → Fin 4 → ℝ)
    (μ : Fin 4) (x : Fin 4 → ℝ) :
    (soCartanTransition hM Φ μ x)ᵀ * soCartanTransition hM Φ μ x = 1 ∧
    (soCartanTransition hM Φ μ x).det = 1 :=
  exp_soCartanElem_mem_SO hM _

theorem soCartanTransition_mul_inv {m M : ℕ} (hM : 2 * m ≤ M) (Φ : Fin m → Fin 4 → Fin 4 → ℝ)
    (μ : Fin 4) (x : Fin 4 → ℝ) :
    soCartanTransition hM Φ μ x * soCartanTransitionInv hM Φ μ x = 1 := by
  rw [soCartanTransition_eq_rot, soCartanTransitionInv_eq_rot, soBlockRot_mul_neg]

private lemma deriv_so2Rot_entry (c₀ c₁ : ℝ) (p q : Fin 2) :
    deriv (fun t : ℝ => so2Rot (c₀ + c₁ * t) p q) 0 = ((c₁ • so2Gen) * so2Rot c₀) p q := by
  have hlin := hasDerivAt_linear_real c₀ c₁
  fin_cases p <;> fin_cases q <;>
    simp only [so2Rot, so2Gen, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  · have hd := (Real.hasDerivAt_cos (c₀ + c₁ * 0)).comp 0 hlin
    simpa [Function.comp_def, mul_comm] using hd.deriv
  · have hd := ((Real.hasDerivAt_sin (c₀ + c₁ * 0)).comp 0 hlin).neg
    simpa [Function.comp_def, mul_comm] using hd.deriv
  · have hd := (Real.hasDerivAt_sin (c₀ + c₁ * 0)).comp 0 hlin
    simpa [Function.comp_def, mul_comm] using hd.deriv
  · have hd := (Real.hasDerivAt_cos (c₀ + c₁ * 0)).comp 0 hlin
    simpa [Function.comp_def, mul_comm] using hd.deriv

/-- Exact derivative of the `SO(M)` transition matrix:
`∂_ν Ω_μ(x) = ((1 / 2) ∑_a Φ_a(μ, ν) J_a) · Ω_μ(x)`. -/
theorem soCartanTransition_coordDerivReal {m M : ℕ} (hM : 2 * m ≤ M)
    (Φ : Fin m → Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    coordDerivReal (soCartanTransition hM Φ μ) ν x =
      ((1 / 2 : ℝ) • soCartanElem hM (fun a => Φ a μ ν)) * soCartanTransition hM Φ μ x := by
  let θ0 : Fin m → ℝ := fun a => (1 / 2 : ℝ) * ∑ ρ : Fin 4, Φ a μ ρ * x ρ
  let dθ : Fin m → ℝ := fun a => (1 / 2 : ℝ) * Φ a μ ν
  have hRHS : ((1 / 2 : ℝ) • soCartanElem hM (fun a => Φ a μ ν)) * soCartanTransition hM Φ μ x =
      mkBlockDiag hM 0 (fun a => (dθ a • so2Gen) * so2Rot (θ0 a)) := by
    rw [soCartanTransition_eq_rot, soCartanElem_eq_mkBlockDiag, mkBlockDiag_smul, mul_zero]
    unfold soBlockRot
    rw [mkBlockDiag_mul, zero_mul]
    congr 1; funext a; dsimp [dθ, θ0]; rw [smul_smul]
  rw [hRHS]
  ext i j
  unfold coordDerivReal
  have hfn : (fun t : ℝ => soCartanTransition hM Φ μ (Function.update x ν (x ν + t)) i j) =
      fun t : ℝ => soBlockRot hM (fun a => θ0 a + dθ a * t) i j := by
    funext t; rw [soCartanTransition_eq_rot]
    congr 2; funext a; rw [sum_update_shift_real]; dsimp [θ0, dθ]; ring
  rw [hfn]
  unfold soBlockRot mkBlockDiag
  by_cases hi : i.1 / 2 < m
  · rw [dif_pos hi]; simp only [dif_pos hi]
    by_cases hdiv : j.1 / 2 = i.1 / 2
    · rw [if_pos hdiv]; simp only [if_pos hdiv]
      exact deriv_so2Rot_entry (θ0 ⟨i.1 / 2, hi⟩) (dθ ⟨i.1 / 2, hi⟩) _ _
    · simp only [if_neg hdiv, deriv_const]
  · simp only [dif_neg hi, deriv_const]; split_ifs <;> rfl

/-- **Exact Real `SO(M)` Gauge-Transformation Law on `T⁴`:**
`A_ν(x + e_μ) = Ω_μ(x) A_ν(x) Ω_μ(x)⁻¹ - (∂_ν Ω_μ(x)) Ω_μ(x)⁻¹`. -/
theorem soCartanPotential_gauge_transform {m M : ℕ} (hM : 2 * m ≤ M)
    (Φ : Fin m → Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    soCartanPotential hM Φ ν (shiftCoord x μ) =
      soCartanTransition hM Φ μ x * soCartanPotential hM Φ ν x * soCartanTransitionInv hM Φ μ x -
        coordDerivReal (soCartanTransition hM Φ μ) ν x * soCartanTransitionInv hM Φ μ x := by
  have hcomm :
      soCartanTransition hM Φ μ x * soCartanPotential hM Φ ν x * soCartanTransitionInv hM Φ μ x =
        soCartanPotential hM Φ ν x := by
    unfold soCartanPotential
    rw [Matrix.mul_smul, Matrix.smul_mul, soCartanTransition_eq_rot,
      soBlockRot_commute_soCartanElem, Matrix.mul_assoc, ← soCartanTransition_eq_rot,
      soCartanTransition_mul_inv, mul_one]
  rw [hcomm, soCartanTransition_coordDerivReal, Matrix.mul_assoc, soCartanTransition_mul_inv,
    mul_one]
  unfold soCartanPotential shiftCoord
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, soCartanElem_eq_mkBlockDiag,
    mkBlockDiag]
  by_cases hi : i.1 / 2 < m
  · rw [dif_pos hi, dif_pos hi, dif_pos hi]
    by_cases hdiv : j.1 / 2 = i.1 / 2
    · rw [if_pos hdiv, if_pos hdiv, if_pos hdiv]
      simp only [sum_update_shift_real]; ring
    · rw [if_neg hdiv, if_neg hdiv, if_neg hdiv]; ring
  · rw [dif_neg hi, dif_neg hi, dif_neg hi]; split_ifs <;> ring

/-- **Exact `SO(M)` Cocycle Identity on `T⁴`:**
`Ω_μ(x + e_ν) Ω_ν(x) = soBlockRot hM (fun a => Φ a μ ν) * (Ω_ν(x + e_μ) Ω_μ(x))`. -/
theorem soCartanTransition_cocycle {m M : ℕ} (hM : 2 * m ≤ M)
    (Φ : Fin m → Fin 4 → Fin 4 → ℝ) (hskew : ∀ a μ ν, Φ a ν μ = -Φ a μ ν)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    soCartanTransition hM Φ μ (shiftCoord x ν) * soCartanTransition hM Φ ν x =
      soBlockRot hM (fun a => Φ a μ ν) *
        (soCartanTransition hM Φ ν (shiftCoord x μ) * soCartanTransition hM Φ μ x) := by
  simp_rw [soCartanTransition_eq_rot, ← soBlockRot_add]
  congr 1; funext a
  unfold shiftCoord
  simp only [Pi.add_apply, sum_update_shift_real, hskew a μ ν]; ring

/-- Exact Clifford double-cover projection of the `CompactSpin M` transition function. -/
theorem spinCoverHom_soCartanSpinTransition {m M : ℕ} (hM : 2 * m ≤ M)
    (Φ : Fin m → Fin 4 → Fin 4 → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    (spinCoverHom M (soCartanSpinTransition hM Φ μ x)).1.1 = soCartanTransition hM Φ μ x := by
  rw [soCartanTransition_eq_rot]; exact spinCoverHom_spinBlockRot hM _

/-- **Exact Clifford `CompactSpin M` Twisted Cocycle Identity on `T⁴`:**
`Ω̃_μ(x + e_ν) Ω̃_ν(x) = spinBlockRot hM (fun a => Φ a μ ν) * (Ω̃_ν(x + e_μ) Ω̃_μ(x))`. -/
theorem soCartanSpinTransition_cocycle {m M : ℕ} (hM : 2 * m ≤ M)
    (Φ : Fin m → Fin 4 → Fin 4 → ℝ) (hskew : ∀ a μ ν, Φ a ν μ = -Φ a μ ν)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    soCartanSpinTransition hM Φ μ (shiftCoord x ν) * soCartanSpinTransition hM Φ ν x =
      spinBlockRot hM (fun a => Φ a μ ν) *
        (soCartanSpinTransition hM Φ ν (shiftCoord x μ) * soCartanSpinTransition hM Φ μ x) := by
  unfold soCartanSpinTransition
  rw [← spinBlockRot_add, ← spinBlockRot_add, ← spinBlockRot_add]
  congr 1; funext a
  unfold shiftCoord
  simp only [Pi.add_apply, sum_update_shift_real, hskew a μ ν]; ring

theorem soCartanCurvature_trace_mul {m M : ℕ} (hM : 2 * m ≤ M)
    (Φ : Fin m → Fin 4 → Fin 4 → ℝ) (hskew : ∀ a μ ν, Φ a ν μ = -Φ a μ ν)
    (μ ν ρ σ : Fin 4) (x : Fin 4 → ℝ) :
    Matrix.trace (soCartanCurvature hM Φ μ ν x * soCartanCurvature hM Φ ρ σ x) =
      -2 * ∑ a : Fin m, Φ a μ ν * Φ a ρ σ := by
  rw [soCartanCurvature_eq_const hM Φ hskew, soCartanCurvature_eq_const hM Φ hskew, neg_mul_neg]
  exact soCartanElem_trace_mul hM _ _

/-! ### 2. 4D Lebesgue Instanton Integrals, Bilinear Pairing, and Elementary Fluxes -/

/-- Exact 4D `SO(3)` (`B_1`) Chern–Weil Lebesgue integral over `[0, 1]⁴`:
`Q_{SO(3)}(F) = (1 / (128 π²)) ∫_{[0,1]⁴} ∑_{μνρσ} ε_{μνρσ} Tr_vec(F_{μν} F_{ρσ}) d⁴x`. -/
def so3InstantonIntegral (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / (128 * π ^ 2)) *
    ∫ x in unitCube4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) * Matrix.trace (F x μ ν * F x ρ σ)

/-- Exact 4D `SO(M)` / `PSO(M)` (`B_k`, `D_n`, `M ≥ 4`) Chern–Weil Lebesgue integral over `[0, 1]⁴`:
`Q_{SO}(F) = (1 / (64 π²)) ∫_{[0,1]⁴} ∑_{μνρσ} ε_{μνρσ} Tr_vec(F_{μν} F_{ρσ}) d⁴x`. -/
def soInstantonIntegral {M : ℕ} (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  (1 / (64 * π ^ 2)) *
    ∫ x in unitCube4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) * Matrix.trace (F x μ ν * F x ρ σ)

/-- Bilinear 4D Levi-Civita contraction of two antisymmetric `'t Hooft` flux tensors on `T⁴`:
`∑_{μνρσ} ε_{μνρσ} n₁_{μν} n₂_{ρσ} = 4 · (B₁ᵀ Q_{T⁴} B₂)`. -/
theorem sum_leviCivita4_skew_bilin (n₁ n₂ : THooftFluxTensor) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      leviCivita4 μ ν ρ σ * n₁.val μ ν * n₂.val ρ σ =
      4 * intersectionPairing t4Form (fluxVecOfTensor n₁) (fluxVecOfTensor n₂) := by
  let nSum : THooftFluxTensor :=
    ⟨fun μ ν => n₁.val μ ν + n₂.val μ ν, fun μ ν => by rw [n₁.skew, n₂.skew]; ring⟩
  have hvec : fluxVecOfTensor nSum = fluxVecOfTensor n₁ + fluxVecOfTensor n₂ := by
    ext i; fin_cases i <;> rfl
  have hPsum := pontryaginSquareLift_t4Form_fluxVecOfTensor nSum
  have hP1 := pontryaginSquareLift_t4Form_fluxVecOfTensor n₁
  have hP2 := pontryaginSquareLift_t4Form_fluxVecOfTensor n₂
  have hPadd := pontryaginSquareLift_add t4Form_isSymm (fluxVecOfTensor n₁) (fluxVecOfTensor n₂)
  rw [hvec] at hPsum
  have hS := sum_leviCivita4_skew nSum.val nSum.skew
  have hS1 := sum_leviCivita4_skew n₁.val n₁.skew
  have hS2 := sum_leviCivita4_skew n₂.val n₂.skew
  have hsymm :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν ρ σ * n₂.val μ ν * n₁.val ρ σ) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν ρ σ * n₁.val μ ν * n₂.val ρ σ := by
    have hperm : ∀ μ ν ρ σ : Fin 4, leviCivita4 μ ν ρ σ = leviCivita4 ρ σ μ ν := by decide
    calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν ρ σ * n₂.val μ ν * n₁.val ρ σ)
        = ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
            leviCivita4 p.1 p.2 q.1 q.2 * n₂.val p.1 p.2 * n₁.val q.1 q.2 := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ q : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4,
            leviCivita4 q.1 q.2 p.1 p.2 * n₁.val q.1 q.2 * n₂.val p.1 p.2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
            rw [hperm p.1 p.2 q.1 q.2]; ring
      _ = _ := by simp only [Fintype.sum_prod_type]
  have hexp :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν ρ σ * nSum.val μ ν * nSum.val ρ σ) =
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν ρ σ * n₁.val μ ν * n₁.val ρ σ) +
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν ρ σ * n₂.val μ ν * n₂.val ρ σ) +
      2 * (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν ρ σ * n₁.val μ ν * n₂.val ρ σ) := by
    have hpt : ∀ μ ν ρ σ : Fin 4,
        leviCivita4 μ ν ρ σ * nSum.val μ ν * nSum.val ρ σ =
          leviCivita4 μ ν ρ σ * n₁.val μ ν * n₁.val ρ σ +
          leviCivita4 μ ν ρ σ * n₂.val μ ν * n₂.val ρ σ +
          leviCivita4 μ ν ρ σ * n₁.val μ ν * n₂.val ρ σ +
          leviCivita4 μ ν ρ σ * n₂.val μ ν * n₁.val ρ σ := fun μ ν ρ σ => by dsimp [nSum]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [hsymm]; ring
  linarith

/-- Elementary `(0, 1)`-plane flux tensor (`n₀₁ = 1`, all other independent components `0`). -/
def e01FluxTensor : THooftFluxTensor where
  val
    | 0, 1 => 1
    | 1, 0 => -1
    | _, _ => 0
  skew := by decide

/-- Elementary `(2, 3)`-plane flux tensor (`n₂₃ = 1`, all other independent components `0`). -/
def e23FluxTensor : THooftFluxTensor where
  val
    | 2, 3 => 1
    | 3, 2 => -1
    | _, _ => 0
  skew := by decide

/-- Helper: 4D Lebesgue integral of `∑ ε_{μνρσ} Tr(F_{μν} F_{ρσ})` over `[0, 1]⁴` for any
single-flux Cartan connection satisfying `∑_a Φ_a(μ, ν) Φ_a(ρ, σ) = C · n_{μν} n_{ρσ}`. -/
lemma soCartanCurvature_integral_singleFlux {m M : ℕ} (hM : 2 * m ≤ M)
    (Φ : Fin m → Fin 4 → Fin 4 → ℝ) (hskew : ∀ a μ ν, Φ a ν μ = -Φ a μ ν)
    (n : THooftFluxTensor) (C : ℝ)
    (hblk : ∀ μ ν r σ : Fin 4,
      (∑ a : Fin m, Φ a μ ν * Φ a r σ) = C * (n.val μ ν : ℝ) * (n.val r σ : ℝ)) :
    (∫ x in unitCube4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν r σ : ℝ) *
          Matrix.trace (soCartanCurvature hM Φ μ ν x * soCartanCurvature hM Φ r σ x)) =
      -(8 * C) * (pontryaginSquareLift t4Form (fluxVecOfTensor n) : ℝ) := by
  have hconst : ∀ x : Fin 4 → ℝ,
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν r σ : ℝ) *
          Matrix.trace (soCartanCurvature hM Φ μ ν x * soCartanCurvature hM Φ r σ x)) =
      -(2 * C) * ((4 * pontryaginSquareLift t4Form (fluxVecOfTensor n) : ℤ) : ℝ) := by
    intro x
    simp_rw [soCartanCurvature_trace_mul hM Φ hskew, hblk]
    have hfac : ∀ μ ν r σ : Fin 4,
        (leviCivita4 μ ν r σ : ℝ) * (-2 * (C * (n.val μ ν : ℝ) * (n.val r σ : ℝ))) =
          -(2 * C) * ((leviCivita4 μ ν r σ * n.val μ ν * n.val r σ : ℤ) : ℝ) := fun μ ν r σ => by
      push_cast; ring
    simp_rw [hfac, ← Finset.mul_sum]
    congr 1
    exact_mod_cast (by
      rw [sum_leviCivita4_skew n.val n.skew, pontryaginSquareLift_t4Form_fluxVecOfTensor]; ring :
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν r σ * n.val μ ν * n.val r σ =
      4 * pontryaginSquareLift t4Form (fluxVecOfTensor n))
  simp_rw [hconst]; rw [setIntegral_const_unitCube4]; push_cast; ring

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
