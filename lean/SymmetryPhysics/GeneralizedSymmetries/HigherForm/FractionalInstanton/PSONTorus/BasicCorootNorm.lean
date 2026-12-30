/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Gauge.Solitons.BPSTInstanton4D
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.PSONTorus.SOCartanConnection4D

/-!
# Basic-Coroot Instanton Normalizations & Independent Unit-Instanton Anchors

This module certifies the exact `1 / (128 π²)` vs. `1 / (64 π²)` instanton normalization constants
of `SO(3)` (`B_1`) and `SO(M)` / `PSO(M)` (`B_k`, `D_n`, `M ≥ 4`) from first principles:

1. **Basic-Coroot Trace Normalization & Factor-of-2 Jump:** Proves
   `Tr_vec((2 J₀)²) = -8` for `SO(3)` (`B_1`) and `Tr_vec((J₀ - J₁)²) = -4` for `SO(M)` (`M ≥ 4`).
2. **Independent `SO(3)` Anchor via 4D Euclidean BPST 1-Instanton (`ℝ⁴`):** Embeds
   `BPSTInstanton4D.bpstF ρ` into `3 × 3` adjoint matrices `𝔰𝔬(3)` (`[T_a, T_b] = ∑ ε_{abc} T_c`,
   `T₂ = J₀`) and proves `(1 / (128 π²)) ∫_{ℝ⁴} ∑ ε Tr(F_{μν} F_{ρσ}) = -1` (and `+1` for the
   BPST anti-instanton).
3. **Untwisted Basic-Coroot `Spin(M)` Bundles on `T⁴`:** Proves trivial `CompactSpin M` cocycle `1`
   and exact 4D Lebesgue integral `-𝒫(B)` (`-2` at `t4UnitFluxTensor`, reflecting Spin parity on
   `T⁴`) for both `Spin(3)` (`H_α = 2 J₀`) and `Spin(M)` (`M ≥ 4`, `H_α = J₀ - J₁`).
4. **Exact `-1` Untwisted `Spin(M)` (`M ≥ 6`, e.g. `Spin(6)`, `Spin(7)`) Unit Instanton on `T⁴`:**
   Constructs the explicit 3-block bundle `(n⁽⁰⁾, n⁽¹⁾, n⁽²⁾) = (e₀₁, e₂₃, -(e₀₁ + e₂₃))` with
   trivial `CompactSpin M` cocycle `1` and exact 4D Lebesgue integral `-1` over `[0, 1]⁴`.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton

open Matrix Real MeasureTheory SymmetryPhysics.CompactLie.Spin
open SymmetryPhysics.GeneralizedSymmetries.GKKSAnomaly4D
open SymmetryPhysics.Gauge.BPSTInstanton4D
open scoped Matrix BigOperators Real

noncomputable section

/-! ### 1. Basic-Coroot Trace Jump (`B_1` vs. `B_k` / `D_n`) -/

/-- Minimal `Spin(3)` (`B_1`) basic coroot `H_α = 2 J₀ ∈ 𝔰𝔬(3)`. -/
def so3BasicCorootMat : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ) • soBlockGen (by omega : 2 * 1 ≤ 3) 0

/-- Long-root basic coroot `H_α = J₀ - J₁ ∈ 𝔰𝔬(M)` for `M ≥ 4` (`2 ≤ m`, `2m ≤ M`). -/
def longBasicCorootMat {m M : ℕ} (hM : 2 * m ≤ M) (hm : 2 ≤ m) : Matrix (Fin M) (Fin M) ℝ :=
  soBlockGen hM ⟨0, by omega⟩ - soBlockGen hM ⟨1, by omega⟩

/-- Exact vector-representation trace jump: `Tr_vec((2 J₀)²) = -8` vs. `Tr_vec((J₀ - J₁)²) = -4`. -/
theorem basicCorootMat_trace_sq_jump {m M : ℕ} (hM : 2 * m ≤ M) (hm : 2 ≤ m) :
    Matrix.trace (so3BasicCorootMat * so3BasicCorootMat) = -8 ∧
    Matrix.trace (longBasicCorootMat hM hm * longBasicCorootMat hM hm) = -4 := by
  constructor
  · unfold so3BasicCorootMat
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      soBlockGen_trace_mul, if_pos rfl]
    simp only [smul_eq_mul]; norm_num
  · let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hne : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hcart : longBasicCorootMat hM hm =
        soCartanElem hM (fun a => if a.1 = 0 then 1 else if a.1 = 1 then -1 else 0) := by
      unfold longBasicCorootMat soCartanElem
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)]
      have hrest : ∑ a ∈ (Finset.univ.erase i0).erase i1,
          (if a.1 = 0 then (1 : ℝ) else if a.1 = 1 then -1 else 0) • soBlockGen hM a = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have ha1 : a.1 ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
        have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
        simp [ha0, ha1]
      rw [hrest, add_zero]; simp [i0, i1, sub_eq_add_neg]
    rw [hcart, soCartanElem_trace_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)]
    have hrest : ∑ a ∈ (Finset.univ.erase i0).erase i1,
        (if a.1 = 0 then (1 : ℝ) else if a.1 = 1 then -1 else 0) *
        (if a.1 = 0 then (1 : ℝ) else if a.1 = 1 then -1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have ha1 : a.1 ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
      simp [ha0, ha1]
    rw [hrest, add_zero]; simp [i0, i1]; norm_num

/-! ### 2. Independent `SO(3)` Normalization Anchor via 4D Euclidean BPST 1-Instanton -/

/-- Standard `3 × 3` adjoint generators `T_a ∈ 𝔰𝔬(3)` (`(T_a)_{ij} = -ε_{aij}`) satisfying
`[T_a, T_b] = ∑ ε_{abc} T_c`, `Tr(T_a T_b) = -2 δ_{ab}`, and `T₂ = J₀`. -/
def so3AdjGen (a : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => -eps3 a i j

theorem so3AdjGen_properties (a b : Fin 3) :
    so3AdjGen 2 = soBlockGen (by omega : 2 * 1 ≤ 3) 0 ∧
    Matrix.trace (so3AdjGen a * so3AdjGen b) = (if a = b then -2 else 0) ∧
    so3AdjGen a * so3AdjGen b - so3AdjGen b * so3AdjGen a =
      ∑ c : Fin 3, eps3 a b c • so3AdjGen c := by
  have heps3 : ∀ x y z : Fin 3, eps3Int x y z =
      if (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 0) ∨ (x = 2 ∧ y = 0 ∧ z = 1) then 1
      else if (x = 0 ∧ y = 2 ∧ z = 1) ∨ (x = 2 ∧ y = 1 ∧ z = 0) ∨ (x = 1 ∧ y = 0 ∧ z = 2) then -1
      else 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [so3AdjGen, soBlockGen, mkBlockDiag, so2Gen, eps3, heps3]
  · fin_cases a <;> fin_cases b <;>
      simp [so3AdjGen, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
        eps3, heps3] <;> norm_num
  · ext i j
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
      simp [so3AdjGen, Matrix.mul_apply, eps3, heps3]

/-- `3 × 3` adjoint-represented `𝔰𝔬(3)` curvature of the 4D Euclidean BPST 1-instanton /
1-anti-instanton (`sd = true` / `sd = false`). -/
def bpstSO3Curvature (sd : Bool) (ρ : ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ a : Fin 3, ymCurvature (bpstPotential sd ρ) a μ ν x • so3AdjGen a

/-- **Independent `SO(3)` Normalization Anchor via 4D Euclidean BPST 1-Instanton:**
With `1 / (128 π²)`, the `3 × 3` adjoint-represented BPST 1-instanton (`sd = true`) has exact 4D
Lebesgue integral **`-1`** on `ℝ⁴`, and the BPST 1-anti-instanton (`sd = false`) has exact
integral **`+1`**. -/
theorem bpstSO3_instanton_integral {ρ : ℝ} (hρ : 0 < ρ) :
    (1 / (128 * π ^ 2)) *
      ∫ x : Fin 4 → ℝ,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν r σ : ℝ) *
            Matrix.trace (bpstSO3Curvature true ρ μ ν x * bpstSO3Curvature true ρ r σ x) = -1 ∧
    (1 / (128 * π ^ 2)) *
      ∫ x : Fin 4 → ℝ,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν r σ : ℝ) *
            Matrix.trace (bpstSO3Curvature false ρ μ ν x * bpstSO3Curvature false ρ r σ x) = 1 := by
  have heps : ∀ μ ν r σ : Fin 4, (leviCivita4 μ ν r σ : ℝ) = eps4 μ ν r σ := fun μ ν r σ => by
    have hZ : leviCivita4 μ ν r σ = eps4Int μ ν r σ := by revert μ ν r σ; decide
    unfold eps4; rw [hZ]
  have hpt : ∀ (sd : Bool) (x : Fin 4 → ℝ),
      (1 / (128 * π ^ 2)) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν r σ : ℝ) *
            Matrix.trace (bpstSO3Curvature sd ρ μ ν x * bpstSO3Curvature sd ρ r σ x)) =
      -topChargeDensity (fun a μ ν => ymCurvature (bpstPotential sd ρ) a μ ν x) := by
    intro sd x
    have htr : ∀ μ ν r σ : Fin 4,
        Matrix.trace (bpstSO3Curvature sd ρ μ ν x * bpstSO3Curvature sd ρ r σ x) =
          -2 * ∑ a : Fin 3,
            ymCurvature (bpstPotential sd ρ) a μ ν x * ymCurvature (bpstPotential sd ρ) a r σ x := by
      intro μ ν r σ
      unfold bpstSO3Curvature
      rw [Finset.sum_mul, Matrix.trace_sum]
      have h1 : ∀ a : Fin 3,
          Matrix.trace ((ymCurvature (bpstPotential sd ρ) a μ ν x • so3AdjGen a) *
            ∑ b : Fin 3, ymCurvature (bpstPotential sd ρ) b r σ x • so3AdjGen b) =
          -2 * (ymCurvature (bpstPotential sd ρ) a μ ν x * ymCurvature (bpstPotential sd ρ) a r σ x) := by
        intro a
        rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single a]
        · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
            (so3AdjGen_properties a a).2.1, if_pos rfl]
          simp only [smul_eq_mul]; ring
        · intro b _ hb
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
            (so3AdjGen_properties a b).2.1, if_neg (Ne.symm hb)]
          simp
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp_rw [h1, ← Finset.mul_sum]
    simp_rw [htr, heps]
    unfold topChargeDensity hodgeStar2
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    have hswap :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
          1 / (128 * π ^ 2) * (eps4 μ ν r σ *
            (-2 * ∑ a : Fin 3, ymCurvature (bpstPotential sd ρ) a μ ν x *
              ymCurvature (bpstPotential sd ρ) a r σ x))) =
        ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
          -(1 / 32 / π ^ 2 * (ymCurvature (bpstPotential sd ρ) a μ ν x *
            (1 / 2 * (eps4 μ ν r σ * ymCurvature (bpstPotential sd ρ) a r σ x)))) := by
      have hinner : ∀ μ ν r σ : Fin 4,
          1 / (128 * π ^ 2) * (eps4 μ ν r σ *
            (-2 * ∑ a : Fin 3, ymCurvature (bpstPotential sd ρ) a μ ν x *
              ymCurvature (bpstPotential sd ρ) a r σ x)) =
          ∑ a : Fin 3, -(1 / 32 / π ^ 2 * (ymCurvature (bpstPotential sd ρ) a μ ν x *
            (1 / 2 * (eps4 μ ν r σ * ymCurvature (bpstPotential sd ρ) a r σ x)))) := by
        intro μ ν r σ; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_; ring
      simp_rw [hinner]
      conv_lhs => arg 2; ext μ; arg 2; ext ν; arg 2; ext r; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext μ; arg 2; ext ν; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext μ; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    have hLHS :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
          1 / (128 * π ^ 2) * (eps4 μ ν r σ *
            (-2 * ∑ a : Fin 3, ymCurvature (bpstPotential sd ρ) a μ ν x *
              ymCurvature (bpstPotential sd ρ) a r σ x))) =
        (∑ x_1 : Fin 4, ∑ x_2 : Fin 4, ∑ x_3 : Fin 4, ∑ x_4 : Fin 4, ∑ i : Fin 3,
          1 / (128 * π ^ 2) * (eps4 x_1 x_2 x_3 x_4 *
            (-2 * (ymCurvature (bpstPotential sd ρ) i x_1 x_2 x *
              ymCurvature (bpstPotential sd ρ) i x_3 x_4 x)))) := by
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun σ _ => ?_
      simp only [Finset.mul_sum]
    rw [← hLHS, hswap, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [Finset.sum_neg_distrib]
  constructor
  · rw [← MeasureTheory.integral_const_mul]
    simp_rw [hpt true, MeasureTheory.integral_neg]
    have hq := bpst_topCharge_eq hρ
    change -(∫ x : Fin 4 → ℝ, topChargeDensity (fun a μ ν => bpstF ρ a μ ν x)) = -1
    rw [hq]
  · rw [← MeasureTheory.integral_const_mul]
    simp_rw [hpt false, MeasureTheory.integral_neg]
    have hq := bpstAnti_topCharge_eq hρ
    change -(∫ x : Fin 4 → ℝ, topChargeDensity (fun a μ ν => bpstAntiF ρ a μ ν x)) = 1
    rw [hq]; norm_num

/-! ### 3. Untwisted Basic-Coroot `Spin(M)` Bundles & Exact `-1` Unit Instanton on `T⁴` -/

/-- **Untwisted Basic-Coroot `Spin(3)` Bundle on `T⁴`:** Flux `Φ₀ = 4π n` (along `H_α = 2 J₀`)
has trivial `CompactSpin 3` cocycle `1` and exact 4D Lebesgue integral `-𝒫(B)` (`-2` at
`t4UnitFluxTensor`, reflecting Spin parity on `T⁴`). -/
theorem untwisted_spin3_basicCoroot_integral (n : THooftFluxTensor) :
    let Φ : Fin 1 → Fin 4 → Fin 4 → ℝ := fun _ μ ν => 4 * π * (n.val μ ν : ℝ)
    (∀ μ ν x,
      soCartanSpinTransition (by omega : 2 * 1 ≤ 3) Φ μ (shiftCoord x ν) *
        soCartanSpinTransition (by omega : 2 * 1 ≤ 3) Φ ν x =
      soCartanSpinTransition (by omega : 2 * 1 ≤ 3) Φ ν (shiftCoord x μ) *
        soCartanSpinTransition (by omega : 2 * 1 ≤ 3) Φ μ x) ∧
    so3InstantonIntegral (fun x μ ν => soCartanCurvature (by omega : 2 * 1 ≤ 3) Φ μ ν x) =
      -(pontryaginSquareLift t4Form (fluxVecOfTensor n) : ℝ) := by
  intro Φ
  have hskew : ∀ a μ ν, Φ a ν μ = -Φ a μ ν := fun _ μ ν => by
    dsimp [Φ]; rw [n.skew]; push_cast; ring
  constructor
  · intro μ ν x
    rw [soCartanSpinTransition_cocycle (by omega : 2 * 1 ≤ 3) Φ hskew]
    have hfn : (fun a : Fin 1 => Φ a μ ν) = fun _ => 2 * π * ((2 * n.val μ ν : ℤ) : ℝ) := by
      funext a; dsimp [Φ]; push_cast; ring
    rw [hfn, spinBlockRot_two_pi_int_eq_one_of_even (by omega) (by omega) _
      ⟨n.val μ ν, by simp; ring⟩, one_mul]
  · unfold so3InstantonIntegral
    have hconst : ∀ x : Fin 4 → ℝ,
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν r σ : ℝ) *
            Matrix.trace (soCartanCurvature (by omega : 2 * 1 ≤ 3) Φ μ ν x *
              soCartanCurvature (by omega : 2 * 1 ≤ 3) Φ r σ x)) =
        -(32 * π ^ 2) *
          ((8 * (n.val 0 1 * n.val 2 3 - n.val 0 2 * n.val 1 3 + n.val 0 3 * n.val 1 2) : ℤ) : ℝ) := by
      intro x
      simp_rw [soCartanCurvature_trace_mul (by omega : 2 * 1 ≤ 3) Φ hskew, Fin.sum_univ_one]
      have hfac : ∀ μ ν r σ : Fin 4,
          (leviCivita4 μ ν r σ : ℝ) * (-2 * (Φ 0 μ ν * Φ 0 r σ)) =
            -(32 * π ^ 2) * ((leviCivita4 μ ν r σ * n.val μ ν * n.val r σ : ℤ) : ℝ) := fun μ ν r σ => by
        dsimp [Φ]; push_cast; ring
      simp_rw [hfac, ← Finset.mul_sum]
      congr 1; exact_mod_cast sum_leviCivita4_skew n.val n.skew
    simp_rw [hconst]; rw [setIntegral_const_unitCube4, pontryaginSquareLift_t4Form_fluxVecOfTensor]
    have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
    push_cast; field_simp [hpi]; ring

/-- **Untwisted Long-Coroot `Spin(M)` Bundle on `T⁴` (`M ≥ 4`):** Flux `Φ₀ = 2π n`, `Φ₁ = -2π n`
(along `H_α = J₀ - J₁`) has trivial `CompactSpin M` cocycle `1` and exact 4D Lebesgue integral
`-𝒫(B)` (`-2` at `t4UnitFluxTensor`). -/
theorem untwisted_spinLong_basicCoroot_integral {m M : ℕ} (hM : 2 * m ≤ M) (hm : 2 ≤ m)
    (n : THooftFluxTensor) :
    let Φ : Fin m → Fin 4 → Fin 4 → ℝ := fun a μ ν =>
      if a.1 = 0 then 2 * π * (n.val μ ν : ℝ)
      else if a.1 = 1 then -(2 * π * (n.val μ ν : ℝ))
      else 0
    (∀ μ ν x,
      soCartanSpinTransition hM Φ μ (shiftCoord x ν) * soCartanSpinTransition hM Φ ν x =
        soCartanSpinTransition hM Φ ν (shiftCoord x μ) * soCartanSpinTransition hM Φ μ x) ∧
    soInstantonIntegral (fun x μ ν => soCartanCurvature hM Φ μ ν x) =
      -(pontryaginSquareLift t4Form (fluxVecOfTensor n) : ℝ) := by
  intro Φ
  have hskew : ∀ a μ ν, Φ a ν μ = -Φ a μ ν := fun a μ ν => by
    dsimp [Φ]; split_ifs <;> first | (rw [n.skew]; push_cast; ring) | ring
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  constructor
  · intro μ ν x
    rw [soCartanSpinTransition_cocycle hM Φ hskew]
    let k : Fin m → ℤ := fun a => if a.1 = 0 then n.val μ ν else if a.1 = 1 then -n.val μ ν else 0
    have hfn : (fun a : Fin m => Φ a μ ν) = fun a => 2 * π * (k a : ℝ) := by
      funext a; dsimp [Φ, k]; split_ifs <;> push_cast <;> ring
    have hsum : ∑ a : Fin m, k a = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)]
      have hrest : ∑ a ∈ (Finset.univ.erase i0).erase i1, k a = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have ha1 : a.1 ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
        have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
        simp [k, ha0, ha1]
      rw [hrest, add_zero]; simp [k, i0, i1]
    rw [hfn, spinBlockRot_two_pi_int_eq_one_of_even hM (by omega) k ⟨0, by rw [hsum]; ring⟩, one_mul]
  · unfold soInstantonIntegral
    have hconst : ∀ x : Fin 4 → ℝ,
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν r σ : ℝ) *
            Matrix.trace (soCartanCurvature hM Φ μ ν x * soCartanCurvature hM Φ r σ x)) =
        -(16 * π ^ 2) *
          ((8 * (n.val 0 1 * n.val 2 3 - n.val 0 2 * n.val 1 3 + n.val 0 3 * n.val 1 2) : ℤ) : ℝ) := by
      intro x
      simp_rw [soCartanCurvature_trace_mul hM Φ hskew]
      have hsum_blk : ∀ μ ν r σ : Fin 4,
          (∑ a : Fin m, Φ a μ ν * Φ a r σ) = 8 * π ^ 2 * (n.val μ ν : ℝ) * (n.val r σ : ℝ) := by
        intro μ ν r σ
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)]
        have hrest : ∑ a ∈ (Finset.univ.erase i0).erase i1, Φ a μ ν * Φ a r σ = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          have ha1 : a.1 ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
          have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
          simp [Φ, ha0, ha1]
        rw [hrest, add_zero]; simp only [Φ, i0, i1, ↓reduceIte, one_ne_zero]; ring
      simp_rw [hsum_blk]
      have hfac : ∀ μ ν r σ : Fin 4,
          (leviCivita4 μ ν r σ : ℝ) * (-2 * (8 * π ^ 2 * (n.val μ ν : ℝ) * (n.val r σ : ℝ))) =
            -(16 * π ^ 2) * ((leviCivita4 μ ν r σ * n.val μ ν * n.val r σ : ℤ) : ℝ) := fun μ ν r σ => by
        push_cast; ring
      simp_rw [hfac, ← Finset.mul_sum]
      congr 1; exact_mod_cast sum_leviCivita4_skew n.val n.skew
    simp_rw [hconst]; rw [setIntegral_const_unitCube4, pontryaginSquareLift_t4Form_fluxVecOfTensor]
    have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
    push_cast; field_simp [hpi]; ring

/-- **Exact `-1` Untwisted `Spin(M)` (`M ≥ 6`, e.g. `Spin(6)`, `Spin(7)`) Unit Instanton on `T⁴`:**
The 3-block bundle `(n⁽⁰⁾, n⁽¹⁾, n⁽²⁾) = (e₀₁, e₂₃, -(e₀₁ + e₂₃))` has zero total flux (`w₂ = 0`),
trivial `CompactSpin M` cocycle `1`, and exact 4D Lebesgue integral **`-1`** over `[0, 1]⁴`,
directly certifying `1 / (64 π²)` on `T⁴`. -/
theorem untwisted_spin_threeBlock_unit_instanton {m M : ℕ} (hM : 2 * m ≤ M) (hm : 3 ≤ m) :
    let Φ : Fin m → Fin 4 → Fin 4 → ℝ := fun a μ ν =>
      if a.1 = 0 then 2 * π * (e01FluxTensor.val μ ν : ℝ)
      else if a.1 = 1 then 2 * π * (e23FluxTensor.val μ ν : ℝ)
      else if a.1 = 2 then -(2 * π * (t4UnitFluxTensor.val μ ν : ℝ))
      else 0
    (∀ μ ν x,
      soCartanSpinTransition hM Φ μ (shiftCoord x ν) * soCartanSpinTransition hM Φ ν x =
        soCartanSpinTransition hM Φ ν (shiftCoord x μ) * soCartanSpinTransition hM Φ μ x) ∧
    soInstantonIntegral (fun x μ ν => soCartanCurvature hM Φ μ ν x) = -1 := by
  intro Φ
  have hskew : ∀ a μ ν, Φ a ν μ = -Φ a μ ν := fun a μ ν => by
    dsimp [Φ]; split_ifs
    · rw [e01FluxTensor.skew]; push_cast; ring
    · rw [e23FluxTensor.skew]; push_cast; ring
    · rw [t4UnitFluxTensor.skew]; push_cast; ring
    · ring
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  have h10 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h20 : i2 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have h21 : i2 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  constructor
  · intro μ ν x
    rw [soCartanSpinTransition_cocycle hM Φ hskew]
    let k : Fin m → ℤ := fun a =>
      if a.1 = 0 then e01FluxTensor.val μ ν
      else if a.1 = 1 then e23FluxTensor.val μ ν
      else if a.1 = 2 then -t4UnitFluxTensor.val μ ν
      else 0
    have hfn : (fun a : Fin m => Φ a μ ν) = fun a => 2 * π * (k a : ℝ) := by
      funext a; dsimp [Φ, k]; split_ifs <;> push_cast <;> ring
    have hsum : ∑ a : Fin m, k a = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i1⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h21, Finset.mem_erase.mpr ⟨h20, Finset.mem_univ i2⟩⟩)]
      have hrest : ∑ a ∈ ((Finset.univ.erase i0).erase i1).erase i2, k a = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have ha2 : a.1 ≠ 2 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
        have ha1 : a.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
        have ha0 : a.1 ≠ 0 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2).1 (Fin.ext h)
        simp [k, ha0, ha1, ha2]
      rw [hrest, add_zero]
      have hadd : ∀ μ' ν' : Fin 4,
          e01FluxTensor.val μ' ν' + e23FluxTensor.val μ' ν' + -t4UnitFluxTensor.val μ' ν' = 0 := by
        decide
      simpa [k, i0, i1, i2, add_assoc] using hadd μ ν
    rw [hfn, spinBlockRot_two_pi_int_eq_one_of_even hM (by omega) k ⟨0, by rw [hsum]; ring⟩, one_mul]
  · unfold soInstantonIntegral
    have hconst : ∀ x : Fin 4 → ℝ,
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν r σ : ℝ) *
            Matrix.trace (soCartanCurvature hM Φ μ ν x * soCartanCurvature hM Φ r σ x)) =
        -(64 * π ^ 2) := by
      intro x
      simp_rw [soCartanCurvature_trace_mul hM Φ hskew]
      have hsum_blk : ∀ μ ν r σ : Fin 4,
          (∑ a : Fin m, Φ a μ ν * Φ a r σ) =
            4 * π ^ 2 * ((e01FluxTensor.val μ ν : ℝ) * (e01FluxTensor.val r σ : ℝ) +
              (e23FluxTensor.val μ ν : ℝ) * (e23FluxTensor.val r σ : ℝ) +
              (t4UnitFluxTensor.val μ ν : ℝ) * (t4UnitFluxTensor.val r σ : ℝ)) := by
        intro μ ν r σ
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i1⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h21, Finset.mem_erase.mpr ⟨h20, Finset.mem_univ i2⟩⟩)]
        have hrest : ∑ a ∈ ((Finset.univ.erase i0).erase i1).erase i2, Φ a μ ν * Φ a r σ = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          have ha2 : a.1 ≠ 2 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
          have ha1 : a.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
          have ha0 : a.1 ≠ 0 := fun h =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2).1 (Fin.ext h)
          simp [Φ, ha0, ha1, ha2]
        rw [hrest, add_zero]
        simp only [Φ, i0, i1, i2, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
          show (2 : ℕ) ≠ 1 by omega]; ring
      simp_rw [hsum_blk]
      have hfac : ∀ μ ν r σ : Fin 4,
          (leviCivita4 μ ν r σ : ℝ) * (-2 * (4 * π ^ 2 *
            ((e01FluxTensor.val μ ν : ℝ) * (e01FluxTensor.val r σ : ℝ) +
             (e23FluxTensor.val μ ν : ℝ) * (e23FluxTensor.val r σ : ℝ) +
             (t4UnitFluxTensor.val μ ν : ℝ) * (t4UnitFluxTensor.val r σ : ℝ)))) =
          -(8 * π ^ 2) *
            ((leviCivita4 μ ν r σ * e01FluxTensor.val μ ν * e01FluxTensor.val r σ : ℤ) : ℝ) +
          -(8 * π ^ 2) *
            ((leviCivita4 μ ν r σ * e23FluxTensor.val μ ν * e23FluxTensor.val r σ : ℤ) : ℝ) +
          -(8 * π ^ 2) *
            ((leviCivita4 μ ν r σ * t4UnitFluxTensor.val μ ν * t4UnitFluxTensor.val r σ : ℤ) : ℝ) := by
        intro μ ν r σ; push_cast; ring
      simp_rw [hfac, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
          ((leviCivita4 μ ν r σ * e01FluxTensor.val μ ν * e01FluxTensor.val r σ : ℤ) : ℝ)) = 0 := by
        exact_mod_cast (by
          rw [sum_leviCivita4_skew e01FluxTensor.val e01FluxTensor.skew]; decide :
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν r σ * e01FluxTensor.val μ ν * e01FluxTensor.val r σ = 0)
      have h2 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
          ((leviCivita4 μ ν r σ * e23FluxTensor.val μ ν * e23FluxTensor.val r σ : ℤ) : ℝ)) = 0 := by
        exact_mod_cast (by
          rw [sum_leviCivita4_skew e23FluxTensor.val e23FluxTensor.skew]; decide :
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν r σ * e23FluxTensor.val μ ν * e23FluxTensor.val r σ = 0)
      have h3 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
          ((leviCivita4 μ ν r σ * t4UnitFluxTensor.val μ ν * t4UnitFluxTensor.val r σ : ℤ) : ℝ)) = 8 := by
        exact_mod_cast (by
          rw [sum_leviCivita4_skew t4UnitFluxTensor.val t4UnitFluxTensor.skew]; decide :
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν r σ * t4UnitFluxTensor.val μ ν * t4UnitFluxTensor.val r σ = 8)
      rw [h1, h2, h3]; ring
    simp_rw [hconst]; rw [setIntegral_const_unitCube4]
    have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
    field_simp [hpi]

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
