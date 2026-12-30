/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.SmoothTorusConnections.SU2ClutchingEmbedding

/-!
# Smooth `SU(N)` Gauge Invariance and Exact Integer Clutching Shifts on `T⁴`

This module proves the two gauge- and bundle-level invariance/shift theorems on `T⁴`:

1. **Smooth `SU(N)` Gauge Transformation Invariance:**
   Applying ANY smooth (`C²`) `SU(N)` gauge transformation `g : ℝ⁴ → SU(N)` preserves the
   pointwise Chern–Weil density `∑ ε_{μνρσ} Tr(F^g_{μν} F^g_{ρσ}) = ∑ ε_{μνρσ} Tr(F_{μν} F_{ρσ})`
   identically, preserves the integrated charge `chernWeilIntegral4D A^g = chernWeilIntegral4D A`,
   and transforms transition functions via `Ω^g_μ(x) = g(x + e_μ) Ω_μ(x) g(x)ᴴ` with the exact
   same `'t Hooft` twisted cocycle `e^{2πi n_{μν}/N}`.
2. **Exact Integer Shift under Smooth `SU(N)` 3-Face Clutching (`k ∈ ℤ`):**
   Using the smooth (`C³`), strictly `ℤ³`-periodic `SU(2)` clutching maps
   `periodicHedgehog k : T³ → SU(2)` with **proved** integer Maurer–Cartan degree `deg(g_k) = k`
   embedded via `SU(2) ↪ SU(N)` (`N ≥ 2`), constructs explicit smooth `C²` clutched connections on
   `T⁴` whose transition functions differ on the `x₀`-face by `U_k(x₁, x₂, x₃) ∈ SU(N)`:
   - The `'t Hooft` twisted cocycle `z_{μν} = e^{2πi n_{μν}/N}` is **identically unchanged**.
   - For every `N ≥ 3`, every `'t Hooft` flux tensor `n`, and every `k : ℤ`:
     `chernWeilIntegral4D (clutchedTHooftPot N (by omega) n k) = psunFracInstanton N t4Form B + k`.
   - For `N = 2` (untwisted `SU(2)` on `T⁴`) and every `k : ℤ`:
     `chernWeilIntegral4D (clutchedSU2Pot k) = k`.
   - Concrete degree-1 witness: shifting a unit-flux `PSU(3)` bundle by `periodicHedgehog 1`
     (`deg = 1`) shifts the 4D Chern–Weil charge from `-2/3` to `+1/3` (`= -2/3 + 1`).

Scope: This proves exact fractional charge invariance for every smooth `C²` connection on a fixed
twisted `'t Hooft` bundle on `T⁴`, plus exact integer shifts for smooth `SU(N)` 3-face clutching
changes via `SU(2) ↪ SU(N)`. Full bundle classification on general 4-manifolds lies outside this
module.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections

open Matrix Complex Real MeasureTheory Set
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open SymmetryPhysics.GeneralizedSymmetries.GKKSAnomaly4D
open SymmetryPhysics.Gauge.ChernSimonsWindingBase
open SymmetryPhysics.Gauge.ChernSimonsLevelQuantization
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise _root_.Topology

noncomputable section

/-! ### 1. Pointwise & Integrated `SU(N)` Gauge Invariance and Cocycle Preservation -/

/-- Smooth `SU(N)` gauge transformation `A^g_ν = g A_ν gᴴ - (∂_ν g) gᴴ`. -/
def suNGaugeTransform {N : ℕ} (g : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ) (ν : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  gaugeTransform4D g (fun y => (g y)ᴴ) A ν x

/-- Gauge-transformed transition functions `Ω^g_μ(x) = g(x + e_μ) Ω_μ(x) g(x)ᴴ`. -/
def gaugeTransformedTransition {N : ℕ} (g : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (Ω : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  g (shiftCoord x μ) * Ω μ x * (g x)ᴴ

private lemma shiftCoord_comm (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    shiftCoord (shiftCoord x μ) ν = shiftCoord (shiftCoord x ν) μ := by
  ext ρ
  by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν
  · subst h1; subst h2; simp [shiftCoord]
  · subst h1; simp [shiftCoord, Function.update_of_ne h2]
  · subst h2; simp [shiftCoord, Function.update_of_ne h1]
  · simp [shiftCoord, Function.update_of_ne h1, Function.update_of_ne h2]

/-- **Exact Pointwise `SU(N)` Gauge Invariance of the 4D Chern–Weil Density:**
For ANY smooth (`C²`) `SU(N)` gauge transformation `g : ℝ⁴ → SU(N)` and ANY `C¹` connection `A`,
`∑ ε_{μνρσ} Tr(F^g_{μν} F^g_{ρσ}) = ∑ ε_{μνρσ} Tr(F_{μν} F_{ρσ})` pointwise everywhere. -/
theorem chernWeilDensity_suNGaugeTransform {N : ℕ}
    {g : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    {A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin 4 → ℝ}
    (hg_su : ∀ y, g y ∈ Matrix.specialUnitaryGroup (Fin N) ℂ)
    (hg_c2 : ContDiff ℝ 2 g) (hA_d : ∀ ν, DifferentiableAt ℝ (A ν) x) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℂ) *
        Matrix.trace (ymCurvature (suNGaugeTransform g A) μ ν x *
          ymCurvature (suNGaugeTransform g A) ρ σ x)) =
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℂ) *
        Matrix.trace (ymCurvature A μ ν x * ymCurvature A ρ σ x) := by
  have hg_inv : ∀ y, g y * (g y)ᴴ = 1 := fun y =>
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp (hg_su y)).1
  have hg_left : (g x)ᴴ * g x = 1 := mul_eq_one_comm.mp (hg_inv x)
  have hgAdj_d : DifferentiableAt ℝ (fun y => (g y)ᴴ) x :=
    ((matAdjCLM4 N).hasFDerivAt.comp x (hg_c2.differentiable (by norm_num) x).hasFDerivAt).differentiableAt
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  unfold suNGaugeTransform
  rw [ymCurvature_gaugeTransform hg_inv hg_c2.contDiffAt hgAdj_d hA_d μ ν,
    ymCurvature_gaugeTransform hg_inv hg_c2.contDiffAt hgAdj_d hA_d ρ σ]
  calc (g x * ymCurvature A μ ν x * (g x)ᴴ * (g x * ymCurvature A ρ σ x * (g x)ᴴ)).trace
      = (g x * (ymCurvature A μ ν x * ((g x)ᴴ * g x) * ymCurvature A ρ σ x) * (g x)ᴴ).trace := by
          simp only [Matrix.mul_assoc]
    _ = (g x * (ymCurvature A μ ν x * ymCurvature A ρ σ x) * (g x)ᴴ).trace := by
          rw [hg_left, Matrix.mul_one]
    _ = ((g x)ᴴ * g x * (ymCurvature A μ ν x * ymCurvature A ρ σ x)).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = (ymCurvature A μ ν x * ymCurvature A ρ σ x).trace := by rw [hg_left, Matrix.one_mul]

/-- Integrated 4D Chern–Weil invariance under any smooth (`C²`) `SU(N)` gauge transformation. -/
theorem chernWeilIntegral4D_suNGaugeTransform {N : ℕ}
    {g : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    {A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hg_su : ∀ y, g y ∈ Matrix.specialUnitaryGroup (Fin N) ℂ)
    (hg_c2 : ContDiff ℝ 2 g) (hA_c2 : ∀ ν, ContDiff ℝ 2 (A ν)) :
    chernWeilIntegral4D (suNGaugeTransform g A) = chernWeilIntegral4D A := by
  have hpt : ∀ x, (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℝ) *
        (Matrix.trace (ymCurvature (suNGaugeTransform g A) μ ν x *
          ymCurvature (suNGaugeTransform g A) ρ σ x)).re) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℝ) *
        (Matrix.trace (ymCurvature A μ ν x * ymCurvature A ρ σ x)).re := fun x => by
    have hC := congrArg Complex.re
      (chernWeilDensity_suNGaugeTransform hg_su hg_c2
        (fun ν => (hA_c2 ν).differentiable (by norm_num) x))
    simpa [Complex.re_sum, Complex.mul_re] using hC
  unfold chernWeilIntegral4D; simp_rw [hpt]

/-- Any `SU(N)` gauge transformation preserves the `'t Hooft` twisted cocycle factor `z_{μν}`
identically. -/
theorem gaugeTransformedTransition_cocycle {N : ℕ}
    {g : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    {Ω : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ} {z : Fin 4 → Fin 4 → ℂ}
    (hg_su : ∀ y, g y ∈ Matrix.specialUnitaryGroup (Fin N) ℂ)
    (hcoc : ∀ μ ν x, Ω μ (shiftCoord x ν) * Ω ν x =
      z μ ν • (Ω ν (shiftCoord x μ) * Ω μ x)) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    gaugeTransformedTransition g Ω μ (shiftCoord x ν) * gaugeTransformedTransition g Ω ν x =
      z μ ν • (gaugeTransformedTransition g Ω ν (shiftCoord x μ) *
        gaugeTransformedTransition g Ω μ x) := by
  have hg_left : ∀ y, (g y)ᴴ * g y = 1 := fun y =>
    mul_eq_one_comm.mp (Matrix.mem_unitaryGroup_iff.mp
      (Matrix.mem_specialUnitaryGroup_iff.mp (hg_su y)).1)
  unfold gaugeTransformedTransition
  calc g (shiftCoord (shiftCoord x ν) μ) * Ω μ (shiftCoord x ν) * (g (shiftCoord x ν))ᴴ *
        (g (shiftCoord x ν) * Ω ν x * (g x)ᴴ)
      = g (shiftCoord (shiftCoord x ν) μ) * Ω μ (shiftCoord x ν) *
          ((g (shiftCoord x ν))ᴴ * g (shiftCoord x ν)) * Ω ν x * (g x)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = g (shiftCoord (shiftCoord x ν) μ) * (Ω μ (shiftCoord x ν) * Ω ν x) * (g x)ᴴ := by
          rw [hg_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = z μ ν • (g (shiftCoord (shiftCoord x μ) ν) * (Ω ν (shiftCoord x μ) * Ω μ x) * (g x)ᴴ) := by
          rw [hcoc μ ν x, shiftCoord_comm x ν μ, Matrix.mul_smul, Matrix.smul_mul]
    _ = z μ ν • (g (shiftCoord (shiftCoord x μ) ν) * Ω ν (shiftCoord x μ) *
          ((g (shiftCoord x μ))ᴴ * g (shiftCoord x μ)) * Ω μ x * (g x)ᴴ) := by
          rw [hg_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-! ### 2. Explicit Clutched Connections and Unchanged `'t Hooft` Twisted Cocycle -/

/-- Clutched smooth `C²` connection on `T⁴` interpolating along `x₀ ∈ [1/4, 3/4]` from
`constTHooftConnection` (`x₀ ≤ 1/4`) to its `U_k`-gauge transform (`x₀ ≥ 3/4`). -/
def clutchedTHooftPot (N : ℕ) (hN : 2 ≤ N) (n : THooftFluxTensor) (k : ℤ) (ν : Fin 4)
    (x : Fin 4 → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (constTHooftConnection (by omega) n).A ν x -
    ((clutchCutoff (x 0) : ℝ) : ℂ) •
      (partialDeriv4 (clutchingMap4D N hN k) ν x * (clutchingMap4D N hN k x)ᴴ)

/-- Clutched `SU(N)` transition functions: `Ω'_0 = U_k · Ω_0` on the `x₀`-face and `Ω'_i = Ω_i`
on the spatial faces `i = 1, 2, 3`. -/
def clutchedTHooftTransition (N : ℕ) (hN : 2 ≤ N) (n : THooftFluxTensor) (k : ℤ) (μ : Fin 4)
    (x : Fin 4 → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  if μ = 0 then clutchingMap4D N hN k x * thooftTransition N n 0 x
  else thooftTransition N n μ x

private lemma clutchingMap4D_periodic {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (τ : Fin 4) (x : Fin 4 → ℝ) :
    clutchingMap4D N hN k (shiftCoord x τ) = clutchingMap4D N hN k x := by
  unfold clutchingMap4D
  refine Fin.cases ?_ (fun i => ?_) τ
  · have htail : Fin.tail (shiftCoord x 0) = Fin.tail x := by
      ext a; simp [Fin.tail, shiftCoord]
    rw [htail]
  · have htail_sh : Fin.tail (shiftCoord x i.succ) =
        Function.update (Fin.tail x) i (Fin.tail x i + 1) := by
      ext a; by_cases h : a = i
      · subst h; simp [Fin.tail, shiftCoord]
      · have : a.succ ≠ i.succ := fun heq => h (Fin.succ_injective _ heq)
        simp [Fin.tail, shiftCoord, Function.update_of_ne this, Function.update_of_ne h]
    rw [htail_sh, periodicHedgehog_periodic]

/-- **Unchanged `'t Hooft` Twisted Cocycle under `SU(N)` 3-Face Clutching (`N ≥ 3`):** -/
theorem clutchedTHooftTransition_cocycle {N : ℕ} (hN : 3 ≤ N) (n : THooftFluxTensor) (k : ℤ) :
    (∀ μ x, clutchedTHooftTransition N (by omega) n k μ x ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) ∧
    (∀ μ ν x,
      clutchedTHooftTransition N (by omega) n k μ (shiftCoord x ν) *
        clutchedTHooftTransition N (by omega) n k ν x =
      Complex.exp (2 * π * I * (n.val μ ν : ℂ) / (N : ℂ)) •
        (clutchedTHooftTransition N (by omega) n k ν (shiftCoord x μ) *
          clutchedTHooftTransition N (by omega) n k μ x)) := by
  have hper := clutchingMap4D_periodic (N := N) (by omega) k
  refine ⟨fun μ x => ?_, fun μ ν x => ?_⟩
  · fin_cases μ
    · simp only [clutchedTHooftTransition]
      exact Submonoid.mul_mem _ (clutchingMap4D_mem_SU (by omega) k x)
        (thooftTransition_mem_SU (by omega) n 0 x)
    · simpa [clutchedTHooftTransition] using thooftTransition_mem_SU (by omega) n 1 x
    · simpa [clutchedTHooftTransition] using thooftTransition_mem_SU (by omega) n 2 x
    · simpa [clutchedTHooftTransition] using thooftTransition_mem_SU (by omega) n 3 x
  · have hcomm : ∀ α y, thooftTransition N n α y * clutchingMap4D N (by omega) k y =
        clutchingMap4D N (by omega) k y * thooftTransition N n α y := fun α y =>
      embedSU2InSUN_comm_thooft hN n α y (periodicHedgehog k (Fin.tail y))
    refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
    · have h00 : n.val 0 0 = 0 := by have := n.skew 0 0; omega
      simp [h00]
    · have hcoc := thooftTransition_cocycle (by omega : 1 ≤ N) n 0 j.succ x
      simp only [clutchedTHooftTransition, ↓reduceIte, Fin.succ_ne_zero, hper]
      rw [Matrix.mul_assoc, hcoc, Matrix.mul_smul, ← Matrix.mul_assoc, ← hper 0 x,
        ← hcomm j.succ (shiftCoord x 0), hper 0 x, Matrix.mul_assoc]
    · have hcoc := thooftTransition_cocycle (by omega : 1 ≤ N) n i.succ 0 x
      simp only [clutchedTHooftTransition, ↓reduceIte, Fin.succ_ne_zero, hper]
      rw [← Matrix.mul_assoc, ← hper 0 x, hcomm i.succ (shiftCoord x 0), hper 0 x,
        Matrix.mul_assoc, hcoc, Matrix.mul_smul, Matrix.mul_assoc]
    · simp only [clutchedTHooftTransition, Fin.succ_ne_zero, ↓reduceIte]
      exact thooftTransition_cocycle (by omega : 1 ≤ N) n i.succ j.succ x

lemma contDiff_clutchedTHooftPot {N : ℕ} (hN : 2 ≤ N) (n : THooftFluxTensor) (k : ℤ) (ν : Fin 4) :
    ContDiff ℝ 2 (clutchedTHooftPot N hN n k ν) := by
  unfold clutchedTHooftPot
  have hU3 : ContDiff ℝ 3 (clutchingMap4D N hN k) := contDiff_clutchingMap4D hN k
  have hpd2 : ContDiff ℝ 2 (partialDeriv4 (clutchingMap4D N hN k) ν) :=
    (ContinuousLinearMap.apply ℝ (Matrix (Fin N) (Fin N) ℂ) (Pi.single ν 1)).contDiff.comp
      (hU3.fderiv_right (by norm_num))
  have hadj2 : ContDiff ℝ 2 (fun x => (clutchingMap4D N hN k x)ᴴ) :=
    (matAdjCLM4 N).contDiff.comp (hU3.of_le (by norm_num))
  have hχ : ContDiff ℝ 2 (fun x : Fin 4 → ℝ => ((clutchCutoff (x 0) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_clutchCutoff.comp (contDiff_apply ℝ ℝ 0))
  exact ((constTHooftConnection (by omega) n).smooth ν).sub
    (hχ.smul (contDiff_mat_mul4 hpd2 hadj2))

/-! ### 3. Exact Integer Shift Theorem under Smooth `SU(N)` 3-Face Clutching -/

private lemma leviCivita4_zero_succ (i j l : Fin 3) :
    leviCivita4 0 i.succ j.succ l.succ = eps3Int i j l := by
  revert i j l; decide

private lemma leviCivita4_zero_eq_zero_of_zero (ν ρ σ : Fin 4)
    (h : ν = 0 ∨ ρ = 0 ∨ σ = 0) : leviCivita4 0 ν ρ σ = 0 := by
  revert ν ρ σ h; decide

/-- Unified exact integer shift theorem for `clutchedTHooftPot N hN n k` (`N ≥ 2`), whenever the
background connection commutes with the `SU(2) ↪ SU(N)` clutching block and its curvature has
vanishing trace against traceless `2 × 2` matrices. -/
theorem chernWeilIntegral4D_clutchedTHooftPot_general {N : ℕ} (hN : 2 ≤ N)
    (n : THooftFluxTensor) (k : ℤ)
    (hcommΩ : ∀ (i : Fin 3) (x : Fin 4 → ℝ) (M : Mat2C),
      thooftTransition N n i.succ x * embedMat2Zero N hN M =
        embedMat2Zero N hN M * thooftTransition N n i.succ x)
    (hcommA : ∀ (ν : Fin 4) (x : Fin 4 → ℝ) (M : Mat2C),
      (constTHooftConnection (by omega) n).A ν x * embedMat2Zero N hN M =
        embedMat2Zero N hN M * (constTHooftConnection (by omega) n).A ν x)
    (htrF : ∀ (ρ σ : Fin 4) (x : Fin 4 → ℝ) (M : Mat2C), M.trace = 0 →
      (embedMat2Zero N hN M * ymCurvature (constTHooftConnection (by omega) n).A ρ σ x).trace = 0) :
    chernWeilIntegral4D (clutchedTHooftPot N hN n k) =
      (psunFracInstanton N t4Form (fluxVecOfTensor n) : ℝ) + (k : ℝ) := by
  let A₀ := (constTHooftConnection (by omega : 1 ≤ N) n).A
  let A₁ := clutchedTHooftPot N hN n k
  let U := clutchingMap4D N hN k
  let g := periodicHedgehog k
  have hA₀_c2 : ∀ ν, ContDiff ℝ 2 (A₀ ν) := (constTHooftConnection (by omega) n).smooth
  have hA₁_c2 : ∀ ν, ContDiff ℝ 2 (A₁ ν) := contDiff_clutchedTHooftPot hN n k
  have hU_c3 : ContDiff ℝ 3 U := contDiff_clutchingMap4D hN k
  have hU_c2 : ContDiff ℝ 2 U := hU_c3.of_le (by norm_num)
  have hU_inv : ∀ x, U x * (U x)ᴴ = 1 := fun x =>
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp
      (clutchingMap4D_mem_SU hN k x)).1
  have hA₁_bc_succ : ∀ (i : Fin 3) (ν : Fin 4) (x : Fin 4 → ℝ),
      A₁ ν (shiftCoord x i.succ) =
        gaugeTransform4D (thooftTransition N n i.succ) (thooftTransitionInv N n i.succ) A₁ ν x := by
    intro i ν x
    have hbc0 := (constTHooftConnection (N := N) (by omega : 1 ≤ N) n).twisted_bc i.succ ν x
    have hχ : clutchCutoff (shiftCoord x i.succ 0) = clutchCutoff (x 0) := by
      simp [shiftCoord, Function.update_of_ne (Fin.succ_ne_zero i).symm]
    have hpd_per : partialDeriv4 U ν (shiftCoord x i.succ) = partialDeriv4 U ν x := by
      rw [← partialDeriv4_shiftCoord]
      congr 1; funext y; exact clutchingMap4D_periodic hN k i.succ y
    have hU_per : U (shiftCoord x i.succ) = U x := clutchingMap4D_periodic hN k i.succ x
    have hR_comm : thooftTransition N n i.succ x * (partialDeriv4 U ν x * (U x)ᴴ) *
        thooftTransitionInv N n i.succ x = partialDeriv4 U ν x * (U x)ᴴ := by
      refine Fin.cases ?_ (fun j => ?_) ν
      · rw [partialDeriv4_clutchingMap4D_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
      · rw [partialDeriv4_clutchingMap4D_succ, show (U x)ᴴ = embedSU2InSUN N hN (g (Fin.tail x))ᴴ
            from embedSU2InSUN_conjTranspose hN _, embedMat2Zero_mul_embedSU2,
          hcommΩ i x, Matrix.mul_assoc, thooftTransition_mul_inv, Matrix.mul_one]
    unfold A₁ clutchedTHooftPot gaugeTransform4D
    dsimp only [U] at hpd_per hU_per hR_comm
    rw [hbc0, hχ, hpd_per, hU_per, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      hR_comm]
    abel
  -- Step 1: Complex integral difference = (1 / (8 π²)) ∫_{[0,1]³} (J⁰(1, y) - J⁰(0, y))
  have hJ_c1 : ∀ μ, ContDiff ℝ 1 (relChernSimonsCurrent A₀ A₁ μ) :=
    contDiff_one_relChernSimonsCurrent hA₀_c2 hA₁_c2
  have hdiv_int : ∫ x in unitCube4,
      ∑ μ : Fin 4, partialDeriv4 (relChernSimonsCurrent A₀ A₁ μ) μ x =
      ∫ y in unitCube3, (relChernSimonsCurrent A₀ A₁ 0 ((0 : Fin 4).insertNth (1 : ℝ) y) -
        relChernSimonsCurrent A₀ A₁ 0 ((0 : Fin 4).insertNth (0 : ℝ) y)) := by
    have hint : ∀ μ : Fin 4,
        IntegrableOn (partialDeriv4 (relChernSimonsCurrent A₀ A₁ μ) μ) unitCube4 volume := fun μ =>
      (((ContinuousLinearMap.apply ℝ ℂ (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))).continuous).comp
        ((hJ_c1 μ).continuous_fderiv (by norm_num))).continuousOn.integrableOn_compact
          isCompact_unitCube4
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun μ _ => hint μ), Fin.sum_univ_succ]
    have hspatial : ∀ i : Fin 3,
        ∫ x in unitCube4, partialDeriv4 (relChernSimonsCurrent A₀ A₁ i.succ) i.succ x = 0 := fun i =>
      integral_unitCube4_partialDeriv4_eq_zero_of_periodic (hJ_c1 i.succ) i.succ
        (fun x => relChernSimonsCurrent_periodic_of_same_bc
          (thooftTransition_mul_inv N n i.succ) (contDiff_thooftTransition N n i.succ)
          (contDiff_thooftTransitionInv N n i.succ) hA₀_c2 hA₁_c2
          ((constTHooftConnection (N := N) (by omega : 1 ≤ N) n).twisted_bc i.succ)
          (hA₁_bc_succ i) i.succ x)
    simp_rw [hspatial, Finset.sum_const_zero, add_zero]
    exact integral_unitCube4_partialDeriv4_eq_face_sub (hJ_c1 0) 0
  -- Step 2: Evaluate J⁰(0, y) = 0 and J⁰(1, y) = (1/3) wzTraceSum g y
  have hJ0_zero : ∀ y : Fin 3 → ℝ,
      relChernSimonsCurrent A₀ A₁ 0 ((0 : Fin 4).insertNth (0 : ℝ) y) = 0 := by
    intro y
    let x0 : Fin 4 → ℝ := (0 : Fin 4).insertNth (0 : ℝ) y
    have hx0_mem : x0 ∈ {z : Fin 4 → ℝ | z 0 < 1 / 4} := by simp [x0]
    have hEv : ∀ ν, (fun z => A₁ ν z - A₀ ν z) =ᶠ[𝓝 x0] fun _ => 0 := fun ν => by
      have hopen : IsOpen {z : Fin 4 → ℝ | z 0 < 1 / 4} :=
        isOpen_lt (continuous_apply 0) continuous_const
      filter_upwards [hopen.mem_nhds hx0_mem] with z (hz : z 0 < 1 / 4)
      simp [A₁, A₀, clutchedTHooftPot, clutchCutoff_zero_of_le hz.le]
    change relChernSimonsCurrent A₀ A₁ 0 x0 = 0
    unfold relChernSimonsCurrent
    refine Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun ρ _ =>
      Finset.sum_eq_zero fun σ _ => ?_
    have h0 : A₁ ν x0 - A₀ ν x0 = 0 := (hEv ν).self_of_nhds
    rw [h0, Matrix.zero_mul, Matrix.trace_zero, mul_zero]
  have hJ0_one : ∀ y : Fin 3 → ℝ,
      relChernSimonsCurrent A₀ A₁ 0 ((0 : Fin 4).insertNth (1 : ℝ) y) =
        (1 / 3 : ℂ) * wzTraceSum g y := by
    intro y
    let x1 : Fin 4 → ℝ := (0 : Fin 4).insertNth (1 : ℝ) y
    have htail : Fin.tail x1 = y := by ext a; simp [x1, Fin.tail]
    have hopen : IsOpen {z : Fin 4 → ℝ | 3 / 4 < z 0} :=
      isOpen_lt continuous_const (continuous_apply 0)
    have hx1_mem : x1 ∈ {z : Fin 4 → ℝ | 3 / 4 < z 0} := by simp [x1]; norm_num
    have hEv_a : ∀ ν, (fun z => A₁ ν z - A₀ ν z) =ᶠ[𝓝 x1]
        fun z => -(partialDeriv4 U ν z * (U z)ᴴ) := fun ν => by
      filter_upwards [hopen.mem_nhds hx1_mem] with z (hz : 3 / 4 < z 0)
      simp [A₁, A₀, U, clutchedTHooftPot, clutchCutoff_one_of_ge hz.le]
    let R : Fin 4 → Matrix (Fin N) (Fin N) ℂ := fun ν => partialDeriv4 U ν x1 * (U x1)ᴴ
    let r3 : Fin 3 → Mat2C := fun j => partialDeriv g j y * (g y)ᴴ
    have hR_succ : ∀ j : Fin 3, R j.succ = embedMat2Zero N hN (r3 j) := fun j => by
      dsimp [R, U, r3]
      rw [partialDeriv4_clutchingMap4D_succ, show (clutchingMap4D N hN k x1)ᴴ =
        embedSU2InSUN N hN (g (Fin.tail x1))ᴴ from embedSU2InSUN_conjTranspose hN _,
        embedMat2Zero_mul_embedSU2, htail]
    have ha_val : ∀ ν, A₁ ν x1 - A₀ ν x1 = -R ν := fun ν => (hEv_a ν).self_of_nhds
    have hDa_val : ∀ j l : Fin 3,
        covDeriv A₀ (fun z => A₁ l.succ z - A₀ l.succ z) j.succ x1 =
          -partialDeriv4 (partialDeriv4 U l.succ) j.succ x1 * (U x1)ᴴ + R l.succ * R j.succ := by
      intro j l
      have hU_d : DifferentiableAt ℝ U x1 := hU_c2.differentiable (by norm_num) x1
      have hUadj_d : DifferentiableAt ℝ (fun z => (U z)ᴴ) x1 :=
        ((matAdjCLM4 N).hasFDerivAt.comp x1 hU_d.hasFDerivAt).differentiableAt
      have hUpd_d : DifferentiableAt ℝ (partialDeriv4 U l.succ) x1 :=
        differentiableAt_partialDeriv4_of_contDiffAt hU_c2.contDiffAt l.succ
      have hd_a : partialDeriv4 (fun z => A₁ l.succ z - A₀ l.succ z) j.succ x1 =
          -partialDeriv4 (partialDeriv4 U l.succ) j.succ x1 * (U x1)ᴴ + R l.succ * R j.succ := by
        have heq_f : partialDeriv4 (fun z => A₁ l.succ z - A₀ l.succ z) j.succ x1 =
            partialDeriv4 (fun z => -(partialDeriv4 U l.succ z * (U z)ᴴ)) j.succ x1 := by
          unfold partialDeriv4
          exact congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ => L (Pi.single j.succ 1))
            (Filter.EventuallyEq.fderiv_eq (hEv_a l.succ))
        rw [heq_f, partialDeriv4_neg, partialDeriv4_mat_mul hUpd_d hUadj_d j.succ,
          partialDeriv4_inv_right hU_inv hU_d hUadj_d j.succ]
        simp only [R, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        abel
      unfold covDeriv; dsimp only
      rw [hd_a, ha_val l.succ, hR_succ l]
      dsimp only [A₀]
      rw [Matrix.mul_neg, hcommA j.succ x1 (r3 l)]
      simp only [Matrix.neg_mul, sub_self, add_zero]
    -- Restrict 4D sum at μ = 0 to 3D sum over Fin 3
    have hsum3 : relChernSimonsCurrent A₀ A₁ 0 x1 =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
          (eps3Int i j l : ℂ) *
            ((-R i.succ) * (ymCurvature A₀ j.succ l.succ x1 +
              (-partialDeriv4 (partialDeriv4 U l.succ) j.succ x1 * (U x1)ᴴ + R l.succ * R j.succ) +
              (2 / 3 : ℂ) • ((-R j.succ) * (-R l.succ)))).trace := by
      unfold relChernSimonsCurrent
      rw [Fin.sum_univ_succ]
      have h0a : ∀ f : Fin 4 → Fin 4 → ℂ,
          ∑ ρ : Fin 4, ∑ σ : Fin 4, (leviCivita4 0 0 ρ σ : ℂ) * f ρ σ = 0 := fun f =>
        Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun σ _ => by
          rw [leviCivita4_zero_eq_zero_of_zero 0 ρ σ (Or.inl rfl), Int.cast_zero, zero_mul]
      rw [h0a, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ]
      have h0b : ∀ f : Fin 4 → ℂ,
          ∑ σ : Fin 4, (leviCivita4 0 i.succ 0 σ : ℂ) * f σ = 0 := fun f =>
        Finset.sum_eq_zero fun σ _ => by
          rw [leviCivita4_zero_eq_zero_of_zero i.succ 0 σ (Or.inr (Or.inl rfl)),
            Int.cast_zero, zero_mul]
      rw [h0b, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_succ]
      rw [leviCivita4_zero_eq_zero_of_zero i.succ j.succ 0 (Or.inr (Or.inr rfl)),
        Int.cast_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [leviCivita4_zero_succ, ha_val i.succ, ha_val j.succ, ha_val l.succ, hDa_val j l]
    rw [hsum3]
    have hterm_exp : ∀ i j l : Fin 3,
        ((-R i.succ) * (ymCurvature A₀ j.succ l.succ x1 +
          (-partialDeriv4 (partialDeriv4 U l.succ) j.succ x1 * (U x1)ᴴ + R l.succ * R j.succ) +
          (2 / 3 : ℂ) • ((-R j.succ) * (-R l.succ)))).trace =
        -(R i.succ * ymCurvature A₀ j.succ l.succ x1).trace +
        (R i.succ * (partialDeriv4 (partialDeriv4 U l.succ) j.succ x1 * (U x1)ᴴ)).trace -
        (R i.succ * R l.succ * R j.succ).trace -
        (2 / 3 : ℂ) * (R i.succ * R j.succ * R l.succ).trace := fun i j l => by
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_add, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
      ring
    simp_rw [hterm_exp]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hF_zero : ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
        (eps3Int i j l : ℂ) * (-(R i.succ * ymCurvature A₀ j.succ l.succ x1).trace) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun l _ => ?_
      rw [hR_succ i, htrF j.succ l.succ x1 (r3 i)
        (trace_mc_su2_eq_zero (isSU2_periodicHedgehog k)
          ((contDiff_periodicHedgehog k).differentiable (by norm_num) y) i), neg_zero, mul_zero]
    have hSchwarz : ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
        (eps3Int i j l : ℂ) *
          (R i.succ * (partialDeriv4 (partialDeriv4 U l.succ) j.succ x1 * (U x1)ᴴ)).trace = 0 := by
      have hneg : (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
          (eps3Int i j l : ℂ) *
            (R i.succ * (partialDeriv4 (partialDeriv4 U l.succ) j.succ x1 * (U x1)ᴴ)).trace) =
        -(∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
          (eps3Int i j l : ℂ) *
            (R i.succ * (partialDeriv4 (partialDeriv4 U l.succ) j.succ x1 * (U x1)ᴴ)).trace) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [eps3Int_swap23, Int.cast_neg, neg_mul,
          partialDeriv4_comm_of_contDiffAt hU_c2.contDiffAt j.succ l.succ]
      apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0); linear_combination hneg
    have hR_swap : ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
        (eps3Int i j l : ℂ) * (R i.succ * R l.succ * R j.succ).trace =
      -(∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
        (eps3Int i j l : ℂ) * (R i.succ * R j.succ * R l.succ).trace) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [eps3Int_swap23, Int.cast_neg, neg_mul]
    have hR_eq_wz : ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
        (eps3Int i j l : ℂ) * (R i.succ * R j.succ * R l.succ).trace = wzTraceSum g y := by
      unfold wzTraceSum eps3
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => ?_
      rw [Complex.ofReal_intCast]; congr 1
      rw [hR_succ i, hR_succ j, hR_succ l, embedMat2Zero_mul, embedMat2Zero_mul, trace_embedMat2Zero]
      have hgL : (g y)ᴴ * g y = 1 := (isSU2_periodicHedgehog k y).1
      have hgR : g y * (g y)ᴴ = 1 := (isSU2_periodicHedgehog k y).mul_conjTranspose_self
      have hconj : ∀ a : Fin 3, r3 a = g y * mcForm g a y * (g y)ᴴ := fun a => by
        simp only [r3, mcForm, ← Matrix.mul_assoc, hgR, Matrix.one_mul]
      rw [hconj i, hconj j, hconj l]
      calc (g y * mcForm g i y * (g y)ᴴ * (g y * mcForm g j y * (g y)ᴴ) *
            (g y * mcForm g l y * (g y)ᴴ)).trace
          = (g y * (mcForm g i y * ((g y)ᴴ * g y) * mcForm g j y * ((g y)ᴴ * g y) *
              mcForm g l y) * (g y)ᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (g y * (mcForm g i y * mcForm g j y * mcForm g l y) * (g y)ᴴ).trace := by
              rw [hgL, Matrix.mul_one, Matrix.mul_one]
        _ = ((g y)ᴴ * g y * (mcForm g i y * mcForm g j y * mcForm g l y)).trace := by
              rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        _ = _ := by rw [hgL, Matrix.one_mul]
    have hpull : ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
        (eps3Int i j l : ℂ) * ((2 / 3 : ℂ) * (R i.succ * R j.succ * R l.succ).trace) =
        (2 / 3 : ℂ) * wzTraceSum g y := by
      rw [← hR_eq_wz, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [hF_zero, hSchwarz, hR_swap, hR_eq_wz, hpull]; ring
  -- Step 3: Combine via relChernSimonsCurrent_div_eq and integral_unitCube3_wzDensity_periodicHedgehog
  have hpt : ∀ x : Fin 4 → ℝ,
      (∑ μ : Fin 4, partialDeriv4 (relChernSimonsCurrent A₀ A₁ μ) μ x) =
      (1 / 4 : ℂ) *
        ((∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : ℂ) *
            Matrix.trace (ymCurvature A₁ μ ν x * ymCurvature A₁ ρ σ x)) -
         (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : ℂ) *
            Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x))) := fun x => by
    rw [relChernSimonsCurrent_div_eq (fun ν => (hA₀_c2 ν).contDiffAt)
      (fun ν => (hA₁_c2 ν).contDiffAt)]
    congr 1; simp only [mul_sub, Finset.sum_sub_distrib]
  have hcont_curv : ∀ {A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ},
      (∀ ν, ContDiff ℝ 2 (A ν)) →
      IntegrableOn (fun x => ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℂ) *
          Matrix.trace (ymCurvature A μ ν x * ymCurvature A ρ σ x)) unitCube4 volume := fun hA =>
    (continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ =>
      continuous_finsetSum _ fun ρ _ => continuous_finsetSum _ fun σ _ =>
        continuous_const.mul ((contDiff_mat_trace4 (contDiff_mat_mul4
          (contDiff_one_ymCurvature hA μ ν) (contDiff_one_ymCurvature hA ρ σ))).continuous)).continuousOn.integrableOn_compact
      isCompact_unitCube4
  simp_rw [hpt, hJ0_one, hJ0_zero, sub_zero] at hdiv_int
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub (hcont_curv hA₁_c2)
    (hcont_curv hA₀_c2), MeasureTheory.integral_const_mul] at hdiv_int
  have hCdiff : chernWeilIntegral4DComplex A₁ - chernWeilIntegral4DComplex A₀ =
      (1 / (24 * (π : ℂ) ^ 2)) * ∫ y in unitCube3, wzTraceSum g y := by
    unfold chernWeilIntegral4DComplex
    rw [← mul_sub]
    have h4 : (∫ x in unitCube4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℂ) * Matrix.trace (ymCurvature A₁ μ ν x * ymCurvature A₁ ρ σ x)) -
        (∫ x in unitCube4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℂ) * Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x)) =
        (4 / 3 : ℂ) * ∫ y in unitCube3, wzTraceSum g y := by
      have := congrArg ((4 : ℂ) * ·) hdiv_int
      ring_nf at this ⊢; exact this
    rw [h4]; ring
  have hint_wz : IntegrableOn (wzTraceSum g) unitCube3 volume := by
    have hg3 := contDiff_periodicHedgehog k
    have hmc_cont : ∀ i : Fin 3, Continuous (mcForm g i) := fun i => by
      have hfd : Continuous (fderiv ℝ g) := (hg3.fderiv_right (m := 1) (by norm_num)).continuous
      have hpi : Continuous (partialDeriv g i) :=
        (ContinuousLinearMap.apply ℝ Mat2C (Pi.single i 1)).continuous.comp hfd
      exact (matMulBL.isBoundedBilinearMap.continuous).comp
        ((matAdjCLM.continuous.comp hg3.continuous).prodMk hpi)
    have htr_cont : Continuous (wzTraceSum g) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun l _ => continuous_const.mul
          (matTraceCLM.continuous.comp ((matMulBL.isBoundedBilinearMap.continuous).comp
            (((matMulBL.isBoundedBilinearMap.continuous).comp
              ((hmc_cont i).prodMk (hmc_cont j))).prodMk (hmc_cont l))))
    exact htr_cont.continuousOn.integrableOn_compact isCompact_unitCube3
  have hRdiff : chernWeilIntegral4D A₁ - chernWeilIntegral4D A₀ = (k : ℝ) := by
    rw [chernWeilIntegral4D_eq_re_complex hA₁_c2, chernWeilIntegral4D_eq_re_complex hA₀_c2,
      ← Complex.sub_re, hCdiff]
    have hcoef : (1 / (24 * (π : ℂ) ^ 2)) = (((1 / (24 * π ^ 2) : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcoef, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_wz,
      ← MeasureTheory.integral_const_mul]
    exact integral_unitCube3_wzDensity_periodicHedgehog k
  have hA₀_val : chernWeilIntegral4D A₀ = (psunFracInstanton N t4Form (fluxVecOfTensor n) : ℝ) :=
    smooth_psun_chernWeilIntegral4D_eq (by omega) n (constTHooftConnection (by omega) n)
  linarith

/-- **Exact Integer Shift Theorem for `PSU(N)` (`N ≥ 3`, arbitrary `'t Hooft` flux `n`, any `k : ℤ`):** -/
theorem chernWeilIntegral4D_clutchedTHooftPot {N : ℕ} (hN : 3 ≤ N)
    (n : THooftFluxTensor) (k : ℤ) :
    chernWeilIntegral4D (clutchedTHooftPot N (by omega) n k) =
      (psunFracInstanton N t4Form (fluxVecOfTensor n) : ℝ) + (k : ℝ) := by
  refine chernWeilIntegral4D_clutchedTHooftPot_general (by omega) n k
    (fun i x M => embedMat2Zero_comm_thooft hN n i.succ x M)
    (fun ν x M => ?_) (fun ρ σ x M htr => ?_)
  · simp only [constTHooftConnection, thooftPotential, Matrix.smul_mul, Matrix.mul_smul]
    rw [(fundCocharacter_mul_embedMat2Zero hN M).1, (fundCocharacter_mul_embedMat2Zero hN M).2]
  · rw [ymCurvature_constTHooftConnection, thooftCurvature_eq_const, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      (fundCocharacter_mul_embedMat2Zero hN M).2, trace_embedMat2Zero, htr, smul_zero, smul_zero]

/-- **Exact Integer Shift Theorem for Untwisted `SU(2)` on `T⁴` (any `k : ℤ`):** -/
theorem chernWeilIntegral4D_clutchedSU2Pot (k : ℤ) :
    chernWeilIntegral4D (clutchedTHooftPot 2 (le_refl 2) zeroFluxTensor k) = (k : ℝ) := by
  have h0 : ∀ μ x, thooftTransition 2 zeroFluxTensor μ x = 1 := fun μ x => by
    rw [thooftTransition_eq_diagonal]
    have : (fun i : Fin 2 => Complex.exp (((π * I / ((2 : ℕ) : ℂ)) *
        (∑ ρ : Fin 4, (zeroFluxTensor.val μ ρ : ℂ) * (x ρ : ℂ))) *
        (fundCocharacterDiag 2 i : ℂ))) = fun _ => 1 := by
      ext i; simp [zeroFluxTensor]
    rw [this, Matrix.diagonal_one]
  have hA0 : ∀ ν x, (constTHooftConnection (by omega : 1 ≤ 2) zeroFluxTensor).A ν x = 0 := by
    intro ν x; simp [constTHooftConnection, thooftPotential, zeroFluxTensor]
  have hF0 : ∀ ρ σ x, ymCurvature (constTHooftConnection (by omega : 1 ≤ 2) zeroFluxTensor).A ρ σ x = 0 := by
    intro ρ σ x
    rw [ymCurvature_constTHooftConnection, thooftCurvature_eq_const]
    simp [zeroFluxTensor]
  have hmain := chernWeilIntegral4D_clutchedTHooftPot_general (N := 2) (le_refl 2) zeroFluxTensor k
    (fun i x M => by simp [h0]) (fun ν x M => by simp [hA0]) (fun ρ σ x M _ => by simp [hF0])
  have hzero : psunFracInstanton 2 t4Form (fluxVecOfTensor zeroFluxTensor) = 0 := by
    unfold psunFracInstanton
    rw [show fluxVecOfTensor zeroFluxTensor = 0 from by decide, pontryaginSquareLift_zero]
    norm_num
  rw [hzero] at hmain; simpa using hmain

/-- **Concrete Degree-1 Clutching Witness on `PSU(3)`:**
Shifting the unit-flux `PSU(3)` bundle (`Q = -2/3`) by the smooth degree-1 `T³ → SU(2) ↪ SU(3)`
clutching map `periodicHedgehog 1` (`deg = 1`) shifts the 4D Chern–Weil charge from `-2/3` to
`+1/3 = -2/3 + 1`, while preserving the `'t Hooft` flux cocycle `e^{2πi n_{μν} / 3}`. -/
theorem psu3_degree_one_clutching_witness :
    chernWeilIntegral4D (clutchedTHooftPot 3 (by omega) t4UnitFluxTensor 1) = (1 / 3 : ℝ) := by
  rw [chernWeilIntegral4D_clutchedTHooftPot (by omega) t4UnitFluxTensor 1,
    fluxVecOfTensor_t4UnitFluxTensor]
  unfold psunFracInstanton; rw [t4_pontryagin_unit]; norm_num

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
