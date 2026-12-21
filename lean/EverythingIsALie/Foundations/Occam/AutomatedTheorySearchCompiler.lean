/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Occam.AutomatedTheoryBoxSolver
import EverythingIsALie.Gauge.StandardModel.CertifiedReductiveEnumerator

/-!
# Automated 4D Anomaly-Free BSM Theory Generator, RG Compiler & Occam Search Engine

Connects highest-weight chiral anomaly verification (`Gauge.CertifiedReductiveEnumerator`),
1-loop Machacek–Vaughn gauge beta-function compilation, output-side parameter counting
(`Foundations.Parameter`, `Foundations.ParameterBridge`), and the exact rational box-fit solver
(`Foundations.AutomatedTheoryBoxSolver`) into a certified 1-loop BSM search prototype:

1. **Structural 4D BSM Specification & Automated Compiler:**
   `SMGaugeBSMTheory` carries structural SM gauge matter (`weylFermions`, `scalars`, no `Prop`
   fields). `isTheoryAnomalyFree` checks all 5 perturbative anomalies + `SU(2)` Witten `ℤ₂`
   parity; `compileBeta1` computes `(b₁, b₂, b₃)` from `repDim` and `repDynkinIndex` (`k_Y=3/5`).
2. **Floating-Threshold Collapse (`floating_threshold_zero_tested_predictions`):**
   The fixed-threshold search fixes `M_BSM = M_Z`, an idealized unphysical threshold contradicted
   by LEP/LHC direct searches. Freeing `t_S = (2π)⁻¹ ln(M_BSM / M_Z)` gives Jacobian rank `3`
   whenever `floatingThresholdDet bSM bUV ≠ 0`, collapsing `testedPredictionsOn` from `1` to `0`.
3. **Bounded 1-Loop Search & Framing Caveats:**
   `searchUnifyingTheories` and `runUnificationSearch` evaluate a finite catalog against a box
   widened by the stated toy 1-loop error budget `±0.5` (which does NOT cover full 2-loop gauge
   shifts) and a dim-6 proton-decay window `(aG_min, t_min, t_max)` (`M_X` only, not dim-5
   colored-Higgsino decay). Proves soundness, completeness, exhaustive rejection, `extraDof`
   tie-breaking, and Higgs-only negative completeness. For the unified covariance-`χ²`,
   output-side `paramsOn`, floating-threshold pipeline with 2-loop RG running, see
   `UnifiedOccamCompiler.lean` and `TwoLoopRGForwardMap.lean`.
-/

open MeasureTheory Set Filter Topology
open EverythingIsALie.Data
open EverythingIsALie.Gauge.CertifiedReductive

namespace EverythingIsALie.Foundations.AutomatedTheorySearch
open EverythingIsALie.Foundations.Parameters

/-! ### 1. Structural 4D SM-Gauge BSM Specification, Anomaly Gate & 1-Loop Beta Compiler -/

/-- Standard Model compact reductive gauge group `SU(3)_c × SU(2)_L × U(1)_Y`. -/
abbrev smReductiveGroup : ReductiveGroup := smGroup

instance : Repr (ChiralMultiplet smReductiveGroup) where
  reprPrec m n := reprPrec (m.reps 0, m.reps 1, m.u1Charges 0) n

/-- Structural scalar multiplet under `SU(3)_c × SU(2)_L × U(1)_Y` with integer `q6Y = 6 Y`. -/
structure ScalarMultiplet where
  rep3 : HighestWeight
  rep2 : HighestWeight
  q6Y : ℤ
  isReal : Bool
  deriving DecidableEq, Repr

/-- Purely structural 4D BSM gauge theory specification under `SU(3)_c × SU(2)_L × U(1)_Y`
(zero `Prop` fields). Hypercharges are encoded as exact integers `q6Y = 6 Y`. -/
structure SMGaugeBSMTheory where
  name : String
  weylFermions : List (ChiralMultiplet smReductiveGroup)
  scalars : List ScalarMultiplet
  deriving DecidableEq, Repr

/-- Construct a left-handed Weyl fermion or complex scalar multiplet `(rep3, rep2, Y = q6Y / 6)`. -/
def mkWeyl (r3 r2 : HighestWeight) (q6Y : ℤ) : ChiralMultiplet smReductiveGroup := ⟨![r3, r2], ![q6Y]⟩
def mkComplexScalar (r3 r2 : HighestWeight) (q6Y : ℤ) : ScalarMultiplet := ⟨r3, r2, q6Y, false⟩

/-- Exact anomaly gate checking all 5 perturbative conditions (`SU(3)³`, `SU(3)²U(1)`,
`SU(2)²U(1)`, `grav²U(1)`, `U(1)³`) and `SU(2)` Witten global `ℤ₂` parity. -/
def isTheoryAnomalyFree (T : SMGaugeBSMTheory) : Bool :=
  decide (IsReductiveAnomalyFree smReductiveGroup T.weylFermions)

theorem isTheoryAnomalyFree_eq_true_iff (T : SMGaugeBSMTheory) :
    isTheoryAnomalyFree T = true ↔ IsReductiveAnomalyFree smReductiveGroup T.weylFermions :=
  decide_eq_true_iff

/-- 1-loop Machacek–Vaughn `(Δb₁, Δb₂, Δb₃)` contribution of one Weyl fermion multiplet
(GUT normalization `k_Y = 3/5`, `Y = q6Y / 6`, sign `α_i⁻¹(M_Z) = α_G⁻¹ + b_i t`). -/
def weylBeta1Contrib (m : ChiralMultiplet smReductiveGroup) : ℚ × ℚ × ℚ :=
  let d3 := repDim (.su 3) (m.reps 0); let t3 := repDynkinIndex (.su 3) (m.reps 0)
  let d2 := repDim (.su 2) (m.reps 1); let t2 := repDynkinIndex (.su 2) (m.reps 1)
  let y : ℚ := (m.u1Charges 0 : ℚ) / 6
  ((2 / 3 : ℚ) * (3 / 5 : ℚ) * y ^ 2 * d3 * d2, (2 / 3 : ℚ) * t2 * d3, (2 / 3 : ℚ) * t3 * d2)

/-- 1-loop Machacek–Vaughn `(Δb₁, Δb₂, Δb₃)` contribution of one scalar multiplet
(`r_S = 1/2` for real scalars, `1` for complex scalars). -/
def scalarBeta1Contrib (s : ScalarMultiplet) : ℚ × ℚ × ℚ :=
  let d3 := repDim (.su 3) s.rep3; let t3 := repDynkinIndex (.su 3) s.rep3
  let d2 := repDim (.su 2) s.rep2; let t2 := repDynkinIndex (.su 2) s.rep2
  let r : ℚ := if s.isReal then 1 / 2 else 1; let y : ℚ := (s.q6Y : ℚ) / 6
  ((1 / 3 : ℚ) * r * (3 / 5 : ℚ) * y ^ 2 * d3 * d2,
   (1 / 3 : ℚ) * r * t2 * d3, (1 / 3 : ℚ) * r * t3 * d2)

def addTriples (a b : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Automated 1-loop gauge beta-function compiler `(b₁, b₂, b₃)` directly from highest-weight
dimensions and Dynkin indices. -/
def compileBeta1 (T : SMGaugeBSMTheory) : ℚ × ℚ × ℚ :=
  let gauge : ℚ × ℚ × ℚ := (0, -(22 / 3 : ℚ), -(11 : ℚ))
  let fromWeyl := T.weylFermions.foldl (fun acc m => addTriples acc (weylBeta1Contrib m)) gauge
  T.scalars.foldl (fun acc s => addTriples acc (scalarBeta1Contrib s)) fromWeyl

/-- Total on-shell real matter degrees of freedom (`2 d₃ d₂` per Weyl fermion or complex scalar;
`d₃ d₂` per real scalar). -/
def totalRealDof (T : SMGaugeBSMTheory) : ℚ :=
  let fDof := (T.weylFermions.map fun m =>
    2 * repDim (.su 3) (m.reps 0) * repDim (.su 2) (m.reps 1)).sum
  let sDof := (T.scalars.map fun s =>
    (if s.isReal then (1 : ℚ) else 2) * repDim (.su 3) s.rep3 * repDim (.su 2) s.rep2).sum
  fDof + sDof

/-! ### 2. Standard Model, Split-SUSY, VLQ, MSSM & Anomalous Benchmark Spectra -/

/-- One chiral SM generation `(Q, u^c, d^c, L, e^c)` with `6Y = (1, -4, 2, -3, 6)`. -/
def sm1GenFermions : List (ChiralMultiplet smReductiveGroup) :=
  [mkWeyl hwSUFund hwSUFund 1, mkWeyl (hwSUAntifund 3) hwTrivial (-4),
   mkWeyl (hwSUAntifund 3) hwTrivial 2, mkWeyl hwTrivial hwSUFund (-3), mkWeyl hwTrivial hwTrivial 6]

/-- Three chiral SM generations (`45` Weyl fermions) and 1 complex Higgs doublet `(1, 2, +1/2)`. -/
def smBaseFermions : List (ChiralMultiplet smReductiveGroup) :=
  sm1GenFermions ++ sm1GenFermions ++ sm1GenFermions
def smBaseHiggs : List ScalarMultiplet := [mkComplexScalar hwTrivial hwSUFund 3]

/-- One generation of squarks and sleptons (complex scalar partners of `sm1GenFermions`). -/
def sm1GenSfermions : List ScalarMultiplet :=
  [mkComplexScalar hwSUFund hwSUFund 1, mkComplexScalar (hwSUAntifund 3) hwTrivial (-4),
   mkComplexScalar (hwSUAntifund 3) hwTrivial 2, mkComplexScalar hwTrivial hwSUFund (-3),
   mkComplexScalar hwTrivial hwTrivial 6]

/-- Extra real matter degrees of freedom beyond the 3-generation, 1-Higgs SM (`94` real dof). -/
def extraDof (T : SMGaugeBSMTheory) : ℚ := totalRealDof T - 94

private def winoWeyl : ChiralMultiplet smReductiveGroup := mkWeyl hwTrivial (hwSUAdjoint 2) 0
private def gluinoWeyl : ChiralMultiplet smReductiveGroup := mkWeyl (hwSUAdjoint 3) hwTrivial 0
private def binoWeyl : ChiralMultiplet smReductiveGroup := mkWeyl hwTrivial hwTrivial 0
private def higgsinoPair : List (ChiralMultiplet smReductiveGroup) :=
  [mkWeyl hwTrivial hwSUFund 3, mkWeyl hwTrivial hwSUFund (-3)]
private def vlDownPair : List (ChiralMultiplet smReductiveGroup) :=
  [mkWeyl hwSUFund hwTrivial (-2), mkWeyl (hwSUAntifund 3) hwTrivial 2]
private def vlQuarkDoubletPair : List (ChiralMultiplet smReductiveGroup) :=
  [mkWeyl hwSUFund hwSUFund 1, mkWeyl (hwSUAntifund 3) hwSUFund (-1)]

private def listRepeat {α : Type*} : ℕ → List α → List α
  | 0, _ => []
  | k + 1, xs => xs ++ listRepeat k xs

/-- Parametric anomaly-free SM extension adding `nH` extra Higgs doublets, `nW` winos `(1,3,0)`,
`nG` gluinos `(8,1,0)`, `nHig` vector-like higgsino pairs `(1,2,±1/2)`, `nD` vector-like down
pairs `(3,1,-1/3) ⊕ (3̄,1,+1/3)`, and `nQ` vector-like quark-doublet pairs `(3,2,1/6) ⊕ (3̄,2,-1/6)`. -/
def mkBSMExtension (name : String) (nH nW nG nHig nD nQ : ℕ) : SMGaugeBSMTheory where
  name := name
  weylFermions := smBaseFermions ++
    List.replicate nW winoWeyl ++ List.replicate nG gluinoWeyl ++
    listRepeat nHig higgsinoPair ++ listRepeat nD vlDownPair ++ listRepeat nQ vlQuarkDoubletPair
  scalars := smBaseHiggs ++ List.replicate nH (mkComplexScalar hwTrivial hwSUFund 3)

def smTheory : SMGaugeBSMTheory := mkBSMExtension "SM" 0 0 0 0 0 0
def twoHDMTheory : SMGaugeBSMTheory := mkBSMExtension "2HDM" 1 0 0 0 0 0
def splitSusyTheory : SMGaugeBSMTheory := mkBSMExtension "SplitSUSY" 0 1 1 1 0 0
def splitSusy2HDMTheory : SMGaugeBSMTheory := mkBSMExtension "SplitSUSY-2HDM" 1 1 1 1 0 0
def vlq2HDMTheory : SMGaugeBSMTheory := mkBSMExtension "2HDM+VLQ(Q+D)" 1 0 0 0 1 1

/-- Full MSSM spectrum: SM + 2nd Higgs doublet + gluino + wino + bino + higgsino pair +
3 generations of squarks and sleptons. -/
def mssmTheory : SMGaugeBSMTheory where
  name := "MSSM"
  weylFermions := smBaseFermions ++ [gluinoWeyl, winoWeyl, binoWeyl] ++ higgsinoPair
  scalars := smBaseHiggs ++ [mkComplexScalar hwTrivial hwSUFund (-3)] ++
    sm1GenSfermions ++ sm1GenSfermions ++ sm1GenSfermions

/-- Anomalous decoy: SM plus a single unpaired chiral `(1, 2, +1/2)` Weyl fermion
(violates both `SU(2)` Witten global `ℤ₂` parity and `U(1)` anomalies). -/
def anomalousDecoyTheory : SMGaugeBSMTheory where
  name := "AnomalousDecoy(1,2,+1/2)"
  weylFermions := smBaseFermions ++ [mkWeyl hwTrivial hwSUFund 3]
  scalars := smBaseHiggs

/-- Kernel-checked beta compilation, anomaly verification, and extra-dof count for SM,
Split-SUSY, MSSM, and rejection of the anomalous decoy. -/
theorem sm_mssm_splitSusy_compiled_verified :
    compileBeta1 smTheory = (41 / 10, -(19 / 6), -7) ∧
      isTheoryAnomalyFree smTheory = true ∧ extraDof smTheory = 0 ∧
      compileBeta1 mssmTheory = (33 / 5, 1, -3) ∧
      isTheoryAnomalyFree mssmTheory = true ∧ extraDof mssmTheory = 126 ∧
      compileBeta1 splitSusyTheory = (9 / 2, -(7 / 6), -5) ∧
      isTheoryAnomalyFree splitSusyTheory = true ∧ extraDof splitSusyTheory = 30 ∧
      isTheoryAnomalyFree anomalousDecoyTheory = false ∧
      ¬ IsReductiveAnomalyFree smReductiveGroup anomalousDecoyTheory.weylFermions := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have h : isTheoryAnomalyFree anomalousDecoyTheory = false := by decide +kernel
  intro hA
  have ht : isTheoryAnomalyFree anomalousDecoyTheory = true :=
    (isTheoryAnomalyFree_eq_true_iff _).mpr hA
  rw [h] at ht; cases ht

/-! ### 3. Floating-Threshold Collapse Theorem -/

/-- Floating-threshold 3-parameter 1-loop RG forward map
`(α_G⁻¹, t_G, t_S) ↦ (α₁⁻¹(M_Z), α₂⁻¹(M_Z), α₃⁻¹(M_Z), t_G)` where `t_S = (2π)⁻¹ ln(M_BSM / M_Z)`
floats freely: `α_i⁻¹(M_Z) = α_G⁻¹ + b_i^{UV} t_G + (b_i^{SM} - b_i^{UV}) t_S`. -/
def gutObsFloatingThreshold (bSM bUV : ℚ × ℚ × ℚ) : (Fin 3 → ℝ) → Obs (3 + 1) :=
  fun x =>
    ![x 0 + (bUV.1 : ℝ) * x 1 + ((bSM.1 - bUV.1 : ℚ) : ℝ) * x 2,
      x 0 + (bUV.2.1 : ℝ) * x 1 + ((bSM.2.1 - bUV.2.1 : ℚ) : ℝ) * x 2,
      x 0 + (bUV.2.2 : ℝ) * x 1 + ((bSM.2.2 - bUV.2.2 : ℚ) : ℝ) * x 2,
      x 1]

/-- Exact `3 × 3` Jacobian determinant of `testedProj 3 1 ∘ gutObsFloatingThreshold`:
`det [[1, bUV₁, Δ₁], [1, bUV₂, Δ₂], [1, bUV₃, Δ₃]]` with `Δ = bSM - bUV`. -/
def floatingThresholdDet (bSM bUV : ℚ × ℚ × ℚ) : ℚ :=
  let d1 := bSM.1 - bUV.1; let d2 := bSM.2.1 - bUV.2.1; let d3 := bSM.2.2 - bUV.2.2
  (bUV.2.1 - bUV.1) * (d3 - d1) - (bUV.2.2 - bUV.1) * (d2 - d1)

private noncomputable def floatingRow (u d : ℚ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0 + (u : ℝ) • ContinuousLinearMap.proj 1 +
    (d : ℝ) • ContinuousLinearMap.proj 2

private noncomputable def floatingTestedCLM (bSM bUV : ℚ × ℚ × ℚ) : (Fin 3 → ℝ) →L[ℝ] Obs 3 :=
  ContinuousLinearMap.pi fun i => match i with
    | ⟨0, _⟩ => floatingRow bUV.1 (bSM.1 - bUV.1)
    | ⟨1, _⟩ => floatingRow bUV.2.1 (bSM.2.1 - bUV.2.1)
    | ⟨2, _⟩ => floatingRow bUV.2.2 (bSM.2.2 - bUV.2.2)

private noncomputable def floatingFullCLM (bSM bUV : ℚ × ℚ × ℚ) : (Fin 3 → ℝ) →L[ℝ] Obs (3 + 1) :=
  ContinuousLinearMap.pi fun i => match i with
    | ⟨0, _⟩ => floatingRow bUV.1 (bSM.1 - bUV.1)
    | ⟨1, _⟩ => floatingRow bUV.2.1 (bSM.2.1 - bUV.2.1)
    | ⟨2, _⟩ => floatingRow bUV.2.2 (bSM.2.2 - bUV.2.2)
    | ⟨3, _⟩ => ContinuousLinearMap.proj 1

/-- **Floating-Threshold Collapse Theorem:**
Allowing an intermediate BSM mass threshold `t_S` to float freely renders the tested 3-coupling
map rank `3` whenever `floatingThresholdDet bSM bUV ≠ 0`, collapsing `testedPredictionsOn` from
`1` to `0` (`testedParamsOn = 3`, `paramsOn = 3`, `futurePredictionsOn = 1`). -/
theorem floating_threshold_zero_tested_predictions {bSM bUV : ℚ × ℚ × ℚ} {D : Set (Fin 3 → ℝ)}
    (hdet : floatingThresholdDet bSM bUV ≠ 0) (hnhds : ∃ x₀, D ∈ 𝓝 x₀) :
    testedParamsOn 3 1 (gutObsFloatingThreshold bSM bUV) D = 3 ∧
      testedPredictionsOn 3 1 (gutObsFloatingThreshold bSM bUV) D = 0 ∧
      paramsOn (gutObsFloatingThreshold bSM bUV) D = 3 ∧
      futurePredictionsOn 3 1 (gutObsFloatingThreshold bSM bUV) D = 1 := by
  obtain ⟨x₀, hx₀⟩ := hnhds
  have hfull : gutObsFloatingThreshold bSM bUV = floatingFullCLM bSM bUV := by
    funext x i; fin_cases i <;> simp [gutObsFloatingThreshold, floatingFullCLM, floatingRow]
  have htest : testedProj 3 1 ∘ gutObsFloatingThreshold bSM bUV = floatingTestedCLM bSM bUV := by
    funext x i; fin_cases i <;> simp [testedProj, gutObsFloatingThreshold, floatingTestedCLM, floatingRow]
  have hinj : Function.Injective (floatingTestedCLM bSM bUV) := by
    intro x y hxy
    set u1 : ℝ := (bUV.1 : ℝ); set u2 : ℝ := (bUV.2.1 : ℝ); set u3 : ℝ := (bUV.2.2 : ℝ)
    set d1 : ℝ := (bSM.1 : ℝ) - u1; set d2 : ℝ := (bSM.2.1 : ℝ) - u2; set d3 : ℝ := (bSM.2.2 : ℝ) - u3
    have h0 : (x 0 - y 0) + u1 * (x 1 - y 1) + d1 * (x 2 - y 2) = 0 := by
      have := congrFun hxy 0; simp [floatingTestedCLM, floatingRow] at this; linarith
    have h1 : (x 0 - y 0) + u2 * (x 1 - y 1) + d2 * (x 2 - y 2) = 0 := by
      have := congrFun hxy 1; simp [floatingTestedCLM, floatingRow] at this; linarith
    have h2 : (x 0 - y 0) + u3 * (x 1 - y 1) + d3 * (x 2 - y 2) = 0 := by
      have := congrFun hxy 2; simp [floatingTestedCLM, floatingRow] at this; linarith
    have hdetR : (u2 - u1) * (d3 - d1) - (u3 - u1) * (d2 - d1) ≠ 0 := by
      have hne : (floatingThresholdDet bSM bUV : ℝ) ≠ 0 := by exact_mod_cast hdet
      simpa [floatingThresholdDet, u1, u2, u3, d1, d2, d3] using hne
    have hmul2 : ((u2 - u1) * (d3 - d1) - (u3 - u1) * (d2 - d1)) * (x 2 - y 2) = 0 := by
      linear_combination (u2 - u1) * (h2 - h0) - (u3 - u1) * (h1 - h0)
    have hx2 : x 2 = y 2 := sub_eq_zero.mp ((mul_eq_zero.mp hmul2).resolve_left hdetR)
    have hmul1 : ((u2 - u1) * (d3 - d1) - (u3 - u1) * (d2 - d1)) * (x 1 - y 1) = 0 := by
      linear_combination (d3 - d1) * (h1 - h0) - (d2 - d1) * (h2 - h0)
    have hx1 : x 1 = y 1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul1).resolve_left hdetR)
    have hx0 : x 0 = y 0 := by rw [hx1, hx2] at h0; linarith
    funext i; fin_cases i <;> assumption
  have hlow : 3 ≤ testedParamsOn 3 1 (gutObsFloatingThreshold bSM bUV) D := by
    unfold testedParamsOn paramsOn; rw [htest]
    have hrank := finrank_range_le_paramDim (floatingTestedCLM bSM bUV).hasStrictFDerivAt hx₀
    have hfin : Module.finrank ℝ (LinearMap.range ((floatingTestedCLM bSM bUV :
        (Fin 3 → ℝ) →L[ℝ] Obs 3) : (Fin 3 → ℝ) →ₗ[ℝ] Obs 3)) = 3 := by
      rw [LinearMap.finrank_range_of_inj hinj]; simp
    omega
  have hup : paramsOn (gutObsFloatingThreshold bSM bUV) D ≤ 3 :=
    paramsOn_le_of_factorOn (gutObsFloatingThreshold bSM bUV)
      (hfull ▸ (floatingFullCLM bSM bUV).differentiable.differentiableOn) id (mapsTo_univ _ _)
  have hle := testedParamsOn_le_paramsOn 3 1 (gutObsFloatingThreshold bSM bUV) D
  have htm : testedParamsOn 3 1 (gutObsFloatingThreshold bSM bUV) D ≤ 3 := paramDim_le _
  have ht3 : testedParamsOn 3 1 (gutObsFloatingThreshold bSM bUV) D = 3 := by omega
  have hp3 : paramsOn (gutObsFloatingThreshold bSM bUV) D = 3 := by omega
  obtain ⟨htp, hfp⟩ := futurePredictionsOn_eq_of_exact hp3 ht3
  exact ⟨ht3, htp, hp3, hfp⟩

/-- Concrete Floating-Threshold Collapse for the compiled MSSM and Split-SUSY beta functions
(`floatingThresholdDet = -38/5 ≠ 0` for both). -/
theorem mssm_and_splitSusy_floating_threshold_collapse {D : Set (Fin 3 → ℝ)}
    (hnhds : ∃ x₀, D ∈ 𝓝 x₀) :
    testedPredictionsOn 3 1
        (gutObsFloatingThreshold (compileBeta1 smTheory) (compileBeta1 mssmTheory)) D = 0 ∧
      testedPredictionsOn 3 1
        (gutObsFloatingThreshold (compileBeta1 smTheory) (compileBeta1 splitSusyTheory)) D = 0 :=
  ⟨(floating_threshold_zero_tested_predictions (by decide +kernel) hnhds).2.1,
   (floating_threshold_zero_tested_predictions (by decide +kernel) hnhds).2.1⟩

/-! ### 4. Bounded BSM Theory Search Pipeline, Occam Selection & Master Theorems -/

/-- Certified output record for a surviving anomaly-free unifying 4D BSM theory. -/
structure CompiledBSMResult where
  theory : SMGaugeBSMTheory
  beta1 : ℚ × ℚ × ℚ
  tLo : ℚ
  tHi : ℚ
  aGLo : ℚ
  aGHi : ℚ
  extraDof : ℚ
  deriving DecidableEq, Repr

/-- Complete bounded-menu search summary carrying menu size `M = pool.length`, anomaly-free count,
explicit 1-loop RG theory-error budget `theoryErr`, surviving list, and Occam-minimal choice. -/
structure SearchReport where
  menuSize : ℕ
  anomalyFreeCount : ℕ
  theoryErr : ℚ × ℚ × ℚ
  survivors : List CompiledBSMResult
  minimalSurvivor : Option CompiledBSMResult
  deriving DecidableEq, Repr

/-- Compile and gate a single BSM theory against exact anomaly cancellation and the rational
box-fit solver with stated 1-loop theory error `theoryErr`. -/
def compileAndTest (box : GaugeObsBox) (theoryErr : ℚ × ℚ × ℚ) (aG_min t_min t_max : ℚ)
    (T : SMGaugeBSMTheory) : Option CompiledBSMResult :=
  if isTheoryAnomalyFree T then
    let b := compileBeta1 T
    match fitsGaugeBoxWithErr b box theoryErr aG_min t_min t_max with
    | none => none
    | some (tLo, tHi, aGLo, aGHi) => some ⟨T, b, tLo, tHi, aGLo, aGHi, extraDof T⟩
  else none

/-- Automated bounded BSM unification search over `pool`. -/
def searchUnifyingTheories (pool : List SMGaugeBSMTheory) (box : GaugeObsBox)
    (theoryErr : ℚ × ℚ × ℚ) (aG_min t_min t_max : ℚ) : List CompiledBSMResult :=
  pool.filterMap (compileAndTest box theoryErr aG_min t_min t_max)

/-- Select the Occam-minimal surviving unifying BSM theory (fewest `extraDof`). -/
def selectMinimalUnifyingBSM : List CompiledBSMResult → Option CompiledBSMResult
  | [] => none
  | r :: rs => some (rs.foldl (fun best cur => if cur.extraDof < best.extraDof then cur else best) r)

private lemma foldl_min_mem_and_le (rs : List CompiledBSMResult) (acc : CompiledBSMResult) :
    let m := rs.foldl (fun best cur => if cur.extraDof < best.extraDof then cur else best) acc
    (m = acc ∨ m ∈ rs) ∧ m.extraDof ≤ acc.extraDof ∧ ∀ r ∈ rs, m.extraDof ≤ r.extraDof := by
  induction rs generalizing acc with
  | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h => by cases h⟩
  | cons x xs ih =>
    dsimp only [List.foldl_cons]
    by_cases hlt : x.extraDof < acc.extraDof
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hmem, hle, hall⟩ := ih x
      refine ⟨?_, hle.trans hlt.le, fun r hr => ?_⟩
      · rcases hmem with heq | hxs
        · exact Or.inr (by rw [heq]; exact List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ hxs)
      · rcases List.mem_cons.mp hr with rfl | hxs; exact hle; exact hall r hxs
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hmem, hle, hall⟩ := ih acc
      refine ⟨?_, hle, fun r hr => ?_⟩
      · rcases hmem with heq | hxs
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem _ hxs)
      · rcases List.mem_cons.mp hr with rfl | hxs; exact hle.trans (le_of_not_gt hlt); exact hall r hxs

theorem selectMinimalUnifyingBSM_spec {rs : List CompiledBSMResult} {best : CompiledBSMResult}
    (h : selectMinimalUnifyingBSM rs = some best) :
    best ∈ rs ∧ ∀ r ∈ rs, best.extraDof ≤ r.extraDof := by
  cases rs with
  | nil => simp [selectMinimalUnifyingBSM] at h
  | cons x xs =>
    simp only [selectMinimalUnifyingBSM, Option.some.injEq] at h; subst h
    obtain ⟨hmem, hle, hall⟩ := foldl_min_mem_and_le xs x
    refine ⟨?_, fun r hr => ?_⟩
    · rcases hmem with heq | hxs
      · rw [heq]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ hxs
    · rcases List.mem_cons.mp hr with rfl | hxs; exact hle; exact hall r hxs

/-- Execute a full bounded-menu search and package the `SearchReport`. -/
def runUnificationSearch (pool : List SMGaugeBSMTheory) (box : GaugeObsBox)
    (theoryErr : ℚ × ℚ × ℚ) (aG_min t_min t_max : ℚ) : SearchReport :=
  let survivors := searchUnifyingTheories pool box theoryErr aG_min t_min t_max
  ⟨pool.length, (pool.filter isTheoryAnomalyFree).length, theoryErr,
    survivors, selectMinimalUnifyingBSM survivors⟩

/-- **Master Soundness, Completeness, Exhaustive Rejection & Occam Minimality Theorem:**
Under a separated effective box `effBox = box.widen theoryErr` and nontrivial physical window
`D = physicalWindow aG_min t_min t_max` (`t_min < t_max`, fixed threshold `M_BSM = M_Z`):
1. Every returned result is provably anomaly-free, has `paramsOn = 2`, `testedParamsOn = 2`,
   `testedPredictionsOn = 1`, `futurePredictionsOn = 1`, measure-zero tested and full images,
   actually fits `effBox` inside `D`, and obeys certified bounds `[tLo, tHi] × [aGLo, aGHi]`.
2. Every anomaly-free theory in `pool` that fits `effBox` inside `D` is returned (zero false negatives).
3. Every omitted theory in `pool` is either provably anomalous or provably falsified by `(effBox, D)`.
4. If `selectMinimalUnifyingBSM` returns `some best`, `best` minimizes `extraDof` over all survivors. -/
theorem searchUnifyingTheories_sound_and_complete
    (pool : List SMGaugeBSMTheory) (box : GaugeObsBox) (theoryErr : ℚ × ℚ × ℚ)
    (aG_min t_min t_max : ℚ)
    (hsep : (box.widen theoryErr).IsSeparated) (ht : t_min < t_max) :
    let results := searchUnifyingTheories pool box theoryErr aG_min t_min t_max
    let effBox := box.widen theoryErr
    let D := physicalWindow aG_min t_min t_max
    (∀ r ∈ results,
      r.theory ∈ pool ∧ r.beta1 = compileBeta1 r.theory ∧ r.extraDof = extraDof r.theory ∧
      IsReductiveAnomalyFree smReductiveGroup r.theory.weylFermions ∧
      paramsOn (gutObsWithScale r.beta1) D = 2 ∧
      testedParamsOn 3 1 (gutObsWithScale r.beta1) D = 2 ∧
      testedPredictionsOn 3 1 (gutObsWithScale r.beta1) D = 1 ∧
      futurePredictionsOn 3 1 (gutObsWithScale r.beta1) D = 1 ∧
      volume ((testedProj 3 1 ∘ gutObsWithScale r.beta1) '' D) = 0 ∧
      volume (gutObsWithScale r.beta1 '' D) = 0 ∧
      r.tLo ≤ r.tHi ∧ r.aGLo ≤ r.aGHi ∧
      (∃ aG t : ℝ, FitsAt r.beta1 effBox aG_min t_min t_max aG t) ∧
      (∀ aG t : ℝ, FitsAt r.beta1 effBox aG_min t_min t_max aG t →
        (r.tLo : ℝ) ≤ t ∧ t ≤ (r.tHi : ℝ) ∧ (r.aGLo : ℝ) ≤ aG ∧ aG ≤ (r.aGHi : ℝ))) ∧
    (∀ T ∈ pool, IsReductiveAnomalyFree smReductiveGroup T.weylFermions →
      (∃ aG t : ℝ, FitsAt (compileBeta1 T) effBox aG_min t_min t_max aG t) →
      ∃ r ∈ results, r.theory = T) ∧
    (∀ T ∈ pool, (∀ r ∈ results, r.theory ≠ T) →
      ¬ IsReductiveAnomalyFree smReductiveGroup T.weylFermions ∨
        ∀ aG t : ℝ, ¬ FitsAt (compileBeta1 T) effBox aG_min t_min t_max aG t) ∧
    (∀ best, selectMinimalUnifyingBSM results = some best →
      best ∈ results ∧ ∀ r ∈ results, best.extraDof ≤ r.extraDof) := by
  dsimp only
  set results := searchUnifyingTheories pool box theoryErr aG_min t_min t_max
  set D := physicalWindow aG_min t_min t_max
  have hnhds := physicalWindow_exists_nhds (aG_min := aG_min) ht
  refine ⟨?_, ?_, ?_, fun best hb => selectMinimalUnifyingBSM_spec hb⟩
  · intro r hr
    rcases List.mem_filterMap.mp hr with ⟨T, hTpool, hcomp⟩
    unfold compileAndTest at hcomp
    split_ifs at hcomp with hAF
    cases hfit : fitsGaugeBoxWithErr (compileBeta1 T) box theoryErr aG_min t_min t_max with
    | none => simp [hfit] at hcomp
    | some q =>
      rcases q with ⟨tLo, tHi, aGLo, aGHi⟩
      simp only [hfit, Option.some.injEq] at hcomp; subst hcomp
      have hsound := fitsGaugeBoxWithScale_sound hfit
      obtain ⟨aG0, t0, hfit0⟩ := hsound.2.1
      have hnondeg := fitsAt_beta_nondeg_of_separated hsep hfit0
      have hpred := gutObsWithScale_params_and_predictions hnondeg hnhds
      exact ⟨hTpool, rfl, rfl, (isTheoryAnomalyFree_eq_true_iff T).mp hAF,
        hpred.1, hpred.2.1, hpred.2.2.1, hpred.2.2.2.1,
        hpred.2.2.2.2.2.1, hpred.2.2.2.2.2.2,
        hsound.1.1, hsound.1.2, ⟨aG0, t0, hfit0⟩, hsound.2.2⟩
  · intro T hTpool hAF hex
    have hAFb : isTheoryAnomalyFree T = true := (isTheoryAnomalyFree_eq_true_iff T).mpr hAF
    have hsome := (fitsGaugeBoxWithScale_isSome_iff (compileBeta1 T) (box.widen theoryErr)
      aG_min t_min t_max).mpr hex
    cases hfit : fitsGaugeBoxWithScale (compileBeta1 T) (box.widen theoryErr) aG_min t_min t_max with
    | none => simp [hfit] at hsome
    | some q =>
      rcases q with ⟨tLo, tHi, aGLo, aGHi⟩
      refine ⟨⟨T, compileBeta1 T, tLo, tHi, aGLo, aGHi, extraDof T⟩, ?_, rfl⟩
      exact List.mem_filterMap.mpr ⟨T, hTpool, by simp [compileAndTest, fitsGaugeBoxWithErr, hAFb, hfit]⟩
  · intro T hTpool hnot
    by_cases hAF : IsReductiveAnomalyFree smReductiveGroup T.weylFermions
    · right; intro aG t hfit
      have hAFb : isTheoryAnomalyFree T = true := (isTheoryAnomalyFree_eq_true_iff T).mpr hAF
      have hsome := (fitsGaugeBoxWithScale_isSome_iff (compileBeta1 T) (box.widen theoryErr)
        aG_min t_min t_max).mpr ⟨aG, t, hfit⟩
      cases hq : fitsGaugeBoxWithScale (compileBeta1 T) (box.widen theoryErr) aG_min t_min t_max with
      | none => simp [hq] at hsome
      | some q =>
        rcases q with ⟨tLo, tHi, aGLo, aGHi⟩
        have hmem : (⟨T, compileBeta1 T, tLo, tHi, aGLo, aGHi, extraDof T⟩ : CompiledBSMResult) ∈
            results :=
          List.mem_filterMap.mpr ⟨T, hTpool, by simp [compileAndTest, fitsGaugeBoxWithErr, hAFb, hq]⟩
        exact hnot _ hmem rfl
    · exact Or.inl hAF

/-! ### 5. Parametric Catalogs & Certified PDG 2024 Executions -/

private def catalogEntryName (nH nW nG nHig : ℕ) : String :=
  match nH, nW, nG, nHig with
  | 0, 0, 0, 0 => "SM"
  | 1, 0, 0, 0 => "2HDM"
  | 0, 1, 1, 1 => "SplitSUSY"
  | 1, 1, 1, 1 => "SplitSUSY-2HDM"
  | _, _, _, _ => "BSM-ext"

/-- Systematic bounded generator over `(nH, nW, nG, nHig) ∈ [0..maxH] × [0..maxW] × [0..maxG] × [0..maxHig]`. -/
def generateBSMCatalog (maxH maxW maxG maxHig : ℕ) : List SMGaugeBSMTheory :=
  (List.range (maxH + 1)).flatMap fun nH =>
    (List.range (maxW + 1)).flatMap fun nW =>
      (List.range (maxG + 1)).flatMap fun nG =>
        (List.range (maxHig + 1)).map fun nHig =>
          mkBSMExtension (catalogEntryName nH nW nG nHig) nH nW nG nHig 0 0

/-- Bounded 19-theory BSM catalog: all 16 combinations of `(nH, nW, nG, nHig) ∈ {0,1}⁴`
(including SM, 2HDM, Minimal Split-SUSY, and 2-Higgs Split-SUSY), plus `2HDM+VLQ(Q+D)`, full
`MSSM`, and the `AnomalousDecoy(1,2,+1/2)` gate test. -/
def defaultBSMCatalog : List SMGaugeBSMTheory :=
  generateBSMCatalog 1 1 1 1 ++ [vlq2HDMTheory, mssmTheory, anomalousDecoyTheory]

/-- Restricted 6-theory Higgs-only catalog (SM + `0..4` extra Higgs doublets + anomalous decoy)
for bounded-menu negative completeness. -/
def higgsOnlyCatalog : List SMGaugeBSMTheory :=
  (List.range 5).map (fun nH => mkBSMExtension (catalogEntryName nH 0 0 0) nH 0 0 0 0 0) ++
    [anomalousDecoyTheory]

/-- **Certified PDG 2024 Automated BSM Search (Explicit 1-Loop Theory Error `±0.5`, Fixed Threshold
`M_BSM = M_Z`, Dim-6 Proton-Decay Floor `t_min = 5`, Sub-Planckian Ceiling `t_max = 63/10`):**
Out of `menuSize = 19` theories (`18` anomaly-free; anomalous decoy rejected), bare SM and 2HDM
are rigorously falsified even with `±0.5` 1-loop theory error, exactly 4 theories survive
(`SplitSUSY`, `SplitSUSY-2HDM`, `2HDM+VLQ(Q+D)`, `MSSM`), and Minimal `SplitSUSY` (`30` extra real
dof, `t ∈ [1197/230, 2289/425]`) is certified as the Occam-minimal unifying 4D theory. -/
theorem pdg2024_bsm_search_certified :
    let rep := runUnificationSearch defaultBSMCatalog pdg2024GaugeBox oneLoopTheoryErr 1 5 (63 / 10)
    let effBox := pdg2024GaugeBox.widen oneLoopTheoryErr
    rep.menuSize = 19 ∧ rep.anomalyFreeCount = 18 ∧
      rep.survivors.map (·.theory.name) = ["SplitSUSY", "SplitSUSY-2HDM", "2HDM+VLQ(Q+D)", "MSSM"] ∧
      rep.minimalSurvivor =
        some ⟨splitSusyTheory, (9 / 2, -(7 / 6), -5), 1197 / 230, 2289 / 425, 4039 / 115, 1225 / 34, 30⟩ ∧
      (∀ aG t : ℝ, ¬ FitsAt (compileBeta1 smTheory) effBox 1 5 (63 / 10) aG t) ∧
      (∀ aG t : ℝ, ¬ FitsAt (compileBeta1 twoHDMTheory) effBox 1 5 (63 / 10) aG t) ∧
      (∃ aG t : ℝ, FitsAt (compileBeta1 splitSusyTheory) effBox 1 5 (63 / 10) aG t) ∧
      (∀ aG t : ℝ, FitsAt (compileBeta1 splitSusyTheory) effBox 1 5 (63 / 10) aG t →
        ((1197 / 230 : ℚ) : ℝ) ≤ t ∧ t ≤ ((2289 / 425 : ℚ) : ℝ)) ∧
      (∃ aG t : ℝ, FitsAt (compileBeta1 mssmTheory) effBox 1 5 (63 / 10) aG t) ∧
      (∀ aG t : ℝ, FitsAt (compileBeta1 mssmTheory) effBox 1 5 (63 / 10) aG t →
        ((4937 / 960 : ℚ) : ℝ) ≤ t ∧ t ≤ ((431 / 80 : ℚ) : ℝ)) := by
  have hrep :
      (runUnificationSearch defaultBSMCatalog pdg2024GaugeBox oneLoopTheoryErr 1 5 (63 / 10)).menuSize = 19 ∧
      (runUnificationSearch defaultBSMCatalog pdg2024GaugeBox oneLoopTheoryErr 1 5 (63 / 10)).anomalyFreeCount = 18 ∧
      (runUnificationSearch defaultBSMCatalog pdg2024GaugeBox oneLoopTheoryErr 1 5 (63 / 10)).survivors.map (·.theory.name) =
        ["SplitSUSY", "SplitSUSY-2HDM", "2HDM+VLQ(Q+D)", "MSSM"] ∧
      (runUnificationSearch defaultBSMCatalog pdg2024GaugeBox oneLoopTheoryErr 1 5 (63 / 10)).minimalSurvivor =
        some ⟨splitSusyTheory, (9 / 2, -(7 / 6), -5), 1197 / 230, 2289 / 425, 4039 / 115, 1225 / 34, 30⟩ :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hsm : fitsGaugeBoxWithErr (compileBeta1 smTheory) pdg2024GaugeBox oneLoopTheoryErr 1 5 (63 / 10) = none := by decide +kernel
  have h2hdm : fitsGaugeBoxWithErr (compileBeta1 twoHDMTheory) pdg2024GaugeBox oneLoopTheoryErr 1 5 (63 / 10) = none := by decide +kernel
  have hsplit : fitsGaugeBoxWithErr (compileBeta1 splitSusyTheory) pdg2024GaugeBox oneLoopTheoryErr 1 5 (63 / 10) =
      some (1197 / 230, 2289 / 425, 4039 / 115, 1225 / 34) := by decide +kernel
  have hmssm : fitsGaugeBoxWithErr (compileBeta1 mssmTheory) pdg2024GaugeBox oneLoopTheoryErr 1 5 (63 / 10) =
      some (4937 / 960, 431 / 80, 1893 / 80, 119939 / 4800) := by decide +kernel
  have hsS := fitsGaugeBoxWithScale_sound hsplit
  have hsM := fitsGaugeBoxWithScale_sound hmssm
  exact ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2,
    fitsGaugeBoxWithScale_complete hsm, fitsGaugeBoxWithScale_complete h2hdm,
    hsS.2.1, fun aG t hf => ⟨(hsS.2.2 aG t hf).1, (hsS.2.2 aG t hf).2.1⟩,
    hsM.2.1, fun aG t hf => ⟨(hsM.2.2 aG t hf).1, (hsM.2.2 aG t hf).2.1⟩⟩

/-- **Strict PDG 2024 Box Certification (`zeroTheoryErr = (0, 0, 0)`):**
Without added 1-loop theory error, exactly 3 theories survive (`SplitSUSY-2HDM`, `2HDM+VLQ(Q+D)`,
`MSSM`), with `SplitSUSY-2HDM` (`34` extra dof, `t ∈ [1679/320, 369/70]`) Occam-minimal. -/
theorem pdg2024_strict_box_search_certified :
    let rep := runUnificationSearch defaultBSMCatalog pdg2024GaugeBox zeroTheoryErr 1 5 (63 / 10)
    rep.menuSize = 19 ∧
      rep.survivors.map (·.theory.name) = ["SplitSUSY-2HDM", "2HDM+VLQ(Q+D)", "MSSM"] ∧
      rep.minimalSurvivor =
        some ⟨splitSusy2HDMTheory, (23 / 5, -1, -5), 1679 / 320, 369 / 70, 2227 / 64, 24431 / 700, 34⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Bounded-Menu Negative Completeness Theorem:**
Over the bounded 6-theory Higgs-multiplicity catalog (`SM + 0..4` extra Higgs doublets + anomalous
decoy), the search returns `[]` even with `oneLoopTheoryErr = (1/2, 1/2, 1/2)` and dim-6
proton-decay floor `t_min = 5`, rigorously proving NO anomaly-free fixed-threshold 2-parameter
model in this menu unifies. -/
theorem higgs_only_menu_negative_completeness :
    let rep := runUnificationSearch higgsOnlyCatalog pdg2024GaugeBox oneLoopTheoryErr 1 5 (63 / 10)
    rep.menuSize = 6 ∧ rep.survivors = [] ∧ rep.minimalSurvivor = none ∧
      ∀ T ∈ higgsOnlyCatalog, IsReductiveAnomalyFree smReductiveGroup T.weylFermions →
        ∀ aG t : ℝ, ¬ FitsAt (compileBeta1 T) (pdg2024GaugeBox.widen oneLoopTheoryErr) 1 5 (63 / 10) aG t := by
  have h1 : (runUnificationSearch higgsOnlyCatalog pdg2024GaugeBox oneLoopTheoryErr 1 5 (63 / 10)).menuSize = 6 := by
    decide +kernel
  have h2 : searchUnifyingTheories higgsOnlyCatalog pdg2024GaugeBox oneLoopTheoryErr 1 5 (63 / 10) = [] := by
    decide +kernel
  have hmaster := (searchUnifyingTheories_sound_and_complete higgsOnlyCatalog pdg2024GaugeBox
    oneLoopTheoryErr 1 5 (63 / 10) pdg2024GaugeBox_widen_oneLoop_isSeparated (by norm_num)).2.2.1
  refine ⟨h1, h2, by simp [runUnificationSearch, h2, selectMinimalUnifyingBSM], ?_⟩
  intro T hT hAF aG t hfit
  have hor := hmaster T hT (by rw [h2]; intro r hr; cases hr)
  exact (hor.resolve_left (not_not.mpr hAF)) aG t hfit

end EverythingIsALie.Foundations.AutomatedTheorySearch
