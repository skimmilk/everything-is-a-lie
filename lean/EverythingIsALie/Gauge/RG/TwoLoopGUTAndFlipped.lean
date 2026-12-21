/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
import EverythingIsALie.Lie.Algebras.SimpleLieData
import EverythingIsALie.Lie.Representations.BranchingTables
import EverythingIsALie.Gauge.RG.ExtensionsAndRG
import EverythingIsALie.Gauge.RG.MachacekVaughnRG

/-!
# 2-Loop Canonical vs. Split `SU(5)` Unification, Flipped `SU(5) × U(1)_X`, and Dim-5 Kinetic Operators

Formalizes 2-loop canonical vs. split `SU(5)` unification, Flipped `SU(5) × U(1)_X` matching,
and dimension-5 gauge-kinetic operators using the computable `ℚ`-exact Machacek–Vaughn 1- and
2-loop RG engine (`EverythingIsALie.Gauge.MachacekVaughnRG`):

1. **2-Loop Complete vs. Split `SU(5)` Unification:**
   - **Complete vectorlike `5_F ⊕ 5̄_F` (`smPlusSU5FivePair`):** shifts 1-loop `(b₃, b₂, b₁^{GUT})`
     uniformly by `+2/3` to `(-19/3, -5/2, 143/30)`, preserving `bRatio = 218/115` identically,
     while generating an exact, non-uniform 2-loop Machacek–Vaughn `3×3` matrix
     `[[-40/3, 9/2, 37/30], [12, 14, 6/5], [148/15, 18/5, 316/75]]`.
   - **Split `24_F` (`smPlusSplit24F` vs. `smPlusWeakTriplet3F`):**
     * Equal-mass `(8, 1, 0) ⊕ (1, 3, 0)` (omitting heavy `(3, 2)_{±5/6}` leptoquarks) shifts
       `(b₃, b₂, b₁^{GUT}) = (-5, -11/6, 41/10)` with `B = 178/95 > 71/50 = 1.42`
       (`L = 58/3 < 547/6`), so equal-mass `8_F + 3_F` **still fails** canonical 1-loop unification!
     * Mass-splitting `m_{3F} ≪ m_{8F}` (pure weak triplet `(1, 3, 0)` running below `m_{8F}`)
       gives `(b₃, b₂, b₁^{GUT}) = (-7, -11/6, 41/10)` with `B = 178/155 < 71/50`
       (`L = 484/3 > 547/6`), proving exact split-threshold necessity.
2. **Flipped `SU(5) × U(1)_X` Exact Matching:**
   - Exact hypercharge decomposition `Y = -(1/5) Y_5 - (1/5) X` across all six SM multiplets of
     `16 = 10_{-1} ⊕ 5̄_{+3} ⊕ 1_{-5}`, certifying the exact matching identity
     `25 α₁^{GUT -1} = α₅⁻¹ + 24 α_X⁻¹` (`flipped_su5_hypercharge_matching`).
   - Exact 1-loop `SU(3) × SU(2)` crossing scale `t₂₃ = 2π (y₂ - y₃) / (b₂ - b₃)` with
     `b₂ - b₃ = 23/6` in pure SM (`flipped_su5_m23_crossing`), showing that at PDG `M_Z`
     couplings `α₁^{GUT -1}(M₂₃) < α₅⁻¹(M₂₃)`, strictly forcing `α_X⁻¹ ≠ α₅⁻¹`.
3. **Dim-5 Gauge-Kinetic Operator (Shafi–Wetterich / Hill):**
   - Exact `5×5` trace weights `(η₃, η₂, η₁) = (2, -3, -1)` from `Σ₀ = diag(2, 2, 2, -3, -3)`.
   - Proves `dim5_kinetic_shifted_b_ratio_requires_nonzero_cSigma`: on PDG `M_Z` couplings
     `(y₃, y₂, y₁) = (8.47, 29.59, 59.02)` with SM 1-loop betas, exact 3-way crossing at `ε = 0`
     is impossible (`False`), forcing `ε ≠ 0`, together with an explicit non-vacuous
     solution at `t/(2π) = 18939/4400` and `ε < 0`.
-/

namespace EverythingIsALie.Gauge.RG
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie

/-! ### 1. 2-Loop Complete vs. Split `SU(5)` Unification via `MachacekVaughnRG` -/

/-- Complete vectorlike `SU(5)` fermion pair `5_F ⊕ 5̄_F` decomposed under `G_SM`:
`(3, 1)_{-1/3} ⊕ (3̄, 1)_{+1/3} ⊕ (1, 2)_{+1/2} ⊕ (1, 2)_{-1/2}`. -/
def su5FivePairFields : List (ReductiveField ReductiveGaugeAlgebra.smAlgebra) :=
  let r3_1  := FactorRep.ofSimple SimpleLieType.su3 su3_1
  let r3_3  := FactorRep.ofSimple SimpleLieType.su3 su3_3
  let r3_3b := FactorRep.ofSimple SimpleLieType.su3 su3_3bar
  let r2_1  := FactorRep.ofSimple SimpleLieType.su2 su2_1
  let r2_2  := FactorRep.ofSimple SimpleLieType.su2 su2_2
  [ ⟨.weylFermion, 1, repVec3 r3_3  r2_1 (FactorRep.ofU1Y (-(1 / 3)))⟩,
    ⟨.weylFermion, 1, repVec3 r3_3b r2_1 (FactorRep.ofU1Y (1 / 3))⟩,
    ⟨.weylFermion, 1, repVec3 r3_1  r2_2 (FactorRep.ofU1Y (1 / 2))⟩,
    ⟨.weylFermion, 1, repVec3 r3_1  r2_2 (FactorRep.ofU1Y (-(1 / 2)))⟩ ]

/-- Standard Model plus one complete vectorlike `5_F ⊕ 5̄_F` fermion pair. -/
def smPlusSU5FivePair : List (ReductiveField ReductiveGaugeAlgebra.smAlgebra) :=
  smFields ++ su5FivePairFields

/-- Split `24_F` Weyl fermion content: color octet `(8, 1)_0` plus weak triplet `(1, 3)_0`
(omitting the heavy `(3, 2)_{±5/6}` leptoquark fermions and gauge singlet `(1, 1)_0`). -/
def split24FFields : List (ReductiveField ReductiveGaugeAlgebra.smAlgebra) :=
  let r3_1 := FactorRep.ofSimple SimpleLieType.su3 su3_1
  let r3_8 := FactorRep.ofSimple SimpleLieType.su3 su3_8
  let r2_1 := FactorRep.ofSimple SimpleLieType.su2 su2_1
  let r2_3 := FactorRep.ofSimple SimpleLieType.su2 su2_3
  [ ⟨.weylFermion, 1, repVec3 r3_8 r2_1 (FactorRep.ofU1Y 0)⟩,
    ⟨.weylFermion, 1, repVec3 r3_1 r2_3 (FactorRep.ofU1Y 0)⟩ ]

/-- Standard Model plus equal-mass split `24_F` fermions `(8, 1)_0 ⊕ (1, 3)_0`. -/
def smPlusSplit24F : List (ReductiveField ReductiveGaugeAlgebra.smAlgebra) :=
  smFields ++ split24FFields

/-- Standard Model plus pure weak-triplet Weyl fermion `(1, 3)_0` (mass-split regime
`m_{3F} ≪ m_{8F}` inside `24_F`). -/
def smPlusWeakTriplet3F : List (ReductiveField ReductiveGaugeAlgebra.smAlgebra) :=
  let r3_1 := FactorRep.ofSimple SimpleLieType.su3 su3_1
  let r2_3 := FactorRep.ofSimple SimpleLieType.su2 su2_3
  smFields ++ [ ⟨.weylFermion, 1, repVec3 r3_1 r2_3 (FactorRep.ofU1Y 0)⟩ ]

private lemma prodOtherAux_three_0' (dims : Fin 3 → ℕ) :
    prodOtherAux 3 dims 0 3 (le_refl _) = dims ⟨2, by omega⟩ * dims ⟨1, by omega⟩ := by
  simp [prodOtherAux]

private lemma prodOtherAux_three_1' (dims : Fin 3 → ℕ) :
    prodOtherAux 3 dims 1 3 (le_refl _) = dims ⟨2, by omega⟩ * dims ⟨0, by omega⟩ := by
  simp [prodOtherAux]

private lemma prodOtherAux_three_2' (dims : Fin 3 → ℕ) :
    prodOtherAux 3 dims 2 3 (le_refl _) = dims ⟨1, by omega⟩ * dims ⟨0, by omega⟩ := by
  simp [prodOtherAux]

/-- **Complete Vectorlike `5_F ⊕ 5̄_F` 1-Loop Invariance & Exact 2-Loop Matrix:**
Adding a complete vectorlike `5_F ⊕ 5̄_F` fermion pair to the SM:
1. Shifts all three 1-loop gauge beta coefficients uniformly by `+2/3`:
   `(b₃, b₂, b₁^{GUT}) = (-19/3, -5/2, 143/30)`, preserving `bRatio = 218/115` identically
   (and hence still failing `B < 71/50`).
2. Produces the exact 2-loop Machacek–Vaughn `3×3` matrix
   `[[-40/3, 9/2, 37/30], [12, 14, 6/5], [148/15, 18/5, 316/75]]`. -/
theorem sm_plus_complete_su5_5_preserves_b_ratio_and_two_loop :
    let G := ReductiveGaugeAlgebra.smAlgebra
    let b3 := reductiveBeta1 G smPlusSU5FivePair 0
    let b2 := reductiveBeta1 G smPlusSU5FivePair 1
    let b1 := reductiveBeta1 G smPlusSU5FivePair 2
    (b3 = -(19 / 3) ∧ b2 = -(5 / 2) ∧ b1 = 143 / 30 ∧
      b3 - smB3 = 2 / 3 ∧ b2 - smB2 = 2 / 3 ∧ b1 - smB1GUT = 2 / 3 ∧
      bRatio b3 b2 b1 = 218 / 115 ∧ ¬ (bRatio b3 b2 b1 < 71 / 50)) ∧
    ((reductiveBeta2 G smPlusSU5FivePair 0 0 = -(40 / 3) ∧
      reductiveBeta2 G smPlusSU5FivePair 0 1 = 9 / 2 ∧
      reductiveBeta2 G smPlusSU5FivePair 0 2 = 37 / 30) ∧
     (reductiveBeta2 G smPlusSU5FivePair 1 0 = 12 ∧
      reductiveBeta2 G smPlusSU5FivePair 1 1 = 14 ∧
      reductiveBeta2 G smPlusSU5FivePair 1 2 = 6 / 5) ∧
     (reductiveBeta2 G smPlusSU5FivePair 2 0 = 148 / 15 ∧
      reductiveBeta2 G smPlusSU5FivePair 2 1 = 18 / 5 ∧
      reductiveBeta2 G smPlusSU5FivePair 2 2 = 316 / 75)) := by
  dsimp only
  simp only [smPlusSU5FivePair, smFields, su5FivePairFields, List.cons_append, List.nil_append]
  simp [reductiveBeta1, reductiveBeta2, factorAdjointCasimir, effectiveDynkin, otherFactorDim,
    prodOtherAux_three_0', prodOtherAux_three_1', prodOtherAux_three_2',
    FieldKind.realFactor, FieldKind.beta1Factor, FieldKind.beta2GaugeCoeff,
    FieldKind.beta2MatterCoeff, FactorRep.ofSimple, FactorRep.ofU1Y, FactorRep.ofU1Norm,
    SimpleIrrepData.casimir, repVec3, ReductiveGaugeAlgebra.smAlgebra,
    ReductiveGaugeAlgebra.minGaugeCouplingCount, SimpleLieType.su3, SimpleLieType.su2,
    SimpleLieType.dim, SimpleLieType.dualCoxeter, bRatio, smB3, smB2, smB1GUT,
    su3_1, su3_3, su3_3bar, su2_1, su2_2]
  norm_num

/-- **Split `24_F` Mass-Splitting Necessity Theorem (1- and 2-Loop):**
1. **Equal-mass `(8, 1)_0 ⊕ (1, 3)_0` STILL fails `B < 71/50`:**
   `(b₃, b₂, b₁^{GUT}) = (-5, -11/6, 41/10)`, giving `B = 178/95 > 71/50 = 1.42` and
   `L = 58/3 < 547/6`, with exact 2-loop diagonal entries `(B₀₀, B₁₁, B₂₂) = (22, 163/6, 199/50)`.
2. **Mass-split `m_{3F} ≪ m_{8F}` enters the unification window:**
   Keeping only `(1, 3)_0` light below `m_{8F}` shifts `(b₃, b₂, b₁^{GUT}) = (-7, -11/6, 41/10)`,
   dropping `B` to `178/155 < 71/50` (`L = 484/3 > 547/6`), with exact 2-loop diagonal entries
   `(B₀₀, B₁₁, B₂₂) = (-26, 163/6, 199/50)`. -/
theorem sm_plus_split_24F_enters_b_ratio_window :
    let G := ReductiveGaugeAlgebra.smAlgebra
    let b3Eq := reductiveBeta1 G smPlusSplit24F 0
    let b2Eq := reductiveBeta1 G smPlusSplit24F 1
    let b1Eq := reductiveBeta1 G smPlusSplit24F 2
    let b3Sp := reductiveBeta1 G smPlusWeakTriplet3F 0
    let b2Sp := reductiveBeta1 G smPlusWeakTriplet3F 1
    let b1Sp := reductiveBeta1 G smPlusWeakTriplet3F 2
    -- (a) Equal-mass (8,1,0) + (1,3,0) still fails B < 71/50
    ((b3Eq = -5 ∧ b2Eq = -(11 / 6) ∧ b1Eq = 41 / 10 ∧
      bRatio b3Eq b2Eq b1Eq = 178 / 95 ∧
      (71 / 50 : ℚ) < bRatio b3Eq b2Eq b1Eq ∧
      (BetaShift.mk 2 (4 / 3) 0).unificationLinear = 58 / 3 ∧
      (BetaShift.mk 2 (4 / 3) 0).unificationLinear < 547 / 6) ∧
     (reductiveBeta2 G smPlusSplit24F 0 0 = 22 ∧
      reductiveBeta2 G smPlusSplit24F 1 1 = 163 / 6 ∧
      reductiveBeta2 G smPlusSplit24F 2 2 = 199 / 50)) ∧
    -- (b) Mass-split m_{3F} << m_{8F} enters B < 71/50
    ((b3Sp = -7 ∧ b2Sp = -(11 / 6) ∧ b1Sp = 41 / 10 ∧
      bRatio b3Sp b2Sp b1Sp = 178 / 155 ∧
      bRatio b3Sp b2Sp b1Sp < 71 / 50 ∧
      (BetaShift.mk 0 (4 / 3) 0).unificationLinear = 484 / 3 ∧
      (547 / 6 : ℚ) < (BetaShift.mk 0 (4 / 3) 0).unificationLinear) ∧
     (reductiveBeta2 G smPlusWeakTriplet3F 0 0 = -26 ∧
      reductiveBeta2 G smPlusWeakTriplet3F 1 1 = 163 / 6 ∧
      reductiveBeta2 G smPlusWeakTriplet3F 2 2 = 199 / 50)) := by
  dsimp only
  simp only [smPlusSplit24F, smPlusWeakTriplet3F, smFields, split24FFields,
    List.cons_append, List.nil_append]
  simp [reductiveBeta1, reductiveBeta2, factorAdjointCasimir, effectiveDynkin, otherFactorDim,
    prodOtherAux_three_0', prodOtherAux_three_1', prodOtherAux_three_2',
    FieldKind.realFactor, FieldKind.beta1Factor, FieldKind.beta2GaugeCoeff,
    FieldKind.beta2MatterCoeff, FactorRep.ofSimple, FactorRep.ofU1Y, FactorRep.ofU1Norm,
    SimpleIrrepData.casimir, repVec3, ReductiveGaugeAlgebra.smAlgebra,
    ReductiveGaugeAlgebra.minGaugeCouplingCount, SimpleLieType.su3, SimpleLieType.su2,
    SimpleLieType.dim, SimpleLieType.dualCoxeter, bRatio, BetaShift.unificationLinear,
    su3_1, su3_3, su3_3bar, su3_8, su2_1, su2_2, su2_3]
  norm_num

/-! ### 2. Flipped `SU(5) × U(1)_X` Exact Matching -/

/-- Exact Flipped `SU(5) × U(1)_X` hypercharge assignment `Y = -(1/5) Y_5 - (1/5) X` verified on
every multiplet of one chiral `SO(10)` generation `16 = 10_{-1} ⊕ 5̄_{+3} ⊕ 1_{-5}`:
- `10_{-1}`: `Q_L (3,2)_{+1/6}`, `d_R^c (3̄,1)_{+1/3}`, `ν_R^c (1,1)_0`
- `5̄_{+3}`: `u_R^c (3̄,1)_{-2/3}`, `L_L (1,2)_{-1/2}`
- `1_{-5}`: `e_R^c (1,1)_{+1}`
together with the exact orthogonal normalization sum `(1/25) + (24/25) = 1`. -/
theorem flipped_su5_hypercharge_spectrum_exact :
    let flippedY (y5 x : ℚ) : ℚ := -(1 / 5) * y5 - (1 / 5) * x
    flippedY (1 / 6) (-1) = 1 / 6 ∧
    flippedY (-(2 / 3)) (-1) = 1 / 3 ∧
    flippedY 1 (-1) = 0 ∧
    flippedY (1 / 3) 3 = -(2 / 3) ∧
    flippedY (-(1 / 2)) 3 = -(1 / 2) ∧
    flippedY 0 (-5) = 1 ∧
    (1 / 25 : ℚ) + 24 / 25 = 1 := by
  dsimp only
  norm_num

/-- **Flipped `SU(5) × U(1)_X` Exact Hypercharge Matching Identity:**
At the `SU(5) × U(1)_X → G_SM` breaking scale `M_{23}`,
`25 α₁^{GUT -1} = α₅⁻¹ + 24 α_X⁻¹`.
Consequently:
- `α₁^{GUT -1} = α₅⁻¹ ↔ α_X⁻¹ = α₅⁻¹` (canonical 3-way unification occurs iff `g_X = g_5`),
- `α₅⁻¹ < α₁^{GUT -1} ↔ α₅⁻¹ < α_X⁻¹`,
- `α₁^{GUT -1} < α₅⁻¹ ↔ α_X⁻¹ < α₅⁻¹`.
Thus Flipped `SU(5)` avoids canonical 3-way unification precisely by tuning `α_X ≠ α_5`. -/
theorem flipped_su5_hypercharge_matching (invAlpha1GUT invAlpha5 invAlphaX : ℝ)
    (hmatch : 25 * invAlpha1GUT = invAlpha5 + 24 * invAlphaX) :
    invAlpha1GUT = (1 / 25 : ℝ) * invAlpha5 + (24 / 25 : ℝ) * invAlphaX ∧
    (invAlpha1GUT = invAlpha5 ↔ invAlphaX = invAlpha5) ∧
    (invAlpha5 < invAlpha1GUT ↔ invAlpha5 < invAlphaX) ∧
    (invAlpha1GUT < invAlpha5 ↔ invAlphaX < invAlpha5) := by
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-- Exact 1-loop inverse-coupling RG running in the Machacek–Vaughn sign convention
`α_a⁻¹(t) = y_a - (b_a / (2π)) t` (where `t = ln(μ / M_Z)` and `b₃ = -7 < 0` is AF). -/
noncomputable def oneLoopInvAlpha (y b t : ℝ) : ℝ :=
  y - (b / (2 * Real.pi)) * t

/-- Exact 1-loop `SU(3) × SU(2)` crossing log-scale `t₂₃ = 2π (y₂ - y₃) / (b₂ - b₃)`. -/
noncomputable def flippedCrossingScale (y3 y2 b3 b2 : ℝ) : ℝ :=
  2 * Real.pi * (y2 - y3) / (b2 - b3)

/-- **Flipped `SU(5)` Exact 1-Loop `SU(3) × SU(2)` Crossing Formula (`flipped_su5_m23_crossing`):**
1. For any `b₂ ≠ b₃`, `t₂₃ = 2π (y₂ - y₃) / (b₂ - b₃)` solves `α₂⁻¹(t₂₃) = α₃⁻¹(t₂₃)` identically.
2. In pure SM (`b₃ = -7`, `b₂ = -19/6`, `b₁^{GUT} = 41/10`), `b₂ - b₃ = 23/6`.
3. On PDG `M_Z` couplings `(y₃, y₂, y₁) = (8.47, 29.59, 59.02)`, `t₂₃ > 0` and
   `α₁^{GUT -1}(t₂₃) < α₅⁻¹(t₂₃) = α₂⁻¹(t₂₃)`, strictly forcing `α_X⁻¹(M₂₃) < α₅⁻¹(M₂₃)`
   (`α_X ≠ α_5`) at the matching scale! -/
theorem flipped_su5_m23_crossing :
    (∀ y3 y2 b3 b2 : ℝ, b2 - b3 ≠ 0 →
      oneLoopInvAlpha y2 b2 (flippedCrossingScale y3 y2 b3 b2) =
        oneLoopInvAlpha y3 b3 (flippedCrossingScale y3 y2 b3 b2)) ∧
    (smB2 - smB3 = 23 / 6) ∧
    (let t23 := flippedCrossingScale (847 / 100) (2959 / 100) (-7) (-(19 / 6))
     let invA5 := oneLoopInvAlpha (2959 / 100) (-(19 / 6)) t23
     let invA1 := oneLoopInvAlpha (5902 / 100) (41 / 10) t23
     0 < t23 ∧
     oneLoopInvAlpha (847 / 100) (-7) t23 = invA5 ∧
     invA1 < invA5 ∧
     ∀ invAX : ℝ, 25 * invA1 = invA5 + 24 * invAX → invAX < invA5 ∧ invAX ≠ invA5) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y3 y2 b3 b2 hne
    unfold oneLoopInvAlpha flippedCrossingScale
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hne, hpi]
    ring
  · unfold smB2 smB3
    norm_num
  · dsimp only
    have hpi : 0 < Real.pi := Real.pi_pos
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have ht_pos : 0 < flippedCrossingScale (847 / 100) (2959 / 100) (-7) (-(19 / 6)) := by
      unfold flippedCrossingScale
      have hnum : (0 : ℝ) < 2 * Real.pi * (2959 / 100 - 847 / 100) := by nlinarith
      have hden : (0 : ℝ) < -(19 / 6 : ℝ) - (-7) := by norm_num
      exact div_pos hnum hden
    have hcross :
        oneLoopInvAlpha (847 / 100) (-7)
          (flippedCrossingScale (847 / 100) (2959 / 100) (-7) (-(19 / 6))) =
        oneLoopInvAlpha (2959 / 100) (-(19 / 6))
          (flippedCrossingScale (847 / 100) (2959 / 100) (-7) (-(19 / 6))) := by
      unfold oneLoopInvAlpha flippedCrossingScale
      field_simp [h2pi]
      ring
    have hlt :
        oneLoopInvAlpha (5902 / 100) (41 / 10)
          (flippedCrossingScale (847 / 100) (2959 / 100) (-7) (-(19 / 6))) <
        oneLoopInvAlpha (2959 / 100) (-(19 / 6))
          (flippedCrossingScale (847 / 100) (2959 / 100) (-7) (-(19 / 6))) := by
      unfold oneLoopInvAlpha flippedCrossingScale
      have h1 :
          (5902 / 100 : ℝ) - (41 / 10 : ℝ) / (2 * Real.pi) *
            (2 * Real.pi * (2959 / 100 - 847 / 100) / (-(19 / 6) - -7)) =
          (5902 / 100 : ℝ) - (41 / 10 : ℝ) * (2959 / 100 - 847 / 100) / (23 / 6) := by
        field_simp [h2pi]
        ring
      have h2 :
          (2959 / 100 : ℝ) - -(19 / 6 : ℝ) / (2 * Real.pi) *
            (2 * Real.pi * (2959 / 100 - 847 / 100) / (-(19 / 6) - -7)) =
          (2959 / 100 : ℝ) + (19 / 6 : ℝ) * (2959 / 100 - 847 / 100) / (23 / 6) := by
        field_simp [h2pi]
        ring
      rw [h1, h2]
      norm_num
    refine ⟨ht_pos, hcross, hlt, ?_⟩
    intro invAX hmatch
    have hm := flipped_su5_hypercharge_matching _ _ invAX hmatch
    have hxlt := hm.2.2.2.mp hlt
    exact ⟨hxlt, ne_of_lt hxlt⟩

/-! ### 3. Dim-5 Gauge-Kinetic Operator (Shafi–Wetterich / Hill) -/

/-- Exact dim-5 `24_H` adjoint-VEV gauge-kinetic trace weights `(η₃, η₂, η₁) = (2, -3, -1)`
derived from `Σ₀ = diag(2, 2, 2, -3, -3)` (`Tr(Σ₀) = 0`) paired with canonically normalized
`Tr(T_a²) = 1/2` generators of `SU(3)_c`, `SU(2)_L`, and `U(1)_Y^{GUT}`:
- `T₃ = diag(1/2, -1/2, 0, 0, 0)` gives `2 Tr(Σ₀ T₃²) = +2`,
- `T₂ = diag(0, 0, 0, 1/2, -1/2)` gives `2 Tr(Σ₀ T₂²) = -3`,
- `T₁^{GUT}` with squared entries `(4, 4, 4, 9, 9) / 60` gives `2 Tr(Σ₀ (T₁^{GUT})²) = -1`,
and the unique `ε`-independent elimination identity `2 η₃ + 3 η₂ - 5 η₁ = 0`. -/
theorem dim5_su5_24H_trace_weights_exact :
    let sigma : Fin 5 → ℚ := ![2, 2, 2, -3, -3]
    let t3Sq : Fin 5 → ℚ := ![1 / 4, 1 / 4, 0, 0, 0]
    let t2Sq : Fin 5 → ℚ := ![0, 0, 0, 1 / 4, 1 / 4]
    let t1Sq : Fin 5 → ℚ := ![4 / 60, 4 / 60, 4 / 60, 9 / 60, 9 / 60]
    (∑ i : Fin 5, sigma i) = 0 ∧
    (∑ i : Fin 5, t3Sq i) = 1 / 2 ∧
    (∑ i : Fin 5, t2Sq i) = 1 / 2 ∧
    (∑ i : Fin 5, t1Sq i) = 1 / 2 ∧
    2 * (∑ i : Fin 5, sigma i * t3Sq i) = 2 ∧
    2 * (∑ i : Fin 5, sigma i * t2Sq i) = -3 ∧
    2 * (∑ i : Fin 5, sigma i * t1Sq i) = -1 ∧
    (2 : ℚ) * 2 + 3 * (-3) - 5 * (-1) = 0 := by
  dsimp only
  simp [Fin.sum_univ_five]
  norm_num

/-- **Dim-5 Gauge-Kinetic Unification Strictly Forces Nonzero Wilson Coefficient `c_Σ`:**
With `Σ₀ = diag(2, 2, 2, -3, -3)` trace weights `(η₃, η₂, η₁) = (2, -3, -1)` shifting the
boundary condition at `M_X` (`t = ln(M_X / M_Z)`) to
`α_a⁻¹(M_X) = α_GUT⁻¹ (1 + ε η_a)` on PDG `M_Z` couplings `(y₃, y₂, y₁) = (8.47, 29.59, 59.02)`
with SM 1-loop betas `(b₃, b₂, b₁^{GUT}) = (-7, -19/6, 41/10)`:
1. Setting `ε = 0` yields an algebraic contradiction (`False`): exact 3-way SM crossing is
   impossible.
2. Any exact 3-way dim-5 matching solution `(invAlphaGUT, ε, t)` strictly forces `ε ≠ 0`
   (and uniquely locks `t / (2π) = 18939 / 4400`, `invAlphaGUT > 0`, and `ε < 0`).
3. **Non-vacuity witness:** An explicit exact solution `(invAlphaGUT, ε, t)` with `ε < 0`
   exists, proving the hypothesis of (2) is genuinely inhabited. -/
theorem dim5_kinetic_shifted_b_ratio_requires_nonzero_cSigma :
    let y3 : ℝ := 847 / 100
    let y2 : ℝ := 2959 / 100
    let y1 : ℝ := 5902 / 100
    let b3 : ℝ := -7
    let b2 : ℝ := -(19 / 6)
    let b1 : ℝ := 41 / 10
    -- (1) ε = 0 is impossible
    (∀ invAlphaGUT t : ℝ,
      oneLoopInvAlpha y3 b3 t = invAlphaGUT →
      oneLoopInvAlpha y2 b2 t = invAlphaGUT →
      oneLoopInvAlpha y1 b1 t = invAlphaGUT →
      False) ∧
    -- (2) Any exact dim-5 matching forces ε ≠ 0 and uniquely locks u = t/(2π) = 18939/4400
    (∀ invAlphaGUT eps t : ℝ,
      oneLoopInvAlpha y3 b3 t = invAlphaGUT * (1 + 2 * eps) →
      oneLoopInvAlpha y2 b2 t = invAlphaGUT * (1 - 3 * eps) →
      oneLoopInvAlpha y1 b1 t = invAlphaGUT * (1 - eps) →
      eps ≠ 0 ∧ t / (2 * Real.pi) = 18939 / 4400 ∧ eps < 0) ∧
    -- (3) Non-vacuity: an exact solution with ε < 0 exists
    (∃ invAlphaGUT eps t : ℝ,
      0 < invAlphaGUT ∧ eps < 0 ∧ 0 < t ∧
      oneLoopInvAlpha y3 b3 t = invAlphaGUT * (1 + 2 * eps) ∧
      oneLoopInvAlpha y2 b2 t = invAlphaGUT * (1 - 3 * eps) ∧
      oneLoopInvAlpha y1 b1 t = invAlphaGUT * (1 - eps)) := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hno0 : ∀ invAlphaGUT t : ℝ,
      oneLoopInvAlpha (847 / 100) (-7) t = invAlphaGUT →
      oneLoopInvAlpha (2959 / 100) (-(19 / 6)) t = invAlphaGUT →
      oneLoopInvAlpha (5902 / 100) (41 / 10) t = invAlphaGUT →
      False := by
    intro invAlphaGUT t h3 h2 h1
    unfold oneLoopInvAlpha at h3 h2 h1
    set u : ℝ := t / (2 * Real.pi) with hu
    have h3' : (847 / 100 : ℝ) + 7 * u = invAlphaGUT := by
      have : (-7 : ℝ) / (2 * Real.pi) * t = -(7 * u) := by rw [hu]; ring
      linarith
    have h2' : (2959 / 100 : ℝ) + (19 / 6 : ℝ) * u = invAlphaGUT := by
      have : (-(19 / 6 : ℝ)) / (2 * Real.pi) * t = -((19 / 6 : ℝ) * u) := by rw [hu]; ring
      linarith
    have h1' : (5902 / 100 : ℝ) - (41 / 10 : ℝ) * u = invAlphaGUT := by
      have : (41 / 10 : ℝ) / (2 * Real.pi) * t = (41 / 10 : ℝ) * u := by rw [hu]; ring
      linarith
    linarith
  refine ⟨hno0, ?_, ?_⟩
  · intro invAlphaGUT eps t h3 h2 h1
    have hne : eps ≠ 0 := by
      intro heps
      subst heps
      simp only [mul_zero, add_zero, sub_zero, mul_one] at h3 h2 h1
      exact hno0 invAlphaGUT t h3 h2 h1
    unfold oneLoopInvAlpha at h3 h2 h1
    set u : ℝ := t / (2 * Real.pi) with hu
    have h3' : (847 / 100 : ℝ) + 7 * u = invAlphaGUT * (1 + 2 * eps) := by
      have : (-7 : ℝ) / (2 * Real.pi) * t = -(7 * u) := by rw [hu]; ring
      linarith
    have h2' : (2959 / 100 : ℝ) + (19 / 6 : ℝ) * u = invAlphaGUT * (1 - 3 * eps) := by
      have : (-(19 / 6 : ℝ)) / (2 * Real.pi) * t = -((19 / 6 : ℝ) * u) := by rw [hu]; ring
      linarith
    have h1' : (5902 / 100 : ℝ) - (41 / 10 : ℝ) * u = invAlphaGUT * (1 - eps) := by
      have : (41 / 10 : ℝ) / (2 * Real.pi) * t = (41 / 10 : ℝ) * u := by rw [hu]; ring
      linarith
    have hu_eq : u = 18939 / 4400 := by
      -- Eliminate invAlphaGUT and invAlphaGUT * eps via 2*h3' + 3*h2' - 5*h1'
      linarith
    have hprod : invAlphaGUT * eps = -(40657 / 44000 : ℝ) := by
      -- h3' - h2' = 5 * invAlphaGUT * eps
      linarith
    have hinvGUT : invAlphaGUT = 444931 / 11000 := by
      -- h3' - 2 * hprod = invAlphaGUT
      linarith
    have heps_neg : eps < 0 := by nlinarith
    exact ⟨hne, hu_eq, heps_neg⟩
  · refine ⟨444931 / 11000, -(40657 / 1779724 : ℝ), (18939 / 4400 : ℝ) * (2 * Real.pi),
      by norm_num, by norm_num, by positivity, ?_, ?_, ?_⟩
    · unfold oneLoopInvAlpha; field_simp [h2pi]; ring
    · unfold oneLoopInvAlpha; field_simp [h2pi]; ring
    · unfold oneLoopInvAlpha; field_simp [h2pi]; ring

end EverythingIsALie.Gauge.RG