/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
import EverythingIsALie.Lie.Algebras.SimpleLieData
import EverythingIsALie.Lie.Representations.BranchingTables
import EverythingIsALie.Gauge.RG.ExtensionsAndRG

/-!
# Generalized Machacek–Vaughn 1- & 2-Loop Gauge RG Engine & Lyapunov Pole Bound

Formalizes two core renormalization-group engines over arbitrary compact reductive gauge
algebras `G : EverythingIsALie.Lie.Algebras.ReductiveGaugeAlgebra`:

1. **Computable `ℚ`-Exact Machacek–Vaughn 1- & 2-Loop Gauge Beta Engine:**
   - Generalized to arbitrary `G = (⨁_i 𝔤_i) ⊕ 𝔲(1)^k` with factor index
     `a : Fin G.minGaugeCouplingCount` (`C₂(G_a) = h^∨(𝔤_a)` for simple factors, `0` for `U(1)`).
   - Standard Machacek–Vaughn / Buttazzo–Degrassi sign convention (`dg_a / d ln μ = g_a³/(16π²) b_a + ...`,
     so `b_a < 0` is asymptotically free, matching `ExtensionsAndRG.smB3/smB2/smB1GUT`):
     * `b_a = -(11/3) C₂(G_a) + (2/3) ∑_W T_a(W) + (1/3) ∑_C T_a(C) + (1/6) ∑_R T_a(R)`
     * `B_{aa} = -(34/3) C₂(G_a)² + ∑_W T_a((10/3) C₂(G_a) + 2 C₂(R_a)) + ∑_C T_a((2/3) C₂(G_a) + 4 C₂(R_a))`
     * `B_{ab} = ∑_W 2 T_a C₂(R_b) + ∑_C 4 T_a C₂(R_b)` (`a ≠ b`), with real scalars weighted by `1/2`.
   - Kernel-checked textbook verifications for:
     * **Standard Model** (`smAlgebra`, 3 gen + 1 Higgs):
       `b = (-7, -19/6, 41/10)` and `B_SM = [[-26, 9/2, 11/10], [12, 35/6, 9/10], [44/5, 27/10, 199/50]]`.
     * **Simple GUTs** (`su5Algebra`, `so10Algebra`, `e6Algebra`): pure-gauge and 3-generation
       1-loop & 2-loop beta functions (`SU(5): -43/3`, `SO(10): -76/3`, `E₆: -38`).
     * **Pati–Salam** (`patiSalamAlgebra`): 3-generation chiral and 3-generation + bidoublet Higgs
       1-loop & 2-loop beta matrices with exact `SU(2)_L ↔ SU(2)_R` symmetry.

2. **Exact Calculus 2-Loop Lyapunov Time-to-Pole Theorem (`two_loop_lyapunov_pole_bound`):**
   - Ported cleanly via `HasDerivAt` and the Mean Value Theorem (`exists_hasDerivAt_eq_slope`)
     on `T(y) = y / C₀ - (C₁ / C₀²) ln(1 + C₀ y / C₁)`: any positive `C¹` solution `y(t) = α(t)⁻¹`
     obeying `y'(t) ≤ -C₀ - C₁ / y(t)` (`C₀, C₁ > 0`) satisfies `0 < T(y(Δt)) ≤ T(y(0)) - Δt`,
     forcing a finite-scale Landau pole strictly before `T(y(0))`.
-/

namespace EverythingIsALie.Gauge.RG
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie

/-! ### 1. Computable Machacek–Vaughn 1- & 2-Loop Engine on Arbitrary `ReductiveGaugeAlgebra` -/

/-- Spin/reality classification of a matter multiplet entering the gauge beta functions. -/
inductive FieldKind where
  | weylFermion
  | complexScalar
  | realScalar
  deriving DecidableEq, Repr

namespace FieldKind

/-- Reality multiplicity factor (`1/2` for real scalars, `1` for complex scalars and Weyl fermions). -/
def realFactor : FieldKind → ℚ
  | .weylFermion => 1
  | .complexScalar => 1
  | .realScalar => 1 / 2

/-- 1-loop Dynkin-index coefficient (after `realFactor` is applied). -/
def beta1Factor : FieldKind → ℚ
  | .weylFermion => 2 / 3
  | .complexScalar => 1 / 3
  | .realScalar => 1 / 3

/-- 2-loop diagonal gauge-Casimir coefficient multiplying `T_a · C₂(G_a)`. -/
def beta2GaugeCoeff : FieldKind → ℚ
  | .weylFermion => 10 / 3
  | .complexScalar => 2 / 3
  | .realScalar => 2 / 3

/-- 2-loop matter-Casimir coefficient multiplying `T_a · C₂(R_b)`. -/
def beta2MatterCoeff : FieldKind → ℚ
  | .weylFermion => 2
  | .complexScalar => 4
  | .realScalar => 4

end FieldKind

/-- Exact rational single-factor representation data `(dim R, T(R), C₂(R))`.
For an Abelian `U(1)` factor with normalized charge `q`, `dim = 1` and `T = C₂ = q²`. -/
structure FactorRep where
  dim : ℕ
  dynkin : ℚ
  casimir : ℚ
  deriving DecidableEq, Repr

namespace FactorRep

/-- Lift a simple-Lie-algebra `SimpleIrrepData` into a `FactorRep` using its exact Casimir `C₂(R)`. -/
def ofSimple (g : SimpleLieType) (r : SimpleIrrepData) : FactorRep :=
  ⟨r.dim, r.dynkin, r.casimir g⟩

/-- Abelian `U(1)` representation with canonically normalized charge `q`. -/
def ofU1 (q : ℚ) : FactorRep :=
  ⟨1, q ^ 2, q ^ 2⟩

/-- Abelian `U(1)` representation with charge `q` and explicit normalization factor `k` (`T = C₂ = k q²`). -/
def ofU1Norm (normFactor q : ℚ) : FactorRep :=
  ⟨1, normFactor * q ^ 2, normFactor * q ^ 2⟩

/-- GUT-normalized Standard Model hypercharge `U(1)_Y` representation (`k_Y = 3/5`). -/
def ofU1Y (Y : ℚ) : FactorRep :=
  ofU1Norm (3 / 5) Y

end FactorRep

/-- Adjoint quadratic Casimir `C₂(G_a)` of the `a`-th gauge factor of `G`:
equals the dual Coxeter number `h^∨` for simple factors (`a < G.simpleFactors.length`)
and `0` for Abelian `U(1)` factors. -/
def factorAdjointCasimir (G : ReductiveGaugeAlgebra) (a : Fin G.minGaugeCouplingCount) : ℚ :=
  match G.simpleFactors[a.val]? with
  | some g => (g.dualCoxeter : ℚ)
  | none => 0

/-- A matter multiplet charged under an arbitrary compact reductive gauge algebra `G`. -/
structure ReductiveField (G : ReductiveGaugeAlgebra) where
  kind : FieldKind
  mult : ℕ
  reps : Fin G.minGaugeCouplingCount → FactorRep

/-- Structurally recursive helper computing `∏_{j < k, j ≠ a} dims j` without division. -/
def prodOtherAux (n : ℕ) (dims : Fin n → ℕ) (a : ℕ) : (k : ℕ) → k ≤ n → ℕ
  | 0, _ => 1
  | k + 1, hk =>
    (if k = a then 1 else dims ⟨k, hk⟩) * prodOtherAux n dims a k (Nat.le_of_succ_le hk)

/-- Product of representation dimensions over all gauge factors `b ≠ a` (division-free). -/
def otherFactorDim {G : ReductiveGaugeAlgebra} (f : ReductiveField G)
    (a : Fin G.minGaugeCouplingCount) : ℕ :=
  prodOtherAux G.minGaugeCouplingCount (fun b => (f.reps b).dim) a.val
    G.minGaugeCouplingCount (Nat.le_refl _)

/-- Effective total Dynkin index `T_a^{eff}(f)` of a matter multiplet in gauge factor `a`
(includes multiplicity `mult`, spectator factor dimensions `∏_{b ≠ a} dim R_b`,
and the `1/2` weight for real scalars). -/
def effectiveDynkin {G : ReductiveGaugeAlgebra} (f : ReductiveField G)
    (a : Fin G.minGaugeCouplingCount) : ℚ :=
  f.kind.realFactor * (f.mult : ℚ) * (otherFactorDim f a : ℚ) * (f.reps a).dynkin

/-- Exact 1-loop Machacek–Vaughn gauge beta coefficient `b_a` (`b_a < 0` is asymptotically free):
`b_a = -(11/3) C₂(G_a) + (2/3) ∑_W T_a(W) + (1/3) ∑_C T_a(C) + (1/6) ∑_R T_a(R)`. -/
def reductiveBeta1 (G : ReductiveGaugeAlgebra) (fields : List (ReductiveField G))
    (a : Fin G.minGaugeCouplingCount) : ℚ :=
  -(11 / 3 : ℚ) * factorAdjointCasimir G a +
    (fields.map fun f => f.kind.beta1Factor * effectiveDynkin f a).sum

/-- Exact 2-loop gauge-only Machacek–Vaughn beta matrix entry `B_{ab}`:
- Diagonal: `B_{aa} = -(34/3) C₂(G_a)² + ∑_f T_a^{eff}(f) (c_G(f) C₂(G_a) + c_R(f) C₂(R_a))`
- Off-diagonal (`a ≠ b`): `B_{ab} = ∑_f c_R(f) T_a^{eff}(f) C₂(R_b)`. -/
def reductiveBeta2 (G : ReductiveGaugeAlgebra) (fields : List (ReductiveField G))
    (a b : Fin G.minGaugeCouplingCount) : ℚ :=
  let c2a := factorAdjointCasimir G a
  if a.val = b.val then
    -(34 / 3 : ℚ) * c2a ^ 2 +
      (fields.map fun f =>
        effectiveDynkin f a *
          (f.kind.beta2GaugeCoeff * c2a + f.kind.beta2MatterCoeff * (f.reps a).casimir)).sum
  else
    (fields.map fun f =>
      f.kind.beta2MatterCoeff * effectiveDynkin f a * (f.reps b).casimir).sum

/-! ### 2. Structural Properties of `reductiveBeta1` and `reductiveBeta2` -/

/-- Pure Yang–Mills 1-loop beta coefficient: `b_a = -(11/3) C₂(G_a)`. -/
theorem reductiveBeta1_pure_gauge (G : ReductiveGaugeAlgebra) (a : Fin G.minGaugeCouplingCount) :
    reductiveBeta1 G [] a = -(11 / 3 : ℚ) * factorAdjointCasimir G a := by
  simp [reductiveBeta1]

/-- Pure Yang–Mills 2-loop beta matrix: `-(34/3) C₂(G_a)²` on the diagonal and `0` off-diagonal. -/
theorem reductiveBeta2_pure_gauge (G : ReductiveGaugeAlgebra) (a b : Fin G.minGaugeCouplingCount) :
    reductiveBeta2 G [] a b =
      if a = b then -(34 / 3 : ℚ) * (factorAdjointCasimir G a) ^ 2 else 0 := by
  by_cases h : a = b
  · subst h
    simp [reductiveBeta2]
  · have hv : a.val ≠ b.val := fun hv => h (Fin.ext hv)
    simp [reductiveBeta2, h, hv]

/-- Adding a list of matter multiplets shifts `reductiveBeta1` additively by their Dynkin sum. -/
theorem reductiveBeta1_append (G : ReductiveGaugeAlgebra)
    (fs gs : List (ReductiveField G)) (a : Fin G.minGaugeCouplingCount) :
    reductiveBeta1 G (fs ++ gs) a =
      reductiveBeta1 G fs a + (gs.map fun f => f.kind.beta1Factor * effectiveDynkin f a).sum := by
  simp only [reductiveBeta1, List.map_append, List.sum_append]
  ring

/-! ### 3. Exact Tuple Builders & Textbook Model Verifications -/

/-- Computable 1-tuple indexing helper for simple gauge groups (`minGaugeCouplingCount = 1`). -/
def repVec1 {α : Type*} (a0 : α) : Fin 1 → α := fun _ => a0

/-- Computable 3-tuple indexing helper for 3-factor gauge groups (`minGaugeCouplingCount = 3`). -/
def repVec3 {α : Type*} (a0 a1 a2 : α) : Fin 3 → α := fun i =>
  match i.val with
  | 0 => a0
  | 1 => a1
  | _ => a2

private lemma prodOtherAux_one (dims : Fin 1 → ℕ) :
    prodOtherAux 1 dims 0 1 (le_refl _) = 1 := rfl

private lemma prodOtherAux_three_0 (dims : Fin 3 → ℕ) :
    prodOtherAux 3 dims 0 3 (le_refl _) = dims ⟨2, by omega⟩ * dims ⟨1, by omega⟩ := by
  simp [prodOtherAux]

private lemma prodOtherAux_three_1 (dims : Fin 3 → ℕ) :
    prodOtherAux 3 dims 1 3 (le_refl _) = dims ⟨2, by omega⟩ * dims ⟨0, by omega⟩ := by
  simp [prodOtherAux]

private lemma prodOtherAux_three_2 (dims : Fin 3 → ℕ) :
    prodOtherAux 3 dims 2 3 (le_refl _) = dims ⟨1, by omega⟩ * dims ⟨0, by omega⟩ := by
  simp [prodOtherAux]

instance : NeZero ReductiveGaugeAlgebra.smAlgebra.minGaugeCouplingCount := ⟨by decide⟩
instance : NeZero ReductiveGaugeAlgebra.su5Algebra.minGaugeCouplingCount := ⟨by decide⟩
instance : NeZero ReductiveGaugeAlgebra.so10Algebra.minGaugeCouplingCount := ⟨by decide⟩
instance : NeZero ReductiveGaugeAlgebra.e6Algebra.minGaugeCouplingCount := ⟨by decide⟩
instance : NeZero ReductiveGaugeAlgebra.patiSalamAlgebra.minGaugeCouplingCount := ⟨by decide⟩

/-! #### 3a. Standard Model (`smAlgebra`: `0 = SU(3)_c`, `1 = SU(2)_L`, `2 = U(1)_Y`) -/

/-- Standard Model matter content on `smAlgebra` (`3` chiral generations + `1` complex Higgs doublet). -/
def smFields : List (ReductiveField ReductiveGaugeAlgebra.smAlgebra) :=
  let r3_1 := FactorRep.ofSimple SimpleLieType.su3 su3_1
  let r3_3 := FactorRep.ofSimple SimpleLieType.su3 su3_3
  let r3_3b := FactorRep.ofSimple SimpleLieType.su3 su3_3bar
  let r2_1 := FactorRep.ofSimple SimpleLieType.su2 su2_1
  let r2_2 := FactorRep.ofSimple SimpleLieType.su2 su2_2
  [ ⟨.weylFermion, 3, repVec3 r3_3  r2_2 (FactorRep.ofU1Y (1 / 6))⟩,      -- Q_L
    ⟨.weylFermion, 3, repVec3 r3_3b r2_1 (FactorRep.ofU1Y (-(2 / 3)))⟩,   -- u_R^c
    ⟨.weylFermion, 3, repVec3 r3_3b r2_1 (FactorRep.ofU1Y (1 / 3))⟩,      -- d_R^c
    ⟨.weylFermion, 3, repVec3 r3_1  r2_2 (FactorRep.ofU1Y (-(1 / 2)))⟩,   -- L_L
    ⟨.weylFermion, 3, repVec3 r3_1  r2_1 (FactorRep.ofU1Y 1)⟩,            -- e_R^c
    ⟨.complexScalar, 1, repVec3 r3_1 r2_2 (FactorRep.ofU1Y (1 / 2))⟩ ]    -- H

/-- **Exact Textbook Standard Model 1-Loop Beta Verification:**
`(b₃, b₂, b₁^{GUT}) = (-7, -19/6, 41/10)`, matching `ExtensionsAndRG.smB3/smB2/smB1GUT`. -/
theorem sm_one_loop_beta_exact :
    reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra smFields 0 = smB3 ∧
    reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra smFields 1 = smB2 ∧
    reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra smFields 2 = smB1GUT ∧
    reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra smFields 0 = -7 ∧
    reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra smFields 1 = -(19 / 6) ∧
    reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra smFields 2 = 41 / 10 := by
  simp [reductiveBeta1, factorAdjointCasimir, effectiveDynkin, otherFactorDim,
    prodOtherAux_three_0, prodOtherAux_three_1, prodOtherAux_three_2,
    FieldKind.realFactor, FieldKind.beta1Factor, FactorRep.ofSimple, FactorRep.ofU1Y,
    FactorRep.ofU1Norm, SimpleIrrepData.casimir, repVec3,
    ReductiveGaugeAlgebra.smAlgebra, ReductiveGaugeAlgebra.minGaugeCouplingCount,
    SimpleLieType.su3, SimpleLieType.su2, SimpleLieType.dim, SimpleLieType.dualCoxeter,
    smFields, smB3, smB2, smB1GUT, su3_1, su3_3, su3_3bar, su2_1, su2_2]
  norm_num

/-- **Exact Textbook Standard Model 2-Loop Beta Matrix Verification (`B_SM`):**
In `smAlgebra` factor order `(0 = SU(3)_c, 1 = SU(2)_L, 2 = U(1)_Y^{GUT})`:
`B_SM = [[-26, 9/2, 11/10], [12, 35/6, 9/10], [44/5, 27/10, 199/50]]`. -/
theorem sm_two_loop_beta_matrix_exact :
    (reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 0 0 = -26 ∧
      reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 0 1 = 9 / 2 ∧
      reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 0 2 = 11 / 10) ∧
    (reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 1 0 = 12 ∧
      reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 1 1 = 35 / 6 ∧
      reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 1 2 = 9 / 10) ∧
    (reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 2 0 = 44 / 5 ∧
      reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 2 1 = 27 / 10 ∧
      reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 2 2 = 199 / 50) := by
  simp [reductiveBeta2, factorAdjointCasimir, effectiveDynkin, otherFactorDim,
    prodOtherAux_three_0, prodOtherAux_three_1, prodOtherAux_three_2,
    FieldKind.realFactor, FieldKind.beta2GaugeCoeff, FieldKind.beta2MatterCoeff,
    FactorRep.ofSimple, FactorRep.ofU1Y, FactorRep.ofU1Norm, SimpleIrrepData.casimir, repVec3,
    ReductiveGaugeAlgebra.smAlgebra, ReductiveGaugeAlgebra.minGaugeCouplingCount,
    SimpleLieType.su3, SimpleLieType.su2, SimpleLieType.dim, SimpleLieType.dualCoxeter,
    smFields, su3_1, su3_3, su3_3bar, su2_1, su2_2]
  norm_num

/-! #### 3b. Simple Chiral GUTs: `SU(5)`, `SO(10)`, `E₆` (Pure Gauge & 3 Generations) -/

/-- `3` chiral generations `3 × (5̄ ⊕ 10)` in `SU(5)`. -/
def su5ThreeGenFields : List (ReductiveField ReductiveGaugeAlgebra.su5Algebra) :=
  [ ⟨.weylFermion, 3, repVec1 (FactorRep.ofSimple SimpleLieType.su5 su5_5bar)⟩,
    ⟨.weylFermion, 3, repVec1 (FactorRep.ofSimple SimpleLieType.su5 su5_10)⟩ ]

/-- `3` chiral generations `3 × 16` in `SO(10)`. -/
def so10ThreeGenFields : List (ReductiveField ReductiveGaugeAlgebra.so10Algebra) :=
  [ ⟨.weylFermion, 3, repVec1 (FactorRep.ofSimple SimpleLieType.so10 so10_16)⟩ ]

/-- `3` chiral generations `3 × 27` in `E₆`. -/
def e6ThreeGenFields : List (ReductiveField ReductiveGaugeAlgebra.e6Algebra) :=
  [ ⟨.weylFermion, 3, repVec1 (FactorRep.ofSimple SimpleLieType.E6 e6_27)⟩ ]

/-- Exact `SU(5)` pure-gauge (`-55/3`) and 3-generation (`-43/3`) 1-loop & 2-loop beta coefficients. -/
theorem su5_3gen_beta1 :
    reductiveBeta1 ReductiveGaugeAlgebra.su5Algebra [] 0 = -(55 / 3) ∧
    reductiveBeta1 ReductiveGaugeAlgebra.su5Algebra su5ThreeGenFields 0 = -(43 / 3) ∧
    reductiveBeta2 ReductiveGaugeAlgebra.su5Algebra su5ThreeGenFields 0 0 = -(2156 / 15) := by
  simp [reductiveBeta1, reductiveBeta2, factorAdjointCasimir, effectiveDynkin, otherFactorDim,
    prodOtherAux_one, FieldKind.realFactor, FieldKind.beta1Factor, FieldKind.beta2GaugeCoeff,
    FieldKind.beta2MatterCoeff, FactorRep.ofSimple, SimpleIrrepData.casimir, repVec1,
    ReductiveGaugeAlgebra.su5Algebra, ReductiveGaugeAlgebra.minGaugeCouplingCount,
    SimpleLieType.su5, SimpleLieType.dim, SimpleLieType.dualCoxeter,
    su5ThreeGenFields, su5_5bar, su5_10]
  norm_num

/-- Exact `SO(10)` pure-gauge (`-88/3`) and 3-generation (`-76/3`) 1-loop & 2-loop beta coefficients. -/
theorem so10_3gen_beta1 :
    reductiveBeta1 ReductiveGaugeAlgebra.so10Algebra [] 0 = -(88 / 3) ∧
    reductiveBeta1 ReductiveGaugeAlgebra.so10Algebra so10ThreeGenFields 0 = -(76 / 3) ∧
    reductiveBeta2 ReductiveGaugeAlgebra.so10Algebra so10ThreeGenFields 0 0 = -(2987 / 6) := by
  simp [reductiveBeta1, reductiveBeta2, factorAdjointCasimir, effectiveDynkin, otherFactorDim,
    prodOtherAux_one, FieldKind.realFactor, FieldKind.beta1Factor, FieldKind.beta2GaugeCoeff,
    FieldKind.beta2MatterCoeff, FactorRep.ofSimple, SimpleIrrepData.casimir, repVec1,
    ReductiveGaugeAlgebra.so10Algebra, ReductiveGaugeAlgebra.minGaugeCouplingCount,
    SimpleLieType.so10, SimpleLieType.dim, SimpleLieType.dualCoxeter,
    so10ThreeGenFields, so10_16]
  norm_num

/-- Exact `E₆` pure-gauge (`-44`) and 3-generation (`-38`) 1-loop & 2-loop (`-1116`) beta coefficients. -/
theorem e6_3gen_beta1 :
    reductiveBeta1 ReductiveGaugeAlgebra.e6Algebra [] 0 = -44 ∧
    reductiveBeta1 ReductiveGaugeAlgebra.e6Algebra e6ThreeGenFields 0 = -38 ∧
    reductiveBeta2 ReductiveGaugeAlgebra.e6Algebra e6ThreeGenFields 0 0 = -1116 := by
  simp [reductiveBeta1, reductiveBeta2, factorAdjointCasimir, effectiveDynkin, otherFactorDim,
    prodOtherAux_one, FieldKind.realFactor, FieldKind.beta1Factor, FieldKind.beta2GaugeCoeff,
    FieldKind.beta2MatterCoeff, FactorRep.ofSimple, SimpleIrrepData.casimir, repVec1,
    ReductiveGaugeAlgebra.e6Algebra, ReductiveGaugeAlgebra.minGaugeCouplingCount,
    SimpleLieType.dim, SimpleLieType.dualCoxeter,
    e6ThreeGenFields, e6_27]
  norm_num

/-! #### 3c. Pati–Salam (`patiSalamAlgebra`: `0 = SU(4)_c`, `1 = SU(2)_L`, `2 = SU(2)_R`) -/

/-- `3` chiral Pati–Salam generations: `3 × [(4, 2, 1) ⊕ (4̄, 1, 2)]`. -/
def patiSalam3GenFields : List (ReductiveField ReductiveGaugeAlgebra.patiSalamAlgebra) :=
  let r4_4 := FactorRep.ofSimple SimpleLieType.su4 su4_4
  let r4_4b := FactorRep.ofSimple SimpleLieType.su4 su4_4bar
  let r2_1 := FactorRep.ofSimple SimpleLieType.su2 su2_1
  let r2_2 := FactorRep.ofSimple SimpleLieType.su2 su2_2
  [ ⟨.weylFermion, 3, repVec3 r4_4  r2_2 r2_1⟩,
    ⟨.weylFermion, 3, repVec3 r4_4b r2_1 r2_2⟩ ]

/-- Minimal Pati–Salam `3` generations + `1` complex Higgs bidoublet `Φ = (1, 2, 2)`. -/
def patiSalam3GenBidoubletFields : List (ReductiveField ReductiveGaugeAlgebra.patiSalamAlgebra) :=
  patiSalam3GenFields ++
    [ ⟨.complexScalar, 1, repVec3
        (FactorRep.ofSimple SimpleLieType.su4 su4_1)
        (FactorRep.ofSimple SimpleLieType.su2 su2_2)
        (FactorRep.ofSimple SimpleLieType.su2 su2_2)⟩ ]

/-- Exact 1-loop and 2-loop Pati–Salam beta functions for `3` chiral generations
`3 × [(4, 2, 1) ⊕ (4̄, 1, 2)]` (displaying exact `SU(2)_L ↔ SU(2)_R` parity symmetry). -/
theorem pati_salam_3gen_beta1_beta2 :
    (reductiveBeta1 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenFields 0 = -(32 / 3) ∧
      reductiveBeta1 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenFields 1 = -(10 / 3) ∧
      reductiveBeta1 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenFields 2 = -(10 / 3)) ∧
    (reductiveBeta2 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenFields 0 0 = -(473 / 6) ∧
      reductiveBeta2 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenFields 0 1 = 9 / 2 ∧
      reductiveBeta2 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenFields 0 2 = 9 / 2) ∧
    (reductiveBeta2 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenFields 1 0 = 45 / 2 ∧
      reductiveBeta2 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenFields 1 1 = 11 / 3 ∧
      reductiveBeta2 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenFields 1 2 = 0) ∧
    (reductiveBeta2 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenFields 2 0 = 45 / 2 ∧
      reductiveBeta2 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenFields 2 1 = 0 ∧
      reductiveBeta2 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenFields 2 2 = 11 / 3) := by
  simp [reductiveBeta1, reductiveBeta2, factorAdjointCasimir, effectiveDynkin, otherFactorDim,
    prodOtherAux_three_0, prodOtherAux_three_1, prodOtherAux_three_2,
    FieldKind.realFactor, FieldKind.beta1Factor, FieldKind.beta2GaugeCoeff,
    FieldKind.beta2MatterCoeff, FactorRep.ofSimple, SimpleIrrepData.casimir, repVec3,
    ReductiveGaugeAlgebra.patiSalamAlgebra, ReductiveGaugeAlgebra.minGaugeCouplingCount,
    SimpleLieType.su4, SimpleLieType.su2, SimpleLieType.dim, SimpleLieType.dualCoxeter,
    patiSalam3GenFields, su4_4, su4_4bar, su2_1, su2_2]
  norm_num

/-- Exact 1-loop and 2-loop Pati–Salam beta functions with `3` chiral generations plus
a complex bidoublet Higgs `(1, 2, 2)`. -/
theorem pati_salam_3gen_bidoublet_beta1_beta2 :
    (reductiveBeta1 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenBidoubletFields 0 = -(32 / 3) ∧
      reductiveBeta1 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenBidoubletFields 1 = -3 ∧
      reductiveBeta1 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenBidoubletFields 2 = -3) ∧
    (reductiveBeta2 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenBidoubletFields 1 1 = 8 ∧
      reductiveBeta2 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenBidoubletFields 1 2 = 3 ∧
      reductiveBeta2 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenBidoubletFields 2 1 = 3 ∧
      reductiveBeta2 ReductiveGaugeAlgebra.patiSalamAlgebra patiSalam3GenBidoubletFields 2 2 = 8) := by
  simp only [patiSalam3GenBidoubletFields, patiSalam3GenFields, List.cons_append, List.nil_append]
  simp [reductiveBeta1, reductiveBeta2, factorAdjointCasimir, effectiveDynkin, otherFactorDim,
    prodOtherAux_three_0, prodOtherAux_three_1, prodOtherAux_three_2,
    FieldKind.realFactor, FieldKind.beta1Factor, FieldKind.beta2GaugeCoeff,
    FieldKind.beta2MatterCoeff, FactorRep.ofSimple, SimpleIrrepData.casimir, repVec3,
    ReductiveGaugeAlgebra.patiSalamAlgebra, ReductiveGaugeAlgebra.minGaugeCouplingCount,
    SimpleLieType.su4, SimpleLieType.su2, SimpleLieType.dim, SimpleLieType.dualCoxeter,
    su4_1, su4_4, su4_4bar, su2_1, su2_2]
  norm_num

/-! ### 4. Exact 2-Loop Lyapunov Time-to-Pole Theorem (`HasDerivAt` + MVT) -/

noncomputable section

/-- Exact 1-loop-trajectory 2-loop logarithmic shift integral `(1/b) ln(a₀ + b(t - t₀))`,
verified via `HasDerivAt`. -/
lemma two_loop_log_integral_hasDerivAt (a0 b t0 t : ℝ) (hb : b ≠ 0)
    (ha : 0 < a0 + b * (t - t0)) :
    HasDerivAt (fun x => Real.log (a0 + b * (x - t0)) / b) (1 / (a0 + b * (t - t0))) t := by
  have hlin : HasDerivAt (fun x => a0 + b * (x - t0)) b t := by
    have h1 : HasDerivAt (fun x => x - t0) 1 t := (hasDerivAt_id t).sub_const t0
    have h2 : HasDerivAt (fun x => b * (x - t0)) (b * 1) t := h1.const_mul b
    simpa using h2.const_add a0
  have hlog : HasDerivAt (fun x => Real.log (a0 + b * (x - t0))) (b / (a0 + b * (t - t0))) t :=
    hlin.log (ne_of_gt ha)
  have hdiv := hlog.div_const b
  exact hdiv.congr_deriv (by field_simp [hb, ne_of_gt ha])

/-- Exact closed-form Lyapunov time-to-pole functional
`T(y) = y / C₀ - (C₁ / C₀²) ln(1 + C₀ y / C₁)` for the 2-loop inverse-coupling differential
inequality `y'(t) ≤ -C₀ - C₁ / y(t)` (`y(t) = α(t)⁻¹`, `C₀, C₁ > 0`). -/
def lyapPoleTime (C0 C1 y : ℝ) : ℝ :=
  y / C0 - (C1 / C0 ^ 2) * Real.log (1 + C0 * y / C1)

lemma lyapPoleTime_zero (C0 C1 : ℝ) : lyapPoleTime C0 C1 0 = 0 := by
  unfold lyapPoleTime
  simp

/-- Exact derivative `dT/dy = y / (C₁ + C₀ y)` on `y ≥ 0`. -/
lemma lyapPoleTime_hasDerivAt {C0 C1 y : ℝ} (hC0 : 0 < C0) (hC1 : 0 < C1) (hy : 0 ≤ y) :
    HasDerivAt (lyapPoleTime C0 C1) (y / (C1 + C0 * y)) y := by
  have harg : 0 < 1 + C0 * y / C1 := by positivity
  have h1 : HasDerivAt (fun t => t / C0) (1 / C0) y := (hasDerivAt_id y).div_const C0
  have h2 : HasDerivAt (fun t => 1 + C0 * t / C1) (C0 / C1) y := by
    have ha : HasDerivAt (fun t => C0 * t / C1) (C0 * 1 / C1) y :=
      ((hasDerivAt_id y).const_mul C0).div_const C1
    simpa using ha.const_add 1
  have h3 : HasDerivAt (fun t => Real.log (1 + C0 * t / C1)) ((C0 / C1) / (1 + C0 * y / C1)) y :=
    h2.log (ne_of_gt harg)
  have h4 : HasDerivAt (fun t => (C1 / C0 ^ 2) * Real.log (1 + C0 * t / C1))
      ((C1 / C0 ^ 2) * ((C0 / C1) / (1 + C0 * y / C1))) y := h3.const_mul (C1 / C0 ^ 2)
  have hsub := h1.sub h4
  show HasDerivAt (fun t => t / C0 - (C1 / C0 ^ 2) * Real.log (1 + C0 * t / C1))
    (y / (C1 + C0 * y)) y
  exact hsub.congr_deriv (by
    have hden : C1 + C0 * y ≠ 0 := by positivity
    field_simp [ne_of_gt hC0, ne_of_gt hC1, hden]
    ring)

/-- `lyapPoleTime C0 C1` is strictly increasing on `[0, ∞)` whenever `C₀, C₁ > 0`. -/
lemma lyapPoleTime_strictMono {C0 C1 : ℝ} (hC0 : 0 < C0) (hC1 : 0 < C1) :
    StrictMonoOn (lyapPoleTime C0 C1) (Set.Ici 0) := by
  intro a ha b hb hab
  have hcont : ContinuousOn (lyapPoleTime C0 C1) (Set.Icc a b) := fun x hx =>
    (lyapPoleTime_hasDerivAt hC0 hC1 (le_trans ha hx.1)).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (lyapPoleTime C0 C1) (x / (C1 + C0 * x)) x := fun x hx =>
    lyapPoleTime_hasDerivAt hC0 hC1 (le_trans ha (le_of_lt hx.1))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (lyapPoleTime C0 C1)
    (fun x => x / (C1 + C0 * x)) hab hcont hdiff
  have hc_pos : 0 < c := lt_of_le_of_lt ha hc.1
  have hderiv_pos : 0 < c / (C1 + C0 * c) := by positivity
  rw [eq_div_iff (by linarith)] at hslope
  nlinarith

/-- **Exact 2-Loop Lyapunov Time-to-Pole Theorem:**
For any `C¹` positive solution `y(t) = α(t)⁻¹ > 0` on `[0, Δt]` obeying the 2-loop
differential inequality `y'(t) ≤ -C₀ - C₁ / y(t)` (`C₀, C₁ > 0`, `Δt > 0`),
`0 < T(y(Δt)) ≤ T(y(0)) - Δt`. -/
theorem two_loop_lyapunov_pole_bound
    {C0 C1 Δt : ℝ} (hC0 : 0 < C0) (hC1 : 0 < C1) (hΔ : 0 < Δt)
    {y y' : ℝ → ℝ}
    (hy_pos : ∀ t ∈ Set.Icc 0 Δt, 0 < y t)
    (hderiv : ∀ t ∈ Set.Icc 0 Δt, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Set.Icc 0 Δt, y' t ≤ -C0 - C1 / y t) :
    0 < lyapPoleTime C0 C1 (y Δt) ∧
    lyapPoleTime C0 C1 (y Δt) ≤ lyapPoleTime C0 C1 (y 0) - Δt := by
  let f : ℝ → ℝ := fun t => lyapPoleTime C0 C1 (y t)
  let f' : ℝ → ℝ := fun t => (y t / (C1 + C0 * y t)) * y' t
  have hf_deriv : ∀ t ∈ Set.Icc 0 Δt, HasDerivAt f (f' t) t := fun t ht =>
    (lyapPoleTime_hasDerivAt hC0 hC1 (le_of_lt (hy_pos t ht))).comp t (hderiv t ht)
  have hf_cont : ContinuousOn f (Set.Icc 0 Δt) := fun t ht =>
    (hf_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hΔ hf_cont
    (fun t ht => hf_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  have hc_mem : c ∈ Set.Icc 0 Δt := ⟨le_of_lt hc.1, le_of_lt hc.2⟩
  have hyc : 0 < y c := hy_pos c hc_mem
  have hfc_le : f' c ≤ -1 := by
    dsimp only [f']
    have h1 := hineq c hc_mem
    have hden_pos : 0 < C1 + C0 * y c := by positivity
    have hfac_pos : 0 < y c / (C1 + C0 * y c) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hfac_pos)
    have hsimp : (y c / (C1 + C0 * y c)) * (-C0 - C1 / y c) = -1 := by
      field_simp [ne_of_gt hyc, ne_of_gt hden_pos]
      ring
    linarith
  have hpos_end : 0 < lyapPoleTime C0 C1 (y Δt) := by
    rw [← lyapPoleTime_zero C0 C1]
    exact lyapPoleTime_strictMono hC0 hC1 (by norm_num) (le_of_lt (hy_pos Δt ⟨le_of_lt hΔ, le_rfl⟩))
      (hy_pos Δt ⟨le_of_lt hΔ, le_rfl⟩)
  have hdiff_le : f Δt - f 0 ≤ -Δt := by
    rw [eq_div_iff (by linarith)] at hslope
    nlinarith
  exact ⟨hpos_end, by dsimp only [f] at hdiff_le; linarith⟩

/-- **Finite-Scale 2-Loop Landau-Pole Blowup Corollary:**
If `T(y(0)) ≤ Δt`, NO positive `C¹` solution of `y'(t) ≤ -C₀ - C₁ / y(t)` can survive
on `[0, Δt]`: the coupling hits a Landau pole strictly before `Δt`. -/
theorem two_loop_landau_pole_blowup
    {C0 C1 Δt : ℝ} (hC0 : 0 < C0) (hC1 : 0 < C1) (hΔ : 0 < Δt)
    {y y' : ℝ → ℝ}
    (hy_pos : ∀ t ∈ Set.Icc 0 Δt, 0 < y t)
    (hderiv : ∀ t ∈ Set.Icc 0 Δt, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Set.Icc 0 Δt, y' t ≤ -C0 - C1 / y t)
    (hblow : lyapPoleTime C0 C1 (y 0) ≤ Δt) :
    False := by
  have h := two_loop_lyapunov_pole_bound hC0 hC1 hΔ hy_pos hderiv hineq
  linarith

/-- **2-Loop Perturbativity Upper-Bound Corollary:**
Whenever `0 ≤ yMax` and `T(y(0)) - Δt < T(yMax)`, any surviving positive solution obeys
`y(Δt) < yMax` (forcing strong coupling `α(Δt) > yMax⁻¹`). -/
theorem two_loop_lyapunov_upper_bound
    {C0 C1 Δt yMax : ℝ} (hC0 : 0 < C0) (hC1 : 0 < C1) (hΔ : 0 < Δt) (hyMax : 0 ≤ yMax)
    {y y' : ℝ → ℝ}
    (hy_pos : ∀ t ∈ Set.Icc 0 Δt, 0 < y t)
    (hderiv : ∀ t ∈ Set.Icc 0 Δt, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Set.Icc 0 Δt, y' t ≤ -C0 - C1 / y t)
    (hTlt : lyapPoleTime C0 C1 (y 0) - Δt < lyapPoleTime C0 C1 yMax) :
    y Δt < yMax := by
  have h := two_loop_lyapunov_pole_bound hC0 hC1 hΔ hy_pos hderiv hineq
  have hy_end : 0 < y Δt := hy_pos Δt ⟨le_of_lt hΔ, le_rfl⟩
  by_contra hge
  push Not at hge
  have hle := (lyapPoleTime_strictMono hC0 hC1).monotoneOn hyMax (le_of_lt hy_end) hge
  linarith

/-- Non-vacuity witness for `two_loop_lyapunov_pole_bound`: the explicit positive trajectory
`y(t) = 2 - 3t` on `[0, 1/3]` satisfies `y'(t) = -3 ≤ -1 - 1 / y(t)` (`C₀ = C₁ = 1`). -/
theorem two_loop_lyapunov_nonvacuity_witness :
    ∃ (y y' : ℝ → ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), 0 < y t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), HasDerivAt y (y' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), y' t ≤ -1 - 1 / y t) := by
  refine ⟨fun t => 2 - 3 * t, fun _ => -3, ?_, ?_, ?_⟩
  · intro t ht
    linarith [ht.1, ht.2]
  · intro t _
    have h1 : HasDerivAt (fun x : ℝ => 3 * x) (3 * 1) t := (hasDerivAt_id t).const_mul 3
    have h2 : HasDerivAt (fun x : ℝ => (2 : ℝ) - 3 * x) (0 - 3 * 1) t :=
      (hasDerivAt_const t (2 : ℝ)).sub h1
    simpa using h2
  · intro t ht
    have hy1 : (1 : ℝ) ≤ 2 - 3 * t := by linarith [ht.2]
    have hdiv : 1 / (2 - 3 * t) ≤ (1 : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith

end

end EverythingIsALie.Gauge.RG