/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Gauge.RG.MachacekVaughnRG
import EverythingIsALie.Translators.Models.YukawaCoupledTwoLoopRG

/-!
# First-Principles MSSM 1- & 2-Loop Gauge and Yukawa Beta Derivation and `MS̄ → DR̄` Conversion

Derives every MSSM 1-loop and 2-loop gauge and third-generation Yukawa beta coefficient directly
from the MSSM chiral and vector superfield representations
`3 × (Q, u^c, d^c, L, e^c) + H_u + H_d + gauginos` on `ReductiveGaugeAlgebra.smAlgebra`,
together with the explicit 1-loop `MS̄ → DR̄` gauge-coupling scheme conversion:

1. **1-Loop MSSM Gauge Betas (`mssm_one_loop_beta_derived`):**
   - Expanding every chiral superfield into `1` Weyl fermion + `1` complex scalar and adding the
     adjoint Weyl gauginos `(8, 1)_0 ⊕ (1, 3)_0` feeds directly into
     `SymmetryPhysics.Gauge.RG.reductiveBeta1 smAlgebra`, deriving
     `(b₁^{GUT}, b₂, b₃) = (33/5, 1, -3)` with zero hardcoded coefficients.
2. **2-Loop MSSM Gauge Matrix (`mssm_two_loop_gauge_matrix_derived`):**
   - Adding the exact gaugino-matter-sfermion Yukawa feedback
     `-2 S₂^a(Φ) (δ_{ab} C₂(G_a) + C₂^b(Φ))` to `reductiveBeta2 smAlgebra mssmFieldsOnSM`
     yields identically the Martin–Vaughn (1994) `N = 1` superfield formula
     `B_{ab} = -6 C₂(G_a)² δ_{ab} + ∑_Φ S₂^a(Φ) (2 C₂(G_a) δ_{ab} + 4 C₂^b(Φ))`,
     evaluating to `((199/25, 27/5, 88/5), (9/5, 25, 24), (11/5, 9, 14))`.
3. **2-Loop Yukawa Feedback into Gauge Running (`mssm_two_loop_yukawa_gauge_derived`):**
   - Derived from the superpotential triplets `(Q, u^c, H_u)`, `(Q, d^c, H_d)`, `(L, e^c, H_d)` via
     `c_a = (2 / d(G_a)) N_c ∑_{Φ} C₂^a(Φ)`, yielding
     `(26/5, 6, 4) y_t² + (14/5, 6, 4) y_b² + (18/5, 2, 0) y_τ²`.
4. **1- & 2-Loop MSSM Yukawa Beta Functions (`mssm_yukawa_betas_derived`):**
   - Derived directly from the chiral anomalous dimensions `γ_Φ^{(1)}` and `γ_Φ^{(2)}`
     (Martin–Vaughn 1994, *Phys. Rev. D* **50**, 2282), matching every 1-loop and 2-loop
     `(y⁴, g² y², g⁴)` term of `(y_t, y_b, y_τ)`.
   - Proves `γ₁^{MSSM}(y_b) - γ₁^{MSSM}(y_τ) = y_t² + 3 y_b² - 3 y_τ² + (4/3) g₁² - (16/3) g₃²`,
     contrasting the sign flip on `y_t²` and weaker QCD drive against the SM.
5. **Explicit 1-Loop `MS̄ → DR̄` Scheme Conversion (`msbar_to_drbar_exact`):**
   - `α_i⁻¹(DR̄) = α_i⁻¹(MS̄) - C₂(G_i) / (12π)` with shifts `(0, 1/(6π), 1/(4π))` and certified
     rational enclosures.
-/

open SymmetryPhysics.Gauge.RG
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.Lie.Representations
open EverythingIsALie.Translators

namespace EverythingIsALie.Occam.SUSYUnificationOccam

/-! ## 1. MSSM Chiral & Vector Superfield Representations on `smAlgebra` -/

/-- Index reversal between GUT order `(0 = U(1)_Y, 1 = SU(2)_L, 2 = SU(3)_c)` and `smAlgebra`
order `(0 = SU(3)_c, 1 = SU(2)_L, 2 = U(1)_Y)`. -/
def gutToSMIdx (i : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => 2
  | 1 => 1
  | _ => 0

/-- Adjoint Casimir `C₂(G_i)` in GUT order `(U(1)_Y, SU(2)_L, SU(3)_c)` derived from
`factorAdjointCasimir smAlgebra`. -/
def mssmC2G (i : Fin 3) : ℚ :=
  factorAdjointCasimir ReductiveGaugeAlgebra.smAlgebra (gutToSMIdx i)

/-- Adjoint dimension `d(G_i)` in GUT order `(U(1)_Y, SU(2)_L, SU(3)_c)` (`1, 3, 8`). -/
def mssmAdjDim (i : Fin 3) : ℚ :=
  match ReductiveGaugeAlgebra.smAlgebra.simpleFactors[(gutToSMIdx i).val]? with
  | some g => (g.dim : ℚ)
  | none => 1

/-- Enumeration of the 7 MSSM chiral superfield species. -/
inductive MSSMChiralId where
  | Q | uC | dC | L | eC | Hu | Hd
  deriving DecidableEq, Repr

/-- A chiral superfield multiplet under `G_SM = U(1)_Y^{GUT} × SU(2)_L × SU(3)_c`. -/
structure ChiralSuperfield where
  id : MSSMChiralId
  mult : ℕ
  repsGUT : Fin 3 → FactorRep

/-- Exact representation data of each MSSM chiral superfield in GUT order `(U(1)_Y, SU(2)_L, SU(3)_c)`. -/
def mssmChiralRep : MSSMChiralId → Fin 3 → FactorRep
  | .Q  => repVec3 (FactorRep.ofU1Y (1 / 6))    (FactorRep.ofSimple .su2 su2_2) (FactorRep.ofSimple .su3 su3_3)
  | .uC => repVec3 (FactorRep.ofU1Y (-(2 / 3))) (FactorRep.ofSimple .su2 su2_1) (FactorRep.ofSimple .su3 su3_3bar)
  | .dC => repVec3 (FactorRep.ofU1Y (1 / 3))    (FactorRep.ofSimple .su2 su2_1) (FactorRep.ofSimple .su3 su3_3bar)
  | .L  => repVec3 (FactorRep.ofU1Y (-(1 / 2))) (FactorRep.ofSimple .su2 su2_2) (FactorRep.ofSimple .su3 su3_1)
  | .eC => repVec3 (FactorRep.ofU1Y 1)          (FactorRep.ofSimple .su2 su2_1) (FactorRep.ofSimple .su3 su3_1)
  | .Hu => repVec3 (FactorRep.ofU1Y (1 / 2))    (FactorRep.ofSimple .su2 su2_2) (FactorRep.ofSimple .su3 su3_1)
  | .Hd => repVec3 (FactorRep.ofU1Y (-(1 / 2))) (FactorRep.ofSimple .su2 su2_2) (FactorRep.ofSimple .su3 su3_1)

/-- Complete MSSM chiral superfield content: `3 × (Q, u^c, d^c, L, e^c) + H_u + H_d`. -/
def mssmChiralSuperfields : List ChiralSuperfield :=
  [ ⟨.Q,  3, mssmChiralRep .Q⟩,
    ⟨.uC, 3, mssmChiralRep .uC⟩,
    ⟨.dC, 3, mssmChiralRep .dC⟩,
    ⟨.L,  3, mssmChiralRep .L⟩,
    ⟨.eC, 3, mssmChiralRep .eC⟩,
    ⟨.Hu, 1, mssmChiralRep .Hu⟩,
    ⟨.Hd, 1, mssmChiralRep .Hd⟩ ]

/-- Expand a chiral superfield into its component Weyl fermion + complex scalar on `smAlgebra`. -/
def chiralToComponentFields (φ : ChiralSuperfield) :
    List (ReductiveField ReductiveGaugeAlgebra.smAlgebra) :=
  let repsSM : Fin 3 → FactorRep := fun a => φ.repsGUT (gutToSMIdx a)
  [ ⟨.weylFermion, φ.mult, repsSM⟩, ⟨.complexScalar, φ.mult, repsSM⟩ ]

/-- MSSM adjoint Weyl gauginos (gluino `(8, 1)_0` and wino `(1, 3)_0`; bino is neutral). -/
def mssmGauginoFields : List (ReductiveField ReductiveGaugeAlgebra.smAlgebra) :=
  let r3_1 := FactorRep.ofSimple .su3 su3_1
  let r3_8 := FactorRep.ofSimple .su3 su3_8
  let r2_1 := FactorRep.ofSimple .su2 su2_1
  let r2_3 := FactorRep.ofSimple .su2 su2_3
  [ ⟨.weylFermion, 1, repVec3 r3_8 r2_1 (FactorRep.ofU1Y 0)⟩,
    ⟨.weylFermion, 1, repVec3 r3_1 r2_3 (FactorRep.ofU1Y 0)⟩ ]

/-- Full component matter + gaugino field list of the MSSM on `smAlgebra`. -/
def mssmFieldsOnSM : List (ReductiveField ReductiveGaugeAlgebra.smAlgebra) :=
  mssmGauginoFields ++ mssmChiralSuperfields.flatMap chiralToComponentFields

/-- Effective Dynkin index `S₂^i(Φ) = mult · (∏_{j ≠ i} dim R_j(Φ)) · T_i(Φ)` of a chiral
superfield `Φ` in GUT-ordered gauge factor `i`. -/
def chiralEffDynkin (φ : ChiralSuperfield) (i : Fin 3) : ℚ :=
  let otherDim : ℕ :=
    match i.val with
    | 0 => (φ.repsGUT 1).dim * (φ.repsGUT 2).dim
    | 1 => (φ.repsGUT 0).dim * (φ.repsGUT 2).dim
    | _ => (φ.repsGUT 0).dim * (φ.repsGUT 1).dim
  (φ.mult : ℚ) * (otherDim : ℚ) * (φ.repsGUT i).dynkin

/-! ## 2. First-Principles 1- & 2-Loop MSSM Gauge Beta Functions -/

/-- First-principles 1-loop MSSM gauge beta vector derived directly from `reductiveBeta1 smAlgebra`. -/
def mssmB1Derived (i : Fin 3) : ℚ :=
  reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra mssmFieldsOnSM (gutToSMIdx i)

/-- Gaugino-matter-sfermion Yukawa feedback `-2 ∑_Φ S₂^i(Φ) (δ_{ij} C₂(G_i) + C₂^j(Φ))`
that shifts the pure-gauge component `reductiveBeta2` into the supersymmetric 2-loop matrix. -/
def mssmGauginoYukawaShift (i j : Fin 3) : ℚ :=
  -(2 : ℚ) * (mssmChiralSuperfields.map fun φ =>
    chiralEffDynkin φ i * ((if i = j then mssmC2G i else 0) + (φ.repsGUT j).casimir)).sum

/-- First-principles 2-loop MSSM gauge beta matrix derived from `reductiveBeta2 smAlgebra`
plus the gaugino-matter-sfermion Yukawa feedback. -/
def mssmB2FromComponents (i j : Fin 3) : ℚ :=
  reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra mssmFieldsOnSM (gutToSMIdx i) (gutToSMIdx j) +
    mssmGauginoYukawaShift i j

/-- Direct `N = 1` superfield Martin–Vaughn 2-loop gauge beta matrix
`B_{ij} = -6 C₂(G_i)² δ_{ij} + ∑_Φ S₂^i(Φ) (2 C₂(G_i) δ_{ij} + 4 C₂^j(Φ))`. -/
def mssmB2Superfield (i j : Fin 3) : ℚ :=
  (if i = j then -(6 : ℚ) * (mssmC2G i) ^ 2 else 0) +
    (mssmChiralSuperfields.map fun φ =>
      chiralEffDynkin φ i *
        ((if i = j then 2 * mssmC2G i else 0) + 4 * (φ.repsGUT j).casimir)).sum

/-- First-principles 2-loop superpotential Yukawa contribution to gauge factor `i`:
`c_i(W_f) = (2 / d(G_i)) · N_c · (C₂^i(Φ₁) + C₂^i(Φ₂) + C₂^i(Φ₃))`. -/
def susyYukawaGaugeCoeff (f1 f2 f3 : MSSMChiralId) (nContractions : ℚ) (i : Fin 3) : ℚ :=
  (2 / mssmAdjDim i) * nContractions *
    ((mssmChiralRep f1 i).casimir + (mssmChiralRep f2 i).casimir + (mssmChiralRep f3 i).casimir)

def mssmYukawaTopGaugeCoeff (i : Fin 3) : ℚ := susyYukawaGaugeCoeff .Q .uC .Hu 6 i
def mssmYukawaBotGaugeCoeff (i : Fin 3) : ℚ := susyYukawaGaugeCoeff .Q .dC .Hd 6 i
def mssmYukawaTauGaugeCoeff (i : Fin 3) : ℚ := susyYukawaGaugeCoeff .L .eC .Hd 2 i

/-- **First-Principles MSSM 1- & 2-Loop Gauge Beta Derivation Theorem:**
1. `mssmB1Derived = (33/5, 1, -3)` directly from `reductiveBeta1 smAlgebra mssmFieldsOnSM`.
2. `mssmB2FromComponents = mssmB2Superfield = ((199/25, 27/5, 88/5), (9/5, 25, 24), (11/5, 9, 14))`.
3. `mssmYukawaTopGaugeCoeff = (26/5, 6, 4)`, `mssmYukawaBotGaugeCoeff = (14/5, 6, 4)`,
   and `mssmYukawaTauGaugeCoeff = (18/5, 2, 0)`. -/
theorem mssm_gauge_betas_derived :
    (∀ i : Fin 3, mssmB1Derived i = (![33 / 5, 1, -3] : Fin 3 → ℚ) i) ∧
    (∀ i j : Fin 3, mssmB2FromComponents i j = mssmB2Superfield i j ∧
      mssmB2FromComponents i j =
        (!![199 / 25, 27 / 5, 88 / 5;
             9 / 5,   25,     24;
            11 / 5,   9,      14] : Matrix (Fin 3) (Fin 3) ℚ) i j) ∧
    (∀ i : Fin 3,
      mssmYukawaTopGaugeCoeff i = (![26 / 5, 6, 4] : Fin 3 → ℚ) i ∧
      mssmYukawaBotGaugeCoeff i = (![14 / 5, 6, 4] : Fin 3 → ℚ) i ∧
      mssmYukawaTauGaugeCoeff i = (![18 / 5, 2, 0] : Fin 3 → ℚ) i) := by
  refine ⟨fun i => by fin_cases i <;> decide +kernel,
    fun i j => by fin_cases i <;> fin_cases j <;> decide +kernel,
    fun i => by fin_cases i <;> decide +kernel⟩

/-! ## 3. First-Principles 1- & 2-Loop MSSM Yukawa Beta Derivation -/

/-- Superpotential coupling multiplicity table for each chiral superfield `Φ`:
entries `(yukIdx, mult, partner1, partner2)` where `yukIdx ∈ {0 = t, 1 = b, 2 = τ}`. -/
def chiralYukawaCouplings : MSSMChiralId → List (Fin 3 × ℚ × MSSMChiralId × MSSMChiralId)
  | .Q  => [(0, 1, .uC, .Hu), (1, 1, .dC, .Hd)]
  | .uC => [(0, 2, .Q,  .Hu)]
  | .dC => [(1, 2, .Q,  .Hd)]
  | .Hu => [(0, 3, .Q,  .uC)]
  | .Hd => [(1, 3, .Q,  .dC), (2, 1, .L, .eC)]
  | .L  => [(2, 1, .eC, .Hd)]
  | .eC => [(2, 2, .L,  .Hd)]

/-- 1-loop chiral anomalous dimension `γ_Φ^{(1)}` Yukawa coefficient of `y_k²`. -/
def chiralGamma1YukCoeff (φ : MSSMChiralId) (k : Fin 3) : ℚ :=
  ((chiralYukawaCouplings φ).filter fun c => c.1 == k).map (fun c => c.2.1) |>.sum

/-- 1-loop chiral anomalous dimension `γ_Φ^{(1)}` gauge coefficient `-2 C₂^a(Φ)`. -/
def chiralGamma1GaugeCoeff (φ : MSSMChiralId) (a : Fin 3) : ℚ :=
  -(2 : ℚ) * (mssmChiralRep φ a).casimir

/-- 1-loop Yukawa beta coefficients for a superpotential triplet `(Φ₁, Φ₂, Φ₃)` obtained by
summing `γ_{Φ₁}^{(1)} + γ_{Φ₂}^{(1)} + γ_{Φ₃}^{(1)}`. -/
def mssmYukGamma1YukCoeff (f1 f2 f3 : MSSMChiralId) (k : Fin 3) : ℚ :=
  chiralGamma1YukCoeff f1 k + chiralGamma1YukCoeff f2 k + chiralGamma1YukCoeff f3 k

def mssmYukGamma1GaugeCoeff (f1 f2 f3 : MSSMChiralId) (a : Fin 3) : ℚ :=
  chiralGamma1GaugeCoeff f1 a + chiralGamma1GaugeCoeff f2 a + chiralGamma1GaugeCoeff f3 a

/-- 2-loop chiral anomalous dimension `γ_Φ^{(2)}` pure-gauge `g_a² g_b²` (`a ≤ b`) coefficient:
`2 C₂^a(Φ) (b_a + 2 C₂^a(Φ))` on the diagonal `a = b`, and `8 C₂^a(Φ) C₂^b(Φ)` for `a < b`. -/
def chiralGamma2GaugePair (φ : MSSMChiralId) (a b : Fin 3) : ℚ :=
  let ca := (mssmChiralRep φ a).casimir
  let cb := (mssmChiralRep φ b).casimir
  if a = b then 2 * ca * (mssmB1Derived a + 2 * ca) else 8 * ca * cb

def mssmYukGamma2GaugePair (f1 f2 f3 : MSSMChiralId) (a b : Fin 3) : ℚ :=
  chiralGamma2GaugePair f1 a b + chiralGamma2GaugePair f2 a b + chiralGamma2GaugePair f3 a b

/-- 2-loop chiral anomalous dimension `γ_Φ^{(2)}` mixed `g_a² y_k²` coefficient:
`∑_{c ∈ couplings(Φ, k)} 2 · mult_c · (C₂^a(p₁) + C₂^a(p₂) - C₂^a(Φ))`. -/
def chiralGamma2GaugeYuk (φ : MSSMChiralId) (k a : Fin 3) : ℚ :=
  ((chiralYukawaCouplings φ).filter fun c => c.1 == k).map (fun c =>
    2 * c.2.1 * ((mssmChiralRep c.2.2.1 a).casimir + (mssmChiralRep c.2.2.2 a).casimir -
      (mssmChiralRep φ a).casimir)) |>.sum

def mssmYukGamma2GaugeYuk (f1 f2 f3 : MSSMChiralId) (k a : Fin 3) : ℚ :=
  chiralGamma2GaugeYuk f1 k a + chiralGamma2GaugeYuk f2 k a + chiralGamma2GaugeYuk f3 k a

/-- 2-loop chiral anomalous dimension `γ_Φ^{(2)}` pure-Yukawa `y_k² y_l²` ordered coefficient:
`-∑_{c ∈ couplings(Φ, k)} mult_c · (γ_{p₁}^{(1,Y)}[l] + γ_{p₂}^{(1,Y)}[l])`. -/
def chiralGamma2YukPairRaw (φ : MSSMChiralId) (k l : Fin 3) : ℚ :=
  -(((chiralYukawaCouplings φ).filter fun c => c.1 == k).map (fun c =>
    c.2.1 * (chiralGamma1YukCoeff c.2.2.1 l + chiralGamma1YukCoeff c.2.2.2 l)) |>.sum)

/-- Symmetrized `y_k² y_l²` (`k ≤ l`) coefficient in `γ₂(y)` for triplet `(Φ₁, Φ₂, Φ₃)`. -/
def mssmYukGamma2YukPair (f1 f2 f3 : MSSMChiralId) (k l : Fin 3) : ℚ :=
  let raw (x y : Fin 3) :=
    chiralGamma2YukPairRaw f1 x y + chiralGamma2YukPairRaw f2 x y + chiralGamma2YukPairRaw f3 x y
  if k = l then raw k k else raw k l + raw l k

/-- **First-Principles 1- & 2-Loop MSSM Yukawa Beta Derivation Theorem:**
Every 1-loop `(y², g²)` and 2-loop `(g⁴, g_a² g_b², g² y², y⁴)` coefficient of `(y_t, y_b, y_τ)`
derived from `mssmChiralRep` and `chiralYukawaCouplings` matches Martin–Vaughn (1994) Eq. (4.10)–(4.12)
identically. -/
theorem mssm_yukawa_betas_derived :
    -- 1-loop Yukawa and gauge coefficients
    (∀ k : Fin 3,
      mssmYukGamma1YukCoeff .Q .uC .Hu k = (![6, 1, 0] : Fin 3 → ℚ) k ∧
      mssmYukGamma1YukCoeff .Q .dC .Hd k = (![1, 6, 1] : Fin 3 → ℚ) k ∧
      mssmYukGamma1YukCoeff .L .eC .Hd k = (![0, 3, 4] : Fin 3 → ℚ) k ∧
      mssmYukGamma1GaugeCoeff .Q .uC .Hu k = (![-(13 / 15), -3, -(16 / 3)] : Fin 3 → ℚ) k ∧
      mssmYukGamma1GaugeCoeff .Q .dC .Hd k = (![-(7 / 15), -3, -(16 / 3)] : Fin 3 → ℚ) k ∧
      mssmYukGamma1GaugeCoeff .L .eC .Hd k = (![-(9 / 5), -3, 0] : Fin 3 → ℚ) k) ∧
    -- 2-loop pure-gauge (g_a² g_b²) coefficients
    (mssmYukGamma2GaugePair .Q .uC .Hu 0 0 = 2743 / 450 ∧
     mssmYukGamma2GaugePair .Q .uC .Hu 1 1 = 15 / 2 ∧
     mssmYukGamma2GaugePair .Q .uC .Hu 2 2 = -(16 / 9) ∧
     mssmYukGamma2GaugePair .Q .uC .Hu 0 1 = 1 ∧
     mssmYukGamma2GaugePair .Q .uC .Hu 0 2 = 136 / 45 ∧
     mssmYukGamma2GaugePair .Q .uC .Hu 1 2 = 8 ∧
     mssmYukGamma2GaugePair .Q .dC .Hd 0 0 = 287 / 90 ∧
     mssmYukGamma2GaugePair .Q .dC .Hd 1 1 = 15 / 2 ∧
     mssmYukGamma2GaugePair .Q .dC .Hd 2 2 = -(16 / 9) ∧
     mssmYukGamma2GaugePair .Q .dC .Hd 0 1 = 1 ∧
     mssmYukGamma2GaugePair .Q .dC .Hd 0 2 = 8 / 9 ∧
     mssmYukGamma2GaugePair .Q .dC .Hd 1 2 = 8 ∧
     mssmYukGamma2GaugePair .L .eC .Hd 0 0 = 27 / 2 ∧
     mssmYukGamma2GaugePair .L .eC .Hd 1 1 = 15 / 2 ∧
     mssmYukGamma2GaugePair .L .eC .Hd 2 2 = 0 ∧
     mssmYukGamma2GaugePair .L .eC .Hd 0 1 = 9 / 5) ∧
    -- 2-loop mixed gauge-Yukawa (g_a² y_k²) coefficients
    (∀ a : Fin 3,
      mssmYukGamma2GaugeYuk .Q .uC .Hu 0 a = (![6 / 5, 6, 16] : Fin 3 → ℚ) a ∧
      mssmYukGamma2GaugeYuk .Q .uC .Hu 1 a = (![2 / 5, 0, 0] : Fin 3 → ℚ) a ∧
      mssmYukGamma2GaugeYuk .Q .dC .Hd 0 a = (![4 / 5, 0, 0] : Fin 3 → ℚ) a ∧
      mssmYukGamma2GaugeYuk .Q .dC .Hd 1 a = (![2 / 5, 6, 16] : Fin 3 → ℚ) a ∧
      mssmYukGamma2GaugeYuk .Q .dC .Hd 2 a = (![6 / 5, 0, 0] : Fin 3 → ℚ) a ∧
      mssmYukGamma2GaugeYuk .L .eC .Hd 1 a = (![-(2 / 5), 0, 16] : Fin 3 → ℚ) a ∧
      mssmYukGamma2GaugeYuk .L .eC .Hd 2 a = (![6 / 5, 6, 0] : Fin 3 → ℚ) a) ∧
    -- 2-loop pure-Yukawa (y_k² y_l²) coefficients
    (mssmYukGamma2YukPair .Q .uC .Hu 0 0 = -22 ∧
     mssmYukGamma2YukPair .Q .uC .Hu 0 1 = -5 ∧
     mssmYukGamma2YukPair .Q .uC .Hu 1 1 = -5 ∧
     mssmYukGamma2YukPair .Q .uC .Hu 1 2 = -1 ∧
     mssmYukGamma2YukPair .Q .dC .Hd 0 0 = -5 ∧
     mssmYukGamma2YukPair .Q .dC .Hd 0 1 = -5 ∧
     mssmYukGamma2YukPair .Q .dC .Hd 1 1 = -22 ∧
     mssmYukGamma2YukPair .Q .dC .Hd 1 2 = -3 ∧
     mssmYukGamma2YukPair .Q .dC .Hd 2 2 = -3 ∧
     mssmYukGamma2YukPair .L .eC .Hd 0 1 = -3 ∧
     mssmYukGamma2YukPair .L .eC .Hd 1 1 = -9 ∧
     mssmYukGamma2YukPair .L .eC .Hd 1 2 = -9 ∧
     mssmYukGamma2YukPair .L .eC .Hd 2 2 = -10) := by
  refine ⟨fun k => by fin_cases k <;> decide +kernel,
    by decide +kernel,
    fun a => by fin_cases a <;> decide +kernel,
    by decide +kernel⟩

/-! ## 4. Coupled 2-Loop MSSM State, Beta Vector Field & Homogeneity -/

/-- Exact rational state of the coupled MSSM RG flow in GUT-normalized squared couplings
`(g₁², g₂², g₃², y_t², y_b², y_τ²)` (or loop-normalized `s / (16π²)`). -/
structure CoupledMSSMState where
  g1sq : ℚ
  g2sq : ℚ
  g3sq : ℚ
  ytsq : ℚ
  ybsq : ℚ
  ytausq : ℚ
  deriving DecidableEq, Repr

namespace CoupledMSSMState

def add (s t : CoupledMSSMState) : CoupledMSSMState :=
  ⟨s.g1sq + t.g1sq, s.g2sq + t.g2sq, s.g3sq + t.g3sq,
   s.ytsq + t.ytsq, s.ybsq + t.ybsq, s.ytausq + t.ytausq⟩

def smul (c : ℚ) (s : CoupledMSSMState) : CoupledMSSMState :=
  ⟨c * s.g1sq, c * s.g2sq, c * s.g3sq,
   c * s.ytsq, c * s.ybsq, c * s.ytausq⟩

def maxAbsDiff (s t : CoupledMSSMState) : ℚ :=
  max (|s.g1sq - t.g1sq|) <| max (|s.g2sq - t.g2sq|) <| max (|s.g3sq - t.g3sq|) <|
  max (|s.ytsq - t.ytsq|) <| max (|s.ybsq - t.ybsq|) (|s.ytausq - t.ytausq|)

end CoupledMSSMState

/-- 1-loop MSSM Yukawa anomalous factors `γ₁(y_f)`. -/
def gamma1MSSMYt (s : CoupledMSSMState) : ℚ :=
  6 * s.ytsq + s.ybsq - (13 / 15) * s.g1sq - 3 * s.g2sq - (16 / 3) * s.g3sq

def gamma1MSSMYb (s : CoupledMSSMState) : ℚ :=
  s.ytsq + 6 * s.ybsq + s.ytausq - (7 / 15) * s.g1sq - 3 * s.g2sq - (16 / 3) * s.g3sq

def gamma1MSSMYtau (s : CoupledMSSMState) : ℚ :=
  3 * s.ybsq + 4 * s.ytausq - (9 / 5) * s.g1sq - 3 * s.g2sq

/-- Exact 1-loop MSSM `b–τ` ratio slope:
`γ₁^{MSSM}(y_b) - γ₁^{MSSM}(y_τ) = y_t² + 3 y_b² - 3 y_τ² + (4/3) g₁² - (16/3) g₃²`.
Unlike the SM (`-(3/2) y_t² - 8 g₃²`), the top Yukawa enters with a `+` sign and QCD is weaker
(`-16/3` vs `-8`), raising `y_b(M_GUT) / y_τ(M_GUT)` substantially toward `1`. -/
theorem gamma1_mssm_yb_sub_ytau_exact (s : CoupledMSSMState) :
    gamma1MSSMYb s - gamma1MSSMYtau s =
      s.ytsq + 3 * s.ybsq - 3 * s.ytausq + (4 / 3) * s.g1sq - (16 / 3) * s.g3sq := by
  unfold gamma1MSSMYb gamma1MSSMYtau; ring

/-- 2-loop MSSM Yukawa anomalous factors `γ₂(y_f)` (Martin–Vaughn 1994 Eq. (4.10)–(4.12)). -/
def gamma2MSSMYt (s : CoupledMSSMState) : ℚ :=
  -22 * s.ytsq ^ 2 - 5 * s.ytsq * s.ybsq - 5 * s.ybsq ^ 2 - s.ybsq * s.ytausq +
    ((6 / 5) * s.g1sq + 6 * s.g2sq + 16 * s.g3sq) * s.ytsq + (2 / 5) * s.g1sq * s.ybsq +
    (2743 / 450) * s.g1sq ^ 2 + s.g1sq * s.g2sq + (136 / 45) * s.g1sq * s.g3sq +
    (15 / 2) * s.g2sq ^ 2 + 8 * s.g2sq * s.g3sq - (16 / 9) * s.g3sq ^ 2

def gamma2MSSMYb (s : CoupledMSSMState) : ℚ :=
  -5 * s.ytsq ^ 2 - 5 * s.ytsq * s.ybsq - 22 * s.ybsq ^ 2 - 3 * s.ybsq * s.ytausq -
    3 * s.ytausq ^ 2 +
    (4 / 5) * s.g1sq * s.ytsq + ((2 / 5) * s.g1sq + 6 * s.g2sq + 16 * s.g3sq) * s.ybsq +
    (6 / 5) * s.g1sq * s.ytausq +
    (287 / 90) * s.g1sq ^ 2 + s.g1sq * s.g2sq + (8 / 9) * s.g1sq * s.g3sq +
    (15 / 2) * s.g2sq ^ 2 + 8 * s.g2sq * s.g3sq - (16 / 9) * s.g3sq ^ 2

def gamma2MSSMYtau (s : CoupledMSSMState) : ℚ :=
  -3 * s.ytsq * s.ybsq - 9 * s.ybsq ^ 2 - 9 * s.ybsq * s.ytausq - 10 * s.ytausq ^ 2 +
    (-(2 / 5) * s.g1sq + 16 * s.g3sq) * s.ybsq + ((6 / 5) * s.g1sq + 6 * s.g2sq) * s.ytausq +
    (27 / 2) * s.g1sq ^ 2 + (9 / 5) * s.g1sq * s.g2sq + (15 / 2) * s.g2sq ^ 2

/-- 1-loop, 2-loop, and total coupled MSSM beta vector fields in loop-normalized units. -/
def beta1MSSM (s : CoupledMSSMState) : CoupledMSSMState :=
  ⟨2 * s.g1sq ^ 2 * (33 / 5),
   2 * s.g2sq ^ 2 * 1,
   2 * s.g3sq ^ 2 * (-3),
   2 * s.ytsq * gamma1MSSMYt s,
   2 * s.ybsq * gamma1MSSMYb s,
   2 * s.ytausq * gamma1MSSMYtau s⟩

def beta2MSSM (s : CoupledMSSMState) : CoupledMSSMState :=
  ⟨2 * s.g1sq ^ 2 * ((199 / 25) * s.g1sq + (27 / 5) * s.g2sq + (88 / 5) * s.g3sq -
      ((26 / 5) * s.ytsq + (14 / 5) * s.ybsq + (18 / 5) * s.ytausq)),
   2 * s.g2sq ^ 2 * ((9 / 5) * s.g1sq + 25 * s.g2sq + 24 * s.g3sq -
      (6 * s.ytsq + 6 * s.ybsq + 2 * s.ytausq)),
   2 * s.g3sq ^ 2 * ((11 / 5) * s.g1sq + 9 * s.g2sq + 14 * s.g3sq -
      (4 * s.ytsq + 4 * s.ybsq)),
   2 * s.ytsq * gamma2MSSMYt s,
   2 * s.ybsq * gamma2MSSMYb s,
   2 * s.ytausq * gamma2MSSMYtau s⟩

def betaMSSM (s : CoupledMSSMState) : CoupledMSSMState :=
  CoupledMSSMState.add (beta1MSSM s) (beta2MSSM s)

/-- Homogeneity of degree 2 (`beta1MSSM`) and degree 3 (`beta2MSSM`), eliminating `16π²` in
loop-normalized coordinates `s / (16π²)`. -/
theorem betaMSSM_homogeneity (c : ℚ) (s : CoupledMSSMState) :
    beta1MSSM (CoupledMSSMState.smul c s) = CoupledMSSMState.smul (c ^ 2) (beta1MSSM s) ∧
    beta2MSSM (CoupledMSSMState.smul c s) = CoupledMSSMState.smul (c ^ 3) (beta2MSSM s) := by
  cases s
  constructor
  · simp only [beta1MSSM, CoupledMSSMState.smul, gamma1MSSMYt, gamma1MSSMYb, gamma1MSSMYtau,
      CoupledMSSMState.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · simp only [beta2MSSM, CoupledMSSMState.smul, gamma2MSSMYt, gamma2MSSMYb, gamma2MSSMYtau,
      CoupledMSSMState.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-! ## 5. Explicit 1-Loop `MS̄ → DR̄` Gauge Coupling Scheme Conversion -/

/-- Exact 1-loop `MS̄ → DR̄` gauge coupling conversion (Martin–Vaughn 1993):
`α_i⁻¹(DR̄) = α_i⁻¹(MS̄) - C₂(G_i) / (12π)`, shifting `(U(1)_Y, SU(2)_L, SU(3)_c)` by
`(0, -1/(6π), -1/(4π))`. -/
noncomputable def msbarToDrbarReal (invA : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  invA i - (mssmC2G i : ℝ) / (12 * Real.pi)

/-- Rational `MS̄ → DR̄` conversion using `threeFourPiRat = 3 * fourPiRat ≈ 12π`. -/
def msbarToDrbarRat (invA : Fin 3 → ℚ) (i : Fin 3) : ℚ :=
  invA i - mssmC2G i / (3 * fourPiRat)

/-- **Exact `MS̄ → DR̄` Scheme Conversion Theorem:**
1. `C₂(G_i)` in GUT order equals `(0, 2, 3)`, so the exact real shifts are `(0, -1/(6π), -1/(4π))`.
2. The rational conversion `msbarToDrbarRat` matches `msbarToDrbarReal` to `< 10⁻⁶` on every factor. -/
theorem msbar_to_drbar_exact (invA : Fin 3 → ℝ) :
    (mssmC2G 0 = 0 ∧ mssmC2G 1 = 2 ∧ mssmC2G 2 = 3) ∧
    (msbarToDrbarReal invA 0 = invA 0 ∧
     msbarToDrbarReal invA 1 = invA 1 - 1 / (6 * Real.pi) ∧
     msbarToDrbarReal invA 2 = invA 2 - 1 / (4 * Real.pi)) ∧
    (|((mssmC2G 1 / (3 * fourPiRat) : ℚ) : ℝ) - 1 / (6 * Real.pi)| < 1 / 1000000 ∧
     |((mssmC2G 2 / (3 * fourPiRat) : ℚ) : ℝ) - 1 / (4 * Real.pi)| < 1 / 1000000) := by
  have hc : mssmC2G 0 = 0 ∧ mssmC2G 1 = 2 ∧ mssmC2G 2 = 3 := by decide +kernel
  have hpiLo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpiHi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  refine ⟨hc, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [msbarToDrbarReal, hc.1]
  · simp only [msbarToDrbarReal, hc.2.1]; push_cast; ring
  · simp only [msbarToDrbarReal, hc.2.2]; push_cast; ring
  · simp only [hc.2.1, fourPiRat]; push_cast
    have h1 : 1 / (6 * (3141593 / 1000000 : ℝ)) < 1 / (6 * Real.pi) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have h2 : 1 / (6 * Real.pi) < 1 / (6 * (3141592 / 1000000 : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    rw [abs_lt]; constructor <;> linarith
  · simp only [hc.2.2, fourPiRat]; push_cast
    have h1 : 1 / (4 * (3141593 / 1000000 : ℝ)) < 1 / (4 * Real.pi) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have h2 : 1 / (4 * Real.pi) < 1 / (4 * (3141592 / 1000000 : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    rw [abs_lt]; constructor <;> linarith

/-! ## 6. First-Principles Intermediate Split-SUSY (`SM + Gauginos + Higgsinos`) Betas -/

/-- Split-SUSY matter content on `[1 TeV, 100 TeV]`: Standard Model (`smFields`, 3 chiral generations
+ 1 light complex Higgs doublet) plus adjoint Weyl gauginos (`gluino, wino`) and Higgsinos
(`H̃_u, H̃_d`), with all sfermions and the heavy Higgs doublet decoupled at `m_{\tilde f} = 100 TeV`. -/
def splitSusyFieldsOnSM : List (ReductiveField ReductiveGaugeAlgebra.smAlgebra) :=
  let r3_1 := FactorRep.ofSimple .su3 su3_1
  let r2_2 := FactorRep.ofSimple .su2 su2_2
  smFields ++ mssmGauginoFields ++
    [ ⟨.weylFermion, 1, repVec3 r3_1 r2_2 (FactorRep.ofU1Y (1 / 2))⟩,
      ⟨.weylFermion, 1, repVec3 r3_1 r2_2 (FactorRep.ofU1Y (-(1 / 2)))⟩ ]

/-- First-principles 1-loop Split-SUSY gauge beta vector derived directly from `reductiveBeta1`. -/
def splitSusyB1Derived (i : Fin 3) : ℚ :=
  reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra splitSusyFieldsOnSM (gutToSMIdx i)

/-- First-principles 2-loop Split-SUSY gauge beta matrix derived from `reductiveBeta2` plus the
tree-level SUSY-matched 1-doublet Higgs–Higgsino–gaugino Yukawa shift
`-2 S₂^i(H) (δ_{ij} C₂(G_i) + C₂^j(H))` (Giudice–Romanino 2004 Eq. (24)). -/
def splitSusyB2Derived (i j : Fin 3) : ℚ :=
  let hChiral : ChiralSuperfield := ⟨.Hu, 1, mssmChiralRep .Hu⟩
  let hYukShift := -(2 : ℚ) * chiralEffDynkin hChiral i *
    ((if i = j then mssmC2G i else 0) + (hChiral.repsGUT j).casimir)
  reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra splitSusyFieldsOnSM (gutToSMIdx i) (gutToSMIdx j) +
    hYukShift

/-- **First-Principles Split-SUSY 1- & 2-Loop Gauge Beta Derivation Theorem:**
1. `splitSusyB1Derived = (9/2, -7/6, -5)` directly from `reductiveBeta1 smAlgebra splitSusyFieldsOnSM`.
2. `splitSusyB2Derived = ((407/100, 63/20, 44/5), (21/20, 391/12, 12), (11/10, 9/2, 22))`. -/
theorem split_susy_gauge_betas_derived :
    (∀ i : Fin 3, splitSusyB1Derived i = (![9 / 2, -(7 / 6), -5] : Fin 3 → ℚ) i) ∧
    (∀ i j : Fin 3, splitSusyB2Derived i j =
      (!![407 / 100,  63 / 20, 44 / 5;
           21 / 20,  391 / 12, 12;
           11 / 10,    9 / 2,  22] : Matrix (Fin 3) (Fin 3) ℚ) i j) := by
  exact ⟨fun i => by fin_cases i <;> decide +kernel,
    fun i j => by fin_cases i <;> fin_cases j <;> decide +kernel⟩

/-- Coupled 2-loop gauge + 1-loop SM-Higgs Yukawa beta vector on the intermediate Split-SUSY
interval `[1 TeV, 100 TeV]` in loop-normalized units. -/
def betaSplitSUSY (s : CoupledMSSMState) : CoupledMSSMState :=
  let dg1 := 2 * s.g1sq ^ 2 * (9 / 2 + (407 / 100) * s.g1sq + (63 / 20) * s.g2sq + (44 / 5) * s.g3sq -
      ((17 / 10) * s.ytsq + (1 / 2) * s.ybsq + (3 / 2) * s.ytausq))
  let dg2 := 2 * s.g2sq ^ 2 * (-(7 / 6) + (21 / 20) * s.g1sq + (391 / 12) * s.g2sq + 12 * s.g3sq -
      ((3 / 2) * s.ytsq + (3 / 2) * s.ybsq + (1 / 2) * s.ytausq))
  let dg3 := 2 * s.g3sq ^ 2 * (-5 + (11 / 10) * s.g1sq + (9 / 2) * s.g2sq + 22 * s.g3sq -
      (2 * s.ytsq + 2 * s.ybsq))
  let g1Yt := (9 / 2) * s.ytsq + (3 / 2) * s.ybsq + s.ytausq - (17 / 20) * s.g1sq - (9 / 4) * s.g2sq - 8 * s.g3sq
  let g1Yb := (3 / 2) * s.ytsq + (9 / 2) * s.ybsq + s.ytausq - (1 / 4) * s.g1sq - (9 / 4) * s.g2sq - 8 * s.g3sq
  let g1Ytau := 3 * s.ytsq + 3 * s.ybsq + (5 / 2) * s.ytausq - (9 / 4) * s.g1sq - (9 / 4) * s.g2sq
  ⟨dg1, dg2, dg3, 2 * s.ytsq * g1Yt, 2 * s.ybsq * g1Yb, 2 * s.ytausq * g1Ytau⟩

end EverythingIsALie.Occam.SUSYUnificationOccam
