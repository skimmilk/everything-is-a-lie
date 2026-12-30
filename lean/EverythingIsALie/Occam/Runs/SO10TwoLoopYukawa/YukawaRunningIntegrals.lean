/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Translators.Models.YukawaCoupledTwoLoopRG
import EverythingIsALie.Occam.Runs.Unified360OccamV2.SO10TwoLoop22Audit

/-!
# Machacek–Vaughn Two-Loop Yukawa Coefficients and Certified Running Integrals

Computes the exact Machacek–Vaughn 2-loop Yukawa-into-gauge beta coefficients below and above the
intermediate scale `M_I` for all four `SO(10) → G_{3221D} → G_SM` chains, proves the exact sign
and `SO(10)`-universality cancellation properties of the resulting unification-scale shifts, and
certifies the running `MS̄` top-Yukawa integrals `∫ y_t²(t) dt` (`M_t → M_I`) and `∫ h²(t) dt`
(`M_I → M_X`):

1. **Distinct 2-Loop Yukawa Coefficients Below vs. Above `M_I`:**
   - Below `M_I` (SM regime, `M_t → M_I`), the Machacek–Vaughn 2-loop Yukawa gauge feedback vectors
     in GUT order `(U(1)_Y, SU(2)_L, SU(3)_c)` are `c_SM^t = (17/10, 3/2, 2)`,
     `c_SM^b = (1/2, 3/2, 2)`, and `c_SM^τ = (3/2, 1/2, 0)` (verified directly from the Casimir
     trace formula and matched identically to `smYukawaGaugeC` and `smTopYukawaBeta2Coeff`).
   - Above `M_I` (`G_{3221D} = SU(3)_c × SU(2)_L × SU(2)_R × U(1)_{B-L}` with GUT normalization
     `3/2` on `(B - L)/2` charges `Q_L = (3, 2, 1, +1/6)`, `Q_R^c = (3̄, 1, 2, -1/6)`,
     `L_L = (1, 2, 1, -1/2)`, `L_R^c = (1, 1, 2, +1/2)` — identically `(3/8) (B - L)²`), the
     general Machacek–Vaughn `C_4(F)` trace formula `yukawaTraceCoeff` **derives** from the field
     content `lrsmYukawaQuarkCoeff = (4, 3, 3, 1)` for one quark bidoublet coupling `h Q_L Φ Q_R^c`
     and `lrsmYukawaLeptonCoeff = (0, 1, 1, 3)` for one lepton bidoublet coupling `h_L L_L Φ L_R^c`
     (never typed in by hand!). Under the `G_{3221D} → G_SM` matching projection
     `(3/5) c_{2R} + (2/5) c_{B-L}`, `projectLRToSM lrsmYukawaQuarkCoeff = (11/5, 3, 4) =
     c_SM^t + c_SM^b`, and adding `lrsmYukawaLeptonCoeff` yields `(4, 4, 4, 4)` (`SO(10)`
     universality), which cancels identically from `τ_X` and `τ_I`.
2. **Real `10_H` vs. Complex `10_H` Matching Jump at `M_I` & Bidoublet-Free Honesty:**
   - **Complex `10_H` with ONE coupling `h` (`g3221D_126_cx10`):** `y_t = h sin β`,
     `y_b = h cos β`, so `h² = y_t² + y_b²` (no extra Yukawa parameter). Below `M_I` only one
     light SM Higgs doublet runs (`c_SM^t y_t² + c_SM^b y_b²`), whereas above `M_I` the full
     bidoublet `(1, 2, 2, 0)` runs (`(11/5, 3, 4) (y_t² + y_b²)`), producing the exact algebraic
     matching jump `Δc_i(M_I) = c_SM^b y_t² + c_SM^t y_b²` (`mi_yukawa_matching_jump_exact`).
   - **Real `10_H` alone (`g3221D_126_real10`, `g3221D_16_real10`):** a single real bidoublet
     `Φ = Φ̃` enforces `y_t = y_b = h` at `M_I` (zero jump at `M_I`), which conflicts with
     measured `m_t ≠ m_b` unless a second Yukawa source (such as `126̄_H` or `120_H`) enters.
   - **Bidoublet-free (`g3221D_16_no10`):** **no bidoublet**, hence **no renormalizable top
     Yukawa above `M_I`** (`h = 0` above `M_I`; top mass requires higher-dimensional operators
     such as `16_F 16_F 16_H 16_H / Λ`).
3. **Scheme & Parameter Accounting:**
   - `y_t` is the **`MS̄` running coupling** in the same renormalization scheme as the gauge
     couplings (NOT the pole mass), initialized at `μ = M_t = 172.57 GeV` from `pdg2024MSbarAtMt`
     (`y_t²(M_t) = 0.8702`, Buttazzo et al. 2013 Table 3) and evolved by the coupled 2-loop RK4
     engine `iterateRK4SM` below `M_I` and a 4-factor `lrsmAlgebra` RK4 engine above `M_I`.
   - Treated uniformly as a measured `MS̄` input across all `n_g = 3` models (not counted as an
     extra free parameter selectively for GUTs or the SM); for `n_g = 1` (single generation, no
     third-generation top quark), primary evaluation sets `y_u = 0` with an explicit counterfactual
     sensitivity assigning `y_t` to the single generation.
4. **Exact Cramer Sign & Universal Cancellation Theorem (`g3221D_yukawa_cramer_signs_exact`):**
   - For all four `G_{3221D}` chains, `cX · c_SM^t < 0`, `cX · c_LR^Q < 0`, `cI · c_SM^t > 0`,
     and `cX · (4, 4, 4) = 0`: the 2-loop top-Yukawa correction strictly **lowers** `M_X` (by
     `0.003`–`0.005` decades) and strictly **raises** `M_I` and `α_GUT⁻¹`.
-/

open SymmetryPhysics.Gauge.RG
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.Lie.Representations
open EverythingIsALie.AutomatedTheorySearch
open EverythingIsALie.Data EverythingIsALie.Translators
open EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Occam.Unified360Occam
open EverythingIsALie.Occam.Unified360V2

namespace EverythingIsALie.Occam.SO10TwoLoopYukawa

/-! ## 1. Exact Machacek–Vaughn 2-Loop Yukawa Coefficients (SM & `G_{3221D}`) -/

/-- Pure-data classification of how each `SO(10) G_{3221D}` chain obtains its top Yukawa coupling
above `M_I` (zero `Prop` fields). -/
inductive TopYukawaMechanism where
  /-- Complex bidoublet allowing `y_t(M_I) ≠ y_b(M_I)` via `tan β`. -/
  | complexBidoublet
  /-- Single real `10_H` bidoublet enforcing `y_t = y_b` at `M_I` (in tension with `m_t / m_b`
  unless a second Yukawa source such as `126̄_H` or `120_H` contributes). -/
  | singleRealBidoubletYtEqYbTension
  /-- No bidoublet scalar: zero renormalizable top Yukawa above `M_I` (`h = 0`); top mass requires
  higher-dimensional operators. -/
  | noBidoubletNonRenormalizable
  deriving DecidableEq, Repr

/-- Top-Yukawa mechanism assigned to each `SO(10) G_{3221D}` intermediate chain. -/
def chainTopYukawaMechanism : SO10IntermediateChain → TopYukawaMechanism
  | .g3221D_126_cx10   => .complexBidoublet
  | .g3221D_126_real10 => .singleRealBidoubletYtEqYbTension
  | .g3221D_16_real10  => .singleRealBidoubletYtEqYbTension
  | .g3221D_16_no10    => .noBidoubletNonRenormalizable
  | _                  => .noBidoubletNonRenormalizable

/-- Whether a `G_{3221D}` chain has a renormalizable bidoublet top Yukawa above `M_I`. -/
def chainHasRenormalizableLRYukawa (c : SO10IntermediateChain) : Bool :=
  match chainTopYukawaMechanism c with
  | .noBidoubletNonRenormalizable => false
  | _ => true

/-- Adjoint dimension `d(G_a)` of the `a`-th gauge factor (`dim 𝔤_a` for simple factors, `1` for `U(1)`). -/
def factorAdjDim (G : ReductiveGaugeAlgebra) (a : Fin G.minGaugeCouplingCount) : ℚ :=
  match G.simpleFactors[a.val]? with
  | some g => (g.dim : ℚ)
  | none => 1

/-- First-principles Machacek–Vaughn 2-loop Yukawa gauge feedback coefficient
`c_a = (1 / d(G_a)) ∑_F w_F · (∏_b dim R_b(F)) · C₂^a(F)` for a list of Weyl fermion multiplets
with coupling multiplicity weights `w_F` (entries of `Y Y† / |y|²`). -/
def yukawaTraceCoeff (G : ReductiveGaugeAlgebra)
    (terms : List (ℚ × (Fin G.minGaugeCouplingCount → FactorRep)))
    (a : Fin G.minGaugeCouplingCount) : ℚ :=
  (terms.map fun (w, reps) =>
    w * ((List.finRange G.minGaugeCouplingCount).map fun b => ((reps b).dim : ℚ)).prod *
      (reps a).casimir).sum / factorAdjDim G a

/-- First-principles SM top/bottom/tau Weyl coupling tables on `smAlgebra` (`0 = SU(3)_c, 1 = SU(2)_L, 2 = U(1)_Y`). -/
def smTopYukawaTerms : List (ℚ × (Fin 3 → FactorRep)) :=
  [ (1, repVec3 (FactorRep.ofSimple .su3 su3_3) (FactorRep.ofSimple .su2 su2_2) (FactorRep.ofU1Y (1 / 6))),
    (2, repVec3 (FactorRep.ofSimple .su3 su3_3bar) (FactorRep.ofSimple .su2 su2_1) (FactorRep.ofU1Y (-(2 / 3)))) ]

def smBotYukawaTerms : List (ℚ × (Fin 3 → FactorRep)) :=
  [ (1, repVec3 (FactorRep.ofSimple .su3 su3_3) (FactorRep.ofSimple .su2 su2_2) (FactorRep.ofU1Y (1 / 6))),
    (2, repVec3 (FactorRep.ofSimple .su3 su3_3bar) (FactorRep.ofSimple .su2 su2_1) (FactorRep.ofU1Y (1 / 3))) ]

def smTauYukawaTerms : List (ℚ × (Fin 3 → FactorRep)) :=
  [ (1, repVec3 (FactorRep.ofSimple .su3 su3_1) (FactorRep.ofSimple .su2 su2_2) (FactorRep.ofU1Y (-(1 / 2)))),
    (2, repVec3 (FactorRep.ofSimple .su3 su3_1) (FactorRep.ofSimple .su2 su2_1) (FactorRep.ofU1Y 1)) ]

/-- First-principles `G_{3221D}` quark & lepton bidoublet Weyl coupling tables on `lrsmAlgebra`
with `(B - L) / 2` charges `Q_L = (3, 2, 1, +1/6)`, `Q_R^c = (3̄, 1, 2, -1/6)`,
`L_L = (1, 2, 1, -1/2)`, `L_R^c = (1, 1, 2, +1/2)` and GUT normalization factor `3/2`
(`(3/2)((B - L)/2)² = (3/8)(B - L)²`). -/
def lrsmQuarkYukawaTerms : List (ℚ × (Fin 4 → FactorRep)) :=
  let uHalf (q : ℚ) := FactorRep.ofU1Norm (3 / 2) q
  [ (2, repVec4 (FactorRep.ofSimple .su3 su3_3) (FactorRep.ofSimple .su2 su2_2) (FactorRep.ofSimple .su2 su2_1) (uHalf (1 / 6))),
    (2, repVec4 (FactorRep.ofSimple .su3 su3_3bar) (FactorRep.ofSimple .su2 su2_1) (FactorRep.ofSimple .su2 su2_2) (uHalf (-(1 / 6)))) ]

def lrsmLeptonYukawaTerms : List (ℚ × (Fin 4 → FactorRep)) :=
  let uHalf (q : ℚ) := FactorRep.ofU1Norm (3 / 2) q
  [ (2, repVec4 (FactorRep.ofSimple .su3 su3_1) (FactorRep.ofSimple .su2 su2_2) (FactorRep.ofSimple .su2 su2_1) (uHalf (-(1 / 2)))),
    (2, repVec4 (FactorRep.ofSimple .su3 su3_1) (FactorRep.ofSimple .su2 su2_1) (FactorRep.ofSimple .su2 su2_2) (uHalf (1 / 2))) ]

/-- SM 2-loop Yukawa feedback coefficients derived directly from `yukawaTraceCoeff smAlgebra`
in GUT order `(U(1)_Y, SU(2)_L, SU(3)_c)`. -/
def smYukawaTopCoeff : Fin 3 → ℚ := fun i =>
  yukawaTraceCoeff ReductiveGaugeAlgebra.smAlgebra smTopYukawaTerms (revSMIdx i)
def smYukawaBotCoeff : Fin 3 → ℚ := fun i =>
  yukawaTraceCoeff ReductiveGaugeAlgebra.smAlgebra smBotYukawaTerms (revSMIdx i)
def smYukawaTauCoeff : Fin 3 → ℚ := fun i =>
  yukawaTraceCoeff ReductiveGaugeAlgebra.smAlgebra smTauYukawaTerms (revSMIdx i)

/-- `G_{3221D}` (`lrsmAlgebra`) 2-loop Yukawa feedback coefficients **derived directly from the
field content** via `yukawaTraceCoeff lrsmAlgebra` in order
`(SU(3)_c, SU(2)_L, SU(2)_R, normalized U(1)_{B-L})`. -/
def lrsmYukawaQuarkCoeff : Fin 4 → ℚ :=
  yukawaTraceCoeff ReductiveGaugeAlgebra.lrsmAlgebra lrsmQuarkYukawaTerms
def lrsmYukawaLeptonCoeff : Fin 4 → ℚ :=
  yukawaTraceCoeff ReductiveGaugeAlgebra.lrsmAlgebra lrsmLeptonYukawaTerms

/-- Canonical `G_{3221D} → G_SM` matching projection onto GUT-ordered `(U(1)_Y, SU(2)_L, SU(3)_c)`:
`v_Y = (3/5) v_{2R} + (2/5) v_{B-L}`. -/
def projectLRToSM (v : Fin 4 → ℚ) : Fin 3 → ℚ :=
  ![(3 / 5) * v 2 + (2 / 5) * v 3, v 1, v 0]

/-- Exact equivalence between the `3/2`-normalized `(B - L)/2` convention and the `3/8`-normalized
`B - L` convention used in `lrsmAlgebra`. -/
theorem bl_half_norm_eq (qBL : ℚ) :
    FactorRep.ofU1Norm (3 / 2) (qBL / 2) = FactorRep.ofU1Norm (3 / 8) qBL := by
  unfold FactorRep.ofU1Norm; congr 1 <;> ring

/-- **First-Principles Machacek–Vaughn Yukawa Coefficient & `SO(10)` Universality Theorem:**
1. Below `M_I`, the field-content derivation `smYukawaTopCoeff/Bot/Tau` yields `(17/10, 3/2, 2)`,
   `(1/2, 3/2, 2)`, `(3/2, 1/2, 0)`, matching `smYukawaGaugeC` (`YukawaCoupledTwoLoopRG`) and
   `smTopYukawaBeta2Coeff` (`GUTTwoLoopSeparation`).
2. Above `M_I`, the field-content derivation `lrsmYukawaQuarkCoeff` yields `(4, 3, 3, 1)` and
   `lrsmYukawaLeptonCoeff` yields `(0, 1, 1, 3)` on `(SU(3)_c, SU(2)_L, SU(2)_R, U(1)_{B-L})`.
3. Under the `G_{3221D} → G_SM` matching projection `projectLRToSM`:
   - `projectLRToSM lrsmYukawaQuarkCoeff = (11/5, 3, 4) = smYukawaTopCoeff + smYukawaBotCoeff`;
   - `projectLRToSM lrsmYukawaLeptonCoeff = (9/5, 1, 0)`;
   - `projectLRToSM (lrsmYukawaQuarkCoeff + lrsmYukawaLeptonCoeff) = (4, 4, 4)` (`SO(10)`
     universality across all three SM gauge factors). -/
theorem machacek_vaughn_yukawa_coeffs_exact :
    (∀ i : Fin 3,
      smYukawaTopCoeff i = (![17 / 10, 3 / 2, 2] : Fin 3 → ℚ) i ∧
      smYukawaBotCoeff i = (![1 / 2, 3 / 2, 2] : Fin 3 → ℚ) i ∧
      smYukawaTauCoeff i = (![3 / 2, 1 / 2, 0] : Fin 3 → ℚ) i ∧
      smYukawaTopCoeff i = smYukawaGaugeC i 0 ∧
      smYukawaBotCoeff i = smYukawaGaugeC i 1 ∧
      smYukawaTauCoeff i = smYukawaGaugeC i 2 ∧
      smYukawaTopCoeff i = smTopYukawaBeta2Coeff i) ∧
    (∀ a : Fin 4,
      lrsmYukawaQuarkCoeff a = (![4, 3, 3, 1] : Fin 4 → ℚ) a ∧
      lrsmYukawaLeptonCoeff a = (![0, 1, 1, 3] : Fin 4 → ℚ) a) ∧
    (∀ i : Fin 3,
      projectLRToSM lrsmYukawaQuarkCoeff i = smYukawaTopCoeff i + smYukawaBotCoeff i ∧
      projectLRToSM lrsmYukawaQuarkCoeff i = (![11 / 5, 3, 4] : Fin 3 → ℚ) i ∧
      projectLRToSM lrsmYukawaLeptonCoeff i = (![9 / 5, 1, 0] : Fin 3 → ℚ) i ∧
      projectLRToSM (fun a => lrsmYukawaQuarkCoeff a + lrsmYukawaLeptonCoeff a) i = 4) := by
  refine ⟨fun i => ?_, fun a => ?_, fun i => ?_⟩
  · fin_cases i <;> decide +kernel
  · fin_cases a <;> decide +kernel
  · fin_cases i <;> decide +kernel

/-- **Exact `M_I` Matching Jump Theorem (Complex `10_H` vs. Real `10_H`):**
1. For a **complex `10_H`** with ONE Yukawa coupling `h` (`y_t = h sin β`, `y_b = h cos β`, so
   `h² = y_t² + y_b²`, adding no extra Yukawa parameter), the 2-loop Yukawa gauge-beta coefficient
   jumps at `M_I` by `c_SM^b · y_t² + c_SM^t · y_b²` (`(1/2, 3/2, 2) y_t² + (17/10, 3/2, 2) y_b²`),
   which is strictly positive whenever `0 < y_t² + y_b²` (`0 ≤ y_t², y_b²`).
2. For a **real `10_H`** alone (`y_t = y_b = h`, in tension with measured `m_t ≠ m_b`), the
   2-loop Yukawa beta coefficient is continuous across `M_I` (`(11/5, 3, 4) h²`). -/
theorem mi_yukawa_matching_jump_exact (ytSq ybSq : ℚ) (i : Fin 3) :
    projectLRToSM lrsmYukawaQuarkCoeff i * (ytSq + ybSq) -
      (smYukawaTopCoeff i * ytSq + smYukawaBotCoeff i * ybSq) =
      smYukawaBotCoeff i * ytSq + smYukawaTopCoeff i * ybSq ∧
    projectLRToSM lrsmYukawaQuarkCoeff i * ytSq =
      smYukawaTopCoeff i * ytSq + smYukawaBotCoeff i * ytSq := by
  have h := (machacek_vaughn_yukawa_coeffs_exact.2.2 i).1
  rw [h]; constructor <;> ring

/-! ## 2. Exact Cramer Projections and Sign Theorem Across All 4 `G_{3221D}` Chains -/

/-- Exact rational Cramer coefficients `cI` for the intermediate scale `τ_I = τ_X - Δτ` in terms
of effective `M_Z` inverse couplings `a_eff = a_0 - Δ^{(2,gauge)} + Δ^{(2,Yuk)}`. -/
def thresholdCramerTauICoeffs (nGen : ℕ) (db : ℚ × ℚ × ℚ) : Fin 3 → ℚ :=
  let b := smBeta1OfGen nGen
  let b12 := b 0 - b 1; let b23 := b 1 - b 2
  let db12 := db.1 - db.2.1; let db23 := db.2.1 - db.2.2
  let det := b12 * db23 - b23 * db12
  ![(db23 + b23) / det, (-db23 - db12 - b12 - b23) / det, (db12 + b12) / det]

/-- **Exact Algebraic Sign & Universality Theorem for `y_t` Shifts Across All 4 `G_{3221D}` Chains:**
For EVERY `c ∈ allG3221DChains` and `nGen ∈ {1, 3}`:
1. Universal coupling shifts `(C, C, C)` cancel identically from `τ_X` and `τ_I` (`∑ cX = ∑ cI = 0`)
   and shift `α_GUT⁻¹` by `C` (`∑ cG = 1`).
2. In particular, `SO(10)`-unified `Y_Q = Y_L` above `M_I` (`projectLRToSM (c_LR^Q + c_LR^L) = (4,4,4)`)
   produces **zero** shift in `τ_X` and `τ_I`.
3. Below `M_I` (`c_SM^t = (17/10, 3/2, 2)`) and above `M_I` (`projectLRToSM c_LR^Q = (11/5, 3, 4)`),
   `cX · c_SM^t < 0` and `cX · c_LR^Q < 0` strictly (lowering `M_X`!), while `cI · c_SM^t > 0`
   (raising `M_I`!) and `cG · c_SM^t > 0`, `cG · c_LR^Q > 0` (raising `α_GUT⁻¹`!). -/
theorem g3221D_yukawa_cramer_signs_exact :
    ∀ c ∈ allG3221DChains, ∀ nGen ∈ ([1, 3] : List ℕ),
      let db := c.deltaBetaEff nGen
      let (cX, cG) := thresholdCramerCoeffs nGen db
      let cI := thresholdCramerTauICoeffs nGen db
      let cLRQ := projectLRToSM lrsmYukawaQuarkCoeff
      let cLRQL := projectLRToSM (fun a => lrsmYukawaQuarkCoeff a + lrsmYukawaLeptonCoeff a)
      (∑ i : Fin 3, cX i) = 0 ∧ (∑ i : Fin 3, cI i) = 0 ∧ (∑ i : Fin 3, cG i) = 1 ∧
      (∑ i : Fin 3, cX i * cLRQL i) = 0 ∧ (∑ i : Fin 3, cI i * cLRQL i) = 0 ∧
      (∑ i : Fin 3, cX i * smYukawaTopCoeff i) < 0 ∧
      (∑ i : Fin 3, cX i * smYukawaBotCoeff i) < 0 ∧
      (∑ i : Fin 3, cX i * cLRQ i) < 0 ∧
      0 < (∑ i : Fin 3, cI i * smYukawaTopCoeff i) ∧
      0 < (∑ i : Fin 3, cG i * smYukawaTopCoeff i) ∧
      0 < (∑ i : Fin 3, cG i * cLRQ i) := by
  decide +kernel

/-! ## 3. Certified `MS̄` Running Integrals (`M_t → M_I` SM & `M_I → M_X` `G_{3221D}`) -/

/-- Collect `n + 1` consecutive values of `y_t²(k) / (16π²)` starting from state `s` under
`rk4StepSM rkGridScale 1`. -/
def smYtLoopSeq : ℕ → CoupledSMState → List ℚ
  | 0, s => [s.ytsq]
  | k + 1, s => s.ytsq :: smYtLoopSeq k (rk4StepSM rkGridScale 1 s)

lemma smYtLoopSeq_split (m n : ℕ) (s : CoupledSMState) :
    smYtLoopSeq (m + 1 + n) s =
      smYtLoopSeq m s ++ smYtLoopSeq n (iterateRK4SM rkGridScale 1 (m + 1) s) := by
  induction m generalizing s with
  | zero =>
      have h1 : 0 + 1 + n = n + 1 := by omega
      rw [h1, smYtLoopSeq, iterateRK4SM, iterateRK4SM]; rfl
  | succ m ih =>
      have hidx : m + 1 + 1 + n = (m + 1 + n) + 1 := by omega
      have hiter : iterateRK4SM rkGridScale 1 (m + 1 + 1) s =
          iterateRK4SM rkGridScale 1 (m + 1) (rk4StepSM rkGridScale 1 s) := by
        simp [iterateRK4SM]
      rw [hidx, smYtLoopSeq, hiter, ih (rk4StepSM rkGridScale 1 s)]
      rfl

/-- Exact rational 2-loop SM running trajectory values `y_t²(k) / (16π²)` at integer log steps
`k = ln(μ / M_t) ∈ {0, 1, ..., 20}` from `YukawaCoupledTwoLoopRG.smRunLoop`. -/
def smYtLoopList : List ℚ := smYtLoopSeq 20 smLoopInit

/-- Cached kernel-verified grid values `y_t²(k) / (16π²) × 10⁹` (`k = 0..20`) for O(1) evaluation;
verified identically equal to `smYtLoopList` by `smYtLoopList_verified` below. -/
def smYtLoopGrid : List ℤ :=
  [ 5510605, 4946564, 4491335, 4115032, 3797961, 3526582, 3291265,
    3084958, 2902373, 2739458, 2593057, 2460667, 2340281, 2230265,
    2129276, 2036200, 1950103, 1870195, 1795805, 1726358, 1661359 ]

def smYtLoopVal (k : ℕ) : ℚ := (smYtLoopGrid.getD k 0 : ℚ) / (rkGridScale : ℚ)

/-- Kernel verification that `smYtLoopGrid` matches `iterateRK4SM rkGridScale 1 k smLoopInit`
for every `k ∈ {0, ..., 20}` and is strictly positive and strictly decreasing. -/
theorem smYtLoopList_verified :
    smYtLoopList = smYtLoopGrid.map (fun z => (z : ℚ) / (rkGridScale : ℚ)) ∧
    (List.range 20).all (fun k => decide (smYtLoopVal (k + 1) < smYtLoopVal k)) = true ∧
    0 < smYtLoopVal 20 := by
  let s4 : CoupledSMState :=
    ⟨1418581 / rkGridScale, 2494198 / rkGridScale, 5755768 / rkGridScale,
     3797961 / rkGridScale, 1176 / rkGridScale, 658 / rkGridScale, 441901 / rkGridScale⟩
  let s8 : CoupledSMState :=
    ⟨1488702 / rkGridScale, 2349060 / rkGridScale, 4334127 / rkGridScale,
     2902373 / rkGridScale, 849 / rkGridScale, 664 / rkGridScale, 243321 / rkGridScale⟩
  let s12 : CoupledSMState :=
    ⟨1565948 / rkGridScale, 2219376 / rkGridScale, 3478517 / rkGridScale,
     2340281 / rkGridScale, 655 / rkGridScale, 660 / rkGridScale, 120227 / rkGridScale⟩
  let s16 : CoupledSMState :=
    ⟨1651532 / rkGridScale, 2102966 / rkGridScale, 2906289 / rkGridScale,
     1950103 / rkGridScale, 525 / rkGridScale, 649 / rkGridScale, 41047 / rkGridScale⟩
  have h4  : iterateRK4SM rkGridScale 1 4 smLoopInit = s4 := by decide +kernel
  have h8  : iterateRK4SM rkGridScale 1 4 s4 = s8 := by decide +kernel
  have h12 : iterateRK4SM rkGridScale 1 4 s8 = s12 := by decide +kernel
  have h16 : iterateRK4SM rkGridScale 1 4 s12 = s16 := by decide +kernel
  have h0  : smYtLoopSeq 3 smLoopInit =
      ([5510605, 4946564, 4491335, 4115032] : List ℤ).map (fun z => (z : ℚ) / rkGridScale) := by
    decide +kernel
  have h1  : smYtLoopSeq 3 s4 =
      ([3797961, 3526582, 3291265, 3084958] : List ℤ).map (fun z => (z : ℚ) / rkGridScale) := by
    decide +kernel
  have h2  : smYtLoopSeq 3 s8 =
      ([2902373, 2739458, 2593057, 2460667] : List ℤ).map (fun z => (z : ℚ) / rkGridScale) := by
    decide +kernel
  have h3  : smYtLoopSeq 3 s12 =
      ([2340281, 2230265, 2129276, 2036200] : List ℤ).map (fun z => (z : ℚ) / rkGridScale) := by
    decide +kernel
  have h5  : smYtLoopSeq 4 s16 =
      ([1950103, 1870195, 1795805, 1726358, 1661359] : List ℤ).map (fun z => (z : ℚ) / rkGridScale) := by
    decide +kernel
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  unfold smYtLoopList
  rw [show (20 : ℕ) = 3 + 1 + 16 by rfl, smYtLoopSeq_split, h4,
      show (16 : ℕ) = 3 + 1 + 12 by rfl, smYtLoopSeq_split, h8,
      show (12 : ℕ) = 3 + 1 + 8 by rfl, smYtLoopSeq_split, h12,
      show (8 : ℕ) = 3 + 1 + 4 by rfl, smYtLoopSeq_split, h16,
      h0, h1, h2, h3, h5]
  decide +kernel

/-- Trapezoidal, right-Riemann (lower), and left-Riemann (upper) integrals of `y_t²(t) / (16π²)`
from `t = 0` (`M_t`) to `t = n + frac` (`0 ≤ frac ≤ 1`, `n < 20`). -/
def smYtIntTrap (n : ℕ) (frac : ℚ) : ℚ :=
  ((List.range n).map fun k => (smYtLoopVal k + smYtLoopVal (k + 1)) / 2).sum +
    frac * (smYtLoopVal n + smYtLoopVal (n + 1)) / 2

def smYtIntLo (n : ℕ) (frac : ℚ) : ℚ :=
  ((List.range n).map fun k => smYtLoopVal (k + 1)).sum + frac * smYtLoopVal (n + 1)

def smYtIntHi (n : ℕ) (frac : ℚ) : ℚ :=
  ((List.range n).map fun k => smYtLoopVal k).sum + frac * smYtLoopVal n

/-- Exact rational 4-factor `G_{3221D}` state `(g₃², g₂L², g₂R², g_{B-L}², h²) / (16π²)` for
running the quark bidoublet Yukawa `h` from `M_I` to `M_X`. -/
structure LRSMYukawaState where
  a3 : ℚ
  a2L : ℚ
  a2R : ℚ
  aBL : ℚ
  yq : ℚ
  deriving DecidableEq, Repr

namespace LRSMYukawaState

def add (s t : LRSMYukawaState) : LRSMYukawaState :=
  ⟨s.a3 + t.a3, s.a2L + t.a2L, s.a2R + t.a2R, s.aBL + t.aBL, s.yq + t.yq⟩

def smul (c : ℚ) (s : LRSMYukawaState) : LRSMYukawaState :=
  ⟨c * s.a3, c * s.a2L, c * s.a2R, c * s.aBL, c * s.yq⟩

def round (D : ℕ) (s : LRSMYukawaState) : LRSMYukawaState :=
  ⟨roundRat D s.a3, roundRat D s.a2L, roundRat D s.a2R, roundRat D s.aBL, roundRat D s.yq⟩

def maxAbsDiff (s t : LRSMYukawaState) : ℚ :=
  max (|s.a3 - t.a3|) <| max (|s.a2L - t.a2L|) <|
  max (|s.a2R - t.a2R|) <| max (|s.aBL - t.aBL|) (|s.yq - t.yq|)

end LRSMYukawaState

/-- 1-loop `G_{3221D}` coupled gauge + quark-bidoublet Yukawa beta vector in loop-normalized units:
`d(a_i)/dt = 2 b_i a_i²` (compiled directly from `reductiveBeta1 lrsmAlgebra (so10G3221DFields c 3)`)
and `d(y)/dt = 2 y (c_Y y - 8 a₃ - (9/4) a_{2L} - (9/4) a_{2R} - (1/4) a_{B-L})`, with `c_Y = 6`
for real `10_H` and `c_Y = 5` for complex `10_H`. -/
def betaLRSM (bI : Fin 4 → ℚ) (cY : ℚ) (s : LRSMYukawaState) : LRSMYukawaState :=
  ⟨2 * bI 0 * s.a3 ^ 2, 2 * bI 1 * s.a2L ^ 2, 2 * bI 2 * s.a2R ^ 2, 2 * bI 3 * s.aBL ^ 2,
   2 * s.yq * (cY * s.yq - 8 * s.a3 - (9 / 4) * s.a2L - (9 / 4) * s.a2R - (1 / 4) * s.aBL)⟩

def rk4StepLRSM (bI : Fin 4 → ℚ) (cY : ℚ) (D : ℕ) (h : ℚ) (s : LRSMYukawaState) : LRSMYukawaState :=
  let k1 := LRSMYukawaState.round D (betaLRSM bI cY s)
  let k2 := LRSMYukawaState.round D (betaLRSM bI cY (s.add (k1.smul (h / 2))))
  let k3 := LRSMYukawaState.round D (betaLRSM bI cY (s.add (k2.smul (h / 2))))
  let k4 := LRSMYukawaState.round D (betaLRSM bI cY (s.add (k3.smul h)))
  let comb := (k1.add (k2.smul 2)).add ((k3.smul 2).add k4)
  LRSMYukawaState.round D (s.add (comb.smul (h / 6)))

def iterateRK4LRSM (bI : Fin 4 → ℚ) (cY : ℚ) (D : ℕ) (h : ℚ) :
    ℕ → LRSMYukawaState → LRSMYukawaState
  | 0, s => s
  | n + 1, s => iterateRK4LRSM bI cY D h n (rk4StepLRSM bI cY D h s)

/-- Initial `G_{3221D}` state at `M_I` for a bidoublet chain `c` (`n_g = 3`): gauge couplings
from `a_j⁻¹(M_I) = α_GUT⁻¹ + b_{I,j} Δτ`, quark Yukawa matched continuously `h²(M_I) = y_t²(M_I)`. -/
def lrsmInitState (c : SO10IntermediateChain) : LRSMYukawaState :=
  let s1 := solveSO10Chain c 3
  let fs := so10G3221DFields c 3
  let bI : Fin 4 → ℚ := fun a => reductiveBeta1 ReductiveGaugeAlgebra.lrsmAlgebra fs a
  let aMI (j : Fin 4) : ℚ := roundRat rkGridScale (1 / (fourPiRat * (s1.alphaGUTInv + bI j * s1.deltaTau)))
  let kSM : ℕ := match c with
    | .g3221D_126_real10 => 17
    | .g3221D_126_cx10   => 18
    | .g3221D_16_real10  => 19
    | _                  => 18
  ⟨aMI 0, aMI 1, aMI 2, aMI 3, smYtLoopVal kSM⟩

def lrsmSelfCoeff (c : SO10IntermediateChain) : ℚ :=
  match c with
  | .g3221D_126_cx10 => 5
  | _                => 6

/-- Collect `N + 1` steps of `h²(k) / (16π²)` (`k = 0..N`) along the `G_{3221D}` RK4 flow. -/
def lrsmYqSamples (c : SO10IntermediateChain) (N : ℕ) : List ℚ :=
  let fs := so10G3221DFields c 3
  let bI : Fin 4 → ℚ := fun a => reductiveBeta1 ReductiveGaugeAlgebra.lrsmAlgebra fs a
  let cY := lrsmSelfCoeff c
  let rec go (n : ℕ) (s : LRSMYukawaState) : List ℚ :=
    match n with
    | 0 => [s.yq]
    | k + 1 => s.yq :: go k (rk4StepLRSM bI cY rkGridScale 1 s)
  go N (lrsmInitState c)

/-- Trapezoidal integral `∫₀^{N+frac} h²(t)/(16π²) dt` on a sample list `ys` (`length = N + 2`). -/
def listTrapInt (ys : List ℚ) (N : ℕ) (frac : ℚ) : ℚ :=
  ((List.range N).map fun k => (ys.getD k 0 + ys.getD (k + 1) 0) / 2).sum +
    frac * (ys.getD N 0 + ys.getD (N + 1) 0) / 2

def listRightInt (ys : List ℚ) (N : ℕ) (frac : ℚ) : ℚ :=
  ((List.range N).map fun k => ys.getD (k + 1) 0).sum + frac * ys.getD (N + 1) 0

def listLeftInt (ys : List ℚ) (N : ℕ) (frac : ℚ) : ℚ :=
  ((List.range N).map fun k => ys.getD k 0).sum + frac * ys.getD N 0

/-- Exact rational log-interval endpoints `(nSM, fracSM, nLR, fracLR)` for each `G_{3221D}` chain:
`t_I - t_{M_t} ≈ 2π τ_I - ln(M_t / M_Z)` (`17.442, 18.113, 18.805, 18.113`) and
`2π Δτ` (`14.088, 13.033, 14.542, 15.867`). -/
def chainLogSplitParams (c : SO10IntermediateChain) : ℕ × ℚ × ℕ × ℚ :=
  match c with
  | .g3221D_126_real10 => (17, 442 / 1000, 14,  88 / 1000)
  | .g3221D_126_cx10   => (18, 113 / 1000, 13,  33 / 1000)
  | .g3221D_16_real10  => (18, 805 / 1000, 14, 542 / 1000)
  | .g3221D_16_no10    => (18, 113 / 1000, 15, 867 / 1000)
  | _                  => (18, 113 / 1000, 14, 0)

/-- Certified `G_{3221D}` Yukawa running integral verification across all three bidoublet chains:
1. Step-doubling convergence (`h = 1` vs. `h = 1/2`): physical couplings differ by `< 10⁻⁵`;
2. `h²(t)` is strictly positive and strictly decreasing from `M_I` to `M_X`;
3. Explicit numerical bounds on `I_SM = ∫_{M_t}^{M_I} y_t²/(16π²) dt` (`∈ (51/1000, 58/1000)`)
   and `I_LR = ∫_{M_I}^{M_X} h²/(16π²) dt` (`∈ (17/1000, 22/1000)` for bidoublet chains, `0`
   for `g3221D_16_no10`). -/
theorem yukawa_running_integrals_verified :
    (∀ c ∈ ([.g3221D_126_real10, .g3221D_126_cx10, .g3221D_16_real10] : List SO10IntermediateChain),
      let fs := so10G3221DFields c 3
      let bI : Fin 4 → ℚ := fun a => reductiveBeta1 ReductiveGaugeAlgebra.lrsmAlgebra fs a
      let cY := lrsmSelfCoeff c
      let (_, _, nLR, fracLR) := chainLogSplitParams c
      let s1 := iterateRK4LRSM bI cY rkGridScale 1 nLR (lrsmInitState c)
      let s2 := iterateRK4LRSM bI cY rkGridScale (1 / 2) (2 * nLR) (lrsmInitState c)
      let ys := lrsmYqSamples c (nLR + 1)
      sixteenPiSqRat * s1.maxAbsDiff s2 < 1 / 100000 ∧
      (List.range (nLR + 1)).all (fun k => decide (ys.getD (k + 1) 0 < ys.getD k 0)) = true ∧
      0 < ys.getD (nLR + 1) 0 ∧
      17 / 1000 < listRightInt ys nLR fracLR ∧
      listLeftInt ys nLR fracLR < 22 / 1000) ∧
    (∀ c ∈ allG3221DChains,
      let (nSM, fracSM, _, _) := chainLogSplitParams c
      51 / 1000 < smYtIntLo nSM fracSM ∧ smYtIntHi nSM fracSM < 58 / 1000) := by
  decide +kernel

/-- Exact cached loop-integral bounds `(I_SM^{lo}, I_SM^{hi}, I_LR^{lo}, I_LR^{hi})` for each
chain (`I_LR = 0` for bidoublet-free `g3221D_16_no10`), avoiding repeated RK4 evaluation. -/
def chainYukawaLoopIntBounds (c : SO10IntermediateChain) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let (nSM, fracSM, nLR, fracLR) := chainLogSplitParams c
  let iSM := (smYtIntLo nSM fracSM, smYtIntHi nSM fracSM)
  if !chainHasRenormalizableLRYukawa c then (iSM, (0, 0))
  else
    let ys := lrsmYqSamples c (nLR + 1)
    (iSM, (listRightInt ys nLR fracLR, listLeftInt ys nLR fracLR))

/-- Trapezoidal central loop integrals `(I_SM^{trap}, I_LR^{trap})` (`I_LR = 0` for `no10`). -/
def chainYukawaLoopIntCentral (c : SO10IntermediateChain) : ℚ × ℚ :=
  let (nSM, fracSM, nLR, fracLR) := chainLogSplitParams c
  let iSM := smYtIntTrap nSM fracSM
  if !chainHasRenormalizableLRYukawa c then (iSM, 0)
  else (iSM, listTrapInt (lrsmYqSamples c (nLR + 1)) nLR fracLR)

/-- Yukawa matching & sensitivity mode (`gaugeOnly`: pure gauge-only baseline with `Δ^{(Yuk)} = 0`;
`primary`: physical `MS̄` `y_t` + `(4,3,3,1)` above `M_I` for `n_g = 3`, `y_u = 0` for `n_g = 1`;
plus `ng1CounterfactualYt`, `smContinuation`, `so10UnifiedQL`, and `largeTanBeta` sensitivities). -/
inductive YukawaMatchingMode where
  | gaugeOnly | primary | ng1CounterfactualYt | smContinuation | so10UnifiedQL | largeTanBeta
  deriving DecidableEq, Repr

/-- Effective SM-projected Yukawa feedback vectors `(cBelow, cAbove)` for `(chain, nGen, mode)`. -/
def yukawaFeedbackPair (c : SO10IntermediateChain) (nGen : ℕ) (mode : YukawaMatchingMode) :
    (Fin 3 → ℚ) × (Fin 3 → ℚ) :=
  let active : Bool := (mode != .gaugeOnly) && ((nGen == 3) || (mode == .ng1CounterfactualYt))
  if !active then (fun _ => 0, fun _ => 0)
  else
    let cLRQ := projectLRToSM lrsmYukawaQuarkCoeff
    let cLRQL := projectLRToSM (fun a => lrsmYukawaQuarkCoeff a + lrsmYukawaLeptonCoeff a)
    match mode with
    | .gaugeOnly => (fun _ => 0, fun _ => 0)
    | .primary | .ng1CounterfactualYt =>
        (smYukawaTopCoeff, if chainHasRenormalizableLRYukawa c then cLRQ else fun _ => 0)
    | .smContinuation =>
        (smYukawaTopCoeff, if chainHasRenormalizableLRYukawa c then smYukawaTopCoeff else fun _ => 0)
    | .so10UnifiedQL =>
        (smYukawaTopCoeff, if chainHasRenormalizableLRYukawa c then cLRQL else fun _ => 0)
    | .largeTanBeta =>
        (fun i => smYukawaTopCoeff i + smYukawaBotCoeff i,
         if chainHasRenormalizableLRYukawa c then cLRQ else fun _ => 0)

/-- Real-valued 2-loop Yukawa shift `Δ_i^{(2,Yuk)} = (cBelow_i · I_SM + cAbove_i · I_LR) / (2π)`. -/
noncomputable def yukawaShiftReal (c : SO10IntermediateChain) (nGen : ℕ)
    (mode : YukawaMatchingMode) (i : Fin 3) : ℝ :=
  (((yukawaFeedbackPair c nGen mode).1 i : ℝ) * ((chainYukawaLoopIntCentral c).1 : ℝ) +
   ((yukawaFeedbackPair c nGen mode).2 i : ℝ) * ((chainYukawaLoopIntCentral c).2 : ℝ)) / (2 * Real.pi)

def yukawaShiftLoRat (c : SO10IntermediateChain) (nGen : ℕ)
    (mode : YukawaMatchingMode) (i : Fin 3) : ℚ :=
  ((yukawaFeedbackPair c nGen mode).1 i * (chainYukawaLoopIntBounds c).1.1 +
   (yukawaFeedbackPair c nGen mode).2 i * (chainYukawaLoopIntBounds c).2.1) / (2 * (31416 / 10000 : ℚ))

def yukawaShiftHiRat (c : SO10IntermediateChain) (nGen : ℕ)
    (mode : YukawaMatchingMode) (i : Fin 3) : ℚ :=
  ((yukawaFeedbackPair c nGen mode).1 i * (chainYukawaLoopIntBounds c).1.2 +
   (yukawaFeedbackPair c nGen mode).2 i * (chainYukawaLoopIntBounds c).2.2) / (2 * (31415 / 10000 : ℚ))

/-- All six `YukawaMatchingMode` values (`gaugeOnly` baseline + `primary` + 4 sensitivities). -/
def allYukawaMatchingModes : List YukawaMatchingMode :=
  [.gaugeOnly, .primary, .ng1CounterfactualYt, .smContinuation, .so10UnifiedQL, .largeTanBeta]

/-- Soundness of the rational Yukawa shift enclosure across all `4` chains, `nGen ∈ {1, 3}`, and
all `6` matching/sensitivity modes. -/
theorem yukawaShiftReal_mem_ratBounds :
    ∀ c ∈ allG3221DChains, ∀ nGen ∈ ([1, 3] : List ℕ),
      ∀ mode ∈ allYukawaMatchingModes,
        ∀ i : Fin 3,
          (yukawaShiftLoRat c nGen mode i : ℝ) ≤ yukawaShiftReal c nGen mode i ∧
          yukawaShiftReal c nGen mode i ≤ (yukawaShiftHiRat c nGen mode i : ℝ) := by
  have hint : ∀ c ∈ allG3221DChains,
      0 ≤ (chainYukawaLoopIntBounds c).1.1 ∧
      (chainYukawaLoopIntBounds c).1.1 ≤ (chainYukawaLoopIntCentral c).1 ∧
      (chainYukawaLoopIntCentral c).1 ≤ (chainYukawaLoopIntBounds c).1.2 ∧
      0 ≤ (chainYukawaLoopIntBounds c).2.1 ∧
      (chainYukawaLoopIntBounds c).2.1 ≤ (chainYukawaLoopIntCentral c).2 ∧
      (chainYukawaLoopIntCentral c).2 ≤ (chainYukawaLoopIntBounds c).2.2 := by
    decide +kernel
  have hcoeff : ∀ c ∈ allG3221DChains, ∀ nGen ∈ ([1, 3] : List ℕ),
      ∀ mode ∈ allYukawaMatchingModes,
        ∀ i : Fin 3, 0 ≤ (yukawaFeedbackPair c nGen mode).1 i ∧
          0 ≤ (yukawaFeedbackPair c nGen mode).2 i := by
    intro c hc nGen hn mode hm i
    revert c hc nGen hn mode hm
    fin_cases i <;> decide +kernel
  intro c hc nGen hn mode hm i
  have hi := hint c hc
  have hcf := hcoeff c hc nGen hn mode hm i
  set cB : ℚ := (yukawaFeedbackPair c nGen mode).1 i
  set cA : ℚ := (yukawaFeedbackPair c nGen mode).2 i
  set iSM : ℚ := (chainYukawaLoopIntCentral c).1
  set iLR : ℚ := (chainYukawaLoopIntCentral c).2
  set iSMLo : ℚ := (chainYukawaLoopIntBounds c).1.1
  set iSMHi : ℚ := (chainYukawaLoopIntBounds c).1.2
  set iLRLo : ℚ := (chainYukawaLoopIntBounds c).2.1
  set iLRHi : ℚ := (chainYukawaLoopIntBounds c).2.2
  have h0 : 0 ≤ cB * iSMLo + cA * iLRLo := by nlinarith [hi.1, hi.2.2.2.1, hcf.1, hcf.2]
  have h1 : cB * iSMLo + cA * iLRLo ≤ cB * iSM + cA * iLR := by nlinarith [hi.2.1, hi.2.2.2.2.1, hcf.1, hcf.2]
  have h2 : cB * iSM + cA * iLR ≤ cB * iSMHi + cA * iLRHi := by nlinarith [hi.2.2.1, hi.2.2.2.2.2, hcf.1, hcf.2]
  have h0R : (0 : ℝ) ≤ (cB : ℝ) * (iSMLo : ℝ) + (cA : ℝ) * (iLRLo : ℝ) := by exact_mod_cast h0
  have h1R : (cB : ℝ) * (iSMLo : ℝ) + (cA : ℝ) * (iLRLo : ℝ) ≤ (cB : ℝ) * (iSM : ℝ) + (cA : ℝ) * (iLR : ℝ) := by
    exact_mod_cast h1
  have h2R : (cB : ℝ) * (iSM : ℝ) + (cA : ℝ) * (iLR : ℝ) ≤ (cB : ℝ) * (iSMHi : ℝ) + (cA : ℝ) * (iLRHi : ℝ) := by
    exact_mod_cast h2
  have hpiLo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpiHi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  unfold yukawaShiftLoRat yukawaShiftHiRat yukawaShiftReal
  change (((cB * iSMLo + cA * iLRLo) / (2 * (31416 / 10000 : ℚ)) : ℚ) : ℝ) ≤
      ((cB : ℝ) * (iSM : ℝ) + (cA : ℝ) * (iLR : ℝ)) / (2 * Real.pi) ∧
    ((cB : ℝ) * (iSM : ℝ) + (cA : ℝ) * (iLR : ℝ)) / (2 * Real.pi) ≤
      (((cB * iSMHi + cA * iLRHi) / (2 * (31415 / 10000 : ℚ)) : ℚ) : ℝ)
  push_cast
  constructor
  · have hinv : (2 * (31416 / 10000 : ℝ))⁻¹ ≤ (2 * Real.pi)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul h1R hinv (by positivity) (by linarith)
  · have hinv : (2 * Real.pi)⁻¹ ≤ (2 * (31415 / 10000 : ℝ))⁻¹ := inv_anti₀ (by positivity) (by linarith)
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul h2R hinv (by positivity) (by linarith)

end EverythingIsALie.Occam.SO10TwoLoopYukawa
