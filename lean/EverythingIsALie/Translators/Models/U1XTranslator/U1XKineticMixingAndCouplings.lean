/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.MultiGroupOccamMenu
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# First-Principles 1-Loop `U(1)_Y × U(1)_X` Kinetic-Mixing Trace and Fermion `Z'` Couplings

Computes the 1-loop hypercharge–`U(1)_X` kinetic-mixing beta coefficient `b_{YX}` and tree-level
vector/axial couplings `(g_V^f, g_A^f)` and partial widths `Γ(Z' → f f̄)` directly from each
model's `m.fermions` and `m.scalars` on `smBmLGroup = SU(3)_c × SU(2)_L × U(1)_Y × U(1)_X`:

1. **Exact 1-Loop Kinetic-Mixing Normalization (`1 / (12 π²)` Convention):**
   in `ℒ_kin = -(1/4) B_{μν} B^{μν} - (1/4) X_{μν} X^{μν} - (ε/2) B_{μν} X^{μν}`, the 1-loop
   RG evolution of kinetic mixing near `ε = 0` is
   `μ (dε / dμ) = -(g_Y g_X / (12 π²)) · (b_{YX}^{ferm} + b_{YX}^{scal})`,
   where `Y = q_Y / 6`, `b_{YX}^{ferm} = ∑_{ψ ∈ fermions} d_R(ψ) Y(ψ) q_X(ψ)` (over left-handed
   Weyl multiplets), and `b_{YX}^{scal} = ∑_{s ∈ scalars} w(s) d_R(s) Y(s) q_X(s)` with
   `w(s) = 1/2` for complex scalars and `w(s) = 1/4` for real scalars.
2. **Exact Algebraic Trace Theorems Across All 8 Fermion Charge Assignments:**
   - **Universal `univ a b 1` (all `a, b : ℤ`):** exact closed-form polynomials
     `b_{YX}^{ferm} = 24 a + 60 b` and `b_{YX}^{scal} = (3/2) b` (`[.higgs]`, `[.higgs, .breaker]`)
     or `3 b` (`[.higgs, .higgs]`), proved directly from `sm3GenU1XFermions`.
   - **Pure `B − L` (`univ 1 0 1`):** `b_{YX}^{ferm} = 24 ≠ 0`, `b_{YX}^{scal} = 0`.
   - **`SO(10) ⊃ SU(5) × U(1)_X` (`univ 5 (-2) 3`):** `b_{YX}^{ferm} = 0` identically
     (orthogonality of `U(1)_Y` and `U(1)_X` inside `SO(10)` `16`), while the single Higgs doublet
     `(Y = 1/2, q_X = -2)` generates nonzero `b_{YX}^{scal} = -1` (or `-2` for 2HDM) below `M_GUT`.
   - **Gauged `L_μ − L_τ` (`withNuR ∈ {false, true}`):** BOTH `b_{YX}^{ferm} = 0` and
     `b_{YX}^{scal} = 0` identically (zero UV-divergent 1-loop kinetic mixing), leaving only the
     finite IR lepton-mass threshold `ε_{1-loop}^{IR} = (e g_X / (6 π²)) log(m_τ / m_μ)`.
3. **Tree-Level Fermion Vector/Axial Couplings and Reduced Partial Widths:**
   reads `(q_L, q_R)` directly from `m.fermions` for every SM fermion species (`u, d, e, μ, τ`,
   `ν_e, ν_μ, ν_τ`, plus `ν_R` when present), proves the exact sum rule matching
   `(1/2) ∑_ψ d_R(ψ) q_X(ψ)²`, and proves that all `6` universal models satisfy
   `c_u > 0, c_d > 0, c_e > 0` whereas both `L_μ − L_τ` models have `c_u = c_d = c_e = 0` and
   `c_μ = c_τ = 1 > 0`.
-/

namespace EverythingIsALie.Translators.U1X
open EverythingIsALie.Occam
open SymmetryPhysics.Gauge.CertifiedAnomalyEnumerator
open SymmetryPhysics.Gauge.CertifiedReductive
open SymmetryPhysics.Lie
open SymmetryPhysics.Lie.Representations

/-! ## 1. Exact 1-Loop Kinetic-Mixing Beta Coefficient `b_{YX}` (`1 / (12 π²)` Convention) -/

/-- Total non-Abelian multiplet dimension `d_R = dim(r_3) · dim(r_2)` on `smBmLGroup`. -/
def smBmLMulDim (r : Fin 2 → HighestWeight) : ℚ :=
  repDim (.su 3) (r 0) * repDim (.su 2) (r 1)

/-- Exact 1-loop Weyl-fermion kinetic-mixing trace `b_{YX}^{ferm} = ∑_ψ d_R(ψ) (q_Y(ψ)/6) q_X(ψ)`
in the `μ dε/dμ = -(g_Y g_X / (12 π²)) (b_{YX}^{ferm} + b_{YX}^{scal})` convention for
`ℒ_kin = -(1/4) B_{μν}² - (1/4) X_{μν}² - (ε/2) B_{μν} X^{μν}`. -/
def u1XBetaYXFerm (ferms : List (ChiralMultiplet smBmLGroup)) : ℚ :=
  (ferms.map fun ψ => smBmLMulDim ψ.reps * ((ψ.u1Charges 0 : ℚ) / 6) * (ψ.u1Charges 1 : ℚ)).sum

/-- Exact 1-loop scalar kinetic-mixing trace `b_{YX}^{scal} = ∑_s w(s) d_R(s) (q_Y(s)/6) q_X(s)`
with `w(s) = 1/2` for complex scalars and `w(s) = 1/4` for real scalars. -/
def u1XBetaYXScal (scals : List (ScalarMultipletSpec smBmLGroup 0)) : ℚ :=
  (scals.map fun s =>
    (if s.isReal then (1 / 4 : ℚ) else 1 / 2) *
      smBmLMulDim s.reps * ((s.u1Charges 0 : ℚ) / 6) * (s.u1Charges 1 : ℚ)).sum

/-- Combined 1-loop kinetic-mixing beta coefficient `b_{YX} = b_{YX}^{ferm} + b_{YX}^{scal}`. -/
def u1XBetaYXTotal (ferms : List (ChiralMultiplet smBmLGroup))
    (scals : List (ScalarMultipletSpec smBmLGroup 0)) : ℚ :=
  u1XBetaYXFerm ferms + u1XBetaYXScal scals

/-- **Closed-Form Polynomial Formula for All `univ a b 1` (`a, b : ℤ`):**
proved directly from `sm3GenU1XFermions a b 1` and `U1XFermionTag.mkScalar`:
- `b_{YX}^{ferm} = 24 a + 60 b` (i.e. `24 + 60 b` at `a = 1`),
- `b_{YX}^{scal} = (3/2) b` for `[.higgs]` and `[.higgs, .breaker]`, and `3 b` for `[.higgs, .higgs]`. -/
theorem u1x_betaYX_univ_polynomial_forall (a b : ℤ) :
    u1XBetaYXFerm (sm3GenU1XFermions a b 1) = 24 * (a : ℚ) + 60 * (b : ℚ) ∧
    u1XBetaYXScal ([.higgs].map (U1XFermionTag.univ a b 1).mkScalar) = (3 / 2 : ℚ) * (b : ℚ) ∧
    u1XBetaYXScal ([.higgs, .breaker].map (U1XFermionTag.univ a b 1).mkScalar) =
      (3 / 2 : ℚ) * (b : ℚ) ∧
    u1XBetaYXScal ([.higgs, .higgs].map (U1XFermionTag.univ a b 1).mkScalar) =
      3 * (b : ℚ) := by
  have hd : repDim (.su 3) hwTrivial = 1 ∧ repDim (.su 3) hwSUFund = 3 ∧
      repDim (.su 3) (hwSUAntifund 3) = 3 ∧ repDim (.su 2) hwTrivial = 1 ∧
      repDim (.su 2) hwSUFund = 2 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [u1XBetaYXFerm, sm3GenU1XFermions, smBmLMulDim, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1,
      hd.2.2.2.2]
    ring
  · simp [u1XBetaYXScal, U1XFermionTag.mkScalar, smBmLMulDim, hd.1, hd.2.2.2.2]; ring
  · simp [u1XBetaYXScal, U1XFermionTag.mkScalar, smBmLMulDim, hd.1, hd.2.2.2.1, hd.2.2.2.2]; ring
  · simp [u1XBetaYXScal, U1XFermionTag.mkScalar, smBmLMulDim, hd.1, hd.2.2.2.2]; ring

/-- **Complete 1-Loop Kinetic-Mixing Classification Across All 8 Fermion Charge Assignments:**
1. **Gauged `L_μ − L_τ` (`withNuR ∈ {false, true}`):** BOTH `b_{YX}^{ferm} = 0` AND
   `b_{YX}^{scal} = 0` identically across all 3 scalar sectors (zero UV-divergent kinetic mixing).
2. **`SO(10) ⊃ SU(5) × U(1)_X` (`univ 5 (-2) 3`):** `b_{YX}^{ferm} = 0` identically
   (orthogonality inside `SO(10)` `16`), while `b_{YX}^{scal} = -1 ≠ 0` (`[.higgs]`,
   `[.higgs, .breaker]`) and `b_{YX}^{scal} = -2 ≠ 0` (`[.higgs, .higgs]`).
3. **Pure `B − L` (`univ 1 0 1`):** `b_{YX}^{ferm} = 24 ≠ 0` and `b_{YX}^{scal} = 0` across all 3
   scalar sectors.
4. **General `univ 1 b 1` (`b ∈ {1, -1, 2, -2}`):** `b_{YX}^{ferm} = 24 + 60 b ≠ 0` and
   `b_{YX}^{scal} ≠ 0` across all 3 scalar sectors. -/
theorem u1x_kinetic_mixing_trace_classification :
    (∀ w : Bool, ∀ sc ∈ u1XScalarSectors,
      u1XBetaYXFerm (U1XFermionTag.lMuMinusLTau w).fermions = 0 ∧
      u1XBetaYXScal (sc.map (U1XFermionTag.lMuMinusLTau w).mkScalar) = 0 ∧
      u1XBetaYXTotal (U1XFermionTag.lMuMinusLTau w).fermions
        (sc.map (U1XFermionTag.lMuMinusLTau w).mkScalar) = 0) ∧
    (u1XBetaYXFerm (U1XFermionTag.univ 5 (-2) 3).fermions = 0 ∧
      u1XBetaYXScal ([.higgs].map (U1XFermionTag.univ 5 (-2) 3).mkScalar) = -1 ∧
      u1XBetaYXScal ([.higgs, .breaker].map (U1XFermionTag.univ 5 (-2) 3).mkScalar) = -1 ∧
      u1XBetaYXScal ([.higgs, .higgs].map (U1XFermionTag.univ 5 (-2) 3).mkScalar) = -2 ∧
      ∀ sc ∈ u1XScalarSectors,
        u1XBetaYXScal (sc.map (U1XFermionTag.univ 5 (-2) 3).mkScalar) ≠ 0) ∧
    (u1XBetaYXFerm (U1XFermionTag.univ 1 0 1).fermions = 24 ∧
      ∀ sc ∈ u1XScalarSectors,
        u1XBetaYXScal (sc.map (U1XFermionTag.univ 1 0 1).mkScalar) = 0) ∧
    (∀ b ∈ ([1, -1, 2, -2] : List ℤ), ∀ sc ∈ u1XScalarSectors,
      u1XBetaYXFerm (U1XFermionTag.univ 1 b 1).fermions = 24 + 60 * (b : ℚ) ∧
      u1XBetaYXFerm (U1XFermionTag.univ 1 b 1).fermions ≠ 0 ∧
      u1XBetaYXScal (sc.map (U1XFermionTag.univ 1 b 1).mkScalar) ≠ 0) := by
  decide +kernel

/-- Finite IR 1-loop threshold kinetic mixing between the photon and `Z'` in gauged `L_μ − L_τ`
(`q² = 0` limit): `ε_{1-loop}^{IR} = (e g_X / (6 π²)) log(m_τ / m_μ)`
`= (e g_X / (12 π²)) log(m_τ² / m_μ²)` (Araki et al. `arXiv:1702.01497`;
Bauer et al. `arXiv:1803.05466`). -/
noncomputable def epsilonIR_LMuMinusLTau (e gX mMu mTau : ℝ) : ℝ :=
  (e * gX / (6 * Real.pi ^ 2)) * Real.log (mTau / mMu)

/-- **Properties & Non-Vacuous Sanity Check of Finite IR `L_μ − L_τ` Kinetic Mixing:**
1. Exact algebraic equivalence with `(e g_X / (12 π²)) log(m_τ² / m_μ²)`;
2. Vanishes when `m_τ = m_μ`, and strictly positive whenever `e, g_X > 0` and `0 < m_μ < m_τ`;
3. At PDG 2024 `e = 0.303`, `m_μ = 105.66 MeV`, `m_τ = 1776.86 MeV`,
   `0.01 · g_X < ε_{1-loop}^{IR} < 0.02 · g_X` (textbook `≈ 0.0144 g_X`). -/
theorem epsilonIR_LMuMinusLTau_properties :
    (∀ e gX mMu mTau : ℝ, 0 < mMu → 0 < mTau →
      epsilonIR_LMuMinusLTau e gX mMu mTau =
        (e * gX / (12 * Real.pi ^ 2)) * Real.log (mTau ^ 2 / mMu ^ 2)) ∧
    (∀ e gX m : ℝ, 0 < m → epsilonIR_LMuMinusLTau e gX m m = 0) ∧
    (∀ e gX mMu mTau : ℝ, 0 < e → 0 < gX → 0 < mMu → mMu < mTau →
      0 < epsilonIR_LMuMinusLTau e gX mMu mTau) ∧
    (∀ gX : ℝ, 0 < gX →
      (1 / 100 : ℝ) * gX < epsilonIR_LMuMinusLTau (303 / 1000) gX (10566 / 100) (177686 / 100) ∧
      epsilonIR_LMuMinusLTau (303 / 1000) gX (10566 / 100) (177686 / 100) < (2 / 100 : ℝ) * gX) := by
  refine ⟨fun e gX mMu mTau hMu hTau => ?_, fun e gX m hm => ?_, fun e gX mMu mTau he hg hMu hlt => ?_,
    fun gX hg => ?_⟩
  · unfold epsilonIR_LMuMinusLTau
    rw [show mTau ^ 2 / mMu ^ 2 = (mTau / mMu) ^ 2 by ring, Real.log_pow]
    push_cast; ring
  · simp [epsilonIR_LMuMinusLTau, div_self hm.ne']
  · unfold epsilonIR_LMuMinusLTau
    have hlog : 0 < Real.log (mTau / mMu) := Real.log_pos ((one_lt_div hMu).mpr hlt)
    have hpi := Real.pi_pos
    positivity
  · unfold epsilonIR_LMuMinusLTau
    have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hratio_lo : (16 : ℝ) < (177686 / 100 : ℝ) / (10566 / 100 : ℝ) := by norm_num
    have hratio_hi : (177686 / 100 : ℝ) / (10566 / 100 : ℝ) < 17 := by norm_num
    have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := by
      have hexp : Real.exp (69 / 100 : ℝ) < 2 := by
        have hstep := Real.exp_bound (x := (69 / 100 : ℝ)) (n := 4) (by norm_num) (by norm_num)
        simp [Finset.sum_range_succ, Nat.factorial] at hstep
        linarith [abs_le.mp hstep]
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    have hlog_lo : (276 / 100 : ℝ) < Real.log ((177686 / 100 : ℝ) / (10566 / 100 : ℝ)) := by
      have h1 : Real.log (16 : ℝ) < Real.log ((177686 / 100 : ℝ) / (10566 / 100 : ℝ)) :=
        Real.log_lt_log (by norm_num) hratio_lo
      have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    have hlog_hi : Real.log ((177686 / 100 : ℝ) / (10566 / 100 : ℝ)) < 3 := by
      have h1 : Real.log ((177686 / 100 : ℝ) / (10566 / 100 : ℝ)) < Real.log (17 : ℝ) :=
        Real.log_lt_log (by positivity) hratio_hi
      have h17 : (17 : ℝ) < Real.exp 3 := by
        have he1 : (27 / 10 : ℝ) < Real.exp 1 := by
          have := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 5
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h3]; nlinarith [sq_nonneg (Real.exp 1)]
      have hlt : Real.log 17 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h17
      linarith
    have hpre_lo : (303 / 1000 : ℝ) * gX / (6 * (315 / 100 : ℝ) ^ 2) <
        (303 / 1000 : ℝ) * gX / (6 * Real.pi ^ 2) := by
      exact div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
    have hpre_hi : (303 / 1000 : ℝ) * gX / (6 * Real.pi ^ 2) <
        (303 / 1000 : ℝ) * gX / (6 * (314 / 100 : ℝ) ^ 2) := by
      exact div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
    constructor
    · have hc : (1 / 100 : ℝ) < (303 / 1000 : ℝ) / (6 * (315 / 100 : ℝ) ^ 2) * (276 / 100 : ℝ) := by
        norm_num
      have hnum : (1 / 100 : ℝ) * gX <
          ((303 / 1000 : ℝ) * gX / (6 * (315 / 100 : ℝ) ^ 2)) * (276 / 100 : ℝ) := by
        have := mul_lt_mul_of_pos_right hc hg
        rwa [show (303 / 1000 : ℝ) / (6 * (315 / 100 : ℝ) ^ 2) * (276 / 100 : ℝ) * gX =
          ((303 / 1000 : ℝ) * gX / (6 * (315 / 100 : ℝ) ^ 2)) * (276 / 100 : ℝ) by ring] at this
      have hmul : ((303 / 1000 : ℝ) * gX / (6 * (315 / 100 : ℝ) ^ 2)) * (276 / 100 : ℝ) <
          ((303 / 1000 : ℝ) * gX / (6 * Real.pi ^ 2)) *
            Real.log ((177686 / 100 : ℝ) / (10566 / 100 : ℝ)) :=
        mul_lt_mul'' hpre_lo hlog_lo (by positivity) (by positivity)
      linarith
    · have hc : (303 / 1000 : ℝ) / (6 * (314 / 100 : ℝ) ^ 2) * 3 < 2 / 100 := by norm_num
      have hnum : ((303 / 1000 : ℝ) * gX / (6 * (314 / 100 : ℝ) ^ 2)) * 3 <
          (2 / 100 : ℝ) * gX := by
        have := mul_lt_mul_of_pos_right hc hg
        rwa [show (303 / 1000 : ℝ) / (6 * (314 / 100 : ℝ) ^ 2) * 3 * gX =
          ((303 / 1000 : ℝ) * gX / (6 * (314 / 100 : ℝ) ^ 2)) * 3 by ring] at this
      have hmul : ((303 / 1000 : ℝ) * gX / (6 * Real.pi ^ 2)) *
            Real.log ((177686 / 100 : ℝ) / (10566 / 100 : ℝ)) <
          ((303 / 1000 : ℝ) * gX / (6 * (314 / 100 : ℝ) ^ 2)) * 3 :=
        mul_lt_mul'' hpre_hi hlog_hi (by positivity) (by linarith)
      linarith

/-! ## 2. Exact Tree-Level Vector/Axial Couplings and `Z'` Partial Widths from `m.fermions` -/

/-- Pure-data Dirac fermion species coupling `(q_L, q_R, g_V, g_A)` and reduced partial width
`c_f = Γ(Z' → f f̄) / (g_X² M_{Z'} / (12 π)) = N_c ((g_V^f)² + (g_A^f)²) = N_c (q_L² + q_R²) / 2`
in the massless fermion limit `m_f ≪ M_{Z'}`. -/
structure SpeciesCoupling where
  nc : ℚ
  qL : ℚ
  qR : ℚ
  gV : ℚ
  gA : ℚ
  reducedWidth : ℚ
  deriving DecidableEq, Repr

/-- Construct `SpeciesCoupling` from left/right `U(1)_X` charges `(q_L, q_R)` and color `N_c`. -/
def mkSpeciesCoupling (nc qL qR : ℚ) : SpeciesCoupling :=
  let gV := (qL + qR) / 2
  let gA := (qR - qL) / 2
  ⟨nc, qL, qR, gV, gA, nc * (gV ^ 2 + gA ^ 2)⟩

/-- Algebraic equivalence `N_c (g_V² + g_A²) = N_c (q_L² + q_R²) / 2`. -/
theorem mkSpeciesCoupling_reducedWidth_eq (nc qL qR : ℚ) :
    (mkSpeciesCoupling nc qL qR).reducedWidth = nc * (qL ^ 2 + qR ^ 2) / 2 := by
  simp [mkSpeciesCoupling]; ring

/-- Filter `m.fermions` by `(SU(3), SU(2), q_Y)` quantum numbers and return their `q_X` charges. -/
def filterChargesByRep (ferms : List (ChiralMultiplet smBmLGroup))
    (r3 r2 : HighestWeight) (qY : ℤ) : List ℚ :=
  (ferms.filter fun ψ => ψ.reps 0 == r3 && ψ.reps 1 == r2 && ψ.u1Charges 0 == qY).map
    fun ψ => (ψ.u1Charges 1 : ℚ)

/-- Pure-data per-species `Z'` coupling and partial-width table extracted directly from `m.fermions`. -/
structure U1XFermionCouplingTable where
  u : SpeciesCoupling
  d : SpeciesCoupling
  e : SpeciesCoupling
  mu : SpeciesCoupling
  tau : SpeciesCoupling
  nuLRedWidths : List ℚ
  nuRRedWidths : List ℚ
  hasNuR : Bool
  totalRedWidth : ℚ
  deriving DecidableEq, Repr

/-- Algorithmic extraction of tree-level `(g_V, g_A)` and reduced partial widths directly from
`ferms : List (ChiralMultiplet smBmLGroup)`. Right-handed fermion charges are obtained via
conjugation `q_R(f) = -q_X(f_R^c)`. -/
def extractFermionCouplings (ferms : List (ChiralMultiplet smBmLGroup)) : U1XFermionCouplingTable :=
  let qQL := filterChargesByRep ferms hwSUFund hwSUFund 1
  let qURc := filterChargesByRep ferms (hwSUAntifund 3) hwTrivial (-4)
  let qDRc := filterChargesByRep ferms (hwSUAntifund 3) hwTrivial 2
  let qLL := filterChargesByRep ferms hwTrivial hwSUFund (-3)
  let qERc := filterChargesByRep ferms hwTrivial hwTrivial 6
  let qNuRc := filterChargesByRep ferms hwTrivial hwTrivial 0
  let uC := mkSpeciesCoupling 3 (qQL.getD 0 0) (-(qURc.getD 0 0))
  let dC := mkSpeciesCoupling 3 (qQL.getD 0 0) (-(qDRc.getD 0 0))
  let eC := mkSpeciesCoupling 1 (qLL.getD 0 0) (-(qERc.getD 0 0))
  let muC := mkSpeciesCoupling 1 (qLL.getD 1 0) (-(qERc.getD 1 0))
  let tauC := mkSpeciesCoupling 1 (qLL.getD 2 0) (-(qERc.getD 2 0))
  let nuLW := qLL.map fun q => q ^ 2 / 2
  let nuRW := qNuRc.map fun q => q ^ 2 / 2
  let tot := 3 * uC.reducedWidth + 3 * dC.reducedWidth +
    eC.reducedWidth + muC.reducedWidth + tauC.reducedWidth + nuLW.sum + nuRW.sum
  ⟨uC, dC, eC, muC, tauC, nuLW, nuRW, !qNuRc.isEmpty, tot⟩

/-- Direct Weyl-multiplet total reduced width `(1/2) ∑_ψ d_R(ψ) q_X(ψ)²`
(`= Γ_tot(Z' → f f̄) / (g_X² M_{Z'} / (12 π))`). -/
def directTotalRedWidth (ferms : List (ChiralMultiplet smBmLGroup)) : ℚ :=
  (1 / 2 : ℚ) * (ferms.map fun ψ => smBmLMulDim ψ.reps * ((ψ.u1Charges 1 : ℚ) ^ 2)).sum

/-- **Exact Partial-Width Sum Rule & Universal-vs.-Leptophilic Coupling Dichotomy:**
across ALL `8` fermion assignments in `allU1XFermions`:
1. The sum of per-species partial widths (`3 u + 3 d + e + μ + τ + ν_L + ν_R`) equals the direct
   Weyl-multiplet trace `(1/2) ∑_ψ d_R(ψ) q_X(ψ)²` identically;
2. Every universal model (`univ 1 b 1` for `b ∈ {0, 1, -1, 2, -2}` and `SO(10)` `univ 5 (-2) 3`)
   couples at tree level to up quarks, down quarks, and electrons (`c_u > 0, c_d > 0, c_e > 0`,
   with flavor-universal `c_e = c_μ = c_τ > 0` and `hasNuR = true`);
3. Both gauged `L_μ − L_τ` models (`withNuR = false, true`) have identically zero tree-level quark
   and electron couplings (`c_u = c_d = c_e = 0`, zero `ν_e` width) and equal muon/tau widths
   `c_μ = c_τ = 1 > 0` (total reduced width `3` without `ν_R`, `4` with light `ν_R`). -/
theorem u1x_partial_widths_and_coupling_dichotomy :
    (∀ f ∈ allU1XFermions,
      (extractFermionCouplings f.fermions).totalRedWidth = directTotalRedWidth f.fermions) ∧
    (∀ f ∈ (([0, 1, -1, 2, -2] : List ℤ).map (fun b => U1XFermionTag.univ 1 b 1) ++
        [.univ 5 (-2) 3]),
      let t := extractFermionCouplings f.fermions
      0 < t.u.reducedWidth ∧ 0 < t.d.reducedWidth ∧ 0 < t.e.reducedWidth ∧
      t.e.reducedWidth = t.mu.reducedWidth ∧ t.e.reducedWidth = t.tau.reducedWidth ∧
      t.hasNuR = true) ∧
    (∀ w : Bool,
      let t := extractFermionCouplings (U1XFermionTag.lMuMinusLTau w).fermions
      t.u.reducedWidth = 0 ∧ t.d.reducedWidth = 0 ∧ t.e.reducedWidth = 0 ∧
      t.nuLRedWidths.getD 0 1 = 0 ∧
      t.mu.reducedWidth = 1 ∧ t.tau.reducedWidth = 1 ∧
      t.mu.reducedWidth = t.tau.reducedWidth ∧ 0 < t.mu.reducedWidth ∧
      t.hasNuR = w ∧ t.totalRedWidth = if w then 4 else 3) := by
  decide +kernel

/-- Concrete benchmark coupling sanity check: pure `B − L` is purely vector (`g_A = 0`,
`g_V^u = g_V^d = 1`, `g_V^e = -3`, `c_e = 9`), while `SO(10)` `U(1)_X` has chiral electron
couplings `(q_{e_L}, q_{e_R}) = (-3, -1)` (`g_V^e = -2, g_A^e = 1, c_e = 5`) and total reduced
width `120`. -/
theorem u1x_couplings_benchmark_sanity :
    let tBL := extractFermionCouplings (U1XFermionTag.univ 1 0 1).fermions
    let tSO10 := extractFermionCouplings (U1XFermionTag.univ 5 (-2) 3).fermions
    (tBL.u.gV = 1 ∧ tBL.u.gA = 0 ∧ tBL.e.gV = -3 ∧ tBL.e.gA = 0 ∧ tBL.e.reducedWidth = 9) ∧
    (tSO10.e.qL = -3 ∧ tSO10.e.qR = -1 ∧ tSO10.e.gV = -2 ∧ tSO10.e.gA = 1 ∧
      tSO10.e.reducedWidth = 5 ∧ tSO10.totalRedWidth = 120) := by
  decide +kernel

end EverythingIsALie.Translators.U1X
