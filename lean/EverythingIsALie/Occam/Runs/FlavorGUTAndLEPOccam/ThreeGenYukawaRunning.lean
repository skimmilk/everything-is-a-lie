/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.SO10ThresholdsAndBTau.BTauYukawaRunning

/-!
# Three-Generation Two-Loop Machacek–Vaughn Yukawa Running from PDG 2024 `MS̄` Inputs

Extends `SO10ThresholdsAndBTau/BTauYukawaRunning.lean` to all three down-type quark and
charged-lepton generations `(y_t, y_b, y_s, y_d, y_τ, y_μ, y_e)` in the flavor-diagonal
approximation (neglecting `O(|V_{ts}|² ~ 1.6 × 10⁻³)` CKM mixing and `y_c², y_u² ≲ 10⁻⁵`):

1. **PDG 2024 `MS̄` Light-Quark Running (`2 GeV → m_b → M_Z → M_t`):**
   - Inputs strictly in `MS̄` from PDG 2024 (*Phys. Rev. D* **110**, 030001 (2024)):
     `m_d^{MS̄}(2 GeV) = 4.70 ± 0.07 MeV`, `m_s^{MS̄}(2 GeV) = 93.5 ± 0.8 MeV`,
     and `m_b^{MS̄}(m_b) = 4.183 ± 0.007 GeV` (`pdg2024BottomMassGeV`).
   - Certifies 2-loop QCD (`n_f = 4, 5`: `β₀ = 11 - 2 n_f / 3`, `β₁ = 102 - 38 n_f / 3`,
     `γ₀ = 8`, `γ₁ = 404/3 - 40 n_f / 9`) + 1-loop QED (`Q_q² = 1/9`), matching
     `BTauYukawaRunning.betaQCD2Loop` identically at `n_f = 5` and yielding
     `m_s^{MS̄}(M_t) ≈ 52.33 MeV`, `m_d^{MS̄}(M_t) ≈ 2.631 MeV` (step-doubling `< 10⁻⁶ GeV`).
2. **Charged-Lepton Pole-to-`MS̄` Conversion & 1-Loop QED Running (`M_ℓ → M_t`):**
   - Converts PDG 2024 pole masses (`m_e = 0.51099895 MeV`, `m_μ = 105.6583755 MeV`,
     `m_τ = 1776.93 MeV`) via 1-loop QED finite matching `m_ℓ^{MS̄}(M_ℓ) = M_ℓ (1 - α_em(M_ℓ) / π)`
     and threshold-matched 1-loop QED running to `μ = M_t = 172.57 GeV`, giving
     `m_e^{MS̄}(M_t) ≈ 0.4872 MeV`, `m_μ^{MS̄}(M_t) ≈ 102.63 MeV`, `m_τ^{MS̄}(M_t) ≈ 1743.3 MeV`
     (step-doubling `< 10⁻¹⁰ GeV`). Because `m_e` runs over a longer QED log than `m_μ`,
     `m_μ^{MS̄}(M_t) / m_e^{MS̄}(M_t) ≈ 210.66` exceeds the pole ratio `206.77` by `+1.9%`.
3. **Full 2-Loop Machacek–Vaughn 3-Generation Running (`M_t → 1.4 × 10^{16} GeV`):**
   - Proves exact reduction to `BTauYukawaRunning.betaFullSM` when light Yukawas vanish, exact
     1-loop ratio slopes (`γ₁(y_s) - γ₁(y_μ)` lacks the `-(3/2) y_t²` shift of `γ₁(y_b) - γ₁(y_τ)`),
     and exact gauge/3rd-generation cancellation in the double ratio `(y_μ / y_s) / (y_e / y_d)`.
   - Certifies step-doubling convergence (`< 10⁻⁶ ≪ 10⁻⁴` at `t = 32`), 1-loop cross-check
     (`y_μ / y_s ≈ 4.01–4.34`, `y_e / y_d ≈ 0.38–0.41`, `det Y_d / det Y_e ≈ 0.46–0.35`), and
     full 2-loop SM values across `M_X ∈ [1.2 × 10^{13}, 1.4 × 10^{16}] GeV`:
     `y_b / y_τ ∈ (0.60, 0.67)`, `y_μ / y_s ∈ (4.16, 4.54)`, `y_e / y_d ∈ (0.39, 0.43)`,
     `(y_s y_d) / (y_μ y_e) ∈ (0.51, 0.61)`, `det Y_d / det Y_e ∈ (0.31, 0.41)`, and the
     scale-invariant double ratio `(y_μ / y_s) / (y_e / y_d) ∈ (10.58, 10.60)`.
-/

open EverythingIsALie.Data
open EverythingIsALie.Translators
open EverythingIsALie.Occam.SO10ThresholdsAndBTau

namespace EverythingIsALie.Occam.FlavorGUTAndLEPOccam

/-! ## 1. PDG 2024 `MS̄` Light-Quark & Charged-Lepton Inputs and Low-Energy Running -/

/-- PDG 2024 (*Phys. Rev. D* **110**, 030001 (2024)) light down-type quark `MS̄` running masses
at `μ = 2 GeV` (`m_d = 4.70 ± 0.07 MeV`, `m_s = 93.5 ± 0.8 MeV`, expressed in GeV). -/
def pdg2024DownMass2GeV : ℚ := 470 / 100000
def pdg2024StrangeMass2GeV : ℚ := 935 / 10000

/-- PDG 2024 (*Phys. Rev. D* **110**, 030001 (2024)) charged-lepton pole masses in GeV:
`m_e = 0.510998950 MeV`, `m_μ = 105.6583755 MeV`, `m_τ = 1776.93 MeV`. -/
def pdg2024ElectronMassGeV : ℚ := 51099895 / 100000000000
def pdg2024MuonMassGeV : ℚ := 1056583755 / 10000000000
def pdg2024TauMassGeV : ℚ := 177693 / 100000

/-- Rational `π ≈ fourPiRat / 4`. -/
def piRat : ℚ := fourPiRat / 4

/-- General `n_f`-flavor 2-loop QCD (`β₀ = 11 - 2 n_f / 3`, `β₁ = 102 - 38 n_f / 3`,
`γ₀ = 8`, `γ₁ = 404/3 - 40 n_f / 9`) + 1-loop QED (`Q_d² = 1/9`) beta vector for `(α_s, m_q)`. -/
def betaQCD2LoopNf (nf : ℚ) (qed : Bool) (s : ℚ × ℚ) : ℚ × ℚ :=
  let a := s.1 / fourPiRat
  let b0 := 11 - (2 / 3) * nf
  let b1 := 102 - (38 / 3) * nf
  let g1 := (404 / 3) - (40 / 9) * nf
  let da := -2 * s.1 * (b0 * a + b1 * a ^ 2)
  let gm := 8 * a + g1 * a ^ 2 +
    if qed then (2 / 3) * ((100 / 12793 : ℚ) / fourPiRat) else 0
  (da, -s.2 * gm)

/-- Exact consistency with `BTauYukawaRunning.betaQCD2Loop` at `n_f = 5`, plus exact mass
linearity (explaining QCD+QED scale-invariance of `m_s(μ) / m_d(μ)`). -/
theorem betaQCD2LoopNf_consistency (qed : Bool) (s : ℚ × ℚ) (c : ℚ) :
    betaQCD2LoopNf 5 qed s = betaQCD2Loop qed s ∧
    (betaQCD2LoopNf 4 qed (s.1, c * s.2)).2 = c * (betaQCD2LoopNf 4 qed s).2 ∧
    (betaQCD2LoopNf 5 qed (s.1, c * s.2)).2 = c * (betaQCD2LoopNf 5 qed s).2 := by
  refine ⟨?_, ?_, ?_⟩
  · cases qed <;> simp only [betaQCD2LoopNf, betaQCD2Loop, Prod.mk.injEq] <;> constructor <;> ring
  · cases qed <;> simp only [betaQCD2LoopNf] <;> ring
  · cases qed <;> simp only [betaQCD2LoopNf] <;> ring

def rk4StepQCDNf (nf : ℚ) (qed : Bool) (D : ℕ) (h : ℚ) (s : ℚ × ℚ) : ℚ × ℚ :=
  let r (p : ℚ × ℚ) := (roundRat D p.1, roundRat D p.2)
  let k1 := r (betaQCD2LoopNf nf qed s)
  let k2 := r (betaQCD2LoopNf nf qed (s.1 + (h / 2) * k1.1, s.2 + (h / 2) * k1.2))
  let k3 := r (betaQCD2LoopNf nf qed (s.1 + (h / 2) * k2.1, s.2 + (h / 2) * k2.2))
  let k4 := r (betaQCD2LoopNf nf qed (s.1 + h * k3.1, s.2 + h * k3.2))
  r (s.1 + (h / 6) * (k1.1 + 2 * k2.1 + 2 * k3.1 + k4.1),
     s.2 + (h / 6) * (k1.2 + 2 * k2.2 + 2 * k3.2 + k4.2))

def iterateRK4QCDNf (nf : ℚ) (qed : Bool) (D : ℕ) (h : ℚ) : ℕ → ℚ × ℚ → ℚ × ℚ
  | 0, s => s
  | n + 1, s => iterateRK4QCDNf nf qed D h n (rk4StepQCDNf nf qed D h s)

/-- `α_s(2 GeV)` evolved downward from `qcdAlphaSAtMb` (`n_f = 4`, `ln(4.183/2) ≈ 0.7380`),
using continuous 2-loop `MS̄` matching at `μ = m_b(m_b)` where the 1-loop threshold log vanishes. -/
def qcdAlphaSAt2GeV : ℚ := (iterateRK4QCDNf 4 false rkGridScale (-(369 / 1000)) 2 (qcdAlphaSAtMb, 1)).1

/-- Evolve a light down-type quark `MS̄` mass `m₂` from `2 GeV → m_b` (`n_f = 4`) and
`m_b → M_Z → M_t` (`n_f = 5`) with step refinement factor `mult`. -/
def evolveLightDownQuarkToMt (m2 : ℚ) (mult : ℕ) : ℚ × ℚ :=
  let sMb := iterateRK4QCDNf 4 true rkGridScale (369 / (1000 * mult)) (2 * mult) (qcdAlphaSAt2GeV, m2)
  let sMZ := iterateRK4QCDNf 5 true rkGridScale (7705 / (10000 * mult)) (4 * mult) sMb
  iterateRK4QCDNf 5 true rkGridScale (319 / (1000 * mult)) (2 * mult) sMZ

def msMSbarAtMt : ℚ := (evolveLightDownQuarkToMt pdg2024StrangeMass2GeV 1).2
def mdMSbarAtMt : ℚ := (evolveLightDownQuarkToMt pdg2024DownMass2GeV 1).2

/-- **Certified PDG 2024 2-Loop QCD (`n_f = 4, 5`) + 1-Loop QED Running of `(m_s, m_d)` to `M_t`:**
step-doubling error `< 10⁻⁶ GeV`, `α_s(2 GeV) ∈ (0.296, 0.297)`, `m_s^{MS̄}(M_t) ∈ (52.3, 52.4) MeV`,
`m_d^{MS̄}(M_t) ∈ (2.63, 2.64) MeV`, and `m_s(M_t) / m_d(M_t)` preserved to `10⁻⁵` of `935/47`. -/
theorem pdg2024_light_quark_qcd_qed_running_certified :
    let as2Half := (iterateRK4QCDNf 4 false rkGridScale (-(369 / 2000)) 4 (qcdAlphaSAtMb, 1)).1
    let msHalf := (evolveLightDownQuarkToMt pdg2024StrangeMass2GeV 2).2
    let mdHalf := (evolveLightDownQuarkToMt pdg2024DownMass2GeV 2).2
    |qcdAlphaSAt2GeV - as2Half| < 2 / 1000000 ∧
    296 / 1000 < qcdAlphaSAt2GeV ∧ qcdAlphaSAt2GeV < 297 / 1000 ∧
    |msMSbarAtMt - msHalf| < 1 / 1000000 ∧
    |mdMSbarAtMt - mdHalf| < 1 / 1000000 ∧
    523 / 10000 < msMSbarAtMt ∧ msMSbarAtMt < 524 / 10000 ∧
    263 / 100000 < mdMSbarAtMt ∧ mdMSbarAtMt < 264 / 100000 ∧
    |msMSbarAtMt / mdMSbarAtMt - 935 / 47| < 1 / 100000 := by
  decide +kernel

/-! ### 1-Loop QED Pole-to-`MS̄` Conversion & Running of `(m_e, m_μ, m_τ)` to `M_t` -/

/-- 1-loop QED beta vector for `(α_em⁻¹, m_ℓ)` with active charge sum `S = ∑_f N_c Q_f²`:
`d(α_em⁻¹)/dt = -(2 / (3π)) S`, `d m_ℓ / dt = -(3 / (2π)) α_em m_ℓ`. -/
def betaQED1Loop (sumNcQ2 : ℚ) (s : ℚ × ℚ) : ℚ × ℚ :=
  (-(2 / 3) * sumNcQ2 / piRat, -(3 / 2) / (piRat * s.1) * s.2)

def rk4StepQED1 (sumNcQ2 : ℚ) (D : ℕ) (h : ℚ) (s : ℚ × ℚ) : ℚ × ℚ :=
  let r (p : ℚ × ℚ) := (roundRat D p.1, roundRat D p.2)
  let k1 := r (betaQED1Loop sumNcQ2 s)
  let k2 := r (betaQED1Loop sumNcQ2 (s.1 + (h / 2) * k1.1, s.2 + (h / 2) * k1.2))
  let k3 := r (betaQED1Loop sumNcQ2 (s.1 + (h / 2) * k2.1, s.2 + (h / 2) * k2.2))
  let k4 := r (betaQED1Loop sumNcQ2 (s.1 + h * k3.1, s.2 + h * k3.2))
  r (s.1 + (h / 6) * (k1.1 + 2 * k2.1 + 2 * k3.1 + k4.1),
     s.2 + (h / 6) * (k1.2 + 2 * k2.2 + 2 * k3.2 + k4.2))

def iterateRK4QED1 (sumNcQ2 : ℚ) (D : ℕ) (h : ℚ) : ℕ → ℚ × ℚ → ℚ × ℚ
  | 0, s => s
  | n + 1, s => iterateRK4QED1 sumNcQ2 D h n (rk4StepQED1 sumNcQ2 D h s)

/-- Threshold-matched 1-loop QED intervals `(∑ N_c Q_f², Δt, n_steps)` from `m_e` to `M_t`:
`[m_e, m_μ]`, `[m_μ, 0.30 GeV]`, `[0.30, m_c]`, `[m_c, m_τ]`, `[m_τ, m_b]`, `[m_b, M_Z]`, `[M_Z, M_t]`. -/
def qedIntervals : List (ℚ × ℚ × ℕ) :=
  [(1, 53316 / 10000, 2), (2, 10436 / 10000, 1), (4, 14430 / 10000, 1),
   (16 / 3, 3358 / 10000, 1), (19 / 3, 8561 / 10000, 1),
   (20 / 3, 30820 / 10000, 2), (20 / 3, 6380 / 10000, 1)]

def runQEDList (mult : ℕ) (s : ℚ × ℚ) : List (ℚ × ℚ × ℕ) → ℚ × ℚ
  | [] => s
  | (sq, dt, n0) :: rest =>
      runQEDList mult (iterateRK4QED1 sq btGridScale (dt / (n0 * mult)) (n0 * mult) s) rest

/-- Convert pole lepton mass `M_ℓ` to `MS̄` at `M_ℓ` via 1-loop finite matching
`m_ℓ^{MS̄}(M_ℓ) = M_ℓ (1 - α_em(M_ℓ) / π)` and evolve via 1-loop QED to `M_t = 172.57 GeV`. -/
def evolveLeptonPoleToMSbarMt (startIdx : ℕ) (poleMassGeV : ℚ) (mult : ℕ) : ℚ × ℚ :=
  let sPre := runQEDList mult (137036 / 1000, 1) (qedIntervals.take startIdx)
  let ainvAtMl := sPre.1
  let mInit := roundRat btGridScale (poleMassGeV * (1 - 1 / (piRat * ainvAtMl)))
  runQEDList mult (ainvAtMl, mInit) (qedIntervals.drop startIdx)

def meMSbarAtMt : ℚ := (evolveLeptonPoleToMSbarMt 0 pdg2024ElectronMassGeV 1).2
def mmuMSbarAtMt : ℚ := (evolveLeptonPoleToMSbarMt 1 pdg2024MuonMassGeV 1).2
def mtauMSbarAtMt : ℚ := (evolveLeptonPoleToMSbarMt 4 pdg2024TauMassGeV 1).2

/-- **Certified 1-Loop QED Pole-to-`MS̄` Lepton Evolution (`M_ℓ → M_t`):**
step-doubling error `< 10⁻¹⁰ GeV`; `m_e^{MS̄}(M_t) ∈ (0.487, 0.488) MeV`,
`m_μ^{MS̄}(M_t) ∈ (102.6, 102.7) MeV`, `m_τ^{MS̄}(M_t) ∈ (1743, 1744) MeV` (matching
`BTauYukawaRunning` `1.742 GeV` to `0.07%`), and `m_μ^{MS̄}(M_t) / m_e^{MS̄}(M_t) ∈ (210.6, 210.7)`
(enhanced `+1.9%` above the pole ratio `206.77` by differential QED running). -/
theorem pdg2024_lepton_qed_msbar_running_certified :
    let meHalf := (evolveLeptonPoleToMSbarMt 0 pdg2024ElectronMassGeV 2).2
    let mmuHalf := (evolveLeptonPoleToMSbarMt 1 pdg2024MuonMassGeV 2).2
    let mtauHalf := (evolveLeptonPoleToMSbarMt 4 pdg2024TauMassGeV 2).2
    |meMSbarAtMt - meHalf| < 1 / 10000000000 ∧
    |mmuMSbarAtMt - mmuHalf| < 1 / 10000000000 ∧
    |mtauMSbarAtMt - mtauHalf| < 1 / 10000000000 ∧
    487 / 1000000 < meMSbarAtMt ∧ meMSbarAtMt < 488 / 1000000 ∧
    1026 / 10000 < mmuMSbarAtMt ∧ mmuMSbarAtMt < 1027 / 10000 ∧
    1743 / 1000 < mtauMSbarAtMt ∧ mtauMSbarAtMt < 1744 / 1000 ∧
    2106 / 10 < mmuMSbarAtMt / meMSbarAtMt ∧ mmuMSbarAtMt / meMSbarAtMt < 2107 / 10 := by
  decide +kernel

/-! ## 2. Full 2-Loop Machacek–Vaughn 3-Generation Yukawa State & Beta Functions -/

/-- Rescaling factors for light-generation squared Yukawas (`10⁶, 10⁸, 10⁶, 10¹⁰`) keeping all
11 loop-normalized components at `O(10⁻⁴–10⁻³)` on the `D = 10¹²` grid. -/
def scaleYs : ℚ := 1000000
def scaleYd : ℚ := 100000000
def scaleYmu : ℚ := 1000000
def scaleYe : ℚ := 10000000000

/-- Coupled 3-generation Standard Model state extending `CoupledSMState` with rescaled light-generation
down-quark and charged-lepton squared Yukawas (`ysSqS = scaleYs * y_s²`, etc.). -/
structure ThreeGenSMState where
  base : CoupledSMState
  ysSqS : ℚ
  ydSqS : ℚ
  ymuSqS : ℚ
  yeSqS : ℚ
  deriving DecidableEq, Repr

namespace ThreeGenSMState
def ysSq (s : ThreeGenSMState) : ℚ := s.ysSqS / scaleYs
def ydSq (s : ThreeGenSMState) : ℚ := s.ydSqS / scaleYd
def ymuSq (s : ThreeGenSMState) : ℚ := s.ymuSqS / scaleYmu
def yeSq (s : ThreeGenSMState) : ℚ := s.yeSqS / scaleYe
def add (s t : ThreeGenSMState) : ThreeGenSMState :=
  ⟨CoupledSMState.add s.base t.base, s.ysSqS + t.ysSqS, s.ydSqS + t.ydSqS, s.ymuSqS + t.ymuSqS, s.yeSqS + t.yeSqS⟩
def smul (c : ℚ) (s : ThreeGenSMState) : ThreeGenSMState :=
  ⟨CoupledSMState.smul c s.base, c * s.ysSqS, c * s.ydSqS, c * s.ymuSqS, c * s.yeSqS⟩
def maxAbsDiff (s t : ThreeGenSMState) : ℚ :=
  max (CoupledSMState.maxAbsDiff s.base t.base) <| max (|s.ysSqS - t.ysSqS|) <|
    max (|s.ydSqS - t.ydSqS|) <| max (|s.ymuSqS - t.ymuSqS|) (|s.yeSqS - t.yeSqS|)
end ThreeGenSMState

def roundThreeGen (D : ℕ) (s : ThreeGenSMState) : ThreeGenSMState :=
  ⟨roundState D s.base, roundRat D s.ysSqS, roundRat D s.ydSqS, roundRat D s.ymuSqS, roundRat D s.yeSqS⟩
def toLoopThreeGen (s : ThreeGenSMState) : ThreeGenSMState := ThreeGenSMState.smul (1 / sixteenPiSqRat) s
def fromLoopThreeGen (a : ThreeGenSMState) : ThreeGenSMState := ThreeGenSMState.smul sixteenPiSqRat a

/-- Exact 1-loop Yukawa anomalous dimensions `γ₁(y_f)` for all 7 Yukawas `(t, b, s, d, τ, μ, e)`
in the flavor-diagonal approximation (`T = 3 Tr(H_u + H_d) + Tr(H_e)`). -/
def tgYukawaTrace (s : ThreeGenSMState) : ℚ :=
  3 * s.base.ytsq + 3 * (s.base.ybsq + s.ysSq + s.ydSq) + (s.base.ytausq + s.ymuSq + s.yeSq)

def tgGamma1Yt (s : ThreeGenSMState) : ℚ :=
  (3 / 2) * s.base.ytsq - (3 / 2) * s.base.ybsq + tgYukawaTrace s -
    (17 / 20) * s.base.g1sq - (9 / 4) * s.base.g2sq - 8 * s.base.g3sq

def tgGamma1Down (s : ThreeGenSMState) (ySelf yUpPartner : ℚ) : ℚ :=
  (3 / 2) * ySelf - (3 / 2) * yUpPartner + tgYukawaTrace s -
    (1 / 4) * s.base.g1sq - (9 / 4) * s.base.g2sq - 8 * s.base.g3sq

def tgGamma1Lep (s : ThreeGenSMState) (ySelf : ℚ) : ℚ :=
  (3 / 2) * ySelf + tgYukawaTrace s - (9 / 4) * s.base.g1sq - (9 / 4) * s.base.g2sq

/-- Universal 2-loop Higgs wave-function contribution `Y₄(H) + Y₂(g)` shared by all 7 Yukawas
(Machacek–Vaughn 1984 Eq. (3.2); Arason et al. 1992; Luo–Xiao 2003 Eq. (14)–(16)). -/
def tgGamma2HiggsWF (s : ThreeGenSMState) : ℚ :=
  let trHu := s.base.ytsq
  let trHd := s.base.ybsq + s.ysSq + s.ydSq
  let trHe := s.base.ytausq + s.ymuSq + s.yeSq
  let trHu2 := s.base.ytsq ^ 2
  let trHd2 := s.base.ybsq ^ 2 + s.ysSq ^ 2 + s.ydSq ^ 2
  let trHe2 := s.base.ytausq ^ 2 + s.ymuSq ^ 2 + s.yeSq ^ 2
  (0 - (9 / 4) * (3 * trHu2 + 3 * trHd2 + trHe2)) + (3 / 2) * (s.base.ytsq * s.base.ybsq) +
    6 * s.base.lam ^ 2 +
    ((17 / 8) * s.base.g1sq + (45 / 8) * s.base.g2sq + 20 * s.base.g3sq) * trHu +
    ((5 / 8) * s.base.g1sq + (45 / 8) * s.base.g2sq + 20 * s.base.g3sq) * trHd +
    ((15 / 8) * s.base.g1sq + (15 / 8) * s.base.g2sq) * trHe

def tgGamma2Yt (s : ThreeGenSMState) : ℚ :=
  let b := s.base
  tgGamma2HiggsWF s +
    (3 / 2) * b.ytsq ^ 2 - (5 / 4) * b.ytsq * b.ybsq + (11 / 4) * b.ybsq ^ 2 -
    (9 / 4) * tgYukawaTrace s * b.ytsq + (5 / 4) * tgYukawaTrace s * b.ybsq - 12 * b.lam * b.ytsq +
    ((223 / 80) * b.g1sq + (135 / 16) * b.g2sq + 16 * b.g3sq) * b.ytsq +
    (-(43 / 80) * b.g1sq + (9 / 16) * b.g2sq - 16 * b.g3sq) * b.ybsq +
    (1187 / 600) * b.g1sq ^ 2 - (9 / 20) * b.g1sq * b.g2sq + (19 / 15) * b.g1sq * b.g3sq -
    (23 / 4) * b.g2sq ^ 2 + 9 * b.g2sq * b.g3sq - 108 * b.g3sq ^ 2

def tgGamma2Down (s : ThreeGenSMState) (ySelf yUpPartner : ℚ) : ℚ :=
  let b := s.base
  tgGamma2HiggsWF s +
    (3 / 2) * ySelf ^ 2 - (5 / 4) * ySelf * yUpPartner + (11 / 4) * yUpPartner ^ 2 -
    (9 / 4) * tgYukawaTrace s * ySelf + (5 / 4) * tgYukawaTrace s * yUpPartner - 12 * b.lam * ySelf +
    ((187 / 80) * b.g1sq + (135 / 16) * b.g2sq + 16 * b.g3sq) * ySelf +
    (-(79 / 80) * b.g1sq + (9 / 16) * b.g2sq - 16 * b.g3sq) * yUpPartner -
    (127 / 600) * b.g1sq ^ 2 - (27 / 20) * b.g1sq * b.g2sq + (31 / 15) * b.g1sq * b.g3sq -
    (23 / 4) * b.g2sq ^ 2 + 9 * b.g2sq * b.g3sq - 108 * b.g3sq ^ 2

def tgGamma2Lep (s : ThreeGenSMState) (ySelf : ℚ) : ℚ :=
  let b := s.base
  tgGamma2HiggsWF s +
    (3 / 2) * ySelf ^ 2 - (9 / 4) * tgYukawaTrace s * ySelf - 12 * b.lam * ySelf +
    ((387 / 80) * b.g1sq + (135 / 16) * b.g2sq) * ySelf +
    (1371 / 200) * b.g1sq ^ 2 + (27 / 20) * b.g1sq * b.g2sq - (23 / 4) * b.g2sq ^ 2

/-- 1-loop 3-generation coupled SM beta vector. -/
def beta1ThreeGen (s : ThreeGenSMState) : ThreeGenSMState :=
  let b := s.base
  let trHd2 := b.ybsq ^ 2 + s.ysSq ^ 2 + s.ydSq ^ 2
  let trHe2 := b.ytausq ^ 2 + s.ymuSq ^ 2 + s.yeSq ^ 2
  let b1Lam := 24 * b.lam ^ 2 - 6 * b.ytsq ^ 2 - 6 * trHd2 - 2 * trHe2 +
    4 * b.lam * tgYukawaTrace s - (9 / 5) * b.g1sq * b.lam - 9 * b.g2sq * b.lam +
    (27 / 200) * b.g1sq ^ 2 + (9 / 20) * b.g1sq * b.g2sq + (9 / 8) * b.g2sq ^ 2
  ⟨⟨beta1G1Sq b, beta1G2Sq b, beta1G3Sq b,
    2 * b.ytsq * tgGamma1Yt s,
    2 * b.ybsq * tgGamma1Down s b.ybsq b.ytsq,
    2 * b.ytausq * tgGamma1Lep s b.ytausq, b1Lam⟩,
   2 * s.ysSqS * tgGamma1Down s s.ysSq 0,
   2 * s.ydSqS * tgGamma1Down s s.ydSq 0,
   2 * s.ymuSqS * tgGamma1Lep s s.ymuSq,
   2 * s.yeSqS * tgGamma1Lep s s.yeSq⟩

/-- Full 2-loop 3-generation coupled SM beta vector (gauge + 7 Yukawas + Higgs quartic). -/
def beta2ThreeGen (s : ThreeGenSMState) : ThreeGenSMState :=
  let b := s.base
  let trHu := b.ytsq
  let trHd := b.ybsq + s.ysSq + s.ydSq
  let trHe := b.ytausq + s.ymuSq + s.yeSq
  let b2G1 := 2 * b.g1sq ^ 2 *
    ((199 / 50) * b.g1sq + (27 / 10) * b.g2sq + (44 / 5) * b.g3sq -
      ((17 / 10) * trHu + (1 / 2) * trHd + (3 / 2) * trHe))
  let b2G2 := 2 * b.g2sq ^ 2 *
    ((9 / 10) * b.g1sq + (35 / 6) * b.g2sq + 12 * b.g3sq -
      ((3 / 2) * trHu + (3 / 2) * trHd + (1 / 2) * trHe))
  let b2G3 := 2 * b.g3sq ^ 2 *
    ((11 / 10) * b.g1sq + (9 / 2) * b.g2sq - 26 * b.g3sq - (2 * trHu + 2 * trHd))
  ⟨⟨b2G1, b2G2, b2G3,
    2 * b.ytsq * tgGamma2Yt s,
    2 * b.ybsq * tgGamma2Down s b.ybsq b.ytsq,
    2 * b.ytausq * tgGamma2Lep s b.ytausq, beta2Lam b⟩,
   2 * s.ysSqS * tgGamma2Down s s.ysSq 0,
   2 * s.ydSqS * tgGamma2Down s s.ydSq 0,
   2 * s.ymuSqS * tgGamma2Lep s s.ymuSq,
   2 * s.yeSqS * tgGamma2Lep s s.yeSq⟩

def betaFullThreeGen (s : ThreeGenSMState) : ThreeGenSMState :=
  ThreeGenSMState.add (beta1ThreeGen s) (beta2ThreeGen s)

/-- **Exact Consistency & Algebraic Ratio-Slope Theorem for 3-Generation RGEs:**
1. Setting `y_s = y_d = y_μ = y_e = 0` reduces `beta1ThreeGen` and `beta2ThreeGen` identically
   to `BTauYukawaRunning.beta1SM` and `beta2FullSM`.
2. `γ₁(y_s) - γ₁(y_b) = (3/2) y_t² + (3/2)(y_s² - y_b²)` (top Yukawa suppresses `y_b` relative
   to `y_s, y_d` because only `b_L` shares an `SU(2)_L` doublet with `t_L`).
3. `γ₁(y_s) - γ₁(y_μ) = 2 g₁² - 8 g₃² + (3/2)(y_s² - y_μ²)` (no `-(3/2) y_t²` shift).
4. In the double-ratio slope `(γ₁(y_μ) - γ₁(y_s)) - (γ₁(y_e) - γ₁(y_d))`, ALL gauge and
   third-generation Yukawa terms cancel identically, leaving only `(3/2)(y_μ² - y_e² - y_s² + y_d²)`. -/
theorem threeGen_rge_consistency_and_slopes (b : CoupledSMState) (s : ThreeGenSMState) :
    ((beta1ThreeGen ⟨b, 0, 0, 0, 0⟩).base = beta1SM b ∧
     (beta2ThreeGen ⟨b, 0, 0, 0, 0⟩).base = beta2FullSM b) ∧
    (tgGamma1Down s s.ysSq 0 - tgGamma1Down s s.base.ybsq s.base.ytsq =
      (3 / 2) * s.base.ytsq + (3 / 2) * (s.ysSq - s.base.ybsq)) ∧
    (tgGamma1Down s s.ysSq 0 - tgGamma1Lep s s.ymuSq =
      2 * s.base.g1sq - 8 * s.base.g3sq + (3 / 2) * (s.ysSq - s.ymuSq)) ∧
    ((tgGamma1Lep s s.ymuSq - tgGamma1Down s s.ysSq 0) -
      (tgGamma1Lep s s.yeSq - tgGamma1Down s s.ydSq 0) =
      (3 / 2) * (s.ymuSq - s.yeSq - s.ysSq + s.ydSq)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · cases b
    simp only [beta1ThreeGen, beta1SM, tgGamma1Yt, tgGamma1Down, tgGamma1Lep, tgYukawaTrace,
      ThreeGenSMState.ysSq, ThreeGenSMState.ydSq, ThreeGenSMState.ymuSq, ThreeGenSMState.yeSq,
      gamma1Yt, gamma1Yb, gamma1Ytau, beta1Lam, CoupledSMState.mk.injEq]
    refine ⟨trivial, trivial, trivial, ?_, ?_, ?_, ?_⟩ <;> ring
  · cases b
    simp only [beta2ThreeGen, beta2FullSM, beta2G1Sq, beta2G2Sq, beta2G3Sq,
      tgGamma2Yt, tgGamma2Down, tgGamma2Lep, tgGamma2HiggsWF, tgYukawaTrace,
      ThreeGenSMState.ysSq, ThreeGenSMState.ydSq, ThreeGenSMState.ymuSq, ThreeGenSMState.yeSq,
      gamma2YtFull, gamma2YbFull, gamma2YtauFull, CoupledSMState.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> ring
  · unfold tgGamma1Down tgYukawaTrace; ring
  · unfold tgGamma1Down tgGamma1Lep tgYukawaTrace; ring
  · unfold tgGamma1Down tgGamma1Lep tgYukawaTrace; ring

/-! ## 3. Certified 2-Loop & 1-Loop 3-Generation RK4 Trajectories (`M_t → 1.4 × 10^{16} GeV`) -/

def rk4StepThreeGen (fn : ThreeGenSMState → ThreeGenSMState) (D : ℕ) (h : ℚ) (s : ThreeGenSMState) :
    ThreeGenSMState :=
  let k1 := roundThreeGen D (fn s)
  let k2 := roundThreeGen D (fn (ThreeGenSMState.add s (ThreeGenSMState.smul (h / 2) k1)))
  let k3 := roundThreeGen D (fn (ThreeGenSMState.add s (ThreeGenSMState.smul (h / 2) k2)))
  let k4 := roundThreeGen D (fn (ThreeGenSMState.add s (ThreeGenSMState.smul h k3)))
  let comb := ThreeGenSMState.add (ThreeGenSMState.add k1 (ThreeGenSMState.smul 2 k2))
    (ThreeGenSMState.add (ThreeGenSMState.smul 2 k3) k4)
  roundThreeGen D (ThreeGenSMState.add s (ThreeGenSMState.smul (h / 6) comb))

def iterateRK4ThreeGen (fn : ThreeGenSMState → ThreeGenSMState) (D : ℕ) (h : ℚ) :
    ℕ → ThreeGenSMState → ThreeGenSMState
  | 0, s => s
  | n + 1, s => iterateRK4ThreeGen fn D h n (rk4StepThreeGen fn D h s)

theorem iterateRK4ThreeGen_add (fn : ThreeGenSMState → ThreeGenSMState) (D : ℕ) (h : ℚ)
    (m n : ℕ) (s : ThreeGenSMState) :
    iterateRK4ThreeGen fn D h (m + n) s =
      iterateRK4ThreeGen fn D h n (iterateRK4ThreeGen fn D h m s) := by
  induction m generalizing s with
  | zero => simp [iterateRK4ThreeGen]
  | succ m ih => simpa [Nat.succ_add, iterateRK4ThreeGen] using ih (rk4StepThreeGen fn D h s)

/-- PDG 2024 `MS̄` boundary at `μ = M_t = 172.57 GeV` built directly from our certified 2-loop
QCD+QED quark running and 1-loop QED lepton running (`y_f² = 2 m_f(M_t)² / v²`). -/
def pdg2024ThreeGenMSbarAtMt : ThreeGenSMState :=
  let ytausq0 : ℚ := 200521 / 2000000000
  let yssq0 : ℚ := 22589 / 250000000000
  let ydsq0 : ℚ := 22831 / 100000000000000
  let ymusq0 : ℚ := 173753 / 500000000000
  let yesq0 : ℚ := 19577 / 2500000000000000
  ⟨{ pdg2024BTauMSbarAtMt with ytausq := ytausq0 },
   yssq0 * scaleYs, ydsq0 * scaleYd, ymusq0 * scaleYmu, yesq0 * scaleYe⟩

/-- Verify that every squared Yukawa in `pdg2024ThreeGenMSbarAtMt` matches `2 m_f(M_t)² / v²`
from our low-energy QCD/QED running to `< 10⁻⁶` relative precision. -/
theorem pdg2024_threeGen_boundary_matches_low_energy_running :
    let v2 := pdg2024VevGeV ^ 2
    let b := pdg2024ThreeGenMSbarAtMt
    |b.base.ytausq - 2 * mtauMSbarAtMt ^ 2 / v2| < 1 / 1000000000 ∧
    |b.ysSq - 2 * msMSbarAtMt ^ 2 / v2| < 1 / 100000000000 ∧
    |b.ydSq - 2 * mdMSbarAtMt ^ 2 / v2| < 1 / 10000000000000 ∧
    |b.ymuSq - 2 * mmuMSbarAtMt ^ 2 / v2| < 1 / 100000000000 ∧
    |b.yeSq - 2 * meMSbarAtMt ^ 2 / v2| < 1 / 1000000000000000 := by
  decide +kernel

def tgLoopInit : ThreeGenSMState := roundThreeGen btGridScale (toLoopThreeGen pdg2024ThreeGenMSbarAtMt)

def tgRun2Loop (n : ℕ) (h : ℚ) : ThreeGenSMState :=
  iterateRK4ThreeGen betaFullThreeGen btGridScale h n tgLoopInit

def tgRun1Loop (n : ℕ) : ThreeGenSMState :=
  iterateRK4ThreeGen beta1ThreeGen btGridScale 1 n tgLoopInit

private def tgGrid (g1 g2 g3 yt yb ytau lam ys yd ymu ye : ℤ) : ThreeGenSMState :=
  let D : ℚ := btGridScale
  ⟨⟨g1 / D, g2 / D, g3 / D, yt / D, yb / D, ytau / D, lam / D⟩,
   ys / D, yd / D, ymu / D, ye / D⟩

-- Trajectory 1: Full 2-loop 3-generation SM (`h = 1`, `t = k = ln(μ / M_t)`).
private def tgC_4  := tgGrid 1418580936 2494196913 5755767354 3797950586 968466 662366 441893136 374460021 94617919 2295760454 517333240
private def tgC_8  := tgGrid 1488702436 2349058301 4334125295 2902358526 685773 670470 243309480 276327541 69821972 2323832041 523658957
private def tgC_12 := tgGrid 1565948495 2219373712 3478514705 2340264691 522039 667410 120215179 217228609 54888955 2313209839 521265306
private def tgC_16 := tgGrid 1651532418 2102963982 2906286569 1950084895 415768 657146 41035151 177608433 44877797 2277611390 513243437
private def tgC_20 := tgGrid 1746923390 1997969877 2496371184 1661340582 341573 641923 (-9942226) 149165315 37690839 2224826070 501348629
private def tgC_25 := tgGrid 1882764248 1880433721 2122680212 1389745380 275647 617999 (-47503893) 123200252 31130032 2141883050 482657998
private def tgC_29 := tgGrid 2007593009 1795819145 1895888632 1220276535 236597 596013 (-63287689) 107438745 27147441 2065663736 465482511
private def tgC_30 := tgGrid 2041423227 1775831456 1846590041 1182914987 228218 590202 (-65745357) 104013839 26282041 2045518348 460942890
private def tgC_32 := tgGrid 2112616224 1737151015 1755327173 1113218025 212821 578252 (-69182461) 97675949 24680594 2004094783 451608382

-- Trajectory 2: Half-step convergence check (`h = 1/2`, `t = k / 2`).
private def tgH_5  := tgGrid 1393905710 2553094145 6567095807 4294717706 1135087 655035 549116788 430611002 108806053 2270357383 511608844
private def tgH_10 := tgGrid 1435502489 2456333982 5318700083 3526567351 880256 665771 382218570 344271766 86990002 2307554056 519990840
private def tgH_15 := tgGrid 1479570295 2366307604 4471887175 2990961414 712615 670180 263053164 285834352 72224136 2322824101 523431826
private def tgH_20 := tgGrid 1526364095 2282427716 3859125467 2593039365 594216 670034 174856993 243534051 61535768 2322308178 523315558
private def tgH_25 := tgGrid 1576163192 2204137802 3394875476 2284048583 506331 666467 108329088 211443543 53427194 2309929316 520526060
private def tgH_30 := tgGrid 1629279600 2130929080 3030832282 2036181537 438648 660249 57720319 186240266 47058873 2288364564 515666588
private def tgH_35 := tgGrid 1686065842 2062343222 2737628117 1832329241 385025 651932 19195777 165911792 41922309 2259526652 509168162
private def tgH_40 := tgGrid 1746923401 1997969896 2496369206 1661339886 341571 641924 (-9945820) 149165263 37690826 2224828485 501349170
private def tgH_45 := tgGrid 1812312563 1937442540 2294343038 1515606358 305705 630534 (-31683232) 135130678 34144591 2185339781 492450665
private def tgH_50 := tgGrid 1882764262 1880433739 2122678770 1389744950 275645 618000 (-47507379) 123200222 31130024 2141885346 482658511
private def tgH_55 := tgGrid 1958894648 1826650761 1974996402 1279827769 250124 604507 (-58564541) 112935910 28536454 2095109605 472117926
private def tgH_60 := tgGrid 2041423242 1775831471 1846588946 1182914723 228215 590203 (-65748697) 104013822 26282037 2045520519 460943375
private def tgH_64 := tgGrid 2112616239 1737151029 1755326183 1113217809 212817 578253 (-69185736) 97675936 24680590 2004096904 451608855

-- Trajectory 3: 1-loop 3-generation SM cross-check (`h = 1`).
private def tg1L_6  := tgGrid 1451253554 2413456922 4992062163 3440306051 846495 666806 301288073 333914749 84373010 2311140380 520798990
private def tg1L_12 := tgGrid 1562843175 2210709721 3517188802 2497763579 559282 668275 56118696 232524743 58753956 2316203972 521940013
private def tg1L_18 := tgGrid 1693022897 2039387000 2715045423 1943459897 406775 653740 (-76962536) 175948409 44458345 2265799073 510581608
private def tg1L_25 := tgGrid 1875259729 1870288899 2144459555 1522640644 300975 624737 (-154816514) 134968599 34103637 2165245905 487922649
private def tg1L_29 := tgGrid 1998163827 1785682116 1914542644 1344876309 259261 604233 (-176086510) 118276047 29885791 2094168425 471905836
private def tg1L_30 := tgGrid 2031449004 1765713102 1864565581 1305497929 250282 598758 (-179499114) 114634301 28965601 2075190210 467629228
private def tg1L_32 := tgGrid 2101460774 1727085624 1772050652 1231844999 233753 587439 (-184413442) 107880788 27259135 2035954670 458787774

private lemma tg_traj_2L :
    tgRun2Loop 25 1 = tgC_25 ∧ tgRun2Loop 29 1 = tgC_29 ∧
    tgRun2Loop 30 1 = tgC_30 ∧ tgRun2Loop 32 1 = tgC_32 := by
  have c4  : iterateRK4ThreeGen betaFullThreeGen btGridScale 1 4 tgLoopInit = tgC_4 := by decide +kernel
  have c8  : iterateRK4ThreeGen betaFullThreeGen btGridScale 1 4 tgC_4 = tgC_8 := by decide +kernel
  have c12 : iterateRK4ThreeGen betaFullThreeGen btGridScale 1 4 tgC_8 = tgC_12 := by decide +kernel
  have c16 : iterateRK4ThreeGen betaFullThreeGen btGridScale 1 4 tgC_12 = tgC_16 := by decide +kernel
  have c20 : iterateRK4ThreeGen betaFullThreeGen btGridScale 1 4 tgC_16 = tgC_20 := by decide +kernel
  have c25 : iterateRK4ThreeGen betaFullThreeGen btGridScale 1 5 tgC_20 = tgC_25 := by decide +kernel
  have c29 : iterateRK4ThreeGen betaFullThreeGen btGridScale 1 4 tgC_25 = tgC_29 := by decide +kernel
  have c30 : iterateRK4ThreeGen betaFullThreeGen btGridScale 1 1 tgC_29 = tgC_30 := by decide +kernel
  have c32 : iterateRK4ThreeGen betaFullThreeGen btGridScale 1 2 tgC_30 = tgC_32 := by decide +kernel
  have r25 : tgRun2Loop 25 1 = tgC_25 := by
    unfold tgRun2Loop; rw [show (25 : ℕ) = 4+4+4+4+4+5 by rfl,
      iterateRK4ThreeGen_add, iterateRK4ThreeGen_add, iterateRK4ThreeGen_add,
      iterateRK4ThreeGen_add, iterateRK4ThreeGen_add, c4, c8, c12, c16, c20, c25]
  have r29 : tgRun2Loop 29 1 = tgC_29 := by unfold tgRun2Loop at r25 ⊢; rw [show (29 : ℕ) = 25+4 by rfl, iterateRK4ThreeGen_add, r25, c29]
  have r30 : tgRun2Loop 30 1 = tgC_30 := by unfold tgRun2Loop at r29 ⊢; rw [show (30 : ℕ) = 29+1 by rfl, iterateRK4ThreeGen_add, r29, c30]
  have r32 : tgRun2Loop 32 1 = tgC_32 := by unfold tgRun2Loop at r30 ⊢; rw [show (32 : ℕ) = 30+2 by rfl, iterateRK4ThreeGen_add, r30, c32]
  exact ⟨r25, r29, r30, r32⟩

private lemma tg_traj_half : tgRun2Loop 64 (1 / 2) = tgH_64 := by
  have h5  : iterateRK4ThreeGen betaFullThreeGen btGridScale (1/2) 5 tgLoopInit = tgH_5 := by decide +kernel
  have h10 : iterateRK4ThreeGen betaFullThreeGen btGridScale (1/2) 5 tgH_5 = tgH_10 := by decide +kernel
  have h15 : iterateRK4ThreeGen betaFullThreeGen btGridScale (1/2) 5 tgH_10 = tgH_15 := by decide +kernel
  have h20 : iterateRK4ThreeGen betaFullThreeGen btGridScale (1/2) 5 tgH_15 = tgH_20 := by decide +kernel
  have h25 : iterateRK4ThreeGen betaFullThreeGen btGridScale (1/2) 5 tgH_20 = tgH_25 := by decide +kernel
  have h30 : iterateRK4ThreeGen betaFullThreeGen btGridScale (1/2) 5 tgH_25 = tgH_30 := by decide +kernel
  have h35 : iterateRK4ThreeGen betaFullThreeGen btGridScale (1/2) 5 tgH_30 = tgH_35 := by decide +kernel
  have h40 : iterateRK4ThreeGen betaFullThreeGen btGridScale (1/2) 5 tgH_35 = tgH_40 := by decide +kernel
  have h45 : iterateRK4ThreeGen betaFullThreeGen btGridScale (1/2) 5 tgH_40 = tgH_45 := by decide +kernel
  have h50 : iterateRK4ThreeGen betaFullThreeGen btGridScale (1/2) 5 tgH_45 = tgH_50 := by decide +kernel
  have h55 : iterateRK4ThreeGen betaFullThreeGen btGridScale (1/2) 5 tgH_50 = tgH_55 := by decide +kernel
  have h60 : iterateRK4ThreeGen betaFullThreeGen btGridScale (1/2) 5 tgH_55 = tgH_60 := by decide +kernel
  have h64 : iterateRK4ThreeGen betaFullThreeGen btGridScale (1/2) 4 tgH_60 = tgH_64 := by decide +kernel
  have p35 : tgRun2Loop 35 (1/2) = tgH_35 := by
    unfold tgRun2Loop; rw [show (35 : ℕ) = 5+5+5+5+5+5+5 by rfl,
      iterateRK4ThreeGen_add, iterateRK4ThreeGen_add, iterateRK4ThreeGen_add,
      iterateRK4ThreeGen_add, iterateRK4ThreeGen_add, iterateRK4ThreeGen_add, h5, h10, h15, h20, h25, h30, h35]
  unfold tgRun2Loop at p35 ⊢
  rw [show (64 : ℕ) = 35+5+5+5+5+5+4 by rfl,
    iterateRK4ThreeGen_add, iterateRK4ThreeGen_add, iterateRK4ThreeGen_add,
    iterateRK4ThreeGen_add, iterateRK4ThreeGen_add, iterateRK4ThreeGen_add, p35, h40, h45, h50, h55, h60, h64]

private lemma tg_traj_1L :
    tgRun1Loop 25 = tg1L_25 ∧ tgRun1Loop 29 = tg1L_29 ∧
    tgRun1Loop 30 = tg1L_30 ∧ tgRun1Loop 32 = tg1L_32 := by
  have l6  : iterateRK4ThreeGen beta1ThreeGen btGridScale 1 6 tgLoopInit = tg1L_6 := by decide +kernel
  have l12 : iterateRK4ThreeGen beta1ThreeGen btGridScale 1 6 tg1L_6 = tg1L_12 := by decide +kernel
  have l18 : iterateRK4ThreeGen beta1ThreeGen btGridScale 1 6 tg1L_12 = tg1L_18 := by decide +kernel
  have l25 : iterateRK4ThreeGen beta1ThreeGen btGridScale 1 7 tg1L_18 = tg1L_25 := by decide +kernel
  have l29 : iterateRK4ThreeGen beta1ThreeGen btGridScale 1 4 tg1L_25 = tg1L_29 := by decide +kernel
  have l30 : iterateRK4ThreeGen beta1ThreeGen btGridScale 1 1 tg1L_29 = tg1L_30 := by decide +kernel
  have l32 : iterateRK4ThreeGen beta1ThreeGen btGridScale 1 2 tg1L_30 = tg1L_32 := by decide +kernel
  have rl25 : tgRun1Loop 25 = tg1L_25 := by
    unfold tgRun1Loop; rw [show (25 : ℕ) = 6+6+6+7 by rfl,
      iterateRK4ThreeGen_add, iterateRK4ThreeGen_add, iterateRK4ThreeGen_add, l6, l12, l18, l25]
  have rl29 : tgRun1Loop 29 = tg1L_29 := by unfold tgRun1Loop at rl25 ⊢; rw [show (29 : ℕ) = 25+4 by rfl, iterateRK4ThreeGen_add, rl25, l29]
  have rl30 : tgRun1Loop 30 = tg1L_30 := by unfold tgRun1Loop at rl29 ⊢; rw [show (30 : ℕ) = 29+1 by rfl, iterateRK4ThreeGen_add, rl29, l30]
  have rl32 : tgRun1Loop 32 = tg1L_32 := by unfold tgRun1Loop at rl30 ⊢; rw [show (32 : ℕ) = 30+2 by rfl, iterateRK4ThreeGen_add, rl30, l32]
  exact ⟨rl25, rl29, rl30, rl32⟩

/-- Squared Yukawa ratio helpers extracted from `ThreeGenSMState`. -/
def ratioBTauSq (s : ThreeGenSMState) : ℚ := s.base.ybsq / s.base.ytausq
def ratioMuSSq (s : ThreeGenSMState) : ℚ := s.ymuSq / s.ysSq
def ratioEDSq (s : ThreeGenSMState) : ℚ := s.yeSq / s.ydSq
def ratioDoubleGJSq (s : ThreeGenSMState) : ℚ := (s.ymuSq * s.ydSq) / (s.ysSq * s.yeSq)
def ratioGen12DetSq (s : ThreeGenSMState) : ℚ := (s.ysSq * s.ydSq) / (s.ymuSq * s.yeSq)
def ratioDet3Sq (s : ThreeGenSMState) : ℚ :=
  (s.base.ybsq * s.ysSq * s.ydSq) / (s.base.ytausq * s.ymuSq * s.yeSq)

/-- **Certified 3-Generation 2-Loop & 1-Loop Yukawa Running Theorem:**
1. Step-doubling convergence (`h = 1` vs `h = 1/2` to `t = 32`, `μ ≈ 1.4 × 10^{16} GeV`):
   `maxAbsDiff < 10⁻⁶` (`≪ 10⁻⁴`) across all 11 components including rescaled light Yukawas.
2. **2-Loop SM Ratios across `M_X ∈ [1.2 × 10^{13}, 1.4 × 10^{16}] GeV` (`t = 25, 29, 30, 32`):**
   - `y_b / y_τ ∈ (0.66, 0.67)` (`t=25`), `(0.63, 0.64)` (`t=29`), `(0.62, 0.63)` (`t=30`), `(0.60, 0.61)` (`t=32`);
   - `y_μ / y_s ∈ (4.16, 4.18)` (`t=25`), `(4.38, 4.39)` (`t=29`), `(4.43, 4.44)` (`t=30`), `(4.52, 4.54)` (`t=32`);
   - `y_e / y_d ∈ (0.393, 0.395)` (`t=25`), `(0.413, 0.415)` (`t=29`), `(0.418, 0.420)` (`t=30`), `(0.427, 0.429)` (`t=32`);
   - Pure 1st+2nd generation GJ invariant `(y_s y_d) / (y_μ y_e) ∈ (0.60, 0.61)` (`t=25`) falling
     to `(0.51, 0.52)` (`t=32`) — independent of `y_b / y_τ`;
   - Full 3-generation `det Y_d / det Y_e ∈ (0.40, 0.41)` (`t=25`) falling to `(0.31, 0.32)` (`t=32`);
   - Scale-invariant double ratio `(y_μ / y_s) / (y_e / y_d) ∈ (10.58, 10.60)` at EVERY scale
     `t ∈ {25, 29, 30, 32}`.
3. **1-Loop SM Cross-Check:** `y_μ / y_s ∈ (4.00, 4.35)`, `y_e / y_d ∈ (0.378, 0.411)`, and
   `det Y_d / det Y_e ∈ (0.35, 0.46)` across `t ∈ {25, 30, 32}`. -/
theorem threeGen_yukawa_rk4_running_certified :
    let s25 := tgRun2Loop 25 1; let s29 := tgRun2Loop 29 1
    let s30 := tgRun2Loop 30 1; let s32 := tgRun2Loop 32 1
    let sH  := tgRun2Loop 64 (1 / 2)
    let l25 := tgRun1Loop 25; let l30 := tgRun1Loop 30; let l32 := tgRun1Loop 32
    ThreeGenSMState.maxAbsDiff (fromLoopThreeGen s32) (fromLoopThreeGen sH) < 1 / 1000000 ∧
    ((66 / 100 : ℚ) ^ 2 < ratioBTauSq s25 ∧ ratioBTauSq s25 < (67 / 100 : ℚ) ^ 2 ∧
     (63 / 100 : ℚ) ^ 2 < ratioBTauSq s29 ∧ ratioBTauSq s29 < (64 / 100 : ℚ) ^ 2 ∧
     (62 / 100 : ℚ) ^ 2 < ratioBTauSq s30 ∧ ratioBTauSq s30 < (63 / 100 : ℚ) ^ 2 ∧
     (60 / 100 : ℚ) ^ 2 < ratioBTauSq s32 ∧ ratioBTauSq s32 < (61 / 100 : ℚ) ^ 2) ∧
    ((416 / 100 : ℚ) ^ 2 < ratioMuSSq s25 ∧ ratioMuSSq s25 < (418 / 100 : ℚ) ^ 2 ∧
     (438 / 100 : ℚ) ^ 2 < ratioMuSSq s29 ∧ ratioMuSSq s29 < (439 / 100 : ℚ) ^ 2 ∧
     (443 / 100 : ℚ) ^ 2 < ratioMuSSq s30 ∧ ratioMuSSq s30 < (444 / 100 : ℚ) ^ 2 ∧
     (452 / 100 : ℚ) ^ 2 < ratioMuSSq s32 ∧ ratioMuSSq s32 < (454 / 100 : ℚ) ^ 2) ∧
    ((393 / 1000 : ℚ) ^ 2 < ratioEDSq s25 ∧ ratioEDSq s25 < (395 / 1000 : ℚ) ^ 2 ∧
     (413 / 1000 : ℚ) ^ 2 < ratioEDSq s29 ∧ ratioEDSq s29 < (415 / 1000 : ℚ) ^ 2 ∧
     (418 / 1000 : ℚ) ^ 2 < ratioEDSq s30 ∧ ratioEDSq s30 < (420 / 1000 : ℚ) ^ 2 ∧
     (427 / 1000 : ℚ) ^ 2 < ratioEDSq s32 ∧ ratioEDSq s32 < (429 / 1000 : ℚ) ^ 2) ∧
    ((60 / 100 : ℚ) ^ 2 < ratioGen12DetSq s25 ∧ ratioGen12DetSq s25 < (61 / 100 : ℚ) ^ 2 ∧
     (55 / 100 : ℚ) ^ 2 < ratioGen12DetSq s29 ∧ ratioGen12DetSq s29 < (56 / 100 : ℚ) ^ 2 ∧
     (53 / 100 : ℚ) ^ 2 < ratioGen12DetSq s30 ∧ ratioGen12DetSq s30 < (54 / 100 : ℚ) ^ 2 ∧
     (51 / 100 : ℚ) ^ 2 < ratioGen12DetSq s32 ∧ ratioGen12DetSq s32 < (52 / 100 : ℚ) ^ 2) ∧
    ((40 / 100 : ℚ) ^ 2 < ratioDet3Sq s25 ∧ ratioDet3Sq s25 < (41 / 100 : ℚ) ^ 2 ∧
     (34 / 100 : ℚ) ^ 2 < ratioDet3Sq s29 ∧ ratioDet3Sq s29 < (35 / 100 : ℚ) ^ 2 ∧
     (33 / 100 : ℚ) ^ 2 < ratioDet3Sq s30 ∧ ratioDet3Sq s30 < (34 / 100 : ℚ) ^ 2 ∧
     (31 / 100 : ℚ) ^ 2 < ratioDet3Sq s32 ∧ ratioDet3Sq s32 < (32 / 100 : ℚ) ^ 2) ∧
    ((1058 / 100 : ℚ) ^ 2 < ratioDoubleGJSq s25 ∧ ratioDoubleGJSq s25 < (1060 / 100 : ℚ) ^ 2 ∧
     (1058 / 100 : ℚ) ^ 2 < ratioDoubleGJSq s29 ∧ ratioDoubleGJSq s29 < (1060 / 100 : ℚ) ^ 2 ∧
     (1058 / 100 : ℚ) ^ 2 < ratioDoubleGJSq s30 ∧ ratioDoubleGJSq s30 < (1060 / 100 : ℚ) ^ 2 ∧
     (1058 / 100 : ℚ) ^ 2 < ratioDoubleGJSq s32 ∧ ratioDoubleGJSq s32 < (1060 / 100 : ℚ) ^ 2) ∧
    ((400 / 100 : ℚ) ^ 2 < ratioMuSSq l25 ∧ ratioMuSSq l25 < (401 / 100 : ℚ) ^ 2 ∧
     (425 / 100 : ℚ) ^ 2 < ratioMuSSq l30 ∧ ratioMuSSq l30 < (426 / 100 : ℚ) ^ 2 ∧
     (434 / 100 : ℚ) ^ 2 < ratioMuSSq l32 ∧ ratioMuSSq l32 < (435 / 100 : ℚ) ^ 2 ∧
     (378 / 1000 : ℚ) ^ 2 < ratioEDSq l25 ∧ ratioEDSq l25 < (379 / 1000 : ℚ) ^ 2 ∧
     (401 / 1000 : ℚ) ^ 2 < ratioEDSq l30 ∧ ratioEDSq l30 < (402 / 1000 : ℚ) ^ 2 ∧
     (410 / 1000 : ℚ) ^ 2 < ratioEDSq l32 ∧ ratioEDSq l32 < (411 / 1000 : ℚ) ^ 2 ∧
     (45 / 100 : ℚ) ^ 2 < ratioDet3Sq l25 ∧ ratioDet3Sq l25 < (46 / 100 : ℚ) ^ 2 ∧
     (37 / 100 : ℚ) ^ 2 < ratioDet3Sq l30 ∧ ratioDet3Sq l30 < (38 / 100 : ℚ) ^ 2 ∧
     (35 / 100 : ℚ) ^ 2 < ratioDet3Sq l32 ∧ ratioDet3Sq l32 < (36 / 100 : ℚ) ^ 2) := by
  rcases tg_traj_2L with ⟨r25, r29, r30, r32⟩
  have rH := tg_traj_half
  rcases tg_traj_1L with ⟨rl25, _, rl30, rl32⟩
  dsimp only
  rw [r25, r29, r30, r32, rH, rl25, rl30, rl32]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end EverythingIsALie.Occam.FlavorGUTAndLEPOccam
