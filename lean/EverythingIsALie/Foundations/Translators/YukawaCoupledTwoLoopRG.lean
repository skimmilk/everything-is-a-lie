/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import EverythingIsALie.Gauge.RG.MachacekVaughnRG
import EverythingIsALie.Data.PDG2024

/-!
# Yukawa-Coupled Two-Loop Machacek–Vaughn RG Engine

Exact rational implementation and certified numerical integration of the coupled two-loop
Standard Model renormalization-group equations for GUT-normalized gauge couplings
`(g₁², g₂², g₃²)` (`g₁² = (5/3) g'²`), third-generation Yukawa couplings `(y_t², y_b², y_τ²)`,
and Higgs quartic coupling `λ` (potential convention `V = λ (H†H)²`, so `m_H² = 2 λ v²`).

## References & Exact Conventions
- Gauge 1- & 2-loop beta functions with Yukawa feedback: M. E. Machacek & M. T. Vaughn,
  *Phys. Lett. B* **126** (1983) 449; *Nucl. Phys. B* **222** (1983) 83.
- Yukawa 1- & 2-loop beta functions: M. E. Machacek & M. T. Vaughn, *Nucl. Phys. B* **236** (1984)
  221; M.-x. Luo & Y. Xiao, *Phys. Rev. Lett.* **90** (2003) 011601.
- Higgs quartic 1- & 2-loop beta functions & `MS̄` matching at `μ = M_t`:
  M. E. Machacek & M. T. Vaughn, *Nucl. Phys. B* **249** (1985) 70; D. Buttazzo et al.,
  *JHEP* **12** (2013) 089 (Table 3, Appendix A); PDG 2024 (*Phys. Rev. D* **110**, 030001).

## Loop-Normalized Rational Formulation
In loop-normalized coordinates `a_i = g_i² / (16π²)`, `ỹ_f = y_f² / (16π²)`, `λ̃ = λ / (16π²)`,
homogeneity of `β₁` (degree 2) and `β₂` (degree 3) cancels every factor of `16π²` from the
coupled ODE `ds/dt = β₁(s) + β₂(s)` (`t = ln(μ / M_t)`), yielding an exact rational vector field.
-/

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Gauge.RG

open EverythingIsALie.Gauge EverythingIsALie.Lie EverythingIsALie.Data

/-! ### 1. Coupled SM State & Exact Rational Machacek–Vaughn Beta Functions -/

/-- Exact rational state of the coupled Standard Model RG flow: GUT-normalized squared gauge
couplings `(g₁², g₂², g₃²)` (`g₁² = (5/3) g'²`), third-generation squared Yukawas
`(y_t², y_b², y_τ²)`, and Higgs quartic `λ` in convention `V = λ (H†H)²` (`m_H² = 2 λ v²`). -/
structure CoupledSMState where
  g1sq : ℚ
  g2sq : ℚ
  g3sq : ℚ
  ytsq : ℚ
  ybsq : ℚ
  ytausq : ℚ
  lam : ℚ
  deriving DecidableEq, Repr

namespace CoupledSMState

def add (s t : CoupledSMState) : CoupledSMState :=
  ⟨s.g1sq + t.g1sq, s.g2sq + t.g2sq, s.g3sq + t.g3sq,
   s.ytsq + t.ytsq, s.ybsq + t.ybsq, s.ytausq + t.ytausq, s.lam + t.lam⟩

def smul (c : ℚ) (s : CoupledSMState) : CoupledSMState :=
  ⟨c * s.g1sq, c * s.g2sq, c * s.g3sq,
   c * s.ytsq, c * s.ybsq, c * s.ytausq, c * s.lam⟩

/-- Zero out all Yukawa couplings while keeping gauge and quartic couplings fixed. -/
def zeroYukawa (s : CoupledSMState) : CoupledSMState :=
  { s with ytsq := 0, ybsq := 0, ytausq := 0 }

/-- Maximum componentwise absolute difference `‖s - t‖_∞` between two states. -/
def maxAbsDiff (s t : CoupledSMState) : ℚ :=
  max (|s.g1sq - t.g1sq|) <| max (|s.g2sq - t.g2sq|) <| max (|s.g3sq - t.g3sq|) <|
  max (|s.ytsq - t.ytsq|) <| max (|s.ybsq - t.ybsq|) <|
  max (|s.ytausq - t.ytausq|) (|s.lam - t.lam|)

end CoupledSMState

/-- Standard Model 1-loop gauge beta vector `(b₁^{GUT}, b₂, b₃) = (41/10, -19/6, -7)`. -/
def smGaugeB1 : Fin 3 → ℚ := ![41 / 10, -(19 / 6), -7]

/-- Standard Model 2-loop pure-gauge beta matrix `B_{ij}` in order `(U(1)_Y^{GUT}, SU(2)_L, SU(3)_c)`. -/
def smGaugeB2 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![199 / 50, 27 / 10, 44 / 5;
      9 / 10,  35 / 6,  12;
     11 / 10,   9 / 2, -26]

/-- Standard Model 2-loop Yukawa-into-gauge feedback matrix `c_{if}` (`i ∈ {1,2,3}`, `f ∈ {t,b,τ}`). -/
def smYukawaGaugeC : Matrix (Fin 3) (Fin 3) ℚ :=
  !![17 / 10, 1 / 2, 3 / 2;
      3 / 2,  3 / 2, 1 / 2;
      2,      2,     0]

/-- 1-loop gauge betas for `(g₁², g₂², g₃²)`. -/
def beta1G1Sq (s : CoupledSMState) : ℚ := 2 * (s.g1sq * s.g1sq) * (41 / 10)
def beta1G2Sq (s : CoupledSMState) : ℚ := 2 * (s.g2sq * s.g2sq) * (-(19 / 6))
def beta1G3Sq (s : CoupledSMState) : ℚ := 2 * (s.g3sq * s.g3sq) * (-7)

/-- 2-loop gauge betas for `(g₁², g₂², g₃²)` including `(y_t, y_b, y_τ)` Yukawa feedback. -/
def beta2G1Sq (s : CoupledSMState) : ℚ :=
  2 * (s.g1sq * s.g1sq) *
    ((199 / 50) * s.g1sq + (27 / 10) * s.g2sq + (44 / 5) * s.g3sq -
      ((17 / 10) * s.ytsq + (1 / 2) * s.ybsq + (3 / 2) * s.ytausq))

def beta2G2Sq (s : CoupledSMState) : ℚ :=
  2 * (s.g2sq * s.g2sq) *
    ((9 / 10) * s.g1sq + (35 / 6) * s.g2sq + 12 * s.g3sq -
      ((3 / 2) * s.ytsq + (3 / 2) * s.ybsq + (1 / 2) * s.ytausq))

def beta2G3Sq (s : CoupledSMState) : ℚ :=
  2 * (s.g3sq * s.g3sq) *
    ((11 / 10) * s.g1sq + (9 / 2) * s.g2sq - 26 * s.g3sq - (2 * s.ytsq + 2 * s.ybsq))

/-- 1-loop Yukawa anomalous factors `β₁(y_f) / y_f` for `f ∈ {t, b, τ}` (Machacek–Vaughn 1984). -/
def gamma1Yt (s : CoupledSMState) : ℚ :=
  (9 / 2) * s.ytsq + (3 / 2) * s.ybsq + s.ytausq -
    (17 / 20) * s.g1sq - (9 / 4) * s.g2sq - 8 * s.g3sq

def gamma1Yb (s : CoupledSMState) : ℚ :=
  (3 / 2) * s.ytsq + (9 / 2) * s.ybsq + s.ytausq -
    (1 / 4) * s.g1sq - (9 / 4) * s.g2sq - 8 * s.g3sq

def gamma1Ytau (s : CoupledSMState) : ℚ :=
  3 * s.ytsq + 3 * s.ybsq + (5 / 2) * s.ytausq - (9 / 4) * s.g1sq - (9 / 4) * s.g2sq

/-- 2-loop top-Yukawa anomalous factor `β₂(y_t) / y_t` (dominant SM terms;
Machacek–Vaughn 1984 / Luo–Xiao 2003 / Buttazzo et al. 2013 in GUT-normalized `g₁²`). -/
def gamma2Yt (s : CoupledSMState) : ℚ :=
  -12 * (s.ytsq * s.ytsq) + 6 * (s.lam * s.lam) - 12 * s.lam * s.ytsq +
    ((393 / 80) * s.g1sq + (225 / 16) * s.g2sq + 36 * s.g3sq) * s.ytsq +
    (1187 / 600) * (s.g1sq * s.g1sq) - (9 / 20) * s.g1sq * s.g2sq + (19 / 15) * s.g1sq * s.g3sq -
    (23 / 4) * (s.g2sq * s.g2sq) + 9 * s.g2sq * s.g3sq - 108 * (s.g3sq * s.g3sq)

/-- 1-loop Higgs quartic beta `β₁(λ)` in convention `V = λ (H†H)²` (`m_H² = 2 λ v²`). -/
def beta1Lam (s : CoupledSMState) : ℚ :=
  24 * (s.lam * s.lam) - 6 * (s.ytsq * s.ytsq) - 6 * (s.ybsq * s.ybsq) -
    2 * (s.ytausq * s.ytausq) + 12 * s.lam * s.ytsq + 12 * s.lam * s.ybsq +
    4 * s.lam * s.ytausq - (9 / 5) * s.g1sq * s.lam - 9 * s.g2sq * s.lam +
    (27 / 200) * (s.g1sq * s.g1sq) + (9 / 20) * s.g1sq * s.g2sq + (9 / 8) * (s.g2sq * s.g2sq)

/-- 2-loop Higgs quartic beta `β₂(λ)` in convention `V = λ (H†H)²` and GUT-normalized `g₁²`
(Machacek–Vaughn 1985 / Luo–Xiao 2003 / Buttazzo et al. 2013, dominant top + gauge + quartic). -/
def beta2Lam (s : CoupledSMState) : ℚ :=
  let g1_2 := s.g1sq * s.g1sq
  let g2_2 := s.g2sq * s.g2sq
  let yt_2 := s.ytsq * s.ytsq
  let l_2 := s.lam * s.lam
  (-312) * (l_2 * s.lam) + 30 * (yt_2 * s.ytsq) - 3 * yt_2 * s.lam - 144 * l_2 * s.ytsq +
    ((108 / 5) * s.g1sq + 108 * s.g2sq) * l_2 +
    ((1887 / 200) * g1_2 + (117 / 20) * s.g1sq * s.g2sq - (73 / 8) * g2_2) * s.lam -
    (3411 / 2000) * (g1_2 * s.g1sq) - (1677 / 400) * g1_2 * s.g2sq -
    (289 / 80) * s.g1sq * g2_2 + (305 / 16) * (g2_2 * s.g2sq) +
    ((17 / 2) * s.g1sq + (45 / 2) * s.g2sq + 80 * s.g3sq) * s.lam * s.ytsq -
    ((8 / 5) * s.g1sq + 32 * s.g3sq) * yt_2 +
    (-(171 / 100) * g1_2 + (63 / 10) * s.g1sq * s.g2sq - (9 / 4) * g2_2) * s.ytsq

/-- 1-loop, 2-loop, and total coupled SM beta vectors in loop-normalized units `s / (16π²)`. -/
def beta1SM (s : CoupledSMState) : CoupledSMState :=
  ⟨beta1G1Sq s, beta1G2Sq s, beta1G3Sq s,
   2 * s.ytsq * gamma1Yt s, 2 * s.ybsq * gamma1Yb s, 2 * s.ytausq * gamma1Ytau s, beta1Lam s⟩

def beta2SM (s : CoupledSMState) : CoupledSMState :=
  ⟨beta2G1Sq s, beta2G2Sq s, beta2G3Sq s, 2 * s.ytsq * gamma2Yt s, 0, 0, beta2Lam s⟩

def betaSM (s : CoupledSMState) : CoupledSMState :=
  CoupledSMState.add (beta1SM s) (beta2SM s)

/-- Homogeneity of degree 2 for `beta1SM` and degree 3 for `beta2SM`: rescaling by `c = (16π²)⁻¹`
eliminates all factors of `16π²` from `ds/dt = (16π²)⁻¹ β₁(s) + (16π²)⁻² β₂(s)`. -/
theorem beta1SM_smul (c : ℚ) (s : CoupledSMState) :
    beta1SM (CoupledSMState.smul c s) = CoupledSMState.smul (c ^ 2) (beta1SM s) := by
  cases s
  simp only [beta1SM, CoupledSMState.smul, beta1G1Sq, beta1G2Sq, beta1G3Sq,
    gamma1Yt, gamma1Yb, gamma1Ytau, beta1Lam, CoupledSMState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem beta2SM_smul (c : ℚ) (s : CoupledSMState) :
    beta2SM (CoupledSMState.smul c s) = CoupledSMState.smul (c ^ 3) (beta2SM s) := by
  cases s
  simp only [beta2SM, CoupledSMState.smul, beta2G1Sq, beta2G2Sq, beta2G3Sq,
    gamma2Yt, beta2Lam, CoupledSMState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-! ### 2. Consistency with `MachacekVaughnRG` & Exact Algebraic Sign Theorems -/

/-- Scalar gauge beta definitions agree identically with the matrix contractions
`smGaugeB1`, `smGaugeB2`, and `smYukawaGaugeC`. -/
theorem gauge_betas_eq_matrix_form (s : CoupledSMState) :
    (beta1G1Sq s = 2 * s.g1sq ^ 2 * smGaugeB1 0 ∧
     beta1G2Sq s = 2 * s.g2sq ^ 2 * smGaugeB1 1 ∧
     beta1G3Sq s = 2 * s.g3sq ^ 2 * smGaugeB1 2) ∧
    (beta2G1Sq s = 2 * s.g1sq ^ 2 *
      (smGaugeB2 0 0 * s.g1sq + smGaugeB2 0 1 * s.g2sq + smGaugeB2 0 2 * s.g3sq -
        (smYukawaGaugeC 0 0 * s.ytsq + smYukawaGaugeC 0 1 * s.ybsq + smYukawaGaugeC 0 2 * s.ytausq)) ∧
     beta2G2Sq s = 2 * s.g2sq ^ 2 *
      (smGaugeB2 1 0 * s.g1sq + smGaugeB2 1 1 * s.g2sq + smGaugeB2 1 2 * s.g3sq -
        (smYukawaGaugeC 1 0 * s.ytsq + smYukawaGaugeC 1 1 * s.ybsq + smYukawaGaugeC 1 2 * s.ytausq)) ∧
     beta2G3Sq s = 2 * s.g3sq ^ 2 *
      (smGaugeB2 2 0 * s.g1sq + smGaugeB2 2 1 * s.g2sq + smGaugeB2 2 2 * s.g3sq -
        (smYukawaGaugeC 2 0 * s.ytsq + smYukawaGaugeC 2 1 * s.ybsq + smYukawaGaugeC 2 2 * s.ytausq))) := by
  simp only [beta1G1Sq, beta1G2Sq, beta1G3Sq, beta2G1Sq, beta2G2Sq, beta2G3Sq,
    smGaugeB1, smGaugeB2, smYukawaGaugeC, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩

/-- **Exact Consistency with `MachacekVaughnRG`:**
1. Every 1-loop and 2-loop pure-gauge coefficient in `smGaugeB1`, `smGaugeB2` agrees identically
   with `Gauge.RG.reductiveBeta1` and `Gauge.RG.reductiveBeta2` on `smAlgebra` / `smFields`
   (index reversal `(U(1), SU(2), SU(3)) ↔ (SU(3), SU(2), U(1))`).
2. When `y_t = y_b = y_τ = 0`, `beta2G1Sq`, `beta2G2Sq`, `beta2G3Sq` reduce identically to the
   pure-gauge 2-loop Machacek–Vaughn beta functions. -/
theorem sm_gauge_betas_match_machacek_vaughn :
    (smGaugeB1 0 = reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra smFields 2 ∧
     smGaugeB1 1 = reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra smFields 1 ∧
     smGaugeB1 2 = reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra smFields 0) ∧
    ((smGaugeB2 0 0 = reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 2 2 ∧
      smGaugeB2 0 1 = reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 2 1 ∧
      smGaugeB2 0 2 = reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 2 0) ∧
     (smGaugeB2 1 0 = reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 1 2 ∧
      smGaugeB2 1 1 = reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 1 1 ∧
      smGaugeB2 1 2 = reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 1 0) ∧
     (smGaugeB2 2 0 = reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 0 2 ∧
      smGaugeB2 2 1 = reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 0 1 ∧
      smGaugeB2 2 2 = reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra smFields 0 0)) ∧
    (∀ s : CoupledSMState,
      beta2G1Sq s.zeroYukawa =
        2 * s.g1sq ^ 2 * (smGaugeB2 0 0 * s.g1sq + smGaugeB2 0 1 * s.g2sq + smGaugeB2 0 2 * s.g3sq) ∧
      beta2G2Sq s.zeroYukawa =
        2 * s.g2sq ^ 2 * (smGaugeB2 1 0 * s.g1sq + smGaugeB2 1 1 * s.g2sq + smGaugeB2 1 2 * s.g3sq) ∧
      beta2G3Sq s.zeroYukawa =
        2 * s.g3sq ^ 2 * (smGaugeB2 2 0 * s.g1sq + smGaugeB2 2 1 * s.g2sq + smGaugeB2 2 2 * s.g3sq)) := by
  have h1 := sm_one_loop_beta_exact
  have h2 := sm_two_loop_beta_matrix_exact
  refine ⟨?_, ?_, ?_⟩
  · simp only [smGaugeB1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨h1.2.2.2.2.2.symm, h1.2.2.2.2.1.symm, h1.2.2.2.1.symm⟩
  · simp only [smGaugeB2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨⟨h2.2.2.2.2.symm, h2.2.2.2.1.symm, h2.2.2.1.symm⟩,
           ⟨h2.2.1.2.2.symm, h2.2.1.2.1.symm, h2.2.1.1.symm⟩,
           ⟨h2.1.2.2.symm, h2.1.2.1.symm, h2.1.1.symm⟩⟩
  · intro s
    simp only [CoupledSMState.zeroYukawa, beta2G1Sq, beta2G2Sq, beta2G3Sq,
      smGaugeB2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by ring, by ring, by ring⟩

/-- **Yukawa-Feedback Sign Theorem on Gauge Running:**
For any `g₁², g₂², g₃² > 0`, `y_t² > 0`, and `y_b², y_τ² ≥ 0`, Yukawa feedback strictly
*decreases* all three gauge beta functions `β(g₁²), β(g₂²), β(g₃²)` by exact closed-form amounts,
strictly *increasing* the slopes `d(α_i⁻¹)/dt = -(1/(4π a_i²)) da_i/dt` and shifting all three
`α_i⁻¹(μ)` upward at high scales. -/
theorem yukawa_feedback_decreases_gauge_beta (s : CoupledSMState)
    (hg1 : 0 < s.g1sq) (hg2 : 0 < s.g2sq) (hg3 : 0 < s.g3sq)
    (hyt : 0 < s.ytsq) (hyb : 0 ≤ s.ybsq) (hytau : 0 ≤ s.ytausq) :
    ((betaSM s).g1sq - (betaSM s.zeroYukawa).g1sq =
      -2 * s.g1sq ^ 2 * ((17 / 10) * s.ytsq + (1 / 2) * s.ybsq + (3 / 2) * s.ytausq) ∧
     (betaSM s).g2sq - (betaSM s.zeroYukawa).g2sq =
      -2 * s.g2sq ^ 2 * ((3 / 2) * s.ytsq + (3 / 2) * s.ybsq + (1 / 2) * s.ytausq) ∧
     (betaSM s).g3sq - (betaSM s.zeroYukawa).g3sq =
      -2 * s.g3sq ^ 2 * (2 * s.ytsq + 2 * s.ybsq)) ∧
    ((betaSM s).g1sq < (betaSM s.zeroYukawa).g1sq ∧
     (betaSM s).g2sq < (betaSM s.zeroYukawa).g2sq ∧
     (betaSM s).g3sq < (betaSM s.zeroYukawa).g3sq) := by
  have he1 : (betaSM s).g1sq - (betaSM s.zeroYukawa).g1sq =
      -2 * s.g1sq ^ 2 * ((17 / 10) * s.ytsq + (1 / 2) * s.ybsq + (3 / 2) * s.ytausq) := by
    simp only [betaSM, CoupledSMState.add, CoupledSMState.zeroYukawa, beta1SM, beta2SM,
      beta1G1Sq, beta2G1Sq]; ring
  have he2 : (betaSM s).g2sq - (betaSM s.zeroYukawa).g2sq =
      -2 * s.g2sq ^ 2 * ((3 / 2) * s.ytsq + (3 / 2) * s.ybsq + (1 / 2) * s.ytausq) := by
    simp only [betaSM, CoupledSMState.add, CoupledSMState.zeroYukawa, beta1SM, beta2SM,
      beta1G2Sq, beta2G2Sq]; ring
  have he3 : (betaSM s).g3sq - (betaSM s.zeroYukawa).g3sq =
      -2 * s.g3sq ^ 2 * (2 * s.ytsq + 2 * s.ybsq) := by
    simp only [betaSM, CoupledSMState.add, CoupledSMState.zeroYukawa, beta1SM, beta2SM,
      beta1G3Sq, beta2G3Sq]; ring
  have hs1 : 0 < s.g1sq ^ 2 := by positivity
  have hs2 : 0 < s.g2sq ^ 2 := by positivity
  have hs3 : 0 < s.g3sq ^ 2 := by positivity
  refine ⟨⟨he1, he2, he3⟩, ?_, ?_, ?_⟩ <;> nlinarith

/-- **General QCD Asymptotic Freedom with Top/Bottom Yukawa Coupling:**
For any `g₃² > 0`, `y_t², y_b² ≥ 0`, whenever `(11/10) a₁ + (9/2) a₂ < 7 + 26 a₃`,
`(betaSM s).g3sq < 0`; positive `y_t², y_b²` strictly reinforce QCD asymptotic freedom. -/
theorem asymptotic_freedom_g3_general (s : CoupledSMState)
    (hg3 : 0 < s.g3sq) (hyt : 0 ≤ s.ytsq) (hyb : 0 ≤ s.ybsq)
    (hpert : (11 / 10) * s.g1sq + (9 / 2) * s.g2sq < 7 + 26 * s.g3sq) :
    (betaSM s).g3sq < 0 := by
  have heq : (betaSM s).g3sq =
      2 * s.g3sq ^ 2 * (-7 + (11 / 10) * s.g1sq + (9 / 2) * s.g2sq - 26 * s.g3sq -
        2 * s.ytsq - 2 * s.ybsq) := by
    simp only [betaSM, CoupledSMState.add, beta1SM, beta2SM, beta1G3Sq, beta2G3Sq]; ring
  rw [heq]
  have hs3 : 0 < s.g3sq ^ 2 := by positivity
  nlinarith

/-! ### 3. PDG 2024 Electroweak Boundary States & Local Sign Theorems -/

/-- Exact rational approximations to `16π² ≈ 157.9136704` and `4π ≈ 12.5663706`. -/
def sixteenPiSqRat : ℚ := 1579137 / 10000
def fourPiRat : ℚ := 1256637 / 100000

/-- Certified real-number enclosures for `16π²` and `4π` from Mathlib's `π` bounds. -/
theorem pi_loop_factors_certified :
    ((15791 / 100 : ℚ) : ℝ) < 16 * Real.pi ^ 2 ∧ 16 * Real.pi ^ 2 < ((15792 / 100 : ℚ) : ℝ) ∧
    ((12566 / 1000 : ℚ) : ℝ) < 4 * Real.pi ∧ 4 * Real.pi < ((12567 / 1000 : ℚ) : ℝ) := by
  have hlo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hhi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  push_cast
  refine ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩

/-- PDG 2024 Higgs mass `m_H = 125.20 GeV` and electroweak VEV `v = 246.22 GeV`. -/
def pdg2024HiggsMassGeV : ℚ := 12520 / 100
def pdg2024VevGeV : ℚ := 24622 / 100

/-- PDG 2024 tree-level electroweak boundary at `μ = M_t = 172.57 GeV`:
`y_t² = 2 m_t² / v²`, `λ = m_H² / (2 v²)` (before 1-loop QCD/EW `MS̄` threshold matching). -/
def pdg2024TreeAtMt : CoupledSMState :=
  ⟨2139 / 10000, 4196 / 10000, 13576 / 10000,
   2 * pdg2024TopMassGeV ^ 2 / pdg2024VevGeV ^ 2, 289 / 1000000, 100 / 1000000,
   pdg2024HiggsMassGeV ^ 2 / (2 * pdg2024VevGeV ^ 2)⟩

/-- PDG 2024 `MS̄` boundary at `μ = M_t = 172.57 GeV` (PDG 2024 `m_t = 172.57 GeV`,
`m_H = 125.20 GeV`, `α_s(M_Z) = 0.1180` with Buttazzo et al. 2013 Table 3 `MS̄` matching). -/
def pdg2024MSbarAtMt : CoupledSMState :=
  ⟨2139 / 10000, 4196 / 10000, 13576 / 10000, 8702 / 10000, 289 / 1000000, 100 / 1000000,
   1262 / 10000⟩

/-- Counterfactual zero-Yukawa boundary at `μ = M_t` (`y_t = y_b = y_τ = 0`). -/
def pdg2024ZeroYukawaAtMt : CoupledSMState := pdg2024MSbarAtMt.zeroYukawa

def toLoopState (s : CoupledSMState) : CoupledSMState := CoupledSMState.smul (1 / sixteenPiSqRat) s
def fromLoopState (a : CoupledSMState) : CoupledSMState := CoupledSMState.smul sixteenPiSqRat a
def alphaInvOfLoop (ai : ℚ) : ℚ := 1 / (fourPiRat * ai)

/-- **PDG 2024 Negative Higgs-Quartic Drive & QCD Asymptotic Freedom Theorem:**
At both the tree-level and `MS̄`-matched PDG 2024 boundaries at `M_t = 172.57 GeV`:
`β₁(λ) < 0`, `β₁(λ) + β₂(λ) < 0` (driven by `-6 y_t⁴`), and `β(g₃²) < 0`. -/
theorem pdg2024_quartic_beta_neg :
    (beta1Lam (toLoopState pdg2024TreeAtMt) < 0 ∧
     (betaSM (toLoopState pdg2024TreeAtMt)).lam < 0 ∧
     (betaSM (toLoopState pdg2024TreeAtMt)).g3sq < 0) ∧
    (beta1Lam (toLoopState pdg2024MSbarAtMt) < 0 ∧
     (betaSM (toLoopState pdg2024MSbarAtMt)).lam < 0 ∧
     (betaSM (toLoopState pdg2024MSbarAtMt)).g3sq < 0) := by
  decide +kernel

/-- **Zero-Yukawa Counterfactual Sign Reversal:**
Setting `y_t = y_b = y_τ = 0` reverses both `β₁(λ)` and `β₁(λ) + β₂(λ)` to strictly positive. -/
theorem zero_yukawa_quartic_beta_pos :
    0 < beta1Lam (toLoopState pdg2024ZeroYukawaAtMt) ∧
    0 < (betaSM (toLoopState pdg2024ZeroYukawaAtMt)).lam := by
  decide +kernel

/-! ### 4. Quantized Rational RK4 Integrator & Verified High-Scale Running Certificates -/

/-- Exact rational round-to-nearest onto the grid `ℤ / D` (`(⌊q D + 1/2⌋) / D`). -/
def roundRat (D : ℕ) (q : ℚ) : ℚ :=
  ((Rat.floor (q * (D : ℚ) + 1 / 2) : ℤ) : ℚ) / (D : ℚ)

/-- Exact rounding-error guarantee: `|q - roundRat D q| ≤ 1 / (2 D)` for every `D > 0`. -/
theorem roundRat_abs_sub_le {D : ℕ} (hD : 0 < D) (q : ℚ) :
    |q - roundRat D q| ≤ 1 / (2 * (D : ℚ)) := by
  unfold roundRat
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  have hfl : ((Rat.floor (q * (D : ℚ) + 1 / 2) : ℤ) : ℚ) ≤ q * (D : ℚ) + 1 / 2 :=
    Int.floor_le (q * (D : ℚ) + 1 / 2)
  have hlt : q * (D : ℚ) + 1 / 2 < ((Rat.floor (q * (D : ℚ) + 1 / 2) : ℤ) : ℚ) + 1 :=
    Int.lt_floor_add_one (q * (D : ℚ) + 1 / 2)
  have h1 : ((Rat.floor (q * (D : ℚ) + 1 / 2) : ℤ) : ℚ) / (D : ℚ) ≤ q + 1 / (2 * (D : ℚ)) := by
    rw [div_le_iff₀ hDpos]
    have hmul : (q + 1 / (2 * (D : ℚ))) * (D : ℚ) = q * (D : ℚ) + 1 / 2 := by
      field_simp [hDpos.ne']
    linarith
  have h2 : q - 1 / (2 * (D : ℚ)) ≤ ((Rat.floor (q * (D : ℚ) + 1 / 2) : ℤ) : ℚ) / (D : ℚ) := by
    rw [le_div_iff₀ hDpos]
    have hmul : (q - 1 / (2 * (D : ℚ))) * (D : ℚ) = q * (D : ℚ) - 1 / 2 := by
      field_simp [hDpos.ne']
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Componentwise rational quantization of a `CoupledSMState` onto `ℤ / D`. -/
def roundState (D : ℕ) (s : CoupledSMState) : CoupledSMState :=
  ⟨roundRat D s.g1sq, roundRat D s.g2sq, roundRat D s.g3sq,
   roundRat D s.ytsq, roundRat D s.ybsq, roundRat D s.ytausq, roundRat D s.lam⟩

/-- Single quantized classical 4th-order Runge–Kutta step of step size `h` on `ds/dt = betaSM s`. -/
def rk4StepSM (D : ℕ) (h : ℚ) (s : CoupledSMState) : CoupledSMState :=
  let k1 := roundState D (betaSM s)
  let s2 := CoupledSMState.add s (CoupledSMState.smul (h / 2) k1)
  let k2 := roundState D (betaSM s2)
  let s3 := CoupledSMState.add s (CoupledSMState.smul (h / 2) k2)
  let k3 := roundState D (betaSM s3)
  let s4 := CoupledSMState.add s (CoupledSMState.smul h k3)
  let k4 := roundState D (betaSM s4)
  let comb := CoupledSMState.add
    (CoupledSMState.add k1 (CoupledSMState.smul 2 k2))
    (CoupledSMState.add (CoupledSMState.smul 2 k3) k4)
  roundState D (CoupledSMState.add s (CoupledSMState.smul (h / 6) comb))

/-- Iterate `rk4StepSM` for `n` steps of size `h` (total RG log-interval `Δt = n · h`). -/
def iterateRK4SM (D : ℕ) (h : ℚ) : ℕ → CoupledSMState → CoupledSMState
  | 0, s => s
  | n + 1, s => iterateRK4SM D h n (rk4StepSM D h s)

/-- Semigroup composition of `iterateRK4SM` across consecutive step counts. -/
theorem iterateRK4SM_add (D : ℕ) (h : ℚ) (m n : ℕ) (s : CoupledSMState) :
    iterateRK4SM D h (m + n) s = iterateRK4SM D h n (iterateRK4SM D h m s) := by
  induction m generalizing s with
  | zero => simp [iterateRK4SM]
  | succ m ih => simpa [Nat.succ_add, iterateRK4SM] using ih (rk4StepSM D h s)

/-- Rational grid denominator `D = 10⁹` (per-rounding error `≤ 5 × 10⁻¹⁰` in loop units). -/
def rkGridScale : ℕ := 1000000000

def smLoopInit : CoupledSMState := roundState rkGridScale (toLoopState pdg2024MSbarAtMt)
def smZeroYLoopInit : CoupledSMState := roundState rkGridScale (toLoopState pdg2024ZeroYukawaAtMt)
def smRunLoop (n : ℕ) (h : ℚ) : CoupledSMState := iterateRK4SM rkGridScale h n smLoopInit
def smZeroYRunLoop (n : ℕ) (h : ℚ) : CoupledSMState := iterateRK4SM rkGridScale h n smZeroYLoopInit

private def rk4Milestones (s0 : CoupledSMState) :
    CoupledSMState × CoupledSMState × CoupledSMState × CoupledSMState ×
    CoupledSMState × CoupledSMState × CoupledSMState :=
  let s16 := iterateRK4SM rkGridScale 1 16 s0
  let s20 := iterateRK4SM rkGridScale 1 4 s16
  let s24 := iterateRK4SM rkGridScale 1 4 s20
  let s32 := iterateRK4SM rkGridScale 1 8 s24
  let s35 := iterateRK4SM rkGridScale 1 3 s32
  let s39 := iterateRK4SM rkGridScale 1 4 s35
  (s0, s16, s20, s24, s32, s35, s39)

private theorem rk4Milestones_eq (s0 : CoupledSMState) :
    rk4Milestones s0 =
      (iterateRK4SM rkGridScale 1 0 s0, iterateRK4SM rkGridScale 1 16 s0,
       iterateRK4SM rkGridScale 1 20 s0, iterateRK4SM rkGridScale 1 24 s0,
       iterateRK4SM rkGridScale 1 32 s0, iterateRK4SM rkGridScale 1 35 s0,
       iterateRK4SM rkGridScale 1 39 s0) := by
  simp only [rk4Milestones, ← iterateRK4SM_add]; rfl

private def rk4HalfMilestones (s0 : CoupledSMState) :
    CoupledSMState × CoupledSMState × CoupledSMState × CoupledSMState :=
  let s32 := iterateRK4SM rkGridScale (1 / 2) 32 s0
  let s40 := iterateRK4SM rkGridScale (1 / 2) 8 s32
  let s48 := iterateRK4SM rkGridScale (1 / 2) 8 s40
  let s70 := iterateRK4SM rkGridScale (1 / 2) 22 s48
  (s32, s40, s48, s70)

private theorem rk4HalfMilestones_eq (s0 : CoupledSMState) :
    rk4HalfMilestones s0 =
      (iterateRK4SM rkGridScale (1 / 2) 32 s0, iterateRK4SM rkGridScale (1 / 2) 40 s0,
       iterateRK4SM rkGridScale (1 / 2) 48 s0, iterateRK4SM rkGridScale (1 / 2) 70 s0) := by
  simp only [rk4HalfMilestones, ← iterateRK4SM_add]

private abbrev smChecksProp
    (c : CoupledSMState × CoupledSMState × CoupledSMState × CoupledSMState ×
         CoupledSMState × CoupledSMState × CoupledSMState)
    (h2 : CoupledSMState × CoupledSMState × CoupledSMState × CoupledSMState)
    (z : CoupledSMState × CoupledSMState × CoupledSMState × CoupledSMState ×
         CoupledSMState × CoupledSMState × CoupledSMState) : Prop :=
  (CoupledSMState.maxAbsDiff (fromLoopState c.2.2.2.2.2.1) (fromLoopState h2.2.2.2) < 1 / 100000) ∧
  (12 / 100 < (fromLoopState c.1).lam ∧ 0 < (fromLoopState c.2.1).lam ∧
   (fromLoopState c.2.2.1).lam < 0 ∧ (fromLoopState c.2.2.2.1).lam < 0 ∧
   (fromLoopState c.2.2.2.2.1).lam < 0 ∧ (fromLoopState c.2.2.2.2.2.1).lam < 0 ∧
   (fromLoopState c.2.2.2.2.2.2).lam < 0 ∧ 0 < (fromLoopState h2.1).lam ∧
   (fromLoopState h2.2.1).lam < 0 ∧ (fromLoopState h2.2.2.1).lam < 0 ∧
   (fromLoopState h2.2.2.2).lam < 0) ∧
  ((15 / 1000 < alphaInvOfLoop c.2.2.2.2.1.g1sq - alphaInvOfLoop z.2.2.2.2.1.g1sq ∧
    alphaInvOfLoop c.2.2.2.2.1.g1sq - alphaInvOfLoop z.2.2.2.2.1.g1sq < 30 / 1000) ∧
   (15 / 1000 < alphaInvOfLoop c.2.2.2.2.1.g2sq - alphaInvOfLoop z.2.2.2.2.1.g2sq ∧
    alphaInvOfLoop c.2.2.2.2.1.g2sq - alphaInvOfLoop z.2.2.2.2.1.g2sq < 30 / 1000) ∧
   (15 / 1000 < alphaInvOfLoop c.2.2.2.2.1.g3sq - alphaInvOfLoop z.2.2.2.2.1.g3sq ∧
    alphaInvOfLoop c.2.2.2.2.1.g3sq - alphaInvOfLoop z.2.2.2.2.1.g3sq < 30 / 1000) ∧
   (8 < alphaInvOfLoop c.2.2.2.2.1.g2sq - alphaInvOfLoop c.2.2.2.2.1.g1sq ∧
    7 < alphaInvOfLoop c.2.2.2.2.1.g3sq - alphaInvOfLoop c.2.2.2.2.1.g1sq)) ∧
  (12 / 100 < (fromLoopState z.1).lam ∧ 12 / 100 < (fromLoopState z.2.1).lam ∧
   12 / 100 < (fromLoopState z.2.2.1).lam ∧ 12 / 100 < (fromLoopState z.2.2.2.1).lam ∧
   12 / 100 < (fromLoopState z.2.2.2.2.1).lam ∧ 12 / 100 < (fromLoopState z.2.2.2.2.2.1).lam ∧
   12 / 100 < (fromLoopState z.2.2.2.2.2.2).lam)

private theorem sm_all_trajectories_verified :
    smChecksProp (rk4Milestones smLoopInit) (rk4HalfMilestones smLoopInit)
      (rk4Milestones smZeroYLoopInit) := by
  decide +kernel

private theorem sm_all_trajectories_expanded :
    smChecksProp
      (smRunLoop 0 1, smRunLoop 16 1, smRunLoop 20 1, smRunLoop 24 1,
       smRunLoop 32 1, smRunLoop 35 1, smRunLoop 39 1)
      (smRunLoop 32 (1 / 2), smRunLoop 40 (1 / 2), smRunLoop 48 (1 / 2), smRunLoop 70 (1 / 2))
      (smZeroYRunLoop 0 1, smZeroYRunLoop 16 1, smZeroYRunLoop 20 1, smZeroYRunLoop 24 1,
       smZeroYRunLoop 32 1, smZeroYRunLoop 35 1, smZeroYRunLoop 39 1) := by
  simpa only [rk4Milestones_eq, rk4HalfMilestones_eq, smRunLoop, smZeroYRunLoop] using
    sm_all_trajectories_verified

/-- **RK4 Step-Doubling Convergence Certificate (`N = 35` vs. `2N = 70` to `t = 35`, `μ ≈ 2.7×10¹⁷ GeV`):**
Halving the step size from `h = 1` (`35` steps) to `h = 1/2` (`70` steps) changes every physical
coupling `(g₁², g₂², g₃², y_t², y_b², y_τ², λ)` at `t = 35` by strictly less than `10⁻⁵`. -/
theorem rk4_step_doubling_convergence :
    CoupledSMState.maxAbsDiff
      (fromLoopState (smRunLoop 35 1))
      (fromLoopState (smRunLoop 70 (1 / 2))) < 1 / 100000 :=
  sm_all_trajectories_expanded.1

/-- **SM Higgs Vacuum Instability Certificate (PDG 2024 `MS̄` Boundary at `M_t = 172.57 GeV`):**
Starting from `λ(0) > 0.12`, `λ(16) > 0` (`~1.5×10⁹ GeV`), `λ(20) < 0` (`~8.4×10¹⁰ GeV`,
zero-crossing strictly inside `(16, 20) ⊂ (16, 24)`), and `λ(t) < 0` through `t = 24, 32, 35, 39`
(`~M_Pl`), confirmed identically at half step size `h = 1/2`. -/
theorem sm_higgs_instability_certificate :
    12 / 100 < (fromLoopState (smRunLoop 0 1)).lam ∧
    0 < (fromLoopState (smRunLoop 16 1)).lam ∧
    (fromLoopState (smRunLoop 20 1)).lam < 0 ∧
    (fromLoopState (smRunLoop 24 1)).lam < 0 ∧
    (fromLoopState (smRunLoop 32 1)).lam < 0 ∧
    (fromLoopState (smRunLoop 35 1)).lam < 0 ∧
    (fromLoopState (smRunLoop 39 1)).lam < 0 ∧
    0 < (fromLoopState (smRunLoop 32 (1 / 2))).lam ∧
    (fromLoopState (smRunLoop 40 (1 / 2))).lam < 0 ∧
    (fromLoopState (smRunLoop 48 (1 / 2))).lam < 0 ∧
    (fromLoopState (smRunLoop 70 (1 / 2))).lam < 0 :=
  sm_all_trajectories_expanded.2.1

/-- **Coupled vs. Gauge-Only Running at `t = 32` (`M_GUT ≈ 1.4 × 10¹⁶ GeV`) & `SU(5)` Non-Unification:**
Yukawa feedback shifts all three `α_i⁻¹(32)` strictly upward by `(0.015, 0.030)` (`< 0.1%` of
`α_i⁻¹`, `< 0.5%` of the unification gap), leaving minimal `SU(5)` ruled out by a wide margin
(`α₂⁻¹(32) - α₁⁻¹(32) > 8`, `α₃⁻¹(32) - α₁⁻¹(32) > 7`). -/
theorem sm_coupled_vs_gauge_only_t32 :
    let sc := smRunLoop 32 1
    let s0 := smZeroYRunLoop 32 1
    let d1 := alphaInvOfLoop sc.g1sq - alphaInvOfLoop s0.g1sq
    let d2 := alphaInvOfLoop sc.g2sq - alphaInvOfLoop s0.g2sq
    let d3 := alphaInvOfLoop sc.g3sq - alphaInvOfLoop s0.g3sq
    (15 / 1000 < d1 ∧ d1 < 30 / 1000) ∧
    (15 / 1000 < d2 ∧ d2 < 30 / 1000) ∧
    (15 / 1000 < d3 ∧ d3 < 30 / 1000) ∧
    (8 < alphaInvOfLoop sc.g2sq - alphaInvOfLoop sc.g1sq ∧
     7 < alphaInvOfLoop sc.g3sq - alphaInvOfLoop sc.g1sq) :=
  sm_all_trajectories_expanded.2.2.1

/-- **Zero-Yukawa Counterfactual Stability Certificate:**
When `y_t = y_b = y_τ = 0`, `λ(t) > 0.12` across `t = 0, 16, 20, 24, 32, 35, 39` (`~M_Pl`). -/
theorem zero_yukawa_higgs_stays_positive :
    12 / 100 < (fromLoopState (smZeroYRunLoop 0 1)).lam ∧
    12 / 100 < (fromLoopState (smZeroYRunLoop 16 1)).lam ∧
    12 / 100 < (fromLoopState (smZeroYRunLoop 20 1)).lam ∧
    12 / 100 < (fromLoopState (smZeroYRunLoop 24 1)).lam ∧
    12 / 100 < (fromLoopState (smZeroYRunLoop 32 1)).lam ∧
    12 / 100 < (fromLoopState (smZeroYRunLoop 35 1)).lam ∧
    12 / 100 < (fromLoopState (smZeroYRunLoop 39 1)).lam :=
  sm_all_trajectories_expanded.2.2.2

/-- **Master Theorem for the Yukawa-Coupled Two-Loop Machacek–Vaughn RG Engine:**
Packages exact `MachacekVaughnRG` gauge consistency, PDG 2024 electroweak sign theorems,
RK4 step-doubling convergence (`< 10⁻⁵`), SM Higgs vacuum instability crossing inside
`t ∈ (16, 20) ⊂ (16, 24)`, `SU(5)` gauge non-unification at `t = 32` with Yukawa feedback,
and the zero-Yukawa stability counterfactual. -/
theorem yukawa_coupled_two_loop_rg_master :
    (smGaugeB1 0 = reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra smFields 2 ∧
     smGaugeB1 1 = reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra smFields 1 ∧
     smGaugeB1 2 = reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra smFields 0) ∧
    (beta1Lam (toLoopState pdg2024MSbarAtMt) < 0 ∧
     (betaSM (toLoopState pdg2024MSbarAtMt)).lam < 0 ∧
     (betaSM (toLoopState pdg2024MSbarAtMt)).g3sq < 0) ∧
    (CoupledSMState.maxAbsDiff
      (fromLoopState (smRunLoop 35 1))
      (fromLoopState (smRunLoop 70 (1 / 2))) < 1 / 100000) ∧
    (12 / 100 < (fromLoopState (smRunLoop 0 1)).lam ∧
     0 < (fromLoopState (smRunLoop 16 1)).lam ∧
     (fromLoopState (smRunLoop 20 1)).lam < 0 ∧
     (fromLoopState (smRunLoop 35 1)).lam < 0 ∧
     (fromLoopState (smRunLoop 39 1)).lam < 0) ∧
    (8 < alphaInvOfLoop (smRunLoop 32 1).g2sq - alphaInvOfLoop (smRunLoop 32 1).g1sq ∧
     7 < alphaInvOfLoop (smRunLoop 32 1).g3sq - alphaInvOfLoop (smRunLoop 32 1).g1sq) ∧
    (12 / 100 < (fromLoopState (smZeroYRunLoop 35 1)).lam ∧
     12 / 100 < (fromLoopState (smZeroYRunLoop 39 1)).lam) :=
  ⟨sm_gauge_betas_match_machacek_vaughn.1,
   pdg2024_quartic_beta_neg.2,
   rk4_step_doubling_convergence,
   ⟨sm_higgs_instability_certificate.1,
    sm_higgs_instability_certificate.2.1,
    sm_higgs_instability_certificate.2.2.1,
    sm_higgs_instability_certificate.2.2.2.2.2.1,
    sm_higgs_instability_certificate.2.2.2.2.2.2.1⟩,
   sm_coupled_vs_gauge_only_t32.2.2.2,
   ⟨zero_yukawa_higgs_stays_positive.2.2.2.2.2.1,
    zero_yukawa_higgs_stays_positive.2.2.2.2.2.2⟩⟩

end EverythingIsALie.Foundations.Translators