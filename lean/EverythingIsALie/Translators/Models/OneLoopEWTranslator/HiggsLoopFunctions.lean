/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Likelihood.NumericalLayerCertificates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact 1-Loop Higgs–Gluon and Higgs–Photon Loop Functions (`A₀`, `A_{1/2}`, `A₁`)

Implements the textbook 1-loop Shifman–Vainshtein–Zakharov / Djouadi (*Phys. Rept.* **457**, 1
(2008), §2.2–2.3) Higgs loop form factors as explicit functions of `τ = m_H² / (4 m²)` for
spin-0 scalars (`loopA0`), spin-1/2 fermions (`loopAHalf`), and spin-1 gauge bosons (`loopA1`),
deriving `(κ_g, κ_γ)` directly from the particle spectrum and loop functions:

1. **Exact Below-Threshold & Above-Threshold Form Factors (`loopF_below`, `loopL`, `loopA0_re`,
   `loopA0_im`, `loopAHalf_re`, `loopAHalf_im`, `loopA1_re`):**
   proves exact algebraic equivalence with the standard formulas
   `A_0(τ) = (f(τ) - τ) / τ²`, `A_{1/2}(τ) = (2 / τ²)(τ + (τ - 1) f(τ))`, and
   `A_1(τ) = -(1 / τ²)(2 τ² + 3 τ + 3 (2 τ - 1) f(τ))` for `0 < τ ≤ 1`.
2. **Exact Heavy-Mass Limits (`τ → 0⁺`, `m → ∞`):**
   proves `loopA0_re → 1/3`, `loopAHalf_re → 4/3`, and `loopA1_re → -7`.
3. **Exact Light-Mass Decoupling (`τ → ∞`, `m → 0⁺`):**
   proves `loopAHalf_re → 0` and `loopAHalf_im → 0`, showing explicitly why light quarks decouple
   from `H → gg` and why any uniform heavy-fermion `κ_g` bound requires an explicit mass floor.
4. **Uniform Below-Threshold Bounds (`0 < τ ≤ 1`, `m ≥ m_H / 2`) & Derived `(κ_g, κ_γ)`:**
   proves `1/3 < loopA0_re τ` and `4/3 < loopAHalf_re τ ≤ (4 + 2 τ) / 3` for all `0 < τ ≤ 1`,
   derives `smGluonAmp ∈ (2/3, 72/100)` and `smPhotonAmp < -6` from the actual loop functions at
   PDG 2024 `(m_H, m_t, M_W)`, proves exact finite-mass cancellation of `loopA0_re` in the
   heavy-scalar correlation ratio `Δκ_γ / Δκ_g`, and proves `28/10 < kappaG_chiral4Gen mT' mB'`
   uniformly across ALL `mT' ≥ m_H / 2, mB' ≥ m_H / 2`.
-/

open Set Filter Topology EverythingIsALie.Likelihood

namespace EverythingIsALie.Translators.OneLoopEW

/-! ## 1. PDG 2024 Reference Masses and 1-Loop Form Factors `A₀`, `A_{1/2}`, `A₁` -/

/-- PDG 2024 Higgs boson and top quark masses (`m_H = 125.25 GeV`, `m_t = 172.70 GeV`). -/
def mhGeVPDG : ℚ := 12525 / 100
def mtGeVPDG : ℚ := 17270 / 100

/-- Dimensionless 1-loop mass-ratio variable `τ(m) = m_H² / (4 m²)`. Below threshold
`m ≥ m_H / 2` corresponds to `0 < τ ≤ 1`; light states `m < m_H / 2` have `τ > 1`. -/
noncomputable def tauOfMass (m : ℝ) : ℝ := (mhGeVPDG : ℝ) ^ 2 / (4 * m ^ 2)

/-- Below-threshold universal loop function `f(τ) = (arcsin √τ)²` (`0 < τ ≤ 1`). -/
noncomputable def loopF_below (τ : ℝ) : ℝ := (Real.arcsin (Real.sqrt τ)) ^ 2

/-- Above-threshold logarithmic parameter `L(τ) = log((1 + √(1 - τ⁻¹)) / (1 - √(1 - τ⁻¹)))` (`τ > 1`). -/
noncomputable def loopL (τ : ℝ) : ℝ :=
  Real.log ((1 + Real.sqrt (1 - τ⁻¹)) / (1 - Real.sqrt (1 - τ⁻¹)))

/-- Real part of the spin-0 scalar 1-loop form factor `A_0(τ)`. -/
noncomputable def loopA0_re (τ : ℝ) : ℝ :=
  if τ ≤ 1 then (loopF_below τ - τ) / τ ^ 2
  else (-(1 / 4 : ℝ) * (loopL τ ^ 2 - Real.pi ^ 2) - τ) / τ ^ 2

/-- Imaginary part of the spin-0 scalar 1-loop form factor `A_0(τ)` (vanishes for `τ ≤ 1`). -/
noncomputable def loopA0_im (τ : ℝ) : ℝ :=
  if τ ≤ 1 then 0 else (Real.pi * loopL τ / 2) / τ ^ 2

/-- Real part of the spin-1/2 fermion 1-loop form factor `A_{1/2}(τ) = 2 (1 + (τ - 1) A_0(τ))`. -/
noncomputable def loopAHalf_re (τ : ℝ) : ℝ := 2 * (1 + (τ - 1) * loopA0_re τ)

/-- Imaginary part of the spin-1/2 fermion 1-loop form factor `A_{1/2}(τ)`. -/
noncomputable def loopAHalf_im (τ : ℝ) : ℝ := 2 * (τ - 1) * loopA0_im τ

/-- Real part of the spin-1 gauge-boson 1-loop form factor `A_1(τ) = -(8 + 3 (2 τ - 1) A_0(τ))`. -/
noncomputable def loopA1_re (τ : ℝ) : ℝ := -(8 + 3 * (2 * τ - 1) * loopA0_re τ)

/-- Exact equivalence with the standard textbook SVZ/Djouadi expressions for `0 < τ ≤ 1`. -/
theorem loopFormFactors_below_eq {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) :
    loopA0_re τ = (loopF_below τ - τ) / τ ^ 2 ∧
    loopAHalf_re τ = (2 / τ ^ 2) * (τ + (τ - 1) * loopF_below τ) ∧
    loopA1_re τ = -(1 / τ ^ 2) * (2 * τ ^ 2 + 3 * τ + 3 * (2 * τ - 1) * loopF_below τ) ∧
    loopA0_im τ = 0 ∧ loopAHalf_im τ = 0 := by
  have hτ : τ ≠ 0 := h0.ne'
  refine ⟨if_pos h1, ?_, ?_, if_pos h1, by simp [loopAHalf_im, loopA0_im, h1]⟩
  · unfold loopAHalf_re loopA0_re; rw [if_pos h1]; field_simp [hτ]; ring
  · unfold loopA1_re loopA0_re; rw [if_pos h1]; field_simp [hτ]; ring

/-! ## 2. Exact Below-Threshold Analytic Bounds (`0 < τ ≤ 1`) -/

/-- Auxiliary polynomial-trigonometric residual `p(x) = 3 x² - 3 sin² x - sin⁴ x` satisfying
`p''(x) = 16 sin⁴ x` identically. -/
private noncomputable def auxP (x : ℝ) : ℝ := 3 * x ^ 2 - 3 * Real.sin x ^ 2 - Real.sin x ^ 4
private noncomputable def auxP' (x : ℝ) : ℝ :=
  6 * x - 6 * Real.sin x * Real.cos x - 4 * Real.sin x ^ 3 * Real.cos x

private lemma hasDerivAt_auxP (x : ℝ) : HasDerivAt auxP (auxP' x) x :=
  ((((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).congr_deriv (by push_cast; ring)).sub
    ((((Real.hasDerivAt_sin x).pow 2).const_mul (3 : ℝ)).congr_deriv (by push_cast; ring))).sub
    (((Real.hasDerivAt_sin x).pow 4).congr_deriv (by push_cast; ring))

private lemma hasDerivAt_auxP' (x : ℝ) : HasDerivAt auxP' (16 * Real.sin x ^ 4) x := by
  have h1 : HasDerivAt (fun u : ℝ => 6 * u) 6 x := by simpa using (hasDerivAt_id x).const_mul (6 : ℝ)
  have h2 := ((Real.hasDerivAt_sin x).const_mul (6 : ℝ)).mul (Real.hasDerivAt_cos x)
  have hpow : HasDerivAt (fun u : ℝ => 4 * Real.sin u ^ 3) (4 * (3 * Real.sin x ^ 2 * Real.cos x)) x :=
    (((Real.hasDerivAt_sin x).pow 3).const_mul (4 : ℝ)).congr_deriv (by push_cast; ring)
  have h3 := hpow.mul (Real.hasDerivAt_cos x)
  refine ((h1.sub h2).sub h3).congr_deriv ?_
  have hcc : Real.cos x * Real.cos x = 1 - Real.sin x ^ 2 := by rw [← sq]; linarith [Real.sin_sq_add_cos_sq x]
  symm
  calc 16 * Real.sin x ^ 4
      = 6 - (6 * (1 - Real.sin x ^ 2) + 6 * Real.sin x * (-Real.sin x)) -
          (4 * (3 * Real.sin x ^ 2) * (1 - Real.sin x ^ 2) + 4 * Real.sin x ^ 3 * (-Real.sin x)) := by ring
    _ = 6 - (6 * Real.cos x * Real.cos x + 6 * Real.sin x * (-Real.sin x)) -
          (4 * (3 * Real.sin x ^ 2 * Real.cos x) * Real.cos x + 4 * Real.sin x ^ 3 * (-Real.sin x)) := by
        rw [← hcc]; ring

private lemma auxP_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ Real.pi / 2) :
    0 < auxP x ∧ auxP x ≤ (8 / 15 : ℝ) * x ^ 6 := by
  have hP'_strict : StrictMonoOn auxP' (Icc (0 : ℝ) (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (fun u _ => (hasDerivAt_auxP' u).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [(hasDerivAt_auxP' u).deriv]; rw [interior_Icc] at hu
    have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    positivity
  have hP_strict : StrictMonoOn auxP (Icc (0 : ℝ) (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (fun u _ => (hasDerivAt_auxP u).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [(hasDerivAt_auxP u).deriv]; rw [interior_Icc] at hu
    simpa [auxP'] using hP'_strict ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
  have hpos : 0 < auxP x := by
    simpa [auxP] using hP_strict ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx0.le, hx1⟩ hx0
  let q' : ℝ → ℝ := fun u => (16 / 5 : ℝ) * u ^ 5 - auxP' u
  let q : ℝ → ℝ := fun u => (8 / 15 : ℝ) * u ^ 6 - auxP u
  have hq'_deriv : ∀ u, HasDerivAt q' (16 * u ^ 4 - 16 * Real.sin u ^ 4) u := fun u =>
    (((hasDerivAt_pow 5 u).const_mul (16 / 5 : ℝ)).congr_deriv (by push_cast; ring)).sub (hasDerivAt_auxP' u)
  have hq_deriv : ∀ u, HasDerivAt q (q' u) u := fun u =>
    (((hasDerivAt_pow 6 u).const_mul (8 / 15 : ℝ)).congr_deriv (by push_cast; ring)).sub (hasDerivAt_auxP u)
  have hq'_mono : MonotoneOn q' (Icc (0 : ℝ) (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun u _ => (hq'_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hq'_deriv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [(hq'_deriv u).deriv]; rw [interior_Icc] at hu
    have hpow : Real.sin u ^ 4 ≤ u ^ 4 :=
      pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.2, Real.pi_pos]))
        (Real.sin_le hu.1.le) 4
    linarith
  have hq_mono : MonotoneOn q (Icc (0 : ℝ) (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun u _ => (hq_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hq_deriv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [(hq_deriv u).deriv]; rw [interior_Icc] at hu
    simpa [q', auxP'] using hq'_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hu.1.le, hu.2.le⟩ hu.1.le
  have hq_le : 0 ≤ q x := by simpa [q, auxP] using hq_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx0.le, hx1⟩ hx0.le
  exact ⟨hpos, by linarith [show q x = (8 / 15 : ℝ) * x ^ 6 - auxP x from rfl]⟩

/-- **Strict Lower Bound and Exact Asymptotic Envelope for `loopA0_re` on `(0, 1]`:**
`1/3 < loopA0_re τ ≤ 1/3 + (8/45) (arcsin √τ)⁶ / τ²` for all `0 < τ ≤ 1`. -/
theorem loopA0_re_bounds {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) :
    1 / 3 < loopA0_re τ ∧ loopA0_re τ ≤ 1 / 3 + (8 / 45 : ℝ) * (Real.arcsin (Real.sqrt τ)) ^ 6 / τ ^ 2 := by
  set x : ℝ := Real.arcsin (Real.sqrt τ)
  have hs0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr h0
  have hs1 : Real.sqrt τ ≤ 1 := by rw [Real.sqrt_le_one]; exact h1
  have hsin : Real.sin x = Real.sqrt τ := Real.sin_arcsin (by linarith) hs1
  have hsin2 : Real.sin x ^ 2 = τ := by rw [hsin, Real.sq_sqrt h0.le]
  have hx0 : 0 < x := Real.arcsin_pos.mpr hs0
  have hx1 : x ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  obtain ⟨hp_pos, hp_le⟩ := auxP_bounds hx0 hx1
  have hA0 : loopA0_re τ = 1 / 3 + auxP x / (3 * τ ^ 2) := by
    unfold loopA0_re; rw [if_pos h1]
    unfold loopF_below auxP
    rw [show Real.arcsin (Real.sqrt τ) = x from rfl, hsin2,
      show Real.sin x ^ 4 = (Real.sin x ^ 2) ^ 2 by ring, hsin2]
    field_simp [h0.ne']; ring
  rw [hA0]
  have hden : 0 < 3 * τ ^ 2 := by positivity
  constructor
  · linarith [div_pos hp_pos hden]
  · have hdiv : auxP x / (3 * τ ^ 2) ≤ ((8 / 15 : ℝ) * x ^ 6) / (3 * τ ^ 2) :=
      div_le_div_of_nonneg_right hp_le hden.le
    have heq : ((8 / 15 : ℝ) * x ^ 6) / (3 * τ ^ 2) = (8 / 45 : ℝ) * x ^ 6 / τ ^ 2 := by ring
    linarith

/-- Auxiliary function `h(x) = sin² x / cos² x + 2 sin² x - 3 x²` on `[0, π/2)`, with
`h''(x) = sin⁴ x (14 - 8 sin² x) / cos⁴ x > 0`. -/
private noncomputable def auxH (x : ℝ) : ℝ :=
  Real.sin x ^ 2 / Real.cos x ^ 2 + 2 * Real.sin x ^ 2 - 3 * x ^ 2
private noncomputable def auxH' (x : ℝ) : ℝ :=
  2 * Real.sin x / Real.cos x ^ 3 + 4 * Real.sin x * Real.cos x - 6 * x

private lemma hasDerivAt_auxH {x : ℝ} (hc : Real.cos x ≠ 0) : HasDerivAt auxH (auxH' x) x := by
  have hnum : HasDerivAt (fun u : ℝ => Real.sin u ^ 2) (2 * Real.sin x * Real.cos x) x :=
    ((Real.hasDerivAt_sin x).pow 2).congr_deriv (by push_cast; ring)
  have hden : HasDerivAt (fun u : ℝ => Real.cos u ^ 2) (-2 * Real.cos x * Real.sin x) x :=
    ((Real.hasDerivAt_cos x).pow 2).congr_deriv (by push_cast; ring)
  have hq : HasDerivAt (fun u : ℝ => Real.sin u ^ 2 / Real.cos u ^ 2)
      (2 * Real.sin x / Real.cos x ^ 3) x := by
    refine (hnum.div hden (pow_ne_zero 2 hc)).congr_deriv ?_
    have hcs := Real.sin_sq_add_cos_sq x
    field_simp [hc]
    rw [show Real.cos x ^ 2 - -Real.sin x ^ 2 = 1 by linarith [hcs]]; ring
  have h2 : HasDerivAt (fun u : ℝ => 2 * Real.sin u ^ 2) (4 * Real.sin x * Real.cos x) x :=
    (hnum.const_mul (2 : ℝ)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun u : ℝ => 3 * u ^ 2) (6 * x) x :=
    ((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).congr_deriv (by push_cast; ring)
  exact (hq.add h2).sub h3

private lemma hasDerivAt_auxH' {x : ℝ} (hc : Real.cos x ≠ 0) :
    HasDerivAt auxH' (Real.sin x ^ 4 * (14 - 8 * Real.sin x ^ 2) / Real.cos x ^ 4) x := by
  have h1num : HasDerivAt (fun u : ℝ => 2 * Real.sin u) (2 * Real.cos x) x :=
    (Real.hasDerivAt_sin x).const_mul 2
  have h1den : HasDerivAt (fun u : ℝ => Real.cos u ^ 3) (-3 * Real.cos x ^ 2 * Real.sin x) x :=
    ((Real.hasDerivAt_cos x).pow 3).congr_deriv (by push_cast; ring)
  have h1 := h1num.div h1den (pow_ne_zero 3 hc)
  have h2 : HasDerivAt (fun u : ℝ => 4 * Real.sin u * Real.cos u)
      (4 * Real.cos x * Real.cos x + 4 * Real.sin x * (-Real.sin x)) x :=
    ((Real.hasDerivAt_sin x).const_mul (4 : ℝ)).mul (Real.hasDerivAt_cos x)
  have h3 : HasDerivAt (fun u : ℝ => 6 * u) 6 x := by
    simpa using (hasDerivAt_id x).const_mul (6 : ℝ)
  have htot := (h1.add h2).sub h3
  refine htot.congr_deriv ?_
  have hcs : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have h4 : Real.cos x ^ 4 = (1 - Real.sin x ^ 2) ^ 2 := by
    rw [show Real.cos x ^ 4 = (Real.cos x ^ 2) ^ 2 by ring, hcs]
  field_simp [hc]
  rw [hcs, h4]; ring

/-- **Exact Below-Threshold Bounds on `loopAHalf_re` (`0 < τ ≤ 1`, i.e. `m ≥ m_H / 2`):**
`4/3 < loopAHalf_re τ ≤ (4 + 2 τ) / 3` for every `0 < τ ≤ 1`, with `loopAHalf_re 1 = 2`. -/
theorem loopAHalf_re_bounds {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) :
    4 / 3 < loopAHalf_re τ ∧ loopAHalf_re τ ≤ (4 + 2 * τ) / 3 := by
  have hA0 := (loopA0_re_bounds h0 h1).1
  have hupper : loopAHalf_re τ ≤ (4 + 2 * τ) / 3 := by
    unfold loopAHalf_re
    have hnonpos : τ - 1 ≤ 0 := by linarith
    have hmul : (τ - 1) * loopA0_re τ ≤ (τ - 1) * (1 / 3) :=
      mul_le_mul_of_nonpos_left hA0.le hnonpos
    linarith
  refine ⟨?_, hupper⟩
  rcases eq_or_lt_of_le h1 with rfl | hlt1
  · unfold loopAHalf_re; norm_num
  · set x : ℝ := Real.arcsin (Real.sqrt τ)
    have hs0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr h0
    have hs1 : Real.sqrt τ < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
    have hsin : Real.sin x = Real.sqrt τ := Real.sin_arcsin (by linarith) hs1.le
    have hsin2 : Real.sin x ^ 2 = τ := by rw [hsin, Real.sq_sqrt h0.le]
    have hx0 : 0 < x := Real.arcsin_pos.mpr hs0
    have hx1 : x < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hs1
    have hcos_pos : ∀ u ∈ Ico (0 : ℝ) (Real.pi / 2), 0 < Real.cos u := fun u hu =>
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    have hH'_strict : StrictMonoOn auxH' (Ico (0 : ℝ) (Real.pi / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.pi / 2))
        (fun u hu => (hasDerivAt_auxH' (hcos_pos u hu).ne').continuousAt.continuousWithinAt)
        fun u hu => ?_
      rw [interior_Ico] at hu
      have hcu := hcos_pos u ⟨hu.1.le, hu.2⟩
      rw [(hasDerivAt_auxH' hcu.ne').deriv]
      have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      have hsle : Real.sin u ^ 2 ≤ 1 := Real.sin_sq_le_one u
      have hfac : 0 < 14 - 8 * Real.sin u ^ 2 := by linarith
      positivity
    have hH_strict : StrictMonoOn auxH (Ico (0 : ℝ) (Real.pi / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.pi / 2))
        (fun u hu => (hasDerivAt_auxH (hcos_pos u hu).ne').continuousAt.continuousWithinAt)
        fun u hu => ?_
      rw [interior_Ico] at hu
      have hcu := hcos_pos u ⟨hu.1.le, hu.2⟩
      rw [(hasDerivAt_auxH hcu.ne').deriv]
      have hlt := hH'_strict ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hu.1.le, hu.2⟩ hu.1
      have h0' : auxH' 0 = 0 := by simp [auxH']
      rwa [h0'] at hlt
    have hH_pos : 0 < auxH x := by
      have hlt := hH_strict ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx0.le, hx1⟩ hx0
      have h0h : auxH 0 = 0 := by simp [auxH]
      rwa [h0h] at hlt
    have hcx : 0 < Real.cos x := hcos_pos x ⟨hx0.le, hx1⟩
    have hcos2 : Real.cos x ^ 2 = 1 - τ := by linarith [Real.sin_sq_add_cos_sq x, hsin2]
    have hmul := mul_pos hH_pos (sq_pos_of_pos hcx)
    have hrew : auxH x * Real.cos x ^ 2 = 3 * (τ + (τ - 1) * loopF_below τ) - 2 * τ ^ 2 := by
      unfold auxH loopF_below
      rw [show Real.arcsin (Real.sqrt τ) = x from rfl]
      field_simp [hcx.ne']
      nlinarith [hsin2, hcos2]
    rw [hrew] at hmul
    rw [(loopFormFactors_below_eq h0 h1).2.1]
    have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos h0
    have hdiv : (4 / 3 : ℝ) < (2 / τ ^ 2) * (τ + (τ - 1) * loopF_below τ) := by
      rw [show (2 / τ ^ 2) * (τ + (τ - 1) * loopF_below τ) =
        (2 * (τ + (τ - 1) * loopF_below τ)) / τ ^ 2 by ring, lt_div_iff₀ hτ2]
      linarith
    exact hdiv

/-! ## 3. Exact Heavy-Mass (`τ → 0⁺`) and Light-Mass (`τ → ∞`) Limits -/

/-- **Heavy-Mass Low-Energy Limits (`τ → 0⁺`, `m → ∞`):**
`A_0(τ) → 1/3`, `A_{1/2}(τ) → 4/3`, and `A_1(τ) → -7` (Shifman–Vainshtein–Zakharov 1979). -/
theorem loopFormFactors_heavy_limits :
    Tendsto loopA0_re (𝓝[>] 0) (𝓝 (1 / 3)) ∧
    Tendsto loopAHalf_re (𝓝[>] 0) (𝓝 (4 / 3)) ∧
    Tendsto loopA1_re (𝓝[>] 0) (𝓝 (-7)) := by
  have hA0 : Tendsto loopA0_re (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have hsin_slope : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
      have hd := Real.hasDerivAt_sin 0
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd
      simpa [slope, Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using hd
    have hsin_right : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[>] 0) (𝓝 1) :=
      hsin_slope.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)
    have hx_tend : Tendsto (fun τ : ℝ => Real.arcsin (Real.sqrt τ)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun τ : ℝ => Real.arcsin (Real.sqrt τ)) :=
          Real.continuous_arcsin.comp Real.continuous_sqrt
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        exact Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hτ)
    have hratio : Tendsto (fun τ : ℝ => Real.sqrt τ / Real.arcsin (Real.sqrt τ)) (𝓝[>] 0) (𝓝 1) := by
      have hcomp := hsin_right.comp hx_tend
      refine hcomp.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ ⟨h0, h1⟩
      simp only [Function.comp_apply]
      rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg τ]) (Real.sqrt_le_one.mpr h1.le)]
    have hx_zero : Tendsto (fun τ : ℝ => Real.arcsin (Real.sqrt τ)) (𝓝[>] 0) (𝓝 0) :=
      hx_tend.mono_right nhdsWithin_le_nhds
    have hupper : Tendsto (fun τ : ℝ =>
        (1 / 3 : ℝ) + (8 / 45 : ℝ) * (Real.arcsin (Real.sqrt τ)) ^ 2 *
          (Real.sqrt τ / Real.arcsin (Real.sqrt τ))⁻¹ ^ 4) (𝓝[>] 0) (𝓝 (1 / 3)) := by
      have h1 : Tendsto (fun τ : ℝ => (Real.arcsin (Real.sqrt τ)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using hx_zero.pow 2
      have h2 : Tendsto (fun τ : ℝ => (Real.sqrt τ / Real.arcsin (Real.sqrt τ))⁻¹ ^ 4)
          (𝓝[>] 0) (𝓝 1) := by
        simpa using (hratio.inv₀ one_ne_zero).pow 4
      have h3 := (h1.const_mul (8 / 45 : ℝ)).mul h2
      simpa using h3.const_add (1 / 3 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ ⟨h0, h1⟩
      exact (loopA0_re_bounds h0 h1.le).1.le
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ ⟨h0, h1⟩
      have hle := (loopA0_re_bounds h0 h1.le).2
      have hrew : (8 / 45 : ℝ) * (Real.arcsin (Real.sqrt τ)) ^ 6 / τ ^ 2 =
          (8 / 45 : ℝ) * (Real.arcsin (Real.sqrt τ)) ^ 2 * (Real.sqrt τ / Real.arcsin (Real.sqrt τ))⁻¹ ^ 4 := by
        have hxne : Real.arcsin (Real.sqrt τ) ≠ 0 := (Real.arcsin_pos.mpr (Real.sqrt_pos.mpr h0)).ne'
        have hsq : Real.sqrt τ ^ 4 = τ ^ 2 := by
          rw [show Real.sqrt τ ^ 4 = (Real.sqrt τ ^ 2) ^ 2 by ring, Real.sq_sqrt h0.le]
        rw [inv_div, div_pow, hsq]; field_simp [hxne, h0.ne']
      linarith
  have hId : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨hA0, ?_, ?_⟩
  · have h := ((hId.sub_const 1).mul hA0).const_add 1 |>.const_mul 2
    have hval : (2 : ℝ) * (1 + (0 - 1) * (1 / 3)) = 4 / 3 := by norm_num
    rw [hval] at h; exact h
  · have h := (((hId.const_mul 2).sub_const 1).mul hA0 |>.const_mul 3 |>.const_add 8).neg
    have hval : -((8 : ℝ) + 3 * ((2 * 0 - 1) * (1 / 3))) = -7 := by norm_num
    rw [hval] at h
    exact h.congr fun τ => by unfold loopA1_re; ring

/-- **Light-Fermion Decoupling Theorem (`τ → ∞`, i.e., `m → 0⁺`):**
both real and imaginary parts of `A_{1/2}(τ)` tend to `0` as `τ → ∞`, showing why light quarks
decouple from `H → gg` and why any uniform chiral-quark `κ_g` exclusion requires an explicit mass floor. -/
theorem loopAHalf_light_decoupling :
    Tendsto loopAHalf_re atTop (𝓝 0) ∧ Tendsto loopAHalf_im atTop (𝓝 0) := by
  have hL_bounds : ∀ τ : ℝ, 1 < τ → 0 ≤ loopL τ ∧ loopL τ ≤ 4 * (4 * τ) ^ (1 / 4 : ℝ) := by
    intro τ hτ
    have hτ0 : 0 < τ := by linarith
    have h1m : 0 < 1 - τ⁻¹ := by
      have : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ; linarith
    set s : ℝ := Real.sqrt (1 - τ⁻¹)
    have hs0 : 0 < s := Real.sqrt_pos.mpr h1m
    have hs1 : s < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; have : 0 < τ⁻¹ := inv_pos.mpr hτ0; linarith
    have hnum_ge : 1 ≤ (1 + s) / (1 - s) := by
      rw [one_le_div (by linarith)]; linarith
    have hrat : (1 + s) / (1 - s) = τ * (1 + s) ^ 2 := by
      have hs2 : 1 - s ^ 2 = τ⁻¹ := by rw [Real.sq_sqrt h1m.le]; ring
      have h1ms : 1 - s ≠ 0 := by linarith
      have hprod : (1 + s) * (1 - s) = τ⁻¹ := by nlinarith [hs2]
      have hmul1 : (1 + s) * (1 - s) * τ = 1 := by
        rw [hprod, inv_mul_cancel₀ hτ0.ne']
      rw [div_eq_iff h1ms]
      calc 1 + s = (1 + s) * ((1 + s) * (1 - s) * τ) := by rw [hmul1, mul_one]
        _ = τ * (1 + s) ^ 2 * (1 - s) := by ring
    have hle4 : (1 + s) / (1 - s) ≤ 4 * τ := by
      rw [hrat]
      have hsq4 : (1 + s) ^ 2 ≤ 4 := by nlinarith [hs1, hs0]
      linarith [mul_le_mul_of_nonneg_left hsq4 hτ0.le]
    have hlog_le : Real.log (4 * τ) ≤ 4 * (4 * τ) ^ (1 / 4 : ℝ) := by
      have hu : 0 < 4 * τ := by linarith
      have hrp : 0 < (4 * τ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu _
      have h1 := Real.log_le_sub_one_of_pos hrp
      rw [Real.log_rpow hu] at h1
      linarith
    exact ⟨Real.log_nonneg hnum_ge,
      (Real.log_le_log (by linarith) hle4).trans hlog_le⟩
  have hinv_tend : Tendsto (fun τ : ℝ => τ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hrpow_half : Tendsto (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hrpow_34 : Tendsto (fun τ : ℝ => τ ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  constructor
  · have habs : Tendsto (fun τ : ℝ => |loopAHalf_re τ|) atTop (𝓝 0) := by
      have hbound : Tendsto (fun τ : ℝ =>
          (2 + Real.pi ^ 2 / 2) * τ⁻¹ + 16 * τ ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa using (hinv_tend.const_mul (2 + Real.pi ^ 2 / 2)).add (hrpow_half.const_mul 16)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Eventually.of_forall fun _ => abs_nonneg _) ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ
      have hnotle : ¬ τ ≤ 1 := not_le.mpr hτ
      have hτ0 : 0 < τ := by linarith
      obtain ⟨hL0, hLhi⟩ := hL_bounds τ hτ
      have hrew : loopAHalf_re τ =
          2 / τ - ((τ - 1) / (2 * τ ^ 2)) * (loopL τ ^ 2 - Real.pi ^ 2) := by
        unfold loopAHalf_re loopA0_re; rw [if_neg hnotle]; field_simp [hτ0.ne']; ring
      rw [hrew]
      have hfac_nonneg : 0 ≤ (τ - 1) / (2 * τ ^ 2) := by positivity
      have hfac_le : (τ - 1) / (2 * τ ^ 2) ≤ 1 / (2 * τ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hLsq : loopL τ ^ 2 ≤ 32 * τ ^ (1 / 2 : ℝ) := by
        have h1 : loopL τ ^ 2 ≤ (4 * (4 * τ) ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hL0 hLhi 2
        have h2 : (4 * (4 * τ) ^ (1 / 4 : ℝ)) ^ 2 = 32 * τ ^ (1 / 2 : ℝ) := by
          rw [mul_pow, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hτ0.le, mul_pow]
          have h4 : ((4 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
            rw [show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
              show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          have ht : (τ ^ (1 / 4 : ℝ)) ^ 2 = τ ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]; norm_num
          rw [h4, ht]; ring
        linarith
      have hterm1 : |2 / τ - ((τ - 1) / (2 * τ ^ 2)) * (loopL τ ^ 2 - Real.pi ^ 2)| ≤
          2 / τ + ((τ - 1) / (2 * τ ^ 2)) * (loopL τ ^ 2 + Real.pi ^ 2) := by
        have h2t : 0 ≤ 2 / τ := by positivity
        have hfl : 0 ≤ ((τ - 1) / (2 * τ ^ 2)) * loopL τ ^ 2 := mul_nonneg hfac_nonneg (sq_nonneg _)
        have hfp : 0 ≤ ((τ - 1) / (2 * τ ^ 2)) * Real.pi ^ 2 := mul_nonneg hfac_nonneg (sq_nonneg _)
        rw [abs_le]; constructor <;> linarith
      have hterm2 : ((τ - 1) / (2 * τ ^ 2)) * (loopL τ ^ 2 + Real.pi ^ 2) ≤
          (1 / (2 * τ)) * (32 * τ ^ (1 / 2 : ℝ) + Real.pi ^ 2) := by
        refine mul_le_mul hfac_le (by linarith) (by positivity) (by positivity)
      have hsimp : (1 / (2 * τ)) * (32 * τ ^ (1 / 2 : ℝ) + Real.pi ^ 2) =
          16 * τ ^ (-(1 / 2 : ℝ)) + (Real.pi ^ 2 / 2) * τ⁻¹ := by
        have hdiv : τ ^ (1 / 2 : ℝ) / τ = τ ^ (-(1 / 2 : ℝ)) := by
          rw [show τ ^ (1 / 2 : ℝ) / τ = τ ^ (1 / 2 : ℝ) / τ ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_sub hτ0]; norm_num
        calc (1 / (2 * τ)) * (32 * τ ^ (1 / 2 : ℝ) + Real.pi ^ 2)
            = 16 * (τ ^ (1 / 2 : ℝ) / τ) + (Real.pi ^ 2 / 2) * τ⁻¹ := by field_simp [hτ0.ne']; ring
          _ = 16 * τ ^ (-(1 / 2 : ℝ)) + (Real.pi ^ 2 / 2) * τ⁻¹ := by rw [hdiv]
      have h2inv : 2 / τ = 2 * τ⁻¹ := by ring
      linarith
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  · have habs : Tendsto (fun τ : ℝ => |loopAHalf_im τ|) atTop (𝓝 0) := by
      have hbound : Tendsto (fun τ : ℝ => (4 * Real.pi * (4 : ℝ) ^ (1 / 4 : ℝ)) * τ ^ (-(3 / 4 : ℝ)))
          atTop (𝓝 0) := by
        simpa using hrpow_34.const_mul (4 * Real.pi * (4 : ℝ) ^ (1 / 4 : ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Eventually.of_forall fun _ => abs_nonneg _) ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ
      have hnotle : ¬ τ ≤ 1 := not_le.mpr hτ
      have hτ0 : 0 < τ := by linarith
      obtain ⟨hL0, hLhi⟩ := hL_bounds τ hτ
      have hrew : loopAHalf_im τ = Real.pi * ((τ - 1) / τ ^ 2) * loopL τ := by
        unfold loopAHalf_im loopA0_im; rw [if_neg hnotle]; ring
      rw [hrew, abs_of_nonneg (by have := Real.pi_pos; positivity)]
      have hfac : (τ - 1) / τ ^ 2 ≤ 1 / τ := by
        rw [div_le_div_iff₀ (by positivity) hτ0]; nlinarith
      have h1 : Real.pi * ((τ - 1) / τ ^ 2) * loopL τ ≤
          Real.pi * (1 / τ) * (4 * (4 * τ) ^ (1 / 4 : ℝ)) := by
        have hpi := Real.pi_pos
        have hstep1 : Real.pi * ((τ - 1) / τ ^ 2) ≤ Real.pi * (1 / τ) :=
          mul_le_mul_of_nonneg_left hfac hpi.le
        exact mul_le_mul hstep1 hLhi hL0 (by positivity)
      have h2 : Real.pi * (1 / τ) * (4 * (4 * τ) ^ (1 / 4 : ℝ)) =
          (4 * Real.pi * (4 : ℝ) ^ (1 / 4 : ℝ)) * τ ^ (-(3 / 4 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hτ0.le]
        have hdiv : τ ^ (1 / 4 : ℝ) / τ = τ ^ (-(3 / 4 : ℝ)) := by
          rw [show τ ^ (1 / 4 : ℝ) / τ = τ ^ (1 / 4 : ℝ) / τ ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_sub hτ0]; norm_num
        calc Real.pi * (1 / τ) * (4 * ((4 : ℝ) ^ (1 / 4 : ℝ) * τ ^ (1 / 4 : ℝ)))
            = (4 * Real.pi * (4 : ℝ) ^ (1 / 4 : ℝ)) * (τ ^ (1 / 4 : ℝ) / τ) := by
              field_simp [hτ0.ne']
          _ = (4 * Real.pi * (4 : ℝ) ^ (1 / 4 : ℝ)) * τ ^ (-(3 / 4 : ℝ)) := by rw [hdiv]
      linarith
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

/-! ## 4. Derived SM Amplitudes and Spectrum-Driven `(κ_g, κ_γ)` Modifiers -/

/-- SM 1-loop gluon-fusion amplitude `A_g^{SM} = T(3) · A_{1/2}(τ_t)` evaluated directly from
`loopAHalf_re` at PDG 2024 `(m_H, m_t)`. -/
noncomputable def smGluonAmp : ℝ :=
  (1 / 2 : ℝ) * loopAHalf_re (tauOfMass (mtGeVPDG : ℝ))

/-- SM 1-loop diphoton amplitude `A_γ^{SM} = A_1(τ_W) + N_c Q_t² A_{1/2}(τ_t)` evaluated directly
from `loopA1_re` and `loopAHalf_re` at PDG 2024 `(m_H, M_W, m_t)`. -/
noncomputable def smPhotonAmp : ℝ :=
  loopA1_re (tauOfMass (mwGeVPDG : ℝ)) +
    3 * (2 / 3 : ℝ) ^ 2 * loopAHalf_re (tauOfMass (mtGeVPDG : ℝ))

/-- Rigorous certified bounds on `smGluonAmp` (`∈ (2/3, 72/100)`) and `smPhotonAmp` (`< -6`),
derived directly from `loopA0_re_bounds` and `loopAHalf_re_bounds`. -/
theorem smLoopAmps_certified_bounds :
    (2 / 3 : ℝ) < smGluonAmp ∧ smGluonAmp < 72 / 100 ∧ smPhotonAmp < -6 := by
  have hτt0 : 0 < tauOfMass (mtGeVPDG : ℝ) := by unfold tauOfMass mhGeVPDG mtGeVPDG; positivity
  have hτt1 : tauOfMass (mtGeVPDG : ℝ) < 14 / 100 := by unfold tauOfMass mhGeVPDG mtGeVPDG; norm_num
  have hτw0 : 0 < tauOfMass (mwGeVPDG : ℝ) := by unfold tauOfMass mhGeVPDG mwGeVPDG; positivity
  have hτw_lo : 1 / 2 < tauOfMass (mwGeVPDG : ℝ) := by unfold tauOfMass mhGeVPDG mwGeVPDG; norm_num
  have hτw1 : tauOfMass (mwGeVPDG : ℝ) ≤ 1 := by unfold tauOfMass mhGeVPDG mwGeVPDG; norm_num
  obtain ⟨ht_lo, ht_hi⟩ := loopAHalf_re_bounds hτt0 (by linarith)
  have hAw := (loopA0_re_bounds hτw0 hτw1).1
  have hA1 : loopA1_re (tauOfMass (mwGeVPDG : ℝ)) < -8 := by
    unfold loopA1_re
    have hpos : 0 < 3 * (2 * tauOfMass (mwGeVPDG : ℝ) - 1) * loopA0_re (tauOfMass (mwGeVPDG : ℝ)) := by
      have : 0 < 2 * tauOfMass (mwGeVPDG : ℝ) - 1 := by linarith
      positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold smGluonAmp; linarith
  · unfold smGluonAmp; linarith
  · unfold smPhotonAmp; linarith

/-- Effective scalar Higgs-portal coupling ratio `x_S = λ_{HS} v² / (2 m_S²)`. -/
noncomputable def effPortalDial (lamHS mS : ℝ) : ℝ :=
  lamHS * (ewVevGeV : ℝ) ^ 2 / (2 * mS ^ 2)

/-- 1-loop BSM scalar shift `Δκ_g` derived directly from `loopA0_re (tauOfMass mS)` and `smGluonAmp`. -/
noncomputable def deltaKappaG_scalarLoop (effDynkin3 mS lamHS : ℝ) : ℝ :=
  (effDynkin3 * loopA0_re (tauOfMass mS) * effPortalDial lamHS mS) / smGluonAmp

/-- 1-loop BSM scalar shift `Δκ_γ` derived directly from `loopA0_re (tauOfMass mS)` and `smPhotonAmp`. -/
noncomputable def deltaKappaGamma_scalarLoop (dimSU3 effSumQ2 mS lamHS : ℝ) : ℝ :=
  (dimSU3 * effSumQ2 * loopA0_re (tauOfMass mS) * effPortalDial lamHS mS) / smPhotonAmp

/-- **Exact Finite-Mass Group-Theory Correlation Ratio Theorem:** for ANY colored scalar multiplet
above threshold (`m_S ≥ m_H / 2`) with `effDynkin3 ≠ 0` and `λ_{HS} ≠ 0`, the finite-mass loop
function `loopA0_re (tauOfMass mS)` cancels identically between `Δκ_γ` and `Δκ_g`, leaving a
pure parameter-free group-theory ratio fixed solely by `(N_c ∑ Q²) / T(r₃)`. -/
theorem scalarLoop_kappaGamma_to_kappaG_ratio {dimSU3 effDynkin3 effSumQ2 mS lamHS : ℝ}
    (hm : (mhGeVPDG : ℝ) / 2 ≤ mS) (ht : effDynkin3 ≠ 0) (hlam : lamHS ≠ 0) :
    deltaKappaGamma_scalarLoop dimSU3 effSumQ2 mS lamHS /
      deltaKappaG_scalarLoop effDynkin3 mS lamHS =
      (smGluonAmp / smPhotonAmp) * ((dimSU3 * effSumQ2) / effDynkin3) := by
  have hm0 : 0 < mS := by unfold mhGeVPDG at hm; linarith
  have hτ0 : 0 < tauOfMass mS := by unfold tauOfMass mhGeVPDG; positivity
  have hτ1 : tauOfMass mS ≤ 1 := by
    unfold tauOfMass
    rw [div_le_one (by positivity)]
    have h2m : (mhGeVPDG : ℝ) ≤ 2 * mS := by linarith
    have hmh0 : (0 : ℝ) ≤ (mhGeVPDG : ℝ) := by unfold mhGeVPDG; positivity
    nlinarith
  have hA0_ne : loopA0_re (tauOfMass mS) ≠ 0 := by linarith [(loopA0_re_bounds hτ0 hτ1).1]
  have hx_ne : effPortalDial lamHS mS ≠ 0 := by
    unfold effPortalDial ewVevGeV
    exact div_ne_zero (mul_ne_zero hlam (by norm_num)) (by positivity)
  have hg_ne : smGluonAmp ≠ 0 := by linarith [smLoopAmps_certified_bounds.1]
  have hgam_ne : smPhotonAmp ≠ 0 := by linarith [smLoopAmps_certified_bounds.2.2]
  unfold deltaKappaGamma_scalarLoop deltaKappaG_scalarLoop
  field_simp [hA0_ne, hx_ne, hg_ne, hgam_ne, ht]

/-- Derived 1-loop gluon-fusion modifier `κ_g(m_{t'}, m_{b'})` for a chiral 4th-generation quark
doublet computed directly from `loopAHalf_re` (never hardcoded to `3`). -/
noncomputable def kappaG_chiral4Gen (mT' mB' : ℝ) : ℝ :=
  (smGluonAmp + (1 / 2 : ℝ) * loopAHalf_re (tauOfMass mT') +
    (1 / 2 : ℝ) * loopAHalf_re (tauOfMass mB')) / smGluonAmp

/-- **Uniform Above-Threshold Chiral 4th-Generation `κ_g` Lower Bound (Derived from `loopAHalf_re`):**
for EVERY free quark mass pair `(m_{t'}, m_{b'})` with `m_{t'} ≥ m_H / 2` and `m_{b'} ≥ m_H / 2`,
the actual 1-loop amplitude yields `κ_g(m_{t'}, m_{b'}) > 2.85`, while in the heavy-mass limit
`m_{t'}, m_{b'} → ∞` it converges to `1 + (4/3) / smGluonAmp` (`≈ 2.94`, approaching `3` in the
heavy-top limit `smGluonAmp → 2/3`). -/
theorem kappaG_chiral4Gen_uniform_lower_bound {mT' mB' : ℝ}
    (hT : (mhGeVPDG : ℝ) / 2 ≤ mT') (hB : (mhGeVPDG : ℝ) / 2 ≤ mB') :
    (285 / 100 : ℝ) < kappaG_chiral4Gen mT' mB' := by
  have hτ_le : ∀ m : ℝ, (mhGeVPDG : ℝ) / 2 ≤ m → 0 < tauOfMass m ∧ tauOfMass m ≤ 1 := fun m hm => by
    have hm0 : 0 < m := by unfold mhGeVPDG at hm; linarith
    refine ⟨by unfold tauOfMass mhGeVPDG; positivity, ?_⟩
    unfold tauOfMass; rw [div_le_one (by positivity)]
    have hmh0 : (0 : ℝ) ≤ (mhGeVPDG : ℝ) := by unfold mhGeVPDG; positivity
    nlinarith
  obtain ⟨hτT0, hτT1⟩ := hτ_le mT' hT
  obtain ⟨hτB0, hτB1⟩ := hτ_le mB' hB
  have hAT := (loopAHalf_re_bounds hτT0 hτT1).1
  have hAB := (loopAHalf_re_bounds hτB0 hτB1).1
  obtain ⟨hg_lo, hg_hi, _⟩ := smLoopAmps_certified_bounds
  have hg_pos : 0 < smGluonAmp := by linarith
  unfold kappaG_chiral4Gen
  rw [lt_div_iff₀ hg_pos]
  linarith

end EverythingIsALie.Translators.OneLoopEW
