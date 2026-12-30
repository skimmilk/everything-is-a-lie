/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DGinibre

/-!
# Unified 4D `U(1)` Charge-`q` Gauge–Higgs Lattice Model (`q ≥ 1`)

Constructs the unified 4D compact `U(1)` Villain gauge theory coupled to a unit-modulus charge-`q`
Higgs field (`q ≥ 1`, `[NeZero q]`) on an arbitrary finite free-boundary 4D cubical box `Λ_L`:

- Gauge field `A : BoxConfig4D L := BoxCell L 1 → U1` with normalized Villain plaquette weight
  `hatVillainR β ((d₁ A)_p)` (`√(2π β) * villainWeightU1 β u` for `β > 0`, `1` for `β = 0`),
- Unit-modulus Higgs field `φ : BoxHiggsConfig4D L := BoxCell L 0 → U1` with charge-`q` link weight
  `higgsLinkWeight q κ (A_e + (d₀ φ)_e) := exp(κ cos(q · (A_e + (d₀ φ)_e)))`.

Proves:
1. **Exact Local `U(1)` Gauge Invariance & Unitary Gauge Fixing (`∀ q ≥ 1`):**
   `u1ChargeQFullWeight_gaugeAct`, `u1ChargeQFullZ_eq_unitaryZ`, and
   `u1ChargeQFullWilsonExpect_eq_unitary` for every conserved current `d₀* J = 0`.
2. **Exact `ℤ_q` 1-Form Center Symmetry (`∀ q ≥ 1`, nontrivial for `q ≥ 2`):**
   For every flat `η : BCochain (ZMod q) L 1` (`d₁ η = 0`), `oneFormShift L q η` leaves the full
   gauge–Higgs Boltzmann weight invariant for ALL `β, κ`, while multiplying `W_{r, J}(A)` by the
   exact `ℤ_q` phase `∏_e znChar q (r * J e) (η e)`. Concrete nontrivial witness for every `q ≥ 2`.
3. **Exact `κ = 0` Pure `U(1)` Reduction & Exact `β = 0` Unitary-Gauge Factorization:**
   At `κ = 0` (`β > 0`), expectations equal `boxVillainWilsonExpect L β r J`.
   At `β = 0`, `Z_unitary(L, q, 0, κ) = (z1HiggsR κ)^|E|`, and for `q = 1, r = 1` every `±1`-valued
   loop current satisfies `Re⟨W_{1, J}⟩_{L, 1, 0, κ} = (i1HiggsR κ / z1HiggsR κ)^|supp J|` with
   `0 < i1HiggsR κ < z1HiggsR κ` for all `κ > 0`.
-/

namespace SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D

open scoped Real ENNReal BigOperators
open MeasureTheory
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

noncomputable section

/-! ### 1. Normalized Villain Weight & Single-Link Charge-`q` Higgs Factor -/

/-- Normalized Villain heat-kernel weight on `U1`: `√(2π β) * villainWeightU1 β u` for `β > 0`,
and `1` for `β ≤ 0` (in particular `hatVillainR 0 u = 1`). -/
def hatVillainR (β : ℝ) (u : U1) : ℝ :=
  if 0 < β then Real.sqrt (2 * Real.pi * β) * villainWeightU1 β u else 1

lemma hatVillainR_pos {β : ℝ} (u : U1) : 0 < hatVillainR β u := by
  unfold hatVillainR; split_ifs with h
  · exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (villainWeightU1_pos h u)
  · exact zero_lt_one

lemma hatVillainR_zero (u : U1) : hatVillainR 0 u = 1 := by unfold hatVillainR; simp
lemma hatVillainR_of_pos {β : ℝ} (hβ : 0 < β) (u : U1) :
    hatVillainR β u = Real.sqrt (2 * Real.pi * β) * villainWeightU1 β u := if_pos hβ
@[fun_prop] lemma continuous_hatVillainR (β : ℝ) : Continuous (hatVillainR β) := by
  unfold hatVillainR; split_ifs with h; exact continuous_const.mul (continuous_villainWeightU1 h); exact continuous_const
lemma hatVillainR_neg (β : ℝ) (u : U1) : hatVillainR β (-u) = hatVillainR β u := by
  unfold hatVillainR; split_ifs with h
  · congr 1; induction u using QuotientAddGroup.induction_on with | H t =>
      change villainWeightU1 β ((-t : ℝ) : U1) = villainWeightU1 β (t : U1)
      rw [villainWeightU1_coe, villainWeightU1_coe, villainWeight_neg]
  · rfl

/-- Exact complex Fourier expansion of `hatVillainR β u` for `β > 0`:
`(hatVillainR β u : ℂ) = ∑'_{k : ℤ} exp(-k² / (2β)) * u1Char k u`. -/
theorem hatVillainR_fourier_expansion {β : ℝ} (hβ : 0 < β) (u : U1) :
    (hatVillainR β u : ℂ) =
      ∑' k : ℤ, Complex.exp (-((k : ℂ) ^ 2) / (2 * (β : ℂ))) * u1Char k u := by
  rw [hatVillainR_of_pos hβ, Complex.ofReal_mul, villainWeightU1_poisson_expansion hβ u]
  have hProd : (Real.sqrt (2 * Real.pi * β) : ℂ) * (Real.sqrt (1 / (2 * Real.pi * β)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * β),
      mul_one_div_cancel (by positivity : (2 * Real.pi * β : ℝ) ≠ 0), Real.sqrt_one, Complex.ofReal_one]
  rw [← mul_assoc, hProd, one_mul]
  refine tsum_congr fun k => ?_
  rw [Complex.ofReal_exp]; congr 2; push_cast; ring

lemma hatVillainR_zero_ge_one {β : ℝ} (hβ : 0 < β) : 1 ≤ hatVillainR β 0 := by
  have hF := congrArg Complex.re (hatVillainR_fourier_expansion hβ 0)
  rw [Complex.ofReal_re] at hF
  have hSum : Summable (fun k : ℤ => Real.exp (-((k : ℝ) ^ 2) / (2 * β))) :=
    (summable_exp_neg_sq_div hβ).congr fun k => by congr 1; ring
  have hTerm : (fun k : ℤ => Complex.exp (-((k : ℂ) ^ 2) / (2 * (β : ℂ))) * u1Char k 0) =
      fun k : ℤ => ((Real.exp (-((k : ℝ) ^ 2) / (2 * β)) : ℝ) : ℂ) := funext fun k => by
    rw [show u1Char k 0 = 1 from by rw [show (0 : U1) = ((0 : ℝ) : U1) from rfl, u1Char_coe]; simp,
      mul_one, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hEq : hatVillainR β 0 = ∑' k : ℤ, Real.exp (-((k : ℝ) ^ 2) / (2 * β)) := by
    rw [hF, hTerm, Complex.re_tsum (Complex.summable_ofReal.mpr hSum)]
    exact tsum_congr fun _ => Complex.ofReal_re _
  rw [hEq, show (1 : ℝ) = Real.exp (-((0 : ℤ) : ℝ) ^ 2 / (2 * β)) by simp]
  exact hSum.le_tsum 0 (fun _ _ => (Real.exp_pos _).le)

/-- Charge-`q` ferromagnetic cosine Higgs weight on a single `U(1)` link angle. -/
def higgsLinkWeight (q : ℕ) (κ : ℝ) (u : U1) : ℝ := Real.exp (κ * u1Cos (q • u))
lemma higgsLinkWeight_pos (q : ℕ) (κ : ℝ) (u : U1) : 0 < higgsLinkWeight q κ u := Real.exp_pos _
@[fun_prop] lemma continuous_higgsLinkWeight (q : ℕ) (κ : ℝ) : Continuous (higgsLinkWeight q κ) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_u1Cos.comp (continuous_id.nsmul q)))
lemma higgsLinkWeight_zero_kappa (q : ℕ) (u : U1) : higgsLinkWeight q 0 u = 1 := by simp [higgsLinkWeight]
/-- Single-link Higgs partition function `Z₁(κ) = ∫_{U(1)} exp(κ cos u) du`. -/
def z1HiggsR (κ : ℝ) : ℝ := ∫ u : U1, Real.exp (κ * u1Cos u) ∂u1HaarMeasure
/-- Single-link cosine moment `I₁(κ) = ∫_{U(1)} cos(u) exp(κ cos u) du`. -/
def i1HiggsR (κ : ℝ) : ℝ := ∫ u : U1, u1Cos u * Real.exp (κ * u1Cos u) ∂u1HaarMeasure

lemma z1HiggsR_pos (κ : ℝ) : 0 < z1HiggsR κ := by
  have hLo : Real.exp (-|κ|) ≤ z1HiggsR κ := by
    rw [z1HiggsR, show Real.exp (-|κ|) = ∫ _u : U1, Real.exp (-|κ|) ∂u1HaarMeasure by simp]
    refine integral_mono (integrable_const _)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_u1Cos)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun u => Real.exp_le_exp.mpr ?_
    have h2 : |κ * u1Cos u| ≤ |κ| := by rw [abs_mul]; nlinarith [abs_u1Cos_le_one u, abs_nonneg κ]
    linarith [(abs_le.mp h2).1]
  exact lt_of_lt_of_le (Real.exp_pos _) hLo

lemma z1HiggsR_zero : z1HiggsR 0 = 1 := by simp [z1HiggsR]

lemma integral_higgsLinkWeight (q : ℕ) [NeZero q] (κ : ℝ) :
    ∫ u : U1, higgsLinkWeight q κ u ∂u1HaarMeasure = z1HiggsR κ :=
  integral_u1Haar_nsmul q (fun u => Real.exp (κ * u1Cos u))
    (Real.continuous_exp.comp (continuous_const.mul continuous_u1Cos))

lemma u1Cos_add_pi (u : U1) : u1Cos (u + (Real.pi : U1)) = -u1Cos u := by
  induction u using QuotientAddGroup.induction_on with | H t =>
  change u1Cos ((t + Real.pi : ℝ) : U1) = -u1Cos (t : U1)
  rw [u1Cos_coe, u1Cos_coe, Real.cos_add_pi]

private lemma integral_u1Haar_pos_of_nonneg {g : U1 → ℝ} (hg : Continuous g) (hnn : ∀ u, 0 ≤ g u)
    {u₀ : U1} (hpos : 0 < g u₀) : 0 < ∫ u : U1, g u ∂u1HaarMeasure := by
  let U : Set U1 := { u : U1 | g u₀ / 2 < g u }
  have hOpen : IsOpen U := isOpen_lt continuous_const hg
  have hMeasPos : 0 < (u1HaarMeasure U).toReal :=
    ENNReal.toReal_pos (hOpen.measure_pos u1HaarMeasure ⟨u₀, by simp [U]; linarith⟩).ne' (measure_ne_top _ _)
  have hLow : (u1HaarMeasure U).toReal * (g u₀ / 2) ≤ ∫ u : U1, g u ∂u1HaarMeasure := by
    have hLe := integral_mono ((integrable_const (μ := u1HaarMeasure) (g u₀ / 2)).indicator hOpen.measurableSet)
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun u => by
        by_cases hu : u ∈ U
        · rw [Set.indicator_of_mem hu]; exact le_of_lt hu
        · rw [Set.indicator_of_notMem hu]; exact hnn u
    rwa [integral_indicator_const _ hOpen.measurableSet, smul_eq_mul, Measure.real_def] at hLe
  linarith [mul_pos hMeasPos (half_pos hpos)]

/-- Strict positivity `0 < I₁(κ)` for every `κ > 0` (by pairing `u` and `u + π`). -/
theorem i1HiggsR_pos {κ : ℝ} (hκ : 0 < κ) : 0 < i1HiggsR κ := by
  let f : U1 → ℝ := fun u => u1Cos u * Real.exp (κ * u1Cos u)
  let g : U1 → ℝ := fun u => u1Cos u * (Real.exp (κ * u1Cos u) - Real.exp (-(κ * u1Cos u)))
  have hfCont : Continuous f := continuous_u1Cos.mul (Real.continuous_exp.comp (continuous_const.mul continuous_u1Cos))
  have hShift : ∫ u : U1, f (u + (Real.pi : U1)) ∂u1HaarMeasure = i1HiggsR κ := by
    have hmp : MeasurePreserving (MeasurableEquiv.addRight (Real.pi : U1)) u1HaarMeasure u1HaarMeasure :=
      measurePreserving_add_right u1HaarMeasure (Real.pi : U1)
    exact hmp.integral_comp' (g := f)
  have hAdd : 2 * i1HiggsR κ = ∫ u : U1, g u ∂u1HaarMeasure := by
    have hInt1 := hfCont.integrable_of_hasCompactSupport (μ := u1HaarMeasure) (HasCompactSupport.of_compactSpace _)
    have hInt2 : Integrable (fun u : U1 => f (u + (Real.pi : U1))) u1HaarMeasure :=
      (hfCont.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc 2 * i1HiggsR κ = (∫ u : U1, f u ∂u1HaarMeasure) + (∫ u : U1, f (u + (Real.pi : U1)) ∂u1HaarMeasure) := by
          rw [hShift]; unfold i1HiggsR; ring
      _ = ∫ u : U1, (f u + f (u + (Real.pi : U1))) ∂u1HaarMeasure := (integral_add hInt1 hInt2).symm
      _ = ∫ u : U1, g u ∂u1HaarMeasure := integral_congr_ae (Filter.Eventually.of_forall fun u => by
          dsimp only [f, g]; rw [u1Cos_add_pi, show κ * -u1Cos u = -(κ * u1Cos u) by ring]; ring)
  have hPos : 0 < ∫ u : U1, g u ∂u1HaarMeasure :=
    integral_u1Haar_pos_of_nonneg
      (continuous_u1Cos.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_u1Cos)).sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_u1Cos).neg)))
      (fun u => by
        rcases le_total 0 (u1Cos u) with hc | hc
        · exact mul_nonneg hc (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
        · exact mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith))))
      (u₀ := 0) (by dsimp only [g]; rw [u1Cos_zero, one_mul, mul_one]; exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  linarith

/-- Strict inequality `I₁(κ) < Z₁(κ)` for every `κ ∈ ℝ`. -/
theorem i1HiggsR_lt_z1HiggsR (κ : ℝ) : i1HiggsR κ < z1HiggsR κ := by
  let f1 : U1 → ℝ := fun u => Real.exp (κ * u1Cos u)
  let f2 : U1 → ℝ := fun u => u1Cos u * Real.exp (κ * u1Cos u)
  let d : U1 → ℝ := fun u => (1 - u1Cos u) * Real.exp (κ * u1Cos u)
  have hf1 : Continuous f1 := Real.continuous_exp.comp (continuous_const.mul continuous_u1Cos)
  have hf2 : Continuous f2 := continuous_u1Cos.mul hf1
  have hPos : 0 < ∫ u : U1, d u ∂u1HaarMeasure :=
    integral_u1Haar_pos_of_nonneg ((continuous_const.sub continuous_u1Cos).mul hf1)
      (fun u => mul_nonneg (by linarith [(abs_le.mp (abs_u1Cos_le_one u)).2]) (Real.exp_pos _).le)
      (u₀ := (Real.pi : U1)) (by dsimp only [d]; rw [u1Cos_coe, Real.cos_pi]; exact mul_pos (by norm_num) (Real.exp_pos _))
  have hSub : z1HiggsR κ - i1HiggsR κ = ∫ u : U1, d u ∂u1HaarMeasure := by
    change (∫ u : U1, f1 u ∂u1HaarMeasure) - (∫ u : U1, f2 u ∂u1HaarMeasure) = _
    rw [← integral_sub (hf1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hf2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only [f1, f2, d]; ring)
  linarith

/-! ### 2. Unified Full & Unitary-Gauge 4D `U(1)` Charge-`q` Gauge–Higgs Model on `Λ_L` -/

/-- Unit-modulus Higgs configuration `φ : BoxCell L 0 → U1` on `Λ_L`. -/
abbrev BoxHiggsConfig4D (L : Fin 4 → ℕ) := BoxCell L 0 → U1
/-- Normalized product Haar probability measure on `BoxHiggsConfig4D L`. -/
def μBoxHiggs4D (L : Fin 4 → ℕ) : Measure (BoxHiggsConfig4D L) := Measure.pi fun _ : BoxCell L 0 => u1HaarMeasure
instance instProbμBoxHiggs4D (L : Fin 4 → ℕ) : IsProbabilityMeasure (μBoxHiggs4D L) := by unfold μBoxHiggs4D; infer_instance
/-- Discrete exterior derivative `(d₀ φ)_e ∈ U1` of a site-valued `U(1)` Higgs field on `Λ_L`. -/
def boxHiggsDiff (L : Fin 4 → ℕ) (φ : BoxHiggsConfig4D L) (e : BoxCell L 1) : U1 :=
  ∑ μ : Fin 4, if h : μ ∈ e.1.1.1 then
    (orientSign μ e.1.1.1) • (φ (boxFacePlus e μ h) - φ (boxFaceMinus e μ h)) else 0
lemma boxGaugeAct_eq_add_boxHiggsDiff (L : Fin 4 → ℕ) (χ : BoxHiggsConfig4D L) (A : BoxConfig4D L)
    (e : BoxCell L 1) : boxGaugeAct L χ A e = A e + boxHiggsDiff L χ e := rfl
lemma boxHiggsDiff_sub (L : Fin 4 → ℕ) (φ ψ : BoxHiggsConfig4D L) (e : BoxCell L 1) :
    boxHiggsDiff L (φ - ψ) e = boxHiggsDiff L φ e - boxHiggsDiff L ψ e := by
  unfold boxHiggsDiff; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs with h; (simp only [Pi.sub_apply, ← smul_sub]; congr 1; abel); simp
lemma boxHiggsDiff_zero (L : Fin 4 → ℕ) (e : BoxCell L 1) : boxHiggsDiff L 0 e = 0 := by unfold boxHiggsDiff; simp
@[fun_prop] lemma continuous_boxHiggsDiff (L : Fin 4 → ℕ) (e : BoxCell L 1) :
    Continuous (fun φ : BoxHiggsConfig4D L => boxHiggsDiff L φ e) := by
  unfold boxHiggsDiff; refine continuous_finsetSum _ fun μ _ => ?_
  by_cases h : μ ∈ e.1.1.1
  · simp only [dif_pos h]; exact ((continuous_apply (boxFacePlus e μ h)).sub (continuous_apply (boxFaceMinus e μ h))).zsmul _
  · simp only [dif_neg h]; exact continuous_const

/-- Full 4D `U(1)` charge-`q` gauge–Higgs Boltzmann weight on `(A, φ)` on `Λ_L`. -/
def u1ChargeQFullWeight (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) (A : BoxConfig4D L)
    (φ : BoxHiggsConfig4D L) : ℝ :=
  (∏ p : BoxCell L 2, hatVillainR β (boxPlaqAngle L A p)) *
    (∏ e : BoxCell L 1, higgsLinkWeight q κ (A e + boxHiggsDiff L φ e))

/-- Unitary-gauge (`φ = 0`) 4D `U(1)` charge-`q` gauge–Higgs Boltzmann weight on `Λ_L`. -/
def u1ChargeQUnitaryWeight (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) (A : BoxConfig4D L) : ℝ :=
  (∏ p : BoxCell L 2, hatVillainR β (boxPlaqAngle L A p)) *
    (∏ e : BoxCell L 1, higgsLinkWeight q κ (A e))

lemma u1ChargeQFullWeight_zero_higgs (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) (A : BoxConfig4D L) :
    u1ChargeQFullWeight L q β κ A 0 = u1ChargeQUnitaryWeight L q β κ A := by
  unfold u1ChargeQFullWeight u1ChargeQUnitaryWeight
  congr 1; exact Finset.prod_congr rfl fun e _ => by rw [boxHiggsDiff_zero, add_zero]

lemma u1ChargeQUnitaryWeight_pos (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) (A : BoxConfig4D L) :
    0 < u1ChargeQUnitaryWeight L q β κ A :=
  mul_pos (Finset.prod_pos fun _ _ => hatVillainR_pos _) (Finset.prod_pos fun _ _ => higgsLinkWeight_pos _ _ _)

@[fun_prop] lemma continuous_u1ChargeQUnitaryWeight (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) :
    Continuous (u1ChargeQUnitaryWeight L q β κ) :=
  (continuous_finsetProd _ fun p _ => (continuous_hatVillainR β).comp (continuous_boxPlaqAngle L p)).mul
    (continuous_finsetProd _ fun e _ => (continuous_higgsLinkWeight q κ).comp (continuous_apply e))

@[fun_prop] lemma continuous_u1ChargeQFullWeight (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) :
    Continuous (fun z : BoxConfig4D L × BoxHiggsConfig4D L => u1ChargeQFullWeight L q β κ z.1 z.2) :=
  (continuous_finsetProd _ fun p _ =>
      (continuous_hatVillainR β).comp ((continuous_boxPlaqAngle L p).comp continuous_fst)).mul
    (continuous_finsetProd _ fun e _ =>
      (continuous_higgsLinkWeight q κ).comp
        (((continuous_apply e).comp continuous_fst).add ((continuous_boxHiggsDiff L e).comp continuous_snd)))

/-- **Exact Local `U(1)` Gauge Invariance of the Charge-`q` Gauge–Higgs Action (`∀ q ≥ 1`).** -/
theorem u1ChargeQFullWeight_gaugeAct (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ)
    (χ : BoxHiggsConfig4D L) (A : BoxConfig4D L) (φ : BoxHiggsConfig4D L) :
    u1ChargeQFullWeight L q β κ (boxGaugeAct L χ A) (φ - χ) =
      u1ChargeQFullWeight L q β κ A φ := by
  unfold u1ChargeQFullWeight; congr 1
  · exact Finset.prod_congr rfl fun p _ => by rw [boxPlaqAngle_gaugeAct]
  · refine Finset.prod_congr rfl fun e _ => congrArg (higgsLinkWeight q κ) ?_
    rw [boxGaugeAct_eq_add_boxHiggsDiff, boxHiggsDiff_sub]; abel

/-- Full gauge–Higgs partition function on `Λ_L`. -/
def u1ChargeQFullZ (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) : ℝ :=
  ∫ z : BoxConfig4D L × BoxHiggsConfig4D L, u1ChargeQFullWeight L q β κ z.1 z.2 ∂((μBox4D L).prod (μBoxHiggs4D L))
/-- Unitary-gauge partition function on `Λ_L`. -/
def u1ChargeQUnitaryZ (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) : ℝ :=
  ∫ A : BoxConfig4D L, u1ChargeQUnitaryWeight L q β κ A ∂(μBox4D L)
/-- Full gauge–Higgs complex Wilson-loop expectation on `Λ_L`. -/
def u1ChargeQFullWilsonExpect (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) (r : ℤ) (J : BCochain ℤ L 1) : ℂ :=
  (∫ z : BoxConfig4D L × BoxHiggsConfig4D L,
      boxWilsonLoop L r J z.1 * (u1ChargeQFullWeight L q β κ z.1 z.2 : ℂ) ∂((μBox4D L).prod (μBoxHiggs4D L))) /
    (u1ChargeQFullZ L q β κ : ℂ)
/-- Unitary-gauge complex Wilson-loop expectation on `Λ_L`. -/
def u1ChargeQUnitaryWilsonExpect (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) (r : ℤ) (J : BCochain ℤ L 1) : ℂ :=
  (∫ A : BoxConfig4D L, boxWilsonLoop L r J A * (u1ChargeQUnitaryWeight L q β κ A : ℂ) ∂(μBox4D L)) /
    (u1ChargeQUnitaryZ L q β κ : ℂ)
/-- Unitary-gauge real cosine Wilson-loop expectation `Re⟨W_{r, J}⟩_{L, q, β, κ}`. -/
def u1ChargeQUnitaryWilsonExpectRe (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) (r : ℤ) (J : BCochain ℤ L 1) : ℝ :=
  (∫ A : BoxConfig4D L, u1TorusCos (fun e => r * J e) A * u1ChargeQUnitaryWeight L q β κ A ∂(μBox4D L)) /
    u1ChargeQUnitaryZ L q β κ

lemma u1ChargeQUnitaryZ_pos (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) : 0 < u1ChargeQUnitaryZ L q β κ := by
  have hCont := continuous_u1ChargeQUnitaryWeight L q β κ
  obtain ⟨A₀, _, hMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hCont.continuousOn
  have hLo : u1ChargeQUnitaryWeight L q β κ A₀ ≤ u1ChargeQUnitaryZ L q β κ := by
    rw [u1ChargeQUnitaryZ, show u1ChargeQUnitaryWeight L q β κ A₀ =
      ∫ _A : BoxConfig4D L, u1ChargeQUnitaryWeight L q β κ A₀ ∂(μBox4D L) by simp]
    exact integral_mono (integrable_const _)
      (hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun A => hMin (Set.mem_univ A)
  exact lt_of_lt_of_le (u1ChargeQUnitaryWeight_pos L q β κ A₀) hLo

lemma u1ChargeQUnitaryWilsonExpect_re_eq (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) (r : ℤ)
    (J : BCochain ℤ L 1) :
    (u1ChargeQUnitaryWilsonExpect L q β κ r J).re = u1ChargeQUnitaryWilsonExpectRe L q β κ r J := by
  unfold u1ChargeQUnitaryWilsonExpect u1ChargeQUnitaryWilsonExpectRe
  rw [Complex.div_ofReal_re]; congr 1
  have hInt : Integrable (fun A : BoxConfig4D L =>
      boxWilsonLoop L r J A * (u1ChargeQUnitaryWeight L q β κ A : ℂ)) (μBox4D L) :=
    ((continuous_boxWilsonLoop L r J).mul
      (Complex.continuous_ofReal.comp (continuous_u1ChargeQUnitaryWeight L q β κ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRe := (Complex.reCLM.integral_comp_comm hInt).symm
  change Complex.reCLM (∫ A : BoxConfig4D L,
    boxWilsonLoop L r J A * (u1ChargeQUnitaryWeight L q β κ A : ℂ) ∂(μBox4D L)) = _
  rw [hRe]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
  change (boxWilsonLoop L r J A * (u1ChargeQUnitaryWeight L q β κ A : ℂ)).re = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; rfl

/-- **Exact Unitary Gauge Reduction for Any Gauge-Invariant Continuous Observable (`∀ q ≥ 1`).** -/
theorem integral_full_eq_unitary (L : Fin 4 → ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (F : BoxConfig4D L → BoxHiggsConfig4D L → E)
    (hCont : Continuous (fun z : BoxConfig4D L × BoxHiggsConfig4D L => F z.1 z.2))
    (hInv : ∀ (χ : BoxHiggsConfig4D L) (A : BoxConfig4D L) (φ : BoxHiggsConfig4D L),
      F (boxGaugeAct L χ A) (φ - χ) = F A φ) :
    ∫ z : BoxConfig4D L × BoxHiggsConfig4D L, F z.1 z.2 ∂((μBox4D L).prod (μBoxHiggs4D L)) =
      ∫ A : BoxConfig4D L, F A 0 ∂(μBox4D L) := by
  rw [integral_prod_symm _ (hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hInner : ∀ φ : BoxHiggsConfig4D L,
      ∫ A : BoxConfig4D L, F A φ ∂(μBox4D L) = ∫ A : BoxConfig4D L, F A 0 ∂(μBox4D L) := fun φ => by
    let eShift : BoxConfig4D L ≃ᵐ BoxConfig4D L :=
      MeasurableEquiv.piCongrRight fun e => MeasurableEquiv.addRight (boxHiggsDiff L φ e)
    have hmp : MeasurePreserving eShift (μBox4D L) (μBox4D L) :=
      measurePreserving_pi _ _ fun e => measurePreserving_add_right u1HaarMeasure (boxHiggsDiff L φ e)
    calc ∫ A : BoxConfig4D L, F A φ ∂(μBox4D L)
        = ∫ A : BoxConfig4D L, F (boxGaugeAct L φ A) (φ - φ) ∂(μBox4D L) :=
          integral_congr_ae (Filter.Eventually.of_forall fun A => (hInv φ A φ).symm)
      _ = ∫ A : BoxConfig4D L, F (eShift A) 0 ∂(μBox4D L) :=
          integral_congr_ae (Filter.Eventually.of_forall fun A => by rw [sub_self]; congr 1)
      _ = ∫ A : BoxConfig4D L, F A 0 ∂(μBox4D L) := hmp.integral_comp' (g := fun A => F A 0)
  simp_rw [hInner]; rw [integral_const, probReal_univ, one_smul]

/-- **Exact Unitary-Gauge Partition Function Identity (`∀ q ≥ 1, β, κ`).** -/
theorem u1ChargeQFullZ_eq_unitaryZ (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) :
    u1ChargeQFullZ L q β κ = u1ChargeQUnitaryZ L q β κ := by
  unfold u1ChargeQFullZ u1ChargeQUnitaryZ
  have h := integral_full_eq_unitary L (u1ChargeQFullWeight L q β κ)
    (continuous_u1ChargeQFullWeight L q β κ) (u1ChargeQFullWeight_gaugeAct L q β κ)
  exact h.trans (integral_congr_ae (Filter.Eventually.of_forall fun A => u1ChargeQFullWeight_zero_higgs L q β κ A))

/-- **Exact Unitary-Gauge Wilson-Loop Expectation Identity (`∀ q ≥ 1`, conserved `d₀* J = 0`).** -/
theorem u1ChargeQFullWilsonExpect_eq_unitary (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) (r : ℤ)
    {J : BCochain ℤ L 1} (hJ : bdAdj ℤ L 0 J = 0) :
    u1ChargeQFullWilsonExpect L q β κ r J = u1ChargeQUnitaryWilsonExpect L q β κ r J := by
  unfold u1ChargeQFullWilsonExpect u1ChargeQUnitaryWilsonExpect
  rw [u1ChargeQFullZ_eq_unitaryZ]; congr 1
  have h := integral_full_eq_unitary L
    (fun A φ => boxWilsonLoop L r J A * (u1ChargeQFullWeight L q β κ A φ : ℂ))
    (((continuous_boxWilsonLoop L r J).comp continuous_fst).mul
      (Complex.continuous_ofReal.comp (continuous_u1ChargeQFullWeight L q β κ)))
    (fun χ A φ => by rw [boxWilsonLoop_gaugeAct L r hJ χ A, u1ChargeQFullWeight_gaugeAct L q β κ χ A φ])
  exact h.trans (integral_congr_ae (Filter.Eventually.of_forall fun A => by
    dsimp only; rw [u1ChargeQFullWeight_zero_higgs]))

/-! ### 3. Exact `ℤ_q` 1-Form Center Symmetry (`∀ q ≥ 1`, Nontrivial for `q ≥ 2`) -/

/-- `ℤ_q` 1-form center symmetry shift `A ↦ A + znToU1 q ∘ η` on `BoxConfig4D L`. -/
def oneFormShift (L : Fin 4 → ℕ) (q : ℕ) [NeZero q] (η : BCochain (ZMod q) L 1)
    (A : BoxConfig4D L) : BoxConfig4D L :=
  fun e => A e + znToU1 q (η e)

lemma boxPlaqAngle_oneFormShift (L : Fin 4 → ℕ) (q : ℕ) [NeZero q]
    (η : BCochain (ZMod q) L 1) (A : BoxConfig4D L) (p : BoxCell L 2) :
    boxPlaqAngle L (oneFormShift L q η A) p =
      boxPlaqAngle L A p + znToU1 q (bd (ZMod q) L 1 η p) := by
  rw [← boxPlaqAngle_znToU1]
  unfold boxPlaqAngle oneFormShift
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  split_ifs with h
  · rw [← smul_add]; congr 1; abel
  · simp

/-- **Exact `ℤ_q` 1-Form Symmetry of the Full Charge-`q` Gauge–Higgs Action (`∀ β, κ`):**
For every flat `η : BCochain (ZMod q) L 1` (`d₁ η = 0`), shifting `A ↦ A + znToU1 q ∘ η`
leaves the full Boltzmann weight identically invariant for ALL `β, κ`. -/
theorem u1ChargeQFullWeight_oneFormShift (L : Fin 4 → ℕ) (q : ℕ) [NeZero q] (β κ : ℝ)
    {η : BCochain (ZMod q) L 1} (hFlat : bd (ZMod q) L 1 η = 0)
    (A : BoxConfig4D L) (φ : BoxHiggsConfig4D L) :
    u1ChargeQFullWeight L q β κ (oneFormShift L q η A) φ =
      u1ChargeQFullWeight L q β κ A φ := by
  unfold u1ChargeQFullWeight; congr 1
  · refine Finset.prod_congr rfl fun p _ => ?_
    rw [boxPlaqAngle_oneFormShift, hFlat, Pi.zero_apply, map_zero, add_zero]
  · refine Finset.prod_congr rfl fun e _ => ?_
    unfold higgsLinkWeight oneFormShift
    have hq : q • (A e + znToU1 q (η e) + boxHiggsDiff L φ e) = q • (A e + boxHiggsDiff L φ e) := by
      rw [show A e + znToU1 q (η e) + boxHiggsDiff L φ e = (A e + boxHiggsDiff L φ e) + znToU1 q (η e) by abel,
        smul_add, nsmul_znToU1, add_zero]
    rw [hq]

/-- **Exact `ℤ_q` 1-Form Charge Transformation of `W_{r, J}`.** -/
theorem boxWilsonLoop_oneFormShift (L : Fin 4 → ℕ) (q : ℕ) [NeZero q] (r : ℤ)
    (J : BCochain ℤ L 1) (η : BCochain (ZMod q) L 1) (A : BoxConfig4D L) :
    boxWilsonLoop L r J (oneFormShift L q η A) =
      (∏ e : BoxCell L 1, znChar q ((r * J e : ℤ) : ZMod q) (η e)) * boxWilsonLoop L r J A := by
  unfold boxWilsonLoop oneFormShift
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => by rw [u1Char_add, u1Char_znToU1, mul_comm]

/-- **Nontriviality Witness for `ℤ_q` 1-Form Symmetry (`∀ q ≥ 2`):**
On `[0, 1]^4`, the uniform direction-`0` flat 1-cochain `η₀` (`d₁ η₀ = 0`) leaves
`u1ChargeQFullWeight` invariant for all `β, κ`, and transforms a single direction-`0` charge-1
Wilson link by `znChar q 1 1 ≠ 1`. -/
theorem oneFormShift_nontrivial_of_ge_two {q : ℕ} (hq : 2 ≤ q) :
    letI : NeZero q := ⟨by omega⟩
    let L : Fin 4 → ℕ := fun _ => 2
    ∃ (η : BCochain (ZMod q) L 1) (J : BCochain ℤ L 1),
      bd (ZMod q) L 1 η = 0 ∧
      (∀ β κ A φ, u1ChargeQFullWeight L q β κ (oneFormShift L q η A) φ = u1ChargeQFullWeight L q β κ A φ) ∧
      (∏ e : BoxCell L 1, znChar q ((1 * J e : ℤ) : ZMod q) (η e)) = znChar q 1 1 ∧
      znChar q 1 1 ≠ 1 := by
  have : NeZero q := ⟨by omega⟩
  let L : Fin 4 → ℕ := fun _ => 2
  let η : BCochain (ZMod q) L 1 := fun e => if e.1.1 = dir1 0 then 1 else 0
  have hFlat : bd (ZMod q) L 1 η = 0 := by
    funext p; simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases hμ : μ ∈ p.1.1.1
    · rw [dif_pos hμ, show η (boxFacePlus p μ hμ) = η (boxFaceMinus p μ hμ) by simp [η, boxFacePlus, boxFaceMinus],
        sub_self, mul_zero]
    · rw [dif_neg hμ]
  let e₀ : BoxCell L 1 :=
    ⟨(dir1 0, fun _ => ⟨0, by simp [L]⟩), fun μ hμ => by
      have h0 : μ = 0 := Finset.mem_singleton.mp hμ; subst h0; simp [L]⟩
  let J : BCochain ℤ L 1 := fun e => if e = e₀ then 1 else 0
  have hPhase : (∏ e : BoxCell L 1, znChar q ((1 * J e : ℤ) : ZMod q) (η e)) = znChar q 1 1 := by
    rw [Finset.prod_eq_single e₀]
    · simp [J, η, e₀]
    · intro e _ hne; simp [J, hne, znChar_zero_left]
    · intro h; exact absurd (Finset.mem_univ e₀) h
  have h1ne0 : (1 : ZMod q) ≠ 0 := by
    have : Fact (1 < q) := ⟨by omega⟩
    exact one_ne_zero
  exact ⟨η, J, hFlat, fun β κ A φ => u1ChargeQFullWeight_oneFormShift L q β κ hFlat A φ,
    hPhase, znChar_one_ne_one q h1ne0⟩

/-! ### 4. Exact `κ = 0` Pure `U(1)` Reduction & Exact `β = 0` Unitary-Gauge Factorization -/

lemma u1ChargeQUnitaryWeight_eq_scaled (L : Fin 4 → ℕ) (q : ℕ) {β : ℝ} (hβ : 0 < β) (κ : ℝ)
    (A : BoxConfig4D L) :
    u1ChargeQUnitaryWeight L q β κ A =
      (Real.sqrt (2 * Real.pi * β)) ^ Fintype.card (BoxCell L 2) *
        (boxVillainWeight L β A * ∏ e : BoxCell L 1, higgsLinkWeight q κ (A e)) := by
  unfold u1ChargeQUnitaryWeight boxVillainWeight
  simp_rw [hatVillainR_of_pos hβ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]

/-- **Exact `κ = 0` Reduction to Pure 4D `U(1)` Villain Lattice Gauge Theory (`∀ q ≥ 1, β > 0`).** -/
theorem u1ChargeQUnitaryWilsonExpect_kappa_zero (L : Fin 4 → ℕ) (q : ℕ) {β : ℝ} (hβ : 0 < β)
    (r : ℤ) (J : BCochain ℤ L 1) :
    u1ChargeQUnitaryWilsonExpect L q β 0 r J = boxVillainWilsonExpect L β r J := by
  unfold u1ChargeQUnitaryWilsonExpect u1ChargeQUnitaryZ boxVillainWilsonExpect boxVillainZ
  set c : ℝ := (Real.sqrt (2 * Real.pi * β)) ^ Fintype.card (BoxCell L 2)
  have hcPos : 0 < c := pow_pos (Real.sqrt_pos.mpr (by positivity)) _
  have hW : ∀ A : BoxConfig4D L, u1ChargeQUnitaryWeight L q β 0 A = c * boxVillainWeight L β A := fun A => by
    rw [u1ChargeQUnitaryWeight_eq_scaled L q hβ 0 A]; simp [higgsLinkWeight_zero_kappa, c]
  simp_rw [hW, Complex.ofReal_mul]
  rw [integral_const_mul, show (∫ A : BoxConfig4D L,
      boxWilsonLoop L r J A * ((c : ℂ) * (boxVillainWeight L β A : ℂ)) ∂(μBox4D L)) =
      (c : ℂ) * ∫ A : BoxConfig4D L, boxWilsonLoop L r J A * (boxVillainWeight L β A : ℂ) ∂(μBox4D L) from by
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun A => by ring)]
  rw [Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hcPos.ne')]

lemma u1ChargeQUnitaryWilsonExpectRe_kappa_zero (L : Fin 4 → ℕ) (q : ℕ) {β : ℝ} (hβ : 0 < β)
    (r : ℤ) (J : BCochain ℤ L 1) :
    u1ChargeQUnitaryWilsonExpectRe L q β 0 r J = (boxVillainWilsonExpect L β r J).re := by
  rw [← u1ChargeQUnitaryWilsonExpect_re_eq, u1ChargeQUnitaryWilsonExpect_kappa_zero L q hβ r J]

/-- **Exact `β = 0` Unitary-Gauge Partition Function (`∀ q ≥ 1, κ ∈ ℝ`):**
`Z_unitary(L, q, 0, κ) = Z₁(κ)^|E|`. -/
theorem u1ChargeQUnitaryZ_beta_zero (L : Fin 4 → ℕ) (q : ℕ) [NeZero q] (κ : ℝ) :
    u1ChargeQUnitaryZ L q 0 κ = (z1HiggsR κ) ^ Fintype.card (BoxCell L 1) := by
  unfold u1ChargeQUnitaryZ u1ChargeQUnitaryWeight
  simp_rw [hatVillainR_zero, Finset.prod_const_one, one_mul]
  unfold μBox4D
  rw [integral_fintype_prod_eq_prod (f := fun (_ : BoxCell L 1) (u : U1) => higgsLinkWeight q κ u)]
  simp [integral_higgsLinkWeight]

private lemma integral_u1Char_pm_one_higgs (κ : ℝ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∫ u : U1, u1Char s u * (Real.exp (κ * u1Cos u) : ℂ) ∂u1HaarMeasure = (i1HiggsR κ : ℂ) := by
  have hInt : Integrable (fun u : U1 => u1Char s u * (Real.exp (κ * u1Cos u) : ℂ)) u1HaarMeasure :=
    ((continuous_u1Char s).mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_u1Cos)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hReEq : ∀ u : U1, (u1Char s u * (Real.exp (κ * u1Cos u) : ℂ)).re =
      u1Cos u * Real.exp (κ * u1Cos u) := fun u => by
    induction u using QuotientAddGroup.induction_on with | H t =>
    rw [u1Char_coe, u1Cos_coe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    congr 1; rcases hs with rfl | rfl <;> simp [Complex.exp_re]
  have hImZero : ∫ u : U1, (u1Char s u * (Real.exp (κ * u1Cos u) : ℂ)).im ∂u1HaarMeasure = 0 := by
    rw [integral_u1Haar_eq_interval, smul_eq_mul]
    suffices h0 : ∫ t in (0 : ℝ)..(2 * Real.pi),
        (u1Char s (t : U1) * (Real.exp (κ * u1Cos (t : U1)) : ℂ)).im = 0 by rw [h0, mul_zero]
    have hVal : ∀ t : ℝ, (u1Char s (t : U1) * (Real.exp (κ * u1Cos (t : U1)) : ℂ)).im =
        (s : ℝ) * Real.sin t * Real.exp (κ * Real.cos t) := fun t => by
      rw [u1Char_coe, u1Cos_coe, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      rcases hs with rfl | rfl <;> simp [Complex.exp_im]
    simp_rw [hVal]
    have hRefl := intervalIntegral.integral_comp_sub_left
      (f := fun t : ℝ => (s : ℝ) * Real.sin t * Real.exp (κ * Real.cos t)) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (2 * Real.pi)
    rw [sub_self, sub_zero] at hRefl
    have hOdd : ∀ t : ℝ, (s : ℝ) * Real.sin (2 * Real.pi - t) * Real.exp (κ * Real.cos (2 * Real.pi - t)) =
        -((s : ℝ) * Real.sin t * Real.exp (κ * Real.cos t)) := fun t => by
      rw [Real.sin_two_pi_sub, Real.cos_two_pi_sub]; ring
    simp_rw [hOdd, intervalIntegral.integral_neg] at hRefl
    linarith
  apply Complex.ext
  · rw [Complex.ofReal_re]
    change Complex.reCLM (∫ u : U1, u1Char s u * (Real.exp (κ * u1Cos u) : ℂ) ∂u1HaarMeasure) = _
    rw [← Complex.reCLM.integral_comp_comm hInt]
    exact integral_congr_ae (Filter.Eventually.of_forall hReEq)
  · rw [Complex.ofReal_im]
    change Complex.imCLM (∫ u : U1, u1Char s u * (Real.exp (κ * u1Cos u) : ℂ) ∂u1HaarMeasure) = 0
    rw [← Complex.imCLM.integral_comp_comm hInt]
    exact hImZero

/-- **Exact `β = 0` Charge-`q` Wilson-Loop Factorization (`∀ q ≥ 1, κ ∈ ℝ`):**
For any charge `q ≥ 1` and any `{-1, 0, 1}`-valued current `J` on `Λ_L`, the Wilson loop of
charge `r = q` factorizes as `Re⟨W_{q, J}⟩_{L, q, 0, κ} = (I₁(κ) / Z₁(κ))^|supp J|`. -/
theorem u1ChargeQUnitaryWilsonExpectRe_beta_zero_charge_q (L : Fin 4 → ℕ) (q : ℕ) [NeZero q] (κ : ℝ)
    {J : BCochain ℤ L 1} (hJ : ∀ e : BoxCell L 1, J e = 0 ∨ J e = 1 ∨ J e = -1) :
    u1ChargeQUnitaryWilsonExpectRe L q 0 κ (q : ℤ) J =
      (i1HiggsR κ / z1HiggsR κ) ^
        ((Finset.univ : Finset (BoxCell L 1)).filter (fun e => J e ≠ 0)).card := by
  rw [← u1ChargeQUnitaryWilsonExpect_re_eq]; unfold u1ChargeQUnitaryWilsonExpect
  rw [u1ChargeQUnitaryZ_beta_zero L q κ]
  have hScale : ∀ {s : ℤ}, (s = 1 ∨ s = -1) →
      ∫ u : U1, u1Char ((q : ℤ) * s) u * (higgsLinkWeight q κ u : ℂ) ∂u1HaarMeasure = (i1HiggsR κ : ℂ) := by
    intro s hs
    have hEq : (fun u : U1 => u1Char ((q : ℤ) * s) u * (higgsLinkWeight q κ u : ℂ)) =
        fun u : U1 => u1Char s (q • u) * (Real.exp (κ * u1Cos (q • u)) : ℂ) := funext fun u => by
      unfold higgsLinkWeight; congr 1
      rw [mul_comm (q : ℤ) s, ← u1Char_zsmul, natCast_zsmul]
    rw [hEq]
    let g : U1 → ℂ := fun v => u1Char s v * (Real.exp (κ * u1Cos v) : ℂ)
    have hgCont : Continuous g := (continuous_u1Char s).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_u1Cos)))
    have hIntQ : Integrable (fun u : U1 => g (q • u)) u1HaarMeasure :=
      (hgCont.comp (continuous_id.nsmul q)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hIntG : Integrable g u1HaarMeasure :=
      hgCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hEqInt : ∫ u : U1, g (q • u) ∂u1HaarMeasure = ∫ v : U1, g v ∂u1HaarMeasure := by
      apply Complex.ext
      · change Complex.reCLM (∫ u : U1, g (q • u) ∂u1HaarMeasure) = Complex.reCLM (∫ v : U1, g v ∂u1HaarMeasure)
        rw [← Complex.reCLM.integral_comp_comm hIntQ, ← Complex.reCLM.integral_comp_comm hIntG]
        exact integral_u1Haar_nsmul q (fun v => (g v).re) (Complex.continuous_re.comp hgCont)
      · change Complex.imCLM (∫ u : U1, g (q • u) ∂u1HaarMeasure) = Complex.imCLM (∫ v : U1, g v ∂u1HaarMeasure)
        rw [← Complex.imCLM.integral_comp_comm hIntQ, ← Complex.imCLM.integral_comp_comm hIntG]
        exact integral_u1Haar_nsmul q (fun v => (g v).im) (Complex.continuous_im.comp hgCont)
    exact hEqInt.trans (integral_u1Char_pm_one_higgs κ hs)
  have hNum : ∫ A : BoxConfig4D L,
      boxWilsonLoop L (q : ℤ) J A * (u1ChargeQUnitaryWeight L q 0 κ A : ℂ) ∂(μBox4D L) =
      ∏ e : BoxCell L 1, ((if J e = 0 then z1HiggsR κ else i1HiggsR κ : ℝ) : ℂ) := by
    have hProd : ∀ A : BoxConfig4D L,
        boxWilsonLoop L (q : ℤ) J A * (u1ChargeQUnitaryWeight L q 0 κ A : ℂ) =
          ∏ e : BoxCell L 1, (u1Char ((q : ℤ) * J e) (A e) * (higgsLinkWeight q κ (A e) : ℂ)) := fun A => by
      unfold boxWilsonLoop u1ChargeQUnitaryWeight
      simp_rw [hatVillainR_zero, Finset.prod_const_one, one_mul, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    simp_rw [hProd]; unfold μBox4D
    rw [integral_fintype_prod_eq_prod (f := fun (e : BoxCell L 1) (u : U1) =>
      u1Char ((q : ℤ) * J e) u * (higgsLinkWeight q κ u : ℂ))]
    refine Finset.prod_congr rfl fun e _ => ?_
    rcases hJ e with h0 | h1 | hm1
    · rw [h0, if_pos rfl, mul_zero]
      simp_rw [show ∀ u : U1, u1Char 0 u = 1 from fun u => by
        induction u using QuotientAddGroup.induction_on with | H t => rw [u1Char_coe]; simp, one_mul]
      have hC := Complex.ofRealCLM.integral_comp_comm
        ((continuous_higgsLinkWeight q κ).integrable_of_hasCompactSupport
          (μ := u1HaarMeasure) (HasCompactSupport.of_compactSpace _))
      exact hC.trans (by change ((∫ u : U1, higgsLinkWeight q κ u ∂u1HaarMeasure : ℝ) : ℂ) = _; rw [integral_higgsLinkWeight])
    · rw [h1, if_neg one_ne_zero]; exact hScale (Or.inl rfl)
    · rw [hm1, if_neg (by norm_num)]; exact hScale (Or.inr rfl)
  rw [hNum, ← Complex.ofReal_prod, Complex.div_ofReal_re, Complex.ofReal_re]
  have hZne : z1HiggsR κ ≠ 0 := (z1HiggsR_pos κ).ne'
  rw [show (z1HiggsR κ) ^ Fintype.card (BoxCell L 1) = ∏ _e : BoxCell L 1, z1HiggsR κ by simp,
    ← Finset.prod_div_distrib,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : BoxCell L 1 => J e ≠ 0)]
  have h1 : ∏ e ∈ Finset.univ.filter (fun e : BoxCell L 1 => J e ≠ 0),
      (if J e = 0 then z1HiggsR κ else i1HiggsR κ) / z1HiggsR κ =
      ∏ e ∈ Finset.univ.filter (fun e : BoxCell L 1 => J e ≠ 0), (i1HiggsR κ / z1HiggsR κ) :=
    Finset.prod_congr rfl fun e he => by rw [if_neg (Finset.mem_filter.mp he).2]
  have h2 : ∏ e ∈ Finset.univ.filter (fun e : BoxCell L 1 => ¬ J e ≠ 0),
      (if J e = 0 then z1HiggsR κ else i1HiggsR κ) / z1HiggsR κ = 1 :=
    Finset.prod_eq_one fun e he => by rw [if_pos (not_not.mp (Finset.mem_filter.mp he).2), div_self hZne]
  rw [h1, h2, mul_one, Finset.prod_const]

end
end SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D
