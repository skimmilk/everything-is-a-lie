/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# 1D and Multi-Variable Vertical-Line Cauchy Shift on Right-Half-Plane Polytubes

Establishes vertical-line contour independence for the multi-variable inverse Laplace transform on
`RightPolytube ι := {z : ι → ℂ | ∀ i, 0 < (z i).re}`:

1. `integral_inv_sq_add_sq`, `integrable_inv_sq_add_sq`: exact `1 / (σ² + t²)` integral `π / σ`.
2. `integral_vertical_line_shift_eq`: 1D Cauchy rectangle shift from `Re z = a` to `Re z = b`.
3. `polytubeInvLaplaceAt`, `polytubeInvLaplace`, `polytubeInvLaplace_indep_sigma`:
   full multi-variable contour independence across all `σ : ι → ℝ` with `∀ i, 0 < σ i`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

/-! ### 1. Elementary `1 / (σ² + t²)` Integrability and 1D Cauchy Vertical-Line Shift -/

lemma integral_inv_sq_add_sq {σ : ℝ} (hσ : 0 < σ) :
    ∫ t : ℝ, (σ ^ 2 + t ^ 2)⁻¹ = Real.pi / σ := by
  have h1 : (fun t : ℝ => (σ ^ 2 + t ^ 2)⁻¹) = fun t => (σ ^ 2)⁻¹ * (1 + (σ⁻¹ * t) ^ 2)⁻¹ := by
    funext t; field_simp [hσ.ne']
  rw [h1, integral_const_mul, Measure.integral_comp_mul_left (fun s : ℝ => (1 + s ^ 2)⁻¹) σ⁻¹,
    inv_inv, abs_of_pos hσ, smul_eq_mul, integral_univ_inv_one_add_sq]
  field_simp [hσ.ne']

lemma integrable_inv_sq_add_sq {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ => (σ ^ 2 + t ^ 2)⁻¹) volume := by
  have h1 : (fun t : ℝ => (σ ^ 2 + t ^ 2)⁻¹) = fun t => (σ ^ 2)⁻¹ * (1 + (σ⁻¹ * t) ^ 2)⁻¹ := by
    funext t; field_simp [hσ.ne']
  rw [h1]
  have hi : Integrable (fun s : ℝ => (1 + s ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have hcomp : Integrable (fun t : ℝ => (1 + (σ⁻¹ * t) ^ 2)⁻¹) volume :=
    hi.comp_mul_left' (inv_ne_zero hσ.ne')
  exact hcomp.const_mul (σ ^ 2)⁻¹

/-- **1D Vertical-Line Cauchy Shift:** if `g` is holomorphic on `{Re z > 0}` and
`‖g (s + i t)‖ ≤ K / (s² + t²)` on the strip `s ∈ [a, b]` (`0 < a, b`), then the inverse Laplace
integral along `Re z = a` equals the integral along `Re z = b`. -/
theorem integral_vertical_line_shift_eq {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.re})
    {a b K : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K)
    (hbd : ∀ s ∈ Set.uIcc a b, ∀ t : ℝ, ‖g ((s : ℂ) + (t : ℂ) * I)‖ ≤ K * (s ^ 2 + t ^ 2)⁻¹)
    (u : ℝ) :
    (∫ t : ℝ, g ((a : ℂ) + (t : ℂ) * I) * Complex.exp (((a : ℂ) + (t : ℂ) * I) * (u : ℂ))) =
      ∫ t : ℝ, g ((b : ℂ) + (t : ℂ) * I) * Complex.exp (((b : ℂ) + (t : ℂ) * I) * (u : ℂ)) := by
  suffices hle : ∀ {x y : ℝ}, 0 < x → x ≤ y →
      (∀ s ∈ Set.Icc x y, ∀ t : ℝ, ‖g ((s : ℂ) + (t : ℂ) * I)‖ ≤ K * (s ^ 2 + t ^ 2)⁻¹) →
      (∫ t : ℝ, g ((x : ℂ) + (t : ℂ) * I) * Complex.exp (((x : ℂ) + (t : ℂ) * I) * (u : ℂ))) =
      ∫ t : ℝ, g ((y : ℂ) + (t : ℂ) * I) * Complex.exp (((y : ℂ) + (t : ℂ) * I) * (u : ℂ)) by
    rcases le_total a b with hab | hba
    · exact hle ha hab fun s hs t => hbd s (by rwa [Set.uIcc_of_le hab]) t
    · exact (hle hb hba fun s hs t => hbd s (by rwa [Set.uIcc_of_ge hba]) t).symm
  intro x y hx hxy hbd'
  let G : ℂ → ℂ := fun z => g z * Complex.exp (z * (u : ℂ))
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} :=
    hg_diff.mul (Complex.differentiable_exp.comp (differentiable_id.mul (differentiable_const _))).differentiableOn
  have hG_bd (s : ℝ) (hs : s ∈ Set.Icc x y) (t : ℝ) :
      ‖G ((s : ℂ) + (t : ℂ) * I)‖ ≤ (K * Real.exp (y * |u|)) * (s ^ 2 + t ^ 2)⁻¹ := by
    dsimp only [G]
    rw [norm_mul, Complex.norm_exp]
    have hre : (((s : ℂ) + (t : ℂ) * I) * (u : ℂ)).re = s * u := by simp
    rw [hre]
    have hs_pos : 0 < s := lt_of_lt_of_le hx hs.1
    have hsu : s * u ≤ y * |u| := by
      calc s * u ≤ s * |u| := mul_le_mul_of_nonneg_left (le_abs_self u) hs_pos.le
        _ ≤ y * |u| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg u)
    calc ‖g ((s : ℂ) + (t : ℂ) * I)‖ * Real.exp (s * u)
        ≤ (K * (s ^ 2 + t ^ 2)⁻¹) * Real.exp (y * |u|) :=
          mul_le_mul (hbd' s hs t) (Real.exp_le_exp.mpr hsu) (Real.exp_pos _).le (by positivity)
      _ = (K * Real.exp (y * |u|)) * (s ^ 2 + t ^ 2)⁻¹ := by ring
  have hG_int (s : ℝ) (hs : s ∈ Set.Icc x y) :
      Integrable (fun t : ℝ => G ((s : ℂ) + (t : ℂ) * I)) volume := by
    have hs_pos : 0 < s := lt_of_lt_of_le hx hs.1
    have hcont : Continuous (fun t : ℝ => G ((s : ℂ) + (t : ℂ) * I)) :=
      (hG_diff.continuousOn).comp_continuous (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun t => by simp [hs_pos]
    exact ((integrable_inv_sq_add_sq hs_pos).const_mul (K * Real.exp (y * |u|))).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun t => hG_bd s hs t)
  have hrect (R : ℝ) (_hR : 0 < R) :
      (∫ s in x..y, G ((s : ℂ) + ((-R : ℝ) : ℂ) * I)) - (∫ s in x..y, G ((s : ℂ) + (R : ℂ) * I)) +
      I * (∫ t in (-R)..R, G ((y : ℂ) + (t : ℂ) * I)) - I * (∫ t in (-R)..R, G ((x : ℂ) + (t : ℂ) * I)) = 0 := by
    let z₀ : ℂ := (x : ℂ) + ((-R : ℝ) : ℂ) * I
    let w₀ : ℂ := (y : ℂ) + (R : ℂ) * I
    have hz_re : z₀.re = x := by simp [z₀]
    have hz_im : z₀.im = -R := by simp [z₀]
    have hw_re : w₀.re = y := by simp [w₀]
    have hw_im : w₀.im = R := by simp [w₀]
    have hsub : z₀.Rectangle w₀ ⊆ {z : ℂ | 0 < z.re} := fun z hz => by
      have h1 : z.re ∈ Set.uIcc z₀.re w₀.re := hz.1
      rw [hz_re, hw_re, Set.uIcc_of_le hxy] at h1
      exact lt_of_lt_of_le hx h1.1
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z₀ w₀ (hG_diff.mono hsub)
    simpa [hz_re, hz_im, hw_re, hw_im, smul_eq_mul] using h0
  have hhoriz_zero (c : ℝ) (hc : c = 1 ∨ c = -1) :
      Tendsto (fun n : ℕ => ∫ s in x..y, G ((s : ℂ) + ((c * ((n : ℝ) + 1) : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle_n (n : ℕ) :
        ‖∫ s in x..y, G ((s : ℂ) + ((c * ((n : ℝ) + 1) : ℝ) : ℂ) * I)‖ ≤
          (K * Real.exp (y * |u|) * (y - x)) * (((n : ℝ) + 1) ^ 2)⁻¹ := by
      have hc2 : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
      have hbd_s : ∀ s ∈ Set.Ioc x y,
          ‖G ((s : ℂ) + ((c * ((n : ℝ) + 1) : ℝ) : ℂ) * I)‖ ≤
            (K * Real.exp (y * |u|)) * (((n : ℝ) + 1) ^ 2)⁻¹ := fun s hs => by
        refine (hG_bd s ⟨hs.1.le, hs.2⟩ _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hpos : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
        refine inv_anti₀ hpos ?_
        have hsq : (c * ((n : ℝ) + 1)) ^ 2 = ((n : ℝ) + 1) ^ 2 := by rw [mul_pow, hc2, one_mul]
        rw [hsq]; linarith [sq_nonneg s]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
        (C := (K * Real.exp (y * |u|)) * (((n : ℝ) + 1) ^ 2)⁻¹)
        (fun s hs => by rw [Set.uIoc_of_le hxy] at hs; exact hbd_s s hs)
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hint
      linarith
    refine squeeze_zero (fun _ => norm_nonneg _) hle_n ?_
    have hinv : Tendsto (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [one_div, inv_pow] using h1.pow 2
    simpa using hinv.const_mul (K * Real.exp (y * |u|) * (y - x))
  have htop := hhoriz_zero 1 (Or.inl rfl)
  have hbot := hhoriz_zero (-1) (Or.inr rfl)
  have hrad_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hneg_atBot : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hrad_atTop
  have hvy := intervalIntegral_tendsto_integral (hG_int y ⟨hxy, le_rfl⟩) hneg_atBot hrad_atTop
  have hvx := intervalIntegral_tendsto_integral (hG_int x ⟨le_rfl, hxy⟩) hneg_atBot hrad_atTop
  have hlim_comb : Tendsto (fun n : ℕ =>
      (∫ s in x..y, G ((s : ℂ) + ((-((n : ℝ) + 1) : ℝ) : ℂ) * I)) -
      (∫ s in x..y, G ((s : ℂ) + ((((n : ℝ) + 1) : ℝ) : ℂ) * I)) +
      I * (∫ t in (-((n : ℝ) + 1))..((n : ℝ) + 1), G ((y : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-((n : ℝ) + 1))..((n : ℝ) + 1), G ((x : ℂ) + (t : ℂ) * I)))
      atTop (𝓝 (0 - 0 + I * (∫ t : ℝ, G ((y : ℂ) + (t : ℂ) * I)) - I * (∫ t : ℝ, G ((x : ℂ) + (t : ℂ) * I)))) := by
    have hbot' : Tendsto (fun n : ℕ => ∫ s in x..y, G ((s : ℂ) + ((-((n : ℝ) + 1) : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
      simpa using hbot
    have htop' : Tendsto (fun n : ℕ => ∫ s in x..y, G ((s : ℂ) + ((((n : ℝ) + 1) : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
      simpa using htop
    exact ((hbot'.sub htop').add (hvy.const_mul I)).sub (hvx.const_mul I)
  have hzero_seq : (fun n : ℕ =>
      (∫ s in x..y, G ((s : ℂ) + ((-((n : ℝ) + 1) : ℝ) : ℂ) * I)) -
      (∫ s in x..y, G ((s : ℂ) + ((((n : ℝ) + 1) : ℝ) : ℂ) * I)) +
      I * (∫ t in (-((n : ℝ) + 1))..((n : ℝ) + 1), G ((y : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-((n : ℝ) + 1))..((n : ℝ) + 1), G ((x : ℂ) + (t : ℂ) * I))) = fun _ => 0 :=
    funext fun n => hrect ((n : ℝ) + 1) (by positivity)
  have heq0 := tendsto_nhds_unique (hlim_comb.congr (congr_fun hzero_seq)) tendsto_const_nhds
  have hmul : I * ((∫ t : ℝ, G ((y : ℂ) + (t : ℂ) * I)) - ∫ t : ℝ, G ((x : ℂ) + (t : ℂ) * I)) = 0 := by
    linear_combination heq0
  have hsub0 : (∫ t : ℝ, G ((y : ℂ) + (t : ℂ) * I)) - ∫ t : ℝ, G ((x : ℂ) + (t : ℂ) * I) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero
  exact (sub_eq_zero.mp hsub0).symm

/-! ### 2. Multi-Variable Polytube Inverse Laplace Transform & Contour Independence -/

/-- Open right-half-plane polytube `{z : ι → ℂ | ∀ i, 0 < (z i).re}`. -/
def RightPolytube (ι : Type*) : Set (ι → ℂ) := {z | ∀ i, 0 < (z i).re}

lemma isOpen_rightPolytube {ι : Type*} [Finite ι] : IsOpen (RightPolytube ι) := by
  have heq : RightPolytube ι = ⋂ i : ι, (fun z : ι → ℂ => (z i).re) ⁻¹' Set.Ioi 0 := by
    ext z; simp [RightPolytube]
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioi.preimage (Complex.continuous_re.comp (continuous_apply i))

/-- Vertical-line inverse Laplace transform of `H` along `Re z = σ` at `u : ι → ℝ`. -/
def polytubeInvLaplaceAt {ι : Type*} [Fintype ι] (H : (ι → ℂ) → ℂ) (σ : ι → ℝ) (u : ι → ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ *
    ∫ t : ι → ℝ, H (fun i => (σ i : ℂ) + (t i : ℂ) * I) *
      Complex.exp (∑ i : ι, ((σ i : ℂ) + (t i : ℂ) * I) * (u i : ℂ))

/-- Canonical inverse Laplace transform (`σ = 1`). -/
def polytubeInvLaplace {ι : Type*} [Fintype ι] (H : (ι → ℂ) → ℂ) (u : ι → ℝ) : ℂ :=
  polytubeInvLaplaceAt H (fun _ => 1) u

lemma polytube_integrand_integrable {ι : Type*} [Fintype ι] {H : (ι → ℂ) → ℂ}
    (hH_diff : DifferentiableOn ℂ H (RightPolytube ι))
    {C : ℝ} {M : ℕ}
    (hH_bd : ∀ (σ t : ι → ℝ), (∀ i, 0 < σ i) →
      ‖H (fun i => (σ i : ℂ) + (t i : ℂ) * I)‖ ≤
        C * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (t i) ^ 2)⁻¹)
    {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) (u : ι → ℝ) :
    Integrable (fun t : ι → ℝ => H (fun i => (σ i : ℂ) + (t i : ℂ) * I) *
      Complex.exp (∑ i : ι, ((σ i : ℂ) + (t i : ℂ) * I) * (u i : ℂ))) volume := by
  have hcont_H : Continuous (fun t : ι → ℝ => H (fun i => (σ i : ℂ) + (t i : ℂ) * I)) :=
    hH_diff.continuousOn.comp_continuous (continuous_pi fun i => by fun_prop) fun t i => by simp [hσ i]
  have hcont_exp : Continuous (fun t : ι → ℝ =>
      Complex.exp (∑ i : ι, ((σ i : ℂ) + (t i : ℂ) * I) * (u i : ℂ))) :=
    Complex.continuous_exp.comp (continuous_finsetSum Finset.univ fun i _ => by fun_prop)
  have hprod_int : Integrable (fun t : ι → ℝ => ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (t i) ^ 2)⁻¹) volume :=
    Integrable.fintype_prod fun i => (integrable_inv_sq_add_sq (hσ i)).const_mul _
  refine (hprod_int.const_mul (C * Real.exp (∑ i : ι, σ i * u i))).mono'
    (hcont_H.mul hcont_exp).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (∑ i : ι, ((σ i : ℂ) + (t i : ℂ) * I) * (u i : ℂ)).re = ∑ i : ι, σ i * u i := by
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun i _ => by simp
  rw [hre]
  calc ‖H (fun i => (σ i : ℂ) + (t i : ℂ) * I)‖ * Real.exp (∑ i : ι, σ i * u i)
      ≤ (C * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (t i) ^ 2)⁻¹) * Real.exp (∑ i : ι, σ i * u i) :=
        mul_le_mul_of_nonneg_right (hH_bd σ t hσ) (Real.exp_pos _).le
    _ = C * Real.exp (∑ i : ι, σ i * u i) * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (t i) ^ 2)⁻¹ := by ring

private def piSplitAtEquiv {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    (ι → ℝ) ≃ᵐ ℝ × ({i : ι // i ≠ i₀} → ℝ) where
  toFun f := (f i₀, fun i => f i.1)
  invFun p i := if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
  left_inv f := funext fun i => by by_cases h : i = i₀; subst h; simp; simp [h]
  right_inv := fun ⟨s, y⟩ => by ext; simp; next j => simp [j.2]
  measurable_toFun := (measurable_pi_apply i₀).prodMk
    (measurable_pi_lambda _ fun j => measurable_pi_apply j.1)
  measurable_invFun := measurable_pi_lambda _ fun i => by
    change Measurable (fun p : ℝ × ({j : ι // j ≠ i₀} → ℝ) => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩)
    by_cases h : i = i₀
    · simp only [h, ↓reduceDIte]; exact measurable_fst
    · simp only [h, ↓reduceDIte]; exact (measurable_pi_apply (⟨i, h⟩ : {j : ι // j ≠ i₀})).comp measurable_snd

private lemma measurePreserving_piSplitAt {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    MeasurePreserving (piSplitAtEquiv i₀) volume (volume.prod volume) := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e_raw : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  let e_fin : ι ≃ Fin (n + 1) := e_raw.trans (Equiv.swap (e_raw i₀) 0)
  have he0 : e_fin i₀ = 0 := by simp [e_fin]
  let e_sub : Fin n ≃ {i : ι // i ≠ i₀} :=
    { toFun := fun j => ⟨e_fin.symm j.succ, fun h => by
        have := congr_arg e_fin h; simp [he0] at this⟩
      invFun := fun i => (e_fin i.1).pred (fun h => i.2 (e_fin.injective (by rwa [he0])))
      left_inv := fun j => by simp
      right_inv := fun i => Subtype.ext (by
        have hne : e_fin i.1 ≠ 0 := fun h => i.2 (e_fin.injective (by rwa [he0]))
        simp [Fin.succ_pred _ hne]) }
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_fin) volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) e_fin
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
      volume (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have h3 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_sub) volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) e_sub
  have hcomp := ((MeasurePreserving.id volume).prod h3).comp (h2.comp h1)
  refine ⟨(piSplitAtEquiv i₀).measurable, ?_⟩
  have hfeq : (piSplitAtEquiv i₀ : (ι → ℝ) → ℝ × ({i : ι // i ≠ i₀} → ℝ)) =
      (Prod.map id (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_sub)) ∘
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ∘
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_fin)) := by
    funext f
    apply Prod.ext
    · change f i₀ = (Equiv.piCongrLeft (fun _ => ℝ) e_fin f) 0
      rw [← he0, Equiv.piCongrLeft_apply_apply]
    · funext j
      change f j.1 = (Equiv.piCongrLeft (fun _ => ℝ) e_sub (fun k : Fin n =>
        (Equiv.piCongrLeft (fun _ => ℝ) e_fin f) k.succ)) j
      have hj := Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e_sub
        (fun k : Fin n => (Equiv.piCongrLeft (fun _ => ℝ) e_fin f) k.succ) (e_sub.symm j)
      rw [e_sub.apply_symm_apply] at hj
      rw [hj]
      have hne : e_fin j.1 ≠ 0 := fun h => j.2 (e_fin.injective (by rwa [he0]))
      have hsucc : (e_sub.symm j).succ = e_fin j.1 := Fin.succ_pred _ hne
      rw [hsucc, Equiv.piCongrLeft_apply_apply]
  rw [hfeq]; exact hcomp.map_eq

/-- **Single-Coordinate Contour Independence** of `polytubeInvLaplaceAt`. -/
private lemma polytubeInvLaplaceAt_update_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) → ℂ} (hH_diff : DifferentiableOn ℂ H (RightPolytube ι))
    {C : ℝ} {M : ℕ} (hC : 0 ≤ C)
    (hH_bd : ∀ (σ t : ι → ℝ), (∀ i, 0 < σ i) →
      ‖H (fun i => (σ i : ℂ) + (t i : ℂ) * I)‖ ≤
        C * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (t i) ^ 2)⁻¹)
    {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) (i₀ : ι) {b : ℝ} (hb : 0 < b) (u : ι → ℝ) :
    polytubeInvLaplaceAt H (Function.update σ i₀ b) u = polytubeInvLaplaceAt H σ u := by
  unfold polytubeInvLaplaceAt; congr 1
  have hσb : ∀ i, 0 < Function.update σ i₀ b i := fun i => by
    by_cases hi : i = i₀; subst hi; simpa using hb; simpa [hi] using hσ i
  let E : (ι → ℝ) ≃ᵐ ℝ × ({i : ι // i ≠ i₀} → ℝ) := piSplitAtEquiv i₀
  have hmpE : MeasurePreserving E volume (volume.prod volume) := measurePreserving_piSplitAt i₀
  have hrew (τ : ι → ℝ) (hτ : ∀ i, 0 < τ i) :
      (∫ t : ι → ℝ, H (fun i => (τ i : ℂ) + (t i : ℂ) * I) *
        Complex.exp (∑ i : ι, ((τ i : ℂ) + (t i : ℂ) * I) * (u i : ℂ))) =
      ∫ y : {i : ι // i ≠ i₀} → ℝ, ∫ s : ℝ,
        H (fun i => (τ i : ℂ) + ((E.symm (s, y) i : ℝ) : ℂ) * I) *
        Complex.exp (∑ i : ι, ((τ i : ℂ) + ((E.symm (s, y) i : ℝ) : ℂ) * I) * (u i : ℂ)) := by
    have hint := polytube_integrand_integrable hH_diff hH_bd hτ u
    rw [← hmpE.symm.integral_comp' (f := E.symm)]
    have hint' : Integrable (fun q : ℝ × ({i : ι // i ≠ i₀} → ℝ) =>
        H (fun i => (τ i : ℂ) + ((E.symm q i : ℝ) : ℂ) * I) *
        Complex.exp (∑ i : ι, ((τ i : ℂ) + ((E.symm q i : ℝ) : ℂ) * I) * (u i : ℂ))) (volume.prod volume) :=
      (hmpE.symm.integrable_comp_emb E.symm.measurableEmbedding).mpr hint
    exact integral_prod_symm _ hint'
  rw [hrew (Function.update σ i₀ b) hσb, hrew σ hσ]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  let zRest : ι → ℂ := fun i => (σ i : ℂ) + ((E.symm (0, y) i : ℝ) : ℂ) * I
  let g : ℂ → ℂ := fun w => H (Function.update zRest i₀ w)
  have hE_at (s : ℝ) (i : ι) :
      E.symm (s, y) i = if h : i = i₀ then s else y ⟨i, h⟩ := rfl
  have harg (τ : ι → ℝ) (hτ : ∀ i, i ≠ i₀ → τ i = σ i) (s : ℝ) :
      (fun i : ι => (τ i : ℂ) + ((E.symm (s, y) i : ℝ) : ℂ) * I) =
        Function.update zRest i₀ ((τ i₀ : ℂ) + (s : ℂ) * I) := by
    funext i; by_cases hi : i = i₀
    · subst hi; simp [hE_at]
    · simp [zRest, hi, hτ i hi, hE_at]
  have hexp_split (τ : ι → ℝ) (hτ : ∀ i, i ≠ i₀ → τ i = σ i) (s : ℝ) :
      Complex.exp (∑ i : ι, ((τ i : ℂ) + ((E.symm (s, y) i : ℝ) : ℂ) * I) * (u i : ℂ)) =
        Complex.exp (∑ i ∈ Finset.univ.erase i₀, zRest i * (u i : ℂ)) *
        Complex.exp (((τ i₀ : ℂ) + (s : ℂ) * I) * (u i₀ : ℂ)) := by
    rw [← Complex.exp_add, ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun i hi => by
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp [zRest, hne, hτ i hne, hE_at]
    · simp [hE_at]
  have hLHS_rew : (fun s : ℝ => H (fun i => ((Function.update σ i₀ b i : ℝ) : ℂ) + ((E.symm (s, y) i : ℝ) : ℂ) * I) *
        Complex.exp (∑ i : ι, (((Function.update σ i₀ b i : ℝ) : ℂ) + ((E.symm (s, y) i : ℝ) : ℂ) * I) * (u i : ℂ))) =
      fun s : ℝ => Complex.exp (∑ i ∈ Finset.univ.erase i₀, zRest i * (u i : ℂ)) *
        (g ((b : ℂ) + (s : ℂ) * I) * Complex.exp (((b : ℂ) + (s : ℂ) * I) * (u i₀ : ℂ))) := by
    funext s
    rw [harg (Function.update σ i₀ b) (fun i hi => Function.update_of_ne hi _ _) s,
      hexp_split (Function.update σ i₀ b) (fun i hi => Function.update_of_ne hi _ _) s, Function.update_self]
    dsimp only [g]; ring
  have hRHS_rew : (fun s : ℝ => H (fun i => (σ i : ℂ) + ((E.symm (s, y) i : ℝ) : ℂ) * I) *
        Complex.exp (∑ i : ι, ((σ i : ℂ) + ((E.symm (s, y) i : ℝ) : ℂ) * I) * (u i : ℂ))) =
      fun s : ℝ => Complex.exp (∑ i ∈ Finset.univ.erase i₀, zRest i * (u i : ℂ)) *
        (g ((σ i₀ : ℂ) + (s : ℂ) * I) * Complex.exp (((σ i₀ : ℂ) + (s : ℂ) * I) * (u i₀ : ℂ))) := by
    funext s
    rw [harg σ (fun _ _ => rfl) s, hexp_split σ (fun _ _ => rfl) s]
    dsimp only [g]; ring
  dsimp only
  rw [hLHS_rew, hRHS_rew, integral_const_mul, integral_const_mul]; congr 1
  have hg_diff : DifferentiableOn ℂ g {w : ℂ | 0 < w.re} := fun w hw => by
    have hmap : DifferentiableAt ℂ (fun ζ : ℂ => Function.update zRest i₀ ζ) w :=
      differentiableAt_pi.mpr fun i => by
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self]; exact differentiableAt_id
        · simp only [Function.update_of_ne hi]; exact differentiableAt_const _
    have hmem : Function.update zRest i₀ w ∈ RightPolytube ι := fun i => by
      by_cases hi : i = i₀
      · subst hi; simpa using hw
      · simp [zRest, hi, hσ i]
    exact ((hH_diff.differentiableAt (isOpen_rightPolytube.mem_nhds hmem)).comp w hmap).differentiableWithinAt
  let m0 : ℝ := min b (σ i₀)
  have hm0 : 0 < m0 := lt_min hb (hσ i₀)
  let K : ℝ := C * (1 + m0⁻¹) ^ M *
    ∏ i ∈ Finset.univ.erase i₀, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (E.symm (0, y) i) ^ 2)⁻¹
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC (by positivity))
    (Finset.prod_nonneg fun i _ => by have := hσ i; positivity)
  refine (integral_vertical_line_shift_eq hg_diff hb (hσ i₀) hK ?_ (u i₀))
  intro s hs t
  have hs_ge : m0 ≤ s := by
    rcases le_total b (σ i₀) with h1 | h1
    · rw [Set.uIcc_of_le h1] at hs; exact (min_le_left _ _).trans hs.1
    · rw [Set.uIcc_of_ge h1] at hs; exact (min_le_right _ _).trans hs.1
  have hs_pos : 0 < s := lt_of_lt_of_le hm0 hs_ge
  have hσs : ∀ i, 0 < Function.update σ i₀ s i := fun i => by
    by_cases hi : i = i₀; subst hi; simpa using hs_pos; simpa [hi] using hσ i
  have hupd_eq : Function.update zRest i₀ ((s : ℂ) + (t : ℂ) * I) =
      fun i => ((Function.update σ i₀ s i : ℝ) : ℂ) + ((Function.update (E.symm (0, y)) i₀ t i : ℝ) : ℂ) * I := by
    funext i; by_cases hi : i = i₀
    · subst hi; simp
    · simp [zRest, hi]
  dsimp only [g]; rw [hupd_eq]
  refine (hH_bd (Function.update σ i₀ s) (Function.update (E.symm (0, y)) i₀ t) hσs).trans ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self, Function.update_self]
  have hprod_eq : (∏ i ∈ Finset.univ.erase i₀, (1 + (Function.update σ i₀ s i)⁻¹) ^ M *
        ((Function.update σ i₀ s i) ^ 2 + (Function.update (E.symm (0, y)) i₀ t i) ^ 2)⁻¹) =
      ∏ i ∈ Finset.univ.erase i₀, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (E.symm (0, y) i) ^ 2)⁻¹ :=
    Finset.prod_congr rfl fun i hi => by
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [hne]
  rw [hprod_eq]
  have hinv_le : (1 + s⁻¹) ^ M ≤ (1 + m0⁻¹) ^ M :=
    pow_le_pow_left₀ (by positivity) (by linarith [inv_anti₀ hm0 hs_ge]) M
  dsimp only [K]
  have hfac_nn : 0 ≤ (C * ∏ i ∈ Finset.univ.erase i₀, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (E.symm (0, y) i) ^ 2)⁻¹) *
      (s ^ 2 + t ^ 2)⁻¹ :=
    mul_nonneg (mul_nonneg hC (Finset.prod_nonneg fun i _ => by have := hσ i; positivity)) (by positivity)
  calc C * ((1 + s⁻¹) ^ M * (s ^ 2 + t ^ 2)⁻¹ *
        ∏ i ∈ Finset.univ.erase i₀, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (E.symm (0, y) i) ^ 2)⁻¹)
      = (1 + s⁻¹) ^ M * ((C * ∏ i ∈ Finset.univ.erase i₀, (1 + (σ i)⁻¹) ^ M *
          ((σ i) ^ 2 + (E.symm (0, y) i) ^ 2)⁻¹) * (s ^ 2 + t ^ 2)⁻¹) := by ring
    _ ≤ (1 + m0⁻¹) ^ M * ((C * ∏ i ∈ Finset.univ.erase i₀, (1 + (σ i)⁻¹) ^ M *
          ((σ i) ^ 2 + (E.symm (0, y) i) ^ 2)⁻¹) * (s ^ 2 + t ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_right hinv_le hfac_nn
    _ = C * (1 + m0⁻¹) ^ M *
          (∏ i ∈ Finset.univ.erase i₀, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (E.symm (0, y) i) ^ 2)⁻¹) *
          (s ^ 2 + t ^ 2)⁻¹ := by ring

/-- **Full Multi-Variable Contour Independence:** `polytubeInvLaplaceAt H σ u = polytubeInvLaplace H u`
for every `σ : ι → ℝ` with `∀ i, 0 < σ i`. -/
theorem polytubeInvLaplace_indep_sigma {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) → ℂ} (hH_diff : DifferentiableOn ℂ H (RightPolytube ι))
    {C : ℝ} {M : ℕ} (hC : 0 ≤ C)
    (hH_bd : ∀ (σ t : ι → ℝ), (∀ i, 0 < σ i) →
      ‖H (fun i => (σ i : ℂ) + (t i : ℂ) * I)‖ ≤
        C * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (t i) ^ 2)⁻¹)
    {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) (u : ι → ℝ) :
    polytubeInvLaplaceAt H σ u = polytubeInvLaplace H u := by
  have hind : ∀ (S : Finset ι) (τ : ι → ℝ), (∀ i, 0 < τ i) → (∀ i, i ∉ S → τ i = 1) →
      polytubeInvLaplaceAt H τ u = polytubeInvLaplace H u := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro τ _ h1
      have hτ : τ = fun _ => 1 := funext fun i => h1 i (Finset.notMem_empty i)
      rw [hτ]; rfl
    | insert a s ha ih =>
      intro τ hτ h1
      have hupd := polytubeInvLaplaceAt_update_eq hH_diff hC hH_bd hτ a zero_lt_one u
      rw [← hupd]
      refine ih (Function.update τ a 1) (fun i => by by_cases hi : i = a; subst hi; simp; simpa [hi] using hτ i)
        fun i hi => by
          by_cases hia : i = a
          · subst hia; simp
          · rw [Function.update_of_ne hia]; exact h1 i (by simp [hia, hi])
  exact hind Finset.univ σ hσ fun i hi => absurd (Finset.mem_univ i) hi

end

end SymmetryPhysics.QFT2D.Phi42D
