/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeCosineModel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Site-Tilted MLRP Stochastic Dominance and Uniformly Convex Contraction

Establishes the single-site 1D Gibbs estimates for the massive cosine-perturbed scalar potential
`W(t) = 2 κ t² + (1/2) m_γ² t² - μ cos(β t - θ)` in the uniformly convex regime
`|μ| β² < m_γ²` (`α = 4 κ + m_γ² - |μ| β² > 0`):

1. **1D MLRP stochastic dominance (`mlrp_integral_mono`):** monotone likelihood ratio implies
   first-order stochastic dominance.
2. **Tilted 1D Gibbs Lipschitz contraction (`siteTiltExpect_lipschitz`):** for any `L`-Lipschitz
   `g : ℝ → ℝ`, the tilted expectation `h ↦ ∫ g(t) ν_h(dt)` is `(L / α)`-Lipschitz.
3. **1D variance bound (`siteTilt_sq_le`):** at CP-symmetric angles `θ ∈ {0, π}`,
   `∫ t² ν_h(dt) ≤ 1 / α + (h / α)²`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- **Monotone Likelihood Ratio Property (MLRP) Stochastic Dominance:**
if `p, q` are integrable probability densities on `ℝ` with `p(y) q(x) ≥ p(x) q(y)` for all `y ≤ x`,
then `∫ u(t) p(t) dt ≤ ∫ u(t) q(t) dt` for every monotone function `u` with integrable `u p, u q`. -/
lemma mlrp_integral_mono {p q u : ℝ → ℝ}
    (hp : Integrable p volume) (hq : Integrable q volume)
    (hp1 : ∫ t, p t = 1) (hq1 : ∫ t, q t = 1)
    (hup : Integrable (fun t => u t * p t) volume)
    (huq : Integrable (fun t => u t * q t) volume)
    (hu : Monotone u) (hmlrp : ∀ x y : ℝ, y ≤ x → p x * q y ≤ p y * q x) :
    ∫ t, u t * p t ≤ ∫ t, u t * q t := by
  have hnn : ∀ z : ℝ × ℝ, 0 ≤ (u z.1 - u z.2) * (p z.2 * q z.1 - p z.1 * q z.2) := fun ⟨x, y⟩ => by
    rcases le_total y x with hyx | hxy
    · exact mul_nonneg (sub_nonneg.mpr (hu hyx)) (sub_nonneg.mpr (hmlrp x y hyx))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hu hxy)) (sub_nonpos.mpr (hmlrp y x hxy))
  have hi1 : Integrable (fun z : ℝ × ℝ => (u z.1 * q z.1) * p z.2) (volume.prod volume) := huq.mul_prod hp
  have hi2 : Integrable (fun z : ℝ × ℝ => (u z.1 * p z.1) * q z.2) (volume.prod volume) := hup.mul_prod hq
  have hi3 : Integrable (fun z : ℝ × ℝ => q z.1 * (u z.2 * p z.2)) (volume.prod volume) := hq.mul_prod hup
  have hi4 : Integrable (fun z : ℝ × ℝ => p z.1 * (u z.2 * q z.2)) (volume.prod volume) := hp.mul_prod huq
  have h12 : Integrable (fun z : ℝ × ℝ => (u z.1 * q z.1) * p z.2 - (u z.1 * p z.1) * q z.2) (volume.prod volume) :=
    hi1.sub hi2
  have h34 : Integrable (fun z : ℝ × ℝ => q z.1 * (u z.2 * p z.2) - p z.1 * (u z.2 * q z.2)) (volume.prod volume) :=
    hi3.sub hi4
  have hexp : (fun z : ℝ × ℝ => (u z.1 - u z.2) * (p z.2 * q z.1 - p z.1 * q z.2)) =
      fun z => ((u z.1 * q z.1) * p z.2 - (u z.1 * p z.1) * q z.2) -
               (q z.1 * (u z.2 * p z.2) - p z.1 * (u z.2 * q z.2)) := funext fun _ => by ring
  have hge0 : 0 ≤ ∫ z : ℝ × ℝ, (u z.1 - u z.2) * (p z.2 * q z.1 - p z.1 * q z.2) ∂(volume.prod volume) :=
    integral_nonneg hnn
  rw [hexp, integral_sub h12 h34, integral_sub hi1 hi2, integral_sub hi3 hi4,
    integral_prod_mul (f := fun x => u x * q x) (g := p),
    integral_prod_mul (f := fun x => u x * p x) (g := q),
    integral_prod_mul (f := q) (g := fun y => u y * p y),
    integral_prod_mul (f := p) (g := fun y => u y * q y), hp1, hq1] at hge0
  linarith

/-- Single-site conditional potential `W(t) = 2 κ t² + (1/2) m_γ² t² - μ cos(β t - θ)`. -/
def siteQuadCosW (κ m_γ μ β θ t : ℝ) : ℝ :=
  2 * κ * t ^ 2 + cosineSitePot m_γ μ β θ t

/-- Unnormalized tilted 1D weight `exp(-W(t) + h t)`. -/
def siteTiltWeight (κ m_γ μ β θ h t : ℝ) : ℝ :=
  Real.exp (-siteQuadCosW κ m_γ μ β θ t + h * t)

/-- Tilted 1D partition function `Z(h) = ∫ exp(-W(t) + h t) dt`. -/
def siteTiltZ (κ m_γ μ β θ h : ℝ) : ℝ :=
  ∫ t : ℝ, siteTiltWeight κ m_γ μ β θ h t

/-- Tilted 1D normalized probability density. -/
def siteTiltDensity (κ m_γ μ β θ h t : ℝ) : ℝ :=
  siteTiltWeight κ m_γ μ β θ h t / siteTiltZ κ m_γ μ β θ h

/-- Tilted 1D Gibbs expectation `∫ g(t) ν_h(dt)`. -/
def siteTiltExpect (κ m_γ μ β θ : ℝ) (g : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∫ t : ℝ, g t * siteTiltDensity κ m_γ μ β θ h t

lemma integrable_abs_pow_siteTiltWeight {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β θ h : ℝ) (k : ℕ) :
    Integrable (fun t : ℝ => |t| ^ k * siteTiltWeight κ m_γ μ β θ h t) volume := by
  have ha : 0 < m_γ ^ 2 / 4 := by positivity
  have hdom := (integrable_exp_neg_sq_mul_abs_pow ha k).const_mul (Real.exp (|μ| + h ^ 2 / m_γ ^ 2))
  refine hdom.mono'
    ((continuous_abs.pow k).mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_pow 2) |>.add
        ((continuous_const.mul (continuous_pow 2)).sub
          (continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const))))).neg.add
        (continuous_const.mul continuous_id)))).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  unfold siteTiltWeight siteQuadCosW cosineSitePot
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) k) (Real.exp_pos _).le)]
  have hcos : μ * Real.cos (β * t - θ) ≤ |μ| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg μ) (Real.abs_cos_le_one _))
  have hsq : h * t ≤ (m_γ ^ 2 / 4) * t ^ 2 + h ^ 2 / m_γ ^ 2 := by
    have h0 : 0 ≤ (m_γ / 2 * t - h / m_γ) ^ 2 := sq_nonneg _
    have h1 : (m_γ / 2 * t - h / m_γ) ^ 2 = (m_γ ^ 2 / 4) * t ^ 2 - h * t + h ^ 2 / m_γ ^ 2 := by
      field_simp [hm.ne']; ring
    linarith
  have hexp : Real.exp (-(2 * κ * t ^ 2 + ((1 / 2) * m_γ ^ 2 * t ^ 2 - μ * Real.cos (β * t - θ))) + h * t) ≤
      Real.exp (|μ| + h ^ 2 / m_γ ^ 2) * Real.exp (-(m_γ ^ 2 / 4) * t ^ 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    nlinarith [sq_nonneg t]
  have hmul := mul_le_mul_of_nonneg_left hexp (pow_nonneg (abs_nonneg t) k)
  linarith

lemma integrable_siteTiltWeight {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ) (μ β θ h : ℝ) :
    Integrable (siteTiltWeight κ m_γ μ β θ h) volume := by
  simpa using integrable_abs_pow_siteTiltWeight hκ hm μ β θ h 0

lemma siteTiltZ_pos {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ) (μ β θ h : ℝ) :
    0 < siteTiltZ κ m_γ μ β θ h := by
  unfold siteTiltZ
  set c : ℝ := Real.exp (-(2 * κ + m_γ ^ 2 / 2 + |μ| + |h|))
  have hlow : ∀ t ∈ Set.Icc (-1 : ℝ) 1, c ≤ siteTiltWeight κ m_γ μ β θ h t := fun t ht => by
    have hab : |t| ≤ 1 := abs_le.mpr ht
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
    have hcos : -(μ * Real.cos (β * t - θ)) ≤ |μ| :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg μ) (Real.abs_cos_le_one _))
    have hht : -|h| ≤ h * t := by
      have := neg_le_abs (h * t); rw [abs_mul] at this
      have := mul_le_of_le_one_right (abs_nonneg h) hab; linarith
    unfold siteTiltWeight siteQuadCosW cosineSitePot
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg m_γ])
  have hmono := setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    (integrable_siteTiltWeight hκ hm μ β θ h).integrableOn measurableSet_Icc hlow
  have hfull := setIntegral_le_integral (s := Set.Icc (-1 : ℝ) 1) (integrable_siteTiltWeight hκ hm μ β θ h)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by norm_num)] at hmono
  exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) (hmono.trans hfull)

lemma integral_siteTiltDensity {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ) (μ β θ h : ℝ) :
    ∫ t : ℝ, siteTiltDensity κ m_γ μ β θ h t = 1 := by
  unfold siteTiltDensity; rw [integral_div]; exact div_self (siteTiltZ_pos hκ hm μ β θ h).ne'

private lemma siteQuadCosW_deriv_sub_ge {κ m_γ μ β θ α : ℝ}
    (hα : α ≤ 4 * κ + m_γ ^ 2 - |μ| * β ^ 2) {s t : ℝ} (hst : s ≤ t) :
    let W' : ℝ → ℝ := fun u => (4 * κ + m_γ ^ 2) * u + μ * β * Real.sin (β * u - θ)
    α * (t - s) ≤ W' t - W' s := by
  intro W'
  have hderiv : ∀ u : ℝ, HasDerivAt (fun x => W' x - α * x)
      ((4 * κ + m_γ ^ 2) + μ * β ^ 2 * Real.cos (β * u - θ) - α) u := fun u => by
    have h1 : HasDerivAt (fun x => (4 * κ + m_γ ^ 2) * x) (4 * κ + m_γ ^ 2) u := by
      simpa using (hasDerivAt_id u).const_mul (4 * κ + m_γ ^ 2)
    have h2 : HasDerivAt (fun x => μ * β * Real.sin (β * x - θ)) (μ * β ^ 2 * Real.cos (β * u - θ)) u := by
      have ha : HasDerivAt (fun x => β * x - θ) β u := by simpa using ((hasDerivAt_id u).const_mul β).sub_const θ
      exact ((Real.hasDerivAt_sin (β * u - θ)).comp u ha |>.const_mul (μ * β)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x => α * x) α u := by simpa using (hasDerivAt_id u).const_mul α
    exact (h1.add h2).sub h3
  have hmon : Monotone (fun x => W' x - α * x) := monotone_of_deriv_nonneg
    (fun u => (hderiv u).differentiableAt) fun u => by
      rw [(hderiv u).deriv]
      have hcos : -(|μ| * β ^ 2) ≤ μ * β ^ 2 * Real.cos (β * u - θ) := by
        have h1 := neg_le_abs (μ * β ^ 2 * Real.cos (β * u - θ))
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β)] at h1
        have h2 := mul_le_of_le_one_right (mul_nonneg (abs_nonneg μ) (sq_nonneg β)) (Real.abs_cos_le_one (β * u - θ))
        linarith
      linarith
  have := hmon hst; linarith

private lemma hasDerivAt_siteQuadCosW (κ m_γ μ β θ u : ℝ) :
    HasDerivAt (siteQuadCosW κ m_γ μ β θ)
      ((4 * κ + m_γ ^ 2) * u + μ * β * Real.sin (β * u - θ)) u := by
  have h1 : HasDerivAt (fun x => 2 * κ * x ^ 2) (4 * κ * u) u :=
    ((hasDerivAt_pow 2 u).const_mul (2 * κ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x => (1 / 2) * m_γ ^ 2 * x ^ 2) (m_γ ^ 2 * u) u :=
    ((hasDerivAt_pow 2 u).const_mul ((1 / 2) * m_γ ^ 2)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun x => μ * Real.cos (β * x - θ)) (-(μ * β * Real.sin (β * u - θ))) u := by
    have ha : HasDerivAt (fun x => β * x - θ) β u := by simpa using ((hasDerivAt_id u).const_mul β).sub_const θ
    have hc := (Real.hasDerivAt_cos (β * u - θ)).comp u ha
    exact (hc.const_mul μ).congr_deriv (by ring)
  exact (h1.add (h2.sub h3)).congr_deriv (by ring)

/-- **1D Tilted Gibbs Lipschitz Contraction (`siteTiltExpect_lipschitz`):**
for `κ ≥ 0`, `m_γ > 0`, `|μ| β² < m_γ²`, `α = 4 κ + m_γ² - |μ| β² > 0`, and any `L`-Lipschitz
function `g : ℝ → ℝ`, `|siteTiltExpect g h₂ - siteTiltExpect g h₁| ≤ (L / α) * |h₂ - h₁|`. -/
theorem siteTiltExpect_lipschitz {κ m_γ μ β θ L : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (hsub : |μ| * β ^ 2 < m_γ ^ 2) (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg : ∀ x y : ℝ, |g x - g y| ≤ L * |x - y|) (h₁ h₂ : ℝ) :
    |siteTiltExpect κ m_γ μ β θ g h₂ - siteTiltExpect κ m_γ μ β θ g h₁| ≤
      (L / (4 * κ + m_γ ^ 2 - |μ| * β ^ 2)) * |h₂ - h₁| := by
  set α : ℝ := 4 * κ + m_γ ^ 2 - |μ| * β ^ 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hstep : ∀ a b : ℝ, a ≤ b →
      |siteTiltExpect κ m_γ μ β θ g b - siteTiltExpect κ m_γ μ β θ g a| ≤ (L / α) * (b - a) := by
    intro a b hab
    let p := siteTiltDensity κ m_γ μ β θ a
    let q := siteTiltDensity κ m_γ μ β θ b
    have hp_int : Integrable p volume := (integrable_siteTiltWeight hκ hm μ β θ a).div_const _
    have hq_int : Integrable q volume := (integrable_siteTiltWeight hκ hm μ β θ b).div_const _
    have hp1 : ∫ t, p t = 1 := integral_siteTiltDensity hκ hm μ β θ a
    have hq1 : ∫ t, q t = 1 := integral_siteTiltDensity hκ hm μ β θ b
    have hlip_int : ∀ (h : ℝ) (u : ℝ → ℝ) (K : ℝ), 0 ≤ K → (∀ x y, |u x - u y| ≤ K * |x - y|) →
        Integrable (fun t => u t * siteTiltDensity κ m_γ μ β θ h t) volume := fun h u K hK hu => by
      have hdom := (((integrable_abs_pow_siteTiltWeight hκ hm μ β θ h 1).const_mul K).add
        ((integrable_siteTiltWeight hκ hm μ β θ h).const_mul |u 0|)).div_const (siteTiltZ κ m_γ μ β θ h)
      have hu_cont : Continuous u := (LipschitzWith.of_dist_le_mul (K := ⟨K, hK⟩) fun x y => by
        rw [Real.dist_eq, Real.dist_eq]; exact hu x y).continuous
      have hd_cont : Continuous (siteTiltDensity κ m_γ μ β θ h) :=
        (Real.continuous_exp.comp (((continuous_const.mul (continuous_pow 2)).add
          ((continuous_const.mul (continuous_pow 2)).sub
            (continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const))))).neg.add
          (continuous_const.mul continuous_id))).div_const _
      refine hdom.mono' (hu_cont.mul hd_cont).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      have hZ := siteTiltZ_pos hκ hm μ β θ h
      unfold siteTiltDensity siteTiltWeight
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) hZ)]
      have hub : |u t| ≤ K * |t| + |u 0| := by
        have := hu t 0; simp only [sub_zero] at this
        have := abs_sub_abs_le_abs_sub (u t) (u 0); linarith
      have hmul := mul_le_mul_of_nonneg_right hub (div_pos (Real.exp_pos (-siteQuadCosW κ m_γ μ β θ t + h * t)) hZ).le
      simp only [Pi.add_apply, pow_one] at hmul ⊢
      linarith [show (K * |t| + |u 0|) * (Real.exp (-siteQuadCosW κ m_γ μ β θ t + h * t) / siteTiltZ κ m_γ μ β θ h) =
          (K * (|t| * Real.exp (-siteQuadCosW κ m_γ μ β θ t + h * t)) +
            |u 0| * Real.exp (-siteQuadCosW κ m_γ μ β θ t + h * t)) / siteTiltZ κ m_γ μ β θ h by ring]
    have hmlrp_ab : ∀ x y : ℝ, y ≤ x → p x * q y ≤ p y * q x := fun x y hyx => by
      dsimp only [p, q, siteTiltDensity, siteTiltWeight]
      rw [div_mul_div_comm, div_mul_div_comm, mul_comm (siteTiltZ κ m_γ μ β θ a)]
      refine div_le_div_of_nonneg_right ?_ (mul_nonneg (siteTiltZ_pos hκ hm μ β θ b).le (siteTiltZ_pos hκ hm μ β θ a).le)
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hgp : Integrable (fun t => g t * p t) volume := hlip_int a g L hL hg
    have hgq : Integrable (fun t => g t * q t) volume := hlip_int b g L hL hg
    have htp : Integrable (fun t => t * p t) volume := hlip_int a (fun t => t) 1 zero_le_one (fun x y => by simp)
    have htq : Integrable (fun t => t * q t) volume := hlip_int b (fun t => t) 1 zero_le_one (fun x y => by simp)
    have hup_mon : Monotone (fun t => g t + L * t) := fun x y hxy => by
      have := (abs_le.mp (hg x y)).2; rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at this; linarith
    have hum_mon : Monotone (fun t => L * t - g t) := fun x y hxy => by
      have := (abs_le.mp (hg x y)).1; rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at this; linarith
    have h1 := mlrp_integral_mono hp_int hq_int hp1 hq1
      ((hgp.add (htp.const_mul L)).congr (Eventually.of_forall fun _ => by dsimp; ring))
      ((hgq.add (htq.const_mul L)).congr (Eventually.of_forall fun _ => by dsimp; ring))
      hup_mon hmlrp_ab
    have h2 := mlrp_integral_mono hp_int hq_int hp1 hq1
      (((htp.const_mul L).sub hgp).congr (Eventually.of_forall fun _ => by dsimp; ring))
      (((htq.const_mul L).sub hgq).congr (Eventually.of_forall fun _ => by dsimp; ring))
      hum_mon hmlrp_ab
    have h1' : (∫ t, g t * p t) + L * (∫ t, t * p t) ≤ (∫ t, g t * q t) + L * (∫ t, t * q t) := by
      have he1 : (fun t => (g t + L * t) * p t) = fun t => g t * p t + L * (t * p t) := funext fun _ => by ring
      have he2 : (fun t => (g t + L * t) * q t) = fun t => g t * q t + L * (t * q t) := funext fun _ => by ring
      rw [he1, he2, integral_add hgp (htp.const_mul L), integral_add hgq (htq.const_mul L),
        integral_const_mul, integral_const_mul] at h1
      exact h1
    have h2' : L * (∫ t, t * p t) - (∫ t, g t * p t) ≤ L * (∫ t, t * q t) - (∫ t, g t * q t) := by
      have he1 : (fun t => (L * t - g t) * p t) = fun t => L * (t * p t) - g t * p t := funext fun _ => by ring
      have he2 : (fun t => (L * t - g t) * q t) = fun t => L * (t * q t) - g t * q t := funext fun _ => by ring
      rw [he1, he2, integral_sub (htp.const_mul L) hgp, integral_sub (htq.const_mul L) hgq,
        integral_const_mul, integral_const_mul] at h2
      exact h2
    set Δ : ℝ := (b - a) / α
    have hΔ_nn : 0 ≤ Δ := div_nonneg (sub_nonneg.mpr hab) hα.le
    let pShift : ℝ → ℝ := fun t => p (t - Δ)
    have hps_int : Integrable pShift volume := hp_int.comp_sub_right Δ
    have hps1 : ∫ t, pShift t = 1 := by
      change ∫ t, p (t - Δ) = 1; rw [integral_sub_right_eq_self p Δ, hp1]
    have htps_int : Integrable (fun t => t * pShift t) volume := by
      have heq : (fun t => t * p (t - Δ)) = fun t => (t - Δ) * p (t - Δ) + Δ * p (t - Δ) := funext fun _ => by ring
      rw [heq]; exact (htp.comp_sub_right Δ).add ((hp_int.comp_sub_right Δ).const_mul Δ)
    have hmlrp_shift : ∀ x y : ℝ, y ≤ x → q x * pShift y ≤ q y * pShift x := fun x y hyx => by
      dsimp only [pShift, p, q, siteTiltDensity, siteTiltWeight]
      rw [div_mul_div_comm, div_mul_div_comm, mul_comm (siteTiltZ κ m_γ μ β θ b)]
      refine div_le_div_of_nonneg_right ?_ (mul_nonneg (siteTiltZ_pos hκ hm μ β θ a).le (siteTiltZ_pos hκ hm μ β θ b).le)
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hψ_mon : Monotone (fun t => siteQuadCosW κ m_γ μ β θ t - siteQuadCosW κ m_γ μ β θ (t - Δ) - (b - a) * t) := by
        have hderiv : ∀ u : ℝ, HasDerivAt
            (fun t => siteQuadCosW κ m_γ μ β θ t - siteQuadCosW κ m_γ μ β θ (t - Δ) - (b - a) * t)
            (((4 * κ + m_γ ^ 2) * u + μ * β * Real.sin (β * u - θ)) -
              ((4 * κ + m_γ ^ 2) * (u - Δ) + μ * β * Real.sin (β * (u - Δ) - θ)) - (b - a)) u := fun u =>
          (((hasDerivAt_siteQuadCosW κ m_γ μ β θ u).sub
            (((hasDerivAt_siteQuadCosW κ m_γ μ β θ (u - Δ)).comp u ((hasDerivAt_id u).sub_const Δ)).congr_deriv (by ring))).sub
            (by simpa using (hasDerivAt_id u).const_mul (b - a)))
        refine monotone_of_deriv_nonneg (fun u => (hderiv u).differentiableAt) fun u => ?_
        rw [(hderiv u).deriv]
        have hge := siteQuadCosW_deriv_sub_ge (κ := κ) (m_γ := m_γ) (μ := μ) (β := β) (θ := θ) (α := α)
          le_rfl (show u - Δ ≤ u by linarith)
        have hαΔ : α * (u - (u - Δ)) = b - a := by dsimp [Δ]; field_simp [hα.ne']; ring
        linarith
      have := hψ_mon hyx; linarith
    have hmean_le := mlrp_integral_mono hq_int hps_int hq1 hps1 htq htps_int (fun _ _ h => h) hmlrp_shift
    have hps_mean : ∫ t, t * pShift t = (∫ t, t * p t) + Δ := by
      have heq : (fun t => t * p (t - Δ)) = fun t => (t - Δ) * p (t - Δ) + Δ * p (t - Δ) := funext fun _ => by ring
      have hsub_int : Integrable (fun t => (t - Δ) * p (t - Δ)) volume := htp.comp_sub_right Δ
      change ∫ t, t * p (t - Δ) = _
      rw [heq, integral_add hsub_int ((hp_int.comp_sub_right Δ).const_mul Δ),
        integral_const_mul, integral_sub_right_eq_self (fun t => t * p t) Δ,
        integral_sub_right_eq_self p Δ, hp1, mul_one]
    rw [hps_mean] at hmean_le
    have hmean_diff : (∫ t, t * q t) - (∫ t, t * p t) ≤ (b - a) / α := by linarith
    have habs : |siteTiltExpect κ m_γ μ β θ g b - siteTiltExpect κ m_γ μ β θ g a| ≤
        L * ((∫ t, t * q t) - (∫ t, t * p t)) :=
      abs_le.mpr ⟨by dsimp [siteTiltExpect, p, q]; linarith, by dsimp [siteTiltExpect, p, q]; linarith⟩
    have hmul := mul_le_mul_of_nonneg_left hmean_diff hL
    calc |siteTiltExpect κ m_γ μ β θ g b - siteTiltExpect κ m_γ μ β θ g a|
        ≤ L * ((b - a) / α) := habs.trans hmul
      _ = (L / α) * (b - a) := by ring
  rcases le_total h₁ h₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hstep h₁ h₂ hle
  · rw [abs_sub_comm (siteTiltExpect _ _ _ _ _ _ _), abs_sub_comm h₂ h₁,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hstep h₂ h₁ hle

/-- General 1D second-moment bound `∫ t² ν_h(dt) ≤ 1 / α + (|m(0)| + |h| / α)²` for any `θ ∈ ℝ`. -/
theorem siteTilt_sq_le_general {κ m_γ μ β θ h : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (hsub : |μ| * β ^ 2 < m_γ ^ 2) :
    siteTiltExpect κ m_γ μ β θ (fun t => t ^ 2) h ≤
      1 / (4 * κ + m_γ ^ 2 - |μ| * β ^ 2) +
        (|siteTiltExpect κ m_γ μ β θ id 0| + |h| / (4 * κ + m_γ ^ 2 - |μ| * β ^ 2)) ^ 2 := by
  set α : ℝ := 4 * κ + m_γ ^ 2 - |μ| * β ^ 2
  have hα : 0 < α := by dsimp [α]; linarith
  let p := siteTiltDensity κ m_γ μ β θ h
  set m : ℝ := ∫ t, t * p t
  let W' : ℝ → ℝ := fun u => (4 * κ + m_γ ^ 2) * u + μ * β * Real.sin (β * u - θ)
  have hp_int : Integrable p volume := (integrable_siteTiltWeight hκ hm μ β θ h).div_const _
  have htp_int : Integrable (fun t => t * p t) volume := by
    have h1 := (integrable_abs_pow_siteTiltWeight hκ hm μ β θ h 1).div_const (siteTiltZ κ m_γ μ β θ h)
    refine h1.mono' (continuous_id.mul ((Real.continuous_exp.comp
      ((continuous_const.mul (continuous_pow 2) |>.add
        ((continuous_const.mul (continuous_pow 2)).sub
          (continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const))))).neg.add
        (continuous_const.mul continuous_id))).div_const _)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have hZ := siteTiltZ_pos hκ hm μ β θ h
    unfold p siteTiltDensity siteTiltWeight
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) hZ), pow_one, mul_div_assoc]
  have ht2p_int : Integrable (fun t => t ^ 2 * p t) volume := by
    have h2 := (integrable_abs_pow_siteTiltWeight hκ hm μ β θ h 2).div_const (siteTiltZ κ m_γ μ β θ h)
    refine h2.mono' ((continuous_pow 2).mul ((Real.continuous_exp.comp
      ((continuous_const.mul (continuous_pow 2) |>.add
        ((continuous_const.mul (continuous_pow 2)).sub
          (continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const))))).neg.add
        (continuous_const.mul continuous_id))).div_const _)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have hZ := siteTiltZ_pos hκ hm μ β θ h
    unfold p siteTiltDensity siteTiltWeight
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (div_pos (Real.exp_pos _) hZ),
      sq_abs, mul_div_assoc]
  have hW'_int : Integrable (fun t => (t - m) * (W' t - h) * p t) volume := by
    have hbound : ∀ t : ℝ, |(t - m) * (W' t - h)| ≤
        (4 * κ + m_γ ^ 2) * t ^ 2 + (|m| * (4 * κ + m_γ ^ 2) + |μ * β| + |h|) * |t| +
          |m| * (|μ * β| + |h|) := fun t => by
      have hW : |W' t - h| ≤ (4 * κ + m_γ ^ 2) * |t| + (|μ * β| + |h|) := by
        dsimp [W']
        have h1 := abs_sub ((4 * κ + m_γ ^ 2) * t + μ * β * Real.sin (β * t - θ)) h
        have h2 := abs_add_le ((4 * κ + m_γ ^ 2) * t) (μ * β * Real.sin (β * t - θ))
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * κ + m_γ ^ 2), abs_mul] at h2
        have h3 := mul_le_of_le_one_right (abs_nonneg (μ * β)) (Real.abs_sin_le_one (β * t - θ))
        linarith
      have htm : |t - m| ≤ |t| + |m| := abs_sub t m
      rw [abs_mul]
      have hmul := mul_le_mul htm hW (abs_nonneg _) (by positivity)
      nlinarith [sq_abs t]
    have hdom := ((ht2p_int.const_mul (4 * κ + m_γ ^ 2)).add
      (((integrable_abs_pow_siteTiltWeight hκ hm μ β θ h 1).div_const (siteTiltZ κ m_γ μ β θ h)).const_mul
        (|m| * (4 * κ + m_γ ^ 2) + |μ * β| + |h|))).add
      (hp_int.const_mul (|m| * (|μ * β| + |h|)))
    have hcont : Continuous (fun t => (t - m) * (W' t - h) * p t) := by
      unfold p siteTiltDensity siteTiltWeight siteQuadCosW cosineSitePot W'; fun_prop
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have hp_nn : 0 ≤ p t := div_nonneg (Real.exp_pos _).le (siteTiltZ_pos hκ hm μ β θ h).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp_nn]
    have hmul := mul_le_mul_of_nonneg_right (hbound t) hp_nn
    refine hmul.trans_eq ?_
    simp only [Pi.add_apply, p, siteTiltDensity, pow_one]; ring
  have hibp : ∫ t, (t - m) * (W' t - h) * p t = 1 := by
    let F : ℝ → ℝ := fun t => -((t - m) * p t)
    have hF_deriv : ∀ t : ℝ, HasDerivAt F ((t - m) * (W' t - h) * p t - p t) t := fun t => by
      have hp_d : HasDerivAt p (-(W' t - h) * p t) t := by
        have hexp := ((Real.hasDerivAt_exp (-siteQuadCosW κ m_γ μ β θ t + h * t)).comp t
          ((hasDerivAt_siteQuadCosW κ m_γ μ β θ t).neg.add (by simpa using (hasDerivAt_id t).const_mul h))).div_const
          (siteTiltZ κ m_γ μ β θ h)
        exact hexp.congr_deriv (by unfold p siteTiltDensity siteTiltWeight W'; ring)
      exact (((hasDerivAt_id t).sub_const m).mul hp_d).neg.congr_deriv (by simp only [id_eq]; ring)
    have hF_lim : ∀ s : ℝ → ℝ, Tendsto (fun R : ℝ => |s R|) atTop atTop →
        Tendsto (fun R : ℝ => F (s R)) atTop (nhds 0) := fun s hs => by
      have hZ := siteTiltZ_pos hκ hm μ β θ h
      refine squeeze_zero_norm (a := fun R => (|s R| + |m|) * Real.exp (|μ| + h ^ 2 / m_γ ^ 2) *
          Real.exp (-(m_γ ^ 2 / 4) * (s R) ^ 2) / siteTiltZ κ m_γ μ β θ h) (fun R => ?_) ?_
      · dsimp only [F, p, siteTiltDensity, siteTiltWeight]
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) hZ), ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hZ.le
        have htm : |s R - m| ≤ |s R| + |m| := abs_sub (s R) m
        have hcos : μ * Real.cos (β * s R - θ) ≤ |μ| :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg μ) (Real.abs_cos_le_one _))
        have hsq : h * s R ≤ (m_γ ^ 2 / 4) * (s R) ^ 2 + h ^ 2 / m_γ ^ 2 := by
          have h0 : 0 ≤ (m_γ / 2 * s R - h / m_γ) ^ 2 := sq_nonneg _
          have h1 : (m_γ / 2 * s R - h / m_γ) ^ 2 = (m_γ ^ 2 / 4) * (s R) ^ 2 - h * s R + h ^ 2 / m_γ ^ 2 := by
            field_simp [hm.ne']; ring
          linarith
        have hex : Real.exp (-siteQuadCosW κ m_γ μ β θ (s R) + h * s R) ≤
            Real.exp (|μ| + h ^ 2 / m_γ ^ 2) * Real.exp (-(m_γ ^ 2 / 4) * (s R) ^ 2) := by
          unfold siteQuadCosW cosineSitePot; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s R)])
        exact (mul_le_mul htm hex (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
      · have hzero : Tendsto (fun u : ℝ => (u + |m|) * Real.exp (-(m_γ ^ 2 / 4) * u ^ 2)) atTop (nhds 0) := by
          refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => by positivity)
            ((eventually_ge_atTop (max 1 |m|)).mono fun u hu => ?_)
            (show Tendsto (fun u : ℝ => 2 * (4 / m_γ ^ 2) * u⁻¹) atTop (nhds 0) by
              have h := tendsto_inv_atTop_zero.const_mul (2 * (4 / m_γ ^ 2)); rwa [mul_zero] at h)
          have hu1 : 1 ≤ u := (le_max_left 1 |m|).trans hu
          have hum : |m| ≤ u := (le_max_right 1 |m|).trans hu
          have hlin : (m_γ ^ 2 / 4) * u ^ 2 ≤ Real.exp ((m_γ ^ 2 / 4) * u ^ 2) := by
            linarith [Real.add_one_le_exp ((m_γ ^ 2 / 4) * u ^ 2)]
          have hex : Real.exp (-(m_γ ^ 2 / 4) * u ^ 2) ≤ ((m_γ ^ 2 / 4) * u ^ 2)⁻¹ := by
            rw [neg_mul, Real.exp_neg]; exact inv_anti₀ (by positivity) hlin
          have h1 : (u + |m|) * Real.exp (-(m_γ ^ 2 / 4) * u ^ 2) ≤ (2 * u) * ((m_γ ^ 2 / 4) * u ^ 2)⁻¹ :=
            mul_le_mul (by linarith) hex (Real.exp_pos _).le (by positivity)
          have h2 : (2 * u) * ((m_γ ^ 2 / 4) * u ^ 2)⁻¹ = 2 * (4 / m_γ ^ 2) * u⁻¹ := by
            field_simp [hm.ne', (by linarith : u ≠ 0)]
          linarith
        have hcomp := (hzero.comp hs).const_mul (Real.exp (|μ| + h ^ 2 / m_γ ^ 2) / siteTiltZ κ m_γ μ β θ h)
        rw [mul_zero] at hcomp
        exact hcomp.congr fun R => by dsimp only [Function.comp_apply]; rw [sq_abs]; ring
    have hlim_int : Tendsto (fun R : ℝ => ∫ t in (-R)..R, ((t - m) * (W' t - h) * p t - p t))
        atTop (nhds (∫ t, ((t - m) * (W' t - h) * p t - p t))) :=
      intervalIntegral_tendsto_integral (hW'_int.sub hp_int) tendsto_neg_atTop_atBot tendsto_id
    have hlim_ftc : Tendsto (fun R : ℝ => ∫ t in (-R)..R, ((t - m) * (W' t - h) * p t - p t))
        atTop (nhds 0) := by
      have hsub : Tendsto (fun R : ℝ => F R - F (-R)) atTop (nhds (0 - 0)) :=
        (hF_lim id (by simpa using tendsto_abs_atTop_atTop)).sub
          (hF_lim (fun R => -R) (by simpa using tendsto_abs_atTop_atTop))
      rw [sub_self] at hsub
      refine hsub.congr fun R => ?_
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_deriv t)
        ((hW'_int.sub hp_int).intervalIntegrable)).symm
    have h0 := tendsto_nhds_unique hlim_int hlim_ftc
    rw [integral_sub hW'_int hp_int, integral_siteTiltDensity hκ hm μ β θ h] at h0
    linarith
  have hvar : α * ∫ t, (t - m) ^ 2 * p t ≤ 1 := by
    have hpt : ∀ t : ℝ, α * ((t - m) ^ 2 * p t) ≤ (t - m) * (W' t - W' m) * p t := fun t => by
      have hp_nn : 0 ≤ p t := div_nonneg (Real.exp_pos _).le (siteTiltZ_pos hκ hm μ β θ h).le
      have hconv : α * (t - m) ^ 2 ≤ (t - m) * (W' t - W' m) := by
        rcases le_total m t with hmt | htm
        · have hge := siteQuadCosW_deriv_sub_ge (κ := κ) (m_γ := m_γ) (μ := μ) (β := β) (θ := θ) (α := α) le_rfl hmt
          nlinarith
        · have hge := siteQuadCosW_deriv_sub_ge (κ := κ) (m_γ := m_γ) (μ := μ) (β := β) (θ := θ) (α := α) le_rfl htm
          nlinarith
      nlinarith
    have hvar_int : Integrable (fun t => (t - m) ^ 2 * p t) volume := by
      have heq : (fun t => (t - m) ^ 2 * p t) = fun t => t ^ 2 * p t - 2 * m * (t * p t) + m ^ 2 * p t :=
        funext fun _ => by ring
      rw [heq]; exact (ht2p_int.sub (htp_int.const_mul _)).add (hp_int.const_mul _)
    have hmean0 : ∫ t, (t - m) * p t = 0 := by
      have heq : (fun t => (t - m) * p t) = fun t => t * p t - m * p t := funext fun _ => by ring
      rw [heq, integral_sub htp_int (hp_int.const_mul m), integral_const_mul,
        integral_siteTiltDensity hκ hm μ β θ h, mul_one, sub_self]
    have hWm_eq : ∫ t, (t - m) * (W' t - W' m) * p t = 1 := by
      have heq : (fun t => (t - m) * (W' t - W' m) * p t) =
          fun t => (t - m) * (W' t - h) * p t + (h - W' m) * ((t - m) * p t) := funext fun _ => by ring
      rw [heq, integral_add hW'_int ((htp_int.sub (hp_int.const_mul m) |>.congr (Eventually.of_forall fun _ => by dsimp; ring)).const_mul _),
        integral_const_mul, hmean0, mul_zero, add_zero, hibp]
    have hWm_int : Integrable (fun t => (t - m) * (W' t - W' m) * p t) volume := by
      have heq : (fun t => (t - m) * (W' t - W' m) * p t) =
          fun t => (t - m) * (W' t - h) * p t + (h - W' m) * ((t - m) * p t) := funext fun _ => by ring
      rw [heq]
      exact hW'_int.add ((htp_int.sub (hp_int.const_mul m) |>.congr (Eventually.of_forall fun _ => by dsimp; ring)).const_mul _)
    rw [← integral_const_mul, ← hWm_eq]
    exact integral_mono (hvar_int.const_mul α) hWm_int hpt
  have hm_bd : |m| ≤ |siteTiltExpect κ m_γ μ β θ id 0| + |h| / α := by
    have hlip := siteTiltExpect_lipschitz (θ := θ) hκ hm hsub zero_le_one (g := id) (fun x y => by simp) 0 h
    rw [sub_zero, one_div_mul_eq_div] at hlip
    have htri := abs_sub_abs_le_abs_sub m (siteTiltExpect κ m_γ μ β θ id 0)
    change |m - siteTiltExpect κ m_γ μ β θ id 0| ≤ |h| / α at hlip
    linarith
  have hvar_split : ∫ t, t ^ 2 * p t = (∫ t, (t - m) ^ 2 * p t) + m ^ 2 := by
    have heq : (fun t => (t - m) ^ 2 * p t) = fun t => (t ^ 2 * p t - 2 * m * (t * p t)) + m ^ 2 * p t :=
      funext fun _ => by ring
    have h12 : Integrable (fun t => t ^ 2 * p t - 2 * m * (t * p t)) volume :=
      ht2p_int.sub (htp_int.const_mul _)
    rw [heq, integral_add h12 (hp_int.const_mul _),
      integral_sub ht2p_int (htp_int.const_mul _), integral_const_mul, integral_const_mul,
      integral_siteTiltDensity hκ hm μ β θ h, mul_one]; ring
  have hvar_le : ∫ t, (t - m) ^ 2 * p t ≤ 1 / α := by
    rw [le_div_iff₀ hα]; linarith
  have hm2_le : m ^ 2 ≤ (|siteTiltExpect κ m_γ μ β θ id 0| + |h| / α) ^ 2 := by
    have hsq := mul_self_le_mul_self (abs_nonneg m) hm_bd
    rwa [← sq, sq_abs, ← sq] at hsq
  change ∫ t, t ^ 2 * p t ≤ 1 / α + (|siteTiltExpect κ m_γ μ β θ id 0| + |h| / α) ^ 2
  linarith

/-- Exact 1D variance bound `∫ t² ν_h(dt) ≤ 1 / α + (h / α)²` at `θ = 0` or `θ = π` (where `W` is even). -/
theorem siteTilt_sq_le {κ m_γ μ β θ h : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (hsub : |μ| * β ^ 2 < m_γ ^ 2) (hθ : θ = 0 ∨ θ = Real.pi) :
    siteTiltExpect κ m_γ μ β θ (fun t => t ^ 2) h ≤
      1 / (4 * κ + m_γ ^ 2 - |μ| * β ^ 2) + (h / (4 * κ + m_γ ^ 2 - |μ| * β ^ 2)) ^ 2 := by
  have hm0 : siteTiltExpect κ m_γ μ β θ id 0 = 0 := by
    unfold siteTiltExpect siteTiltDensity siteTiltWeight
    have heven : ∀ t : ℝ, siteQuadCosW κ m_γ μ β θ (-t) = siteQuadCosW κ m_γ μ β θ t := fun t => by
      unfold siteQuadCosW cosineSitePot
      rcases hθ with rfl | rfl
      · simp [Real.cos_neg]
      · simp [Real.cos_sub_pi, Real.cos_neg]
    have hodd : ∫ t : ℝ, t * (Real.exp (-siteQuadCosW κ m_γ μ β θ t + 0 * t) / siteTiltZ κ m_γ μ β θ 0) =
        -(∫ t : ℝ, t * (Real.exp (-siteQuadCosW κ m_γ μ β θ t + 0 * t) / siteTiltZ κ m_γ μ β θ 0)) := by
      conv_lhs => rw [← integral_neg_eq_self]
      rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp [heven t]
    change ∫ t : ℝ, t * (Real.exp (-siteQuadCosW κ m_γ μ β θ t + 0 * t) / siteTiltZ κ m_γ μ β θ 0) = 0
    linarith
  have hgen := siteTilt_sq_le_general (κ := κ) (m_γ := m_γ) (μ := μ) (β := β) (θ := θ) (h := h) hκ hm hsub
  rw [hm0, abs_zero, zero_add, div_pow, sq_abs, ← div_pow] at hgen
  exact hgen

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
