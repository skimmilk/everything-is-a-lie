/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Quartic Lebowitz Inequality (`κ₄ = E[t⁴] - 3 E[t²]² < 0`) via 45° Rotation

Proves unconditionally for every quartic coupling `lam > 0` and every quadratic coefficient `b : ℝ`
that the 1D quartic Boltzmann distribution `dμ(t) ∝ exp (-lam * t⁴ + b * t²) dt` on `ℝ` has
strictly negative connected 4-point cumulant (`lebowitz_quartic_neg`):
`(∫ t, t⁴ * ρ t) / (∫ t, ρ t) - 3 * ((∫ t, t² * ρ t) / (∫ t, ρ t))² < 0`.

The proof uses the exact 45° orthogonal change of variables `(t, s) = ((u + v) / √2, (u - v) / √2)`
(establishing `E[t⁴] - 3 E[t²]² = 2 (E[u² v²] - E[u²] E[v²])`) followed by strict anti-monotonicity
of the conditional second moment `v² ↦ E[u² | v]` under the repulsive interaction `e^{-3 lam u² v²}`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Topology

noncomputable section

theorem pow_mul_exp_quartic_le {c : ℝ} (hc : 0 < c) (b : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      |u ^ k * Real.exp (-c * u ^ 4 + b * u ^ 2)| ≤ C * Real.exp (-(u ^ 2)) := by
  let M : ℝ := (b + 2) ^ 2 / (4 * c) + 1
  refine ⟨(k.factorial : ℝ) * Real.exp M, by positivity, fun u => ?_⟩
  have hpow : |u| ^ k ≤ (k.factorial : ℝ) * Real.exp |u| := by
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg u) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hle := Finset.single_le_sum (f := fun i => |u| ^ i / (i.factorial : ℝ)) (fun i _ => by positivity) hmem
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    rw [mul_comm]; exact (div_le_iff₀ hkf).mp (hle.trans hsum)
  have habs_u : |u| ≤ u ^ 2 + 1 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
  have hquad : -c * u ^ 4 + (b + 2) * u ^ 2 + 1 ≤ M := by
    have hsq : 0 ≤ c * (u ^ 2 - (b + 2) / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have hexp : c * (u ^ 2 - (b + 2) / (2 * c)) ^ 2 =
        c * u ^ 4 - (b + 2) * u ^ 2 + (b + 2) ^ 2 / (4 * c) := by field_simp [hc.ne']; ring
    linarith
  rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  calc |u| ^ k * Real.exp (-c * u ^ 4 + b * u ^ 2)
      ≤ ((k.factorial : ℝ) * Real.exp |u|) * Real.exp (-c * u ^ 4 + b * u ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * Real.exp (-c * u ^ 4 + b * u ^ 2 + |u|) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (k.factorial : ℝ) * Real.exp (M + -(u ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity); linarith
    _ = (k.factorial : ℝ) * Real.exp M * Real.exp (-(u ^ 2)) := by rw [Real.exp_add, mul_assoc]

theorem integrable_pow_mul_exp_quartic {c : ℝ} (hc : 0 < c) (b : ℝ) (k : ℕ) :
    Integrable (fun u : ℝ => u ^ k * Real.exp (-c * u ^ 4 + b * u ^ 2)) volume := by
  obtain ⟨C, _, hC⟩ := pow_mul_exp_quartic_le hc b k
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul C).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun u => by simpa [Real.norm_eq_abs, one_mul] using hC u)

private lemma integral_rot45 {F : ℝ × ℝ → ℝ}
    (hF1 : Integrable (fun p : ℝ × ℝ => F (p.1 / Real.sqrt 2, (p.1 - 2 * p.2) / Real.sqrt 2)) (volume.prod volume))
    (hF2 : Integrable (fun p : ℝ × ℝ => F ((p.2 + p.1) / Real.sqrt 2, (p.2 - p.1) / Real.sqrt 2)) (volume.prod volume)) :
    ∫ t : ℝ, ∫ s : ℝ, F (t, s) =
      ∫ u : ℝ, ∫ v : ℝ, F ((u + v) / Real.sqrt 2, (u - v) / Real.sqrt 2) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsc : ∀ g : ℝ → ℝ, ∫ t : ℝ, g t = (Real.sqrt 2)⁻¹ * ∫ x : ℝ, g (x / Real.sqrt 2) := fun g => by
    have h := Measure.integral_comp_mul_left g (Real.sqrt 2)⁻¹
    simp only [inv_inv, abs_of_pos hs2, smul_eq_mul] at h
    rw [show (fun x => g (x / Real.sqrt 2)) = fun x => g ((Real.sqrt 2)⁻¹ * x) from funext fun x => by ring_nf, h]
    field_simp [hs2.ne']
  have hstep1 : ∫ t : ℝ, ∫ s : ℝ, F (t, s) =
      (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, F (x / Real.sqrt 2, y / Real.sqrt 2) := by
    rw [hsc (fun t => ∫ s : ℝ, F (t, s))]
    simp_rw [hsc (fun s => F (_, s)), integral_const_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hstep2 : (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, F (x / Real.sqrt 2, y / Real.sqrt 2) =
      ∫ x : ℝ, ∫ v : ℝ, F (x / Real.sqrt 2, (x - 2 * v) / Real.sqrt 2) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← MeasureTheory.integral_sub_left_eq_self (fun y => F (x / Real.sqrt 2, y / Real.sqrt 2)) volume x]
    have h2 := Measure.integral_comp_mul_left (fun z => F (x / Real.sqrt 2, (x - z) / Real.sqrt 2)) (2 : ℝ)
    simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), smul_eq_mul] at h2
    simpa [one_div] using h2.symm
  have hstep3 : ∫ v : ℝ, ∫ x : ℝ, F (x / Real.sqrt 2, (x - 2 * v) / Real.sqrt 2) =
      ∫ v : ℝ, ∫ u : ℝ, F ((u + v) / Real.sqrt 2, (u - v) / Real.sqrt 2) := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [← MeasureTheory.integral_add_right_eq_self (fun x => F (x / Real.sqrt 2, (x - 2 * v) / Real.sqrt 2)) v]
    refine integral_congr_ae (Eventually.of_forall fun u => by ring_nf)
  rw [hstep1, hstep2, integral_integral_swap hF1, hstep3, integral_integral_swap hF2]

private lemma integrable_rot_aux {lam : ℝ} (hlam : 0 < lam) (b : ℝ) (k₁ k₂ : ℕ) :
    let ρ : ℝ → ℝ := fun t => Real.exp (-lam * t ^ 4 + b * t ^ 2)
    Integrable (fun p : ℝ × ℝ =>
      ((p.1 / Real.sqrt 2) ^ k₁ * ρ (p.1 / Real.sqrt 2)) *
        (((p.1 - 2 * p.2) / Real.sqrt 2) ^ k₂ * ρ ((p.1 - 2 * p.2) / Real.sqrt 2))) (volume.prod volume) ∧
    Integrable (fun p : ℝ × ℝ =>
      (((p.2 + p.1) / Real.sqrt 2) ^ k₁ * ρ ((p.2 + p.1) / Real.sqrt 2)) *
        (((p.2 - p.1) / Real.sqrt 2) ^ k₂ * ρ ((p.2 - p.1) / Real.sqrt 2))) (volume.prod volume) := by
  intro ρ
  obtain ⟨C₁, hC₁, hbd₁⟩ := pow_mul_exp_quartic_le hlam b k₁
  obtain ⟨C₂, hC₂, hbd₂⟩ := pow_mul_exp_quartic_le hlam b k₂
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · have hdom : Integrable (fun p : ℝ × ℝ => (C₁ * C₂) * (Real.exp (-(1 / 6 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 4 : ℝ) * p.2 ^ 2)))
        (volume.prod volume) :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 6)).mul_prod
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4))).const_mul (C₁ * C₂)
    refine hdom.mono' (by unfold ρ; fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun ⟨x, v⟩ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hbd₁ (x / Real.sqrt 2); have h2 := hbd₂ ((x - 2 * v) / Real.sqrt 2)
    have hquad : -((x / Real.sqrt 2) ^ 2) + -(((x - 2 * v) / Real.sqrt 2) ^ 2) ≤
        -(1 / 6 : ℝ) * x ^ 2 + -(1 / 4 : ℝ) * v ^ 2 := by
      rw [div_pow, div_pow, hs2]; nlinarith [sq_nonneg (x - (3 / 2) * v)]
    calc |(x / Real.sqrt 2) ^ k₁ * ρ (x / Real.sqrt 2)| * |((x - 2 * v) / Real.sqrt 2) ^ k₂ * ρ ((x - 2 * v) / Real.sqrt 2)|
        ≤ (C₁ * Real.exp (-((x / Real.sqrt 2) ^ 2))) * (C₂ * Real.exp (-(((x - 2 * v) / Real.sqrt 2) ^ 2))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hC₁ (Real.exp_pos _).le)
      _ = (C₁ * C₂) * Real.exp (-((x / Real.sqrt 2) ^ 2) + -(((x - 2 * v) / Real.sqrt 2) ^ 2)) := by rw [Real.exp_add]; ring
      _ ≤ (C₁ * C₂) * Real.exp (-(1 / 6 : ℝ) * x ^ 2 + -(1 / 4 : ℝ) * v ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (mul_nonneg hC₁ hC₂)
      _ = (C₁ * C₂) * (Real.exp (-(1 / 6 : ℝ) * x ^ 2) * Real.exp (-(1 / 4 : ℝ) * v ^ 2)) := by rw [Real.exp_add]
  · have hdom : Integrable (fun p : ℝ × ℝ => (C₁ * C₂) * (Real.exp (-(p.1 ^ 2)) * Real.exp (-(p.2 ^ 2))))
        (volume.prod volume) :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).mul_prod
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1))).const_mul (C₁ * C₂) |>.congr
          (Eventually.of_forall fun _ => by simp only [neg_mul, one_mul])
    refine hdom.mono' (by unfold ρ; fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun ⟨v, u⟩ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hbd₁ ((u + v) / Real.sqrt 2); have h2 := hbd₂ ((u - v) / Real.sqrt 2)
    have hquad : -(((u + v) / Real.sqrt 2) ^ 2) + -(((u - v) / Real.sqrt 2) ^ 2) = -(v ^ 2) + -(u ^ 2) := by
      rw [div_pow, div_pow, hs2]; ring
    calc |((u + v) / Real.sqrt 2) ^ k₁ * ρ ((u + v) / Real.sqrt 2)| * |((u - v) / Real.sqrt 2) ^ k₂ * ρ ((u - v) / Real.sqrt 2)|
        ≤ (C₁ * Real.exp (-(((u + v) / Real.sqrt 2) ^ 2))) * (C₂ * Real.exp (-(((u - v) / Real.sqrt 2) ^ 2))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hC₁ (Real.exp_pos _).le)
      _ = (C₁ * C₂) * (Real.exp (-(v ^ 2)) * Real.exp (-(u ^ 2))) := by
          rw [← Real.exp_add, ← hquad, Real.exp_add]; ring

private lemma integrable_K_pow {lam : ℝ} (hlam : 0 < lam) (b : ℝ) (a b₁ : ℕ) :
    let φ₀ : ℝ → ℝ := fun u => Real.exp (-(lam / 2) * u ^ 4 + b * u ^ 2)
    let K : ℝ → ℝ → ℝ := fun u v => φ₀ u * φ₀ v * Real.exp (-3 * lam * u ^ 2 * v ^ 2)
    Integrable (fun p : ℝ × ℝ => p.1 ^ a * p.2 ^ b₁ * K p.1 p.2) (volume.prod volume) := by
  intro φ₀ K
  have h1d : ∀ k : ℕ, Integrable (fun u : ℝ => |u| ^ k * φ₀ u) volume := fun k =>
    (integrable_pow_mul_exp_quartic (by positivity : 0 < lam / 2) b k).abs.congr (Eventually.of_forall fun u => by
      dsimp only [φ₀]; rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)])
  have hdom : Integrable (fun p : ℝ × ℝ => (|p.1| ^ a * φ₀ p.1) * (|p.2| ^ b₁ * φ₀ p.2)) (volume.prod volume) :=
    (h1d a).mul_prod (h1d b₁)
  refine hdom.mono' (by unfold K φ₀; fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun ⟨u, v⟩ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
  dsimp only [K]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have hle0 : -3 * lam * u ^ 2 * v ^ 2 ≤ 0 := by have := mul_nonneg (sq_nonneg u) (sq_nonneg v); nlinarith
  have hexp : Real.exp (-3 * lam * u ^ 2 * v ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr hle0
  have hnn : 0 ≤ |u| ^ a * |v| ^ b₁ * (φ₀ u * φ₀ v) := by dsimp [φ₀]; positivity
  have h1 := mul_le_of_le_one_right hnn hexp
  dsimp only [φ₀] at h1 ⊢; linarith

private lemma lebowitz_cond_anti {lam : ℝ} (hlam : 0 < lam) (b : ℝ) {v₁ v₂ : ℝ} (hv : v₁ ^ 2 < v₂ ^ 2) :
    let φ₀ : ℝ → ℝ := fun u => Real.exp (-(lam / 2) * u ^ 4 + b * u ^ 2)
    let K : ℝ → ℝ → ℝ := fun u v => φ₀ u * φ₀ v * Real.exp (-3 * lam * u ^ 2 * v ^ 2)
    (∫ u : ℝ, u ^ 2 * K u v₂) * (∫ u : ℝ, K u v₁) < (∫ u : ℝ, u ^ 2 * K u v₁) * (∫ u : ℝ, K u v₂) := by
  intro φ₀ K
  have hK_int : ∀ (k : ℕ) (v : ℝ), Integrable (fun u => u ^ k * K u v) volume := fun k v =>
    ((integrable_pow_mul_exp_quartic (by positivity : 0 < lam / 2) b k).abs.const_mul (φ₀ v)).mono'
      (by unfold K φ₀; fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun u => by
        dsimp only [K]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
        have hle0 : -3 * lam * u ^ 2 * v ^ 2 ≤ 0 := by have := mul_nonneg (sq_nonneg u) (sq_nonneg v); nlinarith
        have hexp : Real.exp (-3 * lam * u ^ 2 * v ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr hle0
        have hnn : 0 ≤ |u ^ k| * (φ₀ u * φ₀ v) := by dsimp [φ₀]; positivity
        have h1 := mul_le_of_le_one_right hnn hexp
        dsimp only [φ₀] at h1 ⊢; linarith)
  have hi1 : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 * K p.1 v₁) * K p.2 v₂) (volume.prod volume) :=
    (hK_int 2 v₁).mul_prod (by simpa using hK_int 0 v₂)
  have hi2 : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 * K p.1 v₂) * K p.2 v₁) (volume.prod volume) :=
    (hK_int 2 v₂).mul_prod (by simpa using hK_int 0 v₁)
  have hi3 : Integrable (fun p : ℝ × ℝ => K p.1 v₂ * (p.2 ^ 2 * K p.2 v₁)) (volume.prod volume) :=
    (by simpa using hK_int 0 v₂ : Integrable (fun u => K u v₂) volume).mul_prod (hK_int 2 v₁)
  have hi4 : Integrable (fun p : ℝ × ℝ => K p.1 v₁ * (p.2 ^ 2 * K p.2 v₂)) (volume.prod volume) :=
    (by simpa using hK_int 0 v₁ : Integrable (fun u => K u v₁) volume).mul_prod (hK_int 2 v₂)
  have hi12 : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 * K p.1 v₁) * K p.2 v₂ - (p.1 ^ 2 * K p.1 v₂) * K p.2 v₁) (volume.prod volume) :=
    hi1.sub hi2
  have hi34 : Integrable (fun p : ℝ × ℝ => K p.1 v₂ * (p.2 ^ 2 * K p.2 v₁) - K p.1 v₁ * (p.2 ^ 2 * K p.2 v₂)) (volume.prod volume) :=
    hi3.sub hi4
  have heq_f : (fun p : ℝ × ℝ => (p.1 ^ 2 - p.2 ^ 2) * (K p.1 v₁ * K p.2 v₂ - K p.2 v₁ * K p.1 v₂)) =
      fun p => ((p.1 ^ 2 * K p.1 v₁) * K p.2 v₂ - (p.1 ^ 2 * K p.1 v₂) * K p.2 v₁) +
        (K p.1 v₂ * (p.2 ^ 2 * K p.2 v₁) - K p.1 v₁ * (p.2 ^ 2 * K p.2 v₂)) := funext fun _ => by ring
  have hprod_eq : 2 * ((∫ u : ℝ, u ^ 2 * K u v₁) * (∫ u : ℝ, K u v₂) - (∫ u : ℝ, u ^ 2 * K u v₂) * (∫ u : ℝ, K u v₁)) =
      ∫ p : ℝ × ℝ, (p.1 ^ 2 - p.2 ^ 2) * (K p.1 v₁ * K p.2 v₂ - K p.2 v₁ * K p.1 v₂) ∂(volume.prod volume) := by
    rw [heq_f, integral_add hi12 hi34, integral_sub hi1 hi2, integral_sub hi3 hi4,
      integral_prod_mul (f := fun u => u ^ 2 * K u v₁) (g := fun v => K v v₂),
      integral_prod_mul (f := fun u => u ^ 2 * K u v₂) (g := fun v => K v v₁),
      integral_prod_mul (f := fun u => K u v₂) (g := fun v => v ^ 2 * K v v₁),
      integral_prod_mul (f := fun u => K u v₁) (g := fun v => v ^ 2 * K v v₂)]; ring
  have hfac : ∀ u u' : ℝ, K u v₁ * K u' v₂ - K u' v₁ * K u v₂ =
      φ₀ u * φ₀ u' * φ₀ v₁ * φ₀ v₂ * Real.exp (-3 * lam * (u ^ 2 * v₁ ^ 2 + u' ^ 2 * v₂ ^ 2)) *
        (1 - Real.exp (-3 * lam * (u ^ 2 - u' ^ 2) * (v₂ ^ 2 - v₁ ^ 2))) := fun u u' => by
    have he1 : Real.exp (-3 * lam * (u ^ 2 * v₁ ^ 2 + u' ^ 2 * v₂ ^ 2)) =
        Real.exp (-3 * lam * u ^ 2 * v₁ ^ 2) * Real.exp (-3 * lam * u' ^ 2 * v₂ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-3 * lam * (u ^ 2 * v₁ ^ 2 + u' ^ 2 * v₂ ^ 2)) *
        Real.exp (-3 * lam * (u ^ 2 - u' ^ 2) * (v₂ ^ 2 - v₁ ^ 2)) =
        Real.exp (-3 * lam * u' ^ 2 * v₁ ^ 2) * Real.exp (-3 * lam * u ^ 2 * v₂ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    dsimp only [K]; rw [mul_sub, mul_one, mul_assoc (φ₀ u * φ₀ u' * φ₀ v₁ * φ₀ v₂), he2, he1]; ring
  have hnn_p : ∀ p : ℝ × ℝ, 0 ≤ (p.1 ^ 2 - p.2 ^ 2) * (K p.1 v₁ * K p.2 v₂ - K p.2 v₁ * K p.1 v₂) := fun ⟨u, u'⟩ => by
    rw [hfac]
    have hP : 0 < φ₀ u * φ₀ u' * φ₀ v₁ * φ₀ v₂ * Real.exp (-3 * lam * (u ^ 2 * v₁ ^ 2 + u' ^ 2 * v₂ ^ 2)) := by dsimp [φ₀]; positivity
    rcases le_total (u' ^ 2) (u ^ 2) with hu | hu
    · have hprod : 0 ≤ (u ^ 2 - u' ^ 2) * (v₂ ^ 2 - v₁ ^ 2) := mul_nonneg (by linarith) (by linarith)
      have hle0 : -3 * lam * (u ^ 2 - u' ^ 2) * (v₂ ^ 2 - v₁ ^ 2) ≤ 0 := by nlinarith
      exact mul_nonneg (by linarith) (mul_nonneg hP.le (by linarith [Real.exp_le_one_iff.mpr hle0]))
    · have hprod : (u ^ 2 - u' ^ 2) * (v₂ ^ 2 - v₁ ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have hge0 : 0 ≤ -3 * lam * (u ^ 2 - u' ^ 2) * (v₂ ^ 2 - v₁ ^ 2) := by nlinarith
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos hP.le (by linarith [Real.one_le_exp hge0]))
  have hpos_int : 0 < ∫ p : ℝ × ℝ, (p.1 ^ 2 - p.2 ^ 2) * (K p.1 v₁ * K p.2 v₂ - K p.2 v₁ * K p.1 v₂) ∂(volume.prod volume) := by
    rw [integral_pos_iff_support_of_nonneg hnn_p (by rw [heq_f]; exact hi12.add hi34)]
    have hsub : Set.Icc (2 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        Function.support (fun p : ℝ × ℝ => (p.1 ^ 2 - p.2 ^ 2) * (K p.1 v₁ * K p.2 v₂ - K p.2 v₁ * K p.1 v₂)) := fun ⟨u, u'⟩ ⟨hu, hu'⟩ => by
      have huu : u' ^ 2 < u ^ 2 := by nlinarith [hu.1, hu'.1, hu'.2]
      have hP : 0 < φ₀ u * φ₀ u' * φ₀ v₁ * φ₀ v₂ * Real.exp (-3 * lam * (u ^ 2 * v₁ ^ 2 + u' ^ 2 * v₂ ^ 2)) := by dsimp [φ₀]; positivity
      have hprod : 0 < (u ^ 2 - u' ^ 2) * (v₂ ^ 2 - v₁ ^ 2) := mul_pos (by linarith) (by linarith)
      have hlt0 : -3 * lam * (u ^ 2 - u' ^ 2) * (v₂ ^ 2 - v₁ ^ 2) < 0 := by nlinarith
      have hexp : Real.exp (-3 * lam * (u ^ 2 - u' ^ 2) * (v₂ ^ 2 - v₁ ^ 2)) < 1 := Real.exp_lt_one_iff.mpr hlt0
      exact ne_of_gt (by dsimp only; rw [hfac]; exact mul_pos (by linarith) (mul_pos hP (by linarith)))
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; norm_num
  linarith

/-- **Quartic Lebowitz Inequality (`κ₄ < 0`):**
for every `lam > 0` and every `b : ℝ`, letting `ρ(t) = exp (-lam * t⁴ + b * t²)`,
`(∫ t, t⁴ * ρ t) / (∫ t, ρ t) - 3 * ((∫ t, t² * ρ t) / (∫ t, ρ t))² < 0`. -/
theorem lebowitz_quartic_neg {lam : ℝ} (hlam : 0 < lam) (b : ℝ) :
    let ρ : ℝ → ℝ := fun t => Real.exp (-lam * t ^ 4 + b * t ^ 2)
    (∫ t : ℝ, t ^ 4 * ρ t) / (∫ t : ℝ, ρ t) - 3 * ((∫ t : ℝ, t ^ 2 * ρ t) / (∫ t : ℝ, ρ t)) ^ 2 < 0 := by
  intro ρ
  have hZρ_pos : 0 < ∫ t : ℝ, ρ t := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
      (by simpa using integrable_pow_mul_exp_quartic hlam b 0)]
    have hsup : Function.support ρ = Set.univ := Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
    rw [hsup, Real.volume_univ]; exact ENNReal.zero_lt_top
  set Z := ∫ t : ℝ, ρ t
  set M₂ := ∫ t : ℝ, t ^ 2 * ρ t
  set M₄ := ∫ t : ℝ, t ^ 4 * ρ t
  let φ₀ : ℝ → ℝ := fun u => Real.exp (-(lam / 2) * u ^ 4 + b * u ^ 2)
  let K : ℝ → ℝ → ℝ := fun u v => φ₀ u * φ₀ v * Real.exp (-3 * lam * u ^ 2 * v ^ 2)
  have hK_eq : ∀ u v : ℝ, ρ ((u + v) / Real.sqrt 2) * ρ ((u - v) / Real.sqrt 2) = K u v := fun u v => by
    dsimp only [ρ, K, φ₀]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs4 : Real.sqrt 2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num
    rw [div_pow, div_pow, div_pow, div_pow, hs2, hs4]; ring
  have hKi : ∀ a b₁ : ℕ, Integrable (fun p : ℝ × ℝ => p.1 ^ a * p.2 ^ b₁ * K p.1 p.2) (volume.prod volume) :=
    integrable_K_pow hlam b
  have hρ_int : Integrable ρ volume := by simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_quartic hlam b 0
  have hZ2 : Z ^ 2 = ∫ u : ℝ, ∫ v : ℝ, K u v := by
    have hrot := integral_rot45 (F := fun p : ℝ × ℝ => (p.1 ^ 0 * ρ p.1) * (p.2 ^ 0 * ρ p.2))
      (integrable_rot_aux hlam b 0 0).1 (integrable_rot_aux hlam b 0 0).2
    dsimp only at hrot; simp only [pow_zero, one_mul, hK_eq] at hrot
    simp_rw [integral_const_mul] at hrot; rw [integral_mul_const] at hrot
    rw [sq]; exact hrot
  have hM2Z : M₂ * Z = ∫ u : ℝ, ∫ v : ℝ, u ^ 2 * K u v := by
    have hrot := integral_rot45 (F := fun p : ℝ × ℝ => (p.1 ^ 2 * ρ p.1) * (p.2 ^ 0 * ρ p.2) + (p.1 ^ 0 * ρ p.1) * (p.2 ^ 2 * ρ p.2))
      ((integrable_rot_aux hlam b 2 0).1.add (integrable_rot_aux hlam b 0 2).1)
      ((integrable_rot_aux hlam b 2 0).2.add (integrable_rot_aux hlam b 0 2).2)
    have hLHS : ∫ t : ℝ, ∫ s : ℝ, (t ^ 2 * ρ t * (s ^ 0 * ρ s) + t ^ 0 * ρ t * (s ^ 2 * ρ s)) = 2 * (M₂ * Z) := by
      have hsplit : ∀ t : ℝ, ∫ s : ℝ, (t ^ 2 * ρ t * (s ^ 0 * ρ s) + t ^ 0 * ρ t * (s ^ 2 * ρ s)) =
          t ^ 2 * ρ t * Z + ρ t * M₂ := fun t => by
        simp only [pow_zero, one_mul]
        rw [integral_add (hρ_int.const_mul _) ((integrable_pow_mul_exp_quartic hlam b 2).const_mul _),
          integral_const_mul, integral_const_mul]
      simp_rw [hsplit]
      rw [integral_add ((integrable_pow_mul_exp_quartic hlam b 2).mul_const Z) (hρ_int.mul_const M₂),
        integral_mul_const, integral_mul_const]; ring
    have hRHS : ∫ u : ℝ, ∫ v : ℝ, (((u + v) / Real.sqrt 2) ^ 2 * ρ ((u + v) / Real.sqrt 2) *
          (((u - v) / Real.sqrt 2) ^ 0 * ρ ((u - v) / Real.sqrt 2)) +
          ((u + v) / Real.sqrt 2) ^ 0 * ρ ((u + v) / Real.sqrt 2) *
          (((u - v) / Real.sqrt 2) ^ 2 * ρ ((u - v) / Real.sqrt 2))) = 2 * ∫ u : ℝ, ∫ v : ℝ, u ^ 2 * K u v := by
      have halg : ∀ u v : ℝ, ((u + v) / Real.sqrt 2) ^ 2 * ρ ((u + v) / Real.sqrt 2) *
          (((u - v) / Real.sqrt 2) ^ 0 * ρ ((u - v) / Real.sqrt 2)) +
          ((u + v) / Real.sqrt 2) ^ 0 * ρ ((u + v) / Real.sqrt 2) *
          (((u - v) / Real.sqrt 2) ^ 2 * ρ ((u - v) / Real.sqrt 2)) = u ^ 2 * K u v + v ^ 2 * K u v := fun u v => by
        simp only [pow_zero, one_mul]
        have h1 : ((u + v) / Real.sqrt 2) ^ 2 + ((u - v) / Real.sqrt 2) ^ 2 = u ^ 2 + v ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
        rw [← hK_eq u v]; linear_combination (ρ ((u + v) / Real.sqrt 2) * ρ ((u - v) / Real.sqrt 2)) * h1
      simp_rw [halg]
      have hi_u : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 * K p.1 p.2) (volume.prod volume) := by simpa using hKi 2 0
      have hi_v : Integrable (fun p : ℝ × ℝ => p.2 ^ 2 * K p.1 p.2) (volume.prod volume) := by simpa using hKi 0 2
      have hadd : ∫ u : ℝ, ∫ v : ℝ, (u ^ 2 * K u v + v ^ 2 * K u v) =
          ∫ p : ℝ × ℝ, (p.1 ^ 2 * K p.1 p.2 + p.2 ^ 2 * K p.1 p.2) ∂(volume.prod volume) :=
        (integral_prod _ (hi_u.add hi_v)).symm
      rw [hadd, integral_add hi_u hi_v, integral_prod _ hi_u, integral_prod _ hi_v]
      have hsym : ∀ u v, K v u = K u v := fun u v => by
        dsimp only [K]; rw [show -3 * lam * v ^ 2 * u ^ 2 = -3 * lam * u ^ 2 * v ^ 2 by ring]; ring
      have hswap : ∫ u : ℝ, ∫ v : ℝ, v ^ 2 * K u v = ∫ u : ℝ, ∫ v : ℝ, u ^ 2 * K u v := by
        rw [integral_integral_swap hi_v]; simp_rw [hsym]
      rw [hswap]; ring
    dsimp only at hrot; linarith
  have hU2V2 : M₄ * Z - M₂ ^ 2 = 2 * ∫ u : ℝ, ∫ v : ℝ, u ^ 2 * v ^ 2 * K u v := by
    have hrot := integral_rot45 (F := fun p : ℝ × ℝ => (p.1 ^ 4 * ρ p.1) * (p.2 ^ 0 * ρ p.2) -
        2 * ((p.1 ^ 2 * ρ p.1) * (p.2 ^ 2 * ρ p.2)) + (p.1 ^ 0 * ρ p.1) * (p.2 ^ 4 * ρ p.2))
      (((integrable_rot_aux hlam b 4 0).1.sub ((integrable_rot_aux hlam b 2 2).1.const_mul 2)).add (integrable_rot_aux hlam b 0 4).1)
      (((integrable_rot_aux hlam b 4 0).2.sub ((integrable_rot_aux hlam b 2 2).2.const_mul 2)).add (integrable_rot_aux hlam b 0 4).2)
    have hLHS : ∫ t : ℝ, ∫ s : ℝ, (t ^ 4 * ρ t * (s ^ 0 * ρ s) - 2 * (t ^ 2 * ρ t * (s ^ 2 * ρ s)) + t ^ 0 * ρ t * (s ^ 4 * ρ s)) =
        2 * (M₄ * Z - M₂ ^ 2) := by
      have hsplit : ∀ t : ℝ, ∫ s : ℝ, (t ^ 4 * ρ t * (s ^ 0 * ρ s) - 2 * (t ^ 2 * ρ t * (s ^ 2 * ρ s)) + t ^ 0 * ρ t * (s ^ 4 * ρ s)) =
          t ^ 4 * ρ t * Z - 2 * (t ^ 2 * ρ t * M₂) + ρ t * M₄ := fun t => by
        simp only [pow_zero, one_mul]
        have hi0 : Integrable (fun s => t ^ 4 * ρ t * ρ s) volume := hρ_int.const_mul (t ^ 4 * ρ t)
        have hi2 : Integrable (fun s => 2 * (t ^ 2 * ρ t * (s ^ 2 * ρ s))) volume :=
          ((integrable_pow_mul_exp_quartic hlam b 2).const_mul (t ^ 2 * ρ t)).const_mul 2
        have hi4 : Integrable (fun s => ρ t * (s ^ 4 * ρ s)) volume :=
          (integrable_pow_mul_exp_quartic hlam b 4).const_mul (ρ t)
        have hi02 : Integrable (fun s => t ^ 4 * ρ t * ρ s - 2 * (t ^ 2 * ρ t * (s ^ 2 * ρ s))) volume := hi0.sub hi2
        rw [integral_add hi02 hi4, integral_sub hi0 hi2, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul]
      simp_rw [hsplit]
      have hI4 : Integrable (fun t => t ^ 4 * ρ t * Z) volume := (integrable_pow_mul_exp_quartic hlam b 4).mul_const Z
      have hI2 : Integrable (fun t => 2 * (t ^ 2 * ρ t * M₂)) volume :=
        ((integrable_pow_mul_exp_quartic hlam b 2).mul_const M₂).const_mul 2
      have hI0 : Integrable (fun t => ρ t * M₄) volume := hρ_int.mul_const M₄
      have hI42 : Integrable (fun t => t ^ 4 * ρ t * Z - 2 * (t ^ 2 * ρ t * M₂)) volume := hI4.sub hI2
      rw [integral_add hI42 hI0, integral_sub hI4 hI2, integral_const_mul,
        integral_mul_const, integral_mul_const, integral_mul_const]; ring
    have hRHS : ∫ u : ℝ, ∫ v : ℝ, (((u + v) / Real.sqrt 2) ^ 4 * ρ ((u + v) / Real.sqrt 2) *
          (((u - v) / Real.sqrt 2) ^ 0 * ρ ((u - v) / Real.sqrt 2)) -
          2 * (((u + v) / Real.sqrt 2) ^ 2 * ρ ((u + v) / Real.sqrt 2) *
            (((u - v) / Real.sqrt 2) ^ 2 * ρ ((u - v) / Real.sqrt 2))) +
          ((u + v) / Real.sqrt 2) ^ 0 * ρ ((u + v) / Real.sqrt 2) *
          (((u - v) / Real.sqrt 2) ^ 4 * ρ ((u - v) / Real.sqrt 2))) =
        4 * ∫ u : ℝ, ∫ v : ℝ, u ^ 2 * v ^ 2 * K u v := by
      have halg : ∀ u v : ℝ, ((u + v) / Real.sqrt 2) ^ 4 * ρ ((u + v) / Real.sqrt 2) *
          (((u - v) / Real.sqrt 2) ^ 0 * ρ ((u - v) / Real.sqrt 2)) -
          2 * (((u + v) / Real.sqrt 2) ^ 2 * ρ ((u + v) / Real.sqrt 2) *
            (((u - v) / Real.sqrt 2) ^ 2 * ρ ((u - v) / Real.sqrt 2))) +
          ((u + v) / Real.sqrt 2) ^ 0 * ρ ((u + v) / Real.sqrt 2) *
          (((u - v) / Real.sqrt 2) ^ 4 * ρ ((u - v) / Real.sqrt 2)) = 4 * (u ^ 2 * v ^ 2 * K u v) := fun u v => by
        simp only [pow_zero, one_mul]
        have h1 : (((u + v) / Real.sqrt 2) ^ 2 - ((u - v) / Real.sqrt 2) ^ 2) ^ 2 = 4 * u ^ 2 * v ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
        rw [← hK_eq u v]; linear_combination (ρ ((u + v) / Real.sqrt 2) * ρ ((u - v) / Real.sqrt 2)) * h1
      simp_rw [halg, integral_const_mul]
    dsimp only at hrot; linarith
  let Zv : ℝ → ℝ := fun v => ∫ u : ℝ, K u v
  let Nv : ℝ → ℝ := fun v => ∫ u : ℝ, u ^ 2 * K u v
  have hw_anti : ∀ v₁ v₂ : ℝ, v₁ ^ 2 < v₂ ^ 2 → Nv v₂ * Zv v₁ < Nv v₁ * Zv v₂ :=
    fun _ _ hv => lebowitz_cond_anti hlam b hv
  have hneg_corr : (∫ u : ℝ, ∫ v : ℝ, u ^ 2 * v ^ 2 * K u v) * Z ^ 2 < (M₂ * Z) ^ 2 := by
    have hZv_int : Integrable Zv volume := (by simpa using hKi 0 0 : Integrable (fun p : ℝ × ℝ => K p.1 p.2) (volume.prod volume)).integral_prod_right
    have hNv_int : Integrable Nv volume := (by simpa using hKi 2 0 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 * K p.1 p.2) (volume.prod volume)).integral_prod_right
    have hv2Zv_int : Integrable (fun v => v ^ 2 * Zv v) volume :=
      ((by simpa using hKi 0 2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2 * K p.1 p.2) (volume.prod volume)).integral_prod_right).congr
        (Eventually.of_forall fun v => by dsimp only [Zv]; rw [← integral_const_mul])
    have hv2Nv_int : Integrable (fun v => v ^ 2 * Nv v) volume :=
      ((hKi 2 2).integral_prod_right).congr (Eventually.of_forall fun v => by
        dsimp only [Nv]; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ => by ring))
    have hZ2_v : Z ^ 2 = ∫ v, Zv v := by
      rw [hZ2, integral_integral_swap (by simpa using hKi 0 0 : Integrable (fun p : ℝ × ℝ => K p.1 p.2) (volume.prod volume))]
    have hM2Z_v : M₂ * Z = ∫ v, Nv v := by
      rw [hM2Z, integral_integral_swap (by simpa using hKi 2 0 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 * K p.1 p.2) (volume.prod volume))]
    have hM2Z_v' : M₂ * Z = ∫ v, v ^ 2 * Zv v := by
      rw [hM2Z]
      have hsym : ∀ u v, K u v = K v u := fun u v => by
        dsimp only [K]; rw [show -3 * lam * u ^ 2 * v ^ 2 = -3 * lam * v ^ 2 * u ^ 2 by ring]; ring
      exact integral_congr_ae (Eventually.of_forall fun u => by dsimp only [Zv]; simp_rw [hsym u]; rw [← integral_const_mul])
    have hU2V2_v : ∫ u, ∫ v, u ^ 2 * v ^ 2 * K u v = ∫ v, v ^ 2 * Nv v := by
      rw [integral_integral_swap (hKi 2 2)]; refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only [Nv]; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
    have hi1 : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 * Zv p.1) * Nv p.2) (volume.prod volume) := hv2Zv_int.mul_prod hNv_int
    have hi2 : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 * Nv p.1) * Zv p.2) (volume.prod volume) := hv2Nv_int.mul_prod hZv_int
    have hi3 : Integrable (fun p : ℝ × ℝ => Nv p.1 * (p.2 ^ 2 * Zv p.2)) (volume.prod volume) := hNv_int.mul_prod hv2Zv_int
    have hi4 : Integrable (fun p : ℝ × ℝ => Zv p.1 * (p.2 ^ 2 * Nv p.2)) (volume.prod volume) := hZv_int.mul_prod hv2Nv_int
    have hi12 : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 * Zv p.1) * Nv p.2 - (p.1 ^ 2 * Nv p.1) * Zv p.2) (volume.prod volume) :=
      hi1.sub hi2
    have hi34 : Integrable (fun p : ℝ × ℝ => Nv p.1 * (p.2 ^ 2 * Zv p.2) - Zv p.1 * (p.2 ^ 2 * Nv p.2)) (volume.prod volume) :=
      hi3.sub hi4
    have heq_f : (fun p : ℝ × ℝ => (p.1 ^ 2 - p.2 ^ 2) * (Nv p.2 * Zv p.1 - Nv p.1 * Zv p.2)) =
        fun p => ((p.1 ^ 2 * Zv p.1) * Nv p.2 - (p.1 ^ 2 * Nv p.1) * Zv p.2) +
          (Nv p.1 * (p.2 ^ 2 * Zv p.2) - Zv p.1 * (p.2 ^ 2 * Nv p.2)) := funext fun _ => by ring
    have hD_eq : 2 * ((M₂ * Z) ^ 2 - (∫ u, ∫ v, u ^ 2 * v ^ 2 * K u v) * Z ^ 2) =
        ∫ p : ℝ × ℝ, (p.1 ^ 2 - p.2 ^ 2) * (Nv p.2 * Zv p.1 - Nv p.1 * Zv p.2) ∂(volume.prod volume) := by
      rw [heq_f, integral_add hi12 hi34, integral_sub hi1 hi2, integral_sub hi3 hi4,
        integral_prod_mul (f := fun v => v ^ 2 * Zv v) (g := Nv),
        integral_prod_mul (f := fun v => v ^ 2 * Nv v) (g := Zv),
        integral_prod_mul (f := Nv) (g := fun v => v ^ 2 * Zv v),
        integral_prod_mul (f := Zv) (g := fun v => v ^ 2 * Nv v),
        ← hZ2_v, ← hM2Z_v, ← hM2Z_v', ← hU2V2_v]; ring
    have hnn_v : ∀ p : ℝ × ℝ, 0 ≤ (p.1 ^ 2 - p.2 ^ 2) * (Nv p.2 * Zv p.1 - Nv p.1 * Zv p.2) := fun ⟨v₁, v₂⟩ => by
      rcases lt_trichotomy (v₁ ^ 2) (v₂ ^ 2) with hlt | heq | hgt
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hw_anti v₁ v₂ hlt])
      · rw [heq, sub_self, zero_mul]
      · exact mul_nonneg (by linarith) (by linarith [hw_anti v₂ v₁ hgt])
    have hpos_v : 0 < ∫ p : ℝ × ℝ, (p.1 ^ 2 - p.2 ^ 2) * (Nv p.2 * Zv p.1 - Nv p.1 * Zv p.2) ∂(volume.prod volume) := by
      rw [integral_pos_iff_support_of_nonneg hnn_v (by rw [heq_f]; exact hi12.add hi34)]
      have hsub : Set.Icc (2 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 1 ⊆
          Function.support (fun p : ℝ × ℝ => (p.1 ^ 2 - p.2 ^ 2) * (Nv p.2 * Zv p.1 - Nv p.1 * Zv p.2)) := fun ⟨v₁, v₂⟩ ⟨h1, h2⟩ => by
        have hgt : v₂ ^ 2 < v₁ ^ 2 := by nlinarith [h1.1, h2.1, h2.2]
        exact ne_of_gt (mul_pos (by linarith) (by linarith [hw_anti v₂ v₁ hgt]))
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; norm_num
    linarith
  have hnum : M₄ * Z - 3 * M₂ ^ 2 < 0 := by nlinarith [hU2V2, hneg_corr, sq_pos_of_pos hZρ_pos]
  rw [div_pow, show M₄ / Z - 3 * (M₂ ^ 2 / Z ^ 2) = (M₄ * Z - 3 * M₂ ^ 2) / Z ^ 2 by field_simp [hZρ_pos.ne']]
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hZρ_pos)

end

end EverythingIsALie.Bridge.Phi42D
