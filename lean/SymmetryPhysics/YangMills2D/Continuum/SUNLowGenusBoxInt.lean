/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.Continuum.SUNGenusContinuumLimit

/-!
# Iterated Box Integrals and Weyl-Integration Denominator Bound for 2D `SU(N)` Yang–Mills

Provides the iterated box-integral calculus and Weyl-integration upper bound on the rescaled
single-plaquette partition function `exp(-κ N) Z(N κ)` needed by `SUNLowGenusWeyl`:

1. Real iterated box integral `boxIntegralR k a b` with continuity, monotonicity, `2π`-periodic
   domain shift to `[-π, π]^k`, product/sum formulas, and sub-box lower bounds.
2. Exact real-valued Weyl integration formula `suN_weyl_integral_real` over `[-π, π]^{N-1}` and
   uniform `κ^{-(N² - 1)/2}` denominator upper bound `suN_weyl_den_upper`.
-/

namespace SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie

open scoped BigOperators Matrix Real ENNReal
open MeasureTheory Filter Topology
open SymmetryPhysics.Lie SymmetryPhysics.LatticeGauge.SUND4 SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.YangMills2D.GrossWittenWadia

noncomputable section

/-- Real iterated integral over `[a, b]^k`. -/
def boxIntegralR : (k : ℕ) → ℝ → ℝ → ((Fin k → ℝ) → ℝ) → ℝ
  | 0, _, _, f => f Fin.elim0
  | k + 1, a, b, f => ∫ t in a..b, boxIntegralR k a b (fun v => f (Fin.cons t v))

private lemma torusIntegral_ofReal_im_zero :
    ∀ (m : ℕ) (g : (Fin m → ℝ) → ℝ), (torusIntegral m (fun θ => (g θ : ℂ))).im = 0
  | 0, _ => Complex.ofReal_im _
  | m + 1, g => by
      simp only [torusIntegral]
      have h1 (s : ℝ) : torusIntegral m (fun v => (g (Fin.cons s v) : ℂ)) =
          (((torusIntegral m (fun v => (g (Fin.cons s v) : ℂ))).re : ℝ) : ℂ) :=
        Complex.ext rfl (by rw [Complex.ofReal_im, torusIntegral_ofReal_im_zero m])
      rw [intervalIntegral.integral_congr (fun s _ => h1 s), intervalIntegral.integral_ofReal,
        Complex.ofReal_im]

lemma torusIntegral_ofReal_eq_box :
    ∀ (k : ℕ) (f : (Fin k → ℝ) → ℝ),
      (torusIntegral k (fun θ => (f θ : ℂ))).re = boxIntegralR k 0 (2 * Real.pi) f
  | 0, _ => by simp [torusIntegral, boxIntegralR]
  | k + 1, f => by
      simp only [torusIntegral, boxIntegralR]
      have hreal (t : ℝ) : torusIntegral k (fun v => (f (Fin.cons t v) : ℂ)) =
          ((boxIntegralR k 0 (2 * Real.pi) (fun v => f (Fin.cons t v)) : ℝ) : ℂ) :=
        Complex.ext (by simpa using torusIntegral_ofReal_eq_box k (fun v => f (Fin.cons t v)))
          (by rw [torusIntegral_ofReal_im_zero k, Complex.ofReal_im])
      simp_rw [hreal, intervalIntegral.integral_ofReal, Complex.ofReal_re]

lemma continuous_boxIntegralR :
    ∀ (k : ℕ) {a b : ℝ} {X : Type*} [TopologicalSpace X] {F : X × (Fin k → ℝ) → ℝ},
      Continuous F → Continuous (fun x : X => boxIntegralR k a b (fun θ => F (x, θ)))
  | 0, _, _, _, _, _, hF => hF.comp (continuous_id.prodMk continuous_const)
  | k + 1, a, b, _, _, F, hF => by
      have hinner : Continuous (fun p : _ × ℝ => boxIntegralR k a b (fun v => F (p.1, Fin.cons p.2 v))) :=
        continuous_boxIntegralR k (F := fun q : (_ × ℝ) × (Fin k → ℝ) => F (q.1.1, Fin.cons q.1.2 q.2))
          (hF.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_finCons k).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hinner a b

lemma boxIntegralR_mono :
    ∀ (k : ℕ) {a b : ℝ}, a ≤ b → {f g : (Fin k → ℝ) → ℝ} → Continuous f → Continuous g →
      (∀ θ, (∀ i, θ i ∈ Set.Icc a b) → f θ ≤ g θ) → boxIntegralR k a b f ≤ boxIntegralR k a b g
  | 0, _, _, _, _, _, _, _, hle => hle Fin.elim0 fun i => i.elim0
  | k + 1, a, b, hab, f, g, hf, hg, hle => by
      refine intervalIntegral.integral_mono_on hab
        ((continuous_boxIntegralR k (hf.comp (continuous_finCons k))).intervalIntegrable a b)
        ((continuous_boxIntegralR k (hg.comp (continuous_finCons k))).intervalIntegrable a b) fun t ht => ?_
      exact boxIntegralR_mono k hab (hf.comp ((continuous_finCons k).comp (continuous_const.prodMk continuous_id)))
        (hg.comp ((continuous_finCons k).comp (continuous_const.prodMk continuous_id))) fun v hv =>
        hle (Fin.cons t v) fun i => Fin.cases ht hv i

lemma boxIntegralR_const_mul :
    ∀ (k : ℕ) (a b c : ℝ) (h : (Fin k → ℝ) → ℝ),
      boxIntegralR k a b (fun θ => c * h θ) = c * boxIntegralR k a b h
  | 0, _, _, _, _ => rfl
  | k + 1, a, b, c, h => by
      simp only [boxIntegralR, boxIntegralR_const_mul k a b c, intervalIntegral.integral_const_mul]

lemma boxIntegralR_periodic_shift :
    ∀ (k : ℕ) {f : (Fin k → ℝ) → ℝ}, Continuous f →
      (∀ (i : Fin k) (θ : Fin k → ℝ), f (Function.update θ i (θ i + 2 * Real.pi)) = f θ) →
      boxIntegralR k 0 (2 * Real.pi) f = boxIntegralR k (-Real.pi) Real.pi f
  | 0, _, _, _ => rfl
  | k + 1, f, hf, hper => by
      let F (t : ℝ) : ℝ := boxIntegralR k (-Real.pi) Real.pi (fun v => f (Fin.cons t v))
      have hinner (t : ℝ) : boxIntegralR k 0 (2 * Real.pi) (fun v => f (Fin.cons t v)) = F t :=
        boxIntegralR_periodic_shift k (hf.comp ((continuous_finCons k).comp (continuous_const.prodMk continuous_id))) fun i v => by
          have h := hper i.succ (Fin.cons t v)
          have hupd : (Function.update (Fin.cons t v : Fin (k + 1) → ℝ) i.succ ((Fin.cons t v : Fin (k + 1) → ℝ) i.succ + 2 * Real.pi)) =
              Fin.cons t (Function.update v i (v i + 2 * Real.pi)) :=
            funext fun j => Fin.cases (by rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]; rfl)
              (fun r => by by_cases hr : r = i <;> simp [hr]) j
          rw [← hupd]; exact h
      simp only [boxIntegralR]; simp_rw [hinner]
      have hF_per : Function.Periodic F (2 * Real.pi) := fun t => by
        dsimp only [F]; congr 1; funext v
        have h := hper 0 (Fin.cons t v)
        have hupd : (Function.update (Fin.cons t v : Fin (k + 1) → ℝ) 0 ((Fin.cons t v : Fin (k + 1) → ℝ) 0 + 2 * Real.pi)) =
            Fin.cons (t + 2 * Real.pi) v :=
          funext fun j => Fin.cases (by simp) (fun r => by simp) j
        rw [← hupd]; exact h
      have hshift := hF_per.intervalIntegral_add_eq (-Real.pi) 0
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
      exact hshift.symm

lemma boxIntegralR_prod :
    ∀ (k : ℕ) (a b : ℝ) (g : Fin k → ℝ → ℝ),
      boxIntegralR k a b (fun θ => ∏ i : Fin k, g i (θ i)) = ∏ i : Fin k, ∫ t in a..b, g i t
  | 0, _, _, _ => by simp [boxIntegralR]
  | k + 1, a, b, g => by
      simp only [boxIntegralR, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hstep (t : ℝ) :
          boxIntegralR k a b (fun v => g 0 t * ∏ i : Fin k, g i.succ (v i)) =
            g 0 t * ∏ i : Fin k, ∫ s in a..b, g i.succ s := by
        rw [boxIntegralR_const_mul k a b, boxIntegralR_prod k a b (fun i => g i.succ)]
      simp_rw [hstep, intervalIntegral.integral_mul_const]

lemma boxIntegralR_sum {k : ℕ} {a b : ℝ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin k → ℝ) → ℝ) (hF : ∀ i ∈ s, Continuous (F i)) :
    boxIntegralR k a b (fun θ => ∑ i ∈ s, F i θ) = ∑ i ∈ s, boxIntegralR k a b (F i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [boxIntegralR]
    have hinner (t : ℝ) : boxIntegralR k a b (fun v => ∑ i ∈ s, F i (Fin.cons t v)) =
        ∑ i ∈ s, boxIntegralR k a b (fun v => F i (Fin.cons t v)) :=
      ih (fun i v => F i (Fin.cons t v)) fun i hi =>
        (hF i hi).comp ((continuous_finCons k).comp (continuous_const.prodMk continuous_id))
    simp_rw [hinner]
    exact intervalIntegral.integral_finsetSum fun i hi =>
      (continuous_boxIntegralR k ((hF i hi).comp (continuous_finCons k))).intervalIntegrable a b

private lemma boxIntegralR_zero (k : ℕ) (a b : ℝ) : boxIntegralR k a b (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [boxIntegralR, ih, intervalIntegral.integral_zero]

lemma boxIntegralR_subbox_lower :
    ∀ (k : ℕ) {a b : ℝ} (lo hi : Fin k → ℝ) {f : (Fin k → ℝ) → ℝ} (c : ℝ),
      (∀ i, a ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ b) → Continuous f →
      (∀ θ, 0 ≤ f θ) → (∀ θ, (∀ i, θ i ∈ Set.Icc (lo i) (hi i)) → c ≤ f θ) →
      c * (∏ i : Fin k, (hi i - lo i)) ≤ boxIntegralR k a b f
  | 0, _, _, _, _, _, _, _, _, _, hc => by simpa [boxIntegralR] using hc Fin.elim0 fun i => i.elim0
  | k + 1, a, b, lo, hi, f, c, hord, hf, hf_nn, hc => by
      have hF_cont : Continuous (fun t => boxIntegralR k a b (fun v => f (Fin.cons t v))) :=
        continuous_boxIntegralR k (hf.comp (continuous_finCons k))
      have hF_nn (t : ℝ) : 0 ≤ boxIntegralR k a b (fun v => f (Fin.cons t v)) := by
        rw [← boxIntegralR_zero k a b]
        exact boxIntegralR_mono k ((hord 0).1.trans ((hord 0).2.1.trans (hord 0).2.2))
          continuous_const (hf.comp ((continuous_finCons k).comp (continuous_const.prodMk continuous_id)))
          fun v _ => hf_nn _
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF_cont.intervalIntegrable a (lo 0)) (hF_cont.intervalIntegrable (lo 0) b)).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF_cont.intervalIntegrable (lo 0) (hi 0)) (hF_cont.intervalIntegrable (hi 0) b)).symm
      have htail1 : 0 ≤ ∫ t in a..(lo 0), boxIntegralR k a b (fun v => f (Fin.cons t v)) :=
        intervalIntegral.integral_nonneg (hord 0).1 fun t _ => hF_nn t
      have htail2 : 0 ≤ ∫ t in (hi 0)..b, boxIntegralR k a b (fun v => f (Fin.cons t v)) :=
        intervalIntegral.integral_nonneg (hord 0).2.2 fun t _ => hF_nn t
      have hmid : c * ((hi 0 - lo 0) * (∏ i : Fin k, (hi i.succ - lo i.succ))) ≤
          ∫ t in (lo 0)..(hi 0), boxIntegralR k a b (fun v => f (Fin.cons t v)) := by
        have h := intervalIntegral.integral_mono_on (μ := volume) (hord 0).2.1 intervalIntegrable_const
          (hF_cont.intervalIntegrable (lo 0) (hi 0)) fun t ht =>
          boxIntegralR_subbox_lower k (fun i => lo i.succ) (fun i => hi i.succ) c
            (fun i => hord i.succ) (hf.comp ((continuous_finCons k).comp (continuous_const.prodMk continuous_id)))
            (fun v => hf_nn _) fun v hv => hc (Fin.cons t v) fun i => Fin.cases ht hv i
        rw [intervalIntegral.integral_const, smul_eq_mul] at h
        exact (le_of_eq (by ring)).trans h
      simp only [boxIntegralR, Fin.prod_univ_succ]; linarith

private lemma integral_exp_neg_sq_pow_le (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in (-Real.pi)..Real.pi, Real.exp (-a * t ^ 2) * t ^ (2 * m) ≤
      (2 ^ (m + 1) * (m.factorial : ℝ) * Real.exp (1 / 2)) * a ^ (-(m : ℝ) - 1 / 2) := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
      Real.exp (-a * t ^ 2) * t ^ (2 * m) ≤
        (2 ^ m * (m.factorial : ℝ) * Real.exp (1 / 2) / a ^ m) * Real.exp (-Real.sqrt a * t) := fun t _ => by
    set u := Real.sqrt a * t
    have hu2 : u ^ 2 = a * t ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]
    have hpow_exp : (u ^ 2 / 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (u ^ 2 / 2) :=
      Real.pow_div_factorial_le_exp _ (by positivity) m
    have hpow_le : u ^ (2 * m) * Real.exp (-u ^ 2) ≤ 2 ^ m * (m.factorial : ℝ) * Real.exp (-(u ^ 2 / 2)) := by
      have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have h2m : (0 : ℝ) < 2 ^ m := by positivity
      have hmul := mul_le_mul_of_nonneg_right hpow_exp (mul_nonneg h2m.le hfac.le)
      rw [div_pow, show (u ^ 2) ^ m / 2 ^ m / (m.factorial : ℝ) * (2 ^ m * (m.factorial : ℝ)) = u ^ (2 * m) by
        rw [← pow_mul]; field_simp [h2m.ne', hfac.ne']] at hmul
      calc u ^ (2 * m) * Real.exp (-u ^ 2)
          ≤ (Real.exp (u ^ 2 / 2) * (2 ^ m * (m.factorial : ℝ))) * Real.exp (-u ^ 2) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = 2 ^ m * (m.factorial : ℝ) * (Real.exp (u ^ 2 / 2) * Real.exp (-u ^ 2)) := by ring
        _ = 2 ^ m * (m.factorial : ℝ) * Real.exp (-(u ^ 2 / 2)) := by rw [← Real.exp_add]; congr 2; ring
    have hexp_u : Real.exp (-(u ^ 2 / 2)) ≤ Real.exp (1 / 2) * Real.exp (-u) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (u - 1)])
    have hrew : Real.exp (-a * t ^ 2) * t ^ (2 * m) = (1 / a ^ m) * (u ^ (2 * m) * Real.exp (-u ^ 2)) := by
      have hne : -a * t ^ 2 = -u ^ 2 := by linarith
      have hu_pow : u ^ (2 * m) = a ^ m * t ^ (2 * m) := by
        dsimp only [u]; rw [mul_pow, pow_mul, Real.sq_sqrt ha.le]
      rw [hne, hu_pow]; field_simp [pow_ne_zero m ha.ne']
    rw [hrew]
    calc (1 / a ^ m) * (u ^ (2 * m) * Real.exp (-u ^ 2))
        ≤ (1 / a ^ m) * (2 ^ m * (m.factorial : ℝ) * Real.exp (-(u ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ (1 / a ^ m) * (2 ^ m * (m.factorial : ℝ) * (Real.exp (1 / 2) * Real.exp (-u))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_u (by positivity)) (by positivity)
      _ = (2 ^ m * (m.factorial : ℝ) * Real.exp (1 / 2) / a ^ m) * Real.exp (-Real.sqrt a * t) := by
          simp only [u, neg_mul]; ring
  have heven : ∫ t in (-Real.pi)..Real.pi, Real.exp (-a * t ^ 2) * t ^ (2 * m) =
      2 * ∫ t in (0 : ℝ)..Real.pi, Real.exp (-a * t ^ 2) * t ^ (2 * m) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := (0 : ℝ))
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hneg : ∫ t in (-Real.pi)..(0 : ℝ), Real.exp (-a * t ^ 2) * t ^ (2 * m) =
        ∫ t in (0 : ℝ)..Real.pi, Real.exp (-a * t ^ 2) * t ^ (2 * m) := by
      have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
        (f := fun t => Real.exp (-a * t ^ 2) * t ^ (2 * m))
      simp only [neg_zero, neg_sq] at hc
      have hpow_neg (x : ℝ) : (-x) ^ (2 * m) = x ^ (2 * m) := by rw [pow_mul, neg_sq, ← pow_mul]
      simp_rw [hpow_neg] at hc; exact hc.symm
    linarith
  have hpos_int : ∫ t in (0 : ℝ)..Real.pi, Real.exp (-Real.sqrt a * t) ≤ 1 / Real.sqrt a := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun s => -(Real.exp (-Real.sqrt a * s) / Real.sqrt a)) (Real.exp (-Real.sqrt a * t)) t := fun t _ => by
      have h := (((hasDerivAt_id t).const_mul (-Real.sqrt a)).exp.div_const (Real.sqrt a)).neg
      exact h.congr_deriv (by simp only [id_eq]; field_simp [(Real.sqrt_pos.mpr ha).ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.exp_zero]
    linarith [show 0 ≤ Real.exp (-Real.sqrt a * Real.pi) / Real.sqrt a by positivity]
  rw [heven]
  have hmono := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) h1
  rw [intervalIntegral.integral_const_mul] at hmono
  have hpow_rpow : (1 / a ^ m) * (1 / Real.sqrt a) = a ^ (-(m : ℝ) - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast a m, one_div, one_div, ← Real.rpow_neg ha.le,
      ← Real.rpow_neg ha.le, ← Real.rpow_add ha, sub_eq_add_neg]
  calc 2 * ∫ t in (0 : ℝ)..Real.pi, Real.exp (-a * t ^ 2) * t ^ (2 * m)
      ≤ 2 * ((2 ^ m * (m.factorial : ℝ) * Real.exp (1 / 2) / a ^ m) * (1 / Real.sqrt a)) :=
        mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left hpos_int (by positivity))) zero_le_two
    _ = (2 ^ (m + 1) * (m.factorial : ℝ) * Real.exp (1 / 2)) * ((1 / a ^ m) * (1 / Real.sqrt a)) := by
        rw [pow_succ]; ring
    _ = (2 ^ (m + 1) * (m.factorial : ℝ) * Real.exp (1 / 2)) * a ^ (-(m : ℝ) - 1 / 2) := by rw [hpow_rpow]

lemma continuous_suNWeylDensity_lg (N : ℕ) : Continuous (suNWeylDensity N) := by
  have hcont_ang (r : Fin N) : Continuous (fun θ : Fin (N - 1) → ℝ => suNAngle N θ r) := by
    by_cases hr : r.1 < N - 1
    · rw [show (fun θ : Fin (N - 1) → ℝ => suNAngle N θ r) = fun θ => θ ⟨r.1, hr⟩ from
        funext fun θ => by simp [suNAngle, hr]]
      exact continuous_apply (⟨r.1, hr⟩ : Fin (N - 1))
    · rw [show (fun θ : Fin (N - 1) → ℝ => suNAngle N θ r) = fun θ => -∑ j : Fin (N - 1), θ j from
        funext fun θ => by simp [suNAngle, hr]]
      exact (continuous_finsetSum _ fun j _ => continuous_apply j).neg
  have hcont_diag (r : Fin N) : Continuous (fun θ : Fin (N - 1) → ℝ => suNTorusDiag N θ r) := by
    simp_rw [suNTorusDiag_eq]
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (hcont_ang r)).mul continuous_const)
  have hden : Continuous (suNWeylDenom N) := by
    rw [show suNWeylDenom N = fun θ => ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
        (suNTorusDiag N θ i - suNTorusDiag N θ j) from funext (suNWeylDenom_eq_vandermonde N)]
    exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      (hcont_diag i).sub (hcont_diag j)
  exact (continuous_norm.comp hden).pow 2

lemma suN_weyl_integral_real {N : ℕ} (hN : 2 ≤ N) (f : CompactSU N → ℝ)
    (hcont : Continuous f) (hclass : ∀ V U : CompactSU N, f (V * U * V⁻¹) = f U) :
    ∫ U : CompactSU N, f U ∂(suNHaarMeasure N) =
      (1 / ((N.factorial : ℝ) * (2 * Real.pi) ^ (N - 1))) *
        boxIntegralR (N - 1) (-Real.pi) Real.pi (fun θ => f (suNTorus N θ) * suNWeylDensity N θ) := by
  have hC := compactSUN_haar_weyl_integration hN (fun U => (f U : ℂ)) (Complex.continuous_ofReal.comp hcont)
    (fun V U => by rw [hclass V U])
  have hre := congrArg Complex.re hC
  have hlhs : (∫ U : CompactSU N, (f U : ℂ) ∂(suNHaarMeasure N)).re = ∫ U : CompactSU N, f U ∂(suNHaarMeasure N) :=
    (Complex.reCLM.integral_comp_comm
      ((Complex.continuous_ofReal.comp hcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  rw [hlhs, suNWeylIntegral] at hre
  have hcoef : ((1 : ℂ) / ((N.factorial : ℂ) * (2 * Real.pi : ℂ) ^ (N - 1))) =
      (((1 / ((N.factorial : ℝ) * (2 * Real.pi) ^ (N - 1))) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcoef, Complex.re_ofReal_mul] at hre
  have hcast : (fun θ : Fin (N - 1) → ℝ => (f (suNTorus N θ) : ℂ) * ((suNWeylDensity N θ : ℝ) : ℂ)) =
      fun θ => ((f (suNTorus N θ) * suNWeylDensity N θ : ℝ) : ℂ) := funext fun θ => (Complex.ofReal_mul _ _).symm
  rw [hcast, torusIntegral_ofReal_eq_box] at hre
  have hper (i : Fin (N - 1)) (θ : Fin (N - 1) → ℝ) :
      f (suNTorus N (Function.update θ i (θ i + 2 * Real.pi))) *
        suNWeylDensity N (Function.update θ i (θ i + 2 * Real.pi)) =
      f (suNTorus N θ) * suNWeylDensity N θ := by
    have hdiag (r : Fin N) :
        suNTorusDiag N (Function.update θ i (θ i + 2 * Real.pi)) r = suNTorusDiag N θ r := by
      simp only [suNTorusDiag_eq, suNAngle]
      split_ifs with hr
      · by_cases hri : (⟨r.1, hr⟩ : Fin (N - 1)) = i
        · subst hri; simp only [Function.update_self, Complex.ofReal_add, add_mul, Complex.exp_add]
          rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; rfl,
            Complex.exp_two_pi_mul_I, mul_one]
        · simp [Function.update_of_ne hri]
      · have hsum : ∑ j : Fin (N - 1), Function.update θ i (θ i + 2 * Real.pi) j =
            (∑ j : Fin (N - 1), θ j) + 2 * Real.pi := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
            ← Finset.add_sum_erase _ θ (Finset.mem_univ i)]
          have her : ∑ j ∈ Finset.univ.erase i, Function.update θ i (θ i + 2 * Real.pi) j =
              ∑ j ∈ Finset.univ.erase i, θ j :=
            Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
          rw [her]; ring
        rw [hsum, show ((-(∑ j : Fin (N - 1), θ j + 2 * Real.pi) : ℝ) : ℂ) * Complex.I =
              ((-(∑ j : Fin (N - 1), θ j) : ℝ) : ℂ) * Complex.I + -(2 * (Real.pi : ℂ) * Complex.I) by
            push_cast; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
    have htor : suNTorus N (Function.update θ i (θ i + 2 * Real.pi)) = suNTorus N θ := by
      apply Subtype.ext; change Matrix.diagonal _ = Matrix.diagonal _; congr 1; exact funext hdiag
    have hden : suNWeylDenom N (Function.update θ i (θ i + 2 * Real.pi)) = suNWeylDenom N θ := by
      rw [suNWeylDenom_eq_vandermonde, suNWeylDenom_eq_vandermonde]
      refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun s _ => by rw [hdiag r, hdiag s]
    rw [htor, suNWeylDensity, suNWeylDensity, hden]
  have hshift := boxIntegralR_periodic_shift (N - 1)
    (f := fun θ => f (suNTorus N θ) * suNWeylDensity N θ)
    ((hcont.comp (continuous_suNTorus N)).mul (continuous_suNWeylDensity_lg N)) hper
  rw [hshift] at hre; exact hre

lemma suNWeylDensity_eq_sin_sq (N : ℕ) (θ : Fin (N - 1) → ℝ) :
    suNWeylDensity N θ = ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (4 * Real.sin ((suNAngle N θ p.1 - suNAngle N θ p.2) / 2) ^ 2) := by
  rw [suNWeylDensity, suNWeylDenom_eq_vandermonde, norm_prod, ← Finset.prod_pow]
  have h1 : (∏ i : Fin N, (‖∏ j ∈ Finset.univ.filter (i < ·), (suNTorusDiag N θ i - suNTorusDiag N θ j)‖) ^ 2) =
      ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), ‖suNTorusDiag N θ i - suNTorusDiag N θ j‖ ^ 2 :=
    Finset.prod_congr rfl fun i _ => by rw [norm_prod, ← Finset.prod_pow]
  have h2 : ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
        ‖suNTorusDiag N θ p.1 - suNTorusDiag N θ p.2‖ ^ 2 =
      ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), ‖suNTorusDiag N θ i - suNTorusDiag N θ j‖ ^ 2 := by
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => (Finset.prod_filter _ _).symm
  rw [h1, ← h2]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [suNTorusDiag_eq, suNTorusDiag_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
  set a := suNAngle N θ p.1; set b := suNAngle N θ p.2
  have hcs : (Real.cos a - Real.cos b) * (Real.cos a - Real.cos b) +
      (Real.sin a - Real.sin b) * (Real.sin a - Real.sin b) = 2 - 2 * Real.cos (a - b) := by
    rw [Real.cos_sub]; nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]
  rw [hcs, show Real.cos (a - b) = Real.cos (2 * ((a - b) / 2)) from congrArg Real.cos (by ring),
    Real.cos_two_mul', Real.cos_sq']; ring

lemma card_upperPairs_lg (N : ℕ) :
    (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).card = N * (N - 1) / 2 := by
  let U := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
  let L := Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1)
  let D := Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2)
  have hUL : U.card = L.card := Finset.card_bij (fun p _ => (p.2, p.1))
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
  have hD : D.card = N := by
    simpa using Finset.card_bij (s := D) (t := Finset.univ) (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h ((Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2)))
      (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  have hd1 : Disjoint U L := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hd2 : Disjoint (U ∪ L) D := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    have heq := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with h | h
    · exact ne_of_lt (Finset.mem_filter.mp h).2 heq
    · exact ne_of_gt (Finset.mem_filter.mp h).2 heq
  have hunion : (U ∪ L) ∪ D = Finset.univ := by
    ext p; simp only [U, L, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, ← hUL, hD,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  have hmul : 2 * U.card = N * (N - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]; omega
  rw [← hmul, Nat.mul_div_cancel_left _ (by norm_num)]

lemma one_sub_cos_ge_sq_lg {x : ℝ} (hx : |x| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * x ^ 2 ≤ 1 - Real.cos x := by
  have hsin := Real.mul_le_sin (by positivity : 0 ≤ |x| / 2) (by linarith : |x| / 2 ≤ Real.pi / 2)
  rw [show 2 / Real.pi * (|x| / 2) = |x| / Real.pi by field_simp [Real.pi_ne_zero]] at hsin
  have hsq := (sq_le_sq₀ (by positivity)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))).mpr hsin
  have hcos : 1 - Real.cos x = 2 * (Real.sin (|x| / 2)) ^ 2 := by
    rw [show Real.cos x = Real.cos (2 * (|x| / 2)) by
        rw [show 2 * (|x| / 2) = |x| by ring, Real.cos_abs], Real.cos_two_mul', Real.cos_sq']; ring
  rw [hcos, div_pow, sq_abs] at *; linarith [show (2 / Real.pi ^ 2) * x ^ 2 = 2 * (x ^ 2 / Real.pi ^ 2) by ring]

lemma four_sin_sq_half_ge {x : ℝ} (hx : |x| ≤ Real.pi) :
    (4 / Real.pi ^ 2) * x ^ 2 ≤ 4 * Real.sin (x / 2) ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (one_sub_cos_ge_sq_lg hx) zero_le_two
  have hcos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    rw [show Real.cos x = Real.cos (2 * (x / 2)) from congrArg Real.cos (by ring),
      Real.cos_two_mul', Real.cos_sq']; ring
  rw [hcos] at h
  linarith [show 2 * ((2 / Real.pi ^ 2) * x ^ 2) = (4 / Real.pi ^ 2) * x ^ 2 by ring]

/-- Uniform `κ^{-(N² - 1)/2}` Weyl-integration upper bound on the rescaled denominator. -/
theorem suN_weyl_den_upper {N : ℕ} (hN : 2 ≤ N) :
    ∃ C_den : ℝ, 0 < C_den ∧ ∀ {κ : ℝ}, 0 < κ →
      boxIntegralR (N - 1) (-Real.pi) Real.pi
          (fun θ => Real.exp (-κ * ((N : ℝ) - ((suNTorus N θ).1.trace).re)) * suNWeylDensity N θ) ≤
        C_den * κ ^ (-((N : ℝ) ^ 2 - 1) / 2) := by
  have hN1 : 1 ≤ N - 1 := by omega
  let d : ℕ := N - 1
  let M : ℕ := N * (N - 1) / 2
  have h2M : 2 * M = N * (N - 1) := by
    have heven : Even (N * (N - 1)) := by
      rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    rcases heven with ⟨t, ht⟩; dsimp only [M]; omega
  have hdim_eq : (2 * (M : ℝ) + (d : ℝ)) / 2 = ((N : ℝ) ^ 2 - 1) / 2 := by
    have h1 : ((2 * M : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      rw [h2M, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have h2 : (d : ℝ) = (N : ℝ) - 1 := by
      dsimp only [d]; rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    push_cast at h1; linarith
  let C_den : ℝ :=
    (N : ℝ) ^ (2 * M) * (d : ℝ) ^ M * (d : ℝ) *
      (2 ^ (M + 1) * (M.factorial : ℝ) * Real.exp (1 / 2)) *
      (2 * Real.exp (1 / 2)) ^ (d - 1) *
      (2 / Real.pi ^ 2) ^ (-((N : ℝ) ^ 2 - 1) / 2)
  have hCden_pos : 0 < C_den := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
    positivity
  refine ⟨C_den, hCden_pos, fun {κ} hκ => ?_⟩
  set a := (2 / Real.pi ^ 2) * κ
  have ha : 0 < a := by positivity
  have hD_torus (θ : Fin d → ℝ) :
      (N : ℝ) - ((suNTorus N θ).1.trace).re = ∑ i : Fin N, (1 - Real.cos (suNAngle N θ i)) := by
    have hre : ((suNTorus N θ).1.trace).re = ∑ i : Fin N, Real.cos (suNAngle N θ i) := by
      simp only [suNTorus, Matrix.trace_diagonal, Complex.re_sum, suNTorusDiag_eq, Complex.exp_ofReal_mul_I_re]
    rw [hre, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hpt (θ : Fin d → ℝ) (hθ : ∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) :
      Real.exp (-κ * ((N : ℝ) - ((suNTorus N θ).1.trace).re)) * suNWeylDensity N θ ≤
        (N : ℝ) ^ (2 * M) * (d : ℝ) ^ M *
          ∑ j : Fin d, (∏ i : Fin d, Real.exp (-a * θ i ^ 2) * (if i = j then θ i ^ (2 * M) else 1)) := by
    have hD_ge : (2 / Real.pi ^ 2) * ∑ i : Fin d, θ i ^ 2 ≤ (N : ℝ) - ((suNTorus N θ).1.trace).re := by
      rw [hD_torus, Finset.mul_sum]
      have hsub : ∑ i : Fin d, (1 - Real.cos (θ i)) ≤ ∑ i : Fin N, (1 - Real.cos (suNAngle N θ i)) := by
        let emb : Fin d ↪ Fin N := ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i : Fin N => 1 - Real.cos (suNAngle N θ i))
          (Finset.subset_univ (Finset.univ.map emb))
          (fun i _ _ => sub_nonneg.mpr (Real.cos_le_one (suNAngle N θ i)))
        rw [Finset.sum_map] at h1
        exact (Finset.sum_congr rfl fun i _ => by
          change 1 - Real.cos (θ i) = 1 - Real.cos (suNAngle N θ ⟨i.1, by omega⟩)
          simp [suNAngle, show i.1 < N - 1 from i.isLt]).le.trans h1
      exact (Finset.sum_le_sum fun i _ => one_sub_cos_ge_sq_lg (abs_le.mpr (hθ i))).trans hsub
    have hexp_le : Real.exp (-κ * ((N : ℝ) - ((suNTorus N θ).1.trace).re)) ≤
        ∏ i : Fin d, Real.exp (-a * θ i ^ 2) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]; exact Real.exp_le_exp.mpr (by dsimp only [a]; nlinarith)
    have hdens_le : suNWeylDensity N θ ≤ ((N : ℝ) ^ 2 * ∑ i : Fin d, θ i ^ 2) ^ M := by
      rw [suNWeylDensity_eq_sin_sq, show M = (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).card from
        (card_upperPairs_lg N).symm, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
      have hsin_le : 4 * Real.sin ((suNAngle N θ p.1 - suNAngle N θ p.2) / 2) ^ 2 ≤
          (suNAngle N θ p.1 - suNAngle N θ p.2) ^ 2 := by
        have h1 := Real.abs_sin_le_abs (x := (suNAngle N θ p.1 - suNAngle N θ p.2) / 2)
        have h2 := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h1
        rw [sq_abs, sq_abs] at h2; linarith
      refine hsin_le.trans ?_
      set S := ∑ i : Fin d, θ i ^ 2
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hcoord (k : Fin d) : |θ k| ≤ Real.sqrt S := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
      have hang_le (r : Fin N) : |suNAngle N θ r| ≤ (if r.1 < d then (1 : ℝ) else (d : ℝ)) * Real.sqrt S := by
        unfold suNAngle; split_ifs with hr
        · rw [one_mul]; exact hcoord ⟨r.1, hr⟩
        · rw [abs_neg]
          calc |∑ k : Fin d, θ k| ≤ ∑ k : Fin d, |θ k| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin d, Real.sqrt S := Finset.sum_le_sum fun k _ => hcoord k
            _ = (d : ℝ) * Real.sqrt S := by simp [Finset.sum_const]
      have hlt_d : p.1.1 < d := by have := (Finset.mem_filter.mp hp).2; have := p.2.isLt; dsimp [d]; omega
      have hdiff_le : |suNAngle N θ p.1 - suNAngle N θ p.2| ≤ (N : ℝ) * Real.sqrt S := by
        have h1 := hang_le p.1; rw [if_pos hlt_d, one_mul] at h1
        have h2 := (hang_le p.2).trans (mul_le_mul_of_nonneg_right
          (show (if p.2.1 < d then (1 : ℝ) else (d : ℝ)) ≤ (d : ℝ) by split_ifs <;> [exact_mod_cast hN1; exact le_rfl])
          (Real.sqrt_nonneg S))
        have hdN : (1 : ℝ) + (d : ℝ) = (N : ℝ) := by
          dsimp only [d]; rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
        calc |suNAngle N θ p.1 - suNAngle N θ p.2| ≤ |suNAngle N θ p.1| + |suNAngle N θ p.2| := abs_sub _ _
          _ ≤ Real.sqrt S + (d : ℝ) * Real.sqrt S := add_le_add h1 h2
          _ = (N : ℝ) * Real.sqrt S := by rw [← hdN]; ring
      have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdiff_le
      rwa [sq_abs, mul_pow, Real.sq_sqrt hS_nn] at hsq
    have hpow_sum : (∑ i : Fin d, θ i ^ 2) ^ M ≤ (d : ℝ) ^ M * ∑ j : Fin d, θ j ^ (2 * M) := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d => θ i ^ 2)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have h1 : ∑ i : Fin d, θ i ^ 2 ≤ (d : ℝ) * θ j₀ ^ 2 :=
        (Finset.sum_le_sum fun i hi => hj₀ i hi).trans_eq (by simp [Finset.sum_const])
      have h2 : (∑ i : Fin d, θ i ^ 2) ^ M ≤ (d : ℝ) ^ M * (θ j₀ ^ 2) ^ M := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) h1 M
      rw [← pow_mul] at h2
      have hle_sum : θ j₀ ^ (2 * M) ≤ ∑ j : Fin d, θ j ^ (2 * M) :=
        Finset.single_le_sum (f := fun j : Fin d => θ j ^ (2 * M))
          (fun i _ => by rw [pow_mul]; positivity) (Finset.mem_univ j₀)
      exact h2.trans (mul_le_mul_of_nonneg_left hle_sum (by positivity))
    have hprod_sum : (∏ i : Fin d, Real.exp (-a * θ i ^ 2)) * (∑ j : Fin d, θ j ^ (2 * M)) =
        ∑ j : Fin d, ∏ i : Fin d, Real.exp (-a * θ i ^ 2) * (if i = j then θ i ^ (2 * M) else 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j (fun i => θ i ^ (2 * M)),
        if_pos (Finset.mem_univ j)]
    calc Real.exp (-κ * ((N : ℝ) - ((suNTorus N θ).1.trace).re)) * suNWeylDensity N θ
        ≤ (∏ i : Fin d, Real.exp (-a * θ i ^ 2)) * ((N : ℝ) ^ 2 * ∑ i : Fin d, θ i ^ 2) ^ M :=
          mul_le_mul hexp_le hdens_le (by unfold suNWeylDensity; positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ = (N : ℝ) ^ (2 * M) * ((∏ i : Fin d, Real.exp (-a * θ i ^ 2)) * (∑ i : Fin d, θ i ^ 2) ^ M) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ (N : ℝ) ^ (2 * M) * (d : ℝ) ^ M *
            ∑ j : Fin d, (∏ i : Fin d, Real.exp (-a * θ i ^ 2) * (if i = j then θ i ^ (2 * M) else 1)) := by
          rw [← hprod_sum]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_sum (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
            (pow_nonneg (Nat.cast_nonneg N) (2 * M))).trans_eq (by ring)
  have hcont_lhs : Continuous (fun θ : Fin d → ℝ =>
      Real.exp (-κ * ((N : ℝ) - ((suNTorus N θ).1.trace).re)) * suNWeylDensity N θ) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      ((suNReTr_continuous N).comp (continuous_suNTorus N))))).mul (continuous_suNWeylDensity_lg N)
  have hcont_term (j : Fin d) : Continuous (fun θ : Fin d → ℝ =>
      ∏ i : Fin d, Real.exp (-a * θ i ^ 2) * (if i = j then θ i ^ (2 * M) else 1)) :=
    continuous_finsetProd _ fun i _ => (Real.continuous_exp.comp (continuous_const.mul ((continuous_apply i).pow 2))).mul
      (by split_ifs; exact (continuous_apply i).pow (2 * M); exact continuous_const)
  have hmono := boxIntegralR_mono d (by linarith [Real.pi_pos]) hcont_lhs
    (f := fun θ => Real.exp (-κ * ((N : ℝ) - ((suNTorus N θ).1.trace).re)) * suNWeylDensity N θ)
    (g := fun θ => (N : ℝ) ^ (2 * M) * (d : ℝ) ^ M *
      ∑ j : Fin d, ∏ i : Fin d, Real.exp (-a * θ i ^ 2) * (if i = j then θ i ^ (2 * M) else 1))
    (continuous_const.mul (continuous_finsetSum _ fun j _ => hcont_term j)) hpt
  rw [boxIntegralR_const_mul d, boxIntegralR_sum Finset.univ _ (fun j _ => hcont_term j)] at hmono
  refine hmono.trans ?_
  have hterm_j (j : Fin d) :
      boxIntegralR d (-Real.pi) Real.pi (fun θ => ∏ i : Fin d, Real.exp (-a * θ i ^ 2) * (if i = j then θ i ^ (2 * M) else 1)) ≤
        (2 ^ (M + 1) * (M.factorial : ℝ) * Real.exp (1 / 2)) * (2 * Real.exp (1 / 2)) ^ (d - 1) *
          a ^ (-((N : ℝ) ^ 2 - 1) / 2) := by
    rw [boxIntegralR_prod d (-Real.pi) Real.pi (fun i t => Real.exp (-a * t ^ 2) * (if i = j then t ^ (2 * M) else 1)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hj_val : ∫ t in (-Real.pi)..Real.pi, Real.exp (-a * t ^ 2) * (if j = j then t ^ (2 * M) else 1) ≤
        (2 ^ (M + 1) * (M.factorial : ℝ) * Real.exp (1 / 2)) * a ^ (-(M : ℝ) - 1 / 2) := by
      simpa using integral_exp_neg_sq_pow_le M ha
    have hother : ∏ i ∈ Finset.univ.erase j,
        ∫ t in (-Real.pi)..Real.pi, Real.exp (-a * t ^ 2) * (if i = j then t ^ (2 * M) else 1) ≤
        ((2 * Real.exp (1 / 2)) * a ^ (-(1 / 2 : ℝ))) ^ (d - 1) := by
      have hcard : (Finset.univ.erase j).card = d - 1 := by simp [Finset.card_erase_of_mem]
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun i _ => intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun t _ => by
        split_ifs <;> [exact mul_nonneg (Real.exp_pos _).le (by rw [pow_mul]; positivity); positivity]) fun i hi => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      simpa [hne] using integral_exp_neg_sq_pow_le 0 ha
    have ha_pow : a ^ (-(M : ℝ) - 1 / 2) * (a ^ (-(1 / 2 : ℝ))) ^ (d - 1) = a ^ (-((N : ℝ) ^ 2 - 1) / 2) := by
      rw [← Real.rpow_natCast (a ^ (-(1 / 2 : ℝ))) (d - 1), ← Real.rpow_mul ha.le, ← Real.rpow_add ha]
      congr 1; rw [Nat.cast_sub hN1, Nat.cast_one]; linarith [hdim_eq]
    have hnn_j : 0 ≤ (2 ^ (M + 1) * (M.factorial : ℝ) * Real.exp (1 / 2)) * a ^ (-(M : ℝ) - 1 / 2) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg ha.le _)
    calc (∫ t in (-Real.pi)..Real.pi, Real.exp (-a * t ^ 2) * (if j = j then t ^ (2 * M) else 1)) *
          ∏ i ∈ Finset.univ.erase j,
            ∫ t in (-Real.pi)..Real.pi, Real.exp (-a * t ^ 2) * (if i = j then t ^ (2 * M) else 1)
        ≤ ((2 ^ (M + 1) * (M.factorial : ℝ) * Real.exp (1 / 2)) * a ^ (-(M : ℝ) - 1 / 2)) *
            ((2 * Real.exp (1 / 2)) * a ^ (-(1 / 2 : ℝ))) ^ (d - 1) :=
          mul_le_mul hj_val hother (Finset.prod_nonneg fun i _ =>
            intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun t _ => by
              split_ifs <;> [exact mul_nonneg (Real.exp_pos _).le (by rw [pow_mul]; positivity); positivity]) hnn_j
      _ = (2 ^ (M + 1) * (M.factorial : ℝ) * Real.exp (1 / 2)) * (2 * Real.exp (1 / 2)) ^ (d - 1) *
            (a ^ (-(M : ℝ) - 1 / 2) * (a ^ (-(1 / 2 : ℝ))) ^ (d - 1)) := by rw [mul_pow]; ring
      _ = _ := by rw [ha_pow]
  calc (N : ℝ) ^ (2 * M) * (d : ℝ) ^ M *
        ∑ j : Fin d, boxIntegralR d (-Real.pi) Real.pi (fun θ => ∏ i : Fin d, Real.exp (-a * θ i ^ 2) * (if i = j then θ i ^ (2 * M) else 1))
      ≤ (N : ℝ) ^ (2 * M) * (d : ℝ) ^ M *
          ((d : ℝ) * ((2 ^ (M + 1) * (M.factorial : ℝ) * Real.exp (1 / 2)) * (2 * Real.exp (1 / 2)) ^ (d - 1) *
            a ^ (-((N : ℝ) ^ 2 - 1) / 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg (Nat.cast_nonneg N) _) (pow_nonneg (Nat.cast_nonneg d) _))
        exact (Finset.sum_le_sum fun j _ => hterm_j j).trans_eq (by simp [Finset.sum_const])
    _ = C_den * κ ^ (-((N : ℝ) ^ 2 - 1) / 2) := by
        dsimp only [C_den, a]
        rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 / Real.pi ^ 2) hκ.le]; ring

end
end SymmetryPhysics.YangMills2D.SUN
