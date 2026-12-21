/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.LargeN.GrossWittenWadiaEmpirical
import EverythingIsALie.YangMills2D.LargeN.GrossWittenWadiaQuantile
import EverythingIsALie.YangMills2D.LargeN.GrossWittenWadiaLowerBound

/-!
# Gross–Witten–Wadia (1980) Finite-`N` → Large-`N` Convergence Theorem

Proves the exact finite-`N` to large-`N` free-energy convergence theorem for the 2D `U(N)`
single-plaquette Wilson partition function `uNPlaqPartition N (2 * N / λ)` across ALL
`'t Hooft` couplings `λ > 0` (covering both the weak-coupling gapped phase `0 < λ < 2`
and the strong-coupling ungapped phase `λ ≥ 2`):

1. **Real Weyl integral and periodic torus box bounds (`uNPlaqPartition_eq_weyl_real`,
   `uNPlaqPartition_le_of_pointwise`, `uNPlaqPartition_ge_of_box`):**
   rewrites `uNPlaqPartition N β` as an iterated real torus integral over `(φ, θ)` and
   bounds it above by pointwise maxima and below by `2π`-shifted small coordinate boxes
   around any target eigenangle tuple `q : Fin N → ℝ`.
2. **Large-`N` upper bound (`uNPlaqPartition_largeN_upper_bound`):**
   applies `discrete_gww_le_freeEnergy` to `uNPlaqPartition_le_of_pointwise`.
3. **Large-`N` lower bound (`uNPlaqPartition_largeN_lower_bound`):**
   combines `exists_supported_positive_near_maximizer`, `exists_circle_quantile_lower_bound`,
   and `uNPlaqPartition_ge_of_box` at half-width `δ = c / N³`.
4. **Main convergence and master phase-transition theorem:**
   `tendsto_gww_free_energy` and `gross_witten_wadia_largeN_master`.
-/

namespace EverythingIsALie.YangMills2D.GrossWittenWadia
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open MeasureTheory Set Filter Topology Real
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open scoped BigOperators Real

noncomputable section

/-! ### Section 1: Real Weyl Integral and Periodic Torus Box Bounds -/

private def torusIntegralR : (k : ℕ) → ((Fin k → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | k + 1, f => ∫ t in (0 : ℝ)..(2 * Real.pi), torusIntegralR k (fun v => f (Fin.cons t v))

private lemma continuous_finConsR (k : ℕ) :
    Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) :=
  continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i

private lemma continuous_torusIntegralR {X : Type*} [TopologicalSpace X] :
    ∀ (k : ℕ) {F : X → (Fin k → ℝ) → ℝ}, Continuous (Function.uncurry F) →
      Continuous (fun x => torusIntegralR k (F x))
  | 0, _, hF => hF.comp (continuous_id.prodMk continuous_const)
  | k + 1, F, hF => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_torusIntegralR k (F := fun (p : X × ℝ) v => F p.1 (Fin.cons p.2 v)) <|
        hF.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_finConsR k).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
      0 (2 * Real.pi)

private lemma torusIntegral_ofReal :
    ∀ (k : ℕ) {f : (Fin k → ℝ) → ℝ}, Continuous f →
      torusIntegral k (fun θ => (f θ : ℂ)) = ((torusIntegralR k f : ℝ) : ℂ)
  | 0, _, _ => rfl
  | k + 1, f, hf => by
    simp only [torusIntegral, torusIntegralR]
    have hinner : ∀ t : ℝ, torusIntegral k (fun v => (f (Fin.cons t v) : ℂ)) =
        ((torusIntegralR k (fun v => f (Fin.cons t v)) : ℝ) : ℂ) := fun t =>
      torusIntegral_ofReal k (hf.comp ((continuous_finConsR k).comp (continuous_const.prodMk continuous_id)))
    simp_rw [hinner]
    have hcont : Continuous (fun t : ℝ => torusIntegralR k (fun v => f (Fin.cons t v))) :=
      continuous_torusIntegralR k (hf.comp (continuous_finConsR k))
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 (2 * Real.pi))

private lemma torusIntegralR_nonneg :
    ∀ (k : ℕ) {f : (Fin k → ℝ) → ℝ}, (∀ θ, 0 ≤ f θ) → 0 ≤ torusIntegralR k f
  | 0, _, hnn => hnn Fin.elim0
  | k + 1, _, hnn => intervalIntegral.integral_nonneg (by positivity) fun t _ =>
      torusIntegralR_nonneg k fun v => hnn (Fin.cons t v)

private lemma torusIntegralR_le_const :
    ∀ (k : ℕ) {f : (Fin k → ℝ) → ℝ} {C : ℝ}, Continuous f → (∀ θ, f θ ≤ C) →
      torusIntegralR k f ≤ (2 * Real.pi) ^ k * C
  | 0, _, _, _, hle => by simpa [torusIntegralR] using hle Fin.elim0
  | k + 1, f, C, hf, hle => by
    have hcont : Continuous (fun t : ℝ => torusIntegralR k (fun v => f (Fin.cons t v))) :=
      continuous_torusIntegralR k (hf.comp (continuous_finConsR k))
    calc ∫ t in (0 : ℝ)..(2 * Real.pi), torusIntegralR k (fun v => f (Fin.cons t v))
        ≤ ∫ _t in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi) ^ k * C :=
          intervalIntegral.integral_mono_on (by positivity) (hcont.intervalIntegrable _ _)
            intervalIntegrable_const fun t _ =>
              torusIntegralR_le_const k (hf.comp ((continuous_finConsR k).comp (continuous_const.prodMk continuous_id)))
                fun v => hle (Fin.cons t v)
      _ = (2 * Real.pi) ^ (k + 1) * C := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, pow_succ']; ring

private lemma periodic_integral_ge_box {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t)
    (hg_per : Function.Periodic g (2 * Real.pi)) {c δ m : ℝ} (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi)
    (hm : ∀ t, |t - c| ≤ δ → m ≤ g t) :
    (2 * δ) * m ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), g t := by
  have hshift := hg_per.intervalIntegral_add_eq (c - Real.pi) 0
  rw [zero_add, show c - Real.pi + 2 * Real.pi = c + Real.pi by ring] at hshift
  rw [← hshift]
  have h1 : (∫ t in (c - Real.pi)..(c + Real.pi), g t) =
      (∫ t in (c - Real.pi)..(c - δ), g t) + (∫ t in (c - δ)..(c + δ), g t) +
        (∫ t in (c + δ)..(c + Real.pi), g t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
  have hnn1 : 0 ≤ ∫ t in (c - Real.pi)..(c - δ), g t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => hg_nn t
  have hnn2 : 0 ≤ ∫ t in (c + δ)..(c + Real.pi), g t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => hg_nn t
  have hmid : (2 * δ) * m ≤ ∫ t in (c - δ)..(c + δ), g t := by
    calc (2 * δ) * m = ∫ _t in (c - δ)..(c + δ), m := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ t in (c - δ)..(c + δ), g t := intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const (hg_cont.intervalIntegrable _ _) fun t ht =>
            hm t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  linarith

private lemma torusIntegralR_ge_box :
    ∀ (k : ℕ) {f : (Fin k → ℝ) → ℝ}, Continuous f → (∀ θ, 0 ≤ f θ) →
      (∀ (j : Fin k) (θ : Fin k → ℝ), f (Function.update θ j (θ j + 2 * Real.pi)) = f θ) →
      ∀ {δ m : ℝ} (c : Fin k → ℝ), 0 ≤ δ → δ ≤ Real.pi →
      (∀ θ : Fin k → ℝ, (∀ j : Fin k, |θ j - c j| ≤ δ) → m ≤ f θ) →
      (2 * δ) ^ k * m ≤ torusIntegralR k f
  | 0, f, _, _, _, δ, m, _, _, _, hm => by
      simpa [torusIntegralR] using hm Fin.elim0 fun j => j.elim0
  | k + 1, f, hf, hnn, hper, δ, m, c, hδ0, hδpi, hm => by
      let g : ℝ → ℝ := fun t => torusIntegralR k (fun v => f (Fin.cons t v))
      have hg_cont : Continuous g := continuous_torusIntegralR k (hf.comp (continuous_finConsR k))
      have hg_nn : ∀ t, 0 ≤ g t := fun t => torusIntegralR_nonneg k fun v => hnn (Fin.cons t v)
      have hg_per : Function.Periodic g (2 * Real.pi) := fun t => by
        dsimp only [g]; congr 1; funext v
        have h := hper 0 (Fin.cons t v)
        have hupd : Function.update (Fin.cons t v : Fin (k + 1) → ℝ) 0
            ((Fin.cons t v : Fin (k + 1) → ℝ) 0 + 2 * Real.pi) =
            Fin.cons (t + 2 * Real.pi) v := by
          funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        rwa [hupd] at h
      have hmid : ∀ t, |t - c 0| ≤ δ → (2 * δ) ^ k * m ≤ g t := fun t ht => by
        refine torusIntegralR_ge_box k
          (hf.comp ((continuous_finConsR k).comp (continuous_const.prodMk continuous_id)))
          (fun v => hnn (Fin.cons t v))
          (fun j v => by
            have h := hper j.succ (Fin.cons t v)
            have hupd : Function.update (Fin.cons t v : Fin (k + 1) → ℝ) j.succ
                ((Fin.cons t v : Fin (k + 1) → ℝ) j.succ + 2 * Real.pi) =
                Fin.cons t (Function.update v j (v j + 2 * Real.pi)) := by
              funext i; refine Fin.cases ?_ (fun l => ?_) i
              · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero, Fin.cons_zero]
              · by_cases hlj : l = j
                · subst hlj; simp
                · simp [hlj, Fin.succ_inj]
            rwa [hupd] at h)
          (fun j => c j.succ) hδ0 hδpi fun v hv =>
            hm (Fin.cons t v) (Fin.cases ht hv)
      calc (2 * δ) ^ (k + 1) * m = (2 * δ) * ((2 * δ) ^ k * m) := by rw [pow_succ']; ring
        _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), g t := periodic_integral_ge_box hg_cont hg_nn hg_per hδ0 hδpi hmid

private lemma integral_ofReal_complex_uN {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal

private lemma continuous_uNPlaqIntegrand (N : ℕ) (β : ℝ) :
    Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) =>
      Real.exp (β * ∑ i : Fin N, Real.cos (p.1 + suNAngle N p.2 i)) *
        ‖uNWeylDenom N (fun i => p.1 + suNAngle N p.2 i)‖ ^ 2) := by
  have hang (i : Fin N) : Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) => p.1 + suNAngle N p.2 i) := by
    refine continuous_fst.add ?_; unfold suNAngle; split_ifs with hi
    · exact (continuous_apply (⟨i.1, hi⟩ : Fin (N - 1))).comp continuous_snd
    · exact (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_snd).neg
  refine (Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun i _ => Real.continuous_cos.comp (hang i)))).mul ?_
  have hden : Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) => uNWeylDenom N (fun i => p.1 + suNAngle N p.2 i)) :=
    continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (hang i)).mul continuous_const)).sub
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (hang j)).mul continuous_const))
  exact (continuous_norm.comp hden).pow 2

private lemma continuous_uNPlaqIntegrand_snd (N : ℕ) (β φ : ℝ) :
    Continuous (fun θ : Fin (N - 1) → ℝ =>
      Real.exp (β * ∑ i : Fin N, Real.cos (φ + suNAngle N θ i)) *
        ‖uNWeylDenom N (fun i => φ + suNAngle N θ i)‖ ^ 2) := by
  have hang (i : Fin N) : Continuous (fun θ : Fin (N - 1) → ℝ => φ + suNAngle N θ i) := by
    refine continuous_const.add ?_; unfold suNAngle; split_ifs with hi
    · exact continuous_apply (⟨i.1, hi⟩ : Fin (N - 1))
    · exact (continuous_finsetSum _ fun j _ => continuous_apply j).neg
  refine (Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun i _ => Real.continuous_cos.comp (hang i)))).mul ?_
  have hden : Continuous (fun θ : Fin (N - 1) → ℝ => uNWeylDenom N (fun i => φ + suNAngle N θ i)) :=
    continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (hang i)).mul continuous_const)).sub
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (hang j)).mul continuous_const))
  exact (continuous_norm.comp hden).pow 2

/-- Real iterated Weyl integral formula for `uNPlaqPartition N β` (`N ≥ 2`). -/
theorem uNPlaqPartition_eq_weyl_real {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    uNPlaqPartition N β =
      (1 / ((N.factorial : ℝ) * (2 * Real.pi) ^ N)) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          torusIntegralR (N - 1) (fun θ =>
            Real.exp (β * ∑ i : Fin N, Real.cos (φ + suNAngle N θ i)) *
              ‖uNWeylDenom N (fun i => φ + suNAngle N θ i)‖ ^ 2) := by
  apply Complex.ofReal_injective
  have hcont : Continuous (fun W : CompactU N => (Real.exp (β * (W.1.trace).re) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val))))))
  have hclass : ∀ V W : CompactU N,
      (Real.exp (β * ((V * W * V⁻¹).1.trace).re) : ℂ) = (Real.exp (β * (W.1.trace).re) : ℂ) := fun V W => by
    congr 2; congr 1; congr 1
    change (V.1 * W.1 * V⁻¹.1).trace = W.1.trace
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show V⁻¹.1 * V.1 = 1 from V.2.1, Matrix.one_mul]
  rw [uNPlaqPartition, ← integral_ofReal_complex_uN (fun W : CompactU N => Real.exp (β * (W.1.trace).re)),
    compactUN_haar_weyl_integration hN _ hcont hclass]
  have htr : ∀ (φ : ℝ) (θ : Fin (N - 1) → ℝ),
      ((uNTorus N φ θ).1.trace).re = ∑ i : Fin N, Real.cos (φ + suNAngle N θ i) := fun φ θ => by
    rw [uNTorus_eq_symTorus]
    simp only [uNSymTorus, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Complex.exp_ofReal_mul_I_re _
  have hstep : ∀ φ : ℝ, suNWeylIntegral N (fun θ => (Real.exp (β * ((uNTorus N φ θ).1.trace).re) : ℂ)) =
      ((1 : ℂ) / ((N.factorial : ℂ) * (2 * Real.pi : ℂ) ^ (N - 1))) *
        ((torusIntegralR (N - 1) (fun θ =>
          Real.exp (β * ∑ i : Fin N, Real.cos (φ + suNAngle N θ i)) *
            ‖uNWeylDenom N (fun i => φ + suNAngle N θ i)‖ ^ 2) : ℝ) : ℂ) := fun φ => by
    unfold suNWeylIntegral; congr 1
    have hfun : (fun θ : Fin (N - 1) → ℝ =>
        (Real.exp (β * ((uNTorus N φ θ).1.trace).re) : ℂ) * ((suNWeylDensity N θ : ℝ) : ℂ)) =
        fun θ => ((Real.exp (β * ∑ i : Fin N, Real.cos (φ + suNAngle N θ i)) *
          ‖uNWeylDenom N (fun i => φ + suNAngle N θ i)‖ ^ 2 : ℝ) : ℂ) := funext fun θ => by
      rw [htr φ θ, suNWeylDensity_eq_uNWeylDenom_norm_sq N φ θ, Complex.ofReal_mul]
    rw [hfun]
    exact torusIntegral_ofReal (N - 1) (continuous_uNPlaqIntegrand_snd N β φ)
  simp_rw [hstep, intervalIntegral.integral_const_mul]
  have hcont_phi : Continuous (fun φ : ℝ => torusIntegralR (N - 1) (fun θ =>
      Real.exp (β * ∑ i : Fin N, Real.cos (φ + suNAngle N θ i)) *
        ‖uNWeylDenom N (fun i => φ + suNAngle N θ i)‖ ^ 2)) :=
    continuous_torusIntegralR (N - 1) (continuous_uNPlaqIntegrand N β)
  have hcomm : (∫ x in (0 : ℝ)..(2 * Real.pi),
      ((torusIntegralR (N - 1) (fun θ =>
        Real.exp (β * ∑ i : Fin N, Real.cos (x + suNAngle N θ i)) *
          ‖uNWeylDenom N (fun i => x + suNAngle N θ i)‖ ^ 2) : ℝ) : ℂ)) =
      ((∫ φ in (0 : ℝ)..(2 * Real.pi),
        torusIntegralR (N - 1) (fun θ =>
          Real.exp (β * ∑ i : Fin N, Real.cos (φ + suNAngle N θ i)) *
            ‖uNWeylDenom N (fun i => φ + suNAngle N θ i)‖ ^ 2) : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.intervalIntegral_comp_comm (hcont_phi.intervalIntegrable 0 (2 * Real.pi))
  rw [hcomm, ← mul_assoc, Complex.ofReal_mul]
  congr 1
  have hpow : (2 * (Real.pi : ℂ)) ^ N = (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ)) ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  push_cast; rw [hpow]; ring

/-- Pointwise upper bound on `uNPlaqPartition N β` (`N ≥ 2`). -/
lemma uNPlaqPartition_le_of_pointwise {N : ℕ} (hN : 2 ≤ N) {β C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ α : Fin N → ℝ, Real.exp (β * ∑ i : Fin N, Real.cos (α i)) * ‖uNWeylDenom N α‖ ^ 2 ≤ C) :
    uNPlaqPartition N β ≤ C := by
  rw [uNPlaqPartition_eq_weyl_real hN β]
  have hcont_phi : Continuous (fun φ : ℝ => torusIntegralR (N - 1) (fun θ =>
      Real.exp (β * ∑ i : Fin N, Real.cos (φ + suNAngle N θ i)) *
        ‖uNWeylDenom N (fun i => φ + suNAngle N θ i)‖ ^ 2)) :=
    continuous_torusIntegralR (N - 1) (continuous_uNPlaqIntegrand N β)
  have hint_le : (∫ φ in (0 : ℝ)..(2 * Real.pi), torusIntegralR (N - 1) (fun θ =>
      Real.exp (β * ∑ i : Fin N, Real.cos (φ + suNAngle N θ i)) *
        ‖uNWeylDenom N (fun i => φ + suNAngle N θ i)‖ ^ 2)) ≤ (2 * Real.pi) ^ N * C := by
    calc _ ≤ ∫ _φ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi) ^ (N - 1) * C :=
          intervalIntegral.integral_mono_on (by positivity) (hcont_phi.intervalIntegrable _ _)
            intervalIntegrable_const fun φ _ => torusIntegralR_le_const (N - 1)
              (continuous_uNPlaqIntegrand_snd N β φ) fun θ => hle (fun i => φ + suNAngle N θ i)
      _ = (2 * Real.pi) ^ N * C := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
            show (2 * Real.pi) ^ N = (2 * Real.pi) * (2 * Real.pi) ^ (N - 1) by
              conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']]; ring
  have hfac1 : (1 : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have h2piN : (0 : ℝ) < (2 * Real.pi) ^ N := by positivity
  calc (1 / ((N.factorial : ℝ) * (2 * Real.pi) ^ N)) * _
      ≤ (1 / ((N.factorial : ℝ) * (2 * Real.pi) ^ N)) * ((2 * Real.pi) ^ N * C) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = C / (N.factorial : ℝ) := by field_simp [h2piN.ne', (show (N.factorial : ℝ) ≠ 0 by positivity)]
    _ ≤ C := div_le_self hC hfac1

/-- Box lower bound on `uNPlaqPartition N β` (`N ≥ 2`) around any target eigenangles `q`. -/
lemma uNPlaqPartition_ge_of_box {N : ℕ} (hN : 2 ≤ N) {β δ m_val : ℝ}
    (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi) (q : Fin N → ℝ)
    (hm : ∀ α : Fin N → ℝ, (∀ i : Fin N, |α i - q i| ≤ (N : ℝ) * δ) →
      m_val ≤ Real.exp (β * ∑ i : Fin N, Real.cos (α i)) * ‖uNWeylDenom N α‖ ^ 2) :
    ((2 * δ) ^ N / ((N.factorial : ℝ) * (2 * Real.pi) ^ N)) * m_val ≤ uNPlaqPartition N β := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [uNPlaqPartition_eq_weyl_real hN β]
  let φ₀ : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, q i
  let θ₀ : Fin (N - 1) → ℝ := fun j => q ⟨j.1, by omega⟩ - φ₀
  have hcenter : ∀ i : Fin N, φ₀ + suNAngle N θ₀ i = q i := fun i => by
    unfold suNAngle; split_ifs with hi
    · dsimp only [θ₀]; ring
    · have hq_eq : q i = q ⟨N - 1, by omega⟩ := congrArg q (Fin.ext (by dsimp; have := i.isLt; omega))
      have hsplit : (∑ k : Fin N, q k) = (∑ j : Fin (N - 1), q ⟨j.1, by omega⟩) + q ⟨N - 1, by omega⟩ := by
        cases N with
        | zero => omega
        | succ k => rw [Fin.sum_univ_castSucc]; rfl
      have hsum_θ : ∑ j : Fin (N - 1), θ₀ j = (∑ j : Fin (N - 1), q ⟨j.1, by omega⟩) - ((N - 1 : ℕ) : ℝ) * φ₀ := by
        simp only [θ₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hNφ : (N : ℝ) * φ₀ = ∑ k : Fin N, q k := by dsimp only [φ₀]; field_simp [hNpos.ne']
      rw [hsum_θ, hq_eq, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; linarith
  have hper_alpha : ∀ (α α' : Fin N → ℝ), (∀ i, ∃ z : ℤ, α' i = α i + z * (2 * Real.pi)) →
      Real.exp (β * ∑ i : Fin N, Real.cos (α' i)) * ‖uNWeylDenom N α'‖ ^ 2 =
        Real.exp (β * ∑ i : Fin N, Real.cos (α i)) * ‖uNWeylDenom N α‖ ^ 2 := by
    intro α α' hz
    have hcos : ∀ i, Real.cos (α' i) = Real.cos (α i) := fun i => by
      obtain ⟨z, hz⟩ := hz i; rw [hz, Real.cos_add_int_mul_two_pi]
    have hexp : ∀ i, Complex.exp ((α' i : ℂ) * Complex.I) = Complex.exp ((α i : ℂ) * Complex.I) := fun i => by
      obtain ⟨z, hz⟩ := hz i
      rw [hz, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, add_mul, Complex.exp_add,
        show (z : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (z : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hden : uNWeylDenom N α' = uNWeylDenom N α := by
      unfold uNWeylDenom
      exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by rw [hexp i, hexp j]
    simp_rw [hcos, hden]
  let g : ℝ → ℝ := fun φ => torusIntegralR (N - 1) (fun θ =>
    Real.exp (β * ∑ i : Fin N, Real.cos (φ + suNAngle N θ i)) *
      ‖uNWeylDenom N (fun i => φ + suNAngle N θ i)‖ ^ 2)
  have hg_cont : Continuous g := continuous_torusIntegralR (N - 1) (continuous_uNPlaqIntegrand N β)
  have hg_nn : ∀ φ, 0 ≤ g φ := fun φ => torusIntegralR_nonneg (N - 1) fun _ => by positivity
  have hg_per : Function.Periodic g (2 * Real.pi) := fun φ => by
    dsimp only [g]; congr 1; funext θ
    exact hper_alpha _ _ fun i => ⟨1, by push_cast; ring⟩
  have hmid : ∀ φ, |φ - φ₀| ≤ δ → (2 * δ) ^ (N - 1) * m_val ≤ g φ := fun φ hφ => by
    refine torusIntegralR_ge_box (N - 1) (continuous_uNPlaqIntegrand_snd N β φ)
      (fun _ => by positivity)
      (fun j θ => hper_alpha _ _ fun i => by
        unfold suNAngle; split_ifs with hi
        · by_cases hij : (⟨i.1, hi⟩ : Fin (N - 1)) = j
          · refine ⟨1, ?_⟩; rw [hij, Function.update_self]; push_cast; ring
          · refine ⟨0, ?_⟩; rw [Function.update_of_ne hij]; push_cast; ring
        · refine ⟨-1, ?_⟩
          rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          push_cast; ring)
      θ₀ hδ0 hδpi fun θ hθ => hm _ fun i => by
        rw [← hcenter i]
        unfold suNAngle; split_ifs with hi
        · have h1 := abs_add_le (φ - φ₀) (θ ⟨i.1, hi⟩ - θ₀ ⟨i.1, hi⟩)
          have h2 : (φ + θ ⟨i.1, hi⟩) - (φ₀ + θ₀ ⟨i.1, hi⟩) = (φ - φ₀) + (θ ⟨i.1, hi⟩ - θ₀ ⟨i.1, hi⟩) := by ring
          have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          rw [h2]; nlinarith [hθ ⟨i.1, hi⟩]
        · have hsum_diff : ∑ j : Fin (N - 1), (θ j - θ₀ j) = (∑ j : Fin (N - 1), θ j) - ∑ j : Fin (N - 1), θ₀ j :=
            Finset.sum_sub_distrib _ _
          have h2 : (φ + -∑ j : Fin (N - 1), θ j) - (φ₀ + -∑ j : Fin (N - 1), θ₀ j) =
              (φ - φ₀) - ∑ j : Fin (N - 1), (θ j - θ₀ j) := by linarith
          rw [h2]
          have hsum : |∑ j : Fin (N - 1), (θ j - θ₀ j)| ≤ ((N - 1 : ℕ) : ℝ) * δ :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun j _ => hθ j).trans_eq (by simp [Finset.sum_const]))
          have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          have htri : |(φ - φ₀) - ∑ j : Fin (N - 1), (θ j - θ₀ j)| ≤
              |φ - φ₀| + |∑ j : Fin (N - 1), (θ j - θ₀ j)| := by
            simpa only [sub_zero, zero_sub, abs_neg] using
              abs_sub_le (φ - φ₀) 0 (∑ j : Fin (N - 1), (θ j - θ₀ j))
          nlinarith [hφ, hsum, hcast, htri]
  have hint_ge : (2 * δ) ^ N * m_val ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
    calc (2 * δ) ^ N * m_val = (2 * δ) * ((2 * δ) ^ (N - 1) * m_val) := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
          rw [mul_assoc]
      _ ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := periodic_integral_ge_box hg_cont hg_nn hg_per hδ0 hδpi hmid
  calc ((2 * δ) ^ N / ((N.factorial : ℝ) * (2 * Real.pi) ^ N)) * m_val
      = (1 / ((N.factorial : ℝ) * (2 * Real.pi) ^ N)) * ((2 * δ) ^ N * m_val) := by ring
    _ ≤ (1 / ((N.factorial : ℝ) * (2 * Real.pi) ^ N)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ :=
        mul_le_mul_of_nonneg_left hint_ge (by positivity)

/-! ### Section 2: Large-`N` Convergence and Gross–Witten–Wadia Master Theorem -/

private lemma tendsto_log_div_nat_gww :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def, pow_one, one_mul, add_zero] using h

/-- **Large-`N` Upper Bound for the 2D `U(N)` Single-Plaquette Wilson Free Energy**
    for every `'t Hooft` coupling `λ > 0`. -/
theorem uNPlaqPartition_largeN_upper_bound {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 / (N : ℝ) ^ 2) * Real.log (uNPlaqPartition N (2 * (N : ℝ) / lam)) < gwwFreeEnergy lam + ε := by
  have hcont : Tendsto (fun r : ℝ => (2 / lam) * (1 - r) - Real.log r) (𝓝 1) (𝓝 0) := by
    have h1 : ContinuousAt (fun r : ℝ => (2 / lam) * (1 - r) - Real.log r) 1 :=
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).sub (Real.continuousAt_log one_ne_zero)
    simpa [Real.log_one] using h1.tendsto
  obtain ⟨δr, hδr_pos, hδr⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (Iio_mem_nhds (show 0 < ε / 2 by linarith)))
  let r : ℝ := 1 - min (1 / 4) (δr / 2)
  have hr0 : 0 < r := by dsimp only [r]; linarith [min_le_left (1 / 4 : ℝ) (δr / 2)]
  have hr1 : r < 1 := by dsimp only [r]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : 0 < δr / 2)]
  have hr_gap : (2 / lam) * (1 - r) - Real.log r < ε / 2 := by
    have hdist : dist r 1 < δr := by
      rw [Real.dist_eq, show r - 1 = -min (1 / 4) (δr / 2) by dsimp only [r]; ring,
        abs_neg, abs_of_pos (lt_min (by norm_num) (by linarith))]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact mem_Iio.mp (hδr hdist)
  have htail : Tendsto (fun N : ℕ => -Real.log (1 - r ^ 2) / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, htail.eventually (Iio_mem_nhds (show 0 < ε / 2 by linarith))] with N hN herr
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hZ_le : uNPlaqPartition N (2 * (N : ℝ) / lam) ≤
      Real.exp ((N : ℝ) ^ 2 *
        (gwwFreeEnergy lam + (2 / lam) * (1 - r) - Real.log r - Real.log (1 - r ^ 2) / (N : ℝ))) :=
    uNPlaqPartition_le_of_pointwise hN (Real.exp_pos _).le fun α =>
      discrete_gww_le_freeEnergy (by omega) hlam hr0 hr1 α
  have hlog := Real.log_le_log (uNPlaqPartition_pos N _) hZ_le
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (N : ℝ) ^ 2)
  rw [← mul_assoc, one_div_mul_cancel (sq_pos_of_pos hNpos).ne', one_mul] at hmul
  linarith [show -Real.log (1 - r ^ 2) / (N : ℝ) = -(Real.log (1 - r ^ 2) / (N : ℝ)) by ring]

/-- **Large-`N` Lower Bound for the 2D `U(N)` Single-Plaquette Wilson Free Energy**
    for every `'t Hooft` coupling `λ > 0`. -/
theorem uNPlaqPartition_largeN_lower_bound {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      gwwFreeEnergy lam - ε < (1 / (N : ℝ) ^ 2) * Real.log (uNPlaqPartition N (2 * (N : ℝ) / lam)) := by
  obtain ⟨s, m, M, ρ, hs0, hs1, hm, hmM, hρ, hsupp, hbounds, hE_ρ⟩ :=
    exists_supported_positive_near_maximizer hlam hε
  obtain ⟨c_δ, C₁, C₂, N₀, hcδ, hC₁, hC₂, hN₀, hquant⟩ :=
    exists_circle_quantile_lower_bound hs0 hs1 hm hmM hρ hsupp hbounds
  let c : ℝ := min c_δ Real.pi
  have hc_pos : 0 < c := lt_min hcδ Real.pi_pos
  have herr_tendsto : Tendsto (fun N : ℕ =>
      (2 / lam) * (C₁ / (N : ℝ)) + C₂ * (1 + Real.log (N : ℝ)) / (N : ℝ) +
        (4 * Real.log (N : ℝ) + |Real.log (c / Real.pi)|) / (N : ℝ)) atTop (nhds 0) := by
    have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have h1 : Tendsto (fun N : ℕ => (2 / lam) * (C₁ / (N : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) :
        Tendsto (fun N : ℕ => C₁ / (N : ℝ)) atTop (nhds 0)).const_mul (2 / lam)
    have h2 : Tendsto (fun N : ℕ => C₂ * (1 + Real.log (N : ℝ)) / (N : ℝ)) atTop (nhds 0) := by
      have h := (hinv.add tendsto_log_div_nat_gww).const_mul C₂
      rw [add_zero, mul_zero] at h; exact h.congr fun N => by ring
    have h3 : Tendsto (fun N : ℕ => (4 * Real.log (N : ℝ) + |Real.log (c / Real.pi)|) / (N : ℝ)) atTop (nhds 0) := by
      have h := (tendsto_log_div_nat_gww.const_mul 4).add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) :
          Tendsto (fun N : ℕ => |Real.log (c / Real.pi)| / (N : ℝ)) atTop (nhds 0))
      rw [mul_zero, add_zero] at h; exact h.congr fun N => by ring
    simpa using (h1.add h2).add h3
  filter_upwards [eventually_ge_atTop N₀, herr_tendsto.eventually (Iio_mem_nhds (show 0 < ε / 2 by linarith))] with N hN herr
  have hN2 : 2 ≤ N := hN₀.trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨q, hq⟩ := hquant N hN
  let δ : ℝ := c / (N : ℝ) ^ 3
  have hδ0 : 0 < δ := by positivity
  have hδpi : δ ≤ Real.pi := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N))
    exact (div_le_self hc_pos.le hN1).trans (min_le_right _ _)
  let E_lo : ℝ := gwwEnergy lam ρ - (2 / lam) * (C₁ / (N : ℝ)) - C₂ * (1 + Real.log (N : ℝ)) / (N : ℝ)
  have hbox_pt : ∀ α : Fin N → ℝ, (∀ i : Fin N, |α i - q i| ≤ (N : ℝ) * δ) →
      Real.exp ((N : ℝ) ^ 2 * E_lo) ≤
        Real.exp ((2 * (N : ℝ) / lam) * ∑ i : Fin N, Real.cos (α i)) * ‖uNWeylDenom N α‖ ^ 2 := by
    intro α hα
    have hα' : ∀ i : Fin N, |α i - q i| ≤ c_δ / (N : ℝ) ^ 2 := fun i =>
      (hα i).trans (by
        dsimp only [δ]
        have heq : (N : ℝ) * (c / (N : ℝ) ^ 3) = c / (N : ℝ) ^ 2 := by field_simp [hNpos.ne']
        rw [heq]; exact div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    obtain ⟨hcos_lo, hlog_lo, hden_pos⟩ := hq α hα'
    rw [← Real.exp_log hden_pos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul_cos := mul_le_mul_of_nonneg_left hcos_lo (by positivity : 0 ≤ 2 / lam)
    have hcomb : E_lo ≤ (2 / lam) * ((1 / (N : ℝ)) * ∑ i : Fin N, Real.cos (α i)) +
        (1 / (N : ℝ) ^ 2) * Real.log (‖uNWeylDenom N α‖ ^ 2) := by
      dsimp only [E_lo]; unfold gwwEnergy; linarith
    have hN2_mul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg (N : ℝ))
    have hrhs : (N : ℝ) ^ 2 * ((2 / lam) * ((1 / (N : ℝ)) * ∑ i : Fin N, Real.cos (α i)) +
        (1 / (N : ℝ) ^ 2) * Real.log (‖uNWeylDenom N α‖ ^ 2)) =
        (2 * (N : ℝ) / lam) * ∑ i : Fin N, Real.cos (α i) + Real.log (‖uNWeylDenom N α‖ ^ 2) := by
      field_simp [hNpos.ne']
    linarith
  have hZ_ge := uNPlaqPartition_ge_of_box hN2 hδ0.le hδpi q hbox_pt
  have hvol_pos : 0 < (2 * δ) ^ N / ((N.factorial : ℝ) * (2 * Real.pi) ^ N) := by
    have : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    positivity
  have hlogZ := Real.log_le_log (mul_pos hvol_pos (Real.exp_pos _)) hZ_ge
  rw [Real.log_mul hvol_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlogZ
  have hlog_vol : -((N : ℝ) * (4 * Real.log (N : ℝ) + |Real.log (c / Real.pi)|)) ≤
      Real.log ((2 * δ) ^ N / ((N.factorial : ℝ) * (2 * Real.pi) ^ N)) := by
    have hfac_le : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    have hfac_pos : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    have hlog_fac : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log hfac_pos hfac_le
    have hdiv_eq : (2 * δ) ^ N / ((N.factorial : ℝ) * (2 * Real.pi) ^ N) =
        (c / Real.pi) ^ N / ((N.factorial : ℝ) * ((N : ℝ) ^ 3) ^ N) := by
      dsimp only [δ]
      rw [mul_pow, mul_pow, div_pow, div_pow]
      field_simp [hNpos.ne', Real.pi_ne_zero, hfac_pos.ne']
    rw [hdiv_eq, Real.log_div (pow_ne_zero N (by positivity)) (by positivity),
      Real.log_mul hfac_pos.ne' (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    have hNabs : -((N : ℝ) * |Real.log (c / Real.pi)|) ≤ (N : ℝ) * Real.log (c / Real.pi) := by
      nlinarith [neg_abs_le (Real.log (c / Real.pi))]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlogZ (by positivity : 0 ≤ 1 / (N : ℝ) ^ 2)
  have hdiv_vol : -((4 * Real.log (N : ℝ) + |Real.log (c / Real.pi)|) / (N : ℝ)) ≤
      (1 / (N : ℝ) ^ 2) * Real.log ((2 * δ) ^ N / ((N.factorial : ℝ) * (2 * Real.pi) ^ N)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_vol (by positivity : 0 ≤ 1 / (N : ℝ) ^ 2)
    have heq : (1 / (N : ℝ) ^ 2) * -((N : ℝ) * (4 * Real.log (N : ℝ) + |Real.log (c / Real.pi)|)) =
        -((4 * Real.log (N : ℝ) + |Real.log (c / Real.pi)|) / (N : ℝ)) := by field_simp [hNpos.ne']
    linarith
  rw [mul_add, ← mul_assoc, one_div_mul_cancel (sq_pos_of_pos hNpos).ne', one_mul] at hmul
  dsimp only [E_lo] at hmul; linarith

/-- **Gross–Witten–Wadia (1980) Finite-`N` → Large-`N` Free-Energy Convergence Theorem:**
    for EVERY `'t Hooft` coupling `λ > 0` (covering both weak coupling `0 < λ < 2` and strong
    coupling `λ ≥ 2`),
    `(1 / N²) * log Z_{U(N)}(2 N / λ) → gwwFreeEnergy λ` as `N → ∞`. -/
theorem tendsto_gww_free_energy {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ) ^ 2) * Real.log (uNPlaqPartition N (2 * (N : ℝ) / lam)))
      atTop (nhds (gwwFreeEnergy lam)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((uNPlaqPartition_largeN_upper_bound hlam hε).and (uNPlaqPartition_largeN_lower_bound hlam hε))
  exact ⟨N₀, fun N hN => by
    rw [Real.dist_eq, abs_lt]
    have ⟨hup, hlo⟩ := hN₀ N hN
    exact ⟨by linarith, by linarith⟩⟩

/-- **Gross–Witten–Wadia Large-`N` Master Theorem:**
    unifies exact finite-`N` → large-`N` convergence `(1 / N²) log Z_{U(N)}(2 N / λ) → gwwFreeEnergy λ`
    for ALL `λ > 0`, explicit weak- and strong-coupling limits, the all-`N` Heine–Szegő Toeplitz
    Bessel determinant, the strict finite-`N` strong-coupling upper bound, variational optimality,
    and the exact third-order phase transition at `λ_c = 2`. -/
theorem gross_witten_wadia_largeN_master :
    (∀ lam : ℝ, 0 < lam →
      Tendsto (fun N : ℕ => (1 / (N : ℝ) ^ 2) * Real.log (uNPlaqPartition N (2 * (N : ℝ) / lam)))
        atTop (nhds (gwwFreeEnergy lam))) ∧
    (∀ lam : ℝ, 0 < lam → lam ≤ 2 →
      Tendsto (fun N : ℕ => (1 / (N : ℝ) ^ 2) * Real.log (uNPlaqPartition N (2 * (N : ℝ) / lam)))
        atTop (nhds (2 / lam - 3 / 4 - (1 / 2 : ℝ) * Real.log (2 / lam)))) ∧
    (∀ lam : ℝ, 2 ≤ lam →
      Tendsto (fun N : ℕ => (1 / (N : ℝ) ^ 2) * Real.log (uNPlaqPartition N (2 * (N : ℝ) / lam)))
        atTop (nhds (1 / lam ^ 2))) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ (β : ℝ), uNPlaqPartition N β = (besselToeplitzMatrix N β).det) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ {lam : ℝ}, 2 ≤ lam →
      (1 / (N : ℝ) ^ 2) * Real.log (uNPlaqPartition N (2 * (N : ℝ) / lam)) < gwwFreeEnergy lam) ∧
    ContDiffOn ℝ 2 gwwFreeEnergy (Ioi 0) ∧
    deriv^[3] gwwFreeEnergyStrong 2 - deriv^[3] gwwFreeEnergyWeak 2 = -(1 / 8) ∧
    ¬ DifferentiableAt ℝ (deriv (deriv gwwFreeEnergy)) 2 := by
  have htr := gww_third_order_phase_transition
  refine ⟨fun _ hlam => tendsto_gww_free_energy hlam,
    fun lam hlam hle => by simpa [gwwFreeEnergy, gwwFreeEnergyWeak, hle] using tendsto_gww_free_energy hlam,
    fun lam hge => by
      have hF : gwwFreeEnergy lam = 1 / lam ^ 2 := by
        rcases eq_or_lt_of_le hge with rfl | hgt
        · simp [gwwFreeEnergy, gwwFreeEnergyWeak]; norm_num
        · simp [gwwFreeEnergy, gwwFreeEnergyStrong, not_le.mpr hgt]
      rw [← hF]; exact tendsto_gww_free_energy (by linarith),
    fun N hN β => uNPlaqPartition_eq_det_besselIZ hN β,
    fun N hN lam hlam => (uN_strong_coupling_comparison hlam).1 N hN,
    htr.1,
    by rw [htr.2.2.2.2.1, htr.2.2.2.2.2.1]; norm_num,
    htr.2.2.2.2.2.2.1⟩

end
end EverythingIsALie.YangMills2D.GrossWittenWadia
