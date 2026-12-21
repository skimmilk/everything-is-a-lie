/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.U1Wilson
import EverythingIsALie.CompactLie.Classical.UNPSUNHaarWeylIntegration

/-!
# Exact All-`N` `U(N)` Heine–Szegő Toeplitz Bessel Determinant

Establishes the exact all-`N` (`N ≥ 1`) Heine–Szegő / Andreief Toeplitz Bessel
determinant identity for the 2D `U(N)` single-plaquette Wilson integral
`uNPlaqPartition N β = ∫_{U(N)} exp(β Re Tr W) dμ_{U(N)}(W)` directly from
`compactUN_haar_weyl_integration` and the two-sided Jacobi–Anger expansion
`hasSum_u1PlaqWeight_besselIZ`:

- `uNPlaqPartition_eq_det_besselIZ`:
  `uNPlaqPartition N β = Matrix.det (fun j k : Fin N => besselIZ ((j : ℤ) - (k : ℤ)) β)`
  for every `N ≥ 1` and `β : ℝ`.
- `uNPlaqPartition_benchmarks`: concrete `N = 1` (`I_0(β)`), `N = 2` (`I_0(β)^2 - I_1(β)^2`),
  and `N = 3` benchmarks.

The companion all-`N` strong-coupling upper bound `Z_{U(N)}(β) ≤ exp (β^2 / 4)` is proved
in `YangMills2DUNChamberPaths.lean` and `YangMills2DUNStrongBound.lean`.
-/

namespace EverythingIsALie.YangMills2D.GrossWittenWadia
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped BigOperators Matrix Real ENNReal
open EverythingIsALie.Lie EverythingIsALie.YangMills2D.U1Wilson
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion MeasureTheory

noncomputable section

/-! ### 1. Exact All-`N` (`N ≥ 1`) `U(N)` Heine–Szegő Toeplitz Bessel Determinant -/

/-- Exact `U(N)` single-plaquette Wilson partition function `Z_{U(N)}(β) = ∫_{U(N)} exp(β Re Tr W) dμ`. -/
def uNPlaqPartition (N : ℕ) (β : ℝ) : ℝ :=
  ∫ W : CompactU N, Real.exp (β * (W.1.trace).re) ∂(uNHaarMeasure N)

/-- `N × N` symmetric Toeplitz matrix of modified Bessel functions `T_N(j, k) = I_{j - k}(β)`. -/
def besselToeplitzMatrix (N : ℕ) (β : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k => besselIZ ((j : ℤ) - (k : ℤ)) β

lemma uNPlaqPartition_pos (N : ℕ) [NeZero N] (β : ℝ) : 0 < uNPlaqPartition N β := by
  have hcont : Continuous (fun W : CompactU N => Real.exp (β * (W.1.trace).re)) :=
    Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)))))
  have hlb : ∀ W : CompactU N, Real.exp (-|β| * (N : ℝ)) ≤ Real.exp (β * (W.1.trace).re) := fun W => by
    refine Real.exp_le_exp.mpr ?_
    have htr : |(W.1.trace).re| ≤ (N : ℝ) := by
      rw [Matrix.trace, Complex.re_sum]
      calc |∑ i : Fin N, (W.1 i i).re| ≤ ∑ i : Fin N, |(W.1 i i).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have hcol : ∑ k : Fin N, ‖W.1 k i‖ ^ 2 = 1 := by
              have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp W.2) i) i
              have hre := congrArg Complex.re h
              simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum,
                Matrix.star_apply, Complex.star_def] at hre
              rw [← hre]; refine Finset.sum_congr rfl fun k _ => ?_
              have hk : ((starRingEnd ℂ) (W.1 k i) * W.1 k i).re = ‖W.1 k i‖ ^ 2 := by
                rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
              exact hk.symm
            have hle1 : ‖W.1 i i‖ ^ 2 ≤ 1 := hcol ▸
              Finset.single_le_sum (f := fun k : Fin N => ‖W.1 k i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
            have hnorm1 : ‖W.1 i i‖ ≤ 1 := by nlinarith [norm_nonneg (W.1 i i)]
            exact (Complex.abs_re_le_norm _).trans hnorm1
        _ = (N : ℝ) := by simp
    have h1 : |β * (W.1.trace).re| ≤ |β| * (N : ℝ) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left htr (abs_nonneg β)
    linarith [(abs_le.mp h1).1]
  have hmono := integral_mono (integrable_const (μ := uNHaarMeasure N) (Real.exp (-|β| * (N : ℝ))))
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hlb
  simp only [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le (Real.exp_pos _) hmono

private lemma norm_torusIntegral_le_const :
    ∀ (k : ℕ) {f : (Fin k → ℝ) → ℂ} {C : ℝ},
      Continuous f → 0 ≤ C → (∀ θ, ‖f θ‖ ≤ C) → ‖torusIntegral k f‖ ≤ (2 * Real.pi) ^ k * C
  | 0, _, _, _, _, hle => by simpa [torusIntegral] using hle Fin.elim0
  | k + 1, f, C, hf, hC, hle => by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hcons : Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) :=
      continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
    calc ‖∫ t in (0 : ℝ)..(2 * Real.pi), torusIntegral k (fun v => f (Fin.cons t v))‖
        ≤ ((2 * Real.pi) ^ k * C) * |2 * Real.pi - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t _ =>
            norm_torusIntegral_le_const k (hf.comp (hcons.comp (continuous_const.prodMk continuous_id))) hC
              fun v => hle (Fin.cons t v)
      _ = (2 * Real.pi) ^ (k + 1) * C := by rw [sub_zero, abs_of_nonneg h2pi, pow_succ']; ring

private lemma hasSum_torusIntegral_of_uniform {ι : Type*} [Countable ι] :
    ∀ (k : ℕ) {F : ι → (Fin k → ℝ) → ℂ} {B : ι → ℝ},
      (∀ a, Continuous (F a)) → (∀ a θ, ‖F a θ‖ ≤ B a) → Summable B →
      HasSum (fun a => torusIntegral k (F a)) (torusIntegral k (fun θ => ∑' a, F a θ))
  | 0, F, B, _, hle, hB => by
    simpa [torusIntegral] using (Summable.of_norm_bounded hB fun a => hle a Fin.elim0).hasSum
  | k + 1, F, B, hcont, hle, hB => by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hcons : Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) :=
      continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
    let G : ι → ℝ → ℂ := fun a t => torusIntegral k (fun v => F a (Fin.cons t v))
    have hG_cont (a : ι) : Continuous (G a) := continuous_torusIntegral k ((hcont a).comp hcons)
    have hG_int (a : ι) : Integrable (G a) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      (hG_cont a).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hB_nn (a : ι) : 0 ≤ B a := le_trans (norm_nonneg _) (hle a 0)
    have hsum_int : Summable (fun a => ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G a t‖) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun a => ?_)
        (hB.mul_left ((2 * Real.pi) ^ (k + 1)))
      calc ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G a t‖
          ≤ ∫ _t in Set.Ioc (0 : ℝ) (2 * Real.pi), (2 * Real.pi) ^ k * B a :=
            setIntegral_mono_on (hG_int a).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun t _ =>
                norm_torusIntegral_le_const k ((hcont a).comp (hcons.comp (continuous_const.prodMk continuous_id)))
                  (hB_nn a) fun v => hle a (Fin.cons t v)
        _ = (2 * Real.pi) ^ (k + 1) * B a := by simp [Real.volume_real_Ioc_of_le h2pi, pow_succ']; ring
    have hswap := hasSum_integral_of_summable_integral_norm hG_int hsum_int
    have hrhs : ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑' a, G a t =
        torusIntegral (k + 1) (fun θ => ∑' a, F a θ) := by
      rw [torusIntegral, intervalIntegral.integral_of_le h2pi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      exact (hasSum_torusIntegral_of_uniform k
        (fun a => (hcont a).comp (hcons.comp (continuous_const.prodMk continuous_id)))
        (fun a v => hle a (Fin.cons t v)) hB).tsum_eq
    rw [hrhs] at hswap
    exact hswap.congr_fun fun a => by dsimp only [G]; rw [torusIntegral, intervalIntegral.integral_of_le h2pi]

private lemma uNTorus_fourier_integral {N : ℕ} (hN : 1 ≤ N) (q : Fin N → ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) *
          torusIntegral (N - 1) (fun θ => ∏ i : Fin N,
            Complex.exp ((q i : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I)) =
      if q = 0 then 1 else 0 := by
  let qdiff : Fin (N - 1) → ℤ := fun j => q ⟨j.1, by omega⟩ - q ⟨N - 1, by omega⟩
  have hinner (φ : ℝ) :
      torusIntegral (N - 1) (fun θ => ∏ i : Fin N,
          Complex.exp ((q i : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (Complex.I * ((∑ i : Fin N, q i : ℤ) : ℂ) * (φ : ℂ)) *
          (if qdiff = 0 then (2 * Real.pi : ℂ) ^ (N - 1) else 0) := by
    have hfac (θ : Fin (N - 1) → ℝ) :
        ∏ i : Fin N, Complex.exp ((q i : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I) =
          Complex.exp (Complex.I * ((∑ i : Fin N, q i : ℤ) : ℂ) * (φ : ℂ)) *
            ∏ j : Fin (N - 1), Complex.exp ((qdiff j : ℂ) * (θ j : ℂ) * Complex.I) := by
      rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]; congr 1
      have hsplit : ∑ i : Fin N, (q i : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I =
          Complex.I * ((∑ i : Fin N, q i : ℤ) : ℂ) * (φ : ℂ) +
            ∑ i : Fin N, (q i : ℂ) * (suNAngle N θ i : ℂ) * Complex.I := by
        simp only [Complex.ofReal_add, mul_add, add_mul, Finset.sum_add_distrib, Int.cast_sum,
          Finset.mul_sum, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsplit]; congr 1
      cases N with
      | zero => omega
      | succ k =>
        rw [Fin.sum_univ_castSucc]
        have hlast : suNAngle (k + 1) θ (Fin.last k) = -∑ j : Fin k, θ j := by simp [suNAngle, Fin.last]
        have hcast (j : Fin k) : suNAngle (k + 1) θ j.castSucc = θ j := by simp [suNAngle, j.isLt]
        simp_rw [hcast, hlast, Complex.ofReal_neg, Complex.ofReal_sum, mul_neg, neg_mul,
          Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.castSucc = (⟨j.1, by omega⟩ : Fin (k + 1)) := rfl
        simp only [qdiff, Nat.add_sub_cancel, Int.cast_sub, Fin.last, hj]; ring
    simp_rw [hfac, torusIntegral_const_mul, torusIntegral_fourier]
  simp_rw [hinner]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  by_cases hqd : qdiff = 0
  · simp only [hqd, ↓reduceIte]
    have hconst : ∀ φ : ℝ, ((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) *
        (Complex.exp (Complex.I * ((∑ i : Fin N, q i : ℤ) : ℂ) * (φ : ℂ)) * (2 * Real.pi : ℂ) ^ (N - 1)) =
        Complex.exp (Complex.I * ((∑ i : Fin N, q i : ℤ) : ℂ) * (φ : ℂ)) := fun φ => by
      field_simp [pow_ne_zero (N - 1) hpi]
    simp_rw [hconst]
    have h0 := u1_character_orthogonality (∑ i : Fin N, q i) 0
    simp only [sub_zero] at h0; rw [h0]
    have hiff : (∑ i : Fin N, q i = 0) ↔ q = 0 := by
      have hall : ∀ i : Fin N, q i = q ⟨N - 1, by omega⟩ := fun i => by
        by_cases hi : i.1 < N - 1
        · exact sub_eq_zero.mp (congrFun hqd ⟨i.1, hi⟩)
        · congr 1; exact Fin.ext (by dsimp; omega)
      rw [show ∑ i : Fin N, q i = (N : ℤ) * q ⟨N - 1, by omega⟩ by
        simp_rw [hall]; simp [Finset.sum_const]]
      constructor
      · intro hs
        have hq0 : q ⟨N - 1, by omega⟩ = 0 := (mul_eq_zero.mp hs).resolve_left (by exact_mod_cast (by omega : N ≠ 0))
        exact funext fun i => (hall i).trans hq0
      · rintro rfl; simp
    by_cases hq : q = 0 <;> simp [hq, hiff]
  · have hqne : q ≠ 0 := fun h => hqd (funext fun j => by simp [qdiff, h])
    simp [hqd, hqne]

private lemma summable_fin_prod_nonneg :
    ∀ {n : ℕ} {g : Fin n → ℤ → ℝ}, (∀ i x, 0 ≤ g i x) → (∀ i, Summable (g i)) →
      Summable (fun m : Fin n → ℤ => ∏ i : Fin n, g i (m i))
  | 0, _, _, _ => (hasSum_unique _).summable
  | r + 1, g, hnn, hg => by
    let e : ℤ × (Fin r → ℤ) ≃ (Fin (r + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (r + 1) => ℤ)
    refine (e.summable_iff).mp ?_
    exact ((hg 0).mul_of_nonneg (summable_fin_prod_nonneg (fun i => hnn i.succ) (fun i => hg i.succ))
      (hnn 0) (fun m => Finset.prod_nonneg fun i _ => hnn i.succ (m i))).congr
      fun p => by simp [e, Fin.prod_univ_succ]

private lemma hasSum_fin_prod_int {N : ℕ} {f : Fin N → ℤ → ℂ} {s : Fin N → ℂ}
    (hf_abs : ∀ i, Summable fun n : ℤ => ‖f i n‖) (hf : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun m : Fin N → ℤ => ∏ i : Fin N, f i (m i)) (∏ i : Fin N, s i) := by
  induction N with
  | zero => simp [hasSum_unique]
  | succ k ih =>
    have h1 := ih (fun i => hf_abs i.succ) (fun i => hf i.succ)
    have hsum_abs : Summable (fun m : Fin k → ℤ => ‖∏ i : Fin k, f i.succ (m i)‖) :=
      (summable_fin_prod_nonneg (fun _ _ => norm_nonneg _) (fun i => hf_abs i.succ)).congr
        fun m => (norm_prod _ _).symm
    have hprod := (hf 0).mul h1 (Summable.of_norm_bounded ((hf_abs 0).mul_of_nonneg hsum_abs
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) fun p => by simp)
    let e : ℤ × (Fin k → ℤ) ≃ (Fin (k + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (k + 1) => ℤ)
    rw [Fin.prod_univ_succ]
    exact (e.hasSum_iff).mp (hprod.congr_fun fun p => by simp [e, Fin.prod_univ_succ])

private lemma integral_ofReal_complex' {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal

private lemma heval_pair_uN {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (σ τ : Equiv.Perm (Fin N)) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) * torusIntegral (N - 1) (fun θ =>
        (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
          ∏ i : Fin N, Complex.exp ((((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) *
            ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I)) =
      ∏ i : Fin N, (besselIZ ((suNRho N (τ i) : ℤ) - (suNRho N (σ i) : ℤ)) β : ℂ) := by
  have hB_summ : Summable (fun m : Fin N → ℤ => ∏ i : Fin N, |besselIZ (m i) β|) :=
    summable_fin_prod_nonneg (g := fun (_ : Fin N) (n : ℤ) => |besselIZ n β|)
      (fun _ _ => abs_nonneg _) (fun _ => summable_abs_besselIZ β)
  let q (m : Fin N → ℤ) (i : Fin N) : ℤ := m i + (suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)
  let term (m : Fin N → ℤ) (φ : ℝ) (θ : Fin (N - 1) → ℝ) : ℂ :=
    (∏ i : Fin N, (besselIZ (m i) β : ℂ)) *
      ∏ i : Fin N, Complex.exp ((q m i : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I)
  have hpt (φ : ℝ) (θ : Fin (N - 1) → ℝ) :
      (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
        ∏ i : Fin N, Complex.exp ((((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) *
          ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I) = ∑' m : Fin N → ℤ, term m φ θ := by
    have hja := hasSum_fin_prod_int
      (f := fun i n => (besselIZ n β : ℂ) * Complex.exp (Complex.I * (n : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ)))
      (fun i => (summable_abs_besselIZ β).congr fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show Complex.I * (n : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) = (((n : ℝ) * (φ + suNAngle N θ i) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
      (fun i => hasSum_u1PlaqWeight_besselIZ β (φ + suNAngle N θ i))
    have hmul := hja.mul_right (∏ i : Fin N, Complex.exp ((((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) *
      ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I))
    exact (hmul.congr_fun fun m => by
      dsimp only [term]
      rw [Finset.prod_mul_distrib, mul_assoc]
      congr 1; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Complex.exp_add]; congr 1; simp only [q]; push_cast; ring).tsum_eq.symm
  have hterm_norm (m : Fin N → ℤ) (φ : ℝ) (θ : Fin (N - 1) → ℝ) :
      ‖term m φ θ‖ ≤ ∏ i : Fin N, |besselIZ (m i) β| := by
    simp only [term, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ∏ i : Fin N, ‖Complex.exp ((q m i : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      Finset.prod_eq_one fun i _ => by
        rw [show (q m i : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I =
          (((q m i : ℝ) * (φ + suNAngle N θ i) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
    rw [h1, mul_one]
  have hterm_cont (m : Fin N → ℤ) : Continuous (Function.uncurry (term m)) := by
    refine continuous_const.mul (continuous_finsetProd _ fun i _ => Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fst.add ?_))).mul continuous_const))
    unfold suNAngle; split_ifs with hi
    · exact (continuous_apply (⟨i.1, hi⟩ : Fin (N - 1))).comp continuous_snd
    · exact (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_snd).neg
  have hswap_torus (φ : ℝ) :
      torusIntegral (N - 1) (fun θ => ∑' m : Fin N → ℤ, term m φ θ) =
        ∑' m : Fin N → ℤ, torusIntegral (N - 1) (term m φ) :=
    (hasSum_torusIntegral_of_uniform (N - 1)
      (fun m => (hterm_cont m).comp (continuous_const.prodMk continuous_id))
      (fun m θ => hterm_norm m φ θ) hB_summ).tsum_eq.symm
  simp_rw [hpt, hswap_torus]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let H : (Fin N → ℤ) → ℝ → ℂ := fun m φ =>
    ((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) * torusIntegral (N - 1) (term m φ)
  have hH_cont (m : Fin N → ℤ) : Continuous (H m) :=
    continuous_const.mul (continuous_torusIntegral (N - 1) (hterm_cont m))
  have hH_int (m : Fin N → ℤ) : Integrable (H m) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (hH_cont m).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hH_norm (m : Fin N → ℤ) (φ : ℝ) : ‖H m φ‖ ≤ ∏ i : Fin N, |besselIZ (m i) β| := by
    dsimp only [H]
    have hnorm2pi : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_of_nonneg h2pi_pos.le]
    rw [norm_mul, norm_div, norm_one, norm_pow, hnorm2pi]
    have htb := norm_torusIntegral_le_const (N - 1)
      ((hterm_cont m).comp (continuous_const.prodMk continuous_id))
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) (fun θ => hterm_norm m φ θ)
    calc (1 / (2 * Real.pi) ^ (N - 1)) * ‖torusIntegral (N - 1) (term m φ)‖
        ≤ (1 / (2 * Real.pi) ^ (N - 1)) * ((2 * Real.pi) ^ (N - 1) * ∏ i : Fin N, |besselIZ (m i) β|) :=
          mul_le_mul_of_nonneg_left htb (by positivity)
      _ = ∏ i : Fin N, |besselIZ (m i) β| := by field_simp [pow_ne_zero (N - 1) h2pi_pos.ne']
  have hsum_H : Summable (fun m => ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖H m φ‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m => by
      calc ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖H m φ‖
          ≤ ∫ _φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∏ i : Fin N, |besselIZ (m i) β| :=
            setIntegral_mono_on (hH_int m).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun φ _ => hH_norm m φ
        _ = (2 * Real.pi) * ∏ i : Fin N, |besselIZ (m i) β| := by
            simp [Real.volume_real_Ioc_of_le h2pi_pos.le]) (hB_summ.mul_left _)
  have hswap_phi := (hasSum_integral_of_summable_integral_norm hH_int hsum_H).mul_left ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hlhs : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑' m, H m φ =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) * ∑' m, torusIntegral (N - 1) (term m φ) := by
    rw [intervalIntegral.integral_of_le h2pi_pos.le]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun φ => by simp [H, tsum_mul_left])
  rw [hlhs] at hswap_phi
  let m₀ : Fin N → ℤ := fun i => (suNRho N (τ i) : ℤ) - (suNRho N (σ i) : ℤ)
  have heval_m (m : Fin N → ℤ) :
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), H m φ =
        if m = m₀ then ∏ i : Fin N, (besselIZ (m₀ i) β : ℂ) else 0 := by
    rw [← intervalIntegral.integral_of_le h2pi_pos.le]
    simp only [H, term, torusIntegral_const_mul, mul_left_comm ((1 : ℂ) / _), intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_const_mul ((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)),
      mul_left_comm ((1 / (2 * Real.pi) : ℝ) : ℂ), uNTorus_fourier_integral hN (q m)]
    have hq0 : q m = 0 ↔ m = m₀ := by
      constructor
      · intro h; funext i; have hi := congrFun h i; dsimp [q] at hi; dsimp [m₀]; omega
      · rintro rfl; funext i; dsimp [q, m₀]; omega
    by_cases hm : m = m₀
    · subst hm; simp [hq0.mpr rfl]
    · simp [hm, mt hq0.mp hm]
  exact (hswap_phi.congr_fun fun m => (heval_m m).symm).unique (hasSum_ite_eq m₀ _)

/-- **Exact All-`N` (`N ≥ 1`) `U(N)` Single-Plaquette Heine–Szegő / Andreief Toeplitz Bessel
Determinant Theorem:** `∫_{U(N)} exp(β Re Tr W) dμ_{U(N)}(W) = det_{0 ≤ j, k < N} [I_{j - k}(β)]`. -/
theorem uNPlaqPartition_eq_det_besselIZ {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    uNPlaqPartition N β = (besselToeplitzMatrix N β).det := by
  by_cases hN1 : N = 1
  · subst hN1
    have hsub : ∀ U : CompactSU 1, U.1 0 0 = 1 := fun U => by simpa [Matrix.det_fin_one] using U.2.2
    have htr : ∀ (z : Circle) (U : CompactSU 1), ((u1MulSUN 1 (z, U)).1.trace).re = (z : ℂ).re := fun z U => by
      simp [u1MulSUN, Matrix.trace, hsub U]
    have hcont : Continuous (fun W : CompactU 1 => Real.exp (β * (W.1.trace).re)) :=
      Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp
        (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)))))
    rw [uNPlaqPartition, uNHaarMeasure, integral_map (continuous_u1MulSUN 1).measurable.aemeasurable
      hcont.aestronglyMeasurable,
      integral_prod (fun p : Circle × CompactSU 1 => Real.exp (β * ((u1MulSUN 1 p).1.trace).re))
        ((hcont.comp (continuous_u1MulSUN 1)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp_rw [htr, integral_const, probReal_univ, one_smul]
    have hC := Complex.ofReal_injective (by
      rw [← integral_ofReal_complex' (fun z : Circle => Real.exp (β * (z : ℂ).re))]
      have hc : Continuous (fun z : Circle => (Real.exp (β * (z : ℂ).re) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)))
      rw [integral_circleHaarMeasure hc]
      have h0 := u1PlaqWeight_fourier_coeff 0 β
      simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, u1PlaqWeight] at h0
      simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using h0 :
        ((∫ z : Circle, Real.exp (β * (z : ℂ).re) ∂circleHaarMeasure : ℝ) : ℂ) = (besselIZ 0 β : ℂ))
    simpa [besselToeplitzMatrix] using hC
  · have hN2 : 2 ≤ N := by omega
    apply Complex.ofReal_injective
    rw [uNPlaqPartition, ← integral_ofReal_complex' (fun W : CompactU N => Real.exp (β * (W.1.trace).re))]
    have hcont : Continuous (fun W : CompactU N => (Real.exp (β * (W.1.trace).re) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val))))))
    have hclass : ∀ V W : CompactU N,
        (Real.exp (β * ((V * W * V⁻¹).1.trace).re) : ℂ) = (Real.exp (β * (W.1.trace).re) : ℂ) := fun V W => by
      congr 2; congr 1; congr 1
      change (V.1 * W.1 * V⁻¹.1).trace = W.1.trace
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show V⁻¹.1 * V.1 = 1 from V.2.1, Matrix.one_mul]
    rw [compactUN_haar_weyl_integration hN2 _ hcont hclass]
    have htr_torus (φ : ℝ) (θ : Fin (N - 1) → ℝ) :
        (Real.exp (β * ((uNTorus N φ θ).1.trace).re) : ℂ) =
          ∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ) := by
      rw [uNTorus_eq_symTorus, ← Complex.ofReal_prod]; congr 1
      simp only [uNSymTorus, Matrix.trace_diagonal, Complex.re_sum, Complex.exp_ofReal_mul_I_re,
        Finset.mul_sum, Real.exp_sum, u1PlaqWeight]
    have hden_expand (φ : ℝ) (θ : Fin (N - 1) → ℝ) :
        ((suNWeylDensity N θ : ℝ) : ℂ) =
          ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
              ∏ i : Fin N, Complex.exp ((((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) *
                ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I) := by
      rw [suNWeylDensity, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def,
        suNWeylDenom, suNWeylAlt, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hstar_prod : star (∏ i : Fin N, Complex.exp (((suNRho N (τ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)) =
          ∏ i : Fin N, Complex.exp (-((suNRho N (τ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I) := by
        rw [star_prod]; refine Finset.prod_congr rfl fun i _ => ?_
        rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
      have hphi0 : ∑ i : Fin N, (((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) * (φ : ℂ) * Complex.I = 0 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
          Equiv.sum_comp σ (fun k => ((suNRho N k : ℤ) : ℂ)),
          Equiv.sum_comp τ (fun k => ((suNRho N k : ℤ) : ℂ)), sub_self, zero_mul, zero_mul]
      have hprod_eq : (∏ i : Fin N, Complex.exp (((suNRho N (σ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)) *
          (∏ i : Fin N, Complex.exp (-((suNRho N (τ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)) =
          ∏ i : Fin N, Complex.exp ((((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) *
            ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I) := by
        rw [← Finset.prod_mul_distrib]; simp_rw [← Complex.exp_add]
        rw [← Complex.exp_sum, ← Complex.exp_sum]; congr 1
        have hadd : ∑ i : Fin N, (((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) *
            ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I =
            (∑ i : Fin N, (((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) * (φ : ℂ) * Complex.I) +
              ∑ i : Fin N, (((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I := by
          simp only [Complex.ofReal_add, mul_add, add_mul, Finset.sum_add_distrib]
        rw [hadd, hphi0, zero_add]
        exact Finset.sum_congr rfl fun i _ => by push_cast; ring
      simp only [star_mul, star_intCast, hstar_prod]; rw [← hprod_eq]; ring
    have hfull_eq : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        suNWeylIntegral N (fun θ => (Real.exp (β * ((uNTorus N φ θ).1.trace).re) : ℂ)) =
        ((1 : ℂ) / (N.factorial : ℂ)) * ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            ∏ i : Fin N, (besselIZ ((suNRho N (τ i) : ℤ) - (suNRho N (σ i) : ℤ)) β : ℂ) := by
      have hstep (φ : ℝ) :
          suNWeylIntegral N (fun θ => (Real.exp (β * ((uNTorus N φ θ).1.trace).re) : ℂ)) =
            ((1 : ℂ) / (N.factorial : ℂ)) * ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
              (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
                (((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) * torusIntegral (N - 1) (fun θ =>
                  (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
                    ∏ i : Fin N, Complex.exp ((((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) *
                      ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I))) := by
        unfold suNWeylIntegral
        simp_rw [htr_torus, hden_expand φ, Finset.mul_sum]
        have hcont_t (σ τ : Equiv.Perm (Fin N)) : Continuous (fun θ : Fin (N - 1) → ℝ =>
            (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
              ((((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
                ∏ i : Fin N, Complex.exp ((((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) *
                  ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I))) := by
          have hang (i : Fin N) : Continuous (fun θ : Fin (N - 1) → ℝ => suNAngle N θ i) := by
            unfold suNAngle; split_ifs with hi
            · exact continuous_apply (⟨i.1, hi⟩ : Fin (N - 1))
            · exact (continuous_finsetSum _ fun j _ => continuous_apply j).neg
          exact (continuous_finsetProd _ fun i _ => Complex.continuous_ofReal.comp
            ((continuous_u1PlaqWeight β).comp (continuous_const.add (hang i)))).mul
            (continuous_const.mul (continuous_finsetProd _ fun i _ => Complex.continuous_exp.comp
              ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.add (hang i)))).mul continuous_const)))
        rw [torusIntegral_finsetSum (N - 1) (Finset.univ : Finset (Equiv.Perm (Fin N)))
            (f := fun σ θ => ∑ τ : Equiv.Perm (Fin N),
              (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
                ((((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
                  ∏ i : Fin N, Complex.exp ((((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) *
                    ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I)))
            fun σ _ => continuous_finsetSum _ fun τ _ => hcont_t σ τ,
          show ((1 : ℂ) / ((N.factorial : ℂ) * (2 * Real.pi : ℂ) ^ (N - 1))) =
            ((1 : ℂ) / (N.factorial : ℂ)) * ((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) by ring,
          mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [torusIntegral_finsetSum (N - 1) (Finset.univ : Finset (Equiv.Perm (Fin N)))
            (f := fun τ θ => (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
              ((((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
                ∏ i : Fin N, Complex.exp ((((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) *
                  ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I)))
            fun τ _ => hcont_t σ τ, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [show (fun θ => (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
              ((((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
                ∏ i : Fin N, Complex.exp ((((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) *
                  ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I))) =
            fun θ => (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
              ((∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
                ∏ i : Fin N, Complex.exp ((((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) *
                  ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I)) from funext fun _ => by ring,
          torusIntegral_const_mul]; ring
      simp_rw [hstep, intervalIntegral.integral_const_mul]; rw [mul_left_comm]; congr 1
      have hcont_phi (σ τ : Equiv.Perm (Fin N)) : Continuous (fun φ : ℝ =>
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            (((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) * torusIntegral (N - 1) (fun θ =>
              (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
                ∏ i : Fin N, Complex.exp ((((suNRho N (σ i) : ℤ) - (suNRho N (τ i) : ℤ)) : ℂ) *
                  ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I)))) := by
        refine continuous_const.mul (continuous_const.mul (continuous_torusIntegral (N - 1) ?_))
        have hang (i : Fin N) : Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) => p.1 + suNAngle N p.2 i) := by
          refine continuous_fst.add ?_; unfold suNAngle; split_ifs with hi
          · exact (continuous_apply (⟨i.1, hi⟩ : Fin (N - 1))).comp continuous_snd
          · exact (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_snd).neg
        exact (continuous_finsetProd _ fun i _ => Complex.continuous_ofReal.comp
          ((continuous_u1PlaqWeight β).comp (hang i))).mul
          (continuous_finsetProd _ fun i _ => Complex.continuous_exp.comp
            ((continuous_const.mul (Complex.continuous_ofReal.comp (hang i))).mul continuous_const))
      rw [intervalIntegral.integral_finsetSum fun σ _ =>
        (continuous_finsetSum _ fun τ _ => hcont_phi σ τ).intervalIntegrable _ _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [intervalIntegral.integral_finsetSum fun τ _ => (hcont_phi σ τ).intervalIntegrable _ _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [intervalIntegral.integral_const_mul, mul_left_comm, heval_pair_uN hN β σ τ]
    rw [hfull_eq]
    have hreidx (σ : Equiv.Perm (Fin N)) :
        ∑ τ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            ∏ i : Fin N, (besselIZ ((suNRho N (τ i) : ℤ) - (suNRho N (σ i) : ℤ)) β : ℂ) =
          ∑ ρ : Equiv.Perm (Fin N), ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
            ∏ j : Fin N, (besselIZ ((j : ℤ) - (ρ j : ℤ)) β : ℂ) := by
      refine (Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun ρ => ?_).symm
      simp only [Equiv.coe_mulRight, map_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.coe_mul,
        Function.comp_apply]
      have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) * (((Equiv.Perm.sign ρ : ℤ) : ℂ) *
          ((Equiv.Perm.sign σ : ℤ) : ℂ)) = ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
      rw [hsign]; congr 1
      refine (Fintype.prod_equiv σ _ _ fun i => ?_).symm
      congr 2; unfold suNRho
      have hi : i.1 < N := i.isLt; have hsi : (σ i).1 < N := (σ i).isLt
      have hpsi : (ρ (σ i)).1 < N := (ρ (σ i)).isLt; omega
    simp_rw [hreidx, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel ((Nat.cast_ne_zero (R := ℂ)).mpr (Nat.factorial_ne_zero N)),
      one_mul]
    rw [← Matrix.det_transpose, Matrix.det_apply]
    push_cast
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, besselToeplitzMatrix,
      Matrix.of_apply, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_prod]

/-- Concrete `N = 1, 2, 3` Heine–Szegő Toeplitz Bessel benchmarks. -/
theorem uNPlaqPartition_benchmarks (β : ℝ) :
    uNPlaqPartition 1 β = besselI 0 β ∧
    uNPlaqPartition 2 β = besselI 0 β ^ 2 - besselI 1 β ^ 2 ∧
    uNPlaqPartition 3 β = besselI 0 β ^ 3 - 2 * besselI 0 β * besselI 1 β ^ 2 -
      besselI 0 β * besselI 2 β ^ 2 + 2 * besselI 1 β ^ 2 * besselI 2 β := by
  refine ⟨?_, ?_, ?_⟩
  · rw [uNPlaqPartition_eq_det_besselIZ (le_refl 1)]; simp [besselToeplitzMatrix, besselIZ]
  · rw [uNPlaqPartition_eq_det_besselIZ (by omega : 1 ≤ 2), Matrix.det_fin_two]
    simp [besselToeplitzMatrix, besselIZ]; ring
  · rw [uNPlaqPartition_eq_det_besselIZ (by omega : 1 ≤ 3), Matrix.det_fin_three]
    simp [besselToeplitzMatrix, besselIZ]; ring

end
end EverythingIsALie.YangMills2D.GrossWittenWadia
