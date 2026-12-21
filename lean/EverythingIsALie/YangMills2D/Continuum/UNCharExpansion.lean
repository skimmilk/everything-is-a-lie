/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.LargeN.UNToeplitz

/-!
# Exact All-`N` `U(N)` Generalized Heine–Szegő Bessel-Determinant Plaquette Character Coefficients

Generalizes `YangMills2DUNToeplitz` from the trivial representation `λ = 0` to every weight
`λ : Fin N → ℤ` (`N ≥ 1`), proving the exact Heine–Szegő / Andreief Bessel-determinant formula
for all `U(N)` single-plaquette Wilson character coefficients:

- `uNWeylAltInt`: integer-weight `U(N)` Weyl alternator
  `∑ σ : Perm (Fin N), sign σ * ∏ j, exp(i μ_j α_{σ j})`.
- `uNPlaqCharCoeff_eq_det_besselIZ`: for every `N ≥ 1`, every `lam : Fin N → ℤ`, and every `β : ℝ`,
  `uNPlaqCharCoeff N lam β = Matrix.det (fun j k : Fin N => besselIZ (lam j - (j : ℤ) + (k : ℤ)) β)`.
- `uNPlaqCharCoeff_eq_haar_integral`: for every `N ≥ 2` and every dominant `U(N)` weight
  `Antitone lam`, identifies `uNPlaqCharCoeff N lam β` with the exact `CompactU N` Haar integral
  `∫ W, exp(β Re Tr W) * uNSchurClassFn N hN k lamNat W ∂(uNHaarMeasure N)` (and its conjugate).
- `uNPlaqCharCoeff_zero`, `uNPlaqCharCoeff_fund`, and `uNPlaqCharCoeff_benchmarks`: exact recovery
  of `besselToeplitzMatrix` at `lam = 0`, exact fundamental character determinant at `(1, 0, …, 0)`,
  and concrete `N = 1, 2, 3` benchmarks.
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

/-! ### 1. Integer-Weight `U(N)` Weyl Alternator and Generalized Bessel Determinant -/

/-- Integer-weight `U(N)` Weyl alternator `∑ σ, sign(σ) ∏ j, exp(i μ_j α_{σ j})`. -/
def uNWeylAltInt (N : ℕ) (μ : Fin N → ℤ) (α : Fin N → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∏ j : Fin N, Complex.exp (Complex.I * (μ j : ℂ) * (α (σ j) : ℂ))

/-- Shifted integer weight `λ + ρ` on `U(N)` with `ρ_j = N - 1 - j`. -/
def uNShiftedWeight (N : ℕ) (lam : Fin N → ℤ) : Fin N → ℤ :=
  fun j => lam j + (suNRho N j : ℤ)

/-- Generalized `N × N` modified-Bessel matrix `M_λ(j, k) = I_{λ_j - j + k}(β)`. -/
def uNBesselCharMatrix (N : ℕ) (lam : Fin N → ℤ) (β : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k => besselIZ (lam j - (j : ℤ) + (k : ℤ)) β

/-- Complex torus-integral form of the `U(N)` single-plaquette character coefficient for weight `lam`. -/
def uNPlaqCharCoeffComplex (N : ℕ) (lam : Fin N → ℤ) (β : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
    ((1 : ℂ) / ((N.factorial : ℂ) * (2 * Real.pi : ℂ) ^ (N - 1))) *
      torusIntegral (N - 1) (fun θ =>
        (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
          (uNWeylAltInt N (uNShiftedWeight N lam) (fun i => φ + suNAngle N θ i) *
            star (uNWeylAltInt N (fun j => (suNRho N j : ℤ)) (fun i => φ + suNAngle N θ i))))

/-- Exact real `U(N)` single-plaquette Wilson character coefficient for weight `lam : Fin N → ℤ`. -/
def uNPlaqCharCoeff (N : ℕ) (lam : Fin N → ℤ) (β : ℝ) : ℝ :=
  (uNPlaqCharCoeffComplex N lam β).re

private lemma uNWeylAltInt_eq_perm_left (N : ℕ) (μ : Fin N → ℤ) (α : Fin N → ℝ) :
    uNWeylAltInt N μ α =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin N, Complex.exp ((μ (σ i) : ℂ) * (α i : ℂ) * Complex.I) := by
  unfold uNWeylAltInt
  refine (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin N))) _ _ fun σ => ?_).symm
  simp only [Equiv.inv_apply, map_inv, Int.units_inv_eq_self]
  congr 1
  refine (Fintype.prod_equiv σ⁻¹ _ _ fun i => ?_).symm
  rw [show σ (σ⁻¹ i) = i from Equiv.apply_symm_apply σ i]
  congr 1; ring

private lemma norm_torusIntegral_le_const' :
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
            norm_torusIntegral_le_const' k (hf.comp (hcons.comp (continuous_const.prodMk continuous_id))) hC fun v => hle _
      _ = (2 * Real.pi) ^ (k + 1) * C := by rw [sub_zero, abs_of_nonneg h2pi, pow_succ']; ring

private lemma hasSum_torusIntegral_of_uniform' {ι : Type*} [Countable ι] :
    ∀ (k : ℕ) {F : ι → (Fin k → ℝ) → ℂ} {B : ι → ℝ},
      (∀ a, Continuous (F a)) → (∀ a θ, ‖F a θ‖ ≤ B a) → Summable B →
      HasSum (fun a => torusIntegral k (F a)) (torusIntegral k (fun θ => ∑' a, F a θ))
  | 0, F, B, _, hle, hB => by simpa [torusIntegral] using (Summable.of_norm_bounded hB fun a => hle a Fin.elim0).hasSum
  | k + 1, F, B, hcont, hle, hB => by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hcons : Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) :=
      continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
    let G : ι → ℝ → ℂ := fun a t => torusIntegral k (fun v => F a (Fin.cons t v))
    have hG_cont (a : ι) : Continuous (G a) := continuous_torusIntegral k ((hcont a).comp hcons)
    have hG_int (a : ι) : Integrable (G a) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      (hG_cont a).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hsum_int : Summable (fun a => ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖G a t‖) :=
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun a =>
        (setIntegral_mono_on (hG_int a).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t _ =>
          norm_torusIntegral_le_const' k ((hcont a).comp (hcons.comp (continuous_const.prodMk continuous_id)))
            (le_trans (norm_nonneg _) (hle a 0)) fun v => hle a (Fin.cons t v)).trans_eq
          (by simp [Real.volume_real_Ioc_of_le h2pi, pow_succ']; ring)) (hB.mul_left ((2 * Real.pi) ^ (k + 1)))
    have hswap := hasSum_integral_of_summable_integral_norm hG_int hsum_int
    rw [show ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑' a, G a t = torusIntegral (k + 1) (fun θ => ∑' a, F a θ) by
      rw [torusIntegral, intervalIntegral.integral_of_le h2pi]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
        (hasSum_torusIntegral_of_uniform' k (fun a => (hcont a).comp (hcons.comp (continuous_const.prodMk continuous_id)))
          (fun a v => hle a (Fin.cons t v)) hB).tsum_eq)] at hswap
    exact hswap.congr_fun fun a => by dsimp only [G]; rw [torusIntegral, intervalIntegral.integral_of_le h2pi]

private lemma uNTorus_fourier_integral' {N : ℕ} (hN : 1 ≤ N) (q : Fin N → ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) *
          torusIntegral (N - 1) (fun θ => ∏ i : Fin N, Complex.exp ((q i : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I)) =
      if q = 0 then 1 else 0 := by
  let qdiff : Fin (N - 1) → ℤ := fun j => q ⟨j.1, by omega⟩ - q ⟨N - 1, by omega⟩
  have hinner (φ : ℝ) :
      torusIntegral (N - 1) (fun θ => ∏ i : Fin N, Complex.exp ((q i : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (Complex.I * ((∑ i : Fin N, q i : ℤ) : ℂ) * (φ : ℂ)) * (if qdiff = 0 then (2 * Real.pi : ℂ) ^ (N - 1) else 0) := by
    have hfac (θ : Fin (N - 1) → ℝ) :
        ∏ i : Fin N, Complex.exp ((q i : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I) =
          Complex.exp (Complex.I * ((∑ i : Fin N, q i : ℤ) : ℂ) * (φ : ℂ)) *
            ∏ j : Fin (N - 1), Complex.exp ((qdiff j : ℂ) * (θ j : ℂ) * Complex.I) := by
      rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]; congr 1
      rw [show ∑ i : Fin N, (q i : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I =
          Complex.I * ((∑ i : Fin N, q i : ℤ) : ℂ) * (φ : ℂ) + ∑ i : Fin N, (q i : ℂ) * (suNAngle N θ i : ℂ) * Complex.I by
        simp only [Complex.ofReal_add, mul_add, add_mul, Finset.sum_add_distrib, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring]
      congr 1; cases N with
      | zero => omega
      | succ k =>
        rw [Fin.sum_univ_castSucc]
        simp_rw [show ∀ j : Fin k, suNAngle (k + 1) θ j.castSucc = θ j from fun j => by simp [suNAngle, j.isLt],
          show suNAngle (k + 1) θ (Fin.last k) = -∑ j : Fin k, θ j by simp [suNAngle, Fin.last],
          Complex.ofReal_neg, Complex.ofReal_sum, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          have hj : j.castSucc = (⟨j.1, by omega⟩ : Fin (k + 1)) := rfl
          simp only [qdiff, Nat.add_sub_cancel, Int.cast_sub, Fin.last, hj]; ring
    simp_rw [hfac, torusIntegral_const_mul, torusIntegral_fourier]
  simp_rw [hinner]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  by_cases hqd : qdiff = 0
  · simp only [hqd, ↓reduceIte]
    simp_rw [show ∀ φ : ℝ, ((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) *
        (Complex.exp (Complex.I * ((∑ i : Fin N, q i : ℤ) : ℂ) * (φ : ℂ)) * (2 * Real.pi : ℂ) ^ (N - 1)) =
        Complex.exp (Complex.I * ((∑ i : Fin N, q i : ℤ) : ℂ) * (φ : ℂ)) from fun φ => by field_simp [pow_ne_zero (N - 1) hpi]]
    have h0 := u1_character_orthogonality (∑ i : Fin N, q i) 0; simp only [sub_zero] at h0; rw [h0]
    have hiff : (∑ i : Fin N, q i = 0) ↔ q = 0 := by
      have hall : ∀ i : Fin N, q i = q ⟨N - 1, by omega⟩ := fun i => by
        by_cases hi : i.1 < N - 1; · exact sub_eq_zero.mp (congrFun hqd ⟨i.1, hi⟩)
        · congr 1; exact Fin.ext (by dsimp; omega)
      rw [show ∑ i : Fin N, q i = (N : ℤ) * q ⟨N - 1, by omega⟩ by simp_rw [hall]; simp [Finset.sum_const]]
      exact ⟨fun hs => funext fun i => (hall i).trans ((mul_eq_zero.mp hs).resolve_left (by exact_mod_cast (by omega : N ≠ 0))), by rintro rfl; simp⟩
    by_cases hq : q = 0 <;> simp [hq, hiff]
  · simp [hqd, show q ≠ 0 from fun h => hqd (funext fun j => by simp [qdiff, h])]

private lemma summable_fin_prod_nonneg' :
    ∀ {n : ℕ} {g : Fin n → ℤ → ℝ}, (∀ i x, 0 ≤ g i x) → (∀ i, Summable (g i)) →
      Summable (fun m : Fin n → ℤ => ∏ i : Fin n, g i (m i))
  | 0, _, _, _ => (hasSum_unique _).summable
  | r + 1, g, hnn, hg =>
    ((Fin.consEquiv (fun _ : Fin (r + 1) => ℤ)).summable_iff).mp <|
      ((hg 0).mul_of_nonneg (summable_fin_prod_nonneg' (fun i => hnn i.succ) (fun i => hg i.succ))
        (hnn 0) (fun m => Finset.prod_nonneg fun i _ => hnn i.succ (m i))).congr fun p => by simp [Fin.prod_univ_succ]

private lemma hasSum_fin_prod_int' {N : ℕ} {f : Fin N → ℤ → ℂ} {s : Fin N → ℂ}
    (hf_abs : ∀ i, Summable fun n : ℤ => ‖f i n‖) (hf : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun m : Fin N → ℤ => ∏ i : Fin N, f i (m i)) (∏ i : Fin N, s i) := by
  induction N with
  | zero => simp [hasSum_unique]
  | succ k ih =>
    have hsum_abs : Summable (fun m : Fin k → ℤ => ‖∏ i : Fin k, f i.succ (m i)‖) :=
      (summable_fin_prod_nonneg' (fun _ _ => norm_nonneg _) (fun i => hf_abs i.succ)).congr fun m => (norm_prod _ _).symm
    have hprod := (hf 0).mul (ih (fun i => hf_abs i.succ) (fun i => hf i.succ))
      (Summable.of_norm_bounded ((hf_abs 0).mul_of_nonneg hsum_abs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) fun p => by simp)
    rw [Fin.prod_univ_succ]
    exact ((Fin.consEquiv (fun _ : Fin (k + 1) => ℤ)).hasSum_iff).mp (hprod.congr_fun fun p => by simp [Fin.prod_univ_succ])

private lemma heval_pair_uN_gen {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (d : Fin N → ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) * torusIntegral (N - 1) (fun θ =>
        (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
          ∏ i : Fin N, Complex.exp ((d i : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I)) =
      ∏ i : Fin N, (besselIZ (d i) β : ℂ) := by
  have hB_summ : Summable (fun m : Fin N → ℤ => ∏ i : Fin N, |besselIZ (m i) β|) :=
    summable_fin_prod_nonneg' (g := fun (_ : Fin N) (n : ℤ) => |besselIZ n β|) (fun _ _ => abs_nonneg _) (fun _ => summable_abs_besselIZ β)
  let q (m : Fin N → ℤ) (i : Fin N) : ℤ := m i + d i
  let term (m : Fin N → ℤ) (φ : ℝ) (θ : Fin (N - 1) → ℝ) : ℂ :=
    (∏ i : Fin N, (besselIZ (m i) β : ℂ)) * ∏ i : Fin N, Complex.exp ((q m i : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I)
  have hpt (φ : ℝ) (θ : Fin (N - 1) → ℝ) :
      (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
        ∏ i : Fin N, Complex.exp ((d i : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I) = ∑' m : Fin N → ℤ, term m φ θ := by
    have hja := hasSum_fin_prod_int'
      (f := fun i n => (besselIZ n β : ℂ) * Complex.exp (Complex.I * (n : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ)))
      (fun i => (summable_abs_besselIZ β).congr fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show Complex.I * (n : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) = (((n : ℝ) * (φ + suNAngle N θ i) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]) (fun i => hasSum_u1PlaqWeight_besselIZ β (φ + suNAngle N θ i))
    exact ((hja.mul_right (∏ i : Fin N, Complex.exp ((d i : ℂ) * ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I))).congr_fun fun m => by
      dsimp only [term]; rw [Finset.prod_mul_distrib, mul_assoc]; congr 1; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [← Complex.exp_add]; congr 1; simp only [q]; push_cast; ring).tsum_eq.symm
  have hterm_norm (m : Fin N → ℤ) (φ : ℝ) (θ : Fin (N - 1) → ℝ) : ‖term m φ θ‖ ≤ ∏ i : Fin N, |besselIZ (m i) β| := by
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
  simp_rw [hpt, show ∀ φ : ℝ, torusIntegral (N - 1) (fun θ => ∑' m : Fin N → ℤ, term m φ θ) =
      ∑' m : Fin N → ℤ, torusIntegral (N - 1) (term m φ) from fun φ =>
    (hasSum_torusIntegral_of_uniform' (N - 1) (fun m => (hterm_cont m).comp (continuous_const.prodMk continuous_id))
      (fun m θ => hterm_norm m φ θ) hB_summ).tsum_eq.symm]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let H : (Fin N → ℤ) → ℝ → ℂ := fun m φ => ((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) * torusIntegral (N - 1) (term m φ)
  have hH_cont (m : Fin N → ℤ) : Continuous (H m) := continuous_const.mul (continuous_torusIntegral (N - 1) (hterm_cont m))
  have hH_int (m : Fin N → ℤ) : Integrable (H m) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (hH_cont m).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hH_norm (m : Fin N → ℤ) (φ : ℝ) : ‖H m φ‖ ≤ ∏ i : Fin N, |besselIZ (m i) β| := by
    dsimp only [H]
    rw [norm_mul, norm_div, norm_one, norm_pow,
      show ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi by rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_of_nonneg h2pi_pos.le]]
    have htb := norm_torusIntegral_le_const' (N - 1) ((hterm_cont m).comp (continuous_const.prodMk continuous_id))
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) (fun θ => hterm_norm m φ θ)
    exact (mul_le_mul_of_nonneg_left htb (by positivity)).trans_eq (by field_simp [pow_ne_zero (N - 1) h2pi_pos.ne'])
  have hsum_H : Summable (fun m => ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖H m φ‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m =>
      (setIntegral_mono_on (hH_int m).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun φ _ => hH_norm m φ).trans_eq
        (by simp [Real.volume_real_Ioc_of_le h2pi_pos.le])) (hB_summ.mul_left (2 * Real.pi))
  have hswap_phi := (hasSum_integral_of_summable_integral_norm hH_int hsum_H).mul_left ((1 / (2 * Real.pi) : ℝ) : ℂ)
  rw [show ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑' m, H m φ =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) * ∑' m, torusIntegral (N - 1) (term m φ) by
    rw [intervalIntegral.integral_of_le h2pi_pos.le]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun φ => by simp [H, tsum_mul_left])] at hswap_phi
  let m₀ : Fin N → ℤ := fun i => -d i
  have heval_m (m : Fin N → ℤ) : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), H m φ =
      if m = m₀ then ∏ i : Fin N, (besselIZ (d i) β : ℂ) else 0 := by
    rw [← intervalIntegral.integral_of_le h2pi_pos.le]
    simp only [H, term, torusIntegral_const_mul, mul_left_comm ((1 : ℂ) / _), intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_const_mul ((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)),
      mul_left_comm ((1 / (2 * Real.pi) : ℝ) : ℂ), uNTorus_fourier_integral' hN (q m)]
    have hq0 : q m = 0 ↔ m = m₀ :=
      ⟨fun h => funext fun i => by have hi := congrFun h i; dsimp [q] at hi; dsimp [m₀]; omega,
       by rintro rfl; funext i; dsimp [q, m₀]; omega⟩
    by_cases hm : m = m₀
    · subst hm; simp only [hq0.mpr rfl, ↓reduceIte, mul_one]
      exact Finset.prod_congr rfl fun i _ => by simp [m₀, besselIZ_neg]
    · simp [hm, mt hq0.mp hm]
  exact (hswap_phi.congr_fun fun m => (heval_m m).symm).unique (hasSum_ite_eq m₀ _)

/-- Complex exact determinant identity for `uNPlaqCharCoeffComplex N lam β`. -/
theorem uNPlaqCharCoeffComplex_eq_det_besselIZ {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℤ) (β : ℝ) :
    uNPlaqCharCoeffComplex N lam β = ((uNBesselCharMatrix N lam β).det : ℂ) := by
  have hprod_alt (α : Fin N → ℝ) :
      uNWeylAltInt N (uNShiftedWeight N lam) α * star (uNWeylAltInt N (fun j => (suNRho N j : ℤ)) α) =
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            ∏ i : Fin N, Complex.exp (((uNShiftedWeight N lam (σ i) - (suNRho N (τ i) : ℤ) : ℤ) : ℂ) *
              (α i : ℂ) * Complex.I) := by
    rw [uNWeylAltInt_eq_perm_left, uNWeylAltInt_eq_perm_left, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hstar_prod :
        star (∏ i : Fin N, Complex.exp (((suNRho N (τ i) : ℤ) : ℂ) * (α i : ℂ) * Complex.I)) =
          ∏ i : Fin N, Complex.exp (-((suNRho N (τ i) : ℤ) : ℂ) * (α i : ℂ) * Complex.I) := by
      rw [star_prod]; refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
    simp only [star_mul, star_intCast, hstar_prod]
    have hm :
        (∏ i : Fin N, Complex.exp ((uNShiftedWeight N lam (σ i) : ℂ) * (α i : ℂ) * Complex.I)) *
          (∏ i : Fin N, Complex.exp (-((suNRho N (τ i) : ℤ) : ℂ) * (α i : ℂ) * Complex.I)) =
          ∏ i : Fin N, Complex.exp (((uNShiftedWeight N lam (σ i) - (suNRho N (τ i) : ℤ) : ℤ) : ℂ) *
            (α i : ℂ) * Complex.I) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hm]; ring
  have hstep (φ : ℝ) :
      ((1 : ℂ) / ((N.factorial : ℂ) * (2 * Real.pi : ℂ) ^ (N - 1))) *
        torusIntegral (N - 1) (fun θ =>
          (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
            (uNWeylAltInt N (uNShiftedWeight N lam) (fun i => φ + suNAngle N θ i) *
              star (uNWeylAltInt N (fun j => (suNRho N j : ℤ)) (fun i => φ + suNAngle N θ i)))) =
      ((1 : ℂ) / (N.factorial : ℂ)) * ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          (((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) * torusIntegral (N - 1) (fun θ =>
            (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
              ∏ i : Fin N, Complex.exp (((uNShiftedWeight N lam (σ i) - (suNRho N (τ i) : ℤ) : ℤ) : ℂ) *
                ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I))) := by
    simp_rw [hprod_alt, Finset.mul_sum]
    have hcont_t (σ τ : Equiv.Perm (Fin N)) : Continuous (fun θ : Fin (N - 1) → ℝ =>
        (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
          ((((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            ∏ i : Fin N, Complex.exp (((uNShiftedWeight N lam (σ i) - (suNRho N (τ i) : ℤ) : ℤ) : ℂ) *
              ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I))) := by
      have hang (i : Fin N) : Continuous (fun θ : Fin (N - 1) → ℝ => suNAngle N θ i) := by
        unfold suNAngle; split_ifs with hi
        · exact continuous_apply (⟨i.1, hi⟩ : Fin (N - 1))
        · exact (continuous_finsetSum _ fun j _ => continuous_apply j).neg
      exact (continuous_finsetProd _ fun i _ => Complex.continuous_ofReal.comp ((continuous_u1PlaqWeight β).comp (continuous_const.add (hang i)))).mul
        (continuous_const.mul (continuous_finsetProd _ fun i _ => Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.add (hang i)))).mul continuous_const)))
    rw [torusIntegral_finsetSum (N - 1) (Finset.univ : Finset (Equiv.Perm (Fin N))) (fun σ _ => continuous_finsetSum _ fun τ _ => hcont_t σ τ),
      show ((1 : ℂ) / ((N.factorial : ℂ) * (2 * Real.pi : ℂ) ^ (N - 1))) = ((1 : ℂ) / (N.factorial : ℂ)) * ((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) by ring,
      mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [torusIntegral_finsetSum (N - 1) (Finset.univ : Finset (Equiv.Perm (Fin N))) (fun τ _ => hcont_t σ τ), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [show (fun θ => (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
          ((((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            ∏ i : Fin N, Complex.exp (((uNShiftedWeight N lam (σ i) - (suNRho N (τ i) : ℤ) : ℤ) : ℂ) *
              ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I))) =
        fun θ => (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ((∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
            ∏ i : Fin N, Complex.exp (((uNShiftedWeight N lam (σ i) - (suNRho N (τ i) : ℤ) : ℤ) : ℂ) *
              ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I)) from funext fun _ => by ring, torusIntegral_const_mul]; ring
  unfold uNPlaqCharCoeffComplex; simp_rw [hstep, intervalIntegral.integral_const_mul]; rw [mul_left_comm]
  have hcont_phi (σ τ : Equiv.Perm (Fin N)) : Continuous (fun φ : ℝ =>
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
        (((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) * torusIntegral (N - 1) (fun θ =>
          (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
            ∏ i : Fin N, Complex.exp (((uNShiftedWeight N lam (σ i) - (suNRho N (τ i) : ℤ) : ℤ) : ℂ) *
              ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I)))) := by
    refine continuous_const.mul (continuous_const.mul (continuous_torusIntegral (N - 1) ?_))
    have hang (i : Fin N) : Continuous (fun p : ℝ × (Fin (N - 1) → ℝ) => p.1 + suNAngle N p.2 i) := by
      refine continuous_fst.add ?_; unfold suNAngle; split_ifs with hi
      · exact (continuous_apply (⟨i.1, hi⟩ : Fin (N - 1))).comp continuous_snd
      · exact (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_snd).neg
    exact (continuous_finsetProd _ fun i _ => Complex.continuous_ofReal.comp ((continuous_u1PlaqWeight β).comp (hang i))).mul
      (continuous_finsetProd _ fun i _ => Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp (hang i))).mul continuous_const))
  rw [intervalIntegral.integral_finsetSum fun σ _ => (continuous_finsetSum _ fun τ _ => hcont_phi σ τ).intervalIntegrable _ _, Finset.mul_sum]
  have hsum_eval :
      ∑ σ : Equiv.Perm (Fin N), ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ τ : Equiv.Perm (Fin N),
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
              (((1 : ℂ) / (2 * Real.pi : ℂ) ^ (N - 1)) * torusIntegral (N - 1) (fun θ =>
                (∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ)) *
                  ∏ i : Fin N, Complex.exp (((uNShiftedWeight N lam (σ i) - (suNRho N (τ i) : ℤ) : ℤ) : ℂ) *
                    ((φ + suNAngle N θ i : ℝ) : ℂ) * Complex.I))) =
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            ∏ i : Fin N, (besselIZ (uNShiftedWeight N lam (σ i) - (suNRho N (τ i) : ℤ)) β : ℂ) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [intervalIntegral.integral_finsetSum fun τ _ => (hcont_phi σ τ).intervalIntegrable _ _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by rw [intervalIntegral.integral_const_mul, mul_left_comm, heval_pair_uN_gen hN β]
  rw [hsum_eval]
  have hreidx (σ : Equiv.Perm (Fin N)) :
      ∑ τ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ∏ i : Fin N, (besselIZ (uNShiftedWeight N lam (σ i) - (suNRho N (τ i) : ℤ)) β : ℂ) =
        ∑ ρ : Equiv.Perm (Fin N), ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ j : Fin N, (besselIZ (lam j - (j : ℤ) + (ρ j : ℤ)) β : ℂ) := by
    refine (Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun ρ => ?_).symm
    simp only [Equiv.coe_mulRight, map_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) * (((Equiv.Perm.sign ρ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) =
        ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
    rw [hsign]; congr 1
    refine (Fintype.prod_equiv σ _ _ fun i => ?_).symm
    congr 2; unfold uNShiftedWeight suNRho; have := (σ i).isLt; have := (ρ (σ i)).isLt; omega
  simp_rw [hreidx, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel ((Nat.cast_ne_zero (R := ℂ)).mpr (Nat.factorial_ne_zero N)), one_mul]
  rw [← Matrix.det_transpose, Matrix.det_apply]; push_cast
  exact Finset.sum_congr rfl fun ρ _ => by
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, uNBesselCharMatrix, Matrix.of_apply,
      Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_prod]

/-- **Exact All-`N` (`N ≥ 1`) `U(N)` Generalized Heine–Szegő Bessel-Determinant Plaquette Character
Coefficient Theorem:** for every `N ≥ 1`, every weight `lam : Fin N → ℤ`, and every `β : ℝ`,
`uNPlaqCharCoeff N lam β = Matrix.det (fun j k : Fin N => besselIZ (lam j - (j : ℤ) + (k : ℤ)) β)`. -/
theorem uNPlaqCharCoeff_eq_det_besselIZ {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℤ) (β : ℝ) :
    uNPlaqCharCoeff N lam β =
      Matrix.det (fun j k : Fin N => besselIZ (lam j - (j : ℤ) + (k : ℤ)) β) := by
  unfold uNPlaqCharCoeff
  rw [uNPlaqCharCoeffComplex_eq_det_besselIZ hN lam β, Complex.ofReal_re]
  rfl

/-! ### 2. Exact Identification with `CompactU N` Haar Integrals and Concrete Benchmarks -/

private lemma sum_suNAngle_zero {N : ℕ} (hN : 1 ≤ N) (θ : Fin (N - 1) → ℝ) :
    ∑ i : Fin N, suNAngle N θ i = 0 := by
  cases N with
  | zero => omega
  | succ k =>
    rw [Fin.sum_univ_castSucc]
    have hlast : suNAngle (k + 1) θ (Fin.last k) = -∑ j : Fin k, θ j := by simp [suNAngle, Fin.last]
    have hcast (j : Fin k) : suNAngle (k + 1) θ j.castSucc = θ j := by simp [suNAngle, j.isLt]
    simp_rw [hcast, hlast]; ring

private lemma uNWeylAltInt_shift_phi (N : ℕ) (μ : Fin N → ℤ) (φ : ℝ) (θ : Fin (N - 1) → ℝ) :
    uNWeylAltInt N μ (fun i => φ + suNAngle N θ i) =
      Complex.exp (Complex.I * ((∑ j : Fin N, μ j : ℤ) : ℂ) * (φ : ℂ)) *
        uNWeylAltInt N μ (suNAngle N θ) := by
  unfold uNWeylAltInt; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod :
      ∏ j : Fin N, Complex.exp (Complex.I * (μ j : ℂ) * ((φ + suNAngle N θ (σ j) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((∑ j : Fin N, μ j : ℤ) : ℂ) * (φ : ℂ)) *
          ∏ j : Fin N, Complex.exp (Complex.I * (μ j : ℂ) * (suNAngle N θ (σ j) : ℂ)) := by
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]; congr 1
    simp only [Complex.ofReal_add, mul_add, Finset.sum_add_distrib, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
  rw [hprod]; ring

private lemma uNWeylAltInt_shift_const {N : ℕ} (hN : 1 ≤ N) (c : ℤ) (μ : Fin N → ℤ)
    (θ : Fin (N - 1) → ℝ) :
    uNWeylAltInt N (fun j => c + μ j) (suNAngle N θ) = uNWeylAltInt N μ (suNAngle N θ) := by
  unfold uNWeylAltInt
  refine Finset.sum_congr rfl fun σ _ => ?_; congr 1
  rw [← Complex.exp_sum, ← Complex.exp_sum]; congr 1
  simp only [Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib]
  have hc0 : ∑ j : Fin N, Complex.I * (c : ℂ) * (suNAngle N θ (σ j) : ℂ) = 0 := by
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, Equiv.sum_comp σ (suNAngle N θ),
      sum_suNAngle_zero hN θ, Complex.ofReal_zero, mul_zero]
  rw [hc0, zero_add]

/-- **Exact `CompactU N` Haar-Integral Identification (`N ≥ 2`):** for every dominant `U(N)` weight
`lam : Fin N → ℤ` (`Antitone lam`), writing `k = lam (N - 1)` and `lamNat i = (lam i - k).toNat`,
the Haar integral of `exp(β Re Tr W) * χ_{(k, lamNat)}(W)` (and its conjugate) equals the exact
generalized Bessel determinant `uNPlaqCharCoeff N lam β`. -/
theorem uNPlaqCharCoeff_eq_haar_integral {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℤ)
    (hanti : Antitone lam) (β : ℝ) :
    let k : ℤ := lam ⟨N - 1, by omega⟩
    let lamNat : Fin N → ℕ := fun i => (lam i - k).toNat
    (∫ W : CompactU N, (Real.exp (β * (W.1.trace).re) : ℂ) * uNSchurClassFn N hN k lamNat W ∂(uNHaarMeasure N) =
      (uNPlaqCharCoeff N lam β : ℂ)) ∧
    (∫ W : CompactU N, (Real.exp (β * (W.1.trace).re) : ℂ) * star (uNSchurClassFn N hN k lamNat W) ∂(uNHaarMeasure N) =
      (uNPlaqCharCoeff N lam β : ℂ)) := by
  intro k lamNat
  have hlam_eq (i : Fin N) : lam i = k + (lamNat i : ℤ) := by
    have hge : k ≤ lam i := hanti (Fin.mk_le_mk.mpr (by have := i.isLt; omega))
    dsimp only [lamNat]; omega
  have hsum_lam : (N : ℤ) * k + ((∑ i : Fin N, lamNat i : ℕ) : ℤ) = ∑ i : Fin N, lam i := by
    push_cast
    calc (N : ℤ) * k + ∑ i : Fin N, (lamNat i : ℤ)
        = (∑ _i : Fin N, k) + ∑ i : Fin N, (lamNat i : ℤ) := by simp [Finset.sum_const]
      _ = ∑ i : Fin N, (k + (lamNat i : ℤ)) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin N, lam i := Finset.sum_congr rfl fun i _ => (hlam_eq i).symm
  have h1 :
      ∫ W : CompactU N, (Real.exp (β * (W.1.trace).re) : ℂ) * uNSchurClassFn N hN k lamNat W ∂(uNHaarMeasure N) =
        uNPlaqCharCoeffComplex N lam β := by
    have hcont1 : Continuous (fun W : CompactU N => (Real.exp (β * (W.1.trace).re) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val))))))
    have hcont : Continuous (fun W : CompactU N =>
        (Real.exp (β * (W.1.trace).re) : ℂ) * uNSchurClassFn N hN k lamNat W) :=
      hcont1.mul (continuous_uNSchurClassFn hN k lamNat)
    have hclass : ∀ V W : CompactU N,
        (Real.exp (β * ((V * W * V⁻¹).1.trace).re) : ℂ) * uNSchurClassFn N hN k lamNat (V * W * V⁻¹) =
          (Real.exp (β * (W.1.trace).re) : ℂ) * uNSchurClassFn N hN k lamNat W := fun V W => by
      have htr : (V * W * V⁻¹).1.trace = W.1.trace := by
        change (V.1 * W.1 * V⁻¹.1).trace = W.1.trace
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show V⁻¹.1 * V.1 = 1 from V.2.1, Matrix.one_mul]
      rw [htr, uNSchurClassFn_conj]
    rw [compactUN_haar_weyl_integration hN _ hcont hclass]
    unfold uNPlaqCharCoeffComplex suNWeylIntegral
    congr 1
    refine intervalIntegral.integral_congr fun φ _ => ?_; congr 1
    refine congrArg (torusIntegral (N - 1)) (funext fun θ => ?_)
    have htr_torus : (Real.exp (β * ((uNTorus N φ θ).1.trace).re) : ℂ) =
        ∏ i : Fin N, (u1PlaqWeight β (φ + suNAngle N θ i) : ℂ) := by
      rw [uNTorus_eq_symTorus, ← Complex.ofReal_prod]; congr 1
      simp only [uNSymTorus, Matrix.trace_diagonal, Complex.re_sum, Complex.exp_ofReal_mul_I_re,
        Finset.mul_sum, Real.exp_sum, u1PlaqWeight]
    have hnum_eq :
        uNWeylAltInt N (uNShiftedWeight N lam) (fun i => φ + suNAngle N θ i) *
          star (uNWeylAltInt N (fun j => (suNRho N j : ℤ)) (fun i => φ + suNAngle N θ i)) =
        uNSchurClassFn N hN k lamNat (uNTorus N φ θ) * ((suNWeylDensity N θ : ℝ) : ℂ) := by
      rw [uNWeylAltInt_shift_phi, uNWeylAltInt_shift_phi, star_mul]
      have hstar_exp :
          star (Complex.exp (Complex.I * ((∑ j : Fin N, (suNRho N j : ℤ) : ℤ) : ℂ) * (φ : ℂ))) =
            Complex.exp (-(Complex.I * ((∑ j : Fin N, (suNRho N j : ℤ) : ℤ) : ℂ) * (φ : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
      rw [hstar_exp]
      have hphi_mul :
          Complex.exp (Complex.I * ((∑ j : Fin N, uNShiftedWeight N lam j : ℤ) : ℂ) * (φ : ℂ)) *
            Complex.exp (-(Complex.I * ((∑ j : Fin N, (suNRho N j : ℤ) : ℤ) : ℂ) * (φ : ℂ))) =
          ((Circle.exp φ : ℂ) ^ ((N : ℤ) * k + ((∑ i : Fin N, lamNat i : ℕ) : ℤ))) := by
        rw [← Complex.exp_add, Circle.coe_exp, ← Complex.exp_int_mul, hsum_lam]; congr 1
        have hs : (∑ j : Fin N, uNShiftedWeight N lam j : ℤ) - ∑ j : Fin N, (suNRho N j : ℤ) =
            ∑ j : Fin N, lam j := by
          simp [uNShiftedWeight, Finset.sum_add_distrib]
        have hsc : ((∑ j : Fin N, uNShiftedWeight N lam j : ℤ) : ℂ) -
            ((∑ j : Fin N, (suNRho N j : ℤ) : ℤ) : ℂ) = ((∑ j : Fin N, lam j : ℤ) : ℂ) := by
          exact_mod_cast hs
        linear_combination (Complex.I * (φ : ℂ)) * hsc
      have hrho_eq : uNWeylAltInt N (fun j => (suNRho N j : ℤ)) (suNAngle N θ) = suNWeylDenom N θ := by
        rw [uNWeylAltInt_eq_perm_left]; rfl
      have hlam_alt : uNWeylAltInt N (uNShiftedWeight N lam) (suNAngle N θ) =
          suNWeylDenom N θ * suNSchurClassFn N hN lamNat (suNTorus N θ) := by
        have hsh : uNShiftedWeight N lam = fun j => k + ((lamNat j + suNRho N j : ℕ) : ℤ) :=
          funext fun j => by simp only [uNShiftedWeight, hlam_eq j]; push_cast; ring
        rw [hsh, uNWeylAltInt_shift_const (by omega) k _ θ, uNWeylAltInt_eq_perm_left]
        exact (suNWeylDenom_mul_suNSchurClassFn hN lamNat θ).symm
      rw [hrho_eq, hlam_alt, uNTorus, uNSchurClassFn_u1MulSUN, suNWeylDensity, Complex.ofReal_pow,
        ← Complex.mul_conj', ← Complex.star_def]
      calc Complex.exp (Complex.I * ((∑ j : Fin N, uNShiftedWeight N lam j : ℤ) : ℂ) * (φ : ℂ)) *
            (suNWeylDenom N θ * suNSchurClassFn N hN lamNat (suNTorus N θ)) *
            (star (suNWeylDenom N θ) *
              Complex.exp (-(Complex.I * ((∑ j : Fin N, (suNRho N j : ℤ) : ℤ) : ℂ) * (φ : ℂ))))
          = (Complex.exp (Complex.I * ((∑ j : Fin N, uNShiftedWeight N lam j : ℤ) : ℂ) * (φ : ℂ)) *
              Complex.exp (-(Complex.I * ((∑ j : Fin N, (suNRho N j : ℤ) : ℤ) : ℂ) * (φ : ℂ)))) *
              suNSchurClassFn N hN lamNat (suNTorus N θ) * (suNWeylDenom N θ * star (suNWeylDenom N θ)) := by ring
        _ = _ := by rw [hphi_mul]
    dsimp only; rw [htr_torus, hnum_eq]; ring
  have hreal : uNPlaqCharCoeffComplex N lam β = (uNPlaqCharCoeff N lam β : ℂ) := by
    rw [uNPlaqCharCoeff, uNPlaqCharCoeffComplex_eq_det_besselIZ (by omega) lam β, Complex.ofReal_re]
  have hmain :
      ∫ W : CompactU N, (Real.exp (β * (W.1.trace).re) : ℂ) * uNSchurClassFn N hN k lamNat W ∂(uNHaarMeasure N) =
        (uNPlaqCharCoeff N lam β : ℂ) := h1.trans hreal
  refine ⟨hmain, ?_⟩
  have hconj := congrArg (starRingEnd ℂ) hmain
  rw [← integral_conj, Complex.conj_ofReal] at hconj
  simp only [map_mul, Complex.conj_ofReal] at hconj
  exact hconj

/-- At `lam = 0`, `uNPlaqCharCoeff` recovers `uNPlaqPartition` and `besselToeplitzMatrix`. -/
theorem uNPlaqCharCoeff_zero {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    uNBesselCharMatrix N 0 β = besselToeplitzMatrix N β ∧
    uNPlaqCharCoeff N 0 β = uNPlaqPartition N β := by
  have hmat : uNBesselCharMatrix N 0 β = besselToeplitzMatrix N β := by
    ext j k
    simp only [uNBesselCharMatrix, besselToeplitzMatrix, Matrix.of_apply, Pi.zero_apply, zero_sub]
    rw [← besselIZ_neg]; congr 1; ring
  refine ⟨hmat, ?_⟩
  rw [uNPlaqCharCoeff_eq_det_besselIZ hN 0 β, uNPlaqPartition_eq_det_besselIZ hN β]
  exact congrArg Matrix.det hmat

/-- Fundamental `U(N)` weight `(1, 0, …, 0)`. -/
def uNFundWeight (N : ℕ) : Fin N → ℤ := fun j => if j.1 = 0 then 1 else 0

/-- Exact fundamental `U(N)` plaquette character coefficient (`lam = (1, 0, …, 0)`). -/
theorem uNPlaqCharCoeff_fund {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    uNPlaqCharCoeff N (uNFundWeight N) β =
      Matrix.det (fun j k : Fin N => besselIZ ((if j.1 = 0 then (1 : ℤ) else 0) - (j : ℤ) + (k : ℤ)) β) :=
  uNPlaqCharCoeff_eq_det_besselIZ hN (uNFundWeight N) β

/-- Exact `CompactU N` fundamental trace expectation `∫ exp(β Re Tr W) Tr(W) dμ = det[I_{δ_{j,0} - j + k}(β)]`
for every `N ≥ 2`. -/
theorem uNPlaq_fund_trace_integral {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    ∫ W : CompactU N, (Real.exp (β * (W.1.trace).re) : ℂ) * W.1.trace ∂(uNHaarMeasure N) =
      (uNPlaqCharCoeff N (uNFundWeight N) β : ℂ) := by
  have hanti : Antitone (uNFundWeight N) := fun i j hij => by
    unfold uNFundWeight; have := Fin.le_def.mp hij; split_ifs <;> omega
  have hhaar := (uNPlaqCharCoeff_eq_haar_integral hN (uNFundWeight N) hanti β).1
  have hk0 : uNFundWeight N ⟨N - 1, by omega⟩ = 0 := by simp [uNFundWeight, show N - 1 ≠ 0 by omega]
  have hlamNat : (fun i : Fin N => (uNFundWeight N i - 0).toNat) = suNFundPartition N := by
    funext i; rw [sub_zero]; unfold uNFundWeight suNFundPartition; split_ifs <;> rfl
  have htr_eq (W : CompactU N) : uNSchurClassFn N hN 0 (suNFundPartition N) W = W.1.trace := by
    obtain ⟨⟨z, U⟩, rfl⟩ := u1MulSUN_surjective (by omega : 1 ≤ N) W
    have hsum : ∑ i : Fin N, suNFundPartition N i = 1 := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)
        (fun i _ hi => by simp [suNFundPartition, show i.1 ≠ 0 from fun h => hi (Fin.ext h)])
        (fun h => absurd (Finset.mem_univ _) h)]; simp [suNFundPartition]
    rw [uNSchurClassFn_u1MulSUN hN 0 (suNFundPartition N) z U, hsum, suNSchurClassFn_fund hN U]
    change (z : ℂ) ^ ((N : ℤ) * 0 + (1 : ℤ)) * U.1.trace = ((z : ℂ) • U.1).trace
    rw [mul_zero, zero_add, zpow_one, Matrix.trace_smul, smul_eq_mul]
  rw [hk0, hlamNat] at hhaar
  simpa only [htr_eq] using hhaar

/-- Concrete `N = 1, 2, 3` fundamental `U(N)` character-coefficient benchmarks. -/
theorem uNPlaqCharCoeff_benchmarks (β : ℝ) :
    uNPlaqCharCoeff 1 (uNFundWeight 1) β = besselI 1 β ∧
    uNPlaqCharCoeff 2 (uNFundWeight 2) β = besselI 0 β * besselI 1 β - besselI 1 β * besselI 2 β ∧
    uNPlaqCharCoeff 3 (uNFundWeight 3) β =
      besselI 1 β * (besselI 0 β ^ 2 - besselI 1 β ^ 2) -
      besselI 2 β * (besselI 1 β * besselI 0 β - besselI 2 β * besselI 1 β) +
      besselI 3 β * (besselI 1 β ^ 2 - besselI 2 β * besselI 0 β) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [uNPlaqCharCoeff_fund (le_refl 1)]
    exact (Matrix.det_fin_one (Matrix.of fun j k : Fin 1 => besselIZ ((if j.1 = 0 then (1 : ℤ) else 0) - (j : ℤ) + (k : ℤ)) β)).trans (by simp [besselIZ])
  · rw [uNPlaqCharCoeff_fund (by omega : 1 ≤ 2)]
    exact (Matrix.det_fin_two (Matrix.of fun j k : Fin 2 => besselIZ ((if j.1 = 0 then (1 : ℤ) else 0) - (j : ℤ) + (k : ℤ)) β)).trans (by simp [besselIZ]; ring)
  · rw [uNPlaqCharCoeff_fund (by omega : 1 ≤ 3)]
    exact (Matrix.det_fin_three (Matrix.of fun j k : Fin 3 => besselIZ ((if j.1 = 0 then (1 : ℤ) else 0) - (j : ℤ) + (k : ℤ)) β)).trans (by simp [besselIZ]; ring)

end
end EverythingIsALie.YangMills2D.GrossWittenWadia
