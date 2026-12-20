/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DHafnianHolder

/-!
# Finite-Mode Multivariate Gaussian Wick Contractions and Smeared Moment Bounds

- Wick calculus (`hasDerivAt_wickPoly`, `wickPoly_succ_rec`, `wickPoly_bound_uniform`).
- Multivariate Gaussian Stein identity (`gff_stein_prod_wickPoly`) via `gffMeasure_stein_ibp_box2D`.
- Exact finite-mode Wick contraction (`gff_wick_prod_eq_matchings_col`, `gff_wick_prod_eq_matchings`).
- Smeared `d₀`-regular moment bounds (`abs_integral_prod_smeared_wickPoly_le_hafnian`,
  `abs_integral_prod_smeared_wickPoly_le_rowSum_pow`).
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Wick Polynomial Calculus and Finite-Mode GFF Covariances -/

/-- Appell derivative for `wickPoly`: `∂_t wickPoly n s t = n * wickPoly (n - 1) s t` for all `n`. -/
theorem hasDerivAt_wickPoly (n : ℕ) (s t : ℝ) :
    HasDerivAt (wickPoly n s) ((n : ℝ) * wickPoly (n - 1) s t) t := by
  cases n with
  | zero => simpa [wickPoly] using hasDerivAt_const t (1 : ℝ)
  | succ n =>
    rw [show wickPoly (n + 1) s = fun u => (wickPolynomial (n + 1) s).eval u from
      funext fun u => (eval_wickPolynomial (n + 1) s u).symm]
    have hd := (wickPolynomial (n + 1) s).hasDerivAt t
    rw [derivative_wickPolynomial n s, Polynomial.eval_mul, Polynomial.eval_C, eval_wickPolynomial n s t] at hd
    simpa using hd

/-- Uniform 3-term Wick recurrence valid for all `r : ℕ` (including `r = 0`). -/
theorem wickPoly_succ_rec (r : ℕ) (s t : ℝ) :
    wickPoly (r + 1) s t = t * wickPoly r s t - (r : ℝ) * s * wickPoly (r - 1) s t := by
  cases r with | zero => simp [wickPoly] | succ r' => rfl

/-- Variance-uniform polynomial bound: for `|s| ≤ V`, `|wickPoly n s t| ≤ C * (1 + |t|)^n`. -/
theorem wickPoly_bound_uniform (n : ℕ) {V : ℝ} (hV : 0 ≤ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, |s| ≤ V → |wickPoly n s t| ≤ C * (1 + |t|) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨1, by positivity, fun _ _ _ => by simp [wickPoly]⟩
    | 1 => exact ⟨1, by positivity, fun _ t _ => by simp [wickPoly]⟩
    | k + 2 =>
      obtain ⟨C₁, hC₁, hb₁⟩ := ih (k + 1) (by omega)
      obtain ⟨C₀, hC₀, hb₀⟩ := ih k (by omega)
      refine ⟨C₁ + ((k + 1 : ℕ) : ℝ) * V * C₀, by positivity, fun s t hs => ?_⟩
      have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
      have h1 : |t * wickPoly (k + 1) s t| ≤ C₁ * (1 + |t|) ^ (k + 2) := by
        rw [abs_mul, pow_succ]
        nlinarith [hb₁ s t hs, abs_nonneg t, abs_nonneg (wickPoly (k + 1) s t),
          pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |t|) (k + 1)]
      have h2 : |((k + 1 : ℕ) : ℝ) * s * wickPoly k s t| ≤ (((k + 1 : ℕ) : ℝ) * V * C₀) * (1 + |t|) ^ (k + 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
        have h3 : ((k + 1 : ℕ) : ℝ) * |s| * |wickPoly k s t| ≤ ((k + 1 : ℕ) : ℝ) * V * (C₀ * (1 + |t|) ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) (hb₀ s t hs) (abs_nonneg _) (by positivity)
        have h4 : (1 + |t|) ^ k ≤ (1 + |t|) ^ (k + 2) := pow_le_pow_right₀ ht1 (by omega)
        nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * V * C₀)]
      exact (abs_sub _ _).trans (by linarith)

/-- Finite-mode GFF covariance `∑_{q ∈ box2D N} a_q b_q (gffEig m q)⁻¹`. -/
def gffModeCov (m : ℝ) (N : ℕ) (a b : ℤ × ℤ → ℝ) : ℝ := ∑ q ∈ box2D N, a q * b q * (gffEig m q)⁻¹

/-- Finite-mode GFF variance `∑_{q ∈ box2D N} a_q² (gffEig m q)⁻¹`. -/
def gffModeVarBox (m : ℝ) (N : ℕ) (a : ℤ × ℤ → ℝ) : ℝ := ∑ q ∈ box2D N, (a q) ^ 2 * (gffEig m q)⁻¹

theorem gffModeCov_symm (m : ℝ) (N : ℕ) (a b : ℤ × ℤ → ℝ) : gffModeCov m N a b = gffModeCov m N b a :=
  Finset.sum_congr rfl fun _ _ => by ring

theorem gffModeCov_self (m : ℝ) (N : ℕ) (a : ℤ × ℤ → ℝ) : gffModeCov m N a a = gffModeVarBox m N a :=
  Finset.sum_congr rfl fun _ _ => by ring

theorem memLp_finset_prod_of_all {ι : Type*} [DecidableEq ι] {μ : Measure GFFSample}
    [IsFiniteMeasure μ] (S : Finset ι) {f : ι → GFFSample → ℝ}
    (hf : ∀ v ∈ S, ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (f v) p μ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω => ∏ v ∈ S, f v ω) p μ := by
  induction S using Finset.induction_on generalizing p with
  | empty => simpa using memLp_const (1 : ℝ) (μ := μ) (p := p)
  | insert v t hv ih =>
    simp_rw [Finset.prod_insert hv]
    exact memLp_mul_of_all (hf v (Finset.mem_insert_self v t))
      (fun q hq => ih (fun w hw => hf w (Finset.mem_insert_of_mem hw)) q hq) p hp

theorem memLp_wickPoly_linMode (m : ℝ) (hm : 0 < m) (N : ℕ) (n : ℕ) (s : ℝ) (a : ℤ × ℤ → ℝ)
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω => wickPoly n s (linMode (box2D N) a ω)) p (gffMeasure m hm) := by
  have heq : (fun ω => wickPoly n s (linMode (box2D N) a ω)) =
      fun ω => (wickPolynomial n s).eval (linMode (box2D N) a ω) := funext fun _ => (eval_wickPolynomial n s _).symm
  rw [heq]
  refine Polynomial.induction_on' (wickPolynomial n s)
    (fun _ _ h₁ h₂ => (h₁.add h₂).ae_eq (Eventually.of_forall fun _ => by simp [Polynomial.eval_add]))
    (fun k r => ((memLp_pow_of_memLp_all (memLp_linMode m hm (box2D N) a) k p hp).const_mul r).ae_eq
      (Eventually.of_forall fun _ => by simp [Polynomial.eval_monomial]))

/-! ### 2. Multivariate Gaussian Stein Identity on `box2D N` -/

private lemma linMode_update (N : ℕ) (a : ℤ × ℤ → ℝ) (ω : GFFSample) {q : ℤ × ℤ} (hq : q ∈ box2D N) (t : ℝ) :
    linMode (box2D N) a (Function.update ω q t) = a q * t + linMode ((box2D N).erase q) a ω := by
  unfold linMode
  rw [← Finset.add_sum_erase (box2D N) (fun k => a k * Function.update ω q t k) hq]
  simp only [Function.update_self]
  exact congrArg _ (Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])

private lemma poly_bound_wickPoly_update (N : ℕ) (n : ℕ) (s : ℝ) (a : ℤ × ℤ → ℝ) (ω : GFFSample)
    {q : ℤ × ℤ} (hq : q ∈ box2D N) :
    ∃ C ≥ 0, ∀ t : ℝ, |wickPoly n s (linMode (box2D N) a (Function.update ω q t))| ≤ C * (1 + |t|) ^ n := by
  obtain ⟨C₀, hC₀, hb⟩ := wickPoly_bound n s
  set K : ℝ := 1 + |a q| + |linMode ((box2D N).erase q) a ω|
  refine ⟨C₀ * K ^ n, by positivity, fun t => ?_⟩
  have hlin : 1 + |linMode (box2D N) a (Function.update ω q t)| ≤ K * (1 + |t|) := by
    rw [linMode_update N a ω hq]
    have h1 : |a q * t + linMode ((box2D N).erase q) a ω| ≤ |a q| * |t| + |linMode ((box2D N).erase q) a ω| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul])
    nlinarith [abs_nonneg t, abs_nonneg (a q), abs_nonneg (linMode ((box2D N).erase q) a ω)]
  calc |wickPoly n s (linMode (box2D N) a (Function.update ω q t))|
      ≤ C₀ * (1 + |linMode (box2D N) a (Function.update ω q t)|) ^ n := hb _
    _ ≤ C₀ * (K * (1 + |t|)) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlin n) hC₀
    _ = (C₀ * K ^ n) * (1 + |t|) ^ n := by rw [mul_pow]; ring

private lemma poly_bound_mul {f g : ℝ → ℝ}
    (hf : ∃ C ≥ 0, ∃ d : ℕ, ∀ t, |f t| ≤ C * (1 + |t|) ^ d)
    (hg : ∃ C ≥ 0, ∃ d : ℕ, ∀ t, |g t| ≤ C * (1 + |t|) ^ d) :
    ∃ C ≥ 0, ∃ d : ℕ, ∀ t, |f t * g t| ≤ C * (1 + |t|) ^ d := by
  obtain ⟨C₁, hC₁, d₁, hb₁⟩ := hf; obtain ⟨C₂, hC₂, d₂, hb₂⟩ := hg
  refine ⟨C₁ * C₂, by positivity, d₁ + d₂, fun t => ?_⟩
  rw [abs_mul, pow_add]
  calc |f t| * |g t| ≤ (C₁ * (1 + |t|) ^ d₁) * (C₂ * (1 + |t|) ^ d₂) :=
        mul_le_mul (hb₁ t) (hb₂ t) (abs_nonneg _) (by positivity)
    _ = (C₁ * C₂) * ((1 + |t|) ^ d₁ * (1 + |t|) ^ d₂) := by ring

private lemma poly_bound_finset_prod {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ v ∈ S, ∃ C ≥ 0, ∃ d : ℕ, ∀ t, |f v t| ≤ C * (1 + |t|) ^ d) :
    ∃ C ≥ 0, ∃ d : ℕ, ∀ t, |∏ v ∈ S, f v t| ≤ C * (1 + |t|) ^ d := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by positivity, 0, fun _ => by simp⟩
  | insert v s hv ih =>
    simpa only [Finset.prod_insert hv] using
      poly_bound_mul (hf v (Finset.mem_insert_self v s)) (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

private lemma poly_bound_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ v ∈ S, ∃ C ≥ 0, ∃ d : ℕ, ∀ t, |f v t| ≤ C * (1 + |t|) ^ d) :
    ∃ C ≥ 0, ∃ d : ℕ, ∀ t, |∑ v ∈ S, f v t| ≤ C * (1 + |t|) ^ d := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, 0, fun _ => by simp⟩
  | insert v s hv ih =>
    obtain ⟨C₁, hC₁, d₁, hb₁⟩ := hf v (Finset.mem_insert_self v s)
    obtain ⟨C₂, hC₂, d₂, hb₂⟩ := ih fun w hw => hf w (Finset.mem_insert_of_mem hw)
    refine ⟨C₁ + C₂, by positivity, max d₁ d₂, fun t => ?_⟩
    have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    rw [Finset.sum_insert hv]
    calc |f v t + ∑ x ∈ s, f x t| ≤ |f v t| + |∑ x ∈ s, f x t| := abs_add_le _ _
      _ ≤ C₁ * (1 + |t|) ^ d₁ + C₂ * (1 + |t|) ^ d₂ := add_le_add (hb₁ t) (hb₂ t)
      _ ≤ (C₁ + C₂) * (1 + |t|) ^ max d₁ d₂ := by
          nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (le_max_left d₁ d₂)) hC₁,
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (le_max_right d₁ d₂)) hC₂]

/-- **Multivariate Gaussian Stein identity for Wick polynomials on `box2D N`:**
contracting `wickPoly (r + 1)` at `u` cancels the self-contraction and sums contractions to `w ≠ u`. -/
theorem gff_stein_prod_wickPoly (m : ℝ) (hm : 0 < m) (N M : ℕ)
    (a : Fin M → ℤ × ℤ → ℝ) (d : Fin M → ℕ) (u : Fin M) (r : ℕ) :
    ∫ ω, wickPoly (r + 1) (gffModeVarBox m N (a u)) (linMode (box2D N) (a u) ω) *
        (∏ v ∈ Finset.univ.erase u, wickPoly (d v) (gffModeVarBox m N (a v)) (linMode (box2D N) (a v) ω))
        ∂gffMeasure m hm =
      ∑ w ∈ Finset.univ.erase u, (d w : ℝ) * gffModeCov m N (a u) (a w) *
        ∫ ω, wickPoly r (gffModeVarBox m N (a u)) (linMode (box2D N) (a u) ω) *
          wickPoly (d w - 1) (gffModeVarBox m N (a w)) (linMode (box2D N) (a w) ω) *
          (∏ v ∈ (Finset.univ.erase u).erase w,
            wickPoly (d v) (gffModeVarBox m N (a v)) (linMode (box2D N) (a v) ω)) ∂gffMeasure m hm := by
  let μ := gffMeasure m hm; let σ2 (v : Fin M) : ℝ := gffModeVarBox m N (a v)
  let W (n : ℕ) (v : Fin M) (ω : GFFSample) : ℝ := wickPoly n (σ2 v) (linMode (box2D N) (a v) ω)
  let P_rest (ω : GFFSample) : ℝ := ∏ v ∈ Finset.univ.erase u, W (d v) v ω
  let F (ω : GFFSample) : ℝ := W r u ω * P_rest ω; let G (ω : GFFSample) : ℝ := W (r - 1) u ω * P_rest ω
  let H (w : Fin M) (ω : GFFSample) : ℝ := W r u ω * W (d w - 1) w ω * ∏ v ∈ (Finset.univ.erase u).erase w, W (d v) v ω
  have hW_lp : ∀ n v p, p ≠ ∞ → MemLp (W n v) p μ := fun n v p hp => memLp_wickPoly_linMode m hm N n (σ2 v) (a v) p hp
  have hF_lp : ∀ p, p ≠ ∞ → MemLp F p μ := fun p hp =>
    memLp_mul_of_all (hW_lp r u) (memLp_finset_prod_of_all _ fun v _ => hW_lp (d v) v) p hp
  have hG_int : Integrable G μ := memLp_one_iff_integrable.mp
    (memLp_mul_of_all (hW_lp (r - 1) u) (memLp_finset_prod_of_all _ fun v _ => hW_lp (d v) v) 1 (by simp))
  have hH_int : ∀ w, Integrable (H w) μ := fun w => memLp_one_iff_integrable.mp
    (memLp_mul_of_all (memLp_mul_of_all (hW_lp r u) (hW_lp (d w - 1) w))
      (memLp_finset_prod_of_all _ fun v _ => hW_lp (d v) v) 1 (by simp))
  have hqF_int : ∀ q, Integrable (fun ω => ω q * F ω) μ := fun q =>
    memLp_one_iff_integrable.mp (memLp_mul_of_all (memLp_gff_eval m hm q) hF_lp 1 (by simp))
  have hrec : ∀ ω, W (r + 1) u ω * P_rest ω =
      (∑ q ∈ box2D N, a u q * (ω q * F ω)) - (r : ℝ) * σ2 u * G ω := fun ω => by
    have h2 : linMode (box2D N) (a u) ω * F ω = ∑ q ∈ box2D N, a u q * (ω q * F ω) := by
      simp only [linMode, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    dsimp only [W, F, G]; rw [wickPoly_succ_rec, sub_mul, mul_assoc, ← show F ω = W r u ω * P_rest ω from rfl, h2]; ring
  have hIBP : ∀ q ∈ box2D N, ∫ ω, ω q * F ω ∂μ =
      (gffEig m q)⁻¹ * ((r : ℝ) * a u q * ∫ ω, G ω ∂μ +
        ∑ w ∈ Finset.univ.erase u, (d w : ℝ) * a w q * ∫ ω, H w ω ∂μ) := fun q hq => by
    let F' (ω : GFFSample) : ℝ := (r : ℝ) * a u q * G ω + ∑ w ∈ Finset.univ.erase u, (d w : ℝ) * a w q * H w ω
    have hW_meas : ∀ n v, Measurable (W n v) := fun n v =>
      (continuous_wickPoly n (σ2 v)).measurable.comp (measurable_linMode (box2D N) (a v))
    have hF_meas : Measurable F := (hW_meas r u).mul (Finset.measurable_fun_prod _ fun v _ => hW_meas (d v) v)
    have hF'_meas : Measurable F' :=
      (measurable_const.mul ((hW_meas (r - 1) u).mul (Finset.measurable_fun_prod _ fun v _ => hW_meas (d v) v))).add
      (Finset.measurable_fun_sum _ fun w _ => measurable_const.mul
        (((hW_meas r u).mul (hW_meas (d w - 1) w)).mul (Finset.measurable_fun_prod _ fun v _ => hW_meas (d v) v)))
    have hW_dep : ∀ n v ω₁ ω₂, (∀ k ∈ box2D N, ω₁ k = ω₂ k) → W n v ω₁ = W n v ω₂ := fun n v ω₁ ω₂ h => by
      dsimp only [W, linMode]; exact congrArg _ (Finset.sum_congr rfl fun k hk => by rw [h k hk])
    have hF_dep : ∀ ω₁ ω₂, (∀ k ∈ box2D N, ω₁ k = ω₂ k) → F ω₁ = F ω₂ := fun ω₁ ω₂ h =>
      congrArg₂ (· * ·) (hW_dep r u ω₁ ω₂ h) (Finset.prod_congr rfl fun v _ => hW_dep (d v) v ω₁ ω₂ h)
    have hF'_dep : ∀ ω₁ ω₂, (∀ k ∈ box2D N, ω₁ k = ω₂ k) → F' ω₁ = F' ω₂ := fun ω₁ ω₂ h => by
      dsimp only [F', G, H, P_rest]
      rw [hW_dep (r - 1) u ω₁ ω₂ h, Finset.prod_congr rfl fun v _ => hW_dep (d v) v ω₁ ω₂ h]
      exact congrArg _ (Finset.sum_congr rfl fun w _ => by
        rw [hW_dep r u ω₁ ω₂ h, hW_dep (d w - 1) w ω₁ ω₂ h, Finset.prod_congr rfl fun v _ => hW_dep (d v) v ω₁ ω₂ h])
    have hW_deriv : ∀ n v ω t, HasDerivAt (fun s => W n v (Function.update ω q s))
        ((n : ℝ) * a v q * W (n - 1) v (Function.update ω q t)) t := fun n v ω t => by
      have hlin : HasDerivAt (fun s => linMode (box2D N) (a v) (Function.update ω q s)) (a v q) t := by
        simp_rw [linMode_update N (a v) ω hq]
        simpa using ((hasDerivAt_id t).const_mul (a v q)).add_const (linMode ((box2D N).erase q) (a v) ω)
      exact ((hasDerivAt_wickPoly n (σ2 v) _).comp t hlin).congr_deriv (by dsimp only [W]; ring)
    have hderiv : ∀ ω t, HasDerivAt (fun s => F (Function.update ω q s)) (F' (Function.update ω q t)) t := fun ω t => by
      have hP0 := HasDerivAt.finsetProd (u := Finset.univ.erase u)
        (f := fun v s => W (d v) v (Function.update ω q s)) fun w _ => hW_deriv (d w) w ω t
      have hP : HasDerivAt (fun s => P_rest (Function.update ω q s))
          (∑ w ∈ Finset.univ.erase u, (∏ v ∈ (Finset.univ.erase u).erase w, W (d v) v (Function.update ω q t)) *
            ((d w : ℝ) * a w q * W (d w - 1) w (Function.update ω q t))) t := by
        have hfun : (∏ i ∈ Finset.univ.erase u, fun s => W (d i) i (Function.update ω q s)) =
            fun s => P_rest (Function.update ω q s) := funext fun s => by simp [P_rest]
        simpa only [hfun, smul_eq_mul] using hP0
      refine ((hW_deriv r u ω t).mul hP).congr_deriv ?_
      dsimp only [F', G, H, P_rest]; rw [Finset.mul_sum]
      exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun w _ => by ring)
    have hW_cont : ∀ n v ω, Continuous (fun t => W n v (Function.update ω q t)) := fun n v ω => by
      have : (fun t => W n v (Function.update ω q t)) =
          fun t => wickPoly n (σ2 v) (a v q * t + linMode ((box2D N).erase q) (a v) ω) :=
        funext fun t => by simp only [W, linMode_update N (a v) ω hq]
      rw [this]; exact (continuous_wickPoly n (σ2 v)).comp ((continuous_const.mul continuous_id).add continuous_const)
    have hcont' : ∀ ω, Continuous (fun t => F' (Function.update ω q t)) := fun ω =>
      (continuous_const.mul ((hW_cont (r - 1) u ω).mul (continuous_finsetProd _ fun v _ => hW_cont (d v) v ω))).add
      (continuous_finsetSum _ fun w _ => continuous_const.mul
        (((hW_cont r u ω).mul (hW_cont (d w - 1) w ω)).mul (continuous_finsetProd _ fun v _ => hW_cont (d v) v ω)))
    have hpoly : ∀ ω, ∃ C ≥ 0, ∃ deg : ℕ, ∀ t,
        |F (Function.update ω q t)| ≤ C * (1 + |t|) ^ deg ∧ |F' (Function.update ω q t)| ≤ C * (1 + |t|) ^ deg := fun ω => by
      have hW_bd : ∀ n v, ∃ C ≥ 0, ∃ deg : ℕ, ∀ t, |W n v (Function.update ω q t)| ≤ C * (1 + |t|) ^ deg := fun n v =>
        let ⟨C, hC, hb⟩ := poly_bound_wickPoly_update N n (σ2 v) (a v) ω hq; ⟨C, hC, n, hb⟩
      have hP_bd : ∀ S : Finset (Fin M), ∃ C ≥ 0, ∃ deg : ℕ, ∀ t,
          |∏ v ∈ S, W (d v) v (Function.update ω q t)| ≤ C * (1 + |t|) ^ deg := fun S =>
        poly_bound_finset_prod S fun v _ => hW_bd (d v) v
      obtain ⟨CF, hCF, dF, hbF⟩ := poly_bound_mul (hW_bd r u) (hP_bd (Finset.univ.erase u))
      obtain ⟨CG, hCG, dG, hbG⟩ := poly_bound_mul (hW_bd (r - 1) u) (hP_bd (Finset.univ.erase u))
      obtain ⟨CS, hCS, dS, hbS⟩ := poly_bound_finset_sum (Finset.univ.erase u)
        (f := fun w t => (d w : ℝ) * a w q * H w (Function.update ω q t)) fun w _ =>
        let ⟨CH, hCH, dH, hbH⟩ := poly_bound_mul (poly_bound_mul (hW_bd r u) (hW_bd (d w - 1) w))
          (hP_bd ((Finset.univ.erase u).erase w))
        ⟨|(d w : ℝ) * a w q| * CH, by positivity, dH, fun t => by
          rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hbH t) (abs_nonneg _)⟩
      refine ⟨max CF (|(r : ℝ) * a u q| * CG + CS), by positivity, max dF (max dG dS), fun t => ?_⟩
      have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
      refine ⟨(hbF t).trans (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ ht1 (le_max_left _ _))
          (by positivity) (by positivity)), ?_⟩
      have h1 := pow_le_pow_right₀ ht1 ((le_max_left dG dS).trans (le_max_right dF _))
      have h2 := pow_le_pow_right₀ ht1 ((le_max_right dG dS).trans (le_max_right dF _))
      calc |F' (Function.update ω q t)|
          ≤ |(r : ℝ) * a u q| * |G (Function.update ω q t)| +
            |∑ w ∈ Finset.univ.erase u, (d w : ℝ) * a w q * H w (Function.update ω q t)| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ |(r : ℝ) * a u q| * (CG * (1 + |t|) ^ dG) + CS * (1 + |t|) ^ dS :=
            add_le_add (mul_le_mul_of_nonneg_left (hbG t) (abs_nonneg _)) (hbS t)
        _ ≤ max CF (|(r : ℝ) * a u q| * CG + CS) * (1 + |t|) ^ max dF (max dG dS) := by
            nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ |(r : ℝ) * a u q| * CG),
              mul_le_mul_of_nonneg_left h2 hCS, le_max_right CF (|(r : ℝ) * a u q| * CG + CS),
              pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |t|) (max dF (max dG dS))]
    have hF'_int : Integrable F' μ :=
      (hG_int.const_mul _).add (integrable_finsetSum _ fun w _ => (hH_int w).const_mul _)
    rw [gffMeasure_stein_ibp_box2D m hm N hq hF_meas hF'_meas hF_dep hF'_dep hderiv hcont' hpoly (hqF_int q) hF'_int]
    congr 1; dsimp only [F']
    rw [integral_add (hG_int.const_mul _) (integrable_finsetSum _ fun w _ => (hH_int w).const_mul _),
      integral_const_mul, integral_finsetSum _ fun w _ => (hH_int w).const_mul _]
    exact congrArg _ (Finset.sum_congr rfl fun w _ => integral_const_mul _ _)
  calc ∫ ω, W (r + 1) u ω * P_rest ω ∂μ
      = ∫ ω, ((∑ q ∈ box2D N, a u q * (ω q * F ω)) - (r : ℝ) * σ2 u * G ω) ∂μ := integral_congr_ae (Eventually.of_forall hrec)
    _ = (∑ q ∈ box2D N, a u q * ∫ ω, ω q * F ω ∂μ) - (r : ℝ) * σ2 u * ∫ ω, G ω ∂μ := by
        rw [integral_sub (integrable_finsetSum _ fun q _ => (hqF_int q).const_mul _) (hG_int.const_mul _),
          integral_finsetSum _ fun q _ => (hqF_int q).const_mul _, integral_const_mul]
        exact congrArg (· - _) (Finset.sum_congr rfl fun q _ => integral_const_mul _ _)
    _ = (∑ q ∈ box2D N, a u q * ((gffEig m q)⁻¹ * ((r : ℝ) * a u q * ∫ ω, G ω ∂μ +
          ∑ w ∈ Finset.univ.erase u, (d w : ℝ) * a w q * ∫ ω, H w ω ∂μ))) - (r : ℝ) * σ2 u * ∫ ω, G ω ∂μ :=
        congrArg (· - _) (Finset.sum_congr rfl fun q hq => by rw [hIBP q hq])
    _ = ∑ q ∈ box2D N, ∑ w ∈ Finset.univ.erase u, (d w : ℝ) * (a u q * a w q * (gffEig m q)⁻¹) * ∫ ω, H w ω ∂μ := by
        have hsplit : ∀ q ∈ box2D N, a u q * ((gffEig m q)⁻¹ * ((r : ℝ) * a u q * ∫ ω, G ω ∂μ +
              ∑ w ∈ Finset.univ.erase u, (d w : ℝ) * a w q * ∫ ω, H w ω ∂μ)) =
            ((r : ℝ) * ((a u q) ^ 2 * (gffEig m q)⁻¹) * ∫ ω, G ω ∂μ) +
              ∑ w ∈ Finset.univ.erase u, (d w : ℝ) * (a u q * a w q * (gffEig m q)⁻¹) * ∫ ω, H w ω ∂μ := fun q _ => by
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun w _ => by ring)
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        have hcancel : (∑ q ∈ box2D N, (r : ℝ) * ((a u q) ^ 2 * (gffEig m q)⁻¹) * ∫ ω, G ω ∂μ) =
            (r : ℝ) * σ2 u * ∫ ω, G ω ∂μ := by simp only [σ2, gffModeVarBox, Finset.mul_sum, Finset.sum_mul]
        linarith
    _ = ∑ w ∈ Finset.univ.erase u, (d w : ℝ) * gffModeCov m N (a u) (a w) * ∫ ω, H w ω ∂μ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ => by simp only [gffModeCov, Finset.mul_sum, Finset.sum_mul]

/-! ### 3. Exact Finite-Mode Multivariate Gaussian Wick Contraction Formula -/

/-- Number of half-edges assigned to vertex `v : Fin M` under coloring `col : Fin n → Fin M`. -/
def halfEdgeDeg {n M : ℕ} (col : Fin n → Fin M) (v : Fin M) : ℕ :=
  (Finset.univ.filter (fun p : Fin n => col p = v)).card

/-- Loop-free perfect matchings on `Fin (2 * k)` with respect to vertex coloring `col`. -/
def noSelfLoopFPF {k M : ℕ} (col : Fin (2 * k) → Fin M) : Finset (FPFInvolution k) :=
  Finset.univ.filter (fun σ : FPFInvolution k => ∀ i, col (σ.1 i) ≠ col i)

private lemma halfEdgeDeg_comp_delPairEmb {k M : ℕ} (col : Fin (2 * (k + 1)) → Fin M)
    {j : Fin (2 * (k + 1))} (hj : j ≠ 0) (hcol : col j ≠ col 0) (v : Fin M) :
    halfEdgeDeg (col ∘ delPairEmb j hj) v =
      if v = col 0 then halfEdgeDeg col (col 0) - 1
      else if v = col j then halfEdgeDeg col (col j) - 1
      else halfEdgeDeg col v := by
  unfold halfEdgeDeg
  have himg : (Finset.univ.filter (fun a : Fin (2 * k) => col (delPairEmb j hj a) = v)).image (delPairEmb j hj) =
      ((Finset.univ.filter (fun p : Fin (2 * (k + 1)) => col p = v)).erase 0).erase j := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ ⟨delPairEmb_ne_j hj a, delPairEmb_ne_zero hj a, ha⟩,
      fun ⟨hxj, hx0, hxv⟩ => let ⟨a, ha⟩ := exists_delPairEmb_eq hj hx0 hxj; ⟨a, ha.symm ▸ hxv, ha⟩⟩
  have hcard : (Finset.univ.filter (fun a : Fin (2 * k) => col (delPairEmb j hj a) = v)).card =
      (((Finset.univ.filter (fun p : Fin (2 * (k + 1)) => col p = v)).erase 0).erase j).card := by
    rw [← himg, Finset.card_image_of_injective _ (delPairEmb j hj).injective]
  change (Finset.univ.filter (fun a : Fin (2 * k) => col (delPairEmb j hj a) = v)).card = _; rw [hcard]
  by_cases h0 : v = col 0
  · subst h0
    rw [if_pos rfl, Finset.erase_eq_of_notMem (by simp [hcol]), Finset.card_erase_of_mem (by simp)]
  · rw [if_neg h0]
    have h0not : (0 : Fin (2 * (k + 1))) ∉ Finset.univ.filter (fun p => col p = v) := by simp [Ne.symm h0]
    rw [Finset.erase_eq_of_notMem h0not]
    by_cases hjv : v = col j
    · subst hjv; rw [if_pos rfl, Finset.card_erase_of_mem (by simp)]
    · rw [if_neg hjv, Finset.erase_eq_of_notMem (by simp [Ne.symm hjv])]

/-- **Exact finite-mode multivariate Gaussian Wick contraction formula (half-edge coloring form):**
for any vertex coloring `col : Fin (2 * k) → Fin M`, the GFF expectation of the product of Wick
polynomials of degrees `halfEdgeDeg col v` equals the sum of covariance matching weights over
all loop-free perfect matchings `noSelfLoopFPF col`. -/
theorem gff_wick_prod_eq_matchings_col (m : ℝ) (hm : 0 < m) (N M : ℕ) (a : Fin M → ℤ × ℤ → ℝ) :
    ∀ {k : ℕ} (col : Fin (2 * k) → Fin M),
      ∫ ω, (∏ v : Fin M, wickPoly (halfEdgeDeg col v) (gffModeVarBox m N (a v))
          (linMode (box2D N) (a v) ω)) ∂gffMeasure m hm =
        ∑ σ ∈ noSelfLoopFPF col, matchingWeight (fun p₁ p₂ => gffModeCov m N (a (col p₁)) (a (col p₂))) σ
  | 0, col => by
    have hdeg0 : ∀ v : Fin M, halfEdgeDeg col v = 0 := fun v => by simp [halfEdgeDeg]
    have hcard : (noSelfLoopFPF col).card = 1 := by
      have heq : noSelfLoopFPF col = Finset.univ := by ext σ; simp [noSelfLoopFPF]
      have : Unique (FPFInvolution 0) :=
        { default := ⟨Equiv.refl _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
          uniq := fun σ => Subtype.ext (Equiv.ext fun i => Fin.elim0 i) }
      rw [heq]; exact Fintype.card_unique
    simp [hdeg0, wickPoly, matchingWeight_zero, hcard]
  | k + 1, col => by
    let u := col 0; set r := halfEdgeDeg col u - 1
    have hu_pos : 0 < halfEdgeDeg col u := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hru : halfEdgeDeg col u = r + 1 := (Nat.sub_add_cancel hu_pos).symm
    let term (w : Fin M) : ℝ := gffModeCov m N (a u) (a w) *
      ∫ ω, wickPoly r (gffModeVarBox m N (a u)) (linMode (box2D N) (a u) ω) *
        wickPoly (halfEdgeDeg col w - 1) (gffModeVarBox m N (a w)) (linMode (box2D N) (a w) ω) *
        (∏ v ∈ (Finset.univ.erase u).erase w,
          wickPoly (halfEdgeDeg col v) (gffModeVarBox m N (a v)) (linMode (box2D N) (a v) ω)) ∂gffMeasure m hm
    have hlhs : ∫ ω, (∏ v : Fin M, wickPoly (halfEdgeDeg col v) (gffModeVarBox m N (a v))
        (linMode (box2D N) (a v) ω)) ∂gffMeasure m hm = ∑ w ∈ Finset.univ.erase u, (halfEdgeDeg col w : ℝ) * term w := by
      have hmul : ∀ ω, (∏ v : Fin M, wickPoly (halfEdgeDeg col v) (gffModeVarBox m N (a v)) (linMode (box2D N) (a v) ω)) =
          wickPoly (r + 1) (gffModeVarBox m N (a u)) (linMode (box2D N) (a u) ω) *
          ∏ v ∈ Finset.univ.erase u, wickPoly (halfEdgeDeg col v) (gffModeVarBox m N (a v)) (linMode (box2D N) (a v) ω) :=
        fun ω => by rw [← hru, Finset.mul_prod_erase Finset.univ (fun v => wickPoly (halfEdgeDeg col v) (gffModeVarBox m N (a v)) (linMode (box2D N) (a v) ω)) (Finset.mem_univ u)]
      simp_rw [hmul]; rw [gff_stein_prod_wickPoly m hm N M a (halfEdgeDeg col) u r]
      exact Finset.sum_congr rfl fun w _ => by dsimp only [term]; ring
    have hexp := sum_matchingWeight_filter_succ (k := k) (fun x y => col y ≠ col x) (fun _ _ h => h.symm)
      (fun p₁ p₂ => gffModeCov m N (a (col p₁)) (a (col p₂)))
    have hrhs_eq : ∑ σ ∈ noSelfLoopFPF col, matchingWeight (fun p₁ p₂ => gffModeCov m N (a (col p₁)) (a (col p₂))) σ =
        ∑ j : Fin (2 * (k + 1)), if j ≠ 0 ∧ col j ≠ u then term (col j) else 0 := by
      change ∑ σ ∈ Finset.univ.filter (fun σ : FPFInvolution (k + 1) => ∀ i, col (σ.1 i) ≠ col i), _ = _
      rw [hexp]; refine Finset.sum_congr rfl fun j _ => ?_; split_ifs with hj
      · congr 1
        have hih := gff_wick_prod_eq_matchings_col m hm N M a (col ∘ delPairEmb j hj.1)
        unfold noSelfLoopFPF at hih; dsimp only [Function.comp_apply] at hih; rw [← hih]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_); dsimp only
        have hw_mem : col j ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hj.2, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun v => wickPoly (halfEdgeDeg (col ∘ delPairEmb j hj.1) v) (gffModeVarBox m N (a v)) (linMode (box2D N) (a v) ω)) (Finset.mem_univ u),
          ← Finset.mul_prod_erase (Finset.univ.erase u) (fun v => wickPoly (halfEdgeDeg (col ∘ delPairEmb j hj.1) v) (gffModeVarBox m N (a v)) (linMode (box2D N) (a v) ω)) hw_mem, ← mul_assoc,
          halfEdgeDeg_comp_delPairEmb col hj.1 hj.2 u, if_pos rfl,
          halfEdgeDeg_comp_delPairEmb col hj.1 hj.2 (col j), if_neg hj.2, if_pos rfl]
        congr 1; refine Finset.prod_congr rfl fun v hv => ?_
        rw [halfEdgeDeg_comp_delPairEmb col hj.1 hj.2 v,
          if_neg (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)), if_neg (Finset.ne_of_mem_erase hv)]
      · rfl
    rw [hlhs, hrhs_eq, ← Finset.sum_fiberwise_of_maps_to (g := col) (fun _ _ => Finset.mem_univ _),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    have hu_zero : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * (k + 1)) => col j = u),
        (if j ≠ 0 ∧ col j ≠ u then term (col j) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => if_neg fun h => h.2 (Finset.mem_filter.mp hj).2
    rw [hu_zero, zero_add]; refine Finset.sum_congr rfl fun w hw => ?_
    have hwu : w ≠ u := Finset.ne_of_mem_erase hw
    have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin (2 * (k + 1)) => col j = w),
        (if j ≠ 0 ∧ col j ≠ u then term (col j) else 0) = term w := fun j hj => by
      have hcw : col j = w := (Finset.mem_filter.mp hj).2
      rw [if_pos ⟨fun h => hwu (by rw [← hcw, h]), hcw.symm ▸ hwu⟩, hcw]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; rfl

/-- Canonical half-edge vertex assignment `Fin (2 * k) → Fin M` with prescribed vertex degrees `d`. -/
def colOfDeg {M k : ℕ} (d : Fin M → ℕ) (hsum : ∑ v : Fin M, d v = 2 * k) : Fin (2 * k) → Fin M :=
  fun p => ((Fintype.equivFinOfCardEq (α := Σ v : Fin M, Fin (d v)) (by simp [Fintype.card_sigma, hsum])).symm p).1

theorem halfEdgeDeg_colOfDeg {M k : ℕ} (d : Fin M → ℕ) (hsum : ∑ v : Fin M, d v = 2 * k) (v : Fin M) :
    halfEdgeDeg (colOfDeg d hsum) v = d v := by
  let e : (Σ w : Fin M, Fin (d w)) ≃ Fin (2 * k) := Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, hsum])
  unfold halfEdgeDeg colOfDeg
  have hbij : (Finset.univ : Finset (Fin (d v))).card =
      (Finset.univ.filter (fun p : Fin (2 * k) => (e.symm p).1 = v)).card :=
    Finset.card_bij (fun i _ => e ⟨v, i⟩) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun _ _ _ _ h => (Sigma.mk.inj_iff.mp (e.injective h)).2 |> eq_of_heq) (fun p hp => by
        have h1 : (e.symm p).1 = v := (Finset.mem_filter.mp hp).2
        rcases he : e.symm p with ⟨w, i⟩; simp only [he] at h1; subst h1
        exact ⟨i, Finset.mem_univ _, by rw [← he, e.apply_symm_apply]⟩)
  simpa using hbij.symm

/-- **Exact finite-mode multivariate Gaussian Wick contraction formula (degree-vector form):**
for any vertex degrees `d : Fin M → ℕ` with even sum `∑ v, d v = 2 * k`,
`E[∏ v, wickPoly (d v) (σ² v) (X v)] = ∑ σ ∈ noSelfLoopFPF (colOfDeg d hsum), matchingWeight C σ`. -/
theorem gff_wick_prod_eq_matchings (m : ℝ) (hm : 0 < m) (N M k : ℕ)
    (a : Fin M → ℤ × ℤ → ℝ) (d : Fin M → ℕ) (hsum : ∑ v : Fin M, d v = 2 * k) :
    ∫ ω, (∏ v : Fin M, wickPoly (d v) (gffModeVarBox m N (a v)) (linMode (box2D N) (a v) ω)) ∂gffMeasure m hm =
      ∑ σ ∈ noSelfLoopFPF (colOfDeg d hsum),
        matchingWeight (fun p₁ p₂ => gffModeCov m N (a (colOfDeg d hsum p₁)) (a (colOfDeg d hsum p₂))) σ := by
  simpa [halfEdgeDeg_colOfDeg d hsum] using gff_wick_prod_eq_matchings_col m hm N M a (colOfDeg d hsum)

/-! ### 4. Smeared `d₀`-Regular Moment Bounds via Multigraph Hölder and Hafnian Row-Sum -/

/-- **Smeared `d₀`-regular Wick moment bound (Hafnian of pairwise `L^{d₀}` covariance norms):**
for any `1 ≤ d₀` with `M * d₀ = 2 * k` (in particular `d₀ ∈ {1, 2, 3}`), probability measures `ν_v`,
and measurable uniformly bounded mode coefficients `a v x q`, the absolute GFF expectation of
`∏ v, ∫ x, wickPoly d₀ (σ² v x) (X v x ω) dν_v(x)` is bounded by the loop-free Hafnian of the
pairwise `L^{d₀}(ν_u ⊗ ν_v)` norms of `|cov u v x y|`. -/
theorem abs_integral_prod_smeared_wickPoly_le_hafnian {α : Type*} [MeasurableSpace α]
    (m : ℝ) (hm : 0 < m) (N M d₀ k : ℕ) (hd₀ : 1 ≤ d₀) (hMd : M * d₀ = 2 * k)
    (ν : Fin M → Measure α) [∀ v, IsProbabilityMeasure (ν v)]
    (a : Fin M → α → ℤ × ℤ → ℝ)
    (ha_meas : ∀ v q, q ∈ box2D N → Measurable (fun x => a v x q))
    (ha_bdd : ∃ B ≥ 0, ∀ v x q, q ∈ box2D N → |a v x q| ≤ B) :
    let col : Fin (2 * k) → Fin M := colOfDeg (fun _ : Fin M => d₀) (by simp [hMd])
    let normK : Fin M → Fin M → ℝ := fun u v =>
      (∫ p : α × α, |gffModeCov m N (a u p.1) (a v p.2)| ^ d₀ ∂((ν u).prod (ν v))) ^ ((1 : ℝ) / (d₀ : ℝ))
    |∫ ω, (∏ v : Fin M, ∫ x : α, wickPoly d₀ (gffModeVarBox m N (a v x)) (linMode (box2D N) (a v x) ω) ∂(ν v))
        ∂gffMeasure m hm| ≤
      ∑ σ ∈ noSelfLoopFPF col, matchingWeight (fun p₁ p₂ => normK (col p₁) (col p₂)) σ := by
  intro col normK
  obtain ⟨B, hB, hB_bd⟩ := ha_bdd
  let μ := gffMeasure m hm; let νPi := Measure.pi ν
  let f (v : Fin M) (x : α) (ω : GFFSample) : ℝ :=
    wickPoly d₀ (gffModeVarBox m N (a v x)) (linMode (box2D N) (a v x) ω)
  set V₀ : ℝ := B ^ 2 * ∑ q ∈ box2D N, (gffEig m q)⁻¹
  have hV₀ : 0 ≤ V₀ := mul_nonneg (sq_nonneg B) (Finset.sum_nonneg fun q _ => inv_nonneg.mpr (gffEig_pos hm q).le)
  have hcov_bd : ∀ u v x y, |gffModeCov m N (a u x) (a v y)| ≤ V₀ := fun u v x y => by
    calc |∑ q ∈ box2D N, a u x q * a v y q * (gffEig m q)⁻¹|
        ≤ ∑ q ∈ box2D N, |a u x q * a v y q * (gffEig m q)⁻¹| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ box2D N, B ^ 2 * (gffEig m q)⁻¹ := Finset.sum_le_sum fun q hq => by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (gffEig_pos hm q)), sq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hB_bd u x q hq) (hB_bd v y q hq) (abs_nonneg _) hB)
            (inv_nonneg.mpr (gffEig_pos hm q).le)
      _ = V₀ := (Finset.mul_sum _ _ _).symm
  have hvar_bd : ∀ v x, |gffModeVarBox m N (a v x)| ≤ V₀ := fun v x => gffModeCov_self m N (a v x) ▸ hcov_bd v v x x
  obtain ⟨C₀, hC₀, hW_unif⟩ := wickPoly_bound_uniform d₀ hV₀
  have hdom_bd : ∀ (ω : GFFSample) (x : Fin M → α),
      |∏ v : Fin M, f v (x v) ω| ≤ (C₀ * (1 + B * ∑ q ∈ box2D N, |ω q|) ^ d₀) ^ M := fun ω x => by
    rw [Finset.abs_prod, show (C₀ * (1 + B * ∑ q ∈ box2D N, |ω q|) ^ d₀) ^ M =
        ∏ _v : Fin M, (C₀ * (1 + B * ∑ q ∈ box2D N, |ω q|) ^ d₀) by simp]
    refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun v _ => ?_
    have hX : |linMode (box2D N) (a v (x v)) ω| ≤ B * ∑ q ∈ box2D N, |ω q| := by
      calc |∑ q ∈ box2D N, a v (x v) q * ω q| ≤ ∑ q ∈ box2D N, |a v (x v) q * ω q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q ∈ box2D N, B * |ω q| := Finset.sum_le_sum fun q hq => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB_bd v (x v) q hq) (abs_nonneg _)
        _ = B * ∑ q ∈ box2D N, |ω q| := (Finset.mul_sum _ _ _).symm
    exact (hW_unif _ _ (hvar_bd v (x v))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d₀) hC₀)
  have hwick_meas : ∀ n : ℕ, Measurable (fun p : ℝ × ℝ => wickPoly n p.1 p.2) := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih => match n with
      | 0 => exact measurable_const | 1 => exact measurable_snd
      | r + 2 => exact (measurable_snd.mul (ih (r + 1) (by omega))).sub ((measurable_const.mul measurable_fst).mul (ih r (by omega)))
  have hprod_meas : Measurable (fun p : GFFSample × (Fin M → α) => ∏ v : Fin M, f v (p.2 v) p.1) :=
    Finset.measurable_fun_prod Finset.univ fun v _ => (hwick_meas d₀).comp
      ((Finset.measurable_fun_sum (box2D N) fun q hq =>
        (((ha_meas v q hq).comp ((measurable_pi_apply v).comp measurable_snd)).pow_const 2).mul measurable_const).prodMk
       (Finset.measurable_fun_sum (box2D N) fun q hq =>
        ((ha_meas v q hq).comp ((measurable_pi_apply v).comp measurable_snd)).mul ((measurable_pi_apply q).comp measurable_fst)))
  have hdom_int : Integrable (fun ω : GFFSample => (C₀ * (1 + B * ∑ q ∈ box2D N, |ω q|) ^ d₀) ^ M) μ := by
    have hbase : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (fun ω : GFFSample => 1 + B * ∑ q ∈ box2D N, |ω q|) p μ := fun p hp =>
      (memLp_const (1 : ℝ)).add (((memLp_finsetSum' (box2D N) fun q _ => (memLp_gff_eval m hm q p hp).norm).ae_eq
        (Eventually.of_forall fun ω => by simp [Finset.sum_apply, Real.norm_eq_abs])).const_mul B)
    exact ((memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all hbase (d₀ * M) 1 (by simp))).const_mul (C₀ ^ M)).congr
      (Eventually.of_forall fun ω => by dsimp only; rw [mul_pow, ← pow_mul])
  have hjoint_int : Integrable (fun p : GFFSample × (Fin M → α) => ∏ v : Fin M, f v (p.2 v) p.1) (μ.prod νPi) :=
    (hdom_int.comp_fst νPi).mono' hprod_meas.aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hdom_bd p.1 p.2)
  simp_rw [show ∀ ω, (∏ v : Fin M, ∫ x : α, wickPoly d₀ (gffModeVarBox m N (a v x))
      (linMode (box2D N) (a v x) ω) ∂(ν v)) = ∫ x : Fin M → α, (∏ v : Fin M, f v (x v) ω) ∂νPi from
    fun ω => (integral_fintype_prod_eq_prod (μ := ν) (f := fun v x => f v x ω)).symm]
  rw [show ∫ ω, (∫ x : Fin M → α, (∏ v : Fin M, f v (x v) ω) ∂νPi) ∂gffMeasure m hm =
      ∫ x : Fin M → α, (∫ ω, (∏ v : Fin M, f v (x v) ω) ∂μ) ∂νPi from integral_integral_swap hjoint_int]
  have hwick_x : ∀ x : Fin M → α, ∫ ω, (∏ v : Fin M, f v (x v) ω) ∂μ =
      ∑ σ ∈ noSelfLoopFPF col, matchingWeight (fun p₁ p₂ => gffModeCov m N (a (col p₁) (x (col p₁))) (a (col p₂) (x (col p₂)))) σ :=
    fun x => gff_wick_prod_eq_matchings m hm N M k (fun v => a v (x v)) (fun _ => d₀) (by simp [hMd])
  simp_rw [hwick_x]
  have hcov_meas : ∀ u v : Fin M, Measurable (fun p : α × α => |gffModeCov m N (a u p.1) (a v p.2)|) := fun u v =>
    (Finset.measurable_fun_sum (box2D N) fun q hq =>
      (((ha_meas u q hq).comp measurable_fst).mul ((ha_meas v q hq).comp measurable_snd)).mul measurable_const).abs
  have hterm_int : ∀ σ ∈ noSelfLoopFPF col, Integrable (fun x : Fin M → α =>
      matchingWeight (fun p₁ p₂ => gffModeCov m N (a (col p₁) (x (col p₁))) (a (col p₂) (x (col p₂)))) σ) νPi := fun σ _ =>
    Integrable.of_bound (Finset.measurable_fun_prod _ fun i _ =>
      Finset.measurable_fun_sum (box2D N) fun q hq =>
        (((ha_meas (col i) q hq).comp (measurable_pi_apply (col i))).mul
          ((ha_meas (col (σ.1 i)) q hq).comp (measurable_pi_apply (col (σ.1 i))))).mul measurable_const).aestronglyMeasurable
      (V₀ ^ (Finset.univ.filter (fun i : Fin (2 * k) => i < σ.1 i)).card) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, matchingWeight, Finset.abs_prod, ← Finset.prod_const]
        exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hcov_bd _ _ _ _)
  rw [integral_finsetSum _ hterm_int]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ hσ => abs_integral_le_integral_abs.trans ?_)
  let Eσ : Finset (Fin (2 * k)) := Finset.univ.filter (fun i : Fin (2 * k) => i < σ.1 i)
  have hdeg : ∀ v : Fin M, (Eσ.filter (fun e => col e = v ∨ col (σ.1 e) = v)).card ≤ d₀ := fun v => by
    have hsub : (Eσ.filter (fun e => col e = v ∨ col (σ.1 e) = v)).card ≤
        (Finset.univ.filter (fun p : Fin (2 * k) => col p = v)).card :=
      Finset.card_le_card_of_injOn (fun e => if col e = v then e else σ.1 e) (fun e he => by
        rcases (Finset.mem_filter.mp he).2 with h1 | h2
        · simp [h1]
        · by_cases h1 : col e = v <;> simp [h1, h2]) fun e₁ he₁ e₂ he₂ heq => by
        dsimp only at heq
        have hlt₁ : e₁ < σ.1 e₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2
        have hlt₂ : e₂ < σ.1 e₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2
        split_ifs at heq with h1 h2 h2
        · exact heq
        · exfalso; rw [heq, σ.2.1] at hlt₁; exact lt_asymm hlt₂ hlt₁
        · exfalso; rw [← heq, σ.2.1] at hlt₂; exact lt_asymm hlt₁ hlt₂
        · exact σ.1.injective heq
    exact hsub.trans_eq (halfEdgeDeg_colOfDeg (fun _ => d₀) (by simp [hMd]) v)
  have hhold := (multigraph_integral_le_prod_Lp hd₀ ν Eσ col (fun i => col (σ.1 i))
    (fun e _ => ((Finset.mem_filter.mp hσ).2 e).symm)
    (fun e x y => |gffModeCov m N (a (col e) x) (a (col (σ.1 e)) y)|)
    (fun e _ => hcov_meas (col e) (col (σ.1 e))) (fun _ _ _ _ => abs_nonneg _)
    (fun e _ => Integrable.of_bound ((hcov_meas _ _).pow_const d₀).aestronglyMeasurable (V₀ ^ d₀)
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) d₀)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcov_bd _ _ _ _) d₀)) hdeg).2
  simpa only [matchingWeight, Finset.abs_prod] using hhold

/-- **Smeared `d₀`-regular Wick moment row-sum bound:** if `∑_{v ≠ u} ‖C_{u,v}‖_{L^{d₀}} ≤ S`,
then the absolute moment is bounded by `(d₀ * S)^k`. -/
theorem abs_integral_prod_smeared_wickPoly_le_rowSum_pow {α : Type*} [MeasurableSpace α]
    (m : ℝ) (hm : 0 < m) (N M d₀ k : ℕ) (hd₀ : 1 ≤ d₀) (hMd : M * d₀ = 2 * k)
    (ν : Fin M → Measure α) [∀ v, IsProbabilityMeasure (ν v)] (a : Fin M → α → ℤ × ℤ → ℝ)
    (ha_meas : ∀ v q, q ∈ box2D N → Measurable (fun x => a v x q))
    (ha_bdd : ∃ B ≥ 0, ∀ v x q, q ∈ box2D N → |a v x q| ≤ B) {S : ℝ} (hS : 0 ≤ S)
    (hrow : ∀ u : Fin M, ∑ v ∈ Finset.univ.erase u,
      (∫ p : α × α, |gffModeCov m N (a u p.1) (a v p.2)| ^ d₀ ∂((ν u).prod (ν v))) ^ ((1 : ℝ) / (d₀ : ℝ)) ≤ S) :
    |∫ ω, (∏ v : Fin M, ∫ x : α, wickPoly d₀ (gffModeVarBox m N (a v x)) (linMode (box2D N) (a v x) ω) ∂(ν v))
        ∂gffMeasure m hm| ≤ ((d₀ : ℝ) * S) ^ k := by
  let col : Fin (2 * k) → Fin M := colOfDeg (fun _ : Fin M => d₀) (by simp [hMd])
  let normK : Fin M → Fin M → ℝ := fun u v =>
    (∫ p : α × α, |gffModeCov m N (a u p.1) (a v p.2)| ^ d₀ ∂((ν u).prod (ν v))) ^ ((1 : ℝ) / (d₀ : ℝ))
  let K : Fin (2 * k) → Fin (2 * k) → ℝ := fun p₁ p₂ => if col p₁ ≠ col p₂ then normK (col p₁) (col p₂) else 0
  have hK_nn : ∀ p₁ p₂, 0 ≤ K p₁ p₂ := fun p₁ p₂ => by
    dsimp only [K]; split_ifs
    · exact Real.rpow_nonneg (integral_nonneg fun p => pow_nonneg (abs_nonneg _) d₀) _
    · exact le_rfl
  have hK_row : ∀ p₁ : Fin (2 * k), ∑ p₂ : Fin (2 * k), K p₁ p₂ ≤ (d₀ : ℝ) * S := fun p₁ => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := col) (fun _ _ => Finset.mem_univ _),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (col p₁))]
    have hdiag : ∑ p₂ ∈ Finset.univ.filter (fun p => col p = col p₁), K p₁ p₂ = 0 :=
      Finset.sum_eq_zero fun p₂ hp₂ => by simp [K, (Finset.mem_filter.mp hp₂).2]
    rw [hdiag, zero_add]
    have hterm : ∀ v ∈ Finset.univ.erase (col p₁),
        ∑ p₂ ∈ Finset.univ.filter (fun p => col p = v), K p₁ p₂ = (d₀ : ℝ) * normK (col p₁) v := fun v hv => by
      have hne : col p₁ ≠ v := (Finset.ne_of_mem_erase hv).symm
      have hcongr : ∀ p₂ ∈ Finset.univ.filter (fun p => col p = v), K p₁ p₂ = normK (col p₁) v := fun p₂ hp₂ => by
        dsimp only [K]; rw [(Finset.mem_filter.mp hp₂).2, if_pos hne]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      exact congrArg (· * _) (by exact_mod_cast halfEdgeDeg_colOfDeg (fun _ => d₀) (by simp [hMd]) v)
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow (col p₁)) (Nat.cast_nonneg d₀)
  have hmatch_eq : ∑ σ ∈ noSelfLoopFPF col, matchingWeight (fun p₁ p₂ => normK (col p₁) (col p₂)) σ =
      ∑ σ ∈ noSelfLoopFPF col, matchingWeight K σ :=
    Finset.sum_congr rfl fun σ hσ => Finset.prod_congr rfl fun i _ => by simp [K, ((Finset.mem_filter.mp hσ).2 i).symm]
  have hsub : ∑ σ ∈ noSelfLoopFPF col, matchingWeight K σ ≤ ∑ σ : FPFInvolution k, matchingWeight K σ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun σ _ _ => matchingWeight_nonneg hK_nn σ
  exact (abs_integral_prod_smeared_wickPoly_le_hafnian m hm N M d₀ k hd₀ hMd ν a ha_meas ha_bdd).trans
    (hmatch_eq ▸ hsub.trans (hafnian_le_rowSum_pow hK_nn (by positivity) hK_row))

end

end EverythingIsALie.Bridge.Phi42D
