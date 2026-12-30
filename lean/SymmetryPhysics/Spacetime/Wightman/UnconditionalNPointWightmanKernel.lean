/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanCutoff

/-!
# Forward-Tube Laplace Schwartz Kernel and Uniform Seminorm Bounds

Constructs the cutoff Laplace Schwartz kernel `laplaceSchwartz m z hz : SchwartzConfig m` for
every `z ∈ ForwardTube m` and proves explicit polynomial-in-`‖z‖`, polynomial-in-`(margin Im z)⁻¹`
Schwartz seminorm bounds:

1. **Cone Margin & Real-Linear Phase (`coneMargin`, `configConeMargin`, `phaseCLM`):**
   Exact operator norm and pointwise bounds for `p ↦ I * ∑ k, p_k · z_k`, plus iterated Fréchet
   derivative bounds for `p ↦ exp(L p)` (`norm_iteratedFDeriv_cexp_comp_CLM`).
2. **Cutoff Laplace Schwartz Kernel (`laplaceSchwartz`, `laplaceSchwartzAdaptive`,
   `seminorm_laplaceSchwartzAdaptive_le`):** For every `z ∈ ForwardTube m`,
   `p ↦ coneCutoffScale m (adaptiveBuffer z) p * exp(i ∑ p_k · z_k)` belongs to
   `SchwartzConfig m` with a pure exponential-free polynomial seminorm bound
   `C * (1 + ‖z‖)^P * (1 + (configConeMargin z)⁻¹)^Q`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal

noncomputable section

/-- Forward-cone margin `c(y) = y₀ - √(y₁² + y₂² + y₃²)` (strictly positive on `ForwardCone`). -/
def coneMargin (y : Momentum) : ℝ := y 0 - Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)

/-- Minimum forward-cone margin across the `m` imaginary parts of `z : Fin m → (Fin 4 → ℂ)`. -/
def configConeMargin {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) : ℝ :=
  if hm : m = 0 then 1
  else Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩ (fun k => coneMargin (imVec (z k)))

lemma coneMargin_pos {y : Momentum} (hy : y ∈ Spacetime.WightmanTube.ForwardCone) : 0 < coneMargin y :=
  (minkowski_im_pos_of_forwardCone_closedForwardCone (p := 0) ⟨le_rfl, by simp [minkowskiQuad]⟩ hy).1

lemma configConeMargin_pos {m : ℕ} {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) : 0 < configConeMargin z := by
  unfold configConeMargin; split_ifs with hm
  · exact zero_lt_one
  · exact (Finset.lt_inf'_iff _).mpr fun k _ => coneMargin_pos (hz k)

lemma configConeMargin_le {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) (k : Fin m) :
    configConeMargin z ≤ coneMargin (imVec (z k)) := by
  unfold configConeMargin; rw [dif_neg (Fin.pos k).ne']
  exact Finset.inf'_le _ (Finset.mem_univ k)

/-- Real-linear phase map `p ↦ I * ∑ k, minkowskiBilinC (ofRealVec (p k)) (z k)`. -/
def phaseCLM {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) : (Fin m → Momentum) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (z k)
      map_add' := fun p q => by
        rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
        exact Finset.sum_congr rfl fun k _ => by simp [minkowskiBilinC, ofRealVec]; ring
      map_smul' := fun r p => by
        simp only [RingHom.id_apply, Complex.real_smul]
        rw [← mul_assoc, mul_comm (r : ℂ) I, mul_assoc]; congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [minkowskiBilinC, ofRealVec, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring }

lemma phaseCLM_apply {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) (p : Fin m → Momentum) :
    phaseCLM z p = I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k)) (z k) := rfl

lemma phaseCLM_add {m : ℕ} (z w : Fin m → (Fin 4 → ℂ)) (p : Fin m → Momentum) :
    phaseCLM (z + w) p = phaseCLM z p + phaseCLM w p := by
  simp only [phaseCLM_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ => by simp [minkowskiBilinC, ofRealVec]; ring

lemma phaseCLM_smul_left {m : ℕ} (c : ℂ) (z : Fin m → (Fin 4 → ℂ)) (p : Fin m → Momentum) :
    phaseCLM (c • z) p = c * phaseCLM z p := by
  simp only [phaseCLM_apply]
  rw [← mul_assoc, mul_comm c I, mul_assoc]; congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [minkowskiBilinC, ofRealVec, Pi.smul_apply, smul_eq_mul]; ring

lemma norm_phaseCLM_apply_le {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) (p : Fin m → Momentum) :
    ‖phaseCLM z p‖ ≤ 4 * (∑ k : Fin m, ‖p k‖) * ‖z‖ := by
  rw [phaseCLM_apply, norm_mul, Complex.norm_I, one_mul, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hzk (μ : Fin 4) : ‖z k μ‖ ≤ ‖z‖ := (norm_le_pi_norm (z k) μ).trans (norm_le_pi_norm z k)
  have hpk (μ : Fin 4) : ‖(p k μ : ℂ)‖ ≤ ‖p k‖ := by rw [Complex.norm_real]; exact norm_le_pi_norm (p k) μ
  have htri : ‖minkowskiBilinC (ofRealVec (p k)) (z k)‖ ≤
      ‖(p k 0 : ℂ) * z k 0‖ + ‖(p k 1 : ℂ) * z k 1‖ +
      ‖(p k 2 : ℂ) * z k 2‖ + ‖(p k 3 : ℂ) * z k 3‖ := by
    unfold minkowskiBilinC ofRealVec
    linarith [norm_sub_le ((p k 0 : ℂ) * z k 0 - (p k 1 : ℂ) * z k 1 - (p k 2 : ℂ) * z k 2) ((p k 3 : ℂ) * z k 3),
      norm_sub_le ((p k 0 : ℂ) * z k 0 - (p k 1 : ℂ) * z k 1) ((p k 2 : ℂ) * z k 2),
      norm_sub_le ((p k 0 : ℂ) * z k 0) ((p k 1 : ℂ) * z k 1)]
  refine htri.trans ?_
  simp only [norm_mul]
  linarith [mul_le_mul (hpk 0) (hzk 0) (norm_nonneg _) (norm_nonneg _),
    mul_le_mul (hpk 1) (hzk 1) (norm_nonneg _) (norm_nonneg _),
    mul_le_mul (hpk 2) (hzk 2) (norm_nonneg _) (norm_nonneg _),
    mul_le_mul (hpk 3) (hzk 3) (norm_nonneg _) (norm_nonneg _)]

lemma opNorm_phaseCLM_le {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) :
    ‖phaseCLM z‖ ≤ 4 * (m : ℝ) * ‖z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  have hsum : ∑ k : Fin m, ‖p k‖ ≤ (m : ℝ) * ‖p‖ :=
    (Finset.sum_le_sum fun k _ => norm_le_pi_norm p k).trans_eq (by simp)
  calc ‖phaseCLM z p‖ ≤ 4 * (∑ k : Fin m, ‖p k‖) * ‖z‖ := norm_phaseCLM_apply_le z p
    _ ≤ 4 * ((m : ℝ) * ‖p‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num)) (norm_nonneg _)
    _ = 4 * (m : ℝ) * ‖z‖ * ‖p‖ := by ring

lemma contDiff_cexp_real : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
  ((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp)).restrict_scalars ℝ

lemma norm_iteratedFDeriv_cexp_comp_CLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => Complex.exp (L y)) x‖ ≤ ‖L‖ ^ n * ‖Complex.exp (L x)‖ := by
  have hexp_diff : ContDiff ℝ (⊤ : ℕ∞) Complex.exp := contDiff_cexp_real
  have hiter : ∀ k (w : ℂ), ‖iteratedFDeriv ℝ k Complex.exp w‖ ≤ ‖Complex.exp w‖ := by
    intro k; induction k with
    | zero => intro w; simp [norm_iteratedFDeriv_zero]
    | succ k ih =>
      intro w
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
      have hfd : fderiv ℝ Complex.exp = fun u : ℂ => ContinuousLinearMap.mul ℝ ℂ (Complex.exp u) := by
        funext u
        have h1 : HasFDerivAt Complex.exp
            ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp u)).restrictScalars ℝ) u :=
          (Complex.hasDerivAt_exp u).hasFDerivAt.restrictScalars ℝ
        have h2 : (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp u)).restrictScalars ℝ =
            ContinuousLinearMap.mul ℝ ℂ (Complex.exp u) := by
          ext v; simp [mul_comm]
        rw [h2] at h1
        exact h1.fderiv
      have hiter_eq : iteratedFDeriv ℝ k (fderiv ℝ Complex.exp) w =
          (ContinuousLinearMap.mul ℝ ℂ).compContinuousMultilinearMap
            (iteratedFDeriv ℝ k Complex.exp w) := by
        rw [hfd]
        exact (ContinuousLinearMap.mul ℝ ℂ).iteratedFDeriv_comp_left
          (f := Complex.exp) (n := (k : ℕ∞))
          (hexp_diff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) (by rfl)
      rw [hiter_eq]
      have hΦ_le : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun v => ?_
        change ‖c * v‖ ≤ ‖c‖ * ‖v‖; rw [norm_mul]
      refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
      exact (mul_le_mul_of_nonneg_right hΦ_le (norm_nonneg _)).trans (by rw [one_mul]; exact ih w)
  rw [show (fun y => Complex.exp (L y)) = Complex.exp ∘ L from rfl,
    L.iteratedFDeriv_comp_right (n := (n : ℕ∞))
      (hexp_diff.of_le (WithTop.coe_le_coe.mpr le_top)) x (by rfl)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact mul_le_mul_of_nonneg_left (hiter n (L x)) (pow_nonneg (norm_nonneg L) n)

lemma norm_cexp_phaseCLM_of_coneCutoff_ne_zero {m : ℕ} {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) {p : Fin m → Momentum}
    (hp : coneCutoff m p ≠ 0) :
    ‖Complex.exp (phaseCLM z p)‖ ≤
      Real.exp (6 * (m : ℝ) * ‖z‖) * Real.exp (-(configConeMargin z) * ∑ k : Fin m, ‖p k‖) := by
  have hall : ∀ k : Fin m, coneCutoff1 1 (p k) ≠ 0 := fun k hk => hp (by
    unfold coneCutoff coneCutoffScale
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, Complex.ofReal_zero]))
  rw [phaseCLM_apply, norm_exp_I_sum_minkowskiBilinC_eq, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hterm (k : Fin m) :
      configConeMargin z * ‖p k‖ - 6 * ‖z‖ ≤ minkowskiBilin (p k) (imVec (z k)) := by
    have h1 := minkowskiBilin_ge_of_coneCutoff1_ne_zero zero_lt_one (hall k) (hz k)
    have hδ_le : configConeMargin z ≤ coneMargin (imVec (z k)) := by
      have hm : m ≠ 0 := (Fin.pos k).ne'
      unfold configConeMargin; rw [dif_neg hm]; exact Finset.inf'_le _ (Finset.mem_univ k)
    have hy0_le : imVec (z k) 0 ≤ ‖z‖ := by
      have h := (Complex.abs_im_le_norm (z k 0)).trans ((norm_le_pi_norm (z k) 0).trans (norm_le_pi_norm z k))
      exact (le_abs_self _).trans h
    have hc_le : coneMargin (imVec (z k)) ≤ imVec (z k) 0 := by
      unfold coneMargin; linarith [Real.sqrt_nonneg (imVec (z k) 1 ^ 2 + imVec (z k) 2 ^ 2 + imVec (z k) 3 ^ 2)]
    have hmul : configConeMargin z * ‖p k‖ ≤ coneMargin (imVec (z k)) * ‖p k‖ :=
      mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _)
    change coneMargin (imVec (z k)) * ‖p k‖ - (coneMargin (imVec (z k)) + imVec (z k) 0) * (3 * 1) ≤ _ at h1
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm k
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- For `z ∈ ForwardTube m`, the cutoff Laplace kernel `p ↦ coneCutoff m p * exp(i ∑ p_k · z_k)`
as an element of `SchwartzConfig m`. -/
def laplaceSchwartz (m : ℕ) (z : Fin m → (Fin 4 → ℂ))
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) : SchwartzConfig m where
  toFun := fun p => coneCutoff m p * Complex.exp (phaseCLM z p)
  smooth' := (hasTemperateGrowth_coneCutoff m).1.mul (contDiff_cexp_real.comp (phaseCLM z).contDiff)
  decay' := fun K N => by
    have hcut := hasTemperateGrowth_coneCutoff m
    obtain ⟨k_c, C_c, hC_c_nn, hC_c⟩ := hcut.norm_iteratedFDeriv_le_uniform N
    set δ := configConeMargin z; have hδ : 0 < δ := configConeMargin_pos hz
    let M : ℝ := Real.exp (6 * (m : ℝ) * ‖z‖) *
      ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * C_c * (4 * (m : ℝ) * ‖z‖) ^ (N - i) *
        ((Nat.factorial (K + k_c) : ℝ) * Real.exp δ / δ ^ (K + k_c))
    refine ⟨M, fun p => ?_⟩
    by_cases hsupp : p ∈ tsupport (coneCutoff m)
    · have hnorm_exp : ‖Complex.exp (phaseCLM z p)‖ ≤
          Real.exp (6 * (m : ℝ) * ‖z‖) * Real.exp (-δ * ∑ k : Fin m, ‖p k‖) := by
        have hclosed : IsClosed { q : Fin m → Momentum |
            ‖Complex.exp (phaseCLM z q)‖ ≤ Real.exp (6 * (m : ℝ) * ‖z‖) * Real.exp (-δ * ∑ k : Fin m, ‖q k‖) } :=
          isClosed_le (continuous_norm.comp (Complex.continuous_exp.comp (phaseCLM z).continuous)) (by fun_prop)
        exact closure_minimal (fun q hq => norm_cexp_phaseCLM_of_coneCutoff_ne_zero hz hq) hclosed hsupp
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hcut.1
        (contDiff_cexp_real.comp (phaseCLM z).contDiff) p (n := N) (WithTop.coe_le_coe.mpr le_top)
      have hS_nn : 0 ≤ ∑ k : Fin m, ‖p k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hp_le_S : ‖p‖ ≤ ∑ k : Fin m, ‖p k‖ :=
        (pi_norm_le_iff_of_nonneg hS_nn).mpr fun k =>
          Finset.single_le_sum (fun j _ => norm_nonneg (p j)) (Finset.mem_univ k)
      have hpoly : ‖p‖ ^ K * (1 + ‖p‖) ^ k_c * Real.exp (-δ * ∑ k : Fin m, ‖p k‖) ≤
          (Nat.factorial (K + k_c) : ℝ) * Real.exp δ / δ ^ (K + k_c) := by
        calc ‖p‖ ^ K * (1 + ‖p‖) ^ k_c * Real.exp (-δ * ∑ k : Fin m, ‖p k‖)
            ≤ (1 + ∑ k : Fin m, ‖p k‖) ^ K * (1 + ∑ k : Fin m, ‖p k‖) ^ k_c * Real.exp (-δ * ∑ k : Fin m, ‖p k‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul
                (pow_le_pow_left₀ (norm_nonneg p) (by linarith) K)
                (pow_le_pow_left₀ (by positivity) (by linarith) k_c) (by positivity) (by positivity))
                (Real.exp_pos _).le
          _ = (1 + ∑ k : Fin m, ‖p k‖) ^ (K + k_c) * Real.exp (-δ * ∑ k : Fin m, ‖p k‖) := by rw [pow_add]
          _ ≤ _ := poly_mul_exp_neg_le hδ hS_nn (K + k_c)
      calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ N (fun q => coneCutoff m q * Complex.exp (phaseCLM z q)) p‖
          ≤ ‖p‖ ^ K * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (coneCutoff m) p‖ *
              ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM z q)) p‖ :=
            mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) K)
        _ = ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
              (‖p‖ ^ K * ‖iteratedFDeriv ℝ i (coneCutoff m) p‖ *
                ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM z q)) p‖) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ Real.exp (6 * (m : ℝ) * ‖z‖) * ∑ i ∈ Finset.range (N + 1),
              (N.choose i : ℝ) * C_c * (4 * (m : ℝ) * ‖z‖) ^ (N - i) *
                ((Nat.factorial (K + k_c) : ℝ) * Real.exp δ / δ ^ (K + k_c)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have h1 := hC_c i hi_le p
            have h2 := (norm_iteratedFDeriv_cexp_comp_CLM (phaseCLM z) (N - i) p).trans
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (opNorm_phaseCLM_le z) (N - i))
                hnorm_exp (norm_nonneg _) (by positivity))
            have hstep : ‖p‖ ^ K * ‖iteratedFDeriv ℝ i (coneCutoff m) p‖ *
                ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM z q)) p‖ ≤
                Real.exp (6 * (m : ℝ) * ‖z‖) * C_c * (4 * (m : ℝ) * ‖z‖) ^ (N - i) *
                  (‖p‖ ^ K * (1 + ‖p‖) ^ k_c * Real.exp (-δ * ∑ k : Fin m, ‖p k‖)) := by
              calc _ ≤ ‖p‖ ^ K * (C_c * (1 + ‖p‖) ^ k_c) *
                    ((4 * (m : ℝ) * ‖z‖) ^ (N - i) * (Real.exp (6 * (m : ℝ) * ‖z‖) * Real.exp (-δ * ∑ k : Fin m, ‖p k‖))) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg p) K)) h2
                      (norm_nonneg _) (by positivity)
                _ = _ := by ring
            calc (N.choose i : ℝ) * (‖p‖ ^ K * ‖iteratedFDeriv ℝ i (coneCutoff m) p‖ *
                    ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM z q)) p‖)
                ≤ (N.choose i : ℝ) * (Real.exp (6 * (m : ℝ) * ‖z‖) * C_c * (4 * (m : ℝ) * ‖z‖) ^ (N - i) *
                    ((Nat.factorial (K + k_c) : ℝ) * Real.exp δ / δ ^ (K + k_c))) :=
                  mul_le_mul_of_nonneg_left (hstep.trans (mul_le_mul_of_nonneg_left hpoly (by positivity)))
                    (Nat.cast_nonneg _)
              _ = _ := by ring
    · have hopen : IsOpen (tsupport (coneCutoff m))ᶜ := isClosed_closure.isOpen_compl
      have hev : (fun q => coneCutoff m q * Complex.exp (phaseCLM z q)) =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) :=
        Filter.eventually_of_mem (hopen.mem_nhds hsupp) fun q hq => by
          have h0 : coneCutoff m q = 0 := by by_contra hne; exact hq (subset_closure hne)
          change coneCutoff m q * Complex.exp (phaseCLM z q) = 0; rw [h0, zero_mul]
      rw [(hev.iteratedFDeriv ℝ N).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => by positivity)

lemma laplaceSchwartz_apply {m : ℕ} (z : Fin m → (Fin 4 → ℂ))
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) (p : Fin m → Momentum) :
    laplaceSchwartz m z hz p = coneCutoff m p * Complex.exp (phaseCLM z p) := rfl

/-- Pure exponential-free polynomial bound: for `δ > 0`, `S ≥ 0`, and `K : ℕ`,
`(1 + S)^K * exp (-δ * S) ≤ 2^K * (K! + 1) * (1 + δ⁻¹)^K`. -/
lemma poly_mul_exp_neg_le_poly {δ S : ℝ} (hδ : 0 < δ) (hS : 0 ≤ S) (K : ℕ) :
    (1 + S) ^ K * Real.exp (-δ * S) ≤ (2 : ℝ) ^ K * ((Nat.factorial K : ℝ) + 1) * (1 + δ⁻¹) ^ K := by
  have h1S : (1 + S) ^ K ≤ (2 : ℝ) ^ K * (1 + S ^ K) := by
    rcases le_total 1 S with h | h
    · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + S ≤ 2 * S) K
      rw [mul_pow] at this; nlinarith [pow_nonneg hS K, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) K]
    · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + S ≤ 2) K
      nlinarith [pow_nonneg hS K, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) K]
  have hexp_le1 : Real.exp (-δ * S) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpow_exp : S ^ K * Real.exp (-δ * S) ≤ (Nat.factorial K : ℝ) * (δ⁻¹) ^ K := by
    have hsum := Real.pow_div_factorial_le_exp (δ * S) (mul_nonneg hδ.le hS) K
    have hfac_pos : (0 : ℝ) < (Nat.factorial K : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
    have h1 : (δ * S) ^ K ≤ (Nat.factorial K : ℝ) * Real.exp (δ * S) :=
      ((div_le_iff₀ hfac_pos).mp hsum).trans_eq (mul_comm _ _)
    rw [mul_pow] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-δ * S)).le
    have hcancel : Real.exp (δ * S) * Real.exp (-δ * S) = 1 := by rw [← Real.exp_add]; simp
    rw [mul_assoc (Nat.factorial K : ℝ), hcancel, mul_one] at hmul
    have h2 := mul_le_mul_of_nonneg_left hmul (pow_pos (inv_pos.mpr hδ) K).le
    have hinv_cancel : (δ⁻¹) ^ K * (δ ^ K * S ^ K * Real.exp (-δ * S)) = S ^ K * Real.exp (-δ * S) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul]
    rw [hinv_cancel] at h2; exact h2.trans_eq (by ring)
  have h1le : (1 : ℝ) ≤ (1 + δ⁻¹) ^ K := one_le_pow₀ (by linarith [inv_pos.mpr hδ])
  have hinv_le : (δ⁻¹) ^ K ≤ (1 + δ⁻¹) ^ K := pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) (by linarith) K
  calc (1 + S) ^ K * Real.exp (-δ * S)
      ≤ (2 : ℝ) ^ K * (1 + S ^ K) * Real.exp (-δ * S) := mul_le_mul_of_nonneg_right h1S (Real.exp_pos _).le
    _ = (2 : ℝ) ^ K * (Real.exp (-δ * S) + S ^ K * Real.exp (-δ * S)) := by ring
    _ ≤ (2 : ℝ) ^ K * (1 + (Nat.factorial K : ℝ) * (δ⁻¹) ^ K) :=
        mul_le_mul_of_nonneg_left (add_le_add hexp_le1 hpow_exp) (by positivity)
    _ ≤ (2 : ℝ) ^ K * ((1 + δ⁻¹) ^ K + (Nat.factorial K : ℝ) * (1 + δ⁻¹) ^ K) :=
        mul_le_mul_of_nonneg_left (add_le_add h1le (mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg _))) (by positivity)
    _ = (2 : ℝ) ^ K * ((Nat.factorial K : ℝ) + 1) * (1 + δ⁻¹) ^ K := by ring

/-- Adaptive buffer width `δ_z = (1 + ∑ k, ‖imVec (z k)‖)⁻¹` for exponential-free polynomial
bounds on `ForwardTube m`. -/
def adaptiveBuffer {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) : ℝ :=
  (1 + ∑ k : Fin m, ‖imVec (z k)‖)⁻¹

lemma adaptiveBuffer_pos {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) : 0 < adaptiveBuffer z :=
  inv_pos.mpr (by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => norm_nonneg (imVec (z k))])

lemma coneCutoffScale_eq_comp_smul {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (p : Fin m → Momentum) :
    coneCutoffScale m δ p = coneCutoff m (δ⁻¹ • p) := by
  unfold coneCutoff coneCutoffScale
  refine Finset.prod_congr rfl fun k _ => ?_
  congr 1; unfold coneCutoff1; congr 1
  have hsq : Real.sqrt (1 ^ 2 + (δ⁻¹ * p k 1) ^ 2 + (δ⁻¹ * p k 2) ^ 2 + (δ⁻¹ * p k 3) ^ 2) =
      Real.sqrt (δ ^ 2 + p k 1 ^ 2 + p k 2 ^ 2 + p k 3 ^ 2) / δ := by
    have h1 : 1 ^ 2 + (δ⁻¹ * p k 1) ^ 2 + (δ⁻¹ * p k 2) ^ 2 + (δ⁻¹ * p k 3) ^ 2 =
        (δ ^ 2 + p k 1 ^ 2 + p k 2 ^ 2 + p k 3 ^ 2) * (δ⁻¹) ^ 2 := by field_simp [hδ.ne']
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hδ.le), div_eq_mul_inv]
  simp only [Pi.smul_apply, smul_eq_mul, div_one]
  rw [hsq, sub_div, ← div_eq_inv_mul]

private lemma norm_cexp_phaseCLM_of_adaptive_ne_zero {m : ℕ} {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) {p : Fin m → Momentum}
    (hp : coneCutoffScale m (adaptiveBuffer z) p ≠ 0) :
    ‖Complex.exp (phaseCLM z p)‖ ≤
      Real.exp 6 * Real.exp (-(configConeMargin z) * ∑ k : Fin m, ‖p k‖) := by
  set d := adaptiveBuffer z; have hd : 0 < d := adaptiveBuffer_pos z
  have hall : ∀ k : Fin m, coneCutoff1 d (p k) ≠ 0 := fun k hk => hp (by
    unfold coneCutoffScale; exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, Complex.ofReal_zero]))
  rw [phaseCLM_apply, norm_exp_I_sum_minkowskiBilinC_eq, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsum_bd : configConeMargin z * ∑ k : Fin m, ‖p k‖ - 6 * d * ∑ k : Fin m, ‖imVec (z k)‖ ≤
      ∑ k : Fin m, minkowskiBilin (p k) (imVec (z k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := minkowskiBilin_ge_of_coneCutoff1_ne_zero hd (hall k) (hz k)
    have h3 := mul_le_mul_of_nonneg_right (configConeMargin_le z k) (norm_nonneg (p k))
    have h0 : imVec (z k) 0 ≤ ‖imVec (z k)‖ := (le_abs_self _).trans (norm_le_pi_norm (imVec (z k)) 0)
    unfold coneMargin at h3
    dsimp only at h1
    nlinarith [Real.sqrt_nonneg (imVec (z k) 1 ^ 2 + imVec (z k) 2 ^ 2 + imVec (z k) 3 ^ 2), h0, hd]
  have hd_sum : d * ∑ k : Fin m, ‖imVec (z k)‖ ≤ 1 := by
    have hpos : 0 < 1 + ∑ k : Fin m, ‖imVec (z k)‖ :=
      by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => norm_nonneg (imVec (z k))]
    change (1 + ∑ k : Fin m, ‖imVec (z k)‖)⁻¹ * ∑ k : Fin m, ‖imVec (z k)‖ ≤ 1
    rw [← div_eq_inv_mul, div_le_one hpos]; linarith
  linarith

/-- Adaptive-buffer cutoff Laplace Schwartz kernel
`p ↦ coneCutoffScale m (adaptiveBuffer z) p * exp (phaseCLM z p)` for `z ∈ ForwardTube m`. -/
def laplaceSchwartzAdaptive (m : ℕ) (z : Fin m → (Fin 4 → ℂ))
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) : SchwartzConfig m := by
  set d := adaptiveBuffer z; have hd : 0 < d := adaptiveBuffer_pos z
  have hcut := hasTemperateGrowth_coneCutoffScale (m := m) hd
  refine ⟨fun p => coneCutoffScale m d p * Complex.exp (phaseCLM z p),
    hcut.1.mul (contDiff_cexp_real.comp (phaseCLM z).contDiff), fun K N => ?_⟩
  obtain ⟨k_c, C_c, hC_c_nn, hC_c⟩ := hcut.norm_iteratedFDeriv_le_uniform N
  set δ := configConeMargin z; have hδ : 0 < δ := configConeMargin_pos hz
  refine ⟨Real.exp 6 * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * C_c * (4 * (m : ℝ) * ‖z‖) ^ (N - i) *
      ((2 : ℝ) ^ (K + k_c) * ((Nat.factorial (K + k_c) : ℝ) + 1) * (1 + δ⁻¹) ^ (K + k_c)), fun p => ?_⟩
  by_cases hsupp : p ∈ tsupport (coneCutoffScale m d)
  · have hnorm_exp : ‖Complex.exp (phaseCLM z p)‖ ≤ Real.exp 6 * Real.exp (-δ * ∑ k : Fin m, ‖p k‖) :=
      closure_minimal (fun q hq => norm_cexp_phaseCLM_of_adaptive_ne_zero hz hq)
        (isClosed_le (continuous_norm.comp (Complex.continuous_exp.comp (phaseCLM z).continuous)) (by fun_prop)) hsupp
    have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hcut.1
      (contDiff_cexp_real.comp (phaseCLM z).contDiff) p (n := N) (WithTop.coe_le_coe.mpr le_top)
    have hS_nn : 0 ≤ ∑ k : Fin m, ‖p k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hp_le_S : ‖p‖ ≤ ∑ k : Fin m, ‖p k‖ :=
      (pi_norm_le_iff_of_nonneg hS_nn).mpr fun k => Finset.single_le_sum (fun j _ => norm_nonneg (p j)) (Finset.mem_univ k)
    have hpoly : ‖p‖ ^ K * (1 + ‖p‖) ^ k_c * Real.exp (-δ * ∑ k : Fin m, ‖p k‖) ≤
        (2 : ℝ) ^ (K + k_c) * ((Nat.factorial (K + k_c) : ℝ) + 1) * (1 + δ⁻¹) ^ (K + k_c) := by
      refine le_trans ?_ (poly_mul_exp_neg_le_poly hδ hS_nn (K + k_c)); rw [pow_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg p) (by linarith) K)
        (pow_le_pow_left₀ (by positivity) (by linarith) k_c) (by positivity) (by positivity)) (Real.exp_pos _).le
    calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ N (fun q => coneCutoffScale m d q * Complex.exp (phaseCLM z q)) p‖
        ≤ ‖p‖ ^ K * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (coneCutoffScale m d) p‖ *
            ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM z q)) p‖ :=
          mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) K)
      _ = ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
            (‖p‖ ^ K * ‖iteratedFDeriv ℝ i (coneCutoffScale m d) p‖ *
              ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM z q)) p‖) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi => ?_
          have h1 := hC_c i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) p
          have h2 := (norm_iteratedFDeriv_cexp_comp_CLM (phaseCLM z) (N - i) p).trans
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (opNorm_phaseCLM_le z) (N - i))
              hnorm_exp (norm_nonneg _) (by positivity))
          have hstep : ‖p‖ ^ K * ‖iteratedFDeriv ℝ i (coneCutoffScale m d) p‖ *
              ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM z q)) p‖ ≤
              Real.exp 6 * C_c * (4 * (m : ℝ) * ‖z‖) ^ (N - i) *
                (‖p‖ ^ K * (1 + ‖p‖) ^ k_c * Real.exp (-δ * ∑ k : Fin m, ‖p k‖)) :=
            (mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg p) K)) h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
          exact (mul_le_mul_of_nonneg_left (hstep.trans (mul_le_mul_of_nonneg_left hpoly (by positivity)))
            (Nat.cast_nonneg _)).trans_eq (by ring)
  · have hopen : IsOpen (tsupport (coneCutoffScale m d))ᶜ := isClosed_closure.isOpen_compl
    have hev : (fun q => coneCutoffScale m d q * Complex.exp (phaseCLM z q)) =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hsupp) fun q hq => by
        have h0 : coneCutoffScale m d q = 0 := by by_contra hne; exact hq (subset_closure hne)
        change coneCutoffScale m d q * Complex.exp (phaseCLM z q) = 0; rw [h0, zero_mul]
    rw [(hev.iteratedFDeriv ℝ N).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => by positivity)

lemma laplaceSchwartzAdaptive_apply {m : ℕ} (z : Fin m → (Fin 4 → ℂ))
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) (p : Fin m → Momentum) :
    laplaceSchwartzAdaptive m z hz p = coneCutoffScale m (adaptiveBuffer z) p * Complex.exp (phaseCLM z p) := rfl

/-- **Exponential-Free Polynomial Seminorm Bound on `laplaceSchwartzAdaptive m z hz`:**
For every `m, K, N : ℕ`, there exist `C ≥ 0` and exponents `P, Q : ℕ` (independent of `z`) such
that for ALL `z ∈ ForwardTube m`,
`SchwartzMap.seminorm ℂ K N (laplaceSchwartzAdaptive m z hz) ≤ C * (1 + ‖z‖)^P * (1 + (configConeMargin z)⁻¹)^Q`. -/
theorem seminorm_laplaceSchwartzAdaptive_le (m K N : ℕ) :
    ∃ (C : ℝ) (P Q : ℕ), 0 ≤ C ∧
      ∀ (z : Fin m → (Fin 4 → ℂ)) (hz : z ∈ Spacetime.WightmanTube.ForwardTube m),
        SchwartzMap.seminorm ℂ K N (laplaceSchwartzAdaptive m z hz) ≤
          C * (1 + ‖z‖) ^ P * (1 + (configConeMargin z)⁻¹) ^ Q := by
  have hcut := hasTemperateGrowth_coneCutoff m
  obtain ⟨k_c, C_c, hC_c_nn, hC_c⟩ := hcut.norm_iteratedFDeriv_le_uniform N
  let A_const : ℝ := Real.exp 6 * ((2 : ℝ) ^ (K + k_c) * ((Nat.factorial (K + k_c) : ℝ) + 1))
  let C : ℝ := A_const * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * C_c *
    ((m : ℝ) + 1) ^ (i + k_c) * (4 * (m : ℝ) + 1) ^ (N - i)
  refine ⟨C, N + k_c, K + k_c, mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity), fun z hz => ?_⟩
  set d := adaptiveBuffer z; have hd : 0 < d := adaptiveBuffer_pos z
  set δ := configConeMargin z; have hδ : 0 < δ := configConeMargin_pos hz
  have hd_inv_eq : d⁻¹ = 1 + ∑ k : Fin m, ‖imVec (z k)‖ := inv_inv _
  have hd_inv_le : d⁻¹ ≤ ((m : ℝ) + 1) * (1 + ‖z‖) := by
    have hsum : ∑ k : Fin m, ‖imVec (z k)‖ ≤ (m : ℝ) * ‖z‖ :=
      (Finset.sum_le_sum fun k _ => (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun μ =>
        (Complex.abs_im_le_norm (z k μ)).trans ((norm_le_pi_norm (z k) μ).trans (norm_le_pi_norm z k))).trans_eq (by simp)
    rw [hd_inv_eq]; nlinarith [norm_nonneg z]
  have hd_inv_ge1 : (1 : ℝ) ≤ d⁻¹ := by
    rw [hd_inv_eq]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => norm_nonneg (imVec (z k))]
  refine SchwartzMap.seminorm_le_bound ℂ K N _ (by positivity) fun p => ?_
  by_cases hsupp : p ∈ tsupport (coneCutoffScale m d)
  · have hnorm_exp : ‖Complex.exp (phaseCLM z p)‖ ≤ Real.exp 6 * Real.exp (-δ * ∑ k : Fin m, ‖p k‖) :=
      closure_minimal (fun q hq => norm_cexp_phaseCLM_of_adaptive_ne_zero hz hq)
        (isClosed_le (continuous_norm.comp (Complex.continuous_exp.comp (phaseCLM z).continuous)) (by fun_prop)) hsupp
    have hcut_deriv (i : ℕ) (hi : i ≤ N) :
        ‖iteratedFDeriv ℝ i (coneCutoffScale m d) p‖ ≤
          C_c * ((m : ℝ) + 1) ^ (i + k_c) * (1 + ‖z‖) ^ (i + k_c) * (1 + ‖p‖) ^ k_c := by
      let S_d : (Fin m → Momentum) →L[ℝ] (Fin m → Momentum) := d⁻¹ • ContinuousLinearMap.id ℝ _
      have hS_eq : coneCutoffScale m d = coneCutoff m ∘ S_d := funext fun q => coneCutoffScale_eq_comp_smul hd q
      have hS_norm : ‖S_d‖ ≤ d⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hd.le) fun q => by
        change ‖d⁻¹ • q‖ ≤ d⁻¹ * ‖q‖; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
      rw [hS_eq, S_d.iteratedFDeriv_comp_right (n := (i : ℕ∞)) (hcut.1.of_le (WithTop.coe_le_coe.mpr le_top)) p (by rfl)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hSp : 1 + ‖S_d p‖ ≤ d⁻¹ * (1 + ‖p‖) := by
        have : ‖S_d p‖ ≤ d⁻¹ * ‖p‖ := by
          change ‖d⁻¹ • p‖ ≤ d⁻¹ * ‖p‖; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
        nlinarith [hd_inv_ge1]
      have h2 : (1 + ‖S_d p‖) ^ k_c ≤ (d⁻¹) ^ k_c * (1 + ‖p‖) ^ k_c :=
        (pow_le_pow_left₀ (by positivity) hSp k_c).trans_eq (mul_pow _ _ _)
      have h3 : (d⁻¹) ^ (i + k_c) ≤ ((m : ℝ) + 1) ^ (i + k_c) * (1 + ‖z‖) ^ (i + k_c) :=
        (pow_le_pow_left₀ (inv_nonneg.mpr hd.le) hd_inv_le (i + k_c)).trans_eq (mul_pow _ _ _)
      calc ‖iteratedFDeriv ℝ i (coneCutoff m) (S_d p)‖ * ‖S_d‖ ^ i
          ≤ (C_c * (1 + ‖S_d p‖) ^ k_c) * (d⁻¹) ^ i :=
            mul_le_mul (hC_c i hi (S_d p)) (pow_le_pow_left₀ (norm_nonneg _) hS_norm i) (by positivity) (by positivity)
        _ ≤ (C_c * ((d⁻¹) ^ k_c * (1 + ‖p‖) ^ k_c)) * (d⁻¹) ^ i :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC_c_nn) (by positivity)
        _ = C_c * (d⁻¹) ^ (i + k_c) * (1 + ‖p‖) ^ k_c := by rw [pow_add]; ring
        _ ≤ C_c * (((m : ℝ) + 1) ^ (i + k_c) * (1 + ‖z‖) ^ (i + k_c)) * (1 + ‖p‖) ^ k_c :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC_c_nn) (by positivity)
        _ = _ := by ring
    have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (hasTemperateGrowth_coneCutoffScale (m := m) hd).1
      (contDiff_cexp_real.comp (phaseCLM z).contDiff) p (n := N) (WithTop.coe_le_coe.mpr le_top)
    have hS_nn : 0 ≤ ∑ k : Fin m, ‖p k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hp_le_S : ‖p‖ ≤ ∑ k : Fin m, ‖p k‖ :=
      (pi_norm_le_iff_of_nonneg hS_nn).mpr fun k => Finset.single_le_sum (fun j _ => norm_nonneg (p j)) (Finset.mem_univ k)
    have hpoly : ‖p‖ ^ K * (1 + ‖p‖) ^ k_c * Real.exp (-δ * ∑ k : Fin m, ‖p k‖) ≤
        (2 : ℝ) ^ (K + k_c) * ((Nat.factorial (K + k_c) : ℝ) + 1) * (1 + δ⁻¹) ^ (K + k_c) := by
      refine le_trans ?_ (poly_mul_exp_neg_le_poly hδ hS_nn (K + k_c)); rw [pow_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg p) (by linarith) K)
        (pow_le_pow_left₀ (by positivity) (by linarith) k_c) (by positivity) (by positivity)) (Real.exp_pos _).le
    calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ N (laplaceSchwartzAdaptive m z hz) p‖
        ≤ ‖p‖ ^ K * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (coneCutoffScale m d) p‖ *
            ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM z q)) p‖ :=
          mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) K)
      _ = ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
            (‖p‖ ^ K * ‖iteratedFDeriv ℝ i (coneCutoffScale m d) p‖ *
              ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM z q)) p‖) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ C * (1 + ‖z‖) ^ (N + k_c) * (1 + δ⁻¹) ^ (K + k_c) := by
          dsimp only [C]; rw [mul_assoc, mul_assoc, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 := hcut_deriv i hi_le
          have h2 := (norm_iteratedFDeriv_cexp_comp_CLM (phaseCLM z) (N - i) p).trans
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (opNorm_phaseCLM_le z) (N - i))
              hnorm_exp (norm_nonneg _) (by positivity))
          have hpow_z : (4 * (m : ℝ) * ‖z‖) ^ (N - i) ≤ (4 * (m : ℝ) + 1) ^ (N - i) * (1 + ‖z‖) ^ (N - i) :=
            (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg z]) (N - i)).trans_eq (mul_pow _ _ _)
          have hpow_eq : (1 + ‖z‖) ^ (i + k_c) * (1 + ‖z‖) ^ (N - i) = (1 + ‖z‖) ^ (N + k_c) := by
            rw [← pow_add]; congr 1; omega
          have hstep : ‖p‖ ^ K * ‖iteratedFDeriv ℝ i (coneCutoffScale m d) p‖ *
              ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM z q)) p‖ ≤
              A_const * C_c * ((m : ℝ) + 1) ^ (i + k_c) * (4 * (m : ℝ) + 1) ^ (N - i) *
                (1 + ‖z‖) ^ (N + k_c) * (1 + δ⁻¹) ^ (K + k_c) := by
            calc _ ≤ ‖p‖ ^ K * (C_c * ((m : ℝ) + 1) ^ (i + k_c) * (1 + ‖z‖) ^ (i + k_c) * (1 + ‖p‖) ^ k_c) *
                  ((4 * (m : ℝ) * ‖z‖) ^ (N - i) * (Real.exp 6 * Real.exp (-δ * ∑ k : Fin m, ‖p k‖))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg p) K)) h2 (norm_nonneg _) (by positivity)
              _ ≤ ‖p‖ ^ K * (C_c * ((m : ℝ) + 1) ^ (i + k_c) * (1 + ‖z‖) ^ (i + k_c) * (1 + ‖p‖) ^ k_c) *
                  (((4 * (m : ℝ) + 1) ^ (N - i) * (1 + ‖z‖) ^ (N - i)) * (Real.exp 6 * Real.exp (-δ * ∑ k : Fin m, ‖p k‖))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_z (by positivity)) (by positivity)
              _ = Real.exp 6 * C_c * ((m : ℝ) + 1) ^ (i + k_c) * (4 * (m : ℝ) + 1) ^ (N - i) *
                    ((1 + ‖z‖) ^ (i + k_c) * (1 + ‖z‖) ^ (N - i)) *
                    (‖p‖ ^ K * (1 + ‖p‖) ^ k_c * Real.exp (-δ * ∑ k : Fin m, ‖p k‖)) := by ring
              _ ≤ Real.exp 6 * C_c * ((m : ℝ) + 1) ^ (i + k_c) * (4 * (m : ℝ) + 1) ^ (N - i) *
                    (1 + ‖z‖) ^ (N + k_c) *
                    ((2 : ℝ) ^ (K + k_c) * ((Nat.factorial (K + k_c) : ℝ) + 1) * (1 + δ⁻¹) ^ (K + k_c)) := by
                  rw [hpow_eq]; exact mul_le_mul_of_nonneg_left hpoly (by positivity)
              _ = _ := by dsimp only [A_const]; ring
          exact (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)).trans_eq (by ring)
  · have hopen : IsOpen (tsupport (coneCutoffScale m d))ᶜ := isClosed_closure.isOpen_compl
    have hev : (⇑(laplaceSchwartzAdaptive m z hz) : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hsupp) fun q hq => by
        have h0 : coneCutoffScale m d q = 0 := by by_contra hne; exact hq (subset_closure hne)
        change laplaceSchwartzAdaptive m z hz q = 0; rw [laplaceSchwartzAdaptive_apply, h0, zero_mul]
    rw [(hev.iteratedFDeriv ℝ N).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)) (by positivity)

end
end SymmetryPhysics.Spacetime.Wightman
