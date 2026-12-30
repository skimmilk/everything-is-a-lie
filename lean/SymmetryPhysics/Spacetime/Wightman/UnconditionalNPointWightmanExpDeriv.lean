/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanPaleyWiener

/-!
# Multilinear Exponential Derivatives and Tempered Schwartz–Fourier Pairing

Provides the analytic Riemann-sum Fubini theorem for tempered distributions paired against
modulated Schwartz functions:

1. **Multilinear Exponential Derivative Formula (`prodCLM`, `iteratedFDeriv_cexp_comp_CLM_eq`,
   `norm_iteratedFDeriv_cexp_sub_le`):** Exact formula `iteratedFDeriv ℝ j (exp ∘ L) p = exp (L p) • prodCLM j L`
   and its Lipschitz difference bound along segments with bounded real part.
2. **Modulated Schwartz Functions (`modulateSchwartz`, `seminorm_modulateSchwartz_le`):**
   `p ↦ exp (i ∑ p_k · x_k) * A p` with polynomial seminorm growth in `x`.
3. **Tempered Schwartz–Fourier Pairing (`integral_schwartz_mul_apply_modulateSchwartz`):**
   For any continuous linear functional `T_hat : SchwartzConfig m →L[ℂ] ℂ` and any
   `A, φ : SchwartzConfig m`,
   `∫ x, φ x * T_hat (modulateSchwartz A x) = T_hat (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m φ) A)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal Classical

noncomputable section

/-! ### Section 1: Explicit Multilinear Derivative Formula for `exp ∘ L` -/

/-- The `j`-fold symmetric continuous multilinear map `v ↦ ∏ r : Fin j, L (v r)`. -/
def prodCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (L : E →L[ℝ] ℂ) : E [×j]→L[ℝ] ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun v => ∏ r : Fin j, L (v r)
      map_update_add' := fun v i x y => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          Function.update_self, Function.update_self, Function.update_self, L.map_add, add_mul]
        have hEq (z : E) : ∏ r ∈ Finset.univ.erase i, L (Function.update v i z r) =
            ∏ r ∈ Finset.univ.erase i, L (v r) :=
          Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
        rw [hEq (x + y), hEq x, hEq y]
      map_update_smul' := fun v i c x => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          Function.update_self, Function.update_self, L.map_smul, Complex.real_smul,
          Complex.real_smul, mul_assoc]
        have hEq (z : E) : ∏ r ∈ Finset.univ.erase i, L (Function.update v i z r) =
            ∏ r ∈ Finset.univ.erase i, L (v r) :=
          Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
        rw [hEq (c • x), hEq x] }
    (‖L‖ ^ j)
    (fun v => by
      change ‖∏ r : Fin j, L (v r)‖ ≤ ‖L‖ ^ j * ∏ r : Fin j, ‖v r‖
      rw [norm_prod]
      calc ∏ r : Fin j, ‖L (v r)‖ ≤ ∏ r : Fin j, (‖L‖ * ‖v r‖) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r _ => L.le_opNorm (v r)
        _ = (∏ _r : Fin j, ‖L‖) * ∏ r : Fin j, ‖v r‖ := Finset.prod_mul_distrib
        _ = ‖L‖ ^ j * ∏ r : Fin j, ‖v r‖ := by simp)

@[simp]
lemma prodCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (L : E →L[ℝ] ℂ) (v : Fin j → E) :
    prodCLM j L v = ∏ r : Fin j, L (v r) := rfl

lemma norm_prodCLM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (L : E →L[ℝ] ℂ) : ‖prodCLM j L‖ ≤ ‖L‖ ^ j :=
  ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg (norm_nonneg L) j) fun v => by
    rw [prodCLM_apply, norm_prod]
    calc ∏ r : Fin j, ‖L (v r)‖ ≤ ∏ r : Fin j, (‖L‖ * ‖v r‖) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r _ => L.le_opNorm (v r)
      _ = ‖L‖ ^ j * ∏ r : Fin j, ‖v r‖ := by rw [Finset.prod_mul_distrib]; simp

/-- Lipschitz bound for `L ↦ prodCLM j L` on bounded balls. -/
lemma norm_prodCLM_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (j : ℕ) (L₁ L₂ : E →L[ℝ] ℂ),
      ‖prodCLM j L₁ - prodCLM j L₂‖ ≤ (j : ℝ) * (max ‖L₁‖ ‖L₂‖) ^ (j - 1) * ‖L₁ - L₂‖
  | 0, L₁, L₂ => by
      refine ContinuousMultilinearMap.opNorm_le_bound (by simp) fun v => ?_
      simp [prodCLM_apply]
  | j + 1, L₁, L₂ => by
      set M : ℝ := max ‖L₁‖ ‖L₂‖
      have hM1 : ‖L₁‖ ≤ M := le_max_left _ _
      have hM2 : ‖L₂‖ ≤ M := le_max_right _ _
      have hM_nn : 0 ≤ M := le_trans (norm_nonneg L₁) hM1
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      change ‖∏ r : Fin (j + 1), L₁ (v r) - ∏ r : Fin (j + 1), L₂ (v r)‖ ≤ _
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
      have hsplit : L₁ (v 0) * (∏ r : Fin j, L₁ (v r.succ)) - L₂ (v 0) * (∏ r : Fin j, L₂ (v r.succ)) =
          (L₁ - L₂) (v 0) * (∏ r : Fin j, L₁ (v r.succ)) +
          L₂ (v 0) * ((prodCLM j L₁ - prodCLM j L₂) (fun r => v r.succ)) := by
        simp [prodCLM_apply]; ring
      rw [hsplit]
      have h1 : ‖(L₁ - L₂) (v 0) * (∏ r : Fin j, L₁ (v r.succ))‖ ≤
          M ^ j * ‖L₁ - L₂‖ * (‖v 0‖ * ∏ r : Fin j, ‖v r.succ‖) := by
        rw [norm_mul, norm_prod]
        have hp : ∏ r : Fin j, ‖L₁ (v r.succ)‖ ≤ M ^ j * ∏ r : Fin j, ‖v r.succ‖ := by
          calc ∏ r : Fin j, ‖L₁ (v r.succ)‖ ≤ ∏ r : Fin j, (M * ‖v r.succ‖) :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r _ =>
                  (L₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right hM1 (norm_nonneg _))
            _ = M ^ j * ∏ r : Fin j, ‖v r.succ‖ := by rw [Finset.prod_mul_distrib]; simp
        calc ‖(L₁ - L₂) (v 0)‖ * ∏ r : Fin j, ‖L₁ (v r.succ)‖
            ≤ (‖L₁ - L₂‖ * ‖v 0‖) * (M ^ j * ∏ r : Fin j, ‖v r.succ‖) :=
              mul_le_mul ((L₁ - L₂).le_opNorm (v 0)) hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          _ = M ^ j * ‖L₁ - L₂‖ * (‖v 0‖ * ∏ r : Fin j, ‖v r.succ‖) := by ring
      have h2 : ‖L₂ (v 0) * ((prodCLM j L₁ - prodCLM j L₂) (fun r => v r.succ))‖ ≤
          (j : ℝ) * M ^ j * ‖L₁ - L₂‖ * (‖v 0‖ * ∏ r : Fin j, ‖v r.succ‖) := by
        rw [norm_mul]
        have h0 : ‖L₂ (v 0)‖ ≤ M * ‖v 0‖ :=
          (L₂.le_opNorm (v 0)).trans (mul_le_mul_of_nonneg_right hM2 (norm_nonneg _))
        have ih := ((prodCLM j L₁ - prodCLM j L₂).le_opNorm (fun r => v r.succ)).trans
          (mul_le_mul_of_nonneg_right (norm_prodCLM_sub_le j L₁ L₂)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        have hpow : M * ((j : ℝ) * M ^ (j - 1)) = (j : ℝ) * M ^ j := by
          cases j with | zero => simp | succ k => simp [pow_succ]; ring
        calc ‖L₂ (v 0)‖ * ‖(prodCLM j L₁ - prodCLM j L₂) (fun r => v r.succ)‖
            ≤ (M * ‖v 0‖) * ((j : ℝ) * M ^ (j - 1) * ‖L₁ - L₂‖ * ∏ r : Fin j, ‖v r.succ‖) :=
              mul_le_mul h0 ih (norm_nonneg _) (by positivity)
          _ = (M * ((j : ℝ) * M ^ (j - 1))) * ‖L₁ - L₂‖ * (‖v 0‖ * ∏ r : Fin j, ‖v r.succ‖) := by ring
          _ = (j : ℝ) * M ^ j * ‖L₁ - L₂‖ * (‖v 0‖ * ∏ r : Fin j, ‖v r.succ‖) := by rw [hpow]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

/-- Exact iterated Fréchet derivative formula for `p ↦ Complex.exp (L p)`. -/
lemma iteratedFDeriv_cexp_comp_CLM_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) :
    ∀ (j : ℕ) (p : E),
      iteratedFDeriv ℝ j (fun q => Complex.exp (L q)) p = Complex.exp (L p) • prodCLM j L
  | 0, p => by ext v; simp [iteratedFDeriv_zero_apply, prodCLM_apply]
  | j + 1, p => by
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      have hfn : iteratedFDeriv ℝ j (fun q => Complex.exp (L q)) =
          fun q => Complex.exp (L q) • prodCLM j L :=
        funext fun q => iteratedFDeriv_cexp_comp_CLM_eq L j q
      rw [hfn]
      have hfd_exp : HasFDerivAt (fun q => Complex.exp (L q)) (Complex.exp (L p) • L) p := by
        have h0 := (Complex.hasDerivAt_exp (L p)).hasFDerivAt.restrictScalars ℝ
        have heq : (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (L p))).restrictScalars ℝ =
            ContinuousLinearMap.mul ℝ ℂ (Complex.exp (L p)) := by ext w; simp [mul_comm]
        rw [heq] at h0
        have hc := h0.comp p L.hasFDerivAt
        have heq2 : (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (L p))).comp L =
            Complex.exp (L p) • L := by ext w; simp
        rw [heq2] at hc; exact hc
      let S : ℂ →L[ℝ] (E [×j]→L[ℝ] ℂ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun c => c • prodCLM j L
            map_add' := fun c₁ c₂ => by ext v; simp [add_mul]
            map_smul' := fun r c => by ext v; simp [Complex.real_smul, mul_assoc] }
      have hfd : HasFDerivAt (fun q => Complex.exp (L q) • prodCLM j L)
          (S.comp (Complex.exp (L p) • L)) p := S.hasFDerivAt.comp p hfd_exp
      rw [hfd.fderiv]; ext v
      simp [S, continuousMultilinearCurryLeftEquiv_symm_apply, prodCLM_apply, Fin.prod_univ_succ, Fin.tail]; ring

/-- FTC bound for `exp (L₁ p) - exp (L₂ p)` when the segment `(1 - t) L₂ p + t L₁ p` has real part `≤ R`. -/
lemma norm_cexp_sub_le_of_segment_re {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ : E →L[ℝ] ℂ} {p : E} {R : ℝ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t : ℝ) : ℂ) * L₂ p + (t : ℂ) * L₁ p).re ≤ R) :
    ‖Complex.exp (L₁ p) - Complex.exp (L₂ p)‖ ≤ ‖(L₁ - L₂) p‖ * Real.exp R := by
  let a : ℂ := L₂ p; let b : ℂ := L₁ p - L₂ p
  have hftc : Complex.exp (L₁ p) - Complex.exp (L₂ p) =
      ∫ t in (0 : ℝ)..1, b * Complex.exp (a + (t : ℂ) * b) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp (a + (s : ℂ) * b))
          (b * Complex.exp (a + (t : ℂ) * b)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => a + (s : ℂ) * b) b t := by
        simpa using (hasDerivAt_const t a).fun_add ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const b)
      simpa [mul_comm] using h1.cexp
    have hcont : Continuous fun t : ℝ => b * Complex.exp (a + (t : ℂ) * b) := by fun_prop
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)
    simpa [a, b] using this.symm
  rw [hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖b * Complex.exp (a + (t : ℂ) * b)‖ ≤ ‖(L₁ - L₂) p‖ * Real.exp R := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht; rw [norm_mul, Complex.norm_exp]
    have hab : a + (t : ℂ) * b = ((1 - t : ℝ) : ℂ) * L₂ p + (t : ℂ) * L₁ p := by
      dsimp only [a, b]; push_cast; ring
    rw [hab]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hseg t ⟨ht.1.le, ht.2⟩)) (norm_nonneg _)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- Combined Lipschitz difference bound for `exp (L₁ p) • prodCLM j L₁ - exp (L₂ p) • prodCLM j L₂`. -/
lemma norm_cexp_smul_prodCLM_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) {L₁ L₂ : E →L[ℝ] ℂ} {p : E} {R : ℝ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t : ℝ) : ℂ) * L₂ p + (t : ℂ) * L₁ p).re ≤ R) :
    ‖Complex.exp (L₁ p) • prodCLM j L₁ - Complex.exp (L₂ p) • prodCLM j L₂‖ ≤
      ((max ‖L₁‖ ‖L₂‖) ^ j * ‖p‖ + (j : ℝ) * (max ‖L₁‖ ‖L₂‖) ^ (j - 1)) *
        Real.exp R * ‖L₁ - L₂‖ := by
  have hsplit : Complex.exp (L₁ p) • prodCLM j L₁ - Complex.exp (L₂ p) • prodCLM j L₂ =
      (Complex.exp (L₁ p) - Complex.exp (L₂ p)) • prodCLM j L₁ +
      Complex.exp (L₂ p) • (prodCLM j L₁ - prodCLM j L₂) := by
    ext v; simp [sub_mul, mul_sub]
  rw [hsplit]
  set M : ℝ := max ‖L₁‖ ‖L₂‖
  have hM1 : ‖L₁‖ ≤ M := le_max_left _ _
  have hexp2 : ‖Complex.exp (L₂ p)‖ ≤ Real.exp R := by
    rw [Complex.norm_exp]; simpa using Real.exp_le_exp.mpr (hseg 0 ⟨le_rfl, zero_le_one⟩)
  have h1 : ‖(Complex.exp (L₁ p) - Complex.exp (L₂ p)) • prodCLM j L₁‖ ≤
      M ^ j * ‖p‖ * Real.exp R * ‖L₁ - L₂‖ := by
    rw [norm_smul]
    have he := (norm_cexp_sub_le_of_segment_re hseg).trans
      (mul_le_mul_of_nonneg_right ((L₁ - L₂).le_opNorm p) (Real.exp_pos _).le)
    have hp := (norm_prodCLM_le j L₁).trans (pow_le_pow_left₀ (norm_nonneg _) hM1 j)
    calc ‖Complex.exp (L₁ p) - Complex.exp (L₂ p)‖ * ‖prodCLM j L₁‖
        ≤ (‖L₁ - L₂‖ * ‖p‖ * Real.exp R) * M ^ j := mul_le_mul he hp (norm_nonneg _) (by positivity)
      _ = M ^ j * ‖p‖ * Real.exp R * ‖L₁ - L₂‖ := by ring
  have h2 : ‖Complex.exp (L₂ p) • (prodCLM j L₁ - prodCLM j L₂)‖ ≤
      (j : ℝ) * M ^ (j - 1) * Real.exp R * ‖L₁ - L₂‖ := by
    rw [norm_smul]
    calc ‖Complex.exp (L₂ p)‖ * ‖prodCLM j L₁ - prodCLM j L₂‖
        ≤ Real.exp R * ((j : ℝ) * M ^ (j - 1) * ‖L₁ - L₂‖) :=
          mul_le_mul hexp2 (norm_prodCLM_sub_le j L₁ L₂) (norm_nonneg _) (Real.exp_pos _).le
      _ = (j : ℝ) * M ^ (j - 1) * Real.exp R * ‖L₁ - L₂‖ := by ring
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Combined Lipschitz difference bound for `iteratedFDeriv ℝ j (exp ∘ L₁ - exp ∘ L₂)`. -/
lemma norm_iteratedFDeriv_cexp_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) {L₁ L₂ : E →L[ℝ] ℂ} {p : E} {R : ℝ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t : ℝ) : ℂ) * L₂ p + (t : ℂ) * L₁ p).re ≤ R) :
    ‖iteratedFDeriv ℝ j (fun q => Complex.exp (L₁ q) - Complex.exp (L₂ q)) p‖ ≤
      ((max ‖L₁‖ ‖L₂‖) ^ j * ‖p‖ + (j : ℝ) * (max ‖L₁‖ ‖L₂‖) ^ (j - 1)) *
        Real.exp R * ‖L₁ - L₂‖ := by
  have hsub : (fun q => Complex.exp (L₁ q) - Complex.exp (L₂ q)) =
      (Complex.exp ∘ ⇑L₁) - (Complex.exp ∘ ⇑L₂) := rfl
  rw [hsub, iteratedFDeriv_sub_apply
    ((contDiff_cexp_real.comp L₁.contDiff).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    ((contDiff_cexp_real.comp L₂.contDiff).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  change ‖iteratedFDeriv ℝ j (fun q => Complex.exp (L₁ q)) p -
      iteratedFDeriv ℝ j (fun q => Complex.exp (L₂ q)) p‖ ≤ _
  rw [iteratedFDeriv_cexp_comp_CLM_eq L₁ j p, iteratedFDeriv_cexp_comp_CLM_eq L₂ j p]
  exact norm_cexp_smul_prodCLM_sub_le j hseg

/-! ### Section 2: Modulation, Integral Differentiation, and Tempered Fubini -/

lemma norm_cexp_realPhase {m : ℕ} (x p : Fin m → Momentum) :
    ‖Complex.exp (phaseCLM (ofRealConfig x) p)‖ = 1 := by
  rw [phaseCLM_apply, norm_exp_I_sum_minkowskiBilinC_eq]
  have him : ∀ k : Fin m, imVec (ofRealConfig x k) = 0 := fun k => by ext μ; simp [imVec, ofRealConfig, ofRealVec]
  simp [him, minkowskiBilin, minkDot]

lemma norm_phaseCLM_ofRealConfig_le {m : ℕ} (x : Fin m → Momentum) :
    ‖phaseCLM (ofRealConfig x)‖ ≤ 4 * (m : ℝ) * ‖x‖ := by
  have hnorm : ‖ofRealConfig x‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun k =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun μ => by
        change ‖(x k μ : ℂ)‖ ≤ ‖x‖; rw [Complex.norm_real]
        exact (norm_le_pi_norm (x k) μ).trans (norm_le_pi_norm x k)
  exact (opNorm_phaseCLM_le (ofRealConfig x)).trans (mul_le_mul_of_nonneg_left hnorm (by positivity))

lemma phaseCLM_ofRealConfig_sub {m : ℕ} (x y : Fin m → Momentum) :
    phaseCLM (ofRealConfig x) - phaseCLM (ofRealConfig y) = phaseCLM (ofRealConfig (x - y)) := by
  ext q
  simp only [_root_.sub_apply, phaseCLM_apply]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ => by
    simp [minkowskiBilinC, ofRealConfig, ofRealVec]; ring

lemma continuous_phaseCLM_ofRealConfig (m : ℕ) :
    Continuous fun x : Fin m → Momentum => phaseCLM (ofRealConfig x) := by
  rw [Metric.continuous_iff]; intro x₀ ε hε
  refine ⟨ε / (4 * (m : ℝ) + 1), by positivity, fun x hx => ?_⟩
  rw [dist_eq_norm] at hx ⊢; rw [phaseCLM_ofRealConfig_sub]
  have := (lt_div_iff₀ (by positivity : 0 < 4 * (m : ℝ) + 1)).mp hx
  exact (norm_phaseCLM_ofRealConfig_le (x - x₀)).trans_lt (by nlinarith [norm_nonneg (x - x₀)])

private lemma continuous_prodCLM_ofRealConfig (m k : ℕ) :
    Continuous fun x : Fin m → Momentum => prodCLM k (phaseCLM (ofRealConfig x)) := by
  rw [Metric.continuous_iff]; intro x₀ ε hε
  let M : ℝ := 4 * (m : ℝ) * (‖x₀‖ + 1) + 1
  let C : ℝ := (k : ℝ) * M ^ (k - 1) * (4 * (m : ℝ) + 1)
  refine ⟨min 1 (ε / (C + 1)), lt_min zero_lt_one (by positivity), fun x hx => ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hLmax : max ‖phaseCLM (ofRealConfig x)‖ ‖phaseCLM (ofRealConfig x₀)‖ ≤ M := max_le
    ((norm_phaseCLM_ofRealConfig_le x).trans (by
      have : ‖x‖ ≤ ‖x₀‖ + 1 := by
        have hx1 : ‖x - x₀‖ ≤ 1 := (hx.trans_le (min_le_left _ _)).le
        calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ ‖x₀‖ + 1 := by linarith
      dsimp only [M]; nlinarith))
    ((norm_phaseCLM_ofRealConfig_le x₀).trans (by dsimp only [M]; nlinarith [norm_nonneg x₀]))
  have hLdiff : ‖phaseCLM (ofRealConfig x) - phaseCLM (ofRealConfig x₀)‖ ≤ (4 * (m : ℝ) + 1) * ‖x - x₀‖ := by
    rw [phaseCLM_ofRealConfig_sub]; exact (norm_phaseCLM_ofRealConfig_le (x - x₀)).trans (by nlinarith [norm_nonneg (x - x₀)])
  have h1 := (norm_prodCLM_sub_le k (phaseCLM (ofRealConfig x)) (phaseCLM (ofRealConfig x₀))).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLmax _) (Nat.cast_nonneg _))
      hLdiff (norm_nonneg _) (by positivity))
  have hlt := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp (hx.trans_le (min_le_right _ _))
  exact h1.trans_lt (by dsimp only [C] at hlt; nlinarith [norm_nonneg (x - x₀)])

/-- Differentiation under the integral sign for `p ↦ ∫ x in S, g x * exp (i ∑ p_k · x_k)`. -/
lemma iteratedFDeriv_integral_cexp_phase {m : ℕ} {S : Set (Fin m → Momentum)}
    {g : (Fin m → Momentum) → ℂ} (hg_meas : AEStronglyMeasurable g (volume.restrict S)) :
    ∀ (j : ℕ),
      (∀ r ≤ j, Integrable (fun x => ‖g x‖ * (4 * (m : ℝ) * ‖x‖) ^ r) (volume.restrict S)) →
      ContDiff ℝ (j : ℕ∞) (fun p : Fin m → Momentum => ∫ x in S, g x * Complex.exp (phaseCLM (ofRealConfig x) p)) ∧
      (∀ p : Fin m → Momentum,
        Integrable (fun x => (g x * Complex.exp (phaseCLM (ofRealConfig x) p)) • prodCLM j (phaseCLM (ofRealConfig x)))
          (volume.restrict S) ∧
        iteratedFDeriv ℝ j (fun q => ∫ x in S, g x * Complex.exp (phaseCLM (ofRealConfig x) q)) p =
          ∫ x in S, (g x * Complex.exp (phaseCLM (ofRealConfig x) p)) • prodCLM j (phaseCLM (ofRealConfig x)))
  | 0, hint => by
      have hce (p : Fin m → Momentum) : Continuous fun x : Fin m → Momentum => Complex.exp (phaseCLM (ofRealConfig x) p) :=
        Complex.continuous_exp.comp ((ContinuousLinearMap.apply ℝ ℂ p).continuous.comp (continuous_phaseCLM_ofRealConfig m))
      have hcont : Continuous fun p : Fin m → Momentum =>
          ∫ x in S, g x * Complex.exp (phaseCLM (ofRealConfig x) p) :=
        MeasureTheory.continuous_of_dominated (bound := fun x => ‖g x‖)
          (fun p => hg_meas.mul (hce p).aestronglyMeasurable)
          (fun p => ae_of_all _ fun x => by rw [norm_mul, norm_cexp_realPhase, mul_one])
          (by simpa using hint 0 le_rfl)
          (ae_of_all _ fun x => (Complex.continuous_exp.comp (phaseCLM (ofRealConfig x)).continuous).const_mul (g x))
      refine ⟨contDiff_zero.mpr hcont, fun p => ?_⟩
      have hInt : Integrable (fun x => g x * Complex.exp (phaseCLM (ofRealConfig x) p)) (volume.restrict S) :=
        (by simpa using hint 0 le_rfl : Integrable (fun x => ‖g x‖) _).mono'
          (hg_meas.mul (hce p).aestronglyMeasurable)
          (ae_of_all _ fun x => by rw [norm_mul, norm_cexp_realPhase, mul_one])
      have hInt' : Integrable (fun x => (g x * Complex.exp (phaseCLM (ofRealConfig x) p)) •
          prodCLM 0 (phaseCLM (ofRealConfig x))) (volume.restrict S) :=
        (by simpa using hint 0 le_rfl : Integrable (fun x => ‖g x‖) _).mono'
          ((hg_meas.mul (hce p).aestronglyMeasurable).smul (continuous_prodCLM_ofRealConfig m 0).aestronglyMeasurable)
          (ae_of_all _ fun x => by
            rw [norm_smul, norm_mul, norm_cexp_realPhase, mul_one]
            exact (mul_le_mul_of_nonneg_left (norm_prodCLM_le 0 _) (norm_nonneg _)).trans_eq (by simp))
      refine ⟨hInt', ?_⟩
      ext v
      have hcomm := (continuousMultilinearCurryFin0 ℝ (Fin m → Momentum) ℂ).toContinuousLinearEquiv.integral_comp_comm
        (φ := fun x => (g x * Complex.exp (phaseCLM (ofRealConfig x) p)) • prodCLM 0 (phaseCLM (ofRealConfig x)))
        (μ := volume.restrict S)
      have hv_eq : v = 0 := funext fun i => i.elim0
      rw [iteratedFDeriv_zero_apply, hv_eq,
        show (∫ x in S, (g x * Complex.exp (phaseCLM (ofRealConfig x) p)) • prodCLM 0 (phaseCLM (ofRealConfig x))) 0 =
          (continuousMultilinearCurryFin0 ℝ (Fin m → Momentum) ℂ).toContinuousLinearEquiv
            (∫ x in S, (g x * Complex.exp (phaseCLM (ofRealConfig x) p)) • prodCLM 0 (phaseCLM (ofRealConfig x))) from rfl,
        ← hcomm]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [continuousMultilinearCurryFin0, prodCLM_apply])
  | j + 1, hint => by
      have ⟨hdiff_j, hiter_j⟩ := iteratedFDeriv_integral_cexp_phase hg_meas j (fun r hr => hint r (Nat.le_succ_of_le hr))
      have hce (p : Fin m → Momentum) : Continuous fun x : Fin m → Momentum => Complex.exp (phaseCLM (ofRealConfig x) p) :=
        Complex.continuous_exp.comp ((ContinuousLinearMap.apply ℝ ℂ p).continuous.comp (continuous_phaseCLM_ofRealConfig m))
      let F : (Fin m → Momentum) → (Fin m → Momentum) → ((Fin m → Momentum) [×j]→L[ℝ] ℂ) :=
        fun p x => (g x * Complex.exp (phaseCLM (ofRealConfig x) p)) • prodCLM j (phaseCLM (ofRealConfig x))
      let F' : (Fin m → Momentum) → (Fin m → Momentum) → ((Fin m → Momentum) →L[ℝ] ((Fin m → Momentum) [×j]→L[ℝ] ℂ)) :=
        fun p x => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Fin m → Momentum) ℂ
          ((g x * Complex.exp (phaseCLM (ofRealConfig x) p)) • prodCLM (j + 1) (phaseCLM (ofRealConfig x)))
      have hInt_succ (p : Fin m → Momentum) : Integrable (fun x =>
          (g x * Complex.exp (phaseCLM (ofRealConfig x) p)) • prodCLM (j + 1) (phaseCLM (ofRealConfig x)))
          (volume.restrict S) :=
        (hint (j + 1) le_rfl).mono'
          ((hg_meas.mul (hce p).aestronglyMeasurable).smul (continuous_prodCLM_ofRealConfig m (j + 1)).aestronglyMeasurable)
          (ae_of_all _ fun x => by
            rw [norm_smul, norm_mul, norm_cexp_realPhase, mul_one]
            exact mul_le_mul_of_nonneg_left ((norm_prodCLM_le (j + 1) _).trans
              (pow_le_pow_left₀ (norm_nonneg _) (norm_phaseCLM_ofRealConfig_le x) (j + 1))) (norm_nonneg _))
      have hfd_at (p₀ : Fin m → Momentum) :
          HasFDerivAt (iteratedFDeriv ℝ j (fun q => ∫ x in S, g x * Complex.exp (phaseCLM (ofRealConfig x) q)))
            (∫ x in S, F' p₀ x) p₀ := by
        rw [show iteratedFDeriv ℝ j (fun q => ∫ x in S, g x * Complex.exp (phaseCLM (ofRealConfig x) q)) =
            fun p => ∫ x in S, F p x from funext fun p => (hiter_j p).2]
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
          (bound := fun x => ‖g x‖ * (4 * (m : ℝ) * ‖x‖) ^ (j + 1))
          (s := Set.univ) Filter.univ_mem
          (Filter.Eventually.of_forall fun p => (hg_meas.mul (hce p).aestronglyMeasurable).smul
            (continuous_prodCLM_ofRealConfig m j).aestronglyMeasurable)
          (hiter_j p₀).1
          ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Fin m → Momentum) ℂ).continuous.comp_aestronglyMeasurable
            (hInt_succ p₀).aestronglyMeasurable)
          (ae_of_all _ fun x p _ => by
            dsimp only [F']; rw [LinearIsometryEquiv.norm_map, norm_smul, norm_mul, norm_cexp_realPhase, mul_one]
            exact mul_le_mul_of_nonneg_left ((norm_prodCLM_le (j + 1) _).trans
              (pow_le_pow_left₀ (norm_nonneg _) (norm_phaseCLM_ofRealConfig_le x) (j + 1))) (norm_nonneg _))
          (hint (j + 1) le_rfl)
          (ae_of_all _ fun x p _ => by
            let Lx := phaseCLM (ofRealConfig x)
            have hfd_exp : HasFDerivAt (fun q => Complex.exp (Lx q)) (Complex.exp (Lx p) • Lx) p := by
              have h0 := (Complex.hasDerivAt_exp (Lx p)).hasFDerivAt.restrictScalars ℝ
              have heq : (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (Lx p))).restrictScalars ℝ =
                  ContinuousLinearMap.mul ℝ ℂ (Complex.exp (Lx p)) := by ext w; simp [mul_comm]
              rw [heq] at h0
              have hc := h0.comp p Lx.hasFDerivAt
              have heq2 : (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (Lx p))).comp Lx =
                  Complex.exp (Lx p) • Lx := by ext w; simp
              rw [heq2] at hc; exact hc
            let Sx : ℂ →L[ℝ] ((Fin m → Momentum) [×j]→L[ℝ] ℂ) :=
              LinearMap.toContinuousLinearMap
                { toFun := fun c => (g x * c) • prodCLM j Lx
                  map_add' := fun c₁ c₂ => by ext v; simp [mul_add, add_mul]
                  map_smul' := fun r c => by ext v; simp [Complex.real_smul]; ring }
            have hsm := Sx.hasFDerivAt.comp p hfd_exp
            have hder_eq : Sx.comp (Complex.exp (Lx p) • Lx) = F' p x := by
              ext w v; simp [Sx, F', Lx, prodCLM_apply, Fin.prod_univ_succ]; ring
            rw [hder_eq] at hsm
            exact hsm)
      have hiter_succ (p : Fin m → Momentum) :
          iteratedFDeriv ℝ (j + 1) (fun q => ∫ x in S, g x * Complex.exp (phaseCLM (ofRealConfig x) q)) p =
            ∫ x in S, (g x * Complex.exp (phaseCLM (ofRealConfig x) p)) • prodCLM (j + 1) (phaseCLM (ofRealConfig x)) := by
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, (hfd_at p).fderiv]
        ext v
        rw [continuousMultilinearCurryLeftEquiv_symm_apply, ContinuousMultilinearMap.integral_apply (hInt_succ p) v]
        let eval_tail : ((Fin m → Momentum) [×j]→L[ℝ] ℂ) →L[ℝ] ℂ :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Fin m → Momentum) ℂ (Fin.tail v)
        let γ : ℝ → (Fin m → Momentum) := fun t => p + t • v 0
        have hγ : HasDerivAt γ (v 0) 0 := by
          simpa [γ] using (hasDerivAt_const (0 : ℝ) p).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (v 0))
        have hγ0 : γ 0 = p := by simp [γ]
        have hd1 : HasDerivAt (fun t : ℝ => eval_tail (iteratedFDeriv ℝ j
            (fun q => ∫ x in S, g x * Complex.exp (phaseCLM (ofRealConfig x) q)) (γ t)))
            (eval_tail ((∫ x in S, F' p x) (v 0))) 0 := by
          have hf0 := eval_tail.hasFDerivAt.comp p (hfd_at p)
          rw [← hγ0] at hf0
          simpa [Function.comp_def, γ] using hf0.comp_hasDerivAt (0 : ℝ) hγ
        have hφ_eq (t : ℝ) : eval_tail (iteratedFDeriv ℝ j
            (fun q => ∫ x in S, g x * Complex.exp (phaseCLM (ofRealConfig x) q)) (γ t)) =
            ∫ x in S, g x * Complex.exp (phaseCLM (ofRealConfig x) (γ t)) *
              prodCLM j (phaseCLM (ofRealConfig x)) (Fin.tail v) := by
          rw [(hiter_j (γ t)).2]
          change (∫ x in S, F (γ t) x) (Fin.tail v) = _
          rw [ContinuousMultilinearMap.integral_apply (hiter_j (γ t)).1 (Fin.tail v)]
          exact integral_congr_ae (ae_of_all _ fun x => by simp)
        let C_v : ℝ := ∏ r : Fin (j + 1), ‖v r‖
        have hprod_bd (x : Fin m → Momentum) :
            ‖prodCLM j (phaseCLM (ofRealConfig x)) (Fin.tail v)‖ ≤
              (4 * (m : ℝ) * ‖x‖) ^ j * ∏ r : Fin j, ‖Fin.tail v r‖ :=
          ((prodCLM j (phaseCLM (ofRealConfig x))).le_opNorm (Fin.tail v)).trans
            (mul_le_mul_of_nonneg_right ((norm_prodCLM_le j _).trans
              (pow_le_pow_left₀ (norm_nonneg _) (norm_phaseCLM_ofRealConfig_le x) j))
              (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        have hd2 : HasDerivAt (fun t : ℝ => ∫ x in S, g x * Complex.exp (phaseCLM (ofRealConfig x) (γ t)) *
            prodCLM j (phaseCLM (ofRealConfig x)) (Fin.tail v))
            (∫ x in S, g x * (phaseCLM (ofRealConfig x) (v 0) * Complex.exp (phaseCLM (ofRealConfig x) (γ 0))) *
              prodCLM j (phaseCLM (ofRealConfig x)) (Fin.tail v)) 0 := by
          refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
            (F := fun t x => g x * Complex.exp (phaseCLM (ofRealConfig x) (γ t)) *
              prodCLM j (phaseCLM (ofRealConfig x)) (Fin.tail v))
            (F' := fun t x => g x * (phaseCLM (ofRealConfig x) (v 0) * Complex.exp (phaseCLM (ofRealConfig x) (γ t))) *
              prodCLM j (phaseCLM (ofRealConfig x)) (Fin.tail v))
            (x₀ := (0 : ℝ)) (s := Set.univ) Filter.univ_mem
            (Filter.Eventually.of_forall fun t => (hg_meas.mul (hce (γ t)).aestronglyMeasurable).mul
              (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Fin m → Momentum) ℂ (Fin.tail v)).continuous.comp
                (continuous_prodCLM_ofRealConfig m j)).aestronglyMeasurable))
            ?hb_int ?hmeas_d ?hbound ((hint (j + 1) le_rfl).const_mul C_v) ?hderiv).2
          case hb_int =>
            refine ((hint j (Nat.le_succ j)).const_mul (∏ r : Fin j, ‖Fin.tail v r‖)).mono'
              ((hg_meas.mul (hce (γ 0)).aestronglyMeasurable).mul
                (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Fin m → Momentum) ℂ (Fin.tail v)).continuous.comp
                  (continuous_prodCLM_ofRealConfig m j)).aestronglyMeasurable))
              (ae_of_all _ fun x => by
                rw [norm_mul, norm_mul, norm_cexp_realPhase, mul_one]
                exact (mul_le_mul_of_nonneg_left (hprod_bd x) (norm_nonneg _)).trans_eq (by ring))
          case hmeas_d =>
            exact (hg_meas.mul ((((ContinuousLinearMap.apply ℝ ℂ (v 0)).continuous.comp
              (continuous_phaseCLM_ofRealConfig m)).mul (hce (γ 0))).aestronglyMeasurable)).mul
              (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Fin m → Momentum) ℂ (Fin.tail v)).continuous.comp
                (continuous_prodCLM_ofRealConfig m j)).aestronglyMeasurable)
          case hbound =>
            refine ae_of_all _ fun x t _ => ?_
            rw [norm_mul, norm_mul, norm_mul, norm_cexp_realPhase, mul_one]
            have h0 : ‖phaseCLM (ofRealConfig x) (v 0)‖ ≤ (4 * (m : ℝ) * ‖x‖) * ‖v 0‖ :=
              ((phaseCLM (ofRealConfig x)).le_opNorm (v 0)).trans
                (mul_le_mul_of_nonneg_right (norm_phaseCLM_ofRealConfig_le x) (norm_nonneg _))
            have hCv : ‖v 0‖ * ∏ r : Fin j, ‖Fin.tail v r‖ = C_v := by
              dsimp only [C_v]; rw [Fin.prod_univ_succ]; rfl
            calc ‖g x‖ * ‖phaseCLM (ofRealConfig x) (v 0)‖ * ‖prodCLM j (phaseCLM (ofRealConfig x)) (Fin.tail v)‖
                ≤ ‖g x‖ * ((4 * (m : ℝ) * ‖x‖) * ‖v 0‖) * ((4 * (m : ℝ) * ‖x‖) ^ j * ∏ r : Fin j, ‖Fin.tail v r‖) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h0 (norm_nonneg _)) (hprod_bd x) (norm_nonneg _) (by positivity)
              _ = (‖v 0‖ * ∏ r : Fin j, ‖Fin.tail v r‖) * (‖g x‖ * (4 * (m : ℝ) * ‖x‖) ^ (j + 1)) := by
                  rw [pow_succ']; ring
              _ = C_v * (‖g x‖ * (4 * (m : ℝ) * ‖x‖) ^ (j + 1)) := by rw [hCv]
          case hderiv =>
            refine ae_of_all _ fun x t _ => ?_
            have hlin : HasDerivAt (fun s : ℝ => phaseCLM (ofRealConfig x) (γ s)) (phaseCLM (ofRealConfig x) (v 0)) t := by
              have hγt : HasDerivAt γ (v 0) t := by
                simpa [γ] using (hasDerivAt_const t p).fun_add ((hasDerivAt_id t).smul_const (v 0))
              exact (phaseCLM (ofRealConfig x)).hasFDerivAt.comp_hasDerivAt t hγt
            have hexp : HasDerivAt (fun s : ℝ => Complex.exp (phaseCLM (ofRealConfig x) (γ s)))
                (phaseCLM (ofRealConfig x) (v 0) * Complex.exp (phaseCLM (ofRealConfig x) (γ t))) t := by
              simpa [mul_comm] using hlin.cexp
            simpa [mul_assoc] using (hexp.const_mul (g x)).mul_const (prodCLM j (phaseCLM (ofRealConfig x)) (Fin.tail v))
        rw [funext hφ_eq] at hd1
        have huniq := hd1.unique hd2
        rw [show ((∫ x in S, F' p x) (v 0)) (Fin.tail v) = eval_tail ((∫ x in S, F' p x) (v 0)) from rfl, huniq]
        exact integral_congr_ae (ae_of_all _ fun x => by
          simp only [hγ0, _root_.smul_apply, smul_eq_mul, prodCLM_apply, Fin.prod_univ_succ, Fin.tail]
          ring)
      have hcont_succ : Continuous (iteratedFDeriv ℝ (j + 1) (fun q => ∫ x in S, g x * Complex.exp (phaseCLM (ofRealConfig x) q))) := by
        rw [show iteratedFDeriv ℝ (j + 1) (fun q => ∫ x in S, g x * Complex.exp (phaseCLM (ofRealConfig x) q)) =
            fun p => ∫ x in S, (g x * Complex.exp (phaseCLM (ofRealConfig x) p)) • prodCLM (j + 1) (phaseCLM (ofRealConfig x)) from
            funext hiter_succ]
        exact MeasureTheory.continuous_of_dominated (bound := fun x => ‖g x‖ * (4 * (m : ℝ) * ‖x‖) ^ (j + 1))
          (fun p => (hInt_succ p).aestronglyMeasurable)
          (fun p => ae_of_all _ fun x => by
            rw [norm_smul, norm_mul, norm_cexp_realPhase, mul_one]
            exact mul_le_mul_of_nonneg_left ((norm_prodCLM_le (j + 1) _).trans
              (pow_le_pow_left₀ (norm_nonneg _) (norm_phaseCLM_ofRealConfig_le x) (j + 1))) (norm_nonneg _))
          (hint (j + 1) le_rfl)
          (ae_of_all _ fun x => Continuous.smul
            (continuous_const.mul (Complex.continuous_exp.comp (phaseCLM (ofRealConfig x)).continuous)) continuous_const)
      refine ⟨contDiff_iff_continuous_differentiable.mpr ⟨fun k hk => ?_, fun k hk => ?_⟩, fun p => ⟨hInt_succ p, hiter_succ p⟩⟩
      · rcases Nat.lt_or_eq_of_le (Nat.cast_le.mp hk) with hlt | rfl
        · exact hdiff_j.continuous_iteratedFDeriv (Nat.cast_le.mpr (Nat.le_of_lt_succ hlt))
        · exact hcont_succ
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hk)) with hlt | rfl
        · exact hdiff_j.differentiable_iteratedFDeriv (Nat.cast_lt.mpr hlt)
        · exact fun p => (hfd_at p).differentiableAt


end
end SymmetryPhysics.Spacetime.Wightman
