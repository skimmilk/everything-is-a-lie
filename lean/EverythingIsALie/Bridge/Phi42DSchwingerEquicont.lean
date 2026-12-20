/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DSchwingerUniform

/-!
# Volume-Uniform `L^∞`-Equicontinuity and Cauchy–Schwarz for Torus Schwinger Correlations

Proves completely `k`-independent Lipschitz `L^∞`-equicontinuity bounds and Cauchy–Schwarz
inequalities for `torusSchwinger`, `torusCubic1`, `torusCubic3`, and `torusCubicSq` on `T²_{2^k}`
(`2 * R + 2 ≤ 2 ^ k`), enabling unique equicontinuous extension of diagonal subsequential limits
from a countable dense subset to all `TestFnR2`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Volume-uniform `L^∞`-equicontinuity of `torusSchwinger` on `[-R, R]²`. -/
theorem torusSchwinger_sub_abs_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (f g : Fin n → TestFnR2) (hf : ∀ i, (f i).SupportedIn R) (hg : ∀ i, (g i).SupportedIn R)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ i, (f i).supNorm ≤ M) (hgM : ∀ i, (g i).supNorm ≤ M) :
    |torusSchwinger k hm hlam n f - torusSchwinger k hm hlam n g| ≤
      if n = 0 then 0 else
        (n : ℝ) * Real.sqrt (phiMomentConst m lam R 2) *
          Real.sqrt (phiMomentConst m lam R (2 * (n - 1)) * (n - 1 : ℝ) * M ^ (2 * (n - 1)) + 1) *
          (∑ i : Fin n, (f i - g i).supNorm) := by
  cases n with
  | zero => simp [torusSchwinger]
  | succ d =>
    rw [if_neg (Nat.succ_ne_zero d)]
    let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le
    let hfun : Fin (d + 1) → Fin (d + 1) → TestFnR2 := fun j i => if i < j then g i else f i
    have htele : ∀ ω, (∏ i : Fin (d + 1), phiTorusFn k hm (f i) ω) - (∏ i : Fin (d + 1), phiTorusFn k hm (g i) ω) =
        ∑ j : Fin (d + 1), (phiTorusFn k hm (f j) ω - phiTorusFn k hm (g j) ω) *
          ∏ i ∈ Finset.univ.erase j, phiTorusFn k hm (hfun j i) ω := fun ω => by
      let P : ℕ → ℝ := fun r => ∏ i : Fin (d + 1), if i.1 < r then phiTorusFn k hm (g i) ω else phiTorusFn k hm (f i) ω
      have hP0 : P 0 = ∏ i : Fin (d + 1), phiTorusFn k hm (f i) ω := by simp [P]
      have hPd : P (d + 1) = ∏ i : Fin (d + 1), phiTorusFn k hm (g i) ω :=
        Finset.prod_congr rfl fun i _ => if_pos i.isLt
      rw [← hP0, ← hPd, ← Finset.sum_range_sub' P (d + 1), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj_eq : ∀ (r : ℕ), P r = (if j.1 < r then phiTorusFn k hm (g j) ω else phiTorusFn k hm (f j) ω) *
          ∏ i ∈ Finset.univ.erase j, if i.1 < r then phiTorusFn k hm (g i) ω else phiTorusFn k hm (f i) ω := fun r =>
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      rw [hj_eq j.1, hj_eq (j.1 + 1), if_neg (lt_irrefl j.1), if_pos (Nat.lt_succ_self j.1)]
      have hprod_eq : ∀ (r : ℕ), (r = j.1 ∨ r = j.1 + 1) →
          ∏ i ∈ Finset.univ.erase j, (if i.1 < r then phiTorusFn k hm (g i) ω else phiTorusFn k hm (f i) ω) =
          ∏ i ∈ Finset.univ.erase j, phiTorusFn k hm (hfun j i) ω := fun r hr =>
        Finset.prod_congr rfl fun i hi => by
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
          dsimp only [hfun]
          rcases hr with rfl | rfl
          · by_cases hlt : i.1 < j.1
            · rw [if_pos hlt, if_pos (show i < j from hlt)]
            · rw [if_neg hlt, if_neg (show ¬ i < j from hlt)]
          · by_cases hlt : i.1 < j.1
            · rw [if_pos (by omega : i.1 < j.1 + 1), if_pos (show i < j from hlt)]
            · rw [if_neg (by omega : ¬ i.1 < j.1 + 1), if_neg (show ¬ i < j from hlt)]
      rw [hprod_eq j.1 (Or.inl rfl), hprod_eq (j.1 + 1) (Or.inr rfl), ← sub_mul]
    have hterm_bd : ∀ j : Fin (d + 1),
        Integrable (fun ω => (phiTorusFn k hm (f j) ω - phiTorusFn k hm (g j) ω) *
          ∏ i ∈ Finset.univ.erase j, phiTorusFn k hm (hfun j i) ω) μ ∧
        |∫ ω, (phiTorusFn k hm (f j) ω - phiTorusFn k hm (g j) ω) *
          ∏ i ∈ Finset.univ.erase j, phiTorusFn k hm (hfun j i) ω ∂μ| ≤
          Real.sqrt (phiMomentConst m lam R 2) *
          Real.sqrt (phiMomentConst m lam R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1) * (f j - g j).supNorm := fun j => by
      let X : GFFSample → ℝ := fun ω => phiTorusFn k hm (f j) ω - phiTorusFn k hm (g j) ω
      let Y : GFFSample → ℝ := fun ω => ∏ i ∈ Finset.univ.erase j, phiTorusFn k hm (hfun j i) ω
      have hX_ae : X =ᵐ[μ] phiTorusFn k hm (f j - g j) :=
        (ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le (phiTorusFn_sub_ae k hm (f j) (g j))).mono fun ω hω => hω.symm
      have hX_sq_int : Integrable (fun ω => X ω ^ 2) μ :=
        ((phiTorusFn_moment_le hR hk hm hlam (f j - g j) (TestFnR2.supportedIn_sub (hf j) (hg j)) 2).1).congr
          (hX_ae.symm.mono fun ω hω => by simp only [sq_abs, hω])
      have hX_sq_bd : ∫ ω, X ω ^ 2 ∂μ ≤ phiMomentConst m lam R 2 * (f j - g j).supNorm ^ 2 := by
        rw [integral_congr_ae (hX_ae.mono fun ω hω => by rw [hω, ← sq_abs])]
        exact (phiTorusFn_moment_le hR hk hm hlam (f j - g j) (TestFnR2.supportedIn_sub (hf j) (hg j)) 2).2
      have hY_meas : Measurable Y := Finset.measurable_prod _ fun i _ => measurable_phiTorusFn k hm (hfun j i)
      have hY_sq : Integrable (fun ω => Y ω ^ 2) μ ∧
          ∫ ω, Y ω ^ 2 ∂μ ≤ phiMomentConst m lam R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1 := by
        cases d with
        | zero =>
          have hY1 : Y = fun _ => 1 := funext fun ω => by
            dsimp [Y]
            have hemp : (Finset.univ.erase j : Finset (Fin 1)) = ∅ :=
              Finset.eq_empty_of_forall_notMem fun i hi => (Finset.mem_erase.mp hi).1 (Subsingleton.elim i j)
            rw [hemp]; simp
          rw [hY1]; refine ⟨by simp, ?_⟩; simp [probReal_univ]
        | succ d' =>
          have hcard : (Finset.univ.erase j : Finset (Fin (d' + 2))).card = d' + 1 := by simp
          have hdom_int : Integrable (fun ω => ∑ i ∈ Finset.univ.erase j, |phiTorusFn k hm (hfun j i) ω| ^ (2 * (d' + 1))) μ :=
            integrable_finsetSum _ fun i _ => (phiTorusFn_moment_le hR hk hm hlam (hfun j i)
              (by dsimp [hfun]; split_ifs; exact hg i; exact hf i) (2 * (d' + 1))).1
          have hpt_Y : ∀ ω, Y ω ^ 2 ≤ ∑ i ∈ Finset.univ.erase j, |phiTorusFn k hm (hfun j i) ω| ^ (2 * (d' + 1)) := fun ω => by
            have hne : (Finset.univ.erase j : Finset (Fin (d' + 2))).Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.univ.erase j) (fun i => |phiTorusFn k hm (hfun j i) ω|) hne
            rw [← sq_abs, Finset.abs_prod]
            calc (∏ i ∈ Finset.univ.erase j, |phiTorusFn k hm (hfun j i) ω|) ^ 2
                ≤ (∏ _i ∈ Finset.univ.erase j, |phiTorusFn k hm (hfun j i₀) ω|) ^ 2 :=
                  pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                    (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i hi => hmax i hi) 2
              _ = |phiTorusFn k hm (hfun j i₀) ω| ^ (2 * (d' + 1)) := by
                  rw [Finset.prod_const, hcard, ← pow_mul, mul_comm]
              _ ≤ ∑ i ∈ Finset.univ.erase j, |phiTorusFn k hm (hfun j i) ω| ^ (2 * (d' + 1)) :=
                  Finset.single_le_sum (f := fun i => |phiTorusFn k hm (hfun j i) ω| ^ (2 * (d' + 1)))
                    (fun i _ => pow_nonneg (abs_nonneg _) _) hi₀
          have hYi : Integrable (fun ω => Y ω ^ 2) μ :=
            hdom_int.mono' (hY_meas.pow_const 2).aestronglyMeasurable
              (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_Y ω)
          refine ⟨hYi, ?_⟩
          calc ∫ ω, Y ω ^ 2 ∂μ
              ≤ ∫ ω, ∑ i ∈ Finset.univ.erase j, |phiTorusFn k hm (hfun j i) ω| ^ (2 * (d' + 1)) ∂μ :=
                integral_mono hYi hdom_int hpt_Y
            _ = ∑ i ∈ Finset.univ.erase j, ∫ ω, |phiTorusFn k hm (hfun j i) ω| ^ (2 * (d' + 1)) ∂μ :=
                integral_finsetSum _ fun i _ => (phiTorusFn_moment_le hR hk hm hlam (hfun j i)
                  (by dsimp [hfun]; split_ifs; exact hg i; exact hf i) (2 * (d' + 1))).1
            _ ≤ ∑ i ∈ Finset.univ.erase j, phiMomentConst m lam R (2 * (d' + 1)) * M ^ (2 * (d' + 1)) :=
                Finset.sum_le_sum fun i _ => ((phiTorusFn_moment_le hR hk hm hlam (hfun j i)
                  (by dsimp [hfun]; split_ifs; exact hg i; exact hf i) (2 * (d' + 1))).2).trans
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hfun j i).supNorm_nonneg
                    (by dsimp [hfun]; split_ifs; exact hgM i; exact hfM i) _) (phiMomentConst_nonneg _ _ _ _))
            _ = phiMomentConst m lam R (2 * (d' + 1)) * ((d' + 1 : ℕ) : ℝ) * M ^ (2 * (d' + 1)) := by
                rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
            _ ≤ phiMomentConst m lam R (2 * (d' + 1)) * ((d' + 1 : ℕ) : ℝ) * M ^ (2 * (d' + 1)) + 1 := by linarith
      have hXY_int : Integrable (fun ω => X ω * Y ω) μ :=
        integrable_mul_of_sq ((measurable_phiTorusFn k hm (f j)).sub (measurable_phiTorusFn k hm (g j))) hY_meas
          (by simpa only [sq_abs] using hX_sq_int) (by simpa only [sq_abs] using hY_sq.1)
      have hcs := integral_mul_cauchy_schwarz ((measurable_phiTorusFn k hm (f j)).sub (measurable_phiTorusFn k hm (g j)))
        hY_meas hX_sq_int hY_sq.1
      refine ⟨hXY_int, ?_⟩
      have hY_rhs_nn : 0 ≤ phiMomentConst m lam R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1 := by
        have := phiMomentConst_nonneg m lam R (2 * d); positivity
      have hsq_le : |∫ ω, X ω * Y ω ∂μ| ^ 2 ≤
          (Real.sqrt (phiMomentConst m lam R 2) *
            Real.sqrt (phiMomentConst m lam R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1) * (f j - g j).supNorm) ^ 2 := by
        rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (phiMomentConst_nonneg _ _ _ _), Real.sq_sqrt hY_rhs_nn]
        calc (∫ ω, X ω * Y ω ∂μ) ^ 2 ≤ (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) := hcs
          _ ≤ (phiMomentConst m lam R 2 * (f j - g j).supNorm ^ 2) *
                (phiMomentConst m lam R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1) :=
              mul_le_mul hX_sq_bd hY_sq.2 (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg (phiMomentConst_nonneg _ _ _ _) (sq_nonneg _))
          _ = _ := by ring
      nlinarith [abs_nonneg (∫ ω, X ω * Y ω ∂μ), mul_nonneg (mul_nonneg (Real.sqrt_nonneg (phiMomentConst m lam R 2))
        (Real.sqrt_nonneg (phiMomentConst m lam R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1))) (f j - g j).supNorm_nonneg]
    have hdiff : torusSchwinger k hm hlam (d + 1) f - torusSchwinger k hm hlam (d + 1) g =
        ∑ j : Fin (d + 1), ∫ ω, (phiTorusFn k hm (f j) ω - phiTorusFn k hm (g j) ω) *
          ∏ i ∈ Finset.univ.erase j, phiTorusFn k hm (hfun j i) ω ∂μ := by
      unfold torusSchwinger
      rw [← integral_sub (integrable_prod_phiTorusFn hR hk hm hlam f hf) (integrable_prod_phiTorusFn hR hk hm hlam g hg),
        ← integral_finsetSum Finset.univ fun j _ => (hterm_bd j).1]
      exact integral_congr_ae (Eventually.of_forall htele)
    rw [hdiff]
    have hC_nn : 0 ≤ Real.sqrt (phiMomentConst m lam R 2) *
        Real.sqrt (phiMomentConst m lam R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1) := by positivity
    calc |∑ j : Fin (d + 1), _| ≤ ∑ j : Fin (d + 1), |∫ ω, (phiTorusFn k hm (f j) ω - phiTorusFn k hm (g j) ω) *
            ∏ i ∈ Finset.univ.erase j, phiTorusFn k hm (hfun j i) ω ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (d + 1), (Real.sqrt (phiMomentConst m lam R 2) *
            Real.sqrt (phiMomentConst m lam R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1)) * (f j - g j).supNorm :=
          Finset.sum_le_sum fun j _ => (hterm_bd j).2
      _ = (Real.sqrt (phiMomentConst m lam R 2) *
            Real.sqrt (phiMomentConst m lam R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1)) * ∑ j : Fin (d + 1), (f j - g j).supNorm := by
          rw [Finset.mul_sum]
      _ ≤ ((d + 1 : ℕ) : ℝ) * Real.sqrt (phiMomentConst m lam R 2) *
            Real.sqrt (phiMomentConst m lam R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1) * ∑ j : Fin (d + 1), (f j - g j).supNorm := by
          have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
          have hsum_nn : 0 ≤ ∑ j : Fin (d + 1), (f j - g j).supNorm := Finset.sum_nonneg fun j _ => (f j - g j).supNorm_nonneg
          have : 1 * (Real.sqrt (phiMomentConst m lam R 2) *
              Real.sqrt (phiMomentConst m lam R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1)) ≤
              ((d + 1 : ℕ) : ℝ) * (Real.sqrt (phiMomentConst m lam R 2) *
              Real.sqrt (phiMomentConst m lam R (2 * d) * (d : ℝ) * M ^ (2 * d) + 1)) :=
            mul_le_mul_of_nonneg_right hd1 hC_nn
          nlinarith
      _ = ((d + 1 : ℕ) : ℝ) * Real.sqrt (phiMomentConst m lam R 2) *
            Real.sqrt (phiMomentConst m lam R (2 * (d + 1 - 1)) * (((d + 1 : ℕ) : ℝ) - 1) * M ^ (2 * (d + 1 - 1)) + 1) *
            ∑ i : Fin (d + 1), (f i - g i).supNorm := by simp

/-! ### 2. Cauchy–Schwarz, Uniform Bounds, and Equicontinuity for Cubic Correlations -/

theorem torusSchwinger2_nonneg (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (f : TestFnR2) :
    0 ≤ torusSchwinger k hm hlam 2 ![f, f] := by
  unfold torusSchwinger
  exact integral_nonneg fun ω => by simp [Fin.prod_univ_two, mul_self_nonneg]

theorem torusSchwinger2_cauchy_schwarz {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (f g : TestFnR2) (hf : f.SupportedIn R) (hg : g.SupportedIn R) :
    (torusSchwinger k hm hlam 2 ![f, g]) ^ 2 ≤
      torusSchwinger k hm hlam 2 ![f, f] * torusSchwinger k hm hlam 2 ![g, g] := by
  have h1 := integral_mul_cauchy_schwarz (measurable_phiTorusFn k hm f) (measurable_phiTorusFn k hm g)
    (by simpa only [sq_abs] using (phiTorusFn_moment_le hR hk hm hlam f hf 2).1)
    (by simpa only [sq_abs] using (phiTorusFn_moment_le hR hk hm hlam g hg 2).1)
  simpa only [torusSchwinger, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, sq] using h1

theorem torusCubicSq_nonneg (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (f : TestFnR2) :
    0 ≤ torusCubicSq k hm hlam f := integral_nonneg fun _ => sq_nonneg _

theorem torusCubicSq_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (f : TestFnR2) (hf : f.SupportedIn R) :
    torusCubicSq k hm hlam f ≤ cubicMomentConst m lam R 2 * f.supNorm ^ 2 := by
  unfold torusCubicSq
  simpa only [sq_abs] using (cubicTorusFn_moment_le hR hk hm hlam f hf 2).2

theorem torusCubic1_cauchy_schwarz {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (f g : TestFnR2) (hf : f.SupportedIn R) (hg : g.SupportedIn R) :
    (torusCubic1 k hm hlam f g) ^ 2 ≤ torusCubicSq k hm hlam f * torusSchwinger k hm hlam 2 ![g, g] := by
  have h1 := integral_mul_cauchy_schwarz (measurable_cubicTorusFn k hm f) (measurable_phiTorusFn k hm g)
    (by simpa only [sq_abs] using (cubicTorusFn_moment_le hR hk hm hlam f hf 2).1)
    (by simpa only [sq_abs] using (phiTorusFn_moment_le hR hk hm hlam g hg 2).1)
  simpa only [torusCubic1, torusCubicSq, torusSchwinger, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, sq] using h1

theorem torusCubic1_abs_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (f g : TestFnR2) (hf : f.SupportedIn R) (hg : g.SupportedIn R) :
    |torusCubic1 k hm hlam f g| ≤
      Real.sqrt (cubicMomentConst m lam R 2) * Real.sqrt (phiMomentConst m lam R 2) * f.supNorm * g.supNorm := by
  have hcs := torusCubic1_cauchy_schwarz hR hk hm hlam f g hf hg
  have hf_le := torusCubicSq_le hR hk hm hlam f hf
  have hg_le : torusSchwinger k hm hlam 2 ![g, g] ≤ phiMomentConst m lam R 2 * g.supNorm ^ 2 := by
    unfold torusSchwinger; simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    simpa only [← sq, sq_abs] using (phiTorusFn_moment_le hR hk hm hlam g hg 2).2
  have hsq : |torusCubic1 k hm hlam f g| ^ 2 ≤
      (Real.sqrt (cubicMomentConst m lam R 2) * Real.sqrt (phiMomentConst m lam R 2) * f.supNorm * g.supNorm) ^ 2 := by
    rw [sq_abs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (cubicMomentConst_nonneg _ _ _ _),
      Real.sq_sqrt (phiMomentConst_nonneg _ _ _ _)]
    calc (torusCubic1 k hm hlam f g) ^ 2 ≤ torusCubicSq k hm hlam f * torusSchwinger k hm hlam 2 ![g, g] := hcs
      _ ≤ (cubicMomentConst m lam R 2 * f.supNorm ^ 2) * (phiMomentConst m lam R 2 * g.supNorm ^ 2) :=
          mul_le_mul hf_le hg_le (torusSchwinger2_nonneg k hm hlam g) (mul_nonneg (cubicMomentConst_nonneg _ _ _ _) (sq_nonneg _))
      _ = _ := by ring
  nlinarith [abs_nonneg (torusCubic1 k hm hlam f g), mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (cubicMomentConst m lam R 2))
    (Real.sqrt_nonneg (phiMomentConst m lam R 2))) f.supNorm_nonneg) g.supNorm_nonneg]

theorem torusCubic3_abs_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (f g : TestFnR2) (hf : f.SupportedIn R) (hg : g.SupportedIn R) :
    |torusCubic3 k hm hlam f g| ≤
      Real.sqrt (cubicMomentConst m lam R 2) * Real.sqrt (phiMomentConst m lam R 6) * f.supNorm * g.supNorm ^ 3 := by
  have hpow6 : ∀ x : ℝ, (x ^ 3) ^ 2 = |x| ^ 6 := fun x => by
    rw [← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, ← sq_abs, ← pow_mul]
  have hcs := integral_mul_cauchy_schwarz (measurable_cubicTorusFn k hm f) ((measurable_phiTorusFn k hm g).pow_const 3)
    (by simpa only [sq_abs] using (cubicTorusFn_moment_le hR hk hm hlam f hf 2).1)
    (by simpa only [hpow6] using (phiTorusFn_moment_le hR hk hm hlam g hg 6).1)
  have hg6 : ∫ ω, ((phiTorusFn k hm g ω) ^ 3) ^ 2 ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le ≤
      phiMomentConst m lam R 6 * g.supNorm ^ 6 := by
    simp_rw [hpow6]; exact (phiTorusFn_moment_le hR hk hm hlam g hg 6).2
  have hsq : |torusCubic3 k hm hlam f g| ^ 2 ≤
      (Real.sqrt (cubicMomentConst m lam R 2) * Real.sqrt (phiMomentConst m lam R 6) * f.supNorm * g.supNorm ^ 3) ^ 2 := by
    rw [sq_abs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (cubicMomentConst_nonneg _ _ _ _),
      Real.sq_sqrt (phiMomentConst_nonneg _ _ _ _)]
    calc (torusCubic3 k hm hlam f g) ^ 2 ≤ torusCubicSq k hm hlam f * ∫ ω, ((phiTorusFn k hm g ω) ^ 3) ^ 2 ∂_ := hcs
      _ ≤ (cubicMomentConst m lam R 2 * f.supNorm ^ 2) * (phiMomentConst m lam R 6 * g.supNorm ^ 6) :=
          mul_le_mul (torusCubicSq_le hR hk hm hlam f hf) hg6 (integral_nonneg fun _ => sq_nonneg _)
            (mul_nonneg (cubicMomentConst_nonneg _ _ _ _) (sq_nonneg _))
      _ = _ := by ring
  nlinarith [abs_nonneg (torusCubic3 k hm hlam f g), mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (cubicMomentConst m lam R 2))
    (Real.sqrt_nonneg (phiMomentConst m lam R 6))) f.supNorm_nonneg) (pow_nonneg g.supNorm_nonneg 3)]

theorem torusCubic1_sub_abs_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (f₁ g₁ f₂ g₂ : TestFnR2)
    (hf₁ : f₁.SupportedIn R) (hg₁ : g₁.SupportedIn R) (hf₂ : f₂.SupportedIn R) (hg₂ : g₂.SupportedIn R) :
    |torusCubic1 k hm hlam f₁ g₁ - torusCubic1 k hm hlam f₂ g₂| ≤
      Real.sqrt (cubicMomentConst m lam R 2) * Real.sqrt (phiMomentConst m lam R 2) *
        ((f₁ - f₂).supNorm * g₁.supNorm + f₂.supNorm * (g₁ - g₂).supNorm) := by
  let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le
  have hint : ∀ (a b : TestFnR2), a.SupportedIn R → b.SupportedIn R →
      Integrable (fun ω => cubicTorusFn k hm a ω * phiTorusFn k hm b ω) μ := fun a b ha hb =>
    integrable_mul_of_sq (measurable_cubicTorusFn k hm a) (measurable_phiTorusFn k hm b)
      (cubicTorusFn_moment_le hR hk hm hlam a ha 2).1 (phiTorusFn_moment_le hR hk hm hlam b hb 2).1
  have hsplit : torusCubic1 k hm hlam f₁ g₁ - torusCubic1 k hm hlam f₂ g₂ =
      torusCubic1 k hm hlam (f₁ - f₂) g₁ + torusCubic1 k hm hlam f₂ (g₁ - g₂) := by
    unfold torusCubic1
    rw [← integral_sub (hint f₁ g₁ hf₁ hg₁) (hint f₂ g₂ hf₂ hg₂),
      ← integral_add (hint (f₁ - f₂) g₁ (TestFnR2.supportedIn_sub hf₁ hf₂) hg₁)
        (hint f₂ (g₁ - g₂) hf₂ (TestFnR2.supportedIn_sub hg₁ hg₂))]
    refine integral_congr_ae ?_
    filter_upwards [ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le (cubicTorusFn_sub_ae k hm f₁ f₂),
      ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le (phiTorusFn_sub_ae k hm g₁ g₂)] with ω h1 h2
    rw [h1, h2]; ring
  rw [hsplit]
  calc |torusCubic1 k hm hlam (f₁ - f₂) g₁ + torusCubic1 k hm hlam f₂ (g₁ - g₂)|
      ≤ |torusCubic1 k hm hlam (f₁ - f₂) g₁| + |torusCubic1 k hm hlam f₂ (g₁ - g₂)| := abs_add_le _ _
    _ ≤ Real.sqrt (cubicMomentConst m lam R 2) * Real.sqrt (phiMomentConst m lam R 2) * (f₁ - f₂).supNorm * g₁.supNorm +
        Real.sqrt (cubicMomentConst m lam R 2) * Real.sqrt (phiMomentConst m lam R 2) * f₂.supNorm * (g₁ - g₂).supNorm :=
        add_le_add (torusCubic1_abs_le hR hk hm hlam _ _ (TestFnR2.supportedIn_sub hf₁ hf₂) hg₁)
          (torusCubic1_abs_le hR hk hm hlam _ _ hf₂ (TestFnR2.supportedIn_sub hg₁ hg₂))
    _ = _ := by ring

theorem torusCubicSq_sub_abs_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (f₁ f₂ : TestFnR2)
    (hf₁ : f₁.SupportedIn R) (hf₂ : f₂.SupportedIn R) :
    |torusCubicSq k hm hlam f₁ - torusCubicSq k hm hlam f₂| ≤
      cubicMomentConst m lam R 2 * (f₁ - f₂).supNorm * (f₁.supNorm + f₂.supNorm) := by
  let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le
  have h1 : Integrable (fun ω => (cubicTorusFn k hm f₁ ω) ^ 2) μ := by
    simpa only [sq_abs] using (cubicTorusFn_moment_le hR hk hm hlam f₁ hf₁ 2).1
  have h2 : Integrable (fun ω => (cubicTorusFn k hm f₂ ω) ^ 2) μ := by
    simpa only [sq_abs] using (cubicTorusFn_moment_le hR hk hm hlam f₂ hf₂ 2).1
  have heq : torusCubicSq k hm hlam f₁ - torusCubicSq k hm hlam f₂ =
      ∫ ω, cubicTorusFn k hm (f₁ - f₂) ω * cubicTorusFn k hm (f₁ + f₂) ω ∂μ := by
    unfold torusCubicSq; rw [← integral_sub h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le (cubicTorusFn_sub_ae k hm f₁ f₂),
      ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le (cubicTorusFn_add_ae k hm f₁ f₂)] with ω ha hb
    rw [ha, hb]; ring
  rw [heq]
  have hcs := integral_mul_cauchy_schwarz (measurable_cubicTorusFn k hm (f₁ - f₂)) (measurable_cubicTorusFn k hm (f₁ + f₂))
    (by simpa only [sq_abs] using (cubicTorusFn_moment_le hR hk hm hlam (f₁ - f₂) (TestFnR2.supportedIn_sub hf₁ hf₂) 2).1)
    (by simpa only [sq_abs] using (cubicTorusFn_moment_le hR hk hm hlam (f₁ + f₂) (TestFnR2.supportedIn_add hf₁ hf₂) 2).1)
  have hsn_add : (f₁ + f₂).supNorm ≤ f₁.supNorm + f₂.supNorm :=
    (f₁ + f₂).supNorm_le fun x => (abs_add_le _ _).trans (add_le_add (f₁.abs_le_supNorm x) (f₂.abs_le_supNorm x))
  have hsq : |∫ ω, cubicTorusFn k hm (f₁ - f₂) ω * cubicTorusFn k hm (f₁ + f₂) ω ∂μ| ^ 2 ≤
      (cubicMomentConst m lam R 2 * (f₁ - f₂).supNorm * (f₁.supNorm + f₂.supNorm)) ^ 2 := by
    rw [sq_abs]
    calc (∫ ω, cubicTorusFn k hm (f₁ - f₂) ω * cubicTorusFn k hm (f₁ + f₂) ω ∂μ) ^ 2
        ≤ torusCubicSq k hm hlam (f₁ - f₂) * torusCubicSq k hm hlam (f₁ + f₂) := hcs
      _ ≤ (cubicMomentConst m lam R 2 * (f₁ - f₂).supNorm ^ 2) *
            (cubicMomentConst m lam R 2 * (f₁.supNorm + f₂.supNorm) ^ 2) :=
          mul_le_mul (torusCubicSq_le hR hk hm hlam _ (TestFnR2.supportedIn_sub hf₁ hf₂))
            ((torusCubicSq_le hR hk hm hlam _ (TestFnR2.supportedIn_add hf₁ hf₂)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (f₁ + f₂).supNorm_nonneg hsn_add 2) (cubicMomentConst_nonneg _ _ _ _)))
            (torusCubicSq_nonneg _ _ _ _) (mul_nonneg (cubicMomentConst_nonneg _ _ _ _) (sq_nonneg _))
      _ = _ := by ring
  nlinarith [abs_nonneg (∫ ω, cubicTorusFn k hm (f₁ - f₂) ω * cubicTorusFn k hm (f₁ + f₂) ω ∂μ),
    mul_nonneg (mul_nonneg (cubicMomentConst_nonneg m lam R 2) (f₁ - f₂).supNorm_nonneg)
      (add_nonneg f₁.supNorm_nonneg f₂.supNorm_nonneg)]

theorem torusCubic3_sub_abs_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (f₁ g₁ f₂ g₂ : TestFnR2)
    (hf₁ : f₁.SupportedIn R) (hg₁ : g₁.SupportedIn R) (hf₂ : f₂.SupportedIn R) (hg₂ : g₂.SupportedIn R)
    {M : ℝ} (hg₁M : g₁.supNorm ≤ M) (hg₂M : g₂.supNorm ≤ M) :
    |torusCubic3 k hm hlam f₁ g₁ - torusCubic3 k hm hlam f₂ g₂| ≤
      Real.sqrt (cubicMomentConst m lam R 2) * Real.sqrt (phiMomentConst m lam R 6) * (f₁ - f₂).supNorm * g₁.supNorm ^ 3 +
      3 * Real.sqrt (cubicMomentConst m lam R 4) * Real.sqrt (phiMomentConst m lam R 4) *
        Real.sqrt (phiMomentConst m lam R 4 * M ^ 4 + 1) * f₂.supNorm * (g₁ - g₂).supNorm := by
  let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le
  have hpow4 : ∀ x : ℝ, (x ^ 2) ^ 2 = |x| ^ 4 := fun x => by
    rw [← sq_abs x, ← pow_mul]
  have hint3 : ∀ (a b : TestFnR2), a.SupportedIn R → b.SupportedIn R →
      Integrable (fun ω => cubicTorusFn k hm a ω * (phiTorusFn k hm b ω) ^ 3) μ := fun a b ha hb =>
    integrable_mul_of_sq (measurable_cubicTorusFn k hm a) ((measurable_phiTorusFn k hm b).pow_const 3)
      (cubicTorusFn_moment_le hR hk hm hlam a ha 2).1
      (by have : (fun ω => |(phiTorusFn k hm b ω) ^ 3| ^ 2) = fun ω => |phiTorusFn k hm b ω| ^ 6 :=
            funext fun ω => by rw [abs_pow, ← pow_mul]
          rw [this]; exact (phiTorusFn_moment_le hR hk hm hlam b hb 6).1)
  have hpart1 : |torusCubic3 k hm hlam f₁ g₁ - torusCubic3 k hm hlam f₂ g₁| ≤
      Real.sqrt (cubicMomentConst m lam R 2) * Real.sqrt (phiMomentConst m lam R 6) * (f₁ - f₂).supNorm * g₁.supNorm ^ 3 := by
    have heq : torusCubic3 k hm hlam f₁ g₁ - torusCubic3 k hm hlam f₂ g₁ = torusCubic3 k hm hlam (f₁ - f₂) g₁ := by
      unfold torusCubic3; rw [← integral_sub (hint3 f₁ g₁ hf₁ hg₁) (hint3 f₂ g₁ hf₂ hg₁)]
      refine integral_congr_ae ((ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le (cubicTorusFn_sub_ae k hm f₁ f₂)).mono fun ω hω => ?_)
      dsimp only; rw [hω]; ring
    rw [heq]; exact torusCubic3_abs_le hR hk hm hlam _ _ (TestFnR2.supportedIn_sub hf₁ hf₂) hg₁
  have hpart2 : |torusCubic3 k hm hlam f₂ g₁ - torusCubic3 k hm hlam f₂ g₂| ≤
      3 * Real.sqrt (cubicMomentConst m lam R 4) * Real.sqrt (phiMomentConst m lam R 4) *
        Real.sqrt (phiMomentConst m lam R 4 * M ^ 4 + 1) * f₂.supNorm * (g₁ - g₂).supNorm := by
    let X : GFFSample → ℝ := fun ω => cubicTorusFn k hm f₂ ω * phiTorusFn k hm (g₁ - g₂) ω
    let Y : GFFSample → ℝ := fun ω => (phiTorusFn k hm g₁ ω) ^ 2 + phiTorusFn k hm g₁ ω * phiTorusFn k hm g₂ ω + (phiTorusFn k hm g₂ ω) ^ 2
    have hX_meas : Measurable X := (measurable_cubicTorusFn k hm f₂).mul (measurable_phiTorusFn k hm (g₁ - g₂))
    have hY_meas : Measurable Y := (((measurable_phiTorusFn k hm g₁).pow_const 2).add
      ((measurable_phiTorusFn k hm g₁).mul (measurable_phiTorusFn k hm g₂))).add ((measurable_phiTorusFn k hm g₂).pow_const 2)
    have hX_sq_int : Integrable (fun ω => X ω ^ 2) μ := by
      have : (fun ω => X ω ^ 2) = fun ω => |cubicTorusFn k hm f₂ ω| ^ 2 * |phiTorusFn k hm (g₁ - g₂) ω| ^ 2 :=
        funext fun ω => by dsimp [X]; rw [mul_pow, sq_abs, sq_abs]
      rw [this]; exact integrable_mul_abs_pow (p := 2) (q := 2)
        (measurable_cubicTorusFn k hm f₂) (measurable_phiTorusFn k hm (g₁ - g₂))
        (cubicTorusFn_moment_le hR hk hm hlam f₂ hf₂ 4).1 (phiTorusFn_moment_le hR hk hm hlam (g₁ - g₂) (TestFnR2.supportedIn_sub hg₁ hg₂) 4).1
    have hX_sq_bd : ∫ ω, X ω ^ 2 ∂μ ≤
        Real.sqrt (cubicMomentConst m lam R 4) * Real.sqrt (phiMomentConst m lam R 4) * f₂.supNorm ^ 2 * (g₁ - g₂).supNorm ^ 2 := by
      have hcs1 := integral_mul_cauchy_schwarz ((measurable_cubicTorusFn k hm f₂).pow_const 2)
        ((measurable_phiTorusFn k hm (g₁ - g₂)).pow_const 2)
        (by simpa only [hpow4] using (cubicTorusFn_moment_le hR hk hm hlam f₂ hf₂ 4).1)
        (by simpa only [hpow4] using (phiTorusFn_moment_le hR hk hm hlam (g₁ - g₂) (TestFnR2.supportedIn_sub hg₁ hg₂) 4).1)
      have hrew : (∫ ω, X ω ^ 2 ∂μ) = ∫ ω, (cubicTorusFn k hm f₂ ω) ^ 2 * (phiTorusFn k hm (g₁ - g₂) ω) ^ 2 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω => by dsimp [X]; ring)
      rw [hrew]
      have hbd1 : ∫ ω, ((cubicTorusFn k hm f₂ ω) ^ 2) ^ 2 ∂μ ≤ cubicMomentConst m lam R 4 * f₂.supNorm ^ 4 := by
        simp_rw [hpow4]; exact (cubicTorusFn_moment_le hR hk hm hlam f₂ hf₂ 4).2
      have hbd2 : ∫ ω, ((phiTorusFn k hm (g₁ - g₂) ω) ^ 2) ^ 2 ∂μ ≤ phiMomentConst m lam R 4 * (g₁ - g₂).supNorm ^ 4 := by
        simp_rw [hpow4]; exact (phiTorusFn_moment_le hR hk hm hlam (g₁ - g₂) (TestFnR2.supportedIn_sub hg₁ hg₂) 4).2
      have hsq : (∫ ω, (cubicTorusFn k hm f₂ ω) ^ 2 * (phiTorusFn k hm (g₁ - g₂) ω) ^ 2 ∂μ) ^ 2 ≤
          (Real.sqrt (cubicMomentConst m lam R 4) * Real.sqrt (phiMomentConst m lam R 4) * f₂.supNorm ^ 2 * (g₁ - g₂).supNorm ^ 2) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (cubicMomentConst_nonneg _ _ _ _), Real.sq_sqrt (phiMomentConst_nonneg _ _ _ _)]
        calc _ ≤ (∫ ω, ((cubicTorusFn k hm f₂ ω) ^ 2) ^ 2 ∂μ) * (∫ ω, ((phiTorusFn k hm (g₁ - g₂) ω) ^ 2) ^ 2 ∂μ) := hcs1
          _ ≤ (cubicMomentConst m lam R 4 * f₂.supNorm ^ 4) * (phiMomentConst m lam R 4 * (g₁ - g₂).supNorm ^ 4) :=
              mul_le_mul hbd1 hbd2 (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg (cubicMomentConst_nonneg _ _ _ _) (pow_nonneg f₂.supNorm_nonneg 4))
          _ = _ := by ring
      nlinarith [integral_nonneg (μ := μ) (f := fun ω => (cubicTorusFn k hm f₂ ω) ^ 2 * (phiTorusFn k hm (g₁ - g₂) ω) ^ 2)
        (fun ω => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (cubicMomentConst m lam R 4))
          (Real.sqrt_nonneg (phiMomentConst m lam R 4))) (sq_nonneg f₂.supNorm)) (sq_nonneg (g₁ - g₂).supNorm)]
    have hY_pt : ∀ ω, Y ω ^ 2 ≤ 9 / 2 * (|phiTorusFn k hm g₁ ω| ^ 4 + |phiTorusFn k hm g₂ ω| ^ 4) := fun ω => by
      dsimp [Y]
      have ha : |phiTorusFn k hm g₁ ω| ^ 4 = (phiTorusFn k hm g₁ ω) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
      have hb : |phiTorusFn k hm g₂ ω| ^ 4 = (phiTorusFn k hm g₂ ω) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
      rw [ha, hb]
      nlinarith [sq_nonneg ((phiTorusFn k hm g₁ ω) ^ 2 - (phiTorusFn k hm g₂ ω) ^ 2),
        sq_nonneg (phiTorusFn k hm g₁ ω * phiTorusFn k hm g₂ ω - (phiTorusFn k hm g₁ ω) ^ 2),
        sq_nonneg (phiTorusFn k hm g₁ ω * phiTorusFn k hm g₂ ω - (phiTorusFn k hm g₂ ω) ^ 2)]
    have hY_dom : Integrable (fun ω => 9 / 2 * (|phiTorusFn k hm g₁ ω| ^ 4 + |phiTorusFn k hm g₂ ω| ^ 4)) μ :=
      ((phiTorusFn_moment_le hR hk hm hlam g₁ hg₁ 4).1.add (phiTorusFn_moment_le hR hk hm hlam g₂ hg₂ 4).1).const_mul (9 / 2)
    have hY_sq_int : Integrable (fun ω => Y ω ^ 2) μ :=
      hY_dom.mono' (hY_meas.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hY_pt ω)
    have hY_sq_bd : ∫ ω, Y ω ^ 2 ∂μ ≤ 9 * (phiMomentConst m lam R 4 * M ^ 4 + 1) := by
      calc ∫ ω, Y ω ^ 2 ∂μ
          ≤ ∫ ω, 9 / 2 * (|phiTorusFn k hm g₁ ω| ^ 4 + |phiTorusFn k hm g₂ ω| ^ 4) ∂μ := integral_mono hY_sq_int hY_dom hY_pt
        _ = 9 / 2 * (∫ ω, |phiTorusFn k hm g₁ ω| ^ 4 ∂μ + ∫ ω, |phiTorusFn k hm g₂ ω| ^ 4 ∂μ) := by
            rw [integral_const_mul, integral_add (phiTorusFn_moment_le hR hk hm hlam g₁ hg₁ 4).1 (phiTorusFn_moment_le hR hk hm hlam g₂ hg₂ 4).1]
        _ ≤ 9 / 2 * (phiMomentConst m lam R 4 * M ^ 4 + phiMomentConst m lam R 4 * M ^ 4) := by
            gcongr
            · exact (phiTorusFn_moment_le hR hk hm hlam g₁ hg₁ 4).2.trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g₁.supNorm_nonneg hg₁M 4) (phiMomentConst_nonneg _ _ _ _))
            · exact (phiTorusFn_moment_le hR hk hm hlam g₂ hg₂ 4).2.trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g₂.supNorm_nonneg hg₂M 4) (phiMomentConst_nonneg _ _ _ _))
        _ ≤ 9 * (phiMomentConst m lam R 4 * M ^ 4 + 1) := by linarith
    have heq2 : torusCubic3 k hm hlam f₂ g₁ - torusCubic3 k hm hlam f₂ g₂ = ∫ ω, X ω * Y ω ∂μ := by
      unfold torusCubic3; rw [← integral_sub (hint3 f₂ g₁ hf₂ hg₁) (hint3 f₂ g₂ hf₂ hg₂)]
      refine integral_congr_ae ((ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le (phiTorusFn_sub_ae k hm g₁ g₂)).mono fun ω hω => ?_)
      dsimp only [X, Y]; rw [hω]; ring
    rw [heq2]
    have hcs2 := integral_mul_cauchy_schwarz hX_meas hY_meas hX_sq_int hY_sq_int
    have hC4_ge1 : Real.sqrt (cubicMomentConst m lam R 4) * Real.sqrt (phiMomentConst m lam R 4) ≤
        cubicMomentConst m lam R 4 * phiMomentConst m lam R 4 := by
      have h1 : 1 ≤ cubicMomentConst m lam R 4 := by
        unfold cubicMomentConst
        have hfac : (1 : ℝ) ≤ ((4 : ℕ).factorial : ℝ) := by norm_num
        have hne : 1 ≤ neuExpBound m lam (((2 * R) ^ 2 : ℝ)) := by
          unfold neuExpBound nelsonExpBound
          exact le_add_of_le_of_nonneg (Real.one_le_exp (by have := neuLogConst_pos hm hlam (((2 * R) ^ 2 : ℝ)); positivity))
            (tsum_nonneg fun _ => by positivity)
        nlinarith [neuExpBound_pos m lam (-(((2 * R) ^ 2 : ℝ)))]
      have h2 : 1 ≤ phiMomentConst m lam R 4 := by
        unfold phiMomentConst
        have hne : 1 ≤ neuExpBound m (2 * lam) 0 := by
          unfold neuExpBound nelsonExpBound
          exact le_add_of_le_of_nonneg (Real.one_le_exp (by have := neuLogConst_pos hm (by positivity : 0 < 2 * lam) 0; positivity))
            (tsum_nonneg fun _ => by positivity)
        have hsq1 : 1 ≤ Real.sqrt (neuExpBound m (2 * lam) 0) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hne
        have hex1 : 1 ≤ Real.exp ((((2 * R) ^ 2 : ℝ) / m) ^ 2) := Real.one_le_exp (sq_nonneg _)
        have hfac : (1 : ℝ) ≤ ((4 : ℕ).factorial : ℝ) := by norm_num
        nlinarith
      have hs1 : Real.sqrt (cubicMomentConst m lam R 4) ≤ cubicMomentConst m lam R 4 := by
        nlinarith [Real.sq_sqrt (cubicMomentConst_nonneg m lam R 4), Real.sqrt_nonneg (cubicMomentConst m lam R 4)]
      have hs2 : Real.sqrt (phiMomentConst m lam R 4) ≤ phiMomentConst m lam R 4 := by
        nlinarith [Real.sq_sqrt (phiMomentConst_nonneg m lam R 4), Real.sqrt_nonneg (phiMomentConst m lam R 4)]
      exact mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by linarith)
    have hY_rhs_nn : 0 ≤ phiMomentConst m lam R 4 * M ^ 4 + 1 := by
      have := phiMomentConst_nonneg m lam R 4; positivity
    have hsq2 : |∫ ω, X ω * Y ω ∂μ| ^ 2 ≤
        (3 * Real.sqrt (cubicMomentConst m lam R 4) * Real.sqrt (phiMomentConst m lam R 4) *
          Real.sqrt (phiMomentConst m lam R 4 * M ^ 4 + 1) * f₂.supNorm * (g₁ - g₂).supNorm) ^ 2 := by
      rw [sq_abs, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (cubicMomentConst_nonneg _ _ _ _), Real.sq_sqrt (phiMomentConst_nonneg _ _ _ _), Real.sq_sqrt hY_rhs_nn]
      calc (∫ ω, X ω * Y ω ∂μ) ^ 2 ≤ (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) := hcs2
        _ ≤ (Real.sqrt (cubicMomentConst m lam R 4) * Real.sqrt (phiMomentConst m lam R 4) * f₂.supNorm ^ 2 * (g₁ - g₂).supNorm ^ 2) *
              (9 * (phiMomentConst m lam R 4 * M ^ 4 + 1)) :=
            mul_le_mul hX_sq_bd hY_sq_bd (integral_nonneg fun _ => sq_nonneg _) (by positivity)
        _ ≤ (cubicMomentConst m lam R 4 * phiMomentConst m lam R 4 * f₂.supNorm ^ 2 * (g₁ - g₂).supNorm ^ 2) *
              (9 * (phiMomentConst m lam R 4 * M ^ 4 + 1)) := by
            gcongr
        _ = _ := by ring
    nlinarith [abs_nonneg (∫ ω, X ω * Y ω ∂μ),
      show 0 ≤ 3 * Real.sqrt (cubicMomentConst m lam R 4) * Real.sqrt (phiMomentConst m lam R 4) *
        Real.sqrt (phiMomentConst m lam R 4 * M ^ 4 + 1) * f₂.supNorm * (g₁ - g₂).supNorm by
        have := f₂.supNorm_nonneg; have := (g₁ - g₂).supNorm_nonneg; positivity]
  calc |torusCubic3 k hm hlam f₁ g₁ - torusCubic3 k hm hlam f₂ g₂|
      = |(torusCubic3 k hm hlam f₁ g₁ - torusCubic3 k hm hlam f₂ g₁) +
         (torusCubic3 k hm hlam f₂ g₁ - torusCubic3 k hm hlam f₂ g₂)| := by ring_nf
    _ ≤ |torusCubic3 k hm hlam f₁ g₁ - torusCubic3 k hm hlam f₂ g₁| +
        |torusCubic3 k hm hlam f₂ g₁ - torusCubic3 k hm hlam f₂ g₂| := abs_add_le _ _
    _ ≤ _ := add_le_add hpart1 hpart2

end

end EverythingIsALie.Bridge.Phi42D
