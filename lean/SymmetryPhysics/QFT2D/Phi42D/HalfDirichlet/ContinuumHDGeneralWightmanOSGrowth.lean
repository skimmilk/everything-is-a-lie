/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanTwoPoint
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletMomentsDecay

/-!
# Unconditional `n`-Point OS Linear Growth (`E0'`) and Multi-Cut `H ≥ |P|` Analytic Continuation

Establishes the unconditional `n`-point analytic foundations for `phi4R2HDSchwinger`
(`∀ n : ℕ`, `m > 0, lam ≥ 0`):

1. **Unconditional `ISO(2)`-Invariant OS Linear Growth (`E0'`) (`phi4R2HDSchwinger_euclidAct_os_linear_growth`):**
   for EVERY `m > 0`, `lam ≥ 0`, and `R ≥ 1`, there exists `A > 0` (independent of `n`, `g`, `θ`, `a`)
   such that for ALL `n : ℕ`, all `g : Fin n → TestFnR2` supported in `[-R, R]²`, and all
   arbitrary Euclidean motions `(θ_i, a_i) ∈ ISO(2)`,
   `|phi4R2HDSchwinger m hm lam hlam n (fun i => (g i).euclidAct (θ i) (a i))| ≤ n! * A^n * ∏ i, (g i).supNorm`.
2. **Unconditional `n`-Point Multi-Cut `H ≥ |P|` Analytic Continuation (`dirHDMultiCutTube_unconditional_npoint`):**
   for EVERY `m > 0`, `lam ≥ 0`, and EVERY split `n = nL + nR`, the `w`-tube across the cut is
   holomorphic on `euclidTube2D` (`H ≥ |P|`), continuous on `closedEuclidTube2D`, bounded uniformly
   in `w` AND in all left/right Euclidean shifts, matches `phi4R2HDSchwinger (nL + nR)` on all
   Euclidean separations, and matches the Minkowski operator expectation on `(i t, a)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section UnconditionalNPointOSBounds

variable {m : ℝ} (hm : 0 < m)

/-! ### 1. Unconditional `ISO(2)`-Invariant OS Linear Growth (`E0'`) for ALL `m > 0, lam ≥ 0` -/

private lemma phi4R2HDSchwinger_smoothBump_le_pos {lam : ℝ} (hlam : 0 < lam)
    {R N : ℕ} (hN : 1 ≤ N) :
    phi4R2HDSchwinger m hm lam hlam.le N (fun _ => TestFnR2.smoothBumpR2 R) ≤
      (N : ℝ) * phiMomentConst m lam (R + 1) N := by
  let b := TestFnR2.smoothBumpR2 R
  have hb_nn : ∀ x, 0 ≤ b.toFun x := TestFnR2.smoothBumpR2_nonneg R
  have hb_supp : b.SupportedIn (R + 1) := TestFnR2.smoothBumpR2_supportedIn R
  have hb_sup : b.supNorm ≤ 1 := b.supNorm_le fun x => by
    rw [abs_of_nonneg (hb_nn x)]; exact TestFnR2.smoothBumpR2_le_one R x
  have hsq : ∀ j : ℕ, IsDirSquare (dirSquare 0 (0, 0) ((j : ℝ) + 1)) := fun j =>
    ⟨0, (0, 0), (j : ℝ) + 1, by positivity, rfl⟩
  have hcof := isCofinal_dirSquare_seq 0 (0, 0)
  have hlim := phi4R2HDSchwinger_tendsto_of_cofinal hm hlam.le hsq hcof N (fun _ => b)
  refine le_of_tendsto hlim (Eventually.of_forall fun j => ?_)
  have hL : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [dirHDSchwingerSet_dirSquare m hm lam hlam.le 0 (0, 0) ((j : ℝ) + 1) hL]
  let k : ℕ := max (4 * (R + 1) + 2) (2 * (j + 2))
  have hk1 : 4 * (R + 1) + 2 ≤ 2 ^ k :=
    (le_max_left _ _).trans (Nat.lt_two_pow_self.le)
  have hk2 : 2 * (R + 1) + 2 ≤ 2 ^ k := by omega
  have hLk : (j : ℝ) + 1 < ((2 ^ k : ℕ) : ℝ) / 2 := by
    have h2j : 2 * (j + 2) ≤ 2 ^ k := (le_max_right _ _).trans Nat.lt_two_pow_self.le
    have h2jr : (2 * (j + 2) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h2j
    linarith
  have h1 := dirHDSchwinger_le_torusSchwinger hm hlam hL hk1 hLk (fun _ : Fin N => b)
    (fun _ x => hb_nn x) (fun _ => hb_supp)
  have h2 := torusSchwinger_abs_le (Nat.le_add_left 1 R) hk2 hm hlam (fun _ : Fin N => b) (fun _ => hb_supp)
  have hN0 : N ≠ 0 := by omega
  simp only [hN0, ↓reduceIte] at h2
  have hsum : ∑ _i : Fin N, b.supNorm ^ N ≤ (N : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (pow_le_one₀ b.supNorm_nonneg hb_sup)
  calc dirHDSchwinger m hm lam hlam.le 0 (0, 0) ((j : ℝ) + 1) hL N (fun _ => b)
      ≤ torusSchwinger k hm hlam N (fun _ => b) := h1
    _ ≤ |torusSchwinger k hm hlam N (fun _ => b)| := le_abs_self _
    _ ≤ phiMomentConst m lam (R + 1) N * ∑ _i : Fin N, b.supNorm ^ N := h2
    _ ≤ phiMomentConst m lam (R + 1) N * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (phiMomentConst_nonneg m lam (R + 1) N)
    _ = (N : ℝ) * phiMomentConst m lam (R + 1) N := mul_comm _ _

private lemma phi4R2HDSchwinger_smoothBump_le_zero {R p : ℕ} (hp : 1 ≤ p) :
    phi4R2HDSchwinger m hm 0 le_rfl (2 * p) (fun _ => TestFnR2.smoothBumpR2 R) ≤
      ((2 * (p : ℝ) - 1) * phi4R2HDSchwinger m hm 0 le_rfl 2 (fun _ => TestFnR2.smoothBumpR2 R)) ^ p := by
  let b := TestFnR2.smoothBumpR2 R
  have hsq : ∀ j : ℕ, IsDirSquare (dirSquare 0 (0, 0) ((j : ℝ) + 1)) := fun j =>
    ⟨0, (0, 0), (j : ℝ) + 1, by positivity, rfl⟩
  have hcof := isCofinal_dirSquare_seq 0 (0, 0)
  have hlimL := phi4R2HDSchwinger_tendsto_of_cofinal hm le_rfl hsq hcof (2 * p) (fun _ => b)
  have hlimR : Tendsto (fun j : ℕ => ((2 * (p : ℝ) - 1) *
        dirHDSchwingerSet m hm 0 le_rfl (dirSquare 0 (0, 0) ((j : ℝ) + 1)) 2 (fun _ => b)) ^ p)
      atTop (𝓝 (((2 * (p : ℝ) - 1) * phi4R2HDSchwinger m hm 0 le_rfl 2 (fun _ => b)) ^ p)) :=
    ((phi4R2HDSchwinger_tendsto_of_cofinal hm le_rfl hsq hcof 2 (fun _ => b)).const_mul _).pow p
  refine le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall fun j => ?_)
  set L : ℝ := (j : ℝ) + 1
  have hL : 0 < L := by positivity
  have hLm : 0 < L * m := mul_pos hL hm
  have h2Lm : 0 < 2 * (L * m) := by positivity
  dsimp only
  rw [dirHDSchwingerSet_dirSquare m hm 0 le_rfl 0 (0, 0) L hL,
    dirHDSchwingerSet_dirSquare m hm 0 le_rfl 0 (0, 0) L hL]
  let μ := gffMeasure (2 * (L * m)) h2Lm
  have hmeas0 : dirHDMeasure m hm L hL 0 le_rfl = μ := by
    unfold dirHDMeasure; simp [dirHDPartition]; rfl
  let g := dirPullback 0 (0, 0) L b
  have hg_m : Measurable g := measurable_dirPullback 0 (0, 0) L b
  have hg_i : IntegrableOn g unitSquare volume := (integrableOn_dirPullback 0 (0, 0) L b).1
  have hg_sq : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume := (integrableOn_dirPullback 0 (0, 0) L b).2
  have hS_eq (d : ℕ) : dirHDSchwinger m hm 0 le_rfl 0 (0, 0) L hL d (fun _ => b) =
      (L ^ 2) ^ d * ∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ d ∂μ := by
    unfold dirHDSchwinger; rw [hmeas0, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    unfold phiDirSquare; rw [mul_pow]
  rw [hS_eq (2 * p), hS_eq 2]
  have hunit_le : ∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ (2 * p) ∂μ ≤
      ((2 * (p : ℝ) - 1) * ∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ 2 ∂μ) ^ p := by
    have hlim := tendsto_dirWickLp (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_sq
    obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) hlim).exists_seq_tendsto_ae
    have hK_le (K : ℕ) : ∫ ω, (dirWick (L * m) K 1 g ω) ^ (2 * p) ∂μ ≤
        ((2 * (p : ℝ) - 1) * ∫ ω, (dirWick (L * m) K 1 g ω) ^ 2 ∂μ) ^ p := by
      have hhc := gff_hypercontractivity_modePoly (2 * (L * m)) h2Lm (posBox2D K) 1 p hp
        (isModePoly_dirWick (L * m) K 1 hg_i)
      simpa using hhc
    have hL2_lim : Tendsto (fun r : ℕ => ∫ ω, (dirWick (L * m) (ns r) 1 g ω) ^ 2 ∂μ)
        atTop (𝓝 (∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ 2 ∂μ)) := by
      have hnorm : Tendsto (fun r : ℕ => ‖dirWickLp (L * m) hLm (ns r) 1 hg_i‖ ^ 2)
          atTop (𝓝 (‖dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_sq‖ ^ 2)) :=
        ((hlim.comp (StrictMono.tendsto_atTop (by assumption))).norm).pow 2
      have hnorm_eq_K (K : ℕ) : ‖dirWickLp (L * m) hLm K 1 hg_i‖ ^ 2 =
          ∫ ω, (dirWick (L * m) K 1 g ω) ^ 2 ∂μ := by
        rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp),
          ENNReal.toReal_ofNat]
        have hcongr : ∫⁻ ω, ‖(dirWickLp (L * m) hLm K 1 hg_i : GFFSample → ℝ) ω‖ₑ ^ (2 : ℝ) ∂μ =
            ∫⁻ ω, ENNReal.ofReal ((dirWick (L * m) K 1 g ω) ^ 2) ∂μ :=
          lintegral_congr_ae ((MemLp.coeFn_toLp (memLp_dirWick (L * m) hLm K 1 hg_i 2 (by simp))).mono
            fun ω hω => by
              dsimp only [dirWickLp] at hω ⊢
              rw [hω, ← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
                Real.norm_eq_abs, sq_abs])
        have hi2 : Integrable (fun ω => (dirWick (L * m) K 1 g ω) ^ 2) μ :=
          (memLp_dirWick (L * m) hLm K 1 hg_i 2 (by simp)).integrable_sq
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun _ => sq_nonneg _),
          ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
          ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
        norm_num
      have hnorm_eq_lim : ‖dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_sq‖ ^ 2 =
          ∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ 2 ∂μ := by
        rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp),
          ENNReal.toReal_ofNat]
        have hcongr : ∫⁻ ω, ‖(dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_sq : GFFSample → ℝ) ω‖ₑ ^ (2 : ℝ) ∂μ =
            ∫⁻ ω, ENNReal.ofReal ((phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ 2) ∂μ :=
          lintegral_congr_ae ((dirWickLimitRep_ae_eq (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_sq).mono
            fun ω hω => by
              change ‖(dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_sq : GFFSample → ℝ) ω‖ₑ ^ (2 : ℝ) =
                ENNReal.ofReal ((dirWickLimitRep (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_sq ω) ^ 2)
              rw [hω, ← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
                Real.norm_eq_abs, sq_abs])
        have hi2 : Integrable (fun ω => (phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ 2) μ :=
          (memLp_phiDirUnit_all (L * m) hLm hg_m hg_i hg_sq 2 (by simp)).integrable_sq
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun _ => sq_nonneg _),
          ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
          ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
        norm_num
      simpa [hnorm_eq_K, hnorm_eq_lim] using hnorm
    have hae_lim : ∀ᵐ ω ∂μ, Tendsto (fun r => ENNReal.ofReal ((dirWick (L * m) (ns r) 1 g ω) ^ (2 * p)))
        atTop (𝓝 (ENNReal.ofReal ((phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ (2 * p)))) := by
      have hc : ∀ r, (dirWickLp (L * m) hLm (ns r) 1 hg_i : GFFSample → ℝ) =ᵐ[μ] dirWick (L * m) (ns r) 1 g :=
        fun r => MemLp.coeFn_toLp (memLp_dirWick (L * m) hLm (ns r) 1 hg_i 2 (by simp))
      filter_upwards [ae_all_iff.mpr hc, hns_ae,
        dirWickLimitRep_ae_eq (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_sq] with ω h1 h2 h3
      have ht : Tendsto (fun r => dirWick (L * m) (ns r) 1 g ω) atTop
          (𝓝 (phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω)) := by
        change Tendsto (fun r => dirWick (L * m) (ns r) 1 g ω) atTop
          (𝓝 (dirWickLimitRep (L * m) hLm (by omega : 1 ≤ 1) hg_m hg_i hg_sq ω))
        rw [h3]; exact h2.congr fun r => h1 r
      exact (ENNReal.continuous_ofReal.tendsto _).comp (ht.pow (2 * p))
    have hfatou : (∫⁻ ω, liminf (fun r : ℕ => ENNReal.ofReal ((dirWick (L * m) (ns r) 1 g ω) ^ (2 * p))) atTop ∂μ) ≤
        liminf (fun r : ℕ => ∫⁻ ω, ENNReal.ofReal ((dirWick (L * m) (ns r) 1 g ω) ^ (2 * p)) ∂μ) atTop :=
      lintegral_liminf_le' (fun r => (ENNReal.measurable_ofReal.comp
        (((memLp_dirWick (L * m) hLm (ns r) 1 hg_i 2 (by simp)).aestronglyMeasurable.measurable_mk).pow_const (2 * p))).aemeasurable.congr
        ((memLp_dirWick (L * m) hLm (ns r) 1 hg_i 2 (by simp)).aestronglyMeasurable.ae_eq_mk.symm.mono fun ω hω => by
          dsimp only [Function.comp_apply]; rw [hω]))
    have hli_eq : (∫⁻ ω, liminf (fun r => ENNReal.ofReal ((dirWick (L * m) (ns r) 1 g ω) ^ (2 * p))) atTop ∂μ) =
        ENNReal.ofReal (∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ (2 * p) ∂μ) := by
      rw [lintegral_congr_ae (hae_lim.mono fun ω hω => hω.liminf_eq)]
      have hi2p : Integrable (fun ω => (phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ (2 * p)) μ :=
        memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all
          (memLp_phiDirUnit_all (L * m) hLm hg_m hg_i hg_sq) (2 * p) 1 (by simp))
      exact (ofReal_integral_eq_lintegral_ofReal hi2p (ae_of_all _ fun ω => by
        dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p)).symm
    have hlim_rhs : Tendsto (fun r => ENNReal.ofReal (((2 * (p : ℝ) - 1) * ∫ ω, (dirWick (L * m) (ns r) 1 g ω) ^ 2 ∂μ) ^ p))
        atTop (𝓝 (ENNReal.ofReal (((2 * (p : ℝ) - 1) * ∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ 2 ∂μ) ^ p))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((hL2_lim.const_mul _).pow p)
    have hstep_enn (r : ℕ) : (∫⁻ ω, ENNReal.ofReal ((dirWick (L * m) (ns r) 1 g ω) ^ (2 * p)) ∂μ) ≤
        ENNReal.ofReal (((2 * (p : ℝ) - 1) * ∫ ω, (dirWick (L * m) (ns r) 1 g ω) ^ 2 ∂μ) ^ p) := by
      have hi := memLp_one_iff_integrable.mp
        (memLp_pow_of_memLp_all (memLp_dirWick (L * m) hLm (ns r) 1 hg_i) (2 * p) 1 (by simp))
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => by
        dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p)]
      exact ENNReal.ofReal_le_ofReal (hK_le (ns r))
    have henn : ENNReal.ofReal (∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ (2 * p) ∂μ) ≤
        ENNReal.ofReal (((2 * (p : ℝ) - 1) * ∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ 2 ∂μ) ^ p) := by
      rw [← hli_eq]
      exact hfatou.trans ((Filter.liminf_le_liminf (Eventually.of_forall hstep_enn)).trans_eq hlim_rhs.liminf_eq)
    have hp1r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (mul_nonneg (by linarith)
      (integral_nonneg fun _ => sq_nonneg _)) p)).mp henn
  calc (L ^ 2) ^ (2 * p) * ∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ (2 * p) ∂μ
      ≤ (L ^ 2) ^ (2 * p) * ((2 * (p : ℝ) - 1) * ∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ 2 ∂μ) ^ p :=
        mul_le_mul_of_nonneg_left hunit_le (by positivity)
    _ = ((2 * (p : ℝ) - 1) * ((L ^ 2) ^ 2 * ∫ ω, (phiDirUnit (L * m) hLm hg_m hg_i hg_sq ω) ^ 2 ∂μ)) ^ p := by
        rw [pow_mul, ← mul_pow]; congr 1; ring

/-- **Unconditional `ISO(2)`-Invariant OS Linear Growth Bound (`E0'`) for ALL `m > 0, lam ≥ 0`:**
for every `R ≥ 1`, there exists `A > 0` (independent of `n`, `g`, `θ`, `a`) such that for EVERY
`n : ℕ`, EVERY `g : Fin n → TestFnR2` supported in `[-R, R]²`, and EVERY `θ : Fin n → ℝ`,
`a : Fin n → ℝ × ℝ`,
`|phi4R2HDSchwinger m hm lam hlam n (fun i => (g i).euclidAct (θ i) (a i))| ≤ n! * A^n * ∏ i, (g i).supNorm`. -/
theorem phi4R2HDSchwinger_euclidAct_os_linear_growth {lam : ℝ} (hlam : 0 ≤ lam) {R : ℕ} (_hR : 1 ≤ R) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (g : Fin n → TestFnR2) (θ : Fin n → ℝ) (a : Fin n → ℝ × ℝ),
      (∀ i, (g i).SupportedIn R) →
      |phi4R2HDSchwinger m hm lam hlam n (fun i => (g i).euclidAct (θ i) (a i))| ≤
        (n.factorial : ℝ) * A ^ n * ∏ i : Fin n, (g i).supNorm := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  -- First obtain a single constant `C₁ ≥ 1` such that `S_{2^k}(b_R)^(1/2^k) ≤ C₁ * 2^k` for all `k ≥ 1`
  have hdy_bd : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ k : ℕ, 1 ≤ k →
      (phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => TestFnR2.smoothBumpR2 R)) ^ (((2 ^ k : ℕ) : ℝ)⁻¹) ≤
        C₁ * ((2 ^ k : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · let S2 := phi4R2HDSchwinger m hm 0 le_rfl 2 (fun _ => TestFnR2.smoothBumpR2 R)
      have hS2_nn : 0 ≤ S2 :=
        dirHDInfSchwinger_nonneg_of_nonneg hMB _ fun _ x => TestFnR2.smoothBumpR2_nonneg R x
      refine ⟨S2 + 1, by linarith, fun k hk => ?_⟩
      let p : ℕ := 2 ^ (k - 1)
      have hp1 : 1 ≤ p := Nat.one_le_pow _ _ (by norm_num)
      have h2p : 2 * p = 2 ^ k := by
        dsimp only [p]; rw [← pow_succ', Nat.sub_add_cancel hk]
      have hle := phi4R2HDSchwinger_smoothBump_le_zero hm (R := R) hp1
      rw [h2p] at hle
      have hnn : 0 ≤ phi4R2HDSchwinger m hm 0 le_rfl (2 ^ k) (fun _ => TestFnR2.smoothBumpR2 R) :=
        dirHDInfSchwinger_nonneg_of_nonneg hMB _ fun _ x => TestFnR2.smoothBumpR2_nonneg R x
      have hNpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      have hrp := Real.rpow_le_rpow hnn hle (inv_nonneg.mpr hNpos.le)
      have hp_eq : ((p : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ)⁻¹) = (1 / 2 : ℝ) := by
        have hcast : ((2 ^ k : ℕ) : ℝ) = 2 * ((p : ℕ) : ℝ) := by exact_mod_cast h2p.symm
        rw [hcast]; field_simp [(Nat.cast_pos.mpr hp1).ne']
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by
        have hp1r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
        exact mul_nonneg (by linarith) hS2_nn), hp_eq] at hrp
      refine hrp.trans ?_
      have h1 : (2 * (p : ℝ) - 1) * S2 ≤ ((S2 + 1) * ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
        have hcast : ((2 ^ k : ℕ) : ℝ) = 2 * (p : ℝ) := by exact_mod_cast h2p.symm
        have h2k_ge : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ^ 1 ≤ 2 ^ k from Nat.pow_le_pow_right (by norm_num) hk)
        have hS2_le : S2 ≤ (S2 + 1) ^ 2 := by nlinarith [sq_nonneg S2]
        have h2p_le : 2 * (p : ℝ) - 1 ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 := by nlinarith
        have hp1r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
        rw [mul_pow]
        exact mul_le_mul h2p_le hS2_le hS2_nn (by positivity) |>.trans_eq (mul_comm _ _)
      have hnn_lhs : 0 ≤ (2 * (p : ℝ) - 1) * S2 := by
        have hp1r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
        exact mul_nonneg (by linarith) hS2_nn
      calc ((2 * (p : ℝ) - 1) * S2) ^ (1 / 2 : ℝ)
          ≤ (((S2 + 1) * ((2 ^ k : ℕ) : ℝ)) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hnn_lhs h1 (by norm_num)
        _ = (S2 + 1) * ((2 ^ k : ℕ) : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    · let C₀ : ℝ := max 1 (2 * (Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((((2 * (R + 1 : ℕ)) ^ 2 : ℝ) / m) ^ 2)))
      have hC₀ : 1 ≤ C₀ := le_max_left _ _
      refine ⟨2 * C₀, by linarith, fun k hk => ?_⟩
      set N : ℕ := 2 ^ k
      have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (by norm_num)
      have hle := phi4R2HDSchwinger_smoothBump_le_pos hm hlam_pos (R := R) hN1
      have hfac_le : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
      have hC_le : C₀ ≤ C₀ ^ N := le_self_pow₀ hC₀ (by omega)
      have hpow_le : (N : ℝ) * phiMomentConst m lam (R + 1) N ≤ (2 * C₀ * (N : ℝ)) ^ N := by
        unfold phiMomentConst
        have h1 : 2 * (Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((((2 * (R + 1 : ℕ)) ^ 2 : ℝ) / m) ^ 2)) ≤ C₀ :=
          le_max_right _ _
        calc (N : ℝ) * ((N.factorial : ℝ) * (2 * (Real.sqrt (neuExpBound m (2 * lam) 0) *
                Real.exp ((((2 * (R + 1 : ℕ)) ^ 2 : ℝ) / m) ^ 2))))
            ≤ (2 : ℝ) ^ N * ((N : ℝ) ^ N * C₀ ^ N) := by
              have h2 : (N.factorial : ℝ) * (2 * (Real.sqrt (neuExpBound m (2 * lam) 0) *
                  Real.exp ((((2 * (R + 1 : ℕ)) ^ 2 : ℝ) / m) ^ 2))) ≤ (N : ℝ) ^ N * C₀ ^ N :=
                mul_le_mul hfac_le (h1.trans hC_le) (by positivity) (by positivity)
              exact mul_le_mul hN_le h2 (by positivity) (by positivity)
          _ = (2 * C₀ * (N : ℝ)) ^ N := by rw [mul_pow, mul_pow]; ring
      have hnn : 0 ≤ phi4R2HDSchwinger m hm lam hlam N (fun _ => TestFnR2.smoothBumpR2 R) :=
        dirHDInfSchwinger_nonneg_of_nonneg hMB _ fun _ x => TestFnR2.smoothBumpR2_nonneg R x
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hrp := Real.rpow_le_rpow hnn (hle.trans hpow_le) (inv_nonneg.mpr hNpos.le)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hNpos.ne', Real.rpow_one] at hrp
      exact hrp
  obtain ⟨C₁, hC₁, hdy⟩ := hdy_bd
  refine ⟨2 * Real.exp 1 * C₁, by positivity, fun n g θ a hg => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h0 : phi4R2HDSchwinger m hm lam hlam 0 (fun i => (g i).euclidAct (θ i) (a i)) = 1 := by
      have hsq : ∀ j : ℕ, IsDirSquare (dirSquare 0 (0, 0) ((j : ℝ) + 1)) := fun j =>
        ⟨0, (0, 0), (j : ℝ) + 1, by positivity, rfl⟩
      have hlim := phi4R2HDSchwinger_tendsto_of_cofinal hm hlam hsq (isCofinal_dirSquare_seq 0 (0, 0)) 0
        (fun i => (g i).euclidAct (θ i) (a i))
      have hconst : ∀ j : ℕ, dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((j : ℝ) + 1)) 0
          (fun i => (g i).euclidAct (θ i) (a i)) = 1 := fun j => by
        rw [dirHDSchwingerSet_dirSquare m hm lam hlam 0 (0, 0) ((j : ℝ) + 1) (by positivity)]
        exact dirHDSchwinger_zero m hm lam hlam 0 (0, 0) ((j : ℝ) + 1) (by positivity) _
      exact tendsto_nhds_unique (hlim.congr hconst) tendsto_const_nhds
    simp [h0]
  · let k : ℕ := max 1 (Nat.clog 2 n)
    have hk1 : 1 ≤ k := le_max_left _ _
    have hn_le : n ≤ 2 ^ k := (Nat.le_pow_clog (by norm_num) n).trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    have h2k_le : 2 ^ k ≤ 2 * n := by
      by_cases hn1 : n = 1
      · subst hn1; norm_num [k]
      · have hclog1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
        have hk_eq : k = Nat.clog 2 n := max_eq_right hclog1
        rw [hk_eq]
        have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
          by_contra hnot; push Not at hnot
          have hle := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hnot
          omega
        have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hclog1]
        omega
    have hact := phi4R2HDSchwinger_euclidAct_abs_le hm hlam hk1 hn_le g θ a
    have hterm (i : Fin n) :
        (phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => g i)) ^ (((2 ^ k : ℕ) : ℝ)⁻¹) ≤
          (2 * C₁ * (n : ℝ)) * (g i).supNorm := by
      have hsup := dirHDInfSchwinger_abs_le_prod_supNorm hMB (R := R) (fun _ : Fin (2 ^ k) => g i) (fun _ => hg i)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsup
      have hgi_nn : 0 ≤ phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => g i) := by
        have hsq : ∀ j : ℕ, IsDirSquare (dirSquare 0 (0, 0) ((j : ℝ) + 1)) := fun j =>
          ⟨0, (0, 0), (j : ℝ) + 1, by positivity, rfl⟩
        refine ge_of_tendsto (phi4R2HDSchwinger_tendsto_of_cofinal hm hlam hsq (isCofinal_dirSquare_seq 0 (0, 0))
            (2 ^ k) (fun _ => g i)) (Eventually.of_forall fun j => ?_)
        rw [dirHDSchwingerSet_dirSquare m hm lam hlam 0 (0, 0) ((j : ℝ) + 1) (by positivity)]
        unfold dirHDSchwinger
        refine integral_nonneg fun ω => ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact Even.pow_nonneg (even_two.pow_of_ne_zero (by omega)) _
      have hle_i : phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => g i) ≤
          phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => TestFnR2.smoothBumpR2 R) * (g i).supNorm ^ (2 ^ k) :=
        (le_abs_self _).trans (hsup.trans_eq (mul_comm _ _))
      have hNpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      have hrp := Real.rpow_le_rpow hgi_nn hle_i (inv_nonneg.mpr hNpos.le)
      have hb_nn : 0 ≤ phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => TestFnR2.smoothBumpR2 R) :=
        dirHDInfSchwinger_nonneg_of_nonneg hMB _ fun _ x => TestFnR2.smoothBumpR2_nonneg R x
      rw [Real.mul_rpow hb_nn (pow_nonneg (g i).supNorm_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_mul (g i).supNorm_nonneg, mul_inv_cancel₀ hNpos.ne', Real.rpow_one] at hrp
      have h2kr : ((2 ^ k : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h2k_le
      exact hrp.trans (mul_le_mul_of_nonneg_right
        ((hdy k hk1).trans (by nlinarith)) (g i).supNorm_nonneg)
    have hprod_le : ∏ i : Fin n, (phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => g i)) ^ (((2 ^ k : ℕ) : ℝ)⁻¹) ≤
        (2 * C₁ * (n : ℝ)) ^ n * ∏ i : Fin n, (g i).supNorm := by
      calc ∏ i : Fin n, (phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => g i)) ^ (((2 ^ k : ℕ) : ℝ)⁻¹)
          ≤ ∏ i : Fin n, ((2 * C₁ * (n : ℝ)) * (g i).supNorm) :=
            Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (by
              have hsq : ∀ j : ℕ, IsDirSquare (dirSquare 0 (0, 0) ((j : ℝ) + 1)) := fun j =>
                ⟨0, (0, 0), (j : ℝ) + 1, by positivity, rfl⟩
              refine ge_of_tendsto (phi4R2HDSchwinger_tendsto_of_cofinal hm hlam hsq
                  (isCofinal_dirSquare_seq 0 (0, 0)) (2 ^ k) (fun _ => g i)) (Eventually.of_forall fun j => ?_)
              rw [dirHDSchwingerSet_dirSquare m hm lam hlam 0 (0, 0) ((j : ℝ) + 1) (by positivity)]
              unfold dirHDSchwinger; refine integral_nonneg fun ω => ?_
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact Even.pow_nonneg (even_two.pow_of_ne_zero (by omega)) _) _) (fun i _ => hterm i)
        _ = (2 * C₁ * (n : ℝ)) ^ n * ∏ i : Fin n, (g i).supNorm := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnn_fac : (n : ℝ) ^ n ≤ (n.factorial : ℝ) * (Real.exp 1) ^ n := by
      have h1 := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
      have h2 : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_nat_mul, mul_one]
      rw [h2, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))] at h1
      linarith
    refine hact.trans (hprod_le.trans ?_)
    have hmul : (2 * C₁ * (n : ℝ)) ^ n ≤ (n.factorial : ℝ) * (2 * Real.exp 1 * C₁) ^ n := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow]
      calc (2 : ℝ) ^ n * C₁ ^ n * (n : ℝ) ^ n
          ≤ (2 : ℝ) ^ n * C₁ ^ n * ((n.factorial : ℝ) * (Real.exp 1) ^ n) :=
            mul_le_mul_of_nonneg_left hnn_fac (by positivity)
        _ = (n.factorial : ℝ) * ((2 : ℝ) ^ n * (Real.exp 1) ^ n * C₁ ^ n) := by ring
    exact mul_le_mul_of_nonneg_right hmul (Finset.prod_nonneg fun i _ => (g i).supNorm_nonneg)

/-! ### 2. Unconditional `n`-Point Multi-Cut `H ≥ |P|` Analytic Continuation -/

/-- **Unconditional `n`-Point Multi-Cut `H ≥ |P|` Tube Theorem** for ALL `m > 0, lam ≥ 0` and EVERY
split `n = nL + nR`: across any time-ordered cut, the smeared multi-cut function is holomorphic on
`euclidTube2D` (`H ≥ |P|`), continuous on `closedEuclidTube2D`, bounded uniformly in `w` AND in all
left/right shifts `(tL, aL, tR, aR)`, matches `phi4R2HDSchwinger` on Euclidean separations `(σ, a)`,
and matches the real-time Minkowski operator expectation at `(i t, a)`. -/
theorem dirHDMultiCutTube_unconditional_npoint {lam : ℝ} (hlam : 0 ≤ lam)
    {nL nR k : ℕ} (hk : 1 ≤ k) (hL_le : 2 * nL ≤ 2 ^ k) (hR_le : 2 * nR ≤ 2 ^ k)
    (gL : Fin nL → PosTestFnR2) (gR : Fin nR → PosTestFnR2)
    (tL : Fin nL → ℝ) (htL : ∀ i, 0 ≤ tL i) (aL : Fin nL → ℝ)
    (tR : Fin nR → ℝ) (htR : ∀ i, 0 ≤ tR i) (aR : Fin nR → ℝ) :
    let lL : List PosTestFnR2 := List.ofFn fun i => ((gL i).translateTime (tL i) (htL i)).translateSpace (aL i)
    let lR : List PosTestFnR2 := List.ofFn fun i => ((gR i).translateTime (tR i) (htR i)).translateSpace (aR i)
    let P_L : PosPolyR2 := Finsupp.single lL 1
    let P_R : PosPolyR2 := Finsupp.single lR 1
    DifferentiableOn ℂ (dirHDMultiCutTube hm hlam P_L P_R) euclidTube2D ∧
    ContinuousOn (dirHDMultiCutTube hm hlam P_L P_R) closedEuclidTube2D ∧
    (∀ {w : ℂ × ℂ}, w ∈ closedEuclidTube2D →
      ‖dirHDMultiCutTube hm hlam P_L P_R w‖ ^ 2 ≤
        ((∏ i : Fin nL, (phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => (gL i).fn.reflect1)) ^ (((2 ^ k : ℕ) : ℝ)⁻¹)) *
         (∏ i : Fin nL, (phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => (gL i).fn)) ^ (((2 ^ k : ℕ) : ℝ)⁻¹))) *
        ((∏ i : Fin nR, (phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => (gR i).fn.reflect1)) ^ (((2 ^ k : ℕ) : ℝ)⁻¹)) *
         (∏ i : Fin nR, (phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => (gR i).fn)) ^ (((2 ^ k : ℕ) : ℝ)⁻¹)))) ∧
    (∀ {σ : ℝ} (hσ : 0 ≤ σ) (a : ℝ),
      dirHDMultiCutTube hm hlam P_L P_R ((σ : ℂ), (a : ℂ)) =
        ((dirHDInfOSBilinFun m hm lam hlam P_L (posPolyTimeShift σ hσ (posPolySpaceShift a P_R)) : ℝ) : ℂ)) ∧
    (∀ t a : ℝ,
      let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
      dirHDMultiCutTube hm hlam P_L P_R (I * (t : ℂ), (a : ℂ)) =
        ⟪dirHDOSMkC m hm lam hlam hMB P_L,
          dirHDSpacetimeUnitaryC m hm lam hlam hMB t a (dirHDOSMkC m hm lam hlam hMB P_R)⟫_ℂ) := by
  intro lL lR P_L P_R
  refine ⟨dirHDMultiCutTube_differentiableOn hm hlam P_L P_R,
    dirHDMultiCutTube_continuousOn hm hlam P_L P_R, fun {w} hw => ?_,
    fun {σ} hσ a => dirHDMultiCutTube_euclid_eq hm hlam P_L P_R hσ a,
    fun t a => dirHDMultiCutTube_minkowski_eq hm hlam P_L P_R t a⟩
  have h1 := dirHDMultiCutTube_norm_le hm hlam P_L P_R hw
  have h2 := dirHDOSMkC_monomial_norm_le hm hlam hk hL_le gL tL htL aL
  have h3 := dirHDOSMkC_monomial_norm_le hm hlam hk hR_le gR tR htR aR
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow] at hsq
  exact hsq.trans (mul_le_mul h2 h3 (sq_nonneg _) (le_trans (sq_nonneg _) h2))

end UnconditionalNPointOSBounds

end

end SymmetryPhysics.QFT2D.Phi42D
