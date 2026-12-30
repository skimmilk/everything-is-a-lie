/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDTorusProd

/-!
# Unconditional Lattice-to-Continuum Periodic Torus Schwinger Convergence

Proves that the discrete periodic torus `φ⁴₂` Schwinger functions on `T²_{2^k, δ_r}` converge
unconditionally to the continuum periodic torus Schwinger functions `torusSchwinger k hm hlam n f`
as the lattice spacing `δ_r = 2^k / N_r → 0`:

1. `tendsto_latTorus_num_torus`: convergence of the lattice periodic torus `n`-point numerator
   (and partition function at `n = 0`) to the continuum torus numerator on `T²_{2^k}`.
2. `tendsto_latTorusSchwinger_torusSchwinger`: convergence of `latHDSchwinger ... 0 Finset.univ`
   to `torusSchwinger k hm hlam n f` for every `k : ℕ`, `m > 0`, `lam > 0`, `N r → ∞`, and
   `f : Fin n → TestFnR2` supported in `(0, 2^k / 2)²`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

private lemma lat_factor_pow_4n_le {L m M_f : ℝ} (hL : 0 < L) (hm : 0 < m) (hMf : 0 ≤ M_f)
    {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {g : Fin N × Fin N → ℝ} (hg : ∀ x, |g x| ≤ M_f) :
    Integrable (fun ω => (latWickSmeared L m N N 1 g ω) ^ (4 * n)) (gffMeasure 1 zero_lt_one) ∧
      ∫ ω, (latWickSmeared L m N N 1 g ω) ^ (4 * n) ∂gffMeasure 1 zero_lt_one ≤
        ((4 * (n : ℝ)) * (L * M_f / m) ^ 2) ^ (2 * n) + 1 := by
  cases n with
  | zero => exact ⟨integrable_const _, by simp [probReal_univ]⟩
  | succ d =>
    have hp1 : 1 ≤ 2 * (d + 1) := by omega
    have hpoly := isModePoly_latWickSmeared L m N N 1 g
    have hhc := gff_hypercontractivity_modePoly 1 zero_lt_one (latFreq2D N) 1 (2 * (d + 1)) hp1 hpoly
    have hint : Integrable (fun ω => (latWickSmeared L m N N 1 g ω) ^ (4 * (d + 1))) (gffMeasure 1 zero_lt_one) :=
      memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_of_isModePoly_gff1 hpoly) (4 * (d + 1)) 1 (by simp))
    have hL2 := latWickSmeared_one_L2_le hL hm hN g hMf hg
    rw [show 2 * (2 * (d + 1)) = 4 * (d + 1) by ring, pow_one] at hhc
    refine ⟨hint, hhc.trans ?_⟩
    have hpos1 : (0 : ℝ) ≤ 2 * ((2 * (d + 1) : ℕ) : ℝ) - 1 := by push_cast; linarith
    have hmul : (2 * ((2 * (d + 1) : ℕ) : ℝ) - 1) * ∫ ω, (latWickSmeared L m N N 1 g ω) ^ 2 ∂gffMeasure 1 zero_lt_one ≤
        (4 * ((d + 1 : ℕ) : ℝ)) * (L * M_f / m) ^ 2 :=
      mul_le_mul (by push_cast; linarith) hL2 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    exact (pow_le_pow_left₀ (mul_nonneg hpos1 (integral_nonneg fun _ => sq_nonneg _)) hmul (2 * (d + 1))).trans (by linarith)

private lemma cont_factor_rescale_pow_4n_le {L m M_f : ℝ} (hL : 0 < L) (hm : 0 < m) (hMf : 0 ≤ M_f)
    {N K : ℕ} (hNK : 2 * K + 2 ≤ N) (n : ℕ) {G : ℝ × ℝ → ℝ} (hG : Continuous G)
    (hG_bd : ∀ y ∈ unitSquare, |G y| ≤ M_f) :
    Integrable (fun ω => (L ^ 2 * wickSmeared (L * m) K 1 G (gffRescale (L * m) ω)) ^ (4 * n)) (gffMeasure 1 zero_lt_one) ∧
      ∫ ω, (L ^ 2 * wickSmeared (L * m) K 1 G (gffRescale (L * m) ω)) ^ (4 * n) ∂gffMeasure 1 zero_lt_one ≤
        ((4 * (n : ℝ)) * (L * M_f / m) ^ 2) ^ (2 * n) + 1 := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hpoly := isModePoly_wickSmeared_rescale_one (L := L) (m := m) hNK hG
  have hL2_B : ∫ ω, (L ^ 2 * wickSmeared (L * m) K 1 G (gffRescale (L * m) ω)) ^ 2 ∂gffMeasure 1 zero_lt_one ≤
      (L * M_f / m) ^ 2 := by
    have hm2 : Measurable (fun ω => (L ^ 2 * wickSmeared (L * m) K 1 G ω) ^ 2) := by
      obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared (L * m) K 1 hG.measurable hMf hG_bd
      rw [show (fun ω => (L ^ 2 * wickSmeared (L * m) K 1 G ω) ^ 2) =
          fun ω => (L ^ 2 * ∑ α ∈ I, c α * ∏ p : box2D K, (ω p.1) ^ (α p)) ^ 2 from funext fun ω => by rw [he ω]]
      exact (measurable_const.mul (Finset.measurable_sum I fun β _ => measurable_const.mul
        (Finset.measurable_prod _ fun p _ => (measurable_pi_apply p.1).pow_const (β p)))).pow_const 2
    have hmap : ∫ ω, (L ^ 2 * wickSmeared (L * m) K 1 G (gffRescale (L * m) ω)) ^ 2 ∂gffMeasure 1 zero_lt_one =
        ∫ ω, (L ^ 2 * wickSmeared (L * m) K 1 G ω) ^ 2 ∂gffMeasure (L * m) hLm := by
      rw [← gffMeasure_map_rescale hLm, integral_map (measurable_gffRescale (L * m)).aemeasurable hm2.aestronglyMeasurable]
    rw [hmap, show (fun ω => (L ^ 2 * wickSmeared (L * m) K 1 G ω) ^ 2) =
        fun ω => (L ^ 2) ^ 2 * (wickSmeared (L * m) K 1 G ω) ^ 2 from funext fun _ => mul_pow _ _ 2, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (wickSmeared_one_L2_le hLm K hG.measurable hMf hG_bd) (by positivity)).trans_eq
      (by field_simp [hL.ne', hm.ne'])
  cases n with
  | zero => exact ⟨integrable_const _, by simp [probReal_univ]⟩
  | succ d =>
    have hp1 : 1 ≤ 2 * (d + 1) := by omega
    have hhc := gff_hypercontractivity_modePoly 1 zero_lt_one (latFreq2D N) 1 (2 * (d + 1)) hp1 hpoly
    have hint : Integrable (fun ω => (L ^ 2 * wickSmeared (L * m) K 1 G (gffRescale (L * m) ω)) ^ (4 * (d + 1)))
        (gffMeasure 1 zero_lt_one) :=
      memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_of_isModePoly_gff1 hpoly) (4 * (d + 1)) 1 (by simp))
    rw [show 2 * (2 * (d + 1)) = 4 * (d + 1) by ring, pow_one] at hhc
    refine ⟨hint, hhc.trans ?_⟩
    have hpos1 : (0 : ℝ) ≤ 2 * ((2 * (d + 1) : ℕ) : ℝ) - 1 := by push_cast; linarith
    have hmul : (2 * ((2 * (d + 1) : ℕ) : ℝ) - 1) *
        ∫ ω, (L ^ 2 * wickSmeared (L * m) K 1 G (gffRescale (L * m) ω)) ^ 2 ∂gffMeasure 1 zero_lt_one ≤
        (4 * ((d + 1 : ℕ) : ℝ)) * (L * M_f / m) ^ 2 :=
      mul_le_mul (by push_cast; linarith) hL2_B (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    exact (pow_le_pow_left₀ (mul_nonneg hpos1 (integral_nonneg fun _ => sq_nonneg _)) hmul (2 * (d + 1))).trans (by linarith)

private lemma latTorus_exp4_le {L m lam : ℝ} (hL : 0 < L) (hm : 0 < m) (hlam : 0 ≤ lam)
    {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun ω => Real.exp (-(4 * lam) * latWickSmeared L m N N 4 (fun _ => 1) ω)) (gffMeasure 1 zero_lt_one) ∧
      ∫ ω, Real.exp (-(4 * lam) * latWickSmeared L m N N 4 (fun _ => 1) ω) ∂gffMeasure 1 zero_lt_one ≤
        latNelsonBound L m 0 (4 * lam) := by
  have hnel := latTorus_nelson_shifted_uniform hL hm le_rfl (by positivity : 0 ≤ 4 * lam) hN
    (f := fun _ => 1) (h := fun _ => 0) (fun _ => zero_le_one) (fun _ => le_rfl) (by simp)
  have hmE : Measurable (fun φ => Real.exp (-(4 * lam) * latWickActionShifted L m N (fun _ => 1) (fun _ => 0) φ)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun x _ => measurable_const.mul ((continuous_wickPoly 4 _).measurable.comp (measurable_pi_apply x)))))
  have hpt : (fun ω => Real.exp (-(4 * lam) * latWickSmeared L m N N 4 (fun _ => 1) ω)) =
      fun ω => Real.exp (-(4 * lam) * latWickActionShifted L m N (fun _ => 1) (fun _ => 0) (latTorusField L m N ω)) :=
    funext fun ω => by dsimp only [latWickActionShifted, latWickSmeared, latFullVar, latTorusField]; simp [add_zero]
  rw [hpt]
  refine ⟨(integrable_map_measure hmE.aestronglyMeasurable (measurable_latTorusField L m N).aemeasurable).mp hnel.1, ?_⟩
  rw [← integral_map (measurable_latTorusField L m N).aemeasurable hmE.aestronglyMeasurable]
  exact hnel.2

private lemma contTorus_exp4_rescale_le (k : ℕ) {m lam : ℝ} (hm : 0 < m) (hlam : 0 ≤ lam) (K : ℕ) :
    let L_T : ℝ := ((2 ^ k : ℕ) : ℝ)
    let mL : ℝ := torusMass (2 ^ k) m
    Integrable (fun ω => Real.exp (-(4 * lam) * (L_T ^ 2 * wickAction mL K 4 (gffRescale mL ω)))) (gffMeasure 1 zero_lt_one) ∧
      ∫ ω, Real.exp (-(4 * lam) * (L_T ^ 2 * wickAction mL K 4 (gffRescale mL ω))) ∂gffMeasure 1 zero_lt_one ≤
        nelsonExpBound (nelsonLogConst mL) (max (wickConvConst mL 4) 1) (4 * torusCoupling (2 ^ k) lam) := by
  intro L_T mL
  have hmL : 0 < mL := torusMass_pos (pow2_ge_one k) hm
  have hnel := integrable_exp_neg_wickAction_uniform mL hmL K (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (torusCoupling_nonneg (2 ^ k) hlam))
  have hmE : Measurable (fun ω => Real.exp (-(4 * torusCoupling (2 ^ k) lam) * wickAction mL K 4 ω)) := by
    obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared mL K 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by norm_num)
    have hm4 : Measurable (wickAction mL K 4) := by
      rw [show wickAction mL K 4 = fun ω => ∑ α ∈ I, c α * ∏ p : box2D K, (ω p.1) ^ (α p) from funext he]
      exact Finset.measurable_sum I fun β _ => measurable_const.mul
        (Finset.measurable_prod _ fun p _ => (measurable_pi_apply p.1).pow_const (β p))
    exact Real.continuous_exp.measurable.comp (measurable_const.mul hm4)
  have hpt : (fun ω => Real.exp (-(4 * lam) * (L_T ^ 2 * wickAction mL K 4 (gffRescale mL ω)))) =
      fun ω => Real.exp (-(4 * torusCoupling (2 ^ k) lam) * wickAction mL K 4 (gffRescale mL ω)) :=
    funext fun ω => by dsimp only [torusCoupling, L_T]; congr 1; ring
  rw [hpt]
  rw [← gffMeasure_map_rescale hmL] at hnel
  refine ⟨(integrable_map_measure hmE.aestronglyMeasurable (measurable_gffRescale mL).aemeasurable).mp hnel.1, ?_⟩
  rw [← integral_map (measurable_gffRescale mL).aemeasurable hmE.aestronglyMeasurable]
  exact hnel.2

private lemma contTorus_action_rescale_memLp2 {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (K : ℕ) :
    MemLp (fun ω => L ^ 2 * wickAction (L * m) K 4 (gffRescale (L * m) ω)) 2 (gffMeasure 1 zero_lt_one) := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hiL : MemLp (fun ω => L ^ 2 * wickAction (L * m) K 4 ω) 2 (gffMeasure (L * m) hLm) :=
    (memLp_wickSmeared (L * m) hLm K 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by norm_num) 2 (by simp)).const_mul (L ^ 2)
  have hm4 : Measurable (fun ω => L ^ 2 * wickAction (L * m) K 4 ω) := by
    obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared (L * m) K 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by norm_num)
    rw [show (fun ω => L ^ 2 * wickAction (L * m) K 4 ω) =
        fun ω => L ^ 2 * ∑ α ∈ I, c α * ∏ p : box2D K, (ω p.1) ^ (α p) from funext fun ω => by unfold wickAction; rw [he ω]]
    exact measurable_const.mul (Finset.measurable_sum I fun β _ => measurable_const.mul
      (Finset.measurable_prod _ fun p _ => (measurable_pi_apply p.1).pow_const (β p)))
  rw [← gffMeasure_map_rescale hLm] at hiL
  exact (memLp_map_measure_iff hm4.aestronglyMeasurable (measurable_gffRescale (L * m)).aemeasurable).mp hiL

private lemma latWickConvConst_nonneg' {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (n : ℕ) :
    0 ≤ latWickConvConst L m n := by
  unfold latWickConvConst
  split_ifs with h1
  · exact inv_nonneg.mpr (le_min (sq_nonneg _) (by norm_num))
  · have hcm : 0 ≤ (min ((L * m) ^ 2) 16)⁻¹ := inv_nonneg.mpr (le_min (sq_nonneg _) (by norm_num))
    have hts : 0 ≤ ∑' k : ℤ × ℤ, (SymmetryPhysics.YangMills2D.WhiteNoise.modeWeight k) ^ (-(1 + 1 / (2 * ((n - 1 : ℕ) : ℝ)))) :=
      tsum_nonneg fun k => SymmetryPhysics.YangMills2D.WhiteNoise.modeWeight_rpow_nonneg k _
    positivity

private lemma lat_sub_cont_factor_L4_le {L m M_f η_j δ_fac : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hηj : 0 < η_j) (hη_eq : η_j = Real.sqrt (δ_fac / 9)) (hδ : 0 ≤ δ_fac)
    {N K : ℕ} (hNK : 2 * K + 2 ≤ N)
    {G : ℝ × ℝ → ℝ} (hG : Continuous G) (hG_bd : ∀ y, |G y| ≤ M_f)
    (hK_gt : 4 * L ^ 4 * latWickConvConst L m 1 * M_f ^ 2 / η_j < (K : ℝ) + 1)
    (hfix : ∫ ω, (latWickSmeared L m N K 1 (fun x => G ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ))) ω -
        L ^ 2 * wickSmeared (L * m) K 1 G (gffRescale (L * m) ω)) ^ 2 ∂gffMeasure 1 zero_lt_one < η_j / 4) :
    let A : GFFSample → ℝ := latWickSmeared L m N N 1 (fun x => G ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ)))
    let B : GFFSample → ℝ := fun ω => L ^ 2 * wickSmeared (L * m) K 1 G (gffRescale (L * m) ω)
    Integrable (fun ω => (A ω - B ω) ^ 4) (gffMeasure 1 zero_lt_one) ∧
      ∫ ω, (A ω - B ω) ^ 4 ∂gffMeasure 1 zero_lt_one ≤ δ_fac := by
  intro A B
  have hN1 : 1 ≤ N := by omega
  have hKN : K ≤ N := by omega
  let μ1 := gffMeasure 1 zero_lt_one
  have hpoly := isModePoly_lat_sub_cont_one (L := L) (m := m) hNK
    (fun x => G ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ))) hG
  have hhc := gff_hypercontractivity_modePoly 1 zero_lt_one (latFreq2D N) 1 2 (by omega) hpoly
  have hint : Integrable (fun ω => (A ω - B ω) ^ 4) μ1 :=
    memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_of_isModePoly_gff1 hpoly) 4 1 (by simp))
  let AK : GFFSample → ℝ := latWickSmeared L m N K 1 (fun x => G ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ)))
  have hA_mem : MemLp A 2 μ1 := memLp_of_isModePoly_gff1 (isModePoly_latWickSmeared L m N N 1 _) 2 (by simp)
  have hB_mem : MemLp B 2 μ1 := memLp_of_isModePoly_gff1 (isModePoly_wickSmeared_rescale_one (L := L) (m := m) hNK hG) 2 (by simp)
  have hAK_mem : MemLp AK 2 μ1 := memLp_of_isModePoly_gff1 (isModePoly_latWickSmeared L m N K 1 _) 2 (by simp)
  have hi1 : Integrable (fun ω => (A ω - AK ω) ^ 2) μ1 := (hA_mem.sub hAK_mem).integrable_sq
  have hi2 : Integrable (fun ω => (AK ω - B ω) ^ 2) μ1 := (hAK_mem.sub hB_mem).integrable_sq
  have hi12 : Integrable (fun ω => (A ω - B ω) ^ 2) μ1 := (hA_mem.sub hB_mem).integrable_sq
  have htail : ∫ ω, (A ω - AK ω) ^ 2 ∂μ1 ≤ η_j / 4 := by
    have h1 := integral_latWickSmeared_sub_sq_le hL hm hN1 hKN (by omega : 1 ≤ 1)
      (fun x => G ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ)))
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hL2_g : ((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N,
        (G ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ))) ^ 2 ≤ M_f ^ 2 := by
      have hs : ∑ x : Fin N × Fin N, (G ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ))) ^ 2 ≤ (N : ℝ) ^ 2 * M_f ^ 2 :=
        (Finset.sum_le_sum (s := Finset.univ)
          (f := fun x : Fin N × Fin N => (G ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ))) ^ 2)
          (g := fun _ => M_f ^ 2) fun x _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hG_bd _) 2).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← sq])
      exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by field_simp [hNpos.ne'])
    have hw : 0 ≤ latWickConvConst L m 1 := latWickConvConst_nonneg' hL hm 1
    calc ∫ ω, (A ω - AK ω) ^ 2 ∂μ1
        ≤ L ^ 4 * latWickConvConst L m 1 * M_f ^ 2 * ((K : ℝ) + 1)⁻¹ :=
          h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2_g (by positivity)) (by positivity))
      _ ≤ η_j / 4 := by
          rw [mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
          linarith [(div_lt_iff₀ hηj).mp hK_gt]
  have hL2_AB : ∫ ω, (A ω - B ω) ^ 2 ∂μ1 ≤ η_j := by
    calc ∫ ω, (A ω - B ω) ^ 2 ∂μ1
        ≤ ∫ ω, (2 * (A ω - AK ω) ^ 2 + 2 * (AK ω - B ω) ^ 2) ∂μ1 :=
          integral_mono hi12 ((hi1.const_mul 2).add (hi2.const_mul 2)) fun ω => by
            nlinarith [sq_nonneg ((A ω - AK ω) - (AK ω - B ω))]
      _ = 2 * ∫ ω, (A ω - AK ω) ^ 2 ∂μ1 + 2 * ∫ ω, (AK ω - B ω) ^ 2 ∂μ1 := by
          rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ 2 * (η_j / 4) + 2 * (η_j / 4) := by linarith [htail, hfix]
      _ = η_j := by ring
  refine ⟨hint, hhc.trans ?_⟩
  have h9 : ((2 * (2 : ℝ) - 1) ^ 1 * ∫ ω, (A ω - B ω) ^ 2 ∂μ1) ^ 2 ≤ (3 * η_j) ^ 2 := by
    refine pow_le_pow_left₀ (by norm_num; exact integral_nonneg fun _ => sq_nonneg _) ?_ 2
    norm_num; linarith
  exact h9.trans_eq (by rw [hη_eq, mul_pow, Real.sq_sqrt (by positivity)]; ring)

private lemma lat_sub_cont_action_L2_le {L m ηV : ℝ} (hL : 0 < L) (hm : 0 < m) (hηV : 0 < ηV)
    {N K : ℕ} (hNK : 2 * K + 2 ≤ N)
    (hK_gt : 4 * L ^ 4 * latWickConvConst L m 4 / ηV < (K : ℝ) + 1)
    (hfix : ∫ ω, (latWickSmeared L m N K 4 (fun _ => 1) ω -
        L ^ 2 * wickAction (L * m) K 4 (gffRescale (L * m) ω)) ^ 2 ∂gffMeasure 1 zero_lt_one < ηV / 4) :
    ∫ ω, (latWickSmeared L m N N 4 (fun _ => 1) ω -
        L ^ 2 * wickAction (L * m) K 4 (gffRescale (L * m) ω)) ^ 2 ∂gffMeasure 1 zero_lt_one ≤ ηV := by
  have hN1 : 1 ≤ N := by omega
  have hKN : K ≤ N := by omega
  let μ1 := gffMeasure 1 zero_lt_one
  let Vr := latWickSmeared L m N N 4 (fun _ => 1)
  let VrK := latWickSmeared L m N K 4 (fun _ => 1)
  let VK : GFFSample → ℝ := fun ω => L ^ 2 * wickAction (L * m) K 4 (gffRescale (L * m) ω)
  have hVr_mem : MemLp Vr 2 μ1 := memLp_of_isModePoly_gff1 (isModePoly_latWickSmeared L m N N 4 _) 2 (by simp)
  have hVrK_mem : MemLp VrK 2 μ1 := memLp_of_isModePoly_gff1 (isModePoly_latWickSmeared L m N K 4 _) 2 (by simp)
  have hVK_mem : MemLp VK 2 μ1 := contTorus_action_rescale_memLp2 hL hm K
  have hi1 : Integrable (fun ω => (Vr ω - VrK ω) ^ 2) μ1 := (hVr_mem.sub hVrK_mem).integrable_sq
  have hi2 : Integrable (fun ω => (VrK ω - VK ω) ^ 2) μ1 := (hVrK_mem.sub hVK_mem).integrable_sq
  have hi12 : Integrable (fun ω => (Vr ω - VK ω) ^ 2) μ1 := (hVr_mem.sub hVK_mem).integrable_sq
  have htail : ∫ ω, (Vr ω - VrK ω) ^ 2 ∂μ1 ≤ ηV / 4 := by
    have h1 := integral_latWickSmeared_sub_sq_le hL hm hN1 hKN (by omega : 1 ≤ 4) (fun _ => 1)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have h1_eq : ((N : ℝ) ^ 2)⁻¹ * ∑ _x : Fin N × Fin N, (1 : ℝ) ^ 2 = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, ← sq, one_pow, mul_one, inv_mul_cancel₀ (by positivity)]
    rw [h1_eq, mul_one] at h1
    refine h1.trans ?_
    rw [mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
    linarith [(div_lt_iff₀ hηV).mp hK_gt]
  calc ∫ ω, (Vr ω - VK ω) ^ 2 ∂μ1
      ≤ ∫ ω, (2 * (Vr ω - VrK ω) ^ 2 + 2 * (VrK ω - VK ω) ^ 2) ∂μ1 :=
        integral_mono hi12 ((hi1.const_mul 2).add (hi2.const_mul 2)) fun ω => by
          nlinarith [sq_nonneg ((Vr ω - VrK ω) - (VrK ω - VK ω))]
    _ = 2 * ∫ ω, (Vr ω - VrK ω) ^ 2 ∂μ1 + 2 * ∫ ω, (VrK ω - VK ω) ^ 2 ∂μ1 := by
        rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (ηV / 4) + 2 * (ηV / 4) := by linarith [htail, hfix]
    _ = ηV := by ring

theorem tendsto_latTorus_num_torus (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {N : ℕ → ℕ} (hN1 : ∀ r, 1 ≤ N r) (hNtop : Tendsto N atTop atTop)
    (n : ℕ) (f : Fin n → TestFnR2)
    (hf : ∀ j x, x ∉ Set.Ioo (0 : ℝ) (((2 ^ k : ℕ) : ℝ) / 2) ×ˢ Set.Ioo (0 : ℝ) (((2 ^ k : ℕ) : ℝ) / 2) →
      (f j).toFun x = 0) :
    let L_T : ℝ := ((2 ^ k : ℕ) : ℝ)
    let hLT : 0 < L_T := by positivity
    let mL : ℝ := torusMass (2 ^ k) m
    let hmL : 0 < mL := torusMass_pos (pow2_ge_one k) hm
    Tendsto (fun r => ∫ φ, (∏ j : Fin n, (latSpacing L_T (N r)) ^ 2 *
        ∑ i : ↥(Finset.univ : Finset (Fin (N r) × Fin (N r))),
          (f j).toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D i.1)) * φ i) *
        Real.exp (-lam * latDirWickActionHD L_T m (N r) 0 Finset.univ φ)
        ∂latDirGFFMeasure L_T hLT m hm (N r) (hN1 r) Finset.univ)
      atTop (nhds (∫ ω, (∏ j : Fin n, phiTorusFn k hm (f j) ω) *
        Real.exp (-torusCoupling (2 ^ k) lam * wickActionLimitRep mL hmL ω) ∂gffMeasure mL hmL)) := by
  intro L_T hLT mL hmL
  let μ1 := gffMeasure 1 zero_lt_one
  let μL := gffMeasure mL hmL
  let G : Fin n → ℝ × ℝ → ℝ := fun j y => (f j).toFun (L_T * y.1, L_T * y.2)
  have hG_cont : ∀ j, Continuous (G j) := fun j =>
    (f j).continuous.comp ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd))
  have hG_grid : ∀ r j (x : Fin (N r) × Fin (N r)),
      (f j).toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D x)) =
        G j ((x.1.1 : ℝ) / (N r : ℝ), (x.2.1 : ℝ) / (N r : ℝ)) := fun r j x => by
    dsimp only [G, latticeScale, latSpacing, finToInt2D]; congr 1; ext <;> simp <;> ring
  have hLHS_eq : ∀ r, ∫ φ, (∏ j : Fin n, (latSpacing L_T (N r)) ^ 2 *
        ∑ i : ↥(Finset.univ : Finset (Fin (N r) × Fin (N r))),
          (f j).toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D i.1)) * φ i) *
        Real.exp (-lam * latDirWickActionHD L_T m (N r) 0 Finset.univ φ)
        ∂latDirGFFMeasure L_T hLT m hm (N r) (hN1 r) Finset.univ =
      ∫ ω, (∏ j : Fin n, latWickSmeared L_T m (N r) (N r) 1
          (fun x => G j ((x.1.1 : ℝ) / (N r : ℝ), (x.2.1 : ℝ) / (N r : ℝ))) ω) *
        Real.exp (-lam * latWickSmeared L_T m (N r) (N r) 4 (fun _ => 1) ω) ∂μ1 := fun r => by
    rw [latHDSchwinger_num_univ_zero_eq_gff1 hLT hm (hN1 r) lam n
      (fun j x => (f j).toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D x)))]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    refine congrArg (· * Real.exp (-lam * latWickSmeared L_T m (N r) (N r) 4 (fun _ => 1) ω)) ?_
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1; funext x; exact hG_grid r j x
  simp_rw [hLHS_eq]
  have hcont_K_eq : ∀ K, ∫ ω, (∏ j : Fin n, L_T ^ 2 * wickSmeared mL K 1 (G j) (gffRescale mL ω)) *
        Real.exp (-lam * (L_T ^ 2 * wickAction mL K 4 (gffRescale mL ω))) ∂μ1 =
      ∫ ω, (∏ j : Fin n, L_T ^ 2 * wickSmeared mL K 1 (G j) ω) *
        Real.exp (-torusCoupling (2 ^ k) lam * wickAction mL K 4 ω) ∂μL := fun K => by
    have hF_meas : Measurable fun ω => (∏ j : Fin n, L_T ^ 2 * wickSmeared mL K 1 (G j) ω) *
        Real.exp (-torusCoupling (2 ^ k) lam * wickAction mL K 4 ω) := by
      have hm1 : ∀ j, Measurable (fun ω => L_T ^ 2 * wickSmeared mL K 1 (G j) ω) := fun j => by
        obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared mL K 1 (hG_cont j).measurable (f j).supNorm_nonneg
          (fun y _ => (f j).abs_le_supNorm _)
        rw [show (fun ω => L_T ^ 2 * wickSmeared mL K 1 (G j) ω) =
            fun ω => L_T ^ 2 * ∑ α ∈ I, c α * ∏ p : box2D K, (ω p.1) ^ (α p) from funext fun ω => by rw [he ω]]
        exact measurable_const.mul (Finset.measurable_sum I fun β _ => measurable_const.mul
          (Finset.measurable_prod _ fun p _ => (measurable_pi_apply p.1).pow_const (β p)))
      have hm4 : Measurable (wickAction mL K 4) := by
        obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared mL K 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by norm_num)
        rw [show wickAction mL K 4 = fun ω => ∑ α ∈ I, c α * ∏ p : box2D K, (ω p.1) ^ (α p) from funext he]
        exact Finset.measurable_sum I fun β _ => measurable_const.mul
          (Finset.measurable_prod _ fun p _ => (measurable_pi_apply p.1).pow_const (β p))
      exact (Finset.measurable_prod Finset.univ fun j _ => hm1 j).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hm4))
    dsimp only [μ1, μL]
    rw [← gffMeasure_map_rescale hmL, integral_map (measurable_gffRescale mL).aemeasurable hF_meas.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only [Function.comp_apply, torusCoupling]; congr 2; ring
  let M_f : ℝ := (∑ j : Fin n, (f j).supNorm) + 1
  have hMf_pos : 0 < M_f := by
    dsimp only [M_f]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (f j).supNorm_nonneg]
  have hG_bd : ∀ j y, |G j y| ≤ M_f := fun j y =>
    ((f j).abs_le_supNorm _).trans (by
      have := Finset.single_le_sum (f := fun l : Fin n => (f l).supNorm) (fun _ _ => TestFnR2.supNorm_nonneg _) (Finset.mem_univ j)
      dsimp only [M_f]; linarith)
  set M_fac : ℝ := ((4 * (n : ℝ)) * (L_T * M_f / m) ^ 2) ^ (2 * n) + 1
  have hMfac0 : 0 ≤ M_fac := by positivity
  set M_obs : ℝ := (n : ℝ) * M_fac + 1
  set M_exp : ℝ := max (latNelsonBound L_T m 0 (4 * lam))
    (nelsonExpBound (nelsonLogConst mL) (max (wickConvConst mL 4) 1) (4 * torusCoupling (2 ^ k) lam)) + 1
  have hcont_lim := tendsto_torus_cutoff_num k hm hlam n f hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C1 : ℝ := Real.sqrt (Real.sqrt M_exp) + 1
  set C2 : ℝ := lam * Real.sqrt (Real.sqrt M_obs * Real.sqrt (16 * M_exp)) + 1
  have hC1 : 0 < C1 := by positivity
  have hC2 : 0 < C2 := by positivity
  set ηX : ℝ := (ε / (4 * C1)) ^ 2
  set ηV : ℝ := (ε / (4 * C2)) ^ 2
  have hηX : 0 < ηX := by positivity
  have hηV : 0 < ηV := by positivity
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hcont_lim (ε / 2) (by linarith)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (4 * L_T ^ 4 * latWickConvConst L_T m 4 / ηV)
  set δ_fac : ℝ := (ηX / ((n : ℝ) ^ 2 * Real.sqrt M_obs + 1)) ^ 2
  have hδfac : 0 < δ_fac := by positivity
  set η_j : ℝ := Real.sqrt (δ_fac / 9)
  have hηj : 0 < η_j := by positivity
  obtain ⟨K₃, hK₃⟩ := exists_nat_gt (4 * L_T ^ 4 * latWickConvConst L_T m 1 * M_f ^ 2 / η_j)
  set K : ℕ := max K₁ (max K₂ K₃)
  have hK1_le : K₁ ≤ K := le_max_left _ _
  have hK2_le : K₂ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK3_le : K₃ ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hev_N : ∀ᶠ r in atTop, 2 * K + 2 ≤ N r := hNtop.eventually (eventually_ge_atTop (2 * K + 2))
  have hev_V : ∀ᶠ r in atTop,
      ∫ ω, (latWickSmeared L_T m (N r) K 4 (fun _ => 1) ω - L_T ^ 2 * wickAction mL K 4 (gffRescale mL ω)) ^ 2 ∂μ1 <
        ηV / 4 :=
    (tendsto_latWickSmeared_sub_cont_L2 hLT hm K 4 (G := fun _ => 1) continuous_const hNtop).eventually
      (gt_mem_nhds (by positivity))
  have hev_X : ∀ᶠ r in atTop, ∀ j : Fin n,
      ∫ ω, (latWickSmeared L_T m (N r) K 1 (fun x => G j ((x.1.1 : ℝ) / (N r : ℝ), (x.2.1 : ℝ) / (N r : ℝ))) ω -
        L_T ^ 2 * wickSmeared mL K 1 (G j) (gffRescale mL ω)) ^ 2 ∂μ1 < η_j / 4 :=
    Filter.eventually_all.mpr fun j =>
      (tendsto_latWickSmeared_sub_cont_L2 hLT hm K 1 (hG_cont j) hNtop).eventually (gt_mem_nhds (by positivity))
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp (hev_N.and (hev_V.and hev_X))
  refine ⟨r₀, fun r hr => ?_⟩
  obtain ⟨hNK, hV_fix, hX_fix⟩ := hr₀ r hr
  have hKN : K ≤ N r := by omega
  let A : Fin n → GFFSample → ℝ := fun j ω =>
    latWickSmeared L_T m (N r) (N r) 1 (fun x => G j ((x.1.1 : ℝ) / (N r : ℝ), (x.2.1 : ℝ) / (N r : ℝ))) ω
  let B : Fin n → GFFSample → ℝ := fun j ω => L_T ^ 2 * wickSmeared mL K 1 (G j) (gffRescale mL ω)
  let Vr : GFFSample → ℝ := latWickSmeared L_T m (N r) (N r) 4 (fun _ => 1)
  let VK : GFFSample → ℝ := fun ω => L_T ^ 2 * wickAction mL K 4 (gffRescale mL ω)
  have hApoly : ∀ j, IsModePoly (latFreq2D (N r)) 1 (A j) := fun j => isModePoly_latWickSmeared L_T m (N r) (N r) 1 _
  have hBpoly : ∀ j, IsModePoly (latFreq2D (N r)) 1 (B j) := fun j =>
    isModePoly_wickSmeared_rescale_one (L := L_T) (m := m) hNK (hG_cont j)
  have hAm : ∀ j, AEStronglyMeasurable (A j) μ1 := fun j => (memLp_of_isModePoly_gff1 (hApoly j) 2 (by simp)).aestronglyMeasurable
  have hBm : ∀ j, AEStronglyMeasurable (B j) μ1 := fun j => (memLp_of_isModePoly_gff1 (hBpoly j) 2 (by simp)).aestronglyMeasurable
  have hA4n : ∀ j, Integrable (fun ω => (A j ω) ^ (4 * n)) μ1 ∧ ∫ ω, (A j ω) ^ (4 * n) ∂μ1 ≤ M_fac := fun j =>
    lat_factor_pow_4n_le hLT hm hMf_pos.le (hN1 r) n (fun _ => hG_bd j _)
  have hB4n : ∀ j, Integrable (fun ω => (B j ω) ^ (4 * n)) μ1 ∧ ∫ ω, (B j ω) ^ (4 * n) ∂μ1 ≤ M_fac := fun j =>
    cont_factor_rescale_pow_4n_le hLT hm hMf_pos.le hNK n (hG_cont j) (fun y _ => hG_bd j y)
  have hD4_j : ∀ j, Integrable (fun ω => (A j ω - B j ω) ^ 4) μ1 ∧ ∫ ω, (A j ω - B j ω) ^ 4 ∂μ1 ≤ δ_fac := fun j =>
    lat_sub_cont_factor_L4_le hLT hm hηj rfl hδfac.le hNK (hG_cont j) (hG_bd j)
      (hK₃.trans_le (le_trans (Nat.cast_le.mpr hK3_le) (le_add_of_nonneg_right zero_le_one))) (hX_fix j)
  have hVr_mem : MemLp Vr 2 μ1 := memLp_of_isModePoly_gff1 (isModePoly_latWickSmeared L_T m (N r) (N r) 4 _) 2 (by simp)
  have hVK_mem : MemLp VK 2 μ1 := contTorus_action_rescale_memLp2 hLT hm K
  have hV_L2_le : ∫ ω, (Vr ω - VK ω) ^ 2 ∂μ1 ≤ ηV :=
    lat_sub_cont_action_L2_le hLT hm hηV hNK
      (hK₂.trans_le (le_trans (Nat.cast_le.mpr hK2_le) (le_add_of_nonneg_right zero_le_one))) hV_fix
  have hE4_r := latTorus_exp4_le hLT hm hlam (hN1 r)
  have hE4_K := contTorus_exp4_rescale_le k hm hlam K
  have hE4_r_le : ∫ ω, Real.exp (-(4 * lam) * Vr ω) ∂μ1 ≤ M_exp := by
    have hmx := le_max_left (latNelsonBound L_T m 0 (4 * lam))
      (nelsonExpBound (nelsonLogConst mL) (max (wickConvConst mL 4) 1) (4 * torusCoupling (2 ^ k) lam))
    exact hE4_r.2.trans (hmx.trans (le_add_of_nonneg_right zero_le_one))
  have hE4_K_le : ∫ ω, Real.exp (-(4 * lam) * VK ω) ∂μ1 ≤ M_exp := by
    have hmx := le_max_right (latNelsonBound L_T m 0 (4 * lam))
      (nelsonExpBound (nelsonLogConst mL) (max (wickConvConst mL 4) 1) (4 * torusCoupling (2 ^ k) lam))
    exact hE4_K.2.trans (hmx.trans (le_add_of_nonneg_right zero_le_one))
  have hX4 := integral_prod_pow_four_le_of_L4n hAm hA4n
  have hX'4 := integral_prod_pow_four_le_of_L4n hBm hB4n
  have hstep := abs_integral_prod_exp_sub_le (lam := lam) (M_obs := M_obs) (M_exp := M_exp) hlam
    (Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ => hAm j)
    (Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ => hBm j)
    hVr_mem.aestronglyMeasurable hVK_mem.aestronglyMeasurable
    hX4.1 hX'4.1 hX4.2 hE4_r.1 hE4_K.1 hE4_r_le hE4_K_le hVr_mem.integrable_sq hVK_mem.integrable_sq
  have hXdiff_le : ∫ ω, ((∏ j : Fin n, A j ω) - (∏ j : Fin n, B j ω)) ^ 2 ∂μ1 ≤ ηX := by
    refine (integral_prod_sub_sq_le_of_L4 hAm hBm hMfac0 hA4n hB4n hD4_j).trans ?_
    rw [show Real.sqrt δ_fac = ηX / ((n : ℝ) ^ 2 * Real.sqrt M_obs + 1) from Real.sqrt_sq (by positivity)]
    have hden_pos : 0 < (n : ℝ) ^ 2 * Real.sqrt M_obs + 1 := by positivity
    rw [show (n : ℝ) ^ 2 * (ηX / ((n : ℝ) ^ 2 * Real.sqrt M_obs + 1) * Real.sqrt M_obs) =
        ((n : ℝ) ^ 2 * Real.sqrt M_obs / ((n : ℝ) ^ 2 * Real.sqrt M_obs + 1)) * ηX by ring]
    have hlt1 : (n : ℝ) ^ 2 * Real.sqrt M_obs / ((n : ℝ) ^ 2 * Real.sqrt M_obs + 1) ≤ 1 :=
      (div_le_one hden_pos).mpr (by linarith)
    nlinarith
  have hpart1 : Real.sqrt (∫ ω, ((∏ j : Fin n, A j ω) - (∏ j : Fin n, B j ω)) ^ 2 ∂μ1) * Real.sqrt (Real.sqrt M_exp) ≤ ε / 4 := by
    have hs := (Real.sqrt_le_sqrt hXdiff_le).trans_eq (Real.sqrt_sq (by positivity))
    calc _ ≤ (ε / (4 * C1)) * C1 := mul_le_mul hs (by dsimp only [C1]; linarith) (Real.sqrt_nonneg _) (by positivity)
      _ = ε / 4 := by field_simp [hC1.ne']
  have hpart2 : lam * Real.sqrt (Real.sqrt M_obs * Real.sqrt (16 * M_exp)) * Real.sqrt (∫ ω, (Vr ω - VK ω) ^ 2 ∂μ1) ≤ ε / 4 := by
    have hs := (Real.sqrt_le_sqrt hV_L2_le).trans_eq (Real.sqrt_sq (by positivity))
    calc _ ≤ C2 * (ε / (4 * C2)) := mul_le_mul (by dsimp only [C2]; linarith) hs (Real.sqrt_nonneg _) hC2.le
      _ = ε / 4 := by field_simp [hC2.ne']
  have hd1 : dist (∫ ω, (∏ j : Fin n, A j ω) * Real.exp (-lam * Vr ω) ∂μ1)
      (∫ ω, (∏ j : Fin n, B j ω) * Real.exp (-lam * VK ω) ∂μ1) ≤ ε / 2 := by
    rw [Real.dist_eq]
    exact hstep.trans ((add_le_add hpart1 hpart2).trans_eq (by ring))
  have hd2 := hK₁ K hK1_le
  rw [← hcont_K_eq K] at hd2
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hd1 hd2).trans_eq (by ring))

/-- **Unconditional Lattice-to-Continuum Periodic Torus Schwinger Convergence:**
for every `k : ℕ`, `m > 0`, `lam > 0`, `N r → ∞`, and `f : Fin n → TestFnR2` supported in
`(0, 2^k / 2)²`, the discrete periodic torus Schwinger function `latHDSchwinger ... 0 Finset.univ`
converges unconditionally to `torusSchwinger k hm hlam n f`. -/
theorem tendsto_latTorusSchwinger_torusSchwinger (k : ℕ) {m : ℝ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) {N : ℕ → ℕ} (hN1 : ∀ r, 1 ≤ N r) (hNtop : Tendsto N atTop atTop)
    (n : ℕ) (f : Fin n → TestFnR2)
    (hf : ∀ j x, x ∉ Set.Ioo (0 : ℝ) (((2 ^ k : ℕ) : ℝ) / 2) ×ˢ Set.Ioo (0 : ℝ) (((2 ^ k : ℕ) : ℝ) / 2) →
      (f j).toFun x = 0) :
    let L_T : ℝ := ((2 ^ k : ℕ) : ℝ)
    let hLT : 0 < L_T := by positivity
    Tendsto (fun r => latHDSchwinger L_T hLT m hm (N r) (hN1 r) lam 0 Finset.univ
        (fun j x => (f j).toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D x))))
      atTop (nhds (torusSchwinger k hm hlam n f)) := by
  intro L_T hLT
  have hnum := tendsto_latTorus_num_torus k hm hlam.le hN1 hNtop n f hf
  have hden := tendsto_latTorus_num_torus k hm hlam.le hN1 hNtop 0 Fin.elim0 (fun j => Fin.elim0 j)
  have hZpos : 0 < torusPartition (2 ^ k) (pow2_ge_one k) m hm lam :=
    lt_of_lt_of_le zero_lt_one (one_le_torusPartition (2 ^ k) (pow2_ge_one k) m hm hlam.le)
  have hden' : Tendsto (fun r => latHDPartition L_T hLT m hm (N r) (hN1 r) lam 0 Finset.univ)
      atTop (nhds (torusPartition (2 ^ k) (pow2_ge_one k) m hm lam)) := by
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, latHDPartition, torusPartition, phi4Partition] using hden
  have hquot := hnum.div hden' hZpos.ne'
  have htarget : (∫ ω, (∏ j : Fin n, phiTorusFn k hm (f j) ω) *
        Real.exp (-torusCoupling (2 ^ k) lam * wickActionLimitRep (torusMass (2 ^ k) m) (torusMass_pos (pow2_ge_one k) hm) ω)
        ∂gffMeasure (torusMass (2 ^ k) m) (torusMass_pos (pow2_ge_one k) hm)) /
      torusPartition (2 ^ k) (pow2_ge_one k) m hm lam =
      torusSchwinger k hm hlam n f := by
    unfold torusSchwinger
    rw [integral_torusMeasure_eq (2 ^ k) (pow2_ge_one k) m hm hlam.le, div_eq_inv_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  rw [htarget] at hquot
  refine hquot.congr' ?_
  filter_upwards [hden'.eventually (lt_mem_nhds hZpos)] with r hZr
  let μD := latDirGFFMeasure L_T hLT m hm (N r) (hN1 r) Finset.univ
  let F : (↥(Finset.univ : Finset (Fin (N r) × Fin (N r))) → ℝ) → ℝ := fun φ =>
    ∏ j : Fin n, (latSpacing L_T (N r)) ^ 2 * ∑ i : ↥(Finset.univ : Finset (Fin (N r) × Fin (N r))),
      (f j).toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D i.1)) * φ i
  let Z := latHDPartition L_T hLT m hm (N r) (hN1 r) lam 0 Finset.univ
  change (∫ φ, F φ * Real.exp (-lam * latDirWickActionHD L_T m (N r) 0 Finset.univ φ) ∂μD) / Z =
    ∫ φ, F φ ∂((ENNReal.ofReal Z⁻¹) • μD.withDensity (fun φ => ENNReal.ofReal (Real.exp (-lam * latDirWickActionHD L_T m (N r) 0 Finset.univ φ))))
  have hfm : Measurable (fun φ : ↥(Finset.univ : Finset (Fin (N r) × Fin (N r))) → ℝ =>
      ENNReal.ofReal (Real.exp (-lam * latDirWickActionHD L_T m (N r) 0 Finset.univ φ))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_latDirWickActionHD _ _ _ _ _)))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hZr.le), smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hfm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    div_eq_inv_mul]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

end

end SymmetryPhysics.QFT2D.Phi42D
