/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.PhiSmearedContinuity
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.SpontaneousMagnetization

/-!
# Smooth-Test-Function Long-Range Order on the Periodic Continuum Torus `T²_{2^k}`

Upgrades the unit-cell long-range order bound (`doubleWell_ssb_and_cellAvg_lro`) to the smooth,
compactly supported, nonnegative unit-integral test function `f₀ = cellMollifiedBump (2^r) _ : TestFnR2`:

- `doubleWell_sym_phiTorusFn_lro`: for every `σ ≥ dwSSBThreshold hm hlam`, there exists a smooth
  nonnegative unit-integral `f₀ : TestFnR2` (`SupportedIn 2`) such that for every `a : ℝ × ℝ` and
  every `k ≥ 3` with `2 * max 2 (f₀.translate a).suppRadius + 4 ≤ 2^k`,
  `σ² / 8 ≤ ∫ ω, phiTorusFn k hm f₀ ω * phiTorusFn k hm (f₀.translate a) ω ∂doubleWellMeasure (2^k) ...`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private lemma lro_cs_combine {μ : Measure GFFSample} {X0 Xa SJ0 SJa : GFFSample → ℝ}
    (hX0_m : Measurable X0) (hXa_m : Measurable Xa) (hSJ0_m : Measurable SJ0) (hSJa_m : Measurable SJa)
    (hX0_2 : Integrable (fun ω => (X0 ω) ^ 2) μ) (hXa_2 : Integrable (fun ω => (Xa ω) ^ 2) μ)
    (hD0_int : Integrable (fun ω => (X0 ω - SJ0 ω) ^ 2) μ)
    (hDa_int : Integrable (fun ω => (Xa ω - SJa ω) ^ 2) μ)
    {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hD0_bd : ∫ ω, (X0 ω - SJ0 ω) ^ 2 ∂μ ≤ δ ^ 2)
    (hDa_bd : ∫ ω, (Xa ω - SJa ω) ^ 2 ∂μ ≤ δ ^ 2)
    {c : ℝ} (hSJ_lro : c ≤ ∫ ω, SJ0 ω * SJa ω ∂μ) :
    c ≤ ∫ ω, X0 ω * Xa ω ∂μ + δ * (Real.sqrt (∫ ω, (X0 ω) ^ 2 ∂μ) + Real.sqrt (∫ ω, (Xa ω) ^ 2 ∂μ) + δ) := by
  have hCS_pair : ∀ {U V : GFFSample → ℝ} (hUm : Measurable U) (hVm : Measurable V)
      (hU2 : Integrable (fun ω => (U ω) ^ 2) μ) (hV2 : Integrable (fun ω => (V ω) ^ 2) μ),
      Integrable (fun ω => U ω * V ω) μ ∧
        |∫ ω, U ω * V ω ∂μ| ≤ Real.sqrt (∫ ω, (U ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (V ω) ^ 2 ∂μ) := fun {U V} hUm hVm hU2 hV2 => by
    have hi : Integrable (fun ω => U ω * V ω) μ :=
      (hU2.add hV2).mono' (hUm.mul hVm).aestronglyMeasurable (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_nonneg (|U ω| - |V ω|), abs_mul (U ω) (V ω), sq_abs (U ω), sq_abs (V ω)])
    refine ⟨hi, ?_⟩
    have hcs := integral_mul_cauchy_schwarz hUm hVm hU2 hV2
    have hsq : |∫ ω, U ω * V ω ∂μ| ^ 2 ≤ (Real.sqrt (∫ ω, (U ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (V ω) ^ 2 ∂μ)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      exact hcs
    nlinarith [abs_nonneg (∫ ω, U ω * V ω ∂μ), mul_nonneg (Real.sqrt_nonneg (∫ ω, (U ω) ^ 2 ∂μ)) (Real.sqrt_nonneg (∫ ω, (V ω) ^ 2 ∂μ))]
  have h1 := hCS_pair (U := fun ω => SJ0 ω - X0 ω) (V := Xa) (hSJ0_m.sub hX0_m) hXa_m
    (hD0_int.congr (Eventually.of_forall fun ω => by dsimp only; ring)) hXa_2
  have h2 := hCS_pair (U := X0) (V := fun ω => SJa ω - Xa ω) hX0_m (hSJa_m.sub hXa_m)
    hX0_2 (hDa_int.congr (Eventually.of_forall fun ω => by dsimp only; ring))
  have h3 := hCS_pair (U := fun ω => SJ0 ω - X0 ω) (V := fun ω => SJa ω - Xa ω) (hSJ0_m.sub hX0_m) (hSJa_m.sub hXa_m)
    (hD0_int.congr (Eventually.of_forall fun ω => by dsimp only; ring)) (hDa_int.congr (Eventually.of_forall fun ω => by dsimp only; ring))
  have hX0Xa := hCS_pair hX0_m hXa_m hX0_2 hXa_2
  have hSJ_int : Integrable (fun ω => SJ0 ω * SJa ω) μ :=
    ((hX0Xa.1.add h1.1).add h2.1).add h3.1 |>.congr (Eventually.of_forall fun ω => by dsimp [Pi.add_apply]; ring)
  have h12 : Integrable (fun ω => (SJ0 ω - X0 ω) * Xa ω + X0 ω * (SJa ω - Xa ω)) μ := h1.1.add h2.1
  have hdiff_int : ∫ ω, SJ0 ω * SJa ω ∂μ - ∫ ω, X0 ω * Xa ω ∂μ =
      ∫ ω, (SJ0 ω - X0 ω) * Xa ω ∂μ + ∫ ω, X0 ω * (SJa ω - Xa ω) ∂μ +
        ∫ ω, (SJ0 ω - X0 ω) * (SJa ω - Xa ω) ∂μ := by
    rw [← integral_sub hSJ_int hX0Xa.1, ← integral_add h1.1 h2.1, ← integral_add h12 h3.1]
    exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp [Pi.add_apply]; ring)
  have hsqrt_D0 : Real.sqrt (∫ ω, (SJ0 ω - X0 ω) ^ 2 ∂μ) ≤ δ := by
    rw [show (fun ω => (SJ0 ω - X0 ω) ^ 2) = fun ω => (X0 ω - SJ0 ω) ^ 2 from funext fun _ => by ring]
    exact (Real.sqrt_le_sqrt hD0_bd).trans_eq (Real.sqrt_sq hδ_nn)
  have hsqrt_Da : Real.sqrt (∫ ω, (SJa ω - Xa ω) ^ 2 ∂μ) ≤ δ := by
    rw [show (fun ω => (SJa ω - Xa ω) ^ 2) = fun ω => (Xa ω - SJa ω) ^ 2 from funext fun _ => by ring]
    exact (Real.sqrt_le_sqrt hDa_bd).trans_eq (Real.sqrt_sq hδ_nn)
  have hb1 : |∫ ω, (SJ0 ω - X0 ω) * Xa ω ∂μ| ≤ δ * Real.sqrt (∫ ω, (Xa ω) ^ 2 ∂μ) :=
    h1.2.trans (mul_le_mul_of_nonneg_right hsqrt_D0 (Real.sqrt_nonneg _))
  have hb2 : |∫ ω, X0 ω * (SJa ω - Xa ω) ∂μ| ≤ Real.sqrt (∫ ω, (X0 ω) ^ 2 ∂μ) * δ :=
    h2.2.trans (mul_le_mul_of_nonneg_left hsqrt_Da (Real.sqrt_nonneg _))
  have hb3 : |∫ ω, (SJ0 ω - X0 ω) * (SJa ω - Xa ω) ∂μ| ≤ δ * δ :=
    h3.2.trans (mul_le_mul hsqrt_D0 hsqrt_Da (Real.sqrt_nonneg _) hδ_nn)
  linarith [hSJ_lro, hdiff_int, le_abs_self (∫ ω, (SJ0 ω - X0 ω) * Xa ω ∂μ),
    le_abs_self (∫ ω, X0 ω * (SJa ω - Xa ω) ∂μ), le_abs_self (∫ ω, (SJ0 ω - X0 ω) * (SJa ω - Xa ω) ∂μ)]

/-- **Smooth-Test-Function Long-Range Order on the Continuum Periodic Torus `T²_{2^k}`:**
for every `m > 0`, `lam > 0`, and `σ ≥ dwSSBThreshold hm hlam`, there exists a smooth, compactly
supported, nonnegative unit-integral test function `f₀ : TestFnR2` (`SupportedIn 2`) such that
for EVERY translation `a : ℝ × ℝ` and EVERY `k ≥ 3` with `2 * max 2 (f₀.translate a).suppRadius + 4 ≤ 2^k`,
`σ² / 8 ≤ ∫ ω, phiTorusFn k hm f₀ ω * phiTorusFn k hm (f₀.translate a) ω ∂doubleWellMeasure (2^k) ...`. -/
theorem doubleWell_sym_phiTorusFn_lro {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hσ : dwSSBThreshold hm hlam ≤ σ) :
    ∃ f₀ : TestFnR2, (∀ x : ℝ × ℝ, 0 ≤ f₀.toFun x) ∧ (∫ x : ℝ × ℝ, f₀.toFun x = 1) ∧
      f₀.SupportedIn 2 ∧
      ∀ (a : ℝ × ℝ) {k : ℕ}, 3 ≤ k →
        2 * max 2 (f₀.translate a).suppRadius + 4 ≤ 2 ^ k →
        σ ^ 2 / 8 ≤ ∫ ω, phiTorusFn k hm f₀ ω * phiTorusFn k hm (f₀.translate a) ω
          ∂doubleWellMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam σ := by
  obtain ⟨r, ⟨ha_lo, ha_hi⟩, hssb⟩ := doubleWell_ssb_and_cellAvg_lro hm hlam hσ
  have hσ_res : dwRescaleThreshold hm hlam ≤ σ := (dwSSBThreshold_ge_rescale hm hlam).trans hσ
  obtain ⟨r', ⟨ha'_lo, ha'_hi⟩, _, hforL⟩ := dwRescaleThreshold_spec hm hlam hσ_res
  have hr_eq : r' = r := dyadic_rescale_r_unique ha'_lo ha'_hi ha_lo ha_hi
  subst hr_eq
  let M : ℕ := 2 ^ r'
  have hM : 1 ≤ M := pow2_ge_one r'
  let f₀ : TestFnR2 := cellMollifiedBump M hM
  refine ⟨f₀, cellMollifiedBump_nonneg hM, cellMollifiedBump_integral hM, cellMollifiedBump_supportedIn hM,
    fun a {k} hk hLk => ?_⟩
  let L : ℕ := 2 ^ k
  have hL : 1 ≤ L := pow2_ge_one k
  let N : ℕ := M * L
  have hN : 1 ≤ N := Nat.mul_pos hM hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hLm : 0 < torusMass L m := torusMass_pos hL hm
  have hNm0 : 0 < torusMass N dwRescaleMass := torusMass_pos hN dwRescaleMass_pos
  let μ := doubleWellMeasure L hL m hm lam hlam σ
  let φ0 : GFFSample → ℝ := cellAvgRep N hN dwRescaleMass dwRescaleMass_pos 0 0
  have hlro := (hssb hk).2.2.2
  obtain ⟨_, hmeas_eq, _⟩ := hforL hL
  have hlamN : 0 < (N : ℝ) ^ 2 * (lam / (M : ℝ) ^ 2) := by positivity
  have hμ_eq := hmeas_eq hNm0 hlamN
  -- Show `|a.1| + 5/4 ≤ L/2` and `|a.2| + 5/4 ≤ L/2` from `cellMollifiedBump_pos_at_center`.
  let R_a : ℕ := max 2 (f₀.translate a).suppRadius
  have h2Ra : 2 * (R_a : ℝ) + 4 ≤ (L : ℝ) := by exact_mod_cast hLk
  have ha_center : ∀ c ∈ ({(0, 0), a} : Set (ℝ × ℝ)),
      |c.1| + 5 / 4 ≤ (L : ℝ) / 2 ∧ |c.2| + 5 / 4 ≤ (L : ℝ) / 2 := by
    rintro c (hc | hc)
    · rw [hc]
      have hRa2 : (2 : ℝ) ≤ (R_a : ℝ) := by exact_mod_cast le_max_left 2 (f₀.translate a).suppRadius
      exact ⟨by simp; linarith, by simp; linarith⟩
    · rw [hc]
      have hpos := cellMollifiedBump_pos_at_center hM
      have hsupp_a : (f₀.translate a).SupportedIn (f₀.translate a).suppRadius := (f₀.translate a).supportedIn_suppRadius
      have hnot_out : ¬((a.1 + (2 * (M : ℝ))⁻¹) < -((f₀.translate a).suppRadius : ℝ) ∨
          ((f₀.translate a).suppRadius : ℝ) ≤ a.1 + (2 * (M : ℝ))⁻¹ ∨
          (a.2 + (2 * (M : ℝ))⁻¹) < -((f₀.translate a).suppRadius : ℝ) ∨
          ((f₀.translate a).suppRadius : ℝ) ≤ a.2 + (2 * (M : ℝ))⁻¹) := fun hout => by
        have h0 := hsupp_a (a.1 + (2 * (M : ℝ))⁻¹, a.2 + (2 * (M : ℝ))⁻¹) hout
        simp only [TestFnR2.translate_toFun] at h0
        have heq_pt : (a.1 + (2 * (M : ℝ))⁻¹ - a.1, a.2 + (2 * (M : ℝ))⁻¹ - a.2) =
            ((2 * (M : ℝ))⁻¹, (2 * (M : ℝ))⁻¹) := by ext <;> ring
        rw [heq_pt] at h0; linarith
      push Not at hnot_out
      have hR_le : ((f₀.translate a).suppRadius : ℝ) ≤ (R_a : ℝ) := by exact_mod_cast le_max_right 2 _
      have h2M : (2 * (M : ℝ))⁻¹ ≤ 1 / 2 := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        rw [one_div]; exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith)
      have h2M_nn : 0 ≤ (2 * (M : ℝ))⁻¹ := by positivity
      have ha1 : |a.1| ≤ (L : ℝ) / 2 - 5 / 4 := abs_le.mpr ⟨by linarith [hnot_out.1], by linarith [hnot_out.2.1]⟩
      have ha2 : |a.2| ≤ (L : ℝ) / 2 - 5 / 4 := abs_le.mpr ⟨by linarith [hnot_out.2.2.1], by linarith [hnot_out.2.2.2]⟩
      exact ⟨by linarith, by linarith⟩
  -- For any shift `c` with `|c.i| + 1 ≤ L/2`, `phiSmeared (L² torusEmbed L (cellBoxInd M (· - c))) =ᵐ[μ] φ0 ∘ gffTranslate (c/L)`.
  have hcell_eq : ∀ c : ℝ × ℝ, |c.1| + 1 ≤ (L : ℝ) / 2 → |c.2| + 1 ≤ (L : ℝ) / 2 →
      phiSmeared (torusMass L m) hLm
        (measurable_const.mul (measurable_torusEmbed L ((measurable_cellBoxInd M).comp (measurable_id.sub (measurable_const (a := c))))))
        (by positivity : 0 ≤ (L : ℝ) ^ 2 * (M : ℝ) ^ 2)
        (fun y _ => by
          change |(L : ℝ) ^ 2 * torusEmbed L (fun x => cellBoxInd M (x - c)) y| ≤ (L : ℝ) ^ 2 * (M : ℝ) ^ 2
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          refine mul_le_mul_of_nonneg_left (abs_torusEmbed_le L (fun x => ?_) y) (sq_nonneg _)
          rw [abs_of_nonneg (cellBoxInd_nonneg M _)]; exact cellBoxInd_le M _) =ᵐ[μ]
      fun ω => φ0 (gffTranslate (c.1 / (L : ℝ), c.2 / (L : ℝ)) ω) := fun c hc1 hc2 => by
    let g_c : ℝ × ℝ → ℝ := fun y => (L : ℝ) ^ 2 * torusEmbed L (fun x => cellBoxInd M (x - c)) y
    have hg_m : Measurable g_c := measurable_const.mul (measurable_torusEmbed L ((measurable_cellBoxInd M).comp (measurable_id.sub (measurable_const (a := c)))))
    have hg_bd : ∀ y ∈ unitSquare, |g_c y| ≤ (L : ℝ) ^ 2 * (M : ℝ) ^ 2 := fun y _ => by
      dsimp only [g_c]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left (abs_torusEmbed_le L (fun x => ?_) y) (sq_nonneg _)
      rw [abs_of_nonneg (cellBoxInd_nonneg M _)]; exact cellBoxInd_le M _
    have hmass := phiSmeared_mass_ae_eq hLm hNm0 (by unfold torusCoupling; positivity) hlamN _ _ _ _ hμ_eq hg_m (by positivity) hg_bd
    let sh : ℝ × ℝ := (c.1 / (L : ℝ), c.2 / (L : ℝ))
    have hfr_m : Measurable (fun y : ℝ × ℝ => fractPt (y.1 - sh.1, y.2 - sh.2)) :=
      measurable_fractPt.comp ((measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const))
    have hcomp := wickSmearedLimit_comp_mp hNm0 le_rfl (gffTranslateEquiv sh) (measurePreserving_gffTranslate _ hNm0 sh)
      (measurable_cellInd N 0 0) ((measurable_cellInd N 0 0).comp hfr_m) (sq_nonneg (N : ℝ)) (sq_nonneg (N : ℝ))
      (fun y _ => abs_cellInd_le N 0 0 y) (fun y _ => abs_cellInd_le N 0 0 _)
      (fun K ω => wickSmeared_translate (torusMass N dwRescaleMass) K 1 sh (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ))
        (fun y _ => abs_cellInd_le N 0 0 y) ω)
    have htest := wickSmearedLimit_ae_eq_of_ae_test hNm0 le_rfl hg_m ((measurable_cellInd N 0 0).comp hfr_m)
      (by positivity) (sq_nonneg (N : ℝ)) hg_bd (fun y _ => abs_cellInd_le N 0 0 _) (torusEmbed_cellBoxInd_shift_ae hM hL c hc1 hc2)
    have h2 : phiSmeared (torusMass N dwRescaleMass) hNm0 hg_m (by positivity) hg_bd =ᵐ[μ] fun ω => φ0 (gffTranslate sh ω) := by
      dsimp only [μ]; rw [hμ_eq]; refine ae_dw_of_ae_gff hNm0 hlamN ?_
      filter_upwards [phiSmeared_ae_eq (torusMass N dwRescaleMass) hNm0 hg_m (by positivity) hg_bd, hcomp,
        (measurePreserving_gffTranslate _ hNm0 sh).quasiMeasurePreserving.ae
          (wickLimitRep_ae_eq (torusMass N dwRescaleMass) hNm0 le_rfl (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N 0 0 y))]
        with ω a1 a2 a3
      have a2' : (wickSmearedLimit (torusMass N dwRescaleMass) hNm0 le_rfl (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ))
          (fun y _ => abs_cellInd_le N 0 0 y) : GFFSample → ℝ) (gffTranslate sh ω) =
          (wickSmearedLimit (torusMass N dwRescaleMass) hNm0 le_rfl ((measurable_cellInd N 0 0).comp hfr_m) (sq_nonneg (N : ℝ))
          (fun y _ => abs_cellInd_le N 0 0 _) : GFFSample → ℝ) ω := a2
      dsimp only [φ0, cellAvgRep]; rw [a1, htest, ← a2', a3]
    exact hmass.trans h2
  -- Obtain the `L²(μ)` continuity constant `C_dw`.
  obtain ⟨C_dw, hCdw_nn, hL2_bd⟩ := dw_second_moment_phiSmeared_le hL hm hlam
    (2 * σ ^ 2 * torusCoupling L lam) (σ ^ 4 * torusCoupling L lam)
  let X0 : GFFSample → ℝ := phiTorusFn k hm f₀
  let Xa : GFFSample → ℝ := phiTorusFn k hm (f₀.translate a)
  have hX0_2 := hL2_bd (measurable_torusEmbed L f₀.measurable) f₀.supNorm_nonneg (fun y _ => abs_torusEmbed_le L f₀.abs_le_supNorm y)
  have hXa_2 := hL2_bd (measurable_torusEmbed L (f₀.translate a).measurable) (f₀.translate a).supNorm_nonneg
    (fun y _ => abs_torusEmbed_le L (f₀.translate a).abs_le_supNorm y)
  -- For every `J ≥ 1`, approximate `X0` and `Xa` by finite sums `SJ0` and `SJa`, and show `σ²/8 ≤ ∫ SJ0 * SJa` and `∫ SJ0 * SJa → ∫ X0 * Xa`.
  let K_err : ℝ := 2 * unitBumpR2.supNorm * (M : ℝ) ^ 2
  have hKerr_nn : 0 ≤ K_err := mul_nonneg (mul_nonneg (by norm_num) unitBumpR2.supNorm_nonneg) (sq_nonneg _)
  have happrox : ∀ J : ℕ, 1 ≤ J →
      ∃ e : ℝ, 0 ≤ e ∧ e ≤ (Real.sqrt C_dw * ((L : ℝ) * K_err / (m * (J : ℝ)))) *
        (Real.sqrt (∫ ω, (X0 ω) ^ 2 ∂μ) + Real.sqrt (∫ ω, (Xa ω) ^ 2 ∂μ) +
          Real.sqrt C_dw * ((L : ℝ) * K_err / (m * (J : ℝ)))) ∧
        σ ^ 2 / 8 ≤ ∫ ω, X0 ω * Xa ω ∂μ + e := fun J hJ => by
    have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
    let SJ0 : GFFSample → ℝ := fun ω => ∑ p : Fin J × Fin J, riemannWeight J p * φ0 (gffTranslate ((riemannSubPt J p).1 / (L : ℝ), (riemannSubPt J p).2 / (L : ℝ)) ω)
    let SJa : GFFSample → ℝ := fun ω => ∑ p : Fin J × Fin J, riemannWeight J p * φ0 (gffTranslate (((riemannSubPt J p).1 + a.1) / (L : ℝ), ((riemannSubPt J p).2 + a.2) / (L : ℝ)) ω)
    -- Step A: `σ² / 8 ≤ ∫ SJ0 * SJa ∂μ`.
    have hmp_p : ∀ c : ℝ × ℝ, MeasurePreserving (gffTranslate c) μ μ := fun c => by
      dsimp only [μ]; rw [hμ_eq]; exact measurePreserving_gffTranslate_dw _ hNm0 hlamN _ _ c
    have hφ0_sq_int : Integrable (fun ω => (φ0 ω) ^ 2) μ := by
      have h0 := hL2_bd (measurable_torusEmbed L ((measurable_cellBoxInd M).comp (measurable_id.sub (measurable_const (a := ((0 : ℝ), (0 : ℝ)))))))
        (sq_nonneg (M : ℝ))
        (fun y _ => abs_torusEmbed_le L (fun x => by dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]; rw [abs_of_nonneg (cellBoxInd_nonneg M _)]; exact cellBoxInd_le M _) y)
      have hae0 := hcell_eq (0, 0) (by linarith [(ha_center (0, 0) (Or.inl rfl)).1]) (by linarith [(ha_center (0, 0) (Or.inl rfl)).2])
      have hzero_tr : ∀ ω, gffTranslate ((0 : ℝ) / (L : ℝ), (0 : ℝ) / (L : ℝ)) ω = ω := fun ω => funext fun q => by
        unfold gffTranslate; split_ifs <;> simp
      exact h0.1.congr (hae0.mono fun ω hω => by
        dsimp only at hω ⊢
        rw [hω, hzero_tr ω])
    have hprod_int : ∀ c₁ c₂ : ℝ × ℝ, Integrable (fun ω => φ0 (gffTranslate c₁ ω) * φ0 (gffTranslate c₂ ω)) μ := fun c₁ c₂ => by
      have hi1 := ((hmp_p c₁).integrable_comp_emb (gffTranslateEquiv c₁).measurableEmbedding).mpr hφ0_sq_int
      have hi2 := ((hmp_p c₂).integrable_comp_emb (gffTranslateEquiv c₂).measurableEmbedding).mpr hφ0_sq_int
      refine (hi1.add hi2).mono'
        (((measurable_cellAvgRep _ _ _ _ _ _).comp (measurable_gffTranslate c₁)).mul
         ((measurable_cellAvgRep _ _ _ _ _ _).comp (measurable_gffTranslate c₂))).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, Pi.add_apply]; dsimp only [Function.comp_apply]
          nlinarith [sq_nonneg (|φ0 (gffTranslate c₁ ω)| - |φ0 (gffTranslate c₂ ω)|),
            abs_mul (φ0 (gffTranslate c₁ ω)) (φ0 (gffTranslate c₂ ω)),
            sq_abs (φ0 (gffTranslate c₁ ω)), sq_abs (φ0 (gffTranslate c₂ ω))])
    have hSJ_lro : σ ^ 2 / 8 ≤ ∫ ω, SJ0 ω * SJa ω ∂μ := by
      have hexp : (fun ω => SJ0 ω * SJa ω) = fun ω =>
          ∑ p : Fin J × Fin J, ∑ q : Fin J × Fin J,
            (riemannWeight J p * riemannWeight J q) *
              (φ0 (gffTranslate ((riemannSubPt J p).1 / (L : ℝ), (riemannSubPt J p).2 / (L : ℝ)) ω) *
               φ0 (gffTranslate (((riemannSubPt J q).1 + a.1) / (L : ℝ), ((riemannSubPt J q).2 + a.2) / (L : ℝ)) ω)) := funext fun ω => by
        dsimp only [SJ0, SJa]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hexp, integral_finsetSum _ fun p _ =>
        integrable_finsetSum _ fun q _ => (hprod_int _ _).const_mul _]
      calc σ ^ 2 / 8
          = (∑ p : Fin J × Fin J, riemannWeight J p) * (∑ q : Fin J × Fin J, riemannWeight J q) * (σ ^ 2 / 8) := by
              rw [sum_riemannWeight hJ]; ring
        _ = ∑ p : Fin J × Fin J, ∑ q : Fin J × Fin J, (riemannWeight J p * riemannWeight J q) * (σ ^ 2 / 8) := by
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ ∑ p : Fin J × Fin J, ∫ ω, ∑ q : Fin J × Fin J,
              (riemannWeight J p * riemannWeight J q) *
                (φ0 (gffTranslate ((riemannSubPt J p).1 / (L : ℝ), (riemannSubPt J p).2 / (L : ℝ)) ω) *
                 φ0 (gffTranslate (((riemannSubPt J q).1 + a.1) / (L : ℝ), ((riemannSubPt J q).2 + a.2) / (L : ℝ)) ω)) ∂μ := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [integral_finsetSum _ fun q _ => (hprod_int _ _).const_mul _]
              refine Finset.sum_le_sum fun q _ => ?_
              rw [integral_const_mul]
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (riemannWeight_nonneg J p) (riemannWeight_nonneg J q))
              let cp : ℝ × ℝ := ((riemannSubPt J p).1 / (L : ℝ), (riemannSubPt J p).2 / (L : ℝ))
              let cq : ℝ × ℝ := (((riemannSubPt J q).1 + a.1) / (L : ℝ), ((riemannSubPt J q).2 + a.2) / (L : ℝ))
              have hshift := (hmp_p (-cp.1, -cp.2)).integral_comp (gffTranslateEquiv (-cp.1, -cp.2)).measurableEmbedding
                (fun ω => φ0 (gffTranslate cp ω) * φ0 (gffTranslate cq ω))
              rw [← hshift]
              have hcomp_eq : (fun ω => φ0 (gffTranslate cp (gffTranslate (-cp.1, -cp.2) ω)) *
                  φ0 (gffTranslate cq (gffTranslate (-cp.1, -cp.2) ω))) =
                  fun ω => φ0 ω * φ0 (gffTranslate (cq.1 - cp.1, cq.2 - cp.2) ω) := funext fun ω => by
                rw [gffTranslate_comp_eq, gffTranslate_comp_eq, add_neg_cancel, add_neg_cancel]
                have hz0 : gffTranslate (0, 0) ω = ω := funext fun r => by unfold gffTranslate; split_ifs <;> simp
                rw [hz0]; rfl
              rw [hcomp_eq]; exact hlro (cq.1 - cp.1, cq.2 - cp.2)
    -- Step B: `L²(μ)` error bound on `X0 - SJ0` and `Xa - SJa`.
    have hdiff_L2 : ∀ c : ℝ × ℝ, |c.1| + 5 / 4 ≤ (L : ℝ) / 2 → |c.2| + 5 / 4 ≤ (L : ℝ) / 2 →
        let Xc : GFFSample → ℝ := phiTorusFn k hm (f₀.translate c)
        let SJc : GFFSample → ℝ := fun ω => ∑ p : Fin J × Fin J, riemannWeight J p *
          φ0 (gffTranslate (((riemannSubPt J p).1 + c.1) / (L : ℝ), ((riemannSubPt J p).2 + c.2) / (L : ℝ)) ω)
        Integrable (fun ω => (Xc ω - SJc ω) ^ 2) μ ∧
          ∫ ω, (Xc ω - SJc ω) ^ 2 ∂μ ≤ C_dw * ((L : ℝ) * (K_err / (J : ℝ)) / m) ^ 2 := fun c hc1 hc2 => by
      intro Xc SJc
      let g_p : Fin J × Fin J → ℝ × ℝ → ℝ := fun p y =>
        (L : ℝ) ^ 2 * torusEmbed L (fun x => cellBoxInd M (x - ((riemannSubPt J p).1 + c.1, (riemannSubPt J p).2 + c.2))) y
      have hgp_m : ∀ p, Measurable (g_p p) := fun p =>
        measurable_const.mul (measurable_torusEmbed L ((measurable_cellBoxInd M).comp (measurable_id.sub measurable_const)))
      have hgp_bd : ∀ p, ∀ y ∈ unitSquare, |g_p p y| ≤ (L : ℝ) ^ 2 * (M : ℝ) ^ 2 := fun p y _ => by
        dsimp only [g_p]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left (abs_torusEmbed_le L (fun x => ?_) y) (sq_nonneg _)
        rw [abs_of_nonneg (cellBoxInd_nonneg M _)]; exact cellBoxInd_le M _
      have hsum_w : ∑ p : Fin J × Fin J, |riemannWeight J p| = 1 := by
        simp_rw [abs_of_nonneg (riemannWeight_nonneg J _)]; exact sum_riemannWeight hJ
      have hsum_bd : ∀ y ∈ unitSquare, |∑ p : Fin J × Fin J, riemannWeight J p * g_p p y| ≤
          (∑ p : Fin J × Fin J, |riemannWeight J p|) * ((L : ℝ) ^ 2 * (M : ℝ) ^ 2) := fun y hy => by
        calc |∑ p, riemannWeight J p * g_p p y| ≤ ∑ p, |riemannWeight J p * g_p p y| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p, |riemannWeight J p| * ((L : ℝ) ^ 2 * (M : ℝ) ^ 2) := Finset.sum_le_sum fun p _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgp_bd p y hy) (abs_nonneg _)
          _ = _ := (Finset.sum_mul _ _ _).symm
      have hSJc_ae : phiSmeared (torusMass L m) hLm (Finset.measurable_sum Finset.univ fun p _ => (hgp_m p).const_mul (riemannWeight J p))
          (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) hsum_bd =ᵐ[μ] SJc := by
        have hlin := ae_dw_of_ae_gff hLm (by unfold torusCoupling; positivity : 0 < torusCoupling L lam)
          (b := 2 * σ ^ 2 * torusCoupling L lam) (c := σ ^ 4 * torusCoupling L lam)
          (gff_phiSmeared_finset_sum_ae Finset.univ hLm hgp_m (by positivity) hgp_bd hsum_bd)
        have hp_ae : ∀ p : Fin J × Fin J, phiSmeared (torusMass L m) hLm (hgp_m p) (by positivity) (hgp_bd p) =ᵐ[μ]
            fun ω => φ0 (gffTranslate (((riemannSubPt J p).1 + c.1) / (L : ℝ), ((riemannSubPt J p).2 + c.2) / (L : ℝ)) ω) := fun p => by
          have hpb := riemannSubPt_mem_box hJ p
          have hb1 : |(riemannSubPt J p).1 + c.1| + 1 ≤ (L : ℝ) / 2 :=
            (add_le_add (abs_add_le _ _) le_rfl).trans (by linarith [hpb.1])
          have hb2 : |(riemannSubPt J p).2 + c.2| + 1 ≤ (L : ℝ) / 2 :=
            (add_le_add (abs_add_le _ _) le_rfl).trans (by linarith [hpb.2])
          exact hcell_eq ((riemannSubPt J p).1 + c.1, (riemannSubPt J p).2 + c.2) hb1 hb2
        filter_upwards [hlin, ae_all_iff.mpr hp_ae] with ω h1 h2
        dsimp only [SJc]; rw [h1]; exact Finset.sum_congr rfl fun p _ => by rw [h2 p]
      let h_err : ℝ × ℝ → ℝ := fun y => torusEmbed L (fun x => (f₀.translate c).toFun x - cellRiemannApprox M J (x - c)) y
      have hherr_m : Measurable h_err :=
        measurable_torusEmbed L ((f₀.translate c).measurable.sub
          (Finset.measurable_sum Finset.univ fun p _ => measurable_const.mul
            ((measurable_cellBoxInd M).comp ((measurable_id.sub measurable_const).sub measurable_const))))
      have hherr_bd : ∀ y ∈ unitSquare, |h_err y| ≤ K_err / (J : ℝ) := fun y _ =>
        abs_torusEmbed_le L (fun x => by
          change |f₀.toFun (x - c) - cellRiemannApprox M J (x - c)| ≤ K_err / (J : ℝ)
          exact abs_cellMollifiedBump_sub_riemann_le hM hJ (x - c)) y
      have hL2 := hL2_bd hherr_m (by positivity : 0 ≤ K_err / (J : ℝ)) hherr_bd
      have hXc_sub_ae : (fun ω => Xc ω - SJc ω) =ᵐ[μ]
          phiSmeared (torusMass L m) hLm (hherr_m.const_mul ((L : ℝ) ^ 2)) (by positivity : 0 ≤ (L : ℝ) ^ 2 * (K_err / (J : ℝ)))
            (fun y hy => by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (hherr_bd y hy) (sq_nonneg _)) := by
        let g1 : ℝ × ℝ → ℝ := fun y => (L : ℝ) ^ 2 * torusEmbed L (f₀.translate c).toFun y
        let g2 : ℝ × ℝ → ℝ := fun y => ∑ p : Fin J × Fin J, riemannWeight J p * g_p p y
        have hg1_m : Measurable g1 := (measurable_torusEmbed L (f₀.translate c).measurable).const_mul ((L : ℝ) ^ 2)
        have hg2_m : Measurable g2 := Finset.measurable_sum Finset.univ fun p _ => (hgp_m p).const_mul (riemannWeight J p)
        have hg1_bd : ∀ y ∈ unitSquare, |g1 y| ≤ (L : ℝ) ^ 2 * (f₀.translate c).supNorm := fun y _ => by
          dsimp only [g1]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L (f₀.translate c).abs_le_supNorm y) (sq_nonneg _)
        have hsub_bd : ∀ y ∈ unitSquare, |(fun y => g1 y - g2 y) y| ≤
            (L : ℝ) ^ 2 * (f₀.translate c).supNorm + (∑ p : Fin J × Fin J, |riemannWeight J p|) * ((L : ℝ) ^ 2 * (M : ℝ) ^ 2) := fun y hy =>
          (abs_sub _ _).trans (add_le_add (hg1_bd y hy) (hsum_bd y hy))
        have hsub_ae := ae_dw_of_ae_gff hLm (by unfold torusCoupling; positivity : 0 < torusCoupling L lam)
          (b := 2 * σ ^ 2 * torusCoupling L lam) (c := σ ^ 4 * torusCoupling L lam)
          (gff_phiSmeared_sub_ae hLm hg1_m hg2_m (mul_nonneg (sq_nonneg _) (f₀.translate c).supNorm_nonneg)
            (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) hg1_bd hsum_bd hsub_bd)
        have hMsub_nn : 0 ≤ (L : ℝ) ^ 2 * (f₀.translate c).supNorm +
            (∑ p : Fin J × Fin J, |riemannWeight J p|) * ((L : ℝ) ^ 2 * (M : ℝ) ^ 2) :=
          add_nonneg (mul_nonneg (sq_nonneg _) (f₀.translate c).supNorm_nonneg)
            (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
        have hherr_L_bd : ∀ y ∈ unitSquare, |(L : ℝ) ^ 2 * h_err y| ≤ (L : ℝ) ^ 2 * (K_err / (J : ℝ)) := fun y hy => by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (hherr_bd y hy) (sq_nonneg _)
        have heq_lim := wickSmearedLimit_ae_eq_of_ae_test hLm le_rfl (hg1_m.sub hg2_m) (hherr_m.const_mul ((L : ℝ) ^ 2))
          hMsub_nn (by positivity : 0 ≤ (L : ℝ) ^ 2 * (K_err / (J : ℝ))) hsub_bd hherr_L_bd
          (Eventually.of_forall fun y => by
            change g1 y - g2 y = (L : ℝ) ^ 2 * h_err y
            dsimp only [g1, g2, g_p, h_err, torusEmbed, cellRiemannApprox]
            rw [mul_sub ((L : ℝ) ^ 2), Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl fun p _ => ?_
            have hpt_sub : (if y.1 ≤ 1 / 2 then (L : ℝ) * y.1 else (L : ℝ) * (y.1 - 1),
                if y.2 ≤ 1 / 2 then (L : ℝ) * y.2 else (L : ℝ) * (y.2 - 1)) -
                ((riemannSubPt J p).1 + c.1, (riemannSubPt J p).2 + c.2) =
                (if y.1 ≤ 1 / 2 then (L : ℝ) * y.1 else (L : ℝ) * (y.1 - 1),
                 if y.2 ≤ 1 / 2 then (L : ℝ) * y.2 else (L : ℝ) * (y.2 - 1)) - c - riemannSubPt J p := by
              ext <;> dsimp <;> ring
            rw [hpt_sub]; ring)
        have hlim_ae : phiSmeared (torusMass L m) hLm (hg1_m.sub hg2_m) hMsub_nn hsub_bd =ᵐ[μ]
            phiSmeared (torusMass L m) hLm (hherr_m.const_mul ((L : ℝ) ^ 2)) (by positivity) hherr_L_bd :=
          ae_dw_of_ae_gff hLm (by unfold torusCoupling; positivity : 0 < torusCoupling L lam)
            (b := 2 * σ ^ 2 * torusCoupling L lam) (c := σ ^ 4 * torusCoupling L lam)
            (by filter_upwards [phiSmeared_ae_eq (torusMass L m) hLm (hg1_m.sub hg2_m) hMsub_nn hsub_bd,
                  phiSmeared_ae_eq (torusMass L m) hLm (hherr_m.const_mul ((L : ℝ) ^ 2)) (by positivity) hherr_L_bd] with ω a1 a2
                rw [a1, heq_lim, ← a2])
        filter_upwards [hsub_ae, hSJc_ae, hlim_ae] with ω a1 a2 a3
        dsimp only [Xc, phiTorusFn, phiTorus] at a1 a2 a3 ⊢
        rw [← a3, a1, a2]
      refine ⟨hL2.1.congr (hXc_sub_ae.symm.mono fun ω hω => congrArg (fun x => x ^ 2) hω), ?_⟩
      have hce : ∫ ω, (Xc ω - SJc ω) ^ 2 ∂μ =
          ∫ ω, (phiSmeared (torusMass L m) hLm (hherr_m.const_mul ((L : ℝ) ^ 2))
            (by positivity : 0 ≤ (L : ℝ) ^ 2 * (K_err / (J : ℝ)))
            (fun y hy => by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (hherr_bd y hy) (sq_nonneg _)) ω) ^ 2 ∂μ :=
        integral_congr_ae (hXc_sub_ae.mono fun ω hω => congrArg (fun x => x ^ 2) hω)
      rw [hce]; exact hL2.2
    have hD0 := hdiff_L2 (0, 0) (ha_center (0, 0) (Or.inl rfl)).1 (ha_center (0, 0) (Or.inl rfl)).2
    have hDa := hdiff_L2 a (ha_center a (Or.inr rfl)).1 (ha_center a (Or.inr rfl)).2
    have hf0_tr0 : f₀.translate (0, 0) = f₀ := by ext x; simp [TestFnR2.translate_toFun]
    have hSJ0_eq : (fun ω => ∑ p : Fin J × Fin J, riemannWeight J p *
        φ0 (gffTranslate (((riemannSubPt J p).1 + (0 : ℝ)) / (L : ℝ), ((riemannSubPt J p).2 + (0 : ℝ)) / (L : ℝ)) ω)) = SJ0 := by
      ext ω; exact Finset.sum_congr rfl fun p _ => by simp
    rw [hf0_tr0, hSJ0_eq] at hD0
    let δ := Real.sqrt C_dw * ((L : ℝ) * K_err / (m * (J : ℝ)))
    have hδ_nn : 0 ≤ δ := by positivity
    have hδ_sq : C_dw * ((L : ℝ) * (K_err / (J : ℝ)) / m) ^ 2 = δ ^ 2 := by
      dsimp only [δ]; rw [mul_pow, Real.sq_sqrt hCdw_nn]; ring
    have hSJ0_m : Measurable SJ0 := Finset.measurable_sum Finset.univ fun p _ =>
      measurable_const.mul ((measurable_cellAvgRep _ _ _ _ _ _).comp (measurable_gffTranslate _))
    have hSJa_m : Measurable SJa := Finset.measurable_sum Finset.univ fun p _ =>
      measurable_const.mul ((measurable_cellAvgRep _ _ _ _ _ _).comp (measurable_gffTranslate _))
    exact ⟨δ * (Real.sqrt (∫ ω, (X0 ω) ^ 2 ∂μ) + Real.sqrt (∫ ω, (Xa ω) ^ 2 ∂μ) + δ), by positivity, le_rfl,
      lro_cs_combine (measurable_phiSmeared _ _ _ _ _) (measurable_phiSmeared _ _ _ _ _) hSJ0_m hSJa_m
        hX0_2.1 hXa_2.1 hD0.1 hDa.1 hδ_nn (hD0.2.trans_eq hδ_sq) (hDa.2.trans_eq hδ_sq) hSJ_lro⟩
  -- Let `J → ∞` via `le_of_forall_pos_le_add`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let A : ℝ := Real.sqrt C_dw * ((L : ℝ) * K_err / m)
  let B : ℝ := Real.sqrt (∫ ω, (X0 ω) ^ 2 ∂μ) + Real.sqrt (∫ ω, (Xa ω) ^ 2 ∂μ) + A
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  obtain ⟨J, hJ_gt⟩ := exists_nat_gt (A * B / ε)
  let J1 : ℕ := max 1 J
  have hJ1 : 1 ≤ J1 := le_max_left 1 J
  have hJ1_pos : (0 : ℝ) < (J1 : ℝ) := by exact_mod_cast (by omega : 0 < J1)
  have hJ1_ge1 : (1 : ℝ) ≤ (J1 : ℝ) := by exact_mod_cast hJ1
  obtain ⟨e, _, he_le, hlow⟩ := happrox J1 hJ1
  have hAdiv_le : Real.sqrt C_dw * ((L : ℝ) * K_err / (m * (J1 : ℝ))) = A / (J1 : ℝ) := by
    dsimp only [A]; field_simp [hm.ne', hJ1_pos.ne']
  have hterm_le : A / (J1 : ℝ) * (Real.sqrt (∫ ω, (X0 ω) ^ 2 ∂μ) + Real.sqrt (∫ ω, (Xa ω) ^ 2 ∂μ) + A / (J1 : ℝ)) ≤ ε := by
    have hA1 : A / (J1 : ℝ) ≤ A := div_le_self hA_nn hJ1_ge1
    have h1 : A / (J1 : ℝ) * (Real.sqrt (∫ ω, (X0 ω) ^ 2 ∂μ) + Real.sqrt (∫ ω, (Xa ω) ^ 2 ∂μ) + A / (J1 : ℝ)) ≤
        A * B / (J1 : ℝ) := by
      rw [show A * B / (J1 : ℝ) = (A / (J1 : ℝ)) * B by ring]
      exact mul_le_mul_of_nonneg_left (by dsimp [B]; linarith) (by positivity)
    have h2 : A * B / (J1 : ℝ) ≤ ε := by
      rw [div_le_iff₀ hJ1_pos]
      have hJ_le : (J : ℝ) ≤ (J1 : ℝ) := by exact_mod_cast le_max_right 1 J
      have hlt : A * B / ε < (J1 : ℝ) := hJ_gt.trans_le hJ_le
      have := (div_lt_iff₀ hε).mp hlt; linarith
    exact h1.trans h2
  rw [hAdiv_le] at he_le; linarith

end
