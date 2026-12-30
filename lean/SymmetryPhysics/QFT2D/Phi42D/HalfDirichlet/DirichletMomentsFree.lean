/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletMomentsFreeHeat

/-!
# Free-Field (`lam = 0`) Sanity Witness for `DirichletLocalWickMoments`

Proves `dirichletLocalWickMoments_free`: for every mass `m > 0`, the free (`lam = 0`)
Half-Dirichlet measure `dirHDMeasure m hm L hL 0 le_rfl = gffMeasure (2 * L * m)` satisfies
`DirichletLocalWickMoments m hm 0 le_rfl` with explicit `L`-independent constants `C2`, `C3`,
certifying that the `DirichletLocalWickMoments` hypothesis bundle is non-vacuous.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- Free-field `L⁴` moment bound for `L² * dirWickLimitRep (L * m) d (dirPullback f)` (`d ∈ {2, 3}`). -/
private lemma dirWick_free_L4_le {L : ℕ} (hL4 : 4 ≤ L) {m B α ε : ℝ}
    (hm : 0 < m) (hB : 0 ≤ B) (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3)
    {f : TestFnR2} (hf_nn : ∀ x, 0 ≤ f.toFun x)
    (hf_supp : ∀ x, x ∉ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4) → f.toFun x = 0)
    (hf_int : ∫ x : ℝ × ℝ, f.toFun x = α) (hf_bd : ∀ x, f.toFun x ≤ α * (B / ε ^ 2)) :
    let hL : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    let hmL : 0 < (L : ℝ) * m := mul_pos hL hm
    ∫ ω, ((L : ℝ) ^ 2 * dirWickLimitRep ((L : ℝ) * m) hmL (by omega : 1 ≤ d)
        (measurable_dirPullback 0 (0, 0) (L : ℝ) f) (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).1
        (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).2 ω) ^ 4
      ∂dirHDMeasure m hm (L : ℝ) hL 0 le_rfl ≤
      ((3 : ℝ) ^ d * (d.factorial : ℝ) * (9 : ℝ) ^ d) ^ 2 * α ^ 4 *
        (diagBumpConst m B) ^ (2 * d) * ε ^ (-(d : ℝ) / 3) := by
  intro hL hmL
  rw [dirHDMeasure_zero_eq_gff hm hL]
  let ν := gffMeasure (2 * ((L : ℝ) * m)) (by positivity)
  let u := dirPullback 0 (0, 0) (L : ℝ) f
  have hu_nn : ∀ x, 0 ≤ u x := fun x => hf_nn _
  have hu_supp : ∀ x, u x ≠ 0 → x ∈ Set.Icc (1 / 2 : ℝ) (11 / 16) ×ˢ Set.Icc (1 / 2 : ℝ) (11 / 16) := fun x hx => by
    unfold u dirPullback unitToDirSquare euclidIsom at hx; simp only [rot2D_zero, add_zero] at hx
    have hmem : ((L : ℝ) * (x.1 - 1 / 2), (L : ℝ) * (x.2 - 1 / 2)) ∈
        Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
      by_contra hnot; exact hx (hf_supp _ hnot)
    have hL4R : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
    exact ⟨⟨by nlinarith [hmem.1.1], by nlinarith [hmem.1.2]⟩,
      ⟨by nlinarith [hmem.2.1], by nlinarith [hmem.2.2]⟩⟩
  -- Same-cell Green's function bound on the doubled lattice `L2 = 2 * L`
  let L2 : ℕ := 2 * L
  have hL2 : 1 ≤ L2 := by omega
  have hm_eq : 2 * ((L : ℝ) * m) = (L2 : ℝ) * m := by dsimp only [L2]; push_cast; ring
  have hL2_eq : (L2 : ℝ) ^ 2 = 4 * (L : ℝ) ^ 2 := by dsimp only [L2]; push_cast; ring
  let cellF : ℝ × ℝ → ℝ := Set.indicator unitSquare (fun z => f.toFun ((L2 : ℝ) * z.1, (L2 : ℝ) * z.2))
  have hcellF_m : Measurable cellF :=
    (f.measurable.comp ((measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd))).indicator measurableSet_unitSquare
  let v : ℝ × ℝ → ℝ := fun z => α⁻¹ * cellF z
  have hv_m : Measurable v := hcellF_m.const_mul α⁻¹
  have hv_nn : ∀ z, 0 ≤ v z := fun z => mul_nonneg (inv_nonneg.mpr hα.le) (by
    dsimp only [cellF]; by_cases hz : z ∈ unitSquare
    · rw [Set.indicator_of_mem hz]; exact hf_nn _
    · rw [Set.indicator_of_notMem hz])
  have hv_supp : ∀ z, z ∉ innerCell L2 (⟨0, hL2⟩, ⟨0, hL2⟩) → v z = 0 := fun z hz => by
    dsimp only [v, cellF]
    by_cases hzu : z ∈ unitSquare
    · rw [Set.indicator_of_mem hzu, hf_supp]; · rw [mul_zero]
      intro hmem; apply hz; unfold innerCell; simp only [Nat.cast_zero, zero_add, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨by rw [div_le_iff₀ (by positivity)]; linarith [hmem.1.1],
              by rw [le_div_iff₀ (by positivity)]; linarith [hmem.1.2]⟩,
             ⟨by rw [div_le_iff₀ (by positivity)]; linarith [hmem.2.1],
              by rw [le_div_iff₀ (by positivity)]; linarith [hmem.2.2]⟩⟩
    · rw [Set.indicator_of_notMem hzu, mul_zero]
  have hv_bd : ∀ z ∈ unitSquare, v z ≤ B / ε ^ 2 := fun z hz => by
    dsimp only [v, cellF]; rw [Set.indicator_of_mem hz]
    exact (mul_le_mul_of_nonneg_left (hf_bd _) (inv_nonneg.mpr hα.le)).trans_eq (inv_mul_cancel_left₀ hα.ne' _)
  have hv_int : ∫ z in unitSquare, ((L2 : ℝ) ^ 2) * v z = 1 := by
    have hint_f : IntegrableOn (fun z : ℝ × ℝ => (L2 : ℝ) ^ 2 * cellF z) unitSquare volume :=
      (integrableOn_const (C := (L2 : ℝ) ^ 2 * f.supNorm) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        (hcellF_m.const_mul _).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun z hz => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]; dsimp only [cellF]; rw [Set.indicator_of_mem hz]
          exact mul_le_mul_of_nonneg_left (f.abs_le_supNorm _) (sq_nonneg _))
    have hcell_int : ∫ z in unitSquare, (L2 : ℝ) ^ 2 * cellF z = α := by
      rw [integral_unitSquare_eq hint_f]
      have h1d : ∀ φ : ℝ → ℝ, (L2 : ℝ) * ∫ t in (0 : ℝ)..1, φ ((L2 : ℝ) * t) = ∫ s in (0 : ℝ)..(L2 : ℝ), φ s := fun φ => by
        have hc := intervalIntegral.integral_comp_mul_left (f := φ) (a := (0 : ℝ)) (b := 1) (c := (L2 : ℝ)) (by positivity)
        rw [hc, mul_zero, mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      have hbox : ∫ z₁ in (0 : ℝ)..1, ∫ z₂ in (0 : ℝ)..1, (L2 : ℝ) ^ 2 * cellF (z₁, z₂) =
          ∫ x₁ in (0 : ℝ)..(L2 : ℝ), ∫ x₂ in (0 : ℝ)..(L2 : ℝ), f.toFun (x₁, x₂) := by
        have hpt : ∀ z₁ ∈ Set.Icc (0 : ℝ) 1, ∫ z₂ in (0 : ℝ)..1, (L2 : ℝ) ^ 2 * cellF (z₁, z₂) =
            (L2 : ℝ) * ((L2 : ℝ) * ∫ z₂ in (0 : ℝ)..1, f.toFun ((L2 : ℝ) * z₁, (L2 : ℝ) * z₂)) := fun z₁ hz₁ => by
          rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun z₂ hz₂ => ?_
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz₂
          dsimp only [cellF]; rw [Set.indicator_of_mem (show (z₁, z₂) ∈ unitSquare from Set.mk_mem_prod hz₁ hz₂)]; ring
        rw [intervalIntegral.integral_congr (fun z₁ hz₁ => hpt z₁ (by rwa [Set.uIcc_of_le (by norm_num)] at hz₁)),
          intervalIntegral.integral_const_mul]
        have h2 : ∀ z₁ : ℝ, (L2 : ℝ) * ∫ z₂ in (0 : ℝ)..1, f.toFun ((L2 : ℝ) * z₁, (L2 : ℝ) * z₂) =
            ∫ x₂ in (0 : ℝ)..(L2 : ℝ), f.toFun ((L2 : ℝ) * z₁, x₂) := fun z₁ => h1d (fun s => f.toFun ((L2 : ℝ) * z₁, s))
        simp_rw [h2]
        exact h1d (fun s => ∫ x₂ in (0 : ℝ)..(L2 : ℝ), f.toFun (s, x₂))
      rw [hbox, ← hf_int]
      have hL2_ge : (1 : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast hL2
      change _ = ∫ x : ℝ × ℝ, f.toFun x ∂(volume.prod volume)
      rw [MeasureTheory.integral_prod _ f.integrable]
      have h1 : ∀ x₁ : ℝ, ∫ x₂ : ℝ, f.toFun (x₁, x₂) = ∫ x₂ in (0 : ℝ)..(L2 : ℝ), f.toFun (x₁, x₂) := fun x₁ => by
        rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (L2 : ℝ))]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (0 : ℝ) (L2 : ℝ))
          fun x₂ hx₂ => hf_supp (x₁, x₂) fun hm' => hx₂ ⟨by linarith [hm'.2.1], by linarith [hm'.2.2]⟩).symm
      simp_rw [h1]
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (L2 : ℝ))]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (0 : ℝ) (L2 : ℝ)) fun x₁ hx₁ => by
        have h0 : ∀ x₂ : ℝ, f.toFun (x₁, x₂) = 0 := fun x₂ =>
          hf_supp (x₁, x₂) fun hm' => hx₁ ⟨by linarith [hm'.1.1], by linarith [hm'.1.2]⟩
        simp_rw [h0]; simp
    rw [show (fun z => (L2 : ℝ) ^ 2 * v z) = fun z => α⁻¹ * ((L2 : ℝ) ^ 2 * cellF z) from
      funext fun _ => by dsimp only [v]; ring, integral_const_mul, hcell_int, inv_mul_cancel₀ hα.ne']
  have hG_bd : ∫ z in unitSquare, ∫ w in unitSquare,
        ((L2 : ℝ) ^ 2 * v z) * ((L2 : ℝ) ^ 2 * v w) * (unitGreenHeat ((L2 : ℝ) * m) 0 z w) ^ d ≤
      (diagBumpConst m B * ε ^ (-(1 : ℝ) / 6)) ^ d := by
    have hnnI : 0 ≤ ∫ z in unitSquare, ∫ w in unitSquare,
        ((L2 : ℝ) ^ 2 * v z) * ((L2 : ℝ) ^ 2 * v w) * (unitGreenHeat ((L2 : ℝ) * m) 0 z w) ^ d :=
      setIntegral_nonneg measurableSet_unitSquare fun _ _ => setIntegral_nonneg measurableSet_unitSquare fun _ _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hv_nn _)) (mul_nonneg (sq_nonneg _) (hv_nn _)))
          (pow_nonneg (unitGreenHeat_nonneg _ _ _ _) d)
    interval_cases d
    · have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hnnI _)
        (unitGreenHeat_sameCell_L2_bump_le hL2 hm hB hε0 hε1 hv_m hv_nn hv_supp hv_int hv_bd) 2
      rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnnI, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
    · have hcb := pow_le_pow_left₀ (Real.rpow_nonneg hnnI _)
        (unitGreenHeat_sameCell_L3_bump_le hL2 hm hB hε0 hε1 hv_m hv_nn hv_supp hv_int hv_bd) 3
      rwa [← Real.rpow_natCast _ 3, ← Real.rpow_mul hnnI, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at hcb
  -- Change of variables `x = 2 z + (1/2, 1/2)` and integrability of the Green's function integrand
  let Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    (unitGreenHeat ((L2 : ℝ) * m) 0 p.1 p.2) ^ d * (cellF p.1 * cellF p.2)
  have hΦ_m : Measurable Φ :=
    ((measurable_unitGreenHeat_zero _).pow_const d).mul ((hcellF_m.comp measurable_fst).mul (hcellF_m.comp measurable_snd))
  have hΦ_int_sq : IntegrableOn Φ (unitSquare ×ˢ unitSquare) volume := by
    have hG3 := integrableOn_unitGreenHeat_cube (mL := (L2 : ℝ) * m) (by positivity)
    have hdom : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        f.supNorm ^ 2 * ((unitGreenHeat ((L2 : ℝ) * m) 0 p.1 p.2) ^ 3 + 1)) (unitSquare ×ˢ unitSquare) volume :=
      (hG3.add (integrableOn_const (by rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare, mul_one]; exact ENNReal.one_ne_top))).const_mul _
    refine hdom.mono' hΦ_m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitSquare.prod measurableSet_unitSquare)] with p hp
    dsimp only [Φ, cellF, Pi.add_apply]
    have hg0 := unitGreenHeat_nonneg ((L2 : ℝ) * m) 0 p.1 p.2
    have hgd : (unitGreenHeat ((L2 : ℝ) * m) 0 p.1 p.2) ^ d ≤ (unitGreenHeat ((L2 : ℝ) * m) 0 p.1 p.2) ^ 3 + 1 := by
      interval_cases d <;> nlinarith [sq_nonneg (unitGreenHeat ((L2 : ℝ) * m) 0 p.1 p.2 - 1), mul_nonneg hg0 (sq_nonneg (unitGreenHeat ((L2 : ℝ) * m) 0 p.1 p.2 - 1))]
    have huf : |Set.indicator unitSquare (fun z => f.toFun ((L2 : ℝ) * z.1, (L2 : ℝ) * z.2)) p.1 *
        Set.indicator unitSquare (fun z => f.toFun ((L2 : ℝ) * z.1, (L2 : ℝ) * z.2)) p.2| ≤ f.supNorm ^ 2 := by
      rw [abs_mul, sq, Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.2]
      exact mul_le_mul (f.abs_le_supNorm _) (f.abs_le_supNorm _) (abs_nonneg _) f.supNorm_nonneg
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hg0 d)]
    calc (unitGreenHeat ((L2 : ℝ) * m) 0 p.1 p.2) ^ d * |Set.indicator unitSquare _ p.1 * Set.indicator unitSquare _ p.2|
        ≤ ((unitGreenHeat ((L2 : ℝ) * m) 0 p.1 p.2) ^ 3 + 1) * f.supNorm ^ 2 :=
          mul_le_mul hgd huf (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hΦ_int : Integrable Φ volume :=
    (integrableOn_iff_integrable_of_support_subset (s := unitSquare ×ˢ unitSquare) fun p hp => by
      by_contra hnot; apply hp; dsimp only [Φ, cellF]
      by_cases h1 : p.1 ∈ unitSquare
      · have h2 : p.2 ∉ unitSquare := fun h2 => hnot ⟨h1, h2⟩
        rw [Set.indicator_of_notMem h2, mul_zero, mul_zero]
      · rw [Set.indicator_of_notMem h1, zero_mul, mul_zero]).mp hΦ_int_sq
  let Ψ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    (unitGreenHeat (2 * ((L : ℝ) * m)) 0 (p.1.1 / 2, p.1.2 / 2) (p.2.1 / 2, p.2.2 / 2)) ^ d * (u p.1 * u p.2)
  have hΨ_eq : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), Ψ p = Φ (((p.1.1 - 1 / 2) / 2, (p.1.2 - 1 / 2) / 2), ((p.2.1 - 1 / 2) / 2, (p.2.2 - 1 / 2) / 2)) := fun p => by
    dsimp only [Ψ, Φ]; rw [hm_eq]
    have hG_sh : unitGreenHeat ((L2 : ℝ) * m) 0 ((p.1.1 - 1 / 2) / 2, (p.1.2 - 1 / 2) / 2) ((p.2.1 - 1 / 2) / 2, (p.2.2 - 1 / 2) / 2) =
        unitGreenHeat ((L2 : ℝ) * m) 0 (p.1.1 / 2, p.1.2 / 2) (p.2.1 / 2, p.2.2 / 2) := by
      unfold unitGreenHeat; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [show (p.1.1 - 1 / 2) / 2 - (p.2.1 - 1 / 2) / 2 = p.1.1 / 2 - p.2.1 / 2 by ring,
        show (p.1.2 - 1 / 2) / 2 - (p.2.2 - 1 / 2) / 2 = p.1.2 / 2 - p.2.2 / 2 by ring]
    have hu_emb : ∀ x : ℝ × ℝ, u x = cellF ((x.1 - 1 / 2) / 2, (x.2 - 1 / 2) / 2) := fun x => by
      have harg : ((L2 : ℝ) * ((x.1 - 1 / 2) / 2), (L2 : ℝ) * ((x.2 - 1 / 2) / 2)) =
          ((L : ℝ) * (x.1 - 1 / 2), (L : ℝ) * (x.2 - 1 / 2)) := by
        dsimp only [L2]; ext <;> push_cast <;> ring
      unfold u dirPullback unitToDirSquare euclidIsom; simp only [rot2D_zero, add_zero]
      dsimp only [cellF]
      by_cases hmem : ((x.1 - 1 / 2) / 2, (x.2 - 1 / 2) / 2) ∈ unitSquare
      · rw [Set.indicator_of_mem hmem, harg]
      · rw [Set.indicator_of_notMem hmem]
        by_contra hne
        have hbox := hu_supp x (by unfold u dirPullback unitToDirSquare euclidIsom; simpa [rot2D_zero] using hne)
        exact hmem ⟨⟨by linarith [hbox.1.1], by linarith [hbox.1.2]⟩, ⟨by linarith [hbox.2.1], by linarith [hbox.2.2]⟩⟩
    rw [hG_sh, hu_emb p.1, hu_emb p.2]
  have haff4 := integrable_and_integral_affine4 hΦ_m hΦ_int
  have hΨ_int : Integrable Ψ volume := by
    rw [show Ψ = fun p => Φ (((p.1.1 - 1 / 2) / 2, (p.1.2 - 1 / 2) / 2), ((p.2.1 - 1 / 2) / 2, (p.2.2 - 1 / 2) / 2)) from funext hΨ_eq]
    exact haff4.1
  have hΨ_int_sq : IntegrableOn Ψ (unitSquare ×ˢ unitSquare) volume := hΨ_int.integrableOn
  have hΨ_int_y_ae : ∀ᵐ x ∂(volume.restrict unitSquare), IntegrableOn (fun y => Ψ (x, y)) unitSquare volume := by
    have h1 : Integrable Ψ ((volume.restrict unitSquare).prod (volume.restrict unitSquare)) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact h1.prod_right_ae
  have hcov_eq : ((L : ℝ) ^ 2) ^ 2 * ∫ x in unitSquare, ∫ y in unitSquare, Ψ (x, y) =
      α ^ 2 * ∫ z in unitSquare, ∫ w in unitSquare,
        ((L2 : ℝ) ^ 2 * v z) * ((L2 : ℝ) ^ 2 * v w) * (unitGreenHeat ((L2 : ℝ) * m) 0 z w) ^ d := by
    have hLHS_full : ∫ x in unitSquare, ∫ y in unitSquare, Ψ (x, y) = ∫ p : (ℝ × ℝ) × (ℝ × ℝ), Ψ p := by
      have h1 : ∫ x in unitSquare, ∫ y in unitSquare, Ψ (x, y) = ∫ p in unitSquare ×ˢ unitSquare, Ψ p := by
        have hi : Integrable Ψ ((volume.restrict unitSquare).prod (volume.restrict unitSquare)) := by
          rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
        rw [← MeasureTheory.integral_prod _ hi, Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [h1]; exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
        by_contra hne; apply hp; dsimp only [Ψ] at hne
        have h1 : u p.1 ≠ 0 := fun h => hne (by rw [h, zero_mul, mul_zero])
        have h2 : u p.2 ≠ 0 := fun h => hne (by rw [h, mul_zero, mul_zero])
        have hb1 := hu_supp p.1 h1; have hb2 := hu_supp p.2 h2
        exact ⟨⟨⟨by linarith [hb1.1.1], by linarith [hb1.1.2]⟩, ⟨by linarith [hb1.2.1], by linarith [hb1.2.2]⟩⟩,
               ⟨⟨by linarith [hb2.1.1], by linarith [hb2.1.2]⟩, ⟨by linarith [hb2.2.1], by linarith [hb2.2.2]⟩⟩⟩
    have hRHS_full : ∫ z in unitSquare, ∫ w in unitSquare, Φ (z, w) = ∫ q : (ℝ × ℝ) × (ℝ × ℝ), Φ q := by
      have h1 : ∫ z in unitSquare, ∫ w in unitSquare, Φ (z, w) = ∫ q in unitSquare ×ˢ unitSquare, Φ q := by
        have hi : Integrable Φ ((volume.restrict unitSquare).prod (volume.restrict unitSquare)) := by
          rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
        rw [← MeasureTheory.integral_prod _ hi, Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [h1]; exact setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
        by_contra hne; apply hq; dsimp only [Φ, cellF] at hne
        by_cases h1 : q.1 ∈ unitSquare
        · by_cases h2 : q.2 ∈ unitSquare
          · exact ⟨h1, h2⟩
          · exact absurd (by rw [Set.indicator_of_notMem h2, mul_zero, mul_zero]) hne
        · exact absurd (by rw [Set.indicator_of_notMem h1, zero_mul, mul_zero]) hne
    have hscale16 : ∫ p : (ℝ × ℝ) × (ℝ × ℝ), Ψ p = 16 * ∫ q : (ℝ × ℝ) × (ℝ × ℝ), Φ q := by
      rw [show Ψ = fun p => Φ (((p.1.1 - 1 / 2) / 2, (p.1.2 - 1 / 2) / 2), ((p.2.1 - 1 / 2) / 2, (p.2.2 - 1 / 2) / 2)) from funext hΨ_eq]
      exact haff4.2
    have hΦ_v : α ^ 2 * ∫ z in unitSquare, ∫ w in unitSquare,
          ((L2 : ℝ) ^ 2 * v z) * ((L2 : ℝ) ^ 2 * v w) * (unitGreenHeat ((L2 : ℝ) * m) 0 z w) ^ d =
        ((L2 : ℝ) ^ 2) ^ 2 * ∫ z in unitSquare, ∫ w in unitSquare, Φ (z, w) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_unitSquare fun z _ => ?_
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_unitSquare fun w _ => ?_
      dsimp only [Φ, v]; field_simp [hα.ne']
    rw [hΦ_v, hLHS_full, hRHS_full, hscale16, hL2_eq]; ring
  -- For every `K : ℕ`, bound `((L : ℝ) ^ 2) ^ 2 * ∫ (dirWick (L * m) K d u)² ∂ν` via `dirHeatCov`
  have hL2_K : ∀ K : ℕ, ((L : ℝ) ^ 2) ^ 2 * ∫ ω, (dirWick ((L : ℝ) * m) K d u ω) ^ 2 ∂ν ≤
      (d.factorial : ℝ) * (9 : ℝ) ^ d * α ^ 2 * (diagBumpConst m B * ε ^ (-(1 : ℝ) / 6)) ^ d := fun K => by
    let J : (Fin d → ℤ × ℤ) → ℝ := fun p =>
      ∫ x in unitSquare, (∏ i : Fin d, sin2D ((p i).1.toNat, (p i).2.toNat) x) * u x
    have htrig_int : ∀ p : Fin d → ℤ × ℤ, IntegrableOn (fun x : ℝ × ℝ =>
        (∏ i : Fin d, sin2D ((p i).1.toNat, (p i).2.toNat) x) * u x) unitSquare volume := fun p =>
      ((continuous_finsetProd _ fun i _ => continuous_sin2D _).mul (continuous_dirPullback 0 (0, 0) (L : ℝ) f)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hspec_K : ∫ ω, (dirWick ((L : ℝ) * m) K d u ω) ^ 2 ∂ν =
        (d.factorial : ℝ) * ∑ p ∈ Fintype.piFinset (fun _ : Fin d => posBox2D K),
          (∏ i : Fin d, 4 * (gffEig (2 * ((L : ℝ) * m)) (p i))⁻¹) * (J p) ^ 2 := by
      have hsq := integral_dirWick_mul_eq ((L : ℝ) * m) hmL (A := K) (B := K) le_rfl d
        (measurable_dirPullback 0 (0, 0) (L : ℝ) f) (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).1
      rw [show (fun ω => (dirWick ((L : ℝ) * m) K d u ω) ^ 2) =
          fun ω => dirWick ((L : ℝ) * m) K d u ω * dirWick ((L : ℝ) * m) K d u ω from funext fun _ => sq _, hsq]
      congr 1
      have hIy : ∀ x : ℝ × ℝ, ∫ y in unitSquare, (dirCov ((L : ℝ) * m) K x y) ^ d * (u x * u y) =
          ∑ p ∈ Fintype.piFinset (fun _ : Fin d => posBox2D K),
            ((∏ i : Fin d, 4 * (gffEig (2 * ((L : ℝ) * m)) (p i))⁻¹) * J p) *
            ((∏ i : Fin d, sin2D ((p i).1.toNat, (p i).2.toNat) x) * u x) := fun x => by
        have hrew : (fun y : ℝ × ℝ => (dirCov ((L : ℝ) * m) K x y) ^ d * (u x * u y)) = fun y =>
            ∑ p ∈ Fintype.piFinset (fun _ : Fin d => posBox2D K),
              ((∏ i : Fin d, 4 * (gffEig (2 * ((L : ℝ) * m)) (p i))⁻¹) *
                ((∏ i : Fin d, sin2D ((p i).1.toNat, (p i).2.toNat) x) * u x)) *
              ((∏ i : Fin d, sin2D ((p i).1.toNat, (p i).2.toNat) y) * u y) := funext fun y => by
          unfold dirCov; rw [Finset.sum_pow', Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have h24 : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [← mul_pow]; norm_num
          rw [h24]; ring
        rw [hrew, integral_finsetSum _ fun p _ => (htrig_int p).const_mul _]
        exact Finset.sum_congr rfl fun p _ => by rw [integral_const_mul]; dsimp only [J]; ring
      rw [setIntegral_congr_fun measurableSet_unitSquare fun x _ => hIy x,
        integral_finsetSum _ fun p _ => (htrig_int p).const_mul _]
      exact Finset.sum_congr rfl fun p _ => by rw [integral_const_mul]; dsimp only [J]; ring
    have hheat_eq : ∀ (δ : ℝ) (N : ℕ),
        ∫ x in unitSquare, ∫ y in unitSquare, (dirHeatCov ((L : ℝ) * m) δ N x y) ^ d * (u x * u y) =
          ∑ p ∈ Fintype.piFinset (fun _ : Fin d => posBox2D N),
            (∏ i : Fin d, Real.exp (-δ * (gffEig (2 * ((L : ℝ) * m)) (p i) / 4)) * (4 * (gffEig (2 * ((L : ℝ) * m)) (p i))⁻¹)) *
            (J p) ^ 2 := fun δ N => by
      have hIy : ∀ x : ℝ × ℝ, ∫ y in unitSquare, (dirHeatCov ((L : ℝ) * m) δ N x y) ^ d * (u x * u y) =
          ∑ p ∈ Fintype.piFinset (fun _ : Fin d => posBox2D N),
            ((∏ i : Fin d, Real.exp (-δ * (gffEig (2 * ((L : ℝ) * m)) (p i) / 4)) *
              (4 * (gffEig (2 * ((L : ℝ) * m)) (p i))⁻¹)) * J p) *
            ((∏ i : Fin d, sin2D ((p i).1.toNat, (p i).2.toNat) x) * u x) := fun x => by
        have hrew : (fun y : ℝ × ℝ => (dirHeatCov ((L : ℝ) * m) δ N x y) ^ d * (u x * u y)) = fun y =>
            ∑ p ∈ Fintype.piFinset (fun _ : Fin d => posBox2D N),
              ((∏ i : Fin d, Real.exp (-δ * (gffEig (2 * ((L : ℝ) * m)) (p i) / 4)) *
                (4 * (gffEig (2 * ((L : ℝ) * m)) (p i))⁻¹)) *
                ((∏ i : Fin d, sin2D ((p i).1.toNat, (p i).2.toNat) x) * u x)) *
              ((∏ i : Fin d, sin2D ((p i).1.toNat, (p i).2.toNat) y) * u y) := funext fun y => by
          unfold dirHeatCov; rw [Finset.sum_pow', Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_; simp_rw [Finset.prod_mul_distrib]; ring
        rw [hrew, integral_finsetSum _ fun p _ => (htrig_int p).const_mul _]
        exact Finset.sum_congr rfl fun p _ => by rw [integral_const_mul]; dsimp only [J]; ring
      simp_rw [hIy]
      rw [integral_finsetSum _ fun p _ => (htrig_int p).const_mul _]
      exact Finset.sum_congr rfl fun p _ => by rw [integral_const_mul]; dsimp only [J]; ring
    have hδ_bound : ∀ {δ : ℝ}, 0 < δ →
        ∑ p ∈ Fintype.piFinset (fun _ : Fin d => posBox2D K),
          (∏ i : Fin d, Real.exp (-δ * (gffEig (2 * ((L : ℝ) * m)) (p i) / 4)) * (4 * (gffEig (2 * ((L : ℝ) * m)) (p i))⁻¹)) *
          (J p) ^ 2 ≤ (9 : ℝ) ^ d * ∫ x in unitSquare, ∫ y in unitSquare, Ψ (x, y) := fun {δ} hδ => by
      obtain ⟨⟨C, hC, hC_bd⟩, hcov_lim⟩ := tendsto_dirHeatCov_dirGreenHeat hmL hδ
      have hN_le : ∀ N : ℕ, K ≤ N →
          ∑ p ∈ Fintype.piFinset (fun _ : Fin d => posBox2D K),
            (∏ i : Fin d, Real.exp (-δ * (gffEig (2 * ((L : ℝ) * m)) (p i) / 4)) * (4 * (gffEig (2 * ((L : ℝ) * m)) (p i))⁻¹)) *
            (J p) ^ 2 ≤
          ∫ x in unitSquare, ∫ y in unitSquare, (dirHeatCov ((L : ℝ) * m) δ N x y) ^ d * (u x * u y) := fun N hKN => by
        rw [hheat_eq δ N]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Fintype.mem_piFinset.mpr fun i =>
          posBox2D_mono hKN (Fintype.mem_piFinset.mp hp i)) fun p _ _ =>
          mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos (by positivity) _).le))) (sq_nonneg _)
      have hdom_const : IntegrableOn (fun _ : ℝ × ℝ => C ^ d * f.supNorm ^ 2) unitSquare volume :=
        integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
      have hbd_N : ∀ N x y, |(dirHeatCov ((L : ℝ) * m) δ N x y) ^ d * (u x * u y)| ≤ C ^ d * f.supNorm ^ 2 := fun N x y => by
        rw [abs_mul, abs_pow, abs_mul]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hC_bd N x y) d)
          (by rw [sq]; exact mul_le_mul (f.abs_le_supNorm _) (f.abs_le_supNorm _) (abs_nonneg _) f.supNorm_nonneg)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (pow_nonneg hC d)
      have hcont_y : ∀ N x, Continuous (fun y : ℝ × ℝ => (dirHeatCov ((L : ℝ) * m) δ N x y) ^ d * (u x * u y)) := fun N x =>
        ((continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_sin2D _)).pow d).mul
          (continuous_const.mul (continuous_dirPullback 0 (0, 0) (L : ℝ) f))
      have hlim_y : ∀ x ∈ unitSquare, Tendsto (fun N => ∫ y in unitSquare, (dirHeatCov ((L : ℝ) * m) δ N x y) ^ d * (u x * u y))
          atTop (𝓝 (∫ y in unitSquare, (dirGreenHeat ((L : ℝ) * m) δ x y) ^ d * (u x * u y))) := fun x _ =>
        tendsto_integral_of_dominated_convergence (fun _ => C ^ d * f.supNorm ^ 2)
          (fun N => (hcont_y N x).aestronglyMeasurable) hdom_const
          (fun N => Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hbd_N N x y)
          (Eventually.of_forall fun y => ((hcov_lim x y).pow d).mul_const _)
      have hcont_xy : ∀ N, AEStronglyMeasurable (fun x => ∫ y in unitSquare, (dirHeatCov ((L : ℝ) * m) δ N x y) ^ d * (u x * u y))
          (volume.restrict unitSquare) := fun N => by
        have hcont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (dirHeatCov ((L : ℝ) * m) δ N p.1 p.2) ^ d * (u p.1 * u p.2)) := by
          have hc1 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => dirHeatCov ((L : ℝ) * m) δ N p.1 p.2) := by
            unfold dirHeatCov
            exact continuous_finsetSum _ fun k _ => ((continuous_const.mul ((continuous_sin2D _).comp continuous_fst)).mul
              ((continuous_sin2D _).comp continuous_snd))
          exact (hc1.pow d).mul (((continuous_dirPullback 0 (0, 0) (L : ℝ) f).comp continuous_fst).mul
            ((continuous_dirPullback 0 (0, 0) (L : ℝ) f).comp continuous_snd))
        have hi : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (dirHeatCov ((L : ℝ) * m) δ N p.1 p.2) ^ d * (u p.1 * u p.2))
            ((volume.restrict unitSquare).prod (volume.restrict unitSquare)) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact hcont.continuousOn.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
        exact hi.integral_prod_left.aestronglyMeasurable
      have hlim_xy : Tendsto (fun N => ∫ x in unitSquare, ∫ y in unitSquare, (dirHeatCov ((L : ℝ) * m) δ N x y) ^ d * (u x * u y))
          atTop (𝓝 (∫ x in unitSquare, ∫ y in unitSquare, (dirGreenHeat ((L : ℝ) * m) δ x y) ^ d * (u x * u y))) :=
        tendsto_integral_of_dominated_convergence (fun _ => C ^ d * f.supNorm ^ 2) hcont_xy hdom_const
          (fun N => Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs]
            exact (abs_integral_le_integral_abs).trans ((setIntegral_mono_on
              (hdom_const.mono' ((hcont_y N x).aestronglyMeasurable.norm)
                (Eventually.of_forall fun y => by rw [norm_norm, Real.norm_eq_abs]; exact hbd_N N x y))
              hdom_const measurableSet_unitSquare fun y _ => hbd_N N x y).trans_eq (by simp [Measure.real_def])))
          ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => hlim_y x hx)
      have hlim_le := ge_of_tendsto hlim_xy (eventually_atTop.mpr ⟨K, hN_le⟩)
      have hGreen_le_x : ∀ᵐ x ∂(volume.restrict unitSquare),
          ∫ y in unitSquare, (dirGreenHeat ((L : ℝ) * m) δ x y) ^ d * (u x * u y) ≤
            (9 : ℝ) ^ d * ∫ y in unitSquare, Ψ (x, y) := by
        filter_upwards [ae_restrict_mem measurableSet_unitSquare, hΨ_int_y_ae] with x _ hΨy
        rw [← integral_const_mul]
        have hGy_int : IntegrableOn (fun y => (dirGreenHeat ((L : ℝ) * m) δ x y) ^ d * (u x * u y)) unitSquare volume :=
          hdom_const.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hcont_y N x).aestronglyMeasurable)
            (Eventually.of_forall fun y => ((hcov_lim x y).pow d).mul_const _))
            (Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs]
              exact le_of_tendsto (((hcov_lim x y).pow d).mul_const _ |>.abs) (Eventually.of_forall fun N => hbd_N N x y))
        have hne_ae : ∀ᵐ y ∂(volume.restrict unitSquare), x ≠ y := by
          have hzero : volume.restrict unitSquare {x} = 0 := by
            rw [Measure.restrict_apply (measurableSet_singleton x)]
            exact measure_mono_null Set.inter_subset_left (by simp [Measure.volume_eq_prod])
          exact ae_iff.mpr (by rw [show {y : ℝ × ℝ | ¬ x ≠ y} = {x} by ext y; simp [eq_comm]]; exact hzero)
        refine integral_mono_ae hGy_int (hΨy.const_mul _) (hne_ae.mono fun y hxy => ?_)
        dsimp only [Ψ]
        by_cases hu0 : u x = 0 ∨ u y = 0
        · rcases hu0 with h0 | h0 <;> simp [h0]
        · push Not at hu0
          have h1 := abs_dirGreenHeat_le_nine hmL hδ hxy (hu_supp x hu0.1) (hu_supp y hu0.2)
          have h2 : (dirGreenHeat ((L : ℝ) * m) δ x y) ^ d ≤ (9 * unitGreenHeat (2 * ((L : ℝ) * m)) 0 (x.1 / 2, x.2 / 2) (y.1 / 2, y.2 / 2)) ^ d :=
            (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 d)
          rw [mul_pow] at h2
          calc (dirGreenHeat ((L : ℝ) * m) δ x y) ^ d * (u x * u y)
              ≤ (9 : ℝ) ^ d * (unitGreenHeat (2 * ((L : ℝ) * m)) 0 (x.1 / 2, x.2 / 2) (y.1 / 2, y.2 / 2)) ^ d * (u x * u y) :=
                mul_le_mul_of_nonneg_right h2 (mul_nonneg (hu_nn x) (hu_nn y))
            _ = _ := by ring
      have hGx_int : IntegrableOn (fun x => ∫ y in unitSquare, (dirGreenHeat ((L : ℝ) * m) δ x y) ^ d * (u x * u y)) unitSquare volume := by
        refine hdom_const.mono' (aestronglyMeasurable_of_tendsto_ae atTop hcont_xy
          ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => hlim_y x hx))
          ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => ?_)
        rw [Real.norm_eq_abs]
        refine le_of_tendsto ((hlim_y x hx).abs) (Eventually.of_forall fun N => ?_)
        exact (abs_integral_le_integral_abs).trans ((setIntegral_mono_on
          (hdom_const.mono' ((hcont_y N x).aestronglyMeasurable.norm)
            (Eventually.of_forall fun y => by rw [norm_norm, Real.norm_eq_abs]; exact hbd_N N x y))
          hdom_const measurableSet_unitSquare fun y _ => hbd_N N x y).trans_eq (by simp [Measure.real_def]))
      have hΨx_int : IntegrableOn (fun x => ∫ y in unitSquare, Ψ (x, y)) unitSquare volume := by
        have h1 : Integrable Ψ ((volume.restrict unitSquare).prod (volume.restrict unitSquare)) := by
          rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact h1.integral_prod_left
      refine hlim_le.trans ?_; rw [← integral_const_mul]; exact integral_mono_ae hGx_int (hΨx_int.const_mul _) hGreen_le_x
    have hδ0 : Tendsto (fun r : ℕ => ∑ p ∈ Fintype.piFinset (fun _ : Fin d => posBox2D K),
          (∏ i : Fin d, Real.exp (-(((r : ℝ) + 1)⁻¹) * (gffEig (2 * ((L : ℝ) * m)) (p i) / 4)) *
            (4 * (gffEig (2 * ((L : ℝ) * m)) (p i))⁻¹)) * (J p) ^ 2) atTop
        (𝓝 (∑ p ∈ Fintype.piFinset (fun _ : Fin d => posBox2D K),
          (∏ i : Fin d, 4 * (gffEig (2 * ((L : ℝ) * m)) (p i))⁻¹) * (J p) ^ 2)) := by
      have h0 : Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine tendsto_finsetSum _ fun p _ => (tendsto_finsetProd _ fun i _ => ?_).mul_const _
      have he : Tendsto (fun r : ℕ => Real.exp (-(((r : ℝ) + 1)⁻¹) * (gffEig (2 * ((L : ℝ) * m)) (p i) / 4)))
          atTop (𝓝 1) := by
        have h1 := Real.continuous_exp.continuousAt.tendsto.comp ((h0.neg).mul_const (gffEig (2 * ((L : ℝ) * m)) (p i) / 4))
        simpa [Function.comp_def] using h1
      simpa using he.mul_const (4 * (gffEig (2 * ((L : ℝ) * m)) (p i))⁻¹)
    have hsum_le := le_of_tendsto hδ0 (Eventually.of_forall fun r => hδ_bound (by positivity : (0 : ℝ) < ((r : ℝ) + 1)⁻¹))
    rw [hspec_K]
    calc ((L : ℝ) ^ 2) ^ 2 * ((d.factorial : ℝ) * ∑ p ∈ Fintype.piFinset (fun _ : Fin d => posBox2D K),
            (∏ i : Fin d, 4 * (gffEig (2 * ((L : ℝ) * m)) (p i))⁻¹) * (J p) ^ 2)
        ≤ ((L : ℝ) ^ 2) ^ 2 * ((d.factorial : ℝ) * ((9 : ℝ) ^ d * ∫ x in unitSquare, ∫ y in unitSquare, Ψ (x, y))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)) (by positivity)
      _ = (d.factorial : ℝ) * (9 : ℝ) ^ d * (((L : ℝ) ^ 2) ^ 2 * ∫ x in unitSquare, ∫ y in unitSquare, Ψ (x, y)) := by ring
      _ = (d.factorial : ℝ) * (9 : ℝ) ^ d * (α ^ 2 * ∫ z in unitSquare, ∫ w in unitSquare,
            ((L2 : ℝ) ^ 2 * v z) * ((L2 : ℝ) ^ 2 * v w) * (unitGreenHeat ((L2 : ℝ) * m) 0 z w) ^ d) := by rw [hcov_eq]
      _ ≤ (d.factorial : ℝ) * (9 : ℝ) ^ d * (α ^ 2 * (diagBumpConst m B * ε ^ (-(1 : ℝ) / 6)) ^ d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_bd (sq_nonneg α)) (by positivity)
      _ = _ := by ring
  -- Hypercontractivity `L² → L⁴` for every `K`, then pass `K → ∞`
  let B4 : ℝ := ((3 : ℝ) ^ d * (d.factorial : ℝ) * (9 : ℝ) ^ d) ^ 2 * α ^ 4 *
      (diagBumpConst m B) ^ (2 * d) * ε ^ (-(d : ℝ) / 3)
  have hL4_K : ∀ K : ℕ, ∫ ω, ((L : ℝ) ^ 2 * dirWick ((L : ℝ) * m) K d u ω) ^ 4 ∂ν ≤ B4 := fun K => by
    have hpoly : IsModePoly (posBox2D K) d (dirWick ((L : ℝ) * m) K d u) :=
      isModePoly_dirWick ((L : ℝ) * m) K d (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).1
    have hhc := gff_hypercontractivity_modePoly (2 * ((L : ℝ) * m)) (by positivity) (posBox2D K) d 2 (by omega) hpoly
    simp only [Nat.cast_ofNat] at hhc
    have hsc : ∫ ω, ((L : ℝ) ^ 2 * dirWick ((L : ℝ) * m) K d u ω) ^ 4 ∂ν =
        ((L : ℝ) ^ 2) ^ 4 * ∫ ω, (dirWick ((L : ℝ) * m) K d u ω) ^ 4 ∂ν := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only; rw [mul_pow])
    rw [hsc]
    have h1 := (mul_le_mul_of_nonneg_left hhc (by positivity : 0 ≤ ((L : ℝ) ^ 2) ^ 4)).trans_eq (by ring :
      ((L : ℝ) ^ 2) ^ 4 * ((2 * (2 : ℝ) - 1) ^ d * ∫ ω, (dirWick ((L : ℝ) * m) K d u ω) ^ 2 ∂ν) ^ 2 =
        ((3 : ℝ) ^ d * (((L : ℝ) ^ 2) ^ 2 * ∫ ω, (dirWick ((L : ℝ) * m) K d u ω) ^ 2 ∂ν)) ^ 2)
    refine h1.trans ((pow_le_pow_left₀ (mul_nonneg (by positivity) (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)))
      (mul_le_mul_of_nonneg_left (hL2_K K) (by positivity)) 2).trans_eq ?_)
    have he : ((diagBumpConst m B * ε ^ (-(1 : ℝ) / 6)) ^ d) ^ 2 =
        (diagBumpConst m B) ^ (2 * d) * ε ^ (-(d : ℝ) / 3) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2,
        ← Real.rpow_natCast (ε ^ (-(1 : ℝ) / 6)) (2 * d), ← Real.rpow_mul hε0.le]
      congr 2; push_cast; ring
    dsimp only [B4]
    calc ((3 : ℝ) ^ d * ((d.factorial : ℝ) * (9 : ℝ) ^ d * α ^ 2 * (diagBumpConst m B * ε ^ (-(1 : ℝ) / 6)) ^ d)) ^ 2
        = ((3 : ℝ) ^ d * (d.factorial : ℝ) * (9 : ℝ) ^ d) ^ 2 * α ^ 4 * ((diagBumpConst m B * ε ^ (-(1 : ℝ) / 6)) ^ d) ^ 2 := by ring
      _ = _ := by rw [he]; ring
  have hlim := tendsto_dirWick_pow2q ((L : ℝ) * m) hmL (by omega : 1 ≤ d) 2 (by omega)
    (measurable_dirPullback 0 (0, 0) (L : ℝ) f) (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).1
    (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).2 (measurable_dirWickLimitRep _ _ _ _ _ _)
    (dirWickLimitRep_ae_eq _ _ _ _ _ _)
  let W₀ := fun ω => (L : ℝ) ^ 2 * dirWickLimitRep ((L : ℝ) * m) hmL (by omega : 1 ≤ d)
      (measurable_dirPullback 0 (0, 0) (L : ℝ) f) (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).1
      (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).2 ω
  have hW0_int : Integrable (fun ω => (W₀ ω) ^ 4) ν :=
    (hlim.1.const_mul (((L : ℝ) ^ 2) ^ 4)).congr (Eventually.of_forall fun ω => by dsimp only [W₀]; rw [mul_pow])
  have hstep_δ : ∀ {δ : ℝ}, 0 < δ → ∫ ω, (W₀ ω) ^ 4 ∂ν ≤ (1 + δ) ^ 3 * B4 := fun {δ} hδ => by
    have hK_bd : ∀ K : ℕ, ∫ ω, (W₀ ω) ^ 4 ∂ν ≤ (1 + δ) ^ 3 * B4 +
        (1 + δ⁻¹) ^ 3 * ((L : ℝ) ^ 2) ^ 4 * ∫ ω, (dirWick ((L : ℝ) * m) K d u ω -
          dirWickLimitRep ((L : ℝ) * m) hmL (by omega : 1 ≤ d)
            (measurable_dirPullback 0 (0, 0) (L : ℝ) f) (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).1
            (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).2 ω) ^ 4 ∂ν := fun K => by
      let WK := fun ω => (L : ℝ) ^ 2 * dirWick ((L : ℝ) * m) K d u ω
      have hWK_int : Integrable (fun ω => (WK ω) ^ 4) ν :=
        memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all
          (fun p hp => (memLp_dirWick ((L : ℝ) * m) hmL K d (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).1 p hp).const_mul ((L : ℝ) ^ 2)) 4 1 (by simp))
      have hD_int : Integrable (fun ω => (W₀ ω - WK ω) ^ 4) ν :=
        integrable_sub_pow_even 2 (measurable_const.mul (measurable_dirWickLimitRep _ _ _ _ _ _))
          (measurable_const.mul (measurable_dirWick_posBox2D ((L : ℝ) * m) K d (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).1))
          hW0_int hWK_int
      have hpt := integral_mono hW0_int ((hWK_int.const_mul ((1 + δ) ^ 3)).add (hD_int.const_mul ((1 + δ⁻¹) ^ 3)))
        (fun ω => pow_four_le_split hδ (W₀ ω) (WK ω))
      dsimp only [Pi.add_apply] at hpt
      rw [integral_add (hWK_int.const_mul _) (hD_int.const_mul _), integral_const_mul, integral_const_mul] at hpt
      have hD_eq : ∫ ω, (W₀ ω - WK ω) ^ 4 ∂ν = ((L : ℝ) ^ 2) ^ 4 * ∫ ω, (dirWick ((L : ℝ) * m) K d u ω -
          dirWickLimitRep ((L : ℝ) * m) hmL (by omega : 1 ≤ d)
            (measurable_dirPullback 0 (0, 0) (L : ℝ) f) (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).1
            (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).2 ω) ^ 4 ∂ν := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ω => by dsimp only [W₀, WK]; ring)
      rw [hD_eq] at hpt
      have h1 := mul_le_mul_of_nonneg_left (hL4_K K) (by positivity : 0 ≤ (1 + δ) ^ 3)
      linarith
    have hlim_rhs : Tendsto (fun K : ℕ => (1 + δ) ^ 3 * B4 +
        (1 + δ⁻¹) ^ 3 * ((L : ℝ) ^ 2) ^ 4 * ∫ ω, (dirWick ((L : ℝ) * m) K d u ω -
          dirWickLimitRep ((L : ℝ) * m) hmL (by omega : 1 ≤ d)
            (measurable_dirPullback 0 (0, 0) (L : ℝ) f) (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).1
            (integrableOn_dirPullback 0 (0, 0) (L : ℝ) f).2 ω) ^ 4 ∂ν) atTop (𝓝 ((1 + δ) ^ 3 * B4)) := by
      simpa using tendsto_const_nhds.add (hlim.2.const_mul ((1 + δ⁻¹) ^ 3 * ((L : ℝ) ^ 2) ^ 4))
    exact ge_of_tendsto hlim_rhs (Eventually.of_forall hK_bd)
  have hlim_δ : Tendsto (fun r : ℕ => (1 + ((r : ℝ) + 1)⁻¹) ^ 3 * B4) atTop (𝓝 B4) := by
    have h0 : Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow 3).mul_const B4
  exact ge_of_tendsto hlim_δ (Eventually.of_forall fun r => hstep_δ (by positivity))

/-- **Non-vacuous `lam = 0` sanity witness for `DirichletLocalWickMoments`:**
every free massive Half-Dirichlet GFF (`m > 0`, `lam = 0`) satisfies `DirichletLocalWickMoments m hm 0 le_rfl`
with explicit `L`-independent constants. -/
def dirichletLocalWickMoments_free (m : ℝ) (hm : 0 < m) :
    DirichletLocalWickMoments m hm 0 le_rfl where
  C2 := ((3 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) * (9 : ℝ) ^ 2) ^ 2 * bumpL2 ^ 4 *
      (diagBumpConst m (unitBumpR2.supNorm ^ 2 / bumpL2)) ^ 4
  C3 := ((3 : ℝ) ^ 3 * ((3 : ℕ).factorial : ℝ) * (9 : ℝ) ^ 3) ^ 2 *
      (diagBumpConst m unitBumpR2.supNorm) ^ 6
  hC2_nonneg := by
    have := diagBumpConst_pos hm (div_nonneg (sq_nonneg unitBumpR2.supNorm) bumpL2_pos.le)
    have := bumpL2_pos; positivity
  hC3_nonneg := by
    have := diagBumpConst_pos hm unitBumpR2.supNorm_nonneg; positivity
  quad_moment_le := fun L hL4 {ε} hε0 hε1 => by
    have hε1' : ε ≤ 1 := by linarith
    let g := scaledBumpR2 ε hε0; let f := g * g
    have hmain := dirWick_free_L4_le hL4 hm (div_nonneg (sq_nonneg unitBumpR2.supNorm) bumpL2_pos.le)
      (div_pos bumpL2_pos (sq_pos_of_pos hε0)) hε0 hε1' (d := 2) le_rfl (by omega) (f := f)
      (fun x => mul_nonneg (scaledBumpR2_nonneg hε0 x) (scaledBumpR2_nonneg hε0 x))
      (fun x hx => by simp [f, g, scaledBumpR2_eq_zero_outside hε0 hε1' hx])
      (by rw [show (fun x => f.toFun x) = fun x => (g.toFun x) ^ 2 from funext fun _ => by simp [f]; ring]
          exact scaledBumpR2_integral_sq hε0)
      (fun x => by
        have hle := pow_le_pow_left₀ (scaledBumpR2_nonneg hε0 x) (scaledBumpR2_le hε0 x) 2
        rw [div_pow] at hle; rw [show f.toFun x = (g.toFun x) ^ 2 by simp [f]; ring]
        exact hle.trans_eq (by field_simp [hε0.ne', bumpL2_pos.ne']))
    refine hmain.trans_eq ?_
    have hpow : (bumpL2 / ε ^ 2) ^ 4 * ε ^ (-(2 : ℝ) / 3) = bumpL2 ^ 4 * ε ^ (-(8 : ℝ) - 2 / 3) := by
      rw [div_pow, div_eq_mul_inv, mul_assoc, ← pow_mul,
        show (ε ^ (2 * 4))⁻¹ = ε ^ (-(8 : ℝ)) by
          rw [Real.rpow_neg hε0.le, show (8 : ℝ) = ((2 * 4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
        ← Real.rpow_add hε0]; ring_nf
    simp only [Nat.cast_ofNat]
    calc _ = ((3 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) * (9 : ℝ) ^ 2) ^ 2 *
          (diagBumpConst m (unitBumpR2.supNorm ^ 2 / bumpL2)) ^ (2 * 2) *
          ((bumpL2 / ε ^ 2) ^ 4 * ε ^ (-(2 : ℝ) / 3)) := by ring
      _ = _ := by rw [hpow]; ring
  cubic_moment_le := fun L hL4 {ε} hε0 hε1 => by
    have hε1' : ε ≤ 1 := by linarith
    let g := scaledBumpR2 ε hε0
    have hmain := dirWick_free_L4_le hL4 hm unitBumpR2.supNorm_nonneg zero_lt_one hε0 hε1'
      (d := 3) (by omega) le_rfl (f := g) (scaledBumpR2_nonneg hε0)
      (fun _ hx => scaledBumpR2_eq_zero_outside hε0 hε1' hx)
      (scaledBumpR2_integral_one hε0) (fun x => by rw [one_mul]; exact scaledBumpR2_le hε0 x)
    refine hmain.trans_eq ?_
    have h3 : -((3 : ℕ) : ℝ) / 3 = -(1 : ℝ) := by norm_num
    rw [h3]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
