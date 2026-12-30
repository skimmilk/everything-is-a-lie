/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.SchwingerMultilinear

/-!
# Exact Integral–Schwinger Convolution Exchange for `phi4R2HDSchwinger`

Proves `phi4R2HDSchwinger_conv_eq_integral`: for every `n : ℕ` and every `f, g : Fin n → TestFnR2`,
`∫ x : Fin n → ℝ × ℝ, (∏ i, (g i).toFun (x i)) * phi4R2HDSchwinger n (fun i => (f i).translate (x i)) =
  phi4R2HDSchwinger n (fun i => (f i).conv (g i))`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical NPointOSTestFnAlg
open MeasureTheory Filter Complex

noncomputable section

private def gridIco (R M : ℕ) (a : Fin (2 * (M + 1) * R)) : Set ℝ :=
  Set.Ico (-(R : ℝ) + (a.1 : ℝ) / ((M + 1 : ℕ) : ℝ))
    (-(R : ℝ) + ((a.1 + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ))

private def gridCell (R M : ℕ) (q : Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R)) : Set (ℝ × ℝ) :=
  gridIco R M q.1 ×ˢ gridIco R M q.2

private def gridPt (R M : ℕ) (q : Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R)) : ℝ × ℝ :=
  (-(R : ℝ) + (q.1.1 : ℝ) / ((M + 1 : ℕ) : ℝ), -(R : ℝ) + (q.2.1 : ℝ) / ((M + 1 : ℕ) : ℝ))

private lemma gridIco_iUnion (R M : ℕ) :
    (⋃ a : Fin (2 * (M + 1) * R), gridIco R M a) = Set.Ico (-(R : ℝ)) (R : ℝ) := by
  have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  ext t; simp only [Set.mem_iUnion, gridIco, Set.mem_Ico]
  constructor
  · rintro ⟨a, h1, h2⟩
    have ha_le : ((a.1 + 1 : ℕ) : ℝ) ≤ ((2 * (M + 1) * R : ℕ) : ℝ) := by exact_mod_cast a.2
    have hdiv : ((a.1 + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 2 * (R : ℝ) := by
      rw [div_le_iff₀ hMpos]; push_cast at ha_le ⊢; nlinarith
    exact ⟨by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) a.1) hMpos.le], by linarith⟩
  · rintro ⟨h1, h2⟩
    let a_nat : ℕ := Nat.floor ((t + (R : ℝ)) * ((M + 1 : ℕ) : ℝ))
    have hnn : 0 ≤ (t + (R : ℝ)) * ((M + 1 : ℕ) : ℝ) := mul_nonneg (by linarith) hMpos.le
    have ha_lt : a_nat < 2 * (M + 1) * R := (Nat.floor_lt hnn).mpr (by push_cast; nlinarith)
    refine ⟨⟨a_nat, ha_lt⟩, ?_, ?_⟩
    · have hfl := Nat.floor_le (a := (t + (R : ℝ)) * ((M + 1 : ℕ) : ℝ)) hnn
      have hdiv := (div_le_iff₀ hMpos).mpr hfl
      change -(R : ℝ) + (a_nat : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ t
      linarith
    · have hfl : (t + (R : ℝ)) * ((M + 1 : ℕ) : ℝ) < (a_nat : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiv : t + (R : ℝ) < ((a_nat + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by
        rw [lt_div_iff₀ hMpos]; push_cast at hfl ⊢; linarith
      change t < -(R : ℝ) + ((a_nat + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)
      linarith

private lemma gridIco_disjoint (R M : ℕ) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 * (M + 1) * R))) (gridIco R M) := fun a _ b _ hab => by
  have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  rw [Function.onFun, Set.disjoint_left]; intro t ha hb
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · have hdiv : ((a.1 + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ (b.1 : ℝ) / ((M + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) hMpos.le
    linarith [ha.2, hb.1]
  · have hdiv : ((b.1 + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ (a.1 : ℝ) / ((M + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) hMpos.le
    linarith [hb.2, ha.1]

private lemma Ico_prod_Ico_ae_eq_Icc (a b : ℝ) :
    (Set.Ico a b ×ˢ Set.Ico a b : Set (ℝ × ℝ)) =ᵐ[volume] Set.Icc a b ×ˢ Set.Icc a b := by
  rw [Measure.volume_eq_prod]
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae
    (Ico_ae_eq_Icc (a := a) (b := b) (μ := (volume : Measure ℝ)))
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae
    (Ico_ae_eq_Icc (a := a) (b := b) (μ := (volume : Measure ℝ)))
  filter_upwards [h1, h2] with x hx1 hx2
  change (Set.Ico a b x.1 ∧ Set.Ico a b x.2) = (Set.Icc a b x.1 ∧ Set.Icc a b x.2)
  rw [hx1, hx2]

private lemma integral_gridCell_sum {R M : ℕ} {φ : ℝ × ℝ → ℝ} (hφ_int : Integrable φ volume)
    (hφ_supp : ∀ x : ℝ × ℝ, x.1 < -(R : ℝ) ∨ (R : ℝ) < x.1 ∨ x.2 < -(R : ℝ) ∨ (R : ℝ) < x.2 → φ x = 0) :
    ∫ x : ℝ × ℝ, φ x = ∑ q : Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R), ∫ x in gridCell R M q, φ x := by
  have hunion2 : (⋃ q : Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R), gridCell R M q) =
      Set.Ico (-(R : ℝ)) (R : ℝ) ×ˢ Set.Ico (-(R : ℝ)) (R : ℝ) := by
    ext ⟨x, y⟩; simp only [Set.mem_iUnion, Set.mem_prod, gridCell, ← gridIco_iUnion R M, Prod.exists]
    exact ⟨fun ⟨a, b, h1, h2⟩ => ⟨⟨a, h1⟩, ⟨b, h2⟩⟩, fun ⟨⟨a, h1⟩, ⟨b, h2⟩⟩ => ⟨a, b, h1, h2⟩⟩
  have hdisj2 : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R)))
      (gridCell R M) := fun p _ q _ hpq => by
    rw [Function.onFun, Set.disjoint_left]; intro ⟨x, y⟩ hp hq
    by_cases h1 : p.1 = q.1
    · exact Set.disjoint_left.mp (gridIco_disjoint R M (Finset.mem_univ p.2) (Finset.mem_univ q.2)
        (fun h => hpq (Prod.ext h1 h))) hp.2 hq.2
    · exact Set.disjoint_left.mp (gridIco_disjoint R M (Finset.mem_univ p.1) (Finset.mem_univ q.1) h1) hp.1 hq.1
  have hbox_eq : ∫ x : ℝ × ℝ, φ x = ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ) ×ˢ Set.Ico (-(R : ℝ)) (R : ℝ), φ x := by
    rw [setIntegral_congr_set (Ico_prod_Ico_ae_eq_Icc (-(R : ℝ)) (R : ℝ)),
      ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Set.Icc (-(R : ℝ)) (R : ℝ) ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with (h | h) | (h | h)
      · exact hφ_supp x (Or.inl h)
      · exact hφ_supp x (Or.inr (Or.inl h))
      · exact hφ_supp x (Or.inr (Or.inr (Or.inl h)))
      · exact hφ_supp x (Or.inr (Or.inr (Or.inr h)))
  rw [hbox_eq, ← hunion2]
  have hbi := integral_biUnion_finset (μ := volume) (f := φ) (s := gridCell R M) Finset.univ
    (fun q _ => measurableSet_Ico.prod measurableSet_Ico) hdisj2 (fun q _ => hφ_int.integrableOn)
  simpa only [Finset.mem_univ, Set.iUnion_true] using hbi

private lemma gridPt_abs_le (R M : ℕ) (q : Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R)) :
    |(gridPt R M q).1| ≤ (R : ℝ) ∧ |(gridPt R M q).2| ≤ (R : ℝ) := by
  have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have h1 (a : Fin (2 * (M + 1) * R)) : |-(R : ℝ) + (a.1 : ℝ) / ((M + 1 : ℕ) : ℝ)| ≤ (R : ℝ) := by
    have ha_le : (a.1 : ℝ) ≤ ((2 * (M + 1) * R : ℕ) : ℝ) := by exact_mod_cast a.2.le
    have hdiv : (a.1 : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 2 * (R : ℝ) := by
      rw [div_le_iff₀ hMpos]; push_cast at ha_le ⊢; nlinarith
    exact abs_le.mpr ⟨by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) a.1) hMpos.le], by linarith⟩
  exact ⟨h1 q.1, h1 q.2⟩

private lemma gridCell_mem_abs_and_dist {R M : ℕ} {q : Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R)}
    {x : ℝ × ℝ} (hx : x ∈ gridCell R M q) :
    (|x.1| ≤ (R : ℝ) ∧ |x.2| ≤ (R : ℝ)) ∧
      (|x.1 - (gridPt R M q).1| ≤ (((M + 1 : ℕ) : ℝ))⁻¹ ∧ |x.2 - (gridPt R M q).2| ≤ (((M + 1 : ℕ) : ℝ))⁻¹) := by
  have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have h1 (a : Fin (2 * (M + 1) * R)) {t : ℝ} (ht : t ∈ gridIco R M a) :
      |t| ≤ (R : ℝ) ∧ |t - (-(R : ℝ) + (a.1 : ℝ) / ((M + 1 : ℕ) : ℝ))| ≤ (((M + 1 : ℕ) : ℝ))⁻¹ := by
    have ha_le : ((a.1 + 1 : ℕ) : ℝ) ≤ ((2 * (M + 1) * R : ℕ) : ℝ) := by exact_mod_cast a.2
    have hdiv : ((a.1 + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 2 * (R : ℝ) := by
      rw [div_le_iff₀ hMpos]; push_cast at ha_le ⊢; nlinarith
    have hlt : t - (-(R : ℝ) + (a.1 : ℝ) / ((M + 1 : ℕ) : ℝ)) < (((M + 1 : ℕ) : ℝ))⁻¹ := by
      have h := ht.2; push_cast at h ⊢; rw [add_div, one_div] at h; linarith
    exact ⟨abs_le.mpr ⟨by linarith [ht.1, div_nonneg (Nat.cast_nonneg (α := ℝ) a.1) hMpos.le], by linarith [ht.2]⟩,
      abs_le.mpr ⟨by linarith [ht.1], hlt.le⟩⟩
  exact ⟨⟨(h1 q.1 hx.1).1, (h1 q.2 hx.2).1⟩, ⟨(h1 q.1 hx.1).2, (h1 q.2 hx.2).2⟩⟩

private def gridWt (R M : ℕ) (g : TestFnR2) (q : Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R)) : ℝ :=
  ∫ x in gridCell R M q, g.toFun x

private def convApprox1 (R M : ℕ) (f g : TestFnR2) : TestFnR2 :=
  ∑ q : Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R), gridWt R M g q • f.translate (gridPt R M q)

private lemma convApprox1_toFun (R M : ℕ) (f g : TestFnR2) (z : ℝ × ℝ) :
    (convApprox1 R M f g).toFun z = ∑ q : Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R),
      gridWt R M g q * f.toFun (z - gridPt R M q) := by
  unfold convApprox1
  suffices ∀ s : Finset (Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R)),
      (∑ q ∈ s, gridWt R M g q • f.translate (gridPt R M q)).toFun z =
        ∑ q ∈ s, gridWt R M g q * f.toFun (z - gridPt R M q) from this Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simp [TestFnR2.zero_toFun]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, TestFnR2.add_toFun, TestFnR2.smul_toFun, ih]; rfl

private lemma convApprox1_supp {R M : ℕ} {f g : TestFnR2} (hf : f.SupportedIn R) :
    (convApprox1 R M f g).SupportedIn (R + R) := fun z hz => by
  rw [convApprox1_toFun]
  exact Finset.sum_eq_zero fun q _ => by
    have htr := supportedIn_translate_box hf (gridPt_abs_le R M q).1 (gridPt_abs_le R M q).2 z hz
    change gridWt R M g q * f.toFun (z.1 - (gridPt R M q).1, z.2 - (gridPt R M q).2) = 0
    simp only [TestFnR2.translate_toFun] at htr; rw [htr, mul_zero]

private lemma convApprox1_diff {R M : ℕ} {f g : TestFnR2} (hg : g.SupportedIn R) :
    (f.conv g - convApprox1 R M f g).supNorm ≤
      (((M + 1 : ℕ) : ℝ))⁻¹ * (f.partial1.supNorm + f.partial2.supNorm) *
        ∫ x : ℝ × ℝ, |g.toFun x| := by
  refine TestFnR2.supNorm_le _ fun z => ?_
  have hval : (f.conv g - convApprox1 R M f g).toFun z =
      ∑ q : Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R),
        ∫ x in gridCell R M q, g.toFun x * (f.toFun (z - x) - f.toFun (z - gridPt R M q)) := by
    have hconv : (f.conv g).toFun z = ∫ x : ℝ × ℝ, g.toFun x * f.toFun (z - x) := by
      rw [TestFnR2.conv_comm, TestFnR2.conv_toFun]
    have hpart := integral_gridCell_sum (R := R) (M := M)
      (φ := fun x : ℝ × ℝ => g.toFun x * f.toFun (z - x))
      ((g.continuous.mul (f.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        g.hasCompactSupport.mul_right)
      (fun x hx => by
        have hx' : x.1 < -(R : ℝ) ∨ (R : ℝ) ≤ x.1 ∨ x.2 < -(R : ℝ) ∨ (R : ℝ) ≤ x.2 := by
          rcases hx with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h.le)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h.le))
        rw [hg x hx', zero_mul])
    change (f.conv g).toFun z - (convApprox1 R M f g).toFun z = _
    rw [hconv, hpart, convApprox1_toFun, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [show gridWt R M g q * f.toFun (z - gridPt R M q) =
        ∫ x in gridCell R M q, g.toFun x * f.toFun (z - gridPt R M q) from (integral_mul_const _ _).symm,
      ← integral_sub]
    · exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun x _ => by ring
    · exact ((g.continuous.mul (f.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        g.hasCompactSupport.mul_right).integrableOn
    · exact (g.integrable.mul_const _).integrableOn
  rw [hval]
  have hpart_abs := integral_gridCell_sum (R := R) (M := M) (φ := fun x : ℝ × ℝ => |g.toFun x|)
    (g.continuous.abs.integrable_of_hasCompactSupport (g.hasCompactSupport.comp_left abs_zero))
    (fun x hx => by
      have hx' : x.1 < -(R : ℝ) ∨ (R : ℝ) ≤ x.1 ∨ x.2 < -(R : ℝ) ∨ (R : ℝ) ≤ x.2 := by
        rcases hx with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h.le)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h.le))
      rw [hg x hx', abs_zero])
  rw [hpart_abs, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  calc |∫ x in gridCell R M q, g.toFun x * (f.toFun (z - x) - f.toFun (z - gridPt R M q))|
      ≤ ∫ x in gridCell R M q, |g.toFun x * (f.toFun (z - x) - f.toFun (z - gridPt R M q))| := abs_integral_le_integral_abs
    _ ≤ ∫ x in gridCell R M q, (((M + 1 : ℕ) : ℝ))⁻¹ * (f.partial1.supNorm + f.partial2.supNorm) * |g.toFun x| := by
        refine setIntegral_mono_on ?_ ?_ (measurableSet_Ico.prod measurableSet_Ico) fun x hx => ?_
        · have hcont : Continuous (fun x : ℝ × ℝ => |g.toFun x * (f.toFun (z - x) - f.toFun (z - gridPt R M q))|) :=
            (g.continuous.mul ((f.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const)).abs
          have hcs : HasCompactSupport (fun x : ℝ × ℝ => |g.toFun x * (f.toFun (z - x) - f.toFun (z - gridPt R M q))|) :=
            HasCompactSupport.of_support_subset_isCompact g.hasCompactSupport fun x hx =>
              subset_tsupport _ fun h0 => hx (by simp [h0])
          exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
        · exact ((g.continuous.abs.integrable_of_hasCompactSupport (g.hasCompactSupport.comp_left abs_zero)).const_mul _).integrableOn
        · rw [abs_mul, mul_comm |g.toFun x|]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hd : |f.toFun (z - x) - f.toFun (z - gridPt R M q)| ≤
              |x.1 - (gridPt R M q).1| * f.partial1.supNorm + |x.2 - (gridPt R M q).2| * f.partial2.supNorm :=
            ((f.translate x - f.translate (gridPt R M q)).abs_le_supNorm z).trans
              (TestFnR2.supNorm_translate_sub_translate_le f x (gridPt R M q))
          have hcd := (gridCell_mem_abs_and_dist hx).2
          have h1 := mul_le_mul_of_nonneg_right hcd.1 f.partial1.supNorm_nonneg
          have h2 := mul_le_mul_of_nonneg_right hcd.2 f.partial2.supNorm_nonneg
          linarith
    _ = _ := integral_const_mul _ _

/-- **Exact Integral–Schwinger Convolution Exchange Theorem** for ALL `n : ℕ` and
`f, g : Fin n → TestFnR2`. -/
theorem phi4R2HDSchwinger_conv_eq_integral {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {n : ℕ} (f g : Fin n → TestFnR2) :
    ∫ x : Fin n → ℝ × ℝ, (∏ i : Fin n, (g i).toFun (x i)) *
        phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate (x i)) =
      phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).conv (g i)) := by
  have hrf (i : Fin n) := (f i).exists_suppRadius
  have hrg (i : Fin n) := (g i).exists_suppRadius
  let R : ℕ := max 1 (max (Finset.univ.sup fun i : Fin n => (hrf i).choose)
    (Finset.univ.sup fun i : Fin n => (hrg i).choose))
  have hR1 : 1 ≤ R := le_max_left 1 _
  have hsupp_box : ∀ (h : TestFnR2) (Rh : ℕ), (∀ x : ℝ × ℝ, (Rh : ℝ) ≤ max |x.1| |x.2| → h.toFun x = 0) →
      Rh ≤ R → h.SupportedIn R := fun h Rh hh hle x hx => by
    apply hh x; have hler : (Rh : ℝ) ≤ (R : ℝ) := by exact_mod_cast hle
    rcases hx with h1 | h1 | h1 | h1
    · exact le_trans hler (by rw [le_max_iff]; left; linarith [neg_le_abs x.1])
    · exact le_trans hler (by rw [le_max_iff]; left; linarith [le_abs_self x.1])
    · exact le_trans hler (by rw [le_max_iff]; right; linarith [neg_le_abs x.2])
    · exact le_trans hler (by rw [le_max_iff]; right; linarith [le_abs_self x.2])
  have hfR (i : Fin n) : (f i).SupportedIn R := hsupp_box (f i) _ (hrf i).choose_spec.2
    ((Finset.le_sup (f := fun j : Fin n => (hrf j).choose) (Finset.mem_univ i)).trans ((le_max_left _ _).trans (le_max_right 1 _)))
  have hgR (i : Fin n) : (g i).SupportedIn R := hsupp_box (g i) _ (hrg i).choose_spec.2
    ((Finset.le_sup (f := fun j : Fin n => (hrg j).choose) (Finset.mem_univ i)).trans ((le_max_right _ _).trans (le_max_right 1 _)))
  obtain ⟨A, hA, htel⟩ := phi4R2HDSchwinger_telescoping_le hm hlam (n := n) (R := R + R) (by omega)
  let approx (M : ℕ) (i : Fin n) : TestFnR2 := convApprox1 R M (f i) (g i)
  have hlim_rhs : Tendsto (fun M : ℕ => phi4R2HDSchwinger m hm lam hlam n (approx M))
      atTop (𝓝 (phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).conv (g i)))) := by
    let B_sup (i : Fin n) : ℝ := max ((f i).conv (g i)).supNorm
      (((f i).conv (g i)).supNorm + ((f i).partial1.supNorm + (f i).partial2.supNorm) * ∫ x : ℝ × ℝ, |(g i).toFun x|)
    let C_rhs : ℝ := (n.factorial : ℝ) * A ^ n * ∑ i : Fin n,
      (((f i).partial1.supNorm + (f i).partial2.supNorm) * ∫ x : ℝ × ℝ, |(g i).toFun x|) *
        ∏ j ∈ Finset.univ.erase i, B_sup j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C_rhs))
    rw [Real.norm_eq_abs, abs_sub_comm]
    refine (htel (fun i => (f i).conv (g i)) (approx M)
      (fun i => TestFnR2.conv_supportedIn (hfR i) (hgR i)) (fun i => convApprox1_supp (hfR i))).trans ?_
    have hsup_le (j : Fin n) : max ((f j).conv (g j)).supNorm (approx M j).supNorm ≤ B_sup j := by
      refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
      have htri : (approx M j).supNorm ≤ ((f j).conv (g j)).supNorm + ((f j).conv (g j) - approx M j).supNorm := by
        have hrew : approx M j = (f j).conv (g j) + (-((f j).conv (g j) - approx M j)) := by
          ext z; change (approx M j).toFun z = ((f j).conv (g j)).toFun z + -(((f j).conv (g j)).toFun z - (approx M j).toFun z); ring
        have hneg : (-((f j).conv (g j) - approx M j)).supNorm = ((f j).conv (g j) - approx M j).supNorm := by
          refine le_antisymm
            (TestFnR2.supNorm_le _ fun z => by
              change |-(((f j).conv (g j)).toFun z - (approx M j).toFun z)| ≤ _
              rw [abs_neg]; exact ((f j).conv (g j) - approx M j).abs_le_supNorm z)
            (TestFnR2.supNorm_le _ fun z => by
              change |((f j).conv (g j)).toFun z - (approx M j).toFun z| ≤ _
              rw [← abs_neg]; exact (-((f j).conv (g j) - approx M j)).abs_le_supNorm z)
        calc (approx M j).supNorm
            = ((f j).conv (g j) + (-((f j).conv (g j) - approx M j))).supNorm := congr_arg TestFnR2.supNorm hrew
          _ ≤ ((f j).conv (g j)).supNorm + (-((f j).conv (g j) - approx M j)).supNorm := TestFnR2.supNorm_add_le _ _
          _ = ((f j).conv (g j)).supNorm + ((f j).conv (g j) - approx M j).supNorm := by rw [hneg]
      refine htri.trans (add_le_add le_rfl ((convApprox1_diff (hgR j)).trans ?_))
      have hinv1 : (((M + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos M)
      have hnn : 0 ≤ ((f j).partial1.supNorm + (f j).partial2.supNorm) * ∫ x : ℝ × ℝ, |(g j).toFun x| :=
        mul_nonneg (add_nonneg (f j).partial1.supNorm_nonneg (f j).partial2.supNorm_nonneg) (integral_nonneg fun _ => abs_nonneg _)
      calc _ = (((M + 1 : ℕ) : ℝ))⁻¹ * (((f j).partial1.supNorm + (f j).partial2.supNorm) * ∫ x : ℝ × ℝ, |(g j).toFun x|) := by ring
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hinv1 hnn
        _ = _ := one_mul _
    have hsum_le : ∑ i : Fin n, ((f i).conv (g i) - approx M i).supNorm *
          (∏ j ∈ Finset.univ.erase i, max ((f j).conv (g j)).supNorm (approx M j).supNorm) ≤
        (1 / ((M : ℝ) + 1)) * ∑ i : Fin n,
          (((f i).partial1.supNorm + (f i).partial2.supNorm) * ∫ x : ℝ × ℝ, |(g i).toFun x|) *
            ∏ j ∈ Finset.univ.erase i, B_sup j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hprod : ∏ j ∈ Finset.univ.erase i, max ((f j).conv (g j)).supNorm (approx M j).supNorm ≤
          ∏ j ∈ Finset.univ.erase i, B_sup j :=
        Finset.prod_le_prod (fun _ _ => le_max_of_le_left (TestFnR2.supNorm_nonneg _)) fun j _ => hsup_le j
      calc ((f i).conv (g i) - approx M i).supNorm * _
          ≤ ((((M + 1 : ℕ) : ℝ))⁻¹ * ((f i).partial1.supNorm + (f i).partial2.supNorm) * ∫ x, |(g i).toFun x|) *
              ∏ j ∈ Finset.univ.erase i, B_sup j :=
            mul_le_mul (convApprox1_diff (hgR i)) hprod (Finset.prod_nonneg fun _ _ => le_max_of_le_left (TestFnR2.supNorm_nonneg _))
              (mul_nonneg (mul_nonneg (by positivity) (add_nonneg (f i).partial1.supNorm_nonneg (f i).partial2.supNorm_nonneg))
                (integral_nonneg fun _ => abs_nonneg _))
        _ = _ := by push_cast; rw [one_div]; ring
    calc (n.factorial : ℝ) * A ^ n * _ ≤ (n.factorial : ℝ) * A ^ n * ((1 / ((M : ℝ) + 1)) * _) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = C_rhs * (((M : ℝ) + 1)⁻¹) := by dsimp only [C_rhs]; rw [one_div]; ring
  have hlim_lhs : Tendsto (fun M : ℕ => phi4R2HDSchwinger m hm lam hlam n (approx M))
      atTop (𝓝 (∫ x : Fin n → ℝ × ℝ, (∏ i : Fin n, (g i).toFun (x i)) *
        phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate (x i)))) := by
    let C_S : ℝ := (n.factorial : ℝ) * A ^ n * ∑ i : Fin n,
      ((f i).partial1.supNorm + (f i).partial2.supNorm) * ∏ j ∈ Finset.univ.erase i, (f j).supNorm
    let C_lhs : ℝ := C_S * ∏ i : Fin n, ∫ x : ℝ × ℝ, |(g i).toFun x|
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C_lhs))
    rw [Real.norm_eq_abs]
    have hexpand : phi4R2HDSchwinger m hm lam hlam n (approx M) =
        ∑ α : Fin n → Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R),
          (∏ i : Fin n, gridWt R M (g i) (α i)) *
            phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate (gridPt R M (α i))) :=
      phi4R2HDSchwinger_map_univ_sum_smul hm hlam (fun i q => gridWt R M (g i) q) (fun i q => (f i).translate (gridPt R M q))
    let prodCell (α : Fin n → Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R)) : Set (Fin n → ℝ × ℝ) :=
      Set.univ.pi fun i => gridCell R M (α i)
    have hprod_meas (α : Fin n → Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R)) : MeasurableSet (prodCell α) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico.prod measurableSet_Ico
    have hterm_int (α : Fin n → Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R)) :
        (∏ i : Fin n, gridWt R M (g i) (α i)) * phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate (gridPt R M (α i))) =
          ∫ x in prodCell α, (∏ i : Fin n, (g i).toFun (x i)) *
            phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate (gridPt R M (α i))) := by
      rw [integral_mul_const]; congr 1
      change (∏ i : Fin n, ∫ y in gridCell R M (α i), (g i).toFun y) =
        ∫ x in Set.univ.pi (fun i => gridCell R M (α i)), ∏ i : Fin n, (g i).toFun (x i) ∂Measure.pi fun _ => volume
      rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod fun i y => (g i).toFun y]
    have hfull_int : ∫ x : Fin n → ℝ × ℝ, (∏ i : Fin n, (g i).toFun (x i)) *
          phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate (x i)) =
        ∑ α : Fin n → Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R), ∫ x in prodCell α,
          (∏ i : Fin n, (g i).toFun (x i)) * phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate (x i)) := by
      let Φ : (Fin n → ℝ × ℝ) → ℝ := fun x => (∏ i : Fin n, (g i).toFun (x i)) *
        phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate (x i))
      have hΦ_int : Integrable Φ volume :=
        ((continuous_finsetProd Finset.univ fun i _ => (g i).continuous.comp (continuous_apply i)).mul
          (phi4R2HDSchwinger_translate_continuous hm hlam f)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun i : Fin n => (g i).hasCompactSupport)
            fun x hx i _ => subset_tsupport _ fun h0 => hx (by
              change (∏ j : Fin n, (g j).toFun (x j)) * _ = 0
              rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]))
      have hbox_eq : ∫ x : Fin n → ℝ × ℝ, Φ x =
          ∫ x in Set.univ.pi (fun _ : Fin n => Set.Ico (-(R : ℝ)) (R : ℝ) ×ˢ Set.Ico (-(R : ℝ)) (R : ℝ)), Φ x := by
        have hae : (Set.univ.pi (fun _ : Fin n => Set.Ico (-(R : ℝ)) (R : ℝ) ×ˢ Set.Ico (-(R : ℝ)) (R : ℝ)) : Set (Fin n → ℝ × ℝ)) =ᵐ[volume]
            Set.univ.pi (fun _ : Fin n => Set.Icc (-(R : ℝ)) (R : ℝ) ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ)) := by
          change Measure.pi (fun _ : Fin n => (volume : Measure (ℝ × ℝ))) _ = _
          rw [Measure.ae_eq_set_pi]; intro _ _; exact Ico_prod_Ico_ae_eq_Icc (-(R : ℝ)) (R : ℝ)
        rw [setIntegral_congr_set hae, ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc.prod measurableSet_Icc)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ Set.univ.pi (fun _ : Fin n => Set.Icc (-(R : ℝ)) (R : ℝ) ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ))
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have : ∃ i : Fin n, x i ∉ Set.Icc (-(R : ℝ)) (R : ℝ) ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ) := by
            by_contra hall; push Not at hall; exact hx fun i _ => hall i
          rcases this with ⟨i, hi⟩; simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hi
          have hg0 : (g i).toFun (x i) = 0 := by
            rcases hi with (h | h) | (h | h)
            · exact hgR i (x i) (Or.inl h)
            · exact hgR i (x i) (Or.inr (Or.inl h.le))
            · exact hgR i (x i) (Or.inr (Or.inr (Or.inl h)))
            · exact hgR i (x i) (Or.inr (Or.inr (Or.inr h.le)))
          change (∏ j : Fin n, (g j).toFun (x j)) * _ = 0
          rw [Finset.prod_eq_zero (Finset.mem_univ i) hg0, zero_mul]
      have hunion : (⋃ α : Fin n → Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R), prodCell α) =
          Set.univ.pi (fun _ : Fin n => Set.Ico (-(R : ℝ)) (R : ℝ) ×ˢ Set.Ico (-(R : ℝ)) (R : ℝ)) := by
        ext x; simp only [Set.mem_iUnion, Set.mem_univ_pi, prodCell, gridCell, Set.mem_prod, ← gridIco_iUnion R M]
        constructor
        · rintro ⟨α, hα⟩ i; exact ⟨⟨(α i).1, (hα i).1⟩, ⟨(α i).2, (hα i).2⟩⟩
        · intro hx
          have hex (i : Fin n) : ∃ q : Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R), x i ∈ gridCell R M q := by
            rcases (hx i).1 with ⟨a, ha⟩; rcases (hx i).2 with ⟨b, hb⟩; exact ⟨(a, b), ha, hb⟩
          exact ⟨fun i => (hex i).choose, fun i => (hex i).choose_spec⟩
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n → Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R)))
          prodCell := fun α _ β _ hαβ => by
        rw [Function.onFun, Set.disjoint_left]; intro x hα hβ
        have : ∃ i : Fin n, α i ≠ β i := by by_contra hall; push Not at hall; exact hαβ (funext hall)
        rcases this with ⟨i, hi⟩
        by_cases h1 : (α i).1 = (β i).1
        · exact Set.disjoint_left.mp (gridIco_disjoint R M (Finset.mem_univ (α i).2) (Finset.mem_univ (β i).2)
            (fun h2 => hi (Prod.ext h1 h2))) (hα i (Set.mem_univ i)).2 (hβ i (Set.mem_univ i)).2
        · exact Set.disjoint_left.mp (gridIco_disjoint R M (Finset.mem_univ (α i).1) (Finset.mem_univ (β i).1) h1)
            (hα i (Set.mem_univ i)).1 (hβ i (Set.mem_univ i)).1
      rw [hbox_eq, ← hunion]
      simpa only [Finset.mem_univ, Set.iUnion_true] using
        integral_biUnion_finset Finset.univ (fun α _ => hprod_meas α) hdisj (fun α _ => hΦ_int.integrableOn)
    rw [hexpand, hfull_int]; simp_rw [hterm_int]; rw [← Finset.sum_sub_distrib]
    have hprod_abs : (∏ i : Fin n, ∫ y : ℝ × ℝ, |(g i).toFun y|) =
        ∑ α : Fin n → Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R),
          ∫ x in prodCell α, ∏ i : Fin n, |(g i).toFun (x i)| := by
      have h1 (i : Fin n) : ∫ y : ℝ × ℝ, |(g i).toFun y| =
          ∑ q : Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R), ∫ y in gridCell R M q, |(g i).toFun y| :=
        integral_gridCell_sum (R := R) (M := M)
          ((g i).continuous.abs.integrable_of_hasCompactSupport ((g i).hasCompactSupport.comp_left abs_zero))
          (fun x hx => by
        have hx' : x.1 < -(R : ℝ) ∨ (R : ℝ) ≤ x.1 ∨ x.2 < -(R : ℝ) ∨ (R : ℝ) ≤ x.2 := by
          rcases hx with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h.le)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h.le))
        rw [hgR i x hx', abs_zero])
      simp_rw [h1, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      change (∏ i : Fin n, ∫ y in gridCell R M (α i), |(g i).toFun y|) =
        ∫ x in Set.univ.pi (fun i => gridCell R M (α i)), ∏ i : Fin n, |(g i).toFun (x i)| ∂Measure.pi fun _ => volume
      rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod fun i y => |(g i).toFun y|]
    have hdiff_bd : |∑ α : Fin n → Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R),
          ((∫ x in prodCell α, (∏ i : Fin n, (g i).toFun (x i)) *
              phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate (gridPt R M (α i)))) -
           (∫ x in prodCell α, (∏ i : Fin n, (g i).toFun (x i)) *
              phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate (x i))))| ≤
        (C_S * (1 / ((M : ℝ) + 1))) * ∑ α : Fin n → Fin (2 * (M + 1) * R) × Fin (2 * (M + 1) * R),
          ∫ x in prodCell α, ∏ i : Fin n, |(g i).toFun (x i)| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      rw [← integral_sub]
      · calc |∫ x in prodCell α, ((∏ i : Fin n, (g i).toFun (x i)) *
                phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate (gridPt R M (α i))) -
              (∏ i : Fin n, (g i).toFun (x i)) *
                phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate (x i)))|
            ≤ ∫ x in prodCell α, |(∏ i : Fin n, (g i).toFun (x i)) *
                (phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate (gridPt R M (α i))) -
                 phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate (x i)))| :=
                abs_integral_le_integral_abs.trans_eq (setIntegral_congr_fun (hprod_meas α) fun x _ => by rw [mul_sub])
          _ ≤ ∫ x in prodCell α, (C_S * (1 / ((M : ℝ) + 1))) * ∏ i : Fin n, |(g i).toFun (x i)| := by
                refine setIntegral_mono_on ?_ ?_ (hprod_meas α) fun x hx => ?_
                · exact (((continuous_finsetProd Finset.univ fun i _ => (g i).continuous.comp (continuous_apply i)).mul
                    (continuous_const.sub (phi4R2HDSchwinger_translate_continuous hm hlam f))).abs.integrable_of_hasCompactSupport
                    (HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun i => (g i).hasCompactSupport)
                      fun x hx i _ => subset_tsupport _ fun h0 => hx (by
                        change |(∏ j : Fin n, (g j).toFun (x j)) * _| = 0
                        rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul, abs_zero]))).integrableOn
                · exact ((Integrable.fintype_prod fun i => (g i).continuous.abs.integrable_of_hasCompactSupport
                    ((g i).hasCompactSupport.comp_left abs_zero)).const_mul _).integrableOn
                · rw [abs_mul, Finset.abs_prod, mul_comm]
                  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                  have hbd := htel (fun i => (f i).translate (gridPt R M (α i))) (fun i => (f i).translate (x i))
                    (fun i => supportedIn_translate_box (hfR i) (gridPt_abs_le R M (α i)).1 (gridPt_abs_le R M (α i)).2)
                    (fun i => supportedIn_translate_box (hfR i)
                      (gridCell_mem_abs_and_dist (hx i (Set.mem_univ i))).1.1
                      (gridCell_mem_abs_and_dist (hx i (Set.mem_univ i))).1.2)
                  refine hbd.trans ?_
                  have hsum_le : ∑ i : Fin n, ((f i).translate (gridPt R M (α i)) - (f i).translate (x i)).supNorm *
                        (∏ j ∈ Finset.univ.erase i, max ((f j).translate (gridPt R M (α j))).supNorm ((f j).translate (x j)).supNorm) ≤
                      (1 / ((M : ℝ) + 1)) * ∑ i : Fin n,
                        ((f i).partial1.supNorm + (f i).partial2.supNorm) * ∏ j ∈ Finset.univ.erase i, (f j).supNorm := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_le_sum fun i _ => ?_
                    simp only [TestFnR2.supNorm_translate, max_self]
                    have hcd := (gridCell_mem_abs_and_dist (hx i (Set.mem_univ i))).2
                    have hd : ((f i).translate (gridPt R M (α i)) - (f i).translate (x i)).supNorm ≤
                        (((M + 1 : ℕ) : ℝ))⁻¹ * ((f i).partial1.supNorm + (f i).partial2.supNorm) := by
                      have h0 := TestFnR2.supNorm_translate_sub_translate_le (f i) (gridPt R M (α i)) (x i)
                      rw [abs_sub_comm (gridPt R M (α i)).1, abs_sub_comm (gridPt R M (α i)).2] at h0
                      have h1 := mul_le_mul_of_nonneg_right hcd.1 (f i).partial1.supNorm_nonneg
                      have h2 := mul_le_mul_of_nonneg_right hcd.2 (f i).partial2.supNorm_nonneg
                      linarith
                    calc _ ≤ ((((M + 1 : ℕ) : ℝ))⁻¹ * ((f i).partial1.supNorm + (f i).partial2.supNorm)) *
                            ∏ j ∈ Finset.univ.erase i, (f j).supNorm :=
                          mul_le_mul_of_nonneg_right hd (Finset.prod_nonneg fun _ _ => TestFnR2.supNorm_nonneg _)
                      _ = _ := by push_cast; rw [one_div]; ring
                  calc (n.factorial : ℝ) * A ^ n * _ ≤ (n.factorial : ℝ) * A ^ n * ((1 / ((M : ℝ) + 1)) * _) :=
                        mul_le_mul_of_nonneg_left hsum_le (by positivity)
                    _ = C_S * (1 / ((M : ℝ) + 1)) := by dsimp only [C_S]; ring
          _ = _ := integral_const_mul _ _
      · exact ((Integrable.fintype_prod fun i => (g i).integrable).mul_const _).integrableOn
      · exact (((continuous_finsetProd Finset.univ fun i _ => (g i).continuous.comp (continuous_apply i)).mul
          (phi4R2HDSchwinger_translate_continuous hm hlam f)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun i => (g i).hasCompactSupport)
            fun x hx i _ => subset_tsupport _ fun h0 => hx (by
              change (∏ j : Fin n, (g j).toFun (x j)) * _ = 0
              rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]))).integrableOn
    refine hdiff_bd.trans_eq ?_
    rw [← hprod_abs]; dsimp only [C_lhs]; rw [one_div]; ring
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

end

end SymmetryPhysics.QFT2D.Phi42D
