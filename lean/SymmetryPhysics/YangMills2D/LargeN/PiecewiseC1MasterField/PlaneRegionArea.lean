/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.ImmersedLoopDecomposition

/-!
# 2D Lebesgue Area and Topological Frontier Lemmas for Plane Face Regions

Provides reusable Fubini and point-set topology lemmas establishing that the boundary curve of a
vertically symmetric plane domain `symRegion a b h = {(x, y) | a < x < b ∧ -h x < y < h x}` is
its exact topological frontier (`frontier_symRegion`) and that its 2D Lebesgue measure equals
`ENNReal.ofReal (2 * ∫ x in a..b, h x)` (`volume_symRegion`), together with the exact
semicircular integral `integral_sqrt_sq_sub_sq_radius` and Gerono-lobe integral
`integral_gerono_lobe`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology

noncomputable section

/-- Open vertically symmetric region `{(x, y) | a < x < b ∧ -h x < y < h x}` in `ℝ²`. -/
def symRegion (a b : ℝ) (h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | a < p.1 ∧ p.1 < b ∧ -h p.1 < p.2 ∧ p.2 < h p.1 }

lemma isOpen_symRegion {a b : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Ioo a b)) :
    IsOpen (symRegion a b h) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ ⟨hax, hxb, hly, huy⟩
  have hIoo : Set.Ioo a b ∈ nhds x := Ioo_mem_nhds hax hxb
  have hcontAt : ContinuousAt h x := hh.continuousAt hIoo
  have h1' : ∀ᶠ p : ℝ × ℝ in nhds (x, y), a < p.1 ∧ p.1 < b :=
    (isOpen_Ioo.preimage continuous_fst).mem_nhds ⟨hax, hxb⟩
  have h2 : ∀ᶠ p : ℝ × ℝ in nhds (x, y), -h p.1 < p.2 := by
    have hcomp : ContinuousAt (fun p : ℝ × ℝ => -h p.1) (x, y) :=
      (hcontAt.comp (f := Prod.fst) continuousAt_fst).neg
    exact hcomp.tendsto.eventually_lt continuousAt_snd.tendsto hly
  have h3 : ∀ᶠ p : ℝ × ℝ in nhds (x, y), p.2 < h p.1 := by
    have hcomp : ContinuousAt (fun p : ℝ × ℝ => h p.1) (x, y) :=
      hcontAt.comp (f := Prod.fst) continuousAt_fst
    exact continuousAt_snd.tendsto.eventually_lt hcomp.tendsto huy
  filter_upwards [h1', h2, h3] with p hp1 hp2 hp3
  exact ⟨hp1.1, hp1.2, hp2, hp3⟩

/-- Exact topological frontier of `symRegion a b h` when `h` vanishes at `a, b` and is strictly
positive on `(a, b)`. -/
lemma frontier_symRegion {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc a b)) (ha : h a = 0) (hb : h b = 0)
    (hh_pos : ∀ x ∈ Set.Ioo a b, 0 < h x) :
    frontier (symRegion a b h) =
      { p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ (p.2 = h p.1 ∨ p.2 = -h p.1) } := by
  let S := symRegion a b h
  let C : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ -h p.1 ≤ p.2 ∧ p.2 ≤ h p.1 }
  have hopen : IsOpen S := isOpen_symRegion (hh_cont.mono Set.Ioo_subset_Icc_self)
  have hC_closed : IsClosed C := by
    rw [isClosed_iff_forall_filter]
    intro p l _ hC_le hp_le
    have hl : ∀ᶠ q in l, q ∈ C := Filter.le_principal_iff.mp hC_le
    have hle : Tendsto id l (nhds p) := hp_le
    have hx_mem : p.1 ∈ Set.Icc a b :=
      isClosed_Icc.mem_of_tendsto (continuous_fst.continuousAt.tendsto.comp hle)
        (hl.mono fun _ hq => hq.1)
    have hcont_at : ContinuousWithinAt (fun q : ℝ × ℝ => h q.1) { q | q.1 ∈ Set.Icc a b } p :=
      (hh_cont p.1 hx_mem).comp continuous_fst.continuousWithinAt fun _ hq => hq
    have hle_within : Tendsto id l (nhdsWithin p { q | q.1 ∈ Set.Icc a b }) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hle (hl.mono fun _ hq => hq.1)
    have hh_tend : Tendsto (fun q : ℝ × ℝ => h q.1) l (nhds (h p.1)) := hcont_at.tendsto.comp hle_within
    have hy_tend : Tendsto (fun q : ℝ × ℝ => q.2) l (nhds p.2) :=
      continuous_snd.continuousAt.tendsto.comp hle
    exact ⟨hx_mem, le_of_tendsto_of_tendsto hh_tend.neg hy_tend (hl.mono fun _ hq => hq.2.1),
      le_of_tendsto_of_tendsto hy_tend hh_tend (hl.mono fun _ hq => hq.2.2)⟩
  have hcl : closure S = C := by
    apply Set.Subset.antisymm
    · exact closure_minimal (fun _ hp => ⟨⟨hp.1.le, hp.2.1.le⟩, hp.2.2.1.le, hp.2.2.2.le⟩) hC_closed
    · rintro ⟨x, y⟩ ⟨hx, hly, huy⟩
      rw [mem_closure_iff_seq_limit]
      let m : ℝ := (a + b) / 2
      let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
      let xn : ℕ → ℝ := fun n => (1 - ε n) * x + ε n * m
      let yn : ℕ → ℝ := fun n => (1 - ε n) * min (max y (-h (xn n))) (h (xn n))
      have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by positivity
      have hε_lt1 : ∀ n : ℕ, ε n < 1 := fun n => by
        dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hxn_mem : ∀ n : ℕ, xn n ∈ Set.Ioo a b := fun n => by
        have h1 := hε_pos n; have h2 := hε_lt1 n
        exact ⟨by dsimp only [xn, m]; nlinarith [hx.1, hab], by dsimp only [xn, m]; nlinarith [hx.2, hab]⟩
      refine ⟨fun n => (xn n, yn n), fun n => ?_, ?_⟩
      · have hpos := hh_pos (xn n) (hxn_mem n)
        have h1 := hε_pos n; have h2 := hε_lt1 n
        have hcl_lo : -h (xn n) ≤ min (max y (-h (xn n))) (h (xn n)) :=
          le_min (le_max_right _ _) (by linarith)
        have hcl_hi : min (max y (-h (xn n))) (h (xn n)) ≤ h (xn n) := min_le_right _ _
        exact ⟨(hxn_mem n).1, (hxn_mem n).2,
          by dsimp only [yn]; nlinarith, by dsimp only [yn]; nlinarith⟩
      · have hε_zero : Tendsto ε atTop (nhds 0) := by
          have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
            tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
          exact (tendsto_inv_atTop_zero.comp hadd).congr fun n => by simp [ε, one_div]
        have hxn_lim : Tendsto xn atTop (nhds x) := by
          have h1 := ((tendsto_const_nhds (x := (1 : ℝ)).sub hε_zero).mul_const x).add
            (hε_zero.mul_const m)
          simpa [xn] using h1
        have hhn_lim : Tendsto (fun n => h (xn n)) atTop (nhds (h x)) := by
          have hwithin : Tendsto xn atTop (nhdsWithin x (Set.Icc a b)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxn_lim
              (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hxn_mem n))
          exact (hh_cont x hx).tendsto.comp hwithin
        have hyn_lim : Tendsto yn atTop (nhds y) := by
          have hclamp : Tendsto (fun n => min (max y (-h (xn n))) (h (xn n))) atTop
              (nhds (min (max y (-h x)) (h x))) :=
            (tendsto_const_nhds.max hhn_lim.neg).min hhn_lim
          rw [max_eq_left hly, min_eq_left huy] at hclamp
          have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub hε_zero).mul hclamp
          simpa [yn] using h1
        exact hxn_lim.prodMk_nhds hyn_lim
  rw [frontier, hcl, hopen.interior_eq]
  ext ⟨x, y⟩
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, C, S, symRegion]
  constructor
  · rintro ⟨⟨hx, hly, huy⟩, hnot⟩
    refine ⟨hx, ?_⟩
    by_cases hxa : x = a
    · subst hxa; rw [ha] at hly huy ⊢; left; linarith
    · by_cases hxb : x = b
      · subst hxb; rw [hb] at hly huy ⊢; left; linarith
      · have hax : a < x := lt_of_le_of_ne hx.1 (Ne.symm hxa)
        have hxb' : x < b := lt_of_le_of_ne hx.2 hxb
        by_contra hne
        push Not at hne
        exact hnot ⟨hax, hxb', lt_of_le_of_ne hly (Ne.symm hne.2), lt_of_le_of_ne huy hne.1⟩
  · rintro ⟨hx, rfl | rfl⟩
    · refine ⟨⟨hx, ?_, le_rfl⟩, fun h => lt_irrefl _ h.2.2.2⟩
      have hnn : 0 ≤ h x := by
        by_cases hxa : x = a
        · rw [hxa, ha]
        · by_cases hxb : x = b
          · rw [hxb, hb]
          · exact (hh_pos x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩).le
      linarith
    · refine ⟨⟨hx, le_rfl, ?_⟩, fun h => lt_irrefl _ h.2.2.1⟩
      have hnn : 0 ≤ h x := by
        by_cases hxa : x = a
        · rw [hxa, ha]
        · by_cases hxb : x = b
          · rw [hxb, hb]
          · exact (hh_pos x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩).le
      linarith

/-- Exact 2D Lebesgue measure of `symRegion a b h` via Fubini's theorem. -/
lemma volume_symRegion {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc a b)) (hh_nn : ∀ x ∈ Set.Ioo a b, 0 ≤ h x) :
    volume (symRegion a b h) = ENNReal.ofReal (2 * ∫ x in a..b, h x) := by
  have hmeas : MeasurableSet (symRegion a b h) :=
    (isOpen_symRegion (hh_cont.mono Set.Ioo_subset_Icc_self)).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : (fun x : ℝ => volume (Prod.mk x ⁻¹' symRegion a b h)) =
      Set.indicator (Set.Ioo a b) (fun x => ENNReal.ofReal (2 * h x)) := by
    funext x
    by_cases hx : x ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' symRegion a b h = Set.Ioo (-h x) (h x) := by
        ext y; simp [symRegion, hx.1, hx.2]
      rw [hpre, Real.volume_Ioo]
      congr 1; ring
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' symRegion a b h = ∅ := by
        ext y; simp only [Set.mem_preimage, symRegion, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false]
        intro hp; exact hx ⟨hp.1, hp.2.1⟩
      rw [hpre, measure_empty]
  rw [hslice, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint : IntegrableOn (fun x => 2 * h x) (Set.Ioc a b) volume :=
    ((continuousOn_const.mul hh_cont).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hnn : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), 0 ≤ 2 * h x := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun x hx => mul_nonneg zero_le_two (hh_nn x hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul]

/-- Exact semicircular integral `∫_{-R}^R √(R² - x²) dx = π R² / 2` for `R ≥ 0`. -/
lemma integral_sqrt_sq_sub_sq_radius {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in (-R)..R, Real.sqrt (R ^ 2 - x ^ 2) = Real.pi * R ^ 2 / 2 := by
  have hchg := intervalIntegral.integral_comp_mul_deriv' (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (f := fun θ => R * Real.sin θ) (f' := fun θ => R * Real.cos θ)
    (g := fun x => Real.sqrt (R ^ 2 - x ^ 2))
    (fun θ _ => (Real.hasDerivAt_sin θ).const_mul R)
    (by fun_prop) (by fun_prop)
  simp only [Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one, Function.comp_def] at hchg
  rw [← hchg]
  have hsimp : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      Real.sqrt (R ^ 2 - (R * Real.sin θ) ^ 2) * (R * Real.cos θ) =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), R ^ 2 * (Real.cos θ) ^ 2 := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have hsq : R ^ 2 - (R * Real.sin θ) ^ 2 = (R * Real.cos θ) ^ 2 := by
      linear_combination -(R ^ 2) * Real.sin_sq_add_cos_sq θ
    rw [hsq, Real.sqrt_sq (mul_nonneg hR hcos_nn)]; ring
  rw [hsimp]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ => R ^ 2 * (θ / 2 + Real.sin (2 * θ) / 4))
    (f' := fun θ => R ^ 2 * (Real.cos θ) ^ 2)
    (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (fun θ _ => by
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
      have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) (Real.cos (2 * θ) / 2) θ := by
        have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
        exact (((Real.hasDerivAt_sin (2 * θ)).comp θ ha).div_const 4).congr_deriv (by ring)
      refine ((h1.add h2).const_mul (R ^ 2)).congr_deriv ?_
      rw [Real.cos_two_mul]; ring)
    ((continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _)
  rw [hftc]
  have hpi1 : Real.sin (2 * (Real.pi / 2)) = 0 := by rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  have hpi2 : Real.sin (2 * -(Real.pi / 2)) = 0 := by
    rw [show 2 * -(Real.pi / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero]
  rw [hpi1, hpi2]; ring

/-- Exact Gerono-lobe area integral `∫₀ᵃ (1 / a) x √(a² - x²) dx = a² / 3` for `a > 0`. -/
lemma integral_gerono_lobe {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, (1 / a) * x * Real.sqrt (a ^ 2 - x ^ 2) = a ^ 2 / 3 := by
  have hchg := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := Real.pi / 2)
    (f := fun θ => a * Real.sin θ) (f' := fun θ => a * Real.cos θ)
    (g := fun x => (1 / a) * x * Real.sqrt (a ^ 2 - x ^ 2))
    (fun θ _ => (Real.hasDerivAt_sin θ).const_mul a)
    (by fun_prop) (by fun_prop)
  simp only [Real.sin_zero, Real.sin_pi_div_two, mul_zero, mul_one, Function.comp_def] at hchg
  rw [← hchg]
  have hsimp : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (1 / a) * (a * Real.sin θ) * Real.sqrt (a ^ 2 - (a * Real.sin θ) ^ 2) * (a * Real.cos θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), a ^ 2 * Real.sin θ * (Real.cos θ) ^ 2 := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hsq : a ^ 2 - (a * Real.sin θ) ^ 2 = (a * Real.cos θ) ^ 2 := by
      linear_combination -(a ^ 2) * Real.sin_sq_add_cos_sq θ
    rw [hsq, Real.sqrt_sq (mul_nonneg ha.le hcos_nn)]
    field_simp [ha.ne']
  rw [hsimp]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ => -(a ^ 2 / 3) * (Real.cos θ) ^ 3)
    (f' := fun θ => a ^ 2 * Real.sin θ * (Real.cos θ) ^ 2)
    (a := (0 : ℝ)) (b := Real.pi / 2)
    (fun θ _ => by
      have hd := ((Real.hasDerivAt_cos θ).pow 3).const_mul (-(a ^ 2 / 3))
      exact hd.congr_deriv (by ring))
    ((continuous_const.mul Real.continuous_sin |>.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _)
  rw [hftc, Real.cos_pi_div_two, Real.cos_zero]; ring

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
