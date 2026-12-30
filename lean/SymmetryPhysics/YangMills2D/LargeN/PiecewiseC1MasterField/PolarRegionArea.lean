/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.PlaneRegionArea

/-!
# Polar-Coordinate 2D Lebesgue Area and Frontier Lemmas for Star-Shaped Plane Regions

Provides the polar-coordinate counterpart of `PlaneRegionArea.lean` for open star-shaped sectors
`polarRegion α ρ = { (r cos φ, r sin φ) | -α < φ < α, 0 < r < ρ φ }` with `0 < α < π`:

1. **`isOpen_polarRegion` & `frontier_polarRegion`:**
   proves that `polarRegion α ρ` is open in `ℝ²` and, when `ρ` is continuous on `[-α, α]`,
   vanishes at `±α`, and is strictly positive on `(-α, α)`, its topological boundary `frontier` is
   precisely `polarCurve α ρ = {(ρ φ * cos φ, ρ φ * sin φ) | φ ∈ [-α, α]}`.
2. **`volume_polarRegion` & `volume_closure_polarRegion`:**
   proves via `MeasureTheory.lintegral_comp_polarCoord_symm` and Fubini that
   `volume (polarRegion α ρ) = ENNReal.ofReal ((1 / 2) * ∫ φ in (-α)..α, (ρ φ) ^ 2)` and that
   `volume (closure (polarRegion α ρ)) = volume (polarRegion α ρ)`.
3. **`frontier_nested_polarRegion` & `volume_nested_polarRegion`:**
   for strictly nested polar regions `Ω_in ⊆ Ω_big` (`0 < α_in < α_big < π`, `ρ_in < ρ_big` on
   `(-α_in, α_in)`), proves `frontier (Ω_big \ closure Ω_in) = frontier Ω_big ∪ frontier Ω_in` and
   `volume (Ω_big \ closure Ω_in) = volume Ω_big - volume Ω_in`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology

noncomputable section

/-- Open polar-coordinate sector `{(r cos φ, r sin φ) | -α < φ < α ∧ 0 < r < ρ φ}` in `ℝ²`,
defined directly via `polarCoord` (whose `source` is the slit plane `ℝ² \ (-∞, 0] × {0}`). -/
def polarRegion (α : ℝ) (ρ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | p ∈ polarCoord.source ∧
    -(α) < (polarCoord p).2 ∧ (polarCoord p).2 < α ∧ (polarCoord p).1 < ρ (polarCoord p).2 }

lemma mem_polarRegion_iff {α : ℝ} (hα_lt : α < Real.pi) {ρ : ℝ → ℝ} (p : ℝ × ℝ) :
    p ∈ polarRegion α ρ ↔
      ∃ r φ : ℝ, 0 < r ∧ -α < φ ∧ φ < α ∧ r < ρ φ ∧ p = (r * Real.cos φ, r * Real.sin φ) := by
  constructor
  · rintro ⟨hsrc, hlo, hhi, hrad⟩
    refine ⟨(polarCoord p).1, (polarCoord p).2, ?_, hlo, hhi, hrad, ?_⟩
    · have hmem : polarCoord p ∈ polarCoord.target := polarCoord.map_source hsrc
      simpa [polarCoord_target] using hmem.1
    · have hinv : polarCoord.symm (polarCoord p) = p := polarCoord.left_inv hsrc
      exact hinv.symm
  · rintro ⟨r, φ, hr, hlo, hhi, hrad, rfl⟩
    have hφ_mem : φ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
    have htgt : (r, φ) ∈ polarCoord.target := by
      simp [polarCoord_target, hr, hφ_mem.1, hφ_mem.2]
    have hright : polarCoord (polarCoord.symm (r, φ)) = (r, φ) := polarCoord.right_inv htgt
    refine ⟨polarCoord.map_target htgt, ?_, ?_, ?_⟩
    · change -α < (polarCoord (polarCoord.symm (r, φ))).2; rw [hright]; exact hlo
    · change (polarCoord (polarCoord.symm (r, φ))).2 < α; rw [hright]; exact hhi
    · change (polarCoord (polarCoord.symm (r, φ))).1 < ρ (polarCoord (polarCoord.symm (r, φ))).2
      rw [hright]; exact hrad

lemma isOpen_polarRegion {α : ℝ} {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ioo (-α) α)) :
    IsOpen (polarRegion α ρ) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hsrc, hlo, hhi, hrad⟩
  have hsrc_nhds : polarCoord.source ∈ nhds p := polarCoord.open_source.mem_nhds hsrc
  have hpc : ContinuousAt polarCoord p := polarCoord.continuousOn.continuousAt hsrc_nhds
  have hφ : ContinuousAt (fun q => (polarCoord q).2) p := continuousAt_snd.comp hpc
  have hr : ContinuousAt (fun q => (polarCoord q).1) p := continuousAt_fst.comp hpc
  have hρ_at : ContinuousAt ρ (polarCoord p).2 := hρ.continuousAt (Ioo_mem_nhds hlo hhi)
  have h1 : ∀ᶠ q in nhds p, q ∈ polarCoord.source := hsrc_nhds
  have h2 : ∀ᶠ q in nhds p, -α < (polarCoord q).2 :=
    tendsto_const_nhds.eventually_lt hφ.tendsto hlo
  have h3 : ∀ᶠ q in nhds p, (polarCoord q).2 < α :=
    hφ.tendsto.eventually_lt tendsto_const_nhds hhi
  have h4 : ∀ᶠ q in nhds p, (polarCoord q).1 < ρ (polarCoord q).2 :=
    hr.tendsto.eventually_lt (hρ_at.comp (f := fun q => (polarCoord q).2) hφ).tendsto hrad
  filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 hq4
  exact ⟨hq1, hq2, hq3, hq4⟩

/-- Closed polar sector `{(r cos φ, r sin φ) | φ ∈ [-α, α], 0 ≤ r ≤ ρ φ}`. -/
def polarClosed (α : ℝ) (ρ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | ∃ r φ : ℝ, 0 ≤ r ∧ φ ∈ Set.Icc (-α) α ∧ r ≤ ρ φ ∧
    p = (r * Real.cos φ, r * Real.sin φ) }

/-- Polar boundary curve `{(ρ φ * cos φ, ρ φ * sin φ) | φ ∈ [-α, α]}`. -/
def polarCurve (α : ℝ) (ρ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | ∃ φ ∈ Set.Icc (-α) α, p = (ρ φ * Real.cos φ, ρ φ * Real.sin φ) }

private lemma polar_eq_zero_imp_r_zero {r φ : ℝ}
    (h : (r * Real.cos φ, r * Real.sin φ) = (0, 0)) : r = 0 := by
  have h1 : r * Real.cos φ = 0 := congrArg Prod.fst h
  have h2 : r * Real.sin φ = 0 := congrArg Prod.snd h
  have hsq : r ^ 2 = 0 := by
    linear_combination (r * Real.cos φ) * h1 + (r * Real.sin φ) * h2 -
      r ^ 2 * Real.sin_sq_add_cos_sq φ
  exact sq_eq_zero_iff.mp hsq

private lemma polar_pair_eq_of_eq {r₁ φ₁ r₂ φ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hφ₁ : φ₁ ∈ Set.Ioo (-Real.pi) Real.pi) (hφ₂ : φ₂ ∈ Set.Ioo (-Real.pi) Real.pi)
    (heq : (r₁ * Real.cos φ₁, r₁ * Real.sin φ₁) = (r₂ * Real.cos φ₂, r₂ * Real.sin φ₂)) :
    r₁ = r₂ ∧ φ₁ = φ₂ := by
  have ht1 : (r₁, φ₁) ∈ polarCoord.target := ⟨hr₁, hφ₁⟩
  have ht2 : (r₂, φ₂) ∈ polarCoord.target := ⟨hr₂, hφ₂⟩
  have h := congrArg polarCoord heq
  change polarCoord (polarCoord.symm (r₁, φ₁)) = polarCoord (polarCoord.symm (r₂, φ₂)) at h
  rw [polarCoord.right_inv ht1, polarCoord.right_inv ht2] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

lemma closure_polarRegion {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < Real.pi) {ρ : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Set.Icc (-α) α))
    (hρ_pos : ∀ φ ∈ Set.Ioo (-α) α, 0 < ρ φ) :
    closure (polarRegion α ρ) = polarClosed α ρ := by
  have hclosed : IsClosed (polarClosed α ρ) := by
    let K : Set (ℝ × ℝ) := { q : ℝ × ℝ | q.2 ∈ Set.Icc (-α) α ∧ 0 ≤ q.1 ∧ q.1 ≤ ρ q.2 }
    have hK_eq : polarClosed α ρ = polarCoord.symm '' K := by
      ext p; constructor
      · rintro ⟨r, φ, hr, hφ, hle, rfl⟩; exact ⟨(r, φ), ⟨hφ, hr, hle⟩, rfl⟩
      · rintro ⟨⟨r, φ⟩, ⟨hφ, hr, hle⟩, rfl⟩; exact ⟨r, φ, hr, hφ, hle, rfl⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ_cont
    have hK_sub : K ⊆ Set.Icc (0 : ℝ) M ×ˢ Set.Icc (-α) α := fun q hq =>
      ⟨⟨hq.2.1, hq.2.2.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM q.2 hq.1))⟩,
        hq.1⟩
    have hK_closed : IsClosed K := by
      rw [isClosed_iff_forall_filter]
      intro q l _ hK_le hq_le
      have hl : ∀ᶠ x in l, x ∈ K := Filter.le_principal_iff.mp hK_le
      have hle : Tendsto id l (nhds q) := hq_le
      have hφ_mem : q.2 ∈ Set.Icc (-α) α :=
        isClosed_Icc.mem_of_tendsto (continuous_snd.continuousAt.tendsto.comp hle)
          (hl.mono fun _ hx => hx.1)
      have hr_nn : 0 ≤ q.1 :=
        isClosed_Ici.mem_of_tendsto (continuous_fst.continuousAt.tendsto.comp hle)
          (hl.mono fun _ hx => hx.2.1)
      have hcont_at : ContinuousWithinAt (fun x : ℝ × ℝ => ρ x.2) { x | x.2 ∈ Set.Icc (-α) α } q :=
        (hρ_cont q.2 hφ_mem).comp continuous_snd.continuousWithinAt fun _ hx => hx
      have hwithin : Tendsto id l (nhdsWithin q { x | x.2 ∈ Set.Icc (-α) α }) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hle (hl.mono fun _ hx => hx.1)
      exact ⟨hφ_mem, hr_nn, le_of_tendsto_of_tendsto (continuous_fst.continuousAt.tendsto.comp hle)
        (hcont_at.tendsto.comp hwithin) (hl.mono fun _ hx => hx.2.2)⟩
    have hK_compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
    rw [hK_eq]
    exact (hK_compact.image continuous_polarCoord_symm).isClosed
  apply Set.Subset.antisymm
  · refine closure_minimal (fun p hp => ?_) hclosed
    rcases (mem_polarRegion_iff hα_lt p).mp hp with ⟨r, φ, hr, hlo, hhi, hrad, rfl⟩
    exact ⟨r, φ, hr.le, ⟨hlo.le, hhi.le⟩, hrad.le, rfl⟩
  · rintro p ⟨r, φ, hr, hφ, hle, rfl⟩
    rw [mem_closure_iff_seq_limit]
    let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
    let φn : ℕ → ℝ := fun n => (1 - ε n) * φ
    let rn : ℕ → ℝ := fun n => (1 - ε n) * min r (ρ (φn n)) + (ε n / 2) * ρ (φn n)
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by positivity
    have hε_lt1 : ∀ n : ℕ, ε n < 1 := fun n => by
      dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hφn_mem : ∀ n : ℕ, φn n ∈ Set.Ioo (-α) α := fun n => by
      have h1 := hε_pos n; have h2 := hε_lt1 n
      exact ⟨by dsimp only [φn]; nlinarith [hφ.1], by dsimp only [φn]; nlinarith [hφ.2]⟩
    refine ⟨fun n => (rn n * Real.cos (φn n), rn n * Real.sin (φn n)), fun n => ?_, ?_⟩
    · rw [mem_polarRegion_iff hα_lt]
      have hρn_pos := hρ_pos (φn n) (hφn_mem n)
      have h1 := hε_pos n; have h2 := hε_lt1 n
      have hmin_nn : 0 ≤ min r (ρ (φn n)) := le_min hr hρn_pos.le
      have hmin_le : min r (ρ (φn n)) ≤ ρ (φn n) := min_le_right _ _
      exact ⟨rn n, φn n, by dsimp only [rn]; nlinarith, (hφn_mem n).1, (hφn_mem n).2,
        by dsimp only [rn]; nlinarith, rfl⟩
    · have hε_zero : Tendsto ε atTop (nhds 0) := by
        have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        exact (tendsto_inv_atTop_zero.comp hadd).congr fun n => by simp [ε, one_div]
      have hφn_lim : Tendsto φn atTop (nhds φ) := by
        simpa [φn] using (tendsto_const_nhds (x := (1 : ℝ)).sub hε_zero).mul_const φ
      have hρn_lim : Tendsto (fun n => ρ (φn n)) atTop (nhds (ρ φ)) := by
        have hwithin : Tendsto φn atTop (nhdsWithin φ (Set.Icc (-α) α)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφn_lim
            (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hφn_mem n))
        exact (hρ_cont φ hφ).tendsto.comp hwithin
      have hrn_lim : Tendsto rn atTop (nhds r) := by
        have hmin_lim : Tendsto (fun n => min r (ρ (φn n))) atTop (nhds (min r (ρ φ))) :=
          tendsto_const_nhds.min hρn_lim
        rw [min_eq_left hle] at hmin_lim
        simpa [rn] using ((tendsto_const_nhds (x := (1 : ℝ)).sub hε_zero).mul hmin_lim).add
          ((hε_zero.div_const 2).mul hρn_lim)
      exact (continuous_polarCoord_symm.tendsto (r, φ)).comp (hrn_lim.prodMk_nhds hφn_lim)

lemma frontier_polarRegion {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < Real.pi) {ρ : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Set.Icc (-α) α)) (hρ_neg : ρ (-α) = 0) (hρ_pos_end : ρ α = 0)
    (hρ_pos : ∀ φ ∈ Set.Ioo (-α) α, 0 < ρ φ) :
    frontier (polarRegion α ρ) = polarCurve α ρ := by
  have hopen : IsOpen (polarRegion α ρ) := isOpen_polarRegion (hρ_cont.mono Set.Ioo_subset_Icc_self)
  rw [frontier, closure_polarRegion hα_pos hα_lt hρ_cont hρ_pos, hopen.interior_eq]
  ext p
  simp only [Set.mem_sdiff, polarClosed, polarCurve, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨r, φ, hr, hφ, hle, rfl⟩, hnot⟩
    by_cases hr0 : r = 0
    · subst hr0; refine ⟨α, ⟨by linarith, le_rfl⟩, ?_⟩; simp [hρ_pos_end]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hlo : -α < φ := lt_of_le_of_ne hφ.1 fun h => by subst h; linarith [hρ_neg]
      have hhi : φ < α := lt_of_le_of_ne hφ.2 fun h => by subst h; linarith [hρ_pos_end]
      have hreq : r = ρ φ := by
        by_contra hne
        exact hnot ((mem_polarRegion_iff hα_lt _).mpr ⟨r, φ, hr_pos, hlo, hhi, lt_of_le_of_ne hle hne, rfl⟩)
      exact ⟨φ, hφ, by rw [hreq]⟩
  · rintro ⟨φ, hφ, rfl⟩
    have hρ_nn : 0 ≤ ρ φ := by
      by_cases h1 : φ = -α
      · rw [h1, hρ_neg]
      · by_cases h2 : φ = α
        · rw [h2, hρ_pos_end]
        · exact (hρ_pos φ ⟨lt_of_le_of_ne hφ.1 (Ne.symm h1), lt_of_le_of_ne hφ.2 h2⟩).le
    refine ⟨⟨ρ φ, φ, hρ_nn, hφ, le_rfl, rfl⟩, fun hmem => ?_⟩
    rcases (mem_polarRegion_iff hα_lt _).mp hmem with ⟨r', φ', hr', hlo', hhi', hrad', heq⟩
    have hρ_pos' : 0 < ρ φ := by
      by_contra h0
      have heq0 : ρ φ = 0 := le_antisymm (le_of_not_gt h0) hρ_nn
      rw [heq0, zero_mul, zero_mul] at heq
      exact hr'.ne' (polar_eq_zero_imp_r_zero heq.symm)
    obtain ⟨hr_eq, hφ_eq⟩ := polar_pair_eq_of_eq hρ_pos' hr'
      ⟨by linarith [hφ.1], by linarith [hφ.2]⟩ ⟨by linarith, by linarith⟩ heq
    rw [← hφ_eq, ← hr_eq] at hrad'; exact lt_irrefl _ hrad'

/-- Exact 2D Lebesgue measure of `polarRegion α ρ` via `MeasureTheory.lintegral_comp_polarCoord_symm`. -/
lemma volume_polarRegion {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < Real.pi) {ρ : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Set.Icc (-α) α)) (hρ_nn : ∀ φ ∈ Set.Ioo (-α) α, 0 ≤ ρ φ) :
    volume (polarRegion α ρ) = ENNReal.ofReal ((1 / 2 : ℝ) * ∫ φ in (-α)..α, (ρ φ) ^ 2) := by
  let S := polarRegion α ρ
  have hmeas : MeasurableSet S := (isOpen_polarRegion (hρ_cont.mono Set.Ioo_subset_Icc_self)).measurableSet
  rw [← lintegral_indicator_one hmeas, ← lintegral_comp_polarCoord_symm]
  let A : Set (ℝ × ℝ) := { q : ℝ × ℝ | 0 < q.1 ∧ -α < q.2 ∧ q.2 < α ∧ q.1 < ρ q.2 }
  have hA_eq : A = (polarCoord.symm ⁻¹' S) ∩ polarCoord.target := by
    ext ⟨r, φ⟩
    constructor
    · rintro ⟨hr, hlo, hhi, hrad⟩
      exact ⟨(mem_polarRegion_iff hα_lt _).mpr ⟨r, φ, hr, hlo, hhi, hrad, rfl⟩,
        ⟨hr, ⟨by linarith, by linarith⟩⟩⟩
    · rintro ⟨hm, htgt⟩
      have hright := polarCoord.right_inv htgt
      have h2 := hm.2
      rw [hright] at h2
      exact ⟨htgt.1, h2.1, h2.2.1, h2.2.2⟩
  have hA_meas : MeasurableSet A :=
    hA_eq ▸ (continuous_polarCoord_symm.measurable hmeas).inter polarCoord.open_target.measurableSet
  have hind : ∀ q ∈ polarCoord.target,
      ENNReal.ofReal q.1 • S.indicator 1 (polarCoord.symm q) =
        A.indicator (fun q => ENNReal.ofReal q.1) q := fun q htgt => by
    have hiff : polarCoord.symm q ∈ S ↔ q ∈ A := by
      rw [hA_eq]; exact ⟨fun h => ⟨h, htgt⟩, fun h => h.1⟩
    by_cases hA : q ∈ A
    · rw [Set.indicator_of_mem (hiff.mpr hA), Set.indicator_of_mem hA]; simp
    · rw [Set.indicator_of_notMem (mt hiff.mp hA), Set.indicator_of_notMem hA]; simp
  have hsub : A ⊆ polarCoord.target := hA_eq ▸ Set.inter_subset_right
  have hcongr : ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 • S.indicator 1 (polarCoord.symm q) =
      ∫⁻ q : ℝ × ℝ, A.indicator (fun q => ENNReal.ofReal q.1) q := by
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hind,
      setLIntegral_indicator hA_meas, Set.inter_eq_left.mpr hsub, ← lintegral_indicator hA_meas]
  rw [hcongr, Measure.volume_eq_prod,
    lintegral_prod_symm (f := A.indicator (fun q => ENNReal.ofReal q.1))
      ((ENNReal.continuous_ofReal.comp continuous_fst).measurable.indicator hA_meas).aemeasurable]
  have hinner : ∀ φ : ℝ,
      ∫⁻ r : ℝ, A.indicator (fun q => ENNReal.ofReal q.1) (r, φ) =
        Set.indicator (Set.Ioo (-α) α) (fun φ => ENNReal.ofReal ((1 / 2 : ℝ) * (ρ φ) ^ 2)) φ := by
    intro φ
    by_cases hφ : φ ∈ Set.Ioo (-α) α
    · rw [Set.indicator_of_mem hφ]
      have hslice : (fun r : ℝ => A.indicator (fun q => ENNReal.ofReal q.1) (r, φ)) =
          Set.indicator (Set.Ioo (0 : ℝ) (ρ φ)) (fun r => ENNReal.ofReal r) := by
        funext r
        by_cases hr : r ∈ Set.Ioo (0 : ℝ) (ρ φ)
        · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (show (r, φ) ∈ A from ⟨hr.1, hφ.1, hφ.2, hr.2⟩)]
        · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (fun h => hr ⟨h.1, h.2.2.2⟩)]
      rw [hslice, lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hint : IntegrableOn (fun r : ℝ => r) (Set.Ioc 0 (ρ φ)) volume :=
        continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hnn : ∀ᵐ r ∂(volume.restrict (Set.Ioc 0 (ρ φ))), 0 ≤ r := by
        rw [ae_restrict_iff' measurableSet_Ioc]; exact Eventually.of_forall fun r hr => hr.1.le
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
        ← intervalIntegral.integral_of_le (hρ_nn φ hφ)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r : ℝ => (1 / 2 : ℝ) * r ^ 2) (f' := fun r => r) (a := 0) (b := ρ φ)
        (fun r _ => (((hasDerivAt_id r).pow 2).const_mul (1 / 2)).congr_deriv (by simp only [id]; ring))
        (continuous_id.intervalIntegrable _ _)
      rw [hftc]; congr 1; ring
    · rw [Set.indicator_of_notMem hφ]
      have hzero : (fun r : ℝ => A.indicator (fun q => ENNReal.ofReal q.1) (r, φ)) = fun _ => (0 : ENNReal) :=
        funext fun r => Set.indicator_of_notMem (f := fun q : ℝ × ℝ => ENNReal.ofReal q.1)
          (fun h => hφ ⟨h.2.1, h.2.2.1⟩)
      rw [hzero, lintegral_zero]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint2 : IntegrableOn (fun φ => (1 / 2 : ℝ) * (ρ φ) ^ 2) (Set.Ioc (-α) α) volume :=
    ((continuousOn_const.mul (hρ_cont.pow 2)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hnn2 : ∀ᵐ φ ∂(volume.restrict (Set.Ioc (-α) α)), 0 ≤ (1 / 2 : ℝ) * (ρ φ) ^ 2 :=
    Eventually.of_forall fun φ => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint2 hnn2,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]

/-- The 2D Lebesgue measure of `polarCurve α ρ` is zero. -/
lemma volume_polarCurve_eq_zero {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < Real.pi) {ρ : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Set.Icc (-α) α)) (hρ_neg : ρ (-α) = 0) (hρ_pos_end : ρ α = 0)
    (hρ_pos : ∀ φ ∈ Set.Ioo (-α) α, 0 < ρ φ) :
    volume (polarCurve α ρ) = 0 := by
  have hmeas : MeasurableSet (polarCurve α ρ) := by
    rw [← frontier_polarRegion hα_pos hα_lt hρ_cont hρ_neg hρ_pos_end hρ_pos]
    exact isClosed_frontier.measurableSet
  rw [← lintegral_indicator_one hmeas, ← lintegral_comp_polarCoord_symm]
  let G : Set (ℝ × ℝ) := { q : ℝ × ℝ | q.2 ∈ Set.Ioo (-α) α ∧ q.1 = ρ q.2 }
  have hG_eq : G = (polarCoord.symm ⁻¹' polarCurve α ρ) ∩ polarCoord.target := by
    ext ⟨r, φ⟩
    constructor
    · rintro ⟨hφ, hr⟩
      dsimp only at hφ hr; subst hr
      exact ⟨⟨φ, Set.Ioo_subset_Icc_self hφ, rfl⟩,
        ⟨hρ_pos φ hφ, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩⟩⟩
    · rintro ⟨⟨φ', hφ', heq⟩, htgt⟩
      have hr_pos : 0 < r := htgt.1
      have hρ_pos' : 0 < ρ φ' := by
        by_contra h0
        have hnn : 0 ≤ ρ φ' := by
          by_cases h1 : φ' = -α
          · rw [h1, hρ_neg]
          · by_cases h2 : φ' = α
            · rw [h2, hρ_pos_end]
            · exact (hρ_pos φ' ⟨lt_of_le_of_ne hφ'.1 (Ne.symm h1), lt_of_le_of_ne hφ'.2 h2⟩).le
        have heq0 : ρ φ' = 0 := le_antisymm (le_of_not_gt h0) hnn
        rw [heq0, zero_mul, zero_mul] at heq
        exact hr_pos.ne' (polar_eq_zero_imp_r_zero heq)
      obtain ⟨hr_eq, hφ_eq⟩ := polar_pair_eq_of_eq hr_pos hρ_pos' htgt.2
        ⟨by linarith [hφ'.1], by linarith [hφ'.2]⟩ heq
      subst hφ_eq
      refine ⟨⟨lt_of_le_of_ne hφ'.1 fun h => by subst h; linarith [hρ_neg],
        lt_of_le_of_ne hφ'.2 fun h => by subst h; linarith [hρ_pos_end]⟩, hr_eq⟩
  have hG_meas : MeasurableSet G :=
    hG_eq ▸ (continuous_polarCoord_symm.measurable hmeas).inter polarCoord.open_target.measurableSet
  have hind : ∀ q ∈ polarCoord.target,
      ENNReal.ofReal q.1 • (polarCurve α ρ).indicator 1 (polarCoord.symm q) =
        G.indicator (fun q => ENNReal.ofReal q.1) q := fun q htgt => by
    have hiff : polarCoord.symm q ∈ polarCurve α ρ ↔ q ∈ G := by
      rw [hG_eq]; exact ⟨fun h => ⟨h, htgt⟩, fun h => h.1⟩
    by_cases hG : q ∈ G
    · rw [Set.indicator_of_mem (hiff.mpr hG), Set.indicator_of_mem hG]; simp
    · rw [Set.indicator_of_notMem (mt hiff.mp hG), Set.indicator_of_notMem hG]; simp
  have hsub : G ⊆ polarCoord.target := hG_eq ▸ Set.inter_subset_right
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hind,
    setLIntegral_indicator hG_meas, Set.inter_eq_left.mpr hsub, ← lintegral_indicator hG_meas,
    Measure.volume_eq_prod,
    lintegral_prod_symm (f := G.indicator (fun q => ENNReal.ofReal q.1))
      ((ENNReal.continuous_ofReal.comp continuous_fst).measurable.indicator hG_meas).aemeasurable]
  have hslice_zero : ∀ φ : ℝ, ∫⁻ r : ℝ, G.indicator (fun q => ENNReal.ofReal q.1) (r, φ) = 0 := fun φ => by
    refine lintegral_eq_zero_iff'
      (((ENNReal.continuous_ofReal.comp continuous_fst).measurable.indicator hG_meas).comp
        (measurable_id.prodMk measurable_const)).aemeasurable |>.mpr ?_
    filter_upwards [ae_iff.mpr (show volume { r : ℝ | ¬(r ≠ ρ φ) } = 0 by simp)] with r hr
    exact Set.indicator_of_notMem (f := fun q : ℝ × ℝ => ENNReal.ofReal q.1) fun h => hr h.2
  simp [hslice_zero]

lemma volume_closure_polarRegion {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < Real.pi) {ρ : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Set.Icc (-α) α)) (hρ_neg : ρ (-α) = 0) (hρ_pos_end : ρ α = 0)
    (hρ_pos : ∀ φ ∈ Set.Ioo (-α) α, 0 < ρ φ) :
    volume (closure (polarRegion α ρ)) = volume (polarRegion α ρ) := by
  have hopen : IsOpen (polarRegion α ρ) := isOpen_polarRegion (hρ_cont.mono Set.Ioo_subset_Icc_self)
  have hsplit : closure (polarRegion α ρ) = polarRegion α ρ ∪ frontier (polarRegion α ρ) := by
    rw [frontier, hopen.interior_eq, Set.union_sdiff_cancel subset_closure]
  have hdisj : Disjoint (polarRegion α ρ) (frontier (polarRegion α ρ)) := by
    rw [frontier, hopen.interior_eq]; exact disjoint_sdiff_self_right
  rw [hsplit, measure_union hdisj isClosed_frontier.measurableSet,
    frontier_polarRegion hα_pos hα_lt hρ_cont hρ_neg hρ_pos_end hρ_pos,
    volume_polarCurve_eq_zero hα_pos hα_lt hρ_cont hρ_neg hρ_pos_end hρ_pos, add_zero]

/-! ### Nested Polar Regions (`Ω_big \ closure Ω_in`) -/

/-- For strictly nested polar regions `Ω_in = polarRegion α_in ρ_in` and `Ω_big = polarRegion α_big ρ_big`
with `0 < α_in < α_big < π` and `ρ_in < ρ_big` on `(-α_in, α_in)`, the topological frontier of the
crescent `Ω_big \ closure Ω_in` is the exact union `polarCurve α_big ρ_big ∪ polarCurve α_in ρ_in`. -/
lemma frontier_nested_polarRegion {α_in α_big : ℝ} (hα_in : 0 < α_in) (hα_lt : α_in < α_big)
    (hα_big : α_big < Real.pi) {ρ_in ρ_big : ℝ → ℝ}
    (hρ_in_cont : ContinuousOn ρ_in (Set.Icc (-α_in) α_in))
    (hρ_in_neg : ρ_in (-α_in) = 0) (hρ_in_end : ρ_in α_in = 0)
    (hρ_in_pos : ∀ φ ∈ Set.Ioo (-α_in) α_in, 0 < ρ_in φ)
    (hρ_big_cont : ContinuousOn ρ_big (Set.Icc (-α_big) α_big))
    (hρ_big_neg : ρ_big (-α_big) = 0) (hρ_big_end : ρ_big α_big = 0)
    (hρ_big_pos : ∀ φ ∈ Set.Ioo (-α_big) α_big, 0 < ρ_big φ)
    (hstrict : ∀ φ ∈ Set.Ioo (-α_in) α_in, ρ_in φ < ρ_big φ) :
    frontier (polarRegion α_big ρ_big \ closure (polarRegion α_in ρ_in)) =
      polarCurve α_big ρ_big ∪ polarCurve α_in ρ_in := by
  let Ω_in := polarRegion α_in ρ_in
  let Ω_big := polarRegion α_big ρ_big
  let U := Ω_big \ closure Ω_in
  have hopen_in : IsOpen Ω_in := isOpen_polarRegion (hρ_in_cont.mono Set.Ioo_subset_Icc_self)
  have hopen_big : IsOpen Ω_big := isOpen_polarRegion (hρ_big_cont.mono Set.Ioo_subset_Icc_self)
  have hopen_U : IsOpen U := hopen_big.sdiff isClosed_closure
  have hclos_in : closure Ω_in = polarClosed α_in ρ_in :=
    closure_polarRegion hα_in (hα_lt.trans hα_big) hρ_in_cont hρ_in_pos
  have hclos_big : closure Ω_big = polarClosed α_big ρ_big :=
    closure_polarRegion (hα_in.trans hα_lt) hα_big hρ_big_cont hρ_big_pos
  have hsub_in_big : Ω_in ⊆ Ω_big := fun p hp => by
    rcases (mem_polarRegion_iff (hα_lt.trans hα_big) p).mp hp with ⟨r, φ, hr, hlo, hhi, hrad, rfl⟩
    exact (mem_polarRegion_iff hα_big _).mpr
      ⟨r, φ, hr, by linarith, by linarith, hrad.trans (hstrict φ ⟨hlo, hhi⟩), rfl⟩
  have hsub_clos : closure Ω_in ⊆ closure Ω_big := closure_mono hsub_in_big
  have hnot_clos_of_gt : ∀ {r φ : ℝ}, 0 < r → φ ∈ Set.Ioo (-α_big) α_big →
      (φ ∈ Set.Ioo (-α_in) α_in → ρ_in φ < r) →
      (r * Real.cos φ, r * Real.sin φ) ∉ closure Ω_in := fun {r φ} hr hφ hgt hmem => by
    rw [hclos_in] at hmem
    rcases hmem with ⟨r', φ', hr', hφ', hle', heq⟩
    have hr'_pos : 0 < r' := lt_of_le_of_ne hr' fun h0 => by
      subst h0; simp only [zero_mul] at heq; exact hr.ne' (polar_eq_zero_imp_r_zero heq)
    obtain ⟨hr_eq, hφ_eq⟩ := polar_pair_eq_of_eq hr hr'_pos
      ⟨by linarith [hφ.1], by linarith [hφ.2]⟩ ⟨by linarith [hφ'.1], by linarith [hφ'.2]⟩ heq
    subst hφ_eq
    have hlo' : -α_in < φ := lt_of_le_of_ne hφ'.1 fun h => by subst h; linarith [hρ_in_neg]
    have hhi' : φ < α_in := lt_of_le_of_ne hφ'.2 fun h => by subst h; linarith [hρ_in_end]
    linarith [hgt ⟨hlo', hhi'⟩]
  have hzero_mem_closU : ((0 : ℝ), (0 : ℝ)) ∈ closure U := by
    rw [mem_closure_iff_seq_limit]
    let φ₀ := (α_in + α_big) / 2
    have hφ₀_big : φ₀ ∈ Set.Ioo (-α_big) α_big := ⟨by dsimp only [φ₀]; linarith, by dsimp only [φ₀]; linarith⟩
    have hρ₀ : 0 < ρ_big φ₀ := hρ_big_pos φ₀ hφ₀_big
    let rn : ℕ → ℝ := fun n => ρ_big φ₀ / ((n : ℝ) + 2)
    refine ⟨fun n => (rn n * Real.cos φ₀, rn n * Real.sin φ₀), fun n => ?_, ?_⟩
    · have hrn_pos : 0 < rn n := by positivity
      have hrn_lt : rn n < ρ_big φ₀ := by
        dsimp only [rn]; rw [div_lt_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      refine ⟨(mem_polarRegion_iff hα_big _).mpr ⟨rn n, φ₀, hrn_pos, hφ₀_big.1, hφ₀_big.2, hrn_lt, rfl⟩,
        hnot_clos_of_gt hrn_pos hφ₀_big fun h => by dsimp only [φ₀] at h; linarith [h.2]⟩
    · have hrn_lim : Tendsto rn atTop (nhds 0) := by
        have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        simpa [rn, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hadd).const_mul (ρ_big φ₀)
      simpa [Function.comp_def] using
        (continuous_polarCoord_symm.tendsto (0, φ₀)).comp (hrn_lim.prodMk_nhds tendsto_const_nhds)
  have hclos_U : closure U = closure Ω_big \ Ω_in := by
    apply Set.Subset.antisymm
    · refine closure_minimal (fun p hp => ⟨subset_closure hp.1, fun hin => hp.2 (subset_closure hin)⟩)
        (isClosed_closure.sdiff hopen_in)
    · rintro p ⟨hp_big, hp_notin⟩
      by_cases hpU : p ∈ U
      · exact subset_closure hpU
      · rw [hclos_big] at hp_big
        rcases hp_big with ⟨r, φ, hr, hφ, hle, rfl⟩
        by_cases hr0 : r = 0
        · subst hr0; simpa using hzero_mem_closU
        · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
          have hφ_open : φ ∈ Set.Ioo (-α_big) α_big :=
            ⟨lt_of_le_of_ne hφ.1 fun h => by subst h; linarith [hρ_big_neg],
             lt_of_le_of_ne hφ.2 fun h => by subst h; linarith [hρ_big_end]⟩
          rw [mem_closure_iff_seq_limit]
          by_cases hφ_in : φ ∈ Set.Ioo (-α_in) α_in
          · have hge : ρ_in φ ≤ r := by
              by_contra hlt
              exact hp_notin ((mem_polarRegion_iff (hα_lt.trans hα_big) _).mpr
                ⟨r, φ, hr_pos, hφ_in.1, hφ_in.2, lt_of_not_ge hlt, rfl⟩)
            have hgap : 0 < ρ_big φ - ρ_in φ := sub_pos.mpr (hstrict φ hφ_in)
            let rn : ℕ → ℝ := fun n =>
              if r = ρ_big φ then ρ_big φ - (ρ_big φ - ρ_in φ) / ((n : ℝ) + 2)
              else r + (ρ_big φ - r) / ((n : ℝ) + 2)
            refine ⟨fun n => (rn n * Real.cos φ, rn n * Real.sin φ), fun n => ?_, ?_⟩
            · have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              have hrn_lo : ρ_in φ < rn n := by
                dsimp only [rn]; split_ifs with heq
                · have : (ρ_big φ - ρ_in φ) / ((n : ℝ) + 2) < ρ_big φ - ρ_in φ := by
                    rw [div_lt_iff₀ (by positivity)]; nlinarith
                  linarith
                · have : 0 < (ρ_big φ - r) / ((n : ℝ) + 2) :=
                    div_pos (sub_pos.mpr (lt_of_le_of_ne hle heq)) (by positivity)
                  linarith
              have hrn_hi : rn n < ρ_big φ := by
                dsimp only [rn]; split_ifs with heq
                · have : 0 < (ρ_big φ - ρ_in φ) / ((n : ℝ) + 2) := by positivity
                  linarith
                · have hlt : r < ρ_big φ := lt_of_le_of_ne hle heq
                  have : (ρ_big φ - r) / ((n : ℝ) + 2) < ρ_big φ - r := by
                    rw [div_lt_iff₀ (by positivity)]; nlinarith
                  linarith
              have hrn_pos : 0 < rn n := (hρ_in_pos φ hφ_in).trans hrn_lo
              refine ⟨(mem_polarRegion_iff hα_big _).mpr ⟨rn n, φ, hrn_pos, hφ_open.1, hφ_open.2, hrn_hi, rfl⟩,
                hnot_clos_of_gt hrn_pos hφ_open fun _ => hrn_lo⟩
            · have hinv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (nhds 0) := by
                simpa [Function.comp_def] using
                  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
              have hrn_lim : Tendsto rn atTop (nhds r) := by
                dsimp only [rn]; split_ifs with heq
                · rw [heq]; simpa [div_eq_mul_inv] using
                    tendsto_const_nhds.sub (hinv0.const_mul (ρ_big φ - ρ_in φ))
                · simpa [div_eq_mul_inv] using
                    tendsto_const_nhds.add (hinv0.const_mul (ρ_big φ - r))
              simpa [Function.comp_def] using
                (continuous_polarCoord_symm.tendsto (r, φ)).comp (hrn_lim.prodMk_nhds tendsto_const_nhds)
          · -- `φ ∉ (-α_in, α_in)` and `0 < r ≤ ρ_big φ`
            let rn : ℕ → ℝ := fun n => (1 - 1 / ((n : ℝ) + 2)) * r
            refine ⟨fun n => (rn n * Real.cos φ, rn n * Real.sin φ), fun n => ?_, ?_⟩
            · have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
              have h2 : 1 / ((n : ℝ) + 2) < 1 := by
                rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
              have hrn_pos : 0 < rn n := by dsimp only [rn]; nlinarith
              have hrn_lt : rn n < ρ_big φ := by dsimp only [rn]; nlinarith
              refine ⟨(mem_polarRegion_iff hα_big _).mpr ⟨rn n, φ, hrn_pos, hφ_open.1, hφ_open.2, hrn_lt, rfl⟩,
                hnot_clos_of_gt hrn_pos hφ_open fun h => (hφ_in h).elim⟩
            · have hinv0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) := by
                simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
                  (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
              have hrn_lim : Tendsto rn atTop (nhds r) := by
                simpa [rn] using (tendsto_const_nhds (x := (1 : ℝ)).sub hinv0).mul_const r
              simpa [Function.comp_def] using
                (continuous_polarCoord_symm.tendsto (r, φ)).comp (hrn_lim.prodMk_nhds tendsto_const_nhds)
  have hfr_big := frontier_polarRegion (hα_in.trans hα_lt) hα_big hρ_big_cont hρ_big_neg hρ_big_end hρ_big_pos
  have hfr_in := frontier_polarRegion hα_in (hα_lt.trans hα_big) hρ_in_cont hρ_in_neg hρ_in_end hρ_in_pos
  rw [← hfr_big, ← hfr_in, frontier, hclos_U, hopen_U.interior_eq,
    frontier, hopen_big.interior_eq, frontier, hopen_in.interior_eq]
  ext p; simp only [U, Set.mem_sdiff, Set.mem_union]
  constructor
  · rintro ⟨⟨hp_cb, hp_nin⟩, hnotU⟩
    by_cases hp_b : p ∈ Ω_big
    · right; refine ⟨?_, hp_nin⟩
      by_contra hnc; exact hnotU ⟨hp_b, hnc⟩
    · left; exact ⟨hp_cb, hp_b⟩
  · rintro (⟨hp_cb, hp_nb⟩ | ⟨hp_ci, hp_nin⟩)
    · exact ⟨⟨hp_cb, fun hi => hp_nb (hsub_in_big hi)⟩, fun h => hp_nb h.1⟩
    · exact ⟨⟨hsub_clos hp_ci, hp_nin⟩, fun h => h.2 hp_ci⟩

/-- Exact 2D Lebesgue measure of the nested crescent `Ω_big \ closure Ω_in`:
`volume (Ω_big \ closure Ω_in) = volume Ω_big - volume Ω_in`. -/
lemma volume_nested_polarRegion {α_in α_big : ℝ} (hα_in : 0 < α_in) (hα_lt : α_in < α_big)
    (hα_big : α_big < Real.pi) {ρ_in ρ_big : ℝ → ℝ}
    (hρ_in_cont : ContinuousOn ρ_in (Set.Icc (-α_in) α_in))
    (hρ_in_neg : ρ_in (-α_in) = 0) (hρ_in_end : ρ_in α_in = 0)
    (hρ_in_pos : ∀ φ ∈ Set.Ioo (-α_in) α_in, 0 < ρ_in φ)
    (hρ_big_cont : ContinuousOn ρ_big (Set.Icc (-α_big) α_big))
    (hstrict : ∀ φ ∈ Set.Ioo (-α_in) α_in, ρ_in φ < ρ_big φ) :
    volume (polarRegion α_big ρ_big \ closure (polarRegion α_in ρ_in)) =
      volume (polarRegion α_big ρ_big) - volume (polarRegion α_in ρ_in) := by
  let Ω_in := polarRegion α_in ρ_in
  let Ω_big := polarRegion α_big ρ_big
  have hsub : Ω_in ⊆ Ω_big := fun p hp => by
    rcases (mem_polarRegion_iff (hα_lt.trans hα_big) p).mp hp with ⟨r, φ, hr, hlo, hhi, hrad, rfl⟩
    exact (mem_polarRegion_iff hα_big _).mpr
      ⟨r, φ, hr, by linarith, by linarith, hrad.trans (hstrict φ ⟨hlo, hhi⟩), rfl⟩
  have hvol_clos : volume (closure Ω_in) = volume Ω_in :=
    volume_closure_polarRegion hα_in (hα_lt.trans hα_big) hρ_in_cont hρ_in_neg hρ_in_end hρ_in_pos
  have hvol_in_fin : volume Ω_in ≠ ⊤ := by
    rw [volume_polarRegion hα_in (hα_lt.trans hα_big) hρ_in_cont fun φ hφ => (hρ_in_pos φ hφ).le]
    exact ENNReal.ofReal_ne_top
  have hvol_inter : volume (Ω_big ∩ closure Ω_in) = volume Ω_in :=
    le_antisymm ((measure_mono Set.inter_subset_right).trans hvol_clos.le)
      (measure_mono (Set.subset_inter hsub subset_closure))
  have hsplit : Ω_big = (Ω_big \ closure Ω_in) ∪ (Ω_big ∩ closure Ω_in) :=
    (Set.sdiff_union_inter Ω_big (closure Ω_in)).symm
  have hdisj : Disjoint (Ω_big \ closure Ω_in) (Ω_big ∩ closure Ω_in) :=
    Set.disjoint_of_subset_right Set.inter_subset_right disjoint_sdiff_self_left
  have hmeas_big : MeasurableSet Ω_big :=
    (isOpen_polarRegion (hρ_big_cont.mono Set.Ioo_subset_Icc_self)).measurableSet
  have hadd : volume Ω_big = volume (Ω_big \ closure Ω_in) + volume Ω_in := by
    conv_lhs => rw [hsplit]
    rw [measure_union hdisj (hmeas_big.inter isClosed_closure.measurableSet), hvol_inter]
  rw [hadd, ENNReal.add_sub_cancel_right hvol_in_fin]

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
