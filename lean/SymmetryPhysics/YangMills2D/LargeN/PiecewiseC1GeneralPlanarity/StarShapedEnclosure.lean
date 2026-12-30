/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1GeneralPlanarity.StarShapedLoop

/-!
# Family 1: Automatic 2D Lebesgue `FaceEnclosure` for Arbitrary Star-Shaped `C¹` Loops

For EVERY positive `2π`-periodic `C¹` radial profile `p : StarShapedRadialProfile`, proves
automatically that the open star-shaped domain
`Ω_r = {q ∈ ℝ² | ‖q‖ < r(arg q)}`
satisfies:
1. `(0, 0) ∈ Ω_r` and `IsOpen Ω_r` (`zero_mem_starRegion`, `isOpen_starRegion`);
2. `frontier Ω_r = p.toImmersedLoop.toPlaneGraph.faceBoundaryImage p.innerFace`
   (`frontier_starRegion`);
3. `MeasureTheory.volume Ω_r = ENNReal.ofReal (p.toImmersedLoop.toPlaneGraph.faceSignedArea p.innerFace)`
   (`volume_starRegion`, `toFaceEnclosure`);
4. Combined with `StarShapedLoop.lean`, packages `masterField_limit` certifying the `U(N)` and
   `SU(N)` large-`N` limits `⟨W_{γ_r}⟩_N → exp(-volume(Ω_r) / 2)` as well as the explicit `k = 2`
   and `k = 3` Biane/Laguerre winding formulas.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.BianeMasterField
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

namespace StarShapedRadialProfile

variable (p : StarShapedRadialProfile)

/-- Open star-shaped domain `Ω_r = {q ∈ ℝ² | ‖q‖ < r(arg q)}` enclosed by `γ_r` (contains `(0, 0)`). -/
def starRegion : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | ‖vecToComplex q‖ < p.r (Complex.arg (vecToComplex q)) }

lemma zero_mem_starRegion : ((0 : ℝ), (0 : ℝ)) ∈ p.starRegion := by
  change ‖vecToComplex (0, 0)‖ < p.r (Complex.arg (vecToComplex (0, 0)))
  have h0 : vecToComplex (0, 0) = 0 := by apply Complex.ext <;> simp [vecToComplex]
  rw [h0, norm_zero]
  exact p.pos _

private lemma continuousAt_r_arg {q : ℝ × ℝ} (hq : q ≠ (0, 0)) :
    ContinuousAt (fun x : ℝ × ℝ => p.r (Complex.arg (vecToComplex x))) q := by
  by_cases hsrc : q ∈ polarCoord.source
  · have heq : (fun x : ℝ × ℝ => p.r (Complex.arg (vecToComplex x))) =ᶠ[nhds q]
        (fun x : ℝ × ℝ => p.r (polarCoord x).2) := by
      filter_upwards [polarCoord.open_source.mem_nhds hsrc] with x hx
      have hinv := polarCoord.left_inv hx
      have htgt := polarCoord.map_source hx
      have hr : 0 < (polarCoord x).1 := htgt.1
      conv_lhs => rw [← hinv]
      exact p.r_arg_polar (polarCoord x).1 hr (polarCoord x).2
    exact ((p.cont_r.continuousAt.comp (continuousAt_snd.comp
      (polarCoord.continuousOn.continuousAt (polarCoord.open_source.mem_nhds hsrc))))).congr heq.symm
  · have hneg_src : (-q.1, -q.2) ∈ polarCoord.source := by
      simp only [polarCoord_source, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt,
        not_ne_iff] at hsrc ⊢
      left
      have hx_ne : q.1 ≠ 0 := fun h0 => hq (Prod.ext h0 hsrc.2)
      linarith [lt_of_le_of_ne hsrc.1 hx_ne]
    have hneg_nhds : { x : ℝ × ℝ | (-x.1, -x.2) ∈ polarCoord.source } ∈ nhds q :=
      (polarCoord.open_source.preimage (continuous_fst.neg.prodMk continuous_snd.neg)).mem_nhds hneg_src
    have heq : (fun x : ℝ × ℝ => p.r (Complex.arg (vecToComplex x))) =ᶠ[nhds q]
        (fun x : ℝ × ℝ => p.r ((polarCoord (-x.1, -x.2)).2 + Real.pi)) := by
      filter_upwards [hneg_nhds] with x hx
      have hinv := polarCoord.left_inv hx
      have htgt := polarCoord.map_source hx
      have hr : 0 < (polarCoord (-x.1, -x.2)).1 := htgt.1
      have h1 : (polarCoord (-x.1, -x.2)).1 * Real.cos (polarCoord (-x.1, -x.2)).2 = -x.1 :=
        congrArg Prod.fst hinv
      have h2 : (polarCoord (-x.1, -x.2)).1 * Real.sin (polarCoord (-x.1, -x.2)).2 = -x.2 :=
        congrArg Prod.snd hinv
      have hx_eq : x = ((polarCoord (-x.1, -x.2)).1 * Real.cos ((polarCoord (-x.1, -x.2)).2 + Real.pi),
          (polarCoord (-x.1, -x.2)).1 * Real.sin ((polarCoord (-x.1, -x.2)).2 + Real.pi)) := by
        rw [Real.cos_add_pi, Real.sin_add_pi]
        exact Prod.ext (by linarith) (by linarith)
      conv_lhs => rw [hx_eq]
      exact p.r_arg_polar _ hr _
    have hcont : ContinuousAt (fun x : ℝ × ℝ => p.r ((polarCoord (-x.1, -x.2)).2 + Real.pi)) q := by
      have hneg_cont : ContinuousAt (fun x : ℝ × ℝ => (-x.1, -x.2)) q :=
        (continuous_fst.neg.prodMk continuous_snd.neg).continuousAt
      have hpc : ContinuousAt polarCoord (-q.1, -q.2) :=
        polarCoord.continuousOn.continuousAt (polarCoord.open_source.mem_nhds hneg_src)
      exact p.cont_r.continuousAt.comp
        ((continuousAt_snd.comp (hpc.comp (f := fun x : ℝ × ℝ => (-x.1, -x.2)) hneg_cont)).add
          continuousAt_const)
    exact hcont.congr heq.symm

private lemma continuous_norm_vecToComplex : Continuous (fun x : ℝ × ℝ => ‖vecToComplex x‖) := by
  have hvc : Continuous vecToComplex :=
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_const (y := Complex.I)))).congr
      fun x => by apply Complex.ext <;> simp [vecToComplex]
  exact continuous_norm.comp hvc

lemma isOpen_starRegion : IsOpen p.starRegion := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  by_cases h0 : q = (0, 0)
  · subst h0
    obtain ⟨m, hm_pos, hm_le⟩ := p.exists_pos_lower_bound
    have hball : { x : ℝ × ℝ | ‖vecToComplex x‖ < m } ∈ nhds ((0 : ℝ), (0 : ℝ)) := by
      have h0n : ‖vecToComplex (0, 0)‖ < m := by
        have hv0 : vecToComplex (0, 0) = 0 := by apply Complex.ext <;> simp [vecToComplex]
        rw [hv0, norm_zero]; exact hm_pos
      exact (isOpen_Iio.preimage continuous_norm_vecToComplex).mem_nhds h0n
    filter_upwards [hball] with x hx
    exact lt_of_lt_of_le hx (hm_le _)
  · exact continuous_norm_vecToComplex.continuousAt.tendsto.eventually_lt
      (p.continuousAt_r_arg h0).tendsto hq

lemma closure_starRegion :
    closure p.starRegion = { q : ℝ × ℝ | ‖vecToComplex q‖ ≤ p.r (Complex.arg (vecToComplex q)) } := by
  let C : Set (ℝ × ℝ) := { q : ℝ × ℝ | ‖vecToComplex q‖ ≤ p.r (Complex.arg (vecToComplex q)) }
  have hC_closed : IsClosed C := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro q hq
    simp only [Set.mem_compl_iff, C, Set.mem_ofPred_eq, not_le] at hq
    have hne : q ≠ (0, 0) := by
      intro h0; subst h0
      have hv0 : vecToComplex (0, 0) = 0 := by apply Complex.ext <;> simp [vecToComplex]
      rw [hv0, norm_zero] at hq
      linarith [p.pos (Complex.arg 0)]
    have hev : ∀ᶠ x in nhds q, p.r (Complex.arg (vecToComplex x)) < ‖vecToComplex x‖ :=
      (p.continuousAt_r_arg hne).tendsto.eventually_lt continuous_norm_vecToComplex.continuousAt.tendsto hq
    filter_upwards [hev] with x hx
    simp only [Set.mem_compl_iff, C, Set.mem_ofPred_eq, not_le]
    exact hx
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ hx => show ‖vecToComplex _‖ ≤ _ from le_of_lt hx) hC_closed
  · intro q hq
    by_cases h0 : q = (0, 0)
    · subst h0; exact subset_closure p.zero_mem_starRegion
    · rw [mem_closure_iff_seq_limit]
      let c : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
      refine ⟨fun n => (c n * q.1, c n * q.2), fun n => ?_, ?_⟩
      · have hc_pos : 0 < c n := by
          dsimp only [c]; have : 1 / ((n : ℝ) + 2) < 1 := by
            rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
          linarith
        have hc_lt : c n < 1 := by
          dsimp only [c]; have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
        have hvc : vecToComplex (c n * q.1, c n * q.2) = (c n : ℂ) * vecToComplex q := by
          apply Complex.ext <;> simp [vecToComplex]
        have hnorm_pos : 0 < ‖vecToComplex q‖ := norm_pos_iff.mpr (vecToComplex_ne_zero h0)
        change ‖vecToComplex (c n * q.1, c n * q.2)‖ < p.r (Complex.arg (vecToComplex (c n * q.1, c n * q.2)))
        rw [hvc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
          Complex.arg_real_mul _ hc_pos]
        exact lt_of_lt_of_le (by nlinarith) hq
      · have hinv0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) := by
          simpa [one_div, Function.comp_def] using
            tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        have hc_lim : Tendsto c atTop (nhds 1) := by
          simpa [c] using tendsto_const_nhds (x := (1 : ℝ)).sub hinv0
        simpa using (hc_lim.mul_const q.1).prodMk_nhds (hc_lim.mul_const q.2)

lemma frontier_starRegion :
    frontier p.starRegion = p.toImmersedLoop.toPlaneGraph.faceBoundaryImage p.innerFace := by
  rw [frontier, p.closure_starRegion, p.isOpen_starRegion.interior_eq]
  ext ⟨x, y⟩
  simp only [Set.mem_sdiff, starRegion, Set.mem_ofPred_eq, not_lt,
    EmbeddedPiecewiseC1Graph.faceBoundaryImage]
  constructor
  · rintro ⟨hle, hge⟩
    have heq : ‖vecToComplex (x, y)‖ = p.r (Complex.arg (vecToComplex (x, y))) := le_antisymm hle hge
    refine ⟨(p.edge0, true), rfl, ?_⟩
    set θ := Complex.arg (vecToComplex (x, y))
    let s := if 0 ≤ θ then θ / (2 * Real.pi) else (θ + 2 * Real.pi) / (2 * Real.pi)
    have hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [s]; split_ifs with h0
      · exact ⟨div_nonneg h0 (by positivity), (div_le_one (by positivity)).mpr (by linarith [hθ.2])⟩
      · exact ⟨div_nonneg (by linarith [hθ.1]) (by positivity),
          (div_le_one (by positivity)).mpr (by linarith [hθ.2])⟩
    refine ⟨s, hs_mem, ?_⟩
    have htrig : p.r (2 * Real.pi * s) = p.r θ ∧
        Real.cos (2 * Real.pi * s) = Real.cos θ ∧ Real.sin (2 * Real.pi * s) = Real.sin θ := by
      dsimp only [s]; split_ifs
      · have hmul : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp [Real.pi_pos.ne']
        rw [hmul]; exact ⟨rfl, rfl, rfl⟩
      · have hmul : 2 * Real.pi * ((θ + 2 * Real.pi) / (2 * Real.pi)) = θ + 2 * Real.pi := by
          field_simp [Real.pi_pos.ne']
        rw [hmul, p.periodic θ, Real.cos_add_two_pi, Real.sin_add_two_pi]; exact ⟨rfl, rfl, rfl⟩
    have hpolar := Complex.norm_mul_cos_add_sin_mul_I (vecToComplex (x, y))
    rw [heq, ← vecToComplex_polar (p.r θ) θ] at hpolar
    have hre : p.r θ * Real.cos θ = x := congrArg Complex.re hpolar
    have him : p.r θ * Real.sin θ = y := congrArg Complex.im hpolar
    simp only [EmbeddedPiecewiseC1Graph.dartArc, ↓reduceIte, ImmersedPiecewiseC1Loop.toPlaneGraph,
      ImmersedPiecewiseC1Loop.pieceArc, ImmersedPiecewiseC1Loop.pieceParam,
      ImmersedPiecewiseC1Loop.knotStart, ImmersedPiecewiseC1Loop.knotEnd, edge0, toImmersedLoop,
      List.getElem_cons_zero, List.getElem_cons_succ, sub_zero, zero_add, mul_one]
    exact Prod.ext (by rw [htrig.1, htrig.2.1, hre]) (by rw [htrig.1, htrig.2.2, him])
  · rintro ⟨d, hd, s, _, hpos⟩
    have hd_eq : d = (p.edge0, true) := by
      rcases (permOrbitMk_eq_iff _).mp hd with ⟨n, hn⟩
      simpa [p.toPlaneGraph_φ] using hn
    subst hd_eq
    simp only [EmbeddedPiecewiseC1Graph.dartArc, ↓reduceIte, ImmersedPiecewiseC1Loop.toPlaneGraph,
      ImmersedPiecewiseC1Loop.pieceArc, ImmersedPiecewiseC1Loop.pieceParam,
      ImmersedPiecewiseC1Loop.knotStart, ImmersedPiecewiseC1Loop.knotEnd, edge0, toImmersedLoop,
      List.getElem_cons_zero, List.getElem_cons_succ, sub_zero, zero_add, mul_one] at hpos
    rw [← hpos]
    have hr_pos : 0 < p.r (2 * Real.pi * s) := p.pos _
    rw [norm_vecToComplex_polar hr_pos.le, p.r_arg_polar _ hr_pos]
    exact ⟨le_rfl, le_rfl⟩

lemma volume_starRegion : volume p.starRegion = ENNReal.ofReal p.area := by
  have hmeas : MeasurableSet p.starRegion := p.isOpen_starRegion.measurableSet
  rw [← lintegral_indicator_one hmeas, ← lintegral_comp_polarCoord_symm]
  let A : Set (ℝ × ℝ) := { q : ℝ × ℝ | 0 < q.1 ∧ -Real.pi < q.2 ∧ q.2 < Real.pi ∧ q.1 < p.r q.2 }
  have hA_eq : A = (polarCoord.symm ⁻¹' p.starRegion) ∩ polarCoord.target := by
    ext ⟨ρ, φ⟩
    constructor
    · rintro ⟨hρ, hlo, hhi, hlt⟩
      refine ⟨?_, ⟨hρ, hlo, hhi⟩⟩
      change ‖vecToComplex (ρ * Real.cos φ, ρ * Real.sin φ)‖ <
        p.r (Complex.arg (vecToComplex (ρ * Real.cos φ, ρ * Real.sin φ)))
      rw [p.r_arg_polar ρ hρ φ, norm_vecToComplex_polar hρ.le]
      exact hlt
    · rintro ⟨hm, htgt⟩
      have hρ : 0 < ρ := htgt.1
      change ‖vecToComplex (ρ * Real.cos φ, ρ * Real.sin φ)‖ <
        p.r (Complex.arg (vecToComplex (ρ * Real.cos φ, ρ * Real.sin φ))) at hm
      rw [p.r_arg_polar ρ hρ φ, norm_vecToComplex_polar hρ.le] at hm
      exact ⟨hρ, htgt.2.1, htgt.2.2, hm⟩
  have hA_meas : MeasurableSet A :=
    hA_eq ▸ (continuous_polarCoord_symm.measurable hmeas).inter polarCoord.open_target.measurableSet
  have hind : ∀ q ∈ polarCoord.target,
      ENNReal.ofReal q.1 • p.starRegion.indicator 1 (polarCoord.symm q) =
        A.indicator (fun q => ENNReal.ofReal q.1) q := fun q htgt => by
    have hiff : polarCoord.symm q ∈ p.starRegion ↔ q ∈ A := by
      rw [hA_eq]; exact ⟨fun h => ⟨h, htgt⟩, fun h => h.1⟩
    by_cases hA : q ∈ A
    · rw [Set.indicator_of_mem (hiff.mpr hA), Set.indicator_of_mem hA]; simp
    · rw [Set.indicator_of_notMem (mt hiff.mp hA), Set.indicator_of_notMem hA]; simp
  have hsub : A ⊆ polarCoord.target := hA_eq ▸ Set.inter_subset_right
  have hcongr : ∫⁻ q in polarCoord.target,
      ENNReal.ofReal q.1 • p.starRegion.indicator 1 (polarCoord.symm q) =
      ∫⁻ q : ℝ × ℝ, A.indicator (fun q => ENNReal.ofReal q.1) q := by
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hind,
      setLIntegral_indicator hA_meas, Set.inter_eq_left.mpr hsub, ← lintegral_indicator hA_meas]
  rw [hcongr, Measure.volume_eq_prod,
    lintegral_prod_symm (f := A.indicator (fun q => ENNReal.ofReal q.1))
      ((ENNReal.continuous_ofReal.comp continuous_fst).measurable.indicator hA_meas).aemeasurable]
  have hinner : ∀ φ : ℝ,
      ∫⁻ ρ : ℝ, A.indicator (fun q => ENNReal.ofReal q.1) (ρ, φ) =
        Set.indicator (Set.Ioo (-Real.pi) Real.pi)
          (fun φ => ENNReal.ofReal ((1 / 2 : ℝ) * (p.r φ) ^ 2)) φ := by
    intro φ
    by_cases hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem hφ]
      have hslice : (fun ρ : ℝ => A.indicator (fun q => ENNReal.ofReal q.1) (ρ, φ)) =
          Set.indicator (Set.Ioo (0 : ℝ) (p.r φ)) (fun ρ => ENNReal.ofReal ρ) := by
        funext ρ
        by_cases hρ : ρ ∈ Set.Ioo (0 : ℝ) (p.r φ)
        · rw [Set.indicator_of_mem hρ, Set.indicator_of_mem (show (ρ, φ) ∈ A from ⟨hρ.1, hφ.1, hφ.2, hρ.2⟩)]
        · rw [Set.indicator_of_notMem hρ, Set.indicator_of_notMem (fun h => hρ ⟨h.1, h.2.2.2⟩)]
      rw [hslice, lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hint : IntegrableOn (fun ρ : ℝ => ρ) (Set.Ioc 0 (p.r φ)) volume :=
        continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hnn : ∀ᵐ ρ ∂(volume.restrict (Set.Ioc 0 (p.r φ))), 0 ≤ ρ := by
        rw [ae_restrict_iff' measurableSet_Ioc]; exact Eventually.of_forall fun ρ hρ => hρ.1.le
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
        ← intervalIntegral.integral_of_le (p.pos φ).le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun ρ : ℝ => (1 / 2 : ℝ) * ρ ^ 2) (f' := fun ρ => ρ) (a := 0) (b := p.r φ)
        (fun ρ _ => (((hasDerivAt_id ρ).pow 2).const_mul (1 / 2)).congr_deriv (by simp only [id]; ring))
        (continuous_id.intervalIntegrable _ _)
      rw [hftc]; congr 1; ring
    · rw [Set.indicator_of_notMem hφ]
      have hzero : (fun ρ : ℝ => A.indicator (fun q => ENNReal.ofReal q.1) (ρ, φ)) = fun _ => (0 : ENNReal) :=
        funext fun ρ => Set.indicator_of_notMem (f := fun q : ℝ × ℝ => ENNReal.ofReal q.1)
          (fun h => hφ ⟨h.2.1, h.2.2.1⟩)
      rw [hzero, lintegral_zero]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint2 : IntegrableOn (fun φ => (1 / 2 : ℝ) * (p.r φ) ^ 2) (Set.Ioc (-Real.pi) Real.pi) volume :=
    ((continuous_const.mul (p.cont_r.pow 2)).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hnn2 : ∀ᵐ φ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)), 0 ≤ (1 / 2 : ℝ) * (p.r φ) ^ 2 :=
    Eventually.of_forall fun φ => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint2 hnn2,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), intervalIntegral.integral_const_mul]
  congr 1
  unfold area
  congr 1
  have hper_sq : Function.Periodic (fun φ => (p.r φ) ^ 2) (2 * Real.pi) := fun φ => by
    dsimp only; rw [p.periodic φ]
  have hshift := hper_sq.intervalIntegral_add_eq (-Real.pi) 0
  rw [show (-Real.pi) + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  exact hshift

/-- **Automatic 2D Lebesgue `FaceEnclosure` for Every Star-Shaped `C¹` Loop:**
certifies that `p.starRegion` is open, has exact frontier `faceBoundaryImage innerFace`, and has
exact 2D Lebesgue measure equal to `faceSignedArea innerFace = (1 / 2) ∫₀^{2π} r(θ)² dθ`. -/
def toFaceEnclosure :
    p.toImmersedLoop.toPlaneGraph.FaceEnclosure p.innerFace where
  region := p.starRegion
  isOpen := p.isOpen_starRegion
  frontier_eq := p.frontier_starRegion
  area_eq := by rw [p.volume_starRegion, p.faceSignedArea_innerFace]

/-- **Family 1 Headline Theorem — Arbitrary Star-Shaped Smooth Simple Closed `C¹` Loops:**
for EVERY positive `2π`-periodic `C¹` radial function `r`, proves:
- `1 - 1 + 2 = 2` (`V = 1, E = 1, F = 2`);
- `0 ∈ Ω_r` and `volume Ω_r = ENNReal.ofReal (faceSignedArea innerFace)`;
- `⟨W_{γ_r}⟩_N → exp(-p.area / 2)` as `N → ∞` for both `U(N)` and `SU(N)`;
- explicit `k = 2` (`e^{-A}(1 - A)`) and `k = 3` (`e^{-3A/2}(1 - 3A + (3/2) A²)`) Biane/Laguerre
  large-`N` winding limits. -/
theorem masterField_limit :
    let γ := p.toImmersedLoop
    let P := p.toPlanarMap
    (p.toFaceEnclosure.region = p.starRegion ∧
      ((0 : ℝ), (0 : ℝ)) ∈ p.toFaceEnclosure.region ∧
      volume p.toFaceEnclosure.region = ENNReal.ofReal p.area) ∧
    (P.masterField γ.canonicalWalk = Real.exp (-p.area / 2) ∧
      Tendsto (fun N : ℕ => P.uNLoopExpect N [γ.canonicalWalk]) atTop
        (nhds (Real.exp (-p.area / 2) : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
        atTop (nhds (Real.exp (-p.area / 2) : ℂ))) ∧
    (P.masterField (p.kWindingWalk 2) = Real.exp (-p.area) * (1 - p.area) ∧
      P.masterField (p.kWindingWalk 3) =
        Real.exp (-(3 / 2 : ℝ) * p.area) * (1 - 3 * p.area + (3 / 2 : ℝ) * p.area ^ 2) ∧
      Tendsto (fun N : ℕ => P.uNLoopExpect N [p.kWindingWalk 3]) atTop
        (nhds ((Real.exp (-(3 / 2 : ℝ) * p.area) * (1 - 3 * p.area + (3 / 2 : ℝ) * p.area ^ 2) : ℝ) : ℂ)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [p.kWindingWalk 3] else 0)
        atTop
        (nhds ((Real.exp (-(3 / 2 : ℝ) * p.area) * (1 - 3 * p.area + (3 / 2 : ℝ) * p.area ^ 2) : ℝ) : ℂ))) := by
  intro γ P
  have hcw : γ.canonicalWalk = p.kWindingWalk 1 := by
    unfold ImmersedPiecewiseC1Loop.canonicalWalk kWindingWalk
    have hfr : List.finRange γ.numPieces = [p.edge0] := by
      apply List.ext_getElem
      · rw [List.length_finRange, List.length_singleton]; rfl
      · intro k hk1 hk2
        have hk0 : k = 0 := by simp at hk2; omega
        subst hk0; rfl
    rw [hfr]; rfl
  obtain ⟨h1, hu1, hsu1⟩ := p.kWinding_masterField_limit 1
  obtain ⟨h2, _, _⟩ := p.kWinding_masterField_limit 2
  obtain ⟨h3, hu3, hsu3⟩ := p.kWinding_masterField_limit 3
  rw [bianeMoment_one] at h1 hu1 hsu1
  rw [bianeMoment_two] at h2
  rw [bianeMoment_three] at h3 hu3 hsu3
  rw [← hcw] at h1 hu1 hsu1
  exact ⟨⟨rfl, p.zero_mem_starRegion, p.volume_starRegion⟩, ⟨h1, hu1, hsu1⟩, ⟨h2, h3, hu3, hsu3⟩⟩

end StarShapedRadialProfile

end

end SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity
