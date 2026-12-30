/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.MassChange

/-!
# Exact Zero-Mode Shift Partition Function Lower Bound and Dyadic Rescaling

Proves the exact continuum double-well partition function lower bound via a deterministic
zero-mode Cameron–Martin shift `ω(0, 0) ↦ ω(0, 0) + σ` and Jensen's inequality, and
packages the volume-uniform dyadic mass-change rescaling of `doubleWellMeasure`:

1. **Binomial shift identities (`wickPoly_two_add`, `wickPoly_four_add`,
   `dwActionCutoff_shiftZero`):** shifting the zero mode `ω(0, 0)` by `σ` shifts `gffCutoff N`
   pointwise by `σ` and produces exact Wick-polynomial expansions of mean `σ²` and `σ⁴`.
2. **Exact Partition Function Lower Bound (`dwPartition_ge_shift_jensen`):**
   `exp (-(m² σ² / 2 + lam σ⁴ - b σ² + c)) ≤ dwPartition m hm lam b c` for every
   `m > 0`, `lam > 0`, and `b, c, σ : ℝ`.
3. **Dyadic Mass-Change Rescaling (`doubleWellMeasure_rescaled`,
   `doubleWellPartition_rescaled_ge`):** for fixed `m > 0, lam > 0` and large `σ ≥ σ₀(m, lam)`,
   rescales `doubleWellMeasure L m lam σ` onto a torus of size `N = M * L` (`M = 2^r`) with
   fixed unit-cell mass `m₀ = 1/32`, `a ∈ (1/2, 2]`, `b̃ ∈ [a, a + 1/1024]`, and
   `exp (-(N² * (m² / (2 * lam)))) ≤ Z̃`, all strictly independent of the torus size `L`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Zero-Mode Shift and Binomial Wick Identities -/

/-- Shifts the zero mode `ω (0, 0)` by `σ`, leaving all nonzero Fourier modes unchanged. -/
def gffShiftZero (σ : ℝ) (ω : GFFSample) : GFFSample :=
  Function.update ω (0, 0) (ω (0, 0) + σ)

theorem gffCutoff_shiftZero (N : ℕ) (σ : ℝ) (ω : GFFSample) (x : ℝ × ℝ) :
    gffCutoff N (gffShiftZero σ ω) x = gffCutoff N ω x + σ := by
  have h0mem : ((0 : ℤ), (0 : ℤ)) ∈ box2D N := by simp [box2D]
  have hfb0 : fourierBasis2D (0, 0) x = 1 := by unfold fourierBasis2D isPosMode2D; simp
  unfold gffCutoff gffShiftZero
  rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem]
  simp only [Function.update_self, hfb0, mul_one]
  have hrest : ∑ k ∈ (box2D N).erase (0, 0), Function.update ω (0, 0) (ω (0, 0) + σ) k * fourierBasis2D k x =
      ∑ k ∈ (box2D N).erase (0, 0), ω k * fourierBasis2D k x :=
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest]; ring

theorem wickPoly_two_add (v t σ : ℝ) :
    wickPoly 2 v (t + σ) = wickPoly 2 v t + 2 * σ * wickPoly 1 v t + σ ^ 2 := by
  rw [wickPoly_two, wickPoly_two, wickPoly_one]; ring

theorem wickPoly_four_add (v t σ : ℝ) :
    wickPoly 4 v (t + σ) =
      wickPoly 4 v t + 4 * σ * wickPoly 3 v t + 6 * σ ^ 2 * wickPoly 2 v t +
        4 * σ ^ 3 * wickPoly 1 v t + σ ^ 4 := by
  rw [wickPoly_four, wickPoly_four, wickPoly_three, wickPoly_two, wickPoly_one]; ring

theorem dwActionCutoff_shiftZero (m : ℝ) (N : ℕ) (lam b c σ : ℝ) (ω : GFFSample) :
    dwActionCutoff m N lam b c (gffShiftZero σ ω) =
      (lam * wickAction m N 4 ω + 4 * lam * σ * wickAction m N 3 ω +
        (6 * lam * σ ^ 2 - b) * wickAction m N 2 ω + (4 * lam * σ ^ 3 - 2 * b * σ) * wickAction m N 1 ω) +
      (lam * σ ^ 4 - b * σ ^ 2 + c) := by
  have hcont : ∀ d : ℕ, Continuous fun x : ℝ × ℝ => wickPoly d (gffVar m N) (gffCutoff N ω x) := fun d =>
    (continuous_wickPoly d _).comp (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k))
  have hint : ∀ d : ℕ, IntegrableOn (fun x => wickPoly d (gffVar m N) (gffCutoff N ω x)) unitSquare volume := fun d =>
    (hcont d).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h4 : wickAction m N 4 (gffShiftZero σ ω) =
      wickAction m N 4 ω + 4 * σ * wickAction m N 3 ω + 6 * σ ^ 2 * wickAction m N 2 ω +
        4 * σ ^ 3 * wickAction m N 1 ω + σ ^ 4 := by
    unfold wickAction wickSmeared
    simp only [mul_one, gffCutoff_shiftZero, wickPoly_four_add]
    have i1 : IntegrableOn (fun x => wickPoly 4 (gffVar m N) (gffCutoff N ω x) +
        4 * σ * wickPoly 3 (gffVar m N) (gffCutoff N ω x)) unitSquare volume :=
      (hint 4).add ((hint 3).const_mul (4 * σ))
    have i2 : IntegrableOn (fun x => wickPoly 4 (gffVar m N) (gffCutoff N ω x) +
        4 * σ * wickPoly 3 (gffVar m N) (gffCutoff N ω x) +
        6 * σ ^ 2 * wickPoly 2 (gffVar m N) (gffCutoff N ω x)) unitSquare volume :=
      i1.add ((hint 2).const_mul (6 * σ ^ 2))
    have i3 : IntegrableOn (fun x => wickPoly 4 (gffVar m N) (gffCutoff N ω x) +
        4 * σ * wickPoly 3 (gffVar m N) (gffCutoff N ω x) +
        6 * σ ^ 2 * wickPoly 2 (gffVar m N) (gffCutoff N ω x) +
        4 * σ ^ 3 * wickPoly 1 (gffVar m N) (gffCutoff N ω x)) unitSquare volume :=
      i2.add ((hint 1).const_mul (4 * σ ^ 3))
    have ha4 := integral_add i3 (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top) :
      IntegrableOn (fun _ : ℝ × ℝ => σ ^ 4) unitSquare volume)
    have ha3 := integral_add i2 ((hint 1).const_mul (4 * σ ^ 3))
    have ha2 := integral_add i1 ((hint 2).const_mul (6 * σ ^ 2))
    have ha1 := integral_add (hint 4) ((hint 3).const_mul (4 * σ))
    rw [ha4, ha3, ha2, ha1, integral_const_mul, integral_const_mul, integral_const_mul,
      setIntegral_const, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have h2 : wickAction m N 2 (gffShiftZero σ ω) =
      wickAction m N 2 ω + 2 * σ * wickAction m N 1 ω + σ ^ 2 := by
    unfold wickAction wickSmeared
    simp only [mul_one, gffCutoff_shiftZero, wickPoly_two_add]
    have i1 : IntegrableOn (fun x => wickPoly 2 (gffVar m N) (gffCutoff N ω x) +
        2 * σ * wickPoly 1 (gffVar m N) (gffCutoff N ω x)) unitSquare volume :=
      (hint 2).add ((hint 1).const_mul (2 * σ))
    have ha2 := integral_add i1 (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top) :
      IntegrableOn (fun _ : ℝ × ℝ => σ ^ 2) unitSquare volume)
    have ha1 := integral_add (hint 2) ((hint 1).const_mul (2 * σ))
    rw [ha2, ha1, integral_const_mul, setIntegral_const, Measure.real_def, volume_unitSquare,
      ENNReal.toReal_one, smul_eq_mul, one_mul]
  unfold dwActionCutoff; rw [h4, h2]; ring

private lemma integral_wickAction_eq_zero (m : ℝ) (hm : 0 < m) (N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∫ ω, wickAction m N d ω ∂gffMeasure m hm = 0 := by
  have hmul := integral_wickSmeared_mul m hm (le_refl N) d 0 (f := fun _ => 1) (g := fun _ => 1)
    measurable_const measurable_const zero_le_one zero_le_one (fun _ _ => by simp) (fun _ _ => by simp)
  have h0 : ∀ ω, wickSmeared m N 0 (fun _ => 1) ω = 1 := fun ω => by unfold wickSmeared; simp [wickPoly_zero]
  have hne : d ≠ 0 := by omega
  simpa [h0, wickAction, hne] using hmul

/-! ### 2. Exact Zero-Mode Shift Partition Function Lower Bound -/

/-- **Exact Partition Function Lower Bound by Zero-Mode Cameron–Martin Shift & Jensen:**
for every `m > 0`, `lam > 0`, and `b, c, σ : ℝ`,
`exp (-(m² σ² / 2 + lam σ⁴ - b σ² + c)) ≤ dwPartition m hm lam b c`. -/
theorem dwPartition_ge_shift_jensen (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (b c σ : ℝ) :
    Real.exp (-(m ^ 2 * σ ^ 2 / 2 + lam * σ ^ 4 - b * σ ^ 2 + c)) ≤ dwPartition m hm lam b c := by
  refine ge_of_tendsto (tendsto_dwPartitionCutoff m hm hlam b c) (Eventually.of_forall fun N => ?_)
  let B := box2D N
  have h0mem : ((0 : ℤ), (0 : ℤ)) ∈ B := by simp [B, box2D]
  let B' := B.erase (0, 0)
  let mkSample : ℝ × (B' → ℝ) → GFFSample := fun p k =>
    if k = (0, 0) then p.1 else if hk : k ∈ B' then p.2 ⟨k, hk⟩ else 0
  have hmk_m : Measurable mkSample := measurable_pi_lambda _ fun k => by
    dsimp only [mkSample]; split_ifs with h0 hk
    · exact measurable_fst
    · exact (measurable_pi_apply (⟨k, hk⟩ : B')).comp measurable_snd
    · exact measurable_const
  let μ0 : Measure ℝ := gaussianReal 0 (gffModeVar m hm (0, 0))
  let μ' : Measure (B' → ℝ) := Measure.pi fun k : B' => gaussianReal 0 (gffModeVar m hm k.1)
  have hlaw : (gffMeasure m hm).map (fun ω => (ω (0, 0), Finset.restrict B' ω)) = μ0.prod μ' := by
    have hmapB : (gffMeasure m hm).map (Finset.restrict B) = Measure.pi fun k : B => gaussianReal 0 (gffModeVar m hm k.1) := by
      simpa [gffMeasure] using Measure.infinitePi_map_restrict (I := B) (μ := fun k => gaussianReal 0 (gffModeVar m hm k))
    let splitB : (B → ℝ) ≃ᵐ ℝ × (B' → ℝ) :=
      { toFun := fun z => (z ⟨(0, 0), h0mem⟩, fun k => z ⟨k.1, Finset.mem_of_mem_erase k.2⟩)
        invFun := fun p k => if hk : k.1 = (0, 0) then p.1 else p.2 ⟨k.1, Finset.mem_erase.mpr ⟨hk, k.2⟩⟩
        left_inv := fun z => funext fun k => by
          dsimp only; split_ifs with hk
          · congr 1; exact Subtype.ext hk.symm
          · rfl
        right_inv := fun ⟨x, y⟩ => Prod.ext (by simp) (funext fun k => by simp [Finset.ne_of_mem_erase k.2])
        measurable_toFun := (measurable_pi_apply _).prodMk (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
        measurable_invFun := measurable_pi_lambda _ fun k => by
          change Measurable (fun p : ℝ × (B' → ℝ) => if hk : k.1 = (0, 0) then p.1 else p.2 ⟨k.1, Finset.mem_erase.mpr ⟨hk, k.2⟩⟩)
          split_ifs with hk; exact measurable_fst; exact (measurable_pi_apply _).comp measurable_snd }
    have hcomp : (fun ω : GFFSample => (ω (0, 0), Finset.restrict B' ω)) = splitB ∘ Finset.restrict B := rfl
    rw [hcomp, ← Measure.map_map splitB.measurable (Finset.measurable_restrict B), hmapB]
    have hinv : (μ0.prod μ').map splitB.symm = Measure.pi fun k : B => gaussianReal 0 (gffModeVar m hm k.1) := by
      refine (Measure.pi_eq fun s hs => ?_).symm
      rw [Measure.map_apply splitB.symm.measurable (MeasurableSet.univ_pi hs)]
      have hpre : splitB.symm ⁻¹' Set.univ.pi s =
          s ⟨(0, 0), h0mem⟩ ×ˢ Set.univ.pi (fun k : B' => s ⟨k.1, Finset.mem_of_mem_erase k.2⟩) := by
        ext ⟨x, y⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, splitB]
        constructor
        · intro h; refine ⟨by simpa using h ⟨(0, 0), h0mem⟩, fun k => ?_⟩
          have := h ⟨k.1, Finset.mem_of_mem_erase k.2⟩
          simpa [Finset.ne_of_mem_erase k.2] using this
        · rintro ⟨hx, hy⟩ k
          change (if hk : k.1 = (0, 0) then x else y ⟨k.1, Finset.mem_erase.mpr ⟨hk, k.2⟩⟩) ∈ s k
          split_ifs with hk
          · have hk' : k = ⟨(0, 0), h0mem⟩ := Subtype.ext hk
            rw [hk']; exact hx
          · exact hy ⟨k.1, Finset.mem_erase.mpr ⟨hk, k.2⟩⟩
      rw [hpre, Measure.prod_prod, Measure.pi_pi]
      have hprod : ∏ k : B, gaussianReal 0 (gffModeVar m hm k.1) (s k) =
          gaussianReal 0 (gffModeVar m hm (0, 0)) (s ⟨(0, 0), h0mem⟩) *
            ∏ k : B', gaussianReal 0 (gffModeVar m hm k.1) (s ⟨k.1, Finset.mem_of_mem_erase k.2⟩) := by
        rw [← Finset.mul_prod_erase (s := (Finset.univ : Finset B)) _ (Finset.mem_univ ⟨(0, 0), h0mem⟩)]
        congr 1
        exact (Finset.prod_bij (fun (k : B') _ => (⟨k.1, Finset.mem_of_mem_erase k.2⟩ : B))
          (fun k _ => Finset.mem_erase.mpr ⟨fun h => Finset.ne_of_mem_erase k.2 (congrArg Subtype.val h), Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun k hk => ⟨⟨k.1, Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hk) (Subtype.ext h), k.2⟩⟩,
            Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun _ _ => rfl)).symm
      exact hprod.symm
    rw [← hinv, Measure.map_map splitB.measurable splitB.symm.measurable]; simp
  -- Step 2: Shift `t ↦ t + σ` in `μ0` via `lintegral`, then apply Jensen (`lintegral_exp_neg_ge_of_integrable`)
  have hmk_eq : ∀ ω : GFFSample,
      dwActionCutoff m N lam b c (mkSample (ω (0, 0), Finset.restrict B' ω)) = dwActionCutoff m N lam b c ω := fun ω => by
    have hcut : ∀ x, gffCutoff N (mkSample (ω (0, 0), Finset.restrict B' ω)) x = gffCutoff N ω x := fun x =>
      Finset.sum_congr rfl fun k hk => by
        dsimp only [mkSample]; split_ifs with h0 hk'
        · rw [h0]
        · rfl
        · exact absurd (Finset.mem_erase.mpr ⟨h0, hk⟩) hk'
    unfold dwActionCutoff wickAction wickSmeared; simp_rw [hcut]
  have hmk_shift : ∀ (t : ℝ) (y : B' → ℝ),
      mkSample (t + σ, y) = gffShiftZero σ (mkSample (t, y)) := fun t y => funext fun k => by
    dsimp only [mkSample, gffShiftZero]; by_cases h0 : k = (0, 0)
    · subst h0; simp
    · simp [h0]
  have hshift_eq : ∀ ω : GFFSample,
      dwActionCutoff m N lam b c (gffShiftZero σ (mkSample (ω (0, 0), Finset.restrict B' ω))) =
        dwActionCutoff m N lam b c (gffShiftZero σ ω) := fun ω => by
    have hcut : ∀ x, gffCutoff N (gffShiftZero σ (mkSample (ω (0, 0), Finset.restrict B' ω))) x =
        gffCutoff N (gffShiftZero σ ω) x := fun x => by
      rw [gffCutoff_shiftZero, gffCutoff_shiftZero]
      congr 1; exact Finset.sum_congr rfl fun k hk => by
        dsimp only [mkSample]; split_ifs with h0 hk'
        · rw [h0]
        · rfl
        · exact absurd (Finset.mem_erase.mpr ⟨h0, hk⟩) hk'
    unfold dwActionCutoff wickAction wickSmeared; simp_rw [hcut]
  have hpdf_shift : ∀ t : ℝ,
      gaussianPDF 0 (gffModeVar m hm (0, 0)) (t + σ) =
        gaussianPDF 0 (gffModeVar m hm (0, 0)) t *
          ENNReal.ofReal (Real.exp (-(m ^ 2 * σ ^ 2 / 2 + m ^ 2 * σ * t))) := fun t => by
    unfold gaussianPDF
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    rw [gaussianPDFReal_def]
    dsimp only
    have hv0 : (gffModeVar m hm (0, 0) : ℝ) = (m ^ 2)⁻¹ := by
      show (gffEig m (0, 0))⁻¹ = (m ^ 2)⁻¹; unfold gffEig; simp
    rw [hv0]; simp only [sub_zero]; rw [mul_assoc (Real.sqrt _)⁻¹, ← Real.exp_add]; congr 2
    field_simp [hm.ne']; ring
  let g : ℝ × (B' → ℝ) → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (-dwActionCutoff m N lam b c (mkSample p)))
  have hg_m : Measurable g :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ((measurable_dwActionCutoff m N lam b c).comp hmk_m).neg)
  have hproj_m : Measurable (fun ω : GFFSample => (ω (0, 0), Finset.restrict B' ω)) :=
    (measurable_pi_apply (0, 0)).prodMk (Finset.measurable_restrict B')
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (-dwActionCutoff m N lam b c ω)) ∂gffMeasure m hm =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(m ^ 2 * σ ^ 2 / 2 + m ^ 2 * σ * ω (0, 0) +
        dwActionCutoff m N lam b c (gffShiftZero σ ω)))) ∂gffMeasure m hm := by
    have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (-dwActionCutoff m N lam b c ω)) ∂gffMeasure m hm =
        ∫⁻ p, g p ∂(μ0.prod μ') := by
      rw [← hlaw, lintegral_map hg_m hproj_m]
      exact lintegral_congr fun ω => by dsimp only [g]; rw [hmk_eq ω]
    let g2 : ℝ × (B' → ℝ) → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (Real.exp (-(m ^ 2 * σ ^ 2 / 2 + m ^ 2 * σ * p.1))) * g (p.1 + σ, p.2)
    have hg2_m : Measurable g2 :=
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((measurable_const.add (measurable_const.mul measurable_fst)).neg))).mul
        (hg_m.comp ((measurable_fst.add measurable_const).prodMk measurable_snd))
    have h2 : ∫⁻ p, g p ∂(μ0.prod μ') = ∫⁻ p, g2 p ∂(μ0.prod μ') := by
      rw [lintegral_prod _ hg_m.aemeasurable, lintegral_prod _ hg2_m.aemeasurable]
      have hμ0_wd : μ0 = volume.withDensity (gaussianPDF 0 (gffModeVar m hm (0, 0))) :=
        gaussianReal_of_var_ne_zero 0 (gffModeVar_pos hm (0, 0)).ne'
      rw [hμ0_wd, lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 (gffModeVar m hm (0, 0)))
          (hg_m.lintegral_prod_right'),
        lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 (gffModeVar m hm (0, 0)))
          (hg2_m.lintegral_prod_right')]
      simp_rw [Pi.mul_apply]
      rw [← lintegral_add_right_eq_self (fun t => gaussianPDF 0 (gffModeVar m hm (0, 0)) t * ∫⁻ y, g (t, y) ∂μ') σ]
      refine lintegral_congr fun t => ?_
      dsimp only [g2]
      rw [hpdf_shift t, mul_assoc]; congr 1
      exact (lintegral_const_mul _ (f := fun y => g (t + σ, y)) (hg_m.comp (measurable_const.prodMk measurable_id))).symm
    have h3 : ∫⁻ p, g2 p ∂(μ0.prod μ') =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-(m ^ 2 * σ ^ 2 / 2 + m ^ 2 * σ * ω (0, 0) +
          dwActionCutoff m N lam b c (gffShiftZero σ ω)))) ∂gffMeasure m hm := by
      rw [← hlaw, lintegral_map hg2_m hproj_m]
      refine lintegral_congr fun ω => ?_
      dsimp only [g2, g]; rw [hmk_shift, hshift_eq ω, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    exact h1.trans (h2.trans h3)
  let X : GFFSample → ℝ := fun ω =>
    m ^ 2 * σ ^ 2 / 2 + m ^ 2 * σ * ω (0, 0) + dwActionCutoff m N lam b c (gffShiftZero σ ω)
  have hω0_int : Integrable (fun ω : GFFSample => ω (0, 0)) (gffMeasure m hm) := by
    have hmap0 : (gffMeasure m hm).map (fun ω : GFFSample => ω (0, 0)) = μ0 := by
      simpa [gffMeasure, μ0] using Measure.infinitePi_map_eval (μ := fun k => gaussianReal 0 (gffModeVar m hm k)) (0, 0)
    exact (integrable_map_measure (measurable_id.aestronglyMeasurable) (measurable_pi_apply (0, 0)).aemeasurable).mp
      (hmap0.symm ▸ (memLp_id_gaussianReal (1 : ℝ≥0)).integrable le_rfl)
  have hω0_mean : ∫ ω : GFFSample, ω (0, 0) ∂gffMeasure m hm = 0 := by
    have hmap0 : (gffMeasure m hm).map (fun ω : GFFSample => ω (0, 0)) = μ0 := by
      simpa [gffMeasure, μ0] using Measure.infinitePi_map_eval (μ := fun k => gaussianReal 0 (gffModeVar m hm k)) (0, 0)
    have h1 := integral_map (μ := gffMeasure m hm) (measurable_pi_apply (0, 0)).aemeasurable measurable_id.aestronglyMeasurable
    rw [hmap0] at h1; simpa [μ0, integral_id_gaussianReal] using h1.symm
  have hw_int : ∀ d : ℕ, Integrable (wickAction m N d) (gffMeasure m hm) := fun d =>
    (memLp_wickSmeared m hm N d measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp)).integrable one_le_two
  have hX_eq : ∀ ω, X ω =
      (m ^ 2 * σ * ω (0, 0) + lam * wickAction m N 4 ω + 4 * lam * σ * wickAction m N 3 ω +
        (6 * lam * σ ^ 2 - b) * wickAction m N 2 ω + (4 * lam * σ ^ 3 - 2 * b * σ) * wickAction m N 1 ω) +
      (m ^ 2 * σ ^ 2 / 2 + lam * σ ^ 4 - b * σ ^ 2 + c) := fun ω => by
    dsimp only [X]; rw [dwActionCutoff_shiftZero]; ring
  have hX_int : Integrable X (gffMeasure m hm) := by
    have h0 := (hω0_int.const_mul (m ^ 2 * σ)).add ((hw_int 4).const_mul lam)
    have h1 := h0.add ((hw_int 3).const_mul (4 * lam * σ))
    have h2 := h1.add ((hw_int 2).const_mul (6 * lam * σ ^ 2 - b))
    have h3 := h2.add ((hw_int 1).const_mul (4 * lam * σ ^ 3 - 2 * b * σ))
    exact (h3.add (integrable_const _)).congr (Eventually.of_forall fun ω => (hX_eq ω).symm)
  have hX_mean : ∫ ω, X ω ∂gffMeasure m hm = m ^ 2 * σ ^ 2 / 2 + lam * σ ^ 4 - b * σ ^ 2 + c := by
    simp_rw [hX_eq]
    have h0 : Integrable (fun ω => m ^ 2 * σ * ω (0, 0) + lam * wickAction m N 4 ω) (gffMeasure m hm) :=
      (hω0_int.const_mul _).add ((hw_int 4).const_mul _)
    have h1 : Integrable (fun ω => m ^ 2 * σ * ω (0, 0) + lam * wickAction m N 4 ω +
        4 * lam * σ * wickAction m N 3 ω) (gffMeasure m hm) := h0.add ((hw_int 3).const_mul _)
    have h2 : Integrable (fun ω => m ^ 2 * σ * ω (0, 0) + lam * wickAction m N 4 ω +
        4 * lam * σ * wickAction m N 3 ω + (6 * lam * σ ^ 2 - b) * wickAction m N 2 ω) (gffMeasure m hm) :=
      h1.add ((hw_int 2).const_mul _)
    have h3 : Integrable (fun ω => m ^ 2 * σ * ω (0, 0) + lam * wickAction m N 4 ω +
        4 * lam * σ * wickAction m N 3 ω + (6 * lam * σ ^ 2 - b) * wickAction m N 2 ω +
        (4 * lam * σ ^ 3 - 2 * b * σ) * wickAction m N 1 ω) (gffMeasure m hm) :=
      h2.add ((hw_int 1).const_mul _)
    rw [integral_add h3 (integrable_const _), integral_add h2 ((hw_int 1).const_mul _),
      integral_add h1 ((hw_int 2).const_mul _), integral_add h0 ((hw_int 3).const_mul _),
      integral_add (hω0_int.const_mul _) ((hw_int 4).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hω0_mean, integral_wickAction_eq_zero m hm N (by omega : 1 ≤ 4),
      integral_wickAction_eq_zero m hm N (by omega : 1 ≤ 3),
      integral_wickAction_eq_zero m hm N (by omega : 1 ≤ 2),
      integral_wickAction_eq_zero m hm N (by omega : 1 ≤ 1), integral_const]
    simp
  have hjensen := lintegral_exp_neg_ge_of_integrable hX_int
  rw [hX_mean, ← hlint_eq] at hjensen
  have hint_exp : Integrable (fun ω => Real.exp (-dwActionCutoff m N lam b c ω)) (gffMeasure m hm) := by
    simpa using (integrable_exp_neg_dwActionCutoff_uniform m hm N hlam b c zero_le_one).1
  rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at hjensen
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le)).mp hjensen

/-! ### 3. Volume-Uniform Dyadic Mass-Change Rescaling of `doubleWellMeasure` -/

/-- Rescaled unit-cell mass `m₀ = 1/32` used in the dyadic Peierls contour analysis. -/
def dwRescaleMass : ℝ := 1 / 32

theorem dwRescaleMass_pos : (0 : ℝ) < dwRescaleMass := by norm_num [dwRescaleMass]

/-- Existence of a dyadic scale `M = 2^r` with `√lam * σ ≤ M < 2 * √lam * σ` whenever `1 ≤ √lam * σ`. -/
theorem exists_dyadic_scale {x : ℝ} (hx : 1 ≤ x) :
    ∃ r : ℕ, x ≤ ((2 ^ r : ℕ) : ℝ) ∧ ((2 ^ r : ℕ) : ℝ) < 2 * x := by
  have h1 : ∃ r : ℕ, x ≤ ((2 ^ r : ℕ) : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_ge x
    refine ⟨n, hn.trans ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  classical
  let r := Nat.find h1
  have hr : x ≤ ((2 ^ r : ℕ) : ℝ) := Nat.find_spec h1
  refine ⟨r, hr, ?_⟩
  rcases hr_eq : r with _ | r'
  · simp only [pow_zero, Nat.cast_one]; linarith
  · have hlt : ¬ x ≤ ((2 ^ r' : ℕ) : ℝ) := Nat.find_min h1 (show r' < Nat.find h1 by omega)
    push Not at hlt
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; linarith

private lemma dwMeasure_param_congr {m : ℝ} (hm : 0 < m)
    {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) {b₁ b₂ c₁ c₂ : ℝ}
    (hl : l₁ = l₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    dwMeasure m hm l₁ hl₁ b₁ c₁ = dwMeasure m hm l₂ hl₂ b₂ c₂ := by
  subst hl hb hc; rfl

private lemma doubleWellMeasure_rescale_eq {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hmass_le : torusMass L m ≤ torusMass (M * L) dwRescaleMass)
    (hNm0 : 0 < torusMass (M * L) dwRescaleMass)
    (hlamN : 0 < ((M * L : ℕ) : ℝ) ^ 2 * (lam / (M : ℝ) ^ 2)) :
    let N := M * L
    let lamTilde : ℝ := lam / (M : ℝ) ^ 2
    let δ := gffVarDiff (torusMass L m) (torusMass N dwRescaleMass)
    let bTilde : ℝ := 2 * lam * σ ^ 2 / (M : ℝ) ^ 2 + 1 / 2048 + (6 * lamTilde * δ - (m / (M : ℝ)) ^ 2 / 2)
    let cTilde : ℝ := (2 * lam * σ ^ 2 / (M : ℝ) ^ 2) * σ ^ 2 / 2
    doubleWellMeasure L hL m hm lam hlam σ =
      dwMeasure (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * lamTilde) hlamN
        ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) := by
  intro N lamTilde δ bTilde cTilde
  have hLm : 0 < torusMass L m := torusMass_pos hL hm
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNcast : (N : ℝ) = (M : ℝ) * (L : ℝ) := by exact_mod_cast rfl
  have hlam_eq : torusCoupling L lam = (N : ℝ) ^ 2 * lamTilde := by
    unfold torusCoupling; dsimp only [lamTilde]; rw [hNcast]; field_simp [hM_pos.ne']
  have hb_eq : 2 * σ ^ 2 * torusCoupling L lam + 6 * torusCoupling L lam * δ +
      ((torusMass N dwRescaleMass) ^ 2 - (torusMass L m) ^ 2) / 2 = (N : ℝ) ^ 2 * bTilde := by
    unfold torusCoupling torusMass dwRescaleMass
    dsimp only [bTilde, lamTilde]; rw [hNcast]; field_simp [hM_pos.ne']; ring
  have hmc := dwMeasure_mass_change hLm hNm0 hmass_le (torusCoupling_pos hL hlam)
    (2 * σ ^ 2 * torusCoupling L lam) (σ ^ 4 * torusCoupling L lam) ((N : ℝ) ^ 2 * cTilde)
  exact hmc.trans (dwMeasure_param_congr hNm0 (torusCoupling_pos hL hlam) hlamN hlam_eq hb_eq rfl)

/-- **Exact Dyadic Rescaling of `doubleWellMeasure` & Volume-Uniform Partition Lower Bound:**
for fixed `m > 0, lam > 0` and any `σ ≥ σ₀(m, lam)`, choosing `M = 2^r` with
`√lam * σ ≤ M < 2 * √lam * σ`, the continuum double-well measure on `T²_L` equals the rescaled
measure on `T²_{M * L}` at fixed unit-cell mass `m₀ = 1/32`, with `a = 2 * lam * σ² / M² ∈ (1/2, 2]`,
`b̃ ∈ [a, a + 1/1024]`, `c̃ = a * σ² / 2`, and `exp (-((M * L)² * (m² / (2 * lam)))) ≤ Z̃`,
with every bound strictly independent of `L ≥ 1`. -/
theorem doubleWellMeasure_rescaled {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    ∃ σ₀ : ℝ, 2 ≤ σ₀ ∧ ∀ {σ : ℝ}, σ₀ ≤ σ →
      ∃ r : ℕ, let M : ℕ := 2 ^ r
        let a : ℝ := 2 * lam * σ ^ 2 / (M : ℝ) ^ 2
        let lamTilde : ℝ := lam / (M : ℝ) ^ 2
        let cTilde : ℝ := a * σ ^ 2 / 2
        (1 / 2 < a ∧ a ≤ 2) ∧ (0 < lamTilde ∧ lamTilde ≤ 1 / σ ^ 2) ∧
        ∀ {L : ℕ} (hL : 1 ≤ L),
          let N : ℕ := M * L
          let δ := gffVarDiff (torusMass L m) (torusMass N dwRescaleMass)
          let bTilde : ℝ := a + 1 / 2048 + (6 * lamTilde * δ - (m / (M : ℝ)) ^ 2 / 2)
          (a ≤ bTilde ∧ bTilde ≤ a + 1 / 1024) ∧
          (∀ (hNm0 : 0 < torusMass N dwRescaleMass) (hlamN : 0 < (N : ℝ) ^ 2 * lamTilde),
            doubleWellMeasure L hL m hm lam hlam σ =
              dwMeasure (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * lamTilde) hlamN
                ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde)) ∧
          Real.exp (-((N : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))) ≤
            dwPartition (torusMass N dwRescaleMass)
              (torusMass_pos (Nat.mul_pos (Nat.two_pow_pos r) hL) dwRescaleMass_pos)
              ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) := by
  let sL := Real.sqrt lam
  have hsL : 0 < sL := Real.sqrt_pos.mpr hlam
  let K0 : ℝ := 12288 * (m⁻¹ ^ 2 + 12 + 4 * Real.sqrt (sL / (16 * m) + 1))
  let σ₀ : ℝ := max 2 (max (1 / sL) (max (32 * m / sL) (max (K0 + 1) (64 * m / sL))))
  refine ⟨σ₀, le_max_left _ _, fun {σ} hσ => ?_⟩
  have hσ2 : 2 ≤ σ := (le_max_left _ _).trans hσ
  have hσ_pos : 0 < σ := by linarith
  have hσ_1 : 1 ≤ sL * σ := by
    have : 1 / sL ≤ σ := ((le_max_left _ _).trans (le_max_right _ _)).trans hσ
    rwa [div_le_iff₀ hsL, mul_comm] at this
  have hσ_32m : 32 * m ≤ sL * σ := by
    have h1 : 32 * m / sL ≤ σ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hσ
    rw [div_le_iff₀ hsL] at h1; linarith
  have hσ_64m : 64 * m ≤ sL * σ := by
    have h1 : 64 * m / sL ≤ σ := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hσ
    rw [div_le_iff₀ hsL] at h1; linarith
  have hσ_K : K0 + 1 ≤ σ := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hσ
  obtain ⟨r, hM_lo, hM_hi⟩ := exists_dyadic_scale hσ_1
  refine ⟨r, ?_⟩
  dsimp only
  set M : ℕ := 2 ^ r
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_sq_lo : lam * σ ^ 2 ≤ (M : ℝ) ^ 2 := by
    have hsq := mul_le_mul hM_lo hM_lo (by positivity) hM_pos.le
    have hsL2 : sL ^ 2 = lam := Real.sq_sqrt hlam.le
    nlinarith
  have hM_sq_hi : (M : ℝ) ^ 2 < 4 * lam * σ ^ 2 := by
    have hsq := mul_lt_mul'' hM_hi hM_hi hM_pos.le hM_pos.le
    have h4 : (2 * sL * σ) * (2 * sL * σ) = 4 * lam * σ ^ 2 := by
      have : sL ^ 2 = lam := Real.sq_sqrt hlam.le
      nlinarith
    linarith
  have ha_lo : 1 / 2 < 2 * lam * σ ^ 2 / (M : ℝ) ^ 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos hM_pos)]; linarith
  have ha_hi : 2 * lam * σ ^ 2 / (M : ℝ) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]; linarith
  have hlamT_pos : 0 < lam / (M : ℝ) ^ 2 := div_pos hlam (sq_pos_of_pos hM_pos)
  have hlamT_le : lam / (M : ℝ) ^ 2 ≤ 1 / σ ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hM_pos) (sq_pos_of_pos hσ_pos)]; linarith
  refine ⟨⟨ha_lo, ha_hi⟩, ⟨hlamT_pos, hlamT_le⟩, fun {L} hL => ?_⟩
  set N : ℕ := M * L
  have hN : 1 ≤ N := Nat.mul_pos (Nat.two_pow_pos r) hL
  have hNm0 : 0 < torusMass N dwRescaleMass := torusMass_pos hN dwRescaleMass_pos
  have hLm : 0 < torusMass L m := torusMass_pos hL hm
  have hM32_ge : m ≤ (M : ℝ) / 32 := by linarith
  have hmass_le : torusMass L m ≤ torusMass N dwRescaleMass := by
    unfold torusMass dwRescaleMass
    have : (N : ℝ) = (M : ℝ) * (L : ℝ) := by exact_mod_cast rfl
    rw [this]; nlinarith [Nat.cast_nonneg (α := ℝ) L]
  set δ : ℝ := gffVarDiff (torusMass L m) (torusMass N dwRescaleMass)
  have hδ_nn : 0 ≤ δ := gffVarDiff_nonneg hLm hNm0 hmass_le
  have hδ_ub : δ ≤ m⁻¹ ^ 2 + 12 + 2 * Real.log (((M : ℝ) / 32) / m + 1) := by
    have heq : torusMass N dwRescaleMass = torusMass L ((M : ℝ) / 32) := by
      unfold torusMass dwRescaleMass
      have hNcast : (N : ℝ) = (M : ℝ) * (L : ℝ) := by exact_mod_cast rfl
      rw [hNcast]; ring
    simpa only [δ, heq] using gffVarDiff_torus_le hL hm hM32_ge
  have hlog_bd : Real.log (((M : ℝ) / 32) / m + 1) ≤ 2 * Real.sqrt (sL / (16 * m) + 1) * Real.sqrt σ := by
    have hu_pos : 0 < ((M : ℝ) / 32) / m + 1 := by positivity
    have hlog_sq : Real.log (((M : ℝ) / 32) / m + 1) ≤ 2 * Real.sqrt (((M : ℝ) / 32) / m + 1) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
      have h2 : Real.log (((M : ℝ) / 32) / m + 1) = 2 * Real.log (Real.sqrt (((M : ℝ) / 32) / m + 1)) := by
        rw [Real.log_sqrt hu_pos.le]; ring
      linarith
    have harg : ((M : ℝ) / 32) / m + 1 ≤ (sL / (16 * m) + 1) * σ := by
      have hM_div : ((M : ℝ) / 32) / m ≤ sL / (16 * m) * σ := by
        have : (M : ℝ) / 32 ≤ 2 * sL * σ / 32 := by linarith
        calc ((M : ℝ) / 32) / m ≤ (2 * sL * σ / 32) / m := div_le_div_of_nonneg_right this hm.le
          _ = sL / (16 * m) * σ := by ring
      nlinarith
    calc Real.log (((M : ℝ) / 32) / m + 1)
        ≤ 2 * Real.sqrt (((M : ℝ) / 32) / m + 1) := hlog_sq
      _ ≤ 2 * Real.sqrt ((sL / (16 * m) + 1) * σ) := by gcongr
      _ = 2 * Real.sqrt (sL / (16 * m) + 1) * Real.sqrt σ := by rw [Real.sqrt_mul (by positivity)]; ring
  have hterm1 : 6 * (lam / (M : ℝ) ^ 2) * δ ≤ 1 / 2048 := by
    have hσ_sqrt : Real.sqrt σ ≤ σ :=
      (Real.sqrt_le_sqrt (by nlinarith : σ ≤ σ ^ 2)).trans_eq (Real.sqrt_sq hσ_pos.le)
    have hδ_σ : δ ≤ (m⁻¹ ^ 2 + 12 + 4 * Real.sqrt (sL / (16 * m) + 1)) * σ := by
      have h1 : m⁻¹ ^ 2 + 12 ≤ (m⁻¹ ^ 2 + 12) * σ := by nlinarith [sq_nonneg m⁻¹]
      nlinarith [Real.sqrt_nonneg (sL / (16 * m) + 1)]
    have h6 : 6 * (lam / (M : ℝ) ^ 2) * δ ≤ 6 / σ ^ 2 * ((m⁻¹ ^ 2 + 12 + 4 * Real.sqrt (sL / (16 * m) + 1)) * σ) := by
      have h1 : 6 * (lam / (M : ℝ) ^ 2) ≤ 6 / σ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hlamT_le (by norm_num : (0 : ℝ) ≤ 6)
        rwa [mul_one_div] at this
      exact mul_le_mul h1 hδ_σ hδ_nn (by positivity)
    have hsimpl : 6 / σ ^ 2 * ((m⁻¹ ^ 2 + 12 + 4 * Real.sqrt (sL / (16 * m) + 1)) * σ) =
        K0 / (2048 * σ) := by dsimp only [K0]; field_simp [hσ_pos.ne']; ring
    rw [hsimpl] at h6
    have hK_le : K0 / (2048 * σ) ≤ 1 / 2048 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hterm2 : (m / (M : ℝ)) ^ 2 / 2 ≤ 1 / 2048 := by
    have h1 : (m / (M : ℝ)) ^ 2 ≤ (1 / 64) ^ 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hM_pos)]
      have : 64 * m ≤ (M : ℝ) := by linarith
      nlinarith
    linarith
  have hb_lo : 2 * lam * σ ^ 2 / (M : ℝ) ^ 2 ≤
      2 * lam * σ ^ 2 / (M : ℝ) ^ 2 + 1 / 2048 + (6 * (lam / (M : ℝ) ^ 2) * δ - (m / (M : ℝ)) ^ 2 / 2) := by
    linarith only [hterm2, mul_nonneg hlamT_pos.le hδ_nn]
  have hb_hi : 2 * lam * σ ^ 2 / (M : ℝ) ^ 2 + 1 / 2048 + (6 * (lam / (M : ℝ) ^ 2) * δ - (m / (M : ℝ)) ^ 2 / 2) ≤
      2 * lam * σ ^ 2 / (M : ℝ) ^ 2 + 1 / 1024 := by
    linarith only [hterm1, sq_nonneg (m / (M : ℝ))]
  have hmeas_eq : ∀ (hNm0' : 0 < torusMass N dwRescaleMass) (hlamN' : 0 < (N : ℝ) ^ 2 * (lam / (M : ℝ) ^ 2)),
      doubleWellMeasure L hL m hm lam hlam σ =
        dwMeasure (torusMass N dwRescaleMass) hNm0' ((N : ℝ) ^ 2 * (lam / (M : ℝ) ^ 2)) hlamN'
          ((N : ℝ) ^ 2 * (2 * lam * σ ^ 2 / (M : ℝ) ^ 2 + 1 / 2048 + (6 * (lam / (M : ℝ) ^ 2) * δ - (m / (M : ℝ)) ^ 2 / 2)))
          ((N : ℝ) ^ 2 * (2 * lam * σ ^ 2 / (M : ℝ) ^ 2 * σ ^ 2 / 2)) :=
    fun hNm0' hlamN' => by
      dsimp only [N, δ] at hNm0' hlamN' ⊢
      exact doubleWellMeasure_rescale_eq hL (Nat.two_pow_pos r) hm hlam hmass_le hNm0' hlamN' (σ := σ)
  have hpart_ge : Real.exp (-((N : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))) ≤
      dwPartition (torusMass N dwRescaleMass)
        (torusMass_pos (Nat.mul_pos (Nat.two_pow_pos r) hL) dwRescaleMass_pos)
        ((N : ℝ) ^ 2 * (lam / (M : ℝ) ^ 2))
        ((N : ℝ) ^ 2 * (2 * lam * σ ^ 2 / (M : ℝ) ^ 2 + 1 / 2048 + (6 * (lam / (M : ℝ) ^ 2) * δ - (m / (M : ℝ)) ^ 2 / 2)))
        ((N : ℝ) ^ 2 * (2 * lam * σ ^ 2 / (M : ℝ) ^ 2 * σ ^ 2 / 2)) := by
    have hj := dwPartition_ge_shift_jensen (torusMass N dwRescaleMass)
      (torusMass_pos (Nat.mul_pos (Nat.two_pow_pos r) hL) dwRescaleMass_pos)
      (show 0 < (N : ℝ) ^ 2 * (lam / (M : ℝ) ^ 2) by positivity)
      ((N : ℝ) ^ 2 * (2 * lam * σ ^ 2 / (M : ℝ) ^ 2 + 1 / 2048 + (6 * (lam / (M : ℝ) ^ 2) * δ - (m / (M : ℝ)) ^ 2 / 2)))
      ((N : ℝ) ^ 2 * (2 * lam * σ ^ 2 / (M : ℝ) ^ 2 * σ ^ 2 / 2)) σ
    refine (Real.exp_le_exp.mpr ?_).trans hj
    have hexp_simpl : (torusMass N dwRescaleMass) ^ 2 * σ ^ 2 / 2 +
        (N : ℝ) ^ 2 * (lam / (M : ℝ) ^ 2) * σ ^ 4 -
        (N : ℝ) ^ 2 * (2 * lam * σ ^ 2 / (M : ℝ) ^ 2 + 1 / 2048 + (6 * (lam / (M : ℝ) ^ 2) * δ - (m / (M : ℝ)) ^ 2 / 2)) * σ ^ 2 +
        (N : ℝ) ^ 2 * (2 * lam * σ ^ 2 / (M : ℝ) ^ 2 * σ ^ 2 / 2) =
        (N : ℝ) ^ 2 * ((m / (M : ℝ)) ^ 2 * σ ^ 2 / 2 - 6 * (lam / (M : ℝ) ^ 2) * δ * σ ^ 2) := by
      unfold torusMass dwRescaleMass; ring
    rw [hexp_simpl]; apply neg_le_neg
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (N : ℝ))
    have hnonneg : 0 ≤ 6 * (lam / (M : ℝ) ^ 2) * δ * σ ^ 2 := by positivity
    have hfrac : (m / (M : ℝ)) ^ 2 * σ ^ 2 / 2 ≤ m ^ 2 / (2 * lam) := by
      rw [div_pow, show m ^ 2 / (M : ℝ) ^ 2 * σ ^ 2 / 2 = m ^ 2 * σ ^ 2 / (2 * (M : ℝ) ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hM_sq_lo, sq_nonneg m]
    linarith only [hnonneg, hfrac]
  exact ⟨⟨hb_lo, hb_hi⟩, hmeas_eq, hpart_ge⟩

end

end SymmetryPhysics.QFT2D.Phi42D
