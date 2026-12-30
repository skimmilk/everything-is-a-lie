/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicMackey.TachyonicDirectIntegral
import SymmetryPhysics.Spacetime.Wigner.MackeyUnitaryCocycle

/-!
# Decomposable Operator Representation on `TachyonicInducedL2`

Proves that every bounded linear operator `T : TachyonicInducedL2 μ E₁ →L[ℂ] TachyonicInducedL2 μ E₂`
between arbitrary separable complex Hilbert fibers `E₁, E₂` commuting with all indicator
multipliers `tachyonIndMulOp μ t` is a decomposable multiplication operator `T φ =ᵐ[ν] x ↦ A x (φ x)`
for a uniformly bounded, strongly operator measurable field `A : TachyonChart → (E₁ →L[ℂ] E₂)`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner.TachyonicMackey
open Complex Matrix MeasureTheory Function Filter TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology TachyonicMackey
noncomputable section

namespace TachyonicMackey

section Intertwiner
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [SeparableSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂] [SeparableSpace E₂]

omit [CompleteSpace E₁] [SeparableSpace E₁] [CompleteSpace E₂] [SeparableSpace E₂] in
lemma stronglyMeasurable_clm_apply {X : Type*} [MeasurableSpace X]
    {A : X → (E₁ →L[ℂ] E₂)} (hA : ∀ v : E₁, StronglyMeasurable fun x => A x v)
    {h : X → E₁} (hh : StronglyMeasurable h) : StronglyMeasurable fun x => A x (h x) := by
  classical
  let s : ℕ → SimpleFunc X E₁ := hh.approx
  have hstep (k : ℕ) : StronglyMeasurable fun x => A x (s k x) := by
    have heq : (fun x => A x (s k x)) = fun x => ∑ y ∈ (s k).range, ((s k ⁻¹' {y}).indicator fun x => A x y) x := funext fun x => by
      rw [Finset.sum_eq_single (s k x) (fun y _ hy => Set.indicator_of_notMem (fun hx => hy hx.symm) _)
        (fun hnot => absurd (SimpleFunc.mem_range_self _ x) hnot), Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton _))]
    rw [heq]; exact Finset.stronglyMeasurable_fun_sum _ fun y _ => (hA y).indicator ((s k).measurableSet_fiber y)
  exact stronglyMeasurable_of_tendsto atTop hstep (tendsto_pi_nhds.mpr fun x => ((A x).continuous.tendsto (h x)).comp (hh.tendsto_approx x))

lemma exists_ratComplex_approx (z : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℚ × ℚ, ‖((q.1 : ℂ) + (q.2 : ℂ) * I) - z‖ < ε := by
  obtain ⟨q₁, hq₁⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
  obtain ⟨q₂, hq₂⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
  refine ⟨(q₁, q₂), ?_⟩
  have hre : |(q₁ : ℝ) - z.re| < ε / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have him : |(q₂ : ℝ) - z.im| < ε / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have h1 : (((q₁ : ℂ) + (q₂ : ℂ) * I) - z) = (((q₁ : ℝ) - z.re : ℝ) : ℂ) + (((q₂ : ℝ) - z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [h1]
  calc ‖(((q₁ : ℝ) - z.re : ℝ) : ℂ) + (((q₂ : ℝ) - z.im : ℝ) : ℂ) * I‖
      ≤ ‖(((q₁ : ℝ) - z.re : ℝ) : ℂ)‖ + ‖(((q₂ : ℝ) - z.im : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ = |(q₁ : ℝ) - z.re| + |(q₂ : ℝ) - z.im| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ < ε / 2 + ε / 2 := add_lt_add hre him
    _ = ε := add_halves ε

omit [SeparableSpace E₂] in
lemma decomposable_of_comm_tachyonIndMulOp {μ : ℝ}
    {T : TachyonicInducedL2 μ E₁ →L[ℂ] TachyonicInducedL2 μ E₂}
    (hT_ind : ∀ t : Set TachyonChart, MeasurableSet t →
      T ∘L tachyonIndMulOp (E := E₁) μ t = tachyonIndMulOp (E := E₂) μ t ∘L T) :
    ∃ A : TachyonChart → (E₁ →L[ℂ] E₂),
      (∀ v : E₁, StronglyMeasurable fun x => A x v) ∧ (∀ x, ‖A x‖ ≤ ‖T‖) ∧
      (∀ φ : TachyonicInducedL2 μ E₁, T φ =ᵐ[lorentzTachyonicMeasure μ] fun x => A x (φ x)) := by
  classical
  let ν := lorentzTachyonicMeasure μ
  let D (k : ℕ) : Set TachyonChart := tachyonToR3 ⁻¹' tachyonShellPartR3 μ k
  have hDm (k : ℕ) : MeasurableSet (D k) := tachyonToR3.measurable (measurableSet_tachyonShellPartR3 μ k)
  have hDd : Pairwise (Disjoint on D) := fun i j hij =>
    (pairwise_disjoint_tachyonShellPartR3 μ hij).preimage tachyonToR3
  have hDfin (k : ℕ) : ν (D k) < ∞ := by
    have h := tachyonR3Measure_shellPart_lt_top μ k
    rwa [tachyonR3Measure, Measure.map_apply tachyonToR3.measurable (measurableSet_tachyonShellPartR3 μ k)] at h
  have hDae : ∀ᵐ x ∂ν, ∃ k, x ∈ D k :=
    (measurePreserving_tachyonToR3 μ).quasiMeasurePreserving.ae (ae_exists_mem_tachyonShellPartR3 μ)
  obtain ⟨w₁, b₁, _⟩ := exists_hilbertBasis ℂ E₁
  have : Countable w₁ := countable_of_orthonormal b₁.orthonormal
  let gk (i : w₁) (k : ℕ) : TachyonChart → E₂ :=
    (Lp.aestronglyMeasurable (T (indicatorConstLp 2 (hDm k) (hDfin k).ne (b₁ i)))).mk _
  let g (i : w₁) (x : TachyonChart) : E₂ := if h : ∃ k, x ∈ D k then gk i (Nat.find h) x else 0
  have hg_sm (i : w₁) : StronglyMeasurable (g i) :=
    stronglyMeasurable_of_tendsto atTop
      (fun N => Finset.stronglyMeasurable_fun_sum (Finset.range N) fun k _ =>
        ((Lp.aestronglyMeasurable _).stronglyMeasurable_mk).indicator (hDm k))
      (tendsto_pi_nhds.mpr fun x => by
        by_cases hex : ∃ k, x ∈ D k
        · have ⟨k, hxk⟩ := hex
          have hfind : Nat.find hex = k := by by_contra hne; exact Set.disjoint_left.mp (hDd hne) (Nat.find_spec hex) hxk
          exact tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN => by
            rw [Finset.sum_eq_single k (fun m _ hmk => Set.indicator_of_notMem (Set.disjoint_left.mp (hDd hmk.symm) hxk) _)
              (fun hk => absurd (Finset.mem_range.mpr (by omega)) hk), Set.indicator_of_mem hxk]
            dsimp only [g]; rw [dif_pos hex, hfind]
        · exact tendsto_const_nhds.congr fun N => by
            dsimp only [g]; rw [dif_neg hex]; exact (Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (fun hxk => hex ⟨k, hxk⟩) _).symm)
  have hg_eq (i : w₁) (k : ℕ) {x : TachyonChart} (hx : x ∈ D k) : g i x = gk i k x := by
    have hex : ∃ m, x ∈ D m := ⟨k, hx⟩
    simp [g, hex, show Nat.find hex = k by by_contra hne; exact Set.disjoint_left.mp (hDd hne) (Nat.find_spec hex) hx]
  have hT_ind_b (i : w₁) (k : ℕ) {E : Set TachyonChart} (hEm : MeasurableSet E) (hED : E ⊆ D k) :
      T (indicatorConstLp 2 hEm ((measure_mono hED).trans_lt (hDfin k)).ne (b₁ i)) =ᵐ[ν] E.indicator (g i) := by
    have hEfin := (measure_mono hED).trans_lt (hDfin k)
    have hind : indicatorConstLp 2 hEm hEfin.ne (b₁ i) =
        tachyonIndMulOp (E := E₁) μ E (indicatorConstLp 2 (hDm k) (hDfin k).ne (b₁ i)) := Lp.ext (by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b₁ i),
        tachyonIndMulOp_coeFn hEm (indicatorConstLp 2 (hDm k) (hDfin k).ne (b₁ i)),
        indicatorConstLp_coeFn (p := 2) (hs := hDm k) (hμs := (hDfin k).ne) (c := b₁ i)] with x ha hb hc
      rw [ha, hb]; by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hc, Set.indicator_of_mem (hED hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx])
    have hcomm := congr_arg (fun L => L (indicatorConstLp 2 (hDm k) (hDfin k).ne (b₁ i))) (hT_ind E hEm)
    simp only [ContinuousLinearMap.comp_apply] at hcomm; rw [hind, hcomm]
    filter_upwards [tachyonIndMulOp_coeFn hEm (T (indicatorConstLp 2 (hDm k) (hDfin k).ne (b₁ i))),
      (Lp.aestronglyMeasurable (T (indicatorConstLp 2 (hDm k) (hDfin k).ne (b₁ i)))).ae_eq_mk] with x ha hb
    rw [ha]; by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hb, hg_eq i k (hED hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  let qC (z : ℚ × ℚ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * I
  let vecOf (c : w₁ →₀ (ℚ × ℚ)) : E₁ := c.sum fun i z => qC z • b₁ i
  let imgOf (c : w₁ →₀ (ℚ × ℚ)) (x : TachyonChart) : E₂ := c.sum fun i z => qC z • g i x
  have himg_sm (c : w₁ →₀ (ℚ × ℚ)) : StronglyMeasurable (imgOf c) :=
    Finset.stronglyMeasurable_fun_sum c.support fun i _ => stronglyMeasurable_const.smul (hg_sm i)
  have hT_ind_c (c : w₁ →₀ (ℚ × ℚ)) (k : ℕ) {E : Set TachyonChart} (hEm : MeasurableSet E) (hED : E ⊆ D k) :
      T (indicatorConstLp 2 hEm ((measure_mono hED).trans_lt (hDfin k)).ne (vecOf c)) =ᵐ[ν] E.indicator (imgOf c) := by
    have hEfin := (measure_mono hED).trans_lt (hDfin k)
    have hlin : indicatorConstLp 2 hEm hEfin.ne (vecOf c) =
        ∑ i ∈ c.support, qC (c i) • indicatorConstLp 2 hEm hEfin.ne (b₁ i) := by
      refine Lp.ext ?_
      have hsum_ae : (∑ i ∈ c.support, qC (c i) • indicatorConstLp 2 hEm hEfin.ne (b₁ i) : TachyonicInducedL2 μ E₁) =ᵐ[ν]
          fun x => ∑ i ∈ c.support, qC (c i) • (indicatorConstLp 2 hEm hEfin.ne (b₁ i)) x := by
        induction c.support using Finset.induction_on with
        | empty => exact (Lp.coeFn_zero E₁ 2 ν).mono fun _ h => by simpa using h
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (qC (c a) • indicatorConstLp 2 hEm hEfin.ne (b₁ a))
              (∑ i ∈ s, qC (c i) • indicatorConstLp 2 hEm hEfin.ne (b₁ i)),
            Lp.coeFn_smul (qC (c a)) (indicatorConstLp 2 hEm hEfin.ne (b₁ a)), ih] with x h1 h2 h3
          rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, Finset.sum_insert ha]
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := vecOf c), hsum_ae,
        ae_all_iff.mpr fun i : w₁ => indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b₁ i)] with x h1 h2 h3
      rw [h1, h2]; by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]; simp_rw [h3, Set.indicator_of_mem hx]; rfl
      · rw [Set.indicator_of_notMem hx]; simp_rw [h3, Set.indicator_of_notMem hx, smul_zero, Finset.sum_const_zero]
    rw [hlin, map_sum]; simp_rw [map_smul]
    have hTsum : (∑ i ∈ c.support, qC (c i) • T (indicatorConstLp 2 hEm hEfin.ne (b₁ i)) : TachyonicInducedL2 μ E₂) =ᵐ[ν]
        fun x => ∑ i ∈ c.support, qC (c i) • (T (indicatorConstLp 2 hEm hEfin.ne (b₁ i))) x := by
      induction c.support using Finset.induction_on with
      | empty => exact (Lp.coeFn_zero E₂ 2 ν).mono fun _ h => by simpa using h
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (qC (c a) • T (indicatorConstLp 2 hEm hEfin.ne (b₁ a)))
            (∑ i ∈ s, qC (c i) • T (indicatorConstLp 2 hEm hEfin.ne (b₁ i))),
          Lp.coeFn_smul (qC (c a)) (T (indicatorConstLp 2 hEm hEfin.ne (b₁ a))), ih] with x h1 h2 h3
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, Finset.sum_insert ha]
    filter_upwards [hTsum, ae_all_iff.mpr fun i : w₁ => hT_ind_b i k hEm hED] with x h1 h2
    rw [h1]; by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]; simp_rw [h2, Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem hx]; simp_rw [h2, Set.indicator_of_notMem hx, smul_zero, Finset.sum_const_zero]
  have hbd_c (c : w₁ →₀ (ℚ × ℚ)) : ∀ᵐ x ∂ν, ‖imgOf c x‖ ≤ ‖T‖ * ‖vecOf c‖ := by
    have hpiece (k : ℕ) : ∀ᵐ x ∂ν, x ∈ D k → ‖imgOf c x‖ ≤ ‖T‖ * ‖vecOf c‖ := by
      let φ := T (indicatorConstLp 2 (hDm k) (hDfin k).ne (vecOf c))
      have hint_img : Integrable (fun x => (D k).indicator (fun x => ‖imgOf c x‖ ^ 2) x) ν :=
        (by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using
          (L2.integrable_inner (𝕜 := ℂ) φ φ).re : Integrable (fun x => ‖φ x‖ ^ 2) ν).congr
          ((hT_ind_c c k (hDm k) Set.Subset.rfl).mono fun x hx => by
            dsimp only; rw [hx]; by_cases h : x ∈ D k <;> simp [Set.indicator, h])
      let Ebad : Set TachyonChart := D k ∩ {x | ‖T‖ * ‖vecOf c‖ < ‖imgOf c x‖}
      have hEbad_m : MeasurableSet Ebad := (hDm k).inter (measurableSet_lt measurable_const (himg_sm c).norm.measurable)
      have hEbad_sub : Ebad ⊆ D k := Set.inter_subset_left
      have hEbad_fin : ν Ebad < ∞ := (measure_mono hEbad_sub).trans_lt (hDfin k)
      have hEbad0 : ν Ebad = 0 := by
        by_contra hpos
        have hpos' : 0 < ν Ebad := pos_iff_ne_zero.mpr hpos
        let ψ := indicatorConstLp 2 hEbad_m hEbad_fin.ne (vecOf c)
        have hTψ_norm : ‖T ψ‖ ^ 2 = ∫ x in Ebad, ‖imgOf c x‖ ^ 2 ∂ν := by
          have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) (T ψ) (T ψ))
          rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) (T ψ) (T ψ))] at hi
          rw [show ‖T ψ‖ ^ 2 = ∫ x, ‖(T ψ) x‖ ^ 2 ∂ν by simpa only [inner_self_eq_norm_sq] using hi,
            ← integral_indicator hEbad_m]
          refine integral_congr_ae ?_
          filter_upwards [hT_ind_c c k hEbad_m hEbad_sub] with x hx
          rw [hx]; by_cases h : x ∈ Ebad <;> simp [Set.indicator, h]
        have hψ_norm : ‖ψ‖ ^ 2 = ∫ x in Ebad, ‖vecOf c‖ ^ 2 ∂ν := by
          have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) ψ ψ)
          rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) ψ ψ)] at hi
          rw [show ‖ψ‖ ^ 2 = ∫ x, ‖ψ x‖ ^ 2 ∂ν by simpa only [inner_self_eq_norm_sq] using hi,
            ← integral_indicator hEbad_m]
          refine integral_congr_ae ?_
          filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEbad_m) (hμs := hEbad_fin.ne) (c := vecOf c)] with x hx
          rw [hx]; by_cases h : x ∈ Ebad <;> simp [Set.indicator, h]
        have hle_int : ∫ x in Ebad, ‖imgOf c x‖ ^ 2 ∂ν ≤ ∫ x in Ebad, (‖T‖ * ‖vecOf c‖) ^ 2 ∂ν := by
          rw [← hTψ_norm, show ∫ x in Ebad, (‖T‖ * ‖vecOf c‖) ^ 2 ∂ν = ‖T‖ ^ 2 * ∫ x in Ebad, ‖vecOf c‖ ^ 2 ∂ν by
            rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun _ => by ring), ← hψ_norm, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm ψ) 2
        have hlt_int : ∫ x in Ebad, (‖T‖ * ‖vecOf c‖) ^ 2 ∂ν < ∫ x in Ebad, ‖imgOf c x‖ ^ 2 ∂ν := by
          have hint1 : IntegrableOn (fun _ => (‖T‖ * ‖vecOf c‖) ^ 2) Ebad ν := integrableOn_const hEbad_fin.ne
          have hint2 : IntegrableOn (fun x => ‖imgOf c x‖ ^ 2) Ebad ν :=
            ((integrable_indicator_iff (hDm k)).mp hint_img).mono_set hEbad_sub
          have hpos_diff : 0 < ∫ x in Ebad, (‖imgOf c x‖ ^ 2 - (‖T‖ * ‖vecOf c‖) ^ 2) ∂ν := by
            rw [integral_pos_iff_support_of_nonneg_ae]
            · have hsupp : Ebad ⊆ Function.support (fun x => ‖imgOf c x‖ ^ 2 - (‖T‖ * ‖vecOf c‖) ^ 2) := fun x hx => by
                have h1 : ‖T‖ * ‖vecOf c‖ < ‖imgOf c x‖ := hx.2
                have hsq : (‖T‖ * ‖vecOf c‖) ^ 2 < ‖imgOf c x‖ ^ 2 := by
                  nlinarith [mul_nonneg (norm_nonneg T) (norm_nonneg (vecOf c)), norm_nonneg (imgOf c x)]
                exact ne_of_gt (sub_pos.mpr hsq)
              rw [Measure.restrict_apply' hEbad_m]
              exact hpos'.trans_le (measure_mono (Set.subset_inter hsupp Set.Subset.rfl))
            · exact (ae_restrict_mem hEbad_m).mono fun x hx => by
                have h1 : ‖T‖ * ‖vecOf c‖ < ‖imgOf c x‖ := hx.2
                change 0 ≤ ‖imgOf c x‖ ^ 2 - (‖T‖ * ‖vecOf c‖) ^ 2
                nlinarith [mul_nonneg (norm_nonneg T) (norm_nonneg (vecOf c)), norm_nonneg (imgOf c x)]
            · exact hint2.sub hint1
          rw [integral_sub hint2 hint1] at hpos_diff; linarith
        linarith
      exact (ae_iff.mpr (show ν {x | ¬ (x ∈ D k → ‖imgOf c x‖ ≤ ‖T‖ * ‖vecOf c‖)} = 0 by
        refine measure_mono_null (fun x hx => ?_) hEbad0
        simp only [Set.mem_ofPred_eq, Classical.not_imp, not_le] at hx; exact ⟨hx.1, hx.2⟩))
    filter_upwards [hDae, ae_all_iff.mpr hpiece] with x ⟨k, hxk⟩ hall; exact hall k hxk
  have : Countable (w₁ →₀ (ℚ × ℚ)) :=
    Function.Injective.countable (f := fun c : w₁ →₀ (ℚ × ℚ) => c.support.image fun i => (i, c i)) fun c₁ c₂ h =>
      Finsupp.ext fun i => by
        dsimp only at h
        by_cases h1 : c₁ i = 0
        · by_cases h2 : c₂ i = 0
          · rw [h1, h2]
          · have hm : (i, c₂ i) ∈ c₁.support.image (fun j => (j, c₁ j)) := by
              rw [h]; exact Finset.mem_image.mpr ⟨i, Finsupp.mem_support_iff.mpr h2, rfl⟩
            obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hm
            rcases Prod.mk.inj hjeq with ⟨rfl, _⟩
            exact absurd h1 (Finsupp.mem_support_iff.mp hj)
        · have hm : (i, c₁ i) ∈ c₂.support.image (fun j => (j, c₂ j)) := by
            rw [← h]; exact Finset.mem_image.mpr ⟨i, Finsupp.mem_support_iff.mpr h1, rfl⟩
          obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp hm
          rcases Prod.mk.inj hjeq with ⟨rfl, heq⟩; exact heq.symm
  let Good : Set TachyonChart := {x | ∀ c : w₁ →₀ (ℚ × ℚ), ‖imgOf c x‖ ≤ ‖T‖ * ‖vecOf c‖}
  have hGood_m : MeasurableSet Good := by
    rw [show Good = ⋂ c : w₁ →₀ (ℚ × ℚ), {x | ‖imgOf c x‖ ≤ ‖T‖ * ‖vecOf c‖} by ext x; simp [Good]]
    exact MeasurableSet.iInter fun c => measurableSet_le (himg_sm c).norm.measurable measurable_const
  have hGood_ae : ∀ᵐ x ∂ν, x ∈ Good := ae_all_iff.mpr hbd_c
  have hdense : Dense (Set.range vecOf) := by
    rw [Metric.dense_iff]; intro v ε hε
    have hmem : v ∈ (Submodule.span ℂ (Set.range b₁)).topologicalClosure := by rw [b₁.dense_span]; trivial
    obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hmem (ε / 2) (half_pos hε)
    change y ∈ Submodule.span ℂ (Set.range b₁) at hy_span
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_span
    obtain ⟨f, rfl⟩ := hy_span
    let N := f.support.card
    by_cases hN : N = 0
    · have hf0 : f = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hN)
      refine ⟨0, ?_, ⟨0, by simp [vecOf]⟩⟩
      simpa [hf0, dist_comm] using hy_dist.trans (half_lt_self hε)
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hex_q (i : w₁) : ∃ q : ℚ × ℚ, ‖qC q - f i‖ < ε / (2 * N) :=
        exists_ratComplex_approx (f i) (ε / (2 * N)) (by positivity)
      choose qf hqf using hex_q
      let c : w₁ →₀ (ℚ × ℚ) := Finsupp.onFinset f.support (fun i => if i ∈ f.support then qf i else 0) (fun i hi => by
        by_contra hnot; exact hi (if_neg hnot))
      refine ⟨vecOf c, ?_, ⟨c, rfl⟩⟩
      have hdiff : ‖vecOf c - (f.sum fun i z => z • b₁ i)‖ < ε / 2 := by
        have heq : vecOf c - (f.sum fun i z => z • b₁ i) = ∑ i ∈ f.support, (qC (c i) - f i) • b₁ i := by
          have hc_sub : c.support ⊆ f.support := Finsupp.support_onFinset_subset
          dsimp only [vecOf]
          rw [Finsupp.sum_of_support_subset c hc_sub _ (fun _ _ => by simp [qC]), Finsupp.sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [sub_smul]
        rw [heq]
        calc ‖∑ i ∈ f.support, (qC (c i) - f i) • b₁ i‖
            ≤ ∑ i ∈ f.support, ‖(qC (c i) - f i) • b₁ i‖ := norm_sum_le _ _
          _ = ∑ i ∈ f.support, ‖qC (c i) - f i‖ := Finset.sum_congr rfl fun i _ => by rw [norm_smul, b₁.orthonormal.1 i, mul_one]
          _ < ∑ _i ∈ f.support, (ε / (2 * N)) := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero hN)) fun i hi => by
              have hci : c i = qf i := by simp only [c, Finsupp.onFinset_apply, if_pos hi]
              rw [hci]; exact hqf i
          _ = ε / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; change (N : ℝ) * (ε / (2 * N)) = ε / 2; field_simp
      calc dist (vecOf c) v ≤ dist (vecOf c) (f.sum fun i z => z • b₁ i) + dist (f.sum fun i z => z • b₁ i) v := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_eq_norm]) (by rwa [dist_comm])
        _ = ε := add_halves ε
  have hex_seq (v : E₁) : ∃ s : ℕ → (w₁ →₀ (ℚ × ℚ)), Tendsto (fun n => vecOf (s n)) atTop (nhds v) := by
    have h (n : ℕ) : ∃ c : w₁ →₀ (ℚ × ℚ), ‖vecOf c - v‖ < 1 / ((n : ℝ) + 1) := by
      obtain ⟨_, hc, ⟨c, rfl⟩⟩ := Metric.dense_iff.mp hdense v (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨c, by rwa [← dist_eq_norm]⟩
    choose s hs using h
    refine ⟨s, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hs n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)⟩
  choose seq hseq using hex_seq
  have hvec_add (c₁ c₂ : w₁ →₀ (ℚ × ℚ)) : vecOf (c₁ + c₂) = vecOf c₁ + vecOf c₂ := by
    change (c₁ + c₂).sum (fun i z => qC z • b₁ i) = _
    rw [Finsupp.sum_add_index' (fun _ => by simp [qC]) (fun _ _ _ => by simp [qC, add_smul]; ring_nf; module)]
  have hvec_sub (c₁ c₂ : w₁ →₀ (ℚ × ℚ)) : vecOf (c₁ - c₂) = vecOf c₁ - vecOf c₂ := by
    change (c₁ - c₂).sum (fun i z => qC z • b₁ i) = _
    rw [Finsupp.sum_sub_index (fun _ _ _ => by simp [qC]; ring_nf; module)]
  have himg_add (c₁ c₂ : w₁ →₀ (ℚ × ℚ)) (x : TachyonChart) : imgOf (c₁ + c₂) x = imgOf c₁ x + imgOf c₂ x := by
    change (c₁ + c₂).sum (fun i z => qC z • g i x) = _
    rw [Finsupp.sum_add_index' (fun _ => by simp [qC]) (fun _ _ _ => by simp [qC, add_smul]; ring_nf; module)]
  have himg_sub (c₁ c₂ : w₁ →₀ (ℚ × ℚ)) (x : TachyonChart) : imgOf (c₁ - c₂) x = imgOf c₁ x - imgOf c₂ x := by
    change (c₁ - c₂).sum (fun i z => qC z • g i x) = _
    rw [Finsupp.sum_sub_index (fun _ _ _ => by simp [qC]; ring_nf; module)]
  have hlip {x : TachyonChart} (hx : x ∈ Good) (c₁ c₂ : w₁ →₀ (ℚ × ℚ)) :
      ‖imgOf c₁ x - imgOf c₂ x‖ ≤ ‖T‖ * ‖vecOf c₁ - vecOf c₂‖ := by
    rw [← himg_sub, ← hvec_sub]; exact hx (c₁ - c₂)
  have hcauchy {x : TachyonChart} (hx : x ∈ Good) {s : ℕ → (w₁ →₀ (ℚ × ℚ))} {v : E₁}
      (hs : Tendsto (fun n => vecOf (s n)) atTop (nhds v)) : CauchySeq (fun n => imgOf (s n) x) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs.cauchySeq (ε / (‖T‖ + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    calc ‖imgOf (s m) x - imgOf (s n) x‖
        ≤ ‖T‖ * ‖vecOf (s m) - vecOf (s n)‖ := hlip hx _ _
      _ ≤ ‖T‖ * (ε / (‖T‖ + 1)) := mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (hN m hm n hn).le) (norm_nonneg T)
      _ < ε := by rw [mul_div_assoc']; exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg T])
  let Afun (x : TachyonChart) (v : E₁) : E₂ := if x ∈ Good then limUnder atTop (fun n => imgOf (seq v n) x) else 0
  have hAfun_tend {x : TachyonChart} (hx : x ∈ Good) (v : E₁) :
      Tendsto (fun n => imgOf (seq v n) x) atTop (nhds (Afun x v)) := by
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hcauchy hx (hseq v))
    simpa only [Afun, if_pos hx, hl.limUnder_eq] using hl
  have hAfun_eq_lim {x : TachyonChart} (hx : x ∈ Good) {s : ℕ → (w₁ →₀ (ℚ × ℚ))} {v : E₁}
      (hs : Tendsto (fun n => vecOf (s n)) atTop (nhds v)) :
      Tendsto (fun n => imgOf (s n) x) atTop (nhds (Afun x v)) := by
    have hdiff0 : Tendsto (fun n => imgOf (s n) x - imgOf (seq v n) x) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => hlip hx (s n) (seq v n))
        (by
          have hsub : Tendsto (fun n => ‖vecOf (s n) - vecOf (seq v n)‖) atTop (nhds 0) :=
            tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hs.sub (hseq v))
          simpa using (tendsto_const_nhds (x := ‖T‖)).mul hsub))
    simpa using hdiff0.add (hAfun_tend hx v)
  have hAfun_vecOf {x : TachyonChart} (hx : x ∈ Good) (c : w₁ →₀ (ℚ × ℚ)) : Afun x (vecOf c) = imgOf c x :=
    tendsto_nhds_unique (hAfun_eq_lim hx (s := fun _ => c) tendsto_const_nhds) tendsto_const_nhds
  let A (x : TachyonChart) : E₁ →L[ℂ] E₂ := LinearMap.mkContinuous
    { toFun := Afun x
      map_add' := fun v₁ v₂ => by
        by_cases hx : x ∈ Good
        · have h1 := (hAfun_tend hx v₁).add (hAfun_tend hx v₂)
          have h2 := hAfun_eq_lim hx (s := fun n => seq v₁ n + seq v₂ n)
            (by simpa only [hvec_add] using (hseq v₁).add (hseq v₂))
          simp_rw [himg_add] at h2; exact tendsto_nhds_unique h2 h1
        · simp [Afun, hx]
      map_smul' := fun α v => by
        by_cases hx : x ∈ Good
        · have hq (n : ℕ) : ∃ q : ℚ × ℚ, ‖qC q - α‖ < 1 / ((n : ℝ) + 1) :=
            exists_ratComplex_approx α (1 / ((n : ℝ) + 1)) (by positivity)
          choose qs hqs using hq
          have hqs_tend : Tendsto (fun n => qC (qs n)) atTop (nhds α) :=
            tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hqs n).le)
              tendsto_one_div_add_atTop_nhds_zero_nat)
          let qmul (q : ℚ × ℚ) (z : ℚ × ℚ) : ℚ × ℚ := (q.1 * z.1 - q.2 * z.2, q.1 * z.2 + q.2 * z.1)
          have hqmul (q z : ℚ × ℚ) : qC (qmul q z) = qC q * qC z := by
            apply Complex.ext <;> simp [qC, qmul]
          let sm (n : ℕ) : w₁ →₀ (ℚ × ℚ) := (seq v n).mapRange (qmul (qs n)) (by simp [qmul])
          have hvec_sm (n : ℕ) : vecOf (sm n) = qC (qs n) • vecOf (seq v n) := by
            dsimp [vecOf, sm]; rw [Finsupp.sum_mapRange_index (fun _ => by simp [qC]), Finsupp.smul_sum]
            exact Finsupp.sum_congr fun i _ => by rw [hqmul, mul_smul]
          have himg_sm' (n : ℕ) : imgOf (sm n) x = qC (qs n) • imgOf (seq v n) x := by
            dsimp [imgOf, sm]; rw [Finsupp.sum_mapRange_index (fun _ => by simp [qC]), Finsupp.smul_sum]
            exact Finsupp.sum_congr fun i _ => by rw [hqmul, mul_smul]
          have h1 := hqs_tend.smul (hAfun_tend hx v)
          have h2 := hAfun_eq_lim hx (s := sm) (by simpa only [hvec_sm] using hqs_tend.smul (hseq v))
          simp_rw [himg_sm'] at h2; exact tendsto_nhds_unique h2 h1
        · simp [Afun, hx] }
    ‖T‖ fun v => by
      by_cases hx : x ∈ Good
      · exact le_of_tendsto_of_tendsto (hAfun_tend hx v).norm ((tendsto_const_nhds (x := ‖T‖)).mul (hseq v).norm)
          (Filter.Eventually.of_forall fun n => hx (seq v n))
      · simp [Afun, hx, mul_nonneg (norm_nonneg T) (norm_nonneg v)]
  have hA_sm (v : E₁) : StronglyMeasurable fun x => A x v :=
    StronglyMeasurable.ite hGood_m (StronglyMeasurable.limUnder fun n => himg_sm (seq v n)) stronglyMeasurable_const
  have hA_norm (x : TachyonChart) : ‖A x‖ ≤ ‖T‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _
  have hmem_MA (φ : TachyonicInducedL2 μ E₁) : MemLp (fun x => A x (φ x)) 2 ν := by
    let φm := (Lp.aestronglyMeasurable φ).mk φ
    refine ⟨(stronglyMeasurable_clm_apply hA_sm (Lp.aestronglyMeasurable φ).stronglyMeasurable_mk).aestronglyMeasurable.congr
      ((Lp.aestronglyMeasurable φ).ae_eq_mk.symm.mono fun x hx => by dsimp only [φm]; rw [hx]), ?_⟩
    have hle : eLpNorm (fun x => A x (φ x)) 2 ν ≤ ENNReal.ofReal ‖T‖ * eLpNorm φ 2 ν := by
      calc eLpNorm (fun x => A x (φ x)) 2 ν
          ≤ eLpNorm (fun x => ‖T‖ * ‖φ x‖) 2 ν := eLpNorm_mono_ae (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg T) (norm_nonneg (φ x)))]
            exact ((A x).le_opNorm (φ x)).trans (mul_le_mul_of_nonneg_right (hA_norm x) (norm_nonneg _)))
        _ = ENNReal.ofReal ‖T‖ * eLpNorm φ 2 ν := by
            rw [show (fun x => ‖T‖ * ‖φ x‖) = ‖T‖ • (fun x => ‖φ x‖) from rfl, eLpNorm_const_smul,
              ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg T), eLpNorm_norm]
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top φ))
  let MA : TachyonicInducedL2 μ E₁ →L[ℂ] TachyonicInducedL2 μ E₂ := LinearMap.mkContinuous
    { toFun := fun φ => (hmem_MA φ).toLp _
      map_add' := fun φ₁ φ₂ => Lp.ext (by
        filter_upwards [(hmem_MA (φ₁ + φ₂)).coeFn_toLp, (hmem_MA φ₁).coeFn_toLp, (hmem_MA φ₂).coeFn_toLp,
          Lp.coeFn_add φ₁ φ₂, Lp.coeFn_add ((hmem_MA φ₁).toLp _) ((hmem_MA φ₂).toLp _)] with x h12 h1 h2 ha1 ha2
        rw [h12, ha2, Pi.add_apply, ha1, Pi.add_apply, map_add, h1, h2])
      map_smul' := fun c φ => Lp.ext (by
        filter_upwards [(hmem_MA (c • φ)).coeFn_toLp, (hmem_MA φ).coeFn_toLp, Lp.coeFn_smul c φ,
          Lp.coeFn_smul c ((hmem_MA φ).toLp _)] with x h1 h2 hs1 hs2
        rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, hs1, Pi.smul_apply, map_smul, h2]) }
    ‖T‖ fun φ => by
      change ‖(hmem_MA φ).toLp _‖ ≤ ‖T‖ * ‖φ‖; rw [Lp.norm_toLp, Lp.norm_def]
      have hle : eLpNorm (fun x => A x (φ x)) 2 ν ≤ ENNReal.ofReal ‖T‖ * eLpNorm φ 2 ν := by
        calc eLpNorm (fun x => A x (φ x)) 2 ν
            ≤ eLpNorm (fun x => ‖T‖ * ‖φ x‖) 2 ν := eLpNorm_mono_ae (ae_of_all _ fun x => by
              rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg T) (norm_nonneg (φ x)))]
              exact ((A x).le_opNorm (φ x)).trans (mul_le_mul_of_nonneg_right (hA_norm x) (norm_nonneg _)))
          _ = ENNReal.ofReal ‖T‖ * eLpNorm φ 2 ν := by
              rw [show (fun x => ‖T‖ * ‖φ x‖) = ‖T‖ • (fun x => ‖φ x‖) from rfl, eLpNorm_const_smul,
                ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg T), eLpNorm_norm]
      calc (eLpNorm (fun x => A x (φ x)) 2 ν).toReal
          ≤ (ENNReal.ofReal ‖T‖ * eLpNorm φ 2 ν).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top φ)) hle
        _ = ‖T‖ * (eLpNorm φ 2 ν).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg T)]
  have hT_eq_MA_sub {k : ℕ} {E : Set TachyonChart} (hEm : MeasurableSet E) (hED : E ⊆ D k) (v : E₁) :
      T (indicatorConstLp 2 hEm ((measure_mono hED).trans_lt (hDfin k)).ne v) =
        MA (indicatorConstLp 2 hEm ((measure_mono hED).trans_lt (hDfin k)).ne v) := by
    have hEfin := (measure_mono hED).trans_lt (hDfin k)
    have hfor_c (c : w₁ →₀ (ℚ × ℚ)) :
        T (indicatorConstLp 2 hEm hEfin.ne (vecOf c)) = MA (indicatorConstLp 2 hEm hEfin.ne (vecOf c)) := Lp.ext (by
      filter_upwards [hT_ind_c c k hEm hED, (hmem_MA (indicatorConstLp 2 hEm hEfin.ne (vecOf c))).coeFn_toLp,
        indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := vecOf c), hGood_ae] with x h1 h2 h3 hxg
      change (T (indicatorConstLp 2 hEm hEfin.ne (vecOf c))) x = ((hmem_MA _).toLp _) x
      rw [h1, h2, h3]; by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact (hAfun_vecOf hxg c).symm
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, map_zero])
    have hind_cont : Continuous fun w : E₁ => indicatorConstLp 2 hEm hEfin.ne w := by
      refine Metric.continuous_iff.mpr fun w ε hε => ?_
      let C : ℝ := (ν E).toReal ^ (2 : ℝ)⁻¹
      refine ⟨ε / (C + 1), by positivity, fun w' hw' => ?_⟩
      have hsub_ind : indicatorConstLp 2 hEm hEfin.ne w' - indicatorConstLp 2 hEm hEfin.ne w =
          indicatorConstLp 2 hEm hEfin.ne (w' - w) := Lp.ext (by
        filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 hEm hEfin.ne w') (indicatorConstLp 2 hEm hEfin.ne w),
          indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := w'),
          indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := w),
          indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := w' - w)] with x h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4]; by_cases hx : x ∈ E <;> simp [Set.indicator, hx])
      rw [dist_eq_norm, hsub_ind]
      have hn : ‖indicatorConstLp 2 hEm hEfin.ne (w' - w)‖ = ‖w' - w‖ * C := by
        simpa [C, Measure.real] using norm_indicatorConstLp (p := 2) (by norm_num) (by norm_num) (hs := hEm) (hμs := hEfin.ne) (c := w' - w)
      rw [hn, ← dist_eq_norm]
      have hC_nn : 0 ≤ C := Real.rpow_nonneg ENNReal.toReal_nonneg _
      calc dist w' w * C ≤ (ε / (C + 1)) * C := mul_le_mul_of_nonneg_right hw'.le hC_nn
        _ < ε := by rw [div_mul_eq_mul_div]; exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    have hlim1 := (T.continuous.comp hind_cont).tendsto v |>.comp (hseq v)
    have hlim2 := (MA.continuous.comp hind_cont).tendsto v |>.comp (hseq v)
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun n => (hfor_c (seq v n)).symm)
  have hT_eq_MA : T = MA := ContinuousLinearMap.ext fun φ => by
    refine Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (motive := fun ψ => T ψ = MA ψ) ?_ ?_
      (isClosed_eq T.continuous MA.continuous) φ
    · intro v s hs hμs
      let part (N : ℕ) : TachyonicInducedL2 μ E₁ :=
        ∑ k ∈ Finset.range N, indicatorConstLp 2 (hs.inter (hDm k)) ((measure_mono Set.inter_subset_left).trans_lt hμs).ne v
      have hpart_eq (N : ℕ) : T (part N) = MA (part N) := by
        simp only [part, map_sum]; exact Finset.sum_congr rfl fun k _ => hT_eq_MA_sub (hs.inter (hDm k)) Set.inter_subset_right v
      have hpart_tend : Tendsto part atTop (nhds (indicatorConstLp 2 hs hμs.ne v)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hsq : Tendsto (fun N => ∫ x, ‖(part N - indicatorConstLp 2 hs hμs.ne v) x‖ ^ 2 ∂ν) atTop (nhds 0) := by
          have hdom : Integrable (fun x => s.indicator (fun _ => ‖v‖ ^ 2) x) ν :=
            (integrableOn_const hμs.ne).integrable_indicator hs
          have hpart_ae (N : ℕ) : ∀ᵐ x ∂ν, (part N - indicatorConstLp 2 hs hμs.ne v) x =
              if x ∈ s ∧ ∀ k < N, x ∉ D k then -v else 0 := by
            have hsum_ae : (part N : TachyonChart → E₁) =ᵐ[ν]
                fun x => ∑ k ∈ Finset.range N, (s ∩ D k).indicator (fun _ => v) x := by
              have h1 : ∀ M : ℕ, (∑ k ∈ Finset.range M, indicatorConstLp 2 (hs.inter (hDm k)) ((measure_mono Set.inter_subset_left).trans_lt hμs).ne v : TachyonicInducedL2 μ E₁) =ᵐ[ν]
                  fun x => ∑ k ∈ Finset.range M, (s ∩ D k).indicator (fun _ => v) x := by
                intro M; induction M with
                | zero => exact (Lp.coeFn_zero E₁ 2 ν).mono fun _ h => by simpa using h
                | succ M ih =>
                  rw [Finset.sum_range_succ]
                  filter_upwards [Lp.coeFn_add _ (indicatorConstLp 2 (hs.inter (hDm M)) _ v), ih,
                    indicatorConstLp_coeFn (p := 2) (hs := hs.inter (hDm M)) (hμs := ((measure_mono Set.inter_subset_left).trans_lt hμs).ne) (c := v)] with x ha hb hc
                  rw [ha, Pi.add_apply, hb, hc, Finset.sum_range_succ]
              exact h1 N
            filter_upwards [Lp.coeFn_sub (part N) (indicatorConstLp 2 hs hμs.ne v), hsum_ae,
              indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := v)] with x h1 h2 h3
            rw [h1, Pi.sub_apply, h2, h3]
            by_cases hxs : x ∈ s
            · by_cases hex : ∃ k < N, x ∈ D k
              · obtain ⟨k₀, hk₀N, hxk₀⟩ := hex
                rw [Finset.sum_eq_single k₀ (fun k _ hkk => Set.indicator_of_notMem (fun hm => Set.disjoint_left.mp (hDd hkk) hm.2 hxk₀) _)
                  (fun hnot => absurd (Finset.mem_range.mpr hk₀N) hnot), Set.indicator_of_mem (show x ∈ s ∩ D k₀ from ⟨hxs, hxk₀⟩),
                  Set.indicator_of_mem hxs, sub_self, if_neg (by push Not; exact fun _ => ⟨k₀, hk₀N, hxk₀⟩)]
              · push Not at hex
                rw [Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (fun hm => hex k (Finset.mem_range.mp hk) hm.2) _,
                  Set.indicator_of_mem hxs, zero_sub, if_pos ⟨hxs, hex⟩]
            · rw [Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (fun hm => hxs hm.1) _,
                Set.indicator_of_notMem hxs, sub_self, if_neg (fun h => hxs h.1)]
          have h0 : ∫ _x : TachyonChart, (0 : ℝ) ∂ν = 0 := integral_zero _ _
          rw [← h0]; refine tendsto_integral_of_dominated_convergence (fun x => s.indicator (fun _ => ‖v‖ ^ 2) x)
            (fun N => (Lp.aestronglyMeasurable _).norm.pow 2) hdom (fun N => (hpart_ae N).mono fun x hx => ?_) ?_
          · rw [Real.norm_of_nonneg (sq_nonneg _), hx]; by_cases hxs : x ∈ s
            · rw [Set.indicator_of_mem hxs]; split_ifs <;> simp
            · rw [Set.indicator_of_notMem hxs, if_neg (fun h => hxs h.1)]; simp
          · filter_upwards [hDae, ae_all_iff.mpr hpart_ae] with x ⟨k, hxk⟩ hall
            exact tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN => by
              rw [hall N, if_neg (fun h => h.2 k (by omega) hxk)]; simp
        have hnorm_sq (N : ℕ) : ‖part N - indicatorConstLp 2 hs hμs.ne v‖ ^ 2 =
            ∫ x, ‖(part N - indicatorConstLp 2 hs hμs.ne v) x‖ ^ 2 ∂ν := by
          have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) (part N - indicatorConstLp 2 hs hμs.ne v) (part N - indicatorConstLp 2 hs hμs.ne v))
          rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)] at hi
          simpa only [inner_self_eq_norm_sq] using hi
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
        rw [Real.sqrt_zero] at hsqrt
        exact hsqrt.congr fun N => by rw [Function.comp_apply, ← hnorm_sq N, Real.sqrt_sq (norm_nonneg _)]
      exact tendsto_nhds_unique (T.continuous.tendsto _ |>.comp hpart_tend)
        ((MA.continuous.tendsto _ |>.comp hpart_tend).congr fun N => (hpart_eq N).symm)
    · intro f g _ _ _ hf hg; rw [map_add, map_add, hf, hg]
  exact ⟨A, hA_sm, hA_norm, fun φ => by rw [hT_eq_MA]; exact (hmem_MA φ).coeFn_toLp⟩

end Intertwiner
end TachyonicMackey
end
end SymmetryPhysics.Spacetime.Wigner
