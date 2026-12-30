/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanRadial

/-!
# 2D Riemann Sums on Compact Squares and Bochner Convolution Helpers

Provides the elementary 2D Riemann-sum and positive-time test-function helpers used to establish
Hilbert-space convolution symmetry in `DirHDOSHilbertC`:

1. `riemannSum2D`, `riemannSum2D_norm_sub_integral_le`, `tendsto_riemannSum2D`:
   uniform `L^∞` and Banach-space convergence of `N × N` grid sums on `[-R, R]²`.
2. `testFnShiftPos`, `dirHDBochnerConvVec`, `continuousOn_dirHDBochnerConvIntegrand`,
   `dirHDOSMkC_single_sum`, `riemannConvPosTestFn`:
   positive-time shift packaging, Bochner convolution vectors, linearity of `dirHDOSMkC` on finite
   sums of single-field positive test functions, and Riemann-sum positive-time test functions.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-! ### 1. 2D Riemann Sums on Compact Squares `[-R, R]²` -/

/-- Uniform `(N + 1) × (N + 1)` Riemann sum of `F : ℝ × ℝ → E` over the square `[-R, R]²`. -/
def riemannSum2D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) (N : ℕ) (F : ℝ × ℝ → E) : E :=
  let h : ℝ := (2 * R) / ((N : ℝ) + 1)
  ∑ p : Fin (N + 1) × Fin (N + 1),
    (h ^ 2) • F (-R + (p.1 : ℝ) * h, -R + (p.2 : ℝ) * h)

/-- Uniform error estimate for `riemannSum2D`: if `‖F(y₀) - F(y)‖ ≤ ε` on every grid cell of width
`h = 2 R / (N + 1)`, then `‖riemannSum2D R N F - ∫_{[-R, R]²} F‖ ≤ (2 R)² ε`. -/
lemma riemannSum2D_norm_sub_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {R : ℝ} (hR : 0 < R) (N : ℕ) {F : ℝ × ℝ → E}
    (hF_cont : ContinuousOn F (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))
    {ε : ℝ} (_hε : 0 ≤ ε)
    (hosc : ∀ p : Fin (N + 1) × Fin (N + 1), ∀ y : ℝ × ℝ,
      let h := (2 * R) / ((N : ℝ) + 1)
      y.1 ∈ Set.Ico (-R + (p.1 : ℝ) * h) (-R + ((p.1 : ℝ) + 1) * h) →
      y.2 ∈ Set.Ico (-R + (p.2 : ℝ) * h) (-R + ((p.2 : ℝ) + 1) * h) →
      ‖F (-R + (p.1 : ℝ) * h, -R + (p.2 : ℝ) * h) - F y‖ ≤ ε) :
    ‖riemannSum2D R N F - ∫ y in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, F y‖ ≤ (2 * R) ^ 2 * ε := by
  let h : ℝ := (2 * R) / ((N : ℝ) + 1)
  have hh : 0 < h := by dsimp only [h]; positivity
  let cell (p : Fin (N + 1) × Fin (N + 1)) : Set (ℝ × ℝ) :=
    Set.Ico (-R + (p.1 : ℝ) * h) (-R + ((p.1 : ℝ) + 1) * h) ×ˢ
      Set.Ico (-R + (p.2 : ℝ) * h) (-R + ((p.2 : ℝ) + 1) * h)
  have hcell_meas (p : Fin (N + 1) × Fin (N + 1)) : MeasurableSet (cell p) :=
    measurableSet_Ico.prod measurableSet_Ico
  have hcell_vol (p : Fin (N + 1) × Fin (N + 1)) : volume.real (cell p) = h ^ 2 := by
    dsimp only [cell]
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    have hd (k : ℕ) : (-R + ((k : ℝ) + 1) * h) - (-R + (k : ℝ) * h) = h := by ring
    rw [hd p.1, hd p.2, ← ENNReal.ofReal_mul hh.le, ENNReal.toReal_ofReal (by positivity), sq]
  have hcell_sub (p : Fin (N + 1) × Fin (N + 1)) : cell p ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    rintro ⟨y₁, y₂⟩ ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    have hstep (k : Fin (N + 1)) : ((k : ℝ) + 1) * h ≤ 2 * R := by
      have hk : ((k : ℝ) + 1) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt k.2
      calc ((k : ℝ) + 1) * h ≤ ((N : ℝ) + 1) * h := mul_le_mul_of_nonneg_right hk hh.le
        _ = 2 * R := by dsimp only [h]; field_simp [(by positivity : (0 : ℝ) < (N : ℝ) + 1).ne']
    exact ⟨⟨by nlinarith [Nat.cast_nonneg (α := ℝ) p.1], by linarith [hstep p.1]⟩,
      ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) p.2], by linarith [hstep p.2]⟩⟩
  have hcell_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))) cell := by
    intro p _ q _ hpq
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨y₁, y₂⟩ ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ ⟨⟨h3a, h3b⟩, ⟨h4a, h4b⟩⟩
    apply hpq; apply Prod.ext <;> apply Fin.ext
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((p.1 : ℝ) + 1) ≤ (q.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith
      · have : ((q.1 : ℝ) + 1) ≤ (p.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        nlinarith
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((p.2 : ℝ) + 1) ≤ (q.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith
      · have : ((q.2 : ℝ) + 1) ≤ (p.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        nlinarith
  have hunion : (⋃ p ∈ (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))), cell p) =
      Set.Ico (-R) R ×ˢ Set.Ico (-R) R := by
    have h1d (x : ℝ) : (∃ k : Fin (N + 1), x ∈ Set.Ico (-R + (k : ℝ) * h) (-R + ((k : ℝ) + 1) * h)) ↔
        x ∈ Set.Ico (-R) R := by
      constructor
      · rintro ⟨k, ha, hb⟩
        have hk : ((k : ℝ) + 1) * h ≤ 2 * R := by
          have hle : ((k : ℝ) + 1) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt k.2
          calc ((k : ℝ) + 1) * h ≤ ((N : ℝ) + 1) * h := mul_le_mul_of_nonneg_right hle hh.le
            _ = 2 * R := by dsimp only [h]; field_simp [(by positivity : (0 : ℝ) < (N : ℝ) + 1).ne']
        exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k], by linarith⟩
      · rintro ⟨ha, hb⟩
        let k : ℕ := Nat.floor ((x + R) / h)
        have hkn : k < N + 1 := by
          rw [Nat.floor_lt (div_nonneg (by linarith) hh.le), div_lt_iff₀ hh]
          have : ((N + 1 : ℕ) : ℝ) * h = 2 * R := by
            dsimp only [h]; push_cast; field_simp [(by positivity : (0 : ℝ) < (N : ℝ) + 1).ne']
          linarith
        refine ⟨⟨k, hkn⟩, ?_, ?_⟩
        · have hle : (k : ℝ) ≤ (x + R) / h := Nat.floor_le (div_nonneg (by linarith) hh.le)
          have := (le_div_iff₀ hh).mp hle; linarith
        · have hlt : (x + R) / h < (k : ℝ) + 1 := Nat.lt_floor_add_one _
          have := (div_lt_iff₀ hh).mp hlt; linarith
    ext ⟨y₁, y₂⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, cell, Set.mem_prod]
    constructor
    · rintro ⟨p, h1, h2⟩; exact ⟨(h1d y₁).mp ⟨p.1, h1⟩, (h1d y₂).mp ⟨p.2, h2⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨k₁, hk₁⟩ := (h1d y₁).mpr h1
      obtain ⟨k₂, hk₂⟩ := (h1d y₂).mpr h2
      exact ⟨(k₁, k₂), hk₁, hk₂⟩
  have hIcc_Ico : (∫ y in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, F y) =
      ∫ y in Set.Ico (-R) R ×ˢ Set.Ico (-R) R, F y := by
    refine setIntegral_congr_set ?_
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, measure_mono_null (fun ⟨a, b⟩ h => absurd ⟨⟨h.1.1.1, h.1.1.2.le⟩, ⟨h.1.2.1, h.1.2.2.le⟩⟩ h.2)
        measure_empty⟩
    refine measure_mono_null (t := ({R} ×ˢ Set.Icc (-R) R) ∪ (Set.Icc (-R) R ×ˢ {R})) (fun ⟨a, b⟩ h => ?_) ?_
    · rcases h with ⟨⟨ha, hb⟩, hnot⟩
      simp only [Set.mem_prod, Set.mem_Ico, not_and_or, not_lt] at hnot
      rcases hnot with (h1 | h1) | (h2 | h2)
      · exact absurd ha.1 (not_le.mpr (by linarith))
      · exact Or.inl ⟨Set.mem_singleton_iff.mpr (le_antisymm ha.2 h1), hb⟩
      · exact absurd hb.1 (not_le.mpr (by linarith))
      · exact Or.inr ⟨ha, Set.mem_singleton_iff.mpr (le_antisymm hb.2 h2)⟩
    · exact measure_union_null
        (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul])
        (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero])
  have hF_int : IntegrableOn F (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) volume :=
    hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hcell_fin (p : Fin (N + 1) × Fin (N + 1)) : volume (cell p) ≠ ⊤ := by
    have hvol := hcell_vol p
    rw [Measure.real] at hvol
    intro htop; rw [htop] at hvol; simp at hvol; nlinarith
  have hsplit : (∫ y in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, F y) =
      ∑ p : Fin (N + 1) × Fin (N + 1), ∫ y in cell p, F y := by
    rw [hIcc_Ico, ← hunion, integral_biUnion_finset Finset.univ (fun p _ => hcell_meas p)
      hcell_disj (fun p _ => hF_int.mono_set (hcell_sub p))]
  have hterm (p : Fin (N + 1) × Fin (N + 1)) :
      (h ^ 2) • F (-R + (p.1 : ℝ) * h, -R + (p.2 : ℝ) * h) - (∫ y in cell p, F y) =
      ∫ y in cell p, (F (-R + (p.1 : ℝ) * h, -R + (p.2 : ℝ) * h) - F y) := by
    have hconst : IntegrableOn (fun _ : ℝ × ℝ => F (-R + (p.1 : ℝ) * h, -R + (p.2 : ℝ) * h)) (cell p) volume :=
      integrableOn_const (hs := hcell_fin p) (hC := enorm_ne_top)
    rw [integral_sub hconst (hF_int.mono_set (hcell_sub p)), setIntegral_const, hcell_vol p]
  rw [hsplit, riemannSum2D, ← Finset.sum_sub_distrib]
  calc ‖∑ p : Fin (N + 1) × Fin (N + 1), ((h ^ 2) • F (-R + (p.1 : ℝ) * h, -R + (p.2 : ℝ) * h) - ∫ y in cell p, F y)‖
      ≤ ∑ p : Fin (N + 1) × Fin (N + 1), ‖(h ^ 2) • F (-R + (p.1 : ℝ) * h, -R + (p.2 : ℝ) * h) - ∫ y in cell p, F y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p : Fin (N + 1) × Fin (N + 1), h ^ 2 * ε := Finset.sum_le_sum fun p _ => by
        rw [hterm p]
        have hconst1 : IntegrableOn (fun _ : ℝ × ℝ => F (-R + (p.1 : ℝ) * h, -R + (p.2 : ℝ) * h)) (cell p) volume :=
          integrableOn_const (hs := hcell_fin p) (hC := enorm_ne_top)
        have hconst2 : IntegrableOn (fun _ : ℝ × ℝ => ε) (cell p) volume :=
          integrableOn_const (hs := hcell_fin p) (hC := enorm_ne_top)
        calc ‖∫ y in cell p, (F (-R + (p.1 : ℝ) * h, -R + (p.2 : ℝ) * h) - F y)‖
            ≤ ∫ y in cell p, ‖F (-R + (p.1 : ℝ) * h, -R + (p.2 : ℝ) * h) - F y‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _y in cell p, ε := setIntegral_mono_on
              (hconst1.sub (hF_int.mono_set (hcell_sub p))).norm
              hconst2 (hcell_meas p) (fun y hy => hosc p y hy.1 hy.2)
          _ = h ^ 2 * ε := by rw [setIntegral_const, smul_eq_mul, hcell_vol p]
    _ = (2 * R) ^ 2 * ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [h]; push_cast
        have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]

/-- Convergence of 2D Riemann sums on `[-R, R]²` for any continuous function `F : ℝ × ℝ → E`. -/
lemma tendsto_riemannSum2D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {R : ℝ} (hR : 0 < R) {F : ℝ × ℝ → E}
    (hF_cont : ContinuousOn F (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) :
    Tendsto (fun N : ℕ => riemannSum2D R N F) atTop
      (𝓝 (∫ y in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, F y)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have huc : UniformContinuousOn F (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF_cont
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (2 * R) ^ 2)) (div_pos hε (by positivity))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * R / δ)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  have hh_lt : (2 * R) / ((N : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 2 * R / δ < (N : ℝ) + 1 := lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ_of_le hN)
    linarith [(div_lt_iff₀ hδ).mp h1]
  have hle := riemannSum2D_norm_sub_integral_le hR N hF_cont
    (ε := ε / (2 * (2 * R) ^ 2)) (by positivity) fun p y hy1 hy2 => by
    let h := (2 * R) / ((N : ℝ) + 1)
    have hh : 0 < h := by dsimp only [h]; positivity
    have hstep (k : Fin (N + 1)) : ((k : ℝ) + 1) * h ≤ 2 * R := by
      have hk : ((k : ℝ) + 1) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt k.2
      calc ((k : ℝ) + 1) * h ≤ ((N : ℝ) + 1) * h := mul_le_mul_of_nonneg_right hk hh.le
        _ = 2 * R := by dsimp only [h]; field_simp [(by positivity : (0 : ℝ) < (N : ℝ) + 1).ne']
    have hp_mem : (-R + (p.1 : ℝ) * h, -R + (p.2 : ℝ) * h) ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R :=
      ⟨⟨by nlinarith [Nat.cast_nonneg (α := ℝ) p.1], by linarith [hstep p.1]⟩,
        ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) p.2], by linarith [hstep p.2]⟩⟩
    have hy_mem : y ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R :=
      ⟨⟨by linarith [hy1.1, hp_mem.1.1], by linarith [hy1.2, hstep p.1]⟩,
        ⟨by linarith [hy2.1, hp_mem.2.1], by linarith [hy2.2, hstep p.2]⟩⟩
    have hdist : dist (-R + (p.1 : ℝ) * h, -R + (p.2 : ℝ) * h) y < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨by rw [abs_of_nonpos (by linarith [hy1.1])]; linarith [hy1.2],
        by rw [abs_of_nonpos (by linarith [hy2.1])]; linarith [hy2.2]⟩
    exact (dist_eq_norm (F (-R + (p.1 : ℝ) * h, -R + (p.2 : ℝ) * h)) (F y) ▸ hδ_uc _ hp_mem _ hy_mem hdist).le
  refine hle.trans_lt ?_
  have h2R : (0 : ℝ) < (2 * R) ^ 2 := by positivity
  have : (2 * R) ^ 2 * (ε / (2 * (2 * R) ^ 2)) = ε / 2 := by field_simp [h2R.ne']
  linarith

/-! ### 2. Positive-Time Shifts, Finite-Sum Linearity, and Bochner Convolution Vectors -/

/-- Shifts a compactly supported `f : TestFnR2` (`f.SupportedIn R`) by `(c, 0)` (`R < c`) into
`PosTestFnR2`. -/
def testFnShiftPos {R : ℕ} (f : TestFnR2) (hf : f.SupportedIn R) {c : ℝ} (hc : (R : ℝ) < c) :
    PosTestFnR2 where
  fn := f.translate (c, 0)
  posSupp := fun x hx => by
    simp only [TestFnR2.translate_toFun, sub_zero]
    exact hf (x.1 - c, x.2) (Or.inl (by linarith))

/-- Finite real linear combination of `PosTestFnR2` functions packaged as a `PosTestFnR2`. -/
def posTestFnFinSum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (g : ι → PosTestFnR2) : PosTestFnR2 where
  fn :=
    { toFun := fun x => ∑ i ∈ s, a i * (g i).fn.toFun x
      contDiff := ContDiff.sum fun i _ => contDiff_const.mul (g i).fn.contDiff
      hasCompactSupport := by
        classical
        induction s using Finset.induction_on with
        | empty =>
          have : (fun _ : ℝ × ℝ => (0 : ℝ)) = (0 : ℝ × ℝ → ℝ) := rfl
          simpa [this] using (HasCompactSupport.zero : HasCompactSupport (0 : ℝ × ℝ → ℝ))
        | insert j t hjt ih =>
          have : (fun x => ∑ i ∈ insert j t, a i * (g i).fn.toFun x) =
              fun x => a j * (g j).fn.toFun x + ∑ i ∈ t, a i * (g i).fn.toFun x :=
            funext fun x => Finset.sum_insert hjt
          rw [this]; exact ((g j).fn.hasCompactSupport.mul_left).add ih }
  posSupp := fun x hx => Finset.sum_eq_zero fun i _ => by rw [(g i).posSupp x hx, mul_zero]

/-- Riemann-sum convolution test function in `PosTestFnR2`. -/
def riemannConvPosTestFn {R_f R_g : ℕ} (f g : TestFnR2) (hg : g.SupportedIn R_g)
    {c_f c_g : ℝ} (hcf : (R_f : ℝ) < c_f) (hcg : (R_g : ℝ) < c_g) (N : ℕ) : PosTestFnR2 :=
  let hfN := (2 * (R_f : ℝ)) / ((N : ℝ) + 1)
  let y (p : Fin (N + 1) × Fin (N + 1)) : ℝ × ℝ :=
    (-(R_f : ℝ) + (p.1 : ℝ) * hfN, -(R_f : ℝ) + (p.2 : ℝ) * hfN)
  let hy (p : Fin (N + 1) × Fin (N + 1)) : 0 ≤ c_f + (y p).1 := by
    dsimp only [y, hfN]
    nlinarith [Nat.cast_nonneg (α := ℝ) p.1, div_nonneg (by positivity : (0 : ℝ) ≤ 2 * R_f) (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
  posTestFnFinSum Finset.univ
    (fun p => hfN ^ 2 * f.toFun (y p))
    (fun p => ((testFnShiftPos g hg hcg).translateSpace (y p).2).translateTime (c_f + (y p).1) (hy p))

lemma riemannConvPosTestFn_supportedIn {R_f R_g R_tot : ℕ} (f g : TestFnR2) (hg : g.SupportedIn R_g)
    {c_f c_g : ℝ} (hcf : (R_f : ℝ) < c_f) (hcg : (R_g : ℝ) < c_g)
    (hRtot : c_f + c_g + (R_f : ℝ) + (R_g : ℝ) + 1 < (R_tot : ℝ)) (N : ℕ) :
    (riemannConvPosTestFn f g hg hcf hcg N).fn.SupportedIn R_tot := fun x hx =>
  Finset.sum_eq_zero fun p _ => by
    set hfN := (2 * (R_f : ℝ)) / ((N : ℝ) + 1)
    have hstep (k : Fin (N + 1)) : (k : ℝ) * hfN ≤ 2 * (R_f : ℝ) := by
      have hk : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (Nat.le_of_lt k.2)
      calc (k : ℝ) * hfN ≤ ((N : ℝ) + 1) * hfN := mul_le_mul_of_nonneg_right hk (by dsimp only [hfN]; positivity)
        _ = 2 * (R_f : ℝ) := by dsimp only [hfN]; field_simp [(by positivity : (0 : ℝ) < (N : ℝ) + 1).ne']
    have hy1 : -(R_f : ℝ) ≤ -(R_f : ℝ) + (p.1 : ℝ) * hfN ∧ -(R_f : ℝ) + (p.1 : ℝ) * hfN ≤ (R_f : ℝ) :=
      ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) p.1, (by dsimp only [hfN]; positivity : (0 : ℝ) ≤ hfN)], by linarith [hstep p.1]⟩
    have hy2 : -(R_f : ℝ) ≤ -(R_f : ℝ) + (p.2 : ℝ) * hfN ∧ -(R_f : ℝ) + (p.2 : ℝ) * hfN ≤ (R_f : ℝ) :=
      ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) p.2, (by dsimp only [hfN]; positivity : (0 : ℝ) ≤ hfN)], by linarith [hstep p.2]⟩
    have hg0 : g.toFun (x.1 - (c_f + (-(R_f : ℝ) + (p.1 : ℝ) * hfN)) - c_g, x.2 - (-(R_f : ℝ) + (p.2 : ℝ) * hfN)) = 0 := by
      refine hg _ ?_
      rcases hx with h | h | h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
    simp only [PosTestFnR2.translateTime, PosTestFnR2.translateSpace, testFnShiftPos,
      TestFnR2.translate_toFun, sub_zero]
    rw [hg0, mul_zero]

section HilbertHelpers

variable {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
variable (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)

/-- Bochner convolution vector `∫_{[-R_f, R_f]²} f(y) • T(c_f + y₁, y₂) u dy` in `DirHDOSHilbertC`. -/
def dirHDBochnerConvVec {R_f : ℕ} (f : TestFnR2) {c_f : ℝ} (_hcf : (R_f : ℝ) < c_f)
    (u : DirHDOSHilbertC m hm lam hlam hMB) : DirHDOSHilbertC m hm lam hlam hMB :=
  ∫ y in Set.Icc (-(R_f : ℝ)) (R_f : ℝ) ×ˢ Set.Icc (-(R_f : ℝ)) (R_f : ℝ),
    if hy : 0 ≤ c_f + y.1 then
      ((f.toFun y : ℝ) : ℂ) • dirHDConeClosedC hMB (((c_f + y.1 : ℝ) : ℂ), (y.2 : ℂ))
        (by simpa [closedEuclidTube2D] using hy) u
    else 0

lemma continuousOn_dirHDBochnerConvIntegrand {R_f : ℕ} (f : TestFnR2) {c_f : ℝ}
    (hcf : (R_f : ℝ) < c_f) (u : DirHDOSHilbertC m hm lam hlam hMB) :
    ContinuousOn (fun y : ℝ × ℝ =>
      if hy : 0 ≤ c_f + y.1 then
        ((f.toFun y : ℝ) : ℂ) • dirHDConeClosedC hMB (((c_f + y.1 : ℝ) : ℂ), (y.2 : ℂ))
          (by simpa [closedEuclidTube2D] using hy) u
      else 0) (Set.Icc (-(R_f : ℝ)) (R_f : ℝ) ×ˢ Set.Icc (-(R_f : ℝ)) (R_f : ℝ)) := by
  let S := Set.Icc (-(R_f : ℝ)) (R_f : ℝ) ×ˢ Set.Icc (-(R_f : ℝ)) (R_f : ℝ)
  have hmem (y : S) : (((c_f + y.1.1 : ℝ) : ℂ), (y.1.2 : ℂ)) ∈ closedEuclidTube2D := by
    have : 0 ≤ c_f + y.1.1 := by linarith [y.2.1.1]
    simpa [closedEuclidTube2D] using this
  let mapS : S → {w : ℂ × ℂ // w ∈ closedEuclidTube2D} :=
    fun y => ⟨(((c_f + y.1.1 : ℝ) : ℂ), (y.1.2 : ℂ)), hmem y⟩
  have hmapS : Continuous mapS := Continuous.subtype_mk
    (((Complex.continuous_ofReal.comp (continuous_const.add (continuous_fst.comp continuous_subtype_val)))).prodMk
      (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_subtype_val))) _
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun y : S => ((f.toFun y.1 : ℝ) : ℂ) •
      dirHDConeClosedC hMB (mapS y).1 (mapS y).2 u) :=
    (Complex.continuous_ofReal.comp (f.continuous.comp continuous_subtype_val)).smul
      ((dirHDConeClosedC_strongContinuous hMB u).comp hmapS)
  exact hc.congr fun y => by
    have hy : 0 ≤ c_f + y.1.1 := by linarith [y.2.1.1]
    change _ = if hy' : 0 ≤ c_f + y.1.1 then _ else 0
    rw [dif_pos hy]

lemma dirHDInfOSBilinFun_sub_left' (P₁ P₂ Q : PosPolyR2) :
    dirHDInfOSBilinFun m hm lam hlam (P₁ - P₂) Q =
      dirHDInfOSBilinFun m hm lam hlam P₁ Q - dirHDInfOSBilinFun m hm lam hlam P₂ Q := by
  rw [sub_eq_add_neg, dirHDInfOSBilinFun_add_left, ← neg_one_smul ℝ P₂,
    dirHDInfOSBilinFun_smul_left]; ring

lemma dirHDInfOSBilinFun_sub_right' (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)
    (P Q₁ Q₂ : PosPolyR2) :
    dirHDInfOSBilinFun m hm lam hlam P (Q₁ - Q₂) =
      dirHDInfOSBilinFun m hm lam hlam P Q₁ - dirHDInfOSBilinFun m hm lam hlam P Q₂ := by
  rw [dirHDInfOSBilinFun_symm hMB, dirHDInfOSBilinFun_sub_left',
    dirHDInfOSBilinFun_symm hMB Q₁ P, dirHDInfOSBilinFun_symm hMB Q₂ P]

lemma dirHDOSMkC_posTestFnFinSum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (g : ι → PosTestFnR2) :
    dirHDOSMkC m hm lam hlam hMB (Finsupp.single [posTestFnFinSum s a g] 1) =
      ∑ i ∈ s, ((a i : ℝ) : ℂ) • dirHDOSMkC m hm lam hlam hMB (Finsupp.single [g i] 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hsq : ‖dirHDOSMkC m hm lam hlam hMB (Finsupp.single [posTestFnFinSum ∅ a g] 1)‖ ^ 2 = 0 := by
      unfold dirHDOSMkC; rw [LinearIsometry.norm_map, dirHDOSMk_norm_sq]
      simp only [dirHDInfOSBilinFun, Finsupp.sum_single_index, zero_mul, one_mul, dirHDInfListSchwinger]
      rw [dirHDInfSchwinger_cast (by simp : (List.map (fun f : PosTestFnR2 => f.fn.reflect1) [posTestFnFinSum ∅ a g] ++
          List.map PosTestFnR2.fn [posTestFnFinSum ∅ a g]).length = 2)
        m hm lam hlam _ (fun _ => (0 : TestFnR2)) (fun i => by fin_cases i <;> ext x <;> simp [posTestFnFinSum])]
      have h0s := dirHDInfSchwinger_abs_le_prod_supNorm hMB (R := 1) (f := fun _ : Fin 2 => (0 : TestFnR2)) (fun _ _ _ => rfl)
      have hsup : (0 : TestFnR2).supNorm = 0 := (TestFnR2.supNorm_eq_zero_iff 0).mpr fun _ => rfl
      simp [hsup] at h0s; exact h0s
    simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt, ← ih]
    set sumFn := posTestFnFinSum (insert j t) a g
    set sumT := posTestFnFinSum t a g
    have hdiff_zero : ‖dirHDOSMkC m hm lam hlam hMB (Finsupp.single [sumFn] 1) -
        (((a j : ℝ) : ℂ) • dirHDOSMkC m hm lam hlam hMB (Finsupp.single [g j] 1) +
          dirHDOSMkC m hm lam hlam hMB (Finsupp.single [sumT] 1))‖ = 0 := by
      have hlin : dirHDOSMkC m hm lam hlam hMB (Finsupp.single [sumFn] 1) -
          (((a j : ℝ) : ℂ) • dirHDOSMkC m hm lam hlam hMB (Finsupp.single [g j] 1) +
            dirHDOSMkC m hm lam hlam hMB (Finsupp.single [sumT] 1)) =
          dirHDOSMkC m hm lam hlam hMB
            (Finsupp.single [sumFn] 1 - (a j • Finsupp.single [g j] 1 + Finsupp.single [sumT] 1)) := by
        unfold dirHDOSMkC
        rw [map_sub, map_add, map_sub, map_add]
        congr 1; congr 1
        rw [LinearMap.map_smul]
        ext
        · change (a j : ℂ).re • _ - (a j : ℂ).im • (0 : _) = _; simp
        · change (a j : ℂ).re • (0 : _) + (a j : ℂ).im • _ = 0; simp
      rw [hlin]; unfold dirHDOSMkC; rw [LinearIsometry.norm_map]
      refine sq_eq_zero_iff.mp ?_
      rw [dirHDOSMk_norm_sq]
      set P : PosPolyR2 := Finsupp.single [sumFn] 1 - (a j • Finsupp.single [g j] 1 + Finsupp.single [sumT] 1)
      have hfn_eq : sumFn.fn = a j • (g j).fn + sumT.fn := by
        ext x; simp [sumFn, sumT, posTestFnFinSum, Finset.sum_insert hjt]
      have hbilin (Q : PosPolyR2) : dirHDInfOSBilinFun m hm lam hlam P Q = 0 := by
        rw [show P = Finsupp.single [sumFn] 1 - (a j • Finsupp.single [g j] 1 + Finsupp.single [sumT] 1) from rfl,
          dirHDInfOSBilinFun_sub_left', dirHDInfOSBilinFun_add_left, dirHDInfOSBilinFun_smul_left]
        have hsum_Q : ∀ l : List PosTestFnR2,
            dirHDInfListSchwinger m hm lam hlam (sumFn.fn.reflect1 :: l.map (·.fn)) =
            a j * dirHDInfListSchwinger m hm lam hlam ((g j).fn.reflect1 :: l.map (·.fn)) +
              dirHDInfListSchwinger m hm lam hlam (sumT.fn.reflect1 :: l.map (·.fn)) := fun l => by
          have hrefl : sumFn.fn.reflect1 = a j • (g j).fn.reflect1 + sumT.fn.reflect1 := by
            ext x; simp [hfn_eq]
          unfold dirHDInfListSchwinger
          set base : Fin (l.length + 1) → TestFnR2 := fun idx =>
            (sumFn.fn.reflect1 :: l.map (·.fn)).get (finCongr (by simp) idx)
          have hcast (h : TestFnR2) :
              dirHDInfSchwinger m hm lam hlam (h :: l.map (·.fn)).length (fun idx => (h :: l.map (·.fn)).get idx) =
              dirHDInfSchwinger m hm lam hlam (l.length + 1) (Function.update base 0 h) :=
            dirHDInfSchwinger_cast (by simp) m hm lam hlam _ _ fun idx => by
              cases idx using Fin.cases with
              | zero => simp [base, finCongr]
              | succ k => simp [base, finCongr, Fin.succ_ne_zero]
          rw [hcast sumFn.fn.reflect1, hcast (g j).fn.reflect1, hcast sumT.fn.reflect1, hrefl,
            dirHDInfSchwinger_update_add hMB, dirHDInfSchwinger_update_smul hMB]
        unfold dirHDInfOSBilinFun
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
        simp only [Finsupp.sum, one_mul, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_eq_zero fun l _ => by have hq := hsum_Q l; rw [hq]; ring
      exact hbilin P
    exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)

lemma riemannSum2D_convVec_eq {R_f R_g : ℕ} (f g : TestFnR2) (hg : g.SupportedIn R_g)
    {c_f c_g : ℝ} (hcf : (R_f : ℝ) < c_f) (hcg : (R_g : ℝ) < c_g) (N : ℕ) :
    riemannSum2D (R_f : ℝ) N (fun y =>
      if hy : 0 ≤ c_f + y.1 then
        ((f.toFun y : ℝ) : ℂ) • dirHDConeClosedC hMB (((c_f + y.1 : ℝ) : ℂ), (y.2 : ℂ))
          (by simpa [closedEuclidTube2D] using hy)
          (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [testFnShiftPos g hg hcg] 1))
      else 0) =
      dirHDOSMkC m hm lam hlam hMB (Finsupp.single [riemannConvPosTestFn f g hg hcf hcg N] 1) := by
  unfold riemannConvPosTestFn; rw [dirHDOSMkC_posTestFnFinSum hMB]
  unfold riemannSum2D; refine Finset.sum_congr rfl fun p _ => ?_
  set hfN := (2 * (R_f : ℝ)) / ((N : ℝ) + 1)
  set yp : ℝ × ℝ := (-(R_f : ℝ) + (p.1 : ℝ) * hfN, -(R_f : ℝ) + (p.2 : ℝ) * hfN)
  have hyp : 0 ≤ c_f + yp.1 := by
    dsimp only [yp, hfN]
    nlinarith [Nat.cast_nonneg (α := ℝ) p.1, div_nonneg (by positivity : (0 : ℝ) ≤ 2 * R_f) (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
  dsimp only; rw [dif_pos hyp, dirHDConeClosedC_real_eq hMB hyp yp.2]
  have hvec : ((dirHDTransferSemigroupC m hm lam hlam hMB).op (c_f + yp.1) hyp ∘L
      (dirHDSpaceUnitaryC m hm lam hlam hMB yp.2).toLinearIsometry.toContinuousLinearMap)
      (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [testFnShiftPos g hg hcg] 1)) =
      dirHDOSMkC m hm lam hlam hMB (Finsupp.single [((testFnShiftPos g hg hcg).translateSpace yp.2).translateTime (c_f + yp.1) hyp] 1) := by
    change HilbertComplexification.complexifyCLM (dirHDTransferCLM m hm lam hlam hMB (c_f + yp.1) hyp)
      (HilbertComplexification.complexifyCLM (dirHDSpaceCLM m hm lam hlam hMB yp.2)
        (HilbertComplexification.ofReal (dirHDOSMk m hm lam hlam hMB (Finsupp.single [testFnShiftPos g hg hcg] 1)))) = _
    rw [HilbertComplexification.complexifyCLM_ofReal, dirHDSpaceCLM_mk,
      HilbertComplexification.complexifyCLM_ofReal, dirHDTransferCLM_mk]
    have hmap : posPolyTimeShift (c_f + yp.1) hyp (posPolySpaceShift yp.2 (Finsupp.single [testFnShiftPos g hg hcg] 1)) =
        Finsupp.single [((testFnShiftPos g hg hcg).translateSpace yp.2).translateTime (c_f + yp.1) hyp] 1 := by
      simp [posPolyTimeShift, posPolySpaceShift]
    rw [hmap]; rfl
  rw [hvec, ← Complex.coe_smul (E := DirHDOSHilbertC m hm lam hlam hMB), smul_smul, ← Complex.ofReal_mul]

end HilbertHelpers

end

end SymmetryPhysics.QFT2D.Phi42D
