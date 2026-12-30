/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldConvergence

/-!
# Individual-Face Master-Field PDE, Free-Group Reduction, Cyclicity, and Subdivision Invariance

Deduces from uniform compact-box `O(1 / N²)` convergence (`LevyMasterFieldConvergence`):
1. **Exact Individual-Face Master-Field PDE (`hasDerivAt_levyMultiWord_coord`,
   `hasDerivAt_levyMasterField_coord`):**
   `∂_{t_c} levyMultiWord W t = planarSplitGen c (levyMultiWord · t) W` with zero `1 / N²` term.
2. **Free-Group Cancellation and Cyclicity (`levyMasterField_cancel_pos_neg`,
   `levyMasterField_cancel_neg_pos`, `levyMasterField_append_comm`):**
   exact invariance under `f · f⁻¹` / `f⁻¹ · f` reduction and cyclic shift of face words.
3. **Exact Face-Subdivision / Area-Additivity Invariance (`levyMasterField_subdivideFace`):**
   subdividing a face of area `A₁ + A₂` into two adjacent faces of areas `A₁, A₂ > 0` leaves
   `levyMasterField` identically unchanged (via `uNHeatKernel_conv` at every finite `N`).
-/

namespace SymmetryPhysics.YangMills2D.LevyMasterField

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.CompactLie SymmetryPhysics.Lie
open SymmetryPhysics.YangMills2D.CompactGroup SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.YangMills2D.UNHeatEquation

noncomputable section

/-! ### 1. Exact Individual-Face Master-Field PDE -/

/-- **Exact Individual-Face Master-Field PDE:**
for every `W : WordConfig r D`, positive face areas `t`, and face `c : Fin r`,
`∂_{t_c} levyMultiWord W t = planarSplitGen c (levyMultiWord · t) W` (with zero `1 / N²` term). -/
theorem hasDerivAt_levyMultiWord_coord {r D : ℕ} (W : WordConfig r D) {t : Fin r → ℝ}
    (ht : ∀ i : Fin r, 0 < t i) (c : Fin r) :
    HasDerivAt (fun a => levyMultiWord W (Function.update t c a))
      (planarSplitGen c (fun W' => levyMultiWord W' t) W) (t c) := by
  let a₀ : ℝ := t c / 2
  let a₁ : ℝ := 3 * t c / 2
  have ha₀ : 0 < a₀ := half_pos (ht c)
  have ha₀₁ : a₀ < a₁ := by dsimp only [a₀, a₁]; linarith [ht c]
  let B : ℝ := max a₁ ((∑ i : Fin r, t i) + 1)
  have hB : 0 < B := lt_of_lt_of_le (by dsimp only [a₁]; linarith [ht c]) (le_max_left _ _)
  have hbox (a : ℝ) (ha : a ∈ Set.Icc a₀ a₁) : ∀ i : Fin r, 0 < Function.update t c a i ∧ Function.update t c a i ≤ B := by
    intro i; by_cases hi : i = c
    · subst hi; simp only [Function.update_self]; exact ⟨lt_of_lt_of_le ha₀ ha.1, ha.2.trans (le_max_left _ _)⟩
    · rw [Function.update_of_ne hi]
      exact ⟨ht i, (Finset.single_le_sum (fun j _ => (ht j).le) (Finset.mem_univ i)).trans
        ((by linarith : (∑ j : Fin r, t j) ≤ (∑ j : Fin r, t j) + 1).trans (le_max_right _ _))⟩
  obtain ⟨C, hC0, hC⟩ := uNMultiWordExpect_levy_rate_box r D hB
  let f : WordConfig r D → ℝ → ℂ := fun W' a => levyMultiWord W' (Function.update t c a)
  let fN : ℕ → WordConfig r D → ℝ → ℂ := fun N W' a => uNMultiWordExpect N W' (Function.update t c a)
  have hunif_f (W' : WordConfig r D) : TendstoUniformlyOn (fun N => fN N W') (f W') atTop (Set.Icc a₀ a₁) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (Real.sqrt (C / ε))
    filter_upwards [Filter.eventually_ge_atTop (max M 1)] with N hN a ha
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNM : M ≤ N := le_trans (le_max_left _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [dist_comm, dist_eq_norm]
    refine (hC (hbox a ha) hN1 W').trans_lt ?_
    have hlt : Real.sqrt (C / ε) < (N : ℝ) := hM.trans_le (by exact_mod_cast hNM)
    have hsq : C / ε < (N : ℝ) ^ 2 := by
      have := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt
      rwa [Real.mul_self_sqrt (div_nonneg hC0 hε.le), ← sq] at this
    exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp hsq |>.trans_eq (mul_comm _ _))
  have hfN_cont (N : ℕ) (hN : 1 ≤ N) (W' : WordConfig r D) : ContinuousOn (fN N W') (Set.Icc a₀ a₁) :=
    fun a ha => by
      have hd := hasDerivAt_uNMultiWordExpect_coord hN W' (fun i => (hbox a ha i).1) c
      simpa only [Function.update_idem, Function.update_self] using hd.continuousAt.continuousWithinAt
  have hf_cont (W' : WordConfig r D) : ContinuousOn (f W') (Set.Icc a₀ a₁) :=
    (hunif_f W').continuousOn (Filter.eventually_atTop.mpr ⟨1, fun N hN => hfN_cont N hN W'⟩).frequently
  let g : ℝ → ℂ := fun a => planarSplitGen c (fun W' => f W' a) W
  let gN : ℕ → ℝ → ℂ := fun N a =>
    planarSplitGen c (fun W' => fN N W' a) W + (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => fN N W' a) W
  have hg_cont : ContinuousOn g (Set.Icc a₀ a₁) := by
    unfold g planarSplitGen
    refine continuousOn_finsetSum Finset.univ fun idx _ => (continuousOn_const.mul (hf_cont W)).add
      (continuousOn_finsetSum Finset.univ fun p _ => continuousOn_finsetSum Finset.univ fun q _ => ?_)
    split_ifs; · exact continuousOn_const.mul (hf_cont _)
    · exact continuousOn_const
  have hgN_cont (N : ℕ) (hN : 1 ≤ N) : ContinuousOn (gN N) (Set.Icc a₀ a₁) := by
    have h1 : ContinuousOn (fun a => planarSplitGen c (fun W' => fN N W' a) W) (Set.Icc a₀ a₁) := by
      unfold planarSplitGen
      refine continuousOn_finsetSum Finset.univ fun idx _ => (continuousOn_const.mul (hfN_cont N hN W)).add
        (continuousOn_finsetSum Finset.univ fun p _ => continuousOn_finsetSum Finset.univ fun q _ => ?_)
      split_ifs; · exact continuousOn_const.mul (hfN_cont N hN _)
      · exact continuousOn_const
    have h2 : ContinuousOn (fun a => nonPlanarMergeOp c (fun W' => fN N W' a) W) (Set.Icc a₀ a₁) := by
      unfold nonPlanarMergeOp
      refine continuousOn_finsetSum Finset.univ fun i _ => continuousOn_finsetSum Finset.univ fun j _ => ?_
      split_ifs
      · refine continuousOn_finsetSum Finset.univ fun p _ => continuousOn_finsetSum Finset.univ fun q _ => ?_
        split_ifs; · exact continuousOn_const.mul (hfN_cont N hN _)
        · exact continuousOn_const
      · exact continuousOn_const
    exact h1.add (continuousOn_const.mul h2)
  let BY : ℝ := (levyBound D B) ^ D
  have hBY : 0 ≤ BY := pow_nonneg (le_trans zero_le_one (one_le_levyBound D hB.le)) D
  have hgn_rate (N : ℕ) (hN : 1 ≤ N) (a : ℝ) (ha : a ∈ Set.Icc a₀ a₁) :
      ‖gN N a - g a‖ ≤ (((D : ℝ) ^ 2 + (D : ℝ)) * (2 * C + BY)) / (N : ℝ) ^ 2 := by
    have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
    have hsub : gN N a - g a = planarSplitGen c (fun W' => fN N W' a - f W' a) W +
        (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => fN N W' a) W := by
      dsimp only [gN, g]; rw [planarSplitGen_sub]; ring
    rw [hsub]
    have h1 : ‖planarSplitGen c (fun W' => fN N W' a - f W' a) W‖ ≤ ((D : ℝ) ^ 2 + (D : ℝ)) * (C / (N : ℝ) ^ 2) :=
      norm_planarSplitGen_le c _ W (by positivity) fun W' => hC (hbox a ha) hN W'
    have hfN_bd (W' : WordConfig r D) : ‖fN N W' a‖ ≤ C + BY := by
      have h1' := hC (hbox a ha) hN W'
      have hf_bd : ‖f W' a‖ ≤ BY := by
        have h := norm_levyMultiWord_le W' hB.le (fun i => ⟨(hbox a ha i).1.le, (hbox a ha i).2⟩) zero_le_one le_rfl
        rwa [one_smul] at h
      have htri : ‖fN N W' a‖ - ‖f W' a‖ ≤ ‖fN N W' a - f W' a‖ := norm_sub_norm_le _ _
      linarith [div_le_self hC0 hNsq]
    have h2 : ‖(1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => fN N W' a) W‖ ≤
        ((D : ℝ) ^ 2 + (D : ℝ)) * (C + BY) / (N : ℝ) ^ 2 := by
      rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ((norm_nonPlanarMergeOp_le c _ W (by positivity) hfN_bd).trans ?_) (by positivity)
      have hD : (D : ℝ) ^ 2 / 2 ≤ (D : ℝ) ^ 2 + (D : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) D]
      exact mul_le_mul_of_nonneg_right hD (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hftc_lim (a : ℝ) (ha : a ∈ Set.Icc a₀ a₁) : f W a - f W a₀ = ∫ x in a₀..a, g x := by
    have hftcN (N : ℕ) (hN : 1 ≤ N) : fN N W a - fN N W a₀ = ∫ x in a₀..a, gN N x := by
      have hsub : Set.uIcc a₀ a ⊆ Set.Icc a₀ a₁ := by
        rw [Set.uIcc_of_le ha.1]; exact Set.Icc_subset_Icc le_rfl ha.2
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => by
          have hx' := hsub hx
          have hd := hasDerivAt_uNMultiWordExpect_coord hN W (fun i => (hbox x hx' i).1) c
          simpa only [Function.update_idem, Function.update_self] using hd)
        ((hgN_cont N hN).mono hsub).intervalIntegrable).symm
    have hlim_lhs : Tendsto (fun N : ℕ => fN N W a - fN N W a₀) atTop (nhds (f W a - f W a₀)) :=
      ((hunif_f W).tendsto_at ha).sub ((hunif_f W).tendsto_at ⟨le_rfl, ha₀₁.le⟩)
    have hlim_rhs : Tendsto (fun N : ℕ => ∫ x in a₀..a, gN N x) atTop (nhds (∫ x in a₀..a, g x)) := by
      have hsub : Set.uIcc a₀ a ⊆ Set.Icc a₀ a₁ := by
        rw [Set.uIcc_of_le ha.1]; exact Set.Icc_subset_Icc le_rfl ha.2
      refine tendsto_of_inv_sq_rate (C := (((D : ℝ) ^ 2 + (D : ℝ)) * (2 * C + BY)) * |a - a₀|) (by positivity) (N₀ := 1) fun N hN => ?_
      rw [← intervalIntegral.integral_sub ((hgN_cont N hN).mono hsub).intervalIntegrable (hg_cont.mono hsub).intervalIntegrable]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a₀) (b := a)
        (C := (((D : ℝ) ^ 2 + (D : ℝ)) * (2 * C + BY)) / (N : ℝ) ^ 2)
        (fun x hx => hgn_rate N hN x (hsub (Set.uIoc_subset_uIcc hx)))
      simpa [div_mul_eq_mul_div] using hbd
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => (hftcN N hN).symm⟩))
  have htc_mem : t c ∈ Set.Ioo a₀ a₁ := ⟨by dsimp only [a₀]; linarith [ht c], by dsimp only [a₁]; linarith [ht c]⟩
  have hint_deriv : HasDerivAt (fun a => ∫ x in a₀..a, g x) (g (t c)) (t c) :=
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.mono (by rw [Set.uIcc_of_le htc_mem.1.le]; exact Set.Icc_subset_Icc le_rfl htc_mem.2.le)).intervalIntegrable
      ((hg_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo (t c) htc_mem)
      (hg_cont.continuousAt (Icc_mem_nhds htc_mem.1 htc_mem.2))
  have hEq : (fun a => f W a) =ᶠ[nhds (t c)] fun a => (∫ x in a₀..a, g x) + f W a₀ :=
    Filter.eventually_of_mem (Icc_mem_nhds htc_mem.1 htc_mem.2) fun a ha => by
      dsimp only; rw [← hftc_lim a ha]; ring
  have hres := (hint_deriv.add_const (f W a₀)).congr_of_eventuallyEq hEq
  have hg_tc : g (t c) = planarSplitGen c (fun W' => levyMultiWord W' t) W := by
    dsimp only [g, f]; simp_rw [Function.update_eq_self]
  exact hres.congr_deriv hg_tc

/-- **Exact Individual-Face PDE for Single-Loop Lévy Master Field `Φ(w; t)`:** -/
theorem hasDerivAt_levyMasterField_coord {r : ℕ} (w : FaceWord r) {t : Fin r → ℝ}
    (ht : ∀ i : Fin r, 0 < t i) (c : Fin r) :
    HasDerivAt (fun a => (levyMasterField w (Function.update t c a) : ℂ))
      (planarSplitGen c (fun W' => levyMultiWord W' t) (singleWordConfig w)) (t c) := by
  have h := hasDerivAt_levyMultiWord_coord (singleWordConfig w) ht c
  have heq : (fun a => levyMultiWord (singleWordConfig w) (Function.update t c a)) =
      fun a => (levyMasterField w (Function.update t c a) : ℂ) := funext fun a => levyMultiWord_singleWordConfig w _
  rwa [heq] at h

/-! ### 2. Free-Group Cancellation, Cyclicity, and Face-Subdivision Area-Invariance -/

private lemma levyMasterField_eq_of_uN_eq {r₁ r₂ : ℕ} (w₁ : FaceWord r₁) (w₂ : FaceWord r₂)
    {t₁ : Fin r₁ → ℝ} (ht₁ : ∀ c, 0 < t₁ c) {t₂ : Fin r₂ → ℝ} (ht₂ : ∀ c, 0 < t₂ c)
    (heq : ∀ N ≥ 1, uNMultiWordExpect N (singleWordConfig w₁) t₁ = uNMultiWordExpect N (singleWordConfig w₂) t₂) :
    levyMasterField w₁ t₁ = levyMasterField w₂ t₂ := by
  have h1 := tendsto_uN_multiLoop_factorization [w₁] ht₁
  have h2 := tendsto_uN_multiLoop_factorization [w₂] ht₂
  have hcfg (r : ℕ) (w : FaceWord r) : configOfList [w] = singleWordConfig w := by
    ext : 1; unfold configOfList singleWordConfig; dsimp only
    by_cases hw : w = [] <;> simp [hw]
  have h1' : Tendsto (fun N => uNMultiWordExpect N (singleWordConfig w₁) t₁) atTop (nhds (levyMasterField w₁ t₁ : ℂ)) := by
    simpa [hcfg] using h1
  have h2' : Tendsto (fun N => uNMultiWordExpect N (singleWordConfig w₂) t₂) atTop (nhds (levyMasterField w₂ t₂ : ℂ)) := by
    simpa [hcfg] using h2
  have hc := tendsto_nhds_unique h1' (h2'.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => (heq N hN).symm⟩))
  exact Complex.ofReal_injective hc

/-- Free-group cancellation `u · f · f⁻¹ · v = u · v` for Lévy's master field. -/
theorem levyMasterField_cancel_pos_neg {r : ℕ} (u v : FaceWord r) (c : Fin r)
    {t : Fin r → ℝ} (ht : ∀ i : Fin r, 0 < t i) :
    levyMasterField (u ++ [(c, true), (c, false)] ++ v) t = levyMasterField (u ++ v) t := by
  refine levyMasterField_eq_of_uN_eq _ _ ht ht fun N hN => ?_
  simp only [uNMultiWordExpect, if_pos ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => congrArg _ ?_)
  rw [uNMultiWord_singleWordConfig hN, uNMultiWord_singleWordConfig hN]
  unfold uNWordTrace; congr 2
  simp only [wordEval_append, wordEval_cons, wordEval_nil, stepEval, ↓reduceIte, Bool.false_eq_true,
    mul_one, mul_inv_cancel]

/-- Free-group cancellation `u · f⁻¹ · f · v = u · v` for Lévy's master field. -/
theorem levyMasterField_cancel_neg_pos {r : ℕ} (u v : FaceWord r) (c : Fin r)
    {t : Fin r → ℝ} (ht : ∀ i : Fin r, 0 < t i) :
    levyMasterField (u ++ [(c, false), (c, true)] ++ v) t = levyMasterField (u ++ v) t := by
  refine levyMasterField_eq_of_uN_eq _ _ ht ht fun N hN => ?_
  simp only [uNMultiWordExpect, if_pos ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => congrArg _ ?_)
  rw [uNMultiWord_singleWordConfig hN, uNMultiWord_singleWordConfig hN]
  unfold uNWordTrace; congr 2
  simp only [wordEval_append, wordEval_cons, wordEval_nil, stepEval, ↓reduceIte, Bool.false_eq_true,
    mul_one, inv_mul_cancel]

/-- Cyclic invariance `Φ(u ++ v; t) = Φ(v ++ u; t)` for Lévy's master field. -/
theorem levyMasterField_append_comm {r : ℕ} (u v : FaceWord r)
    {t : Fin r → ℝ} (ht : ∀ i : Fin r, 0 < t i) :
    levyMasterField (u ++ v) t = levyMasterField (v ++ u) t := by
  refine levyMasterField_eq_of_uN_eq _ _ ht ht fun N hN => ?_
  simp only [uNMultiWordExpect, if_pos ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => congrArg _ ?_)
  rw [uNMultiWord_singleWordConfig hN, uNMultiWord_singleWordConfig hN]
  unfold uNWordTrace; rw [wordEval_append, wordEval_append]
  change (1 / (N : ℂ)) * ((wordEval U u).1 * (wordEval U v).1).trace =
    (1 / (N : ℂ)) * ((wordEval U v).1 * (wordEval U u).1).trace
  rw [Matrix.trace_mul_comm]

/-- Subdivide face `0` of a `(r + 1)`-face word into two adjacent faces `0, 1` of a `(r + 2)`-face
word, replacing `g₀ ↦ g₀ g₁` and `g₀⁻¹ ↦ g₁⁻¹ g₀⁻¹` while shifting faces `c.succ ↦ c.succ.succ`. -/
def subdivideFace0 {r : ℕ} (w : FaceWord (r + 1)) : FaceWord (r + 2) :=
  w.flatMap fun s =>
    Fin.cases
      (if s.2 then [(0, true), (1, true)] else [(1, false), (0, false)])
      (fun i => [(i.succ.succ, s.2)])
      s.1

private lemma integral_uNHeatKernel_conv_mul {N : ℕ} (hN : 1 ≤ N) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    {g : CompactU N → ℂ} (hg : Continuous g) :
    ∫ X₁ : CompactU N, ∫ X₀ : CompactU N, uNHeatKernel N A₁ X₀ * (uNHeatKernel N A₂ X₁ * g (X₀ * X₁))
        ∂(uNHaarMeasure N) ∂(uNHaarMeasure N) =
      ∫ W : CompactU N, uNHeatKernel N (A₁ + A₂) W * g W ∂(uNHaarMeasure N) := by
  have : NeZero N := ⟨by omega⟩
  have hinner (X₁ : CompactU N) :
      ∫ X₀ : CompactU N, uNHeatKernel N A₁ X₀ * (uNHeatKernel N A₂ X₁ * g (X₀ * X₁)) ∂(uNHaarMeasure N) =
      ∫ W : CompactU N, (uNHeatKernel N A₁ (W * X₁⁻¹) * uNHeatKernel N A₂ X₁) * g W ∂(uNHaarMeasure N) := by
    rw [← integral_mul_right_eq_self (fun X₀ : CompactU N =>
      uNHeatKernel N A₁ X₀ * (uNHeatKernel N A₂ X₁ * g (X₀ * X₁))) X₁⁻¹]
    exact integral_congr_ae (Filter.Eventually.of_forall fun W => by
      dsimp only; rw [mul_assoc, inv_mul_cancel, mul_one]; ring)
  simp_rw [hinner]
  have hc : Continuous fun p : CompactU N × CompactU N =>
      (uNHeatKernel N A₁ (p.2 * p.1⁻¹) * uNHeatKernel N A₂ p.1) * g p.2 :=
    (((continuous_uNHeatKernel hN hA₁).comp (continuous_snd.mul continuous_fst.inv)).mul
      ((continuous_uNHeatKernel hN hA₂).comp continuous_fst)).mul (hg.comp continuous_snd)
  rw [integral_integral_swap (μ := uNHaarMeasure N) (ν := uNHaarMeasure N)
    (f := fun X₁ W => (uNHeatKernel N A₁ (W * X₁⁻¹) * uNHeatKernel N A₂ X₁) * g W)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  dsimp only; rw [integral_mul_const, uNHeatKernel_conv hN hA₁ hA₂ W]

private lemma integral_uNProd_subdivide {N : ℕ} (hN : 1 ≤ N) {r : ℕ} {A₁ A₂ : ℝ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) {F : CompactU N → (Fin r → CompactU N) → ℂ}
    (hF : Continuous fun p : CompactU N × (Fin r → CompactU N) => F p.1 p.2) :
    ∫ U : Fin (r + 2) → CompactU N,
        uNHeatKernel N A₁ (U 0) * (uNHeatKernel N A₂ (U 1) * F (U 0 * U 1) (fun i => U i.succ.succ))
        ∂(uNProductMeasure N (r + 2)) =
      ∫ U : Fin (r + 1) → CompactU N,
        uNHeatKernel N (A₁ + A₂) (U 0) * F (U 0) (fun i => U i.succ)
        ∂(uNProductMeasure N (r + 1)) := by
  have : NeZero N := ⟨by omega⟩
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) => CompactU N) 0
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => CompactU N) 0
  have hmp1 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (r + 2) => uNHaarMeasure N) 0
  have hmp2 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => uNHaarMeasure N) 0
  have hrhs : ∫ U : Fin (r + 1) → CompactU N,
        uNHeatKernel N (A₁ + A₂) (U 0) * F (U 0) (fun i => U i.succ) ∂(uNProductMeasure N (r + 1)) =
      ∫ V : Fin r → CompactU N, (∫ W : CompactU N, uNHeatKernel N (A₁ + A₂) W * F W V ∂(uNHaarMeasure N))
        ∂(uNProductMeasure N r) := by
    have hint : Integrable (fun p : CompactU N × (Fin r → CompactU N) =>
        uNHeatKernel N (A₁ + A₂) p.1 * F p.1 p.2) ((uNHaarMeasure N).prod (uNProductMeasure N r)) :=
      (((continuous_uNHeatKernel hN (add_pos hA₁ hA₂)).comp continuous_fst).mul hF).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : ∫ U : Fin (r + 1) → CompactU N,
          uNHeatKernel N (A₁ + A₂) (U 0) * F (U 0) (fun i => U i.succ) ∂(uNProductMeasure N (r + 1)) =
        ∫ U : Fin (r + 1) → CompactU N, (fun p : CompactU N × (Fin r → CompactU N) =>
          uNHeatKernel N (A₁ + A₂) p.1 * F p.1 p.2) (e2 U) ∂(uNProductMeasure N (r + 1)) := rfl
    rw [h1, uNProductMeasure, hmp2.integral_comp' (g := fun p => uNHeatKernel N (A₁ + A₂) p.1 * F p.1 p.2),
      ← uNProductMeasure, integral_prod_symm _ hint]
  have hlhs : ∫ U : Fin (r + 2) → CompactU N,
        uNHeatKernel N A₁ (U 0) * (uNHeatKernel N A₂ (U 1) * F (U 0 * U 1) (fun i => U i.succ.succ))
        ∂(uNProductMeasure N (r + 2)) =
      ∫ V : Fin r → CompactU N, (∫ W : CompactU N, uNHeatKernel N (A₁ + A₂) W * F W V ∂(uNHaarMeasure N))
        ∂(uNProductMeasure N r) := by
    have h1 : ∫ U : Fin (r + 2) → CompactU N,
          uNHeatKernel N A₁ (U 0) * (uNHeatKernel N A₂ (U 1) * F (U 0 * U 1) (fun i => U i.succ.succ))
          ∂(uNProductMeasure N (r + 2)) =
        ∫ U : Fin (r + 2) → CompactU N, (fun p : CompactU N × (Fin (r + 1) → CompactU N) =>
          uNHeatKernel N A₁ p.1 * (uNHeatKernel N A₂ (e2 p.2).1 * F (p.1 * (e2 p.2).1) (e2 p.2).2))
          (e1 U) ∂(uNProductMeasure N (r + 2)) := rfl
    have hc_outer : Continuous fun p : CompactU N × (Fin (r + 1) → CompactU N) =>
        uNHeatKernel N A₁ p.1 * (uNHeatKernel N A₂ (e2 p.2).1 * F (p.1 * (e2 p.2).1) (e2 p.2).2) := by
      have he2_1 : Continuous fun y : Fin (r + 1) → CompactU N => (e2 y).1 := continuous_apply 0
      have he2_2 : Continuous fun y : Fin (r + 1) → CompactU N => (e2 y).2 :=
        continuous_pi fun i => continuous_apply i.succ
      exact ((continuous_uNHeatKernel hN hA₁).comp continuous_fst).mul
        (((continuous_uNHeatKernel hN hA₂).comp (he2_1.comp continuous_snd)).mul
          (hF.comp ((continuous_fst.mul (he2_1.comp continuous_snd)).prodMk (he2_2.comp continuous_snd))))
    rw [h1, uNProductMeasure, hmp1.integral_comp' (g := fun p =>
        uNHeatKernel N A₁ p.1 * (uNHeatKernel N A₂ (e2 p.2).1 * F (p.1 * (e2 p.2).1) (e2 p.2).2)),
      integral_prod_symm _ (hc_outer.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hmp2.integral_comp' (g := fun q : CompactU N × (Fin r → CompactU N) =>
        ∫ X₀ : CompactU N, uNHeatKernel N A₁ X₀ * (uNHeatKernel N A₂ q.1 * F (X₀ * q.1) q.2) ∂(uNHaarMeasure N))]
    have hc_swap : Continuous fun p : (CompactU N × (Fin r → CompactU N)) × CompactU N =>
        uNHeatKernel N A₁ p.2 * (uNHeatKernel N A₂ p.1.1 * F (p.2 * p.1.1) p.1.2) :=
      ((continuous_uNHeatKernel hN hA₁).comp continuous_snd).mul
        (((continuous_uNHeatKernel hN hA₂).comp (continuous_fst.comp continuous_fst)).mul
          (hF.comp ((continuous_snd.mul (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst))))
    have hint_q : Integrable (fun q : CompactU N × (Fin r → CompactU N) =>
        ∫ X₀ : CompactU N, uNHeatKernel N A₁ X₀ * (uNHeatKernel N A₂ q.1 * F (X₀ * q.1) q.2) ∂(uNHaarMeasure N))
        ((uNHaarMeasure N).prod (uNProductMeasure N r)) :=
      (hc_swap.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_left
    rw [← uNProductMeasure, integral_prod_symm _ hint_q]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    exact integral_uNHeatKernel_conv_mul hN hA₁ hA₂ (g := fun W => F W V)
      (hF.comp (continuous_id.prodMk continuous_const))
  exact hlhs.trans hrhs.symm

/-- **Exact Face-Subdivision / Area-Additivity Invariance of Lévy's Master Field:**
subdividing face `0` of area `A₁ + A₂` into two adjacent faces of areas `A₁, A₂ > 0` leaves
`levyMasterField` identically unchanged (proved via `uNHeatKernel_conv` at every finite `N`). -/
theorem levyMasterField_subdivideFace {r : ℕ} (w : FaceWord (r + 1)) {A₁ A₂ : ℝ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) {t : Fin r → ℝ} (ht : ∀ i : Fin r, 0 < t i) :
    levyMasterField (subdivideFace0 w) (Fin.cons A₁ (Fin.cons A₂ t) : Fin (r + 2) → ℝ) =
      levyMasterField w (Fin.cons (A₁ + A₂) t : Fin (r + 1) → ℝ) := by
  have ht1 : ∀ c : Fin (r + 2), 0 < (Fin.cons A₁ (Fin.cons A₂ t) : Fin (r + 2) → ℝ) c := fun c =>
    Fin.cases hA₁ (fun c' => Fin.cases hA₂ ht c') c
  have ht2 : ∀ c : Fin (r + 1), 0 < (Fin.cons (A₁ + A₂) t : Fin (r + 1) → ℝ) c := fun c =>
    Fin.cases (add_pos hA₁ hA₂) ht c
  refine levyMasterField_eq_of_uN_eq _ _ ht1 ht2 fun N hN => ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hA1N : 0 < A₁ / (N : ℝ) := div_pos hA₁ hNpos
  have hA2N : 0 < A₂ / (N : ℝ) := div_pos hA₂ hNpos
  simp only [uNMultiWordExpect, if_pos ht1, if_pos ht2]
  have heval_sub (X₀ X₁ : CompactU N) (V : Fin r → CompactU N) :
      wordEval (Fin.cons X₀ (Fin.cons X₁ V) : Fin (r + 2) → CompactU N) (subdivideFace0 w) =
        wordEval (Fin.cons (X₀ * X₁) V : Fin (r + 1) → CompactU N) w := by
    induction w with
    | nil => rfl
    | cons s w ih =>
      rcases s with ⟨c, b⟩
      simp only [subdivideFace0, List.flatMap_cons, wordEval_append, wordEval_cons]
      rw [← subdivideFace0, ih]; congr 1
      refine Fin.cases ?_ (fun i => by simp [stepEval]) c
      cases b
      · simp [stepEval, mul_inv_rev]
      · simp [stepEval]
  have htr_sub (X₀ X₁ : CompactU N) (V : Fin r → CompactU N) :
      uNMultiWord N (singleWordConfig (subdivideFace0 w)) (Fin.cons X₀ (Fin.cons X₁ V) : Fin (r + 2) → CompactU N) =
        uNMultiWord N (singleWordConfig w) (Fin.cons (X₀ * X₁) V : Fin (r + 1) → CompactU N) := by
    rw [uNMultiWord_singleWordConfig hN, uNMultiWord_singleWordConfig hN]
    unfold uNWordTrace; rw [heval_sub]
  let F (W : CompactU N) (V : Fin r → CompactU N) : ℂ :=
    (∏ i : Fin r, uNHeatKernel N (t i / (N : ℝ)) (V i)) *
      uNMultiWord N (singleWordConfig w) (Fin.cons W V : Fin (r + 1) → CompactU N)
  have hF_cont : Continuous fun p : CompactU N × (Fin r → CompactU N) => F p.1 p.2 := by
    have hcons : Continuous fun p : CompactU N × (Fin r → CompactU N) => (Fin.cons p.1 p.2 : Fin (r + 1) → CompactU N) :=
      continuous_pi fun c => Fin.cases continuous_fst
        (fun i => (continuous_apply i).comp continuous_snd) c
    exact (continuous_finsetProd _ fun i _ =>
      (continuous_uNHeatKernel hN (div_pos (ht i) hNpos)).comp ((continuous_apply i).comp continuous_snd)).mul
      ((continuous_uNMultiWord (singleWordConfig w)).comp hcons)
  have hL : ∫ U : Fin (r + 2) → CompactU N,
        (∏ c : Fin (r + 2), uNHeatKernel N ((Fin.cons A₁ (Fin.cons A₂ t) : Fin (r + 2) → ℝ) c / (N : ℝ)) (U c)) *
          uNMultiWord N (singleWordConfig (subdivideFace0 w)) U ∂(uNProductMeasure N (r + 2)) =
      ∫ U : Fin (r + 2) → CompactU N,
        uNHeatKernel N (A₁ / (N : ℝ)) (U 0) * (uNHeatKernel N (A₂ / (N : ℝ)) (U 1) * F (U 0 * U 1) (fun i => U i.succ.succ))
        ∂(uNProductMeasure N (r + 2)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by
      have hU : U = Fin.cons (U 0) (Fin.cons (U 1) (fun i : Fin r => U i.succ.succ)) := funext fun c =>
        Fin.cases rfl (fun c' => Fin.cases rfl (fun _ => rfl) c') c
      dsimp only [F]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      conv_lhs => rw [hU]
      rw [htr_sub]; simp [Fin.cons_zero, Fin.cons_succ, mul_assoc])
  have hR : ∫ U : Fin (r + 1) → CompactU N,
        (∏ c : Fin (r + 1), uNHeatKernel N ((Fin.cons (A₁ + A₂) t : Fin (r + 1) → ℝ) c / (N : ℝ)) (U c)) *
          uNMultiWord N (singleWordConfig w) U ∂(uNProductMeasure N (r + 1)) =
      ∫ U : Fin (r + 1) → CompactU N,
        uNHeatKernel N ((A₁ + A₂) / (N : ℝ)) (U 0) * F (U 0) (fun i => U i.succ)
        ∂(uNProductMeasure N (r + 1)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by
      have hU : U = Fin.cons (U 0) (fun i : Fin r => U i.succ) := funext fun c =>
        Fin.cases rfl (fun _ => rfl) c
      dsimp only [F]
      rw [Fin.prod_univ_succ]
      conv_lhs => rw [hU]
      simp [Fin.cons_zero, Fin.cons_succ, mul_assoc])
  have hsub := integral_uNProd_subdivide hN hA1N hA2N hF_cont
  rw [← add_div] at hsub
  exact hL.trans (hsub.trans hR.symm)

end
end SymmetryPhysics.YangMills2D.LevyMasterField
