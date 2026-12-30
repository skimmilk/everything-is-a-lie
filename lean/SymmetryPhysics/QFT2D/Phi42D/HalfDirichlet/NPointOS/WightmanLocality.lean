/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.WightmanLocalityPointwise

/-!
# Unconditional `n`-Point Adjacent Spacelike Locality

Combines `bhwExtend2D_adjacent_swap_eq`, `dirHDTemperedWightman_reg_eq_tube`, and dominated
convergence for `DirHDTemperedNPointData` to prove unconditionally for ALL `k : ℕ`, `j : Fin k`,
`m > 0`, `lam ≥ 0`, and arbitrary `f : Fin (k + 1) → TestFnR2`:

**Theorem (`phi4R2HDWightman_adjacent_spacelike_locality`):**
whenever `f j.castSucc` and `f j.succ` are spacelike separated (with NO support restrictions on
any of the other `k - 1` test functions!),
`phi4R2HDWightman hm hlam (k + 1) (f ∘ Equiv.swap j.castSucc j.succ) = phi4R2HDWightman hm hlam (k + 1) f`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

section WightmanLocality

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- Dominated convergence for regularized momentum-space Wightman integrals along any sequence
`w₀ n ∈ ClosedForwardTube2D k` converging to `w_lim`. -/
theorem tendsto_reg_wightman_to {k : ℕ} (D : DirHDTemperedNPointData k)
    {w₀ : ℕ → Fin k → ℂ × ℂ} (hw₀_mem : ∀ n, w₀ n ∈ ClosedForwardTube2D k)
    {w_lim : Fin k → ℂ × ℂ} (hw₀_lim : Tendsto w₀ atTop (𝓝 w_lim))
    (f : Fin (k + 1) → TestFnR2) :
    Tendsto (fun n : ℕ => ∫ p : Fin k → ℂ,
        D.ρ p * (∏ l : Fin k, coneExpKernel (w₀ n l) (p l)) *
          nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) f p ∂D.ν)
      atTop (𝓝 (∫ p : Fin k → ℂ,
        D.ρ p * (∏ l : Fin k, coneExpKernel (w_lim l) (p l)) *
          nPointShiftedWeightedMinkFourier D.derivOrder w_lim f p ∂D.ν)) := by
  have hM : ∀ α : TubePolyIdx k D.derivOrder, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖tubePolyCoeff (w₀ n) α‖ ≤ M := fun α => by
    have ht : Tendsto (fun n => ‖tubePolyCoeff (w₀ n) α‖) atTop (𝓝 ‖tubePolyCoeff w_lim α‖) :=
      ((continuous_tubePolyCoeff α).norm.tendsto _).comp hw₀_lim
    obtain ⟨M, hM⟩ := ht.bddAbove_range
    exact ⟨max M 0, le_max_right _ _, fun n => (hM ⟨n, rfl⟩).trans (le_max_left _ _)⟩
  choose M hM_nn hM_le using hM
  let B : (Fin k → ℂ) → ℝ := fun p =>
    ∑ α : TubePolyIdx k D.derivOrder, M α *
      ‖D.ρ p * nPointMinkFourier (fun i => (f i).mulMonomial (tubeExpA α i) (tubeExpB α i)) p‖
  have hB_int : Integrable B D.ν :=
    integrable_finsetSum Finset.univ fun α _ =>
      (D.integrable_nPointMinkFourier _).norm.const_mul (M α)
  refine tendsto_integral_of_dominated_convergence (bound := B)
    (fun n => (D.ρ_meas.mul (continuous_finsetProd Finset.univ
      (f := fun l (p : Fin k → ℂ) => coneExpKernel (w₀ n l) (p l)) fun l _ => by
        unfold coneExpKernel; fun_prop).aestronglyMeasurable).mul
      (continuous_nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) f).aestronglyMeasurable)
    hB_int
    (fun n => D.coneSupp.mono fun p hp => by
      have hker : ‖∏ l : Fin k, coneExpKernel (w₀ n l) (p l)‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun l _ =>
          coneExpKernel_norm_le_one (hw₀_mem n l) (hp l)
      have hsum : ‖D.ρ p * nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) f p‖ ≤ B p := by
        rw [nPointShiftedWeightedMinkFourier_eq_sum, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        rw [show D.ρ p * (tubePolyCoeff (w₀ n) α *
            nPointMinkFourier (fun i => (f i).mulMonomial (tubeExpA α i) (tubeExpB α i)) p) =
            tubePolyCoeff (w₀ n) α * (D.ρ p *
              nPointMinkFourier (fun i => (f i).mulMonomial (tubeExpA α i) (tubeExpB α i)) p) by ring,
          norm_mul]
        exact mul_le_mul_of_nonneg_right (hM_le α n) (norm_nonneg _)
      calc ‖D.ρ p * (∏ l : Fin k, coneExpKernel (w₀ n l) (p l)) *
            nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) f p‖
          = ‖D.ρ p * nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) f p‖ *
            ‖∏ l : Fin k, coneExpKernel (w₀ n l) (p l)‖ := by rw [norm_mul, norm_mul, norm_mul]; ring
        _ ≤ ‖D.ρ p * nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) f p‖ :=
            mul_le_of_le_one_right (norm_nonneg _) hker
        _ ≤ B p := hsum)
    (ae_of_all _ fun p => by
      have hprod : Tendsto (fun n : ℕ => ∏ l : Fin k, coneExpKernel (w₀ n l) (p l))
          atTop (𝓝 (∏ l : Fin k, coneExpKernel (w_lim l) (p l))) :=
        tendsto_finsetProd Finset.univ fun l _ =>
          ((by unfold coneExpKernel; fun_prop : Continuous fun w : ℂ × ℂ => coneExpKernel w (p l)).tendsto
            (w_lim l)).comp ((tendsto_pi_nhds.mp hw₀_lim) l)
      have hsh : Tendsto (fun n : ℕ => nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) f p)
          atTop (𝓝 (nPointShiftedWeightedMinkFourier D.derivOrder w_lim f p)) := by
        simp_rw [nPointShiftedWeightedMinkFourier_eq_sum]
        exact tendsto_finsetSum Finset.univ fun α _ =>
          (((continuous_tubePolyCoeff α).tendsto w_lim).comp hw₀_lim).mul tendsto_const_nhds
      exact (tendsto_const_nhds.mul hprod).mul hsh)

/-- **Unconditional `n`-Point Adjacent Spacelike Locality:**
for EVERY `k : ℕ`, `j : Fin k`, `m > 0`, `lam ≥ 0`, and EVERY `f : Fin (k + 1) → TestFnR2` whose
`j`-th and `(j + 1)`-th test functions are spacelike separated (with NO support restrictions on the
other `k - 1` slots), swapping slots `j.castSucc` and `j.succ` leaves `phi4R2HDWightman hm hlam (k + 1)`
strictly invariant. -/
theorem phi4R2HDWightman_adjacent_spacelike_locality {k : ℕ}
    (j : Fin k) (f : Fin (k + 1) → TestFnR2)
    (hsep : ∀ x ∈ tsupport (f j.castSucc).toFun, ∀ y ∈ tsupport (f j.succ).toFun,
      (x.1 - y.1) ^ 2 < (x.2 - y.2) ^ 2) :
    phi4R2HDWightman hm hlam (k + 1) (f ∘ Equiv.swap j.castSucc j.succ) =
      phi4R2HDWightman hm hlam (k + 1) f := by
  let R_rep := unconditionalDirHDNPointOSLaplaceRep hm hlam k
  let D := R_rep.data
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap j.castSucc j.succ
  let W := uncondTube hm hlam k
  have hW_diff := uncondTube_differentiableOn hm hlam k
  have hW_so2 := uncondTube_so2_invariant hm hlam k
  have hBHW_diff := bhwExtend2D_differentiableOn hW_diff hW_so2
  -- Helper: evaluate the momentum-space integral at `w_lim(δ)` (with `0` in slot `j` and `δ` in slots `l ≠ j`)
  -- as the position-space integral against `bhwExtend2D W`!
  have heval_δ (δ : ℝ) (hδ : 0 < δ) (g : Fin (k + 1) → TestFnR2)
      (hg_sep : ∀ x ∈ tsupport (g j.castSucc).toFun, ∀ y ∈ tsupport (g j.succ).toFun,
        (x.1 - y.1) ^ 2 < (x.2 - y.2) ^ 2) :
      let w_δ : Fin k → ℂ × ℂ := fun l => if l = j then (0, 0) else (((δ : ℝ) : ℂ), 0)
      (∫ p : Fin k → ℂ, D.ρ p * (∏ l : Fin k, coneExpKernel (w_δ l) (p l)) *
          nPointShiftedWeightedMinkFourier D.derivOrder w_δ g p ∂D.ν) =
        ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (x i) : ℂ)) *
          bhwExtend2D W (fun l => w_δ l +
            (I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ),
              (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ))) := by
    intro w_δ
    let S : Set (Fin (k + 1) → ℝ × ℝ) := Set.univ.pi fun i => tsupport (g i).toFun
    have hS_comp : IsCompact S := isCompact_univ_pi fun i => (g i).hasCompactSupport
    let Φ : (Fin (k + 1) → ℝ × ℝ) × ℝ → (Fin k → ℂ × ℂ) := fun q l =>
      (if l = j then (((q.2 : ℝ) : ℂ), 0) else (((δ : ℝ) : ℂ), 0)) +
      (I * (((q.1 l.succ).1 - (q.1 l.castSucc).1 : ℝ) : ℂ),
        (((q.1 l.succ).2 - (q.1 l.castSucc).2 : ℝ) : ℂ))
    have hΦ_cont : Continuous Φ := continuous_pi fun l => by
      dsimp only [Φ]; split_ifs <;> fun_prop
    have hU_open : IsOpen (Φ ⁻¹' ExtendedTube2D k) := (isOpen_extendedTube2D k).preimage hΦ_cont
    have hS0 : S ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ Φ ⁻¹' ExtendedTube2D k := by
      rintro ⟨x, ε⟩ ⟨hx, hε0⟩
      rw [Set.mem_singleton_iff] at hε0; subst hε0
      have hsp_x : |(x j.succ).1 - (x j.castSucc).1| < |(x j.succ).2 - (x j.castSucc).2| := by
        have hsq := hg_sep (x j.castSucc) (hx j.castSucc (Set.mem_univ _)) (x j.succ) (hx j.succ (Set.mem_univ _))
        have heq1 : ((x j.succ).1 - (x j.castSucc).1) ^ 2 = ((x j.castSucc).1 - (x j.succ).1) ^ 2 := by ring
        have heq2 : ((x j.succ).2 - (x j.castSucc).2) ^ 2 = ((x j.castSucc).2 - (x j.succ).2) ^ 2 := by ring
        rw [← sq_lt_sq, heq1, heq2]; exact hsq
      refine (spacelike_mem_extendedTube2D_pair j hsp_x (by simp [Φ]) fun l hl => ?_).1
      dsimp only [Φ]; rw [if_neg hl]
      change |((0 : ℂ) + (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ)).im| <
        (((δ : ℝ) : ℂ) + I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ)).re
      simp [hδ]
    obtain ⟨U, V, _, hV_op, hSU, h0V, hUV⟩ := generalized_tube_lemma hS_comp isCompact_singleton hU_open hS0
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_op 0 (h0V (Set.mem_singleton 0))
    let ε₀ : ℝ := r / 2
    have hε₀ : 0 < ε₀ := half_pos hr
    have hSε : S ×ˢ Set.Icc 0 ε₀ ⊆ Φ ⁻¹' ExtendedTube2D k := fun ⟨x, ε⟩ ⟨hx, hε⟩ =>
      hUV ⟨hSU hx, hball (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε.1]
        have hle : ε ≤ ε₀ := hε.2; dsimp only [ε₀] at hle; linarith)⟩
    have hBHW_cont : ContinuousOn (fun q : (Fin (k + 1) → ℝ × ℝ) × ℝ => bhwExtend2D W (Φ q))
        (S ×ˢ Set.Icc 0 ε₀) := hBHW_diff.continuousOn.comp hΦ_cont.continuousOn fun q hq => hSε hq
    obtain ⟨M, hM⟩ := (hS_comp.prod isCompact_Icc).exists_bound_of_continuousOn hBHW_cont
    let M' : ℝ := max M 0
    obtain ⟨N, hN⟩ := exists_nat_gt ε₀⁻¹
    let εSeq (n : ℕ) : ℝ := 1 / (((n + N : ℕ) : ℝ) + 1)
    have hε_pos (n : ℕ) : 0 < εSeq n := by dsimp only [εSeq]; positivity
    have hε_le (n : ℕ) : εSeq n ≤ ε₀ := by
      have hpos : 0 < ((n + N : ℕ) : ℝ) + 1 := by positivity
      dsimp only [εSeq]; rw [div_le_iff₀ hpos, mul_comm, ← div_le_iff₀ hε₀, one_div]
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    let wSeq (n : ℕ) : Fin k → ℂ × ℂ := fun l => if l = j then (((εSeq n : ℝ) : ℂ), 0) else (((δ : ℝ) : ℂ), 0)
    have hw_open (n : ℕ) : wSeq n ∈ ForwardTube2D k := fun l => by
      dsimp only [wSeq]; split_ifs
      · change |(0 : ℂ).im| < ((εSeq n : ℝ) : ℂ).re; simpa using hε_pos n
      · change |(0 : ℂ).im| < ((δ : ℝ) : ℂ).re; simpa using hδ
    have hw_lim : Tendsto wSeq atTop (𝓝 w_δ) := tendsto_pi_nhds.mpr fun l => by
      dsimp only [wSeq, w_δ]; split_ifs
      · have h0 : Tendsto εSeq atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N)
        exact ((Complex.continuous_ofReal.tendsto 0).comp h0).prodMk_nhds tendsto_const_nhds |>.congr fun _ => rfl
      · exact tendsto_const_nhds
    have hLHS := tendsto_reg_wightman_to D (fun n => forwardTube2D_subset_closed k (hw_open n)) hw_lim g
    have hrew (n : ℕ) :
        (∫ p : Fin k → ℂ, D.ρ p * (∏ l : Fin k, coneExpKernel (wSeq n l) (p l)) *
            nPointShiftedWeightedMinkFourier D.derivOrder (wSeq n) g p ∂D.ν) =
        ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (x i) : ℂ)) *
          bhwExtend2D W (Φ (x, εSeq n)) := by
      rw [dirHDTemperedWightman_reg_eq_tube D (hw_open n) g]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only; congr 1
      have htube_x : Φ (x, εSeq n) ∈ ForwardTube2D k := fun l => by
        dsimp only [Φ]; split_ifs
        · change |((0 : ℂ) + (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ)).im| <
            (((εSeq n : ℝ) : ℂ) + I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ)).re
          simp [hε_pos n]
        · change |((0 : ℂ) + (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ)).im| <
            (((δ : ℝ) : ℂ) + I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ)).re
          simp [hδ]
      rw [bhwExtend2D_eq_on_tube hW_diff hW_so2 htube_x]
      exact unconditionalDirHDNPointOSLaplaceRep_tube_eq hm hlam k htube_x
    have hbd_int : Integrable (fun x : Fin (k + 1) → ℝ × ℝ => (∏ i : Fin (k + 1), |(g i).toFun (x i)|) * M') volume :=
      (Integrable.fintype_prod fun i =>
        ((g i).continuous.abs).integrable_of_hasCompactSupport ((g i).hasCompactSupport.comp_left abs_zero)).mul_const M'
    have hRHS : Tendsto (fun n : ℕ => ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (x i) : ℂ)) *
          bhwExtend2D W (Φ (x, εSeq n)))
        atTop (𝓝 (∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (x i) : ℂ)) *
          bhwExtend2D W (fun l => w_δ l +
            (I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ), (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ))))) := by
      refine tendsto_integral_of_dominated_convergence (bound := fun x => (∏ i : Fin (k + 1), |(g i).toFun (x i)|) * M')
        (fun n => by
          have htube_x (x : Fin (k + 1) → ℝ × ℝ) : Φ (x, εSeq n) ∈ ForwardTube2D k := fun l => by
            dsimp only [Φ]; split_ifs
            · change |((0 : ℂ) + (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ)).im| <
                (((εSeq n : ℝ) : ℂ) + I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ)).re
              simp [hε_pos n]
            · change |((0 : ℂ) + (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ)).im| <
                (((δ : ℝ) : ℂ) + I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ)).re
              simp [hδ]
          have hcont : Continuous (fun x : Fin (k + 1) → ℝ × ℝ =>
              (∏ i : Fin (k + 1), ((g i).toFun (x i) : ℂ)) * W (Φ (x, εSeq n))) :=
            (continuous_finsetProd Finset.univ fun i _ =>
              Complex.continuous_ofReal.comp ((g i).continuous.comp (continuous_apply i))).mul
            (hW_diff.continuousOn.comp_continuous (hΦ_cont.comp (continuous_id.prodMk continuous_const)) htube_x)
          exact hcont.aestronglyMeasurable.congr (ae_of_all _ fun x => by
            dsimp only; rw [bhwExtend2D_eq_on_tube hW_diff hW_so2 (htube_x x)]))
        hbd_int
        (fun n => ae_of_all _ fun x => by
          by_cases hx : x ∈ S
          · rw [norm_mul, norm_prod]
            have hpn : (∏ i : Fin (k + 1), ‖((g i).toFun (x i) : ℂ)‖) = ∏ i : Fin (k + 1), |(g i).toFun (x i)| :=
              Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]
            rw [hpn]
            exact mul_le_mul_of_nonneg_left
              ((hM (x, εSeq n) ⟨hx, (hε_pos n).le, hε_le n⟩).trans (le_max_left _ _))
              (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          · have : ∃ i, x i ∉ tsupport (g i).toFun := by
              by_contra hall; push Not at hall; exact hx fun i _ => hall i
            rcases this with ⟨i, hi⟩
            have h0c : (∏ r : Fin (k + 1), ((g r).toFun (x r) : ℂ)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by rw [image_eq_zero_of_notMem_tsupport hi, Complex.ofReal_zero])
            have h0r : (∏ r : Fin (k + 1), |(g r).toFun (x r)|) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by rw [image_eq_zero_of_notMem_tsupport hi, abs_zero])
            rw [h0c, h0r]; simp)
        (ae_of_all _ fun x => by
          by_cases hx : x ∈ S
          · have h0_eq : Φ (x, 0) = fun l => w_δ l +
                (I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ),
                  (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ)) := by
              funext l; dsimp only [Φ, w_δ]; split_ifs <;> simp
            have hεt : Tendsto εSeq atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N)
            have hpt : Tendsto (fun n : ℕ => bhwExtend2D W (Φ (x, εSeq n))) atTop (𝓝 (bhwExtend2D W (Φ (x, 0)))) :=
              (hBHW_cont.continuousWithinAt ⟨hx, le_rfl, hε₀.le⟩).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                  (tendsto_const_nhds.prodMk_nhds hεt)
                  (Eventually.of_forall fun n => ⟨hx, (hε_pos n).le, hε_le n⟩))
            rw [h0_eq] at hpt; exact tendsto_const_nhds.mul hpt
          · have : ∃ i, x i ∉ tsupport (g i).toFun := by
              by_contra hall; push Not at hall; exact hx fun i _ => hall i
            rcases this with ⟨i, hi⟩
            have h0c : (∏ r : Fin (k + 1), ((g r).toFun (x r) : ℂ)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by rw [image_eq_zero_of_notMem_tsupport hi, Complex.ofReal_zero])
            simp [h0c])
    exact tendsto_nhds_unique (hLHS.congr hrew) hRHS
  -- Equate the two momentum-space integrals at every `δ = 1 / (n + 1)`
  have hsep_swap : ∀ x ∈ tsupport ((f ∘ σ) j.castSucc).toFun, ∀ y ∈ tsupport ((f ∘ σ) j.succ).toFun,
      (x.1 - y.1) ^ 2 < (x.2 - y.2) ^ 2 := fun x hx y hy => by
    simp only [Function.comp_apply, σ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hx hy
    have h := hsep y hy x hx
    have h1 : (x.1 - y.1) ^ 2 = (y.1 - x.1) ^ 2 := by ring
    have h2 : (x.2 - y.2) ^ 2 = (y.2 - x.2) ^ 2 := by ring
    rw [h1, h2]; exact h
  have hEq_δ (δ : ℝ) (hδ : 0 < δ) :
      let w_δ : Fin k → ℂ × ℂ := fun l => if l = j then (0, 0) else (((δ : ℝ) : ℂ), 0)
      (∫ p : Fin k → ℂ, D.ρ p * (∏ l : Fin k, coneExpKernel (w_δ l) (p l)) *
          nPointShiftedWeightedMinkFourier D.derivOrder w_δ (f ∘ σ) p ∂D.ν) =
      (∫ p : Fin k → ℂ, D.ρ p * (∏ l : Fin k, coneExpKernel (w_δ l) (p l)) *
          nPointShiftedWeightedMinkFourier D.derivOrder w_δ f p ∂D.ν) := by
    intro w_δ
    rw [heval_δ δ hδ (f ∘ σ) hsep_swap, heval_δ δ hδ f hsep]
    let ePerm : (Fin (k + 1) → ℝ × ℝ) ≃ᵐ (Fin (k + 1) → ℝ × ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) => ℝ × ℝ) σ
    have hmp := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (k + 1) => (volume : Measure (ℝ × ℝ))) σ
    rw [show (volume : Measure (Fin (k + 1) → ℝ × ℝ)) =
      Measure.pi (fun _ : Fin (k + 1) => (volume : Measure (ℝ × ℝ))) from rfl]
    rw [← hmp.integral_comp' (f := ePerm)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hex (i : Fin (k + 1)) : ePerm x i = x (σ i) := by
      have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin (k + 1) => ℝ × ℝ) σ x (σ i)
      change Equiv.piCongrLeft (fun _ : Fin (k + 1) => ℝ × ℝ) σ x i = x (σ i)
      rwa [show σ (σ i) = i from Equiv.swap_apply_self _ _ i] at h
    have hprod_eq : (∏ i : Fin (k + 1), (((f ∘ σ) i).toFun (ePerm x i) : ℂ)) =
        ∏ i : Fin (k + 1), ((f i).toFun (x i) : ℂ) := by
      simp_rw [Function.comp_apply, hex]
      exact Equiv.prod_comp σ fun i => ((f i).toFun (x i) : ℂ)
    rw [hprod_eq]
    by_cases hx : ∀ i : Fin (k + 1), x i ∈ tsupport (f i).toFun
    · congr 1
      let ζ_x : Fin k → ℂ × ℂ := fun l => w_δ l +
        (I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ), (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ))
      have harg : (fun l => w_δ l + (I * (((ePerm x l.succ).1 - (ePerm x l.castSucc).1 : ℝ) : ℂ),
            (((ePerm x l.succ).2 - (ePerm x l.castSucc).2 : ℝ) : ℂ))) = swapDiff j ζ_x := by
        have hsw_w : swapDiff j w_δ = w_δ := by
          funext l; dsimp only [swapDiff, w_δ]
          by_cases hlj : l = j
          · subst hlj; simp
          · simp only [hlj, ↓reduceIte]; split_ifs <;> simp
        have hsw_m : (fun l : Fin k => (I * (((ePerm x l.succ).1 - (ePerm x l.castSucc).1 : ℝ) : ℂ),
              (((ePerm x l.succ).2 - (ePerm x l.castSucc).2 : ℝ) : ℂ))) =
            swapDiff j (fun l => (I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ),
              (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ))) := by
          have hc := euclidDiffC_swap j x
          funext l
          have hcl := congr_fun hc l
          have h1 := congr_arg Prod.fst hcl
          have h2 := congr_arg Prod.snd hcl
          simp only [euclidDiffC, Function.comp_apply, hex, swapDiff, σ] at h1 h2 ⊢
          split_ifs at h1 h2 ⊢
          · ext
            · rw [h1]; simp; ring
            · rw [h2]; simp
          · ext
            · rw [h1]; simp; ring
            · rw [h2]; simp
          · ext
            · rw [h1]
            · rw [h2]
        funext l
        have hadd := congr_fun (swapDiff_add j w_δ (fun r => (I * (((x r.succ).1 - (x r.castSucc).1 : ℝ) : ℂ),
          (((x r.succ).2 - (x r.castSucc).2 : ℝ) : ℂ)))) l
        change w_δ l + _ = swapDiff j (w_δ + _) l
        rw [hadd, Pi.add_apply, congr_fun hsw_w l, ← congr_fun hsw_m l]
      rw [harg]
      have hsp_x : |(x j.succ).1 - (x j.castSucc).1| < |(x j.succ).2 - (x j.castSucc).2| := by
        have hsq := hsep (x j.castSucc) (hx j.castSucc) (x j.succ) (hx j.succ)
        have heq1 : ((x j.succ).1 - (x j.castSucc).1) ^ 2 = ((x j.castSucc).1 - (x j.succ).1) ^ 2 := by ring
        have heq2 : ((x j.succ).2 - (x j.castSucc).2) ^ 2 = ((x j.castSucc).2 - (x j.succ).2) ^ 2 := by ring
        rw [← sq_lt_sq, heq1, heq2]; exact hsq
      exact bhwExtend2D_adjacent_swap_eq hm hlam j hsp_x (by simp [ζ_x, w_δ]) fun l hl => by
        dsimp only [ζ_x, w_δ]; rw [if_neg hl]
        change |((0 : ℂ) + (((x l.succ).2 - (x l.castSucc).2 : ℝ) : ℂ)).im| <
          (((δ : ℝ) : ℂ) + I * (((x l.succ).1 - (x l.castSucc).1 : ℝ) : ℂ)).re
        simp [hδ]
    · push Not at hx; rcases hx with ⟨i, hi⟩
      have h0 : (∏ r : Fin (k + 1), ((f r).toFun (x r) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [image_eq_zero_of_notMem_tsupport hi, Complex.ofReal_zero])
      simp [h0]
  -- Send `δ = 1 / (n + 1) → 0⁺` on both sides
  let wSeq_δ (n : ℕ) : Fin k → ℂ × ℂ := fun l => if l = j then (0, 0) else (((1 / ((n : ℝ) + 1) : ℝ) : ℂ), 0)
  have hw_cl (n : ℕ) : wSeq_δ n ∈ ClosedForwardTube2D k := fun l => by
    dsimp only [wSeq_δ]; split_ifs
    · change |(0 : ℂ).im| ≤ (0 : ℂ).re; simp
    · change |(0 : ℂ).im| ≤ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ).re
      simp only [Complex.zero_im, abs_zero, Complex.ofReal_re]; positivity
  have hw_zero : Tendsto wSeq_δ atTop (𝓝 (fun _ => (0, 0))) := tendsto_pi_nhds.mpr fun l => by
    dsimp only [wSeq_δ]; split_ifs
    · exact tendsto_const_nhds
    · exact ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds
        tendsto_const_nhds |>.congr fun _ => rfl
  have hlim_swap := tendsto_reg_wightman_to D hw_cl hw_zero (f ∘ σ)
  have hlim_orig := tendsto_reg_wightman_to D hw_cl hw_zero f
  have hlim_eq := tendsto_nhds_unique
    (hlim_swap.congr fun n : ℕ => hEq_δ (1 / ((n : ℝ) + 1)) (by positivity)) hlim_orig
  have hsimp (g : Fin (k + 1) → TestFnR2) :
      (∫ p : Fin k → ℂ, D.ρ p * (∏ l : Fin k, coneExpKernel (0, 0) (p l)) *
        nPointShiftedWeightedMinkFourier D.derivOrder (fun _ => (0, 0)) g p ∂D.ν) =
      dirHDTemperedWightman D g := by
    unfold dirHDTemperedWightman nPointWeightedMinkFourier
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have h1 : (∏ l : Fin k, coneExpKernel (0, 0) (p l)) = 1 :=
      Finset.prod_eq_one fun _ _ => by simp [coneExpKernel]
    dsimp only; rw [h1, mul_one]
  change dirHDTemperedWightman D (f ∘ σ) = dirHDTemperedWightman D f
  rwa [hsimp (f ∘ σ), hsimp f] at hlim_eq

end WightmanLocality

end

end SymmetryPhysics.QFT2D.Phi42D
