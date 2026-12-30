/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT.JostIntegralAndLocality

/-!
# Jost-Point Weak Local Commutativity & Global Distributional Spinor CPT

Derives Weak Local Commutativity (WLC) at every real Jost point, global extended-tube CPT symmetry,
and global distributional CPT symmetry for arbitrary mixed field/adjoint words `b` and spinor
multi-indices `α`, directly from `StandardWightmanField4D ρ H` + `IsHolomorphicSpinorRep ρ` +
`RightStatisticsLocality F`:

1. **Jost-Point WLC (`wightmanExt_jost_wlc`):**
   Every Jost configuration has pairwise spacelike differences; smearing against shrinking product
   bump test functions transfers operator locality directly to pointwise WLC for `wightmanExt` with
   the exact spin-statistics sign `(-1)^(ρ.parity * ((m + 1) * m / 2))`.
2. **Odd-Point Vanishing for Half-Integer Spin (`wightmanDiffDist_eq_zero_of_odd_parity_odd_len`):**
   Real `SL(2, ℂ)` covariance at `A = -1` forces `wightmanDiffDist F b α = 0` whenever
   `Odd ρ.parity` and `Odd (m + 1)`.
3. **Global Extended-Tube & Distributional CPT Symmetry (`wightmanExt_cpt_extendedTube`,
   `wightmanDiffDist_cpt`, `wightmanDist_cpt`, `evalPureStarWord_vac_cpt`):**
   Unique holomorphic continuation from real Jost points (`extendedTube_eqOn_of_jost`) + complex
   `PT = -I₄` covariance + Schwartz boundary values establish global CPT symmetry on all of
   `SchwartzConfig m`, `SchwartzConfig (m + 1)`, and `Fin (m + 1) → TestFn4D`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

/-! ### Section 1: Jost Configurations ⇒ Pairwise Spacelike Separation & Jost-Point WLC -/

private lemma jost_diff_spacelike {m : ℕ} {ξ : Fin m → Momentum} (hξ : IsJostPoint m ξ)
    {x : Fin (m + 1) → Momentum} (hx : ∀ j : Fin m, x j.succ - x j.castSucc = ξ j)
    {i j : Fin (m + 1)} (hij : i ≠ j) :
    (x i - x j) ∈ SpacelikeSet := by
  have hlt_case (a b : Fin (m + 1)) (hab : a < b) : (x b - x a) ∈ SpacelikeSet := by
    have htel : x b - x a = ∑ r : Fin m, if a.1 ≤ r.1 ∧ r.1 < b.1 then ξ r else 0 := by
      have hrec : ∀ k (hk : k ≤ m), a.1 ≤ k →
          x ⟨k, Nat.lt_succ_of_le hk⟩ - x a = ∑ r : Fin m, if a.1 ≤ r.1 ∧ r.1 < k then ξ r else 0 := by
        intro k hk hak
        induction k with
        | zero =>
          have ha0 : a = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext (Nat.le_zero.mp hak)
          rw [ha0]; simp
        | succ k ih =>
          by_cases heq : a.1 = k + 1
          · have ha : a = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext heq
            rw [ha, sub_self]; symm
            exact Finset.sum_eq_zero fun r _ => if_neg (by omega)
          · have hak' : a.1 ≤ k := by omega
            have hsplit (r : Fin m) :
                (if a.1 ≤ r.1 ∧ r.1 < k + 1 then ξ r else 0) =
                  (if a.1 ≤ r.1 ∧ r.1 < k then ξ r else 0) +
                  if r = ⟨k, by omega⟩ then ξ r else 0 := by
              by_cases hr : r = ⟨k, by omega⟩
              · subst hr; simp [hak']
              · have hne : r.1 ≠ k := fun h => hr (Fin.ext h)
                rw [if_neg hr, add_zero]
                split_ifs <;> first | rfl | omega
            simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
            rw [← ih (by omega) hak', ← hx ⟨k, by omega⟩]
            change x ⟨k + 1, by omega⟩ - x a = (x ⟨k, by omega⟩ - x a) + (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩)
            abel
      exact hrec b.1 (by omega) (Fin.le_of_lt hab)
    let c : Fin m → ℝ := fun r => if a.1 ≤ r.1 ∧ r.1 < b.1 then 1 else 0
    have hc_nn : ∀ r : Fin m, 0 ≤ c r := fun r => by dsimp [c]; split_ifs <;> norm_num
    have hc_pos : ∃ r : Fin m, 0 < c r := ⟨⟨a.1, by omega⟩, by simp [c, Fin.lt_def.mp hab]⟩
    have hsum : ∑ r : Fin m, c r • ξ r = x b - x a := by
      rw [htel]; refine Finset.sum_congr rfl fun r _ => by dsimp [c]; split_ifs <;> simp
    have hq := hξ c hc_nn hc_pos
    rw [hsum] at hq
    change minkNormSq (x b - x a) < 0
    rwa [minkNormSq_eq]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := hlt_case i j hlt
    change minkNormSq (x i - x j) < 0
    rw [show minkNormSq (x i - x j) = minkNormSq (x j - x i) by simp [minkNormSq_eq]; ring]
    exact h
  · exact hlt_case j i hgt

private def centeredBump4D (c : Momentum) {r : ℝ} (hr : 0 < r) : TestFn4D :=
  (schwartzCompCLE (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u : Momentum => fun _ : Fin 1 => u
      invFun := fun y : Fin 1 → Momentum => y 0
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl, right_inv := fun y => funext fun i => by rw [Fin.eq_zero i] })
    (unitBumpSchwartz 1 r hr)).compSubConstCLM ℂ c

private lemma centeredBump4D_zero (c : Momentum) {r : ℝ} (hr : 0 < r) {u : Momentum}
    (hu : r ≤ ‖u - c‖) : centeredBump4D c hr u = 0 := by
  change unitBumpSchwartz 1 r hr (fun _ : Fin 1 => u - c) = 0
  refine unitBumpSchwartz_eq_zero_of_norm_ge hr ?_
  simpa [Pi.norm_def] using hu

private lemma centeredBump4D_integral (c : Momentum) {r : ℝ} (hr : 0 < r) :
    ∫ u : Momentum, centeredBump4D c hr u = 1 := by
  have hmp := (volume_preserving_funUnique (Fin 1) Momentum).symm (MeasurableEquiv.funUnique (Fin 1) Momentum)
  change ∫ u : Momentum, unitBumpSchwartz 1 r hr (fun _ : Fin 1 => u - c) = 1
  rw [MeasureTheory.integral_sub_right_eq_self (fun u => unitBumpSchwartz 1 r hr (fun _ : Fin 1 => u)) c]
  have h1 := hmp.integral_comp (MeasurableEquiv.funUnique (Fin 1) Momentum).symm.measurableEmbedding
    (unitBumpSchwartz 1 r hr)
  have hfun : (fun u : Momentum => unitBumpSchwartz 1 r hr (fun _ : Fin 1 => u)) =
      fun u => unitBumpSchwartz 1 r hr ((MeasurableEquiv.funUnique (Fin 1) Momentum).symm u) :=
    funext fun u => congrArg (unitBumpSchwartz 1 r hr) (funext fun i => by fin_cases i; rfl)
  rw [hfun, h1]
  exact integral_unitBumpSchwartz hr

private lemma centeredBump4D_real_nonneg (c : Momentum) {r : ℝ} (hr : 0 < r) (u : Momentum) :
    0 ≤ (centeredBump4D c hr u).re ∧ centeredBump4D c hr u = ((centeredBump4D c hr u).re : ℂ) := by
  have hnn : 0 ≤ (centeredBump4D c hr u).re := unitBumpSchwartz_re_nonneg hr _
  have hnorm : ‖centeredBump4D c hr u‖ = (centeredBump4D c hr u).re := unitBumpSchwartz_norm_eq_re hr _
  have him : (centeredBump4D c hr u).im = 0 := by
    have hsq := Complex.normSq_apply (centeredBump4D c hr u)
    rw [Complex.normSq_eq_norm_sq, hnorm] at hsq
    nlinarith [sq_nonneg (centeredBump4D c hr u).im]
  exact ⟨hnn, Complex.ext rfl (by simp [him])⟩

/-- **Jost-Point Weak Local Commutativity from Operator Locality:**
For every `StandardWightmanField4D ρ H` with `IsHolomorphicSpinorRep ρ` and
`RightStatisticsLocality F`, `wightmanExt F b α` satisfies WLC at every real Jost point `ξ₀` with
the exact spin-statistics reversal sign `(-1)^(ρ.parity * ((m + 1) * m / 2))`. -/
theorem wightmanExt_jost_wlc {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : RightStatisticsLocality F) {m : ℕ} (b : Fin (m + 1) → Bool)
    (α : Fin (m + 1) → Fin d) (ξ₀ : Fin m → Momentum) (hξ₀ : IsJostPoint m ξ₀) :
    wightmanExt F b α (ofRealConfig ξ₀) =
      ((-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))) *
        wightmanExt F (fun k => b (Fin.rev k)) (fun k => α (Fin.rev k))
          (ofRealConfig (-revRealConfig ξ₀)) := by
  let σ : ℂ := (-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))
  let b_rev : Fin (m + 1) → Bool := fun k => b (Fin.rev k)
  let α_rev : Fin (m + 1) → Fin d := fun k => α (Fin.rev k)
  let x₀ : Fin (m + 1) → Momentum := (diffCoordEquiv m).symm (0, ξ₀)
  have hx₀_diff : (fun j : Fin m => x₀ j.succ - x₀ j.castSucc) = ξ₀ := by
    change (diffCoordEquiv m ((diffCoordEquiv m).symm (0, ξ₀))).2 = ξ₀
    rw [(diffCoordEquiv m).apply_symm_apply]
  let π₂ : (Fin (m + 1) → Momentum) → (Fin m → Momentum) := fun x j => x j.succ - x j.castSucc
  have hπ₂_cont : Continuous π₂ := continuous_snd.comp (diffCoordEquiv m).continuous
  let U_jost : Set (Fin (m + 1) → Momentum) :=
    π₂ ⁻¹' { ξ : Fin m → Momentum | ofRealConfig ξ ∈ Spacetime.WightmanTube.ExtendedTube m }
  have hU_jost_open : IsOpen U_jost := (isOpen_realPoints_extendedTube m).preimage hπ₂_cont
  have hx₀_jost : x₀ ∈ U_jost := by
    change ofRealConfig (π₂ x₀) ∈ Spacetime.WightmanTube.ExtendedTube m
    rw [show π₂ x₀ = ξ₀ from hx₀_diff]; exact (mem_extendedTube_iff_isJostPoint ξ₀).mpr hξ₀
  have hU_sep_open : IsOpen { x : Fin (m + 1) → Momentum | ∀ i j : Fin (m + 1), i ≠ j → (x i - x j) ∈ SpacelikeSet } := by
    have hsp_open : IsOpen SpacelikeSet := isOpen_lt (by unfold minkNormSq minkDot; fun_prop) continuous_const
    rw [show { x : Fin (m + 1) → Momentum | ∀ i j : Fin (m + 1), i ≠ j → (x i - x j) ∈ SpacelikeSet } =
      ⋂ (i : Fin (m + 1)) (j : Fin (m + 1)) (_ : i ≠ j), (fun x : Fin (m + 1) → Momentum => x i - x j) ⁻¹' SpacelikeSet by
        ext x; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      hsp_open.preimage ((continuous_apply i).sub (continuous_apply j))
  obtain ⟨R, hR_pos, hball_both⟩ := Metric.isOpen_iff.mp (hU_jost_open.inter hU_sep_open) x₀
    ⟨hx₀_jost, fun i j hij => jost_diff_spacelike hξ₀ (congr_fun hx₀_diff) hij⟩
  have hrev_diff (x : Fin (m + 1) → Momentum) : π₂ (fun k => x (Fin.rev k)) = -revRealConfig (π₂ x) := by
    funext j
    have h1 : (Fin.rev j.succ : Fin (m + 1)) = (Fin.rev j).castSucc := by ext; simp [Fin.rev]
    have h2 : (Fin.rev j.castSucc : Fin (m + 1)) = (Fin.rev j).succ := by ext; simp [Fin.rev]; omega
    change x (Fin.rev j.succ) - x (Fin.rev j.castSucc) = -(x (Fin.rev j).succ - x (Fin.rev j).castSucc)
    rw [h1, h2]; abel
  obtain ⟨hdh1, _, _, _⟩ := wightmanExt_bhw_package F hρ b
  obtain ⟨hdh2, _, _, _⟩ := wightmanExt_bhw_package F hρ b_rev
  let G1 : (Fin (m + 1) → Momentum) → ℂ := fun x => wightmanExt F b α (ofRealConfig (π₂ x))
  let G2 : (Fin (m + 1) → Momentum) → ℂ := fun x => wightmanExt F b_rev α_rev (ofRealConfig (-revRealConfig (π₂ x)))
  let G : (Fin (m + 1) → Momentum) → ℂ := fun x => G1 x - σ * G2 x
  have hG1_contOn : ContinuousOn G1 (Metric.ball x₀ R) :=
    (hdh1 α).continuousOn.comp ((continuous_ofRealConfig m).comp hπ₂_cont).continuousOn
      fun x hx => (hball_both hx).1
  have hG2_contOn : ContinuousOn G2 (Metric.ball x₀ R) :=
    (hdh2 α_rev).continuousOn.comp
      ((continuous_ofRealConfig m).comp (((revRealConfigCLE m).continuous.comp hπ₂_cont).neg)).continuousOn
      fun x hx => by
        rw [ofRealConfig_neg]
        exact extendedTube_neg_invariant (revRealConfig_mem_extendedTube
          ((mem_extendedTube_iff_isJostPoint _).mp (hball_both hx).1))
  have hG_contOn : ContinuousOn G (Metric.ball x₀ R) := hG1_contOn.sub (continuousOn_const.mul hG2_contOn)
  have hG_int_zero : ∀ r : ℝ, (hr : 0 < r) → r < R / 2 →
      ∫ x : Fin (m + 1) → Momentum, prodSchwartz (fun k => centeredBump4D (x₀ k) hr) x * G x = 0 := by
    intro r hr hrR
    let bump1 (k : Fin (m + 1)) : TestFn4D := centeredBump4D (x₀ k) hr
    have hsep_pair : ∀ i j : Fin (m + 1), i ≠ j → SpacelikeSeparated (bump1 i) (bump1 j) := by
      intro i j hij u v hu hv
      have hu_lt : ‖u - x₀ i‖ < r := by by_contra hle; push Not at hle; exact hu (centeredBump4D_zero (x₀ i) hr hle)
      have hv_lt : ‖v - x₀ j‖ < r := by by_contra hle; push Not at hle; exact hv (centeredBump4D_zero (x₀ j) hr hle)
      let y : Fin (m + 1) → Momentum := Function.update (Function.update x₀ i u) j v
      have hy_ball : y ∈ Metric.ball x₀ R := by
        rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hR_pos]; intro k
        change ‖y k - x₀ k‖ < R
        by_cases hkj : k = j
        · subst hkj; simp only [y, Function.update_self]; exact hv_lt.trans (by linarith)
        · by_cases hki : k = i
          · subst hki; simp only [y, Function.update_of_ne hij, Function.update_self]; exact hu_lt.trans (by linarith)
          · simp only [y, Function.update_of_ne hkj, Function.update_of_ne hki, sub_self, norm_zero]; exact hR_pos
      have hy_sep := (hball_both hy_ball).2 i j hij
      rwa [show y i = u by simp [y, Function.update_of_ne hij], show y j = v by simp [y]] at hy_sep
    have hword_rev :
        wightmanDist F b α (prodSchwartz bump1) =
          σ * wightmanDist F b_rev α_rev (prodSchwartz fun k => bump1 (Fin.rev k)) := by
      rw [wightmanDist_prodSchwartz, wightmanDist_prodSchwartz]
      let l : List (Bool × Fin d × TestFn4D) := List.ofFn fun k : Fin (m + 1) => (b k, α k, bump1 k)
      have hl_pw : l.Pairwise fun p q => SpacelikeSeparated p.2.2 q.2.2 := by
        rw [List.pairwise_iff_getElem]; intro i j hi hj hij
        simp only [l, List.length_ofFn] at hi hj; simp only [l, List.getElem_ofFn]
        exact hsep_pair ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ne_of_lt (show (⟨i, hi⟩ : Fin (m + 1)) < ⟨j, hj⟩ from hij))
      have hl_rev : l.reverse = List.ofFn fun k : Fin (m + 1) => (b_rev k, α_rev k, bump1 (Fin.rev k)) := by
        refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
        rw [List.getElem_reverse]
        simp only [l, List.length_ofFn, List.getElem_ofFn, b_rev, α_rev]
        have hfin : (⟨m + 1 - 1 - i, by omega⟩ : Fin (m + 1)) = Fin.rev ⟨i, by simpa [l] using h1⟩ := by
          ext; simp [Fin.rev]
        rw [hfin]
      have hrev_vec := evalPureStarWord_reverse_of_pairwise_spacelike F hloc l hl_pw
      rw [show l.length = m + 1 by simp [l], Nat.add_sub_cancel, hl_rev] at hrev_vec
      change ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D l : H)⟫_ℂ = _
      rw [hrev_vec, Submodule.coe_smul_of_tower, inner_smul_right]
    have htsupp1 : tsupport (prodSchwartz bump1 : (Fin (m + 1) → Momentum) → ℂ) ⊆ Metric.closedBall x₀ r := by
      refine closure_minimal (fun x hx => ?_) isClosed_closedBall
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
      intro k; by_contra hgt; push Not at hgt
      exact hx (Finset.prod_eq_zero (Finset.mem_univ k) (centeredBump4D_zero (x₀ k) hr hgt.le))
    have htsupp1_jost : tsupport (prodSchwartz bump1 : (Fin (m + 1) → Momentum) → ℂ) ⊆
        { x | IsJostPoint m (π₂ x) } := fun x hx =>
      (mem_extendedTube_iff_isJostPoint _).mp (hball_both (Metric.closedBall_subset_ball (by linarith) (htsupp1 hx))).1
    have hcomp1 : HasCompactSupport (prodSchwartz bump1 : (Fin (m + 1) → Momentum) → ℂ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r) (subset_closure.trans htsupp1)
    let x₀_rev : Fin (m + 1) → Momentum := fun k => x₀ (Fin.rev k)
    have htsupp2 : tsupport (prodSchwartz (fun k => bump1 (Fin.rev k)) : (Fin (m + 1) → Momentum) → ℂ) ⊆
        Metric.closedBall x₀_rev r := by
      refine closure_minimal (fun x hx => ?_) isClosed_closedBall
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
      intro k; by_contra hgt; push Not at hgt
      exact hx (Finset.prod_eq_zero (Finset.mem_univ k) (centeredBump4D_zero (x₀ (Fin.rev k)) hr hgt.le))
    have htsupp2_jost : tsupport (prodSchwartz (fun k => bump1 (Fin.rev k)) : (Fin (m + 1) → Momentum) → ℂ) ⊆
        { x | IsJostPoint m (π₂ x) } := fun x hx => by
      have hxr : (fun k => x (Fin.rev k)) ∈ Metric.closedBall x₀ r := by
        have h := htsupp2 hx
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le] at h ⊢
        intro k; simpa [x₀_rev, Fin.rev_rev] using h (Fin.rev k)
      have hj := (mem_extendedTube_iff_isJostPoint _).mp (hball_both (Metric.closedBall_subset_ball (by linarith) hxr)).1
      have hpi : π₂ x = -revRealConfig (π₂ (fun k => x (Fin.rev k))) := by
        simpa [Fin.rev_rev] using hrev_diff (fun k => x (Fin.rev k))
      change IsJostPoint m (π₂ x)
      rw [hpi]
      exact (mem_extendedTube_iff_isJostPoint _).mp
        (by rw [ofRealConfig_neg]; exact extendedTube_neg_invariant (revRealConfig_mem_extendedTube hj))
    have hcomp2 : HasCompactSupport (prodSchwartz (fun k => bump1 (Fin.rev k)) : (Fin (m + 1) → Momentum) → ℂ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀_rev r) (subset_closure.trans htsupp2)
    rw [wightmanDist_eq_integral_wightmanExt_of_jost_support F hρ b α hcomp1 htsupp1_jost,
      wightmanDist_eq_integral_wightmanExt_of_jost_support F hρ b_rev α_rev hcomp2 htsupp2_jost] at hword_rev
    have hchg : (∫ x : Fin (m + 1) → Momentum, prodSchwartz (fun k => bump1 (Fin.rev k)) x *
          wightmanExt F b_rev α_rev (ofRealConfig (π₂ x))) =
        ∫ x : Fin (m + 1) → Momentum, prodSchwartz bump1 x * G2 x := by
      have hemb : MeasurableEmbedding (revRealConfig (m := m + 1)) :=
        (revRealConfigCLE (m + 1)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      rw [← (measurePreserving_revRealConfig (m + 1)).integral_comp hemb]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hp : prodSchwartz (fun k => bump1 (Fin.rev k)) (revRealConfig x) = prodSchwartz bump1 x := by
        change (∏ k : Fin (m + 1), bump1 (Fin.rev k) (x (Fin.rev k))) = ∏ k, bump1 k (x k)
        exact Equiv.prod_comp Fin.revPerm fun k => bump1 k (x k)
      dsimp only
      rw [hp, show π₂ (revRealConfig x) = -revRealConfig (π₂ x) from hrev_diff x]
    rw [hchg, ← integral_const_mul] at hword_rev
    have hzero_out (x : Fin (m + 1) → Momentum) (hx : x ∉ Metric.closedBall x₀ r) : prodSchwartz bump1 x = 0 := by
      by_contra hne; exact hx (htsupp1 (subset_closure hne))
    have hint1 : Integrable (fun x => prodSchwartz bump1 x * G1 x) volume :=
      integrable_compactSupport_mul_continuousOn (isCompact_closedBall x₀ r) Metric.isOpen_ball
        (Metric.closedBall_subset_ball (by linarith)) (prodSchwartz bump1).continuous hzero_out hG1_contOn
    have hint2 : Integrable (fun x => σ * (prodSchwartz bump1 x * G2 x)) volume :=
      (integrable_compactSupport_mul_continuousOn (isCompact_closedBall x₀ r) Metric.isOpen_ball
        (Metric.closedBall_subset_ball (by linarith)) (prodSchwartz bump1).continuous hzero_out hG2_contOn).const_mul σ
    have hsub := integral_sub hint1 hint2
    have hfun : (fun x : Fin (m + 1) → Momentum => prodSchwartz bump1 x * G x) =
        fun x => prodSchwartz bump1 x * G1 x - σ * (prodSchwartz bump1 x * G2 x) := funext fun x => by dsimp only [G]; ring
    rw [hfun, hsub, hword_rev, sub_self]
  suffices hG0 : G x₀ = 0 by
    have hπx₀ : π₂ x₀ = ξ₀ := hx₀_diff
    simpa only [G, G1, G2, hπx₀] using sub_eq_zero.mp hG0
  by_contra hne
  set ε : ℝ := ‖G x₀‖ / 2; have hε_pos : 0 < ε := by positivity
  obtain ⟨δ, hδ_pos, hG_near⟩ := Metric.continuousAt_iff.mp
    (hG_contOn.continuousAt (Metric.ball_mem_nhds x₀ hR_pos)) ε hε_pos
  let r : ℝ := min (R / 4) (δ / 2); have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  let bump1 (k : Fin (m + 1)) : TestFn4D := centeredBump4D (x₀ k) hr_pos
  have hint_prod1 : ∫ x : Fin (m + 1) → Momentum, prodSchwartz bump1 x = 1 := by
    change ∫ x : Fin (m + 1) → Momentum, ∏ k : Fin (m + 1), bump1 k (x k) = 1
    rw [volume_pi, MeasureTheory.integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_one fun k _ => centeredBump4D_integral (x₀ k) hr_pos
  have hbump_re (x : Fin (m + 1) → Momentum) :
      0 ≤ (prodSchwartz bump1 x).re ∧ ‖prodSchwartz bump1 x‖ = (prodSchwartz bump1 x).re := by
    have hprod_real : prodSchwartz bump1 x = ((∏ k : Fin (m + 1), (bump1 k (x k)).re : ℝ) : ℂ) := by
      change (∏ k : Fin (m + 1), bump1 k (x k)) = _
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun k _ => (centeredBump4D_real_nonneg (x₀ k) hr_pos (x k)).2
    have hnn : 0 ≤ ∏ k : Fin (m + 1), (bump1 k (x k)).re :=
      Finset.prod_nonneg fun k _ => (centeredBump4D_real_nonneg (x₀ k) hr_pos (x k)).1
    rw [hprod_real, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact ⟨hnn, rfl⟩
  have hbump_supp (x : Fin (m + 1) → Momentum) (hx : r ≤ ‖x - x₀‖) : prodSchwartz bump1 x = 0 := by
    have hex : ∃ k : Fin (m + 1), r ≤ ‖x k - x₀ k‖ := by
      by_contra hall; push Not at hall
      exact (not_le_of_gt ((pi_norm_lt_iff hr_pos).mpr fun k => by simpa [Pi.sub_apply] using hall k)) hx
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (centeredBump4D_zero (x₀ k) hr_pos hk)
  have hzero_out (x : Fin (m + 1) → Momentum) (hx : x ∉ Metric.closedBall x₀ r) : prodSchwartz bump1 x = 0 := by
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx; exact hbump_supp x hx.le
  have hint_prodG : Integrable (fun x : Fin (m + 1) → Momentum => prodSchwartz bump1 x * G x) volume :=
    integrable_compactSupport_mul_continuousOn (isCompact_closedBall x₀ r) Metric.isOpen_ball
      (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith)))
      (prodSchwartz bump1).continuous hzero_out hG_contOn
  have hdiff_eq : -G x₀ = ∫ x : Fin (m + 1) → Momentum, prodSchwartz bump1 x * (G x - G x₀) := by
    have hsub := integral_sub hint_prodG ((schwartz_config_integrable (prodSchwartz bump1)).mul_const (G x₀))
    simp_rw [← mul_sub] at hsub
    rw [hsub, hG_int_zero r hr_pos ((min_le_left _ _).trans_lt (by linarith)),
      integral_mul_const, hint_prod1, one_mul, zero_sub]
  have hnorm_le : ‖G x₀‖ ≤ ε := by
    rw [← norm_neg, hdiff_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hre_int : Integrable (fun x : Fin (m + 1) → Momentum => (prodSchwartz bump1 x).re * ε) volume :=
      (Complex.reCLM.integrable_comp (schwartz_config_integrable (prodSchwartz bump1))).mul_const ε
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hre_int (ae_of_all _ fun x => ?_)).trans_eq ?_
    · dsimp only
      rw [norm_mul, (hbump_re x).2]
      by_cases hx : r ≤ ‖x - x₀‖
      · rw [hbump_supp x hx]; simp
      · push Not at hx
        have hnear : ‖G x - G x₀‖ < ε := by
          simpa [dist_eq_norm] using
            hG_near (by rw [dist_eq_norm]; exact hx.trans ((min_le_right _ _).trans_lt (half_lt_self hδ_pos)))
        exact mul_le_mul_of_nonneg_left hnear.le (hbump_re x).1
    · rw [integral_mul_const]
      have hre1 : ∫ x : Fin (m + 1) → Momentum, (prodSchwartz bump1 x).re = 1 := by
        have := congrArg Complex.re hint_prod1
        rw [Complex.one_re, ← Complex.reCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (schwartz_config_integrable (prodSchwartz bump1))] at this
        exact this
      rw [hre1, one_mul]
  have hpos : 0 < ‖G x₀‖ := norm_pos_iff.mpr hne
  dsimp only [ε] at hnorm_le; linarith

/-! ### Section 2: Odd-Point Vanishing & Global Extended-Tube / Distributional CPT -/

/-- **Odd-Point Vanishing for Half-Integer Spin (`Odd ρ.parity`):**
Real `SL(2, ℂ)` covariance at `A = -1` forces `wightmanDiffDist F b α = 0` whenever `Odd ρ.parity`
and `Odd (m + 1)`. -/
theorem wightmanDiffDist_eq_zero_of_odd_parity_odd_len {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hodd_p : Odd ρ.parity) {m : ℕ} (hodd_n : Odd (m + 1))
    (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d) (φ : SchwartzConfig m) :
    wightmanDiffDist F b α φ = 0 := by
  have hact_id : sl2ActSchwartz m (-1) φ = φ := by
    ext x; rw [sl2ActSchwartz_apply]
    congr 1; funext j; simp [sl2ActConfig, inv_neg, inv_one, sl2Act_neg_one]
  have hcov := wightmanDiffDist_sl2c_covariant F b α (-1) φ
  rw [hact_id] at hcov
  have hentry (k : Fin (m + 1)) (γ : Fin d) :
      spinorOrConjEntry ρ (b k) (-1) (α k) γ = if α k = γ then -1 else 0 := by
    have hneg : ρ.toRealRep (-1) = (-1 : ℂ) • 1 := by rw [ρ.toRealRep_neg_one, hodd_p.neg_one_pow]
    cases b k
    · simp [spinorOrConjEntry, hneg, Matrix.one_apply]
    · simp only [spinorOrConjEntry, hneg, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      split_ifs <;> simp
  simp_rw [hentry] at hcov
  have hprod (β : Fin (m + 1) → Fin d) :
      (∏ k : Fin (m + 1), if α k = β k then (-1 : ℂ) else 0) = if β = α then -1 else 0 := by
    by_cases hβα : β = α
    · subst hβα; simp [hodd_n.neg_one_pow]
    · rw [if_neg hβα]
      have hex : ∃ k, α k ≠ β k := by
        by_contra hall; push Not at hall; exact hβα (funext fun k => (hall k).symm)
      rcases hex with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  simp_rw [hprod] at hcov
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_one_mul] at hcov
  have h2 : (2 : ℂ) * wightmanDiffDist F b α φ = 0 := by linear_combination hcov
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Global Extended-Tube Spinor CPT Symmetry:**
Directly from `StandardWightmanField4D ρ H` + `IsHolomorphicSpinorRep ρ` +
`RightStatisticsLocality F`, for every `m`, `b`, `α`, and `z ∈ ExtendedTube m`. -/
theorem wightmanExt_cpt_extendedTube {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : RightStatisticsLocality F) {m : ℕ} (b : Fin (m + 1) → Bool)
    (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ExtendedTube m) :
    wightmanExt F b α z =
      ((-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))) *
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), slotHoloRep ρ (b (Fin.rev k)) (-1, 1) (α (Fin.rev k)) (β k)) *
            wightmanExt F (fun k => b (Fin.rev k)) β (revConfig z) := by
  let b_rev : Fin (m + 1) → Bool := fun k => b (Fin.rev k)
  let σ : ℂ := (-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))
  obtain ⟨hdh1, _, _, _⟩ := wightmanExt_bhw_package F hρ b
  obtain ⟨hdh2, _, _, hpt2⟩ := wightmanExt_bhw_package F hρ b_rev
  have hdiff_rhs : DifferentiableOn ℂ (fun w : Fin m → (Fin 4 → ℂ) =>
      σ * ∑ β : Fin (m + 1) → Fin d,
        (∏ k : Fin (m + 1), slotHoloRep ρ (b_rev k) (-1, 1) (α (Fin.rev k)) (β k)) *
          wightmanExt F b_rev β (revConfig w)) (Spacetime.WightmanTube.ExtendedTube m) :=
    (DifferentiableOn.fun_sum fun β _ =>
      ((hdh2 β).comp (differentiable_revConfig m).differentiableOn fun _ hw =>
        revConfig_mem_extendedTube hw).const_mul _).const_mul σ
  refine extendedTube_eqOn_of_jost (hdh1 α) hdiff_rhs (fun ξ hξ => ?_) z hz
  rw [wightmanExt_jost_wlc F hρ hloc b α ξ hξ, ofRealConfig_neg,
    hpt2 (ofRealConfig (revRealConfig ξ)) (revRealConfig_mem_extendedTube hξ) (fun k => α (Fin.rev k))]
  rfl

/-- **Global Distributional CPT Symmetry on Difference Distributions (`wightmanDiffDist`):**
For every `m : ℕ`, mixed word `b`, spinor multi-index `α`, and Schwartz test function `φ`. -/
theorem wightmanDiffDist_cpt {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : RightStatisticsLocality F) {m : ℕ} (b : Fin (m + 1) → Bool)
    (α : Fin (m + 1) → Fin d) (φ : SchwartzConfig m) :
    wightmanDiffDist F b α φ =
      cptPhaseScalar ρ ^ (m + 1) *
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), slotHoloRep ρ (b (Fin.rev k)) (-1, 1) (α (Fin.rev k)) (β k)) *
            wightmanDiffDist F (fun k => b (Fin.rev k)) β (revSchwartz m φ) := by
  by_cases hcase : Even ρ.parity ∨ Even (m + 1)
  · rw [cptPhaseScalar_pow_eq_jostSign_of_even_or_even ρ hcase, Nat.add_sub_cancel]
    let b_rev : Fin (m + 1) → Bool := fun k => b (Fin.rev k)
    let σ : ℂ := (-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))
    obtain ⟨hdh1, hft1, _, _⟩ := wightmanExt_bhw_package F hρ b
    obtain ⟨hdh2, hft2, _, _⟩ := wightmanExt_bhw_package F hρ b_rev
    have hsch1 : Tendsto (fun ε : ℝ => ∫ x : Fin m → Momentum,
        φ x * wightmanExt F b α (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)))
        (𝓝[>] (0 : ℝ)) (𝓝 (wightmanDiffDist F b α φ)) :=
      (tendsto_tubeLaplace_schwartz_e0 (wightmanDiffDist_fourierSupport F b α) φ).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
          integral_congr_ae (ae_of_all _ fun x => by
            dsimp only
            rw [hft1 α _ (ofReal_add_imag_mem_forwardTube x (timeUnitConfig_mem_forwardCone m) hε)]))
    have hsch2 (β : Fin (m + 1) → Fin d) : Tendsto (fun ε : ℝ => ∫ x : Fin m → Momentum,
        revSchwartz m φ x * wightmanExt F b_rev β (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)))
        (𝓝[>] (0 : ℝ)) (𝓝 (wightmanDiffDist F b_rev β (revSchwartz m φ))) :=
      (tendsto_tubeLaplace_schwartz_e0 (wightmanDiffDist_fourierSupport F b_rev β) (revSchwartz m φ)).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
          integral_congr_ae (ae_of_all _ fun x => by
            dsimp only
            rw [hft2 β _ (ofReal_add_imag_mem_forwardTube x (timeUnitConfig_mem_forwardCone m) hε)]))
    have hhemb : MeasurableEmbedding (revRealConfig (m := m)) :=
      (revRealConfigCLE m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    refine tendsto_nhds_unique hsch1
      (((tendsto_finsetSum Finset.univ fun β _ => (hsch2 β).const_mul _).const_mul σ).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_))
    have hint_b (β : Fin (m + 1) → Fin d) :
        Integrable (fun x : Fin m → Momentum =>
          revSchwartz m φ x * wightmanExt F b_rev β (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m))) volume := by
      obtain ⟨C, P, Q, hC, hbd⟩ := tubeLaplace_poly_growth (wightmanDiffDist_fourierSupport F b_rev β)
      let K_ε : ℝ := C * (1 + (min 1 ε)⁻¹) ^ Q * (2 : ℝ) ^ P * (1 + ε) ^ P
      have hcont : Continuous fun x : Fin m → Momentum =>
          wightmanExt F b_rev β (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)) :=
        (hdh2 β).continuousOn.comp_continuous ((continuous_ofRealConfig m).add continuous_const) fun x =>
          Spacetime.WightmanTube.forwardTube_subset_extendedTube m
            (ofReal_add_imag_mem_forwardTube x (timeUnitConfig_mem_forwardCone m) hε)
      have hdom : Integrable (fun x : Fin m → Momentum =>
          K_ε * (‖revSchwartz m φ x‖ + ‖x‖ ^ P * ‖revSchwartz m φ x‖)) volume :=
        ((schwartz_config_integrable (revSchwartz m φ)).norm.add
          (schwartz_config_integrable_pow_mul (revSchwartz m φ) P)).const_mul K_ε
      refine hdom.mono' ((revSchwartz m φ).continuous.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [norm_mul]
      set z_x := ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)
      have hz_x := ofReal_add_imag_mem_forwardTube x (timeUnitConfig_mem_forwardCone m) hε
      have hnorm_z : ‖z_x‖ ≤ ‖x‖ + ε := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun k =>
            (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun μ => by
              simpa [ofRealConfig, ofRealVec] using (norm_le_pi_norm (x k) μ).trans (norm_le_pi_norm x k)
        · exact (pi_norm_le_iff_of_nonneg hε.le).mpr fun k =>
            (pi_norm_le_iff_of_nonneg hε.le).mpr fun μ => by
              fin_cases μ <;> simp [ofRealConfig, ofRealVec, timeUnitConfig, abs_of_pos hε, hε.le]
      have hmarg_le : min 1 ε ≤ configConeMargin z_x := by
        unfold configConeMargin; by_cases hm : m = 0
        · simp [hm]
        · simp only [dif_neg hm]
          refine Finset.le_inf' _ _ fun k _ => ?_
          have him : imVec (z_x k) = ![ε, 0, 0, 0] := by
            ext μ; fin_cases μ <;> simp [z_x, imVec, ofRealConfig, ofRealVec, timeUnitConfig]
          rw [him]; simp [coneMargin]
      have hmarg : (configConeMargin z_x)⁻¹ ≤ (min 1 ε)⁻¹ := inv_anti₀ (lt_min zero_lt_one hε) hmarg_le
      have h1 : (1 + ‖z_x‖) ^ P ≤ (1 + ε) ^ P * (2 : ℝ) ^ P * (1 + ‖x‖ ^ P) := by
        have hle : 1 + ‖z_x‖ ≤ (1 + ε) * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
        calc (1 + ‖z_x‖) ^ P ≤ ((1 + ε) * (1 + ‖x‖)) ^ P := pow_le_pow_left₀ (by positivity) hle P
          _ = (1 + ε) ^ P * (1 + ‖x‖) ^ P := mul_pow _ _ P
          _ ≤ (1 + ε) ^ P * ((2 : ℝ) ^ P * (1 + ‖x‖ ^ P)) :=
              mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow ‖x‖ (norm_nonneg x) P) (by positivity)
          _ = _ := by ring
      have hW_bd : ‖wightmanExt F b_rev β z_x‖ ≤ K_ε * (1 + ‖x‖ ^ P) := by
        rw [hft2 β z_x hz_x]
        have hmarg_nn : 0 ≤ 1 + (configConeMargin z_x)⁻¹ := by linarith [inv_pos.mpr (configConeMargin_pos hz_x)]
        calc ‖tubeLaplace m (wightmanDiffDist F b_rev β) z_x‖
            ≤ C * (1 + ‖z_x‖) ^ P * (1 + (configConeMargin z_x)⁻¹) ^ Q := hbd z_x hz_x
          _ ≤ C * ((1 + ε) ^ P * (2 : ℝ) ^ P * (1 + ‖x‖ ^ P)) * (1 + (min 1 ε)⁻¹) ^ Q :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) (pow_le_pow_left₀ hmarg_nn (by linarith) Q)
                (pow_nonneg hmarg_nn Q) (mul_nonneg hC (by positivity))
          _ = K_ε * (1 + ‖x‖ ^ P) := by dsimp only [K_ε]; ring
      calc ‖revSchwartz m φ x‖ * ‖wightmanExt F b_rev β z_x‖
          ≤ ‖revSchwartz m φ x‖ * (K_ε * (1 + ‖x‖ ^ P)) := mul_le_mul_of_nonneg_left hW_bd (norm_nonneg _)
        _ = K_ε * (‖revSchwartz m φ x‖ + ‖x‖ ^ P * ‖revSchwartz m φ x‖) := by ring
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun β _ => (hint_b β).const_mul _, ← integral_const_mul,
      ← (measurePreserving_revRealConfig m).integral_comp hhemb]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [revSchwartz_apply]
    have hrev_x : revRealConfig (revRealConfig x) = x := by funext k; simp [revRealConfig]
    have hz_mem := Spacetime.WightmanTube.forwardTube_subset_extendedTube m
      (ofReal_add_imag_mem_forwardTube x (timeUnitConfig_mem_forwardCone m) hε)
    have hz_rev : revConfig (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)) =
        ofRealConfig (revRealConfig x) + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m) := by
      funext k; simp [revConfig, ofRealConfig, revRealConfig, timeUnitConfig]
    rw [hrev_x, wightmanExt_cpt_extendedTube F hρ hloc b α hz_mem, hz_rev, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring
  · rw [not_or, Nat.not_even_iff_odd, Nat.not_even_iff_odd] at hcase
    rw [wightmanDiffDist_eq_zero_of_odd_parity_odd_len F hcase.1 hcase.2 b α φ]
    simp_rw [wightmanDiffDist_eq_zero_of_odd_parity_odd_len F hcase.1 hcase.2 _ _ (revSchwartz m φ)]
    simp

/-- **Global Distributional CPT Symmetry on `(m + 1)`-Point Wightman Distributions (`wightmanDist`):**
Holds for ALL `Φ : SchwartzConfig (m + 1)`, ALL mixed words `b`, and ALL spinor indices `α`. -/
theorem wightmanDist_cpt {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : RightStatisticsLocality F) {m : ℕ} (b : Fin (m + 1) → Bool)
    (α : Fin (m + 1) → Fin d) (Φ : SchwartzConfig (m + 1)) :
    wightmanDist F b α Φ =
      cptPhaseScalar ρ ^ (m + 1) *
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), slotHoloRep ρ (b (Fin.rev k)) (-1, 1) (α (Fin.rev k)) (β k)) *
            wightmanDist F (fun k => b (Fin.rev k)) β (cptRevSchwartz (m + 1) Φ) := by
  simp_rw [wightmanDiffDist_marginal, diffMarginal_cptRevSchwartz]
  exact wightmanDiffDist_cpt F hρ hloc b α (diffMarginal m Φ)

/-- **Global Vacuum-Expectation CPT Symmetry on Mixed Borchers Words (`evalPureStarWord`):**
Direct specialization of `wightmanDist_cpt` to product test functions `f : Fin (m + 1) → TestFn4D`. -/
theorem evalPureStarWord_vac_cpt {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : RightStatisticsLocality F) {m : ℕ} (b : Fin (m + 1) → Bool)
    (α : Fin (m + 1) → Fin d) (f : Fin (m + 1) → TestFn4D) :
    ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, f k)) : H)⟫_ℂ =
      cptPhaseScalar ρ ^ (m + 1) *
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), slotHoloRep ρ (b (Fin.rev k)) (-1, 1) (α (Fin.rev k)) (β k)) *
            ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D
              (List.ofFn fun k => (b (Fin.rev k), β k,
                SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)
                  (f (Fin.rev k)))) : H)⟫_ℂ := by
  have h := wightmanDist_cpt F hρ hloc b α (prodSchwartz f)
  have hprod : cptRevSchwartz (m + 1) (prodSchwartz f) =
      prodSchwartz (fun k => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.neg ℝ) (f (Fin.rev k))) := by
    ext x; rw [cptRevSchwartz_apply]
    change (∏ k : Fin (m + 1), f k (-x (Fin.rev k))) = ∏ k : Fin (m + 1), f (Fin.rev k) (-x k)
    simpa [Fin.rev_rev] using
      (Equiv.prod_comp Fin.revPerm fun k : Fin (m + 1) => f k (-x (Fin.rev k))).symm
  rw [hprod, wightmanDist_prodSchwartz] at h
  simpa only [wightmanDist_prodSchwartz] using h

end
end SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
