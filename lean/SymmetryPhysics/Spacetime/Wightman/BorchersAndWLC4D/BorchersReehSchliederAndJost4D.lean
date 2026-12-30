/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.MultiFieldBackground4D

/-!
# Multi-Ball Reeh–Schlieder & Uniform Jost Double-Ordering Lemma

Establishes two key geometric and analytic ingredients for the 4D Borchers Equivalence Class
Theorem:

1. **Multi-Ball Reeh–Schlieder Orthogonality (`multiBall_reeh_schlieder_orth_zero`):**
   If `Ψ : H` is orthogonal to `evalPureStarWord F (List.ofFn fun k => (b k, α k, f k))` whenever
   `∀ k, Function.support (f k) ⊆ 𝒪 k` for `n` separate nonempty open sets `𝒪 : Fin n → Set Momentum`,
   then `Ψ` is orthogonal to `evalPureStarWord F (List.ofFn fun k => (b k, α k, g k))` for ALL
   `g : Fin n → TestFn4D`.
2. **Uniform Jost Double-Ordering Lemma (`exists_jost_points_both_orders`):**
   For every spacelike pair `(y₀, z₀)`, there exists a single radius `δ > 0` (independent of `k`)
   such that for EVERY `k : ℕ`, there exists `x : Fin k → Momentum` with the property that on
   `(∀ j, x' j ∈ Metric.ball (x j) δ) ∧ y ∈ Metric.ball y₀ δ ∧ z ∈ Metric.ball z₀ δ`, BOTH
   `(x', y, z)` and `(x', z, y)` are real Jost configurations and all `k + 2` points are pairwise
   spacelike separated.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

/-! ### Section 1: Multi-Ball Reeh–Schlieder Orthogonality Theorem -/

private lemma support_trans_ball_sub {𝒪 : Set Momentum} {x₀ : Momentum} {R : ℝ}
    (hball : Metric.ball x₀ R ⊆ 𝒪) {f : TestFn4D} (hf : Function.support f ⊆ Metric.ball x₀ (R / 2))
    {c : Momentum} (hc : ‖c‖ < R / 2) :
    Function.support (poincareTestAct (poincareTrans c) f) ⊆ 𝒪 := by
  intro x hx
  have hfx : f (x - c) ≠ 0 := by simpa [poincareTestAct_apply, poincareTrans, sl2Act_one] using hx
  have hxc : ‖x - c - x₀‖ < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hf hfx
  exact hball (Metric.mem_ball.mpr (by
    rw [dist_eq_norm]
    calc ‖x - x₀‖ = ‖(x - c - x₀) + c‖ := by congr 1; abel
      _ ≤ ‖x - c - x₀‖ + ‖c‖ := norm_add_le _ _
      _ < R / 2 + R / 2 := add_lt_add hxc hc
      _ = R := add_halves R))

private lemma shiftGapConfig_prefixSum_multi {n : ℕ} {ε : ℝ} (hε : 0 < ε) {ξ : Fin n → Momentum}
    (hξ : ∀ k, ξ k ∈ Metric.ball (0 : Momentum) (ε / (n + 1 : ℝ))) :
    shiftGapConfig (prefixSumConfig ξ) = ξ ∧ ∀ k : Fin n, ‖prefixSumConfig ξ k‖ < ε := by
  constructor
  · funext k; unfold shiftGapConfig; by_cases hk : k.1 = 0
    · rw [dif_pos hk]; unfold prefixSumConfig
      simp_rw [show ∀ j : Fin n, (if j.1 ≤ k.1 then ξ j else 0) = if j = k then ξ j else 0 from fun j => by
        by_cases hj : j = k <;> simp [hj, show j ≠ k → ¬ j.1 ≤ k.1 by intro h; omega]]; simp
    · rw [dif_neg hk]; unfold prefixSumConfig; rw [← Finset.sum_sub_distrib]
      simp_rw [show ∀ j : Fin n, (if j.1 ≤ k.1 then ξ j else 0) - (if j.1 ≤ k.1 - 1 then ξ j else 0) =
          if j = k then ξ j else 0 from fun j => by
        by_cases hj : j = k
        · subst hj; simp [show ¬ j.1 ≤ j.1 - 1 by omega]
        · by_cases hle : j.1 ≤ k.1 <;> simp [hj, hle, show j.1 ≤ k.1 → j.1 ≤ k.1 - 1 by intro; omega,
            show ¬ j.1 ≤ k.1 → ¬ j.1 ≤ k.1 - 1 by intro; omega]]; simp
  · intro k; have hδ : 0 < ε / (n + 1 : ℝ) := by positivity
    calc ‖prefixSumConfig ξ k‖ ≤ ∑ j : Fin n, ‖if j.1 ≤ k.1 then ξ j else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, (ε / (n + 1 : ℝ)) := Finset.sum_le_sum fun j _ => by
          split_ifs
          · exact (by simpa [Metric.mem_ball, dist_zero_right] using hξ j : ‖ξ j‖ < ε / (n + 1 : ℝ)).le
          · rw [norm_zero]; exact hδ.le
      _ = (n : ℝ) * (ε / (n + 1 : ℝ)) := by simp
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; nlinarith

private lemma multilinear_orth_span {H : Type*} [AddCommGroup H] [Module ℂ H]
    (L : H →ₗ[ℂ] ℂ) :
    ∀ {n : ℕ} (M : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) H)
      (S : Fin n → Set TestFn4D),
      (∀ h : Fin n → TestFn4D, (∀ k, h k ∈ S k) → L (M h) = 0) →
      ∀ g : Fin n → TestFn4D, (∀ k, g k ∈ Submodule.span ℂ (S k)) → L (M g) = 0
  | 0, M, S, h0, g, _ => by
      have hg : g = fun k => Fin.elim0 k := funext fun k => Fin.elim0 k
      rw [hg]; exact h0 _ fun k => Fin.elim0 k
  | n + 1, M, S, h0, g, hg => by
      let P : TestFn4D → Prop := fun x => L (M (Fin.cons x (fun k : Fin n => g k.succ))) = 0
      have hP0 : P 0 := by dsimp only [P]; rw [M.map_coord_zero 0 rfl, map_zero]
      have hPadd : ∀ x y, P x → P y → P (x + y) := fun x y hx hy => by
        dsimp only [P] at hx hy ⊢
        have h := M.map_update_add (Fin.cons 0 (fun k : Fin n => g k.succ)) 0 x y
        simp only [Fin.update_cons_zero] at h; rw [h, map_add, hx, hy, add_zero]
      have hPsmul : ∀ (c : ℂ) x, P x → P (c • x) := fun c x hx => by
        dsimp only [P] at hx ⊢
        have h := M.map_update_smul (Fin.cons 0 (fun k : Fin n => g k.succ)) 0 c x
        simp only [Fin.update_cons_zero] at h; rw [h, map_smul, hx, smul_zero]
      have hPmem : ∀ x ∈ S 0, P x := fun x hx => by
        dsimp only [P]
        let Mx : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) H :=
          { toFun := fun y => M (Fin.cons x y)
            map_update_add' := fun {hdec} y j a b => by
              cases Subsingleton.elim hdec (instDecidableEqFin n)
              have h := M.map_update_add (Fin.cons x y) j.succ a b
              have hupd (z : TestFn4D) : Function.update (Fin.cons x y : Fin (n + 1) → TestFn4D) j.succ z =
                  Fin.cons x (Function.update y j z) := by
                funext k; refine Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]) (fun i => ?_) k
                by_cases hi : i = j
                · subst hi; simp
                · simp [Function.update_of_ne hi, Function.update_of_ne ((Fin.succ_injective n).ne hi)]
              simpa only [hupd] using h
            map_update_smul' := fun {hdec} y j c a => by
              cases Subsingleton.elim hdec (instDecidableEqFin n)
              have h := M.map_update_smul (Fin.cons x y) j.succ c a
              have hupd (z : TestFn4D) : Function.update (Fin.cons x y : Fin (n + 1) → TestFn4D) j.succ z =
                  Fin.cons x (Function.update y j z) := by
                funext k; refine Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]) (fun i => ?_) k
                by_cases hi : i = j
                · subst hi; simp
                · simp [Function.update_of_ne hi, Function.update_of_ne ((Fin.succ_injective n).ne hi)]
              simpa only [hupd] using h }
        exact multilinear_orth_span L Mx (fun k => S k.succ)
          (fun h' hh' => h0 (Fin.cons x h') (Fin.cases hx hh')) (fun k => g k.succ) (fun k => hg k.succ)
      have hres : P (g 0) :=
        Submodule.span_induction hPmem hP0 (fun x y _ _ => hPadd x y) (fun c x _ => hPsmul c x) (hg 0)
      dsimp only [P] at hres
      rwa [show Fin.cons (g 0) (fun k : Fin n => g k.succ) = g from Fin.cons_self_tail g] at hres

/-- **Multi-Ball Reeh–Schlieder Orthogonality Theorem:**
For any `F : StandardWightmanField4D ρ H`, any `n : ℕ`, any word pattern `(b, α)`, any `n`
nonempty open spacetime regions `𝒪 : Fin n → Set Momentum`, and any vector `Ψ : H`:
if `⟪Ψ, evalPureStarWord F (List.ofFn fun k => (b k, α k, f k))⟫_ℂ = 0` whenever
`∀ k, Function.support (f k) ⊆ 𝒪 k`, then the inner product vanishes for ALL `g : Fin n → TestFn4D`. -/
theorem multiBall_reeh_schlieder_orth_zero {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d)
    (𝒪 : Fin n → Set Momentum) (h𝒪_open : ∀ k, IsOpen (𝒪 k)) (h𝒪_ne : ∀ k, (𝒪 k).Nonempty)
    (Ψ : H)
    (horth : ∀ f : Fin n → TestFn4D, (∀ k, Function.support (f k) ⊆ 𝒪 k) →
      ⟪Ψ, (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, f k)) : H)⟫_ℂ = 0) :
    ∀ g : Fin n → TestFn4D,
      ⟪Ψ, (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, g k)) : H)⟫_ℂ = 0 := by
  cases n with
  | zero =>
    intro g
    have hg : g = fun k => Fin.elim0 k := funext fun k => Fin.elim0 k
    rw [hg]; exact horth _ fun k => Fin.elim0 k
  | succ m =>
    have hball_ex (k : Fin (m + 1)) := dense_span_smallBall_translates_testFn4D (h𝒪_open k) (h𝒪_ne k)
    choose x₀ R hR hball hdense using hball_ex
    let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k : Fin (m + 1) => R k / 2
    have hε : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ => half_pos (hR k)
    let S : Fin (m + 1) → Set TestFn4D := fun k =>
      { h : TestFn4D | ∃ (f : TestFn4D) (a : Momentum),
        Function.support f ⊆ Metric.ball (x₀ k) (R k / 2) ∧ h = poincareTestAct (poincareTrans a) f }
    have hS_zero : ∀ h : Fin (m + 1) → TestFn4D, (∀ k, h k ∈ S k) →
        ⟪Ψ, (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, h k)) : H)⟫_ℂ = 0 := by
      intro h hh
      choose f a hf hh_eq using hh
      have hheq : (fun k => (b k, α k, h k)) =
          fun k => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k)) :=
        funext fun k => by rw [hh_eq k]
      rw [hheq, evalPureStarWord_trans_eq_shiftedGapWordVec F.toPureWightmanField4D b α f a]
      obtain ⟨hcont, hbd⟩ := shiftedGapWordVec_tempered F b α f
      have hG_cont : Continuous fun ξ : Fin (m + 1) → Momentum =>
          ⟪Ψ, (shiftedGapWordVec F.toPureWightmanField4D b α f ξ : H)⟫_ℂ :=
        continuous_const.inner hcont
      have hG_bd : ∃ C' : ℝ, 0 ≤ C' ∧ ∃ deg : ℕ, ∀ ξ : Fin (m + 1) → Momentum,
          ‖⟪Ψ, (shiftedGapWordVec F.toPureWightmanField4D b α f ξ : H)⟫_ℂ‖ ≤ C' * (1 + ‖ξ‖) ^ deg := by
        rcases hbd with ⟨C, hC, deg, hCbd⟩
        exact ⟨‖Ψ‖ * C, mul_nonneg (norm_nonneg Ψ) hC, deg, fun ξ =>
          (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hCbd ξ) (norm_nonneg Ψ)).trans_eq (by ring))⟩
      have hsupp := snag_shiftedWord_fourierSupport F.toPureWightmanField4D b α f hcont hbd Ψ
      let δ : ℝ := ε / (((m + 1 : ℕ) : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      exact temperedDist_eq_zero_of_open_vanishing hG_cont hG_bd hsupp Metric.isOpen_ball
        ⟨0, Metric.mem_ball_self hδ⟩ (fun ξ hξ => by
          have hξk : ∀ k : Fin (m + 1), ξ k ∈ Metric.ball (0 : Momentum) δ := fun k => by
            rw [Metric.mem_ball, dist_zero_right] at hξ ⊢; exact (norm_le_pi_norm ξ k).trans_lt hξ
          obtain ⟨hgap, hbn⟩ := shiftGapConfig_prefixSum_multi hε hξk
          rw [← hgap, ← evalPureStarWord_trans_eq_shiftedGapWordVec]
          exact horth _ fun k => support_trans_ball_sub (hball k) (hf k)
            ((hbn k).trans_le (Finset.inf'_le (f := fun j : Fin (m + 1) => R j / 2) (Finset.mem_univ k))))
        (shiftGapConfig a)
    have hspan_zero : ∀ g ∈ Set.univ.pi (fun k : Fin (m + 1) => (Submodule.span ℂ (S k) : Set TestFn4D)),
        ⟪Ψ, (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, g k)) : H)⟫_ℂ = 0 :=
      fun g hg => multilinear_orth_span (innerSL ℂ Ψ).toLinearMap
        (evalPureStarWordMLM F.toPureWightmanField4D b α) S hS_zero g fun k => hg k trivial
    have hdense_pi : Dense (Set.univ.pi fun k : Fin (m + 1) => (Submodule.span ℂ (S k) : Set TestFn4D)) :=
      dense_pi Set.univ fun k _ => hdense k
    have hcont : Continuous fun g : Fin (m + 1) → TestFn4D =>
        ⟪Ψ, (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, g k)) : H)⟫_ℂ :=
      continuous_const.inner (evalPureStarWord_joint_bound F b α).2
    intro g
    exact (isClosed_eq hcont continuous_const).closure_subset
      (closure_mono hspan_zero (hdense_pi.closure_eq.symm ▸ Set.mem_univ g))

/-! ### Section 2: Uniform Jost Double-Ordering Lemma for Spacelike Pairs `(y₀, z₀)` -/

private lemma jost_pairwise_spacelike {m : ℕ} {cfg : Fin (m + 1) → Momentum}
    (hjost : IsJostPoint m (fun j : Fin m => cfg j.succ - cfg j.castSucc))
    {i j : Fin (m + 1)} (hij : i ≠ j) : (cfg i - cfg j) ∈ SpacelikeSet := by
  have hlt_case (a b : Fin (m + 1)) (hab : a < b) : (cfg b - cfg a) ∈ SpacelikeSet := by
    have htel : cfg b - cfg a =
        ∑ r : Fin m, if a.1 ≤ r.1 ∧ r.1 < b.1 then (cfg r.succ - cfg r.castSucc) else 0 := by
      have hrec : ∀ t (ht : t ≤ m), a.1 ≤ t →
          cfg ⟨t, Nat.lt_succ_of_le ht⟩ - cfg a =
            ∑ r : Fin m, if a.1 ≤ r.1 ∧ r.1 < t then (cfg r.succ - cfg r.castSucc) else 0 := by
        intro t ht hat; induction t with
        | zero => rw [show a = ⟨0, Nat.zero_lt_succ m⟩ from Fin.ext (Nat.le_zero.mp hat)]; simp
        | succ t ih =>
          by_cases heq : a.1 = t + 1
          · rw [show a = ⟨t + 1, Nat.lt_succ_of_le ht⟩ from Fin.ext heq, sub_self]
            symm; exact Finset.sum_eq_zero fun r _ => if_neg (by dsimp; omega)
          · have hsplit (r : Fin m) :
                (if a.1 ≤ r.1 ∧ r.1 < t + 1 then (cfg r.succ - cfg r.castSucc) else 0) =
                  (if a.1 ≤ r.1 ∧ r.1 < t then (cfg r.succ - cfg r.castSucc) else 0) +
                  if r = ⟨t, by omega⟩ then (cfg r.succ - cfg r.castSucc) else 0 := by
              by_cases hr : r = ⟨t, by omega⟩
              · subst hr; simp [show a.1 ≤ t by omega]
              · rw [if_neg hr, add_zero]; have : r.1 ≠ t := fun h => hr (Fin.ext h)
                split_ifs <;> first | rfl | omega
            simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
            rw [← ih (by omega) (by omega)]
            change cfg ⟨t + 1, by omega⟩ - cfg a =
              (cfg ⟨t, by omega⟩ - cfg a) + (cfg ⟨t + 1, by omega⟩ - cfg ⟨t, by omega⟩)
            abel
      exact hrec b.1 (by omega) (Fin.le_of_lt hab)
    let c : Fin m → ℝ := fun r => if a.1 ≤ r.1 ∧ r.1 < b.1 then 1 else 0
    have hsum : ∑ r : Fin m, c r • (cfg r.succ - cfg r.castSucc) = cfg b - cfg a := by
      rw [htel]; exact Finset.sum_congr rfl fun r _ => by dsimp [c]; split_ifs <;> simp
    have hq := hjost c (fun r => by dsimp [c]; split_ifs <;> norm_num) ⟨⟨a.1, by omega⟩, by simp [c, Fin.lt_def.mp hab]⟩
    rw [hsum] at hq; change minkNormSq (cfg b - cfg a) < 0; rwa [minkNormSq_eq]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · change minkNormSq (cfg i - cfg j) < 0
    rw [show minkNormSq (cfg i - cfg j) = minkNormSq (cfg j - cfg i) by simp [minkNormSq_eq]; ring]
    exact hlt_case i j hlt
  · exact hlt_case j i hgt

/-- **Uniform Jost Double-Ordering Lemma:**
For every spacelike pair `(y₀, z₀)`, there exists a radius `δ > 0` (independent of `k`) such that
for EVERY `k : ℕ`, there exists `x : Fin k → Momentum` with the property that whenever
`∀ j, x' j ∈ Metric.ball (x j) δ`, `y ∈ Metric.ball y₀ δ`, and `z ∈ Metric.ball z₀ δ`, BOTH
`(x', y, z)` and `(x', z, y)` are Jost configurations AND all `k + 2` coordinates are pairwise
strictly spacelike separated. -/
theorem exists_jost_points_both_orders {y₀ z₀ : Momentum} (hsp : (y₀ - z₀) ∈ SpacelikeSet) :
    ∃ δ > 0, ∀ (k : ℕ), ∃ x : Fin k → Momentum,
      ∀ (x' : Fin k → Momentum) (y z : Momentum),
        (∀ j, x' j ∈ Metric.ball (x j) δ) → y ∈ Metric.ball y₀ δ → z ∈ Metric.ball z₀ δ →
        let cfg1 : Fin (k + 2) → Momentum :=
          fun i => if hi : i.1 < k then x' ⟨i.1, hi⟩ else if i.1 = k then y else z
        let cfg2 : Fin (k + 2) → Momentum :=
          fun i => if hi : i.1 < k then x' ⟨i.1, hi⟩ else if i.1 = k then z else y
        IsJostPoint (k + 1) (fun j : Fin (k + 1) => cfg1 j.succ - cfg1 j.castSucc) ∧
        IsJostPoint (k + 1) (fun j : Fin (k + 1) => cfg2 j.succ - cfg2 j.castSucc) ∧
        (∀ i j : Fin (k + 2), i ≠ j → (cfg1 i - cfg1 j) ∈ SpacelikeSet) := by
  have hsp' : (z₀ - y₀) ∈ SpacelikeSet := by
    change minkNormSq (z₀ - y₀) < 0
    rw [show minkNormSq (z₀ - y₀) = minkNormSq (y₀ - z₀) by simp [minkNormSq_eq]; ring]
    exact hsp
  obtain ⟨A, hA⟩ := sl2Act_tachyonic_transitive hsp'
  set r : ℝ := Real.sqrt (-minkNormSq (z₀ - y₀))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hsp')
  let L : Momentum →L[ℝ] Momentum := (sl2ActCLE A⁻¹).toContinuousLinearMap
  let δ : ℝ := (r / 16) / (2 * (‖L‖ + 1))
  have hδ_pos : 0 < δ := by
    have : 0 < ‖L‖ + 1 := by linarith [norm_nonneg L]
    positivity
  have hL_err : ∀ v : Momentum, ‖v‖ < 2 * δ → ∀ μ : Fin 4, |sl2Act A⁻¹ v μ| < r / 16 := by
    intro v hv μ
    have h1 : ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
    have h2 : ‖L‖ * ‖v‖ < (‖L‖ + 1) * (2 * δ) := by
      by_cases hL0 : ‖L‖ = 0
      · rw [hL0, zero_mul, zero_add, one_mul]; positivity
      · exact mul_lt_mul' (by linarith) hv (norm_nonneg v) (by linarith [norm_nonneg L])
    have h3 : (‖L‖ + 1) * (2 * δ) = r / 16 := by
      dsimp only [δ]; have : ‖L‖ + 1 ≠ 0 := by linarith [norm_nonneg L]
      field_simp
    have h4 : |L v μ| ≤ ‖L v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (L v) μ
    change |L v μ| < r / 16; linarith
  have hAinv_zy : sl2Act A⁻¹ (z₀ - y₀) = ![0, 0, 0, r] := by
    rw [← hA, ← sl2Act_mul, inv_mul_cancel, sl2Act_one]; rfl
  let e₁ : Momentum := (4 * r) • sl2Act A ![0, 1, 0, 0]
  have hAinv_e1 : sl2Act A⁻¹ e₁ = ![0, 4 * r, 0, 0] := by
    dsimp only [e₁]; rw [sl2Act_smul, ← sl2Act_mul, inv_mul_cancel, sl2Act_one]
    ext μ; fin_cases μ <;> simp
  refine ⟨δ, hδ_pos, fun k => ?_⟩
  let x : Fin k → Momentum := fun j => y₀ - ((k - j.1 : ℕ) : ℝ) • e₁
  refine ⟨x, fun x' y z hx' hy hz => ?_⟩
  let cfg1 : Fin (k + 2) → Momentum :=
    fun i => if hi : i.1 < k then x' ⟨i.1, hi⟩ else if i.1 = k then y else z
  let cfg2 : Fin (k + 2) → Momentum :=
    fun i => if hi : i.1 < k then x' ⟨i.1, hi⟩ else if i.1 = k then z else y
  let cfg1_0 : Fin (k + 2) → Momentum :=
    fun i => if hi : i.1 < k then x ⟨i.1, hi⟩ else if i.1 = k then y₀ else z₀
  let cfg2_0 : Fin (k + 2) → Momentum :=
    fun i => if hi : i.1 < k then x ⟨i.1, hi⟩ else if i.1 = k then z₀ else y₀
  have hpert1 (i : Fin (k + 2)) : ‖cfg1 i - cfg1_0 i‖ < δ := by
    dsimp only [cfg1, cfg1_0]; split_ifs with h1 h2
    · simpa [Metric.mem_ball, dist_eq_norm] using hx' ⟨i.1, h1⟩
    · simpa [Metric.mem_ball, dist_eq_norm] using hy
    · simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hpert2 (i : Fin (k + 2)) : ‖cfg2 i - cfg2_0 i‖ < δ := by
    dsimp only [cfg2, cfg2_0]; split_ifs with h1 h2
    · simpa [Metric.mem_ball, dist_eq_norm] using hx' ⟨i.1, h1⟩
    · simpa [Metric.mem_ball, dist_eq_norm] using hz
    · simpa [Metric.mem_ball, dist_eq_norm] using hy
  have herr_diff {a b : Momentum} {a₀ b₀ : Momentum} (ha : ‖a - a₀‖ < δ) (hb : ‖b - b₀‖ < δ) :
      ∀ μ : Fin 4, |sl2Act A⁻¹ (a - b) μ - sl2Act A⁻¹ (a₀ - b₀) μ| < r / 16 := fun μ => by
    have hsub : sl2Act A⁻¹ (a - b) - sl2Act A⁻¹ (a₀ - b₀) = sl2Act A⁻¹ ((a - a₀) - (b - b₀)) := by
      change sl2ActCLE A⁻¹ (a - b) - sl2ActCLE A⁻¹ (a₀ - b₀) = sl2ActCLE A⁻¹ ((a - a₀) - (b - b₀))
      rw [← map_sub]; congr 1; abel
    have hnorm : ‖(a - a₀) - (b - b₀)‖ < 2 * δ := by
      calc ‖(a - a₀) - (b - b₀)‖ ≤ ‖a - a₀‖ + ‖b - b₀‖ := norm_sub_le _ _
        _ < δ + δ := add_lt_add ha hb
        _ = 2 * δ := by ring
    have h1 := hL_err _ hnorm μ
    rw [← congr_fun hsub μ] at h1
    simpa [Pi.sub_apply] using h1
  have hdiff1_0 (j : Fin (k + 1)) :
      sl2Act A⁻¹ (cfg1_0 j.succ - cfg1_0 j.castSucc) =
        if j.1 < k then ![0, 4 * r, 0, 0] else ![0, 0, 0, r] := by
    by_cases hj : j.1 < k
    · rw [if_pos hj]
      have hcast : cfg1_0 j.castSucc = x ⟨j.1, hj⟩ := by simp [cfg1_0, hj]
      by_cases hsucc : j.1 + 1 < k
      · rw [show cfg1_0 j.succ = x ⟨j.1 + 1, hsucc⟩ by simp [cfg1_0, hsucc], hcast]
        have hsub : x ⟨j.1 + 1, hsucc⟩ - x ⟨j.1, hj⟩ = e₁ := by
          dsimp only [x]; have hnat : ((k - j.1 : ℕ) : ℝ) - ((k - (j.1 + 1) : ℕ) : ℝ) = 1 := by
            have : k - j.1 = (k - (j.1 + 1)) + 1 := by omega
            rw [this]; push_cast; ring
          calc y₀ - ((k - (j.1 + 1) : ℕ) : ℝ) • e₁ - (y₀ - ((k - j.1 : ℕ) : ℝ) • e₁)
              = (((k - j.1 : ℕ) : ℝ) - ((k - (j.1 + 1) : ℕ) : ℝ)) • e₁ := by rw [sub_smul]; abel
            _ = e₁ := by rw [hnat, one_smul]
        rw [hsub, hAinv_e1]
      · rw [show cfg1_0 j.succ = y₀ by simp [cfg1_0, show j.1 + 1 = k by omega], hcast]
        have hsub : y₀ - x ⟨j.1, hj⟩ = e₁ := by dsimp only [x]; rw [show k - j.1 = 1 by omega]; simp
        rw [hsub, hAinv_e1]
    · rw [if_neg hj]
      rw [show cfg1_0 j.castSucc = y₀ by simp [cfg1_0, show j.1 = k by omega],
        show cfg1_0 j.succ = z₀ by simp [cfg1_0, show ¬ j.1 + 1 < k by omega, show j.1 + 1 ≠ k by omega], hAinv_zy]
  have hdiff2_0 (j : Fin (k + 1)) :
      sl2Act A⁻¹ (cfg2_0 j.succ - cfg2_0 j.castSucc) =
        if j.1 + 1 < k then ![0, 4 * r, 0, 0] else if j.1 < k then ![0, 4 * r, 0, r] else ![0, 0, 0, -r] := by
    by_cases hsucc : j.1 + 1 < k
    · rw [if_pos hsucc]; have hj : j.1 < k := by omega
      rw [show cfg2_0 j.castSucc = x ⟨j.1, hj⟩ by simp [cfg2_0, hj],
        show cfg2_0 j.succ = x ⟨j.1 + 1, hsucc⟩ by simp [cfg2_0, hsucc]]
      have hsub : x ⟨j.1 + 1, hsucc⟩ - x ⟨j.1, hj⟩ = e₁ := by
        dsimp only [x]; have hnat : ((k - j.1 : ℕ) : ℝ) - ((k - (j.1 + 1) : ℕ) : ℝ) = 1 := by
          have : k - j.1 = (k - (j.1 + 1)) + 1 := by omega
          rw [this]; push_cast; ring
        calc y₀ - ((k - (j.1 + 1) : ℕ) : ℝ) • e₁ - (y₀ - ((k - j.1 : ℕ) : ℝ) • e₁)
            = (((k - j.1 : ℕ) : ℝ) - ((k - (j.1 + 1) : ℕ) : ℝ)) • e₁ := by rw [sub_smul]; abel
          _ = e₁ := by rw [hnat, one_smul]
      rw [hsub, hAinv_e1]
    · rw [if_neg hsucc]; by_cases hj : j.1 < k
      · rw [if_pos hj]
        rw [show cfg2_0 j.castSucc = x ⟨j.1, hj⟩ by simp [cfg2_0, hj],
          show cfg2_0 j.succ = z₀ by simp [cfg2_0, show j.1 + 1 = k by omega]]
        have hsub : z₀ - x ⟨j.1, hj⟩ = e₁ + (z₀ - y₀) := by dsimp only [x]; rw [show k - j.1 = 1 by omega]; simp; abel
        rw [hsub, sl2Act_add, hAinv_e1, hAinv_zy]; ext μ; fin_cases μ <;> simp
      · rw [if_neg hj]
        rw [show cfg2_0 j.castSucc = z₀ by simp [cfg2_0, show j.1 = k by omega],
          show cfg2_0 j.succ = y₀ by simp [cfg2_0, show ¬ j.1 + 1 < k by omega, show j.1 + 1 ≠ k by omega],
          show y₀ - z₀ = -(z₀ - y₀) by abel, sl2Act_neg, hAinv_zy]
        ext μ; fin_cases μ <;> simp
  have hjost1 : IsJostPoint (k + 1) (fun j : Fin (k + 1) => cfg1 j.succ - cfg1 j.castSucc) := by
    intro c hc_nn ⟨j₀, hj₀⟩
    set W : Momentum := sl2Act A⁻¹ (∑ j : Fin (k + 1), c j • (cfg1 j.succ - cfg1 j.castSucc))
    rw [show minkowskiQuad (∑ j, c j • (cfg1 j.succ - cfg1 j.castSucc)) =
        minkNormSq (∑ j, c j • (cfg1 j.succ - cfg1 j.castSucc)) from (minkNormSq_eq _).symm,
      ← sl2Act_preserves_minkNormSq A⁻¹, minkNormSq_eq]
    have hW_eq (μ : Fin 4) : W μ = ∑ j : Fin (k + 1), c j * sl2Act A⁻¹ (cfg1 j.succ - cfg1 j.castSucc) μ := by
      change (sl2ActCLE A⁻¹ (∑ j : Fin (k + 1), c j • (cfg1 j.succ - cfg1 j.castSucc))) μ = _
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by change (sl2Act A⁻¹ (c j • _)) μ = _; rw [sl2Act_smul]; rfl
    set S : ℝ := ∑ j : Fin (k + 1), if j.1 < k then c j else 0
    set t : ℝ := c ⟨k, Nat.lt_succ_self k⟩
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ => by split_ifs; exact hc_nn j; exact le_rfl
    have ht_nn : 0 ≤ t := hc_nn _
    have hSt_eq : S + t = ∑ j : Fin (k + 1), c j := by
      have hsplit (j : Fin (k + 1)) : c j = (if j.1 < k then c j else 0) + if j = ⟨k, Nat.lt_succ_self k⟩ then c j else 0 := by
        by_cases hj : j = ⟨k, Nat.lt_succ_self k⟩
        · subst hj; simp
        · have : j.1 < k := by have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
          simp [hj, this]
      conv_rhs => rw [Finset.sum_congr rfl fun j _ => hsplit j]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [S, t]
    have hSt_pos : 0 < S + t := by
      rw [hSt_eq]; exact lt_of_lt_of_le hj₀ (Finset.single_le_sum (fun j _ => hc_nn j) (Finset.mem_univ j₀))
    have hW0 : |W 0| < (r / 16) * (S + t) := by
      rw [hW_eq 0, hSt_eq, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩)
      · rw [abs_mul, abs_of_nonneg (hc_nn j), mul_comm]
        have herr := herr_diff (hpert1 j.succ) (hpert1 j.castSucc) 0
        rw [hdiff1_0 j] at herr
        have h0 : (if j.1 < k then (![0, 4 * r, 0, 0] : Momentum) else ![0, 0, 0, r]) 0 = 0 := by split_ifs <;> rfl
        rw [h0, sub_zero] at herr
        exact mul_le_mul_of_nonneg_right herr.le (hc_nn j)
      · rw [abs_mul, abs_of_nonneg (hc_nn j₀), mul_comm]
        have herr := herr_diff (hpert1 j₀.succ) (hpert1 j₀.castSucc) 0
        rw [hdiff1_0 j₀] at herr
        have h0 : (if j₀.1 < k then (![0, 4 * r, 0, 0] : Momentum) else ![0, 0, 0, r]) 0 = 0 := by split_ifs <;> rfl
        rw [h0, sub_zero] at herr
        exact mul_lt_mul_of_pos_right herr hj₀
    have hW1 : (63 / 16) * r * S - (1 / 16) * r * t ≤ W 1 := by
      rw [hW_eq 1]
      have hterm (j : Fin (k + 1)) :
          (if j.1 < k then (63 / 16) * r * c j else -(1 / 16) * r * c j) ≤
            c j * sl2Act A⁻¹ (cfg1 j.succ - cfg1 j.castSucc) 1 := by
        have herr := (abs_lt.mp (herr_diff (hpert1 j.succ) (hpert1 j.castSucc) 1)).1
        rw [hdiff1_0 j] at herr
        by_cases hj : j.1 < k
        · simp only [hj, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero] at herr ⊢; nlinarith [hc_nn j]
        · simp only [hj, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero] at herr ⊢; nlinarith [hc_nn j]
      refine le_trans ?_ (Finset.sum_le_sum fun j _ => hterm j)
      have hsum_eq : ∑ j : Fin (k + 1), (if j.1 < k then (63 / 16) * r * c j else -(1 / 16) * r * c j) =
          (63 / 16) * r * S - (1 / 16) * r * t := by
        have hsp (j : Fin (k + 1)) :
            (if j.1 < k then (63 / 16) * r * c j else -(1 / 16) * r * c j) =
              (63 / 16) * r * (if j.1 < k then c j else 0) +
                if j = ⟨k, Nat.lt_succ_self k⟩ then -(1 / 16) * r * c j else 0 := by
          by_cases hj : j = ⟨k, Nat.lt_succ_self k⟩
          · subst hj; simp
          · have : j.1 < k := by have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
            simp [hj, this]
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, S, t]; ring
      exact hsum_eq.ge
    have hW3 : (15 / 16) * r * t - (1 / 16) * r * S ≤ W 3 := by
      rw [hW_eq 3]
      have hterm (j : Fin (k + 1)) :
          (if j.1 < k then -(1 / 16) * r * c j else (15 / 16) * r * c j) ≤
            c j * sl2Act A⁻¹ (cfg1 j.succ - cfg1 j.castSucc) 3 := by
        have herr := (abs_lt.mp (herr_diff (hpert1 j.succ) (hpert1 j.castSucc) 3)).1
        rw [hdiff1_0 j] at herr
        by_cases hj : j.1 < k
        · simp only [hj, ↓reduceIte, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at herr ⊢; nlinarith [hc_nn j]
        · simp only [hj, ↓reduceIte, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at herr ⊢; nlinarith [hc_nn j]
      refine le_trans ?_ (Finset.sum_le_sum fun j _ => hterm j)
      have hsum_eq : ∑ j : Fin (k + 1), (if j.1 < k then -(1 / 16) * r * c j else (15 / 16) * r * c j) =
          (15 / 16) * r * t - (1 / 16) * r * S := by
        have hsp (j : Fin (k + 1)) :
            (if j.1 < k then -(1 / 16) * r * c j else (15 / 16) * r * c j) =
              -(1 / 16) * r * (if j.1 < k then c j else 0) +
                if j = ⟨k, Nat.lt_succ_self k⟩ then (15 / 16) * r * c j else 0 := by
          by_cases hj : j = ⟨k, Nat.lt_succ_self k⟩
          · subst hj; simp
          · have : j.1 < k := by have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
            simp [hj, this]
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, S, t]; ring
      exact hsum_eq.ge
    by_cases hcase : t ≤ 4 * S
    · have hlt : |W 0| < W 1 := by nlinarith
      have hsq : W 0 ^ 2 < W 1 ^ 2 := by rw [← sq_abs (W 0)]; nlinarith [abs_nonneg (W 0)]
      nlinarith [sq_nonneg (W 2), sq_nonneg (W 3)]
    · have hlt : |W 0| < W 3 := by nlinarith
      have hsq : W 0 ^ 2 < W 3 ^ 2 := by rw [← sq_abs (W 0)]; nlinarith [abs_nonneg (W 0)]
      nlinarith [sq_nonneg (W 1), sq_nonneg (W 2)]
  have hjost2 : IsJostPoint (k + 1) (fun j : Fin (k + 1) => cfg2 j.succ - cfg2 j.castSucc) := by
    intro c hc_nn ⟨j₀, hj₀⟩
    set W : Momentum := sl2Act A⁻¹ (∑ j : Fin (k + 1), c j • (cfg2 j.succ - cfg2 j.castSucc))
    rw [show minkowskiQuad (∑ j, c j • (cfg2 j.succ - cfg2 j.castSucc)) =
        minkNormSq (∑ j, c j • (cfg2 j.succ - cfg2 j.castSucc)) from (minkNormSq_eq _).symm,
      ← sl2Act_preserves_minkNormSq A⁻¹, minkNormSq_eq]
    have hW_eq (μ : Fin 4) : W μ = ∑ j : Fin (k + 1), c j * sl2Act A⁻¹ (cfg2 j.succ - cfg2 j.castSucc) μ := by
      change (sl2ActCLE A⁻¹ (∑ j : Fin (k + 1), c j • (cfg2 j.succ - cfg2 j.castSucc))) μ = _
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by change (sl2Act A⁻¹ (c j • _)) μ = _; rw [sl2Act_smul]; rfl
    set S : ℝ := ∑ j : Fin (k + 1), if j.1 < k then c j else 0
    set t : ℝ := c ⟨k, Nat.lt_succ_self k⟩
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ => by split_ifs; exact hc_nn j; exact le_rfl
    have ht_nn : 0 ≤ t := hc_nn _
    have hSt_eq : S + t = ∑ j : Fin (k + 1), c j := by
      have hsplit (j : Fin (k + 1)) : c j = (if j.1 < k then c j else 0) + if j = ⟨k, Nat.lt_succ_self k⟩ then c j else 0 := by
        by_cases hj : j = ⟨k, Nat.lt_succ_self k⟩
        · subst hj; simp
        · have : j.1 < k := by have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
          simp [hj, this]
      conv_rhs => rw [Finset.sum_congr rfl fun j _ => hsplit j]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [S, t]
    have hSt_pos : 0 < S + t := by
      rw [hSt_eq]; exact lt_of_lt_of_le hj₀ (Finset.single_le_sum (fun j _ => hc_nn j) (Finset.mem_univ j₀))
    have hW0 : |W 0| < (r / 16) * (S + t) := by
      rw [hW_eq 0, hSt_eq, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩)
      · rw [abs_mul, abs_of_nonneg (hc_nn j), mul_comm]
        have herr := herr_diff (hpert2 j.succ) (hpert2 j.castSucc) 0
        rw [hdiff2_0 j] at herr
        have h0 : (if j.1 + 1 < k then (![0, 4 * r, 0, 0] : Momentum)
            else if j.1 < k then ![0, 4 * r, 0, r] else ![0, 0, 0, -r]) 0 = 0 := by split_ifs <;> rfl
        rw [h0, sub_zero] at herr
        exact mul_le_mul_of_nonneg_right herr.le (hc_nn j)
      · rw [abs_mul, abs_of_nonneg (hc_nn j₀), mul_comm]
        have herr := herr_diff (hpert2 j₀.succ) (hpert2 j₀.castSucc) 0
        rw [hdiff2_0 j₀] at herr
        have h0 : (if j₀.1 + 1 < k then (![0, 4 * r, 0, 0] : Momentum)
            else if j₀.1 < k then ![0, 4 * r, 0, r] else ![0, 0, 0, -r]) 0 = 0 := by split_ifs <;> rfl
        rw [h0, sub_zero] at herr
        exact mul_lt_mul_of_pos_right herr hj₀
    have hW1 : (63 / 16) * r * S - (1 / 16) * r * t ≤ W 1 := by
      rw [hW_eq 1]
      have hterm (j : Fin (k + 1)) :
          (if j.1 < k then (63 / 16) * r * c j else -(1 / 16) * r * c j) ≤
            c j * sl2Act A⁻¹ (cfg2 j.succ - cfg2 j.castSucc) 1 := by
        have herr := (abs_lt.mp (herr_diff (hpert2 j.succ) (hpert2 j.castSucc) 1)).1
        rw [hdiff2_0 j] at herr
        by_cases h1 : j.1 + 1 < k
        · have hj : j.1 < k := by omega
          simp only [h1, hj, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero] at herr ⊢; nlinarith [hc_nn j]
        · by_cases hj : j.1 < k
          · simp only [h1, hj, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero] at herr ⊢; nlinarith [hc_nn j]
          · simp only [h1, hj, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero] at herr ⊢; nlinarith [hc_nn j]
      refine le_trans ?_ (Finset.sum_le_sum fun j _ => hterm j)
      have hsum_eq : ∑ j : Fin (k + 1), (if j.1 < k then (63 / 16) * r * c j else -(1 / 16) * r * c j) =
          (63 / 16) * r * S - (1 / 16) * r * t := by
        have hsp (j : Fin (k + 1)) :
            (if j.1 < k then (63 / 16) * r * c j else -(1 / 16) * r * c j) =
              (63 / 16) * r * (if j.1 < k then c j else 0) +
                if j = ⟨k, Nat.lt_succ_self k⟩ then -(1 / 16) * r * c j else 0 := by
          by_cases hj : j = ⟨k, Nat.lt_succ_self k⟩
          · subst hj; simp
          · have : j.1 < k := by have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
            simp [hj, this]
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, S, t]; ring
      exact hsum_eq.ge
    have hW3 : (15 / 16) * r * t - (17 / 16) * r * S ≤ -W 3 := by
      rw [hW_eq 3, ← Finset.sum_neg_distrib]
      have hterm (j : Fin (k + 1)) :
          (if j.1 < k then -(17 / 16) * r * c j else (15 / 16) * r * c j) ≤
            -(c j * sl2Act A⁻¹ (cfg2 j.succ - cfg2 j.castSucc) 3) := by
        have herr := (abs_lt.mp (herr_diff (hpert2 j.succ) (hpert2 j.castSucc) 3)).2
        rw [hdiff2_0 j] at herr
        by_cases h1 : j.1 + 1 < k
        · have hj : j.1 < k := by omega
          simp only [h1, hj, ↓reduceIte, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at herr ⊢; nlinarith [hc_nn j]
        · by_cases hj : j.1 < k
          · simp only [h1, hj, ↓reduceIte, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at herr ⊢; nlinarith [hc_nn j]
          · simp only [h1, hj, ↓reduceIte, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at herr ⊢; nlinarith [hc_nn j]
      refine le_trans ?_ (Finset.sum_le_sum fun j _ => hterm j)
      have hsum_eq : ∑ j : Fin (k + 1), (if j.1 < k then -(17 / 16) * r * c j else (15 / 16) * r * c j) =
          (15 / 16) * r * t - (17 / 16) * r * S := by
        have hsp (j : Fin (k + 1)) :
            (if j.1 < k then -(17 / 16) * r * c j else (15 / 16) * r * c j) =
              -(17 / 16) * r * (if j.1 < k then c j else 0) +
                if j = ⟨k, Nat.lt_succ_self k⟩ then (15 / 16) * r * c j else 0 := by
          by_cases hj : j = ⟨k, Nat.lt_succ_self k⟩
          · subst hj; simp
          · have : j.1 < k := by have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
            simp [hj, this]
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, S, t]; ring
      exact hsum_eq.ge
    by_cases hcase : t ≤ 4 * S
    · have hlt : |W 0| < W 1 := by nlinarith
      have hsq : W 0 ^ 2 < W 1 ^ 2 := by rw [← sq_abs (W 0)]; nlinarith [abs_nonneg (W 0)]
      nlinarith [sq_nonneg (W 2), sq_nonneg (W 3)]
    · have hlt : |W 0| < -W 3 := by nlinarith
      have hsq : W 0 ^ 2 < (-W 3) ^ 2 := by rw [← sq_abs (W 0)]; nlinarith [abs_nonneg (W 0)]
      nlinarith [sq_nonneg (W 1), sq_nonneg (W 2)]
  exact ⟨hjost1, hjost2, fun i j hij => jost_pairwise_spacelike hjost1 hij⟩

end
end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
