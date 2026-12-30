/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.WightmanPositivity

/-!
# Pointwise Bargmann–Hall–Wightman Adjacent-Swap Identity for Spacelike Separations

Defines the adjacent-swap difference map `swapDiff j : (Fin k → ℂ × ℂ) → (Fin k → ℂ × ℂ)`
induced by `Equiv.swap j.castSucc j.succ` on `(k + 1)` spacetime points, and proves
`bhwExtend2D_adjacent_swap_eq`: for EVERY `k : ℕ`, `j : Fin k`, real spacelike vector
`(Δt, Δx)` (`|Δt| < |Δx|`), and every `ζ : Fin k → ℂ × ℂ` with `ζ j = (I * Δt, Δx)` and
`ζ l ∈ euclidTube2D` for all `l ≠ j`:
1. `ζ ∈ ExtendedTube2D k` and `swapDiff j ζ ∈ ExtendedTube2D k`;
2. `bhwExtend2D (uncondTube hm hlam k) (swapDiff j ζ) = bhwExtend2D (uncondTube hm hlam k) ζ`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

section WightmanLocalityBase

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- Difference-variable transformation induced by swapping adjacent points `j.castSucc` and `j.succ`. -/
def swapDiff {k : ℕ} (j : Fin k) (z : Fin k → ℂ × ℂ) : Fin k → ℂ × ℂ := fun l =>
  if l = j then -z j
  else if l.1 + 1 = j.1 ∨ l.1 = j.1 + 1 then z l + z j
  else z l

/-- Real Euclidean version of `swapDiff`. -/
def swapDiffR {k : ℕ} (j : Fin k) (p : Fin k → ℝ × ℝ) : Fin k → ℝ × ℝ := fun l =>
  if l = j then (-(p j).1, -(p j).2)
  else if l.1 + 1 = j.1 ∨ l.1 = j.1 + 1 then ((p l).1 + (p j).1, (p l).2 + (p j).2)
  else p l

lemma swapDiff_differentiable {k : ℕ} (j : Fin k) : Differentiable ℂ (swapDiff j) :=
  differentiable_pi.mpr fun l => by
    unfold swapDiff
    split_ifs
    · exact (differentiable_apply j).neg
    · exact (differentiable_apply l).add (differentiable_apply j)
    · exact differentiable_apply l

lemma swapDiff_add {k : ℕ} (j : Fin k) (z₁ z₂ : Fin k → ℂ × ℂ) :
    swapDiff j (z₁ + z₂) = swapDiff j z₁ + swapDiff j z₂ := by
  funext l; dsimp only [swapDiff, Pi.add_apply]; split_ifs <;> ext <;> simp <;> ring

lemma swapDiff_smul {k : ℕ} (j : Fin k) (r : ℝ) (z : Fin k → ℂ × ℂ) :
    swapDiff j (r • z) = r • swapDiff j z := by
  funext l; dsimp only [swapDiff, Pi.smul_apply]; split_ifs <;> ext <;> simp [Complex.real_smul]

lemma rot2DCVec_swapDiff {k : ℕ} (j : Fin k) (α : ℂ) (z : Fin k → ℂ × ℂ) :
    rot2DCVec k α (swapDiff j z) = swapDiff j (rot2DCVec k α z) := by
  funext l; dsimp only [rot2DCVec, swapDiff]; split_ifs <;> ext <;> simp [rot2DC] <;> ring

lemma euclidDiffC_swap {k : ℕ} (j : Fin k) (x : Fin (k + 1) → ℝ × ℝ) :
    euclidDiffC (x ∘ Equiv.swap j.castSucc j.succ) = swapDiff j (euclidDiffC x) := by
  funext l
  have hne_cs : j.castSucc ≠ j.succ := fun h => by
    have := congr_arg Fin.val h; simp at this
  dsimp only [euclidDiffC, swapDiff, Function.comp_apply]
  by_cases hlj : l = j
  · subst hlj; rw [if_pos rfl, Equiv.swap_apply_right, Equiv.swap_apply_left]
    ext <;> simp
  · rw [if_neg hlj]
    by_cases hprev : l.1 + 1 = j.1
    · rw [if_pos (Or.inl hprev)]
      have h1 : l.succ = j.castSucc := Fin.ext (by simp [hprev])
      have h2 : l.castSucc ≠ j.castSucc := fun h => by have := congr_arg Fin.val h; simp at this; omega
      have h3 : l.castSucc ≠ j.succ := fun h => by have := congr_arg Fin.val h; simp at this; omega
      rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2 h3]
      ext <;> simp
    · by_cases hnext : l.1 = j.1 + 1
      · rw [if_pos (Or.inr hnext)]
        have h1 : l.castSucc = j.succ := Fin.ext (by simp [hnext])
        have h2 : l.succ ≠ j.castSucc := fun h => by have := congr_arg Fin.val h; simp at this; omega
        have h3 : l.succ ≠ j.succ := fun h => by have := congr_arg Fin.val h; simp at this; omega
        rw [h1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2 h3]
        ext <;> simp
      · rw [if_neg (not_or.mpr ⟨hprev, hnext⟩)]
        have h1 : l.succ ≠ j.castSucc := fun h => hprev (by simpa using congr_arg Fin.val h)
        have h2 : l.succ ≠ j.succ := fun h => hlj (Fin.ext (by have := congr_arg Fin.val h; simp at this; omega))
        have h3 : l.castSucc ≠ j.castSucc := fun h => hlj (Fin.ext (by simpa using congr_arg Fin.val h))
        have h4 : l.castSucc ≠ j.succ := fun h => hnext (by simpa using congr_arg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]

lemma rot2DC_real_mink_margin (θ Δt Δx : ℝ) :
    (rot2DC (θ : ℂ) (I * (Δt : ℂ), (Δx : ℂ))).1.re = -Real.sin θ * Δx ∧
    |(rot2DC (θ : ℂ) (I * (Δt : ℂ), (Δx : ℂ))).2.im| = |Real.sin θ * Δt| := by
  constructor
  · simp [rot2DC, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · simp [rot2DC, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- For `w₀ = (I * Δt, Δx)` spacelike (`|Δt| < |Δx|`) and all other coordinates in `euclidTube2D`,
both `ζ` and `swapDiff j ζ` lie in `ExtendedTube2D k`. -/
theorem spacelike_mem_extendedTube2D_pair {k : ℕ} (j : Fin k) {Δt Δx : ℝ} (hsp : |Δt| < |Δx|)
    {ζ : Fin k → ℂ × ℂ} (hj : ζ j = (I * (Δt : ℂ), (Δx : ℂ)))
    (hrem : ∀ l : Fin k, l ≠ j → ζ l ∈ euclidTube2D) :
    ζ ∈ ExtendedTube2D k ∧ swapDiff j ζ ∈ ExtendedTube2D k := by
  have hswap_rem (l : Fin k) (hl : l ≠ j) : swapDiff j ζ l ∈ euclidTube2D := by
    dsimp only [swapDiff]; rw [if_neg hl]
    split_ifs
    · rw [hj]
      have h1 : |(ζ l).2.im| < (ζ l).1.re := hrem l hl
      change |((ζ l).2 + (Δx : ℂ)).im| < ((ζ l).1 + I * (Δt : ℂ)).re
      simpa using h1
    · exact hrem l hl
  have hopen_rem : IsOpen {θ : ℝ | ∀ l : Fin k, l ≠ j →
      rot2DC (θ : ℂ) (ζ l) ∈ euclidTube2D ∧ rot2DC (θ : ℂ) (swapDiff j ζ l) ∈ euclidTube2D} := by
    have heq : {θ : ℝ | ∀ l : Fin k, l ≠ j →
        rot2DC (θ : ℂ) (ζ l) ∈ euclidTube2D ∧ rot2DC (θ : ℂ) (swapDiff j ζ l) ∈ euclidTube2D} =
        ⋂ l : {l : Fin k // l ≠ j},
          ((fun θ : ℝ => rot2DC (θ : ℂ) (ζ l.1)) ⁻¹' euclidTube2D ∩
           (fun θ : ℝ => rot2DC (θ : ℂ) (swapDiff j ζ l.1)) ⁻¹' euclidTube2D) := by
      ext θ; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun l => ?_
    have hcont (v : ℂ × ℂ) : Continuous (fun θ : ℝ => rot2DC (θ : ℂ) v) := by
      unfold rot2DC; fun_prop
    exact (isOpen_euclidTube2D.preimage (hcont _)).inter (isOpen_euclidTube2D.preimage (hcont _))
  have h0_mem : (0 : ℝ) ∈ {θ : ℝ | ∀ l : Fin k, l ≠ j →
      rot2DC (θ : ℂ) (ζ l) ∈ euclidTube2D ∧ rot2DC (θ : ℂ) (swapDiff j ζ l) ∈ euclidTube2D} :=
    fun l hl => by simpa [rot2DC_zero] using ⟨hrem l hl, hswap_rem l hl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_rem 0 h0_mem
  let s : ℝ := if 0 < Δx then 1 else -1
  have hsx : |Δt| < s * Δx := by
    dsimp only [s]; split_ifs with h
    · simpa [abs_of_pos h] using hsp
    · have hneg : Δx < 0 := lt_of_le_of_ne (not_lt.mp h) fun h0 => by
        rw [h0, abs_zero] at hsp; linarith [abs_nonneg Δt]
      simpa [abs_of_neg hneg] using hsp
  let θ : ℝ := min (r / 2) (Real.pi / 4)
  have hθ_pos : 0 < θ := lt_min (half_pos hr) (by positivity)
  have hθ_lt_pi : θ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have habs_s : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hmem_neg : -(s * θ) ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_mul, habs_s, one_mul,
      abs_of_pos hθ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hmem_pos : s * θ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, habs_s, one_mul,
      abs_of_pos hθ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hsin_s : Real.sin (s * θ) = s * Real.sin θ := by
    dsimp only [s]; split_ifs <;> simp
  constructor
  · refine ⟨((-(s * θ) : ℝ) : ℂ), fun l => ?_⟩
    by_cases hlj : l = j
    · subst hlj
      change |(rot2DC ((-(s * θ) : ℝ) : ℂ) (ζ l)).2.im| < (rot2DC ((-(s * θ) : ℝ) : ℂ) (ζ l)).1.re
      rw [hj, (rot2DC_real_mink_margin (-(s * θ)) Δt Δx).1, (rot2DC_real_mink_margin (-(s * θ)) Δt Δx).2,
        Real.sin_neg, hsin_s, neg_neg, neg_mul, abs_neg, abs_mul, abs_mul, habs_s, one_mul,
        abs_of_pos hsin_pos, show s * Real.sin θ * Δx = Real.sin θ * (s * Δx) by ring]
      exact mul_lt_mul_of_pos_left hsx hsin_pos
    · exact (hball hmem_neg l hlj).1
  · refine ⟨((s * θ : ℝ) : ℂ), fun l => ?_⟩
    by_cases hlj : l = j
    · subst hlj
      change |(rot2DC ((s * θ : ℝ) : ℂ) (swapDiff l ζ l)).2.im| < (rot2DC ((s * θ : ℝ) : ℂ) (swapDiff l ζ l)).1.re
      have hswj : swapDiff l ζ l = (I * ((-Δt : ℝ) : ℂ), ((-Δx : ℝ) : ℂ)) := by
        simp only [swapDiff, ↓reduceIte, hj]; ext <;> simp
      rw [hswj, (rot2DC_real_mink_margin (s * θ) (-Δt) (-Δx)).1, (rot2DC_real_mink_margin (s * θ) (-Δt) (-Δx)).2,
        hsin_s, mul_neg, abs_neg, abs_mul, abs_mul, habs_s, one_mul, abs_of_pos hsin_pos,
        show -(s * Real.sin θ) * -Δx = Real.sin θ * (s * Δx) by ring]
      exact mul_lt_mul_of_pos_left hsx hsin_pos
    · exact (hball hmem_pos l hlj).2

/-- Real Euclidean adjacent-swap agreement on the open box `τ l ∈ (9 R, 11 R)`, `|y l| < R` (`l ≠ j`)
and `τ j ∈ (R / 8, 3 R / 8)`, `|y j - s * R| < R / 8`. -/
theorem bhwExtend2D_adjacent_swap_realBox {k : ℕ} (j : Fin k) {R s : ℝ}
    (hR : 2 ≤ R) (hs : s = 1 ∨ s = -1)
    (τ y : Fin k → ℝ)
    (hτj : |τ j - R / 4| < R / 8) (hyj : |y j - s * R| < R / 8)
    (hrem : ∀ l : Fin k, l ≠ j → |τ l - 10 * R| < R ∧ |y l| < R) :
    let ζ : Fin k → ℂ × ℂ := fun l => ((τ l : ℂ), (y l : ℂ))
    bhwExtend2D (uncondTube hm hlam k) (swapDiff j ζ) = bhwExtend2D (uncondTube hm hlam k) ζ := by
  intro ζ
  let θ₀ : ℝ := s * (Real.pi / 4)
  have hcos : Real.cos θ₀ = Real.sqrt 2 / 2 := by
    dsimp only [θ₀]; rcases hs with rfl | rfl <;> simp [Real.cos_pi_div_four]
  have hsin : Real.sin θ₀ = s * (Real.sqrt 2 / 2) := by
    dsimp only [θ₀]; rcases hs with rfl | rfl <;> simp [Real.sin_pi_div_four]
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsqrt_pos : 0 < Real.sqrt 2 / 2 := by positivity
  have hτ_pos (l : Fin k) : 0 < τ l := by
    by_cases hlj : l = j
    · subst hlj; linarith [(abs_lt.mp hτj).1]
    · linarith [(abs_lt.mp (hrem l hlj).1).1]
  have hsw_pos (l : Fin k) : 0 < (rot2D θ₀ (swapDiffR j (fun r => (τ r, y r)) l)).1 := by
    dsimp only [rot2D, swapDiffR]
    by_cases hlj : l = j
    · subst hlj; rw [if_pos rfl, hcos, hsin]
      have h1 : -τ l + s * y l > R / 2 := by
        have ha := (abs_lt.mp hτj).2
        have hb : |s * y l - R| < R / 8 := by
          have : s * y l - R = s * (y l - s * R) := by rcases hs with rfl | rfl <;> ring
          rw [this, abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]; exact hyj
        linarith [(abs_lt.mp hb).1]
      nlinarith
    · rw [if_neg hlj]; split_ifs
      · rw [hcos, hsin]
        have h1 := (abs_lt.mp (hrem l hlj).1).1
        have h2 := abs_lt.mp (hrem l hlj).2
        have h3 := (abs_lt.mp hτj).1
        have h4 := abs_lt.mp hyj
        have hsy_l : s * y l < R := by rcases hs with rfl | rfl <;> linarith [h2.1, h2.2]
        have hsy_j : s * y j < 9 * R / 8 := by rcases hs with rfl | rfl <;> linarith [h4.1, h4.2]
        nlinarith
      · rw [hcos, hsin]
        have h1 := (abs_lt.mp (hrem l hlj).1).1
        have h2 := abs_lt.mp (hrem l hlj).2
        have hsy_l : s * y l < R := by rcases hs with rfl | rfl <;> linarith [h2.1, h2.2]
        nlinarith
  have hζ_mem : ζ ∈ ForwardTube2D k := fun l => by
    change |((y l : ℝ) : ℂ).im| < ((τ l : ℝ) : ℂ).re; simp [hτ_pos l]
  have hsw_rot_mem : rot2DCVec k (θ₀ : ℂ) (swapDiff j ζ) ∈ ForwardTube2D k := fun l => by
    have hr : rot2DC (θ₀ : ℂ) (swapDiff j ζ l) =
        (((rot2D θ₀ (swapDiffR j (fun r => (τ r, y r)) l)).1 : ℂ),
         ((rot2D θ₀ (swapDiffR j (fun r => (τ r, y r)) l)).2 : ℂ)) := by
      dsimp only [swapDiff, swapDiffR, ζ]; split_ifs <;>
        (ext <;> simp [rot2DC, rot2D, ← Complex.ofReal_cos, ← Complex.ofReal_sin])
    change |(rot2DC (θ₀ : ℂ) (swapDiff j ζ l)).2.im| < (rot2DC (θ₀ : ℂ) (swapDiff j ζ l)).1.re
    rw [hr]; simp [hsw_pos l]
  rw [bhwExtend2D_eq_of_mem (uncondTube_differentiableOn hm hlam k) (uncondTube_so2_invariant hm hlam k) hsw_rot_mem,
      bhwExtend2D_eq_on_tube (uncondTube_differentiableOn hm hlam k) (uncondTube_so2_invariant hm hlam k) hζ_mem]
  let U : Set (Fin k → ℂ × ℂ) := ForwardTube2D k ∩ (fun w => rot2DCVec k (θ₀ : ℂ) (swapDiff j w)) ⁻¹' ForwardTube2D k
  have hU_open : IsOpen U := (isOpen_forwardTube2D k).inter
    ((isOpen_forwardTube2D k).preimage ((rot2DCVec_differentiable_arg k (θ₀ : ℂ)).comp (swapDiff_differentiable j)).continuous)
  have hH1_cont : ContinuousOn (fun w => uncondTube hm hlam k (rot2DCVec k (θ₀ : ℂ) (swapDiff j w))) U :=
    (uncondTube_differentiableOn hm hlam k).continuousOn.comp
      ((rot2DCVec_differentiable_arg k (θ₀ : ℂ)).comp (swapDiff_differentiable j)).continuous.continuousOn fun _ hw => hw.2
  have hH2_cont : ContinuousOn (uncondTube hm hlam k) U :=
    (uncondTube_differentiableOn hm hlam k).continuousOn.mono Set.inter_subset_left
  have hlim1 := tendsto_euclid_bump_integral hU_open hH1_cont τ y ⟨hζ_mem, hsw_rot_mem⟩
  have hlim2 := tendsto_euclid_bump_integral hU_open hH2_cont τ y ⟨hζ_mem, hsw_rot_mem⟩
  have hmin_pos : 0 < min (Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ τ)
      (Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ fun l => (rot2D θ₀ (swapDiffR j (fun r => (τ r, y r)) l)).1) :=
    lt_min ((Finset.lt_inf'_iff _).mpr fun l _ => hτ_pos l) ((Finset.lt_inf'_iff _).mpr fun l _ => hsw_pos l)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / min (Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ τ)
      (Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ fun l => (rot2D θ₀ (swapDiffR j (fun r => (τ r, y r)) l)).1))
  have hev_eq : ∀ᶠ n : ℕ in atTop,
      (let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
       ∫ x : Fin (k + 1) → ℝ × ℝ,
         (∏ i : Fin (k + 1), (((gevreyScaledBump ε hε).fn.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) *
           uncondTube hm hlam k (rot2DCVec k (θ₀ : ℂ) (swapDiff j (euclidDiffC x)))) =
      (let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
       ∫ x : Fin (k + 1) → ℝ × ℝ,
         (∏ i : Fin (k + 1), (((gevreyScaledBump ε hε).fn.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) *
           uncondTube hm hlam k (euclidDiffC x)) := by
    refine eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
    dsimp only
    let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have hε : 0 < ε := by dsimp only [ε]; positivity
    let ρ : TestFnR2 := (gevreyScaledBump ε hε).fn
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap j.castSucc j.succ
    let g₁ (i : Fin (k + 1)) : TestFnR2 := ρ.translate (cumEuclidPt τ y i)
    let g₂ (i : Fin (k + 1)) : TestFnR2 := (g₁ (σ i)).rotate θ₀
    have hε_small (l : Fin k) : 2 * ε < τ l ∧ 2 * ε < (rot2D θ₀ (swapDiffR j (fun r => (τ r, y r)) l)).1 := by
      have h1 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 := (div_lt_iff₀ hmin_pos).mp (lt_of_lt_of_le hN₀ h1)
      have h4 : 2 * ε < min (Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ τ)
          (Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ fun l => (rot2D θ₀ (swapDiffR j (fun r => (τ r, y r)) l)).1) := by
        dsimp only [ε]; rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
      exact ⟨lt_of_lt_of_le (lt_of_lt_of_le h4 (min_le_left _ _)) (Finset.inf'_le _ (Finset.mem_univ l)),
        lt_of_lt_of_le (lt_of_lt_of_le h4 (min_le_right _ _))
          (Finset.inf'_le (f := fun l => (rot2D θ₀ (swapDiffR j (fun r => (τ r, y r)) l)).1) (Finset.mem_univ l))⟩
    have hord1 : ∀ x : Fin (k + 1) → ℝ × ℝ, (∀ i, x i ∈ tsupport (g₁ i).toFun) →
        ∀ l : Fin k, (x l.castSucc).1 < (x l.succ).1 := fun x hx l => by
      have habs (i : Fin (k + 1)) : |(x i).1 - (cumEuclidPt τ y i).1| ≤ ε / 2 :=
        (closure_minimal (fun u hu => (gevreyScaledBump_abs_le_half hε hu).1)
          (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const)) (hx i)
      have hcd := (cumEuclidPt_diff τ y l).1
      linarith [(abs_le.mp (habs l.succ)).1, (abs_le.mp (habs l.castSucc)).2, (hε_small l).1]
    have hord2 : ∀ x : Fin (k + 1) → ℝ × ℝ, (∀ i, x i ∈ tsupport (g₂ i).toFun) →
        ∀ l : Fin k, (x l.castSucc).1 < (x l.succ).1 := fun x hx l => by
      have habs (i : Fin (k + 1)) : |(x i).1 - (rot2D θ₀ (cumEuclidPt τ y (σ i))).1| ≤ ε :=
        (closure_minimal (fun u hu => by
          have hraw := gevreyScaledBump_abs_le_half hε hu
          have hdiff : u.1 - (rot2D θ₀ (cumEuclidPt τ y (σ i))).1 =
              Real.cos θ₀ * ((rot2D (-θ₀) u).1 - (cumEuclidPt τ y (σ i)).1) -
              Real.sin θ₀ * ((rot2D (-θ₀) u).2 - (cumEuclidPt τ y (σ i)).2) := by
            have hu_eq : u.1 = (rot2D θ₀ (rot2D (-θ₀) u)).1 := congr_arg Prod.fst (rot2D_neg_cancel θ₀ u).symm
            rw [hu_eq]; simp [rot2D]; ring
          change |u.1 - (rot2D θ₀ (cumEuclidPt τ y (σ i))).1| ≤ ε
          rw [hdiff]
          calc |_ - _| ≤ |Real.cos θ₀| * |(rot2D (-θ₀) u).1 - (cumEuclidPt τ y (σ i)).1| +
                |Real.sin θ₀| * |(rot2D (-θ₀) u).2 - (cumEuclidPt τ y (σ i)).2| := by
                  rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
            _ ≤ 1 * (ε / 2) + 1 * (ε / 2) := add_le_add
                (mul_le_mul (Real.abs_cos_le_one θ₀) hraw.1 (abs_nonneg _) zero_le_one)
                (mul_le_mul (Real.abs_sin_le_one θ₀) hraw.2 (abs_nonneg _) zero_le_one)
            _ = ε := by ring)
          (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const)) (hx i)
      have hcd : (rot2D θ₀ (cumEuclidPt τ y (σ l.succ))).1 - (rot2D θ₀ (cumEuclidPt τ y (σ l.castSucc))).1 =
          (rot2D θ₀ (swapDiffR j (fun r => (τ r, y r)) l)).1 := by
        have hc := congr_fun (euclidDiffC_swap j (cumEuclidPt τ y)) l
        have h1 : (((cumEuclidPt τ y (σ l.succ)).1 - (cumEuclidPt τ y (σ l.castSucc)).1 : ℝ) : ℂ) =
            ((swapDiffR j (fun r => (τ r, y r)) l).1 : ℂ) := by
          have := congr_arg Prod.fst hc
          simp only [euclidDiffC, swapDiff, swapDiffR, Function.comp_apply, (cumEuclidPt_diff τ y _).1] at this ⊢
          split_ifs at this ⊢ <;> simpa using this
        have h2 : (((cumEuclidPt τ y (σ l.succ)).2 - (cumEuclidPt τ y (σ l.castSucc)).2 : ℝ) : ℂ) =
            ((swapDiffR j (fun r => (τ r, y r)) l).2 : ℂ) := by
          have := congr_arg Prod.snd hc
          simp only [euclidDiffC, swapDiff, swapDiffR, Function.comp_apply, (cumEuclidPt_diff τ y _).2] at this ⊢
          split_ifs at this ⊢ <;> simpa using this
        have h1r := Complex.ofReal_injective h1
        have h2r := Complex.ofReal_injective h2
        simp only [rot2D]; rw [← h1r, ← h2r]; ring
      linarith [(abs_le.mp (habs l.succ)).1, (abs_le.mp (habs l.castSucc)).2, (hε_small l).2]
    have hS_eq : phi4R2HDSchwinger m hm lam hlam (k + 1) g₂ = phi4R2HDSchwinger m hm lam hlam (k + 1) g₁ := by
      calc phi4R2HDSchwinger m hm lam hlam (k + 1) g₂
          = phi4R2HDSchwinger m hm lam hlam (k + 1) (fun i => g₁ (σ i)) :=
            phi4R2HDSchwinger_rotate hm hlam θ₀ (k + 1) (fun i => g₁ (σ i))
        _ = phi4R2HDSchwinger m hm lam hlam (k + 1) g₁ :=
            phi4R2HDSchwinger_perm hm hlam σ g₁
    have hm1 : ((phi4R2HDSchwinger m hm lam hlam (k + 1) g₁ : ℝ) : ℂ) =
        ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g₁ i).toFun (x i) : ℂ)) *
          uncondTube hm hlam k (euclidDiffC x) := uncondTube_euclid_match hm hlam k g₁ hord1
    have hm2 : ((phi4R2HDSchwinger m hm lam hlam (k + 1) g₂ : ℝ) : ℂ) =
        ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g₂ i).toFun (x i) : ℂ)) *
          uncondTube hm hlam k (euclidDiffC x) := uncondTube_euclid_match hm hlam k g₂ hord2
    have hEqInt : ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g₂ i).toFun (x i) : ℂ)) *
          uncondTube hm hlam k (euclidDiffC x) =
        ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g₁ i).toFun (x i) : ℂ)) *
          uncondTube hm hlam k (euclidDiffC x) := by
      rw [← hm2, ← hm1, hS_eq]
    let ePerm : (Fin (k + 1) → ℝ × ℝ) ≃ᵐ (Fin (k + 1) → ℝ × ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) => ℝ × ℝ) σ
    let eRot : (Fin (k + 1) → ℝ × ℝ) ≃ᵐ (Fin (k + 1) → ℝ × ℝ) :=
      MeasurableEquiv.piCongrRight fun _ => (rot2DHomeomorph θ₀).toMeasurableEquiv
    let eBoth : (Fin (k + 1) → ℝ × ℝ) ≃ᵐ (Fin (k + 1) → ℝ × ℝ) := ePerm.trans eRot
    have hmp : MeasurePreserving eBoth volume volume :=
      (MeasureTheory.measurePreserving_pi _ _ fun _ => measurePreserving_rot2D θ₀).comp
        (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (k + 1) => (volume : Measure (ℝ × ℝ))) σ)
    rw [← hEqInt]; symm; rw [← hmp.integral_comp' (f := eBoth)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    have heBoth_apply (i : Fin (k + 1)) : eBoth z i = rot2D θ₀ (z (σ i)) := by
      have hp : ePerm z i = z (σ i) := by
        have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin (k + 1) => ℝ × ℝ) σ z (σ i)
        change Equiv.piCongrLeft (fun _ : Fin (k + 1) => ℝ × ℝ) σ z i = z (σ i)
        rwa [show σ (σ i) = i from Equiv.swap_apply_self _ _ i] at h
      change rot2D θ₀ (ePerm z i) = rot2D θ₀ (z (σ i))
      rw [hp]
    have hprod_eq : (∏ i : Fin (k + 1), ((g₂ i).toFun (eBoth z i) : ℂ)) =
        ∏ i : Fin (k + 1), ((g₁ i).toFun (z i) : ℂ) := by
      have hterm (i : Fin (k + 1)) : ((g₂ i).toFun (eBoth z i) : ℂ) = ((g₁ (σ i)).toFun (z (σ i)) : ℂ) := by
        rw [heBoth_apply i]; congr 1
        change (g₁ (σ i)).toFun (rot2D (-θ₀) (rot2D θ₀ (z (σ i)))) = _
        rw [rot2D_cancel_neg]
      simp_rw [hterm]
      exact Equiv.prod_comp σ fun i => ((g₁ i).toFun (z i) : ℂ)
    have hdiff_eq : euclidDiffC (eBoth z) = rot2DCVec k (θ₀ : ℂ) (swapDiff j (euclidDiffC z)) := by
      rw [← euclidDiffC_swap j z]
      funext l; ext <;> simp only [euclidDiffC, rot2DCVec, rot2DC, heBoth_apply, Function.comp_apply, rot2D,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin] <;> push_cast <;> ring
    rw [hprod_eq, hdiff_eq]
  exact tendsto_nhds_unique (hlim1.congr' hev_eq) hlim2

end WightmanLocalityBase

end

end SymmetryPhysics.QFT2D.Phi42D
