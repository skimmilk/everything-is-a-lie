/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.RegStateTaylor4D

/-!
# Global Analytic Continuation of Regularized 4D OS States on `RightPolytube (Fin d)`

Glues `regStateTaylorAt4D` across all positive real centers `τ₀ ∈ (0, ∞)^d` via connectedness on
open real boxes and the multivariable real-box identity theorem (`multivar_eqOn_of_realBox`),
constructing:

1. `regStateTube4D E d ε hε w y : OSHilbert1975 E`: globally `ℂ`-holomorphic in `w ∈ RightPolytube (Fin d)`,
   jointly continuous in `(w, y)`, matching `regStateVec4D` for all `τ ∈ (0, ∞)^d`, with a pure
   product polynomial boundary-growth bound whose exponents are independent of `ε ∈ (0, 1]`.
2. `regTube4D E m ε hε w y := ⟪osVac1975 E, regStateTube4D E m ε hε w y⟫_ℂ`: globally holomorphic
   regularized `(m + 1)`-point Euclidean–Minkowski time tube matching `E.S (m + 1)` on shifted
   4D Gevrey-2 bumps for all `(τ, y) ∈ (0, ∞)^m × (ℝ³)^m`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace BigOperators Classical

noncomputable section

/-- Open real box `∏ j, (0, 2 * τ₀ j)` inside `(0, ∞)^d`. -/
def RealBox4D (d : ℕ) (τ₀ : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {τ : Fin d → ℝ | ∀ j, 0 < τ j ∧ τ j < 2 * τ₀ j}

/-- Open polydisc `∏ j, B(τ₀ j, τ₀ j)` inside `RightPolytube (Fin d)`. -/
def Polydisc4D (d : ℕ) (τ₀ : Fin d → ℝ) : Set (Fin d → ℂ) :=
  {w : Fin d → ℂ | ∀ j, ‖w j - (τ₀ j : ℂ)‖ < τ₀ j}

private lemma realBox4D_isOpen (d : ℕ) (τ₀ : Fin d → ℝ) : IsOpen (RealBox4D d τ₀) := by
  have heq : RealBox4D d τ₀ = ⋂ j : Fin d, {τ : Fin d → ℝ | 0 < τ j ∧ τ j < 2 * τ₀ j} := by
    ext τ; simp [RealBox4D]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    (isOpen_lt continuous_const (continuous_apply j)).inter
      (isOpen_lt (continuous_apply j) continuous_const)

private lemma realBox4D_convex (d : ℕ) (τ₀ : Fin d → ℝ) : Convex ℝ (RealBox4D d τ₀) := by
  intro x hx y hy a b ha hb hab j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy j
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hx j
    · exact ⟨by nlinarith [(hx j).1, (hy j).1], by
        have h1 := mul_lt_mul_of_pos_left (hx j).2 ha'
        have h2 := mul_lt_mul_of_pos_left (hy j).2 hb'
        calc a * x j + b * y j < a * (2 * τ₀ j) + b * (2 * τ₀ j) := add_lt_add h1 h2
          _ = 2 * τ₀ j := by linear_combination (2 * τ₀ j) * hab⟩

private lemma polydisc4D_isOpen (d : ℕ) (τ₀ : Fin d → ℝ) : IsOpen (Polydisc4D d τ₀) := by
  have heq : Polydisc4D d τ₀ = ⋂ j : Fin d, {w : Fin d → ℂ | ‖w j - (τ₀ j : ℂ)‖ < τ₀ j} := by
    ext w; simp [Polydisc4D]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (((continuous_apply j).sub continuous_const).norm) continuous_const

private lemma polydisc4D_convex (d : ℕ) (τ₀ : Fin d → ℝ) : Convex ℝ (Polydisc4D d τ₀) := by
  intro x hx y hy a b ha hb hab j
  have hsplit : (a • x + b • y) j - (τ₀ j : ℂ) = a • (x j - (τ₀ j : ℂ)) + b • (y j - (τ₀ j : ℂ)) := by
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination (τ₀ j : ℂ) * habC
  rw [hsplit]
  calc ‖a • (x j - (τ₀ j : ℂ)) + b • (y j - (τ₀ j : ℂ))‖
      ≤ a * ‖x j - (τ₀ j : ℂ)‖ + b * ‖y j - (τ₀ j : ℂ)‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    _ < τ₀ j := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy j
        · rcases eq_or_lt_of_le hb with rfl | hb'
          · have ha1 : a = 1 := by linarith
            subst ha1; simpa using hx j
          · have h1 := mul_lt_mul_of_pos_left (hx j) ha'
            have h2 := mul_lt_mul_of_pos_left (hy j) hb'
            calc a * ‖x j - (τ₀ j : ℂ)‖ + b * ‖y j - (τ₀ j : ℂ)‖ < a * τ₀ j + b * τ₀ j := add_lt_add h1 h2
              _ = τ₀ j := by linear_combination τ₀ j * hab

/-- Connectedness continuation: `regStateTaylorAt4D` centered at `τ₀` agrees with `regStateVec4D`
at EVERY point of `RealBox4D d τ₀ = ∏ j, (0, 2 * τ₀ j)`. -/
theorem regStateTaylorAt4D_eq_on_realBox4D (E : OS1975SchwingerSystem4D) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (τ₀ : Fin d → ℝ) (hτ₀ : ∀ j, 0 < τ₀ j)
    (y : Fin d → Fin 3 → ℝ) :
    ∀ τ ∈ RealBox4D d τ₀,
      ∃ hτ : ∀ j, 0 < τ j,
        regStateTaylorAt4D E d ε hε τ₀ hτ₀ y (fun j => (τ j : ℂ)) =
          regStateVec4D E d ε hε 0 τ hτ y := by
  let G₀ := regStateTaylorAt4D E d ε hε τ₀ hτ₀ y
  obtain ⟨_, _, _, _, _, htd⟩ := regStateTaylorAt4D_differentiableOn_and_bound E d
  have hG₀_diff : DifferentiableOn ℂ G₀ (Polydisc4D d τ₀) := (htd hε hε1 τ₀ hτ₀ y).1
  let A : Set (Fin d → ℝ) :=
    {τ | τ ∈ RealBox4D d τ₀ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ σ : Fin d → ℝ, (∀ j, |σ j - τ j| < δ) →
        σ ∈ RealBox4D d τ₀ ∧ ∃ hσ : ∀ j, 0 < σ j,
          G₀ (fun j => (σ j : ℂ)) = regStateVec4D E d ε hε 0 σ hσ y}
  have hA_nonempty : (RealBox4D d τ₀ ∩ A).Nonempty := by
    have hmem₀ : τ₀ ∈ RealBox4D d τ₀ := fun j => ⟨hτ₀ j, by linarith [hτ₀ j]⟩
    obtain ⟨δ₁, hδ₁, hbox₁⟩ := regStateTaylorAt4D_eq_realBox E d hε hε1 τ₀ hτ₀ y
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp (realBox4D_isOpen d τ₀) τ₀ hmem₀
    refine ⟨τ₀, hmem₀, hmem₀, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun σ hσ => ⟨?_, ?_⟩⟩
    · apply hball₂
      rw [Metric.mem_ball, dist_pi_lt_iff hδ₂]
      exact fun j => by simpa [Real.dist_eq] using (hσ j).trans_le (min_le_right _ _)
    · exact hbox₁ σ fun j => (hσ j).trans_le (min_le_left _ _)
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro τ ⟨_, δ, hδ, hbox⟩
    refine ⟨δ / 2, half_pos hδ, fun σ hσ => ?_⟩
    have hdist (j : Fin d) : |σ j - τ j| < δ / 2 := by
      simpa [Real.dist_eq] using (dist_pi_lt_iff (half_pos hδ)).mp (Metric.mem_ball.mp hσ) j
    refine ⟨(hbox σ fun j => (hdist j).trans (half_lt_self hδ)).1, δ / 2, half_pos hδ, fun σ' hσ' => hbox σ' fun j => ?_⟩
    calc |σ' j - τ j| = |(σ' j - σ j) + (σ j - τ j)| := by ring_nf
      _ ≤ |σ' j - σ j| + |σ j - τ j| := abs_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hσ' j) (hdist j)
      _ = δ := add_halves δ
  have hA_closed_in : RealBox4D d τ₀ ∩ closure A ⊆ A := by
    rintro τ₁ ⟨hτ₁_box, hτ₁_cl⟩
    have hτ₁ : ∀ j, 0 < τ₁ j := fun j => (hτ₁_box j).1
    let G₁ := regStateTaylorAt4D E d ε hε τ₁ hτ₁ y
    let Ω : Set (Fin d → ℂ) := Polydisc4D d τ₀ ∩ Polydisc4D d τ₁
    have hΩ_open : IsOpen Ω := (polydisc4D_isOpen d τ₀).inter (polydisc4D_isOpen d τ₁)
    have hΩ_conv : Convex ℝ Ω := (polydisc4D_convex d τ₀).inter (polydisc4D_convex d τ₁)
    have hG₀_Ω : DifferentiableOn ℂ G₀ Ω := hG₀_diff.mono Set.inter_subset_left
    have hG₁_Ω : DifferentiableOn ℂ G₁ Ω := (htd hε hε1 τ₁ hτ₁ y).1.mono Set.inter_subset_right
    obtain ⟨δ₁, hδ₁, hbox₁⟩ := regStateTaylorAt4D_eq_realBox E d hε hε1 τ₁ hτ₁ y
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp (realBox4D_isOpen d τ₀) τ₁ hτ₁_box
    have hτ₁_in_Ω : (fun j : Fin d => (τ₁ j : ℂ)) ∈ Ω := by
      refine ⟨fun j => ?_, fun j => by simp [hτ₁ j]⟩
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [(hτ₁_box j).1], by linarith [(hτ₁_box j).2]⟩
    obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.isOpen_iff.mp hΩ_open (fun j => (τ₁ j : ℂ)) hτ₁_in_Ω
    let δ : ℝ := min δ₁ (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    -- Since `τ₁ ∈ closure A`, pick `τ₂ ∈ A ∩ ball τ₁ (δ / 2)`:
    obtain ⟨τ₂, hτ₂_A, hτ₂_ball⟩ := Metric.mem_closure_iff.mp hτ₁_cl (δ / 2) (half_pos hδ)
    rcases hτ₂_A with ⟨_, δ_A, hδA, hboxA⟩
    let δ' : ℝ := min δ_A (δ / 2)
    have hδ' : 0 < δ' := lt_min hδA (half_pos hδ)
    have hτ₂_dist (j : Fin d) : |τ₂ j - τ₁ j| < δ / 2 := by
      rw [dist_comm] at hτ₂_ball
      simpa [Real.dist_eq] using (dist_pi_lt_iff (half_pos hδ)).mp hτ₂_ball j
    have hbox_eq : ∀ σ : Fin d → ℝ, (∀ j, |σ j - τ₂ j| < δ') →
        (fun j => (σ j : ℂ)) ∈ Ω ∧ G₀ (fun j => (σ j : ℂ)) = G₁ (fun j => (σ j : ℂ)) := by
      intro σ hσ
      have hσ_τ₁ (j : Fin d) : |σ j - τ₁ j| < δ := by
        calc |σ j - τ₁ j| = |(σ j - τ₂ j) + (τ₂ j - τ₁ j)| := by ring_nf
          _ ≤ |σ j - τ₂ j| + |τ₂ j - τ₁ j| := abs_add_le _ _
          _ < δ / 2 + δ / 2 := add_lt_add ((hσ j).trans_le (min_le_right _ _)) (hτ₂_dist j)
          _ = δ := add_halves δ
      have hmemΩ : (fun j => (σ j : ℂ)) ∈ Ω := by
        apply hball₃
        rw [Metric.mem_ball, dist_pi_lt_iff hδ₃]
        intro j
        rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact (hσ_τ₁ j).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      obtain ⟨_, hσA, hGA⟩ := hboxA σ fun j => (hσ j).trans_le (min_le_left _ _)
      obtain ⟨hσ1, hG1⟩ := hbox₁ σ fun j => (hσ_τ₁ j).trans_le (min_le_left _ _)
      exact ⟨hmemΩ, hGA.trans hG1.symm⟩
    have hball_Ω : {z : Fin d → ℂ | ∀ j, ‖z j - (τ₂ j : ℂ)‖ < δ'} ⊆ Ω := by
      intro z hz
      apply hball₃
      rw [Metric.mem_ball, dist_pi_lt_iff hδ₃]
      intro j
      rw [dist_eq_norm]
      have htri : ‖z j - (τ₁ j : ℂ)‖ ≤ ‖z j - (τ₂ j : ℂ)‖ + ‖(τ₂ j : ℂ) - (τ₁ j : ℂ)‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z j - (τ₂ j : ℂ)) ((τ₂ j : ℂ) - (τ₁ j : ℂ))
      have h21 : ‖(τ₂ j : ℂ) - (τ₁ j : ℂ)‖ = |τ₂ j - τ₁ j| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hlt : ‖z j - (τ₁ j : ℂ)‖ < δ := by
        calc ‖z j - (τ₁ j : ℂ)‖ ≤ ‖z j - (τ₂ j : ℂ)‖ + |τ₂ j - τ₁ j| := h21 ▸ htri
          _ < δ / 2 + δ / 2 := add_lt_add ((hz j).trans_le (min_le_right _ _)) (hτ₂_dist j)
          _ = δ := add_halves δ
      exact hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hEqΩ : Set.EqOn G₀ G₁ Ω :=
      multivar_eqOn_of_realBox hΩ_open hΩ_conv hG₀_Ω hG₁_Ω (x₀ := τ₂) hδ' hball_Ω
        (fun σ hσ => (hbox_eq σ hσ).2)
    refine ⟨hτ₁_box, δ, hδ, fun σ hσ => ⟨?_, ?_⟩⟩
    · apply hball₂
      rw [Metric.mem_ball, dist_pi_lt_iff hδ₂]
      exact fun j => by simpa [Real.dist_eq] using (hσ j).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · obtain ⟨hσ1, hG1⟩ := hbox₁ σ fun j => (hσ j).trans_le (min_le_left _ _)
      have hσΩ : (fun j => (σ j : ℂ)) ∈ Ω := by
        apply hball₃
        rw [Metric.mem_ball, dist_pi_lt_iff hδ₃]
        intro j
        rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact (hσ j).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact ⟨hσ1, (hEqΩ hσΩ).trans hG1⟩
  have hsub : RealBox4D d τ₀ ⊆ A := by
    have hpre : IsPreconnected (RealBox4D d τ₀) := (realBox4D_convex d τ₀).isPreconnected
    have hcover : RealBox4D d τ₀ ⊆ A ∪ (closure A)ᶜ := fun τ hτ => by
      by_cases h : τ ∈ closure A
      · exact Or.inl (hA_closed_in ⟨hτ, h⟩)
      · exact Or.inr h
    have hdisj : Disjoint A (closure A)ᶜ := Set.disjoint_left.mpr fun _ hA hnc => hnc (subset_closure hA)
    exact hpre.subset_left_of_subset_union hA_open isClosed_closure.isOpen_compl hdisj hcover hA_nonempty
  intro τ hτ
  rcases hsub hτ with ⟨_, δ, hδ, hbox⟩
  exact (hbox τ fun j => by simpa using hδ).2

/-- Overlap agreement of `regStateTaylorAt4D` for ANY two positive centers `τ₁, τ₂ ∈ (0, ∞)^d`. -/
theorem regStateTaylorAt4D_overlap (E : OS1975SchwingerSystem4D) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {τ₁ τ₂ : Fin d → ℝ} (hτ₁ : ∀ j, 0 < τ₁ j) (hτ₂ : ∀ j, 0 < τ₂ j)
    (y : Fin d → Fin 3 → ℝ) {w : Fin d → ℂ}
    (hw₁ : w ∈ Polydisc4D d τ₁) (hw₂ : w ∈ Polydisc4D d τ₂) :
    regStateTaylorAt4D E d ε hε τ₁ hτ₁ y w = regStateTaylorAt4D E d ε hε τ₂ hτ₂ y w := by
  obtain ⟨_, _, _, _, _, htd⟩ := regStateTaylorAt4D_differentiableOn_and_bound E d
  let Ω : Set (Fin d → ℂ) := Polydisc4D d τ₁ ∩ Polydisc4D d τ₂
  have hΩ_open : IsOpen Ω := (polydisc4D_isOpen d τ₁).inter (polydisc4D_isOpen d τ₂)
  have hΩ_conv : Convex ℝ Ω := (polydisc4D_convex d τ₁).inter (polydisc4D_convex d τ₂)
  let x₀ : Fin d → ℝ := fun j => (w j).re
  have hx₀_box1 : x₀ ∈ RealBox4D d τ₁ := fun j => by
    have hre : |x₀ j - τ₁ j| < τ₁ j := by
      have h1 : |((w j) - (τ₁ j : ℂ)).re| ≤ ‖w j - (τ₁ j : ℂ)‖ := Complex.abs_re_le_norm _
      simpa [x₀] using h1.trans_lt (hw₁ j)
    exact ⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2]⟩
  have hx₀_box2 : x₀ ∈ RealBox4D d τ₂ := fun j => by
    have hre : |x₀ j - τ₂ j| < τ₂ j := by
      have h1 : |((w j) - (τ₂ j : ℂ)).re| ≤ ‖w j - (τ₂ j : ℂ)‖ := Complex.abs_re_le_norm _
      simpa [x₀] using h1.trans_lt (hw₂ j)
    exact ⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2]⟩
  have hx₀_Ω : (fun j : Fin d => (x₀ j : ℂ)) ∈ Ω := by
    refine ⟨fun j => ?_, fun j => ?_⟩ <;>
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      first | exact ⟨by linarith [(hx₀_box1 j).1], by linarith [(hx₀_box1 j).2]⟩
            | exact ⟨by linarith [(hx₀_box2 j).1], by linarith [(hx₀_box2 j).2]⟩
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp ((realBox4D_isOpen d τ₁).inter (realBox4D_isOpen d τ₂)) x₀ ⟨hx₀_box1, hx₀_box2⟩
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hΩ_open (fun j => (x₀ j : ℂ)) hx₀_Ω
  have hEqΩ : Set.EqOn (regStateTaylorAt4D E d ε hε τ₁ hτ₁ y) (regStateTaylorAt4D E d ε hε τ₂ hτ₂ y) Ω := by
    refine multivar_eqOn_of_realBox hΩ_open hΩ_conv
      ((htd hε hε1 τ₁ hτ₁ y).1.mono Set.inter_subset_left)
      ((htd hε hε1 τ₂ hτ₂ y).1.mono Set.inter_subset_right)
      (x₀ := x₀) (lt_min hδ₁ hδ₂) (fun z hz => ?_) (fun σ hσ => ?_)
    · apply hball₂; rw [Metric.mem_ball, dist_pi_lt_iff hδ₂]
      exact fun j => by rw [dist_eq_norm]; exact (hz j).trans_le (min_le_right _ _)
    · have hσ_mem : σ ∈ RealBox4D d τ₁ ∩ RealBox4D d τ₂ := by
        apply hball₁; rw [Metric.mem_ball, dist_pi_lt_iff hδ₁]
        exact fun j => by simpa [Real.dist_eq] using (hσ j).trans_le (min_le_left _ _)
      obtain ⟨hσ1, heq1⟩ := regStateTaylorAt4D_eq_on_realBox4D E d hε hε1 τ₁ hτ₁ y σ hσ_mem.1
      obtain ⟨hσ2, heq2⟩ := regStateTaylorAt4D_eq_on_realBox4D E d hε hε1 τ₂ hτ₂ y σ hσ_mem.2
      exact heq1.trans heq2.symm
  exact hEqΩ ⟨hw₁, hw₂⟩

/-! ### Canonical Center and Global Analytic Continuation `regStateTube4D` -/

/-- Canonical positive real center `c(z) = (‖z‖² + 1) / Re z` for a point `z` with `Re z > 0`. -/
def canonCenter1D (z : ℂ) : ℝ :=
  if 0 < z.re then (‖z‖ ^ 2 + 1) / z.re else 1

private lemma canonCenter1D_pos {z : ℂ} (hz : 0 < z.re) : 0 < canonCenter1D z := by
  simp only [canonCenter1D, if_pos hz]; positivity

private lemma canonCenter1D_props {z : ℂ} (hz : 0 < z.re) :
    let c := canonCenter1D z
    ‖z - (c : ℂ)‖ < c ∧
    c ≤ 2 * (1 + ‖z‖) ^ 2 * (1 + z.re⁻¹) ∧
    (1 - ‖z - (c : ℂ)‖ / c)⁻¹ ≤ c ^ 2 := by
  have hc_eq : canonCenter1D z = (‖z‖ ^ 2 + 1) / z.re := by simp [canonCenter1D, hz]
  set c := canonCenter1D z
  have hc_pos : 0 < c := canonCenter1D_pos hz
  have hsq_diff : c ^ 2 - ‖z - (c : ℂ)‖ ^ 2 = ‖z‖ ^ 2 + 2 := by
    have h1 : ‖z - (c : ℂ)‖ ^ 2 = (z.re - c) ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have h3 : c * z.re = ‖z‖ ^ 2 + 1 := by rw [hc_eq, div_mul_cancel₀ _ hz.ne']
    nlinarith
  have hlt : ‖z - (c : ℂ)‖ < c := by nlinarith [sq_nonneg ‖z‖, norm_nonneg (z - (c : ℂ))]
  have hc_bd : c ≤ 2 * (1 + ‖z‖) ^ 2 * (1 + z.re⁻¹) := by
    rw [hc_eq, div_eq_mul_inv]
    exact mul_le_mul (by nlinarith [norm_nonneg z]) (by linarith) (inv_nonneg.mpr hz.le) (by positivity)
  have hinv_bd : (1 - ‖z - (c : ℂ)‖ / c)⁻¹ ≤ c ^ 2 := by
    rw [inv_le_comm₀ (sub_pos.mpr ((div_lt_one hc_pos).mpr hlt)) (sq_pos_of_pos hc_pos)]
    have h1 : 1 / c ≤ c - ‖z - (c : ℂ)‖ := (div_le_iff₀ hc_pos).mpr (by nlinarith [sq_nonneg ‖z‖])
    rw [show 1 - ‖z - (c : ℂ)‖ / c = (c - ‖z - (c : ℂ)‖) / c by field_simp [hc_pos.ne'], le_div_iff₀ hc_pos]
    calc (c ^ 2)⁻¹ * c = 1 / c := by field_simp [hc_pos.ne']
      _ ≤ c - ‖z - (c : ℂ)‖ := h1
  exact ⟨hlt, hc_bd, hinv_bd⟩

/-- Globally holomorphic regularized 4D OS state vector on `RightPolytube (Fin d)`. -/
def regStateTube4D (E : OS1975SchwingerSystem4D) (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (w : Fin d → ℂ) (y : Fin d → Fin 3 → ℝ) : OSHilbert1975 E :=
  if hw : w ∈ RightPolytube (Fin d) then
    regStateTaylorAt4D E d ε hε (fun j => canonCenter1D (w j))
      (fun j => canonCenter1D_pos (hw j)) y w
  else 0

/-- On every open polydisc `Polydisc4D d τ₀`, `regStateTube4D` equals `regStateTaylorAt4D`. -/
theorem regStateTube4D_eq_taylorAt (E : OS1975SchwingerSystem4D) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {τ₀ : Fin d → ℝ} (hτ₀ : ∀ j, 0 < τ₀ j) (y : Fin d → Fin 3 → ℝ)
    {w : Fin d → ℂ} (hw : w ∈ Polydisc4D d τ₀) :
    regStateTube4D E d ε hε w y = regStateTaylorAt4D E d ε hε τ₀ hτ₀ y w := by
  have hwR : w ∈ RightPolytube (Fin d) := fun j => by
    have h1 : |((w j) - (τ₀ j : ℂ)).re| ≤ ‖w j - (τ₀ j : ℂ)‖ := Complex.abs_re_le_norm _
    have h2 : |(w j).re - τ₀ j| < τ₀ j := by simpa using h1.trans_lt (hw j)
    linarith [(abs_lt.mp h2).1]
  simp only [regStateTube4D, dif_pos hwR]
  exact regStateTaylorAt4D_overlap E d hε hε1 (fun j => canonCenter1D_pos (hwR j)) hτ₀ y
    (fun j => (canonCenter1D_props (hwR j)).1) hw

/-- Global `ℂ`-holomorphy of `w ↦ regStateTube4D E d ε hε w y` on `RightPolytube (Fin d)`. -/
theorem regStateTube4D_differentiableOn (E : OS1975SchwingerSystem4D) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (y : Fin d → Fin 3 → ℝ) :
    DifferentiableOn ℂ (fun w => regStateTube4D E d ε hε w y) (RightPolytube (Fin d)) := by
  obtain ⟨_, _, _, _, _, htd⟩ := regStateTaylorAt4D_differentiableOn_and_bound E d
  intro w hw
  let τ₀ : Fin d → ℝ := fun j => canonCenter1D (w j)
  have hτ₀ : ∀ j, 0 < τ₀ j := fun j => canonCenter1D_pos (hw j)
  have hwP : w ∈ Polydisc4D d τ₀ := fun j => (canonCenter1D_props (hw j)).1
  have hdiffP := ((htd hε hε1 τ₀ hτ₀ y).1 w hwP).differentiableAt ((polydisc4D_isOpen d τ₀).mem_nhds hwP)
  have hev : (fun z => regStateTube4D E d ε hε z y) =ᶠ[𝓝 w] regStateTaylorAt4D E d ε hε τ₀ hτ₀ y :=
    Filter.eventually_of_mem ((polydisc4D_isOpen d τ₀).mem_nhds hwP) fun z hz =>
      regStateTube4D_eq_taylorAt E d hε hε1 hτ₀ y hz
  exact (hdiffP.congr_of_eventuallyEq hev).differentiableWithinAt

/-- Joint continuity of `(w, y) ↦ regStateTube4D E d ε hε w y` on `RightPolytube (Fin d) ×ˢ Set.univ`. -/
theorem regStateTube4D_continuousOn_joint (E : OS1975SchwingerSystem4D) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ContinuousOn (fun p : (Fin d → ℂ) × (Fin d → Fin 3 → ℝ) => regStateTube4D E d ε hε p.1 p.2)
      (RightPolytube (Fin d) ×ˢ Set.univ) := by
  intro ⟨w, y⟩ ⟨hw, _⟩
  let τ₀ : Fin d → ℝ := fun j => canonCenter1D (w j)
  have hτ₀ : ∀ j, 0 < τ₀ j := fun j => canonCenter1D_pos (hw j)
  have hwP : w ∈ Polydisc4D d τ₀ := fun j => (canonCenter1D_props (hw j)).1
  have hU_open : IsOpen (Polydisc4D d τ₀ ×ˢ (Set.univ : Set (Fin d → Fin 3 → ℝ))) :=
    (polydisc4D_isOpen d τ₀).prod isOpen_univ
  have hcont_on : ContinuousOn
      (fun p : (Fin d → ℂ) × (Fin d → Fin 3 → ℝ) => regStateTaylorAt4D E d ε hε τ₀ hτ₀ p.2 p.1)
      (Polydisc4D d τ₀ ×ˢ Set.univ) :=
    regStateTaylorAt4D_continuousOn_joint E d hε hε1 τ₀ hτ₀
  have hc : ContinuousAt
      (fun p : (Fin d → ℂ) × (Fin d → Fin 3 → ℝ) => regStateTaylorAt4D E d ε hε τ₀ hτ₀ p.2 p.1) (w, y) :=
    hcont_on.continuousAt (hU_open.mem_nhds ⟨hwP, trivial⟩)
  have hev : (fun p : (Fin d → ℂ) × (Fin d → Fin 3 → ℝ) => regStateTube4D E d ε hε p.1 p.2) =ᶠ[𝓝 (w, y)]
      fun p => regStateTaylorAt4D E d ε hε τ₀ hτ₀ p.2 p.1 :=
    Filter.eventually_of_mem (hU_open.mem_nhds ⟨hwP, trivial⟩) fun p hp =>
      regStateTube4D_eq_taylorAt E d hε hε1 hτ₀ p.2 hp.1
  exact (hc.congr hev.symm).continuousWithinAt

/-- Exact Euclidean-time agreement of `regStateTube4D` with `regStateVec4D` for ALL `τ > 0`. -/
theorem regStateTube4D_ofReal (E : OS1975SchwingerSystem4D) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin d → Fin 3 → ℝ) :
    regStateTube4D E d ε hε (fun j => (τ j : ℂ)) y = regStateVec4D E d ε hε 0 τ hτ y := by
  have hmemP : (fun j => (τ j : ℂ)) ∈ Polydisc4D d τ := fun j => by simp [hτ j]
  rw [regStateTube4D_eq_taylorAt E d hε hε1 hτ y hmemP]
  have hmemB : τ ∈ RealBox4D d τ := fun j => ⟨hτ j, by linarith [hτ j]⟩
  obtain ⟨hτ', heq⟩ := regStateTaylorAt4D_eq_on_realBox4D E d hε hε1 τ hτ y τ hmemB
  exact heq

/-- **Pure Product Polynomial Boundary-Growth Bound on `regStateTube4D`:**
with exponents `N_d, P_d, M_d, Q_d` independent of `ε ∈ (0, 1]`. -/
theorem norm_regStateTube4D_le (E : OS1975SchwingerSystem4D) (d : ℕ) :
    ∃ (C_d : ℝ) (N_d P_d M_d Q_d : ℕ), 1 ≤ C_d ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1)
        {w : Fin d → ℂ} (_hw : w ∈ RightPolytube (Fin d)) (y : Fin d → Fin 3 → ℝ),
        ‖regStateTube4D E d ε hε w y‖ ≤
          C_d * ε⁻¹ ^ N_d *
            ∏ j : Fin d, ((1 + ‖w j‖) ^ P_d * (1 + ((w j).re)⁻¹) ^ M_d * (1 + ‖y j‖) ^ Q_d) := by
  obtain ⟨C₀, N_d, D_d, Q_d, hC₀1, htd⟩ := regStateTaylorAt4D_differentiableOn_and_bound E d
  let P_d : ℕ := 2 * Q_d + 4 * (D_d + 1)
  let M_d : ℕ := Q_d + 2 * (D_d + 1)
  let K_fac : ℝ := (2 : ℝ) ^ (D_d * (D_d + 1) / 2) * (3 : ℝ) ^ Q_d * (4 : ℝ) ^ (D_d + 1)
  have hK1 : 1 ≤ K_fac :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ (by norm_num))
  refine ⟨C₀ * K_fac ^ d, N_d, P_d, M_d, Q_d,
    one_le_mul_of_one_le_of_one_le hC₀1 (one_le_pow₀ hK1), fun {ε} hε hε1 {w} hw y => ?_⟩
  simp only [regStateTube4D, dif_pos hw]
  let c : Fin d → ℝ := fun j => canonCenter1D (w j)
  have hc_pos : ∀ j, 0 < c j := fun j => canonCenter1D_pos (hw j)
  have hwP : ∀ j, ‖w j - (c j : ℂ)‖ < c j := fun j => (canonCenter1D_props (hw j)).1
  have hbd := ((htd hε hε1 c hc_pos y).2 w hwP).2
  refine hbd.trans ?_
  have hterm (j : Fin d) :
      (1 + c j + ‖y j‖) ^ Q_d *
        ((2 : ℝ) ^ (D_d * (D_d + 1) / 2) * (1 - ‖w j - (c j : ℂ)‖ / c j)⁻¹ ^ (D_d + 1)) ≤
      K_fac * ((1 + ‖w j‖) ^ P_d * (1 + ((w j).re)⁻¹) ^ M_d * (1 + ‖y j‖) ^ Q_d) := by
    have hpr := canonCenter1D_props (hw j)
    have h1w : (1 : ℝ) ≤ 1 + ‖w j‖ := by linarith [norm_nonneg (w j)]
    have h1r : (1 : ℝ) ≤ 1 + ((w j).re)⁻¹ := by linarith [inv_pos.mpr (hw j)]
    have h1y : (1 : ℝ) ≤ 1 + ‖y j‖ := by linarith [norm_nonneg (y j)]
    have hA1 : (1 : ℝ) ≤ (1 + ‖w j‖) ^ 2 * (1 + ((w j).re)⁻¹) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1w) h1r
    have hc_le : c j ≤ 2 * ((1 + ‖w j‖) ^ 2 * (1 + ((w j).re)⁻¹)) := by
      have := hpr.2.1; linarith
    have hbase1 : 1 + c j + ‖y j‖ ≤ 3 * ((1 + ‖w j‖) ^ 2 * (1 + ((w j).re)⁻¹)) * (1 + ‖y j‖) := by
      have h1 : 1 + ‖y j‖ ≤ ((1 + ‖w j‖) ^ 2 * (1 + ((w j).re)⁻¹)) * (1 + ‖y j‖) :=
        le_mul_of_one_le_left (by linarith) hA1
      have h2 : c j ≤ 2 * ((1 + ‖w j‖) ^ 2 * (1 + ((w j).re)⁻¹)) * (1 + ‖y j‖) :=
        hc_le.trans (le_mul_of_one_le_right (by positivity) h1y)
      linarith
    have hpowQ : (1 + c j + ‖y j‖) ^ Q_d ≤
        (3 : ℝ) ^ Q_d * (1 + ‖w j‖) ^ (2 * Q_d) * (1 + ((w j).re)⁻¹) ^ Q_d * (1 + ‖y j‖) ^ Q_d := by
      refine (pow_le_pow_left₀ (by linarith [hc_pos j, norm_nonneg (y j)]) hbase1 Q_d).trans_eq ?_
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm 2 Q_d]; ring
    have hinv_le : (1 - ‖w j - (c j : ℂ)‖ / c j)⁻¹ ≤
        4 * (1 + ‖w j‖) ^ 4 * (1 + ((w j).re)⁻¹) ^ 2 := by
      have hc2 : (c j) ^ 2 ≤ (2 * ((1 + ‖w j‖) ^ 2 * (1 + ((w j).re)⁻¹))) ^ 2 :=
        pow_le_pow_left₀ (hc_pos j).le hc_le 2
      refine hpr.2.2.trans (hc2.trans_eq ?_); ring
    have hpowD : (1 - ‖w j - (c j : ℂ)‖ / c j)⁻¹ ^ (D_d + 1) ≤
        (4 : ℝ) ^ (D_d + 1) * (1 + ‖w j‖) ^ (4 * (D_d + 1)) * (1 + ((w j).re)⁻¹) ^ (2 * (D_d + 1)) := by
      have hnn : 0 ≤ (1 - ‖w j - (c j : ℂ)‖ / c j)⁻¹ :=
        inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (hc_pos j)).mpr hpr.1.le))
      refine (pow_le_pow_left₀ hnn hinv_le (D_d + 1)).trans_eq ?_
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hcomb := mul_le_mul hpowQ
      (mul_le_mul_of_nonneg_left hpowD (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (D_d * (D_d + 1) / 2)))
      (by
        have hnn : 0 ≤ (1 - ‖w j - (c j : ℂ)‖ / c j)⁻¹ :=
          inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (hc_pos j)).mpr hpr.1.le))
        positivity) (by positivity)
    refine hcomb.trans_eq ?_
    dsimp only [K_fac, P_d, M_d]
    rw [pow_add (1 + ‖w j‖), pow_add (1 + ((w j).re)⁻¹)]; ring
  have hprod := Finset.prod_le_prod (s := Finset.univ)
    (fun j _ => mul_nonneg (pow_nonneg (by linarith [hc_pos j, norm_nonneg (y j)]) _)
      (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        (pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (hc_pos j)).mpr (hwP j).le))) _)))
    (fun j _ => hterm j)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib (f := fun _ => K_fac),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  calc (C₀ * ε⁻¹ ^ N_d * ∏ j : Fin d, (1 + c j + ‖y j‖) ^ Q_d) *
        ∏ j : Fin d, ((2 : ℝ) ^ (D_d * (D_d + 1) / 2) * (1 - ‖w j - (c j : ℂ)‖ / c j)⁻¹ ^ (D_d + 1))
      = (C₀ * ε⁻¹ ^ N_d) *
          ((∏ j : Fin d, (1 + c j + ‖y j‖) ^ Q_d) *
            ∏ j : Fin d, ((2 : ℝ) ^ (D_d * (D_d + 1) / 2) * (1 - ‖w j - (c j : ℂ)‖ / c j)⁻¹ ^ (D_d + 1))) := by ring
    _ ≤ (C₀ * ε⁻¹ ^ N_d) * (K_fac ^ d *
          ∏ j : Fin d, ((1 + ‖w j‖) ^ P_d * (1 + ((w j).re)⁻¹) ^ M_d * (1 + ‖y j‖) ^ Q_d)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (C₀ * K_fac ^ d) * ε⁻¹ ^ N_d *
          ∏ j : Fin d, ((1 + ‖w j‖) ^ P_d * (1 + ((w j).re)⁻¹) ^ M_d * (1 + ‖y j‖) ^ Q_d) := by ring

/-! ### Scalar Regularized Tube `regTube4D` and Euclidean Evaluation -/

/-- Globally holomorphic regularized `(m + 1)`-point Euclidean–Minkowski time tube. -/
def regTube4D (E : OS1975SchwingerSystem4D) (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (w : Fin m → ℂ) (y : Fin m → Fin 3 → ℝ) : ℂ :=
  ⟪osVac1975 E, regStateTube4D E m ε hε w y⟫_ℂ

theorem regTube4D_differentiableOn (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (y : Fin m → Fin 3 → ℝ) :
    DifferentiableOn ℂ (fun w => regTube4D E m ε hε w y) (RightPolytube (Fin m)) :=
  (innerSL ℂ (osVac1975 E)).differentiable.comp_differentiableOn (regStateTube4D_differentiableOn E m hε hε1 y)

theorem regTube4D_continuousOn_joint (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ContinuousOn (fun p : (Fin m → ℂ) × (Fin m → Fin 3 → ℝ) => regTube4D E m ε hε p.1 p.2)
      (RightPolytube (Fin m) ×ˢ Set.univ) :=
  (innerSL ℂ (osVac1975 E)).continuous.comp_continuousOn (regStateTube4D_continuousOn_joint E m hε hε1)

theorem norm_regTube4D_le (E : OS1975SchwingerSystem4D) (m : ℕ) :
    ∃ (C_m : ℝ) (N_m P_m M_m Q_m : ℕ), 1 ≤ C_m ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1)
        {w : Fin m → ℂ} (_hw : w ∈ RightPolytube (Fin m)) (y : Fin m → Fin 3 → ℝ),
        ‖regTube4D E m ε hε w y‖ ≤
          C_m * ε⁻¹ ^ N_m *
            ∏ j : Fin m, ((1 + ‖w j‖) ^ P_m * (1 + ((w j).re)⁻¹) ^ M_m * (1 + ‖y j‖) ^ Q_m) := by
  obtain ⟨C_m, N_m, P_m, M_m, Q_m, hCm1, hbd⟩ := norm_regStateTube4D_le E m
  refine ⟨C_m, N_m, P_m, M_m, Q_m, hCm1, fun {ε} hε hε1 {w} hw y => ?_⟩
  refine (norm_inner_le_norm (osVac1975 E) _).trans ?_
  have hvac : ‖osVac1975 E‖ = 1 := by
    have hsq : ‖osVac1975 E‖ ^ 2 = 1 := by
      rw [osVac1975, osEmbed1975_norm_sq, osWordSingle1975, osInner1975_single_single, E.evalOrderedPair_nil]
      simp
    nlinarith [norm_nonneg (osVac1975 E)]
  rw [hvac, one_mul]
  exact hbd hε hε1 hw y

/-- **Exact Euclidean Evaluation of `regTube4D`:** for ALL `τ ∈ (0, ∞)^m` and `y ∈ (ℝ³)^m`,
`regTube4D E m ε hε (fun j => (τ j : ℂ)) y` equals `E.S (m + 1)` on the shifted 4D Gevrey-2 bumps. -/
theorem regTube4D_ofReal_eq_schwinger (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (τ : Fin m → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin m → Fin 3 → ℝ) :
    regTube4D E m ε hε (fun j => (τ j : ℂ)) y =
      E.S (m + 1) ⟨prodSchwartz (shiftedGevreyBumps4D ε hε m τ y),
        shiftedGevreyBumps4D_mem_zeroAtCoincidences hε hτ y⟩ := by
  unfold regTube4D
  obtain ⟨w, hw_eq, hw_val⟩ := regStatePoly4D_zero_eq_single ε hε m τ hτ y
  rw [regStateTube4D_ofReal E m hε hε1 τ hτ y, regStateVec4D, hw_eq,
    osVac1975, osWordSingle1975, osEmbed1975_inner, osInner1975_single_single, star_one, one_mul, one_mul]
  unfold evalOrderedPair
  have hlen : (osWordReflect orderedNil.1 ++ w.1.map Subtype.val).length = m + 1 := by
    simp [orderedNil, osWordReflect, hw_val]
  have hprod_tr : prodSchwartz (fun k : Fin (m + 1) =>
      euclidTransTestFn (euclidTimeVec (ε / 2)) (shiftedGevreyBumps4D ε hε m τ y k)) =
      transConfigSchwartz (m + 1) (euclidTimeVec (ε / 2)) (prodSchwartz (shiftedGevreyBumps4D ε hε m τ y)) := by
    ext x; rw [transConfigSchwartz_apply]
    change (∏ k : Fin (m + 1), _) = ∏ k : Fin (m + 1), _
    exact Finset.prod_congr rfl fun k _ => euclidTransTestFn_apply _ _ _
  have htr_mem : prodSchwartz (fun k : Fin (m + 1) =>
      euclidTransTestFn (euclidTimeVec (ε / 2)) (shiftedGevreyBumps4D ε hε m τ y k)) ∈
      ZeroAtCoincidences (m + 1) := by
    rw [hprod_tr]
    exact transConfigSchwartz_mem_zeroAtCoincidences _ (shiftedGevreyBumps4D_mem_zeroAtCoincidences hε hτ y)
  have hpt : ∀ i : Fin (osWordReflect orderedNil.1 ++ w.1.map Subtype.val).length,
      (osWordReflect orderedNil.1 ++ w.1.map Subtype.val)[i.1] =
        euclidTransTestFn (euclidTimeVec (ε / 2)) (shiftedGevreyBumps4D ε hε m τ y (i.cast hlen)) := fun i => by
    have hnil : osWordReflect orderedNil.1 = [] := rfl
    simp only [hnil, List.nil_append, List.getElem_map]
    have hi_w : i.1 < w.1.length := by have h := i.isLt; simp only [hnil, List.nil_append, List.length_map] at h; exact h
    have hi_m : i.1 < m + 1 := by simpa [hw_val] using hi_w
    have hget : w.1[i.1]'hi_w =
        posShiftTime (((i.cast hlen).1 : ℝ) * ε + ∑ j : Fin m, if j.1 < (i.cast hlen).1 then τ j else 0)
          (add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by split_ifs; exact (hτ j).le; exact le_rfl))
          (posShiftSpace (∑ j : Fin m, if j.1 < (i.cast hlen).1 then y j else 0) (gevreyPosBump4D ε hε)) := by
      have hfn := congrArg (fun l : OSWord => l[i.1]?) hw_val
      simp only [List.getElem?_eq_getElem hi_w, List.getElem?_ofFn, hi_m, ↓reduceDIte, Option.some.injEq] at hfn
      exact hfn
    rw [hget]; ext x
    change euclidTransTestFn (euclidTimeVec _) (euclidTransTestFn (euclidSpaceVec _)
      (euclidTransTestFn (euclidTimeVec (ε / 2)) (gevreyBump4D ε hε))) x = _
    unfold shiftedGevreyBumps4D
    rw [euclidTransTestFn_add, euclidTransTestFn_add, euclidTransTestFn_add,
      add_comm (euclidTimeVec (ε / 2)), add_assoc]
  rw [evalS0List_eq_of_len_eq E.S hlen _ _ _ htr_mem hpt]
  have hsub : (⟨prodSchwartz (fun k => euclidTransTestFn (euclidTimeVec (ε / 2)) (shiftedGevreyBumps4D ε hε m τ y k)),
      htr_mem⟩ : S0Config (m + 1)) =
      transS0Config (m + 1) (euclidTimeVec (ε / 2))
        ⟨prodSchwartz (shiftedGevreyBumps4D ε hε m τ y), shiftedGevreyBumps4D_mem_zeroAtCoincidences hε hτ y⟩ :=
    Subtype.ext hprod_tr
  rw [hsub, E.trans_inv]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
