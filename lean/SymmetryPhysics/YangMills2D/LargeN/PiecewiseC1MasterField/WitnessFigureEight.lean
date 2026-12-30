/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.WitnessFigureEightMap

/-!
# Curved `C¹` Immersed Witness (b): Per-Face Geometric Enclosures of the Figure-Eight

Certifies the disjoint open lobe regions `Ω_R` and `Ω_L` of `figureEightImmersedLoop s t hs ht`
(`frontier Ω_R = faceBoundaryImage f_R`, `frontier Ω_L = faceBoundaryImage f_L`,
`volume Ω_R = ENNReal.ofReal s`, `volume Ω_L = ENNReal.ofReal t`).
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation

noncomputable section


/-- **Per-Face Geometric Enclosure for the Right Lobe (`Ω_R`) of the Figure-Eight:**
`Ω_R = {(x, y) | 0 < x < a₁ ∧ |y| < (1 / a₁) x √(a₁² - x²)}` has exact topological frontier equal
to `faceBoundaryImage f_R` and exact 2D Lebesgue measure `s`. -/
def figureEightRightEnclosure (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (figureEightImmersedLoop s t hs ht).toPlaneGraph.FaceEnclosure
      (permOrbitMk (figureEightImmersedLoop s t hs ht).toPlaneGraph.φ (fig8Edge0 s t hs ht, true)) where
  region := symRegion 0 (Real.sqrt (3 * s / 2))
    (fun x => (1 / Real.sqrt (3 * s / 2)) * x * Real.sqrt (Real.sqrt (3 * s / 2) ^ 2 - x ^ 2))
  isOpen := isOpen_symRegion (by fun_prop)
  frontier_eq := by
    let a₁ := Real.sqrt (3 * s / 2)
    have ha₁ : 0 < a₁ := Real.sqrt_pos.mpr (by positivity)
    let h : ℝ → ℝ := fun x => (1 / a₁) * x * Real.sqrt (a₁ ^ 2 - x ^ 2)
    have hh_cont : ContinuousOn h (Set.Icc 0 a₁) := by fun_prop
    have hh_pos : ∀ x ∈ Set.Ioo 0 a₁, 0 < h x := fun x hx =>
      mul_pos (mul_pos (by positivity) hx.1) (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2]))
    obtain ⟨hφ1, _, _, _⟩ := fig8_φ_values s t hs ht
    rw [frontier_symRegion ha₁ hh_cont (by simp [h]) (by simp [h]) hh_pos]
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, EmbeddedPiecewiseC1Graph.faceBoundaryImage]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨(fig8Edge0 s t hs ht, true), rfl, ?_⟩
      let α := Real.arcsin (x / a₁)
      have hdiv : x / a₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hx.1 ha₁.le, (div_le_one ha₁).mpr hx.2⟩
      have hα_mem : α ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
        ⟨Real.arcsin_nonneg.mpr hdiv.1, Real.arcsin_le_pi_div_two _⟩
      have hsin_α : Real.sin α = x / a₁ := Real.sin_arcsin (by linarith [hdiv.1]) hdiv.2
      have hcos_α : Real.cos α = Real.sqrt (1 - (x / a₁) ^ 2) := Real.cos_arcsin _
      have hcos_eq : a₁ * Real.cos α = Real.sqrt (a₁ ^ 2 - x ^ 2) := by
        rw [hcos_α]
        conv_lhs => rw [← Real.sqrt_sq ha₁.le]
        rw [← Real.sqrt_mul (sq_nonneg a₁)]
        congr 1; rw [Real.sqrt_sq ha₁.le]; field_simp [ha₁.ne']
      let u := if y ≤ 0 then α / Real.pi else 1 - α / Real.pi
      have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [u]; split_ifs
        · exact ⟨div_nonneg hα_mem.1 Real.pi_pos.le,
            (div_le_one Real.pi_pos).mpr (by linarith [hα_mem.2, Real.pi_pos])⟩
        · exact ⟨by have : α / Real.pi ≤ 1 / 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [hα_mem.2]); linarith,
            by have : 0 ≤ α / Real.pi := div_nonneg hα_mem.1 Real.pi_pos.le; linarith⟩
      refine ⟨u, hu_mem, ?_⟩
      simp only [EmbeddedPiecewiseC1Graph.dartArc, ↓reduceIte, ImmersedPiecewiseC1Loop.toPlaneGraph,
        ImmersedPiecewiseC1Loop.pieceArc, ImmersedPiecewiseC1Loop.pieceParam,
        ImmersedPiecewiseC1Loop.knotStart, ImmersedPiecewiseC1Loop.knotEnd, fig8Edge0,
        figureEightImmersedLoop, List.getElem_cons_zero, List.getElem_cons_succ, sub_zero, zero_add]
      have h2p : 2 * Real.pi * (u * (1 / 2)) = Real.pi * u := by ring
      have h4p : 4 * Real.pi * (u * (1 / 2)) = 2 * (Real.pi * u) := by ring
      rw [h2p, h4p, Real.sin_two_mul]
      have hx_calc : a₁ * Real.sin (Real.pi * u) = x := by
        dsimp only [u]; split_ifs
        · rw [mul_div_cancel₀ _ Real.pi_pos.ne', hsin_α, mul_div_cancel₀ _ ha₁.ne']
        · rw [mul_sub, mul_one, mul_div_cancel₀ _ Real.pi_pos.ne', Real.sin_pi_sub, hsin_α,
            mul_div_cancel₀ _ ha₁.ne']
      have hy_calc : -(a₁ / 2) * (2 * Real.sin (Real.pi * u) * Real.cos (Real.pi * u)) = y := by
        have hnn : 0 ≤ h x := mul_nonneg (mul_nonneg (by positivity) hx.1) (Real.sqrt_nonneg _)
        dsimp only [u]; split_ifs with hyle
        · rw [mul_div_cancel₀ _ Real.pi_pos.ne', hsin_α]
          have hval : -(a₁ / 2) * (2 * (x / a₁) * Real.cos α) = -h x := by
            dsimp only [h]; rw [← hcos_eq]; field_simp [ha₁.ne']
          rw [hval]
          rcases hy with rfl | rfl
          · linarith
          · rfl
        · rw [mul_sub, mul_one, mul_div_cancel₀ _ Real.pi_pos.ne', Real.sin_pi_sub,
            Real.cos_pi_sub, hsin_α]
          have hval : -(a₁ / 2) * (2 * (x / a₁) * -Real.cos α) = h x := by
            dsimp only [h]; rw [← hcos_eq]; field_simp [ha₁.ne']
          rw [hval]
          rcases hy with rfl | rfl
          · rfl
          · linarith
      exact Prod.ext hx_calc hy_calc
    · rintro ⟨d, hd, u, hu, hpos⟩
      have hd_eq : d = (fig8Edge0 s t hs ht, true) := by
        rw [permOrbitMk_eq_iff] at hd
        rcases hd with ⟨n, hn⟩
        have hfix : ∀ k : ℕ, ((figureEightImmersedLoop s t hs ht).toPlaneGraph.φ ^ k)
            (fig8Edge0 s t hs ht, true) = (fig8Edge0 s t hs ht, true) := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hφ1]
        -- Use symmetry: `permReach φ (e0, true) d` gives `d = (e0, true)`
        rcases permReach_symm _ ⟨n, hn⟩ with ⟨m, hm⟩
        rw [hfix m] at hm; exact hm.symm
      subst hd_eq
      simp only [EmbeddedPiecewiseC1Graph.dartArc, ↓reduceIte, ImmersedPiecewiseC1Loop.toPlaneGraph,
        ImmersedPiecewiseC1Loop.pieceArc, ImmersedPiecewiseC1Loop.pieceParam,
        ImmersedPiecewiseC1Loop.knotStart, ImmersedPiecewiseC1Loop.knotEnd, fig8Edge0,
        figureEightImmersedLoop, List.getElem_cons_zero, List.getElem_cons_succ, sub_zero,
        zero_add] at hpos
      have hx_eq : x = a₁ * Real.sin (Real.pi * u) := by
        have := (congrArg Prod.fst hpos).symm; rwa [show 2 * Real.pi * (u * (1 / 2)) = Real.pi * u by ring] at this
      have hy_eq : y = -(a₁ / 2) * Real.sin (2 * (Real.pi * u)) := by
        have := (congrArg Prod.snd hpos).symm; rwa [show 4 * Real.pi * (u * (1 / 2)) = 2 * (Real.pi * u) by ring] at this
      have hsin_nn : 0 ≤ Real.sin (Real.pi * u) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu.1) (by nlinarith [hu.2, Real.pi_pos])
      have hx_mem : x ∈ Set.Icc 0 a₁ :=
        ⟨by rw [hx_eq]; exact mul_nonneg ha₁.le hsin_nn,
         by rw [hx_eq]; nlinarith [Real.sin_le_one (Real.pi * u)]⟩
      have hsq : a₁ ^ 2 - x ^ 2 = (a₁ * Real.cos (Real.pi * u)) ^ 2 := by
        rw [hx_eq]; linear_combination -(a₁ ^ 2) * Real.sin_sq_add_cos_sq (Real.pi * u)
      refine ⟨hx_mem, ?_⟩
      rw [hy_eq, Real.sin_two_mul]; dsimp only [h]
      rw [hsq, hx_eq, Real.sqrt_sq_eq_abs]
      rcases le_or_gt 0 (Real.cos (Real.pi * u)) with hcn | hcp
      · right; rw [abs_of_nonneg (mul_nonneg ha₁.le hcn)]; field_simp [ha₁.ne']
      · left; rw [abs_of_neg (mul_neg_of_pos_of_neg ha₁ hcp)]; field_simp [ha₁.ne']
  area_eq := by
    let a₁ := Real.sqrt (3 * s / 2)
    have ha₁ : 0 < a₁ := Real.sqrt_pos.mpr (by positivity)
    have ha₁_sq : a₁ ^ 2 = 3 * s / 2 := Real.sq_sqrt (by positivity)
    let h : ℝ → ℝ := fun x => (1 / a₁) * x * Real.sqrt (a₁ ^ 2 - x ^ 2)
    have hh_cont : ContinuousOn h (Set.Icc 0 a₁) := by fun_prop
    have hh_pos : ∀ x ∈ Set.Ioo 0 a₁, 0 < h x := fun x hx =>
      mul_pos (mul_pos (by positivity) hx.1) (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2]))
    obtain ⟨hA0, _⟩ := fig8_faceAreas s t hs ht
    rw [volume_symRegion ha₁.le hh_cont (fun x hx => (hh_pos x hx).le), hA0]
    congr 1
    rw [show ∫ x in (0 : ℝ)..a₁, h x = a₁ ^ 2 / 3 from integral_gerono_lobe ha₁, ha₁_sq]
    ring

/-- **Per-Face Geometric Enclosure for the Left Lobe (`Ω_L`) of the Figure-Eight:**
`Ω_L = {(x, y) | -a₂ < x < 0 ∧ |y| < (1 / a₂) (-x) √(a₂² - x²)}` has exact topological frontier
equal to `faceBoundaryImage f_L`, exact 2D Lebesgue measure `t`, and is disjoint from `Ω_R`. -/
def figureEightLeftEnclosure (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (figureEightImmersedLoop s t hs ht).toPlaneGraph.FaceEnclosure
      (permOrbitMk (figureEightImmersedLoop s t hs ht).toPlaneGraph.φ (fig8Edge1 s t hs ht, false)) where
  region := symRegion (-Real.sqrt (3 * t / 2)) 0
    (fun x => (1 / Real.sqrt (3 * t / 2)) * (-x) * Real.sqrt (Real.sqrt (3 * t / 2) ^ 2 - x ^ 2))
  isOpen := isOpen_symRegion (by fun_prop)
  frontier_eq := by
    let a₂ := Real.sqrt (3 * t / 2)
    have ha₂ : 0 < a₂ := Real.sqrt_pos.mpr (by positivity)
    let h : ℝ → ℝ := fun x => (1 / a₂) * (-x) * Real.sqrt (a₂ ^ 2 - x ^ 2)
    have hh_cont : ContinuousOn h (Set.Icc (-a₂) 0) := by fun_prop
    have hh_pos : ∀ x ∈ Set.Ioo (-a₂) 0, 0 < h x := fun x hx =>
      mul_pos (mul_pos (by positivity) (by linarith [hx.2])) (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2]))
    obtain ⟨_, hφ2, _, _⟩ := fig8_φ_values s t hs ht
    rw [frontier_symRegion (by linarith) hh_cont (by simp [h]) (by simp [h]) hh_pos]
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, EmbeddedPiecewiseC1Graph.faceBoundaryImage]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨(fig8Edge1 s t hs ht, false), rfl, ?_⟩
      let α := Real.arcsin (-x / a₂)
      have hdiv : -x / a₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hx.2]) ha₂.le, (div_le_one ha₂).mpr (by linarith [hx.1])⟩
      have hα_mem : α ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
        ⟨Real.arcsin_nonneg.mpr hdiv.1, Real.arcsin_le_pi_div_two _⟩
      have hsin_α : Real.sin α = -x / a₂ := Real.sin_arcsin (by linarith [hdiv.1]) hdiv.2
      have hcos_eq : a₂ * Real.cos α = Real.sqrt (a₂ ^ 2 - x ^ 2) := by
        rw [Real.cos_arcsin]
        conv_lhs => rw [← Real.sqrt_sq ha₂.le]
        rw [← Real.sqrt_mul (sq_nonneg a₂)]
        congr 1; rw [Real.sqrt_sq ha₂.le]; field_simp [ha₂.ne']
      let u := if y ≤ 0 then α / Real.pi else 1 - α / Real.pi
      have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [u]; split_ifs
        · exact ⟨div_nonneg hα_mem.1 Real.pi_pos.le,
            (div_le_one Real.pi_pos).mpr (by linarith [hα_mem.2, Real.pi_pos])⟩
        · exact ⟨by have : α / Real.pi ≤ 1 / 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [hα_mem.2]); linarith,
            by have : 0 ≤ α / Real.pi := div_nonneg hα_mem.1 Real.pi_pos.le; linarith⟩
      refine ⟨1 - u, ⟨by linarith [hu_mem.2], by linarith [hu_mem.1]⟩, ?_⟩
      simp only [EmbeddedPiecewiseC1Graph.dartArc, Bool.false_eq_true, ↓reduceIte,
        PiecewiseC1Arc.reverse, ImmersedPiecewiseC1Loop.toPlaneGraph,
        ImmersedPiecewiseC1Loop.pieceArc, ImmersedPiecewiseC1Loop.pieceParam,
        ImmersedPiecewiseC1Loop.knotStart, ImmersedPiecewiseC1Loop.knotEnd, fig8Edge1,
        figureEightImmersedLoop, one_ne_zero, List.getElem_cons_zero, List.getElem_cons_succ,
        sub_sub_cancel]
      have h2p : 2 * Real.pi * (1 / 2 + u * (1 - 1 / 2)) = Real.pi * u + Real.pi := by ring
      have h4p : 4 * Real.pi * (1 / 2 + u * (1 - 1 / 2)) = 2 * (Real.pi * u) + 2 * Real.pi := by ring
      rw [h2p, h4p, Real.sin_add_pi, Real.sin_add_two_pi, Real.sin_two_mul]
      have hx_calc : a₂ * -Real.sin (Real.pi * u) = x := by
        dsimp only [u]; split_ifs
        · rw [mul_div_cancel₀ _ Real.pi_pos.ne', hsin_α]; field_simp [ha₂.ne']
        · rw [mul_sub, mul_one, mul_div_cancel₀ _ Real.pi_pos.ne', Real.sin_pi_sub, hsin_α]
          field_simp [ha₂.ne']
      have hy_calc : -(a₂ / 2) * (2 * Real.sin (Real.pi * u) * Real.cos (Real.pi * u)) = y := by
        have hnn : 0 ≤ h x := mul_nonneg (mul_nonneg (by positivity) (by linarith [hx.2])) (Real.sqrt_nonneg _)
        dsimp only [u]; split_ifs with hyle
        · rw [mul_div_cancel₀ _ Real.pi_pos.ne', hsin_α]
          have hval : -(a₂ / 2) * (2 * (-x / a₂) * Real.cos α) = -h x := by
            dsimp only [h]; rw [← hcos_eq]; field_simp [ha₂.ne']
          rw [hval]; rcases hy with rfl | rfl <;> linarith
        · rw [mul_sub, mul_one, mul_div_cancel₀ _ Real.pi_pos.ne', Real.sin_pi_sub,
            Real.cos_pi_sub, hsin_α]
          have hval : -(a₂ / 2) * (2 * (-x / a₂) * -Real.cos α) = h x := by
            dsimp only [h]; rw [← hcos_eq]; field_simp [ha₂.ne']
          rw [hval]; rcases hy with rfl | rfl <;> linarith
      exact Prod.ext hx_calc hy_calc
    · rintro ⟨d, hd, w, hw, hpos⟩
      have hd_eq : d = (fig8Edge1 s t hs ht, false) := by
        rw [permOrbitMk_eq_iff] at hd
        have hfix : ∀ k : ℕ, ((figureEightImmersedLoop s t hs ht).toPlaneGraph.φ ^ k)
            (fig8Edge1 s t hs ht, false) = (fig8Edge1 s t hs ht, false) := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hφ2]
        rcases permReach_symm _ hd with ⟨m, hm⟩
        rw [hfix m] at hm; exact hm.symm
      subst hd_eq
      simp only [EmbeddedPiecewiseC1Graph.dartArc, Bool.false_eq_true, ↓reduceIte,
        PiecewiseC1Arc.reverse, ImmersedPiecewiseC1Loop.toPlaneGraph,
        ImmersedPiecewiseC1Loop.pieceArc, ImmersedPiecewiseC1Loop.pieceParam,
        ImmersedPiecewiseC1Loop.knotStart, ImmersedPiecewiseC1Loop.knotEnd, fig8Edge1,
        figureEightImmersedLoop, one_ne_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hpos
      set u := 1 - w
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
      have h2p : 2 * Real.pi * (1 / 2 + u * (1 - 1 / 2)) = Real.pi * u + Real.pi := by ring
      have h4p : 4 * Real.pi * (1 / 2 + u * (1 - 1 / 2)) = 2 * (Real.pi * u) + 2 * Real.pi := by ring
      have hx_eq : x = -a₂ * Real.sin (Real.pi * u) := by
        have := (congrArg Prod.fst hpos).symm
        change x = a₂ * Real.sin (2 * Real.pi * (1 / 2 + u * (1 - 1 / 2))) at this
        rw [h2p, Real.sin_add_pi] at this; linarith
      have hy_eq : y = -(a₂ / 2) * Real.sin (2 * (Real.pi * u)) := by
        have := (congrArg Prod.snd hpos).symm
        change y = -(a₂ / 2) * Real.sin (4 * Real.pi * (1 / 2 + u * (1 - 1 / 2))) at this
        rwa [h4p, Real.sin_add_two_pi] at this
      have hsin_nn : 0 ≤ Real.sin (Real.pi * u) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu.1) (by nlinarith [hu.2, Real.pi_pos])
      have hx_mem : x ∈ Set.Icc (-a₂) 0 :=
        ⟨by rw [hx_eq]; nlinarith [Real.sin_le_one (Real.pi * u)],
         by rw [hx_eq]; nlinarith⟩
      have hsq : a₂ ^ 2 - x ^ 2 = (a₂ * Real.cos (Real.pi * u)) ^ 2 := by
        rw [hx_eq]; linear_combination -(a₂ ^ 2) * Real.sin_sq_add_cos_sq (Real.pi * u)
      refine ⟨hx_mem, ?_⟩
      rw [hy_eq, Real.sin_two_mul]; dsimp only [h]
      rw [hsq, hx_eq, Real.sqrt_sq_eq_abs]
      rcases le_or_gt 0 (Real.cos (Real.pi * u)) with hcn | hcp
      · right; rw [abs_of_nonneg (mul_nonneg ha₂.le hcn)]; field_simp [ha₂.ne']
      · left; rw [abs_of_neg (mul_neg_of_pos_of_neg ha₂ hcp)]; field_simp [ha₂.ne']
  area_eq := by
    let a₂ := Real.sqrt (3 * t / 2)
    have ha₂ : 0 < a₂ := Real.sqrt_pos.mpr (by positivity)
    have ha₂_sq : a₂ ^ 2 = 3 * t / 2 := Real.sq_sqrt (by positivity)
    let h : ℝ → ℝ := fun x => (1 / a₂) * (-x) * Real.sqrt (a₂ ^ 2 - x ^ 2)
    have hh_cont : ContinuousOn h (Set.Icc (-a₂) 0) := by fun_prop
    have hh_pos : ∀ x ∈ Set.Ioo (-a₂) 0, 0 < h x := fun x hx =>
      mul_pos (mul_pos (by positivity) (by linarith [hx.2])) (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2]))
    obtain ⟨_, hA1⟩ := fig8_faceAreas s t hs ht
    rw [volume_symRegion (by linarith) hh_cont (fun x hx => (hh_pos x hx).le), hA1]
    congr 1
    have hneg_int : ∫ x in (-a₂)..0, h x = ∫ x in (0 : ℝ)..a₂, (1 / a₂) * x * Real.sqrt (a₂ ^ 2 - x ^ 2) := by
      have hc := intervalIntegral.integral_comp_neg (a := -a₂) (b := 0)
        (f := fun x => (1 / a₂) * x * Real.sqrt (a₂ ^ 2 - x ^ 2))
      simpa [h] using hc
    rw [hneg_int, integral_gerono_lobe ha₂, ha₂_sq]; ring

lemma figureEight_enclosures_disjoint (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Disjoint (figureEightRightEnclosure s t hs ht).region (figureEightLeftEnclosure s t hs ht).region := by
  rw [Set.disjoint_left]
  intro p hpR hpL
  dsimp only [figureEightRightEnclosure, figureEightLeftEnclosure, symRegion] at hpR hpL
  linarith [hpR.1, hpL.2.1]

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
