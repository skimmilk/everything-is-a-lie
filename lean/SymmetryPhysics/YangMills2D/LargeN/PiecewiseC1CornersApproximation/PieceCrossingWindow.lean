/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.CornerLinearization
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.LocalLinearization

/-!
# Piece-Local `2×2` Crossing-Window Linearization for Variable-Mesh Partitions

Near any transverse self-intersection `γ_{k₁}(t₁) = γ_{k₂}(t₂)` (`cross2 (vel₁) (vel₂) ≠ 0`,
`t₁, t₂ ∈ (0, 1)`) of a `GenericPiecewiseC1Loop`, proves two general variable-step-size Cramer's-rule
theorems under a uniform mesh bound `H > 0` and endpoint separation `≥ c_gap * H`:

1. **Uniqueness & strict interiority (`piece_crossing_window_unique`):**
   if chords `[γ_{k₁}(a₁), γ_{k₁}(b₁)]` (`0 < b₁ - a₁ ≤ H`) and `[γ_{k₂}(a₂), γ_{k₂}(b₂)]`
   (`0 < b₂ - a₂ ≤ H`) meet inside the `δ`-crossing window, then `a₁ < t₁ < b₁`, `a₂ < t₂ < b₂`,
   the intersection lies strictly in BOTH open segments (`0 < s, s' < 1`), and
   `dist p (γ_{k₁}(t₁)) ≤ 2 * v_max * H`.
2. **Existence & sign preservation (`piece_crossing_window_exists`):**
   for the unique straddling pair (`a₁ < t₁ < b₁`, `a₂ < t₂ < b₂`), the two chords DO intersect
   strictly in their open interiors with `0 < D * cross2 chord₁ chord₂`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

namespace GenericPiecewiseC1Loop

variable (γ : GenericPiecewiseC1Loop)

/-- Linearization helper in the local tangent frame `(vel₁, vel₂)` at a transverse crossing. -/
private lemma local_frame_bounds {k₁ k₂ : Fin γ.numPieces} {v_max t₁ t₂ δ c_gap : ℝ}
    (hv_max : 0 < v_max)
    (hbnd : ∀ (k : Fin γ.numPieces) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → normSq2 (γ.pieceVel k t) ≤ v_max ^ 2)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1)
    (hpos_eq : γ.piecePos k₁ t₁ = γ.piecePos k₂ t₂)
    (hD : cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂) ≠ 0)
    (hvar1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |τ - t₁| ≤ δ →
      |(γ.pieceVel k₁ τ).1 - (γ.pieceVel k₁ t₁).1| ≤
        |cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max) ∧
      |(γ.pieceVel k₁ τ).2 - (γ.pieceVel k₁ t₁).2| ≤
        |cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max))
    (hvar2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |τ - t₂| ≤ δ →
      |(γ.pieceVel k₂ τ).1 - (γ.pieceVel k₂ t₂).1| ≤
        |cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max) ∧
      |(γ.pieceVel k₂ τ).2 - (γ.pieceVel k₂ t₂).2| ≤
        |cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max)) :
    let D := cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂)
    let C_err := min (1 / 8) (c_gap / 16)
    let u₁ : ℝ × ℝ → ℝ := fun q => cross2 (sub2 q (γ.piecePos k₁ t₁)) (γ.pieceVel k₂ t₂) / D
    let u₂ : ℝ × ℝ → ℝ := fun q => cross2 (γ.pieceVel k₁ t₁) (sub2 q (γ.piecePos k₁ t₁)) / D
    (∀ x ∈ Set.Icc (0 : ℝ) 1, |x - t₁| ≤ δ →
      |u₁ (γ.piecePos k₁ x) - (x - t₁)| ≤ C_err * |x - t₁| ∧
      |u₂ (γ.piecePos k₁ x)| ≤ C_err * |x - t₁|) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, |y - t₂| ≤ δ →
      |u₁ (γ.piecePos k₂ y)| ≤ C_err * |y - t₂| ∧
      |u₂ (γ.piecePos k₂ y) - (y - t₂)| ≤ C_err * |y - t₂|) := by
  intro D C_err u₁ u₂
  have hD_abs : 0 < |D| := abs_pos.mpr hD
  set ε : ℝ := |D| * C_err / (2 * v_max)
  have hε_eq : 2 * v_max * ε / |D| = C_err := by
    dsimp only [ε]; field_simp [hv_max.ne', hD_abs.ne']
  have hv1_1 : |(γ.pieceVel k₁ t₁).1| ≤ v_max := abs_fst_le_of_normSq2_le hv_max.le (hbnd k₁ t₁ ht₁)
  have hv1_2 : |(γ.pieceVel k₁ t₁).2| ≤ v_max := abs_snd_le_of_normSq2_le hv_max.le (hbnd k₁ t₁ ht₁)
  have hv2_1 : |(γ.pieceVel k₂ t₂).1| ≤ v_max := abs_fst_le_of_normSq2_le hv_max.le (hbnd k₂ t₂ ht₂)
  have hv2_2 : |(γ.pieceVel k₂ t₂).2| ≤ v_max := abs_snd_le_of_normSq2_le hv_max.le (hbnd k₂ t₂ ht₂)
  have hchord_sym : ∀ (k : Fin γ.numPieces) (t₀ x : ℝ),
      t₀ ∈ Set.Icc (0 : ℝ) 1 → x ∈ Set.Icc (0 : ℝ) 1 → |x - t₀| ≤ δ →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, |τ - t₀| ≤ δ →
        |(γ.pieceVel k τ).1 - (γ.pieceVel k t₀).1| ≤ ε ∧
        |(γ.pieceVel k τ).2 - (γ.pieceVel k t₀).2| ≤ ε) →
      |((γ.piecePos k x).1 - (γ.piecePos k t₀).1) - (x - t₀) * (γ.pieceVel k t₀).1| ≤ |x - t₀| * ε ∧
      |((γ.piecePos k x).2 - (γ.piecePos k t₀).2) - (x - t₀) * (γ.pieceVel k t₀).2| ≤ |x - t₀| * ε := by
    intro k t₀ x ht₀ hx hxt hvk
    rcases le_total t₀ x with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact γ.piece_chord_approx k ht₀ hx hle fun τ hτ =>
        hvk τ (Set.Icc_subset_Icc ht₀.1 hx.2 hτ) (by
          rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)]
          exact (sub_le_sub_right hτ.2 t₀).trans (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hxt))
    · have hc := γ.piece_chord_approx k hx ht₀ hle fun τ hτ =>
        hvk τ (Set.Icc_subset_Icc hx.1 ht₀.2 hτ) (by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
          exact (sub_le_sub_left hτ.1 t₀).trans (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hxt))
      rw [abs_sub_comm x t₀, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact ⟨by rw [← abs_neg]; convert hc.1 using 2; ring,
             by rw [← abs_neg]; convert hc.2 using 2; ring⟩
  constructor
  · intro x hx hxt
    have hch := hchord_sym k₁ t₁ x ht₁ hx hxt hvar1
    set e₁ := ((γ.piecePos k₁ x).1 - (γ.piecePos k₁ t₁).1) - (x - t₁) * (γ.pieceVel k₁ t₁).1
    set e₂ := ((γ.piecePos k₁ x).2 - (γ.piecePos k₁ t₁).2) - (x - t₁) * (γ.pieceVel k₁ t₁).2
    have hε_nn : 0 ≤ ε := le_trans (abs_nonneg _) (hvar1 t₁ ht₁ (by simp; linarith [abs_nonneg (x - t₁)])).1
    have hb1 : |e₁ * (γ.pieceVel k₂ t₂).2 - e₂ * (γ.pieceVel k₂ t₂).1| ≤ 2 * v_max * (|x - t₁| * ε) := by
      have h1 : |e₁ * (γ.pieceVel k₂ t₂).2| ≤ (|x - t₁| * ε) * v_max := by
        rw [abs_mul]; exact mul_le_mul hch.1 hv2_2 (abs_nonneg _) (by positivity)
      have h2 : |e₂ * (γ.pieceVel k₂ t₂).1| ≤ (|x - t₁| * ε) * v_max := by
        rw [abs_mul]; exact mul_le_mul hch.2 hv2_1 (abs_nonneg _) (by positivity)
      linarith only [abs_sub (e₁ * (γ.pieceVel k₂ t₂).2) (e₂ * (γ.pieceVel k₂ t₂).1), h1, h2]
    have hb2 : |(γ.pieceVel k₁ t₁).1 * e₂ - (γ.pieceVel k₁ t₁).2 * e₁| ≤ 2 * v_max * (|x - t₁| * ε) := by
      have h1 : |(γ.pieceVel k₁ t₁).1 * e₂| ≤ v_max * (|x - t₁| * ε) := by
        rw [abs_mul]; exact mul_le_mul hv1_1 hch.2 (abs_nonneg _) hv_max.le
      have h2 : |(γ.pieceVel k₁ t₁).2 * e₁| ≤ v_max * (|x - t₁| * ε) := by
        rw [abs_mul]; exact mul_le_mul hv1_2 hch.1 (abs_nonneg _) hv_max.le
      linarith only [abs_sub ((γ.pieceVel k₁ t₁).1 * e₂) ((γ.pieceVel k₁ t₁).2 * e₁), h1, h2]
    constructor
    · have hrew : u₁ (γ.piecePos k₁ x) - (x - t₁) =
          (e₁ * (γ.pieceVel k₂ t₂).2 - e₂ * (γ.pieceVel k₂ t₂).1) / D := by
        dsimp only [u₁]
        rw [show x - t₁ = (x - t₁) * D / D from (mul_div_cancel_right₀ (x - t₁) hD).symm, ← sub_div]
        congr 1; dsimp only [e₁, e₂, D]; unfold cross2 sub2; ring
      rw [hrew, abs_div]
      calc |e₁ * (γ.pieceVel k₂ t₂).2 - e₂ * (γ.pieceVel k₂ t₂).1| / |D|
          ≤ 2 * v_max * (|x - t₁| * ε) / |D| := div_le_div_of_nonneg_right hb1 hD_abs.le
        _ = (2 * v_max * ε / |D|) * |x - t₁| := by ring
        _ = C_err * |x - t₁| := by rw [hε_eq]
    · have hrew : u₂ (γ.piecePos k₁ x) =
          ((γ.pieceVel k₁ t₁).1 * e₂ - (γ.pieceVel k₁ t₁).2 * e₁) / D := by
        dsimp only [u₂, e₁, e₂]; congr 1; unfold cross2 sub2; ring
      rw [hrew, abs_div]
      calc |(γ.pieceVel k₁ t₁).1 * e₂ - (γ.pieceVel k₁ t₁).2 * e₁| / |D|
          ≤ 2 * v_max * (|x - t₁| * ε) / |D| := div_le_div_of_nonneg_right hb2 hD_abs.le
        _ = (2 * v_max * ε / |D|) * |x - t₁| := by ring
        _ = C_err * |x - t₁| := by rw [hε_eq]
  · intro y hy hyt
    have hch := hchord_sym k₂ t₂ y ht₂ hy hyt hvar2
    set e₁ := ((γ.piecePos k₂ y).1 - (γ.piecePos k₂ t₂).1) - (y - t₂) * (γ.pieceVel k₂ t₂).1
    set e₂ := ((γ.piecePos k₂ y).2 - (γ.piecePos k₂ t₂).2) - (y - t₂) * (γ.pieceVel k₂ t₂).2
    have hε_nn : 0 ≤ ε := le_trans (abs_nonneg _) (hvar2 t₂ ht₂ (by simp; linarith [abs_nonneg (y - t₂)])).1
    have hb1 : |e₁ * (γ.pieceVel k₂ t₂).2 - e₂ * (γ.pieceVel k₂ t₂).1| ≤ 2 * v_max * (|y - t₂| * ε) := by
      have h1 : |e₁ * (γ.pieceVel k₂ t₂).2| ≤ (|y - t₂| * ε) * v_max := by
        rw [abs_mul]; exact mul_le_mul hch.1 hv2_2 (abs_nonneg _) (by positivity)
      have h2 : |e₂ * (γ.pieceVel k₂ t₂).1| ≤ (|y - t₂| * ε) * v_max := by
        rw [abs_mul]; exact mul_le_mul hch.2 hv2_1 (abs_nonneg _) (by positivity)
      linarith only [abs_sub (e₁ * (γ.pieceVel k₂ t₂).2) (e₂ * (γ.pieceVel k₂ t₂).1), h1, h2]
    have hb2 : |(γ.pieceVel k₁ t₁).1 * e₂ - (γ.pieceVel k₁ t₁).2 * e₁| ≤ 2 * v_max * (|y - t₂| * ε) := by
      have h1 : |(γ.pieceVel k₁ t₁).1 * e₂| ≤ v_max * (|y - t₂| * ε) := by
        rw [abs_mul]; exact mul_le_mul hv1_1 hch.2 (abs_nonneg _) hv_max.le
      have h2 : |(γ.pieceVel k₁ t₁).2 * e₁| ≤ v_max * (|y - t₂| * ε) := by
        rw [abs_mul]; exact mul_le_mul hv1_2 hch.1 (abs_nonneg _) hv_max.le
      linarith only [abs_sub ((γ.pieceVel k₁ t₁).1 * e₂) ((γ.pieceVel k₁ t₁).2 * e₁), h1, h2]
    constructor
    · have hrew : u₁ (γ.piecePos k₂ y) =
          (e₁ * (γ.pieceVel k₂ t₂).2 - e₂ * (γ.pieceVel k₂ t₂).1) / D := by
        dsimp only [u₁, e₁, e₂]; rw [hpos_eq]; congr 1; unfold cross2 sub2; ring
      rw [hrew, abs_div]
      calc |e₁ * (γ.pieceVel k₂ t₂).2 - e₂ * (γ.pieceVel k₂ t₂).1| / |D|
          ≤ 2 * v_max * (|y - t₂| * ε) / |D| := div_le_div_of_nonneg_right hb1 hD_abs.le
        _ = (2 * v_max * ε / |D|) * |y - t₂| := by ring
        _ = C_err * |y - t₂| := by rw [hε_eq]
    · have hrew : u₂ (γ.piecePos k₂ y) - (y - t₂) =
          ((γ.pieceVel k₁ t₁).1 * e₂ - (γ.pieceVel k₁ t₁).2 * e₁) / D := by
        dsimp only [u₂]
        rw [hpos_eq, show y - t₂ = (y - t₂) * D / D from (mul_div_cancel_right₀ (y - t₂) hD).symm, ← sub_div]
        congr 1; dsimp only [e₁, e₂, D]; unfold cross2 sub2; ring
      rw [hrew, abs_div]
      calc |(γ.pieceVel k₁ t₁).1 * e₂ - (γ.pieceVel k₁ t₁).2 * e₁| / |D|
          ≤ 2 * v_max * (|y - t₂| * ε) / |D| := div_le_div_of_nonneg_right hb2 hD_abs.le
        _ = (2 * v_max * ε / |D|) * |y - t₂| := by ring
        _ = C_err * |y - t₂| := by rw [hε_eq]

/-- **Piece-Local Crossing-Window Uniqueness & Interiority (Variable Mesh):**
if chords `[γ_{k₁}(a₁), γ_{k₁}(b₁)]` (`0 < b₁ - a₁ ≤ H`) and `[γ_{k₂}(a₂), γ_{k₂}(b₂)]`
(`0 < b₂ - a₂ ≤ H`) inside the `δ`-crossing window meet at `p`, and all four endpoints stay at
distance `≥ c_gap * H` from `t₁` and `t₂`, then `a₁ < t₁ < b₁`, `a₂ < t₂ < b₂`, `p` lies strictly
in BOTH open segments, and `dist p (γ_{k₁}(t₁)) ≤ 2 * v_max * H`. -/
theorem piece_crossing_window_unique {k₁ k₂ : Fin γ.numPieces}
    {v_max t₁ t₂ δ c_gap H a₁ b₁ a₂ b₂ s s' : ℝ}
    (hv_max : 0 < v_max)
    (hbnd : ∀ (k : Fin γ.numPieces) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → normSq2 (γ.pieceVel k t) ≤ v_max ^ 2)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1)
    (hpos_eq : γ.piecePos k₁ t₁ = γ.piecePos k₂ t₂)
    (hD : cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂) ≠ 0)
    (hc_pos : 0 < c_gap) (hH_pos : 0 < H)
    (hvar1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |τ - t₁| ≤ δ →
      |(γ.pieceVel k₁ τ).1 - (γ.pieceVel k₁ t₁).1| ≤
        |cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max) ∧
      |(γ.pieceVel k₁ τ).2 - (γ.pieceVel k₁ t₁).2| ≤
        |cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max))
    (hvar2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |τ - t₂| ≤ δ →
      |(γ.pieceVel k₂ τ).1 - (γ.pieceVel k₂ t₂).1| ≤
        |cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max) ∧
      |(γ.pieceVel k₂ τ).2 - (γ.pieceVel k₂ t₂).2| ≤
        |cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max))
    (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1)
    (h1_lt : a₁ < b₁) (h1_le : b₁ - a₁ ≤ H)
    (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1) (hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1)
    (h2_lt : a₂ < b₂) (h2_le : b₂ - a₂ ≤ H)
    (h1_in : |a₁ - t₁| ≤ δ ∧ |b₁ - t₁| ≤ δ) (h2_in : |a₂ - t₂| ≤ δ ∧ |b₂ - t₂| ≤ δ)
    (hgap1 : c_gap * H ≤ |a₁ - t₁| ∧ c_gap * H ≤ |b₁ - t₁|)
    (hgap2 : c_gap * H ≤ |a₂ - t₂| ∧ c_gap * H ≤ |b₂ - t₂|)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    (hmeet : segPos (γ.piecePos k₁ a₁) (γ.piecePos k₁ b₁) s =
             segPos (γ.piecePos k₂ a₂) (γ.piecePos k₂ b₂) s') :
    a₁ < t₁ ∧ t₁ < b₁ ∧ a₂ < t₂ ∧ t₂ < b₂ ∧
    0 < s ∧ s < 1 ∧ 0 < s' ∧ s' < 1 ∧
    dist (segPos (γ.piecePos k₁ a₁) (γ.piecePos k₁ b₁) s) (γ.piecePos k₁ t₁) ≤ 2 * v_max * H := by
  have hfr := γ.local_frame_bounds hv_max hbnd ht₁ ht₂ hpos_eq hD hvar1 hvar2
  set D := cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂)
  set C_err : ℝ := min (1 / 8) (c_gap / 16)
  have hC_pos : 0 < C_err := lt_min (by norm_num) (by positivity)
  have hC_8 : C_err ≤ 1 / 8 := min_le_left _ _
  have hC_16 : C_err ≤ c_gap / 16 := min_le_right _ _
  let u₁ : ℝ × ℝ → ℝ := fun q => cross2 (sub2 q (γ.piecePos k₁ t₁)) (γ.pieceVel k₂ t₂) / D
  let u₂ : ℝ × ℝ → ℝ := fun q => cross2 (γ.pieceVel k₁ t₁) (sub2 q (γ.piecePos k₁ t₁)) / D
  have hu1_aff : ∀ p q r : ℝ × ℝ, ∀ t : ℝ, p = segPos q r t → u₁ p = (1 - t) * u₁ q + t * u₁ r := by
    intro p q r t hp; rw [hp]; dsimp only [u₁]; unfold cross2 sub2 segPos; ring
  have hu2_aff : ∀ p q r : ℝ × ℝ, ∀ t : ℝ, p = segPos q r t → u₂ p = (1 - t) * u₂ q + t * u₂ r := by
    intro p q r t hp; rw [hp]; dsimp only [u₂]; unfold cross2 sub2 segPos; ring
  set p := segPos (γ.piecePos k₁ a₁) (γ.piecePos k₁ b₁) s
  set x := (1 - s) * a₁ + s * b₁
  set y := (1 - s') * a₂ + s' * b₂
  have h1s : 0 ≤ 1 - s := by linarith only [hs.2]
  have h1s' : 0 ≤ 1 - s' := by linarith only [hs'.2]
  set M₁ := (1 - s) * |a₁ - t₁| + s * |b₁ - t₁|
  set M₂ := (1 - s') * |a₂ - t₂| + s' * |b₂ - t₂|
  have h1a := hfr.1 a₁ ha₁ h1_in.1; have h1b := hfr.1 b₁ hb₁ h1_in.2
  have h2a := hfr.2 a₂ ha₂ h2_in.1; have h2b := hfr.2 b₂ hb₂ h2_in.2
  have hu1_p1 : |u₁ p - (x - t₁)| ≤ C_err * M₁ := by
    have hrew : u₁ p - (x - t₁) = (1 - s) * (u₁ (γ.piecePos k₁ a₁) - (a₁ - t₁)) +
        s * (u₁ (γ.piecePos k₁ b₁) - (b₁ - t₁)) := by
      rw [hu1_aff p _ _ s rfl]; dsimp only [x]; ring
    rw [hrew]
    calc |(1 - s) * (u₁ (γ.piecePos k₁ a₁) - (a₁ - t₁)) + s * (u₁ (γ.piecePos k₁ b₁) - (b₁ - t₁))|
        ≤ |(1 - s) * (u₁ (γ.piecePos k₁ a₁) - (a₁ - t₁))| + |s * (u₁ (γ.piecePos k₁ b₁) - (b₁ - t₁))| :=
          abs_add_le _ _
      _ = (1 - s) * |u₁ (γ.piecePos k₁ a₁) - (a₁ - t₁)| + s * |u₁ (γ.piecePos k₁ b₁) - (b₁ - t₁)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1s, abs_of_nonneg hs.1]
      _ ≤ (1 - s) * (C_err * |a₁ - t₁|) + s * (C_err * |b₁ - t₁|) := by
          nlinarith only [h1s, hs.1, h1a.1, h1b.1]
      _ = C_err * M₁ := by dsimp only [M₁]; ring
  have hu2_p1 : |u₂ p| ≤ C_err * M₁ := by
    rw [hu2_aff p _ _ s rfl]
    calc |(1 - s) * u₂ (γ.piecePos k₁ a₁) + s * u₂ (γ.piecePos k₁ b₁)|
        ≤ |(1 - s) * u₂ (γ.piecePos k₁ a₁)| + |s * u₂ (γ.piecePos k₁ b₁)| := abs_add_le _ _
      _ = (1 - s) * |u₂ (γ.piecePos k₁ a₁)| + s * |u₂ (γ.piecePos k₁ b₁)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1s, abs_of_nonneg hs.1]
      _ ≤ (1 - s) * (C_err * |a₁ - t₁|) + s * (C_err * |b₁ - t₁|) := by
          nlinarith only [h1s, hs.1, h1a.2, h1b.2]
      _ = C_err * M₁ := by dsimp only [M₁]; ring
  have hu1_p2 : |u₁ p| ≤ C_err * M₂ := by
    rw [hu1_aff p _ _ s' hmeet]
    calc |(1 - s') * u₁ (γ.piecePos k₂ a₂) + s' * u₁ (γ.piecePos k₂ b₂)|
        ≤ |(1 - s') * u₁ (γ.piecePos k₂ a₂)| + |s' * u₁ (γ.piecePos k₂ b₂)| := abs_add_le _ _
      _ = (1 - s') * |u₁ (γ.piecePos k₂ a₂)| + s' * |u₁ (γ.piecePos k₂ b₂)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1s', abs_of_nonneg hs'.1]
      _ ≤ (1 - s') * (C_err * |a₂ - t₂|) + s' * (C_err * |b₂ - t₂|) := by
          nlinarith only [h1s', hs'.1, h2a.1, h2b.1]
      _ = C_err * M₂ := by dsimp only [M₂]; ring
  have hu2_p2 : |u₂ p - (y - t₂)| ≤ C_err * M₂ := by
    have hrew : u₂ p - (y - t₂) = (1 - s') * (u₂ (γ.piecePos k₂ a₂) - (a₂ - t₂)) +
        s' * (u₂ (γ.piecePos k₂ b₂) - (b₂ - t₂)) := by
      rw [hu2_aff p _ _ s' hmeet]; dsimp only [y]; ring
    rw [hrew]
    calc |(1 - s') * (u₂ (γ.piecePos k₂ a₂) - (a₂ - t₂)) + s' * (u₂ (γ.piecePos k₂ b₂) - (b₂ - t₂))|
        ≤ |(1 - s') * (u₂ (γ.piecePos k₂ a₂) - (a₂ - t₂))| + |s' * (u₂ (γ.piecePos k₂ b₂) - (b₂ - t₂))| :=
          abs_add_le _ _
      _ = (1 - s') * |u₂ (γ.piecePos k₂ a₂) - (a₂ - t₂)| + s' * |u₂ (γ.piecePos k₂ b₂) - (b₂ - t₂)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1s', abs_of_nonneg hs'.1]
      _ ≤ (1 - s') * (C_err * |a₂ - t₂|) + s' * (C_err * |b₂ - t₂|) := by
          nlinarith only [h1s', hs'.1, h2a.2, h2b.2]
      _ = C_err * M₂ := by dsimp only [M₂]; ring
  have hx_le : |x - t₁| ≤ C_err * (M₁ + M₂) := by
    have htri : |x - t₁| ≤ |u₁ p| + |u₁ p - (x - t₁)| := by
      have := abs_add_le (u₁ p) (-(u₁ p - (x - t₁)))
      rw [abs_neg, show u₁ p + -(u₁ p - (x - t₁)) = x - t₁ by ring] at this; exact this
    linarith only [htri, hu1_p1, hu1_p2]
  have hy_le : |y - t₂| ≤ C_err * (M₁ + M₂) := by
    have htri : |y - t₂| ≤ |u₂ p| + |u₂ p - (y - t₂)| := by
      have := abs_add_le (u₂ p) (-(u₂ p - (y - t₂)))
      rw [abs_neg, show u₂ p + -(u₂ p - (y - t₂)) = y - t₂ by ring] at this; exact this
    linarith only [htri, hu2_p1, hu2_p2]
  have hM1_le : M₁ ≤ |x - t₁| + H := by
    have hax : |a₁ - x| ≤ H := by
      rw [show a₁ - x = -(s * (b₁ - a₁)) by dsimp only [x]; ring, abs_neg,
        abs_of_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr h1_lt.le))]
      nlinarith only [hs.2, h1_lt, h1_le]
    have hbx : |b₁ - x| ≤ H := by
      rw [show b₁ - x = (1 - s) * (b₁ - a₁) by dsimp only [x]; ring,
        abs_of_nonneg (mul_nonneg h1s (sub_nonneg.mpr h1_lt.le))]
      nlinarith only [hs.1, h1_lt, h1_le]
    have ha' : |a₁ - t₁| ≤ |x - t₁| + H := by
      calc |a₁ - t₁| = |(a₁ - x) + (x - t₁)| := by ring_nf
        _ ≤ |a₁ - x| + |x - t₁| := abs_add_le _ _
        _ ≤ |x - t₁| + H := by linarith only [hax]
    have hb' : |b₁ - t₁| ≤ |x - t₁| + H := by
      calc |b₁ - t₁| = |(b₁ - x) + (x - t₁)| := by ring_nf
        _ ≤ |b₁ - x| + |x - t₁| := abs_add_le _ _
        _ ≤ |x - t₁| + H := by linarith only [hbx]
    dsimp only [M₁]; nlinarith only [h1s, hs.1, ha', hb']
  have hM2_le : M₂ ≤ |y - t₂| + H := by
    have hay : |a₂ - y| ≤ H := by
      rw [show a₂ - y = -(s' * (b₂ - a₂)) by dsimp only [y]; ring, abs_neg,
        abs_of_nonneg (mul_nonneg hs'.1 (sub_nonneg.mpr h2_lt.le))]
      nlinarith only [hs'.2, h2_lt, h2_le]
    have hby : |b₂ - y| ≤ H := by
      rw [show b₂ - y = (1 - s') * (b₂ - a₂) by dsimp only [y]; ring,
        abs_of_nonneg (mul_nonneg h1s' (sub_nonneg.mpr h2_lt.le))]
      nlinarith only [hs'.1, h2_lt, h2_le]
    have ha' : |a₂ - t₂| ≤ |y - t₂| + H := by
      calc |a₂ - t₂| = |(a₂ - y) + (y - t₂)| := by ring_nf
        _ ≤ |a₂ - y| + |y - t₂| := abs_add_le _ _
        _ ≤ |y - t₂| + H := by linarith only [hay]
    have hb' : |b₂ - t₂| ≤ |y - t₂| + H := by
      calc |b₂ - t₂| = |(b₂ - y) + (y - t₂)| := by ring_nf
        _ ≤ |b₂ - y| + |y - t₂| := abs_add_le _ _
        _ ≤ |y - t₂| + H := by linarith only [hby]
    dsimp only [M₂]; nlinarith only [h1s', hs'.1, ha', hb']
  have hM_nn : 0 ≤ M₁ + M₂ := by
    have h1 : 0 ≤ M₁ := add_nonneg (mul_nonneg h1s (abs_nonneg _)) (mul_nonneg hs.1 (abs_nonneg _))
    have h2 : 0 ≤ M₂ := add_nonneg (mul_nonneg h1s' (abs_nonneg _)) (mul_nonneg hs'.1 (abs_nonneg _))
    linarith only [h1, h2]
  have hsum_xy : |x - t₁| + |y - t₂| ≤ H := by
    have hCM : C_err * (M₁ + M₂) ≤ (1 / 8 : ℝ) * (M₁ + M₂) := mul_le_mul_of_nonneg_right hC_8 hM_nn
    linarith only [hx_le, hy_le, hCM, hM1_le, hM2_le, hH_pos]
  have hM_sum : M₁ + M₂ ≤ 3 * H := by linarith only [hM1_le, hM2_le, hsum_xy]
  have hCM_le : C_err * (M₁ + M₂) ≤ (3 * c_gap / 16) * H :=
    calc C_err * (M₁ + M₂) ≤ (c_gap / 16) * (3 * H) :=
          mul_le_mul hC_16 hM_sum hM_nn (by positivity)
      _ = (3 * c_gap / 16) * H := by ring
  have hx_lt : |x - t₁| < c_gap * H := by
    have hpos : 0 < c_gap * H := mul_pos hc_pos hH_pos
    linarith only [hx_le, hCM_le, hpos]
  have hy_lt : |y - t₂| < c_gap * H := by
    have hpos : 0 < c_gap * H := mul_pos hc_pos hH_pos
    linarith only [hy_le, hCM_le, hpos]
  have hstrad1 : a₁ < t₁ ∧ t₁ < b₁ := by
    have hax : a₁ ≤ x := by dsimp only [x]; nlinarith only [hs.1, h1_lt]
    have hxb : x ≤ b₁ := by dsimp only [x]; nlinarith only [hs.2, h1_lt]
    have hx_bd := abs_lt.mp hx_lt
    constructor
    · by_contra hge; push Not at hge
      have := hgap1.1; rw [abs_of_nonneg (sub_nonneg.mpr hge)] at this; linarith only [hax, hx_bd.2, this]
    · by_contra hle; push Not at hle
      have := hgap1.2; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at this; linarith only [hxb, hx_bd.1, this]
  have hstrad2 : a₂ < t₂ ∧ t₂ < b₂ := by
    have hay : a₂ ≤ y := by dsimp only [y]; nlinarith only [hs'.1, h2_lt]
    have hyb : y ≤ b₂ := by dsimp only [y]; nlinarith only [hs'.2, h2_lt]
    have hy_bd := abs_lt.mp hy_lt
    constructor
    · by_contra hge; push Not at hge
      have := hgap2.1; rw [abs_of_nonneg (sub_nonneg.mpr hge)] at this; linarith only [hay, hy_bd.2, this]
    · by_contra hle; push Not at hle
      have := hgap2.2; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at this; linarith only [hyb, hy_bd.1, this]
  have hs0 : 0 < s := by
    rcases eq_or_lt_of_le hs.1 with rfl | h; · exfalso; simp only [x, sub_zero, one_mul, zero_mul, add_zero] at hx_lt; linarith only [hx_lt, hgap1.1]
    · exact h
  have hs1 : s < 1 := by
    rcases eq_or_lt_of_le hs.2 with rfl | h; · exfalso; simp only [x, sub_self, zero_mul, one_mul, zero_add] at hx_lt; linarith only [hx_lt, hgap1.2]
    · exact h
  have hs'0 : 0 < s' := by
    rcases eq_or_lt_of_le hs'.1 with rfl | h; · exfalso; simp only [y, sub_zero, one_mul, zero_mul, add_zero] at hy_lt; linarith only [hy_lt, hgap2.1]
    · exact h
  have hs'1 : s' < 1 := by
    rcases eq_or_lt_of_le hs'.2 with rfl | h; · exfalso; simp only [y, sub_self, zero_mul, one_mul, zero_add] at hy_lt; linarith only [hy_lt, hgap2.2]
    · exact h
  have hda : dist (γ.piecePos k₁ a₁) (γ.piecePos k₁ t₁) ≤ v_max * H := by
    have h1 := γ.piece_dist_le k₁ hv_max.le (hbnd k₁) ha₁ ht₁
    have h2 : |a₁ - t₁| ≤ H := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hstrad1.1.le)]; linarith only [hstrad1.2, h1_le]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hv_max.le)
  have hdb : dist (γ.piecePos k₁ b₁) (γ.piecePos k₁ t₁) ≤ v_max * H := by
    have h1 := γ.piece_dist_le k₁ hv_max.le (hbnd k₁) hb₁ ht₁
    have h2 : |b₁ - t₁| ≤ H := by rw [abs_of_nonneg (sub_nonneg.mpr hstrad1.2.le)]; linarith only [hstrad1.1, h1_le]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hv_max.le)
  have hdist : dist p (γ.piecePos k₁ t₁) ≤ 2 * v_max * H := by
    have hlt : dist p (γ.piecePos k₁ t₁) < 2 * v_max * H :=
      dist_closedSeg_lt (hda.trans_lt (by nlinarith only [hv_max, hH_pos]))
        (hdb.trans_lt (by nlinarith only [hv_max, hH_pos])) ⟨s, hs, rfl⟩
    exact hlt.le
  exact ⟨hstrad1.1, hstrad1.2, hstrad2.1, hstrad2.2, hs0, hs1, hs'0, hs'1, hdist⟩

/-- **Piece-Local Crossing-Window Existence & Sign Preservation (Variable Mesh):**
for the straddling chords (`a₁ < t₁ < b₁`, `a₂ < t₂ < b₂`) with step sizes `≤ H` and endpoint
separation `≥ c_gap * H`, the two chords intersect strictly in their open interiors with exact
transverse sign preservation `0 < D * cross2 chord₁ chord₂`. -/
theorem piece_crossing_window_exists {k₁ k₂ : Fin γ.numPieces}
    {v_max t₁ t₂ δ c_gap H a₁ b₁ a₂ b₂ : ℝ}
    (hv_max : 0 < v_max)
    (hbnd : ∀ (k : Fin γ.numPieces) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → normSq2 (γ.pieceVel k t) ≤ v_max ^ 2)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1)
    (hpos_eq : γ.piecePos k₁ t₁ = γ.piecePos k₂ t₂)
    (hD : cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂) ≠ 0)
    (hc_pos : 0 < c_gap) (hH_pos : 0 < H)
    (hvar1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |τ - t₁| ≤ δ →
      |(γ.pieceVel k₁ τ).1 - (γ.pieceVel k₁ t₁).1| ≤
        |cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max) ∧
      |(γ.pieceVel k₁ τ).2 - (γ.pieceVel k₁ t₁).2| ≤
        |cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max))
    (hvar2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |τ - t₂| ≤ δ →
      |(γ.pieceVel k₂ τ).1 - (γ.pieceVel k₂ t₂).1| ≤
        |cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max) ∧
      |(γ.pieceVel k₂ τ).2 - (γ.pieceVel k₂ t₂).2| ≤
        |cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max))
    (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1)
    (h1_str : a₁ < t₁ ∧ t₁ < b₁) (h1_le : b₁ - a₁ ≤ H)
    (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1) (hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1)
    (h2_str : a₂ < t₂ ∧ t₂ < b₂) (h2_le : b₂ - a₂ ≤ H)
    (h1_in : |a₁ - t₁| ≤ δ ∧ |b₁ - t₁| ≤ δ) (h2_in : |a₂ - t₂| ≤ δ ∧ |b₂ - t₂| ≤ δ)
    (hgap1 : c_gap * H ≤ |a₁ - t₁| ∧ c_gap * H ≤ |b₁ - t₁|)
    (hgap2 : c_gap * H ≤ |a₂ - t₂| ∧ c_gap * H ≤ |b₂ - t₂|) :
    let w₁ := sub2 (γ.piecePos k₁ b₁) (γ.piecePos k₁ a₁)
    let w₂ := sub2 (γ.piecePos k₂ b₂) (γ.piecePos k₂ a₂)
    0 < cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂) * cross2 w₁ w₂ ∧
    ∃ s s' : ℝ, 0 < s ∧ s < 1 ∧ 0 < s' ∧ s' < 1 ∧
      segPos (γ.piecePos k₁ a₁) (γ.piecePos k₁ b₁) s =
        segPos (γ.piecePos k₂ a₂) (γ.piecePos k₂ b₂) s' := by
  intro w₁ w₂
  have hfr := γ.local_frame_bounds hv_max hbnd ht₁ ht₂ hpos_eq hD hvar1 hvar2
  set D := cross2 (γ.pieceVel k₁ t₁) (γ.pieceVel k₂ t₂)
  set C_err : ℝ := min (1 / 8) (c_gap / 16)
  have hC_pos : 0 < C_err := lt_min (by norm_num) (by positivity)
  have hC_8 : C_err ≤ 1 / 8 := min_le_left _ _
  have hC_16 : C_err ≤ c_gap / 16 := min_le_right _ _
  let u₁ : ℝ × ℝ → ℝ := fun q => cross2 (sub2 q (γ.piecePos k₁ t₁)) (γ.pieceVel k₂ t₂) / D
  let u₂ : ℝ × ℝ → ℝ := fun q => cross2 (γ.pieceVel k₁ t₁) (sub2 q (γ.piecePos k₁ t₁)) / D
  -- Coordinate identity: `cross2 (q - p) (r - p') = D * ((u₁ q - u₁ p) * (u₂ r - u₂ p') - (u₂ q - u₂ p) * (u₁ r - u₁ p'))`
  have hcr_frame : ∀ p q r p' : ℝ × ℝ,
      cross2 (sub2 q p) (sub2 r p') =
        D * ((u₁ q - u₁ p) * (u₂ r - u₂ p') - (u₂ q - u₂ p) * (u₁ r - u₁ p')) := by
    intro p q r p'
    dsimp only [u₁, u₂]; field_simp [hD]; dsimp only [D]; unfold cross2 sub2; ring
  have h1a := hfr.1 a₁ ha₁ h1_in.1; have h1b := hfr.1 b₁ hb₁ h1_in.2
  have h2a := hfr.2 a₂ ha₂ h2_in.1; have h2b := hfr.2 b₂ hb₂ h2_in.2
  set h₁ := b₁ - a₁; set h₂ := b₂ - a₂
  have hh1_pos : 0 < h₁ := by dsimp only [h₁]; linarith only [h1_str.1, h1_str.2]
  have hh2_pos : 0 < h₂ := by dsimp only [h₂]; linarith only [h2_str.1, h2_str.2]
  have ha1_abs : |a₁ - t₁| = t₁ - a₁ := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h1_str.1)]
  have hb1_abs : |b₁ - t₁| = b₁ - t₁ := abs_of_pos (sub_pos.mpr h1_str.2)
  have ha2_abs : |a₂ - t₂| = t₂ - a₂ := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h2_str.1)]
  have hb2_abs : |b₂ - t₂| = b₂ - t₂ := abs_of_pos (sub_pos.mpr h2_str.2)
  rw [ha1_abs] at h1a hgap1; rw [hb1_abs] at h1b hgap1
  rw [ha2_abs] at h2a hgap2; rw [hb2_abs] at h2b hgap2
  set p1a := γ.piecePos k₁ a₁; set p1b := γ.piecePos k₁ b₁
  set p2a := γ.piecePos k₂ a₂; set p2b := γ.piecePos k₂ b₂
  -- Frame increments for chords `w₁` and `w₂`:
  have hdw1_1 : (1 - C_err) * h₁ ≤ u₁ p1b - u₁ p1a := by
    have h1 := (abs_le.mp h1a.1).2; have h2 := (abs_le.mp h1b.1).1
    dsimp only [h₁]; nlinarith only [h1, h2]
  have hdw1_2 : |u₂ p1b - u₂ p1a| ≤ C_err * h₁ := by
    calc |u₂ p1b - u₂ p1a| ≤ |u₂ p1b| + |u₂ p1a| := abs_sub _ _
      _ ≤ C_err * (b₁ - t₁) + C_err * (t₁ - a₁) := add_le_add h1b.2 h1a.2
      _ = C_err * h₁ := by dsimp only [h₁]; ring
  have hdw2_2 : (1 - C_err) * h₂ ≤ u₂ p2b - u₂ p2a := by
    have h1 := (abs_le.mp h2a.2).2; have h2 := (abs_le.mp h2b.2).1
    dsimp only [h₂]; nlinarith only [h1, h2]
  have hdw2_1 : |u₁ p2b - u₁ p2a| ≤ C_err * h₂ := by
    calc |u₁ p2b - u₁ p2a| ≤ |u₁ p2b| + |u₁ p2a| := abs_sub _ _
      _ ≤ C_err * (b₂ - t₂) + C_err * (t₂ - a₂) := add_le_add h2b.1 h2a.1
      _ = C_err * h₂ := by dsimp only [h₂]; ring
  -- Determinant `Δ := (u₁ p1b - u₁ p1a)(u₂ p2b - u₂ p2a) - (u₂ p1b - u₂ p1a)(u₁ p2b - u₁ p2a) > 0`:
  set Δ := (u₁ p1b - u₁ p1a) * (u₂ p2b - u₂ p2a) - (u₂ p1b - u₂ p1a) * (u₁ p2b - u₁ p2a)
  have hΔ_pos : 0 < Δ := by
    have h1 : (7 / 8 : ℝ) * h₁ ≤ u₁ p1b - u₁ p1a := by nlinarith only [hdw1_1, hC_8, hh1_pos]
    have h2 : (7 / 8 : ℝ) * h₂ ≤ u₂ p2b - u₂ p2a := by nlinarith only [hdw2_2, hC_8, hh2_pos]
    have hprod1 : (7 / 8 : ℝ) ^ 2 * (h₁ * h₂) ≤ (u₁ p1b - u₁ p1a) * (u₂ p2b - u₂ p2a) := by
      have hm := mul_le_mul h1 h2 (by positivity) (by linarith only [h1, hh1_pos])
      linarith only [hm]
    have hprod2 : (u₂ p1b - u₂ p1a) * (u₁ p2b - u₁ p2a) ≤ (1 / 8 : ℝ) ^ 2 * (h₁ * h₂) := by
      have hab : |(u₂ p1b - u₂ p1a) * (u₁ p2b - u₁ p2a)| ≤ C_err ^ 2 * (h₁ * h₂) := by
        rw [abs_mul]
        calc |u₂ p1b - u₂ p1a| * |u₁ p2b - u₁ p2a|
            ≤ (C_err * h₁) * (C_err * h₂) := mul_le_mul hdw1_2 hdw2_1 (abs_nonneg _) (by positivity)
          _ = C_err ^ 2 * (h₁ * h₂) := by ring
      have hCsq : C_err ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith only [hC_pos, hC_8]
      exact ((le_abs_self _).trans hab).trans (mul_le_mul_of_nonneg_right hCsq (mul_pos hh1_pos hh2_pos).le)
    have hp : 0 < h₁ * h₂ := mul_pos hh1_pos hh2_pos
    dsimp only [Δ]; linarith only [hprod1, hprod2, hp]
  have hcr_eq : cross2 w₁ w₂ = D * Δ := hcr_frame p1a p1b p2b p2a
  have hsign : 0 < D * cross2 w₁ w₂ := by
    rw [hcr_eq, show D * (D * Δ) = D ^ 2 * Δ by ring]
    exact mul_pos (sq_pos_of_ne_zero hD) hΔ_pos
  have hcr_ne : cross2 w₁ w₂ ≠ 0 := by rw [hcr_eq]; exact mul_ne_zero hD hΔ_pos.ne'
  -- Cramer's rule solution `(s, s')`:
  let s := cross2 (sub2 p2a p1a) w₂ / cross2 w₁ w₂
  let s' := cross2 (sub2 p2a p1a) w₁ / cross2 w₁ w₂
  have hmeet_eq : segPos p1a p1b s = segPos p2a p2b s' := by
    unfold segPos; ext
    · dsimp only [s, s']; field_simp [hcr_ne]; dsimp only [w₁, w₂]; unfold cross2 sub2; ring
    · dsimp only [s, s']; field_simp [hcr_ne]; dsimp only [w₁, w₂]; unfold cross2 sub2; ring
  -- Four strict inequalities in the `(u₁, u₂)` frame via one shared algebraic helper:
  have hdet_pos : ∀ {A B E F len : ℝ}, 0 < len →
      (3 / 4 : ℝ) * (c_gap * H) ≤ A → (7 / 8 : ℝ) * len ≤ B →
      |E| ≤ (5 / 4 : ℝ) * H → |F| ≤ C_err * len → 0 < A * B - E * F := by
    intro A B E F len hlen hA hB hE hF
    have hAB := mul_le_mul hA hB (by positivity) (by linarith only [hA, mul_pos hc_pos hH_pos])
    have hEF : E * F ≤ (5 / 64 : ℝ) * (c_gap * H * len) := by
      have hab : |E * F| ≤ (5 / 4 : ℝ) * H * (C_err * len) := by
        rw [abs_mul]; exact mul_le_mul hE hF (abs_nonneg _) (by positivity)
      have hle2 : (5 / 4 : ℝ) * H * (C_err * len) ≤ (5 / 64 : ℝ) * (c_gap * H * len) := by
        have := mul_le_mul_of_nonneg_left hC_16 (by positivity : 0 ≤ (5 / 4 : ℝ) * H * len); linarith only [this]
      exact ((le_abs_self _).trans hab).trans hle2
    have hp : 0 < c_gap * H * len := mul_pos (mul_pos hc_pos hH_pos) hlen
    linarith only [hAB, hEF, hp]
  have hCH16 : C_err * H ≤ (c_gap / 16) * H := mul_le_mul_of_nonneg_right hC_16 hH_pos.le
  have hCH8 : C_err * H ≤ (1 / 8 : ℝ) * H := mul_le_mul_of_nonneg_right hC_8 hH_pos.le
  have hta1 : t₁ - a₁ ≤ H := by linarith only [h1_str.2, h1_le]
  have hbt1 : b₁ - t₁ ≤ H := by linarith only [h1_str.1, h1_le]
  have hta2 : t₂ - a₂ ≤ H := by linarith only [h2_str.2, h2_le]
  have hbt2 : b₂ - t₂ ≤ H := by linarith only [h2_str.1, h2_le]
  have h1a' : |u₁ p1a - (a₁ - t₁)| ≤ C_err * H ∧ |u₂ p1a| ≤ C_err * H :=
    ⟨h1a.1.trans (mul_le_mul_of_nonneg_left hta1 hC_pos.le),
     h1a.2.trans (mul_le_mul_of_nonneg_left hta1 hC_pos.le)⟩
  have h1b' : |u₁ p1b - (b₁ - t₁)| ≤ C_err * H ∧ |u₂ p1b| ≤ C_err * H :=
    ⟨h1b.1.trans (mul_le_mul_of_nonneg_left hbt1 hC_pos.le),
     h1b.2.trans (mul_le_mul_of_nonneg_left hbt1 hC_pos.le)⟩
  have h2a' : |u₁ p2a| ≤ C_err * H ∧ |u₂ p2a - (a₂ - t₂)| ≤ C_err * H :=
    ⟨h2a.1.trans (mul_le_mul_of_nonneg_left hta2 hC_pos.le),
     h2a.2.trans (mul_le_mul_of_nonneg_left hta2 hC_pos.le)⟩
  have h2b' : |u₁ p2b| ≤ C_err * H ∧ |u₂ p2b - (b₂ - t₂)| ≤ C_err * H :=
    ⟨h2b.1.trans (mul_le_mul_of_nonneg_left hbt2 hC_pos.le),
     h2b.2.trans (mul_le_mul_of_nonneg_left hbt2 hC_pos.le)⟩
  have hB2 : (7 / 8 : ℝ) * h₂ ≤ u₂ p2b - u₂ p2a := by nlinarith only [hdw2_2, hC_8, hh2_pos]
  have hB1 : (7 / 8 : ℝ) * h₁ ≤ u₁ p1b - u₁ p1a := by nlinarith only [hdw1_1, hC_8, hh1_pos]
  have hcH : 0 < c_gap * H := mul_pos hc_pos hH_pos
  have hnum_s_pos : 0 < (u₁ p2a - u₁ p1a) * (u₂ p2b - u₂ p2a) - (u₂ p2a - u₂ p1a) * (u₁ p2b - u₁ p2a) :=
    hdet_pos hh2_pos
      (by linarith only [(abs_le.mp h1a'.1).2, (abs_le.mp h2a'.1).1, hgap1.1, hCH16, hcH])
      hB2
      (abs_le.mpr ⟨by linarith only [(abs_le.mp h1a'.2).2, (abs_le.mp h2a'.2).1, hta2, hCH8],
                   by linarith only [(abs_le.mp h1a'.2).1, (abs_le.mp h2a'.2).2, h2_str.1, hCH8, hH_pos]⟩)
      hdw2_1
  have hnum_1s_pos : 0 < (u₁ p1b - u₁ p2a) * (u₂ p2b - u₂ p2a) - (u₂ p1b - u₂ p2a) * (u₁ p2b - u₁ p2a) :=
    hdet_pos hh2_pos
      (by linarith only [(abs_le.mp h1b'.1).1, (abs_le.mp h2a'.1).2, hgap1.2, hCH16, hcH])
      hB2
      (abs_le.mpr ⟨by linarith only [(abs_le.mp h1b'.2).1, (abs_le.mp h2a'.2).2, h2_str.1, hCH8, hH_pos],
                   by linarith only [(abs_le.mp h1b'.2).2, (abs_le.mp h2a'.2).1, hta2, hCH8]⟩)
      hdw2_1
  have hnum_s'_pos : 0 < (u₁ p1b - u₁ p1a) * (u₂ p1a - u₂ p2a) - (u₂ p1b - u₂ p1a) * (u₁ p1a - u₁ p2a) := by
    have h : 0 < (u₂ p1a - u₂ p2a) * (u₁ p1b - u₁ p1a) - (u₁ p1a - u₁ p2a) * (u₂ p1b - u₂ p1a) :=
      hdet_pos hh1_pos
        (by linarith only [(abs_le.mp h1a'.2).1, (abs_le.mp h2a'.2).2, hgap2.1, hCH16, hcH])
        hB1
        (abs_le.mpr ⟨by linarith only [(abs_le.mp h1a'.1).1, (abs_le.mp h2a'.1).2, hta1, hCH8],
                     by linarith only [(abs_le.mp h1a'.1).2, (abs_le.mp h2a'.1).1, h1_str.1, hCH8, hH_pos]⟩)
        hdw1_2
    linarith only [h]
  have hnum_1s'_pos : 0 < (u₁ p1b - u₁ p1a) * (u₂ p2b - u₂ p1a) - (u₂ p1b - u₂ p1a) * (u₁ p2b - u₁ p1a) := by
    have h : 0 < (u₂ p2b - u₂ p1a) * (u₁ p1b - u₁ p1a) - (u₁ p2b - u₁ p1a) * (u₂ p1b - u₂ p1a) :=
      hdet_pos hh1_pos
        (by linarith only [(abs_le.mp h1a'.2).2, (abs_le.mp h2b'.2).1, hgap2.2, hCH16, hcH])
        hB1
        (abs_le.mpr ⟨by linarith only [(abs_le.mp h1a'.1).2, (abs_le.mp h2b'.1).1, h1_str.1, hCH8, hH_pos],
                     by linarith only [(abs_le.mp h1a'.1).1, (abs_le.mp h2b'.1).2, hta1, hCH8]⟩)
        hdw1_2
    linarith only [h]
  have hs_eq : s = ((u₁ p2a - u₁ p1a) * (u₂ p2b - u₂ p2a) - (u₂ p2a - u₂ p1a) * (u₁ p2b - u₁ p2a)) / Δ := by
    dsimp only [s]; rw [hcr_frame p1a p2a p2b p2a, hcr_eq, mul_div_mul_left _ _ hD]
  have h1s_eq : 1 - s = ((u₁ p1b - u₁ p2a) * (u₂ p2b - u₂ p2a) - (u₂ p1b - u₂ p2a) * (u₁ p2b - u₁ p2a)) / Δ := by
    rw [hs_eq]; field_simp [hΔ_pos.ne']; dsimp only [Δ]; ring
  have hs'_eq : s' = ((u₁ p1b - u₁ p1a) * (u₂ p1a - u₂ p2a) - (u₂ p1b - u₂ p1a) * (u₁ p1a - u₁ p2a)) / Δ := by
    dsimp only [s']
    have hcr' : cross2 (sub2 p2a p1a) w₁ =
        D * ((u₁ p1b - u₁ p1a) * (u₂ p1a - u₂ p2a) - (u₂ p1b - u₂ p1a) * (u₁ p1a - u₁ p2a)) := by
      rw [hcr_frame p1a p2a p1b p1a]; ring
    rw [hcr', hcr_eq, mul_div_mul_left _ _ hD]
  have h1s'_eq : 1 - s' = ((u₁ p1b - u₁ p1a) * (u₂ p2b - u₂ p1a) - (u₂ p1b - u₂ p1a) * (u₁ p2b - u₁ p1a)) / Δ := by
    rw [hs'_eq]; field_simp [hΔ_pos.ne']; dsimp only [Δ]; ring
  refine ⟨hsign, s, s', ?_, ?_, ?_, ?_, hmeet_eq⟩
  · rw [hs_eq]; exact div_pos hnum_s_pos hΔ_pos
  · have : 0 < 1 - s := by rw [h1s_eq]; exact div_pos hnum_1s_pos hΔ_pos
    linarith only [this]
  · rw [hs'_eq]; exact div_pos hnum_s'_pos hΔ_pos
  · have : 0 < 1 - s' := by rw [h1s'_eq]; exact div_pos hnum_1s'_pos hΔ_pos
    linarith only [this]

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
