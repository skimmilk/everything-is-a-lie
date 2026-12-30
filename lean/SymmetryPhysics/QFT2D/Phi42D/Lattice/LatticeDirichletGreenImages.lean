/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeDirichletGreenFreeConv

/-!
# Rotated-Square Continuum Dirichlet Green Function via Method of Images

Constructs the continuum massive Dirichlet Green function `rotSquareDirichletGreen`, its harmonic
boundary correction `rotSquareHarmonicCorr`, and its Wick shift `rotSquareWickShift` on arbitrary
rotated squares `Ω = euclidIsom θ a '' (0, L)²` via the exact method-of-images series:

1. **Rotated Square Geometry (`openSquare`, `rotSquare`, `euclidIsomInv`, `squareBoundaryDist`,
   `rotSquareBoundaryDist`, `projClosedSquare`):** exact boundary distance and nearest-point
   projection onto `∂(0, L)²`.
2. **Method-of-Images Series (`ImgIdx`, `rotImgPt`, `rotSquareHarmonicCorr`,
   `rotSquareDirichletGreen`, `rotSquareWickShift`):** exact `ISO(2)` covariance, uniform
   exponential convergence on an open neighborhood of `closure Ω`, and exact boundary value
   `H_Ω(x, y) = C_{ℝ²}(x - y)` on `∂Ω`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Set Topology

noncomputable section

/-! ### 1. Rotated Square Geometry and Boundary Projection -/

/-- Open axis-aligned square `(0, L)² ⊆ ℝ²`. -/
def openSquare (L : ℝ) : Set (ℝ × ℝ) := {u : ℝ × ℝ | 0 < u.1 ∧ u.1 < L ∧ 0 < u.2 ∧ u.2 < L}
/-- Boundary of the axis-aligned square `(0, L)²`. -/
def squareBoundarySet (L : ℝ) : Set (ℝ × ℝ) :=
  {u : ℝ × ℝ | (0 ≤ u.1 ∧ u.1 ≤ L ∧ 0 ≤ u.2 ∧ u.2 ≤ L) ∧ (u.1 = 0 ∨ u.1 = L ∨ u.2 = 0 ∨ u.2 = L)}
/-- Rotated and translated open square `euclidIsom θ a '' (0, L)²`. -/
def rotSquare (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) : Set (ℝ × ℝ) := euclidIsom θ a '' openSquare L
/-- Inverse of `euclidIsom θ a`: `x ↦ R_{-θ}(x - a)`. -/
def euclidIsomInv (θ : ℝ) (a : ℝ × ℝ) (x : ℝ × ℝ) : ℝ × ℝ := rot2D (-θ) (x.1 - a.1, x.2 - a.2)

theorem euclidIsomInv_euclidIsom (θ : ℝ) (a x : ℝ × ℝ) : euclidIsomInv θ a (euclidIsom θ a x) = x := by
  simp [euclidIsomInv, euclidIsom, rot2D_neg_rot2D]
theorem euclidIsom_euclidIsomInv (θ : ℝ) (a x : ℝ × ℝ) : euclidIsom θ a (euclidIsomInv θ a x) = x := by
  simp only [euclidIsom, euclidIsomInv, rot2D_rot2D_neg]; ext <;> simp
theorem mem_rotSquare_iff (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (x : ℝ × ℝ) :
    x ∈ rotSquare θ a L ↔ euclidIsomInv θ a x ∈ openSquare L := by
  constructor
  · rintro ⟨u, hu, rfl⟩; rwa [euclidIsomInv_euclidIsom]
  · intro hx; exact ⟨euclidIsomInv θ a x, hx, euclidIsom_euclidIsomInv θ a x⟩

theorem euclidNorm2D_euclidIsom_sub (θ : ℝ) (a x y : ℝ × ℝ) :
    euclidNorm2D ((euclidIsom θ a x).1 - (euclidIsom θ a y).1, (euclidIsom θ a x).2 - (euclidIsom θ a y).2) =
      euclidNorm2D (x.1 - y.1, x.2 - y.2) := by
  unfold euclidNorm2D; rw [euclidIsom_sq_dist]

theorem euclidNorm2D_euclidIsomInv_sub (θ : ℝ) (a x y : ℝ × ℝ) :
    euclidNorm2D ((euclidIsomInv θ a x).1 - (euclidIsomInv θ a y).1, (euclidIsomInv θ a x).2 - (euclidIsomInv θ a y).2) =
      euclidNorm2D (x.1 - y.1, x.2 - y.2) := by
  rw [← euclidNorm2D_euclidIsom_sub θ a, euclidIsom_euclidIsomInv, euclidIsom_euclidIsomInv]

theorem isOpen_openSquare (L : ℝ) : IsOpen (openSquare L) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))
theorem isBounded_openSquare (L : ℝ) : Bornology.IsBounded (openSquare L) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ⟨max L 0, fun u hu => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (by rw [abs_of_pos hu.1]; exact hu.2.1.le.trans (le_max_left L 0))
    (by rw [abs_of_pos hu.2.2.1]; exact hu.2.2.2.le.trans (le_max_left L 0))
theorem isOpen_rotSquare (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) : IsOpen (rotSquare θ a L) :=
  isOpen_image_euclidIsom (isOpen_openSquare L)
theorem isBounded_rotSquare (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) : Bornology.IsBounded (rotSquare θ a L) :=
  isBounded_image_euclidIsom (isBounded_openSquare L)

/-- Distance from `u ∈ (0, L)²` to `∂(0, L)²`. -/
def squareBoundaryDist (L : ℝ) (u : ℝ × ℝ) : ℝ := min (min u.1 (L - u.1)) (min u.2 (L - u.2))
/-- Distance from `x ∈ rotSquare θ a L` to `∂(rotSquare θ a L)`. -/
def rotSquareBoundaryDist (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (x : ℝ × ℝ) : ℝ :=
  squareBoundaryDist L (euclidIsomInv θ a x)

theorem squareBoundaryDist_pos_of_mem {L : ℝ} {u : ℝ × ℝ} (hu : u ∈ openSquare L) : 0 < squareBoundaryDist L u := by
  unfold squareBoundaryDist; exact lt_min (lt_min hu.1 (by linarith [hu.2.1])) (lt_min hu.2.2.1 (by linarith [hu.2.2.2]))
theorem rotSquareBoundaryDist_pos_of_mem {θ : ℝ} {a : ℝ × ℝ} {L : ℝ} {x : ℝ × ℝ} (hx : x ∈ rotSquare θ a L) :
    0 < rotSquareBoundaryDist θ a L x := squareBoundaryDist_pos_of_mem ((mem_rotSquare_iff θ a L x).mp hx)

theorem squareBoundaryDist_le_dist_notMem {L : ℝ} {u v : ℝ × ℝ} (hv : v ∉ openSquare L) :
    squareBoundaryDist L u ≤ euclidNorm2D (v.1 - u.1, v.2 - u.2) := by
  have h1 : |v.1 - u.1| ≤ euclidNorm2D (v.1 - u.1, v.2 - u.2) := by
    unfold euclidNorm2D; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (v.2 - u.2)])
  have h2 : |v.2 - u.2| ≤ euclidNorm2D (v.1 - u.1, v.2 - u.2) := by
    unfold euclidNorm2D; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (v.1 - u.1)])
  have hmin1 : squareBoundaryDist L u ≤ u.1 := (min_le_left _ _).trans (min_le_left _ _)
  have hmin2 : squareBoundaryDist L u ≤ L - u.1 := (min_le_left _ _).trans (min_le_right _ _)
  have hmin3 : squareBoundaryDist L u ≤ u.2 := (min_le_right _ _).trans (min_le_left _ _)
  have hmin4 : squareBoundaryDist L u ≤ L - u.2 := (min_le_right _ _).trans (min_le_right _ _)
  by_contra hlt; push Not at hlt
  exact hv ⟨by linarith [neg_le_abs (v.1 - u.1)], by linarith [le_abs_self (v.1 - u.1)],
    by linarith [neg_le_abs (v.2 - u.2)], by linarith [le_abs_self (v.2 - u.2)]⟩

theorem rotSquareBoundaryDist_le_dist_notMem {θ : ℝ} {a : ℝ × ℝ} {L : ℝ} {x p : ℝ × ℝ}
    (hp : p ∉ rotSquare θ a L) :
    rotSquareBoundaryDist θ a L x ≤ euclidNorm2D (p.1 - x.1, p.2 - x.2) := by
  rw [← euclidNorm2D_euclidIsomInv_sub θ a p x]
  exact squareBoundaryDist_le_dist_notMem (mt (mem_rotSquare_iff θ a L p).mpr hp)

/-- Coordinatewise clamping projection onto the closed square `[0, L]²`. -/
def projClosedSquare (L : ℝ) (u : ℝ × ℝ) : ℝ × ℝ := (min (max u.1 0) L, min (max u.2 0) L)

theorem projClosedSquare_mem_boundary {L : ℝ} (hL : 0 < L) {u : ℝ × ℝ} (hu : u ∉ openSquare L) :
    projClosedSquare L u ∈ squareBoundarySet L := by
  have hcl : ∀ t : ℝ, 0 ≤ min (max t 0) L ∧ min (max t 0) L ≤ L := fun t =>
    ⟨le_min (le_max_right t 0) hL.le, min_le_right _ _⟩
  refine ⟨⟨(hcl u.1).1, (hcl u.1).2, (hcl u.2).1, (hcl u.2).2⟩, ?_⟩
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨h10, h1L, h20, h2L⟩
  have hc : ∀ t : ℝ, min (max t 0) L ≠ 0 → min (max t 0) L ≠ L → 0 < t ∧ t < L := fun t ht0 htL => by
    constructor
    · by_contra hle; push Not at hle; exact ht0 (by rw [max_eq_right hle, min_eq_left hL.le])
    · by_contra hge; push Not at hge; exact htL (by rw [max_eq_left (hL.le.trans hge), min_eq_right hge])
  obtain ⟨a1, a2⟩ := hc u.1 h10 h1L; obtain ⟨b1, b2⟩ := hc u.2 h20 h2L
  exact hu ⟨a1, a2, b1, b2⟩

theorem euclidNorm2D_projClosedSquare_le {L : ℝ} (hL : 0 < L) {u v : ℝ × ℝ} (hv : v ∈ openSquare L) :
    euclidNorm2D (u.1 - (projClosedSquare L u).1, u.2 - (projClosedSquare L u).2) ≤
      euclidNorm2D (u.1 - v.1, u.2 - v.2) := by
  have h1d : ∀ s t : ℝ, 0 < t → t < L → (s - min (max s 0) L) ^ 2 ≤ (s - t) ^ 2 := fun s t ht0 htL => by
    rcases le_or_gt s 0 with h0 | h0
    · rw [max_eq_right h0, min_eq_left hL.le, sub_zero]; nlinarith
    · rcases le_or_gt L s with hL' | hL'
      · rw [max_eq_left (hL.le.trans hL'), min_eq_right hL']; nlinarith
      · rw [max_eq_left h0.le, min_eq_left hL'.le, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
  unfold euclidNorm2D projClosedSquare; dsimp only
  exact Real.sqrt_le_sqrt (add_le_add (h1d u.1 v.1 hv.1 hv.2.1) (h1d u.2 v.2 hv.2.2.1 hv.2.2.2))

/-! ### 2. Method-of-Images Series and Exact Boundary / `ISO(2)` Identities -/

/-- Image index `(n₁, n₂) ∈ ℤ²` with reflection signs `(ε₁, ε₂) ∈ Bool²`. -/
abbrev ImgIdx := (ℤ × ℤ) × (Bool × Bool)
/-- The identity image index `((0, 0), (true, true))`. -/
def idIdx : ImgIdx := ((0, 0), (true, true))
/-- Sign `true ↦ 1`, `false ↦ -1`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1
/-- Product reflection sign `ε₁ ε₂ ∈ {±1}`. -/
def imgSign (idx : ImgIdx) : ℝ := boolSign idx.2.1 * boolSign idx.2.2
/-- 1D reflected image coordinate `ε v - 2 n L`. -/
def imgPt1D (L : ℝ) (n : ℤ) (ε : Bool) (v : ℝ) : ℝ := boolSign ε * v - 2 * (n : ℝ) * L
/-- 2D reflected image point in `(0, L)²` coordinates. -/
def imgPt (L : ℝ) (idx : ImgIdx) (v : ℝ × ℝ) : ℝ × ℝ :=
  (imgPt1D L idx.1.1 idx.2.1 v.1, imgPt1D L idx.1.2 idx.2.2 v.2)
/-- 2D reflected image point mapped into the rotated square's ambient `ℝ²` coordinates. -/
def rotImgPt (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (idx : ImgIdx) (y : ℝ × ℝ) : ℝ × ℝ :=
  euclidIsom θ a (imgPt L idx (euclidIsomInv θ a y))

theorem imgPt_idIdx (L : ℝ) (v : ℝ × ℝ) : imgPt L idIdx v = v := by
  ext <;> simp [imgPt, imgPt1D, idIdx, boolSign]
theorem rotImgPt_idIdx (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (y : ℝ × ℝ) : rotImgPt θ a L idIdx y = y := by
  simp [rotImgPt, imgPt_idIdx, euclidIsom_euclidIsomInv]

/-- Image separation lemma: every non-identity image point stays at distance `≥ r/2` from
`[-r/2, L + r/2]²` and grows linearly as `(|n₁| + |n₂| - 3) L`. -/
theorem imgPt_dist_ge {L : ℝ} (hL : 0 < L) {u v : ℝ × ℝ} (hv : v ∈ openSquare L)
    (hu : -(squareBoundaryDist L v / 2) ≤ u.1 ∧ u.1 ≤ L + squareBoundaryDist L v / 2 ∧
      -(squareBoundaryDist L v / 2) ≤ u.2 ∧ u.2 ≤ L + squareBoundaryDist L v / 2)
    {idx : ImgIdx} (hidx : idx ≠ idIdx) :
    squareBoundaryDist L v / 2 ≤ euclidNorm2D (u.1 - (imgPt L idx v).1, u.2 - (imgPt L idx v).2) ∧
    (((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ) - 3) * L) ≤
      euclidNorm2D (u.1 - (imgPt L idx v).1, u.2 - (imgPt L idx v).2) := by
  set r := squareBoundaryDist L v
  have hr_pos : 0 < r := squareBoundaryDist_pos_of_mem hv
  have hr_half : 2 * r ≤ L := by
    have h1 : r ≤ v.1 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : r ≤ L - v.1 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have h1d_sep : ∀ (s t : ℝ) (n : ℤ) (ε : Bool), r ≤ t → r ≤ L - t → -(r / 2) ≤ s → s ≤ L + r / 2 →
      (n, ε) ≠ (0, true) → r / 2 ≤ |s - imgPt1D L n ε t| := fun s t n ε ht1 ht2 hs1 hs2 hne => by
    unfold imgPt1D boolSign; cases ε
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, sub_eq_add_neg, neg_add_rev, neg_neg]
      rcases lt_or_ge n 0 with hn | hn
      · have hle' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        rw [abs_of_nonpos (by nlinarith)]; nlinarith
      · have hge' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · simp only [↓reduceIte, one_mul]
      have hn0 : n ≠ 0 := fun h => hne (by simp [h])
      rcases lt_or_gt_of_ne hn0 with hn | hn
      · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        rw [abs_of_nonpos (by nlinarith)]; nlinarith
      · have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
  have h1d_grow : ∀ (s t : ℝ) (n : ℤ) (ε : Bool), 0 < t → t < L → -(r / 2) ≤ s → s ≤ L + r / 2 →
      (2 * (n.natAbs : ℝ) - 3) * L ≤ |s - imgPt1D L n ε t| := fun s t n ε ht0 htL hs1 hs2 => by
    unfold imgPt1D boolSign
    have habs_s : |s| ≤ 3 * L / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs_t : |t| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
    have hnat : |(2 * (n : ℝ) * L)| = 2 * (n.natAbs : ℝ) * L := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hL, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
    have htri : |2 * (n : ℝ) * L| - |s - (if ε then 1 else -1) * t| ≤ |s - ((if ε then 1 else -1) * t - 2 * (n : ℝ) * L)| := by
      have h := abs_sub_abs_le_abs_sub (2 * (n : ℝ) * L) (-(s - (if ε then 1 else -1) * t))
      rwa [abs_neg, show 2 * (n : ℝ) * L - -(s - (if ε then 1 else -1) * t) = s - ((if ε then 1 else -1) * t - 2 * (n : ℝ) * L) by ring] at h
    have hst : |s - (if ε then 1 else -1) * t| ≤ 3 * L := by
      have h1 := abs_sub s ((if ε then 1 else -1) * t)
      have h2 : |(if ε then (1 : ℝ) else -1) * t| = |t| := by cases ε <;> simp
      linarith
    linarith
  have hc1 : |u.1 - (imgPt L idx v).1| ≤ euclidNorm2D (u.1 - (imgPt L idx v).1, u.2 - (imgPt L idx v).2) := by
    unfold euclidNorm2D; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (u.2 - (imgPt L idx v).2)])
  have hc2 : |u.2 - (imgPt L idx v).2| ≤ euclidNorm2D (u.1 - (imgPt L idx v).1, u.2 - (imgPt L idx v).2) := by
    unfold euclidNorm2D; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (u.1 - (imgPt L idx v).1)])
  have h2d_l1 : (|u.1 - (imgPt L idx v).1| + |u.2 - (imgPt L idx v).2|) / 2 ≤
      euclidNorm2D (u.1 - (imgPt L idx v).1, u.2 - (imgPt L idx v).2) := by
    unfold euclidNorm2D; refine Real.le_sqrt_of_sq_le ?_
    have := sq_nonneg (|u.1 - (imgPt L idx v).1| - |u.2 - (imgPt L idx v).2|)
    rw [div_pow]; nlinarith [sq_abs (u.1 - (imgPt L idx v).1), sq_abs (u.2 - (imgPt L idx v).2)]
  constructor
  · by_cases h1 : (idx.1.1, idx.2.1) = (0, true)
    · have h2 : (idx.1.2, idx.2.2) ≠ (0, true) := fun h2 => hidx (by
        rcases idx with ⟨⟨n1, n2⟩, ⟨e1, e2⟩⟩; simp only [Prod.mk.injEq] at h1 h2; simp [idIdx, h1, h2])
      exact (h1d_sep u.2 v.2 idx.1.2 idx.2.2 ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_right _ _)) hu.2.2.1 hu.2.2.2 h2).trans hc2
    · exact (h1d_sep u.1 v.1 idx.1.1 idx.2.1 ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_left _ _).trans (min_le_right _ _)) hu.1 hu.2.1 h1).trans hc1
  · have hg1 := h1d_grow u.1 v.1 idx.1.1 idx.2.1 hv.1 hv.2.1 hu.1 hu.2.1
    have hg2 := h1d_grow u.2 v.2 idx.1.2 idx.2.2 hv.2.2.1 hv.2.2.2 hu.2.2.1 hu.2.2.2
    dsimp only [imgPt] at h2d_l1 ⊢; linarith

theorem summable_imgIdx_exp {α : ℝ} (hα : 0 < α) :
    Summable (fun idx : ImgIdx => Real.exp (-α * ((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ)))) := by
  have h1d : Summable (fun n : ℤ => Real.exp (-α * (n.natAbs : ℝ))) := by
    have hnat : Summable (fun k : ℕ => Real.exp (-α * (k : ℝ))) := by
      have hr : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr).congr fun k => by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat.congr fun k => by simp, hnat.congr fun k => by simp⟩
  have h2d : Summable (fun p : ℤ × ℤ => Real.exp (-α * ((p.1.natAbs : ℝ) + (p.2.natAbs : ℝ)))) :=
    (h1d.mul_of_nonneg h1d (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).congr fun p => by
      rw [← Real.exp_add]; congr 1; ring
  have hprod : Summable (fun idx : ImgIdx => Real.exp (-α * ((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ))) * (1 : ℝ)) :=
    h2d.mul_of_nonneg (summable_of_hasFiniteSupport (Set.toFinite _)) (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
  exact hprod.congr fun _ => mul_one _

/-- Continuum harmonic boundary correction `H_Ω(x, y)` on a rotated square `Ω = rotSquare θ a L`. -/
def rotSquareHarmonicCorr (m θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (x y : ℝ × ℝ) : ℝ :=
  -∑' idx : ImgIdx, if idx = idIdx then 0 else
    imgSign idx * freeGreenR2 m (x.1 - (rotImgPt θ a L idx y).1, x.2 - (rotImgPt θ a L idx y).2)

/-- Continuum Dirichlet Green function `C_Ω(x, y) = C_{ℝ²}(x - y) - H_Ω(x, y)` on `rotSquare θ a L`. -/
def rotSquareDirichletGreen (m θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (x y : ℝ × ℝ) : ℝ :=
  freeGreenR2 m (x.1 - y.1, x.2 - y.2) - rotSquareHarmonicCorr m θ a L x y

/-- Continuum Wick shift `δC_Ω(x) = H_Ω(x, x)` on `rotSquare θ a L`. -/
def rotSquareWickShift (m θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (x : ℝ × ℝ) : ℝ :=
  rotSquareHarmonicCorr m θ a L x x

/-- Exact `ISO(2)` covariance of `rotSquareHarmonicCorr` and `rotSquareDirichletGreen`. -/
theorem rotSquareHarmonicCorr_euclidIsom (m θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (u v : ℝ × ℝ) :
    rotSquareHarmonicCorr m θ a L (euclidIsom θ a u) (euclidIsom θ a v) =
      rotSquareHarmonicCorr m 0 (0, 0) L u v := by
  unfold rotSquareHarmonicCorr; congr 1; refine tsum_congr fun idx => ?_
  split_ifs with h
  · rfl
  · congr 1
    have hr : freeGreenR2 m ((euclidIsom θ a u).1 - (rotImgPt θ a L idx (euclidIsom θ a v)).1,
        (euclidIsom θ a u).2 - (rotImgPt θ a L idx (euclidIsom θ a v)).2) =
        freeGreenR2 m (u.1 - (imgPt L idx v).1, u.2 - (imgPt L idx v).2) := by
      unfold rotImgPt; rw [euclidIsomInv_euclidIsom, freeGreenR2_eq_radial, freeGreenR2_eq_radial]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by rw [euclidIsom_sq_dist]
    have h0 : freeGreenR2 m (u.1 - (rotImgPt 0 (0, 0) L idx v).1, u.2 - (rotImgPt 0 (0, 0) L idx v).2) =
        freeGreenR2 m (u.1 - (imgPt L idx v).1, u.2 - (imgPt L idx v).2) := by
      simp [rotImgPt, euclidIsom, euclidIsomInv, rot2D_zero]
    rw [hr, h0]

theorem rotSquareDirichletGreen_euclidIsom (m θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (u v : ℝ × ℝ) :
    rotSquareDirichletGreen m θ a L (euclidIsom θ a u) (euclidIsom θ a v) =
      rotSquareDirichletGreen m 0 (0, 0) L u v := by
  unfold rotSquareDirichletGreen; rw [rotSquareHarmonicCorr_euclidIsom]
  congr 1; rw [freeGreenR2_eq_radial, freeGreenR2_eq_radial]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by rw [euclidIsom_sq_dist]

theorem rotImgPt_dist_eq (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (idx : ImgIdx) (x y : ℝ × ℝ) :
    euclidNorm2D (x.1 - (rotImgPt θ a L idx y).1, x.2 - (rotImgPt θ a L idx y).2) =
      euclidNorm2D ((euclidIsomInv θ a x).1 - (imgPt L idx (euclidIsomInv θ a y)).1,
        (euclidIsomInv θ a x).2 - (imgPt L idx (euclidIsomInv θ a y)).2) := by
  unfold rotImgPt; rw [← euclidNorm2D_euclidIsomInv_sub θ a, euclidIsomInv_euclidIsom]

theorem summable_rotSquareHarmonicCorr {m θ : ℝ} {a : ℝ × ℝ} {L : ℝ} (hm : 0 < m) (hL : 0 < L)
    {x y : ℝ × ℝ} (hy : y ∈ rotSquare θ a L)
    (hx : let u := euclidIsomInv θ a x; let r := rotSquareBoundaryDist θ a L y;
      -(r / 2) ≤ u.1 ∧ u.1 ≤ L + r / 2 ∧ -(r / 2) ≤ u.2 ∧ u.2 ≤ L + r / 2) :
    Summable (fun idx : ImgIdx => if idx = idIdx then 0 else
      imgSign idx * freeGreenR2 m (x.1 - (rotImgPt θ a L idx y).1, x.2 - (rotImgPt θ a L idx y).2)) := by
  let r := rotSquareBoundaryDist θ a L y
  have hr : 0 < r := rotSquareBoundaryDist_pos_of_mem hy
  let C := (2 / (Real.pi * (r / 2) ^ 2)) * (m ^ 2 / 2)⁻¹ * Real.exp (3 * m * L / 2)
  refine Summable.of_norm_bounded ((summable_imgIdx_exp (show 0 < m * L / 2 by positivity)).mul_left C) fun idx => ?_
  by_cases h : idx = idIdx
  · simp only [h, ↓reduceIte, norm_zero]; exact mul_nonneg (by positivity) (Real.exp_pos _).le
  · simp only [h, ↓reduceIte, Real.norm_eq_abs, abs_mul]
    have hsign : |imgSign idx| = 1 := by unfold imgSign boolSign; cases idx.2.1 <;> cases idx.2.2 <;> simp
    rw [hsign, one_mul, abs_of_nonneg (freeGreenR2_nonneg m _)]
    have hsep := imgPt_dist_ge hL ((mem_rotSquare_iff θ a L y).mp hy) hx h
    have hdist_eq := rotImgPt_dist_eq θ a L idx x y
    have hexp := freeGreenR2_exp_le hm (half_pos hr) (hdist_eq.symm ▸ hsep.1)
    rw [hdist_eq] at hexp
    have hle : Real.exp (-m * euclidNorm2D ((euclidIsomInv θ a x).1 - (imgPt L idx (euclidIsomInv θ a y)).1,
        (euclidIsomInv θ a x).2 - (imgPt L idx (euclidIsomInv θ a y)).2) / 2) ≤
        Real.exp (3 * m * L / 2) * Real.exp (-(m * L / 2) * ((idx.1.1.natAbs : ℝ) + (idx.1.2.natAbs : ℝ))) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hsep.2])
    exact hexp.trans (by dsimp [C]; nlinarith [show 0 ≤ (2 / (Real.pi * (r / 2) ^ 2)) * (m ^ 2 / 2)⁻¹ by positivity])

/-- **Exact Continuum Boundary Value on `∂(rotSquare θ a L)`:**
for `x = euclidIsom θ a u` with `u ∈ squareBoundarySet L` and `y ∈ rotSquare θ a L`,
`rotSquareHarmonicCorr m θ a L x y = freeGreenR2 m (x - y)`. -/
theorem rotSquareHarmonicCorr_boundary {m θ : ℝ} {a : ℝ × ℝ} {L : ℝ} (hm : 0 < m) (hL : 0 < L)
    {u : ℝ × ℝ} (hu : u ∈ squareBoundarySet L) {y : ℝ × ℝ} (hy : y ∈ rotSquare θ a L) :
    rotSquareHarmonicCorr m θ a L (euclidIsom θ a u) y =
      freeGreenR2 m ((euclidIsom θ a u).1 - y.1, (euclidIsom θ a u).2 - y.2) := by
  let x := euclidIsom θ a u; let v := euclidIsomInv θ a y
  have hru : let r := rotSquareBoundaryDist θ a L y; -(r / 2) ≤ u.1 ∧ u.1 ≤ L + r / 2 ∧ -(r / 2) ≤ u.2 ∧ u.2 ≤ L + r / 2 := by
    have hr := rotSquareBoundaryDist_pos_of_mem hy; exact ⟨by linarith [hu.1.1], by linarith [hu.1.2.1], by linarith [hu.1.2.2.1], by linarith [hu.1.2.2.2]⟩
  have hsum_rest := summable_rotSquareHarmonicCorr hm hL (x := x) hy (by simpa [x, euclidIsomInv_euclidIsom] using hru)
  let F : ImgIdx → ℝ := fun idx => imgSign idx * freeGreenR2 m (u.1 - (imgPt L idx v).1, u.2 - (imgPt L idx v).2)
  have hFeq : ∀ idx, imgSign idx * freeGreenR2 m (x.1 - (rotImgPt θ a L idx y).1, x.2 - (rotImgPt θ a L idx y).2) = F idx := fun idx => by
    dsimp [F, x, v, rotImgPt]; congr 1; rw [freeGreenR2_eq_radial, freeGreenR2_eq_radial]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by rw [euclidIsom_sq_dist]
  have hsumF : Summable F := by
    have h1 : Summable (fun idx => if idx = idIdx then 0 else F idx) := hsum_rest.congr fun idx => by split_ifs <;> simp [hFeq]
    have h2 : Summable (fun idx : ImgIdx => if idx = idIdx then F idx else 0) :=
      summable_of_ne_finset_zero (s := {idIdx}) fun idx h => by simp [Finset.mem_singleton.not.mp h]
    exact (h1.add h2).congr fun idx => by split_ifs <;> ring
  have hsum_zero : ∑' idx : ImgIdx, F idx = 0 := by
    have hpair : ∀ e : ImgIdx ≃ ImgIdx, (∀ idx, F (e idx) = -F idx) → ∑' idx, F idx = 0 := fun e he => by
      have h1 : ∑' idx, F (e idx) = ∑' idx, F idx := e.tsum_eq F
      have h2 : ∑' idx, F (e idx) = -∑' idx, F idx := by simp_rw [he, tsum_neg]
      linarith
    have hneg1 : ∀ a b : ℝ, freeGreenR2 m (-a, b) = freeGreenR2 m (a, b) := fun a b => by
      rw [freeGreenR2_eq_radial, freeGreenR2_eq_radial]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp
    have hneg2 : ∀ a b : ℝ, freeGreenR2 m (a, -b) = freeGreenR2 m (a, b) := fun a b => by
      rw [freeGreenR2_eq_radial, freeGreenR2_eq_radial]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp
    have hbs : ∀ b : Bool, boolSign (!b) = -boolSign b := fun b => by cases b <;> simp [boolSign]
    rcases hu.2 with h0 | hL1 | h0 | hL2
    · refine hpair ⟨fun p => ((-p.1.1, p.1.2), (!p.2.1, p.2.2)), fun p => ((-p.1.1, p.1.2), (!p.2.1, p.2.2)),
        fun p => by simp, fun p => by simp⟩ fun idx => ?_
      dsimp [F, imgSign, imgPt, imgPt1D]; rw [h0, hbs, neg_mul, show 0 - (-boolSign idx.2.1 * v.1 - 2 * ((-idx.1.1 : ℤ) : ℝ) * L) =
        -(0 - (boolSign idx.2.1 * v.1 - 2 * (idx.1.1 : ℝ) * L)) by push_cast; ring, hneg1]; ring
    · refine hpair ⟨fun p => ((-p.1.1 - 1, p.1.2), (!p.2.1, p.2.2)), fun p => ((-p.1.1 - 1, p.1.2), (!p.2.1, p.2.2)),
        fun p => by ext <;> simp, fun p => by ext <;> simp⟩ fun idx => ?_
      dsimp [F, imgSign, imgPt, imgPt1D]; rw [hL1, hbs, neg_mul, show L - (-boolSign idx.2.1 * v.1 - 2 * ((-idx.1.1 - 1 : ℤ) : ℝ) * L) =
        -(L - (boolSign idx.2.1 * v.1 - 2 * (idx.1.1 : ℝ) * L)) by push_cast; ring, hneg1]; ring
    · refine hpair ⟨fun p => ((p.1.1, -p.1.2), (p.2.1, !p.2.2)), fun p => ((p.1.1, -p.1.2), (p.2.1, !p.2.2)),
        fun p => by simp, fun p => by simp⟩ fun idx => ?_
      dsimp [F, imgSign, imgPt, imgPt1D]; rw [h0, hbs, mul_neg, show 0 - (-boolSign idx.2.2 * v.2 - 2 * ((-idx.1.2 : ℤ) : ℝ) * L) =
        -(0 - (boolSign idx.2.2 * v.2 - 2 * (idx.1.2 : ℝ) * L)) by push_cast; ring, hneg2]; ring
    · refine hpair ⟨fun p => ((p.1.1, -p.1.2 - 1), (p.2.1, !p.2.2)), fun p => ((p.1.1, -p.1.2 - 1), (p.2.1, !p.2.2)),
        fun p => by ext <;> simp, fun p => by ext <;> simp⟩ fun idx => ?_
      dsimp [F, imgSign, imgPt, imgPt1D]; rw [hL2, hbs, mul_neg, show L - (-boolSign idx.2.2 * v.2 - 2 * ((-idx.1.2 - 1 : ℤ) : ℝ) * L) =
        -(L - (boolSign idx.2.2 * v.2 - 2 * (idx.1.2 : ℝ) * L)) by push_cast; ring, hneg2]; ring
  have hsplit := hsumF.tsum_eq_add_tsum_ite idIdx; rw [hsum_zero] at hsplit
  have hid : F idIdx = freeGreenR2 m (x.1 - y.1, x.2 - y.2) := by
    rw [← hFeq idIdx, rotImgPt_idIdx]; simp [imgSign, idIdx, boolSign]
  unfold rotSquareHarmonicCorr
  have hcongr : (∑' idx : ImgIdx, if idx = idIdx then 0 else imgSign idx * freeGreenR2 m (x.1 - (rotImgPt θ a L idx y).1, x.2 - (rotImgPt θ a L idx y).2)) =
      ∑' idx : ImgIdx, if idx = idIdx then 0 else F idx := tsum_congr fun idx => by split_ifs <;> simp [hFeq]
  rw [hcongr]; linarith

/-! ### 3. Uniform Boundary-Distance `r^{-1/8}` Bound and `L¹(Ω)` Integrability -/

/-- Uniform-in-`δ` `r^{-1/8}` bound for the floor-discretized Wick shift on a rotated square. -/
theorem latticeWickShift_floor_rotSquare_le_rpow {δ m θ : ℝ} {a : ℝ × ℝ} {L : ℝ}
    (hδ : 0 < δ) (hm : 0 < m) {x : ℝ × ℝ} (hx : x ∈ rotSquare θ a L) :
    latticeWickShift δ m (latticeSites δ (rotSquare θ a L)) (latticeFloor δ x) ≤
      (16 * freeGreenLogConst m) * (1 + (rotSquareBoundaryDist θ a L x) ^ (-(1 : ℝ) / 8)) := by
  let d := rotSquareBoundaryDist θ a L x
  have hd_pos : 0 < d := rotSquareBoundaryDist_pos_of_mem hx
  have hc_pos := freeGreenLogConst_pos m
  have hrpow_div : ∀ {c : ℝ}, 0 < c → c ≤ 2 ^ (8 : ℕ) → (d / c) ^ (-(1 : ℝ) / 8) ≤ 2 * d ^ (-(1 : ℝ) / 8) := fun {c} hc hle => by
    rw [Real.div_rpow hd_pos.le hc.le, div_eq_mul_inv, show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring, Real.rpow_neg hc.le, inv_inv, mul_comm]
    have hc2 : c ^ ((1 : ℝ) / 8) ≤ 2 := by
      rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 8), ← Real.rpow_mul hc.le]
      norm_num; exact hle.trans_eq (by norm_num)
    exact mul_le_mul_of_nonneg_right hc2 (Real.rpow_nonneg hd_pos.le _)
  by_cases hsmall : d ≤ 4 * Real.sqrt 2 * δ
  · have hδ_ge : d / (4 * Real.sqrt 2) ≤ δ := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have h4le : 4 * Real.sqrt 2 ≤ 2 ^ (8 : ℕ) := by
      have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩; norm_num; linarith
    have hrpow : δ ^ (-(1 : ℝ) / 8) ≤ 2 * d ^ (-(1 : ℝ) / 8) := by
      have h1 : δ ^ (-(1 : ℝ) / 8) ≤ (d / (4 * Real.sqrt 2)) ^ (-(1 : ℝ) / 8) := by
        rw [show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring, Real.rpow_neg hδ.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity) hδ_ge (by norm_num))
      exact h1.trans (hrpow_div (by positivity) h4le)
    have hle0 : latticeWickShift δ m (latticeSites δ (rotSquare θ a L)) (latticeFloor δ x) ≤ freeLatticeGreen δ m 0 := by
      unfold latticeWickShift; linarith [latticeDirichletGreen_nonneg hδ hm (latticeSites δ (rotSquare θ a L)) (latticeFloor δ x) (latticeFloor δ x)]
    calc latticeWickShift δ m (latticeSites δ (rotSquare θ a L)) (latticeFloor δ x)
        ≤ freeLatticeGreen δ m 0 := hle0
      _ ≤ freeGreenLogConst m * (1 + max 0 (-Real.log δ)) := freeLatticeGreen_zero_le_log hδ hm
      _ ≤ freeGreenLogConst m * (1 + 8 * δ ^ (-(1 : ℝ) / 8)) := mul_le_mul_of_nonneg_left (by linarith [max_zero_neg_log_le_rpow hδ]) hc_pos.le
      _ ≤ freeGreenLogConst m * (1 + 16 * d ^ (-(1 : ℝ) / 8)) := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      _ ≤ (16 * freeGreenLogConst m) * (1 + d ^ (-(1 : ℝ) / 8)) := by nlinarith [Real.rpow_nonneg hd_pos.le (-(1 : ℝ) / 8)]
  · push Not at hsmall
    let fx := latticeScale δ (latticeFloor δ x)
    have hxf : euclidNorm2D (x.1 - fx.1, x.2 - fx.2) ≤ Real.sqrt 2 * δ := euclidNorm2D_sub_latticeScale_floor_le hδ x
    have hfx_in : latticeFloor δ x ∈ latticeSites δ (rotSquare θ a L) := by
      refine (mem_latticeSites hδ (isBounded_rotSquare θ a L)).mpr ?_
      by_contra hout
      have hge := rotSquareBoundaryDist_le_dist_notMem (x := x) hout
      have hsym : euclidNorm2D (fx.1 - x.1, fx.2 - x.2) = euclidNorm2D (x.1 - fx.1, x.2 - fx.2) := by unfold euclidNorm2D; congr 1; ring
      linarith
    have hdist_half : ∀ p : ℝ × ℝ, p ∉ rotSquare θ a L → d / 2 ≤ euclidNorm2D (p.1 - fx.1, p.2 - fx.2) := fun p hp => by
      have htri := euclidNorm2D_add_le (p.1 - fx.1, p.2 - fx.2) (fx.1 - x.1, fx.2 - x.2)
      have hsum : ((p.1 - fx.1) + (fx.1 - x.1), (p.2 - fx.2) + (fx.2 - x.2)) = (p.1 - x.1, p.2 - x.2) := by ext <;> ring
      have hsym : euclidNorm2D (fx.1 - x.1, fx.2 - x.2) = euclidNorm2D (x.1 - fx.1, x.2 - fx.2) := by unfold euclidNorm2D; congr 1; ring
      rw [hsum, hsym] at htri; linarith [rotSquareBoundaryDist_le_dist_notMem (x := x) hp]
    have hlog := (latticeWickShift_le_log_dist hδ hm (half_pos hd_pos) (isBounded_rotSquare θ a L) hfx_in hdist_half).1
    have hrpow : (d / 2) ^ (-(1 : ℝ) / 8) ≤ 2 * d ^ (-(1 : ℝ) / 8) := hrpow_div (by norm_num) (by norm_num)
    calc latticeWickShift δ m (latticeSites δ (rotSquare θ a L)) (latticeFloor δ x)
        ≤ freeGreenLogConst m * (1 + max 0 (-Real.log (d / 2))) := hlog
      _ ≤ freeGreenLogConst m * (1 + 8 * (d / 2) ^ (-(1 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left (by linarith [max_zero_neg_log_le_rpow (half_pos hd_pos)]) hc_pos.le
      _ ≤ freeGreenLogConst m * (1 + 16 * d ^ (-(1 : ℝ) / 8)) := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      _ ≤ (16 * freeGreenLogConst m) * (1 + d ^ (-(1 : ℝ) / 8)) := by nlinarith [Real.rpow_nonneg hd_pos.le (-(1 : ℝ) / 8)]

/-- Integrability of `(rotSquareBoundaryDist θ a L x) ^ (-1/4)` on `rotSquare θ a L`. -/
theorem integrableOn_rotSquareBoundaryDist_rpow (L : ℝ) (θ : ℝ) (a : ℝ × ℝ) :
    IntegrableOn (fun x : ℝ × ℝ => (rotSquareBoundaryDist θ a L x) ^ (-(1 : ℝ) / 4)) (rotSquare θ a L) volume := by
  have hpre : euclidIsom θ a ⁻¹' rotSquare θ a L = openSquare L := by
    ext u; simp [mem_rotSquare_iff, euclidIsomInv_euclidIsom]
  rw [← (measurePreserving_euclidIsom θ a).integrableOn_comp_preimage (euclidIsomMeasurableEquiv θ a).measurableEmbedding, hpre]
  have hcomp : (fun x : ℝ × ℝ => (rotSquareBoundaryDist θ a L x) ^ (-(1 : ℝ) / 4)) ∘ euclidIsom θ a =
      fun u : ℝ × ℝ => (squareBoundaryDist L u) ^ (-(1 : ℝ) / 4) := by
    funext u; simp [rotSquareBoundaryDist, euclidIsomInv_euclidIsom]
  rw [hcomp]
  have h1d : IntegrableOn (fun s : ℝ => s ^ (-(1 : ℝ) / 4)) (Set.Ioo 0 L) volume :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := L)
      (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 4)).1).mono_set Set.Ioo_subset_Ioc_self
  have h1d_rev : IntegrableOn (fun s : ℝ => (L - s) ^ (-(1 : ℝ) / 4)) (Set.Ioo 0 L) volume := by
    have hpre_sub : (fun s : ℝ => L - s) ⁻¹' Set.Ioo 0 L = Set.Ioo 0 L := by
      ext s; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    have hmp : MeasurePreserving (fun s : ℝ => L - s) volume volume := by
      convert (measurePreserving_add_right volume L).comp (Measure.measurePreserving_neg volume) using 1
      ext s; dsimp; ring
    have hemb : MeasurableEmbedding (fun s : ℝ => L - s) := (Homeomorph.subLeft L).toMeasurableEquiv.measurableEmbedding
    have h := (hmp.integrableOn_comp_preimage hemb).mpr h1d
    rwa [hpre_sub] at h
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 L) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hopen_eq : openSquare L = Set.Ioo 0 L ×ˢ Set.Ioo 0 L := by ext ⟨u₁, u₂⟩; simp [openSquare, Set.mem_Ioo, and_assoc]
  have hf1 : IntegrableOn (fun u : ℝ × ℝ => u.1 ^ (-(1 : ℝ) / 4)) (openSquare L) volume := by
    rw [hopen_eq, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; simpa using Integrable.mul_prod h1d hone
  have hf2 : IntegrableOn (fun u : ℝ × ℝ => (L - u.1) ^ (-(1 : ℝ) / 4)) (openSquare L) volume := by
    rw [hopen_eq, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; simpa using Integrable.mul_prod h1d_rev hone
  have hf3 : IntegrableOn (fun u : ℝ × ℝ => u.2 ^ (-(1 : ℝ) / 4)) (openSquare L) volume := by
    rw [hopen_eq, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; simpa using Integrable.mul_prod hone h1d
  have hf4 : IntegrableOn (fun u : ℝ × ℝ => (L - u.2) ^ (-(1 : ℝ) / 4)) (openSquare L) volume := by
    rw [hopen_eq, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; simpa using Integrable.mul_prod hone h1d_rev
  have hsum : IntegrableOn (fun u : ℝ × ℝ => u.1 ^ (-(1 : ℝ) / 4) + (L - u.1) ^ (-(1 : ℝ) / 4) +
      u.2 ^ (-(1 : ℝ) / 4) + (L - u.2) ^ (-(1 : ℝ) / 4)) (openSquare L) volume := ((hf1.add hf2).add hf3).add hf4
  refine hsum.mono' (by unfold squareBoundaryDist; fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (isOpen_openSquare L).measurableSet] with u hu
  have h1 : 0 < u.1 := hu.1; have h2 : 0 < L - u.1 := by linarith [hu.2.1]
  have h3 : 0 < u.2 := hu.2.2.1; have h4 : 0 < L - u.2 := by linarith [hu.2.2.2]
  have hnn : ∀ {s : ℝ}, 0 < s → 0 ≤ s ^ (-(1 : ℝ) / 4) := fun hs => Real.rpow_nonneg hs.le _
  have hmin : ∀ {p q : ℝ}, 0 < p → 0 < q → (min p q) ^ (-(1 : ℝ) / 4) ≤ p ^ (-(1 : ℝ) / 4) + q ^ (-(1 : ℝ) / 4) := fun {p q} hp hq => by
    rcases le_total p q with h | h
    · rw [min_eq_left h]; linarith [hnn hq]
    · rw [min_eq_right h]; linarith [hnn hp]
  unfold squareBoundaryDist
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (lt_min (lt_min h1 h2) (lt_min h3 h4)).le _)]
  exact (hmin (lt_min h1 h2) (lt_min h3 h4)).trans (add_le_add (hmin h1 h2) (hmin h3 h4)) |>.trans_eq (by ring)

end

end SymmetryPhysics.QFT2D.Phi42D
