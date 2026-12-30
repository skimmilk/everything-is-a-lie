/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.NeumannBase
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletGreenMonotonicity

/-!
# Rotated Dirichlet Squares, `ISO(2)` Pullback, and Continuum Dirichlet Sine-Basis GFF

Constructs the geometric and Gaussian foundation for continuum Dirichlet and Half-Dirichlet `φ⁴₂`
on rotated and translated open squares `dirSquare θ a L = euclidIsom θ a '' (-L/2, L/2)²`:

1. **Rotated/Translated Squares and `ISO(2)` Pullback (`dirSquare`, `IsDirSquare`,
   `unitToDirSquare`, `dirSquareToUnit`, `dirPullback`):** establishes closure of `IsDirSquare`
   under all of `ISO(2) = ℝ² ⋊ SO(2)`, exact pullback invariance
   `dirPullback (θ₁ + θ₂) (euclidIsom θ₁ a₁ a₂) L (f.euclidAct θ₁ a₁) = dirPullback θ₂ a₂ L f`,
   and exact time-reflection equivariance at `(θ, a) = (0, 0)`.
2. **Continuum Dirichlet Sine Basis and GFF on `[0, 1]²` (`sin2D`, `dirEig`, `phiDir`, `dirCov`,
   `dirVar`, `dirWick`):** realizes the UV-cutoff Dirichlet GFF directly on `gffMeasure (2 * m)`
   via `posBox2D K = [1, K]²`, proving `dirCov_eq_sin2D`, `dirCov_eq_box_sin`,
   `dirVar_le_four_gffVar`, `isModePoly_dirWick`, `memLp_dirWick` (for general `L¹` weights),
   odd-folding helpers `signFold1D` / `gOdd`, and `L¹` measure preservation of `gEven`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Rotated/Translated Open Squares and `ISO(2)` Pullback -/

/-- Open unit square `(0, 1)² ⊆ ℝ × ℝ`. -/
def unitOpenSquare : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1

/-- Origin-centered open square `(-L/2, L/2)² ⊆ ℝ × ℝ` of side length `L`. -/
def centeredOpenSquare (L : ℝ) : Set (ℝ × ℝ) := Set.Ioo (-L / 2) (L / 2) ×ˢ Set.Ioo (-L / 2) (L / 2)

/-- Rotated and translated open square `euclidIsom θ a '' (-L/2, L/2)²` of side length `L`. -/
def dirSquare (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) : Set (ℝ × ℝ) :=
  euclidIsom θ a '' centeredOpenSquare L

/-- Predicate characterizing rotated and translated open squares in `ℝ × ℝ`. -/
def IsDirSquare (Ω : Set (ℝ × ℝ)) : Prop :=
  ∃ (θ : ℝ) (a : ℝ × ℝ) (L : ℝ), 0 < L ∧ Ω = dirSquare θ a L

theorem euclidIsom_comp (θ₁ θ₂ : ℝ) (a₁ a₂ x : ℝ × ℝ) :
    euclidIsom θ₁ a₁ (euclidIsom θ₂ a₂ x) = euclidIsom (θ₁ + θ₂) (euclidIsom θ₁ a₁ a₂) x := by
  ext <;> simp only [euclidIsom, rot2D, Real.cos_add, Real.sin_add] <;> ring

theorem euclidIsom_image_dirSquare (θ₁ θ₂ : ℝ) (a₁ a₂ : ℝ × ℝ) (L : ℝ) :
    euclidIsom θ₁ a₁ '' dirSquare θ₂ a₂ L = dirSquare (θ₁ + θ₂) (euclidIsom θ₁ a₁ a₂) L := by
  unfold dirSquare; rw [← Set.image_comp]; ext x; simp [Function.comp_apply, euclidIsom_comp]

theorem isOpen_centeredOpenSquare (L : ℝ) : IsOpen (centeredOpenSquare L) :=
  isOpen_Ioo.prod isOpen_Ioo

theorem isBounded_centeredOpenSquare (L : ℝ) : Bornology.IsBounded (centeredOpenSquare L) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ⟨|L| / 2 + 1, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hL : L / 2 ≤ |L| / 2 := by linarith [le_abs_self L]
  have hL' : -(|L| / 2) ≤ -L / 2 := by linarith [le_abs_self L]
  exact max_le (by rw [abs_le]; exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩)
    (by rw [abs_le]; exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩)

theorem isOpen_dirSquare (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) : IsOpen (dirSquare θ a L) :=
  isOpen_image_euclidIsom (isOpen_centeredOpenSquare L)

theorem isBounded_dirSquare (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) : Bornology.IsBounded (dirSquare θ a L) :=
  isBounded_image_euclidIsom (isBounded_centeredOpenSquare L)

theorem isDirSquare_image_euclidIsom (θ : ℝ) (a : ℝ × ℝ) {Ω : Set (ℝ × ℝ)} (hΩ : IsDirSquare Ω) :
    IsDirSquare (euclidIsom θ a '' Ω) := by
  obtain ⟨θ₀, a₀, L, hL, rfl⟩ := hΩ
  exact ⟨θ + θ₀, euclidIsom θ a a₀, L, hL, euclidIsom_image_dirSquare θ θ₀ a a₀ L⟩

/-- Affine map sending `(0, 1)²` bijectively onto `dirSquare θ a L`. -/
def unitToDirSquare (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  euclidIsom θ a (L * (y.1 - 1 / 2), L * (y.2 - 1 / 2))

/-- Inverse affine map sending `dirSquare θ a L` bijectively onto `(0, 1)²`. -/
def dirSquareToUnit (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let z := rot2D (-θ) (x.1 - a.1, x.2 - a.2)
  (z.1 / L + 1 / 2, z.2 / L + 1 / 2)

theorem dirSquareToUnit_unitToDirSquare (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : L ≠ 0) (y : ℝ × ℝ) :
    dirSquareToUnit θ a L (unitToDirSquare θ a L y) = y := by
  unfold dirSquareToUnit unitToDirSquare euclidIsom
  simp only [add_sub_cancel_right, Prod.mk.eta, rot2D_neg_rot2D]
  ext <;> field_simp [hL] <;> ring

theorem unitToDirSquare_dirSquareToUnit (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : L ≠ 0) (x : ℝ × ℝ) :
    unitToDirSquare θ a L (dirSquareToUnit θ a L x) = x := by
  unfold dirSquareToUnit unitToDirSquare
  have h1 : (L * ((rot2D (-θ) (x.1 - a.1, x.2 - a.2)).1 / L + 1 / 2 - 1 / 2),
      L * ((rot2D (-θ) (x.1 - a.1, x.2 - a.2)).2 / L + 1 / 2 - 1 / 2)) =
      rot2D (-θ) (x.1 - a.1, x.2 - a.2) := by ext <;> field_simp [hL] <;> ring
  rw [h1]; unfold euclidIsom; rw [rot2D_rot2D_neg]; ext <;> simp

theorem unitToDirSquare_mem_dirSquare_iff (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L) (y : ℝ × ℝ) :
    unitToDirSquare θ a L y ∈ dirSquare θ a L ↔ y ∈ unitOpenSquare := by
  unfold unitToDirSquare dirSquare centeredOpenSquare unitOpenSquare
  constructor
  · rintro ⟨z, hz, hzx⟩
    have heq := (euclidIsomHomeomorph θ a).injective hzx
    have h1 : L * (y.1 - 1 / 2) = z.1 := congrArg Prod.fst heq.symm
    have h2 : L * (y.2 - 1 / 2) = z.2 := congrArg Prod.snd heq.symm
    exact ⟨⟨by nlinarith [hz.1.1], by nlinarith [hz.1.2]⟩, ⟨by nlinarith [hz.2.1], by nlinarith [hz.2.2]⟩⟩
  · intro hy
    exact ⟨(L * (y.1 - 1 / 2), L * (y.2 - 1 / 2)),
      ⟨⟨by nlinarith [hy.1.1], by nlinarith [hy.1.2]⟩, ⟨by nlinarith [hy.2.1], by nlinarith [hy.2.2]⟩⟩, rfl⟩

theorem dirSquareToUnit_mem_unitOpenSquare {θ : ℝ} {a : ℝ × ℝ} {L : ℝ} (hL : 0 < L)
    {x : ℝ × ℝ} (hx : x ∈ dirSquare θ a L) : dirSquareToUnit θ a L x ∈ unitOpenSquare := by
  rw [← unitToDirSquare_mem_dirSquare_iff θ a hL, unitToDirSquare_dirSquareToUnit θ a hL.ne']; exact hx

theorem dirSquareToUnit_euclidIsom (θ₁ θ₂ : ℝ) (a₁ a₂ : ℝ × ℝ) (L : ℝ) (x : ℝ × ℝ) :
    dirSquareToUnit (θ₁ + θ₂) (euclidIsom θ₁ a₁ a₂) L (euclidIsom θ₁ a₁ x) =
      dirSquareToUnit θ₂ a₂ L x := by
  unfold dirSquareToUnit
  have hsub : ((euclidIsom θ₁ a₁ x).1 - (euclidIsom θ₁ a₁ a₂).1,
      (euclidIsom θ₁ a₁ x).2 - (euclidIsom θ₁ a₁ a₂).2) = rot2D θ₁ (x.1 - a₂.1, x.2 - a₂.2) := by
    ext <;> simp only [euclidIsom, add_sub_add_right_eq_sub, rot2D] <;> ring
  rw [hsub, ← rot2D_add, show -(θ₁ + θ₂) + θ₁ = -θ₂ by ring]

/-- Pullback of a test function `f : TestFnR2` from `dirSquare θ a L` to `[0, 1]²`. -/
def dirPullback (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (f : TestFnR2) (y : ℝ × ℝ) : ℝ :=
  f.toFun (unitToDirSquare θ a L y)

theorem continuous_dirPullback (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (f : TestFnR2) :
    Continuous (dirPullback θ a L f) :=
  f.continuous.comp ((euclidIsomHomeomorph θ a).continuous.comp
    ((continuous_const.mul (continuous_fst.sub continuous_const)).prodMk
      (continuous_const.mul (continuous_snd.sub continuous_const))))

theorem measurable_dirPullback (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (f : TestFnR2) :
    Measurable (dirPullback θ a L f) := (continuous_dirPullback θ a L f).measurable

theorem abs_dirPullback_le (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (f : TestFnR2) (y : ℝ × ℝ) :
    |dirPullback θ a L f y| ≤ f.supNorm := f.abs_le_supNorm _

/-- **Exact `ISO(2)` Pullback Invariance:** pulling back `f.euclidAct θ₁ a₁` from the moved square
`euclidIsom θ₁ a₁ '' dirSquare θ₂ a₂ L` gives the identical function on `[0, 1]²`. -/
theorem dirPullback_euclidAct (θ₁ θ₂ : ℝ) (a₁ a₂ : ℝ × ℝ) (L : ℝ) (f : TestFnR2) :
    dirPullback (θ₁ + θ₂) (euclidIsom θ₁ a₁ a₂) L (f.euclidAct θ₁ a₁) = dirPullback θ₂ a₂ L f := by
  funext y; unfold dirPullback unitToDirSquare
  rw [← euclidIsom_comp, TestFnR2.euclidAct_eval]

theorem dirPullback_reflect1 (L : ℝ) (f : TestFnR2) (y : ℝ × ℝ) :
    dirPullback 0 (0, 0) L f.reflect1 y = dirPullback 0 (0, 0) L f (timeReflect y) := by
  unfold dirPullback unitToDirSquare euclidIsom timeReflect
  simp only [TestFnR2.reflect1_toFun, rot2D_zero, add_zero]
  congr 1; ext <;> ring

/-! ### 2. Continuum Dirichlet Sine Basis, `phiDir`, `dirCov`, `dirVar`, and `dirWick` -/

/-- Orthonormal 2D Dirichlet sine basis `s_{n₁}(x₁) s_{n₂}(x₂)` on `[0, 1]²`. -/
def sin2D (n : ℕ × ℕ) (x : ℝ × ℝ) : ℝ := sin1D n.1 x.1 * sin1D n.2 x.2

/-- Massive 2D Dirichlet Laplacian eigenvalue `π²(n₁² + n₂²) + m²`. -/
def dirEig (m : ℝ) (n : ℕ × ℕ) : ℝ := neuEig m n

/-- Strictly positive quadrant mode box `[1, K]² ⊆ ℤ × ℤ`. -/
def posBox2D (K : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) (K : ℤ) ×ˢ Finset.Icc (1 : ℤ) (K : ℤ)

theorem dirEig_pos {m : ℝ} (hm : 0 < m) (n : ℕ × ℕ) : 0 < dirEig m n := neuEig_pos hm n
theorem continuous_sin2D (n : ℕ × ℕ) : Continuous (sin2D n) :=
  ((continuous_sin1D n.1).comp continuous_fst).mul ((continuous_sin1D n.2).comp continuous_snd)
theorem abs_sin1D_le (n : ℕ) (t : ℝ) : |sin1D n t| ≤ Real.sqrt 2 := by
  unfold sin1D; split_ifs
  · rw [abs_zero]; exact Real.sqrt_nonneg 2
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)
theorem abs_sin2D_le (n : ℕ × ℕ) (x : ℝ × ℝ) : |sin2D n x| ≤ 2 := by
  unfold sin2D; rw [abs_mul]
  exact (mul_le_mul (abs_sin1D_le n.1 x.1) (abs_sin1D_le n.2 x.2) (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq
    (Real.mul_self_sqrt (by norm_num))
theorem posBox2D_mono {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) : posBox2D K₁ ⊆ posBox2D K₂ := fun _ hk => by
  simp only [posBox2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; omega

/-- UV-cutoff Dirichlet GFF field on `[0, 1]²` realized directly on `gffMeasure (2 * m)`. -/
def phiDir (K : ℕ) (ω : GFFSample) (x : ℝ × ℝ) : ℝ :=
  linMode (posBox2D K) (fun k => 2 * sin2D (k.1.toNat, k.2.toNat) x) ω

/-- Exact UV-cutoff Dirichlet 2-point covariance on `[0, 1]²`. -/
def dirCov (m : ℝ) (K : ℕ) (x y : ℝ × ℝ) : ℝ :=
  ∑ k ∈ posBox2D K, (2 * sin2D (k.1.toNat, k.2.toNat) x) * (2 * sin2D (k.1.toNat, k.2.toNat) y) *
    (gffEig (2 * m) k)⁻¹

/-- Pointwise UV-cutoff Dirichlet variance `dirVar m K x = dirCov m K x x`. -/
def dirVar (m : ℝ) (K : ℕ) (x : ℝ × ℝ) : ℝ := dirCov m K x x

/-- Exact Dirichlet eigenbasis formula for `dirCov m K x y`. -/
theorem dirCov_eq_sin2D (m : ℝ) (K : ℕ) (x y : ℝ × ℝ) :
    dirCov m K x y = ∑ n : Fin (K + 1) × Fin (K + 1),
      (dirEig m (n.1.1, n.2.1))⁻¹ * (sin2D (n.1.1, n.2.1) x * sin2D (n.1.1, n.2.1) y) := by
  have hsub : ∀ k : ℤ × ℤ, k ∈ natBox2D K \ posBox2D K →
      (2 * sin2D (k.1.toNat, k.2.toNat) x) * (2 * sin2D (k.1.toNat, k.2.toNat) y) * (gffEig (2 * m) k)⁻¹ = 0 := by
    intro k hk
    simp only [Finset.mem_sdiff, natBox2D, posBox2D, Finset.mem_product, Finset.mem_Icc] at hk
    have h0 : k.1.toNat = 0 ∨ k.2.toNat = 0 := by omega
    rcases h0 with h1 | h1 <;> simp [sin2D, sin1D, h1]
  have hpos_sub : posBox2D K ⊆ natBox2D K := fun k hk => by
    simp only [posBox2D, natBox2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; omega
  have hnat : dirCov m K x y = ∑ k ∈ natBox2D K,
      (2 * sin2D (k.1.toNat, k.2.toNat) x) * (2 * sin2D (k.1.toNat, k.2.toNat) y) * (gffEig (2 * m) k)⁻¹ := by
    unfold dirCov; rw [← Finset.sum_sdiff hpos_sub, Finset.sum_eq_zero hsub, zero_add]
  rw [hnat]
  refine (Finset.sum_nbij (fun n : Fin (K + 1) × Fin (K + 1) => ((n.1.1 : ℤ), (n.2.1 : ℤ)))
    (fun n _ => by simp [natBox2D]; omega)
    (fun a _ b _ h => by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2)))
    (fun k hk => by
      simp only [Finset.mem_coe, natBox2D, Finset.mem_product, Finset.mem_Icc] at hk
      refine ⟨(⟨k.1.toNat, by omega⟩, ⟨k.2.toNat, by omega⟩), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      ext <;> simp [Int.toNat_of_nonneg hk.1.1, Int.toNat_of_nonneg hk.2.1])
    fun n _ => ?_).symm
  have he : gffEig (2 * m) ((n.1.1 : ℤ), (n.2.1 : ℤ)) = 4 * dirEig m (n.1.1, n.2.1) := by
    unfold gffEig dirEig neuEig; push_cast; ring
  simp only [Int.toNat_natCast, he, mul_inv]; ring

/-- Equivalent symmetric-box sine expansion of `dirCov m K x y`. -/
theorem dirCov_eq_box_sin (m : ℝ) (K : ℕ) (x y : ℝ × ℝ) :
    dirCov m K x y = ∑ k ∈ box2D K, 4 * (gffEig (2 * m) k)⁻¹ *
      (Real.sin (Real.pi * (k.1 : ℝ) * x.1) * Real.sin (Real.pi * (k.2 : ℝ) * x.2)) *
      (Real.sin (Real.pi * (k.1 : ℝ) * y.1) * Real.sin (Real.pi * (k.2 : ℝ) * y.2)) := by
  have h1d : ∀ (F : ℤ → ℝ), (∀ k, F (-k) = F k) → F 0 = 0 →
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), F k =
        ∑ n : Fin (K + 1), (if n.1 = 0 then (0 : ℝ) else 2) * F (n.1 : ℤ) := fun F hF hF0 => by
    induction K with
    | zero => simp [hF0]
    | succ r ih =>
      have hsplit : Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
          insert (-((r + 1 : ℕ) : ℤ)) (insert ((r + 1 : ℕ) : ℤ) (Finset.Icc (-(r : ℤ)) (r : ℤ))) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), hF, ih,
        Fin.sum_univ_castSucc (n := r + 1)]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.succ_ne_zero, ↓reduceIte]; ring
  rw [dirCov_eq_sin2D]; unfold box2D; rw [Finset.sum_product]
  rw [h1d (fun k₁ => ∑ k₂ ∈ Finset.Icc (-(K : ℤ)) K, _) (fun k₁ => Finset.sum_congr rfl fun k₂ _ => by
      have he : gffEig (2 * m) (-k₁, k₂) = gffEig (2 * m) (k₁, k₂) := by unfold gffEig; simp
      rw [he, Int.cast_neg, show Real.pi * -(k₁ : ℝ) * x.1 = -(Real.pi * (k₁ : ℝ) * x.1) by ring,
        show Real.pi * -(k₁ : ℝ) * y.1 = -(Real.pi * (k₁ : ℝ) * y.1) by ring, Real.sin_neg, Real.sin_neg]; ring)
    (by simp)]
  have hinner : ∀ n₁ : Fin (K + 1),
      ∑ k₂ ∈ Finset.Icc (-(K : ℤ)) K, 4 * (gffEig (2 * m) ((n₁.1 : ℤ), k₂))⁻¹ *
          (Real.sin (Real.pi * ((n₁.1 : ℤ) : ℝ) * x.1) * Real.sin (Real.pi * (k₂ : ℝ) * x.2)) *
          (Real.sin (Real.pi * ((n₁.1 : ℤ) : ℝ) * y.1) * Real.sin (Real.pi * (k₂ : ℝ) * y.2)) =
      ∑ n₂ : Fin (K + 1), (if n₂.1 = 0 then (0 : ℝ) else 2) *
        (4 * (gffEig (2 * m) ((n₁.1 : ℤ), (n₂.1 : ℤ)))⁻¹ *
          (Real.sin (Real.pi * ((n₁.1 : ℤ) : ℝ) * x.1) * Real.sin (Real.pi * ((n₂.1 : ℤ) : ℝ) * x.2)) *
          (Real.sin (Real.pi * ((n₁.1 : ℤ) : ℝ) * y.1) * Real.sin (Real.pi * ((n₂.1 : ℤ) : ℝ) * y.2))) := fun n₁ =>
    h1d _ (fun k₂ => by
      have he : gffEig (2 * m) ((n₁.1 : ℤ), -k₂) = gffEig (2 * m) ((n₁.1 : ℤ), k₂) := by unfold gffEig; simp
      rw [he, Int.cast_neg, show Real.pi * -(k₂ : ℝ) * x.2 = -(Real.pi * (k₂ : ℝ) * x.2) by ring,
        show Real.pi * -(k₂ : ℝ) * y.2 = -(Real.pi * (k₂ : ℝ) * y.2) by ring, Real.sin_neg, Real.sin_neg]; ring)
      (by simp)
  simp_rw [hinner, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
  have heig : gffEig (2 * m) ((n₁.1 : ℤ), (n₂.1 : ℤ)) = 4 * dirEig m (n₁.1, n₂.1) := by
    unfold gffEig dirEig neuEig; push_cast; ring
  have hs : ∀ (n : ℕ) (a b : ℝ), sin1D n a * sin1D n b =
      (if n = 0 then (0 : ℝ) else 2) * (Real.sin (Real.pi * (n : ℝ) * a) * Real.sin (Real.pi * (n : ℝ) * b)) := fun n a b => by
    unfold sin1D; split_ifs with h
    · simp [h]
    · have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination Real.sin (Real.pi * (n : ℝ) * a) * Real.sin (Real.pi * (n : ℝ) * b) * h2
  rw [heig, mul_inv, sin2D, sin2D]; dsimp only
  rw [show sin1D n₁.1 x.1 * sin1D n₂.1 x.2 * (sin1D n₁.1 y.1 * sin1D n₂.1 y.2) =
      (sin1D n₁.1 x.1 * sin1D n₁.1 y.1) * (sin1D n₂.1 x.2 * sin1D n₂.1 y.2) by ring,
    hs n₁.1 x.1 y.1, hs n₂.1 x.2 y.2]; push_cast; ring

theorem dirVar_nonneg {m : ℝ} (hm : 0 < m) (K : ℕ) (x : ℝ × ℝ) : 0 ≤ dirVar m K x := by
  unfold dirVar dirCov
  exact Finset.sum_nonneg fun k _ => mul_nonneg (mul_self_nonneg _) (inv_nonneg.mpr (gffEig_pos (by positivity) k).le)

theorem continuous_dirVar (m : ℝ) (K : ℕ) : Continuous (dirVar m K) :=
  continuous_finsetSum _ fun _ _ =>
    (((continuous_const.mul (continuous_sin2D _)).mul (continuous_const.mul (continuous_sin2D _))).mul continuous_const)

theorem dirVar_le_four_gffVar (m : ℝ) (hm : 0 < m) (K : ℕ) (x : ℝ × ℝ) :
    dirVar m K x ≤ 4 * gffVar (2 * m) K := by
  rw [dirVar, dirCov_eq_box_sin, gffVar, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have he : 0 ≤ (gffEig (2 * m) k)⁻¹ := inv_nonneg.mpr (gffEig_pos (by positivity) k).le
  have h1 : Real.sin (Real.pi * (k.1 : ℝ) * x.1) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have h2 : Real.sin (Real.pi * (k.2 : ℝ) * x.2) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have hprod : (Real.sin (Real.pi * (k.1 : ℝ) * x.1) * Real.sin (Real.pi * (k.2 : ℝ) * x.2)) ^ 2 ≤ 1 := by
    rw [mul_pow]; nlinarith [sq_nonneg (Real.sin (Real.pi * (k.1 : ℝ) * x.1)), sq_nonneg (Real.sin (Real.pi * (k.2 : ℝ) * x.2))]
  nlinarith [sq (Real.sin (Real.pi * (k.1 : ℝ) * x.1) * Real.sin (Real.pi * (k.2 : ℝ) * x.2))]

/-- Smeared UV-cutoff Dirichlet Wick power `∫_{[0,1]²} :φ_{Dir, K}^d(x): g(x) dx`. -/
def dirWick (m : ℝ) (K d : ℕ) (g : ℝ × ℝ → ℝ) (ω : GFFSample) : ℝ :=
  ∫ x in unitSquare, wickPoly d (dirVar m K x) (phiDir K ω x) * g x

/-- Every UV-cutoff smeared Dirichlet Wick power `dirWick m K d g` with `g ∈ L¹([0, 1]²)` is a
degree-`≤ d` mode polynomial in `posBox2D K`. -/
theorem isModePoly_dirWick (m : ℝ) (K d : ℕ) {g : ℝ × ℝ → ℝ} (hg_int : IntegrableOn g unitSquare volume) :
    IsModePoly (posBox2D K) d (dirWick m K d g) := by
  classical
  let POn (r : ℕ) (G : GFFSample → ℝ × ℝ → ℝ) : Prop :=
    ∃ (I : Finset (posBox2D K → ℕ)) (c : (posBox2D K → ℕ) → ℝ × ℝ → ℝ),
      (∀ α ∈ I, ∑ k : posBox2D K, α k ≤ r) ∧ (∀ α ∈ I, Continuous (c α)) ∧
      ∀ ω x, G ω x = ∑ α ∈ I, c α x * ∏ k : posBox2D K, (ω k.1) ^ (α k)
  have hconst : ∀ r (h : ℝ × ℝ → ℝ), Continuous h → POn r (fun _ x => h x) := fun r h hh =>
    ⟨{0}, fun _ => h, fun α hα => by rw [Finset.mem_singleton.mp hα]; simp, fun _ _ => hh, fun _ _ => by simp⟩
  have hadd : ∀ {r G₁ G₂}, POn r G₁ → POn r G₂ → POn r (fun ω x => G₁ ω x + G₂ ω x) := by
    intro r G₁ G₂ ⟨I₁, c₁, hd₁, hc₁, he₁⟩ ⟨I₂, c₂, hd₂, hc₂, he₂⟩
    refine ⟨I₁ ∪ I₂, fun α x => (if α ∈ I₁ then c₁ α x else 0) + (if α ∈ I₂ then c₂ α x else 0),
      fun α hα => (Finset.mem_union.mp hα).elim (hd₁ α) (hd₂ α), fun α _ => ?_, fun ω x => ?_⟩
    · have h1 : Continuous fun x => if α ∈ I₁ then c₁ α x else 0 := by by_cases h : α ∈ I₁ <;> simp [h, hc₁, continuous_const]
      have h2 : Continuous fun x => if α ∈ I₂ then c₂ α x else 0 := by by_cases h : α ∈ I₂ <;> simp [h, hc₂, continuous_const]
      exact h1.add h2
    · dsimp only; rw [he₁, he₂]
      have h1 : ∑ α ∈ I₁ ∪ I₂, (if α ∈ I₁ then c₁ α x else 0) * ∏ k : posBox2D K, (ω k.1) ^ (α k) =
          ∑ α ∈ I₁, c₁ α x * ∏ k : posBox2D K, (ω k.1) ^ (α k) := by
        rw [← Finset.sum_subset Finset.subset_union_left fun _ _ h => by simp [h]]
        exact Finset.sum_congr rfl fun _ h => by simp [h]
      have h2 : ∑ α ∈ I₁ ∪ I₂, (if α ∈ I₂ then c₂ α x else 0) * ∏ k : posBox2D K, (ω k.1) ^ (α k) =
          ∑ α ∈ I₂, c₂ α x * ∏ k : posBox2D K, (ω k.1) ^ (α k) := by
        rw [← Finset.sum_subset Finset.subset_union_right fun _ _ h => by simp [h]]
        exact Finset.sum_congr rfl fun _ h => by simp [h]
      rw [← h1, ← h2, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hmul : ∀ {r₁ r₂ G₁ G₂}, POn r₁ G₁ → POn r₂ G₂ → POn (r₁ + r₂) (fun ω x => G₁ ω x * G₂ ω x) := by
    intro r₁ r₂ G₁ G₂ ⟨I₁, c₁, hd₁, hc₁, he₁⟩ ⟨I₂, c₂, hd₂, hc₂, he₂⟩
    have hsum : ∀ (s : Finset (posBox2D K → ℕ)) (f : (posBox2D K → ℕ) → GFFSample → ℝ × ℝ → ℝ),
        (∀ α ∈ s, POn (r₁ + r₂) (f α)) → POn (r₁ + r₂) (fun ω x => ∑ α ∈ s, f α ω x) := fun s f hf => by
      induction s using Finset.induction_on with
      | empty => simpa using hconst (r₁ + r₂) (fun _ => 0) continuous_const
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact hadd (hf a (Finset.mem_insert_self a s)) (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    rw [show (fun ω x => G₁ ω x * G₂ ω x) = fun ω x => ∑ α₁ ∈ I₁, ∑ α₂ ∈ I₂,
        (c₁ α₁ x * c₂ α₂ x) * ∏ k : posBox2D K, (ω k.1) ^ (α₁ k + α₂ k) from funext fun ω => funext fun x => by
      rw [he₁, he₂, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp_rw [pow_add, Finset.prod_mul_distrib]; ring]
    refine hsum I₁ _ fun α₁ hα₁ => hsum I₂ _ fun α₂ hα₂ => ⟨{α₁ + α₂}, fun _ x => c₁ α₁ x * c₂ α₂ x, fun α hα => ?_,
      fun _ _ => (hc₁ α₁ hα₁).mul (hc₂ α₂ hα₂), fun _ _ => by simp⟩
    rw [Finset.mem_singleton.mp hα]; simp only [Pi.add_apply, Finset.sum_add_distrib]; exact add_le_add (hd₁ α₁ hα₁) (hd₂ α₂ hα₂)
  have hphi : POn 1 (phiDir K) := by
    have hterm : ∀ k : posBox2D K, POn 1 (fun ω x => 2 * sin2D (k.1.1.toNat, k.1.2.toNat) x * ω k.1) := fun k =>
      ⟨{fun j => if j = k then 1 else 0}, fun _ x => 2 * sin2D (k.1.1.toNat, k.1.2.toNat) x,
        fun α hα => by rw [Finset.mem_singleton.mp hα]; simp, fun _ _ => continuous_const.mul (continuous_sin2D _),
        fun ω x => by simp only [Finset.sum_singleton]; rw [Finset.prod_eq_single k (fun j _ hj => by simp [hj]) (by simp)]; simp⟩
    rw [show phiDir K = fun ω x => ∑ k : posBox2D K, 2 * sin2D (k.1.1.toNat, k.1.2.toNat) x * ω k.1 from
      funext fun ω => funext fun x => (Finset.sum_attach (posBox2D K) _).symm]
    have hsum : ∀ s : Finset (posBox2D K), POn 1 (fun ω x => ∑ k ∈ s, 2 * sin2D (k.1.1.toNat, k.1.2.toNat) x * ω k.1) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using hconst 1 (fun _ => 0) continuous_const
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact hadd (hterm a) ih
    exact hsum Finset.univ
  have hwick : ∀ r, POn r (fun ω x => wickPoly r (dirVar m K x) (phiDir K ω x)) := fun r => by
    induction r using Nat.strong_induction_on with
    | h r ih => match r with
      | 0 => exact hconst 0 (fun _ => 1) continuous_const
      | 1 => exact hphi
      | k + 2 =>
        have h1 := hmul hphi (ih (k + 1) (by omega))
        rw [add_comm 1 (k + 1)] at h1
        have h2 := hmul (hconst 2 (fun x => -(((k + 1 : ℕ) : ℝ) * dirVar m K x))
          ((continuous_const.mul (continuous_dirVar m K)).neg)) (ih k (by omega))
        rw [add_comm 2 k] at h2
        simpa [wickPoly, sub_eq_add_neg, neg_mul] using hadd h1 h2
  obtain ⟨I, c, hd, hc, he⟩ := hwick d
  have hint_c : ∀ α ∈ I, IntegrableOn (fun x => c α x * g x) unitSquare volume := fun α hα => by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn (hc α hα).continuousOn
    refine (hg_int.norm.const_mul (max C 0)).mono' ((hc α hα).measurable.aestronglyMeasurable.mul hg_int.1)
      ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _)) (abs_nonneg _)
  refine ⟨I, fun α => ∫ x in unitSquare, c α x * g x, hd, fun ω => ?_⟩
  unfold dirWick; simp_rw [he ω, Finset.sum_mul]
  rw [integral_finsetSum I fun α hα => (hint_c α hα).mul_const _ |>.congr (Eventually.of_forall fun _ => by ring)]
  exact Finset.sum_congr rfl fun α _ => by
    rw [show (fun x => c α x * (∏ k : posBox2D K, ω k.1 ^ α k) * g x) =
      fun x => (c α x * g x) * ∏ k : posBox2D K, ω k.1 ^ α k from funext fun _ => by ring, integral_mul_const]

theorem memLp_dirWick (m : ℝ) (hm : 0 < m) (K d : ℕ) {g : ℝ × ℝ → ℝ}
    (hg_int : IntegrableOn g unitSquare volume) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (dirWick m K d g) p (gffMeasure (2 * m) (by positivity)) := by
  have h2m : 0 < 2 * m := by positivity
  obtain ⟨I, c, _, he⟩ := isModePoly_dirWick m K d hg_int
  rw [show dirWick m K d g = fun ω => ∑ α ∈ I, c α * ∏ k : posBox2D K, (ω k.1) ^ (α k) from funext he]
  refine (memLp_finsetSum' (f := fun α (ω : GFFSample) => c α * ∏ k : posBox2D K, (ω k.1) ^ (α k)) I fun α _ => ?_).ae_eq
    (Eventually.of_forall fun ω => by simp [Finset.sum_apply])
  have hprod : ∀ s : Finset (posBox2D K), ∀ q : ℝ≥0∞, q ≠ ∞ →
      MemLp (fun ω : GFFSample => ∏ k ∈ s, (ω k.1) ^ (α k)) q (gffMeasure (2 * m) h2m) := fun s => by
    induction s using Finset.induction_on with
    | empty => intro q _; simpa using memLp_const (1 : ℝ)
    | insert a s ha ih =>
      intro q hq; simp_rw [Finset.prod_insert ha]
      exact memLp_mul_of_all (fun r hr => memLp_pow_of_memLp_all (memLp_gff_eval (2 * m) h2m a.1) (α a) r hr)
        (fun r hr => ih r hr) q hq
  exact (hprod Finset.univ p hp).const_mul (c α)

/-- Odd sign function on `[0, 1]` corresponding to the folding map `fold1D`. -/
def signFold1D (u : ℝ) : ℝ := if u ≤ 1 / 2 then 1 else -1

/-- Odd folded extension `gOdd g (u₁, u₂) = signFold1D u₁ * signFold1D u₂ * g (fold1D u₁, fold1D u₂)`. -/
def gOdd (g : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ := signFold1D u.1 * signFold1D u.2 * gEven g u

theorem measurable_signFold1D : Measurable signFold1D :=
  measurable_const.ite measurableSet_Iic measurable_const
theorem abs_signFold1D (u : ℝ) : |signFold1D u| = 1 := by unfold signFold1D; split_ifs <;> norm_num
theorem signFold1D_sq (u : ℝ) : (signFold1D u) ^ 2 = 1 := by unfold signFold1D; split_ifs <;> norm_num

theorem sin_pi_mul_fold1D (k : ℤ) (u : ℝ) :
    Real.sin (Real.pi * (k : ℝ) * fold1D u) = signFold1D u * Real.sin (2 * Real.pi * (k : ℝ) * u) := by
  unfold fold1D signFold1D; split_ifs
  · rw [one_mul]; congr 1; ring
  · rw [show Real.pi * (k : ℝ) * (2 * (1 - u)) = -(2 * Real.pi * (k : ℝ) * u) + (k : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg]; ring

/-- Exact measure-preserving folding identity for any `L¹` function `g` on `unitSquare`. -/
theorem integral_unitSquare_gEven_L1 {g : ℝ × ℝ → ℝ} (hg_int : IntegrableOn g unitSquare volume) :
    IntegrableOn (gEven g) unitSquare volume ∧ ∫ u in unitSquare, gEven g u = ∫ x in unitSquare, g x := by
  have hmp1D : MeasurePreserving fold1D (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine ⟨measurable_fold1D, ?_⟩
    refine Measure.ext_of_Iic _ _ fun a => ?_
    rw [Measure.map_apply measurable_fold1D measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      Measure.restrict_apply (measurable_fold1D measurableSet_Iic)]
    rcases le_total a 0 with ha0 | ha0
    · have h1 : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 ⊆ {0} := fun t ht => by
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc] at ht; simp; linarith
      have h2 : fold1D ⁻¹' Set.Iic a ∩ Set.Icc (0 : ℝ) 1 ⊆ {0, 1} := fun u hu => by
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, fold1D] at hu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        split_ifs at hu with h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
      have hm1 : volume (Set.Iic a ∩ Set.Icc (0 : ℝ) 1) = 0 :=
        measure_mono_null h1 Real.volume_singleton
      have hm2 : volume (fold1D ⁻¹' Set.Iic a ∩ Set.Icc (0 : ℝ) 1) = 0 :=
        measure_mono_null h2 (by
          rw [Set.insert_eq, measure_union_null_iff]; exact ⟨Real.volume_singleton, Real.volume_singleton⟩)
      rw [hm1, hm2]
    · rcases le_total a 1 with ha1 | ha1
      · have hpre : fold1D ⁻¹' Set.Iic a ∩ Set.Icc (0 : ℝ) 1 =
            Set.Icc (0 : ℝ) (a / 2) ∪ Set.Icc (1 - a / 2) 1 := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, Set.mem_union, fold1D]
          constructor
          · rintro ⟨hf, hu0, hu1⟩; split_ifs at hf with h
            · exact Or.inl ⟨hu0, by linarith⟩
            · exact Or.inr ⟨by linarith, hu1⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨by rw [if_pos (by linarith)]; linarith, h1, by linarith⟩
            · refine ⟨?_, by linarith, h2⟩; split_ifs <;> linarith
        have hinter : Set.Icc (0 : ℝ) (a / 2) ∩ Set.Icc (1 - a / 2) 1 ⊆ {1 / 2} := fun u hu => by
          simp only [Set.mem_inter_iff, Set.mem_Icc] at hu; simp; linarith
        have hvol_u : volume (Set.Icc (0 : ℝ) (a / 2) ∪ Set.Icc (1 - a / 2) 1) =
            volume (Set.Icc (0 : ℝ) (a / 2)) + volume (Set.Icc (1 - a / 2) 1) := by
          have h' := measure_union_add_inter (μ := volume) (s := Set.Icc (0 : ℝ) (a / 2))
            (t := Set.Icc (1 - a / 2) 1) measurableSet_Icc
          rw [measure_mono_null hinter Real.volume_singleton, add_zero] at h'; exact h'
        have hR : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) a := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ha1⟩⟩
        rw [hpre, hvol_u, hR, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
      · have hpre : fold1D ⁻¹' Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 :=
          Set.inter_eq_right.mpr fun u hu => (fold1D_mem_Icc hu).2.trans ha1
        have hR : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 :=
          Set.inter_eq_right.mpr fun t ht => ht.2.trans ha1
        rw [hpre, hR]
  have hmp2D : MeasurePreserving (fun u : ℝ × ℝ => (fold1D u.1, fold1D u.2))
      (volume.restrict unitSquare) (volume.restrict unitSquare) := by
    rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hmp1D.prod hmp1D
  have hint_even : IntegrableOn (gEven g) unitSquare volume :=
    (integrable_map_measure (by rw [hmp2D.map_eq]; exact hg_int.1) hmp2D.measurable.aemeasurable).mp
      (by rw [hmp2D.map_eq]; exact hg_int)
  have hmap_int : ∫ u in unitSquare, gEven g u = ∫ x in unitSquare, g x := by
    have h := integral_map hmp2D.measurable.aemeasurable (by rw [hmp2D.map_eq]; exact hg_int.1)
    rw [hmp2D.map_eq] at h; exact h.symm
  exact ⟨hint_even, hmap_int⟩

end

end SymmetryPhysics.QFT2D.Phi42D
