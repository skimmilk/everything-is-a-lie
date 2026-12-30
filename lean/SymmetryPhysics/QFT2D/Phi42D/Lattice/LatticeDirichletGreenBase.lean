/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletGreenMonotonicity
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.HeatKernelBounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Discrete 2D Lattice Free and Dirichlet Green Functions

Constructs the continuum-normalized 2D lattice massive Dirichlet Green function `G_{δ,Λ}` and free
infinite-lattice Green function `G_{δ,ℝ²}` for spacing `δ > 0` and mass `m > 0`:
1. Finite site sets `Λ_δ(Ω) = {x ∈ ℤ² | δ • x ∈ Ω}`, boundary `∂Λ`, `(-Δ_δ + m²)`, and `M_{δ,m,Λ} = δ²(-Δ_δ + m²)`.
2. Discrete maximum principle `discMaxPrinciple_le` / `discMaxPrinciple_abs`.
3. Killed-walk Neumann series `G_{δ,Λ} = M_{δ,m,Λ}⁻¹`, symmetry, nonnegativity, and region monotonicity.
4. Free lattice Green function `G_{δ,ℝ²}`, exact Fourier-to-walk identity, comparison
   `0 ≤ G_{δ,Ω₁} ≤ G_{δ,Ω₂} ≤ G_{δ,ℝ²}`, discrete harmonic correction `H_{δ,Λ}`, and Wick shift `δG_{δ,Λ}`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory Filter Set Topology

noncomputable section

/-! ### 1. Lattice Geometry, Finite Site Sets, and Discrete Massive Laplacian -/

/-- Embedding of `ℤ²` into `ℝ²` at lattice spacing `δ`. -/
def latticeScale (δ : ℝ) (x : ℤ × ℤ) : ℝ × ℝ := (δ * (x.1 : ℝ), δ * (x.2 : ℝ))
/-- Floor discretization `x ↦ (⌊x₁/δ⌋, ⌊x₂/δ⌋)` from `ℝ²` to `ℤ²`. -/
def latticeFloor (δ : ℝ) (x : ℝ × ℝ) : ℤ × ℤ := (⌊x.1 / δ⌋, ⌊x.2 / δ⌋)
/-- Euclidean norm on `ℝ × ℝ`. -/
def euclidNorm2D (x : ℝ × ℝ) : ℝ := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)

theorem euclidNorm2D_nonneg (x : ℝ × ℝ) : 0 ≤ euclidNorm2D x := Real.sqrt_nonneg _
theorem euclidNorm2D_sq (x : ℝ × ℝ) : (euclidNorm2D x) ^ 2 = x.1 ^ 2 + x.2 ^ 2 := Real.sq_sqrt (by positivity)
theorem euclidNorm2D_pos_iff (x : ℝ × ℝ) : 0 < euclidNorm2D x ↔ x ≠ (0, 0) := by
  unfold euclidNorm2D; rw [Real.sqrt_pos]; constructor
  · intro h hx; subst hx; norm_num at h
  · intro hx; by_contra hle; push Not at hle
    exact hx (Prod.ext (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]) (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]))
theorem euclidNorm2D_sub_latticeScale_floor_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ × ℝ) :
    euclidNorm2D (x.1 - (latticeScale δ (latticeFloor δ x)).1,
      x.2 - (latticeScale δ (latticeFloor δ x)).2) ≤ Real.sqrt 2 * δ := by
  have hc : ∀ t : ℝ, 0 ≤ t - δ * (⌊t / δ⌋ : ℝ) ∧ t - δ * (⌊t / δ⌋ : ℝ) < δ := fun t => by
    have h1 := mul_le_mul_of_nonneg_left (Int.floor_le (t / δ)) hδ.le
    have h2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (t / δ)) hδ
    rw [mul_div_cancel₀ _ hδ.ne'] at h1 h2; exact ⟨by linarith, by linarith⟩
  obtain ⟨h1a, h1b⟩ := hc x.1; obtain ⟨h2a, h2b⟩ := hc x.2
  unfold euclidNorm2D latticeScale latticeFloor; dsimp only
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith
/-- The four nearest-neighbor step vectors on `ℤ²`. -/
def nnDirs : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}
/-- Nearest-neighbor adjacency predicate on `ℤ²`. -/
def isNN (x y : ℤ × ℤ) : Prop := (x.1 - y.1, x.2 - y.2) ∈ nnDirs
instance (x y : ℤ × ℤ) : Decidable (isNN x y) := inferInstanceAs (Decidable (_ ∈ nnDirs))
theorem card_nnDirs : nnDirs.card = 4 := by decide
theorem isNN_symm {x y : ℤ × ℤ} (h : isNN x y) : isNN y x := by
  simp only [isNN, nnDirs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢; omega
theorem isNN_add_dir (x : ℤ × ℤ) {e : ℤ × ℤ} (he : e ∈ nnDirs) : isNN x (x + e) := by
  rcases e with ⟨e1, e2⟩
  simp only [isNN, nnDirs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.fst_add, Prod.snd_add] at he ⊢; omega
theorem sum_nnDirs (f : ℤ × ℤ → ℝ) : ∑ e ∈ nnDirs, f e = f (1, 0) + f (-1, 0) + f (0, 1) + f (0, -1) := by
  simp [nnDirs, add_assoc]
/-- Set of lattice sites whose `δ`-scaled positions lie in `Ω ⊆ ℝ²`. -/
def latticeSitesSet (δ : ℝ) (Ω : Set (ℝ × ℝ)) : Set (ℤ × ℤ) := {x : ℤ × ℤ | latticeScale δ x ∈ Ω}
theorem finite_latticeSitesSet {δ : ℝ} (hδ : 0 < δ) {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω) :
    (latticeSitesSet δ Ω).Finite := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : ℝ × ℝ)
  let N : ℤ := ⌈max R 0 / δ⌉
  refine ((Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).finite_toSet).subset fun x hx => ?_
  have hmem := Metric.mem_closedBall.mp (hR hx)
  rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hmem
  dsimp only [latticeScale] at hmem; rw [abs_mul, abs_mul, abs_of_pos hδ] at hmem
  have hbd : ∀ t : ℤ, δ * |(t : ℝ)| ≤ max R 0 → -N ≤ t ∧ t ≤ N := fun t ht => by
    have h2 := abs_le.mp (((le_div_iff₀ hδ).mpr (by linarith)).trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  exact ⟨hbd x.1 ((le_max_left _ _).trans (hmem.trans (le_max_left R 0))),
    hbd x.2 ((le_max_right _ _).trans (hmem.trans (le_max_left R 0)))⟩
/-- Finite lattice site set `Λ_δ(Ω) = {x ∈ ℤ² | δ • x ∈ Ω}` for bounded `Ω ⊆ ℝ²`. -/
def latticeSites (δ : ℝ) (Ω : Set (ℝ × ℝ)) : Finset (ℤ × ℤ) := by
  classical exact if h : (latticeSitesSet δ Ω).Finite then h.toFinset else ∅
theorem mem_latticeSites {δ : ℝ} (hδ : 0 < δ) {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω) {x : ℤ × ℤ} :
    x ∈ latticeSites δ Ω ↔ latticeScale δ x ∈ Ω := by
  unfold latticeSites; rw [dif_pos (finite_latticeSitesSet hδ hΩ)]; simp [latticeSitesSet]

theorem latticeSites_mono {δ : ℝ} (hδ : 0 < δ) {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    (h₁ : Bornology.IsBounded Ω₁) (h₂ : Bornology.IsBounded Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    latticeSites δ Ω₁ ⊆ latticeSites δ Ω₂ := fun _ hx => (mem_latticeSites hδ h₂).mpr (hsub ((mem_latticeSites hδ h₁).mp hx))
/-- Exterior lattice boundary `∂Λ = {z ∉ Λ | ∃ x ∈ Λ, z ~ x}` of a finite site set `Λ`. -/
def latticeBoundary (Λ : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := (Λ.biUnion fun x => nnDirs.image fun e => x + e) \ Λ
theorem add_dir_mem_or_boundary {Λ : Finset (ℤ × ℤ)} {x e : ℤ × ℤ} (hx : x ∈ Λ) (he : e ∈ nnDirs) :
    x + e ∈ Λ ∨ x + e ∈ latticeBoundary Λ := by
  by_cases h : x + e ∈ Λ
  · exact Or.inl h
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩, h⟩)
theorem mem_latticeBoundary_iff {Λ : Finset (ℤ × ℤ)} {z : ℤ × ℤ} :
    z ∈ latticeBoundary Λ ↔ z ∉ Λ ∧ ∃ x ∈ Λ, ∃ e ∈ nnDirs, x + e = z := by
  simp only [latticeBoundary, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image, and_comm]
/-- Pointwise discrete massive Laplacian `((-Δ_δ + m²) u)(x)` on `ℤ²`. -/
def discMassLap (δ m : ℝ) (u : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : ℝ :=
  (4 * δ⁻¹ ^ 2 + m ^ 2) * u x - δ⁻¹ ^ 2 * ∑ e ∈ nnDirs, u (x + e)
theorem discMassLap_sub (δ m : ℝ) (u v : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    discMassLap δ m (fun y => u y - v y) x = discMassLap δ m u x - discMassLap δ m v x := by
  unfold discMassLap; rw [Finset.sum_sub_distrib]; ring
theorem discMassLap_neg (δ m : ℝ) (u : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    discMassLap δ m (fun y => -u y) x = -discMassLap δ m u x := by
  unfold discMassLap; rw [Finset.sum_neg_distrib]; ring

/-- Nearest-neighbor adjacency matrix on `Λ`. -/
def latticeAdjMat (Λ : Finset (ℤ × ℤ)) : Matrix ↥Λ ↥Λ ℝ := Matrix.of fun x y => if isNN x.1 y.1 then 1 else 0
/-- Dimensionless discrete precision matrix `M_{δ,m,Λ} = δ² (-Δ_δ + m²) = (4 + δ² m²) I - A_Λ`. -/
def latticePrecMat (δ m : ℝ) (Λ : Finset (ℤ × ℤ)) : Matrix ↥Λ ↥Λ ℝ :=
  (4 + δ ^ 2 * m ^ 2) • (1 : Matrix ↥Λ ↥Λ ℝ) - latticeAdjMat Λ
/-- Discrete massive Laplacian matrix `(-Δ_δ + m²)_Λ = δ⁻² M_{δ,m,Λ}` with Dirichlet boundary. -/
def latticeLapMat (δ m : ℝ) (Λ : Finset (ℤ × ℤ)) : Matrix ↥Λ ↥Λ ℝ := (δ ^ 2)⁻¹ • latticePrecMat δ m Λ

private lemma sum_nn_sub_eq (Λ : Finset (ℤ × ℤ)) (x : ↥Λ) (g : ℤ × ℤ → ℝ) (hzero : ∀ z ∉ Λ, g z = 0) :
    ∑ y ∈ Finset.univ.filter (fun y : ↥Λ => isNN x.1 y.1), g y.1 = ∑ e ∈ nnDirs, g (x.1 + e) := by
  let f : ↥Λ → ℤ × ℤ := fun y => (y.1.1 - x.1.1, y.1.2 - x.1.2)
  have hnb : ∑ y ∈ Finset.univ.filter (fun y : ↥Λ => isNN x.1 y.1), g y.1 =
      ∑ e ∈ nnDirs.filter (fun e => x.1 + e ∈ Λ), g (x.1 + e) := by
    refine Finset.sum_nbij f ?_ ?_ ?_ ?_
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨isNN_symm hy, (show x.1 + f y = y.1 by ext <;> simp [f]) ▸ y.2⟩
    · intro y₁ _ y₂ _ h; apply Subtype.ext; ext
      · have h1 := congrArg Prod.fst h; simp only [f] at h1; omega
      · have h2 := congrArg Prod.snd h; simp only [f] at h2; omega
    · intro e he; simp only [Finset.mem_coe, Finset.mem_filter] at he
      exact ⟨⟨x.1 + e, he.2⟩, by simp [isNN_add_dir x.1 he.1], by ext <;> simp [f]⟩
    · intro y _; rw [show x.1 + f y = y.1 by ext <;> simp [f]]
  rw [hnb]; refine Finset.sum_subset (Finset.filter_subset _ _) fun e he he' => ?_
  simp only [Finset.mem_filter, not_and] at he'; exact hzero (x.1 + e) (he' he)

theorem latticePrecMat_mulVec_eq {δ m : ℝ} (hδ : 0 < δ) (Λ : Finset (ℤ × ℤ))
    (u : ℤ × ℤ → ℝ) (hzero : ∀ z ∉ Λ, u z = 0) (x : ↥Λ) :
    (latticePrecMat δ m Λ *ᵥ fun y : ↥Λ => u y.1) x = δ ^ 2 * discMassLap δ m u x.1 := by
  have hsum : (latticeAdjMat Λ *ᵥ fun y : ↥Λ => u y.1) x = ∑ e ∈ nnDirs, u (x.1 + e) := by
    simp only [Matrix.mulVec, dotProduct, latticeAdjMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]; exact sum_nn_sub_eq Λ x u hzero
  simp only [latticePrecMat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsum, discMassLap]; field_simp [hδ.ne']

/-! ### 2. Discrete Maximum Principle -/

/-- **One-sided Discrete Maximum Principle:** if `u ≤ B` on `∂Λ` and `((-Δ_δ + m²) u) ≤ F` on `Λ`,
then `u ≤ max B (F / m²)` on `Λ`. -/
theorem discMaxPrinciple_le {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (Λ : Finset (ℤ × ℤ))
    (u : ℤ × ℤ → ℝ) {B F : ℝ} (hB : ∀ z ∈ latticeBoundary Λ, u z ≤ B)
    (hF : ∀ x ∈ Λ, discMassLap δ m u x ≤ F) : ∀ x ∈ Λ, u x ≤ max B (F / m ^ 2) := by
  intro x hx; obtain ⟨x₀, hx₀Λ, hmax⟩ := Finset.exists_max_image Λ u ⟨x, hx⟩
  refine (hmax x hx).trans ?_; by_cases hle : u x₀ ≤ B
  · exact hle.trans (le_max_left _ _)
  · push Not at hle
    have hnn_le : ∑ e ∈ nnDirs, u (x₀ + e) ≤ 4 * u x₀ :=
      (Finset.sum_le_sum fun e he => (add_dir_mem_or_boundary hx₀Λ he).elim (hmax _) fun hbd =>
        (hB _ hbd).trans hle.le).trans_eq (by simp [card_nnDirs])
    have hlap := hF x₀ hx₀Λ; unfold discMassLap at hlap
    have hmul := mul_le_mul_of_nonneg_left hnn_le (by positivity : 0 ≤ δ⁻¹ ^ 2)
    exact ((le_div_iff₀ (sq_pos_of_pos hm)).mpr (by linarith)).trans (le_max_right _ _)

/-- **Two-sided Discrete Maximum Principle:** if `|u| ≤ B` on `∂Λ` and `|((-Δ_δ + m²) u)| ≤ F`
on `Λ`, then `|u| ≤ max B (F / m²)` on `Λ`. -/
theorem discMaxPrinciple_abs {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (Λ : Finset (ℤ × ℤ))
    (u : ℤ × ℤ → ℝ) {B F : ℝ} (hB : ∀ z ∈ latticeBoundary Λ, |u z| ≤ B)
    (hF : ∀ x ∈ Λ, |discMassLap δ m u x| ≤ F) : ∀ x ∈ Λ, |u x| ≤ max B (F / m ^ 2) := fun x hx =>
  abs_le.mpr ⟨by
    have h := discMaxPrinciple_le hδ hm Λ (fun y => -u y)
      (fun z hz => (neg_le_abs _).trans (hB z hz))
      (fun y hy => by rw [discMassLap_neg]; exact (neg_le_abs _).trans (hF y hy)) x hx; linarith,
    discMaxPrinciple_le hδ hm Λ u (fun z hz => (le_abs_self _).trans (hB z hz))
      (fun y hy => (le_abs_self _).trans (hF y hy)) x hx⟩

/-! ### 3. Killed Random-Walk Neumann Series and Discrete Dirichlet Green Function -/

/-- Number of `n`-step nearest-neighbor walks in `Λ` from `x` to `y`. -/
def walkCount (Λ : Finset (ℤ × ℤ)) : ℕ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ
  | 0, x, y => if x ∈ Λ ∧ x = y then 1 else 0
  | n + 1, x, y => if x ∈ Λ then ∑ e ∈ nnDirs, walkCount Λ n (x + e) y else 0

theorem walkCount_nonneg (Λ : Finset (ℤ × ℤ)) (n : ℕ) (x y : ℤ × ℤ) : 0 ≤ walkCount Λ n x y := by
  induction n generalizing x with
  | zero => unfold walkCount; split_ifs <;> norm_num
  | succ n ih => unfold walkCount; split_ifs; exacts [Finset.sum_nonneg fun e _ => ih (x + e), le_rfl]
theorem walkCount_le_four_pow (Λ : Finset (ℤ × ℤ)) (n : ℕ) (x y : ℤ × ℤ) : walkCount Λ n x y ≤ 4 ^ n := by
  induction n generalizing x with
  | zero => unfold walkCount; split_ifs <;> norm_num
  | succ n ih =>
    unfold walkCount; split_ifs
    · exact (Finset.sum_le_sum fun e _ => ih (x + e)).trans_eq (by simp [card_nnDirs, pow_succ, mul_comm])
    · positivity
theorem walkCount_eq_zero_of_notMem_left {Λ : Finset (ℤ × ℤ)} {x : ℤ × ℤ} (hx : x ∉ Λ) (n : ℕ) (y : ℤ × ℤ) :
    walkCount Λ n x y = 0 := by cases n <;> simp [walkCount, hx]
theorem walkCount_eq_zero_of_notMem_right {Λ : Finset (ℤ × ℤ)} {y : ℤ × ℤ} (hy : y ∉ Λ) (n : ℕ) (x : ℤ × ℤ) :
    walkCount Λ n x y = 0 := by
  induction n generalizing x with
  | zero => unfold walkCount; split_ifs with h; exacts [absurd (h.2 ▸ h.1) hy, rfl]
  | succ n ih => unfold walkCount; split_ifs; exacts [Finset.sum_eq_zero fun e _ => ih (x + e), rfl]
theorem walkCount_mono {Λ₁ Λ₂ : Finset (ℤ × ℤ)} (hsub : Λ₁ ⊆ Λ₂) (n : ℕ) (x y : ℤ × ℤ) :
    walkCount Λ₁ n x y ≤ walkCount Λ₂ n x y := by
  induction n generalizing x with
  | zero => unfold walkCount; split_ifs with h1 h2; exacts [le_rfl, absurd ⟨hsub h1.1, h1.2⟩ h2, by norm_num, le_rfl]
  | succ n ih =>
    unfold walkCount; split_ifs with h1 h2
    exacts [Finset.sum_le_sum fun e _ => ih (x + e), absurd (hsub h1) h2,
      Finset.sum_nonneg fun e _ => walkCount_nonneg Λ₂ n (x + e) y, le_rfl]

theorem walkCount_eq_adjMat_pow (Λ : Finset (ℤ × ℤ)) (n : ℕ) (x y : ↥Λ) :
    walkCount Λ n x.1 y.1 = (latticeAdjMat Λ ^ n) x y := by
  induction n generalizing x with
  | zero => by_cases h : x = y <;> simp [walkCount, x.2, h]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]; simp only [walkCount, x.2, ↓reduceIte]
    have hM : ∀ z : ↥Λ, latticeAdjMat Λ x z = if isNN x.1 z.1 then 1 else 0 := fun _ => rfl
    simp_rw [hM, ite_mul, one_mul, zero_mul, ← ih]; rw [← Finset.sum_filter]
    exact (sum_nn_sub_eq Λ x (fun z => walkCount Λ n z y.1) (fun z hz => walkCount_eq_zero_of_notMem_left hz n y.1)).symm

theorem walkCount_symm (Λ : Finset (ℤ × ℤ)) (n : ℕ) (x y : ℤ × ℤ) :
    walkCount Λ n x y = walkCount Λ n y x := by
  by_cases hx : x ∈ Λ <;> by_cases hy : y ∈ Λ
  · rw [walkCount_eq_adjMat_pow Λ n ⟨x, hx⟩ ⟨y, hy⟩, walkCount_eq_adjMat_pow Λ n ⟨y, hy⟩ ⟨x, hx⟩]
    have hsymm : (latticeAdjMat Λ)ᵀ = latticeAdjMat Λ := by
      ext a b; simp only [Matrix.transpose_apply, latticeAdjMat, Matrix.of_apply]
      by_cases h : isNN b.1 a.1
      · simp [h, isNN_symm h]
      · simp [h, show ¬isNN a.1 b.1 from fun h1 => h (isNN_symm h1)]
    exact congrArg (fun M : Matrix ↥Λ ↥Λ ℝ => M ⟨x, hx⟩ ⟨y, hy⟩) (by rw [Matrix.transpose_pow, hsymm] : ((latticeAdjMat Λ) ^ n)ᵀ = _).symm
  · rw [walkCount_eq_zero_of_notMem_right hy, walkCount_eq_zero_of_notMem_left hy]
  · rw [walkCount_eq_zero_of_notMem_left hx, walkCount_eq_zero_of_notMem_right hx]
  · rw [walkCount_eq_zero_of_notMem_left hx, walkCount_eq_zero_of_notMem_left hy]

/-- Continuum-normalized discrete Dirichlet Green function `G_{δ,Λ}(x, y) = ((δ²(-Δ_δ + m²))⁻¹)_{x,y}`. -/
def latticeDirichletGreen (δ m : ℝ) (Λ : Finset (ℤ × ℤ)) (x y : ℤ × ℤ) : ℝ :=
  ∑' n : ℕ, ((4 + δ ^ 2 * m ^ 2)⁻¹) ^ (n + 1) * walkCount Λ n x y
/-- Discrete Dirichlet Green function on a bounded region `Ω ⊆ ℝ²`. -/
def latticeDirichletGreenRegion (δ m : ℝ) (Ω : Set (ℝ × ℝ)) (x y : ℤ × ℤ) : ℝ :=
  latticeDirichletGreen δ m (latticeSites δ Ω) x y
theorem summable_walkCount_term {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (Λ : Finset (ℤ × ℤ)) (x y : ℤ × ℤ) :
    Summable (fun n : ℕ => ((4 + δ ^ 2 * m ^ 2)⁻¹) ^ (n + 1) * walkCount Λ n x y) := by
  let γ : ℝ := (4 + δ ^ 2 * m ^ 2)⁻¹
  have h4γ_lt : 4 * γ < 1 := by
    dsimp [γ]; rw [mul_inv_lt_iff₀ (by positivity)]; nlinarith [mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos hm)]
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (walkCount_nonneg Λ n x y))
    (fun n => (mul_le_mul_of_nonneg_left (walkCount_le_four_pow Λ n x y) (by positivity)).trans_eq (by rw [pow_succ', mul_pow]; ring))
    ((summable_geometric_of_lt_one (by positivity) h4γ_lt).mul_left γ)
theorem latticeDirichletGreen_nonneg {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (Λ : Finset (ℤ × ℤ)) (x y : ℤ × ℤ) :
    0 ≤ latticeDirichletGreen δ m Λ x y := tsum_nonneg fun n => mul_nonneg (by positivity) (walkCount_nonneg Λ n x y)
theorem latticeDirichletGreen_symm (δ m : ℝ) (Λ : Finset (ℤ × ℤ)) (x y : ℤ × ℤ) :
    latticeDirichletGreen δ m Λ x y = latticeDirichletGreen δ m Λ y x := tsum_congr fun n => by rw [walkCount_symm]
theorem latticeDirichletGreen_eq_zero_of_notMem_left (δ m : ℝ) {Λ : Finset (ℤ × ℤ)} {x : ℤ × ℤ} (hx : x ∉ Λ) (y : ℤ × ℤ) :
    latticeDirichletGreen δ m Λ x y = 0 := by simp [latticeDirichletGreen, walkCount_eq_zero_of_notMem_left hx]
theorem latticeDirichletGreen_mono {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) {Λ₁ Λ₂ : Finset (ℤ × ℤ)} (hsub : Λ₁ ⊆ Λ₂) (x y : ℤ × ℤ) :
    latticeDirichletGreen δ m Λ₁ x y ≤ latticeDirichletGreen δ m Λ₂ x y :=
  (summable_walkCount_term hδ hm Λ₁ x y).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (walkCount_mono hsub n x y) (by positivity)) (summable_walkCount_term hδ hm Λ₂ x y)
theorem latticeDirichletGreenRegion_mono {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    {Ω₁ Ω₂ : Set (ℝ × ℝ)} (h₁ : Bornology.IsBounded Ω₁) (h₂ : Bornology.IsBounded Ω₂) (hsub : Ω₁ ⊆ Ω₂) (x y : ℤ × ℤ) :
    latticeDirichletGreenRegion δ m Ω₁ x y ≤ latticeDirichletGreenRegion δ m Ω₂ x y :=
  latticeDirichletGreen_mono hδ hm (latticeSites_mono hδ h₁ h₂ hsub) x y

/-- Exact one-step discrete resolvent identity for `latticeDirichletGreen`. -/
theorem discMassLap_latticeDirichletGreen {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (Λ : Finset (ℤ × ℤ)) {x : ℤ × ℤ} (hx : x ∈ Λ) (y : ℤ × ℤ) :
    discMassLap δ m (fun z => latticeDirichletGreen δ m Λ z y) x = if x = y then δ⁻¹ ^ 2 else 0 := by
  let γ : ℝ := (4 + δ ^ 2 * m ^ 2)⁻¹
  have hrec : latticeDirichletGreen δ m Λ x y =
      γ * (if x = y then 1 else 0) + γ * ∑ e ∈ nnDirs, latticeDirichletGreen δ m Λ (x + e) y := by
    unfold latticeDirichletGreen; rw [(summable_walkCount_term hδ hm Λ x y).tsum_eq_zero_add]; congr 1
    · simp [walkCount, hx, γ]
    · change ∑' n, γ ^ (n + 1 + 1) * walkCount Λ (n + 1) x y = _
      simp_rw [show ∀ n, γ ^ (n + 1 + 1) * walkCount Λ (n + 1) x y = ∑ e ∈ nnDirs, γ * (γ ^ (n + 1) * walkCount Λ n (x + e) y) from
        fun n => by simp only [walkCount, hx, ↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [pow_succ']; ring]
      rw [Summable.tsum_finsetSum (fun e _ => (summable_walkCount_term hδ hm Λ (x + e) y).mul_left γ)]
      simp_rw [tsum_mul_left]; rw [← Finset.mul_sum]
  have hmul := congrArg ((4 + δ ^ 2 * m ^ 2) * ·) hrec
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity : (4 + δ ^ 2 * m ^ 2) ≠ 0), one_mul, one_mul] at hmul
  have hdiv := congrArg (δ⁻¹ ^ 2 * ·) (show (4 + δ ^ 2 * m ^ 2) * latticeDirichletGreen δ m Λ x y -
      ∑ e ∈ nnDirs, latticeDirichletGreen δ m Λ (x + e) y = if x = y then 1 else 0 by linarith)
  unfold discMassLap; split_ifs at hdiv ⊢ <;> (field_simp [hδ.ne'] at hdiv ⊢; linarith)
/-- Matrix of the discrete Dirichlet Green function restricted to `Λ`. -/
def latticeDirichletGreenMat (δ m : ℝ) (Λ : Finset (ℤ × ℤ)) : Matrix ↥Λ ↥Λ ℝ :=
  Matrix.of fun x y => latticeDirichletGreen δ m Λ x.1 y.1
/-- `latticeDirichletGreenMat δ m Λ` is the exact right inverse of `latticePrecMat δ m Λ`. -/
theorem latticePrecMat_mul_green {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (Λ : Finset (ℤ × ℤ)) :
    latticePrecMat δ m Λ * latticeDirichletGreenMat δ m Λ = 1 := by
  ext x y; change (latticePrecMat δ m Λ *ᵥ fun z : ↥Λ => latticeDirichletGreen δ m Λ z.1 y.1) x = _
  rw [latticePrecMat_mulVec_eq hδ Λ _ (fun z hz => latticeDirichletGreen_eq_zero_of_notMem_left δ m hz y.1) x,
    discMassLap_latticeDirichletGreen hδ hm Λ x.2 y.1, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp; field_simp [hδ.ne']
  · simp [h, show x.1 ≠ y.1 from fun h1 => h (Subtype.ext h1)]
/-- Exact matrix inverse identity `G_{δ,Λ} = (δ² (-Δ_δ + m²))⁻¹ = M_{δ,m,Λ}⁻¹`. -/
theorem latticeDirichletGreenMat_eq_inv {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (Λ : Finset (ℤ × ℤ)) :
    latticeDirichletGreenMat δ m Λ = (latticePrecMat δ m Λ)⁻¹ := by
  have hmul := latticePrecMat_mul_green hδ hm Λ
  have hdet : IsUnit (latticePrecMat δ m Λ).det := isUnit_iff_ne_zero.mpr fun h0 =>
    zero_ne_one (by have h1 := congrArg Matrix.det hmul; rwa [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1)
  rw [← Matrix.one_mul (latticeDirichletGreenMat δ m Λ), ← Matrix.nonsing_inv_mul _ hdet,
    Matrix.mul_assoc, hmul, Matrix.mul_one]

/-! ### 4. Free Infinite-Lattice Green Function and Harmonic Boundary Correction -/

/-- Lattice Laplacian Fourier symbol `4 (sin²(k₁/2) + sin²(k₂/2)) = 4 - 2 cos k₁ - 2 cos k₂`. -/
def latticeDisp (k : ℝ × ℝ) : ℝ := 4 * (Real.sin (k.1 / 2) ^ 2 + Real.sin (k.2 / 2) ^ 2)
theorem latticeDisp_nonneg (k : ℝ × ℝ) : 0 ≤ latticeDisp k := by unfold latticeDisp; positivity
theorem latticeDisp_eq_four_sub_cos (k : ℝ × ℝ) : latticeDisp k = 4 - 2 * Real.cos k.1 - 2 * Real.cos k.2 := by
  have hc : ∀ t : ℝ, Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := fun t => by
    have h1 := Real.cos_two_mul' (t / 2); rw [show 2 * (t / 2) = t by ring] at h1; linarith [Real.sin_sq_add_cos_sq (t / 2)]
  unfold latticeDisp; linarith [hc k.1, hc k.2]
/-- Free infinite-lattice massive Green function on `ℤ²` at spacing `δ > 0`, mass `m > 0`:
`G_{δ,ℝ²}(z) = (2π)⁻² ∫_{[-π,π]²} cos(k·z) / (4(sin²(k₁/2) + sin²(k₂/2)) + δ² m²) dk`. -/
def freeLatticeGreen (δ m : ℝ) (z : ℤ × ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 2 * ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
    Real.cos ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂) / (latticeDisp (k₁, k₂) + δ ^ 2 * m ^ 2)
/-- Number of `n`-step nearest-neighbor walks on `ℤ²` from `0` to `z`. -/
def freeWalkCount : ℕ → (ℤ × ℤ) → ℝ
  | 0, z => if z = (0 : ℤ × ℤ) then 1 else 0
  | n + 1, z => ∑ e ∈ nnDirs, freeWalkCount n (z + e)
theorem freeWalkCount_nonneg (n : ℕ) (z : ℤ × ℤ) : 0 ≤ freeWalkCount n z := by
  induction n generalizing z with
  | zero => unfold freeWalkCount; split_ifs <;> norm_num
  | succ n ih => exact Finset.sum_nonneg fun e _ => ih (z + e)
theorem freeWalkCount_le_four_pow (n : ℕ) (z : ℤ × ℤ) : freeWalkCount n z ≤ 4 ^ n := by
  induction n generalizing z with
  | zero => unfold freeWalkCount; split_ifs <;> norm_num
  | succ n ih => exact (Finset.sum_le_sum fun e _ => ih (z + e)).trans_eq (by simp [card_nnDirs, pow_succ, mul_comm])
theorem walkCount_le_freeWalkCount (Λ : Finset (ℤ × ℤ)) (n : ℕ) (x y : ℤ × ℤ) :
    walkCount Λ n x y ≤ freeWalkCount n (x - y) := by
  induction n generalizing x with
  | zero => unfold walkCount freeWalkCount; split_ifs with h1 h2; exacts [le_rfl, absurd (sub_eq_zero.mpr h1.2) h2, by norm_num, le_rfl]
  | succ n ih =>
    unfold walkCount freeWalkCount; split_ifs
    · exact Finset.sum_le_sum fun e _ => by rw [show (x - y) + e = (x + e) - y by ext <;> simp <;> ring]; exact ih (x + e)
    · exact Finset.sum_nonneg fun e _ => freeWalkCount_nonneg n ((x - y) + e)

private lemma integral_neg_pi_pi_trig (n : ℤ) :
    (∫ k in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * k) = if n = 0 then 2 * Real.pi else 0) ∧
    (∫ k in (-Real.pi)..Real.pi, Real.sin ((n : ℝ) * k) = 0) := by
  by_cases hn : n = 0
  · subst hn; exact ⟨by simp; ring, by simp⟩
  · have hne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hd : ∀ k, HasDerivAt (fun s => (n : ℝ) * s) (n : ℝ) k := fun k => by simpa using (hasDerivAt_id k).const_mul (n : ℝ)
    refine ⟨?_, ?_⟩
    · simp only [hn, ↓reduceIte]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Real.sin ((n : ℝ) * s) / (n : ℝ))
        (fun k _ => by simpa [mul_div_cancel_right₀ _ hne] using ((Real.hasDerivAt_sin _).comp k (hd k)).div_const (n : ℝ))
        ((by fun_prop : Continuous _).intervalIntegrable _ _), mul_neg, Real.sin_neg, Real.sin_int_mul_pi]; simp
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -Real.cos ((n : ℝ) * s) / (n : ℝ))
        (fun k _ => by simpa [neg_neg, mul_div_cancel_right₀ _ hne] using ((Real.hasDerivAt_cos _).comp k (hd k)).neg.div_const (n : ℝ))
        ((by fun_prop : Continuous _).intervalIntegrable _ _), mul_neg, Real.cos_neg]; ring

private lemma abs_double_integral_neg_pi_pi_le {F : ℝ × ℝ → ℝ} (hF : Continuous F) {M : ℝ}
    (hM : ∀ k₁ k₂, |F (k₁, k₂)| ≤ M) :
    |∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, F (k₁, k₂)| ≤ (2 * Real.pi) ^ 2 * M := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcont1 : Continuous (fun k₁ => ∫ k₂ in (-Real.pi)..Real.pi, F (k₁, k₂)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun k₁ k₂ => F (k₁, k₂)) hF (-Real.pi) Real.pi
  have hin : ∀ k₁, |∫ k₂ in (-Real.pi)..Real.pi, F (k₁, k₂)| ≤ (2 * Real.pi) * M := fun k₁ =>
    (intervalIntegral.abs_integral_le_integral_abs hle).trans
      ((intervalIntegral.integral_mono_on hle ((hF.comp (continuous_const.prodMk continuous_id)).abs.intervalIntegrable _ _)
        intervalIntegrable_const fun k₂ _ => hM k₁ k₂).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring))
  exact (intervalIntegral.abs_integral_le_integral_abs hle).trans
    ((intervalIntegral.integral_mono_on hle (hcont1.abs.intervalIntegrable _ _) intervalIntegrable_const fun k₁ _ => hin k₁).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring))

/-- Exact Fourier representation of `n`-step lattice walk counts on `ℤ²`. -/
theorem freeWalkCount_eq_fourier (n : ℕ) (z : ℤ × ℤ) :
    freeWalkCount n z = (2 * Real.pi)⁻¹ ^ 2 *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
        (2 * Real.cos k₁ + 2 * Real.cos k₂) ^ n * Real.cos ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂) := by
  induction n generalizing z with
  | zero =>
    simp only [freeWalkCount, pow_zero, one_mul]
    have hsplit : ∀ k₁ : ℝ, ∫ k₂ in (-Real.pi)..Real.pi, Real.cos ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂) =
        Real.cos ((z.1 : ℝ) * k₁) * (if z.2 = 0 then 2 * Real.pi else 0) := fun k₁ => by
      have hrew : (fun k₂ => Real.cos ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂)) =
          fun k₂ => Real.cos ((z.1 : ℝ) * k₁) * Real.cos ((z.2 : ℝ) * k₂) -
            Real.sin ((z.1 : ℝ) * k₁) * Real.sin ((z.2 : ℝ) * k₂) := funext fun k₂ => Real.cos_add _ _
      rw [hrew, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, (integral_neg_pi_pi_trig z.2).1, (integral_neg_pi_pi_trig z.2).2, mul_zero, sub_zero]
    simp_rw [hsplit]; rw [intervalIntegral.integral_mul_const, (integral_neg_pi_pi_trig z.1).1]
    by_cases h1 : z.1 = 0 <;> by_cases h2 : z.2 = 0
    · have hz : z = (0 : ℤ × ℤ) := Prod.ext h1 h2
      simp only [hz, ↓reduceIte, Prod.fst_zero, Prod.snd_zero]; field_simp [Real.pi_ne_zero]
    · simp [show z ≠ (0 : ℤ × ℤ) from fun h => h2 (congrArg Prod.snd h), h1, h2]
    · simp [show z ≠ (0 : ℤ × ℤ) from fun h => h1 (congrArg Prod.fst h), h1, h2]
    · simp [show z ≠ (0 : ℤ × ℤ) from fun h => h1 (congrArg Prod.fst h), h1, h2]
  | succ n ih =>
    unfold freeWalkCount; simp_rw [ih]; rw [← Finset.mul_sum]; congr 1
    rw [← intervalIntegral.integral_finsetSum fun e _ =>
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun k₁ k₂ => (2 * Real.cos k₁ + 2 * Real.cos k₂) ^ n *
          Real.cos ((((z + e).1 : ℤ) : ℝ) * k₁ + (((z + e).2 : ℤ) : ℝ) * k₂)) (by fun_prop) (-Real.pi) Real.pi).intervalIntegrable _ _]
    refine intervalIntegral.integral_congr fun k₁ _ => ?_
    rw [← intervalIntegral.integral_finsetSum fun e _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
    refine intervalIntegral.integral_congr fun k₂ _ => ?_
    rw [sum_nnDirs]; simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_one, Int.cast_neg, add_zero]
    have hcp : ∀ a b : ℝ, Real.cos (a + b) + Real.cos (a - b) = 2 * Real.cos b * Real.cos a := fun a b => by rw [Real.cos_add, Real.cos_sub]; ring
    have hc1 := hcp ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂) k₁
    have hc2 := hcp ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂) k₂
    rw [show ((z.1 : ℝ) + 1) * k₁ + (z.2 : ℝ) * k₂ = ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂) + k₁ by ring,
      show ((z.1 : ℝ) + -1) * k₁ + (z.2 : ℝ) * k₂ = ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂) - k₁ by ring,
      show (z.1 : ℝ) * k₁ + ((z.2 : ℝ) + 1) * k₂ = ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂) + k₂ by ring,
      show (z.1 : ℝ) * k₁ + ((z.2 : ℝ) + -1) * k₂ = ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂) - k₂ by ring, pow_succ]
    linear_combination (2 * Real.cos k₁ + 2 * Real.cos k₂) ^ n * (hc1 + hc2)

theorem summable_freeWalkCount_term {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (z : ℤ × ℤ) :
    Summable (fun n : ℕ => ((4 + δ ^ 2 * m ^ 2)⁻¹) ^ (n + 1) * freeWalkCount n z) := by
  let γ : ℝ := (4 + δ ^ 2 * m ^ 2)⁻¹
  have h4γ_lt : 4 * γ < 1 := by
    dsimp [γ]; rw [mul_inv_lt_iff₀ (by positivity)]; nlinarith [mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos hm)]
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (freeWalkCount_nonneg n z))
    (fun n => (mul_le_mul_of_nonneg_left (freeWalkCount_le_four_pow n z) (by positivity)).trans_eq (by rw [pow_succ', mul_pow]; ring))
    ((summable_geometric_of_lt_one (by positivity) h4γ_lt).mul_left γ)

/-- **Exact Fourier-to-Random-Walk Identity for `freeLatticeGreen`:**
`G_{δ,ℝ²}(z) = ∑_{n=0}^∞ (4 + δ² m²)^{-(n+1)} freeWalkCount n z`. -/
theorem freeLatticeGreen_eq_tsum_walkCount {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (z : ℤ × ℤ) :
    freeLatticeGreen δ m z = ∑' n : ℕ, ((4 + δ ^ 2 * m ^ 2)⁻¹) ^ (n + 1) * freeWalkCount n z := by
  let γ : ℝ := (4 + δ ^ 2 * m ^ 2)⁻¹
  have hγ_pos : 0 < γ := by positivity
  have h4γ_lt : 4 * γ < 1 := by
    dsimp [γ]; rw [mul_inv_lt_iff₀ (by positivity)]; nlinarith [mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos hm)]
  refine tendsto_nhds_unique ?_ (summable_freeWalkCount_term hδ hm z).hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h4γ_lt).mul_const (γ * (1 - 4 * γ)⁻¹))) ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_lt : (4 * γ) ^ N * (γ * (1 - 4 * γ)⁻¹) < ε := by
    have := hN₀ N hN; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  let A : ℝ × ℝ → ℝ := fun p => (∑ n ∈ Finset.range N, γ ^ (n + 1) * (2 * Real.cos p.1 + 2 * Real.cos p.2) ^ n) *
    Real.cos ((z.1 : ℝ) * p.1 + (z.2 : ℝ) * p.2)
  let B : ℝ × ℝ → ℝ := fun p => Real.cos ((z.1 : ℝ) * p.1 + (z.2 : ℝ) * p.2) / (latticeDisp p + δ ^ 2 * m ^ 2)
  have hcontA : Continuous A := by dsimp [A]; fun_prop
  have hcontB : Continuous B := (by fun_prop : Continuous _).div (by unfold latticeDisp; fun_prop)
    fun p => (add_pos_of_nonneg_of_pos (latticeDisp_nonneg p) (by positivity)).ne'
  have hpart : ∑ n ∈ Finset.range N, γ ^ (n + 1) * freeWalkCount n z =
      (2 * Real.pi)⁻¹ ^ 2 * ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, A (k₁, k₂) := by
    simp_rw [freeWalkCount_eq_fourier]
    have h1 : ∀ n : ℕ, γ ^ (n + 1) * ((2 * Real.pi)⁻¹ ^ 2 * ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
          (2 * Real.cos k₁ + 2 * Real.cos k₂) ^ n * Real.cos ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂)) =
        (2 * Real.pi)⁻¹ ^ 2 * ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
          (γ ^ (n + 1) * (2 * Real.cos k₁ + 2 * Real.cos k₂) ^ n) * Real.cos ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂) := fun n => by
      rw [← mul_assoc, mul_comm (γ ^ (n + 1)), mul_assoc]; congr 1
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun k₁ _ => ?_
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun k₂ _ => by ring
    simp_rw [h1]; rw [← Finset.mul_sum]; congr 1
    rw [← intervalIntegral.integral_finsetSum fun n _ =>
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun k₁ k₂ => (γ ^ (n + 1) * (2 * Real.cos k₁ + 2 * Real.cos k₂) ^ n) *
          Real.cos ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂)) (by fun_prop) (-Real.pi) Real.pi).intervalIntegrable _ _]
    refine intervalIntegral.integral_congr fun k₁ _ => ?_
    rw [← intervalIntegral.integral_finsetSum fun n _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
    exact intervalIntegral.integral_congr fun k₂ _ => by dsimp [A]; rw [Finset.sum_mul]
  have hdiff_eq : (∑ n ∈ Finset.range N, γ ^ (n + 1) * freeWalkCount n z) - freeLatticeGreen δ m z =
      (2 * Real.pi)⁻¹ ^ 2 * ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, (A (k₁, k₂) - B (k₁, k₂)) := by
    rw [hpart, freeLatticeGreen, ← mul_sub]; congr 1
    rw [← intervalIntegral.integral_sub
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun k₁ k₂ => A (k₁, k₂)) hcontA (-Real.pi) Real.pi).intervalIntegrable _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun k₁ k₂ => B (k₁, k₂)) hcontB (-Real.pi) Real.pi).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun k₁ _ =>
      (intervalIntegral.integral_sub
        ((hcontA.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-Real.pi) Real.pi)
        ((hcontB.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-Real.pi) Real.pi)).symm
  have hF_bd : ∀ k₁ k₂, |A (k₁, k₂) - B (k₁, k₂)| ≤ (4 * γ) ^ N * (γ * (1 - 4 * γ)⁻¹) := fun k₁ k₂ => by
    let r : ℝ := γ * (2 * Real.cos k₁ + 2 * Real.cos k₂)
    have hr_abs : |r| ≤ 4 * γ := by
      dsimp [r]; rw [abs_mul, abs_of_pos hγ_pos]
      have h1 := abs_add_le (2 * Real.cos k₁) (2 * Real.cos k₂)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      nlinarith [Real.abs_cos_le_one k₁, Real.abs_cos_le_one k₂]
    have h1mr : 0 < 1 - r := by linarith [le_abs_self r]
    have hgeom_eq : γ * (1 - r)⁻¹ = (latticeDisp (k₁, k₂) + δ ^ 2 * m ^ 2)⁻¹ := by
      have hden : (4 + δ ^ 2 * m ^ 2) * (1 - r) = latticeDisp (k₁, k₂) + δ ^ 2 * m ^ 2 := by
        rw [latticeDisp_eq_four_sub_cos]; dsimp [r, γ]; field_simp [(by positivity : (4 + δ ^ 2 * m ^ 2) ≠ 0)]; ring
      rw [← hden, mul_inv]
    have hsum_eq : ∑ n ∈ Finset.range N, γ ^ (n + 1) * (2 * Real.cos k₁ + 2 * Real.cos k₂) ^ n = γ * (1 - r ^ N) * (1 - r)⁻¹ := by
      have hgs : (∑ n ∈ Finset.range N, r ^ n) * (1 - r) = 1 - r ^ N := by linarith [geom_sum_mul_neg r N]
      have h1 : ∑ n ∈ Finset.range N, γ ^ (n + 1) * (2 * Real.cos k₁ + 2 * Real.cos k₂) ^ n = γ * ∑ n ∈ Finset.range N, r ^ n := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by dsimp [r]; rw [pow_succ', mul_pow]; ring
      rw [h1, ← hgs]; field_simp [h1mr.ne']
    have hF_rew : A (k₁, k₂) - B (k₁, k₂) = -(r ^ N * (γ * (1 - r)⁻¹) * Real.cos ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂)) := by
      dsimp only [A, B]; rw [hsum_eq, div_eq_mul_inv, ← hgeom_eq]; ring
    rw [hF_rew, abs_neg, abs_mul, abs_mul, abs_pow, abs_of_pos (mul_pos hγ_pos (inv_pos.mpr h1mr))]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hr_abs N)
        (mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by linarith [le_abs_self r])) hγ_pos.le) (by positivity) (by positivity))
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left (abs_double_integral_neg_pi_pi_le (F := fun p => A p - B p) (hcontA.sub hcontB) hF_bd) (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 2)
  have hcancel : (2 * Real.pi)⁻¹ ^ 2 * ((2 * Real.pi) ^ 2 * ((4 * γ) ^ N * (γ * (1 - 4 * γ)⁻¹))) = (4 * γ) ^ N * (γ * (1 - 4 * γ)⁻¹) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]
  exact (hmul.trans_eq hcancel).trans_lt hN_lt

theorem freeLatticeGreen_nonneg {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (z : ℤ × ℤ) : 0 ≤ freeLatticeGreen δ m z := by
  rw [freeLatticeGreen_eq_tsum_walkCount hδ hm z]; exact tsum_nonneg fun n => mul_nonneg (by positivity) (freeWalkCount_nonneg n z)
theorem freeLatticeGreen_le_zero {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (z : ℤ × ℤ) :
    freeLatticeGreen δ m z ≤ freeLatticeGreen δ m (0 : ℤ × ℤ) := by
  unfold freeLatticeGreen; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let f : ℤ × ℤ → ℝ × ℝ → ℝ := fun w p => Real.cos ((w.1 : ℝ) * p.1 + (w.2 : ℝ) * p.2) / (latticeDisp p + δ ^ 2 * m ^ 2)
  have hc : ∀ w, Continuous (f w) := fun w => (by fun_prop : Continuous _).div
    (by unfold latticeDisp; fun_prop) fun p => (add_pos_of_nonneg_of_pos (latticeDisp_nonneg p) (by positivity)).ne'
  refine intervalIntegral.integral_mono_on hle
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun k₁ k₂ => f z (k₁, k₂)) (hc z) (-Real.pi) Real.pi).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun k₁ k₂ => f 0 (k₁, k₂)) (hc 0) (-Real.pi) Real.pi).intervalIntegrable _ _)
    fun k₁ _ => intervalIntegral.integral_mono_on hle (((hc z).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (((hc 0).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) fun k₂ _ => by
        simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_mul, add_zero, Real.cos_zero]
        exact div_le_div_of_nonneg_right (Real.cos_le_one _) (add_pos_of_nonneg_of_pos (latticeDisp_nonneg (k₁, k₂)) (by positivity)).le
/-- **Exact Comparison Theorem:** `0 ≤ G_{δ,Λ}(x, y) ≤ G_{δ,ℝ²}(x - y)`. -/
theorem latticeDirichletGreen_le_free {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (Λ : Finset (ℤ × ℤ)) (x y : ℤ × ℤ) : latticeDirichletGreen δ m Λ x y ≤ freeLatticeGreen δ m (x - y) := by
  rw [freeLatticeGreen_eq_tsum_walkCount hδ hm (x - y)]
  exact (summable_walkCount_term hδ hm Λ x y).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (walkCount_le_freeWalkCount Λ n x y) (by positivity))
    (summable_freeWalkCount_term hδ hm (x - y))
/-- Exact discrete fundamental solution identity `((-Δ_δ + m²) G_{δ,ℝ²}(· - y))(x) = δ⁻² 1_{x=y}`. -/
theorem discMassLap_freeLatticeGreen {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (x y : ℤ × ℤ) :
    discMassLap δ m (fun z => freeLatticeGreen δ m (z - y)) x = if x = y then δ⁻¹ ^ 2 else 0 := by
  let γ : ℝ := (4 + δ ^ 2 * m ^ 2)⁻¹
  have hrec : freeLatticeGreen δ m (x - y) =
      γ * (if x = y then 1 else 0) + γ * ∑ e ∈ nnDirs, freeLatticeGreen δ m ((x + e) - y) := by
    rw [freeLatticeGreen_eq_tsum_walkCount hδ hm (x - y), (summable_freeWalkCount_term hδ hm (x - y)).tsum_eq_zero_add]; congr 1
    · simp [freeWalkCount, sub_eq_zero, γ]
    · change ∑' n, γ ^ (n + 1 + 1) * freeWalkCount (n + 1) (x - y) = _
      simp_rw [show ∀ n, γ ^ (n + 1 + 1) * freeWalkCount (n + 1) (x - y) =
          ∑ e ∈ nnDirs, γ * (γ ^ (n + 1) * freeWalkCount n ((x + e) - y)) from fun n => by
        simp only [freeWalkCount, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by rw [show (x - y) + e = (x + e) - y by ext <;> simp <;> ring, pow_succ']; ring]
      rw [Summable.tsum_finsetSum (fun e _ => (summable_freeWalkCount_term hδ hm ((x + e) - y)).mul_left γ)]
      simp_rw [tsum_mul_left, ← freeLatticeGreen_eq_tsum_walkCount hδ hm _]; rw [← Finset.mul_sum]
  have hmul := congrArg ((4 + δ ^ 2 * m ^ 2) * ·) hrec
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity : (4 + δ ^ 2 * m ^ 2) ≠ 0), one_mul, one_mul] at hmul
  have hdiv := congrArg (δ⁻¹ ^ 2 * ·) (show (4 + δ ^ 2 * m ^ 2) * freeLatticeGreen δ m (x - y) -
      ∑ e ∈ nnDirs, freeLatticeGreen δ m ((x + e) - y) = if x = y then 1 else 0 by linarith)
  unfold discMassLap; split_ifs at hdiv ⊢ <;> (field_simp [hδ.ne'] at hdiv ⊢; linarith)
/-- Discrete harmonic boundary correction `H_{δ,Λ}(x, y) := G_{δ,ℝ²}(x - y) - G_{δ,Λ}(x, y)`. -/
def latticeHarmonicCorr (δ m : ℝ) (Λ : Finset (ℤ × ℤ)) (x y : ℤ × ℤ) : ℝ :=
  freeLatticeGreen δ m (x - y) - latticeDirichletGreen δ m Λ x y
/-- Discrete Wick shift `δG_{δ,Λ}(x) := G_{δ,ℝ²}(0) - G_{δ,Λ}(x, x) = H_{δ,Λ}(x, x)`. -/
def latticeWickShift (δ m : ℝ) (Λ : Finset (ℤ × ℤ)) (x : ℤ × ℤ) : ℝ :=
  freeLatticeGreen δ m (0 : ℤ × ℤ) - latticeDirichletGreen δ m Λ x x
theorem latticeWickShift_eq_harmonicCorr (δ m : ℝ) (Λ : Finset (ℤ × ℤ)) (x : ℤ × ℤ) :
    latticeWickShift δ m Λ x = latticeHarmonicCorr δ m Λ x x := by simp [latticeWickShift, latticeHarmonicCorr]
theorem latticeHarmonicCorr_nonneg {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (Λ : Finset (ℤ × ℤ)) (x y : ℤ × ℤ) :
    0 ≤ latticeHarmonicCorr δ m Λ x y := sub_nonneg.mpr (latticeDirichletGreen_le_free hδ hm Λ x y)
theorem latticeWickShift_nonneg {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (Λ : Finset (ℤ × ℤ)) (x : ℤ × ℤ) :
    0 ≤ latticeWickShift δ m Λ x := by rw [latticeWickShift_eq_harmonicCorr]; exact latticeHarmonicCorr_nonneg hδ hm Λ x x
/-- `H_{δ,Λ}(·, y)` is discrete-harmonic inside `Λ`: `((-Δ_δ + m²) H_{δ,Λ}(·, y))(x) = 0`. -/
theorem discMassLap_latticeHarmonicCorr {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (Λ : Finset (ℤ × ℤ)) {x : ℤ × ℤ} (hx : x ∈ Λ) (y : ℤ × ℤ) :
    discMassLap δ m (fun z => latticeHarmonicCorr δ m Λ z y) x = 0 := by
  unfold latticeHarmonicCorr
  rw [discMassLap_sub, discMassLap_freeLatticeGreen hδ hm x y, discMassLap_latticeDirichletGreen hδ hm Λ hx y, sub_self]
/-- On `z ∉ Λ` (in particular `z ∈ ∂Λ`), `H_{δ,Λ}(z, y) = G_{δ,ℝ²}(z - y)`. -/
theorem latticeHarmonicCorr_of_notMem (δ m : ℝ) {Λ : Finset (ℤ × ℤ)} {z : ℤ × ℤ} (hz : z ∉ Λ) (y : ℤ × ℤ) :
    latticeHarmonicCorr δ m Λ z y = freeLatticeGreen δ m (z - y) := by
  simp [latticeHarmonicCorr, latticeDirichletGreen_eq_zero_of_notMem_left δ m hz y]
/-- Discrete maximum principle bound for `H_{δ,Λ}` in terms of boundary values of `G_{δ,ℝ²}`. -/
theorem latticeHarmonicCorr_le_of_boundary {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (Λ : Finset (ℤ × ℤ)) {x : ℤ × ℤ} (hx : x ∈ Λ) (y : ℤ × ℤ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ latticeBoundary Λ, freeLatticeGreen δ m (z - y) ≤ B) :
    latticeHarmonicCorr δ m Λ x y ≤ B := by
  have h := discMaxPrinciple_le hδ hm Λ (fun z => latticeHarmonicCorr δ m Λ z y) (B := B) (F := 0)
    (fun z hz => by rw [latticeHarmonicCorr_of_notMem δ m (mem_latticeBoundary_iff.mp hz).1 y]; exact hB z hz)
    (fun z hz => by rw [discMassLap_latticeHarmonicCorr hδ hm Λ hz y]) x hx
  simpa [zero_div, max_eq_left hB0] using h
/-- Discrete maximum principle bound for the discrete Wick shift `δG_{δ,Λ}(x)`. -/
theorem latticeWickShift_le_of_boundary {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (Λ : Finset (ℤ × ℤ)) {x : ℤ × ℤ} (hx : x ∈ Λ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ latticeBoundary Λ, freeLatticeGreen δ m (z - x) ≤ B) :
    latticeWickShift δ m Λ x ≤ B := by
  rw [latticeWickShift_eq_harmonicCorr]; exact latticeHarmonicCorr_le_of_boundary hδ hm Λ hx x hB0 hB

/-- Non-vacuous witness: on a single-site lattice `Λ = {(0, 0)}`, `G_{δ,Λ}(0, 0) = (4 + δ² m²)⁻¹ > 0`. -/
theorem latticeDirichletGreen_singleton_pos {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) :
    latticeDirichletGreen δ m {(0 : ℤ × ℤ)} (0 : ℤ × ℤ) (0 : ℤ × ℤ) = (4 + δ ^ 2 * m ^ 2)⁻¹ ∧
      0 < latticeDirichletGreen δ m {(0 : ℤ × ℤ)} (0 : ℤ × ℤ) (0 : ℤ × ℤ) := by
  have h1 : ∀ n : ℕ, walkCount {(0 : ℤ × ℤ)} (n + 1) (0 : ℤ × ℤ) (0 : ℤ × ℤ) = 0 := fun n => by
    simp only [walkCount, Finset.mem_singleton, ↓reduceIte]
    refine Finset.sum_eq_zero fun e he => walkCount_eq_zero_of_notMem_left ?_ n 0
    rcases e with ⟨e1, e2⟩
    simp only [nnDirs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
    simp only [Finset.mem_singleton, zero_add, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]; omega
  have heq : latticeDirichletGreen δ m {(0 : ℤ × ℤ)} 0 0 = (4 + δ ^ 2 * m ^ 2)⁻¹ := by
    unfold latticeDirichletGreen
    rw [(summable_walkCount_term hδ hm {(0 : ℤ × ℤ)} 0 0).tsum_eq_zero_add]
    simp_rw [h1]; simp [walkCount]
  exact ⟨heq, heq ▸ by positivity⟩

end

end SymmetryPhysics.QFT2D.Phi42D
