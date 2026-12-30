/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterWickShift
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDCore

/-!
# Single-Square Discrete Neumann Covariance and 4-Reflection Torus Representation

Constructs the single-square discrete Neumann precision and covariance matrices `sqNeuPrec`,
`sqNeuCov` on `Fin M × Fin M` (spacing `δ = 1 / M`) and establishes:

1. **General PSD Matrix Inversion (`posDef_inv_le_of_le`):**
   if `A₁, A₂` are real positive-definite matrices with `A₁ ≤ A₂`, then `A₂⁻¹ ≤ A₁⁻¹`.
2. **Single-Square Discrete Neumann Precision & Covariance (`sqNeuPrec_quadForm`,
   `sqNeuPrec_posDef`, `sqNeuCov_posDef`):** positive definiteness on `Fin M × Fin M`.
3. **Exact 4-Reflection Identity on `T²_{2, 2M}` (`latCov_reflect2D`,
   `sqNeuCov_eq_sum_reflections`):**
   `sqNeuCov M m x y = ∑ g : Bool × Bool, latCov 2 m (2 * M) (2 * M) (embedSq x) (reflect2D M g (embedSq y))`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. General PSD Matrix Inversion (`0 < A₁ ≤ A₂ ⇒ A₂⁻¹ ≤ A₁⁻¹`) -/

/-- **General PSD Matrix Inversion:** if `A₁, A₂` are real symmetric positive-definite matrices
with `(A₂ - A₁).PosSemidef`, then `(A₁⁻¹ - A₂⁻¹).PosSemidef`. -/
theorem posDef_inv_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₁ A₂ : Matrix ι ι ℝ} (h₁ : A₁.PosDef) (h₂ : A₂.PosDef) (hle : (A₂ - A₁).PosSemidef) :
    (A₁⁻¹ - A₂⁻¹).PosSemidef := by
  have h1inv : A₁ * A₁⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h₁.det_pos.ne')
  have h2inv : A₂ * A₂⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h₂.det_pos.ne')
  have hsymm : (A₁⁻¹ - A₂⁻¹).IsHermitian := by
    ext i j
    have h1s := congrFun (congrFun h₁.inv.isHermitian i) j
    have h2s := congrFun (congrFun h₂.inv.isHermitian i) j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, star_trivial] at h1s h2s ⊢
    exact congrArg₂ (· - ·) h1s h2s
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v => ?_
  let u : ι → ℝ := A₁⁻¹ *ᵥ v
  let w : ι → ℝ := A₂⁻¹ *ᵥ v
  let z : ι → ℝ := u - w
  have hA1u : A₁ *ᵥ u = v := by dsimp only [u]; rw [Matrix.mulVec_mulVec, h1inv, Matrix.one_mulVec]
  have hA2w : A₂ *ᵥ w = v := by dsimp only [w]; rw [Matrix.mulVec_mulVec, h2inv, Matrix.one_mulVec]
  have hz1 : 0 ≤ z ⬝ᵥ (A₁ *ᵥ z) := by
    simpa [star_trivial] using h₁.posSemidef.dotProduct_mulVec_nonneg z
  have hw2 : 0 ≤ w ⬝ᵥ ((A₂ - A₁) *ᵥ w) := by
    simpa [star_trivial] using hle.dotProduct_mulVec_nonneg w
  have hsymA1 : A₁ᵀ = A₁ := by
    ext i j; simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun h₁.isHermitian i) j
  have hcross : w ⬝ᵥ (A₁ *ᵥ u) = u ⬝ᵥ (A₁ *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymA1, dotProduct_comm]
  have hid : v ⬝ᵥ ((A₁⁻¹ - A₂⁻¹) *ᵥ v) = z ⬝ᵥ (A₁ *ᵥ z) + w ⬝ᵥ ((A₂ - A₁) *ᵥ w) := by
    have h1 : z ⬝ᵥ (A₁ *ᵥ z) = u ⬝ᵥ v - 2 * (w ⬝ᵥ v) + w ⬝ᵥ (A₁ *ᵥ w) := by
      dsimp only [z]
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, ← hcross, hA1u]; ring
    have h2 : w ⬝ᵥ ((A₂ - A₁) *ᵥ w) = w ⬝ᵥ v - w ⬝ᵥ (A₁ *ᵥ w) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hA2w]
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_comm v u, dotProduct_comm v w]
    change u ⬝ᵥ v - w ⬝ᵥ v = _; linarith
  rw [star_trivial, hid]; linarith

/-! ### 2. Single-Square Discrete Neumann Precision and Covariance Matrices -/

/-- Intra-square nearest-neighbor adjacency matrix on `Fin M × Fin M`. -/
def sqNeuAdj (M : ℕ) (x y : Fin M × Fin M) : ℝ :=
  (if x.1.1 + 1 = y.1.1 ∧ x.2 = y.2 then 1 else 0) +
  (if y.1.1 + 1 = x.1.1 ∧ x.2 = y.2 then 1 else 0) +
  (if x.1 = y.1 ∧ x.2.1 + 1 = y.2.1 then 1 else 0) +
  (if x.1 = y.1 ∧ y.2.1 + 1 = x.2.1 then 1 else 0)

theorem sqNeuAdj_nonneg (M : ℕ) (x y : Fin M × Fin M) : 0 ≤ sqNeuAdj M x y := by
  unfold sqNeuAdj; positivity

theorem sqNeuAdj_symm (M : ℕ) (x y : Fin M × Fin M) : sqNeuAdj M x y = sqNeuAdj M y x := by
  unfold sqNeuAdj; simp only [eq_comm]; ring

/-- Intra-square degree `∑_y sqNeuAdj M x y` at site `x ∈ Fin M × Fin M`. -/
def sqNeuDeg (M : ℕ) (x : Fin M × Fin M) : ℝ := ∑ y : Fin M × Fin M, sqNeuAdj M x y

/-- Single-square discrete Neumann precision matrix `δ² (-Δ_{Neu} + m²)` on `Fin M × Fin M`
at spacing `δ = (M : ℝ)⁻¹`. -/
def sqNeuPrec (M : ℕ) (m : ℝ) : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ :=
  Matrix.of fun x y => (if x = y then sqNeuDeg M x + ((M : ℝ)⁻¹) ^ 2 * m ^ 2 else 0) - sqNeuAdj M x y

theorem sqNeuPrec_isSymm (M : ℕ) (m : ℝ) : (sqNeuPrec M m).IsSymm := by
  ext x y; simp only [Matrix.transpose_apply, sqNeuPrec, Matrix.of_apply, sqNeuAdj_symm]
  congr 1; by_cases h : x = y
  · subst h; rfl
  · simp [h, Ne.symm h]

theorem sqNeuPrec_quadForm (M : ℕ) (m : ℝ) (u : Fin M × Fin M → ℝ) :
    u ⬝ᵥ (sqNeuPrec M m *ᵥ u) =
      ((M : ℝ)⁻¹) ^ 2 * m ^ 2 * ∑ x : Fin M × Fin M, (u x) ^ 2 +
        (1 / 2 : ℝ) * ∑ x : Fin M × Fin M, ∑ y : Fin M × Fin M, sqNeuAdj M x y * (u x - u y) ^ 2 := by
  have h1 : u ⬝ᵥ (sqNeuPrec M m *ᵥ u) =
      ((M : ℝ)⁻¹) ^ 2 * m ^ 2 * ∑ x, (u x) ^ 2 +
        ∑ x, sqNeuDeg M x * (u x) ^ 2 - ∑ x, ∑ y, sqNeuAdj M x y * u x * u y := by
    simp only [dotProduct, Matrix.mulVec, sqNeuPrec, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      mul_sub, ite_mul, zero_mul]
    have hdiag : ∑ x : Fin M × Fin M, u x * ∑ y : Fin M × Fin M,
          (if x = y then (sqNeuDeg M x + ((M : ℝ)⁻¹) ^ 2 * m ^ 2) * u y else 0) =
        ((M : ℝ)⁻¹) ^ 2 * m ^ 2 * ∑ x, (u x) ^ 2 + ∑ x, sqNeuDeg M x * (u x) ^ 2 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hoff : ∑ x : Fin M × Fin M, u x * ∑ y : Fin M × Fin M, sqNeuAdj M x y * u y =
        ∑ x : Fin M × Fin M, ∑ y : Fin M × Fin M, sqNeuAdj M x y * u x * u y :=
      Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hdiag, hoff]
  have hsym : ∑ x : Fin M × Fin M, ∑ y : Fin M × Fin M, sqNeuAdj M x y * (u y) ^ 2 =
      ∑ x : Fin M × Fin M, sqNeuDeg M x * (u x) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold sqNeuDeg; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [sqNeuAdj_symm]
  have hdeg : ∑ x : Fin M × Fin M, ∑ y : Fin M × Fin M, sqNeuAdj M x y * (u x) ^ 2 =
      ∑ x : Fin M × Fin M, sqNeuDeg M x * (u x) ^ 2 :=
    Finset.sum_congr rfl fun x _ => by unfold sqNeuDeg; rw [Finset.sum_mul]
  have hgrad : ∑ x : Fin M × Fin M, ∑ y : Fin M × Fin M, sqNeuAdj M x y * (u x - u y) ^ 2 =
      2 * ∑ x, sqNeuDeg M x * (u x) ^ 2 - 2 * ∑ x, ∑ y, sqNeuAdj M x y * u x * u y := by
    have hexp : ∀ x y : Fin M × Fin M, sqNeuAdj M x y * (u x - u y) ^ 2 =
        sqNeuAdj M x y * (u x) ^ 2 + sqNeuAdj M x y * (u y) ^ 2 - 2 * (sqNeuAdj M x y * u x * u y) := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hdeg, hsym]; ring
  rw [h1, hgrad]; ring

theorem sqNeuPrec_posDef {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) : (sqNeuPrec M m).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (sqNeuPrec_isSymm M m) fun u hu => ?_
  rw [star_trivial, sqNeuPrec_quadForm]
  have hsum_pos : 0 < ∑ x : Fin M × Fin M, (u x) ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x₀, Finset.mem_univ _, sq_pos_of_ne_zero hx₀⟩
  have hgrad_nn : 0 ≤ (1 / 2 : ℝ) * ∑ x, ∑ y, sqNeuAdj M x y * (u x - u y) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (sqNeuAdj_nonneg M x y) (sq_nonneg _))
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdm : 0 < ((M : ℝ)⁻¹) ^ 2 * m ^ 2 := by positivity
  linarith [mul_pos hdm hsum_pos]

/-- Single-square discrete Neumann covariance matrix `C_{Neu, M} = (sqNeuPrec M m)⁻¹`. -/
def sqNeuCov (M : ℕ) (m : ℝ) : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ := (sqNeuPrec M m)⁻¹

theorem sqNeuPrec_mul_cov {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) :
    sqNeuPrec M m * sqNeuCov M m = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (sqNeuPrec_posDef hM hm).det_pos.ne')

theorem sqNeuCov_posDef {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) : (sqNeuCov M m).PosDef :=
  (sqNeuPrec_posDef hM hm).inv

/-! ### 3. Exact 4-Reflection Representation of `sqNeuCov M m` on `T²_{2, 2M}` -/

/-- Upper-left quadrant embedding `Fin M × Fin M → Fin (2 * M) × Fin (2 * M)`. -/
def embedSq {M : ℕ} (x : Fin M × Fin M) : Fin (2 * M) × Fin (2 * M) :=
  (⟨x.1.1, by omega⟩, ⟨x.2.1, by omega⟩)

/-- 1D midpoint reflection `i ↦ 2 M - 1 - i` (when `b = true`) on `Fin (2 * M)`. -/
def reflect1D (M : ℕ) (b : Bool) (i : Fin (2 * M)) : Fin (2 * M) :=
  if b then ⟨2 * M - 1 - i.1, by omega⟩ else i

/-- 2D reflection group `G₄ = Bool × Bool` acting on `Fin (2 * M) × Fin (2 * M)`. -/
def reflect2D (M : ℕ) (g : Bool × Bool) (z : Fin (2 * M) × Fin (2 * M)) : Fin (2 * M) × Fin (2 * M) :=
  (reflect1D M g.1 z.1, reflect1D M g.2 z.2)

theorem reflect1D_invol (M : ℕ) (b : Bool) (i : Fin (2 * M)) :
    reflect1D M b (reflect1D M b i) = i := by
  cases b <;> ext <;> simp [reflect1D]; omega

theorem reflect2D_invol (M : ℕ) (g : Bool × Bool) (z : Fin (2 * M) × Fin (2 * M)) :
    reflect2D M g (reflect2D M g z) = z :=
  Prod.ext (reflect1D_invol M g.1 z.1) (reflect1D_invol M g.2 z.2)

theorem reflect2D_comp (M : ℕ) (g₁ g₂ : Bool × Bool) (z : Fin (2 * M) × Fin (2 * M)) :
    reflect2D M g₁ (reflect2D M g₂ z) = reflect2D M (xor g₁.1 g₂.1, xor g₁.2 g₂.2) z := by
  rcases g₁ with ⟨a₁, b₁⟩; rcases g₂ with ⟨a₂, b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> ext <;> simp [reflect2D, reflect1D] <;> omega

theorem embedSq_eq_reflect2D_iff {M : ℕ} (g : Bool × Bool) (x y : Fin M × Fin M) :
    embedSq x = reflect2D M g (embedSq y) ↔ g = (false, false) ∧ x = y := by
  rcases g with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;>
    simp only [embedSq, reflect2D, reflect1D, Prod.ext_iff, Fin.ext_iff, Bool.true_eq_false,
      Bool.false_eq_true, ↓reduceIte, false_and, true_and, iff_false, not_and]
  · intro _ h2; omega
  · intro h1 _; omega
  · intro h1 _; omega

/-- 1D frequency flip under `reflect1D` (uses `negMod1D` to stay inside `latFreq1D (2 * M)`). -/
def flipFreq1D (N : ℕ) (b : Bool) (a : ℤ) : ℤ := if b then negMod1D N a else a

def flipFreq2D (N : ℕ) (g : Bool × Bool) (k : ℤ × ℤ) : ℤ × ℤ :=
  (flipFreq1D N g.1 k.1, flipFreq1D N g.2 k.2)

theorem flipFreq2D_mem_cutoff {N K : ℕ} (g : Bool × Bool) {k : ℤ × ℤ} (hk : k ∈ latCutoffModes N K) :
    flipFreq2D N g k ∈ latCutoffModes N K := by
  rcases g with ⟨b₁, b₂⟩
  rcases Finset.mem_inter.mp hk with ⟨hkF, hkB⟩
  simp only [latFreq2D, box2D, Finset.mem_product, Finset.mem_Icc] at hkF hkB
  refine Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
  · cases b₁ <;> [exact hkF.1; exact negMod1D_mem_latFreq1D hkF.1]
  · cases b₂ <;> [exact hkF.2; exact negMod1D_mem_latFreq1D hkF.2]
  · cases b₁
    · exact Finset.mem_Icc.mpr hkB.1
    · simp only [flipFreq2D, flipFreq1D, ↓reduceIte, negMod1D, Finset.mem_Icc]; split_ifs <;> omega
  · cases b₂
    · exact Finset.mem_Icc.mpr hkB.2
    · simp only [flipFreq2D, flipFreq1D, ↓reduceIte, negMod1D, Finset.mem_Icc]; split_ifs <;> omega

theorem flipFreq2D_invol {N : ℕ} (g : Bool × Bool) {k : ℤ × ℤ} (hk : k ∈ latFreq2D N) :
    flipFreq2D N g (flipFreq2D N g k) = k := by
  simp only [latFreq2D, Finset.mem_product] at hk
  rcases g with ⟨b₁, b₂⟩; ext
  · cases b₁ <;> [rfl; exact negMod1D_negMod1D hk.1]
  · cases b₂ <;> [rfl; exact negMod1D_negMod1D hk.2]

theorem latTorusEig_flipFreq2D {L : ℝ} (hL : L ≠ 0) (m : ℝ) (N : ℕ) (g : Bool × Bool) (k : ℤ × ℤ) :
    latTorusEig L m N (flipFreq2D N g k) = latTorusEig L m N k := by
  have h1d : ∀ (b : Bool) (a : ℤ),
      Real.sin (Real.pi * (flipFreq1D N b a : ℝ) / (N : ℝ)) ^ 2 = Real.sin (Real.pi * (a : ℝ) / (N : ℝ)) ^ 2 := fun b a => by
    cases b
    · rfl
    · simp only [flipFreq1D, ↓reduceIte, negMod1D]; split_ifs
      · rfl
      · push_cast; rw [show Real.pi * -(a : ℝ) / (N : ℝ) = -(Real.pi * (a : ℝ) / (N : ℝ)) by ring,
          Real.sin_neg, neg_sq]
  rw [latTorusEig_eq hL, latTorusEig_eq hL]; simp only [flipFreq2D, h1d]

/-- **Reflection invariance of `latCov 2 m (2 * M) K` under `G₄` (for every cutoff `K`).** -/
theorem latCov_reflect2D {M : ℕ} (hM : 1 ≤ M) (m : ℝ) (K : ℕ) (g : Bool × Bool)
    (z₁ z₂ : Fin (2 * M) × Fin (2 * M)) :
    latCov 2 m (2 * M) K (reflect2D M g z₁) (reflect2D M g z₂) = latCov 2 m (2 * M) K z₁ z₂ := by
  have hN : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by positivity
  unfold latCov
  refine Finset.sum_nbij (flipFreq2D (2 * M) g)
    (fun _ hk => flipFreq2D_mem_cutoff g hk)
    (fun a ha b hb h => by
      have := congrArg (flipFreq2D (2 * M) g) h
      rwa [flipFreq2D_invol g (Finset.mem_inter.mp ha).1, flipFreq2D_invol g (Finset.mem_inter.mp hb).1] at this)
    (fun k hk => ⟨flipFreq2D (2 * M) g k, Finset.mem_coe.mpr (flipFreq2D_mem_cutoff g hk),
      flipFreq2D_invol g (Finset.mem_inter.mp hk).1⟩)
    fun k _ => ?_
  rw [latTorusEig_flipFreq2D (by norm_num) m (2 * M) g k]
  congr 1
  have h1d : ∀ (b : Bool) (a : ℤ) (i j : Fin (2 * M)),
      ∃ q : ℤ, 2 * Real.pi * ((a : ℝ) * ((reflect1D M b i).1 : ℝ) - (a : ℝ) * ((reflect1D M b j).1 : ℝ)) / ((2 * M : ℕ) : ℝ) =
        2 * Real.pi * ((flipFreq1D (2 * M) b a : ℝ) * (i.1 : ℝ) - (flipFreq1D (2 * M) b a : ℝ) * (j.1 : ℝ)) / ((2 * M : ℕ) : ℝ) +
          (q : ℝ) * (2 * Real.pi) := fun b a i j => by
    cases b
    · exact ⟨0, by simp [reflect1D, flipFreq1D]⟩
    · simp only [reflect1D, flipFreq1D, ↓reduceIte, negMod1D]
      have hcast_i : ((2 * M - 1 - i.1 : ℕ) : ℝ) = ((2 * M : ℕ) : ℝ) - 1 - (i.1 : ℝ) := by
        have : 2 * M - 1 - i.1 + 1 + i.1 = 2 * M := by omega
        have hR : ((2 * M - 1 - i.1 : ℕ) : ℝ) + 1 + (i.1 : ℝ) = ((2 * M : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hcast_j : ((2 * M - 1 - j.1 : ℕ) : ℝ) = ((2 * M : ℕ) : ℝ) - 1 - (j.1 : ℝ) := by
        have : 2 * M - 1 - j.1 + 1 + j.1 = 2 * M := by omega
        have hR : ((2 * M - 1 - j.1 : ℕ) : ℝ) + 1 + (j.1 : ℝ) = ((2 * M : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      split_ifs with hnyq
      · rcases hnyq with ⟨ha, _⟩
        refine ⟨(i.1 : ℤ) - (j.1 : ℤ), ?_⟩
        have haR : (a : ℝ) = -(M : ℝ) := by
          have : (2 * M) / 2 = M := by omega
          rw [this] at ha; exact_mod_cast ha
        rw [hcast_i, hcast_j, haR]; push_cast; field_simp [hN.ne']; ring
      · refine ⟨0, ?_⟩
        rw [hcast_i, hcast_j]; push_cast; field_simp [hN.ne']; ring
  obtain ⟨q₁, hq₁⟩ := h1d g.1 k.1 z₁.1 z₂.1
  obtain ⟨q₂, hq₂⟩ := h1d g.2 k.2 z₁.2 z₂.2
  have hph : latPhase (2 * M) k (reflect2D M g z₁) - latPhase (2 * M) k (reflect2D M g z₂) =
      (latPhase (2 * M) (flipFreq2D (2 * M) g k) z₁ - latPhase (2 * M) (flipFreq2D (2 * M) g k) z₂) +
        ((q₁ + q₂ : ℤ) : ℝ) * (2 * Real.pi) := by
    unfold latPhase reflect2D flipFreq2D; dsimp only
    have hL : 2 * Real.pi * ((k.1 : ℝ) * ((reflect1D M g.1 z₁.1).1 : ℝ) + (k.2 : ℝ) * ((reflect1D M g.2 z₁.2).1 : ℝ)) / ((2 * M : ℕ) : ℝ) -
        2 * Real.pi * ((k.1 : ℝ) * ((reflect1D M g.1 z₂.1).1 : ℝ) + (k.2 : ℝ) * ((reflect1D M g.2 z₂.2).1 : ℝ)) / ((2 * M : ℕ) : ℝ) =
      2 * Real.pi * ((k.1 : ℝ) * ((reflect1D M g.1 z₁.1).1 : ℝ) - (k.1 : ℝ) * ((reflect1D M g.1 z₂.1).1 : ℝ)) / ((2 * M : ℕ) : ℝ) +
      2 * Real.pi * ((k.2 : ℝ) * ((reflect1D M g.2 z₁.2).1 : ℝ) - (k.2 : ℝ) * ((reflect1D M g.2 z₂.2).1 : ℝ)) / ((2 * M : ℕ) : ℝ) := by ring
    rw [hL, hq₁, hq₂]; push_cast; ring
  rw [hph, Real.cos_add_int_mul_two_pi]

/-- **Exact 4-Reflection Single-Square Discrete Neumann Covariance Identity:**
`sqNeuCov M m x y = ∑ g : Bool × Bool, latCov 2 m (2 * M) (2 * M) (embedSq x) (reflect2D M g (embedSq y))`. -/
theorem sqNeuCov_eq_sum_reflections {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    (x y : Fin M × Fin M) :
    sqNeuCov M m x y =
      ∑ g : Bool × Bool, latCov 2 m (2 * M) (2 * M) (embedSq x) (reflect2D M g (embedSq y)) := by
  have h2M : 1 ≤ 2 * M := by omega
  let Mref : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ :=
    Matrix.of fun a b => ∑ g : Bool × Bool, latCov 2 m (2 * M) (2 * M) (embedSq a) (reflect2D M g (embedSq b))
  have hsp : latSpacing 2 (2 * M) = (M : ℝ)⁻¹ := by
    unfold latSpacing; push_cast; field_simp [(Nat.cast_pos.mpr hM).ne']
  have hmul : sqNeuPrec M m * Mref = 1 := by
    ext a b
    let w : Fin (2 * M) × Fin (2 * M) → ℝ := fun z =>
      ∑ g : Bool × Bool, latCov 2 m (2 * M) (2 * M) z (reflect2D M g (embedSq b))
    have hw_inv : ∀ g' : Bool × Bool, ∀ z, w (reflect2D M g' z) = w z := fun g' z => by
      dsimp only [w]
      refine Finset.sum_nbij (fun g => (xor g'.1 g.1, xor g'.2 g.2))
        (fun _ _ => Finset.mem_univ _)
        (fun g₁ _ g₂ _ h => by
          rcases g₁ with ⟨a₁, b₁⟩; rcases g₂ with ⟨a₂, b₂⟩; rcases g' with ⟨c₁, c₂⟩
          cases c₁ <;> cases c₂ <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all)
        (fun g _ => ⟨(xor g'.1 g.1, xor g'.2 g.2), Finset.mem_univ _, by
          rcases g with ⟨a₁, b₁⟩; rcases g' with ⟨c₁, c₂⟩
          cases c₁ <;> cases c₂ <;> cases a₁ <;> cases b₁ <;> rfl⟩)
        fun g _ => by
          rw [← latCov_reflect2D hM m (2 * M) g' (reflect2D M g' z), reflect2D_invol, reflect2D_comp]
    have hAw : (sqNeuPrec M m * Mref) a b = (latTorusPrecision 2 m (2 * M) h2M *ᵥ w) (embedSq a) := by
      have hLHS : (sqNeuPrec M m * Mref) a b =
          ((M : ℝ)⁻¹) ^ 2 * m ^ 2 * w (embedSq a) +
            ∑ c : Fin M × Fin M, sqNeuAdj M a c * (w (embedSq a) - w (embedSq c)) := by
        simp only [Matrix.mul_apply, sqNeuPrec, Mref, Matrix.of_apply, sub_mul, ite_mul, zero_mul,
          Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          sqNeuDeg, add_mul, Finset.sum_mul, mul_sub]
        change (∑ c, sqNeuAdj M a c * w (embedSq a)) + ((M : ℝ)⁻¹) ^ 2 * m ^ 2 * w (embedSq a) -
          ∑ c, sqNeuAdj M a c * w (embedSq c) = _
        ring
      have hRHS : (latTorusPrecision 2 m (2 * M) h2M *ᵥ w) (embedSq a) =
          ((M : ℝ)⁻¹) ^ 2 * m ^ 2 * w (embedSq a) +
            (w (embedSq a) - w (finInc h2M (embedSq a).1, (embedSq a).2)) +
            (w (embedSq a) - w (finDec h2M (embedSq a).1, (embedSq a).2)) +
            (w (embedSq a) - w ((embedSq a).1, finInc h2M (embedSq a).2)) +
            (w (embedSq a) - w ((embedSq a).1, finDec h2M (embedSq a).2)) := by
        rw [latTorusPrecision_mulVec, hsp]; ring
      rw [hLHS, hRHS]
      have hsum_split : ∑ c : Fin M × Fin M, sqNeuAdj M a c * (w (embedSq a) - w (embedSq c)) =
          (∑ c : Fin M × Fin M, if a.1.1 + 1 = c.1.1 ∧ a.2 = c.2 then w (embedSq a) - w (embedSq c) else 0) +
          (∑ c : Fin M × Fin M, if c.1.1 + 1 = a.1.1 ∧ a.2 = c.2 then w (embedSq a) - w (embedSq c) else 0) +
          (∑ c : Fin M × Fin M, if a.1 = c.1 ∧ a.2.1 + 1 = c.2.1 then w (embedSq a) - w (embedSq c) else 0) +
          (∑ c : Fin M × Fin M, if a.1 = c.1 ∧ c.2.1 + 1 = a.2.1 then w (embedSq a) - w (embedSq c) else 0) := by
        unfold sqNeuAdj; simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
      rw [hsum_split]
      have hd1 : (∑ c : Fin M × Fin M, if a.1.1 + 1 = c.1.1 ∧ a.2 = c.2 then w (embedSq a) - w (embedSq c) else 0) =
          w (embedSq a) - w (finInc h2M (embedSq a).1, (embedSq a).2) := by
        by_cases hlt : a.1.1 + 1 < M
        · let c₀ : Fin M × Fin M := (⟨a.1.1 + 1, hlt⟩, a.2)
          rw [Finset.sum_eq_single c₀
            (fun c _ hc => if_neg fun ⟨h1, h2⟩ => hc (Prod.ext (Fin.ext (by dsimp [c₀]; omega)) h2.symm))
            (fun h => (h (Finset.mem_univ _)).elim), if_pos ⟨rfl, rfl⟩]
          congr 2; ext <;> simp [c₀, embedSq, finInc, Nat.mod_eq_of_lt (by omega : a.1.1 + 1 < 2 * M)]
        · rw [Finset.sum_eq_zero fun c _ => if_neg fun ⟨h1, _⟩ => by omega]
          have hfin : (finInc h2M (embedSq a).1, (embedSq a).2) = reflect2D M (true, false) (embedSq a) := by
            ext <;> simp [embedSq, finInc, reflect2D, reflect1D, Nat.mod_eq_of_lt (by omega : a.1.1 + 1 < 2 * M)]; omega
          rw [hfin, hw_inv (true, false), sub_self]
      have hd2 : (∑ c : Fin M × Fin M, if c.1.1 + 1 = a.1.1 ∧ a.2 = c.2 then w (embedSq a) - w (embedSq c) else 0) =
          w (embedSq a) - w (finDec h2M (embedSq a).1, (embedSq a).2) := by
        by_cases hpos : 0 < a.1.1
        · let c₀ : Fin M × Fin M := (⟨a.1.1 - 1, by omega⟩, a.2)
          rw [Finset.sum_eq_single c₀
            (fun c _ hc => if_neg fun ⟨h1, h2⟩ => hc (Prod.ext (Fin.ext (by dsimp [c₀]; omega)) h2.symm))
            (fun h => (h (Finset.mem_univ _)).elim), if_pos ⟨by simp [c₀]; omega, rfl⟩]
          congr 2; ext
          · simp only [c₀, embedSq, finDec]
            rw [show a.1.1 + 2 * M - 1 = (a.1.1 - 1) + 2 * M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · rfl
        · rw [Finset.sum_eq_zero fun c _ => if_neg fun ⟨h1, _⟩ => by omega]
          have hfin : (finDec h2M (embedSq a).1, (embedSq a).2) = reflect2D M (true, false) (embedSq a) := by
            ext
            · simp only [embedSq, finDec, reflect2D, reflect1D, ↓reduceIte]
              have ha0 : a.1.1 = 0 := by omega
              rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            · rfl
          rw [hfin, hw_inv (true, false), sub_self]
      have hd3 : (∑ c : Fin M × Fin M, if a.1 = c.1 ∧ a.2.1 + 1 = c.2.1 then w (embedSq a) - w (embedSq c) else 0) =
          w (embedSq a) - w ((embedSq a).1, finInc h2M (embedSq a).2) := by
        by_cases hlt : a.2.1 + 1 < M
        · let c₀ : Fin M × Fin M := (a.1, ⟨a.2.1 + 1, hlt⟩)
          rw [Finset.sum_eq_single c₀
            (fun c _ hc => if_neg fun ⟨h1, h2⟩ => hc (Prod.ext h1.symm (Fin.ext (by dsimp [c₀]; omega))))
            (fun h => (h (Finset.mem_univ _)).elim), if_pos ⟨rfl, rfl⟩]
          congr 2; ext <;> simp [c₀, embedSq, finInc, Nat.mod_eq_of_lt (by omega : a.2.1 + 1 < 2 * M)]
        · rw [Finset.sum_eq_zero fun c _ => if_neg fun ⟨_, h2⟩ => by omega]
          have hfin : ((embedSq a).1, finInc h2M (embedSq a).2) = reflect2D M (false, true) (embedSq a) := by
            ext <;> simp [embedSq, finInc, reflect2D, reflect1D, Nat.mod_eq_of_lt (by omega : a.2.1 + 1 < 2 * M)]; omega
          rw [hfin, hw_inv (false, true), sub_self]
      have hd4 : (∑ c : Fin M × Fin M, if a.1 = c.1 ∧ c.2.1 + 1 = a.2.1 then w (embedSq a) - w (embedSq c) else 0) =
          w (embedSq a) - w ((embedSq a).1, finDec h2M (embedSq a).2) := by
        by_cases hpos : 0 < a.2.1
        · let c₀ : Fin M × Fin M := (a.1, ⟨a.2.1 - 1, by omega⟩)
          rw [Finset.sum_eq_single c₀
            (fun c _ hc => if_neg fun ⟨h1, h2⟩ => hc (Prod.ext h1.symm (Fin.ext (by dsimp [c₀]; omega))))
            (fun h => (h (Finset.mem_univ _)).elim), if_pos ⟨rfl, by simp [c₀]; omega⟩]
          congr 2; ext
          · rfl
          · simp only [c₀, embedSq, finDec]
            rw [show a.2.1 + 2 * M - 1 = (a.2.1 - 1) + 2 * M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [Finset.sum_eq_zero fun c _ => if_neg fun ⟨_, h2⟩ => by omega]
          have hfin : ((embedSq a).1, finDec h2M (embedSq a).2) = reflect2D M (false, true) (embedSq a) := by
            ext
            · rfl
            · simp only [embedSq, finDec, reflect2D, reflect1D, ↓reduceIte]
              have ha0 : a.2.1 = 0 := by omega
              rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          rw [hfin, hw_inv (false, true), sub_self]
      rw [hd1, hd2, hd3, hd4]; ring
    rw [hAw]
    have hTmul : (latTorusPrecision 2 m (2 * M) h2M *ᵥ w) (embedSq a) =
        ∑ g : Bool × Bool, (latTorusPrecision 2 m (2 * M) h2M * latTorusCovMat 2 m (2 * M)) (embedSq a) (reflect2D M g (embedSq b)) := by
      simp only [Matrix.mulVec, dotProduct, w, Matrix.mul_apply, latTorusCovMat, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hTmul, latTorusPrecision_mul_cov zero_lt_two hm h2M]
    simp only [Matrix.one_apply, embedSq_eq_reflect2D_iff]
    rw [Finset.sum_eq_single (false, false) (fun g _ hg => if_neg fun h => hg h.1) (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  have heq : sqNeuCov M m = Mref := by
    have h1 := congrArg (sqNeuCov M m * ·) hmul
    unfold sqNeuCov at h1
    rw [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (sqNeuPrec_posDef hM hm).det_pos.ne'),
      Matrix.one_mul, Matrix.mul_one] at h1
    exact h1.symm
  exact congrFun (congrFun heq x) y

end

end SymmetryPhysics.QFT2D.Phi42D
