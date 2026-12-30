/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterNeumannBase

/-!
# Block-Diagonal Neumann Matrices on Unit-Square Unions and BKAR PSD Domination

Constructs the block-diagonal Neumann precision and covariance matrices `blockNeuPrec`,
`blockNeuCov` on any finite union `unionUnitSquares M Λ` of unit squares (`M × M` sites per square,
spacing `δ = 1 / M`) and proves:

1. **Exact Block Factorization (`blockNeuPrec_mul_cov`, `blockNeuPrec_posDef`, `blockNeuCov_eq_inv`).**
2. **Dirichlet-vs-Neumann Precision & Covariance Domination (`blockNeuPrec_le_dirPrec`,
   `dirCov_le_blockNeuCov_psd`):**
   `0 < blockNeuPrec ≤ latticePrecMat`, hence `0 < latticeDirichletGreenMat ≤ blockNeuCov`.
3. **BKAR Convex-Partition Domination (`bkarCov_partition_psd_and_le_blockNeu`,
   `bkarCov_convex_psd_and_le_blockNeu`):**
   for EVERY square-level coupling matrix `s` that is a convex combination of partition indicator
   matrices, `0 ≤ bkarCovMat M m Λ s ≤ blockNeuCov hM m Λ` in PSD order.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Disjoint Union of Unit Squares and `(Δ, loc)` Coordinate Bijection -/

/-- Disjoint union of unit squares `Δ ∈ Λ` at lattice spacing `δ = 1 / M`. -/
def unionUnitSquares (M : ℕ) (Λ : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  Λ.biUnion (unitSquareSites M)

/-- Euclidean square index `Δ = (x₁ / M, x₂ / M)` (Euclidean division on `ℤ`) of a site `x ∈ ℤ²`. -/
def sqOf (M : ℕ) (x : ℤ × ℤ) : ℤ × ℤ := (x.1 / (M : ℤ), x.2 / (M : ℤ))

/-- Local coordinate inside `Fin M × Fin M` of a site `x ∈ ℤ²` (`1 ≤ M`). -/
def locOf {M : ℕ} (hM : 1 ≤ M) (x : ℤ × ℤ) : Fin M × Fin M :=
  (⟨(x.1 % (M : ℤ)).toNat, by
      have hMpos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
      have h1 : 0 ≤ x.1 % (M : ℤ) := Int.emod_nonneg x.1 hMpos.ne'
      have h2 : x.1 % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos x.1 hMpos
      omega⟩,
   ⟨(x.2 % (M : ℤ)).toNat, by
      have hMpos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
      have h1 : 0 ≤ x.2 % (M : ℤ) := Int.emod_nonneg x.2 hMpos.ne'
      have h2 : x.2 % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos x.2 hMpos
      omega⟩)

theorem sqOf_eq_of_mem_unitSquareSites {M : ℕ} (hM : 1 ≤ M) {Δ x : ℤ × ℤ}
    (hx : x ∈ unitSquareSites M Δ) : sqOf M x = Δ := by
  simp only [unitSquareSites, Finset.mem_product, Finset.mem_Ico] at hx
  have h1d : ∀ (a u : ℤ), a * (M : ℤ) ≤ u → u < (a + 1) * (M : ℤ) → u / (M : ℤ) = a := fun a u h1 h2 => by
    have hMpos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
    have hmod : u % (M : ℤ) + (M : ℤ) * (u / (M : ℤ)) = u := Int.emod_add_mul_ediv u (M : ℤ)
    have hr1 : 0 ≤ u % (M : ℤ) := Int.emod_nonneg u hMpos.ne'
    have hr2 : u % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos u hMpos
    nlinarith
  exact Prod.ext (h1d Δ.1 x.1 hx.1.1 hx.1.2) (h1d Δ.2 x.2 hx.2.1 hx.2.2)

theorem site_of_sqOf_locOf {M : ℕ} (hM : 1 ≤ M) (x : ℤ × ℤ) :
    ((sqOf M x).1 * (M : ℤ) + ((locOf hM x).1.1 : ℤ),
     (sqOf M x).2 * (M : ℤ) + ((locOf hM x).2.1 : ℤ)) = x := by
  have hMpos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have h1 : x.1 % (M : ℤ) + (M : ℤ) * (x.1 / (M : ℤ)) = x.1 := Int.emod_add_mul_ediv x.1 (M : ℤ)
  have hr1 : 0 ≤ x.1 % (M : ℤ) := Int.emod_nonneg x.1 hMpos.ne'
  have h2 : x.2 % (M : ℤ) + (M : ℤ) * (x.2 / (M : ℤ)) = x.2 := Int.emod_add_mul_ediv x.2 (M : ℤ)
  have hr2 : 0 ≤ x.2 % (M : ℤ) := Int.emod_nonneg x.2 hMpos.ne'
  ext
  · simp only [sqOf, locOf]; nlinarith [Int.toNat_of_nonneg hr1]
  · simp only [sqOf, locOf]; nlinarith [Int.toNat_of_nonneg hr2]

theorem sqOf_mem_of_mem_unionUnitSquares {M : ℕ} (hM : 1 ≤ M) {Λ : Finset (ℤ × ℤ)} {x : ℤ × ℤ}
    (hx : x ∈ unionUnitSquares M Λ) : sqOf M x ∈ Λ := by
  rcases Finset.mem_biUnion.mp hx with ⟨Δ, hΔ, hxΔ⟩
  rwa [sqOf_eq_of_mem_unitSquareSites hM hxΔ]

theorem mem_unitSquareSites_of_sqOf {M : ℕ} (hM : 1 ≤ M) (x : ℤ × ℤ) :
    x ∈ unitSquareSites M (sqOf M x) := by
  have hMpos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have h1 : x.1 % (M : ℤ) + (M : ℤ) * (x.1 / (M : ℤ)) = x.1 := Int.emod_add_mul_ediv x.1 (M : ℤ)
  have hr1 : 0 ≤ x.1 % (M : ℤ) := Int.emod_nonneg x.1 hMpos.ne'
  have hr1' : x.1 % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos x.1 hMpos
  have h2 : x.2 % (M : ℤ) + (M : ℤ) * (x.2 / (M : ℤ)) = x.2 := Int.emod_add_mul_ediv x.2 (M : ℤ)
  have hr2 : 0 ≤ x.2 % (M : ℤ) := Int.emod_nonneg x.2 hMpos.ne'
  have hr2' : x.2 % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos x.2 hMpos
  simp only [unitSquareSites, Finset.mem_product, Finset.mem_Ico, sqOf]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Canonical site coordinates `(Δ, loc) ↦ (Δ₁ M + loc₁, Δ₂ M + loc₂)`. -/
def siteOfSqLoc (M : ℕ) (Δ : ℤ × ℤ) (loc : Fin M × Fin M) : ℤ × ℤ :=
  (Δ.1 * (M : ℤ) + (loc.1.1 : ℤ), Δ.2 * (M : ℤ) + (loc.2.1 : ℤ))

theorem siteOfSqLoc_mem_unitSquareSites {M : ℕ} (Δ : ℤ × ℤ) (loc : Fin M × Fin M) :
    siteOfSqLoc M Δ loc ∈ unitSquareSites M Δ := by
  simp only [siteOfSqLoc, unitSquareSites, Finset.mem_product, Finset.mem_Ico]
  exact ⟨⟨by omega, by nlinarith [loc.1.isLt]⟩, ⟨by omega, by nlinarith [loc.2.isLt]⟩⟩

theorem locOf_siteOfSqLoc {M : ℕ} (hM : 1 ≤ M) (Δ : ℤ × ℤ) (loc : Fin M × Fin M) :
    locOf hM (siteOfSqLoc M Δ loc) = loc := by
  have hsq : sqOf M (siteOfSqLoc M Δ loc) = Δ :=
    sqOf_eq_of_mem_unitSquareSites hM (siteOfSqLoc_mem_unitSquareSites Δ loc)
  have hrec := site_of_sqOf_locOf hM (siteOfSqLoc M Δ loc)
  rw [hsq] at hrec; unfold siteOfSqLoc at hrec
  have h1 : Δ.1 * (M : ℤ) + ((locOf hM (siteOfSqLoc M Δ loc)).1.1 : ℤ) = Δ.1 * (M : ℤ) + (loc.1.1 : ℤ) :=
    congrArg Prod.fst hrec
  have h2 : Δ.2 * (M : ℤ) + ((locOf hM (siteOfSqLoc M Δ loc)).2.1 : ℤ) = Δ.2 * (M : ℤ) + (loc.2.1 : ℤ) :=
    congrArg Prod.snd hrec
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Bijection `↥(unionUnitSquares M Λ) ≃ ↥Λ × (Fin M × Fin M)`. -/
def unionUnitSquaresEquiv {M : ℕ} (hM : 1 ≤ M) (Λ : Finset (ℤ × ℤ)) :
    ↥(unionUnitSquares M Λ) ≃ ↥Λ × (Fin M × Fin M) where
  toFun x := (⟨sqOf M x.1, sqOf_mem_of_mem_unionUnitSquares hM x.2⟩, locOf hM x.1)
  invFun p := ⟨siteOfSqLoc M p.1.1 p.2,
    Finset.mem_biUnion.mpr ⟨p.1.1, p.1.2, siteOfSqLoc_mem_unitSquareSites p.1.1 p.2⟩⟩
  left_inv x := Subtype.ext (site_of_sqOf_locOf hM x.1)
  right_inv p := Prod.ext (Subtype.ext (sqOf_eq_of_mem_unitSquareSites hM (siteOfSqLoc_mem_unitSquareSites p.1.1 p.2)))
    (locOf_siteOfSqLoc hM p.1.1 p.2)

/-! ### 2. Block-Diagonal Neumann Precision/Covariance and Precision Comparison -/

/-- Block-diagonal Neumann precision matrix `A_{Neu} = ⨁_{Δ ∈ Λ} sqNeuPrec M m` on `Ω = unionUnitSquares M Λ`. -/
def blockNeuPrec {M : ℕ} (hM : 1 ≤ M) (m : ℝ) (Λ : Finset (ℤ × ℤ)) :
    Matrix ↥(unionUnitSquares M Λ) ↥(unionUnitSquares M Λ) ℝ :=
  Matrix.of fun x y => if sqOf M x.1 = sqOf M y.1 then sqNeuPrec M m (locOf hM x.1) (locOf hM y.1) else 0

/-- Block-diagonal Neumann covariance matrix `C_{Neu} = ⨁_{Δ ∈ Λ} sqNeuCov M m` on `Ω = unionUnitSquares M Λ`. -/
def blockNeuCov {M : ℕ} (hM : 1 ≤ M) (m : ℝ) (Λ : Finset (ℤ × ℤ)) :
    Matrix ↥(unionUnitSquares M Λ) ↥(unionUnitSquares M Λ) ℝ :=
  Matrix.of fun x y => if sqOf M x.1 = sqOf M y.1 then sqNeuCov M m (locOf hM x.1) (locOf hM y.1) else 0

theorem blockNeuPrec_mul_cov {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ : Finset (ℤ × ℤ)) :
    blockNeuPrec hM m Λ * blockNeuCov hM m Λ = 1 := by
  let e := unionUnitSquaresEquiv hM Λ
  ext x y
  simp only [Matrix.mul_apply, blockNeuPrec, blockNeuCov, Matrix.of_apply, Matrix.one_apply]
  have hsum := Fintype.sum_equiv e (fun z : ↥(unionUnitSquares M Λ) =>
    (if sqOf M x.1 = sqOf M z.1 then sqNeuPrec M m (locOf hM x.1) (locOf hM z.1) else 0) *
    (if sqOf M z.1 = sqOf M y.1 then sqNeuCov M m (locOf hM z.1) (locOf hM y.1) else 0))
    (fun p : ↥Λ × (Fin M × Fin M) =>
      (if sqOf M x.1 = p.1.1 then sqNeuPrec M m (locOf hM x.1) p.2 else 0) *
      (if p.1.1 = sqOf M y.1 then sqNeuCov M m p.2 (locOf hM y.1) else 0))
    (fun _ => rfl)
  rw [hsum, Fintype.sum_prod_type]
  by_cases hsq : sqOf M x.1 = sqOf M y.1
  · let Δ₀ : ↥Λ := ⟨sqOf M x.1, sqOf_mem_of_mem_unionUnitSquares hM x.2⟩
    rw [Finset.sum_eq_single Δ₀ (fun Δ _ hΔ => Finset.sum_eq_zero fun _ _ => by
        rw [if_neg (fun h => hΔ (Subtype.ext h.symm)), zero_mul])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [Δ₀, hsq, ↓reduceIte]
    have hmul := congrFun (congrFun (sqNeuPrec_mul_cov hM hm) (locOf hM x.1)) (locOf hM y.1)
    simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [hmul]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne_loc : locOf hM x.1 ≠ locOf hM y.1 := fun hloc =>
        hxy (e.injective (Prod.ext (Subtype.ext hsq) hloc))
      rw [if_neg hxy, if_neg hne_loc]
  · rw [if_neg (fun hxy => hsq (congrArg (sqOf M ∘ Subtype.val) hxy))]
    exact Finset.sum_eq_zero fun Δ _ => Finset.sum_eq_zero fun _ _ => by
      by_cases h1 : sqOf M x.1 = Δ.1
      · have h2 : Δ.1 ≠ sqOf M y.1 := fun h => hsq (h1.trans h)
        simp [h2]
      · simp [h1]

theorem blockNeuPrec_quadForm {M : ℕ} (hM : 1 ≤ M) (m : ℝ) (Λ : Finset (ℤ × ℤ))
    (u : ↥(unionUnitSquares M Λ) → ℝ) :
    u ⬝ᵥ (blockNeuPrec hM m Λ *ᵥ u) =
      ∑ Δ : ↥Λ, (fun loc => u ((unionUnitSquaresEquiv hM Λ).symm (Δ, loc))) ⬝ᵥ
        (sqNeuPrec M m *ᵥ fun loc => u ((unionUnitSquaresEquiv hM Λ).symm (Δ, loc))) := by
  let e := unionUnitSquaresEquiv hM Λ
  simp only [dotProduct, Matrix.mulVec, blockNeuPrec, Matrix.of_apply]
  rw [Fintype.sum_equiv e _ (fun p : ↥Λ × (Fin M × Fin M) =>
    u (e.symm p) * ∑ q : ↥Λ × (Fin M × Fin M), (if p.1.1 = q.1.1 then sqNeuPrec M m p.2 q.2 else 0) * u (e.symm q))
    (fun x => by
      rw [e.symm_apply_apply]; congr 1
      exact Fintype.sum_equiv e _ _ fun y => by rw [e.symm_apply_apply]; rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun Δ _ => Finset.sum_congr rfl fun loc₁ _ => ?_
  congr 1; rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single Δ (fun Δ' _ hne => Finset.sum_eq_zero fun _ _ => by
      rw [if_neg (fun h => hne (Subtype.ext h.symm)), zero_mul])
    (fun h => (h (Finset.mem_univ _)).elim)]
  simp [e]

theorem blockNeuPrec_posDef {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ : Finset (ℤ × ℤ)) :
    (blockNeuPrec hM m Λ).PosDef := by
  have hsymm : (blockNeuPrec hM m Λ).IsSymm := by
    ext x y; simp only [Matrix.transpose_apply, blockNeuPrec, Matrix.of_apply, eq_comm]
    split_ifs <;> [exact congrFun (congrFun (sqNeuPrec_isSymm M m) _) _; rfl]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun u hu => ?_
  rw [star_trivial, blockNeuPrec_quadForm]
  let e := unionUnitSquaresEquiv hM Λ
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu
  let Δ₀ : ↥Λ := (e x₀).1
  refine Finset.sum_pos' (fun Δ _ => by
      simpa [star_trivial] using (sqNeuPrec_posDef hM hm).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨Δ₀, Finset.mem_univ _, ?_⟩
  have hne : (fun loc => u (e.symm (Δ₀, loc))) ≠ 0 := fun h0 =>
    hx₀ (by simpa [Δ₀, e.symm_apply_apply] using congrFun h0 (e x₀).2)
  simpa [star_trivial] using (sqNeuPrec_posDef hM hm).dotProduct_mulVec_pos hne

theorem blockNeuCov_eq_inv {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ : Finset (ℤ × ℤ)) :
    blockNeuCov hM m Λ = (blockNeuPrec hM m Λ)⁻¹ := by
  have h1 := congrArg ((blockNeuPrec hM m Λ)⁻¹ * ·) (blockNeuPrec_mul_cov hM hm Λ)
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (blockNeuPrec_posDef hM hm Λ).det_pos.ne'),
    Matrix.one_mul, Matrix.mul_one] at h1
  exact h1

/-- **Key Precision Domination (`blockNeuPrec ≤ latticePrecMat`):**
dropping inter-square and exterior boundary bonds lowers the quadratic form. -/
theorem blockNeuPrec_le_dirPrec {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ : Finset (ℤ × ℤ)) :
    (latticePrecMat (M : ℝ)⁻¹ m (unionUnitSquares M Λ) - blockNeuPrec hM m Λ).PosSemidef := by
  let Ω := unionUnitSquares M Λ
  have hD_symm : (latticePrecMat (M : ℝ)⁻¹ m Ω).IsSymm := by
    ext x y; simp only [Matrix.transpose_apply, latticePrecMat, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, latticeAdjMat, Matrix.of_apply, eq_comm]
    congr 1; by_cases h : isNN x.1 y.1
    · rw [if_pos h, if_pos (isNN_symm h)]
    · rw [if_neg h, if_neg (fun h' => h (isNN_symm h'))]
  have hsymm : (latticePrecMat (M : ℝ)⁻¹ m Ω - blockNeuPrec hM m Λ).IsHermitian := by
    ext x y
    have h1 := congrFun (congrFun hD_symm x) y
    have h2 := congrFun (congrFun (blockNeuPrec_posDef hM hm Λ).isHermitian x) y
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, star_trivial] at h1 h2 ⊢
    exact congrArg₂ (· - ·) h1 h2
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun u => ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  let degΩ : ↥Ω → ℝ := fun x => ∑ y : ↥Ω, if isNN x.1 y.1 then 1 else 0
  have hdeg_le4 : ∀ x : ↥Ω, degΩ x ≤ 4 := fun x => by
    have h1 : degΩ x = ∑ e ∈ nnDirs, if x.1 + e ∈ Ω then (1 : ℝ) else 0 := by
      dsimp only [degΩ]
      rw [← Finset.sum_filter]
      let f : ↥Ω → ℤ × ℤ := fun y => (y.1.1 - x.1.1, y.1.2 - x.1.2)
      have hnb : ∑ _y ∈ Finset.univ.filter (fun y : ↥Ω => isNN x.1 y.1), (1 : ℝ) =
          ∑ _e ∈ nnDirs.filter (fun e => x.1 + e ∈ Ω), (1 : ℝ) :=
        Finset.sum_nbij f
          (fun y hy => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact ⟨isNN_symm hy, (show x.1 + f y = y.1 by ext <;> simp [f]) ▸ y.2⟩)
          (fun y₁ _ y₂ _ h => Subtype.ext (Prod.ext (by have := congrArg Prod.fst h; simp only [f] at this; omega)
            (by have := congrArg Prod.snd h; simp only [f] at this; omega)))
          (fun e he => by
            simp only [Finset.mem_coe, Finset.mem_filter] at he
            exact ⟨⟨x.1 + e, he.2⟩, by simp [isNN_add_dir x.1 he.1], by ext <;> simp [f]⟩)
          (fun _ _ => rfl)
      rw [hnb, Finset.sum_filter]
    rw [h1]
    calc ∑ e ∈ nnDirs, (if x.1 + e ∈ Ω then (1 : ℝ) else 0)
        ≤ ∑ _e ∈ nnDirs, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = 4 := by simp [card_nnDirs]
  have hD_quad : u ⬝ᵥ (latticePrecMat (M : ℝ)⁻¹ m Ω *ᵥ u) =
      ((M : ℝ)⁻¹) ^ 2 * m ^ 2 * ∑ x : ↥Ω, (u x) ^ 2 +
      (1 / 2 : ℝ) * ∑ x : ↥Ω, ∑ y : ↥Ω, (if isNN x.1 y.1 then 1 else 0) * (u x - u y) ^ 2 +
      ∑ x : ↥Ω, (4 - degΩ x) * (u x) ^ 2 := by
    have h1 : u ⬝ᵥ (latticePrecMat (M : ℝ)⁻¹ m Ω *ᵥ u) =
        (4 + ((M : ℝ)⁻¹) ^ 2 * m ^ 2) * ∑ x : ↥Ω, (u x) ^ 2 -
        ∑ x : ↥Ω, ∑ y : ↥Ω, (if isNN x.1 y.1 then 1 else 0) * u x * u y := by
      simp only [dotProduct, Matrix.mulVec, latticePrecMat, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, latticeAdjMat, Matrix.of_apply, sub_mul, mul_sub,
        Finset.sum_sub_distrib]
      have hd : ∑ x : ↥Ω, u x * ∑ y : ↥Ω, ((4 + ((M : ℝ)⁻¹) ^ 2 * m ^ 2) * if x = y then 1 else 0) * u y =
          (4 + ((M : ℝ)⁻¹) ^ 2 * m ^ 2) * ∑ x : ↥Ω, (u x) ^ 2 := by
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hoff : ∑ x : ↥Ω, u x * ∑ y : ↥Ω, (if isNN x.1 y.1 then (1 : ℝ) else 0) * u y =
          ∑ x : ↥Ω, ∑ y : ↥Ω, (if isNN x.1 y.1 then (1 : ℝ) else 0) * u x * u y :=
        Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hd, hoff]
    have hsy : ∑ x : ↥Ω, ∑ y : ↥Ω, (if isNN x.1 y.1 then (1 : ℝ) else 0) * (u y) ^ 2 =
        ∑ x : ↥Ω, degΩ x * (u x) ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [degΩ]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : isNN x.1 y.1
      · rw [if_pos h, if_pos (isNN_symm h)]
      · rw [if_neg h, if_neg (fun h' => h (isNN_symm h'))]
    have hsx : ∑ x : ↥Ω, ∑ y : ↥Ω, (if isNN x.1 y.1 then (1 : ℝ) else 0) * (u x) ^ 2 =
        ∑ x : ↥Ω, degΩ x * (u x) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by dsimp only [degΩ]; rw [Finset.sum_mul]
    have hgrad : ∑ x : ↥Ω, ∑ y : ↥Ω, (if isNN x.1 y.1 then (1 : ℝ) else 0) * (u x - u y) ^ 2 =
        2 * ∑ x : ↥Ω, degΩ x * (u x) ^ 2 - 2 * ∑ x : ↥Ω, ∑ y : ↥Ω, (if isNN x.1 y.1 then (1 : ℝ) else 0) * u x * u y := by
      have hexp : ∀ x y : ↥Ω, (if isNN x.1 y.1 then (1 : ℝ) else 0) * (u x - u y) ^ 2 =
          (if isNN x.1 y.1 then (1 : ℝ) else 0) * (u x) ^ 2 +
          (if isNN x.1 y.1 then (1 : ℝ) else 0) * (u y) ^ 2 -
          2 * ((if isNN x.1 y.1 then (1 : ℝ) else 0) * u x * u y) := fun _ _ => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsx, hsy]; ring
    have h4 : ∑ x : ↥Ω, (4 - degΩ x) * (u x) ^ 2 = 4 * ∑ x : ↥Ω, (u x) ^ 2 - ∑ x : ↥Ω, degΩ x * (u x) ^ 2 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, hgrad, h4]; ring
  have hN_quad : u ⬝ᵥ (blockNeuPrec hM m Λ *ᵥ u) =
      ((M : ℝ)⁻¹) ^ 2 * m ^ 2 * ∑ x : ↥Ω, (u x) ^ 2 +
      (1 / 2 : ℝ) * ∑ x : ↥Ω, ∑ y : ↥Ω,
        (if sqOf M x.1 = sqOf M y.1 then sqNeuAdj M (locOf hM x.1) (locOf hM y.1) else 0) * (u x - u y) ^ 2 := by
    let e := unionUnitSquaresEquiv hM Λ
    rw [blockNeuPrec_quadForm]
    simp_rw [sqNeuPrec_quadForm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      rw [← Fintype.sum_prod_type (f := fun p : ↥Λ × (Fin M × Fin M) => (u (e.symm p)) ^ 2)]
      exact (Fintype.sum_equiv e _ _ fun x => by rw [e.symm_apply_apply]).symm
    · congr 1
      have hLHS : ∑ Δ : ↥Λ, ∑ loc₁ : Fin M × Fin M, ∑ loc₂ : Fin M × Fin M,
            sqNeuAdj M loc₁ loc₂ * (u (e.symm (Δ, loc₁)) - u (e.symm (Δ, loc₂))) ^ 2 =
          ∑ p : ↥Λ × (Fin M × Fin M), ∑ q : ↥Λ × (Fin M × Fin M),
            (if p.1.1 = q.1.1 then sqNeuAdj M p.2 q.2 else 0) * (u (e.symm p) - u (e.symm q)) ^ 2 := by
        symm
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun Δ _ => Finset.sum_congr rfl fun loc₁ _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single Δ (fun Δ' _ hne => Finset.sum_eq_zero fun _ _ => by
            rw [if_neg (fun h => hne (Subtype.ext h.symm)), zero_mul])
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp
      rw [hLHS]
      exact (Fintype.sum_equiv e _ _ fun x => by
        rw [e.symm_apply_apply]
        exact Fintype.sum_equiv e _ _ fun y => by rw [e.symm_apply_apply]; rfl).symm
  have hadj_le : ∀ x y : ↥Ω,
      (if sqOf M x.1 = sqOf M y.1 then sqNeuAdj M (locOf hM x.1) (locOf hM y.1) else 0) ≤
        if isNN x.1 y.1 then 1 else 0 := fun x y => by
    by_cases hsq : sqOf M x.1 = sqOf M y.1
    · rw [if_pos hsq]
      have hx := site_of_sqOf_locOf hM x.1
      have hy := site_of_sqOf_locOf hM y.1
      have hx1 := congrArg Prod.fst hx; have hx2 := congrArg Prod.snd hx
      have hy1 := congrArg Prod.fst hy; have hy2 := congrArg Prod.snd hy
      have hsq1 := congrArg Prod.fst hsq; have hsq2 := congrArg Prod.snd hsq
      rw [hsq1] at hx1; rw [hsq2] at hx2
      unfold sqNeuAdj
      by_cases hnn : isNN x.1 y.1
      · rw [if_pos hnn]
        by_cases c1 : (locOf hM x.1).1.1 + 1 = (locOf hM y.1).1.1 ∧ (locOf hM x.1).2 = (locOf hM y.1).2
        · rw [if_pos c1, if_neg (by omega), if_neg (by rintro ⟨h1, _⟩; have := congrArg Fin.val h1; omega),
            if_neg (by rintro ⟨h1, _⟩; have := congrArg Fin.val h1; omega)]; norm_num
        · by_cases c2 : (locOf hM y.1).1.1 + 1 = (locOf hM x.1).1.1 ∧ (locOf hM x.1).2 = (locOf hM y.1).2
          · rw [if_neg c1, if_pos c2, if_neg (by rintro ⟨h1, _⟩; have := congrArg Fin.val h1; omega),
              if_neg (by rintro ⟨h1, _⟩; have := congrArg Fin.val h1; omega)]; norm_num
          · by_cases c3 : (locOf hM x.1).1 = (locOf hM y.1).1 ∧ (locOf hM x.1).2.1 + 1 = (locOf hM y.1).2.1
            · rw [if_neg c1, if_neg c2, if_pos c3, if_neg (by omega)]; norm_num
            · by_cases c4 : (locOf hM x.1).1 = (locOf hM y.1).1 ∧ (locOf hM y.1).2.1 + 1 = (locOf hM x.1).2.1
              · rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4]; norm_num
              · rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]; norm_num
      · rw [if_neg hnn]
        have hfalse : ∀ (P : Prop) [Decidable P], (P → isNN x.1 y.1) → (if P then (1 : ℝ) else 0) = 0 :=
          fun _ _ h => if_neg (mt h hnn)
        simp only [isNN, nnDirs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnn
        rw [hfalse _ (fun h => by rcases h with ⟨h1, h2⟩; have h2' := congrArg Fin.val h2; simp [isNN, nnDirs]; omega),
          hfalse _ (fun h => by rcases h with ⟨h1, h2⟩; have h2' := congrArg Fin.val h2; simp [isNN, nnDirs]; omega),
          hfalse _ (fun h => by rcases h with ⟨h1, h2⟩; have h1' := congrArg Fin.val h1; simp [isNN, nnDirs]; omega),
          hfalse _ (fun h => by rcases h with ⟨h1, h2⟩; have h1' := congrArg Fin.val h1; simp [isNN, nnDirs]; omega)]
        norm_num
    · rw [if_neg hsq]; split_ifs <;> norm_num
  rw [hN_quad, hD_quad]
  have hgrad_le : ∑ x : ↥Ω, ∑ y : ↥Ω,
        (if sqOf M x.1 = sqOf M y.1 then sqNeuAdj M (locOf hM x.1) (locOf hM y.1) else 0) * (u x - u y) ^ 2 ≤
      ∑ x : ↥Ω, ∑ y : ↥Ω, (if isNN x.1 y.1 then (1 : ℝ) else 0) * (u x - u y) ^ 2 :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (hadj_le x y) (sq_nonneg _)
  have hbdy_nn : 0 ≤ ∑ x : ↥Ω, (4 - degΩ x) * (u x) ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (by linarith [hdeg_le4 x]) (sq_nonneg _)
  linarith

theorem latticePrecMat_posDef {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ : Finset (ℤ × ℤ)) :
    (latticePrecMat (M : ℝ)⁻¹ m (unionUnitSquares M Λ)).PosDef := by
  have hsymm : (latticePrecMat (M : ℝ)⁻¹ m (unionUnitSquares M Λ)).IsSymm := by
    ext x y; simp only [Matrix.transpose_apply, latticePrecMat, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, latticeAdjMat, Matrix.of_apply, eq_comm]
    congr 1; by_cases h : isNN x.1 y.1
    · rw [if_pos h, if_pos (isNN_symm h)]
    · rw [if_neg h, if_neg (fun h' => h (isNN_symm h'))]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun u hu => ?_
  have h1 := (blockNeuPrec_posDef hM hm Λ).dotProduct_mulVec_pos hu
  have h2 := (blockNeuPrec_le_dirPrec hM hm Λ).dotProduct_mulVec_nonneg u
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h1 h2 ⊢
  linarith

/-! ### 3. Dirichlet and BKAR Convex-Partition PSD Domination (`0 ≤ C(s) ≤ C_{Neu}`) -/

/-- **Dirichlet-vs-Neumann Covariance Domination (`0 < C_{Dir, Ω} ≤ C_{Neu, Ω}`):** -/
theorem dirCov_le_blockNeuCov_psd {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ : Finset (ℤ × ℤ)) :
    (blockNeuCov hM m Λ - latticeDirichletGreenMat (M : ℝ)⁻¹ m (unionUnitSquares M Λ)).PosSemidef := by
  have hδ : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hM)
  rw [blockNeuCov_eq_inv hM hm Λ, latticeDirichletGreenMat_eq_inv hδ hm (unionUnitSquares M Λ)]
  exact posDef_inv_le_of_le (blockNeuPrec_posDef hM hm Λ) (latticePrecMat_posDef hM hm Λ)
    (blockNeuPrec_le_dirPrec hM hm Λ)

/-- **BKAR Interpolated Covariance Matrix:** given square-level weights `s : (ℤ × ℤ) → (ℤ × ℤ) → ℝ`,
`bkarCovMat M m Λ s` multiplies `G_{δ,Ω}(x, y)` by `s (sqOf M x) (sqOf M y)`. -/
def bkarCovMat (M : ℕ) (m : ℝ) (Λ : Finset (ℤ × ℤ)) (s : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) :
    Matrix ↥(unionUnitSquares M Λ) ↥(unionUnitSquares M Λ) ℝ :=
  Matrix.of fun x y => s (sqOf M x.1) (sqOf M y.1) * latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ) x.1 y.1

/-- **Partition Indicator BKAR Domination (`0 ≤ C_P ≤ C_{Neu}`):**
for ANY partition labeling `P : (ℤ × ℤ) → α`, the block-restricted Dirichlet covariance `C_P`
satisfies `0 ≤ C_P ≤ blockNeuCov hM m Λ` in PSD order. -/
theorem bkarCov_partition_psd_and_le_blockNeu {α : Type*} [DecidableEq α]
    {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ : Finset (ℤ × ℤ)) (P : (ℤ × ℤ) → α) :
    let sP : (ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun Δ₁ Δ₂ => if P Δ₁ = P Δ₂ then 1 else 0
    (bkarCovMat M m Λ sP).PosSemidef ∧ (blockNeuCov hM m Λ - bkarCovMat M m Λ sP).PosSemidef := by
  intro sP
  let Ω := unionUnitSquares M Λ
  have hδ : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hM)
  have hC_pd : (latticeDirichletGreenMat (M : ℝ)⁻¹ m Ω).PosDef := by
    rw [latticeDirichletGreenMat_eq_inv hδ hm Ω]; exact (latticePrecMat_posDef hM hm Λ).inv
  have hC_le := dirCov_le_blockNeuCov_psd hM hm Λ
  have hsP_symm : (bkarCovMat M m Λ sP).IsHermitian := by
    ext x y; simp only [Matrix.conjTranspose_apply, bkarCovMat, Matrix.of_apply, sP, star_trivial, eq_comm]
    rw [latticeDirichletGreen_symm]
  have hN_symm : (blockNeuCov hM m Λ).IsHermitian := by
    rw [blockNeuCov_eq_inv hM hm Λ]; exact (blockNeuPrec_posDef hM hm Λ).inv.isHermitian
  let colors : Finset α := Λ.image P
  have hquad_split : ∀ u : ↥Ω → ℝ,
      u ⬝ᵥ (bkarCovMat M m Λ sP *ᵥ u) =
        ∑ c ∈ colors, (fun x : ↥Ω => if P (sqOf M x.1) = c then u x else 0) ⬝ᵥ
          (latticeDirichletGreenMat (M : ℝ)⁻¹ m Ω *ᵥ fun x : ↥Ω => if P (sqOf M x.1) = c then u x else 0) := fun u => by
    symm
    simp only [dotProduct, Matrix.mulVec, bkarCovMat, latticeDirichletGreenMat, Matrix.of_apply, sP, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
    have hx_mem : P (sqOf M x.1) ∈ colors := Finset.mem_image_of_mem P (sqOf_mem_of_mem_unionUnitSquares hM x.2)
    rw [Finset.sum_eq_single (P (sqOf M x.1)) (fun c _ hc => by simp [Ne.symm hc]) (fun h => (h hx_mem).elim)]
    by_cases hxy : P (sqOf M x.1) = P (sqOf M y.1)
    · simp [hxy.symm, Ω]
    · simp [hxy, Ne.symm hxy]
  have hN_split : ∀ u : ↥Ω → ℝ,
      u ⬝ᵥ (blockNeuCov hM m Λ *ᵥ u) =
        ∑ c ∈ colors, (fun x : ↥Ω => if P (sqOf M x.1) = c then u x else 0) ⬝ᵥ
          (blockNeuCov hM m Λ *ᵥ fun x : ↥Ω => if P (sqOf M x.1) = c then u x else 0) := fun u => by
    symm
    simp only [dotProduct, Matrix.mulVec, blockNeuCov, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
    have hx_mem : P (sqOf M x.1) ∈ colors := Finset.mem_image_of_mem P (sqOf_mem_of_mem_unionUnitSquares hM x.2)
    rw [Finset.sum_eq_single (P (sqOf M x.1)) (fun c _ hc => by simp [Ne.symm hc]) (fun h => (h hx_mem).elim)]
    by_cases hsq : sqOf M x.1 = sqOf M y.1
    · simp [hsq]
    · simp [hsq]
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsP_symm fun u => ?_
    rw [star_trivial, hquad_split u]
    exact Finset.sum_nonneg fun c _ => by simpa [star_trivial] using hC_pd.posSemidef.dotProduct_mulVec_nonneg _
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hN_symm.sub hsP_symm) fun u => ?_
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hN_split u, hquad_split u, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun c _ => by
      have h := hC_le.dotProduct_mulVec_nonneg (fun x : ↥Ω => if P (sqOf M x.1) = c then u x else 0)
      simpa [star_trivial, Matrix.sub_mulVec, dotProduct_sub] using h

/-- **Convex Combination BKAR PSD Domination (`0 ≤ C(s) ≤ C_{Neu}`):**
if `s` is a convex combination of partition indicator matrices, then `0 ≤ bkarCovMat M m Λ s ≤ blockNeuCov hM m Λ`. -/
theorem bkarCov_convex_psd_and_le_blockNeu {ι α : Type*} [DecidableEq α]
    {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ : Finset (ℤ × ℤ))
    (K : Finset ι) (w : ι → ℝ) (P : ι → (ℤ × ℤ) → α)
    (hw_nn : ∀ k ∈ K, 0 ≤ w k) (hw_sum : ∑ k ∈ K, w k = 1) :
    let s : (ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun Δ₁ Δ₂ => ∑ k ∈ K, w k * (if P k Δ₁ = P k Δ₂ then 1 else 0)
    (bkarCovMat M m Λ s).PosSemidef ∧ (blockNeuCov hM m Λ - bkarCovMat M m Λ s).PosSemidef := by
  intro s
  have hlin : bkarCovMat M m Λ s = ∑ k ∈ K, w k • bkarCovMat M m Λ (fun Δ₁ Δ₂ => if P k Δ₁ = P k Δ₂ then 1 else 0) := by
    ext x y
    simp only [bkarCovMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, s, Finset.sum_mul, mul_assoc]
  have hsub : blockNeuCov hM m Λ - bkarCovMat M m Λ s =
      ∑ k ∈ K, w k • (blockNeuCov hM m Λ - bkarCovMat M m Λ (fun Δ₁ Δ₂ => if P k Δ₁ = P k Δ₂ then 1 else 0)) := by
    rw [hlin]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
  constructor
  · rw [hlin]
    exact Finset.sum_induction (p := fun A : Matrix ↥(unionUnitSquares M Λ) ↥(unionUnitSquares M Λ) ℝ => A.PosSemidef) _
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
      fun k hk => (bkarCov_partition_psd_and_le_blockNeu hM hm Λ (P k)).1.smul (hw_nn k hk)
  · rw [hsub]
    exact Finset.sum_induction (p := fun A : Matrix ↥(unionUnitSquares M Λ) ↥(unionUnitSquares M Λ) ℝ => A.PosSemidef) _
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
      fun k hk => (bkarCov_partition_psd_and_le_blockNeu hM hm Λ (P k)).2.smul (hw_nn k hk)

end

end SymmetryPhysics.QFT2D.Phi42D
