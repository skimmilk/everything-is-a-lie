/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.General.ClassicalGeneralWeyl
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# All-Rank Compact `SO(2k + 1)` Haar Measure and Real Maximal-Torus Conjugacy

Establishes the topological/Haar-measure and maximal-torus conjugacy foundation for `CompactSO n`:
1. Topological/Borel group instances on `CompactSO n` and the unique bi-invariant Haar probability
   measures `compactSOHaarMeasure n` and `soOddHaarMeasure k`.
2. Explicit block-entry formulas and continuity for `soEvenTorus k` and `soOddTorus k`.
3. Real orthogonal spectral block-diagonalization via `g + gᵀ` and `det(g - I) = 0`, proving
   `soEven_exists_conj_torus` for `CompactSO (2 * k)` and `soOdd_exists_conj_torus` for
   `CompactSO (2 * k + 1)` at every rank `k`.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators InnerProductSpace ENNReal Topology
open MeasureTheory TopologicalSpace
noncomputable section

abbrev eSO (n : ℤ) (θ : ℝ) : ℂ := Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)

lemma eSO_mul (a b : ℤ) (t : ℝ) : eSO a t * eSO b t = eSO (a + b) t := by unfold eSO; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma star_eSO (n : ℤ) (t : ℝ) : star (eSO n t) = eSO (-n) t := by unfold eSO; rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
lemma eSO_add_inv_eq_cos (θ : ℝ) : eSO 1 θ + eSO (-1) θ = 2 * (Real.cos θ : ℂ) := by rw [Complex.ofReal_cos, Complex.cos]; unfold eSO; simp; ring
lemma orth_mul_T {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) : g.1 * g.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp g.2
lemma orth_T_mul {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp g.2
private lemma finSumFinEquiv_symm_of_lt {m n : ℕ} {x : Fin (m + n)} (hx : x.1 < m) : finSumFinEquiv.symm x = Sum.inl ⟨x.1, hx⟩ :=
  finSumFinEquiv.injective (by simp [finSumFinEquiv_apply_left])
private lemma finSumFinEquiv_symm_of_ge {m n : ℕ} {x : Fin (m + n)} (hx : ¬ x.1 < m) : finSumFinEquiv.symm x = Sum.inr ⟨x.1 - m, by omega⟩ :=
  finSumFinEquiv.injective (by simp [finSumFinEquiv_apply_right, Fin.ext_iff]; omega)

/-! ### 1. Compact Topology, Bi-Invariant Haar Measure, and Torus Entry Formulas -/

lemma continuous_compactSO_val (n : ℕ) : Continuous (fun g : CompactSO n => g.1.1) :=
  (continuous_subtype_val : Continuous fun O : Matrix.orthogonalGroup (Fin n) ℝ => O.1).comp
    (continuous_subtype_val : Continuous fun g : CompactSO n => g.1)

/-- `CompactSO n` is a topological group for every `n : ℕ`. -/
instance (priority := low) instIsTopologicalGroupCompactSO (n : ℕ) : IsTopologicalGroup (CompactSO n) where
  continuous_mul := continuous_induced_rng.mpr <| continuous_induced_rng.mpr <|
    ((continuous_compactSO_val n).comp continuous_fst).matrix_mul ((continuous_compactSO_val n).comp continuous_snd)
  continuous_inv := continuous_induced_rng.mpr <| continuous_induced_rng.mpr <|
    continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp ((continuous_apply j).comp (continuous_compactSO_val n))

instance (priority := low) instSecondCountableTopologyCompactSO (n : ℕ) : SecondCountableTopology (CompactSO n) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) := (inferInstance : SecondCountableTopology (Fin n → Fin n → ℝ))
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

instance (priority := low) instMeasurableSpaceCompactSO (n : ℕ) : MeasurableSpace (CompactSO n) := borel (CompactSO n)
instance (priority := low) instBorelSpaceCompactSO (n : ℕ) : BorelSpace (CompactSO n) := ⟨rfl⟩

private def compactSOUnivPositiveCompact (n : ℕ) : PositiveCompacts (CompactSO n) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
/-- The unique normalized bi-invariant Haar probability measure on `CompactSO n`. -/
def compactSOHaarMeasure (n : ℕ) : Measure (CompactSO n) := Measure.haarMeasure (compactSOUnivPositiveCompact n)
instance compactSOHaarMeasure_isHaarMeasure (n : ℕ) : Measure.IsHaarMeasure (compactSOHaarMeasure n) := Measure.isHaarMeasure_haarMeasure _
instance compactSOHaarMeasure_isProbability (n : ℕ) : IsProbabilityMeasure (compactSOHaarMeasure n) := ⟨Measure.haarMeasure_self⟩
theorem compactSOHaarMeasure_unique (n : ℕ) (μ : Measure (CompactSO n)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = compactSOHaarMeasure n := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (compactSOHaarMeasure n)
instance compactSOHaarMeasure_isMulRightInvariant (n : ℕ) : Measure.IsMulRightInvariant (compactSOHaarMeasure n) := ⟨fun g => by
  let μ' : Measure (CompactSO n) := Measure.map (· * g) (compactSOHaarMeasure n)
  have : IsProbabilityMeasure μ' := ⟨by simp only [μ', Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : Measure.IsMulLeftInvariant μ' := ⟨fun h => by
    change Measure.map (h * ·) (Measure.map (· * g) (compactSOHaarMeasure n)) = Measure.map (· * g) (compactSOHaarMeasure n)
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable]
    change Measure.map (fun x : CompactSO n => h * (x * g)) (compactSOHaarMeasure n) = _
    rw [show (fun x : CompactSO n => h * (x * g)) = (fun x => x * g) ∘ (fun x => h * x) from funext fun x => (mul_assoc h x g).symm,
      ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self h]⟩
  have : Measure.IsHaarMeasure μ' := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ' Set.univ isCompact_univ (by simp) (by simp [measure_univ]) (by simp [measure_univ])
  exact compactSOHaarMeasure_unique n μ'⟩

/-- The unique normalized bi-invariant Haar probability measure on `CompactSO (2 * k + 1)`. -/
abbrev soOddHaarMeasure (k : ℕ) : Measure (CompactSO (2 * k + 1)) := compactSOHaarMeasure (2 * k + 1)
theorem soOddHaarMeasure_unique (k : ℕ) (μ : Measure (CompactSO (2 * k + 1))) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = soOddHaarMeasure k := compactSOHaarMeasure_unique (2 * k + 1) μ
theorem soOddHaarMeasure_map_mul_left (k : ℕ) (h : CompactSO (2 * k + 1)) :
    Measure.map (h * ·) (soOddHaarMeasure k) = soOddHaarMeasure k := Measure.IsMulLeftInvariant.map_mul_left_eq_self h
theorem soOddHaarMeasure_map_mul_right (k : ℕ) (h : CompactSO (2 * k + 1)) :
    Measure.map (· * h) (soOddHaarMeasure k) = soOddHaarMeasure k := Measure.IsMulRightInvariant.map_mul_right_eq_self h
theorem soOddHaarMeasure_map_conj (k : ℕ) (h : CompactSO (2 * k + 1)) :
    Measure.map (fun g => h * g * h⁻¹) (soOddHaarMeasure k) = soOddHaarMeasure k := by
  have hc : (fun g : CompactSO (2 * k + 1) => h * g * h⁻¹) = (· * h⁻¹) ∘ (h * ·) := funext fun _ => rfl
  rw [hc, ← Measure.map_map (continuous_mul_const h⁻¹).measurable (continuous_const_mul h).measurable,
    soOddHaarMeasure_map_mul_left k h, soOddHaarMeasure_map_mul_right k h⁻¹]

private lemma soBlockAppend_mul {m n : ℕ} (A₁ A₂ : CompactSO m) (B₁ B₂ : CompactSO n) :
    soBlockAppend A₁ B₁ * soBlockAppend A₂ B₂ = soBlockAppend (A₁ * A₂) (B₁ * B₂) :=
  Subtype.ext <| Subtype.ext <| by
    change Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks A₁.1.1 0 0 B₁.1.1) *
      Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks A₂.1.1 0 0 B₂.1.1) = _
    rw [← map_mul, Matrix.fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rfl
private lemma soBlockAppend_inv {m n : ℕ} (A : CompactSO m) (B : CompactSO n) :
    (soBlockAppend A B)⁻¹ = soBlockAppend A⁻¹ B⁻¹ :=
  inv_eq_of_mul_eq_one_right <| by
    rw [soBlockAppend_mul, mul_inv_cancel, mul_inv_cancel]
    exact Subtype.ext <| Subtype.ext <| by
      change (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (1 : Matrix (Fin n) (Fin n) ℝ)).reindex finSumFinEquiv finSumFinEquiv = 1
      rw [Matrix.fromBlocks_one]; ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]

lemma soEvenTorus_apply : ∀ (k : ℕ) (θ : Fin k → ℝ) (a b : Fin (2 * k)),
    (soEvenTorus k θ).1.1 a b =
      if a.1 / 2 = b.1 / 2 then (rot2SO (θ ⟨a.1 / 2, by omega⟩)).1.1 ⟨a.1 % 2, Nat.mod_lt _ (by norm_num)⟩ ⟨b.1 % 2, Nat.mod_lt _ (by norm_num)⟩ else 0
  | 0, _, a, _ => a.elim0
  | k + 1, θ, a, b => by
    change (Matrix.fromBlocks (soEvenTorus k (Fin.init θ)).1.1 0 0 (rot2SO (θ (Fin.last k))).1.1) (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) = _
    by_cases ha : a.1 < 2 * k <;> by_cases hb : b.1 < 2 * k
    · rw [finSumFinEquiv_symm_of_lt ha, finSumFinEquiv_symm_of_lt hb, Matrix.fromBlocks_apply₁₁, soEvenTorus_apply k (Fin.init θ) ⟨a.1, ha⟩ ⟨b.1, hb⟩]; simp only [Fin.init, Fin.castSucc_mk]
    · rw [finSumFinEquiv_symm_of_lt ha, finSumFinEquiv_symm_of_ge hb, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, if_neg (by omega)]
    · rw [finSumFinEquiv_symm_of_ge ha, finSumFinEquiv_symm_of_lt hb, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, if_neg (by omega)]
    · rw [finSumFinEquiv_symm_of_ge ha, finSumFinEquiv_symm_of_ge hb, Matrix.fromBlocks_apply₂₂, if_pos (by omega)]
      have h1 : (⟨a.1 / 2, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rw [h1]; exact congrArg₂ _ (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

lemma soOddTorus_apply (k : ℕ) (θ : Fin k → ℝ) (a b : Fin (2 * k + 1)) :
    (soOddTorus k θ).1.1 a b =
      if ha : a.1 < 2 * k then if hb : b.1 < 2 * k then (soEvenTorus k θ).1.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
      else if b.1 = 2 * k then 1 else 0 := by
  change (Matrix.fromBlocks (soEvenTorus k θ).1.1 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) = _
  by_cases ha : a.1 < 2 * k <;> by_cases hb : b.1 < 2 * k
  · rw [finSumFinEquiv_symm_of_lt ha, finSumFinEquiv_symm_of_lt hb, Matrix.fromBlocks_apply₁₁, dif_pos ha, dif_pos hb]
  · rw [finSumFinEquiv_symm_of_lt ha, finSumFinEquiv_symm_of_ge hb, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, dif_pos ha, dif_neg hb]
  · rw [finSumFinEquiv_symm_of_ge ha, finSumFinEquiv_symm_of_lt hb, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, dif_neg ha, if_neg (by omega)]
  · rw [finSumFinEquiv_symm_of_ge ha, finSumFinEquiv_symm_of_ge hb, Matrix.fromBlocks_apply₂₂, dif_neg ha, if_pos (by omega),
      show (⟨a.1 - 2 * k, by omega⟩ : Fin 1) = ⟨b.1 - 2 * k, by omega⟩ from Subsingleton.elim _ _, Matrix.one_apply_eq]

theorem continuous_soEvenTorus (k : ℕ) : Continuous (soEvenTorus k) := by
  have hrot (r s : Fin 2) (i : Fin k) : Continuous (fun θ : Fin k → ℝ => (rot2SO (θ i)).1.1 r s) := by
    fin_cases r <;> fin_cases s <;> simp [rot2SO] <;> fun_prop
  refine continuous_induced_rng.mpr <| continuous_induced_rng.mpr <| continuous_pi fun a => continuous_pi fun b => ?_
  change Continuous (fun θ : Fin k → ℝ => (soEvenTorus k θ).1.1 a b); simp_rw [soEvenTorus_apply]
  by_cases h : a.1 / 2 = b.1 / 2
  · simp only [h, ↓reduceIte]; exact hrot _ _ _
  · simp only [h, ↓reduceIte]; exact continuous_const

theorem continuous_soOddTorus (k : ℕ) : Continuous (soOddTorus k) := by
  refine continuous_induced_rng.mpr <| continuous_induced_rng.mpr <| continuous_pi fun a => continuous_pi fun b => ?_
  change Continuous (fun θ : Fin k → ℝ => (soOddTorus k θ).1.1 a b); simp_rw [soOddTorus_apply]
  by_cases ha : a.1 < 2 * k
  · by_cases hb : b.1 < 2 * k
    · simp only [ha, hb, ↓reduceDIte]; exact (continuous_apply ⟨b.1, hb⟩).comp ((continuous_apply ⟨a.1, ha⟩).comp ((continuous_compactSO_val (2 * k)).comp (continuous_soEvenTorus k)))
    · simp only [ha, hb, ↓reduceDIte]; exact continuous_const
  · simp only [ha, ↓reduceDIte]; exact continuous_const

/-! ### 2. All-Rank Real Orthogonal Maximal-Torus Conjugacy (`g + gᵀ` and `det(g - I) = 0`) -/

private abbrev RealVec (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma real_orth_isometry {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) (x y : RealVec n) :
    ⟪Matrix.toEuclideanLin g.1 x, Matrix.toEuclideanLin g.1 y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial]
  rw [dotProduct_comm (g.1 *ᵥ y.ofLp), dotProduct_comm y.ofLp, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, orth_T_mul g, Matrix.vecMul_one]
private lemma real_orth_adjoint {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) (x y : RealVec n) :
    ⟪Matrix.toEuclideanLin g.1 x, y⟫_ℝ = ⟪x, Matrix.toEuclideanLin g.1ᵀ y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial]
  rw [dotProduct_comm y.ofLp, dotProduct_comm (g.1ᵀ *ᵥ y.ofLp), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]
private lemma real_orth_of_orthonormal_cols {n : ℕ} (w : Fin n → RealVec n) (hw : Orthonormal ℝ w) :
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (w j).ofLp i; Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ (Q.det = 1 ∨ Q.det = -1) := by
  intro Q
  have hQTQ : Qᵀ * Q = 1 := by
    ext i j; rw [show (Qᵀ * Q) i j = ⟪w i, w j⟫_ℝ by simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    by_cases h : i = j; · subst h; rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq, hw.1 i, one_pow]
    · rw [Matrix.one_apply_ne h, hw.2 h]
  have hQQT : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp ((Matrix.mem_orthogonalGroup_iff' _ _).mpr hQTQ)
  have hdet : Q.det ^ 2 = 1 := by have h1 := congrArg Matrix.det hQTQ; rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1; nlinarith
  exact ⟨hQTQ, hQQT, sq_eq_one_iff.mp hdet⟩

private lemma soOdd_exists_unit_fixed (k : ℕ) (g : CompactSO (2 * k + 1)) :
    ∃ v : RealVec (2 * k + 1), ‖v‖ = 1 ∧ Matrix.toEuclideanLin g.1.1 v = v := by
  have hdet0 : (g.1.1 - 1).det = 0 := by
    have h1 : (g.1.1 - 1).det = -(g.1.1 - 1).det := by
      calc (g.1.1 - 1).det = (g.1.1 * (1 - g.1.1ᵀ)).det := by rw [Matrix.mul_sub, Matrix.mul_one, orth_mul_T g.1]
        _ = (1 - g.1.1ᵀ).det := by rw [Matrix.det_mul, g.2, one_mul]
        _ = ((1 - g.1.1)ᵀ).det := by rw [Matrix.transpose_sub, Matrix.transpose_one]
        _ = (-(g.1.1 - 1)).det := by rw [Matrix.det_transpose, neg_sub]
        _ = -(g.1.1 - 1).det := by rw [Matrix.det_neg, Fintype.card_fin, Odd.neg_one_pow ⟨k, rfl⟩]; ring
    linarith
  obtain ⟨v₀, hv₀_ne, hv₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hgv₀ : g.1.1 *ᵥ v₀ = v₀ := by simpa [Matrix.sub_mulVec, sub_eq_zero] using hv₀
  let u : RealVec (2 * k + 1) := WithLp.toLp 2 v₀
  have hu_ne : u ≠ 0 := fun h => hv₀_ne (by simpa [u] using congrArg WithLp.ofLp h)
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  refine ⟨‖u‖⁻¹ • u, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'], ?_⟩
  rw [map_smul]; congr 1; apply WithLp.ofLp_injective; exact hgv₀

private lemma orth_fromBlocks_topLeft {m r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin r) (Fin r) ℝ}
    (h : ((Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv) *
      ((Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv)ᵀ = 1) : A * Aᵀ = 1 := by
  have h1 := congrArg (fun X => X.reindex finSumFinEquiv.symm finSumFinEquiv.symm) h
  rw [Matrix.transpose_reindex] at h1
  have h2 : Matrix.fromBlocks A 0 0 B * (Matrix.fromBlocks A 0 0 B)ᵀ = 1 := by
    ext x y; have hxy := congrFun (congrFun h1 x) y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hxy ⊢
    rw [← Equiv.sum_comp finSumFinEquiv] at hxy; simpa [Equiv.symm_apply_apply] using hxy
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] at h2
  ext i j; simpa [Matrix.one_apply] using congrFun (congrFun h2 (Sum.inl i)) (Sum.inl j)

/-- Split off a unit `±1`-eigenvector from `O(m + 1)` via `Q ∈ SO(m + 1)` into `fromBlocks g' 0 0 s`. -/
private lemma orth_split_unit_eigvec {m : ℕ} (g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (v : RealVec (m + 1)) (hv : ‖v‖ = 1) (hgv : Matrix.toEuclideanLin g.1 v = s • v) :
    ∃ (Q : CompactSO (m + 1)) (g' : Matrix.orthogonalGroup (Fin m) ℝ), g'.1.det = s * g.1.det ∧
      Q.1.1ᵀ * g.1 * Q.1.1 = (Matrix.fromBlocks g'.1 0 0 (Matrix.diagonal fun _ : Fin 1 => s)).reindex finSumFinEquiv finSumFinEquiv := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hginv_v : Matrix.toEuclideanLin g.1ᵀ v = s • v := by
    apply WithLp.ofLp_injective
    have h1 : g.1ᵀ *ᵥ (g.1 *ᵥ v.ofLp) = g.1ᵀ *ᵥ (s • v.ofLp) := congrArg (g.1ᵀ *ᵥ ·) (congrArg WithLp.ofLp hgv)
    rw [Matrix.mulVec_mulVec, orth_T_mul g, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (s • ·) h1; rw [smul_smul, hs2, one_smul] at h2; simpa [Matrix.toLpLin_apply] using h2.symm
  let K : Submodule ℝ (RealVec (m + 1)) := (Submodule.span ℝ ({v} : Set (RealVec (m + 1))))ᗮ
  have hv_ne : v ≠ 0 := fun h => zero_ne_one (by rwa [h, norm_zero] at hv)
  have hfinK : Module.finrank ℝ K = m := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v} : Set (RealVec (m + 1))))
    rw [finrank_span_singleton hv_ne, finrank_euclideanSpace, Fintype.card_fin] at h1
    change 1 + Module.finrank ℝ K = m + 1 at h1; omega
  let b := (stdOrthonormalBasis ℝ K).reindex (finCongr hfinK)
  let w0 : Fin (m + 1) → RealVec (m + 1) := fun i => if hi : i.1 < m then (b ⟨i.1, hi⟩).1 else v
  have hw0 : Orthonormal ℝ w0 := ⟨fun i => by
    by_cases hi : i.1 < m; · rw [show w0 i = (b ⟨i.1, hi⟩).1 from dif_pos hi]; exact b.orthonormal.1 _
    · rw [show w0 i = v from dif_neg hi]; exact hv,
    fun i j hij => by
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · simp only [w0, hi, hj, ↓reduceDIte]; exact b.orthonormal.2 (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · simp only [w0, hi, hj, ↓reduceDIte]; exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b ⟨i.1, hi⟩).2
      · simp only [w0, hi, hj, ↓reduceDIte]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b ⟨j.1, hj⟩).2
      · exact (hij (Fin.ext (by omega))).elim⟩
  let Q0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j => (w0 j).ofLp i
  obtain ⟨_, _, hdet0⟩ := real_orth_of_orthonormal_cols w0 hw0; change Q0.det = 1 ∨ Q0.det = -1 at hdet0
  let ε : ℝ := Q0.det; have hε2 : ε * ε = 1 := by rcases hdet0 with h | h <;> (dsimp only [ε]; rw [h]; norm_num)
  let w : Fin (m + 1) → RealVec (m + 1) := fun i => if hi : i.1 < m then (b ⟨i.1, hi⟩).1 else ε • v
  have hw_orth : Orthonormal ℝ w := ⟨fun i => by
    by_cases hi : i.1 < m; · rw [show w i = (b ⟨i.1, hi⟩).1 from dif_pos hi]; exact b.orthonormal.1 _
    · rw [show w i = ε • v from dif_neg hi, norm_smul, Real.norm_eq_abs, hv, mul_one]; rcases hdet0 with h | h <;> (dsimp only [ε]; rw [h]; norm_num),
    fun i j hij => by
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · simp only [w, hi, hj, ↓reduceDIte]; exact b.orthonormal.2 (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · simp only [w, hi, hj, ↓reduceDIte, real_inner_smul_right]; rw [Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b ⟨i.1, hi⟩).2, mul_zero]
      · simp only [w, hi, hj, ↓reduceDIte, real_inner_smul_left]; rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b ⟨j.1, hj⟩).2, mul_zero]
      · exact (hij (Fin.ext (by omega))).elim⟩
  let Qm : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j => (w j).ofLp i
  obtain ⟨hQmT, hQm, _⟩ := real_orth_of_orthonormal_cols w hw_orth
  have hQm_eq : Qm = Q0 * Matrix.diagonal (fun j : Fin (m + 1) => if j.1 < m then (1 : ℝ) else ε) := by
    ext i j; rw [Matrix.mul_diagonal]; by_cases hj : j.1 < m <;> simp [Qm, Q0, w, w0, hj, mul_comm]
  have hdetQm : Qm.det = 1 := by
    rw [hQm_eq, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_eq_single (⟨m, by omega⟩ : Fin (m + 1))
      (fun j _ hj => by rw [if_pos (by have : j.1 ≠ m := fun h => hj (Fin.ext h); omega)]) (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [lt_self_iff_false, ↓reduceIte]; exact hε2
  let Q : CompactSO (m + 1) := ⟨⟨Qm, (Matrix.mem_orthogonalGroup_iff _ _).mpr hQm⟩, hdetQm⟩
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Qmᵀ * g.1 * Qm
  have hM_entry (i j : Fin (m + 1)) : M i j = ⟪w i, Matrix.toEuclideanLin g.1 (w j)⟫_ℝ := by
    dsimp only [M]; rw [Matrix.mul_assoc]; simp only [Qm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Matrix.toLpLin_apply, Matrix.mulVec]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hM_col (i : Fin (m + 1)) : M i ⟨m, by omega⟩ = if i.1 = m then s else 0 := by
    rw [hM_entry]; simp only [w, lt_self_iff_false, ↓reduceDIte, map_smul, hgv, smul_comm ε s, real_inner_smul_right]
    by_cases hi : i.1 < m
    · rw [if_neg (by omega), dif_pos hi, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b ⟨i.1, hi⟩).2, mul_zero, mul_zero]
    · rw [if_pos (by omega), dif_neg hi, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]; linear_combination s * hε2
  have hM_row (j : Fin (m + 1)) : M ⟨m, by omega⟩ j = if j.1 = m then s else 0 := by
    rw [hM_entry, real_inner_comm, real_orth_adjoint g, real_inner_comm]
    simp only [w, lt_self_iff_false, ↓reduceDIte, map_smul, hginv_v, smul_comm ε s, real_inner_smul_left]
    by_cases hj : j.1 < m
    · rw [if_neg (by omega), dif_pos hj, Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b ⟨j.1, hj⟩).2, mul_zero, mul_zero]
    · rw [if_pos (by omega), dif_neg hj, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]; linear_combination s * hε2
  let gm : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  have hM_blk : M = (Matrix.fromBlocks gm 0 0 (Matrix.diagonal fun _ : Fin 1 => s)).reindex finSumFinEquiv finSumFinEquiv := by
    ext i j; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
    · rw [finSumFinEquiv_symm_of_lt hi, finSumFinEquiv_symm_of_lt hj, Matrix.fromBlocks_apply₁₁]; rfl
    · rw [finSumFinEquiv_symm_of_lt hi, finSumFinEquiv_symm_of_ge hj, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, show j = ⟨m, by omega⟩ from Fin.ext (by dsimp; omega), hM_col, if_neg (by omega)]
    · rw [finSumFinEquiv_symm_of_ge hi, finSumFinEquiv_symm_of_lt hj, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, show i = ⟨m, by omega⟩ from Fin.ext (by dsimp; omega), hM_row, if_neg (by omega)]
    · rw [finSumFinEquiv_symm_of_ge hi, finSumFinEquiv_symm_of_ge hj, Matrix.fromBlocks_apply₂₂, show (⟨i.1 - m, by omega⟩ : Fin 1) = ⟨j.1 - m, by omega⟩ from Subsingleton.elim _ _, Matrix.diagonal_apply_eq, show i = ⟨m, by omega⟩ from Fin.ext (by dsimp; omega), hM_row, if_pos (by omega)]
  have hM_orth : M * Mᵀ = 1 := by calc M * Mᵀ = (Qmᵀ * g.1 * Qm) * (Qmᵀ * g.1ᵀ * Qm) := by simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Qmᵀ * g.1 * (Qm * Qmᵀ) * g.1ᵀ * Qm := by simp only [Matrix.mul_assoc]
    _ = Qmᵀ * (g.1 * g.1ᵀ) * Qm := by rw [hQm, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [orth_mul_T g, Matrix.mul_one, hQmT]
  let g' : Matrix.orthogonalGroup (Fin m) ℝ := ⟨gm, (Matrix.mem_orthogonalGroup_iff _ _).mpr (orth_fromBlocks_topLeft (by rwa [← hM_blk]))⟩
  have hdet_g' : g'.1.det = s * g.1.det := by
    have h1 : M.det = g'.1.det * s := by rw [hM_blk, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal]; simp [g']
    have h2 : M.det = g.1.det := by simp [M, Matrix.det_mul, Matrix.det_transpose, hdetQm]
    linear_combination -g'.1.det * hs2 + s * (h1.symm.trans h2)
  exact ⟨Q, g', hdet_g', hM_blk⟩

/-- Split off a 2D `rot2SO θ` invariant plane from `SO(2k + 2)` via `Q ∈ SO(2k + 2)`. -/
private lemma so_split_rot2_plane {k : ℕ} (g : CompactSO (2 * k + 2)) (u v : RealVec (2 * k + 2)) (θ : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hTu : Matrix.toEuclideanLin g.1.1 u = Real.cos θ • u + Real.sin θ • v)
    (hTv : Matrix.toEuclideanLin g.1.1 v = (-Real.sin θ) • u + Real.cos θ • v) :
    ∃ (h : CompactSO (2 * k + 2)) (g' : CompactSO (2 * k)) (θ' : ℝ), h * g * h⁻¹ = soBlockAppend g' (rot2SO θ') := by
  let S : Submodule ℝ (RealVec (2 * k + 2)) := Submodule.span ℝ ({u, v} : Set (RealVec (2 * k + 2)))
  let K : Submodule ℝ (RealVec (2 * k + 2)) := Sᗮ
  have hfinS : Module.finrank ℝ S = 2 := by
    let bf : Fin 2 → RealVec (2 * k + 2) := ![u, v]
    have hob : Orthonormal ℝ bf := ⟨fun i => by fin_cases i; exacts [hu, hv], fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [bf]; · rw [real_inner_comm]; exact huv⟩
    have hsp : S = Submodule.span ℝ (Set.range bf) := congrArg (Submodule.span ℝ) <| by ext z; simp [bf, eq_comm]; tauto
    rw [hsp, finrank_span_eq_card hob.linearIndependent, Fintype.card_fin]
  have hfinK : Module.finrank ℝ K = 2 * k := by
    have h1 := Submodule.finrank_add_finrank_orthogonal S
    rw [hfinS, finrank_euclideanSpace, Fintype.card_fin] at h1; change 2 + Module.finrank ℝ K = 2 * k + 2 at h1; omega
  let b := (stdOrthonormalBasis ℝ K).reindex (finCongr hfinK)
  have hb_orth (i : Fin (2 * k)) : ⟪(b i).1, u⟫_ℝ = 0 ∧ ⟪(b i).1, v⟫_ℝ = 0 :=
    ⟨by rw [real_inner_comm]; exact (b i).2 u (Submodule.subset_span (by simp)),
     by rw [real_inner_comm]; exact (b i).2 v (Submodule.subset_span (by simp))⟩
  let w0 : Fin (2 * k + 2) → RealVec (2 * k + 2) := fun i =>
    if hi : i.1 < 2 * k then (b ⟨i.1, hi⟩).1 else if i.1 = 2 * k then u else v
  have hw0 : Orthonormal ℝ w0 := ⟨fun i => by
    by_cases h1 : i.1 < 2 * k; · rw [show w0 i = (b ⟨i.1, h1⟩).1 from dif_pos h1]; exact b.orthonormal.1 _
    · by_cases h2 : i.1 = 2 * k; · rw [show w0 i = u by dsimp only [w0]; rw [dif_neg h1, if_pos h2]]; exact hu
      · rw [show w0 i = v by dsimp only [w0]; rw [dif_neg h1, if_neg h2]]; exact hv,
    fun i j hij => by
      by_cases hi : i.1 < 2 * k <;> by_cases hj : j.1 < 2 * k
      · simp only [w0, hi, hj, ↓reduceDIte]; exact b.orthonormal.2 (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · simp only [w0, hi, hj, ↓reduceDIte]; split_ifs; exact (hb_orth _).1; exact (hb_orth _).2
      · simp only [w0, hi, hj, ↓reduceDIte]; split_ifs <;> rw [real_inner_comm]; exact (hb_orth _).1; exact (hb_orth _).2
      · simp only [w0, hi, hj, ↓reduceDIte]
        by_cases hi2 : i.1 = 2 * k <;> by_cases hj2 : j.1 = 2 * k
        · exact (hij (Fin.ext (by omega))).elim
        · simp [hi2, hj2, huv]
        · simp [hi2, hj2]; rw [real_inner_comm]; exact huv
        · exact (hij (Fin.ext (by omega))).elim⟩
  let Q0 : Matrix (Fin (2 * k + 2)) (Fin (2 * k + 2)) ℝ := Matrix.of fun i j => (w0 j).ofLp i
  obtain ⟨_, _, hdet0⟩ := real_orth_of_orthonormal_cols w0 hw0; change Q0.det = 1 ∨ Q0.det = -1 at hdet0
  let ε : ℝ := Q0.det; have hε2 : ε * ε = 1 := by rcases hdet0 with h | h <;> (dsimp only [ε]; rw [h]; norm_num)
  let θ' : ℝ := if ε = 1 then θ else -θ
  have hcos' : Real.cos θ' = Real.cos θ := by by_cases h : ε = 1 <;> simp [θ', h, Real.cos_neg]
  have hsin' : Real.sin θ' = ε * Real.sin θ := by rcases hdet0 with h | h <;> (simp only [θ', ε, h]; norm_num)
  let v' : RealVec (2 * k + 2) := ε • v
  have hTu' : Matrix.toEuclideanLin g.1.1 u = Real.cos θ' • u + Real.sin θ' • v' := by
    rw [hTu, hcos', hsin']; simp only [v', smul_smul]; rw [mul_assoc, mul_comm (Real.sin θ) ε, ← mul_assoc, hε2, one_mul]
  have hTv' : Matrix.toEuclideanLin g.1.1 v' = (-Real.sin θ') • u + Real.cos θ' • v' := by
    apply WithLp.ofLp_injective; ext i
    have hi := congrArg (fun z : RealVec (2 * k + 2) => z.ofLp i) hTv
    simp only [v', map_smul, hcos', hsin', WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi]; ring
  have hTinv_u : Matrix.toEuclideanLin g.1.1ᵀ u = Real.cos θ' • u + (-Real.sin θ') • v' := by
    have h1 : Matrix.toEuclideanLin g.1.1 (Real.cos θ' • u + (-Real.sin θ') • v') = u := by
      rw [map_add, map_smul, map_smul, hTu', hTv']; apply WithLp.ofLp_injective; ext i; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination (u.ofLp i) * Real.cos_sq_add_sin_sq θ'
    conv_lhs => rw [← h1]
    apply WithLp.ofLp_injective; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, orth_T_mul g.1]
  have hTinv_v : Matrix.toEuclideanLin g.1.1ᵀ v' = Real.sin θ' • u + Real.cos θ' • v' := by
    have h1 : Matrix.toEuclideanLin g.1.1 (Real.sin θ' • u + Real.cos θ' • v') = v' := by
      rw [map_add, map_smul, map_smul, hTu', hTv']; apply WithLp.ofLp_injective; ext i; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination (v'.ofLp i) * Real.cos_sq_add_sin_sq θ'
    conv_lhs => rw [← h1]
    apply WithLp.ofLp_injective; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, orth_T_mul g.1]
  let w : Fin (2 * k + 2) → RealVec (2 * k + 2) := fun i =>
    if hi : i.1 < 2 * k then (b ⟨i.1, hi⟩).1 else if i.1 = 2 * k then u else v'
  have hv'n : ‖v'‖ = 1 := by simp only [v', norm_smul, Real.norm_eq_abs, hv, mul_one]; rcases hdet0 with h | h <;> (dsimp only [ε]; rw [h]; norm_num)
  have huv' : ⟪u, v'⟫_ℝ = 0 := by simp [v', real_inner_smul_right, huv]
  have hw : Orthonormal ℝ w := ⟨fun i => by
    by_cases h1 : i.1 < 2 * k; · rw [show w i = (b ⟨i.1, h1⟩).1 from dif_pos h1]; exact b.orthonormal.1 _
    · by_cases h2 : i.1 = 2 * k; · rw [show w i = u by dsimp only [w]; rw [dif_neg h1, if_pos h2]]; exact hu
      · rw [show w i = v' by dsimp only [w]; rw [dif_neg h1, if_neg h2]]; exact hv'n,
    fun i j hij => by
      by_cases hi : i.1 < 2 * k <;> by_cases hj : j.1 < 2 * k
      · simp only [w, hi, hj, ↓reduceDIte]; exact b.orthonormal.2 (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · simp only [w, hi, hj, ↓reduceDIte]; split_ifs; exact (hb_orth _).1; simp [v', real_inner_smul_right, (hb_orth _).2]
      · simp only [w, hi, hj, ↓reduceDIte]; split_ifs <;> rw [real_inner_comm]; exact (hb_orth _).1; simp [v', real_inner_smul_right, (hb_orth _).2]
      · simp only [w, hi, hj, ↓reduceDIte]
        by_cases hi2 : i.1 = 2 * k <;> by_cases hj2 : j.1 = 2 * k
        · exact (hij (Fin.ext (by omega))).elim
        · simp [hi2, hj2, huv']
        · simp [hi2, hj2]; rw [real_inner_comm]; exact huv'
        · exact (hij (Fin.ext (by omega))).elim⟩
  let Qm : Matrix (Fin (2 * k + 2)) (Fin (2 * k + 2)) ℝ := Matrix.of fun i j => (w j).ofLp i
  obtain ⟨hQmT, hQm, _⟩ := real_orth_of_orthonormal_cols w hw
  have hQm_eq : Qm = Q0 * Matrix.diagonal (fun j : Fin (2 * k + 2) => if j.1 = 2 * k + 1 then ε else 1) := by
    ext i j; rw [Matrix.mul_diagonal]; by_cases h1 : j.1 < 2 * k; · simp [Qm, Q0, w, w0, h1, show j.1 ≠ 2 * k + 1 by omega]
    · by_cases h2 : j.1 = 2 * k; · simp [Qm, Q0, w, w0, h2]
      · simp [Qm, Q0, w, w0, v', show j.1 = 2 * k + 1 by omega, mul_comm]
  have hdetQm : Qm.det = 1 := by
    rw [hQm_eq, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_eq_single (⟨2 * k + 1, by omega⟩ : Fin (2 * k + 2))
      (fun j _ hj => if_neg (fun h => hj (Fin.ext h))) (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
    exact hε2
  let Q : CompactSO (2 * k + 2) := ⟨⟨Qm, (Matrix.mem_orthogonalGroup_iff _ _).mpr hQm⟩, hdetQm⟩
  let M : Matrix (Fin (2 * k + 2)) (Fin (2 * k + 2)) ℝ := Qmᵀ * g.1.1 * Qm
  have hM_entry (i j : Fin (2 * k + 2)) : M i j = ⟪w i, Matrix.toEuclideanLin g.1.1 (w j)⟫_ℝ := by
    dsimp only [M]; rw [Matrix.mul_assoc]; simp only [Qm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Matrix.toLpLin_apply, Matrix.mulVec]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let gm : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ := Matrix.of fun i j => M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  have hM_blk : M = (Matrix.fromBlocks gm 0 0 (rot2SO θ').1.1).reindex finSumFinEquiv finSumFinEquiv := by
    ext i j; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    by_cases hi : i.1 < 2 * k <;> by_cases hj : j.1 < 2 * k
    · rw [finSumFinEquiv_symm_of_lt hi, finSumFinEquiv_symm_of_lt hj, Matrix.fromBlocks_apply₁₁]; rfl
    · rw [finSumFinEquiv_symm_of_lt hi, finSumFinEquiv_symm_of_ge hj, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hM_entry]
      have hbi := hb_orth ⟨i.1, hi⟩; simp only [w, hi, hj, ↓reduceDIte]
      by_cases hj2 : j.1 = 2 * k
      · rw [if_pos hj2, hTu', inner_add_right, real_inner_smul_right, real_inner_smul_right, hbi.1, show ⟪(b ⟨i.1, hi⟩).1, v'⟫_ℝ = 0 by simp [v', real_inner_smul_right, hbi.2]]; ring
      · rw [if_neg hj2, hTv', inner_add_right, real_inner_smul_right, real_inner_smul_right, hbi.1, show ⟪(b ⟨i.1, hi⟩).1, v'⟫_ℝ = 0 by simp [v', real_inner_smul_right, hbi.2]]; ring
    · rw [finSumFinEquiv_symm_of_ge hi, finSumFinEquiv_symm_of_lt hj, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hM_entry, real_inner_comm, real_orth_adjoint g.1, real_inner_comm]
      have hbj := hb_orth ⟨j.1, hj⟩; simp only [w, hi, hj, ↓reduceDIte]
      have hbu : ⟪u, (b ⟨j.1, hj⟩).1⟫_ℝ = 0 := by rw [real_inner_comm]; exact hbj.1
      have hbv : ⟪v', (b ⟨j.1, hj⟩).1⟫_ℝ = 0 := by rw [real_inner_comm]; simp [v', real_inner_smul_right, hbj.2]
      by_cases hi2 : i.1 = 2 * k
      · rw [if_pos hi2, hTinv_u, inner_add_left, real_inner_smul_left, real_inner_smul_left, hbu, hbv]; ring
      · rw [if_neg hi2, hTinv_v, inner_add_left, real_inner_smul_left, real_inner_smul_left, hbu, hbv]; ring
    · rw [finSumFinEquiv_symm_of_ge hi, finSumFinEquiv_symm_of_ge hj, Matrix.fromBlocks_apply₂₂, hM_entry]; simp only [w, hi, hj, ↓reduceDIte]
      have hvu' : ⟪v', u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv'
      by_cases hi2 : i.1 = 2 * k <;> by_cases hj2 : j.1 = 2 * k
      · rw [show (⟨i.1 - 2 * k, by omega⟩ : Fin 2) = 0 from Fin.ext (by dsimp; omega), show (⟨j.1 - 2 * k, by omega⟩ : Fin 2) = 0 from Fin.ext (by dsimp; omega), if_pos hi2, if_pos hj2, hTu']; simp [inner_add_right, real_inner_smul_right, hu, huv', rot2SO]
      · rw [show (⟨i.1 - 2 * k, by omega⟩ : Fin 2) = 0 from Fin.ext (by dsimp; omega), show (⟨j.1 - 2 * k, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega), if_pos hi2, if_neg hj2, hTv']; simp [inner_add_right, real_inner_smul_right, hu, huv', rot2SO]
      · rw [show (⟨i.1 - 2 * k, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega), show (⟨j.1 - 2 * k, by omega⟩ : Fin 2) = 0 from Fin.ext (by dsimp; omega), if_neg hi2, if_pos hj2, hTu']; simp [inner_add_right, real_inner_smul_right, hv'n, hvu', rot2SO]
      · rw [show (⟨i.1 - 2 * k, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega), show (⟨j.1 - 2 * k, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega), if_neg hi2, if_neg hj2, hTv']; simp [inner_add_right, real_inner_smul_right, hv'n, hvu', rot2SO]
  have hM_orth : M * Mᵀ = 1 := by calc M * Mᵀ = (Qmᵀ * g.1.1 * Qm) * (Qmᵀ * g.1.1ᵀ * Qm) := by simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Qmᵀ * g.1.1 * (Qm * Qmᵀ) * g.1.1ᵀ * Qm := by simp only [Matrix.mul_assoc]
    _ = Qmᵀ * (g.1.1 * g.1.1ᵀ) * Qm := by rw [hQm, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [orth_mul_T g.1, Matrix.mul_one, hQmT]
  have hdet_gm : gm.det = 1 := by
    have h1 : M.det = gm.det * (rot2SO θ').1.1.det := by rw [hM_blk, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
    have h2 : M.det = 1 := by simp [M, Matrix.det_mul, Matrix.det_transpose, hdetQm, g.2]
    rw [h2, (rot2SO θ').2, mul_one] at h1; exact h1.symm
  exact ⟨Q⁻¹, ⟨⟨gm, (Matrix.mem_orthogonalGroup_iff _ _).mpr (orth_fromBlocks_topLeft (by rwa [← hM_blk]))⟩, hdet_gm⟩, θ', Subtype.ext <| Subtype.ext hM_blk⟩

private lemma fromBlocks_diag_merge {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) :
    ((Matrix.fromBlocks ((Matrix.fromBlocks A 0 0 (Matrix.diagonal fun _ : Fin 1 => c)).reindex finSumFinEquiv finSumFinEquiv) 0 0
      (Matrix.diagonal fun _ : Fin 1 => c)).reindex finSumFinEquiv finSumFinEquiv) =
    (Matrix.fromBlocks A 0 0 (Matrix.diagonal fun _ : Fin 2 => c)).reindex finSumFinEquiv finSumFinEquiv := by
  ext a b; simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
  · rw [finSumFinEquiv_symm_of_lt (m := m + 1) (n := 1) (by omega), finSumFinEquiv_symm_of_lt (m := m + 1) (n := 1) (by omega), Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, finSumFinEquiv_symm_of_lt ha, finSumFinEquiv_symm_of_lt hb, finSumFinEquiv_symm_of_lt (m := m) (n := 2) ha, finSumFinEquiv_symm_of_lt (m := m) (n := 2) hb, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁]
  · rw [finSumFinEquiv_symm_of_lt (m := m) (n := 2) ha, finSumFinEquiv_symm_of_ge (m := m) (n := 2) hb, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    by_cases hb1 : b.1 < m + 1
    · rw [finSumFinEquiv_symm_of_lt (m := m + 1) (n := 1) (by omega), finSumFinEquiv_symm_of_lt (m := m + 1) (n := 1) hb1, Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, finSumFinEquiv_symm_of_lt ha, finSumFinEquiv_symm_of_ge (m := m) (n := 1) (by omega), Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · rw [finSumFinEquiv_symm_of_lt (m := m + 1) (n := 1) (by omega), finSumFinEquiv_symm_of_ge (m := m + 1) (n := 1) hb1, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · rw [finSumFinEquiv_symm_of_ge (m := m) (n := 2) ha, finSumFinEquiv_symm_of_lt (m := m) (n := 2) hb, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    by_cases ha1 : a.1 < m + 1
    · rw [finSumFinEquiv_symm_of_lt (m := m + 1) (n := 1) ha1, finSumFinEquiv_symm_of_lt (m := m + 1) (n := 1) (by omega), Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, finSumFinEquiv_symm_of_ge (m := m) (n := 1) (by omega), finSumFinEquiv_symm_of_lt hb, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · rw [finSumFinEquiv_symm_of_ge (m := m + 1) (n := 1) ha1, finSumFinEquiv_symm_of_lt (m := m + 1) (n := 1) (by omega), Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · rw [finSumFinEquiv_symm_of_ge (m := m) (n := 2) ha, finSumFinEquiv_symm_of_ge (m := m) (n := 2) hb, Matrix.fromBlocks_apply₂₂]
    by_cases ha1 : a.1 < m + 1 <;> by_cases hb1 : b.1 < m + 1
    · rw [finSumFinEquiv_symm_of_lt (m := m + 1) (n := 1) ha1, finSumFinEquiv_symm_of_lt (m := m + 1) (n := 1) hb1, Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, finSumFinEquiv_symm_of_ge (m := m) (n := 1) (by omega), finSumFinEquiv_symm_of_ge (m := m) (n := 1) (by omega), Matrix.fromBlocks_apply₂₂, show (⟨a.1 - m, by omega⟩ : Fin 1) = ⟨b.1 - m, by omega⟩ from Subsingleton.elim _ _, Matrix.diagonal_apply_eq, show (⟨a.1 - m, by omega⟩ : Fin 2) = ⟨b.1 - m, by omega⟩ from Fin.ext (by dsimp; omega), Matrix.diagonal_apply_eq]
    · rw [finSumFinEquiv_symm_of_lt (m := m + 1) (n := 1) ha1, finSumFinEquiv_symm_of_ge (m := m + 1) (n := 1) hb1, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]; simp [show (⟨a.1 - m, by omega⟩ : Fin 2) ≠ ⟨b.1 - m, by omega⟩ from fun h => by have := Fin.mk.inj h; omega]
    · rw [finSumFinEquiv_symm_of_ge (m := m + 1) (n := 1) ha1, finSumFinEquiv_symm_of_lt (m := m + 1) (n := 1) hb1, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]; simp [show (⟨a.1 - m, by omega⟩ : Fin 2) ≠ ⟨b.1 - m, by omega⟩ from fun h => by have := Fin.mk.inj h; omega]
    · rw [finSumFinEquiv_symm_of_ge (m := m + 1) (n := 1) ha1, finSumFinEquiv_symm_of_ge (m := m + 1) (n := 1) hb1, Matrix.fromBlocks_apply₂₂, show (⟨a.1 - (m + 1), by omega⟩ : Fin 1) = ⟨b.1 - (m + 1), by omega⟩ from Subsingleton.elim _ _, Matrix.diagonal_apply_eq, show (⟨a.1 - m, by omega⟩ : Fin 2) = ⟨b.1 - m, by omega⟩ from Fin.ext (by dsimp; omega), Matrix.diagonal_apply_eq]

/-- **All-Rank Maximal-Torus Conjugacy for `CompactSO (2 * k)`:**
every `g ∈ CompactSO (2 * k)` is conjugate in `CompactSO (2 * k)` to `soEvenTorus k θ`. -/
theorem soEven_exists_conj_torus : ∀ (k : ℕ) (g : CompactSO (2 * k)),
    ∃ (h : CompactSO (2 * k)) (θ : Fin k → ℝ), h * g * h⁻¹ = soEvenTorus k θ
  | 0, g => ⟨1, Fin.elim0, Subtype.ext <| Subtype.ext <| by ext i; exact i.elim0⟩
  | k + 1, g => by
    let T := Matrix.toEuclideanLin g.1.1; let Tinv := Matrix.toEuclideanLin g.1.1ᵀ
    have hTTinv (x : RealVec (2 * k + 2)) : T (Tinv x) = x := by apply WithLp.ofLp_injective; simp [T, Tinv, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, orth_mul_T g.1]
    have hSymm : (T + Tinv).IsSymmetric := fun x y => by
      change ⟪T x + Tinv x, y⟫_ℝ = ⟪x, T y + Tinv y⟫_ℝ
      have h1 : ⟪T x, y⟫_ℝ = ⟪x, Tinv y⟫_ℝ := real_orth_adjoint g.1 x y
      have h2 : ⟪Tinv x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by rw [real_inner_comm, ← real_orth_adjoint g.1 y x, real_inner_comm]
      rw [inner_add_left, inner_add_right, h1, h2, add_comm]
    have hfin : Module.finrank ℝ (RealVec (2 * k + 2)) = 2 * k + 2 := by simp [finrank_euclideanSpace]
    let u := hSymm.eigenvectorBasis hfin ⟨0, by omega⟩
    let lam := hSymm.eigenvalues hfin ⟨0, by omega⟩
    have hu : ‖u‖ = 1 := (hSymm.eigenvectorBasis hfin).orthonormal.1 ⟨0, by omega⟩
    have heig : T u + Tinv u = lam • u := hSymm.apply_eigenvectorBasis hfin ⟨0, by omega⟩
    let c : ℝ := ⟪u, T u⟫_ℝ
    have hlam : lam = 2 * c := by
      have h1 := congrArg (fun z => ⟪u, z⟫_ℝ) heig
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h1
      have h2 : ⟪u, Tinv u⟫_ℝ = c := by rw [← real_orth_adjoint g.1 u u, real_inner_comm]
      linarith
    have hTTu : T (T u) = (2 * c) • T u - u := by have h1 := congrArg T heig; rw [map_add, hTTinv, map_smul, hlam] at h1; exact eq_sub_of_add_eq h1
    let r : RealVec (2 * k + 2) := T u - c • u
    have hur : ⟪u, r⟫_ℝ = 0 := by simp [r, inner_sub_right, real_inner_smul_right, hu, c]
    have hTu_n : ‖T u‖ = 1 := by have h1 := real_orth_isometry g.1 u u; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu] at h1; nlinarith [norm_nonneg (T u)]
    have hr_sq : ‖r‖ ^ 2 = 1 - c ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [r, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hTu_n, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
      rw [show ⟪T u, u⟫_ℝ = c by rw [real_inner_comm]]; change 1 ^ 2 - c * c - (c * c - c ^ 2) = 1 - c ^ 2; ring
    have hstep : ∃ (h₁ : CompactSO (2 * k + 2)) (g' : CompactSO (2 * k)) (θ' : ℝ), h₁ * g * h₁⁻¹ = soBlockAppend g' (rot2SO θ') := by
      by_cases hr0 : r = 0
      · have hTu_eq : T u = c • u := sub_eq_zero.mp hr0
        have hc_sq : c = 1 ∨ c = -1 := sq_eq_one_iff.mp (by rw [hr0, norm_zero, zero_pow two_ne_zero] at hr_sq; linarith)
        obtain ⟨Q₁, g₁, hdet1, hM1⟩ := orth_split_unit_eigvec g.1 hc_sq u hu hTu_eq
        rw [g.2, mul_one] at hdet1
        have hc2 : c * c = 1 := by rcases hc_sq with hc | hc <;> rw [hc] <;> norm_num
        have hcg1 : c • g₁.1 ∈ Matrix.orthogonalGroup (Fin (2 * k + 1)) ℝ := by
          rw [Matrix.mem_orthogonalGroup_iff]; simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, one_smul, orth_mul_T g₁]
        have hcg1_det : (c • g₁.1).det = 1 := by
          rw [Matrix.det_smul, Fintype.card_fin, hdet1]; rcases hc_sq with hc | hc <;> rw [hc] <;> simp [Odd.neg_one_pow ⟨k, rfl⟩]
        obtain ⟨u₁, hu₁_n, hu₁_fix⟩ := soOdd_exists_unit_fixed k ⟨⟨c • g₁.1, hcg1⟩, hcg1_det⟩
        have hg₁u₁ : Matrix.toEuclideanLin g₁.1 u₁ = c • u₁ := by
          have h1 : c • Matrix.toEuclideanLin g₁.1 u₁ = u₁ := by
            apply WithLp.ofLp_injective; simpa [Matrix.toLpLin_apply, Matrix.smul_mulVec] using congrArg WithLp.ofLp hu₁_fix
          have h2 := congrArg (c • ·) h1; rwa [smul_smul, hc2, one_smul] at h2
        obtain ⟨Q₂, g₂, hdet2, hM2⟩ := orth_split_unit_eigvec g₁ hc_sq u₁ hu₁_n hg₁u₁
        have hg₂_det : g₂.1.det = 1 := by rw [hdet2, hdet1, hc2]
        let g' : CompactSO (2 * k) := ⟨g₂, hg₂_det⟩; let θ' : ℝ := if c = 1 then 0 else Real.pi
        refine ⟨soBlockAppend Q₂⁻¹ 1 * Q₁⁻¹, g', θ', Subtype.ext <| Subtype.ext ?_⟩
        have hQ2c : (soBlockAppend Q₂⁻¹ (1 : CompactSO 1) * (Q₁⁻¹ * g * Q₁) * (soBlockAppend Q₂⁻¹ 1)⁻¹).1.1 =
            (Matrix.fromBlocks (Q₂.1.1ᵀ * g₁.1 * Q₂.1.1) 0 0 (Matrix.diagonal fun _ : Fin 1 => c)).reindex finSumFinEquiv finSumFinEquiv := by
          change (soBlockAppend Q₂⁻¹ (1 : CompactSO 1)).1.1 * (Q₁.1.1ᵀ * g.1.1 * Q₁.1.1) * (soBlockAppend Q₂⁻¹ (1 : CompactSO 1)).1.1ᵀ = _
          rw [hM1]; change Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks Q₂.1.1ᵀ 0 0 1) *
            Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks g₁.1 0 0 (Matrix.diagonal fun _ : Fin 1 => c)) *
            (Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks Q₂.1.1ᵀ 0 0 1))ᵀ = _
          rw [show (Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks Q₂.1.1ᵀ 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))ᵀ =
              Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks Q₂.1.1 0 0 1) by
              change (Matrix.reindex _ _ _)ᵀ = _; rw [Matrix.transpose_reindex, Matrix.fromBlocks_transpose, Matrix.transpose_transpose, Matrix.transpose_one]; rfl,
            ← map_mul, ← map_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
        have hgrp : (soBlockAppend Q₂⁻¹ (1 : CompactSO 1) * Q₁⁻¹) * g * (soBlockAppend Q₂⁻¹ 1 * Q₁⁻¹)⁻¹ =
            soBlockAppend Q₂⁻¹ 1 * (Q₁⁻¹ * g * Q₁) * (soBlockAppend Q₂⁻¹ 1)⁻¹ := by group
        have hrot : (rot2SO θ').1.1 = Matrix.diagonal (fun _ : Fin 2 => c) := by
          ext p q; rcases hc_sq with hc | hc <;> (fin_cases p <;> fin_cases q <;> simp [θ', hc, rot2SO] <;> norm_num)
        rw [hgrp, hQ2c, hM2]; change _ = (Matrix.fromBlocks g₂.1 0 0 (rot2SO θ').1.1).reindex finSumFinEquiv finSumFinEquiv
        rw [hrot]; exact fromBlocks_diag_merge g₂.1 c
      · have hs_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0; let s : ℝ := ‖r‖; have hs0 : 0 < s := hs_pos
        let v : RealVec (2 * k + 2) := s⁻¹ • r
        have hv : ‖v‖ = 1 := by simp only [v, norm_smul, Real.norm_eq_abs, abs_inv]; rw [show ‖r‖ = s from rfl, abs_of_pos hs0, inv_mul_cancel₀ hs0.ne']
        have huv : ⟪u, v⟫_ℝ = 0 := by simp [v, real_inner_smul_right, hur]
        let θ₀ : ℝ := Real.arccos c
        have hcos0 : Real.cos θ₀ = c := Real.cos_arccos (by nlinarith) (by nlinarith)
        have hsin0 : Real.sin θ₀ = s := by rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by dsimp [s]; linarith, Real.sqrt_sq hs0.le]
        have hTu0 : T u = Real.cos θ₀ • u + Real.sin θ₀ • v := by
          rw [hcos0, hsin0]; apply WithLp.ofLp_injective; ext i
          simp only [v, r, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hs0.ne']; ring
        have hTv0 : T v = (-Real.sin θ₀) • u + Real.cos θ₀ • v := by
          have h1 : s • T v = T r := by simp only [v, map_smul, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
          have h2 : T r = c • T u - u := by simp only [r, map_sub, map_smul, hTTu]; module
          have h3 : c • T u - u = s • ((-s) • u + c • v) := by
            rw [hTu0, hcos0, hsin0]; apply WithLp.ofLp_injective; ext i
            simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            linear_combination (u.ofLp i) * (by dsimp [s]; linarith : c ^ 2 + s ^ 2 = 1)
          rw [hcos0, hsin0]; exact smul_right_injective (RealVec (2 * k + 2)) hs0.ne' (h1.trans (h2.trans h3))
        exact so_split_rot2_plane g u v θ₀ hu hv huv hTu0 hTv0
    obtain ⟨h₁, g', θ', hh₁⟩ := hstep
    obtain ⟨h₂, θ, hh₂⟩ := soEven_exists_conj_torus k g'
    refine ⟨soBlockAppend h₂ 1 * h₁, Fin.snoc θ θ', ?_⟩
    calc (soBlockAppend h₂ 1 * h₁) * g * (soBlockAppend h₂ 1 * h₁)⁻¹
        = soBlockAppend h₂ 1 * (h₁ * g * h₁⁻¹) * (soBlockAppend h₂ 1)⁻¹ := by group
      _ = soBlockAppend (h₂ * g' * h₂⁻¹) (rot2SO θ') := by rw [hh₁, soBlockAppend_inv, soBlockAppend_mul, soBlockAppend_mul]; simp
      _ = soEvenTorus (k + 1) (Fin.snoc θ θ') := by rw [hh₂, soEvenTorus, Fin.init_snoc, Fin.snoc_last]

/-- **All-Rank Maximal-Torus Conjugacy for `CompactSO (2 * k + 1)`:**
every `g ∈ CompactSO (2 * k + 1)` is conjugate in `CompactSO (2 * k + 1)` to `soOddTorus k θ`. -/
theorem soOdd_exists_conj_torus (k : ℕ) (g : CompactSO (2 * k + 1)) :
    ∃ (h : CompactSO (2 * k + 1)) (θ : Fin k → ℝ), h * g * h⁻¹ = soOddTorus k θ := by
  obtain ⟨v, hv, hgv⟩ := soOdd_exists_unit_fixed k g
  obtain ⟨Q, g', hdet', hM⟩ := orth_split_unit_eigvec g.1 (Or.inl rfl) v hv (by simpa using hgv)
  rw [one_mul, g.2] at hdet'
  let g0 : CompactSO (2 * k) := ⟨g', hdet'⟩
  obtain ⟨h₀, θ, hh₀⟩ := soEven_exists_conj_torus k g0
  have hQ : Q⁻¹ * g * Q = soBlockAppend g0 1 := Subtype.ext <| Subtype.ext <| by
    change Q.1.1ᵀ * g.1.1 * Q.1.1 = _; rw [hM]; simp only [Matrix.diagonal_one]; rfl
  refine ⟨soBlockAppend h₀ 1 * Q⁻¹, θ, ?_⟩
  calc (soBlockAppend h₀ 1 * Q⁻¹) * g * (soBlockAppend h₀ 1 * Q⁻¹)⁻¹
      = soBlockAppend h₀ 1 * (Q⁻¹ * g * Q) * (soBlockAppend h₀ 1)⁻¹ := by group
    _ = soBlockAppend (h₀ * g0 * h₀⁻¹) 1 := by rw [hQ, soBlockAppend_inv, soBlockAppend_mul, soBlockAppend_mul]; simp
    _ = soOddTorus k θ := by rw [hh₀, soOddTorus]

end
end EverythingIsALie.CompactLie