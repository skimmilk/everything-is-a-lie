/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.MaximalTorusConjugacy
import EverythingIsALie.CompactLie.E6.GroupIrreps
import EverythingIsALie.CompactLie.E6.CharacterDensity
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# All-Weight Compact `E₆` Unitary Group Representations and Haar–Schur Character Orthogonality

For EVERY dominant weight label `lam : Fin 6 → ℕ` of compact exceptional `E₆ = CompactE6`:
1. Combines `e6Exp_surjective` and `e6Exp_preserves_lieSubmodule` to prove full `CompactE6`-invariance
   of `e6IrrepSubmodule lam` and construct the continuous unitary group representation
   `e6GroupIrrep lam : CompactE6 →* Module.End ℂ (e6IrrepSpace lam)`.
2. Defines the continuous conjugation-invariant complex character
   `e6GroupIrrepChar lam g := LinearMap.trace ℂ _ (e6GroupIrrep lam g)`, matching `e6WeylChar lam`
   identically on `e6TorusAngle`, with exact charge conjugation
   `e6GroupIrrepChar (e6ConjWt lam) g = star (e6GroupIrrepChar lam g)` and exact `ℤ₃`-center
   triality eigenvalue `e6GroupIrrepChar lam (e6CenterGen * g) = ω^{triality(lam)} * e6GroupIrrepChar lam g`.
3. Differentiates along `t ↦ e6Exp X t` at `t = 0` to prove `CompactE6`-equivariant intertwiners
   are `𝔢₆(ℂ)`-equivariant, yielding full Group Schur's Lemma (`lam ≠ mu → T = 0`; `lam = mu → T = c • id`).
4. Uses Mathlib Haar-measure averaging to prove all-weight Haar–Schur character orthogonality
   `∫ g : CompactE6, star (e6GroupIrrepChar lam g) * e6GroupIrrepChar mu g ∂μ = if lam = mu then 1 else 0`
   for every left-invariant Borel probability measure `μ` on `CompactE6` (in particular `e6HaarMeasure`).
-/

namespace EverythingIsALie.CompactLie.E6Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module MeasureTheory EverythingIsALie.Lie
open EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6
open EverythingIsALie.CompactLie.E6GUT EverythingIsALie.CompactLie.E6TorusConj
open EverythingIsALie.Lie.HighestWeight
noncomputable section

/-! ### 1. Full `CompactE6`-Invariance, Unitary Group Representation `e6GroupIrrep`, and Continuity -/

/-- Every `g : CompactE6` preserves every `E6C`-submodule of `E6TensorSpace lam`. -/
theorem compactE6_preserves_lieSubmodule {lam : Fin 6 → ℕ}
    (V : LieSubmodule ℂ E6C (E6TensorSpace lam)) (g : CompactE6)
    {v : E6TensorSpace lam} (hv : v ∈ V) :
    e6TensorGroupAct lam g v ∈ V := by
  obtain ⟨X, rfl⟩ := e6Exp_surjective g
  exact e6Exp_preserves_lieSubmodule V X 1 hv

/-- All-weight compact group representation `CompactE6 →* End_ℂ(e6IrrepSpace lam)`. -/
def e6GroupIrrep (lam : Fin 6 → ℕ) : CompactE6 →* Module.End ℂ (e6IrrepSpace lam) where
  toFun g := (e6TensorGroupAct lam g).restrict fun _ hv =>
    compactE6_preserves_lieSubmodule (e6IrrepSubmodule lam) g hv
  map_one' := LinearMap.ext fun v => Subtype.ext (by
    change e6TensorGroupAct lam 1 v.1 = v.1; rw [map_one]; rfl)
  map_mul' g h := LinearMap.ext fun v => Subtype.ext (by
    change e6TensorGroupAct lam (g * h) v.1 = e6TensorGroupAct lam g (e6TensorGroupAct lam h v.1)
    rw [map_mul]; rfl)

private lemma inner_toEuclideanLin_adj' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    inner ℂ (Matrix.toEuclideanLin A u) v = inner ℂ u (Matrix.toEuclideanLin Aᴴ v) := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    RCLike.inner_apply, map_sum, map_mul, starRingEnd_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Unitarity of `e6GroupIrrep lam g` on the Hermitian inner product space `e6IrrepSpace lam`. -/
theorem e6GroupIrrep_unitary (lam : Fin 6 → ℕ) (g : CompactE6) (u v : e6IrrepSpace lam) :
    inner ℂ (e6GroupIrrep lam g u) (e6GroupIrrep lam g v) = inner ℂ u v := by
  change inner ℂ (Matrix.toEuclideanLin (e6TensorGroupMat lam g) u.1)
      (Matrix.toEuclideanLin (e6TensorGroupMat lam g) v.1) = inner ℂ u.1 v.1
  rw [inner_toEuclideanLin_adj']
  have h1 : Matrix.toEuclideanLin (e6TensorGroupMat lam g)ᴴ
      (Matrix.toEuclideanLin (e6TensorGroupMat lam g) v.1) = v.1 := by
    apply WithLp.ofLp_injective
    change (e6TensorGroupMat lam g)ᴴ *ᵥ (e6TensorGroupMat lam g *ᵥ v.1.ofLp) = v.1.ofLp
    rw [Matrix.mulVec_mulVec, e6TensorGroupMat_conjTranspose_mul, Matrix.one_mulVec]
  rw [h1]

private lemma continuous_e6_mat27 : Continuous (fun g : CompactE6 => g.1.1) :=
  (continuous_subtype_val : Continuous fun x : Matrix.unitaryGroup (Fin 27) ℂ => x.1).comp continuous_subtype_val

private lemma continuous_e6AdO78_entry (i j : Fin 78) :
    Continuous (fun g : CompactE6 => (e6AdO78 g).1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp
    ((continuous_subtype_val : Continuous fun x : Matrix.orthogonalGroup (Fin 78) ℝ => x.1).comp continuous_e6AdO78))

/-- Continuity of `g ↦ LinearMap.toContinuousLinearMap (e6GroupIrrep lam g)`. -/
theorem continuous_e6GroupIrrep_clm (lam : Fin 6 → ℕ) :
    Continuous (fun g : CompactE6 => LinearMap.toContinuousLinearMap (e6GroupIrrep lam g)) := by
  let V := e6IrrepSubmodule lam
  let toEndV : (E6TensorIdx lam → E6TensorIdx lam → ℂ) →ₗ[ℂ] (e6IrrepSpace lam →ₗ[ℂ] e6IrrepSpace lam) :=
    { toFun := fun M => V.toSubmodule.orthogonalProjectionOnto.toLinearMap.comp
        ((Matrix.toEuclideanLin (Matrix.of M)).comp V.toSubmodule.subtype)
      map_add' := fun M₁ M₂ => LinearMap.ext fun v => by
        change V.toSubmodule.orthogonalProjectionOnto (Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) v.1) = _
        rw [map_add, LinearMap.add_apply, map_add]; rfl
      map_smul' := fun c M => LinearMap.ext fun v => by
        change V.toSubmodule.orthogonalProjectionOnto (Matrix.toEuclideanLin (c • Matrix.of M) v.1) = _
        rw [map_smul, LinearMap.smul_apply, map_smul]; rfl }
  let L : (E6TensorIdx lam → E6TensorIdx lam → ℂ) →L[ℂ] (e6IrrepSpace lam →L[ℂ] e6IrrepSpace lam) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => LinearMap.toContinuousLinearMap (toEndV M)
        map_add' := fun _ _ => ContinuousLinearMap.ext fun v => by simp [map_add]
        map_smul' := fun _ _ => ContinuousLinearMap.ext fun v => by simp [map_smul] }
  have hcont27 (i j : Fin 27) : Continuous (fun g : CompactE6 => e6StdMat27 g i j) := by
    have hval (g : CompactE6) : e6StdMat27 g i j = ∑ l : Fin 27, ∑ k : Fin 27, e6TriU27ᴴ i k * g.1.1 k l * e6TriU27 l j := by
      simp only [e6StdMat27, Matrix.mul_apply, Finset.sum_mul]
    simp_rw [hval]
    exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ =>
      (continuous_const.mul ((continuous_apply l).comp ((continuous_apply k).comp continuous_e6_mat27))).mul continuous_const
  have hcont78 (i j : Fin 78) : Continuous (fun g : CompactE6 => e6StdMat78 g i j) := by
    have hval (g : CompactE6) : e6StdMat78 g i j = ∑ l : Fin 78, ∑ k : Fin 78, e6WittU78ᴴ i k * ((e6AdO78 g).1 k l : ℂ) * e6WittU78 l j := by
      simp only [e6StdMat78, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
    simp_rw [hval]
    exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ =>
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_e6AdO78_entry k l))).mul continuous_const
  have hcont_mat (α β : E6TensorIdx lam) : Continuous (fun g : CompactE6 => e6TensorGroupMat lam g α β) :=
    continuous_finsetProd _ fun r _ => by rcases r with _ | _ | _ <;> [exact hcont78 _ _; exact hcont27 _ _; exact continuous_star.comp (hcont27 _ _)]
  have heq : (fun g : CompactE6 => LinearMap.toContinuousLinearMap (e6GroupIrrep lam g)) =
      fun g => L (fun α β => e6TensorGroupMat lam g α β) := funext fun g => ContinuousLinearMap.ext fun v => by
    change e6GroupIrrep lam g v = V.toSubmodule.orthogonalProjectionOnto (e6TensorGroupAct lam g v.1)
    exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e6GroupIrrep lam g v)).symm
  rw [heq]; exact L.continuous.comp (continuous_pi fun α => continuous_pi fun β => hcont_mat α β)

/-! ### 2. Group Character `e6GroupIrrepChar`, Exact Torus Match, Charge Conjugation & `ℤ₃` Triality -/

/-- Continuity of the rank-6 maximal-torus parameterization `e6TorusAngle : (Fin 6 → ℝ) → CompactE6`. -/
theorem continuous_e6TorusAngle : Continuous e6TorusAngle := by
  refine continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_pi fun i => continuous_pi fun j => ?_))
  have hmat (θ : Fin 6 → ℝ) : (e6TorusAngle θ).1.1 = e6TriU27 * e6StdMat27 (e6TorusAngle θ) * e6TriU27ᴴ := by
    rw [e6StdMat27]; simp only [← Matrix.mul_assoc]; rw [e6TriU27_mul_conjTranspose, Matrix.one_mul, Matrix.mul_assoc, e6TriU27_mul_conjTranspose, Matrix.mul_one]
  have hval (θ : Fin 6 → ℝ) : (e6TorusAngle θ).1.1 i j =
      ∑ k : Fin 27, e6TriU27 i k * Complex.exp ((((∑ m : Fin 6, (e6Wt27Int k m : ℝ) * θ m : ℝ) : ℂ)) * Complex.I) * e6TriU27ᴴ k j := by
    rw [hmat θ, e6StdMat27_torusAngle θ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, show dotProduct (e6Wt27 k) (e6AngleToCartan θ) = ∑ m : Fin 6, (e6Wt27Int k m : ℝ) * θ m by
      rw [e6Wt27, dotProduct_e6LatVecR_eq_angle, e6CartanToAngle_e6AngleToCartan]]
  change Continuous fun θ : Fin 6 → ℝ => (e6TorusAngle θ).1.1 i j; simp_rw [hval]
  exact continuous_finsetSum _ fun k _ =>
    (continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_apply m))).mul continuous_const))).mul continuous_const

/-- Complex character `g ↦ Tr(e6GroupIrrep lam g)` on `CompactE6`. -/
def e6GroupIrrepChar (lam : Fin 6 → ℕ) (g : CompactE6) : ℂ :=
  LinearMap.trace ℂ (e6IrrepSpace lam) (e6GroupIrrep lam g)

theorem continuous_e6GroupIrrepChar (lam : Fin 6 → ℕ) : Continuous (e6GroupIrrepChar lam) := by
  let trL : (e6IrrepSpace lam →L[ℂ] e6IrrepSpace lam) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (e6IrrepSpace lam)).comp (ContinuousLinearMap.coeLM ℂ))
  exact trL.continuous.comp (continuous_e6GroupIrrep_clm lam)

theorem e6GroupIrrepChar_conj (lam : Fin 6 → ℕ) (h g : CompactE6) :
    e6GroupIrrepChar lam (h * g * h⁻¹) = e6GroupIrrepChar lam g := by
  unfold e6GroupIrrepChar
  rw [map_mul (e6GroupIrrep lam), map_mul (e6GroupIrrep lam), LinearMap.trace_mul_cycle,
    ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem e6GroupIrrepChar_one (lam : Fin 6 → ℕ) :
    e6GroupIrrepChar lam 1 = (Module.finrank ℂ (e6IrrepSpace lam) : ℂ) := by
  unfold e6GroupIrrepChar; rw [map_one]
  change LinearMap.trace ℂ (e6IrrepSpace lam) LinearMap.id = _; rw [LinearMap.trace_id]

theorem e6GroupIrrep_torusAngle_eq (lam : Fin 6 → ℕ) (θ : Fin 6 → ℝ) :
    e6GroupIrrep lam (e6TorusAngle θ) = e6IrrepTorusAct lam θ :=
  LinearMap.ext fun v => Subtype.ext (e6IrrepTorusAct_coe lam θ v).symm

/-- **Exact Torus Character Match:** `e6GroupIrrepChar lam (e6TorusAngle θ) = e6WeylChar lam θ`
for EVERY dominant weight `lam : Fin 6 → ℕ` and torus angle `θ : Fin 6 → ℝ`. -/
theorem e6GroupIrrepChar_torus (lam : Fin 6 → ℕ) (θ : Fin 6 → ℝ) :
    e6GroupIrrepChar lam (e6TorusAngle θ) = CompactE6Chars.e6WeylChar lam θ :=
  CompactE6Chars.eq_of_e6WeylDenom_mul_eq
    ((continuous_e6GroupIrrepChar lam).comp continuous_e6TorusAngle)
    (CompactE6Chars.e6WeylChar_props lam).1
    (fun φ => by
      change e6WeylDenom φ * e6GroupIrrepChar lam (e6TorusAngle φ) = e6WeylDenom φ * CompactE6Chars.e6WeylChar lam φ
      rw [mul_comm (e6WeylDenom φ), e6GroupIrrepChar, e6GroupIrrep_torusAngle_eq, e6IrrepSpace_torus_char,
        mul_comm (e6WeylDenom φ), (CompactE6Chars.e6WeylChar_props lam).2.2.2.2.2 φ]; rfl) θ

/-- Unitarity implies `χ_lam(g⁻¹) = star (χ_lam(g))` for every `g : CompactE6`. -/
theorem e6GroupIrrepChar_inv (lam : Fin 6 → ℕ) (g : CompactE6) :
    e6GroupIrrepChar lam g⁻¹ = star (e6GroupIrrepChar lam g) := by
  let b := stdOrthonormalBasis ℂ (e6IrrepSpace lam)
  have htr (h : CompactE6) : e6GroupIrrepChar lam h =
      ∑ i, inner ℂ (b i) (e6GroupIrrep lam h (b i)) := by
    rw [e6GroupIrrepChar, LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b.coe_toBasis]
  rw [htr g⁻¹, htr g, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu := e6GroupIrrep_unitary lam g (b i) (e6GroupIrrep lam g⁻¹ (b i))
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hu
  rw [← hu, Complex.star_def, inner_conj_symm]

/-- The trivial representation `lam = 0` has constant character `1` on `CompactE6`. -/
theorem e6GroupIrrepChar_zero (g : CompactE6) : e6GroupIrrepChar 0 g = 1 := by
  obtain ⟨h, θ, hconj⟩ := compactE6_maximal_torus_conjugacy g
  rw [← e6GroupIrrepChar_conj 0 h g, hconj, e6GroupIrrepChar_torus]
  have h0 : (0 : Fin 6 → ℕ) = ![0, 0, 0, 0, 0, 0] := funext fun i => by fin_cases i <;> rfl
  rw [h0]; exact CompactE6Chars.e6WeylChar_triv θ

/-- **Exact Charge Conjugation on `CompactE6`:** `χ_{lam̄}(g) = star (χ_lam(g))` for every
`lam : Fin 6 → ℕ` and `g : CompactE6` (distinguishing complex irreps such as `27` vs `27̄`). -/
theorem e6GroupIrrepChar_conjWt (lam : Fin 6 → ℕ) (g : CompactE6) :
    e6GroupIrrepChar (CompactE6Chars.e6ConjWt lam) g = star (e6GroupIrrepChar lam g) := by
  obtain ⟨h, θ, hconj⟩ := compactE6_maximal_torus_conjugacy g
  rw [← e6GroupIrrepChar_conj (CompactE6Chars.e6ConjWt lam) h g, ← e6GroupIrrepChar_conj lam h g,
    hconj, e6GroupIrrepChar_torus, e6GroupIrrepChar_torus]
  exact (CompactE6Chars.e6WeylChar_props lam).2.2.2.1 θ

/-- **Exact `ℤ₃`-Center Triality Eigenvalue on `CompactE6`:**
`χ_lam(e6CenterGen * g) = ω^{triality(lam)} * χ_lam(g)` for all `lam : Fin 6 → ℕ` and `g : CompactE6`. -/
theorem e6GroupIrrepChar_center_mul (lam : Fin 6 → ℕ) (g : CompactE6) :
    e6GroupIrrepChar lam (e6CenterGen * g) =
      omega3 ^ (e6CenterCharge (e6DomWeight lam)).val * e6GroupIrrepChar lam g := by
  obtain ⟨h, θ, hconj⟩ := compactE6_maximal_torus_conjugacy g
  have hcent : h * (e6CenterGen * g) * h⁻¹ = e6CenterGen * (h * g * h⁻¹) := by
    rw [← mul_assoc, Subgroup.mem_center_iff.mp e6CenterGen_mem_center h]; group
  rw [← e6GroupIrrepChar_conj lam h (e6CenterGen * g), hcent, hconj,
    ← CompactE6Chars.e6TorusAngle_centerAngle, ← CompactE6Chars.e6TorusAngle_add, add_comm,
    e6GroupIrrepChar_torus, (CompactE6Chars.e6WeylChar_props lam).2.2.2.2.1 θ,
    ← e6GroupIrrepChar_torus, ← hconj, e6GroupIrrepChar_conj]; rfl

/-- Sanity check: the defining `27` character is genuinely complex (`χ₂₇(e6CenterGen) = 27 ω ≠ 27 ω² = χ₂₇̄(e6CenterGen)`). -/
theorem e6GroupIrrepChar_27_not_real :
    e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] e6CenterGen = 27 * omega3 ∧
    e6GroupIrrepChar ![0, 0, 0, 0, 0, 1] e6CenterGen = 27 * omega3 ^ 2 ∧
    e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] e6CenterGen ≠ star (e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] e6CenterGen) := by
  rw [← CompactE6Chars.e6TorusAngle_centerAngle, e6GroupIrrepChar_torus, e6GroupIrrepChar_torus]
  exact CompactE6Chars.e6_character_density_sanity.2.2.1

/-! ### 3. Differentiation Along `e6Exp X t` and Group Schur's Lemma on `CompactE6` -/

private lemma e6GroupIrrep_equivariant_ofReal {lam mu : Fin 6 → ℕ}
    (T : e6IrrepSpace lam →ₗ[ℂ] e6IrrepSpace mu)
    (hcomm : ∀ g : CompactE6, T.comp (e6GroupIrrep lam g) = (e6GroupIrrep mu g).comp T)
    (X : E6LieAlg) (v : e6IrrepSpace lam) :
    T ⁅e6OfReal X, v⁆ = ⁅e6OfReal X, T v⁆ := by
  let V₁ := e6IrrepSubmodule lam; let V₂ := e6IrrepSubmodule mu
  have hP (nu : Fin 6 → ℕ) (w : E6TensorSpace nu) :
      HasDerivAt (fun t : ℝ => e6TensorGroupAct nu (e6Exp X t) w) (⁅e6OfReal X, w⁆) 0 := by
    let A : E6TensorSpace nu →L[ℂ] E6TensorSpace nu :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (e6TensorLieMat nu (e6OfReal X)))
    have hfun : (fun t : ℝ => e6TensorGroupAct nu (e6Exp X t) w) = fun t => NormedSpace.exp (t • A) w :=
      funext fun t => by
        change (LinearMap.toContinuousLinearMap (e6TensorGroupAct nu (e6Exp X t))) w = _
        rw [e6TensorGroupAct_e6Exp_eq_exp]
    rw [hfun]
    have hd := ((ContinuousLinearMap.apply ℂ (E6TensorSpace nu) w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_smul_const' A 0)
    refine hd.congr_deriv ?_
    change (A * NormedSpace.exp ((0 : ℝ) • A)) w = A w
    rw [zero_smul ℝ A, NormedSpace.exp_zero, mul_one]
  let T_ext : E6TensorSpace lam →L[ℂ] E6TensorSpace mu :=
    (V₂.toSubmodule.subtypeL.comp (LinearMap.toContinuousLinearMap T)).comp V₁.toSubmodule.orthogonalProjectionOnto
  have hT_ext (u : e6IrrepSpace lam) : T_ext u.1 = (T u).1 := by
    change (T (V₁.toSubmodule.orthogonalProjectionOnto u.1)).1 = (T u).1
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u]
  have hL : HasDerivAt (fun t : ℝ => T_ext (e6TensorGroupAct lam (e6Exp X t) v.1)) (T_ext ⁅e6OfReal X, v.1⁆) 0 :=
    (T_ext.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hP lam v.1)
  have hR : HasDerivAt (fun t : ℝ => e6TensorGroupAct mu (e6Exp X t) (T v).1) (⁅e6OfReal X, (T v).1⁆) 0 :=
    hP mu (T v).1
  have hfun : (fun t : ℝ => T_ext (e6TensorGroupAct lam (e6Exp X t) v.1)) =
      fun t => e6TensorGroupAct mu (e6Exp X t) (T v).1 := funext fun t => by
    have h1 := congrArg Subtype.val (LinearMap.congr_fun (hcomm (e6Exp X t)) v)
    change (T (e6GroupIrrep lam (e6Exp X t) v)).1 = e6TensorGroupAct mu (e6Exp X t) (T v).1 at h1
    rw [← h1, ← hT_ext]; rfl
  rw [hfun] at hL; exact Subtype.ext ((hT_ext ⁅e6OfReal X, v⁆).symm.trans (hL.unique hR))

/-- Every `CompactE6`-equivariant linear map `e6IrrepSpace lam →ₗ[ℂ] e6IrrepSpace mu` is `E6C`-equivariant. -/
theorem e6GroupIrrep_equivariant_E6C {lam mu : Fin 6 → ℕ}
    (T : e6IrrepSpace lam →ₗ[ℂ] e6IrrepSpace mu)
    (hcomm : ∀ g : CompactE6, T.comp (e6GroupIrrep lam g) = (e6GroupIrrep mu g).comp T)
    (Z : E6C) (v : e6IrrepSpace lam) :
    T ⁅Z, v⁆ = ⁅Z, T v⁆ := by
  rw [e6C_eq_re_add_im Z, add_lie, add_lie, map_add, smul_lie, smul_lie, map_smul,
    e6GroupIrrep_equivariant_ofReal T hcomm (e6Re Z) v,
    e6GroupIrrep_equivariant_ofReal T hcomm (e6Im Z) v]

/-- **Group Schur's Lemma for Compact `E₆` (distinct weights):** any `CompactE6`-equivariant
linear map between `e6IrrepSpace lam` and `e6IrrepSpace mu` with `lam ≠ mu` is identically zero. -/
theorem e6GroupIrrep_schur_ne {lam mu : Fin 6 → ℕ} (hne : lam ≠ mu)
    (T : e6IrrepSpace lam →ₗ[ℂ] e6IrrepSpace mu)
    (hcomm : ∀ g : CompactE6, T.comp (e6GroupIrrep lam g) = (e6GroupIrrep mu g).comp T) :
    T = 0 := by
  by_contra hT0
  have _ : LieModule.IsIrreducible ℂ E6C (e6IrrepSpace lam) := e6IrrepSpace_isIrreducible lam
  have _ : LieModule.IsIrreducible ℂ E6C (e6IrrepSpace mu) := e6IrrepSpace_isIrreducible mu
  have hE6C := e6GroupIrrep_equivariant_E6C T hcomm
  let K : LieSubmodule ℂ E6C (e6IrrepSpace lam) :=
    { toSubmodule := LinearMap.ker T
      lie_mem := fun {Z v} hv => by
        change T v = 0 at hv; change T ⁅Z, v⁆ = 0; rw [hE6C Z v, hv, lie_zero] }
  let R : LieSubmodule ℂ E6C (e6IrrepSpace mu) :=
    { toSubmodule := LinearMap.range T
      lie_mem := fun {Z w} ⟨v, hv⟩ => ⟨⁅Z, v⁆, by rw [hE6C Z v, hv]⟩ }
  have hKbot : K = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_right fun htop =>
    hT0 (LinearMap.ext fun v => by have hv : v ∈ K := htop.symm ▸ trivial; exact hv)
  have hRtop : R = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top R).resolve_left fun hbot =>
    hT0 (LinearMap.ext fun v => by
      have hv : T v ∈ R := ⟨v, rfl⟩; rw [hbot, LieSubmodule.mem_bot] at hv; exact hv)
  have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp (congrArg LieSubmodule.toSubmodule hKbot)
  have hsurj : Function.Surjective T := LinearMap.range_eq_top.mp (congrArg LieSubmodule.toSubmodule hRtop)
  let e : e6IrrepSpace lam ≃ₗ[ℂ] e6IrrepSpace mu := LinearEquiv.ofBijective T ⟨hinj, hsurj⟩
  have hchar_eq (θ : Fin 6 → ℝ) : CompactE6Chars.e6WeylChar lam θ = CompactE6Chars.e6WeylChar mu θ := by
    rw [← e6GroupIrrepChar_torus lam θ, ← e6GroupIrrepChar_torus mu θ,
      e6GroupIrrepChar, e6GroupIrrepChar]
    have hconj : e.conj (e6GroupIrrep lam (e6TorusAngle θ)) = e6GroupIrrep mu (e6TorusAngle θ) :=
      LinearMap.ext fun w => by
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply]
        have hc := LinearMap.congr_fun (hcomm (e6TorusAngle θ)) (e.symm w)
        change e (e6GroupIrrep lam (e6TorusAngle θ) (e.symm w)) = e6GroupIrrep mu (e6TorusAngle θ) (e (e.symm w)) at hc
        rwa [e.apply_symm_apply] at hc
    rw [← hconj, LinearMap.trace_conj']
  have h1 := CompactE6Chars.e6_all_dominant_torus_orthogonality lam lam
  have h2 := CompactE6Chars.e6_all_dominant_torus_orthogonality lam mu
  simp_rw [hchar_eq] at h1 h2; rw [h1] at h2
  simp [hne] at h2

/-- **Group Schur's Lemma for Compact `E₆` (equal weights):** every `CompactE6`-equivariant
endomorphism of `e6IrrepSpace lam` is a complex scalar multiple of the identity. -/
theorem e6GroupIrrep_schur_self (lam : Fin 6 → ℕ)
    (P : Module.End ℂ (e6IrrepSpace lam))
    (hcomm : ∀ g : CompactE6, P.comp (e6GroupIrrep lam g) = (e6GroupIrrep lam g).comp P) :
    ∃ c : ℂ, P = c • LinearMap.id := by
  have _ : LieModule.IsIrreducible ℂ E6C (e6IrrepSpace lam) := e6IrrepSpace_isIrreducible lam
  have hE6C := e6GroupIrrep_equivariant_E6C P hcomm
  have hv := e6IrrepHWVec_isHighestWeightVector lam
  have hPwt : P (e6IrrepHWVec lam) ∈ genWeightSpace (e6IrrepSpace lam) (⇑(e6LatWt (e6DomWeight lam))) :=
    (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
      change ⁅(H : E6C), P (e6IrrepHWVec lam)⁆ - e6LatWt (e6DomWeight lam) H • P (e6IrrepHWVec lam) = 0
      rw [← hE6C (H : E6C)]; change P ⁅H, e6IrrepHWVec lam⁆ - _ = 0; rw [hv.lie_cartan H, map_smul, sub_self]⟩
  have htop : LieSubmodule.lieSpan ℂ E6C {e6IrrepHWVec lam} = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot =>
      hv.ne_zero (by
        have hm : e6IrrepHWVec lam ∈ LieSubmodule.lieSpan ℂ E6C {e6IrrepHWVec lam} := LieSubmodule.subset_lieSpan rfl
        rwa [hbot, LieSubmodule.mem_bot] at hm)
  have hmem : P (e6IrrepHWVec lam) ∈ Submodule.span ℂ ({e6IrrepHWVec lam} : Set (e6IrrepSpace lam)) := by
    rw [← cyclic_inf_genWeightSpace_eq_span_singleton e6PosBase hv]; exact ⟨by rw [htop]; trivial, hPwt⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem; refine ⟨c, ?_⟩
  let Q : Module.End ℂ (e6IrrepSpace lam) := P - c • LinearMap.id
  let K : LieSubmodule ℂ E6C (e6IrrepSpace lam) :=
    { toSubmodule := LinearMap.ker Q
      lie_mem := fun {Z w} hw => by
        change Q w = 0 at hw; change Q ⁅Z, w⁆ = 0
        have hQ : Q ⁅Z, w⁆ = ⁅Z, Q w⁆ := by
          simp only [Q, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hE6C, lie_sub, lie_smul]
        rw [hQ, hw, lie_zero] }
  have hhwK : e6IrrepHWVec lam ∈ K := by change Q (e6IrrepHWVec lam) = 0; simp [Q, hc]
  have hKtop : K = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left fun hbot =>
    hv.ne_zero (by rwa [hbot, LieSubmodule.mem_bot] at hhwK)
  exact LinearMap.ext fun w => sub_eq_zero.mp (by rw [hKtop]; trivial : w ∈ K)

/-- Combined Group Schur's Lemma for `CompactE6`: equivariant maps are `0` for `lam ≠ mu`
and scalar multiples of `id` for `lam = mu`. -/
theorem e6GroupIrrep_schur_equivariant {lam mu : Fin 6 → ℕ}
    (T : e6IrrepSpace lam →ₗ[ℂ] e6IrrepSpace mu)
    (hcomm : ∀ g : CompactE6, T.comp (e6GroupIrrep lam g) = (e6GroupIrrep mu g).comp T) :
    (lam ≠ mu → T = 0) ∧
    (∀ h : lam = mu, ∃ c : ℂ, h ▸ T = c • LinearMap.id) :=
  ⟨fun hne => e6GroupIrrep_schur_ne hne T hcomm, fun h => by
    subst h; exact e6GroupIrrep_schur_self lam T hcomm⟩

/-! ### 4. Haar Averaging & All-Weight Mathlib Haar–Schur Character Orthogonality on `CompactE6` -/

private def e6ConjIntegrand {lam mu : Fin 6 → ℕ} (A : e6IrrepSpace lam →L[ℂ] e6IrrepSpace mu)
    (g : CompactE6) : e6IrrepSpace lam →L[ℂ] e6IrrepSpace mu :=
  (LinearMap.toContinuousLinearMap (e6GroupIrrep mu g)).comp
    (A.comp (LinearMap.toContinuousLinearMap (e6GroupIrrep lam g⁻¹)))

private lemma e6_haar_average_equivariant {lam mu : Fin 6 → ℕ}
    (μ : Measure CompactE6) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (A : e6IrrepSpace lam →L[ℂ] e6IrrepSpace mu) :
    Integrable (e6ConjIntegrand A) μ ∧
    ∀ h : CompactE6, (∫ g : CompactE6, e6ConjIntegrand A g ∂μ).toLinearMap.comp (e6GroupIrrep lam h) =
      (e6GroupIrrep mu h).comp (∫ g : CompactE6, e6ConjIntegrand A g ∂μ).toLinearMap := by
  let ρ₁ : CompactE6 → (e6IrrepSpace lam →L[ℂ] e6IrrepSpace lam) :=
    fun g => LinearMap.toContinuousLinearMap (e6GroupIrrep lam g)
  let ρ₂ : CompactE6 → (e6IrrepSpace mu →L[ℂ] e6IrrepSpace mu) :=
    fun g => LinearMap.toContinuousLinearMap (e6GroupIrrep mu g)
  have hcontF : Continuous (e6ConjIntegrand A) := by
    have hcomp1 : Continuous (fun g : CompactE6 => A.comp (ρ₁ g⁻¹)) :=
      ((ContinuousLinearMap.compL ℂ (e6IrrepSpace lam) (e6IrrepSpace lam) (e6IrrepSpace mu)) A).continuous.comp
        ((continuous_e6GroupIrrep_clm lam).comp continuous_inv)
    have hcomp2 : Continuous (fun p : (e6IrrepSpace mu →L[ℂ] e6IrrepSpace mu) × (e6IrrepSpace lam →L[ℂ] e6IrrepSpace mu) => p.1.comp p.2) :=
      (ContinuousLinearMap.compL ℂ (e6IrrepSpace lam) (e6IrrepSpace mu) (e6IrrepSpace mu)).continuous₂
    exact hcomp2.comp ((continuous_e6GroupIrrep_clm mu).prodMk hcomp1)
  have hInt : Integrable (e6ConjIntegrand A) μ :=
    hcontF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hInt, fun h => ?_⟩
  let Φ : (e6IrrepSpace lam →L[ℂ] e6IrrepSpace mu) →L[ℂ] (e6IrrepSpace lam →L[ℂ] e6IrrepSpace mu) :=
    ((ContinuousLinearMap.compL ℂ (e6IrrepSpace lam) (e6IrrepSpace mu) (e6IrrepSpace mu)) (ρ₂ h)).comp
      (((ContinuousLinearMap.compL ℂ (e6IrrepSpace lam) (e6IrrepSpace lam) (e6IrrepSpace mu)).flip) (ρ₁ h⁻¹))
  have hΦ_eq (g : CompactE6) : Φ (e6ConjIntegrand A g) = e6ConjIntegrand A (h * g) := ContinuousLinearMap.ext fun v => by
    change e6GroupIrrep mu h (e6GroupIrrep mu g (A (e6GroupIrrep lam g⁻¹ (e6GroupIrrep lam h⁻¹ v)))) =
      e6GroupIrrep mu (h * g) (A (e6GroupIrrep lam (h * g)⁻¹ v))
    rw [mul_inv_rev, map_mul (e6GroupIrrep mu), map_mul (e6GroupIrrep lam)]; rfl
  have hinv : Φ (∫ g : CompactE6, e6ConjIntegrand A g ∂μ) = ∫ g : CompactE6, e6ConjIntegrand A g ∂μ := by
    rw [← Φ.integral_comp_comm hInt,
      show (fun g => Φ (e6ConjIntegrand A g)) = fun g => e6ConjIntegrand A (h * g) from funext hΦ_eq,
      integral_mul_left_eq_self (e6ConjIntegrand A) h]
  refine LinearMap.ext fun v => ?_
  have hv := congrArg (fun X : e6IrrepSpace lam →L[ℂ] e6IrrepSpace mu => X (e6GroupIrrep lam h v)) hinv
  change e6GroupIrrep mu h ((∫ g : CompactE6, e6ConjIntegrand A g ∂μ) (e6GroupIrrep lam h⁻¹ (e6GroupIrrep lam h v))) =
    (∫ g : CompactE6, e6ConjIntegrand A g ∂μ) (e6GroupIrrep lam h v) at hv
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hv
  exact hv.symm

private def e6RankOneCLM {lam mu : Fin 6 → ℕ}
    (a : Fin (Module.finrank ℂ (e6IrrepSpace mu))) (b : Fin (Module.finrank ℂ (e6IrrepSpace lam))) :
    e6IrrepSpace lam →L[ℂ] e6IrrepSpace mu :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ((Module.finBasis ℂ (e6IrrepSpace lam)).repr v b) • (Module.finBasis ℂ (e6IrrepSpace mu) a)
      map_add' := fun x y => by simp [add_smul]
      map_smul' := fun c x => by simp [smul_smul] }

private lemma e6_haar_sum_rankOne_entries (lam mu : Fin 6 → ℕ)
    (μ : Measure CompactE6) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ] :
    ∑ a : Fin (Module.finrank ℂ (e6IrrepSpace mu)), ∑ b : Fin (Module.finrank ℂ (e6IrrepSpace lam)),
      (Module.finBasis ℂ (e6IrrepSpace mu)).repr
        ((∫ g : CompactE6, e6ConjIntegrand (e6RankOneCLM (lam := lam) (mu := mu) a b) g ∂μ)
          (Module.finBasis ℂ (e6IrrepSpace lam) b)) a =
    ∫ g : CompactE6, star (e6GroupIrrepChar lam g) * e6GroupIrrepChar mu g ∂μ := by
  let B₁ := Module.finBasis ℂ (e6IrrepSpace lam)
  let B₂ := Module.finBasis ℂ (e6IrrepSpace mu)
  have hP_entry (a : Fin (Module.finrank ℂ (e6IrrepSpace mu))) (b : Fin (Module.finrank ℂ (e6IrrepSpace lam))) :
      B₂.repr ((∫ g : CompactE6, e6ConjIntegrand (e6RankOneCLM (lam := lam) (mu := mu) a b) g ∂μ) (B₁ b)) a =
        ∫ g : CompactE6, B₁.repr (e6GroupIrrep lam g⁻¹ (B₁ b)) b * B₂.repr (e6GroupIrrep mu g (B₂ a)) a ∂μ := by
    let ev : (e6IrrepSpace lam →L[ℂ] e6IrrepSpace mu) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => B₂.repr (X (B₁ b)) a, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
    have hcomm := ev.integral_comp_comm (e6_haar_average_equivariant μ (e6RankOneCLM (lam := lam) (mu := mu) a b)).1
    refine hcomm.symm.trans (congrArg (fun f => ∫ g : CompactE6, f g ∂μ) (funext fun g => ?_))
    change B₂.repr (e6GroupIrrep mu g ((B₁.repr (e6GroupIrrep lam g⁻¹ (B₁ b)) b) • B₂ a)) a = _
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hcont_prod (a : Fin (Module.finrank ℂ (e6IrrepSpace mu))) (b : Fin (Module.finrank ℂ (e6IrrepSpace lam))) :
      Continuous (fun g : CompactE6 => B₁.repr (e6GroupIrrep lam g⁻¹ (B₁ b)) b * B₂.repr (e6GroupIrrep mu g (B₂ a)) a) := by
    let ev₁ : (e6IrrepSpace lam →L[ℂ] e6IrrepSpace lam) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => B₁.repr (X (B₁ b)) b, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
    let ev₂ : (e6IrrepSpace mu →L[ℂ] e6IrrepSpace mu) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => B₂.repr (X (B₂ a)) a, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
    exact (ev₁.continuous.comp ((continuous_e6GroupIrrep_clm lam).comp continuous_inv)).mul
      (ev₂.continuous.comp (continuous_e6GroupIrrep_clm mu))
  change ∑ a, ∑ b, B₂.repr ((∫ g : CompactE6, e6ConjIntegrand (e6RankOneCLM (lam := lam) (mu := mu) a b) g ∂μ) (B₁ b)) a = _
  simp_rw [hP_entry]
  have hinner (a : Fin (Module.finrank ℂ (e6IrrepSpace mu))) :
      (∑ b, ∫ g : CompactE6, B₁.repr (e6GroupIrrep lam g⁻¹ (B₁ b)) b * B₂.repr (e6GroupIrrep mu g (B₂ a)) a ∂μ) =
      ∫ g : CompactE6, ∑ b, B₁.repr (e6GroupIrrep lam g⁻¹ (B₁ b)) b * B₂.repr (e6GroupIrrep mu g (B₂ a)) a ∂μ :=
    (integral_finsetSum _ fun b _ =>
      (hcont_prod a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).symm
  have hsum2 :
      (∑ a, ∑ b, ∫ g : CompactE6, B₁.repr (e6GroupIrrep lam g⁻¹ (B₁ b)) b * B₂.repr (e6GroupIrrep mu g (B₂ a)) a ∂μ) =
      ∫ g : CompactE6, ∑ a, ∑ b, B₁.repr (e6GroupIrrep lam g⁻¹ (B₁ b)) b * B₂.repr (e6GroupIrrep mu g (B₂ a)) a ∂μ := by
    simp_rw [hinner]
    exact (integral_finsetSum _ fun a _ =>
      (continuous_finsetSum _ fun b _ => hcont_prod a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).symm
  rw [hsum2]; congr 1; funext g
  rw [← e6GroupIrrepChar_inv lam g, e6GroupIrrepChar, e6GroupIrrepChar,
    LinearMap.trace_eq_matrix_trace ℂ B₁, LinearMap.trace_eq_matrix_trace ℂ B₂, Matrix.trace, Matrix.trace,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply]

private lemma compactE6_haar_schur_self (lam : Fin 6 → ℕ)
    (μ : Measure CompactE6) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ] :
    ∫ g : CompactE6, star (e6GroupIrrepChar lam g) * e6GroupIrrepChar lam g ∂μ = 1 := by
  rw [← e6_haar_sum_rankOne_entries lam lam μ]
  let B := Module.finBasis ℂ (e6IrrepSpace lam)
  let d := Module.finrank ℂ (e6IrrepSpace lam)
  have hd_pos : 0 < d :=
    Module.finrank_pos_iff.mpr ⟨⟨e6IrrepHWVec lam, 0, (e6IrrepHWVec_isHighestWeightVector lam).ne_zero⟩⟩
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let trL : (e6IrrepSpace lam →L[ℂ] e6IrrepSpace lam) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (e6IrrepSpace lam)).comp (ContinuousLinearMap.coeLM ℂ))
  have hP_val (a b : Fin d) :
      B.repr ((∫ g : CompactE6, e6ConjIntegrand (e6RankOneCLM (lam := lam) (mu := lam) a b) g ∂μ) (B b)) a =
        if a = b then (d : ℂ)⁻¹ else 0 := by
    let E := e6RankOneCLM (lam := lam) (mu := lam) a b
    let P := ∫ g : CompactE6, e6ConjIntegrand E g ∂μ
    obtain ⟨hInt, hcomm⟩ := e6_haar_average_equivariant μ E
    obtain ⟨c, hc⟩ := e6GroupIrrep_schur_self lam P.toLinearMap hcomm
    have htr_P : LinearMap.trace ℂ (e6IrrepSpace lam) P.toLinearMap =
        LinearMap.trace ℂ (e6IrrepSpace lam) E.toLinearMap := by
      have h1 := trL.integral_comp_comm hInt
      have hconst (g : CompactE6) : trL (e6ConjIntegrand E g) =
          LinearMap.trace ℂ (e6IrrepSpace lam) E.toLinearMap := by
        change LinearMap.trace ℂ (e6IrrepSpace lam) (e6GroupIrrep lam g * (E.toLinearMap * e6GroupIrrep lam g⁻¹)) = _
        rw [← mul_assoc, LinearMap.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
      have h2 : ∫ g : CompactE6, trL (e6ConjIntegrand E g) ∂μ =
          LinearMap.trace ℂ (e6IrrepSpace lam) E.toLinearMap := by
        simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]
      exact h1.symm.trans h2
    have htr_E : LinearMap.trace ℂ (e6IrrepSpace lam) E.toLinearMap = if a = b then 1 else 0 := by
      rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace]
      have hdiag (k : Fin d) : LinearMap.toMatrix B B E.toLinearMap k k = if k = b ∧ k = a then 1 else 0 := by
        rw [LinearMap.toMatrix_apply]
        have hEk : E.toLinearMap (B k) = (if k = b then (1 : ℂ) else 0) • B a := by
          change (B.repr (B k) b) • B a = _; rw [B.repr_self, Finsupp.single_apply, eq_comm]
        rw [hEk, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases hkb : k = b <;> by_cases hka : k = a <;> simp [hkb, hka, eq_comm]
      simp_rw [Matrix.diag_apply, hdiag]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg hab]; exact Finset.sum_eq_zero fun k _ => if_neg fun ⟨h1, h2⟩ => hab (h2.symm.trans h1)
    rw [hc, map_smul, LinearMap.trace_id, smul_eq_mul] at htr_P
    have hc_eq : c = (if a = b then (1 : ℂ) else 0) * (d : ℂ)⁻¹ := by
      rw [← htr_E, ← htr_P, mul_inv_cancel_right₀ hd_ne]
    have hPa : P (B b) = c • B b := LinearMap.congr_fun hc (B b)
    change B.repr (P (B b)) a = _
    rw [hPa, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, hc_eq]
    by_cases hab : a = b <;> [subst hab; simp [hab, Ne.symm hab]]; simp
  change ∑ a : Fin d, ∑ b : Fin d, B.repr ((∫ g : CompactE6, e6ConjIntegrand (e6RankOneCLM (lam := lam) (mu := lam) a b) g ∂μ) (B b)) a = 1
  simp_rw [hP_val]; simp [Finset.sum_ite_eq, mul_inv_cancel₀ hd_ne]

private lemma compactE6_haar_schur_ne {lam mu : Fin 6 → ℕ} (hne : lam ≠ mu)
    (μ : Measure CompactE6) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ] :
    ∫ g : CompactE6, star (e6GroupIrrepChar lam g) * e6GroupIrrepChar mu g ∂μ = 0 := by
  rw [← e6_haar_sum_rankOne_entries lam mu μ]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  let E := e6RankOneCLM (lam := lam) (mu := mu) a b
  have hP0 : (∫ g : CompactE6, e6ConjIntegrand E g ∂μ).toLinearMap = 0 :=
    e6GroupIrrep_schur_ne hne _ (e6_haar_average_equivariant μ E).2
  have hPa : (∫ g : CompactE6, e6ConjIntegrand E g ∂μ) (Module.finBasis ℂ (e6IrrepSpace lam) b) = 0 :=
    LinearMap.congr_fun hP0 _
  rw [hPa, map_zero, Finsupp.zero_apply]

/-- **All-Weight Mathlib Haar–Schur Character Orthogonality for `CompactE6`** (for ANY
left-invariant Borel probability measure `μ` on `CompactE6`, in particular `e6HaarMeasure`). -/
theorem compactE6_haar_schur_orthogonality_measure (lam mu : Fin 6 → ℕ)
    (μ : Measure CompactE6) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ] :
    ∫ g : CompactE6, star (e6GroupIrrepChar lam g) * e6GroupIrrepChar mu g ∂μ =
      if lam = mu then (1 : ℂ) else 0 := by
  by_cases hlm : lam = mu
  · subst hlm; rw [if_pos rfl]; exact compactE6_haar_schur_self lam μ
  · rw [if_neg hlm]; exact compactE6_haar_schur_ne hlm μ

/-- **All-Weight Mathlib Haar–Schur Character Orthogonality on `(CompactE6, e6HaarMeasure)`.** -/
theorem compactE6_haar_schur_orthogonality (lam mu : Fin 6 → ℕ) :
    ∫ g : CompactE6, star (e6GroupIrrepChar lam g) * e6GroupIrrepChar mu g ∂e6HaarMeasure =
      if lam = mu then (1 : ℂ) else 0 :=
  compactE6_haar_schur_orthogonality_measure lam mu e6HaarMeasure

/-- **All-Weight Haar-Measure Schur Vanishing for `CompactE6`:** for every left-invariant Borel
probability measure `μ` and every dominant weight `lam`, `∫ g, χ_lam(g) ∂μ = 1` if `lam = 0` and `0` otherwise. -/
theorem compactE6_haar_integral_irrepChar_measure (lam : Fin 6 → ℕ)
    (μ : Measure CompactE6) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ] :
    ∫ g : CompactE6, e6GroupIrrepChar lam g ∂μ = if lam = 0 then (1 : ℂ) else 0 := by
  have h := compactE6_haar_schur_orthogonality_measure 0 lam μ
  simp_rw [e6GroupIrrepChar_zero, star_one, one_mul] at h
  rw [h]; by_cases h0 : lam = 0 <;> [subst h0; simp [h0, Ne.symm h0]]; simp

theorem compactE6_haar_integral_irrepChar (lam : Fin 6 → ℕ) :
    ∫ g : CompactE6, e6GroupIrrepChar lam g ∂e6HaarMeasure = if lam = 0 then (1 : ℂ) else 0 :=
  compactE6_haar_integral_irrepChar_measure lam e6HaarMeasure

end
end EverythingIsALie.CompactLie.E6Haar
