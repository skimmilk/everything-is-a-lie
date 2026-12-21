/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.General.LieGeneralHaarWeyl
import EverythingIsALie.CompactLie.E8.MaximalTorusConjugacy
import EverythingIsALie.CompactLie.E8.CharacterDensity

/-!
# All-Weight Unitary Irreducible Representations and Haar–Schur Orthonormality for Compact Exceptional `E₈`

Instantiates `CompactLieGeneralHaar.burnside_brauer_exists_irrep` and
`CompactLieGeneralHaar.compact_lie_burnside_brauer_haar_weyl_master` on compact exceptional
`E₈ = CompactE8` (rank 8, dimension 248, `|W(E₈)| = 696,729,600`) to establish:
1. Faithful 248-dimensional unitary representation `e8StdUnitaryRep : CompactE8 →* U(248)` in the
   diagonalizing Witt basis `e8WittU248`, Lie action `e8StdLie248LM`, `e8Exp` derivatives, and
   complex tangent-space spanning.
2. Torus continuity/periodicity, Weyl denominator positivity near `0`, Weyl dimension positivity,
   and irreducible `E8C`-submodule torus character classification on `(ℂ²⁴⁸)^{⊗ k}`.
3. **All-Weight Continuous Unitary Irreducible Representations & Characters** (`e8IrrepSpace lam`,
   `e8GroupIrrep lam`, `e8GroupIrrepChar lam`) for every dominant weight `lam : Fin 8 → ℕ`,
   matching `e8WeylChar lam` on `e8Torus` and realizing exact Weyl dimensions
   (`1, 248, 3875, 27000, 30380, 147250`).
4. **All-Weight Mathlib Haar–Schur Character Orthonormality** (`compactE8_haar_schur_orthogonality`)
   and the core Haar–Weyl integration bundle (`compactE8_haar_weyl_engine_bundle`).
-/

namespace EverythingIsALie.CompactLie.E8Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module MeasureTheory EverythingIsALie.Lie
open EverythingIsALie.Lie.E8AdjointRepBridge
open EverythingIsALie.CompactLie.E8 EverythingIsALie.CompactLie.E8Chars
open EverythingIsALie.CompactLie.E8Group hiding E8C
open EverythingIsALie.CompactLie.LieGeneralHaar
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylGroupWeightInvariance
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### 1. Faithful 248D Unitary Representation `e8StdUnitaryRep`, Lie Action, and `e8Exp` Derivatives -/

/-- Faithful continuous 248-dimensional unitary representation `CompactE8 →* U(248)` in the
diagonalizing Witt basis `e8WittU248`. -/
def e8StdUnitaryRep : CompactE8 →* Matrix.unitaryGroup (Fin 248) ℂ where
  toFun g := ⟨e8StdMat248 g, Matrix.mem_unitaryGroup_iff'.mpr (by
    simpa [Matrix.star_eq_conjTranspose] using e8StdMat248_conjTranspose_mul g)⟩
  map_one' := Subtype.ext e8StdMat248_one
  map_mul' g h := Subtype.ext (e8StdMat248_mul g h)

/-- Complex linear matrix representation `E8C →ₗ[ℂ] Mat248C` in the Witt basis. -/
def e8StdLie248LM : E8C →ₗ[ℂ] Matrix (Fin 248) (Fin 248) ℂ where
  toFun := e8StdLie248
  map_add' := e8StdLie248_add
  map_smul' := e8StdLie248_smul

lemma continuous_e8StdUnitaryRep_entry (a b : Fin 248) :
    Continuous (fun g : CompactE8 => (e8StdUnitaryRep g).1 a b) := by
  have hval (g : CompactE8) : (e8StdUnitaryRep g).1 a b =
      ∑ l : Fin 248, ∑ k : Fin 248, e8WittU248ᴴ a k * (g.1.1 k l : ℂ) * e8WittU248 l b := by
    change (e8WittU248ᴴ * g.1.1.map Complex.ofReal * e8WittU248) a b = _
    simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  simp_rw [hval]
  exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ =>
    (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply l).comp
      ((continuous_apply k).comp ((continuous_subtype_val : Continuous fun x : Matrix.orthogonalGroup (Fin 248) ℝ => x.1).comp
        continuous_subtype_val))))).mul continuous_const

lemma e8StdUnitaryRep_injective : Function.Injective e8StdUnitaryRep := fun g h hgh => by
  have hm : e8StdMat248 g = e8StdMat248 h := congrArg Subtype.val hgh
  have hunconj (M : Mat248C) : e8WittU248 * (e8WittU248ᴴ * M * e8WittU248) * e8WittU248ᴴ = M := by
    calc e8WittU248 * (e8WittU248ᴴ * M * e8WittU248) * e8WittU248ᴴ
        = (e8WittU248 * e8WittU248ᴴ) * M * (e8WittU248 * e8WittU248ᴴ) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [e8WittU248_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]
  have hconj : g.1.1.map Complex.ofReal = h.1.1.map Complex.ofReal := by
    have h1 := congrArg (fun M => e8WittU248 * M * e8WittU248ᴴ) hm
    simpa only [e8StdMat248, hunconj] using h1
  exact Subtype.ext <| Subtype.ext <| Matrix.ext fun i j =>
    Complex.ofReal_injective (by simpa using congrFun (congrFun hconj i) j)

lemma e8StdUnitaryRep_trace_real (g : CompactE8) : ((e8StdUnitaryRep g).1.trace).im = 0 := by
  have htr : (e8StdUnitaryRep g).1.trace = (g.1.1.trace : ℂ) := by
    change (e8WittU248ᴴ * g.1.1.map Complex.ofReal * e8WittU248).trace = _
    rw [Matrix.trace_mul_cycle, e8WittU248_mul_conjTranspose, Matrix.one_mul]
    simp [Matrix.trace]
  rw [htr, Complex.ofReal_im]

private lemma hasDerivAt_e8StdUnitaryRep_exp (X : E8LieAlg) (a b : Fin 248) :
    HasDerivAt (fun t : ℝ => (e8StdUnitaryRep (e8Exp X t)).1 a b) (e8StdLie248 (e8OfReal X) a b) 0 := by
  have hval (t : ℝ) : (e8StdUnitaryRep (e8Exp X t)).1 a b =
      ∑ l : Fin 248, ∑ k : Fin 248, e8WittU248ᴴ a k * (((e8Exp X t).1.1 k l : ℝ) : ℂ) * e8WittU248 l b := by
    change (e8WittU248ᴴ * (e8Exp X t).1.1.map Complex.ofReal * e8WittU248) a b = _
    simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  have hder : e8StdLie248 (e8OfReal X) a b =
      ∑ l : Fin 248, ∑ k : Fin 248, e8WittU248ᴴ a k * ((e8AdMat X k l : ℝ) : ℂ) * e8WittU248 l b := by
    change (e8WittU248ᴴ * (e8AdMat X).map Complex.ofReal * e8WittU248) a b = _
    simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  have hreal (k l : Fin 248) :
      HasDerivAt (fun t : ℝ => (((e8Exp X t).1.1 k l : ℝ) : ℂ)) ((e8AdMat X k l : ℝ) : ℂ) 0 := by
    have hd : HasDerivAt (fun t : ℝ => (e8Exp X t).1.1 k l) (e8AdMat X k l) 0 := by
      have h1 := hasDerivAt_exp_smul_entry (e8AdMat X) k l 0
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] at h1
      simpa only [show ∀ t : ℝ, (e8Exp X t).1.1 k l = NormedSpace.exp (t • e8AdMat X) k l from
        fun t => congrFun (congrFun (e8ExpMat_eq_exp X t) k) l] using h1
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  simp_rw [hval, hder]
  exact HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun k _ =>
    ((hreal k l).const_mul (e8WittU248ᴴ a k)).mul_const (e8WittU248 l b)

private lemma e8_exp_gen : ∀ g : CompactE8, ∃ (γ : ℝ → CompactE8) (X : E8C),
    γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧ γ 1 = g ∧
    ∀ a b, HasDerivAt (fun t : ℝ => (e8StdUnitaryRep (γ t)).1 a b) (e8StdLie248LM X a b) 0 := fun g => by
  obtain ⟨X, hX⟩ := e8Exp_surjective g
  exact ⟨e8Exp X, e8OfReal X, e8Exp_zero X, e8Exp_add X, hX, hasDerivAt_e8StdUnitaryRep_exp X⟩

private lemma e8_tangent_span_top :
    Submodule.span ℂ {X : E8C | ∃ γ : ℝ → CompactE8, γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
      ∀ a b, HasDerivAt (fun t : ℝ => (e8StdUnitaryRep (γ t)).1 a b) (e8StdLie248LM X a b) 0} = ⊤ := by
  refine eq_top_iff.mpr fun Z _ => ?_
  have hmem (X : E8LieAlg) : e8OfReal X ∈ {Y : E8C | ∃ γ : ℝ → CompactE8, γ 0 = 1 ∧
      (∀ s t, γ (s + t) = γ s * γ t) ∧
      ∀ a b, HasDerivAt (fun t : ℝ => (e8StdUnitaryRep (γ t)).1 a b) (e8StdLie248LM Y a b) 0} :=
    ⟨e8Exp X, e8Exp_zero X, e8Exp_add X, hasDerivAt_e8StdUnitaryRep_exp X⟩
  rw [e8C_eq_re_add_im Z]
  exact Submodule.add_mem _ (Submodule.subset_span (hmem (e8Re Z)))
    (Submodule.smul_mem _ Complex.I (Submodule.subset_span (hmem (e8Im Z))))

/-! ### 2. Torus Continuity/Periodicity, Weyl Denominator Positivity, and Character Positivity -/

/-- Continuity of the rank-8 maximal-torus map `e8Torus : (Fin 8 → ℝ) → CompactE8`. -/
theorem continuous_e8Torus : Continuous e8Torus := by
  have hval (i j : Fin 248) (θ : Fin 8 → ℝ) :
      ((e8Torus θ).1.1 i j : ℂ) = ∑ k : Fin 248, e8WittU248 i k * torusChar 8 (e8Wt248Int k) θ * e8WittU248ᴴ k j := by
    have hmat : (e8Torus θ).1.1.map Complex.ofReal = e8WittU248 * e8StdMat248 (e8Torus θ) * e8WittU248ᴴ := by
      simp only [e8StdMat248, ← Matrix.mul_assoc]
      rw [e8WittU248_mul_conjTranspose, Matrix.one_mul, Matrix.mul_assoc, e8WittU248_mul_conjTranspose, Matrix.mul_one]
    have hij := congrFun (congrFun hmat i) j
    rw [Matrix.map_apply, e8StdMat248_torus, Matrix.mul_apply] at hij
    refine hij.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Matrix.mul_diagonal]
  refine continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_pi fun i => continuous_pi fun j => ?_))
  have hre : (fun θ : Fin 8 → ℝ => (e8Torus θ).1.1 i j) =
      fun θ => (∑ k : Fin 248, e8WittU248 i k * torusChar 8 (e8Wt248Int k) θ * e8WittU248ᴴ k j).re :=
    funext fun θ => by rw [← hval i j θ, Complex.ofReal_re]
  change Continuous fun θ : Fin 8 → ℝ => (e8Torus θ).1.1 i j
  rw [hre]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun k _ =>
    (continuous_const.mul (continuous_torusChar 8 (e8Wt248Int k))).mul continuous_const)

/-- Exact `2π`-periodicity of `e8Torus` in all 8 Bourbaki fundamental-weight angles. -/
theorem e8Torus_periodic (θ : Fin 8 → ℝ) (k : Fin 8 → ℤ) :
    e8Torus (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = e8Torus θ := by
  rw [e8Torus_eq_iff_e8ExpCoord_eq]; funext i
  simp only [e8ExpCoord, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast, add_mul, Complex.exp_add,
    show 2 * (Real.pi : ℂ) * (k i : ℂ) * Complex.I = (k i : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma continuous_e8WeylDenom_norm_sq : Continuous (fun θ : Fin 8 → ℝ => ‖e8WeylDenom θ‖ ^ 2) := by
  have heq : e8WeylDenom = fun θ => e8AlgEval θ e8AlgDenom := funext fun θ => (e8AlgEval_algAlt e8Rho θ).symm
  rw [heq]; exact (continuous_norm.comp (continuous_e8AlgEval e8AlgDenom)).pow 2

private lemma e8WeylDenom_norm_sq_periodic (θ : Fin 8 → ℝ) (k : Fin 8 → ℤ) :
    ‖e8WeylDenom (fun i => θ i + 2 * Real.pi * (k i : ℝ))‖ ^ 2 = ‖e8WeylDenom θ‖ ^ 2 := by
  have hper (c : Fin 8 → ℤ) : torusChar 8 c (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = torusChar 8 c θ := by
    unfold torusChar; refine Finset.prod_congr rfl fun i _ => ?_
    rw [show (c i : ℂ) * (((θ i + 2 * Real.pi * (k i : ℝ) : ℝ) : ℂ)) * Complex.I =
        (c i : ℂ) * (θ i : ℂ) * Complex.I + ((c i * k i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hd : e8WeylDenom (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = e8WeylDenom θ := by
    rw [show e8WeylDenom (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = e8AlgEval _ e8AlgDenom from (e8AlgEval_algAlt e8Rho _).symm,
      show e8WeylDenom θ = e8AlgEval θ e8AlgDenom from (e8AlgEval_algAlt e8Rho θ).symm,
      e8AlgEval_eq_sum, e8AlgEval_eq_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [hper c]
  rw [hd]

private lemma e8WeylDenom_pos_near_zero (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ : Fin 8 → ℝ, (∀ i, |θ₀ i| < δ) ∧ 0 < ‖e8WeylDenom θ₀‖ ^ 2 := by
  let v : Fin 8 → ℝ := fun k => ((e8Gram *ᵥ e8Rho) k : ℝ)
  let Mv : ℝ := ∑ k : Fin 8, |v k| + 1
  let Mh : ℝ := ∑ α ∈ e8PosRoots, (e8Height α : ℝ) + 1
  have hMv : 0 < Mv := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos
  have hMh : 0 < Mh := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun α hα => le_of_lt (Int.cast_pos.mpr (e8_posRoots_height_pos α hα))) one_pos
  let t : ℝ := min (δ / Mv) (Real.pi / Mh)
  have ht_pos : 0 < t := lt_min (div_pos hδ hMv) (div_pos Real.pi_pos hMh)
  refine ⟨t • v, fun i => ?_, e8WeylDenom_norm_sq_pos_of_regular fun α hα => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht_pos]
    have hvi : |v i| < Mv := lt_of_le_of_lt
      (Finset.single_le_sum (fun k _ => abs_nonneg (v k)) (Finset.mem_univ i)) (lt_add_one _)
    calc t * |v i| ≤ (δ / Mv) * |v i| := mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      _ < (δ / Mv) * Mv := mul_lt_mul_of_pos_left hvi (div_pos hδ hMv)
      _ = δ := div_mul_cancel₀ δ hMv.ne'
  · have hdotG : ∑ i : Fin 8, (α i : ℝ) * v i = (e8Height α : ℝ) := by
      dsimp only [v]; exact_mod_cast (rfl : α ⬝ᵥ (e8Gram *ᵥ e8Rho) = e8Height α)
    have harg : (∑ i : Fin 8, (α i : ℝ) * (t • v) i) / 2 = ((e8Height α : ℝ) * t) / 2 := by
      simp_rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]
      rw [hdotG]
    have hht_pos : (0 : ℝ) < (e8Height α : ℝ) := Int.cast_pos.mpr (e8_posRoots_height_pos α hα)
    have hht_lt : (e8Height α : ℝ) < Mh := lt_of_le_of_lt
      (Finset.single_le_sum (f := fun β => (e8Height β : ℝ))
        (fun β hβ => le_of_lt (Int.cast_pos.mpr (e8_posRoots_height_pos β hβ))) hα) (lt_add_one _)
    have hlt_pi : ((e8Height α : ℝ) * t) / 2 < Real.pi := by
      have h1 : (e8Height α : ℝ) * t < Real.pi := calc
        (e8Height α : ℝ) * t ≤ (e8Height α : ℝ) * (Real.pi / Mh) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hht_pos.le
        _ < Mh * (Real.pi / Mh) := mul_lt_mul_of_pos_right hht_lt (div_pos Real.pi_pos hMh)
        _ = Real.pi := mul_div_cancel₀ Real.pi hMh.ne'
      linarith [Real.pi_pos]
    rw [harg]; exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hht_pos ht_pos) two_pos) hlt_pi)

private lemma e8WeylChar_zero_re_pos (lam : Fin 8 → ℕ) : 0 < (e8WeylChar lam 0).re := by
  have hprod := e8WeylChar_zero_mul_denom_prod lam
  have hre : (e8WeylChar lam 0).re * (∏ α ∈ e8PosRoots, (e8Height α : ℝ)) =
      ∏ α ∈ e8PosRoots, ((e8Inner α (e8Rho + e8DomWeight lam) : ℤ) : ℝ) := by
    have h1 : (e8WeylChar lam 0) = ((e8WeylChar lam 0).re : ℂ) :=
      Complex.ext rfl (by simp [e8WeylChar_im_eq_zero])
    rw [h1] at hprod
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_prod] using hprod)
  have hden_pos : 0 < ∏ α ∈ e8PosRoots, (e8Height α : ℝ) :=
    Finset.prod_pos fun α hα => Int.cast_pos.mpr (e8_posRoots_height_pos α hα)
  have hnum_pos : 0 < ∏ α ∈ e8PosRoots, ((e8Inner α (e8Rho + e8DomWeight lam) : ℤ) : ℝ) :=
    Finset.prod_pos fun α hα => Int.cast_pos.mpr <| by
      rw [e8Inner_add_right]
      have h1 : 0 < e8Inner α e8Rho := e8_posRoots_height_pos α hα
      have h2 : 0 ≤ e8Inner α (e8DomWeight lam) := by
        rw [e8Inner_comm, e8Inner, dotProduct]
        exact Finset.sum_nonneg fun i _ =>
          mul_nonneg (Int.natCast_nonneg (lam i)) (e8_root_partition_and_positivity.2.2.2.2.2.2.1 α hα i)
      omega
  nlinarith

/-! ### 3. Irreducible `E8C`-Submodule Torus Character Classification on `TensorPowSpace (Fin 248) k` -/

private lemma tensorPowMat_diagonal {ι : Type*} [DecidableEq ι] (k : ℕ) (d : ι → ℂ) :
    tensorPowMat k (Matrix.diagonal d) = Matrix.diagonal (fun α : TensorPowIdx ι k => ∏ i : Fin k, d (α i)) := by
  ext α β; simp only [tensorPowMat, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : α = β
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨r, hr⟩ : ∃ r, α r ≠ β r := by by_contra! hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

private lemma tensorPowLieMat_diagonal {ι : Type*} [DecidableEq ι] (k : ℕ) (d : ι → ℂ) :
    tensorPowLieMat k (Matrix.diagonal d) = Matrix.diagonal (fun α : TensorPowIdx ι k => ∑ i : Fin k, d (α i)) := by
  ext α β; simp only [tensorPowLieMat, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : α = β
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨r, hr⟩ : ∃ r, α r ≠ β r := by by_contra! hall; exact h (funext hall)
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hir : i = r
    · subst hir; simp [hr]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hir, Finset.mem_univ r⟩) (if_neg hr), mul_zero]

private lemma e8StdLie248_torusLie (θ : Fin 8 → ℝ) :
    e8StdLie248 (e8TorusLie θ : E8C) =
      Matrix.diagonal (fun idx : Fin 248 => e8LatWt (e8Wt248Int idx) (e8TorusLie θ)) := by
  have hwt (idx : Fin 248) : (fun k => (e8Wt248 idx k : ℂ)) = e8LatVec (e8Wt248Int idx) := by
    have hroot (α : E8Root) : (fun i => (halfVec ℝ α.1 i : ℂ)) = e8LatVec (e8Cartan *ᵥ e8CoordsZ α.1) := funext fun i => by
      have hg : e8Gram *ᵥ (e8Cartan *ᵥ e8CoordsZ α.1) = e8CoordsZ α.1 := by
        rw [Matrix.mulVec_mulVec, e8Gram_mul_e8Cartan, Matrix.one_mulVec]
      have hd := congrFun (e8_decomp_Z α.2.1) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hd
      simp only [e8LatVec, hg, halfVec, hd, Int.cast_sum, Int.cast_mul, Complex.ofReal_div,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [e8Wt248, e8Wt248Int]
    cases e8IdxEquiv248.symm idx with
    | inl _ => funext k; simp
    | inr p => cases p with | inl r => exact hroot r.1 | inr r => rw [e8LatVec_neg, ← hroot r.1]; funext k; simp
  have hcoe : (e8TorusLie θ : E8C) = Complex.I • e8CartanH (fun i => (e8AngleFromCartan θ i : ℂ)) := rfl
  rw [hcoe, e8StdLie248_smul, e8StdLie248_cartanH]
  ext i j; by_cases h : i = j
  · subst h; simp [e8TorusLie, e8LatWt, hwt]
  · simp [h]

private lemma trace_of_directSum_scalar_e8 {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (S : ι → Submodule ℂ M) (hds : DirectSum.IsInternal S) (T : Module.End ℂ M) (c : ι → ℂ)
    (hT : ∀ i (v : M), v ∈ S i → T v = c i • v) :
    LinearMap.trace ℂ M T = ∑ i : ι, (Module.finrank ℂ (S i) : ℂ) * c i := by
  let e : (∀ i : ι, S i) ≃ₗ[ℂ] M :=
    (DirectSum.linearEquivFunOnFintype ℂ ι fun i => S i).symm.trans (LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hds)
  let B := (Pi.basis fun i : ι => Module.finBasis ℂ (S i)).map e
  have hB (i : ι) (j : Fin (Module.finrank ℂ (S i))) : B ⟨i, j⟩ ∈ S i := by
    have he : B ⟨i, j⟩ = (Module.finBasis ℂ (S i) j : M) := by
      simp only [B, e, Basis.map_apply, LinearEquiv.trans_apply, Pi.basis_apply, DirectSum.linearEquivFunOnFintype_symm_single]
      exact DirectSum.coeLinearMap_of S i (Module.finBasis ℂ (S i) j)
    rw [he]; exact (Module.finBasis ℂ (S i) j).2
  rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ => ?_
  have hd (j : Fin (Module.finrank ℂ (S i))) : LinearMap.toMatrix B B T ⟨i, j⟩ ⟨i, j⟩ = c i := by
    rw [LinearMap.toMatrix_apply, hT i (B ⟨i, j⟩) (hB i j), map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  simp [Matrix.diag_apply, hd]

/-- **Irreducible Submodule Character Classification on `TensorPowSpace (Fin 248) k`:**
every `E8C`-irreducible submodule `W ⊆ (ℂ²⁴⁸)^{⊗ k}` has torus trace equal to `e8WeylChar μ`
for some dominant weight `μ : Fin 8 → ℕ`. -/
theorem e8_tensorPow_irrep_char (k : ℕ) :
    letI := tensorPowLieRingModule e8StdLie248LM e8StdLie248_bracket k
    letI := tensorPowLieModule e8StdLie248LM e8StdLie248_bracket k
    ∀ (W : LieSubmodule ℂ E8C (TensorPowSpace (Fin 248) k)), LieModule.IsIrreducible ℂ E8C W →
      ∃ μ : Fin 8 → ℕ, ∀ θ : Fin 8 → ℝ,
        subTrace W.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (e8StdUnitaryRep (e8Torus θ)).1)) =
          e8WeylChar μ θ := by
  let _ := tensorPowLieRingModule e8StdLie248LM e8StdLie248_bracket k
  let _ := tensorPowLieModule e8StdLie248LM e8StdLie248_bracket k
  intro W hWirr
  classical
  have _ : Nontrivial W := by
    by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
    exact (IsSimpleOrder.bot_ne_top (α := LieSubmodule ℂ E8C W)) (Subsingleton.elim _ _)
  obtain ⟨μ₀, v₀, hv₀⟩ := exists_isHighestWeightVector (H := e8CartanC) (M := W) e8PosBase
  have hdom := hv₀.isDominantIntegral e8PosBase
  have hsupp (i : Fin 8) : e8SimpleRootC i ∈ e8PosBase.support := by simp [e8PosBase]
  let lam : Fin 8 → ℕ := fun i => (hdom (e8SimpleRootC i) (hsupp i)).choose
  have hlam_eq (i : Fin 8) : μ₀ (e8CartanH' (e8LatVec (e8SimpleRoot i))) = (lam i : ℂ) := by
    have h1 := (hdom (e8SimpleRootC i) (hsupp i)).choose_spec
    change μ₀ (IsKilling.coroot (e8MkRoot (e8SimpleRoot i) (e8SimpleRoot_mem i)).1) = (lam i : ℂ) at h1
    rwa [e8_coroot_eq] at h1
  have hμ₀_eq : μ₀ = e8LatWt (e8DomWeight lam) := by
    rw [e8Dual_eq_sum_latWt μ₀, e8DomWeight_eq_sum]
    have hlin : e8LatWt (∑ i : Fin 8, (lam i : ℤ) • e8FundWeight i) = ∑ i : Fin 8, (lam i : ℂ) • e8LatWt (e8FundWeight i) := by
      simp only [Fin.sum_univ_eight, e8LatWt_add, e8LatWt_zsmul, Int.cast_natCast]
    rw [hlin]; exact Finset.sum_congr rfl fun i _ => by rw [hlam_eq i]
  have hv' : IsHighestWeightVector e8PosBase v₀ (e8LatWt (e8DomWeight lam)) := hμ₀_eq ▸ hv₀
  refine ⟨lam, fun θ => ?_⟩
  have hW_torus : ∀ u ∈ W.toSubmodule,
      Matrix.toEuclideanLin (tensorPowMat k (e8StdUnitaryRep (e8Torus θ)).1) u ∈ W.toSubmodule := fun u hu => by
    obtain ⟨γ, X, hγ0, hγadd, hγ1, hγd⟩ := e8_exp_gen (e8Torus θ)
    rw [← hγ1]
    exact tensorPowAct_preserves_submodule k (γ := fun t => (e8StdUnitaryRep (γ t)).1) (X := e8StdLie248LM X)
      (by rw [hγ0, map_one]; rfl) (fun s t => by rw [hγadd s t, map_mul]; rfl) hγd
      W.toSubmodule (fun w hw => W.lie_mem (x := X) hw) 1 hu
  let eW : W.toSubmodule ≃ₗ[ℂ] W :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let T_W : Module.End ℂ W := eW.conj ((Matrix.toEuclideanLin (tensorPowMat k (e8StdUnitaryRep (e8Torus θ)).1)).restrict hW_torus)
  have hsub : subTrace W.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (e8StdUnitaryRep (e8Torus θ)).1)) =
      LinearMap.trace ℂ W T_W := by
    rw [subTrace_eq_trace_restrict W.toSubmodule _ hW_torus, LinearMap.trace_conj']
  rw [hsub, ← (e8_irred_formalChar_eq_weylChar hv').1 θ]
  let wK (α : TensorPowIdx (Fin 248) k) : ℂ := ∑ i : Fin k, e8LatWt (e8Wt248Int (α i)) (e8TorusLie θ)
  have hL_coord (u : W) (α : TensorPowIdx (Fin 248) k) :
      ((LieModule.toEnd ℂ e8CartanC W (e8TorusLie θ) u).1).ofLp α = wK α * u.1.ofLp α := by
    change (tensorPowLieMat k (e8StdLie248 (e8TorusLie θ : E8C)) *ᵥ u.1.ofLp) α = _
    rw [e8StdLie248_torusLie, tensorPowLieMat_diagonal, Matrix.mulVec_diagonal]
  have hG_coord (u : W) (α : TensorPowIdx (Fin 248) k) :
      ((T_W u).1).ofLp α = Complex.exp (wK α) * u.1.ofLp α := by
    change (tensorPowMat k (e8StdMat248 (e8Torus θ)) *ᵥ u.1.ofLp) α = _
    rw [e8StdMat248_torus, tensorPowMat_diagonal, Matrix.mulVec_diagonal]
    congr 1; simp only [wK, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ => (evalE8Torus_latWt θ (e8Wt248Int (α i))).symm
  have hTW_wt (μ : e8CartanC → ℂ) (u : W) (hu : u ∈ genWeightSpace W μ) :
      T_W u = Complex.exp (μ (e8TorusLie θ)) • u := by
    obtain ⟨m, hm⟩ := (mem_genWeightSpace W μ u).mp hu (e8TorusLie θ)
    have hpow (n : ℕ) (α : TensorPowIdx (Fin 248) k) :
        ((((LieModule.toEnd ℂ e8CartanC W (e8TorusLie θ) - μ (e8TorusLie θ) • (1 : Module.End ℂ W)) ^ n) u).1).ofLp α =
          (wK α - μ (e8TorusLie θ)) ^ n * u.1.ofLp α := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        let z := ((LieModule.toEnd ℂ e8CartanC W (e8TorusLie θ) - μ (e8TorusLie θ) • (1 : Module.End ℂ W)) ^ n) u
        change ((LieModule.toEnd ℂ e8CartanC W (e8TorusLie θ) z).1).ofLp α - μ (e8TorusLie θ) * z.1.ofLp α = _
        rw [hL_coord z α, ih]; ring
    apply Subtype.ext; apply WithLp.ofLp_injective; funext α; rw [hG_coord]
    change Complex.exp (wK α) * u.1.ofLp α = Complex.exp (μ (e8TorusLie θ)) * u.1.ofLp α
    have h0 : (wK α - μ (e8TorusLie θ)) ^ m * u.1.ofLp α = 0 := by rw [← hpow m α, hm]; rfl
    rcases mul_eq_zero.mp h0 with hw | hu0
    · rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hw)]
    · simp [hu0]
  have hds : DirectSum.IsInternal (fun χ : Weight ℂ e8CartanC W => (genWeightSpace W χ).toSubmodule) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieSubmodule.iSupIndep_toSubmodule.mpr <| iSupIndep_genWeightSpace' ℂ e8CartanC W)
      (LieSubmodule.iSup_toSubmodule_eq_top.mpr <| iSup_genWeightSpace_eq_top' ℂ e8CartanC W)
  have htr : LinearMap.trace ℂ W T_W =
      ∑ χ : Weight ℂ e8CartanC W, (Module.finrank ℂ (genWeightSpace W χ) : ℂ) * Complex.exp ((χ : e8CartanC → ℂ) (e8TorusLie θ)) :=
    trace_of_directSum_scalar_e8 (fun χ : Weight ℂ e8CartanC W => (genWeightSpace W χ).toSubmodule) hds
      T_W (fun χ => Complex.exp ((χ : e8CartanC → ℂ) (e8TorusLie θ)))
      (fun χ u hu => hTW_wt (⇑χ) u hu)
  rw [htr, evalE8Torus, AddMonoidAlgebra.lift_apply, Finsupp.sum]
  refine Finset.sum_bij (fun χ _ => Weight.toLinear ℂ e8CartanC W χ) (fun χ _ => ?_)
    (fun χ₁ _ χ₂ _ h => by ext H; exact LinearMap.congr_fun h H) (fun μ hμ => ?_) (fun χ _ => by simp [formalChar_apply]; rfl)
  · rw [formalChar_support_iff]; exact χ.2
  · exact ⟨⟨⇑μ, (formalChar_support_iff (H := e8CartanC) W μ).mp hμ⟩, Finset.mem_univ _, LinearMap.ext fun _ => rfl⟩

/-! ### 4. All-Weight Unitary Irreps, Exact Dimensions, and Haar–Schur Character Orthonormality -/

private lemma e8_char_ortho_engine (lam mu : Fin 8 → ℕ) :
    ((1 : ℂ) / (((696729600 * (2 * Real.pi) ^ 8 : ℝ) : ℂ))) *
      torusIntegral 8 (fun θ => e8WeylChar mu θ * star (e8WeylChar lam θ) * ((‖e8WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) =
      if mu = lam then 1 else 0 := by
  have h := CompactE8Chars.e8_all_dominant_torus_orthogonality lam mu
  rw [show (((696729600 * (2 * Real.pi) ^ 8 : ℝ) : ℂ)) = (696729600 : ℂ) * (2 * Real.pi : ℂ) ^ 8 by push_cast; rfl]
  simp_rw [mul_comm (e8WeylChar mu _) (star (e8WeylChar lam _))]
  rw [h]; by_cases hlm : lam = mu <;> [subst hlm; simp [hlm, Ne.symm hlm]]; simp

private lemma e8_char_ker_engine (lam : Fin 8 → ℕ) (θ : Fin 8 → ℝ) (hθ : e8Torus θ = 1) :
    e8WeylChar lam θ = e8WeylChar lam 0 :=
  (e8Torus_orbit_iff_chars_eq θ 0).2.1.mp ⟨1, by rw [e8WeylAngleAct_one, hθ, e8Torus_zero]⟩ lam

private lemma e8_char_zero_engine (θ : Fin 8 → ℝ) : e8WeylChar 0 θ = 1 := by
  rw [show (0 : Fin 8 → ℕ) = ![0, 0, 0, 0, 0, 0, 0, 0] by decide]; exact e8WeylChar_triv θ

private lemma e8_dense_engine (f : CompactE8 → ℂ) (hf_cont : Continuous f)
    (hf_class : ∀ g h : CompactE8, f (h * g * h⁻¹) = f g) (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset (Fin 8 → ℕ)) (c : (Fin 8 → ℕ) → ℂ),
      ∀ θ : Fin 8 → ℝ, ‖f (e8Torus θ) - ∑ lam ∈ S, c lam * e8WeylChar lam θ‖ < ε :=
  e8_torus_complex_class_function_uniform_approx_by_chars (fun θ => f (e8Torus θ))
    (hf_cont.comp continuous_e8Torus) (fun θ k => by rw [e8Torus_periodic])
    (fun w θ => by obtain ⟨n, hn⟩ := compactE8_realizes_all_weyl w; rw [← hn θ, hf_class (e8Torus θ) n]) hε

private lemma compactE8_burnside_brauer_irrep_exists (lam : Fin 8 → ℕ) :
    ∃ (k : ℕ), letI := tensorPowLieRingModule e8StdLie248LM e8StdLie248_bracket k;
      letI := tensorPowLieModule e8StdLie248LM e8StdLie248_bracket k;
      ∃ (W : LieSubmodule ℂ E8C (TensorPowSpace (Fin 248) k)),
        LieModule.IsIrreducible ℂ E8C W ∧
        (∀ g : CompactE8, ∀ v ∈ W, Matrix.toEuclideanLin (tensorPowMat k (e8StdUnitaryRep g).1) v ∈ W) ∧
        (∀ θ : Fin 8 → ℝ,
          subTrace W.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (e8StdUnitaryRep (e8Torus θ)).1)) =
            e8WeylChar lam θ) :=
  burnside_brauer_exists_irrep e8StdUnitaryRep continuous_e8StdUnitaryRep_entry
    e8StdUnitaryRep_injective e8StdUnitaryRep_trace_real
    e8StdLie248LM e8StdLie248_bracket (fun X => ⟨e8ConjTranspose X, (e8StdLie248_conjTranspose X).symm⟩)
    e8_exp_gen e8Torus continuous_e8Torus e8Torus_zero e8Torus_periodic
    (fun θ => ‖e8WeylDenom θ‖ ^ 2) continuous_e8WeylDenom_norm_sq (fun _ => sq_nonneg _)
    e8WeylDenom_norm_sq_periodic e8WeylDenom_pos_near_zero (by positivity)
    e8WeylChar (fun l => (e8WeylChar_props l).1) (fun l θ k => (e8WeylChar_props l).2.1 k θ)
    e8WeylChar_zero_re_pos e8_char_ker_engine e8_char_ortho_engine e8_tensorPow_irrep_char lam

private lemma compactE8_irrep_carrier_exists (lam : Fin 8 → ℕ) :
    ∃ (k : ℕ) (W : Submodule ℂ (TensorPowSpace (Fin 248) k)),
      (∀ g : CompactE8, ∀ v ∈ W, Matrix.toEuclideanLin (tensorPowMat k (e8StdUnitaryRep g).1) v ∈ W) ∧
      (∀ θ : Fin 8 → ℝ,
        subTrace W (Matrix.toEuclideanLin (tensorPowMat k (e8StdUnitaryRep (e8Torus θ)).1)) = e8WeylChar lam θ) ∧
      (letI := tensorPowLieRingModule e8StdLie248LM e8StdLie248_bracket k
       letI := tensorPowLieModule e8StdLie248LM e8StdLie248_bracket k
       ∃ W' : LieSubmodule ℂ E8C (TensorPowSpace (Fin 248) k),
         W'.toSubmodule = W ∧ LieModule.IsIrreducible ℂ E8C W') := by
  obtain ⟨k, hrest⟩ := compactE8_burnside_brauer_irrep_exists lam
  let _ := tensorPowLieRingModule e8StdLie248LM e8StdLie248_bracket k
  let _ := tensorPowLieModule e8StdLie248LM e8StdLie248_bracket k
  obtain ⟨W, hWirr, hW, htr⟩ := hrest
  exact ⟨k, W.toSubmodule, hW, htr, W, rfl, hWirr⟩

/-- Tensor power degree realizing the irreducible `CompactE8`-representation of highest weight `lam`. -/
def e8IrrepTensorDeg (lam : Fin 8 → ℕ) : ℕ := (compactE8_irrep_carrier_exists lam).choose

/-- Concrete `E8C`-irreducible `CompactE8`-invariant Hermitian carrier subspace
`e8IrrepCarrier lam ⊆ (ℂ²⁴⁸)^{⊗ k}` for EVERY dominant weight `lam : Fin 8 → ℕ`. -/
def e8IrrepCarrier (lam : Fin 8 → ℕ) :
    Submodule ℂ (TensorPowSpace (Fin 248) (e8IrrepTensorDeg lam)) :=
  (compactE8_irrep_carrier_exists lam).choose_spec.choose

/-- Concrete finite-dimensional Hermitian carrier space for the irreducible `CompactE8`-representation `lam`. -/
abbrev e8IrrepSpace (lam : Fin 8 → ℕ) : Type := e8IrrepCarrier lam

private lemma e8IrrepCarrier_inv (lam : Fin 8 → ℕ) (g : CompactE8)
    (v : TensorPowSpace (Fin 248) (e8IrrepTensorDeg lam)) (hv : v ∈ e8IrrepCarrier lam) :
    Matrix.toEuclideanLin (tensorPowMat (e8IrrepTensorDeg lam) (e8StdUnitaryRep g).1) v ∈ e8IrrepCarrier lam :=
  (compactE8_irrep_carrier_exists lam).choose_spec.choose_spec.1 g v hv

private lemma e8IrrepCarrier_torus_trace (lam : Fin 8 → ℕ) (θ : Fin 8 → ℝ) :
    subTrace (e8IrrepCarrier lam)
      (Matrix.toEuclideanLin (tensorPowMat (e8IrrepTensorDeg lam) (e8StdUnitaryRep (e8Torus θ)).1)) =
      e8WeylChar lam θ :=
  (compactE8_irrep_carrier_exists lam).choose_spec.choose_spec.2.1 θ

/-- Each `e8IrrepCarrier lam` underlies an irreducible complex `E8C`-module. -/
theorem e8IrrepCarrier_isIrreducible (lam : Fin 8 → ℕ) :
    letI := tensorPowLieRingModule e8StdLie248LM e8StdLie248_bracket (e8IrrepTensorDeg lam)
    letI := tensorPowLieModule e8StdLie248LM e8StdLie248_bracket (e8IrrepTensorDeg lam)
    ∃ W' : LieSubmodule ℂ E8C (TensorPowSpace (Fin 248) (e8IrrepTensorDeg lam)),
      W'.toSubmodule = e8IrrepCarrier lam ∧ LieModule.IsIrreducible ℂ E8C W' :=
  (compactE8_irrep_carrier_exists lam).choose_spec.choose_spec.2.2

/-- All-weight continuous unitary irreducible group representation `CompactE8 →* End_ℂ(e8IrrepSpace lam)`. -/
def e8GroupIrrep (lam : Fin 8 → ℕ) : CompactE8 →* Module.End ℂ (e8IrrepSpace lam) :=
  tensorPowSubRep e8StdUnitaryRep (e8IrrepTensorDeg lam) (e8IrrepCarrier lam) (e8IrrepCarrier_inv lam)

theorem e8GroupIrrep_unitary (lam : Fin 8 → ℕ) (g : CompactE8) (u v : e8IrrepSpace lam) :
    inner ℂ (e8GroupIrrep lam g u) (e8GroupIrrep lam g v) = inner ℂ u v :=
  tensorPowSubRep_unitary e8StdUnitaryRep _ _ _ g u v

theorem continuous_e8GroupIrrep_clm (lam : Fin 8 → ℕ) :
    Continuous (fun g : CompactE8 => LinearMap.toContinuousLinearMap (e8GroupIrrep lam g)) :=
  continuous_tensorPowSubRep_clm e8StdUnitaryRep continuous_e8StdUnitaryRep_entry _ _ _

/-- All-weight continuous conjugation-invariant irreducible unitary character `χ_lam : CompactE8 → ℂ`. -/
def e8GroupIrrepChar (lam : Fin 8 → ℕ) (g : CompactE8) : ℂ :=
  LinearMap.trace ℂ (e8IrrepSpace lam) (e8GroupIrrep lam g)

theorem continuous_e8GroupIrrepChar (lam : Fin 8 → ℕ) : Continuous (e8GroupIrrepChar lam) :=
  continuous_rep_char (fun g => e8GroupIrrep lam g) (continuous_e8GroupIrrep_clm lam)

theorem e8GroupIrrepChar_conj (lam : Fin 8 → ℕ) (h g : CompactE8) :
    e8GroupIrrepChar lam (h * g * h⁻¹) = e8GroupIrrepChar lam g :=
  rep_char_conj (e8GroupIrrep lam) g h

/-- Exact torus character match: `e8GroupIrrepChar lam (e8Torus θ) = e8WeylChar lam θ` for ALL `lam`. -/
theorem e8GroupIrrepChar_torus (lam : Fin 8 → ℕ) (θ : Fin 8 → ℝ) :
    e8GroupIrrepChar lam (e8Torus θ) = e8WeylChar lam θ := by
  have h := e8IrrepCarrier_torus_trace lam θ
  rw [subTrace_eq_trace_restrict (e8IrrepCarrier lam) _ (e8IrrepCarrier_inv lam (e8Torus θ))] at h
  exact h

/-- Every irreducible `CompactE8` character is strictly real-valued (`star (χ_lam g) = χ_lam g`). -/
theorem e8GroupIrrepChar_star (lam : Fin 8 → ℕ) (g : CompactE8) :
    star (e8GroupIrrepChar lam g) = e8GroupIrrepChar lam g := by
  obtain ⟨h, θ, hc⟩ := compactE8_maximal_torus_conjugacy g
  rw [← e8GroupIrrepChar_conj lam h g, hc, e8GroupIrrepChar_torus]
  exact (e8WeylChar_props lam).2.2.1 θ

/-- Normalized 8D Weyl torus integral on `T⁸ = [0, 2π]⁸` for compact exceptional `E₈`:
`(1 / (696729600 (2π)⁸)) ∫_{[0,2π]⁸} h(θ) |Δ_{E₈}(θ)|² dθ`. -/
def e8TorusWeylIntegral (h : (Fin 8 → ℝ) → ℂ) : ℂ :=
  ((1 : ℂ) / ((696729600 : ℂ) * (2 * Real.pi : ℂ) ^ 8)) *
    torusIntegral 8 (fun θ => h θ * ((‖e8WeylDenom θ‖ ^ 2 : ℝ) : ℂ))

/-- Weyl torus integral functional directly on functions `f : CompactE8 → ℂ`. -/
def e8WeylIntegral (f : CompactE8 → ℂ) : ℂ :=
  e8TorusWeylIntegral (fun θ => f (e8Torus θ))

/-- Master Burnside–Brauer + Haar–Schur + Haar–Weyl engine instantiation on `CompactE8`. -/
theorem compactE8_haar_weyl_engine_bundle :
    ∃ (char : (Fin 8 → ℕ) → CompactE8 → ℂ),
      (∀ lam, Continuous (char lam) ∧ (∀ g h, char lam (h * g * h⁻¹) = char lam g) ∧
        (∀ θ, char lam (e8Torus θ) = e8WeylChar lam θ)) ∧
      (∀ lam mu : Fin 8 → ℕ, ∫ g : CompactE8, star (char lam g) * char mu g ∂e8HaarMeasure =
        if lam = mu then 1 else 0) ∧
      (∀ (f : CompactE8 → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
        ∫ g : CompactE8, f g ∂e8HaarMeasure = e8WeylIntegral f) := by
  obtain ⟨char, hprops, hortho, hint⟩ :=
    compact_lie_burnside_brauer_haar_weyl_master (r := 8) e8HaarMeasure
      e8StdUnitaryRep continuous_e8StdUnitaryRep_entry e8StdUnitaryRep_injective e8StdUnitaryRep_trace_real
      e8StdLie248LM e8StdLie248_bracket (fun X => ⟨e8ConjTranspose X, (e8StdLie248_conjTranspose X).symm⟩)
      e8_exp_gen e8_tangent_span_top
      e8Torus continuous_e8Torus e8Torus_zero e8Torus_periodic compactE8_maximal_torus_conjugacy
      (fun θ => ‖e8WeylDenom θ‖ ^ 2) continuous_e8WeylDenom_norm_sq (fun _ => sq_nonneg _)
      e8WeylDenom_norm_sq_periodic e8WeylDenom_pos_near_zero (by positivity)
      e8WeylChar e8_char_zero_engine (fun l => (e8WeylChar_props l).1)
      (fun l θ k => (e8WeylChar_props l).2.1 k θ) e8WeylChar_zero_re_pos e8_char_ker_engine
      e8_char_ortho_engine e8_tensorPow_irrep_char e8_dense_engine
  refine ⟨char, hprops, hortho, fun f hf hc => (hint f hf hc).trans ?_⟩
  unfold e8WeylIntegral e8TorusWeylIntegral weylTorusIntegral; push_cast; rfl

/-- **All-Weight Mathlib Haar–Schur Character Orthonormality on Compact Exceptional `E₈`:**
`∫ g : CompactE8, star (e8GroupIrrepChar lam g) * e8GroupIrrepChar mu g ∂e8HaarMeasure = δ_{lam, mu}`. -/
theorem compactE8_haar_schur_orthogonality (lam mu : Fin 8 → ℕ) :
    ∫ g : CompactE8, star (e8GroupIrrepChar lam g) * e8GroupIrrepChar mu g ∂e8HaarMeasure =
      if lam = mu then (1 : ℂ) else 0 := by
  obtain ⟨char, hprops, hortho, _⟩ := compactE8_haar_weyl_engine_bundle
  have heq (nu : Fin 8 → ℕ) : e8GroupIrrepChar nu = char nu := funext <|
    (compactE8_conj_invariant_eq_iff_torus (e8GroupIrrepChar nu) (char nu)
      (fun h g => e8GroupIrrepChar_conj nu h g) (fun h g => (hprops nu).2.1 g h)).mpr fun θ =>
      (e8GroupIrrepChar_torus nu θ).trans ((hprops nu).2.2 θ).symm
  rw [heq lam, heq mu]; exact hortho lam mu

/-- **All-Weight Haar-Measure Schur Vanishing on `CompactE8`:** `∫ χ_lam = 1` iff `lam = 0`. -/
theorem compactE8_haar_integral_irrepChar (lam : Fin 8 → ℕ) :
    ∫ g : CompactE8, e8GroupIrrepChar lam g ∂e8HaarMeasure = if lam = 0 then (1 : ℂ) else 0 := by
  have h0 (g : CompactE8) : e8GroupIrrepChar 0 g = 1 := by
    obtain ⟨h, θ, hc⟩ := compactE8_maximal_torus_conjugacy g
    rw [← e8GroupIrrepChar_conj 0 h g, hc, e8GroupIrrepChar_torus, e8_char_zero_engine]
  have h := compactE8_haar_schur_orthogonality 0 lam
  simp_rw [h0, star_one, one_mul] at h
  rw [h]; by_cases hlam : lam = 0 <;> [subst hlam; simp [hlam, Ne.symm hlam]]; simp

end
end EverythingIsALie.CompactLie.E8Haar
