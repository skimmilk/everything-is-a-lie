/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.LieMetric
import EverythingIsALie.CompactLie.E7.WeylRealization
import EverythingIsALie.CompactLie.General.HuntCartanConjugacy

/-!
# Compact `E₇` Adjoint `O(133)` Action, Lie Exponential `e7Exp`, and Rank-7 Cartan Torus Match

Builds on `CompactE7LieMetric`, `CompactE7WeylRealization`, and `HuntCartanConjugacy` to construct:
1. Induced bracket `e7CoordBracket`, skew-symmetric `133 × 133` adjoint matrix `e7AdMat`, and
   continuous orthogonal adjoint homomorphism `e7AdO133 : CompactE7 →* O(133)` with compact image.
2. Concrete Lie exponential `e7Exp : E7LieAlg → ℝ → CompactE7` with `e7Exp_zero`, `e7Exp_add`,
   `e7Exp_neg`, `e7Exp_smul`, `e7Exp_conj`, and `e7AdO133_e7Exp_eq_exp_ad`.
3. Concrete rank-7 Cartan subalgebra `e7OfCartan : (Fin 7 → ℝ) →ₗ[ℝ] E7LieAlg` matching
   `e7TorusAngle` (`e7Exp (e7OfCartan ψ) 1 = e7TorusAngle ψ`) and all-`2,903,040` `W(E₇)`
   Lie-algebra realization (`e7_weyl_realize_cartan`).
-/

namespace EverythingIsALie.CompactLie.E7Lie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6
open EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group
open EverythingIsALie.CompactLie.E7Weyl
noncomputable section

/-! ### 1. Orthonormal `ℝ¹³³` Bracket, `e7AdMat`, and Compact `e7AdO133 : CompactE7 →* O(133)` -/

/-- Lie bracket transported to orthonormal `ℝ¹³³` coordinates. -/
def e7CoordBracket (x y : Fin 133 → ℝ) : Fin 133 → ℝ := e7Coord (e7Bracket (e7Coord.symm x) (e7Coord.symm y))

lemma e7CoordBracket_add_right (x y₁ y₂ : Fin 133 → ℝ) : e7CoordBracket x (y₁ + y₂) = e7CoordBracket x y₁ + e7CoordBracket x y₂ := by
  unfold e7CoordBracket; rw [map_add e7Coord.symm, ← map_add e7Coord]; congr 1; apply Subtype.ext
  change (e7Coord.symm x).1 * ((e7Coord.symm y₁).1 + (e7Coord.symm y₂).1) - ((e7Coord.symm y₁).1 + (e7Coord.symm y₂).1) * (e7Coord.symm x).1 =
    ((e7Coord.symm x).1 * (e7Coord.symm y₁).1 - (e7Coord.symm y₁).1 * (e7Coord.symm x).1) + ((e7Coord.symm x).1 * (e7Coord.symm y₂).1 - (e7Coord.symm y₂).1 * (e7Coord.symm x).1)
  rw [Matrix.mul_add, Matrix.add_mul]; abel

lemma e7CoordBracket_smul_right (c : ℝ) (x y : Fin 133 → ℝ) : e7CoordBracket x (c • y) = c • e7CoordBracket x y := by
  unfold e7CoordBracket; rw [map_smul e7Coord.symm, ← map_smul e7Coord]; congr 1; apply Subtype.ext
  change (e7Coord.symm x).1 * ((c : ℂ) • (e7Coord.symm y).1) - ((c : ℂ) • (e7Coord.symm y).1) * (e7Coord.symm x).1 =
    (c : ℂ) • ((e7Coord.symm x).1 * (e7Coord.symm y).1 - (e7Coord.symm y).1 * (e7Coord.symm x).1)
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma e7CoordBracket_skew (x y : Fin 133 → ℝ) : e7CoordBracket x y = -e7CoordBracket y x := by
  unfold e7CoordBracket; rw [← map_neg]; congr 1; apply Subtype.ext
  change (e7Coord.symm x).1 * (e7Coord.symm y).1 - (e7Coord.symm y).1 * (e7Coord.symm x).1 = -((e7Coord.symm y).1 * (e7Coord.symm x).1 - (e7Coord.symm x).1 * (e7Coord.symm y).1); abel

lemma dotProduct_e7CoordBracket_skew (x y z : Fin 133 → ℝ) : dotProduct (e7CoordBracket x y) z = -dotProduct y (e7CoordBracket x z) := by
  conv_lhs => rw [(e7Coord.apply_symm_apply z).symm]
  conv_rhs => rw [(e7Coord.apply_symm_apply y).symm]
  rw [e7CoordBracket, e7CoordBracket, dotProduct_e7Coord, dotProduct_e7Coord, e7Inner_bracket_skew]

lemma e7CoordBracket_jacobi (x y z : Fin 133 → ℝ) :
    e7CoordBracket x (e7CoordBracket y z) + e7CoordBracket y (e7CoordBracket z x) + e7CoordBracket z (e7CoordBracket x y) = 0 := by
  simp only [e7CoordBracket, LinearEquiv.symm_apply_apply, ← map_add]
  rw [show e7Bracket (e7Coord.symm x) (e7Bracket (e7Coord.symm y) (e7Coord.symm z)) +
      e7Bracket (e7Coord.symm y) (e7Bracket (e7Coord.symm z) (e7Coord.symm x)) +
      e7Bracket (e7Coord.symm z) (e7Bracket (e7Coord.symm x) (e7Coord.symm y)) = 0 from Subtype.ext <| by
    change _ + _ + _ = (0 : Mat56C); simp only [e7Bracket, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel, map_zero]

/-- Concrete `133 × 133` matrix of `ad X` in the orthonormal basis `e7Coord`. -/
def e7AdMat (X : E7LieAlg) : Matrix (Fin 133) (Fin 133) ℝ :=
  Matrix.of fun i j => e7Coord (e7Bracket X (e7Coord.symm (Pi.single j 1))) i

lemma e7AdMat_mulVec (X : E7LieAlg) (v : Fin 133 → ℝ) : e7AdMat X *ᵥ v = e7Coord (e7Bracket X (e7Coord.symm v)) := by
  have hv : v = ∑ j : Fin 133, v j • Pi.single j (1 : ℝ) := funext fun _ => by simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∀ (s : Finset (Fin 133)) (f : Fin 133 → Fin 133 → ℝ), e7CoordBracket (e7Coord X) (∑ j ∈ s, f j) = ∑ j ∈ s, e7CoordBracket (e7Coord X) (f j) := fun s f =>
    Finset.induction_on s (by simpa using e7CoordBracket_smul_right 0 (e7Coord X) 0) fun a r ha ih => by rw [Finset.sum_insert ha, e7CoordBracket_add_right, ih, Finset.sum_insert ha]
  have hlin : e7Coord (e7Bracket X (e7Coord.symm v)) = e7CoordBracket (e7Coord X) v := by unfold e7CoordBracket; rw [LinearEquiv.symm_apply_apply]
  rw [hlin]; conv_rhs => rw [hv, hsum]
  simp_rw [e7CoordBracket_smul_right]
  funext i; simp only [e7AdMat, e7CoordBracket, LinearEquiv.symm_apply_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma e7AdMat_skew (X : E7LieAlg) : (e7AdMat X)ᵀ = -e7AdMat X := by
  ext i j; have h := dotProduct_e7CoordBracket_skew (e7Coord X) (Pi.single j 1) (Pi.single i 1)
  have hL : dotProduct (e7CoordBracket (e7Coord X) (Pi.single j 1)) (Pi.single i 1) = e7AdMat X i j := by
    rw [dotProduct_single, mul_one]; unfold e7CoordBracket e7AdMat; rw [LinearEquiv.symm_apply_apply]; rfl
  have hR : dotProduct (Pi.single j 1) (e7CoordBracket (e7Coord X) (Pi.single i 1)) = e7AdMat X j i := by
    rw [single_dotProduct, one_mul]; unfold e7CoordBracket e7AdMat; rw [LinearEquiv.symm_apply_apply]; rfl
  rw [hL, hR] at h; exact neg_eq_iff_eq_neg.mp h.symm

def e7AdO133Mat (g : CompactE7) : Matrix (Fin 133) (Fin 133) ℝ :=
  Matrix.of fun i j => e7Coord (e7AdAct g (e7Coord.symm (Pi.single j 1))) i

lemma e7AdO133Mat_mulVec (g : CompactE7) (X : E7LieAlg) : e7AdO133Mat g *ᵥ e7Coord X = e7Coord (e7AdAct g X) := by
  have hadd (A B : E7LieAlg) : e7AdAct g (A + B) = e7AdAct g A + e7AdAct g B := Subtype.ext <| by change g.1.1 * (A.1 + B.1) * g.1.1ᴴ = g.1.1 * A.1 * g.1.1ᴴ + g.1.1 * B.1 * g.1.1ᴴ; rw [Matrix.mul_add, Matrix.add_mul]
  have hsmul (c : ℝ) (A : E7LieAlg) : e7AdAct g (c • A) = c • e7AdAct g A := Subtype.ext <| by change g.1.1 * ((c : ℂ) • A.1) * g.1.1ᴴ = (c : ℂ) • (g.1.1 * A.1 * g.1.1ᴴ); rw [Matrix.mul_smul, Matrix.smul_mul]
  have hX : X = ∑ j : Fin 133, e7Coord X j • e7Coord.symm (Pi.single j 1) := by
    apply e7Coord.injective; simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]; exact funext fun _ => by simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∀ (s : Finset (Fin 133)) (f : Fin 133 → E7LieAlg), e7AdAct g (∑ j ∈ s, f j) = ∑ j ∈ s, e7AdAct g (f j) := fun s f =>
    Finset.induction_on s (by simpa using hsmul 0 0) fun a r ha ih => by rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  conv_rhs => rw [hX, hsum, map_sum]
  simp_rw [hsmul, map_smul]
  funext i; simp only [e7AdO133Mat, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **Orthogonal Adjoint Representation `e7AdO133 : CompactE7 →* O(133)`.** -/
def e7AdO133 : CompactE7 →* Matrix.orthogonalGroup (Fin 133) ℝ where
  toFun g := ⟨e7AdO133Mat g, by
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j
    have hdot := e7Inner_ad_invariant g (e7Coord.symm (Pi.single i 1)) (e7Coord.symm (Pi.single j 1))
    rw [← dotProduct_e7Coord, ← dotProduct_e7Coord, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      ← e7AdO133Mat_mulVec, ← e7AdO133Mat_mulVec, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul] at hdot
    simpa [Matrix.mulVec_single, dotProduct_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hdot⟩
  map_one' := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change e7AdO133Mat 1 *ᵥ Pi.single j 1 = (1 : Matrix (Fin 133) (Fin 133) ℝ) *ᵥ Pi.single j 1
    rw [show Pi.single j (1 : ℝ) = e7Coord (e7Coord.symm (Pi.single j 1)) from (e7Coord.apply_symm_apply _).symm, e7AdO133Mat_mulVec, Matrix.one_mulVec]
    congr 1; apply Subtype.ext; change (1 : Mat56C) * _ * (1 : Mat56C)ᴴ = _; simp
  map_mul' g h := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change e7AdO133Mat (g * h) *ᵥ Pi.single j 1 = (e7AdO133Mat g * e7AdO133Mat h) *ᵥ Pi.single j 1
    rw [← Matrix.mulVec_mulVec, show Pi.single j (1 : ℝ) = e7Coord (e7Coord.symm (Pi.single j 1)) from (e7Coord.apply_symm_apply _).symm,
      e7AdO133Mat_mulVec, e7AdO133Mat_mulVec, e7AdO133Mat_mulVec]
    congr 1; apply Subtype.ext; change (g.1.1 * h.1.1) * _ * (g.1.1 * h.1.1)ᴴ = g.1.1 * (h.1.1 * _ * h.1.1ᴴ) * g.1.1ᴴ
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

lemma e7AdO133_mulVec (g : CompactE7) (X : E7LieAlg) : (e7AdO133 g).1 *ᵥ e7Coord X = e7Coord (e7AdAct g X) := e7AdO133Mat_mulVec g X

lemma e7AdO133_preserves_bracket (g : CompactE7) (x y : Fin 133 → ℝ) :
    (e7AdO133 g).1 *ᵥ e7CoordBracket x y = e7CoordBracket ((e7AdO133 g).1 *ᵥ x) ((e7AdO133 g).1 *ᵥ y) := by
  conv_rhs => rw [(e7Coord.apply_symm_apply x).symm, (e7Coord.apply_symm_apply y).symm]
  rw [e7CoordBracket, e7AdO133_mulVec, e7AdO133_mulVec, e7AdO133_mulVec, e7CoordBracket, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  congr 1; apply Subtype.ext; change g.1.1 * (_ * _ - _ * _) * g.1.1ᴴ = (g.1.1 * _ * g.1.1ᴴ) * (g.1.1 * _ * g.1.1ᴴ) - (g.1.1 * _ * g.1.1ᴴ) * (g.1.1 * _ * g.1.1ᴴ)
  rw [Matrix.mul_sub, Matrix.sub_mul]
  congr 1 <;> (simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g.1.1ᴴ g.1.1, unit56_h_mul g.1, Matrix.one_mul])

theorem continuous_e7AdO133 : Continuous e7AdO133 := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  let Bi : E7LieAlg := e7Coord.symm (Pi.single i 1)
  let Bj : E7LieAlg := e7Coord.symm (Pi.single j 1)
  have hEq : (fun g : CompactE7 => e7AdO133Mat g i j) =
      fun g : CompactE7 => -(((g.1.1 * Bj.1 * g.1.1ᴴ) * Bi.1).trace.re) / 12 := by
    funext g
    have h1 : e7AdO133Mat g i j = dotProduct (e7Coord (e7AdAct g Bj)) (e7Coord Bi) := by
      rw [show e7Coord Bi = Pi.single i 1 from e7Coord.apply_symm_apply _, dotProduct_single, mul_one]; rfl
    rw [h1, dotProduct_e7Coord]; rfl
  rw [hEq]
  have hg : Continuous (fun g : CompactE7 => g.1.1) := continuous_subtype_val.comp continuous_subtype_val
  have hmat : Continuous (fun g : CompactE7 => (g.1.1 * Bj.1 * g.1.1ᴴ) * Bi.1) :=
    ((hg.matrix_mul continuous_const).matrix_mul (continuous_star.comp hg)).matrix_mul continuous_const
  have htr : Continuous (fun M : Mat56C => M.trace) := continuous_finsetSum _ fun k _ => (continuous_apply k).comp (continuous_apply k)
  exact ((Complex.continuous_re.comp (htr.comp hmat)).neg).div_const 12

theorem isCompact_e7AdO133_range : IsCompact (e7AdO133.range : Set (Matrix.orthogonalGroup (Fin 133) ℝ)) := by
  simpa [MonoidHom.coe_range] using isCompact_range continuous_e7AdO133

/-! ### 2. Concrete Lie Exponential `e7Exp : E7LieAlg → ℝ → CompactE7` & `Ad(exp(tX)) = exp(t ad X)` -/

/-- **Concrete Lie Exponential `e7Exp : E7LieAlg → ℝ → CompactE7`** defined via `NormedSpace.exp`. -/
def e7Exp (X : E7LieAlg) (t : ℝ) : CompactE7 :=
  ⟨⟨e7ExpMat X t, (e7ExpMat_mem_compactE7 X t).1⟩, (e7ExpMat_mem_compactE7 X t).2⟩

theorem e7Exp_zero (X : E7LieAlg) : e7Exp X 0 = 1 := Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
  change e7ExpMat X 0 *ᵥ Pi.single j 1 = (1 : Mat56C) *ᵥ Pi.single j 1
  rw [e7ExpMat_mulVec, e7ExpCLM_zero, Matrix.one_mulVec]; rfl

theorem e7Exp_add (X : E7LieAlg) (s t : ℝ) : e7Exp X (s + t) = e7Exp X s * e7Exp X t :=
  Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change e7ExpMat X (s + t) *ᵥ Pi.single j 1 = (e7ExpMat X s * e7ExpMat X t) *ᵥ Pi.single j 1
    rw [← Matrix.mulVec_mulVec, e7ExpMat_mulVec, e7ExpMat_mulVec, e7ExpMat_mulVec, e7ExpCLM_add]; rfl

theorem e7Exp_neg (X : E7LieAlg) (t : ℝ) : e7Exp X (-t) = (e7Exp X t)⁻¹ :=
  (inv_eq_of_mul_eq_one_left (by rw [← e7Exp_add X (-t) t, neg_add_cancel, e7Exp_zero])).symm

theorem e7Exp_smul (X : E7LieAlg) (c t : ℝ) : e7Exp (c • X) t = e7Exp X (c * t) :=
  Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change e7ExpMat (c • X) t *ᵥ Pi.single j 1 = e7ExpMat X (c * t) *ᵥ Pi.single j 1
    rw [e7ExpMat_mulVec, e7ExpMat_mulVec, e7ExpCLM, e7ExpCLM]
    have h : t • mat56CLM (c • X).1 = (c * t) • mat56CLM X.1 := ContinuousLinearMap.ext fun v => by
      change (t : ℝ) • (((c : ℂ) • X.1) *ᵥ v) = (c * t : ℝ) • (X.1 *ᵥ v)
      rw [Matrix.smul_mulVec]; funext i; simp [Complex.real_smul]; ring
    rw [h]

private lemma hasDerivAt_e7ExpMat_entry (X : E7LieAlg) (a b : Fin 56) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (e7Exp X s).1.1 a b) ((X.1 * (e7Exp X t).1.1) a b) t := by
  have h1 : (fun s : ℝ => (e7Exp X s).1.1 a b) = fun s => e7ExpCLM X s (Pi.single b 1) a :=
    funext fun s => by rw [← e7ExpMat_mulVec X s (Pi.single b 1)]; change _ = ((e7Exp X s).1.1 *ᵥ Pi.single b 1) a; simp
  rw [h1]
  have hd := ((ContinuousLinearMap.proj (R := ℝ) a).comp (ContinuousLinearMap.apply ℝ Vec56C (Pi.single b 1))).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_e7ExpCLM X t)
  refine hd.congr_deriv ?_
  change (X.1 *ᵥ (e7ExpCLM X t (Pi.single b 1))) a = (X.1 * (e7Exp X t).1.1) a b
  rw [← e7ExpMat_mulVec X t (Pi.single b 1)]; change (X.1 *ᵥ ((e7Exp X t).1.1 *ᵥ Pi.single b 1)) a = _
  rw [Matrix.mulVec_mulVec]; simp

private lemma hasDerivAt_e7ExpMat_neg_entry (X : E7LieAlg) (a b : Fin 56) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (e7Exp X (-s)).1.1 a b) (-(X.1 * (e7Exp X (-t)).1.1) a b) t := by
  exact ((hasDerivAt_e7ExpMat_entry X a b (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)

private lemma e7Exp_comm (X : E7LieAlg) (s : ℝ) : (e7Exp X s).1.1 * X.1 = X.1 * (e7Exp X s).1.1 :=
  Matrix.ext_of_mulVec_single fun k => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change e7ExpMat X s *ᵥ (X.1 *ᵥ Pi.single k 1) = X.1 *ᵥ (e7ExpMat X s *ᵥ Pi.single k 1)
    rw [e7ExpMat_mulVec, e7ExpMat_mulVec]
    have hc : Commute (s • mat56CLM X.1) (mat56CLM X.1) := ContinuousLinearMap.ext fun v => by simp
    exact congrArg (fun f : Vec56C →L[ℝ] Vec56C => f (Pi.single k 1)) hc.exp_left.eq

private lemma e7Exp_conj_aux (g : CompactE7) (X : E7LieAlg) (t : ℝ) :
    g * e7Exp X t * g⁻¹ = e7Exp (e7AdAct g X) t := by
  let Y : E7LieAlg := e7AdAct g X
  let F : ℝ → Mat56C := fun s => (e7Exp Y (-s)).1.1 * g.1.1 * (e7Exp X s).1.1 * g.1.1ᴴ
  have hF_all : F t = 1 := Matrix.ext fun a b => by
    have hF (s : ℝ) : HasDerivAt (fun r => F r a b) 0 s := by
      have hL (c : Fin 56) : HasDerivAt (fun r => ((e7Exp Y (-r)).1.1 * g.1.1) a c)
          ((-(Y.1 * (e7Exp Y (-s)).1.1) * g.1.1) a c) s := by
        simpa [Matrix.mul_apply, Finset.sum_mul] using
          HasDerivAt.fun_sum (u := Finset.univ) fun m _ => (hasDerivAt_e7ExpMat_neg_entry Y a m s).mul_const (g.1.1 m c)
      have hM (d : Fin 56) : HasDerivAt (fun r => ((e7Exp Y (-r)).1.1 * g.1.1 * (e7Exp X r).1.1) a d)
          (((-(Y.1 * (e7Exp Y (-s)).1.1) * g.1.1) * (e7Exp X s).1.1 + ((e7Exp Y (-s)).1.1 * g.1.1) * (X.1 * (e7Exp X s).1.1)) a d) s := by
        simpa [Matrix.mul_apply, Finset.sum_add_distrib] using
          HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (hL c).fun_mul (hasDerivAt_e7ExpMat_entry X c d s)
      have hR : HasDerivAt (fun r => F r a b)
          ((((-(Y.1 * (e7Exp Y (-s)).1.1) * g.1.1) * (e7Exp X s).1.1 + ((e7Exp Y (-s)).1.1 * g.1.1) * (X.1 * (e7Exp X s).1.1)) * g.1.1ᴴ) a b) s := by
        simpa [F, Matrix.mul_apply, Finset.sum_mul] using
          HasDerivAt.fun_sum (u := Finset.univ) fun d _ => (hM d).mul_const (g.1.1ᴴ d b)
      refine hR.congr_deriv ?_
      have hY : Y.1 * g.1.1 = g.1.1 * X.1 := by
        change (g.1.1 * X.1 * g.1.1ᴴ) * g.1.1 = _; rw [Matrix.mul_assoc, Matrix.mul_assoc, unit56_h_mul g.1, Matrix.mul_one]
      have h0 : (-(Y.1 * (e7Exp Y (-s)).1.1) * g.1.1) * (e7Exp X s).1.1 + ((e7Exp Y (-s)).1.1 * g.1.1) * (X.1 * (e7Exp X s).1.1) = 0 := by
        rw [← e7Exp_comm Y (-s), Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Y.1 g.1.1, hY]
        simp only [Matrix.mul_assoc, neg_add_cancel]
      rw [h0, Matrix.zero_mul]; rfl
    have hc := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) t 0
    have h0 : F 0 = 1 := by simp [F, e7Exp_zero, unit56_mul_h g.1]
    rw [hc, h0]
  refine Subtype.ext <| Subtype.ext ?_
  have hmul := congrArg (fun M : Mat56C => (e7Exp Y t).1.1 * M) hF_all
  have hinv : (e7Exp Y t).1.1 * (e7Exp Y (-t)).1.1 = 1 := by
    simpa [e7Exp_zero] using congrArg (fun f : CompactE7 => f.1.1) (e7Exp_add Y t (-t)).symm
  change g.1.1 * (e7Exp X t).1.1 * g.1.1ᴴ = (e7Exp Y t).1.1
  simpa [F, Matrix.mul_assoc, ← Matrix.mul_assoc (e7Exp Y t).1.1 (e7Exp Y (-t)).1.1, hinv] using hmul

theorem e7Exp_conj (g : CompactE7) (X : E7LieAlg) (t : ℝ) :
    g * e7Exp X t * g⁻¹ = e7Exp (e7AdAct g X) t := e7Exp_conj_aux g X t

/-- **Adjoint Exponential Identity:** `e7AdO133 (e7Exp X t) = exp (t • ad X)` on `ℝ¹³³`. -/
theorem e7AdO133_e7Exp_eq_exp_ad (X : E7LieAlg) (t : ℝ) (v : Fin 133 → ℝ) :
    (e7AdO133 (e7Exp X t)).1 *ᵥ v =
      NormedSpace.exp (t • adCLMOf e7CoordBracket e7CoordBracket_add_right e7CoordBracket_smul_right (e7Coord X)) v := by
  let adX := adCLMOf e7CoordBracket e7CoordBracket_add_right e7CoordBracket_smul_right (e7Coord X)
  let Y : E7LieAlg := e7Coord.symm v
  let G : ℝ → Fin 133 → ℝ := fun s => e7Coord (e7AdAct (e7Exp X s) Y)
  have hinv (r : ℝ) : (e7Exp X r).1.1ᴴ = (e7Exp X (-r)).1.1 :=
    congrArg (fun f : CompactE7 => f.1.1) (e7Exp_neg X r).symm
  have hG_deriv (s : ℝ) : HasDerivAt G (e7CoordBracket (e7Coord X) (G s)) s := by
    let hM : ℝ → Mat56C := fun r => (e7Exp X r).1.1 * Y.1 * (e7Exp X (-r)).1.1
    have hM_deriv (a b : Fin 56) : HasDerivAt (fun r => hM r a b) ((X.1 * hM s - hM s * X.1) a b) s := by
      have hleft (c : Fin 56) : HasDerivAt (fun r => ((e7Exp X r).1.1 * Y.1) a c) (((X.1 * (e7Exp X s).1.1) * Y.1) a c) s := by
        simpa [Matrix.mul_apply, Finset.sum_mul] using
          HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hasDerivAt_e7ExpMat_entry X a k s).mul_const (Y.1 k c)
      have hprod : HasDerivAt (fun r => hM r a b)
          ((((X.1 * (e7Exp X s).1.1) * Y.1) * (e7Exp X (-s)).1.1 +
            ((e7Exp X s).1.1 * Y.1) * (-(X.1 * (e7Exp X (-s)).1.1))) a b) s := by
        simpa [hM, Matrix.mul_apply, Finset.sum_add_distrib] using
          HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (hleft c).fun_mul (hasDerivAt_e7ExpMat_neg_entry X c b s)
      refine hprod.congr_deriv ?_
      have hmat : ((X.1 * (e7Exp X s).1.1) * Y.1) * (e7Exp X (-s)).1.1 + ((e7Exp X s).1.1 * Y.1) * (-(X.1 * (e7Exp X (-s)).1.1)) =
          X.1 * hM s - hM s * X.1 := by
        rw [← e7Exp_comm X (-s), Matrix.mul_neg, ← sub_eq_add_neg]; simp only [hM, Matrix.mul_assoc]
      rw [hmat]
    have hG_eq (r : ℝ) (i : Fin 133) : G r i = -((hM r * (e7Coord.symm (Pi.single i 1)).1).trace.re) / 12 := by
      have h1 : G r i = dotProduct (e7Coord (e7AdAct (e7Exp X r) Y)) (e7Coord (e7Coord.symm (Pi.single i 1))) := by
        rw [LinearEquiv.apply_symm_apply, dotProduct_single, mul_one]
      rw [h1, dotProduct_e7Coord]
      change -(((e7Exp X r).1.1 * Y.1 * (e7Exp X r).1.1ᴴ * (e7Coord.symm (Pi.single i 1)).1).trace.re) / 12 = _
      rw [hinv r]
    refine hasDerivAt_pi.mpr fun i => ?_
    let Bi := e7Coord.symm (Pi.single i 1)
    have htrD : HasDerivAt (fun r => (hM r * Bi.1).trace) (((X.1 * hM s - hM s * X.1) * Bi.1).trace) s := by
      unfold Matrix.trace Matrix.diag
      exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun m _ => (hM_deriv k m).mul_const (Bi.1 m k)
    have hreD := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s htrD).neg).div_const 12
    have hfun : (fun r => G r i) = fun r => -(Complex.reCLM (hM r * Bi.1).trace) / 12 := funext fun r => hG_eq r i
    rw [hfun]
    refine hreD.congr_deriv ?_
    have hbr : e7CoordBracket (e7Coord X) (G s) i = dotProduct (e7Coord (e7Bracket X (e7AdAct (e7Exp X s) Y))) (e7Coord Bi) := by
      rw [show e7Coord Bi = Pi.single i 1 from e7Coord.apply_symm_apply _, dotProduct_single, mul_one]
      unfold e7CoordBracket G; rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rw [hbr, dotProduct_e7Coord]
    change _ = -(((X.1 * ((e7Exp X s).1.1 * Y.1 * (e7Exp X s).1.1ᴴ) - ((e7Exp X s).1.1 * Y.1 * (e7Exp X s).1.1ᴴ) * X.1) * Bi.1).trace.re) / 12
    rw [hinv s]; rfl
  let F : ℝ → Fin 133 → ℝ := fun s => NormedSpace.exp ((-s) • adX) (G s)
  have hF (s : ℝ) : HasDerivAt F 0 s := by
    have he1 : HasDerivAt (fun r => NormedSpace.exp ((-r) • adX)) (-(NormedSpace.exp ((-s) • adX) * adX)) s := by
      have hcm : Commute ((-s) • adX) adX := ContinuousLinearMap.ext fun w => by simp
      have hc : NormedSpace.exp ((-s) • adX) * adX = adX * NormedSpace.exp ((-s) • adX) := hcm.exp_left.eq
      exact ((hasDerivAt_exp_smul_const' adX (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by rw [neg_one_smul]; exact congrArg Neg.neg hc.symm)
    have hprod := he1.clm_apply (hG_deriv s)
    refine hprod.congr_deriv ?_
    change -(NormedSpace.exp ((-s) • adX) (e7CoordBracket (e7Coord X) (G s))) +
      NormedSpace.exp ((-s) • adX) (e7CoordBracket (e7Coord X) (G s)) = 0
    exact neg_add_cancel _
  have hc := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) t 0
  have h0 : F 0 = v := by
    have h1 : e7AdAct 1 Y = Y := Subtype.ext <| by change (1 : Mat56C) * Y.1 * (1 : Mat56C)ᴴ = Y.1; simp
    dsimp only [F]; rw [neg_zero, zero_smul, NormedSpace.exp_zero]; change G 0 = v; simp only [G, e7Exp_zero, h1]; exact e7Coord.apply_symm_apply v
  rw [h0] at hc
  have hmul : NormedSpace.exp (t • adX) (F t) = NormedSpace.exp (t • adX) v := congrArg (fun w => NormedSpace.exp (t • adX) w) hc
  have hL : NormedSpace.exp (t • adX) (F t) = G t := by
    have hexp_inv : NormedSpace.exp (t • adX) * NormedSpace.exp ((-t) • adX) = 1 := by
      let H : ℝ → ((Fin 133 → ℝ) →L[ℝ] Fin 133 → ℝ) := fun s => NormedSpace.exp (s • adX) * NormedSpace.exp ((-s) • adX)
      have hH (s : ℝ) : HasDerivAt H 0 s := by
        have hcm : Commute (s • adX) adX := ContinuousLinearMap.ext fun w => by simp
        have hc1 : NormedSpace.exp (s • adX) * adX = adX * NormedSpace.exp (s • adX) := hcm.exp_left.eq
        have h1 : HasDerivAt (fun r => NormedSpace.exp (r • adX)) (NormedSpace.exp (s • adX) * adX) s :=
          (hasDerivAt_exp_smul_const' adX s).congr_deriv hc1.symm
        have h2 : HasDerivAt (fun r => NormedSpace.exp ((-r) • adX)) (-(adX * NormedSpace.exp ((-s) • adX))) s :=
          ((hasDerivAt_exp_smul_const' adX (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by rw [neg_one_smul])
        exact (h1.mul h2).congr_deriv (by rw [mul_assoc, ← mul_add, add_neg_cancel, mul_zero])
      have hHc := is_const_of_deriv_eq_zero (fun s => (hH s).differentiableAt) (fun s => (hH s).deriv) t 0
      simpa [H, neg_zero, zero_smul, NormedSpace.exp_zero] using hHc
    change (NormedSpace.exp (t • adX) * NormedSpace.exp ((-t) • adX)) (G t) = G t; rw [hexp_inv]; rfl
  rw [hL] at hmul
  rw [show v = e7Coord Y from (e7Coord.apply_symm_apply v).symm, e7AdO133_mulVec]
  simpa [G, Y, adX] using hmul

/-! ### 3. Rank-7 Cartan `e7OfCartan`, Torus Exponential Match, and `W(E₇)` Realization -/

def su3DiagAlg (d : Fin 3 → ℝ) (hd : d 0 + d 1 + d 2 = 0) : SU3Alg :=
  ⟨Matrix.diagonal (fun i => (d i : ℂ) * Complex.I),
   ⟨by rw [Matrix.diagonal_conjTranspose]; ext i j; by_cases h : i = j
       · subst h; simp
       · simp [h],
    by rw [Matrix.trace_diagonal, Fin.sum_univ_three]; exact_mod_cast (by
         have : ((d 0 : ℂ) + (d 1 : ℂ) + (d 2 : ℂ)) * Complex.I = 0 := by rw [← Complex.ofReal_add, ← Complex.ofReal_add, hd]; simp
         linear_combination this)⟩⟩

def e7CartanA (ψ : Fin 7 → ℝ) : Fin 3 → ℝ := e6TriA (e6AngleToV (e7AngleToE6 ψ))
def e7CartanB (ψ : Fin 7 → ℝ) : Fin 3 → ℝ := e6TriB (e6AngleToV (e7AngleToE6 ψ))
def e7CartanC (ψ : Fin 7 → ℝ) : Fin 3 → ℝ := e6TriC (e6AngleToV (e7AngleToE6 ψ))

/-- Concrete rank-7 Cartan subalgebra embedding `e7OfCartan : (Fin 7 → ℝ) →ₗ[ℝ] E7LieAlg`. -/
def e7OfCartan : (Fin 7 → ℝ) →ₗ[ℝ] E7LieAlg where
  toFun ψ := e7ParamMap ((su3DiagAlg (e7CartanA ψ) (e6TriA_sum _), su3DiagAlg (e7CartanB ψ) (e6TriB_sum _),
    su3DiagAlg (e7CartanC ψ) (e6TriC_sum _), 0), e7AngleToU1 ψ, 0)
  map_add' ψ₁ ψ₂ := by
    rw [← map_add]; congr 1
    have hE6 : e7AngleToE6 (ψ₁ + ψ₂) = e7AngleToE6 ψ₁ + e7AngleToE6 ψ₂ := funext fun k => by fin_cases k <;> (simp [e7AngleToE6, e7AngleToU1]; ring)
    have hV : e6AngleToV (e7AngleToE6 (ψ₁ + ψ₂)) = e6AngleToV (e7AngleToE6 ψ₁) + e6AngleToV (e7AngleToE6 ψ₂) := by
      rw [hE6]; funext k; fin_cases k <;> (simp [e6AngleToV]; ring)
    refine Prod.ext (Prod.ext (Subtype.ext <| by ext i j; by_cases h : i = j <;> [subst h; simp [su3DiagAlg, h]]; fin_cases i <;> (simp [su3DiagAlg, e7CartanA, hV, e6TriA]; ring))
      (Prod.ext (Subtype.ext <| by ext i j; by_cases h : i = j <;> [subst h; simp [su3DiagAlg, h]]; fin_cases i <;> (simp [su3DiagAlg, e7CartanB, hV, e6TriB, e6TriA]; ring))
        (Prod.ext (Subtype.ext <| by ext i j; by_cases h : i = j <;> [subst h; simp [su3DiagAlg, h]]; fin_cases i <;> (simp [su3DiagAlg, e7CartanC, hV, e6TriC, e6TriB, e6TriA]; ring)) (by simp))))
      (Prod.ext (by simp [e7AngleToU1]; ring) (by simp))
  map_smul' c ψ := by
    rw [RingHom.id_apply, ← map_smul]; congr 1
    have hE6 : e7AngleToE6 (c • ψ) = c • e7AngleToE6 ψ := funext fun k => by fin_cases k <;> (simp [e7AngleToE6, e7AngleToU1]; ring)
    have hV : e6AngleToV (e7AngleToE6 (c • ψ)) = c • e6AngleToV (e7AngleToE6 ψ) := by
      rw [hE6]; funext k; fin_cases k <;> (simp [e6AngleToV]; ring)
    refine Prod.ext (Prod.ext (Subtype.ext <| by ext i j; by_cases h : i = j <;> [subst h; simp [su3DiagAlg, h]]; fin_cases i <;> (simp [su3DiagAlg, e7CartanA, hV, e6TriA, Complex.real_smul]; ring))
      (Prod.ext (Subtype.ext <| by ext i j; by_cases h : i = j <;> [subst h; simp [su3DiagAlg, h]]; fin_cases i <;> (simp [su3DiagAlg, e7CartanB, hV, e6TriB, e6TriA, Complex.real_smul]; ring))
        (Prod.ext (Subtype.ext <| by ext i j; by_cases h : i = j <;> [subst h; simp [su3DiagAlg, h]]; fin_cases i <;> (simp [su3DiagAlg, e7CartanC, hV, e6TriC, e6TriB, e6TriA, Complex.real_smul]; ring)) (by simp))))
      (Prod.ext (by simp [e7AngleToU1]; ring) (by simp))

private lemma hasDerivAt_phaseC (ω s : ℝ) : HasDerivAt (fun r : ℝ => phaseC (r * ω)) (((ω : ℂ) * Complex.I) * phaseC (s * ω)) s := by
  have h1 : HasDerivAt (fun r : ℝ => ((r * ω : ℝ) : ℂ) * Complex.I) ((ω : ℂ) * Complex.I) s := by
    have h0 := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const ((ω : ℂ) * Complex.I)
    have heq : (fun r : ℝ => ((r * ω : ℝ) : ℂ) * Complex.I) = fun r : ℝ => Complex.ofRealCLM r * ((ω : ℂ) * Complex.I) :=
      funext fun r => by simp [Complex.ofRealCLM_apply]; ring
    rw [heq]; simpa using h0
  simpa [phaseC, mul_comm] using h1.cexp

lemma e7OfCartan_mulVec_toFreud56 (ψ : Fin 7 → ℝ) (v : Vec56C) :
    let p := toFreud56 v; let M := albertToTri p.2.1; let N := albertToTri p.2.2.1
    let a := e7CartanA ψ; let b := e7CartanB ψ; let c := e7CartanC ψ; let u := e7AngleToU1 ψ
    toFreud56 ((e7OfCartan ψ).1 *ᵥ v) =
      (((-3 * u : ℝ) : ℂ) * Complex.I * p.1,
       triToAlbert (Matrix.of fun i j => ((u + a i - b j : ℝ) : ℂ) * Complex.I * M.1 i j,
                    Matrix.of fun i j => ((u + b i - c j : ℝ) : ℂ) * Complex.I * M.2.1 i j,
                    Matrix.of fun i j => ((u + c i - a j : ℝ) : ℂ) * Complex.I * M.2.2 i j),
       triToAlbert (Matrix.of fun i j => ((-u + b i - a j : ℝ) : ℂ) * Complex.I * N.1 i j,
                    Matrix.of fun i j => ((-u + a i - c j : ℝ) : ℂ) * Complex.I * N.2.1 i j,
                    Matrix.of fun i j => ((-u + c i - b j : ℝ) : ℂ) * Complex.I * N.2.2 i j),
       ((3 * u : ℝ) : ℂ) * Complex.I * p.2.2.2) := by
  let a := e7CartanA ψ; let b := e7CartanB ψ; let c := e7CartanC ψ; let u := e7AngleToU1 ψ
  let H6p : E6ParamR := (su3DiagAlg a (e6TriA_sum _), su3DiagAlg b (e6TriB_sum _), su3DiagAlg c (e6TriC_sum _), 0)
  change toFreud56 ((blockFreud56 0 (e6ParamMat H6p) ((e6ParamMat H6p).map (starRingEnd ℂ)) 0 +
    blockFreud56 (-3 * ((u : ℂ) * Complex.I)) (((u : ℂ) * Complex.I) • 1) (-((u : ℂ) * Complex.I) • 1) (3 * ((u : ℂ) * Complex.I)) +
    e7OffMat (triToAlbert 0)) *ᵥ v) = _
  rw [show e7OffMat (triToAlbert 0) = 0 from Matrix.ext_of_mulVec_single fun j => by
    rw [e7OffMat_mulVec, show triToAlbert 0 = 0 by simpa using triToAlbert_smul 0 0, Matrix.zero_mulVec]
    exact freud56_ext (by simp [e7EMinusAct, e7EPlusAct, toFreud56_zero, vecConj_zero, show ∀ w, albertCrossC 0 w = 0 from fun w => by rw [albertCrossC_comm, albertCrossC_zero_right]]),
    add_zero, Matrix.add_mulVec, toFreud56_add, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec]
  have hD6 (X : Vec27C) : albertToTri (e6ParamMat H6p *ᵥ X) =
      (Matrix.of fun i j => ((a i - b j : ℝ) : ℂ) * Complex.I * (albertToTri X).1 i j,
       Matrix.of fun i j => ((b i - c j : ℝ) : ℂ) * Complex.I * (albertToTri X).2.1 i j,
       Matrix.of fun i j => ((c i - a j : ℝ) : ℂ) * Complex.I * (albertToTri X).2.2 i j) := by
    rw [e6ParamMat, triEndMat_mulVec _ (e6TriOp_add _) (e6TriOp_smul _), albertToTri_triToAlbert]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp [H6p, e6TriOp, e6TriSu3, e6TriD1, e6TriD2, su3DiagAlg, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring)
  have hD6c (Y : Vec27C) : albertToTri ((e6ParamMat H6p).map (starRingEnd ℂ) *ᵥ Y) =
      (Matrix.of fun i j => ((b i - a j : ℝ) : ℂ) * Complex.I * (albertToTri Y).1 i j,
       Matrix.of fun i j => ((a i - c j : ℝ) : ℂ) * Complex.I * (albertToTri Y).2.1 i j,
       Matrix.of fun i j => ((c i - b j : ℝ) : ℂ) * Complex.I * (albertToTri Y).2.2 i j) := by
    have hcc : (e6ParamMat H6p).map (starRingEnd ℂ) *ᵥ Y = vecConj (e6ParamMat H6p *ᵥ vecConj Y) := by
      funext i; simp [vecConj, Matrix.mulVec, dotProduct]
    rw [hcc, albertToTri_vecConj, hD6, albertToTri_vecConj]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp [Matrix.conjTranspose_apply, Complex.conj_I]; ring)
  have hinj (X Y : Vec27C) (h : albertToTri X = albertToTri Y) : X = Y := by
    rw [← triToAlbert_albertToTri X, ← triToAlbert_albertToTri Y, h]
  refine Prod.ext (by push_cast; ring) (Prod.ext ?_ (Prod.ext ?_ (by push_cast; ring)))
  · apply hinj; dsimp only; rw [albertToTri_add, hD6, Matrix.smul_mulVec, Matrix.one_mulVec, albertToTri_smul, albertToTri_triToAlbert]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp; ring)
  · apply hinj; dsimp only; rw [albertToTri_add, hD6c, Matrix.smul_mulVec, Matrix.one_mulVec, albertToTri_smul, albertToTri_triToAlbert]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp; ring)

private lemma triToAlbert_decomp (M : TriC) (k : Fin 27) :
    triToAlbert M k = ∑ i : Fin 3, ∑ m : Fin 3,
      (M.1 i m * triToAlbert (Matrix.single i m 1, 0, 0) k +
       M.2.1 i m * triToAlbert (0, Matrix.single i m 1, 0) k +
       M.2.2 i m * triToAlbert (0, 0, Matrix.single i m 1) k) := by
  have hM : M = ∑ i : Fin 3, ∑ m : Fin 3, (M.1 i m • ((Matrix.single i m 1, 0, 0) : TriC) + M.2.1 i m • ((0, Matrix.single i m 1, 0) : TriC) + M.2.2 i m • ((0, 0, Matrix.single i m 1) : TriC)) :=
    Prod.ext (by ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.single, Fin.sum_univ_three])
      (Prod.ext (by ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.single, Fin.sum_univ_three]) (by ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.single, Fin.sum_univ_three]))
  have hsum (s : Finset (Fin 3)) (f : Fin 3 → TriC) : triToAlbert (∑ x ∈ s, f x) = ∑ x ∈ s, triToAlbert (f x) :=
    Finset.induction_on s (by simpa using triToAlbert_smul 0 0) fun a r ha ih => by rw [Finset.sum_insert ha, triToAlbert_add, ih, Finset.sum_insert ha]
  conv_lhs => rw [hM, hsum]
  simp only [hsum, triToAlbert_add, triToAlbert_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma ofFreud56_decomp (p : Freud56) (k : Fin 56) :
    ofFreud56 p k = p.1 * ofFreud56 (1, 0, 0, 0) k +
      (∑ m : Fin 27, p.2.1 m * ofFreud56 (0, Pi.single m 1, 0, 0) k) +
      (∑ m : Fin 27, p.2.2.1 m * ofFreud56 (0, 0, Pi.single m 1, 0) k) +
      p.2.2.2 * ofFreud56 (0, 0, 0, 1) k := by
  have hadd (x y : Freud56) : ofFreud56 (x + y) = ofFreud56 x + ofFreud56 y :=
    freud56_ext (by rw [toFreud56_add, toFreud56_ofFreud56, toFreud56_ofFreud56, toFreud56_ofFreud56]; rfl)
  have hsmul (c : ℂ) (x : Freud56) : ofFreud56 (c • x) = c • ofFreud56 x :=
    freud56_ext (by rw [toFreud56_smul, toFreud56_ofFreud56, toFreud56_ofFreud56]; rfl)
  have hsum (s : Finset (Fin 27)) (f : Fin 27 → Freud56) : ofFreud56 (∑ x ∈ s, f x) = ∑ x ∈ s, ofFreud56 (f x) :=
    Finset.induction_on s (by simpa using hsmul 0 0) fun a r ha ih => by rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  have hs1 (s : Finset (Fin 27)) (x : Vec27C) : (∑ m ∈ s, x m • ((0, Pi.single m 1, 0, 0) : Freud56)) = (0, ∑ m ∈ s, x m • Pi.single m 1, 0, 0) :=
    Finset.induction_on s (by simp; rfl) fun a r ha ih => by rw [Finset.sum_insert ha, ih, Finset.sum_insert ha]; exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  have hs2 (s : Finset (Fin 27)) (x : Vec27C) : (∑ m ∈ s, x m • ((0, 0, Pi.single m 1, 0) : Freud56)) = (0, 0, ∑ m ∈ s, x m • Pi.single m 1, 0) :=
    Finset.induction_on s (by simp; rfl) fun a r ha ih => by rw [Finset.sum_insert ha, ih, Finset.sum_insert ha]; exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  have hv (x : Vec27C) : ∑ m : Fin 27, x m • Pi.single m (1 : ℂ) = x := funext fun _ => by simp [Finset.sum_apply, Pi.single_apply]
  have hp : p = p.1 • (1, 0, 0, 0) + (∑ m : Fin 27, p.2.1 m • ((0, Pi.single m 1, 0, 0) : Freud56)) +
      (∑ m : Fin 27, p.2.2.1 m • ((0, 0, Pi.single m 1, 0) : Freud56)) + p.2.2.2 • (0, 0, 0, 1) := by
    rw [hs1, hs2, hv, hv]; exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  conv_lhs => rw [hp, hadd, hadd, hadd, hsum, hsum]
  simp only [hsmul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **Exact Torus Exponential Identity:** `e7Exp (e7OfCartan ψ) t = e7TorusAngle (t • ψ)`. -/
theorem e7Exp_ofCartan_eq_torus (ψ : Fin 7 → ℝ) (t : ℝ) :
    e7Exp (e7OfCartan ψ) t = e7TorusAngle (t • ψ) := by
  let a := e7CartanA ψ; let b := e7CartanB ψ; let c := e7CartanC ψ; let u := e7AngleToU1 ψ
  have hlin (s : ℝ) : e7AngleToU1 (s • ψ) = s * u ∧ e7CartanA (s • ψ) = s • a ∧ e7CartanB (s • ψ) = s • b ∧ e7CartanC (s • ψ) = s • c := by
    have hE6 : e7AngleToE6 (s • ψ) = s • e7AngleToE6 ψ := funext fun k => by fin_cases k <;> (simp [e7AngleToE6, e7AngleToU1]; ring)
    have hV : e6AngleToV (e7AngleToE6 (s • ψ)) = s • e6AngleToV (e7AngleToE6 ψ) := by rw [hE6]; funext k; fin_cases k <;> (simp [e6AngleToV]; ring)
    refine ⟨by simp [u, e7AngleToU1]; ring,
      funext fun i => by fin_cases i <;> (simp [a, e7CartanA, hV, e6TriA]; ring),
      funext fun i => by fin_cases i <;> (simp [b, e7CartanB, hV, e6TriB, e6TriA]; ring),
      funext fun i => by fin_cases i <;> (simp [c, e7CartanC, hV, e6TriC, e6TriB, e6TriA]; ring)⟩
  have htor_act (s : ℝ) (v : Vec56C) :
      let p := toFreud56 v; let M := albertToTri p.2.1; let N := albertToTri p.2.2.1
      toFreud56 ((e7TorusAngle (s • ψ)).1.1 *ᵥ v) =
        (phaseC (s * (-3 * u)) * p.1,
         triToAlbert (Matrix.of fun i j => phaseC (s * (u + a i - b j)) * M.1 i j,
                      Matrix.of fun i j => phaseC (s * (u + b i - c j)) * M.2.1 i j,
                      Matrix.of fun i j => phaseC (s * (u + c i - a j)) * M.2.2 i j),
         triToAlbert (Matrix.of fun i j => phaseC (s * (-u + b i - a j)) * N.1 i j,
                      Matrix.of fun i j => phaseC (s * (-u + a i - c j)) * N.2.1 i j,
                      Matrix.of fun i j => phaseC (s * (-u + c i - b j)) * N.2.2 i j),
         phaseC (s * (3 * u)) * p.2.2.2) := by
    have hsumA : (s • a) 0 + (s • a) 1 + (s • a) 2 = 0 := by simp [a, e7CartanA]; rw [← mul_add, ← mul_add, e6TriA_sum, mul_zero]
    have hsumB : (s • b) 0 + (s • b) 1 + (s • b) 2 = 0 := by simp [b, e7CartanB]; rw [← mul_add, ← mul_add, e6TriB_sum, mul_zero]
    have hsumC : (s • c) 0 + (s • c) 1 + (s • c) 2 = 0 := by simp [c, e7CartanC]; rw [← mul_add, ← mul_add, e6TriC_sum, mul_zero]
    let tSU : CompactSU 3 × CompactSU 3 × CompactSU 3 := (su3Diag (s • a) hsumA, su3Diag (s • b) hsumB, su3Diag (s • c) hsumC)
    have hT : e7TorusAngle (s • ψ) = u1ToE7 (s * u) * e6ToE7 (su3CubedToE6 tSU) := by
      rw [e7TorusAngle_eq_u1_e6, e6TorusAngle_eq_e6TorusV, e6TorusV_eq_su3Cubed, (hlin s).1]
      refine congrArg (fun x => u1ToE7 (s * u) * e6ToE7 (su3CubedToE6 x)) ?_
      exact Prod.ext (Subtype.ext <| by ext i j; change Matrix.diagonal (fun k => phaseC (e7CartanA (s • ψ) k)) i j = _; rw [(hlin s).2.1]; rfl)
        (Prod.ext (Subtype.ext <| by ext i j; change Matrix.diagonal (fun k => phaseC (e7CartanB (s • ψ) k)) i j = _; rw [(hlin s).2.2.1]; rfl)
          (Subtype.ext <| by ext i j; change Matrix.diagonal (fun k => phaseC (e7CartanC (s • ψ) k)) i j = _; rw [(hlin s).2.2.2]; rfl))
    rw [hT]; change toFreud56 ((u1E7Mat (s * u) * blockFreud56 1 _ _ 1) *ᵥ v) = _
    rw [← Matrix.mulVec_mulVec, u1E7Mat, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec]
    have hE6_act (X : Vec27C) : albertToTri ((su3CubedToE6 tSU).1.1 *ᵥ X) =
        (Matrix.of fun i j => phaseC (s * (a i - b j)) * (albertToTri X).1 i j,
         Matrix.of fun i j => phaseC (s * (b i - c j)) * (albertToTri X).2.1 i j,
         Matrix.of fun i j => phaseC (s * (c i - a j)) * (albertToTri X).2.2 i j) := by
      change albertToTri (triEndMat (su3CubedTri tSU.1 tSU.2.1 tSU.2.2) *ᵥ X) = _
      rw [triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), albertToTri_triToAlbert]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp only [tSU, su3CubedTri, su3Diag, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply, ← phaseC_neg, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]; rw [mul_right_comm, ← phaseC_add]; congr 1; congr 1; ring)
    have hE6c_act (Y : Vec27C) : albertToTri ((CompactE6Group.e6ChargeConj (su3CubedToE6 tSU)).1.1 *ᵥ Y) =
        (Matrix.of fun i j => phaseC (s * (b i - a j)) * (albertToTri Y).1 i j,
         Matrix.of fun i j => phaseC (s * (a i - c j)) * (albertToTri Y).2.1 i j,
         Matrix.of fun i j => phaseC (s * (c i - b j)) * (albertToTri Y).2.2 i j) := by
      have hcc : (CompactE6Group.e6ChargeConj (su3CubedToE6 tSU)).1.1 *ᵥ Y = vecConj ((su3CubedToE6 tSU).1.1 *ᵥ vecConj Y) := by
        funext i; simp only [vecConj, Matrix.mulVec, dotProduct, star_sum, star_mul', star_star]
        exact Finset.sum_congr rfl fun j _ => rfl
      rw [hcc, albertToTri_vecConj, hE6_act, albertToTri_vecConj]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', ← phaseC_neg, star_star]; congr 1; congr 1; ring)
    have hinj (X Y : Vec27C) (h : albertToTri X = albertToTri Y) : X = Y := by
      rw [← triToAlbert_albertToTri X, ← triToAlbert_albertToTri Y, h]
    refine Prod.ext (by simp [show -3 * (s * u) = s * (-3 * u) by ring]) (Prod.ext ?_ (Prod.ext ?_ (by simp [show 3 * (s * u) = s * (3 * u) by ring])))
    · apply hinj; dsimp only; rw [Matrix.smul_mulVec, Matrix.one_mulVec, albertToTri_smul, hE6_act, albertToTri_triToAlbert]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← mul_assoc, ← phaseC_add]; congr 1; congr 1; ring)
    · apply hinj; dsimp only; rw [Matrix.smul_mulVec, Matrix.one_mulVec, albertToTri_smul, hE6c_act, albertToTri_triToAlbert]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← mul_assoc, ← phaseC_add]; congr 1; congr 1; ring)
  have hH_act (v : Vec56C) := e7OfCartan_mulVec_toFreud56 ψ v
  refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => ?_
  let v : Vec56C := Pi.single j 1
  let hTor : ℝ → Vec56C := fun s => (e7TorusAngle (s • ψ)).1.1 *ᵥ v
  have hTorD (s : ℝ) (k : Fin 56) : HasDerivAt (fun r => hTor r k) (((e7OfCartan ψ).1 *ᵥ hTor s) k) s := by
    let M0 := albertToTri (toFreud56 v).2.1
    let N0 := albertToTri (toFreud56 v).2.2.1
    have htriD (f1 f2 f3 : Fin 3 → Fin 3 → ℝ) (A : TriC) (m : Fin 27) :
        HasDerivAt (fun r => triToAlbert (Matrix.of fun i q => phaseC (r * f1 i q) * A.1 i q, Matrix.of fun i q => phaseC (r * f2 i q) * A.2.1 i q, Matrix.of fun i q => phaseC (r * f3 i q) * A.2.2 i q) m)
          (triToAlbert (Matrix.of fun i q => ((f1 i q : ℂ) * Complex.I) * (phaseC (s * f1 i q) * A.1 i q), Matrix.of fun i q => ((f2 i q : ℂ) * Complex.I) * (phaseC (s * f2 i q) * A.2.1 i q), Matrix.of fun i q => ((f3 i q : ℂ) * Complex.I) * (phaseC (s * f3 i q) * A.2.2 i q)) m) s := by
      have hL : (fun r => triToAlbert (Matrix.of fun i q => phaseC (r * f1 i q) * A.1 i q,
          Matrix.of fun i q => phaseC (r * f2 i q) * A.2.1 i q, Matrix.of fun i q => phaseC (r * f3 i q) * A.2.2 i q) m) =
          fun r => ∑ i : Fin 3, ∑ q : Fin 3, (phaseC (r * f1 i q) * A.1 i q * triToAlbert (Matrix.single i q 1, 0, 0) m +
            phaseC (r * f2 i q) * A.2.1 i q * triToAlbert (0, Matrix.single i q 1, 0) m +
            phaseC (r * f3 i q) * A.2.2 i q * triToAlbert (0, 0, Matrix.single i q 1) m) := funext fun r => triToAlbert_decomp _ m
      rw [hL, triToAlbert_decomp]
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun q _ => ?_
      have d1 := ((hasDerivAt_phaseC (f1 i q) s).mul_const (A.1 i q)).mul_const (triToAlbert (Matrix.single i q 1, 0, 0) m)
      have d2 := ((hasDerivAt_phaseC (f2 i q) s).mul_const (A.2.1 i q)).mul_const (triToAlbert (0, Matrix.single i q 1, 0) m)
      have d3 := ((hasDerivAt_phaseC (f3 i q) s).mul_const (A.2.2 i q)).mul_const (triToAlbert (0, 0, Matrix.single i q 1) m)
      simpa [mul_assoc] using (d1.fun_add d2).fun_add d3
    have h1a := ((hasDerivAt_phaseC (-3 * u) s).mul_const (toFreud56 v).1).mul_const (ofFreud56 (1, 0, 0, 0) k)
    have h1b := HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
      (htriD (fun i q => u + a i - b q) (fun i q => u + b i - c q) (fun i q => u + c i - a q) M0 m).mul_const (ofFreud56 (0, Pi.single m 1, 0, 0) k)
    have h1c := HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
      (htriD (fun i q => -u + b i - a q) (fun i q => -u + a i - c q) (fun i q => -u + c i - b q) N0 m).mul_const (ofFreud56 (0, 0, Pi.single m 1, 0) k)
    have h1d := ((hasDerivAt_phaseC (3 * u) s).mul_const (toFreud56 v).2.2.2).mul_const (ofFreud56 (0, 0, 0, 1) k)
    have hfun : (fun r => hTor r k) = fun r =>
        phaseC (r * (-3 * u)) * (toFreud56 v).1 * ofFreud56 (1, 0, 0, 0) k +
        (∑ m : Fin 27, triToAlbert (Matrix.of fun i q => phaseC (r * (u + a i - b q)) * M0.1 i q, Matrix.of fun i q => phaseC (r * (u + b i - c q)) * M0.2.1 i q, Matrix.of fun i q => phaseC (r * (u + c i - a q)) * M0.2.2 i q) m * ofFreud56 (0, Pi.single m 1, 0, 0) k) +
        (∑ m : Fin 27, triToAlbert (Matrix.of fun i q => phaseC (r * (-u + b i - a q)) * N0.1 i q, Matrix.of fun i q => phaseC (r * (-u + a i - c q)) * N0.2.1 i q, Matrix.of fun i q => phaseC (r * (-u + c i - b q)) * N0.2.2 i q) m * ofFreud56 (0, 0, Pi.single m 1, 0) k) +
        phaseC (r * (3 * u)) * (toFreud56 v).2.2.2 * ofFreud56 (0, 0, 0, 1) k := funext fun r => by
      have h := congrFun (congrArg ofFreud56 (htor_act r v)) k
      rw [ofFreud56_toFreud56] at h; dsimp only [hTor]; rw [h, ofFreud56_decomp]
    rw [hfun]
    refine (((h1a.add h1b).add h1c).add h1d).congr_deriv ?_
    have h := congrFun (congrArg ofFreud56 (hH_act (hTor s))) k
    rw [ofFreud56_toFreud56, htor_act s v] at h
    rw [h]; conv_rhs => rw [ofFreud56_decomp]
    simp only [albertToTri_triToAlbert, Matrix.of_apply, mul_assoc]; rfl
  let F : ℝ → Vec56C := fun s => (e7Exp (e7OfCartan ψ) (-s)).1.1 *ᵥ hTor s
  have hF (s : ℝ) (i : Fin 56) : HasDerivAt (fun r => F r i) 0 s := by
    have hA (k : Fin 56) : HasDerivAt (fun r => (e7Exp (e7OfCartan ψ) (-r)).1.1 i k)
        (-((e7Exp (e7OfCartan ψ) (-s)).1.1 * (e7OfCartan ψ).1) i k) s := by
      rw [e7Exp_comm (e7OfCartan ψ) (-s)]; exact hasDerivAt_e7ExpMat_neg_entry (e7OfCartan ψ) i k s
    have hprod := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hA k).fun_mul (hTorD s k)
    refine hprod.congr_deriv ?_
    rw [Finset.sum_add_distrib]; simp only [neg_mul, Finset.sum_neg_distrib]
    change -(((e7Exp (e7OfCartan ψ) (-s)).1.1 * (e7OfCartan ψ).1) *ᵥ hTor s) i +
      ((e7Exp (e7OfCartan ψ) (-s)).1.1 *ᵥ ((e7OfCartan ψ).1 *ᵥ hTor s)) i = 0
    rw [← Matrix.mulVec_mulVec, neg_add_cancel]
  have hc : F t = F 0 := funext fun i => is_const_of_deriv_eq_zero (fun s => (hF s i).differentiableAt) (fun s => (hF s i).deriv) t 0
  have h0 : F 0 = v := by
    simp only [F, neg_zero, e7Exp_zero, hTor, zero_smul]
    have ht0 : e7TorusAngle 0 = 1 := by
      rw [e7TorusAngle_eq_u1_e6, show e7AngleToU1 0 = 0 by simp [e7AngleToU1], u1ToE7_zero, one_mul,
        show e7AngleToE6 0 = 0 by ext i; fin_cases i <;> simp [e7AngleToE6, e7AngleToU1],
        e6TorusAngle_eq_e6TorusV, show e6AngleToV 0 = 0 by ext i; fin_cases i <;> simp [e6AngleToV], e6TorusV_eq_su3Cubed]
      have h1 : su3Diag (e6TriA 0) (e6TriA_sum 0) = 1 ∧ su3Diag (e6TriB 0) (e6TriB_sum 0) = 1 ∧ su3Diag (e6TriC 0) (e6TriC_sum 0) = 1 :=
        ⟨Subtype.ext <| by ext i j; by_cases h : i = j <;> [subst h; simp [su3Diag, h]]; fin_cases i <;> simp [su3Diag, e6TriA, phaseC_zero],
         Subtype.ext <| by ext i j; by_cases h : i = j <;> [subst h; simp [su3Diag, h]]; fin_cases i <;> simp [su3Diag, e6TriB, e6TriA, phaseC_zero],
         Subtype.ext <| by ext i j; by_cases h : i = j <;> [subst h; simp [su3Diag, h]]; fin_cases i <;> simp [su3Diag, e6TriC, e6TriB, e6TriA, phaseC_zero]⟩
      rw [h1.1, h1.2.1, h1.2.2, show (1, 1, 1) = (1 : CompactSU 3 × CompactSU 3 × CompactSU 3) from rfl, map_one, map_one]
    rw [ht0]; simp
  rw [h0] at hc
  have hmul := congrArg (fun w => (e7Exp (e7OfCartan ψ) t).1.1 *ᵥ w) hc
  have hL : (e7Exp (e7OfCartan ψ) t).1.1 *ᵥ F t = hTor t := by
    change (e7Exp (e7OfCartan ψ) t).1.1 *ᵥ ((e7Exp (e7OfCartan ψ) (-t)).1.1 *ᵥ hTor t) = hTor t
    rw [Matrix.mulVec_mulVec, show (e7Exp (e7OfCartan ψ) t).1.1 * (e7Exp (e7OfCartan ψ) (-t)).1.1 = 1 from by
      simpa [e7Exp_zero] using congrArg (fun f : CompactE7 => f.1.1) (e7Exp_add (e7OfCartan ψ) t (-t)).symm, Matrix.one_mulVec]
  rw [hL] at hmul; exact hmul.symm

theorem e7Exp_ofCartan_one (ψ : Fin 7 → ℝ) : e7Exp (e7OfCartan ψ) 1 = e7TorusAngle ψ := by
  simpa using e7Exp_ofCartan_eq_torus ψ 1

/-- **All-`2,903,040` `W(E₇)` Lie-Algebra Realization:** every `w : E7Weyl` is realized on `t₇`
by a concrete element `g : CompactE7`. -/
theorem e7_weyl_realize_cartan (w : E7Weyl) :
    ∃ g : CompactE7, ∀ ψ : Fin 7 → ℝ, e7AdAct g (e7OfCartan ψ) = e7OfCartan (e7WeylAngleAct w ψ) := by
  obtain ⟨g, hg⟩ := compactE7_realizes_all_weyl w
  refine ⟨g, fun ψ => Subtype.ext <| Matrix.ext fun a b => ?_⟩
  have hcur : (fun t : ℝ => (e7Exp (e7AdAct g (e7OfCartan ψ)) t).1.1 a b) =
      fun t : ℝ => (e7Exp (e7OfCartan (e7WeylAngleAct w ψ)) t).1.1 a b := funext fun t => by
    have h1 : e7Exp (e7AdAct g (e7OfCartan ψ)) t = e7Exp (e7OfCartan (e7WeylAngleAct w ψ)) t := by
      rw [← e7Exp_conj g (e7OfCartan ψ) t, e7Exp_ofCartan_eq_torus, e7Exp_ofCartan_eq_torus, hg]
      congr 1; simp [e7WeylAngleAct, Matrix.mulVec_smul]
    exact congrArg (fun f : CompactE7 => f.1.1 a b) h1
  have hd1 := hasDerivAt_e7ExpMat_entry (e7AdAct g (e7OfCartan ψ)) a b 0
  have hd2 := hasDerivAt_e7ExpMat_entry (e7OfCartan (e7WeylAngleAct w ψ)) a b 0
  rw [hcur] at hd1
  simpa [e7Exp_zero] using hd1.unique hd2

end
end EverythingIsALie.CompactLie.E7Lie
