/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.HalfSmash
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.SOEquivariantStructure

/-!
# Kato Intertwining Operator and `SO(N)` Homotopy Lifting for Tangential Structures

Constructs Kato's explicit intertwining operator
`U(P, Q) = (Q P + (1 - Q)(1 - P)) (1 - (P - Q)²)^{-1/2} ∈ SO(N)` for nearby orthogonal projections
`P, Q ∈ Gr_k(ℝ^N)`, proving that every `[SOEquivariantStructure θ]` automatically has homotopy
lifting along `θ.map : θ.B → Gr_k(ℝ^N)` over compact parameter spaces:

1. **Matrix–operator bridge & power series `(1 - X)^{-1/2}`:** `matToCLM`, `clmToMat`,
   `invSqrtCoeff`, elementary convolution identity `∑_{j=0}^m c_j c_{m-j} = 1`, and operator
   series `invSqrtOp` on `‖X‖ ≤ 1/2`.
2. **Kato rotation `katoRot P Q ∈ SO(N)`:** continuous on `{‖P - Q‖ < katoDelta N}`, satisfying
   `katoRot P P = 1` and `katoRot P Q • P = Q`.
3. **Global `SO(N)` homotopy lifting & vertical uniqueness:** `exists_soLift_of_homotopy` on any
   compact space `K` (staying `= 1` where the homotopy is constant),
   `verticalHomotopyBetweenSOLifts` (`B(u, x) = A₂(1, x) A₂(u, x)⁻¹ A₁(u, x)`), and
   `exists_thetaHomotopy_lift` for any `[SOEquivariantStructure θ]`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Matrix-Operator Bridge and Power Series `(1 - X)^{-1/2}` -/

section InvSqrtSeries

/-- Continuous linear endomorphisms of `ℝ^N`. -/
abbrev OpN (N : ℕ) : Type := EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)

/-- Convert an `N × N` matrix to a continuous linear endomorphism of `ℝ^N`. -/
def matToCLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : OpN N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (WithLp.equiv 2 (Fin N → ℝ)).symm (A *ᵥ v)
      map_add' := fun u v => by ext i; change (A *ᵥ (u + v)) i = _; rw [Matrix.mulVec_add]; rfl
      map_smul' := fun c u => by ext i; change (A *ᵥ (c • u)) i = _; rw [Matrix.mulVec_smul]; rfl }

/-- Convert a continuous linear endomorphism of `ℝ^N` to its matrix in the standard basis. -/
def clmToMat {N : ℕ} (T : OpN N) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (T (EuclideanSpace.single j (1 : ℝ))) i

lemma clmToMat_matToCLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : clmToMat (matToCLM A) = A := by
  ext i j; simp [clmToMat, matToCLM]

lemma matToCLM_clmToMat {N : ℕ} (T : OpN N) : matToCLM (clmToMat T) = T := by
  ext v i
  have hv : v = ∑ j : Fin N, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  change ∑ j : Fin N, (T (EuclideanSpace.single j (1 : ℝ))) i * v j =
    (∑ j : Fin N, T (v j • EuclideanSpace.single j (1 : ℝ))) i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

lemma matToCLM_one {N : ℕ} : matToCLM (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by ext v i; simp [matToCLM]
lemma clmToMat_one {N : ℕ} : clmToMat (1 : OpN N) = 1 := by rw [← matToCLM_one, clmToMat_matToCLM]
lemma matToCLM_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) : matToCLM (A * B) = matToCLM A * matToCLM B := by
  ext v i; change ((A * B) *ᵥ v) i = (A *ᵥ (B *ᵥ v)) i; rw [Matrix.mulVec_mulVec]
lemma matToCLM_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) : matToCLM (A + B) = matToCLM A + matToCLM B := by
  ext v i; change ((A + B) *ᵥ v) i = (A *ᵥ v) i + (B *ᵥ v) i; rw [Matrix.add_mulVec]; rfl
lemma adjoint_mul_op {N : ℕ} (S T : OpN N) : (S * T).adjoint = T.adjoint * S.adjoint := ContinuousLinearMap.adjoint_comp S T
lemma smul_mul_op {N : ℕ} (c : ℝ) (S T : OpN N) : (c • S) * T = c • (S * T) := ContinuousLinearMap.smul_comp c S T
lemma mul_smul_op {N : ℕ} (c : ℝ) (S T : OpN N) : S * (c • T) = c • (S * T) := ContinuousLinearMap.comp_smul S c T

lemma matToCLM_transpose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : matToCLM Aᵀ = (matToCLM A).adjoint := by
  apply ContinuousLinearMap.ext; intro v; apply ext_inner_left ℝ; intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matToCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.equiv_symm_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [Matrix.transpose_apply]; ring

lemma clmToMat_mul {N : ℕ} (S T : OpN N) : clmToMat (S * T) = clmToMat S * clmToMat T := by
  rw [← clmToMat_matToCLM (clmToMat S * clmToMat T), matToCLM_mul, matToCLM_clmToMat, matToCLM_clmToMat]
lemma clmToMat_adjoint {N : ℕ} (T : OpN N) : clmToMat T.adjoint = (clmToMat T)ᵀ := by
  rw [← clmToMat_matToCLM (clmToMat T)ᵀ, matToCLM_transpose, matToCLM_clmToMat]
lemma continuous_matToCLM (N : ℕ) : Continuous (matToCLM (N := N)) :=
  (LinearMap.mk { toFun := matToCLM, map_add' := matToCLM_add }
    (fun c A => by ext v i; change ((c • A) *ᵥ v) i = c * (A *ᵥ v) i; simp [Matrix.smul_mulVec])).continuous_of_finiteDimensional
lemma continuous_clmToMat (N : ℕ) : Continuous (clmToMat (N := N)) :=
  continuous_pi fun i => continuous_pi fun j =>
    (EuclideanSpace.proj i).continuous.comp (continuous_id.clm_apply (continuous_const (y := EuclideanSpace.single j (1 : ℝ))))
lemma norm_matToCLM_proj_le_one {k N : ℕ} (P : Grassmannian k N) : ‖matToCLM P.1‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_grProjVec_le P v

/-- Taylor coefficients `c_m = (2m)! / (4^m (m!)²)` of `(1 - t)^{-1/2}`. -/
def invSqrtCoeff : ℕ → ℝ
  | 0 => 1
  | m + 1 => invSqrtCoeff m * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2))
lemma invSqrtCoeff_pos : ∀ m : ℕ, 0 < invSqrtCoeff m
  | 0 => zero_lt_one
  | m + 1 => mul_pos (invSqrtCoeff_pos m) (div_pos (by positivity) (by positivity))
lemma invSqrtCoeff_le_one : ∀ m : ℕ, invSqrtCoeff m ≤ 1
  | 0 => le_rfl
  | m + 1 => (mul_le_mul (invSqrtCoeff_le_one m) ((div_le_one (by positivity)).mpr (by linarith))
      (by positivity) zero_le_one).trans_eq (one_mul 1)
lemma invSqrtCoeff_recurrence (m : ℕ) :
    2 * ((m : ℝ) + 1) * invSqrtCoeff (m + 1) = (2 * (m : ℝ) + 1) * invSqrtCoeff m := by
  simp only [invSqrtCoeff]; have hne : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  rw [show 2 * ((m : ℝ) + 1) = 2 * (m : ℝ) + 2 by ring, mul_comm (2 * (m : ℝ) + 2), mul_assoc, div_mul_cancel₀ _ hne, mul_comm]

/-- Cauchy convolution identity `∑_{j=0}^m c_j c_{m-j} = 1` for `(1 - t)^{-1/2}`. -/
lemma invSqrtCoeff_conv :
    ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), invSqrtCoeff j * invSqrtCoeff (m - j) = 1
  | 0 => by simp [invSqrtCoeff]
  | m + 1 => by
    set d := fun r => ∑ j ∈ Finset.range (r + 1), invSqrtCoeff j * invSqrtCoeff (r - j)
    have hsym : ∀ r : ℕ,
        ∑ j ∈ Finset.range (r + 1), ((r - j : ℕ) : ℝ) * (invSqrtCoeff j * invSqrtCoeff (r - j)) =
        ∑ j ∈ Finset.range (r + 1), (j : ℝ) * (invSqrtCoeff j * invSqrtCoeff (r - j)) := fun r => by
      rw [← Finset.sum_range_reflect (fun j => (j : ℝ) * (invSqrtCoeff j * invSqrtCoeff (r - j))) (r + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show r + 1 - 1 - j = r - j by omega, show r - (r - j) = j by omega,
        mul_comm (invSqrtCoeff (r - j)) (invSqrtCoeff j)]
    have h2r : ∀ r : ℕ,
        2 * ∑ j ∈ Finset.range (r + 1), (j : ℝ) * (invSqrtCoeff j * invSqrtCoeff (r - j)) = (r : ℝ) * d r :=
      fun r => by
        calc 2 * ∑ j ∈ Finset.range (r + 1), (j : ℝ) * (invSqrtCoeff j * invSqrtCoeff (r - j))
            = (∑ j ∈ Finset.range (r + 1), (j : ℝ) * (invSqrtCoeff j * invSqrtCoeff (r - j))) +
              (∑ j ∈ Finset.range (r + 1), ((r - j : ℕ) : ℝ) * (invSqrtCoeff j * invSqrtCoeff (r - j))) := by
                rw [two_mul, hsym r]
          _ = (r : ℝ) * d r := by
                rw [← Finset.sum_add_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j hj => ?_
                have hsub : ((r - j : ℕ) : ℝ) = (r : ℝ) - (j : ℝ) :=
                  Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
                rw [hsub]; ring
    have hstep : 2 * ((m : ℝ) + 1) * d (m + 1) = 2 * ((m : ℝ) + 1) * d m := by
      have hlhs : 2 * ((m : ℝ) + 1) * d (m + 1) =
          4 * ∑ j ∈ Finset.range (m + 2), (j : ℝ) * (invSqrtCoeff j * invSqrtCoeff (m + 1 - j)) := by
        have h := h2r (m + 1); push_cast at h; linarith
      have hshift : 4 * ∑ j ∈ Finset.range (m + 2), (j : ℝ) * (invSqrtCoeff j * invSqrtCoeff (m + 1 - j)) =
          2 * ∑ k ∈ Finset.range (m + 1), (2 * (k : ℝ) + 1) * (invSqrtCoeff k * invSqrtCoeff (m - k)) := by
        rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show m + 1 - (k + 1) = m - k by omega, Nat.cast_add, Nat.cast_one]
        have hrec := invSqrtCoeff_recurrence k
        calc 4 * (((k : ℝ) + 1) * (invSqrtCoeff (k + 1) * invSqrtCoeff (m - k)))
            = 2 * ((2 * ((k : ℝ) + 1) * invSqrtCoeff (k + 1)) * invSqrtCoeff (m - k)) := by ring
          _ = 2 * (((2 * (k : ℝ) + 1) * invSqrtCoeff k) * invSqrtCoeff (m - k)) := by rw [hrec]
          _ = 2 * ((2 * (k : ℝ) + 1) * (invSqrtCoeff k * invSqrtCoeff (m - k))) := by ring
      have hrhs : ∑ k ∈ Finset.range (m + 1), (2 * (k : ℝ) + 1) * (invSqrtCoeff k * invSqrtCoeff (m - k)) =
          ((m : ℝ) + 1) * d m := by
        have hsplit : ∑ k ∈ Finset.range (m + 1), (2 * (k : ℝ) + 1) * (invSqrtCoeff k * invSqrtCoeff (m - k)) =
            2 * (∑ k ∈ Finset.range (m + 1), (k : ℝ) * (invSqrtCoeff k * invSqrtCoeff (m - k))) + d m := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hsplit, h2r m]; ring
      rw [hlhs, hshift, hrhs]; ring
    exact (mul_left_cancel₀ (by positivity : (2 * ((m : ℝ) + 1)) ≠ 0) hstep).trans (invSqrtCoeff_conv m)

def invSqrtOp {N : ℕ} (X : OpN N) : OpN N := ∑' m : ℕ, invSqrtCoeff m • X ^ m
lemma norm_pow_le_half {N : ℕ} {X : OpN N} (hX : ‖X‖ ≤ 1 / 2) : ∀ m : ℕ, ‖X ^ m‖ ≤ (1 / 2 : ℝ) ^ m
  | 0 => by rw [pow_zero, pow_zero]; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  | m + 1 => by rw [pow_succ, pow_succ]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_pow_le_half hX m) hX (norm_nonneg _) (by positivity))
lemma summable_invSqrtTerm {N : ℕ} {X : OpN N} (hX : ‖X‖ ≤ 1 / 2) : Summable (fun m : ℕ => ‖invSqrtCoeff m • X ^ m‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (invSqrtCoeff_pos m)]; exact (mul_le_of_le_one_left (norm_nonneg _) (invSqrtCoeff_le_one m)).trans (norm_pow_le_half hX m))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
lemma invSqrtOp_zero {N : ℕ} : invSqrtOp (0 : OpN N) = 1 := by
  unfold invSqrtOp; rw [tsum_eq_single 0 fun m hm => by change invSqrtCoeff m • (0 : OpN N) ^ m = 0; rw [zero_pow hm]; ext v; simp]; simp [invSqrtCoeff]

lemma invSqrtOp_sq_mul {N : ℕ} {X : OpN N} (hX : ‖X‖ ≤ 1 / 2) :
    (1 - X) * (invSqrtOp X * invSqrtOp X) = 1 := by
  have hs := summable_invSqrtTerm hX
  have hgeom : Summable (fun m : ℕ => X ^ m) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (norm_pow_le_half hX)
  have hsq : invSqrtOp X * invSqrtOp X = ∑' m : ℕ, X ^ m := by
    change (∑' m, invSqrtCoeff m • X ^ m) * (∑' m, invSqrtCoeff m • X ^ m) = _
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
    refine tsum_congr fun m => ?_
    calc ∑ p ∈ Finset.antidiagonal m, (invSqrtCoeff p.1 • X ^ p.1) * (invSqrtCoeff p.2 • X ^ p.2)
        = ∑ p ∈ Finset.antidiagonal m, (invSqrtCoeff p.1 * invSqrtCoeff p.2) • X ^ m :=
          Finset.sum_congr rfl fun p hp => by
            rw [smul_mul_op, mul_smul_op, smul_smul, ← pow_add, Finset.mem_antidiagonal.mp hp]
      _ = (∑ p ∈ Finset.antidiagonal m, invSqrtCoeff p.1 * invSqrtCoeff p.2) • X ^ m := by
          rw [← Finset.sum_smul]
      _ = X ^ m := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => invSqrtCoeff i * invSqrtCoeff j),
            invSqrtCoeff_conv m, one_smul]
  rw [hsq, sub_mul, one_mul, ← (hgeom.hasSum.mul_left X).tsum_eq]
  have hsplit : (∑' m : ℕ, X ^ m) = 1 + ∑' m : ℕ, X ^ (m + 1) := by
    simpa [pow_zero] using hgeom.tsum_eq_zero_add
  have hshift : (∑' m : ℕ, X * X ^ m) = ∑' m : ℕ, X ^ (m + 1) :=
    tsum_congr fun m => (pow_succ' X m).symm
  rw [hshift, hsplit, add_sub_cancel_right]

lemma invSqrtOp_comm {N : ℕ} {X P : OpN N} (hX : ‖X‖ ≤ 1 / 2) (hcomm : X * P = P * X) :
    invSqrtOp X * P = P * invSqrtOp X := by
  have hs : Summable (fun m : ℕ => invSqrtCoeff m • X ^ m) := (summable_invSqrtTerm hX).of_norm
  have hpow : ∀ m : ℕ, X ^ m * P = P * X ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, hcomm, ← mul_assoc, ih, mul_assoc]
  change (∑' m, invSqrtCoeff m • X ^ m) * P = P * (∑' m, invSqrtCoeff m • X ^ m)
  rw [← (hs.hasSum.mul_right P).tsum_eq, ← (hs.hasSum.mul_left P).tsum_eq]
  exact tsum_congr fun m => by rw [smul_mul_op, mul_smul_op, hpow m]

lemma invSqrtOp_adjoint {N : ℕ} {X : OpN N} (hX : ‖X‖ ≤ 1 / 2) (hadj : X.adjoint = X) :
    (invSqrtOp X).adjoint = invSqrtOp X := by
  have hs : Summable (fun m : ℕ => invSqrtCoeff m • X ^ m) := (summable_invSqrtTerm hX).of_norm
  have hpow : ∀ m : ℕ, (X ^ m).adjoint = X ^ m := fun m => by
    induction m with
    | zero => exact ContinuousLinearMap.adjoint_one
    | succ m ih => rw [pow_succ, adjoint_mul_op, hadj, ih, ← pow_succ', pow_succ]
  have hmap := (hs.hasSum.map (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearMap.toAddMonoidHom
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toContinuousLinearEquiv.continuous).tsum_eq
  exact hmap.symm.trans (tsum_congr fun m => by simp [hpow m])

lemma continuousOn_invSqrtOp (N : ℕ) :
    ContinuousOn (invSqrtOp (N := N)) {X : OpN N | ‖X‖ ≤ 1 / 2} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_tsum (u := fun m => (1 / 2 : ℝ) ^ m)
    (fun m => (continuous_const (y := invSqrtCoeff m)).smul (continuous_subtype_val.pow m))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun m ⟨X, hX⟩ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (invSqrtCoeff_pos m)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (invSqrtCoeff_le_one m)).trans (norm_pow_le_half hX m)

lemma norm_invSqrtOp_sub_one_le {N : ℕ} {X : OpN N} (hX : ‖X‖ ≤ 1 / 2) :
    ‖invSqrtOp X - 1‖ ≤ 2 * ‖X‖ := by
  have hs := summable_invSqrtTerm hX
  have hsub : invSqrtOp X - 1 = ∑' m : ℕ, invSqrtCoeff (m + 1) • X ^ (m + 1) := by
    have hsplit : invSqrtOp X = 1 + ∑' m : ℕ, invSqrtCoeff (m + 1) • X ^ (m + 1) := by
      simpa [invSqrtOp, invSqrtCoeff, pow_zero] using hs.of_norm.tsum_eq_zero_add
    rw [hsplit, add_sub_cancel_left]
  rw [hsub]
  have hbd : ∀ m : ℕ, ‖invSqrtCoeff (m + 1) • X ^ (m + 1)‖ ≤ ‖X‖ * (1 / 2 : ℝ) ^ m := fun m => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (invSqrtCoeff_pos (m + 1)), pow_succ']
    calc invSqrtCoeff (m + 1) * ‖X * X ^ m‖
        ≤ 1 * (‖X‖ * ‖X ^ m‖) := mul_le_mul (invSqrtCoeff_le_one _)
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ ‖X‖ * (1 / 2 : ℝ) ^ m := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left (norm_pow_le_half hX m) (norm_nonneg _)
  have hsum_bd : Summable (fun m : ℕ => ‖X‖ * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ‖X‖
  calc ‖∑' m : ℕ, invSqrtCoeff (m + 1) • X ^ (m + 1)‖
      ≤ ∑' m : ℕ, ‖invSqrtCoeff (m + 1) • X ^ (m + 1)‖ :=
        norm_tsum_le_tsum_norm (hs.comp_injective Nat.succ_injective)
    _ ≤ ∑' m : ℕ, ‖X‖ * (1 / 2 : ℝ) ^ m :=
        Summable.tsum_le_tsum hbd (hs.comp_injective Nat.succ_injective) hsum_bd
    _ = 2 * ‖X‖ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

end InvSqrtSeries

/-! ### 2. Kato Intertwining Operator `katoRot P Q ∈ SO(N)` -/

section KatoRotation

private lemma exists_det_pos_radius (N : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ T : OpN N, ‖T - 1‖ < η → 0 < (clmToMat T).det := by
  have hcont : Continuous (fun T : OpN N => (clmToMat T).det) :=
    (continuous_clmToMat N).matrix_det
  have h1 : (clmToMat (1 : OpN N)).det = 1 := by rw [clmToMat_one, Matrix.det_one]
  obtain ⟨η, hη, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hcont.continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (show (0 : ℝ) < (clmToMat (1 : OpN N)).det by rw [h1]; exact zero_lt_one)))
  exact ⟨η, hη, fun T hT => hball (by simpa [Metric.mem_ball, dist_eq_norm] using hT)⟩

/-- Uniform proximity radius `δ_kato N ∈ (0, 1/4]` for Kato's `SO(N)` intertwining operator. -/
def katoDelta (N : ℕ) : ℝ := min (1 / 4) ((exists_det_pos_radius N).choose / 8)
lemma katoDelta_pos (N : ℕ) : 0 < katoDelta N := lt_min (by norm_num) (by linarith [(exists_det_pos_radius N).choose_spec.1])
lemma katoDelta_le_quarter (N : ℕ) : katoDelta N ≤ 1 / 4 := min_le_left _ _
def katoOp {k N : ℕ} (P Q : Grassmannian k N) : OpN N :=
  let p := matToCLM P.1; let q := matToCLM Q.1
  (q * p + (1 - q) * (1 - p)) * invSqrtOp ((p - q) ^ 2)
lemma katoOp_self {k N : ℕ} (P : Grassmannian k N) : katoOp P P = 1 := by
  have hp2 : matToCLM P.1 * matToCLM P.1 = matToCLM P.1 := by rw [← matToCLM_mul, P.2.2.1]
  simp only [katoOp, sub_self, zero_pow two_ne_zero, invSqrtOp_zero, mul_one, mul_sub, sub_mul, one_mul, hp2]; abel

lemma katoOp_mem_SO {k N : ℕ} {P Q : Grassmannian k N}
    (hclose : ‖matToCLM P.1 - matToCLM Q.1‖ < katoDelta N) :
    clmToMat (katoOp P Q) ∈ Matrix.specialOrthogonalGroup (Fin N) ℝ := by
  set p := matToCLM P.1; set q := matToCLM Q.1
  set W := q * p + (1 - q) * (1 - p); set X := (p - q) ^ 2; set S := invSqrtOp X
  have hp2 : p * p = p := by rw [← matToCLM_mul, P.2.2.1]
  have hq2 : q * q = q := by rw [← matToCLM_mul, Q.2.2.1]
  have hpadj : p.adjoint = p := by rw [← matToCLM_transpose, P.2.1]
  have hqadj : q.adjoint = q := by rw [← matToCLM_transpose, Q.2.1]
  have hδ : ‖p - q‖ < 1 / 4 := hclose.trans_le (katoDelta_le_quarter N)
  have hX_norm : ‖X‖ ≤ ‖p - q‖ ^ 2 := by
    change ‖(p - q) ^ 2‖ ≤ ‖p - q‖ ^ 2; rw [sq, sq]; exact ContinuousLinearMap.opNorm_comp_le _ _
  have hX_half : ‖X‖ ≤ 1 / 2 := hX_norm.trans (by nlinarith [norm_nonneg (p - q)])
  have hW_adj : W.adjoint = p * q + (1 - p) * (1 - q) := by
    simp only [W, map_add, adjoint_mul_op, map_sub, ContinuousLinearMap.adjoint_one, hpadj, hqadj]
  have hWtW : W.adjoint * W = 1 - X := by
    rw [hW_adj]; dsimp only [W, X]; rw [sq]
    simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, hp2, hq2,
      show q * (q * p) = q * p from by rw [← mul_assoc, hq2]]
    abel
  have hX_adj : X.adjoint = X := by
    dsimp only [X]; rw [sq, adjoint_mul_op, map_sub, hpadj, hqadj]
  have hS_adj : S.adjoint = S := invSqrtOp_adjoint hX_half hX_adj
  have hS_comm : S * (1 - X) = (1 - X) * S :=
    invSqrtOp_comm hX_half (by simp only [mul_sub, sub_mul, one_mul, mul_one])
  have hUtU : (katoOp P Q).adjoint * katoOp P Q = 1 := by
    change (W * S).adjoint * (W * S) = 1
    rw [adjoint_mul_op, hS_adj, mul_assoc, ← mul_assoc W.adjoint W S, hWtW,
      ← mul_assoc S (1 - X) S, hS_comm, mul_assoc, invSqrtOp_sq_mul hX_half]
  have horth : clmToMat (katoOp P Q) ∈ Matrix.orthogonalGroup (Fin N) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mpr (by
      rw [← clmToMat_adjoint, ← clmToMat_mul, hUtU, clmToMat_one])
  refine ⟨horth, ?_⟩
  have hW_sub : W - 1 = ((2 : ℝ) • q - 1) * (p - q) := by
    dsimp only [W]
    simp only [mul_sub, sub_mul, one_mul, mul_one, smul_mul_op, hq2]
    rw [show (2 : ℝ) • (q * p) = q * p + q * p from by ext v i; simp; ring,
      show (2 : ℝ) • q = q + q from by ext v i; simp; ring]; abel
  have h2q1 : ‖(2 : ℝ) • q - 1‖ ≤ 3 := by
    calc ‖(2 : ℝ) • q - 1‖ ≤ ‖(2 : ℝ) • q‖ + ‖(1 : OpN N)‖ := norm_sub_le _ _
      _ ≤ 2 * 1 + 1 := add_le_add (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left (norm_matToCLM_proj_le_one Q) (by norm_num))
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp)
      _ = 3 := by norm_num
  have hW_dist : ‖W - 1‖ ≤ 3 * ‖p - q‖ := by
    rw [hW_sub]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right h2q1 (norm_nonneg _))
  have hS_dist : ‖S - 1‖ ≤ 2 * ‖p - q‖ ^ 2 :=
    (norm_invSqrtOp_sub_one_le hX_half).trans (mul_le_mul_of_nonneg_left hX_norm (by norm_num))
  have hS_norm : ‖S‖ ≤ 1 + 2 * ‖p - q‖ ^ 2 := by
    have h1 := norm_add_le (S - 1) (1 : OpN N); rw [sub_add_cancel] at h1
    have h1le : ‖(1 : OpN N)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    linarith
  have hU_dist : ‖katoOp P Q - 1‖ < (exists_det_pos_radius N).choose := by
    have hdecomp : katoOp P Q - 1 = (W - 1) * S + (S - 1) := by
      change W * S - 1 = (W - 1) * S + (S - 1); rw [sub_mul, one_mul]; abel
    rw [hdecomp]
    have h1 : ‖(W - 1) * S‖ ≤ (3 * ‖p - q‖) * (1 + 2 * ‖p - q‖ ^ 2) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hW_dist hS_norm (norm_nonneg _) (by positivity))
    have hlt8 : ‖p - q‖ < (exists_det_pos_radius N).choose / 8 := hclose.trans_le (min_le_right _ _)
    have hle : ‖(W - 1) * S + (S - 1)‖ ≤ (3 * ‖p - q‖) * (1 + 2 * ‖p - q‖ ^ 2) + 2 * ‖p - q‖ ^ 2 :=
      (norm_add_le _ _).trans (add_le_add h1 hS_dist)
    have hsq : ‖p - q‖ ^ 2 ≤ (1 / 4) * ‖p - q‖ := by nlinarith [norm_nonneg (p - q), hδ]
    nlinarith [norm_nonneg (p - q), hδ, hsq]
  have hdet_pos : 0 < (clmToMat (katoOp P Q)).det := (exists_det_pos_radius N).choose_spec.2 _ hU_dist
  have hdet_sq : ((clmToMat (katoOp P Q)).det) ^ 2 = 1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp horth)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; linarith [sq (clmToMat (katoOp P Q)).det]
  rcases sq_eq_one_iff.mp hdet_sq with h1 | hneg
  · exact h1
  · linarith

lemma katoOp_intertwine {k N : ℕ} {P Q : Grassmannian k N}
    (hclose : ‖matToCLM P.1 - matToCLM Q.1‖ < katoDelta N) :
    katoOp P Q * matToCLM P.1 = matToCLM Q.1 * katoOp P Q := by
  set p := matToCLM P.1; set q := matToCLM Q.1
  have hp2 : p * p = p := by rw [← matToCLM_mul, P.2.2.1]
  have hq2 : q * q = q := by rw [← matToCLM_mul, Q.2.2.1]
  have hX_half : ‖(p - q) ^ 2‖ ≤ 1 / 2 := by
    have h1 : ‖(p - q) ^ 2‖ ≤ ‖p - q‖ ^ 2 := by rw [sq, sq]; exact ContinuousLinearMap.opNorm_comp_le _ _
    have hδ : ‖p - q‖ < 1 / 4 := hclose.trans_le (katoDelta_le_quarter N)
    nlinarith [norm_nonneg (p - q)]
  have hXp : (p - q) ^ 2 * p = p * (p - q) ^ 2 := by
    rw [sq]; simp only [mul_sub, sub_mul, mul_assoc, hp2, hq2,
      show p * (p * q) = p * q from by rw [← mul_assoc, hp2]]; abel
  have hSp : invSqrtOp ((p - q) ^ 2) * p = p * invSqrtOp ((p - q) ^ 2) :=
    invSqrtOp_comm hX_half hXp
  have hWp : (q * p + (1 - q) * (1 - p)) * p = q * (q * p + (1 - q) * (1 - p)) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, hp2, hq2,
      show q * (q * p) = q * p from by rw [← mul_assoc, hq2]]
    abel
  dsimp only [katoOp]
  rw [mul_assoc, hSp, ← mul_assoc, hWp, mul_assoc]

/-- Kato's explicit intertwining rotation `katoRot P Q ∈ SO(N)`, defined on `{‖P - Q‖ < katoDelta N}`
and equal to `1` outside. -/
def katoRot {k N : ℕ} (P Q : Grassmannian k N) : Matrix.specialOrthogonalGroup (Fin N) ℝ :=
  if h : ‖matToCLM P.1 - matToCLM Q.1‖ < katoDelta N then
    ⟨clmToMat (katoOp P Q), katoOp_mem_SO h⟩
  else 1

lemma katoRot_self {k N : ℕ} (P : Grassmannian k N) : katoRot P P = 1 := by
  apply Subtype.ext
  change (if h : ‖matToCLM P.1 - matToCLM P.1‖ < katoDelta N then
    ⟨clmToMat (katoOp P P), katoOp_mem_SO h⟩ else (1 : Matrix.specialOrthogonalGroup (Fin N) ℝ)).1 = 1
  rw [dif_pos (by simp [katoDelta_pos N])]
  exact (congrArg clmToMat (katoOp_self P)).trans clmToMat_one

lemma katoRot_smul {k N : ℕ} {P Q : Grassmannian k N}
    (hclose : ‖matToCLM P.1 - matToCLM Q.1‖ < katoDelta N) :
    katoRot P Q • P = Q := by
  have hU : (katoRot P Q).1 = clmToMat (katoOp P Q) := by unfold katoRot; rw [dif_pos hclose]
  have horth : clmToMat (katoOp P Q) * (clmToMat (katoOp P Q))ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp (katoOp_mem_SO hclose).1
  apply Subtype.ext; change (katoRot P Q).1 * P.1 * (katoRot P Q).1ᵀ = Q.1
  rw [hU]
  have hint : clmToMat (katoOp P Q) * P.1 = Q.1 * clmToMat (katoOp P Q) := by
    rw [← clmToMat_matToCLM P.1, ← clmToMat_matToCLM Q.1, ← clmToMat_mul, ← clmToMat_mul,
      katoOp_intertwine hclose]
  rw [hint, Matrix.mul_assoc, horth, Matrix.mul_one]

lemma continuousOn_katoRot (k N : ℕ) :
    ContinuousOn (fun pq : Grassmannian k N × Grassmannian k N => katoRot pq.1 pq.2)
      {pq | ‖matToCLM pq.1.1 - matToCLM pq.2.1‖ < katoDelta N} := by
  have hp_c : Continuous (fun pq : Grassmannian k N × Grassmannian k N => matToCLM pq.1.1) :=
    (continuous_matToCLM N).comp (continuous_grassmannian_val.comp continuous_fst)
  have hq_c : Continuous (fun pq : Grassmannian k N × Grassmannian k N => matToCLM pq.2.1) :=
    (continuous_matToCLM N).comp (continuous_grassmannian_val.comp continuous_snd)
  have hW_c : Continuous (fun pq : Grassmannian k N × Grassmannian k N =>
      matToCLM pq.2.1 * matToCLM pq.1.1 + (1 - matToCLM pq.2.1) * (1 - matToCLM pq.1.1)) :=
    (hq_c.mul hp_c).add ((continuous_const.sub hq_c).mul (continuous_const.sub hp_c))
  have hX_c : Continuous (fun pq : Grassmannian k N × Grassmannian k N => (matToCLM pq.1.1 - matToCLM pq.2.1) ^ 2) :=
    (hp_c.sub hq_c).pow 2
  have hS_c : ContinuousOn (fun pq : Grassmannian k N × Grassmannian k N =>
      invSqrtOp ((matToCLM pq.1.1 - matToCLM pq.2.1) ^ 2))
      {pq | ‖matToCLM pq.1.1 - matToCLM pq.2.1‖ < katoDelta N} :=
    (continuousOn_invSqrtOp N).comp hX_c.continuousOn fun pq hpq => by
      have h1 : ‖(matToCLM pq.1.1 - matToCLM pq.2.1) ^ 2‖ ≤ ‖matToCLM pq.1.1 - matToCLM pq.2.1‖ ^ 2 := by
        rw [sq, sq]; exact ContinuousLinearMap.opNorm_comp_le _ _
      have h2 : ‖matToCLM pq.1.1 - matToCLM pq.2.1‖ < 1 / 4 := hpq.trans_le (katoDelta_le_quarter N)
      change ‖(matToCLM pq.1.1 - matToCLM pq.2.1) ^ 2‖ ≤ 1 / 2
      nlinarith [norm_nonneg (matToCLM pq.1.1 - matToCLM pq.2.1)]
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_clmToMat N).comp_continuousOn (hW_c.continuousOn.mul hS_c) |>
    continuousOn_iff_continuous_domRestrict.mp).congr fun pq => by
      have hpq : ‖matToCLM pq.1.1.1 - matToCLM pq.1.2.1‖ < katoDelta N := pq.2
      change clmToMat (katoOp pq.1.1 pq.1.2) = (katoRot pq.1.1 pq.1.2).1
      unfold katoRot; rw [dif_pos hpq]

end KatoRotation

/-! ### 3. Global `SO(N)` Homotopy Lifting and Vertical Homotopy Uniqueness -/

section GlobalHomotopyLift

private lemma exists_uniform_mesh {k N : ℕ} {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (P : C(unitInterval × K, Grassmannian k N)) :
    ∃ m : ℕ, 0 < m ∧ ∀ (s t : unitInterval) (x : K), |(s : ℝ) - (t : ℝ)| ≤ 1 / (m : ℝ) →
      ‖matToCLM (P (s, x)).1 - matToCLM (P (t, x)).1‖ < katoDelta N := by
  let f : unitInterval × K → OpN N := fun p => matToCLM (P p).1
  have hf : Continuous f := (continuous_matToCLM N).comp (continuous_grassmannian_val.comp P.continuous)
  have hloc : ∀ (t₀ : unitInterval) (x₀ : K), ∃ (r : ℝ) (U : Set K),
      0 < r ∧ IsOpen U ∧ x₀ ∈ U ∧
      ∀ (s : unitInterval) (x : K), |(s : ℝ) - (t₀ : ℝ)| < r → x ∈ U → ‖f (s, x) - f (t₀, x₀)‖ < katoDelta N / 2 :=
    fun t₀ x₀ => by
      obtain ⟨V, W, hV, hW, htV, hxW, hsub⟩ := isOpen_prod_iff.mp
        ((Metric.isOpen_ball (x := f (t₀, x₀)) (ε := katoDelta N / 2)).preimage hf)
        t₀ x₀ (Metric.mem_ball_self (half_pos (katoDelta_pos N)))
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV t₀ htV
      exact ⟨r, W, hr, hW, hxW, fun s x hs hx => by
        simpa [Metric.mem_ball, dist_eq_norm] using
          hsub ⟨hball (by simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hs), hx⟩⟩
  choose r_p U_p hr_p hU_p hxU_p hosc using hloc
  obtain ⟨S, hS⟩ := (isCompact_univ : IsCompact (Set.univ : Set (unitInterval × K))).elim_finite_subcover
    (fun p : unitInterval × K => Metric.ball p.1 (r_p p.1 p.2 / 2) ×ˢ U_p p.1 p.2)
    (fun p => Metric.isOpen_ball.prod (hU_p p.1 p.2))
    (fun p _ => mem_iUnion.mpr ⟨p, Metric.mem_ball_self (half_pos (hr_p p.1 p.2)), hxU_p p.1 p.2⟩)
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨1, zero_lt_one, fun s _ x _ => (by simpa using hS (mem_univ (s, x)) : False).elim⟩
  · let r₀ : ℝ := S.inf' hSne fun p => r_p p.1 p.2 / 2
    have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff hSne).mpr fun p _ => half_pos (hr_p p.1 p.2)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr₀
    refine ⟨m + 1, Nat.succ_pos m, fun s t x hst => ?_⟩
    obtain ⟨p, hpS, hsp, hxp⟩ := mem_iUnion₂.mp (hS (mem_univ (s, x)))
    have hrp : r₀ ≤ r_p p.1 p.2 / 2 := Finset.inf'_le (fun q : unitInterval × K => r_p q.1 q.2 / 2) hpS
    have hsp' : |(s : ℝ) - (p.1 : ℝ)| < r_p p.1 p.2 / 2 := by
      simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hsp
    have htp' : |(t : ℝ) - (p.1 : ℝ)| < r_p p.1 p.2 := by
      have h1 : |(t : ℝ) - (p.1 : ℝ)| ≤ |(t : ℝ) - (s : ℝ)| + |(s : ℝ) - (p.1 : ℝ)| := abs_sub_le _ _ _
      rw [abs_sub_comm (t : ℝ) (s : ℝ)] at h1
      have h2 : 1 / ((m + 1 : ℕ) : ℝ) < r₀ := by simpa [Nat.cast_add, Nat.cast_one] using hm
      linarith
    have h1 := hosc p.1 p.2 s x (by linarith [hr_p p.1 p.2]) hxp
    have h2 := hosc p.1 p.2 t x htp' hxp
    have htri := norm_sub_le (f (s, x) - f (p.1, p.2)) (f (t, x) - f (p.1, p.2))
    simp only [sub_sub_sub_cancel_right] at htri
    linarith

/-- **Global `SO(N)` homotopy lifting over any compact space `K`:**
any continuous homotopy `P : I × K → Gr_k(ℝ^N)` lifts to a continuous `A : I × K → SO(N)` with
`A(0, x) = 1`, `A(t, x) • P(0, x) = P(t, x)`, and `A(t, x) = 1` wherever `t ↦ P(t, x)` is constant. -/
theorem exists_soLift_of_homotopy {k N : ℕ} {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (P : C(unitInterval × K, Grassmannian k N)) :
    ∃ A : C(unitInterval × K, Matrix.specialOrthogonalGroup (Fin N) ℝ),
      (∀ x, A (0, x) = 1) ∧
      (∀ t x, A (t, x) • P (0, x) = P (t, x)) ∧
      (∀ x, (∀ t, P (t, x) = P (0, x)) → ∀ t, A (t, x) = 1) := by
  obtain ⟨m, hm, hmesh⟩ := exists_uniform_mesh P
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let clampJ : ℕ → unitInterval → unitInterval := fun j t =>
    ⟨min (t : ℝ) ((j : ℝ) / (m : ℝ)), le_min t.2.1 (by positivity), (min_le_left _ _).trans t.2.2⟩
  have hclamp_cont : ∀ j, Continuous (clampJ j) := fun j =>
    (continuous_subtype_val.min continuous_const).subtype_mk _
  have hstep : ∀ j : ℕ, ∃ A : C(unitInterval × K, Matrix.specialOrthogonalGroup (Fin N) ℝ),
      (∀ x, A (0, x) = 1) ∧
      (∀ t x, A (t, x) • P (0, x) = P (clampJ j t, x)) ∧
      (∀ x, (∀ t, P (t, x) = P (0, x)) → ∀ t, A (t, x) = 1) := by
    intro j; induction j with
    | zero =>
      refine ⟨ContinuousMap.const _ 1, fun _ => rfl, fun t x => ?_, fun _ _ _ => rfl⟩
      have h0 : clampJ 0 t = 0 := Subtype.ext (by simp [clampJ, min_eq_right t.2.1])
      change (1 : Matrix.specialOrthogonalGroup (Fin N) ℝ) • P (0, x) = P (clampJ 0 t, x)
      rw [h0, one_smul]
    | succ j ih =>
      obtain ⟨Aj, hAj0, hAj_act, hAj_const⟩ := ih
      let g : unitInterval × K → Grassmannian k N × Grassmannian k N :=
        fun p => (P (clampJ j p.1, p.2), P (clampJ (j + 1) p.1, p.2))
      have hg_cont : Continuous g :=
        (P.continuous.comp ((hclamp_cont j).comp continuous_fst |>.prodMk continuous_snd)).prodMk
          (P.continuous.comp ((hclamp_cont (j + 1)).comp continuous_fst |>.prodMk continuous_snd))
      have hg_close : ∀ p : unitInterval × K, ‖matToCLM (g p).1.1 - matToCLM (g p).2.1‖ < katoDelta N :=
        fun ⟨t, x⟩ => hmesh (clampJ j t) (clampJ (j + 1) t) x <| by
          have hle : (clampJ j t : ℝ) ≤ (clampJ (j + 1) t : ℝ) :=
            min_le_min_left (t : ℝ) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hm_pos.le)
          rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          have h1 : (clampJ (j + 1) t : ℝ) ≤ (clampJ j t : ℝ) + 1 / (m : ℝ) := by
            dsimp only [clampJ]
            rcases le_total (t : ℝ) ((j : ℝ) / (m : ℝ)) with ht | ht
            · rw [min_eq_left ht, min_eq_left (ht.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hm_pos.le))]
              linarith [one_div_pos.mpr hm_pos]
            · rw [min_eq_right ht]
              exact (min_le_right _ _).trans_eq (by push_cast; rw [add_div])
          linarith
      have hstep_cont : Continuous (fun p : unitInterval × K => katoRot (g p).1 (g p).2) :=
        (continuousOn_katoRot k N).comp_continuous hg_cont hg_close
      refine ⟨⟨fun p => katoRot (g p).1 (g p).2 * Aj p, hstep_cont.mul Aj.continuous⟩,
        fun x => ?_, fun t x => ?_, fun x hconst t => ?_⟩
      · change katoRot (P (clampJ j 0, x)) (P (clampJ (j + 1) 0, x)) * Aj (0, x) = 1
        have h0j : clampJ j 0 = 0 := Subtype.ext (by simp [clampJ]; positivity)
        have h0s : clampJ (j + 1) 0 = 0 := Subtype.ext (by simp [clampJ]; positivity)
        rw [h0j, h0s, katoRot_self, hAj0 x, mul_one]
      · change (katoRot (g (t, x)).1 (g (t, x)).2 * Aj (t, x)) • P (0, x) = _
        rw [mul_smul, hAj_act t x]; exact katoRot_smul (hg_close (t, x))
      · change katoRot (P (clampJ j t, x)) (P (clampJ (j + 1) t, x)) * Aj (t, x) = 1
        rw [hconst (clampJ j t), hconst (clampJ (j + 1) t), katoRot_self, hAj_const x hconst t, mul_one]
  obtain ⟨Am, hAm0, hAm_act, hAm_const⟩ := hstep m
  refine ⟨Am, hAm0, fun t x => ?_, hAm_const⟩
  have hcm : clampJ m t = t := Subtype.ext (by
    change min (t : ℝ) ((m : ℝ) / (m : ℝ)) = (t : ℝ)
    rw [div_self hm_pos.ne', min_eq_left t.2.2])
  rw [hAm_act t x, hcm]

/-- **Vertical homotopy uniqueness of `SO(N)`-lifts:** any two continuous `SO(N)`-lifts `A₁, A₂`
of the same Grassmannian homotopy `P : I × K → Gr_k(ℝ^N)` have vertically homotopic endpoints over
`P(1, x)` via `B(u, x) = A₂(1, x) * A₂(u, x)⁻¹ * A₁(u, x)`. -/
def verticalHomotopyBetweenSOLifts {k N : ℕ} {K : Type*} [TopologicalSpace K]
    (P : unitInterval × K → Grassmannian k N)
    (A₁ A₂ : C(unitInterval × K, Matrix.specialOrthogonalGroup (Fin N) ℝ))
    (hA₁0 : ∀ x, A₁ (0, x) = 1) (hA₂0 : ∀ x, A₂ (0, x) = 1)
    (hA₁ : ∀ t x, A₁ (t, x) • P (0, x) = P (t, x))
    (hA₂ : ∀ t x, A₂ (t, x) • P (0, x) = P (t, x)) :
    {B : C(unitInterval × K, Matrix.specialOrthogonalGroup (Fin N) ℝ) //
      (∀ x, B (0, x) = A₂ (1, x)) ∧ (∀ x, B (1, x) = A₁ (1, x)) ∧
      (∀ u x, B (u, x) • P (0, x) = P (1, x))} := by
  have hinv_cont : Continuous (fun A : Matrix.specialOrthogonalGroup (Fin N) ℝ => A⁻¹) :=
    (continuous_subtype_val.matrix_transpose).subtype_mk _
  let B : C(unitInterval × K, Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
    ⟨fun p => A₂ (1, p.2) * (A₂ p)⁻¹ * A₁ p,
      ((A₂.continuous.comp (continuous_const.prodMk continuous_snd)).mul (hinv_cont.comp A₂.continuous)).mul A₁.continuous⟩
  exact ⟨B, fun x => by simp [B, hA₁0 x, hA₂0 x], fun x => by simp [B], fun u x => by
    change (A₂ (1, x) * (A₂ (u, x))⁻¹ * A₁ (u, x)) • P (0, x) = P (1, x)
    rw [mul_smul, mul_smul, hA₁ u x, ← hA₂ u x, inv_smul_smul, hA₂ 1 x]⟩

/-- Lift a Grassmannian homotopy `P : I × K → Gr_k(ℝ^N)` along `θ.map` for any
`[SOEquivariantStructure θ]` and compact space `K`. -/
theorem exists_thetaHomotopy_lift {k N : ℕ} (θ : TangentialStructure k N) [SOEquivariantStructure θ]
    {K : Type*} [TopologicalSpace K] [CompactSpace K] (P : C(unitInterval × K, Grassmannian k N))
    (g : C(K, θ.B)) (hg : ∀ x, θ.map (g x) = P (0, x)) :
    ∃ G : C(unitInterval × K, θ.B), (∀ x, G (0, x) = g x) ∧ (∀ t x, θ.map (G (t, x)) = P (t, x)) ∧
      (∀ x, (∀ t, P (t, x) = P (0, x)) → ∀ t, G (t, x) = g x) := by
  obtain ⟨A, hA0, hA_act, hA_const⟩ := exists_soLift_of_homotopy P
  exact ⟨⟨fun p => SOEquivariantStructure.act (A p) (g p.2),
      SOEquivariantStructure.continuous_act.comp (A.continuous.prodMk (g.continuous.comp continuous_snd))⟩,
    fun x => by change SOEquivariantStructure.act (A (0, x)) (g x) = g x; rw [hA0 x, SOEquivariantStructure.one_act],
    fun t x => by change θ.map (SOEquivariantStructure.act (A (t, x)) (g x)) = P (t, x); rw [SOEquivariantStructure.map_act, hg x, hA_act t x],
    fun x hc t => by change SOEquivariantStructure.act (A (t, x)) (g x) = g x; rw [hA_const x hc t, SOEquivariantStructure.one_act]⟩

end GlobalHomotopyLift

end SymmetryPhysics.Topology.GeometricBordism.Theta
