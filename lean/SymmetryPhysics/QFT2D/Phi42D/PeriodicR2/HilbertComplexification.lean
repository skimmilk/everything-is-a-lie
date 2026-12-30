/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Complexification of a Real Hilbert Space

Constructs the complex Hilbert space `HilbertComplexification H` (`H ⊗_ℝ ℂ`, represented as
pairs `(re, im) : H × H`) for any real Hilbert space `H`:

1. Native Mathlib `AddCommGroup`, `Module ℂ`, `NormedAddCommGroup`, `InnerProductSpace ℂ`, and
   `CompleteSpace` instances.
2. Canonical real-linear isometric embedding `ofReal : H →ₗᵢ[ℝ] HilbertComplexification H`
   satisfying `⟪ofReal x, ofReal y⟫_ℂ = (⟪x, y⟫_ℝ : ℂ)`.
3. Operator complexification `complexifyCLM (L : H →L[ℝ] H)` preserving operator norm, identity,
   composition, self-adjointness, isometry, and strong continuity.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real InnerProductSpace Topology
open Filter Topology Complex

noncomputable section

/-- Complexification `H ⊗_ℝ ℂ` of a real Hilbert space `H`, represented as pairs `(re, im)`. -/
@[ext]
structure HilbertComplexification (H : Type*) where
  re : H
  im : H

namespace HilbertComplexification

section AddGroup

variable {H : Type*} [AddCommGroup H]

instance : Zero (HilbertComplexification H) := ⟨⟨0, 0⟩⟩
instance : Add (HilbertComplexification H) := ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
instance : Neg (HilbertComplexification H) := ⟨fun u => ⟨-u.re, -u.im⟩⟩
instance : Sub (HilbertComplexification H) := ⟨fun u v => ⟨u.re - v.re, u.im - v.im⟩⟩

@[simp] theorem zero_re : (0 : HilbertComplexification H).re = 0 := rfl
@[simp] theorem zero_im : (0 : HilbertComplexification H).im = 0 := rfl
@[simp] theorem add_re (u v : HilbertComplexification H) : (u + v).re = u.re + v.re := rfl
@[simp] theorem add_im (u v : HilbertComplexification H) : (u + v).im = u.im + v.im := rfl
@[simp] theorem neg_re (u : HilbertComplexification H) : (-u).re = -u.re := rfl
@[simp] theorem neg_im (u : HilbertComplexification H) : (-u).im = -u.im := rfl
@[simp] theorem sub_re (u v : HilbertComplexification H) : (u - v).re = u.re - v.re := rfl
@[simp] theorem sub_im (u v : HilbertComplexification H) : (u - v).im = u.im - v.im := rfl

instance : AddCommGroup (HilbertComplexification H) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

end AddGroup

section ModuleStruct

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

instance : SMul ℂ (HilbertComplexification H) :=
  ⟨fun c u => ⟨c.re • u.re - c.im • u.im, c.re • u.im + c.im • u.re⟩⟩

instance : SMul ℝ (HilbertComplexification H) :=
  ⟨fun r u => ⟨r • u.re, r • u.im⟩⟩

@[simp] theorem smul_re (c : ℂ) (u : HilbertComplexification H) :
    (c • u).re = c.re • u.re - c.im • u.im := rfl
@[simp] theorem smul_im (c : ℂ) (u : HilbertComplexification H) :
    (c • u).im = c.re • u.im + c.im • u.re := rfl
@[simp] theorem real_smul_re (r : ℝ) (u : HilbertComplexification H) :
    (r • u).re = r • u.re := rfl
@[simp] theorem real_smul_im (r : ℝ) (u : HilbertComplexification H) :
    (r • u).im = r • u.im := rfl

instance : Module ℂ (HilbertComplexification H) where
  one_smul u := by ext <;> simp
  mul_smul c d u := by
    ext <;> simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im,
      sub_smul, add_smul, smul_sub, smul_add, mul_smul] <;> abel
  smul_zero c := by ext <;> simp
  smul_add c u v := by ext <;> simp [smul_add, sub_add_sub_comm, add_add_add_comm]
  add_smul c d u := by
    ext <;> simp only [smul_re, smul_im, add_re, add_im, Complex.add_re, Complex.add_im, add_smul] <;> abel
  zero_smul u := by ext <;> simp

instance : Module ℝ (HilbertComplexification H) where
  one_smul u := by ext <;> simp
  mul_smul r s u := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r u v := by ext <;> simp [smul_add]
  add_smul r s u := by ext <;> simp [add_smul]
  zero_smul u := by ext <;> simp

instance : IsScalarTower ℝ ℂ (HilbertComplexification H) where
  smul_assoc r c u := by
    ext
    · change (r • c).re • u.re - (r • c).im • u.im = r • (c.re • u.re - c.im • u.im)
      simp [Complex.real_smul, smul_sub, mul_smul]
    · change (r • c).re • u.im + (r • c).im • u.re = r • (c.re • u.im + c.im • u.re)
      simp [Complex.real_smul, smul_add, mul_smul]

end ModuleStruct

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Complex sesquilinear inner product on `HilbertComplexification H` (conjugate-linear in the
first argument, linear in the second). -/
def innerFun (u v : HilbertComplexification H) : ℂ :=
  ⟨⟪u.re, v.re⟫_ℝ + ⟪u.im, v.im⟫_ℝ, ⟪u.re, v.im⟫_ℝ - ⟪u.im, v.re⟫_ℝ⟩

instance instCore : InnerProductSpace.Core ℂ (HilbertComplexification H) where
  inner := innerFun
  conj_inner_symm u v := by
    apply Complex.ext <;> simp [innerFun, real_inner_comm]
  re_inner_nonneg u := by
    change 0 ≤ ⟪u.re, u.re⟫_ℝ + ⟪u.im, u.im⟫_ℝ
    exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  definite u hu := by
    have hre : ⟪u.re, u.re⟫_ℝ + ⟪u.im, u.im⟫_ℝ = 0 := congrArg Complex.re hu
    have h1 : ⟪u.re, u.re⟫_ℝ = 0 := by
      linarith [real_inner_self_nonneg (x := u.re), real_inner_self_nonneg (x := u.im)]
    have h2 : ⟪u.im, u.im⟫_ℝ = 0 := by linarith
    ext
    · exact inner_self_eq_zero.mp h1
    · exact inner_self_eq_zero.mp h2
  add_left u v w := by
    apply Complex.ext <;> simp [innerFun, inner_add_left] <;> ring
  smul_left u v c := by
    apply Complex.ext <;>
      simp [innerFun, inner_sub_left, inner_add_left, inner_smul_left] <;> ring

instance instNormedAddCommGroup : NormedAddCommGroup (HilbertComplexification H) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance instInnerProductSpace : InnerProductSpace ℂ (HilbertComplexification H) :=
  InnerProductSpace.ofCore instCore.toCore

@[simp]
theorem inner_def (u v : HilbertComplexification H) :
    ⟪u, v⟫_ℂ = ⟨⟪u.re, v.re⟫_ℝ + ⟪u.im, v.im⟫_ℝ, ⟪u.re, v.im⟫_ℝ - ⟪u.im, v.re⟫_ℝ⟩ := rfl

theorem norm_sq_eq (u : HilbertComplexification H) :
    ‖u‖ ^ 2 = ‖u.re‖ ^ 2 + ‖u.im‖ ^ 2 := by
  have h1 : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [h1, inner_def]; simp

theorem norm_re_le (u : HilbertComplexification H) : ‖u.re‖ ≤ ‖u‖ := by
  have h := norm_sq_eq u
  nlinarith [norm_nonneg u, norm_nonneg u.re, sq_nonneg ‖u.im‖]

theorem norm_im_le (u : HilbertComplexification H) : ‖u.im‖ ≤ ‖u‖ := by
  have h := norm_sq_eq u
  nlinarith [norm_nonneg u, norm_nonneg u.im, sq_nonneg ‖u.re‖]

theorem norm_le_add (u : HilbertComplexification H) : ‖u‖ ≤ ‖u.re‖ + ‖u.im‖ := by
  have h := norm_sq_eq u
  nlinarith [norm_nonneg u, norm_nonneg u.re, norm_nonneg u.im]

theorem continuous_re : Continuous (re : HilbertComplexification H → H) := by
  refine LipschitzWith.continuous (K := 1) fun u v => ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul]
  exact ENNReal.ofReal_le_ofReal (norm_re_le (u - v))

theorem continuous_im : Continuous (im : HilbertComplexification H → H) := by
  refine LipschitzWith.continuous (K := 1) fun u v => ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul]
  exact ENNReal.ofReal_le_ofReal (norm_im_le (u - v))

theorem continuous_mk : Continuous (fun p : H × H => (⟨p.1, p.2⟩ : HilbertComplexification H)) := by
  refine continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff.mpr fun ε hε => ?_
  refine ⟨ε / 2, half_pos hε, fun q hq => ?_⟩
  rw [dist_eq_norm]
  rw [Prod.dist_eq, max_lt_iff] at hq
  have h1 : ‖q.1 - p.1‖ < ε / 2 := by simpa [dist_eq_norm] using hq.1
  have h2 : ‖q.2 - p.2‖ < ε / 2 := by simpa [dist_eq_norm] using hq.2
  have hle := norm_le_add ((⟨q.1, q.2⟩ : HilbertComplexification H) - ⟨p.1, p.2⟩)
  change ‖(⟨q.1, q.2⟩ : HilbertComplexification H) - ⟨p.1, p.2⟩‖ ≤ ‖q.1 - p.1‖ + ‖q.2 - p.2‖ at hle
  linarith

instance instCompleteSpace [CompleteSpace H] : CompleteSpace (HilbertComplexification H) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hre : CauchySeq (fun n => (u n).re) :=
    (LipschitzWith.uniformContinuous (K := 1) (f := re) fun x y => by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul]
      exact ENNReal.ofReal_le_ofReal (norm_re_le (x - y))).comp_cauchySeq hu
  have him : CauchySeq (fun n => (u n).im) :=
    (LipschitzWith.uniformContinuous (K := 1) (f := im) fun x y => by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul]
      exact ENNReal.ofReal_le_ofReal (norm_im_le (x - y))).comp_cauchySeq hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hre
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete him
  refine ⟨⟨x, y⟩, ?_⟩
  exact (continuous_mk.tendsto (x, y)).comp (hx.prodMk_nhds hy)

/-- Canonical real-linear isometric embedding `H →ₗᵢ[ℝ] HilbertComplexification H`. -/
def ofReal : H →ₗᵢ[ℝ] HilbertComplexification H where
  toLinearMap :=
    { toFun := fun x => ⟨x, 0⟩
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun r x => by ext <;> simp }
  norm_map' x := by
    change ‖(⟨x, 0⟩ : HilbertComplexification H)‖ = ‖x‖
    have h := norm_sq_eq (⟨x, 0⟩ : HilbertComplexification H)
    change ‖(⟨x, 0⟩ : HilbertComplexification H)‖ ^ 2 = ‖x‖ ^ 2 + ‖(0 : H)‖ ^ 2 at h
    rw [norm_zero, zero_pow (by norm_num), add_zero] at h
    nlinarith [norm_nonneg (⟨x, 0⟩ : HilbertComplexification H), norm_nonneg x]

@[simp] theorem ofReal_re (x : H) : (ofReal x).re = x := rfl
@[simp] theorem ofReal_im (x : H) : (ofReal x).im = 0 := rfl

@[simp]
theorem inner_ofReal_ofReal (x y : H) :
    ⟪ofReal x, ofReal y⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) := by
  apply Complex.ext <;> simp [inner_def]

/-- Complexification of a real bounded linear map `L : H →L[ℝ] H`. -/
def complexifyCLM (L : H →L[ℝ] H) :
    HilbertComplexification H →L[ℂ] HilbertComplexification H :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨L u.re, L u.im⟩
      map_add' := fun u v => by ext <;> simp [map_add]
      map_smul' := fun c u => by ext <;> simp [map_sub, map_add, map_smul] }
    ‖L‖ fun u => by
      change ‖(⟨L u.re, L u.im⟩ : HilbertComplexification H)‖ ≤ ‖L‖ * ‖u‖
      have hsq : ‖(⟨L u.re, L u.im⟩ : HilbertComplexification H)‖ ^ 2 ≤ (‖L‖ * ‖u‖) ^ 2 := by
        rw [norm_sq_eq, mul_pow, norm_sq_eq, mul_add]
        have h1 : ‖L u.re‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖u.re‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm u.re) 2
        have h2 : ‖L u.im‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖u.im‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm u.im) 2
        change ‖L u.re‖ ^ 2 + ‖L u.im‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖u.re‖ ^ 2 + ‖L‖ ^ 2 * ‖u.im‖ ^ 2
        linarith
      nlinarith [norm_nonneg (⟨L u.re, L u.im⟩ : HilbertComplexification H),
        mul_nonneg (norm_nonneg L) (norm_nonneg u)]

@[simp] theorem complexifyCLM_re (L : H →L[ℝ] H) (u : HilbertComplexification H) :
    (complexifyCLM L u).re = L u.re := rfl
@[simp] theorem complexifyCLM_im (L : H →L[ℝ] H) (u : HilbertComplexification H) :
    (complexifyCLM L u).im = L u.im := rfl

@[simp] theorem complexifyCLM_ofReal (L : H →L[ℝ] H) (x : H) :
    complexifyCLM L (ofReal x) = ofReal (L x) := by ext <;> simp

theorem complexifyCLM_opNorm_le (L : H →L[ℝ] H) : ‖complexifyCLM L‖ ≤ ‖L‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _

theorem complexifyCLM_id :
    complexifyCLM (ContinuousLinearMap.id ℝ H) =
      ContinuousLinearMap.id ℂ (HilbertComplexification H) := by
  ext u <;> rfl

theorem complexifyCLM_comp (L₁ L₂ : H →L[ℝ] H) :
    complexifyCLM (L₁.comp L₂) = (complexifyCLM L₁).comp (complexifyCLM L₂) := by
  ext u <;> rfl

theorem complexifyCLM_isSelfAdjoint [CompleteSpace H] (L : H →L[ℝ] H)
    (hSymm : ∀ x y : H, ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ) :
    IsSelfAdjoint (complexifyCLM L) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  apply Complex.ext <;> simp [inner_def, hSymm]

theorem complexifyCLM_norm_of_isometry (L : H →L[ℝ] H) (hIso : ∀ x : H, ‖L x‖ = ‖x‖)
    (u : HilbertComplexification H) : ‖complexifyCLM L u‖ = ‖u‖ := by
  have hsq : ‖complexifyCLM L u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]; simp [hIso]
  nlinarith [norm_nonneg (complexifyCLM L u), norm_nonneg u]

theorem complexifyCLM_continuous_apply {X : Type*} [TopologicalSpace X]
    (L : X → (H →L[ℝ] H)) (hL : ∀ x : H, Continuous (fun t => L t x))
    (u : HilbertComplexification H) :
    Continuous (fun t => complexifyCLM (L t) u) :=
  continuous_mk.comp ((hL u.re).prodMk (hL u.im))

end InnerProduct

end HilbertComplexification

end

end SymmetryPhysics.QFT2D.Phi42D
