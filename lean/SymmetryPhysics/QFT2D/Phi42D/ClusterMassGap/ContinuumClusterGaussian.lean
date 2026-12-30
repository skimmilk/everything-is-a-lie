/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterNeumannNelson

/-!
# General Finite-Dimensional Centered Gaussian Measures

Constructs the centered finite-dimensional Gaussian probability measure `gaussianMeasureOfCov C hC`
for any real PSD matrix `C` on a finite type `ι`, and establishes its core structural laws:

- `gaussianMeasureOfCov_linear_law` and `gaussianMeasureOfCov_eval_law`: linear functional and
  coordinate marginals;
- `gaussianMeasureOfCov_integral_exp_I` and `measure_pi_ext_of_exp_I`: Fourier characteristic
  function and extensionality;
- `gaussianMeasureOfCov_add` and `gaussianMeasureOfCov_linComb`: independent sums and linear
  combinations `a • X + b • Y ~ μ_{a² C₁ + b² C₂}`;
- `gaussianMeasureOfCov_submatrix` and `gaussianMeasureOfCov_block_indep`: restriction to subsets
  and factorization of block-diagonal covariances across complementary subsets.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology
open SymmetryPhysics.YangMills2D.WhiteNoise

noncomputable section

/-- Matrix square root `R` satisfying `R * Rᵀ = C` for a real PSD matrix `C`. -/
def covSqrt {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) (hC : C.PosSemidef) :
    Matrix ι ι ℝ :=
  Classical.choose (psd_exists_sqrt hC)

theorem covSqrt_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) :
    covSqrt C hC * (covSqrt C hC)ᵀ = C :=
  Classical.choose_spec (psd_exists_sqrt hC)

/-- Centered Gaussian probability measure on `ι → ℝ` with covariance matrix `C`. -/
def gaussianMeasureOfCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) : Measure (ι → ℝ) :=
  (stdGaussianPi ι).map (fun z => covSqrt C hC *ᵥ z)

instance instIsProbabilityMeasure_gaussianMeasureOfCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) : IsProbabilityMeasure (gaussianMeasureOfCov C hC) :=
  Measure.isProbabilityMeasure_map
    (by fun_prop : Continuous fun z : ι → ℝ => covSqrt C hC *ᵥ z).measurable.aemeasurable

/-- Linear functional law under `gaussianMeasureOfCov C hC`: `∑ a_i φ_i ~ N(0, aᵀ C a)`. -/
theorem gaussianMeasureOfCov_linear_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) (a : ι → ℝ) :
    (gaussianMeasureOfCov C hC).map (fun φ : ι → ℝ => ∑ i : ι, a i * φ i) =
      gaussianReal 0 (a ⬝ᵥ (C *ᵥ a)).toNNReal := by
  have hm1 : Measurable (fun z : ι → ℝ => covSqrt C hC *ᵥ z) := by fun_prop
  have hm2 : Measurable (fun φ : ι → ℝ => ∑ i : ι, a i * φ i) := by fun_prop
  rw [gaussianMeasureOfCov, Measure.map_map hm2 hm1]
  have hlin : (fun z : ι → ℝ => ∑ i : ι, a i * (covSqrt C hC *ᵥ z) i) =
      fun z => ∑ j : ι, ((covSqrt C hC)ᵀ *ᵥ a) j * z j := funext fun z => by
    simpa [dotProduct, Matrix.mulVec_transpose, mul_comm] using
      Matrix.dotProduct_mulVec a (covSqrt C hC) z
  rw [show (fun φ : ι → ℝ => ∑ i : ι, a i * φ i) ∘ (fun z => covSqrt C hC *ᵥ z) = _ from hlin,
    stdGaussianPi_linear_map_eq]
  congr 1; congr 1
  calc ∑ i : ι, ((covSqrt C hC)ᵀ *ᵥ a) i ^ 2
      = ((covSqrt C hC)ᵀ *ᵥ a) ⬝ᵥ ((covSqrt C hC)ᵀ *ᵥ a) := by simp only [dotProduct, sq]
    _ = a ⬝ᵥ (covSqrt C hC *ᵥ ((covSqrt C hC)ᵀ *ᵥ a)) := by
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    _ = a ⬝ᵥ ((covSqrt C hC * (covSqrt C hC)ᵀ) *ᵥ a) := by rw [Matrix.mulVec_mulVec]
    _ = a ⬝ᵥ (C *ᵥ a) := by rw [covSqrt_mul_transpose C hC]

/-- Coordinate marginal law `φ_i ~ N(0, C_{i,i})` under `gaussianMeasureOfCov C hC`. -/
theorem gaussianMeasureOfCov_eval_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) (i : ι) :
    (gaussianMeasureOfCov C hC).map (fun φ : ι → ℝ => φ i) = gaussianReal 0 (C i i).toNNReal := by
  have h := gaussianMeasureOfCov_linear_law C hC (Pi.single i (1 : ℝ) : ι → ℝ)
  have hfn : (fun φ : ι → ℝ => ∑ j : ι, (Pi.single i (1 : ℝ) : ι → ℝ) j * φ j) =
      fun φ => φ i := funext fun φ => by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  have hquad : (Pi.single i (1 : ℝ) : ι → ℝ) ⬝ᵥ (C *ᵥ (Pi.single i (1 : ℝ) : ι → ℝ)) = C i i := by
    simp [Matrix.mulVec_single]
  rwa [hfn, hquad] at h

/-- Characteristic function of `gaussianMeasureOfCov C hC` on `ι → ℝ`. -/
theorem gaussianMeasureOfCov_integral_exp_I {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) (a : ι → ℝ) :
    ∫ φ, Complex.exp (((∑ i : ι, a i * φ i : ℝ) : ℂ) * Complex.I) ∂gaussianMeasureOfCov C hC =
      Complex.exp (-((a ⬝ᵥ (C *ᵥ a) : ℝ) : ℂ) / 2) := by
  have hcf := congrArg (fun ν => charFun ν (1 : ℝ)) (gaussianMeasureOfCov_linear_law C hC a)
  rw [charFun_apply_real, charFun_gaussianReal,
    integral_map (by fun_prop : Continuous _).measurable.aemeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable] at hcf
  simp only [Complex.ofReal_one, one_mul, one_pow, Complex.ofReal_zero, mul_zero] at hcf
  rw [hcf, Real.coe_toNNReal _ (by simpa [star_trivial] using hC.dotProduct_mulVec_nonneg a)]
  congr 1; ring

/-- Extensionality for probability measures on `ι → ℝ` via Fourier exponentials `exp (i ∑ a_j φ_j)`. -/
theorem measure_pi_ext_of_exp_I {ι : Type*} [Fintype ι]
    {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ a : ι → ℝ, ∫ φ, Complex.exp (((∑ i : ι, a i * φ i : ℝ) : ℂ) * Complex.I) ∂μ =
      ∫ φ, Complex.exp (((∑ i : ι, a i * φ i : ℝ) : ℂ) * Complex.I) ∂ν) : μ = ν := by
  let e : (ι → ℝ) ≃ₜ EuclideanSpace ℝ ι :=
    { toEquiv := (WithLp.equiv 2 (ι → ℝ)).symm
      continuous_toFun := PiLp.continuous_toLp 2 _
      continuous_invFun := PiLp.continuous_ofLp 2 _ }
  have : IsProbabilityMeasure (μ.map e) :=
    Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  have : IsProbabilityMeasure (ν.map e) :=
    Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  have hE : μ.map e = ν.map e := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply, charFun_apply,
      integral_map e.continuous.measurable.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable,
      integral_map e.continuous.measurable.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
    have hinner : ∀ φ : ι → ℝ, @inner ℝ _ _ (e φ) t = ∑ i : ι, t.ofLp i * φ i := fun φ => by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by simp only [RCLike.inner_apply, conj_trivial]; rfl
    simp_rw [hinner]; exact h (fun i => t.ofLp i)
  have h1 := congrArg (Measure.map e.symm) hE
  rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    Measure.map_map e.symm.continuous.measurable e.continuous.measurable] at h1
  simpa [Function.comp_def] using h1

/-- Independence of `gaussianMeasureOfCov` from the choice of PSD witness. -/
theorem gaussianMeasureOfCov_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C₁ C₂ : Matrix ι ι ℝ} (h₁ : C₁.PosSemidef) (h₂ : C₂.PosSemidef) (h : C₁ = C₂) :
    gaussianMeasureOfCov C₁ h₁ = gaussianMeasureOfCov C₂ h₂ := by
  subst h; rfl

/-- Independent Gaussian linear combination law: `a • X + b • Y ~ μ_{a² C₁ + b² C₂}`. -/
theorem gaussianMeasureOfCov_linComb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C₁ C₂ : Matrix ι ι ℝ} (h₁ : C₁.PosSemidef) (h₂ : C₂.PosSemidef) (c₁ c₂ : ℝ) :
    ((gaussianMeasureOfCov C₁ h₁).prod (gaussianMeasureOfCov C₂ h₂)).map
        (fun p => c₁ • p.1 + c₂ • p.2) =
      gaussianMeasureOfCov (c₁ ^ 2 • C₁ + c₂ ^ 2 • C₂)
        ((h₁.smul (sq_nonneg c₁)).add (h₂.smul (sq_nonneg c₂))) := by
  have hm : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => c₁ • p.1 + c₂ • p.2) := by fun_prop
  have : IsProbabilityMeasure
      (((gaussianMeasureOfCov C₁ h₁).prod (gaussianMeasureOfCov C₂ h₂)).map
        (fun p => c₁ • p.1 + c₂ • p.2)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  refine measure_pi_ext_of_exp_I fun a => ?_
  rw [integral_map hm.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable,
    gaussianMeasureOfCov_integral_exp_I]
  have hsplit : (fun p : (ι → ℝ) × (ι → ℝ) =>
        Complex.exp (((∑ i : ι, a i * (c₁ • p.1 + c₂ • p.2) i : ℝ) : ℂ) * Complex.I)) =
      fun p => Complex.exp (((∑ i : ι, (c₁ * a i) * p.1 i : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((∑ i : ι, (c₂ * a i) * p.2 i : ℝ) : ℂ) * Complex.I) := funext fun p => by
    rw [← Complex.exp_add]; congr 1
    have hsum : ∑ i : ι, a i * (c₁ • p.1 + c₂ • p.2) i =
        ∑ i : ι, (c₁ * a i) * p.1 i + ∑ i : ι, (c₂ * a i) * p.2 i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum]; push_cast; ring
  rw [hsplit, integral_prod_mul
      (f := fun φ : ι → ℝ => Complex.exp (((∑ i, (c₁ * a i) * φ i : ℝ) : ℂ) * Complex.I))
      (g := fun η : ι → ℝ => Complex.exp (((∑ i, (c₂ * a i) * η i : ℝ) : ℂ) * Complex.I)),
    gaussianMeasureOfCov_integral_exp_I C₁ h₁ (fun i => c₁ * a i),
    gaussianMeasureOfCov_integral_exp_I C₂ h₂ (fun i => c₂ * a i), ← Complex.exp_add]
  congr 1
  have hq : ∀ (C : Matrix ι ι ℝ) (c : ℝ),
      (fun i => c * a i) ⬝ᵥ (C *ᵥ (fun i => c * a i)) = c ^ 2 * (a ⬝ᵥ (C *ᵥ a)) := fun C c => by
    change (c • a) ⬝ᵥ (C *ᵥ (c • a)) = _
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  rw [hq C₁ c₁, hq C₂ c₂, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  push_cast; ring

/-- Independent Gaussian sum law: `μ_{C₁} * μ_{C₂} = μ_{C₁ + C₂}`. -/
theorem gaussianMeasureOfCov_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C₁ C₂ : Matrix ι ι ℝ} (h₁ : C₁.PosSemidef) (h₂ : C₂.PosSemidef) :
    ((gaussianMeasureOfCov C₁ h₁).prod (gaussianMeasureOfCov C₂ h₂)).map (fun p => p.1 + p.2) =
      gaussianMeasureOfCov (C₁ + C₂) (h₁.add h₂) := by
  have h := gaussianMeasureOfCov_linComb h₁ h₂ 1 1
  simpa only [one_smul, one_pow] using h

/-- Marginal of `gaussianMeasureOfCov C hC` on a subset via an injective map `f : κ → ι` is
`gaussianMeasureOfCov (C.submatrix f f) _`. -/
theorem gaussianMeasureOfCov_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (C : Matrix ι ι ℝ) (hC : C.PosSemidef) (f : κ → ι) :
    (gaussianMeasureOfCov C hC).map (fun φ : ι → ℝ => fun k : κ => φ (f k)) =
      gaussianMeasureOfCov (C.submatrix f f) (hC.submatrix f) := by
  have hm : Measurable (fun φ : ι → ℝ => fun k : κ => φ (f k)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply (f k)
  have : IsProbabilityMeasure ((gaussianMeasureOfCov C hC).map (fun φ : ι → ℝ => fun k : κ => φ (f k))) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  refine measure_pi_ext_of_exp_I fun a => ?_
  rw [integral_map hm.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable,
    gaussianMeasureOfCov_integral_exp_I]
  let a' : ι → ℝ := fun i => ∑ k : κ, if f k = i then a k else 0
  have hlin : ∀ φ : ι → ℝ, ∑ k : κ, a k * φ (f k) = ∑ i : ι, a' i * φ i := fun φ => by
    dsimp only [a']
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (f k) (fun i _ hi => if_neg (Ne.symm hi)) (fun h => (h (Finset.mem_univ _)).elim),
      if_pos rfl]
  simp_rw [hlin, gaussianMeasureOfCov_integral_exp_I]
  congr 2; congr 1; apply congrArg Complex.ofReal
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, a']
  calc ∑ i : ι, (∑ k : κ, if f k = i then a k else 0) *
          ∑ j : ι, C i j * (∑ l : κ, if f l = j then a l else 0)
      = ∑ i : ι, ∑ k : κ, (if f k = i then a k else 0) *
          ∑ l : κ, (∑ j : ι, if f l = j then C i j * a l else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
        simp_rw [Finset.mul_sum, mul_ite, mul_zero]; exact Finset.sum_comm
    _ = ∑ k : κ, a k * ∑ l : κ, C (f k) (f l) * a l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single (f k) (fun i _ hi => by simp [Ne.symm hi])
          (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
        congr 1; refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_eq_single (f l) (fun j _ hj => if_neg (Ne.symm hj))
          (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]

/-- Block-diagonal covariance factorization: if `C i j = 0` whenever `p i ≠ p j`, then under
`gaussianMeasureOfCov C hC`, the restricted fields on `{i // p i}` and `{i // ¬ p i}` are
independent with marginal covariances `C|_{p}` and `C|_{¬p}`. -/
theorem gaussianMeasureOfCov_block_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) (p : ι → Prop) [DecidablePred p]
    (hblock : ∀ i j : ι, p i → ¬ p j → C i j = 0) :
    (gaussianMeasureOfCov C hC).map
        (fun φ : ι → ℝ => ((fun x : {i // p i} => φ x.1), (fun y : {i // ¬ p i} => φ y.1))) =
      (gaussianMeasureOfCov (C.submatrix (Subtype.val : {i // p i} → ι) Subtype.val)
          (hC.submatrix Subtype.val)).prod
        (gaussianMeasureOfCov (C.submatrix (Subtype.val : {i // ¬ p i} → ι) Subtype.val)
          (hC.submatrix Subtype.val)) := by
  let split : (ι → ℝ) → ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ) :=
    fun φ => (fun x => φ x.1, fun y => φ y.1)
  let e : ({i // p i} ⊕ {i // ¬ p i}) ≃ ι := Equiv.sumCompl p
  let U : (({i // p i} → ℝ) × ({i // ¬ p i} → ℝ)) ≃ₜ (({i // p i} ⊕ {i // ¬ p i}) → ℝ) :=
    { toFun := fun q s => Sum.elim q.1 q.2 s
      invFun := fun ψ => (fun x => ψ (Sum.inl x), fun y => ψ (Sum.inr y))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ψ => funext fun s => by cases s <;> rfl
      continuous_toFun := continuous_pi fun s => by
        cases s with
        | inl x => exact (continuous_apply x).comp continuous_fst
        | inr y => exact (continuous_apply y).comp continuous_snd
      continuous_invFun := Continuous.prodMk
        (continuous_pi fun x => continuous_apply (Sum.inl x))
        (continuous_pi fun y => continuous_apply (Sum.inr y)) }
  have hsplit_m : Measurable split :=
    (measurable_pi_lambda _ fun x => measurable_pi_apply x.1).prodMk
      (measurable_pi_lambda _ fun y => measurable_pi_apply y.1)
  have : IsProbabilityMeasure ((gaussianMeasureOfCov C hC).map split) :=
    Measure.isProbabilityMeasure_map hsplit_m.aemeasurable
  have : IsProbabilityMeasure (((gaussianMeasureOfCov C hC).map split).map U) :=
    Measure.isProbabilityMeasure_map U.continuous.measurable.aemeasurable
  have : IsProbabilityMeasure
      (((gaussianMeasureOfCov (C.submatrix (Subtype.val : {i // p i} → ι) Subtype.val)
          (hC.submatrix Subtype.val)).prod
        (gaussianMeasureOfCov (C.submatrix (Subtype.val : {i // ¬ p i} → ι) Subtype.val)
          (hC.submatrix Subtype.val))).map U) :=
    Measure.isProbabilityMeasure_map U.continuous.measurable.aemeasurable
  suffices hU : ((gaussianMeasureOfCov C hC).map split).map U =
      ((gaussianMeasureOfCov (C.submatrix (Subtype.val : {i // p i} → ι) Subtype.val)
          (hC.submatrix Subtype.val)).prod
        (gaussianMeasureOfCov (C.submatrix (Subtype.val : {i // ¬ p i} → ι) Subtype.val)
          (hC.submatrix Subtype.val))).map U by
    have h1 := congrArg (Measure.map U.symm) hU
    rw [Measure.map_map U.symm.continuous.measurable U.continuous.measurable,
      Measure.map_map U.symm.continuous.measurable U.continuous.measurable] at h1
    simpa [Function.comp_def] using h1
  refine measure_pi_ext_of_exp_I fun a => ?_
  rw [Measure.map_map U.continuous.measurable hsplit_m,
    integral_map (U.continuous.measurable.comp hsplit_m).aemeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable,
    integral_map U.continuous.measurable.aemeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable]
  let a₁ : {i // p i} → ℝ := fun x => a (Sum.inl x)
  let a₂ : {i // ¬ p i} → ℝ := fun y => a (Sum.inr y)
  have hLHS : ∫ φ, Complex.exp (((∑ s, a s * (U ∘ split) φ s : ℝ) : ℂ) * Complex.I)
        ∂gaussianMeasureOfCov C hC =
      Complex.exp (-(((a₁ ⬝ᵥ ((C.submatrix Subtype.val Subtype.val) *ᵥ a₁) +
        a₂ ⬝ᵥ ((C.submatrix Subtype.val Subtype.val) *ᵥ a₂)) : ℝ) : ℂ) / 2) := by
    have hsum : ∀ φ : ι → ℝ, ∑ s, a s * (U ∘ split) φ s = ∑ i : ι, a (e.symm i) * φ i := fun φ =>
      Fintype.sum_equiv e _ _ fun s => by
        cases s with
        | inl x => simp [e, U, split]
        | inr y => simp [e, U, split]
    simp_rw [hsum, gaussianMeasureOfCov_integral_exp_I]
    congr 2; congr 1; apply congrArg Complex.ofReal
    have hquad : (fun i => a (e.symm i)) ⬝ᵥ (C *ᵥ (fun i => a (e.symm i))) =
        a₁ ⬝ᵥ ((C.submatrix Subtype.val Subtype.val) *ᵥ a₁) +
          a₂ ⬝ᵥ ((C.submatrix Subtype.val Subtype.val) *ᵥ a₂) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
      rw [Fintype.sum_equiv e.symm _ (fun s => a s * ∑ t, C (e s) (e t) * a t) fun i => by
        congr 1
        exact Fintype.sum_equiv e.symm _ _ fun j => by rw [e.apply_symm_apply, e.apply_symm_apply]]
      rw [Fintype.sum_sum_type]
      have hC_symm : ∀ i j, C i j = C j i := fun i j => by
        have h := congrFun (congrFun hC.isHermitian.eq j) i
        simpa [Matrix.conjTranspose_apply] using h
      congr 1
      · refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
        rw [Fintype.sum_sum_type]
        have h0 : ∑ y : {i // ¬ p i}, C (e (Sum.inl x)) (e (Sum.inr y)) * a (Sum.inr y) = 0 :=
          Finset.sum_eq_zero fun y _ => by
            change C x.1 y.1 * a (Sum.inr y) = 0; rw [hblock x.1 y.1 x.2 y.2, zero_mul]
        rw [h0, add_zero]; rfl
      · refine Finset.sum_congr rfl fun y _ => congrArg _ ?_
        rw [Fintype.sum_sum_type]
        have h0 : ∑ x : {i // p i}, C (e (Sum.inr y)) (e (Sum.inl x)) * a (Sum.inl x) = 0 :=
          Finset.sum_eq_zero fun x _ => by
            change C y.1 x.1 * a (Sum.inl x) = 0; rw [hC_symm, hblock x.1 y.1 x.2 y.2, zero_mul]
        rw [h0, zero_add]; rfl
    exact hquad
  have hRHS : ∫ q : ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ),
        Complex.exp (((∑ s, a s * U q s : ℝ) : ℂ) * Complex.I)
        ∂((gaussianMeasureOfCov (C.submatrix (Subtype.val : {i // p i} → ι) Subtype.val)
            (hC.submatrix Subtype.val)).prod
          (gaussianMeasureOfCov (C.submatrix (Subtype.val : {i // ¬ p i} → ι) Subtype.val)
            (hC.submatrix Subtype.val))) =
      Complex.exp (-(((a₁ ⬝ᵥ ((C.submatrix Subtype.val Subtype.val) *ᵥ a₁) +
        a₂ ⬝ᵥ ((C.submatrix Subtype.val Subtype.val) *ᵥ a₂)) : ℝ) : ℂ) / 2) := by
    have hsplit_e : (fun q : ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ) =>
          Complex.exp (((∑ s, a s * U q s : ℝ) : ℂ) * Complex.I)) =
        fun q => Complex.exp (((∑ x : {i // p i}, a₁ x * q.1 x : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((∑ y : {i // ¬ p i}, a₂ y * q.2 y : ℝ) : ℂ) * Complex.I) := funext fun q => by
      rw [← Complex.exp_add]; congr 1
      rw [Fintype.sum_sum_type]
      have hU1 : ∀ x, U q (Sum.inl x) = q.1 x := fun _ => rfl
      have hU2 : ∀ y, U q (Sum.inr y) = q.2 y := fun _ => rfl
      simp_rw [hU1, hU2]; dsimp only [a₁, a₂]; push_cast; ring
    rw [hsplit_e, integral_prod_mul
      (f := fun φ₁ : {i // p i} → ℝ => Complex.exp (((∑ x, a₁ x * φ₁ x : ℝ) : ℂ) * Complex.I))
      (g := fun φ₂ : {i // ¬ p i} → ℝ => Complex.exp (((∑ y, a₂ y * φ₂ y : ℝ) : ℂ) * Complex.I)),
      gaussianMeasureOfCov_integral_exp_I, gaussianMeasureOfCov_integral_exp_I, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hLHS, hRHS]

/-- Expectation of a product of observables supported on complementary decoupled blocks factorizes
under `gaussianMeasureOfCov C hC`. -/
theorem gaussianMeasureOfCov_block_integral_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) (p : ι → Prop) [DecidablePred p]
    (hblock : ∀ i j : ι, p i → ¬ p j → C i j = 0)
    (F : ({i // p i} → ℝ) → ℝ) (G : ({i // ¬ p i} → ℝ) → ℝ)
    (hFm : AEStronglyMeasurable F (gaussianMeasureOfCov (C.submatrix Subtype.val Subtype.val) (hC.submatrix Subtype.val)))
    (hGm : AEStronglyMeasurable G (gaussianMeasureOfCov (C.submatrix Subtype.val Subtype.val) (hC.submatrix Subtype.val))) :
    ∫ φ, F (fun x => φ x.1) * G (fun y => φ y.1) ∂gaussianMeasureOfCov C hC =
      (∫ φ₁, F φ₁ ∂gaussianMeasureOfCov (C.submatrix Subtype.val Subtype.val) (hC.submatrix Subtype.val)) *
      (∫ φ₂, G φ₂ ∂gaussianMeasureOfCov (C.submatrix Subtype.val Subtype.val) (hC.submatrix Subtype.val)) := by
  let split : (ι → ℝ) → ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ) :=
    fun φ => (fun x => φ x.1, fun y => φ y.1)
  have hsplit_m : Measurable split :=
    (measurable_pi_lambda _ fun x => measurable_pi_apply x.1).prodMk
      (measurable_pi_lambda _ fun y => measurable_pi_apply y.1)
  have hprod_m : AEStronglyMeasurable (fun q : ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ) => F q.1 * G q.2)
      ((gaussianMeasureOfCov C hC).map split) := by
    rw [gaussianMeasureOfCov_block_indep C hC p hblock]
    exact (hFm.comp_fst).mul (hGm.comp_snd)
  change ∫ φ, (fun q : ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ) => F q.1 * G q.2) (split φ) ∂gaussianMeasureOfCov C hC = _
  rw [← integral_map hsplit_m.aemeasurable hprod_m, gaussianMeasureOfCov_block_indep C hC p hblock,
    integral_prod_mul]

/-- Identification `sqNeuGFFMeasure m M = gaussianMeasureOfCov (sqNeuCov M m) _`. -/
theorem sqNeuGFFMeasure_eq_gaussianMeasureOfCov {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) :
    sqNeuGFFMeasure m M = gaussianMeasureOfCov (sqNeuCov M m) (sqNeuCov_posDef hM hm).posSemidef := by
  refine measure_pi_ext_of_exp_I fun a => ?_
  rw [sqNeuGFFMeasure,
    integral_map (measurable_sqNeuField m M).aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable,
    gaussianMeasureOfCov_integral_exp_I]
  let c : ℤ × ℤ → ℝ := fun k =>
    ∑ x : Fin M × Fin M, a x * ((1 / 2 : ℝ) * latModeCoeff 2 m (2 * M) k *
      ∑ g : Bool × Bool, latBasis (2 * M) k (reflect2D M g (embedSq x)))
  have hlin : ∀ ω, ∑ x : Fin M × Fin M, a x * sqNeuField m M ω x =
      ∑ k ∈ latFreq2D (2 * M), c k * ω k := fun ω => by
    unfold sqNeuField sqNeuFieldCutoff latFieldCutoff
    rw [latCutoffModes_eq_full]
    have hx : ∀ x, a x * ((1 / 2 : ℝ) * ∑ g : Bool × Bool, ∑ k ∈ latFreq2D (2 * M),
          latModeCoeff 2 m (2 * M) k * latBasis (2 * M) k (reflect2D M g (embedSq x)) * ω k) =
        ∑ k ∈ latFreq2D (2 * M), (a x * ((1 / 2 : ℝ) * latModeCoeff 2 m (2 * M) k *
          ∑ g : Bool × Bool, latBasis (2 * M) k (reflect2D M g (embedSq x)))) * ω k := fun x => by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ => by ring
    simp_rw [hx]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by dsimp only [c]; rw [Finset.sum_mul]
  simp_rw [hlin]
  let F : (latFreq2D (2 * M) → ℝ) → ℂ := fun z =>
    ∏ k : latFreq2D (2 * M), Complex.exp (((c k.1 * z k : ℝ) : ℂ) * Complex.I)
  have hrew : (fun ω : GFFSample => Complex.exp (((∑ k ∈ latFreq2D (2 * M), c k * ω k : ℝ) : ℂ) * Complex.I)) =
      fun ω => F (Finset.restrict (latFreq2D (2 * M)) ω) := funext fun ω => by
    dsimp only [F]; rw [← Complex.exp_sum]; congr 1
    rw [← Finset.sum_attach (latFreq2D (2 * M)), ← Finset.univ_eq_attach]; push_cast; rw [Finset.sum_mul]; rfl
  rw [hrew,
    ← integral_map (Finset.measurable_restrict (latFreq2D (2 * M))).aemeasurable
      (by fun_prop : Continuous F).aestronglyMeasurable,
    show (gffMeasure 1 zero_lt_one).map (Finset.restrict (latFreq2D (2 * M))) =
      Measure.pi fun k : latFreq2D (2 * M) => gaussianReal 0 (gffModeVar 1 zero_lt_one k.1) from
      Measure.infinitePi_map_restrict (I := latFreq2D (2 * M))
        (μ := fun k => gaussianReal 0 (gffModeVar 1 zero_lt_one k))]
  dsimp only [F]
  rw [integral_fintype_prod_eq_prod (E := fun _ => ℝ)
      (f := fun (k : ↥(latFreq2D (2 * M))) x => Complex.exp (((c k.1 * x : ℝ) : ℂ) * Complex.I)),
    Finset.univ_eq_attach, Finset.prod_attach (latFreq2D (2 * M))
      (fun k => ∫ x, Complex.exp (((c k * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 (gffModeVar 1 zero_lt_one k))]
  have h1k : ∀ k ∈ latFreq2D (2 * M),
      ∫ x, Complex.exp (((c k * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 (gffModeVar 1 zero_lt_one k) =
        Complex.exp (-((c k) ^ 2 * (gffEig 1 k)⁻¹ : ℂ) / 2) := fun k _ => by
    have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := gffModeVar 1 zero_lt_one k) (c k)
    rw [charFun_apply_real] at hcf
    have hv : ((gffModeVar 1 zero_lt_one k : ℝ) : ℂ) = ((gffEig 1 k : ℂ))⁻¹ := by
      change (((gffEig 1 k)⁻¹ : ℝ) : ℂ) = _; exact Complex.ofReal_inv _
    rw [hv] at hcf; simpa [mul_comm, neg_div] using hcf
  rw [Finset.prod_congr rfl h1k, ← Complex.exp_sum]; congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  have hvar : ∑ k ∈ latFreq2D (2 * M), (c k) ^ 2 * (gffEig 1 k)⁻¹ = a ⬝ᵥ (sqNeuCov M m *ᵥ a) := by
    let φm : ℤ × ℤ → Fin M × Fin M → ℝ := fun k x =>
      (1 / 2 : ℝ) * latModeCoeff 2 m (2 * M) k *
        ∑ g : Bool × Bool, latBasis (2 * M) k (reflect2D M g (embedSq x))
    have hsq_exp : ∑ k ∈ latFreq2D (2 * M), (c k) ^ 2 * (gffEig 1 k)⁻¹ =
        ∑ x : Fin M × Fin M, ∑ y : Fin M × Fin M,
          a x * a y * ∑ k ∈ latFreq2D (2 * M), φm k x * φm k y * (gffEig 1 k)⁻¹ := by
      have hexp : ∀ k, (c k) ^ 2 * (gffEig 1 k)⁻¹ =
          ∑ x : Fin M × Fin M, ∑ y : Fin M × Fin M,
            a x * a y * (φm k x * φm k y * (gffEig 1 k)⁻¹) := fun k => by
        dsimp only [c, φm]; rw [sq, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [hsq_exp]
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcov := sqNeuFieldCutoff_cov_eq hM hm (le_refl (2 * M)) x y
    rw [latCutoffModes_eq_full, sqNeuCovCutoff_full hM hm x y] at hcov
    have hcov' : ∑ k ∈ latFreq2D (2 * M), φm k x * φm k y * (gffEig 1 k)⁻¹ = sqNeuCov M m x y := by
      rw [← hcov]; exact Finset.sum_congr rfl fun k hk => by simp [φm, hk]
    rw [hcov']; ring
  rw [← hvar, Complex.ofReal_sum]; congr 1; congr 1
  exact Finset.sum_congr rfl fun k _ => by push_cast; ring

/-- Coordinate factorization of `blockNeuCov`: pushing `gaussianMeasureOfCov (blockNeuCov hM m Λ)`
along `unionUnitSquaresEquiv` yields the exact product `Measure.pi (fun _ : ↥Λ => sqNeuGFFMeasure m M)`. -/
theorem blockNeuGFFMeasure_map_equiv {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    (Λ : Finset (ℤ × ℤ)) :
    have hN : (blockNeuCov hM m Λ).PosSemidef := by
      rw [blockNeuCov_eq_inv hM hm Λ]; exact (blockNeuPrec_posDef hM hm Λ).inv.posSemidef
    (gaussianMeasureOfCov (blockNeuCov hM m Λ) hN).map
        (fun φ (Δ : ↥Λ) (loc : Fin M × Fin M) => φ ((unionUnitSquaresEquiv hM Λ).symm (Δ, loc))) =
      Measure.pi fun _ : ↥Λ => sqNeuGFFMeasure m M := by
  intro hN
  let e := unionUnitSquaresEquiv hM Λ
  let Φ : (↥(unionUnitSquares M Λ) → ℝ) → (↥Λ → Fin M × Fin M → ℝ) :=
    fun φ Δ loc => φ (e.symm (Δ, loc))
  have hΦm : Measurable Φ :=
    measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let U : (↥Λ → Fin M × Fin M → ℝ) ≃ₜ (↥Λ × (Fin M × Fin M) → ℝ) :=
    { toFun := Function.uncurry
      invFun := Function.curry
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)
      continuous_invFun := continuous_pi fun Δ => continuous_pi fun loc => continuous_apply (Δ, loc) }
  have : IsProbabilityMeasure ((gaussianMeasureOfCov (blockNeuCov hM m Λ) hN).map Φ) :=
    Measure.isProbabilityMeasure_map hΦm.aemeasurable
  have : IsProbabilityMeasure (((gaussianMeasureOfCov (blockNeuCov hM m Λ) hN).map Φ).map U) :=
    Measure.isProbabilityMeasure_map U.continuous.measurable.aemeasurable
  have : IsProbabilityMeasure ((Measure.pi fun _ : ↥Λ => sqNeuGFFMeasure m M).map U) :=
    Measure.isProbabilityMeasure_map U.continuous.measurable.aemeasurable
  suffices hU : ((gaussianMeasureOfCov (blockNeuCov hM m Λ) hN).map Φ).map U =
      (Measure.pi fun _ : ↥Λ => sqNeuGFFMeasure m M).map U by
    have h1 := congrArg (Measure.map U.symm) hU
    rw [Measure.map_map U.symm.continuous.measurable U.continuous.measurable,
      Measure.map_map U.symm.continuous.measurable U.continuous.measurable] at h1
    simpa [Function.comp_def] using h1
  refine measure_pi_ext_of_exp_I fun a => ?_
  rw [Measure.map_map U.continuous.measurable hΦm,
    integral_map (U.continuous.measurable.comp hΦm).aemeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable,
    integral_map U.continuous.measurable.aemeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable]
  let a' : ↥(unionUnitSquares M Λ) → ℝ := fun x => a (e x)
  have hLHS : ∫ φ, Complex.exp (((∑ p : ↥Λ × (Fin M × Fin M), a p * U (Φ φ) p : ℝ) : ℂ) * Complex.I)
        ∂gaussianMeasureOfCov (blockNeuCov hM m Λ) hN =
      Complex.exp (-((∑ Δ : ↥Λ, (fun loc => a (Δ, loc)) ⬝ᵥ (sqNeuCov M m *ᵥ fun loc => a (Δ, loc)) : ℝ) : ℂ) / 2) := by
    have hsum : ∀ φ, ∑ p : ↥Λ × (Fin M × Fin M), a p * U (Φ φ) p =
        ∑ x : ↥(unionUnitSquares M Λ), a' x * φ x := fun φ =>
      (Fintype.sum_equiv e _ _ fun x => by
        change a (e x) * φ x = a (e x) * φ (e.symm (e x))
        rw [e.symm_apply_apply]).symm
    simp_rw [hsum, gaussianMeasureOfCov_integral_exp_I]
    congr 2; congr 1; apply congrArg Complex.ofReal
    simp only [dotProduct, Matrix.mulVec, blockNeuCov, Matrix.of_apply]
    rw [Fintype.sum_equiv e _ (fun p : ↥Λ × (Fin M × Fin M) =>
      a p * ∑ q : ↥Λ × (Fin M × Fin M), (if p.1.1 = q.1.1 then sqNeuCov M m p.2 q.2 else 0) * a q)
      (fun x => by
        dsimp only [a']; congr 1
        exact Fintype.sum_equiv e _ _ fun y => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Δ _ => Finset.sum_congr rfl fun loc₁ _ => ?_
    congr 1; rw [Fintype.sum_prod_type, Finset.sum_eq_single Δ
      (fun Δ' _ hne => Finset.sum_eq_zero fun _ _ => by
        rw [if_neg (fun h => hne (Subtype.ext h.symm)), zero_mul])
      (fun h => (h (Finset.mem_univ _)).elim)]; simp
  have hRHS : ∫ ψ, Complex.exp (((∑ p : ↥Λ × (Fin M × Fin M), a p * U ψ p : ℝ) : ℂ) * Complex.I)
        ∂(Measure.pi fun _ : ↥Λ => sqNeuGFFMeasure m M) =
      Complex.exp (-((∑ Δ : ↥Λ, (fun loc => a (Δ, loc)) ⬝ᵥ (sqNeuCov M m *ᵥ fun loc => a (Δ, loc)) : ℝ) : ℂ) / 2) := by
    have hprod : (fun ψ : ↥Λ → Fin M × Fin M → ℝ =>
          Complex.exp (((∑ p : ↥Λ × (Fin M × Fin M), a p * U ψ p : ℝ) : ℂ) * Complex.I)) =
        fun ψ => ∏ Δ : ↥Λ, Complex.exp (((∑ loc : Fin M × Fin M, a (Δ, loc) * ψ Δ loc : ℝ) : ℂ) * Complex.I) :=
      funext fun ψ => by
        rw [← Complex.exp_sum, Fintype.sum_prod_type]; congr 1; push_cast; rw [Finset.sum_mul]; rfl
    rw [hprod, integral_fintype_prod_eq_prod (E := fun _ : ↥Λ => Fin M × Fin M → ℝ)
      (f := fun (Δ : ↥Λ) (ψ : Fin M × Fin M → ℝ) =>
        Complex.exp (((∑ loc : Fin M × Fin M, a (Δ, loc) * ψ loc : ℝ) : ℂ) * Complex.I))]
    simp_rw [sqNeuGFFMeasure_eq_gaussianMeasureOfCov hM hm, gaussianMeasureOfCov_integral_exp_I,
      ← Complex.exp_sum]
    congr 1; rw [← Finset.sum_div, Finset.sum_neg_distrib, Complex.ofReal_sum]
  dsimp only [Function.comp_apply]; rw [hLHS, hRHS]

end

end SymmetryPhysics.QFT2D.Phi42D
