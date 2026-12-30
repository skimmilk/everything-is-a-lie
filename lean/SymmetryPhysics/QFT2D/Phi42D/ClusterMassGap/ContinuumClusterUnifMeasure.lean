/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterFaaDiBruno

/-!
# Uniform Unit-Square Measures and Weighted Hafnian Row-Sum Bound

Provides the measure-theoretic and combinatorial preliminaries for doubled-graph `L²(μ_C)` bounds:

1. **Unit-square uniform probability measures (`sqUnifMeasure`):**
   bridges `((M : ℝ)⁻¹)^2 * ∑_{x ∈ Δ}` to `MeasureTheory.integral` and `Measure.pi`, with
   exact `L⁴` bounds (`freeLatticeGreen_sqUnif_l4_le`, `wickShift_sqUnif_l4_le`) and auxiliary
   `L⁴` norm wrappers (`sqLocL4`, `sqPairL4`).
2. **Weighted Hafnian row-sum bound (`matchingWeight_mul_weights`, `weighted_hafnian_le`):**
   factors out arbitrary positive leg weights `α i > 0` before applying `hafnian_le_rowSum_pow`,
   canceling square multiplicities inside the row sum.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Unit-Square Uniform Probability Measures and `L⁴` Kernel Bounds -/

/-- Subtype `Finset` of sites in `unionUnitSquares M Λ₀` belonging to unit square `Δ`. -/
def sqSitesSub (M : ℕ) (Λ₀ : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ) : Finset ↥(unionUnitSquares M Λ₀) :=
  Finset.univ.filter fun x => sqOf M x.1 = Δ

theorem card_sqSitesSub {M : ℕ} (hM : 1 ≤ M) {Λ₀ : Finset (ℤ × ℤ)} {Δ : ℤ × ℤ} (hΔ : Δ ∈ Λ₀) :
    (sqSitesSub M Λ₀ Δ).card = M ^ 2 := by
  rw [← card_unitSquareSites M Δ]
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    have hsq : sqOf M x.1 = Δ := (Finset.mem_filter.mp hx).2
    simpa [hsq] using mem_unitSquareSites_of_sqOf hM x.1
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro z hz
    exact ⟨⟨z, Finset.mem_biUnion.mpr ⟨Δ, hΔ, hz⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, sqOf_eq_of_mem_unitSquareSites hM hz⟩, rfl⟩

/-- Uniform probability measure on the `M²` sites of unit square `Δ` inside `↥(unionUnitSquares M Λ₀)`. -/
def sqUnifMeasure (M : ℕ) (Λ₀ : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ) :
    Measure ↥(unionUnitSquares M Λ₀) :=
  (((M ^ 2 : ℕ) : ℝ≥0∞)⁻¹) • ∑ x ∈ sqSitesSub M Λ₀ Δ, Measure.dirac x

theorem isProbabilityMeasure_sqUnifMeasure {M : ℕ} (hM : 1 ≤ M) {Λ₀ : Finset (ℤ × ℤ)}
    {Δ : ℤ × ℤ} (hΔ : Δ ∈ Λ₀) : IsProbabilityMeasure (sqUnifMeasure M Λ₀ Δ) := by
  constructor
  unfold sqUnifMeasure
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one, card_sqSitesSub hM hΔ, smul_eq_mul]
  have hne : ((M ^ 2 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  exact ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)

theorem integral_sqUnifMeasure (M : ℕ) (Λ₀ : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ)
    (f : ↥(unionUnitSquares M Λ₀) → ℝ) :
    ∫ x, f x ∂sqUnifMeasure M Λ₀ Δ =
      ((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥(unionUnitSquares M Λ₀), if sqOf M x.1 = Δ then f x else 0 := by
  unfold sqUnifMeasure
  rw [integral_smul_measure, integral_finsetSum_measure (fun x _ => integrable_dirac (by simp))]
  simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_inv, Nat.cast_pow, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, inv_pow, sqSitesSub, Finset.sum_filter]

theorem integral_sqUnifMeasure_prod {M : ℕ} (hM : 1 ≤ M) {Λ₀ : Finset (ℤ × ℤ)}
    {Δ₁ Δ₂ : ℤ × ℤ} (hΔ₁ : Δ₁ ∈ Λ₀) (hΔ₂ : Δ₂ ∈ Λ₀)
    (F : ↥(unionUnitSquares M Λ₀) → ↥(unionUnitSquares M Λ₀) → ℝ) :
    ∫ p : ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀), F p.1 p.2
        ∂((sqUnifMeasure M Λ₀ Δ₁).prod (sqUnifMeasure M Λ₀ Δ₂)) =
      ((M : ℝ)⁻¹) ^ 4 * ∑ x ∈ sqSitesSub M Λ₀ Δ₁, ∑ y ∈ sqSitesSub M Λ₀ Δ₂, F x y := by
  have := isProbabilityMeasure_sqUnifMeasure hM hΔ₁
  have := isProbabilityMeasure_sqUnifMeasure hM hΔ₂
  have hint : Integrable (fun p : ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀) => F p.1 p.2)
      ((sqUnifMeasure M Λ₀ Δ₁).prod (sqUnifMeasure M Λ₀ Δ₂)) :=
    Integrable.of_finite
  rw [integral_prod _ hint]
  simp_rw [integral_sqUnifMeasure M Λ₀ Δ₂]
  rw [integral_sqUnifMeasure M Λ₀ Δ₁]
  have hite : ∀ x : ↥(unionUnitSquares M Λ₀),
      (if sqOf M x.1 = Δ₁ then ((M : ℝ)⁻¹) ^ 2 * ∑ y : ↥(unionUnitSquares M Λ₀), if sqOf M y.1 = Δ₂ then F x y else 0 else 0) =
      ((M : ℝ)⁻¹) ^ 2 * if sqOf M x.1 = Δ₁ then ∑ y : ↥(unionUnitSquares M Λ₀), if sqOf M y.1 = Δ₂ then F x y else 0 else 0 := by
    intro x; split_ifs <;> ring
  simp_rw [hite, ← Finset.mul_sum, sqSitesSub, Finset.sum_filter]
  ring

theorem integral_pi_sqUnifMeasure {M : ℕ} (hM : 1 ≤ M) (Λ₀ : Finset (ℤ × ℤ)) :
    ∀ {nV : ℕ} (sqV : Fin nV → ℤ × ℤ), (∀ v, sqV v ∈ Λ₀) →
      ∀ (f : (Fin nV → ↥(unionUnitSquares M Λ₀)) → ℝ),
        ∫ x : Fin nV → ↥(unionUnitSquares M Λ₀), f x
            ∂Measure.pi (fun v => sqUnifMeasure M Λ₀ (sqV v)) =
          (((M : ℝ)⁻¹) ^ 2) ^ nV *
            ∑ x : Fin nV → ↥(unionUnitSquares M Λ₀),
              if ∀ v : Fin nV, sqOf M (x v).1 = sqV v then f x else 0
  | 0, sqV, _, f => by
    have : ∀ v : Fin 0, IsProbabilityMeasure (sqUnifMeasure M Λ₀ (sqV v)) := fun v => Fin.elim0 v
    rw [Fintype.sum_unique, if_pos (fun v => Fin.elim0 v), pow_zero, one_mul]
    have hconst : f = fun _ => f default := funext fun x => congrArg f (Subsingleton.elim x default)
    rw [hconst, integral_const]; simp
  | nV + 1, sqV, hsqV, f => by
    have : ∀ v : Fin (nV + 1), IsProbabilityMeasure (sqUnifMeasure M Λ₀ (sqV v)) :=
      fun v => isProbabilityMeasure_sqUnifMeasure hM (hsqV v)
    let ν : Fin (nV + 1) → Measure ↥(unionUnitSquares M Λ₀) := fun v => sqUnifMeasure M Λ₀ (sqV v)
    let ν' : Fin nV → Measure ↥(unionUnitSquares M Λ₀) := fun v => ν v.succ
    have hmp := (measurePreserving_piFinSuccAbove ν 0).symm
    have h1 : ∫ x : Fin (nV + 1) → ↥(unionUnitSquares M Λ₀), f x ∂Measure.pi ν =
        ∫ p : ↥(unionUnitSquares M Λ₀) × (Fin nV → ↥(unionUnitSquares M Λ₀)),
          f (Fin.cons p.1 p.2) ∂((ν 0).prod (Measure.pi ν')) := by
      have hcomp := hmp.integral_comp' (g := f)
      have hν' : (fun j : Fin nV => ν ((0 : Fin (nV + 1)).succAbove j)) = ν' := funext fun _ => rfl
      rw [hν'] at hcomp
      refine hcomp.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_))
      dsimp only; congr 1; funext v; cases v using Fin.cases <;> simp
    rw [h1, integral_prod _ Integrable.of_finite]
    have hih : ∀ a : ↥(unionUnitSquares M Λ₀),
        ∫ b : Fin nV → ↥(unionUnitSquares M Λ₀), f (Fin.cons a b) ∂Measure.pi ν' =
          (((M : ℝ)⁻¹) ^ 2) ^ nV * ∑ b : Fin nV → ↥(unionUnitSquares M Λ₀),
            if ∀ v : Fin nV, sqOf M (b v).1 = sqV v.succ then f (Fin.cons a b) else 0 := fun a =>
      integral_pi_sqUnifMeasure hM Λ₀ (fun v => sqV v.succ) (fun v => hsqV v.succ) (fun b => f (Fin.cons a b))
    simp_rw [hih]
    rw [integral_sqUnifMeasure M Λ₀ (sqV 0)]
    have hpull : ∀ a : ↥(unionUnitSquares M Λ₀),
        (if sqOf M a.1 = sqV 0 then (((M : ℝ)⁻¹) ^ 2) ^ nV *
            ∑ b : Fin nV → ↥(unionUnitSquares M Λ₀),
              if ∀ v : Fin nV, sqOf M (b v).1 = sqV v.succ then f (Fin.cons a b) else 0
          else 0) =
        (((M : ℝ)⁻¹) ^ 2) ^ nV *
          if sqOf M a.1 = sqV 0 then
            ∑ b : Fin nV → ↥(unionUnitSquares M Λ₀),
              if ∀ v : Fin nV, sqOf M (b v).1 = sqV v.succ then f (Fin.cons a b) else 0
          else 0 := fun a => by split_ifs <;> ring
    simp_rw [hpull, ← Finset.mul_sum, pow_succ', ← mul_assoc]
    congr 1
    have hsum_ite : (∑ a : ↥(unionUnitSquares M Λ₀),
        if sqOf M a.1 = sqV 0 then
          ∑ b : Fin nV → ↥(unionUnitSquares M Λ₀),
            if ∀ v : Fin nV, sqOf M (b v).1 = sqV v.succ then f (Fin.cons a b) else 0
        else 0) =
      ∑ p : ↥(unionUnitSquares M Λ₀) × (Fin nV → ↥(unionUnitSquares M Λ₀)),
        if sqOf M p.1.1 = sqV 0 ∧ ∀ v : Fin nV, sqOf M (p.2 v).1 = sqV v.succ then
          f (Fin.cons p.1 p.2)
        else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h0 : sqOf M a.1 = sqV 0
      · rw [if_pos h0]; exact Finset.sum_congr rfl fun b _ => by simp [h0]
      · rw [if_neg h0]; exact (Finset.sum_eq_zero fun b _ => if_neg fun h => h0 h.1).symm
    rw [hsum_ite]
    let e : (↥(unionUnitSquares M Λ₀) × (Fin nV → ↥(unionUnitSquares M Λ₀))) ≃
        (Fin (nV + 1) → ↥(unionUnitSquares M Λ₀)) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, fun i => x i.succ)
        left_inv := fun p => Prod.ext (by simp) (funext fun i => by simp)
        right_inv := fun x => funext fun v => by cases v using Fin.cases <;> simp }
    refine Fintype.sum_equiv e _ _ fun p => ?_
    have he_apply : e p = Fin.cons p.1 p.2 := rfl
    rw [he_apply]
    have hcond : (sqOf M p.1.1 = sqV 0 ∧ ∀ v : Fin nV, sqOf M (p.2 v).1 = sqV v.succ) ↔
        (∀ v : Fin (nV + 1), sqOf M ((Fin.cons (α := fun _ => ↥(unionUnitSquares M Λ₀)) p.1 p.2) v).1 = sqV v) := by
      constructor
      · rintro ⟨h0, hs⟩ v
        cases v using Fin.cases with
        | zero => simpa using h0
        | succ i => simpa using hs i
      · intro h
        exact ⟨by simpa using h 0, fun i => by simpa using h i.succ⟩
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h3) h1
    · rfl

theorem freeLatticeGreen_sqUnif_l4_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) {Λ₀ : Finset (ℤ × ℤ)} {Δ₁ Δ₂ : ℤ × ℤ}
    (hΔ₁ : Δ₁ ∈ Λ₀) (hΔ₂ : Δ₂ ∈ Λ₀) :
    (∫ p : ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀),
        (freeLatticeGreen (M : ℝ)⁻¹ m (p.1.1 - p.2.1)) ^ 4
        ∂((sqUnifMeasure M Λ₀ Δ₁).prod (sqUnifMeasure M Λ₀ Δ₂))) ^ ((1 : ℝ) / 4) ≤
      (freeGreenSqL4Const / Real.sqrt m) * Real.exp (-(m / 8) * (gridDist Δ₁ Δ₂ : ℝ)) := by
  rw [integral_sqUnifMeasure_prod hM hΔ₁ hΔ₂ (F := fun x y => (freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1)) ^ 4)]
  have hsum : ∑ x ∈ sqSitesSub M Λ₀ Δ₁, ∑ y ∈ sqSitesSub M Λ₀ Δ₂,
        (freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1)) ^ 4 =
      ∑ x ∈ unitSquareSites M Δ₁, ∑ y ∈ unitSquareSites M Δ₂,
        (freeLatticeGreen (M : ℝ)⁻¹ m (x - y)) ^ 4 := by
    refine Finset.sum_bij (fun x _ => x.1)
      (fun x hx => by simpa [(Finset.mem_filter.mp hx).2] using mem_unitSquareSites_of_sqOf hM x.1)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun z hz => ⟨⟨z, Finset.mem_biUnion.mpr ⟨Δ₁, hΔ₁, hz⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, sqOf_eq_of_mem_unitSquareSites hM hz⟩, rfl⟩)
      fun x _ => ?_
    exact Finset.sum_bij (fun y _ => y.1)
      (fun y hy => by simpa [(Finset.mem_filter.mp hy).2] using mem_unitSquareSites_of_sqOf hM y.1)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun z hz => ⟨⟨z, Finset.mem_biUnion.mpr ⟨Δ₂, hΔ₂, hz⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, sqOf_eq_of_mem_unitSquareSites hM hz⟩, rfl⟩)
      fun _ _ => rfl
  rw [hsum]
  exact freeLatticeGreen_unitSquare_l4_le hM hm1 hmδ Δ₁ Δ₂

theorem wickShift_sqUnif_l4_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) {Λ₀ : Finset (ℤ × ℤ)} {Δ : ℤ × ℤ} (hΔ : Δ ∈ Λ₀) :
    (∫ x : ↥(unionUnitSquares M Λ₀),
        |latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1| ^ 4
        ∂sqUnifMeasure M Λ₀ Δ) ^ ((1 : ℝ) / 4) ≤
      wickShiftL4Const ^ ((1 : ℝ) / 4) / m ^ ((1 : ℝ) / 4) := by
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  rw [integral_sqUnifMeasure M Λ₀ Δ]
  have hsum : (∑ x : ↥(unionUnitSquares M Λ₀),
      if sqOf M x.1 = Δ then |latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1| ^ 4 else 0) =
      ∑ x ∈ unitSquareSites M Δ, (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x) ^ 4 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ => x.1)
      (fun x hx => by simpa [(Finset.mem_filter.mp hx).2] using mem_unitSquareSites_of_sqOf hM x.1)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun z hz => ⟨⟨z, Finset.mem_biUnion.mpr ⟨Δ, hΔ, hz⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, sqOf_eq_of_mem_unitSquareSites hM hz⟩, rfl⟩)
      fun x _ => by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [hsum]
  have hbd := singleSquare_wickShift_l4_le hM hm1 hmδ Δ (Finset.subset_biUnion_of_mem (unitSquareSites M) hΔ)
  have hnn : 0 ≤ ((M : ℝ)⁻¹) ^ 2 * ∑ x ∈ unitSquareSites M Δ,
      (latticeWickShift (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x) ^ 4 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
  have hpow := Real.rpow_le_rpow hnn hbd (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
  rwa [Real.div_rpow (le_of_lt (by positivity [wickShiftL4Const_pos])) hm.le] at hpow

/-! ### 2. Weighted Hafnian Row-Sum Bound -/

theorem matchingWeight_mul_weights {k : ℕ} (K : Fin (2 * k) → Fin (2 * k) → ℝ)
    {α : Fin (2 * k) → ℝ} (hα : ∀ i, α i ≠ 0) (σ : FPFInvolution k) :
    matchingWeight K σ =
      (∏ i : Fin (2 * k), α i) * matchingWeight (fun i j => K i j / (α i * α j)) σ := by
  let S := Finset.univ.filter (fun i : Fin (2 * k) => i < σ.1 i)
  have hprod_α : (∏ i : Fin (2 * k), α i) = ∏ i ∈ S, (α i * α (σ.1 i)) := by
    rw [Finset.prod_mul_distrib]
    have hdisj : Disjoint S (S.image σ.1) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
      have h1 : σ.1 y < y := by simpa [σ.2.1 y] using (Finset.mem_filter.mp hx1).2
      have h2 : y < σ.1 y := (Finset.mem_filter.mp hy).2
      exact lt_asymm h1 h2
    have hunion : S ∪ S.image σ.1 = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, S, iff_true]
      rcases lt_or_gt_of_ne (σ.2.2 x).symm with h | h
      · exact Or.inl h
      · exact Or.inr ⟨σ.1 x, by simpa [σ.2.1 x] using h, σ.2.1 x⟩
    rw [← hunion, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => σ.1.injective h)]
  unfold matchingWeight
  rw [hprod_α, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := hα i; have h2 := hα (σ.1 i)
  field_simp [h1, h2]

theorem weighted_hafnian_le {k : ℕ} {K : Fin (2 * k) → Fin (2 * k) → ℝ}
    {α : Fin (2 * k) → ℝ} {S : ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hα : ∀ i, 0 < α i) (hS : 0 ≤ S)
    (hrow : ∀ i, ∑ j, K i j / (α i * α j) ≤ S) :
    ∑ σ : FPFInvolution k, matchingWeight K σ ≤ (∏ i : Fin (2 * k), α i) * S ^ k := by
  have hrew : (∑ σ : FPFInvolution k, matchingWeight K σ) =
      (∏ i : Fin (2 * k), α i) * ∑ σ : FPFInvolution k, matchingWeight (fun i j => K i j / (α i * α j)) σ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => matchingWeight_mul_weights K (fun i => (hα i).ne') σ
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => (hα i).le)
  exact hafnian_le_rowSum_pow (fun i j => div_nonneg (hK i j) (mul_nonneg (hα i).le (hα j).le)) hS hrow

/-! ### 3. Doubled-Graph `L²(μ_C)` Master Inequality -/

/-- Auxiliary `L⁴` norm of a local site weight on square `Δ`. -/
def sqLocL4 (M : ℕ) (Λ₀ : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ)
    (f : ↥(unionUnitSquares M Λ₀) → ℝ) : ℝ :=
  (∫ x : ↥(unionUnitSquares M Λ₀), |f x| ^ 4 ∂sqUnifMeasure M Λ₀ Δ) ^ ((1 : ℝ) / 4)

/-- Auxiliary `L⁴` norm of a pair kernel on squares `Δ₁ × Δ₂`. -/
def sqPairL4 (M : ℕ) (Λ₀ : Finset (ℤ × ℤ)) (Δ₁ Δ₂ : ℤ × ℤ)
    (K : ↥(unionUnitSquares M Λ₀) → ↥(unionUnitSquares M Λ₀) → ℝ) : ℝ :=
  (∫ p : ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀), |K p.1 p.2| ^ 4
    ∂((sqUnifMeasure M Λ₀ Δ₁).prod (sqUnifMeasure M Λ₀ Δ₂))) ^ ((1 : ℝ) / 4)

theorem sqLocL4_nonneg (M : ℕ) (Λ₀ : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ)
    (f : ↥(unionUnitSquares M Λ₀) → ℝ) : 0 ≤ sqLocL4 M Λ₀ Δ f :=
  Real.rpow_nonneg (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) 4) _

theorem sqPairL4_nonneg (M : ℕ) (Λ₀ : Finset (ℤ × ℤ)) (Δ₁ Δ₂ : ℤ × ℤ)
    (K : ↥(unionUnitSquares M Λ₀) → ↥(unionUnitSquares M Λ₀) → ℝ) : 0 ≤ sqPairL4 M Λ₀ Δ₁ Δ₂ K :=
  Real.rpow_nonneg (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) 4) _

end

end SymmetryPhysics.QFT2D.Phi42D
