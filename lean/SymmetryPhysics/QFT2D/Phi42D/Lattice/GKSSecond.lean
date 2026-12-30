/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.GKSDuplicate
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Griffiths–Kelly–Sherman Second Inequality (GKS-II)

Proves the **Griffiths–Kelly–Sherman second correlation inequality (`gks2_cov_nonneg`)** for
finite-dimensional ferromagnetic spin/field measures
`dμ_J(x) = Z_J⁻¹ exp (∑_{i, j} J_{i j} x_i x_j) ∏_i dν_i(x_i)`
with `J_{i j} ≥ 0` and even single-site probability measures `ν_i` satisfying `FerroIntegrable ν J`:
for every pair of multi-indices `α, β : ι → ℕ`,
`⟨x^(α + β)⟩_J - ⟨x^α⟩_J ⟨x^β⟩_J ≥ 0`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Evaluation of a formal finite linear combination of `(u, v)`-monomials. -/
def uvPolyEval {ι : Type*} [Fintype ι]
    (L : List (ℝ × (ι → ℕ) × (ι → ℕ))) (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  (L.map fun t => t.1 * (monomial t.2.1 (uvSum p) * monomial t.2.2 (uvDiff p))).sum

/-- A function on duplicate configurations `(x, y)` is a nonnegative linear combination of
`(u, v)`-monomials `u^γ v^δ`. -/
def IsPosUVPoly {ι : Type*} [Fintype ι] (F : ((ι → ℝ) × (ι → ℝ)) → ℝ) : Prop :=
  ∃ L : List (ℝ × (ι → ℕ) × (ι → ℕ)), (∀ t ∈ L, 0 ≤ t.1) ∧ ∀ p, F p = uvPolyEval L p

private lemma isPosUVPoly_zero {ι : Type*} [Fintype ι] :
    IsPosUVPoly (fun _ : (ι → ℝ) × (ι → ℝ) => (0 : ℝ)) :=
  ⟨[], fun _ h => absurd h (List.not_mem_nil), fun _ => by simp [uvPolyEval]⟩

private lemma isPosUVPoly_const {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) :
    IsPosUVPoly (fun _ : (ι → ℝ) × (ι → ℝ) => c) :=
  ⟨[(c, 0, 0)], fun t ht => by rw [List.mem_singleton.mp ht]; exact hc, fun _ => by simp [uvPolyEval]⟩

private lemma isPosUVPoly_add {ι : Type*} [Fintype ι] {F G : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    (hF : IsPosUVPoly F) (hG : IsPosUVPoly G) : IsPosUVPoly (fun p => F p + G p) := by
  obtain ⟨L₁, hL₁, hE₁⟩ := hF; obtain ⟨L₂, hL₂, hE₂⟩ := hG
  refine ⟨L₁ ++ L₂, fun t ht => (List.mem_append.mp ht).elim (hL₁ t) (hL₂ t), fun p => ?_⟩
  simp only [uvPolyEval, List.map_append, List.sum_append, hE₁ p, hE₂ p]

private lemma isPosUVPoly_smul {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c)
    {F : ((ι → ℝ) × (ι → ℝ)) → ℝ} (hF : IsPosUVPoly F) : IsPosUVPoly (fun p => c * F p) := by
  obtain ⟨L, hL, hE⟩ := hF
  refine ⟨L.map fun t => (c * t.1, t.2), fun t ht => ?_, fun p => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht; exact mul_nonneg hc (hL s hs)
  · dsimp only; rw [hE p]; clear hL hE
    simp only [uvPolyEval, List.map_map]
    induction L with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, Function.comp_apply, List.sum_cons, mul_add, ih]; ring

private lemma isPosUVPoly_mul {ι : Type*} [Fintype ι] {F G : ((ι → ℝ) × (ι → ℝ)) → ℝ}
    (hF : IsPosUVPoly F) (hG : IsPosUVPoly G) : IsPosUVPoly (fun p => F p * G p) := by
  obtain ⟨L₁, hL₁, hE₁⟩ := hF; obtain ⟨L₂, hL₂, hE₂⟩ := hG
  refine ⟨L₁.flatMap fun t₁ => L₂.map fun t₂ => (t₁.1 * t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2 + t₂.2.2),
    fun t ht => ?_, fun p => ?_⟩
  · obtain ⟨t₁, ht₁, ht'⟩ := List.mem_flatMap.mp ht
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp ht'
    exact mul_nonneg (hL₁ t₁ ht₁) (hL₂ t₂ ht₂)
  · dsimp only; rw [hE₁ p, hE₂ p]; clear hL₁ hE₁ hL₂ hE₂
    simp only [uvPolyEval]
    induction L₁ with
    | nil => simp
    | cons a l ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          add_mul, ih]
        congr 1; rw [List.map_map]
        clear ih l
        induction L₂ with
        | nil => simp
        | cons b m ihm =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, mul_add, ihm, monomial_add]; ring

private lemma isPosUVPoly_finsetSum {ι α : Type*} [Fintype ι] (s : Finset α)
    (F : α → ((ι → ℝ) × (ι → ℝ)) → ℝ) (hF : ∀ a ∈ s, IsPosUVPoly (F a)) :
    IsPosUVPoly (fun p => ∑ a ∈ s, F a p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPosUVPoly_zero
  | @insert a s ha ih =>
      rw [show (fun p => ∑ b ∈ insert a s, F b p) = fun p => F a p + ∑ b ∈ s, F b p from
        funext fun p => Finset.sum_insert ha]
      exact isPosUVPoly_add (hF a (Finset.mem_insert_self a s))
        (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

private lemma isPosUVPoly_coord_pow_add_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (k : ℕ) :
    IsPosUVPoly (fun p : (ι → ℝ) × (ι → ℝ) => (p.1 i) ^ k + (p.2 i) ^ k) ∧
    IsPosUVPoly (fun p : (ι → ℝ) × (ι → ℝ) => (p.1 i) ^ k - (p.2 i) ^ k) := by
  have hsingle : ∀ (c : ℝ) (a b : ℕ), 0 ≤ c →
      IsPosUVPoly (fun p : (ι → ℝ) × (ι → ℝ) => c * ((uvSum p i) ^ a * (uvDiff p i) ^ b)) := fun c a b hc => by
    refine ⟨[(c, Pi.single i a, Pi.single i b)],
      fun t ht => by rw [List.mem_singleton.mp ht]; exact hc, fun p => ?_⟩
    simp only [uvPolyEval, List.map_singleton, List.sum_singleton]
    have hm : ∀ (m : ℕ) (z : ι → ℝ), monomial (Pi.single i m) z = (z i) ^ m := fun m z => by
      unfold monomial; rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hm a, hm b]
  have hsum : ∀ (sgn : ℝ), (∀ j : ℕ, 0 ≤ 1 + sgn * (-1 : ℝ) ^ j) →
      IsPosUVPoly (fun p : (ι → ℝ) × (ι → ℝ) => (p.1 i) ^ k + sgn * (p.2 i) ^ k) := fun sgn hsgn => by
    have hEq : (fun p : (ι → ℝ) × (ι → ℝ) => (p.1 i) ^ k + sgn * (p.2 i) ^ k) =
        fun p => ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * (1 + sgn * (-1 : ℝ) ^ j)) *
            ((uvSum p i) ^ (k - j) * (uvDiff p i) ^ j) := by
      ext p
      have h1 : p.1 i = uvDiff p i + uvSum p i := by unfold uvSum uvDiff; ring
      have h2 : p.2 i = -(uvDiff p i) + uvSum p i := by unfold uvSum uvDiff; ring
      rw [h1, h2, add_pow, add_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_eq_neg_one_mul, mul_pow]; ring
    rw [hEq]
    exact isPosUVPoly_finsetSum (Finset.range (k + 1)) _ fun j _ =>
      hsingle _ (k - j) j (mul_nonneg (Nat.cast_nonneg _) (hsgn j))
  refine ⟨?_, ?_⟩
  · simpa only [one_mul] using hsum 1 fun j => by
      rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> norm_num
  · rw [show (fun p : (ι → ℝ) × (ι → ℝ) => (p.1 i) ^ k - (p.2 i) ^ k) =
        fun p => (p.1 i) ^ k + (-1 : ℝ) * (p.2 i) ^ k from funext fun _ => by ring]
    exact hsum (-1) fun j => by
      rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> norm_num

private lemma isPosUVPoly_prod_add_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℕ) (s : Finset ι) :
    IsPosUVPoly (fun p : (ι → ℝ) × (ι → ℝ) =>
        (∏ i ∈ s, (p.1 i) ^ (α i)) + (∏ i ∈ s, (p.2 i) ^ (α i))) ∧
    IsPosUVPoly (fun p : (ι → ℝ) × (ι → ℝ) =>
        (∏ i ∈ s, (p.1 i) ^ (α i)) - (∏ i ∈ s, (p.2 i) ^ (α i))) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, sub_self]
      exact ⟨isPosUVPoly_const (by norm_num), isPosUVPoly_zero⟩
  | @insert a s ha ih =>
      obtain ⟨hAp, hAm⟩ := isPosUVPoly_coord_pow_add_sub a (α a)
      obtain ⟨hSp, hSm⟩ := ih
      constructor
      · rw [show (fun p : (ι → ℝ) × (ι → ℝ) =>
            (∏ i ∈ insert a s, (p.1 i) ^ (α i)) + (∏ i ∈ insert a s, (p.2 i) ^ (α i))) =
            fun p => (1 / 2 : ℝ) *
              (((p.1 a) ^ (α a) + (p.2 a) ^ (α a)) *
                  ((∏ i ∈ s, (p.1 i) ^ (α i)) + (∏ i ∈ s, (p.2 i) ^ (α i))) +
               ((p.1 a) ^ (α a) - (p.2 a) ^ (α a)) *
                  ((∏ i ∈ s, (p.1 i) ^ (α i)) - (∏ i ∈ s, (p.2 i) ^ (α i)))) from
          funext fun p => by rw [Finset.prod_insert ha, Finset.prod_insert ha]; ring]
        exact isPosUVPoly_smul (by norm_num) (isPosUVPoly_add (isPosUVPoly_mul hAp hSp) (isPosUVPoly_mul hAm hSm))
      · rw [show (fun p : (ι → ℝ) × (ι → ℝ) =>
            (∏ i ∈ insert a s, (p.1 i) ^ (α i)) - (∏ i ∈ insert a s, (p.2 i) ^ (α i))) =
            fun p => (1 / 2 : ℝ) *
              (((p.1 a) ^ (α a) + (p.2 a) ^ (α a)) *
                  ((∏ i ∈ s, (p.1 i) ^ (α i)) - (∏ i ∈ s, (p.2 i) ^ (α i))) +
               ((p.1 a) ^ (α a) - (p.2 a) ^ (α a)) *
                  ((∏ i ∈ s, (p.1 i) ^ (α i)) + (∏ i ∈ s, (p.2 i) ^ (α i)))) from
          funext fun p => by rw [Finset.prod_insert ha, Finset.prod_insert ha]; ring]
        exact isPosUVPoly_smul (by norm_num) (isPosUVPoly_add (isPosUVPoly_mul hAp hSm) (isPosUVPoly_mul hAm hSp))

private lemma integral_uvPolyEval_mul_doubleWeight_nonneg {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, SigmaFinite (ν i)]
    (hν_even : ∀ i, (ν i).map Neg.neg = ν i)
    {J : ι → ι → ℝ} (hJ : ∀ i j, 0 ≤ J i j) (hν_int : FerroIntegrable ν J)
    (L : List (ℝ × (ι → ℕ) × (ι → ℕ))) (hL : ∀ t ∈ L, 0 ≤ t.1) :
    0 ≤ ∫ p : (ι → ℝ) × (ι → ℝ), uvPolyEval L p * Real.exp (doubleEnergy J p)
      ∂((Measure.pi ν).prod (Measure.pi ν)) := by
  have hint_list : ∀ m : List (ℝ × (ι → ℕ) × (ι → ℕ)),
      Integrable (fun p : (ι → ℝ) × (ι → ℝ) => uvPolyEval m p * Real.exp (doubleEnergy J p))
        ((Measure.pi ν).prod (Measure.pi ν)) := fun m => by
    induction m with
    | nil => simp [uvPolyEval]
    | cons b k ihk =>
        rw [show (fun p : (ι → ℝ) × (ι → ℝ) => uvPolyEval (b :: k) p * Real.exp (doubleEnergy J p)) =
            fun p => b.1 * (monomial b.2.1 (uvSum p) * monomial b.2.2 (uvDiff p) *
              Real.exp (doubleEnergy J p)) + uvPolyEval k p * Real.exp (doubleEnergy J p) from
          funext fun p => by simp only [uvPolyEval, List.map_cons, List.sum_cons]; ring]
        exact ((integrable_uv_monomial_mul_doubleWeight hν_int b.2.1 b.2.2).const_mul b.1).add ihk
  induction L with
  | nil => simp [uvPolyEval]
  | cons a l ih =>
      rw [show (fun p : (ι → ℝ) × (ι → ℝ) => uvPolyEval (a :: l) p * Real.exp (doubleEnergy J p)) =
          fun p => a.1 * (monomial a.2.1 (uvSum p) * monomial a.2.2 (uvDiff p) *
            Real.exp (doubleEnergy J p)) + uvPolyEval l p * Real.exp (doubleEnergy J p) from
        funext fun p => by simp only [uvPolyEval, List.map_cons, List.sum_cons]; ring]
      rw [integral_add ((integrable_uv_monomial_mul_doubleWeight hν_int a.2.1 a.2.2).const_mul a.1)
        (hint_list l), integral_const_mul]
      exact add_nonneg (mul_nonneg (hL a (List.mem_cons_self ..))
        (integral_uv_monomial_mul_doubleWeight_nonneg hν_even hJ hν_int a.2.1 a.2.2))
        (ih fun t ht => hL t (List.mem_cons_of_mem a ht))

/-- **Griffiths–Kelly–Sherman Second Inequality (`gks2_cov_nonneg`):**
for any finite index set `ι`, ferromagnetic couplings `J i j ≥ 0`, even single-site probability
measures `ν_i` satisfying `FerroIntegrable ν J`, and every pair of multi-indices `α, β : ι → ℕ`,
`0 ≤ ⟨x^(α + β)⟩_J - ⟨x^α⟩_J ⟨x^β⟩_J`. -/
theorem gks2_cov_nonneg {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    (hν_even : ∀ i, (ν i).map Neg.neg = ν i)
    {J : ι → ι → ℝ} (hJ : ∀ i j, 0 ≤ J i j) (hν_int : FerroIntegrable ν J)
    (α β : ι → ℕ) :
    0 ≤ ferroMoment ν J (α + β) - ferroMoment ν J α * ferroMoment ν J β := by
  classical
  have hZpos : 0 < ferroPartition ν J := ferroPartition_pos hν_int
  obtain ⟨L, hL, hE⟩ := isPosUVPoly_mul (isPosUVPoly_prod_add_sub α Finset.univ).2
    (isPosUVPoly_prod_add_sub β Finset.univ).2
  have hnonneg : 0 ≤ ∫ p : (ι → ℝ) × (ι → ℝ),
      (monomial α p.1 - monomial α p.2) * (monomial β p.1 - monomial β p.2) *
        Real.exp (doubleEnergy J p) ∂((Measure.pi ν).prod (Measure.pi ν)) := by
    have hrew : (fun p : (ι → ℝ) × (ι → ℝ) =>
        (monomial α p.1 - monomial α p.2) * (monomial β p.1 - monomial β p.2) *
          Real.exp (doubleEnergy J p)) =
        fun p => uvPolyEval L p * Real.exp (doubleEnergy J p) := funext fun p => by
      have hp := hE p; dsimp only at hp; unfold monomial; rw [hp]
    rw [hrew]
    exact integral_uvPolyEval_mul_doubleWeight_nonneg hν_even hJ hν_int L hL
  have h1 := (integrable_monomial_mul_ferroWeight hν_int (α + β)).mul_prod (integrable_ferroWeight hν_int)
  have h2 := (integrable_monomial_mul_ferroWeight hν_int α).mul_prod (integrable_monomial_mul_ferroWeight hν_int β)
  have h3 := (integrable_monomial_mul_ferroWeight hν_int β).mul_prod (integrable_monomial_mul_ferroWeight hν_int α)
  have h4 := (integrable_ferroWeight hν_int).mul_prod (integrable_monomial_mul_ferroWeight hν_int (α + β))
  have h12 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      (monomial (α + β) p.1 * ferroWeight J p.1) * ferroWeight J p.2 -
      (monomial α p.1 * ferroWeight J p.1) * (monomial β p.2 * ferroWeight J p.2))
      ((Measure.pi ν).prod (Measure.pi ν)) := h1.sub h2
  have h43 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      ferroWeight J p.1 * (monomial (α + β) p.2 * ferroWeight J p.2) -
      (monomial β p.1 * ferroWeight J p.1) * (monomial α p.2 * ferroWeight J p.2))
      ((Measure.pi ν).prod (Measure.pi ν)) := h4.sub h3
  have hsplit : (fun p : (ι → ℝ) × (ι → ℝ) =>
      (monomial α p.1 - monomial α p.2) * (monomial β p.1 - monomial β p.2) *
        Real.exp (doubleEnergy J p)) =
      fun p =>
        ((monomial (α + β) p.1 * ferroWeight J p.1) * ferroWeight J p.2 -
         (monomial α p.1 * ferroWeight J p.1) * (monomial β p.2 * ferroWeight J p.2)) +
        (ferroWeight J p.1 * (monomial (α + β) p.2 * ferroWeight J p.2) -
         (monomial β p.1 * ferroWeight J p.1) * (monomial α p.2 * ferroWeight J p.2)) := by
    ext p; rw [exp_doubleEnergy_eq, monomial_add, monomial_add]; ring
  rw [hsplit, integral_add h12 h43, integral_sub h1 h2, integral_sub h4 h3,
    integral_prod_mul (f := fun x => monomial (α + β) x * ferroWeight J x) (g := ferroWeight J),
    integral_prod_mul (f := fun x => monomial α x * ferroWeight J x) (g := fun y => monomial β y * ferroWeight J y),
    integral_prod_mul (f := ferroWeight J) (g := fun y => monomial (α + β) y * ferroWeight J y),
    integral_prod_mul (f := fun x => monomial β x * ferroWeight J x) (g := fun y => monomial α y * ferroWeight J y)] at hnonneg
  have hnum : 0 ≤ (∫ x, monomial (α + β) x * ferroWeight J x ∂(Measure.pi ν)) * ferroPartition ν J -
      (∫ x, monomial α x * ferroWeight J x ∂(Measure.pi ν)) *
      (∫ x, monomial β x * ferroWeight J x ∂(Measure.pi ν)) := by
    unfold ferroPartition at *; linarith
  rw [ferroMoment, ferroMoment, ferroMoment,
    integral_ferroMeasure_eq hν_int, integral_ferroMeasure_eq hν_int, integral_ferroMeasure_eq hν_int]
  have hdiv : (ferroPartition ν J)⁻¹ * (∫ x, monomial (α + β) x * ferroWeight J x ∂(Measure.pi ν)) -
      ((ferroPartition ν J)⁻¹ * (∫ x, monomial α x * ferroWeight J x ∂(Measure.pi ν))) *
      ((ferroPartition ν J)⁻¹ * (∫ x, monomial β x * ferroWeight J x ∂(Measure.pi ν))) =
      ((∫ x, monomial (α + β) x * ferroWeight J x ∂(Measure.pi ν)) * ferroPartition ν J -
        (∫ x, monomial α x * ferroWeight J x ∂(Measure.pi ν)) *
        (∫ x, monomial β x * ferroWeight J x ∂(Measure.pi ν))) / (ferroPartition ν J) ^ 2 := by
    field_simp [hZpos.ne']
  rw [hdiv]; exact div_nonneg hnum (sq_nonneg _)

/-- Covariance form of GKS-II directly in terms of `monomial α x * monomial β x`. -/
theorem gks2_cov_nonneg_mul {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    (hν_even : ∀ i, (ν i).map Neg.neg = ν i)
    {J : ι → ι → ℝ} (hJ : ∀ i j, 0 ≤ J i j) (hν_int : FerroIntegrable ν J)
    (α β : ι → ℕ) :
    0 ≤ (∫ x, monomial α x * monomial β x ∂(ferroMeasure ν J)) -
      (∫ x, monomial α x ∂(ferroMeasure ν J)) * (∫ x, monomial β x ∂(ferroMeasure ν J)) := by
  have h := gks2_cov_nonneg hν_even hJ hν_int α β
  unfold ferroMoment at h
  simpa only [monomial_add] using h

/-! ### 5. Parametric Differentiation along Interpolated Ferromagnetic Couplings -/

/-- Linear interpolation `J(t) = (1 - t) J₀ + t J₁` between two coupling matrices. -/
def interpCoupling {ι : Type*} (J₀ J₁ : ι → ι → ℝ) (t : ℝ) (i j : ι) : ℝ :=
  (1 - t) * J₀ i j + t * J₁ i j

theorem pairEnergy_interpCoupling {ι : Type*} [Fintype ι]
    (J₀ J₁ : ι → ι → ℝ) (t : ℝ) (x : ι → ℝ) :
    pairEnergy (interpCoupling J₀ J₁ t) x =
      pairEnergy J₀ x + t * pairEnergy (fun i j => J₁ i j - J₀ i j) x := by
  unfold pairEnergy interpCoupling
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem abs_interpCoupling_le {ι : Type*} {J₀ J₁ : ι → ι → ℝ}
    (hJ₀ : ∀ i j, 0 ≤ J₀ i j) (hJle : ∀ i j, J₀ i j ≤ J₁ i j)
    {δ t₀ t : ℝ} (_hδ : 0 < δ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Metric.ball t₀ δ)
    (i j : ι) :
    |interpCoupling J₀ J₁ t i j| ≤ (1 + 2 * δ) * J₁ i j := by
  have hdist : |t - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  have htl : -δ ≤ t := by linarith [(abs_lt.mp hdist).1, ht₀.1]
  have htu : t ≤ 1 + δ := by linarith [(abs_lt.mp hdist).2, ht₀.2]
  have habs_sum : |1 - t| + |t| ≤ 1 + 2 * δ := by
    rcases le_or_gt t 0 with h1 | h1
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos h1]; linarith
    · rcases le_or_gt t 1 with h2 | h2
      · rw [abs_of_nonneg (by linarith), abs_of_pos h1]; linarith
      · rw [abs_of_neg (by linarith), abs_of_pos h1]; linarith
  have hJ1 : 0 ≤ J₁ i j := (hJ₀ i j).trans (hJle i j)
  unfold interpCoupling
  calc |(1 - t) * J₀ i j + t * J₁ i j|
      ≤ |(1 - t) * J₀ i j| + |t * J₁ i j| := abs_add_le _ _
    _ = |1 - t| * J₀ i j + |t| * J₁ i j := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hJ₀ i j), abs_of_nonneg hJ1]
    _ ≤ |1 - t| * J₁ i j + |t| * J₁ i j :=
        add_le_add (mul_le_mul_of_nonneg_left (hJle i j) (abs_nonneg _)) le_rfl
    _ = (|1 - t| + |t|) * J₁ i j := by ring
    _ ≤ (1 + 2 * δ) * J₁ i j := mul_le_mul_of_nonneg_right habs_sum hJ1

theorem exists_dom_radius {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ}
    {J₁ : ι → ι → ℝ} (hν_int : FerroIntegrable ν J₁) :
    ∃ δ : ℝ, 0 < δ ∧ FerroIntegrable ν (fun i j => (1 + 2 * δ) * J₁ i j) := by
  choose c hc hint using hν_int
  let r : ι → ℝ := fun i => (c i - couplingRowSum J₁ i) / (2 * (couplingRowSum J₁ i + 1))
  have hr_pos : ∀ i : ι, 0 < r i := fun i =>
    div_pos (sub_pos.mpr (hc i)) (by linarith [couplingRowSum_nonneg J₁ i])
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · let δ : ℝ := Finset.univ.inf' hne r
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ => hr_pos i
    refine ⟨δ, hδ_pos, fun i => ⟨c i, ?_, hint i⟩⟩
    have hδ_le : δ ≤ r i := Finset.inf'_le r (Finset.mem_univ i)
    have hrow : couplingRowSum (fun a b => (1 + 2 * δ) * J₁ a b) i =
        (1 + 2 * δ) * couplingRowSum J₁ i := by
      unfold couplingRowSum
      have hpos : 0 < 1 + 2 * δ := by linarith
      have hrew : ∀ j, |(1 + 2 * δ) * J₁ i j| + |(1 + 2 * δ) * J₁ j i| =
          (1 + 2 * δ) * (|J₁ i j| + |J₁ j i|) := fun j => by
        rw [abs_mul, abs_mul, abs_of_pos hpos]; ring
      simp_rw [hrew]; rw [← Finset.mul_sum]; ring
    rw [hrow]
    have hden : 0 < 2 * (couplingRowSum J₁ i + 1) := by linarith [couplingRowSum_nonneg J₁ i]
    have hmul : δ * (2 * (couplingRowSum J₁ i + 1)) ≤ c i - couplingRowSum J₁ i :=
      (le_div_iff₀ hden).mp hδ_le
    nlinarith [couplingRowSum_nonneg J₁ i]
  · refine ⟨1, zero_lt_one, fun i => absurd ⟨i, Finset.mem_univ i⟩ hne⟩

theorem hasDerivAt_ferroUnnormExpect_interp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → Measure ℝ} [∀ i, SigmaFinite (ν i)]
    {J₀ J₁ : ι → ι → ℝ} (hJ₀ : ∀ i j, 0 ≤ J₀ i j) (hJle : ∀ i j, J₀ i j ≤ J₁ i j)
    (hν_int : FerroIntegrable ν J₁) (α : ι → ℕ) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => ferroUnnormExpect ν (interpCoupling J₀ J₁ t) (monomial α))
      (∫ x : ι → ℝ, monomial α x * pairEnergy (fun i j => J₁ i j - J₀ i j) x *
        ferroWeight (interpCoupling J₀ J₁ t₀) x ∂(Measure.pi ν)) t₀ := by
  obtain ⟨δ, hδ, hν_dom⟩ := exists_dom_radius hν_int
  let ΔJ : ι → ι → ℝ := fun i j => J₁ i j - J₀ i j
  let J_dom : ι → ι → ℝ := fun i j => (1 + 2 * δ) * J₁ i j
  have hΔJ : ∀ i j, 0 ≤ ΔJ i j := fun i j => sub_nonneg.mpr (hJle i j)
  let bound : (ι → ℝ) → ℝ := fun x =>
    ∑ i : ι, ∑ j : ι, ΔJ i j *
      (|monomial (α + Pi.single i 1 + Pi.single j 1) x| *
        Real.exp (∑ k : ι, couplingRowSum J_dom k * (x k) ^ 2))
  have hbound_int : Integrable bound (Measure.pi ν) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_monomial_mul_exp_rowSum hν_dom _).const_mul (ΔJ i j)
  have ht₀_int : FerroIntegrable ν (interpCoupling J₀ J₁ t₀) :=
    ferroIntegrable_mono (fun i j => by
      have h1 := abs_interpCoupling_le hJ₀ hJle hδ ht₀ (Metric.mem_ball_self hδ) i j
      have hJ1 : 0 ≤ J₁ i j := (hJ₀ i j).trans (hJle i j)
      simpa [J_dom, abs_of_nonneg (by positivity : 0 ≤ 1 + 2 * δ), abs_of_nonneg hJ1, abs_mul] using h1) hν_dom
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := Measure.pi ν)
    (F := fun t x => monomial α x * ferroWeight (interpCoupling J₀ J₁ t) x)
    (F' := fun t x => monomial α x * pairEnergy ΔJ x * ferroWeight (interpCoupling J₀ J₁ t) x)
    (s := Metric.ball t₀ δ) (x₀ := t₀) (bound := bound)
    (Metric.ball_mem_nhds t₀ hδ)
    (Eventually.of_forall fun t =>
      ((continuous_monomial α).mul (continuous_ferroWeight (interpCoupling J₀ J₁ t))).aestronglyMeasurable)
    (integrable_monomial_mul_ferroWeight ht₀_int α)
    ((((continuous_monomial α).mul (continuous_pairEnergy ΔJ)).mul
      (continuous_ferroWeight (interpCoupling J₀ J₁ t₀))).aestronglyMeasurable)
    (Eventually.of_forall fun x t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ferroWeight_pos _ x)]
      have hexp_le : ferroWeight (interpCoupling J₀ J₁ t) x ≤
          Real.exp (∑ k : ι, couplingRowSum J_dom k * (x k) ^ 2) := by
        refine Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_pairEnergy_le _ x).trans ?_))
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        unfold couplingRowSum
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (by norm_num)
        have hkl := abs_interpCoupling_le hJ₀ hJle hδ ht₀ ht k l
        have hlk := abs_interpCoupling_le hJ₀ hJle hδ ht₀ ht l k
        have h1 : |J_dom k l| = (1 + 2 * δ) * J₁ k l := by
          dsimp only [J_dom]; rw [abs_mul, abs_of_pos (by linarith), abs_of_nonneg ((hJ₀ k l).trans (hJle k l))]
        have h2 : |J_dom l k| = (1 + 2 * δ) * J₁ l k := by
          dsimp only [J_dom]; rw [abs_mul, abs_of_pos (by linarith), abs_of_nonneg ((hJ₀ l k).trans (hJle l k))]
        linarith
      have hpoly_le : |monomial α x * pairEnergy ΔJ x| ≤
          ∑ i : ι, ∑ j : ι, ΔJ i j * |monomial (α + Pi.single i 1 + Pi.single j 1) x| := by
        have hrew : monomial α x * pairEnergy ΔJ x =
            ∑ i : ι, ∑ j : ι, ΔJ i j * monomial (α + Pi.single i 1 + Pi.single j 1) x := by
          unfold pairEnergy; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [← monomial_mul_coord_mul_coord α i j x]; ring
        rw [hrew]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
        rw [abs_mul, abs_of_nonneg (hΔJ i j)]
      calc |monomial α x * pairEnergy ΔJ x| * ferroWeight (interpCoupling J₀ J₁ t) x
          ≤ (∑ i : ι, ∑ j : ι, ΔJ i j * |monomial (α + Pi.single i 1 + Pi.single j 1) x|) *
              Real.exp (∑ k : ι, couplingRowSum J_dom k * (x k) ^ 2) :=
            mul_le_mul hpoly_le hexp_le (ferroWeight_pos _ x).le
              (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
                mul_nonneg (hΔJ i j) (abs_nonneg _))
        _ = bound x := by
            dsimp only [bound]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring)
    hbound_int
    (Eventually.of_forall fun x t _ => by
      have hlin : HasDerivAt (fun s => pairEnergy (interpCoupling J₀ J₁ s) x) (pairEnergy ΔJ x) t := by
        have hrew : (fun s => pairEnergy (interpCoupling J₀ J₁ s) x) =
            fun s => pairEnergy J₀ x + s * pairEnergy ΔJ x :=
          funext fun s => pairEnergy_interpCoupling J₀ J₁ s x
        rw [hrew]
        have h1 := ((hasDerivAt_id t).mul_const (pairEnergy ΔJ x)).const_add (pairEnergy J₀ x)
        simpa only [id_eq, one_mul] using h1
      have hexp : HasDerivAt (fun s => ferroWeight (interpCoupling J₀ J₁ s) x)
          (ferroWeight (interpCoupling J₀ J₁ t) x * pairEnergy ΔJ x) t := hlin.exp
      exact (hexp.const_mul (monomial α x)).congr_deriv (by ring))
  exact hderiv.2

end

end SymmetryPhysics.QFT2D.Phi42D
