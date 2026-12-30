/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.U1GeneralCoulombBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tightly Packed Unit-Charge Block: Superlinear Coulomb Energy & Expectation Counterexample

Constructs an explicit family `packedParallelLoops k : ClosedCurrentZ4` of `k²` parallel
`k × k` unit-charge rectangular loops stacked at transverse coordinates `(y, z) ∈ [0, k)²`,
proving that even when restricting to `{0, ±1}`-valued currents (`∀ e, |J(e)| ≤ 1`):

1. `packedParallelLoops_unit_charge`: `∀ e : LinkZ4, |(packedParallelLoops k).1 e| ≤ 1`.
2. `l1NormCurrent_packedParallelLoops`: `l1NormCurrent (packedParallelLoops k).1 = 4 * k ^ 3`.
3. `coulombEnergy4D_packedParallelLoops_ge`: for every `k ≥ 2`,
   `(k : ℝ) ^ 4 / (82944 * Real.pi ^ 2) ≤ coulombEnergy4D (packedParallelLoops k)`.
4. `tendsto_coulombEnergy4D_div_l1Norm_atTop`:
   `coulombEnergy4D (packedParallelLoops k) / (l1NormCurrent (packedParallelLoops k).1 : ℝ) → ∞`
   as `k → ∞`.
5. `u1BulkWilson_no_universal_linear_length_bound_unit_charge`: combining (3) with the
   universal free-photon upper bound `u1BulkWilson_le_exp_neg_coulombEnergy`, proves that
   for EVERY `β > 0` and EVERY `c : ℝ`, there exists a unit-charge `{0, ±1}` current
   `J = packedParallelLoops k` whose actual expectation strictly satisfies
   `u1BulkWilson β J < Real.exp (-c * (l1NormCurrent J.1 : ℝ))`.
-/

open scoped Real BigOperators Topology
open Filter MeasureTheory

namespace SymmetryPhysics.LatticeGauge.GeneralLoopBounds

open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-- Anchor site `(0, y, z, 0)` for the `(y, z)` parallel loop. -/
private def blockAnchor (y z : ℕ) : SiteZ4
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => (y : ℤ) | ⟨2, _⟩ => (z : ℤ) | ⟨3, _⟩ => 0

/-- Tightly packed `k × k` block of parallel `k × k` unit-charge loops in the `(0, 3)` plane,
stacked at transverse coordinates `(y, z) ∈ {0, ..., k - 1}²`. -/
def packedParallelLoops (k : ℕ) : ClosedCurrentZ4 :=
  ∑ yz : Fin k × Fin k, rectCurrentZ4 (blockAnchor yz.1.1 yz.2.1) 1 k k

private lemma rectCurrentZ4_blockAnchor_zero_of_ne {k : ℕ} (hk : 1 ≤ k) {y z : ℕ} {e : LinkZ4}
    (hne : e.2 1 ≠ (y : ℤ) ∨ e.2 2 ≠ (z : ℤ)) :
    (rectCurrentZ4 (blockAnchor y z) 1 k k).1 e = 0 := by
  rw [rectCurrentZ4_apply (blockAnchor y z) 1 k k hk hk e]
  simp only [blockAnchor]
  rcases hne with h1 | h2
  · by_cases he0 : e.1 = 0
    · rw [if_pos he0]; split_ifs <;> simp_all
    · rw [if_neg he0]; by_cases he3 : e.1 = 3
      · rw [if_pos he3]; split_ifs <;> simp_all
      · rw [if_neg he3, mul_zero]
  · by_cases he0 : e.1 = 0
    · rw [if_pos he0]; split_ifs <;> simp_all
    · rw [if_neg he0]; by_cases he3 : e.1 = 3
      · rw [if_pos he3]; split_ifs <;> simp_all
      · rw [if_neg he3, mul_zero]

/-- **Unit-Charge Property (`{0, ±1}` only):** Every edge of `packedParallelLoops k` carries
charge in `{-1, 0, 1}`. -/
theorem packedParallelLoops_unit_charge (k : ℕ) (e : LinkZ4) :
    |(packedParallelLoops k).1 e| ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [packedParallelLoops]
  unfold packedParallelLoops
  rw [AddSubgroup.val_finsetSum, Finsupp.finsetSum_apply]
  by_cases hIn : (0 ≤ e.2 1 ∧ e.2 1 < (k : ℤ)) ∧ (0 ≤ e.2 2 ∧ e.2 2 < (k : ℤ))
  · let yz₀ : Fin k × Fin k := (⟨(e.2 1).toNat, by omega⟩, ⟨(e.2 2).toNat, by omega⟩)
    rw [Finset.sum_eq_single yz₀]
    · rw [rectCurrentZ4_apply _ 1 k k hk hk e]; split_ifs <;> norm_num
    · intro yz _ hne
      refine rectCurrentZ4_blockAnchor_zero_of_ne hk ?_
      by_contra hBoth; push Not at hBoth
      apply hne; exact Prod.ext (Fin.ext (by dsimp only [yz₀]; omega)) (Fin.ext (by dsimp only [yz₀]; omega))
    · intro h; exact absurd (Finset.mem_univ yz₀) h
  · rw [Finset.sum_eq_zero fun yz _ => rectCurrentZ4_blockAnchor_zero_of_ne hk (by omega), abs_zero]
    norm_num

/-- **Exact `ℓ¹` Length of `packedParallelLoops k`:** `4 * k ^ 3` (`k²` pairwise disjoint
loops each of perimeter `4 * k`). -/
theorem l1NormCurrent_packedParallelLoops (k : ℕ) :
    l1NormCurrent (packedParallelLoops k).1 = 4 * k ^ 3 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [packedParallelLoops, l1NormCurrent]
  let f : Fin k × Fin k → CurrentZ4 := fun yz => (rectCurrentZ4 (blockAnchor yz.1.1 yz.2.1) 1 k k).1
  have hDisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k × Fin k)) (fun yz => (f yz).support) :=
    fun yz₁ _ yz₂ _ hne => Finset.disjoint_left.mpr fun e h1 h2 => by
      have hne1 := Finsupp.mem_support_iff.mp h1
      have hne2 := Finsupp.mem_support_iff.mp h2
      have hC1 : e.2 1 = (yz₁.1.1 : ℤ) ∧ e.2 2 = (yz₁.2.1 : ℤ) := by
        by_contra hNot; push Not at hNot
        exact hne1 (rectCurrentZ4_blockAnchor_zero_of_ne hk (by by_cases h : e.2 1 = (yz₁.1.1 : ℤ); (exact Or.inr (hNot h)); exact Or.inl h))
      have hC2 : e.2 1 = (yz₂.1.1 : ℤ) ∧ e.2 2 = (yz₂.2.1 : ℤ) := by
        by_contra hNot; push Not at hNot
        exact hne2 (rectCurrentZ4_blockAnchor_zero_of_ne hk (by by_cases h : e.2 1 = (yz₂.1.1 : ℤ); (exact Or.inr (hNot h)); exact Or.inl h))
      exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hVal : (packedParallelLoops k).1 = ∑ yz : Fin k × Fin k, f yz := by
    unfold packedParallelLoops; exact map_sum (AddSubgroup.subtype ClosedCurrentZ4) _ _
  have hSupp : (packedParallelLoops k).1.support = (Finset.univ : Finset (Fin k × Fin k)).biUnion fun yz => (f yz).support := by
    ext e; rw [Finsupp.mem_support_iff, hVal, Finsupp.finsetSum_apply, Finset.mem_biUnion]
    constructor
    · intro hne
      obtain ⟨yz, _, hyz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact ⟨yz, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hyz⟩
    · rintro ⟨yz, _, he⟩
      rw [Finset.sum_eq_single yz]
      · exact Finsupp.mem_support_iff.mp he
      · intro yz' _ hne'
        exact Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp (hDisj (Finset.mem_univ yz) (Finset.mem_univ yz') hne'.symm) he)
      · intro h; exact absurd (Finset.mem_univ yz) h
  unfold l1NormCurrent
  rw [hSupp, Finset.sum_biUnion hDisj]
  have hEach : ∀ yz : Fin k × Fin k,
      ∑ e ∈ (f yz).support, ((packedParallelLoops k).1 e).natAbs = 4 * k := fun yz => by
    have hCongr : ∑ e ∈ (f yz).support, ((packedParallelLoops k).1 e).natAbs =
        ∑ e ∈ (f yz).support, (f yz e).natAbs := Finset.sum_congr rfl fun e he => by
      rw [hVal, Finsupp.finsetSum_apply, Finset.sum_eq_single yz]
      · intro yz' _ hne'
        exact Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp (hDisj (Finset.mem_univ yz) (Finset.mem_univ yz') hne'.symm) he)
      · intro h; exact absurd (Finset.mem_univ yz) h
    rw [hCongr]
    have hL := l1NormCurrent_rectCurrentZ4 (blockAnchor yz.1.1 yz.2.1) 1 hk hk
    unfold l1NormCurrent at hL; simp only [Int.natAbs_one, one_mul] at hL; dsimp only [f]; omega
  rw [Finset.sum_congr rfl fun yz _ => hEach yz, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul]; ring

/-- Exact factorization of the `μ = 0` Fourier mode of `packedParallelLoops k`. -/
private lemma currentFourier_packedParallelLoops_zero {k : ℕ} (hk : 1 ≤ k) (p : Fin 4 → ℝ) :
    currentFourier (packedParallelLoops k).1 0 p =
      (∑ x : Fin k, Complex.exp (-(Complex.I * ((x.1 : ℂ) * (p 0 : ℂ))))) *
      (∑ y : Fin k, Complex.exp (-(Complex.I * ((y.1 : ℂ) * (p 1 : ℂ))))) *
      (∑ z : Fin k, Complex.exp (-(Complex.I * ((z.1 : ℂ) * (p 2 : ℂ))))) *
      (1 - Complex.exp (-(Complex.I * ((k : ℂ) * (p 3 : ℂ))))) := by
  have hSumAdd : ∀ (s : Finset (Fin k × Fin k)),
      currentFourier (∑ yz ∈ s, (rectCurrentZ4 (blockAnchor yz.1.1 yz.2.1) 1 k k).1) 0 p =
      ∑ yz ∈ s, currentFourier (rectCurrentZ4 (blockAnchor yz.1.1 yz.2.1) 1 k k).1 0 p := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [currentFourier_zero_current]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, currentFourier_add, ih]
  have hVal : (packedParallelLoops k).1 = ∑ yz : Fin k × Fin k, (rectCurrentZ4 (blockAnchor yz.1.1 yz.2.1) 1 k k).1 := by
    unfold packedParallelLoops; exact map_sum (AddSubgroup.subtype ClosedCurrentZ4) _ _
  rw [hVal, hSumAdd]
  have hRect0 : ∀ (y z : ℕ),
      currentFourier (rectCurrentZ4 (blockAnchor y z) 1 k k).1 0 p =
        Complex.exp (-(Complex.I * ((y : ℂ) * (p 1 : ℂ)))) *
        Complex.exp (-(Complex.I * ((z : ℂ) * (p 2 : ℂ)))) *
        (∑ x : Fin k, Complex.exp (-(Complex.I * ((x.1 : ℂ) * (p 0 : ℂ))))) *
        (1 - Complex.exp (-(Complex.I * ((k : ℂ) * (p 3 : ℂ))))) := fun y z => by
    let bot : Fin k → LinkZ4 := fun x => (0, fun ρ => match ρ with | ⟨0, _⟩ => (x.1 : ℤ) | ⟨1, _⟩ => (y : ℤ) | ⟨2, _⟩ => (z : ℤ) | ⟨3, _⟩ => 0)
    let top : Fin k → LinkZ4 := fun x => (0, fun ρ => match ρ with | ⟨0, _⟩ => (x.1 : ℤ) | ⟨1, _⟩ => (y : ℤ) | ⟨2, _⟩ => (z : ℤ) | ⟨3, _⟩ => (k : ℤ))
    let Sbot : Finset LinkZ4 := Finset.univ.image bot
    let Stop : Finset LinkZ4 := Finset.univ.image top
    have hSupp0 : (rectCurrentZ4 (blockAnchor y z) 1 k k).1.support.filter (fun e : LinkZ4 => e.1 = 0) = Sbot ∪ Stop := by
      ext ⟨μ, v⟩; simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_union, Sbot, Stop,
        Finset.mem_image, Finset.mem_univ, true_and]
      rw [rectCurrentZ4_apply (blockAnchor y z) 1 k k hk hk (μ, v)]
      simp only [blockAnchor]
      constructor
      · rintro ⟨hne, rfl⟩; simp only [↓reduceIte, one_mul] at hne
        split_ifs at hne with c1
        · left; refine ⟨⟨(v 0).toNat, by omega⟩, Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [bot] <;> omega)⟩
        · right; refine ⟨⟨(v 0).toNat, by omega⟩, Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [top] <;> omega)⟩
      · rintro (⟨x, hEq⟩ | ⟨x, hEq⟩)
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          refine ⟨?_, rfl⟩; simp [x.2]
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          have hk0 : k ≠ 0 := by omega
          refine ⟨?_, rfl⟩
          simp [x.2, hk0]
    have hDisjBT : Disjoint Sbot Stop := Finset.disjoint_left.mpr fun e h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨x1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨x2, _, hEq⟩
      have h3 := congrFun (congrArg Prod.snd hEq) 3; simp [bot, top] at h3; omega
    have hInjB : Function.Injective bot := fun x1 x2 hEq => Fin.ext (by
      have h0 := congrFun (congrArg Prod.snd hEq) 0; simp [bot] at h0; omega)
    have hInjT : Function.Injective top := fun x1 x2 hEq => Fin.ext (by
      have h0 := congrFun (congrArg Prod.snd hEq) 0; simp [top] at h0; omega)
    unfold currentFourier; rw [hSupp0, Finset.sum_union hDisjBT, Finset.sum_image (fun _ _ _ _ h => hInjB h),
      Finset.sum_image (fun _ _ _ _ h => hInjT h)]
    have hB : ∀ x : Fin k, ((rectCurrentZ4 (blockAnchor y z) 1 k k).1 (bot x) : ℂ) *
        Complex.exp (-(Complex.I * ∑ ν : Fin 4, ((bot x).2 ν : ℂ) * (p ν : ℂ))) =
        Complex.exp (-(Complex.I * ((y : ℂ) * (p 1 : ℂ)))) * Complex.exp (-(Complex.I * ((z : ℂ) * (p 2 : ℂ)))) *
        Complex.exp (-(Complex.I * ((x.1 : ℂ) * (p 0 : ℂ)))) := fun x => by
      have hCur : (rectCurrentZ4 (blockAnchor y z) 1 k k).1 (bot x) = 1 := by
        rw [rectCurrentZ4_apply (blockAnchor y z) 1 k k hk hk (bot x)]
        simp [bot, blockAnchor, x.2]
      rw [hCur, Int.cast_one, one_mul, Fin.sum_univ_four]
      simp only [bot, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have hT : ∀ x : Fin k, ((rectCurrentZ4 (blockAnchor y z) 1 k k).1 (top x) : ℂ) *
        Complex.exp (-(Complex.I * ∑ ν : Fin 4, ((top x).2 ν : ℂ) * (p ν : ℂ))) =
        -(Complex.exp (-(Complex.I * ((y : ℂ) * (p 1 : ℂ)))) * Complex.exp (-(Complex.I * ((z : ℂ) * (p 2 : ℂ)))) *
        Complex.exp (-(Complex.I * ((x.1 : ℂ) * (p 0 : ℂ)))) * Complex.exp (-(Complex.I * ((k : ℂ) * (p 3 : ℂ))))) := fun x => by
      have hCur : (rectCurrentZ4 (blockAnchor y z) 1 k k).1 (top x) = -1 := by
        rw [rectCurrentZ4_apply (blockAnchor y z) 1 k k hk hk (top x)]
        have hk0 : k ≠ 0 := by omega
        simp [top, blockAnchor, x.2, hk0]
      rw [hCur, Int.cast_neg, Int.cast_one, neg_one_mul, Fin.sum_univ_four]
      simp only [top, Int.cast_natCast]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
    rw [Finset.sum_congr rfl fun x _ => hB x, Finset.sum_congr rfl fun x _ => hT x,
      Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  rw [Finset.sum_congr rfl fun yz _ => hRect0 yz.1.1 yz.2.1, Fintype.sum_prod_type]
  have hFactor :
      ∑ y : Fin k, ∑ z : Fin k,
        (Complex.exp (-(Complex.I * ((y.1 : ℂ) * (p 1 : ℂ)))) *
          Complex.exp (-(Complex.I * ((z.1 : ℂ) * (p 2 : ℂ)))) *
          (∑ x : Fin k, Complex.exp (-(Complex.I * ((x.1 : ℂ) * (p 0 : ℂ))))) *
          (1 - Complex.exp (-(Complex.I * ((k : ℂ) * (p 3 : ℂ)))))) =
      (∑ x : Fin k, Complex.exp (-(Complex.I * ((x.1 : ℂ) * (p 0 : ℂ))))) *
      (∑ y : Fin k, Complex.exp (-(Complex.I * ((y.1 : ℂ) * (p 1 : ℂ))))) *
      (∑ z : Fin k, Complex.exp (-(Complex.I * ((z.1 : ℂ) * (p 2 : ℂ))))) *
      (1 - Complex.exp (-(Complex.I * ((k : ℂ) * (p 3 : ℂ))))) := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [← Finset.sum_mul]; ring
  exact hFactor

/-- **Superlinear Coulomb Energy Lower Bound on the Tightly Packed Unit-Charge Block:**
For every `k ≥ 2`, `k⁴ / (82944 π²) ≤ coulombEnergy4D (packedParallelLoops k)`. -/
theorem coulombEnergy4D_packedParallelLoops_ge {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 4 / (82944 * Real.pi ^ 2) ≤ coulombEnergy4D (packedParallelLoops k) := by
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let I0 : Set ℝ := Set.Icc 0 (Real.pi / (3 * (k : ℝ)))
  let I3 : Set ℝ := Set.Icc (Real.pi / (2 * (k : ℝ))) (3 * Real.pi / (2 * (k : ℝ)))
  let Bk : Set (Fin 4 → ℝ) := Set.univ.pi fun ν : Fin 4 => if ν = 3 then I3 else I0
  have hBkMeas : MeasurableSet Bk := MeasurableSet.univ_pi fun ν => by split_ifs <;> exact measurableSet_Icc
  have hBkSub : Bk ⊆ brillouin4D := fun p hp ν _ => by
    have hν := hp ν (Set.mem_univ ν); dsimp only [Bk] at hν
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    by_cases h3 : ν = 3
    · rw [if_pos h3] at hν; simp only [I3, Set.mem_Icc] at hν
      exact ⟨by linarith [hν.1, show (0 : ℝ) < Real.pi / (2 * (k : ℝ)) by positivity, Real.pi_pos],
        lt_of_le_of_lt hν.2 (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])⟩
    · rw [if_neg h3] at hν; simp only [I0, Set.mem_Icc] at hν
      exact ⟨by linarith [hν.1, Real.pi_pos],
        lt_of_le_of_lt hν.2 (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])⟩
  have hSumCos : ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi / (3 * (k : ℝ)) →
      (k : ℝ) / 2 ≤ ‖∑ a : Fin k, Complex.exp (-(Complex.I * ((a.1 : ℂ) * (θ : ℂ))))‖ := fun θ hθ0 hθ1 => by
    have hRe : (∑ a : Fin k, Complex.exp (-(Complex.I * ((a.1 : ℂ) * (θ : ℂ))))).re =
        ∑ a : Fin k, Real.cos ((a.1 : ℝ) * θ) := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [show -(Complex.I * ((a.1 : ℂ) * (θ : ℂ))) = (((-((a.1 : ℝ) * θ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hGe : (k : ℝ) / 2 ≤ ∑ a : Fin k, Real.cos ((a.1 : ℝ) * θ) := by
      calc (k : ℝ) / 2 = ∑ _a : Fin k, (1 / 2 : ℝ) := by simp; ring
        _ ≤ ∑ a : Fin k, Real.cos ((a.1 : ℝ) * θ) := Finset.sum_le_sum fun a _ => by
            have haLe : (a.1 : ℝ) * θ ≤ Real.pi / 3 := by
              have hlt : (a.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast a.2.le
              calc (a.1 : ℝ) * θ ≤ (k : ℝ) * (Real.pi / (3 * (k : ℝ))) := mul_le_mul hlt hθ1 hθ0 hkPos.le
                _ = Real.pi / 3 := by field_simp [hkPos.ne']
            rw [← Real.cos_pi_div_three]
            exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
              ⟨by positivity, by linarith [Real.pi_pos]⟩ haLe
    exact (hGe.trans_eq hRe.symm).trans (Complex.re_le_norm _)
  have hDiffGe : ∀ p3 : ℝ, Real.pi / (2 * (k : ℝ)) ≤ p3 → p3 ≤ 3 * Real.pi / (2 * (k : ℝ)) →
      (1 : ℝ) ≤ ‖1 - Complex.exp (-(Complex.I * ((k : ℂ) * (p3 : ℂ))))‖ := fun p3 h1 h2 => by
    have hRe : (1 - Complex.exp (-(Complex.I * ((k : ℂ) * (p3 : ℂ))))).re = 1 - Real.cos ((k : ℝ) * p3) := by
      rw [Complex.sub_re, Complex.one_re,
        show -(Complex.I * ((k : ℂ) * (p3 : ℂ))) = (((-((k : ℝ) * p3) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hCosLe : Real.cos ((k : ℝ) * p3) ≤ 0 := by
      have ha : Real.pi / 2 ≤ (k : ℝ) * p3 := by
        have := mul_le_mul_of_nonneg_left h1 hkPos.le
        have hEq : (k : ℝ) * (Real.pi / (2 * (k : ℝ))) = Real.pi / 2 := by field_simp [hkPos.ne']
        linarith
      have hb : (k : ℝ) * p3 ≤ 3 * Real.pi / 2 := by
        have := mul_le_mul_of_nonneg_left h2 hkPos.le
        have hEq : (k : ℝ) * (3 * Real.pi / (2 * (k : ℝ))) = 3 * Real.pi / 2 := by field_simp [hkPos.ne']
        linarith
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ha (by linarith)
    exact (show (1 : ℝ) ≤ 1 - Real.cos ((k : ℝ) * p3) by linarith).trans_eq hRe.symm |>.trans (Complex.re_le_norm _)
  have hPtLb : ∀ p ∈ Bk, (k : ℝ) ^ 8 / (192 * Real.pi ^ 2) ≤ coulombIntegrand4D (packedParallelLoops k).1 p := fun p hp => by
    have hp0 : 0 ≤ p 0 ∧ p 0 ≤ Real.pi / (3 * (k : ℝ)) := by simpa [Bk, I0] using hp 0 (Set.mem_univ 0)
    have hp1 : 0 ≤ p 1 ∧ p 1 ≤ Real.pi / (3 * (k : ℝ)) := by simpa [Bk, I0] using hp 1 (Set.mem_univ 1)
    have hp2 : 0 ≤ p 2 ∧ p 2 ≤ Real.pi / (3 * (k : ℝ)) := by simpa [Bk, I0] using hp 2 (Set.mem_univ 2)
    have hp3 : Real.pi / (2 * (k : ℝ)) ≤ p 3 ∧ p 3 ≤ 3 * Real.pi / (2 * (k : ℝ)) := by simpa [Bk, I3] using hp 3 (Set.mem_univ 3)
    have hLapPos : 0 < lapSymbol4D p := by
      have h3Pos : 0 < p 3 / 2 := by linarith [hp3.1, show (0 : ℝ) < Real.pi / (2 * (k : ℝ)) by positivity]
      have h3Lt : p 3 / 2 < Real.pi := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have : 3 * Real.pi / (2 * (k : ℝ)) < 2 * Real.pi := by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
        linarith [hp3.2]
      have hSinPos : 0 < Real.sin (p 3 / 2) := Real.sin_pos_of_pos_of_lt_pi h3Pos h3Lt
      exact lt_of_lt_of_le (by positivity : 0 < 4 * (Real.sin (p 3 / 2)) ^ 2)
        (Finset.single_le_sum (f := fun ν : Fin 4 => 4 * (Real.sin (p ν / 2)) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ 3))
    have hLapUb : lapSymbol4D p ≤ 3 * Real.pi ^ 2 / (k : ℝ) ^ 2 := by
      have hEach : ∀ ν : Fin 4, 4 * (Real.sin (p ν / 2)) ^ 2 ≤ (p ν) ^ 2 := fun ν => by
        have hS : |Real.sin (p ν / 2)| ≤ |p ν / 2| := Real.abs_sin_le_abs
        have hSq := pow_le_pow_left₀ (abs_nonneg _) hS 2
        rw [sq_abs, sq_abs, div_pow] at hSq; linarith
      have h0Sq : (p 0) ^ 2 ≤ Real.pi ^ 2 / (9 * (k : ℝ) ^ 2) := by
        calc (p 0) ^ 2 ≤ (Real.pi / (3 * (k : ℝ))) ^ 2 := pow_le_pow_left₀ hp0.1 hp0.2 2
          _ = Real.pi ^ 2 / (9 * (k : ℝ) ^ 2) := by ring
      have h1Sq : (p 1) ^ 2 ≤ Real.pi ^ 2 / (9 * (k : ℝ) ^ 2) := by
        calc (p 1) ^ 2 ≤ (Real.pi / (3 * (k : ℝ))) ^ 2 := pow_le_pow_left₀ hp1.1 hp1.2 2
          _ = Real.pi ^ 2 / (9 * (k : ℝ) ^ 2) := by ring
      have h2Sq : (p 2) ^ 2 ≤ Real.pi ^ 2 / (9 * (k : ℝ) ^ 2) := by
        calc (p 2) ^ 2 ≤ (Real.pi / (3 * (k : ℝ))) ^ 2 := pow_le_pow_left₀ hp2.1 hp2.2 2
          _ = Real.pi ^ 2 / (9 * (k : ℝ) ^ 2) := by ring
      have h3Sq : (p 3) ^ 2 ≤ 9 * Real.pi ^ 2 / (4 * (k : ℝ) ^ 2) := by
        calc (p 3) ^ 2 ≤ (3 * Real.pi / (2 * (k : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (le_trans (by positivity) hp3.1) hp3.2 2
          _ = 9 * Real.pi ^ 2 / (4 * (k : ℝ) ^ 2) := by ring
      unfold lapSymbol4D; rw [Fin.sum_univ_four]
      have hS := add_le_add (add_le_add (add_le_add (hEach 0) (hEach 1)) (hEach 2)) (hEach 3)
      have hSumUb : Real.pi ^ 2 / (9 * (k : ℝ) ^ 2) + Real.pi ^ 2 / (9 * (k : ℝ) ^ 2) +
          Real.pi ^ 2 / (9 * (k : ℝ) ^ 2) + 9 * Real.pi ^ 2 / (4 * (k : ℝ) ^ 2) ≤ 3 * Real.pi ^ 2 / (k : ℝ) ^ 2 := by
        have : 0 ≤ Real.pi ^ 2 / (k : ℝ) ^ 2 := by positivity
        linarith [show Real.pi ^ 2 / (9 * (k : ℝ) ^ 2) + Real.pi ^ 2 / (9 * (k : ℝ) ^ 2) +
            Real.pi ^ 2 / (9 * (k : ℝ) ^ 2) + 9 * Real.pi ^ 2 / (4 * (k : ℝ) ^ 2) =
            (31 / 12 : ℝ) * (Real.pi ^ 2 / (k : ℝ) ^ 2) by ring,
          show 3 * Real.pi ^ 2 / (k : ℝ) ^ 2 = 3 * (Real.pi ^ 2 / (k : ℝ) ^ 2) by ring]
      linarith
    have hFouLb : (k : ℝ) ^ 6 / 64 ≤ ∑ μ : Fin 4, ‖currentFourier (packedParallelLoops k).1 μ p‖ ^ 2 := by
      have h0 : (k : ℝ) ^ 3 / 8 ≤ ‖currentFourier (packedParallelLoops k).1 0 p‖ := by
        rw [currentFourier_packedParallelLoops_zero (by omega) p, norm_mul, norm_mul, norm_mul]
        have f0 := hSumCos (p 0) hp0.1 hp0.2
        have f1 := hSumCos (p 1) hp1.1 hp1.2
        have f2 := hSumCos (p 2) hp2.1 hp2.2
        have f3 := hDiffGe (p 3) hp3.1 hp3.2
        have h01 : (k : ℝ) / 2 * ((k : ℝ) / 2) ≤ ‖_‖ * ‖_‖ := mul_le_mul f0 f1 (by positivity) (norm_nonneg _)
        have h012 := mul_le_mul h01 f2 (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        have h0123 := mul_le_mul h012 f3 zero_le_one (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
        linarith [show (k : ℝ) / 2 * ((k : ℝ) / 2) * ((k : ℝ) / 2) * 1 = (k : ℝ) ^ 3 / 8 by ring]
      have h0Sq : (k : ℝ) ^ 6 / 64 ≤ ‖currentFourier (packedParallelLoops k).1 0 p‖ ^ 2 := by
        calc (k : ℝ) ^ 6 / 64 = ((k : ℝ) ^ 3 / 8) ^ 2 := by ring
          _ ≤ ‖currentFourier (packedParallelLoops k).1 0 p‖ ^ 2 := pow_le_pow_left₀ (by positivity) h0 2
      exact h0Sq.trans (Finset.single_le_sum (f := fun μ : Fin 4 => ‖currentFourier (packedParallelLoops k).1 μ p‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ 0))
    unfold coulombIntegrand4D; rw [if_neg hLapPos.ne']
    calc (k : ℝ) ^ 8 / (192 * Real.pi ^ 2)
        = ((k : ℝ) ^ 6 / 64) / (3 * Real.pi ^ 2 / (k : ℝ) ^ 2) := by field_simp [Real.pi_ne_zero, hkPos.ne']; ring
      _ ≤ (∑ μ : Fin 4, ‖currentFourier (packedParallelLoops k).1 μ p‖ ^ 2) / lapSymbol4D p :=
          div_le_div₀ (by positivity) hFouLb hLapPos hLapUb
  have hVolBk : (volume Bk).toReal = Real.pi ^ 4 / (27 * (k : ℝ) ^ 4) := by
    simp only [Bk, MeasureTheory.volume_pi_pi, Fin.prod_univ_four, show (0 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, I0, I3, Real.volume_Icc]
    have hDiff3 : 3 * Real.pi / (2 * (k : ℝ)) - Real.pi / (2 * (k : ℝ)) = Real.pi / (k : ℝ) := by
      field_simp [hkPos.ne']; ring
    rw [sub_zero, hDiff3, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    ring
  have hVolFin : volume Bk ≠ ⊤ := by
    simp only [Bk, MeasureTheory.volume_pi_pi, Fin.prod_univ_four, show (0 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, I0, I3, Real.volume_Icc]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hIntBk : (volume Bk).toReal * ((k : ℝ) ^ 8 / (192 * Real.pi ^ 2)) ≤
      ∫ p in Bk, coulombIntegrand4D (packedParallelLoops k).1 p := by
    have hConst : ∫ _p in Bk, ((k : ℝ) ^ 8 / (192 * Real.pi ^ 2)) =
        (volume Bk).toReal * ((k : ℝ) ^ 8 / (192 * Real.pi ^ 2)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
    rw [← hConst]
    exact setIntegral_mono_on (integrableOn_const hVolFin)
      ((integrableOn_coulombIntegrand4D (packedParallelLoops k)).mono_set hBkSub) hBkMeas hPtLb
  have hIntBrill : ∫ p in Bk, coulombIntegrand4D (packedParallelLoops k).1 p ≤
      ∫ p in brillouin4D, coulombIntegrand4D (packedParallelLoops k).1 p :=
    setIntegral_mono_set (integrableOn_coulombIntegrand4D (packedParallelLoops k))
      (Filter.Eventually.of_forall fun p => coulombIntegrand4D_nonneg _ p)
      (Filter.Eventually.of_forall hBkSub)
  unfold coulombEnergy4D
  calc (k : ℝ) ^ 4 / (82944 * Real.pi ^ 2)
      = (1 / (2 * Real.pi) ^ 4) * ((Real.pi ^ 4 / (27 * (k : ℝ) ^ 4)) * ((k : ℝ) ^ 8 / (192 * Real.pi ^ 2))) := by
        field_simp [Real.pi_ne_zero, hkPos.ne']; ring
    _ = (1 / (2 * Real.pi) ^ 4) * ((volume Bk).toReal * ((k : ℝ) ^ 8 / (192 * Real.pi ^ 2))) := by rw [hVolBk]
    _ ≤ (1 / (2 * Real.pi) ^ 4) * ∫ p in brillouin4D, coulombIntegrand4D (packedParallelLoops k).1 p :=
        mul_le_mul_of_nonneg_left (hIntBk.trans hIntBrill) (by positivity)

/-- **Superlinear Divergence of Coulomb Energy per Unit Length for `{0, ±1}` Currents:**
Even restricted to unit-charge currents `∀ e, |J(e)| ≤ 1`, the ratio
`coulombEnergy4D (packedParallelLoops k) / ‖packedParallelLoops k‖₁` diverges to `+∞` as `k → ∞`. -/
theorem tendsto_coulombEnergy4D_div_l1Norm_atTop :
    Tendsto (fun k : ℕ => coulombEnergy4D (packedParallelLoops k) /
      (l1NormCurrent (packedParallelLoops k).1 : ℝ)) atTop atTop := by
  have hLin : Tendsto (fun k : ℕ => (k : ℝ) / (331776 * Real.pi ^ 2)) atTop atTop := by
    simpa [div_eq_mul_inv] using Tendsto.atTop_mul_const (by positivity : (0 : ℝ) < (331776 * Real.pi ^ 2)⁻¹)
      tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hLin
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [l1NormCurrent_packedParallelLoops k]
  push_cast
  calc (k : ℝ) / (331776 * Real.pi ^ 2)
      = ((k : ℝ) ^ 4 / (82944 * Real.pi ^ 2)) / (4 * (k : ℝ) ^ 3) := by field_simp [Real.pi_ne_zero, hkPos.ne']; ring
    _ ≤ coulombEnergy4D (packedParallelLoops k) / (4 * (k : ℝ) ^ 3) :=
        div_le_div_of_nonneg_right (coulombEnergy4D_packedParallelLoops_ge hk) (by positivity)

/-- **No Universal Linear-Length Lower Bound Even for `{0, ±1}` Unit-Charge Currents (`∀ β > 0`):**
Combining `u1BulkWilson_le_exp_neg_coulombEnergy` with `coulombEnergy4D_packedParallelLoops_ge`,
for EVERY `β > 0` and EVERY `c : ℝ`, there exists `J = packedParallelLoops k` with `∀ e, |J(e)| ≤ 1`
such that `u1BulkWilson β J < Real.exp (-c * (l1NormCurrent J.1 : ℝ))`. -/
theorem u1BulkWilson_no_universal_linear_length_bound_unit_charge {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    ∃ J : ClosedCurrentZ4, (∀ e : LinkZ4, |J.1 e| ≤ 1) ∧
      u1BulkWilson β J < Real.exp (-c * (l1NormCurrent J.1 : ℝ)) := by
  let k : ℕ := max 2 (Nat.ceil (2 * β * (331776 * Real.pi ^ 2) * (max 0 c + 1)) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkBig : 2 * β * (331776 * Real.pi ^ 2) * (max 0 c + 1) < (k : ℝ) := by
    have h1 : 2 * β * (331776 * Real.pi ^ 2) * (max 0 c + 1) ≤
        (Nat.ceil (2 * β * (331776 * Real.pi ^ 2) * (max 0 c + 1)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * β * (331776 * Real.pi ^ 2) * (max 0 c + 1)) + 1 : ℕ) ≤ k := le_max_right _ _
    have h2R : ((Nat.ceil (2 * β * (331776 * Real.pi ^ 2) * (max 0 c + 1)) : ℝ) + 1) ≤ (k : ℝ) := by
      exact_mod_cast h2
    linarith
  refine ⟨packedParallelLoops k, packedParallelLoops_unit_charge k, ?_⟩
  refine lt_of_le_of_lt (u1BulkWilson_le_exp_neg_coulombEnergy hβ (packedParallelLoops k)) ?_
  refine Real.exp_lt_exp.mpr ?_
  rw [l1NormCurrent_packedParallelLoops k]; push_cast
  have hE := coulombEnergy4D_packedParallelLoops_ge hk2
  have hCLe : c ≤ max 0 c + 1 := by linarith [le_max_right (0 : ℝ) c]
  have hStep1 : c * (4 * (k : ℝ) ^ 3) < (1 / (2 * β)) * ((k : ℝ) ^ 4 / (82944 * Real.pi ^ 2)) := by
    have hMul : 4 * (k : ℝ) ^ 3 * (2 * β * (331776 * Real.pi ^ 2) * (max 0 c + 1)) <
        4 * (k : ℝ) ^ 3 * (k : ℝ) := mul_lt_mul_of_pos_left hkBig (by positivity)
    have hDenPos : (0 : ℝ) < 2 * β * (82944 * Real.pi ^ 2) := by positivity
    rw [show (1 / (2 * β)) * ((k : ℝ) ^ 4 / (82944 * Real.pi ^ 2)) =
        (k : ℝ) ^ 4 / (2 * β * (82944 * Real.pi ^ 2)) by ring, lt_div_iff₀ hDenPos]
    have hC1 : c * (4 * (k : ℝ) ^ 3) * (2 * β * (82944 * Real.pi ^ 2)) ≤
        (max 0 c + 1) * (4 * (k : ℝ) ^ 3) * (2 * β * (82944 * Real.pi ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe (by positivity)) hDenPos.le
    have hEq : 4 * (k : ℝ) ^ 3 * (2 * β * (331776 * Real.pi ^ 2) * (max 0 c + 1)) =
        4 * ((max 0 c + 1) * (4 * (k : ℝ) ^ 3) * (2 * β * (82944 * Real.pi ^ 2))) := by ring
    have hK4 : 4 * (k : ℝ) ^ 3 * (k : ℝ) = 4 * (k : ℝ) ^ 4 := by ring
    linarith
  have hStep2 : (1 / (2 * β)) * ((k : ℝ) ^ 4 / (82944 * Real.pi ^ 2)) ≤
      (1 / (2 * β)) * coulombEnergy4D (packedParallelLoops k) :=
    mul_le_mul_of_nonneg_left hE (by positivity)
  linarith

end
end SymmetryPhysics.LatticeGauge.GeneralLoopBounds
