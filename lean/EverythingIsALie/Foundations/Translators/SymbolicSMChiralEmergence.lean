/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Gauge.StandardModel.CertifiedReductiveEnumerator
import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import Mathlib.Algebra.Polynomial.Roots

/-!
# Symbolic-Hypercharge Chiral Emergence for `SU(3) × SU(2) × U(1)`

Exhaustive, charge-box-free symbolic anomaly analysis over all nonempty multisets of the nine
non-Abelian `SU(3) × SU(2)` representations `{1, 3, 3̄} × {1, 2, 3}`:
1. Exact bridge from `SMNonAbRep` to `CertifiedReductiveEnumerator` (`multipletDim`,
   `repDynkinIndex`, `repCubicAnomaly`, `repWittenParity`, `nonAbelianCubicFree`,
   `wittenGlobalFree`, and `IsReductiveAnomalyFree`).
2. Polymorphic canonical sorted multiset enumerator (`enumMultisetsOfLen`, `enumMultisets`) with
   exact completeness and duplicate-freeness proofs.
3. Exact rational RREF nullspace solver (`rationalNullBasis`) for the `3 × k` linear anomaly system
   (`SU(3)² U(1)`, `SU(2)² U(1)`, `grav² U(1)`), real cone-dimension classifier (`ChargeSolutionDim`),
   binary-cubic rational root finder, binary-cubic quantization soundness
   (`symbolic_cubic_nonzero_dim_le_one`, strictly for `linNullity = 2`), and output-side neutrality
   readout bridge (`outputSide_neutrality_paramsOn_bridge`).
4. Kernel-verified exhaustive `k ≤ 5` emergence theorem (`sm_emerges_from_exhaustive_k_le_5`)
   separating strictly chiral spectra from spectra containing vector-like pairs, fundamental-only
   uniqueness of the Standard Model (`sm_unique_in_fundamentals_k_le_5`), and `k = 6`
   single-multiplet chiral extensions (`sm_k6_single_multiplet_extensions`).
-/

open MeasureTheory Set
open EverythingIsALie.Gauge.CertifiedReductive

namespace EverythingIsALie.Foundations
open EverythingIsALie.Foundations.Parameters

/-! ## 1. The Nine `SU(3) × SU(2)` Building Blocks and Exact Anomaly Bridge -/

/-- The nine non-Abelian `SU(3)_C × SU(2)_L` building blocks `{1, 3, 3̄} × {1, 2, 3}`. -/
inductive SMNonAbRep where
  | r11 | r12 | r13 | r31 | r32 | r33 | r3b1 | r3b2 | r3b3
  deriving DecidableEq, Repr, Ord

def SMNonAbRep.toNat : SMNonAbRep → ℕ
  | .r11 => 0 | .r12 => 1 | .r13 => 2 | .r31 => 3 | .r32 => 4 | .r33 => 5 | .r3b1 => 6 | .r3b2 => 7 | .r3b3 => 8
lemma SMNonAbRep.toNat_injective : Function.Injective SMNonAbRep.toNat := by
  intro a b h; cases a <;> cases b <;> simp [toNat] at h <;> rfl
instance : LinearOrder SMNonAbRep := LinearOrder.lift' SMNonAbRep.toNat SMNonAbRep.toNat_injective
def allNineReps : List SMNonAbRep := [.r11, .r12, .r13, .r31, .r32, .r33, .r3b1, .r3b2, .r3b3]
def fundamentalSixReps : List SMNonAbRep := [.r11, .r12, .r31, .r32, .r3b1, .r3b2]
def SMNonAbRep.toReps : SMNonAbRep → (Fin 2 → HighestWeight)
  | .r11 => ![hwTrivial, hwTrivial] | .r12 => ![hwTrivial, hwSUFund] | .r13 => ![hwTrivial, hwSUSym2]
  | .r31 => ![hwSUFund, hwTrivial] | .r32 => ![hwSUFund, hwSUFund] | .r33 => ![hwSUFund, hwSUSym2]
  | .r3b1 => ![hwSUAntifund 3, hwTrivial] | .r3b2 => ![hwSUAntifund 3, hwSUFund] | .r3b3 => ![hwSUAntifund 3, hwSUSym2]
def SMNonAbRep.d3 : SMNonAbRep → ℕ | .r11 | .r12 | .r13 => 1 | _ => 3
def SMNonAbRep.d2 : SMNonAbRep → ℕ | .r11 | .r31 | .r3b1 => 1 | .r12 | .r32 | .r3b2 => 2 | _ => 3
def SMNonAbRep.dim (r : SMNonAbRep) : ℕ := r.d3 * r.d2
def SMNonAbRep.cSU3 : SMNonAbRep → ℤ | .r11 | .r12 | .r13 => 0 | .r31 | .r3b1 => 1 | .r32 | .r3b2 => 2 | _ => 3
def SMNonAbRep.cSU2 : SMNonAbRep → ℤ
  | .r11 | .r31 | .r3b1 => 0 | .r12 => 1 | .r13 => 4 | .r32 | .r3b2 => 3 | .r33 | .r3b3 => 12
def SMNonAbRep.aSU3 : SMNonAbRep → ℤ
  | .r11 | .r12 | .r13 => 0 | .r31 => 1 | .r32 => 2 | .r33 => 3 | .r3b1 => -1 | .r3b2 => -2 | .r3b3 => -3
def SMNonAbRep.wittenOdd : SMNonAbRep → Bool | .r12 | .r32 | .r3b2 => true | _ => false

/-- Exact match between `SMNonAbRep` invariants and `CertifiedReductiveEnumerator`. -/
theorem smNonAbRep_invariants_match_certified (r : SMNonAbRep) :
    multipletDim smGroup r.toReps = (r.dim : ℚ) ∧
    2 * repDynkinIndex (.su 3) (r.toReps 0) * otherDim smGroup r.toReps 0 = (r.cSU3 : ℚ) ∧
    2 * repDynkinIndex (.su 2) (r.toReps 1) * otherDim smGroup r.toReps 1 = (r.cSU2 : ℚ) ∧
    repCubicAnomaly (.su 3) (r.toReps 0) * otherDim smGroup r.toReps 0 = (r.aSU3 : ℚ) ∧
    repCubicAnomaly (.su 2) (r.toReps 1) * otherDim smGroup r.toReps 1 = 0 ∧
    (if repWittenParity (.su 2) (r.toReps 1) then otherDim smGroup r.toReps 1 else 0) =
      if r.wittenOdd then (r.d3 : ℚ) else 0 := by
  cases r <;> decide +kernel

def attachSMRepCharges (M : List SMNonAbRep) (q : List ℤ) : List (ChiralMultiplet smGroup) :=
  (M.zip q).map fun p => ⟨p.1.toReps, ![p.2]⟩
def nonAbelianAnomalyFree (M : List SMNonAbRep) : Bool :=
  (M.map (·.aSU3)).sum == 0 && (M.filter (·.wittenOdd)).length % 2 == 0
private lemma smNonAbRep_d3_odd (r : SMNonAbRep) : r.d3 % 2 = 1 := by cases r <;> rfl
private lemma wittenGlobalCount_attach (M : List SMNonAbRep) (q : List ℤ) (hlen : M.length = q.length) :
    wittenGlobalCount smGroup (attachSMRepCharges M q) 1 = ((((M.filter (·.wittenOdd)).map (·.d3)).sum : ℕ) : ℚ) := by
  induction M generalizing q with
  | nil => cases q <;> simp [wittenGlobalCount, attachSMRepCharges] at hlen ⊢
  | cons r rs ih => cases q with
    | nil => simp at hlen
    | cons y ys =>
      have hrep := (smNonAbRep_invariants_match_certified r).2.2.2.2.2; have hrest := ih ys (by simpa using hlen)
      have hstep : wittenGlobalCount smGroup (attachSMRepCharges (r :: rs) (y :: ys)) 1 =
          (if repWittenParity (.su 2) (r.toReps 1) then otherDim smGroup r.toReps 1 else 0) +
          wittenGlobalCount smGroup (attachSMRepCharges rs ys) 1 := rfl
      rw [hstep, hrep, hrest]; cases hw : r.wittenOdd <;> simp [hw]
private lemma witten_d3_sum_mod_two (M : List SMNonAbRep) :
    ((M.filter (·.wittenOdd)).map (·.d3)).sum % 2 = (M.filter (·.wittenOdd)).length % 2 := by
  induction M with | nil => rfl | cons r rs ih =>
    cases hw : r.wittenOdd <;> simp [hw]; · exact ih
    have := smNonAbRep_d3_odd r; omega
private lemma nonAbelianCubicSum_attach (M : List SMNonAbRep) (q : List ℤ) (hlen : M.length = q.length) :
    nonAbelianCubicSum smGroup (attachSMRepCharges M q) 0 = (((M.map (·.aSU3)).sum : ℤ) : ℚ) ∧
    nonAbelianCubicSum smGroup (attachSMRepCharges M q) 1 = 0 := by
  induction M generalizing q with
  | nil => cases q <;> simp [nonAbelianCubicSum, attachSMRepCharges] at hlen ⊢
  | cons r rs ih => cases q with
    | nil => simp at hlen
    | cons y ys =>
      obtain ⟨h0, h1⟩ := ih ys (by simpa using hlen)
      have hr0 := (smNonAbRep_invariants_match_certified r).2.2.2.1; have hr1 := (smNonAbRep_invariants_match_certified r).2.2.2.2.1
      have hs0 : nonAbelianCubicSum smGroup (attachSMRepCharges (r :: rs) (y :: ys)) 0 =
          repCubicAnomaly (.su 3) (r.toReps 0) * otherDim smGroup r.toReps 0 + nonAbelianCubicSum smGroup (attachSMRepCharges rs ys) 0 := rfl
      have hs1 : nonAbelianCubicSum smGroup (attachSMRepCharges (r :: rs) (y :: ys)) 1 =
          repCubicAnomaly (.su 2) (r.toReps 1) * otherDim smGroup r.toReps 1 + nonAbelianCubicSum smGroup (attachSMRepCharges rs ys) 1 := rfl
      rw [hs0, hs1, hr0, hr1, h0, h1]; exact ⟨by simp, by simp⟩
/-- Exact equivalence between `nonAbelianAnomalyFree` and `nonAbelianCubicFree ∧ wittenGlobalFree`. -/
theorem nonAbelianAnomalyFree_iff_certified (M : List SMNonAbRep) (q : List ℤ) (hlen : M.length = q.length) :
    nonAbelianAnomalyFree M = true ↔
      nonAbelianCubicFree smGroup (attachSMRepCharges M q) ∧ wittenGlobalFree smGroup (attachSMRepCharges M q) := by
  obtain ⟨hc0, hc1⟩ := nonAbelianCubicSum_attach M q hlen
  have hw := wittenGlobalCount_attach M q hlen; have hmod := witten_d3_sum_mod_two M
  have hcub : nonAbelianCubicFree smGroup (attachSMRepCharges M q) ↔ (M.map (·.aSU3)).sum = 0 := by
    refine ⟨fun h => by have := h 0; rw [hc0] at this; exact_mod_cast this, fun h i => ?_⟩
    fin_cases i
    · change nonAbelianCubicSum smGroup (attachSMRepCharges M q) 0 = 0; rw [hc0]; exact_mod_cast h
    · exact hc1
  have hwit : wittenGlobalFree smGroup (attachSMRepCharges M q) ↔ (M.filter (·.wittenOdd)).length % 2 = 0 := by
    have hev : ∀ n : ℕ, isEvenInt (n : ℚ) = true ↔ n % 2 = 0 := fun n => by simp [isEvenInt]; omega
    refine ⟨fun h => by have h1 := h 1 rfl; rw [hw, hev, hmod] at h1; exact h1, fun h i hi => ?_⟩
    fin_cases i
    · simp [SimpleFactor.hasWittenAnomaly] at hi
    · change isEvenInt (wittenGlobalCount smGroup (attachSMRepCharges M q) 1) = true; rw [hw, hev, hmod]; exact h
  simp only [nonAbelianAnomalyFree, Bool.and_eq_true, beq_iff_eq, hcub, hwit]

/-! ## 2. Polymorphic Canonical Sorted Multiset Enumerator -/

def enumMultisetsOfLen {α : Type*} : List α → ℕ → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: as, k + 1 => ((enumMultisetsOfLen (a :: as) k).map (a :: ·)) ++ enumMultisetsOfLen as (k + 1)
termination_by l k => l.length + k
def enumMultisets {α : Type*} (pool : List α) (maxK : ℕ) : List (List α) :=
  ((List.range maxK).map (· + 1)).flatMap (enumMultisetsOfLen pool)
theorem mem_enumMultisetsOfLen_iff {α : Type*} [LinearOrder α] :
    ∀ (pool : List α) (k : ℕ), pool.Pairwise (· < ·) →
      ∀ M : List α, M ∈ enumMultisetsOfLen pool k ↔ M.length = k ∧ M.Pairwise (· ≤ ·) ∧ ∀ x ∈ M, x ∈ pool
  | _, 0, _, M => by unfold enumMultisetsOfLen; simp only [List.mem_singleton, List.length_eq_zero_iff]; exact ⟨fun h => by subst h; simp, fun ⟨h, _, _⟩ => h⟩
  | [], k + 1, _, M => by unfold enumMultisetsOfLen; simp only [List.not_mem_nil, false_iff]; rintro ⟨hlen, _, hmem⟩; cases M with | nil => simp at hlen | cons x _ => exact hmem x (by simp)
  | a :: as, k + 1, hp, M => by
    have hpas : as.Pairwise (· < ·) := (List.pairwise_cons.mp hp).2; have hlt : ∀ x ∈ as, a < x := (List.pairwise_cons.mp hp).1
    have ih1 := mem_enumMultisetsOfLen_iff (a :: as) k hp; have ih2 := mem_enumMultisetsOfLen_iff as (k + 1) hpas
    rw [enumMultisetsOfLen, List.mem_append, List.mem_map]; constructor
    · rintro (⟨t, ht, rfl⟩ | h2)
      · obtain ⟨htl, htp, htm⟩ := (ih1 t).mp ht
        refine ⟨by simp [htl], List.pairwise_cons.mpr ⟨fun x hx => ?_, htp⟩, fun x hx => ?_⟩
        · rcases List.mem_cons.mp (htm x hx) with rfl | hxa; exact le_rfl; exact (hlt x hxa).le
        · rcases List.mem_cons.mp hx with rfl | hxt; exact List.mem_cons_self ..; exact htm x hxt
      · obtain ⟨hl, hpw, hm⟩ := (ih2 M).mp h2; exact ⟨hl, hpw, fun x hx => List.mem_cons_of_mem _ (hm x hx)⟩
    · rintro ⟨hlen, hpw, hmem⟩; cases M with
      | nil => simp at hlen
      | cons b t =>
        rcases List.mem_cons.mp (hmem b (by simp)) with rfl | hba
        · left; exact ⟨t, (ih1 t).mpr ⟨by simpa using hlen, (List.pairwise_cons.mp hpw).2, fun x hx => hmem x (by simp [hx])⟩, rfl⟩
        · right; refine (ih2 (b :: t)).mpr ⟨hlen, hpw, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxt; exact hba
          have hax : a < x := lt_of_lt_of_le (hlt b hba) ((List.pairwise_cons.mp hpw).1 x hxt)
          rcases List.mem_cons.mp (hmem x (by simp [hxt])) with rfl | hxa; exact (lt_irrefl x hax).elim; exact hxa
termination_by pool k => pool.length + k
theorem enumMultisetsOfLen_nodup {α : Type*} [LinearOrder α] :
    ∀ (pool : List α) (k : ℕ), pool.Pairwise (· < ·) → (enumMultisetsOfLen pool k).Nodup
  | _, 0, _ => by unfold enumMultisetsOfLen; simp
  | [], _ + 1, _ => by unfold enumMultisetsOfLen; simp
  | a :: as, k + 1, hp => by
    have hpas : as.Pairwise (· < ·) := (List.pairwise_cons.mp hp).2; have hlt : ∀ x ∈ as, a < x := (List.pairwise_cons.mp hp).1
    rw [enumMultisetsOfLen, List.nodup_append]
    refine ⟨(enumMultisetsOfLen_nodup (a :: as) k hp).map fun _ _ h => (List.cons.inj h).2,
      enumMultisetsOfLen_nodup as (k + 1) hpas, fun l₁ hl₁ l₂ hl₂ hEq => ?_⟩
    subst hEq; rcases List.mem_map.mp hl₁ with ⟨t, _, rfl⟩
    exact lt_irrefl a (hlt a (((mem_enumMultisetsOfLen_iff as (k + 1) hpas (a :: t)).mp hl₂).2.2 a (by simp)))
termination_by pool k => pool.length + k
theorem mem_enumMultisets_iff {α : Type*} [LinearOrder α] {pool : List α} (hp : pool.Pairwise (· < ·)) (maxK : ℕ) (M : List α) :
    M ∈ enumMultisets pool maxK ↔ 1 ≤ M.length ∧ M.length ≤ maxK ∧ M.Pairwise (· ≤ ·) ∧ ∀ x ∈ M, x ∈ pool := by
  simp only [enumMultisets, List.mem_flatMap, List.mem_map, List.mem_range]; constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hM⟩; obtain ⟨hl, hpw, hm⟩ := (mem_enumMultisetsOfLen_iff pool (i + 1) hp M).mp hM; exact ⟨by omega, by omega, hpw, hm⟩
  · rintro ⟨h1, hmax, hpw, hm⟩; exact ⟨M.length, ⟨M.length - 1, by omega, by omega⟩, (mem_enumMultisetsOfLen_iff pool M.length hp M).mpr ⟨rfl, hpw, hm⟩⟩
theorem enumMultisets_nodup {α : Type*} [LinearOrder α] {pool : List α} (hp : pool.Pairwise (· < ·)) (maxK : ℕ) : (enumMultisets pool maxK).Nodup := by
  unfold enumMultisets; rw [List.nodup_flatMap]
  refine ⟨fun k _ => enumMultisetsOfLen_nodup pool k hp,
    (List.nodup_range.map fun _ _ h => by omega).imp fun {k₁ k₂} hne => List.disjoint_left.mpr fun M h₁ h₂ =>
      hne (((mem_enumMultisetsOfLen_iff pool k₁ hp M).mp h₁).1.symm.trans ((mem_enumMultisetsOfLen_iff pool k₂ hp M).mp h₂).1)⟩

/-! ## 3. Exact Rational RREF Nullspace Solver and Real Cone-Dimension Classification -/

def linAnomalyMat (M : List SMNonAbRep) : List (List ℚ) :=
  [M.map fun r => (r.cSU3 : ℚ), M.map fun r => (r.cSU2 : ℚ), M.map fun r => (r.dim : ℚ)]
def dotQ (u v : List ℚ) : ℚ := ((u.zip v).map fun p => p.1 * p.2).sum
private def rrefElimCol (rows : List (List ℚ)) (pivIdx col : ℕ) : List (List ℚ) × Option ℕ :=
  match (List.range rows.length).find? fun i => decide (pivIdx ≤ i) && ((rows.getD i []).getD col 0 != 0) with
  | none => (rows, none)
  | some p =>
      let rP := rows.getD p []; let rI := rows.getD pivIdx []; let normRow := rP.map (· / rP.getD col 0)
      let swapped := (List.range rows.length).map fun i =>
        if i == pivIdx then normRow else if i == p then rI else rows.getD i []
      let elim := (List.range swapped.length).map fun i =>
        let row := swapped.getD i []
        if i == pivIdx then row else let f := row.getD col 0
          if f == 0 then row else (row.zip normRow).map fun pr => pr.1 - f * pr.2
      (elim, some col)
def rationalRREF (A : List (List ℚ)) (k : ℕ) : List (List ℚ) × List ℕ :=
  (List.range k).foldl (fun (st : List (List ℚ) × List ℕ) col =>
    let (rows', mp) := rrefElimCol st.1 st.2.length col
    match mp with | none => (rows', st.2) | some pc => (rows', st.2 ++ [pc])) (A, [])
def rationalNullBasis (A : List (List ℚ)) (k : ℕ) : List (List ℚ) :=
  let (rref, pivots) := rationalRREF A k
  ((List.range k).filter fun c => !pivots.contains c).map fun fc =>
    (List.range k).map fun j =>
      if j == fc then (1 : ℚ) else match (List.range pivots.length).find? fun rIdx => pivots.getD rIdx 0 == j with
        | some rIdx => -((rref.getD rIdx []).getD fc 0) | none => 0
def nullBasisInKer (M : List SMNonAbRep) : Bool :=
  let A := linAnomalyMat M; (rationalNullBasis A M.length).all fun v => A.all fun row => dotQ row v == 0
def cubicValQ (M : List SMNonAbRep) (v : List ℚ) : ℚ := ((M.zip v).map fun p => (p.1.dim : ℚ) * p.2 ^ 3).sum
def binaryCubicCoeffs (M : List SMNonAbRep) (u v : List ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let tr := M.zip (u.zip v)
  ((tr.map fun p => (p.1.dim : ℚ) * p.2.1 ^ 3).sum, (tr.map fun p => 3 * (p.1.dim : ℚ) * p.2.1 ^ 2 * p.2.2).sum,
   (tr.map fun p => 3 * (p.1.dim : ℚ) * p.2.1 * p.2.2 ^ 2).sum, (tr.map fun p => (p.1.dim : ℚ) * p.2.2 ^ 3).sum)
def cubicFormNonzero (M : List SMNonAbRep) (basis : List (List ℚ)) : Bool :=
  let m := basis.length
  (List.range m).any fun a => (List.range m).any fun b => (List.range m).any fun c =>
    decide (a ≤ b ∧ b ≤ c) && let va := basis.getD a []; let vb := basis.getD b []; let vc := basis.getD c []
    (((List.range M.length).map fun i => ((M.getD i .r11).dim : ℚ) * va.getD i 0 * vb.getD i 0 * vc.getD i 0).sum != 0)
def primIntVec (v : List ℚ) : List ℤ :=
  let lcmDen := v.foldl (fun acc q => Nat.lcm acc q.den) 1
  let iv := v.map fun q => q.num * ((lcmDen / q.den : ℕ) : ℤ)
  let g := iv.foldl (fun acc x => Nat.gcd acc x.natAbs) 0
  let red := if g == 0 then iv else iv.map (· / (g : ℤ))
  match red.find? (· != 0) with | some x => if x < 0 then red.map (- ·) else red | none => red
private def posDivisors (n : ℕ) : List ℕ :=
  if n == 0 then [] else (List.range (Nat.sqrt n)).flatMap fun i =>
    let d := i + 1; if n % d == 0 then if d * d == n then [d] else [d, n / d] else []
private def evalHomogPoly (coeffs : List ℤ) (p q : ℤ) : ℤ :=
  ((List.range coeffs.length).map fun i => coeffs.getD i 0 * p ^ (coeffs.length - 1 - i) * q ^ i).sum
def binaryCubicRatRoots (c3 c2 c1 c0 : ℚ) : List (ℤ × ℤ) :=
  let raw := primIntVec [c3, c2, c1, c0]
  let rInf : List (ℤ × ℤ) := if raw.getD 0 0 == 0 then [(1, 0)] else []
  let rZero : List (ℤ × ℤ) := if raw.getD 3 0 == 0 then [(0, 1)] else []
  let stripped := ((raw.dropWhile (· == 0)).reverse.dropWhile (· == 0)).reverse
  let rFin : List (ℤ × ℤ) := if stripped.length < 2 then [] else
    (posDivisors (stripped.getD (stripped.length - 1) 0).natAbs).flatMap fun p =>
      (posDivisors (stripped.getD 0 0).natAbs).flatMap fun q =>
        if Nat.gcd p q == 1 then ([((p : ℤ), (q : ℤ)), (-(p : ℤ), (q : ℤ))]).filter fun pr =>
          evalHomogPoly stripped pr.1 pr.2 == 0 else []
  (rInf ++ rZero ++ rFin).dedup
/-- Exact real-cone classification of the symbolic hypercharge solution set in `ℝ^k`. -/
inductive ChargeSolutionDim where
  | zeroOnly | oneDimExactQuant (linNullity : ℕ) (ratRays : List (List ℤ)) | multiDim (linNullity : ℕ) (realConeDim : ℕ)
  deriving DecidableEq, Repr
def ChargeSolutionDim.realConeDim : ChargeSolutionDim → ℕ
  | .zeroOnly => 0 | .oneDimExactQuant _ _ => 1 | .multiDim _ d => d
def classifySymbolicHypercharge (M : List SMNonAbRep) : ChargeSolutionDim :=
  match rationalNullBasis (linAnomalyMat M) M.length with
  | [] => .zeroOnly
  | [v] => if cubicValQ M v == 0 then .oneDimExactQuant 1 [primIntVec v] else .zeroOnly
  | [u, v] =>
      let (c3, c2, c1, c0) := binaryCubicCoeffs M u v
      if c3 == 0 && c2 == 0 && c1 == 0 && c0 == 0 then .multiDim 2 2
      else .oneDimExactQuant 2 (((binaryCubicRatRoots c3 c2 c1 c0).map fun ab =>
        primIntVec ((u.zip v).map fun uv => (ab.1 : ℚ) * uv.1 + (ab.2 : ℚ) * uv.2)).dedup)
  | bs => let d := bs.length; if cubicFormNonzero M bs then .multiDim d (d - 1) else .multiDim d d

/-! ## 4. Binary-Cubic Soundness (`linNullity = 2`) and Output-Side Neutrality `paramsOn` Bridge -/

def binaryCubicLocus {k : ℕ} (d u v : Fin k → ℝ) : Set (Obs k) :=
  {y : Obs k | ∃ a b : ℝ, (∀ i, y i = a * u i + b * v i) ∧ ∑ i, d i * (y i) ^ 3 = 0}

private lemma binary_cubic_expand {k : ℕ} (d u v : Fin k → ℝ) (a b : ℝ) :
    ∑ i : Fin k, d i * (a * u i + b * v i) ^ 3 =
      (∑ i, d i * u i ^ 3) * a ^ 3 + (∑ i, 3 * d i * u i ^ 2 * v i) * a ^ 2 * b +
      (∑ i, 3 * d i * u i * v i ^ 2) * a * b ^ 2 + (∑ i, d i * v i ^ 3) * b ^ 3 := by
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- **Binary-Cubic Symbolic Quantization Soundness (strictly for `linNullity = 2`):**
If `P(a, b) ≠ 0`, its real zero locus in `ℝ^k` lies in a union of at most `3` lines (`paramDim ≤ 1`);
if `P ≡ 0` with linearly independent `u, v`, it spans a 2D subspace (`paramDim = 2`). -/
theorem symbolic_cubic_nonzero_dim_le_one {k : ℕ} (d u v : Fin k → ℝ) :
    let c3 := ∑ i, d i * u i ^ 3; let c2 := ∑ i, 3 * d i * u i ^ 2 * v i
    let c1 := ∑ i, 3 * d i * u i * v i ^ 2; let c0 := ∑ i, d i * v i ^ 3
    ((c3 ≠ 0 ∨ c2 ≠ 0 ∨ c1 ≠ 0 ∨ c0 ≠ 0) →
      (∃ (L : Finset (Obs k)), L.card ≤ 3 ∧
        binaryCubicLocus d u v ⊆ ⋃ w ∈ L, Set.range (fun t : ℝ => t • w)) ∧
      paramDim (binaryCubicLocus d u v) ≤ 1) ∧
    ((c3 = 0 ∧ c2 = 0 ∧ c1 = 0 ∧ c0 = 0) →
      (∀ a b : ℝ, (∀ i, a * u i + b * v i = 0) → a = 0 ∧ b = 0) →
      paramDim (binaryCubicLocus d u v) = 2) := by
  intro c3 c2 c1 c0
  have hline_dim : ∀ w : Obs k, paramDim (Set.range (fun t : ℝ => t • w)) ≤ 1 := fun w => by
    let g : (Fin 1 → ℝ) → Obs k := fun x i => x 0 * w i
    have hrg : Set.range (fun t : ℝ => t • w) = Set.range g := by
      ext y; simp only [Set.mem_range, g]
      exact ⟨fun ⟨t, ht⟩ => ⟨![t], funext fun i => by simpa using congrFun ht i⟩,
        fun ⟨x, hx⟩ => ⟨x 0, funext fun i => by simpa using congrFun hx i⟩⟩
    rw [hrg]; exact params_le_input_dim g (differentiable_pi.mpr fun i => (differentiable_apply 0).mul_const (w i))
  constructor
  · intro hne
    let p : Polynomial ℝ := Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
      Polynomial.C c1 * Polynomial.X + Polynomial.C c0
    have hp_eval : ∀ t : ℝ, p.eval t = c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0 := fun t => by
      simp [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
    have hp_ne : p ≠ 0 := fun hp0 => by
      have hc : ∀ n, p.coeff n = 0 := fun n => by rw [hp0, Polynomial.coeff_zero]
      have h0 : p.coeff 0 = c0 := by simp [p, Polynomial.coeff_X_pow]
      have h1 : p.coeff 1 = c1 := by simp [p, Polynomial.coeff_X_pow]
      have h2 : p.coeff 2 = c2 := by simp [p, Polynomial.coeff_X_pow]
      have h3 : p.coeff 3 = c3 := by simp [p, Polynomial.coeff_X_pow]
      rcases hne with h | h | h | h
      · exact h (h3 ▸ hc 3)
      · exact h (h2 ▸ hc 2)
      · exact h (h1 ▸ hc 1)
      · exact h (h0 ▸ hc 0)
    have hdeg_le : p.natDegree ≤ 3 := by
      have d3 : (Polynomial.C c3 * Polynomial.X ^ 3).natDegree ≤ 3 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have d2 : (Polynomial.C c2 * Polynomial.X ^ 2).natDegree ≤ 2 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have d1 : (Polynomial.C c1 * Polynomial.X).natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have d0 : (Polynomial.C c0).natDegree ≤ 0 := by simp
      exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le d3 (by omega))) (by omega))) (by omega))
    let rootDirs : Finset (Obs k) := p.roots.toFinset.image (fun r => r • u + v)
    let L : Finset (Obs k) := if c3 = 0 then insert u rootDirs else if rootDirs.Nonempty then rootDirs else {0}
    have hLne : L.Nonempty := by
      by_cases hc3 : c3 = 0; · simp [L, hc3]
      by_cases hr : rootDirs.Nonempty <;> simp [L, hc3, hr]
    have hcard : L.card ≤ 3 := by
      have hr_le : p.roots.toFinset.card ≤ p.natDegree := (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
      by_cases hc3 : c3 = 0
      · have hp_deg2 : p.natDegree ≤ 2 := by
          have hp2 : p = Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := by simp [p, hc3]
          rw [hp2]
          have d2 : (Polynomial.C c2 * Polynomial.X ^ 2).natDegree ≤ 2 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          have d1 : (Polynomial.C c1 * Polynomial.X).natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          have d0 : (Polynomial.C c0).natDegree ≤ 0 := by simp
          exact (Polynomial.natDegree_add_le _ _).trans
            (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le d2 (by omega))) (by omega))
        simp only [L, hc3, ↓reduceIte]
        have h1 := Finset.card_insert_le u rootDirs; have h2 : rootDirs.card ≤ p.roots.toFinset.card := Finset.card_image_le; omega
      · by_cases hr : rootDirs.Nonempty
        · simp only [L, hc3, hr, ↓reduceIte]; exact Finset.card_image_le.trans (hr_le.trans hdeg_le)
        · simp [L, hc3, hr]
    have hcov : binaryCubicLocus d u v ⊆ ⋃ w ∈ L, Set.range (fun t : ℝ => t • w) := by
      rintro y ⟨a, b, hy, hcub⟩
      have hexp : c3 * a ^ 3 + c2 * a ^ 2 * b + c1 * a * b ^ 2 + c0 * b ^ 3 = 0 := by
        have hsum : ∑ i : Fin k, d i * (a * u i + b * v i) ^ 3 = 0 := by simpa [hy] using hcub
        rwa [binary_cubic_expand d u v a b] at hsum
      by_cases hb : b = 0
      · subst hb
        simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)] at hexp
        by_cases ha : a = 0
        · subst ha; obtain ⟨w, hw⟩ := hLne; exact Set.mem_biUnion hw ⟨0, funext fun i => by simp [hy i]⟩
        · have hc3 : c3 = 0 := (mul_eq_zero.mp hexp).resolve_right (pow_ne_zero 3 ha)
          exact Set.mem_biUnion (show u ∈ L by simp [L, hc3]) ⟨a, funext fun i => by simp [hy i]⟩
      · have hroot : p.IsRoot (a / b) := by
          rw [Polynomial.IsRoot.def, hp_eval]
          have hmul : (c3 * (a / b) ^ 3 + c2 * (a / b) ^ 2 + c1 * (a / b) + c0) * b ^ 3 =
              c3 * a ^ 3 + c2 * a ^ 2 * b + c1 * a * b ^ 2 + c0 * b ^ 3 := by field_simp [hb]
          exact (mul_eq_zero.mp (by rw [hmul, hexp])).resolve_right (pow_ne_zero 3 hb)
        have hmem_rd : (a / b) • u + v ∈ rootDirs :=
          Finset.mem_image.mpr ⟨a / b, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr hroot), rfl⟩
        have hwL : (a / b) • u + v ∈ L := by
          by_cases hc3 : c3 = 0
          · simp [L, hc3, hmem_rd]
          · simp [L, hc3, show rootDirs.Nonempty from ⟨_, hmem_rd⟩, hmem_rd]
        refine Set.mem_biUnion hwL ⟨b, funext fun i => ?_⟩
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hy i]; field_simp [hb]
    have hdim : paramDim (binaryCubicLocus d u v) ≤ 1 := by
      refine (paramDim_mono hcov).trans ?_
      have hbi : (⋃ w ∈ L, Set.range (fun t : ℝ => t • w)) =
          ⋃ w : {w // w ∈ L}, Set.range (fun t : ℝ => t • w.1) := by ext y; simp
      rw [hbi]; exact paramDim_iUnion_le _ fun w => hline_dim w.1
    exact ⟨⟨L, hcard, hcov⟩, hdim⟩
  · rintro ⟨hc3, hc2, hc1, hc0⟩ hind
    let F : (Fin 2 → ℝ) →L[ℝ] Obs k :=
      ContinuousLinearMap.pi fun i => u i • ContinuousLinearMap.proj 0 + v i • ContinuousLinearMap.proj 1
    have hrg : binaryCubicLocus d u v = Set.range F := by
      ext y; constructor
      · rintro ⟨a, b, hy, _⟩; exact ⟨![a, b], funext fun i => by simp [F, hy i, mul_comm]⟩
      · rintro ⟨x, rfl⟩
        refine ⟨x 0, x 1, fun i => by simp [F, mul_comm], ?_⟩
        have hsum : ∑ i : Fin k, d i * (F x i) ^ 3 = ∑ i : Fin k, d i * (x 0 * u i + x 1 * v i) ^ 3 :=
          Finset.sum_congr rfl fun i _ => by simp [F, mul_comm]
        rw [hsum, binary_cubic_expand d u v (x 0) (x 1)]
        change c3 * x 0 ^ 3 + c2 * x 0 ^ 2 * x 1 + c1 * x 0 * x 1 ^ 2 + c0 * x 1 ^ 3 = 0
        rw [hc3, hc2, hc1, hc0]; ring
    rw [hrg]; refine le_antisymm (params_le_input_dim F F.differentiable) ?_
    have hker : LinearMap.ker (F : (Fin 2 → ℝ) →ₗ[ℝ] Obs k) = ⊥ := by
      rw [LinearMap.ker_eq_bot']; intro x hx
      obtain ⟨hx0, hx1⟩ := hind (x 0) (x 1) fun i => by simpa [F, mul_comm] using congrFun hx i
      funext j; fin_cases j <;> assumption
    have hrank : Module.finrank ℝ (LinearMap.range (F : (Fin 2 → ℝ) →ₗ[ℝ] Obs k)) = 2 := by
      have h := LinearMap.finrank_range_add_finrank_ker (F : (Fin 2 → ℝ) →ₗ[ℝ] Obs k)
      rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at h; exact h
    have hle := finrank_range_le_paramDim (F.hasStrictFDerivAt (x := 0)) Filter.univ_mem
    rw [Set.image_univ, hrank] at hle; exact hle

/-- Electroweak neutrality readout `(q_n, q_p + q_e, q_ν)` normalized to the `SU(2)_L` isospin /
W-boson charge unit (`q_ν - q_e = q_u - q_d = 1`, i.e., `Q = T_3 + Y / (2 yH)` with
`yH = yE + yL`). This equals `|q_e|` when `q_ν = 0` and has `q_e = -1 - ε` (differing from `-1`
by `O(ε) ≈ 10⁻²¹` at experimental bounds) along the Dirac `B - L` family. -/
noncomputable def neutralityChargeReadout (yQ yL yE : ℝ) : Obs 3 :=
  let yH := yE + yL
  ![-(1 / 2) + 3 * yQ / (2 * yH), (3 * yQ + yL) / (2 * yH), 1 / 2 + yL / (2 * yH)]

/-- **Output-Side Neutrality `paramsOn` Bridge:** separates input hypercharge `coneDim` from
output-side `Foundations.Parameters.paramsOn` on `(q_n, q_p + q_e, q_ν)` — `paramsOn = 0` (`3` tested
predictions) for SM / Majorana `SM + ν_R` (`coneDim = 1`), `paramsOn = 1` (`2` tested predictions)
for Dirac `SM + ν_R` (`coneDim = 2`), and `paramsOn = 0 < coneDim - 1` when an extra dark
vector-like charge direction is invisible to the charge readout. -/
theorem outputSide_neutrality_paramsOn_bridge :
    let smCone := {t : ℝ | t ≠ 0}; let pairCone := {p : ℝ × ℝ | p.1 ≠ 0}
    let fSM : ℝ → Obs 3 := fun t => neutralityChargeReadout (1 * t) (-3 * t) (6 * t)
    let fDirac : ℝ × ℝ → Obs 3 := fun p =>
      neutralityChargeReadout (p.1 + p.2) (-3 * p.1 - 3 * p.2) (6 * p.1 + 3 * p.2)
    let fDark : ℝ × ℝ → Obs 3 := fun p => neutralityChargeReadout (1 * p.1) (-3 * p.1) (6 * p.1)
    (fSM '' smCone = {(0 : Obs 3)} ∧ paramsOn fSM smCone = 0 ∧ testedPredictionsOn 3 0 fSM smCone = 3) ∧
    (fDirac '' pairCone = {y : Obs 3 | ∃ ε : ℝ, y = ![ε, 0, -ε]} ∧
      paramsOn fDirac pairCone = 1 ∧ testedPredictionsOn 3 0 fDirac pairCone = 2) ∧
    (fDark '' pairCone = {(0 : Obs 3)} ∧ paramsOn fDark pairCone = 0 ∧ paramsOn fDark pairCone < 2 - 1) := by
  dsimp only
  have hproj : testedProj 3 0 = id := funext fun _ => funext fun _ => rfl
  have hSM_img : (fun t : ℝ => neutralityChargeReadout (1 * t) (-3 * t) (6 * t)) '' {t : ℝ | t ≠ 0} = {(0 : Obs 3)} := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨t, ht, h⟩ => h ▸ funext fun i => by fin_cases i <;> simp [neutralityChargeReadout] <;> field_simp [ht] <;> ring,
      fun h => h ▸ ⟨1, one_ne_zero, funext fun i => by fin_cases i <;> norm_num [neutralityChargeReadout]⟩⟩
  have hDark_img : (fun p : ℝ × ℝ => neutralityChargeReadout (1 * p.1) (-3 * p.1) (6 * p.1)) '' {p : ℝ × ℝ | p.1 ≠ 0} = {(0 : Obs 3)} := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨t, _⟩, ht, h⟩ => h ▸ funext fun i => by fin_cases i <;> simp [neutralityChargeReadout] <;> field_simp [ht] <;> ring,
      fun h => h ▸ ⟨(1, 0), one_ne_zero, funext fun i => by fin_cases i <;> norm_num [neutralityChargeReadout]⟩⟩
  have hDirac_img : (fun p : ℝ × ℝ => neutralityChargeReadout (p.1 + p.2) (-3 * p.1 - 3 * p.2) (6 * p.1 + 3 * p.2)) ''
      {p : ℝ × ℝ | p.1 ≠ 0} = {y : Obs 3 | ∃ ε : ℝ, y = ![ε, 0, -ε]} := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨⟨t, a⟩, ht, rfl⟩; refine ⟨a / (2 * t), funext fun i => ?_⟩
      fin_cases i <;> simp [neutralityChargeReadout] <;> first | (left; ring) | (field_simp [ht]; ring)
    · rintro ⟨ε, rfl⟩; refine ⟨(1, 2 * ε), one_ne_zero, funext fun i => ?_⟩
      fin_cases i <;> simp [neutralityChargeReadout] <;> first | (left; ring) | ring
  have hp0 : paramsOn (fun t : ℝ => neutralityChargeReadout (1 * t) (-3 * t) (6 * t)) {t : ℝ | t ≠ 0} = 0 := by
    unfold paramsOn; rw [hSM_img]; exact paramDim_singleton 0
  have hpDark : paramsOn (fun p : ℝ × ℝ => neutralityChargeReadout (1 * p.1) (-3 * p.1) (6 * p.1)) {p : ℝ × ℝ | p.1 ≠ 0} = 0 := by
    unfold paramsOn; rw [hDark_img]; exact paramDim_singleton 0
  have hp1 : paramsOn (fun p : ℝ × ℝ => neutralityChargeReadout (p.1 + p.2) (-3 * p.1 - 3 * p.2) (6 * p.1 + 3 * p.2))
      {p : ℝ × ℝ | p.1 ≠ 0} = 1 := by
    unfold paramsOn; rw [hDirac_img]
    let lineMap : (Fin 1 → ℝ) → Obs 3 := fun u => ![u 0, 0, -u 0]
    have hrg : {y : Obs 3 | ∃ ε : ℝ, y = ![ε, 0, -ε]} = Set.range lineMap := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_range, lineMap]
      exact ⟨fun ⟨ε, hε⟩ => ⟨![ε], hε.symm⟩, fun ⟨u, hu⟩ => ⟨u 0, hu.symm⟩⟩
    have hle : paramDim {y : Obs 3 | ∃ ε : ℝ, y = ![ε, 0, -ε]} ≤ 1 := by
      rw [hrg]; exact params_le_input_dim lineMap (differentiable_pi.mpr fun i => by
        fin_cases i; exact differentiable_apply 0; exact differentiable_const 0; exact (differentiable_apply 0).neg)
    have hge : 1 ≤ paramDim {y : Obs 3 | ∃ ε : ℝ, y = ![ε, 0, -ε]} := by
      let π0 : Obs 3 → Obs 1 := fun y _ => y 0
      have hsurj : π0 '' {y : Obs 3 | ∃ ε : ℝ, y = ![ε, 0, -ε]} = Set.univ :=
        Set.eq_univ_of_forall fun z => ⟨![z 0, 0, -z 0], ⟨z 0, rfl⟩, funext fun i => by fin_cases i; rfl⟩
      calc 1 = paramDim (π0 '' {y : Obs 3 | ∃ ε : ℝ, y = ![ε, 0, -ε]}) := by rw [hsurj, paramDim_univ]
        _ ≤ paramDim {y : Obs 3 | ∃ ε : ℝ, y = ![ε, 0, -ε]} :=
            paramDim_image_le _ (differentiable_pi.mpr fun _ => differentiable_apply 0)
    omega
  refine ⟨⟨hSM_img, hp0, ?_⟩, ⟨hDirac_img, hp1, ?_⟩, ⟨hDark_img, hpDark, by omega⟩⟩
  · unfold testedPredictionsOn predictionsOn; rw [hproj, Function.id_comp, hp0]
  · unfold testedPredictionsOn predictionsOn; rw [hproj, Function.id_comp, hp1]

/-! ## 5. Exhaustive `k ≤ 5` Chirality Separation and Emergent Spectra -/

/-- Representation-level vector-like pair test on the non-Abelian multiset `M` (tested before
solving `U(1)` charges): returns `true` iff `M` contains a non-Abelian conjugate pair `(r, r̄)` or
a duplicate self-conjugate representation (`(1, 1)`, `(1, 2)`, or `(1, 3)`). -/
def hasVectorLikePair (M : List SMNonAbRep) : Bool :=
  (M.contains .r31 && M.contains .r3b1) || (M.contains .r32 && M.contains .r3b2) ||
  (M.contains .r33 && M.contains .r3b3) || decide (2 ≤ M.count .r11) ||
  decide (2 ≤ M.count .r12) || decide (2 ≤ M.count .r13)

/-- Representation-level chirality predicate on the non-Abelian multiset `M` (tested before solving
`U(1)` charges): `true` iff `M` contains no conjugate pair `(r, r̄)` and no duplicate
self-conjugate representation (`!hasVectorLikePair M`). -/
def isStrictlyChiral (M : List SMNonAbRep) : Bool := !hasVectorLikePair M
def hasColorAndWeak (M : List SMNonAbRep) : Bool :=
  M.any (fun r => decide (1 < r.d3)) && M.any (fun r => decide (1 < r.d2))
def allNonzeroInt (q : List ℤ) : Bool := q.all (· != 0)

def allMultisetsKLe5 : List (List SMNonAbRep) := enumMultisets allNineReps 5
def fundMultisetsKLe5 : List (List SMNonAbRep) := enumMultisets fundamentalSixReps 5
def nonAbAFKLe5 : List (List SMNonAbRep) := allMultisetsKLe5.filter nonAbelianAnomalyFree

def emergentFullyChargedChiralKLe5 : List (List SMNonAbRep × List (List ℤ)) :=
  (nonAbAFKLe5.filter isStrictlyChiral).filterMap fun M =>
    match classifySymbolicHypercharge M with
    | .oneDimExactQuant _ rays =>
        let nz := rays.filter allNonzeroInt; if nz.isEmpty then none else some (M, nz)
    | _ => none

def sm5Multiset : List SMNonAbRep := [.r11, .r12, .r32, .r3b1, .r3b1]

def insertSortedRep (x : SMNonAbRep) : List SMNonAbRep → List SMNonAbRep
  | [] => [x] | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: insertSortedRep x ys

def smK6Extensions : List (SMNonAbRep × List SMNonAbRep × ChargeSolutionDim) :=
  allNineReps.filterMap fun r =>
    let M := insertSortedRep r sm5Multiset
    if nonAbelianAnomalyFree M then some (r, M, classifySymbolicHypercharge M) else none

theorem allMultisetsKLe5_complete_and_nodup :
    allMultisetsKLe5.Nodup ∧
    (∀ M : List SMNonAbRep, M ∈ allMultisetsKLe5 ↔ 1 ≤ M.length ∧ M.length ≤ 5 ∧ M.Pairwise (· ≤ ·)) := by
  have hp : allNineReps.Pairwise (· < ·) := by decide
  refine ⟨enumMultisets_nodup hp 5, fun M => ?_⟩
  rw [allMultisetsKLe5, mem_enumMultisets_iff hp 5 M]
  have hall : ∀ x : SMNonAbRep, x ∈ allNineReps := fun x => by cases x <;> decide
  simp [hall]

/-- **Headline Kernel-Verified Emergence Theorem (`k ≤ 5` over `{1, 3, 3̄} × {1, 2, 3}`):**
Exhaustive count over all `2,001` nonempty multisets with `k ≤ 5`, separating representation-level
strictly chiral multisets (`27`, no non-Abelian conjugate pair `(r, r̄)` or duplicate self-conjugate
rep, tested before solving `U(1)` charges) from multisets with a representation-level vector-like
pair (`87`), proving exact 1D charge quantization (`realConeDim = 1`) for all `24` nontrivial
strictly chiral spectra, and listing all `8` fully `U(1)`-charged chiral `k = 5` survivors
(4 `3 ↔ 3̄` conjugate pairs). -/
theorem sm_emerges_from_exhaustive_k_le_5 :
    let chiral := nonAbAFKLe5.filter isStrictlyChiral
    let withVL := nonAbAFKLe5.filter hasVectorLikePair
    let countDim (xs : List (List SMNonAbRep)) (d : ℕ) :=
      (xs.filter fun M => (classifySymbolicHypercharge M).realConeDim == d).length
    allMultisetsKLe5.length = 2001 ∧ nonAbAFKLe5.length = 114 ∧
    nonAbAFKLe5.all nullBasisInKer = true ∧
    chiral.length = 27 ∧ withVL.length = 87 ∧
    countDim chiral 0 = 3 ∧ countDim chiral 1 = 24 ∧ countDim chiral 2 = 0 ∧ countDim chiral 3 = 0 ∧
    (chiral.filter fun M => (classifySymbolicHypercharge M).realConeDim == 1 && !hasColorAndWeak M).length = 0 ∧
    countDim withVL 0 = 0 ∧ countDim withVL 1 = 24 ∧ countDim withVL 2 = 61 ∧ countDim withVL 3 = 2 ∧
    emergentFullyChargedChiralKLe5.length = 8 ∧
    emergentFullyChargedChiralKLe5.map Prod.fst =
      [[.r11, .r12, .r31, .r31, .r3b2], [.r11, .r12, .r31, .r32, .r3b3],
       [.r11, .r12, .r32, .r3b1, .r3b1], [.r11, .r12, .r33, .r3b1, .r3b2],
       [.r12, .r13, .r31, .r31, .r3b2], [.r12, .r13, .r31, .r32, .r3b3],
       [.r12, .r13, .r32, .r3b1, .r3b1], [.r12, .r13, .r33, .r3b1, .r3b2]] ∧
    (emergentFullyChargedChiralKLe5.find? fun p => p.1 == sm5Multiset) =
      some (sm5Multiset, [[6, -3, 1, 2, -4], [6, -3, 1, -4, 2]]) := by
  decide +kernel

/-- **Fundamental-Only Uniqueness (`k ≤ 5` over `{1, 3, 3̄} × {1, 2}`):** across all `461` nonempty
multisets without `SU(2)` triplets, the Standard Model (`sm5Multiset`) and its `3 ↔ 3̄` conjugate
are the ONLY strictly chiral, fully `U(1)`-charged anomaly-free spectra. -/
theorem sm_unique_in_fundamentals_k_le_5 :
    let fundEmergent :=
      ((fundMultisetsKLe5.filter nonAbelianAnomalyFree).filter isStrictlyChiral).filterMap fun M =>
        match classifySymbolicHypercharge M with
        | .oneDimExactQuant _ rays =>
            let nz := rays.filter allNonzeroInt; if nz.isEmpty then none else some (M, nz)
        | _ => none
    fundMultisetsKLe5.length = 461 ∧
    fundEmergent =
      [([.r11, .r12, .r31, .r31, .r3b2], [[6, -3, -4, 2, 1], [6, -3, 2, -4, 1]]),
       ([.r11, .r12, .r32, .r3b1, .r3b1], [[6, -3, 1, 2, -4], [6, -3, 1, -4, 2]])] := by
  decide +kernel

/-- **`k = 6` Single-Multiplet Extensions of `SM5`:** extending `sm5Multiset` by any single rep
from `{1, 3, 3̄} × {1, 2, 3}` produces exactly TWO non-Abelian anomaly-free spectra (`SM + ν_R` and
Type-III `SM + Σ`), both with `linNullity = 3` and `realConeDim = 2`, plus anomaly verification of
all emergent chiral spectra. -/
theorem sm_k6_single_multiplet_extensions :
    smK6Extensions =
      [(.r11, [.r11, .r11, .r12, .r32, .r3b1, .r3b1], .multiDim 3 2),
       (.r13, [.r11, .r12, .r13, .r32, .r3b1, .r3b1], .multiDim 3 2)] ∧
    IsReductiveAnomalyFree smGroup (attachSMRepCharges sm5Multiset [6, -3, 1, -4, 2]) ∧
    IsReductiveAnomalyFree smGroup (attachSMRepCharges [.r11, .r11, .r12, .r32, .r3b1, .r3b1] [0, 6, -3, 1, -4, 2]) ∧
    IsReductiveAnomalyFree smGroup (attachSMRepCharges [.r11, .r12, .r13, .r32, .r3b1, .r3b1] [6, -3, 0, 1, -4, 2]) ∧
    IsReductiveAnomalyFree smGroup (attachSMRepCharges [.r12, .r13, .r32, .r3b1, .r3b1] [9, -6, 5, -2, -8]) ∧
    IsReductiveAnomalyFree smGroup (attachSMRepCharges [.r11, .r12, .r31, .r32, .r3b3] [18, -9, -16, 11, -2]) ∧
    IsReductiveAnomalyFree smGroup (attachSMRepCharges [.r12, .r13, .r31, .r32, .r3b3] [27, -18, -20, 7, 2]) := by
  decide +kernel

end EverythingIsALie.Foundations
