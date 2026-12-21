/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Occam.OccamMenuContract
import Mathlib.Data.ZMod.Basic

/-!
# Integer Row-Space Duality, Universal Abelian Soundness, and Exact Row-HNF Solver

Certifies the exact duality between conserved Abelian symmetries (`U(1)` and discrete `ℤ_d`, `d ≥ 2`)
and integer row combinations of compiled renormalizable (`dim ≤ 4`) operator charge rows:
1. `RenormOpsPreserveAbelian` and `checkIntRowComb`: `intRowComb_rules_out_all_abelian_symmetries`
   proves that an integer row certificate `yᵀ A = e_{l₁} + e_{l₂}` forces `qF l₁ + qF l₂ = 0` in
   EVERY `[AddCommGroup G]` (`G = ℤ` for `U(1)` and `G = ZMod d` for all `ℤ_d`, `d ≥ 2`), so
   Majorana mass is **not forbidden by any `U(1)` or `ℤ_n` symmetry** (accidental cancellations or
   vanishing couplings are not ruled out).
2. `RenormOpsPreserveZd`, decidable verifier `checksRenormOpsPreserveZd`, and all-loop perturbative
   `ℤ_d` conservation (`perturbative_zd_conservation`, `perturbative_zd_forbids_majorana`).
3. Fast exact integer row-HNF solver (`hnfWithTransform`, `solveIntRowSpan`) compressing distinct
   nonzero rows with an origin index map before Euclidean row reduction over `ℤ`, plus the `ΔL = 4`
   `ℤ_4` and Type-I sanity theorem (`integerRowDuality_z4_sanity`).
-/

open scoped BigOperators
namespace EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Occam
/-! ## 1. Universal Abelian Charge Conservation and Exact Operator Constraint Rows -/
/-- Charge of a `ScalarRef` in an Abelian group `G`. -/
def scalarRefChargeG {G : Type*} [AddCommGroup G] (qS : ℕ → G) : ScalarRef → G
  | .bare => 0 | .scalar i => qS i | .scalarConj i => -(qS i)
/-- Charge of a `ScalarLeg` in an Abelian group `G`. -/
def scalarLegChargeG {G : Type*} [AddCommGroup G] (qS : ℕ → G) (l : ScalarLeg) : G :=
  if l.isConj then -(qS l.idx) else qS l.idx
/-- Total Abelian charge of a compiled Yukawa or bare Majorana operator in `G`. -/
def yukawaTermChargeG {G : Type*} [AddCommGroup G] (qF qS : ℕ → G) (t : YukawaTerm) : G :=
  qF t.leftIdx + qF t.rightIdx + scalarRefChargeG qS t.scalarRef
/-- Exact preservation of `(qF, qS : ℕ → G)` by every compiled renormalizable (`dim ≤ 4`) operator
of `m` (`G = ℤ` for `U(1)`, `G = ZMod d` for `ℤ_d`). -/
def RenormOpsPreserveAbelian {G : Type*} [AddCommGroup G] (m : LieModelSpec) (qF qS : ℕ → G) : Prop :=
  (∀ t ∈ m.compiledYukawas, yukawaTermChargeG qF qS t = 0) ∧
  (∀ q ∈ m.compiledScalarOps.quadratics, scalarLegChargeG qS q.1 + scalarLegChargeG qS q.2 = 0) ∧
  (∀ c ∈ m.compiledScalarOps.cubics, scalarLegChargeG qS c.1 + scalarLegChargeG qS c.2.1 + scalarLegChargeG qS c.2.2.1 = 0) ∧
  (∀ q ∈ m.compiledScalarOps.quartics,
    scalarLegChargeG qS q.1 + scalarLegChargeG qS q.2.1 + scalarLegChargeG qS q.2.2.1 + scalarLegChargeG qS q.2.2.2.1 = 0)

/-- Build a length-`n` integer constraint row summing `(idx, coeff)` entries. -/
def buildIntRow (n : ℕ) (terms : List (ℕ × ℤ)) : List ℤ :=
  (List.range n).map fun k => terms.foldl (fun acc p => if p.1 == k then acc + p.2 else acc) 0
private def scalarRefTerms (nF : ℕ) : ScalarRef → List (ℕ × ℤ)
  | .bare => [] | .scalar s => [(nF + s, 1)] | .scalarConj s => [(nF + s, -1)]
private def scalarLegTerm (nF : ℕ) (l : ScalarLeg) : ℕ × ℤ := (nF + l.idx, if l.isConj then -1 else 1)
/-- Exact un-deduplicated integer constraint rows built from precompiled `(yuks, scOps)` and `fixedScalars`. -/
def opConstraintRowsOf (nF nS : ℕ) (yuks : List YukawaTerm) (scOps : ScalarPotentialSummary) (fixedScalars : List ℕ) : List (List ℤ) :=
  let n := nF + nS
  (yuks.map fun t => buildIntRow n ([(t.leftIdx, 1), (t.rightIdx, 1)] ++ scalarRefTerms nF t.scalarRef)) ++
  (scOps.quadratics.map fun q => buildIntRow n [scalarLegTerm nF q.1, scalarLegTerm nF q.2]) ++
  (scOps.cubics.map fun c => buildIntRow n [scalarLegTerm nF c.1, scalarLegTerm nF c.2.1, scalarLegTerm nF c.2.2.1]) ++
  (scOps.quartics.map fun q => buildIntRow n [scalarLegTerm nF q.1, scalarLegTerm nF q.2.1, scalarLegTerm nF q.2.2.1, scalarLegTerm nF q.2.2.2.1]) ++
  (fixedScalars.map fun j => buildIntRow n [(nF + j, 1)])
/-- Exact un-deduplicated integer constraint rows for `m` plus unit rows `e_{nF + j}` (`j ∈ fixedScalars`). -/
def opConstraintRows (m : LieModelSpec) (fixedScalars : List ℕ) : List (List ℤ) :=
  opConstraintRowsOf m.fermions.length m.scalars.length m.compiledYukawas m.compiledScalarOps fixedScalars
/-- Majorana target vector `e_{l₁} + e_{l₂}` of length `n` (`2` at `l₁` when `l₁ = l₂`). -/
def majoranaTargetVec (n l₁ l₂ : ℕ) : List ℤ := buildIntRow n [(l₁, 1), (l₂, 1)]
/-- Independent `O(m · n)` integer checker verifying `yᵀ rows = target` over `ℤ`. -/
def checkIntRowComb (rows : List (List ℤ)) (y : List ℤ) (target : List ℤ) : Bool :=
  y.length == rows.length && (List.range target.length).all fun k => (List.zipWith (fun c r => if c == 0 then 0 else c * r.getD k 0) y rows).sum == target.getD k 0
/-- Evaluate an integer row `r` against an Abelian charge vector `q : ℕ → G`. -/
def rowEvalG {G : Type*} [AddCommGroup G] (r : List ℤ) (q : ℕ → G) : G :=
  ∑ k ∈ Finset.range r.length, r.getD k 0 • q k
private lemma foldl_termCoeff (terms : List (ℕ × ℤ)) (k : ℕ) (init : ℤ) :
    terms.foldl (fun acc p => if p.1 == k then acc + p.2 else acc) init =
      init + (terms.map fun p => if p.1 == k then p.2 else 0).sum := by
  induction terms generalizing init with
  | nil => simp | cons p ps ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; split_ifs <;> omega
private lemma rowEvalG_buildIntRow {G : Type*} [AddCommGroup G] (n : ℕ) (terms : List (ℕ × ℤ)) (q : ℕ → G) :
    rowEvalG (buildIntRow n terms) q = (terms.map fun p => if p.1 < n then p.2 • q p.1 else 0).sum := by
  unfold rowEvalG buildIntRow; rw [List.length_map, List.length_range]
  have hget : ∀ k ∈ Finset.range n,
      ((List.range n).map fun j => terms.foldl (fun acc p => if p.1 == j then acc + p.2 else acc) 0).getD k 0 =
        (terms.map fun p => if p.1 == k then p.2 else 0).sum := fun k hk => by
    simp only [List.getD, List.getElem?_map, List.getElem?_range (Finset.mem_range.mp hk), Option.map_some, Option.getD_some]
    simpa using foldl_termCoeff terms k 0
  rw [Finset.sum_congr rfl fun k hk => by rw [hget k hk]]; clear hget
  induction terms with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hadd : ∀ k : ℕ, ((if p.1 == k then p.2 else 0) + (ps.map fun x => if x.1 == k then x.2 else 0).sum) • q k =
          (if p.1 == k then p.2 else 0) • q k + (ps.map fun x => if x.1 == k then x.2 else 0).sum • q k := fun k => add_zsmul _ _ _
      simp only [hadd, Finset.sum_add_distrib, ih]; congr 1
      have hite : ∀ k : ℕ, (if p.1 == k then p.2 else 0) • q k = if p.1 = k then p.2 • q p.1 else 0 := fun k => by
        by_cases h : p.1 = k
        · subst h; simp
        · simp [beq_false_of_ne h, h]
      simp only [hite, Finset.sum_ite_eq, Finset.mem_range]
private lemma sum_zipWith_rowEvalG {G : Type*} [AddCommGroup G] (n : ℕ) (q : ℕ → G) :
    ∀ (y : List ℤ) (rows : List (List ℤ)), (∀ r ∈ rows, r.length = n) →
      ∑ k ∈ Finset.range n, (List.zipWith (fun c r => c * r.getD k 0) y rows).sum • q k = (List.zipWith (fun c r => c • rowEvalG r q) y rows).sum
  | [], _, _ => by simp | _ :: _, [], _ => by simp
  | c :: ys, r :: rs, hlen => by
      have hr : r.length = n := hlen r (by simp); simp only [List.zipWith_cons_cons, List.sum_cons]
      have hstep : ∀ k : ℕ, (c * r.getD k 0 + (List.zipWith (fun c r => c * r.getD k 0) ys rs).sum) • q k =
          c • (r.getD k 0 • q k) + (List.zipWith (fun c r => c * r.getD k 0) ys rs).sum • q k := fun k => by rw [add_zsmul, mul_zsmul]
      simp only [hstep, Finset.sum_add_distrib, ← Finset.smul_sum, sum_zipWith_rowEvalG n q ys rs (fun r' hr' => hlen r' (by simp [hr']))]; simp [rowEvalG, hr]
private lemma sum_zipWith_zsmul_eq_zero {G : Type*} [AddCommGroup G] (q : ℕ → G) :
    ∀ (y : List ℤ) (rows : List (List ℤ)), (∀ r ∈ rows, rowEvalG r q = 0) → (List.zipWith (fun c r => c • rowEvalG r q) y rows).sum = 0
  | [], _, _ => rfl | _ :: _, [], _ => rfl | _ :: ys, r :: rs, h0 => by simp [h0 r (by simp), sum_zipWith_zsmul_eq_zero q ys rs fun r' hr' => h0 r' (by simp [hr'])]
/-- Any target certified by `checkIntRowComb rows y target = true` evaluates to `0` under every
Abelian charge vector `q : ℕ → G` annihilating every row of `rows`. -/
theorem rowEvalG_eq_zero_of_checkIntRowComb {G : Type*} [AddCommGroup G]
    (rows : List (List ℤ)) (y target : List ℤ) (q : ℕ → G)
    (hlen : ∀ r ∈ rows, r.length = target.length) (hrows : ∀ r ∈ rows, rowEvalG r q = 0)
    (hchk : checkIntRowComb rows y target = true) : rowEvalG target q = 0 := by
  simp only [checkIntRowComb, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
  have hite : ∀ k, List.zipWith (fun c r => if c = 0 then 0 else c * r.getD k 0) y rows =
      List.zipWith (fun c r => c * r.getD k 0) y rows := fun k => by congr 1; funext c r; split_ifs with h <;> simp [h]
  unfold rowEvalG; rw [Finset.sum_congr rfl fun k hk => by rw [(hchk.2 k (Finset.mem_range.mp hk)).symm, hite k],
    sum_zipWith_rowEvalG target.length q y rows hlen, sum_zipWith_zsmul_eq_zero q y rows hrows]

private lemma chiralSpecies_length_le (m : LieModelSpec) : m.chiralSpecies.length ≤ m.fermions.length := (List.length_filterMap_le _ _).trans (by simp)
private lemma scalarSpecies_length_le (m : LieModelSpec) : m.scalarSpecies.length ≤ m.scalars.length := (List.length_filterMap_le _ _).trans (by simp)
private lemma compiledYukawas_bounds (m : LieModelSpec) {t : YukawaTerm} (ht : t ∈ m.compiledYukawas) :
    t.leftIdx < m.fermions.length ∧ t.rightIdx < m.fermions.length ∧
    match t.scalarRef with | .bare => True | .scalar s | .scalarConj s => s < m.scalars.length := by
  have hmem := (mem_compileYukawaOperators_iff m.chiralSpecies m.scalarSpecies t).mp (List.mem_filter.mp ht).1
  refine ⟨lt_of_lt_of_le hmem.1 (chiralSpecies_length_le m), lt_of_lt_of_le hmem.2.1 (chiralSpecies_length_le m), ?_⟩
  cases hsr : t.scalarRef with
  | bare => trivial
  | scalar s => have hs := hmem.2.2.2.1; simp [hsr, IsValidScalarRef] at hs; exact lt_of_lt_of_le hs (scalarSpecies_length_le m)
  | scalarConj s => have hs := hmem.2.2.2.1; simp [hsr, IsValidScalarRef] at hs; exact lt_of_lt_of_le hs.1 (scalarSpecies_length_le m)
private lemma candidateScalarLegs_idx_lt {G : YukawaSymmetry} (scalars : List (ScalarSpecies G))
    {l : ScalarLeg} (hl : l ∈ candidateScalarLegs scalars) : l.idx < scalars.length := by
  simp only [candidateScalarLegs, List.mem_flatMap, List.mem_range] at hl
  rcases hl with ⟨s, hs, hmem⟩; rw [List.getElem?_eq_getElem hs] at hmem
  by_cases hr : (scalars[s]).isReal <;> simp [hr] at hmem
  · subst hmem; exact hs
  · rcases hmem with rfl | rfl <;> exact hs
private lemma compiledScalarOps_bounds (m : LieModelSpec) :
    (∀ q ∈ m.compiledScalarOps.quadratics, q.1.idx < m.scalars.length ∧ q.2.idx < m.scalars.length) ∧
    (∀ c ∈ m.compiledScalarOps.cubics, c.1.idx < m.scalars.length ∧ c.2.1.idx < m.scalars.length ∧ c.2.2.1.idx < m.scalars.length) ∧
    (∀ q ∈ m.compiledScalarOps.quartics,
      q.1.idx < m.scalars.length ∧ q.2.1.idx < m.scalars.length ∧ q.2.2.1.idx < m.scalars.length ∧ q.2.2.2.1.idx < m.scalars.length) := by
  have hleg : ∀ l ∈ candidateScalarLegs m.scalarSpecies, l.idx < m.scalars.length := fun l hl =>
    lt_of_lt_of_le (candidateScalarLegs_idx_lt _ hl) (scalarSpecies_length_le m)
  refine ⟨fun q hq => ?_, fun c hc => ?_, fun q hq => ?_⟩
  · simp only [LieModelSpec.compiledScalarOps, compileScalarPotential, List.mem_flatMap, List.mem_filterMap] at hq
    rcases hq with ⟨l1, hl1, l2, hl2, hif⟩; split_ifs at hif; (simp at hif; cases hif; exact ⟨hleg l1 hl1, hleg l2 hl2⟩)
  · simp only [LieModelSpec.compiledScalarOps, compileScalarPotential, List.mem_flatMap] at hc
    rcases hc with ⟨l1, hl1, l2, hl2, hif1⟩; split_ifs at hif1
    · rcases List.mem_filterMap.mp hif1 with ⟨l3, hl3, hif2⟩; split_ifs at hif2; (simp at hif2; cases hif2; exact ⟨hleg l1 hl1, hleg l2 hl2, hleg l3 hl3⟩)
    · simp at hif1
  · simp only [LieModelSpec.compiledScalarOps, compileScalarPotential, List.mem_flatMap] at hq
    rcases hq with ⟨l1, hl1, l2, hl2, hif1⟩; split_ifs at hif1
    · rcases List.mem_flatMap.mp hif1 with ⟨l3, hl3, hif2⟩; split_ifs at hif2
      · rcases List.mem_filterMap.mp hif2 with ⟨l4, hl4, hif3⟩; split_ifs at hif3; (simp at hif3; cases hif3; exact ⟨hleg l1 hl1, hleg l2 hl2, hleg l3 hl3, hleg l4 hl4⟩)
      · simp at hif2
    · simp at hif1
private lemma opConstraintRows_lengths (m : LieModelSpec) (fixedScalars : List ℕ) :
    ∀ r ∈ opConstraintRows m fixedScalars, r.length = m.fermions.length + m.scalars.length := fun r hr => by
  simp only [opConstraintRows, opConstraintRowsOf, List.mem_append, List.mem_map] at hr
  rcases hr with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;> simp [buildIntRow]
private lemma opConstraintRows_rowEvalG_zero {G : Type*} [AddCommGroup G]
    (m : LieModelSpec) (fixedScalars : List ℕ) (qF qS : ℕ → G)
    (hPres : RenormOpsPreserveAbelian m qF qS) (hFix : ∀ j ∈ fixedScalars, qS j = 0) :
    ∀ r ∈ opConstraintRows m fixedScalars,
      rowEvalG r (fun k => if k < m.fermions.length then qF k else qS (k - m.fermions.length)) = 0 := by
  let q : ℕ → G := fun k => if k < m.fermions.length then qF k else qS (k - m.fermions.length)
  have hF : ∀ i, i < m.fermions.length → q i = qF i := fun i hi => if_pos hi
  have hS : ∀ j, q (m.fermions.length + j) = qS j := fun j => by simp only [q, show ¬ (m.fermions.length + j < m.fermions.length) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have hLeg : ∀ l : ScalarLeg, l.idx < m.scalars.length →
      (if (scalarLegTerm m.fermions.length l).1 < m.fermions.length + m.scalars.length then
        (scalarLegTerm m.fermions.length l).2 • q (scalarLegTerm m.fermions.length l).1 else 0) = scalarLegChargeG qS l := fun l hl => by
    simp only [scalarLegTerm, show m.fermions.length + l.idx < m.fermions.length + m.scalars.length by omega, ↓reduceIte, hS, scalarLegChargeG]; cases l.isConj <;> simp
  obtain ⟨hBQuad, hBCub, hBQ4⟩ := compiledScalarOps_bounds m
  intro r hr; change rowEvalG r q = 0; simp only [opConstraintRows, opConstraintRowsOf, List.mem_append, List.mem_map] at hr
  rcases hr with ((((⟨t, ht, rfl⟩ | ⟨qd, hqd, rfl⟩) | ⟨cb, hcb, rfl⟩) | ⟨q4, hq4, rfl⟩) | ⟨j, hj, rfl⟩)
  · obtain ⟨hl, hr', hsr⟩ := compiledYukawas_bounds m ht; rw [rowEvalG_buildIntRow]; have hy := hPres.1 t ht
    cases hsr' : t.scalarRef with
    | bare => simp only [scalarRefTerms, List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, show t.leftIdx < m.fermions.length + m.scalars.length by omega, show t.rightIdx < m.fermions.length + m.scalars.length by omega, ↓reduceIte, one_zsmul, hF _ hl, hF _ hr', add_zero]; simpa [yukawaTermChargeG, scalarRefChargeG, hsr'] using hy
    | scalar s => simp only [hsr'] at hsr; simp only [scalarRefTerms, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, show t.leftIdx < m.fermions.length + m.scalars.length by omega, show t.rightIdx < m.fermions.length + m.scalars.length by omega, show m.fermions.length + s < m.fermions.length + m.scalars.length by omega, ↓reduceIte, one_zsmul, hF _ hl, hF _ hr', hS, add_zero]; simpa [yukawaTermChargeG, scalarRefChargeG, hsr', add_assoc] using hy
    | scalarConj s => simp only [hsr'] at hsr; simp only [scalarRefTerms, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, show t.leftIdx < m.fermions.length + m.scalars.length by omega, show t.rightIdx < m.fermions.length + m.scalars.length by omega, show m.fermions.length + s < m.fermions.length + m.scalars.length by omega, ↓reduceIte, one_zsmul, neg_zsmul, hF _ hl, hF _ hr', hS, add_zero]; simpa [yukawaTermChargeG, scalarRefChargeG, hsr', add_assoc] using hy
  · obtain ⟨h1, h2⟩ := hBQuad qd hqd; rw [rowEvalG_buildIntRow]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hLeg _ h1, hLeg _ h2, add_zero]; exact hPres.2.1 qd hqd
  · obtain ⟨h1, h2, h3⟩ := hBCub cb hcb; rw [rowEvalG_buildIntRow]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hLeg _ h1, hLeg _ h2, hLeg _ h3, add_zero, ← add_assoc]; exact hPres.2.2.1 cb hcb
  · obtain ⟨h1, h2, h3, h4⟩ := hBQ4 q4 hq4; rw [rowEvalG_buildIntRow]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hLeg _ h1, hLeg _ h2, hLeg _ h3, hLeg _ h4, add_zero, ← add_assoc]; exact hPres.2.2.2 q4 hq4
  · rw [rowEvalG_buildIntRow]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; split_ifs <;> simp [hS, hFix j hj]

/-- **Master Universal Abelian Soundness Theorem:** an integer row certificate `yᵀ A = e_{l₁} + e_{l₂}`
over `opConstraintRows m fixedScalars` forces `qF l₁ + qF l₂ = 0` in EVERY `[AddCommGroup G]`
preserved by the compiled operators and fixed scalars. Thus the Majorana mass `L_{l₁} L_{l₂}` is
**not forbidden by any `U(1)` or `ℤ_n` symmetry** (accidental cancellations or vanishing couplings
could still make the mass zero). -/
theorem intRowComb_rules_out_all_abelian_symmetries {G : Type*} [AddCommGroup G]
    (m : LieModelSpec) (fixedScalars : List ℕ) (l₁ l₂ : ℕ) (y : List ℤ) (qF qS : ℕ → G)
    (hPres : RenormOpsPreserveAbelian m qF qS) (hFix : ∀ j ∈ fixedScalars, qS j = 0)
    (hl₁ : l₁ < m.fermions.length) (hl₂ : l₂ < m.fermions.length)
    (hchk : checkIntRowComb (opConstraintRows m fixedScalars) y
      (majoranaTargetVec (m.fermions.length + m.scalars.length) l₁ l₂) = true) : qF l₁ + qF l₂ = 0 := by
  let q : ℕ → G := fun k => if k < m.fermions.length then qF k else qS (k - m.fermions.length)
  have hlen : ∀ r ∈ opConstraintRows m fixedScalars, r.length = (majoranaTargetVec (m.fermions.length + m.scalars.length) l₁ l₂).length := fun r hr => by
    simp [majoranaTargetVec, buildIntRow, opConstraintRows_lengths m fixedScalars r hr]
  have h0 := rowEvalG_eq_zero_of_checkIntRowComb _ _ _ q hlen (opConstraintRows_rowEvalG_zero m fixedScalars qF qS hPres hFix) hchk
  rw [majoranaTargetVec, rowEvalG_buildIntRow] at h0
  simpa [q, show l₁ < m.fermions.length + m.scalars.length by omega, show l₂ < m.fermions.length + m.scalars.length by omega, hl₁, hl₂] using h0

/-- **`U(1)` Specialization (`G = ℤ`):** an integer row certificate forces `qF l₁ + qF l₂ = 0` in `ℤ`. -/
theorem intRowComb_rules_out_U1 (m : LieModelSpec) (fixedScalars : List ℕ) (l₁ l₂ : ℕ) (y : List ℤ)
    (qF qS : ℕ → ℤ) (hPres : RenormOpsPreserveAbelian m qF qS) (hFix : ∀ j ∈ fixedScalars, qS j = 0)
    (hl₁ : l₁ < m.fermions.length) (hl₂ : l₂ < m.fermions.length)
    (hchk : checkIntRowComb (opConstraintRows m fixedScalars) y (majoranaTargetVec (m.fermions.length + m.scalars.length) l₁ l₂) = true) :
    qF l₁ + qF l₂ = 0 ∧ (l₁ = l₂ → qF l₁ = 0) :=
  ⟨intRowComb_rules_out_all_abelian_symmetries m fixedScalars l₁ l₂ y qF qS hPres hFix hl₁ hl₂ hchk,
   fun hEq => by have h := intRowComb_rules_out_all_abelian_symmetries m fixedScalars l₁ l₂ y qF qS hPres hFix hl₁ hl₂ hchk; subst hEq; omega⟩
/-! ## 2. Discrete `ℤ_d` Conservation (`RenormOpsPreserveZd`) and Perturbative Soundness -/
/-- Exact preservation of a discrete `ℤ_d` charge assignment `(qF, qS : ℕ → ℤ)` modulo `d`. -/
def RenormOpsPreserveZd (m : LieModelSpec) (d : ℕ) (qF qS : ℕ → ℤ) : Prop :=
  RenormOpsPreserveAbelian (G := ZMod d) m (fun i => (qF i : ZMod d)) (fun j => (qS j : ZMod d))
/-- **Discrete `ℤ_d` Specialization (`G = ZMod d`, `∀ d ≥ 2`):** an integer row certificate forces
`(qF l₁ : ZMod d) + (qF l₂ : ZMod d) = 0` and `(qF l₁ + qF l₂) % d = 0`. -/
theorem intRowComb_rules_out_Zd (m : LieModelSpec) (fixedScalars : List ℕ) (l₁ l₂ : ℕ) (y : List ℤ)
    (d : ℕ) (qF qS : ℕ → ℤ) (hPres : RenormOpsPreserveZd m d qF qS)
    (hFix : ∀ j ∈ fixedScalars, (qS j : ZMod d) = 0) (hl₁ : l₁ < m.fermions.length) (hl₂ : l₂ < m.fermions.length)
    (hchk : checkIntRowComb (opConstraintRows m fixedScalars) y (majoranaTargetVec (m.fermions.length + m.scalars.length) l₁ l₂) = true) :
    (qF l₁ : ZMod d) + (qF l₂ : ZMod d) = 0 ∧ Int.emod (qF l₁ + qF l₂) (d : ℤ) = 0 := by
  have h := intRowComb_rules_out_all_abelian_symmetries (G := ZMod d) m fixedScalars l₁ l₂ y (fun i => (qF i : ZMod d)) (fun j => (qS j : ZMod d)) hPres hFix hl₁ hl₂ hchk
  exact ⟨h, Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp (by simpa [Int.cast_add] using h))⟩
/-- Executable `ℤ_d` verifier on precompiled `(yuks, scOps)` checking `2 ≤ d` and `q ≡ 0 (mod d)`. -/
def checksOpsPreserveZd (yuks : List YukawaTerm) (scOps : ScalarPotentialSummary) (d : ℕ) (qF qS : List ℤ) : Bool :=
  let dz : ℤ := (d : ℤ); let fQ := fun i => qF.getD i 0; let sQ := fun j => qS.getD j 0
  let legQ := fun l : ScalarLeg => if l.isConj then -(sQ l.idx) else sQ l.idx
  let refQ := fun sr : ScalarRef => match sr with | .bare => 0 | .scalar i => sQ i | .scalarConj i => -(sQ i)
  decide (2 ≤ d) && yuks.all (fun t => Int.emod (fQ t.leftIdx + fQ t.rightIdx + refQ t.scalarRef) dz == 0) &&
  scOps.quadratics.all (fun q => Int.emod (legQ q.1 + legQ q.2) dz == 0) &&
  scOps.cubics.all (fun c => Int.emod (legQ c.1 + legQ c.2.1 + legQ c.2.2.1) dz == 0) &&
  scOps.quartics.all (fun q => Int.emod (legQ q.1 + legQ q.2.1 + legQ q.2.2.1 + legQ q.2.2.2.1) dz == 0)
/-- Executable verifier checking that `(d, qF, qS)` satisfies `2 ≤ d` and `RenormOpsPreserveZd`. -/
def checksRenormOpsPreserveZd (m : LieModelSpec) (d : ℕ) (qF qS : List ℤ) : Bool := checksOpsPreserveZd m.compiledYukawas m.compiledScalarOps d qF qS
private lemma intCast_zmod_of_emod_zero {d : ℕ} {x : ℤ} (h : Int.emod x (d : ℤ) = 0) : (x : ZMod d) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x d).mpr (Int.dvd_of_emod_eq_zero h)
/-- **Soundness of the Decidable `ℤ_d` Witness Verifier.** -/
theorem zdWitness_satisfies_renormOpsPreserveZd (m : LieModelSpec) (d : ℕ) (qF qS : List ℤ) (h : checksRenormOpsPreserveZd m d qF qS = true) :
    2 ≤ d ∧ RenormOpsPreserveZd m d (fun i => qF.getD i 0) (fun j => qS.getD j 0) := by
  simp only [checksRenormOpsPreserveZd, checksOpsPreserveZd, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hLeg : ∀ l : ScalarLeg, ((if l.isConj then -(qS.getD l.idx 0) else qS.getD l.idx 0 : ℤ) : ZMod d) =
      scalarLegChargeG (fun j => (qS.getD j 0 : ZMod d)) l := fun l => by cases hc : l.isConj <;> simp [scalarLegChargeG, hc]
  refine ⟨h.1.1.1.1, fun t ht => ?_, fun q hq => ?_, fun c hc => ?_, fun q hq => ?_⟩
  · have h0 := intCast_zmod_of_emod_zero (h.1.1.1.2 t ht); cases hsr : t.scalarRef <;> simpa [yukawaTermChargeG, scalarRefChargeG, hsr, Int.cast_add] using h0
  · have h0 := intCast_zmod_of_emod_zero (h.1.1.2 q hq); simpa only [Int.cast_add, hLeg] using h0
  · have h0 := intCast_zmod_of_emod_zero (h.1.2 c hc); simpa only [Int.cast_add, hLeg] using h0
  · have h0 := intCast_zmod_of_emod_zero (h.2 q hq); simpa only [Int.cast_add, hLeg] using h0
/-- **All-Loop Perturbative `ℤ_d` Conservation:** vertex conservation in `ZMod d` implies `extCharges.sum = 0`. -/
theorem perturbative_zd_conservation (d : ℕ) (extCharges internals : List (ZMod d))
    (verts : List (List (ZMod d))) (hverts : ∀ v ∈ verts, v.sum = 0)
    (hbal : extCharges.sum + (internals.map fun q => q + (-q)).sum = (verts.map List.sum).sum) : extCharges.sum = 0 := by
  have hint : (internals.map fun q => q + (-q)).sum = 0 := by induction internals with | nil => rfl | cons _ _ _ => simp
  have hv : ∀ vs : List (List (ZMod d)), (∀ v ∈ vs, v.sum = 0) → (vs.map List.sum).sum = 0 := fun vs => by
    induction vs with | nil => intro _; rfl | cons v vs ih => intro h; simp [h v (by simp), ih fun u hu => h u (by simp [hu])]
  rw [hint, add_zero, hv verts hverts] at hbal; exact hbal
/-- If `(qF l₁ + qF l₂ : ZMod d) ≠ 0` and neutral scalars have `qS j = 0` in `ZMod d`, no
`ℤ_d`-conserving perturbative diagram at any loop order can generate `L_{l₁} L_{l₂} s₁ ... s_k`. -/
theorem perturbative_zd_forbids_majorana (d : ℕ) (qF qS : ℕ → ℤ) (l₁ l₂ : ℕ)
    (neutralScalars scLegs : List ℕ) (hL : ((qF l₁ + qF l₂ : ℤ) : ZMod d) ≠ 0)
    (hS : ∀ j ∈ neutralScalars, (qS j : ZMod d) = 0) (hLegs : ∀ j ∈ scLegs, j ∈ neutralScalars)
    (internals : List (ZMod d)) (verts : List (List (ZMod d))) (hverts : ∀ v ∈ verts, v.sum = 0) :
    ([(qF l₁ : ZMod d), (qF l₂ : ZMod d)] ++ scLegs.map fun j => (qS j : ZMod d)).sum +
      (internals.map fun q => q + (-q)).sum ≠ (verts.map List.sum).sum := by
  intro hbal; have h0 := perturbative_zd_conservation d _ internals verts hverts hbal
  have hsc0 : ∀ ls : List ℕ, (∀ j ∈ ls, j ∈ neutralScalars) → (ls.map fun j => (qS j : ZMod d)).sum = 0 := fun ls => by
    induction ls with | nil => intro _; rfl | cons j js ih => intro h; simp [hS j (h j (by simp)), ih fun k hk => h k (by simp [hk])]
  simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, hsc0 scLegs hLegs, ← Int.cast_add] at h0; exact hL h0
/-! ## 3. Fast Exact Integer Row-HNF Solver and Discrete `ℤ_d` Extraction -/

/-- Compress a matrix to distinct nonzero rows paired with their original row index. -/
def compressIntRows (rows : List (List ℤ)) : List (ℕ × List ℤ) :=
  let rec go (idx : ℕ) (acc : List (ℕ × List ℤ)) : List (List ℤ) → List (ℕ × List ℤ)
    | [] => acc.reverse
    | r :: rs => if r.all (· == 0) || acc.any (fun p => p.2 == r) then go (idx + 1) acc rs else go (idx + 1) ((idx, r) :: acc) rs
  go 0 [] rows
private def rowSubScaled (r p : List ℤ) (q : ℤ) : List ℤ :=
  if q == 1 then List.zipWith (· - ·) r p else if q == -1 then List.zipWith (· + ·) r p else List.zipWith (fun a b => a - q * b) r p
private def rowAddScaled (r p : List ℤ) (q : ℤ) : List ℤ :=
  if q == 1 then List.zipWith (· + ·) r p else if q == -1 then List.zipWith (· - ·) r p else List.zipWith (fun a b => a + q * b) r p
private def splitZeroCol (col : ℕ) : List (List ℤ × List ℤ) → List (List ℤ × List ℤ) × List (List ℤ × List ℤ)
  | [] => ([], [])
  | p :: ps => let (zs, nzs) := splitZeroCol col ps; if p.1.getD col 0 == 0 then (p :: zs, nzs) else (zs, p :: nzs)
private def extractMinAbs (col : ℕ) : List (List ℤ × List ℤ) → Option ((List ℤ × List ℤ) × List (List ℤ × List ℤ))
  | [] => none
  | p :: ps => match extractMinAbs col ps with
    | none => some (p, [])
    | some (b, rs) => if (p.1.getD col 0).natAbs < (b.1.getD col 0).natAbs then some (p, b :: rs) else some (b, p :: rs)
private def hnfReduceCol : ℕ → ℕ → List (List ℤ × List ℤ) → List (List ℤ × List ℤ) → Option (List ℤ × List ℤ) × List (List ℤ × List ℤ)
  | 0, _, zs, nzs => (none, zs ++ nzs)
  | fuel + 1, col, zs, nzs => match extractMinAbs col nzs with
    | none => (none, zs)
    | some (p0, []) => (some (if p0.1.getD col 0 < 0 then (p0.1.map (- ·), p0.2.map (- ·)) else p0), zs)
    | some (p0, others) =>
        let p := if p0.1.getD col 0 < 0 then (p0.1.map (- ·), p0.2.map (- ·)) else p0; let pvPos := p.1.getD col 0
        let (newZ, newNZ) := others.foldl (fun (acc : List (List ℤ × List ℤ) × List (List ℤ × List ℤ)) r =>
          let a := r.1.getD col 0; let q := if pvPos == 1 then a else Int.ediv a pvPos
          let r' := (rowSubScaled r.1 p.1 q, rowSubScaled r.2 p.2 q)
          if r'.1.getD col 0 == 0 then (r' :: acc.1, acc.2) else (acc.1, r' :: acc.2)) (zs, [])
        if newNZ.isEmpty then (some p, newZ) else hnfReduceCol fuel col newZ (p :: newNZ)

/-- Upper-triangular integer row-echelon form `(H, U, pivots, origIdxs)` built from compressed rows. -/
structure IntRowHnf where
  H : List (List ℤ)
  U : List (List ℤ)
  pivots : List ℕ
  origIdxs : List ℕ
  deriving DecidableEq, Repr
private def unzipWithIdx : List (ℕ × List ℤ) → List ℕ × List (List ℤ)
  | [] => ([], []) | (i, r) :: rs => match unzipWithIdx rs with | (is, rrs) => (i :: is, r :: rrs)
private def unzipRows : List (List ℤ × List ℤ) → List (List ℤ) × List (List ℤ)
  | [] => ([], []) | (h, u) :: rs => match unzipRows rs with | (hs, us) => (h :: hs, u :: us)
/-- Compute upper-triangular integer row-echelon form with unimodular transform `H = U A_comp`. -/
def hnfWithTransform (comp : List (ℕ × List ℤ)) (n : ℕ) : IntRowHnf :=
  match unzipWithIdx comp with
  | (origs, A0) =>
      let mC := origs.length
      let init : List (List ℤ × List ℤ) := (List.range mC).zip A0 |>.map fun p => (p.2, (List.range mC).map fun j => if j == p.1 then (1 : ℤ) else 0)
      match (List.range n).foldl (fun (st : List (List ℤ × List ℤ) × List (List ℤ × List ℤ) × List ℕ) col =>
        if st.2.1.isEmpty then st else (match splitZeroCol col st.2.1 with
          | (_, []) => st
          | (zs, nzs) => (match hnfReduceCol 64 col zs nzs with
            | (none, rem') => (st.1, rem', st.2.2)
            | (some p, rem') => (p :: st.1, rem', col :: st.2.2)))) ([], init, []) with
      | (doneRev, rem, pivsRev) => match unzipRows (doneRev.reverse ++ rem) with | (H, U) => ⟨H, U, pivsRev.reverse, origs⟩

/-- Outcome of testing whether a target integer vector `v` lies in the `ℤ`-row span of `A`. -/
inductive IntRowSpanResult where
  | inIntSpan (y : List ℤ) | inRatNotIntSpan (d : ℕ) (qVec : List ℤ) | notInRatSpan
  deriving DecidableEq, Repr
private def backSubZdWitness (H : List (List ℤ)) (pivots : List ℕ) (r n : ℕ) : ℕ × List ℤ :=
  let cr := pivots.getD r 0; let gr := (H.getD r []).getD cr 1
  let w0 : List ℚ := (List.range n).map fun col => if col == cr then (1 : ℚ) / (gr : ℚ) else 0
  let wFinal := (List.range r).reverse.foldl (fun (w : List ℚ) j =>
    let cj := pivots.getD j 0; let rowJ := H.getD j []; let gj := rowJ.getD cj 1
    let rhs : ℚ := (List.range n).foldl (fun acc col => if cj < col then acc + ((rowJ.getD col 0 : ℤ) : ℚ) * w.getD col 0 else acc) 0
    (List.range n).map fun col => if col == cj then -rhs / (gj : ℚ) else w.getD col 0) w0
  let dRaw := wFinal.foldl (fun acc q => Nat.lcm acc q.den) 1; let qRaw := wFinal.map fun q => q.num * ((dRaw / q.den : ℕ) : ℤ)
  let g := qRaw.foldl (fun acc x => Nat.gcd acc x.natAbs) dRaw; if g ≤ 1 then (dRaw, qRaw) else (dRaw / g, qRaw.map (Int.ediv · (g : ℤ)))
private def expandIntCoeffs (totalRows : ℕ) (origIdxs : List ℕ) (yComp : List ℤ) : List ℤ :=
  let pairs := origIdxs.zip yComp; (List.range totalRows).map fun i => match pairs.find? (fun p => p.1 == i) with | some p => p.2 | none => 0
private def solveFromHnfAux (rows : List (List ℤ)) (hnf : IntRowHnf) (target : List ℤ) :
    List (ℕ × List ℤ × List ℤ) → ℕ → List ℤ → List ℤ → IntRowSpanResult
  | [], _, vRem, yComp =>
      if vRem.all (· == 0) then let yFull := expandIntCoeffs rows.length hnf.origIdxs yComp; if checkIntRowComb rows yFull target then .inIntSpan yFull else .notInRatSpan else .notInRatSpan
  | (cr, rowR, uR) :: rest, r, vRem, yComp =>
      if (List.range cr).any (fun col => vRem.getD col 0 != 0) then .notInRatSpan
      else let gr := rowR.getD cr 0; let vr := vRem.getD cr 0
        if gr == 0 then .notInRatSpan
        else if gr == 1 then solveFromHnfAux rows hnf target rest (r + 1) (rowSubScaled vRem rowR vr) (rowAddScaled yComp uR vr)
        else if Int.emod vr gr == 0 then let q := Int.ediv vr gr; solveFromHnfAux rows hnf target rest (r + 1) (rowSubScaled vRem rowR q) (rowAddScaled yComp uR q)
        else let (d, qVec) := backSubZdWitness hnf.H hnf.pivots r target.length; .inRatNotIntSpan d qVec
/-- Solve `yᵀ A = target` over `ℤ` using a precomputed `IntRowHnf`, verifying via `checkIntRowComb`. -/
def solveFromHnf (rows : List (List ℤ)) : IntRowHnf → List ℤ → IntRowSpanResult
  | hnf@⟨H, U, pivs, origIdxs⟩, target =>
      solveFromHnfAux rows hnf target ((pivs.zip (H.zip U)).map fun p => (p.1, p.2.1, p.2.2))
        0 target (List.replicate origIdxs.length 0)
private lemma solveFromHnfAux_inIntSpan_sound (rows : List (List ℤ)) (hnf : IntRowHnf) (target y : List ℤ) :
    ∀ triples r vRem yComp, solveFromHnfAux rows hnf target triples r vRem yComp = .inIntSpan y → checkIntRowComb rows y target = true
  | [], _, vRem, yComp, h => by unfold solveFromHnfAux at h; dsimp only at h; split_ifs at h with _ h2; cases h; exact h2
  | (_, _, _) :: rest, r, vRem, yComp, h => by unfold solveFromHnfAux at h; dsimp only at h; split_ifs at h <;> exact solveFromHnfAux_inIntSpan_sound rows hnf target y rest _ _ _ h
/-- Any `.inIntSpan y` returned by `solveFromHnf` passes `checkIntRowComb rows y target = true`. -/
theorem solveFromHnf_inIntSpan_sound (rows : List (List ℤ)) (hnf : IntRowHnf) (target y : List ℤ)
    (h : solveFromHnf rows hnf target = .inIntSpan y) : checkIntRowComb rows y target = true := by
  cases hnf; exact solveFromHnfAux_inIntSpan_sound rows _ target y _ _ _ _ h
/-- Solve `yᵀ rows = target` over `ℤ`, compressing duplicate/zero rows before HNF. -/
def solveIntRowSpan (rows : List (List ℤ)) (target : List ℤ) : IntRowSpanResult :=
  solveFromHnf rows (hnfWithTransform (compressIntRows rows) target.length) target
/-- **Standalone `ΔL = 4` `ℤ_4` Duality & Type-I Sanity Theorem:** verifies both a `ΔL = 4`
residual `ℤ_4` matrix (`v ∈ ℚ·A \ ℤ·A`) and a Type-I seesaw integer row certificate (`v ∈ ℤ·A`). -/
theorem integerRowDuality_z4_sanity :
    let aZ4 : List (List ℤ) := [[1, 1, 1], [0, 2, 0], [0, 0, 4]]
    let aTypeI : List (List ℤ) := [[1, 1, 1], [0, 2, 0], [0, 0, 1]]
    let v : List ℤ := [2, 0, 0]
    (∃ d q, solveIntRowSpan aZ4 v = .inRatNotIntSpan d q ∧ d = 4 ∧
      aZ4.all (fun r => Int.emod ((r.zip q).map (fun p => p.1 * p.2)).sum (d : ℤ) == 0) = true ∧
      Int.emod ((v.zip q).map (fun p => p.1 * p.2)).sum (d : ℤ) ≠ 0) ∧
    (solveIntRowSpan aTypeI v = .inIntSpan [2, -1, -2] ∧ checkIntRowComb aTypeI [2, -1, -2] v = true) :=
  ⟨⟨4, [-1, 0, 1], by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
end EverythingIsALie.Foundations.Parameters