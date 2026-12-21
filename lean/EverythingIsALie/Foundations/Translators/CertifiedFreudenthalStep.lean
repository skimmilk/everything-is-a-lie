/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Foundations.Translators.RootSysModel

/-!
# Certified Executable Freudenthal Engine and Single-Step Exactness

Defines the self-checking executable Freudenthal engine (`freudenthalCharCert`), proves exact
equality with `freudenthalCharWith` whenever it returns `some ch`, and proves single-step exactness
of `rootStringContrib`, `posRootContrib`, `freudMultCert`, and `weightMultCert` against
`freudenthal_multiplicity_formula` and Weyl-group weight invariance.
-/

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

/-! ### 1. Certified Executable Freudenthal Engine -/

/-- Certified Freudenthal multiplicity at a dominant weight: verifies `den > 0`, `num ≥ 0`,
and exact divisibility `den ∣ num`. -/
def freudMultCert (R : RootSys) (posRoots : List PosRoot) (lam : Wt) (table : List (List Nat × Int))
    (depth : Nat) (k : List Nat) (mu : Wt) : Option Int :=
  let den := freudDenom R.symm lam mu k
  if den ≤ 0 then none else
    let num := 2 * posRoots.foldl (fun acc α => acc + posRootContrib table mu k depth α) 0
    if num < 0 || num % den != 0 then none else some (num / den)

/-- Certified weight multiplicity using Weyl reflection when `mu` has a negative entry and
certified Freudenthal recursion when `mu` is dominant. -/
def weightMultCert (R : RootSys) (posRoots : List PosRoot) (lam : Wt) (table : List (List Nat × Int))
    (depth : Nat) (k : List Nat) (mu : Wt) : Option Int :=
  match firstNegIdx mu 0 with
  | some j => match subAtOpt j (-(getInt mu j)).toNat k with
    | none => some 0 | some kRefl => some (lookupMult table kRefl)
  | none => freudMultCert R posRoots lam table depth k mu

/-- Certified layer filter evaluating `weightMultCert` over candidates in exact `foldl` order. -/
def keepLayerCert (R : RootSys) (posRoots : List PosRoot) (lam : Wt)
    (table : List (List Nat × Int)) (nextDepth : Nat) :
    List (List Nat × Wt) → List (List Nat × Wt × Int) → Option (List (List Nat × Wt × Int))
  | [], acc => some acc
  | (k, mu) :: rest, acc =>
    match weightMultCert R posRoots lam table nextDepth k mu with
    | none => none
    | some m => keepLayerCert R posRoots lam table nextDepth rest
        (if m > 0 then (k, mu, m) :: acc else acc)

/-- Certified Freudenthal recursion loop returning `none` on fuel exhaustion or any failed check,
and `some ch` only upon clean termination (`kept.isEmpty` or empty frontier). -/
def freudenthalLoopCert (R : RootSys) (posRoots : List PosRoot) (lam : Wt) :
    Nat → Nat → List (List Nat × Int) → CharPoly → List (List Nat × Wt) → Option CharPoly
  | 0, _, _, _, _ => none
  | fuel + 1, depth, table, ch, frontier =>
    if frontier.isEmpty then some ch else
      let nextDepth := depth + 1
      match keepLayerCert R posRoots lam table nextDepth (nextWeightCandidates R frontier) [] with
      | none => none
      | some kept =>
        if kept.isEmpty then some ch else
          freudenthalLoopCert R posRoots lam fuel nextDepth
            (kept.map (fun (k, _, m) => (k, m)) ++ table)
            (kept.map (fun (_, mu, m) => (mu, m)) ++ ch)
            (kept.map (fun (k, mu, _) => (k, mu)))

/-- Certified executable Freudenthal character engine returning `some ch` only on verified
clean termination. -/
def freudenthalCharCert (R : RootSys) (posRoots : List PosRoot) (lam : Wt) : Option CharPoly :=
  let k0 := List.replicate R.rank 0
  let fuel := 4 * (lam.foldl (fun acc x => acc + x.natAbs) 0 + 1) * (posRoots.length + 1)
  freudenthalLoopCert R posRoots lam fuel 0 [(k0, 1)] [(lam, 1)] [(k0, lam)]

private lemma freudMultCert_eq_freudMult {R : RootSys} {posRoots : List PosRoot} {lam : Wt}
    {table : List (List Nat × Int)} {depth : Nat} {k : List Nat} {mu : Wt} {m : Int}
    (h : freudMultCert R posRoots lam table depth k mu = some m) :
    m = freudMult R posRoots lam table depth k mu := by
  unfold freudMultCert at h; unfold freudMult; dsimp only at h ⊢; split_ifs at h with hden hbad
  cases h; rw [if_neg hden]
  set num := 2 * posRoots.foldl (fun acc α => acc + posRootContrib table mu k depth α) 0
  by_cases hnum : num ≤ 0
  · rw [if_pos hnum]; have hge : ¬ num < 0 := fun hlt => hbad (by simp [hlt]); rw [show num = 0 by omega, Int.zero_ediv]
  · rw [if_neg hnum]

private lemma weightMultCert_eq_weightMult {R : RootSys} {posRoots : List PosRoot} {lam : Wt}
    {table : List (List Nat × Int)} {depth : Nat} {k : List Nat} {mu : Wt} {m : Int}
    (h : weightMultCert R posRoots lam table depth k mu = some m) :
    m = weightMult R posRoots lam table depth k mu := by
  unfold weightMultCert at h; unfold weightMult
  cases hfn : firstNegIdx mu 0 with
  | none => rw [hfn] at h; exact freudMultCert_eq_freudMult h
  | some j =>
    rw [hfn] at h; dsimp only at h ⊢
    cases hs : subAtOpt j (-(getInt mu j)).toNat k <;> rw [hs] at h <;> simp at h ⊢ <;> exact h.symm

private lemma keepLayerCert_eq_foldl {R : RootSys} {posRoots : List PosRoot} {lam : Wt}
    {table : List (List Nat × Int)} {nextDepth : Nat} :
    ∀ {cands : List (List Nat × Wt)} {acc kept : List (List Nat × Wt × Int)},
      keepLayerCert R posRoots lam table nextDepth cands acc = some kept →
      kept = cands.foldl (fun a p =>
        let m := weightMult R posRoots lam table nextDepth p.1 p.2
        if m > 0 then (p.1, p.2, m) :: a else a) acc
  | [], acc, kept, h => by cases h; rfl
  | (k, mu) :: rest, acc, kept, h => by
    dsimp [keepLayerCert] at h
    cases hw : weightMultCert R posRoots lam table nextDepth k mu with
    | none => simp [hw] at h
    | some m => rw [hw] at h; simpa [List.foldl_cons, weightMultCert_eq_weightMult hw] using keepLayerCert_eq_foldl h

private lemma freudenthalLoopCert_eq_freudenthalLoop {R : RootSys} {posRoots : List PosRoot} {lam : Wt} :
    ∀ {fuel depth : Nat} {table : List (List Nat × Int)} {ch : CharPoly}
      {frontier : List (List Nat × Wt)} {out : CharPoly},
      freudenthalLoopCert R posRoots lam fuel depth table ch frontier = some out →
      out = freudenthalLoop R posRoots lam fuel depth table ch frontier
  | 0, _, _, _, _, _, h => by simp [freudenthalLoopCert] at h
  | fuel + 1, depth, table, ch, frontier, out, h => by
    dsimp [freudenthalLoopCert] at h; dsimp [freudenthalLoop]; split_ifs at h with hfe
    · cases h; simp [hfe]
    · rw [if_neg hfe]
      cases hk : keepLayerCert R posRoots lam table (depth + 1) (nextWeightCandidates R frontier) [] with
      | none => simp [hk] at h
      | some kept =>
        rw [hk] at h; dsimp only at h; rw [← keepLayerCert_eq_foldl hk]; split_ifs at h with hke
        · cases h; simp [hke]
        · rw [if_neg hke]; exact freudenthalLoopCert_eq_freudenthalLoop h

/-- Whenever `freudenthalCharCert` returns `some ch`, `ch` is literally equal to the output of
`freudenthalCharWith`. -/
theorem freudenthalCharCert_eq_freudenthalCharWith {R : RootSys} {posRoots : List PosRoot}
    {lam : Wt} {ch : CharPoly} (h : freudenthalCharCert R posRoots lam = some ch) :
    ch = freudenthalCharWith R posRoots lam :=
  freudenthalLoopCert_eq_freudenthalLoop h

/-! ### 2. Executable List and Lookup Specifications -/

section ExecSpecs

lemma firstNegIdx_some : ∀ {xs : List Int} {i j : Nat},
    firstNegIdx xs i = some j → i ≤ j ∧ j < i + xs.length ∧ getInt xs (j - i) < 0
  | [], _, _, h => by simp [firstNegIdx] at h
  | x :: xs, i, j, h => by
    dsimp [firstNegIdx] at h; split_ifs at h with hx
    · cases h; exact ⟨le_rfl, by simp, by simpa [getInt] using hx⟩
    · obtain ⟨h1, h2, h3⟩ := firstNegIdx_some h
      exact ⟨by omega, by simp; omega, by rw [show j - i = (j - (i + 1)) + 1 by omega]; simpa [getInt] using h3⟩

lemma firstNegIdx_none : ∀ {xs : List Int} {i : Nat}, firstNegIdx xs i = none → ∀ x ∈ xs, 0 ≤ x
  | [], _, _, _, hx => by cases hx
  | x :: xs, i, h, y, hy => by
    dsimp [firstNegIdx] at h; split_ifs at h with hx
    exact (List.mem_cons.mp hy).elim (fun hyx => by omega) (firstNegIdx_none h y)

lemma lookupMult_eq_of_nodup : ∀ {table : List (List Nat × Int)} {k : List Nat} {m : Int},
    (table.map Prod.fst).Nodup → (k, m) ∈ table → lookupMult table k = m
  | [], _, _, _, hmem => by cases hmem
  | (k', m') :: rest, k, m, hnd, hmem => by
    have hnd' : k' ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by simpa using hnd
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq; simp [lookupMult]
    · have hne : k' ≠ k := fun h => hnd'.1 (h ▸ List.mem_map.mpr ⟨(k, m), htail, rfl⟩)
      simpa [lookupMult, beq_false_of_ne hne] using lookupMult_eq_of_nodup hnd'.2 htail

lemma lookupMult_eq_zero_of_not_mem : ∀ {table : List (List Nat × Int)} {k : List Nat},
    k ∉ table.map Prod.fst → lookupMult table k = 0
  | [], _, _ => rfl
  | (k', m') :: rest, k, hnot => by
    have hne : k' ≠ k := fun h => hnot (by simp [h])
    simpa [lookupMult, beq_false_of_ne hne] using
      lookupMult_eq_zero_of_not_mem (fun h => hnot (by simp [h]))

lemma insertUniquePair_nodup {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] {β : Type}
    {acc : List (α × β)} {p : α × β} (hnd : (acc.map Prod.fst).Nodup) :
    ((insertUniquePair acc p).map Prod.fst).Nodup := by
  unfold insertUniquePair; split_ifs with hany; · exact hnd
  · simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => hany ?_, hnd⟩
    obtain ⟨q, hq, hq1⟩ := List.mem_map.mp hmem
    exact List.any_eq_true.mpr ⟨q, hq, beq_iff_eq.mpr hq1⟩

lemma insertUniquePair_mem_fst {α : Type} [BEq α] [LawfulBEq α] {β : Type}
    (acc : List (α × β)) (p : α × β) (k : α) :
    k ∈ (insertUniquePair acc p).map Prod.fst ↔ k = p.1 ∨ k ∈ acc.map Prod.fst := by
  unfold insertUniquePair; split_ifs with hany
  · refine ⟨Or.inr, ?_⟩; rintro (rfl | h)
    · obtain ⟨q, hq, hq1⟩ := List.any_eq_true.mp hany
      exact List.mem_map.mpr ⟨q, hq, beq_iff_eq.mp hq1⟩
    · exact h
  · simp

lemma insertUniquePair_subset {α : Type} [BEq α] {β : Type}
    {acc : List (α × β)} {p q : α × β} (hq : q ∈ insertUniquePair acc p) : q = p ∨ q ∈ acc := by
  unfold insertUniquePair at hq; split_ifs at hq
  · exact Or.inr hq
  · exact List.mem_cons.mp hq

lemma foldl_add_eq_sum {α : Type} (f : α → Int) :
    ∀ (l : List α) (init : Int), l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum
  | [], init => by simp
  | x :: xs, init => by rw [List.foldl_cons, foldl_add_eq_sum f xs (init + f x), List.map_cons, List.sum_cons, add_assoc]

lemma list_map_sum_eq_finset_sum {α : Type} [DecidableEq α] (f : α → Int) :
    ∀ {l : List α}, l.Nodup → (l.map f).sum = ∑ x ∈ l.toFinset, f x
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, list_map_sum_eq_finset_sum f hnd.2, List.toFinset_cons,
      Finset.sum_insert (by simpa using hnd.1)]

lemma foldl_insertUniquePair_spec {γ : Type} (g : γ → List Nat × Wt) (P : List Nat × Wt → Prop) :
    ∀ (xs : List γ) (acc : List (List Nat × Wt)),
      (acc.map Prod.fst).Nodup → (∀ q ∈ acc, P q) → (∀ x ∈ xs, P (g x)) →
      let out := xs.foldl (fun a x => insertUniquePair a (g x)) acc
      (out.map Prod.fst).Nodup ∧ (∀ q ∈ out, P q) ∧
        (∀ k, k ∈ out.map Prod.fst ↔ k ∈ acc.map Prod.fst ∨ ∃ x ∈ xs, (g x).1 = k)
  | [], acc, hnd, hacc, _ => ⟨hnd, hacc, fun k => by simp⟩
  | x :: xs, acc, hnd, hacc, hxs => by
    obtain ⟨h1, h2, h3⟩ := foldl_insertUniquePair_spec g P xs (insertUniquePair acc (g x))
      (insertUniquePair_nodup (p := g x) hnd)
      (fun q hq => (insertUniquePair_subset hq).elim (fun heq => heq ▸ hxs x List.mem_cons_self) (hacc q))
      (fun y hy => hxs y (List.mem_cons_of_mem x hy))
    refine ⟨h1, h2, fun k => ?_⟩
    rw [List.foldl_cons, h3 k, insertUniquePair_mem_fst]
    refine ⟨?_, ?_⟩
    · rintro ((rfl | ha) | ⟨y, hy, rfl⟩)
      · exact Or.inr ⟨x, List.mem_cons_self, rfl⟩
      · exact Or.inl ha
      · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, rfl⟩
    · rintro (ha | ⟨y, hy, rfl⟩)
      · exact Or.inl (Or.inr ha)
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨y, hy', rfl⟩

end ExecSpecs

/-! ### 3. Single-Step Exactness of Freudenthal Recursion and Weyl Reflection -/

section SingleStepExactness
noncomputable section

open scoped BigOperators EverythingIsALie.Lie.WeylGroupWeightInvariance
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight
open EverythingIsALie.Lie.WeylDimension (posRoots weylRho)
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.FreudenthalMultiplicity

variable {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] {b : (rootSystem H).Base} {R : RootSys}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [LieRingModule L V] [LieModule K L V]

/-- Table invariant up to depth `d`: duplicate-free, sound, and complete for all positive-multiplicity
weights of `V` at depth `≤ d`. -/
def TableExact (M : RootSysModel b R) (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [LieRingModule L V] [LieModule K L V]
    (lam : Wt) (d : Nat) (table : List (List Nat × Int)) : Prop :=
  (table.map Prod.fst).Nodup ∧
  (∀ p ∈ table, p.1.length = R.rank ∧ p.1.sum ≤ d ∧ 0 < p.2 ∧
    p.2 = (formalChar H V).coeff (wtOfCoords M lam p.1)) ∧
  (∀ k : List Nat, k.length = R.rank → k.sum ≤ d →
    0 < (formalChar H V).coeff (wtOfCoords M lam k) →
    (k, (formalChar H V).coeff (wtOfCoords M lam k)) ∈ table)

omit [CharZero K] [FiniteDimensional K L] [IsKilling K L] [IsTriangularizable K H L] in
lemma formalChar_coeff_nonneg (γ : Dual K H) : 0 ≤ (formalChar H V).coeff γ := by
  rw [formalChar_apply]; exact Int.natCast_nonneg _

lemma lookupMult_eq_true {M : RootSysModel b R} {lam : Wt} {d : Nat}
    {table : List (List Nat × Int)} (hTab : TableExact M V lam d table)
    {k : List Nat} (hk : k.length = R.rank) (hd : k.sum ≤ d) :
    lookupMult table k = (formalChar H V).coeff (wtOfCoords M lam k) := by
  by_cases hpos : 0 < (formalChar H V).coeff (wtOfCoords M lam k)
  · exact lookupMult_eq_of_nodup hTab.1 (hTab.2.2 k hk hd hpos)
  · have h0 : (formalChar H V).coeff (wtOfCoords M lam k) = 0 := by
      have := formalChar_coeff_nonneg (H := H) (V := V) (wtOfCoords M lam k); omega
    rw [h0]; refine lookupMult_eq_zero_of_not_mem fun hmem => ?_
    obtain ⟨⟨k', m'⟩, hp, rfl⟩ := List.mem_map.mp hmem
    have ⟨_, _, hmpos, hmeq⟩ := hTab.2.1 _ hp; omega

lemma coeff_eq_zero_of_not_weightLE [LieModule.IsIrreducible K L V]
    {v : V} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) {γ : Dual K H}
    (hnot : ¬ WeightLE b γ lam) : (formalChar H V).coeff γ = 0 := by
  by_contra hne
  exact hnot (formalChar_support_le_highestWeight b hv γ (Finsupp.mem_support_iff.mpr hne))

private lemma wtOfCoords_add_root_not_weightLE {M : RootSysModel b R} {posRoots : List PosRoot}
    (hpos : CertifiedPosRoots M posRoots) {lam : Wt} {k : List Nat} {α : PosRoot}
    (hα : α ∈ posRoots) {t : Nat} {i₀ : Fin R.rank}
    (hneg : (k.getD i₀.1 0 : Int) - (t : Int) * (α.coords.getD i₀.1 0 : Int) < 0) :
    ¬ WeightLE b (wtOfCoords M lam k + t • (rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1)
      (wtOfDynkin M lam) := by
  let z : Fin R.rank → Int := fun i => (k.getD i.1 0 : Int) - (t : Int) * (α.coords.getD i.1 0 : Int)
  have hdiff : wtOfDynkin M lam -
      (wtOfCoords M lam k + t • (rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1) =
      ∑ i : Fin R.rank, (z i : K) • (rootSystem H).root (M.idxEquiv i).1 := by
    rw [wtOfCoords, hpos.root_eq ⟨α, hα⟩, Finset.smul_sum, sub_add_eq_sub_sub, sub_sub_cancel,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext h; simp only [z, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  exact not_weightLE_of_neg_coord b M hdiff (i₀ := i₀) hneg

private lemma wtOfCoords_eq_add_posRoot {M : RootSysModel b R} {posRoots : List PosRoot}
    (hpos : CertifiedPosRoots M posRoots) {lam : Wt} {k k' : List Nat} {α : PosRoot}
    (hα : α ∈ posRoots) (hget : ∀ j, k'.getD j 0 + α.coords.getD j 0 = k.getD j 0) :
    wtOfCoords M lam k' =
      wtOfCoords M lam k + (rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1 := by
  have hsum : ∑ i : Fin R.rank, (k.getD i.1 0 : K) • (rootSystem H).root (M.idxEquiv i).1 =
      (∑ i : Fin R.rank, (k'.getD i.1 0 : K) • (rootSystem H).root (M.idxEquiv i).1) +
        (rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1 := by
    rw [hpos.root_eq ⟨α, hα⟩, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]; congr 1; exact_mod_cast (hget i.1).symm
  unfold wtOfCoords; rw [hsum]; abel

private lemma rootStringContrib_eq_sum [LieModule.IsIrreducible K L V]
    {M : RootSysModel b R} {posRoots : List PosRoot} (hpos : CertifiedPosRoots M posRoots)
    {lam mu : Wt} {v : V} (hv : IsHighestWeightVector b v (wtOfDynkin M lam))
    {d : Nat} {table : List (List Nat × Int)} (hTab : TableExact M V lam d table)
    {α : PosRoot} (hα : α ∈ posRoots) :
    ∀ (fuel m : Nat) (kCur : List Nat) (bCur acc : Int),
      kCur.length = R.rank → kCur.sum ≤ d → kCur.sum ≤ fuel →
      wtOfCoords M lam kCur = wtOfDynkin M mu + m • (rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1 →
      bCur = dotInt mu α.scaled + (m : Int) * α.normSq →
      rootStringContrib table α fuel kCur bCur acc =
        acc + ∑ t ∈ Finset.Icc 1 fuel,
          (dotInt mu α.scaled + ((m + t : Nat) : Int) * α.normSq) *
            (formalChar H V).coeff (wtOfDynkin M mu + (m + t) • (rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1)
  | 0, _, _, _, acc, _, _, _, _, _ => by simp [rootStringContrib]
  | fuel + 1, m, kCur, bCur, acc, hklen, hkd, hkf, hwt, hb => by
    unfold rootStringContrib
    cases hs : subNatOpt kCur α.coords with
    | none =>
      dsimp only
      obtain ⟨j, hj, hlt⟩ := subNatOpt_none_exists_lt (hklen.trans (hpos.coords_len α hα).symm) hs
      have hzero : ∑ t ∈ Finset.Icc 1 (fuel + 1),
          (dotInt mu α.scaled + ((m + t : Nat) : Int) * α.normSq) *
            (formalChar H V).coeff (wtOfDynkin M mu + (m + t) • (rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have hmt : wtOfDynkin M mu + (m + t) • (rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1 =
            wtOfCoords M lam kCur + t • (rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1 := by
          rw [hwt, add_smul, add_assoc]
        have h1 : α.coords.getD j 0 ≤ t * α.coords.getD j 0 := Nat.le_mul_of_pos_left _ (by omega)
        rw [hmt, coeff_eq_zero_of_not_weightLE (H := H) (V := V) hv
          (wtOfCoords_add_root_not_weightLE hpos hα (i₀ := ⟨j, hklen ▸ hj⟩) (by dsimp; omega)), mul_zero]
      rw [hzero, add_zero]
    | some kNext =>
      dsimp only
      obtain ⟨hl1, _, hsum, hget⟩ := subNatOpt_some_spec hs
      have hαpos := hpos.coords_sum_pos hα
      have hkN_len : kNext.length = R.rank := hl1.trans hklen
      have hkN_d : kNext.sum ≤ d := by omega
      have hwtN : wtOfCoords M lam kNext =
          wtOfDynkin M mu + (m + 1) • (rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1 := by
        rw [wtOfCoords_eq_add_posRoot hpos hα hget, hwt, add_smul, one_smul, add_assoc]
      have hbN : bCur + α.normSq = dotInt mu α.scaled + ((m + 1 : Nat) : Int) * α.normSq := by
        rw [hb]; push_cast; ring
      rw [rootStringContrib_eq_sum hpos hv hTab hα fuel (m + 1) kNext (bCur + α.normSq)
        (acc + (bCur + α.normSq) * lookupMult table kNext) hkN_len hkN_d (by omega) hwtN hbN,
        lookupMult_eq_true hTab hkN_len hkN_d, hwtN, hbN, add_assoc]
      congr 1
      rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.succ_le_succ (Nat.zero_le fuel))]
      congr 1; symm
      refine Finset.sum_bij (fun t _ => t - 1)
        (fun t ht => by simp only [Finset.mem_Ioc, Finset.mem_Icc] at ht ⊢; omega)
        (fun t₁ ht₁ t₂ ht₂ h => by simp only [Finset.mem_Ioc] at ht₁ ht₂; omega)
        (fun t ht => ⟨t + 1, by simp only [Finset.mem_Ioc, Finset.mem_Icc] at ht ⊢; omega, by omega⟩)
        (fun t ht => by simp only [Finset.mem_Ioc] at ht; rw [show m + 1 + (t - 1) = m + t by omega])

private lemma posRootContrib_eq_sum [LieModule.IsIrreducible K L V]
    {M : RootSysModel b R} {posRoots : List PosRoot} (hpos : CertifiedPosRoots M posRoots)
    {lam mu : Wt} {v : V} (hv : IsHighestWeightVector b v (wtOfDynkin M lam))
    {d : Nat} {table : List (List Nat × Int)} (hTab : TableExact M V lam d table)
    {k : List Nat} (hk : k.length = R.rank) (hksum : k.sum = d + 1)
    (hwt : wtOfDynkin M mu = wtOfCoords M lam k) {α : PosRoot} (hα : α ∈ posRoots) :
    posRootContrib table mu k (d + 1) α =
      ∑ t ∈ Finset.Icc 1 (d + 2),
        (dotInt mu α.scaled + (t : Int) * α.normSq) *
          (formalChar H V).coeff (wtOfDynkin M mu + t • (rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1) := by
  unfold posRootContrib
  cases hs : subNatOpt k α.coords with
  | none =>
    dsimp only
    obtain ⟨j, hj, hlt⟩ := subNatOpt_none_exists_lt (hk.trans (hpos.coords_len α hα).symm) hs
    symm; refine Finset.sum_eq_zero fun t ht => ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have h1 : α.coords.getD j 0 ≤ t * α.coords.getD j 0 := Nat.le_mul_of_pos_left _ (by omega)
    rw [hwt, coeff_eq_zero_of_not_weightLE (H := H) (V := V) hv
      (wtOfCoords_add_root_not_weightLE hpos hα (i₀ := ⟨j, hk ▸ hj⟩) (by dsimp; omega)), mul_zero]
  | some k1 =>
    dsimp only
    obtain ⟨hl1, _, hsum, hget⟩ := subNatOpt_some_spec hs
    have hαpos := hpos.coords_sum_pos hα
    have hk1_len : k1.length = R.rank := hl1.trans hk
    have hk1_d : k1.sum ≤ d := by omega
    have hwt1 : wtOfCoords M lam k1 =
        wtOfDynkin M mu + 1 • (rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1 := by
      rw [wtOfCoords_eq_add_posRoot hpos hα hget, hwt, one_smul]
    rw [rootStringContrib_eq_sum hpos hv hTab hα (d + 1) 1 k1 (dotInt mu α.scaled + α.normSq)
      ((dotInt mu α.scaled + α.normSq) * lookupMult table k1) hk1_len hk1_d (by omega) hwt1 (by ring),
      lookupMult_eq_true hTab hk1_len hk1_d, hwt1,
      ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.succ_le_succ (Nat.zero_le (d + 1)))]
    congr 1; · simp
    · refine Finset.sum_bij (fun t _ => t + 1)
        (fun t ht => by simp only [Finset.mem_Icc, Finset.mem_Ioc] at ht ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun t ht => ⟨t - 1, by simp only [Finset.mem_Icc, Finset.mem_Ioc] at ht ⊢; omega,
          by simp only [Finset.mem_Ioc] at ht; omega⟩)
        (fun t _ => by rw [show 1 + t = t + 1 by omega])

private lemma freudDenom_pos_of_dom {M : RootSysModel b R} {lam mu : Wt} {k : List Nat}
    (hlam_len : lam.length = R.rank) (hlam_dom : ∀ x ∈ lam, 0 ≤ x)
    (hmu_len : mu.length = R.rank) (hmu_dom : ∀ x ∈ mu, 0 ≤ x)
    (hk_len : k.length = R.rank) (hk_pos : 0 < k.sum) :
    0 < freudDenom R.symm lam mu k := by
  rw [freudDenom_eq_sum M.symm_len hlam_len hmu_len hk_len]
  have hterm_nn : ∀ i : Fin R.rank,
      0 ≤ (k.getD i.1 0 : Int) * getInt R.symm i.1 * (getInt lam i.1 + getInt mu i.1 + 2) := fun i => by
    have hli : 0 ≤ getInt lam i.1 := by rw [getInt_eq_getElem (by omega)]; exact hlam_dom _ (List.getElem_mem _)
    have hmi : 0 ≤ getInt mu i.1 := by rw [getInt_eq_getElem (by omega)]; exact hmu_dom _ (List.getElem_mem _)
    exact mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (M.symm_pos i).le) (by omega)
  have hex : ∃ i₀ : Fin R.rank, 0 < k.getD i₀.1 0 := by
    by_contra! h0
    have hsum0 : k.sum = 0 := by
      rw [← sum_getD_eq_list_sum hk_len]; exact Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h0 i)
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hli : 0 ≤ getInt lam i₀.1 := by rw [getInt_eq_getElem (by omega)]; exact hlam_dom _ (List.getElem_mem _)
  have hmi : 0 ≤ getInt mu i₀.1 := by rw [getInt_eq_getElem (by omega)]; exact hmu_dom _ (List.getElem_mem _)
  exact Finset.sum_pos' (fun i _ => hterm_nn i)
    ⟨i₀, Finset.mem_univ i₀, mul_pos (mul_pos (Int.natCast_pos.mpr hi₀) (M.symm_pos i₀)) (by omega)⟩

/-- Exactness of `freudMultCert` at a dominant weight `mu` of depth `d + 1`. -/
lemma freudMultCert_eq_true [LieModule.IsIrreducible K L V]
    {M : RootSysModel b R} {posRoots : List PosRoot} (hpos : CertifiedPosRoots M posRoots)
    {lam mu : Wt} {v : V} (hv : IsHighestWeightVector b v (wtOfDynkin M lam))
    (hlam_len : lam.length = R.rank) (hlam_dom : ∀ x ∈ lam, 0 ≤ x)
    {d : Nat} {table : List (List Nat × Int)} (hTab : TableExact M V lam d table)
    {k : List Nat} (hk : k.length = R.rank) (hksum : k.sum = d + 1)
    (hmu_len : mu.length = R.rank) (hmu_dom : ∀ x ∈ mu, 0 ≤ x)
    (hwt : wtOfDynkin M mu = wtOfCoords M lam k) :
    freudMultCert R posRoots lam table (d + 1) k mu =
      some ((formalChar H V).coeff (wtOfDynkin M mu)) := by
  classical
  set den := freudDenom R.symm lam mu k
  set num := 2 * posRoots.foldl (fun acc α => acc + posRootContrib table mu k (d + 1) α) 0
  have hden_pos : 0 < den := freudDenom_pos_of_dom (M := M) hlam_len hlam_dom hmu_len hmu_dom hk (by omega)
  have hcut : ∀ r ∈ WeylDimension.posRoots b,
      genWeightSpace V (wtOfDynkin M mu + (d + 2 + 1) • r.1.toLinear) = ⊥ := fun r hr => by
    let αsub := hpos.rootEquiv.symm ⟨r, hr⟩
    have hα := αsub.2
    have hαpos := hpos.coords_sum_pos hα
    have hex : ∃ i₀ : Fin R.rank, 0 < αsub.1.coords.getD i₀.1 0 := by
      by_contra! h0
      have hsum0 : αsub.1.coords.sum = 0 := by
        rw [← sum_getD_eq_list_sum (hpos.coords_len _ hα)]
        exact Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h0 i)
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    have hkle : k.getD i₀.1 0 ≤ d + 1 := by
      have hle := Finset.single_le_sum (f := fun j : Fin R.rank => k.getD j.1 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
      rw [sum_getD_eq_list_sum hk, hksum] at hle; exact hle
    have h1 : d + 2 + 1 ≤ (d + 2 + 1) * αsub.1.coords.getD i₀.1 0 := Nat.le_mul_of_pos_right _ hi₀
    have hr' : r.1.toLinear = (rootSystem H).root (hpos.rootEquiv αsub).1 := by simp [αsub]
    have hc0 : (formalChar H V).coeff (wtOfDynkin M mu + (d + 2 + 1) • r.1.toLinear) = 0 := by
      rw [hr', hwt]
      exact coeff_eq_zero_of_not_weightLE (H := H) (V := V) hv
        (wtOfCoords_add_root_not_weightLE hpos hα (i₀ := i₀) (by omega))
    by_contra hne
    exact Finsupp.mem_support_iff.mp ((formalChar_support_iff H V _).mpr hne) hc0
  obtain ⟨c₀, hc₀_ne, hc₀⟩ := M.symm_killing
  have hfreud := freudenthal_multiplicity_formula H b hv (wtOfDynkin M mu) hcut
  have hlhs : 2 * ((killingDualForm H (wtOfDynkin M lam + weylRho b) (wtOfDynkin M lam + weylRho b) -
      killingDualForm H (wtOfDynkin M mu + weylRho b) (wtOfDynkin M mu + weylRho b)) *
        (Module.finrank K (genWeightSpace V (wtOfDynkin M mu)) : K)) =
      ((den * (formalChar H V).coeff (wtOfDynkin M mu) : Int) : K) * c₀ := by
    rw [← mul_assoc, two_mul_casimir_diff M hc₀ hlam_len hmu_len hk hwt, formalChar_apply]
    push_cast; ring
  have hrhs : 2 * (2 * ∑ r ∈ WeylDimension.posRoots b, ∑ t ∈ Finset.Icc 1 (d + 2),
      killingDualForm H (wtOfDynkin M mu + t • r.1.toLinear) r.1.toLinear *
        (Module.finrank K (genWeightSpace V (wtOfDynkin M mu + t • r.1.toLinear)) : K)) =
      (num : K) * c₀ := by
    have hfold : num = 2 * ∑ α : {α // α ∈ posRoots}, posRootContrib table mu k (d + 1) α.1 := by
      dsimp only [num]
      rw [foldl_add_eq_sum, zero_add, list_map_sum_eq_finset_sum _ hpos.nodup,
        ← Finset.sum_coe_sort posRoots.toFinset]
      exact congrArg (2 * ·) (Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => List.mem_toFinset) _ _ fun _ => rfl)
    rw [hfold, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort (WeylDimension.posRoots b)]
    refine (Fintype.sum_equiv hpos.rootEquiv _ _ fun ⟨α, hα⟩ => ?_).symm
    rw [posRootContrib_eq_sum hpos hv hTab hk hksum hwt hα, Int.cast_sum, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hr_val : ((hpos.rootEquiv ⟨α, hα⟩).1.1.toLinear : Dual K H) =
        (rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1 := rfl
    rw [hr_val, formalChar_apply, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    have h1 := two_mul_killingDualForm_posRoot hpos hc₀ hmu_len hα
    have h2 := two_mul_killingDualForm_posRoot_self hpos hc₀ hα
    push_cast
    linear_combination
      -(2 * (Module.finrank K (genWeightSpace V (wtOfDynkin M mu + t • (rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1)) : K)) * h1 -
      (2 * (t : K) * (Module.finrank K (genWeightSpace V (wtOfDynkin M mu + t • (rootSystem H).root (hpos.rootEquiv ⟨α, hα⟩).1)) : K)) * h2
  have hmul_eq : den * (formalChar H V).coeff (wtOfDynkin M mu) = num :=
    Int.cast_injective (α := K) (mul_right_cancel₀ hc₀_ne (by rw [← hlhs, ← hrhs, hfreud]))
  have hm_nn := formalChar_coeff_nonneg (H := H) (V := V) (wtOfDynkin M mu)
  have hnum_nn : 0 ≤ num := by rw [← hmul_eq]; exact mul_nonneg hden_pos.le hm_nn
  have hmod : num % den = 0 := by rw [← hmul_eq]; exact Int.mul_emod_right den _
  have hdiv : num / den = (formalChar H V).coeff (wtOfDynkin M mu) := by
    rw [← hmul_eq]; exact Int.mul_ediv_cancel_left _ (ne_of_gt hden_pos)
  have hnot_le : ¬ den ≤ 0 := not_le.mpr hden_pos
  have hnot_bad : ¬ (num < 0 || num % den != 0) = true := by simp [not_lt.mpr hnum_nn, hmod]
  unfold freudMultCert; simp only [den, num] at hnot_le hnot_bad hdiv
  rw [if_neg hnot_le, if_neg hnot_bad, hdiv]

/-- Exactness of `weightMultCert` at any weight `mu` of depth `d + 1`. -/
lemma weightMultCert_eq_true [LieModule.IsIrreducible K L V]
    {M : RootSysModel b R} {posRoots : List PosRoot} (hpos : CertifiedPosRoots M posRoots)
    {lam mu : Wt} {v : V} (hv : IsHighestWeightVector b v (wtOfDynkin M lam))
    (hlam_len : lam.length = R.rank) (hlam_dom : ∀ x ∈ lam, 0 ≤ x)
    {d : Nat} {table : List (List Nat × Int)} (hTab : TableExact M V lam d table)
    {k : List Nat} (hk : k.length = R.rank) (hksum : k.sum = d + 1)
    (hmu_len : mu.length = R.rank) (hwt : wtOfDynkin M mu = wtOfCoords M lam k) :
    weightMultCert R posRoots lam table (d + 1) k mu =
      some ((formalChar H V).coeff (wtOfDynkin M mu)) := by
  unfold weightMultCert
  cases hfn : firstNegIdx mu 0 with
  | none => exact freudMultCert_eq_true hpos hv hlam_len hlam_dom hTab hk hksum hmu_len (firstNegIdx_none hfn) hwt
  | some j =>
    dsimp only; obtain ⟨_, hj_lt, hneg⟩ := firstNegIdx_some hfn
    simp only [Nat.zero_add, Nat.sub_zero] at hj_lt hneg
    have hj : j < R.rank := by omega
    set t : Nat := (-getInt mu j).toNat
    have ht_eq : (t : Int) = -getInt mu j := Int.toNat_of_nonneg (by omega)
    have ht_pos : 0 < t := by omega
    let w := weylGroup.ofIdx (rootSystem H) (M.idxEquiv ⟨j, hj⟩).1
    have hweyl : (formalChar H V).coeff (wtOfDynkin M mu) = (formalChar H V).coeff (w • wtOfDynkin M mu) := by
      rw [formalChar_apply, formalChar_apply, finrank_genWeightSpace_weylGroup H w (wtOfDynkin M mu)]
    have hw_eq : w • wtOfDynkin M mu = wtOfDynkin M mu + (t : K) • (rootSystem H).root (M.idxEquiv ⟨j, hj⟩).1 := by
      change (rootSystem H).reflection (M.idxEquiv ⟨j, hj⟩).1 (wtOfDynkin M mu) = _
      rw [RootPairing.reflection_apply, wtOfDynkin_coroot' M mu ⟨j, hj⟩, sub_eq_add_neg, ← neg_smul,
        show (-(getInt mu j) : K) = (t : K) by exact_mod_cast ht_eq.symm]
    have hsingle : (t : K) • (rootSystem H).root (M.idxEquiv ⟨j, hj⟩).1 =
        ∑ i : Fin R.rank, ((if i = ⟨j, hj⟩ then t else 0 : Nat) : K) • (rootSystem H).root (M.idxEquiv i).1 := by
      rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    cases hs : subAtOpt j t k with
    | none =>
      dsimp only; have hklt : k.getD j 0 < t := subAtOpt_none_lt (by omega) hs
      let z : Fin R.rank → Int := fun i => (k.getD i.1 0 : Int) - if i = ⟨j, hj⟩ then (t : Int) else 0
      have hdiff : wtOfDynkin M lam - (w • wtOfDynkin M mu) =
          ∑ i : Fin R.rank, (z i : K) • (rootSystem H).root (M.idxEquiv i).1 := by
        rw [hw_eq, hwt, wtOfCoords, sub_add_eq_sub_sub, sub_sub_cancel, hsingle, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ext h; simp only [z, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        by_cases hij : i = ⟨j, hj⟩
        · simp [hij]; ring
        · simp [hij]
      rw [hweyl, coeff_eq_zero_of_not_weightLE (H := H) (V := V) hv
        (not_weightLE_of_neg_coord b M hdiff (i₀ := ⟨j, hj⟩) (by simp only [z, ↓reduceIte]; omega))]
    | some kRefl =>
      dsimp only; obtain ⟨hl, _, hle, hsum, hget⟩ := subAtOpt_some_spec hs
      have hwtR : wtOfCoords M lam kRefl = w • wtOfDynkin M mu := by
        have hsum_eq : ∑ i : Fin R.rank, (k.getD i.1 0 : K) • (rootSystem H).root (M.idxEquiv i).1 =
            (∑ i : Fin R.rank, (kRefl.getD i.1 0 : K) • (rootSystem H).root (M.idxEquiv i).1) +
              (t : K) • (rootSystem H).root (M.idxEquiv ⟨j, hj⟩).1 := by
          rw [hsingle, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; rw [← add_smul]; congr 1
          by_cases hij : i = ⟨j, hj⟩
          · subst hij; simp only [↓reduceIte, hget j]; norm_cast; omega
          · have hij' : i.1 ≠ j := fun h => hij (Fin.ext h)
            simp only [hij, hij', ↓reduceIte, hget i.1, Nat.cast_zero, add_zero]
        rw [hw_eq, hwt]; unfold wtOfCoords; rw [hsum_eq]; abel
      rw [lookupMult_eq_true hTab (hl.trans hk) (by omega), hwtR, ← hweyl]

end
end SingleStepExactness
end EverythingIsALie.Foundations.Translators