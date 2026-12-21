/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Foundations.Translators.CertifiedFreudenthalStep

/-!
# Certified Refinement of the Executable Freudenthal Character Engine

Proves the global loop-invariant refinement of the self-checking executable Freudenthal engine
`freudenthalCharCert` against Mathlib's abstract split semisimple `[LieAlgebra.IsKilling K L]`
formal characters:

1. **Loop Invariant and Layer Completeness** (`nextWeightCandidates_spec`, `keepLayerCert_spec`,
   `no_weights_ge_depth`, `freudenthalLoopCert_refines`).
2. **Main Refinement Theorems**:
   - `freudenthalCharCert_refines_irred`: for any finite-dimensional irreducible `L`-module `V` with
     highest weight `wtOfDynkin M lam`.
   - `freudenthalCharCert_refines_formalChar`: for `SimpleHighestWeight b (wtOfDynkin M lam)`,
     giving duplicate-free length-`R.rank` weights with positive multiplicities and exact equality
     `formalChar H (SimpleHighestWeight b (wtOfDynkin M lam)) = ∑ p ∈ ch.toFinset, single (wtOfDynkin M p.1) p.2`.
3. **Concrete Kernel-Checked Sanity Suite** (`freudenthalCharCert_sanity_suite`): verifies
   `freudenthalCharCert` returns `some (freudenthalChar ...)` via `decide` on `rsSU2 [1]`,
   `rsSU3 [1, 1]`, and `rsG2 [1, 0]`.
-/

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

section RefinementProof
noncomputable section

open scoped BigOperators EverythingIsALie.Lie.WeylGroupWeightInvariance
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.VermaModuleExistence
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.CartanWeylExistence

variable {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] {b : (rootSystem H).Base} {R : RootSys}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [LieRingModule L V] [LieModule K L V]

private lemma nodup_map_of_injOn {α β γ : Type*} {f : α → β} {g : α → γ} :
    ∀ {l : List α}, (l.map f).Nodup → (∀ a ∈ l, ∀ c ∈ l, g a = g c → f a = f c) → (l.map g).Nodup
  | [], _, _ => List.nodup_nil
  | a :: xs, hnd, hinj => by
    rw [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨fun hmem => ?_, nodup_map_of_injOn hnd.2 fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy⟩
    obtain ⟨c, hc, hgc⟩ := List.mem_map.mp hmem
    have hfc := hinj c (List.mem_cons_of_mem a hc) a List.mem_cons_self hgc
    exact hnd.1 (List.mem_map.mpr ⟨c, hc, hfc⟩)

private structure LoopInv (M : RootSysModel b R) (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [LieRingModule L V] [LieModule K L V]
    (lam : Wt) (d : Nat) (table : List (List Nat × Int)) (ch : CharPoly)
    (frontier : List (List Nat × Wt)) : Prop where
  tab : TableExact M V lam d table
  ch_nodup : (ch.map Prod.fst).Nodup
  ch_sound : ∀ p ∈ ch, p.1.length = R.rank ∧ 0 < p.2 ∧ p.2 = (formalChar H V).coeff (wtOfDynkin M p.1) ∧
    ∃ k : List Nat, k.length = R.rank ∧ k.sum ≤ d ∧ wtOfDynkin M p.1 = wtOfCoords M lam k
  ch_complete : ∀ k : List Nat, k.length = R.rank → k.sum ≤ d →
    0 < (formalChar H V).coeff (wtOfCoords M lam k) →
    ∃ mu : Wt, (mu, (formalChar H V).coeff (wtOfCoords M lam k)) ∈ ch ∧
      wtOfDynkin M mu = wtOfCoords M lam k
  fr_sound : ∀ p ∈ frontier, p.1.length = R.rank ∧ p.2.length = R.rank ∧ p.1.sum = d ∧
    wtOfDynkin M p.2 = wtOfCoords M lam p.1 ∧ 0 < (formalChar H V).coeff (wtOfCoords M lam p.1)
  fr_complete : ∀ k : List Nat, k.length = R.rank → k.sum = d →
    0 < (formalChar H V).coeff (wtOfCoords M lam k) → k ∈ frontier.map Prod.fst

private lemma exists_pred_nat_coords [LieModule.IsIrreducible K L V]
    {M : RootSysModel b R} {lam : Wt} {v : V} (hv : IsHighestWeightVector b v (wtOfDynkin M lam))
    {k : List Nat} {m : Nat} (hk : k.length = R.rank) (hksum : k.sum = m + 1)
    (hsupp : wtOfCoords M lam k ∈ (formalChar H V).coeff.support) :
    ∃ (i : Fin R.rank) (kPrev : List Nat), kPrev.length = R.rank ∧ kPrev.sum = m ∧
      incAt i.1 kPrev = k ∧ wtOfCoords M lam kPrev ∈ (formalChar H V).coeff.support := by
  have hne : wtOfCoords M lam k ≠ wtOfDynkin M lam := fun heq => by
    have hk0 : k = List.replicate R.rank 0 := wtOfCoords_injective b M lam hk (by simp) <| by
      rw [heq]; simp [wtOfCoords]
    rw [hk0, List.sum_replicate, smul_zero] at hksum; omega
  obtain ⟨α, hα, hpred⟩ := exists_pred_weight_of_depth_pos b hv hsupp hne
  let i : Fin R.rank := M.idxEquiv.symm ⟨α, hα⟩
  have hα_eq : (rootSystem H).root α = (rootSystem H).root (M.idxEquiv i).1 := by simp [i]
  have hsingle : (rootSystem H).root (M.idxEquiv i).1 =
      ∑ j : Fin R.rank, ((if j = i then 1 else 0 : Nat) : K) • (rootSystem H).root (M.idxEquiv j).1 := by
    rw [Finset.sum_eq_single i (fun j _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  have hki_pos : 0 < k.getD i.1 0 := by
    by_contra h0; have hki0 : k.getD i.1 0 = 0 := Nat.eq_zero_of_not_pos h0
    let z : Fin R.rank → Int := fun j => (k.getD j.1 0 : Int) - if j = i then 1 else 0
    have hdiff : wtOfDynkin M lam - (wtOfCoords M lam k + (rootSystem H).root α) =
        ∑ j : Fin R.rank, (z j : K) • (rootSystem H).root (M.idxEquiv j).1 := by
      rw [hα_eq, wtOfCoords, sub_add_eq_sub_sub, sub_sub_cancel, hsingle, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ext h; simp only [z, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hji : j = i
      · simp [hji]; ring
      · simp [hji]
    exact not_weightLE_of_neg_coord b M hdiff (i₀ := i) (by simp only [z, ↓reduceIte]; omega)
      (formalChar_support_le_highestWeight b hv _ hpred)
  let kPrev : List Nat := List.ofFn fun j : Fin R.rank => if j = i then k.getD i.1 0 - 1 else k.getD j.1 0
  have hkP_len : kPrev.length = R.rank := by simp [kPrev]
  have hkP_get : ∀ j : Fin R.rank, kPrev.getD j.1 0 = if j = i then k.getD i.1 0 - 1 else k.getD j.1 0 := fun j => by
    simp [kPrev, j.2]
  have hinc : incAt i.1 kPrev = k := list_nat_eq_of_getD_eq ((incAt_length _ _).trans hkP_len) hk fun j => by
    rw [incAt_getD i.1 kPrev j.1 (by omega), hkP_get]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]; omega
    · have hji' : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
      rw [if_neg hji', hkP_get, if_neg hji]
  have hkP_sum : kPrev.sum = m := by have := incAt_sum i.1 kPrev (by omega); rw [hinc, hksum] at this; omega
  have hwtP : wtOfCoords M lam kPrev = wtOfCoords M lam k + (rootSystem H).root α := by
    have hsum_eq : ∑ j : Fin R.rank, (k.getD j.1 0 : K) • (rootSystem H).root (M.idxEquiv j).1 =
        (∑ j : Fin R.rank, (kPrev.getD j.1 0 : K) • (rootSystem H).root (M.idxEquiv j).1) +
          (rootSystem H).root (M.idxEquiv i).1 := by
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; rw [← add_smul]; congr 1
      rw [hkP_get j]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; norm_cast; omega
      · simp only [hji, ↓reduceIte, Nat.cast_zero, add_zero]
    rw [hα_eq]; unfold wtOfCoords; rw [hsum_eq]; abel
  exact ⟨i, kPrev, hkP_len, hkP_sum, hinc, hwtP ▸ hpred⟩

private lemma nextWeightCandidates_spec [LieModule.IsIrreducible K L V]
    {M : RootSysModel b R} {lam : Wt} {v : V} (hv : IsHighestWeightVector b v (wtOfDynkin M lam))
    {d : Nat} {table : List (List Nat × Int)} {ch : CharPoly} {frontier : List (List Nat × Wt)}
    (hInv : LoopInv M V lam d table ch frontier) :
    let cands := nextWeightCandidates R frontier
    (cands.map Prod.fst).Nodup ∧
    (∀ p ∈ cands, p.1.length = R.rank ∧ p.2.length = R.rank ∧ p.1.sum = d + 1 ∧
      wtOfDynkin M p.2 = wtOfCoords M lam p.1) ∧
    (∀ k : List Nat, k.length = R.rank → k.sum = d + 1 →
      0 < (formalChar H V).coeff (wtOfCoords M lam k) → k ∈ cands.map Prod.fst) := by
  let P : List Nat × Wt → Prop := fun p =>
    p.1.length = R.rank ∧ p.2.length = R.rank ∧ p.1.sum = d + 1 ∧ wtOfDynkin M p.2 = wtOfCoords M lam p.1
  have hstep : ∀ (fr : List (List Nat × Wt)) (acc : List (List Nat × Wt)),
      (∀ p ∈ fr, p.1.length = R.rank ∧ p.2.length = R.rank ∧ p.1.sum = d ∧
        wtOfDynkin M p.2 = wtOfCoords M lam p.1) →
      (acc.map Prod.fst).Nodup → (∀ q ∈ acc, P q) →
      let out := fr.foldl (fun a (k, mu) =>
        (List.range R.rank).foldl (fun a2 i => insertUniquePair a2 (incAt i k, vecSub mu (getRow R.cartan i))) a) acc
      (out.map Prod.fst).Nodup ∧ (∀ q ∈ out, P q) ∧
        (∀ k', k' ∈ out.map Prod.fst ↔
          k' ∈ acc.map Prod.fst ∨ ∃ p ∈ fr, ∃ i < R.rank, incAt i p.1 = k') := by
    intro fr; induction fr with
    | nil => intro acc _ hnd hacc; exact ⟨hnd, hacc, fun k' => by simp⟩
    | cons p rest ih =>
      intro acc hfr hnd hacc
      obtain ⟨hklen, hmulen, hksum, hwt⟩ := hfr p List.mem_cons_self
      have hP : ∀ i ∈ List.range R.rank, P (incAt i p.1, vecSub p.2 (getRow R.cartan i)) := fun i hi => by
        have hi' : i < R.rank := List.mem_range.mp hi
        have hrl : (getRow R.cartan i).length = R.rank := M.row_len ⟨i, hi'⟩
        refine ⟨by rw [incAt_length, hklen], by simp [vecSub, hmulen, hrl],
          by rw [incAt_sum i p.1 (by omega), hksum], ?_⟩
        rw [wtOfDynkin_sub M hmulen hrl, hwt, wtOfDynkin_row M ⟨i, hi'⟩, wtOfCoords, wtOfCoords, sub_sub]
        congr 1
        have hsingle : (rootSystem H).root (M.idxEquiv ⟨i, hi'⟩).1 =
            ∑ j : Fin R.rank, ((if j = ⟨i, hi'⟩ then 1 else 0 : Nat) : K) •
              (rootSystem H).root (M.idxEquiv j).1 := by
          rw [Finset.sum_eq_single ⟨i, hi'⟩ (fun j _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]; simp
        rw [hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_; rw [← add_smul]; congr 1
        have hinc := incAt_getD i p.1 j.1 (by omega)
        by_cases hji : j = ⟨i, hi'⟩
        · subst hji; simp only [↓reduceIte, hinc]; norm_cast
        · have hji' : j.1 ≠ i := fun h => hji (Fin.ext h)
          simp only [hji, hji', ↓reduceIte, hinc, Nat.cast_zero, add_zero]
      obtain ⟨hnd1, hacc1, hmem1⟩ := foldl_insertUniquePair_spec
        (fun i => (incAt i p.1, vecSub p.2 (getRow R.cartan i))) P (List.range R.rank) acc hnd hacc hP
      obtain ⟨hnd2, hacc2, hmem2⟩ := ih _ (fun q hq => hfr q (List.mem_cons_of_mem p hq)) hnd1 hacc1
      refine ⟨hnd2, hacc2, fun k' => ?_⟩
      rw [List.foldl_cons, hmem2 k', hmem1 k']
      refine ⟨?_, ?_⟩
      · rintro ((ha | ⟨i, hi, rfl⟩) | ⟨q, hq, i, hi, rfl⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨p, List.mem_cons_self, i, List.mem_range.mp hi, rfl⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, i, hi, rfl⟩
      · rintro (ha | ⟨q, hq, i, hi, rfl⟩)
        · exact Or.inl (Or.inl ha)
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact Or.inl (Or.inr ⟨i, List.mem_range.mpr hi, rfl⟩)
          · exact Or.inr ⟨q, hq', i, hi, rfl⟩
  obtain ⟨hnd, hvalid, hmem⟩ := hstep frontier []
    (fun p hp => let h := hInv.fr_sound p hp; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    List.nodup_nil (fun _ h => by cases h)
  refine ⟨hnd, hvalid, fun k hk hksum hpos => ?_⟩
  obtain ⟨i, kPrev, hkP_len, hkP_sum, hinc, hpred⟩ :=
    exists_pred_nat_coords hv hk hksum (Finsupp.mem_support_iff.mpr (ne_of_gt hpos))
  have hP_pos : 0 < (formalChar H V).coeff (wtOfCoords M lam kPrev) := by
    have hne0 := Finsupp.mem_support_iff.mp hpred
    have hnn := formalChar_coeff_nonneg (H := H) (V := V) (wtOfCoords M lam kPrev); omega
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hInv.fr_complete kPrev hkP_len hkP_sum hP_pos)
  exact (hmem k).mpr (Or.inr ⟨p, hp, i.1, i.2, hinc⟩)

private lemma keepLayerCert_spec [LieModule.IsIrreducible K L V]
    {M : RootSysModel b R} {posRoots : List PosRoot} (hpos : CertifiedPosRoots M posRoots)
    {lam : Wt} {v : V} (hv : IsHighestWeightVector b v (wtOfDynkin M lam))
    (hlam_len : lam.length = R.rank) (hlam_dom : ∀ x ∈ lam, 0 ≤ x)
    {d : Nat} {table : List (List Nat × Int)} (hTab : TableExact M V lam d table) :
    ∀ (cands : List (List Nat × Wt)) (acc : List (List Nat × Wt × Int)),
      (cands.map Prod.fst).Nodup → (acc.map Prod.fst).Nodup →
      (∀ k, k ∈ cands.map Prod.fst → k ∉ acc.map Prod.fst) →
      (∀ p ∈ cands, p.1.length = R.rank ∧ p.2.length = R.rank ∧ p.1.sum = d + 1 ∧
        wtOfDynkin M p.2 = wtOfCoords M lam p.1) →
      (∀ t ∈ acc, t.1.length = R.rank ∧ t.2.1.length = R.rank ∧ t.1.sum = d + 1 ∧
        wtOfDynkin M t.2.1 = wtOfCoords M lam t.1 ∧ 0 < t.2.2 ∧
        t.2.2 = (formalChar H V).coeff (wtOfCoords M lam t.1)) →
      ∃ kept, keepLayerCert R posRoots lam table (d + 1) cands acc = some kept ∧
        (kept.map Prod.fst).Nodup ∧
        (∀ t ∈ kept, t.1.length = R.rank ∧ t.2.1.length = R.rank ∧ t.1.sum = d + 1 ∧
          wtOfDynkin M t.2.1 = wtOfCoords M lam t.1 ∧ 0 < t.2.2 ∧
          t.2.2 = (formalChar H V).coeff (wtOfCoords M lam t.1)) ∧
        (∀ p ∈ cands, 0 < (formalChar H V).coeff (wtOfCoords M lam p.1) →
          (p.1, p.2, (formalChar H V).coeff (wtOfCoords M lam p.1)) ∈ kept) ∧
        (∀ t ∈ acc, t ∈ kept)
  | [], acc, _, hndA, _, _, hacc => ⟨acc, rfl, hndA, hacc, (fun _ h => by cases h), fun _ h => h⟩
  | (k, mu) :: rest, acc, hndC, hndA, hdisj, hcands, hacc => by
    obtain ⟨hk, hmu, hksum, hwt⟩ := hcands (k, mu) List.mem_cons_self
    have hw := weightMultCert_eq_true hpos hv hlam_len hlam_dom hTab hk hksum hmu hwt
    rw [hwt] at hw
    have hndC' : k ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by simpa using hndC
    have hnotA : k ∉ acc.map Prod.fst := hdisj k (by simp)
    set m := (formalChar H V).coeff (wtOfCoords M lam k)
    let acc' := if m > 0 then (k, mu, m) :: acc else acc
    have hndA' : (acc'.map Prod.fst).Nodup := by dsimp only [acc']; split_ifs; simp [hnotA, hndA]; exact hndA
    have hdisj' : ∀ k', k' ∈ rest.map Prod.fst → k' ∉ acc'.map Prod.fst := fun k' hk' => by
      dsimp only [acc']; split_ifs
      · simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨fun heq => hndC'.1 (heq ▸ hk'), hdisj k' (by simp [hk'])⟩
      · exact hdisj k' (by simp [hk'])
    have hacc' : ∀ t ∈ acc', t.1.length = R.rank ∧ t.2.1.length = R.rank ∧ t.1.sum = d + 1 ∧
        wtOfDynkin M t.2.1 = wtOfCoords M lam t.1 ∧ 0 < t.2.2 ∧
        t.2.2 = (formalChar H V).coeff (wtOfCoords M lam t.1) := fun t ht => by
      dsimp only [acc'] at ht; split_ifs at ht with hm
      · rcases List.mem_cons.mp ht with rfl | ht'
        · exact ⟨hk, hmu, hksum, hwt, hm, rfl⟩
        · exact hacc t ht'
      · exact hacc t ht
    obtain ⟨kept, hkept, hndK, hsoundK, hcompR, haccSub⟩ :=
      keepLayerCert_spec hpos hv hlam_len hlam_dom hTab rest acc' hndC'.2 hndA' hdisj'
        (fun p hp => hcands p (List.mem_cons_of_mem _ hp)) hacc'
    refine ⟨kept, ?_, hndK, hsoundK, fun p hp hmpos => ?_, fun t ht => haccSub t ?_⟩
    · simp only [keepLayerCert, hw]; exact hkept
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact haccSub (k, mu, m) (by dsimp only [acc']; rw [if_pos hmpos]; exact List.mem_cons_self)
      · exact hcompR p hp' hmpos
    · dsimp only [acc']; split_ifs
      · exact List.mem_cons_of_mem _ ht
      · exact ht

private lemma no_weights_ge_depth [LieModule.IsIrreducible K L V]
    {M : RootSysModel b R} {lam : Wt} {v : V} (hv : IsHighestWeightVector b v (wtOfDynkin M lam))
    {d : Nat} (hzero : ∀ k : List Nat, k.length = R.rank → k.sum = d + 1 →
      (formalChar H V).coeff (wtOfCoords M lam k) = 0) :
    ∀ n (k : List Nat), k.length = R.rank → k.sum = d + 1 + n →
      (formalChar H V).coeff (wtOfCoords M lam k) = 0
  | 0, k, hk, hsum => hzero k hk (by omega)
  | n + 1, k, hk, hsum => by
    by_contra hne0
    obtain ⟨_, kPrev, hkP_len, hkP_sum, _, hpred⟩ :=
      exists_pred_nat_coords hv hk (by omega : k.sum = (d + 1 + n) + 1) (Finsupp.mem_support_iff.mpr hne0)
    exact Finsupp.mem_support_iff.mp hpred (no_weights_ge_depth hv hzero n kPrev hkP_len hkP_sum)

private lemma formalChar_eq_sum_of_complete
    {M : RootSysModel b R} {ch : CharPoly}
    (hsound : ∀ p ∈ ch, p.1.length = R.rank ∧ 0 < p.2 ∧ p.2 = (formalChar H V).coeff (wtOfDynkin M p.1))
    (hcomp : ∀ γ ∈ (formalChar H V).coeff.support,
      ∃ mu : Wt, (mu, (formalChar H V).coeff γ) ∈ ch ∧ wtOfDynkin M mu = γ) :
    formalChar H V = ∑ p ∈ ch.toFinset, AddMonoidAlgebra.single (wtOfDynkin M p.1) p.2 := by
  classical
  ext γ; rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hγ : γ ∈ (formalChar H V).coeff.support
  · obtain ⟨mu, hmem, hwt⟩ := hcomp γ hγ
    rw [Finset.sum_eq_single (mu, (formalChar H V).coeff γ) (fun p hp hne => by
      rw [if_neg]; intro hpeq; apply hne
      have hp_mem := List.mem_toFinset.mp hp
      exact Prod.ext (wtOfDynkin_injective M (hsound p hp_mem).1 (hsound _ hmem).1 (hpeq.trans hwt.symm))
        (by rw [(hsound p hp_mem).2.2, hpeq])) (fun hnot => absurd (List.mem_toFinset.mpr hmem) hnot), if_pos hwt]
  · rw [Finsupp.notMem_support_iff.mp hγ]
    symm; refine Finset.sum_eq_zero fun p hp => ?_
    rw [if_neg]; intro hpeq
    have ⟨_, hmpos, hmeq⟩ := hsound p (List.mem_toFinset.mp hp)
    rw [hpeq, Finsupp.notMem_support_iff.mp hγ] at hmeq; omega

private lemma freudenthalLoopCert_refines [LieModule.IsIrreducible K L V]
    {M : RootSysModel b R} {posRoots : List PosRoot} (hpos : CertifiedPosRoots M posRoots)
    {lam : Wt} {v : V} (hv : IsHighestWeightVector b v (wtOfDynkin M lam))
    (hlam_len : lam.length = R.rank) (hlam_dom : ∀ x ∈ lam, 0 ≤ x) :
    ∀ (fuel d : Nat) (table : List (List Nat × Int)) (ch : CharPoly) (frontier : List (List Nat × Wt))
      (out : CharPoly),
      LoopInv M V lam d table ch frontier →
      freudenthalLoopCert R posRoots lam fuel d table ch frontier = some out →
      (out.map Prod.fst).Nodup ∧
      (∀ p ∈ out, p.1.length = R.rank ∧ 0 < p.2 ∧ p.2 = (formalChar H V).coeff (wtOfDynkin M p.1)) ∧
      formalChar H V = ∑ p ∈ out.toFinset, AddMonoidAlgebra.single (wtOfDynkin M p.1) p.2
  | 0, _, _, _, _, _, _, h => by simp [freudenthalLoopCert] at h
  | fuel + 1, d, table, ch, frontier, out, hInv, h => by
    have finish : (∀ k : List Nat, k.length = R.rank → k.sum = d + 1 →
        (formalChar H V).coeff (wtOfCoords M lam k) = 0) →
        (ch.map Prod.fst).Nodup ∧
        (∀ p ∈ ch, p.1.length = R.rank ∧ 0 < p.2 ∧ p.2 = (formalChar H V).coeff (wtOfDynkin M p.1)) ∧
        formalChar H V = ∑ p ∈ ch.toFinset, AddMonoidAlgebra.single (wtOfDynkin M p.1) p.2 := fun hzero => by
      refine ⟨hInv.ch_nodup, fun p hp => let s := hInv.ch_sound p hp; ⟨s.1, s.2.1, s.2.2.1⟩,
        formalChar_eq_sum_of_complete (fun p hp => let s := hInv.ch_sound p hp; ⟨s.1, s.2.1, s.2.2.1⟩)
          fun γ hγ => ?_⟩
      obtain ⟨k, hk, rfl⟩ := exists_nat_coords_of_weightLE b M (formalChar_support_le_highestWeight b hv γ hγ)
      have hle : k.sum ≤ d := by
        by_contra hgt
        exact Finsupp.mem_support_iff.mp hγ (no_weights_ge_depth hv hzero (k.sum - (d + 1)) k hk (by omega))
      have hne := Finsupp.mem_support_iff.mp hγ
      have hnn := formalChar_coeff_nonneg (H := H) (V := V) (wtOfCoords M lam k)
      exact hInv.ch_complete k hk hle (by omega)
    dsimp [freudenthalLoopCert] at h
    split_ifs at h with hfe
    · cases h
      refine finish fun k hk hksum => by
        by_contra hne0
        have hnn := formalChar_coeff_nonneg (H := H) (V := V) (wtOfCoords M lam k)
        obtain ⟨_, _, hcomp⟩ := nextWeightCandidates_spec hv hInv
        have hmem := hcomp k hk hksum (by omega)
        rw [List.isEmpty_iff.mp hfe] at hmem; simp [nextWeightCandidates] at hmem
    · obtain ⟨hndC, hvalC, hcompC⟩ := nextWeightCandidates_spec hv hInv
      obtain ⟨kept, hkept, hndK, hsoundK, hcompK, _⟩ :=
        keepLayerCert_spec hpos hv hlam_len hlam_dom hInv.tab
          (nextWeightCandidates R frontier) [] hndC List.nodup_nil (fun _ _ => by simp) hvalC
          (fun _ h => by cases h)
      rw [hkept] at h; dsimp only at h
      split_ifs at h with hke
      · cases h
        refine finish fun k hk hksum => by
          by_contra hne0
          have hnn := formalChar_coeff_nonneg (H := H) (V := V) (wtOfCoords M lam k)
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hcompC k hk hksum (by omega))
          have hmem := hcompK p hp (by omega)
          rw [List.isEmpty_iff.mp hke] at hmem; cases hmem
      · have hInv' : LoopInv M V lam (d + 1)
            (kept.map (fun (k, _, m) => (k, m)) ++ table)
            (kept.map (fun (_, mu, m) => (mu, m)) ++ ch)
            (kept.map (fun (k, mu, _) => (k, mu))) := by
          refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.map_append, List.nodup_append, List.map_map]
            have hcomp_fst : (Prod.fst ∘ fun x : List Nat × Wt × Int => (x.1, x.2.2)) = Prod.fst := rfl
            rw [hcomp_fst]
            refine ⟨hndK, hInv.tab.1, fun k hk1 k' hk2 heq => ?_⟩
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk1
            obtain ⟨p, hp, hp1⟩ := List.mem_map.mp hk2
            have h1 := (hsoundK t ht).2.2.1; have h2 := (hInv.tab.2.1 p hp).2.1; rw [hp1, ← heq] at h2; omega
          · intro p hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · obtain ⟨⟨k', mu', m'⟩, ht, rfl⟩ := List.mem_map.mp hp1
              have hs := hsoundK (k', mu', m') ht
              exact ⟨hs.1, by simp [hs.2.2.1], hs.2.2.2.2.1, hs.2.2.2.2.2⟩
            · have hs := hInv.tab.2.1 p hp2; exact ⟨hs.1, by omega, hs.2.2.1, hs.2.2.2⟩
          · intro k hk hkle hpos'
            rcases Nat.lt_or_eq_of_le hkle with hlt | heq
            · exact List.mem_append_right _ (hInv.tab.2.2 k hk (Nat.lt_succ_iff.mp hlt) hpos')
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hcompC k hk heq hpos')
              exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hcompK p hp hpos', rfl⟩)
          · rw [List.map_append, List.nodup_append, List.map_map]
            have hcomp_mu : (Prod.fst ∘ fun x : List Nat × Wt × Int => (x.2.1, x.2.2)) = fun x => x.2.1 := rfl
            rw [hcomp_mu]
            refine ⟨nodup_map_of_injOn hndK fun t₁ h₁ t₂ h₂ heq => ?_, hInv.ch_nodup, fun mu hmu1 mu' hmu2 heq => ?_⟩
            · have s₁ := hsoundK t₁ h₁; have s₂ := hsoundK t₂ h₂
              exact wtOfCoords_injective b M lam s₁.1 s₂.1
                (s₁.2.2.2.1.symm.trans ((congrArg (wtOfDynkin M) heq).trans s₂.2.2.2.1))
            · obtain ⟨t, ht, hmu_eq⟩ := List.mem_map.mp hmu1
              obtain ⟨p, hp, hp1⟩ := List.mem_map.mp hmu2
              have hs := hsoundK t ht
              obtain ⟨_, _, _, k2, hk2_len, hk2_le, hwt2⟩ := hInv.ch_sound p hp
              have hk2_eq : k2 = t.1 := wtOfCoords_injective b M lam hk2_len hs.1
                (hwt2.symm.trans ((congrArg (wtOfDynkin M) (hp1.trans (heq.symm.trans hmu_eq.symm))).trans hs.2.2.2.1))
              have ht_sum := hs.2.2.1; rw [← hk2_eq] at ht_sum; omega
          · intro p hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · obtain ⟨⟨k', mu', m'⟩, ht, rfl⟩ := List.mem_map.mp hp1
              have hs := hsoundK (k', mu', m') ht
              exact ⟨hs.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.trans (congrArg _ hs.2.2.2.1.symm),
                k', hs.1, by simp [hs.2.2.1], hs.2.2.2.1⟩
            · obtain ⟨h1, h2, h3, k2, hk2_len, hk2_le, hwt2⟩ := hInv.ch_sound p hp2
              exact ⟨h1, h2, h3, k2, hk2_len, by omega, hwt2⟩
          · intro k hk hkle hpos'
            rcases Nat.lt_or_eq_of_le hkle with hlt | heq
            · obtain ⟨mu, hmem, hwt⟩ := hInv.ch_complete k hk (Nat.lt_succ_iff.mp hlt) hpos'
              exact ⟨mu, List.mem_append_right _ hmem, hwt⟩
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hcompC k hk heq hpos')
              exact ⟨p.2, List.mem_append_left _ (List.mem_map.mpr ⟨_, hcompK p hp hpos', rfl⟩),
                (hvalC p hp).2.2.2⟩
          · intro p hp
            obtain ⟨⟨k', mu', m'⟩, ht, rfl⟩ := List.mem_map.mp hp
            have hs := hsoundK (k', mu', m') ht
            exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, by rw [← hs.2.2.2.2.2]; exact hs.2.2.2.2.1⟩
          · intro k hk heq hpos'
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hcompC k hk heq hpos')
            exact List.mem_map.mpr ⟨(p.1, p.2), List.mem_map.mpr ⟨_, hcompK p hp hpos', rfl⟩, rfl⟩
        exact freudenthalLoopCert_refines hpos hv hlam_len hlam_dom fuel (d + 1) _ _ _ out hInv' h

/-- **General Irreducible Refinement Theorem**: for any finite-dimensional irreducible `L`-module `V`
with highest weight `wtOfDynkin M lam`, whenever `freudenthalCharCert R posRoots lam = some ch`,
`ch` is duplicate-free with length-`R.rank` weights and positive multiplicities, and equals
`formalChar H V` in `AddMonoidAlgebra ℤ (Dual K H)`. -/
theorem freudenthalCharCert_refines_irred [LieModule.IsIrreducible K L V]
    {M : RootSysModel b R} {posRoots : List PosRoot} (hpos : CertifiedPosRoots M posRoots)
    {lam : Wt} {v : V} (hv : IsHighestWeightVector b v (wtOfDynkin M lam))
    (hlam_len : lam.length = R.rank) (hlam_dom : ∀ x ∈ lam, 0 ≤ x)
    {ch : CharPoly} (hcert : freudenthalCharCert R posRoots lam = some ch) :
    (ch.map Prod.fst).Nodup ∧
    (∀ p ∈ ch, p.1.length = R.rank ∧ 0 < p.2 ∧ p.2 = (formalChar H V).coeff (wtOfDynkin M p.1)) ∧
    formalChar H V = ∑ p ∈ ch.toFinset, AddMonoidAlgebra.single (wtOfDynkin M p.1) p.2 := by
  let k0 := List.replicate R.rank 0
  have hk0_len : k0.length = R.rank := by simp [k0]
  have hk0_sum : k0.sum = 0 := by simp [k0]
  have hk0_wt : wtOfCoords M lam k0 = wtOfDynkin M lam := by simp [wtOfCoords, k0]
  have h1 : (formalChar H V).coeff (wtOfDynkin M lam) = 1 := formalChar_highestWeight_coeff_eq_one b hv
  have hk_eq0 : ∀ k : List Nat, k.length = R.rank → k.sum ≤ 0 → k = k0 := fun k hk hle =>
    list_nat_eq_of_getD_eq hk hk0_len fun i => by
      have h1' := Finset.single_le_sum (f := fun j : Fin R.rank => k.getD j.1 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [sum_getD_eq_list_sum hk] at h1'
      have h0 : k.getD i.1 0 = 0 := by omega
      rw [h0]; simp [k0, i.2]
  have hInit : LoopInv M V lam 0 [(k0, 1)] [(lam, 1)] [(k0, lam)] :=
    { tab := ⟨by simp,
        fun p hp => by
          rcases List.mem_singleton.mp hp with rfl
          exact ⟨hk0_len, by simp [hk0_sum], by omega, by rw [hk0_wt, h1]⟩,
        fun k hk hle _ => by rw [hk_eq0 k hk hle, hk0_wt, h1]; exact List.mem_singleton_self _⟩
      ch_nodup := by simp
      ch_sound := fun p hp => by
        rcases List.mem_singleton.mp hp with rfl
        exact ⟨hlam_len, by omega, h1.symm, k0, hk0_len, by omega, hk0_wt.symm⟩
      ch_complete := fun k hk hle _ => by
        rw [hk_eq0 k hk hle, hk0_wt, h1]; exact ⟨lam, List.mem_singleton_self _, rfl⟩
      fr_sound := fun p hp => by
        rcases List.mem_singleton.mp hp with rfl
        exact ⟨hk0_len, hlam_len, hk0_sum, hk0_wt.symm, by rw [hk0_wt, h1]; omega⟩
      fr_complete := fun k hk hsum _ => by rw [hk_eq0 k hk (by omega)]; simp }
  exact freudenthalLoopCert_refines hpos hv hlam_len hlam_dom _ 0 [(k0, 1)] [(lam, 1)] [(k0, lam)] ch hInit hcert

/-- **Main Certified Freudenthal Refinement Theorem**: for any split semisimple
`[LieAlgebra.IsKilling K L]` Lie algebra with Cartan base `b`, `M : RootSysModel b R`,
`hpos : CertifiedPosRoots M posRoots`, dominant integral `lam : Wt`, and
`freudenthalCharCert R posRoots lam = some ch`, `ch` is duplicate-free with length-`R.rank`
weights and positive multiplicities, and equals
`formalChar H (SimpleHighestWeight b (wtOfDynkin M lam))`. -/
theorem freudenthalCharCert_refines_formalChar
    {M : RootSysModel b R} {posRoots : List PosRoot} (hpos : CertifiedPosRoots M posRoots)
    {lam : Wt} (hlam_len : lam.length = R.rank) (hlam_dom : ∀ x ∈ lam, 0 ≤ x)
    {ch : CharPoly} (hcert : freudenthalCharCert R posRoots lam = some ch) :
    letI : FiniteDimensional K (SimpleHighestWeight b (wtOfDynkin M lam)) :=
      simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hlam_len hlam_dom)
    (ch.map Prod.fst).Nodup ∧
    (∀ p ∈ ch, p.1.length = R.rank ∧ 0 < p.2 ∧
      p.2 = (formalChar H (SimpleHighestWeight b (wtOfDynkin M lam))).coeff (wtOfDynkin M p.1)) ∧
    formalChar H (SimpleHighestWeight b (wtOfDynkin M lam)) =
      ∑ p ∈ ch.toFinset, AddMonoidAlgebra.single (wtOfDynkin M p.1) p.2 := by
  let _ : FiniteDimensional K (SimpleHighestWeight b (wtOfDynkin M lam)) :=
    simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hlam_len hlam_dom)
  have _ : LieModule.IsIrreducible K L (SimpleHighestWeight b (wtOfDynkin M lam)) :=
    simpleHighestWeight_isIrreducible b (wtOfDynkin M lam)
  exact freudenthalCharCert_refines_irred hpos (simpleGen_isHighestWeightVector b (wtOfDynkin M lam))
    hlam_len hlam_dom hcert

end
end RefinementProof

/-! ### Concrete Kernel-Checked Sanity Suite (`decide`) -/

/-- Sanity check: `freudenthalCharCert` succeeds with `some` and agrees with `freudenthalChar`
on `SU(2)` fundamental `[1]`, `SU(3)` adjoint `[1, 1]`, and `G₂` fundamental `[1, 0]`. -/
theorem freudenthalCharCert_sanity_suite :
    freudenthalCharCert rsSU2 (generatePosRoots rsSU2) [1] = some (freudenthalChar rsSU2 [1]) ∧
    freudenthalCharCert rsSU3 (generatePosRoots rsSU3) [1, 1] = some (freudenthalChar rsSU3 [1, 1]) ∧
    freudenthalCharCert rsG2 (generatePosRoots rsG2) [1, 0] = some (freudenthalChar rsG2 [1, 0]) := by
  decide

end EverythingIsALie.Foundations.Translators