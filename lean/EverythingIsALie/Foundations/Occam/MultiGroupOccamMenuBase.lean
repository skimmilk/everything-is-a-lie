/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Occam.ThreeGenOccamBenchmark
import EverythingIsALie.Topology.AdamsBordism.GlobalAnomalyBordismMaster

/-!
# Global-Anomaly Bordism Filters and Generic Multi-Group Menu Infrastructure

Provides the executable global-anomaly filters and reusable algorithmic family-builder machinery
backing `MultiGroupOccamMenu.lean`:
1. **Global-Anomaly Consistency Filters (`passesGlobalAnomalyFilter`, `passesSpinZ4Filter`,
   `passesSpinZ4ModelFilter`):**
   - Maps every compact `SimpleFactor` to its Killing–Cartan `SimpleLieType` and proves that every
     `SU(2)` or `Sp(k)` (`k ≥ 1`) factor has `GlobalAnomalyBordismMaster.derivedBordism5Order = 2`.
   - Computes per-factor Witten doublet counts (`factorWittenDoublets`) and total doublet count
     (`totalFundDoublets`), proving soundness directly against `derivedBordism5Order` and
     `WittenSU2SpectralFlow.witten_su2_global_anomaly_parity`.
   - Defines `passesSpinZ4Filter` and `passesSpinZ4ModelFilter` backed directly by
     `SpinBordismAnomalies.wwwZ16Index` and `GlobalAnomalyBordismMaster.spinZ4_order_16_pinch_matches_table`,
     together with concrete rejection and acceptance witnesses.
2. **Algorithmic Sublist Enumerator, Generic Family Builder, & Description-Length Bounds:**
   - Order-preserving powerset (`enumSublists`) and cardinality-bounded (`enumSublistsUpTo`)
     generators with exact membership (`List.Sublist`) and `Nodup` proofs.
   - Generic Cartesian family constructor `buildFamilyDep` with length, membership, `Nodup`,
     anomaly-freedom, global-anomaly, and `lieModelEncoder` description-length bound theorems.
-/

open scoped BigOperators
open EverythingIsALie.Gauge.CertifiedAnomalyEnumerator
open EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Lie

namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Gauge.StandardModel
open EverythingIsALie.Gauge.RG
open EverythingIsALie.CompactLie
open EverythingIsALie.Topology

/-! ## 1. Global-Anomaly Consistency Filter (Witten `ℤ₂` & Wang–Wen–Witten `Spin-ℤ₄`) -/

/-- Map every valid compact simple factor in `ReductiveGroup` to its Killing–Cartan `SimpleLieType`. -/
def simpleFactorToLieType : SimpleFactor → Option SimpleLieType
  | .su n => if h : 2 ≤ n then some (.A (n - 1) (by omega)) else none
  | .so n =>
    if h5 : 5 ≤ n then
      if hodd : n % 2 = 1 then some (.B (n / 2) (by omega))
      else if h6 : n = 6 then some (.A 3 (by omega))
      else some (.D (n / 2) (by omega))
    else none
  | .sp k =>
    if hk1 : k = 1 then some (.A 1 (by omega))
    else if hk2 : k = 2 then some (.B 2 (by omega))
    else if hk3 : 3 ≤ k then some (.C k hk3)
    else none
  | .g2 => some .G2 | .f4 => some .F4 | .e6 => some .E6 | .e7 => some .E7 | .e8 => some .E8

/-- Every `SU(2)` or `Sp(k)` (`k ≥ 1`) simple factor maps to a `SimpleLieType` whose first-principles
5D Spin-bordism order `GlobalAnomalyBordismMaster.derivedBordism5Order` equals `2`. -/
theorem simpleFactor_hasWitten_derivedBordism5Order_eq_two (F : SimpleFactor)
    (hW : F.hasWittenAnomaly = true) :
    ∃ g : SimpleLieType, simpleFactorToLieType F = some g ∧
      GlobalAnomalyBordismMaster.derivedBordism5Order (.simple g) = 2 := by
  cases F with
  | su n =>
    match n, hW with
    | 2, _ =>
      refine ⟨SimpleLieType.su2, rfl, ?_⟩
      rw [← GlobalAnomalyBordismMaster.spinBordism5_order_eq_derived]; rfl
    | 0, hW | 1, hW | _ + 3, hW => simp [SimpleFactor.hasWittenAnomaly] at hW
  | sp k =>
    have hk : 1 ≤ k := by simpa [SimpleFactor.hasWittenAnomaly] using hW
    by_cases h1 : k = 1
    · subst h1; refine ⟨.A 1 (by omega), by simp [simpleFactorToLieType], ?_⟩
      rw [← GlobalAnomalyBordismMaster.spinBordism5_order_eq_derived]; rfl
    · by_cases h2 : k = 2
      · subst h2; refine ⟨.B 2 (by omega), by simp [simpleFactorToLieType], ?_⟩
        rw [← GlobalAnomalyBordismMaster.spinBordism5_order_eq_derived]; rfl
      · have h3 : 3 ≤ k := by omega
        refine ⟨.C k h3, by simp [simpleFactorToLieType, h1, h2, h3], ?_⟩
        rw [← GlobalAnomalyBordismMaster.spinBordism5_order_eq_derived]
        simp [spinBordism5, SimpleLieType.hasWittenPi4Z2, FiniteBordismGroup.order]
  | _ => simp [SimpleFactor.hasWittenAnomaly] at hW

/-- Number of Witten-odd chiral multiplets (weighted by remaining gauge dimensions) charged under
simple factor `i` of `m.gauge`. -/
def factorWittenDoublets (m : LieModelSpec) (i : Fin m.gauge.simpleFactors.length) : ℕ :=
  (m.fermions.map fun f =>
    if repWittenParity m.gauge.simpleFactors[i] (f.reps i) then
      ratToNat (otherDim m.gauge f.reps i)
    else 0).sum

/-- Total Witten-odd fundamental/symplectic doublet count across all `SU(2)` and `Sp(k)` factors. -/
def totalFundDoublets (m : LieModelSpec) : ℕ :=
  ((List.finRange m.gauge.simpleFactors.length).map fun i =>
    if m.gauge.simpleFactors[i].hasWittenAnomaly then factorWittenDoublets m i else 0).sum

/-- Executable pure-data global-anomaly filter on `LieModelSpec`: requires even Witten doublet
multiplicity on every `SU(2)` or `Sp(k)` (`k ≥ 1`) simple gauge factor. -/
def passesGlobalAnomalyFilter (m : LieModelSpec) : Bool :=
  (List.finRange m.gauge.simpleFactors.length).all fun i =>
    !m.gauge.simpleFactors[i].hasWittenAnomaly || (factorWittenDoublets m i % 2 == 0)

private lemma list_sum_even_of_forall {l : List ℕ} (h : ∀ x ∈ l, Even x) : Even l.sum := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons a as ih =>
    simpa [List.sum_cons] using (h a (by simp)).add (ih fun x hx => h x (by simp [hx]))

/-- **Soundness of `passesGlobalAnomalyFilter`:** whenever `m` passes the filter, every `SU(2)` or
`Sp(k)` factor in `m.gauge` has `derivedBordism5Order = 2`, even Witten doublet count, unit
`WittenSU2SpectralFlow` Pfaffian ratio `+1`, and `Even (totalFundDoublets m)`. -/
theorem passesGlobalAnomalyFilter_sound (m : LieModelSpec)
    (hpass : passesGlobalAnomalyFilter m = true) :
    (∀ i : Fin m.gauge.simpleFactors.length,
      m.gauge.simpleFactors[i].hasWittenAnomaly = true →
        (∃ g : SimpleLieType, simpleFactorToLieType m.gauge.simpleFactors[i] = some g ∧
          GlobalAnomalyBordismMaster.derivedBordism5Order (.simple g) = 2) ∧
        Even (factorWittenDoublets m i) ∧
        (∏ _ : Fin (factorWittenDoublets m i),
          WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 1) /
          WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 0)) = 1) ∧
    Even (totalFundDoublets m) := by
  have hall : ∀ i : Fin m.gauge.simpleFactors.length,
      m.gauge.simpleFactors[i].hasWittenAnomaly = true → Even (factorWittenDoublets m i) := by
    intro i hW
    have hi := List.all_eq_true.mp hpass i (List.mem_finRange i)
    simp only [hW, Bool.not_true, Bool.false_or, beq_iff_eq] at hi
    exact Nat.even_iff.mpr hi
  refine ⟨fun i hW => ?_, ?_⟩
  · have hev := hall i hW
    exact ⟨simpleFactor_hasWitten_derivedBordism5Order_eq_two _ hW, hev,
      (WittenSU2SpectralFlow.witten_su2_global_anomaly_parity (factorWittenDoublets m i)).2.mpr hev⟩
  · apply list_sum_even_of_forall
    intro x hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    cases hW : m.gauge.simpleFactors[i].hasWittenAnomaly
    · exact ⟨0, by simp⟩
    · simpa using hall i hW

/-- Any `SU(2)` or `Sp(k)` factor with an odd number of Witten doublets fails
`passesGlobalAnomalyFilter` and produces Pfaffian sign flip `-1 ≠ 1`. -/
theorem passesGlobalAnomalyFilter_rejects_odd (m : LieModelSpec)
    (i : Fin m.gauge.simpleFactors.length)
    (hW : m.gauge.simpleFactors[i].hasWittenAnomaly = true)
    (hodd : Odd (factorWittenDoublets m i)) :
    passesGlobalAnomalyFilter m = false ∧
    (∏ _ : Fin (factorWittenDoublets m i),
      WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 1) /
      WittenSU2SpectralFlow.pfaffian2 (WittenSU2SpectralFlow.wittenSingleDoubletPath 0)) = -1 := by
  have hmod : factorWittenDoublets m i % 2 = 1 := Nat.odd_iff.mp hodd
  have hfalse : passesGlobalAnomalyFilter m = false := by
    by_contra h
    have ht : passesGlobalAnomalyFilter m = true := Bool.eq_true_of_not_eq_false h
    have hi := List.all_eq_true.mp ht i (List.mem_finRange i)
    simp only [hW, Bool.not_true, Bool.false_or, beq_iff_eq] at hi
    omega
  refine ⟨hfalse, ?_⟩
  rw [(WittenSU2SpectralFlow.witten_su2_global_anomaly_parity (factorWittenDoublets m i)).1]
  exact Odd.neg_one_pow hodd

/-- Executable `Spin ×_{ℤ₂} ℤ₄` Wang–Wen–Witten `ℤ₁₆` global-anomaly filter backed directly by
`SpinBordismAnomalies.wwwZ16Index`. -/
def passesSpinZ4Filter (nGen nNuR nExotic : ℕ) : Bool :=
  decide (wwwZ16Index nGen nNuR nExotic = 0)

/-- **Soundness of `passesSpinZ4Filter`:** bridges directly to `wwwZ16Index`, modular `16`-plet
completion, `derivedBordism5Order .spinZ4 = 16`, and the `ℝℙ⁵` `η`-invariant completeness pinch
in `GlobalAnomalyBordismMaster.spinZ4_order_16_pinch_matches_table`. -/
theorem passesSpinZ4Filter_sound (nGen nNuR nExotic : ℕ) :
    (passesSpinZ4Filter nGen nNuR nExotic = true ↔ wwwZ16Index nGen nNuR nExotic = 0) ∧
    (passesSpinZ4Filter nGen nNuR nExotic = true ↔ (nNuR + nExotic) ≡ nGen [MOD 16]) ∧
    GlobalAnomalyBordismMaster.derivedBordism5Order .spinZ4 = 16 ∧
    (∀ (G : Type) [AddCommGroup G] [Finite G] (gRP5 : G) (φ : G →+ AddCircle (1 : ℝ)),
      φ gRP5 = ((etaDaiFreedRP5 : ℝ) : AddCircle (1 : ℝ)) →
      Nat.card G ≤ GlobalAnomalyBordismMaster.derivedBordism5Order .spinZ4 →
      (passesSpinZ4Filter nGen nNuR 0 = true ↔ φ ((15 * nGen + nNuR) • gRP5) = 0)) := by
  have hiff : passesSpinZ4Filter nGen nNuR nExotic = true ↔ wwwZ16Index nGen nNuR nExotic = 0 := by
    simp [passesSpinZ4Filter]
  refine ⟨hiff, hiff.trans (www_z16_anomaly_cancellation nGen nNuR nExotic),
    GlobalAnomalyBordismMaster.spinZ4_order_16_pinch_matches_table.1, fun G _ _ gRP5 φ hφ hle => ?_⟩
  obtain ⟨_, _, _, _, hpinch⟩ :=
    GlobalAnomalyBordismMaster.spinZ4_order_16_pinch_matches_table.2.2 G gRP5 φ hφ hle
  rw [show passesSpinZ4Filter nGen nNuR 0 = true ↔ nNuR ≡ nGen [MOD 16] by
    simpa [passesSpinZ4Filter] using www_z16_anomaly_cancellation nGen nNuR 0, (hpinch nGen nNuR).symm]

/-- Model-level `Spin-ℤ₄` global-anomaly filter combining `passesGlobalAnomalyFilter` with
`passesSpinZ4Filter` across SM, `U(1)_X`, `SU(5)`, `SO(10)`, and Pati–Salam fermion spectra. -/
def passesSpinZ4ModelFilter (m : LieModelSpec) : Bool :=
  passesGlobalAnomalyFilter m &&
  if hF : m.gauge.simpleFactors = [.su 3, .su 2] then
    if hU : 1 ≤ m.gauge.numU1 then
      let i3 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hF]; decide⟩
      let i2 : Fin m.gauge.simpleFactors.length := ⟨1, by rw [hF]; decide⟩
      let u0 : Fin m.gauge.numU1 := ⟨0, hU⟩
      let isT3 (w : HighestWeight) : Bool := suNormPart 3 w == [0, 0, 0]
      let twoI (w : HighestWeight) : ℕ := (suDynkinLabels 2 w).getD 0 0
      let nGen := (m.fermions.filter fun f =>
        isT3 (f.reps i3) && twoI (f.reps i2) == 1 && f.u1Charges u0 == -3).length
      let nNuR := (m.fermions.filter fun f =>
        isT3 (f.reps i3) && twoI (f.reps i2) == 0 && f.u1Charges u0 == 0).length
      let nVLL := (m.fermions.filter fun f =>
        isT3 (f.reps i3) && twoI (f.reps i2) == 1 && f.u1Charges u0 == 3).length
      passesSpinZ4Filter (nGen - nVLL) nNuR 0
    else false
  else if h5 : m.gauge = su5Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [h5]; decide⟩
    let nGen := (m.fermions.filter fun f => classifySU5Rep (f.reps i0) == some .r5bar).length
    let nNuR := (m.fermions.filter fun f => classifySU5Rep (f.reps i0) == some .r1).length
    passesSpinZ4Filter nGen nNuR 0
  else if h10 : m.gauge = so10Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [h10]; decide⟩
    let nGen := (m.fermions.filter fun f => classifySO10Rep (f.reps i0) == some .r16).length
    passesSpinZ4Filter nGen nGen 0
  else if hps : m.gauge = patiSalamGroup then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hps]; decide⟩
    let i1 : Fin m.gauge.simpleFactors.length := ⟨1, by rw [hps]; decide⟩
    let nGen := (m.fermions.filter fun f =>
      suNormPart 4 (f.reps i0) == [1, 0, 0, 0] && (suDynkinLabels 2 (f.reps i1)).getD 0 0 == 1).length
    passesSpinZ4Filter nGen nGen 0
  else true

/-- Anomalous `Sp(4)` single-fundamental decoy (`dim = 4`, odd Witten parity) and anomalous `SU(5)`
`5̄`-only decoy (`A(5̄) = -1 ≠ 0`). -/
def anomalousSp4WittenDecoy : LieModelSpec := ⟨⟨[.sp 2], 0⟩, 0, [⟨![[1, 0]], Fin.elim0⟩], [], []⟩
def anomalousSU5FiveBarDecoy : LieModelSpec := ⟨su5Group, 0, [⟨![hwSUAntifund 5], Fin.elim0⟩], [], []⟩

/-- Concrete global-anomaly filter acceptance and rejection witnesses across Witten `ℤ₂` and
Wang–Wen–Witten `Spin-ℤ₄`. -/
theorem global_anomaly_filter_witnesses :
    (passesGlobalAnomalyFilter anomalousSU2WittenDecoy = false ∧
     factorWittenDoublets anomalousSU2WittenDecoy ⟨0, by decide⟩ = 1 ∧
     passesGlobalAnomalyFilter anomalousSp4WittenDecoy = false ∧
     factorWittenDoublets anomalousSp4WittenDecoy ⟨0, by decide⟩ = 1 ∧
     passesGlobalAnomalyFilter anomalousSMNoLeptonDecoy = false ∧
     factorWittenDoublets anomalousSMNoLeptonDecoy ⟨1, by decide⟩ = 3) ∧
    (passesGlobalAnomalyFilter sm3GenModel = true ∧
     totalFundDoublets sm3GenModel = 12 ∧
     passesSpinZ4Filter 3 0 0 = false ∧ passesSpinZ4Filter 3 1 0 = false ∧
     passesSpinZ4Filter 3 2 0 = false ∧ passesSpinZ4Filter 3 3 0 = true ∧
     passesSpinZ4ModelFilter sm3GenModel = false ∧
     passesSpinZ4ModelFilter sm3Gen3NuRModel = true ∧
     passesSpinZ4ModelFilter sm3Gen3NuRDiracModel = true) := by
  decide +kernel

/-! ## 2. Algorithmic Sublist Enumerator, Generic Family Builder, & Description-Length Bounds -/

/-- Algorithmic enumeration of all ordered sublists of `pool` (exact powerset preserving order). -/
def enumSublists {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: xs => let sub := enumSublists xs; sub ++ sub.map (a :: ·)

/-- All ordered sublists of `pool` having length `≤ maxLen`. -/
def enumSublistsUpTo {α : Type*} (pool : List α) (maxLen : ℕ) : List (List α) :=
  (enumSublists pool).filter fun l => l.length ≤ maxLen

theorem mem_enumSublists_iff {α : Type*} (pool l : List α) :
    l ∈ enumSublists pool ↔ List.Sublist l pool := by
  induction pool generalizing l with
  | nil => simp [enumSublists]
  | cons a xs ih =>
    simp only [enumSublists, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨t, ht, rfl⟩)
      · exact List.Sublist.cons a h
      · exact List.Sublist.cons_cons a ht
    · intro h
      cases h with
      | cons _ h' => exact Or.inl h'
      | cons_cons _ h' => exact Or.inr ⟨_, h', rfl⟩

theorem enumSublists_nodup {α : Type*} {pool : List α} (hnd : pool.Nodup) :
    (enumSublists pool).Nodup := by
  induction pool with
  | nil => simp [enumSublists]
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    rw [enumSublists, List.nodup_append]
    refine ⟨ih hnd.2, (ih hnd.2).map fun _ _ h => (List.cons.inj h).2, fun l₁ hl₁ l₂ hl₂ hEq => ?_⟩
    rcases List.mem_map.mp hl₂ with ⟨t, _, rfl⟩
    subst hEq
    exact hnd.1 (((mem_enumSublists_iff xs (a :: t)).mp hl₁).subset (by simp))

theorem mem_enumSublistsUpTo_iff {α : Type*} (pool l : List α) (maxLen : ℕ) :
    l ∈ enumSublistsUpTo pool maxLen ↔ List.Sublist l pool ∧ l.length ≤ maxLen := by
  simp [enumSublistsUpTo, mem_enumSublists_iff]

theorem enumSublistsUpTo_nodup {α : Type*} {pool : List α} (hnd : pool.Nodup) (maxLen : ℕ) :
    (enumSublistsUpTo pool maxLen).Nodup :=
  (enumSublists_nodup hnd).filter _

/-- Generic algorithmic Cartesian family builder over fermion tags `fList` and scalar tag lists
`scList`, where scalar representations may depend on the fermion family (e.g. `U(1)_X` charges). -/
def buildFamilyDep {F S : Type*} (G : ReductiveGroup) (fList : List F) (scList : List (List S))
    (mkF : F → List (ChiralMultiplet G)) (mkS : F → S → ScalarMultipletSpec G 0) :
    List LieModelSpec :=
  fList.flatMap fun f => scList.map fun sc => ⟨G, 0, mkF f, [], sc.map (mkS f)⟩

theorem buildFamilyDep_length {F S : Type*} (G : ReductiveGroup) (fList : List F)
    (scList : List (List S)) (mkF : F → List (ChiralMultiplet G))
    (mkS : F → S → ScalarMultipletSpec G 0) :
    (buildFamilyDep G fList scList mkF mkS).length = fList.length * scList.length := by
  simp [buildFamilyDep, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]

theorem mem_buildFamilyDep_iff {F S : Type*} (G : ReductiveGroup) (fList : List F)
    (scList : List (List S)) (mkF : F → List (ChiralMultiplet G))
    (mkS : F → S → ScalarMultipletSpec G 0) (m : LieModelSpec) :
    m ∈ buildFamilyDep G fList scList mkF mkS ↔
      ∃ f ∈ fList, ∃ sc ∈ scList, m = ⟨G, 0, mkF f, [], sc.map (mkS f)⟩ := by
  simp only [buildFamilyDep, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨f, hf, sc, hsc, h⟩ => ⟨f, hf, sc, hsc, h.symm⟩,
    fun ⟨f, hf, sc, hsc, h⟩ => ⟨f, hf, sc, hsc, h.symm⟩⟩

theorem buildFamilyDep_nodup {F S : Type*} (G : ReductiveGroup) {fList : List F}
    {scList : List (List S)} {mkF : F → List (ChiralMultiplet G)}
    {mkS : F → S → ScalarMultipletSpec G 0}
    (hfNd : fList.Nodup) (hscNd : scList.Nodup)
    (hfInj : ∀ f₁ ∈ fList, ∀ f₂ ∈ fList, mkF f₁ = mkF f₂ → f₁ = f₂)
    (hsInj : ∀ f ∈ fList, Function.Injective (mkS f)) :
    (buildFamilyDep G fList scList mkF mkS).Nodup := by
  rw [buildFamilyDep, List.nodup_flatMap]
  refine ⟨fun f hf => hscNd.map fun sc₁ sc₂ h => ?_,
    hfNd.imp_of_mem fun {f₁ f₂} h1m h2m hne => List.disjoint_left.mpr fun m h1 h2 => ?_⟩
  · have hsc : sc₁.map (mkS f) = sc₂.map (mkS f) := by
      have := congrArg (fun m : LieModelSpec =>
        (⟨(m.gauge, m.numZ2), m.scalars⟩ : Σ gn : ReductiveGroup × ℕ, List (ScalarMultipletSpec gn.1 gn.2))) h
      simpa using eq_of_heq (Sigma.mk.inj this).2
    exact List.map_injective_iff.mpr (hsInj f hf) hsc
  · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp h2 with ⟨_, _, hEq⟩
    have hfEq : mkF f₁ = mkF f₂ := by
      have := congrArg (fun m : LieModelSpec => (⟨m.gauge, m.fermions⟩ : Σ G, List (ChiralMultiplet G))) hEq
      simpa using (eq_of_heq (Sigma.mk.inj this).2).symm
    exact hne (hfInj f₁ h1m f₂ h2m hfEq)

/-- Raw prefix-free bit cost of gauge group and chiral fermions (excluding scalar sector). -/
def baseRawBits (G : ReductiveGroup) (fs : List (ChiralMultiplet G)) : ℕ :=
  reductiveGroupEncoder.descLen G + eliasGammaEncoder.descLen 0 +
  (listEncoder (chiralMultipletEncoder G)).descLen fs +
  (listEncoder (listEncoder boolEncoder)).descLen []

/-- Run-length prefix-free bit cost of gauge group and chiral fermions (excluding scalar sector). -/
def baseRleBits (G : ReductiveGroup) (fs : List (ChiralMultiplet G)) : ℕ :=
  reductiveGroupEncoder.descLen G + eliasGammaEncoder.descLen 0 +
  (rleListEncoder (chiralMultipletEncoder G)).descLen fs +
  (listEncoder (listEncoder boolEncoder)).descLen []

private lemma rleEncode_length_le {α : Type*} [DecidableEq α] (xs : List α) :
    (rleEncode xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [rleEncode]
  | cons x xs ih =>
    simp only [rleEncode]
    cases h : rleEncode xs with
    | nil => simp
    | cons p rest =>
      rcases p with ⟨k, y⟩; rw [h] at ih
      by_cases hxy : x = y <;> simp [hxy] at ih ⊢ <;> omega

private lemma rleDecode_mem_and_fst_lt {α : Type*} (l : List (ℕ × α)) :
    ∀ p ∈ l, p.2 ∈ rleDecode l ∧ p.1 < (rleDecode l).length := by
  induction l with
  | nil => intro p hp; cases hp
  | cons q rest ih =>
    rcases q with ⟨k, x⟩; intro p hp
    rcases List.mem_cons.mp hp with rfl | htail
    · exact ⟨by simp [rleDecode], by simp [rleDecode]; omega⟩
    · obtain ⟨hm, hl⟩ := ih p htail
      exact ⟨by simp [rleDecode, hm], by simp [rleDecode]; omega⟩

private lemma eliasGamma_descLen_le_five {n : ℕ} (hn : n ≤ 4) : eliasGammaEncoder.descLen n ≤ 5 := by
  interval_cases n <;> decide

/-- Exact lower and upper bounds on `descriptionLength ⟨G, 0, fs, [], ss⟩` from base fermion costs
and single-scalar upper bound `sMax` whenever `ss.length ≤ 4`. -/
theorem descriptionLength_mk_bounds {G : ReductiveGroup}
    (fs : List (ChiralMultiplet G)) (ss : List (ScalarMultipletSpec G 0))
    {sMax : ℕ} (hlen : ss.length ≤ 4)
    (hsMax : ∀ s ∈ ss, (scalarMultipletEncoder G 0).descLen s ≤ sMax) :
    min (baseRawBits G fs) (baseRleBits G fs) ≤ descriptionLength ⟨G, 0, fs, [], ss⟩ ∧
    descriptionLength ⟨G, 0, fs, [], ss⟩ ≤ 1 + baseRleBits G fs + 5 + ss.length * (5 + sMax) := by
  have hraw : rawDescriptionLength ⟨G, 0, fs, [], ss⟩ =
      baseRawBits G fs + (listEncoder (scalarMultipletEncoder G 0)).descLen ss := by
    change ((reductiveGroupEncoder.encode G ++ eliasGammaEncoder.encode 0) ++
      ((listEncoder (chiralMultipletEncoder G)).encode fs ++
      ((listEncoder (listEncoder boolEncoder)).encode [] ++
      (listEncoder (scalarMultipletEncoder G 0)).encode ss))).length = _
    simp only [List.length_append]
    change reductiveGroupEncoder.descLen G + eliasGammaEncoder.descLen 0 +
      ((listEncoder (chiralMultipletEncoder G)).descLen fs +
      ((listEncoder (listEncoder boolEncoder)).descLen [] +
      (listEncoder (scalarMultipletEncoder G 0)).descLen ss)) = _
    unfold baseRawBits; omega
  have hrle : rleDescriptionLength ⟨G, 0, fs, [], ss⟩ =
      baseRleBits G fs + (rleListEncoder (scalarMultipletEncoder G 0)).descLen ss := by
    change ((reductiveGroupEncoder.encode G ++ eliasGammaEncoder.encode 0) ++
      ((rleListEncoder (chiralMultipletEncoder G)).encode fs ++
      ((listEncoder (listEncoder boolEncoder)).encode [] ++
      (rleListEncoder (scalarMultipletEncoder G 0)).encode ss))).length = _
    simp only [List.length_append]
    change reductiveGroupEncoder.descLen G + eliasGammaEncoder.descLen 0 +
      ((rleListEncoder (chiralMultipletEncoder G)).descLen fs +
      ((listEncoder (listEncoder boolEncoder)).descLen [] +
      (rleListEncoder (scalarMultipletEncoder G 0)).descLen ss)) = _
    unfold baseRleBits; omega
  rw [descriptionLength_eq_combined, hraw, hrle]
  refine ⟨by omega, ?_⟩
  have hsum : ((rleEncode ss).map fun p =>
      eliasGammaEncoder.descLen p.1 + (scalarMultipletEncoder G 0).descLen p.2).sum ≤
      (rleEncode ss).length * (5 + sMax) := by
    have hle : ∀ l : List (ℕ × ScalarMultipletSpec G 0),
        (∀ p ∈ l, eliasGammaEncoder.descLen p.1 + (scalarMultipletEncoder G 0).descLen p.2 ≤ 5 + sMax) →
        (l.map fun p => eliasGammaEncoder.descLen p.1 + (scalarMultipletEncoder G 0).descLen p.2).sum ≤
          l.length * (5 + sMax) := by
      intro l hl; induction l with
      | nil => simp
      | cons a as ih =>
        have h1 := hl a (by simp)
        have h2 := ih fun p hp => hl p (by simp [hp])
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]; omega
    apply hle; intro p hp
    obtain ⟨hmem, hlt⟩ := rleDecode_mem_and_fst_lt (rleEncode ss) p hp
    rw [rleDecode_rleEncode] at hmem hlt
    exact Nat.add_le_add (eliasGamma_descLen_le_five (by omega)) (hsMax p.2 hmem)
  have hlenR : (rleEncode ss).length ≤ ss.length := rleEncode_length_le ss
  have hlenE : eliasGammaEncoder.descLen (rleEncode ss).length ≤ 5 :=
    eliasGamma_descLen_le_five (le_trans hlenR hlen)
  have hmul : (rleEncode ss).length * (5 + sMax) ≤ ss.length * (5 + sMax) :=
    Nat.mul_le_mul_right _ hlenR
  have hrleList := rleListEncoder_descLen (scalarMultipletEncoder G 0) ss
  omega

/-- Unified invariant lift across any algorithmic `buildFamilyDep` family. -/
theorem buildFamilyDep_invariants {F S : Type*} (G : ReductiveGroup)
    (fList : List F) (scList : List (List S)) (sPool : List S)
    (mkF : F → List (ChiralMultiplet G)) (mkS : F → S → ScalarMultipletSpec G 0)
    (minB maxB sMax maxLen : ℕ)
    (hmaxLen : maxLen ≤ 4)
    (hscLen : ∀ sc ∈ scList, sc.length ≤ maxLen ∧ ∀ s ∈ sc, s ∈ sPool)
    (hAF : ∀ f ∈ fList, IsReductiveAnomalyFree G (mkF f))
    (hGA : ∀ f ∈ fList, passesGlobalAnomalyFilter ⟨G, 0, mkF f, [], []⟩ = true)
    (hBase : ∀ f ∈ fList, minB ≤ baseRawBits G (mkF f) ∧ minB ≤ baseRleBits G (mkF f) ∧
      baseRleBits G (mkF f) ≤ maxB)
    (hSc : ∀ f ∈ fList, ∀ s ∈ sPool, (scalarMultipletEncoder G 0).descLen (mkS f s) ≤ sMax) :
    ∀ m ∈ buildFamilyDep G fList scList mkF mkS,
      m.gauge = G ∧ IsReductiveAnomalyFree m.gauge m.fermions ∧
      passesGlobalAnomalyFilter m = true ∧
      minB ≤ descriptionLength m ∧
      descriptionLength m ≤ 1 + maxB + 5 + maxLen * (5 + sMax) := by
  intro m hm
  rcases (mem_buildFamilyDep_iff G fList scList mkF mkS m).mp hm with ⟨f, hf, sc, hsc, rfl⟩
  obtain ⟨hl, hsub⟩ := hscLen sc hsc
  obtain ⟨hminRaw, hminRle, hmaxRle⟩ := hBase f hf
  obtain ⟨hlo, hhi⟩ := descriptionLength_mk_bounds (mkF f) (sc.map (mkS f))
    (by simp; omega) (fun s hs => by
      rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩; exact hSc f hf t (hsub t ht))
  have hmul : sc.length * (5 + sMax) ≤ maxLen * (5 + sMax) := Nat.mul_le_mul_right _ hl
  refine ⟨rfl, hAF f hf, hGA f hf, by omega, by simp at hhi; omega⟩

/-- Two lists of `LieModelSpec` with distinct constant gauge groups are disjoint. -/
theorem disjoint_of_gauge_ne {l₁ l₂ : List LieModelSpec} {G₁ G₂ : ReductiveGroup}
    (h1 : ∀ m ∈ l₁, m.gauge = G₁) (h2 : ∀ m ∈ l₂, m.gauge = G₂) (hne : G₁ ≠ G₂) :
    l₁.Disjoint l₂ :=
  List.disjoint_left.mpr fun m hm1 hm2 => hne ((h1 m hm1).symm.trans (h2 m hm2))

/-- Generic strict Kraft-sum and positive `remainingAlpha` theorem for any nonempty duplicate-free
menu of length `N` whose models all satisfy `minBits ≤ descriptionLength m` with `N * 2^(-minBits) < 1`. -/
theorem kraft_and_remainingAlpha_of_minDescLen {menu : List LieModelSpec}
    (hnd : menu.Nodup) (minBits : ℕ) (hmin : ∀ m ∈ menu, minBits ≤ descriptionLength m)
    (hne : menu ≠ []) (hlt : (menu.length : ℚ) * (2 : ℚ)⁻¹ ^ minBits < 1) :
    (menu.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum < 1 ∧
    0 < remainingAlpha preRegisteredAlpha menu ∧
    remainingAlpha preRegisteredAlpha menu < preRegisteredAlpha ∧
    (∀ ext : List LieModelSpec, ext.Nodup → menu.Disjoint ext →
      (ext.map (modelAlphaShare preRegisteredAlpha)).sum ≤ remainingAlpha preRegisteredAlpha menu ∧
      ((menu ++ ext).map (modelAlphaShare preRegisteredAlpha)).sum ≤ preRegisteredAlpha) := by
  have hsum_le : (menu.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum ≤
      (menu.length : ℚ) * (2 : ℚ)⁻¹ ^ minBits := by
    have hbd : ∀ l : List LieModelSpec, (∀ m ∈ l, minBits ≤ descriptionLength m) →
        (l.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum ≤ (l.length : ℚ) * (2 : ℚ)⁻¹ ^ minBits := by
      intro l hl; induction l with
      | nil => simp
      | cons a as ih =>
        have h1 : (2 : ℚ)⁻¹ ^ descriptionLength a ≤ (2 : ℚ)⁻¹ ^ minBits :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (hl a (by simp))
        have h2 := ih fun m hm => hl m (by simp [hm])
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
    exact hbd menu hmin
  have hsum_pos : 0 < (menu.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum := by
    cases h : menu with
    | nil => exact absurd h hne
    | cons a as =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : (0 : ℚ) < (2 : ℚ)⁻¹ ^ descriptionLength a := by positivity
      have h2 : (0 : ℚ) ≤ (as.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum :=
        List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨m, _, rfl⟩; positivity
      linarith
  have hlt1 : (menu.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum < 1 := lt_of_le_of_lt hsum_le hlt
  refine ⟨hlt1, ?_, ?_, fun ext hndE hdisj =>
    infinite_menu_false_discovery_le_alpha (by norm_num [preRegisteredAlpha]) hnd hndE hdisj⟩
  · unfold remainingAlpha remainingAlphaOf preRegisteredAlpha
    change (1 / 20 : ℚ) * (1 - (menu.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum) > 0; linarith
  · unfold remainingAlpha remainingAlphaOf preRegisteredAlpha
    change (1 / 20 : ℚ) * (1 - (menu.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum) < 1 / 20; linarith

end EverythingIsALie.Foundations.Occam