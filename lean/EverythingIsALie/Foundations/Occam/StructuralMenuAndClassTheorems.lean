/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Occam.OccamMenuContract
import EverythingIsALie.Foundations.Parameters.LeptonNumberSolver
import EverythingIsALie.Foundations.Occam.PrefixFreeKraft
import EverythingIsALie.Gauge.StandardModel.CertifiedReductiveEnumerator
import EverythingIsALie.Gauge.StandardModel.BoundedWeightEnumerator
import EverythingIsALie.Foundations.Parameters.CustodialRhoAndHiggsReps
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import EverythingIsALie.Lie.Anomalies.UniversalCartan3Cocycle
import EverythingIsALie.Lie.Anomalies.UniversalSUNCubicAnomalyBridge
import EverythingIsALie.Lie.Representations.ClassicalRepBridge

/-!
# Structure-First Anomaly-Complete Menu Enumeration, Bit-Bound Test, and Six Infinite-Class Theorems

1. **Structure-First Complete Bounded Menu (`enumerateStructuralMenu`, `structuralBoundedMenu`):**
   enumerates every anomaly-free chiral spectrum over `(G, repPool, [-qMax, qMax], maxFerm)` paired
   with scalar menus (proved complete and duplicate-free); `descriptionLength` is evaluated afterwards
   solely for the Kraft prior and `remainingAlpha`.
2. **Tiny Bit-Bounded Exhaustive Inverter (`enumerateNatBits`, `enumerateIntBits`,
   `enumerateToyU1ModelsByBits`):** exact bit-budget inverter for `eliasGamma`, `intEncoder`, and
   toy `U(1)` models, proved sound/complete and kernel-checked at `maxBits = 20`.
3. **Six Universal Infinite-Class Theorems:** non-EM/matter-free unscorability; exact
   `U(1)_L`-conserving SM extensions without neutrino mass at every order of perturbation theory
   (plus anomaly-free `U(1)_{B-L}` nonperturbative protection); data-driven MDL bit horizons
   (`mdlBitHorizon`); simple-group GUT `[LieAlgebra.IsKilling ℂ]` representation-level `Tr_V(ρ Q) = 0`
   with `SU(5)`/`SO(10)` neutrality (`q_p + q_e = 0`, `q_n = 0`) and free heavy scale `M_X`; and
   non-custodial `SU(2)_L` scalars as continuous free VEV parameters at `v_S = 0`.
-/

open MeasureTheory Set Filter Topology
open EverythingIsALie.Gauge.CertifiedAnomalyEnumerator EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Gauge.BoundedWeightEnumerator EverythingIsALie.Foundations

namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

/-! ## 1. Structure-First Complete Bounded Menu Enumerator -/

/-- All anomaly-free chiral spectra of length `≤ maxFerm` over `(G, repPool, [-qMax, qMax])`. -/
def enumerateAnomalyFreeUpTo (G : ReductiveGroup) (repPool : List (Fin G.simpleFactors.length → HighestWeight)) (qMax maxFerm : ℕ) :
    List (List (ChiralMultiplet G)) :=
  (List.range (maxFerm + 1)).flatMap fun k => enumerateFullReductiveSpectra G repPool k qMax
theorem mem_enumerateAnomalyFreeUpTo_iff (G : ReductiveGroup) (repPool : List (Fin G.simpleFactors.length → HighestWeight))
    (qMax maxFerm : ℕ) (spec : List (ChiralMultiplet G)) :
    spec ∈ enumerateAnomalyFreeUpTo G repPool qMax maxFerm ↔
      spec.length ≤ maxFerm ∧ (∀ f ∈ spec, f.reps ∈ repPool ∧ InChargeBox qMax f.u1Charges) ∧ IsReductiveAnomalyFree G spec := by
  simp only [enumerateAnomalyFreeUpTo, List.mem_flatMap, List.mem_range, mem_enumerateFullReductiveSpectra_iff]
  exact ⟨fun ⟨_, _, _, hm, haf⟩ => ⟨by omega, hm, haf⟩, fun ⟨_, hm, haf⟩ => ⟨spec.length, by omega, rfl, hm, haf⟩⟩
theorem enumerateAnomalyFreeUpTo_nodup (G : ReductiveGroup) {repPool : List (Fin G.simpleFactors.length → HighestWeight)}
    (hrep : repPool.Nodup) (qMax maxFerm : ℕ) : (enumerateAnomalyFreeUpTo G repPool qMax maxFerm).Nodup := by
  rw [enumerateAnomalyFreeUpTo, List.nodup_flatMap]
  refine ⟨fun k _ => enumerateFullReductiveSpectra_nodup G hrep k qMax,
    List.nodup_range.imp fun {_ _} hne => List.disjoint_left.mpr fun spec h₁ h₂ => ?_⟩
  rw [mem_enumerateFullReductiveSpectra_iff] at h₁ h₂; exact hne (h₁.1.symm.trans h₂.1)
/-- Structure-first anomaly-complete Lie model menu over `(G, repPool, qMax, maxFerm, scalarMenus)`. -/
def enumerateStructuralMenu (G : ReductiveGroup) (repPool : List (Fin G.simpleFactors.length → HighestWeight))
    (qMax maxFerm : ℕ) (scalarMenus : List (List (ScalarMultipletSpec G 0))) : List LieModelSpec :=
  (enumerateAnomalyFreeUpTo G repPool qMax maxFerm).flatMap fun spec => scalarMenus.map fun sc => ⟨G, 0, spec, [], sc⟩
/-- **Exact Structural Completeness:** a `numZ2 = 0` model over `G` with fermions in
`(repPool, [-qMax, qMax])` of length `≤ maxFerm` and scalars in `scalarMenus` is in
`enumerateStructuralMenu` iff `IsReductiveAnomalyFree G spec`. -/
theorem mem_enumerateStructuralMenu_iff (G : ReductiveGroup) (repPool : List (Fin G.simpleFactors.length → HighestWeight))
    (qMax maxFerm : ℕ) (scalarMenus : List (List (ScalarMultipletSpec G 0))) (spec : List (ChiralMultiplet G)) (sc : List (ScalarMultipletSpec G 0)) :
    (⟨G, 0, spec, [], sc⟩ : LieModelSpec) ∈ enumerateStructuralMenu G repPool qMax maxFerm scalarMenus ↔
      spec.length ≤ maxFerm ∧ (∀ f ∈ spec, f.reps ∈ repPool ∧ InChargeBox qMax f.u1Charges) ∧ sc ∈ scalarMenus ∧ IsReductiveAnomalyFree G spec := by
  simp only [enumerateStructuralMenu, List.mem_flatMap, List.mem_map, mem_enumerateAnomalyFreeUpTo_iff]
  exact ⟨fun ⟨_, ⟨hle, hm, haf⟩, _, hsc', heq⟩ => by cases heq; exact ⟨hle, hm, hsc', haf⟩, fun ⟨hle, hm, hsc, haf⟩ => ⟨spec, ⟨hle, hm, haf⟩, sc, hsc, rfl⟩⟩
theorem enumerateStructuralMenu_nodup (G : ReductiveGroup) {repPool : List (Fin G.simpleFactors.length → HighestWeight)}
    (hrep : repPool.Nodup) (qMax maxFerm : ℕ) {scalarMenus : List (List (ScalarMultipletSpec G 0))} (hsc : scalarMenus.Nodup) :
    (enumerateStructuralMenu G repPool qMax maxFerm scalarMenus).Nodup := by
  rw [enumerateStructuralMenu, List.nodup_flatMap]
  refine ⟨fun _ _ => hsc.map fun _ _ h => by cases h; rfl,
    (enumerateAnomalyFreeUpTo_nodup G hrep qMax maxFerm).imp fun {_ _} hne => List.disjoint_left.mpr fun _ h₁ h₂ => ?_⟩
  rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩; rcases List.mem_map.mp h₂ with ⟨_, _, hEq⟩; cases hEq; exact hne rfl
def maxDescLen (models : List LieModelSpec) : ℕ := models.foldl (fun acc m => max acc (descriptionLength m)) 0
private lemma le_foldl_max (xs : List LieModelSpec) (init : ℕ) :
    init ≤ xs.foldl (fun acc m => max acc (descriptionLength m)) init ∧
    ∀ m ∈ xs, descriptionLength m ≤ xs.foldl (fun acc m => max acc (descriptionLength m)) init := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, List.mem_cons]; obtain ⟨h1, h2⟩ := ih (max init (descriptionLength a))
    exact ⟨le_trans (le_max_left _ _) h1, fun m hm => hm.elim (fun h => by subst h; exact le_trans (le_max_right _ _) h1) (h2 m)⟩
/-- Package `enumerateStructuralMenu` into a `BoundedLieMenu`, evaluating `descriptionLength`
afterwards solely for the fixed prior `α · 2^(-L(m))` and `remainingAlpha`. -/
def structuralBoundedMenu (G : ReductiveGroup) (repPool : List (Fin G.simpleFactors.length → HighestWeight))
    (hrep : repPool.Nodup) (qMax maxFerm : ℕ) (scalarMenus : List (List (ScalarMultipletSpec G 0))) (hsc : scalarMenus.Nodup) : BoundedLieMenu where
  sizeBound := maxDescLen (enumerateStructuralMenu G repPool qMax maxFerm scalarMenus)
  models := enumerateStructuralMenu G repPool qMax maxFerm scalarMenus
  nodup := enumerateStructuralMenu_nodup G hrep qMax maxFerm hsc
  allWithinBound m hm := (le_foldl_max _ 0).2 m hm
  allAnomalyFree m hm := by
    simp only [enumerateStructuralMenu, List.mem_flatMap, List.mem_map, mem_enumerateAnomalyFreeUpTo_iff] at hm
    rcases hm with ⟨_, ⟨_, _, haf⟩, _, _, rfl⟩; exact haf
def su2Dim3BoundedMenu : BoundedLieMenu :=
  structuralBoundedMenu ⟨[.su 2], 0⟩ (enumerateReductiveWeightsUpToDim ⟨[.su 2], 0⟩ 3) (enumerateReductiveWeightsUpToDim_nodup _ 3) 0 2 [[]] (by simp)
def su3Dim3BoundedMenu : BoundedLieMenu :=
  structuralBoundedMenu ⟨[.su 3], 0⟩ (enumerateReductiveWeightsUpToDim ⟨[.su 3], 0⟩ 3) (enumerateReductiveWeightsUpToDim_nodup _ 3) 0 2 [[]] (by simp)
def u1Q2BoundedMenu : BoundedLieMenu :=
  structuralBoundedMenu ⟨[], 1⟩ (enumerateReductiveWeightsUpToDim ⟨[], 1⟩ 1) (enumerateReductiveWeightsUpToDim_nodup _ 1) 2 2 [[]] (by simp)
/-- Kernel-verified exact model counts (`8`, `5`, `7`) and non-vacuous Kraft remainders for the
complete `SU(2)` (`dim ≤ 3`), `SU(3)` (`dim ≤ 3`), and `U(1)` (`|q| ≤ 2`) structural menus. -/
theorem concrete_structural_menus_verified :
    su2Dim3BoundedMenu.models.length = 8 ∧ su3Dim3BoundedMenu.models.length = 5 ∧ u1Q2BoundedMenu.models.length = 7 ∧
    0 < remainingAlpha preRegisteredAlpha su2Dim3BoundedMenu.models ∧ remainingAlpha preRegisteredAlpha su2Dim3BoundedMenu.models < preRegisteredAlpha ∧
    0 < remainingAlpha preRegisteredAlpha su3Dim3BoundedMenu.models ∧ remainingAlpha preRegisteredAlpha su3Dim3BoundedMenu.models < preRegisteredAlpha ∧
    0 < remainingAlpha preRegisteredAlpha u1Q2BoundedMenu.models ∧ remainingAlpha preRegisteredAlpha u1Q2BoundedMenu.models < preRegisteredAlpha :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 2. Tiny Bit-Bounded Exhaustive Enumerator (Correctness Test Only) -/

/-- Exhaustive bit-budget inverter for `eliasGammaEncoder`. -/
def enumerateNatBits (maxBits : ℕ) : List ℕ := if maxBits = 0 then [] else List.range (2 ^ ((maxBits - 1) / 2 + 1) - 1)
theorem mem_enumerateNatBits_iff (maxBits n : ℕ) : n ∈ enumerateNatBits maxBits ↔ eliasGammaEncoder.descLen n ≤ maxBits := by
  rw [show eliasGammaEncoder.descLen n = 2 * Nat.log2 (n + 1) + 1 from eliasGamma_length n, enumerateNatBits]
  by_cases h0 : maxBits = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte, List.mem_range]
    have hpow : 1 ≤ 2 ^ ((maxBits - 1) / 2 + 1) := Nat.one_le_pow _ 2 (by decide)
    have hlog : Nat.log2 (n + 1) ≤ (maxBits - 1) / 2 ↔ n + 1 < 2 ^ ((maxBits - 1) / 2 + 1) := by
      rw [Nat.log2_eq_log_two]
      exact ⟨fun h => lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) (n + 1)) (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h)),
        fun h => by have : Nat.log 2 (n + 1) < (maxBits - 1) / 2 + 1 := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero n) h; omega⟩
    omega
/-- Exhaustive bit-budget inverter for `intEncoder`. -/
def enumerateIntBits (maxBits : ℕ) : List ℤ :=
  if maxBits = 0 then [] else (enumerateNatBits (maxBits - 1)).map (Nat.cast : ℕ → ℤ) ++ (enumerateNatBits (maxBits - 1)).map fun n : ℕ => -((n + 1 : ℕ) : ℤ)
private lemma intEncoder_descLen_eq (z : ℤ) :
    intEncoder.descLen z = 1 + eliasGammaEncoder.descLen (if z < 0 then z.natAbs - 1 else z.natAbs) := by
  by_cases h : z < 0 <;> simp [intEncoder, PrefixFreeEncoder.comap, PrefixFreeEncoder.descLen, PrefixFreeEncoder.prod, boolEncoder, h] <;> omega
theorem mem_enumerateIntBits_iff (maxBits : ℕ) (z : ℤ) : z ∈ enumerateIntBits maxBits ↔ intEncoder.descLen z ≤ maxBits := by
  rw [intEncoder_descLen_eq, enumerateIntBits]
  by_cases h0 : maxBits = 0
  · subst h0; simp only [↓reduceIte, List.not_mem_nil, false_iff]; omega
  · simp only [h0, ↓reduceIte, List.mem_append, List.mem_map, mem_enumerateNatBits_iff]
    refine ⟨fun h => h.elim (fun ⟨n, _, hEq⟩ => hEq ▸ by simp only [show ¬ ((n : ℤ) < 0) by omega, ↓reduceIte, Int.natAbs_natCast]; omega)
        (fun ⟨n, _, hEq⟩ => hEq ▸ by simp only [show -((n + 1 : ℕ) : ℤ) < 0 by omega, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, Nat.add_sub_cancel]; omega),
      fun hle => if hz : z < 0 then Or.inr ⟨z.natAbs - 1, by simp only [hz, ↓reduceIte] at hle; omega, by omega⟩ else Or.inl ⟨z.natAbs, by simp only [hz, ↓reduceIte] at hle; omega, by omega⟩⟩
def enumerateIntTuplesByBits : ℕ → ℕ → List (List ℤ)
  | 0, _ => [[]]
  | k + 1, rem => (enumerateIntBits rem).flatMap fun z => (enumerateIntTuplesByBits k (rem - intEncoder.descLen z)).map (z :: ·)
theorem mem_enumerateIntTuplesByBits_iff (k rem : ℕ) (qs : List ℤ) :
    qs ∈ enumerateIntTuplesByBits k rem ↔ qs.length = k ∧ (qs.map intEncoder.descLen).sum ≤ rem := by
  induction k generalizing rem qs with
  | zero => simp only [enumerateIntTuplesByBits, List.mem_singleton, List.length_eq_zero_iff]; exact ⟨fun h => ⟨h, by simp [h]⟩, fun ⟨h, _⟩ => h⟩
  | succ k ih =>
    simp only [enumerateIntTuplesByBits, List.mem_flatMap, List.mem_map, mem_enumerateIntBits_iff, ih]
    exact ⟨fun ⟨z, _, t, ⟨htlen, _⟩, hEq⟩ => hEq ▸ ⟨by simp [htlen], by simp; omega⟩,
      fun ⟨hlen, hsum⟩ => by cases qs with | nil => simp at hlen | cons z t => simp only [List.length_cons, Nat.succ.injEq, List.map_cons, List.sum_cons] at hlen hsum; exact ⟨z, by omega, t, ⟨hlen, by omega⟩, rfl⟩⟩

abbrev toyU1Group : ReductiveGroup := ⟨[], 1⟩
def mkToyU1Fermions (qs : List ℤ) : List (ChiralMultiplet toyU1Group) := qs.map fun q => ⟨Fin.elim0, fun _ => q⟩
def mkToyU1Model (qs : List ℤ) : LieModelSpec := ⟨toyU1Group, 0, mkToyU1Fermions qs, [], []⟩
private lemma rawDescriptionLength_mkToyU1Model (qs : List ℤ) :
    rawDescriptionLength (mkToyU1Model qs) = 7 + eliasGammaEncoder.descLen qs.length + (qs.map intEncoder.descLen).sum := by
  change ((reductiveGroupEncoder.prod eliasGammaEncoder).encode (toyU1Group, 0) ++
    ((listEncoder (chiralMultipletEncoder toyU1Group)).encode (mkToyU1Fermions qs) ++
     ((listEncoder (listEncoder boolEncoder)).encode [] ++ (listEncoder (scalarMultipletEncoder toyU1Group 0)).encode []))).length = _
  have h1 : ((reductiveGroupEncoder.prod eliasGammaEncoder).encode (toyU1Group, 0)).length = 5 := by decide
  have h2 : ((listEncoder (listEncoder boolEncoder)).encode []).length = 1 := by decide
  have h3 : ((listEncoder (scalarMultipletEncoder toyU1Group 0)).encode []).length = 1 := by decide
  have h4 : ((listEncoder (chiralMultipletEncoder toyU1Group)).encode (mkToyU1Fermions qs)).length = eliasGammaEncoder.descLen qs.length + (qs.map intEncoder.descLen).sum := by
    change (listEncoder (chiralMultipletEncoder toyU1Group)).descLen _ = _
    rw [listEncoder_descLen, mkToyU1Fermions, List.length_map, List.map_map]; congr 1; apply congrArg List.sum; apply List.map_congr_left
    intro q _; change ((List.ofFn (Fin.elim0 : Fin 0 → HighestWeight)).flatMap highestWeightEncoder.encode ++ (List.ofFn (fun _ : Fin 1 => q)).flatMap intEncoder.encode).length = (intEncoder.encode q).length; simp
  simp only [List.length_append, h1, h2, h3, h4]; omega
private lemma two_mul_length_le_intSum (qs : List ℤ) : 2 * qs.length ≤ (qs.map intEncoder.descLen).sum := by
  induction qs with | nil => simp | cons z t ih =>
    have hz : 2 ≤ intEncoder.descLen z := by rw [intEncoder_descLen_eq]; have := eliasGamma_length (if z < 0 then z.natAbs - 1 else z.natAbs); change 2 ≤ 1 + (eliasGamma _).length; omega
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
/-- Bit-bounded exhaustive enumerator for toy `U(1)` models (`G = ⟨[], 1⟩`, `numZ2 = 0`, `fermionZ2 = []`, `scalars = []`). -/
def enumerateToyU1ModelsByBits (maxBits : ℕ) : List LieModelSpec :=
  if maxBits < 7 then []
  else let rem := maxBits - 7
       (List.range (rem / 2 + 1)).flatMap fun k =>
         let lenBits := eliasGammaEncoder.descLen k
         if lenBits ≤ rem then (enumerateIntTuplesByBits k (rem - lenBits)).filterMap fun qs =>
           if decide (IsReductiveAnomalyFree toyU1Group (mkToyU1Fermions qs)) then some (mkToyU1Model qs) else none else []
/-- **Exact Bit-Length Completeness of `enumerateToyU1ModelsByBits` (under `rawDescriptionLength`).** -/
theorem mem_enumerateToyU1ModelsByBits_iff (maxBits : ℕ) (m : LieModelSpec) :
    m ∈ enumerateToyU1ModelsByBits maxBits ↔
      m.gauge = toyU1Group ∧ m.numZ2 = 0 ∧ m.fermionZ2 = [] ∧ m.scalars = [] ∧ rawDescriptionLength m ≤ maxBits ∧ IsReductiveAnomalyFree m.gauge m.fermions := by
  unfold enumerateToyU1ModelsByBits; constructor
  · intro hm; split_ifs at hm with hlt
    · simp at hm
    · simp only [List.mem_flatMap, List.mem_range] at hm; rcases hm with ⟨k, _, hk⟩; split_ifs at hk with hlen
      · simp only [List.mem_filterMap] at hk; rcases hk with ⟨qs, hqs, hsome⟩
        rw [mem_enumerateIntTuplesByBits_iff] at hqs; split_ifs at hsome with haf; cases hsome
        exact ⟨rfl, rfl, rfl, rfl, by rw [rawDescriptionLength_mkToyU1Model, hqs.1]; omega, decide_eq_true_eq.mp haf⟩
      · simp at hk
  · rintro ⟨hg, hz, hfz, hsc, hbits, haf⟩; cases m with | mk g z fs fz sc =>
      dsimp at hg hz hfz hsc hbits haf; subst hg; subst hz; subst hfz; subst hsc
      let qs : List ℤ := fs.map fun f => f.u1Charges 0
      have hfs : fs = mkToyU1Fermions qs := by
        simp only [mkToyU1Fermions, qs, List.map_map]; symm
        exact List.map_id'' (fun f : ChiralMultiplet toyU1Group => ChiralMultiplet.ext (funext fun i => i.elim0) (funext fun i => by fin_cases i; rfl)) _
      have hm_eq : (⟨toyU1Group, 0, fs, [], []⟩ : LieModelSpec) = mkToyU1Model qs := by simp only [mkToyU1Model, ← hfs]
      rw [hm_eq, rawDescriptionLength_mkToyU1Model] at hbits
      have h7 : ¬ (maxBits < 7) := (by omega); have hk_le : qs.length ≤ (maxBits - 7) / 2 := (by have := two_mul_length_le_intSum qs; omega)
      have hlen_le : eliasGammaEncoder.descLen qs.length ≤ maxBits - 7 := (by omega)
      simp only [h7, ↓reduceIte, List.mem_flatMap, List.mem_range]; refine ⟨qs.length, by omega, ?_⟩
      simp only [hlen_le, ↓reduceIte, List.mem_filterMap]
      exact ⟨qs, (mem_enumerateIntTuplesByBits_iff _ _ _).mpr ⟨rfl, by omega⟩, by simp [show IsReductiveAnomalyFree toyU1Group (mkToyU1Fermions qs) from hfs ▸ haf, hm_eq]⟩
/-- Toy enumerator correctness test only (`SU(2)` needs 27 bits, `SO(10)` 60, SM 124 under the
unified prior): verifies `enumerateToyU1ModelsByBits 20` recovers all 17 anomaly-free toy `U(1)`
models within 20 raw bits. -/
theorem toy_bit_bound_correctness_test_20 :
    (enumerateToyU1ModelsByBits 20).length = 17 ∧ mkToyU1Model [] ∈ enumerateToyU1ModelsByBits 20 ∧
    mkToyU1Model [1, -1] ∈ enumerateToyU1ModelsByBits 20 ∧ mkToyU1Model [3, -3] ∈ enumerateToyU1ModelsByBits 20 ∧
    descriptionLength su2VectorlikeModel = 27 ∧ descriptionLength so10SpinorModel = 60 ∧ descriptionLength sm1GenModel = 124 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   toyConsistentLieMenu_descriptionLengths.2.2.2.2.1, toyConsistentLieMenu_descriptionLengths.2.2.2.1, toyConsistentLieMenu_descriptionLengths.1⟩

/-! ## 3. Six Universal Infinite-Class Theorems -/

/-! ### Class Theorem 1: Non-EM or Matter-Free Models Cannot Be Scored on Neutrality -/
def IsUnifyingSimpleGroup (G : ReductiveGroup) : Prop := G.simpleFactors = [.su 5] ∨ G.simpleFactors = [.so 10] ∨ G.simpleFactors = [.e6]
def HasElectromagneticStructure (G : ReductiveGroup) : Prop := 0 < G.numU1 ∨ IsUnifyingSimpleGroup G
def LacksEMOrMatter (m : LieModelSpec) : Prop := ¬ HasElectromagneticStructure m.gauge ∨ m.fermions = []
def CanScoreNeutrality (m : LieModelSpec) : Prop := HasElectromagneticStructure m.gauge ∧ m.fermions ≠ []
/-- **Class Theorem 1:** EVERY `m` satisfying `LacksEMOrMatter m` lacks electromagnetism or matter,
so any neutrality-gated translator returns `.cannotScore` and fails both Stage 1 and Stage 2. -/
theorem class_nonEM_incomplete_cannotScore (m : LieModelSpec) (h : LacksEMOrMatter m) :
    ¬ CanScoreNeutrality m ∧ ∀ (tr : LieModelSpec → TranslatorVerdict) (α : ℚ) (cut : ℕ → ℚ),
      (∀ x, ¬ CanScoreNeutrality x → ∃ r, tr x = .cannotScore r) →
      passesUniformFitGate cut (tr m) = false ∧ beatsBaselineByMDL α cut m (tr m) = false := by
  have hnot : ¬ CanScoreNeutrality m := fun ⟨hEM, hF⟩ => h.elim (fun h1 => h1 hEM) hF
  exact ⟨hnot, fun tr α cut hgate => by rcases hgate m hnot with ⟨r, hr⟩; simp [hr, passesUniformFitGate, beatsBaselineByMDL]⟩
theorem class_nonEM_witnesses :
    (∀ n : ℕ, LacksEMOrMatter ⟨⟨[.su (n + 2)], 0⟩, 0, [], [], []⟩ ∧ IsReductiveAnomalyFree ⟨[.su (n + 2)], 0⟩ []) ∧
    CanScoreNeutrality sm1GenModel ∧ CanScoreNeutrality su5MinimalModel ∧ CanScoreNeutrality so10SpinorModel :=
  ⟨fun _ => ⟨Or.inr rfl, ⟨fun _ => by simp [nonAbelianCubicSum], fun _ a => a.elim0, fun a => a.elim0,
    fun a => a.elim0, fun _ _ => by simp [wittenGlobalCount, isEvenInt]⟩⟩,
   ⟨Or.inl (by decide), by decide⟩, ⟨Or.inr (Or.inl rfl), by decide⟩, ⟨Or.inr (Or.inr (Or.inl rfl)), by decide⟩⟩

/-! ### Class Theorem 2: Exact `U(1)_L`-Conserving SM Extensions Have No Neutrino Mass at Every Order of Perturbation Theory -/
abbrev IsSMLeptonDoublet (f : ChiralMultiplet smGroup) : Prop := repDim (.su 3) (f.reps 0) = 1 ∧ repDim (.su 2) (f.reps 1) = 2 ∧ f.u1Charges 0 = -3
abbrev IsSMRightHandedElectron (f : ChiralMultiplet smGroup) : Prop := repDim (.su 3) (f.reps 0) = 1 ∧ repDim (.su 2) (f.reps 1) = 1 ∧ f.u1Charges 0 = 6
abbrev IsSMQuarkMultiplet (f : ChiralMultiplet smGroup) : Prop := repDim (.su 3) (f.reps 0) = 3
abbrev IsSMHiggsDoublet {z : ℕ} (s : ScalarMultipletSpec smGroup z) : Prop := s.isReal = false ∧ repDim (.su 3) (s.reps 0) = 1 ∧ repDim (.su 2) (s.reps 1) = 2 ∧ s.u1Charges 0 = 3
abbrev IsDiracNuPartner (f : ChiralMultiplet smGroup) : Prop := repDim (.su 3) (f.reps 0) = 1 ∧ f.u1Charges 0 = 0 ∧ (repDim (.su 2) (f.reps 1) = 1 ∨ repDim (.su 2) (f.reps 1) = 3)
abbrev IsDileptonScalar {z : ℕ} (s : ScalarMultipletSpec smGroup z) : Prop :=
  repDim (.su 3) (s.reps 0) = 1 ∧ ((repDim (.su 2) (s.reps 1) = 3 ∧ |s.u1Charges 0| = 6) ∨ (repDim (.su 2) (s.reps 1) = 1 ∧ (|s.u1Charges 0| = 6 ∨ |s.u1Charges 0| = 12)))
/-- SM-gauge class with exact global `U(1)_L` on all renormalizable operators (`L(l) = +1`,
`L(e^c) = -1`, `L(quarks) = L(H) = 0`), no `ν_R = (1,1,0)`, no Type-III `Σ = (1,3,0)`, and no
Type-II / Zee / Zee-Babu dilepton scalar (forbids neutrino mass at every order of perturbation theory). -/
def HasNoPerturbativeNuMassMechanism (m : LieModelSpec) : Prop :=
  ∃ (hg : m.gauge = smGroup) (qF qS : ℕ → ℤ), RenormOpsPreserveU1L m qF qS ∧
    (∀ (i : ℕ) (f : ChiralMultiplet smGroup), (hg ▸ m.fermions)[i]? = some f →
      (IsSMLeptonDoublet f → qF i = 1) ∧ (IsSMRightHandedElectron f → qF i = -1) ∧ (IsSMQuarkMultiplet f → qF i = 0) ∧ ¬ IsDiracNuPartner f) ∧
    (∀ (j : ℕ) (s : ScalarMultipletSpec smGroup m.numZ2), (hg ▸ m.scalars)[j]? = some s → (IsSMHiggsDoublet s → qS j = 0) ∧ ¬ IsDileptonScalar s)
theorem perturbative_u1_conservation (extCharges internals : List ℤ) (verts : List (List ℤ))
    (hverts : ∀ v ∈ verts, v.sum = 0) (hbal : extCharges.sum + (internals.map fun q => q + (-q)).sum = (verts.map List.sum).sum) : extCharges.sum = 0 := by
  have hint : (internals.map fun q => q + (-q)).sum = 0 := by induction internals with | nil => rfl | cons _ _ _ => simp
  have hv : ∀ vs : List (List ℤ), (∀ v ∈ vs, v.sum = 0) → (vs.map List.sum).sum = 0 := fun vs => by
    induction vs with | nil => intro _; rfl | cons v vs ih => intro h; simp [h v (by simp), ih fun u hu => h u (by simp [hu])]
  have := hv verts hverts; omega
/-- **Class Theorem 2 (Perturbative Scope & Nonperturbative `B − L` Remark):** for EVERY model `m`
in `HasNoPerturbativeNuMassMechanism`, no renormalizable Dirac Yukawa `L H X` exists, no Type-II or
Zee/Zee-Babu dilepton scalar exists, and no Majorana operator `L_i L_j H^{2k}` (`ΔL = 2 ≠ 0`) can
arise **at every order of perturbation theory** (tree level or any loop order).
*Nonperturbative `B − L` remark:* Pure `U(1)_L` has nonzero `SU(2)_L² U(1)_L` mixed anomaly
(`= 1 ≠ 0`) and is broken nonperturbatively by `SU(2)_L` instantons/sphalerons (which violate
`B + L` while conserving `B − L`). By contrast, `U(1)_{B-L}` is free of both `SU(3)_c² U(1)_{B-L}`
and `SU(2)_L² U(1)_{B-L}` anomalies (`sm_BmL_nonabelian_anomaly_free`), and `L L H H` carries
`Δ(B − L) = -2 ≠ 0`, so the no-Majorana-mass conclusion survives nonperturbatively under
anomaly-free `U(1)_{B-L}`. -/
theorem class_u1L_conserving_no_nu_mass_any_perturbative_order (m : LieModelSpec) (h : HasNoPerturbativeNuMassMechanism m) :
    ∃ (hg : m.gauge = smGroup) (qF qS : ℕ → ℤ),
      RenormOpsPreserveU1L m qF qS ∧ (∀ f ∈ hg ▸ m.fermions, ¬ IsDiracNuPartner f) ∧ (∀ s ∈ hg ▸ m.scalars, ¬ IsDileptonScalar s) ∧
      (∀ (i₁ i₂ hIdx k : ℕ) (l₁ l₂ : ChiralMultiplet smGroup) (H : ScalarMultipletSpec smGroup m.numZ2),
        (hg ▸ m.fermions)[i₁]? = some l₁ → IsSMLeptonDoublet l₁ → (hg ▸ m.fermions)[i₂]? = some l₂ → IsSMLeptonDoublet l₂ →
        (hg ▸ m.scalars)[hIdx]? = some H → IsSMHiggsDoublet H →
        ∀ (internals : List ℤ) (verts : List (List ℤ)), (∀ v ∈ verts, v.sum = 0) →
          ([qF i₁, qF i₂] ++ List.replicate (2 * k) (qS hIdx)).sum + (internals.map fun q => q + (-q)).sum ≠ (verts.map List.sum).sum) := by
  rcases h with ⟨hg, qF, qS, hpres, hferm, hscal⟩
  refine ⟨hg, qF, qS, hpres, fun f hf => ?_, fun s hs => ?_, fun i₁ i₂ hIdx k l₁ l₂ H hl₁ hL1 hl₂ hL2 hH hHig internals verts hverts hbal => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf; exact (hferm i _ (List.getElem?_eq_getElem hi)).2.2.2
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs; exact (hscal j _ (List.getElem?_eq_getElem hj)).2
  · have hsum := perturbative_u1_conservation _ internals verts hverts hbal
    simp [(hferm i₁ l₁ hl₁).1 hL1, (hferm i₂ l₂ hl₂).1 hL2, (hscal hIdx H hH).1 hHig] at hsum
/-- SM 1-generation chiral spectrum `(Q, u^c, d^c, L, e^c)` with `(6Y, 3(B-L), L)` charges. -/
abbrev smGlobalU1Group : ReductiveGroup := ⟨[.su 3, .su 2], 3⟩
def sm1GenGlobalU1Spec : List (ChiralMultiplet smGlobalU1Group) :=
  [⟨![hwSUFund, hwSUFund], ![1, 1, 0]⟩, ⟨![hwSUAntifund 3, hwTrivial], ![-4, -1, 0]⟩,
   ⟨![hwSUAntifund 3, hwTrivial], ![2, -1, 0]⟩, ⟨![hwTrivial, hwSUFund], ![-3, -3, 1]⟩, ⟨![hwTrivial, hwTrivial], ![6, 3, -1]⟩]
/-- **Nonperturbative `B − L` vs `L` Companion Theorem:** on `(Q, u^c, d^c, L, e^c)` with
`3(B − L) = (1, -1, -1, -3, 3)` and `L = (0, 0, 0, 1, -1)`: `SU(3)_c² U(1)_{B-L} = 0`,
`SU(2)_L² U(1)_{B-L} = 0`, pure `U(1)_L` has nonzero `SU(2)_L² U(1)_L = 1 ≠ 0` (broken by `SU(2)_L`
instantons), and the Majorana operator `L L H H` has `Δ(B − L) = -2 ≠ 0`. -/
theorem sm_BmL_nonabelian_anomaly_free :
    mixedNonAbelianU1Sum smGlobalU1Group sm1GenGlobalU1Spec 0 1 = 0 ∧ mixedNonAbelianU1Sum smGlobalU1Group sm1GenGlobalU1Spec 1 1 = 0 ∧
    mixedNonAbelianU1Sum smGlobalU1Group sm1GenGlobalU1Spec 1 2 = 1 ∧ mixedNonAbelianU1Sum smGlobalU1Group sm1GenGlobalU1Spec 1 2 ≠ 0 ∧
    (∀ k : ℕ, ([(-1 : ℚ), -1] ++ List.replicate (2 * k) (0 : ℚ)).sum = -2 ∧ ([(-1 : ℚ), -1] ++ List.replicate (2 * k) (0 : ℚ)).sum ≠ 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun k => by simp; norm_num⟩
theorem sm1GenModel_satisfies_noNuMassClass :
    HasNoPerturbativeNuMassMechanism sm1GenModel ∧ ¬ HasNoPerturbativeNuMassMechanism sm1GenNuRModel := by
  constructor
  · refine ⟨rfl, fun i => if i = 3 then 1 else if i = 4 then -1 else 0, fun _ => 0,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_, ?_⟩
    · intro i f hf; match i, hf with | 0, rfl | 1, rfl | 2, rfl | 3, rfl | 4, rfl => exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · intro j s hs; match j, hs with | 0, rfl => exact ⟨fun _ => rfl, by decide +kernel⟩
  · rintro ⟨hg, _, _, _, hferm, _⟩; have : hg = rfl := Subsingleton.elim _ _; subst this
    exact (hferm 5 ⟨![hwTrivial, hwTrivial], ![0]⟩ rfl).2.2.2 ⟨by decide +kernel, rfl, Or.inl (by decide +kernel)⟩

/-! ### Data-Driven MDL Bit Horizon (`mdlBitHorizon`) and Class Theorems 3 & 4 -/
/-- Exact data-driven MDL bit horizon: largest `L : ℕ` with `p_data < α · 2^(-L)` (`0 < p_data < α`). -/
def mdlBitHorizon (α p_data : ℚ) : ℕ := Nat.log2 (⌈α / p_data⌉₊ - 1)
theorem lt_alpha_mul_inv_two_pow_iff {α p_data : ℚ} (_hα : 0 < α) (hp : 0 < p_data) (hlt : p_data < α) (L : ℕ) :
    p_data < α * (2 : ℚ)⁻¹ ^ L ↔ L ≤ mdlBitHorizon α p_data := by
  have hceil : 2 ≤ ⌈α / p_data⌉₊ := by have : 1 < ⌈α / p_data⌉₊ := Nat.lt_ceil.mpr (by simpa using (one_lt_div hp).mpr hlt); omega
  have hstep1 : p_data < α * (2 : ℚ)⁻¹ ^ L ↔ ((2 ^ L : ℕ) : ℚ) < α / p_data := by
    rw [lt_div_iff₀ hp, inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ L)]; push_cast; rw [mul_comm]
  rw [hstep1, ← Nat.lt_ceil, show 2 ^ L < ⌈α / p_data⌉₊ ↔ 2 ^ L ≤ ⌈α / p_data⌉₊ - 1 by omega,
    mdlBitHorizon, Nat.log2_eq_log_two, Nat.le_log_iff_pow_le (by decide) (by omega)]
/-- **Master Data-Limit Horizon Theorem:** `p_data < modelAlphaShare α m ↔ L(m) ≤ mdlBitHorizon α p_data`. -/
theorem mdl_bit_horizon_iff {α p_data : ℚ} (hα : 0 < α) (hp : 0 < p_data) (hlt : p_data < α) (m : LieModelSpec) :
    p_data < modelAlphaShare α m ↔ descriptionLength m ≤ mdlBitHorizon α p_data := lt_alpha_mul_inv_two_pow_iff hα hp hlt (descriptionLength m)
theorem mdlBitHorizon_eq_of_bounds {α p_data : ℚ} (hα : 0 < α) (hp : 0 < p_data) (hlt : p_data < α)
    {H : ℕ} (hlo : p_data < α * (2 : ℚ)⁻¹ ^ H) (hhi : α * (2 : ℚ)⁻¹ ^ (H + 1) ≤ p_data) : mdlBitHorizon α p_data = H := by
  have h1 := (lt_alpha_mul_inv_two_pow_iff hα hp hlt H).mp hlo
  have h2 : ¬ (H + 1 ≤ mdlBitHorizon α p_data) := fun h => not_lt_of_ge hhi ((lt_alpha_mul_inv_two_pow_iff hα hp hlt (H + 1)).mpr h)
  omega
/-- **Horizon Monotonicity:** tighter data (`p₁ ≤ p₂`) monotonically raises `mdlBitHorizon`. -/
theorem mdlBitHorizon_anti_chanceFit {α p₁ p₂ : ℚ} (hα : 0 < α) (hp₁ : 0 < p₁) (hle : p₁ ≤ p₂) (hlt₂ : p₂ < α) :
    mdlBitHorizon α p₂ ≤ mdlBitHorizon α p₁ :=
  (lt_alpha_mul_inv_two_pow_iff hα hp₁ (lt_of_le_of_lt hle hlt₂) _).mp (lt_of_le_of_lt hle ((lt_alpha_mul_inv_two_pow_iff hα (lt_of_lt_of_le hp₁ hle) hlt₂ _).mpr le_rfl))
theorem mdlBitHorizon_add_reading {α p_data p_new : ℚ} (hα : 0 < α) (hp : 0 < p_data) (hlt : p_data < α) (hnew0 : 0 < p_new) (hnew1 : p_new < 1) :
    mdlBitHorizon α p_data ≤ mdlBitHorizon α (p_data * p_new) ∧ (p_new ≤ 1 / 2 → mdlBitHorizon α p_data + 1 ≤ mdlBitHorizon α (p_data * p_new)) := by
  have hprod_pos : 0 < p_data * p_new := mul_pos hp hnew0; have hprod_le : p_data * p_new ≤ p_data := by nlinarith
  refine ⟨mdlBitHorizon_anti_chanceFit hα hprod_pos hprod_le hlt, fun hhalf => ?_⟩
  have hH := (lt_alpha_mul_inv_two_pow_iff hα hp hlt _).mpr le_rfl
  refine (lt_alpha_mul_inv_two_pow_iff hα hprod_pos (lt_of_le_of_lt hprod_le hlt) _).mp ?_
  calc p_data * p_new ≤ p_data * (1 / 2) := mul_le_mul_of_nonneg_left hhalf hp.le
    _ < α * (2 : ℚ)⁻¹ ^ mdlBitHorizon α p_data * (1 / 2) := by linarith
    _ = α * (2 : ℚ)⁻¹ ^ (mdlBitHorizon α p_data + 1) := by rw [pow_succ]; ring
theorem not_beatsBaselineByMDL_of_gt_horizon {α p_data : ℚ} (hα : 0 < α) (hp : 0 < p_data) (hlt : p_data < α)
    (cut : ℕ → ℚ) (m : LieModelSpec) (v : TranslatorVerdict) (hcf : p_data ≤ v.chanceFit) (hgt : mdlBitHorizon α p_data < descriptionLength m) :
    beatsBaselineByMDL α cut m v = false := by
  cases v with | cannotScore _ => rfl | scored _ _ _ _ _ b =>
    simp only [TranslatorVerdict.chanceFit] at hcf
    simp [beatsBaselineByMDL, show ¬ (b < modelAlphaShare α m) from fun h => not_le_of_gt hgt ((mdl_bit_horizon_iff hα hp hlt m).mp (lt_of_le_of_lt hcf h))]

def IsUnbrokenBmLDiracSMExtension (m : LieModelSpec) : Prop :=
  ∃ (hsm : m.gauge.simpleFactors = [.su 3, .su 2]) (hu1 : 0 < m.gauge.numU1) (qF qS : ℕ → ℤ),
    RenormOpsPreserveU1L m qF qS ∧ ∃ (i : ℕ) (f : ChiralMultiplet m.gauge), m.fermions[i]? = some f ∧
      repDim (.su 3) (f.reps ⟨0, by rw [hsm]; decide⟩) = 1 ∧ repDim (.su 2) (f.reps ⟨1, by rw [hsm]; decide⟩) = 1 ∧ f.u1Charges ⟨0, hu1⟩ = 0 ∧ qF i = 3
def sm1GenBmLDiracWitness : LieModelSpec :=
  ⟨⟨[.su 3, .su 2], 2⟩, 0,
   [⟨![hwSUFund, hwSUFund], ![1, 1]⟩, ⟨![hwSUAntifund 3, hwTrivial], ![-4, -1]⟩, ⟨![hwSUAntifund 3, hwTrivial], ![2, -1]⟩,
    ⟨![hwTrivial, hwSUFund], ![-3, -3]⟩, ⟨![hwTrivial, hwTrivial], ![6, 3]⟩, ⟨![hwTrivial, hwTrivial], ![0, 3]⟩],
   [], [⟨false, ![hwTrivial, hwSUFund], ![3, 0], Fin.elim0⟩]⟩
/-- **Class Theorem 3 (Unbroken `B-L` Dirac MDL Horizons inside `[-1, 1]³`):** at `α = 1/20` on
prior box `[-1, 1]³` (volume `8`, charges in `SU(2)_L` isospin / W-charge units), the 1-dial
laboratory `rawDirect` upper bound `p_dir = 2 · σ_pe · σ_ν = 2 · (11/10²²) · (15/10¹³) = 33 / 10³⁴`
(safe bound on exact `√3.84 · σ_pe · σ_ν ≈ 3.23 × 10⁻³³`) gives horizon `103` bits (`L ≥ 104` fails
Stage 2), and adding `modelInferred` Awramik 2-loop `M_W` (`× 27/50000`, `+11` bits) gives horizon
`114` bits (`L ≥ 115` fails; astrophysical `4 × 10⁻¹⁷` sensitivity note would add `+15` bits). -/
theorem class_dirac_BmL_mdl_horizon :
    let p_dir : ℚ := 2 * (11 / 10 ^ 22) * (15 / 10 ^ 13); let p_comb : ℚ := p_dir * (27 / 50000)
    mdlBitHorizon preRegisteredAlpha p_dir = 103 ∧ mdlBitHorizon preRegisteredAlpha p_comb = 114 ∧
    (∀ m v cut, IsUnbrokenBmLDiracSMExtension m → p_dir ≤ v.chanceFit → 104 ≤ descriptionLength m → beatsBaselineByMDL preRegisteredAlpha cut m v = false) ∧
    (∀ m v cut, IsUnbrokenBmLDiracSMExtension m → p_comb ≤ v.chanceFit → 115 ≤ descriptionLength m → beatsBaselineByMDL preRegisteredAlpha cut m v = false) ∧
    IsUnbrokenBmLDiracSMExtension sm1GenBmLDiracWitness ∧ IsReductiveAnomalyFree sm1GenBmLDiracWitness.gauge sm1GenBmLDiracWitness.fermions ∧
    115 ≤ descriptionLength sm1GenBmLDiracWitness := by
  intro p_dir p_comb
  have h103 : mdlBitHorizon preRegisteredAlpha p_dir = 103 := mdlBitHorizon_eq_of_bounds (by norm_num [preRegisteredAlpha]) (by norm_num [p_dir]) (by norm_num [preRegisteredAlpha, p_dir]) (by norm_num [preRegisteredAlpha, p_dir]) (by norm_num [preRegisteredAlpha, p_dir])
  have h114 : mdlBitHorizon preRegisteredAlpha p_comb = 114 := mdlBitHorizon_eq_of_bounds (by norm_num [preRegisteredAlpha]) (by norm_num [p_comb]) (by norm_num [preRegisteredAlpha, p_comb]) (by norm_num [preRegisteredAlpha, p_comb]) (by norm_num [preRegisteredAlpha, p_comb])
  refine ⟨h103, h114,
    fun m v cut _ hcf hL => not_beatsBaselineByMDL_of_gt_horizon (by norm_num [preRegisteredAlpha]) (by norm_num [p_dir]) (by norm_num [preRegisteredAlpha, p_dir]) cut m v hcf (by omega),
    fun m v cut _ hcf hL => not_beatsBaselineByMDL_of_gt_horizon (by norm_num [preRegisteredAlpha]) (by norm_num [p_comb]) (by norm_num [preRegisteredAlpha, p_comb]) cut m v hcf (by omega),
    ⟨rfl, by decide, fun i => if i = 0 then 1 else if i = 1 ∨ i = 2 then -1 else if i = 3 then -3 else 3, fun _ => 0,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨5, ⟨![hwTrivial, hwTrivial], ![0, 3]⟩, rfl, by decide +kernel, by decide +kernel, rfl, rfl⟩⟩, by decide +kernel, by decide +kernel⟩
/-- **Class Theorem 4 (Zero-Dial Charge-Quantizing Data Horizons inside `[-1, 1]³`):** at `α = 1/20`
on prior box `[-1, 1]³` (volume `8`), the 0-dial laboratory `rawDirect` circumscribing `√5.99`-box
bound `p_direct = (599/100) · (11/10²²) · (11/10²²) · (15/10¹³) = 1087185 / 10⁵⁹ ≈ 1.087 × 10⁻⁵³`
(safer upper bound on exact ellipse `(π·5.99/4)·σ_n·σ_pe·σ_ν ≈ 8.54 × 10⁻⁵⁴`, `172` bits) sets
headline horizon `171` bits (`L ≥ 172` fails Stage 2); adding `modelInferred` Awramik `M_W`
(`× 27/50000`) raises it by `+11` bits to `182` bits (`L ≥ 183` fails; stellar-cooling `4 × 10⁻¹⁷`
sensitivity note would add `log₂(37,500) ≈ 15.19`, i.e. `+15` bits). -/
theorem class_zero_dial_neutrality_data_horizons :
    let p_direct : ℚ := (599 / 100) * (11 / 10 ^ 22) * (11 / 10 ^ 22) * (15 / 10 ^ 13)
    let p_comb : ℚ := p_direct * (27 / 50000)
    mdlBitHorizon preRegisteredAlpha p_direct = 171 ∧ mdlBitHorizon preRegisteredAlpha p_comb = 182 ∧
    mdlBitHorizon preRegisteredAlpha p_comb = mdlBitHorizon preRegisteredAlpha p_direct + 11 ∧
    (∀ m v cut, p_direct ≤ v.chanceFit → 172 ≤ descriptionLength m → beatsBaselineByMDL preRegisteredAlpha cut m v = false) ∧
    (∀ m v cut, p_comb ≤ v.chanceFit → 183 ≤ descriptionLength m → beatsBaselineByMDL preRegisteredAlpha cut m v = false) ∧
    (∀ p_new : ℚ, 0 < p_new → p_new < 1 → mdlBitHorizon preRegisteredAlpha p_comb ≤ mdlBitHorizon preRegisteredAlpha (p_comb * p_new)) := by
  intro p_direct p_comb
  have h171 : mdlBitHorizon preRegisteredAlpha p_direct = 171 := mdlBitHorizon_eq_of_bounds (by norm_num [preRegisteredAlpha]) (by norm_num [p_direct]) (by norm_num [preRegisteredAlpha, p_direct]) (by norm_num [preRegisteredAlpha, p_direct]) (by norm_num [preRegisteredAlpha, p_direct])
  have h182 : mdlBitHorizon preRegisteredAlpha p_comb = 182 := mdlBitHorizon_eq_of_bounds (by norm_num [preRegisteredAlpha]) (by norm_num [p_comb]) (by norm_num [preRegisteredAlpha, p_comb]) (by norm_num [preRegisteredAlpha, p_comb]) (by norm_num [preRegisteredAlpha, p_comb])
  exact ⟨h171, h182, by omega,
    fun m v cut hcf hL => not_beatsBaselineByMDL_of_gt_horizon (by norm_num [preRegisteredAlpha]) (by norm_num [p_direct]) (by norm_num [preRegisteredAlpha, p_direct]) cut m v hcf (by omega),
    fun m v cut hcf hL => not_beatsBaselineByMDL_of_gt_horizon (by norm_num [preRegisteredAlpha]) (by norm_num [p_comb]) (by norm_num [preRegisteredAlpha, p_comb]) cut m v hcf (by omega),
    fun p_new h0 h1 => (mdlBitHorizon_add_reading (by norm_num [preRegisteredAlpha]) (by norm_num [p_comb]) (by norm_num [preRegisteredAlpha, p_comb]) h0 h1).1⟩

/-! ### Class Theorem 5: Simple-Group GUT Representation-Level `Tr_V(ρ Q) = 0`, Neutrality, and Free `M_X` -/
section SimpleGUTTraceZero
open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.Lie.ClassicalRepBridge EverythingIsALie.Lie.UniversalSUNCubicAnomalyBridge
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Universal Perfect-Lie-Algebra Trace-Zero Theorem:** if `[L, L] = L`, then every
representation `ρ : L →ₗ⁅K⁆ Module.End K V` has `LinearMap.trace K V (ρ X) = 0` for all `X ∈ L`. -/
theorem trace_eq_zero_of_isPerfect_lie_rep {K L V : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] (hPerf : ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤) (ρ : L →ₗ⁅K⁆ Module.End K V) (X : L) :
    LinearMap.trace K V (ρ X) = 0 := by
  let I : LieIdeal K L :=
    { carrier := {x | LinearMap.trace K V (ρ x) = 0}, zero_mem' := by simp
      add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb, add_zero]
      smul_mem' := fun c _ hx => by simp only [Set.mem_ofPred_eq, map_smul] at hx ⊢; rw [hx, smul_zero]
      lie_mem := fun {x y} _ => by simp only [Set.mem_ofPred_eq, LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, LinearMap.trace_mul_comm, sub_self] }
  exact (show (⊤ : LieIdeal K L) ≤ I by
    rw [← hPerf, LieSubmodule.lie_le_iff]; intro x _ y _
    simp only [I, LieSubmodule.mem_mk_iff, Set.mem_ofPred_eq, LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, LinearMap.trace_mul_comm, sub_self]) trivial
/-- **Universal Semisimple (`[LieAlgebra.IsKilling K L]`) Representation Trace-Zero Theorem:**
for every finite-dimensional `[LieAlgebra.IsKilling K L]` over a characteristic-zero field `K` and
every representation `ρ : L →ₗ⁅K⁆ Module.End K V`, every generator `X ∈ L` has `Tr_V(ρ X) = 0`. -/
theorem trace_eq_zero_of_isKilling_rep {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L] [AddCommGroup V] [Module K V] (ρ : L →ₗ⁅K⁆ Module.End K V) (X : L) :
    LinearMap.trace K V (ρ X) = 0 :=
  trace_eq_zero_of_isPerfect_lie_rep (by simpa [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero] using isKilling_derivedSeries_one_eq_top (K := K) (L := L)) ρ X
/-- Every complex orthogonal Lie algebra `so(n, ℂ)` (`n ≥ 3`) satisfies Mathlib's `LieAlgebra.IsKilling ℂ`. -/
theorem soLie_isKilling (n : ℕ) (hn : 3 ≤ n) : LieAlgebra.IsKilling ℂ (soLie n ℂ) := by
  constructor; ext A; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hA => ?_, fun h0 B => by rw [h0, map_zero]⟩
  let Astar : soLie n ℂ := ⟨A.valᴴ, (LieAlgebra.Orthogonal.mem_so (Fin n) ℂ A.valᴴ).mpr <| by
    ext i j; have hT := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j i) (soLie_transpose_eq A)
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.neg_apply] at hT ⊢; rw [hT, star_neg]⟩
  have htr0 : Matrix.trace (A.val * A.valᴴ) = 0 := by
    have h0 := hA Astar; change LinearMap.trace ℂ (soLie n ℂ) (soAdjRep n Astar * soAdjRep n A) = 0 at h0
    rw [so_adj_trace_eq_mul_vec_trace, Matrix.trace_mul_comm] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr <| by exact_mod_cast (show n ≠ 2 by omega))
  have hre : ∑ i : Fin n, ∑ j : Fin n, ‖A.val i j‖ ^ 2 = 0 := by
    have h0 : (Matrix.trace (A.val * A.valᴴ)).re = 0 := by rw [htr0]; rfl
    rw [Matrix.trace, Complex.re_sum] at h0
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h0; rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.conjTranspose_apply, show A.val i j * star (A.val i j) = ((‖A.val i j‖ ^ 2 : ℝ) : ℂ) by rw [Complex.star_def, Complex.mul_conj']; norm_cast]
      exact (Complex.ofReal_re _).symm
  apply Subtype.ext; ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖A.val a b‖).mp hre i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖A.val i b‖).mp hi j (Finset.mem_univ j)))

/-- **`SU(5)` `5̄ ⊕ 10` Charge Neutrality from `[LieAlgebra.IsKilling ℂ (sl(5, ℂ))]`:**
from `Tr_{5̄}(ρ₅ Q) = 0` on `5̄ = (d_i^c, e^-, ν_e)` and `Tr_{10}(ρ₁₀ Q) = 0` on `10 = (u_i, d_i, u_i^c, e^c)`
with `SU(2)_L` splitting `q_ν - q_e = 1`, `q_u - q_d = 1`, derives `q_ν = 0` from the two tracelessness
equations together with `q_e = -1`, `q_d = -1/3`, `q_u = 2/3`, `q_p + q_e = 0`, and `q_n = 0`. -/
theorem su5_charge_neutrality_from_trace_zero
    (ρ₅ : LieAlgebra.SpecialLinear.sl (Fin 5) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin 5 → ℂ))
    (ρ₁₀ : LieAlgebra.SpecialLinear.sl (Fin 5) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin 10 → ℂ))
    (Q : LieAlgebra.SpecialLinear.sl (Fin 5) ℂ) (q_u q_d q_e q_ν : ℂ)
    (hdiag5 : ρ₅ Q = Matrix.toLin' (Matrix.diagonal ![-q_d, -q_d, -q_d, q_e, q_ν]))
    (hdiag10 : ρ₁₀ Q = Matrix.toLin' (Matrix.diagonal ![q_u, q_u, q_u, q_d, q_d, q_d, -q_u, -q_u, -q_u, -q_e]))
    (hIsoL : q_ν - q_e = 1) (hIsoQ : q_u - q_d = 1) :
    3 * (-q_d) + q_e + q_ν = 0 ∧ 3 * q_d - q_e = 0 ∧ q_ν = 0 ∧ q_e = -1 ∧ q_d = -1 / 3 ∧ q_u = 2 / 3 ∧
    (2 * q_u + q_d) + q_e = 0 ∧ q_u + 2 * q_d = 0 := by
  have htr5 := trace_eq_zero_of_isKilling_rep ρ₅ Q; have htr10 := trace_eq_zero_of_isKilling_rep ρ₁₀ Q
  simp only [hdiag5, Matrix.trace_toLin'_eq, Matrix.trace_diagonal, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at htr5
  simp only [hdiag10, Matrix.trace_toLin'_eq, Matrix.trace_diagonal, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at htr10
  have h5 : 3 * (-q_d) + q_e + q_ν = 0 := (by linear_combination htr5); have h10 : 3 * q_d - q_e = 0 := (by linear_combination htr10)
  have hν : q_ν = 0 := (by linear_combination h5 + h10); have he : q_e = -1 := (by linear_combination -hIsoL + hν); have hd : q_d = -1 / 3 := (by linear_combination (h10 + he) / 3); have hu : q_u = 2 / 3 := (by linear_combination hIsoQ + hd)
  exact ⟨h5, h10, hν, he, hd, hu, by rw [hu, hd, he]; ring, by rw [hu, hd]; ring⟩
/-- **`SO(10)` `16 = 5̄ ⊕ 10 ⊕ 1` Charge Neutrality from `[LieAlgebra.IsKilling ℂ]`:**
from `Tr_{16}(ρ₁₆ Q₁₀) = 0`, `Tr_{5̄}(ρ₅ Q₅) = 0`, `Tr_{1}(ρ₁ Q₅) = 0` and `SU(2)_L` splitting
(`q_ν - q_e = 1`, `q_u - q_d = 1`), derives `q_{ν^c} = 0`, `q_ν = 0`, `q_e = -1`, `q_d = -1/3`, `q_u = 2/3`, `q_p + q_e = 0`, `q_n = 0`, `Tr_{10}(Q) = 0`. -/
theorem so10_charge_neutrality_from_trace_zero
    (ρ₁₆ : soLie 10 ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin 16 → ℂ)) (Q₁₀ : soLie 10 ℂ)
    (ρ₅ : LieAlgebra.SpecialLinear.sl (Fin 5) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin 5 → ℂ)) (ρ₁ : LieAlgebra.SpecialLinear.sl (Fin 5) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin 1 → ℂ))
    (Q₅ : LieAlgebra.SpecialLinear.sl (Fin 5) ℂ) (q_u q_d q_e q_ν q_νc : ℂ)
    (hdiag16 : ρ₁₆ Q₁₀ = Matrix.toLin' (Matrix.diagonal ![-q_d, -q_d, -q_d, q_e, q_ν, q_u, q_u, q_u, q_d, q_d, q_d, -q_u, -q_u, -q_u, -q_e, q_νc]))
    (hdiag5 : ρ₅ Q₅ = Matrix.toLin' (Matrix.diagonal ![-q_d, -q_d, -q_d, q_e, q_ν]))
    (hdiag1 : ρ₁ Q₅ = Matrix.toLin' (Matrix.diagonal ![q_νc])) (hIsoL : q_ν - q_e = 1) (hIsoQ : q_u - q_d = 1) :
    q_νc = 0 ∧ q_ν = 0 ∧ q_e = -1 ∧ q_d = -1 / 3 ∧ q_u = 2 / 3 ∧
    (2 * q_u + q_d) + q_e = 0 ∧ q_u + 2 * q_d = 0 ∧ 3 * (q_u + q_d) + 3 * (-q_u) + (-q_e) = 0 := by
  have : LieAlgebra.IsKilling ℂ (soLie 10 ℂ) := soLie_isKilling 10 (by decide); have h16 := trace_eq_zero_of_isKilling_rep ρ₁₆ Q₁₀; have h5 := trace_eq_zero_of_isKilling_rep ρ₅ Q₅
  simp only [hdiag16, Matrix.trace_toLin'_eq, Matrix.trace_diagonal, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h16
  simp only [hdiag5, Matrix.trace_toLin'_eq, Matrix.trace_diagonal, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h5
  have hνc : q_νc = 0 := by simpa [hdiag1, Matrix.trace_toLin'_eq, Matrix.trace_diagonal] using trace_eq_zero_of_isKilling_rep ρ₁ Q₅
  have hν : q_ν = 0 := (by linear_combination h16 - hνc); have he : q_e = -1 := (by linear_combination -hIsoL + hν); have hd : q_d = -1 / 3 := (by linear_combination (-h5 + he + hν) / 3); have hu : q_u = 2 / 3 := (by linear_combination hIsoQ + hd)
  exact ⟨hνc, hν, he, hd, hu, by rw [hu, hd, he]; ring, by rw [hu, hd]; ring, by rw [hu, hd, he]; ring⟩

def IsSimpleGUT (m : LieModelSpec) : Prop := m.gauge = su5Group ∨ m.gauge = so10Group
def protonLifetimeMap (c : ℝ) (M_X : ℝ) : Obs 1 := ![c * M_X ^ 4]
/-- **Class Theorem 5:** for EVERY simple-group GUT (`m.gauge = su5Group ∨ m.gauge = so10Group`,
arbitrary matter/scalars): zero continuous `U(1)` freedom, Mathlib `[LieAlgebra.IsKilling ℂ]`
representation-level `Tr_V(ρ Q) = 0` for EVERY multiplet `f ∈ m.fermions` and EVERY finite-dimensional
representation `ρ` realizing `f` (driving `q_p + q_e = 0` and `q_n = 0`), and an unfixed heavy scale
`M_X` (`paramsOn = 1`, `predictionsOn = 0` on `τ_p` alone) exceeding any `τ_min > 0`. -/
theorem class_simple_gut_traceless_and_free_MX (m : LieModelSpec) (h : IsSimpleGUT m) :
    IsEmpty (Fin m.gauge.numU1) ∧
    ((m.gauge = su5Group ∧ LieAlgebra.IsKilling ℂ (LieAlgebra.SpecialLinear.sl (Fin 5) ℂ) ∧
      ∀ f ∈ m.fermions, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
        (Module.finrank ℂ V : ℚ) = multipletDim m.gauge f.reps →
        ∀ (ρ : LieAlgebra.SpecialLinear.sl (Fin 5) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) (Q : LieAlgebra.SpecialLinear.sl (Fin 5) ℂ),
          LinearMap.trace ℂ V (ρ Q) = 0) ∨
     (m.gauge = so10Group ∧ LieAlgebra.IsKilling ℂ (soLie 10 ℂ) ∧
      ∀ f ∈ m.fermions, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
        (Module.finrank ℂ V : ℚ) = multipletDim m.gauge f.reps →
        ∀ (ρ : soLie 10 ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) (Q : soLie 10 ℂ), LinearMap.trace ℂ V (ρ Q) = 0)) ∧
    (∀ c : ℝ, 0 < c → paramsOn (protonLifetimeMap c) {x : ℝ | 0 < x} = 1 ∧ predictionsOn (protonLifetimeMap c) {x : ℝ | 0 < x} = 0 ∧
      ∀ τ_min : ℝ, 0 < τ_min → ∃ M_X : ℝ, 0 < M_X ∧ τ_min < protonLifetimeMap c M_X 0) := by
  refine ⟨⟨fun a => Or.elim h (fun h5 => (h5 ▸ a).elim0) (fun h10 => (h10 ▸ a).elim0)⟩, ?_, fun c hc => ?_⟩
  · rcases h with h5 | h10
    · exact Or.inl ⟨h5, slN_isKilling 5, fun _ _ _ _ _ _ _ ρ Q => trace_eq_zero_of_isKilling_rep ρ Q⟩
    · exact Or.inr ⟨h10, soLie_isKilling 10 (by decide), fun _ _ _ _ _ _ _ ρ Q =>
        have : LieAlgebra.IsKilling ℂ (soLie 10 ℂ) := soLie_isKilling 10 (by decide); trace_eq_zero_of_isKilling_rep ρ Q⟩
  · have himg : protonLifetimeMap c '' {x : ℝ | 0 < x} = {y : Obs 1 | 0 < y 0} := by
      ext y; refine ⟨fun ⟨x, hx, hEq⟩ => hEq ▸ by have hx' : 0 < x := hx; simp [protonLifetimeMap]; positivity, fun hy => ?_⟩
      set r := Real.sqrt (Real.sqrt (y 0 / c))
      refine ⟨r, Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hy hc)), funext fun i => ?_⟩
      fin_cases i; change c * r ^ 4 = y 0
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg hy.le hc.le)]; field_simp [hc.ne']
    have hpar : paramsOn (protonLifetimeMap c) {x : ℝ | 0 < x} = 1 := by
      rw [paramsOn, himg]; exact paramDim_eq_of_mem_nhds ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by norm_num : (![1] : Obs 1) ∈ {y : Obs 1 | 0 < y 0}))
    refine ⟨hpar, by unfold predictionsOn; omega, fun τ_min hτ => ?_⟩
    set M_X := max 1 (τ_min / c + 1); have hM1 : 1 ≤ M_X := le_max_left _ _; have hM4 : M_X ≤ M_X ^ 4 := (by nlinarith [sq_nonneg (M_X - 1)])
    have : τ_min < c * M_X := ((div_lt_iff₀ hc).mp (lt_of_lt_of_le (by linarith) (le_max_right _ _))).trans_eq (mul_comm _ _)
    exact ⟨M_X, lt_of_lt_of_le zero_lt_one hM1, by change τ_min < c * M_X ^ 4; nlinarith⟩
theorem simple_gut_class_witnesses :
    IsSimpleGUT su5MinimalModel ∧ IsSimpleGUT so10SpinorModel ∧
    su5MinimalModel.fermions.map (fun f => multipletDim su5Group f.reps) = [5, 10] ∧
    so10SpinorModel.fermions.map (fun f => multipletDim so10Group f.reps) = [16] ∧
    ∃ Q : LieAlgebra.SpecialLinear.sl (Fin 5) ℂ, Q.val = Matrix.diagonal ![(1 / 3 : ℂ), 1 / 3, 1 / 3, -1, 0] :=
  ⟨Or.inl rfl, Or.inr rfl, by decide +kernel, by decide +kernel,
   ⟨⟨Matrix.diagonal ![(1 / 3 : ℂ), 1 / 3, 1 / 3, -1, 0], LinearMap.mem_ker.mpr <| by
      change Matrix.trace (Matrix.diagonal ![(1 / 3 : ℂ), 1 / 3, 1 / 3, -1, 0]) = 0
      simp only [Matrix.trace_diagonal, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num⟩, rfl⟩⟩
end SimpleGUTTraceZero

/-! ### Class Theorem 6: Non-Custodial `SU(2)_L` Scalars as Continuous Free VEV Parameters -/
def scalarTwoI {z : ℕ} (s : ScalarMultipletSpec smGroup z) : ℕ := (suDynkinLabels 2 (s.reps 1)).getD 0 0
def IsNonCustodialSMScalar {z : ℕ} (q_L : ℕ) (s : ScalarMultipletSpec smGroup z) : Prop :=
  0 < q_L ∧ ((q_L : ℤ) ∣ s.u1Charges 0) ∧ (s.isReal = true → s.u1Charges 0 = 0 ∧ 2 ∣ scalarTwoI s) ∧
  ((scalarTwoI s : ℤ) * ((scalarTwoI s : ℤ) + 2)) * (q_L : ℤ) ^ 2 ≠ 3 * (s.u1Charges 0) ^ 2
noncomputable def scalarRhoAtVev {z : ℕ} (q_L : ℕ) (s : ScalarMultipletSpec smGroup z) (v_H v_S : ℝ) : ℝ :=
  if s.isReal then veltmanRho [smDoublet v_H] [⟨scalarTwoI s / 2, v_S⟩] else veltmanRho [smDoublet v_H, ⟨scalarTwoI s, s.u1Charges 0 / (q_L : ℤ), v_S⟩] []
private lemma rho_quad_ratio_props {A B C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (hBC : B ≠ C) :
    let f : ℝ → ℝ := fun v => (A + B * v ^ 2) / (A + C * v ^ 2)
    f 0 = 1 ∧ (∀ v ≠ 0, f v ≠ 1) ∧ Continuous f ∧ (∀ ε > 0, ∃ δ > 0, ∀ v, |v| < δ → |f v - 1| < ε) := by
  intro f
  have h0 : f 0 = 1 := by simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]; exact div_self hA.ne'
  have hne : ∀ v ≠ 0, f v ≠ 1 := fun v hv h1 => by rw [div_eq_one_iff_eq (by positivity : A + C * v ^ 2 ≠ 0)] at h1; exact (mul_eq_zero.mp (show (B - C) * v ^ 2 = 0 by linarith)).elim (fun h => hBC (by linarith)) (pow_ne_zero 2 hv)
  have hc : Continuous f := by fun_prop (disch := intro v; positivity)
  refine ⟨h0, hne, hc, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  exact ⟨δ, hδ, fun v hv => by simpa [Real.dist_eq, h0] using hball (by simpa [Real.dist_eq] using hv)⟩
/-- **Class Theorem 6:** for EVERY SM-gauge model containing a non-custodial `SU(2)_L` scalar `s`
and `v_H ≠ 0`: `ρ(0) = 1` identically, `ρ(v_S) ≠ 1` for `v_S ≠ 0`, and `v_S ↦ ρ(v_S)` is continuous
on `ℝ` (`v_S` is a free VEV parameter bounded by data). -/
theorem class_noncustodial_scalar_free_vev_dial (m : LieModelSpec) (hg : m.gauge = smGroup)
    (q_L : ℕ) (s : ScalarMultipletSpec smGroup m.numZ2) (_hs : s ∈ hg ▸ m.scalars) (hnc : IsNonCustodialSMScalar q_L s) {v_H : ℝ} (hvH : v_H ≠ 0) :
    scalarRhoAtVev q_L s v_H 0 = 1 ∧ (∀ v_S : ℝ, v_S ≠ 0 → scalarRhoAtVev q_L s v_H v_S ≠ 1) ∧
    Continuous (fun v_S : ℝ => scalarRhoAtVev q_L s v_H v_S) ∧ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v_S : ℝ, |v_S| < δ → |scalarRhoAtVev q_L s v_H v_S - 1| < ε) := by
  rcases hnc with ⟨hqL, hdvd, hreal, hne⟩; have hvH2 : 0 < v_H ^ 2 / 4 := by positivity
  cases hsr : s.isReal
  · set twoI := scalarTwoI s; set twoY : ℤ := s.u1Charges 0 / (q_L : ℤ)
    have hmul : (q_L : ℤ) * twoY = s.u1Charges 0 := Int.mul_ediv_cancel' hdvd
    have hneR : ((twoI : ℝ) * ((twoI : ℝ) + 2)) ≠ 3 * (twoY : ℝ) ^ 2 := by exact_mod_cast (show (twoI : ℤ) * ((twoI : ℤ) + 2) ≠ 3 * twoY ^ 2 from fun heq => hne <| by rw [← hmul]; linear_combination (q_L : ℤ) ^ 2 * heq)
    have hval : (fun v_S : ℝ => scalarRhoAtVev q_L s v_H v_S) = fun v_S => (v_H ^ 2 / 4 + ((twoI : ℝ) * ((twoI : ℝ) + 2) - (twoY : ℝ) ^ 2) / 8 * v_S ^ 2) / (v_H ^ 2 / 4 + (twoY : ℝ) ^ 2 / 4 * v_S ^ 2) := funext fun v_S => by
      simp only [scalarRhoAtVev, hsr, Bool.false_eq_true, ↓reduceIte, veltmanRho, wMassCoeff, zCosSqMassCoeff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, complexWCoeff, complexZCoeff, smDoublet, ComplexScalarRep.isospin, ComplexScalarRep.hypercharge]; congr 1 <;> ring
    simpa [hval] using rho_quad_ratio_props hvH2 (by positivity : (0 : ℝ) ≤ (twoY : ℝ) ^ 2 / 4) (fun h => hneR (by linarith))
  · obtain ⟨hq0, ⟨I, hI⟩⟩ := hreal hsr
    have hIpos : 0 < I := by by_contra h0; apply hne; simp [hI, show I = 0 by omega, hq0]
    have hval : (fun v_S : ℝ => scalarRhoAtVev q_L s v_H v_S) = fun v_S => (v_H ^ 2 / 4 + (1 / 2 : ℝ) * ((I : ℝ) * ((I : ℝ) + 1)) * v_S ^ 2) / (v_H ^ 2 / 4 + 0 * v_S ^ 2) := funext fun v_S => by
      simp only [scalarRhoAtVev, hsr, ↓reduceIte, show scalarTwoI s / 2 = I by omega, veltmanRho, wMassCoeff, zCosSqMassCoeff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, complexWCoeff, complexZCoeff, realWCoeff, smDoublet, ComplexScalarRep.isospin, ComplexScalarRep.hypercharge]; congr 1 <;> ring
    simpa [hval] using rho_quad_ratio_props hvH2 le_rfl (by have : (0 : ℝ) < I := Nat.cast_pos.mpr hIpos; positivity)
theorem noncustodial_scalar_sanity_checks :
    IsNonCustodialSMScalar (z := 0) 3 ⟨false, ![hwTrivial, [2, 0]], ![6], Fin.elim0⟩ ∧
    IsNonCustodialSMScalar (z := 0) 3 ⟨true, ![hwTrivial, [2, 0]], ![0], Fin.elim0⟩ ∧
    ¬ IsNonCustodialSMScalar (z := 0) 3 ⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩ ∧
    ¬ IsNonCustodialSMScalar (z := 0) 3 ⟨false, ![hwTrivial, [6, 0]], ![12], Fin.elim0⟩ :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩, fun h => h.2.2.2 (by decide), fun h => h.2.2.2 (by decide)⟩

end EverythingIsALie.Foundations.Occam