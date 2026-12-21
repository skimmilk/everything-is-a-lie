/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Occam.MultiGroupOccamMenuBase

/-!
# Multi-Group & Multi-Generation Anomaly-Free Menu Enumeration

Builds a provably duplicate-free (`Nodup`), perturbatively and globally anomaly-free
`BoundedLieMenu` (`multiGroupStructuralMenu`, `360` models) spanning five algorithmically generated
structural gauge-symmetry families, backed by the global-anomaly bordism filters and generic
family-builder theorems in `MultiGroupOccamMenuBase.lean`:
1. **Five Algorithmic Structural Families (`360` models total, pairwise distinct gauge groups):**
   - (a) 3-generation SM + `0..3` sterile `ν_R` + vector-like lepton/quark doublets crossed with
     extended scalars (Higgs, 2HDM, `I = 1` real/complex triplets, complete 2-loop Zee–Babu pair
     `h⁺(1,1,1) + k⁺⁺(1,1,2)`, colored leptoquark `(3̄, 1, 1/3)`, colored `d^c d^c` diquark
     `(6, 1, -2/3)`) (`48` models);
   - (b) `SU(5)` with `N_g ∈ {1, 3}` copies of `5̄ + 10` and `0..3` singlets `1_F` crossed with
     all `16` subsets of `{5_H, 15_H, 24_H, 45_H}` (`128` models);
   - (c) `SO(10)` with `N_g ∈ {1, 3}` copies of `16` crossed with all `64` subsets of size `≤ 3`
     from `{10_H, 16_H, 126̄_H, 45_H, 54_H, 120_H, 210_H}` (`128` models);
   - (d) Pati–Salam `SU(4) × SU(2)_L × SU(2)_R` with `N_g ∈ {1, 3}` copies of
     `(4, 2, 1) + (4̄, 1, 2)` crossed with all `16` subsets of `{(1,2,2), (4,1,2), (10,1,3), (15,1,1)}`
     (`32` models);
   - (e) 3-generation `U(1)_X` / gauged `B − L` / `L_μ − L_τ` family with anomaly-free rational
     charge assignments (including a universal all-`(a, b)` theorem) crossed with
     `{[H], [H, S_X], [H, H]}` (`24` models).
2. **Certified Menu Properties & Non-Vacuity:**
   - Exact `Nodup`, `mem_multiGroupMenu_iff`, perturbative and global anomaly freedom, computable
     `descriptionLength m ≤ sizeBound` (`310` bits) under `lieModelEncoder`, strict Kraft sum `< 1`,
     positive `remainingAlpha > 0` with infinite-tail union bound, `Spin-ℤ₄`-filtered submenu
     (`multiGroupSpinZ4Submenu`), benchmark membership, and explicit exclusion of anomalous decoys.
-/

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

/-! ## 1. Five Algorithmic Multi-Group & Multi-Generation Structural Families -/

/-! ### Family (a): 3-Generation SM + Sterile / Vector-Like / Extended-Scalar Grid (`48` models) -/

/-- Chiral fermion sectors on `smGroup`: 3-gen SM with `0..3` sterile `ν_R`, plus vector-like
lepton doublet `(1,2,-3)+(1,2,+3)` and vector-like quark doublet `(3,2,+1)+(3̄,2,-1)`. -/
inductive SM3FermionTag where
  | sm3_0 | sm3_1 | sm3_2 | sm3_3 | sm3VLLep | sm3VLQuark
  deriving DecidableEq, Repr

def allSM3Fermions : List SM3FermionTag :=
  [.sm3_0, .sm3_1, .sm3_2, .sm3_3, .sm3VLLep, .sm3VLQuark]

def SM3FermionTag.fermions : SM3FermionTag → List (ChiralMultiplet smGroup)
  | .sm3_0 => sm3GenFermions
  | .sm3_1 => sm3GenFermions ++ [smNuR]
  | .sm3_2 => sm3GenFermions ++ List.replicate 2 smNuR
  | .sm3_3 => sm3GenFermions ++ List.replicate 3 smNuR
  | .sm3VLLep => sm3GenFermions ++ [⟨![hwTrivial, hwSUFund], ![-3]⟩, ⟨![hwTrivial, hwSUFund], ![3]⟩]
  | .sm3VLQuark => sm3GenFermions ++ [⟨![hwSUFund, hwSUFund], ![1]⟩, ⟨![hwSUAntifund 3, hwSUFund], ![-1]⟩]

/-- Canonical extended scalar building blocks on `smGroup`: SM Higgs doublet, `I = 1` real and
Type-II complex triplets, Zee–Babu singly-charged `h⁺ ~ (1,1,+1)` and doubly-charged `k⁺⁺ ~ (1,1,+2)`
scalars, colored `(3̄,1,+1/3)` leptoquark, and colored `(6,1,-2/3)` symmetric `d^c d^c` diquark. -/
inductive SMExtScalarTag where
  | higgs | tripletY0 | tripletY1 | zeeBabuH | zeeBabuK | leptoquarkS1 | diquark6
  deriving DecidableEq, Repr

def allSMExtScalars : List SMExtScalarTag :=
  [.higgs, .tripletY0, .tripletY1, .zeeBabuH, .zeeBabuK, .leptoquarkS1, .diquark6]

def SMExtScalarTag.toSpec : SMExtScalarTag → ScalarMultipletSpec smGroup 0
  | .higgs        => smHiggs
  | .tripletY0    => ⟨true,  ![hwTrivial, hwSUSym2], ![0], Fin.elim0⟩
  | .tripletY1    => ⟨false, ![hwTrivial, hwSUSym2], ![6], Fin.elim0⟩
  | .zeeBabuH     => ⟨false, ![hwTrivial, hwTrivial], ![6], Fin.elim0⟩
  | .zeeBabuK     => ⟨false, ![hwTrivial, hwTrivial], ![12], Fin.elim0⟩
  | .leptoquarkS1 => ⟨false, ![hwSUAntifund 3, hwTrivial], ![2], Fin.elim0⟩
  | .diquark6     => ⟨false, ![hwSUSym2, hwTrivial], ![-4], Fin.elim0⟩

/-- Algorithmic extended scalar-sector grid on `smGroup`: `[]`, `[H]`, 2HDM `[H, H]`, real/complex
triplets `[H, Δ₀]`, `[H, Δ₁]`, complete Zee–Babu `[H, h⁺, k⁺⁺]`, leptoquark `[H, S₁]`, and
colored `d^c d^c` diquark `[H, S₆]`. -/
def sm3ScalarSectors : List (List SMExtScalarTag) :=
  [[], [.higgs], [.higgs, .higgs], [.higgs, .tripletY0], [.higgs, .tripletY1],
   [.higgs, .zeeBabuH, .zeeBabuK], [.higgs, .leptoquarkS1], [.higgs, .diquark6]]

def sm3ExtendedModels : List LieModelSpec :=
  buildFamilyDep smGroup allSM3Fermions sm3ScalarSectors SM3FermionTag.fermions (fun _ => SMExtScalarTag.toSpec)

private lemma sm3Extended_props :
    sm3ExtendedModels.Nodup ∧
    ∀ m ∈ sm3ExtendedModels, m.gauge = smGroup ∧ IsReductiveAnomalyFree m.gauge m.fermions ∧
      passesGlobalAnomalyFilter m = true ∧ 40 ≤ descriptionLength m ∧ descriptionLength m ≤ 290 := by
  have hFInj : ∀ f₁ ∈ allSM3Fermions, ∀ f₂ ∈ allSM3Fermions, f₁.fermions = f₂.fermions → f₁ = f₂ := by decide +kernel
  have hSInj : Function.Injective SMExtScalarTag.toSpec := by
    intro a b h; cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide +kernel)
  have hAF : ∀ f ∈ allSM3Fermions, IsReductiveAnomalyFree smGroup f.fermions := by decide +kernel
  have hGA : ∀ f ∈ allSM3Fermions, passesGlobalAnomalyFilter ⟨smGroup, 0, f.fermions, [], []⟩ = true := by decide +kernel
  have hBase : ∀ f ∈ allSM3Fermions, 40 ≤ baseRawBits smGroup f.fermions ∧
      40 ≤ baseRleBits smGroup f.fermions ∧ baseRleBits smGroup f.fermions ≤ 190 := by decide +kernel
  have hSc : ∀ _ ∈ allSM3Fermions, ∀ s ∈ allSMExtScalars,
      (scalarMultipletEncoder smGroup 0).descLen s.toSpec ≤ 25 := by decide +kernel
  refine ⟨buildFamilyDep_nodup smGroup (by decide) (by decide) hFInj (fun _ _ => hSInj), ?_⟩
  intro m hm
  obtain ⟨hg, ha, hga, hlo, hhi⟩ := buildFamilyDep_invariants smGroup allSM3Fermions sm3ScalarSectors
    allSMExtScalars SM3FermionTag.fermions (fun _ => SMExtScalarTag.toSpec) 40 190 25 3 (by decide)
    (by decide) hAF hGA hBase hSc m hm
  exact ⟨hg, ha, hga, hlo, by omega⟩

/-! ### Family (b): Algorithmic `SU(5)` Family (`128` models) -/

/-- `SU(5)` fermion grid: `(nGen, nNuR)` for `nGen ∈ {1, 3}` copies of `5̄ + 10` and `0..3` singlets. -/
def allSU5Fermions : List (ℕ × ℕ) :=
  ([1, 3] : List ℕ).flatMap fun nGen => ([0, 1, 2, 3] : List ℕ).map fun nNuR => (nGen, nNuR)

def su5FermionsOf (p : ℕ × ℕ) : List (ChiralMultiplet su5Group) :=
  List.replicate p.1 ⟨![hwSUAntifund 5], Fin.elim0⟩ ++
  List.replicate p.1 ⟨![hwSUAntisym2], Fin.elim0⟩ ++
  List.replicate p.2 ⟨![hwTrivial], Fin.elim0⟩

inductive SU5ScalarTag where | s5 | s15 | s24 | s45 deriving DecidableEq, Repr

def allSU5Scalars : List SU5ScalarTag := [.s5, .s15, .s24, .s45]

def SU5ScalarTag.toSpec : SU5ScalarTag → ScalarMultipletSpec su5Group 0
  | .s5  => ⟨false, ![hwSUFund], Fin.elim0, Fin.elim0⟩
  | .s15 => ⟨false, ![hwSUSym2], Fin.elim0, Fin.elim0⟩
  | .s24 => ⟨true,  ![hwSUAdjoint 5], Fin.elim0, Fin.elim0⟩
  | .s45 => ⟨false, ![hwSU5_45], Fin.elim0, Fin.elim0⟩

def su5ScalarSectors : List (List SU5ScalarTag) := enumSublists allSU5Scalars

def su5FamilyModels : List LieModelSpec :=
  buildFamilyDep su5Group allSU5Fermions su5ScalarSectors su5FermionsOf (fun _ => SU5ScalarTag.toSpec)

private lemma su5Family_props :
    su5FamilyModels.Nodup ∧
    ∀ m ∈ su5FamilyModels, m.gauge = su5Group ∧ IsReductiveAnomalyFree m.gauge m.fermions ∧
      passesGlobalAnomalyFilter m = true ∧ 40 ≤ descriptionLength m ∧ descriptionLength m ≤ 260 := by
  have hFInj : ∀ p₁ ∈ allSU5Fermions, ∀ p₂ ∈ allSU5Fermions, su5FermionsOf p₁ = su5FermionsOf p₂ → p₁ = p₂ := by decide +kernel
  have hSInj : Function.Injective SU5ScalarTag.toSpec := by
    intro a b h; cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide +kernel)
  have hAF : ∀ p ∈ allSU5Fermions, IsReductiveAnomalyFree su5Group (su5FermionsOf p) := by decide +kernel
  have hGA : ∀ p ∈ allSU5Fermions, passesGlobalAnomalyFilter ⟨su5Group, 0, su5FermionsOf p, [], []⟩ = true := by decide +kernel
  have hBase : ∀ p ∈ allSU5Fermions, 40 ≤ baseRawBits su5Group (su5FermionsOf p) ∧
      40 ≤ baseRleBits su5Group (su5FermionsOf p) ∧ baseRleBits su5Group (su5FermionsOf p) ≤ 85 := by decide +kernel
  have hSc : ∀ _ ∈ allSU5Fermions, ∀ s ∈ allSU5Scalars,
      (scalarMultipletEncoder su5Group 0).descLen s.toSpec ≤ 35 := by decide +kernel
  refine ⟨buildFamilyDep_nodup su5Group (by decide) (enumSublists_nodup (by decide)) hFInj (fun _ _ => hSInj), ?_⟩
  intro m hm
  obtain ⟨hg, ha, hga, hlo, hhi⟩ := buildFamilyDep_invariants su5Group allSU5Fermions su5ScalarSectors
    allSU5Scalars su5FermionsOf (fun _ => SU5ScalarTag.toSpec) 40 85 35 4 (by decide)
    (by decide) hAF hGA hBase hSc m hm
  exact ⟨hg, ha, hga, hlo, by omega⟩

/-! ### Family (c): Algorithmic `SO(10)` Family (`128` models) -/

def allSO10Gens : List ℕ := [1, 3]
def so10FermionsOf (nGen : ℕ) : List (ChiralMultiplet so10Group) :=
  List.replicate nGen ⟨![hwSO10Spinor], Fin.elim0⟩

inductive SO10ScalarTag where | s10 | s16 | s126b | s45 | s54 | s120 | s210 deriving DecidableEq, Repr

def allSO10Scalars : List SO10ScalarTag := [.s10, .s16, .s126b, .s45, .s54, .s120, .s210]

def SO10ScalarTag.toSpec : SO10ScalarTag → ScalarMultipletSpec so10Group 0
  | .s10   => ⟨true,  ![hwSO10_10], Fin.elim0, Fin.elim0⟩
  | .s16   => ⟨false, ![hwSO10Spinor], Fin.elim0, Fin.elim0⟩
  | .s126b => ⟨false, ![hwSO10_126bar], Fin.elim0, Fin.elim0⟩
  | .s45   => ⟨true,  ![hwSO10_45], Fin.elim0, Fin.elim0⟩
  | .s54   => ⟨true,  ![hwSO10_54], Fin.elim0, Fin.elim0⟩
  | .s120  => ⟨true,  ![hwSO10_120], Fin.elim0, Fin.elim0⟩
  | .s210  => ⟨true,  ![hwSO10_210], Fin.elim0, Fin.elim0⟩

def so10ScalarSectors : List (List SO10ScalarTag) := enumSublistsUpTo allSO10Scalars 3

def so10FamilyModels : List LieModelSpec :=
  buildFamilyDep so10Group allSO10Gens so10ScalarSectors so10FermionsOf (fun _ => SO10ScalarTag.toSpec)

private lemma so10Family_props :
    so10FamilyModels.Nodup ∧
    ∀ m ∈ so10FamilyModels, m.gauge = so10Group ∧ IsReductiveAnomalyFree m.gauge m.fermions ∧
      passesGlobalAnomalyFilter m = true ∧ 40 ≤ descriptionLength m ∧ descriptionLength m ≤ 260 := by
  have hFInj : ∀ n₁ ∈ allSO10Gens, ∀ n₂ ∈ allSO10Gens, so10FermionsOf n₁ = so10FermionsOf n₂ → n₁ = n₂ := by decide +kernel
  have hSInj : Function.Injective SO10ScalarTag.toSpec := by
    intro a b h; cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide +kernel)
  have hAF : ∀ n ∈ allSO10Gens, IsReductiveAnomalyFree so10Group (so10FermionsOf n) :=
    fun _ _ => isReductiveAnomalyFree_single_safe (fun _ _ h => by cases h) rfl _
  have hGA : ∀ n ∈ allSO10Gens, passesGlobalAnomalyFilter ⟨so10Group, 0, so10FermionsOf n, [], []⟩ = true := by decide +kernel
  have hBase : ∀ n ∈ allSO10Gens, 40 ≤ baseRawBits so10Group (so10FermionsOf n) ∧
      40 ≤ baseRleBits so10Group (so10FermionsOf n) ∧ baseRleBits so10Group (so10FermionsOf n) ≤ 70 := by decide +kernel
  have hSc : ∀ _ ∈ allSO10Gens, ∀ s ∈ allSO10Scalars,
      (scalarMultipletEncoder so10Group 0).descLen s.toSpec ≤ 50 := by decide +kernel
  refine ⟨buildFamilyDep_nodup so10Group (by decide) (enumSublistsUpTo_nodup (by decide) 3) hFInj (fun _ _ => hSInj), ?_⟩
  intro m hm
  obtain ⟨hg, ha, hga, hlo, hhi⟩ := buildFamilyDep_invariants so10Group allSO10Gens so10ScalarSectors
    allSO10Scalars so10FermionsOf (fun _ => SO10ScalarTag.toSpec) 40 70 50 3 (by decide)
    (by decide) hAF hGA hBase hSc m hm
  exact ⟨hg, ha, hga, hlo, by omega⟩

/-! ### Family (d): Algorithmic Pati–Salam `SU(4) × SU(2)_L × SU(2)_R` Family (`32` models) -/

def allPSGens : List ℕ := [1, 3]
def psFermionsOf (nGen : ℕ) : List (ChiralMultiplet patiSalamGroup) :=
  List.replicate nGen ⟨![hwSUFund, hwSUFund, hwTrivial], Fin.elim0⟩ ++
  List.replicate nGen ⟨![hwSUAntifund 4, hwTrivial, hwSUFund], Fin.elim0⟩

/-- Canonical Pati–Salam Higgs and symmetry-breaking scalars: `(1,2,2)`, `(4,1,2)`, `(10,1,3)`,
and `(15,1,1)`. -/
inductive PSScalarTag where | s122 | s412 | s1013 | s1511 deriving DecidableEq, Repr

def allPSScalars : List PSScalarTag := [.s122, .s412, .s1013, .s1511]

def PSScalarTag.toSpec : PSScalarTag → ScalarMultipletSpec patiSalamGroup 0
  | .s122  => ⟨false, ![hwTrivial, hwSUFund, hwSUFund], Fin.elim0, Fin.elim0⟩
  | .s412  => ⟨false, ![hwSUFund, hwTrivial, hwSUFund], Fin.elim0, Fin.elim0⟩
  | .s1013 => ⟨false, ![hwSUSym2, hwTrivial, hwSUSym2], Fin.elim0, Fin.elim0⟩
  | .s1511 => ⟨true,  ![hwSUAdjoint 4, hwTrivial, hwTrivial], Fin.elim0, Fin.elim0⟩

def psScalarSectors : List (List PSScalarTag) := enumSublists allPSScalars

def patiSalamFamilyModels : List LieModelSpec :=
  buildFamilyDep patiSalamGroup allPSGens psScalarSectors psFermionsOf (fun _ => PSScalarTag.toSpec)

private lemma patiSalamFamily_props :
    patiSalamFamilyModels.Nodup ∧
    ∀ m ∈ patiSalamFamilyModels, m.gauge = patiSalamGroup ∧ IsReductiveAnomalyFree m.gauge m.fermions ∧
      passesGlobalAnomalyFilter m = true ∧ 40 ≤ descriptionLength m ∧ descriptionLength m ≤ 265 := by
  have hFInj : ∀ n₁ ∈ allPSGens, ∀ n₂ ∈ allPSGens, psFermionsOf n₁ = psFermionsOf n₂ → n₁ = n₂ := by decide +kernel
  have hSInj : Function.Injective PSScalarTag.toSpec := by
    intro a b h; cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide +kernel)
  have hAF : ∀ n ∈ allPSGens, IsReductiveAnomalyFree patiSalamGroup (psFermionsOf n) := by decide +kernel
  have hGA : ∀ n ∈ allPSGens, passesGlobalAnomalyFilter ⟨patiSalamGroup, 0, psFermionsOf n, [], []⟩ = true := by decide +kernel
  have hBase : ∀ n ∈ allPSGens, 40 ≤ baseRawBits patiSalamGroup (psFermionsOf n) ∧
      40 ≤ baseRleBits patiSalamGroup (psFermionsOf n) ∧ baseRleBits patiSalamGroup (psFermionsOf n) ≤ 95 := by decide +kernel
  have hSc : ∀ _ ∈ allPSGens, ∀ s ∈ allPSScalars,
      (scalarMultipletEncoder patiSalamGroup 0).descLen s.toSpec ≤ 35 := by decide +kernel
  refine ⟨buildFamilyDep_nodup patiSalamGroup (by decide) (enumSublists_nodup (by decide)) hFInj (fun _ _ => hSInj), ?_⟩
  intro m hm
  obtain ⟨hg, ha, hga, hlo, hhi⟩ := buildFamilyDep_invariants patiSalamGroup allPSGens psScalarSectors
    allPSScalars psFermionsOf (fun _ => PSScalarTag.toSpec) 40 95 35 4 (by decide)
    (by decide) hAF hGA hBase hSc m hm
  exact ⟨hg, ha, hga, hlo, by omega⟩

/-! ### Family (e): Algorithmic `U(1)_X` / Gauged `B − L` / `L_μ − L_τ` 3-Gen Family (`24` models) -/

/-- Anomaly-free 3-generation `U(1)_X` fermion spectrum with `q_X = (a · 3(B - L) + b · 6Y) / d`.
At `(a, b, d) = (1, 0, 1)` this equals `sm3Gen3NuRDiracModel.fermions`; at `(5, -2, 3)` it yields
the `SO(10) ⊃ SU(5) × U(1)_X` charges `(1, 1, -3, -3, 1, 5)`. -/
def sm3GenU1XFermions (a b : ℤ) (d : ℤ := 1) : List (ChiralMultiplet smBmLGroup) :=
  let mk (r : Fin 2 → HighestWeight) (qY qBmL : ℤ) : ChiralMultiplet smBmLGroup :=
    ⟨r, ![qY, (a * qBmL + b * qY) / d]⟩
  List.replicate 3 (mk ![hwSUFund, hwSUFund] 1 1) ++
  List.replicate 3 (mk ![hwSUAntifund 3, hwTrivial] (-4) (-1)) ++
  List.replicate 3 (mk ![hwSUAntifund 3, hwTrivial] 2 (-1)) ++
  List.replicate 3 (mk ![hwTrivial, hwSUFund] (-3) (-3)) ++
  List.replicate 3 (mk ![hwTrivial, hwTrivial] 6 3) ++
  List.replicate 3 (mk ![hwTrivial, hwTrivial] 0 3)

/-- **Universal Rational `U(1)_X` Anomaly-Freedom Theorem:** for EVERY integer linear combination
`q_X = a · 3(B − L) + b · 6Y`, the 3-generation `SU(3) × SU(2) × U(1)_Y × U(1)_X` spectrum with
`3 ν_R` is perturbatively and globally anomaly-free. -/
theorem sm3GenU1XFermions_anomalyFree_forall (a b : ℤ) :
    IsReductiveAnomalyFree smBmLGroup (sm3GenU1XFermions a b 1) := by
  have h3 : repDim (.su 3) hwTrivial = 1 ∧ repDim (.su 3) hwSUFund = 3 ∧
      repDim (.su 3) (hwSUAntifund 3) = 3 ∧ repDynkinIndex (.su 3) hwTrivial = 0 ∧
      repDynkinIndex (.su 3) hwSUFund = 1 / 2 ∧ repDynkinIndex (.su 3) (hwSUAntifund 3) = 1 / 2 ∧
      repCubicAnomaly (.su 3) hwTrivial = 0 ∧ repCubicAnomaly (.su 3) hwSUFund = 1 ∧
      repCubicAnomaly (.su 3) (hwSUAntifund 3) = -1 := by decide +kernel
  have h2 : repDim (.su 2) hwTrivial = 1 ∧ repDim (.su 2) hwSUFund = 2 ∧
      repDynkinIndex (.su 2) hwTrivial = 0 ∧ repDynkinIndex (.su 2) hwSUFund = 1 / 2 ∧
      repCubicAnomaly (.su 2) hwTrivial = 0 ∧ repCubicAnomaly (.su 2) hwSUFund = 0 ∧
      repWittenParity (.su 2) hwTrivial = false ∧ repWittenParity (.su 2) hwSUFund = true := by decide +kernel
  refine ⟨fun i => ?_, fun i u => ?_, fun u => ?_, fun u v w => ?_, fun i hW => ?_⟩
  · fin_cases i <;>
      (simp [nonAbelianCubicSum, sm3GenU1XFermions, otherDim, List.finRange_succ,
        h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2,
        h2.1, h2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1]; try norm_num)
  · fin_cases i <;> fin_cases u <;>
      (simp [mixedNonAbelianU1Sum, sm3GenU1XFermions, otherDim, List.finRange_succ,
        h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1,
        h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1]; first | done | ring)
  · fin_cases u <;>
      (simp [gravU1Sum, sm3GenU1XFermions, multipletDim, List.finRange_succ,
        h3.1, h3.2.1, h3.2.2.1, h2.1, h2.2.1]; first | done | ring)
  · fin_cases u <;> fin_cases v <;> fin_cases w <;>
      (simp [u1CubicSum, sm3GenU1XFermions, multipletDim, List.finRange_succ,
        h3.1, h3.2.1, h3.2.2.1, h2.1, h2.2.1]; first | done | ring)
  · fin_cases i
    · simp [SimpleFactor.hasWittenAnomaly] at hW
    · simp [wittenGlobalCount, sm3GenU1XFermions, otherDim, List.finRange_succ,
        h3.1, h3.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2]; norm_num; rfl

/-- Anomaly-free gauged `U(1)_{L_μ - L_τ}` 3-generation SM spectrum (with `0` or `3` `ν_R`). -/
def sm3GenLMuMinusLTauFermions (withNuR : Bool) : List (ChiralMultiplet smBmLGroup) :=
  List.replicate 3 ⟨![hwSUFund, hwSUFund], ![1, 0]⟩ ++
  List.replicate 3 ⟨![hwSUAntifund 3, hwTrivial], ![-4, 0]⟩ ++
  List.replicate 3 ⟨![hwSUAntifund 3, hwTrivial], ![2, 0]⟩ ++
  [⟨![hwTrivial, hwSUFund], ![-3, 0]⟩, ⟨![hwTrivial, hwSUFund], ![-3, 1]⟩, ⟨![hwTrivial, hwSUFund], ![-3, -1]⟩,
   ⟨![hwTrivial, hwTrivial], ![6, 0]⟩, ⟨![hwTrivial, hwTrivial], ![6, -1]⟩, ⟨![hwTrivial, hwTrivial], ![6, 1]⟩] ++
  if withNuR then
    [⟨![hwTrivial, hwTrivial], ![0, 0]⟩, ⟨![hwTrivial, hwTrivial], ![0, -1]⟩, ⟨![hwTrivial, hwTrivial], ![0, 1]⟩]
  else []

inductive U1XFermionTag where | univ (a b d : ℤ) | lMuMinusLTau (withNuR : Bool) deriving DecidableEq, Repr
def allU1XFermions : List U1XFermionTag :=
  ([0, 1, -1, 2, -2] : List ℤ).map (fun b => U1XFermionTag.univ 1 b 1) ++
  [.univ 5 (-2) 3, .lMuMinusLTau false, .lMuMinusLTau true]
def U1XFermionTag.fermions : U1XFermionTag → List (ChiralMultiplet smBmLGroup)
  | .univ a b d => sm3GenU1XFermions a b d | .lMuMinusLTau w => sm3GenLMuMinusLTauFermions w
inductive U1XScalarTag where | higgs | breaker deriving DecidableEq, Repr
def allU1XScalars : List U1XScalarTag := [.higgs, .breaker]
def U1XFermionTag.mkScalar : U1XFermionTag → U1XScalarTag → ScalarMultipletSpec smBmLGroup 0
  | .univ _ b d, .higgs   => ⟨false, ![hwTrivial, hwSUFund], ![3, (3 * b) / d], Fin.elim0⟩
  | .univ a _ d, .breaker => ⟨false, ![hwTrivial, hwTrivial], ![0, (6 * a) / d], Fin.elim0⟩
  | .lMuMinusLTau _, .higgs   => ⟨false, ![hwTrivial, hwSUFund], ![3, 0], Fin.elim0⟩
  | .lMuMinusLTau _, .breaker => ⟨false, ![hwTrivial, hwTrivial], ![0, 1], Fin.elim0⟩
def u1XScalarSectors : List (List U1XScalarTag) := [[.higgs], [.higgs, .breaker], [.higgs, .higgs]]
def u1XFamilyModels : List LieModelSpec :=
  buildFamilyDep smBmLGroup allU1XFermions u1XScalarSectors U1XFermionTag.fermions U1XFermionTag.mkScalar

private lemma u1XFamily_props :
    u1XFamilyModels.Nodup ∧
    ∀ m ∈ u1XFamilyModels, m.gauge = smBmLGroup ∧ IsReductiveAnomalyFree m.gauge m.fermions ∧
      passesGlobalAnomalyFilter m = true ∧ 40 ≤ descriptionLength m ∧ descriptionLength m ≤ 310 := by
  have hFInj : ∀ f₁ ∈ allU1XFermions, ∀ f₂ ∈ allU1XFermions, f₁.fermions = f₂.fermions → f₁ = f₂ := by decide +kernel
  have hSInj : ∀ f ∈ allU1XFermions, Function.Injective f.mkScalar := by
    intro f _ a b h
    cases a <;> cases b
    · rfl
    · have hr := congrFun (congrArg ScalarMultipletSpec.reps h) 1
      cases f <;> simp [U1XFermionTag.mkScalar, hwSUFund, hwTrivial] at hr
    · have hr := congrFun (congrArg ScalarMultipletSpec.reps h) 1
      cases f <;> simp [U1XFermionTag.mkScalar, hwSUFund, hwTrivial] at hr
    · rfl
  have hAF : ∀ f ∈ allU1XFermions, IsReductiveAnomalyFree smBmLGroup f.fermions := by
    intro f hf
    simp only [allU1XFermions, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨b, _, rfl⟩ | rfl | rfl | rfl
    · exact sm3GenU1XFermions_anomalyFree_forall 1 b
    · decide +kernel
    · decide +kernel
    · decide +kernel
  have hGA : ∀ f ∈ allU1XFermions, passesGlobalAnomalyFilter ⟨smBmLGroup, 0, f.fermions, [], []⟩ = true := by decide +kernel
  have hBase : ∀ f ∈ allU1XFermions, 40 ≤ baseRawBits smBmLGroup f.fermions ∧
      40 ≤ baseRleBits smBmLGroup f.fermions ∧ baseRleBits smBmLGroup f.fermions ≤ 240 := by decide +kernel
  have hSc : ∀ f ∈ allU1XFermions, ∀ s ∈ allU1XScalars,
      (scalarMultipletEncoder smBmLGroup 0).descLen (f.mkScalar s) ≤ 25 := by decide +kernel
  refine ⟨buildFamilyDep_nodup smBmLGroup (by decide) (by decide) hFInj hSInj, ?_⟩
  intro m hm
  obtain ⟨hg, ha, hga, hlo, hhi⟩ := buildFamilyDep_invariants smBmLGroup allU1XFermions u1XScalarSectors
    allU1XScalars U1XFermionTag.fermions U1XFermionTag.mkScalar 40 240 25 2 (by decide)
    (by decide) hAF hGA hBase hSc m hm
  exact ⟨hg, ha, hga, hlo, by omega⟩

/-! ## 2. Unified Multi-Group Menu, `Spin-ℤ₄` Submenu, Kraft Bound, & Non-Vacuity Checks -/

/-- Combined list of all `360` perturbatively and globally anomaly-free models across the five
algorithmic structural families (`48` SM-3gen + `128` `SU(5)` + `128` `SO(10)` + `32` Pati–Salam +
`24` `U(1)_X`). -/
def multiGroupStructuralModels : List LieModelSpec :=
  sm3ExtendedModels ++ su5FamilyModels ++ so10FamilyModels ++ patiSalamFamilyModels ++ u1XFamilyModels

private lemma multiGroupStructuralModels_nodup : multiGroupStructuralModels.Nodup := by
  have hA := sm3Extended_props; have hB := su5Family_props; have hC := so10Family_props
  have hD := patiSalamFamily_props; have hE := u1XFamily_props
  have dAB := disjoint_of_gauge_ne (fun m hm => (hA.2 m hm).1) (fun m hm => (hB.2 m hm).1) (by decide)
  have dAC := disjoint_of_gauge_ne (fun m hm => (hA.2 m hm).1) (fun m hm => (hC.2 m hm).1) (by decide)
  have dAD := disjoint_of_gauge_ne (fun m hm => (hA.2 m hm).1) (fun m hm => (hD.2 m hm).1) (by decide)
  have dAE := disjoint_of_gauge_ne (fun m hm => (hA.2 m hm).1) (fun m hm => (hE.2 m hm).1) (by decide)
  have dBC := disjoint_of_gauge_ne (fun m hm => (hB.2 m hm).1) (fun m hm => (hC.2 m hm).1) (by decide)
  have dBD := disjoint_of_gauge_ne (fun m hm => (hB.2 m hm).1) (fun m hm => (hD.2 m hm).1) (by decide)
  have dBE := disjoint_of_gauge_ne (fun m hm => (hB.2 m hm).1) (fun m hm => (hE.2 m hm).1) (by decide)
  have dCD := disjoint_of_gauge_ne (fun m hm => (hC.2 m hm).1) (fun m hm => (hD.2 m hm).1) (by decide)
  have dCE := disjoint_of_gauge_ne (fun m hm => (hC.2 m hm).1) (fun m hm => (hE.2 m hm).1) (by decide)
  have dDE := disjoint_of_gauge_ne (fun m hm => (hD.2 m hm).1) (fun m hm => (hE.2 m hm).1) (by decide)
  unfold multiGroupStructuralModels; simp only [List.nodup_append, List.mem_append]
  refine ⟨⟨⟨⟨hA.1, hB.1, fun x hx y hy h => dAB hx (h ▸ hy)⟩, hC.1, fun x hx y hy h => ?_⟩,
      hD.1, fun x hx y hy h => ?_⟩, hE.1, fun x hx y hy h => ?_⟩
  · rcases hx with hx | hx; exact dAC hx (h ▸ hy); exact dBC hx (h ▸ hy)
  · rcases hx with (hx | hx) | hx; exact dAD hx (h ▸ hy); exact dBD hx (h ▸ hy); exact dCD hx (h ▸ hy)
  · rcases hx with ((hx | hx) | hx) | hx
    · exact dAE hx (h ▸ hy)
    · exact dBE hx (h ▸ hy)
    · exact dCE hx (h ▸ hy)
    · exact dDE hx (h ▸ hy)

private lemma multiGroupStructuralModels_invariants :
    ∀ m ∈ multiGroupStructuralModels,
      IsReductiveAnomalyFree m.gauge m.fermions ∧ passesGlobalAnomalyFilter m = true ∧
      40 ≤ descriptionLength m ∧ descriptionLength m ≤ 310 := by
  intro m hm
  simp only [multiGroupStructuralModels, List.mem_append] at hm
  rcases hm with (((hm | hm) | hm) | hm) | hm
  · obtain ⟨_, h1, h2, h3, h4⟩ := sm3Extended_props.2 m hm; exact ⟨h1, h2, h3, by omega⟩
  · obtain ⟨_, h1, h2, h3, h4⟩ := su5Family_props.2 m hm; exact ⟨h1, h2, h3, by omega⟩
  · obtain ⟨_, h1, h2, h3, h4⟩ := so10Family_props.2 m hm; exact ⟨h1, h2, h3, by omega⟩
  · obtain ⟨_, h1, h2, h3, h4⟩ := patiSalamFamily_props.2 m hm; exact ⟨h1, h2, h3, by omega⟩
  · obtain ⟨_, h1, h2, h3, h4⟩ := u1XFamily_props.2 m hm; exact ⟨h1, h2, h3, h4⟩

/-- **Multi-Group, Multi-Generation, & Extended-Scalar Bounded Menu (`360` models; `sizeBound = 310`
is an upper bound on members of this structural menu under `lieModelEncoder`).** -/
def multiGroupStructuralMenu : BoundedLieMenu where
  sizeBound := 310
  models := multiGroupStructuralModels
  nodup := multiGroupStructuralModels_nodup
  allWithinBound m hm := (multiGroupStructuralModels_invariants m hm).2.2.2
  allAnomalyFree m hm := (multiGroupStructuralModels_invariants m hm).1

/-- Every model in `multiGroupStructuralMenu` passes the global-anomaly bordism filter
`passesGlobalAnomalyFilter`. -/
theorem multiGroupStructuralMenu_allGlobalAnomalyFree :
    ∀ m ∈ multiGroupStructuralMenu.models, passesGlobalAnomalyFilter m = true :=
  fun m hm => (multiGroupStructuralModels_invariants m hm).2.1

/-- Sub-menu of `multiGroupStructuralMenu` satisfying the stricter `Spin-ℤ₄` Wang–Wen–Witten
`ℤ₁₆` global anomaly constraint (`passesSpinZ4ModelFilter`). -/
def multiGroupSpinZ4Submenu : BoundedLieMenu where
  sizeBound := multiGroupStructuralMenu.sizeBound
  models := multiGroupStructuralMenu.models.filter passesSpinZ4ModelFilter
  nodup := multiGroupStructuralMenu.nodup.filter _
  allWithinBound m hm := multiGroupStructuralMenu.allWithinBound m (List.mem_filter.mp hm).1
  allAnomalyFree m hm := multiGroupStructuralMenu.allAnomalyFree m (List.mem_filter.mp hm).1

/-- Exact family counts and total count (`48 + 128 + 128 + 32 + 24 = 360`). -/
theorem multiGroupStructuralMenu_family_counts :
    sm3ExtendedModels.length = 48 ∧ su5FamilyModels.length = 128 ∧
    so10FamilyModels.length = 128 ∧ patiSalamFamilyModels.length = 32 ∧
    u1XFamilyModels.length = 24 ∧ multiGroupStructuralMenu.models.length = 360 := by
  have h1 : sm3ExtendedModels.length = 48 := by rw [sm3ExtendedModels, buildFamilyDep_length]; decide
  have h2 : su5FamilyModels.length = 128 := by rw [su5FamilyModels, buildFamilyDep_length]; decide
  have h3 : so10FamilyModels.length = 128 := by rw [so10FamilyModels, buildFamilyDep_length]; decide
  have h4 : patiSalamFamilyModels.length = 32 := by rw [patiSalamFamilyModels, buildFamilyDep_length]; decide
  have h5 : u1XFamilyModels.length = 24 := by rw [u1XFamilyModels, buildFamilyDep_length]; decide
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  change (sm3ExtendedModels ++ su5FamilyModels ++ so10FamilyModels ++ patiSalamFamilyModels ++ u1XFamilyModels).length = 360
  simp only [List.length_append, h1, h2, h3, h4, h5]

/-- **Exact Membership Characterization (`mem_multiGroupMenu_iff`):** a `LieModelSpec` belongs to
`multiGroupStructuralMenu.models` if and only if it is generated by one of the five algorithmic
structural families. -/
theorem mem_multiGroupMenu_iff (m : LieModelSpec) :
    m ∈ multiGroupStructuralMenu.models ↔
      (∃ f ∈ allSM3Fermions, ∃ sc ∈ sm3ScalarSectors, m = ⟨smGroup, 0, f.fermions, [], sc.map SMExtScalarTag.toSpec⟩) ∨
      (∃ p ∈ allSU5Fermions, ∃ sc, List.Sublist sc allSU5Scalars ∧ m = ⟨su5Group, 0, su5FermionsOf p, [], sc.map SU5ScalarTag.toSpec⟩) ∨
      (∃ n ∈ allSO10Gens, ∃ sc, List.Sublist sc allSO10Scalars ∧ sc.length ≤ 3 ∧ m = ⟨so10Group, 0, so10FermionsOf n, [], sc.map SO10ScalarTag.toSpec⟩) ∨
      (∃ n ∈ allPSGens, ∃ sc, List.Sublist sc allPSScalars ∧ m = ⟨patiSalamGroup, 0, psFermionsOf n, [], sc.map PSScalarTag.toSpec⟩) ∨
      (∃ f ∈ allU1XFermions, ∃ sc ∈ u1XScalarSectors, m = ⟨smBmLGroup, 0, f.fermions, [], sc.map f.mkScalar⟩) := by
  change m ∈ multiGroupStructuralModels ↔ _
  simp only [multiGroupStructuralModels, List.mem_append, sm3ExtendedModels, su5FamilyModels,
    so10FamilyModels, patiSalamFamilyModels, u1XFamilyModels, mem_buildFamilyDep_iff,
    su5ScalarSectors, so10ScalarSectors, psScalarSectors, mem_enumSublists_iff,
    mem_enumSublistsUpTo_iff, and_assoc, or_assoc]

/-- **Strict Kraft-Sum Bound, Positive `remainingAlpha`, & Infinite-Tail Union Bound** for
`multiGroupStructuralMenu` under `lieModelEncoder`. -/
theorem multiGroupStructuralMenu_kraft_and_remainingAlpha :
    (multiGroupStructuralMenu.models.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum < 1 ∧
    0 < remainingAlpha preRegisteredAlpha multiGroupStructuralMenu.models ∧
    remainingAlpha preRegisteredAlpha multiGroupStructuralMenu.models < preRegisteredAlpha ∧
    (∀ ext : List LieModelSpec, ext.Nodup → multiGroupStructuralMenu.models.Disjoint ext →
      (ext.map (modelAlphaShare preRegisteredAlpha)).sum ≤
        remainingAlpha preRegisteredAlpha multiGroupStructuralMenu.models ∧
      ((multiGroupStructuralMenu.models ++ ext).map (modelAlphaShare preRegisteredAlpha)).sum ≤
        preRegisteredAlpha) := by
  have hcard : multiGroupStructuralMenu.models.length = 360 :=
    multiGroupStructuralMenu_family_counts.2.2.2.2.2
  have hne : multiGroupStructuralMenu.models ≠ [] := fun h => by simp [h] at hcard
  exact kraft_and_remainingAlpha_of_minDescLen multiGroupStructuralMenu.nodup 40
    (fun m hm => (multiGroupStructuralModels_invariants m hm).2.2.1) hne (by rw [hcard]; norm_num)

/-- Representative 3-gen Pati–Salam realistic model (`3 × ((4,2,1) + (4̄,1,2)) + (1,2,2) + (10,1,3) + (15,1,1)`). -/
def psRealistic3GenModel : LieModelSpec :=
  ⟨patiSalamGroup, 0, psFermionsOf 3, [], [PSScalarTag.s122.toSpec, PSScalarTag.s1013.toSpec, PSScalarTag.s1511.toSpec]⟩

/-- Representative 3-gen SM + complete 2-loop Zee–Babu scalar pair `h⁺(1,1,+1) + k⁺⁺(1,1,+2)`. -/
def sm3GenZeeBabuModel : LieModelSpec :=
  ⟨smGroup, 0, sm3GenFermions, [],
   [smHiggs, SMExtScalarTag.zeeBabuH.toSpec, SMExtScalarTag.zeeBabuK.toSpec]⟩

/-- Representative 3-gen SM + colored leptoquark `S_1 = (3̄, 1, 1/3)`. -/
def sm3GenLeptoquarkModel : LieModelSpec :=
  ⟨smGroup, 0, sm3GenFermions, [], [smHiggs, SMExtScalarTag.leptoquarkS1.toSpec]⟩

/-- **Non-Vacuity & Benchmark Verification Suite:**
1. Representative benchmarks from all five families belong to `multiGroupStructuralMenu` with
   verified computable `descriptionLength ≤ 310`;
2. Concrete perturbative and global anomalous decoys (`SU(5)` `5̄` alone, odd-doublet `SU(2)`,
   odd-fundamental `Sp(4)`, SM without leptons) are strictly excluded;
3. Non-16-plet `Spin-ℤ₄` spectra (`sm3GenModel`, `su5Broken3Gen`) are excluded from
   `multiGroupSpinZ4Submenu`, while `sm3Gen3NuRModel`, `sm3Gen3NuRDiracModel`, `so10Realistic3Gen`,
   `su5Broken3NuR3Gen`, and `psRealistic3GenModel` pass. -/
theorem multiGroupMenu_benchmarks_and_decoys_verified :
    (sm3GenModel ∈ multiGroupStructuralMenu.models ∧
     sm3Gen3NuRModel ∈ multiGroupStructuralMenu.models ∧
     sm3GenZeeBabuModel ∈ multiGroupStructuralMenu.models ∧
     sm3GenLeptoquarkModel ∈ multiGroupStructuralMenu.models ∧
     sm3Gen3NuRDiracModel ∈ multiGroupStructuralMenu.models ∧
     su5MinimalModel ∈ multiGroupStructuralMenu.models ∧
     su5Broken3Gen ∈ multiGroupStructuralMenu.models ∧
     su5Broken3NuR3Gen ∈ multiGroupStructuralMenu.models ∧
     so10Realistic3Gen ∈ multiGroupStructuralMenu.models ∧
     so10Realistic210_3Gen ∈ multiGroupStructuralMenu.models ∧
     so10Witten3Gen ∈ multiGroupStructuralMenu.models ∧
     psRealistic3GenModel ∈ multiGroupStructuralMenu.models) ∧
    (anomalousSU5FiveBarDecoy ∉ multiGroupStructuralMenu.models ∧
     anomalousSU2WittenDecoy ∉ multiGroupStructuralMenu.models ∧
     anomalousSp4WittenDecoy ∉ multiGroupStructuralMenu.models ∧
     anomalousSMNoLeptonDecoy ∉ multiGroupStructuralMenu.models ∧
     ¬ IsReductiveAnomalyFree anomalousSU5FiveBarDecoy.gauge anomalousSU5FiveBarDecoy.fermions) ∧
    (sm3GenModel ∉ multiGroupSpinZ4Submenu.models ∧
     su5Broken3Gen ∉ multiGroupSpinZ4Submenu.models ∧
     sm3Gen3NuRModel ∈ multiGroupSpinZ4Submenu.models ∧
     sm3Gen3NuRDiracModel ∈ multiGroupSpinZ4Submenu.models ∧
     su5Broken3NuR3Gen ∈ multiGroupSpinZ4Submenu.models ∧
     so10Realistic3Gen ∈ multiGroupSpinZ4Submenu.models ∧
     psRealistic3GenModel ∈ multiGroupSpinZ4Submenu.models) ∧
    (descriptionLength sm3GenZeeBabuModel ≤ 310 ∧
     descriptionLength sm3GenLeptoquarkModel ≤ 310 ∧
     descriptionLength psRealistic3GenModel ≤ 310) := by
  have hAnom5 : ¬ IsReductiveAnomalyFree anomalousSU5FiveBarDecoy.gauge anomalousSU5FiveBarDecoy.fermions := by
    decide +kernel
  have hDec1 : anomalousSU5FiveBarDecoy ∉ multiGroupStructuralMenu.models := fun hm =>
    hAnom5 (multiGroupStructuralMenu.allAnomalyFree _ hm)
  have hDec2 : anomalousSU2WittenDecoy ∉ multiGroupStructuralMenu.models := fun hm => by
    have h := multiGroupStructuralMenu_allGlobalAnomalyFree _ hm
    have hF : passesGlobalAnomalyFilter anomalousSU2WittenDecoy = false := global_anomaly_filter_witnesses.1.1
    rw [hF] at h; cases h
  have hDec3 : anomalousSp4WittenDecoy ∉ multiGroupStructuralMenu.models := fun hm => by
    have h := multiGroupStructuralMenu_allGlobalAnomalyFree _ hm
    have hF : passesGlobalAnomalyFilter anomalousSp4WittenDecoy = false := global_anomaly_filter_witnesses.1.2.2.1
    rw [hF] at h; cases h
  have hDec4 : anomalousSMNoLeptonDecoy ∉ multiGroupStructuralMenu.models := fun hm => by
    have h := multiGroupStructuralMenu_allGlobalAnomalyFree _ hm
    have hF : passesGlobalAnomalyFilter anomalousSMNoLeptonDecoy = false := global_anomaly_filter_witnesses.1.2.2.2.2.1
    rw [hF] at h; cases h
  have hMem :
      sm3GenModel ∈ multiGroupStructuralMenu.models ∧
      sm3Gen3NuRModel ∈ multiGroupStructuralMenu.models ∧
      sm3GenZeeBabuModel ∈ multiGroupStructuralMenu.models ∧
      sm3GenLeptoquarkModel ∈ multiGroupStructuralMenu.models ∧
      sm3Gen3NuRDiracModel ∈ multiGroupStructuralMenu.models ∧
      su5MinimalModel ∈ multiGroupStructuralMenu.models ∧
      su5Broken3Gen ∈ multiGroupStructuralMenu.models ∧
      su5Broken3NuR3Gen ∈ multiGroupStructuralMenu.models ∧
      so10Realistic3Gen ∈ multiGroupStructuralMenu.models ∧
      so10Realistic210_3Gen ∈ multiGroupStructuralMenu.models ∧
      so10Witten3Gen ∈ multiGroupStructuralMenu.models ∧
      psRealistic3GenModel ∈ multiGroupStructuralMenu.models := by
    refine ⟨(mem_multiGroupMenu_iff _).mpr (Or.inl ⟨.sm3_0, by decide, [.higgs], by decide, rfl⟩),
      (mem_multiGroupMenu_iff _).mpr (Or.inl ⟨.sm3_3, by decide, [.higgs], by decide, rfl⟩),
      (mem_multiGroupMenu_iff _).mpr (Or.inl ⟨.sm3_0, by decide, [.higgs, .zeeBabuH, .zeeBabuK], by decide, rfl⟩),
      (mem_multiGroupMenu_iff _).mpr (Or.inl ⟨.sm3_0, by decide, [.higgs, .leptoquarkS1], by decide, rfl⟩),
      (mem_multiGroupMenu_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.univ 1 0 1, by decide, [.higgs], by decide, rfl⟩)))),
      (mem_multiGroupMenu_iff _).mpr (Or.inr (Or.inl ⟨(1, 0), by decide, [.s5], by decide, rfl⟩)),
      (mem_multiGroupMenu_iff _).mpr (Or.inr (Or.inl ⟨(3, 0), by decide, [.s5, .s24], by decide, rfl⟩)),
      (mem_multiGroupMenu_iff _).mpr (Or.inr (Or.inl ⟨(3, 3), by decide, [.s5, .s24], by decide, rfl⟩)),
      (mem_multiGroupMenu_iff _).mpr (Or.inr (Or.inr (Or.inl ⟨3, by decide, [.s10, .s126b, .s45], by decide, by decide, rfl⟩))),
      (mem_multiGroupMenu_iff _).mpr (Or.inr (Or.inr (Or.inl ⟨3, by decide, [.s10, .s126b, .s210], by decide, by decide, rfl⟩))),
      (mem_multiGroupMenu_iff _).mpr (Or.inr (Or.inr (Or.inl ⟨3, by decide, [.s10, .s16, .s45], by decide, by decide, rfl⟩))),
      (mem_multiGroupMenu_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, by decide, [.s122, .s1013, .s1511], by decide, rfl⟩))))⟩
  refine ⟨hMem, ⟨hDec1, hDec2, hDec3, hDec4, hAnom5⟩,
    ⟨fun hm => by have := (List.mem_filter.mp hm).2; revert this; decide +kernel,
     fun hm => by have := (List.mem_filter.mp hm).2; revert this; decide +kernel,
     List.mem_filter.mpr ⟨hMem.2.1, by decide +kernel⟩,
     List.mem_filter.mpr ⟨hMem.2.2.2.2.1, by decide +kernel⟩,
     List.mem_filter.mpr ⟨hMem.2.2.2.2.2.2.2.1, by decide +kernel⟩,
     List.mem_filter.mpr ⟨hMem.2.2.2.2.2.2.2.2.1, by decide +kernel⟩,
     List.mem_filter.mpr ⟨hMem.2.2.2.2.2.2.2.2.2.2.2, by decide +kernel⟩⟩,
    ⟨multiGroupStructuralMenu.allWithinBound _ hMem.2.2.1,
     multiGroupStructuralMenu.allWithinBound _ hMem.2.2.2.1,
     multiGroupStructuralMenu.allWithinBound _ hMem.2.2.2.2.2.2.2.2.2.2.2⟩⟩

end EverythingIsALie.Foundations.Occam