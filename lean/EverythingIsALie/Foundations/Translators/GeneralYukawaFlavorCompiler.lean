/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import EverythingIsALie.Foundations.Translators.QuarkYukawaArbitraryGenCompiler
import EverythingIsALie.Foundations.Translators.LeptonSeesawArbitraryGenCompiler
import EverythingIsALie.Gauge.StandardModel.CertifiedReductiveEnumerator

/-!
# General Gauge-Invariant Yukawa Operator & Flavor-Orbit Parameter Compiler

Structural compiler taking an arbitrary chiral fermion + scalar gauge spectrum (compatible with
`CertifiedReductiveEnumerator`) to:
1. Renormalizable Yukawa and Majorana operators (`compileYukawaOperators`), proved sound for
   arbitrary spectra and complete with respect to its trilinear singlet screen (exact
   Clebsch–Gordan for `SU(2)`, Schur bilinear and Pieri rules when at least one leg is trivial,
   fundamental, or antifundamental for `SU(n ≥ 3)`, and Schur bilinear reduction when one leg is
   trivial for other simple factors), with exact compilations for 1-Higgs SM, SM + `ν_R`,
   Type-I / Type-II / general 2HDM, and minimal `SU(5)`.
2. The multi-species coupling space `YukawaCouplingSpace`, flavor Lie algebra
   `FlavorLieAlg n := ∀ s, SkewHermitian (n s)` (`⨁_s u(n_s)`), linearized flavor tangent map
   `flavorTangentAct`, exact orbit-stabilizer theorem, and `U(1)` stabilizer criterion.
3. General smooth and linear flavor-invariant quotient bounds on `Foundations.Parameters.paramsOn` /
   `Foundations.Parameters.predictionsOn` / Lebesgue measure zero, plus exact compiled parameter counts for
   arbitrary-`N_g` SM quarks (`N_g^2 + 1`), arbitrary-`(N_g, N_R)` Type-I seesaw (`2 N_g N_R + N_R`),
   general 2HDM quarks (`5 N_g^2 + 1`, exact `+4 N_g^2` jump over Type-I/II), and minimal `SU(5)`
   (`N_g^2 + N_g`, `12` at `N_g = 3`, with full output-side `paramsOn ≤ N_g^2 + N_g` bound).
-/

open MeasureTheory Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise
open EverythingIsALie.Gauge.CertifiedReductive

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.Parameters
/-! ## 1. Executable Gauge-Invariant Yukawa Operator Generator -/

/-- Reductive gauge group augmented with `numZ2` discrete `ℤ₂` parities. -/
structure YukawaSymmetry where
  gauge : ReductiveGroup
  numZ2 : ℕ := 0
  deriving DecidableEq, Repr
/-- Chiral left-handed fermion species with `nGen` generations, gauge reps, `U(1)^r` and `ℤ₂` charges. -/
structure ChiralSpecies (G : YukawaSymmetry) where
  name : String
  nGen : ℕ
  reps : Fin G.gauge.simpleFactors.length → HighestWeight
  u1Charges : Fin G.gauge.numU1 → ℚ
  z2Charges : Fin G.numZ2 → Bool := fun _ => false
/-- Real or complex scalar species with gauge reps, `U(1)^r` charges, and `ℤ₂` parities. -/
structure ScalarSpecies (G : YukawaSymmetry) where
  name : String
  isReal : Bool
  reps : Fin G.gauge.simpleFactors.length → HighestWeight
  u1Charges : Fin G.gauge.numU1 → ℚ
  z2Charges : Fin G.numZ2 → Bool := fun _ => false
/-- Lift a `ChiralMultiplet` from `CertifiedReductiveEnumerator` into a `ChiralSpecies`. -/
def chiralMultipletToSpecies {G : ReductiveGroup} (name : String) (nGen : ℕ) (m : ChiralMultiplet G) :
    ChiralSpecies ⟨G, 0⟩ := ⟨name, nGen, m.reps, fun a => (m.u1Charges a : ℚ), Fin.elim0⟩
/-- Scalar insertion in a renormalizable fermion bilinear: bare mass, `φ_idx`, or `φ_idx†`. -/
inductive ScalarRef where | bare | scalar (idx : ℕ) | scalarConj (idx : ℕ) deriving DecidableEq, Repr
/-- Compiled gauge-invariant renormalizable Yukawa or bare Majorana operator. -/
structure YukawaTerm where
  leftIdx : ℕ
  rightIdx : ℕ
  scalarRef : ScalarRef
  deriving DecidableEq, Repr

def suNormalizeList (n : ℕ) (q : List ℕ) : List ℕ := let mn := q.getD (n - 1) 0; q.map (· - mn)
def suNormPart (n : ℕ) (lam : HighestWeight) : List ℕ := suNormalizeList n ((List.range n).map fun i => ratToNat (lam.getD i 0))
def suDynkinLabels (n : ℕ) (lam : HighestWeight) : List ℕ := let p := suNormPart n lam; (List.range (n - 1)).map fun i => p.getD i 0 - p.getD (i + 1) 0
def suPartFromDynkin (n : ℕ) (d : List ℕ) : List ℕ := (List.range n).map fun i => (d.drop i).sum
def suConjPart (n : ℕ) (lam : HighestWeight) : List ℕ := suPartFromDynkin n (suDynkinLabels n lam).reverse

/-- Conjugate highest weight (`SU(n)` reverses Dynkin labels; `SO(4k+2)` flips last coordinate). -/
def conjHighestWeight (F : SimpleFactor) (lam : HighestWeight) : HighestWeight := match F with
  | .su n => (suConjPart n lam).map fun m => (m : ℚ)
  | .so n =>
    let w := normWeight (posRootsOf (.so n)) lam
    if n % 4 == 2 then (List.range w.length).map fun i => if i + 1 == w.length then -(w.getD i 0) else w.getD i 0 else w
  | _ => normWeight (posRootsOf F) lam

def suPieriAdd (n : ℕ) (p : List ℕ) : List (List ℕ) :=
  (List.range n).filterMap fun i => if i == 0 || p.getD i 0 < p.getD (i - 1) 0 then
    some (suNormalizeList n ((List.range n).map fun j => p.getD j 0 + if j == i then 1 else 0)) else none
def suPieriRemove (n : ℕ) (p : List ℕ) : List (List ℕ) :=
  (List.range n).filterMap fun i => if i == n - 1 || p.getD (i + 1) 0 < p.getD i 0 then
    some (suNormalizeList n ((List.range n).map fun j => p.getD j 0 + if j == i then 0 else 1)) else none

/-- Non-Abelian singlet screen for `r₁ ⊗ r₂ ⊗ r₃ ⊃ 1` on a simple Lie factor:
exact Clebsch–Gordan for `SU(2)`, Schur bilinear + Pieri rules for `SU(n ≥ 3)` when at least one
leg is trivial, fundamental, or antifundamental, and Schur bilinear reduction for other simple
factors when at least one leg is trivial. Sound in general; higher-representation non-trivial
trilinears (such as `SO(10)` `16·16·10_H`, `E₆` `27·27·27`, or `SU(3)` `8·8·8`) return `false`. -/
def factorHasTrilinearSinglet (F : SimpleFactor) (r1 r2 r3 : HighestWeight) : Bool := match F with
  | .su 2 =>
    let a1 := (suDynkinLabels 2 r1).getD 0 0; let a2 := (suDynkinLabels 2 r2).getD 0 0; let a3 := (suDynkinLabels 2 r3).getD 0 0
    (a1 + a2 + a3) % 2 == 0 && a1 ≤ a2 + a3 && a2 ≤ a1 + a3 && a3 ≤ a1 + a2
  | .su n =>
    let p1 := suNormPart n r1; let p2 := suNormPart n r2; let p3 := suNormPart n r3
    let z := List.replicate n 0; let fnd := suNormPart n hwSUFund; let afnd := suNormPart n (hwSUAntifund n)
    if p3 == z then suConjPart n r1 == p2 else if p1 == z then suConjPart n r2 == p3 else if p2 == z then suConjPart n r1 == p3
    else if p3 == fnd then (suPieriAdd n p1).contains (suConjPart n r2) else if p3 == afnd then (suPieriRemove n p1).contains (suConjPart n r2)
    else if p1 == fnd then (suPieriAdd n p2).contains (suConjPart n r3) else if p1 == afnd then (suPieriRemove n p2).contains (suConjPart n r3)
    else if p2 == fnd then (suPieriAdd n p1).contains (suConjPart n r3) else if p2 == afnd then (suPieriRemove n p1).contains (suConjPart n r3) else false
  | _ =>
    let pos := posRootsOf F; let z := List.replicate (ambientDim pos) (0 : ℚ)
    let w1 := normWeight pos r1; let w2 := normWeight pos r2; let w3 := normWeight pos r3
    if w3 == z then conjHighestWeight F r1 == w2 else if w1 == z then conjHighestWeight F r2 == w3 else if w2 == z then conjHighestWeight F r1 == w3 else false

def scalarRefRep {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) (sr : ScalarRef)
    (f : Fin G.gauge.simpleFactors.length) : HighestWeight := match sr with
  | .bare => hwTrivial | .scalar s => match scalars[s]? with | some φ => φ.reps f | none => hwTrivial
  | .scalarConj s => match scalars[s]? with | some φ => conjHighestWeight G.gauge.simpleFactors[f] (φ.reps f) | none => hwTrivial
def scalarRefU1 {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) (sr : ScalarRef) (a : Fin G.gauge.numU1) : ℚ := match sr with
  | .bare => 0 | .scalar s => match scalars[s]? with | some φ => φ.u1Charges a | none => 0
  | .scalarConj s => match scalars[s]? with | some φ => -(φ.u1Charges a) | none => 0
def scalarRefZ2 {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) (sr : ScalarRef) (z : Fin G.numZ2) : Bool := match sr with
  | .bare => false | .scalar s | .scalarConj s => match scalars[s]? with | some φ => φ.z2Charges z | none => false

/-- Concrete decidable gauge-invariance predicate for a fermion bilinear + optional scalar. -/
def IsGaugeInvariantYukawa {G : YukawaSymmetry} (fermions : List (ChiralSpecies G))
    (scalars : List (ScalarSpecies G)) (t : YukawaTerm) : Prop :=
  match fermions[t.leftIdx]?, fermions[t.rightIdx]? with
  | some f1, some f2 =>
    (∀ a : Fin G.gauge.numU1, f1.u1Charges a + f2.u1Charges a + scalarRefU1 scalars t.scalarRef a = 0) ∧
    (∀ z : Fin G.numZ2, xor (xor (f1.z2Charges z) (f2.z2Charges z)) (scalarRefZ2 scalars t.scalarRef z) = false) ∧
    (∀ i : Fin G.gauge.simpleFactors.length,
      factorHasTrilinearSinglet G.gauge.simpleFactors[i] (f1.reps i) (f2.reps i) (scalarRefRep scalars t.scalarRef i) = true)
  | _, _ => False

instance {G : YukawaSymmetry} (fermions : List (ChiralSpecies G)) (scalars : List (ScalarSpecies G)) (t : YukawaTerm) :
    Decidable (IsGaugeInvariantYukawa fermions scalars t) := by
  unfold IsGaugeInvariantYukawa; cases fermions[t.leftIdx]? <;> cases fermions[t.rightIdx]? <;> infer_instance
def IsValidScalarRef {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) : ScalarRef → Prop
  | .bare => True | .scalar s => s < scalars.length | .scalarConj s => ∃ hs : s < scalars.length, (scalars[s]).isReal = false
def IsValidCompiledYukawa {G : YukawaSymmetry} (fermions : List (ChiralSpecies G)) (scalars : List (ScalarSpecies G)) (t : YukawaTerm) : Prop :=
  t.leftIdx < fermions.length ∧ t.rightIdx < fermions.length ∧ t.leftIdx ≤ t.rightIdx ∧
  IsValidScalarRef scalars t.scalarRef ∧ IsGaugeInvariantYukawa fermions scalars t
def candidateScalarRefs {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) : List ScalarRef :=
  ScalarRef.bare :: (List.range scalars.length).flatMap fun s =>
    match scalars[s]? with | some φ => if φ.isReal then [.scalar s] else [.scalar s, .scalarConj s] | none => []
/-- Executable gauge-invariant Yukawa/Majorana operator enumerator. -/
def compileYukawaOperators {G : YukawaSymmetry} (fermions : List (ChiralSpecies G)) (scalars : List (ScalarSpecies G)) : List YukawaTerm :=
  (List.range fermions.length).flatMap fun i => (List.range fermions.length).flatMap fun j =>
    if i ≤ j then (candidateScalarRefs scalars).filterMap fun sr =>
      if IsGaugeInvariantYukawa fermions scalars ⟨i, j, sr⟩ then some ⟨i, j, sr⟩ else none else []

private lemma mem_candidateScalarRefs_iff {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) (sr : ScalarRef) :
    sr ∈ candidateScalarRefs scalars ↔ IsValidScalarRef scalars sr := by
  simp only [candidateScalarRefs, List.mem_cons, List.mem_flatMap, List.mem_range]; cases sr with
  | bare => simp [IsValidScalarRef]
  | scalar s =>
    refine ⟨?_, fun hs => Or.inr ⟨s, hs, by rw [List.getElem?_eq_getElem hs]; by_cases hr : (scalars[s]).isReal <;> simp [hr]⟩⟩
    rintro (h | ⟨k, hk, hmem⟩); · cases h
    rw [List.getElem?_eq_getElem hk] at hmem; by_cases hr : (scalars[k]).isReal <;> simp [hr] at hmem <;> subst hmem <;> exact hk
  | scalarConj s =>
    refine ⟨?_, fun ⟨hs, hnr⟩ => Or.inr ⟨s, hs, by rw [List.getElem?_eq_getElem hs]; simp [hnr]⟩⟩
    rintro (h | ⟨k, hk, hmem⟩); · cases h
    rw [List.getElem?_eq_getElem hk] at hmem; by_cases hr : (scalars[k]).isReal <;> simp [hr] at hmem; subst hmem; exact ⟨hk, by simpa using hr⟩

/-- **Exact Equivalence of `compileYukawaOperators` with `IsValidCompiledYukawa`:**
sound for arbitrary spectra, and complete whenever each simple factor's trilinear is covered by
`factorHasTrilinearSinglet` (some leg trivial or `(anti)fundamental` for `SU(n ≥ 3)`, or trivial
for other simple factors). -/
theorem mem_compileYukawaOperators_iff {G : YukawaSymmetry} (fermions : List (ChiralSpecies G))
    (scalars : List (ScalarSpecies G)) (t : YukawaTerm) :
    t ∈ compileYukawaOperators fermions scalars ↔ IsValidCompiledYukawa fermions scalars t := by
  rcases t with ⟨i, j, sr⟩; simp only [compileYukawaOperators, List.mem_flatMap, List.mem_range, IsValidCompiledYukawa]; constructor
  · rintro ⟨i', hi', j', hj', hmem⟩; split_ifs at hmem with hij
    · rcases List.mem_filterMap.mp hmem with ⟨sr', hsr', hsome⟩
      by_cases hinv : IsGaugeInvariantYukawa fermions scalars ⟨i', j', sr'⟩
      · simp only [hinv, ↓reduceIte, Option.some.injEq] at hsome; cases hsome
        exact ⟨hi', hj', hij, (mem_candidateScalarRefs_iff scalars sr).mp hsr', hinv⟩
      · simp [hinv] at hsome
    · cases hmem
  · rintro ⟨hi, hj, hij, hsr, hinv⟩
    exact ⟨i, hi, j, hj, by simp only [hij, ↓reduceIte, List.mem_filterMap]; exact ⟨sr, (mem_candidateScalarRefs_iff scalars sr).mpr hsr, by simp [hinv]⟩⟩

/-- Gauge-invariant Yukawa compilation is independent of generation multiplicities `nGen`. -/
theorem compileYukawaOperators_eq_zero_nGen {G : YukawaSymmetry} (fermions : List (ChiralSpecies G)) (scalars : List (ScalarSpecies G)) :
    compileYukawaOperators fermions scalars = compileYukawaOperators (fermions.map fun s => { s with nGen := 0 }) scalars := by
  have hInv : ∀ t, IsGaugeInvariantYukawa (fermions.map fun s => { s with nGen := 0 }) scalars t ↔ IsGaugeInvariantYukawa fermions scalars t := fun t => by
    unfold IsGaugeInvariantYukawa; rw [List.getElem?_map, List.getElem?_map]; cases fermions[t.leftIdx]? <;> cases fermions[t.rightIdx]? <;> rfl
  unfold compileYukawaOperators; rw [List.length_map]; congr 1; funext i; congr 1; funext j; split_ifs <;> [ (congr 1; funext sr; simp only [hInv]); rfl ]

/-! ### Exact Compiled Benchmark Spectra (SM, SM + `ν_R`, Type-I/II/General 2HDM, Minimal `SU(5)`) -/

abbrev smYukSym : YukawaSymmetry := ⟨smGroup, 0⟩
abbrev twoHDMZ2Sym : YukawaSymmetry := ⟨smGroup, 1⟩
abbrev su5YukSym : YukawaSymmetry := ⟨su5Group, 0⟩

def smFermions (N_g : ℕ) : List (ChiralSpecies smYukSym) :=
  [ ⟨"Q", N_g, ![hwSUFund, hwSUFund], ![1 / 6], Fin.elim0⟩, ⟨"u_c", N_g, ![hwSUAntifund 3, hwTrivial], ![-2 / 3], Fin.elim0⟩,
    ⟨"d_c", N_g, ![hwSUAntifund 3, hwTrivial], ![1 / 3], Fin.elim0⟩, ⟨"L", N_g, ![hwTrivial, hwSUFund], ![-1 / 2], Fin.elim0⟩,
    ⟨"e_c", N_g, ![hwTrivial, hwTrivial], ![1], Fin.elim0⟩ ]
def smNuRFermions (N_g N_R : ℕ) : List (ChiralSpecies smYukSym) := smFermions N_g ++ [⟨"nu_c", N_R, ![hwTrivial, hwTrivial], ![0], Fin.elim0⟩]
def smScalars : List (ScalarSpecies smYukSym) := [⟨"H", false, ![hwTrivial, hwSUFund], ![1 / 2], Fin.elim0⟩]
def twoHDMGeneralScalars : List (ScalarSpecies smYukSym) :=
  [⟨"H1", false, ![hwTrivial, hwSUFund], ![1 / 2], Fin.elim0⟩, ⟨"H2", false, ![hwTrivial, hwSUFund], ![1 / 2], Fin.elim0⟩]
def twoHDMFermionsZ2 (N_g : ℕ) (zD zE : Bool) : List (ChiralSpecies twoHDMZ2Sym) :=
  [ ⟨"Q", N_g, ![hwSUFund, hwSUFund], ![1 / 6], ![false]⟩, ⟨"u_c", N_g, ![hwSUAntifund 3, hwTrivial], ![-2 / 3], ![false]⟩,
    ⟨"d_c", N_g, ![hwSUAntifund 3, hwTrivial], ![1 / 3], ![zD]⟩, ⟨"L", N_g, ![hwTrivial, hwSUFund], ![-1 / 2], ![false]⟩,
    ⟨"e_c", N_g, ![hwTrivial, hwTrivial], ![1], ![zE]⟩ ]
abbrev twoHDMFermionsTypeI (N_g : ℕ) := twoHDMFermionsZ2 N_g false false
abbrev twoHDMFermionsTypeII (N_g : ℕ) := twoHDMFermionsZ2 N_g true true
def twoHDMZ2Scalars : List (ScalarSpecies twoHDMZ2Sym) :=
  [⟨"H1", false, ![hwTrivial, hwSUFund], ![1 / 2], ![true]⟩, ⟨"H2", false, ![hwTrivial, hwSUFund], ![1 / 2], ![false]⟩]
def su5Fermions (N_g : ℕ) : List (ChiralSpecies su5YukSym) :=
  [⟨"10", N_g, ![hwSUAntisym2], Fin.elim0, Fin.elim0⟩, ⟨"5bar", N_g, ![hwSUAntifund 5], Fin.elim0, Fin.elim0⟩]
def su5Scalars : List (ScalarSpecies su5YukSym) := [⟨"5_H", false, ![hwSUFund], Fin.elim0, Fin.elim0⟩]

/-- **Exact Operator Compilation Theorem:** 1-Higgs SM (`3` Yukawas), SM + `ν_R` (`4` Yukawas + `M_R`),
Type-I vs Type-II 2HDM (`ℤ₂` doublet selection), general 2HDM (`6` Yukawas), and minimal `SU(5)`
(`10·10·5_H` symmetric + `10·5̄·5̄_H` Dirac). -/
theorem compiled_benchmark_operators (N_g N_R : ℕ) :
    compileYukawaOperators (smFermions N_g) smScalars = [⟨0, 1, .scalar 0⟩, ⟨0, 2, .scalarConj 0⟩, ⟨3, 4, .scalarConj 0⟩] ∧
    compileYukawaOperators (smNuRFermions N_g N_R) smScalars =
      [⟨0, 1, .scalar 0⟩, ⟨0, 2, .scalarConj 0⟩, ⟨3, 4, .scalarConj 0⟩, ⟨3, 5, .scalar 0⟩, ⟨5, 5, .bare⟩] ∧
    compileYukawaOperators (twoHDMFermionsTypeI N_g) twoHDMZ2Scalars = [⟨0, 1, .scalar 1⟩, ⟨0, 2, .scalarConj 1⟩, ⟨3, 4, .scalarConj 1⟩] ∧
    compileYukawaOperators (twoHDMFermionsTypeII N_g) twoHDMZ2Scalars = [⟨0, 1, .scalar 1⟩, ⟨0, 2, .scalarConj 0⟩, ⟨3, 4, .scalarConj 0⟩] ∧
    compileYukawaOperators (smFermions N_g) twoHDMGeneralScalars =
      [⟨0, 1, .scalar 0⟩, ⟨0, 1, .scalar 1⟩, ⟨0, 2, .scalarConj 0⟩, ⟨0, 2, .scalarConj 1⟩, ⟨3, 4, .scalarConj 0⟩, ⟨3, 4, .scalarConj 1⟩] ∧
    compileYukawaOperators (su5Fermions N_g) su5Scalars = [⟨0, 0, .scalar 0⟩, ⟨0, 1, .scalarConj 0⟩] :=
  ⟨by rw [compileYukawaOperators_eq_zero_nGen]; change compileYukawaOperators (smFermions 0) smScalars = _; decide +kernel,
   by rw [compileYukawaOperators_eq_zero_nGen]; change compileYukawaOperators (smNuRFermions 0 0) smScalars = _; decide +kernel,
   by rw [compileYukawaOperators_eq_zero_nGen]; change compileYukawaOperators (twoHDMFermionsTypeI 0) twoHDMZ2Scalars = _; decide +kernel,
   by rw [compileYukawaOperators_eq_zero_nGen]; change compileYukawaOperators (twoHDMFermionsTypeII 0) twoHDMZ2Scalars = _; decide +kernel,
   by rw [compileYukawaOperators_eq_zero_nGen]; change compileYukawaOperators (smFermions 0) twoHDMGeneralScalars = _; decide +kernel,
   by rw [compileYukawaOperators_eq_zero_nGen]; change compileYukawaOperators (su5Fermions 0) su5Scalars = _; decide +kernel⟩

/-! ## 2. General Multi-Species Flavor-Orbit Tangent Compiler -/
noncomputable section

inductive CouplingSpec (k : ℕ) where | dirac (i j : Fin k) | majorana (i : Fin k) deriving DecidableEq, Repr
def compileCouplingSpecs {G : YukawaSymmetry} (k : ℕ) (fermions : List (ChiralSpecies G)) (scalars : List (ScalarSpecies G)) : List (CouplingSpec k) :=
  (compileYukawaOperators fermions scalars).filterMap fun t =>
    if h1 : t.leftIdx < k then if h2 : t.rightIdx < k then
      some (if t.leftIdx = t.rightIdx then .majorana ⟨t.leftIdx, h1⟩ else .dirac ⟨t.leftIdx, h1⟩ ⟨t.rightIdx, h2⟩)
    else none else none
abbrev CouplingFactor {k : ℕ} (n : Fin k → ℕ) : CouplingSpec k → Type
  | .dirac i j => Matrix (Fin (n i)) (Fin (n j)) ℂ | .majorana i => SymComplexMat (n i)
instance instNormedAddCommGroupCouplingFactor {k : ℕ} (n : Fin k → ℕ) (s : CouplingSpec k) : NormedAddCommGroup (CouplingFactor n s) :=
  match s with | .dirac i j => inferInstanceAs (NormedAddCommGroup (Matrix (Fin (n i)) (Fin (n j)) ℂ)) | .majorana i => inferInstanceAs (NormedAddCommGroup (SymComplexMat (n i)))
instance instNormedSpaceCouplingFactor {k : ℕ} (n : Fin k → ℕ) (s : CouplingSpec k) : NormedSpace ℝ (CouplingFactor n s) :=
  match s with | .dirac i j => inferInstanceAs (NormedSpace ℝ (Matrix (Fin (n i)) (Fin (n j)) ℂ)) | .majorana i => inferInstanceAs (NormedSpace ℝ (SymComplexMat (n i)))
instance instFiniteDimensionalCouplingFactor {k : ℕ} (n : Fin k → ℕ) (s : CouplingSpec k) : FiniteDimensional ℝ (CouplingFactor n s) :=
  match s with | .dirac i j => inferInstanceAs (FiniteDimensional ℝ (Matrix (Fin (n i)) (Fin (n j)) ℂ)) | .majorana i => inferInstanceAs (FiniteDimensional ℝ (SymComplexMat (n i)))
abbrev YukawaCouplingSpace {k m : ℕ} (n : Fin k → ℕ) (specs : Fin m → CouplingSpec k) : Type := ∀ a : Fin m, CouplingFactor n (specs a)
abbrev FlavorGroup {k : ℕ} (n : Fin k → ℕ) : Type := ∀ s : Fin k, Matrix.unitaryGroup (Fin (n s)) ℂ
abbrev FlavorLieAlg {k : ℕ} (n : Fin k → ℕ) : Type := ∀ s : Fin k, SkewHermitian (n s)
def couplingRealDim {k : ℕ} (n : Fin k → ℕ) : CouplingSpec k → ℕ | .dirac i j => 2 * n i * n j | .majorana i => n i * (n i + 1)

private lemma finrank_R_C' : Module.finrank ℝ ℂ = 2 := by rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq]; simp [Module.finrank_prod]
private lemma finrank_R_mat' (m n : ℕ) : Module.finrank ℝ (Matrix (Fin m) (Fin n) ℂ) = 2 * m * n := by
  change Module.finrank ℝ (Fin m → Fin n → ℂ) = _; simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, finrank_R_C']; ring
theorem finrank_couplingFactor {k : ℕ} (n : Fin k → ℕ) (s : CouplingSpec k) : Module.finrank ℝ (CouplingFactor n s) = couplingRealDim n s := by
  cases s with | dirac i j => exact finrank_R_mat' (n i) (n j) | majorana i => exact finrank_symComplexMat (n i)
theorem finrank_yukawaCouplingSpace {k m : ℕ} (n : Fin k → ℕ) (specs : Fin m → CouplingSpec k) :
    Module.finrank ℝ (YukawaCouplingSpace n specs) = ∑ a : Fin m, couplingRealDim n (specs a) := by
  rw [Module.finrank_pi_fintype]; exact Finset.sum_congr rfl fun a _ => finrank_couplingFactor n (specs a)
theorem finrank_flavorLieAlg {k : ℕ} (n : Fin k → ℕ) : Module.finrank ℝ (FlavorLieAlg n) = ∑ s : Fin k, (n s) ^ 2 := by
  rw [Module.finrank_pi_fintype]; exact Finset.sum_congr rfl fun s _ => finrank_skewHermitian (n s)

private lemma conjUnitary_t_eq_conjT {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : (conjUnitary U).1ᵀ = U.1ᴴ := by ext i j; simp [conjUnitary, Matrix.conjTranspose_apply]
private lemma conjT_t_eq_conjUnitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : (U.1ᴴ)ᵀ = (conjUnitary U).1 := by ext i j; simp [conjUnitary, Matrix.conjTranspose_apply]
def couplingFactorAct {k : ℕ} {n : Fin k → ℕ} (g : FlavorGroup n) : (s : CouplingSpec k) → CouplingFactor n s → CouplingFactor n s
  | .dirac i j, Y => (g i).1 * Y * (g j).1ᴴ
  | .majorana i, M => ⟨(conjUnitary (g i)).1 * M.1 * (g i).1ᴴ, by
      show ((conjUnitary (g i)).1 * M.1 * (g i).1ᴴ)ᵀ = _
      rw [Matrix.transpose_mul, Matrix.transpose_mul, conjT_t_eq_conjUnitary, conjUnitary_t_eq_conjT, M.2, Matrix.mul_assoc]⟩
def flavorGroupAct {k m : ℕ} {n : Fin k → ℕ} {specs : Fin m → CouplingSpec k} (g : FlavorGroup n) (Y : YukawaCouplingSpace n specs) :
    YukawaCouplingSpace n specs := fun a => couplingFactorAct g (specs a) (Y a)
def couplingFactorTangentAct {k : ℕ} {n : Fin k → ℕ} : (s : CouplingSpec k) → CouplingFactor n s → (FlavorLieAlg n →ₗ[ℝ] CouplingFactor n s)
  | .dirac i j, Y => { toFun := fun A => (A i).1 * Y - Y * (A j).1, map_add' := fun _ _ => by simp [Matrix.add_mul, Matrix.mul_add]; abel, map_smul' := fun _ _ => by simp [smul_sub] }
  | .majorana i, M =>
    { toFun := fun A => ⟨-((A i).1ᵀ * M.1 + M.1 * (A i).1), by
          show (-((A i).1ᵀ * M.1 + M.1 * (A i).1))ᵀ = _
          rw [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, M.2, add_comm]⟩
      map_add' := fun _ _ => Subtype.ext (by show -(((_ + _)ᵀ * M.1) + M.1 * (_ + _)) = _ + _; simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
      map_smul' := fun c A => Subtype.ext (by
        show -(((c • (A i).1)ᵀ * M.1) + M.1 * (c • (A i).1)) = c • (-((A i).1ᵀ * M.1 + M.1 * (A i).1))
        simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_neg]) }
/-- Exact `ℝ`-linear infinitesimal flavor tangent map `⨁_s u(n_s) →ₗ[ℝ] YukawaCouplingSpace`. -/
def flavorTangentAct {k m : ℕ} {n : Fin k → ℕ} {specs : Fin m → CouplingSpec k} (Y : YukawaCouplingSpace n specs) :
    FlavorLieAlg n →ₗ[ℝ] YukawaCouplingSpace n specs := LinearMap.pi fun a => couplingFactorTangentAct (specs a) (Y a)
@[simp] private lemma flavorTangentAct_apply {k m : ℕ} {n : Fin k → ℕ} {specs : Fin m → CouplingSpec k} (Y : YukawaCouplingSpace n specs)
    (A : FlavorLieAlg n) (a : Fin m) : flavorTangentAct Y A a = couplingFactorTangentAct (specs a) (Y a) A := rfl
def flavorOrbitDim {k m : ℕ} {n : Fin k → ℕ} {specs : Fin m → CouplingSpec k} (Y : YukawaCouplingSpace n specs) : ℕ := Module.finrank ℝ (LinearMap.range (flavorTangentAct Y))
def stabilizerDim {k m : ℕ} {n : Fin k → ℕ} {specs : Fin m → CouplingSpec k} (Y : YukawaCouplingSpace n specs) : ℕ := Module.finrank ℝ (LinearMap.ker (flavorTangentAct Y))
def compiledPhysicalParams {k m : ℕ} {n : Fin k → ℕ} {specs : Fin m → CouplingSpec k} (Y : YukawaCouplingSpace n specs) : ℕ := Module.finrank ℝ (YukawaCouplingSpace n specs) - flavorOrbitDim Y

/-- **Exact Multi-Species Orbit-Stabilizer Theorem.** -/
theorem orbit_stabilizer_compiled_params {k m : ℕ} {n : Fin k → ℕ} {specs : Fin m → CouplingSpec k} (Y : YukawaCouplingSpace n specs) :
    flavorOrbitDim Y = (∑ s : Fin k, (n s) ^ 2) - stabilizerDim Y ∧
    compiledPhysicalParams Y = (∑ a : Fin m, couplingRealDim n (specs a)) - ((∑ s : Fin k, (n s) ^ 2) - stabilizerDim Y) ∧
    compiledPhysicalParams Y + (∑ s : Fin k, (n s) ^ 2) = (∑ a : Fin m, couplingRealDim n (specs a)) + stabilizerDim Y ∧
    (∑ s : Fin k, (n s) ^ 2 ≤ ∑ a : Fin m, couplingRealDim n (specs a) →
      compiledPhysicalParams Y = (∑ a : Fin m, couplingRealDim n (specs a)) - (∑ s : Fin k, (n s) ^ 2) + stabilizerDim Y) := by
  have hRN : flavorOrbitDim Y + stabilizerDim Y = ∑ s : Fin k, (n s) ^ 2 := by
    simpa only [flavorOrbitDim, stabilizerDim, finrank_flavorLieAlg] using LinearMap.finrank_range_add_finrank_ker (flavorTangentAct Y)
  have hRaw := finrank_yukawaCouplingSpace n specs
  have hOrbLe : flavorOrbitDim Y ≤ ∑ a : Fin m, couplingRealDim n (specs a) := by rw [← hRaw]; exact Submodule.finrank_le _
  have hPhys : compiledPhysicalParams Y = (∑ a : Fin m, couplingRealDim n (specs a)) - flavorOrbitDim Y := by rw [compiledPhysicalParams, hRaw]
  exact ⟨by omega, by omega, by omega, fun hle => by omega⟩

def uniformPhaseAlg {k : ℕ} (n : Fin k → ℕ) (q : Fin k → ℝ) : FlavorLieAlg n :=
  fun s => ⟨((q s : ℂ) * Complex.I) • (1 : Matrix (Fin (n s)) (Fin (n s)) ℂ), by ext i j; by_cases h : i = j <;> simp [h, Ne.symm]⟩
private lemma couplingFactorTangentAct_uniformPhase {k : ℕ} {n : Fin k → ℕ} (q : Fin k → ℝ) (s : CouplingSpec k)
    (hq : match s with | .dirac i j => q i = q j | .majorana i => q i = 0) (Y : CouplingFactor n s) :
    couplingFactorTangentAct s Y (uniformPhaseAlg n q) = 0 := by
  cases s with
  | dirac i j => change ((uniformPhaseAlg n q i).1 * Y - Y * (uniformPhaseAlg n q j).1) = 0; simp [uniformPhaseAlg, hq]
  | majorana i => exact Subtype.ext (by change -((uniformPhaseAlg n q i).1ᵀ * Y.1 + Y.1 * (uniformPhaseAlg n q i).1) = 0; simp [uniformPhaseAlg, hq])
/-- Any global `U(1)` phase equal across every Dirac pair and zero on every Majorana species lies in `ker`. -/
theorem uniformPhaseAlg_mem_ker {k m : ℕ} {n : Fin k → ℕ} {specs : Fin m → CouplingSpec k} (q : Fin k → ℝ)
    (hInv : ∀ a : Fin m, match specs a with | .dirac i j => q i = q j | .majorana i => q i = 0)
    (Y : YukawaCouplingSpace n specs) : uniformPhaseAlg n q ∈ LinearMap.ker (flavorTangentAct Y) := by
  rw [LinearMap.mem_ker]; funext a; exact couplingFactorTangentAct_uniformPhase q (specs a) (hInv a) (Y a)

/-! ## 3. Output-Side `Parameter.lean` Bridge & Concrete Compiled Benchmarks -/

def IsFlavorInvariant {k m obsDim : ℕ} {n : Fin k → ℕ} {specs : Fin m → CouplingSpec k} (Φ : YukawaCouplingSpace n specs → Obs obsDim) : Prop :=
  ∀ g Y, Φ (flavorGroupAct g Y) = Φ Y
def IsFlavorInvariantSet {k m : ℕ} {n : Fin k → ℕ} {specs : Fin m → CouplingSpec k} (Ω : Set (YukawaCouplingSpace n specs)) : Prop :=
  ∀ g Y, Y ∈ Ω → flavorGroupAct g Y ∈ Ω

/-- **General Smooth Flavor-Invariant Quotient Bound on `Foundations.Parameters.paramsOn`.** -/
theorem general_flavor_slice_paramsOn_le {k m d obsDim : ℕ} {n : Fin k → ℕ} {specs : Fin m → CouplingSpec k}
    {Φ : YukawaCouplingSpace n specs → Obs obsDim} (hInv : IsFlavorInvariant Φ)
    {Ω : Set (YukawaCouplingSpace n specs)} (hΩInv : IsFlavorInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω)
    {D : Set (YukawaCouplingSpace n specs)} (hDΩ : D ⊆ Ω)
    {ι : Type} [Countable ι] (s : ι → Set (Fin d → ℝ)) (chart : ι → (Fin d → ℝ) → YukawaCouplingSpace n specs)
    (hChartDiff : ∀ idx, DifferentiableOn ℝ (chart idx) (s idx))
    (hOrbitCover : ∀ Y ∈ D, ∃ idx x, x ∈ s idx ∧ ∃ g : FlavorGroup n, flavorGroupAct g Y = chart idx x) :
    paramsOn Φ D ≤ d ∧ obsDim - d ≤ predictionsOn Φ D ∧ (d < obsDim → volume (Φ '' D) = 0) := by
  have hPar : paramsOn Φ D ≤ d := by
    refine paramDim_le_of_sweptBy ⟨ι, inferInstance, fun idx => s idx ∩ chart idx ⁻¹' Ω, fun idx => Φ ∘ chart idx,
      fun idx => hDiff.comp ((hChartDiff idx).mono inter_subset_left) (fun _ h => h.2), ?_⟩
    rintro _ ⟨Y, hYD, rfl⟩; obtain ⟨idx, x, hxs, g, hg⟩ := hOrbitCover Y hYD
    exact mem_iUnion.2 ⟨idx, x, ⟨hxs, by show chart idx x ∈ Ω; rw [← hg]; exact hΩInv g Y (hDΩ hYD)⟩, by simp only [Function.comp_apply, ← hg, hInv g Y]⟩
  exact ⟨hPar, by unfold predictionsOn; omega, fun hlt => volume_eq_zero_of_paramDim_lt (lt_of_le_of_lt hPar hlt)⟩

/-- Linear-slice corollary: if the flavor orbit of `D` meets the image of an `ℝ`-linear map from a `d`-dim space `E`, `paramsOn ≤ d`. -/
theorem general_flavor_linear_slice_paramsOn_le {k m d obsDim : ℕ} {n : Fin k → ℕ} {specs : Fin m → CouplingSpec k}
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hDim : Module.finrank ℝ E = d)
    (L : E →ₗ[ℝ] YukawaCouplingSpace n specs) {Φ : YukawaCouplingSpace n specs → Obs obsDim} (hInv : IsFlavorInvariant Φ)
    {Ω : Set (YukawaCouplingSpace n specs)} (hΩInv : IsFlavorInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω)
    {D : Set (YukawaCouplingSpace n specs)} (hDΩ : D ⊆ Ω) (hOrbitCover : ∀ Y ∈ D, ∃ e : E, ∃ g : FlavorGroup n, flavorGroupAct g Y = L e) :
    paramsOn Φ D ≤ d ∧ obsDim - d ≤ predictionsOn Φ D ∧ (d < obsDim → volume (Φ '' D) = 0) := by
  let eDim : (Fin d → ℝ) ≃ₗ[ℝ] E := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hDim])
  let gCLM : (Fin d → ℝ) →L[ℝ] YukawaCouplingSpace n specs := LinearMap.toContinuousLinearMap (L.comp eDim.toLinearMap)
  exact general_flavor_slice_paramsOn_le hInv hΩInv hDiff hDΩ (fun _ : Unit => Set.univ) (fun _ => gCLM) (fun _ => gCLM.differentiableOn)
    fun Y hYD => let ⟨e, g, hg⟩ := hOrbitCover Y hYD; ⟨(), eDim.symm e, Set.mem_univ _, g, by simpa [gCLM] using hg⟩

/-! ### Reusable Generic Stabilizer Lemmas -/

private def diagPos (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n => ((i.1 + 1 : ℝ) : ℂ)

private lemma diagPos_conjT (n : ℕ) : (diagPos n)ᴴ = diagPos n := by rw [diagPos, Matrix.diagonal_conjTranspose]; ext i j; by_cases hij : i = j <;> [ (subst hij; simp); simp [hij] ]
private lemma skewHerm_eq_diag_of_intertwine_diag {n : ℕ} {A B : SkewHermitian n} (h : A.1 * diagPos n = diagPos n * B.1) :
    (∀ i j, i ≠ j → A.1 i j = 0) ∧ A.1 = B.1 := by
  have hH : diagPos n * A.1 = B.1 * diagPos n := by have := congrArg Matrix.conjTranspose h; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, diagPos_conjT, A.2, B.2, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at this; exact this
  have hComm : A.1 * (diagPos n * diagPos n) = (diagPos n * diagPos n) * A.1 := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, ← hH, ← Matrix.mul_assoc]
  have hOff : ∀ i j, i ≠ j → A.1 i j = 0 := fun i j hij => by
    have hij' := congrFun (congrFun hComm i) j; simp only [diagPos, Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij'
    have hne : (((j.1 + 1 : ℝ) : ℂ) * ((j.1 + 1 : ℝ) : ℂ) - ((i.1 + 1 : ℝ) : ℂ) * ((i.1 + 1 : ℝ) : ℂ)) ≠ 0 := fun hz => by
      have hre := congrArg Complex.re hz; simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
      have hpos : (0 : ℝ) < ((j.1 : ℝ) + 1) + ((i.1 : ℝ) + 1) := by positivity
      exact hij (Fin.ext (by exact_mod_cast (by linarith [(mul_eq_zero.mp (show (((j.1 : ℝ) + 1) - ((i.1 : ℝ) + 1)) * (((j.1 : ℝ) + 1) + ((i.1 : ℝ) + 1)) = 0 by linarith)).resolve_right hpos.ne'] : (i.1 : ℝ) = (j.1 : ℝ))))
    exact mul_right_cancel₀ hne (by linear_combination hij')
  refine ⟨hOff, ?_⟩; ext i j; have hij := congrFun (congrFun h i) j; simp only [diagPos, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  have hpos : (((i.1 + 1 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (i.1 : ℝ) + 1).ne'
  by_cases hEq : i = j <;> [ (subst hEq; exact mul_left_cancel₀ hpos (by linear_combination hij));
    (have ha := hOff i j hEq; rw [ha, zero_mul] at hij; exact ha.trans ((mul_eq_zero.mp hij.symm).resolve_left hpos).symm) ]
private lemma skewHerm_zero_of_sym_diag {n : ℕ} {A : SkewHermitian n} (h : A.1ᵀ * diagPos n + diagPos n * A.1 = 0) : A.1 = 0 := by
  ext a b; simp only [Matrix.zero_apply]; have hab := congrFun (congrFun h a) b
  simp only [diagPos, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.zero_apply] at hab
  have hskew : A.1 b a = -star (A.1 a b) := by have hba : star (A.1 a b) = -A.1 b a := congrFun (congrFun A.2 b) a; rw [hba, neg_neg]
  by_cases hEq : a = b
  · subst hEq; exact mul_left_cancel₀ (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * ((a.1 : ℝ) + 1)).ne' : (2 * ((a.1 + 1 : ℝ) : ℂ)) ≠ 0) (by linear_combination hab)
  · rw [hskew] at hab; have hNorm := congrArg norm (show ((a.1 + 1 : ℝ) : ℂ) * A.1 a b = ((b.1 + 1 : ℝ) : ℂ) * star (A.1 a b) by linear_combination hab)
    have haN : ‖((a.1 + 1 : ℝ) : ℂ)‖ = (a.1 : ℝ) + 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbN : ‖((b.1 + 1 : ℝ) : ℂ)‖ = (b.1 : ℝ) + 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [norm_mul, haN, hbN, Complex.star_def, Complex.norm_conj] at hNorm
    have hne : (a.1 : ℝ) + 1 ≠ (b.1 : ℝ) + 1 := fun h => hEq (Fin.ext (by exact_mod_cast (by linarith : (a.1 : ℝ) = (b.1 : ℝ))))
    exact norm_eq_zero.mp (by by_contra hnz; exact hne (mul_right_cancel₀ hnz hNorm))
private lemma skewHerm_scalar_of_pair_intertwine {n : ℕ} (hN : 1 ≤ n) {A B C : SkewHermitian n} (h1 : A.1 * diagPos n = diagPos n * B.1)
    (h2 : A.1 * ((1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.of fun _ _ => 1) = ((1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.of fun _ _ => 1) * C.1) :
    let i0 : Fin n := ⟨0, hN⟩; A.1 = (((A.1 i0 i0).im : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧ B.1 = A.1 ∧ C.1 = A.1 := by
  let i0 : Fin n := ⟨0, hN⟩; let J : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ => 1
  have hJJ : J * J = (n : ℂ) • J := by ext i j; simp [J, Matrix.mul_apply]
  have hJH : Jᴴ = J := by ext i j; simp [J]
  set Y2 : Matrix (Fin n) (Fin n) ℂ := 1 + J; set H : Matrix (Fin n) (Fin n) ℂ := Y2 * Y2ᴴ
  have hY2H : Y2ᴴ = Y2 := by simp [Y2, hJH]
  have hHeq : H = 1 + ((n : ℂ) + 2) • J := by show Y2 * Y2ᴴ = _; rw [hY2H]; simp only [Y2, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hJJ]; ext i j; simp [J]; ring
  have hH_ne : ∀ i j : Fin n, i ≠ j → H i j ≠ 0 := fun i j hij => by
    rw [hHeq]; simp only [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, Matrix.smul_apply, J, Matrix.of_apply, smul_eq_mul, mul_one]
    intro hz; have := congrArg Complex.re hz; simp at this; linarith
  have hden : ((n : ℂ) + 1) ≠ 0 := fun hz => by have := congrArg Complex.re hz; simp at this; linarith
  let Y2inv : Matrix (Fin n) (Fin n) ℂ := 1 - ((n : ℂ) + 1)⁻¹ • J
  have hY2inv : Y2inv * Y2 = 1 := by
    simp only [Y2inv, Y2, sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, hJJ]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply, mul_one]
    have hinv : ((n : ℂ) + 1)⁻¹ + ((n : ℂ) + 1)⁻¹ * (n : ℂ) = 1 := by field_simp [hden]; ring
    linear_combination -hinv
  obtain ⟨hAoff, hAB⟩ := skewHerm_eq_diag_of_intertwine_diag h1
  have h2H : Y2ᴴ * A.1 = C.1 * Y2ᴴ := by have := congrArg Matrix.conjTranspose h2; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, A.2, C.2, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at this; exact this
  have hComm : A.1 * H = H * A.1 := by show A.1 * (Y2 * Y2ᴴ) = (Y2 * Y2ᴴ) * A.1; rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← h2H, ← Matrix.mul_assoc]
  have hDiagConst : ∀ i : Fin n, A.1 i i = A.1 i0 i0 := fun i => by
    by_cases hi : i = i0 <;> [ (subst hi; rfl);
      (have hij := congrFun (congrFun hComm i) i0; simp only [Matrix.mul_apply] at hij
       rw [Finset.sum_eq_single i (fun k _ hk => by rw [hAoff i k hk.symm, zero_mul]) (by simp),
         Finset.sum_eq_single i0 (fun k _ hk => by rw [hAoff k i0 hk, mul_zero]) (by simp)] at hij
       exact mul_right_cancel₀ (hH_ne i i0 hi) (by linear_combination hij)) ]
  have hRe0 : (A.1 i0 i0).re = 0 := by have := congrArg Complex.re (congrFun (congrFun A.2 i0) i0); simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_re, Complex.neg_re] at this; linarith
  have hAscalar : A.1 = (((A.1 i0 i0).im : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; by_cases h : i = j <;> [ (subst h; rw [hDiagConst i]; apply Complex.ext <;> simp [hRe0]); simp [h, hAoff i j h] ]
  have hCA : C.1 = A.1 := by
    have hmul : Y2 * C.1 = Y2 * A.1 := by rw [← h2, hAscalar, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    simpa [← Matrix.mul_assoc, hY2inv] using congrArg (fun M => Y2inv * M) hmul
  exact ⟨hAscalar, hAB.symm, hCA⟩
private lemma stabilizerDim_eq_one_of_dirac3 {m N_g : ℕ} (hN : 1 ≤ N_g) {specs : Fin m → CouplingSpec 3}
    {Y : YukawaCouplingSpace (fun _ : Fin 3 => N_g) specs} (hU1 : ∀ a : Fin m, match specs a with | .dirac _ _ => True | .majorana _ => False)
    (hExtr : ∀ A : FlavorLieAlg (fun _ : Fin 3 => N_g), A ∈ LinearMap.ker (flavorTangentAct Y) →
      (A 0).1 * diagPos N_g = diagPos N_g * (A 1).1 ∧
      (A 0).1 * ((1 : Matrix (Fin N_g) (Fin N_g) ℂ) + Matrix.of fun _ _ => 1) = ((1 : Matrix (Fin N_g) (Fin N_g) ℂ) + Matrix.of fun _ _ => 1) * (A 2).1) :
    stabilizerDim Y = 1 := by
  let i0 : Fin N_g := ⟨0, hN⟩
  let eKer : ℝ ≃ₗ[ℝ] LinearMap.ker (flavorTangentAct Y) :=
    { toFun := fun θ => ⟨uniformPhaseAlg (fun _ : Fin 3 => N_g) (fun _ => θ),
        uniformPhaseAlg_mem_ker _ (fun a => by have ha := hU1 a; cases hs : specs a with | dirac _ _ => rfl | majorana _ => rw [hs] at ha; exact ha.elim) _⟩
      invFun := fun A => ((A.1 0).1 i0 i0).im
      map_add' := fun _ _ => Subtype.ext (funext fun s => Subtype.ext (by ext i j; by_cases h : i = j <;> [ (simp [uniformPhaseAlg, h]; ring); simp [uniformPhaseAlg, h] ]))
      map_smul' := fun _ _ => Subtype.ext (funext fun s => Subtype.ext (by ext i j; by_cases h : i = j <;> [ (simp [uniformPhaseAlg, h, Complex.real_smul]; ring); simp [uniformPhaseAlg, h] ]))
      left_inv := fun _ => by simp [uniformPhaseAlg]
      right_inv := fun ⟨A, hker⟩ => by
        obtain ⟨h1, h2⟩ := hExtr A hker; obtain ⟨hA0, hA1, hA2⟩ := skewHerm_scalar_of_pair_intertwine hN h1 h2
        apply Subtype.ext; funext s; fin_cases s <;> [exact Subtype.ext hA0.symm; exact Subtype.ext (hA1.trans hA0).symm; exact Subtype.ext (hA2.trans hA0).symm] }
  unfold stabilizerDim; rw [← eKer.finrank_eq, Module.finrank_self]

/-! ### Benchmarks A–D: SM Quarks, Type-I Seesaw, General 2HDM Quarks, and Minimal `SU(5)` -/

def smQuarkSpecs : Fin 2 → CouplingSpec 3 := ![.dirac 0 1, .dirac 0 2]
def smQuarkGenericPoint (N_g : ℕ) : YukawaCouplingSpace (fun _ : Fin 3 => N_g) smQuarkSpecs :=
  fun a => match a with | ⟨0, _⟩ => diagPos N_g | ⟨1, _⟩ => (1 : Matrix (Fin N_g) (Fin N_g) ℂ) + Matrix.of fun _ _ => 1
theorem compiled_sm_quark_sector (N_g : ℕ) (hN : 1 ≤ N_g) :
    Module.finrank ℝ (YukawaCouplingSpace (fun _ : Fin 3 => N_g) smQuarkSpecs) = 4 * N_g ^ 2 ∧
    Module.finrank ℝ (FlavorLieAlg (fun _ : Fin 3 => N_g)) = 3 * N_g ^ 2 ∧
    stabilizerDim (smQuarkGenericPoint N_g) = 1 ∧ compiledPhysicalParams (smQuarkGenericPoint N_g) = N_g ^ 2 + 1 := by
  have hRaw : Module.finrank ℝ (YukawaCouplingSpace (fun _ : Fin 3 => N_g) smQuarkSpecs) = 4 * N_g ^ 2 := by
    rw [finrank_yukawaCouplingSpace]; simp [Fin.sum_univ_two, smQuarkSpecs, couplingRealDim]; ring
  have hFl : Module.finrank ℝ (FlavorLieAlg (fun _ : Fin 3 => N_g)) = 3 * N_g ^ 2 := by rw [finrank_flavorLieAlg]; simp
  have hStab : stabilizerDim (smQuarkGenericPoint N_g) = 1 :=
    stabilizerDim_eq_one_of_dirac3 hN (fun a => by fin_cases a <;> trivial) fun A hker => by
      rw [LinearMap.mem_ker] at hker; have e0 := congrFun hker 0; have e1 := congrFun hker 1
      rw [flavorTangentAct_apply] at e0 e1; exact ⟨sub_eq_zero.mp e0, sub_eq_zero.mp e1⟩
  have hOrb := (orbit_stabilizer_compiled_params (smQuarkGenericPoint N_g)).2.2.1
  rw [← finrank_flavorLieAlg, hFl, ← finrank_yukawaCouplingSpace, hRaw, hStab] at hOrb; exact ⟨hRaw, hFl, hStab, by omega⟩
def seesawGens (N_g N_R : ℕ) : Fin 3 → ℕ := ![N_g, N_g, N_R]
def seesawSpecs : Fin 3 → CouplingSpec 3 := ![.dirac 0 1, .dirac 0 2, .majorana 2]
def seesawCompiledGenericPoint (N_g N_R : ℕ) : YukawaCouplingSpace (seesawGens N_g N_R) seesawSpecs :=
  fun a => match a with | ⟨0, _⟩ => diagPos N_g | ⟨1, _⟩ => Matrix.of fun _ _ => (1 : ℂ) | ⟨2, _⟩ => ⟨diagPos N_R, Matrix.diagonal_transpose _⟩
theorem compiled_seesaw_sector (N_g N_R : ℕ) (hR : 1 ≤ N_R) :
    Module.finrank ℝ (YukawaCouplingSpace (seesawGens N_g N_R) seesawSpecs) = 2 * N_g ^ 2 + 2 * N_g * N_R + N_R * (N_R + 1) ∧
    Module.finrank ℝ (FlavorLieAlg (seesawGens N_g N_R)) = 2 * N_g ^ 2 + N_R ^ 2 ∧
    stabilizerDim (seesawCompiledGenericPoint N_g N_R) = 0 ∧ compiledPhysicalParams (seesawCompiledGenericPoint N_g N_R) = 2 * N_g * N_R + N_R := by
  have hRaw : Module.finrank ℝ (YukawaCouplingSpace (seesawGens N_g N_R) seesawSpecs) = 2 * N_g ^ 2 + 2 * N_g * N_R + N_R * (N_R + 1) := by
    rw [finrank_yukawaCouplingSpace]; simp [Fin.sum_univ_three, seesawSpecs, seesawGens, couplingRealDim]; ring
  have hFl : Module.finrank ℝ (FlavorLieAlg (seesawGens N_g N_R)) = 2 * N_g ^ 2 + N_R ^ 2 := by
    rw [finrank_flavorLieAlg]; simp [Fin.sum_univ_three, seesawGens]; ring
  have hStab : stabilizerDim (seesawCompiledGenericPoint N_g N_R) = 0 := by
    unfold stabilizerDim; rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]; intro A hker; rw [LinearMap.mem_ker] at hker
    let A0 : SkewHermitian N_g := A 0; let A1 : SkewHermitian N_g := A 1; let A2 : SkewHermitian N_R := A 2
    have e0 := congrFun hker 0; have e1 := congrFun hker 1; have e2 := congrFun hker 2; rw [flavorTangentAct_apply] at e0 e1 e2
    have h1 : A0.1 * diagPos N_g = diagPos N_g * A1.1 := sub_eq_zero.mp e0
    have h2 : A0.1 * (Matrix.of fun (_ : Fin N_g) (_ : Fin N_R) => (1 : ℂ)) = (Matrix.of fun (_ : Fin N_g) (_ : Fin N_R) => (1 : ℂ)) * A2.1 := sub_eq_zero.mp e1
    have hA2 : A2.1 = 0 := skewHerm_zero_of_sym_diag (neg_eq_zero.mp (congrArg Subtype.val e2))
    obtain ⟨hA0off, hA01⟩ := skewHerm_eq_diag_of_intertwine_diag h1
    have hA0 : A0.1 = 0 := by
      ext i j; simp only [Matrix.zero_apply]; by_cases hEq : i = j
      · subst hEq; have hrow := congrFun (congrFun h2 i) ⟨0, hR⟩
        simp only [hA2, Matrix.zero_apply, Matrix.mul_apply, Matrix.of_apply, mul_one, mul_zero, Finset.sum_const_zero] at hrow
        rw [Finset.sum_eq_single i (fun k _ hk => hA0off i k hk.symm) (by simp)] at hrow; exact hrow
      · exact hA0off i j hEq
    funext s; fin_cases s <;> [exact Subtype.ext hA0; exact Subtype.ext (hA01.symm.trans hA0); exact Subtype.ext hA2]
  have hOrb := (orbit_stabilizer_compiled_params (seesawCompiledGenericPoint N_g N_R)).2.2.1
  rw [← finrank_flavorLieAlg, hFl, ← finrank_yukawaCouplingSpace, hRaw, hStab] at hOrb
  have hsq : N_R * (N_R + 1) = N_R ^ 2 + N_R := by ring
  exact ⟨hRaw, hFl, hStab, by omega⟩
def twoHDMQuarkSpecs : Fin 4 → CouplingSpec 3 := ![.dirac 0 1, .dirac 0 1, .dirac 0 2, .dirac 0 2]
def twoHDMQuarkGenericPoint (N_g : ℕ) : YukawaCouplingSpace (fun _ : Fin 3 => N_g) twoHDMQuarkSpecs :=
  fun a => match a with
    | ⟨0, _⟩ => diagPos N_g | ⟨1, _⟩ => (1 : Matrix (Fin N_g) (Fin N_g) ℂ)
    | ⟨2, _⟩ => (1 : Matrix (Fin N_g) (Fin N_g) ℂ) + Matrix.of fun _ _ => 1 | ⟨3, _⟩ => (1 : Matrix (Fin N_g) (Fin N_g) ℂ)
theorem compiled_general_2hdm_quark_sector (N_g : ℕ) (hN : 1 ≤ N_g) :
    Module.finrank ℝ (YukawaCouplingSpace (fun _ : Fin 3 => N_g) twoHDMQuarkSpecs) = 8 * N_g ^ 2 ∧
    Module.finrank ℝ (FlavorLieAlg (fun _ : Fin 3 => N_g)) = 3 * N_g ^ 2 ∧
    stabilizerDim (twoHDMQuarkGenericPoint N_g) = 1 ∧ compiledPhysicalParams (twoHDMQuarkGenericPoint N_g) = 5 * N_g ^ 2 + 1 ∧
    compiledPhysicalParams (twoHDMQuarkGenericPoint N_g) - compiledPhysicalParams (smQuarkGenericPoint N_g) = 4 * N_g ^ 2 := by
  have hRaw : Module.finrank ℝ (YukawaCouplingSpace (fun _ : Fin 3 => N_g) twoHDMQuarkSpecs) = 8 * N_g ^ 2 := by
    rw [finrank_yukawaCouplingSpace]; simp [Fin.sum_univ_four, twoHDMQuarkSpecs, couplingRealDim]; ring
  have hFl : Module.finrank ℝ (FlavorLieAlg (fun _ : Fin 3 => N_g)) = 3 * N_g ^ 2 := by rw [finrank_flavorLieAlg]; simp
  have hStab : stabilizerDim (twoHDMQuarkGenericPoint N_g) = 1 :=
    stabilizerDim_eq_one_of_dirac3 hN (fun a => by fin_cases a <;> trivial) fun A hker => by
      rw [LinearMap.mem_ker] at hker; have e0 := congrFun hker 0; have e2 := congrFun hker 2
      rw [flavorTangentAct_apply] at e0 e2; exact ⟨sub_eq_zero.mp e0, sub_eq_zero.mp e2⟩
  have hOrb := (orbit_stabilizer_compiled_params (twoHDMQuarkGenericPoint N_g)).2.2.1
  rw [← finrank_flavorLieAlg, hFl, ← finrank_yukawaCouplingSpace, hRaw, hStab] at hOrb
  have hSM := (compiled_sm_quark_sector N_g hN).2.2.2; exact ⟨hRaw, hFl, hStab, by omega, by omega⟩
def su5Specs : Fin 2 → CouplingSpec 2 := ![.majorana 0, .dirac 0 1]
def su5GenericPoint (N_g : ℕ) : YukawaCouplingSpace (fun _ : Fin 2 => N_g) su5Specs :=
  fun a => match a with | ⟨0, _⟩ => ⟨diagPos N_g, Matrix.diagonal_transpose _⟩ | ⟨1, _⟩ => (1 : Matrix (Fin N_g) (Fin N_g) ℂ)
/-- Real subspace of Hermitian `n × n` complex matrices (`Hᴴ = H`), of real dimension `n²`. -/
def HermComplexMat (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {H | Hᴴ = H}
  add_mem' ha hb := by show (_ + _)ᴴ = _; rw [Matrix.conjTranspose_add, ha, hb]
  zero_mem' := by show (0 : Matrix (Fin n) (Fin n) ℂ)ᴴ = 0; simp
  smul_mem' c x hx := by show (c • x)ᴴ = c • x; ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul, show star (x j i) = x i j from congrFun (congrFun hx i) j]
theorem finrank_hermComplexMat (n : ℕ) : Module.finrank ℝ (HermComplexMat n) = n ^ 2 := by
  let e : HermComplexMat n ≃ₗ[ℝ] SkewHermitian n :=
    { toFun := fun H => ⟨Complex.I • H.1, by show (Complex.I • H.1)ᴴ = -(Complex.I • H.1); rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, H.2, neg_smul]⟩
      invFun := fun A => ⟨(-Complex.I) • A.1, by show ((-Complex.I) • A.1)ᴴ = (-Complex.I) • A.1; rw [Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, A.2, smul_neg, neg_smul]⟩
      map_add' := fun _ _ => Subtype.ext (smul_add _ _ _), map_smul' := fun r H => Subtype.ext (by ext i j; simp [Complex.real_smul]; ring)
      left_inv := fun H => Subtype.ext (by ext i j; simp [← mul_assoc]), right_inv := fun A => Subtype.ext (by ext i j; simp [← mul_assoc]) }
  rw [e.finrank_eq, finrank_skewHermitian]

/-- Linear slice `(D_u, H_d) ↦ (diag(D_u), H_d)` of dimension `N_g² + N_g` for minimal `SU(5)`. -/
def su5LinearSlice (N_g : ℕ) : ((Fin N_g → ℝ) × HermComplexMat N_g) →ₗ[ℝ] YukawaCouplingSpace (fun _ : Fin 2 => N_g) su5Specs where
  toFun p a := match a with | ⟨0, _⟩ => ⟨Matrix.diagonal fun i => (p.1 i : ℂ), Matrix.diagonal_transpose _⟩ | ⟨1, _⟩ => p.2.1
  map_add' p q := funext fun a => by
    fin_cases a <;> [ (apply Subtype.ext; change Matrix.diagonal (fun i => ((p.1 i + q.1 i : ℝ) : ℂ)) = Matrix.diagonal (fun i => (p.1 i : ℂ)) + Matrix.diagonal (fun i => (q.1 i : ℂ)); ext i j; by_cases h : i = j <;> simp [h]); rfl ]
  map_smul' r p := funext fun a => by
    fin_cases a <;> [ (apply Subtype.ext; change Matrix.diagonal (fun i => ((r * p.1 i : ℝ) : ℂ)) = r • Matrix.diagonal (fun i => (p.1 i : ℂ)); ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]); rfl ]
def SU5CanonicalChart (N_g : ℕ) : Set (YukawaCouplingSpace (fun _ : Fin 2 => N_g) su5Specs) :=
  {Y | ∃ (g : FlavorGroup (fun _ : Fin 2 => N_g)) (p : (Fin N_g → ℝ) × HermComplexMat N_g), flavorGroupAct g Y = su5LinearSlice N_g p}
theorem su5GenericPoint_mem_canonicalChart (N_g : ℕ) : su5GenericPoint N_g ∈ SU5CanonicalChart N_g := by
  refine ⟨fun _ => 1, (fun i => (i.1 : ℝ) + 1, ⟨1, Matrix.conjTranspose_one⟩), funext fun a => ?_⟩
  fin_cases a
  · apply Subtype.ext
    have h1 : (conjUnitary (1 : Matrix.unitaryGroup (Fin N_g) ℂ)).1 = 1 := by ext i j; by_cases h : i = j <;> [ (subst h; simp [conjUnitary]); simp [conjUnitary, h] ]
    change (conjUnitary (1 : Matrix.unitaryGroup (Fin N_g) ℂ)).1 * diagPos N_g * (1 : Matrix (Fin N_g) (Fin N_g) ℂ)ᴴ = Matrix.diagonal fun i : Fin N_g => (((i.1 : ℝ) + 1 : ℝ) : ℂ)
    rw [h1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]; rfl
  · change (1 : Matrix (Fin N_g) (Fin N_g) ℂ) * 1 * (1 : Matrix (Fin N_g) (Fin N_g) ℂ)ᴴ = 1; simp

theorem compiled_minimal_su5_sector (N_g : ℕ) :
    compileCouplingSpecs 2 (su5Fermions N_g) su5Scalars = [.majorana 0, .dirac 0 1] ∧
    Module.finrank ℝ (YukawaCouplingSpace (fun _ : Fin 2 => N_g) su5Specs) = N_g * (N_g + 1) + 2 * N_g ^ 2 ∧
    Module.finrank ℝ (FlavorLieAlg (fun _ : Fin 2 => N_g)) = 2 * N_g ^ 2 ∧
    stabilizerDim (su5GenericPoint N_g) = 0 ∧ compiledPhysicalParams (su5GenericPoint N_g) = N_g ^ 2 + N_g := by
  have hSpec : compileCouplingSpecs 2 (su5Fermions N_g) su5Scalars = [.majorana 0, .dirac 0 1] := by
    unfold compileCouplingSpecs; rw [(compiled_benchmark_operators N_g 0).2.2.2.2.2]; rfl
  have hRaw : Module.finrank ℝ (YukawaCouplingSpace (fun _ : Fin 2 => N_g) su5Specs) = N_g * (N_g + 1) + 2 * N_g ^ 2 := by
    rw [finrank_yukawaCouplingSpace]; simp [Fin.sum_univ_two, su5Specs, couplingRealDim]; ring
  have hFl : Module.finrank ℝ (FlavorLieAlg (fun _ : Fin 2 => N_g)) = 2 * N_g ^ 2 := by rw [finrank_flavorLieAlg]; simp
  have hStab : stabilizerDim (su5GenericPoint N_g) = 0 := by
    unfold stabilizerDim; rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]; intro A hker; rw [LinearMap.mem_ker] at hker
    have e0 := congrFun hker 0; have e1 := congrFun hker 1; rw [flavorTangentAct_apply] at e0 e1
    have hA0 : (A 0).1 = 0 := skewHerm_zero_of_sym_diag (neg_eq_zero.mp (congrArg Subtype.val e0))
    have hA1 : (A 1).1 = 0 := by have h1 : (A 0).1 * (1 : Matrix (Fin N_g) (Fin N_g) ℂ) = (1 : Matrix (Fin N_g) (Fin N_g) ℂ) * (A 1).1 := sub_eq_zero.mp e1; simpa [hA0] using h1.symm
    funext s; fin_cases s <;> [exact Subtype.ext hA0; exact Subtype.ext hA1]
  have hOrb := (orbit_stabilizer_compiled_params (su5GenericPoint N_g)).2.2.1
  rw [← finrank_flavorLieAlg, hFl, ← finrank_yukawaCouplingSpace, hRaw, hStab] at hOrb
  have hsq : N_g * (N_g + 1) = N_g ^ 2 + N_g := by ring
  exact ⟨hSpec, hRaw, hFl, hStab, by omega⟩

/-- **Output-side Minimal `SU(5)` Parameter Bound (`su5_yukawa_paramsOn_le`):** `paramsOn ≤ N_g² + N_g` (`≤ 12` at `N_g = 3`). -/
theorem su5_yukawa_paramsOn_le {N_g obsDim : ℕ} {Φ : YukawaCouplingSpace (fun _ : Fin 2 => N_g) su5Specs → Obs obsDim}
    (hInv : IsFlavorInvariant Φ) {Ω : Set (YukawaCouplingSpace (fun _ : Fin 2 => N_g) su5Specs)}
    (hΩInv : IsFlavorInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω)
    {D : Set (YukawaCouplingSpace (fun _ : Fin 2 => N_g) su5Specs)} (hD : D ⊆ SU5CanonicalChart N_g) (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ N_g ^ 2 + N_g ∧ obsDim - (N_g ^ 2 + N_g) ≤ predictionsOn Φ D ∧ (N_g ^ 2 + N_g < obsDim → volume (Φ '' D) = 0) :=
  general_flavor_linear_slice_paramsOn_le (by rw [Module.finrank_prod, Module.finrank_fin_fun, finrank_hermComplexMat]; ring)
    (su5LinearSlice N_g) hInv hΩInv hDiff hDΩ fun Y hYD => let ⟨g, p, hg⟩ := hD hYD; ⟨p, g, hg⟩

/-! ## 4. Master Theorem & Concrete `N_g = 3` Sanity Checks -/

/-- **Master General Yukawa Operator & Flavor-Orbit Parameter Compiler Theorem.** -/
theorem general_yukawa_flavor_compiler_master :
    (∀ N_g N_R,
      compileYukawaOperators (smFermions N_g) smScalars = [⟨0, 1, .scalar 0⟩, ⟨0, 2, .scalarConj 0⟩, ⟨3, 4, .scalarConj 0⟩] ∧
      compileYukawaOperators (smNuRFermions N_g N_R) smScalars =
        [⟨0, 1, .scalar 0⟩, ⟨0, 2, .scalarConj 0⟩, ⟨3, 4, .scalarConj 0⟩, ⟨3, 5, .scalar 0⟩, ⟨5, 5, .bare⟩] ∧
      compileYukawaOperators (twoHDMFermionsTypeI N_g) twoHDMZ2Scalars = [⟨0, 1, .scalar 1⟩, ⟨0, 2, .scalarConj 1⟩, ⟨3, 4, .scalarConj 1⟩] ∧
      compileYukawaOperators (twoHDMFermionsTypeII N_g) twoHDMZ2Scalars = [⟨0, 1, .scalar 1⟩, ⟨0, 2, .scalarConj 0⟩, ⟨3, 4, .scalarConj 0⟩] ∧
      compileYukawaOperators (su5Fermions N_g) su5Scalars = [⟨0, 0, .scalar 0⟩, ⟨0, 1, .scalarConj 0⟩]) ∧
    (∀ N_g, 1 ≤ N_g →
      stabilizerDim (smQuarkGenericPoint N_g) = 1 ∧ compiledPhysicalParams (smQuarkGenericPoint N_g) = N_g ^ 2 + 1 ∧
      stabilizerDim (twoHDMQuarkGenericPoint N_g) = 1 ∧ compiledPhysicalParams (twoHDMQuarkGenericPoint N_g) = 5 * N_g ^ 2 + 1 ∧
      compiledPhysicalParams (twoHDMQuarkGenericPoint N_g) - compiledPhysicalParams (smQuarkGenericPoint N_g) = 4 * N_g ^ 2) ∧
    (∀ N_g N_R, 1 ≤ N_R →
      stabilizerDim (seesawCompiledGenericPoint N_g N_R) = 0 ∧ compiledPhysicalParams (seesawCompiledGenericPoint N_g N_R) = 2 * N_g * N_R + N_R) ∧
    (∀ N_g,
      stabilizerDim (su5GenericPoint N_g) = 0 ∧ compiledPhysicalParams (su5GenericPoint N_g) = N_g ^ 2 + N_g ∧
      su5GenericPoint N_g ∈ SU5CanonicalChart N_g) ∧
    (compiledPhysicalParams (smQuarkGenericPoint 3) = 10 ∧ compiledPhysicalParams (seesawCompiledGenericPoint 3 3) = 21 ∧
      compiledPhysicalParams (twoHDMQuarkGenericPoint 3) = 46 ∧
      compiledPhysicalParams (twoHDMQuarkGenericPoint 3) - compiledPhysicalParams (smQuarkGenericPoint 3) = 36 ∧
      compiledPhysicalParams (su5GenericPoint 3) = 12) := by
  have hQ3 := compiled_sm_quark_sector 3 (by omega); have hS3 := compiled_seesaw_sector 3 3 (by omega)
  have h2H3 := compiled_general_2hdm_quark_sector 3 (by omega); have hU3 := compiled_minimal_su5_sector 3
  refine ⟨fun N_g N_R => let h := compiled_benchmark_operators N_g N_R; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩,
    fun N_g hN => let hQ := compiled_sm_quark_sector N_g hN; let h2H := compiled_general_2hdm_quark_sector N_g hN
      ⟨hQ.2.2.1, hQ.2.2.2, h2H.2.2.1, h2H.2.2.2.1, h2H.2.2.2.2⟩,
    fun N_g N_R hR => let hS := compiled_seesaw_sector N_g N_R hR; ⟨hS.2.2.1, hS.2.2.2⟩,
    fun N_g => let hU := compiled_minimal_su5_sector N_g; ⟨hU.2.2.2.1, hU.2.2.2.2, su5GenericPoint_mem_canonicalChart N_g⟩,
    ⟨by omega, by omega, by omega, by omega, by omega⟩⟩

end
end EverythingIsALie.Foundations.Translators