/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Occam.PrefixFreeKraft
import EverythingIsALie.Foundations.Occam.RlePrefixCode
import EverythingIsALie.Foundations.RGAndLikelihood.MeasurementUncertainty
import EverythingIsALie.Foundations.Translators.GeneralYukawaFlavorCompiler
import EverythingIsALie.Foundations.Translators.ScalarPotentialCompiler
import EverythingIsALie.Gauge.StandardModel.CertifiedReductiveEnumerator
import EverythingIsALie.Gauge.StandardModel.BoundedWeightEnumerator

/-!
# Occam's-Razor Compiler Contract: Prefix-Free Lie Model Menu, Signature Grouping, and Two-Stage Scoring

Implements the discrete Lie-model specification, prefix-free binary encoding, size-bounded
anomaly-free menu contract, prediction-signature grouping, and corrected two-stage scoring gate:
1. Pure-data `LieModelSpec` (reductive gauge group, `ℤ₂` parities, chiral fermion multiplets,
   discrete scalar multiplets) with canonical derived `compiledYukawas` and `compiledScalarOps`.
2. Proved prefix-free encoder `lieModelEncoder : PrefixFreeEncoder LieModelSpec`, bit-length
   `descriptionLength`, Kraft share `modelAlphaShare`, remaining infinite-tail budget
   `remainingAlpha`, and infinite-menu false-discovery union bounds.
3. `BoundedLieMenu` and provably sound-and-complete `buildBoundedMenu`, with a verified concrete
   menu (`toyConsistentLieMenu`) spanning 1-gen SM, SM + `ν_R`, minimal `SU(5)`, `SO(10)` 16-plet,
   and vectorlike `SU(2)`/`SU(3)` models while rejecting anomalous decoys.
4. Polymorphic `groupBySignature` with proved soundness, completeness, key distinctness, and
   exact element-count conservation.
5. Corrected two-stage Occam contract (`passesUniformFitGate` + `beatsBaselineByMDL`), monotone
   `+1`-bit halving (`extra_bit_halves_allowed_chance_fit`), infinite-menu family-wise error
   theorem (`twoStage_familyWise_chanceFit_le_alpha`), `ContractRunReport`, and sharp sanity checks.
-/

open MeasureTheory Set
open EverythingIsALie.Gauge.CertifiedAnomalyEnumerator
open EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Gauge.BoundedWeightEnumerator

namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
/-! ## 1. Pure-Data Lie-Model Specification and Canonical Operator Compilation -/

/-- Pure-data scalar multiplet with gauge representations, integer `U(1)^r` charges, and `ℤ₂` parities. -/
@[ext] structure ScalarMultipletSpec (G : ReductiveGroup) (numZ2 : ℕ) where
  isReal : Bool
  reps : Fin G.simpleFactors.length → HighestWeight
  u1Charges : Fin G.numU1 → ℤ
  z2Charges : Fin numZ2 → Bool

instance (G : ReductiveGroup) (numZ2 : ℕ) : DecidableEq (ScalarMultipletSpec G numZ2) := fun a b =>
  decidable_of_iff (a.isReal = b.isReal ∧ a.reps = b.reps ∧ a.u1Charges = b.u1Charges ∧ a.z2Charges = b.z2Charges)
    ⟨fun ⟨h1, h2, h3, h4⟩ => by cases a; cases b; cases h1; cases h2; cases h3; cases h4; rfl,
     fun h => by subst h; exact ⟨rfl, rfl, rfl, rfl⟩⟩

instance (G : ReductiveGroup) : Repr (ChiralMultiplet G) where reprPrec f n := reprPrec (List.ofFn f.reps, List.ofFn f.u1Charges) n
instance (G : ReductiveGroup) (numZ2 : ℕ) : Repr (ScalarMultipletSpec G numZ2) where
  reprPrec s n := reprPrec (s.isReal, List.ofFn s.reps, List.ofFn s.u1Charges, List.ofFn s.z2Charges) n

/-- Complete discrete specification of a 4D gauge-symmetry Lie model (pure data, no `Prop` fields). -/
structure LieModelSpec where
  gauge : ReductiveGroup
  numZ2 : ℕ
  fermions : List (ChiralMultiplet gauge)
  fermionZ2 : List (List Bool)
  scalars : List (ScalarMultipletSpec gauge numZ2)

instance : DecidableEq LieModelSpec := fun a b => by
  cases a with | mk g1 z1 f1 fz1 s1 => cases b with | mk g2 z2 f2 fz2 s2 =>
    by_cases hg : g1 = g2
    · subst hg; by_cases hz : z1 = z2
      · subst hz
        exact decidable_of_iff (f1 = f2 ∧ fz1 = fz2 ∧ s1 = s2)
          ⟨fun ⟨h1, h2, h3⟩ => by subst h1; subst h2; subst h3; rfl, fun h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
      · exact isFalse fun h => hz (by cases h; rfl)
    · exact isFalse fun h => hg (by cases h; rfl)

instance : Repr LieModelSpec where reprPrec m n := reprPrec (m.gauge, m.numZ2, m.fermions, m.fermionZ2, m.scalars) n
def LieModelSpec.toYukawaSymmetry (m : LieModelSpec) : YukawaSymmetry := ⟨m.gauge, m.numZ2⟩
def LieModelSpec.chiralSpecies (m : LieModelSpec) : List (ChiralSpecies m.toYukawaSymmetry) :=
  (List.range m.fermions.length).filterMap fun idx =>
    match m.fermions[idx]? with
    | none => none
    | some f => let zList := m.fermionZ2.getD idx []
        some ⟨s!"f{idx}", 1, f.reps, fun a => (f.u1Charges a : ℚ), fun z => zList.getD z.1 false⟩
def LieModelSpec.scalarSpecies (m : LieModelSpec) : List (ScalarSpecies m.toYukawaSymmetry) :=
  (List.range m.scalars.length).filterMap fun idx =>
    match m.scalars[idx]? with
    | none => none | some s => some ⟨s!"s{idx}", s.isReal, s.reps, fun a => (s.u1Charges a : ℚ), s.z2Charges⟩

/-- Same-species (`leftIdx = rightIdx`) 1-generation Weyl bilinear symmetry check: since `ψ_α ψ^α`
is symmetric in 4D Lorentz indices, a single-generation same-species bilinear whose only nontrivial
simple factor is `SU(2)` must contract symmetrically (`twoI_s ≤ 2 * twoI_f ∧ (2 * twoI_f - twoI_s) % 4 = 0`).
Scope: fires only when `SU(2)` is the sole nontrivial simple factor (valid for color-singlet leptons
and scalars); colored same-species bilinears such as `d^c d^c` with a diquark (`3̄ ⊗ 3̄ → 3`
antisymmetric in color) require full tensor-product symmetrization before colored scalars enter the menu. -/
def isSymmetricSameSpeciesYukawa (m : LieModelSpec) (t : YukawaTerm) : Bool :=
  if t.leftIdx != t.rightIdx then true
  else match m.fermions[t.leftIdx]? with
    | none => false
    | some f => let sc := m.scalarSpecies
      (List.finRange m.gauge.simpleFactors.length).all fun i => match m.gauge.simpleFactors[i] with
        | .su 2 =>
          if !((List.finRange m.gauge.simpleFactors.length).all fun j => j == i ||
              (isTrivialRep m.gauge.simpleFactors[j] (f.reps j) && isTrivialRep m.gauge.simpleFactors[j] (scalarRefRep sc t.scalarRef j))) then true
          else let twoIf := (suDynkinLabels 2 (f.reps i)).getD 0 0
            let twoIs := match t.scalarRef with | .bare => 0 | _ => (suDynkinLabels 2 (scalarRefRep sc t.scalarRef i)).getD 0 0
            decide (twoIs ≤ 2 * twoIf) && (2 * twoIf - twoIs) % 4 == 0
        | _ => true
/-- All non-vanishing renormalizable Yukawa and bare Majorana operators allowed by the symmetry of `m`. -/
def LieModelSpec.compiledYukawas (m : LieModelSpec) : List YukawaTerm :=
  (compileYukawaOperators m.chiralSpecies m.scalarSpecies).filter (isSymmetricSameSpeciesYukawa m)
/-- All renormalizable scalar potential operators (`d = 2, 3, 4`) allowed by the symmetry of `m`. -/
def LieModelSpec.compiledScalarOps (m : LieModelSpec) : ScalarPotentialSummary :=
  compileScalarPotential m.scalarSpecies

/-! ## 2. Prefix-Free Binary Encoding of `LieModelSpec` and Infinite-Menu Kraft Bounds -/

private abbrev SimpleFactorCode := (ℕ ⊕ ℕ) ⊕ (ℕ ⊕ ((Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ Unit))))

private def simpleFactorToCode : SimpleFactor → SimpleFactorCode
  | .su n => .inl (.inl n) | .so n => .inl (.inr n) | .sp k => .inr (.inl k)
  | .g2   => .inr (.inr (.inl (.inl ()))) | .f4 => .inr (.inr (.inl (.inr ())))
  | .e6   => .inr (.inr (.inr (.inl ()))) | .e7 => .inr (.inr (.inr (.inr (.inl ()))))
  | .e8   => .inr (.inr (.inr (.inr (.inr ()))))

private lemma simpleFactorToCode_injective : Function.Injective simpleFactorToCode := by
  intro a b h; cases a <;> cases b <;> simp [simpleFactorToCode] at h <;> simp [h]

/-- Prefix-free encoder for compact simple Lie factors. -/
def simpleFactorEncoder : PrefixFreeEncoder SimpleFactor :=
  let excEnc : PrefixFreeEncoder ((Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ Unit))) :=
    (unitEncoder.sum unitEncoder).sum (unitEncoder.sum (unitEncoder.sum unitEncoder))
  ((eliasGammaEncoder.sum eliasGammaEncoder).sum (eliasGammaEncoder.sum excEnc)).comap
    simpleFactorToCode simpleFactorToCode_injective

/-- Prefix-free encoder for arbitrary compact reductive gauge groups `ReductiveGroup`. -/
def reductiveGroupEncoder : PrefixFreeEncoder ReductiveGroup :=
  ((listEncoder simpleFactorEncoder).prod eliasGammaEncoder).comap
    (fun G => (G.simpleFactors, G.numU1))
    (fun a b h => by cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)

/-- Prefix-free encoder for Euclidean highest weights `HighestWeight := List ℚ`. -/
def highestWeightEncoder : PrefixFreeEncoder HighestWeight := listEncoder ratEncoder

/-- Prefix-free encoder for `ChiralMultiplet G`. -/
def chiralMultipletEncoder (G : ReductiveGroup) : PrefixFreeEncoder (ChiralMultiplet G) :=
  ((finFunEncoder highestWeightEncoder).prod (finFunEncoder intEncoder)).comap
    (fun f => (f.reps, f.u1Charges))
    (fun a b h => by cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)

/-- Prefix-free encoder for `ScalarMultipletSpec G numZ2`. -/
def scalarMultipletEncoder (G : ReductiveGroup) (numZ2 : ℕ) :
    PrefixFreeEncoder (ScalarMultipletSpec G numZ2) :=
  (boolEncoder.prod ((finFunEncoder highestWeightEncoder).prod
    ((finFunEncoder intEncoder).prod (finFunEncoder boolEncoder)))).comap
    (fun s => (s.isReal, (s.reps, (s.u1Charges, s.z2Charges))))
    (fun a b h => by cases a; cases b; simp at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)

private abbrev LieModelSigma :=
  Σ (gn : ReductiveGroup × ℕ),
    List (ChiralMultiplet gn.1) × List (List Bool) × List (ScalarMultipletSpec gn.1 gn.2)

private def lieModelToSigma (m : LieModelSpec) : LieModelSigma :=
  ⟨(m.gauge, m.numZ2), (m.fermions, m.fermionZ2, m.scalars)⟩

private lemma lieModelToSigma_injective : Function.Injective lieModelToSigma := by
  intro a b h
  cases a with | mk g1 z1 f1 fz1 s1 => cases b with | mk g2 z2 f2 fz2 s2 =>
    simp only [lieModelToSigma, Sigma.mk.inj_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, hrest⟩
    rcases Prod.mk.inj (eq_of_heq hrest) with ⟨rfl, htail⟩
    rcases Prod.mk.inj htail with ⟨rfl, rfl⟩; rfl

/-- Multiplet-by-multiplet self-delimiting prefix-free binary encoder for `LieModelSpec`. -/
def rawLieModelEncoder : PrefixFreeEncoder LieModelSpec :=
  ((reductiveGroupEncoder.prod eliasGammaEncoder).sigma fun gn =>
    (listEncoder (chiralMultipletEncoder gn.1)).prod
      ((listEncoder (listEncoder boolEncoder)).prod
        (listEncoder (scalarMultipletEncoder gn.1 gn.2)))).comap
    lieModelToSigma lieModelToSigma_injective

/-- Order-preserving run-length prefix-free binary encoder over all `LieModelSpec`. -/
def rleLieModelEncoder : PrefixFreeEncoder LieModelSpec :=
  ((reductiveGroupEncoder.prod eliasGammaEncoder).sigma fun gn =>
    (rleListEncoder (chiralMultipletEncoder gn.1)).prod
      ((listEncoder (listEncoder boolEncoder)).prod
        (rleListEncoder (scalarMultipletEncoder gn.1 gn.2)))).comap
    lieModelToSigma lieModelToSigma_injective

/-- Single project-wide universal prefix-free binary encoder (`1 + min(L_raw, L_rle)`) for `LieModelSpec`. -/
def lieModelEncoder : PrefixFreeEncoder LieModelSpec :=
  rawLieModelEncoder.chooseShortest rleLieModelEncoder

/-- Raw multiplet-by-multiplet binary description length `L_raw(m)` in bits (diagnostic). -/
def rawDescriptionLength (m : LieModelSpec) : ℕ := rawLieModelEncoder.descLen m
/-- Run-length binary description length `L_rle(m)` in bits (diagnostic). -/
def rleDescriptionLength (m : LieModelSpec) : ℕ := rleLieModelEncoder.descLen m
/-- Unified prefix-free binary description length `L(m) = 1 + min(L_raw(m), L_rle(m))` in bits. -/
def descriptionLength (m : LieModelSpec) : ℕ := lieModelEncoder.descLen m
/-- Exact identity `descriptionLength m = 1 + min (rawDescriptionLength m) (rleDescriptionLength m)`. -/
theorem descriptionLength_eq_combined (m : LieModelSpec) :
    descriptionLength m = 1 + min (rawDescriptionLength m) (rleDescriptionLength m) :=
  chooseShortest_descLen rawLieModelEncoder rleLieModelEncoder m
/-- Order-sensitivity sanity check for `rleEncode`, `rleLieModelEncoder`, and `lieModelEncoder`. -/
theorem rleEncode_order_sensitive {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    rleEncode [a, b] ≠ rleEncode [b, a] ∧
    ∀ (G : ReductiveGroup) (f₁ f₂ : ChiralMultiplet G), f₁ ≠ f₂ →
      let m₁ : LieModelSpec := ⟨G, 0, [f₁, f₂], [], []⟩
      let m₂ : LieModelSpec := ⟨G, 0, [f₂, f₁], [], []⟩
      rleLieModelEncoder.encode m₁ ≠ rleLieModelEncoder.encode m₂ ∧
      lieModelEncoder.encode m₁ ≠ lieModelEncoder.encode m₂ := by
  refine ⟨rleEncode_order_sensitive_list hab, fun G f₁ f₂ hf => ?_⟩
  have hmne : (⟨G, 0, [f₁, f₂], [], []⟩ : LieModelSpec) ≠ ⟨G, 0, [f₂, f₁], [], []⟩ := fun h => by
    have hsig := congrArg lieModelToSigma h
    simp only [lieModelToSigma, Sigma.mk.inj_iff, true_and, heq_eq_eq, Prod.mk.injEq] at hsig
    exact hf (List.cons.inj hsig.1).1
  exact ⟨fun h => hmne (rleLieModelEncoder.injective h), fun h => hmne (lieModelEncoder.injective h)⟩
/-- Description-length probability share `α · 2^(-L(m))`. -/
def modelAlphaShare (α : ℚ) (m : LieModelSpec) : ℚ := alphaShare lieModelEncoder α m
/-- Unspent infinite-tail probability budget `α · (1 - ∑_{m ∈ menu} 2^(-L(m)))`. -/
def remainingAlpha (α : ℚ) (menu : List LieModelSpec) : ℚ :=
  remainingAlphaOf lieModelEncoder α menu

/-- **Infinite-Menu Kraft Inequality for `LieModelSpec`:** any duplicate-free menu satisfies
`∑_{m ∈ menu} 2^(-L(m)) ≤ 1`. -/
theorem lieModel_kraft_sum_le_one {menu : List LieModelSpec} (hnd : menu.Nodup) :
    (menu.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum ≤ 1 :=
  kraft_sum_list_le_one lieModelEncoder hnd

/-- **Remaining-`α` Non-Negativity and Conservation:** for `0 ≤ α` and any duplicate-free menu,
`0 ≤ remainingAlpha α menu` and `∑_{m ∈ menu} modelAlphaShare α m + remainingAlpha α menu = α`. -/
theorem remainingAlpha_nonneg {α : ℚ} (hα : 0 ≤ α) {menu : List LieModelSpec} (hnd : menu.Nodup) :
    0 ≤ remainingAlpha α menu ∧ (menu.map (modelAlphaShare α)).sum + remainingAlpha α menu = α :=
  ⟨remainingAlphaOf_nonneg lieModelEncoder hα hnd,
   alphaShare_sum_add_remainingAlphaOf lieModelEncoder α menu⟩

/-- **Infinite-Tail False-Discovery Union Bound:** for any duplicate-free bounded menu `menu` and
any disjoint finite extension `ext` of unseen models beyond the size bound, the unseen models'
total share is at most `remainingAlpha α menu` and the combined total stays `≤ α`. -/
theorem infinite_menu_false_discovery_le_alpha {α : ℚ} (hα : 0 ≤ α)
    {menu ext : List LieModelSpec} (hndM : menu.Nodup) (hndE : ext.Nodup)
    (hdisj : menu.Disjoint ext) :
    (ext.map (modelAlphaShare α)).sum ≤ remainingAlpha α menu ∧
    ((menu ++ ext).map (modelAlphaShare α)).sum ≤ α :=
  infinite_tail_alphaShare_le_remainingAlphaOf lieModelEncoder hα hndM hndE hdisj

/-! ## 3. Size-Bounded Anomaly-Free Menu and Concrete Verified Benchmark Menu -/

/-- Duplicate-free, anomaly-free menu of `LieModelSpec`s whose description lengths are bounded
above by `sizeBound` bits (`sizeBound` is an upper bound on members of `models`, not by itself
a claim that every anomaly-free model with `descriptionLength m ≤ sizeBound` is included). -/
structure BoundedLieMenu where
  sizeBound : ℕ
  models : List LieModelSpec
  nodup : models.Nodup
  allWithinBound : ∀ m ∈ models, descriptionLength m ≤ sizeBound
  allAnomalyFree : ∀ m ∈ models, IsReductiveAnomalyFree m.gauge m.fermions

/-- Build a deduplicated, size-bounded, anomaly-checked menu from a candidate pool. -/
def buildBoundedMenu (sizeBound : ℕ) (candidates : List LieModelSpec) : BoundedLieMenu where
  sizeBound := sizeBound
  models := candidates.dedup.filter fun m => decide (descriptionLength m ≤ sizeBound ∧ IsReductiveAnomalyFree m.gauge m.fermions)
  nodup := (List.nodup_dedup candidates).filter _
  allWithinBound _ hm := (decide_eq_true_eq.mp (List.mem_filter.mp hm).2).1
  allAnomalyFree _ hm := (decide_eq_true_eq.mp (List.mem_filter.mp hm).2).2

/-- **Completeness of `buildBoundedMenu`:** every anomaly-free candidate within `sizeBound` bits
appears in the bounded menu, and nothing else does. -/
theorem mem_buildBoundedMenu_iff (sizeBound : ℕ) (candidates : List LieModelSpec) (m : LieModelSpec) :
    m ∈ (buildBoundedMenu sizeBound candidates).models ↔
      m ∈ candidates ∧ descriptionLength m ≤ sizeBound ∧ IsReductiveAnomalyFree m.gauge m.fermions := by
  simp only [buildBoundedMenu, List.mem_filter, List.mem_dedup, decide_eq_true_eq]

/-! ### Concrete Verified Menu (SM, SM + `ν_R`, Minimal `SU(5)`, `SO(10)`, Vectorlike Models + Decoys) -/

def sm1GenModel : LieModelSpec := ⟨smGroup, 0, attachSM smHypercharge, [], [⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩]⟩
def sm1GenNuRModel : LieModelSpec := ⟨smGroup, 0, attachSM smHypercharge ++ [⟨![hwTrivial, hwTrivial], ![0]⟩], [], [⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩]⟩
def su5MinimalModel : LieModelSpec := ⟨su5Group, 0, su5Spec, [], [⟨false, ![hwSUFund], Fin.elim0, Fin.elim0⟩]⟩
def so10SpinorModel : LieModelSpec := ⟨so10Group, 0, so10Spec, [], []⟩
def su2VectorlikeModel : LieModelSpec := ⟨⟨[.su 2], 0⟩, 0, [⟨![hwSUFund], Fin.elim0⟩, ⟨![hwSUFund], Fin.elim0⟩], [], []⟩
def su3VectorlikeModel : LieModelSpec := ⟨⟨[.su 3], 0⟩, 0, [⟨![hwSUFund], Fin.elim0⟩, ⟨![hwSUAntifund 3], Fin.elim0⟩], [], []⟩
def anomalousSU3Decoy : LieModelSpec := ⟨⟨[.su 3], 0⟩, 0, [⟨![hwSUFund], Fin.elim0⟩], [], []⟩
def anomalousSU2WittenDecoy : LieModelSpec := ⟨⟨[.su 2], 0⟩, 0, [⟨![hwSUFund], Fin.elim0⟩], [], []⟩
def anomalousSMNoLeptonDecoy : LieModelSpec :=
  ⟨smGroup, 0, attachCharges [![hwSUFund, hwSUFund], ![hwSUAntifund 3, hwTrivial], ![hwSUAntifund 3, hwTrivial], ![hwTrivial, hwTrivial]]
    (fun i _ => (![1, -4, 2, 6] : Fin 4 → ℤ) i), [], [⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩]⟩
def toyCandidatePool : List LieModelSpec :=
  [sm1GenModel, sm1GenNuRModel, su5MinimalModel, so10SpinorModel, su2VectorlikeModel, su3VectorlikeModel,
   anomalousSU3Decoy, anomalousSU2WittenDecoy, anomalousSMNoLeptonDecoy]
def toyConsistentLieMenu : BoundedLieMenu := buildBoundedMenu 128 toyCandidatePool

/-- Exact membership, decoy rejection, and compiled-operator verification for `toyConsistentLieMenu`. -/
theorem toyConsistentLieMenu_verified :
    toyConsistentLieMenu.models =
      [sm1GenModel, sm1GenNuRModel, su5MinimalModel, so10SpinorModel,
       su2VectorlikeModel, su3VectorlikeModel] ∧
    toyConsistentLieMenu.models.length = 6 ∧
    anomalousSU3Decoy ∉ toyConsistentLieMenu.models ∧
    anomalousSU2WittenDecoy ∉ toyConsistentLieMenu.models ∧
    anomalousSMNoLeptonDecoy ∉ toyConsistentLieMenu.models ∧
    sm1GenModel.compiledYukawas.length = 3 ∧
    sm1GenModel.compiledScalarOps.rawRealCouplings = 2 ∧
    sm1GenNuRModel.compiledYukawas.length = 5 ∧
    su5MinimalModel.compiledYukawas.length = 2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Exact unified prefix-free binary description lengths (in bits) of all 6 models in `toyConsistentLieMenu`. -/
theorem toyConsistentLieMenu_descriptionLengths :
    descriptionLength sm1GenModel = 124 ∧
    descriptionLength sm1GenNuRModel = 128 ∧
    descriptionLength su5MinimalModel = 67 ∧
    descriptionLength so10SpinorModel = 60 ∧
    descriptionLength su2VectorlikeModel = 27 ∧
    descriptionLength su3VectorlikeModel = 39 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 4. Prediction-Signature Grouping -/

/-- Insert `(s, a)` into the matching signature bucket, or append a new bucket. -/
def insertBySignature {α σ : Type*} [DecidableEq σ] (s : σ) (a : α) :
    List (σ × List α) → List (σ × List α)
  | [] => [(s, [a])]
  | (s', grp) :: rest =>
    if s = s' then (s', a :: grp) :: rest else (s', grp) :: insertBySignature s a rest

/-- Group models sharing identical prediction signatures so each distinct signature is scored once. -/
def groupBySignature {α σ : Type*} [DecidableEq σ] (sig : α → σ) :
    List α → List (σ × List α)
  | [] => []
  | a :: xs => insertBySignature (sig a) a (groupBySignature sig xs)

private lemma insertBySignature_invariants {α σ : Type*} [DecidableEq σ]
    (sig : α → σ) (a : α) {gs : List (σ × List α)}
    (hnonempty : ∀ p ∈ gs, p.2 ≠ [] ∧ ∀ m ∈ p.2, sig m = p.1)
    (hkeys : (gs.map Prod.fst).Nodup) :
    (∀ p ∈ insertBySignature (sig a) a gs, p.2 ≠ [] ∧ ∀ m ∈ p.2, sig m = p.1) ∧
    ((insertBySignature (sig a) a gs).map Prod.fst).Nodup ∧
    (∀ m, (∃ grp, (sig m, grp) ∈ insertBySignature (sig a) a gs ∧ m ∈ grp) ↔
      m = a ∨ ∃ grp, (sig m, grp) ∈ gs ∧ m ∈ grp) ∧
    ((insertBySignature (sig a) a gs).map fun p => p.2.length).sum =
      (gs.map fun p => p.2.length).sum + 1 := by
  induction gs with
  | nil =>
    refine ⟨by simp [insertBySignature], by simp [insertBySignature], fun m => ?_, by simp [insertBySignature]⟩
    exact ⟨fun ⟨g, hg, hmg⟩ => by simp only [insertBySignature, List.mem_singleton, Prod.mk.injEq] at hg; exact Or.inl (by simpa [hg.2] using hmg),
      fun h => h.elim (fun hma => ⟨[a], by simp [insertBySignature, hma], by simp [hma]⟩) (fun ⟨_, hg, _⟩ => by simp at hg)⟩
  | cons p rest ih =>
    rcases p with ⟨s', grp⟩
    simp only [List.map_cons, List.nodup_cons] at hkeys
    have hrest_ne : ∀ q ∈ rest, q.2 ≠ [] ∧ ∀ m ∈ q.2, sig m = q.1 := fun q hq => hnonempty q (by simp [hq])
    have hp_ne : grp ≠ [] ∧ ∀ m ∈ grp, sig m = s' := hnonempty (s', grp) (by simp)
    by_cases heq : sig a = s'
    · simp only [insertBySignature, heq, ↓reduceIte]
      refine ⟨fun q hq => (List.mem_cons.mp hq).elim
        (fun h => h ▸ ⟨List.cons_ne_nil _ _, fun m hm => (List.mem_cons.mp hm).elim (· ▸ heq) (hp_ne.2 m)⟩)
        (hrest_ne q), by simpa [List.map_cons, List.nodup_cons] using hkeys, fun m => ?_, by simp; omega⟩
      constructor
      · rintro ⟨g, hg, hmg⟩
        rcases List.mem_cons.mp hg with hhead | htail
        · rcases Prod.mk.inj hhead with ⟨hs, hg_eq⟩; rw [hg_eq] at hmg
          exact (List.mem_cons.mp hmg).elim Or.inl fun hmg' => Or.inr ⟨grp, by simp [hs], hmg'⟩
        · exact Or.inr ⟨g, List.mem_cons_of_mem _ htail, hmg⟩
      · rintro (hma | ⟨g, hg, hmg⟩)
        · exact ⟨a :: grp, by simp [hma, heq], by simp [hma]⟩
        · rcases List.mem_cons.mp hg with hhead | htail
          · rcases Prod.mk.inj hhead with ⟨hs, hg_eq⟩
            exact ⟨a :: grp, by simp [hs], List.mem_cons_of_mem _ (hg_eq ▸ hmg)⟩
          · exact ⟨g, List.mem_cons_of_mem _ htail, hmg⟩
    · simp only [insertBySignature, heq, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := ih hrest_ne hkeys.2
      refine ⟨fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hp_ne) (h1 q), ?_, fun m => ?_, by simp [h4]; omega⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, h2⟩
        rcases List.mem_map.mp hmem with ⟨⟨s'', g''⟩, hg'', hs''⟩
        dsimp at hs''; rw [hs''] at hg''
        obtain ⟨hgne, hgsig⟩ := h1 (s', g'') hg''
        rcases List.exists_mem_of_ne_nil g'' hgne with ⟨m, hmg⟩
        have hmsig : sig m = s' := hgsig m hmg
        rcases (h3 m).mp ⟨g'', hmsig ▸ hg'', hmg⟩ with hma | ⟨g₀, hg₀, _⟩
        · exact heq (hma ▸ hmsig)
        · exact hkeys.1 (List.mem_map.mpr ⟨(sig m, g₀), hg₀, hmsig⟩)
      · constructor
        · rintro ⟨g, hg, hmg⟩
          rcases List.mem_cons.mp hg with hhead | htail
          · rcases Prod.mk.inj hhead with ⟨hs, hg_eq⟩; exact Or.inr ⟨grp, by simp [hs], hg_eq ▸ hmg⟩
          · exact ((h3 m).mp ⟨g, htail, hmg⟩).elim Or.inl fun ⟨g₀, hg₀, hmg₀⟩ =>
              Or.inr ⟨g₀, List.mem_cons_of_mem _ hg₀, hmg₀⟩
        · rintro (hma | ⟨g, hg, hmg⟩)
          · rcases (h3 m).mpr (Or.inl hma) with ⟨g, hg, hgm⟩; exact ⟨g, List.mem_cons_of_mem _ hg, hgm⟩
          · rcases List.mem_cons.mp hg with hhead | htail
            · rcases Prod.mk.inj hhead with ⟨hs, hg_eq⟩; exact ⟨grp, by simp [hs], hg_eq ▸ hmg⟩
            · rcases (h3 m).mpr (Or.inr ⟨g, htail, hmg⟩) with ⟨g₀, hg₀, hmg₀⟩
              exact ⟨g₀, List.mem_cons_of_mem _ hg₀, hmg₀⟩

/-- **Soundness and Completeness of `groupBySignature`:** every class is nonempty with matching
signature, class signatures are pairwise distinct, every model belongs to its exact signature
class, and total model count is preserved. -/
theorem groupBySignature_sound_and_complete {α σ : Type*} [DecidableEq σ]
    (sig : α → σ) (xs : List α) :
    let groups := groupBySignature sig xs
    (∀ p ∈ groups, p.2 ≠ [] ∧ ∀ m ∈ p.2, sig m = p.1) ∧
    (groups.map Prod.fst).Nodup ∧
    (∀ m, m ∈ xs ↔ ∃ grp, (sig m, grp) ∈ groups ∧ m ∈ grp) ∧
    (groups.map fun p => p.2.length).sum = xs.length := by
  induction xs with
  | nil => simp [groupBySignature]
  | cons a xs ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨g1, g2, g3, g4⟩ := insertBySignature_invariants sig a h1 h2
    refine ⟨g1, g2, fun m => ?_, by simp [groupBySignature, g4, h4]⟩
    simpa [groupBySignature, List.mem_cons, h3 m] using (g3 m).symm

/-! ## 5. Corrected Two-Stage Occam Contract, Family-Wise Error Bound, and Contract Report -/

/-- Outcome of running the physical translator on a single `LieModelSpec`. -/
inductive TranslatorVerdict where
  | cannotScore (reason : String)
  | scored (testedDials totalDials testedDof : ℕ) (chi2Val : ℚ) (satisfiesLimits : Bool) (chanceFitBound : ℚ)
  deriving DecidableEq, Repr

/-- Pre-registered global significance level `α = 0.05 = 1/20`. -/
def preRegisteredAlpha : ℚ := 1 / 20

/-- **Stage 1 — Uniform Goodness-of-Fit Gate:** every model faces the identical `χ²` cutoff
`chi2Cutoff testedDof` (independent of description length) and must satisfy all one-sided limits. -/
def passesUniformFitGate (chi2Cutoff : ℕ → ℚ) : TranslatorVerdict → Bool
  | .cannotScore _ => false
  | .scored _ _ testedDof chi2Val satisfiesLimits _ =>
      satisfiesLimits && decide (chi2Val ≤ chi2Cutoff testedDof)

/-- **Stage 2 — Description-Length Beat-Baseline Gate:** a model beats `StructurelessBaseline`
iff it passes Stage 1, has `0 < testedDof`, and satisfies `chanceFitBound < α · 2^(-L(m))`. -/
def beatsBaselineByMDL (α : ℚ) (chi2Cutoff : ℕ → ℚ) (m : LieModelSpec) (v : TranslatorVerdict) : Bool :=
  match v with
  | .cannotScore _ => false
  | .scored _ _ testedDof _ _ chanceFitBound =>
      passesUniformFitGate chi2Cutoff v &&
      decide (0 < testedDof) &&
      decide (chanceFitBound < modelAlphaShare α m)

/-- Extract the rational chance-fit bound of a `TranslatorVerdict` (`0` when unscored). -/
def TranslatorVerdict.chanceFit : TranslatorVerdict → ℚ
  | .cannotScore _ => 0
  | .scored _ _ _ _ _ b => b

/-- **Monotone Occam Penalty Theorem:** each extra bit of description length halves the allowed
chance-fit probability `modelAlphaShare α m`, demanding twice the experimental precision. -/
theorem extra_bit_halves_allowed_chance_fit (α : ℚ) {m₁ m₂ : LieModelSpec}
    (h : descriptionLength m₂ = descriptionLength m₁ + 1) :
    modelAlphaShare α m₂ = modelAlphaShare α m₁ / 2 ∧
    (0 < α → modelAlphaShare α m₂ < modelAlphaShare α m₁) := by
  have hhalf := extra_bit_halves_alphaShare lieModelEncoder α h
  refine ⟨hhalf, fun hα => ?_⟩
  have hpos := alphaShare_pos lieModelEncoder hα m₁
  change alphaShare lieModelEncoder α m₂ < alphaShare lieModelEncoder α m₁
  rw [hhalf]; linarith

/-- Shorter description length never makes Stage 2 harder for the same translator verdict. -/
theorem beatsBaselineByMDL_mono_descLen {α : ℚ} (hα : 0 ≤ α) (chi2Cutoff : ℕ → ℚ)
    {m₁ m₂ : LieModelSpec} (hlen : descriptionLength m₁ ≤ descriptionLength m₂)
    (v : TranslatorVerdict) (hwin : beatsBaselineByMDL α chi2Cutoff m₂ v = true) :
    beatsBaselineByMDL α chi2Cutoff m₁ v = true := by
  cases v with
  | cannotScore _ => simp [beatsBaselineByMDL] at hwin
  | scored td tot dof c2 lim b =>
    simp only [beatsBaselineByMDL, Bool.and_eq_true, decide_eq_true_eq] at hwin ⊢
    exact ⟨hwin.1, lt_of_lt_of_le hwin.2 (alphaShare_anti_descLen lieModelEncoder hα hlen)⟩

/-- **Infinite-Menu Family-Wise Error Theorem:** across any duplicate-free menu of `LieModelSpec`s,
if every winning model passing Stage 2 has acceptance-tube volume fraction bounded by its
`chanceFitBound`, the combined union volume fraction over all winners is bounded by
`α · (1 - remainingAlpha α menu / α)` and strictly less than `α`. -/
theorem twoStage_familyWise_chanceFit_le_alpha {n : ℕ} {α : ℚ} (hα : 0 < α)
    (chi2Cutoff : ℕ → ℚ) {menu : List LieModelSpec} (hnd : menu.Nodup)
    (verdict : LieModelSpec → TranslatorVerdict)
    (B : Set (Obs n)) (T : LieModelSpec → Set (Obs n))
    (hnn : ∀ m ∈ menu, 0 ≤ (verdict m).chanceFit)
    (hvol : ∀ m ∈ menu,
      volume (B ∩ T m) / volume B ≤ ENNReal.ofReal (((verdict m).chanceFit : ℚ) : ℝ)) :
    let winners := menu.filter fun m => beatsBaselineByMDL α chi2Cutoff m (verdict m)
    volume (B ∩ ⋃ m ∈ winners, T m) / volume B ≤
      ENNReal.ofReal ((α * (1 - remainingAlpha α menu / α) : ℚ) : ℝ) ∧
    volume (B ∩ ⋃ m ∈ winners, T m) / volume B < ENNReal.ofReal (α : ℝ) := by
  intro winners
  have hsub : ∀ m ∈ winners, m ∈ menu := fun m hm => (List.mem_filter.mp hm).1
  have hlt : ∀ m ∈ winners, (verdict m).chanceFit < modelAlphaShare α m := fun m hm => by
    have hwin := (List.mem_filter.mp hm).2
    cases hv : verdict m with
    | cannotScore _ => simp [beatsBaselineByMDL, hv] at hwin
    | scored td tot dof c2 lim b =>
      simp only [beatsBaselineByMDL, hv, Bool.and_eq_true, decide_eq_true_eq] at hwin
      simpa [TranslatorVerdict.chanceFit] using hwin.2
  have hEq : α * (1 - remainingAlpha α menu / α) = α - remainingAlpha α menu := by
    have hne : α ≠ 0 := hα.ne'; field_simp [hne]
  rw [hEq]
  exact measure_iUnion_le_alpha_of_prefixFree lieModelEncoder hα hnd hsub B T
    (fun m => (verdict m).chanceFit)
    (fun m hm => hnn m (hsub m hm)) hlt (fun m hm => hvol m (hsub m hm))

/-- Provenance classification of reported quantities (`proved`, `computed`, or `encoded`). -/
inductive ProvenanceTag where
  | proved | computed | encoded
  deriving DecidableEq, Repr

/-- Standard report structure for an Occam's-razor compiler run over a bounded menu. -/
structure ContractRunReport where
  sizeReached : ℕ
  totalMenuCount : ℕ
  scoredCount : ℕ
  distinctSignatureCount : ℕ
  preRegisteredAlpha : ℚ
  remainingAlpha : ℚ
  directOnlyWinners : List LieModelSpec
  fullRunWinners : List LieModelSpec
  allTiesPreserved : Bool
  provenanceTag : ProvenanceTag
  deriving DecidableEq, Repr

/-- Fraction of bounded-menu models successfully scored by the translator. -/
def ContractRunReport.coverage (r : ContractRunReport) : ℚ := (r.scoredCount : ℚ) / (r.totalMenuCount : ℚ)

/-! ## 6. Concrete Grouping, Kraft-Remainder, Report, and Two-Stage Sanity Checks -/

/-- Exact signature grouping on `toyConsistentLieMenu`: 6 models collapse to 5 distinct gauge groups
(`sm1GenModel` and `sm1GenNuRModel` share `smGroup`), while all 6 models are conserved. -/
theorem toyConsistentLieMenu_gauge_grouping :
    let groups := groupBySignature LieModelSpec.gauge toyConsistentLieMenu.models
    groups.length = 5 ∧ (groups.map fun p => p.2.length).sum = 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Exact non-vacuous Kraft remainder on `toyConsistentLieMenu` at `α = 1/20`. -/
theorem toyConsistentLieMenu_kraft_remainder :
    0 < remainingAlpha preRegisteredAlpha toyConsistentLieMenu.models ∧
    remainingAlpha preRegisteredAlpha toyConsistentLieMenu.models < preRegisteredAlpha ∧
    49999 / 1000000 < remainingAlpha preRegisteredAlpha toyConsistentLieMenu.models :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Example contract report populated directly from `toyConsistentLieMenu`. -/
def toyContractRunReport : ContractRunReport :=
  ⟨toyConsistentLieMenu.sizeBound, toyConsistentLieMenu.models.length,
   toyConsistentLieMenu.models.length,
   (groupBySignature LieModelSpec.gauge toyConsistentLieMenu.models).length,
   preRegisteredAlpha, remainingAlpha preRegisteredAlpha toyConsistentLieMenu.models,
   [], [], true, .proved⟩

theorem toyContractRunReport_sanity :
    toyContractRunReport.sizeReached = 128 ∧ toyContractRunReport.totalMenuCount = 6 ∧
    toyContractRunReport.distinctSignatureCount = 5 ∧ toyContractRunReport.coverage = 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Sharp two-stage gate sanity checks: uniform Stage 1 rejects high `χ²`, Stage 2 rejects
zero-prediction accommodation (`testedDof = 0`), and a `+1`-bit description-length increase
flips a borderline winner at `3/4` of its `α`-share to a non-winner. -/
theorem twoStage_gate_sanity_and_counterexamples (m₁ m₂ : LieModelSpec)
    (hplus : descriptionLength m₂ = descriptionLength m₁ + 1) :
    let cut : ℕ → ℚ := fun d => if d = 1 then 384 / 100 else 10
    let share₁ := modelAlphaShare preRegisteredAlpha m₁
    let goodV := TranslatorVerdict.scored 2 2 1 (1 / 2) true (3 * share₁ / 4)
    let badFitV := TranslatorVerdict.scored 2 2 1 5 true 0
    let zeroDofV := TranslatorVerdict.scored 2 2 0 0 true 0
    passesUniformFitGate cut goodV = true ∧
    passesUniformFitGate cut badFitV = false ∧
    beatsBaselineByMDL preRegisteredAlpha cut m₁ goodV = true ∧
    beatsBaselineByMDL preRegisteredAlpha cut m₂ goodV = false ∧
    beatsBaselineByMDL preRegisteredAlpha cut m₁ badFitV = false ∧
    beatsBaselineByMDL preRegisteredAlpha cut m₁ zeroDofV = false := by
  intro cut share₁ goodV badFitV zeroDofV
  have hpos : 0 < share₁ := alphaShare_pos lieModelEncoder (by norm_num [preRegisteredAlpha]) m₁
  have hhalf : modelAlphaShare preRegisteredAlpha m₂ = share₁ / 2 :=
    (extra_bit_halves_allowed_chance_fit preRegisteredAlpha hplus).1
  refine ⟨by simp [passesUniformFitGate, cut, goodV]; norm_num,
    by simp [passesUniformFitGate, cut, badFitV]; norm_num,
    by simp only [beatsBaselineByMDL, passesUniformFitGate, cut, goodV, Bool.and_eq_true,
        decide_eq_true_eq]; exact ⟨⟨⟨trivial, by norm_num⟩, by omega⟩, by linarith⟩,
    by simp only [beatsBaselineByMDL, passesUniformFitGate, cut, goodV, hhalf, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]; right; linarith,
    by simp [beatsBaselineByMDL, passesUniformFitGate, cut, badFitV]; norm_num,
    by simp [beatsBaselineByMDL, passesUniformFitGate, cut, zeroDofV]⟩

end EverythingIsALie.Foundations.Occam