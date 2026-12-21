/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Translators.SymbolicSMChiralEmergence
import EverythingIsALie.Foundations.Occam.DescriptionLengthOccamRun
import Mathlib.Data.Prod.Lex

/-!
# Algorithmic Scalar-Sector Generation and Structural-Box 1-Gen SM Occam Run

Combines the emergent chiral `SU(3) × SU(2) × U(1)` fermion spectra from
`SymbolicSMChiralEmergence` with an algorithmic generator of all canonical color-singlet scalar
sectors (`0 ≤ len ≤ 2`, `I ∈ {0, 1/2, 1}`, `|Y| ≤ 1`) to build a provably duplicate-free,
anomaly-free `BoundedLieMenu` (`546` models) complete for this exact structural box, and executes
the dual Occam compiler run (`runStep4DualReport`) via signature grouping:
1. Algorithmic single-scalar and `≤ 2`-multiplet scalar-sector generators (`allSingleScalars`,
   `enumScalarSectorsUpTo2`) with exact completeness and duplicate-freeness proofs.
2. Structural-box menu `smStructuralBoxMenu` (`sizeBound = 200` bits is an upper bound on members
   of the box, NOT an enumeration of all models `≤ 200` bits) crossing all `4` emergent `k = 5`
   chiral families (modulo `3 ↔ 3̄`) and all `3` emergent `k = 6` single-multiplet SM extensions
   (`SM + ν_R` Majorana, `SM + ν_R` Dirac with `U(1)_{B-L}`, Type-III `SM + Σ`) with all `78`
   scalar sectors (`546` consistent models, `mem_smStructuralBoxMenu_iff`). Outside the box (all
   covered by `remainingAlpha`): representation-level vector-like or `coneDim ≥ 2` `k ≤ 5`
   spectra (`87` multisets), `19` chiral `k ≤ 5` spectra with an uncharged multiplet or no `U(1)`
   charge (`16` with a zero-charge multiplet and `3` with `coneDim = 0`), other `k = 6` and `k ≥ 7`
   spectra, colored or `I > 1`/`|Y| > 1`/`≥ 3`-multiplet scalar sectors (e.g. Zee–Babu `Y = 2`,
   Zee 2HDM + `h⁺`), and all other gauge groups (e.g. broken `SU(5)` at `93` bits, broken `SO(10)`
   at `141` bits; unbroken `SU(5)` at `67` bits and `SO(10)` at `60` bits are `.cannotScore`).
3. Certified translator and description-length factorizations (`translate_pair_eq`,
   `descriptionLength_mkStructuralModel_cached`), measure-theoretic infinite-tail family-wise
   error soundness (`step4_structural_run_familyWise_sound`), Kraft remainder bounds, and
   kernel-certified structural-box dual run (`step4_structural_box_sm_run_certified`).
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Gauge.CertifiedReductive EverythingIsALie.Foundations
namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
/-! ## 1. Algorithmic Color-Singlet Scalar-Sector Generator (`0 ≤ len ≤ 2`, `I ≤ 1`, `|Y| ≤ 1`) -/
/-- Pure-data color-singlet scalar multiplet (`isReal`, `twoI = 2 I ∈ {0, 1, 2}`, `q6Y = 6 Y ∈ {0, 3, 6}`). -/
structure SingleScalarSpec where
  isReal : Bool
  twoI   : ℕ
  q6Y    : ℕ
  deriving DecidableEq, Repr

/-- Valid color-singlet scalar bounds: `I ∈ {0, 1/2, 1}`, `Y ∈ {0, 1/2, 1}`, and real scalars
require `Y = 0` and integer isospin `I ∈ {0, 1}` (since `I = 1/2` is pseudoreal). -/
def IsValidSingleScalar (s : SingleScalarSpec) : Prop :=
  s.twoI ∈ ([0, 1, 2] : List ℕ) ∧ s.q6Y ∈ ([0, 3, 6] : List ℕ) ∧
  (s.isReal = true → s.q6Y = 0 ∧ (s.twoI = 0 ∨ s.twoI = 2))
def isValidSingleScalarBool (s : SingleScalarSpec) : Bool :=
  ([0, 1, 2] : List ℕ).contains s.twoI && ([0, 3, 6] : List ℕ).contains s.q6Y &&
  (!s.isReal || (s.q6Y == 0 && (s.twoI == 0 || s.twoI == 2)))
lemma isValidSingleScalarBool_eq_true (s : SingleScalarSpec) :
    isValidSingleScalarBool s = true ↔ IsValidSingleScalar s := by
  simp only [isValidSingleScalarBool, IsValidSingleScalar, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, beq_iff_eq]
  cases s.isReal <;> simp [and_assoc]
private def SingleScalarSpec.lexKey (s : SingleScalarSpec) : ℕ ×ₗ ℕ ×ₗ Bool := toLex (s.twoI, toLex (s.q6Y, !s.isReal))
private lemma SingleScalarSpec.lexKey_injective : Function.Injective SingleScalarSpec.lexKey := by
  intro a b h; cases a; cases b; simp only [lexKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Bool.not_inj_iff] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
instance : LinearOrder SingleScalarSpec := LinearOrder.lift' SingleScalarSpec.lexKey SingleScalarSpec.lexKey_injective

/-- Algorithmic enumeration of all valid single color-singlet scalars (`11` total). -/
def allSingleScalars : List SingleScalarSpec :=
  ([0, 1, 2] : List ℕ).flatMap fun twoI => ([0, 3, 6] : List ℕ).flatMap fun q6Y =>
    ([true, false]).filterMap fun isR => let s : SingleScalarSpec := ⟨isR, twoI, q6Y⟩; if isValidSingleScalarBool s then some s else none
theorem allSingleScalars_complete_and_ordered :
    allSingleScalars.length = 11 ∧ allSingleScalars.Pairwise (· < ·) ∧ allSingleScalars.Nodup ∧
    ∀ s : SingleScalarSpec, s ∈ allSingleScalars ↔ IsValidSingleScalar s := by
  have hpw : allSingleScalars.Pairwise (· < ·) := by have hlt : ∀ a b : SingleScalarSpec, a < b ↔ a.lexKey < b.lexKey := fun _ _ => Iff.rfl; simp only [hlt]; decide
  refine ⟨by decide, hpw, by decide, fun s => ?_⟩
  simp only [allSingleScalars, List.mem_flatMap, List.mem_filterMap, ← isValidSingleScalarBool_eq_true]; constructor
  · rintro ⟨twoI, _, q6Y, _, isR, _, hif⟩; by_cases hv : isValidSingleScalarBool ⟨isR, twoI, q6Y⟩ = true
    · simp only [hv, ↓reduceIte, Option.some.injEq] at hif; subst hif; exact hv
    · simp [hv] at hif
  · intro hv; have hv' := (isValidSingleScalarBool_eq_true s).mp hv
    exact ⟨s.twoI, hv'.1, s.q6Y, hv'.2.1, s.isReal, by cases s.isReal <;> simp, by simp [hv]⟩
/-- Algorithmic enumeration of ALL canonical sorted color-singlet scalar sectors of length `0 ≤ len ≤ 2` (`78` total). -/
def enumScalarSectorsUpTo2 : List (List SingleScalarSpec) := [[]] ++ enumMultisets allSingleScalars 2
theorem mem_enumScalarSectorsUpTo2_iff (sc : List SingleScalarSpec) :
    sc ∈ enumScalarSectorsUpTo2 ↔ sc.length ≤ 2 ∧ sc.Pairwise (· ≤ ·) ∧ ∀ s ∈ sc, IsValidSingleScalar s := by
  have hpw := allSingleScalars_complete_and_ordered.2.1; have hmem := allSingleScalars_complete_and_ordered.2.2.2
  simp only [enumScalarSectorsUpTo2, List.mem_append, List.mem_singleton, mem_enumMultisets_iff hpw 2, hmem]; constructor
  · rintro (rfl | ⟨_, hle, hpwS, hm⟩); simp; exact ⟨hle, hpwS, hm⟩
  · rintro ⟨hle, hpwS, hm⟩; cases sc with | nil => left; rfl | cons _ _ => right; exact ⟨by simp, hle, hpwS, hm⟩
theorem enumScalarSectorsUpTo2_nodup : enumScalarSectorsUpTo2.Nodup ∧ enumScalarSectorsUpTo2.length = 78 := by
  have hpw := allSingleScalars_complete_and_ordered.2.1; refine ⟨?_, by decide +kernel⟩
  rw [enumScalarSectorsUpTo2, List.nodup_append]
  refine ⟨List.nodup_singleton [], enumMultisets_nodup hpw 2, fun l₁ hl₁ l₂ hl₂ hEq => ?_⟩
  rw [List.mem_singleton.mp hl₁] at hEq; subst hEq; have h1 := ((mem_enumMultisets_iff hpw 2 []).mp hl₂).1; simp at h1
/-! ## 2. Structural-Box Menu Crossing Emergent Fermions × All `78` Scalar Sectors -/
inductive EmergentFermionFamily where
  | sm5 | lepTriplet5 | quarkTriplet5 | doubleTriplet5 | smNuRMaj | smNuRDirac | smTypeIIISigma
  deriving DecidableEq, Repr
def allEmergentFermionFamilies : List EmergentFermionFamily :=
  [.sm5, .lepTriplet5, .quarkTriplet5, .doubleTriplet5, .smNuRMaj, .smNuRDirac, .smTypeIIISigma]
def EmergentFermionFamily.gauge : EmergentFermionFamily → ReductiveGroup | .smNuRDirac => smBmLGroup | _ => smGroup
def EmergentFermionFamily.fermions : (f : EmergentFermionFamily) → List (ChiralMultiplet f.gauge)
  | .sm5            => attachSMRepCharges [.r11, .r12, .r32, .r3b1, .r3b1] [6, -3, 1, -4, 2]
  | .lepTriplet5    => attachSMRepCharges [.r12, .r13, .r32, .r3b1, .r3b1] [9, -6, 5, -2, -8]
  | .quarkTriplet5  => attachSMRepCharges [.r11, .r12, .r31, .r32, .r3b3] [18, -9, -16, 11, -2]
  | .doubleTriplet5 => attachSMRepCharges [.r12, .r13, .r31, .r32, .r3b3] [27, -18, -20, 7, 2]
  | .smNuRMaj       => attachSMRepCharges [.r11, .r11, .r12, .r32, .r3b1, .r3b1] [0, 6, -3, 1, -4, 2]
  | .smNuRDirac     => sm1GenNuRDiracModel.fermions
  | .smTypeIIISigma => attachSMRepCharges [.r11, .r12, .r13, .r32, .r3b1, .r3b1] [6, -3, 0, 1, -4, 2]

def SingleScalarSpec.su2HW (s : SingleScalarSpec) : HighestWeight := match s.twoI with | 0 => hwTrivial | 1 => hwSUFund | _ => hwSUSym2
def SingleScalarSpec.toScalarSpec (G : ReductiveGroup) (hF : G.simpleFactors = [.su 3, .su 2]) (s : SingleScalarSpec) : ScalarMultipletSpec G 0 :=
  let _ := hF; ⟨s.isReal, fun i => if i.1 == 0 then hwTrivial else s.su2HW, fun a => if a.1 == 0 then (s.q6Y : ℤ) else 0, Fin.elim0⟩
def mkStructuralModel (fam : EmergentFermionFamily) (sc : List SingleScalarSpec) : LieModelSpec :=
  have hF : fam.gauge.simpleFactors = [.su 3, .su 2] := by cases fam <;> rfl
  ⟨fam.gauge, 0, fam.fermions, [], sc.map (SingleScalarSpec.toScalarSpec fam.gauge hF)⟩

private lemma singleScalar_toScalarSpec_inj (G : ReductiveGroup) (hF : G.simpleFactors = [.su 3, .su 2])
    (hU : 1 ≤ G.numU1) {s₁ s₂ : SingleScalarSpec} (h1 : IsValidSingleScalar s₁) (h2 : IsValidSingleScalar s₂)
    (heq : s₁.toScalarSpec G hF = s₂.toScalarSpec G hF) : s₁ = s₂ := by
  have hr : s₁.isReal = s₂.isReal := by simpa [SingleScalarSpec.toScalarSpec] using congrArg ScalarMultipletSpec.isReal heq
  have hq : s₁.q6Y = s₂.q6Y := by
    have hZ : (s₁.q6Y : ℤ) = (s₂.q6Y : ℤ) := by simpa [SingleScalarSpec.toScalarSpec] using congrFun (congrArg ScalarMultipletSpec.u1Charges heq) ⟨0, hU⟩
    exact_mod_cast hZ
  have hw : s₁.su2HW = s₂.su2HW := by simpa [SingleScalarSpec.toScalarSpec] using congrFun (congrArg ScalarMultipletSpec.reps heq) ⟨1, by rw [hF]; decide⟩
  have hi : s₁.twoI = s₂.twoI := by
    have h1' : s₁.twoI = 0 ∨ s₁.twoI = 1 ∨ s₁.twoI = 2 := by simpa using h1.1
    have h2' : s₂.twoI = 0 ∨ s₂.twoI = 1 ∨ s₂.twoI = 2 := by simpa using h2.1
    rcases h1' with h1 | h1 | h1 <;> rcases h2' with h2 | h2 | h2 <;>
      first | omega | (simp [SingleScalarSpec.su2HW, h1, h2, hwTrivial, hwSUFund, hwSUSym2] at hw)
  cases s₁; cases s₂; simp only at hr hq hi; subst hr; subst hq; subst hi; rfl

private lemma mkStructuralModel_inj {f₁ f₂ : EmergentFermionFamily} {sc₁ sc₂ : List SingleScalarSpec}
    (h1 : sc₁ ∈ enumScalarSectorsUpTo2) (h2 : sc₂ ∈ enumScalarSectorsUpTo2)
    (heq : mkStructuralModel f₁ sc₁ = mkStructuralModel f₂ sc₂) : f₁ = f₂ ∧ sc₁ = sc₂ := by
  have hf : f₁ = f₂ := by
    by_contra hne
    have hfg : f₁.gauge ≠ f₂.gauge ∨ ¬ HEq f₁.fermions f₂.fermions := by
      cases f₁ <;> cases f₂ <;>
        first
        | exact absurd rfl hne
        | (left; decide)
        | (right; intro hh; have hq := congrArg (fun l : List (ChiralMultiplet smGroup) => l.map fun x => x.u1Charges 0) (eq_of_heq hh); revert hq; decide)
    rcases hfg with hgn | hfn
    · exact hgn (congrArg LieModelSpec.gauge heq)
    · have := congrArg (fun m => (⟨m.gauge, m.fermions⟩ : Σ G, List (ChiralMultiplet G))) heq; simp only [mkStructuralModel, Sigma.mk.inj_iff] at this; exact hfn this.2
  subst hf
  have hsc_eq : sc₁.map (SingleScalarSpec.toScalarSpec f₁.gauge (by cases f₁ <;> rfl)) =
      sc₂.map (SingleScalarSpec.toScalarSpec f₁.gauge (by cases f₁ <;> rfl)) := by
    have := congrArg (fun m => (⟨(m.gauge, m.numZ2), m.scalars⟩ : Σ gn : ReductiveGroup × ℕ, List (ScalarMultipletSpec gn.1 gn.2))) heq
    simp only [mkStructuralModel, Sigma.mk.inj_iff] at this; exact eq_of_heq this.2
  have hv1 := ((mem_enumScalarSectorsUpTo2_iff sc₁).mp h1).2.2; have hv2 := ((mem_enumScalarSectorsUpTo2_iff sc₂).mp h2).2.2; have hU : 1 ≤ f₁.gauge.numU1 := by cases f₁ <;> decide
  have hlist : ∀ l₁ l₂ : List SingleScalarSpec, (∀ s ∈ l₁, IsValidSingleScalar s) → (∀ s ∈ l₂, IsValidSingleScalar s) →
      l₁.map (SingleScalarSpec.toScalarSpec f₁.gauge (by cases f₁ <;> rfl)) = l₂.map (SingleScalarSpec.toScalarSpec f₁.gauge (by cases f₁ <;> rfl)) → l₁ = l₂ := by
    intro l₁; induction l₁ with
    | nil => intro l₂ _ _ hm; cases l₂ <;> simp at hm ⊢
    | cons a as ih => intro l₂ ha hb hm; cases l₂ with | nil => simp at hm | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hm
      exact congrArg₂ List.cons (singleScalar_toScalarSpec_inj _ _ hU (ha a (by simp)) (hb b (by simp)) hm.1)
        (ih bs (fun s hs => ha s (by simp [hs])) (fun s hs => hb s (by simp [hs])) hm.2)
  exact ⟨rfl, hlist sc₁ sc₂ hv1 hv2 hsc_eq⟩
private theorem all_emergent_fermion_families_anomalyFree (fam : EmergentFermionFamily) :
    IsReductiveAnomalyFree fam.gauge fam.fermions := by cases fam <;> decide +kernel
private def exactBaseBits (fam : EmergentFermionFamily) : ℕ :=
  reductiveGroupEncoder.descLen fam.gauge + eliasGammaEncoder.descLen 0 +
  (listEncoder (chiralMultipletEncoder fam.gauge)).descLen fam.fermions + (listEncoder (listEncoder boolEncoder)).descLen []
private def exactRleBaseBits (fam : EmergentFermionFamily) : ℕ :=
  reductiveGroupEncoder.descLen fam.gauge + eliasGammaEncoder.descLen 0 +
  (rleListEncoder (chiralMultipletEncoder fam.gauge)).descLen fam.fermions + (listEncoder (listEncoder boolEncoder)).descLen []
private def scalarBitCost (fam : EmergentFermionFamily) (s : SingleScalarSpec) : ℕ :=
  (scalarMultipletEncoder fam.gauge 0).descLen (s.toScalarSpec fam.gauge (by cases fam <;> rfl))
private def fastBaseCache : EmergentFermionFamily → ℕ
  | .sm5 => 104 | .lepTriplet5 => 119 | .quarkTriplet5 => 122 | .doubleTriplet5 => 131
  | .smNuRMaj => 108 | .smNuRDirac => 132 | .smTypeIIISigma => 115
private def fastRleBaseCache : EmergentFermionFamily → ℕ
  | .sm5 => 109 | .lepTriplet5 => 124 | .quarkTriplet5 => 127 | .doubleTriplet5 => 136
  | .smNuRMaj => 114 | .smNuRDirac => 138 | .smTypeIIISigma => 121
private def fastScalarBitCost (isBmL : Bool) (s : SingleScalarSpec) : ℕ :=
  (if s.twoI == 0 then 5 else 12) + (if s.q6Y == 0 then 0 else 4) + (if isBmL then 2 else 0)
private def fastRleScalarListCost (isBmL : Bool) : List SingleScalarSpec → ℕ
  | [] => 1
  | [s] => 4 + fastScalarBitCost isBmL s
  | [s1, s2] => if s1 == s2 then 6 + fastScalarBitCost isBmL s1 else 5 + fastScalarBitCost isBmL s1 + fastScalarBitCost isBmL s2
  | _ => 0
def cachedDescLen (fam : EmergentFermionFamily) (sc : List SingleScalarSpec) : ℕ :=
  let isBmL := fam == .smNuRDirac
  1 + min (fastBaseCache fam + (if sc.length == 0 then 1 else 3) + (sc.map (fastScalarBitCost isBmL)).sum)
          (fastRleBaseCache fam + fastRleScalarListCost isBmL sc)

private lemma rawDescriptionLength_mkStructuralModel (fam : EmergentFermionFamily) (sc : List SingleScalarSpec) :
    rawDescriptionLength (mkStructuralModel fam sc) =
      exactBaseBits fam + eliasGammaEncoder.descLen sc.length + (sc.map (scalarBitCost fam)).sum := by
  have h := listEncoder_descLen (scalarMultipletEncoder fam.gauge 0) (sc.map (SingleScalarSpec.toScalarSpec fam.gauge (by cases fam <;> rfl)))
  simp only [List.length_map, List.map_map, Function.comp_def] at h
  have hdef : rawDescriptionLength (mkStructuralModel fam sc) =
      ((reductiveGroupEncoder.encode fam.gauge ++ eliasGammaEncoder.encode 0) ++
      ((listEncoder (chiralMultipletEncoder fam.gauge)).encode fam.fermions ++
      ((listEncoder (listEncoder boolEncoder)).encode [] ++
      (listEncoder (scalarMultipletEncoder fam.gauge 0)).encode (sc.map (SingleScalarSpec.toScalarSpec fam.gauge (by cases fam <;> rfl)))))).length := rfl
  rw [hdef]; simp only [List.length_append]
  change reductiveGroupEncoder.descLen fam.gauge + eliasGammaEncoder.descLen 0 +
    ((listEncoder (chiralMultipletEncoder fam.gauge)).descLen fam.fermions +
    ((listEncoder (listEncoder boolEncoder)).descLen [] +
    (listEncoder (scalarMultipletEncoder fam.gauge 0)).descLen (sc.map (SingleScalarSpec.toScalarSpec fam.gauge (by cases fam <;> rfl))))) = _
  rw [h]; unfold exactBaseBits scalarBitCost; omega

private lemma rleDescriptionLength_mkStructuralModel (fam : EmergentFermionFamily) {sc : List SingleScalarSpec} (hsc : sc ∈ enumScalarSectorsUpTo2) :
    rleDescriptionLength (mkStructuralModel fam sc) =
      exactRleBaseBits fam + eliasGammaEncoder.descLen (rleEncode sc).length +
      ((rleEncode sc).map fun p => eliasGammaEncoder.descLen p.1 + scalarBitCost fam p.2).sum := by
  have hmem := (mem_enumScalarSectorsUpTo2_iff sc).mp hsc; have hU : 1 ≤ fam.gauge.numU1 := by cases fam <;> decide
  have hinj : ∀ a ∈ sc, ∀ b ∈ sc, a.toScalarSpec fam.gauge (by cases fam <;> rfl) = b.toScalarSpec fam.gauge (by cases fam <;> rfl) → a = b :=
    fun a ha b hb => singleScalar_toScalarSpec_inj fam.gauge _ hU (hmem.2.2 a ha) (hmem.2.2 b hb)
  have h := rleListEncoder_descLen (scalarMultipletEncoder fam.gauge 0) (sc.map (SingleScalarSpec.toScalarSpec fam.gauge (by cases fam <;> rfl)))
  rw [rleEncode_map_on _ sc hinj] at h; simp only [List.length_map, List.map_map, Function.comp_def] at h
  have hdef : rleDescriptionLength (mkStructuralModel fam sc) =
      ((reductiveGroupEncoder.encode fam.gauge ++ eliasGammaEncoder.encode 0) ++
      ((rleListEncoder (chiralMultipletEncoder fam.gauge)).encode fam.fermions ++
      ((listEncoder (listEncoder boolEncoder)).encode [] ++
      (rleListEncoder (scalarMultipletEncoder fam.gauge 0)).encode (sc.map (SingleScalarSpec.toScalarSpec fam.gauge (by cases fam <;> rfl)))))).length := rfl
  rw [hdef]; simp only [List.length_append]
  change reductiveGroupEncoder.descLen fam.gauge + eliasGammaEncoder.descLen 0 +
    ((rleListEncoder (chiralMultipletEncoder fam.gauge)).descLen fam.fermions +
    ((listEncoder (listEncoder boolEncoder)).descLen [] +
    (rleListEncoder (scalarMultipletEncoder fam.gauge 0)).descLen (sc.map (SingleScalarSpec.toScalarSpec fam.gauge (by cases fam <;> rfl))))) = _
  rw [h]; unfold exactRleBaseBits scalarBitCost; omega

private lemma exactBaseBits_eq_cache (fam : EmergentFermionFamily) : exactBaseBits fam = fastBaseCache fam := by cases fam <;> decide +kernel
private lemma exactRleBaseBits_eq_cache (fam : EmergentFermionFamily) : exactRleBaseBits fam = fastRleBaseCache fam := by cases fam <;> decide +kernel
private lemma scalarBitCost_eq_cache (fam : EmergentFermionFamily) : ∀ s ∈ allSingleScalars, scalarBitCost fam s = fastScalarBitCost (fam == .smNuRDirac) s := by cases fam <;> decide +kernel
private lemma descriptionLength_mkStructuralModel_cached (fam : EmergentFermionFamily) {sc : List SingleScalarSpec} (hsc : sc ∈ enumScalarSectorsUpTo2) :
    descriptionLength (mkStructuralModel fam sc) = cachedDescLen fam sc := by
  rw [descriptionLength_eq_combined, rawDescriptionLength_mkStructuralModel, rleDescriptionLength_mkStructuralModel fam hsc, exactBaseBits_eq_cache, exactRleBaseBits_eq_cache]
  have hmem := (mem_enumScalarSectorsUpTo2_iff sc).mp hsc
  have hscCost : ∀ s ∈ sc, scalarBitCost fam s = fastScalarBitCost (fam == .smNuRDirac) s := fun s hs =>
    scalarBitCost_eq_cache fam s (allSingleScalars_complete_and_ordered.2.2.2 s |>.mpr (hmem.2.2 s hs))
  have hmap : sc.map (scalarBitCost fam) = sc.map (fastScalarBitCost (fam == .smNuRDirac)) := List.map_congr_left hscCost
  have hlen : eliasGammaEncoder.descLen sc.length = if sc.length == 0 then 1 else 3 := by have hle := hmem.1; interval_cases sc.length <;> decide
  have hrleSc : eliasGammaEncoder.descLen (rleEncode sc).length + ((rleEncode sc).map fun p => eliasGammaEncoder.descLen p.1 + scalarBitCost fam p.2).sum =
      fastRleScalarListCost (fam == .smNuRDirac) sc := by
    have hle := hmem.1
    cases sc with
    | nil => simp [rleEncode, fastRleScalarListCost, show eliasGammaEncoder.descLen 0 = 1 by decide]
    | cons s1 rest => cases rest with
      | nil => simp [rleEncode, fastRleScalarListCost, hscCost s1 (by simp), show eliasGammaEncoder.descLen 1 = 3 by decide, show eliasGammaEncoder.descLen 0 = 1 by decide]; omega
      | cons s2 rest2 => cases rest2 with
        | nil =>
            have hc1 := hscCost s1 (by simp); have hc2 := hscCost s2 (by simp)
            by_cases h12 : s1 = s2
            · subst h12; simp [rleEncode, fastRleScalarListCost, hc1, show eliasGammaEncoder.descLen 1 = 3 by decide]; omega
            · simp [rleEncode, fastRleScalarListCost, h12, beq_false_of_ne h12, hc1, hc2, show eliasGammaEncoder.descLen 2 = 3 by decide, show eliasGammaEncoder.descLen 0 = 1 by decide]; omega
        | cons _ _ => simp at hle
  rw [hmap, hlen, add_assoc (fastRleBaseCache fam), hrleSc]; rfl

def smStructuralPairs : List (EmergentFermionFamily × List SingleScalarSpec) :=
  allEmergentFermionFamilies.flatMap fun fam => enumScalarSectorsUpTo2.map fun sc => (fam, sc)
def smStructuralModels : List LieModelSpec := smStructuralPairs.map fun p => mkStructuralModel p.1 p.2

private lemma smStructuralModels_eq_flatMap :
    smStructuralModels = allEmergentFermionFamilies.flatMap fun fam => enumScalarSectorsUpTo2.map (mkStructuralModel fam) := by
  simp [smStructuralModels, smStructuralPairs, List.map_flatMap, List.map_map, Function.comp_def]
private lemma smStructuralModels_nodup : smStructuralModels.Nodup := by
  rw [smStructuralModels_eq_flatMap, List.nodup_flatMap]
  have hndF : allEmergentFermionFamilies.Nodup := by decide
  refine ⟨fun fam _ => List.Nodup.map_on (fun sc₁ h1 sc₂ h2 heq => (mkStructuralModel_inj h1 h2 heq).2) enumScalarSectorsUpTo2_nodup.1,
    hndF.imp fun {f₁ f₂} hne => List.disjoint_left.mpr fun m h1 h2 => ?_⟩
  rcases List.mem_map.mp h1 with ⟨sc₁, hs₁, rfl⟩; rcases List.mem_map.mp h2 with ⟨sc₂, hs₂, heq⟩
  exact hne (mkStructuralModel_inj hs₁ hs₂ heq.symm).1
private lemma smStructuralModels_allAnomalyFree : ∀ m ∈ smStructuralModels, IsReductiveAnomalyFree m.gauge m.fermions := by
  rw [smStructuralModels_eq_flatMap]; intro m hm; simp only [List.mem_flatMap, List.mem_map] at hm
  rcases hm with ⟨fam, _, _, _, rfl⟩; exact all_emergent_fermion_families_anomalyFree fam
private lemma smStructuralModels_descLen_bounds :
    (∀ m ∈ smStructuralModels, 31 ≤ descriptionLength m) ∧ (∀ m ∈ smStructuralModels, descriptionLength m ≤ 200) := by
  have hbd : ∀ fam ∈ allEmergentFermionFamilies, ∀ sc ∈ enumScalarSectorsUpTo2,
      31 ≤ cachedDescLen fam sc ∧ cachedDescLen fam sc ≤ 200 := by decide +kernel
  have hboth : ∀ m ∈ smStructuralModels, 31 ≤ descriptionLength m ∧ descriptionLength m ≤ 200 := by
    rw [smStructuralModels_eq_flatMap]; intro m hm; simp only [List.mem_flatMap, List.mem_map] at hm
    rcases hm with ⟨fam, hf, sc, hsc, rfl⟩; rw [descriptionLength_mkStructuralModel_cached fam hsc]; exact hbd fam hf sc hsc
  exact ⟨fun m hm => (hboth m hm).1, fun m hm => (hboth m hm).2⟩

/-- **Structural-Box 1-Gen SM Bounded Menu (`546` models; `sizeBound = 200` is an upper bound on
bit length within this box, not an enumeration of all anomaly-free models `≤ 200` bits).** -/
def smStructuralBoxMenu : BoundedLieMenu where
  sizeBound := 200; models := smStructuralModels; nodup := smStructuralModels_nodup
  allWithinBound := smStructuralModels_descLen_bounds.2; allAnomalyFree := smStructuralModels_allAnomalyFree

/-- **Exact Box-Membership Completeness Theorem for `smStructuralBoxMenu`.** -/
theorem mem_smStructuralBoxMenu_iff (m : LieModelSpec) :
    m ∈ smStructuralBoxMenu.models ↔
      ∃ (fam : EmergentFermionFamily) (sc : List SingleScalarSpec),
        sc.length ≤ 2 ∧ sc.Pairwise (· ≤ ·) ∧ (∀ s ∈ sc, IsValidSingleScalar s) ∧ m = mkStructuralModel fam sc := by
  change m ∈ smStructuralModels ↔ _; rw [smStructuralModels_eq_flatMap]
  simp only [List.mem_flatMap, List.mem_map, mem_enumScalarSectorsUpTo2_iff]
  have hall : ∀ f : EmergentFermionFamily, f ∈ allEmergentFermionFamilies := fun f => by cases f <;> decide
  exact ⟨fun ⟨fam, _, sc, ⟨hl, hp, hv⟩, h⟩ => ⟨fam, sc, hl, hp, hv, h.symm⟩,
    fun ⟨fam, sc, hl, hp, hv, h⟩ => ⟨fam, hall fam, sc, ⟨hl, hp, hv⟩, h.symm⟩⟩

/-! ## 3. Certified Fast Translator Equivalence & Structural-Box Dual Occam Run -/

private def fastTranslatePair (fam : EmergentFermionFamily) (sc : List SingleScalarSpec) : TranslationOutcome :=
  let hasH := sc.any fun s => !s.isReal && s.twoI == 1 && s.q6Y == 3
  let hCount := (sc.filter fun s => !s.isReal && s.twoI == 1 && s.q6Y == 3).length
  let hasDelta := sc.any fun s => !s.isReal && s.twoI == 2 && s.q6Y == 6
  let ewSc := sc.filter fun s => decide (0 < s.twoI)
  let rhoPred : CustodialRhoPred :=
    if ewSc.isEmpty then .noElectroweakSector
    else if ewSc.all fun s => !s.isReal && s.twoI == 1 && s.q6Y == 3 then .custodialDoubletsOnly
    else .allowedExtraVevDial "triplet VEV v_Delta (bounded by M_W/M_Z; v_Delta = 0 preserves rho = 1)"
  let mkOut (nu : NeutrinoMassStatus) (ch : ChargeNeutralityPred) : TranslationOutcome :=
    let mu : ProcessStatus :=
      if 2 ≤ hCount then match nu with
        | .noMassAtAnyRenormOrder => .allowedFreeParams "2HDM flavor-violating Yukawa couplings" 1
        | _ => .allowedFreeParams "2HDM flavor-violating Yukawa couplings + M_R" 2
      else match nu with | .noMassAtAnyRenormOrder => .forbidden | _ => .allowedFreeParams "M_R / neutrino mass scale" 1
    let sig : GroupTheorySignature := ⟨ch, nu, .forbidden, mu, rhoPred⟩
    .translated sig ch.directDials sig.extraFreeParamCount
  let noLep := ChargeNeutralityPred.cannotQuantize "No renormalizable Yukawa linking left and right charged leptons"
  match fam with
  | .lepTriplet5 | .quarkTriplet5 | .doubleTriplet5 =>
      .cannotScore "no readout map for this SU(3) x SU(2) x U(1)^r spectrum yet (translator currently maps only the SM (3,2) + 2*(3bar,1) + (1,2) + (1,1) pattern)"
  | .sm5 => mkOut (if hasDelta then (if hasH then .majoranaAllowed else .majoranaSpontaneousVev) else .noMassAtAnyRenormOrder) (if !hasH then noLep else .exactZeroDials)
  | .smNuRMaj | .smTypeIIISigma => mkOut (if hasH then .majoranaAllowed else if hasDelta then .majoranaSpontaneousVev else .noMassAtAnyRenormOrder) (if !hasH then noLep else .exactZeroDials)
  | .smNuRDirac => mkOut (if hasH then .diracOnly else .noMassAtAnyRenormOrder) (if !hasH then noLep else .oneFreeBmLDial)

private lemma forall_mem_of_drop_chunks {α : Type*} {P : α → Prop} {l : List α}
    (h0 : ∀ x ∈ l.take 8, P x) (h1 : ∀ x ∈ (l.drop 8).take 8, P x)
    (h2 : ∀ x ∈ (l.drop 16).take 8, P x) (h3 : ∀ x ∈ (l.drop 24).take 8, P x)
    (h4 : ∀ x ∈ (l.drop 32).take 8, P x) (h5 : ∀ x ∈ (l.drop 40).take 8, P x)
    (h6 : ∀ x ∈ (l.drop 48).take 8, P x) (h7 : ∀ x ∈ (l.drop 56).take 8, P x)
    (h8 : ∀ x ∈ (l.drop 64).take 8, P x) (h9 : ∀ x ∈ l.drop 72, P x) : ∀ x ∈ l, P x := by
  have step : ∀ (k : ℕ) (xs : List α), (∀ x ∈ xs.take k, P x) → (∀ x ∈ xs.drop k, P x) → ∀ x ∈ xs, P x := by
    intro k xs ht hd x hx
    rw [← List.take_append_drop k xs, List.mem_append] at hx
    exact hx.elim (ht x) (hd x)
  have d8 : ∀ (n : ℕ), (l.drop n).drop 8 = l.drop (n + 8) := fun n => by rw [List.drop_drop, Nat.add_comm]
  refine step 8 l h0 (step 8 (l.drop 8) h1 ?_); rw [d8]
  refine step 8 (l.drop 16) h2 ?_; rw [d8]
  refine step 8 (l.drop 24) h3 ?_; rw [d8]
  refine step 8 (l.drop 32) h4 ?_; rw [d8]
  refine step 8 (l.drop 40) h5 ?_; rw [d8]
  refine step 8 (l.drop 48) h6 ?_; rw [d8]
  refine step 8 (l.drop 56) h7 ?_; rw [d8]
  refine step 8 (l.drop 64) h8 ?_; rw [d8]
  exact h9

private lemma forall_mem_of_drop5 {α : Type*} {P : α → Prop} {l : List α} (k0 : ℕ)
    (h0 : ∀ x ∈ (l.drop k0).take 8, P x) (h1 : ∀ x ∈ (l.drop (k0 + 8)).take 8, P x)
    (h2 : ∀ x ∈ (l.drop (k0 + 16)).take 8, P x) (h3 : ∀ x ∈ (l.drop (k0 + 24)).take 8, P x)
    (h4 : ∀ x ∈ (l.drop (k0 + 32)).take 8, P x) : ∀ x ∈ (l.drop k0).take 40, P x := by
  intro x hx
  have h1' : (l.drop k0).take 40 =
      (l.drop k0).take 8 ++ (l.drop (k0 + 8)).take 8 ++ (l.drop (k0 + 16)).take 8 ++
      (l.drop (k0 + 24)).take 8 ++ (l.drop (k0 + 32)).take 8 := by
    have split8 : ∀ (n m : ℕ), (l.drop n).take (8 + m) = (l.drop n).take 8 ++ (l.drop (n + 8)).take m := fun n m => by
      rw [← List.take_append_drop 8 ((l.drop n).take (8 + m)), List.take_take, Nat.min_eq_left (Nat.le_add_right 8 m),
        List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
    rw [show 40 = 8 + (8 + (8 + (8 + 8))) by rfl, split8, split8, split8, split8]
    simp [List.append_assoc, Nat.add_assoc]
  rw [h1'] at hx; simp only [List.mem_append] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact h0 x hx
  · exact h1 x hx
  · exact h2 x hx
  · exact h3 x hx
  · exact h4 x hx

private lemma tr_sm5 : ∀ s ∈ enumScalarSectorsUpTo2, translateLieModel (mkStructuralModel .sm5 s) = fastTranslatePair .sm5 s := by
  have hAF := all_emergent_fermion_families_anomalyFree .sm5
  refine forall_mem_of_drop_chunks ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (intro s hs; unfold translateLieModel mkStructuralModel; dsimp only; rw [decide_eq_true hAF]; clear hAF; revert s hs; decide +kernel)
private lemma tr_nuRMaj_a : ∀ s ∈ (enumScalarSectorsUpTo2.drop 0).take 40, translateLieModel (mkStructuralModel .smNuRMaj s) = fastTranslatePair .smNuRMaj s := by
  have hAF := all_emergent_fermion_families_anomalyFree .smNuRMaj
  refine forall_mem_of_drop5 0 ?_ ?_ ?_ ?_ ?_ <;>
    (intro s hs; unfold translateLieModel mkStructuralModel; dsimp only; rw [decide_eq_true hAF]; clear hAF; revert s hs; decide +kernel)
private lemma tr_nuRMaj_b : ∀ s ∈ (enumScalarSectorsUpTo2.drop 40).take 40, translateLieModel (mkStructuralModel .smNuRMaj s) = fastTranslatePair .smNuRMaj s := by
  have hAF := all_emergent_fermion_families_anomalyFree .smNuRMaj
  refine forall_mem_of_drop5 40 ?_ ?_ ?_ ?_ ?_ <;>
    (intro s hs; unfold translateLieModel mkStructuralModel; dsimp only; rw [decide_eq_true hAF]; clear hAF; revert s hs; decide +kernel)
private lemma tr_nuRMaj : ∀ s ∈ enumScalarSectorsUpTo2, translateLieModel (mkStructuralModel .smNuRMaj s) = fastTranslatePair .smNuRMaj s := fun s hs => by
  rw [← List.take_append_drop 40 enumScalarSectorsUpTo2, List.mem_append] at hs
  rcases hs with h1 | h2
  · exact tr_nuRMaj_a s (by simpa using h1)
  · exact tr_nuRMaj_b s (by rw [List.take_of_length_le (by simp [enumScalarSectorsUpTo2_nodup.2])]; exact h2)
private lemma tr_nuRDirac : ∀ s ∈ enumScalarSectorsUpTo2, translateLieModel (mkStructuralModel .smNuRDirac s) = fastTranslatePair .smNuRDirac s := by
  have hAF := all_emergent_fermion_families_anomalyFree .smNuRDirac
  refine forall_mem_of_drop_chunks ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (intro s hs; unfold translateLieModel mkStructuralModel; dsimp only; rw [decide_eq_true hAF]; clear hAF; revert s hs; decide +kernel)
private lemma tr_typeIII_a : ∀ s ∈ (enumScalarSectorsUpTo2.drop 0).take 40, translateLieModel (mkStructuralModel .smTypeIIISigma s) = fastTranslatePair .smTypeIIISigma s := by
  have hAF := all_emergent_fermion_families_anomalyFree .smTypeIIISigma
  refine forall_mem_of_drop5 0 ?_ ?_ ?_ ?_ ?_ <;>
    (intro s hs; unfold translateLieModel mkStructuralModel; dsimp only; rw [decide_eq_true hAF]; clear hAF; revert s hs; decide +kernel)
private lemma tr_typeIII_b : ∀ s ∈ (enumScalarSectorsUpTo2.drop 40).take 40, translateLieModel (mkStructuralModel .smTypeIIISigma s) = fastTranslatePair .smTypeIIISigma s := by
  have hAF := all_emergent_fermion_families_anomalyFree .smTypeIIISigma
  refine forall_mem_of_drop5 40 ?_ ?_ ?_ ?_ ?_ <;>
    (intro s hs; unfold translateLieModel mkStructuralModel; dsimp only; rw [decide_eq_true hAF]; clear hAF; revert s hs; decide +kernel)
private lemma tr_typeIII : ∀ s ∈ enumScalarSectorsUpTo2, translateLieModel (mkStructuralModel .smTypeIIISigma s) = fastTranslatePair .smTypeIIISigma s := fun s hs => by
  rw [← List.take_append_drop 40 enumScalarSectorsUpTo2, List.mem_append] at hs
  rcases hs with h1 | h2
  · exact tr_typeIII_a s (by simpa using h1)
  · exact tr_typeIII_b s (by rw [List.take_of_length_le (by simp [enumScalarSectorsUpTo2_nodup.2])]; exact h2)

private lemma translate_pair_eq (fam : EmergentFermionFamily) {sc : List SingleScalarSpec} (hsc : sc ∈ enumScalarSectorsUpTo2) :
    translateLieModel (mkStructuralModel fam sc) = fastTranslatePair fam sc := by
  cases fam with
  | sm5 => exact tr_sm5 sc hsc
  | lepTriplet5 =>
    unfold translateLieModel mkStructuralModel; dsimp only
    rw [decide_eq_true (all_emergent_fermion_families_anomalyFree .lepTriplet5)]; revert sc hsc; decide +kernel
  | quarkTriplet5 =>
    unfold translateLieModel mkStructuralModel; dsimp only
    rw [decide_eq_true (all_emergent_fermion_families_anomalyFree .quarkTriplet5)]; revert sc hsc; decide +kernel
  | doubleTriplet5 =>
    unfold translateLieModel mkStructuralModel; dsimp only
    rw [decide_eq_true (all_emergent_fermion_families_anomalyFree .doubleTriplet5)]; revert sc hsc; decide +kernel
  | smNuRMaj => exact tr_nuRMaj sc hsc
  | smNuRDirac => exact tr_nuRDirac sc hsc
  | smTypeIIISigma => exact tr_typeIII sc hsc

private def groupPairsByFast (ps : List (EmergentFermionFamily × List SingleScalarSpec)) :
    List (TranslationOutcome × List (EmergentFermionFamily × List SingleScalarSpec)) :=
  ps.foldr (fun p acc => insertBySignature (fastTranslatePair p.1 p.2) p acc) []

private lemma insertBySignature_map {α β σ : Type*} [DecidableEq σ] (f : α → β) (s : σ) (a : α) (gs : List (σ × List α)) :
    insertBySignature s (f a) (gs.map fun p => (p.1, p.2.map f)) = (insertBySignature s a gs).map fun p => (p.1, p.2.map f) := by
  induction gs with | nil => rfl | cons p rest ih => rcases p with ⟨s', grp⟩; simp only [List.map_cons, insertBySignature]; split_ifs <;> simp [ih]

private lemma groupBySignature_structural_eq :
    groupBySignature translateLieModel smStructuralBoxMenu.models =
      (groupPairsByFast smStructuralPairs).map fun p => (p.1, p.2.map fun q => mkStructuralModel q.1 q.2) := by
  change groupBySignature translateLieModel (smStructuralPairs.map fun p => mkStructuralModel p.1 p.2) = _
  have hmem : ∀ p ∈ smStructuralPairs, p.2 ∈ enumScalarSectorsUpTo2 := fun p hp => by
    simp only [smStructuralPairs, List.mem_flatMap, List.mem_map] at hp; rcases hp with ⟨_, _, sc, hsc, rfl⟩; exact hsc
  suffices ∀ ps : List (EmergentFermionFamily × List SingleScalarSpec), (∀ p ∈ ps, p.2 ∈ enumScalarSectorsUpTo2) →
      groupBySignature translateLieModel (ps.map fun p => mkStructuralModel p.1 p.2) =
        (groupPairsByFast ps).map fun p => (p.1, p.2.map fun q => mkStructuralModel q.1 q.2) from this smStructuralPairs hmem
  intro ps hps; induction ps with | nil => rfl | cons p rest ih =>
    simp only [List.map_cons, groupBySignature, groupPairsByFast, List.foldr_cons]
    rw [translate_pair_eq p.1 (hps p (by simp)), ih fun q hq => hps q (by simp [hq]),
      insertBySignature_map (fun q : EmergentFermionFamily × List SingleScalarSpec => mkStructuralModel q.1 q.2)]; rfl

def smStructuralMenuKind : MenuKind :=
  .structuralBounded "exact 1-gen structural box: 7 emergent SU(3)xSU(2)xU(1)^r chiral fermion families (4 k=5 families + 3 k=6 SM extensions) x 78 canonical <=2-multiplet color-singlet scalar sectors (I <= 1, |Y| <= 1); sizeBound=200 bounds box members only"
def smStructuralScopeDesc : String :=
  "1-generation, renormalizable (dim <= 4) structural box: 4 emergent k <= 5 chiral families (modulo 3 <-> 3bar) and 3 k = 6 single-multiplet SM extensions x 78 canonical color-singlet scalar sectors (0 <= len <= 2, I <= 1, |Y| <= 1; sizeBound = 200 bounds box members, not all models <= 200 bits). Excluded and covered by remainingAlpha: 87 representation-level vector-like or coneDim >= 2 k <= 5 spectra, 19 chiral k <= 5 spectra with an uncharged multiplet or no U(1) charge (16 with a zero-charge multiplet and 3 with coneDim = 0), other k = 6 and k >= 7 spectra, colored or I > 1 / |Y| > 1 (e.g. Zee-Babu Y = 2) / >= 3-multiplet scalar sectors (e.g. Zee 2HDM + h+), and all other gauge groups (e.g. broken SU(5) 93 bits, broken SO(10) 141 bits)."

/-- Dual-run report (`directReadingsOnlyRun` side-by-side with `fullRun`) over `smStructuralBoxMenu`. -/
def smStructuralDualReport : Step4DualRunReport := runStep4DualReport smStructuralMenuKind smStructuralScopeDesc smStructuralBoxMenu
private def entryKey (e : ModelRunEntry) : Bool × Bool × ℕ × ℕ × Bool :=
  (e.stage1PassesFit, e.beatsBaselineStage2, e.testedDials, e.totalEffectiveDials, e.readings.all (·.isDirect))
private def sigBeatsLen (α : ℚ) (ev : SignatureEval) : ℕ → Bool :=
  if !ev.stage1PassesFit || !decide (0 < ev.testedDof) then fun _ => false
  else if decide (0 < ev.cFit) && decide (ev.cFit < α) then
    let h := Nat.log2 (⌈α / ev.cFit⌉₊ - 1)
    fun len => decide (len ≤ h)
  else fun len => decide (ev.cFit < α * (2 : ℚ)⁻¹ ^ len)

private lemma sigBeatsLen_eq {α : ℚ} (_hα : 0 < α) (ev : SignatureEval) (len : ℕ) :
    sigBeatsLen α ev len = (ev.stage1PassesFit && decide (0 < ev.testedDof) && decide (ev.cFit < α * (2 : ℚ)⁻¹ ^ len)) := by
  unfold sigBeatsLen
  by_cases h1 : ev.stage1PassesFit = true
  · by_cases h2 : 0 < ev.testedDof
    · simp only [h1, h2, decide_true, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      by_cases h3 : 0 < ev.cFit ∧ ev.cFit < α
      · simp only [h3.1, h3.2, decide_true, Bool.and_true, ↓reduceIte]
        have hceil : 2 ≤ ⌈α / ev.cFit⌉₊ := by
          have : 1 < ⌈α / ev.cFit⌉₊ := Nat.lt_ceil.mpr (by simpa using (one_lt_div h3.1).mpr h3.2)
          omega
        have hiff : ev.cFit < α * (2 : ℚ)⁻¹ ^ len ↔ len ≤ Nat.log2 (⌈α / ev.cFit⌉₊ - 1) := by
          have hstep1 : ev.cFit < α * (2 : ℚ)⁻¹ ^ len ↔ ((2 ^ len : ℕ) : ℚ) < α / ev.cFit := by
            rw [lt_div_iff₀ h3.1, inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ len)]
            push_cast; rw [mul_comm]
          rw [hstep1, ← Nat.lt_ceil, show 2 ^ len < ⌈α / ev.cFit⌉₊ ↔ 2 ^ len ≤ ⌈α / ev.cFit⌉₊ - 1 by omega,
            Nat.log2_eq_log_two, Nat.le_log_iff_pow_le (by decide) (by omega)]
        exact decide_eq_decide.mpr hiff.symm
      · have hf : (decide (0 < ev.cFit) && decide (ev.cFit < α)) = false := by
          rw [Bool.and_eq_false_iff]; by_cases hp : 0 < ev.cFit
          · right; exact decide_eq_false fun hlt => h3 ⟨hp, hlt⟩
          · left; exact decide_eq_false hp
        simp [hf]
    · simp [h1, h2]
  · simp [h1]

private def fastEntryOfPair (ev : SignatureEval) (beatsFn : ℕ → Bool) (p : EmergentFermionFamily × List SingleScalarSpec) : ModelRunEntry :=
  let len := cachedDescLen p.1 p.2
  ⟨"", len, 0, ev.outcome, ev.stage1PassesFit, ev.testedDials, ev.testedObs, ev.testedDof,
   ev.extraFreeScales, ev.testedDials + ev.extraFreeScales, ev.cFit, beatsFn len, ev.readings, ev.attribution, ev.provenanceTag, ""⟩
private def fastEntriesOfMode (mode : OccamRunMode) : List ModelRunEntry :=
  (groupPairsByFast smStructuralPairs).flatMap fun p =>
    let ev := evalSignatureOnce mode p.1
    let bf := sigBeatsLen preRegisteredAlpha ev
    p.2.map (fastEntryOfPair ev bf)
private lemma scoreGroups_map_cached_keys (mode : OccamRunMode)
    (gs : List (TranslationOutcome × List (EmergentFermionFamily × List SingleScalarSpec)))
    (hmem : ∀ grp ∈ gs, ∀ q ∈ grp.2, q.2 ∈ enumScalarSectorsUpTo2) :
    (scoreGroups mode preRegisteredAlpha (gs.map fun p => (p.1, p.2.map fun q => mkStructuralModel q.1 q.2))).map entryKey =
      (gs.flatMap fun p => let ev := evalSignatureOnce mode p.1; let bf := sigBeatsLen preRegisteredAlpha ev; p.2.map (fastEntryOfPair ev bf)).map entryKey := by
  simp only [scoreGroups, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
  refine congrArg List.flatten (List.map_congr_left fun grp hgrp => List.map_congr_left fun q hq => ?_)
  have hd := descriptionLength_mkStructuralModel_cached q.1 (hmem grp hgrp q hq)
  have hms : modelAlphaShare preRegisteredAlpha (mkStructuralModel q.1 q.2) = preRegisteredAlpha * (2 : ℚ)⁻¹ ^ descriptionLength (mkStructuralModel q.1 q.2) := rfl
  have hα : (0 : ℚ) < preRegisteredAlpha := by norm_num [preRegisteredAlpha]
  simp only [entryKey, instantiateModelEntry, fastEntryOfPair, hms, hd, sigBeatsLen_eq hα]
private lemma scoreGroups_structural_cached_keys (mode : OccamRunMode) :
    (scoreGroups mode preRegisteredAlpha (groupBySignature translateLieModel smStructuralBoxMenu.models)).map entryKey =
      (fastEntriesOfMode mode).map entryKey := by
  rw [groupBySignature_structural_eq]; apply scoreGroups_map_cached_keys
  have hps : ∀ p ∈ smStructuralPairs, p.2 ∈ enumScalarSectorsUpTo2 := fun p hp => by
    simp only [smStructuralPairs, List.mem_flatMap, List.mem_map] at hp; rcases hp with ⟨_, _, sc, hsc, rfl⟩; exact hsc
  have hstep : ∀ (s : TranslationOutcome) (a : EmergentFermionFamily × List SingleScalarSpec)
      (gs : List (TranslationOutcome × List (EmergentFermionFamily × List SingleScalarSpec))),
      (∀ grp ∈ gs, ∀ q ∈ grp.2, q.2 ∈ enumScalarSectorsUpTo2) → a.2 ∈ enumScalarSectorsUpTo2 →
      ∀ grp ∈ insertBySignature s a gs, ∀ q ∈ grp.2, q.2 ∈ enumScalarSectorsUpTo2 := fun s a gs hgs ha => by
    induction gs with
    | nil => intro grp hg q hq; simp [insertBySignature] at hg; subst hg; simp at hq; subst hq; exact ha
    | cons g restg ihg =>
      rcases g with ⟨s', l⟩; simp only [insertBySignature]; split_ifs <;> intro grp hg q hq
      · rcases List.mem_cons.mp hg with rfl | htail
        · rcases List.mem_cons.mp hq with rfl | hql; exact ha; exact hgs (s', l) (by simp) q hql
        · exact hgs grp (by simp [htail]) q hq
      · rcases List.mem_cons.mp hg with rfl | htail
        · exact hgs (s', l) (by simp) q hq
        · exact ihg (fun x hx => hgs x (by simp [hx])) grp htail q hq
  have hgrp : ∀ xs : List (EmergentFermionFamily × List SingleScalarSpec),
      (∀ p ∈ xs, p.2 ∈ enumScalarSectorsUpTo2) → ∀ grp ∈ groupPairsByFast xs, ∀ q ∈ grp.2, q.2 ∈ enumScalarSectorsUpTo2 := by
    intro xs hxs; induction xs with | nil => intro _ h; cases h | cons a rest ih => exact hstep _ a _ (ih fun x hx => hxs x (by simp [hx])) (hxs a (by simp))
  exact hgrp smStructuralPairs hps
private lemma summary_counts_of_key_eq {xs ys : List ModelRunEntry} (h : xs.map entryKey = ys.map entryKey) (mode : OccamRunMode) :
    let sx := summarizeEntries mode xs; let sy := summarizeEntries mode ys
    sx.allDirectReadings = sy.allDirectReadings ∧ sx.stage1AllowedNames.length = sy.stage1AllowedNames.length ∧
    sx.stage2WinnerNames.length = sy.stage2WinnerNames.length ∧ sx.minTestedDials = sy.minTestedDials ∧
    sx.tiedMinTestedDialWinners.length = sy.tiedMinTestedDialWinners.length ∧
    sx.minEffectiveDials = sy.minEffectiveDials ∧ sx.tiedMinEffectiveDialWinners.length = sy.tiedMinEffectiveDialWinners.length := by
  have hall : ∀ (f : ModelRunEntry → Bool) (g : Bool × Bool × ℕ × ℕ × Bool → Bool), (∀ e, f e = g (entryKey e)) → xs.all f = ys.all f := fun f g hfg => by
    have hl : ∀ l : List ModelRunEntry, l.all f = (l.map entryKey).all g := fun l => by induction l with | nil => rfl | cons a as ih => simp [hfg a, ih]
    rw [hl xs, hl ys, h]
  have hfilt : ∀ (f : ModelRunEntry → Bool) (g : Bool × Bool × ℕ × ℕ × Bool → Bool), (∀ e, f e = g (entryKey e)) → (xs.filter f).map entryKey = (ys.filter f).map entryKey := fun f g hfg => by
    have hl : ∀ l : List ModelRunEntry, (l.filter f).map entryKey = (l.map entryKey).filter g := fun l => by
      induction l with | nil => rfl | cons a as ih => simp only [List.filter_cons, List.map_cons, hfg a]; split_ifs <;> simp [ih]
    rw [hl xs, hl ys, h]
  have hmin : ∀ (k : ModelRunEntry → ℕ) (kg : Bool × Bool × ℕ × ℕ × Bool → ℕ) (a b : List ModelRunEntry),
      (∀ e, k e = kg (entryKey e)) → a.map entryKey = b.map entryKey → minKeyOf k a = minKeyOf k b := fun k kg a b hkg hab => by
    have hf : ∀ (l : List ModelRunEntry) (init : ℕ), l.foldl (fun acc x => min acc (k x)) init = (l.map entryKey).foldl (fun acc t => min acc (kg t)) init := fun l init => by
      induction l generalizing init with | nil => rfl | cons x xs ih => simp [hkg x, ih]
    cases a with
    | nil => (cases b with | nil => rfl | cons _ _ => simp at hab)
    | cons x xs' => (cases b with | nil => simp at hab | cons y ys' => simp only [List.map_cons, List.cons.injEq] at hab; simp only [minKeyOf, hf xs', hf ys', hkg x, hkg y, hab.1, hab.2])
  have hA := hfilt (·.stage1PassesFit) (fun t => t.1) (fun _ => rfl); have hW := hfilt (·.beatsBaselineStage2) (fun t => t.2.1) (fun _ => rfl)
  have hminTD := hmin (·.testedDials) (fun t => t.2.2.1) _ _ (fun _ => rfl) hW
  have hminED := hmin (·.totalEffectiveDials) (fun t => t.2.2.2.1) _ _ (fun _ => rfl) hW
  refine ⟨hall _ (fun t => t.2.2.2.2) (fun _ => rfl), by simpa [summarizeEntries] using congrArg List.length hA,
    by simpa [summarizeEntries] using congrArg List.length hW, hminTD, ?_, hminED, ?_⟩
  · simp only [summarizeEntries, hminTD]; cases minKeyOf (·.testedDials) (ys.filter (·.beatsBaselineStage2)) with
    | none => rfl | some k =>
      have hsub : ∀ l : List ModelRunEntry, (l.filter fun e => e.testedDials == k).length = ((l.map entryKey).filter fun t => t.2.2.1 == k).length := fun l => by
        induction l with | nil => rfl | cons a as ih => simp only [List.filter_cons, List.map_cons, entryKey]; split_ifs <;> simp [ih]
      simp only [List.length_map, hsub, hW]
  · simp only [summarizeEntries, hminED]; cases minKeyOf (·.totalEffectiveDials) (ys.filter (·.beatsBaselineStage2)) with
    | none => rfl | some k =>
      have hsub : ∀ l : List ModelRunEntry, (l.filter fun e => e.totalEffectiveDials == k).length = ((l.map entryKey).filter fun t => t.2.2.2.1 == k).length := fun l => by
        induction l with | nil => rfl | cons a as ih => simp only [List.filter_cons, List.map_cons, entryKey]; split_ifs <;> simp [ih]
      simp only [List.length_map, hsub, hW]
/-- Exact positive Kraft remainder `0 < remainingAlpha (1/20) smStructuralBoxMenu.models < 1/20`. -/
theorem smStructuralBoxMenu_kraft_remainder_bounds :
    0 < remainingAlpha preRegisteredAlpha smStructuralBoxMenu.models ∧ remainingAlpha preRegisteredAlpha smStructuralBoxMenu.models < preRegisteredAlpha := by
  have hlen : ∀ m ∈ smStructuralBoxMenu.models, 31 ≤ descriptionLength m := smStructuralModels_descLen_bounds.1; have hcard : smStructuralBoxMenu.models.length = 546 := by decide +kernel
  have hsum_le : (smStructuralBoxMenu.models.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum ≤ 546 * (2 : ℚ)⁻¹ ^ 31 := by
    have hbd : ∀ l : List LieModelSpec, (∀ m ∈ l, 31 ≤ descriptionLength m) → (l.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum ≤ (l.length : ℚ) * (2 : ℚ)⁻¹ ^ 31 := fun l hl => by
      induction l with | nil => simp | cons a as ih =>
        have h1 : (2 : ℚ)⁻¹ ^ descriptionLength a ≤ (2 : ℚ)⁻¹ ^ 31 := pow_le_pow_of_le_one (by positivity) (by norm_num) (hl a (List.mem_cons_self ..))
        have h2 := ih fun m hm => hl m (List.mem_cons_of_mem _ hm); simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
    simpa [hcard] using hbd smStructuralBoxMenu.models hlen
  have hsum_pos : 0 < (smStructuralBoxMenu.models.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum := by
    cases h : smStructuralBoxMenu.models with
    | nil => simp [h] at hcard
    | cons a as =>
      simp only [List.map_cons, List.sum_cons]; have h1 : (0 : ℚ) < (2 : ℚ)⁻¹ ^ descriptionLength a := by positivity
      have h2 : (0 : ℚ) ≤ (as.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum := List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨m, _, rfl⟩; positivity
      linarith
  simp only [descriptionLength] at hsum_le hsum_pos; unfold remainingAlpha remainingAlphaOf preRegisteredAlpha; constructor <;> norm_num at hsum_le hsum_pos ⊢ <;> linarith
/-- **Master Measure-Theoretic Infinite-Tail Soundness for the Structural-Box SM Menu.** -/
theorem step4_structural_run_familyWise_sound :
    let menu := smStructuralBoxMenu; let cut := fun d => chi2CritOfDof d .alpha005
    let winners := menu.models.filter fun m => beatsBaselineByMDL preRegisteredAlpha cut m (directGroupTheoryVerdict m)
    volume (chargeNeutralityUnitBox ∩ ⋃ m ∈ winners, directNeutralityAcceptanceTube m) / volume chargeNeutralityUnitBox ≤
      ENNReal.ofReal ((preRegisteredAlpha * (1 - remainingAlpha preRegisteredAlpha menu.models / preRegisteredAlpha) : ℚ) : ℝ) ∧
    volume (chargeNeutralityUnitBox ∩ ⋃ m ∈ winners, directNeutralityAcceptanceTube m) / volume chargeNeutralityUnitBox <
      ENNReal.ofReal (preRegisteredAlpha : ℝ) ∧
    (∀ ext : List LieModelSpec, ext.Nodup → menu.models.Disjoint ext →
      (ext.map (modelAlphaShare preRegisteredAlpha)).sum ≤ remainingAlpha preRegisteredAlpha menu.models ∧
      ((menu.models ++ ext).map (modelAlphaShare preRegisteredAlpha)).sum ≤ preRegisteredAlpha) ∧
    (∀ e ∈ smStructuralDualReport.directReadingsOnlyRun.entries, e.readings.all (·.isDirect) = true) := by
  dsimp only; have hα : (0 : ℚ) < preRegisteredAlpha := by norm_num [preRegisteredAlpha]
  obtain ⟨hfw1, hfw2⟩ := twoStage_familyWise_chanceFit_le_alpha hα (fun d => chi2CritOfDof d .alpha005)
    smStructuralBoxMenu.nodup directGroupTheoryVerdict chargeNeutralityUnitBox directNeutralityAcceptanceTube
    (fun m _ => (directGroupTheoryVerdict_chanceFit_sound m).1) (fun m _ => (directGroupTheoryVerdict_chanceFit_sound m).2)
  exact ⟨hfw1, hfw2, fun ext hndE hdisj => infinite_menu_false_discovery_le_alpha hα.le smStructuralBoxMenu.nodup hndE hdisj,
    directReadingsOnlyRun_allDirect _ _ smStructuralBoxMenu⟩

/-- Canonical scalar presets and representative structural models in `smStructuralBoxMenu`. -/
def scHiggs : SingleScalarSpec := ⟨false, 1, 3⟩
def scChargedSinglet : SingleScalarSpec := ⟨false, 0, 6⟩
def scTypeIITriplet : SingleScalarSpec := ⟨false, 2, 6⟩
def structSMHiggs : LieModelSpec := mkStructuralModel .sm5 [scHiggs]
def structSMChargedSinglet : LieModelSpec := mkStructuralModel .sm5 [scChargedSinglet, scHiggs]
def structSMTypeII : LieModelSpec := mkStructuralModel .sm5 [scHiggs, scTypeIITriplet]
def structSMNuRHiggs : LieModelSpec := mkStructuralModel .smNuRMaj [scHiggs]
def structSMNuRDiracHiggs : LieModelSpec := mkStructuralModel .smNuRDirac [scHiggs]
def structSMTypeIIIHiggs : LieModelSpec := mkStructuralModel .smTypeIIISigma [scHiggs]
def structSM2HDMNuR : LieModelSpec := mkStructuralModel .smNuRMaj [scHiggs, scHiggs]
def structSMNoHiggsDelta : LieModelSpec := mkStructuralModel .sm5 [scTypeIITriplet]

/-- **Zero `.undecided` Across All `312` Scored Structural-Box Models.** -/
theorem structural_box_zero_undecided :
    ∀ fam ∈ ([.sm5, .smNuRMaj, .smNuRDirac, .smTypeIIISigma] : List EmergentFermionFamily), ∀ sc ∈ enumScalarSectorsUpTo2,
      (analyzeSMLeptonNumber (mkStructuralModel fam sc) (by cases fam <;> rfl) (by cases fam <;> simp [mkStructuralModel, EmergentFermionFamily.gauge, smGroup, smBmLGroup])).isDecided = true := fun fam hfam sc hsc => by
  have hfast : ∀ f ∈ ([.sm5, .smNuRMaj, .smNuRDirac, .smTypeIIISigma] : List EmergentFermionFamily), ∀ s ∈ enumScalarSectorsUpTo2, (fastTranslatePair f s).isTranslated = true := by decide +kernel
  exact translateLieModel_isTranslated_imp_smLepton_decided _ _ _ ((translate_pair_eq fam hsc).symm ▸ hfast fam hfam sc hsc)

/-- **Direct Stored-Certificate Verification for Representative Signature Classes.** -/
theorem structural_rep_stored_certificates_verified :
    checksRenormOpsPreserveU1L structSMHiggs [-1, 1, 0, 0, 0] [0] = true ∧ checksRenormOpsPreserveU1L structSMChargedSinglet [-1, 1, 0, 0, 0] [0, 0] = true ∧
    checkIntRowComb (opConstraintRows structSMNuRHiggs [0]) [-1, 2, 0, 0, 0, 0, 0, -2] (majoranaTargetVec 7 2 2) = true ∧
    checkIntRowComb (opConstraintRows structSMTypeII [0]) [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, -2] (majoranaTargetVec 7 1 1) = true ∧
    checkIntRowComb (opConstraintRows structSMTypeIIIHiggs [0]) [0, 2, -1, 0, 0, 0, 0, -2] (majoranaTargetVec 7 1 1) = true ∧
    checksRenormOpsPreserveU1L structSMNuRDiracHiggs [0, 0, 0, 1, -1, -1] [0] = true ∧
    checkIntRowComb (opConstraintRows structSMNoHiggsDelta [0]) [1, 0, 0, -1] (majoranaTargetVec 6 1 1) = true ∧
    checksRenormOpsPreserveU1L structSMNoHiggsDelta [0, 1, 0, 0, 0] [-2] = true := by decide +kernel

/-- **Kernel-Certified Structural-Box SM Occam Run (`546` models → `13` signatures, unified prior):**
`546` consistent models, `312` scored (`coverage = 4/7`), `13` distinct signatures (`42×`
compression), `37` Stage 1 survivors, `25` Stage 2 winners, `23` direct-only minimal effective-dial
ties narrowing to `10` custodial (`ρ_tree = 1`) ties in `fullRun` (Type-I `SM + ν_R + H` at `128`
bits + 4 custodial singlet extensions, Type-III `SM + Σ + H` at `135` bits + 4 custodial singlet
extensions; `2HDM + ν_R` compresses to `137` bits under RLE), while `SM + H + h⁺` fails Stage 1. -/
theorem step4_structural_box_sm_run_certified :
    let rep := smStructuralDualReport; let dRun := rep.directReadingsOnlyRun; let fRun := rep.fullRun
    (rep.menuKind = smStructuralMenuKind ∧ rep.menuScope = smStructuralScopeDesc ∧
     rep.remainingAlphaScope = remainingAlphaScopeOf rep.menuKind ∧
     rep.preRegisteredAlpha = 1 / 20 ∧ rep.directMdlBitHorizon = 171 ∧ rep.fullMdlBitHorizon = 182 ∧
     rep.totalConsistentModels = 546 ∧ rep.scoredCount = 312 ∧ rep.menuCoverage = 4 / 7 ∧
     rep.distinctSignatureCount = 13 ∧ rep.distinctSignatureCount < rep.totalConsistentModels) ∧
    (dRun.allDirectReadings = true ∧ dRun.provenanceTag = .proved ∧ dRun.allTiesPreserved = true ∧
     dRun.stage1AllowedNames.length = 37 ∧ dRun.stage2WinnerNames.length = 25 ∧
     dRun.minTestedDials = some 0 ∧ dRun.tiedMinTestedDialWinners.length = 25 ∧
     dRun.minEffectiveDials = some 1 ∧ dRun.tiedMinEffectiveDialWinners.length = 23) ∧
    (fRun.allDirectReadings = false ∧ fRun.provenanceTag = .computed ∧ fRun.allTiesPreserved = true ∧
     fRun.stage1AllowedNames.length = 37 ∧ fRun.stage2WinnerNames.length = 25 ∧
     fRun.minTestedDials = some 0 ∧ fRun.tiedMinTestedDialWinners.length = 12 ∧
     fRun.minEffectiveDials = some 1 ∧ fRun.tiedMinEffectiveDialWinners.length = 10) ∧
    (structSMHiggs ∈ smStructuralBoxMenu.models ∧ structSMChargedSinglet ∈ smStructuralBoxMenu.models ∧
     structSMTypeII ∈ smStructuralBoxMenu.models ∧ structSMNuRHiggs ∈ smStructuralBoxMenu.models ∧
     structSMNuRDiracHiggs ∈ smStructuralBoxMenu.models ∧ structSMTypeIIIHiggs ∈ smStructuralBoxMenu.models ∧
     structSM2HDMNuR ∈ smStructuralBoxMenu.models) ∧
    ((scoreModelDirect .directReadingsOnly preRegisteredAlpha structSMHiggs).stage1PassesFit = false ∧
     (scoreModelDirect .fullRun preRegisteredAlpha structSMChargedSinglet).stage1PassesFit = false ∧
     translateLieModel structSMChargedSinglet = .translated ⟨.exactZeroDials, .noMassAtAnyRenormOrder, .forbidden, .forbidden, .custodialDoubletsOnly⟩ 0 0 ∧
     descriptionLength structSMNuRHiggs = 128 ∧ descriptionLength structSM2HDMNuR = 137 ∧
     (scoreModelDirect .fullRun preRegisteredAlpha structSMNuRHiggs).beatsBaselineStage2 = true ∧ (scoreModelDirect .fullRun preRegisteredAlpha structSMNuRHiggs).totalEffectiveDials = 1 ∧
     (scoreModelDirect .fullRun preRegisteredAlpha structSMTypeIIIHiggs).beatsBaselineStage2 = true ∧ (scoreModelDirect .fullRun preRegisteredAlpha structSMTypeIIIHiggs).totalEffectiveDials = 1 ∧
     (scoreModelDirect .fullRun preRegisteredAlpha structSMTypeII).stage1PassesFit = true ∧ (scoreModelDirect .fullRun preRegisteredAlpha structSMTypeII).testedDials = 1 ∧
     (scoreModelDirect .fullRun preRegisteredAlpha structSMTypeII).totalEffectiveDials = 2 ∧ (scoreModelDirect .fullRun preRegisteredAlpha structSM2HDMNuR).stage1PassesFit = true ∧
     (scoreModelDirect .fullRun preRegisteredAlpha structSM2HDMNuR).totalEffectiveDials = 2 ∧
     (scoreModelDirect .directReadingsOnly preRegisteredAlpha structSMNuRDiracHiggs).stage1PassesFit = true ∧ (scoreModelDirect .directReadingsOnly preRegisteredAlpha structSMNuRDiracHiggs).beatsBaselineStage2 = false) ∧
    (∃ qF qS : List ℤ, RenormOpsPreserveU1L structSMChargedSinglet (fun i => qF.getD i 0) (fun j => qS.getD j 0) ∧ 0 < qF.getD 1 0) ∧
    (0 < rep.remainingAlpha ∧ rep.remainingAlpha < 1 / 20) ∧
    (paramsOn id (structurelessOutcomeSet 3 0) = 3 ∧ testedPredictionsOn 3 0 id (structurelessOutcomeSet 3 0) = 0) := by
  have hd_eq := summary_counts_of_key_eq (scoreGroups_structural_cached_keys .directReadingsOnly) .directReadingsOnly
  have hf_eq := summary_counts_of_key_eq (scoreGroups_structural_cached_keys .fullRun) .fullRun
  have hsc1 : [scHiggs] ∈ enumScalarSectorsUpTo2 := by decide +kernel
  have hsc2 : [scChargedSinglet, scHiggs] ∈ enumScalarSectorsUpTo2 := by decide +kernel
  have hsc3 : [scHiggs, scTypeIITriplet] ∈ enumScalarSectorsUpTo2 := by decide +kernel
  have hsc4 : [scHiggs, scHiggs] ∈ enumScalarSectorsUpTo2 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, smStructuralBoxMenu_kraft_remainder_bounds,
    (structurelessBaseline_exact 3 0 directReadingsBenchmarks.toMeasurementWithTh).1,
    (structurelessBaseline_exact 3 0 directReadingsBenchmarks.toMeasurementWithTh).2.2.1⟩
  · simp only [smStructuralDualReport, runStep4DualReport, groupBySignature_structural_eq]
    have hfm : ∀ gs : List (TranslationOutcome × List (EmergentFermionFamily × List SingleScalarSpec)), ∀ init,
        ((gs.map fun p => (p.1, p.2.map fun q => mkStructuralModel q.1 q.2)).filter fun p => p.1.isTranslated).foldl (fun acc p => acc + p.2.length) init =
        (gs.filter fun p => p.1.isTranslated).foldl (fun acc p => acc + p.2.length) init := fun gs => by
      induction gs with | nil => intro _; rfl | cons a as ih => intro init; simp only [List.map_cons, List.filter_cons]; split_ifs <;> simp [ih]
    have hlenM : smStructuralBoxMenu.models.length = smStructuralPairs.length := by simp [smStructuralBoxMenu, smStructuralModels]
    have hlenG : ((groupPairsByFast smStructuralPairs).map fun p => (p.1, p.2.map fun q => mkStructuralModel q.1 q.2)).length = (groupPairsByFast smStructuralPairs).length := List.length_map _
    rw [hfm _ 0, hlenM, hlenG]; decide +kernel
  · have hdr : smStructuralDualReport.directReadingsOnlyRun = summarizeEntries .directReadingsOnly (scoreGroups .directReadingsOnly preRegisteredAlpha (groupBySignature translateLieModel smStructuralBoxMenu.models)) := rfl
    rw [hdr, hd_eq.1, hd_eq.2.1, hd_eq.2.2.1, hd_eq.2.2.2.1, hd_eq.2.2.2.2.1, hd_eq.2.2.2.2.2.1, hd_eq.2.2.2.2.2.2]
    have hd : let s := summarizeEntries .directReadingsOnly (fastEntriesOfMode .directReadingsOnly); s.allDirectReadings = true ∧ s.stage1AllowedNames.length = 37 ∧ s.stage2WinnerNames.length = 25 ∧ s.minTestedDials = some 0 ∧ s.tiedMinTestedDialWinners.length = 25 ∧ s.minEffectiveDials = some 1 ∧ s.tiedMinEffectiveDialWinners.length = 23 := by decide +kernel
    exact ⟨hd.1, rfl, rfl, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2⟩
  · have hfr : smStructuralDualReport.fullRun = summarizeEntries .fullRun (scoreGroups .fullRun preRegisteredAlpha (groupBySignature translateLieModel smStructuralBoxMenu.models)) := rfl
    rw [hfr, hf_eq.1, hf_eq.2.1, hf_eq.2.2.1, hf_eq.2.2.2.1, hf_eq.2.2.2.2.1, hf_eq.2.2.2.2.2.1, hf_eq.2.2.2.2.2.2]
    have hf : let s := summarizeEntries .fullRun (fastEntriesOfMode .fullRun); s.allDirectReadings = false ∧ s.stage1AllowedNames.length = 37 ∧ s.stage2WinnerNames.length = 25 ∧ s.minTestedDials = some 0 ∧ s.tiedMinTestedDialWinners.length = 12 ∧ s.minEffectiveDials = some 1 ∧ s.tiedMinEffectiveDialWinners.length = 10 := by decide +kernel
    exact ⟨hf.1, rfl, rfl, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩
  · have hmemOf : ∀ fam sc, sc ∈ enumScalarSectorsUpTo2 → mkStructuralModel fam sc ∈ smStructuralBoxMenu.models := fun fam sc h => by
      rw [mem_smStructuralBoxMenu_iff]; obtain ⟨hl, hp, hv⟩ := (mem_enumScalarSectorsUpTo2_iff sc).mp h; exact ⟨fam, sc, hl, hp, hv, rfl⟩
    exact ⟨hmemOf _ _ hsc1, hmemOf _ _ hsc2, hmemOf _ _ hsc3, hmemOf _ _ hsc1, hmemOf _ _ hsc1, hmemOf _ _ hsc1, hmemOf _ _ hsc4⟩
  · have h1 := translate_pair_eq .sm5 hsc1; have h2 := translate_pair_eq .sm5 hsc2; have h3 := translate_pair_eq .sm5 hsc3
    have h4 := translate_pair_eq .smNuRMaj hsc1; have h5 := translate_pair_eq .smNuRDirac hsc1; have h6 := translate_pair_eq .smTypeIIISigma hsc1; have h7 := translate_pair_eq .smNuRMaj hsc4
    have d1 := descriptionLength_mkStructuralModel_cached .sm5 hsc1; have d2 := descriptionLength_mkStructuralModel_cached .sm5 hsc2; have d3 := descriptionLength_mkStructuralModel_cached .sm5 hsc3
    have d4 := descriptionLength_mkStructuralModel_cached .smNuRMaj hsc1; have d5 := descriptionLength_mkStructuralModel_cached .smNuRDirac hsc1; have d6 := descriptionLength_mkStructuralModel_cached .smTypeIIISigma hsc1; have d7 := descriptionLength_mkStructuralModel_cached .smNuRMaj hsc4
    have hms : ∀ α m, modelAlphaShare α m = α * (2 : ℚ)⁻¹ ^ descriptionLength m := fun _ _ => rfl
    simp only [scoreModelDirect, instantiateModelEntry, hms, structSMHiggs, structSMChargedSinglet, structSMTypeII,
      structSMNuRHiggs, structSMNuRDiracHiggs, structSMTypeIIIHiggs, structSM2HDMNuR, h1, h2, h3, h4, h5, h6, h7, d1, d2, d3, d4, d5, d6, d7]; decide +kernel
  · exact ⟨[-1, 1, 0, 0, 0], [0, 0], leptonNumberWitness_satisfies_renormOpsPreserveU1L _ _ _ structural_rep_stored_certificates_verified.2.1, by decide⟩

end EverythingIsALie.Foundations.Occam