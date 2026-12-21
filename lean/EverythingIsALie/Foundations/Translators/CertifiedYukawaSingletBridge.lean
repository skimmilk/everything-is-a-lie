/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Foundations.Translators.SUNRootSysModel
import EverythingIsALie.Foundations.Translators.GeneralYukawaFlavorCompiler

/-!
# Certified Freudenthal–Racah–Speiser Yukawa Singlet Bridge

Upgrades the gauge-invariant Yukawa operator compiler (`GeneralYukawaFlavorCompiler.lean`) to use
the certified Freudenthal–Racah–Speiser trilinear singlet engine across all ten certified simple
Lie algebras (`SU(2)`, `SU(3)`, `SU(4)`, `SU(5)`, `Sp(2)`, `G₂`, `SO(7)`, `SO(8)`, `SO(10)`, `E₆`):

1. **Exact Euclidean-to-Dynkin Bridge (`simpleFactorToRootSys`, `euclideanToDynkin`)**: exact
   coroot inner-product conversions matching `CertifiedReductiveEnumerator` Euclidean weights to
   `rsSU2`..`rsE6`, with kernel-verified checks on benchmark representations across all ten
   algebras.
2. **Certified Yukawa Operator Compiler (`factorTrilinearSingletMultCertified`,
   `factorHasCertifiedTrilinearSinglet`, `IsGaugeInvariantYukawaCertified`,
   `compileYukawaOperatorsCertified`)**: mirrors `GeneralYukawaFlavorCompiler` while upgrading the
   trilinear singlet screen and `E₆` weight conjugation (`27 ↔ 27̄`).
3. **Real-Module Soundness on `SU(2)`, `SU(3)`, `SU(4)`, `SU(5)` (`suN_certified_yukawa_factor_sound`)**:
   whenever `factorHasCertifiedTrilinearSinglet (.su N) r1 r2 r3 = true` (`N ∈ {2, 3, 4, 5}`), the
   true Mathlib `SimpleHighestWeight` triple tensor product over `SpecialLinear.sl (Fin N) ℂ` has
   strictly positive trivial-module multiplicity equal to `factorTrilinearSingletMultCertified`.
4. **Backward Compatibility & Strict Upgrade (`certified_yukawa_agrees_on_sm_and_2hdm`,
   `certified_yukawa_strictly_extends_pieri`)**: proves exact agreement on SM, SM + `ν_R`,
   Type-I/II/general 2HDM, and minimal `SU(5)`, and strict extension to Georgi–Jarlskog `SU(5)`
   (`10·5̄·45̄_H`), `SO(10)` (`16·16·10_H`, `16·16·120_H`, `16·16·126̄_H`), `E₆` (`27·27·27_H`),
   and `SU(3)` adjoint (`8·8·8`).
-/

open EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Lie.WeylDimension (toRatVec)

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

/-! ### 1. Exact Euclidean-to-Dynkin Bridge Across All Ten Certified Algebras -/

/-- Maps each of the ten certified simple gauge factors to its `RootSys`. -/
def simpleFactorToRootSys : SimpleFactor → Option RootSys
  | .su 2 => some rsSU2
  | .su 3 => some rsSU3
  | .su 4 => some rsSU4
  | .su 5 => some rsSU5
  | .sp 2 => some rsSp2
  | .g2 => some rsG2
  | .so 7 => some rsSO7
  | .so 8 => some rsSO8
  | .so 10 => some rsSO10
  | .e6 => some rsE6
  | _ => none

/-- Zero-pads or preserves a Euclidean `HighestWeight` to fixed ambient dimension `d`. -/
def padWeight (d : ℕ) (lam : HighestWeight) : HighestWeight :=
  if lam.length = d then lam else (List.range d).map fun i => lam.getD i 0

/-- Extracts an exact integer from a rational number `q` when `q.den = 1`. -/
def ratToIntOpt (q : ℚ) : Option Int :=
  if q.den == 1 then some q.num else none

/-- Rational inner product of two coordinate lists. -/
def dotRat (u v : List ℚ) : ℚ :=
  (List.zipWith (· * ·) u v).sum

/-- Converts a Euclidean weight `w` to dominant integral Dynkin coordinates via explicit simple
coroots `α_i^∨ = (2 / ‖α_i‖²) α_i`, returning `none` if any pairing is non-integral or negative. -/
def corootsToDynkin (coroots : List (List ℚ)) (w : List ℚ) : Option Wt :=
  match coroots.mapM fun αv => ratToIntOpt (dotRat w αv) with
  | some d => if d.all (0 ≤ ·) then some d else none
  | none => none

/-- Simple coroots of `Sp(2)` (`C₂`) matching `posRootsC 2` and `rsSp2`. -/
def simpleCorootsSp2 : List (List ℚ) := [[1, -1], [0, 1]]

/-- Simple coroots of `G₂` matching `posRootsG2` (`α₀ = (1,-1,0)`, `α₁ = (-2,1,1)`) and `rsG2`. -/
def simpleCorootsG2 : List (List ℚ) := [[1, -1, 0], [-2 / 3, 1 / 3, 1 / 3]]

/-- Simple coroots of `SO(7)` (`B₃`) matching `posRootsB 3` and `rsSO7`. -/
def simpleCorootsSO7 : List (List ℚ) := [[1, -1, 0], [0, 1, -1], [0, 0, 2]]

/-- Simple coroots of `SO(8)` (`D₄`) matching `posRootsD 4` and `rsSO8`. -/
def simpleCorootsSO8 : List (List ℚ) :=
  [[1, -1, 0, 0], [0, 1, -1, 0], [0, 0, 1, -1], [0, 0, 1, 1]]

/-- Simple coroots of `SO(10)` (`D₅`) matching `posRootsD 5` and `rsSO10`. -/
def simpleCorootsSO10 : List (List ℚ) :=
  [[1, -1, 0, 0, 0], [0, 1, -1, 0, 0], [0, 0, 1, -1, 0], [0, 0, 0, 1, -1], [0, 0, 0, 1, 1]]

/-- Simple coroots of `E₆` matching `posRootsE6` and `rsE6` (branching node at index `2`). -/
def simpleCorootsE6 : List (List ℚ) :=
  [ [1 / 2, 1 / 2, 1 / 2, -1 / 2, -1 / 2, -1 / 2, -1 / 2, 1 / 2],
    [0, 0, 0, 0, 0, 0, 1, -1],
    [0, 0, 0, 0, 0, 1, -1, 0],
    [0, 0, 0, 0, 1, -1, 0, 0],
    [0, 0, 0, 1, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 1] ]

/-- Converts a Euclidean `HighestWeight` in `CertifiedReductiveEnumerator` convention to dominant
Dynkin coordinates `Wt` for any `SU(n ≥ 2)` or certified non-`SU` factor. -/
def euclideanToDynkin (F : SimpleFactor) (lam : HighestWeight) : Option Wt :=
  match F with
  | .su n => if 2 ≤ n then some ((suDynkinLabels n lam).map Int.ofNat) else none
  | .sp 2 => corootsToDynkin simpleCorootsSp2 (padWeight 2 lam)
  | .g2 => corootsToDynkin simpleCorootsG2 (padWeight 3 lam)
  | .so 7 => corootsToDynkin simpleCorootsSO7 (padWeight 3 lam)
  | .so 8 => corootsToDynkin simpleCorootsSO8 (padWeight 4 lam)
  | .so 10 => corootsToDynkin simpleCorootsSO10 (padWeight 5 lam)
  | .e6 => corootsToDynkin simpleCorootsE6 (padWeight 8 lam)
  | _ => none

/-- Reconstructs the unique `E₆` Euclidean weight (`w₀ = w₁ = w₂`) from Dynkin coordinates
`[c₀, c₁, c₂, c₃, c₄, c₅]`. -/
def e6EuclideanFromDynkin (c : Wt) : HighestWeight :=
  let c0 : ℚ := getInt c 0; let c1 : ℚ := getInt c 1; let c2 : ℚ := getInt c 2
  let c3 : ℚ := getInt c 3; let c4 : ℚ := getInt c 4; let c5 : ℚ := getInt c 5
  let u6 := (c5 + c1) / 2
  let u7 := (c5 - c1) / 2
  let u5 := u6 + c2
  let u4 := u5 + c3
  let u3 := u4 + c4
  let u0 := (2 * c0 + u3 + u4 + u5 + u6 - u7) / 3
  [u0, u0, u0, u3, u4, u5, u6, u7]

/-- Conjugate highest weight extending `conjHighestWeight` with the exact `E₆` diagram-automorphism
duality `[c₀, c₁, c₂, c₃, c₄, c₅] ↦ [c₄, c₃, c₂, c₁, c₀, c₅]`. -/
def conjHighestWeightCertified (F : SimpleFactor) (lam : HighestWeight) : HighestWeight :=
  match F with
  | .e6 =>
    match euclideanToDynkin .e6 lam with
    | some d => e6EuclideanFromDynkin [getInt d 4, getInt d 3, getInt d 2, getInt d 1, getInt d 0, getInt d 5]
    | none => conjHighestWeight .e6 lam
  | _ => conjHighestWeight F lam

/-- Kernel verification of `padWeight` ambient dimensions against `ambientDim (posRootsOf F)`. -/
theorem ambientDim_nonSU_certified :
    ambientDim (posRootsOf (.sp 2)) = 2 ∧ ambientDim (posRootsOf .g2) = 3 ∧
    ambientDim (posRootsOf (.so 7)) = 3 ∧ ambientDim (posRootsOf (.so 8)) = 4 ∧
    ambientDim (posRootsOf (.so 10)) = 5 ∧ ambientDim (posRootsOf .e6) = 8 := by decide

/-- Standard higher-representation Euclidean highest weights used in GUT benchmarks. -/
abbrev hwSU5_45 : HighestWeight := [2, 2, 1, 1, 0]
abbrev hwSU5_45bar : HighestWeight := [2, 1, 1, 0, 0]
abbrev hwSO10_10 : HighestWeight := [1, 0, 0, 0, 0]
abbrev hwSO10_120 : HighestWeight := [1, 1, 1, 0, 0]
abbrev hwSO10_126 : HighestWeight := [1, 1, 1, 1, 1]
abbrev hwSO10_126bar : HighestWeight := [1, 1, 1, 1, -1]
abbrev hwE6_27bar : HighestWeight := toRatVec 3 [1, 1, 1, 3, 0, 0, 0, 0]

/-- Kernel verification of `euclideanToDynkin` across `Sp(2)`, `SO(7)`, `SO(8)`, `SO(10)`, `G₂`,
`E₆`, and `SU(5)`, including exact conjugation on `SU(5)` `45 ↔ 45̄`, `SO(10)` `126 ↔ 126̄`, and
`E₆` `27 ↔ 27̄`. -/
theorem euclideanToDynkin_ten_algebra_verification :
    (euclideanToDynkin (.sp 2) [1, 0] = some [1, 0] ∧
     euclideanToDynkin (.sp 2) [1, 1] = some [0, 1] ∧
     euclideanToDynkin (.sp 2) [2, 0] = some [2, 0]) ∧
    (euclideanToDynkin (.so 7) [1, 0, 0] = some [1, 0, 0] ∧
     euclideanToDynkin (.so 7) (toRatVec 2 [1, 1, 1]) = some [0, 0, 1]) ∧
    (euclideanToDynkin (.so 8) [1, 0, 0, 0] = some [1, 0, 0, 0] ∧
     euclideanToDynkin (.so 8) (toRatVec 2 [1, 1, 1, -1]) = some [0, 0, 1, 0] ∧
     euclideanToDynkin (.so 8) (toRatVec 2 [1, 1, 1, 1]) = some [0, 0, 0, 1]) ∧
    (euclideanToDynkin (.so 10) hwSO10_10 = some [1, 0, 0, 0, 0] ∧
     euclideanToDynkin (.so 10) hwSO10Spinor = some [0, 0, 0, 0, 1] ∧
     euclideanToDynkin (.so 10) hwSO10_120 = some [0, 0, 1, 0, 0] ∧
     euclideanToDynkin (.so 10) hwSO10_126 = some [0, 0, 0, 0, 2] ∧
     conjHighestWeightCertified (.so 10) hwSO10_126 = hwSO10_126bar ∧
     euclideanToDynkin (.so 10) hwSO10_126bar = some [0, 0, 0, 2, 0]) ∧
    (euclideanToDynkin .g2 [0, -1, 1] = some [1, 0] ∧
     euclideanToDynkin .g2 [-1, -1, 2] = some [0, 1]) ∧
    (euclideanToDynkin .e6 hwE6_27 = some [1, 0, 0, 0, 0, 0] ∧
     conjHighestWeightCertified .e6 hwE6_27 = hwE6_27bar ∧
     euclideanToDynkin .e6 hwE6_27bar = some [0, 0, 0, 0, 1, 0] ∧
     euclideanToDynkin .e6 (toRatVec 2 [1, 1, 1, 1, 1, 1, 1, 1]) = some [0, 0, 0, 0, 0, 1]) ∧
    (euclideanToDynkin (.su 5) hwSU5_45 = some [0, 1, 0, 1] ∧
     conjHighestWeightCertified (.su 5) hwSU5_45 = hwSU5_45bar ∧
     euclideanToDynkin (.su 5) hwSU5_45bar = some [1, 0, 1, 0]) := by decide +kernel

/-! ### 2. Certified Trilinear Singlet Multiplicity & Yukawa Operator Compiler -/

/-- Certified trilinear singlet multiplicity `mult(1, r₁ ⊗ r₂ ⊗ r₃)` on a simple gauge factor:
uses `certifiedTrilinearSingletMult` on all ten certified algebras when `euclideanToDynkin`
succeeds (returning `0` on out-of-fuel `none`), falling back to `factorHasTrilinearSinglet` on
non-covered factors or non-dominant inputs. -/
def factorTrilinearSingletMultCertified (F : SimpleFactor) (r1 r2 r3 : HighestWeight) : ℕ :=
  match simpleFactorToRootSys F, euclideanToDynkin F r1, euclideanToDynkin F r2, euclideanToDynkin F r3 with
  | some R, some d1, some d2, some d3 =>
    match certifiedTrilinearSingletMult R (generatePosRoots R) d1 d2 d3 with
    | some m => m.toNat
    | none => 0
  | _, _, _, _ => if factorHasTrilinearSinglet F r1 r2 r3 then 1 else 0

/-- Boolean certified trilinear singlet test `0 < mult(1, r₁ ⊗ r₂ ⊗ r₃)`. -/
def factorHasCertifiedTrilinearSinglet (F : SimpleFactor) (r1 r2 r3 : HighestWeight) : Bool :=
  0 < factorTrilinearSingletMultCertified F r1 r2 r3

/-- Scalar representation insertion using `conjHighestWeightCertified` (agrees identically with
`scalarRefRep` outside `E₆` and conjugates `27 ↔ 27̄` on `E₆`). -/
def scalarRefRepCertified {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) (sr : ScalarRef)
    (f : Fin G.gauge.simpleFactors.length) : HighestWeight := match sr with
  | .bare => hwTrivial
  | .scalar s => match scalars[s]? with | some φ => φ.reps f | none => hwTrivial
  | .scalarConj s => match scalars[s]? with
    | some φ => conjHighestWeightCertified G.gauge.simpleFactors[f] (φ.reps f)
    | none => hwTrivial

/-- Decidable gauge-invariance predicate using `factorHasCertifiedTrilinearSinglet`. -/
def IsGaugeInvariantYukawaCertified {G : YukawaSymmetry} (fermions : List (ChiralSpecies G))
    (scalars : List (ScalarSpecies G)) (t : YukawaTerm) : Prop :=
  match fermions[t.leftIdx]?, fermions[t.rightIdx]? with
  | some f1, some f2 =>
    (∀ a : Fin G.gauge.numU1, f1.u1Charges a + f2.u1Charges a + scalarRefU1 scalars t.scalarRef a = 0) ∧
    (∀ z : Fin G.numZ2, xor (xor (f1.z2Charges z) (f2.z2Charges z)) (scalarRefZ2 scalars t.scalarRef z) = false) ∧
    (∀ i : Fin G.gauge.simpleFactors.length,
      factorHasCertifiedTrilinearSinglet G.gauge.simpleFactors[i] (f1.reps i) (f2.reps i)
        (scalarRefRepCertified scalars t.scalarRef i) = true)
  | _, _ => False

instance {G : YukawaSymmetry} (fermions : List (ChiralSpecies G)) (scalars : List (ScalarSpecies G))
    (t : YukawaTerm) : Decidable (IsGaugeInvariantYukawaCertified fermions scalars t) := by
  unfold IsGaugeInvariantYukawaCertified
  cases fermions[t.leftIdx]? <;> cases fermions[t.rightIdx]? <;> infer_instance

/-- Validity predicate for a compiled certified Yukawa/Majorana term. -/
def IsValidCompiledYukawaCertified {G : YukawaSymmetry} (fermions : List (ChiralSpecies G))
    (scalars : List (ScalarSpecies G)) (t : YukawaTerm) : Prop :=
  t.leftIdx < fermions.length ∧ t.rightIdx < fermions.length ∧ t.leftIdx ≤ t.rightIdx ∧
  IsValidScalarRef scalars t.scalarRef ∧ IsGaugeInvariantYukawaCertified fermions scalars t

/-- Executable gauge-invariant Yukawa/Majorana compiler backed by the certified
Freudenthal–Racah–Speiser trilinear singlet engine. -/
def compileYukawaOperatorsCertified {G : YukawaSymmetry} (fermions : List (ChiralSpecies G))
    (scalars : List (ScalarSpecies G)) : List YukawaTerm :=
  (List.range fermions.length).flatMap fun i => (List.range fermions.length).flatMap fun j =>
    if i ≤ j then (candidateScalarRefs scalars).filterMap fun sr =>
      if IsGaugeInvariantYukawaCertified fermions scalars ⟨i, j, sr⟩ then some ⟨i, j, sr⟩ else none
    else []

/-- Certified operator compilation is independent of generation multiplicities `nGen`. -/
theorem compileYukawaOperatorsCertified_eq_zero_nGen {G : YukawaSymmetry}
    (fermions : List (ChiralSpecies G)) (scalars : List (ScalarSpecies G)) :
    compileYukawaOperatorsCertified fermions scalars =
      compileYukawaOperatorsCertified (fermions.map fun s => { s with nGen := 0 }) scalars := by
  have hInv : ∀ t, IsGaugeInvariantYukawaCertified (fermions.map fun s => { s with nGen := 0 }) scalars t ↔
      IsGaugeInvariantYukawaCertified fermions scalars t := fun t => by
    unfold IsGaugeInvariantYukawaCertified; rw [List.getElem?_map, List.getElem?_map]
    cases fermions[t.leftIdx]? <;> cases fermions[t.rightIdx]? <;> rfl
  unfold compileYukawaOperatorsCertified; rw [List.length_map]
  congr 1; funext i; congr 1; funext j
  split_ifs <;> [ (congr 1; funext sr; simp only [hInv]); rfl ]

/-! ### 3. Real-Module Soundness on Mathlib's `SpecialLinear.sl (Fin N) ℂ` (`N ∈ {2, 3, 4, 5}`) -/

section RealModuleSoundness
noncomputable section

open scoped TensorProduct
open LieAlgebra Module
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.VermaModuleExistence
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
open EverythingIsALie.Lie.CartanWeylExistence EverythingIsALie.Lie.BrauerKlimykTensorFormula
open EverythingIsALie.Lie.UniversalSUNCubicAnomalyBridge EverythingIsALie.Lie.UniversalAnomalySoundnessMaster

private lemma suDynkinLabels_int_len (N : ℕ) (r : HighestWeight) :
    ((suDynkinLabels N r).map Int.ofNat).length = (rsSUN N).rank := by
  simp [suDynkinLabels, rsSUN]

private lemma suDynkinLabels_int_dom (N : ℕ) (r : HighestWeight) :
    ∀ x ∈ (suDynkinLabels N r).map Int.ofNat, 0 ≤ x := fun x hx => by
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx; exact Int.natCast_nonneg m

private lemma suNormPart_getD_eq {N : ℕ} (hN : 2 ≤ N) (r : HighestWeight) {i : ℕ} (hi : i < N) :
    (suNormPart N r).getD i 0 =
      listToPartition N r ⟨i, hi⟩ - listToPartition N r ⟨N - 1, by omega⟩ := by
  simp only [suNormPart, suNormalizeList, listToPartition, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hi, List.getElem?_range (by omega : N - 1 < N),
    Option.map_some, Option.getD_some]

private lemma wtOfDynkin_suDynkinLabels_eq {N : ℕ} (hN : 2 ≤ N) (r : HighestWeight)
    (hanti : Antitone (listToPartition N r)) :
    wtOfDynkin (slNRootSysModel N hN) ((suDynkinLabels N r).map Int.ofNat) =
      slNWeightOfPartition N (listToPartition N r) := by
  refine wtOfDynkin_eq_slNWeightOfPartition hN (listToPartition N r) _ fun k => ?_
  have hk : k.1 < N - 1 := k.2
  have hget : getInt ((suDynkinLabels N r).map Int.ofNat) k.1 =
      (((suNormPart N r).getD k.1 0 - (suNormPart N r).getD (k.1 + 1) 0 : ℕ) : Int) := by
    simp [getInt, suDynkinLabels, hk]
  rw [hget, Int.cast_natCast, suNormPart_getD_eq hN r (by omega), suNormPart_getD_eq hN r (by omega)]
  have h1 : listToPartition N r ⟨N - 1, by omega⟩ ≤ listToPartition N r ⟨k.1 + 1, by omega⟩ :=
    hanti (Fin.mk_le_mk.mpr (by omega))
  have h2 : listToPartition N r ⟨k.1 + 1, by omega⟩ ≤ listToPartition N r ⟨k.1, by omega⟩ :=
    hanti (Fin.mk_le_mk.mpr (Nat.le_succ k.1))
  have hnat : (listToPartition N r ⟨k.1, by omega⟩ - listToPartition N r ⟨N - 1, by omega⟩) -
      (listToPartition N r ⟨k.1 + 1, by omega⟩ - listToPartition N r ⟨N - 1, by omega⟩) =
      listToPartition N r ⟨k.1, by omega⟩ - listToPartition N r ⟨k.1 + 1, by omega⟩ := by omega
  rw [hnat, Nat.cast_sub h2]

private lemma exists_irred_decomp_of_wt_eq {N : ℕ} (hN : 2 ≤ N)
    {μ₁ ν₁ μ₂ ν₂ μ₃ ν₃ : Dual ℂ (slNCartanLie N)}
    (h₁ : μ₁ = ν₁) (h₂ : μ₂ = ν₂) (h₃ : μ₃ = ν₃)
    (hd₁ : IsDominantIntegral (slNPosBase N hN) μ₁)
    (hd₂ : IsDominantIntegral (slNPosBase N hN) μ₂)
    (hd₃ : IsDominantIntegral (slNPosBase N hN) μ₃)
    (he₁ : IsDominantIntegral (slNPosBase N hN) ν₁)
    (he₂ : IsDominantIntegral (slNPosBase N hN) ν₂)
    (he₃ : IsDominantIntegral (slNPosBase N hN) ν₃)
    {m : ℤ}
    (hm : ∀ c₃ : Dual ℂ (slNCartanLie N) →₀ ℕ,
      (∀ μ ∈ c₃.support, IsDominantIntegral (slNPosBase N hN) μ) →
      (letI := simpleHighestWeight_finiteDimensional (slNPosBase N hN) hd₁
       letI := simpleHighestWeight_finiteDimensional (slNPosBase N hN) hd₂
       letI := simpleHighestWeight_finiteDimensional (slNPosBase N hN) hd₃
       formalChar (slNCartanLie N)
         ((SimpleHighestWeight (slNPosBase N hN) μ₁ ⊗[ℂ]
           SimpleHighestWeight (slNPosBase N hN) μ₂) ⊗[ℂ]
           SimpleHighestWeight (slNPosBase N hN) μ₃) = irredCharSum (slNPosBase N hN) c₃) →
      (c₃ 0 : ℤ) = m) :
    let b := slNPosBase N hN
    letI := simpleHighestWeight_finiteDimensional b he₁
    letI := simpleHighestWeight_finiteDimensional b he₂
    letI := simpleHighestWeight_finiteDimensional b he₃
    ∃ c₃ : Dual ℂ (slNCartanLie N) →₀ ℕ,
      (∀ μ ∈ c₃.support, IsDominantIntegral b μ) ∧
      formalChar (slNCartanLie N)
        ((SimpleHighestWeight b ν₁ ⊗[ℂ] SimpleHighestWeight b ν₂) ⊗[ℂ] SimpleHighestWeight b ν₃) =
        irredCharSum b c₃ ∧
      (c₃ 0 : ℤ) = m := by
  subst h₁; subst h₂; subst h₃
  let b := slNPosBase N hN
  let _ := simpleHighestWeight_finiteDimensional b he₁
  let _ := simpleHighestWeight_finiteDimensional b he₂
  let _ := simpleHighestWeight_finiteDimensional b he₃
  obtain ⟨c₃, ⟨hc₃, hdec⟩, _⟩ := exists_unique_formalChar_irred_decomp b
    ((SimpleHighestWeight b μ₁ ⊗[ℂ] SimpleHighestWeight b μ₂) ⊗[ℂ] SimpleHighestWeight b μ₃)
  exact ⟨c₃, hc₃, hdec, hm c₃ hc₃ hdec⟩

private lemma factorTrilinearSingletMultCertified_su_pos {N : ℕ} (hN : 2 ≤ N)
    (hR : simpleFactorToRootSys (.su N) = some (rsSUN N)) (r1 r2 r3 : HighestWeight)
    (hpos_bool : factorHasCertifiedTrilinearSinglet (.su N) r1 r2 r3 = true) :
    ∃ m : ℤ,
      certifiedTrilinearSingletMult (rsSUN N) (generatePosRoots (rsSUN N))
        ((suDynkinLabels N r1).map Int.ofNat) ((suDynkinLabels N r2).map Int.ofNat)
        ((suDynkinLabels N r3).map Int.ofNat) = some m ∧
      0 < m ∧ m.toNat = factorTrilinearSingletMultCertified (.su N) r1 r2 r3 := by
  have h1 : 0 < factorTrilinearSingletMultCertified (.su N) r1 r2 r3 := by
    simpa [factorHasCertifiedTrilinearSinglet] using hpos_bool
  have hdef : factorTrilinearSingletMultCertified (.su N) r1 r2 r3 =
      match certifiedTrilinearSingletMult (rsSUN N) (generatePosRoots (rsSUN N))
          ((suDynkinLabels N r1).map Int.ofNat) ((suDynkinLabels N r2).map Int.ofNat)
          ((suDynkinLabels N r3).map Int.ofNat) with
      | some m => m.toNat | none => 0 := by
    simp [factorTrilinearSingletMultCertified, hR, euclideanToDynkin, hN]
  generalize hcert : certifiedTrilinearSingletMult (rsSUN N) (generatePosRoots (rsSUN N))
      ((suDynkinLabels N r1).map Int.ofNat) ((suDynkinLabels N r2).map Int.ofNat)
      ((suDynkinLabels N r3).map Int.ofNat) = res at hdef
  cases res with
  | none => rw [hdef] at h1; simp at h1
  | some m => dsimp only at hdef; rw [hdef] at h1
              exact ⟨m, rfl, by cases m with | ofNat n => simpa using (Nat.cast_pos (α := ℤ)).mpr (by simpa using h1) | negSucc n => simp at h1, hdef.symm⟩

private lemma suN_certified_sound_of_posRoots {N : ℕ} (hN : 2 ≤ N)
    (hpos : CertifiedPosRoots (slNRootSysModel N hN) (generatePosRoots (rsSUN N)))
    (hR : simpleFactorToRootSys (.su N) = some (rsSUN N))
    {r1 r2 r3 : HighestWeight}
    (h1 : Antitone (listToPartition N r1)) (h2 : Antitone (listToPartition N r2))
    (h3 : Antitone (listToPartition N r3))
    (hpos_bool : factorHasCertifiedTrilinearSinglet (.su N) r1 r2 r3 = true) :
    let b := slNPosBase N hN
    letI := simpleHighestWeight_finiteDimensional b (slNWeightOfPartition_isDominantIntegral hN h1)
    letI := simpleHighestWeight_finiteDimensional b (slNWeightOfPartition_isDominantIntegral hN h2)
    letI := simpleHighestWeight_finiteDimensional b (slNWeightOfPartition_isDominantIntegral hN h3)
    ∃ c₃ : Dual ℂ (slNCartanLie N) →₀ ℕ,
      (∀ μ ∈ c₃.support, IsDominantIntegral b μ) ∧
      formalChar (slNCartanLie N)
        ((SimpleHighestWeight b (slNWeightOfPartition N (listToPartition N r1)) ⊗[ℂ]
          SimpleHighestWeight b (slNWeightOfPartition N (listToPartition N r2))) ⊗[ℂ]
          SimpleHighestWeight b (slNWeightOfPartition N (listToPartition N r3))) =
        irredCharSum b c₃ ∧
      0 < c₃ 0 ∧ c₃ 0 = factorTrilinearSingletMultCertified (.su N) r1 r2 r3 := by
  obtain ⟨m, hcert, hm_pos, hm_nat⟩ :=
    factorTrilinearSingletMultCertified_su_pos hN hR r1 r2 r3 hpos_bool
  obtain ⟨c₃, hc₃_dom, hdec, hm_eq⟩ := exists_irred_decomp_of_wt_eq hN
    (wtOfDynkin_suDynkinLabels_eq hN r1 h1)
    (wtOfDynkin_suDynkinLabels_eq hN r2 h2)
    (wtOfDynkin_suDynkinLabels_eq hN r3 h3)
    (wtOfDynkin_isDominantIntegral (slNRootSysModel N hN) (suDynkinLabels_int_len N r1) (suDynkinLabels_int_dom N r1))
    (wtOfDynkin_isDominantIntegral (slNRootSysModel N hN) (suDynkinLabels_int_len N r2) (suDynkinLabels_int_dom N r2))
    (wtOfDynkin_isDominantIntegral (slNRootSysModel N hN) (suDynkinLabels_int_len N r3) (suDynkinLabels_int_dom N r3))
    (slNWeightOfPartition_isDominantIntegral hN h1)
    (slNWeightOfPartition_isDominantIntegral hN h2)
    (slNWeightOfPartition_isDominantIntegral hN h3)
    (slN_trilinear_singlet_mult_of_cert hN hpos
      (suDynkinLabels_int_len N r1) (suDynkinLabels_int_dom N r1)
      (suDynkinLabels_int_len N r2) (suDynkinLabels_int_dom N r2)
      (suDynkinLabels_int_len N r3) (suDynkinLabels_int_dom N r3) hcert)
  exact ⟨c₃, hc₃_dom, hdec, by omega, by rw [← hm_nat, ← hm_eq]; simp⟩

/-- **Real-Module Soundness Theorem (`SU(2)`, `SU(3)`, `SU(4)`, `SU(5)`):** for any
`N ∈ {2, 3, 4, 5}` and valid dominant `SU(N)` partitions `r1, r2, r3`, if
`factorHasCertifiedTrilinearSinglet (.su N) r1 r2 r3 = true`, then the true Mathlib
`SimpleHighestWeight` triple tensor product over `SpecialLinear.sl (Fin N) ℂ` admits an
irreducible decomposition with strictly positive trivial-module multiplicity equal to
`factorTrilinearSingletMultCertified (.su N) r1 r2 r3`. -/
theorem suN_certified_yukawa_factor_sound {N : ℕ} (hN : N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5)
    {r1 r2 r3 : HighestWeight}
    (h1 : Antitone (listToPartition N r1)) (h2 : Antitone (listToPartition N r2))
    (h3 : Antitone (listToPartition N r3))
    (hcert : factorHasCertifiedTrilinearSinglet (.su N) r1 r2 r3 = true) :
    let h2N : 2 ≤ N := by omega
    let b := slNPosBase N h2N
    letI := simpleHighestWeight_finiteDimensional b (slNWeightOfPartition_isDominantIntegral h2N h1)
    letI := simpleHighestWeight_finiteDimensional b (slNWeightOfPartition_isDominantIntegral h2N h2)
    letI := simpleHighestWeight_finiteDimensional b (slNWeightOfPartition_isDominantIntegral h2N h3)
    ∃ c₃ : Dual ℂ (slNCartanLie N) →₀ ℕ,
      (∀ μ ∈ c₃.support, IsDominantIntegral b μ) ∧
      formalChar (slNCartanLie N)
        ((SimpleHighestWeight b (slNWeightOfPartition N (listToPartition N r1)) ⊗[ℂ]
          SimpleHighestWeight b (slNWeightOfPartition N (listToPartition N r2))) ⊗[ℂ]
          SimpleHighestWeight b (slNWeightOfPartition N (listToPartition N r3))) =
        irredCharSum b c₃ ∧
      0 < c₃ 0 ∧ c₃ 0 = factorTrilinearSingletMultCertified (.su N) r1 r2 r3 := by
  rcases hN with rfl | rfl | rfl | rfl
  · exact suN_certified_sound_of_posRoots (by decide) su2CertifiedPosRoots rfl h1 h2 h3 hcert
  · exact suN_certified_sound_of_posRoots (by decide) su3CertifiedPosRoots rfl h1 h2 h3 hcert
  · exact suN_certified_sound_of_posRoots (by decide) su4CertifiedPosRoots rfl h1 h2 h3 hcert
  · exact suN_certified_sound_of_posRoots (by decide) su5CertifiedPosRoots rfl h1 h2 h3 hcert

end
end RealModuleSoundness

/-! ### 4. Backward Compatibility and Strict Upgrade Over Pieri-Only Compilation -/

/-- **Backward Compatibility Theorem:** `compileYukawaOperatorsCertified` agrees identically with
`compileYukawaOperators` on SM, SM + `ν_R`, Type-I 2HDM, Type-II 2HDM, general 2HDM, and minimal
`SU(5)` for all generation numbers `N_g, N_R`. -/
theorem certified_yukawa_agrees_on_sm_and_2hdm (N_g N_R : ℕ) :
    compileYukawaOperatorsCertified (smFermions N_g) smScalars =
      compileYukawaOperators (smFermions N_g) smScalars ∧
    compileYukawaOperatorsCertified (smNuRFermions N_g N_R) smScalars =
      compileYukawaOperators (smNuRFermions N_g N_R) smScalars ∧
    compileYukawaOperatorsCertified (twoHDMFermionsTypeI N_g) twoHDMZ2Scalars =
      compileYukawaOperators (twoHDMFermionsTypeI N_g) twoHDMZ2Scalars ∧
    compileYukawaOperatorsCertified (twoHDMFermionsTypeII N_g) twoHDMZ2Scalars =
      compileYukawaOperators (twoHDMFermionsTypeII N_g) twoHDMZ2Scalars ∧
    compileYukawaOperatorsCertified (smFermions N_g) twoHDMGeneralScalars =
      compileYukawaOperators (smFermions N_g) twoHDMGeneralScalars ∧
    compileYukawaOperatorsCertified (su5Fermions N_g) su5Scalars =
      compileYukawaOperators (su5Fermions N_g) su5Scalars := by
  obtain ⟨hSM, hNuR, hT1, hT2, hGen, hSU5⟩ := compiled_benchmark_operators N_g N_R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSM, compileYukawaOperatorsCertified_eq_zero_nGen]
    change compileYukawaOperatorsCertified (smFermions 0) smScalars = _; decide +kernel
  · rw [hNuR, compileYukawaOperatorsCertified_eq_zero_nGen]
    change compileYukawaOperatorsCertified (smNuRFermions 0 0) smScalars = _; decide +kernel
  · rw [hT1, compileYukawaOperatorsCertified_eq_zero_nGen]
    change compileYukawaOperatorsCertified (twoHDMFermionsTypeI 0) twoHDMZ2Scalars = _; decide +kernel
  · rw [hT2, compileYukawaOperatorsCertified_eq_zero_nGen]
    change compileYukawaOperatorsCertified (twoHDMFermionsTypeII 0) twoHDMZ2Scalars = _; decide +kernel
  · rw [hGen, compileYukawaOperatorsCertified_eq_zero_nGen]
    change compileYukawaOperatorsCertified (smFermions 0) twoHDMGeneralScalars = _; decide +kernel
  · rw [hSU5, compileYukawaOperatorsCertified_eq_zero_nGen]
    change compileYukawaOperatorsCertified (su5Fermions 0) su5Scalars = _; decide +kernel

/-- Georgi–Jarlskog `SU(5)` scalar spectrum (`45_H`, complex). -/
def su5GJScalars : List (ScalarSpecies su5YukSym) :=
  [⟨"45_H", false, ![hwSU5_45], Fin.elim0, Fin.elim0⟩]

/-- `SO(10)` GUT symmetry, chiral `16` fermion spectrum, and `10_H ⊕ 120_H ⊕ 126_H` Higgs sector. -/
abbrev so10YukSym : YukawaSymmetry := ⟨so10Group, 0⟩
def so10Fermions (N_g : ℕ) : List (ChiralSpecies so10YukSym) :=
  [⟨"16", N_g, ![hwSO10Spinor], Fin.elim0, Fin.elim0⟩]
def so10YukScalars : List (ScalarSpecies so10YukSym) :=
  [ ⟨"10_H", true, ![hwSO10_10], Fin.elim0, Fin.elim0⟩,
    ⟨"120_H", true, ![hwSO10_120], Fin.elim0, Fin.elim0⟩,
    ⟨"126_H", false, ![hwSO10_126], Fin.elim0, Fin.elim0⟩ ]

/-- `E₆` GUT symmetry, chiral `27` fermion spectrum, and complex `27_H` Higgs sector. -/
abbrev e6YukSym : YukawaSymmetry := ⟨e6Group, 0⟩
def e6Fermions (N_g : ℕ) : List (ChiralSpecies e6YukSym) :=
  [⟨"27", N_g, ![hwE6_27], Fin.elim0, Fin.elim0⟩]
def e6YukScalars : List (ScalarSpecies e6YukSym) :=
  [⟨"27_H", false, ![hwE6_27], Fin.elim0, Fin.elim0⟩]

/-- `SU(3)` adjoint fermion + real adjoint scalar spectrum (`8 · 8 · 8_H`). -/
abbrev su3AdjYukSym : YukawaSymmetry := ⟨⟨[.su 3], 0⟩, 0⟩
def su3AdjFermions (N_g : ℕ) : List (ChiralSpecies su3AdjYukSym) :=
  [⟨"8", N_g, ![hwSUAdjoint 3], Fin.elim0, Fin.elim0⟩]
def su3AdjScalars : List (ScalarSpecies su3AdjYukSym) :=
  [⟨"8_H", true, ![hwSUAdjoint 3], Fin.elim0, Fin.elim0⟩]

/-- **Strict Upgrade Theorem:** `compileYukawaOperatorsCertified` compiles Georgi–Jarlskog `SU(5)`
(both `10 · 10 · 45_H` and `10 · 5̄ · 45̄_H`, whereas Pieri misses `10 · 10 · 45_H`), `SO(10)` GUT
(`16 · 16 · 10_H`, `16 · 16 · 120_H`, `16 · 16 · 126̄_H`), `E₆` GUT (`27 · 27 · 27_H`, rejecting
`27 · 27 · 27̄_H`), and `SU(3)` adjoint Yukawa (`8 · 8 · 8`, multiplicity `2`), whereas the
Pieri-only `factorHasTrilinearSinglet` returns `false` on every one of those non-Pieri trilinear
invariants. -/
theorem certified_yukawa_strictly_extends_pieri (N_g : ℕ) :
    (compileYukawaOperatorsCertified (su5Fermions N_g) su5GJScalars =
       [⟨0, 0, .scalar 0⟩, ⟨0, 1, .scalarConj 0⟩] ∧
     compileYukawaOperators (su5Fermions N_g) su5GJScalars = [⟨0, 1, .scalarConj 0⟩] ∧
     factorHasTrilinearSinglet (.su 5) hwSUAntisym2 hwSUAntisym2 hwSU5_45 = false) ∧
    (compileYukawaOperatorsCertified (so10Fermions N_g) so10YukScalars =
       [⟨0, 0, .scalar 0⟩, ⟨0, 0, .scalar 1⟩, ⟨0, 0, .scalarConj 2⟩] ∧
     factorHasTrilinearSinglet (.so 10) hwSO10Spinor hwSO10Spinor hwSO10_10 = false ∧
     factorHasTrilinearSinglet (.so 10) hwSO10Spinor hwSO10Spinor hwSO10_120 = false ∧
     factorHasTrilinearSinglet (.so 10) hwSO10Spinor hwSO10Spinor hwSO10_126bar = false) ∧
    (compileYukawaOperatorsCertified (e6Fermions N_g) e6YukScalars = [⟨0, 0, .scalar 0⟩] ∧
     factorHasTrilinearSinglet .e6 hwE6_27 hwE6_27 hwE6_27 = false) ∧
    (compileYukawaOperatorsCertified (su3AdjFermions N_g) su3AdjScalars =
       [⟨0, 0, .bare⟩, ⟨0, 0, .scalar 0⟩] ∧
     factorTrilinearSingletMultCertified (.su 3) (hwSUAdjoint 3) (hwSUAdjoint 3) (hwSUAdjoint 3) = 2 ∧
     factorHasTrilinearSinglet (.su 3) (hwSUAdjoint 3) (hwSUAdjoint 3) (hwSUAdjoint 3) = false) := by
  refine ⟨⟨?_, ?_, by decide⟩,
    ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨?_, by decide +kernel⟩,
    ⟨?_, by decide, by decide⟩⟩
  · rw [compileYukawaOperatorsCertified_eq_zero_nGen]
    change compileYukawaOperatorsCertified (su5Fermions 0) su5GJScalars = _; decide +kernel
  · rw [compileYukawaOperators_eq_zero_nGen]
    change compileYukawaOperators (su5Fermions 0) su5GJScalars = _; decide +kernel
  · rw [compileYukawaOperatorsCertified_eq_zero_nGen]
    change compileYukawaOperatorsCertified (so10Fermions 0) so10YukScalars = _; decide +kernel
  · rw [compileYukawaOperatorsCertified_eq_zero_nGen]
    change compileYukawaOperatorsCertified (e6Fermions 0) e6YukScalars = _; decide +kernel
  · rw [compileYukawaOperatorsCertified_eq_zero_nGen]
    change compileYukawaOperatorsCertified (su3AdjFermions 0) su3AdjScalars = _; decide +kernel

end EverythingIsALie.Foundations.Translators