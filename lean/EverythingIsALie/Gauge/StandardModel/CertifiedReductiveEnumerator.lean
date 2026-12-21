/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Gauge.StandardModel.CertifiedAnomalyEnumerator
import EverythingIsALie.Lie.Anomalies.HighestWeightAnomalyIndices
import EverythingIsALie.Lie.Representations.WeylDimensionFormula

/-!
# Highest-Weight Certified Chiral-Anomaly Enumerator for Arbitrary Reductive Gauge Groups

Purely highest-weight-driven, provably sound-and-complete certified anomaly calculator for
arbitrary compact reductive gauge groups `G = (∏_i G_i) × U(1)^r` covering every simple Lie
factor (`SU(n)`, `SO(n)`, `Sp(2k)`, `G₂`, `F₄`, `E₆`, `E₇`, `E₈`) with **zero hand-typed
representation tables**:
1. Algorithmic positive root systems (`posRootsOf`) for every simple Lie algebra and arbitrary
   highest weights `HighestWeight := List ℚ`.
2. Dimension (`repDim`), canonical Dynkin index (`repDynkinIndex`), cubic anomaly
   (`repCubicAnomaly`), and Witten `π₄ = ℤ₂` parity (`repWittenParity`) computed from the standard
   highest-weight formulas (Weyl, Freudenthal–Casimir, and Banks–Georgi / Okubo). Connecting those
   formulas to actual trace-based representations is proved for all `SU(2)` / `𝔰𝔩₂(ℂ)` spin-`j`
   irreducibles in `Lie/SU2SpinRepBridge.lean` and for the six standard building-block
   representations (`trivial`, `fund`, `antifund`, `antisym2`, `sym2`, `adjoint`) of
   `SU(N)` / `𝔰𝔩_N(ℂ)` for all `N ≥ 3` in `Lie/SUNRepBridge.lean`; arbitrary higher-rank highest
   weights remain open.
3. Decidable rational 5-part anomaly system (`IsReductiveAnomalyFree`) and universal sound,
   complete, duplicate-free enumerators over ANY finite highest-weight pool; automatic pool-free
   branch-and-bound dominant-weight enumeration up to any dimension cutoff `D` for `SU(N)` and
   `SU`-product reductive groups is provided in `Gauge/BoundedWeightEnumerator.lean` (extending
   automatic pool-free enumeration to non-`SU` simple factors remains open).
4. Standard representation invariants proved as theorems, higher-representation witnesses (`SO(12)`
   spinor `32`, `SO(10)` `126`, `SU(3)` `10`, `SU(5)` `15`, `Sp(4)` `4` vs `10`), and SM / LRSM /
   Pati–Salam / `SU(5)` / `SO(10)` / `E₆` / `U(1)²` benchmarks.
-/

namespace EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Gauge.CertifiedAnomalyEnumerator
open EverythingIsALie.Lie.HighestWeightAnomaly EverythingIsALie.Lie.WeylDimension

/-! ### 1. Simple Lie Factors, Algorithmic Positive Roots & Highest-Weight Invariants -/
/-- Every compact simple Lie group family (`sp k` denotes `USp(2k)` of rank `k ≥ 1`). -/
inductive SimpleFactor where
  | su (n : ℕ) | so (n : ℕ) | sp (k : ℕ) | g2 | f4 | e6 | e7 | e8
  deriving DecidableEq, Repr
def SimpleFactor.isValid : SimpleFactor → Bool
  | .su n => decide (2 ≤ n) | .so n => decide (5 ≤ n) | .sp k => decide (1 ≤ k) | _ => true
def SimpleFactor.hasWittenAnomaly : SimpleFactor → Bool
  | .su 2 => true | .sp k => decide (1 ≤ k) | _ => false
/-- Arbitrary highest weight in Euclidean coordinates (`SU(n)`: partition rows; `SO(n)`, `Sp(2k)`,
`G₂..E₈`: standard Euclidean coordinates, including half-integer spinors). -/
abbrev HighestWeight := List ℚ
def basisVecQ (d i : ℕ) (c : ℚ) : List ℚ := (List.range d).map fun j => if j = i then c else 0
def posRootsB (r : ℕ) : List (List ℚ) := posRootsD r ++ (List.range r).map fun i => basisVecQ r i 1
def posRootsC (k : ℕ) : List (List ℚ) := posRootsD k ++ (List.range k).map fun i => basisVecQ k i 2
/-- Algorithmic positive root system `Φ⁺` for every compact simple Lie algebra. -/
def posRootsOf : SimpleFactor → List (List ℚ)
  | .su n => posRootsA (n - 1)
  | .so n => if n % 2 = 0 then posRootsD (n / 2) else posRootsB (n / 2)
  | .sp k => posRootsC k
  | .g2 => posRootsG2 | .f4 => posRootsF4 | .e6 => posRootsE6 | .e7 => posRootsE7 | .e8 => posRootsE8
/-- Lie algebra dimension `dim(𝔤) = rank(𝔤) + 2 |Φ⁺|`. -/
def dimAlgOf : SimpleFactor → ℚ
  | .su n => (n : ℚ) ^ 2 - 1 | .so n => (n : ℚ) * ((n : ℚ) - 1) / 2 | .sp k => (k : ℚ) * (2 * (k : ℚ) + 1)
  | .g2 => 2 + 2 * (posRootsG2.length : ℚ) | .f4 => 4 + 2 * (posRootsF4.length : ℚ)
  | .e6 => 6 + 2 * (posRootsE6.length : ℚ) | .e7 => 7 + 2 * (posRootsE7.length : ℚ)
  | .e8 => 8 + 2 * (posRootsE8.length : ℚ)
def maxRootNormSq (pos : List (List ℚ)) : ℚ := pos.foldl (fun acc α => max acc (vecDot α α)) 0
def ambientDim (pos : List (List ℚ)) : ℕ := match pos with | [] => 0 | v :: _ => v.length
def normWeight (pos : List (List ℚ)) (lam : HighestWeight) : HighestWeight :=
  if lam.length = ambientDim pos then lam else (List.range (ambientDim pos)).map fun i => lam.getD i 0
def ratToNat (q : ℚ) : ℕ := q.num.toNat / q.den
def listToPartition (n : ℕ) (lam : HighestWeight) : Fin n → ℕ := fun i => ratToNat (lam.getD i.1 0)
def isOddInt (q : ℚ) : Bool := q.den == 1 && q.num.natAbs % 2 == 1
def isEvenInt (q : ℚ) : Bool := q.den == 1 && q.num % 2 == 0
/-- Representation dimension `dim(λ)` computed from the standard Weyl dimension expression. -/
def repDim (F : SimpleFactor) (lam : HighestWeight) : ℚ :=
  match F with | .su n => suWeylDim n (listToPartition n lam) | _ => let pos := posRootsOf F; weylDimFromPosRoots pos (normWeight pos lam)
/-- Canonical Dynkin index `T(λ)` (`T(fund of SU(n), Sp(2k)) = 1/2`, `T(vec of SO(n)) = 1`, `T(adj) = h^∨`). -/
def repDynkinIndex (F : SimpleFactor) (lam : HighestWeight) : ℚ :=
  match F with
  | .su n => suDynkinIndex n (listToPartition n lam)
  | _ => let pos := posRootsOf F; (2 / maxRootNormSq pos) * dynkinIndex pos (dimAlgOf F) (normWeight pos lam)
/-- Exact cubic anomaly coefficient `A(λ)`: Banks–Georgi / Okubo formula on `SU(n ≥ 3)`, `0` elsewhere. -/
def repCubicAnomaly (F : SimpleFactor) (lam : HighestWeight) : ℚ :=
  match F with | .su n => if 3 ≤ n then suCubicAnomaly n (listToPartition n lam) else 0 | _ => 0
/-- Witten global `ℤ₂` anomaly parity: `true` iff `F` is `SU(2)` or `Sp(2k)` (`k ≥ 1`) with odd `2 T(λ)`. -/
def repWittenParity (F : SimpleFactor) (lam : HighestWeight) : Bool :=
  match F with
  | .su 2 => isOddInt (2 * repDynkinIndex (.su 2) lam)
  | .sp k => decide (1 ≤ k) && isOddInt (2 * repDynkinIndex (.sp k) lam)
  | _ => false

theorem cubicAnomaly_eq_zero_of_not_su_ge_three (F : SimpleFactor) (lam : HighestWeight)
    (h : ∀ n ≥ 3, F ≠ .su n) : repCubicAnomaly F lam = 0 := by
  cases F with
  | su n => have hn : ¬ 3 ≤ n := fun hge => h n hge rfl; simp [repCubicAnomaly, hn]
  | _ => rfl

@[simp] private lemma ratToNat_zero : ratToNat 0 = 0 := rfl
@[simp] private lemma ratToNat_one : ratToNat 1 = 1 := rfl
@[simp] private lemma ratToNat_two : ratToNat 2 = 2 := rfl
@[simp] private lemma ratToNat_natCast (m : ℕ) : ratToNat (m : ℚ) = m := by simp [ratToNat]
private lemma isOddInt_natCast_iff (m : ℕ) : isOddInt (m : ℚ) = true ↔ Odd m := by simp [isOddInt, Nat.odd_iff]
private lemma listToPartition_su2 (n : ℕ) : listToPartition 2 [(n : ℚ), 0] = su2Weight n := by
  ext i; fin_cases i <;> simp [listToPartition, su2Weight, singleRowWeight]

/-- For every `SU(2)` highest weight `[n, 0]` (`dim = n + 1`), `repWittenParity` computed from the
Weyl–Casimir Dynkin index equals `Odd (su2WittenIndex n)` and holds iff `n % 4 = 1`. -/
theorem wittenParity_iff_twiceDynkin_odd (n : ℕ) :
    (repWittenParity (.su 2) [(n : ℚ), 0] = true ↔ Odd (su2WittenIndex n)) ∧
    (repWittenParity (.su 2) [(n : ℚ), 0] = true ↔ n % 4 = 1) := by
  have h2T : 2 * repDynkinIndex (.su 2) [(n : ℚ), 0] = (su2WittenIndex n : ℚ) := by
    rw [repDynkinIndex, listToPartition_su2, suDynkinIndex_su2, two_mul_su2DynkinIndex]
  have hodd : repWittenParity (.su 2) [(n : ℚ), 0] = true ↔ Odd (su2WittenIndex n) := by
    rw [repWittenParity, h2T, isOddInt_natCast_iff]
  exact ⟨hodd, hodd.trans (su2_witten_parity_iff n)⟩

theorem repWittenParity_eq_isOddInt (F : SimpleFactor) (lam : HighestWeight) (hW : F.hasWittenAnomaly = true) :
    repWittenParity F lam = true ↔ isOddInt (2 * repDynkinIndex F lam) = true := by
  cases F with
  | su n =>
    match n, hW with
    | 2, _ => rfl
    | 0, hW | 1, hW | _ + 3, hW => simp [SimpleFactor.hasWittenAnomaly] at hW
  | sp k => have hk : 1 ≤ k := by simpa [SimpleFactor.hasWittenAnomaly] using hW
            simp [repWittenParity, hk]
  | _ => simp [SimpleFactor.hasWittenAnomaly] at hW

/-! ### 2. Exact Rational 5-Part Anomaly System for Arbitrary Reductive Groups -/
structure ReductiveGroup where
  simpleFactors : List SimpleFactor
  numU1 : ℕ
  deriving DecidableEq, Repr
@[ext] structure ChiralMultiplet (G : ReductiveGroup) where
  reps : Fin G.simpleFactors.length → HighestWeight
  u1Charges : Fin G.numU1 → ℤ
instance (G : ReductiveGroup) : DecidableEq (ChiralMultiplet G) := fun a b =>
  decidable_of_iff (a.reps = b.reps ∧ a.u1Charges = b.u1Charges)
    ⟨fun ⟨h1, h2⟩ => by cases a; cases b; cases h1; cases h2; rfl, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
abbrev NonAbelianMatter (G : ReductiveGroup) := List (Fin G.simpleFactors.length → HighestWeight)
def multipletDim (G : ReductiveGroup) (r : Fin G.simpleFactors.length → HighestWeight) : ℚ :=
  ((List.finRange G.simpleFactors.length).map fun j => repDim G.simpleFactors[j] (r j)).prod
def otherDim (G : ReductiveGroup) (r : Fin G.simpleFactors.length → HighestWeight) (i : Fin G.simpleFactors.length) : ℚ :=
  (((List.finRange G.simpleFactors.length).filter (· != i)).map fun j => repDim G.simpleFactors[j] (r j)).prod
def nonAbelianCubicSum (G : ReductiveGroup) (spec : List (ChiralMultiplet G)) (i : Fin G.simpleFactors.length) : ℚ :=
  (spec.map fun f => repCubicAnomaly G.simpleFactors[i] (f.reps i) * otherDim G f.reps i).sum
def mixedNonAbelianU1Sum (G : ReductiveGroup) (spec : List (ChiralMultiplet G))
    (i : Fin G.simpleFactors.length) (a : Fin G.numU1) : ℚ :=
  (spec.map fun f => 2 * repDynkinIndex G.simpleFactors[i] (f.reps i) * otherDim G f.reps i * (f.u1Charges a : ℚ)).sum
def gravU1Sum (G : ReductiveGroup) (spec : List (ChiralMultiplet G)) (a : Fin G.numU1) : ℚ :=
  (spec.map fun f => multipletDim G f.reps * (f.u1Charges a : ℚ)).sum
def u1CubicSum (G : ReductiveGroup) (spec : List (ChiralMultiplet G)) (a b c : Fin G.numU1) : ℚ :=
  (spec.map fun f => multipletDim G f.reps * (f.u1Charges a : ℚ) * (f.u1Charges b : ℚ) * (f.u1Charges c : ℚ)).sum
def wittenGlobalCount (G : ReductiveGroup) (spec : List (ChiralMultiplet G)) (i : Fin G.simpleFactors.length) : ℚ :=
  (spec.map fun f => if repWittenParity G.simpleFactors[i] (f.reps i) then otherDim G f.reps i else 0).sum

def nonAbelianCubicFree (G : ReductiveGroup) (spec : List (ChiralMultiplet G)) : Prop :=
  ∀ i : Fin G.simpleFactors.length, nonAbelianCubicSum G spec i = 0
def mixedNonAbelianU1Free (G : ReductiveGroup) (spec : List (ChiralMultiplet G)) : Prop :=
  ∀ (i : Fin G.simpleFactors.length) (a : Fin G.numU1), mixedNonAbelianU1Sum G spec i a = 0
def gravU1Free (G : ReductiveGroup) (spec : List (ChiralMultiplet G)) : Prop :=
  ∀ a : Fin G.numU1, gravU1Sum G spec a = 0
def u1CubicFree (G : ReductiveGroup) (spec : List (ChiralMultiplet G)) : Prop :=
  ∀ a b c : Fin G.numU1, u1CubicSum G spec a b c = 0
def wittenGlobalFree (G : ReductiveGroup) (spec : List (ChiralMultiplet G)) : Prop :=
  ∀ i : Fin G.simpleFactors.length, G.simpleFactors[i].hasWittenAnomaly = true → isEvenInt (wittenGlobalCount G spec i) = true
def IsReductiveAnomalyFree (G : ReductiveGroup) (spec : List (ChiralMultiplet G)) : Prop :=
  nonAbelianCubicFree G spec ∧ mixedNonAbelianU1Free G spec ∧ gravU1Free G spec ∧ u1CubicFree G spec ∧ wittenGlobalFree G spec

instance (G : ReductiveGroup) (s : List (ChiralMultiplet G)) : Decidable (nonAbelianCubicFree G s) :=
  inferInstanceAs (Decidable (∀ _ : Fin G.simpleFactors.length, _))
instance (G : ReductiveGroup) (s : List (ChiralMultiplet G)) : Decidable (mixedNonAbelianU1Free G s) :=
  inferInstanceAs (Decidable (∀ (_ : Fin G.simpleFactors.length) (_ : Fin G.numU1), _))
instance (G : ReductiveGroup) (s : List (ChiralMultiplet G)) : Decidable (gravU1Free G s) :=
  inferInstanceAs (Decidable (∀ _ : Fin G.numU1, _))
instance (G : ReductiveGroup) (s : List (ChiralMultiplet G)) : Decidable (u1CubicFree G s) :=
  inferInstanceAs (Decidable (∀ _ _ _ : Fin G.numU1, _))
instance (G : ReductiveGroup) (s : List (ChiralMultiplet G)) : Decidable (wittenGlobalFree G s) :=
  inferInstanceAs (Decidable (∀ _ : Fin G.simpleFactors.length, _))
instance (G : ReductiveGroup) (s : List (ChiralMultiplet G)) : Decidable (IsReductiveAnomalyFree G s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem isReductiveAnomalyFree_single_safe {F : SimpleFactor}
    (hA : ∀ n ≥ 3, F ≠ .su n) (hW : F.hasWittenAnomaly = false)
    (spec : List (ChiralMultiplet ⟨[F], 0⟩)) : IsReductiveAnomalyFree ⟨[F], 0⟩ spec :=
  ⟨fun i => by fin_cases i; simp [nonAbelianCubicSum, cubicAnomaly_eq_zero_of_not_su_ge_three F _ hA],
   fun _ a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun i h => by fin_cases i; simp [hW] at h⟩

/-! ### 3. Provably Sound-and-Complete Enumerators Over Any Finite Highest-Weight Pool -/
def enumerateFinList {α : Type*} (pool : List α) : (m : ℕ) → List (Fin m → α)
  | 0 => [Fin.elim0] | m + 1 => pool.flatMap fun a => (enumerateFinList pool m).map (Fin.cons a)
theorem mem_enumerateFinList_iff {α : Type*} (pool : List α) (m : ℕ) (f : Fin m → α) :
    f ∈ enumerateFinList pool m ↔ ∀ i : Fin m, f i ∈ pool := by
  induction m with
  | zero => simp only [enumerateFinList, List.mem_singleton]; exact ⟨fun _ i => i.elim0, fun _ => Subsingleton.elim _ _⟩
  | succ m ih =>
    simp only [enumerateFinList, List.mem_flatMap, List.mem_map, ih]
    exact ⟨fun ⟨a, ha, r, hr, h⟩ i => h ▸ Fin.cases ha hr i, fun hf => ⟨f 0, hf 0, fun j => f j.succ, fun j => hf j.succ, Fin.cons_self_tail f⟩⟩
theorem enumerateFinList_nodup {α : Type*} {pool : List α} (hp : pool.Nodup) (m : ℕ) : (enumerateFinList pool m).Nodup := by
  induction m with
  | zero => simp [enumerateFinList]
  | succ m ih =>
    rw [enumerateFinList, List.nodup_flatMap]
    refine ⟨fun _ _ => ih.map fun _ _ h => by ext j; simpa using congrFun h j.succ,
      hp.imp fun {a b} hab => List.disjoint_left.mpr fun _ h₁ h₂ => ?_⟩
    rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩; rcases List.mem_map.mp h₂ with ⟨_, _, hEq⟩
    exact hab (by simpa using (congrFun hEq 0).symm)
def enumerateListOfLength {α : Type*} (pool : List α) : (m : ℕ) → List (List α)
  | 0 => [[]] | m + 1 => pool.flatMap fun a => (enumerateListOfLength pool m).map (a :: ·)
theorem mem_enumerateListOfLength_iff {α : Type*} (pool : List α) (m : ℕ) (l : List α) :
    l ∈ enumerateListOfLength pool m ↔ l.length = m ∧ ∀ x ∈ l, x ∈ pool := by
  induction m generalizing l with
  | zero => simp only [enumerateListOfLength, List.mem_singleton, List.length_eq_zero_iff]; exact ⟨fun h => ⟨h, by simp [h]⟩, fun ⟨h, _⟩ => h⟩
  | succ m ih =>
    simp only [enumerateListOfLength, List.mem_flatMap, List.mem_map, ih]
    refine ⟨fun ⟨a, ha, t, ⟨ht, hm⟩, h⟩ => by subst h; exact ⟨by simp [ht], fun x hx => by rcases List.mem_cons.mp hx with rfl | hxt; exact ha; exact hm x hxt⟩,
      fun ⟨hlen, hm⟩ => by cases l with | nil => simp at hlen | cons a t => exact ⟨a, hm a (by simp), t, ⟨by simpa using hlen, fun x hx => hm x (by simp [hx])⟩, rfl⟩⟩
theorem enumerateListOfLength_nodup {α : Type*} {pool : List α} (hp : pool.Nodup) (m : ℕ) : (enumerateListOfLength pool m).Nodup := by
  induction m with
  | zero => simp [enumerateListOfLength]
  | succ m ih =>
    rw [enumerateListOfLength, List.nodup_flatMap]
    refine ⟨fun _ _ => ih.map fun _ _ h => (List.cons.inj h).2, hp.imp fun {a b} hab => List.disjoint_left.mpr fun _ h₁ h₂ => ?_⟩
    rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩; rcases List.mem_map.mp h₂ with ⟨_, _, hEq⟩
    exact hab (List.cons.inj hEq).1.symm

def InMultiChargeBox {m r : ℕ} (B : ℕ) (q : Fin m → Fin r → ℤ) : Prop := ∀ i : Fin m, InChargeBox B (q i)
def attachCharges {G : ReductiveGroup} (matter : NonAbelianMatter G) (q : Fin matter.length → Fin G.numU1 → ℤ) : List (ChiralMultiplet G) :=
  List.ofFn fun i : Fin matter.length => ⟨matter[i], q i⟩
def enumerateMultiBox (m r B : ℕ) : List (Fin m → Fin r → ℤ) := enumerateFinList (enumerateBox r B) m
def enumerateU1Assignments (G : ReductiveGroup) (matter : NonAbelianMatter G) (B : ℕ) : List (Fin matter.length → Fin G.numU1 → ℤ) :=
  (enumerateMultiBox matter.length G.numU1 B).filter fun q => decide (IsReductiveAnomalyFree G (attachCharges matter q))
theorem mem_enumerateMultiBox_iff (m r B : ℕ) (q : Fin m → Fin r → ℤ) : q ∈ enumerateMultiBox m r B ↔ InMultiChargeBox B q := by
  simp only [enumerateMultiBox, mem_enumerateFinList_iff, mem_enumerateBox_iff, InMultiChargeBox]
theorem enumerateMultiBox_nodup (m r B : ℕ) : (enumerateMultiBox m r B).Nodup := enumerateFinList_nodup (enumerateBox_nodup r B) m
theorem mem_enumerateU1Assignments_iff (G : ReductiveGroup) (matter : NonAbelianMatter G) (B : ℕ) (q : Fin matter.length → Fin G.numU1 → ℤ) :
    q ∈ enumerateU1Assignments G matter B ↔ InMultiChargeBox B q ∧ IsReductiveAnomalyFree G (attachCharges matter q) := by
  simp [enumerateU1Assignments, mem_enumerateMultiBox_iff]
theorem enumerateU1Assignments_nodup (G : ReductiveGroup) (matter : NonAbelianMatter G) (B : ℕ) : (enumerateU1Assignments G matter B).Nodup :=
  (enumerateMultiBox_nodup matter.length G.numU1 B).filter _

def multipletPool (G : ReductiveGroup) (repPool : List (Fin G.simpleFactors.length → HighestWeight)) (B : ℕ) : List (ChiralMultiplet G) :=
  repPool.flatMap fun r => (enumerateBox G.numU1 B).map fun q => ⟨r, q⟩
def enumerateFullReductiveSpectra (G : ReductiveGroup) (repPool : List (Fin G.simpleFactors.length → HighestWeight)) (m B : ℕ) : List (List (ChiralMultiplet G)) :=
  (enumerateListOfLength (multipletPool G repPool B) m).filter fun spec => decide (IsReductiveAnomalyFree G spec)
theorem mem_multipletPool_iff (G : ReductiveGroup) (repPool : List (Fin G.simpleFactors.length → HighestWeight)) (B : ℕ) (f : ChiralMultiplet G) :
    f ∈ multipletPool G repPool B ↔ f.reps ∈ repPool ∧ InChargeBox B f.u1Charges := by
  simp only [multipletPool, List.mem_flatMap, List.mem_map, mem_enumerateBox_iff]
  exact ⟨fun ⟨r, hr, q, hq, h⟩ => by subst h; exact ⟨hr, hq⟩, fun ⟨hr, hq⟩ => ⟨f.reps, hr, f.u1Charges, hq, by cases f; rfl⟩⟩
theorem multipletPool_nodup (G : ReductiveGroup) {repPool : List (Fin G.simpleFactors.length → HighestWeight)} (hr : repPool.Nodup) (B : ℕ) :
    (multipletPool G repPool B).Nodup := by
  rw [multipletPool, List.nodup_flatMap]
  refine ⟨fun _ _ => (enumerateBox_nodup G.numU1 B).map fun _ _ h => (ChiralMultiplet.mk.inj h).2,
    hr.imp fun {r₁ r₂} hne => List.disjoint_left.mpr fun _ h₁ h₂ => ?_⟩
  rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩; rcases List.mem_map.mp h₂ with ⟨_, _, hEq⟩; exact hne (ChiralMultiplet.mk.inj hEq).1.symm
theorem mem_enumerateFullReductiveSpectra_iff (G : ReductiveGroup) (repPool : List (Fin G.simpleFactors.length → HighestWeight))
    (m B : ℕ) (spec : List (ChiralMultiplet G)) :
    spec ∈ enumerateFullReductiveSpectra G repPool m B ↔
      spec.length = m ∧ (∀ f ∈ spec, f.reps ∈ repPool ∧ InChargeBox B f.u1Charges) ∧ IsReductiveAnomalyFree G spec := by
  simp only [enumerateFullReductiveSpectra, List.mem_filter, mem_enumerateListOfLength_iff, mem_multipletPool_iff, decide_eq_true_eq, and_assoc]
theorem enumerateFullReductiveSpectra_nodup (G : ReductiveGroup) {repPool : List (Fin G.simpleFactors.length → HighestWeight)} (hr : repPool.Nodup) (m B : ℕ) :
    (enumerateFullReductiveSpectra G repPool m B).Nodup := (enumerateListOfLength_nodup (multipletPool_nodup G hr B) m).filter _

/-! ### 4. Standard Model & Unification Anomaly Theorems and Additional Witnesses -/

abbrev hwTrivial : HighestWeight := []
abbrev hwSUFund : HighestWeight := [1]
abbrev hwSUAntifund (n : ℕ) : HighestWeight := List.replicate (n - 1) 1
abbrev hwSUAdjoint (n : ℕ) : HighestWeight := 2 :: List.replicate (n - 2) 1
abbrev hwSUAntisym2 : HighestWeight := [1, 1]
abbrev hwSUSym2 : HighestWeight := [2]
abbrev hwSO10Spinor : HighestWeight := toRatVec 2 [1, 1, 1, 1, 1]
abbrev hwE6_27 : HighestWeight := toRatVec 3 [2, 2, 2, 0, 0, 0, 0, 0]

private lemma repDim_nonSU {F : SimpleFactor} (h : ∀ n, F ≠ .su n) {lam : HighestWeight}
    (hlen : lam.length = ambientDim (posRootsOf F)) : repDim F lam = weylDimFromPosRoots (posRootsOf F) lam := by
  cases F with | su n => exact absurd rfl (h n) | _ => simp [repDim, normWeight, hlen]
private lemma ltp_trivial (n : ℕ) : listToPartition n hwTrivial = trivialWeight n := by ext i; simp [listToPartition, hwTrivial, trivialWeight]
private lemma ltp_fund (n : ℕ) : listToPartition n hwSUFund = fundWeight n := by
  ext i; cases h : i.1 <;> simp [listToPartition, hwSUFund, fundWeight, singleRowWeight, h]
private lemma ltp_antifund {n : ℕ} (hn : 1 ≤ n) : listToPartition n (hwSUAntifund n) = antifundWeight n := by
  ext i; have hi := i.isLt
  simp only [listToPartition, hwSUAntifund, antifundWeight, conjWeight, fundWeight, singleRowWeight,
    Fin.val_rev, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  by_cases h : i.1 < n - 1 <;> [simp [h, show n - (i.1 + 1) ≠ 0 by omega]; simp [h, show n - (i.1 + 1) = 0 by omega]]
private lemma ltp_adjoint {n : ℕ} (hn : 2 ≤ n) : listToPartition n (hwSUAdjoint n) = adjointWeight n := by
  ext i; have hi := i.isLt
  cases h : i.1 with
  | zero => simp [listToPartition, hwSUAdjoint, adjointWeight, h]
  | succ m =>
    simp only [listToPartition, hwSUAdjoint, adjointWeight, h, Nat.succ_ne_zero, if_false,
      List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
    by_cases hm : m < n - 2 <;> [simp [hm, show m + 1 ≠ n - 1 by omega]; simp [hm, show m + 1 = n - 1 by omega]]
private lemma ltp_antisym2 (n : ℕ) : listToPartition n hwSUAntisym2 = antisym2Weight n := by
  ext i; match h : i.1 with | 0 | 1 | _ + 2 => simp [listToPartition, hwSUAntisym2, antisym2Weight, h]
private lemma ltp_sym2 (n : ℕ) : listToPartition n hwSUSym2 = sym2Weight n := by
  ext i; cases h : i.1 <;> simp [listToPartition, hwSUSym2, sym2Weight, singleRowWeight, h]

/-- **All-`n` `SU(n)` Derived Table Theorem:** every former `SU(n)` table entry (`trivial`, `fund`,
`antifund`, `adjoint`, `antisym2`, `sym2`) is proved directly from the highest-weight formulas. -/
theorem su_standard_invariants {n : ℕ} (hn : 3 ≤ n) :
    (repDim (.su n) hwTrivial = 1 ∧ repDynkinIndex (.su n) hwTrivial = 0 ∧ repCubicAnomaly (.su n) hwTrivial = 0) ∧
    (repDim (.su n) hwSUFund = n ∧ repDynkinIndex (.su n) hwSUFund = 1 / 2 ∧ repCubicAnomaly (.su n) hwSUFund = 1) ∧
    (repDim (.su n) (hwSUAntifund n) = n ∧ repDynkinIndex (.su n) (hwSUAntifund n) = 1 / 2 ∧ repCubicAnomaly (.su n) (hwSUAntifund n) = -1) ∧
    (repDim (.su n) (hwSUAdjoint n) = (n : ℚ) ^ 2 - 1 ∧ repDynkinIndex (.su n) (hwSUAdjoint n) = n ∧ repCubicAnomaly (.su n) (hwSUAdjoint n) = 0) ∧
    (repDim (.su n) hwSUAntisym2 = (n : ℚ) * ((n : ℚ) - 1) / 2 ∧ repDynkinIndex (.su n) hwSUAntisym2 = ((n : ℚ) - 2) / 2 ∧ repCubicAnomaly (.su n) hwSUAntisym2 = (n : ℚ) - 4) ∧
    (repDim (.su n) hwSUSym2 = (n : ℚ) * ((n : ℚ) + 1) / 2 ∧ repDynkinIndex (.su n) hwSUSym2 = ((n : ℚ) + 2) / 2 ∧ repCubicAnomaly (.su n) hwSUSym2 = (n : ℚ) + 4) := by
  have h2 : 2 ≤ n := by omega
  simp only [repDim, repDynkinIndex, repCubicAnomaly, hn, if_pos, ltp_trivial, ltp_fund,
    ltp_antifund (by omega : 1 ≤ n), ltp_adjoint h2, ltp_antisym2, ltp_sym2,
    suWeylDim_trivial, suDynkinIndex_trivial, suCubicAnomaly_trivial,
    suWeylDim_fund h2, suDynkinIndex_fund h2, suCubicAnomaly_fund hn,
    suWeylDim_antifund h2, suDynkinIndex_antifund h2, suCubicAnomaly_antifund hn,
    suWeylDim_adjoint h2, suDynkinIndex_adjoint h2, suCubicAnomaly_adjoint h2,
    suWeylDim_antisym2 h2, suDynkinIndex_antisym2 h2, suCubicAnomaly_antisym2 hn,
    suWeylDim_sym2 h2, suDynkinIndex_sym2 h2, suCubicAnomaly_sym2 hn, and_self]

/-- **Derived `SO(10)` & Exceptional Dimension Table:** every non-`SU` former table dimension
(`SO(10)` `10/16/45`, `G₂` `7/14`, `F₄` `26/52`, `E₆` `27/78`, `E₇` `56/133`, `E₈` `248`) is
proved from `weylDimFromPosRoots` with zero lookup tables. -/
theorem exceptional_and_so10_dims :
    repDim (.so 10) (toRatVec 1 [1, 0, 0, 0, 0]) = 10 ∧ repDim (.so 10) hwSO10Spinor = 16 ∧
    repDim (.so 10) (toRatVec 1 [1, 1, 0, 0, 0]) = 45 ∧
    repDim .g2 (toRatVec 1 [0, -1, 1]) = 7 ∧ repDim .g2 (toRatVec 1 [-1, -1, 2]) = 14 ∧
    repDim .f4 (toRatVec 1 [1, 0, 0, 0]) = 26 ∧ repDim .f4 (toRatVec 1 [1, 1, 0, 0]) = 52 ∧
    repDim .e6 hwE6_27 = 27 ∧ repDim .e6 (toRatVec 2 [1, 1, 1, 1, 1, 1, 1, 1]) = 78 ∧
    repDim .e7 (toRatVec 2 [1, -1, 2, 0, 0, 0, 0, 0]) = 56 ∧
    repDim .e7 (toRatVec 1 [1, -1, 0, 0, 0, 0, 0, 0]) = 133 ∧
    repDim .e8 (toRatVec 1 [1, 1, 0, 0, 0, 0, 0, 0]) = 248 :=
  ⟨by rw [repDim_nonSU (by simp) (by decide)]; exact weylDim_D5_vec,
   by rw [repDim_nonSU (by simp) (by decide)]; exact weylDim_D5_spinor,
   by rw [repDim_nonSU (by simp) (by decide)]; exact weylDim_D5_adj,
   by rw [repDim_nonSU (by simp) (by decide)]; exact weylDim_G2_fund,
   by rw [repDim_nonSU (by simp) (by decide)]; exact weylDim_G2_adj,
   by rw [repDim_nonSU (by simp) (by decide)]; exact weylDim_F4_fund,
   by rw [repDim_nonSU (by simp) (by decide)]; exact weylDim_F4_adj,
   by rw [repDim_nonSU (by simp) (by decide)]; exact weylDim_E6_fund,
   by rw [repDim_nonSU (by simp) (by decide)]; exact weylDim_E6_adj,
   by rw [repDim_nonSU (by simp) (by decide)]; exact weylDim_E7_fund,
   by rw [repDim_nonSU (by simp) (by decide)]; exact weylDim_E7_adj,
   by rw [repDim_nonSU (by simp) (by decide)]; exact weylDim_E8_adj⟩

/-- **Derived `SO(10)` & `G₂` Dynkin Indices:** canonical `‖α_long‖²`-normalized Dynkin indices. -/
theorem so10_and_g2_dynkin :
    repDynkinIndex (.so 10) (toRatVec 1 [1, 0, 0, 0, 0]) = 1 ∧ repDynkinIndex (.so 10) hwSO10Spinor = 2 ∧
    repDynkinIndex .g2 (toRatVec 1 [0, -1, 1]) = 1 ∧ repDynkinIndex .g2 (toRatVec 1 [-1, -1, 2]) = 4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
/-- **Beyond-Menu Witness 1 (`SO(12)` Spinor `32`):** `SO(12)` (`n = 12 ≠ 10`) chiral spinor `(1/2,...,1/2)`. -/
theorem so12_spinor_32_dim_and_anomaly_free :
    let hw := toRatVec 2 [1, 1, 1, 1, 1, 1]
    repDim (.so 12) hw = 32 ∧ repDynkinIndex (.so 12) hw = 4 ∧ repCubicAnomaly (.so 12) hw = 0 ∧
    IsReductiveAnomalyFree ⟨[.so 12], 0⟩ [⟨![hw], Fin.elim0⟩] :=
  ⟨by decide +kernel, by decide +kernel, rfl, isReductiveAnomalyFree_single_safe (fun _ _ h => by cases h) rfl _⟩
/-- **Beyond-Menu Witness 2 (`SO(10)` `126`):** `(1,1,1,1,1)` has `dim = 126`, `A = 0`, anomaly-free. -/
theorem so10_126_dim_and_anomaly_free :
    let hw := toRatVec 1 [1, 1, 1, 1, 1]
    repDim (.so 10) hw = 126 ∧ repCubicAnomaly (.so 10) hw = 0 ∧
    IsReductiveAnomalyFree ⟨[.so 10], 0⟩ [⟨![hw], Fin.elim0⟩] :=
  ⟨by rw [repDim_nonSU (by simp) (by decide)]; exact weylDim_D5_126,
   rfl, isReductiveAnomalyFree_single_safe (fun _ _ h => by cases h) rfl _⟩
/-- **Beyond-Menu Witness 3 (`SU(3)` Decuplet `10`):** `[3, 0, 0]` has `dim = 10`, `A(10) = 27`. -/
theorem su3_decuplet_10_dim_and_anomaly : repDim (.su 3) [3, 0, 0] = 10 ∧ repCubicAnomaly (.su 3) [3, 0, 0] = 27 :=
  ⟨by decide +kernel, by decide +kernel⟩
/-- **Beyond-Menu Witness 4 (`SU(5)` `15`):** `[2, 0, 0, 0, 0]` has `dim = 15`, `A(15) = 9`. -/
theorem su5_sym2_15_dim_and_anomaly : repDim (.su 5) [2, 0, 0, 0, 0] = 15 ∧ repCubicAnomaly (.su 5) [2, 0, 0, 0, 0] = 9 := by
  have hltp : listToPartition 5 [2, 0, 0, 0, 0] = sym2Weight 5 := by ext i; fin_cases i <;> rfl
  rw [repDim, repCubicAnomaly, if_pos (by omega), hltp, suWeylDim_sym2 (by omega), suCubicAnomaly_sym2 (by omega)]; norm_num
/-- **Beyond-Menu Witness 5 (`Sp(4)` Witten Parity From Weyl–Freudenthal):** fund `[1, 0]` (`2T=1` odd) vs adj `[2, 0]` (`2T=6` even). -/
theorem sp4_fund_witten_odd_and_adj_even :
    repDim (.sp 2) [1, 0] = 4 ∧ 2 * repDynkinIndex (.sp 2) [1, 0] = 1 ∧ repWittenParity (.sp 2) [1, 0] = true ∧
    ¬ IsReductiveAnomalyFree ⟨[.sp 2], 0⟩ [⟨![[1, 0]], Fin.elim0⟩] ∧
    repDim (.sp 2) [2, 0] = 10 ∧ 2 * repDynkinIndex (.sp 2) [2, 0] = 6 ∧ repWittenParity (.sp 2) [2, 0] = false ∧
    IsReductiveAnomalyFree ⟨[.sp 2], 0⟩ [⟨![[2, 0]], Fin.elim0⟩] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### 5. Certified Benchmarks Across Standard & BSM Gauge Groups -/

private lemma su3_hw_vals :
    repDim (.su 3) hwTrivial = 1 ∧ repDim (.su 3) hwSUFund = 3 ∧ repDim (.su 3) (hwSUAntifund 3) = 3 ∧
    repDynkinIndex (.su 3) hwTrivial = 0 ∧ repDynkinIndex (.su 3) hwSUFund = 1 / 2 ∧
    repDynkinIndex (.su 3) (hwSUAntifund 3) = 1 / 2 ∧ repCubicAnomaly (.su 3) hwTrivial = 0 ∧
    repCubicAnomaly (.su 3) hwSUFund = 1 ∧ repCubicAnomaly (.su 3) (hwSUAntifund 3) = -1 := by
  have h := su_standard_invariants (n := 3) (by omega)
  exact ⟨h.1.1, by norm_num [h.2.1.1], by norm_num [h.2.2.1.1], h.1.2.1, h.2.1.2.1, h.2.2.1.2.1, h.1.2.2, h.2.1.2.2, h.2.2.1.2.2⟩
private lemma su2_hw_vals :
    repDim (.su 2) hwTrivial = 1 ∧ repDim (.su 2) hwSUFund = 2 ∧
    repDynkinIndex (.su 2) hwTrivial = 0 ∧ repDynkinIndex (.su 2) hwSUFund = 1 / 2 ∧
    repCubicAnomaly (.su 2) hwTrivial = 0 ∧ repCubicAnomaly (.su 2) hwSUFund = 0 ∧
    repWittenParity (.su 2) hwTrivial = false ∧ repWittenParity (.su 2) hwSUFund = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, by decide +kernel, by decide +kernel⟩

abbrev smGroup : ReductiveGroup := ⟨[.su 3, .su 2], 1⟩
abbrev smMatter : NonAbelianMatter smGroup :=
  [![hwSUFund, hwSUFund], ![hwSUAntifund 3, hwTrivial], ![hwSUAntifund 3, hwTrivial],
   ![hwTrivial, hwSUFund], ![hwTrivial, hwTrivial]]
def attachSM (q : Fin 5 → ℤ) : List (ChiralMultiplet smGroup) := attachCharges smMatter fun i _ => q i

theorem sm1Gen_unique_hypercharge_reproduced (q : Fin 5 → ℤ) :
    IsReductiveAnomalyFree smGroup (attachSM q) ↔ IsSMAnomalyFree q := by
  obtain ⟨h3d0, h3d1, h3da, h3t0, h3t1, h3ta, h3c0, h3c1, h3ca⟩ := su3_hw_vals
  obtain ⟨h2d0, h2d1, h2t0, h2t1, h2c0, h2c1, h2w0, h2w1⟩ := su2_hw_vals
  have hpow : ∀ x : ℚ, x * x * x = x ^ 3 := fun x => by ring
  constructor
  · rintro ⟨_, hMix, hGrav, hU1, _⟩
    have h0 := hMix 0 0; have h1 := hMix 1 0; have hg := hGrav 0; have hc := hU1 0 0 0
    simp [mixedNonAbelianU1Sum, gravU1Sum, u1CubicSum, attachSM, attachCharges, otherDim,
      multipletDim, List.finRange_succ, h3d0, h3d1, h3da, h3t0, h3t1, h3ta, h2d0, h2d1, h2t0, h2t1] at h0 h1 hg hc
    exact ⟨by exact_mod_cast (show (2 * (q 0 : ℚ) + q 1 + q 2 : ℚ) = 0 by linarith),
      by exact_mod_cast (show (3 * (q 0 : ℚ) + q 3 : ℚ) = 0 by linarith),
      by exact_mod_cast (show (6 * (q 0 : ℚ) + 3 * q 1 + 3 * q 2 + 2 * q 3 + q 4 : ℚ) = 0 by linarith),
      by exact_mod_cast (show (6 * (q 0 : ℚ) ^ 3 + 3 * (q 1 : ℚ) ^ 3 + 3 * (q 2 : ℚ) ^ 3 +
          2 * (q 3 : ℚ) ^ 3 + (q 4 : ℚ) ^ 3 : ℚ) = 0 by linarith [hpow (q 0), hpow (q 1), hpow (q 2), hpow (q 3), hpow (q 4)])⟩
  · rintro ⟨hCol, hWeak, hGrav, hCub⟩
    have hColQ : (2 * (q 0 : ℚ) + q 1 + q 2 : ℚ) = 0 := by exact_mod_cast hCol
    have hWeakQ : (3 * (q 0 : ℚ) + q 3 : ℚ) = 0 := by exact_mod_cast hWeak
    have hGravQ : (6 * (q 0 : ℚ) + 3 * q 1 + 3 * q 2 + 2 * q 3 + q 4 : ℚ) = 0 := by exact_mod_cast hGrav
    have hCubQ : (6 * (q 0 : ℚ) ^ 3 + 3 * (q 1 : ℚ) ^ 3 + 3 * (q 2 : ℚ) ^ 3 +
        2 * (q 3 : ℚ) ^ 3 + (q 4 : ℚ) ^ 3 : ℚ) = 0 := by exact_mod_cast hCub
    refine ⟨fun i => ?_, fun i a => ?_, fun a => ?_, fun a b c => ?_, fun i hW => ?_⟩
    · fin_cases i <;> simp [nonAbelianCubicSum, attachSM, attachCharges, otherDim, List.finRange_succ,
        h3d0, h3d1, h3da, h3c0, h3c1, h3ca, h2d0, h2d1, h2c0, h2c1]; ring
    · fin_cases i <;> fin_cases a <;> simp [mixedNonAbelianU1Sum, attachSM, attachCharges, otherDim,
        List.finRange_succ, h3d0, h3d1, h3da, h3t0, h3t1, h3ta, h2d0, h2d1, h2t0, h2t1] <;> linarith
    · fin_cases a; simp [gravU1Sum, attachSM, attachCharges, multipletDim, List.finRange_succ, h3d0, h3d1, h3da, h2d0, h2d1]; linarith
    · fin_cases a; fin_cases b; fin_cases c
      simp [u1CubicSum, attachSM, attachCharges, multipletDim, List.finRange_succ, h3d0, h3d1, h3da, h2d0, h2d1, hpow]; linarith
    · fin_cases i
      · simp [SimpleFactor.hasWittenAnomaly] at hW
      · simp [wittenGlobalCount, attachSM, attachCharges, otherDim, List.finRange_succ, h3d0, h3d1, h2w0, h2w1]; norm_num; rfl

theorem sm1Gen_isReductiveAnomalyFree : IsReductiveAnomalyFree smGroup (attachSM smHypercharge) :=
  (sm1Gen_unique_hypercharge_reproduced smHypercharge).mpr ((isSMAnomalyFree_iff smHypercharge).mpr (Or.inr (Or.inl ⟨1, by simp⟩)))

theorem sm1Gen_witten_parity_fails_without_leptons (q : Fin 4 → ℤ) :
    let noL : NonAbelianMatter smGroup :=
      [![hwSUFund, hwSUFund], ![hwSUAntifund 3, hwTrivial], ![hwSUAntifund 3, hwTrivial], ![hwTrivial, hwTrivial]]
    ¬ wittenGlobalFree smGroup (attachCharges noL fun i _ => q i) ∧ ¬ IsReductiveAnomalyFree smGroup (attachCharges noL fun i _ => q i) := by
  intro noL; obtain ⟨_, h3d1, _, _, _, _, _, _, _⟩ := su3_hw_vals; obtain ⟨_, _, _, _, _, _, h2w0, h2w1⟩ := su2_hw_vals
  have hfail : ¬ wittenGlobalFree smGroup (attachCharges noL fun i _ => q i) := fun hW => by
    have h1 := hW 1 rfl
    simp [wittenGlobalCount, attachCharges, noL, otherDim, List.finRange_succ, h3d1, h2w0, h2w1, isEvenInt] at h1
  exact ⟨hfail, fun h => hfail h.2.2.2.2⟩

abbrev lrsmGroup : ReductiveGroup := ⟨[.su 3, .su 2, .su 2], 1⟩
abbrev lrsmMatter : NonAbelianMatter lrsmGroup :=
  [![hwSUFund, hwSUFund, hwTrivial], ![hwSUAntifund 3, hwTrivial, hwSUFund],
   ![hwTrivial, hwSUFund, hwTrivial], ![hwTrivial, hwTrivial, hwSUFund]]
def attachLRSM (q : Fin 4 → ℤ) : List (ChiralMultiplet lrsmGroup) := attachCharges lrsmMatter fun i _ => q i
def lrsmBMinusL : Fin 4 → ℤ := ![1, -1, -3, 3]

theorem lrsm_bMinusL_uniquely_forced (q : Fin 4 → ℤ) :
    IsReductiveAnomalyFree lrsmGroup (attachLRSM q) ↔ q 0 + q 1 = 0 ∧ q 2 + q 3 = 0 ∧ q 2 = -3 * q 0 := by
  obtain ⟨h3d0, h3d1, h3da, h3t0, h3t1, h3ta, h3c0, h3c1, h3ca⟩ := su3_hw_vals
  obtain ⟨h2d0, h2d1, h2t0, h2t1, h2c0, h2c1, h2w0, h2w1⟩ := su2_hw_vals
  constructor
  · rintro ⟨_, hMix, _, _, _⟩
    have h0 := hMix 0 0; have h1 := hMix 1 0; have h2 := hMix 2 0
    simp [mixedNonAbelianU1Sum, attachLRSM, attachCharges, otherDim, List.finRange_succ,
      h3d0, h3d1, h3da, h3t0, h3t1, h3ta, h2d0, h2d1, h2t0, h2t1] at h0 h1 h2
    exact ⟨by exact_mod_cast (show ((q 0 : ℚ) + q 1 : ℚ) = 0 by linarith),
      by exact_mod_cast (show ((q 2 : ℚ) + q 3 : ℚ) = 0 by linarith),
      by exact_mod_cast (show (q 2 : ℚ) = -3 * (q 0 : ℚ) by linarith)⟩
  · rintro ⟨hQ, hL, hQL⟩
    have hQQ : (q 0 : ℚ) + q 1 = 0 := by exact_mod_cast hQ
    have hLQ : (q 2 : ℚ) + q 3 = 0 := by exact_mod_cast hL
    have hQLQ : (q 2 : ℚ) = -3 * (q 0 : ℚ) := by exact_mod_cast hQL
    refine ⟨fun i => ?_, fun i a => ?_, fun a => ?_, fun a b c => ?_, fun i hW => ?_⟩
    · fin_cases i <;> simp [nonAbelianCubicSum, attachLRSM, attachCharges, otherDim, List.finRange_succ,
        h3d0, h3d1, h3da, h3c0, h3c1, h3ca, h2d0, h2d1, h2c0, h2c1]
    · fin_cases i <;> fin_cases a <;> simp [mixedNonAbelianU1Sum, attachLRSM, attachCharges, otherDim,
        List.finRange_succ, h3d0, h3d1, h3da, h3t0, h3t1, h3ta, h2d0, h2d1, h2t0, h2t1] <;> linarith
    · fin_cases a; simp [gravU1Sum, attachLRSM, attachCharges, multipletDim, List.finRange_succ, h3d0, h3d1, h3da, h2d0, h2d1]; linarith
    · fin_cases a; fin_cases b; fin_cases c
      simp [u1CubicSum, attachLRSM, attachCharges, multipletDim, List.finRange_succ, h3d0, h3d1, h3da, h2d0, h2d1]
      rw [show (q 1 : ℚ) = -(q 0 : ℚ) by linarith, show (q 3 : ℚ) = -(q 2 : ℚ) by linarith]; ring
    · fin_cases i
      · simp [SimpleFactor.hasWittenAnomaly] at hW
      · simp [wittenGlobalCount, attachLRSM, attachCharges, otherDim, List.finRange_succ, h3d0, h3d1, h2d0, h2w0, h2w1]; norm_num; rfl
      · simp [wittenGlobalCount, attachLRSM, attachCharges, otherDim, List.finRange_succ, h3d0, h3da, h2d0, h2w0, h2w1]; norm_num; rfl

theorem lrsm_bMinusL_mem_enumerator : (fun i _ => lrsmBMinusL i) ∈ enumerateU1Assignments lrsmGroup lrsmMatter 3 := by
  rw [mem_enumerateU1Assignments_iff]
  exact ⟨fun i a => by fin_cases i <;> fin_cases a <;> decide, (lrsm_bMinusL_uniquely_forced lrsmBMinusL).mpr (by decide)⟩

abbrev patiSalamGroup : ReductiveGroup := ⟨[.su 4, .su 2, .su 2], 0⟩
def patiSalamSpec : List (ChiralMultiplet patiSalamGroup) :=
  [⟨![hwSUFund, hwSUFund, hwTrivial], Fin.elim0⟩, ⟨![hwSUAntifund 4, hwTrivial, hwSUFund], Fin.elim0⟩]
abbrev su5Group : ReductiveGroup := ⟨[.su 5], 0⟩
def su5Spec : List (ChiralMultiplet su5Group) := [⟨![hwSUAntifund 5], Fin.elim0⟩, ⟨![hwSUAntisym2], Fin.elim0⟩]
abbrev so10Group : ReductiveGroup := ⟨[.so 10], 0⟩
def so10Spec : List (ChiralMultiplet so10Group) := [⟨![hwSO10Spinor], Fin.elim0⟩]
abbrev e6Group : ReductiveGroup := ⟨[.e6], 0⟩
def e6Spec : List (ChiralMultiplet e6Group) := [⟨![hwE6_27], Fin.elim0⟩]

theorem patiSalam_su5_so10_e6_all_anomaly_free :
    IsReductiveAnomalyFree patiSalamGroup patiSalamSpec ∧ IsReductiveAnomalyFree su5Group su5Spec ∧
    IsReductiveAnomalyFree so10Group so10Spec ∧ IsReductiveAnomalyFree e6Group e6Spec := by
  refine ⟨by decide +kernel, ?_,
    isReductiveAnomalyFree_single_safe (fun _ _ h => by cases h) rfl _,
    isReductiveAnomalyFree_single_safe (fun _ _ h => by cases h) rfl _⟩
  have h5 := su_standard_invariants (n := 5) (by omega)
  refine ⟨fun i => ?_, fun _ a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun i h => by fin_cases i; simp [SimpleFactor.hasWittenAnomaly] at h⟩
  fin_cases i; simp [nonAbelianCubicSum, su5Spec, otherDim, List.finRange_succ, h5.2.2.1.2.2, h5.2.2.2.2.1.2.2]; norm_num

abbrev u1SqGroup : ReductiveGroup := ⟨[], 2⟩
def u1SqMixedWitness : List (ChiralMultiplet u1SqGroup) :=
  [⟨Fin.elim0, ![1, 1]⟩, ⟨Fin.elim0, ![-1, 0]⟩, ⟨Fin.elim0, ![0, -1]⟩]

theorem u1Sq_mixed_cubic_obstruction_witness :
    gravU1Free u1SqGroup u1SqMixedWitness ∧ u1CubicSum u1SqGroup u1SqMixedWitness 0 0 0 = 0 ∧
    u1CubicSum u1SqGroup u1SqMixedWitness 1 1 1 = 0 ∧ u1CubicSum u1SqGroup u1SqMixedWitness 0 0 1 ≠ 0 ∧
    ¬ IsReductiveAnomalyFree u1SqGroup u1SqMixedWitness :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end EverythingIsALie.Gauge.CertifiedReductive
