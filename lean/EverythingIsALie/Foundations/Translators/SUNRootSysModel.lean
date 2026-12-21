/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Foundations.Translators.CertifiedTrilinearSingletRefinement
import EverythingIsALie.Lie.Anomalies.UniversalAnomalySoundnessMaster

/-!
# All-Rank `SU(N)` Root-System Model and Concrete Positive-Root Certification

Binds the executable `A_{N-1}` root datum (`rsSUN N`) and positive-root engine to Mathlib's
`SpecialLinear.sl (Fin N) ℂ` (`N ≥ 2`) with diagonal Cartan subalgebra `slNCartanLie N` and
upper-triangular base `slNPosBase N hN`:

1. **Algorithmic `A_{N-1}` Root Datum (`rsSUN`) and Canonical Positive Roots
   (`slNCanonicalPosRoots`)**: matches `rsSU2`, `rsSU3`, `rsSU4`, `rsSU5` by `rfl`.
2. **All-Rank Concrete `RootSysModel` (`slNRootSysModel N hN`)**: exact Cartan matrix pairing
   and constant Killing norm `killingDualForm (slNCartanLie N) α_i α_i = (N : ℂ)⁻¹` for every
   `N ≥ 2`, plus exact Dynkin-to-partition weight equality `wtOfDynkin_eq_slNWeightOfPartition`.
3. **All-Rank & Generator-Matched `CertifiedPosRoots`**: proves `slNCanonicalCertifiedPosRoots`
   uniformly for all `N ≥ 2` and transports it to `generatePosRoots rsSU2`, `rsSU3`, `rsSU4`,
   `rsSU5` (`su2CertifiedPosRoots`, `su3CertifiedPosRoots`, `su4CertifiedPosRoots`,
   `su5CertifiedPosRoots`).
4. **Concrete Non-Vacuity on `sl(3, ℂ)`, `sl(4, ℂ)`, `sl(5, ℂ)`**: instantiates
   `certifiedTrilinearSingletMult_eq_true_mult` on actual Mathlib `SimpleHighestWeight` modules.
-/

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

/-! ### 1. Algorithmic `A_{N-1}` Root Datum and Canonical Positive Roots -/

/-- Algorithmic `A_{N-1}` root datum for `SU(N)` (`N ≥ 2`). -/
def rsSUN (N : ℕ) : RootSys where
  rank := N - 1
  cartan := (List.range (N - 1)).map fun i =>
    (List.range (N - 1)).map fun j =>
      if i == j then (2 : Int) else if i + 1 == j || j + 1 == i then -1 else 0
  symm := List.replicate (N - 1) (1 : Int)

/-- `rsSUN` agrees definitionally with `rsSU2`, `rsSU3`, `rsSU4`, and `rsSU5`. -/
theorem rsSUN_eq_concrete :
    rsSUN 2 = rsSU2 ∧ rsSUN 3 = rsSU3 ∧ rsSUN 4 = rsSU4 ∧ rsSUN 5 = rsSU5 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Canonical `A_{N-1}` positive root `α_{i,j} = e_i - e_j` (`0 ≤ i < j < N`). -/
def slNPosRootOfPair (N i j : ℕ) : PosRoot where
  coords := (List.range (N - 1)).map fun k => if i ≤ k && k < j then 1 else 0
  dynkin := (List.range (N - 1)).map fun k =>
    (if k == i then (1 : Int) else 0) + (if k + 1 == j then 1 else 0) -
    (if k + 1 == i then 1 else 0) - (if k == j then 1 else 0)
  scaled := (List.range (N - 1)).map fun k => if i ≤ k && k < j then (1 : Int) else 0
  normSq := 2

def slNPosPairs (N : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun i => ((List.range N).filter (i < ·)).map fun j => (i, j)
/-- Canonical list of all `N(N-1)/2` positive roots of `A_{N-1}` (`sl_N(ℂ)`). -/
def slNCanonicalPosRoots (N : ℕ) : List PosRoot := (slNPosPairs N).map fun p => slNPosRootOfPair N p.1 p.2
def posRootBEq (a b : PosRoot) : Bool :=
  a.coords == b.coords && a.dynkin == b.dynkin && a.scaled == b.scaled && a.normSq == b.normSq
def posRootsNodupB : List PosRoot → Bool
  | [] => true
  | x :: xs => !(xs.any (posRootBEq x)) && posRootsNodupB xs
def posRootsMatchB (l₁ l₂ : List PosRoot) : Bool :=
  posRootsNodupB l₂ && l₂.all (fun a => l₁.any (posRootBEq a)) && l₁.all (fun a => l₂.any (posRootBEq a))

private lemma posRootBEq_iff (a b : PosRoot) : posRootBEq a b = true ↔ a = b := by cases a; cases b; simp [posRootBEq, and_assoc]
private lemma posRootsNodupB_sound : ∀ {l : List PosRoot}, posRootsNodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [posRootsNodupB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 x hx ((posRootBEq_iff x x).mpr rfl), posRootsNodupB_sound h.2⟩
private lemma posRootsMatchB_spec {l₁ l₂ : List PosRoot} (h : posRootsMatchB l₁ l₂ = true) :
    l₂.Nodup ∧ ∀ a : PosRoot, a ∈ l₂ ↔ a ∈ l₁ := by
  simp only [posRootsMatchB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, posRootBEq_iff] at h
  exact ⟨posRootsNodupB_sound h.1.1, fun a =>
    ⟨fun ha => let ⟨_, hb, heq⟩ := h.1.2 a ha; heq ▸ hb, fun ha => let ⟨_, hb, heq⟩ := h.2 a ha; heq ▸ hb⟩⟩
private lemma rsSUN_row_len (N : ℕ) (i : Fin (N - 1)) : (getRow (rsSUN N).cartan i.1).length = N - 1 := by simp [getRow, rsSUN, i.2]

private lemma rsSUN_getInt_cartan (N : ℕ) (i j : Fin (N - 1)) :
    getInt (getRow (rsSUN N).cartan i.1) j.1 =
      if i.1 = j.1 then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := by
  simp only [getInt, getRow, rsSUN, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.2, List.getElem?_range j.2, Option.map_some, Option.getD_some]
  by_cases h1 : i.1 = j.1
  · simp [h1]
  · by_cases h2 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · rcases h2 with h2 | h2 <;> simp [h1, h2]
    · push Not at h2; simp [h1, h2.1, h2.2]

private lemma mem_slNPosPairs_iff (N : ℕ) (p : ℕ × ℕ) : p ∈ slNPosPairs N ↔ p.1 < p.2 ∧ p.2 < N := by
  rcases p with ⟨i, j⟩
  simp only [slNPosPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, _, ⟨hjN, hij⟩, h1, h2⟩ => h1 ▸ h2 ▸ ⟨hij, hjN⟩,
    fun ⟨hij, hjN⟩ => ⟨i, by omega, j, ⟨hjN, hij⟩, rfl, rfl⟩⟩

private lemma slNPosPairs_nodup (N : ℕ) : (slNPosPairs N).Nodup := by
  unfold slNPosPairs; rw [List.nodup_flatMap]
  refine ⟨fun _ _ => (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2,
    List.nodup_range.imp fun {a b} hab => List.disjoint_left.mpr fun _ h₁ h₂ => ?_⟩
  rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩; rcases List.mem_map.mp h₂ with ⟨_, _, hEq⟩
  exact hab (Prod.mk.inj hEq).1.symm

private lemma slNPosRootOfPair_inj {N : ℕ} {p₁ p₂ : ℕ × ℕ}
    (h₁ : p₁.1 < p₁.2 ∧ p₁.2 < N) (h₂ : p₂.1 < p₂.2 ∧ p₂.2 < N)
    (heq : slNPosRootOfPair N p₁.1 p₁.2 = slNPosRootOfPair N p₂.1 p₂.2) : p₁ = p₂ := by
  have hcoords : ∀ k < N - 1, (p₁.1 ≤ k ∧ k < p₁.2) ↔ (p₂.1 ≤ k ∧ k < p₂.2) := fun k hk => by
    have hc := congrArg (fun r : PosRoot => r.coords[k]?) heq
    have hget (a b : ℕ) : (slNPosRootOfPair N a b).coords[k]? =
        some (if a ≤ k && k < b then 1 else 0) := by simp [slNPosRootOfPair, hk]
    rw [hget, hget] at hc; simp only [Option.some.injEq] at hc
    by_cases hL : p₁.1 ≤ k ∧ k < p₁.2 <;> by_cases hR : p₂.1 ≤ k ∧ k < p₂.2
    · exact ⟨fun _ => hR, fun _ => hL⟩
    · simp [hL.1, hL.2] at hc; exact absurd hc hR
    · simp [hR.1, hR.2] at hc; exact absurd hc hL
    · exact ⟨fun h => absurd h hL, fun h => absurd h hR⟩
  have hi1 : p₂.1 ≤ p₁.1 := ((hcoords p₁.1 (by omega)).mp ⟨le_rfl, h₁.1⟩).1
  have hi2 : p₁.1 ≤ p₂.1 := ((hcoords p₂.1 (by omega)).mpr ⟨le_rfl, h₂.1⟩).1
  have hj1 : p₁.2 - 1 < p₂.2 := ((hcoords (p₁.2 - 1) (by omega)).mp ⟨by omega, by omega⟩).2
  have hj2 : p₂.2 - 1 < p₁.2 := ((hcoords (p₂.2 - 1) (by omega)).mpr ⟨by omega, by omega⟩).2
  exact Prod.ext (by omega) (by omega)

private lemma slNCanonicalPosRoots_nodup (N : ℕ) : (slNCanonicalPosRoots N).Nodup :=
  List.Nodup.map_on (fun _ hp₁ _ hp₂ heq =>
    slNPosRootOfPair_inj ((mem_slNPosPairs_iff N _).mp hp₁) ((mem_slNPosPairs_iff N _).mp hp₂) heq)
    (slNPosPairs_nodup N)

private lemma slNPosRootOfPair_normSq {N i j : ℕ} (hij : i < j) (hjN : j < N) :
    dotInt (slNPosRootOfPair N i j).dynkin (slNPosRootOfPair N i j).scaled = 2 := by
  rw [dotInt_eq_sum (by simp [slNPosRootOfPair] : (slNPosRootOfPair N i j).dynkin.length = N - 1)
    (by simp [slNPosRootOfPair] : (slNPosRootOfPair N i j).scaled.length = N - 1)]
  have hterm : ∀ k : Fin (N - 1),
      getInt (slNPosRootOfPair N i j).dynkin k.1 * getInt (slNPosRootOfPair N i j).scaled k.1 =
        (if k.1 = i then (1 : Int) else 0) + (if k.1 + 1 = j then (1 : Int) else 0) := fun k => by
    simp only [getInt, slNPosRootOfPair, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range k.2, Option.map_some, Option.getD_some]
    by_cases hrange : i ≤ k.1 ∧ k.1 < j
    · simp only [decide_eq_true hrange.1, decide_eq_true hrange.2, Bool.and_self, ↓reduceIte,
        mul_one, beq_iff_eq]
      rw [if_neg (by omega : k.1 + 1 ≠ i), if_neg (by omega : k.1 ≠ j)]; ring
    · have hbf : (decide (i ≤ k.1) && decide (k.1 < j)) = false := by
        rw [Bool.and_eq_false_iff]; simpa [decide_eq_false_iff_not] using not_and_or.mp hrange
      rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
      rw [if_neg (fun h => hrange ⟨by omega, by omega⟩), if_neg (fun h => hrange ⟨by omega, by omega⟩)]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : ∑ k : Fin (N - 1), (if k.1 = i then (1 : Int) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨i, by omega⟩ (fun _ _ hk => if_neg (fun h => hk (Fin.ext h))) (by simp), if_pos rfl]
  have hs2 : ∑ k : Fin (N - 1), (if k.1 + 1 = j then (1 : Int) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨j - 1, by omega⟩
      (fun _ _ hk => if_neg (fun h => hk (Fin.ext (by dsimp only; omega)))) (by simp), if_pos (by dsimp only; omega)]
  rw [hs1, hs2]; rfl

/-! ### 2. All-Rank `sl_N(ℂ)` Concrete `RootSysModel` -/

section SLNModel
noncomputable section

open scoped Matrix BigOperators TensorProduct
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.VermaModuleExistence
open EverythingIsALie.Lie.WeylDimension (posRoots mem_posRoots)
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
open EverythingIsALie.Lie.CartanWeylExistence EverythingIsALie.Lie.BrauerKlimykTensorFormula
open EverythingIsALie.Lie.SUNRepBridge EverythingIsALie.Lie.UniversalSUNCubicAnomalyBridge
open EverythingIsALie.Lie.UniversalAnomalySoundnessMaster

attribute [local instance 100] LieRing.ofAssociativeRing
local instance slNRoot_decEq' (N : ℕ) : DecidableEq (slNCartanLie N).root := Classical.decEq _

private lemma mem_slNPosBase_support (N : ℕ) (hN : 2 ≤ N) (k : Fin (N - 1)) :
    slNSimpleRoot N hN k ∈ (slNPosBase N hN).support :=
  Finset.mem_image_of_mem (slNSimpleRoot N hN) (Finset.mem_univ k)

private lemma exists_of_mem_slNPosBase_support (N : ℕ) (hN : 2 ≤ N)
    {α : (slNCartanLie N).root} (hα : α ∈ (slNPosBase N hN).support) :
    ∃ k : Fin (N - 1), slNSimpleRoot N hN k = α := by
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hα; exact ⟨k, hk⟩

private lemma slN_root_apply_coroot {N : ℕ} {a b c d : Fin N} (hab : a ≠ b) (hcd : c ≠ d) :
    (IsKilling.rootSystem (slNCartanLie N)).coroot' (slNRoot N c d hcd)
        ((IsKilling.rootSystem (slNCartanLie N)).root (slNRoot N a b hab)) =
      ((if a = c then (1 : ℂ) else 0) - (if a = d then 1 else 0)) -
      ((if b = c then 1 else 0) - (if b = d then 1 else 0)) := by
  change (slNRootFun N a b) (IsKilling.coroot (slNRoot N c d hcd).1) = _
  rw [slNRoot_coroot hcd]
  change (slNHij N c d).1.val a a - (slNHij N c d).1.val b b = _
  rw [slNHij_val_diag, slNHij_val_diag]

private lemma slNSimpleRoot_cartan_pairing (N : ℕ) (hN : 2 ≤ N) (i j : Fin (N - 1)) :
    (getInt (getRow (rsSUN N).cartan i.1) j.1 : ℂ) =
      (IsKilling.rootSystem (slNCartanLie N)).coroot' (slNSimpleRoot N hN j)
        ((IsKilling.rootSystem (slNCartanLie N)).root (slNSimpleRoot N hN i)) := by
  rw [rsSUN_getInt_cartan, slNSimpleRoot, slNSimpleRoot, slN_root_apply_coroot]
  simp only [Fin.mk.injEq]
  by_cases h1 : i.1 = j.1
  · rw [if_pos h1, if_pos h1, if_neg (by omega : i.1 ≠ j.1 + 1),
      if_neg (by omega : i.1 + 1 ≠ j.1), if_pos (by omega : i.1 + 1 = j.1 + 1)]; norm_num
  · by_cases h2 : i.1 + 1 = j.1
    · rw [if_neg h1, if_pos (Or.inl h2), if_neg h1, if_neg (by omega : i.1 ≠ j.1 + 1),
        if_pos h2, if_neg (by omega : i.1 + 1 ≠ j.1 + 1)]; norm_num
    · by_cases h3 : j.1 + 1 = i.1
      · rw [if_neg h1, if_pos (Or.inr h3), if_neg h1, if_pos h3.symm,
          if_neg (by omega : i.1 + 1 ≠ j.1), if_neg (by omega : i.1 + 1 ≠ j.1 + 1)]; norm_num
      · rw [if_neg h1, if_neg (by tauto), if_neg h1, if_neg (fun h => h3 h.symm),
          if_neg h2, if_neg (by omega : i.1 + 1 ≠ j.1 + 1)]; norm_num

private lemma slNSimpleRoot_inj {N : ℕ} (hN : 2 ≤ N) : Function.Injective (slNSimpleRoot N hN) := by
  intro i j hij; by_contra hne
  have h1 := slNSimpleRoot_cartan_pairing N hN i i
  have h2 := slNSimpleRoot_cartan_pairing N hN j i
  rw [← hij] at h2
  have hInt : getInt (getRow (rsSUN N).cartan i.1) i.1 =
      getInt (getRow (rsSUN N).cartan j.1) i.1 := Int.cast_injective (h1.trans h2.symm)
  rw [rsSUN_getInt_cartan, rsSUN_getInt_cartan, if_pos rfl,
    if_neg (fun h => hne (Fin.ext h.symm))] at hInt
  by_cases hadj : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 <;> simp [hadj] at hInt

private lemma slN_cartan_traceForm {N : ℕ} (hN : 2 ≤ N) (h₁ h₂ : slNCartanLie N) :
    traceForm ℂ (slNCartanLie N) (SL N) h₁ h₂ =
      2 * (N : ℂ) * ∑ i : Fin N, h₁.1.val i i * h₂.1.val i i := by
  change killingForm ℂ (SL N) h₁.1 h₂.1 = _
  rw [slN_killingForm_eq hN, Matrix.trace]; congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single i
      (fun _ _ hki => by rw [h₁.2 i _ (Ne.symm hki), zero_mul]) (by simp)]

private lemma slN_simpleRoot_killingDualForm (N : ℕ) (hN : 2 ≤ N) (i : Fin (N - 1)) :
    killingDualForm (slNCartanLie N)
      ((IsKilling.rootSystem (slNCartanLie N)).root (slNSimpleRoot N hN i))
      ((IsKilling.rootSystem (slNCartanLie N)).root (slNSimpleRoot N hN i)) = (N : ℂ)⁻¹ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2N : (2 * (N : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hN0
  let H₀ : slNCartanLie N := (2 * (N : ℂ))⁻¹ • slNSimpleCoroot N hN i
  have hEq : IsKilling.cartanEquivDual (slNCartanLie N) H₀ =
      (IsKilling.rootSystem (slNCartanLie N)).root (slNSimpleRoot N hN i) := by
    ext h
    change traceForm ℂ (slNCartanLie N) (SL N) H₀ h =
      h.1.val ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ - h.1.val ⟨i.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩
    rw [slN_cartan_traceForm hN]
    have hdiag : ∀ k : Fin N, H₀.1.val k k = (2 * (N : ℂ))⁻¹ *
        ((if k = ⟨i.1, by omega⟩ then (1 : ℂ) else 0) - (if k = ⟨i.1 + 1, by omega⟩ then 1 else 0)) := fun k => by
      change ((2 * (N : ℂ))⁻¹ • (slNSimpleCoroot N hN i).1.val) k k = _
      rw [Matrix.smul_apply, smul_eq_mul, slNSimpleCoroot, slNHij_val_diag]
    simp_rw [hdiag, mul_assoc, ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ h2N, one_mul,
      sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    simp [Finset.sum_ite_eq']
  rw [killingDualForm_apply, show (IsKilling.cartanEquivDual (slNCartanLie N)).symm
      ((IsKilling.rootSystem (slNCartanLie N)).root (slNSimpleRoot N hN i)) = H₀ by
        rw [← hEq, LinearEquiv.symm_apply_apply]]
  change (slNRootFun N ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) H₀ = (N : ℂ)⁻¹
  rw [map_smul, smul_eq_mul]
  change (2 * (N : ℂ))⁻¹ * ((slNHij N ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩).1.val ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ -
    (slNHij N ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩).1.val ⟨i.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩) = (N : ℂ)⁻¹
  rw [slNHij_val_diag, slNHij_val_diag]
  simp only [Fin.mk.injEq, show ¬ i.1 = i.1 + 1 by omega, show ¬ i.1 + 1 = i.1 by omega,
    ↓reduceIte, sub_zero, zero_sub, sub_neg_eq_add]
  field_simp [hN0]; ring

private def slNIdxEquiv (N : ℕ) (hN : 2 ≤ N) : Fin (rsSUN N).rank ≃ (slNPosBase N hN).support :=
  Equiv.ofBijective
    (fun k : Fin (rsSUN N).rank => ⟨slNSimpleRoot N hN k, mem_slNPosBase_support N hN k⟩)
    ⟨fun _ _ h => slNSimpleRoot_inj hN (congrArg Subtype.val h),
     fun ⟨_, hα⟩ => let ⟨k, hk⟩ := exists_of_mem_slNPosBase_support N hN hα; ⟨k, Subtype.ext hk⟩⟩

private lemma slNIdxEquiv_val (N : ℕ) (hN : 2 ≤ N) (k : Fin (rsSUN N).rank) :
    (slNIdxEquiv N hN k).1 = slNSimpleRoot N hN k := rfl

/-- **All-Rank `SU(N)` Concrete `RootSysModel` (`N ≥ 2`):** binds `rsSUN N` to Mathlib's
`SpecialLinear.sl (Fin N) ℂ` with Cartan subalgebra `slNCartanLie N` and standard base
`slNPosBase N hN`. -/
def slNRootSysModel (N : ℕ) (hN : 2 ≤ N) : RootSysModel (slNPosBase N hN) (rsSUN N) where
  idxEquiv := slNIdxEquiv N hN
  cartan_len := by simp [rsSUN]
  row_len := rsSUN_row_len N
  symm_len := by simp [rsSUN]
  cartan_eq := fun i j => by rw [slNIdxEquiv_val, slNIdxEquiv_val]; exact slNSimpleRoot_cartan_pairing N hN i j
  symm_pos := fun i => by
    change 0 < getInt (List.replicate (N - 1) 1) i.1
    rw [getInt_replicate (show i.1 < N - 1 from i.2)]; omega
  symm_killing := ⟨(N : ℂ)⁻¹, inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)), fun i => by
    have h1 : getInt (rsSUN N).symm i.1 = 1 := getInt_replicate (show i.1 < N - 1 from i.2)
    rw [h1, Int.cast_one, one_mul, slNIdxEquiv_val]
    exact (slN_simpleRoot_killingDualForm N hN i).symm⟩

/-- Exact equality between `wtOfDynkin (slNRootSysModel N hN) d` and `slNWeightOfPartition N p`
whenever `d` records the successive partition differences `p_k - p_{k+1}`. -/
theorem wtOfDynkin_eq_slNWeightOfPartition {N : ℕ} (hN : 2 ≤ N) (p : Fin N → ℕ) (d : Wt)
    (hd : ∀ k : Fin (N - 1), (getInt d k.1 : ℂ) = (p ⟨k.1, by omega⟩ : ℂ) - (p ⟨k.1 + 1, by omega⟩ : ℂ)) :
    wtOfDynkin (slNRootSysModel N hN) d = slNWeightOfPartition N p := by
  refine dual_ext_coroot' (slNRootSysModel N hN) fun k => ?_
  rw [wtOfDynkin_coroot', hd k]
  change _ = (slNWeightOfPartition N p) (IsKilling.coroot ((slNIdxEquiv N hN k).1).1)
  rw [slNIdxEquiv_val]; unfold slNSimpleRoot; rw [slNRoot_coroot]
  exact (slNWeightOfPartition_simpleCoroot hN p k).symm

/-! ### 3. All-Rank `CertifiedPosRoots` and Concrete `SU(2)`, `SU(3)`, `SU(4)`, `SU(5)` Instances -/

private lemma slN_sum_val {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SL N) : (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical induction s using Finset.induction with | empty => rfl | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg ((f a).val + ·) ih
private lemma slNRoot_inj_pair {N : ℕ} {i₁ j₁ i₂ j₂ : Fin N} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂)
    (heq : slNRoot N i₁ j₁ h₁ = slNRoot N i₂ j₂ h₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h1 : 1 ≤ N := Nat.pos_of_ne_zero (Nat.ne_zero_of_lt i₁.isLt)
  have hfn (a : Fin N) : (slNRootFun N i₁ j₁) ⟨slNP h1 a a, slNP_diag_mem_cartan h1 a⟩ =
      (slNRootFun N i₂ j₂) ⟨slNP h1 a a, slNP_diag_mem_cartan h1 a⟩ :=
    congrFun (congrArg (fun r : (slNCartanLie N).root => (r.1 : slNCartanLie N → ℂ)) heq) _
  have hev (x y a : Fin N) : (slNRootFun N x y) ⟨slNP h1 a a, slNP_diag_mem_cartan h1 a⟩ =
      (if a = x then (1 : ℂ) else 0) - if a = y then 1 else 0 := by simp [slNRootFun, slNP_val, Matrix.single, eq_comm]
  refine ⟨by have h0 := hfn i₁; rw [hev, hev, if_pos rfl, if_neg h₁, sub_zero] at h0; by_contra hne; rw [if_neg hne] at h0; by_cases h02 : i₁ = j₂ <;> simp [h02] at h0; norm_num at h0,
          by have h0 := hfn j₁; rw [hev, hev, if_neg h₁.symm, if_pos rfl, zero_sub] at h0; by_contra hne; rw [if_neg hne, sub_zero] at h0; by_cases h01 : j₁ = i₂ <;> simp [h01] at h0; norm_num at h0⟩
private lemma slNRoot_exists_pair {N : ℕ} (α : (slNCartanLie N).root) : ∃ (i j : Fin N) (hij : i ≠ j), α = slNRoot N i j hij := by
  by_contra hnot; push Not at hnot
  have hne (i j : Fin N) (hij : i ≠ j) : (⇑(slNRootFun N i j) : slNCartanLie N → ℂ) ≠ (α.1 : slNCartanLie N → ℂ) :=
    fun heq => hnot i j hij (Subtype.ext (by ext h; exact (congrFun heq h).symm))
  have h0ne : (0 : slNCartanLie N → ℂ) ≠ (α.1 : slNCartanLie N → ℂ) := fun heq => LieSubalgebra.isNonZero_coe_root α (by ext h; exact (congrFun heq h).symm)
  set U := ⨆ (χ : slNCartanLie N → ℂ) (_ : χ ≠ (α.1 : slNCartanLie N → ℂ)), LieModule.genWeightSpace (SL N) χ
  have htop : U = ⊤ := by
    rw [eq_top_iff]; intro X _
    have htr : ∑ i : Fin N, X.val i i = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace] using LinearMap.mem_ker.mp X.2
    let D : SL N := ⟨Matrix.diagonal (fun i : Fin N => X.val i i), LinearMap.mem_ker.mpr <| by change Matrix.trace (Matrix.diagonal fun i => X.val i i) = 0; rw [Matrix.trace_diagonal]; exact htr⟩
    let off (i j : Fin N) : SL N := if h : i = j then 0 else X.val i j • SpecialLinear.single i j h (1 : ℂ)
    have hdec : X = D + ∑ i : Fin N, ∑ j : Fin N, off i j := by
      apply Subtype.ext; ext a b
      rw [show (D + ∑ i : Fin N, ∑ j : Fin N, off i j).val a b = Matrix.diagonal (fun i => X.val i i) a b + ∑ i : Fin N, ∑ j : Fin N, (off i j).val a b by
            change D.val a b + (∑ i, ∑ j, off i j).val a b = _; rw [slN_sum_val, Matrix.sum_apply]; simp_rw [slN_sum_val, Matrix.sum_apply]; rfl, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl, Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          by_cases hij : i = j <;> [simp [off, hij]; (simp only [off, dif_neg hij, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; change X.val i j * Matrix.single i j (1 : ℂ) a a = 0; simp [Matrix.single]; intro h1 h2; exact absurd (h1.trans h2.symm) hij)], add_zero]
      · rw [if_neg hab, zero_add,
          Finset.sum_eq_single a (fun i _ hia => Finset.sum_eq_zero fun j _ => by by_cases hij : i = j <;> [simp [off, hij]; (simp only [off, dif_neg hij, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; change X.val i j * Matrix.single i j (1 : ℂ) a b = 0; simp [Matrix.single, hia])]) (by simp),
          Finset.sum_eq_single b (fun j _ hjb => by by_cases haj : a = j <;> [simp [off, haj]; (simp only [off, dif_neg haj, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; change X.val a j * Matrix.single a j (1 : ℂ) a b = 0; simp [Matrix.single, hjb])]) (by simp)]
        simp only [off, dif_neg hab, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; change X.val a b = X.val a b * Matrix.single a b (1 : ℂ) a b; simp [Matrix.single]
    have hD : D ∈ U := LieSubmodule.mem_iSup_of_mem 0 (LieSubmodule.mem_iSup_of_mem h0ne <| (LieModule.mem_genWeightSpace _ _ _).mpr fun h => ⟨1, by
        rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]; simp only [Pi.zero_apply, zero_smul, sub_zero]
        apply Subtype.ext; ext r s; change (h.1.val * Matrix.diagonal (fun i => X.val i i) - Matrix.diagonal (fun i => X.val i i) * h.1.val) r s = 0
        simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]; by_cases hrs : r = s <;> [ (subst hrs; ring); simp [h.2 r s hrs] ]⟩)
    have hE (i j : Fin N) (hij : i ≠ j) : SpecialLinear.single i j hij (1 : ℂ) ∈ LieModule.genWeightSpace (SL N) (⇑(slNRootFun N i j)) :=
      (LieModule.mem_genWeightSpace _ _ _).mpr fun h => ⟨1, by
        rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]; apply Subtype.ext; ext r s
        change (h.1.val * Matrix.single i j (1 : ℂ) - Matrix.single i j (1 : ℂ) * h.1.val) r s - (h.1.val i i - h.1.val j j) * Matrix.single i j (1 : ℂ) r s = 0
        simp only [Matrix.sub_apply, Matrix.mul_apply]; rw [Finset.sum_eq_single r (fun _ _ hkr => by rw [h.2 r _ hkr.symm, zero_mul]) (by simp), Finset.sum_eq_single s (fun _ _ hks => by rw [h.2 _ s hks, mul_zero]) (by simp)]
        by_cases hr : i = r <;> by_cases hs : j = s <;> [ (subst hr; subst hs; simp [Matrix.single]); simp [Matrix.single, hr, hs]; simp [Matrix.single, hr, hs]; simp [Matrix.single, hr, hs] ]⟩
    rw [hdec]; refine U.add_mem hD (Submodule.sum_mem U.toSubmodule fun i _ => Submodule.sum_mem U.toSubmodule fun j _ => ?_)
    by_cases hij : i = j <;> [simp [off, hij]; (simp only [off, dif_neg hij]; exact U.smul_mem _ (LieSubmodule.mem_iSup_of_mem _ (LieSubmodule.mem_iSup_of_mem (hne i j hij) (hE i j hij))))]
  have hdisj := LieModule.iSupIndep_genWeightSpace ℂ (slNCartanLie N) (SL N) (α.1 : slNCartanLie N → ℂ)
  change Disjoint (LieModule.genWeightSpace (SL N) (α.1 : slNCartanLie N → ℂ)) U at hdisj; rw [htop, disjoint_top] at hdisj; exact α.1.2 hdisj

private lemma slN_root_eq_sum_simple {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i < j) :
    (IsKilling.rootSystem (slNCartanLie N)).root (slNRoot N i j (ne_of_lt hij)) =
      ∑ k : Fin (N - 1),
        (((slNPosRootOfPair N i.1 j.1).coords.getD k.1 0 : ℂ)) •
          (IsKilling.rootSystem (slNCartanLie N)).root (slNSimpleRoot N hN k) := by
  ext h; rw [LinearMap.sum_apply]
  let f : ℕ → ℂ := fun m => if hm : m < N then h.1.val ⟨m, hm⟩ ⟨m, hm⟩ else 0
  have hterm : ∀ k : Fin (N - 1),
      (((slNPosRootOfPair N i.1 j.1).coords.getD k.1 0 : ℂ)) *
        (h.1.val ⟨k.1, by omega⟩ ⟨k.1, by omega⟩ - h.1.val ⟨k.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩) =
        if i.1 ≤ k.1 ∧ k.1 < j.1 then f k.1 - f (k.1 + 1) else 0 := fun k => by
    simp only [slNPosRootOfPair, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range k.2, Option.map_some, Option.getD_some]
    by_cases hk : i.1 ≤ k.1 ∧ k.1 < j.1
    · simp [hk.1, hk.2, f, show k.1 < N by omega, show k.1 + 1 < N by omega]
    · have hbf : (decide (i.1 ≤ k.1) && decide (k.1 < j.1)) = false := by
        rw [Bool.and_eq_false_iff]; simpa [decide_eq_false_iff_not] using not_and_or.mp hk
      rw [hbf, if_neg hk]; simp
  change h.1.val i i - h.1.val j j =
    ∑ k : Fin (N - 1), (((slNPosRootOfPair N i.1 j.1).coords.getD k.1 0 : ℂ)) *
      (h.1.val ⟨k.1, by omega⟩ ⟨k.1, by omega⟩ - h.1.val ⟨k.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩)
  simp_rw [hterm, ← Finset.sum_filter]
  have hIco : ∑ k ∈ Finset.univ.filter (fun k : Fin (N - 1) => i.1 ≤ k.1 ∧ k.1 < j.1),
      (f k.1 - f (k.1 + 1)) = ∑ m ∈ Finset.Ico i.1 j.1, (f m - f (m + 1)) :=
    Finset.sum_bij (fun k _ => k.1) (fun _ hk => Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, by have := Finset.mem_Ico.mp hm; have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩) (fun _ _ => rfl)
  rw [hIco]
  have htel : ∀ b, i.1 ≤ b → ∑ m ∈ Finset.Ico i.1 b, (f m - f (m + 1)) = f i.1 - f b := fun b => by
    induction b with
    | zero => intro h; simp [Nat.le_zero.mp h]
    | succ n ih =>
      intro h; rcases eq_or_lt_of_le h with heq | hlt
      · rw [heq]; simp
      · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]; abel
  rw [htel j.1 (Nat.le_of_lt hij)]; simp [f, i.isLt, j.isLt]

private lemma slN_wtOfDynkin_posRoot {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i < j) :
    wtOfDynkin (slNRootSysModel N hN) (slNPosRootOfPair N i.1 j.1).dynkin =
      (IsKilling.rootSystem (slNCartanLie N)).root (slNRoot N i j (ne_of_lt hij)) := by
  refine dual_ext_coroot' (slNRootSysModel N hN) fun k => ?_
  rw [wtOfDynkin_coroot']
  have hk : k.1 < N - 1 := k.2
  simp only [getInt, slNPosRootOfPair, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk, Option.map_some, Option.getD_some]
  change _ = (IsKilling.rootSystem (slNCartanLie N)).coroot' (slNIdxEquiv N hN k).1
    ((IsKilling.rootSystem (slNCartanLie N)).root (slNRoot N i j (ne_of_lt hij)))
  rw [slNIdxEquiv_val]; unfold slNSimpleRoot; rw [slN_root_apply_coroot]
  simp only [Fin.ext_iff, beq_iff_eq, eq_comm (a := i.1), eq_comm (a := j.1)]; push_cast; ring

private def slNPairToCanon (N : ℕ) :
    {p : Fin N × Fin N // p.1 < p.2} ≃ {α // α ∈ slNCanonicalPosRoots N} :=
  Equiv.ofBijective
    (fun p => ⟨slNPosRootOfPair N p.1.1.1 p.1.2.1,
      List.mem_map.mpr ⟨(p.1.1.1, p.1.2.1), (mem_slNPosPairs_iff N _).mpr ⟨p.2, p.1.2.isLt⟩, rfl⟩⟩)
    ⟨fun ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ heq => by
      have hp := slNPosRootOfPair_inj (p₁ := (i₁.1, j₁.1)) (p₂ := (i₂.1, j₂.1))
        ⟨h₁, j₁.isLt⟩ ⟨h₂, j₂.isLt⟩ (by simpa using congrArg Subtype.val heq)
      exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst hp)) (Fin.ext (congrArg Prod.snd hp))),
     fun ⟨_, hα⟩ => by
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hα
      obtain ⟨hlt, hb⟩ := (mem_slNPosPairs_iff N (a, b)).mp hab
      exact ⟨⟨(⟨a, by omega⟩, ⟨b, hb⟩), hlt⟩, rfl⟩⟩

private def slNPairToPosRoot (N : ℕ) (hN : 2 ≤ N) :
    {p : Fin N × Fin N // p.1 < p.2} ≃ {r // r ∈ posRoots (slNPosBase N hN)} :=
  Equiv.ofBijective
    (fun p => ⟨slNRoot N p.1.1 p.1.2 (ne_of_lt p.2), mem_posRoots.mpr ((slNPosBase_isPos_iff hN _).mpr p.2)⟩)
    ⟨fun ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ heq => by
      have hp := slNRoot_inj_pair (ne_of_lt h₁) (ne_of_lt h₂) (congrArg Subtype.val heq)
      exact Subtype.ext (Prod.ext hp.1 hp.2),
     fun ⟨r, hr⟩ => by
      obtain ⟨i, j, hij, rfl⟩ := slNRoot_exists_pair r
      exact ⟨⟨(i, j), (slNPosBase_isPos_iff hN hij).mp (mem_posRoots.mp hr)⟩, rfl⟩⟩

/-- **All-Rank `CertifiedPosRoots` for `sl_N(ℂ)` (`N ≥ 2`):** bijectively certifies
`slNCanonicalPosRoots N` against `WeylDimension.posRoots (slNPosBase N hN)`. -/
def slNCanonicalCertifiedPosRoots (N : ℕ) (hN : 2 ≤ N) :
    CertifiedPosRoots (slNRootSysModel N hN) (slNCanonicalPosRoots N) where
  nodup := slNCanonicalPosRoots_nodup N
  coords_len := fun α hα => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hα; simp [slNPosRootOfPair, rsSUN]
  dynkin_len := fun α hα => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hα; simp [slNPosRootOfPair, rsSUN]
  scaled_len := fun α hα => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hα; simp [slNPosRootOfPair, rsSUN]
  scaled_getInt := fun α hα k => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hα
    have hsymm : getInt (rsSUN N).symm k.1 = 1 := by
      change getInt (List.replicate (N - 1) 1) k.1 = 1; exact getInt_replicate (show k.1 < N - 1 from k.2)
    rw [hsymm, mul_one]
    simp only [getInt, slNPosRootOfPair, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show k.1 < N - 1 from k.2), Option.map_some, Option.getD_some]
    split_ifs <;> rfl
  normSq_eq := fun α hα => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hα
    obtain ⟨hlt, hjN⟩ := (mem_slNPosPairs_iff N p).mp hp
    exact (slNPosRootOfPair_normSq hlt hjN).symm
  rootEquiv := (slNPairToCanon N).symm.trans (slNPairToPosRoot N hN)
  root_eq := fun α => by
    obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := (slNPairToCanon N).surjective α
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (slN_root_eq_sum_simple hN hij).trans (Finset.sum_congr rfl fun k _ => by rw [← slNIdxEquiv_val N hN k]; rfl)
  dynkin_eq := fun α => by
    obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := (slNPairToCanon N).surjective α
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact slN_wtOfDynkin_posRoot hN hij

/-- Transports a `CertifiedPosRoots` proof to any duplicate-free permutation verified by `posRootsMatchB`. -/
def CertifiedPosRoots.of_matchB {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
    [IsTriangularizable K H L] {b : (rootSystem H).Base} {R : RootSys}
    {M : RootSysModel b R} {l₁ l₂ : List PosRoot}
    (hpos : CertifiedPosRoots M l₁) (hm : posRootsMatchB l₁ l₂ = true) : CertifiedPosRoots M l₂ :=
  let hspec := posRootsMatchB_spec hm
  { nodup := hspec.1
    coords_len := fun α hα => hpos.coords_len α ((hspec.2 α).mp hα)
    dynkin_len := fun α hα => hpos.dynkin_len α ((hspec.2 α).mp hα)
    scaled_len := fun α hα => hpos.scaled_len α ((hspec.2 α).mp hα)
    scaled_getInt := fun α hα i => hpos.scaled_getInt α ((hspec.2 α).mp hα) i
    normSq_eq := fun α hα => hpos.normSq_eq α ((hspec.2 α).mp hα)
    rootEquiv := (Equiv.subtypeEquivRight hspec.2).trans hpos.rootEquiv
    root_eq := fun ⟨α, hα⟩ => hpos.root_eq ⟨α, (hspec.2 α).mp hα⟩
    dynkin_eq := fun ⟨α, hα⟩ => hpos.dynkin_eq ⟨α, (hspec.2 α).mp hα⟩ }

/-- Concrete `CertifiedPosRoots` binding `generatePosRoots rsSU2` to `sl(2, ℂ)`. -/
def su2CertifiedPosRoots : CertifiedPosRoots (slNRootSysModel 2 (by decide)) (generatePosRoots rsSU2) :=
  (slNCanonicalCertifiedPosRoots 2 (by decide)).of_matchB (by decide)

/-- Concrete `CertifiedPosRoots` binding `generatePosRoots rsSU3` to `sl(3, ℂ)`. -/
def su3CertifiedPosRoots : CertifiedPosRoots (slNRootSysModel 3 (by decide)) (generatePosRoots rsSU3) :=
  (slNCanonicalCertifiedPosRoots 3 (by decide)).of_matchB (by decide)

/-- Concrete `CertifiedPosRoots` binding `generatePosRoots rsSU4` to `sl(4, ℂ)`. -/
def su4CertifiedPosRoots : CertifiedPosRoots (slNRootSysModel 4 (by decide)) (generatePosRoots rsSU4) :=
  (slNCanonicalCertifiedPosRoots 4 (by decide)).of_matchB (by decide)

/-- Concrete `CertifiedPosRoots` binding `generatePosRoots rsSU5` to `sl(5, ℂ)`. -/
def su5CertifiedPosRoots : CertifiedPosRoots (slNRootSysModel 5 (by decide)) (generatePosRoots rsSU5) :=
  (slNCanonicalCertifiedPosRoots 5 (by decide)).of_matchB (by decide)

/-! ### 4. Concrete Non-Vacuity on `sl(3, ℂ)`, `sl(4, ℂ)`, and `sl(5, ℂ)` -/

/-- Exact statement that every irreducible character decomposition of `(V_lam ⊗ V_mu) ⊗ V_nu`
on Mathlib's `SpecialLinear.sl (Fin N) ℂ` has trivial-module multiplicity `m`. -/
def SLNTrilinearSingletMultEq (N : ℕ) (hN : 2 ≤ N) (lam mu nu : Wt)
    (hlam_len : lam.length = (rsSUN N).rank) (hlam_dom : ∀ x ∈ lam, 0 ≤ x)
    (hmu_len : mu.length = (rsSUN N).rank) (hmu_dom : ∀ x ∈ mu, 0 ≤ x)
    (hnu_len : nu.length = (rsSUN N).rank) (hnu_dom : ∀ x ∈ nu, 0 ≤ x) (m : ℤ) : Prop :=
  ∀ c₃ : Dual ℂ (slNCartanLie N) →₀ ℕ,
    (∀ μ ∈ c₃.support, IsDominantIntegral (slNPosBase N hN) μ) →
    (letI := simpleHighestWeight_finiteDimensional (slNPosBase N hN)
        (wtOfDynkin_isDominantIntegral (slNRootSysModel N hN) hlam_len hlam_dom)
     letI := simpleHighestWeight_finiteDimensional (slNPosBase N hN)
        (wtOfDynkin_isDominantIntegral (slNRootSysModel N hN) hmu_len hmu_dom)
     letI := simpleHighestWeight_finiteDimensional (slNPosBase N hN)
        (wtOfDynkin_isDominantIntegral (slNRootSysModel N hN) hnu_len hnu_dom)
     formalChar (slNCartanLie N)
       ((SimpleHighestWeight (slNPosBase N hN) (wtOfDynkin (slNRootSysModel N hN) lam) ⊗[ℂ]
         SimpleHighestWeight (slNPosBase N hN) (wtOfDynkin (slNRootSysModel N hN) mu)) ⊗[ℂ]
         SimpleHighestWeight (slNPosBase N hN) (wtOfDynkin (slNRootSysModel N hN) nu)) =
       irredCharSum (slNPosBase N hN) c₃) →
    (c₃ 0 : ℤ) = m

theorem slN_trilinear_singlet_mult_of_cert {N : ℕ} (hN : 2 ≤ N)
    {posRoots : List PosRoot} (hpos : CertifiedPosRoots (slNRootSysModel N hN) posRoots)
    {lam mu nu : Wt} (hlam_len : lam.length = (rsSUN N).rank) (hlam_dom : ∀ x ∈ lam, 0 ≤ x)
    (hmu_len : mu.length = (rsSUN N).rank) (hmu_dom : ∀ x ∈ mu, 0 ≤ x)
    (hnu_len : nu.length = (rsSUN N).rank) (hnu_dom : ∀ x ∈ nu, 0 ≤ x)
    {m : ℤ} (hcert : certifiedTrilinearSingletMult (rsSUN N) posRoots lam mu nu = some m) :
    SLNTrilinearSingletMultEq N hN lam mu nu hlam_len hlam_dom hmu_len hmu_dom hnu_len hnu_dom m :=
  fun _ hc₃ hdec =>
    (certifiedTrilinearSingletMult_eq_true_mult hpos hlam_len hlam_dom hmu_len hmu_dom
      hnu_len hnu_dom hc₃ hdec hcert).symm

/-- **Concrete Non-Vacuity on `sl(3, ℂ)`:** `mult(0, 8 ⊗ 8 ⊗ 8) = 2`, `mult(0, 3 ⊗ 3 ⊗ 3) = 1`,
and `mult(0, 8 ⊗ 8 ⊗ 3) = 0`. -/
theorem sl3_trilinear_singlet_concrete_nonvacuity :
    SLNTrilinearSingletMultEq 3 (by decide) [1, 1] [1, 1] [1, 1] rfl (by decide) rfl (by decide) rfl (by decide) 2 ∧
    SLNTrilinearSingletMultEq 3 (by decide) [1, 0] [1, 0] [1, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
    SLNTrilinearSingletMultEq 3 (by decide) [1, 1] [1, 1] [1, 0] rfl (by decide) rfl (by decide) rfl (by decide) 0 :=
  let h := certified_trilinear_singlet_ten_algebra_suite.2.1
  ⟨slN_trilinear_singlet_mult_of_cert (by decide) su3CertifiedPosRoots rfl (by decide) rfl (by decide) rfl (by decide) h.1,
   slN_trilinear_singlet_mult_of_cert (by decide) su3CertifiedPosRoots rfl (by decide) rfl (by decide) rfl (by decide) h.2.1,
   slN_trilinear_singlet_mult_of_cert (by decide) su3CertifiedPosRoots rfl (by decide) rfl (by decide) rfl (by decide) h.2.2.2.2⟩

/-- **Concrete Non-Vacuity on `sl(4, ℂ)`:** `mult(0, 4 ⊗ 4 ⊗ 6) = 1`. -/
theorem sl4_trilinear_singlet_concrete_nonvacuity :
    SLNTrilinearSingletMultEq 4 (by decide) [1, 0, 0] [1, 0, 0] [0, 1, 0]
      rfl (by decide) rfl (by decide) rfl (by decide) 1 :=
  slN_trilinear_singlet_mult_of_cert (by decide) su4CertifiedPosRoots
    rfl (by decide) rfl (by decide) rfl (by decide)
    certified_trilinear_singlet_ten_algebra_suite.2.2.1

/-- **Concrete Non-Vacuity on `sl(5, ℂ)`:** `mult(0, 10 ⊗ 10 ⊗ 5) = 1`, `mult(0, 10 ⊗ 5̄ ⊗ 5̄) = 1`,
and Georgi–Jarlskog `mult(0, 10 ⊗ 5̄ ⊗ 45̄) = 1`. -/
theorem sl5_trilinear_singlet_concrete_nonvacuity :
    SLNTrilinearSingletMultEq 5 (by decide) [0, 1, 0, 0] [0, 1, 0, 0] [1, 0, 0, 0]
      rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
    SLNTrilinearSingletMultEq 5 (by decide) [0, 1, 0, 0] [0, 0, 0, 1] [0, 0, 0, 1]
      rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
    SLNTrilinearSingletMultEq 5 (by decide) [0, 1, 0, 0] [0, 0, 0, 1] [1, 0, 1, 0]
      rfl (by decide) rfl (by decide) rfl (by decide) 1 :=
  let h := certified_trilinear_singlet_ten_algebra_suite.2.2.2.1
  ⟨slN_trilinear_singlet_mult_of_cert (by decide) su5CertifiedPosRoots rfl (by decide) rfl (by decide) rfl (by decide) h.1,
   slN_trilinear_singlet_mult_of_cert (by decide) su5CertifiedPosRoots rfl (by decide) rfl (by decide) rfl (by decide) h.2.1,
   slN_trilinear_singlet_mult_of_cert (by decide) su5CertifiedPosRoots rfl (by decide) rfl (by decide) rfl (by decide) h.2.2⟩

end
end SLNModel

end EverythingIsALie.Foundations.Translators