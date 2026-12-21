/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Gauge.StandardModel.BoundedWeightEnumerator
import SymmetryPhysics.Gauge.StandardModel.ClassicalBoundedEnumerator
import SymmetryPhysics.Gauge.StandardModel.CertifiedReductiveEnumerator

/-!
# Unified Bounded Representation and Anomaly-Free Spectrum Enumerator for Product Gauge Groups

Combines `BoundedWeightEnumerator` (`SU(N)`) and `ClassicalBoundedEnumerator` (`B_r, C_r, D_r, G₂..E₈`)
for arbitrary semisimple and reductive product gauge groups `G = (∏_i G_i) × U(1)^r`:
1. Single-factor enumerator `enumerateSimpleFactorWeightsUpToDim` across every `SimpleFactor`.
2. Recursively pruned product-group representation enumerator `enumerateProductRepsUpToDim` (`∏ dim ≤ D`).
3. Bounded anomaly-free spectrum enumerators `enumerateReductiveSpectraUpToDim` and
   `enumerateSemisimpleSpectraUpToDim` filtered by `IsReductiveAnomalyFree`.
4. Kernel-checked discoveries for `SU(3) × SU(2)`, Pati–Salam `SU(4) × SU(2)²`, Trinification
   `SU(3)³`, `Sp(4) × SU(2)`, and `SO(10) × SU(2)`.
-/

namespace EverythingIsALie.Translators.ReductiveBoundedEnumerator
open scoped BigOperators
open SymmetryPhysics.Gauge.CertifiedAnomalyEnumerator SymmetryPhysics.Gauge.CertifiedReductive
open SymmetryPhysics.Gauge.BoundedWeightEnumerator SymmetryPhysics.Gauge.ClassicalBoundedEnumerator
open SymmetryPhysics.Lie.WeylDimension

/-! ### 1. Unified Single-Factor Dominant-Weight Enumerator -/
def weightBList (r : ℕ) (ds : List ℕ) : HighestWeight := if hr : 1 ≤ r then List.ofFn (weightB r hr fun k => ds.getD k.1 0) else []
def weightCList (r : ℕ) (ds : List ℕ) : HighestWeight := List.ofFn (weightC r fun k => ds.getD k.1 0)
def weightDList (r : ℕ) (ds : List ℕ) : HighestWeight := if hr : 2 ≤ r then List.ofFn (weightD r hr fun k => ds.getD k.1 0) else []
def factorRank : SimpleFactor → ℕ
  | .su n => n - 1 | .so n => n / 2 | .sp k => k | .g2 => 2 | .f4 => 4 | .e6 => 6 | .e7 => 7 | .e8 => 8
def factorCoroots : SimpleFactor → List (List ℕ)
  | .so n => if n % 2 = 0 then corootsD (n / 2) else corootsB (n / 2) | .sp k => corootsC k
  | .g2 => corootsG2 | .f4 => corootsF4 | .e6 => corootsE6 | .e7 => corootsE7 | .e8 => corootsE8 | .su _ => []
def factorDimNum : SimpleFactor → List ℕ → ℕ
  | .su _ => fun ds => partDimNum (partitionListOfDynkin ds) | F => corootDimNum (factorCoroots F)
def factorDimDen : SimpleFactor → ℕ
  | .su n => suDimDen n | F => corootDimDen (factorCoroots F)
def factorWeight : SimpleFactor → List ℕ → HighestWeight
  | .su _ => weightListOfDynkinList | .so n => if n % 2 = 0 then weightDList (n / 2) else weightBList (n / 2)
  | .sp k => weightCList k | .g2 => weightG2 | .f4 => weightF4 | .e6 => weightE6 | .e7 => weightE7 | .e8 => weightE8
def IsCanonicalSimpleDominantWeight (F : SimpleFactor) (w : HighestWeight) : Prop :=
  F.isValid = true ∧ ∃ ds : List ℕ, ds.length = factorRank F ∧ w = factorWeight F ds
/-- Unified single-factor dominant-weight enumerator up to dimension cutoff `D`. -/
def enumerateSimpleFactorWeightsUpToDim (F : SimpleFactor) (D : ℕ) : List HighestWeight :=
  match F with
  | .su n => enumerateSUDominantWeightsUpToDim n D
  | .so n => if 5 ≤ n then (if n % 2 = 0 then (enumerateDWeightsUpToDim (n / 2) D).map (weightDList (n / 2))
      else (enumerateBWeightsUpToDim (n / 2) D).map (weightBList (n / 2))) else []
  | .sp k => if 1 ≤ k then (enumerateCWeightsUpToDim k D).map (weightCList k) else []
  | .g2 => (enumerateG2WeightsUpToDim D).map weightG2 | .f4 => (enumerateF4WeightsUpToDim D).map weightF4
  | .e6 => (enumerateE6WeightsUpToDim D).map weightE6 | .e7 => (enumerateE7WeightsUpToDim D).map weightE7
  | .e8 => (enumerateE8WeightsUpToDim D).map weightE8
/-- Exact rational-bound Dynkin-label enumerator for a single factor (`repDim ≤ bNum / bDen`). -/
def factorDynkinUpToRat (F : SimpleFactor) (bNum bDen : ℕ) : List (List ℕ) :=
  if F.isValid then enumerateWeightsUpToDim (factorRank F)
    (fun ds => decide (factorDimNum F ds * bDen ≤ bNum * factorDimDen F)) (bNum / bDen) else []

private lemma bridgeG2 : IsValidCorootMatrix 2 corootsG2 ∧ (∀ ds, (weightG2 ds).length = ambientDim posRootsG2) ∧ (∀ ds, weylDimFromPosRoots posRootsG2 (weightG2 ds) = corootWeylDim corootsG2 ds) := bridge_of_checkRootSystemZ (by decide)
private lemma bridgeF4 : IsValidCorootMatrix 4 corootsF4 ∧ (∀ ds, (weightF4 ds).length = ambientDim posRootsF4) ∧ (∀ ds, weylDimFromPosRoots posRootsF4 (weightF4 ds) = corootWeylDim corootsF4 ds) := bridge_of_checkRootSystemZ (by decide)
private lemma bridgeE6 : IsValidCorootMatrix 6 corootsE6 ∧ (∀ ds, (weightE6 ds).length = ambientDim posRootsE6) ∧ (∀ ds, weylDimFromPosRoots posRootsE6 (weightE6 ds) = corootWeylDim corootsE6 ds) := bridge_of_checkRootSystemZ (by decide +kernel)
private lemma bridgeE7 : IsValidCorootMatrix 7 corootsE7 ∧ (∀ ds, (weightE7 ds).length = ambientDim posRootsE7) ∧ (∀ ds, weylDimFromPosRoots posRootsE7 (weightE7 ds) = corootWeylDim corootsE7 ds) := bridge_of_checkRootSystemZ (by decide +kernel)
private lemma bridgeE8 : IsValidCorootMatrix 8 corootsE8 ∧ (∀ ds, (weightE8 ds).length = ambientDim posRootsE8) ∧ (∀ ds, weylDimFromPosRoots posRootsE8 (weightE8 ds) = corootWeylDim corootsE8 ds) := bridge_of_checkRootSystemZ (by decide +kernel)
private lemma ofFn_getD_eq {r : ℕ} {ds : List ℕ} (h : ds.length = r) : List.ofFn (fun k : Fin r => ds.getD k.1 0) = ds :=
  List.ext_getElem (by simp [h]) fun i hi _ => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < ds.length)]
private lemma suDimDen_pos_loc : ∀ n, 0 < suDimDen n | 0 => by decide | n + 1 => Nat.mul_pos (Nat.factorial_pos n) (suDimDen_pos_loc n)
private lemma partitionListOfDynkin_ofFn_loc : ∀ {r : ℕ} (a : Fin r → ℕ), partitionListOfDynkin (List.ofFn a) = List.ofFn (partitionOfDynkin (r + 1) a)
  | 0, _ => by simp [partitionListOfDynkin, partitionOfDynkin]
  | r + 1, a => by
    rw [List.ofFn_succ, partitionListOfDynkin, partitionListOfDynkin_ofFn_loc (fun i => a i.succ)]
    have htail : partitionOfDynkin (r + 1) (fun i : Fin r => a i.succ) = fun i : Fin (r + 1) => partitionOfDynkin (r + 2) a i.succ := by
      ext i; unfold partitionOfDynkin
      refine Finset.sum_bij (fun k _ => k.succ) (fun _ hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hk ⊢; omega) (fun _ _ _ _ h => Fin.succ_injective _ h)
        (fun k hk => by have hk' : i.1 + 1 ≤ k.1 := (Finset.mem_filter.mp hk).2; have hkl : k.1 < r + 1 := k.isLt; exact ⟨⟨k.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp; omega)⟩) (fun _ _ => rfl)
    have h0 : a 0 + partitionOfDynkin (r + 2) a (Fin.succ 0) = partitionOfDynkin (r + 2) a 0 := by
      unfold partitionOfDynkin
      have hs : Finset.univ.filter (fun k : Fin (r + 1) => 0 ≤ k.1) = insert (0 : Fin (r + 1)) (Finset.univ.filter (fun k : Fin (r + 1) => 1 ≤ k.1)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, Fin.val_zero]; omega
      change a 0 + ∑ k ∈ Finset.univ.filter (fun k : Fin (r + 1) => 1 ≤ k.1), a k = ∑ k ∈ Finset.univ.filter (fun k : Fin (r + 1) => 0 ≤ k.1), a k
      rw [hs, Finset.sum_insert (by simp)]
    have hhead : (List.ofFn (partitionOfDynkin (r + 1) fun i : Fin r => a i.succ)).headD 0 = partitionOfDynkin (r + 2) a (Fin.succ 0) := by rw [List.ofFn_succ]; exact congrFun htail 0
    rw [List.ofFn_succ (f := partitionOfDynkin (r + 2) a)]; exact congrArg₂ List.cons (hhead ▸ h0) (congrArg List.ofFn htail)
theorem isCanonicalSimpleDominantWeight_su_iff (n : ℕ) (w : HighestWeight) :
    IsCanonicalSimpleDominantWeight (.su n) w ↔ 2 ≤ n ∧ IsCanonicalSUDominantWeight n w := by
  simp only [IsCanonicalSimpleDominantWeight, SimpleFactor.isValid, decide_eq_true_eq, factorRank, factorWeight, IsCanonicalSUDominantWeight]
  exact ⟨by rintro ⟨hn, ds, hlen, rfl⟩; obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩; let a : Fin r → ℕ := fun k => ds.getD k.1 0
            have hpart : partitionListOfDynkin ds = List.ofFn (partitionOfDynkin (r + 1) a) := by rw [← ofFn_getD_eq (by omega : ds.length = r), partitionListOfDynkin_ofFn_loc]
            exact ⟨hn, partitionOfDynkin (r + 1) a, partitionOfDynkin_isDominant (r + 1) a, by simp [weightListOfDynkinList, hpart, List.map_ofFn, Function.comp_def]⟩,
         by rintro ⟨hn, lam, hdom, rfl⟩; obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
            exact ⟨hn, List.ofFn (dynkinOfPartition (r + 1) lam), by simp, by simp [weightListOfDynkinList, partitionListOfDynkin_ofFn_loc, partitionOfDynkin_dynkinOfPartition (r + 1) hdom, List.map_ofFn, Function.comp_def]⟩⟩
private lemma isValidCorootMatrix_factorCoroots {F : SimpleFactor} (hF : F.isValid = true) (hnsu : ∀ n, F ≠ .su n) :
    IsValidCorootMatrix (factorRank F) (factorCoroots F) := by
  cases F with
  | su n => exact absurd rfl (hnsu n)
  | so n => simp only [SimpleFactor.isValid, decide_eq_true_eq] at hF; simp only [factorRank, factorCoroots]; split_ifs <;> [exact isValidCorootMatrix_D (by omega); exact isValidCorootMatrix_B (by omega)]
  | sp k => simp only [SimpleFactor.isValid, decide_eq_true_eq] at hF; exact isValidCorootMatrix_C hF
  | g2 => exact bridgeG2.1 | f4 => exact bridgeF4.1 | e6 => exact bridgeE6.1 | e7 => exact bridgeE7.1 | e8 => exact bridgeE8.1
theorem factorDimDen_pos {F : SimpleFactor} (hF : F.isValid = true) : 0 < factorDimDen F := by
  cases F with | su n => exact suDimDen_pos_loc n | _ => exact corootDimDen_pos (isValidCorootMatrix_factorCoroots hF (by simp)).1
theorem repDim_factorWeight {F : SimpleFactor} (hF : F.isValid = true) {ds : List ℕ} (hlen : ds.length = factorRank F) :
    repDim F (factorWeight F ds) = (factorDimNum F ds : ℚ) / (factorDimDen F : ℚ) := by
  cases F with
  | su n =>
    simp only [SimpleFactor.isValid, decide_eq_true_eq] at hF; obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩; let a : Fin r → ℕ := fun k => ds.getD k.1 0
    have hpart : partitionListOfDynkin ds = List.ofFn (partitionOfDynkin (r + 1) a) := by rw [← ofFn_getD_eq (by simpa [factorRank] using hlen : ds.length = r), partitionListOfDynkin_ofFn_loc]
    have hw : weightListOfDynkinList ds = List.ofFn (fun i : Fin (r + 1) => (partitionOfDynkin (r + 1) a i : ℚ)) := by simp [weightListOfDynkinList, hpart, List.map_ofFn, Function.comp_def]
    simp only [factorWeight, factorDimNum, factorDimDen, hw, repDim, listToPartition_ofFn_nat, suWeylDim_eq_partDimNum_div (partitionOfDynkin_isDominant (r + 1) a).1, hpart]
  | so n =>
    simp only [SimpleFactor.isValid, decide_eq_true_eq] at hF; simp only [factorRank] at hlen; simp only [factorWeight, factorDimNum, factorDimDen, factorCoroots]; split_ifs with hev
    · have hr : 2 ≤ n / 2 := (by omega); have hrep := repDim_D_eq_corootWeylDim hr (fun k => ds.getD k.1 0)
      rw [show 2 * (n / 2) = n by omega] at hrep; simp only [weightDList, hr, ↓reduceDIte]; rw [hrep, ofFn_getD_eq hlen, corootWeylDim]
    · have hr : 1 ≤ n / 2 := (by omega); have hrep := repDim_B_eq_corootWeylDim hr (fun k => ds.getD k.1 0)
      rw [show 2 * (n / 2) + 1 = n by omega] at hrep; simp only [weightBList, hr, ↓reduceDIte]; rw [hrep, ofFn_getD_eq hlen, corootWeylDim]
  | sp k => simp only [SimpleFactor.isValid, decide_eq_true_eq] at hF; simp only [factorRank] at hlen; simp only [factorWeight, factorDimNum, factorDimDen, factorCoroots, weightCList]; rw [repDim_C_eq_corootWeylDim hF, ofFn_getD_eq hlen, corootWeylDim]
  | g2 => change weylDimFromPosRoots posRootsG2 (normWeight posRootsG2 (weightG2 ds)) = _; rw [normWeight, if_pos (bridgeG2.2.1 ds), bridgeG2.2.2]; rfl
  | f4 => change weylDimFromPosRoots posRootsF4 (normWeight posRootsF4 (weightF4 ds)) = _; rw [normWeight, if_pos (bridgeF4.2.1 ds), bridgeF4.2.2]; rfl
  | e6 => change weylDimFromPosRoots posRootsE6 (normWeight posRootsE6 (weightE6 ds)) = _; rw [normWeight, if_pos (bridgeE6.2.1 ds), bridgeE6.2.2]; rfl
  | e7 => change weylDimFromPosRoots posRootsE7 (normWeight posRootsE7 (weightE7 ds)) = _; rw [normWeight, if_pos (bridgeE7.2.1 ds), bridgeE7.2.2]; rfl
  | e8 => change weylDimFromPosRoots posRootsE8 (normWeight posRootsE8 (weightE8 ds)) = _; rw [normWeight, if_pos (bridgeE8.2.1 ds), bridgeE8.2.2]; rfl
theorem factor_dynkin_add_one_le_repDim {F : SimpleFactor} (hF : F.isValid = true) {ds : List ℕ} (hlen : ds.length = factorRank F) {x : ℕ} (hx : x ∈ ds) :
    (x : ℚ) + 1 ≤ repDim F (factorWeight F ds) := by
  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩; let k : Fin (factorRank F) := ⟨i, hlen ▸ hi⟩
  have hget : ds.getD k.1 0 = ds[i] := by simp [k, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  by_cases hsu : ∃ n, F = .su n
  · rcases hsu with ⟨n, rfl⟩; simp only [SimpleFactor.isValid, decide_eq_true_eq] at hF
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩; let a : Fin r → ℕ := fun j => ds.getD j.1 0
    have hpart : partitionListOfDynkin ds = List.ofFn (partitionOfDynkin (r + 1) a) := by rw [← ofFn_getD_eq (by simpa [factorRank] using hlen : ds.length = r), partitionListOfDynkin_ofFn_loc]
    have hw : weightListOfDynkinList ds = List.ofFn (fun j : Fin (r + 1) => (partitionOfDynkin (r + 1) a j : ℚ)) := by simp [weightListOfDynkinList, hpart, List.map_ofFn, Function.comp_def]
    have hi' : i + 1 < r + 1 := by simp [factorRank] at hlen; omega
    have hsub : partitionOfDynkin (r + 1) a ⟨i, by omega⟩ - partitionOfDynkin (r + 1) a ⟨i + 1, hi'⟩ = ds[i] := by
      have hd := congrFun (dynkinOfPartition_partitionOfDynkin (r + 1) a) ⟨i, by omega⟩; simp only [dynkinOfPartition, a] at hd; exact hd.trans hget
    rw [factorWeight, hw, repDim, listToPartition_ofFn_nat]; simpa [hsub] using su_adj_dynkin_add_one_le_suWeylDim (partitionOfDynkin_isDominant (r + 1) a) hi'
  · have hnsu : ∀ n, F ≠ .su n := fun n he => hsu ⟨n, he⟩
    have hnum : factorDimNum F ds = corootDimNum (factorCoroots F) ds := by cases F with | su n => exact absurd rfl (hnsu n) | _ => rfl
    have hden : factorDimDen F = corootDimDen (factorCoroots F) := by cases F with | su n => exact absurd rfl (hnsu n) | _ => rfl
    rw [repDim_factorWeight hF hlen, hnum, hden, ← corootWeylDim, ← hget]; exact coroot_dynkin_add_one_le_weylDim (isValidCorootMatrix_factorCoroots hF hnsu) hlen k
theorem one_le_repDim_factorWeight {F : SimpleFactor} (hF : F.isValid = true) {ds : List ℕ} (hlen : ds.length = factorRank F) : (1 : ℚ) ≤ repDim F (factorWeight F ds) := by
  have hpos : 0 < factorRank F := by cases F <;> simp_all [SimpleFactor.isValid, factorRank] <;> omega
  rcases List.exists_mem_of_ne_nil ds (fun h => by subst h; simp at hlen; omega) with ⟨x, hx⟩; linarith [factor_dynkin_add_one_le_repDim hF hlen hx, Nat.cast_nonneg (α := ℚ) x]
theorem factorDimDen_le_factorDimNum {F : SimpleFactor} (hF : F.isValid = true) {ds : List ℕ} (hlen : ds.length = factorRank F) : factorDimDen F ≤ factorDimNum F ds := by
  have h1 := one_le_repDim_factorWeight hF hlen; rw [repDim_factorWeight hF hlen, one_le_div (Nat.cast_pos.mpr (factorDimDen_pos hF))] at h1; exact_mod_cast h1
private lemma factorDimNum_mono (F : SimpleFactor) {ds₁ ds₂ : List ℕ} (h1 : ds₁.length = factorRank F) (h2 : ds₂.length = factorRank F) (hle : ∀ i, ds₁.getD i 0 ≤ ds₂.getD i 0) :
    factorDimNum F ds₁ ≤ factorDimNum F ds₂ := by
  cases F with
  | su n => simp only [factorDimNum, factorRank] at h1 h2 ⊢; rw [← ofFn_getD_eq h1, ← ofFn_getD_eq h2, partitionListOfDynkin_ofFn_loc, partitionListOfDynkin_ofFn_loc]; exact partDimNum_partitionOfDynkin_mono (N := n - 1 + 1) fun k => hle k.1
  | _ => exact corootDimNum_mono _ hle

private lemma vecDot_vecAdd_loc : ∀ {u v α : List ℚ}, u.length = v.length → vecDot (vecAdd u v) α = vecDot u α + vecDot v α
  | [], [], _, _ => by simp [vecDot, vecAdd]
  | _ :: _, _ :: _, [], _ => by simp [vecDot, vecAdd]
  | _ :: u, _ :: v, _ :: α, h => by have ih := vecDot_vecAdd_loc (u := u) (v := v) (α := α) (by simpa using h); simp only [vecAdd, List.zipWith_cons_cons, vecDot, List.sum_cons] at ih ⊢; linarith
private lemma vecDot_vecScale_loc (c : ℚ) : ∀ u α : List ℚ, vecDot (vecScale c u) α = c * vecDot u α
  | [], _ => by simp [vecDot, vecScale] | _ :: _, [] => by simp [vecDot, vecScale]
  | _ :: u, _ :: α => by have ih := vecDot_vecScale_loc c u α; simp only [vecScale, List.map_cons, vecDot, List.zipWith_cons_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
private lemma vecDot_rep0_loc : ∀ (d : ℕ) (α : List ℚ), vecDot (List.replicate d (0 : ℚ)) α = 0
  | 0, _ => by simp [vecDot] | _ + 1, [] => by simp [vecDot]
  | d + 1, _ :: t => by have ih := vecDot_rep0_loc d t; simp only [vecDot, List.replicate_succ, List.zipWith_cons_cons, List.sum_cons] at ih ⊢; linarith
private lemma vecDot_toRatVec_one (s : ℚ) : ∀ u v : List ℤ, vecDot (toRatVec s u) (toRatVec 1 v) = (vecDot (R := ℤ) u v : ℚ) / s
  | [], _ => by simp [vecDot, toRatVec] | _ :: _, [] => by simp [vecDot, toRatVec]
  | _ :: u, _ :: v => by have ih := vecDot_toRatVec_one s u v; simp only [toRatVec, List.map_cons, vecDot, List.zipWith_cons_cons, List.sum_cons] at ih ⊢; rw [ih]; push_cast; ring
private lemma vecDot_foldl_loc (d : ℕ) (α : List ℚ) : ∀ (xs : List (List ℚ)) (acc : List ℚ), acc.length = d → (∀ v ∈ xs, v.length = d) → vecDot (xs.foldl vecAdd acc) α = vecDot acc α + (xs.map fun v => vecDot v α).sum
  | [], _, _, _ => by simp
  | v :: vs, acc, ha, hxs => by have hv := hxs v (by simp); rw [List.foldl_cons, vecDot_foldl_loc d α vs (vecAdd acc v) (by simp [vecAdd, ha, hv]) (fun w hw => hxs w (by simp [hw])), vecDot_vecAdd_loc (ha.trans hv.symm), List.map_cons, List.sum_cons]; ring
private def checkFundInjZ (d : ℕ) (posZ fundZ : List (List ℤ)) : Bool :=
  fundZ.all (fun ω => ω.length == d) && (List.range fundZ.length).all fun k =>
    posZ.any fun v => (List.range fundZ.length).all fun j => let dot := vecDot (fundZ.getD j []) v; if j == k then dot != 0 else dot == 0
private lemma weightFromFund_inj_of_check {d : ℕ} {posZ fundZ : List (List ℤ)} {s : ℚ} (hs : s ≠ 0) (hchk : checkFundInjZ d posZ fundZ = true)
    {ds₁ ds₂ : List ℕ} (h1 : ds₁.length = fundZ.length) (h2 : ds₂.length = fundZ.length)
    (heq : weightFromFund d (fundZ.map (toRatVec s)) ds₁ = weightFromFund d (fundZ.map (toRatVec s)) ds₂) : ds₁ = ds₂ := by
  simp only [checkFundInjZ, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at hchk; obtain ⟨hlenω, hdual⟩ := hchk
  have hdot : ∀ (ds : List ℕ) (v : List ℤ), ds.length = fundZ.length →
      vecDot (weightFromFund d (fundZ.map (toRatVec s)) ds) (toRatVec 1 v) = ∑ j : Fin fundZ.length, (ds.getD j.1 0 : ℚ) * ((vecDot (R := ℤ) (fundZ.getD j.1 []) v : ℤ) : ℚ) / s := fun ds v hds => by
    rw [weightFromFund, vecDot_foldl_loc d _ _ _ (by simp) fun u hu => by rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩; simpa [vecScale, toRatVec] using hlenω _ (List.getElem_mem (by simp at hi; omega : i < fundZ.length)), vecDot_rep0_loc, zero_add, ← List.sum_ofFn]
    congr 1; refine List.ext_getElem (by simp [hds]) fun i hi _ => ?_; have hiF : i < fundZ.length := by simp [hds] at hi; exact hi
    simp only [List.getElem_map, List.getElem_zipWith, List.getElem_ofFn, vecDot_vecScale_loc, vecDot_toRatVec_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hds.symm ▸ hiF), List.getElem?_eq_getElem hiF, Option.getD_some]; ring
  refine List.ext_getElem (h1.trans h2.symm) fun k hk _ => ?_; have hkF : k < fundZ.length := h1 ▸ hk; obtain ⟨v, _, hv⟩ := hdual k hkF
  have heqv := congrArg (fun w => vecDot w (toRatVec 1 v)) heq; rw [hdot ds₁ v h1, hdot ds₂ v h2] at heqv
  have hsing : ∀ ds : List ℕ, (∑ j : Fin fundZ.length, (ds.getD j.1 0 : ℚ) * ((vecDot (R := ℤ) (fundZ.getD j.1 []) v : ℤ) : ℚ) / s) = (ds.getD k 0 : ℚ) * ((vecDot (R := ℤ) (fundZ.getD k []) v : ℤ) : ℚ) / s := fun ds =>
    Finset.sum_eq_single (⟨k, hkF⟩ : Fin fundZ.length) (fun j _ hjk => by have h0 : vecDot (R := ℤ) (fundZ.getD j.1 []) v = 0 := (by simpa [show j.1 ≠ k from fun h => hjk (Fin.ext h)] using hv j.1 j.isLt); rw [h0]; simp) (fun h => absurd (Finset.mem_univ _) h)
  rw [hsing ds₁, hsing ds₂] at heqv
  have hn : ds₁.getD k 0 = ds₂.getD k 0 := by exact_mod_cast (mul_right_cancel₀ (div_ne_zero (Int.cast_ne_zero.mpr (by simpa [bne_iff_ne] using hv k hkF)) hs) (by simpa [mul_div_assoc] using heqv) : (ds₁.getD k 0 : ℚ) = (ds₂.getD k 0 : ℚ))
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (h2.symm ▸ hkF)] using hn
private lemma weightB_inj {r : ℕ} (hr : 1 ≤ r) {a b : Fin r → ℕ} (h : weightB r hr a = weightB r hr b) : a = b := by
  let jlast : Fin r := ⟨r - 1, by omega⟩
  have hlast : a jlast = b jlast := by
    have h0 := congrFun h jlast; have hz : ∀ f : Fin r → ℕ, (∑ m : Fin r, if r - 1 ≤ m.1 ∧ m.1 + 1 < r then (f m : ℚ) else 0) = 0 := fun _ => Finset.sum_eq_zero fun _ _ => if_neg (by omega)
    simp only [weightB, jlast, hz, zero_add] at h0; exact Nat.cast_injective (R := ℚ) (by linarith)
  ext k; by_cases hk : k.1 + 1 < r
  · have hsub : ∀ f : Fin r → ℕ, weightB r hr f k - weightB r hr f ⟨k.1 + 1, hk⟩ = (f k : ℚ) := fun f => by
      simp only [weightB, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single k (fun m _ hmk => by have : m.1 ≠ k.1 := fun e => hmk (Fin.ext e); split_ifs <;> first | omega | simp) (fun h => absurd (Finset.mem_univ _) h)]; simp [hk]
    exact_mod_cast (by rw [← hsub a, ← hsub b, h] : (a k : ℚ) = b k)
  · exact (show k = jlast from Fin.ext (by dsimp [jlast]; have := k.isLt; omega)) ▸ hlast
private lemma weightC_inj {r : ℕ} {a b : Fin r → ℕ} (h : weightC r a = weightC r b) : a = b := by
  ext k; by_cases hk : k.1 + 1 < r
  · have hsub : ∀ f : Fin r → ℕ, weightC r f k - weightC r f ⟨k.1 + 1, hk⟩ = (f k : ℚ) := fun f => by
      simp only [weightC, ← Finset.sum_sub_distrib]; rw [Finset.sum_eq_single k (fun m _ hmk => by have : m.1 ≠ k.1 := fun e => hmk (Fin.ext e); split_ifs <;> first | omega | simp) (fun h => absurd (Finset.mem_univ _) h)]; simp
    exact_mod_cast (by rw [← hsub a, ← hsub b, h] : (a k : ℚ) = b k)
  · have hlast : ∀ f : Fin r → ℕ, weightC r f k = (f k : ℚ) := fun f => by
      simp only [weightC]; rw [Finset.sum_eq_single k (fun m _ hmk => by have := m.isLt; have := k.isLt; have : m.1 ≠ k.1 := fun e => hmk (Fin.ext e); split_ifs <;> first | omega | simp) (fun h => absurd (Finset.mem_univ _) h)]; simp
    exact_mod_cast (by rw [← hlast a, ← hlast b, h] : (a k : ℚ) = b k)
private lemma weightD_inj {r : ℕ} (hr : 2 ≤ r) {a b : Fin r → ℕ} (h : weightD r hr a = weightD r hr b) : a = b := by
  let j2 : Fin r := ⟨r - 2, by omega⟩; let j1 : Fin r := ⟨r - 1, by omega⟩
  have h0 := congrFun h j2; have h1 := congrFun h j1
  have hz : ∀ f : Fin r → ℕ, (∑ m : Fin r, if r - 2 ≤ m.1 ∧ m.1 + 2 < r then (f m : ℚ) else 0) = 0 := fun _ => Finset.sum_eq_zero fun _ _ => if_neg (by omega)
  simp only [weightD, j2, j1, show r - 2 < r - 1 by omega, show ¬(r - 1 < r - 1) by omega, ↓reduceIte, hz, zero_add] at h0 h1
  have hr2 : a j2 = b j2 := Nat.cast_injective (R := ℚ) (by linarith)
  have hr1 : a j1 = b j1 := Nat.cast_injective (R := ℚ) (by linarith)
  ext k; by_cases hk : k.1 + 2 < r
  · have hsub : ∀ f : Fin r → ℕ, weightD r hr f k - weightD r hr f ⟨k.1 + 1, by omega⟩ = (f k : ℚ) := fun f => by
      simp only [weightD, show k.1 < r - 1 by omega, show k.1 + 1 < r - 1 by omega, ↓reduceIte, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single k (fun m _ hmk => by have : m.1 ≠ k.1 := fun e => hmk (Fin.ext e); split_ifs <;> first | omega | simp) (fun h => absurd (Finset.mem_univ _) h)]; simp [hk]
    exact_mod_cast (by rw [← hsub a, ← hsub b, h] : (a k : ℚ) = b k)
  · have := k.isLt; by_cases h2 : k.1 = r - 2; · exact (show k = j2 from Fin.ext (by dsimp [j2]; exact h2)) ▸ hr2
    exact (show k = j1 from Fin.ext (by dsimp [j1]; omega)) ▸ hr1
/-- Injectivity of `factorWeight F` on valid length-`factorRank F` Dynkin-label lists. -/
theorem factorWeight_inj {F : SimpleFactor} (hF : F.isValid = true) {ds₁ ds₂ : List ℕ} (h1 : ds₁.length = factorRank F) (h2 : ds₂.length = factorRank F)
    (heq : factorWeight F ds₁ = factorWeight F ds₂) : ds₁ = ds₂ := by
  cases F with
  | su n =>
    have hp := List.map_injective_iff.mpr Nat.cast_injective heq
    have hlenp : ∀ l, (partitionListOfDynkin l).length = l.length + 1 := fun l => by induction l with | nil => rfl | cons _ _ ih => simp [partitionListOfDynkin, ih]
    have hpinj : ∀ s₁ s₂, partitionListOfDynkin s₁ = partitionListOfDynkin s₂ → s₁ = s₂ := fun s₁ => by
      induction s₁ with
      | nil => intro s₂ h; cases s₂ with | nil => rfl | cons _ _ => have := congrArg List.length h; simp [hlenp] at this
      | cons a s ih => intro s₂ h; cases s₂ with
        | nil => have := congrArg List.length h; simp [hlenp] at this
        | cons b t => simp only [partitionListOfDynkin, List.cons.injEq] at h; have hst := ih t h.2; subst hst; exact congrArg (· :: s) (Nat.add_right_cancel h.1)
    exact hpinj ds₁ ds₂ hp
  | so n =>
    simp only [SimpleFactor.isValid, decide_eq_true_eq] at hF; simp only [factorRank] at h1 h2; simp only [factorWeight] at heq; split_ifs at heq
    · have hr : 2 ≤ n / 2 := (by omega); simp only [weightDList, hr, ↓reduceDIte] at heq; rw [← ofFn_getD_eq h1, ← ofFn_getD_eq h2, weightD_inj hr (List.ofFn_injective heq)]
    · have hr : 1 ≤ n / 2 := (by omega); simp only [weightBList, hr, ↓reduceDIte] at heq; rw [← ofFn_getD_eq h1, ← ofFn_getD_eq h2, weightB_inj hr (List.ofFn_injective heq)]
  | sp k => simp only [factorRank] at h1 h2; simp only [factorWeight, weightCList] at heq; rw [← ofFn_getD_eq h1, ← ofFn_getD_eq h2, weightC_inj (List.ofFn_injective heq)]
  | g2 => exact weightFromFund_inj_of_check (d := ambientDim posRootsG2) (posZ := posRootsG2Z) (fundZ := fundG2Z) (s := 1) (by norm_num) (by decide) h1 h2 heq
  | f4 => exact weightFromFund_inj_of_check (d := ambientDim posRootsF4) (posZ := posRootsF4Z) (fundZ := fundF4Z) (s := 2) (by norm_num) (by decide) h1 h2 heq
  | e6 => exact weightFromFund_inj_of_check (d := ambientDim posRootsE6) (posZ := posRootsE6Z) (fundZ := fundE6Z) (s := 6) (by norm_num) (by decide +kernel) h1 h2 heq
  | e7 => exact weightFromFund_inj_of_check (d := ambientDim posRootsE7) (posZ := posRootsE7Z) (fundZ := fundE7Z) (s := 2) (by norm_num) (by decide +kernel) h1 h2 heq
  | e8 => exact weightFromFund_inj_of_check (d := ambientDim posRootsE8) (posZ := posRootsE8Z) (fundZ := fundE8Z) (s := 2) (by norm_num) (by decide +kernel) h1 h2 heq

theorem mem_factorDynkinUpToRat_iff (F : SimpleFactor) (bNum : ℕ) {bDen : ℕ} (hb : 0 < bDen) (ds : List ℕ) :
    ds ∈ factorDynkinUpToRat F bNum bDen ↔ F.isValid = true ∧ ds.length = factorRank F ∧ repDim F (factorWeight F ds) ≤ (bNum : ℚ) / (bDen : ℚ) := by
  unfold factorDynkinUpToRat; split_ifs with hF
  · rw [mem_enumerateWeightsUpToDim_iff (factorRank F) _ (bNum / bDen)
      (fun _ _ h1 h2 hle h2b => decide_eq_true (le_trans (Nat.mul_le_mul_right bDen (factorDimNum_mono F h1 h2 hle)) (of_decide_eq_true h2b)))
      (fun l hlen hlb x hx => by
        have hrat : repDim F (factorWeight F l) ≤ (bNum : ℚ) / (bDen : ℚ) := by rw [repDim_factorWeight hF hlen, div_le_div_iff₀ (Nat.cast_pos.mpr (factorDimDen_pos hF)) (Nat.cast_pos.mpr hb)]; exact_mod_cast of_decide_eq_true hlb
        have hxle : ((x + 1 : ℕ) : ℚ) ≤ (bNum : ℚ) / (bDen : ℚ) := by push_cast; exact le_trans (factor_dynkin_add_one_le_repDim hF hlen hx) hrat
        rw [le_div_iff₀ (Nat.cast_pos.mpr hb)] at hxle; have := (Nat.le_div_iff_mul_le hb).mpr (by exact_mod_cast hxle : (x + 1) * bDen ≤ bNum); omega)]
    simp only [hF, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨hl, hm⟩ => ⟨hl, by rw [repDim_factorWeight hF hl, div_le_div_iff₀ (Nat.cast_pos.mpr (factorDimDen_pos hF)) (Nat.cast_pos.mpr hb)]; exact_mod_cast hm⟩,
      fun ⟨hl, hr⟩ => ⟨hl, by rw [repDim_factorWeight hF hl, div_le_div_iff₀ (Nat.cast_pos.mpr (factorDimDen_pos hF)) (Nat.cast_pos.mpr hb)] at hr; exact_mod_cast hr⟩⟩
  · simp [hF]
theorem factorDynkinUpToRat_nodup (F : SimpleFactor) (bNum bDen : ℕ) : (factorDynkinUpToRat F bNum bDen).Nodup := by
  unfold factorDynkinUpToRat; split_ifs; exact enumerateWeightsUpToDim_nodup _ _ _; exact List.nodup_nil
private lemma enumerateSimpleFactorWeightsUpToDim_nonSU {F : SimpleFactor} (hF : F.isValid = true) (hnsu : ∀ n, F ≠ .su n) (D : ℕ) :
    enumerateSimpleFactorWeightsUpToDim F D = (enumerateCorootWeightsUpToDim (factorRank F) (factorCoroots F) D).map (factorWeight F) := by
  cases F with
  | su n => exact absurd rfl (hnsu n)
  | so n => simp only [SimpleFactor.isValid, decide_eq_true_eq] at hF; simp only [enumerateSimpleFactorWeightsUpToDim, hF, ↓reduceIte, factorRank, factorCoroots, factorWeight, enumerateDWeightsUpToDim, enumerateBWeightsUpToDim]; split_ifs <;> rfl
  | sp k => simp only [SimpleFactor.isValid, decide_eq_true_eq] at hF; simp [enumerateSimpleFactorWeightsUpToDim, hF, factorRank, factorCoroots, factorWeight, enumerateCWeightsUpToDim]
  | _ => rfl
/-- Unified soundness, completeness, and duplicate-freeness of `enumerateSimpleFactorWeightsUpToDim`. -/
theorem mem_enumerateSimpleFactorWeightsUpToDim_iff (F : SimpleFactor) (D : ℕ) (w : HighestWeight) :
    w ∈ enumerateSimpleFactorWeightsUpToDim F D ↔ IsCanonicalSimpleDominantWeight F w ∧ repDim F w ≤ (D : ℚ) := by
  by_cases hsu : ∃ n, F = .su n
  · rcases hsu with ⟨n, rfl⟩; rw [isCanonicalSimpleDominantWeight_su_iff]
    by_cases hn : 2 ≤ n; · simp [enumerateSimpleFactorWeightsUpToDim, hn, mem_enumerateSUDominantWeightsUpToDim_iff n D hn]
    simp [enumerateSimpleFactorWeightsUpToDim, enumerateSUDominantWeightsUpToDim, hn]
  · have hnsu : ∀ n, F ≠ .su n := fun n he => hsu ⟨n, he⟩
    by_cases hF : F.isValid = true
    · rw [enumerateSimpleFactorWeightsUpToDim_nonSU hF hnsu D]
      simp only [List.mem_map, mem_enumerateCorootWeightsUpToDim_iff (isValidCorootMatrix_factorCoroots hF hnsu), IsCanonicalSimpleDominantWeight, hF, true_and]
      have hdim : ∀ ds : List ℕ, ds.length = factorRank F → corootWeylDim (factorCoroots F) ds = repDim F (factorWeight F ds) := fun ds hl => by rw [repDim_factorWeight hF hl]; cases F with | su n => exact absurd rfl (hnsu n) | _ => rfl
      exact ⟨by rintro ⟨ds, ⟨hl, hc⟩, rfl⟩; exact ⟨⟨ds, hl, rfl⟩, hdim ds hl ▸ hc⟩, by rintro ⟨⟨ds, hl, rfl⟩, hd⟩; exact ⟨ds, ⟨hl, (hdim ds hl).symm ▸ hd⟩, rfl⟩⟩
    · have hnil : enumerateSimpleFactorWeightsUpToDim F D = [] := by cases F <;> simp_all [SimpleFactor.isValid, enumerateSimpleFactorWeightsUpToDim]
      simp [hnil, IsCanonicalSimpleDominantWeight, hF]
theorem enumerateSimpleFactorWeightsUpToDim_nodup (F : SimpleFactor) (D : ℕ) : (enumerateSimpleFactorWeightsUpToDim F D).Nodup := by
  by_cases hsu : ∃ n, F = .su n
  · rcases hsu with ⟨n, rfl⟩; exact enumerateSUDominantWeightsUpToDim_nodup n D
  · have hnsu : ∀ n, F ≠ .su n := fun n he => hsu ⟨n, he⟩
    by_cases hF : F.isValid = true
    · rw [enumerateSimpleFactorWeightsUpToDim_nonSU hF hnsu D]
      exact (enumerateCorootWeightsUpToDim_nodup _ _ _).map_on fun _ hx _ hy he => factorWeight_inj hF ((mem_enumerateCorootWeightsUpToDim_iff (isValidCorootMatrix_factorCoroots hF hnsu) D _).mp hx).1 ((mem_enumerateCorootWeightsUpToDim_iff (isValidCorootMatrix_factorCoroots hF hnsu) D _).mp hy).1 he
    · have hnil : enumerateSimpleFactorWeightsUpToDim F D = [] := by cases F <;> simp_all [SimpleFactor.isValid, enumerateSimpleFactorWeightsUpToDim]
      simp [hnil]

/-! ### 2. Unified Product-Group Representation Enumerator (`∏_i dim(λ_i) ≤ D`) -/
def productDim (Gs : List SimpleFactor) (r : Fin Gs.length → HighestWeight) : ℚ := ((List.finRange Gs.length).map fun i => repDim Gs[i] (r i)).prod
def productWeight (Gs : List SimpleFactor) (ds : List (List ℕ)) : Fin Gs.length → HighestWeight := fun i => factorWeight Gs[i] (ds.getD i.1 [])
/-- Recursively pruned product Dynkin-label enumerator with exact `gcd`-reduced rational cutoff `bNum / bDen`. -/
def enumerateProductDynkinAux : (Gs : List SimpleFactor) → ℕ → ℕ → List (List (List ℕ))
  | [], bNum, bDen => if bDen ≤ bNum then [[]] else []
  | F :: Fs, bNum, bDen => (factorDynkinUpToRat F bNum bDen).flatMap fun ds =>
      let n' := bNum * factorDimDen F; let d' := bDen * factorDimNum F ds; let g := Nat.gcd n' d'
      (enumerateProductDynkinAux Fs (n' / g) (d' / g)).map (ds :: ·)
def enumerateProductDynkinUpToDim (Gs : List SimpleFactor) (D : ℕ) : List (List (List ℕ)) := enumerateProductDynkinAux Gs D 1
/-- Unified semisimple product-group representation enumerator (`∏_i dim(λ_i) ≤ D`). -/
def enumerateProductRepsUpToDim (Gs : List SimpleFactor) (D : ℕ) : List (Fin Gs.length → HighestWeight) := (enumerateProductDynkinUpToDim Gs D).map (productWeight Gs)

private lemma productDim_cons (F : SimpleFactor) (Fs : List SimpleFactor) (w : HighestWeight) (t : Fin Fs.length → HighestWeight) :
    productDim (F :: Fs) (Fin.cons w t) = repDim F w * productDim Fs t := by simp [productDim, List.finRange_succ, List.map_map, Function.comp_def]
private lemma productWeight_cons (F : SimpleFactor) (Fs : List SimpleFactor) (ds : List ℕ) (tail : List (List ℕ)) :
    productWeight (F :: Fs) (ds :: tail) = Fin.cons (factorWeight F ds) (productWeight Fs tail) := funext fun i => Fin.cases rfl (fun _ => rfl) i
private lemma one_le_productDim {Gs : List SimpleFactor} {d : List (List ℕ)} (hlen : d.length = Gs.length)
    (hv : ∀ i : Fin Gs.length, Gs[i].isValid = true ∧ (d.getD i.1 []).length = factorRank Gs[i]) : (1 : ℚ) ≤ productDim Gs (productWeight Gs d) := by
  induction Gs generalizing d with | nil => simp [productDim] | cons F Fs ih => cases d with | nil => simp at hlen | cons ds tail =>
    rw [productWeight_cons, productDim_cons]; have h1 : (1 : ℚ) ≤ repDim F (factorWeight F ds) := one_le_repDim_factorWeight (hv 0).1 (hv 0).2; have h2 := ih (by simpa using hlen) (fun j => hv j.succ); nlinarith
private lemma rat_div_gcd_eq (a : ℕ) {b : ℕ} (hb : 0 < b) : ((a / Nat.gcd a b : ℕ) : ℚ) / ((b / Nat.gcd a b : ℕ) : ℚ) = (a : ℚ) / (b : ℚ) := by
  set g := Nat.gcd a b; have hg : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right a hb)
  have ha : (a : ℚ) = (a / g : ℕ) * (g : ℚ) := by exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
  have hbq : (b : ℚ) = (b / g : ℕ) * (g : ℚ) := by exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
  rw [ha, hbq, mul_div_mul_right _ _ hg.ne']
theorem mem_enumerateProductDynkinAux_iff (Gs : List SimpleFactor) (bNum : ℕ) {bDen : ℕ} (hb : 0 < bDen) (d : List (List ℕ)) :
    d ∈ enumerateProductDynkinAux Gs bNum bDen ↔ d.length = Gs.length ∧
      (∀ i : Fin Gs.length, Gs[i].isValid = true ∧ (d.getD i.1 []).length = factorRank Gs[i]) ∧ productDim Gs (productWeight Gs d) ≤ (bNum : ℚ) / (bDen : ℚ) := by
  induction Gs generalizing bNum bDen d with
  | nil =>
    simp only [enumerateProductDynkinAux, productDim, List.length_nil, List.finRange_zero, List.map_nil, List.prod_nil, List.length_eq_zero_iff]; split_ifs with h
    · exact ⟨fun hm => by rcases List.mem_singleton.mp hm with rfl; exact ⟨rfl, fun i => i.elim0, (one_le_div (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast h)⟩, fun ⟨hl, _⟩ => by simp [hl]⟩
    · exact ⟨fun hm => (List.not_mem_nil hm).elim, fun ⟨_, _, hle⟩ => by rw [one_le_div (Nat.cast_pos.mpr hb)] at hle; exact absurd (by exact_mod_cast hle : bDen ≤ bNum) h⟩
  | cons F Fs ih =>
    simp only [enumerateProductDynkinAux, List.mem_flatMap, List.mem_map, mem_factorDynkinUpToRat_iff F bNum hb]; constructor
    · rintro ⟨ds, ⟨hF, hlen, _⟩, tail, htail, rfl⟩
      have hden : 0 < factorDimDen F := factorDimDen_pos hF; have hnum : 0 < factorDimNum F ds := lt_of_lt_of_le hden (factorDimDen_le_factorDimNum hF hlen)
      have hd' : 0 < bDen * factorDimNum F ds := Nat.mul_pos hb hnum
      have hgpos : 0 < bDen * factorDimNum F ds / Nat.gcd (bNum * factorDimDen F) (bDen * factorDimNum F ds) := Nat.div_pos (Nat.le_of_dvd hd' (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hd')
      obtain ⟨htlen, htv, htdim⟩ := (ih _ hgpos tail).mp htail
      refine ⟨by simp [htlen], fun i => Fin.cases ⟨hF, hlen⟩ htv i, ?_⟩; rw [productWeight_cons, productDim_cons, repDim_factorWeight hF hlen]; rw [rat_div_gcd_eq _ hd'] at htdim
      have hpos : (0 : ℚ) < (factorDimNum F ds : ℚ) / (factorDimDen F : ℚ) := div_pos (Nat.cast_pos.mpr hnum) (Nat.cast_pos.mpr hden)
      refine le_trans (mul_le_mul_of_nonneg_left htdim hpos.le) (le_of_eq ?_); push_cast; field_simp [(Nat.cast_pos.mpr hden).ne', (Nat.cast_pos.mpr hnum).ne', (Nat.cast_pos.mpr hb).ne']
    · rintro ⟨hlen, hv, hdim⟩; cases d with | nil => simp at hlen | cons ds tail =>
        have h0 : F.isValid = true ∧ ds.length = factorRank F := hv 0; have htv : ∀ j : Fin Fs.length, Fs[j].isValid = true ∧ (tail.getD j.1 []).length = factorRank Fs[j] := fun j => hv j.succ
        have htlen : tail.length = Fs.length := (by simpa using hlen); rw [productWeight_cons, productDim_cons] at hdim
        have h1t := one_le_productDim htlen htv; have h1f := one_le_repDim_factorWeight h0.1 h0.2
        have hden : 0 < factorDimDen F := factorDimDen_pos h0.1; have hnum : 0 < factorDimNum F ds := lt_of_lt_of_le hden (factorDimDen_le_factorDimNum h0.1 h0.2)
        have hd' : 0 < bDen * factorDimNum F ds := Nat.mul_pos hb hnum
        have hgpos : 0 < bDen * factorDimNum F ds / Nat.gcd (bNum * factorDimDen F) (bDen * factorDimNum F ds) := Nat.div_pos (Nat.le_of_dvd hd' (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hd')
        refine ⟨ds, ⟨h0.1, h0.2, by nlinarith⟩, tail, (ih _ hgpos tail).mpr ⟨htlen, htv, ?_⟩, rfl⟩
        rw [rat_div_gcd_eq _ hd']; rw [repDim_factorWeight h0.1 h0.2] at hdim
        have hpos : (0 : ℚ) < (factorDimNum F ds : ℚ) / (factorDimDen F : ℚ) := div_pos (Nat.cast_pos.mpr hnum) (Nat.cast_pos.mpr hden)
        refine le_trans ((le_div_iff₀' hpos).mpr hdim) (le_of_eq ?_); push_cast; field_simp [(Nat.cast_pos.mpr hden).ne', (Nat.cast_pos.mpr hnum).ne', (Nat.cast_pos.mpr hb).ne']
theorem enumerateProductDynkinAux_nodup (Gs : List SimpleFactor) (bNum bDen : ℕ) : (enumerateProductDynkinAux Gs bNum bDen).Nodup := by
  induction Gs generalizing bNum bDen with
  | nil => unfold enumerateProductDynkinAux; split_ifs <;> simp
  | cons F Fs ih => rw [enumerateProductDynkinAux, List.nodup_flatMap]; refine ⟨fun _ _ => (ih _ _).map fun _ _ h => (List.cons.inj h).2, (factorDynkinUpToRat_nodup F bNum bDen).imp fun {w₁ w₂} hne => List.disjoint_left.mpr fun _ h₁ h₂ => ?_⟩; rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩; rcases List.mem_map.mp h₂ with ⟨_, _, hEq⟩; exact hne (List.cons.inj hEq).1.symm
/-- Soundness, completeness, and duplicate-freeness of `enumerateProductRepsUpToDim`. -/
theorem mem_enumerateProductRepsUpToDim_iff (Gs : List SimpleFactor) (D : ℕ) (r : Fin Gs.length → HighestWeight) :
    r ∈ enumerateProductRepsUpToDim Gs D ↔ (∀ i : Fin Gs.length, IsCanonicalSimpleDominantWeight Gs[i] (r i)) ∧ productDim Gs r ≤ (D : ℚ) := by
  simp only [enumerateProductRepsUpToDim, enumerateProductDynkinUpToDim, List.mem_map, mem_enumerateProductDynkinAux_iff Gs D Nat.one_pos, Nat.cast_one, div_one]
  exact ⟨by rintro ⟨d, ⟨_, hv, hd⟩, rfl⟩; exact ⟨fun i => ⟨(hv i).1, d.getD i.1 [], (hv i).2, rfl⟩, hd⟩,
    by rintro ⟨hcan, hd⟩; choose f hflen hfeq using fun i => (hcan i).2
       have hpw : productWeight Gs (List.ofFn f) = r := funext fun i => by simp only [productWeight, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]; exact (hfeq i).symm
       exact ⟨List.ofFn f, ⟨by simp, fun i => ⟨(hcan i).1, by simp [List.getD_eq_getElem?_getD, hflen i]⟩, hpw.symm ▸ hd⟩, hpw⟩⟩
theorem enumerateProductRepsUpToDim_nodup (Gs : List SimpleFactor) (D : ℕ) : (enumerateProductRepsUpToDim Gs D).Nodup :=
  (enumerateProductDynkinAux_nodup Gs D 1).map_on fun d₁ h₁ d₂ h₂ heq => by
    obtain ⟨hl₁, hv₁, _⟩ := (mem_enumerateProductDynkinAux_iff Gs D Nat.one_pos d₁).mp h₁; obtain ⟨hl₂, hv₂, _⟩ := (mem_enumerateProductDynkinAux_iff Gs D Nat.one_pos d₂).mp h₂
    refine List.ext_getElem (hl₁.trans hl₂.symm) fun i hi _ => ?_; let k : Fin Gs.length := ⟨i, hl₁ ▸ hi⟩
    simpa [k, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl₂.symm ▸ (hl₁ ▸ hi))] using factorWeight_inj (hv₁ k).1 (hv₁ k).2 (hv₂ k).2 (congrFun heq k)

/-! ### 3. Bounded Anomaly-Free Reductive and Chiral Semisimple Spectrum Enumerators -/
def enumerateReductiveSpectraUpToDim (G : ReductiveGroup) (D m B : ℕ) : List (List (ChiralMultiplet G)) :=
  enumerateFullReductiveSpectra G (enumerateProductRepsUpToDim G.simpleFactors D) m B
theorem mem_enumerateReductiveSpectraUpToDim_iff (G : ReductiveGroup) (D m B : ℕ) (spec : List (ChiralMultiplet G)) :
    spec ∈ enumerateReductiveSpectraUpToDim G D m B ↔ spec.length = m ∧
      (∀ f ∈ spec, (∀ i : Fin G.simpleFactors.length, IsCanonicalSimpleDominantWeight G.simpleFactors[i] (f.reps i)) ∧
        productDim G.simpleFactors f.reps ≤ (D : ℚ) ∧ InChargeBox B f.u1Charges) ∧ IsReductiveAnomalyFree G spec := by
  simp only [enumerateReductiveSpectraUpToDim, mem_enumerateFullReductiveSpectra_iff, mem_enumerateProductRepsUpToDim_iff, and_assoc]
theorem enumerateReductiveSpectraUpToDim_nodup (G : ReductiveGroup) (D m B : ℕ) : (enumerateReductiveSpectraUpToDim G D m B).Nodup :=
  enumerateFullReductiveSpectra_nodup G (enumerateProductRepsUpToDim_nodup G.simpleFactors D) m B

def conjDynkin : SimpleFactor → List ℕ → List ℕ
  | .su _, ds => ds.reverse
  | .so n, ds => if n % 2 = 0 ∧ (n / 2) % 2 = 1 then match ds.reverse with | a :: b :: rest => (b :: a :: rest).reverse | _ => ds else ds
  | .e6, [a0, a1, a2, a3, a4, a5] => [a5, a3, a2, a1, a4, a0] | _, ds => ds
def conjProductDynkin (Gs : List SimpleFactor) (d : List (List ℕ)) : List (List ℕ) := Gs.zipWith conjDynkin d
lemma conjDynkin_invol (F : SimpleFactor) (ds : List ℕ) : conjDynkin F (conjDynkin F ds) = ds := by
  cases F with
  | su _ => simp [conjDynkin]
  | so n => simp only [conjDynkin]; split_ifs
            · cases hr : ds.reverse with | nil => simp [hr] | cons a t => cases t with | nil => simp [hr] | cons b rest => simp only [List.reverse_reverse]; exact (by rw [← hr, List.reverse_reverse] : (a :: b :: rest).reverse = ds)
            · rfl
  | e6 => rcases ds with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;> rfl
  | _ => rfl
lemma conjProductDynkin_invol : ∀ (Gs : List SimpleFactor) (d : List (List ℕ)), d.length = Gs.length → conjProductDynkin Gs (conjProductDynkin Gs d) = d
  | [], [], _ => rfl | F :: Fs, x :: xs, h => by have ih := conjProductDynkin_invol Fs xs (by simpa using h); simp only [conjProductDynkin, List.zipWith_cons_cons, conjDynkin_invol] at ih ⊢; exact congrArg (x :: ·) ih
def IsChiralDynkinSpec (Gs : List SimpleFactor) (spec : List (List (List ℕ))) : Prop := ∀ d ∈ spec, ∀ d' ∈ spec, d' ≠ conjProductDynkin Gs d
def toSemisimpleSpec (Gs : List SimpleFactor) (ds : List (List (List ℕ))) : List (ChiralMultiplet ⟨Gs, 0⟩) := ds.map fun d => ⟨productWeight Gs d, Fin.elim0⟩
structure CachedRep where
  dynkin : List (List ℕ)
  conj : List (List ℕ)
  cubics : List ℚ
  wittens : List ℚ
def mkCachedRep (Gs : List SimpleFactor) (d : List (List ℕ)) : CachedRep :=
  let r := productWeight Gs d
  { dynkin := d, conj := conjProductDynkin Gs d, cubics := (List.finRange Gs.length).map fun i => repCubicAnomaly Gs[i] (r i) * otherDim ⟨Gs, 0⟩ r i,
    wittens := (List.finRange Gs.length).map fun i => if repWittenParity Gs[i] (r i) then otherDim ⟨Gs, 0⟩ r i else 0 }
def checkSemisimpleSums (Gs : List SimpleFactor) (cAcc wAcc : List ℚ) : Bool := cAcc.all (· == 0) && (Gs.zipWith (fun F w => !F.hasWittenAnomaly || isEvenInt w) wAcc).all id
def enumChiralCombosGo (recCall : List CachedRep → List (List (List ℕ)) → List ℚ → List ℚ → List (List (List (List ℕ))))
    (forb : List (List (List ℕ))) (cAcc wAcc : List ℚ) : List CachedRep → List (List (List (List ℕ)))
  | [] => []
  | e :: rest => (if forb.contains e.dynkin then [] else (recCall (e :: rest) (e.conj :: forb) (vecAdd cAcc e.cubics) (vecAdd wAcc e.wittens)).map (e.dynkin :: ·)) ++ enumChiralCombosGo recCall forb cAcc wAcc rest
def enumChiralCombos (Gs : List SimpleFactor) : ℕ → List CachedRep → List (List (List ℕ)) → List ℚ → List ℚ → List (List (List (List ℕ)))
  | 0, _, _, cAcc, wAcc => if checkSemisimpleSums Gs cAcc wAcc then [[]] else []
  | k + 1, es, forb, cAcc, wAcc => enumChiralCombosGo (enumChiralCombos Gs k) forb cAcc wAcc es
def chiralPool (Gs : List SimpleFactor) (D : ℕ) : List CachedRep :=
  ((enumerateProductDynkinUpToDim Gs D).filter fun d => decide (d ≠ conjProductDynkin Gs d)).map (mkCachedRep Gs)
def enumerateSemisimpleChiralExact (Gs : List SimpleFactor) (D m : ℕ) : List (List (List (List ℕ))) :=
  enumChiralCombos Gs m (chiralPool Gs D) [] (List.replicate Gs.length 0) (List.replicate Gs.length 0)
/-- Bounded chiral anomaly-free spectrum enumerator for semisimple product groups `Gs` (`1..K` multiplets,
each of `dim ≤ D`, excluding trivial singlets, self-conjugate reps, and vector-like pairs). -/
def enumerateSemisimpleSpectraUpToDim (Gs : List SimpleFactor) (D K : ℕ) : List (List (ChiralMultiplet ⟨Gs, 0⟩)) :=
  ((List.range K).flatMap fun j => enumerateSemisimpleChiralExact Gs D (j + 1)).map (toSemisimpleSpec Gs)

private inductive IsWeakSubseq {α : Type*} : List α → List α → Prop
  | nil (xs : List α) : IsWeakSubseq [] xs
  | keep {a : α} {l xs : List α} : IsWeakSubseq l (a :: xs) → IsWeakSubseq (a :: l) (a :: xs)
  | skip {l : List α} {a : α} {xs : List α} : IsWeakSubseq l xs → IsWeakSubseq l (a :: xs)
private lemma isWeakSubseq_mem {α : Type*} {l es : List α} (h : IsWeakSubseq l es) : ∀ x ∈ l, x ∈ es := by
  induction h with
  | nil _ => intro _ hx; exact (List.not_mem_nil hx).elim
  | keep _ ih => intro x hx; exact (List.mem_cons.mp hx).elim (· ▸ List.mem_cons_self) (ih x)
  | skip _ ih => intro x hx; exact List.mem_cons_of_mem _ (ih x hx)
private lemma filter_append_perm {α : Type*} [DecidableEq α] (b : α) : ∀ s : List α, (s.filter (· == b) ++ s.filter (· != b)).Perm s
  | [] => by simp
  | y :: ys => by
      have ih := filter_append_perm b ys; by_cases hy : y = b
      · subst hy; simpa using ih.cons y
      · simp only [List.filter_cons, beq_iff_eq, bne_iff_ne, hy, ↓reduceIte, ne_eq, not_false_eq_true]; exact List.perm_middle.trans (ih.cons y)
private lemma exists_perm_isWeakSubseq {α : Type*} [DecidableEq α] : ∀ (es l : List α), (∀ x ∈ l, x ∈ es) → ∃ l', l'.Perm l ∧ IsWeakSubseq l' es
  | [], l, h => ⟨[], by cases l with | nil => exact List.Perm.refl _ | cons x _ => exact (List.not_mem_nil (h x (by simp))).elim, .nil []⟩
  | b :: xs, l, h => by
    obtain ⟨r', hpr, hsub⟩ := exists_perm_isWeakSubseq xs (l.filter (· != b)) fun x hx => by simp only [List.mem_filter, bne_iff_ne, ne_eq] at hx; exact (List.mem_cons.mp (h x hx.1)).resolve_left hx.2
    have hsub' : ∀ as : List α, (∀ x ∈ as, x = b) → IsWeakSubseq r' xs → IsWeakSubseq (as ++ r') (b :: xs) := fun as has hr => by
      induction as with | nil => exact .skip hr | cons a t ih => rw [has a (by simp)]; exact .keep (ih fun x hx => has x (by simp [hx]))
    exact ⟨l.filter (· == b) ++ r', (List.Perm.append_left _ hpr).trans (filter_append_perm b l), hsub' _ (fun x hx => by simpa using (List.mem_filter.mp hx).2) hsub⟩
private lemma checkSemisimpleSums_iff (Gs : List SimpleFactor) {cAcc wAcc : List ℚ} (hc : cAcc.length = Gs.length) (hw : wAcc.length = Gs.length) :
    checkSemisimpleSums Gs cAcc wAcc = true ↔ (∀ i : Fin Gs.length, cAcc[i.1]'(hc.symm ▸ i.isLt) = 0) ∧
      (∀ i : Fin Gs.length, Gs[i].hasWittenAnomaly = true → isEvenInt (wAcc[i.1]'(hw.symm ▸ i.isLt)) = true) := by
  simp only [checkSemisimpleSums, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, id_eq]
  refine ⟨fun ⟨h1, h2⟩ => ⟨fun i => h1 _ (List.getElem_mem (hc.symm ▸ i.isLt)), fun i hW => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨fun x hx => by rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩; exact h1 ⟨i, hc ▸ hi⟩, fun b hb => ?_⟩⟩
  · have hm := h2 (!Gs[i].hasWittenAnomaly || isEvenInt (wAcc[i.1]'(hw.symm ▸ i.isLt))) (List.mem_iff_getElem.mpr ⟨i.1, by simp [hw], by simp⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm; exact hm.resolve_left (by rw [hW]; decide)
  · rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩; have hiG : i < Gs.length := by simp [hw] at hi; exact hi
    simp only [List.getElem_zipWith, Bool.or_eq_true, Bool.not_eq_true']; by_cases hW : Gs[i].hasWittenAnomaly = true; exact Or.inr (h2 ⟨i, hiG⟩ hW); exact Or.inl (Bool.eq_false_iff.mpr hW)

private lemma mem_enumChiralCombos_iff (Gs : List SimpleFactor) (k : ℕ) :
    ∀ (es : List CachedRep), (∀ e ∈ es, e = mkCachedRep Gs e.dynkin ∧ e.dynkin.length = Gs.length ∧ e.dynkin ≠ e.conj) →
      ∀ (forb : List (List (List ℕ))) (cAcc wAcc : List ℚ) (hc : cAcc.length = Gs.length) (hw : wAcc.length = Gs.length) (ds : List (List (List ℕ))),
      ds ∈ enumChiralCombos Gs k es forb cAcc wAcc ↔ ds.length = k ∧ IsWeakSubseq ds (es.map CachedRep.dynkin) ∧
        (∀ d ∈ ds, d ∉ forb) ∧ IsChiralDynkinSpec Gs ds ∧
        (∀ i : Fin Gs.length, cAcc[i.1]'(hc.symm ▸ i.isLt) + nonAbelianCubicSum ⟨Gs, 0⟩ (toSemisimpleSpec Gs ds) i = 0) ∧
        (∀ i : Fin Gs.length, Gs[i].hasWittenAnomaly = true → isEvenInt (wAcc[i.1]'(hw.symm ▸ i.isLt) + wittenGlobalCount ⟨Gs, 0⟩ (toSemisimpleSpec Gs ds) i) = true) := by
  induction k with
  | zero =>
    intro es _ _ cAcc wAcc hc hw ds; simp only [enumChiralCombos, checkSemisimpleSums_iff Gs hc hw]; split_ifs with h
    · exact ⟨fun hm => by rcases List.mem_singleton.mp hm with rfl; exact ⟨rfl, .nil _, by simp, by simp [IsChiralDynkinSpec], fun i => by simpa [toSemisimpleSpec, nonAbelianCubicSum] using h.1 i, fun i hW => by simpa [toSemisimpleSpec, wittenGlobalCount] using h.2 i hW⟩,
        fun ⟨hl, _⟩ => by rw [List.length_eq_zero_iff.mp hl]; simp⟩
    · exact ⟨fun hm => (List.not_mem_nil hm).elim, fun ⟨hl, _, _, _, hc0, hw0⟩ => False.elim <| by rw [List.length_eq_zero_iff.mp hl] at hc0 hw0; exact h ⟨fun i => by simpa [toSemisimpleSpec, nonAbelianCubicSum] using hc0 i, fun i hW => by simpa [toSemisimpleSpec, wittenGlobalCount] using hw0 i hW⟩⟩
  | succ k ih =>
    intro es; induction es with
    | nil => intro _ _ _ _ _ _ ds; simp only [enumChiralCombos, enumChiralCombosGo, List.not_mem_nil, false_iff, not_and]; intro hl hsub; cases ds with | nil => simp at hl | cons _ _ => cases hsub
    | cons e rest ihR =>
      intro hes forb cAcc wAcc hc hw ds
      have he := hes e (by simp); have hrest : ∀ x ∈ rest, x = mkCachedRep Gs x.dynkin ∧ x.dynkin.length = Gs.length ∧ x.dynkin ≠ x.conj := fun x hx => hes x (by simp [hx])
      have hec : e.cubics.length = Gs.length := by rw [he.1]; simp [mkCachedRep]
      have hew : e.wittens.length = Gs.length := by rw [he.1]; simp [mkCachedRep]
      have hc' : (vecAdd cAcc e.cubics).length = Gs.length := by simp [vecAdd, hc, hec]
      have hw' : (vecAdd wAcc e.wittens).length = Gs.length := by simp [vecAdd, hw, hew]
      have hconj_e : e.conj = conjProductDynkin Gs e.dynkin := by rw [he.1]; rfl
      have he_c : ∀ i : Fin Gs.length, (vecAdd cAcc e.cubics)[i.1]'(hc'.symm ▸ i.isLt) = cAcc[i.1]'(hc.symm ▸ i.isLt) + repCubicAnomaly Gs[i] (productWeight Gs e.dynkin i) * otherDim ⟨Gs, 0⟩ (productWeight Gs e.dynkin) i := fun i => by simp only [vecAdd, List.getElem_zipWith]; congr 1; rw [List.getElem_of_eq (congrArg CachedRep.cubics he.1)]; simp [mkCachedRep]
      have he_w : ∀ i : Fin Gs.length, (vecAdd wAcc e.wittens)[i.1]'(hw'.symm ▸ i.isLt) = wAcc[i.1]'(hw.symm ▸ i.isLt) + if repWittenParity Gs[i] (productWeight Gs e.dynkin i) then otherDim ⟨Gs, 0⟩ (productWeight Gs e.dynkin) i else 0 := fun i => by simp only [vecAdd, List.getElem_zipWith]; congr 1; rw [List.getElem_of_eq (congrArg CachedRep.wittens he.1)]; simp [mkCachedRep]
      have ih1 := ih (e :: rest) hes (e.conj :: forb) (vecAdd cAcc e.cubics) (vecAdd wAcc e.wittens) hc' hw'; have ih2 := ihR hrest forb cAcc wAcc hc hw ds
      simp only [enumChiralCombos, enumChiralCombosGo, List.mem_append, List.contains_eq_mem, decide_eq_true_eq] at ih2 ⊢; rw [ih2]; constructor
      · rintro (hleft | ⟨hl, hsub, hfb, hch, hc0, hw0⟩)
        · split_ifs at hleft with hforb; · simp at hleft
          rcases List.mem_map.mp hleft with ⟨tail, htail, rfl⟩; obtain ⟨htl, htsub, htforb, htch, htc, htw⟩ := (ih1 tail).mp htail
          refine ⟨by simp [htl], .keep htsub, fun d hd => (List.mem_cons.mp hd).elim (· ▸ hforb) fun hm hf => htforb d hm (List.mem_cons_of_mem _ hf), fun d₁ h₁ d₂ h₂ => ?_,
            fun i => by have := htc i; rw [he_c i] at this; simp only [toSemisimpleSpec, List.map_cons, nonAbelianCubicSum, List.sum_cons] at this ⊢; linarith,
            fun i hW => by have := htw i hW; rw [he_w i] at this; simp only [toSemisimpleSpec, List.map_cons, wittenGlobalCount, List.sum_cons] at this ⊢; convert this using 2; ring⟩
          rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
          · exact hconj_e ▸ he.2.2
          · intro hcEq; exact htforb d₂ h₂' (List.mem_cons.mpr (Or.inl (hcEq.trans hconj_e.symm)))
          · intro hcEq; rcases List.mem_map.mp (isWeakSubseq_mem htsub d₁ h₁') with ⟨c, hc, rfl⟩; exact htforb c.dynkin h₁' (List.mem_cons.mpr (Or.inl (by rw [hconj_e, hcEq, conjProductDynkin_invol Gs c.dynkin (hes c hc).2.1])))
          · exact htch d₁ h₁' d₂ h₂'
        · exact ⟨hl, .skip hsub, hfb, hch, hc0, hw0⟩
      · rintro ⟨hl, hsub, hfb, hch, hc0, hw0⟩; cases hsub with
        | nil => simp at hl
        | keep htsub =>
          refine Or.inl ?_; have hna : e.dynkin ∉ forb := hfb e.dynkin (by simp); simp only [hna, ↓reduceIte, List.mem_map]
          exact ⟨_, (ih1 _).mpr ⟨by simpa using hl, htsub, fun d hd hm => (List.mem_cons.mp hm).elim (fun h => hch e.dynkin (by simp) d (by simp [hd]) (h.trans hconj_e)) (hfb d (by simp [hd])),
            fun d₁ h₁ d₂ h₂ => hch d₁ (by simp [h₁]) d₂ (by simp [h₂]),
            fun i => by have := hc0 i; rw [he_c i]; simp only [toSemisimpleSpec, List.map_cons, nonAbelianCubicSum, List.sum_cons] at this ⊢; linarith,
            fun i hW => by have := hw0 i hW; rw [he_w i]; simp only [toSemisimpleSpec, List.map_cons, wittenGlobalCount, List.sum_cons] at this ⊢; convert this using 2; ring⟩, rfl⟩
        | skip htail_es => exact Or.inr ⟨hl, htail_es, hfb, hch, hc0, hw0⟩

private lemma isReductiveAnomalyFree_semisimple_iff (Gs : List SimpleFactor) (spec : List (ChiralMultiplet ⟨Gs, 0⟩)) :
    IsReductiveAnomalyFree ⟨Gs, 0⟩ spec ↔ (∀ i : Fin Gs.length, nonAbelianCubicSum ⟨Gs, 0⟩ spec i = 0) ∧
      (∀ i : Fin Gs.length, Gs[i].hasWittenAnomaly = true → isEvenInt (wittenGlobalCount ⟨Gs, 0⟩ spec i) = true) :=
  ⟨fun ⟨h1, _, _, _, h5⟩ => ⟨h1, h5⟩, fun ⟨h1, h5⟩ => ⟨h1, fun _ a => a.elim0, fun a => a.elim0, fun a => a.elim0, h5⟩⟩
private lemma isReductiveAnomalyFree_semisimple_perm {Gs : List SimpleFactor} {s₁ s₂ : List (ChiralMultiplet ⟨Gs, 0⟩)} (hp : s₁.Perm s₂) :
    IsReductiveAnomalyFree ⟨Gs, 0⟩ s₁ ↔ IsReductiveAnomalyFree ⟨Gs, 0⟩ s₂ := by simp only [isReductiveAnomalyFree_semisimple_iff, nonAbelianCubicSum, wittenGlobalCount, (hp.map _).sum_eq]
/-- Soundness and completeness (up to multiplet permutation) of `enumerateSemisimpleChiralExact`. -/
theorem enumerateSemisimpleChiralExact_sound_complete (Gs : List SimpleFactor) (D m : ℕ) :
    (∀ ds ∈ enumerateSemisimpleChiralExact Gs D m, ds.length = m ∧
      (∀ d ∈ ds, d.length = Gs.length ∧ (∀ i : Fin Gs.length, Gs[i].isValid = true ∧ (d.getD i.1 []).length = factorRank Gs[i]) ∧ productDim Gs (productWeight Gs d) ≤ (D : ℚ)) ∧
      IsChiralDynkinSpec Gs ds ∧ IsReductiveAnomalyFree ⟨Gs, 0⟩ (toSemisimpleSpec Gs ds)) ∧
    (∀ ds : List (List (List ℕ)), ds.length = m →
      (∀ d ∈ ds, d.length = Gs.length ∧ (∀ i : Fin Gs.length, Gs[i].isValid = true ∧ (d.getD i.1 []).length = factorRank Gs[i]) ∧ productDim Gs (productWeight Gs d) ≤ (D : ℚ)) →
      IsChiralDynkinSpec Gs ds → IsReductiveAnomalyFree ⟨Gs, 0⟩ (toSemisimpleSpec Gs ds) → ∃ ds' ∈ enumerateSemisimpleChiralExact Gs D m, ds'.Perm ds) := by
  have hpool : ∀ e ∈ chiralPool Gs D, e = mkCachedRep Gs e.dynkin ∧ e.dynkin.length = Gs.length ∧ e.dynkin ≠ e.conj := fun e he => by
    rcases List.mem_map.mp he with ⟨d, hd, rfl⟩; have hm := List.mem_filter.mp hd; exact ⟨rfl, ((mem_enumerateProductDynkinAux_iff Gs D Nat.one_pos d).mp hm.1).1, of_decide_eq_true hm.2⟩
  have hmap : (chiralPool Gs D).map CachedRep.dynkin = (enumerateProductDynkinUpToDim Gs D).filter fun d => decide (d ≠ conjProductDynkin Gs d) := by simp [chiralPool, List.map_map, Function.comp_def, mkCachedRep]
  have hiff := mem_enumChiralCombos_iff Gs m (chiralPool Gs D) hpool [] (List.replicate Gs.length 0) (List.replicate Gs.length 0) List.length_replicate List.length_replicate
  refine ⟨fun ds hds => ?_, fun ds hlen hdom hch hAF => ?_⟩
  · obtain ⟨hl, hsub, _, hch, hc0, hw0⟩ := (hiff ds).mp hds
    refine ⟨hl, fun d hd => ?_, hch, (isReductiveAnomalyFree_semisimple_iff Gs _).mpr ⟨fun i => by have := hc0 i; rwa [List.getElem_replicate, zero_add] at this, fun i hW => by have := hw0 i hW; rwa [List.getElem_replicate, zero_add] at this⟩⟩
    have hm := isWeakSubseq_mem hsub d hd; rw [hmap, List.mem_filter] at hm; simpa [enumerateProductDynkinUpToDim, mem_enumerateProductDynkinAux_iff Gs D Nat.one_pos] using hm.1
  · obtain ⟨ds', hperm, hsub⟩ := exists_perm_isWeakSubseq ((chiralPool Gs D).map CachedRep.dynkin) ds fun d hd => by rw [hmap, List.mem_filter, decide_eq_true_eq]; exact ⟨(mem_enumerateProductDynkinAux_iff Gs D Nat.one_pos d).mpr (by simpa using hdom d hd), hch d hd d hd⟩
    obtain ⟨hc0, hw0⟩ := (isReductiveAnomalyFree_semisimple_iff Gs _).mp ((isReductiveAnomalyFree_semisimple_perm (hperm.map _)).mpr hAF)
    exact ⟨ds', (hiff ds').mpr ⟨hperm.length_eq.trans hlen, hsub, by simp, fun d₁ h₁ d₂ h₂ => hch d₁ (hperm.subset h₁) d₂ (hperm.subset h₂), fun i => by rw [List.getElem_replicate, zero_add]; exact hc0 i, fun i hW => by rw [List.getElem_replicate, zero_add]; exact hw0 i hW⟩, hperm⟩
/-- Soundness and completeness (up to multiplet permutation) of `enumerateSemisimpleSpectraUpToDim`. -/
theorem enumerateSemisimpleSpectraUpToDim_sound_complete (Gs : List SimpleFactor) (D K : ℕ) :
    (∀ spec ∈ enumerateSemisimpleSpectraUpToDim Gs D K, 1 ≤ spec.length ∧ spec.length ≤ K ∧
      (∀ f ∈ spec, (∀ i : Fin Gs.length, IsCanonicalSimpleDominantWeight Gs[i] (f.reps i)) ∧ productDim Gs f.reps ≤ (D : ℚ)) ∧ IsReductiveAnomalyFree ⟨Gs, 0⟩ spec) ∧
    (∀ ds : List (List (List ℕ)), 1 ≤ ds.length → ds.length ≤ K →
      (∀ d ∈ ds, d.length = Gs.length ∧ (∀ i : Fin Gs.length, Gs[i].isValid = true ∧ (d.getD i.1 []).length = factorRank Gs[i]) ∧ productDim Gs (productWeight Gs d) ≤ (D : ℚ)) →
      IsChiralDynkinSpec Gs ds → IsReductiveAnomalyFree ⟨Gs, 0⟩ (toSemisimpleSpec Gs ds) → ∃ spec' ∈ enumerateSemisimpleSpectraUpToDim Gs D K, spec'.Perm (toSemisimpleSpec Gs ds)) := by
  refine ⟨fun spec hspec => ?_, fun ds h1 hK hdom hch hAF => ?_⟩
  · rcases List.mem_map.mp hspec with ⟨ds, hds, rfl⟩; rcases List.mem_flatMap.mp hds with ⟨j, hj, hmem⟩; rw [List.mem_range] at hj
    obtain ⟨hlen, hdom, _, hAF⟩ := (enumerateSemisimpleChiralExact_sound_complete Gs D (j + 1)).1 ds hmem
    refine ⟨by simp [toSemisimpleSpec, hlen], by simp [toSemisimpleSpec, hlen]; omega, fun f hf => ?_, hAF⟩
    rcases List.mem_map.mp hf with ⟨d, hd, rfl⟩; exact ⟨fun i => ⟨((hdom d hd).2.1 i).1, d.getD i.1 [], ((hdom d hd).2.1 i).2, rfl⟩, (hdom d hd).2.2⟩
  · obtain ⟨ds', hds', hperm⟩ := (enumerateSemisimpleChiralExact_sound_complete Gs D ds.length).2 ds rfl hdom hch hAF
    exact ⟨toSemisimpleSpec Gs ds', List.mem_map.mpr ⟨ds', List.mem_flatMap.mpr ⟨ds.length - 1, List.mem_range.mpr (by omega), by rwa [show ds.length - 1 + 1 = ds.length by omega]⟩, rfl⟩, hperm.map _⟩

/-! ### 4. Kernel-Checked Automatic Product-Group Discoveries -/
/-- Standard Model non-Abelian sector `SU(3) × SU(2)` (`D ≤ 6`): discovers all 12 irreps with exact cubic anomalies and Witten parities. -/
theorem sm_nonabelian_discover_dim_le_six :
    let Gs : List SimpleFactor := [.su 3, .su 2]
    let expectedDynkin : List (List (List ℕ)) := [[[0, 0], [0]], [[0, 0], [1]], [[0, 0], [2]], [[0, 0], [3]], [[0, 0], [4]], [[0, 0], [5]], [[1, 0], [0]], [[1, 0], [1]], [[2, 0], [0]], [[0, 1], [0]], [[0, 1], [1]], [[0, 2], [0]]]
    enumerateProductDynkinUpToDim Gs 6 = expectedDynkin ∧ (enumerateProductRepsUpToDim Gs 6).length = 12 ∧
    (enumerateProductRepsUpToDim Gs 6).map (fun r => repCubicAnomaly (.su 3) (r 0)) = [0, 0, 0, 0, 0, 0, 1, 1, 7, -1, -1, -7] ∧
    (enumerateProductRepsUpToDim Gs 6).map (fun r => repWittenParity (.su 2) (r 1)) = [false, true, false, false, false, true, false, true, false, false, true, false] ∧
    (∀ r : Fin 2 → HighestWeight, (∀ i : Fin 2, IsCanonicalSimpleDominantWeight Gs[i] (r i)) ∧ productDim Gs r ≤ 6 ↔ r ∈ enumerateProductRepsUpToDim Gs 6) :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel, fun r => (mem_enumerateProductRepsUpToDim_iff [.su 3, .su 2] 6 r).symm⟩
/-- Pati–Salam `SU(4) × SU(2)_L × SU(2)_R` (`D ≤ 8`): discovers all 27 irreps and proves chiral anomaly + Witten cancellation (`≤ 2` multiplets) uniquely forces `(4, 2, 1) ⊕ (4̄, 1, 2)` (`dim = 16`, up to `L ↔ R`). -/
theorem patiSalam_discover_dim_le_eight :
    let Gs : List SimpleFactor := [.su 4, .su 2, .su 2]
    let dQ : List (List ℕ) := [[1, 0, 0], [1], [0]]; let dQc : List (List ℕ) := [[0, 0, 1], [0], [1]]; let dL : List (List ℕ) := [[1, 0, 0], [0], [1]]; let dLc : List (List ℕ) := [[0, 0, 1], [1], [0]]
    (enumerateProductRepsUpToDim Gs 8).length = 27 ∧ enumerateSemisimpleChiralExact Gs 8 1 = [] ∧ enumerateSemisimpleChiralExact Gs 8 2 = [[dL, dLc], [dQ, dQc]] ∧
    (enumerateSemisimpleSpectraUpToDim Gs 8 2).length = 2 ∧ productDim Gs (productWeight Gs dQ) + productDim Gs (productWeight Gs dQc) = 16 ∧ IsReductiveAnomalyFree ⟨Gs, 0⟩ (toSemisimpleSpec Gs [dQ, dQc]) ∧
    (∀ ds : List (List (List ℕ)), 1 ≤ ds.length → ds.length ≤ 2 →
      (∀ d ∈ ds, d.length = 3 ∧ (∀ i : Fin 3, Gs[i].isValid = true ∧ (d.getD i.1 []).length = factorRank Gs[i]) ∧ productDim Gs (productWeight Gs d) ≤ 8) →
      IsChiralDynkinSpec Gs ds → IsReductiveAnomalyFree ⟨Gs, 0⟩ (toSemisimpleSpec Gs ds) →
      (toSemisimpleSpec Gs ds).Perm (toSemisimpleSpec Gs [dL, dLc]) ∨ (toSemisimpleSpec Gs ds).Perm (toSemisimpleSpec Gs [dQ, dQc])) := by
  intro Gs dQ dQc dL dLc; have h1 : enumerateSemisimpleChiralExact Gs 8 1 = [] := by decide +kernel
  have h2 : enumerateSemisimpleChiralExact Gs 8 2 = [[dL, dLc], [dQ, dQc]] := by decide +kernel
  refine ⟨by decide, h1, h2, by simp [enumerateSemisimpleSpectraUpToDim, List.range_succ, h1, h2], by decide +kernel, by decide +kernel, fun ds hlen1 hlen2 hdom hch hAF => ?_⟩
  obtain ⟨spec', hmem, hperm⟩ := (enumerateSemisimpleSpectraUpToDim_sound_complete Gs 8 2).2 ds hlen1 hlen2 hdom hch hAF
  simp only [enumerateSemisimpleSpectraUpToDim, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, h2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl; exact Or.inl hperm.symm; exact Or.inr hperm.symm
/-- Trinification `SU(3)³` (`D ≤ 9`): discovers all 28 irreps, rules out `1`- and `2`-multiplet chiral spectra, and discovers the exact 8-element `ℤ₂³` orbit of `(3, 3̄, 1) ⊕ (3̄, 1, 3) ⊕ (1, 3, 3̄)` (`dim = 27`). -/
theorem trinification_discover_dim_le_nine :
    let Gs : List SimpleFactor := [.su 3, .su 3, .su 3]; let d1 : List (List ℕ) := [[1, 0], [0, 1], [0, 0]]; let d2 : List (List ℕ) := [[0, 1], [0, 0], [1, 0]]; let d3 : List (List ℕ) := [[0, 0], [1, 0], [0, 1]]
    (enumerateProductRepsUpToDim Gs 9).length = 28 ∧ (enumerateSemisimpleChiralExact Gs 9 1).length = 0 ∧ (enumerateSemisimpleChiralExact Gs 9 2).length = 0 ∧
    (enumerateSemisimpleSpectraUpToDim Gs 9 3).length = 8 ∧ [d3, d1, d2] ∈ enumerateSemisimpleChiralExact Gs 9 3 ∧
    productDim Gs (productWeight Gs d1) + productDim Gs (productWeight Gs d2) + productDim Gs (productWeight Gs d3) = 27 ∧ IsReductiveAnomalyFree ⟨Gs, 0⟩ (toSemisimpleSpec Gs [d1, d2, d3]) :=
  ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
/-- Mixed classical products `Sp(4) × SU(2)` (`D ≤ 8`) and `SO(10) × SU(2)` (`D ≤ 32`): bounded product irreps and exact Witten `π₄` parity filtering across both factors. -/
theorem mixed_classical_products_witten_discovery :
    let Gsp : List SimpleFactor := [.sp 2, .su 2]; let Gso : List SimpleFactor := [.so 10, .su 2]
    let sp4x2 := productWeight Gsp [[1, 0], [1]]; let sp4x1 := productWeight Gsp [[1, 0], [0]]; let sp1x2 := productWeight Gsp [[0, 0], [1]]; let so16x2 := productWeight Gso [[0, 0, 0, 1, 0], [1]]
    (enumerateProductRepsUpToDim Gsp 8).length = 11 ∧ ((enumerateProductRepsUpToDim Gsp 8).filter fun r => decide (IsReductiveAnomalyFree ⟨Gsp, 0⟩ [⟨r, Fin.elim0⟩])).length = 8 ∧
    sp4x2 ∈ enumerateProductRepsUpToDim Gsp 8 ∧ IsReductiveAnomalyFree ⟨Gsp, 0⟩ [⟨sp4x2, Fin.elim0⟩] ∧ ¬ IsReductiveAnomalyFree ⟨Gsp, 0⟩ [⟨sp4x1, Fin.elim0⟩] ∧ ¬ IsReductiveAnomalyFree ⟨Gsp, 0⟩ [⟨sp1x2, Fin.elim0⟩] ∧
    (enumerateProductRepsUpToDim Gso 32).length = 39 ∧ so16x2 ∈ enumerateProductRepsUpToDim Gso 32 ∧ productDim Gso so16x2 = 32 ∧ IsReductiveAnomalyFree ⟨Gso, 0⟩ [⟨so16x2, Fin.elim0⟩] := by
  intro Gsp Gso sp4x2 sp4x1 sp1x2 so16x2
  refine ⟨by decide, by decide +kernel, (mem_enumerateProductRepsUpToDim_iff Gsp 8 sp4x2).mpr ⟨fun i => by fin_cases i <;> exact ⟨rfl, _, rfl, rfl⟩, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, (mem_enumerateProductRepsUpToDim_iff Gso 32 so16x2).mpr ⟨fun i => by fin_cases i <;> exact ⟨rfl, _, rfl, rfl⟩, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
end EverythingIsALie.Translators.ReductiveBoundedEnumerator
