/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.IsKillingSimpleIdealReduction
import EverythingIsALie.Lie.Anomalies.UniversalCartan3Cocycle

/-!
# Automorphism Invariance of `killingForm` & `cartan3CocycleK`, Simple-Ideal Permutation Action & `Aut(sl₃ × sl₂) ≃* Aut(sl₃) × Aut(sl₂)`

1. `lieEquivAutGroup`, `ad_conj_lieEquiv`, `killingForm_aut_invariant`, `cartan3CocycleK_aut_invariant`.
2. `mapIdeal`, `mapIdeal_orderIso`, `mapIdeal_finrank`, `mapIdeal_killingOrthIdeal`, `autSimpleIdealPerm`,
   nilpotent inner automorphisms `nilpExpAd`, `nilpExpAd_fixes_ideal`, `innerAutSubgroup_le_ker_autSimpleIdealPerm`.
3. `prodAutEquivOfFinrankNe`; outer Left–Right parity swap `sl2_prod_sl2_swap_is_outer` (`so(4) ≅ sl₂ × sl₂`);
   and SM non-Abelian factor rigidity `sl3_isSimple_rat`, `sm_sl3_prod_sl2_aut_splits`, `smNonAbelianAutEquiv`.
-/

namespace EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Automorphism Group Structure & Universal Invariance of `killingForm` & `cartan3CocycleK` -/

section AutInvariance
instance lieEquivAutGroup {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] : Group (L ≃ₗ⁅R⁆ L) where
  one := LieEquiv.refl; mul σ τ := τ.trans σ; inv σ := σ.symm
  mul_assoc _ _ _ := LieEquiv.ext fun _ => rfl; one_mul _ := LieEquiv.ext fun _ => rfl
  mul_one _ := LieEquiv.ext fun _ => rfl; inv_mul_cancel σ := LieEquiv.ext fun x => σ.symm_apply_apply x
@[simp] theorem lieEquiv_one_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (x : L) : (1 : L ≃ₗ⁅R⁆ L) x = x := rfl
@[simp] theorem lieEquiv_mul_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (σ τ : L ≃ₗ⁅R⁆ L) (x : L) : (σ * τ) x = σ (τ x) := rfl
@[simp] theorem lieEquiv_inv_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (σ : L ≃ₗ⁅R⁆ L) (x : L) : σ⁻¹ x = σ.symm x := rfl
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
theorem ad_conj_lieEquiv (σ : L ≃ₗ⁅K⁆ L) (x : L) : LieAlgebra.ad K L (σ x) = σ.toLinearEquiv.conj (LieAlgebra.ad K L x) := by
  ext y; change ⁅σ x, y⁆ = σ ⁅x, σ.symm y⁆; rw [σ.map_lie, σ.apply_symm_apply]
/-- **Universal Automorphism Invariance of the Killing Form:** `κ(σ x, σ y) = κ(x, y)`. -/
theorem killingForm_aut_invariant (σ : L ≃ₗ⁅K⁆ L) (x y : L) : killingForm K L (σ x) (σ y) = killingForm K L x y := by
  rw [killingForm_apply_apply, killingForm_apply_apply, ad_conj_lieEquiv σ x, ad_conj_lieEquiv σ y, ← LinearEquiv.conj_comp, LinearMap.trace_conj']
/-- **Universal Automorphism Invariance of the Cartan 3-Cocycle:** `ω₃(σ x, σ y, σ z) = ω₃(x, y, z)`. -/
theorem cartan3CocycleK_aut_invariant (σ : L ≃ₗ⁅K⁆ L) (x y z : L) :
    cartan3CocycleK (K := K) (σ x) (σ y) (σ z) = cartan3CocycleK (K := K) x y z := by
  unfold cartan3CocycleK; rw [← σ.map_lie, killingForm_aut_invariant]
end AutInvariance

/-! ### 2. Automorphism Action on Ideals, `SimpleIdealK`, & Inner Automorphism Fixation -/

section IdealActionAndInnerFixation
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Image of a Lie ideal `I` under an automorphism `σ : L ≃ₗ⁅K⁆ L`. -/
def mapIdeal (σ : L ≃ₗ⁅K⁆ L) (I : LieIdeal K L) : LieIdeal K L where
  toSubmodule := I.toSubmodule.map σ.toLinearEquiv.toLinearMap
  lie_mem := by
    rintro x _ ⟨y, hy, rfl⟩
    exact ⟨⁅σ.symm x, y⁆, lie_mem_right K L I (σ.symm x) y hy, by
      change σ ⁅σ.symm x, y⁆ = ⁅x, σ y⁆; rw [σ.map_lie, σ.apply_symm_apply]⟩

@[simp] theorem mem_mapIdeal_iff (σ : L ≃ₗ⁅K⁆ L) (I : LieIdeal K L) {y : L} : y ∈ mapIdeal σ I ↔ σ.symm y ∈ I :=
  ⟨fun ⟨x, hx, h⟩ => by change σ x = y at h; rwa [← h, σ.symm_apply_apply], fun h => ⟨σ.symm y, h, σ.apply_symm_apply y⟩⟩
theorem mem_mapIdeal_of_mem (σ : L ≃ₗ⁅K⁆ L) {I : LieIdeal K L} {x : L} (hx : x ∈ I) : σ x ∈ mapIdeal σ I :=
  (mem_mapIdeal_iff σ I).mpr (by simpa using hx)
@[simp] theorem mapIdeal_one (I : LieIdeal K L) : mapIdeal (1 : L ≃ₗ⁅K⁆ L) I = I := by ext y; rw [mem_mapIdeal_iff]; rfl
@[simp] theorem mapIdeal_mul (σ τ : L ≃ₗ⁅K⁆ L) (I : LieIdeal K L) : mapIdeal (σ * τ) I = mapIdeal σ (mapIdeal τ I) := by
  ext y; simp only [mem_mapIdeal_iff]; rfl

/-- Automorphism action on `LieIdeal K L` as an order isomorphism. -/
def mapIdeal_orderIso (σ : L ≃ₗ⁅K⁆ L) : LieIdeal K L ≃o LieIdeal K L where
  toFun := mapIdeal σ; invFun := mapIdeal σ.symm
  left_inv I := by ext y; simp
  right_inv I := by ext y; simp
  map_rel_iff' {I J} :=
    ⟨fun h x hx => by simpa using (mem_mapIdeal_iff σ J).mp (h (mem_mapIdeal_of_mem σ hx)),
     fun h y hy => (mem_mapIdeal_iff σ J).mpr (h ((mem_mapIdeal_iff σ I).mp hy))⟩

@[simp] theorem mapIdeal_bot (σ : L ≃ₗ⁅K⁆ L) : mapIdeal σ (⊥ : LieIdeal K L) = ⊥ := (mapIdeal_orderIso σ).map_bot
@[simp] theorem mapIdeal_top (σ : L ≃ₗ⁅K⁆ L) : mapIdeal σ (⊤ : LieIdeal K L) = ⊤ := (mapIdeal_orderIso σ).map_top
theorem mapIdeal_isAtom_iff (σ : L ≃ₗ⁅K⁆ L) (I : LieIdeal K L) : IsAtom (mapIdeal σ I) ↔ IsAtom I := (mapIdeal_orderIso σ).isAtom_iff I
def mapIdeal_lieEquiv (σ : L ≃ₗ⁅K⁆ L) (I : LieIdeal K L) : I ≃ₗ⁅K⁆ mapIdeal σ I where
  toFun x := ⟨σ x.1, mem_mapIdeal_of_mem σ x.2⟩; invFun y := ⟨σ.symm y.1, (mem_mapIdeal_iff σ I).mp y.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1); right_inv y := Subtype.ext (σ.apply_symm_apply y.1)
  map_add' _ _ := Subtype.ext (map_add σ _ _); map_smul' _ _ := Subtype.ext (map_smul σ _ _); map_lie' := Subtype.ext (σ.map_lie _ _)
theorem mapIdeal_finrank (σ : L ≃ₗ⁅K⁆ L) (I : LieIdeal K L) : Module.finrank K (mapIdeal σ I) = Module.finrank K I :=
  (mapIdeal_lieEquiv σ I).toLinearEquiv.finrank_eq.symm
/-- Automorphisms commute with Killing-orthogonal complements: `σ(I⊥) = (σ I)⊥`. -/
theorem mapIdeal_killingOrthIdeal (σ : L ≃ₗ⁅K⁆ L) (I : LieIdeal K L) :
    mapIdeal σ (killingOrthIdeal I) = killingOrthIdeal (mapIdeal σ I) := by
  ext y; rw [mem_mapIdeal_iff, mem_killingOrthIdeal_iff, mem_killingOrthIdeal_iff]
  refine ⟨fun h z hz => ?_, fun h x hx => ?_⟩
  · rw [← killingForm_aut_invariant σ.symm y z]; exact h (σ.symm z) ((mem_mapIdeal_iff σ I).mp hz)
  · rw [← killingForm_aut_invariant σ (σ.symm y) x, σ.apply_symm_apply]; exact h (σ x) (mem_mapIdeal_of_mem σ hx)
/-- Canonical group homomorphism permuting the simple ideals `SimpleIdealK K L` of `L`. -/
def autSimpleIdealPerm : (L ≃ₗ⁅K⁆ L) →* Equiv.Perm (SimpleIdealK K L) where
  toFun σ :=
    { toFun := fun I => ⟨mapIdeal σ I.1, (mapIdeal_isAtom_iff σ I.1).mpr I.2⟩
      invFun := fun I => ⟨mapIdeal σ.symm I.1, (mapIdeal_isAtom_iff σ.symm I.1).mpr I.2⟩
      left_inv := fun I => Subtype.ext (by ext y; simp)
      right_inv := fun I => Subtype.ext (by ext y; simp) }
  map_one' := Equiv.ext fun I => Subtype.ext (mapIdeal_one I.1)
  map_mul' σ τ := Equiv.ext fun I => Subtype.ext (mapIdeal_mul σ τ I.1)
@[simp] theorem autSimpleIdealPerm_apply_val (σ : L ≃ₗ⁅K⁆ L) (I : SimpleIdealK K L) : (autSimpleIdealPerm σ I).1 = mapIdeal σ I.1 := rfl
theorem autSimpleIdealPerm_finrank (σ : L ≃ₗ⁅K⁆ L) (I : SimpleIdealK K L) :
    Module.finrank K (autSimpleIdealPerm σ I).1 = Module.finrank K I.1 := mapIdeal_finrank σ I.1

/-! #### Nilpotent Inner Automorphisms `exp(ad z)` Fix Every Ideal -/

private theorem ad_pow_succ_apply (z x : L) (k : ℕ) : ((LieAlgebra.ad K L z) ^ (k + 1)) x = ⁅z, ((LieAlgebra.ad K L z) ^ k) x⁆ := by
  rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
private theorem ad_pow_eq_zero_of_ge {z : L} {n m : ℕ} (hn : (LieAlgebra.ad K L z) ^ n = 0) (hm : n ≤ m) :
    (LieAlgebra.ad K L z) ^ m = 0 := by rw [← Nat.add_sub_of_le hm, pow_add, hn, zero_mul]
private theorem lie_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : L) (f : ι → L) : ⁅z, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅z, f i⁆ :=
  Finset.induction_on s (by simp) fun a s ha ih => by rw [Finset.sum_insert ha, Finset.sum_insert ha, lie_add, ih]
private theorem finset_sum_lie {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → L) (y : L) : ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ :=
  Finset.induction_on s (by simp) fun a s ha ih => by rw [Finset.sum_insert ha, Finset.sum_insert ha, add_lie, ih]

private theorem ad_pow_lie_leibniz (z x y : L) : ∀ k : ℕ,
    ((LieAlgebra.ad K L z) ^ k) ⁅x, y⁆ =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : K) • ⁅((LieAlgebra.ad K L z) ^ j) x, ((LieAlgebra.ad K L z) ^ (k - j)) y⁆
  | 0 => by simp
  | k + 1 => by
    rw [ad_pow_succ_apply, ad_pow_lie_leibniz z x y k, lie_finset_sum,
      Finset.sum_congr rfl fun j _ => by rw [lie_smul, leibniz_lie, ← ad_pow_succ_apply, ← ad_pow_succ_apply, smul_add],
      Finset.sum_add_distrib]
    let f : ℕ → ℕ → L := fun i j => ⁅((LieAlgebra.ad K L z) ^ i) x, ((LieAlgebra.ad K L z) ^ j) y⁆
    have hA : ∑ j ∈ Finset.range (k + 1), (k.choose j : K) • f (j + 1) (k - j) =
        (∑ j ∈ Finset.range k, (k.choose j : K) • f (j + 1) (k + 1 - (j + 1))) + f (k + 1) 0 := by
      rw [Finset.sum_range_succ]; simp only [Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_self]
      exact congrArg (· + f (k + 1) 0) (Finset.sum_congr rfl fun j _ => by rw [Nat.succ_sub_succ_eq_sub])
    have hB : ∑ j ∈ Finset.range (k + 1), (k.choose j : K) • f j (k - j + 1) =
        f 0 (k + 1) + ∑ j ∈ Finset.range k, (k.choose (j + 1) : K) • f (j + 1) (k + 1 - (j + 1)) := by
      rw [Finset.sum_range_succ']; simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero]; rw [add_comm]
      exact congrArg (f 0 (k + 1) + ·) (Finset.sum_congr rfl fun j hj => by have := Finset.mem_range.mp hj; rw [show k - (j + 1) + 1 = k + 1 - (j + 1) by omega])
    change (∑ j ∈ Finset.range (k + 1), (k.choose j : K) • f (j + 1) (k - j)) + (∑ j ∈ Finset.range (k + 1), (k.choose j : K) • f j (k - j + 1)) =
      ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : K) • f j (k + 1 - j)
    rw [hA, hB, Finset.sum_range_succ' (fun j => ((k + 1).choose j : K) • f j (k + 1 - j)) (k + 1),
      Finset.sum_range_succ (fun j => ((k + 1).choose (j + 1) : K) • f (j + 1) (k + 1 - (j + 1))) k]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_zero, Nat.sub_self]
    rw [← show (∑ j ∈ Finset.range k, (k.choose j : K) • f (j + 1) (k + 1 - (j + 1))) + (∑ j ∈ Finset.range k, (k.choose (j + 1) : K) • f (j + 1) (k + 1 - (j + 1))) =
        ∑ j ∈ Finset.range k, ((k + 1).choose (j + 1) : K) • f (j + 1) (k + 1 - (j + 1)) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, ← Nat.cast_add, Nat.choose_succ_succ]]; abel

private theorem sum_square_eq_sum_antidiag {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → M)
    (hzero : ∀ i j, n ≤ i ∨ n ≤ j → F i j = 0) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j) = ∑ m ∈ Finset.range (2 * n), ∑ i ∈ Finset.range (m + 1), F i (m - i) := by
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range (2 * n)).sigma (fun m => Finset.range (m + 1))
  let S' := S.filter (fun q => q.2 < n ∧ q.1 - q.2 < n)
  have hS : (∑ m ∈ Finset.range (2 * n), ∑ i ∈ Finset.range (m + 1), F i (m - i)) = ∑ q ∈ S', F q.2 (q.1 - q.2) :=
    (Finset.sum_sigma _ _ (fun q => F q.2 (q.1 - q.2))).symm.trans (Finset.sum_subset (Finset.filter_subset _ S) fun q hq hq' => by
      simp only [Finset.mem_filter, not_and_or, not_lt] at hq'; exact hzero q.2 (q.1 - q.2) (hq'.resolve_left (not_not.mpr hq))).symm
  rw [hS, ← Finset.sum_product']
  exact Finset.sum_nbij' (fun p => ⟨p.1 + p.2, p.1⟩) (fun q => (q.2, q.1 - q.2))
    (fun p hp => by simp only [Finset.mem_product, Finset.mem_range] at hp; simp only [S', S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]; omega)
    (fun q hq => by simp only [S', Finset.mem_filter] at hq; simp only [Finset.mem_product, Finset.mem_range]; exact hq.2)
    (fun _ _ => Prod.ext rfl (Nat.add_sub_cancel_left _ _))
    (fun q hq => by simp only [S', S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq; exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
    (fun _ _ => by simp only [Nat.add_sub_cancel_left])

private theorem inv_fact_mul_inv_fact [CharZero K] {m i : ℕ} (hi : i ≤ m) :
    ((i.factorial : K)⁻¹ * ((m - i).factorial : K)⁻¹) = (m.factorial : K)⁻¹ * (m.choose i : K) := by
  have hm : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hi' : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hmi : ((m - i).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
  have hch : (m.choose i : K) * (i.factorial : K) * ((m - i).factorial : K) = (m.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  field_simp [hm, hi', hmi]; linear_combination -hch

noncomputable def nilpExpAdMap (z : L) (n : ℕ) : L →ₗ[K] L := ∑ k ∈ Finset.range n, (k.factorial : K)⁻¹ • (LieAlgebra.ad K L z) ^ k
theorem nilpExpAdMap_apply (z : L) (n : ℕ) (x : L) :
    nilpExpAdMap (K := K) z n x = ∑ k ∈ Finset.range n, (k.factorial : K)⁻¹ • ((LieAlgebra.ad K L z) ^ k) x := by
  simp [nilpExpAdMap, LinearMap.sum_apply, LinearMap.smul_apply]

theorem nilpExpAdMap_lie [CharZero K] {z : L} {n : ℕ} (hn : (LieAlgebra.ad K L z) ^ n = 0) (x y : L) :
    nilpExpAdMap (K := K) z n ⁅x, y⁆ = ⁅nilpExpAdMap (K := K) z n x, nilpExpAdMap (K := K) z n y⁆ := by
  rw [nilpExpAdMap_apply, nilpExpAdMap_apply, nilpExpAdMap_apply, finset_sum_lie]; simp_rw [lie_finset_sum, smul_lie, lie_smul, smul_smul]
  rw [sum_square_eq_sum_antidiag n (fun i j => ((i.factorial : K)⁻¹ * (j.factorial : K)⁻¹) • ⁅((LieAlgebra.ad K L z) ^ i) x, ((LieAlgebra.ad K L z) ^ j) y⁆)]
  · simp_rw [show ∀ m : ℕ, (∑ i ∈ Finset.range (m + 1), ((i.factorial : K)⁻¹ * ((m - i).factorial : K)⁻¹) •
        ⁅((LieAlgebra.ad K L z) ^ i) x, ((LieAlgebra.ad K L z) ^ (m - i)) y⁆) = (m.factorial : K)⁻¹ • ((LieAlgebra.ad K L z) ^ m) ⁅x, y⁆ from fun m => by
        rw [ad_pow_lie_leibniz, Finset.smul_sum]; exact Finset.sum_congr rfl fun i hi => by rw [smul_smul, inv_fact_mul_inv_fact (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]]
    exact Finset.sum_subset (Finset.range_mono (by omega : n ≤ 2 * n)) fun m _ hm => by
      rw [ad_pow_eq_zero_of_ge hn (not_lt.mp (by simpa [Finset.mem_range] using hm)), LinearMap.zero_apply, smul_zero]
  · rintro i j (hi | hj)
    · rw [ad_pow_eq_zero_of_ge hn hi, LinearMap.zero_apply, zero_lie, smul_zero]
    · rw [ad_pow_eq_zero_of_ge hn hj, LinearMap.zero_apply, lie_zero, smul_zero]

private theorem ad_neg_pow (z : L) (k : ℕ) : (LieAlgebra.ad K L (-z)) ^ k = (-1 : K) ^ k • (LieAlgebra.ad K L z) ^ k := by
  rw [map_neg, ← neg_one_smul K (LieAlgebra.ad K L z), smul_pow]

theorem nilpExpAdMap_mul_neg [CharZero K] {z : L} {n : ℕ} (hn : (LieAlgebra.ad K L z) ^ n = 0) :
    nilpExpAdMap (K := K) z n * nilpExpAdMap (K := K) (-z) n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [nilpExpAdMap, show (1 : Module.End K L) = 0 by simpa using hn]
  · unfold nilpExpAdMap; simp_rw [ad_neg_pow, smul_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
    rw [sum_square_eq_sum_antidiag n (fun i j => ((i.factorial : K)⁻¹ * ((j.factorial : K)⁻¹ * (-1 : K) ^ j)) • (LieAlgebra.ad K L z) ^ (i + j))]
    · simp_rw [show ∀ m : ℕ, (∑ i ∈ Finset.range (m + 1), ((i.factorial : K)⁻¹ * (((m - i).factorial : K)⁻¹ * (-1 : K) ^ (m - i))) •
          (LieAlgebra.ad K L z) ^ (i + (m - i))) = if m = 0 then 1 else 0 from fun m => by
        rcases m with _ | m
        · simp
        · rw [if_neg (Nat.succ_ne_zero m), Finset.sum_congr rfl fun i hi => by
            have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); rw [Nat.add_sub_of_le hle, ← mul_assoc, inv_fact_mul_inv_fact hle, mul_assoc],
            ← Finset.sum_smul, ← Finset.mul_sum, show (∑ i ∈ Finset.range (m + 2), ((m + 1).choose i : K) * (-1 : K) ^ (m + 1 - i)) = 0 from
            calc _ = ∑ i ∈ Finset.range (m + 2), (1 : K) ^ i * (-1 : K) ^ (m + 1 - i) * ((m + 1).choose i : K) := Finset.sum_congr rfl fun i _ => by rw [one_pow, one_mul, mul_comm]
              _ = (1 + (-1 : K)) ^ (m + 1) := (add_pow (1 : K) (-1 : K) (m + 1)).symm
              _ = 0 := by rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero m)], mul_zero, zero_smul]]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
    · intro i j hij; rw [ad_pow_eq_zero_of_ge hn (by omega : n ≤ i + j), smul_zero]

/-- Elementary inner automorphism `exp(ad z) : L ≃ₗ⁅K⁆ L` for any nilpotent `ad z`. -/
noncomputable def nilpExpAd [CharZero K] (z : L) (n : ℕ) (hn : (LieAlgebra.ad K L z) ^ n = 0) : L ≃ₗ⁅K⁆ L :=
  have hn' : (LieAlgebra.ad K L (-z)) ^ n = 0 := by rw [ad_neg_pow, hn, smul_zero]
  { toLinearMap := nilpExpAdMap z n, invFun := nilpExpAdMap (-z) n, map_lie' := fun {x y} => nilpExpAdMap_lie hn x y
    left_inv := fun x => by simpa [neg_neg] using LinearMap.congr_fun (nilpExpAdMap_mul_neg hn') x
    right_inv := fun x => LinearMap.congr_fun (nilpExpAdMap_mul_neg hn) x }

theorem ad_pow_mem_ideal (I : LieIdeal K L) (z : L) : ∀ (k : ℕ) {x : L}, x ∈ I → ((LieAlgebra.ad K L z) ^ k) x ∈ I
  | 0, _, hx => by simpa using hx
  | k + 1, x, hx => by rw [ad_pow_succ_apply]; exact lie_mem_right K L I z _ (ad_pow_mem_ideal I z k hx)
theorem nilpExpAd_mem_ideal [CharZero K] (I : LieIdeal K L) (z : L) (n : ℕ)
    (hn : (LieAlgebra.ad K L z) ^ n = 0) {x : L} (hx : x ∈ I) : nilpExpAd z n hn x ∈ I := by
  change nilpExpAdMap z n x ∈ I; rw [nilpExpAdMap_apply]
  exact Submodule.sum_mem I.toSubmodule fun k _ => I.smul_mem _ (ad_pow_mem_ideal I z k hx)
/-- **Inner Automorphism Fixation Theorem:** Every nilpotent `exp(ad z)` fixes EVERY ideal `I`. -/
theorem nilpExpAd_fixes_ideal [CharZero K] (I : LieIdeal K L) (z : L) (n : ℕ)
    (hn : (LieAlgebra.ad K L z) ^ n = 0) : mapIdeal (nilpExpAd z n hn) I = I := by
  have hn' : (LieAlgebra.ad K L (-z)) ^ n = 0 := by rw [ad_neg_pow, hn, smul_zero]
  ext y; rw [mem_mapIdeal_iff]
  exact ⟨fun hy => by simpa using nilpExpAd_mem_ideal I z n hn hy, fun hy => nilpExpAd_mem_ideal I (-z) n hn' hy⟩
def innerAutSubgroup (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] : Subgroup (L ≃ₗ⁅K⁆ L) :=
  Subgroup.closure { σ | ∃ (z : L) (n : ℕ) (hn : (LieAlgebra.ad K L z) ^ n = 0), σ = nilpExpAd z n hn }
theorem nilpExpAd_mem_ker_autSimpleIdealPerm [CharZero K] (z : L) (n : ℕ) (hn : (LieAlgebra.ad K L z) ^ n = 0) :
    autSimpleIdealPerm (nilpExpAd z n hn) = 1 := Equiv.ext fun I => Subtype.ext (nilpExpAd_fixes_ideal I.1 z n hn)
theorem innerAutSubgroup_le_ker_autSimpleIdealPerm [CharZero K] :
    innerAutSubgroup K L ≤ (autSimpleIdealPerm (K := K) (L := L)).ker := by
  rw [innerAutSubgroup, Subgroup.closure_le]; rintro σ ⟨z, n, hn, rfl⟩; exact nilpExpAd_mem_ker_autSimpleIdealPerm z n hn
end IdealActionAndInnerFixation

/-! ### 3. Product Factor Rigidity & Physical Dichotomy (`sl₂ × sl₂` vs. `sl₃ × sl₂`) -/

section ProductFactorRigidity
variable {K L₁ L₂ : Type*} [Field K] [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]

theorem finrank_fstIdeal : Module.finrank K (fstIdeal K L₁ L₂) = Module.finrank K L₁ :=
  (LinearEquiv.finrank_eq
    { toFun := fun x : L₁ => (⟨(x, 0), rfl⟩ : fstIdeal K L₁ L₂), invFun := fun p => p.1.1
      map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero 0).symm), map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (smul_zero _).symm)
      left_inv := fun _ => rfl, right_inv := fun p => Subtype.ext (Prod.ext rfl p.2.symm) }).symm
theorem finrank_sndIdeal : Module.finrank K (sndIdeal K L₁ L₂) = Module.finrank K L₂ :=
  (LinearEquiv.finrank_eq
    { toFun := fun y : L₂ => (⟨(0, y), rfl⟩ : sndIdeal K L₁ L₂), invFun := fun p => p.1.2
      map_add' := fun _ _ => Subtype.ext (Prod.ext (add_zero 0).symm rfl), map_smul' := fun _ _ => Subtype.ext (Prod.ext (smul_zero _).symm rfl)
      left_inv := fun _ => rfl, right_inv := fun p => Subtype.ext (Prod.ext p.2.symm rfl) }).symm
theorem prod_isAtom_iff_fst_or_snd [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    [LieAlgebra.IsKilling K L₁] [LieAlgebra.IsKilling K L₂] [LieAlgebra.IsSimple K L₁] [LieAlgebra.IsSimple K L₂]
    (I : LieIdeal K (L₁ × L₂)) : IsAtom I ↔ I = fstIdeal K L₁ L₂ ∨ I = sndIdeal K L₁ L₂ := by
  have h1 : IsAtom (fstIdeal K L₁ L₂) := isAtom_fstIdeal_of_isSimple
  have h2 : IsAtom (sndIdeal K L₁ L₂) := isAtom_sndIdeal_of_isSimple
  refine ⟨fun hI => ?_, fun h => h.elim (fun e => e ▸ h1) (fun e => e ▸ h2)⟩
  by_cases hEq : I = fstIdeal K L₁ L₂
  · exact Or.inl hEq
  · right; have hle : I ≤ sndIdeal K L₁ L₂ := by
      rw [← killingOrthIdeal_fstIdeal]
      exact isKilling_simpleIdeal_le_killingOrthIdeal (I := ⟨fstIdeal K L₁ L₂, h1⟩) (J := ⟨I, hI⟩) (fun h => hEq (congrArg Subtype.val h).symm)
    exact (h2.le_iff.mp hle).resolve_left hI.1
def prodCongrLieEquiv (σ₁ : L₁ ≃ₗ⁅K⁆ L₁) (σ₂ : L₂ ≃ₗ⁅K⁆ L₂) : (L₁ × L₂) ≃ₗ⁅K⁆ (L₁ × L₂) where
  toFun p := (σ₁ p.1, σ₂ p.2); invFun p := (σ₁.symm p.1, σ₂.symm p.2)
  left_inv p := Prod.ext (σ₁.symm_apply_apply p.1) (σ₂.symm_apply_apply p.2); right_inv p := Prod.ext (σ₁.apply_symm_apply p.1) (σ₂.apply_symm_apply p.2)
  map_add' _ _ := Prod.ext (map_add σ₁ _ _) (map_add σ₂ _ _); map_smul' _ _ := Prod.ext (map_smul σ₁ _ _) (map_smul σ₂ _ _); map_lie' := Prod.ext (σ₁.map_lie _ _) (σ₂.map_lie _ _)
/-- **General Distinct-Dimension Factor Fixation** (`dim L₁ ≠ dim L₂`). -/
theorem prod_aut_fixes_factors_of_finrank_ne [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    [LieAlgebra.IsKilling K L₁] [LieAlgebra.IsKilling K L₂] [LieAlgebra.IsSimple K L₁] [LieAlgebra.IsSimple K L₂]
    (hdim : Module.finrank K L₁ ≠ Module.finrank K L₂) (σ : (L₁ × L₂) ≃ₗ⁅K⁆ (L₁ × L₂)) :
    mapIdeal σ (fstIdeal K L₁ L₂) = fstIdeal K L₁ L₂ ∧ mapIdeal σ (sndIdeal K L₁ L₂) = sndIdeal K L₁ L₂ ∧ autSimpleIdealPerm σ = 1 := by
  have h1 : mapIdeal σ (fstIdeal K L₁ L₂) = fstIdeal K L₁ L₂ := by
    rcases (prod_isAtom_iff_fst_or_snd _).mp ((mapIdeal_isAtom_iff σ _).mpr isAtom_fstIdeal_of_isSimple) with hEq | hSwap
    · exact hEq
    · exfalso; apply hdim; have hfr := mapIdeal_finrank σ (fstIdeal K L₁ L₂); rw [hSwap, finrank_sndIdeal, finrank_fstIdeal] at hfr; exact hfr.symm
  have h2 : mapIdeal σ (sndIdeal K L₁ L₂) = sndIdeal K L₁ L₂ := by rw [← killingOrthIdeal_fstIdeal, mapIdeal_killingOrthIdeal, h1]
  refine ⟨h1, h2, Equiv.ext fun I => Subtype.ext ?_⟩
  rcases (prod_isAtom_iff_fst_or_snd I.1).mp I.2 with hI | hI <;> simp [hI, h1, h2]
/-- **General Automorphism Splitting Isomorphism** `Aut(L₁ × L₂) ≃* Aut(L₁) × Aut(L₂)` (`dim L₁ ≠ dim L₂`). -/
def prodAutEquivOfFinrankNe [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    [LieAlgebra.IsKilling K L₁] [LieAlgebra.IsKilling K L₂] [LieAlgebra.IsSimple K L₁] [LieAlgebra.IsSimple K L₂]
    (hdim : Module.finrank K L₁ ≠ Module.finrank K L₂) :
    ((L₁ × L₂) ≃ₗ⁅K⁆ (L₁ × L₂)) ≃* ((L₁ ≃ₗ⁅K⁆ L₁) × (L₂ ≃ₗ⁅K⁆ L₂)) := by
  have hfst0 : ∀ (σ : (L₁ × L₂) ≃ₗ⁅K⁆ (L₁ × L₂)) (x : L₁), (σ (x, 0)).2 = 0 := fun σ x => by
    have h : σ (x, 0) ∈ mapIdeal σ (fstIdeal K L₁ L₂) := mem_mapIdeal_of_mem σ rfl; rwa [(prod_aut_fixes_factors_of_finrank_ne hdim σ).1] at h
  have hsnd0 : ∀ (σ : (L₁ × L₂) ≃ₗ⁅K⁆ (L₁ × L₂)) (y : L₂), (σ (0, y)).1 = 0 := fun σ y => by
    have h : σ (0, y) ∈ mapIdeal σ (sndIdeal K L₁ L₂) := mem_mapIdeal_of_mem σ rfl; rwa [(prod_aut_fixes_factors_of_finrank_ne hdim σ).2.1] at h
  let p1 : ((L₁ × L₂) ≃ₗ⁅K⁆ (L₁ × L₂)) → (L₁ ≃ₗ⁅K⁆ L₁) := fun σ =>
    { toFun := fun x => (σ (x, 0)).1, invFun := fun x => (σ.symm (x, 0)).1
      left_inv := fun x => by have h := congrArg Prod.fst (σ.symm_apply_apply (x, (0 : L₂))); rwa [show σ (x, (0 : L₂)) = ((σ (x, 0)).1, 0) from Prod.ext rfl (hfst0 σ x)] at h
      right_inv := fun x => by have h := congrArg Prod.fst (σ.apply_symm_apply (x, (0 : L₂))); rwa [show σ.symm (x, (0 : L₂)) = ((σ.symm (x, 0)).1, 0) from Prod.ext rfl (hfst0 σ.symm x)] at h
      map_add' := fun a b => by rw [show (a + b, (0 : L₂)) = (a, 0) + (b, 0) by ext <;> simp, map_add]; rfl
      map_smul' := fun c a => by rw [show (c • a, (0 : L₂)) = c • (a, (0 : L₂)) by ext <;> simp, map_smul]; rfl
      map_lie' := fun {a b} => by rw [show (⁅a, b⁆, (0 : L₂)) = ⁅(a, (0 : L₂)), (b, (0 : L₂))⁆ by ext <;> simp, σ.map_lie]; rfl }
  let p2 : ((L₁ × L₂) ≃ₗ⁅K⁆ (L₁ × L₂)) → (L₂ ≃ₗ⁅K⁆ L₂) := fun σ =>
    { toFun := fun y => (σ (0, y)).2, invFun := fun y => (σ.symm (0, y)).2
      left_inv := fun y => by have h := congrArg Prod.snd (σ.symm_apply_apply ((0 : L₁), y)); rwa [show σ ((0 : L₁), y) = (0, (σ (0, y)).2) from Prod.ext (hsnd0 σ y) rfl] at h
      right_inv := fun y => by have h := congrArg Prod.snd (σ.apply_symm_apply ((0 : L₁), y)); rwa [show σ.symm ((0 : L₁), y) = (0, (σ.symm (0, y)).2) from Prod.ext (hsnd0 σ.symm y) rfl] at h
      map_add' := fun a b => by rw [show ((0 : L₁), a + b) = (0, a) + (0, b) by ext <;> simp, map_add]; rfl
      map_smul' := fun c a => by rw [show ((0 : L₁), c • a) = c • ((0 : L₁), a) by ext <;> simp, map_smul]; rfl
      map_lie' := fun {a b} => by rw [show ((0 : L₁), ⁅a, b⁆) = ⁅((0 : L₁), a), ((0 : L₁), b)⁆ by ext <;> simp, σ.map_lie]; rfl }
  exact
    { toFun := fun σ => (p1 σ, p2 σ), invFun := fun p => prodCongrLieEquiv p.1 p.2
      left_inv := fun σ => LieEquiv.ext fun ⟨x, y⟩ => by
        change ((σ (x, 0)).1, (σ (0, y)).2) = σ (x, y); symm
        rw [show (x, y) = (x, (0 : L₂)) + ((0 : L₁), y) by ext <;> simp, map_add]; ext <;> simp [hfst0, hsnd0]
      right_inv := fun ⟨_, _⟩ => Prod.ext (LieEquiv.ext fun _ => rfl) (LieEquiv.ext fun _ => rfl)
      map_mul' := fun σ τ => Prod.ext
        (LieEquiv.ext fun x => by change (σ (τ (x, 0))).1 = (σ ((τ (x, 0)).1, 0)).1; rw [show τ (x, (0 : L₂)) = ((τ (x, 0)).1, 0) from Prod.ext rfl (hfst0 τ x)])
        (LieEquiv.ext fun y => by change (σ (τ (0, y))).2 = (σ (0, (τ (0, y)).2)).2; rw [show τ ((0 : L₁), y) = (0, (τ (0, y)).2) from Prod.ext (hsnd0 τ y) rfl]) }
end ProductFactorRigidity

/-! #### Concrete Dichotomy: `SO(4) ≅ sl₂ × sl₂` Outer Swap vs. SM `sl₃ × sl₂` Rigidity -/

section ConcreteDichotomy
def swapProd (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] : (L × L) ≃ₗ⁅K⁆ (L × L) := LieEquiv.prodComm K L L
theorem mapIdeal_swapProd_fst {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] :
    mapIdeal (swapProd K L) (fstIdeal K L L) = sndIdeal K L L := by ext ⟨a, b⟩; rw [mem_mapIdeal_iff]; rfl
theorem mapIdeal_swapProd_snd {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] :
    mapIdeal (swapProd K L) (sndIdeal K L L) = fstIdeal K L L := by ext ⟨a, b⟩; rw [mem_mapIdeal_iff]; rfl

/-- **Left–Right Parity Swap on `so(4) ≅ sl₂(ℚ) × sl₂(ℚ)` is Genuine Outer:**
`swapProd` permutes `fstIdeal ↔ sndIdeal` non-trivially and CANNOT lie in `innerAutSubgroup`. -/
theorem sl2_prod_sl2_swap_is_outer :
    autSimpleIdealPerm (swapProd ℚ (SpecialLinear.sl (Fin 2) ℚ)) ≠ 1 ∧
    swapProd ℚ (SpecialLinear.sl (Fin 2) ℚ) ∉ innerAutSubgroup ℚ (SpecialLinear.sl (Fin 2) ℚ × SpecialLinear.sl (Fin 2) ℚ) := by
  have hne : autSimpleIdealPerm (swapProd ℚ (SpecialLinear.sl (Fin 2) ℚ)) ≠ 1 := by
    intro h1
    have hval := congrArg (fun p : Equiv.Perm (SimpleIdealK ℚ _) =>
      (p ⟨fstIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ) (SpecialLinear.sl (Fin 2) ℚ), isAtom_fstIdeal_of_isSimple⟩).1) h1
    simp only [autSimpleIdealPerm_apply_val, mapIdeal_swapProd_fst, Equiv.Perm.one_apply] at hval
    have h0 : sl2GenHK ℚ = 0 := show (sl2GenHK ℚ, (0 : SpecialLinear.sl (Fin 2) ℚ)) ∈
      sndIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ) (SpecialLinear.sl (Fin 2) ℚ) by rw [hval]; rfl
    have h00 := congrArg (fun M : SpecialLinear.sl (Fin 2) ℚ => M.val 0 0) h0; simp [sl2GenHK] at h00
  exact ⟨hne, fun hmem => hne (innerAutSubgroup_le_ker_autSimpleIdealPerm hmem)⟩

private lemma single_mul_apply (p q i j : Fin 3) (A : Matrix (Fin 3) (Fin 3) ℚ) : (Matrix.single p q (1 : ℚ) * A) i j = if p = i then A q j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · by_cases h : p = i <;> simp [Matrix.single, h]
  · intro k _ hkq; simp [Matrix.single, hkq.symm]
  · intro h; exact absurd (Finset.mem_univ q) h
private lemma mul_single_apply (p q i j : Fin 3) (A : Matrix (Fin 3) (Fin 3) ℚ) : (A * Matrix.single p q (1 : ℚ)) i j = if q = j then A i p else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · by_cases h : q = j <;> simp [Matrix.single, h]
  · intro k _ hkp; simp [Matrix.single, hkp.symm]
  · intro h; exact absurd (Finset.mem_univ p) h
private lemma sl3_single_ad2 (p q : Fin 3) (hpq : p ≠ q) (A : SpecialLinear.sl (Fin 3) ℚ) :
    ⁅SpecialLinear.single p q hpq (1 : ℚ), ⁅SpecialLinear.single p q hpq (1 : ℚ), A⁆⁆ = (-2 * A.val q p) • SpecialLinear.single p q hpq (1 : ℚ) := by
  apply Subtype.ext; ext i j
  change ((Matrix.single p q (1 : ℚ) * (Matrix.single p q (1 : ℚ) * A.val - A.val * Matrix.single p q (1 : ℚ))) -
      ((Matrix.single p q (1 : ℚ) * A.val - A.val * Matrix.single p q (1 : ℚ)) * Matrix.single p q (1 : ℚ))) i j = (-2 * A.val q p) * Matrix.single p q (1 : ℚ) i j
  simp only [Matrix.sub_apply, single_mul_apply, mul_single_apply]; simp only [Matrix.single, Matrix.of_apply]; split_ifs <;> subst_vars <;> (simp_all; try ring)
private lemma sl3_diag_bracket_single (p q : Fin 3) (hpq : p ≠ q) (A : SpecialLinear.sl (Fin 3) ℚ) (hdiag : ∀ a b : Fin 3, a ≠ b → A.val a b = 0) :
    ⁅A, SpecialLinear.single p q hpq (1 : ℚ)⁆ = (A.val p p - A.val q q) • SpecialLinear.single p q hpq (1 : ℚ) := by
  apply Subtype.ext; ext i j
  change (A.val * Matrix.single p q (1 : ℚ) - Matrix.single p q (1 : ℚ) * A.val) i j = (A.val p p - A.val q q) * Matrix.single p q (1 : ℚ) i j
  simp only [Matrix.sub_apply, single_mul_apply, mul_single_apply]
  by_cases hi : p = i <;> by_cases hj : q = j <;> simp [hi, hj, Matrix.single]
  · exact hdiag q j hj
  · exact hdiag i p (Ne.symm hi)
private lemma sl3_single_bracket_step (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ⁅SpecialLinear.single a b hab (1 : ℚ), SpecialLinear.single b c hbc (1 : ℚ)⁆ = SpecialLinear.single a c hac (1 : ℚ) := by
  apply Subtype.ext; ext i j
  change (Matrix.single a b (1 : ℚ) * Matrix.single b c (1 : ℚ) - Matrix.single b c (1 : ℚ) * Matrix.single a b (1 : ℚ)) i j = Matrix.single a c (1 : ℚ) i j
  simp only [Matrix.sub_apply, single_mul_apply]; simp only [Matrix.single, Matrix.of_apply]; split_ifs <;> subst_vars <;> simp_all
private lemma sl3_single_bracket_diag (a b : Fin 3) (hab : a ≠ b) :
    ⁅SpecialLinear.single a b hab (1 : ℚ), SpecialLinear.single b a hab.symm (1 : ℚ)⁆ = SpecialLinear.singleSubSingle a b (1 : ℚ) := by
  apply Subtype.ext; ext i j
  change (Matrix.single a b (1 : ℚ) * Matrix.single b a (1 : ℚ) - Matrix.single b a (1 : ℚ) * Matrix.single a b (1 : ℚ)) i j = (Matrix.single a a (1 : ℚ) - Matrix.single b b (1 : ℚ)) i j
  simp only [Matrix.sub_apply, single_mul_apply]; simp only [Matrix.single, Matrix.of_apply]; split_ifs <;> subst_vars <;> simp_all
private lemma sl3_single_bracket_opp_step (a b : Fin 3) (hab : a ≠ b) :
    ⁅⁅SpecialLinear.single a b hab (1 : ℚ), SpecialLinear.single b a hab.symm (1 : ℚ)⁆, SpecialLinear.single b a hab.symm (1 : ℚ)⁆ = (-2 : ℚ) • SpecialLinear.single b a hab.symm (1 : ℚ) := by
  rw [sl3_single_bracket_diag a b hab]; apply Subtype.ext; ext i j
  change ((Matrix.single a a (1 : ℚ) - Matrix.single b b (1 : ℚ)) * Matrix.single b a (1 : ℚ) - Matrix.single b a (1 : ℚ) * (Matrix.single a a (1 : ℚ) - Matrix.single b b (1 : ℚ))) i j = (-2 : ℚ) * Matrix.single b a (1 : ℚ) i j
  simp only [Matrix.sub_apply, single_mul_apply, mul_single_apply]
  by_cases hi : b = i
  · subst hi; by_cases hj : a = j
    · subst hj; simp [hab, hab.symm, Matrix.single]; norm_num
    · simp [hj, hab.symm, Matrix.single]
  · simp [hi, hab, Matrix.single]
private lemma sl3_decomp (X : SpecialLinear.sl (Fin 3) ℚ) :
    X = X.val 0 0 • SpecialLinear.singleSubSingle (0 : Fin 3) 2 (1 : ℚ) + X.val 1 1 • SpecialLinear.singleSubSingle (1 : Fin 3) 2 (1 : ℚ) +
        X.val 0 1 • SpecialLinear.single (0 : Fin 3) 1 (by decide) (1 : ℚ) + X.val 0 2 • SpecialLinear.single (0 : Fin 3) 2 (by decide) (1 : ℚ) +
        X.val 1 0 • SpecialLinear.single (1 : Fin 3) 0 (by decide) (1 : ℚ) + X.val 1 2 • SpecialLinear.single (1 : Fin 3) 2 (by decide) (1 : ℚ) +
        X.val 2 0 • SpecialLinear.single (2 : Fin 3) 0 (by decide) (1 : ℚ) + X.val 2 1 • SpecialLinear.single (2 : Fin 3) 1 (by decide) (1 : ℚ) := by
  have htr : X.val 0 0 + X.val 1 1 + X.val 2 2 = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_three] using LinearMap.mem_ker.mp X.2
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> (simp [Matrix.single]; try linarith)

/-- Mathlib's `SpecialLinear.sl (Fin 3) ℚ` is a simple Lie algebra (`LieAlgebra.IsSimple`). -/
instance sl3_isSimple_rat : LieAlgebra.IsSimple ℚ (SpecialLinear.sl (Fin 3) ℚ) where
  non_abelian := fun hAb => by
    have h0 := hAb.trivial (SpecialLinear.single (0 : Fin 3) 1 (by decide) (1 : ℚ)) (SpecialLinear.single (1 : Fin 3) 2 (by decide) (1 : ℚ))
    rw [sl3_single_bracket_step 0 1 2 (by decide) (by decide) (by decide)] at h0
    have h02 := congrArg (fun M : SpecialLinear.sl (Fin 3) ℚ => M.val 0 2) h0; simp [Matrix.single] at h02
  eq_bot_or_eq_top := fun I => by
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right; rw [eq_top_iff]
      have hGen : ∀ (p q : Fin 3) (hpq : p ≠ q), SpecialLinear.single p q hpq (1 : ℚ) ∈ I → ∀ X : SpecialLinear.sl (Fin 3) ℚ, X ∈ I := fun p q hpq hE => by
        have hOpp : ∀ (a b : Fin 3) (hab : a ≠ b), SpecialLinear.single a b hab (1 : ℚ) ∈ I → SpecialLinear.single b a hab.symm (1 : ℚ) ∈ I := fun a b hab h => by
          have h2 := lie_mem_left ℚ _ I _ (SpecialLinear.single b a hab.symm (1 : ℚ)) (lie_mem_left ℚ _ I _ (SpecialLinear.single b a hab.symm (1 : ℚ)) h)
          rw [sl3_single_bracket_opp_step a b hab] at h2; simpa [smul_smul] using I.smul_mem (-1 / 2 : ℚ) h2
        have hStepR : ∀ (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c), SpecialLinear.single a b hab (1 : ℚ) ∈ I → SpecialLinear.single a c hac (1 : ℚ) ∈ I :=
          fun a b c hab hbc hac h => sl3_single_bracket_step a b c hab hbc hac ▸ lie_mem_left ℚ _ I _ _ h
        have hStepL : ∀ (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c), SpecialLinear.single b c hbc (1 : ℚ) ∈ I → SpecialLinear.single a c hac (1 : ℚ) ∈ I :=
          fun a b c hab hbc hac h => sl3_single_bracket_step a b c hab hbc hac ▸ lie_mem_right ℚ _ I _ _ h
        have h01 : SpecialLinear.single (0 : Fin 3) 1 (by decide) (1 : ℚ) ∈ I := by
          fin_cases p <;> fin_cases q <;> first
            | exact absurd rfl hpq | exact hE | exact hOpp 1 0 (by decide) hE
            | exact hStepR 0 2 1 (by decide) (by decide) (by decide) hE | exact hStepL 0 2 1 (by decide) (by decide) (by decide) hE
            | exact hStepR 0 2 1 (by decide) (by decide) (by decide) (hStepL 0 1 2 (by decide) (by decide) (by decide) hE)
            | exact hStepR 0 2 1 (by decide) (by decide) (by decide) (hOpp 2 0 (by decide) hE)
        have h10 := hOpp 0 1 (by decide) h01; have h02 := hStepR 0 1 2 (by decide) (by decide) (by decide) h01
        have h20 := hOpp 0 2 (by decide) h02; have h12 := hStepL 1 0 2 (by decide) (by decide) (by decide) h02; have h21 := hOpp 1 2 (by decide) h12
        intro X; rw [sl3_decomp X]
        exact I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem
          (I.smul_mem _ (sl3_single_bracket_diag 0 2 (by decide) ▸ lie_mem_left ℚ _ I _ _ h02))
          (I.smul_mem _ (sl3_single_bracket_diag 1 2 (by decide) ▸ lie_mem_left ℚ _ I _ _ h12)))
          (I.smul_mem _ h01)) (I.smul_mem _ h02)) (I.smul_mem _ h10)) (I.smul_mem _ h12)) (I.smul_mem _ h20)) (I.smul_mem _ h21)
      obtain ⟨A, hAI, hA0⟩ : ∃ A ∈ I, A ≠ 0 := by by_contra hall; push Not at hall; exact hbot (eq_bot_iff.mpr fun x hx => hall x hx)
      by_cases hoff : ∃ p q : Fin 3, p ≠ q ∧ A.val q p ≠ 0
      · rcases hoff with ⟨p, q, hpq, hAqp⟩
        have h2 := lie_mem_right ℚ _ I (SpecialLinear.single p q hpq (1 : ℚ)) _ (lie_mem_right ℚ _ I (SpecialLinear.single p q hpq (1 : ℚ)) A hAI)
        rw [sl3_single_ad2 p q hpq A] at h2; have hsc := I.smul_mem (-2 * A.val q p)⁻¹ h2
        rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hAqp), one_smul] at hsc; exact fun X _ => hGen p q hpq hsc X
      · push Not at hoff; have hdiag : ∀ a b : Fin 3, a ≠ b → A.val a b = 0 := fun a b hab => hoff b a hab.symm
        have htr : A.val 0 0 + A.val 1 1 + A.val 2 2 = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_three] using LinearMap.mem_ker.mp A.2
        have hdiff : ∃ p q : Fin 3, p ≠ q ∧ A.val p p ≠ A.val q q := by
          by_contra hsame; push Not at hsame; have h01 := hsame 0 1 (by decide); have h12 := hsame 1 2 (by decide); have h00 : A.val 0 0 = 0 := by linarith
          apply hA0; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, ← h01, ← h12, hdiag]
        rcases hdiff with ⟨p, q, hpq, hne⟩; have h1 := lie_mem_left ℚ _ I A (SpecialLinear.single p q hpq (1 : ℚ)) hAI
        rw [sl3_diag_bracket_single p q hpq A hdiag] at h1; have hsc := I.smul_mem (A.val p p - A.val q q)⁻¹ h1
        rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hsc; exact fun X _ => hGen p q hpq hsc X

theorem sl3_finrank_rat : Module.finrank ℚ (SpecialLinear.sl (Fin 3) ℚ) = 8 := by
  rw [sl3CoordEquiv.finrank_eq, Module.finrank_fin_fun]
/-- Non-Abelian Standard Model gauge algebra `su(3)_c × su(2)_L` over `ℚ`: `sl₃(ℚ) × sl₂(ℚ)`. -/
abbrev SMNonAbelian := SpecialLinear.sl (Fin 3) ℚ × SpecialLinear.sl (Fin 2) ℚ
instance smNonAbelian_isKilling : LieAlgebra.IsKilling ℚ SMNonAbelian := prod_isKilling
/-- **Standard Model Non-Abelian Factor Rigidity:** every automorphism fixes both factors (`8 ≠ 3`). -/
theorem sm_sl3_prod_sl2_aut_splits (σ : SMNonAbelian ≃ₗ⁅ℚ⁆ SMNonAbelian) :
    mapIdeal σ (fstIdeal ℚ (SpecialLinear.sl (Fin 3) ℚ) (SpecialLinear.sl (Fin 2) ℚ)) = fstIdeal ℚ (SpecialLinear.sl (Fin 3) ℚ) (SpecialLinear.sl (Fin 2) ℚ) ∧
    mapIdeal σ (sndIdeal ℚ (SpecialLinear.sl (Fin 3) ℚ) (SpecialLinear.sl (Fin 2) ℚ)) = sndIdeal ℚ (SpecialLinear.sl (Fin 3) ℚ) (SpecialLinear.sl (Fin 2) ℚ) ∧
    autSimpleIdealPerm σ = 1 :=
  prod_aut_fixes_factors_of_finrank_ne (by rw [sl3_finrank_rat, sl2_finrank_rat]; norm_num) σ
/-- **Explicit Group Isomorphism `Aut(sl₃ × sl₂) ≃* Aut(sl₃) × Aut(sl₂)`** (zero color–weak mixing automorphisms). -/
def smNonAbelianAutEquiv :
    (SMNonAbelian ≃ₗ⁅ℚ⁆ SMNonAbelian) ≃*
      ((SpecialLinear.sl (Fin 3) ℚ ≃ₗ⁅ℚ⁆ SpecialLinear.sl (Fin 3) ℚ) × (SpecialLinear.sl (Fin 2) ℚ ≃ₗ⁅ℚ⁆ SpecialLinear.sl (Fin 2) ℚ)) :=
  prodAutEquivOfFinrankNe (by rw [sl3_finrank_rat, sl2_finrank_rat]; norm_num)
@[simp] theorem smNonAbelianAutEquiv_symm_apply (σ₃ : SpecialLinear.sl (Fin 3) ℚ ≃ₗ⁅ℚ⁆ SpecialLinear.sl (Fin 3) ℚ)
    (σ₂ : SpecialLinear.sl (Fin 2) ℚ ≃ₗ⁅ℚ⁆ SpecialLinear.sl (Fin 2) ℚ) (p : SMNonAbelian) :
    smNonAbelianAutEquiv.symm (σ₃, σ₂) p = (σ₃ p.1, σ₂ p.2) := rfl
end ConcreteDichotomy
end EverythingIsALie.Lie.Anomalies