/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.AHSSCyclicDifferentialsBase
import EverythingIsALie.Topology.DiracEta.HomogeneousLensSpace5DClosedForm
import EverythingIsALie.Topology.DiracEta.InhomogeneousLensSpace5DEta
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Odd-`m` Dai–Freed Periods, Exact Abelian Extension Pinching, and AHSS Master Summary

Combines the Spin Atiyah–Hirzebruch `E³` page computations on `Bℤ_m` (from
`AHSSCyclicDifferentialsBase`) with the proved 5D lens-space Dirac `η`-invariants:
1. Exact Dai–Freed phase period of homogeneous `L₅(m)` for every odd `m ≥ 3` (`3m` when
   `3 ∣ m`, `m` when `¬ 3 ∣ m`).
2. Exact finite-abelian extension pinching to `ZMod 9` (`m = 3`) and `ZMod 5 × ZMod 5`
   (`m = 5`), including direct pinching from the proved `L₅(5; 1, 1, 1)` and `L₅(5; 1, 1, 2)`
   twisted `η`-invariants, explicit positive realizations, and counterexamples.
3. Master theorem `ahss_cyclic_differentials_master`.
-/

namespace EverythingIsALie.Topology.AHSSCyclicDifferentials
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.Topology.BordismHomology EverythingIsALie.Lie
open EverythingIsALie.Topology.InhomogeneousLensSpace5D

private lemma natCard_zmod' (n : ℕ) (hn : 1 ≤ n) : Nat.card (ZMod n) = n := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩; rw [Nat.card_eq_fintype_card, ZMod.card]

/-! ## Part 3: Odd-`m` Dai–Freed Periods and Exact Abelian Extension Pinching -/

/-- Dai–Freed phase period `24m / gcd(m² - 1, 24m)` of homogeneous `L₅(m)` (`q = 1`). -/
def lens5DDaiFreedPeriod (m : ℕ) : ℕ := 24 * m / Nat.gcd (m ^ 2 - 1) (24 * m)

private lemma coprime_sq_sub_one_self {m : ℕ} (hm : 1 ≤ m) : Nat.Coprime (m ^ 2 - 1) m :=
  Nat.coprime_of_dvd fun _ hp h1 h2 =>
    hp.not_dvd_one <| (Nat.dvd_add_right h1).mp
      ((Nat.sub_add_cancel (by nlinarith : 1 ≤ m ^ 2)).symm ▸ dvd_trans h2 (dvd_pow_self m (by decide)))

private lemma eight_dvd_sq_sub_one_of_odd {m : ℕ} (hodd : Odd m) : 8 ∣ m ^ 2 - 1 := by
  rcases hodd with ⟨k, rfl⟩; rcases Nat.even_mul_succ_self k with ⟨t, ht⟩
  have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  exact ⟨t, by omega⟩

/-- For odd `m ≥ 3` with `3 ∣ m`, the Dai–Freed period of `L₅(m)` is `3m`. -/
theorem lens5DDaiFreedPeriod_odd_of_dvd3 {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (h3 : 3 ∣ m) :
    lens5DDaiFreedPeriod m = 3 * m := by
  unfold lens5DDaiFreedPeriod
  have hcop : Nat.Coprime (m ^ 2 - 1) m := coprime_sq_sub_one_self (by omega)
  have hgcd_cancel : Nat.gcd (m ^ 2 - 1) (24 * m) = Nat.gcd (m ^ 2 - 1) 24 := by
    rw [Nat.gcd_comm, mul_comm, hcop.symm.gcd_mul_left_cancel 24, Nat.gcd_comm]
  have hnot3 : ¬ (3 ∣ m ^ 2 - 1) := fun h3' => by
    have : 3 ∣ 1 := (Nat.dvd_add_right h3').mp
      ((Nat.sub_add_cancel (by nlinarith : 1 ≤ m ^ 2)).symm ▸ dvd_trans h3 (dvd_pow_self m (by decide)))
    omega
  have hgcd24 : Nat.gcd (m ^ 2 - 1) 24 = 8 := by
    rcases Nat.dvd_gcd (eight_dvd_sq_sub_one_of_odd hodd) (⟨3, rfl⟩ : 8 ∣ 24) with ⟨c, hc⟩
    have hc3 : c ∣ 3 := by
      rcases (hc ▸ Nat.gcd_dvd_right (m ^ 2 - 1) 24) with ⟨d, hd⟩; exact ⟨d, by linarith⟩
    have hpos : 0 < c := by
      have : 0 < Nat.gcd (m ^ 2 - 1) 24 := Nat.gcd_pos_of_pos_right _ (by decide); omega
    have hle : c ≤ 3 := Nat.le_of_dvd (by decide) hc3
    have hne3 : c ≠ 3 := fun hc_eq => hnot3 <|
      dvd_trans (⟨8, rfl⟩ : 3 ∣ 8 * 3) (by have h := Nat.gcd_dvd_left (m ^ 2 - 1) 24; rwa [hc, hc_eq] at h)
    have hne2 : c ≠ 2 := fun hc_eq => by rw [hc_eq] at hc3; omega
    omega
  rw [hgcd_cancel, hgcd24]; exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)

/-- For odd `m ≥ 3` with `¬ (3 ∣ m)`, the Dai–Freed period of `L₅(m)` is `m`. -/
theorem lens5DDaiFreedPeriod_odd_of_not_dvd3 {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (h3 : ¬ 3 ∣ m) :
    lens5DDaiFreedPeriod m = m := by
  unfold lens5DDaiFreedPeriod
  have hcop : Nat.Coprime (m ^ 2 - 1) m := coprime_sq_sub_one_self (by omega)
  have hgcd_cancel : Nat.gcd (m ^ 2 - 1) (24 * m) = Nat.gcd (m ^ 2 - 1) 24 := by
    rw [Nat.gcd_comm, mul_comm, hcop.symm.gcd_mul_left_cancel 24, Nat.gcd_comm]
  have h3dvd : 3 ∣ m ^ 2 - 1 := by
    have hdiv : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
    have hmod : m % 3 = 1 ∨ m % 3 = 2 := by
      have h0 : m % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
      have hlt : m % 3 < 3 := Nat.mod_lt m (by decide); omega
    generalize m / 3 = q at hdiv
    rcases hmod with h1 | h2
    · refine ⟨3 * q ^ 2 + 2 * q, ?_⟩
      have hsq : m ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by rw [hdiv, h1]; ring
      omega
    · refine ⟨3 * q ^ 2 + 4 * q + 1, ?_⟩
      have hsq : m ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by rw [hdiv, h2]; ring
      omega
  have h24 : 24 ∣ m ^ 2 - 1 :=
    (show Nat.Coprime 8 3 by decide).mul_dvd_of_dvd_of_dvd (eight_dvd_sq_sub_one_of_odd hodd) h3dvd
  rw [hgcd_cancel, Nat.gcd_eq_right h24]; exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)

theorem lens5D_dai_freed_phase_odd_dvd3 {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (h3 : 3 ∣ m) (N : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) *
        (((-((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ))) / 2 : ℝ) : ℂ)) = 1 ↔ (3 * m) ∣ N := by
  have h := homogeneousLensSpace5D_dai_freed_phase_eq_one_iff (m := m) (by omega) N
  rwa [show 24 * m / Nat.gcd (m ^ 2 - 1) (24 * m) = 3 * m from
    lens5DDaiFreedPeriod_odd_of_dvd3 hm hodd h3] at h

theorem lens5D_dai_freed_phase_odd_not_dvd3 {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (h3 : ¬ 3 ∣ m) (N : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) *
        (((-((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ))) / 2 : ℝ) : ℂ)) = 1 ↔ m ∣ N := by
  have h := homogeneousLensSpace5D_dai_freed_phase_eq_one_iff (m := m) (by omega) N
  rwa [show 24 * m / Nat.gcd (m ^ 2 - 1) (24 * m) = m from
    lens5DDaiFreedPeriod_odd_of_not_dvd3 hm hodd h3] at h

theorem lens5DDaiFreedPeriod_odd_benchmarks :
    lens5DDaiFreedPeriod 3 = 9 ∧ lens5DDaiFreedPeriod 5 = 5 ∧ lens5DDaiFreedPeriod 7 = 7 ∧
    lens5DDaiFreedPeriod 9 = 27 ∧ lens5DDaiFreedPeriod 11 = 11 ∧ lens5DDaiFreedPeriod 15 = 45 :=
  ⟨lens5DDaiFreedPeriod_odd_of_dvd3 (by decide) ⟨1, rfl⟩ ⟨1, rfl⟩,
   lens5DDaiFreedPeriod_odd_of_not_dvd3 (by decide) ⟨2, rfl⟩ (by decide),
   lens5DDaiFreedPeriod_odd_of_not_dvd3 (by decide) ⟨3, rfl⟩ (by decide),
   lens5DDaiFreedPeriod_odd_of_dvd3 (by decide) ⟨4, rfl⟩ ⟨3, rfl⟩,
   lens5DDaiFreedPeriod_odd_of_not_dvd3 (by decide) ⟨5, rfl⟩ (by decide),
   lens5DDaiFreedPeriod_odd_of_dvd3 (by decide) ⟨7, rfl⟩ ⟨5, rfl⟩⟩

/-! ### Exact Finite Abelian Extension Pinching (`m = 3` and `m = 5`) -/

private lemma bijective_of_injective_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hf : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩

private lemma bijective_of_surjective_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hf : Function.Surjective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, hcard⟩

private def zmodHomOfNsmul {n : ℕ} {G : Type*} [AddCommGroup G] (g : G) (hg : n • g = 0) :
    ZMod n →+ G :=
  ZMod.lift n ⟨AddMonoidHom.mk' (fun k : ℤ => k • g) (fun a b => add_zsmul g a b),
    by simpa [natCast_zsmul] using hg⟩

private lemma zmodHomOfNsmul_apply {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G]
    (g : G) (hg : n • g = 0) (x : ZMod n) : zmodHomOfNsmul g hg x = x.val • g := by
  have h := ZMod.lift_coe (n := n) ⟨AddMonoidHom.mk' (fun k : ℤ => k • g) (fun a b => add_zsmul g a b),
    by simpa [natCast_zsmul] using hg⟩ (x.val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  exact h.trans (natCast_zsmul g x.val)

private lemma exact_seq_finite_and_card {A G B : Type*} [AddCommGroup A] [AddCommGroup G] [AddCommGroup B]
    [Finite A] [Finite B] (ι : A →+ G) (π : G →+ B)
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hexact : ι.range = π.ker) :
    Finite G ∧ Nat.card G = Nat.card A * Nat.card B := by
  have heq_range : A ≃+ ι.range :=
    AddEquiv.ofBijective ι.rangeRestrict ⟨fun _ _ h => hι (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  have heq_ker : π.ker ≃+ A := (AddEquiv.addSubgroupCongr hexact.symm).trans heq_range.symm
  have heq_quot : (G ⧸ π.ker) ≃+ B := QuotientAddGroup.quotientKerEquivOfSurjective π hπ
  have : Finite π.ker := Finite.of_equiv A heq_ker.symm.toEquiv
  have : Finite (G ⧸ π.ker) := Finite.of_equiv B heq_quot.symm.toEquiv
  let s : (G ⧸ π.ker) → G := Function.surjInv QuotientAddGroup.mk_surjective
  have hsurjG : Function.Surjective (fun p : π.ker × (G ⧸ π.ker) => p.1.1 + s p.2) := fun g =>
    ⟨(⟨g - s (QuotientAddGroup.mk g), by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub,
          Function.surjInv_eq QuotientAddGroup.mk_surjective, sub_self]⟩,
      QuotientAddGroup.mk g), sub_add_cancel _ _⟩
  have hfinG : Finite G := Finite.of_surjective _ hsurjG
  refine ⟨hfinG, ?_⟩
  have hmul : Nat.card G = Nat.card π.ker * Nat.card (G ⧸ π.ker) := by
    have := AddSubgroup.card_mul_index π.ker; rw [AddSubgroup.index_eq_card] at this; exact this.symm
  rw [hmul, Nat.card_congr heq_ker.toEquiv, Nat.card_congr heq_quot.toEquiv]

private lemma addCircle_one_coe_eq_zero_iff (r : ℝ) :
    ((r : AddCircle (1 : ℝ)) = 0) ↔ ∃ k : ℤ, (k : ℝ) = r := by
  change QuotientAddGroup.mk r = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]; simp [zsmul_eq_mul]

private lemma addCircle_nsmul_coe (n : ℕ) (r : ℝ) :
    n • (r : AddCircle (1 : ℝ)) = (((n : ℝ) * r : ℝ) : AddCircle (1 : ℝ)) := by
  change n • QuotientAddGroup.mk r = QuotientAddGroup.mk ((n : ℝ) * r)
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]

/-- The `3`-torsion subset of `AddCircle 1` is finite with cardinality at most `3`. -/
theorem addCircle_three_torsion_finite_and_card_le :
    Finite {x : AddCircle (1 : ℝ) // 3 • x = 0} ∧ Nat.card {x : AddCircle (1 : ℝ) // 3 • x = 0} ≤ 3 := by
  let g : Fin 3 → {x : AddCircle (1 : ℝ) // 3 • x = 0} := fun i =>
    ⟨(((i.1 : ℝ) / 3 : ℝ) : AddCircle (1 : ℝ)), by
      rw [addCircle_nsmul_coe, addCircle_one_coe_eq_zero_iff]; exact ⟨(i.1 : ℤ), by push_cast; ring⟩⟩
  have hsurj : Function.Surjective g := fun ⟨x, hx⟩ =>
    QuotientAddGroup.induction_on x (fun r hr => by
      rw [show (3 : ℕ) • QuotientAddGroup.mk r = (((3 : ℝ) * r : ℝ) : AddCircle (1 : ℝ)) from
        by simpa using addCircle_nsmul_coe 3 r, addCircle_one_coe_eq_zero_iff] at hr
      obtain ⟨n, hn⟩ := hr
      have hrem_nn : 0 ≤ n % 3 := Int.emod_nonneg n (by decide)
      have hrem_lt : n % 3 < 3 := Int.emod_lt_of_pos n (by decide)
      refine ⟨⟨(n % 3).toNat, by omega⟩, Subtype.ext ?_⟩
      change QuotientAddGroup.mk (((n % 3).toNat : ℝ) / 3) = QuotientAddGroup.mk r
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨n / 3, ?_⟩
      have hInt : n = 3 * (n / 3) + ((n % 3).toNat : ℤ) := by rw [Int.toNat_of_nonneg hrem_nn]; omega
      have hR : (n : ℝ) = 3 * ((n / 3 : ℤ) : ℝ) + ((n % 3).toNat : ℝ) := by exact_mod_cast hInt
      simp only [zsmul_eq_mul, mul_one]; linarith) hx
  exact ⟨Finite.of_surjective g hsurj, (Nat.card_le_card_of_surjective g hsurj).trans_eq (by simp)⟩

/-- **Exact `m = 3` Pinching Theorem:** Any abelian group `G` in `0 → ZMod 3 → G → ZMod 3 → 0`
admitting `φ : G →+ AddCircle 1` with image order `9` is isomorphic to `ZMod 9`. -/
theorem odd_m3_extension_is_z9 {G : Type*} [AddCommGroup G]
    (ι : ZMod 3 →+ G) (π : G →+ ZMod 3)
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hexact : ι.range = π.ker)
    (φ : G →+ AddCircle (1 : ℝ)) (hcard : Nat.card φ.range = 9) : Nonempty (G ≃+ ZMod 9) := by
  obtain ⟨hfinG, hcardG⟩ := exact_seq_finite_and_card ι π hι hπ hexact
  have : Finite G := hfinG; have hG9 : Nat.card G = 9 := by rw [hcardG, natCard_zmod' 3 (by decide)]
  obtain ⟨hfin3, hcard3⟩ := addCircle_three_torsion_finite_and_card_le
  have hex : ∃ g : G, 3 • g ≠ 0 := by
    by_contra hall; push Not at hall
    let emb : φ.range → {x : AddCircle (1 : ℝ) // 3 • x = 0} := fun y =>
      ⟨y.1, by rcases y.2 with ⟨g, hg⟩; rw [← hg, ← map_nsmul, hall g, map_zero]⟩
    have hinj : Function.Injective emb := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    have hle := Nat.card_le_card_of_injective emb hinj; omega
  obtain ⟨g, hg3⟩ := hex
  have hdvd : addOrderOf g ∣ 9 := by rw [← hG9]; exact addOrderOf_dvd_natCard g
  have hne1 : addOrderOf g ≠ 1 := fun h => hg3 <| by
    have hg0 : g = 0 := by simpa [h] using addOrderOf_nsmul_eq_zero g
    simp [hg0]
  have hne3 : addOrderOf g ≠ 3 := fun h => hg3 <| by rw [← h]; exact addOrderOf_nsmul_eq_zero g
  have hord9 : addOrderOf g = 9 := by
    rcases hdvd with ⟨c, hc⟩
    have : c ≤ 9 := by have := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite g); nlinarith
    interval_cases c <;> omega
  have h9g : 9 • g = 0 := by rw [← hord9]; exact addOrderOf_nsmul_eq_zero g
  let ψ : ZMod 9 →+ G := zmodHomOfNsmul g h9g
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]; intro x hx; rw [zmodHomOfNsmul_apply] at hx
    have hd9 : 9 ∣ x.val := by have h := addOrderOf_dvd_of_nsmul_eq_zero hx; rwa [hord9] at h
    rw [← ZMod.natCast_zmod_val x]; exact (ZMod.natCast_eq_zero_iff x.val 9).mpr hd9
  exact ⟨(AddEquiv.ofBijective ψ (bijective_of_injective_of_natCard_eq hψ_inj
    (by rw [hG9, natCard_zmod' 9 (by decide)]))).symm⟩

/-- **Exact `m = 5` Pinching Theorem:** Any finite abelian group `G` of order `25` admitting a
surjection `G →+ ZMod 5 × ZMod 5` is isomorphic to `ZMod 5 × ZMod 5`. -/
theorem odd_m5_extension_is_z5_sq {G : Type*} [AddCommGroup G] [Finite G]
    (hcard : Nat.card G = 25) (ψ : G →+ ZMod 5 × ZMod 5) (hψ : Function.Surjective ψ) :
    Nonempty (G ≃+ ZMod 5 × ZMod 5) :=
  ⟨AddEquiv.ofBijective ψ (bijective_of_surjective_of_natCard_eq hψ
    (by rw [hcard, Nat.card_prod, natCard_zmod' 5 (by decide)]))⟩

/-- Any `0 → ℤ₅ → G → ℤ₅ → 0` admitting an `η`-homomorphism `Φ : G →+ AddCircle 1 × AddCircle 1`
hitting the proved `L₅(5; 1, 1, 1)` and `L₅(5; 1, 1, 2)` twisted `η`-pairs satisfies `G ≃+ ZMod 5 × ZMod 5`. -/
theorem odd_m5_extension_from_lens5_eta_is_z5_sq {G : Type*} [AddCommGroup G]
    (ι : ZMod 5 →+ G) (π : G →+ ZMod 5)
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hexact : ι.range = π.ker)
    (Φ : G →+ AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
    (hL1 : ((lens5DDonnellyEta 5 ![1, 1, 1] 7 : AddCircle (1 : ℝ)),
            (lens5DDonnellyEta 5 ![1, 1, 1] 9 : AddCircle (1 : ℝ))) ∈ Φ.range)
    (hL2 : ((lens5DDonnellyEta 5 ![1, 1, 2] 2 : AddCircle (1 : ℝ)),
            (lens5DDonnellyEta 5 ![1, 1, 2] 4 : AddCircle (1 : ℝ))) ∈ Φ.range) :
    Nonempty (G ≃+ ZMod 5 × ZMod 5) := by
  obtain ⟨hfinG, hcardG⟩ := exact_seq_finite_and_card ι π hι hπ hexact
  have : Finite G := hfinG; have hG25 : Nat.card G = 25 := by rw [hcardG, natCard_zmod' 5 (by decide)]
  set v₁ : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    ((lens5DDonnellyEta 5 ![1, 1, 1] 7 : AddCircle (1 : ℝ)), (lens5DDonnellyEta 5 ![1, 1, 1] 9 : AddCircle (1 : ℝ)))
  set v₂ : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    ((lens5DDonnellyEta 5 ![1, 1, 2] 2 : AddCircle (1 : ℝ)), (lens5DDonnellyEta 5 ![1, 1, 2] 4 : AddCircle (1 : ℝ)))
  have hv1 : v₁ = (((2 / 5 : ℝ) : AddCircle (1 : ℝ)), ((2 / 5 : ℝ) : AddCircle (1 : ℝ))) := by
    simp [v₁, lens5DDonnellyEta_l55_benchmarks.2.2.1, lens5DDonnellyEta_l55_benchmarks.2.2.2]
  have hv2 : v₂ = (((-(2 / 5 : ℝ) : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ))) := by
    simp [v₂, lens5DDonnellyEta_l55_benchmarks.1, lens5DDonnellyEta_l55_benchmarks.2.1]
  have h5v1 : (5 : ℕ) • v₁ = 0 := by
    rw [hv1]; ext
    · change (5 : ℕ) • ((2 / 5 : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [addCircle_nsmul_coe, addCircle_one_coe_eq_zero_iff]; exact ⟨2, by norm_num⟩
    · change (5 : ℕ) • ((2 / 5 : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [addCircle_nsmul_coe, addCircle_one_coe_eq_zero_iff]; exact ⟨2, by norm_num⟩
  have h5v2 : (5 : ℕ) • v₂ = 0 := by
    rw [hv2]; ext
    · change (5 : ℕ) • ((-(2 / 5 : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [addCircle_nsmul_coe, addCircle_one_coe_eq_zero_iff]; exact ⟨-2, by norm_num⟩
    · change (5 : ℕ) • ((0 : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [addCircle_nsmul_coe, addCircle_one_coe_eq_zero_iff]; exact ⟨0, by norm_num⟩
  let E : ZMod 5 × ZMod 5 →+ Φ.range :=
    (zmodHomOfNsmul ⟨v₁, hL1⟩ (Subtype.ext h5v1)).coprod (zmodHomOfNsmul ⟨v₂, hL2⟩ (Subtype.ext h5v2))
  have hE_inj : Function.Injective E := by
    rw [injective_iff_map_eq_zero]; rintro ⟨a, b⟩ hab
    have hval : a.val • v₁ + b.val • v₂ = 0 := by
      simpa [E, AddMonoidHom.coprod_apply, zmodHomOfNsmul_apply] using congrArg Subtype.val hab
    rw [hv1, hv2] at hval
    have hc1 : (((a.val : ℝ) * (2 / 5) + (b.val : ℝ) * (-(2 / 5)) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      simpa [addCircle_nsmul_coe] using congrArg Prod.fst hval
    have hc2 : (((a.val : ℝ) * (2 / 5) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      simpa [addCircle_nsmul_coe] using congrArg Prod.snd hval
    obtain ⟨k₁, hk₁⟩ := (addCircle_one_coe_eq_zero_iff _).mp hc1
    obtain ⟨k₂, hk₂⟩ := (addCircle_one_coe_eq_zero_iff _).mp hc2
    have h2a : 2 * (a.val : ℤ) = 5 * k₂ := by exact_mod_cast (show (2 * (a.val : ℝ)) = 5 * (k₂ : ℝ) by linarith)
    have h2b : 2 * (b.val : ℤ) = 5 * (k₂ - k₁) := by
      exact_mod_cast (show (2 * (b.val : ℝ)) = 5 * ((k₂ : ℝ) - (k₁ : ℝ)) by linarith)
    have ha0 : a.val = 0 := by have := a.val_lt; omega
    have hb0 : b.val = 0 := by have := b.val_lt; omega
    exact Prod.ext (by rw [← ZMod.natCast_zmod_val a, ha0]; rfl) (by rw [← ZMod.natCast_zmod_val b, hb0]; rfl)
  have : Finite Φ.range := Finite.of_surjective Φ.rangeRestrict Φ.rangeRestrict_surjective
  have hcardR : Nat.card Φ.range = 25 := le_antisymm
    ((Nat.card_le_card_of_surjective Φ.rangeRestrict Φ.rangeRestrict_surjective).trans_eq hG25)
    ((by rw [Nat.card_prod, natCard_zmod' 5 (by decide)] : 25 = Nat.card (ZMod 5 × ZMod 5)).trans_le
      (Nat.card_le_card_of_injective E hE_inj))
  exact ⟨(AddEquiv.ofBijective Φ.rangeRestrict
      (bijective_of_surjective_of_natCard_eq Φ.rangeRestrict_surjective (by rw [hG25, hcardR]))).trans
    (AddEquiv.ofBijective E (bijective_of_injective_of_natCard_eq hE_inj
      (by rw [hcardR, Nat.card_prod, natCard_zmod' 5 (by decide)]))).symm⟩

/-! ### Realizations, Counterexamples, and Master Summary -/

/-- Positive realization (`ZMod 9` via `η(L₅(3))/2 = -1/9`) and counterexample (`ZMod 3 × ZMod 3`
admits no order-9 image in `AddCircle 1`). -/
theorem m3_pinching_sanity :
    (∃ (ι : ZMod 3 →+ ZMod 9) (π : ZMod 9 →+ ZMod 3) (φ : ZMod 9 →+ AddCircle (1 : ℝ)),
      Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧
      φ 1 = ((lens5DDonnellyEta 3 ![1, 1, 1] 1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∧
      Nat.card φ.range = 9) ∧
    (¬ ∃ φ : ZMod 3 × ZMod 3 →+ AddCircle (1 : ℝ), Nat.card φ.range = 9) := by
  constructor
  · let ι : ZMod 3 →+ ZMod 9 := zmodHomOfNsmul (3 : ZMod 9) (by decide)
    let π : ZMod 9 →+ ZMod 3 := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
    let η₃ : AddCircle (1 : ℝ) := ((lens5DDonnellyEta 3 ![1, 1, 1] 1 / 2 : ℝ) : AddCircle (1 : ℝ))
    have hη₃ : η₃ = (((-(1 / 9 : ℝ) : ℝ) : AddCircle (1 : ℝ))) := by
      simp [η₃, lens5D_homogeneous_small_values.2.1]; norm_num
    have h9 : (9 : ℕ) • η₃ = 0 := by
      rw [hη₃, addCircle_nsmul_coe, addCircle_one_coe_eq_zero_iff]; exact ⟨-1, by norm_num⟩
    let φ : ZMod 9 →+ AddCircle (1 : ℝ) := zmodHomOfNsmul η₃ h9
    have hι : Function.Injective ι := by decide
    have hπ : Function.Surjective π := ZMod.castHom_surjective (by decide : 3 ∣ 9)
    have hexact : ι.range = π.ker := by
      ext x; simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
      constructor
      · rintro ⟨a, rfl⟩
        rw [zmodHomOfNsmul_apply, map_nsmul, show π 3 = 0 by decide, smul_zero]
      · intro hx
        have h3x : 3 ∣ x.val := (ZMod.natCast_eq_zero_iff x.val 3).mp <| by
          simpa [π, ZMod.natCast_zmod_val] using hx
        rcases h3x with ⟨t, ht⟩
        have ht3 : t < 3 := by have := x.val_lt; omega
        refine ⟨(t : ZMod 3), ?_⟩
        rw [zmodHomOfNsmul_apply, ZMod.val_natCast_of_lt ht3, nsmul_eq_mul,
          ← ZMod.natCast_zmod_val x, ht]; push_cast; ring
    have hφ1 : φ 1 = η₃ := by rw [zmodHomOfNsmul_apply]; change (1 : ℕ) • η₃ = η₃; exact one_nsmul η₃
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]; intro x hx
      rw [zmodHomOfNsmul_apply, hη₃, addCircle_nsmul_coe, addCircle_one_coe_eq_zero_iff] at hx
      obtain ⟨k, hk⟩ := hx
      have hk9 : -(x.val : ℤ) = 9 * k := by exact_mod_cast (show -((x.val : ℝ)) = 9 * (k : ℝ) by linarith)
      have hx0 : x.val = 0 := by have := x.val_lt; omega
      rw [← ZMod.natCast_zmod_val x, hx0]; rfl
    have heq : ZMod 9 ≃+ φ.range :=
      AddEquiv.ofBijective φ.rangeRestrict ⟨fun _ _ h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
    exact ⟨ι, π, φ, hι, hπ, hexact, hφ1, by rw [Nat.card_congr heq.symm.toEquiv, natCard_zmod' 9 (by decide)]⟩
  · rintro ⟨φ, hcard⟩
    obtain ⟨hfin3, hcard3⟩ := addCircle_three_torsion_finite_and_card_le
    let emb : φ.range → {x : AddCircle (1 : ℝ) // 3 • x = 0} := fun y =>
      ⟨y.1, by
        rcases y.2 with ⟨⟨a, b⟩, h⟩; rw [← h, ← map_nsmul]
        have h3ab : (3 : ℕ) • (a, b) = (0 : ZMod 3 × ZMod 3) := by
          ext <;> (change (3 : ℕ) • _ = (0 : ZMod 3); rw [nsmul_eq_mul, show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul])
        rw [h3ab, map_zero]⟩
    have hinj : Function.Injective emb := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    have hle := Nat.card_le_card_of_injective emb hinj; omega

/-- Counterexample for `m = 5`: `ZMod 25` admits no surjection onto `ZMod 5 × ZMod 5`. -/
theorem zmod25_no_surj_z5_sq : ¬ ∃ ψ : ZMod 25 →+ ZMod 5 × ZMod 5, Function.Surjective ψ := by
  rintro ⟨ψ, hψ⟩
  have h5 : ∀ x : ZMod 5 × ZMod 5, (5 : ℕ) • x = 0 := fun ⟨a, b⟩ => by
    ext <;> (change (5 : ℕ) • _ = (0 : ZMod 5); rw [nsmul_eq_mul, show ((5 : ℕ) : ZMod 5) = 0 by decide, zero_mul])
  have hker : ∀ x : ZMod 25, ψ ((5 : ℕ) • x) = 0 := fun x => by rw [map_nsmul, h5]
  let f : Fin 5 → ZMod 5 × ZMod 5 := fun i => ψ (i.1 : ZMod 25)
  have hf_surj : Function.Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := hψ y
    refine ⟨⟨x.val % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
    dsimp only [f]
    have hx : x = (5 : ℕ) • ((x.val / 5 : ℕ) : ZMod 25) + ((x.val % 5 : ℕ) : ZMod 25) := by
      have hdiv : x.val = 5 * (x.val / 5) + x.val % 5 := (Nat.div_add_mod x.val 5).symm
      conv_lhs => rw [← ZMod.natCast_zmod_val x, hdiv]
      push_cast; rw [nsmul_eq_mul]; simp
    conv_rhs => rw [hx, map_add, hker, zero_add]
  have hle := Nat.card_le_card_of_surjective f hf_surj
  rw [Nat.card_prod, natCard_zmod' 5 (by decide), Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

/-- Master summary bundling `d₂ ∘ d₂ = 0`, all-`m` odd and even `E³` orders, the complete
reduced `Bℤ₂` `E³` page (`1 ≤ d ≤ 5`), odd-`m` Dai–Freed periods, and exact `m = 3` (`ℤ₉`)
and `m = 5` (`ℤ₅ × ℤ₅`) extension pinching with realizations and counterexamples. -/
theorem ahss_cyclic_differentials_master :
    (∀ m p q : ℕ, (ahssD2 m (p - 2) (q + 1)).comp (ahssD2 m p q) = 0) ∧
    (∀ m : ℕ, Odd m →
      (∀ p q : ℕ, ahssD2 m p q = 0) ∧
      (∀ p q : ℕ, 1 ≤ p → p + q = 4 → Subsingleton (ahssE2Spin m p q)) ∧
      (∀ p q : ℕ, 1 ≤ p → p + q = 6 → Subsingleton (ahssE2Spin m p q)) ∧
      ahssE3SpinReducedTotal5Card m = m ^ 2) ∧
    (∀ k : ℕ, 1 ≤ k → ahssE3SpinReducedTotal5Card (2 * k) = 2 * k ^ 2) ∧
    (Nat.card (ahssE3Spin 2 1 0) = 2 ∧
      (∏ p ∈ Finset.Icc 1 2, Nat.card (ahssE3Spin 2 p (2 - p))) = 2 ∧
      (∏ p ∈ Finset.Icc 1 3, Nat.card (ahssE3Spin 2 p (3 - p))) = 8 ∧
      (∏ p ∈ Finset.Icc 1 4, Nat.card (ahssE3Spin 2 p (4 - p))) = 1 ∧
      ahssE3SpinReducedTotal5Card 2 = 2 ∧ ahssE3SpinReducedTotal5Card 4 = 8) ∧
    (∀ m : ℕ, 3 ≤ m → Odd m → 3 ∣ m → lens5DDaiFreedPeriod m = 3 * m) ∧
    (∀ m : ℕ, 3 ≤ m → Odd m → ¬ (3 ∣ m) → lens5DDaiFreedPeriod m = m) ∧
    (∀ (G : Type) [AddCommGroup G] (ι : ZMod 3 →+ G) (π : G →+ ZMod 3),
      Function.Injective ι → Function.Surjective π → ι.range = π.ker →
      ∀ (φ : G →+ AddCircle (1 : ℝ)), Nat.card φ.range = 9 → Nonempty (G ≃+ ZMod 9)) ∧
    (∀ (G : Type) [AddCommGroup G] [Finite G],
      Nat.card G = 25 → ∀ (ψ : G →+ ZMod 5 × ZMod 5), Function.Surjective ψ →
      Nonempty (G ≃+ ZMod 5 × ZMod 5)) ∧
    (¬ ∃ φ : ZMod 3 × ZMod 3 →+ AddCircle (1 : ℝ), Nat.card φ.range = 9) ∧
    (¬ ∃ ψ : ZMod 25 →+ ZMod 5 × ZMod 5, Function.Surjective ψ) :=
  ⟨ahssD2_comp_ahssD2,
   fun m hm => ⟨fun p q => ahssD2_eq_zero_of_odd m p q hm,
     ahssE2Spin_total4_subsingleton_of_odd m hm, ahssE2Spin_total6_subsingleton_of_odd m hm,
     ahssE3SpinReducedTotal5Card_odd m hm⟩,
   ahssE3SpinReducedTotal5Card_even,
   ⟨ahssE3Spin_2_total_cards.1, ahssE3Spin_2_total_cards.2.1, ahssE3Spin_2_total_cards.2.2.1,
    ahssE3Spin_2_total_cards.2.2.2.1, ahssE3Spin_2_total_cards.2.2.2.2, ahssE3SpinReducedTotal5Card_four⟩,
   fun _ hm hodd h3 => lens5DDaiFreedPeriod_odd_of_dvd3 hm hodd h3,
   fun _ hm hodd h3 => lens5DDaiFreedPeriod_odd_of_not_dvd3 hm hodd h3,
   fun _ _ ι π hι hπ hex φ hcard => odd_m3_extension_is_z9 ι π hι hπ hex φ hcard,
   fun _ _ _ hcard ψ hψ => odd_m5_extension_is_z5_sq hcard ψ hψ,
   m3_pinching_sanity.2,
   zmod25_no_surj_z5_sq⟩

end EverythingIsALie.Topology.AHSSCyclicDifferentials
