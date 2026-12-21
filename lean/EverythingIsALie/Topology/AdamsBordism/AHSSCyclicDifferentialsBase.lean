/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.CyclicClassifyingHomologyAndWu

/-!
# Atiyah–Hirzebruch `d₂ = Sq²_*` Differentials and `E³` Page on `Bℤ_m`

Constructs the Spin Atiyah–Hirzebruch spectral sequence `d₂ = Sq²_*` differentials on
`E²_{p, q}(Bℤ_m) = H_p(Bℤ_m, Ω_q^{Spin})` for all `m ≥ 1`, proves `d₂ ∘ d₂ = 0`, defines
`ahssE3Spin m p q = ker d₂ ⧸ im d₂`, and computes the exact `E³` page across all odd `m`,
all even `m = 2k` (`k ≥ 1`), and the complete reduced `Bℤ₂` `E³` page in degrees `1 ≤ d ≤ 5`.
-/

namespace EverythingIsALie.Topology.AHSSCyclicDifferentials

open EverythingIsALie.Topology.BordismHomology

/-! ## Part 1: Exact `d₂ = Sq²_*` Differentials and `E³` Page Definition -/

/-- For every `k : ℕ`, `C(k + 2, 2) * C(k, 2)` is even (`Sq² ∘ Sq² = 0` on `Bℤ_m`). -/
theorem choose_two_mul_choose_two_add_two_even (k : ℕ) :
    Even ((k + 2).choose 2 * k.choose 2) := by
  have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  have hmod : k % 4 < 4 := Nat.mod_lt k (by decide)
  generalize k / 4 = q at hdiv; generalize k % 4 = r at hdiv hmod; subst hdiv
  interval_cases r
  · refine Even.mul_left ?_ _
    cases q with
    | zero => simp
    | succ q =>
      rw [Nat.choose_two_right, show 4 * (q + 1) + 0 - 1 = 4 * q + 3 by omega,
        show (4 * (q + 1) + 0) * (4 * q + 3) = (2 * ((q + 1) * (4 * q + 3))) * 2 by ring,
        Nat.mul_div_cancel _ (by decide)]
      exact even_two_mul _
  · refine Even.mul_left ?_ _
    rw [Nat.choose_two_right, Nat.add_sub_cancel,
      show (4 * q + 1) * (4 * q) = (2 * (q * (4 * q + 1))) * 2 by ring,
      Nat.mul_div_cancel _ (by decide)]
    exact even_two_mul _
  · refine Even.mul_right ?_ _
    rw [Nat.choose_two_right, show 4 * q + 2 + 2 - 1 = 4 * q + 3 by omega,
      show (4 * q + 2 + 2) * (4 * q + 3) = (2 * ((q + 1) * (4 * q + 3))) * 2 by ring,
      Nat.mul_div_cancel _ (by decide)]
    exact even_two_mul _
  · refine Even.mul_right ?_ _
    rw [Nat.choose_two_right, show 4 * q + 3 + 2 - 1 = 4 * q + 4 by omega,
      show (4 * q + 3 + 2) * (4 * q + 4) = (2 * ((q + 1) * (4 * q + 5))) * 2 by ring,
      Nat.mul_div_cancel _ (by decide)]
    exact even_two_mul _

private lemma zmod2_nsmul_even' {n : ℕ} (hn : Even n) (x : ZMod 2) : n • x = 0 := by
  rcases hn with ⟨k, rfl⟩; rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr ⟨k, by omega⟩, zero_mul]

private lemma zmod2_nsmul_odd' {n : ℕ} (hn : Odd n) (x : ZMod 2) : n • x = x := by
  rcases hn with ⟨k, rfl⟩
  rw [nsmul_eq_mul, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr ⟨k, rfl⟩, zero_add, Nat.cast_one, one_mul]

private lemma even_iff_add_two (n : ℕ) : Even n ↔ Even (n + 2) :=
  ⟨fun ⟨t, ht⟩ => ⟨t + 1, by omega⟩, fun ⟨t, ht⟩ => ⟨t - 1, by omega⟩⟩

private lemma cyclicChainDiff_shift2 {m p : ℕ} (hp : 3 ≤ p)
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (a : A) :
    cyclicChainDiff m B (p - 2) (f a) = f (cyclicChainDiff m A p a) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  simp only [show k + 3 - 2 = k + 1 by omega, cyclicChainDiff]
  by_cases h : Even (k + 1)
  · rw [if_pos h, if_pos ((even_iff_add_two (k + 1)).mp h)]; simp
  · rw [if_neg h, if_neg (mt (even_iff_add_two (k + 1)).mpr h)]; simp

private lemma cyclicChainDiff_succ_shift2 {m p : ℕ} (hp : 3 ≤ p)
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (a : A) :
    cyclicChainDiff m B (p - 2 + 1) (f a) = f (cyclicChainDiff m A (p + 1) a) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  simp only [show k + 3 - 2 + 1 = k + 2 by omega, show k + 3 + 1 = k + 4 by omega, cyclicChainDiff]
  by_cases h : Even (k + 2)
  · rw [if_pos h, if_pos ((even_iff_add_two (k + 2)).mp h)]; simp
  · rw [if_neg h, if_neg (mt (even_iff_add_two (k + 2)).mpr h)]; simp

/-- Canonical degree-`(-2)` homology map induced by `f : A →+ B` for `p ≥ 3`. -/
def cyclicHomologyShift2 (m p : ℕ) (hp : 3 ≤ p)
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    cyclicHomology m p A →+ cyclicHomology m (p - 2) B :=
  QuotientAddGroup.lift (cyclicBoundaries m p A)
    ((QuotientAddGroup.mk' (cyclicBoundaries m (p - 2) B)).comp
      ⟨⟨fun x => ⟨f x.1, by
          change cyclicChainDiff m B (p - 2) (f x.1) = 0
          rw [cyclicChainDiff_shift2 hp f x.1, x.2, map_zero]⟩,
        Subtype.ext (map_zero f)⟩, fun _ _ => Subtype.ext (map_add f _ _)⟩)
    (fun x hx => (QuotientAddGroup.eq_zero_iff _).mpr <| by
      rcases hx with ⟨c, hc⟩
      exact ⟨f c, by simpa [cyclicChainDiff_succ_shift2 hp f c] using congrArg f hc⟩)

private lemma cyclicHomologyShift2_mk {m p : ℕ} (hp : 3 ≤ p)
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (x : cyclicCycles m p A) :
    cyclicHomologyShift2 m p hp f (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨f x.1, by
        change cyclicChainDiff m B (p - 2) (f x.1) = 0
        rw [cyclicChainDiff_shift2 hp f x.1, x.2, map_zero]⟩ := rfl

private lemma cyclicHomologyShift2_zero {m p : ℕ} (hp : 3 ≤ p)
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] :
    cyclicHomologyShift2 m p hp (0 : A →+ B) = 0 :=
  AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun _ => rfl

private lemma cyclicHomologyShift2_id_bijective {m p : ℕ} (hp : 3 ≤ p)
    (A : Type*) [AddCommGroup A] :
    Function.Bijective (cyclicHomologyShift2 m p hp (AddMonoidHom.id A)) := by
  have hcyc : ∀ a : A, cyclicChainDiff m A (p - 2) a = cyclicChainDiff m A p a :=
    fun a => cyclicChainDiff_shift2 hp (AddMonoidHom.id A) a
  have hbd : ∀ a : A, cyclicChainDiff m A (p - 2 + 1) a = cyclicChainDiff m A (p + 1) a :=
    fun a => cyclicChainDiff_succ_shift2 hp (AddMonoidHom.id A) a
  let invF : cyclicHomology m (p - 2) A →+ cyclicHomology m p A :=
    QuotientAddGroup.lift (cyclicBoundaries m (p - 2) A)
      ((QuotientAddGroup.mk' (cyclicBoundaries m p A)).comp
        ⟨⟨fun x => ⟨x.1, by change cyclicChainDiff m A p x.1 = 0; rw [← hcyc x.1]; exact x.2⟩,
          rfl⟩, fun _ _ => rfl⟩)
      (fun x hx => (QuotientAddGroup.eq_zero_iff _).mpr <| by
        rcases hx with ⟨c, hc⟩; exact ⟨c, by rw [← hbd c]; exact hc⟩)
  exact ⟨Function.LeftInverse.injective (g := invF) (fun q => QuotientAddGroup.induction_on q fun _ => rfl),
    Function.RightInverse.surjective (g := invF) (fun q => QuotientAddGroup.induction_on q fun _ => rfl)⟩

private lemma cyclicHomologyShift2_surjective_of_odd {m p : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] {f : A →+ B} (hf : Function.Surjective f) :
    Function.Surjective (cyclicHomologyShift2 m p hp f) := fun q =>
  QuotientAddGroup.induction_on q fun y => by
    obtain ⟨a, ha⟩ := hf y.1
    have hzero : cyclicChainDiff m A p a = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
      simp [cyclicChainDiff, Nat.not_even_iff_odd.mpr hodd]
    exact ⟨QuotientAddGroup.mk ⟨a, hzero⟩,
      by rw [cyclicHomologyShift2_mk]; exact congrArg QuotientAddGroup.mk (Subtype.ext ha)⟩

/-- Coefficient homomorphism for `d₂ = Sq²_*` on `E²_{p, q}(Bℤ_m; Ω^{Spin})`. -/
def sq2CoeffHom (p : ℕ) : (q : ℕ) → spinBordismCoeff q →+ spinBordismCoeff (q + 1)
  | 0 => (Nat.choose (p - 2) 2) • Int.castAddHom (ZMod 2)
  | 1 => (Nat.choose (p - 2) 2) • AddMonoidHom.id (ZMod 2)
  | _ + 2 => 0

/-- Atiyah–Hirzebruch `d₂ = Sq²_*` differential `E²_{p, q}(Bℤ_m) →+ E²_{p - 2, q + 1}(Bℤ_m)`. -/
def ahssD2 (m p q : ℕ) : ahssE2Spin m p q →+ ahssE2Spin m (p - 2) (q + 1) :=
  if hp : 3 ≤ p then cyclicHomologyShift2 m p hp (sq2CoeffHom p q) else 0

/-- Exact differential identity `d₂ ∘ d₂ = 0` across all `m, p, q : ℕ`. -/
theorem ahssD2_comp_ahssD2 (m p q : ℕ) :
    (ahssD2 m (p - 2) (q + 1)).comp (ahssD2 m p q) = 0 := by
  unfold ahssD2
  by_cases hp : 3 ≤ p
  · rw [dif_pos hp]
    by_cases hp2 : 3 ≤ p - 2
    · rw [dif_pos hp2]
      cases q with
      | zero =>
        refine AddMonoidHom.ext fun x => QuotientAddGroup.induction_on x fun a => ?_
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, cyclicHomologyShift2_mk]
        let z : ℤ := a.1
        have hev : Even ((p - 2 - 2 + 2).choose 2 * (p - 2 - 2).choose 2) :=
          choose_two_mul_choose_two_add_two_even (p - 2 - 2)
        rw [show p - 2 - 2 + 2 = p - 2 by omega, mul_comm] at hev
        have hz : sq2CoeffHom (p - 2) 1 (sq2CoeffHom p 0 a.1) = 0 := by
          change (Nat.choose (p - 2 - 2) 2) • ((Nat.choose (p - 2) 2) • (z : ZMod 2)) = 0
          rw [← mul_nsmul']; exact zmod2_nsmul_even' hev _
        have hsub0 : (⟨sq2CoeffHom (p - 2) 1 (sq2CoeffHom p 0 a.1), by
            change cyclicChainDiff m (spinBordismCoeff 2) (p - 2 - 2) _ = 0
            rw [hz, map_zero]⟩ : cyclicCycles m (p - 2 - 2) (spinBordismCoeff 2)) = 0 := Subtype.ext hz
        exact (congrArg QuotientAddGroup.mk hsub0).trans (QuotientAddGroup.mk_zero _)
      | succ q' =>
        rw [show sq2CoeffHom (p - 2) (q' + 1 + 1) = 0 from rfl, cyclicHomologyShift2_zero,
          AddMonoidHom.zero_comp]
    · rw [dif_neg hp2, AddMonoidHom.zero_comp]
  · rw [dif_neg hp, AddMonoidHom.comp_zero]

/-! ### Low-Degree Differentials & `E³` Page Definition -/

theorem ahssD2_3_0_eq_zero (m : ℕ) : ahssD2 m 3 0 = 0 := by
  unfold ahssD2; rw [dif_pos (by omega)]
  have h0 : sq2CoeffHom 3 0 = 0 := AddMonoidHom.ext fun (z : ℤ) => by
    change (Nat.choose 1 2) • (z : ZMod 2) = 0; simp
  rw [h0, cyclicHomologyShift2_zero]

theorem ahssD2_3_1_eq_zero (m : ℕ) : ahssD2 m 3 1 = 0 := by
  unfold ahssD2; rw [dif_pos (by omega)]
  have h0 : sq2CoeffHom 3 1 = 0 := AddMonoidHom.ext fun (x : ZMod 2) => by
    change (Nat.choose 1 2) • x = 0; simp
  rw [h0, cyclicHomologyShift2_zero]

theorem ahssD2_6_1_eq_zero (m : ℕ) : ahssD2 m 6 1 = 0 := by
  unfold ahssD2; rw [dif_pos (by omega)]
  have h0 : sq2CoeffHom 6 1 = 0 := AddMonoidHom.ext fun (x : ZMod 2) => by
    change (Nat.choose 4 2) • x = 0; exact zmod2_nsmul_even' ⟨3, by decide⟩ x
  rw [h0, cyclicHomologyShift2_zero]

theorem ahssD2_5_0_surjective (m : ℕ) : Function.Surjective (ahssD2 m 5 0) := by
  unfold ahssD2; rw [dif_pos (by omega)]
  have hsurj : Function.Surjective (sq2CoeffHom 5 0) := fun (y : ZMod 2) => by
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective y
    exact ⟨z, by change (Nat.choose 3 2) • (z : ZMod 2) = y; rw [zmod2_nsmul_odd' ⟨1, by decide⟩, hz]⟩
  exact cyclicHomologyShift2_surjective_of_odd (by omega) ⟨2, rfl⟩ hsurj

theorem ahssD2_4_1_bijective (m : ℕ) : Function.Bijective (ahssD2 m 4 1) := by
  unfold ahssD2; rw [dif_pos (by omega)]
  have heq : sq2CoeffHom 4 1 = AddMonoidHom.id (ZMod 2) := AddMonoidHom.ext fun (x : ZMod 2) => by
    change (Nat.choose 2 2) • x = x; simp
  rw [heq]; exact cyclicHomologyShift2_id_bijective (by omega) (ZMod 2)

noncomputable def ahssD2_4_1_equiv (m : ℕ) : ahssE2Spin m 4 1 ≃+ ahssE2Spin m 2 2 :=
  AddEquiv.ofBijective (ahssD2 m 4 1) (ahssD2_4_1_bijective m)

theorem ahssD2_5_1_bijective (m : ℕ) : Function.Bijective (ahssD2 m 5 1) := by
  unfold ahssD2; rw [dif_pos (by omega)]
  have heq : sq2CoeffHom 5 1 = AddMonoidHom.id (ZMod 2) := AddMonoidHom.ext fun (x : ZMod 2) => by
    change (Nat.choose 3 2) • x = x; exact zmod2_nsmul_odd' ⟨1, by decide⟩ _
  rw [heq]; exact cyclicHomologyShift2_id_bijective (by omega) (ZMod 2)

noncomputable def ahssD2_5_1_equiv (m : ℕ) : ahssE2Spin m 5 1 ≃+ ahssE2Spin m 3 2 :=
  AddEquiv.ofBijective (ahssD2 m 5 1) (ahssD2_5_1_bijective m)

/-- Incoming `d₂`-image in `E²_{p, q}`: `⊥` when `q = 0`, and `range (d₂ : E²_{p+2, q'} → E²_{p, q'+1})`. -/
def ahssD2IncomingRange (m p : ℕ) : (q : ℕ) → AddSubgroup (ahssE2Spin m p q)
  | 0 => ⊥
  | q' + 1 => (ahssD2 m (p + 2) q').range

theorem ahssD2IncomingRange_le_ker (m p q : ℕ) :
    ahssD2IncomingRange m p q ≤ (ahssD2 m p q).ker := by
  cases q with
  | zero => exact bot_le
  | succ q' => rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun (ahssD2_comp_ahssD2 m (p + 2) q') x

abbrev ahssE3Cycles (m p q : ℕ) : AddSubgroup (ahssE2Spin m p q) := (ahssD2 m p q).ker
abbrev ahssE3Boundaries (m p q : ℕ) : AddSubgroup (ahssE3Cycles m p q) :=
  (ahssD2IncomingRange m p q).comap (ahssE3Cycles m p q).subtype
/-- `E³_{p, q}(Bℤ_m; Ω^{Spin}) = ker(d₂ out of (p,q)) ⧸ im(d₂ into (p,q))`. -/
abbrev ahssE3Spin (m p q : ℕ) : Type := ahssE3Cycles m p q ⧸ ahssE3Boundaries m p q
/-- Reduced total-degree-5 `E³` order product `∏_{p=1}^5 |E³_{p, 5 - p}|`. -/
noncomputable def ahssE3SpinReducedTotal5Card (m : ℕ) : ℕ :=
  ∏ p ∈ Finset.Icc 1 5, Nat.card (ahssE3Spin m p (5 - p))

private noncomputable def ahssE3Spin_equiv_ker_of_in_bot {m p q : ℕ}
    (hin : ahssD2IncomingRange m p q = ⊥) : ahssE3Spin m p q ≃+ (ahssD2 m p q).ker :=
  (QuotientAddGroup.quotientAddEquivOfEq (by ext x; simp [ahssE3Boundaries, hin])).trans
    QuotientAddGroup.quotientBot

private noncomputable def ahssE3Spin_equiv_E2_of_zero {m p q : ℕ}
    (hout : ahssD2 m p q = 0) (hin : ahssD2IncomingRange m p q = ⊥) :
    ahssE3Spin m p q ≃+ ahssE2Spin m p q :=
  (ahssE3Spin_equiv_ker_of_in_bot hin).trans
    ((AddEquiv.addSubgroupCongr (by rw [hout]; simp)).trans AddSubgroup.topEquiv)

private lemma ahssE3Spin_subsingleton_of_in_surj {m p q' : ℕ}
    (hsurj : Function.Surjective (ahssD2 m (p + 2) q')) :
    Subsingleton (ahssE3Spin m p (q' + 1)) :=
  ⟨fun x y => QuotientAddGroup.induction_on x fun a => QuotientAddGroup.induction_on y fun b =>
    (QuotientAddGroup.eq).mpr (hsurj (-a.1 + b.1))⟩

private lemma ahssE3Spin_subsingleton_of_out_inj {m p q : ℕ}
    (hinj : Function.Injective (ahssD2 m p q)) : Subsingleton (ahssE3Spin m p q) :=
  have hsub : Subsingleton (ahssE3Cycles m p q) := ⟨fun a b => Subtype.ext (hinj (by rw [a.2, b.2]))⟩
  ⟨fun x y => QuotientAddGroup.induction_on x fun a => QuotientAddGroup.induction_on y fun b =>
    congrArg QuotientAddGroup.mk (hsub.elim a b)⟩

private lemma ahssE3Spin_subsingleton_of_E2 {m p q : ℕ} (h : Subsingleton (ahssE2Spin m p q)) :
    Subsingleton (ahssE3Spin m p q) :=
  ⟨fun x y => QuotientAddGroup.induction_on x fun a => QuotientAddGroup.induction_on y fun b =>
    congrArg QuotientAddGroup.mk (Subtype.ext (h.elim a.1 b.1))⟩

/-! ## Part 2: Exact `E³` Page Computations Across All `m ≥ 1` -/

private lemma nat_gcd_two_of_odd' {m : ℕ} (hm : Odd m) : Nat.gcd m 2 = 1 := by
  rcases hm with ⟨k, rfl⟩
  have hle : Nat.gcd (2 * k + 1) 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
  have hpos : 0 < Nat.gcd (2 * k + 1) 2 := Nat.gcd_pos_of_pos_right _ (by decide)
  have hne2 : Nat.gcd (2 * k + 1) 2 ≠ 2 := fun h => by
    have hd := Nat.gcd_dvd_left (2 * k + 1) 2; rw [h] at hd; omega
  omega

private lemma natCard_zmod' (n : ℕ) (hn : 1 ≤ n) : Nat.card (ZMod n) = n := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩; rw [Nat.card_eq_fintype_card, ZMod.card]

/-- For odd `m`, `H_p(Bℤ_m, ℤ₂) = 0` for every `p ≥ 1`. -/
theorem cyclicHomology_zmod2_subsingleton_of_odd {m p : ℕ} (hm : Odd m) (hp : 1 ≤ p) :
    Subsingleton (cyclicHomology m p (ZMod 2)) := by
  have : Subsingleton (ZMod (Nat.gcd m 2)) := by rw [nat_gcd_two_of_odd' hm]; infer_instance
  rcases Nat.even_or_odd p with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [show p = 2 * (t - 1) + 2 by omega]; exact (cyclicHomology_even_succ_zmod2 m (t - 1)).toEquiv.subsingleton
  · rw [show p = 2 * t + 1 by omega]; exact (cyclicHomology_odd_zmod2 m t).toEquiv.subsingleton

/-- For every odd `m`, every `d₂` differential vanishes identically. -/
theorem ahssD2_eq_zero_of_odd (m p q : ℕ) (hm : Odd m) : ahssD2 m p q = 0 := by
  unfold ahssD2
  by_cases hp : 3 ≤ p
  · rw [dif_pos hp]
    match q with
    | 0 => exact AddMonoidHom.ext fun _ => (cyclicHomology_zmod2_subsingleton_of_odd hm (p := p - 2) (by omega)).elim _ _
    | 1 => exact AddMonoidHom.ext fun _ => (cyclicHomology_zmod2_subsingleton_of_odd hm (p := p - 2) (by omega)).elim _ _
    | q'' + 2 => rw [show sq2CoeffHom p (q'' + 2) = 0 from rfl, cyclicHomologyShift2_zero]
  · rw [dif_neg hp]

/-- For every odd `m`, `E³_{p, q}(Bℤ_m) ≃+ E²_{p, q}(Bℤ_m)`. -/
noncomputable def ahssE3Spin_equiv_E2_of_odd (m p q : ℕ) (hm : Odd m) :
    ahssE3Spin m p q ≃+ ahssE2Spin m p q :=
  ahssE3Spin_equiv_E2_of_zero (ahssD2_eq_zero_of_odd m p q hm) <| by
    cases q with | zero => rfl | succ q' => simp [ahssD2IncomingRange, ahssD2_eq_zero_of_odd m (p + 2) q' hm]

/-- For every odd `m`, all reduced `E²` entries in total degrees `4` and `6` vanish. -/
theorem ahssE2Spin_total4_subsingleton_of_odd (m : ℕ) (hm : Odd m) (p q : ℕ)
    (hp : 1 ≤ p) (hd : p + q = 4) : Subsingleton (ahssE2Spin m p q) := by
  have hm1 : 1 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  have hp4 : p ≤ 4 := by omega
  interval_cases p
  · rw [show q = 3 by omega]; exact cyclicHomology_punit_subsingleton m 1
  · rw [show q = 2 by omega]; exact cyclicHomology_zmod2_subsingleton_of_odd hm (by omega)
  · rw [show q = 1 by omega]; exact cyclicHomology_zmod2_subsingleton_of_odd hm (by omega)
  · rw [show q = 0 by omega]; exact cyclicHomology_even_succ_int_subsingleton m 1 hm1

theorem ahssE2Spin_total6_subsingleton_of_odd (m : ℕ) (hm : Odd m) (p q : ℕ)
    (hp : 1 ≤ p) (hd : p + q = 6) : Subsingleton (ahssE2Spin m p q) := by
  have hm1 : 1 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  have hp6 : p ≤ 6 := by omega
  interval_cases p
  · rw [show q = 5 by omega]; exact cyclicHomology_punit_subsingleton m 1
  · rw [show q = 4 by omega]; exact cyclicHomology_even_succ_int_subsingleton m 0 hm1
  · rw [show q = 3 by omega]; exact cyclicHomology_punit_subsingleton m 3
  · rw [show q = 2 by omega]; exact cyclicHomology_zmod2_subsingleton_of_odd hm (by omega)
  · rw [show q = 1 by omega]; exact cyclicHomology_zmod2_subsingleton_of_odd hm (by omega)
  · rw [show q = 0 by omega]; exact cyclicHomology_even_succ_int_subsingleton m 2 hm1

/-- For every odd `m`, `∏_{p=1}^5 |E³_{p, 5 - p}(Bℤ_m)| = m²`. -/
theorem ahssE3SpinReducedTotal5Card_odd (m : ℕ) (hm : Odd m) :
    ahssE3SpinReducedTotal5Card m = m ^ 2 := by
  have hcard_eq : ∀ p ∈ Finset.Icc 1 5, Nat.card (ahssE3Spin m p (5 - p)) = Nat.card (ahssE2Spin m p (5 - p)) :=
    fun p _ => Nat.card_congr (ahssE3Spin_equiv_E2_of_odd m p (5 - p) hm).toEquiv
  have h0 : Nat.card (ahssE2Spin m 0 5) = 1 := have := ahssE2Spin_0_5_subsingleton m; Nat.card_unique
  have htot := ahssE2SpinTotal5Card_odd m hm
  unfold ahssE3SpinReducedTotal5Card
  rw [Finset.prod_congr rfl hcard_eq, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [ahssE2SpinTotal5Card, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, h0] at htot
  linarith

/-! ### General Even `m = 2k` (`k ≥ 1`) and Complete `Bℤ₂` `E³` Page -/

theorem ahssE3Spin_4_1_subsingleton (m : ℕ) : Subsingleton (ahssE3Spin m 4 1) :=
  ahssE3Spin_subsingleton_of_out_inj (ahssD2_4_1_bijective m).1
theorem ahssE3Spin_3_2_subsingleton (m : ℕ) : Subsingleton (ahssE3Spin m 3 2) :=
  ahssE3Spin_subsingleton_of_in_surj (ahssD2_5_1_bijective m).2
theorem ahssE3Spin_2_3_subsingleton (m : ℕ) : Subsingleton (ahssE3Spin m 2 3) :=
  ahssE3Spin_subsingleton_of_E2 (ahssE2Spin_2_3_subsingleton m)
theorem ahssE3Spin_3_1_subsingleton (m : ℕ) : Subsingleton (ahssE3Spin m 3 1) :=
  ahssE3Spin_subsingleton_of_in_surj (ahssD2_5_0_surjective m)
theorem ahssE3Spin_2_2_subsingleton (m : ℕ) : Subsingleton (ahssE3Spin m 2 2) :=
  ahssE3Spin_subsingleton_of_in_surj (ahssD2_4_1_bijective m).2

noncomputable def ahssE3Spin_1_4_equiv (m : ℕ) [NeZero m] : ahssE3Spin m 1 4 ≃+ ZMod m :=
  (ahssE3Spin_equiv_E2_of_zero (by simp [ahssD2])
    (by simp [ahssD2IncomingRange, ahssD2, sq2CoeffHom, cyclicHomologyShift2_zero])).trans
    (ahssE2Spin_1_4 m)

/-- For every even `m = 2k` (`k ≥ 1`), `E³_{5, 0}(Bℤ_{2k}) ≃+ ZMod k`. -/
noncomputable def ahssE3Spin_5_0_even (k : ℕ) (hk : 1 ≤ k) : ahssE3Spin (2 * k) 5 0 ≃+ ZMod k := by
  have : NeZero k := ⟨by omega⟩; have : NeZero (2 * k) := ⟨by omega⟩
  refine (ahssE3Spin_equiv_ker_of_in_bot rfl).trans ?_
  have hmem : ∀ z : ℤ, z ∈ cyclicCycles (2 * k) 5 (spinBordismCoeff 0) := fun z => by
    change cyclicChainDiff (2 * k) ℤ 5 z = 0; simp [cyclicChainDiff, show ¬ Even 5 by decide]
  let mk5 : ℤ → ahssE2Spin (2 * k) 5 0 := fun a =>
    QuotientAddGroup.mk (s := cyclicBoundaries (2 * k) 5 (spinBordismCoeff 0)) ⟨a, hmem a⟩
  have hker_iff : ∀ a : ℤ, mk5 a ∈ (ahssD2 (2 * k) 5 0).ker ↔ (2 : ℤ) ∣ a := fun a => by
    change ahssD2 (2 * k) 5 0 (mk5 a) = 0 ↔ (2 : ℤ) ∣ a
    unfold ahssD2; rw [dif_pos (by omega), cyclicHomologyShift2_mk, QuotientAddGroup.eq_zero_iff]
    change (Nat.choose 3 2) • (a : ZMod 2) ∈ (cyclicChainDiff (2 * k) (ZMod 2) 4).range ↔ _
    rw [zmod2_nsmul_odd' ⟨1, by decide⟩, show cyclicChainDiff (2 * k) (ZMod 2) 4 = nsmulAddMonoidHom (2 * k) by
      simp [cyclicChainDiff, show Even 4 by decide]]
    refine ⟨fun ⟨c, hc⟩ => (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp
        (by rw [← hc]; exact zmod2_nsmul_even' ⟨k, by omega⟩ c),
      fun hdvd => ⟨0, by simp [(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr hdvd]⟩⟩
  let g : ℤ →+ (ahssD2 (2 * k) 5 0).ker :=
    { toFun := fun z => ⟨mk5 (2 * z), (hker_iff (2 * z)).mpr ⟨z, rfl⟩⟩
      map_zero' := Subtype.ext <| by change mk5 (2 * 0) = mk5 0; rw [mul_zero]
      map_add' := fun x y => Subtype.ext <| by
        change mk5 (2 * (x + y)) = mk5 (2 * x) + mk5 (2 * y)
        dsimp only [mk5]; rw [← QuotientAddGroup.mk_add]
        exact congrArg QuotientAddGroup.mk (Subtype.ext (by change 2 * (x + y) = 2 * x + 2 * y; ring)) }
  have hgsurj : Function.Surjective g := fun ⟨q, hq⟩ =>
    QuotientAddGroup.induction_on q (fun x hx => by
      obtain ⟨z, hz⟩ := (hker_iff x.1).mp hx
      exact ⟨z, Subtype.ext (congrArg QuotientAddGroup.mk (Subtype.ext hz.symm))⟩) hq
  have hgker : g.ker = (Int.castAddHom (ZMod k)).ker := by
    ext z; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, Subtype.ext_iff]
    change mk5 (2 * z) = 0 ↔ (z : ZMod k) = 0
    rw [QuotientAddGroup.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (2 * z : ℤ) ∈ (cyclicChainDiff (2 * k) ℤ 6).range ↔ (k : ℤ) ∣ z
    rw [show cyclicChainDiff (2 * k) ℤ 6 = nsmulAddMonoidHom (2 * k) by
      simp [cyclicChainDiff, show Even 6 by decide]]
    refine ⟨fun ⟨c, hc⟩ => ⟨c, by linarith [show (2 * k : ℤ) * c = 2 * z by simpa [nsmul_eq_mul] using hc]⟩,
      fun ⟨c, hc⟩ => ⟨c, by simp [hc]; ring⟩⟩
  exact ((QuotientAddGroup.quotientKerEquivOfSurjective g hgsurj).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hgker)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (Int.castAddHom (ZMod k)) ZMod.intCast_surjective)

/-- For every even `m = 2k` (`k ≥ 1`), `∏_{p=1}^5 |E³_{p, 5 - p}(Bℤ_{2k})| = 2 k²`. -/
theorem ahssE3SpinReducedTotal5Card_even (k : ℕ) (hk : 1 ≤ k) :
    ahssE3SpinReducedTotal5Card (2 * k) = 2 * k ^ 2 := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have h1 : Nat.card (ahssE3Spin (2 * k) 1 4) = 2 * k := by
    rw [Nat.card_congr (ahssE3Spin_1_4_equiv (2 * k)).toEquiv, natCard_zmod' (2 * k) (by omega)]
  have h2 : Nat.card (ahssE3Spin (2 * k) 2 3) = 1 := have := ahssE3Spin_2_3_subsingleton (2 * k); Nat.card_unique
  have h3 : Nat.card (ahssE3Spin (2 * k) 3 2) = 1 := have := ahssE3Spin_3_2_subsingleton (2 * k); Nat.card_unique
  have h4 : Nat.card (ahssE3Spin (2 * k) 4 1) = 1 := have := ahssE3Spin_4_1_subsingleton (2 * k); Nat.card_unique
  have h5 : Nat.card (ahssE3Spin (2 * k) 5 0) = k := by
    rw [Nat.card_congr (ahssE3Spin_5_0_even k hk).toEquiv, natCard_zmod' k hk]
  unfold ahssE3SpinReducedTotal5Card
  rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton, h1, h2, h3, h4, h5]
  ring

/-- Complete reduced `E³` page for `Bℤ₂` in total degrees `1 ≤ p + q ≤ 5`, `p ≥ 1`. -/
noncomputable def ahssE3Spin_2_1_0 : ahssE3Spin 2 1 0 ≃+ ZMod 2 :=
  (ahssE3Spin_equiv_E2_of_zero (by simp [ahssD2]) rfl).trans (cyclicHomology_odd_int 2 0)
noncomputable def ahssE3Spin_2_1_1 : ahssE3Spin 2 1 1 ≃+ ZMod 2 :=
  (ahssE3Spin_equiv_E2_of_zero (by simp [ahssD2])
    (by simp [ahssD2IncomingRange, ahssD2_3_0_eq_zero])).trans (cyclicHomology_odd_zmod2 2 0)
noncomputable def ahssE3Spin_2_3_0 : ahssE3Spin 2 3 0 ≃+ ZMod 2 :=
  (ahssE3Spin_equiv_E2_of_zero (ahssD2_3_0_eq_zero 2) rfl).trans (cyclicHomology_odd_int 2 1)
noncomputable def ahssE3Spin_2_2_1 : ahssE3Spin 2 2 1 ≃+ ZMod 2 := by
  have h40 : Subsingleton (ahssE2Spin 2 4 0) := cyclicHomology_even_succ_int_subsingleton 2 1 (by omega)
  have hd40 : ahssD2 2 4 0 = 0 := AddMonoidHom.ext fun x => by rw [h40.elim x 0, map_zero]; rfl
  exact (ahssE3Spin_equiv_E2_of_zero (by simp [ahssD2])
    (by simp [ahssD2IncomingRange, hd40])).trans (cyclicHomology_even_succ_zmod2 2 0)
noncomputable def ahssE3Spin_2_1_2 : ahssE3Spin 2 1 2 ≃+ ZMod 2 :=
  (ahssE3Spin_equiv_E2_of_zero (by simp [ahssD2])
    (by simp [ahssD2IncomingRange, ahssD2_3_1_eq_zero])).trans (cyclicHomology_odd_zmod2 2 0)

theorem ahssE3Spin_2_total4_subsingleton (p q : ℕ) (hp : 1 ≤ p) (hd : p + q = 4) :
    Subsingleton (ahssE3Spin 2 p q) := by
  have hp4 : p ≤ 4 := by omega
  interval_cases p
  · rw [show q = 3 by omega]; exact ahssE3Spin_subsingleton_of_E2 (m := 2) (p := 1) (q := 3) (cyclicHomology_punit_subsingleton 2 1)
  · rw [show q = 2 by omega]; exact ahssE3Spin_2_2_subsingleton 2
  · rw [show q = 1 by omega]; exact ahssE3Spin_3_1_subsingleton 2
  · rw [show q = 0 by omega]; exact ahssE3Spin_subsingleton_of_E2 (m := 2) (p := 4) (q := 0) (cyclicHomology_even_succ_int_subsingleton 2 1 (by omega))

theorem ahssE3Spin_2_5_0_subsingleton : Subsingleton (ahssE3Spin 2 5 0) :=
  (ahssE3Spin_5_0_even 1 le_rfl).toEquiv.subsingleton

/-- Total reduced `E³` orders on `Bℤ₂` in degrees `d = 1, 2, 3, 4, 5` are `2, 2, 8, 1, 2`. -/
theorem ahssE3Spin_2_total_cards :
    Nat.card (ahssE3Spin 2 1 0) = 2 ∧
    (∏ p ∈ Finset.Icc 1 2, Nat.card (ahssE3Spin 2 p (2 - p))) = 2 ∧
    (∏ p ∈ Finset.Icc 1 3, Nat.card (ahssE3Spin 2 p (3 - p))) = 8 ∧
    (∏ p ∈ Finset.Icc 1 4, Nat.card (ahssE3Spin 2 p (4 - p))) = 1 ∧
    ahssE3SpinReducedTotal5Card 2 = 2 := by
  have hc10 : Nat.card (ahssE3Spin 2 1 0) = 2 := by rw [Nat.card_congr ahssE3Spin_2_1_0.toEquiv, natCard_zmod' 2 (by decide)]
  have hc20 : Nat.card (ahssE3Spin 2 2 0) = 1 :=
    have := ahssE3Spin_subsingleton_of_E2 (m := 2) (p := 2) (q := 0) (cyclicHomology_even_succ_int_subsingleton 2 0 (by omega))
    Nat.card_unique
  have hc11 : Nat.card (ahssE3Spin 2 1 1) = 2 := by rw [Nat.card_congr ahssE3Spin_2_1_1.toEquiv, natCard_zmod' 2 (by decide)]
  have hc30 : Nat.card (ahssE3Spin 2 3 0) = 2 := by rw [Nat.card_congr ahssE3Spin_2_3_0.toEquiv, natCard_zmod' 2 (by decide)]
  have hc21 : Nat.card (ahssE3Spin 2 2 1) = 2 := by rw [Nat.card_congr ahssE3Spin_2_2_1.toEquiv, natCard_zmod' 2 (by decide)]
  have hc12 : Nat.card (ahssE3Spin 2 1 2) = 2 := by rw [Nat.card_congr ahssE3Spin_2_1_2.toEquiv, natCard_zmod' 2 (by decide)]
  refine ⟨hc10, ?_, ?_, ?_, by simpa using ahssE3SpinReducedTotal5Card_even 1 le_rfl⟩
  · rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_insert (by decide), Finset.prod_singleton]; simp [hc11, hc20]
  · rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]; simp [hc12, hc21, hc30]
  · exact Finset.prod_eq_one fun p hp => by
      rcases Finset.mem_Icc.mp hp with ⟨hp1, hp4⟩
      have := ahssE3Spin_2_total4_subsingleton p (4 - p) hp1 (by omega); exact Nat.card_unique

theorem ahssE3SpinReducedTotal5Card_four : ahssE3SpinReducedTotal5Card 4 = 8 := by
  simpa using ahssE3SpinReducedTotal5Card_even 2 (by decide)


end EverythingIsALie.Topology.AHSSCyclicDifferentials
