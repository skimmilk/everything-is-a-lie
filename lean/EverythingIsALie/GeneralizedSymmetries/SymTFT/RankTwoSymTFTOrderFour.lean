/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SymTFT.RankTwoSymTFTComposite

/-!
# Complete classification of bosonic Lagrangian subgroups for `ℤ_4 × ℤ_4` SymTFT

Classifies all bosonic Lagrangian subgroups of `Charge 4` via modulo-`2` reduction
`red2 : Charge 4 →+ Charge 2`. Every bosonic subgroup of `Charge 2` has cardinality `1`, `2`,
or `4`, partitioning `{L : AddSubgroup (Charge 4) // IsLagrangian 4 L}` into three disjoint
strata:

1. **Rank 0 (`1` subgroup):** `squareSublattice 2 = 2 • Charge 4` (self-dual under `emDuality 4`).
2. **Rank 1 mixed (`9` subgroups, type `ℤ_4 × ℤ_2 × ℤ_2`):** `mixedLag4 v` indexed by the `9`
   nonzero isotropic vectors `v : IsoNz2` of `Charge 2`, with one self-dual subgroup at
   `((1, 1), (1, 1))` and four electric–magnetic swapped pairs.
3. **Rank 2 (`12` subgroups, type `(ℤ_4)^2`):** two lifts of each of the `6` bosonic Lagrangian
   subgroups of `Charge 2`, generated from `twistGraph` by `emDuality 4` and partial swaps.

This yields an explicit bijection and the exact count `22 > 2 * 4 + 2 = 10`, together with the
master summary theorem for composite orders.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTComposite

open EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFT

/-! ### 1. Modulo-`2` reduction and bosonic cardinality bound on `Charge 2` -/

/-- Ring homomorphism reducing `ZMod 4` modulo `2`. -/
def cast2 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private theorem cast2_val (a : ZMod 4) : cast2 a = (a.val : ZMod 2) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact map_natCast cast2 a.val

private theorem cast2_valLift (a : ZMod 2) : cast2 (a.val : ZMod 4) = a := by rw [map_natCast, ZMod.natCast_zmod_val]

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩; interval_cases v <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem zmod4_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  rcases a with ⟨v, hv⟩; interval_cases v <;>
    (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
           | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)))

private theorem cast2_eq_zero_iff (a : ZMod 4) : cast2 a = 0 ↔ ∃ b : ZMod 4, 2 • b = a := by
  rcases zmod4_cases a with rfl | rfl | rfl | rfl <;> rw [cast2_val]
  · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun ⟨b, h⟩ => by rcases zmod4_cases b with rfl | rfl | rfl | rfl <;> cases h⟩
  · exact ⟨fun _ => ⟨1, rfl⟩, fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun ⟨b, h⟩ => by rcases zmod4_cases b with rfl | rfl | rfl | rfl <;> cases h⟩

private theorem two_mul_eq_zero_iff_cast2 (a : ZMod 4) : 2 * a = 0 ↔ cast2 a = 0 := by
  rcases zmod4_cases a with rfl | rfl | rfl | rfl <;> rw [cast2_val] <;> decide

/-- Coordinatewise reduction modulo `2` from `Charge 4` to `Charge 2`. -/
def red2 : Charge 4 →+ Charge 2 :=
  ⟨⟨fun x => ((cast2 x.1.1, cast2 x.1.2), (cast2 x.2.1, cast2 x.2.2)), by simp⟩,
    fun x y => by ext <;> simp [map_add]⟩

private theorem red2_spinExponent (x : Charge 4) : spinExponent (red2 x) = cast2 (spinExponent x) := by
  simp [red2, spinExponent, pairing, map_add, map_mul]

private theorem red2_braidingExponent (x y : Charge 4) : braidingExponent (red2 x) (red2 y) = cast2 (braidingExponent x y) := by
  simp [red2, braidingExponent, pairing, map_add, map_mul]

theorem red2_eq_zero_iff (x : Charge 4) : red2 x = 0 ↔ x ∈ squareSublattice 2 := by
  rcases x with ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  change ((cast2 e₁, cast2 e₂), (cast2 m₁, cast2 m₂)) = 0 ↔ _
  simp only [Prod.mk_eq_zero, cast2_eq_zero_iff]
  exact ⟨fun ⟨⟨⟨u₁, h₁⟩, ⟨u₂, h₂⟩⟩, ⟨⟨v₁, h₃⟩, ⟨v₂, h₄⟩⟩⟩ =>
      ⟨((u₁, u₂), (v₁, v₂)), Prod.ext (Prod.ext h₁ h₂) (Prod.ext h₃ h₄)⟩,
    fun ⟨⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩, h⟩ =>
      ⟨⟨⟨u₁, congrArg (fun z : Charge 4 => z.1.1) h⟩, ⟨u₂, congrArg (fun z : Charge 4 => z.1.2) h⟩⟩,
       ⟨⟨v₁, congrArg (fun z : Charge 4 => z.2.1) h⟩, ⟨v₂, congrArg (fun z : Charge 4 => z.2.2) h⟩⟩⟩⟩

private theorem red2_map_comm (e4 : Charge 4 ≃+ Charge 4) (e2 : Charge 2 ≃+ Charge 2)
    (hc : ∀ x, red2 (e4 x) = e2 (red2 x)) (L : AddSubgroup (Charge 4)) :
    (L.map e4.toAddMonoidHom).map red2 = (L.map red2).map e2.toAddMonoidHom := by
  ext y; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨red2 x, ⟨x, hx, rfl⟩, (hc x).symm⟩,
    by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨e4 x, ⟨x, hx, rfl⟩, hc x⟩⟩

private def braidHom2 (v : Charge 2) : Charge 2 →+ ZMod 2 :=
  ⟨⟨fun z => braidingExponent v z, by simp [braidingExponent, pairing]⟩, braiding_add_right v⟩

private theorem braidHom2_ker_card {v : Charge 2} (hv : v ≠ 0) : Nat.card (braidHom2 v).ker = 8 := by
  have hex : ∀ x : Charge 2, x ≠ 0 → ∃ z : Charge 2, braidingExponent x z = 1 := by decide
  obtain ⟨z₀, hz₀⟩ := hex v hv
  have htop : (braidHom2 v).range = ⊤ := eq_top_iff.mpr fun c _ => by
    rcases zmod2_cases c with rfl | rfl; exact ⟨0, map_zero _⟩; exact ⟨z₀, hz₀⟩
  have htop_card : Nat.card (braidHom2 v).range = 2 := by rw [htop]; simp
  have hs := nat_card_range_mul_ker (braidHom2 v)
  rw [htop_card, card_charge] at hs; omega

private theorem bosonic_charge2_card_cases {B : AddSubgroup (Charge 2)} (hB : Bosonic B) :
    Nat.card B = 1 ∨ Nat.card B = 2 ∨ Nat.card B = 4 := by
  have hdvd : Nat.card B ∣ 16 := by simpa [card_charge 2] using nat_card_subgroup_dvd B
  have hpos : 0 < Nat.card B := Nat.card_pos
  have hle4 : Nat.card B ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hne : ∃ v ∈ B, v ≠ 0 := by
      by_contra hall; push Not at hall
      have hbot : B = ⊥ := eq_bot_iff.mpr fun y hy => hall y hy
      have h1 : Nat.card B = 1 := by rw [hbot]; exact Nat.card_unique
      omega
    obtain ⟨v, hvB, hv0⟩ := hne
    have hle_ker : B ≤ (braidHom2 v).ker := fun y hy => hB.braidingExponent_zero hvB hy
    have hker8 := braidHom2_ker_card hv0
    have hcard_le8 : Nat.card B ≤ 8 := by
      have : Fintype B := Fintype.ofFinite B; have : Fintype (braidHom2 v).ker := Fintype.ofFinite _
      rw [← hker8, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective (fun x : B => (⟨x.1, hle_ker x.2⟩ : (braidHom2 v).ker))
        fun _ _ h => Subtype.ext (congrArg (Subtype.val : (braidHom2 v).ker → Charge 2) h)
    have h8 : Nat.card B = 8 := by
      have hc : Nat.card B = 5 ∨ Nat.card B = 6 ∨ Nat.card B = 7 ∨ Nat.card B = 8 := by omega
      rcases hc with h | h | h | h <;> first | exact h | (rw [h] at hdvd; norm_num at hdvd)
    have hEq := addSubgroup_eq_of_le_of_card_eq hle_ker (h8.trans hker8.symm)
    have hnb : ∀ x : Charge 2, x ≠ 0 → ∃ y : Charge 2, braidingExponent x y = 0 ∧ spinExponent y ≠ 0 := by decide
    obtain ⟨y, hyker, hysp⟩ := hnb v hv0
    exact hysp (hB y (hEq ▸ hyker))
  have h4 : Nat.card B = 1 ∨ Nat.card B = 2 ∨ Nat.card B = 3 ∨ Nat.card B = 4 := by omega
  rcases h4 with h | h | h | h <;>
    first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h) | (rw [h] at hdvd; norm_num at hdvd)

/-! ### 2. Rank-1 mixed Lagrangian subgroups of `Charge 4` (type `ℤ_4 × ℤ_2 × ℤ_2`) -/

/-- The `9` nonzero isotropic vectors of `Charge 2`, indexing the `9` mixed-rank bosonic
Lagrangian subgroups of `Charge 4`. -/
abbrev IsoNz2 := {v : Charge 2 // v ≠ 0 ∧ spinExponent v = 0}

theorem isoNz2_card : Nat.card IsoNz2 = 9 := by rw [Nat.card_eq_fintype_card]; decide

private def valLift4 (v : Charge 2) : Charge 4 :=
  (((v.1.1.val : ZMod 4), (v.1.2.val : ZMod 4)), ((v.2.1.val : ZMod 4), (v.2.2.val : ZMod 4)))

private theorem red2_valLift4 (v : Charge 2) : red2 (valLift4 v) = v := by
  rcases v with ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  exact Prod.ext (Prod.ext (cast2_valLift e₁) (cast2_valLift e₂)) (Prod.ext (cast2_valLift m₁) (cast2_valLift m₂))

/-- Canonical bosonic lift of a nonzero isotropic vector in `Charge 2` to `Charge 4`. -/
def liftIso2 (v : Charge 2) : Charge 4 := if v = ((1, 1), (1, 1)) then ((1, 1), (1, 3)) else valLift4 v

private theorem red2_liftIso2 (v : Charge 2) : red2 (liftIso2 v) = v := by
  by_cases h : v = ((1, 1), (1, 1))
  · subst h; have h3 : cast2 (3 : ZMod 4) = 1 := by rw [cast2_val]; decide
    simp [liftIso2, red2, h3]
  · simp [liftIso2, h, red2_valLift4]

private theorem spinExponent_liftIso2 (v : IsoNz2) : spinExponent (liftIso2 v.1) = 0 :=
  (by decide : ∀ x : Charge 2, spinExponent x = 0 → spinExponent (liftIso2 x) = 0) v.1 v.2.2

private theorem charge2_add_self : ∀ x : Charge 2, x + x = 0 := by decide
private theorem charge2_neg_eq : ∀ x : Charge 2, -x = x := by decide

/-- The mixed-rank (`ℤ_4 × ℤ_2 × ℤ_2`) bosonic Lagrangian subgroup of `Charge 4` attached to a
nonzero isotropic vector `v : IsoNz2`. -/
def mixedLag4 (v : IsoNz2) : AddSubgroup (Charge 4) where
  carrier := {x | (red2 x = 0 ∨ red2 x = v.1) ∧ braidingExponent (liftIso2 v.1) x = 0}
  zero_mem' := ⟨Or.inl (map_zero red2), by simp [braidingExponent, pairing]⟩
  add_mem' := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ =>
    ⟨by rw [map_add]; rcases hx1 with h | h <;> rcases hy1 with g | g <;> rw [h, g]
        · exact Or.inl (add_zero _)
        · exact Or.inr (zero_add _)
        · exact Or.inr (add_zero _)
        · exact Or.inl (charge2_add_self _),
     by rw [braiding_add_right, hx2, hy2, add_zero]⟩
  neg_mem' := fun ⟨hx1, hx2⟩ =>
    ⟨by rw [map_neg, charge2_neg_eq]; exact hx1, by rw [braiding_neg_right, hx2, neg_zero]⟩

theorem liftIso2_mem_mixedLag4 (v : IsoNz2) : liftIso2 v.1 ∈ mixedLag4 v :=
  ⟨Or.inr (red2_liftIso2 v.1), by rw [braiding_self, spinExponent_liftIso2 v, mul_zero]⟩

theorem mixedLag4_bosonic (v : IsoNz2) : Bosonic (mixedLag4 v) := fun x ⟨hx1, hx2⟩ => by
  rcases hx1 with h0 | hv
  · exact squareSublattice_bosonic 2 x ((red2_eq_zero_iff x).mp h0)
  · have hsp_sub := squareSublattice_bosonic 2 (x - liftIso2 v.1)
      ((red2_eq_zero_iff (x - liftIso2 v.1)).mp (by rw [map_sub, hv, red2_liftIso2, sub_self]))
    have hbr_sub : braidingExponent (liftIso2 v.1) (x - liftIso2 v.1) = 0 := by
      rw [sub_eq_add_neg, braiding_add_right, braiding_neg_right, hx2, braiding_self,
        spinExponent_liftIso2 v, mul_zero, neg_zero, add_zero]
    rw [show x = liftIso2 v.1 + (x - liftIso2 v.1) by abel, spinExponent_add,
      spinExponent_liftIso2 v, hsp_sub, hbr_sub, add_zero, add_zero]

private theorem braiding_two_smul (w z : Charge 4) :
    braidingExponent w (2 • z) = 0 ↔ braidingExponent (red2 w) (red2 z) = 0 := by
  rw [show braidingExponent w (2 • z) = 2 * braidingExponent w z by
    simp only [braidingExponent, pairing, two_smul, Prod.fst_add, Prod.snd_add]; ring,
    red2_braidingExponent, two_mul_eq_zero_iff_cast2]

private theorem squareSublatticeEquiv_two_val (z : Charge 2) : (squareSublatticeEquiv 2 z).1 = 2 • valLift4 z := by
  ext <;> simp [squareSublatticeEquiv, mulEmbedCharge, mulEmbedZMod, valLift4, nsmul_eq_mul]

private theorem red2_map_mixedLag4_card (v : IsoNz2) : Nat.card ((mixedLag4 v).map red2) = 2 := by
  let e : Bool ≃ (mixedLag4 v).map red2 := Equiv.ofBijective
    (fun b => if b then ⟨v.1, ⟨liftIso2 v.1, liftIso2_mem_mixedLag4 v, red2_liftIso2 v.1⟩⟩
      else ⟨0, ⟨0, (mixedLag4 v).zero_mem, map_zero red2⟩⟩)
    ⟨by rintro (_ | _) (_ | _) h <;>
        (first | rfl | exact absurd (congrArg Subtype.val h) v.2.1 | exact absurd (congrArg Subtype.val h).symm v.2.1),
     by rintro ⟨y, ⟨x, ⟨h0 | hv, _⟩, rfl⟩⟩ <;> first | exact ⟨false, Subtype.ext h0.symm⟩ | exact ⟨true, Subtype.ext hv.symm⟩⟩
  rw [← Nat.card_congr e]; simp

theorem mixedLag4_card (v : IsoNz2) : Nat.card (mixedLag4 v) = 16 := by
  let φ : mixedLag4 v →+ Charge 2 := red2.comp (mixedLag4 v).subtype
  have hrange_eq : φ.range = (mixedLag4 v).map red2 := by
    ext y; exact ⟨fun ⟨⟨x, hx⟩, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩
  let eqv : (braidHom2 v.1).ker ≃ φ.ker :=
    { toFun := fun z =>
        let x := (squareSublatticeEquiv 2 z.1).1
        have hx_r : red2 x = 0 := (red2_eq_zero_iff x).mpr (squareSublatticeEquiv 2 z.1).2
        ⟨⟨x, Or.inl hx_r, by
          rw [show x = 2 • valLift4 z.1 from squareSublatticeEquiv_two_val z.1,
            braiding_two_smul, red2_liftIso2, red2_valLift4]; exact z.2⟩, hx_r⟩
      invFun := fun x =>
        let z := (squareSublatticeEquiv 2).symm ⟨x.1.1, (red2_eq_zero_iff x.1.1).mp x.2⟩
        ⟨z, by
          have hval : (squareSublatticeEquiv 2 z).1 = x.1.1 :=
            congrArg (Subtype.val : squareSublattice 2 → Charge 4)
              ((squareSublatticeEquiv 2).apply_symm_apply ⟨x.1.1, (red2_eq_zero_iff _).mp x.2⟩)
          have hbr := x.1.2.2
          rwa [← hval, squareSublatticeEquiv_two_val, braiding_two_smul, red2_liftIso2,
            red2_valLift4] at hbr⟩
      left_inv := fun z => Subtype.ext ((squareSublatticeEquiv 2).symm_apply_apply z.1)
      right_inv := fun x => Subtype.ext <| Subtype.ext <|
        congrArg (Subtype.val : squareSublattice 2 → Charge 4)
          ((squareSublatticeEquiv 2).apply_symm_apply ⟨x.1.1, (red2_eq_zero_iff _).mp x.2⟩) }
  rw [← nat_card_range_mul_ker φ, hrange_eq, red2_map_mixedLag4_card v, ← Nat.card_congr eqv,
    braidHom2_ker_card v.2.1]

theorem mixedLag4_isLagrangian (v : IsoNz2) : IsLagrangian 4 (mixedLag4 v) := ⟨mixedLag4_bosonic v, mixedLag4_card v⟩

theorem mixedLag4_injective : Function.Injective mixedLag4 := fun v₁ v₂ h => by
  rcases (h ▸ liftIso2_mem_mixedLag4 v₁).1 with h0 | hv <;> rw [red2_liftIso2] at *
  · exact absurd h0 v₁.2.1
  · exact Subtype.ext hv

theorem mixedLag4_not_transverse (v : IsoNz2) : ¬ Transverse (mixedLag4 v) := fun htr => by
  have hmem : ∀ e : ChargeVector 2, e = 0 ∨ e = v.1.1 := fun e => by
    obtain ⟨⟨x, hx1, _⟩, hx⟩ := htr.2 ((e.1.val : ZMod 4), (e.2.val : ZMod 4))
    have hre : (red2 x).1 = e := by
      change (cast2 x.1.1, cast2 x.1.2) = e
      rw [congrArg Prod.fst hx, congrArg Prod.snd hx, cast2_valLift, cast2_valLift]
    rcases hx1 with h0 | hv <;> first | exact Or.inl (by rw [← hre, h0]; rfl) | exact Or.inr (by rw [← hre, hv])
  rcases hmem (1, 0) with h | h1
  · exact absurd h (by decide)
  · rcases hmem (0, 1) with h | h2 <;> first | exact absurd h (by decide) | exact absurd (h1.trans h2.symm) (by decide)

private theorem eq_mixedLag4_of_red2_card_two {L : AddSubgroup (Charge 4)} (hL : IsLagrangian 4 L)
    (hcard2 : Nat.card (L.map red2) = 2) : ∃ v : IsoNz2, L = mixedLag4 v := by
  have hne : ∃ y ∈ L.map red2, y ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : L.map red2 = ⊥ := eq_bot_iff.mpr fun y hy => hall y hy
    have h1 : Nat.card (L.map red2) = 1 := by rw [hbot]; exact Nat.card_unique
    omega
  obtain ⟨v₀, ⟨w, hwL, hred_w⟩, hv₀_ne⟩ := hne
  let v : IsoNz2 := ⟨v₀, hv₀_ne, by rw [← hred_w, red2_spinExponent, hL.1 w hwL, map_zero]⟩
  have hmap_le : ∀ y ∈ L.map red2, y = 0 ∨ y = v₀ := fun y hy => by
    by_contra hnot; push Not at hnot
    have : Fintype (L.map red2) := Fintype.ofFinite _
    let f : Fin 3 → L.map red2 := fun
      | ⟨0, _⟩ => ⟨0, (L.map red2).zero_mem⟩
      | ⟨1, _⟩ => ⟨v₀, ⟨w, hwL, hred_w⟩⟩
      | ⟨2, _⟩ => ⟨y, hy⟩
    have hinj : Function.Injective f := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [f, Subtype.ext_iff] at hij ⊢ <;> first
        | exact absurd hij hv₀_ne | exact absurd hij.symm hv₀_ne
        | exact absurd hij hnot.1 | exact absurd hij.symm hnot.1
        | exact absurd hij hnot.2 | exact absurd hij.symm hnot.2
    have h3 : 3 ≤ Fintype.card (L.map red2) := by simpa using Fintype.card_le_of_injective f hinj
    rw [← Nat.card_eq_fintype_card, hcard2] at h3; omega
  have hdiff_sq : w - liftIso2 v₀ ∈ squareSublattice 2 :=
    (red2_eq_zero_iff _).mp (by rw [map_sub, hred_w, red2_liftIso2, sub_self])
  have hbr_dw : braidingExponent (liftIso2 v₀) (w - liftIso2 v₀) = 0 := by
    have hsp := hL.1 w hwL
    rw [show w = liftIso2 v₀ + (w - liftIso2 v₀) by abel, spinExponent_add, spinExponent_liftIso2 v,
      squareSublattice_bosonic 2 _ hdiff_sq, zero_add, zero_add] at hsp
    exact hsp
  have hbr_two_two : ∀ z y : Charge 4, braidingExponent (2 • z) (2 • y) = 0 := fun z y => by
    have h4 : braidingExponent (2 • z) (2 • y) = 4 * braidingExponent z y := by
      simp only [braidingExponent, pairing, two_smul, Prod.fst_add, Prod.snd_add]; ring
    rw [h4]; change ((4 : ℕ) : ZMod 4) * _ = 0; rw [ZMod.natCast_self, zero_mul]
  have hle : L ≤ mixedLag4 v := fun x hx => by
    have hrx : red2 x = 0 ∨ red2 x = v₀ := hmap_le (red2 x) ⟨x, hx, rfl⟩
    refine ⟨hrx, ?_⟩
    have hbr_dx : braidingExponent (w - liftIso2 v₀) x = 0 := by
      obtain ⟨z, hz⟩ := hdiff_sq; change 2 • z = w - liftIso2 v₀ at hz
      rcases hrx with h0 | hv
      · obtain ⟨y, hy⟩ := (red2_eq_zero_iff x).mp h0; change 2 • y = x at hy; rw [← hz, ← hy]; exact hbr_two_two z y
      · obtain ⟨y, hy⟩ := (red2_eq_zero_iff (x - liftIso2 v₀)).mp (by rw [map_sub, hv, red2_liftIso2, sub_self])
        change 2 • y = x - liftIso2 v₀ at hy
        rw [show x = liftIso2 v₀ + 2 • y by rw [hy]; abel, braiding_add_right,
          braiding_comm _ (liftIso2 v₀), hbr_dw, zero_add, ← hz]; exact hbr_two_two z y
    rw [show liftIso2 v₀ = w - (w - liftIso2 v₀) by abel, braiding_comm, sub_eq_add_neg,
      braiding_add_right, braiding_neg_right, braiding_comm x w,
      hL.1.braidingExponent_zero hwL hx, braiding_comm x _, hbr_dx, neg_zero, add_zero]
  exact ⟨v, addSubgroup_eq_of_le_of_card_eq hle (hL.2.trans (mixedLag4_card v).symm)⟩

/-- Electric–magnetic duality action on `IsoNz2`. -/
def emDualityIso2 (v : IsoNz2) : IsoNz2 :=
  ⟨emDuality 2 v.1, fun h => v.2.1 (by simpa [emDuality_involutive] using congrArg (emDuality 2) h),
    by rw [emDuality_spinExponent]; exact v.2.2⟩

theorem emDuality_map_mixedLag4 (v : IsoNz2) :
    (mixedLag4 v).map (emDuality 4).toAddMonoidHom = mixedLag4 (emDualityIso2 v) := by
  have hcard2 : Nat.card (((mixedLag4 v).map (emDuality 4).toAddMonoidHom).map red2) = 2 := by
    rw [red2_map_comm (emDuality 4) (emDuality 2) (fun _ => rfl),
      ← Nat.card_congr (AddSubgroup.equivMapOfInjective _ (emDuality 2).toAddMonoidHom
        (emDuality 2).injective).toEquiv, red2_map_mixedLag4_card v]
  obtain ⟨w, hw⟩ := eq_mixedLag4_of_red2_card_two
    (isLagrangian_map_emDuality (mixedLag4_isLagrangian v)) hcard2
  have hred_eq : red2 (emDuality 4 (liftIso2 v.1)) = (emDualityIso2 v).1 := by
    change emDuality 2 (red2 (liftIso2 v.1)) = emDuality 2 v.1; rw [red2_liftIso2]
  rcases (hw ▸ ⟨liftIso2 v.1, liftIso2_mem_mixedLag4 v, rfl⟩ : emDuality 4 (liftIso2 v.1) ∈ mixedLag4 w).1
    with h0 | hv
  · rw [hred_eq] at h0; exact absurd h0 (emDualityIso2 v).2.1
  · rw [hred_eq] at hv; rw [hw, Subtype.ext hv]

/-- Explicit self-dual mixed-rank bosonic Lagrangian subgroup at `N = 4` (orbit of size `1`),
and explicit electric–magnetic swapped pair (orbit of size `2`). -/
theorem mixedLag4_emDuality_orbits :
    let vSelf : IsoNz2 := ⟨((1, 1), (1, 1)), by decide, by decide⟩
    let vElec : IsoNz2 := ⟨((1, 0), (0, 0)), by decide, by decide⟩
    let vMag  : IsoNz2 := ⟨((0, 0), (1, 0)), by decide, by decide⟩
    (mixedLag4 vSelf).map (emDuality 4).toAddMonoidHom = mixedLag4 vSelf ∧
      (mixedLag4 vElec).map (emDuality 4).toAddMonoidHom = mixedLag4 vMag ∧
      mixedLag4 vElec ≠ mixedLag4 vMag :=
  ⟨by rw [emDuality_map_mixedLag4]; congr 1, by rw [emDuality_map_mixedLag4]; congr 1,
    fun h => (by decide : (((1, 0), (0, 0)) : Charge 2) ≠ ((0, 0), (1, 0)))
      (congrArg Subtype.val (mixedLag4_injective h))⟩

/-! ### 3. Rank-2 lifts and complete `N = 4` classification (`22`) -/

private theorem red2_twistGraph (a : ZMod 4) : (twistGraph a).map red2 = twistGraph (cast2 a) := by
  ext ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  simp only [AddSubgroup.mem_map, mem_twistGraph, magneticTwist]
  refine ⟨fun ⟨⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩, hv, hred⟩ => ?_, fun hm =>
      ⟨(((e₁.val : ZMod 4), (e₂.val : ZMod 4)),
        magneticTwist a ((e₁.val : ZMod 4), (e₂.val : ZMod 4))), rfl,
        Prod.ext (Prod.ext (cast2_valLift e₁) (cast2_valLift e₂)) (Prod.ext
          (by change cast2 (a * (e₂.val : ZMod 4)) = m₁; rw [map_mul, cast2_valLift]; exact (congrArg Prod.fst hm).symm)
          (by change cast2 (-a * (e₁.val : ZMod 4)) = m₂; rw [map_mul, map_neg, cast2_valLift]; exact (congrArg Prod.snd hm).symm))⟩⟩
  have h1 : v₁ = a * u₂ := congrArg Prod.fst hv; have h2 : v₂ = -a * u₁ := congrArg Prod.snd hv
  have hr1 : cast2 u₁ = e₁ := congrArg (fun z : Charge 2 => z.1.1) hred
  have hr2 : cast2 u₂ = e₂ := congrArg (fun z : Charge 2 => z.1.2) hred
  have hr3 : cast2 v₁ = m₁ := congrArg (fun z : Charge 2 => z.2.1) hred
  have hr4 : cast2 v₂ = m₂ := congrArg (fun z : Charge 2 => z.2.2) hred
  exact Prod.ext (by rw [← hr3, h1, map_mul, hr2]) (by rw [← hr4, h2, map_mul, map_neg, hr1])

private theorem exists_add_two_of_cast2_eq {a b : ZMod 4} (h : cast2 a = cast2 b) :
    ∃ c : ℕ, b + c • (2 : ZMod 4) = a := by
  rw [cast2_val, cast2_val] at h
  rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases b with rfl | rfl | rfl | rfl <;>
    first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact absurd h (by decide)

private theorem lift_of_twistGraph_is_twistGraph {L : AddSubgroup (Charge 4)}
    (hL : IsLagrangian 4 L) {a₀ : ZMod 2} (hred : L.map red2 = twistGraph a₀) :
    ∃ a : ZMod 4, L = twistGraph a ∧ cast2 a = a₀ := by
  obtain ⟨x₁, hx₁L, hrx₁⟩ : (((1, 0), magneticTwist a₀ (1, 0)) : Charge 2) ∈ L.map red2 := by rw [hred]; rfl
  obtain ⟨x₂, hx₂L, hrx₂⟩ : (((0, 1), magneticTwist a₀ (0, 1)) : Charge 2) ∈ L.map red2 := by rw [hred]; rfl
  have h2u : ∀ {u : ZMod 4} {c : ZMod 2}, cast2 u = c → 2 • u = if c = 0 then 0 else 2 := fun {u} {c} h => by
    rcases zmod4_cases u with rfl | rfl | rfl | rfl <;> (rw [cast2_val] at h; subst h; decide)
  have h2_1 : (2 • x₁).1 = (2, 0) := Prod.ext
    (by simpa using h2u (congrArg (fun z : Charge 2 => z.1.1) hrx₁))
    (by simpa using h2u (congrArg (fun z : Charge 2 => z.1.2) hrx₁))
  have h2_2 : (2 • x₂).1 = (0, 2) := Prod.ext
    (by simpa using h2u (congrArg (fun z : Charge 2 => z.1.1) hrx₂))
    (by simpa using h2u (congrArg (fun z : Charge 2 => z.1.2) hrx₂))
  have hsurj : Function.Surjective (fun x : L => x.1.1) := fun e => by
    let base : Charge 4 := e.1.val • x₁ + e.2.val • x₂
    have hrb : (red2 base).1 = (cast2 e.1, cast2 e.2) := by
      rw [show red2 base = e.1.val • red2 x₁ + e.2.val • red2 x₂ by simp only [base, map_add, map_nsmul], hrx₁, hrx₂]
      exact Prod.ext
        (by change e.1.val • (1 : ZMod 2) + e.2.val • (0 : ZMod 2) = cast2 e.1
            rw [smul_zero, add_zero, nsmul_eq_mul, mul_one, cast2_val])
        (by change e.1.val • (0 : ZMod 2) + e.2.val • (1 : ZMod 2) = cast2 e.2
            rw [smul_zero, zero_add, nsmul_eq_mul, mul_one, cast2_val])
    obtain ⟨c1, hc1⟩ := exists_add_two_of_cast2_eq (congrArg Prod.fst hrb).symm
    obtain ⟨c2, hc2⟩ := exists_add_two_of_cast2_eq (congrArg Prod.snd hrb).symm
    refine ⟨⟨base + c1 • (2 • x₁) + c2 • (2 • x₂),
      L.add_mem (L.add_mem (L.add_mem (L.nsmul_mem hx₁L _) (L.nsmul_mem hx₂L _))
        (L.nsmul_mem (L.nsmul_mem hx₁L 2) c1)) (L.nsmul_mem (L.nsmul_mem hx₂L 2) c2)⟩,
      Prod.ext (by change base.1.1 + c1 • (2 • x₁).1.1 + c2 • (2 • x₂).1.1 = e.1; rw [h2_1, h2_2, smul_zero, add_zero, hc1])
               (by change base.1.2 + c1 • (2 • x₁).1.2 + c2 • (2 • x₂).1.2 = e.2; rw [h2_1, h2_2, smul_zero, add_zero, hc2])⟩
  have htrans : Transverse L := by
    have : Fintype L := Fintype.ofFinite L
    exact (Fintype.bijective_iff_surjective_and_card (fun x : L => x.1.1)).mpr
      ⟨hsurj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hL.2]; simp [ChargeVector]⟩
  obtain ⟨a, ha, _⟩ := existsUnique_twistGraph htrans hL.1
  rw [ha, red2_twistGraph] at hred
  exact ⟨a, ha, twistGraph_injective hred⟩

private def evenZMod4 (b : ZMod 2) : ZMod 4 := (2 * b.val : ℕ)

private theorem evenZMod4_injective : Function.Injective evenZMod4 := fun a b h => by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> first | rfl | exact absurd h (by decide)

private theorem cast2_evenZMod4 (b : ZMod 2) : cast2 (evenZMod4 b) = 0 := by
  rcases zmod2_cases b with rfl | rfl <;> (rw [cast2_val]; decide)

private theorem exists_evenZMod4_of_cast2_zero {a : ZMod 4} (h : cast2 a = 0) : ∃ b : ZMod 2, evenZMod4 b = a := by
  rw [cast2_val] at h
  rcases zmod4_cases a with rfl | rfl | rfl | rfl <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact absurd h (by decide)

private theorem partialSwap2_map_twistGraph_two (a : ZMod 2) :
    (twistGraph a).map (partialSwap2 2).toAddMonoidHom = lineLagrangian (.finite a) := by
  have hz2_neg : ∀ x : ZMod 2, -x = x := by decide
  have hz2_add : ∀ x : ZMod 2, x + x = 0 := by decide
  ext ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  rw [AddSubgroup.mem_map, mem_lineLagrangian, forall_pairing_line_iff]
  simp only [AddEquiv.coe_toAddMonoidHom, mem_twistGraph, magneticTwist, lineDir, pairing, one_mul]
  refine ⟨fun ⟨⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩, hv, hswap⟩ => ?_, fun ⟨he, hm⟩ => ⟨((e₁, m₂), (m₁, e₂)), Prod.ext
      (by calc m₁ = (m₁ + a * m₂) + a * m₂ := by rw [add_assoc, hz2_add, add_zero]
            _ = a * m₂ := by rw [hm, zero_add]) (by rw [hz2_neg]; exact he), rfl⟩⟩
  have h1 : v₁ = a * u₂ := congrArg Prod.fst hv; have h2 : v₂ = -a * u₁ := congrArg Prod.snd hv
  have hs1 : u₁ = e₁ := congrArg (fun z : Charge 2 => z.1.1) hswap
  have hs2 : v₂ = e₂ := congrArg (fun z : Charge 2 => z.1.2) hswap
  have hs3 : v₁ = m₁ := congrArg (fun z : Charge 2 => z.2.1) hswap
  have hs4 : u₂ = m₂ := congrArg (fun z : Charge 2 => z.2.2) hswap
  exact ⟨by change e₂ = a * e₁; rw [← hs2, h2, hz2_neg, hs1], by rw [← hs3, h1, hs4, hz2_add]⟩

private theorem partialSwap1_map_twistGraph_zero_two :
    (twistGraph (0 : ZMod 2)).map (partialSwap1 2).toAddMonoidHom = lineLagrangian .infty := by
  ext ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  rw [AddSubgroup.mem_map, mem_lineLagrangian, forall_pairing_line_iff]
  simp only [AddEquiv.coe_toAddMonoidHom, mem_twistGraph, magneticTwist, lineDir, pairing,
    zero_mul, neg_zero, zero_add, one_mul]
  exact ⟨fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, hv, hswap⟩ =>
      ⟨(congrArg (fun z : Charge 2 => z.1.1) hswap).symm.trans (congrArg Prod.fst hv),
       (congrArg (fun z : Charge 2 => z.2.2) hswap).symm.trans (congrArg Prod.snd hv)⟩,
    fun ⟨he, hm⟩ => ⟨((m₁, e₂), (0, 0)), rfl, Prod.ext (Prod.ext he.symm rfl) (Prod.ext rfl hm.symm)⟩⟩

/-- Index type for the `22` bosonic Lagrangian subgroups of `Charge 4`:
`1` rank-0 (`squareSublattice 2`), `9` rank-1 mixed (`mixedLag4`), and `12 = 4 + 2 + 4 + 2`
rank-2 subgroups lifting the `6` Lagrangian subgroups of `Charge 2`. -/
abbrev Lag4Index := Unit ⊕ IsoNz2 ⊕ (ZMod 4 ⊕ ZMod 2 ⊕ ZMod 4 ⊕ ZMod 2)

/-- Explicit constructor for each of the `22` bosonic Lagrangian subgroups of `Charge 4`. -/
def lag4OfIndex : Lag4Index → AddSubgroup (Charge 4)
  | Sum.inl () => squareSublattice 2
  | Sum.inr (Sum.inl v) => mixedLag4 v
  | Sum.inr (Sum.inr (Sum.inl a)) => twistGraph a
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) => (twistGraph (evenZMod4 b)).map (emDuality 4).toAddMonoidHom
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => (twistGraph a).map (partialSwap2 4).toAddMonoidHom
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))) => (twistGraph (evenZMod4 b)).map (partialSwap1 4).toAddMonoidHom

theorem lag4OfIndex_isLagrangian (i : Lag4Index) : IsLagrangian 4 (lag4OfIndex i) := by
  rcases i with ⟨⟩ | v | a | b | a | b <;> first
    | exact squareSublattice_isLagrangian 2 | exact mixedLag4_isLagrangian v
    | exact twistGraph_isLagrangian _ | exact isLagrangian_map_emDuality (twistGraph_isLagrangian _)
    | exact isLagrangian_map_equiv (partialSwap2 4) partialSwap2_spin (twistGraph_isLagrangian _)
    | exact isLagrangian_map_equiv (partialSwap1 4) partialSwap1_spin (twistGraph_isLagrangian _)

private theorem red2_lag4OfIndex_rank2 (j : ZMod 4 ⊕ ZMod 2 ⊕ ZMod 4 ⊕ ZMod 2) :
    (lag4OfIndex (Sum.inr (Sum.inr j))).map red2 = match j with
      | Sum.inl a => twistGraph (cast2 a)
      | Sum.inr (Sum.inl _) => pureMagnetic 2
      | Sum.inr (Sum.inr (Sum.inl a)) => lineLagrangian (.finite (cast2 a))
      | Sum.inr (Sum.inr (Sum.inr _)) => lineLagrangian .infty := by
  rcases j with a | b | a | b
  · exact red2_twistGraph a
  · rw [lag4OfIndex, red2_map_comm (emDuality 4) (emDuality 2) (fun _ => rfl),
      red2_twistGraph, cast2_evenZMod4, ← emDuality_map_pureMagnetic_two,
      map_involutive_eq (emDuality 2) emDuality_involutive]
  · rw [lag4OfIndex, red2_map_comm (partialSwap2 4) (partialSwap2 2) (fun _ => rfl),
      red2_twistGraph, partialSwap2_map_twistGraph_two]
  · rw [lag4OfIndex, red2_map_comm (partialSwap1 4) (partialSwap1 2) (fun _ => rfl),
      red2_twistGraph, cast2_evenZMod4, partialSwap1_map_twistGraph_zero_two]

private theorem red2_lag4OfIndex_card (i : Lag4Index) :
    Nat.card ((lag4OfIndex i).map red2) = match i with
      | Sum.inl () => 1 | Sum.inr (Sum.inl _) => 2 | Sum.inr (Sum.inr _) => 4 := by
  rcases i with ⟨⟩ | v | j
  · have hbot : (squareSublattice 2).map red2 = ⊥ :=
      eq_bot_iff.mpr fun _ ⟨x, hx, h⟩ => h ▸ (red2_eq_zero_iff x).mpr hx
    rw [lag4OfIndex, hbot]; exact Nat.card_unique
  · exact red2_map_mixedLag4_card v
  · rw [red2_lag4OfIndex_rank2 j]
    rcases j with _ | _ | _ | _ <;>
      first | exact twistGraph_card _ | exact pureMagnetic_card 2 | exact lineLagrangian_card _

/-- Complete classification of bosonic Lagrangian subgroups of `Charge 4`. -/
theorem isLagrangian_four_iff (L : AddSubgroup (Charge 4)) :
    IsLagrangian 4 L ↔ ∃ i : Lag4Index, L = lag4OfIndex i := by
  refine ⟨fun hL => ?_, fun ⟨i, hi⟩ => hi ▸ lag4OfIndex_isLagrangian i⟩
  have hbos2 : Bosonic (L.map red2) := fun _ ⟨x, hx, h⟩ => by
    rw [← h, red2_spinExponent, hL.1 x hx, map_zero]
  rcases bosonic_charge2_card_cases hbos2 with h1 | h2 | h4
  · have hle : L ≤ squareSublattice 2 := fun x hx => (red2_eq_zero_iff x).mp (by
      have : Fintype (L.map red2) := Fintype.ofFinite _
      have : Subsingleton (L.map red2) :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
      exact congrArg Subtype.val (Subsingleton.elim ⟨red2 x, ⟨x, hx, rfl⟩⟩ (0 : L.map red2)))
    exact ⟨Sum.inl (), addSubgroup_eq_of_le_of_card_eq hle (hL.2.trans (squareSublattice_card 2).symm)⟩
  · obtain ⟨v, rfl⟩ := eq_mixedLag4_of_red2_card_two hL h2; exact ⟨Sum.inr (Sum.inl v), rfl⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rcases (isLagrangian_prime_iff (L.map red2)).mp ⟨hbos2, h4⟩ with hpm | ⟨ℓ, hℓ⟩ | ⟨a₀, ha₀⟩
    · obtain ⟨a, ha, hca⟩ := lift_of_twistGraph_is_twistGraph (isLagrangian_map_emDuality hL) (by
        rw [red2_map_comm (emDuality 4) (emDuality 2) (fun _ => rfl), hpm, emDuality_map_pureMagnetic_two])
      obtain ⟨b, rfl⟩ := exists_evenZMod4_of_cast2_zero hca
      exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl b))), by
        rw [lag4OfIndex, ← ha, map_involutive_eq (emDuality 4) emDuality_involutive]⟩
    · cases ℓ with
      | finite k =>
        obtain ⟨a, ha, _⟩ := lift_of_twistGraph_is_twistGraph
          (isLagrangian_map_equiv (partialSwap2 4) partialSwap2_spin hL) (by
            rw [red2_map_comm (partialSwap2 4) (partialSwap2 2) (fun _ => rfl), hℓ,
              ← partialSwap2_map_twistGraph_two k, map_involutive_eq (partialSwap2 2) (fun _ => rfl)])
        exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))), by
          rw [lag4OfIndex, ← ha, map_involutive_eq (partialSwap2 4) (fun _ => rfl)]⟩
      | infty =>
        obtain ⟨a, ha, hca⟩ := lift_of_twistGraph_is_twistGraph
          (isLagrangian_map_equiv (partialSwap1 4) partialSwap1_spin hL) (by
            rw [red2_map_comm (partialSwap1 4) (partialSwap1 2) (fun _ => rfl), hℓ,
              ← partialSwap1_map_twistGraph_zero_two, map_involutive_eq (partialSwap1 2) (fun _ => rfl)])
        obtain ⟨b, rfl⟩ := exists_evenZMod4_of_cast2_zero hca
        exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))), by
          rw [lag4OfIndex, ← ha, map_involutive_eq (partialSwap1 4) (fun _ => rfl)]⟩
    · obtain ⟨a, ha, _⟩ := lift_of_twistGraph_is_twistGraph hL ha₀
      exact ⟨Sum.inr (Sum.inr (Sum.inl a)), ha⟩

private theorem lag4OfIndex_injective : Function.Injective lag4OfIndex := fun i₁ i₂ h => by
  have hcard := congrArg (fun S : AddSubgroup (Charge 4) => Nat.card (S.map red2)) h
  rw [red2_lag4OfIndex_card i₁, red2_lag4OfIndex_card i₂] at hcard
  rcases i₁ with ⟨⟩ | v₁ | j₁ <;> rcases i₂ with ⟨⟩ | v₂ | j₂ <;> first
    | rfl | (dsimp at hcard; omega) | exact congrArg (Sum.inr ∘ Sum.inl) (mixedLag4_injective h) | skip
  have hred := congrArg (fun S : AddSubgroup (Charge 4) => S.map red2) h
  rw [red2_lag4OfIndex_rank2 j₁, red2_lag4OfIndex_rank2 j₂] at hred
  have hpm_tw : ∀ a : ZMod 2, pureMagnetic 2 ≠ twistGraph a := fun a he => by
    have hm : (((1, 0), magneticTwist a (1, 0)) : Charge 2) ∈ pureMagnetic 2 := he ▸ rfl
    exact one_ne_zero (congrArg Prod.fst hm)
  have hpm_ll : ∀ ℓ : ProjLine 2, pureMagnetic 2 ≠ lineLagrangian ℓ := fun ℓ he => by
    have hm : (lineDir ℓ, (0 : ChargeVector 2)) ∈ pureMagnetic 2 :=
      he ▸ ⟨lineDir_mem_line ℓ, fun _ _ => by simp [pairing]⟩
    cases ℓ <;> exact one_ne_zero (by first | exact congrArg Prod.fst hm | exact congrArg Prod.snd hm)
  have hll_tw : ∀ (ℓ : ProjLine 2) (a : ZMod 2), lineLagrangian ℓ ≠ twistGraph a := fun ℓ a he => by
    have hm : ((0 : ChargeVector 2), perpDir ℓ) ∈ twistGraph a :=
      he ▸ ⟨(line ℓ).zero_mem, (forall_pairing_line_iff ℓ _).mpr (pairing_lineDir_perpDir ℓ)⟩
    rw [mem_twistGraph] at hm
    simp only [magneticTwist, Prod.fst_zero, Prod.snd_zero, mul_zero] at hm
    cases ℓ <;> exact one_ne_zero (by first | exact congrArg Prod.snd hm | exact congrArg Prod.fst hm)
  rcases j₁ with a₁ | b₁ | a₁ | b₁ <;> rcases j₂ with a₂ | b₂ | a₂ | b₂ <;> first
    | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (twistGraph_injective h)
    | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)
        (evenZMod4_injective (twistGraph_injective (addSubgroup_map_injective (emDuality 4) emDuality_involutive h)))
    | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)
        (twistGraph_injective (addSubgroup_map_injective (partialSwap2 4) (fun _ => rfl) h))
    | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)
        (evenZMod4_injective (twistGraph_injective (addSubgroup_map_injective (partialSwap1 4) (fun _ => rfl) h)))
    | exact absurd hred (hpm_tw _) | exact absurd hred.symm (hpm_tw _)
    | exact absurd hred (hpm_ll _) | exact absurd hred.symm (hpm_ll _)
    | exact absurd hred (hll_tw _ _) | exact absurd hred.symm (hll_tw _ _)
    | exact absurd (lineLagrangian_injective hred) (by intro hc; cases hc)

/-- Explicit bijection between `Lag4Index` (of size `22`) and the bosonic Lagrangian subgroups of `Charge 4`. -/
noncomputable def lagrangianFourEquiv : Lag4Index ≃ {L : AddSubgroup (Charge 4) // IsLagrangian 4 L} :=
  Equiv.ofBijective (fun i => ⟨lag4OfIndex i, lag4OfIndex_isLagrangian i⟩)
    ⟨fun _ _ h => lag4OfIndex_injective (congrArg Subtype.val h),
     fun ⟨L, hL⟩ => by obtain ⟨i, rfl⟩ := (isLagrangian_four_iff L).mp hL; exact ⟨i, rfl⟩⟩

/-- Exact count of bosonic Lagrangian subgroups of `ℤ_4 × ℤ_4` SymTFT: `22`. -/
theorem lagrangian_card_four : Nat.card {L : AddSubgroup (Charge 4) // IsLagrangian 4 L} = 22 := by
  rw [← Nat.card_congr lagrangianFourEquiv]
  simp only [Lag4Index, Nat.card_sum, Nat.card_unique, isoNz2_card, Nat.card_zmod]

/-- The prime-square order `N = 4` strictly exceeds the prime formula `2 * N + 2 = 10`. -/
theorem lagrangian_card_four_gt_prime_formula : Nat.card {L : AddSubgroup (Charge 4) // IsLagrangian 4 L} > 2 * 4 + 2 := by
  rw [lagrangian_card_four]; decide

/-! ### 4. Master summary theorem -/

/-- Master summary theorem for composite-order rank-2 SymTFT bosonic Lagrangian subgroups:
CRT multiplicativity, squarefree product formula, concrete benchmarks (`6 ↦ 48`, `10 ↦ 72`,
`15 ↦ 96`, `30 ↦ 576`), universal self-dual non-transverse square-order sublattices, and exact
`N = 4` classification (`22 > 10`). -/
theorem rankTwoSymTFT_composite_master :
    (∀ (m n : ℕ) [NeZero m] [NeZero n], Nat.Coprime m n →
      Nat.card {L : AddSubgroup (Charge (m * n)) // IsLagrangian (m * n) L} =
        Nat.card {L : AddSubgroup (Charge m) // IsLagrangian m L} *
          Nat.card {L : AddSubgroup (Charge n) // IsLagrangian n L}) ∧
    (∀ N : ℕ, Squarefree N →
      Nat.card {L : AddSubgroup (Charge N) // IsLagrangian N L} =
        ∏ p ∈ N.primeFactors, (2 * p + 2)) ∧
    Nat.card {L : AddSubgroup (Charge 6) // IsLagrangian 6 L} = 48 ∧
    Nat.card {L : AddSubgroup (Charge 10) // IsLagrangian 10 L} = 72 ∧
    Nat.card {L : AddSubgroup (Charge 15) // IsLagrangian 15 L} = 96 ∧
    Nat.card {L : AddSubgroup (Charge 30) // IsLagrangian 30 L} = 576 ∧
    (∀ m : ℕ, 2 ≤ m →
      IsLagrangian (m ^ 2) (squareSublattice m) ∧
        (squareSublattice m).map (emDuality (m ^ 2)).toAddMonoidHom = squareSublattice m ∧
        ¬ Transverse (squareSublattice m) ∧
        squareSublattice m ≠ pureMagnetic (m ^ 2)) ∧
    Nat.card {L : AddSubgroup (Charge 4) // IsLagrangian 4 L} = 22 ∧
    Nat.card {L : AddSubgroup (Charge 4) // IsLagrangian 4 L} > 2 * 4 + 2 := by
  refine ⟨fun m n _ _ h => lagrangian_card_mul h, fun N hsq => lagrangian_squarefree_card hsq,
    lagrangian_card_six, lagrangian_card_ten, lagrangian_card_fifteen, lagrangian_card_thirty,
    fun m hm => ?_, lagrangian_card_four, lagrangian_card_four_gt_prime_formula⟩
  have : NeZero m := ⟨by omega⟩; have hnew := squareSublattice_non_transverse_and_new hm
  exact ⟨squareSublattice_isLagrangian m, emDuality_map_squareSublattice m, hnew.2.1, hnew.2.2.1⟩

end EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTComposite
