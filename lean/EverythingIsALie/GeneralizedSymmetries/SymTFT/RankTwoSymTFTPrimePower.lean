/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SymTFT.RankTwoSymTFTPrimePowerStrata

/-!
# Complete classification of bosonic Lagrangian subgroups for `ℤ_N × ℤ_N` SymTFT

Closes the bosonic Lagrangian subgroup count for the rank-2 Abelian SymTFT `Z(Vec_{ℤ_N × ℤ_N})`
across all prime powers `p ^ k` and all positive integers `N ≥ 1`:

1. **Symplectic lift of `GL₂(ZMod N)`:** Every `g : GL2 N` lifts to a spin-preserving
   automorphism `g.equivCharge : Charge N ≃+ Charge N` (`(e, m) ↦ (g e, (gᵀ)⁻¹ m)`), so the
   bosonic Lagrangian fiber over an electric subgroup `H` depends only on its `GL₂`-orbit.
2. **Exact alternating-form fiber over `diagSubgroup p k a b`:** For every `0 ≤ b ≤ a ≤ k`,
   bosonic Lagrangian subgroups `L ≤ Charge (p ^ k)` with electric projection
   `diagSubgroup p k a b` are in explicit bijection `diagFiberEquiv` with `ZMod (p ^ b)`, giving
   exact fiber cardinality `p ^ b` (independent of `p = 2` parity).
3. **All-prime-power closed form (`lagrangian_prime_pow_card`):** Summing `p ^ b` over all
   invariant-factor strata `(a, b)` proves
   `Nat.card {L // IsLagrangian (p ^ k) L} = primePowerLagCount p k`
   where `primePowerLagCount p k = (k + 1) * p ^ k + ∑ j ∈ Finset.range k, 2 * (j + 1) * p ^ j`.
4. **Universal all-`N` closed form (`lagrangian_all_nat_card`):** Combining with CRT
   multiplicativity (`lagrangian_card_mul`) yields
   `Nat.card {L // IsLagrangian N L} = ∏ p ∈ N.primeFactors, primePowerLagCount p (N.factorization p)`
   for every `N ≥ 1`, recovering `k = 1, 2` and certifying `8 ↦ 66`, `16 ↦ 178`, `24 ↦ 528`,
   and `27 ↦ 176`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTAllN

open EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFT
open EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTComposite

/-! ### 1. Symplectic lift of `GL₂(ZMod N)` and fiber invariance -/

/-- Dual (contragredient) action `(gᵀ)⁻¹` of `g : GL2 N` on magnetic charges. -/
def GL2.actM {N : ℕ} (g : GL2 N) (m : ChargeVector N) : ChargeVector N :=
  (g.detInv * (g.d * m.1 - g.c * m.2), g.detInv * (-g.b * m.1 + g.a * m.2))

/-- Symplectic lift `((e, m) ↦ (g e, (gᵀ)⁻¹ m))` of `g : GL2 N` to `Charge N`. -/
def GL2.equivCharge {N : ℕ} (g : GL2 N) : Charge N ≃+ Charge N where
  toFun x := (g.actE x.1, g.actM x.2)
  invFun x := (g.inv.actE x.1, (g.a * x.2.1 + g.c * x.2.2, g.b * x.2.1 + g.d * x.2.2))
  left_inv := fun ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩ => Prod.ext
    (g.equivE.left_inv (e₁, e₂))
    (Prod.ext
      (by simp only [GL2.actM]; linear_combination m₁ * g.hdet)
      (by simp only [GL2.actM]; linear_combination m₂ * g.hdet))
  right_inv := fun ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩ => Prod.ext
    (g.equivE.right_inv (e₁, e₂))
    (Prod.ext
      (by simp only [GL2.actM]; linear_combination m₁ * g.hdet)
      (by simp only [GL2.actM]; linear_combination m₂ * g.hdet))
  map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => Prod.ext (g.equivE.map_add _ _) <|
    Prod.ext (by simp only [GL2.actM, Prod.fst_add, Prod.snd_add]; ring)
      (by simp only [GL2.actM, Prod.fst_add, Prod.snd_add]; ring)

theorem GL2.equivCharge_spinExponent {N : ℕ} (g : GL2 N) (x : Charge N) :
    spinExponent (g.equivCharge x) = spinExponent x := by
  simp only [spinExponent, pairing, GL2.equivCharge, GL2.actE, GL2.actM, AddEquiv.coe_mk,
    Equiv.coe_fn_mk]
  linear_combination (x.1.1 * x.2.1 + x.1.2 * x.2.2) * g.hdet

private theorem map_equiv_symm {α : Type*} [AddGroup α] (e : α ≃+ α) (S : AddSubgroup α) :
    (S.map e.toAddMonoidHom).map e.symm.toAddMonoidHom = S := by
  ext x; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ => by simpa [← h] using hz,
    fun hx => ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩

private theorem map_symm_equiv {α : Type*} [AddGroup α] (e : α ≃+ α) (S : AddSubgroup α) :
    (S.map e.symm.toAddMonoidHom).map e.toAddMonoidHom = S := by
  ext x; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ => by simpa [← h] using hz,
    fun hx => ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩

theorem GL2.equivCharge_map_fst {N : ℕ} (g : GL2 N) (L : AddSubgroup (Charge N)) :
    (L.map g.equivCharge.toAddMonoidHom).map (AddMonoidHom.fst _ _) =
      (L.map (AddMonoidHom.fst _ _)).map g.equivE.toAddMonoidHom := by
  ext e; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, AddMonoidHom.coe_fst]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨x.1, ⟨x, hx, rfl⟩, h⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨g.equivCharge x, ⟨x, hx, rfl⟩, h⟩⟩

/-- Explicit bijection between bosonic Lagrangian fibers over `H` and over `g(H)`. -/
def fiberEquivGL2 {N : ℕ} (g : GL2 N) (H : AddSubgroup (ChargeVector N)) :
    {L : AddSubgroup (Charge N) // IsLagrangian N L ∧ L.map (AddMonoidHom.fst _ _) = H} ≃
      {L : AddSubgroup (Charge N) //
        IsLagrangian N L ∧ L.map (AddMonoidHom.fst _ _) = H.map g.equivE.toAddMonoidHom} where
  toFun L :=
    ⟨L.1.map g.equivCharge.toAddMonoidHom,
      isLagrangian_map_equiv g.equivCharge g.equivCharge_spinExponent L.2.1,
      by rw [g.equivCharge_map_fst, L.2.2]⟩
  invFun L :=
    ⟨L.1.map g.equivCharge.symm.toAddMonoidHom,
      isLagrangian_map_equiv g.equivCharge.symm (fun x => by
        rw [← g.equivCharge_spinExponent, g.equivCharge.apply_symm_apply]) L.2.1,
      by
        have h1 : ((L.1.map g.equivCharge.symm.toAddMonoidHom).map
            g.equivCharge.toAddMonoidHom).map (AddMonoidHom.fst _ _) =
          ((L.1.map g.equivCharge.symm.toAddMonoidHom).map (AddMonoidHom.fst _ _)).map
            g.equivE.toAddMonoidHom := g.equivCharge_map_fst _
        rw [map_symm_equiv, L.2.2] at h1
        have h2 := congrArg (fun S : AddSubgroup (ChargeVector N) =>
          S.map g.equivE.symm.toAddMonoidHom) h1.symm
        rwa [map_equiv_symm, map_equiv_symm] at h2⟩
  left_inv L := Subtype.ext (map_equiv_symm g.equivCharge L.1)
  right_inv L := Subtype.ext (map_symm_equiv g.equivCharge L.1)

/-! ### 2. Exact alternating-form fiber over `diagSubgroup p k a b` -/

/-- The bosonic Lagrangian subgroup of `Charge (p ^ k)` over `diagSubgroup p k a b`
parametrized by the alternating coefficient `c : ZMod (p ^ b)`. -/
def diagLag (p k a b : ℕ) (c : ZMod (p ^ b)) : AddSubgroup (Charge (p ^ k)) where
  carrier := {x | ∃ u v t₁ t₂ : ZMod (p ^ k),
    x.1.1 = (p ^ (k - a) : ZMod (p ^ k)) * u ∧
    x.1.2 = (p ^ (k - b) : ZMod (p ^ k)) * v ∧
    x.2.1 = -((p ^ (a - b) : ZMod (p ^ k)) * (c.val : ZMod (p ^ k)) * v) +
              (p ^ a : ZMod (p ^ k)) * t₁ ∧
    x.2.2 = (c.val : ZMod (p ^ k)) * u + (p ^ b : ZMod (p ^ k)) * t₂}
  zero_mem' := ⟨0, 0, 0, 0, by simp, by simp, by simp, by simp⟩
  add_mem' := fun ⟨u₁, v₁, s₁, r₁, h1, h2, h3, h4⟩ ⟨u₂, v₂, s₂, r₂, h5, h6, h7, h8⟩ =>
    ⟨u₁ + u₂, v₁ + v₂, s₁ + s₂, r₁ + r₂,
      by change _ + _ = _; rw [h1, h5]; ring,
      by change _ + _ = _; rw [h2, h6]; ring,
      by change _ + _ = _; rw [h3, h7]; ring,
      by change _ + _ = _; rw [h4, h8]; ring⟩
  neg_mem' := fun ⟨u, v, s, r, h1, h2, h3, h4⟩ =>
    ⟨-u, -v, -s, -r, by change -_ = _; rw [h1]; ring, by change -_ = _; rw [h2]; ring,
      by change -_ = _; rw [h3]; ring, by change -_ = _; rw [h4]; ring⟩

private theorem p_pow_mul_compl_zero {p k i : ℕ} (hi : i ≤ k) :
    (p ^ (k - i) : ZMod (p ^ k)) * (p ^ i : ZMod (p ^ k)) = 0 := by
  rw [← pow_add, Nat.sub_add_cancel hi, ← Nat.cast_pow, ZMod.natCast_self]

theorem diagLag_bosonic {p k a b : ℕ} (hb : b ≤ a) (ha : a ≤ k) (c : ZMod (p ^ b)) :
    Bosonic (diagLag p k a b c) := by
  rintro x ⟨u, v, t₁, t₂, h1, h2, h3, h4⟩
  have hka : (p ^ (k - a) : ZMod (p ^ k)) * (p ^ a : ZMod (p ^ k)) = 0 := p_pow_mul_compl_zero ha
  have hkb : (p ^ (k - b) : ZMod (p ^ k)) * (p ^ b : ZMod (p ^ k)) = 0 :=
    p_pow_mul_compl_zero (le_trans hb ha)
  have hdiff : (p ^ (k - a) : ZMod (p ^ k)) * (p ^ (a - b) : ZMod (p ^ k)) =
      (p ^ (k - b) : ZMod (p ^ k)) := by rw [← pow_add, show k - a + (a - b) = k - b by omega]
  simp only [spinExponent, pairing, h1, h2, h3, h4]
  calc _ = -(((p ^ (k - a) : ZMod (p ^ k)) * (p ^ (a - b) : ZMod (p ^ k))) *
            ((c.val : ZMod (p ^ k)) * u * v)) +
          ((p ^ (k - a) : ZMod (p ^ k)) * (p ^ a : ZMod (p ^ k))) * (u * t₁) +
          (p ^ (k - b) : ZMod (p ^ k)) * ((c.val : ZMod (p ^ k)) * u * v) +
          ((p ^ (k - b) : ZMod (p ^ k)) * (p ^ b : ZMod (p ^ k))) * (v * t₂) := by ring
    _ = 0 := by rw [hdiff, hka, hkb]; ring

theorem diagLag_map_fst {p k a b : ℕ} (c : ZMod (p ^ b)) :
    (diagLag p k a b c).map (AddMonoidHom.fst _ _) = diagSubgroup p k a b := by
  ext ⟨e₁, e₂⟩
  simp only [AddSubgroup.mem_map, AddMonoidHom.coe_fst, diagSubgroup, AddSubgroup.mem_prod,
    mem_powSubgroup]
  refine ⟨fun ⟨_, ⟨u, v, _, _, h1, h2, _, _⟩, he⟩ =>
      ⟨⟨u, h1.symm.trans (congrArg Prod.fst he)⟩, ⟨v, h2.symm.trans (congrArg Prod.snd he)⟩⟩,
    fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ =>
      ⟨(((p ^ (k - a) : ZMod (p ^ k)) * u, (p ^ (k - b) : ZMod (p ^ k)) * v),
        (-((p ^ (a - b) : ZMod (p ^ k)) * (c.val : ZMod (p ^ k)) * v),
          (c.val : ZMod (p ^ k)) * u)),
       ⟨u, v, 0, 0, rfl, rfl, by ring, by ring⟩, Prod.ext hu hv⟩⟩

theorem diagLag_ker {p k a b : ℕ} [Fact p.Prime] (hb : b ≤ a) (ha : a ≤ k) (c : ZMod (p ^ b)) :
    (diagLag p k a b c).comap (AddMonoidHom.inr _ _) =
      (powSubgroup p k a).prod (powSubgroup p k b) := by
  ext ⟨m₁, m₂⟩
  simp only [AddSubgroup.mem_comap, AddMonoidHom.inr_apply, AddSubgroup.mem_prod]
  refine ⟨fun ⟨u, v, t₁, t₂, h1, h2, h3, h4⟩ => ?_,
    fun ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ => ⟨0, 0, t₁, t₂, by simp, by simp, by simp [ht₁], by simp [ht₂]⟩⟩
  change (0 : ZMod (p ^ k)) = _ at h1; change (0 : ZMod (p ^ k)) = _ at h2
  change m₁ = _ at h3; change m₂ = _ at h4
  obtain ⟨u', hu'⟩ : u ∈ powSubgroup p k a := by
    have h := (p_pow_mul_eq_zero_iff_mem (Nat.sub_le k a) u).mp h1.symm
    rwa [Nat.sub_sub_self ha] at h
  obtain ⟨v', hv'⟩ : v ∈ powSubgroup p k b := by
    have h := (p_pow_mul_eq_zero_iff_mem (Nat.sub_le k b) v).mp h2.symm
    rwa [Nat.sub_sub_self (le_trans hb ha)] at h
  have hpa : (p ^ a : ZMod (p ^ k)) = (p ^ (a - b) : ZMod (p ^ k)) * (p ^ b : ZMod (p ^ k)) := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  refine ⟨⟨-((c.val : ZMod (p ^ k)) * v') + t₁, ?_⟩,
    ⟨(p ^ (a - b) : ZMod (p ^ k)) * (c.val : ZMod (p ^ k)) * u' + t₂, ?_⟩⟩
  · rw [h3, ← hv', hpa]; ring
  · rw [h4, ← hu', hpa]; ring

theorem diagLag_card {p k a b : ℕ} [Fact p.Prime] (hb : b ≤ a) (ha : a ≤ k) (c : ZMod (p ^ b)) :
    Nat.card (diagLag p k a b c) = (p ^ k) ^ 2 := by
  let φ : diagLag p k a b c →+ ChargeVector (p ^ k) :=
    (AddMonoidHom.fst _ _).comp (diagLag p k a b c).subtype
  have hrange : φ.range = diagSubgroup p k a b := by
    rw [← diagLag_map_fst c]; ext y
    exact ⟨fun ⟨⟨x, hx⟩, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩
  have hker_equiv : φ.ker ≃ ((powSubgroup p k a).prod (powSubgroup p k b)) :=
    { toFun := fun x => ⟨x.1.1.2, by
        have h0 : x.1.1.1 = 0 := x.2
        have hmem : ((0 : ChargeVector (p ^ k)), x.1.1.2) ∈ diagLag p k a b c := by
          rw [← h0]; exact x.1.2
        rw [← diagLag_ker hb ha c]; exact hmem⟩
      invFun := fun ⟨m, hm⟩ => ⟨⟨(0, m), by rw [← diagLag_ker hb ha c] at hm; exact hm⟩, rfl⟩
      left_inv := fun x => Subtype.ext <| Subtype.ext <| Prod.ext x.2.symm rfl
      right_inv := fun _ => rfl }
  have hrc : Nat.card φ.range = p ^ a * p ^ b := by
    rw [hrange, diagSubgroup, Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
      powSubgroup_card (Nat.sub_le k a), powSubgroup_card (Nat.sub_le k b),
      Nat.sub_sub_self ha, Nat.sub_sub_self (le_trans hb ha)]
  have hkc : Nat.card φ.ker = p ^ (k - a) * p ^ (k - b) := by
    rw [Nat.card_congr hker_equiv, Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
      powSubgroup_card ha, powSubgroup_card (le_trans hb ha)]
  rw [← nat_card_range_mul_ker φ, hrc, hkc]
  calc p ^ a * p ^ b * (p ^ (k - a) * p ^ (k - b))
      = (p ^ a * p ^ (k - a)) * (p ^ b * p ^ (k - b)) := by ring
    _ = p ^ k * p ^ k := by
        rw [← pow_add, Nat.add_sub_of_le ha, ← pow_add, Nat.add_sub_of_le (le_trans hb ha)]
    _ = (p ^ k) ^ 2 := by ring

theorem diagLag_isLagrangian {p k a b : ℕ} [Fact p.Prime] (hb : b ≤ a) (ha : a ≤ k)
    (c : ZMod (p ^ b)) : IsLagrangian (p ^ k) (diagLag p k a b c) :=
  ⟨diagLag_bosonic hb ha c, diagLag_card hb ha c⟩

theorem diagLag_injective {p k a b : ℕ} [Fact p.Prime] (hb : b ≤ a) (ha : a ≤ k) :
    Function.Injective (diagLag p k a b) := fun c₁ c₂ h => by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  have h1 : (((p ^ (k - a) : ZMod (p ^ k)), 0), (0, (c₁.val : ZMod (p ^ k)))) ∈
      diagLag p k a b c₂ := h ▸ ⟨1, 0, 0, 0, by ring, by ring, by ring, by ring⟩
  have h2 : (((p ^ (k - a) : ZMod (p ^ k)), 0), (0, (c₂.val : ZMod (p ^ k)))) ∈
      diagLag p k a b c₂ := ⟨1, 0, 0, 0, by ring, by ring, by ring, by ring⟩
  have hsub : ((0 : ChargeVector (p ^ k)),
      (0, (c₁.val : ZMod (p ^ k)) - (c₂.val : ZMod (p ^ k)))) ∈ diagLag p k a b c₂ := by
    simpa using (diagLag p k a b c₂).sub_mem h1 h2
  have hmem : ((0 : ZMod (p ^ k)), (c₁.val : ZMod (p ^ k)) - (c₂.val : ZMod (p ^ k))) ∈
      (powSubgroup p k a).prod (powSubgroup p k b) := by
    rw [← diagLag_ker hb ha c₂]; exact hsub
  have hval : c₁.val = c₂.val :=
    (natCast_sub_mem_powSubgroup_iff (le_trans hb ha) c₁.val_lt c₂.val_lt).mp hmem.2
  exact ZMod.val_injective _ hval

theorem eq_diagLag_of_map_fst {p k a b : ℕ} [Fact p.Prime] (hb : b ≤ a) (ha : a ≤ k)
    {L : AddSubgroup (Charge (p ^ k))} (hL : IsLagrangian (p ^ k) L)
    (hfst : L.map (AddMonoidHom.fst _ _) = diagSubgroup p k a b) :
    ∃ c : ZMod (p ^ b), L = diagLag p k a b c := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  have hbk : b ≤ k := le_trans hb ha
  obtain ⟨⟨_, ⟨x₁, y₁⟩⟩, hw₁, he₁⟩ :
      ((p ^ (k - a) : ZMod (p ^ k)), 0) ∈ L.map (AddMonoidHom.fst _ _) := by
    rw [hfst]; exact ⟨⟨1, mul_one _⟩, ⟨0, mul_zero _⟩⟩
  change _ = _ at he₁; subst he₁
  obtain ⟨⟨_, ⟨x₂, y₂⟩⟩, hw₂, he₂⟩ :
      (0, (p ^ (k - b) : ZMod (p ^ k))) ∈ L.map (AddMonoidHom.fst _ _) := by
    rw [hfst]; exact ⟨⟨0, mul_zero _⟩, ⟨1, mul_one _⟩⟩
  change _ = _ at he₂; subst he₂
  have hx₁ : x₁ ∈ powSubgroup p k a := by
    have hs : (p ^ (k - a) : ZMod (p ^ k)) * x₁ = 0 := by
      simpa [spinExponent, pairing] using hL.1 _ hw₁
    have h := (p_pow_mul_eq_zero_iff_mem (Nat.sub_le k a) x₁).mp hs
    rwa [Nat.sub_sub_self ha] at h
  have hy₂ : y₂ ∈ powSubgroup p k b := by
    have hs : (p ^ (k - b) : ZMod (p ^ k)) * y₂ = 0 := by
      simpa [spinExponent, pairing] using hL.1 _ hw₂
    have h := (p_pow_mul_eq_zero_iff_mem (Nat.sub_le k b) y₂).mp hs
    rwa [Nat.sub_sub_self hbk] at h
  have hbr : x₂ + (p ^ (a - b) : ZMod (p ^ k)) * y₁ ∈ powSubgroup p k a := by
    have h0 := hL.1.braidingExponent_zero hw₁ hw₂
    simp only [braidingExponent, pairing, zero_mul, add_zero, zero_add] at h0
    have hdiff : (p ^ (k - b) : ZMod (p ^ k)) =
        (p ^ (k - a) : ZMod (p ^ k)) * (p ^ (a - b) : ZMod (p ^ k)) := by
      rw [← pow_add, show k - a + (a - b) = k - b by omega]
    have hmul : (p ^ (k - a) : ZMod (p ^ k)) * (x₂ + (p ^ (a - b) : ZMod (p ^ k)) * y₁) = 0 := by
      rw [mul_add, ← mul_assoc, ← hdiff]; exact h0
    have h := (p_pow_mul_eq_zero_iff_mem (Nat.sub_le k a) _).mp hmul
    rwa [Nat.sub_sub_self ha] at h
  let c : ZMod (p ^ b) := (y₁.val : ZMod (p ^ b))
  have hy₁_sub : y₁ - (c.val : ZMod (p ^ k)) ∈ powSubgroup p k b := by
    refine ⟨((y₁.val / p ^ b : ℕ) : ZMod (p ^ k)), ?_⟩
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    have hcv : c.val = y₁.val % p ^ b := ZMod.val_natCast (p ^ b) y₁.val
    exact eq_sub_of_add_eq (by rw [hcv, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val])
  obtain ⟨r₁, hr₁⟩ := hx₁
  obtain ⟨r₂, hr₂⟩ := hy₂
  obtain ⟨s₁, hs₁⟩ := hbr
  obtain ⟨s₂, hs₂⟩ := hy₁_sub
  have hpa : (p ^ a : ZMod (p ^ k)) = (p ^ (a - b) : ZMod (p ^ k)) * (p ^ b : ZMod (p ^ k)) := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  refine ⟨c, addSubgroup_eq_of_le_of_card_eq ?_ (hL.2.trans (diagLag_card hb ha c).symm)⟩
  rintro ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩ hz
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ : (e₁, e₂) ∈ diagSubgroup p k a b := by
    rw [← hfst]; exact ⟨((e₁, e₂), (m₁, m₂)), hz, rfl⟩
  have huw : (((p ^ (k - a) : ZMod (p ^ k)) * u, 0), (u * x₁, u * y₁)) ∈ L := by
    simpa [Prod.smul_mk, nsmul_eq_mul, mul_comm] using L.nsmul_mem hw₁ u.val
  have hvw : ((0, (p ^ (k - b) : ZMod (p ^ k)) * v), (v * x₂, v * y₂)) ∈ L := by
    simpa [Prod.smul_mk, nsmul_eq_mul, mul_comm] using L.nsmul_mem hw₂ v.val
  let d₁ : ZMod (p ^ k) := m₁ - u * x₁ - v * x₂
  let d₂ : ZMod (p ^ k) := m₂ - u * y₁ - v * y₂
  have hd : ((0 : ChargeVector (p ^ k)), (d₁, d₂)) ∈ L := by
    have hsub := L.sub_mem (L.sub_mem hz huw) hvw
    simpa [d₁, d₂, hu, hv] using hsub
  have hd₁ : d₁ ∈ powSubgroup p k a := by
    have hb1 : (p ^ (k - a) : ZMod (p ^ k)) * d₁ = 0 := by
      simpa [braidingExponent, pairing] using hL.1.braidingExponent_zero hw₁ hd
    have h := (p_pow_mul_eq_zero_iff_mem (Nat.sub_le k a) d₁).mp hb1
    rwa [Nat.sub_sub_self ha] at h
  have hd₂ : d₂ ∈ powSubgroup p k b := by
    have hb2 : (p ^ (k - b) : ZMod (p ^ k)) * d₂ = 0 := by
      simpa [braidingExponent, pairing] using hL.1.braidingExponent_zero hw₂ hd
    have h := (p_pow_mul_eq_zero_iff_mem (Nat.sub_le k b) d₂).mp hb2
    rwa [Nat.sub_sub_self hbk] at h
  obtain ⟨q₁, hq₁⟩ := hd₁
  obtain ⟨q₂, hq₂⟩ := hd₂
  refine ⟨u, v, u * r₁ + v * (s₁ - s₂) + q₁, u * s₂ + v * r₂ + q₂, hu.symm, hv.symm, ?_, ?_⟩
  · have hy₁_eq : y₁ = (c.val : ZMod (p ^ k)) + (p ^ b : ZMod (p ^ k)) * s₂ :=
      eq_add_of_sub_eq' hs₂.symm
    have hx₂_eq : x₂ = -((p ^ (a - b) : ZMod (p ^ k)) * (c.val : ZMod (p ^ k))) +
        (p ^ a : ZMod (p ^ k)) * (s₁ - s₂) := by
      have hsub : x₂ = (p ^ a : ZMod (p ^ k)) * s₁ - (p ^ (a - b) : ZMod (p ^ k)) * y₁ :=
        eq_sub_of_add_eq hs₁.symm
      rw [hsub, hy₁_eq, hpa]; ring
    have hm₁ : m₁ = u * x₁ + v * x₂ + d₁ := by dsimp [d₁]; ring
    rw [hm₁, ← hr₁, hx₂_eq, ← hq₁]; ring
  · have hy₁_eq : y₁ = (c.val : ZMod (p ^ k)) + (p ^ b : ZMod (p ^ k)) * s₂ :=
      eq_add_of_sub_eq' hs₂.symm
    have hm₂ : m₂ = u * y₁ + v * y₂ + d₂ := by dsimp [d₂]; ring
    rw [hm₂, hy₁_eq, ← hr₂, ← hq₂]; ring

/-- Explicit bijection between `ZMod (p ^ b)` and the bosonic Lagrangian fiber over
`diagSubgroup p k a b` for `0 ≤ b ≤ a ≤ k`. -/
noncomputable def diagFiberEquiv {p k a b : ℕ} [Fact p.Prime] (hb : b ≤ a) (ha : a ≤ k) :
    ZMod (p ^ b) ≃
      {L : AddSubgroup (Charge (p ^ k)) //
        IsLagrangian (p ^ k) L ∧ L.map (AddMonoidHom.fst _ _) = diagSubgroup p k a b} :=
  Equiv.ofBijective
    (fun c => ⟨diagLag p k a b c, diagLag_isLagrangian hb ha c, diagLag_map_fst c⟩)
    ⟨fun _ _ h => diagLag_injective hb ha (congrArg Subtype.val h),
     fun ⟨L, hL, hfst⟩ => by
       obtain ⟨c, rfl⟩ := eq_diagLag_of_map_fst hb ha hL hfst; exact ⟨c, rfl⟩⟩

/-- Exact bosonic Lagrangian fiber size over `diagSubgroup p k a b`: `p ^ b`. -/
theorem diag_fiber_card {p k a b : ℕ} [Fact p.Prime] (hb : b ≤ a) (ha : a ≤ k) :
    Nat.card {L : AddSubgroup (Charge (p ^ k)) //
      IsLagrangian (p ^ k) L ∧ L.map (AddMonoidHom.fst _ _) = diagSubgroup p k a b} = p ^ b := by
  rw [← Nat.card_congr (diagFiberEquiv hb ha), Nat.card_zmod]

/-- Exact bosonic Lagrangian fiber size over any HNF subgroup `hnfSubgroup t`:
`p ^ (hnfTypeB p k t)`. -/
theorem hnf_fiber_card {p k : ℕ} [Fact p.Prime] (t : HNFParam p k) :
    Nat.card {L : AddSubgroup (Charge (p ^ k)) //
      IsLagrangian (p ^ k) L ∧ L.map (AddMonoidHom.fst _ _) = hnfSubgroup t} =
      p ^ (hnfTypeB p k t) := by
  obtain ⟨g, hg⟩ := exists_gl2_map_hnfSubgroup t
  rw [Nat.card_congr (fiberEquivGL2 g (hnfSubgroup t)), hg]
  exact diag_fiber_card (hnfTypeB_le_typeA t) (hnfTypeA_le t)

/-! ### 3. Prime-power closed form `primePowerLagCount p k` -/

/-- Exact number of bosonic Lagrangian subgroups of `ℤ_{p^k} × ℤ_{p^k}` SymTFT:
`(k + 1) * p ^ k + ∑ j ∈ Finset.range k, 2 * (j + 1) * p ^ j`. -/
def primePowerLagCount (p k : ℕ) : ℕ :=
  (k + 1) * p ^ k + ∑ j ∈ Finset.range k, 2 * (j + 1) * p ^ j

private theorem primePowerLagCount_eq_stratum_sum (p k : ℕ) :
    ∑ a ∈ Finset.range (k + 1),
      (p ^ a + ∑ _b ∈ Finset.range a, p ^ (a - 1) * (p + 1)) = primePowerLagCount p k := by
  induction k with
  | zero => simp [primePowerLagCount]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, primePowerLagCount, primePowerLagCount]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.add_sub_cancel, pow_succ]
    rw [Finset.sum_range_succ]
    ring

/-- Complete all-prime-power count of bosonic Lagrangian subgroups of `Charge (p ^ k)`
for every prime `p` and exponent `k : ℕ`. -/
theorem lagrangian_prime_pow_card {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    Nat.card {L : AddSubgroup (Charge (p ^ k)) // IsLagrangian (p ^ k) L} =
      primePowerLagCount p k := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let fstHom : Charge (p ^ k) →+ ChargeVector (p ^ k) := AddMonoidHom.fst _ _
  let eFib : {L : AddSubgroup (Charge (p ^ k)) // IsLagrangian (p ^ k) L} ≃
      (t : HNFParam p k) × {L : AddSubgroup (Charge (p ^ k)) //
        IsLagrangian (p ^ k) L ∧ L.map fstHom = hnfSubgroup t} :=
    { toFun := fun L =>
        ⟨(hnfEquiv p k).symm (L.1.map fstHom),
         ⟨L.1, L.2, ((hnfEquiv p k).apply_symm_apply (L.1.map fstHom)).symm⟩⟩
      invFun := fun x => ⟨x.2.1, x.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨t, ⟨L, hL, hfst⟩⟩ => by
        have ht : (hnfEquiv p k).symm (L.map fstHom) = t := by
          rw [hfst]; exact (hnfEquiv p k).symm_apply_apply t
        refine Sigma.ext ht ?_
        cases ht; rfl }
  have : Fintype (HNFParam p k) := Fintype.ofFinite _
  have : ∀ t : HNFParam p k,
      Fintype {L : AddSubgroup (Charge (p ^ k)) //
        IsLagrangian (p ^ k) L ∧ L.map fstHom = hnfSubgroup t} :=
    fun _ => Fintype.ofFinite _
  rw [Nat.card_congr eFib, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ t : HNFParam p k,
      Fintype.card {L : AddSubgroup (Charge (p ^ k)) //
        IsLagrangian (p ^ k) L ∧ L.map fstHom = hnfSubgroup t} =
      p ^ (hnfTypeB p k t) := fun t => by rw [← Nat.card_eq_fintype_card]; exact hnf_fiber_card t
  simp_rw [hfib]
  have hgroupA : ∑ t : HNFParam p k, p ^ (hnfTypeB p k t) =
      ∑ a ∈ Finset.range (k + 1),
        ∑ t ∈ Finset.univ.filter (fun t : HNFParam p k => hnfTypeA p k t = a),
          p ^ (hnfTypeB p k t) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := hnfTypeA p k) (t := Finset.range (k + 1))
      (fun t _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hnfTypeA_le t)))]
  rw [hgroupA, ← primePowerLagCount_eq_stratum_sum]
  apply Finset.sum_congr rfl
  intro a ha_mem
  have ha : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_mem)
  have hgroupB : ∑ t ∈ Finset.univ.filter (fun t : HNFParam p k => hnfTypeA p k t = a),
        p ^ (hnfTypeB p k t) =
      ∑ b ∈ Finset.range (a + 1),
        ∑ t ∈ (Finset.univ.filter (fun t : HNFParam p k => hnfTypeA p k t = a)).filter
          (fun t => hnfTypeB p k t = b), p ^ (hnfTypeB p k t) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := hnfTypeB p k) (t := Finset.range (a + 1))]
    intro t ht
    have hta : hnfTypeA p k t = a := (Finset.mem_filter.mp ht).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hta ▸ hnfTypeB_le_typeA t))
  rw [hgroupB, Finset.sum_range_succ, add_comm]
  have hcard_ab : ∀ b,
      ∑ t ∈ (Finset.univ.filter (fun t : HNFParam p k => hnfTypeA p k t = a)).filter
        (fun t => hnfTypeB p k t = b), p ^ (hnfTypeB p k t) =
      Nat.card {t : HNFParam p k // hnfTypeA p k t = a ∧ hnfTypeB p k t = b} * p ^ b := fun b => by
    have hconst : ∑ t ∈ (Finset.univ.filter (fun t : HNFParam p k => hnfTypeA p k t = a)).filter
        (fun t => hnfTypeB p k t = b), p ^ (hnfTypeB p k t) =
      ((Finset.univ.filter (fun t : HNFParam p k => hnfTypeA p k t = a)).filter
        (fun t => hnfTypeB p k t = b)).card * p ^ b := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    rw [hconst]; congr 1
    rw [Finset.filter_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_ab a, card_hnf_diag_type ha, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb_mem
  have hba : b < a := Finset.mem_range.mp hb_mem
  rw [hcard_ab b, card_hnf_offDiag_type hba ha]
  calc p ^ (a - b - 1) * (p + 1) * p ^ b = (p ^ (a - b - 1) * p ^ b) * (p + 1) := by ring
    _ = p ^ (a - 1) * (p + 1) := by rw [← pow_add, show a - b - 1 + b = a - 1 by omega]

/-! ### 4. Universal all-`N` closed form via CRT multiplicativity -/

/-- Complete closed-form count of bosonic Lagrangian subgroups of `ℤ_N × ℤ_N` SymTFT
for every positive integer `N ≥ 1`. -/
theorem lagrangian_all_nat_card {N : ℕ} (hN : 0 < N) :
    Nat.card {L : AddSubgroup (Charge N) // IsLagrangian N L} =
      ∏ p ∈ N.primeFactors, primePowerLagCount p (N.factorization p) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h1 : N = 1
    · subst h1; simp [lagrangian_card_one]
    · set p := N.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      set k := N.factorization p
      have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp hN.ne' (Nat.minFac_dvd N)
      set M := N / p ^ k
      have hmul : p ^ k * M = N := Nat.mul_div_cancel' (Nat.ordProj_dvd N p)
      have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 => hN.ne' (by rw [← hmul, h0, mul_zero])
      have hp_ndvd_M : ¬ p ∣ M := Nat.not_dvd_ordCompl hp hN.ne'
      have hcop : Nat.Coprime (p ^ k) M := (hp.coprime_iff_not_dvd.mpr hp_ndvd_M).pow_left k
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
      have hM_lt : M < N := by rw [← hmul]; exact lt_mul_of_one_lt_left hM_pos hpk_gt1
      have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
      have : NeZero M := ⟨hM_pos.ne'⟩
      rw [← hmul, lagrangian_card_mul hcop, lagrangian_prime_pow_card hp k, ih M hM_lt hM_pos]
      have hpf : (p ^ k * M).primeFactors = insert p M.primeFactors := by
        rw [Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) hM_pos.ne',
          Nat.primeFactors_pow p hk_pos.ne', hp.primeFactors]
        simp
      have hp_not_mem : p ∉ M.primeFactors := by simp [Nat.mem_primeFactors, hp_ndvd_M]
      rw [hpf, Finset.prod_insert hp_not_mem]
      congr 1
      · rw [hmul]
      · apply Finset.prod_congr rfl
        intro q hq
        have hqp : q ≠ p := fun h => hp_not_mem (h ▸ hq)
        have hfac : (p ^ k * M).factorization q = M.factorization q := by
          rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hM_pos.ne', Finsupp.add_apply,
            Nat.Prime.factorization_pow hp, Finsupp.single_eq_of_ne hqp, zero_add]
        rw [hfac]

/-! ### 5. Concrete recovery, benchmarks, `N = 8` witness, and master theorem -/

theorem primePowerLagCount_one (p : ℕ) : primePowerLagCount p 1 = 2 * p + 2 := by
  simp [primePowerLagCount]

theorem primePowerLagCount_two (p : ℕ) : primePowerLagCount p 2 = 3 * p ^ 2 + 4 * p + 2 := by
  simp [primePowerLagCount, Finset.sum_range_succ]; ring

theorem primePowerLagCount_three (p : ℕ) :
    primePowerLagCount p 3 = 4 * p ^ 3 + 6 * p ^ 2 + 4 * p + 2 := by
  simp [primePowerLagCount, Finset.sum_range_succ]; ring

theorem lagrangian_card_eight :
    Nat.card {L : AddSubgroup (Charge 8) // IsLagrangian 8 L} = 66 := by
  have h := lagrangian_prime_pow_card Nat.prime_two 3
  rw [show (2 : ℕ) ^ 3 = 8 by norm_num, primePowerLagCount_three] at h
  simpa using h

theorem lagrangian_card_sixteen :
    Nat.card {L : AddSubgroup (Charge 16) // IsLagrangian 16 L} = 178 := by
  have h := lagrangian_prime_pow_card Nat.prime_two 4
  rw [show (2 : ℕ) ^ 4 = 16 by norm_num] at h
  simpa [primePowerLagCount, Finset.sum_range_succ] using h

theorem lagrangian_card_twentyfour :
    Nat.card {L : AddSubgroup (Charge 24) // IsLagrangian 24 L} = 528 := by
  have h := lagrangian_card_mul (m := 8) (n := 3) (by decide)
  rw [show 8 * 3 = 24 by norm_num, lagrangian_card_eight, lagrangian_card_three] at h
  exact h

theorem lagrangian_card_twentyseven :
    Nat.card {L : AddSubgroup (Charge 27) // IsLagrangian 27 L} = 176 := by
  have h := lagrangian_prime_pow_card Nat.prime_three 3
  rw [show (3 : ℕ) ^ 3 = 27 by norm_num, primePowerLagCount_three] at h
  simpa using h

/-- Direct `N = 8` sanity check: the intermediate type-`(2, 1)` electric subgroup
`diagSubgroup 2 3 2 1` supports two distinct bosonic Lagrangian lifts (`c = 0` and `c = 1`),
confirming non-trivial fiber twisting in an intermediate prime-cube stratum. -/
theorem lagrangian_eight_twisted_intermediate_witness :
    IsLagrangian (2 ^ 3) (diagLag 2 3 2 1 0) ∧
      IsLagrangian (2 ^ 3) (diagLag 2 3 2 1 1) ∧
      (diagLag 2 3 2 1 0).map (AddMonoidHom.fst _ _) = diagSubgroup 2 3 2 1 ∧
      (diagLag 2 3 2 1 1).map (AddMonoidHom.fst _ _) = diagSubgroup 2 3 2 1 ∧
      diagLag 2 3 2 1 0 ≠ diagLag 2 3 2 1 1 ∧
      Nat.card {L : AddSubgroup (Charge (2 ^ 3)) //
        IsLagrangian (2 ^ 3) L ∧ L.map (AddMonoidHom.fst _ _) = diagSubgroup 2 3 2 1} = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨diagLag_isLagrangian (by omega) (by omega) 0,
    diagLag_isLagrangian (by omega) (by omega) 1,
    diagLag_map_fst 0, diagLag_map_fst 1,
    fun h => (zero_ne_one : (0 : ZMod (2 ^ 1)) ≠ 1) (diagLag_injective (by omega) (by omega) h),
    by simpa using diag_fiber_card (p := 2) (k := 3) (a := 2) (b := 1) (by omega) (by omega)⟩

/-- Master summary theorem closing the bosonic Lagrangian subgroup classification of the
rank-2 Abelian SymTFT `Z(Vec_{ℤ_N × ℤ_N})` for all prime powers `p ^ k` and all `N ≥ 1`. -/
theorem rankTwoSymTFT_all_nat_master :
    (∀ (p k : ℕ) [Fact p.Prime],
      (∀ a ≤ k, Nat.card {t : HNFParam p k // hnfTypeA p k t = a ∧ hnfTypeB p k t = a} = 1) ∧
      (∀ a b, b < a → a ≤ k →
        Nat.card {t : HNFParam p k // hnfTypeA p k t = a ∧ hnfTypeB p k t = b} =
          p ^ (a - b - 1) * (p + 1)) ∧
      (∀ a b, b ≤ a → a ≤ k →
        Nat.card {L : AddSubgroup (Charge (p ^ k)) //
          IsLagrangian (p ^ k) L ∧ L.map (AddMonoidHom.fst _ _) = diagSubgroup p k a b} =
          p ^ b)) ∧
    (∀ p k : ℕ, Nat.Prime p →
      Nat.card {L : AddSubgroup (Charge (p ^ k)) // IsLagrangian (p ^ k) L} =
        primePowerLagCount p k) ∧
    (∀ N : ℕ, 0 < N →
      Nat.card {L : AddSubgroup (Charge N) // IsLagrangian N L} =
        ∏ p ∈ N.primeFactors, primePowerLagCount p (N.factorization p)) ∧
    (∀ p : ℕ, primePowerLagCount p 1 = 2 * p + 2 ∧
      primePowerLagCount p 2 = 3 * p ^ 2 + 4 * p + 2 ∧
      primePowerLagCount p 3 = 4 * p ^ 3 + 6 * p ^ 2 + 4 * p + 2) ∧
    Nat.card {L : AddSubgroup (Charge 8) // IsLagrangian 8 L} = 66 ∧
    Nat.card {L : AddSubgroup (Charge 16) // IsLagrangian 16 L} = 178 ∧
    Nat.card {L : AddSubgroup (Charge 24) // IsLagrangian 24 L} = 528 ∧
    Nat.card {L : AddSubgroup (Charge 27) // IsLagrangian 27 L} = 176 :=
  ⟨fun _ _ _ => ⟨fun _ ha => card_hnf_diag_type ha, fun _ _ hba ha => card_hnf_offDiag_type hba ha,
      fun _ _ hb ha => diag_fiber_card hb ha⟩,
   fun _ k hp => lagrangian_prime_pow_card hp k,
   fun _ hN => lagrangian_all_nat_card hN,
   fun p => ⟨primePowerLagCount_one p, primePowerLagCount_two p, primePowerLagCount_three p⟩,
   lagrangian_card_eight, lagrangian_card_sixteen, lagrangian_card_twentyfour,
   lagrangian_card_twentyseven⟩

end EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTAllN
