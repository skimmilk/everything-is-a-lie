/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SymTFT.RankTwoSymTFTComposite
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Invariant-factor strata of subgroups of `ℤ_{p^k} × ℤ_{p^k}`

Classifies all additive subgroups `H ≤ ChargeVector (p ^ k) = ZMod (p ^ k) × ZMod (p ^ k)` for
any prime `p` and exponent `k : ℕ`:

1. **Subgroups of `ZMod (p ^ k)`:** Every subgroup equals `powSubgroup p k i = p ^ i • ⊤` for a
   unique `i ≤ k`, with cardinality `p ^ (k - i)`.
2. **Hermite Normal Form (`HNFParam p k`):** Explicit bijection `hnfEquiv` parameterizing every
   subgroup `H ≤ ChargeVector (p ^ k)` by a unique triple `(i, j, r)` with `i, j ≤ k`,
   `r < p ^ j`, and `p ^ j ∣ p ^ (k - i) * r`.
3. **Explicit `GL₂(ZMod (p ^ k))` reduction to diagonal normal form:** Every subgroup
   `hnfSubgroup t` is mapped by an explicit `g : GL2 (p ^ k)` to the diagonal subgroup
   `diagSubgroup p k a b = p ^ (k - a) • ⊤ × p ^ (k - b) • ⊤` where `0 ≤ b ≤ a ≤ k` are the
   invariant-factor exponents of `t`.
4. **Exact stratum cardinalities:** There is `1` subgroup of type `(a, a)`, and exactly
   `p ^ (a - b - 1) * (p + 1)` subgroups of type `(a, b)` for `0 ≤ b < a ≤ k`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTAllN

open EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFT
open EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTComposite

/-! ### 1. Subgroups of `ZMod (p ^ k)` -/

/-- The subgroup of multiples of `p ^ i` inside `ZMod (p ^ k)`. -/
def powSubgroup (p k i : ℕ) : AddSubgroup (ZMod (p ^ k)) where
  carrier := {z | ∃ w : ZMod (p ^ k), (p ^ i : ZMod (p ^ k)) * w = z}
  zero_mem' := ⟨0, mul_zero _⟩
  add_mem' := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ + w₂, by rw [mul_add, h₁, h₂]⟩
  neg_mem' := fun ⟨w, hw⟩ => ⟨-w, by rw [mul_neg, hw]⟩

theorem mem_powSubgroup {p k i : ℕ} (z : ZMod (p ^ k)) :
    z ∈ powSubgroup p k i ↔ ∃ w : ZMod (p ^ k), (p ^ i : ZMod (p ^ k)) * w = z := Iff.rfl

theorem mem_powSubgroup_iff_dvd {p k i : ℕ} [Fact p.Prime] (hi : i ≤ k) (z : ZMod (p ^ k)) :
    z ∈ powSubgroup p k i ↔ p ^ i ∣ z.val := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  refine ⟨fun ⟨w, hw⟩ => ?_, fun ⟨q, hq⟩ =>
    ⟨(q : ZMod (p ^ k)), by rw [← Nat.cast_pow, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]⟩⟩
  rw [← hw, show (p ^ i : ZMod (p ^ k)) * w = ((p ^ i * w.val : ℕ) : ZMod (p ^ k)) by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_pow], ZMod.val_natCast]
  exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p hi)).mpr (dvd_mul_right _ _)

theorem p_pow_mul_eq_zero_iff {p k i : ℕ} [Fact p.Prime] (hi : i ≤ k) (z : ZMod (p ^ k)) :
    (p ^ i : ZMod (p ^ k)) * z = 0 ↔ p ^ (k - i) ∣ z.val := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have h1 : (p ^ i : ZMod (p ^ k)) * z = ((p ^ i * z.val : ℕ) : ZMod (p ^ k)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_pow]
  rw [h1, ZMod.natCast_eq_zero_iff]
  generalize z.val = m
  rw [show p ^ k = p ^ i * p ^ (k - i) by rw [← pow_add, Nat.add_sub_of_le hi]]
  exact Nat.mul_dvd_mul_iff_left (pow_pos hp.pos i)

theorem p_pow_mul_eq_zero_iff_mem {p k i : ℕ} [Fact p.Prime] (hi : i ≤ k) (z : ZMod (p ^ k)) :
    (p ^ i : ZMod (p ^ k)) * z = 0 ↔ z ∈ powSubgroup p k (k - i) := by
  rw [p_pow_mul_eq_zero_iff hi, mem_powSubgroup_iff_dvd (Nat.sub_le k i)]

/-- Explicit bijection `ZMod (p ^ (k - i)) ≃ powSubgroup p k i`. -/
noncomputable def powSubgroupEquiv {p k i : ℕ} [Fact p.Prime] (hi : i ≤ k) :
    ZMod (p ^ (k - i)) ≃ powSubgroup p k i := by
  have hp : p.Prime := Fact.out
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  haveI : NeZero (p ^ (k - i)) := ⟨pow_ne_zero (k - i) hp.ne_zero⟩
  have hsplit : p ^ i * p ^ (k - i) = p ^ k := by rw [← pow_add, Nat.add_sub_of_le hi]
  exact Equiv.ofBijective
    (fun a => ⟨((p ^ i * a.val : ℕ) : ZMod (p ^ k)), ⟨(a.val : ZMod (p ^ k)), by rw [Nat.cast_mul, Nat.cast_pow]⟩⟩)
    ⟨fun a b h => by
      have hv := congrArg (fun x : powSubgroup p k i => x.1.val) h
      have hlt : ∀ x : ZMod (p ^ (k - i)), p ^ i * x.val < p ^ k := fun x => by
        rw [← hsplit]; exact Nat.mul_lt_mul_of_pos_left x.val_lt (pow_pos hp.pos i)
      simp only [ZMod.val_natCast_of_lt (hlt a), ZMod.val_natCast_of_lt (hlt b)] at hv
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) hv),
     fun ⟨z, hz⟩ => by
      obtain ⟨q, hq⟩ := (mem_powSubgroup_iff_dvd hi z).mp hz
      have hq_lt : q < p ^ (k - i) :=
        (Nat.mul_lt_mul_left (pow_pos hp.pos i)).mp (by rw [← hq, hsplit]; exact z.val_lt)
      exact ⟨(q : ZMod (p ^ (k - i))), Subtype.ext (by simp [ZMod.val_natCast_of_lt hq_lt, ← hq])⟩⟩

theorem powSubgroup_card {p k i : ℕ} [Fact p.Prime] (hi : i ≤ k) :
    Nat.card (powSubgroup p k i) = p ^ (k - i) := by
  rw [← Nat.card_congr (powSubgroupEquiv hi), Nat.card_zmod]

theorem powSubgroup_injective {p k i j : ℕ} [Fact p.Prime] (hi : i ≤ k) (hj : j ≤ k)
    (h : powSubgroup p k i = powSubgroup p k j) : i = j := by
  have hp : p.Prime := Fact.out
  have hc : p ^ (k - i) = p ^ (k - j) := by rw [← powSubgroup_card hi, ← powSubgroup_card hj, h]
  have hsub : k - i = k - j := Nat.pow_right_injective hp.two_le hc
  omega

theorem existsUnique_powSubgroup {p k : ℕ} [Fact p.Prime] (S : AddSubgroup (ZMod (p ^ k))) :
    ∃ i, i ≤ k ∧ S = powSubgroup p k i := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hdvd : Nat.card S ∣ p ^ k := by simpa [Nat.card_zmod] using nat_card_subgroup_dvd S
  obtain ⟨c, hc_le, hc_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  refine ⟨k - c, Nat.sub_le k c, ?_⟩
  have hle : S ≤ powSubgroup p k (k - c) := fun x hx => by
    have hsmul : (Nat.card S) • (⟨x, hx⟩ : S) = 0 := by
      have : Fintype S := Fintype.ofFinite S
      rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
    have h0 : (p ^ c : ZMod (p ^ k)) * x = 0 := by
      simpa [hc_eq, nsmul_eq_mul, Nat.cast_pow] using congrArg (Subtype.val : S → ZMod (p ^ k)) hsmul
    exact (p_pow_mul_eq_zero_iff_mem hc_le x).mp h0
  exact addSubgroup_eq_of_le_of_card_eq hle
    (by rw [hc_eq, powSubgroup_card (Nat.sub_le k c), Nat.sub_sub_self hc_le])

theorem natCast_sub_mem_powSubgroup_iff {p k j a b : ℕ} [Fact p.Prime] (hj : j ≤ k)
    (ha : a < p ^ j) (hb : b < p ^ j) :
    ((a : ZMod (p ^ k)) - (b : ZMod (p ^ k))) ∈ powSubgroup p k j ↔ a = b := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hjk : p ^ j ≤ p ^ k := Nat.pow_le_pow_right hp.pos hj
  refine ⟨fun h => ?_, fun h => by subst h; rw [sub_self]; exact (powSubgroup p k j).zero_mem⟩
  have haux : ∀ {x y : ℕ}, x < p ^ j → y ≤ x →
      ((x : ZMod (p ^ k)) - (y : ZMod (p ^ k))) ∈ powSubgroup p k j → x = y := fun hx hy hm => by
    rw [← Nat.cast_sub hy, mem_powSubgroup_iff_dvd hj, ZMod.val_natCast_of_lt (by omega)] at hm
    have := Nat.eq_zero_of_dvd_of_lt hm (by omega); omega
  rcases le_total b a with hba | hab
  · exact haux ha hba h
  · exact (haux hb hab (by simpa [neg_sub] using (powSubgroup p k j).neg_mem h)).symm

/-! ### 2. Hermite Normal Form parameterization of subgroups of `ChargeVector (p ^ k)` -/

/-- Canonical Hermite Normal Form parameters for a subgroup of `ZMod (p ^ k) × ZMod (p ^ k)`:
generated by `(p ^ i, r)` and `(0, p ^ j)`. -/
structure HNFParam (p k : ℕ) where
  i : ℕ
  j : ℕ
  r : ℕ
  hi : i ≤ k
  hj : j ≤ k
  hr : r < p ^ j
  hdvd : p ^ j ∣ p ^ (k - i) * r
deriving DecidableEq

/-- Explicit finite embedding of `HNFParam p k` into `Fin (k + 1) × Fin (k + 1) × Fin (p ^ k)`. -/
instance hnfParam_finite (p k : ℕ) [Fact p.Prime] : Finite (HNFParam p k) := by
  have hp : p.Prime := Fact.out
  refine Finite.of_injective
    (fun t : HNFParam p k =>
      (⟨t.i, Nat.lt_succ_of_le t.hi⟩, ⟨t.j, Nat.lt_succ_of_le t.hj⟩,
        ⟨t.r, lt_of_lt_of_le t.hr (Nat.pow_le_pow_right hp.pos t.hj)⟩) :
      HNFParam p k → Fin (k + 1) × Fin (k + 1) × Fin (p ^ k)) ?_
  rintro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- The subgroup of `ChargeVector (p ^ k)` associated to an HNF parameter triple. -/
def hnfSubgroup {p k : ℕ} (t : HNFParam p k) : AddSubgroup (ChargeVector (p ^ k)) where
  carrier := {e | ∃ u v : ZMod (p ^ k),
    e.1 = (p ^ t.i : ZMod (p ^ k)) * u ∧
    e.2 = (t.r : ZMod (p ^ k)) * u + (p ^ t.j : ZMod (p ^ k)) * v}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := fun ⟨u₁, v₁, h₁, h₂⟩ ⟨u₂, v₂, h₃, h₄⟩ =>
    ⟨u₁ + u₂, v₁ + v₂, by change _ + _ = _; rw [h₁, h₃]; ring,
      by change _ + _ = _; rw [h₂, h₄]; ring⟩
  neg_mem' := fun ⟨u, v, h₁, h₂⟩ =>
    ⟨-u, -v, by change -_ = _; rw [h₁]; ring, by change -_ = _; rw [h₂]; ring⟩

theorem hnfSubgroup_fst {p k : ℕ} (t : HNFParam p k) :
    (hnfSubgroup t).map (AddMonoidHom.fst _ _) = powSubgroup p k t.i := by
  ext x
  simp only [AddSubgroup.mem_map, AddMonoidHom.coe_fst, mem_powSubgroup]
  exact ⟨fun ⟨_, ⟨u, _, h₁, _⟩, hy⟩ => ⟨u, h₁.symm.trans hy⟩,
    fun ⟨u, hu⟩ => ⟨((p ^ t.i : ZMod (p ^ k)) * u, (t.r : ZMod (p ^ k)) * u),
      ⟨u, 0, rfl, by ring⟩, hu⟩⟩

theorem hnfSubgroup_snd_ker {p k : ℕ} [Fact p.Prime] (t : HNFParam p k) :
    (hnfSubgroup t).comap (AddMonoidHom.inr _ _) = powSubgroup p k t.j := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  ext y; simp only [AddSubgroup.mem_comap, AddMonoidHom.inr_apply]
  refine ⟨fun ⟨u, v, h0, hy⟩ => ?_, fun ⟨v, hv⟩ => ⟨0, v, by simp, by simp [hv]⟩⟩
  change (0 : ZMod (p ^ k)) = _ at h0; change y = _ at hy
  obtain ⟨q, hq⟩ := (p_pow_mul_eq_zero_iff t.hi u).mp h0.symm
  obtain ⟨w, hw⟩ := t.hdvd
  refine ⟨((w * q : ℕ) : ZMod (p ^ k)) + v, ?_⟩
  rw [hy, mul_add]; congr 1
  have hru : (t.r : ZMod (p ^ k)) * u = ((t.r * u.val : ℕ) : ZMod (p ^ k)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hru, hq, ← Nat.cast_pow, ← Nat.cast_mul]
  congr 1; calc p ^ t.j * (w * q) = (p ^ t.j * w) * q := by ring
    _ = (p ^ (k - t.i) * t.r) * q := by rw [← hw]
    _ = t.r * (p ^ (k - t.i) * q) := by ring

theorem hnfSubgroup_injective {p k : ℕ} [Fact p.Prime] :
    Function.Injective (hnfSubgroup (p := p) (k := k)) := fun t₁ t₂ h => by
  have hi : t₁.i = t₂.i := powSubgroup_injective t₁.hi t₂.hi <| by
    simpa [hnfSubgroup_fst] using congrArg (fun S : AddSubgroup (ChargeVector (p ^ k)) =>
      S.map (AddMonoidHom.fst _ _)) h
  have hj : t₁.j = t₂.j := powSubgroup_injective t₁.hj t₂.hj <| by
    simpa [hnfSubgroup_snd_ker] using congrArg (fun S : AddSubgroup (ChargeVector (p ^ k)) =>
      S.comap (AddMonoidHom.inr _ _)) h
  have hr : t₁.r = t₂.r := by
    have h1 : (((p ^ t₁.i : ZMod (p ^ k)), (t₁.r : ZMod (p ^ k))) : ChargeVector (p ^ k)) ∈
        hnfSubgroup t₂ := h ▸ ⟨1, 0, by ring, by ring⟩
    have h2 : (((p ^ t₁.i : ZMod (p ^ k)), (t₂.r : ZMod (p ^ k))) : ChargeVector (p ^ k)) ∈
        hnfSubgroup t₂ := by rw [hi]; exact ⟨1, 0, by ring, by ring⟩
    have hker : (t₁.r : ZMod (p ^ k)) - (t₂.r : ZMod (p ^ k)) ∈ powSubgroup p k t₂.j := by
      rw [← hnfSubgroup_snd_ker t₂]; simpa using (hnfSubgroup t₂).sub_mem h1 h2
    exact (natCast_sub_mem_powSubgroup_iff t₂.hj (hj ▸ t₁.hr) t₂.hr).mp hker
  cases t₁; cases t₂; simp only at hi hj hr; subst hi; subst hj; subst hr; rfl

theorem hnfSubgroup_surjective {p k : ℕ} [Fact p.Prime] :
    Function.Surjective (hnfSubgroup (p := p) (k := k)) := fun H => by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  obtain ⟨i, hi, hH1⟩ := existsUnique_powSubgroup (p := p) (k := k) (H.map (AddMonoidHom.fst _ _))
  obtain ⟨j, hj, hH2⟩ := existsUnique_powSubgroup (p := p) (k := k) (H.comap (AddMonoidHom.inr _ _))
  obtain ⟨⟨_, y₀⟩, hy₀H, hfst⟩ : (p ^ i : ZMod (p ^ k)) ∈ H.map (AddMonoidHom.fst _ _) := by
    rw [hH1]; exact ⟨1, mul_one _⟩
  change _ = (p ^ i : ZMod (p ^ k)) at hfst; subst hfst
  let r := y₀.val % p ^ j
  have hgen1 : ((p ^ i : ZMod (p ^ k)), (r : ZMod (p ^ k))) ∈ H := by
    have hdiff : y₀ - (r : ZMod (p ^ k)) ∈ powSubgroup p k j :=
      ⟨((y₀.val / p ^ j : ℕ) : ZMod (p ^ k)), by
        rw [← Nat.cast_pow, ← Nat.cast_mul]
        exact eq_sub_of_add_eq (by rw [← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val])⟩
    rw [← hH2] at hdiff
    simpa [sub_sub_cancel] using H.sub_mem hy₀H hdiff
  have hdvd : p ^ j ∣ p ^ (k - i) * r := by
    have hf0 : p ^ (k - i) • (p ^ i : ZMod (p ^ k)) = 0 := by
      rw [nsmul_eq_mul, ← Nat.cast_pow, ← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hi, ZMod.natCast_self]
    have hker : ((p ^ (k - i) * r : ℕ) : ZMod (p ^ k)) ∈ powSubgroup p k j := by
      rw [← hH2]; simpa [Prod.smul_mk, hf0, nsmul_eq_mul, Nat.cast_mul] using H.nsmul_mem hgen1 (p ^ (k - i))
    rw [mem_powSubgroup_iff_dvd hj, ZMod.val_natCast] at hker
    exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p hj)).mp hker
  have hmul_gen : ∀ u : ZMod (p ^ k), ((p ^ i : ZMod (p ^ k)) * u, (r : ZMod (p ^ k)) * u) ∈ H :=
    fun u => by simpa [Prod.smul_mk, nsmul_eq_mul, mul_comm] using H.nsmul_mem hgen1 u.val
  refine ⟨⟨i, j, r, hi, hj, Nat.mod_lt _ (pow_pos hp.pos j), hdvd⟩, ?_⟩
  ext ⟨e₁, e₂⟩; constructor
  · rintro ⟨u, v, rfl, rfl⟩
    have hv : (p ^ j : ZMod (p ^ k)) * v ∈ powSubgroup p k j := ⟨v, rfl⟩
    rw [← hH2] at hv; simpa using H.add_mem (hmul_gen u) hv
  · intro he
    obtain ⟨u, hu⟩ : e₁ ∈ powSubgroup p k i := by rw [← hH1]; exact ⟨(e₁, e₂), he, rfl⟩
    obtain ⟨v, hv⟩ : e₂ - (r : ZMod (p ^ k)) * u ∈ powSubgroup p k j := by
      rw [← hH2]; simpa [hu] using H.sub_mem he (hmul_gen u)
    exact ⟨u, v, hu.symm, by rw [hv]; ring⟩

/-- Explicit bijection between `HNFParam p k` and all additive subgroups of `ChargeVector (p ^ k)`. -/
noncomputable def hnfEquiv (p k : ℕ) [Fact p.Prime] :
    HNFParam p k ≃ AddSubgroup (ChargeVector (p ^ k)) :=
  Equiv.ofBijective hnfSubgroup ⟨hnfSubgroup_injective, hnfSubgroup_surjective⟩

/-! ### 3. Explicit `GL₂(ZMod N)` action and reduction to diagonal normal form -/

/-- An invertible `2 × 2` matrix over `ZMod N`, carrying its explicit inverse determinant. -/
structure GL2 (N : ℕ) where
  a : ZMod N
  b : ZMod N
  c : ZMod N
  d : ZMod N
  detInv : ZMod N
  hdet : (a * d - b * c) * detInv = 1

/-- Action of `g : GL2 N` on `ChargeVector N`. -/
def GL2.actE {N : ℕ} (g : GL2 N) (e : ChargeVector N) : ChargeVector N :=
  (g.a * e.1 + g.b * e.2, g.c * e.1 + g.d * e.2)

/-- Inverse matrix `g⁻¹` in `GL2 N`. -/
def GL2.inv {N : ℕ} (g : GL2 N) : GL2 N where
  a := g.detInv * g.d; b := -(g.detInv * g.b); c := -(g.detInv * g.c); d := g.detInv * g.a
  detInv := g.a * g.d - g.b * g.c
  hdet := by
    calc _ = ((g.a * g.d - g.b * g.c) * g.detInv) * ((g.a * g.d - g.b * g.c) * g.detInv) := by ring
      _ = 1 := by rw [g.hdet, mul_one]

/-- Additive automorphism of `ChargeVector N` induced by `g : GL2 N`. -/
def GL2.equivE {N : ℕ} (g : GL2 N) : ChargeVector N ≃+ ChargeVector N where
  toFun := g.actE
  invFun := g.inv.actE
  left_inv := fun ⟨e₁, e₂⟩ => Prod.ext
    (by simp only [GL2.actE, GL2.inv]; linear_combination e₁ * g.hdet)
    (by simp only [GL2.actE, GL2.inv]; linear_combination e₂ * g.hdet)
  right_inv := fun ⟨e₁, e₂⟩ => Prod.ext
    (by simp only [GL2.actE, GL2.inv]; linear_combination e₁ * g.hdet)
    (by simp only [GL2.actE, GL2.inv]; linear_combination e₂ * g.hdet)
  map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => by
    refine Prod.ext ?_ ?_ <;> simp only [GL2.actE, Prod.fst_add, Prod.snd_add] <;> ring

/-- Canonical diagonal subgroup of invariant-factor type `(a, b)` inside `ChargeVector (p ^ k)`:
`p ^ (k - a) • ⊤ × p ^ (k - b) • ⊤`. -/
def diagSubgroup (p k a b : ℕ) : AddSubgroup (ChargeVector (p ^ k)) :=
  (powSubgroup p k (k - a)).prod (powSubgroup p k (k - b))

/-- Minimum `p`-adic valuation among the generators `(p ^ i, r)` and `(0, p ^ j)`. -/
def hnfMinVal (p : ℕ) {k : ℕ} (t : HNFParam p k) : ℕ :=
  if t.r = 0 then min t.i t.j else min (min t.i t.j) (t.r.factorization p)

/-- Larger invariant-factor exponent `a = k - m` of an HNF subgroup. -/
def hnfTypeA (p k : ℕ) (t : HNFParam p k) : ℕ := k - hnfMinVal p t

/-- Smaller invariant-factor exponent `b = k + m - i - j` of an HNF subgroup. -/
def hnfTypeB (p k : ℕ) (t : HNFParam p k) : ℕ := k + hnfMinVal p t - t.i - t.j

theorem hnfMinVal_le_i (p : ℕ) {k : ℕ} (t : HNFParam p k) : hnfMinVal p t ≤ t.i := by
  unfold hnfMinVal; split_ifs <;> [exact min_le_left _ _; exact le_trans (min_le_left _ _) (min_le_left _ _)]

theorem hnfMinVal_le_j (p : ℕ) {k : ℕ} (t : HNFParam p k) : hnfMinVal p t ≤ t.j := by
  unfold hnfMinVal; split_ifs <;> [exact min_le_right _ _; exact le_trans (min_le_left _ _) (min_le_right _ _)]

theorem pow_hnfMinVal_dvd_r (p : ℕ) {k : ℕ} (t : HNFParam p k) : p ^ hnfMinVal p t ∣ t.r := by
  unfold hnfMinVal; split_ifs with h0 <;>
    [exact h0.symm ▸ dvd_zero _; exact dvd_trans (Nat.pow_dvd_pow p (min_le_right _ _)) (Nat.ordProj_dvd t.r p)]

theorem hnf_sum_le_add_minVal {p k : ℕ} [Fact p.Prime] (t : HNFParam p k) :
    t.i + t.j ≤ k + hnfMinVal p t := by
  have hp : p.Prime := Fact.out
  unfold hnfMinVal; split_ifs with h0
  · have := t.hi; have := t.hj; omega
  · by_cases hle : min t.i t.j ≤ t.r.factorization p
    · rw [min_eq_left hle]; have := t.hi; have := t.hj; omega
    · rw [min_eq_right (le_of_not_ge hle)]
      have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
        (mul_ne_zero (pow_ne_zero _ hp.ne_zero) h0)).mpr t.hdvd p
      rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same,
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) h0, Finsupp.add_apply,
        Nat.Prime.factorization_pow hp, Finsupp.single_eq_same] at hfac
      have := t.hi; omega

theorem hnfTypeB_le_typeA {p k : ℕ} (t : HNFParam p k) : hnfTypeB p k t ≤ hnfTypeA p k t := by
  have := hnfMinVal_le_i p t; have := hnfMinVal_le_j p t; unfold hnfTypeA hnfTypeB; omega

theorem hnfTypeA_le {p k : ℕ} (t : HNFParam p k) : hnfTypeA p k t ≤ k := Nat.sub_le k _

private theorem exists_zmod_inv_of_not_dvd {p k u : ℕ} [Fact p.Prime] (hu : ¬ p ∣ u) :
    ∃ uInv : ZMod (p ^ k), (u : ZMod (p ^ k)) * uInv = 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let unit := ZMod.unitOfCoprime u ((hp.coprime_iff_not_dvd.mpr hu).symm.pow_right k)
  refine ⟨(unit⁻¹ : (ZMod (p ^ k))ˣ).val, ?_⟩
  have hmul : ((unit : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * (unit⁻¹ : (ZMod (p ^ k))ˣ).val = 1 :=
    Units.mul_inv unit
  rwa [ZMod.coe_unitOfCoprime] at hmul

/-- Every subgroup `hnfSubgroup t` of `ChargeVector (p ^ k)` is mapped by an explicit element of
`GL2 (p ^ k)` onto the canonical diagonal subgroup `diagSubgroup p k (hnfTypeA p k t) (hnfTypeB p k t)`. -/
theorem exists_gl2_map_hnfSubgroup {p k : ℕ} [Fact p.Prime] (t : HNFParam p k) :
    ∃ g : GL2 (p ^ k),
      (hnfSubgroup t).map g.equivE.toAddMonoidHom =
        diagSubgroup p k (hnfTypeA p k t) (hnfTypeB p k t) := by
  have hp : p.Prime := Fact.out
  set m := hnfMinVal p t
  have hmi : m ≤ t.i := hnfMinVal_le_i p t
  have hmj : m ≤ t.j := hnfMinVal_le_j p t
  have hsum : t.i + t.j ≤ k + m := hnf_sum_le_add_minVal t
  have hmk : m ≤ k := le_trans hmi t.hi
  have hka : k - hnfTypeA p k t = m := by unfold hnfTypeA; omega
  have hkb : k - hnfTypeB p k t = t.i + t.j - m := by unfold hnfTypeB; omega
  by_cases h1 : m = t.i
  · obtain ⟨q, hq⟩ : p ^ t.i ∣ t.r := h1 ▸ pow_hnfMinVal_dvd_r p t
    refine ⟨⟨1, 0, -(q : ZMod (p ^ k)), 1, 1, by ring⟩, ?_⟩
    rw [diagSubgroup, hka, hkb, h1, Nat.add_sub_cancel_left]
    ext ⟨y₁, y₂⟩
    simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, AddSubgroup.mem_prod,
      mem_powSubgroup, GL2.equivE, GL2.actE, AddEquiv.coe_mk, Equiv.coe_fn_mk, Prod.mk.injEq]
    exact ⟨fun ⟨⟨e₁, e₂⟩, ⟨u, v, he₁, he₂⟩, hy₁, hy₂⟩ => by
        change e₁ = _ at he₁; change e₂ = _ at he₂
        exact ⟨⟨u, by rw [← hy₁, he₁]; ring⟩,
          ⟨v, by rw [← hy₂, he₁, he₂, hq, Nat.cast_mul, Nat.cast_pow]; ring⟩⟩,
      fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ => ⟨((p ^ t.i : ZMod (p ^ k)) * u,
          (t.r : ZMod (p ^ k)) * u + (p ^ t.j : ZMod (p ^ k)) * v), ⟨u, v, rfl, rfl⟩,
        by rw [← hu]; ring, by rw [← hv, hq, Nat.cast_mul, Nat.cast_pow]; ring⟩⟩
  · by_cases h2 : m = t.j
    · have hr0 : t.r = 0 := Nat.eq_zero_of_dvd_of_lt (h2 ▸ pow_hnfMinVal_dvd_r p t) t.hr
      refine ⟨⟨0, 1, 1, 0, -1, by ring⟩, ?_⟩
      rw [diagSubgroup, hka, hkb, h2, Nat.add_sub_cancel]
      ext ⟨y₁, y₂⟩
      simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, AddSubgroup.mem_prod,
        mem_powSubgroup, GL2.equivE, GL2.actE, AddEquiv.coe_mk, Equiv.coe_fn_mk, Prod.mk.injEq]
      exact ⟨fun ⟨⟨e₁, e₂⟩, ⟨u, v, he₁, he₂⟩, hy₁, hy₂⟩ => by
          change e₁ = _ at he₁; change e₂ = _ at he₂
          exact ⟨⟨v, by rw [← hy₁, he₂, hr0]; simp⟩, ⟨u, by rw [← hy₂, he₁]; ring⟩⟩,
        fun ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ => ⟨((p ^ t.i : ZMod (p ^ k)) * u, (p ^ t.j : ZMod (p ^ k)) * v),
          ⟨u, v, rfl, by simp [hr0]⟩, by rw [← hv]; ring, by rw [← hu]; ring⟩⟩
    · have hrne : t.r ≠ 0 := fun hr0 => by
        have hm0 : m = min t.i t.j := by simp [m, hnfMinVal, hr0]
        rcases le_total t.i t.j with hle | hle
        · exact h1 (by rw [hm0, min_eq_left hle])
        · exact h2 (by rw [hm0, min_eq_right hle])
      have hmfac : m = t.r.factorization p := by
        have hm' : m = min (min t.i t.j) (t.r.factorization p) := by simp [m, hnfMinVal, hrne]
        have : m < min t.i t.j := lt_min (lt_of_le_of_ne hmi h1) (lt_of_le_of_ne hmj h2)
        omega
      let u := t.r / p ^ m
      have hru : t.r = u * p ^ m := (Nat.div_mul_cancel (pow_hnfMinVal_dvd_r p t)).symm
      have hu_ndvd : ¬ p ∣ u := by
        rw [show u = t.r / p ^ (t.r.factorization p) by rw [← hmfac]]
        exact Nat.not_dvd_ordCompl hp hrne
      obtain ⟨uInv, huInv⟩ := exists_zmod_inv_of_not_dvd (p := p) (k := k) hu_ndvd
      refine ⟨⟨0, uInv, 1, -(uInv * (p ^ (t.i - m) : ZMod (p ^ k))), -(u : ZMod (p ^ k)),
        by calc _ = (u : ZMod (p ^ k)) * uInv := by ring
            _ = 1 := huInv⟩, ?_⟩
      rw [diagSubgroup, hka, hkb]
      have hpi : (p ^ t.i : ZMod (p ^ k)) = (p ^ (t.i - m) : ZMod (p ^ k)) * (p ^ m : ZMod (p ^ k)) := by
        rw [← pow_add, Nat.sub_add_cancel hmi]
      have hpj : (p ^ t.j : ZMod (p ^ k)) = (p ^ (t.j - m) : ZMod (p ^ k)) * (p ^ m : ZMod (p ^ k)) := by
        rw [← pow_add, Nat.sub_add_cancel hmj]
      have hpij : (p ^ (t.i - m) : ZMod (p ^ k)) * (p ^ t.j : ZMod (p ^ k)) =
          (p ^ (t.i + t.j - m) : ZMod (p ^ k)) := by rw [← pow_add, show t.i - m + t.j = t.i + t.j - m by omega]
      ext ⟨y₁, y₂⟩
      simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, AddSubgroup.mem_prod,
        mem_powSubgroup, GL2.equivE, GL2.actE, AddEquiv.coe_mk, Equiv.coe_fn_mk, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨e₁, e₂⟩, ⟨x, y, he₁, he₂⟩, rfl, rfl⟩
        change e₁ = _ at he₁; change e₂ = _ at he₂
        refine ⟨⟨x + uInv * (p ^ (t.j - m) : ZMod (p ^ k)) * y, ?_⟩, ⟨-(uInv * y), ?_⟩⟩
        · rw [he₂, hru, Nat.cast_mul, Nat.cast_pow, hpj]
          linear_combination -((p ^ m : ZMod (p ^ k)) * x) * huInv
        · rw [he₁, he₂, hru, Nat.cast_mul, Nat.cast_pow, ← hpij, hpi]
          linear_combination ((p ^ (t.i - m) : ZMod (p ^ k)) * (p ^ m : ZMod (p ^ k)) * x) * huInv
      · rintro ⟨⟨A, rfl⟩, ⟨B, rfl⟩⟩
        let x : ZMod (p ^ k) := A + (p ^ (t.j - m) : ZMod (p ^ k)) * B
        let y : ZMod (p ^ k) := -((u : ZMod (p ^ k)) * B)
        refine ⟨((p ^ t.i : ZMod (p ^ k)) * x, (t.r : ZMod (p ^ k)) * x + (p ^ t.j : ZMod (p ^ k)) * y),
          ⟨x, y, rfl, rfl⟩, ?_, ?_⟩
        · rw [hru, Nat.cast_mul, Nat.cast_pow, hpj]
          dsimp [x, y]; linear_combination ((p ^ m : ZMod (p ^ k)) * A) * huInv
        · rw [hru, Nat.cast_mul, Nat.cast_pow, ← hpij, hpi]
          dsimp [x, y]
          linear_combination ((p ^ (t.i - m) : ZMod (p ^ k)) * (p ^ t.j : ZMod (p ^ k)) * B -
            (p ^ (t.i - m) : ZMod (p ^ k)) * (p ^ m : ZMod (p ^ k)) *
              (A + (p ^ (t.j - m) : ZMod (p ^ k)) * B)) * huInv

/-! ### 4. Exact stratum counts for invariant-factor types `(a, b)` -/

/-- For every `a ≤ k`, there is a unique subgroup of `ChargeVector (p ^ k)` of type `(a, a)`. -/
theorem card_hnf_diag_type {p k a : ℕ} [Fact p.Prime] (ha : a ≤ k) :
    Nat.card {t : HNFParam p k // hnfTypeA p k t = a ∧ hnfTypeB p k t = a} = 1 := by
  have hp : p.Prime := Fact.out
  let t0 : HNFParam p k :=
    ⟨k - a, k - a, 0, Nat.sub_le k a, Nat.sub_le k a, pow_pos hp.pos _, dvd_zero _⟩
  have : Unique {t : HNFParam p k // hnfTypeA p k t = a ∧ hnfTypeB p k t = a} :=
    ⟨⟨t0, by simp [hnfTypeA, hnfMinVal, t0, Nat.sub_sub_self ha],
        by simp [hnfTypeB, hnfMinVal, t0]; omega⟩,
     fun ⟨t, hA, hB⟩ => Subtype.ext <| by
      have hmi := hnfMinVal_le_i p t; have hmj := hnfMinVal_le_j p t
      have hmk : hnfMinVal p t ≤ k := le_trans hmi t.hi
      have hsum0 := hnf_sum_le_add_minVal t
      have hm : hnfMinVal p t = k - a := by unfold hnfTypeA at hA; omega
      have hi : t.i = k - a := by unfold hnfTypeB at hB; rw [hm] at hB hsum0; omega
      have hj : t.j = k - a := by unfold hnfTypeB at hB; rw [hm] at hB hsum0; omega
      have hr0 : t.r = 0 := Nat.eq_zero_of_dvd_of_lt
        (by rw [← hm]; exact pow_hnfMinVal_dvd_r p t) (hj ▸ t.hr)
      cases t; simp only at hi hj hr0; subst hi; subst hj; subst hr0; rfl⟩
  exact Nat.card_unique

private theorem card_fin_not_dvd {p β : ℕ} [Fact p.Prime] (hβ : 1 ≤ β) :
    Nat.card {s : Fin (p ^ β) // ¬ p ∣ s.1} = p ^ β - p ^ (β - 1) := by
  have hp : p.Prime := Fact.out
  have hsplit : p * p ^ (β - 1) = p ^ β := by rw [← pow_succ', Nat.sub_add_cancel hβ]
  let eDvd : Fin (p ^ (β - 1)) ≃ {s : Fin (p ^ β) // p ∣ s.1} :=
    Equiv.ofBijective
      (fun q => ⟨⟨p * q.1, by rw [← hsplit]; exact Nat.mul_lt_mul_of_pos_left q.2 hp.pos⟩, dvd_mul_right _ _⟩)
      ⟨fun _ _ h => Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos (congrArg (fun x => x.1.1) h)),
       fun ⟨⟨_, hs⟩, q, hq⟩ =>
        ⟨⟨q, (Nat.mul_lt_mul_left hp.pos).mp (by rw [← hq, hsplit]; exact hs)⟩, Subtype.ext (Fin.ext hq.symm)⟩⟩
  let eSum : {s : Fin (p ^ β) // ¬ p ∣ s.1} ⊕ {s : Fin (p ^ β) // p ∣ s.1} ≃ Fin (p ^ β) :=
    ⟨Sum.elim Subtype.val Subtype.val, fun s => if h : p ∣ s.1 then Sum.inr ⟨s, h⟩ else Sum.inl ⟨s, h⟩,
      fun x => by rcases x with ⟨s, hs⟩ | ⟨s, hs⟩ <;> simp [hs],
      fun s => by by_cases h : p ∣ s.1 <;> simp [h]⟩
  have hcard : Nat.card {s : Fin (p ^ β) // ¬ p ∣ s.1} + p ^ (β - 1) = p ^ β := by
    rw [← Nat.card_fin (p ^ (β - 1)), Nat.card_congr eDvd, ← Nat.card_sum, Nat.card_congr eSum, Nat.card_fin]
  omega

private theorem telescoping_pow_sum {p : ℕ} (hp : 0 < p) (n : ℕ) :
    1 + ∑ j ∈ Finset.range n, (p ^ (j + 1) - p ^ j) = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    exact Nat.add_sub_of_le (Nat.pow_le_pow_right hp (Nat.le_succ n))

/-- Index type for off-diagonal HNF subgroups of type `(a, b)` with `d = a - b ≥ 1`. -/
abbrev OffDiagIdx (p d : ℕ) :=
  (β : Fin (d + 1)) × {s : Fin (p ^ β.1) // 0 < β.1 → β.1 < d → ¬ p ∣ s.1}

/-- Exact bijection between `OffDiagIdx p (a - b)` and HNF subgroups of type `(a, b)` for `b < a ≤ k`. -/
noncomputable def offDiagEquiv {p k a b : ℕ} [Fact p.Prime] (hba : b < a) (ha : a ≤ k) :
    OffDiagIdx p (a - b) ≃ {t : HNFParam p k // hnfTypeA p k t = a ∧ hnfTypeB p k t = b} := by
  have hp : p.Prime := Fact.out
  set m := k - a
  set d := a - b
  refine Equiv.ofBijective (fun ⟨⟨β, hβ⟩, ⟨⟨s, hs⟩, hndvd⟩⟩ => ?_) ⟨?_, ?_⟩
  · have hr_lt : p ^ m * s < p ^ (m + β) := by
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hs (pow_pos hp.pos m)
    have hdvd : p ^ (m + β) ∣ p ^ (k - (m + (d - β))) * (p ^ m * s) := by
      rw [← mul_assoc, ← pow_add]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) s
    let t : HNFParam p k := ⟨m + (d - β), m + β, p ^ m * s, by omega, by omega, hr_lt, hdvd⟩
    have hm_eq : hnfMinVal p t = m := by
      unfold hnfMinVal; dsimp [t]
      by_cases hβ0 : β = 0
      · have hs0 : s = 0 := by subst hβ0; simpa using hs
        simp [hβ0, hs0]
      · by_cases hβd : β = d
        · have hmin : min (m + (d - β)) (m + β) = m := by omega
          split_ifs with h0
          · exact hmin
          · rw [hmin, min_eq_left]
            have hne : s ≠ 0 := fun hs0 => h0 (by simp [hs0])
            rw [Nat.factorization_mul (pow_ne_zero m hp.ne_zero) hne, Finsupp.add_apply,
              Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]; omega
        · have hnd : ¬ p ∣ s := hndvd (by dsimp; omega) (by dsimp; omega)
          have hs0 : s ≠ 0 := fun h0 => hnd (by rw [h0]; exact dvd_zero p)
          have hne : p ^ m * s ≠ 0 := mul_ne_zero (pow_ne_zero m hp.ne_zero) hs0
          rw [if_neg hne, Nat.factorization_mul (pow_ne_zero m hp.ne_zero) hs0, Finsupp.add_apply,
            Nat.Prime.factorization_pow hp, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]; omega
    exact ⟨t, by unfold hnfTypeA; rw [hm_eq]; omega,
      by unfold hnfTypeB; rw [hm_eq]; dsimp [t]; omega⟩
  · rintro ⟨⟨β₁, hβ₁⟩, ⟨⟨s₁, hs₁⟩, _⟩⟩ ⟨⟨β₂, hβ₂⟩, ⟨⟨s₂, hs₂⟩, _⟩⟩ h
    have hval := congrArg (fun x => x.1) h
    have hβeq : β₁ = β₂ := by have := congrArg HNFParam.j hval; dsimp at this; omega
    subst hβeq
    have hseq : s₁ = s₂ := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos m) (congrArg HNFParam.r hval)
    subst hseq; rfl
  · rintro ⟨t, hA, hB⟩
    have hmi := hnfMinVal_le_i p t; have hmj := hnfMinVal_le_j p t
    have hmk : hnfMinVal p t ≤ k := le_trans hmi t.hi
    have hsum0 := hnf_sum_le_add_minVal t
    have hm : hnfMinVal p t = m := by unfold hnfTypeA at hA; omega
    have hsum : t.i + t.j = 2 * m + d := by unfold hnfTypeB at hB; rw [hm] at hB hsum0; omega
    let β := t.j - m
    obtain ⟨s, hs_eq⟩ : p ^ m ∣ t.r := hm ▸ pow_hnfMinVal_dvd_r p t
    have hs_lt : s < p ^ β := (Nat.mul_lt_mul_left (pow_pos hp.pos m)).mp
      (by rw [← hs_eq, ← pow_add, show m + β = t.j by omega]; exact t.hr)
    have hndvd : 0 < β → β < d → ¬ p ∣ s := fun hβ0 hβd hps => by
      have hr0 : t.r ≠ 0 := fun h0 => by
        have : hnfMinVal p t = min t.i t.j := by simp [hnfMinVal, h0]
        omega
      have hs0 : s ≠ 0 := fun h0 => hr0 (by rw [hs_eq, h0, mul_zero])
      have hfac : t.r.factorization p = m := by
        have : hnfMinVal p t = min (min t.i t.j) (t.r.factorization p) := by simp [hnfMinVal, hr0]
        omega
      rw [hs_eq, Nat.factorization_mul (pow_ne_zero m hp.ne_zero) hs0, Finsupp.add_apply,
        Nat.Prime.factorization_pow hp, Finsupp.single_eq_same] at hfac
      have hpos : 0 < s.factorization p := Nat.Prime.factorization_pos_of_dvd hp hs0 hps
      omega
    refine ⟨⟨⟨β, by omega⟩, ⟨⟨s, hs_lt⟩, hndvd⟩⟩, Subtype.ext ?_⟩
    have hi_eq : m + (d - β) = t.i := by omega
    have hj_eq : m + β = t.j := by omega
    cases t; exact HNFParam.mk.injEq .. ▸ ⟨hi_eq, hj_eq, hs_eq.symm⟩

/-- For `0 ≤ b < a ≤ k`, there are exactly `p ^ (a - b - 1) * (p + 1)` subgroups of
`ChargeVector (p ^ k)` of invariant-factor type `(a, b)`. -/
theorem card_hnf_offDiag_type {p k a b : ℕ} [Fact p.Prime] (hba : b < a) (ha : a ≤ k) :
    Nat.card {t : HNFParam p k // hnfTypeA p k t = a ∧ hnfTypeB p k t = b} =
      p ^ (a - b - 1) * (p + 1) := by
  have hp : p.Prime := Fact.out
  set d := a - b
  rw [← Nat.card_congr (offDiagEquiv hba ha)]
  change Nat.card ((β : Fin (d + 1)) × {s : Fin (p ^ β.1) // 0 < β.1 → β.1 < d → ¬ p ∣ s.1}) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm : ∀ β : Fin (d + 1),
      Fintype.card {s : Fin (p ^ β.1) // 0 < β.1 → β.1 < d → ¬ p ∣ s.1} =
        if β.1 = 0 then 1 else if β.1 = d then p ^ d else p ^ β.1 - p ^ (β.1 - 1) := fun ⟨β, hβ⟩ => by
    rw [← Nat.card_eq_fintype_card]
    by_cases h0 : β = 0
    · rw [if_pos h0]
      have : Unique {s : Fin (p ^ β) // 0 < β → β < d → ¬ p ∣ s.1} :=
        ⟨⟨⟨0, by simp [h0]⟩, fun h => by omega⟩,
         fun ⟨⟨s, hs⟩, _⟩ => Subtype.ext (Fin.ext (by simp [h0] at hs; omega))⟩
      exact Nat.card_unique
    · rw [if_neg h0]
      by_cases hbd : β = d
      · rw [if_pos hbd]
        exact (Nat.card_congr (⟨fun x => ⟨x.1.1, hbd ▸ x.1.2⟩,
          fun s => ⟨⟨s.1, hbd.symm ▸ s.2⟩, fun _ _ => by omega⟩, fun _ => rfl, fun _ => rfl⟩ :
          {s : Fin (p ^ β) // 0 < β → β < d → ¬ p ∣ s.1} ≃ Fin (p ^ d))).trans (Nat.card_fin _)
      · rw [if_neg hbd]
        exact (Nat.card_congr (⟨fun x => ⟨x.1, x.2 (by omega) (by omega)⟩,
          fun x => ⟨x.1, fun _ _ => x.2⟩, fun _ => rfl, fun _ => rfl⟩ :
          {s : Fin (p ^ β) // 0 < β → β < d → ¬ p ∣ s.1} ≃ {s : Fin (p ^ β) // ¬ p ∣ s.1})).trans
          (card_fin_not_dvd (by omega))
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun β =>
    if β = 0 then 1 else if β = d then p ^ d else p ^ β - p ^ (β - 1)),
    Finset.sum_range_succ, if_neg (by omega), if_pos rfl,
    show d = (d - 1) + 1 by omega, Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  have hmid : ∑ j ∈ Finset.range (d - 1),
      (if j + 1 = d - 1 + 1 then p ^ (d - 1 + 1) else p ^ (j + 1) - p ^ j) =
      ∑ j ∈ Finset.range (d - 1), (p ^ (j + 1) - p ^ j) :=
    Finset.sum_congr rfl fun j hj => by rw [Finset.mem_range] at hj; rw [if_neg (by omega)]
  rw [hmid, add_comm _ 1, telescoping_pow_sum hp.pos (d - 1), pow_succ]; ring

end EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTAllN
