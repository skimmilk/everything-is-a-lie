/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SymTFT.RankTwoSymTFTLagrangian
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin

/-!
# Bosonic Lagrangian subgroups of `ℤ_N × ℤ_N` SymTFT for composite orders

Extends the prime-order classification (`2 * p + 2`) in `RankTwoSymTFTLagrangian.lean` to
composite orders `N`:

1. **CRT multiplicativity:** For coprime positive `m, n`, the canonical isomorphism
   `crtEquiv : Charge (m * n) ≃+ Charge m × Charge n` splits the spin exponent and induces a
   bijection between bosonic Lagrangian subgroups of order `m * n` and pairs of bosonic
   Lagrangian subgroups of orders `m` and `n`.
2. **Squarefree closed form:** For every squarefree `N`, the exact number of bosonic
   Lagrangian subgroups is `∏ p ∈ N.primeFactors, (2 * p + 2)`, giving `48, 72, 96, 576` at
   `N = 6, 10, 15, 30`.
3. **Square-order non-transverse sublattice:** For every `m ≥ 2`, `squareSublattice m =
   m • Charge (m ^ 2)` is a self-dual bosonic Lagrangian subgroup of `Charge (m ^ 2)` whose
   electric projection has order `m ^ 2 < (m ^ 2) ^ 2`, separating it from the transverse,
   pure-magnetic, and projective-line families.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTComposite

open EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFT

/-! ### 1. Chinese Remainder Theorem multiplicativity -/

/-- Canonical additive equivalence splitting `Charge (m * n)` into `Charge m × Charge n`
for coprime `m` and `n`, induced coordinatewise by `ZMod.chineseRemainder`. -/
def crtEquiv {m n : ℕ} (h : Nat.Coprime m n) : Charge (m * n) ≃+ Charge m × Charge n :=
  let e := (ZMod.chineseRemainder h).toAddEquiv
  { toFun := fun x =>
      ((((e x.1.1).1, (e x.1.2).1), ((e x.2.1).1, (e x.2.2).1)),
       (((e x.1.1).2, (e x.1.2).2), ((e x.2.1).2, (e x.2.2).2)))
    invFun := fun y =>
      ((e.symm (y.1.1.1, y.2.1.1), e.symm (y.1.1.2, y.2.1.2)),
       (e.symm (y.1.2.1, y.2.2.1), e.symm (y.1.2.2, y.2.2.2)))
    left_inv := fun ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩ => by
      simp only [Prod.mk.eta, e.symm_apply_apply]
    right_inv := fun ⟨⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩, ⟨⟨e₁', e₂'⟩, ⟨m₁', m₂'⟩⟩⟩ => by
      simp only [e.apply_symm_apply]
    map_add' := fun x y => by
      ext <;> simp [map_add] }

theorem crtEquiv_spinExponent {m n : ℕ} (h : Nat.Coprime m n) (x : Charge (m * n)) :
    ZMod.chineseRemainder h (spinExponent x) =
      (spinExponent (crtEquiv h x).1, spinExponent (crtEquiv h x).2) := by
  ext <;> simp [spinExponent, pairing, crtEquiv, map_add, map_mul]

theorem crtEquiv_spinExponent_eq_zero_iff {m n : ℕ} (h : Nat.Coprime m n) (x : Charge (m * n)) :
    spinExponent x = 0 ↔
      spinExponent (crtEquiv h x).1 = 0 ∧ spinExponent (crtEquiv h x).2 = 0 := by
  rw [← (ZMod.chineseRemainder h).map_eq_zero_iff, crtEquiv_spinExponent h x, Prod.mk_eq_zero]

private theorem zsmul_charge_zero (N : ℕ) (x : Charge N) : (N : ℤ) • x = 0 := by
  have h1 : ∀ z : ZMod N, (N : ℤ) • z = 0 := fun z => by
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  rcases x with ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  exact Prod.ext (Prod.ext (h1 e₁) (h1 e₂)) (Prod.ext (h1 m₁) (h1 m₂))

/-- Every subgroup of `Charge m × Charge n` for coprime `m, n` splits uniquely as the product
of its coordinate projections. -/
theorem addSubgroup_eq_prod_of_coprime {m n : ℕ} (h : Nat.Coprime m n)
    (H : AddSubgroup (Charge m × Charge n)) :
    H = (H.map (AddMonoidHom.fst _ _)).prod (H.map (AddMonoidHom.snd _ _)) := by
  apply le_antisymm
  · rintro ⟨x, y⟩ hxy
    exact ⟨⟨(x, y), hxy, rfl⟩, ⟨(x, y), hxy, rfl⟩⟩
  · rintro ⟨x, y⟩ ⟨⟨⟨x₁, y₁⟩, h₁, hx⟩, ⟨⟨x₂, y₂⟩, h₂, hy⟩⟩
    change x₁ = x at hx; change y₂ = y at hy
    subst hx; subst hy
    have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
      have hg := Nat.gcd_eq_gcd_ab m n
      rw [h.gcd_eq_one] at hg
      simpa [Nat.cast_one] using hg.symm
    have hleft : (x₁, (0 : Charge n)) ∈ H := by
      have hmem := H.zsmul_mem h₁ ((n : ℤ) * Nat.gcdB m n)
      have heq : ((n : ℤ) * Nat.gcdB m n) • (x₁, y₁) = (x₁, 0) := by
        apply Prod.ext
        · change ((n : ℤ) * Nat.gcdB m n) • x₁ = x₁
          have hsub : (n : ℤ) * Nat.gcdB m n = 1 - (m : ℤ) * Nat.gcdA m n := by linarith
          rw [hsub, sub_zsmul, one_zsmul, mul_comm, mul_zsmul, zsmul_charge_zero, smul_zero,
            neg_zero, add_zero]
        · change ((n : ℤ) * Nat.gcdB m n) • y₁ = 0
          rw [mul_comm, mul_zsmul, zsmul_charge_zero, smul_zero]
      rwa [heq] at hmem
    have hright : ((0 : Charge m), y₂) ∈ H := by
      have hmem := H.zsmul_mem h₂ ((m : ℤ) * Nat.gcdA m n)
      have heq : ((m : ℤ) * Nat.gcdA m n) • (x₂, y₂) = (0, y₂) := by
        apply Prod.ext
        · change ((m : ℤ) * Nat.gcdA m n) • x₂ = 0
          rw [mul_comm, mul_zsmul, zsmul_charge_zero, smul_zero]
        · change ((m : ℤ) * Nat.gcdA m n) • y₂ = y₂
          have hsub : (m : ℤ) * Nat.gcdA m n = 1 - (n : ℤ) * Nat.gcdB m n := by linarith
          rw [hsub, sub_zsmul, one_zsmul, mul_comm, mul_zsmul, zsmul_charge_zero, smul_zero,
            neg_zero, add_zero]
      rwa [heq] at hmem
    simpa using H.add_mem hleft hright

/-- Left CRT projection of a subgroup of `Charge (m * n)` into `Charge m`. -/
def crtLeft {m n : ℕ} (h : Nat.Coprime m n) (L : AddSubgroup (Charge (m * n))) :
    AddSubgroup (Charge m) :=
  (L.map (crtEquiv h).toAddMonoidHom).map (AddMonoidHom.fst _ _)

/-- Right CRT projection of a subgroup of `Charge (m * n)` into `Charge n`. -/
def crtRight {m n : ℕ} (h : Nat.Coprime m n) (L : AddSubgroup (Charge (m * n))) :
    AddSubgroup (Charge n) :=
  (L.map (crtEquiv h).toAddMonoidHom).map (AddMonoidHom.snd _ _)

/-- Reassemble a subgroup of `Charge (m * n)` from subgroups of `Charge m` and `Charge n`. -/
def crtAssemble {m n : ℕ} (h : Nat.Coprime m n)
    (L₁ : AddSubgroup (Charge m)) (L₂ : AddSubgroup (Charge n)) :
    AddSubgroup (Charge (m * n)) :=
  (L₁.prod L₂).map (crtEquiv h).symm.toAddMonoidHom

theorem crt_map_eq_prod {m n : ℕ} (h : Nat.Coprime m n) (L : AddSubgroup (Charge (m * n))) :
    L.map (crtEquiv h).toAddMonoidHom = (crtLeft h L).prod (crtRight h L) :=
  addSubgroup_eq_prod_of_coprime h _

theorem crtAssemble_crtLeft_crtRight {m n : ℕ} (h : Nat.Coprime m n)
    (L : AddSubgroup (Charge (m * n))) :
    crtAssemble h (crtLeft h L) (crtRight h L) = L := by
  rw [crtAssemble, ← crt_map_eq_prod]
  ext x
  simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, hzx⟩; simpa [← hzx] using hz,
    fun hx => ⟨crtEquiv h x, ⟨x, hx, rfl⟩, (crtEquiv h).symm_apply_apply x⟩⟩

theorem crtLeft_crtAssemble {m n : ℕ} (h : Nat.Coprime m n)
    (L₁ : AddSubgroup (Charge m)) (L₂ : AddSubgroup (Charge n)) :
    crtLeft h (crtAssemble h L₁ L₂) = L₁ := by
  have hmap : (crtAssemble h L₁ L₂).map (crtEquiv h).toAddMonoidHom = L₁.prod L₂ := by
    ext ⟨x, y⟩
    simp only [crtAssemble, AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    exact ⟨by rintro ⟨z, ⟨w, hw, rfl⟩, hzw⟩; simpa [← hzw] using hw,
      fun hxy => ⟨(crtEquiv h).symm (x, y), ⟨(x, y), hxy, rfl⟩,
        (crtEquiv h).apply_symm_apply (x, y)⟩⟩
  rw [crtLeft, hmap]
  ext x
  simp only [AddSubgroup.mem_map, AddMonoidHom.coe_fst, AddSubgroup.mem_prod]
  exact ⟨by rintro ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩; exact ha,
    fun hx => ⟨(x, 0), ⟨hx, L₂.zero_mem⟩, rfl⟩⟩

theorem crtRight_crtAssemble {m n : ℕ} (h : Nat.Coprime m n)
    (L₁ : AddSubgroup (Charge m)) (L₂ : AddSubgroup (Charge n)) :
    crtRight h (crtAssemble h L₁ L₂) = L₂ := by
  have hmap : (crtAssemble h L₁ L₂).map (crtEquiv h).toAddMonoidHom = L₁.prod L₂ := by
    ext ⟨x, y⟩
    simp only [crtAssemble, AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    exact ⟨by rintro ⟨z, ⟨w, hw, rfl⟩, hzw⟩; simpa [← hzw] using hw,
      fun hxy => ⟨(crtEquiv h).symm (x, y), ⟨(x, y), hxy, rfl⟩,
        (crtEquiv h).apply_symm_apply (x, y)⟩⟩
  rw [crtRight, hmap]
  ext y
  simp only [AddSubgroup.mem_map, AddMonoidHom.coe_snd, AddSubgroup.mem_prod]
  exact ⟨by rintro ⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩; exact hb,
    fun hy => ⟨(0, y), ⟨L₁.zero_mem, hy⟩, rfl⟩⟩

theorem crt_card_eq_mul {m n : ℕ} (h : Nat.Coprime m n) (L : AddSubgroup (Charge (m * n))) :
    Nat.card L = Nat.card (crtLeft h L) * Nat.card (crtRight h L) := by
  have e1 : L ≃ L.map (crtEquiv h).toAddMonoidHom :=
    (AddSubgroup.equivMapOfInjective L (crtEquiv h).toAddMonoidHom (crtEquiv h).injective).toEquiv
  have e2 : (crtLeft h L).prod (crtRight h L) ≃ crtLeft h L × crtRight h L :=
    (AddSubgroup.prodEquiv (crtLeft h L) (crtRight h L)).toEquiv
  rw [Nat.card_congr e1, crt_map_eq_prod h L, Nat.card_congr e2, Nat.card_prod]

theorem crt_bosonic_iff {m n : ℕ} (h : Nat.Coprime m n) (L : AddSubgroup (Charge (m * n))) :
    Bosonic L ↔ Bosonic (crtLeft h L) ∧ Bosonic (crtRight h L) := by
  constructor
  · intro hL
    have hprod : ∀ p ∈ (crtLeft h L).prod (crtRight h L),
        spinExponent p.1 = 0 ∧ spinExponent p.2 = 0 := by
      intro p hp
      rw [← crt_map_eq_prod h L] at hp
      rcases hp with ⟨x, hx, rfl⟩
      exact (crtEquiv_spinExponent_eq_zero_iff h x).mp (hL x hx)
    exact ⟨fun x hx => (hprod (x, 0) ⟨hx, (crtRight h L).zero_mem⟩).1,
      fun y hy => (hprod (0, y) ⟨(crtLeft h L).zero_mem, hy⟩).2⟩
  · rintro ⟨h₁, h₂⟩ x hx
    have hmem : crtEquiv h x ∈ (crtLeft h L).prod (crtRight h L) := by
      rw [← crt_map_eq_prod h L]; exact ⟨x, hx, rfl⟩
    exact (crtEquiv_spinExponent_eq_zero_iff h x).mpr ⟨h₁ _ hmem.1, h₂ _ hmem.2⟩

theorem card_charge (N : ℕ) : Nat.card (Charge N) = N ^ 4 := by
  simp only [Charge, ChargeVector, Nat.card_prod, Nat.card_zmod]
  ring

theorem nat_card_subgroup_dvd {α : Type*} [AddGroup α] (H : AddSubgroup α) :
    Nat.card H ∣ Nat.card α :=
  ⟨H.index, (AddSubgroup.card_mul_index H).symm⟩

private theorem mul_eq_sq_mul_sq_of_coprime_dvd {m n a b : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (ha : a ∣ m ^ 4) (hb : b ∣ n ^ 4) (hab : a * b = (m * n) ^ 2) :
    a = m ^ 2 ∧ b = n ^ 2 := by
  have ha_dvd : a ∣ m ^ 2 := by
    have hcop_an : Nat.Coprime a (n ^ 2) :=
      ((hcop.pow_left 4).pow_right 2).coprime_dvd_left ha
    have hmul : a ∣ m ^ 2 * n ^ 2 := ⟨b, by rw [← mul_pow, hab]⟩
    exact hcop_an.dvd_of_dvd_mul_right hmul
  have hb_dvd : b ∣ n ^ 2 := by
    have hcop_bm : Nat.Coprime b (m ^ 2) :=
      ((hcop.symm.pow_left 4).pow_right 2).coprime_dvd_left hb
    have hmul : b ∣ n ^ 2 * m ^ 2 := ⟨a, by rw [mul_comm b a, hab, mul_pow, mul_comm]⟩
    exact hcop_bm.dvd_of_dvd_mul_right hmul
  have ha_le : a ≤ m ^ 2 := Nat.le_of_dvd (pow_pos hm 2) ha_dvd
  have hb_le : b ≤ n ^ 2 := Nat.le_of_dvd (pow_pos hn 2) hb_dvd
  have hb_pos : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0, mul_zero] at hab
    exact (pow_pos (mul_pos hm hn) 2).ne hab
  have ha_eq : a = m ^ 2 := by
    by_contra hne
    have hlt : a < m ^ 2 := lt_of_le_of_ne ha_le hne
    have hlt_mul : a * b < m ^ 2 * n ^ 2 :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hb_pos) (Nat.mul_le_mul_left _ hb_le)
    rw [← mul_pow, hab] at hlt_mul
    exact lt_irrefl _ hlt_mul
  have hb_eq : b = n ^ 2 := by
    rw [ha_eq, mul_pow] at hab
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hm 2) hab
  exact ⟨ha_eq, hb_eq⟩

/-- Exact CRT splitting of the bosonic Lagrangian predicate for coprime positive orders. -/
theorem crt_isLagrangian_iff {m n : ℕ} [NeZero m] [NeZero n] (h : Nat.Coprime m n)
    (L : AddSubgroup (Charge (m * n))) :
    IsLagrangian (m * n) L ↔ IsLagrangian m (crtLeft h L) ∧ IsLagrangian n (crtRight h L) := by
  constructor
  · rintro ⟨hbos, hcard⟩
    have ⟨hb1, hb2⟩ := (crt_bosonic_iff h L).mp hbos
    rw [crt_card_eq_mul h L] at hcard
    have ha : Nat.card (crtLeft h L) ∣ m ^ 4 := by
      rw [← card_charge m]; exact nat_card_subgroup_dvd _
    have hb : Nat.card (crtRight h L) ∣ n ^ 4 := by
      rw [← card_charge n]; exact nat_card_subgroup_dvd _
    have ⟨hc1, hc2⟩ := mul_eq_sq_mul_sq_of_coprime_dvd (Nat.pos_of_ne_zero (NeZero.ne m))
      (Nat.pos_of_ne_zero (NeZero.ne n)) h ha hb hcard
    exact ⟨⟨hb1, hc1⟩, ⟨hb2, hc2⟩⟩
  · rintro ⟨⟨hb1, hc1⟩, ⟨hb2, hc2⟩⟩
    exact ⟨(crt_bosonic_iff h L).mpr ⟨hb1, hb2⟩, by
      rw [crt_card_eq_mul h L, hc1, hc2, mul_pow]⟩

/-- Explicit bijection between bosonic Lagrangian subgroups of `Charge (m * n)` and pairs of
bosonic Lagrangian subgroups of `Charge m` and `Charge n` for coprime positive `m, n`. -/
def lagrangianCRTEquiv {m n : ℕ} [NeZero m] [NeZero n] (h : Nat.Coprime m n) :
    {L : AddSubgroup (Charge (m * n)) // IsLagrangian (m * n) L} ≃
      {L : AddSubgroup (Charge m) // IsLagrangian m L} ×
        {L : AddSubgroup (Charge n) // IsLagrangian n L} where
  toFun L :=
    (⟨crtLeft h L.1, ((crt_isLagrangian_iff h L.1).mp L.2).1⟩,
     ⟨crtRight h L.1, ((crt_isLagrangian_iff h L.1).mp L.2).2⟩)
  invFun p :=
    ⟨crtAssemble h p.1.1 p.2.1,
     (crt_isLagrangian_iff h _).mpr
       ⟨by rw [crtLeft_crtAssemble]; exact p.1.2,
        by rw [crtRight_crtAssemble]; exact p.2.2⟩⟩
  left_inv L := Subtype.ext (crtAssemble_crtLeft_crtRight h L.1)
  right_inv p := Prod.ext (Subtype.ext (crtLeft_crtAssemble h p.1.1 p.2.1))
    (Subtype.ext (crtRight_crtAssemble h p.1.1 p.2.1))

/-- Exact multiplicativity of the bosonic Lagrangian subgroup count on coprime orders. -/
theorem lagrangian_card_mul {m n : ℕ} [NeZero m] [NeZero n] (h : Nat.Coprime m n) :
    Nat.card {L : AddSubgroup (Charge (m * n)) // IsLagrangian (m * n) L} =
      Nat.card {L : AddSubgroup (Charge m) // IsLagrangian m L} *
        Nat.card {L : AddSubgroup (Charge n) // IsLagrangian n L} := by
  rw [Nat.card_congr (lagrangianCRTEquiv h), Nat.card_prod]

/-! ### 2. Squarefree closed-form classification and concrete benchmarks -/

theorem lagrangian_card_one :
    Nat.card {L : AddSubgroup (Charge 1) // IsLagrangian 1 L} = 1 := by
  have htop : IsLagrangian 1 (⊤ : AddSubgroup (Charge 1)) :=
    ⟨fun x _ => Subsingleton.elim _ _, by simp⟩
  have : Unique {L : AddSubgroup (Charge 1) // IsLagrangian 1 L} :=
    { default := ⟨⊤, htop⟩
      uniq := fun ⟨L, _⟩ => Subtype.ext (by
        ext x; simp only [AddSubgroup.mem_top, iff_true]
        rw [Subsingleton.elim x 0]; exact L.zero_mem) }
  exact Nat.card_unique

/-- Exact count for a product of two distinct primes `p ≠ q`. -/
theorem lagrangian_mul_primes_card {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    Nat.card {L : AddSubgroup (Charge (p * q)) // IsLagrangian (p * q) L} =
      (2 * p + 2) * (2 * q + 2) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes Fact.out Fact.out).mpr hpq
  rw [lagrangian_card_mul hcop, lagrangian_prime_card, lagrangian_prime_card]

/-- Closed-form count for every squarefree order `N`: `∏ p ∈ N.primeFactors, (2 * p + 2)`. -/
theorem lagrangian_squarefree_card {N : ℕ} (hsq : Squarefree N) :
    Nat.card {L : AddSubgroup (Charge N) // IsLagrangian N L} =
      ∏ p ∈ N.primeFactors, (2 * p + 2) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hN0 : N ≠ 0 := hsq.ne_zero
    by_cases h1 : N = 1
    · subst h1; simp [lagrangian_card_one]
    · set p := N.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hp_dvd : p ∣ N := Nat.minFac_dvd N
      obtain ⟨k, hk⟩ := hp_dvd
      have hk0 : k ≠ 0 := fun h0 => hN0 (by rw [hk, h0, mul_zero])
      have hp_not_dvd_k : ¬ p ∣ k := by
        rintro ⟨r, rfl⟩
        have hsq' : p * p ∣ N := ⟨r, by rw [hk]; ring⟩
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hsq'))
      have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hp_not_dvd_k
      have hsq_pk : Squarefree (p * k) := hk ▸ hsq
      have hsq_k : Squarefree k := hsq_pk.of_mul_right
      have hk_lt : k < N := by
        rw [hk]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt
      have : Fact p.Prime := ⟨hp⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero k := ⟨hk0⟩
      rw [hk, lagrangian_card_mul hcop, lagrangian_prime_card, ih k hk_lt hsq_k]
      have hpf : (p * k).primeFactors = insert p k.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hk0, hp.primeFactors]
        simp
      have hp_not_mem : p ∉ k.primeFactors := by
        simp [Nat.mem_primeFactors, hp_not_dvd_k]
      rw [hpf, Finset.prod_insert hp_not_mem]

theorem lagrangian_card_six :
    Nat.card {L : AddSubgroup (Charge 6) // IsLagrangian 6 L} = 48 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa using lagrangian_mul_primes_card (p := 2) (q := 3) (by decide)

theorem lagrangian_card_ten :
    Nat.card {L : AddSubgroup (Charge 10) // IsLagrangian 10 L} = 72 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  simpa using lagrangian_mul_primes_card (p := 2) (q := 5) (by decide)

theorem lagrangian_card_fifteen :
    Nat.card {L : AddSubgroup (Charge 15) // IsLagrangian 15 L} = 96 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  simpa using lagrangian_mul_primes_card (p := 3) (q := 5) (by decide)

theorem lagrangian_card_thirty :
    Nat.card {L : AddSubgroup (Charge 30) // IsLagrangian 30 L} = 576 := by
  have h := lagrangian_card_mul (m := 6) (n := 5) (by decide)
  rw [show 6 * 5 = 30 by norm_num, lagrangian_card_six, lagrangian_card_five] at h
  exact h

/-! ### 3. Universal self-dual non-transverse sublattice `m • Charge (m ^ 2)` -/

/-- The universal square-order sublattice `m • Charge (m ^ 2)` inside `Charge (m ^ 2)`. -/
def squareSublattice (m : ℕ) : AddSubgroup (Charge (m ^ 2)) :=
  (nsmulAddMonoidHom m : Charge (m ^ 2) →+ Charge (m ^ 2)).range

theorem mem_squareSublattice (m : ℕ) (x : Charge (m ^ 2)) :
    x ∈ squareSublattice m ↔ ∃ y : Charge (m ^ 2), m • y = x := Iff.rfl

theorem squareSublattice_bosonic (m : ℕ) : Bosonic (squareSublattice m) := by
  rintro x ⟨⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩, rfl⟩
  have hsq : ((m : ZMod (m ^ 2)) * (m : ZMod (m ^ 2))) = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  change (m • e₁) * (m • m₁) + (m • e₂) * (m • m₂) = 0
  simp only [nsmul_eq_mul]
  calc (m : ZMod (m ^ 2)) * e₁ * ((m : ZMod (m ^ 2)) * m₁) +
        (m : ZMod (m ^ 2)) * e₂ * ((m : ZMod (m ^ 2)) * m₂)
      = ((m : ZMod (m ^ 2)) * (m : ZMod (m ^ 2))) * (e₁ * m₁ + e₂ * m₂) := by ring
    _ = 0 := by rw [hsq, zero_mul]

/-- Canonical embedding `ZMod m → ZMod (m ^ 2)` given by multiplication by `m`. -/
def mulEmbedZMod (m : ℕ) (a : ZMod m) : ZMod (m ^ 2) := ((m * a.val : ℕ) : ZMod (m ^ 2))

private theorem mulEmbedZMod_injective (m : ℕ) [NeZero m] :
    Function.Injective (mulEmbedZMod m) := by
  intro a b hab
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have ha : m * a.val < m ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left a.val_lt hm
  have hb : m * b.val < m ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left b.val_lt hm
  have hval := congrArg ZMod.val hab
  simp only [mulEmbedZMod, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact ZMod.val_injective m (Nat.eq_of_mul_eq_mul_left hm hval)

private theorem mulEmbedZMod_range (m : ℕ) [NeZero m] (z : ZMod (m ^ 2)) :
    (∃ w : ZMod (m ^ 2), m • w = z) ↔ ∃ a : ZMod m, mulEmbedZMod m a = z := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨(w.val : ZMod m), ?_⟩
    simp only [mulEmbedZMod, nsmul_eq_mul, ZMod.val_natCast]
    have hdiv : m * (w.val % m) + m ^ 2 * (w.val / m) = m * w.val := by
      have hmod := Nat.div_add_mod w.val m
      calc m * (w.val % m) + m ^ 2 * (w.val / m)
          = m * (m * (w.val / m) + w.val % m) := by ring
        _ = m * w.val := by rw [hmod]
    calc ((m * (w.val % m) : ℕ) : ZMod (m ^ 2))
        = ((m * (w.val % m) + m ^ 2 * (w.val / m) : ℕ) : ZMod (m ^ 2)) := by
            rw [Nat.cast_add, Nat.cast_mul (m ^ 2), ZMod.natCast_self, zero_mul, add_zero]
      _ = ((m * w.val : ℕ) : ZMod (m ^ 2)) := by rw [hdiv]
      _ = (m : ZMod (m ^ 2)) * w := by rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  · rintro ⟨a, rfl⟩
    exact ⟨(a.val : ZMod (m ^ 2)), by simp [mulEmbedZMod, nsmul_eq_mul]⟩

/-- Coordinatewise embedding `Charge m → Charge (m ^ 2)` onto `squareSublattice m`. -/
def mulEmbedCharge (m : ℕ) (x : Charge m) : Charge (m ^ 2) :=
  ((mulEmbedZMod m x.1.1, mulEmbedZMod m x.1.2),
   (mulEmbedZMod m x.2.1, mulEmbedZMod m x.2.2))

/-- Parameterization of `squareSublattice m` by `Charge m`. -/
noncomputable def squareSublatticeEquiv (m : ℕ) [NeZero m] :
    Charge m ≃ squareSublattice m :=
  Equiv.ofBijective
    (fun x => ⟨mulEmbedCharge m x,
      ⟨(((x.1.1.val : ZMod (m ^ 2)), (x.1.2.val : ZMod (m ^ 2))),
        ((x.2.1.val : ZMod (m ^ 2)), (x.2.2.val : ZMod (m ^ 2)))), by
        ext <;> simp [mulEmbedCharge, mulEmbedZMod, nsmul_eq_mul]⟩⟩)
    ⟨fun x y h => by
      have hv := congrArg Subtype.val h
      have h11 := mulEmbedZMod_injective m (congrArg (fun z : Charge (m ^ 2) => z.1.1) hv)
      have h12 := mulEmbedZMod_injective m (congrArg (fun z : Charge (m ^ 2) => z.1.2) hv)
      have h21 := mulEmbedZMod_injective m (congrArg (fun z : Charge (m ^ 2) => z.2.1) hv)
      have h22 := mulEmbedZMod_injective m (congrArg (fun z : Charge (m ^ 2) => z.2.2) hv)
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22),
     fun ⟨⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩, ⟨⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩, hEq⟩⟩ => by
      obtain ⟨a₁, ha₁⟩ := (mulEmbedZMod_range m e₁).mp
        ⟨u₁, congrArg (fun z : Charge (m ^ 2) => z.1.1) hEq⟩
      obtain ⟨a₂, ha₂⟩ := (mulEmbedZMod_range m e₂).mp
        ⟨u₂, congrArg (fun z : Charge (m ^ 2) => z.1.2) hEq⟩
      obtain ⟨b₁, hb₁⟩ := (mulEmbedZMod_range m m₁).mp
        ⟨v₁, congrArg (fun z : Charge (m ^ 2) => z.2.1) hEq⟩
      obtain ⟨b₂, hb₂⟩ := (mulEmbedZMod_range m m₂).mp
        ⟨v₂, congrArg (fun z : Charge (m ^ 2) => z.2.2) hEq⟩
      exact ⟨((a₁, a₂), (b₁, b₂)), Subtype.ext (by simp [mulEmbedCharge, ha₁, ha₂, hb₁, hb₂])⟩⟩

theorem squareSublattice_card (m : ℕ) [NeZero m] :
    Nat.card (squareSublattice m) = (m ^ 2) ^ 2 := by
  rw [← Nat.card_congr (squareSublatticeEquiv m), card_charge]; ring

/-- For every positive `m`, `squareSublattice m` is a bosonic Lagrangian subgroup of
`Charge (m ^ 2)`. -/
theorem squareSublattice_isLagrangian (m : ℕ) [NeZero m] :
    IsLagrangian (m ^ 2) (squareSublattice m) :=
  ⟨squareSublattice_bosonic m, squareSublattice_card m⟩

/-- `squareSublattice m` is self-dual under electric–magnetic duality for every `m`. -/
theorem emDuality_map_squareSublattice (m : ℕ) :
    (squareSublattice m).map (emDuality (m ^ 2)).toAddMonoidHom = squareSublattice m := by
  ext x
  simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, mem_squareSublattice]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨emDuality (m ^ 2) y, (map_nsmul (emDuality (m ^ 2)) m y).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨m • emDuality (m ^ 2) y, ⟨emDuality (m ^ 2) y, rfl⟩, ?_⟩
    rw [map_nsmul, emDuality_involutive]

theorem squareSublattice_electric_card (m : ℕ) [NeZero m] :
    Nat.card ((squareSublattice m).map (AddMonoidHom.fst _ _)) = m ^ 2 := by
  let e : ChargeVector m ≃ (squareSublattice m).map (AddMonoidHom.fst _ _) :=
    Equiv.ofBijective
      (fun v => ⟨(mulEmbedZMod m v.1, mulEmbedZMod m v.2),
        ⟨((mulEmbedZMod m v.1, mulEmbedZMod m v.2), (0, 0)),
          ⟨(((v.1.val : ZMod (m ^ 2)), (v.2.val : ZMod (m ^ 2))), (0, 0)), by
            ext <;> simp [mulEmbedZMod, nsmul_eq_mul]⟩, rfl⟩⟩)
      ⟨fun v w h => by
        have hv := congrArg Subtype.val h
        exact Prod.ext
          (mulEmbedZMod_injective m (congrArg Prod.fst hv))
          (mulEmbedZMod_injective m (congrArg Prod.snd hv)),
       fun ⟨⟨e₁, e₂⟩, ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨⟨u₁, u₂⟩, _⟩, hEq⟩, hfst⟩⟩ => by
        cases hfst
        obtain ⟨a₁, ha₁⟩ := (mulEmbedZMod_range m e₁).mp
          ⟨u₁, congrArg (fun z : Charge (m ^ 2) => z.1.1) hEq⟩
        obtain ⟨a₂, ha₂⟩ := (mulEmbedZMod_range m e₂).mp
          ⟨u₂, congrArg (fun z : Charge (m ^ 2) => z.1.2) hEq⟩
        exact ⟨(a₁, a₂), Subtype.ext (Prod.ext ha₁ ha₂)⟩⟩
  rw [← Nat.card_congr e]
  simp [ChargeVector, sq]

private theorem natCast_ne_zero_zmod_sq {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℕ) : ZMod (m ^ 2)) ≠ 0 := by
  have : NeZero (m ^ 2) := ⟨by nlinarith⟩
  intro h
  have hdvd : m ^ 2 ∣ m := (ZMod.natCast_eq_zero_iff m (m ^ 2)).mp h
  have hle : m ^ 2 ≤ m := Nat.le_of_dvd (by omega) hdvd
  nlinarith

/-- For every `m ≥ 2`, `squareSublattice m` is a genuine composite non-transverse bosonic
Lagrangian subgroup: its electric projection has order `m ^ 2 < (m ^ 2) ^ 2`, and it is
disjoint from the transverse, pure-magnetic, and projective-line families. -/
theorem squareSublattice_non_transverse_and_new {m : ℕ} (hm : 2 ≤ m) :
    Nat.card ((squareSublattice m).map (AddMonoidHom.fst _ _)) < (m ^ 2) ^ 2 ∧
      ¬ Transverse (squareSublattice m) ∧
      squareSublattice m ≠ pureMagnetic (m ^ 2) ∧
      (∀ ℓ : ProjLine (m ^ 2), squareSublattice m ≠ lineLagrangian ℓ) ∧
      (∀ a : ZMod (m ^ 2), squareSublattice m ≠ twistGraph a) := by
  have : NeZero m := ⟨by omega⟩
  have hm_ne : ((m : ℕ) : ZMod (m ^ 2)) ≠ 0 := natCast_ne_zero_zmod_sq hm
  have hlt : Nat.card ((squareSublattice m).map (AddMonoidHom.fst _ _)) < (m ^ 2) ^ 2 := by
    rw [squareSublattice_electric_card m]
    have h2 : 1 < m ^ 2 := by nlinarith
    nlinarith
  have hnot_trans : ¬ Transverse (squareSublattice m) := by
    intro htr
    have hmem : (((0, 0), ((m : ZMod (m ^ 2)), 0)) : Charge (m ^ 2)) ∈ squareSublattice m :=
      ⟨((0, 0), (1, 0)), by ext <;> simp [nsmul_eq_mul]⟩
    have heq : (⟨((0, 0), ((m : ZMod (m ^ 2)), 0)), hmem⟩ : squareSublattice m) =
        ⟨0, (squareSublattice m).zero_mem⟩ := htr.1 rfl
    exact hm_ne (congrArg (fun x : squareSublattice m => x.1.2.1) heq)
  have hmem_e1 : ((((m : ZMod (m ^ 2)), 0), (0, 0)) : Charge (m ^ 2)) ∈ squareSublattice m :=
    ⟨((1, 0), (0, 0)), by ext <;> simp [nsmul_eq_mul]⟩
  have hmem_e2 : (((0, (m : ZMod (m ^ 2))), (0, 0)) : Charge (m ^ 2)) ∈ squareSublattice m :=
    ⟨((0, 1), (0, 0)), by ext <;> simp [nsmul_eq_mul]⟩
  refine ⟨hlt, hnot_trans, ?_, ?_, ?_⟩
  · intro heq
    rw [heq, mem_pureMagnetic] at hmem_e1
    exact hm_ne (congrArg Prod.fst hmem_e1)
  · intro ℓ heq
    cases ℓ with
    | finite k =>
      rw [heq, mem_lineLagrangian] at hmem_e2
      have h0 : (m : ZMod (m ^ 2)) = k * 0 := hmem_e2.1
      rw [mul_zero] at h0; exact hm_ne h0
    | infty =>
      rw [heq, mem_lineLagrangian] at hmem_e1
      exact hm_ne hmem_e1.1
  · intro a heq
    exact hnot_trans (heq ▸ twistGraph_transverse a)

/-! ### 4. General symmetry and subgroup helpers -/

/-- Partial electric–magnetic swap on the first component: `((e₁, e₂), (m₁, m₂)) ↦ ((m₁, e₂), (e₁, m₂))`. -/
def partialSwap1 (N : ℕ) : Charge N ≃+ Charge N :=
  ⟨⟨fun x => ((x.2.1, x.1.2), (x.1.1, x.2.2)), fun x => ((x.2.1, x.1.2), (x.1.1, x.2.2)),
    fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

/-- Partial electric–magnetic swap on the second component: `((e₁, e₂), (m₁, m₂)) ↦ ((e₁, m₂), (m₁, e₂))`. -/
def partialSwap2 (N : ℕ) : Charge N ≃+ Charge N :=
  ⟨⟨fun x => ((x.1.1, x.2.2), (x.2.1, x.1.2)), fun x => ((x.1.1, x.2.2), (x.2.1, x.1.2)),
    fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

theorem partialSwap1_spin {N : ℕ} (x : Charge N) : spinExponent (partialSwap1 N x) = spinExponent x := by
  change x.2.1 * x.1.1 + x.1.2 * x.2.2 = x.1.1 * x.2.1 + x.1.2 * x.2.2; ring

theorem partialSwap2_spin {N : ℕ} (x : Charge N) : spinExponent (partialSwap2 N x) = spinExponent x := by
  change x.1.1 * x.2.1 + x.2.2 * x.1.2 = x.1.1 * x.2.1 + x.1.2 * x.2.2; ring

theorem isLagrangian_map_equiv {N : ℕ} (e : Charge N ≃+ Charge N)
    (hsp : ∀ x, spinExponent (e x) = spinExponent x) {L : AddSubgroup (Charge N)}
    (hL : IsLagrangian N L) : IsLagrangian N (L.map e.toAddMonoidHom) :=
  ⟨fun _ ⟨x, hx, h⟩ => by rw [← h, AddEquiv.coe_toAddMonoidHom, hsp]; exact hL.1 x hx,
   by rw [← hL.2]; exact Nat.card_congr
        (AddSubgroup.equivMapOfInjective L e.toAddMonoidHom e.injective).symm.toEquiv⟩

theorem map_involutive_eq {N : ℕ} (e : Charge N ≃+ Charge N) (hinv : ∀ x, e (e x) = x)
    (L : AddSubgroup (Charge N)) : (L.map e.toAddMonoidHom).map e.toAddMonoidHom = L := by
  ext x; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ => by simpa [← h, hinv] using hz,
    fun hx => ⟨e x, ⟨x, hx, rfl⟩, hinv x⟩⟩

theorem addSubgroup_map_injective {N : ℕ} (e : Charge N ≃+ Charge N)
    (hinv : ∀ x, e (e x) = x) {A B : AddSubgroup (Charge N)}
    (h : A.map e.toAddMonoidHom = B.map e.toAddMonoidHom) : A = B := by
  have h2 := congrArg (fun S : AddSubgroup (Charge N) => S.map e.toAddMonoidHom) h
  rwa [map_involutive_eq e hinv, map_involutive_eq e hinv] at h2

theorem addSubgroup_eq_of_le_of_card_eq {α : Type*} [AddGroup α] [Finite α]
    {A B : AddSubgroup α} (hAB : A ≤ B) (hcard : Nat.card A = Nat.card B) : A = B := by
  have : Fintype A := Fintype.ofFinite A; have : Fintype B := Fintype.ofFinite B
  let f : A → B := fun x => ⟨x.1, hAB x.2⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h => Subtype.ext (congrArg (Subtype.val : B → α) h),
      by simpa [Nat.card_eq_fintype_card] using hcard⟩
  refine le_antisymm hAB fun x hx => ?_
  obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 ⟨x, hx⟩
  have hxy : y = x := congrArg (Subtype.val : B → α) hyx
  rwa [← hxy]

theorem nat_card_range_mul_ker {α β : Type*} [AddGroup α] [AddGroup β] (f : α →+ β) :
    Nat.card f.range * Nat.card f.ker = Nat.card α := by
  have h := AddSubgroup.card_mul_index f.ker
  rw [AddSubgroup.index_eq_card,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm] at h
  exact h

theorem braiding_add_right {N : ℕ} (w x y : Charge N) :
    braidingExponent w (x + y) = braidingExponent w x + braidingExponent w y := by
  simp only [braidingExponent, pairing, Prod.fst_add, Prod.snd_add]; ring

theorem braiding_neg_right {N : ℕ} (w x : Charge N) : braidingExponent w (-x) = -braidingExponent w x := by
  simp only [braidingExponent, pairing, Prod.fst_neg, Prod.snd_neg]; ring

theorem braiding_self {N : ℕ} (w : Charge N) : braidingExponent w w = 2 * spinExponent w := by
  simp only [braidingExponent, spinExponent, pairing]; ring

theorem braiding_comm {N : ℕ} (x y : Charge N) : braidingExponent x y = braidingExponent y x := by
  simp only [braidingExponent, pairing]; ring

end EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTComposite
