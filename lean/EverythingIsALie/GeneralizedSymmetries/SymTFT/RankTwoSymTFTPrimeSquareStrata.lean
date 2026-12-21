/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SymTFT.RankTwoSymTFTComposite

/-!
# Modulo-`p` reduction, rank trichotomy, and rank-1 Segre lifts for `ℤ_{p²} × ℤ_{p²}` SymTFT

Develops the modulo-`p` reduction machinery and the rank-0 and rank-1 strata of bosonic
Lagrangian subgroups of `Charge (p ^ 2)` for every prime `p`:

1. **Modulo-`p` reduction `redP p : Charge (p ^ 2) →+ Charge p`:** Proves
   `(redP p).ker = squareSublattice p` (`p • Charge (p ^ 2)`) and proves the bosonic
   cardinality trichotomy `Nat.card B ∈ {1, p, p ^ 2}` for every bosonic subgroup `B ≤ Charge p`.
2. **Segre quadric and isotropic projective lines `IsoProjLine p`:** Constructs an explicit
   bijection `segreEquiv : ProjLine p × ProjLine p ≃ IsoProjLine p` via
   `((a * c, b * c), (b * d, -a * d))`, proving `Nat.card (IsoProjLine p) = (p + 1) ^ 2`.
3. **Unique rank-1 mixed lifts `mixedLagP`:** Constructs, for every `ℓ : IsoProjLine p`, the
   unique bosonic Lagrangian subgroup `mixedLagP ℓ ≤ Charge (p ^ 2)` satisfying
   `(mixedLagP ℓ).map (redP p) = ℓ.1`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTPrimeSquare

open EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFT
open EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTComposite

/-! ### 1. Modulo-`p` reduction and bosonic cardinality trichotomy on `Charge p` -/

/-- Ring homomorphism reducing `ZMod (p ^ 2)` modulo `p`. -/
def castP (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

theorem castP_val {p : ℕ} [NeZero p] (a : ZMod (p ^ 2)) : castP p a = (a.val : ZMod p) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact map_natCast (castP p) a.val

theorem castP_valLift {p : ℕ} [NeZero p] (a : ZMod p) : castP p (a.val : ZMod (p ^ 2)) = a := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem castP_eq_zero_iff {p : ℕ} [NeZero p] (a : ZMod (p ^ 2)) :
    castP p a = 0 ↔ ∃ b : ZMod (p ^ 2), p • b = a := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  constructor
  · intro h
    rw [castP_val, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨q, hq⟩ := h
    exact ⟨(q : ZMod (p ^ 2)), by rw [nsmul_eq_mul, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]⟩
  · rintro ⟨b, rfl⟩
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem p_mul_eq_zero_iff_castP {p : ℕ} [NeZero p] (a : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * a = 0 ↔ castP p a = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have h1 : (p : ZMod (p ^ 2)) * a = ((p * a.val : ℕ) : ZMod (p ^ 2)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  have hsq : ∀ m : ℕ, p ^ 2 ∣ p * m ↔ p ∣ m := fun m => by
    rw [sq]; exact Nat.mul_dvd_mul_iff_left hp
  rw [h1, ZMod.natCast_eq_zero_iff, hsq a.val, castP_val, ZMod.natCast_eq_zero_iff]

theorem mulEmbedZMod_inj {p : ℕ} [NeZero p] : Function.Injective (mulEmbedZMod p) := by
  intro a b hab
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have ha : p * a.val < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left a.val_lt hp
  have hb : p * b.val < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left b.val_lt hp
  have hval := congrArg ZMod.val hab
  simp only [mulEmbedZMod, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hp hval)

theorem castP_mulEmbedZMod (p : ℕ) (b : ZMod p) : castP p (mulEmbedZMod p b) = 0 := by
  simp [mulEmbedZMod, map_natCast]

theorem exists_mulEmbedZMod_of_castP_zero {p : ℕ} [NeZero p] {a : ZMod (p ^ 2)}
    (h : castP p a = 0) : ∃ b : ZMod p, mulEmbedZMod p b = a := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  rw [castP_val, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨q, hq⟩ := h
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hq_lt : q < p :=
    (Nat.mul_lt_mul_left hp).mp (by rw [← hq, ← sq]; exact a.val_lt)
  refine ⟨(q : ZMod p), ?_⟩
  simp only [mulEmbedZMod, ZMod.val_natCast_of_lt hq_lt, ← hq, ZMod.natCast_zmod_val]

/-- Coordinatewise reduction modulo `p` from `Charge (p ^ 2)` to `Charge p`. -/
def redP (p : ℕ) : Charge (p ^ 2) →+ Charge p :=
  ⟨⟨fun x => ((castP p x.1.1, castP p x.1.2), (castP p x.2.1, castP p x.2.2)), by simp⟩,
    fun x y => by ext <;> simp [map_add]⟩

theorem redP_spinExponent (p : ℕ) (x : Charge (p ^ 2)) :
    spinExponent (redP p x) = castP p (spinExponent x) := by
  simp [redP, spinExponent, pairing, map_add, map_mul]

theorem redP_braidingExponent (p : ℕ) (x y : Charge (p ^ 2)) :
    braidingExponent (redP p x) (redP p y) = castP p (braidingExponent x y) := by
  simp [redP, braidingExponent, pairing, map_add, map_mul]

theorem redP_eq_zero_iff {p : ℕ} [NeZero p] (x : Charge (p ^ 2)) :
    redP p x = 0 ↔ x ∈ squareSublattice p := by
  rcases x with ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  change ((castP p e₁, castP p e₂), (castP p m₁, castP p m₂)) = 0 ↔ _
  simp only [Prod.mk_eq_zero, castP_eq_zero_iff]
  exact ⟨fun ⟨⟨⟨u₁, h₁⟩, ⟨u₂, h₂⟩⟩, ⟨⟨v₁, h₃⟩, ⟨v₂, h₄⟩⟩⟩ =>
      ⟨((u₁, u₂), (v₁, v₂)), Prod.ext (Prod.ext h₁ h₂) (Prod.ext h₃ h₄)⟩,
    fun ⟨⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩, h⟩ =>
      ⟨⟨⟨u₁, congrArg (fun z : Charge (p ^ 2) => z.1.1) h⟩,
        ⟨u₂, congrArg (fun z : Charge (p ^ 2) => z.1.2) h⟩⟩,
       ⟨⟨v₁, congrArg (fun z : Charge (p ^ 2) => z.2.1) h⟩,
        ⟨v₂, congrArg (fun z : Charge (p ^ 2) => z.2.2) h⟩⟩⟩⟩

theorem redP_ker_eq_squareSublattice (p : ℕ) [NeZero p] : (redP p).ker = squareSublattice p := by
  ext x; exact redP_eq_zero_iff x

theorem redP_map_comm {p : ℕ} (e2 : Charge (p ^ 2) ≃+ Charge (p ^ 2))
    (e1 : Charge p ≃+ Charge p) (hc : ∀ x, redP p (e2 x) = e1 (redP p x))
    (L : AddSubgroup (Charge (p ^ 2))) :
    (L.map e2.toAddMonoidHom).map (redP p) = (L.map (redP p)).map e1.toAddMonoidHom := by
  ext y; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨redP p x, ⟨x, hx, rfl⟩, (hc x).symm⟩,
    by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨e2 x, ⟨x, hx, rfl⟩, hc x⟩⟩

/-- Scalar multiplication by `ZMod N` on `Charge N`. -/
def scaleCharge {N : ℕ} (c : ZMod N) (x : Charge N) : Charge N :=
  ((c * x.1.1, c * x.1.2), (c * x.2.1, c * x.2.2))

private theorem nsmul_eq_scaleCharge {N : ℕ} [NeZero N] (c : ZMod N) (x : Charge N) :
    c.val • x = scaleCharge c x := by
  ext <;> simp [scaleCharge, nsmul_eq_mul]

private theorem scaleCharge_mem {N : ℕ} [NeZero N] (H : AddSubgroup (Charge N))
    (c : ZMod N) {x : Charge N} (hx : x ∈ H) : scaleCharge c x ∈ H := by
  rw [← nsmul_eq_scaleCharge]; exact H.nsmul_mem hx c.val

private theorem braiding_nsmul_right {N : ℕ} (w x : Charge N) (n : ℕ) :
    braidingExponent w (n • x) = (n : ZMod N) * braidingExponent w x := by
  rcases x with ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  simp only [braidingExponent, pairing, Prod.smul_mk, nsmul_eq_mul]; ring

private theorem spinExponent_nsmul {N : ℕ} (x : Charge N) (n : ℕ) :
    spinExponent (n • x) = (n : ZMod N) * (n : ZMod N) * spinExponent x := by
  rcases x with ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  simp only [spinExponent, pairing, Prod.smul_mk, nsmul_eq_mul]; ring

private def braidHomP {p : ℕ} (v : Charge p) : Charge p →+ ZMod p :=
  ⟨⟨fun z => braidingExponent v z, by simp [braidingExponent, pairing]⟩, braiding_add_right v⟩

private theorem braidHomP_ker_card {p : ℕ} [Fact p.Prime] {v : Charge p} (hv : v ≠ 0) :
    Nat.card (braidHomP v).ker = p ^ 3 := by
  have hex : ∃ z : Charge p, braidingExponent v z = 1 := by
    rcases v with ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
    by_cases h1 : e₁ ≠ 0
    · exact ⟨((0, 0), (e₁⁻¹, 0)), by simp [braidingExponent, pairing, mul_inv_cancel₀ h1]⟩
    · by_cases h2 : e₂ ≠ 0
      · exact ⟨((0, 0), (0, e₂⁻¹)), by simp [braidingExponent, pairing, mul_inv_cancel₀ h2]⟩
      · by_cases h3 : m₁ ≠ 0
        · exact ⟨((m₁⁻¹, 0), (0, 0)), by simp [braidingExponent, pairing, inv_mul_cancel₀ h3]⟩
        · have h4 : m₂ ≠ 0 := fun h4 => by
            push Not at h1 h2 h3; exact hv (Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4))
          exact ⟨((0, m₂⁻¹), (0, 0)), by simp [braidingExponent, pairing, inv_mul_cancel₀ h4]⟩
  obtain ⟨z₀, hz₀⟩ := hex
  have htop : (braidHomP v).range = ⊤ := eq_top_iff.mpr fun c _ =>
    ⟨c.val • z₀, by
      change braidingExponent v (c.val • z₀) = c
      rw [braiding_nsmul_right, hz₀, mul_one, ZMod.natCast_zmod_val]⟩
  have hrange : Nat.card (braidHomP v).range = p := by rw [htop]; simp
  have hs := nat_card_range_mul_ker (braidHomP v)
  rw [hrange, card_charge] at hs
  exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (by rw [hs]; ring)

private theorem exists_nonbosonic_in_braidKer {p : ℕ} [Fact p.Prime] {v : Charge p} (hv : v ≠ 0) :
    ∃ y : Charge p, braidingExponent v y = 0 ∧ spinExponent y ≠ 0 := by
  rcases v with ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  by_cases h1 : e₁ ≠ 0
  · refine ⟨((0, 1), (-e₁⁻¹ * (e₂ + m₂), 1)), ?_, by simp [spinExponent, pairing]⟩
    simp only [braidingExponent, pairing]
    calc _ = -(e₁ * e₁⁻¹) * (e₂ + m₂) + (e₂ + m₂) := by ring
      _ = 0 := by rw [mul_inv_cancel₀ h1]; ring
  · by_cases h2 : e₂ ≠ 0
    · refine ⟨((1, 0), (1, -e₂⁻¹ * (e₁ + m₁))), ?_, by simp [spinExponent, pairing]⟩
      simp only [braidingExponent, pairing]
      calc _ = -(e₂ * e₂⁻¹) * (e₁ + m₁) + (e₁ + m₁) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ h2]; ring
    · by_cases h3 : m₁ ≠ 0
      · refine ⟨((-m₁⁻¹ * (e₂ + m₂), 1), (0, 1)), ?_, by simp [spinExponent, pairing]⟩
        simp only [braidingExponent, pairing]
        calc _ = -(m₁⁻¹ * m₁) * (e₂ + m₂) + (e₂ + m₂) := by ring
          _ = 0 := by rw [inv_mul_cancel₀ h3]; ring
      · have h4 : m₂ ≠ 0 := fun h4 => by
          push Not at h1 h2 h3; exact hv (Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4))
        refine ⟨((1, -m₂⁻¹ * (e₁ + m₁)), (1, 0)), ?_, by simp [spinExponent, pairing]⟩
        simp only [braidingExponent, pairing]
        calc _ = -(m₂⁻¹ * m₂) * (e₁ + m₁) + (e₁ + m₁) := by ring
          _ = 0 := by rw [inv_mul_cancel₀ h4]; ring

/-- Every bosonic subgroup of `Charge p` for prime `p` has cardinality `1`, `p`, or `p ^ 2`. -/
theorem bosonic_chargeP_card_cases {p : ℕ} [Fact p.Prime] {B : AddSubgroup (Charge p)}
    (hB : Bosonic B) : Nat.card B = 1 ∨ Nat.card B = p ∨ Nat.card B = p ^ 2 := by
  have hp : p.Prime := Fact.out
  have hdvd : Nat.card B ∣ p ^ 4 := by rw [← card_charge p]; exact nat_card_subgroup_dvd B
  obtain ⟨k, hk4, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk2 : k ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hne : ∃ v ∈ B, v ≠ 0 := by
      by_contra hall; push Not at hall
      have hbot : B = ⊥ := eq_bot_iff.mpr fun y hy => hall y hy
      have h1 : Nat.card B = 1 := by rw [hbot]; exact Nat.card_unique
      rw [h1] at hk
      have : p ≤ p ^ k := by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ k by omega)
      have := hp.two_le; omega
    obtain ⟨v, hvB, hv0⟩ := hne
    have hle : B ≤ (braidHomP v).ker := fun y hy => hB.braidingExponent_zero hvB hy
    have hker := braidHomP_ker_card hv0
    have hcard_le : Nat.card B ≤ p ^ 3 := by
      have : Fintype B := Fintype.ofFinite B
      have : Fintype (braidHomP v).ker := Fintype.ofFinite _
      rw [← hker, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective (fun x : B => (⟨x.1, hle x.2⟩ : (braidHomP v).ker))
        fun _ _ h => Subtype.ext (congrArg (Subtype.val : (braidHomP v).ker → Charge p) h)
    have hk3 : k = 3 := by
      by_contra hne3
      have hk4' : k = 4 := by omega
      rw [hk4'] at hk; rw [hk] at hcard_le
      have : p ^ 3 < p ^ 4 := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    have hEq := addSubgroup_eq_of_le_of_card_eq hle (hk.trans (by rw [hk3, hker]))
    obtain ⟨y, hyker, hysp⟩ := exists_nonbosonic_in_braidKer hv0
    exact hysp (hB y (hEq ▸ hyker))
  interval_cases k
  · exact Or.inl (by simpa using hk)
  · exact Or.inr (Or.inl (by simpa using hk))
  · exact Or.inr (Or.inr hk)

/-- Modulo-`p` reduction of any bosonic subgroup of `Charge (p ^ 2)` is bosonic and has
cardinality `1`, `p`, or `p ^ 2`. -/
theorem redP_map_bosonic_and_card_cases {p : ℕ} [Fact p.Prime] {L : AddSubgroup (Charge (p ^ 2))}
    (hL : Bosonic L) :
    Bosonic (L.map (redP p)) ∧
      (Nat.card (L.map (redP p)) = 1 ∨ Nat.card (L.map (redP p)) = p ∨
        Nat.card (L.map (redP p)) = p ^ 2) := by
  have hbos : Bosonic (L.map (redP p)) := fun _ ⟨x, hx, h⟩ => by
    rw [← h, redP_spinExponent, hL x hx, map_zero]
  exact ⟨hbos, bosonic_chargeP_card_cases hbos⟩

/-! ### 2. Rank-1 isotropic projective lines via the Segre quadric and unique mixed lifts -/

/-- The type of isotropic projective lines (bosonic subgroups of order `p`) in `Charge p`. -/
abbrev IsoProjLine (p : ℕ) := {S : AddSubgroup (Charge p) // Bosonic S ∧ Nat.card S = p}

/-- Canonical nonzero isotropic generator of the Segre quadric `e₁ m₁ + e₂ m₂ = 0` over `ZMod N`. -/
def segreVec {N : ℕ} (q : ProjLine N × ProjLine N) : Charge N :=
  let u := lineDir q.1; let v := lineDir q.2
  ((u.1 * v.1, u.2 * v.1), (u.2 * v.2, -(u.1 * v.2)))

theorem segreVec_spinExponent {N : ℕ} (q : ProjLine N × ProjLine N) :
    spinExponent (segreVec q) = 0 := by
  simp only [segreVec, spinExponent, pairing]; ring

theorem segreVec_ne_zero {N : ℕ} [Nontrivial (ZMod N)] (q : ProjLine N × ProjLine N) :
    segreVec q ≠ 0 := by
  rcases q with ⟨ℓ₁, ℓ₂⟩
  cases ℓ₁ <;> cases ℓ₂ <;> intro h
  · exact (one_ne_zero : (1 : ZMod N) ≠ 0)
      (by simpa [segreVec, lineDir] using congrArg (fun z : Charge N => z.1.1) h)
  · exact neg_ne_zero.mpr (one_ne_zero : (1 : ZMod N) ≠ 0)
      (by simpa [segreVec, lineDir] using congrArg (fun z : Charge N => z.2.2) h)
  · exact (one_ne_zero : (1 : ZMod N) ≠ 0)
      (by simpa [segreVec, lineDir] using congrArg (fun z : Charge N => z.1.2) h)
  · exact (one_ne_zero : (1 : ZMod N) ≠ 0)
      (by simpa [segreVec, lineDir] using congrArg (fun z : Charge N => z.2.1) h)

/-- The 1-dimensional isotropic subgroup of `Charge p` spanned by `segreVec q`. -/
def segreLine {p : ℕ} (q : ProjLine p × ProjLine p) : AddSubgroup (Charge p) where
  carrier := {x | ∃ c : ZMod p, x = scaleCharge c (segreVec q)}
  zero_mem' := ⟨0, by ext <;> simp [scaleCharge]⟩
  add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ + c₂, by rw [h₁, h₂]; ext <;> simp [scaleCharge, add_mul]⟩
  neg_mem' := fun ⟨c, hc⟩ => ⟨-c, by rw [hc]; ext <;> simp [scaleCharge]⟩

theorem segreVec_mem_segreLine {p : ℕ} (q : ProjLine p × ProjLine p) :
    segreVec q ∈ segreLine q := ⟨1, by ext <;> simp [scaleCharge]⟩

theorem segreLine_bosonic {p : ℕ} (q : ProjLine p × ProjLine p) : Bosonic (segreLine q) := by
  rintro _ ⟨c, rfl⟩
  have hsp : spinExponent (scaleCharge c (segreVec q)) = c * c * spinExponent (segreVec q) := by
    simp only [scaleCharge, spinExponent, pairing]; ring
  rw [hsp, segreVec_spinExponent, mul_zero]

theorem segreLine_card {p : ℕ} [Fact p.Prime] (q : ProjLine p × ProjLine p) :
    Nat.card (segreLine q) = p := by
  let e : ZMod p ≃ segreLine q := Equiv.ofBijective
    (fun c => ⟨scaleCharge c (segreVec q), c, rfl⟩)
    ⟨fun c₁ c₂ h => by
      have hv : scaleCharge c₁ (segreVec q) = scaleCharge c₂ (segreVec q) := congrArg Subtype.val h
      have hsub : scaleCharge (c₁ - c₂) (segreVec q) = 0 := by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
          simp only [scaleCharge, sub_mul, Prod.fst_zero, Prod.snd_zero, sub_eq_zero]
        · exact congrArg (fun z : Charge p => z.1.1) hv
        · exact congrArg (fun z : Charge p => z.1.2) hv
        · exact congrArg (fun z : Charge p => z.2.1) hv
        · exact congrArg (fun z : Charge p => z.2.2) hv
      by_contra hne
      have h0 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
      apply segreVec_ne_zero q
      ext
      · exact (mul_eq_zero.mp (congrArg (fun z : Charge p => z.1.1) hsub)).resolve_left h0
      · exact (mul_eq_zero.mp (congrArg (fun z : Charge p => z.1.2) hsub)).resolve_left h0
      · exact (mul_eq_zero.mp (congrArg (fun z : Charge p => z.2.1) hsub)).resolve_left h0
      · exact (mul_eq_zero.mp (congrArg (fun z : Charge p => z.2.2) hsub)).resolve_left h0,
     fun ⟨_, c, hc⟩ => ⟨c, Subtype.ext hc.symm⟩⟩
  rw [← Nat.card_congr e, Nat.card_zmod]

theorem exists_segreVec_of_iso_ne_zero {p : ℕ} [Fact p.Prime] {v : Charge p} (hv : v ≠ 0)
    (hsp : spinExponent v = 0) :
    ∃ (q : ProjLine p × ProjLine p) (c : ZMod p), c ≠ 0 ∧ v = scaleCharge c (segreVec q) := by
  rcases v with ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  change e₁ * m₁ + e₂ * m₂ = 0 at hsp
  by_cases h1 : e₁ ≠ 0
  · let k₁ := e₂ * e₁⁻¹; let k₂ := -m₂ * e₁⁻¹
    refine ⟨(.finite k₁, .finite k₂), e₁, h1, Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)⟩
    · simp [scaleCharge, segreVec, lineDir]
    · simp only [scaleCharge, segreVec, lineDir, mul_one, k₁]
      rw [mul_comm e₂ e₁⁻¹, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
    · simp only [scaleCharge, segreVec, lineDir, k₁, k₂]
      have hm1 : e₁ * m₁ = -(e₂ * m₂) := eq_neg_of_add_eq_zero_left hsp
      have hgoal : e₁ * (e₂ * e₁⁻¹ * (-m₂ * e₁⁻¹)) = e₁⁻¹ * (-(e₂ * m₂)) := by
        rw [show e₁ * (e₂ * e₁⁻¹ * (-m₂ * e₁⁻¹)) = (e₁ * e₁⁻¹) * (e₁⁻¹ * -(e₂ * m₂)) by ring,
          mul_inv_cancel₀ h1, one_mul]
      rw [hgoal, ← hm1, ← mul_assoc, inv_mul_cancel₀ h1, one_mul]
    · simp only [scaleCharge, segreVec, lineDir, one_mul, k₂]
      rw [show e₁ * -(-m₂ * e₁⁻¹) = (e₁ * e₁⁻¹) * m₂ by ring, mul_inv_cancel₀ h1, one_mul]
  · push Not at h1; subst h1
    by_cases h2 : e₂ ≠ 0
    · have hm2 : m₂ = 0 := (mul_eq_zero.mp (by simpa using hsp)).resolve_left h2
      subst hm2
      refine ⟨(.infty, .finite (m₁ * e₂⁻¹)), e₂, h2, Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)⟩
      · simp [scaleCharge, segreVec, lineDir]
      · simp [scaleCharge, segreVec, lineDir]
      · simp only [scaleCharge, segreVec, lineDir, one_mul]
        rw [mul_comm m₁ e₂⁻¹, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
      · simp [scaleCharge, segreVec, lineDir]
    · push Not at h2; subst h2
      by_cases h4 : m₂ ≠ 0
      · refine ⟨(.finite (-m₁ * m₂⁻¹), .infty), -m₂, neg_ne_zero.mpr h4,
          Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)⟩
        · simp [scaleCharge, segreVec, lineDir]
        · simp [scaleCharge, segreVec, lineDir]
        · simp only [scaleCharge, segreVec, lineDir, mul_one]
          rw [show -m₂ * (-m₁ * m₂⁻¹) = (m₂ * m₂⁻¹) * m₁ by ring, mul_inv_cancel₀ h4, one_mul]
        · simp [scaleCharge, segreVec, lineDir]
      · push Not at h4; subst h4
        have h3 : m₁ ≠ 0 := fun h3 => hv (by subst h3; rfl)
        exact ⟨(.infty, .infty), m₁, h3, by ext <;> simp [scaleCharge, segreVec, lineDir]⟩

theorem segreLine_injective {p : ℕ} [Fact p.Prime] :
    Function.Injective (segreLine (p := p)) := by
  intro q₁ q₂ h
  obtain ⟨c, hc⟩ : segreVec q₁ ∈ segreLine q₂ := h ▸ segreVec_mem_segreLine q₁
  have hc0 : c ≠ 0 := fun h0 => segreVec_ne_zero q₁ (by rw [hc, h0]; ext <;> simp [scaleCharge])
  have h1 := congrArg (fun z : Charge p => z.1.1) hc
  have h2 := congrArg (fun z : Charge p => z.1.2) hc
  have h3 := congrArg (fun z : Charge p => z.2.1) hc
  have h4 := congrArg (fun z : Charge p => z.2.2) hc
  rcases q₁ with ⟨a₁, b₁⟩; rcases q₂ with ⟨a₂, b₂⟩
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    simp only [segreVec, lineDir, scaleCharge, mul_one, one_mul, mul_zero, zero_mul, neg_zero]
      at h1 h2 h3 h4 <;>
    first
    | exact absurd h1 one_ne_zero | exact absurd h2 one_ne_zero
    | exact absurd h4 (neg_ne_zero.mpr one_ne_zero)
    | exact absurd h1.symm hc0 | exact absurd h2.symm hc0
    | exact absurd h4.symm (mul_ne_zero hc0 (neg_ne_zero.mpr one_ne_zero))
    | rfl | skip
  · have hc1 : c = 1 := h1.symm; subst hc1; rw [one_mul] at h2 h4
    exact Prod.ext (congrArg ProjLine.finite h2) (congrArg ProjLine.finite (neg_inj.mp h4))
  · have hc1 : c = 1 := neg_inj.mp (by simpa using h4.symm); subst hc1
    rw [one_mul] at h3; exact Prod.ext (congrArg ProjLine.finite h3) rfl
  · have hc1 : c = 1 := h2.symm; subst hc1
    rw [one_mul] at h3; exact Prod.ext rfl (congrArg ProjLine.finite h3)

/-- Explicit Segre bijection `ProjLine p × ProjLine p ≃ IsoProjLine p`. -/
noncomputable def segreEquiv {p : ℕ} [Fact p.Prime] :
    ProjLine p × ProjLine p ≃ IsoProjLine p :=
  Equiv.ofBijective
    (fun q => ⟨segreLine q, segreLine_bosonic q, segreLine_card q⟩)
    ⟨fun _ _ h => segreLine_injective (congrArg Subtype.val h),
     fun ⟨S, hbos, hcard⟩ => by
      have hp : p.Prime := Fact.out
      have hne : ∃ v ∈ S, v ≠ 0 := by
        by_contra hall; push Not at hall
        have hbot : S = ⊥ := eq_bot_iff.mpr fun y hy => hall y hy
        have h1 : Nat.card S = 1 := by rw [hbot]; exact Nat.card_unique
        have := hp.two_le; omega
      obtain ⟨v, hvS, hv0⟩ := hne
      obtain ⟨q, c, hc0, rfl⟩ := exists_segreVec_of_iso_ne_zero hv0 (hbos v hvS)
      have hv_mem : segreVec q ∈ S := by
        have hs := scaleCharge_mem S c⁻¹ hvS
        have heq : scaleCharge c⁻¹ (scaleCharge c (segreVec q)) = segreVec q := by
          ext <;> simp [scaleCharge, ← mul_assoc, inv_mul_cancel₀ hc0]
        rwa [heq] at hs
      have hle : segreLine q ≤ S := fun _ ⟨d, hd⟩ => hd ▸ scaleCharge_mem S d hv_mem
      exact ⟨q, Subtype.ext (addSubgroup_eq_of_le_of_card_eq hle
        ((segreLine_card q).trans hcard.symm))⟩⟩

/-- Exact count of isotropic projective lines in `Charge p`: `(p + 1) ^ 2`. -/
theorem isoProjLine_card {p : ℕ} [Fact p.Prime] :
    Nat.card (IsoProjLine p) = (p + 1) ^ 2 := by
  have : Finite (ProjLine p) := Finite.of_equiv _ (projLineEquiv p).symm
  rw [← Nat.card_congr (segreEquiv (p := p)), Nat.card_prod, projLine_card, sq]

private def liftProjLine {p : ℕ} : ProjLine p → ProjLine (p ^ 2)
  | .finite k => .finite (k.val : ZMod (p ^ 2))
  | .infty => .infty

/-- Canonical bosonic lift of `segreVec q` from `Charge p` to `Charge (p ^ 2)`. -/
def liftSegreVec {p : ℕ} (q : ProjLine p × ProjLine p) : Charge (p ^ 2) :=
  segreVec (liftProjLine q.1, liftProjLine q.2)

private theorem redP_liftSegreVec {p : ℕ} [NeZero p] (q : ProjLine p × ProjLine p) :
    redP p (liftSegreVec q) = segreVec q := by
  rcases q with ⟨a, b⟩
  cases a <;> cases b <;>
    ext <;> simp [liftSegreVec, liftProjLine, segreVec, lineDir, redP, map_mul, map_neg]

private theorem spinExponent_liftSegreVec {p : ℕ} (q : ProjLine p × ProjLine p) :
    spinExponent (liftSegreVec q) = 0 := segreVec_spinExponent _

private def valLiftP {p : ℕ} (v : Charge p) : Charge (p ^ 2) :=
  (((v.1.1.val : ZMod (p ^ 2)), (v.1.2.val : ZMod (p ^ 2))),
   ((v.2.1.val : ZMod (p ^ 2)), (v.2.2.val : ZMod (p ^ 2))))

private theorem redP_valLiftP {p : ℕ} [NeZero p] (v : Charge p) : redP p (valLiftP v) = v := by
  rcases v with ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  exact Prod.ext (Prod.ext (castP_valLift e₁) (castP_valLift e₂))
    (Prod.ext (castP_valLift m₁) (castP_valLift m₂))

private theorem squareSublatticeEquiv_val {p : ℕ} [NeZero p] (z : Charge p) :
    (squareSublatticeEquiv p z).1 = p • valLiftP z := by
  ext <;> simp [squareSublatticeEquiv, mulEmbedCharge, mulEmbedZMod, valLiftP, nsmul_eq_mul]

private theorem braiding_p_smul {p : ℕ} [NeZero p] (w z : Charge (p ^ 2)) :
    braidingExponent w (p • z) = 0 ↔ braidingExponent (redP p w) (redP p z) = 0 := by
  rw [braiding_nsmul_right, redP_braidingExponent, p_mul_eq_zero_iff_castP]

/-- Mixed-rank bosonic Lagrangian subgroup of `Charge (p ^ 2)` attached to a Segre pair `q`. -/
def mixedLagSegre {p : ℕ} (q : ProjLine p × ProjLine p) : AddSubgroup (Charge (p ^ 2)) where
  carrier := {x | redP p x ∈ segreLine q ∧ braidingExponent (liftSegreVec q) x = 0}
  zero_mem' := ⟨by rw [map_zero]; exact (segreLine q).zero_mem, by simp [braidingExponent, pairing]⟩
  add_mem' := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ =>
    ⟨by rw [map_add]; exact (segreLine q).add_mem hx1 hy1,
     by rw [braiding_add_right, hx2, hy2, add_zero]⟩
  neg_mem' := fun ⟨hx1, hx2⟩ =>
    ⟨by rw [map_neg]; exact (segreLine q).neg_mem hx1,
     by rw [braiding_neg_right, hx2, neg_zero]⟩

/-- The unique mixed-rank bosonic Lagrangian subgroup of `Charge (p ^ 2)` lifting an isotropic
projective line `ℓ : IsoProjLine p`. -/
noncomputable def mixedLagP {p : ℕ} [Fact p.Prime] (ℓ : IsoProjLine p) :
    AddSubgroup (Charge (p ^ 2)) :=
  mixedLagSegre ((segreEquiv (p := p)).symm ℓ)

theorem liftSegreVec_mem_mixedLagSegre {p : ℕ} [NeZero p] (q : ProjLine p × ProjLine p) :
    liftSegreVec q ∈ mixedLagSegre q :=
  ⟨by rw [redP_liftSegreVec]; exact segreVec_mem_segreLine q,
   by rw [braiding_self, spinExponent_liftSegreVec q, mul_zero]⟩

theorem mixedLagSegre_bosonic {p : ℕ} [NeZero p] (q : ProjLine p × ProjLine p) :
    Bosonic (mixedLagSegre q) := fun x ⟨⟨c, hc⟩, hbr⟩ => by
  let w := liftSegreVec q; let d := x - c.val • w
  have hd_sq : d ∈ squareSublattice p :=
    (redP_eq_zero_iff d).mp (by rw [map_sub, map_nsmul, hc, redP_liftSegreVec, nsmul_eq_scaleCharge, sub_self])
  have hsp_cw : spinExponent (c.val • w) = 0 := by
    rw [spinExponent_nsmul, spinExponent_liftSegreVec q, mul_zero]
  have hbr_cw_d : braidingExponent (c.val • w) d = 0 := by
    rw [braiding_comm, braiding_nsmul_right, braiding_comm,
      show d = x + -(c.val • w) from sub_eq_add_neg x (c.val • w), braiding_add_right,
      braiding_neg_right, hbr, braiding_nsmul_right, braiding_self, spinExponent_liftSegreVec q,
      mul_zero, mul_zero, neg_zero, add_zero, mul_zero]
  rw [show x = c.val • w + d by dsimp [d]; abel, spinExponent_add, hsp_cw,
    squareSublattice_bosonic p d hd_sq, hbr_cw_d, add_zero, add_zero]

theorem redP_map_mixedLagSegre {p : ℕ} [NeZero p] (q : ProjLine p × ProjLine p) :
    (mixedLagSegre q).map (redP p) = segreLine q := by
  ext y; refine ⟨by rintro ⟨x, hx, rfl⟩; exact hx.1, ?_⟩
  rintro ⟨c, rfl⟩
  refine ⟨c.val • liftSegreVec q, (mixedLagSegre q).nsmul_mem (liftSegreVec_mem_mixedLagSegre q) _, ?_⟩
  rw [map_nsmul, redP_liftSegreVec, nsmul_eq_scaleCharge]

theorem mixedLagSegre_card {p : ℕ} [Fact p.Prime] (q : ProjLine p × ProjLine p) :
    Nat.card (mixedLagSegre q) = (p ^ 2) ^ 2 := by
  let φ : mixedLagSegre q →+ Charge p := (redP p).comp (mixedLagSegre q).subtype
  have hrange : φ.range = segreLine q := by
    rw [← redP_map_mixedLagSegre q]
    ext y; exact ⟨fun ⟨⟨x, hx⟩, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩
  let eqv : (braidHomP (segreVec q)).ker ≃ φ.ker :=
    { toFun := fun z =>
        let x := (squareSublatticeEquiv p z.1).1
        have hx_r : redP p x = 0 := (redP_eq_zero_iff x).mpr (squareSublatticeEquiv p z.1).2
        ⟨⟨x, hx_r.symm ▸ (segreLine q).zero_mem, by
          rw [show x = p • valLiftP z.1 from squareSublatticeEquiv_val z.1,
            braiding_p_smul, redP_liftSegreVec, redP_valLiftP]; exact z.2⟩, hx_r⟩
      invFun := fun x =>
        let z := (squareSublatticeEquiv p).symm ⟨x.1.1, (redP_eq_zero_iff x.1.1).mp x.2⟩
        ⟨z, by
          have hval : (squareSublatticeEquiv p z).1 = x.1.1 :=
            congrArg (Subtype.val : squareSublattice p → Charge (p ^ 2))
              ((squareSublatticeEquiv p).apply_symm_apply ⟨x.1.1, (redP_eq_zero_iff _).mp x.2⟩)
          have hbr := x.1.2.2
          rwa [← hval, squareSublatticeEquiv_val, braiding_p_smul, redP_liftSegreVec,
            redP_valLiftP] at hbr⟩
      left_inv := fun z => Subtype.ext ((squareSublatticeEquiv p).symm_apply_apply z.1)
      right_inv := fun x => Subtype.ext <| Subtype.ext <|
        congrArg (Subtype.val : squareSublattice p → Charge (p ^ 2))
          ((squareSublatticeEquiv p).apply_symm_apply ⟨x.1.1, (redP_eq_zero_iff _).mp x.2⟩) }
  rw [← nat_card_range_mul_ker φ, hrange, segreLine_card q, ← Nat.card_congr eqv,
    braidHomP_ker_card (segreVec_ne_zero q)]
  ring

theorem mixedLagSegre_isLagrangian {p : ℕ} [Fact p.Prime] (q : ProjLine p × ProjLine p) :
    IsLagrangian (p ^ 2) (mixedLagSegre q) := ⟨mixedLagSegre_bosonic q, mixedLagSegre_card q⟩

theorem mixedLagP_isLagrangian {p : ℕ} [Fact p.Prime] (ℓ : IsoProjLine p) :
    IsLagrangian (p ^ 2) (mixedLagP ℓ) := mixedLagSegre_isLagrangian _

theorem redP_map_mixedLagP {p : ℕ} [Fact p.Prime] (ℓ : IsoProjLine p) :
    (mixedLagP ℓ).map (redP p) = ℓ.1 := by
  rw [mixedLagP, redP_map_mixedLagSegre]
  exact congrArg Subtype.val ((segreEquiv (p := p)).apply_symm_apply ℓ)

theorem eq_mixedLagSegre_of_redP_eq_segreLine {p : ℕ} [Fact p.Prime]
    {L : AddSubgroup (Charge (p ^ 2))} (hL : IsLagrangian (p ^ 2) L)
    {q : ProjLine p × ProjLine p} (hred : L.map (redP p) = segreLine q) :
    L = mixedLagSegre q := by
  obtain ⟨w, hwL, hred_w⟩ : segreVec q ∈ L.map (redP p) := by rw [hred]; exact segreVec_mem_segreLine q
  let w₀ := liftSegreVec q
  have hdiff_sq : w - w₀ ∈ squareSublattice p :=
    (redP_eq_zero_iff _).mp (by rw [map_sub, hred_w, redP_liftSegreVec, sub_self])
  have hbr_dw : braidingExponent w₀ (w - w₀) = 0 := by
    have hsp := hL.1 w hwL
    rw [show w = w₀ + (w - w₀) by abel, spinExponent_add, spinExponent_liftSegreVec q,
      squareSublattice_bosonic p _ hdiff_sq, zero_add, zero_add] at hsp
    exact hsp
  have hbr_pp : ∀ z y : Charge (p ^ 2), braidingExponent (p • z) (p • y) = 0 := fun z y => by
    rw [braiding_nsmul_right, braiding_comm, braiding_nsmul_right, ← mul_assoc,
      ← Nat.cast_mul, ← sq, ZMod.natCast_self, zero_mul]
  have hle : L ≤ mixedLagSegre q := fun x hx => by
    have hrx : redP p x ∈ segreLine q := hred ▸ ⟨x, hx, rfl⟩
    refine ⟨hrx, ?_⟩
    obtain ⟨c, hc⟩ := hrx
    have hd_sq : x - c.val • w₀ ∈ squareSublattice p :=
      (redP_eq_zero_iff _).mp (by rw [map_sub, map_nsmul, hc, redP_liftSegreVec,
        nsmul_eq_scaleCharge, sub_self])
    obtain ⟨z, hz⟩ := hdiff_sq; obtain ⟨y, hy⟩ := hd_sq
    change p • z = w - w₀ at hz; change p • y = x - c.val • w₀ at hy
    have hbr_dx : braidingExponent (w - w₀) x = 0 := by
      rw [show x = c.val • w₀ + p • y by rw [hy]; abel, braiding_add_right,
        braiding_nsmul_right, braiding_comm _ w₀, hbr_dw, mul_zero, zero_add, ← hz, hbr_pp z y]
    change braidingExponent w₀ x = 0
    rw [show w₀ = w + -(w - w₀) by abel, braiding_comm, braiding_add_right, braiding_neg_right,
      braiding_comm x w, hL.1.braidingExponent_zero hwL hx, braiding_comm x _, hbr_dx,
      neg_zero, add_zero]
  exact addSubgroup_eq_of_le_of_card_eq hle (hL.2.trans (mixedLagSegre_card q).symm)

/-- Every isotropic projective line `ℓ : IsoProjLine p` lifts to a unique bosonic Lagrangian
subgroup of `Charge (p ^ 2)`, namely `mixedLagP ℓ`. -/
theorem existsUnique_mixedLagP {p : ℕ} [Fact p.Prime] (ℓ : IsoProjLine p) :
    ∃! L : AddSubgroup (Charge (p ^ 2)), IsLagrangian (p ^ 2) L ∧ L.map (redP p) = ℓ.1 := by
  refine ⟨mixedLagP ℓ, ⟨mixedLagP_isLagrangian ℓ, redP_map_mixedLagP ℓ⟩, ?_⟩
  rintro L ⟨hL, hred⟩
  have hseg : segreLine ((segreEquiv (p := p)).symm ℓ) = ℓ.1 :=
    congrArg Subtype.val ((segreEquiv (p := p)).apply_symm_apply ℓ)
  exact eq_mixedLagSegre_of_redP_eq_segreLine hL (hred.trans hseg.symm)

end EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTPrimeSquare
