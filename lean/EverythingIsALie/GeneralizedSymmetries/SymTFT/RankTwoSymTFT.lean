/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.GeneralizedTwoGroupAndNonInvertible

/-!
# Transverse bosonic charge subgroups for `ℤ_N × ℤ_N`

The electric and magnetic charges each have two components. A subgroup whose electric
projection is bijective assigns a unique magnetic charge to each electric charge.
The spin condition forces this assignment to be alternating, with a single coefficient
in `ℤ_N`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFT

/-- The group of electric charges, also used for magnetic charges in dual coordinates. -/
abbrev ChargeVector (N : ℕ) := ZMod N × ZMod N

/-- A line charge has an electric component and a magnetic component. -/
abbrev Charge (N : ℕ) := ChargeVector N × ChargeVector N

variable {N : ℕ}

/-- The evaluation pairing between electric and magnetic charges. -/
def pairing (e m : ChargeVector N) : ZMod N := e.1 * m.1 + e.2 * m.2

/-- The quadratic exponent of the topological spin. -/
def spinExponent (x : Charge N) : ZMod N := pairing x.1 x.2

/-- The symmetric bilinear exponent of the mutual braiding. -/
def braidingExponent (x y : Charge N) : ZMod N := pairing x.1 y.2 + pairing y.1 x.2

theorem spinExponent_add (x y : Charge N) :
    spinExponent (x + y) =
      spinExponent x + spinExponent y + braidingExponent x y := by
  simp only [spinExponent, braidingExponent, pairing, Prod.fst_add, Prod.snd_add]
  ring

/-- An alternating electric-to-magnetic assignment. -/
def magneticTwist (a : ZMod N) (e : ChargeVector N) : ChargeVector N :=
  (a * e.2, -a * e.1)

/-- The subgroup of charges with magnetic component given by the alternating assignment. -/
def twistGraph (a : ZMod N) : AddSubgroup (Charge N) where
  carrier := {x | x.2 = magneticTwist a x.1}
  zero_mem' := by
    change (0 : ChargeVector N) = magneticTwist a 0
    ext <;> simp [magneticTwist]
  add_mem' := by
    intro x y hx hy
    change x.2 = magneticTwist a x.1 at hx
    change y.2 = magneticTwist a y.1 at hy
    change x.2 + y.2 = magneticTwist a (x.1 + y.1)
    rw [hx, hy]
    ext <;> simp [magneticTwist, mul_add]
  neg_mem' := by
    intro x hx
    change x.2 = magneticTwist a x.1 at hx
    change -x.2 = magneticTwist a (-x.1)
    rw [hx]
    ext <;> simp [magneticTwist]

theorem mem_twistGraph (a : ZMod N) (x : Charge N) :
    x ∈ twistGraph a ↔ x.2 = magneticTwist a x.1 := Iff.rfl

/-- Being transverse to the magnetic subgroup means there is exactly one lift of each electric
charge into the subgroup. -/
def Transverse (L : AddSubgroup (Charge N)) : Prop :=
  Function.Bijective (fun x : L => x.1.1)

/-- The spin exponent vanishes on each charge in a bosonic subgroup. -/
def Bosonic (L : AddSubgroup (Charge N)) : Prop :=
  ∀ x ∈ L, spinExponent x = 0

/-- An alternating graph is parametrized by its electric component. -/
def graphElectricEquiv (a : ZMod N) : twistGraph a ≃ ChargeVector N where
  toFun x := x.1.1
  invFun e := ⟨(e, magneticTwist a e), rfl⟩
  left_inv x := Subtype.ext <| Prod.ext rfl ((mem_twistGraph a x.1).mp x.2).symm
  right_inv _ := rfl

theorem twistGraph_transverse (a : ZMod N) : Transverse (twistGraph a) :=
  (graphElectricEquiv a).bijective

theorem twistGraph_bosonic (a : ZMod N) : Bosonic (twistGraph a) := by
  rintro ⟨e, m⟩ hm
  change m = magneticTwist a e at hm
  subst m
  simp only [spinExponent, pairing, magneticTwist]
  ring

theorem twistGraph_card (a : ZMod N) : Nat.card (twistGraph a) = N ^ 2 := by
  rw [Nat.card_congr (graphElectricEquiv a)]
  simp [ChargeVector, Nat.card_prod, Nat.card_zmod, pow_two]

theorem Bosonic.braidingExponent_zero {L : AddSubgroup (Charge N)} (hL : Bosonic L)
    {x y : Charge N} (hx : x ∈ L) (hy : y ∈ L) : braidingExponent x y = 0 := by
  have h := spinExponent_add x y
  rw [hL _ (L.add_mem hx hy), hL x hx, hL y hy, zero_add, zero_add] at h
  exact h.symm

theorem Bosonic.spin_phase_one {L : AddSubgroup (Charge N)} (hL : Bosonic L)
    {x : Charge N} (hx : x ∈ L) : zmodPhase N (spinExponent x) = 1 := by
  simp [hL x hx, zmodPhase]

theorem Bosonic.braiding_phase_one {L : AddSubgroup (Charge N)} (hL : Bosonic L)
    {x y : Charge N} (hx : x ∈ L) (hy : y ∈ L) :
    zmodPhase N (braidingExponent x y) = 1 := by
  simp [hL.braidingExponent_zero hx hy, zmodPhase]

theorem twistGraph_injective : Function.Injective (twistGraph (N := N)) := by
  intro a b h
  have ha : (((0, 1), (a, 0)) : Charge N) ∈ twistGraph a := by
    simp [mem_twistGraph, magneticTwist]
  rw [h, mem_twistGraph] at ha
  simpa [magneticTwist] using congrArg Prod.fst ha

private theorem scale_mem [NeZero N] (L : AddSubgroup (Charge N))
    (c : ZMod N) (e m : ChargeVector N) (h : (e, m) ∈ L) :
    (((c * e.1, c * e.2), (c * m.1, c * m.2)) : Charge N) ∈ L := by
  have heq : c.val • ((e, m) : Charge N) =
      ((c * e.1, c * e.2), (c * m.1, c * m.2)) := by
    ext <;> simp [nsmul_eq_mul]
  rw [← heq]
  exact L.nsmul_mem h c.val

/-- A transverse bosonic subgroup is the graph of a unique alternating coefficient.
Cyclic order need not be prime. -/
theorem existsUnique_twistGraph [NeZero N] {L : AddSubgroup (Charge N)}
    (hproj : Transverse L) (hspin : Bosonic L) : ∃! a, L = twistGraph a := by
  obtain ⟨⟨⟨e₁, m₁⟩, hx⟩, he₁⟩ := hproj.2 (1, 0)
  obtain ⟨⟨⟨e₂, m₂⟩, hy⟩, he₂⟩ := hproj.2 (0, 1)
  change e₁ = (1, 0) at he₁
  change e₂ = (0, 1) at he₂
  subst e₁
  subst e₂
  have hx₀ : m₁.1 = 0 := by simpa [spinExponent, pairing] using hspin _ hx
  have hy₀ : m₂.2 = 0 := by simpa [spinExponent, pairing] using hspin _ hy
  have hxy : m₁.2 + m₂.1 = 0 := by
    simpa [spinExponent, pairing, hx₀, hy₀, add_comm] using hspin _ (L.add_mem hx hy)
  have hone : m₁.2 = -m₂.1 := by
    calc
      m₁.2 = (m₁.2 + m₂.1) - m₂.1 := by abel
      _ = -m₂.1 := by rw [hxy, zero_sub]
  have hgraph (u v : ZMod N) :
      (((u, v), magneticTwist m₂.1 (u, v)) : Charge N) ∈ L := by
    simpa [magneticTwist, hx₀, hy₀, hone, mul_comm] using
      L.add_mem (scale_mem L u _ _ hx) (scale_mem L v _ _ hy)
  have heq : L = twistGraph m₂.1 := by
    apply le_antisymm
    · rintro ⟨⟨u, v⟩, m⟩ hm
      have hsub : (⟨((u, v), m), hm⟩ : L) =
          ⟨((u, v), magneticTwist m₂.1 (u, v)), hgraph u v⟩ := hproj.1 rfl
      change m = magneticTwist m₂.1 (u, v)
      exact congrArg (fun x : L => x.1.2) hsub
    · rintro ⟨⟨u, v⟩, m⟩ hm
      change m = magneticTwist m₂.1 (u, v) at hm
      subst m
      exact hgraph u v
  refine ⟨m₂.1, heq, fun a ha => twistGraph_injective ?_⟩
  exact ha.symm.trans heq

/-- The transverse bosonic subgroups over any positive cyclic order are indexed by one charge. -/
noncomputable def transverseBosonicEquiv [NeZero N] :
    ZMod N ≃ {L : AddSubgroup (Charge N) // Transverse L ∧ Bosonic L} :=
  Equiv.ofBijective (fun a => ⟨twistGraph a, twistGraph_transverse a, twistGraph_bosonic a⟩)
    ⟨fun _ _ h => twistGraph_injective (congrArg Subtype.val h),
      fun ⟨L, hproj, hspin⟩ => by
        obtain ⟨a, ha, _⟩ := existsUnique_twistGraph hproj hspin
        exact ⟨a, Subtype.ext ha.symm⟩⟩

theorem transverseBosonic_count [NeZero N] :
    Nat.card {L : AddSubgroup (Charge N) // Transverse L ∧ Bosonic L} = N :=
  (Nat.card_congr (transverseBosonicEquiv (N := N)).symm).trans (Nat.card_zmod N)

/-- The composite order four admits a subgroup with genuine electric–magnetic mixing. -/
theorem twistGraph_order_four_mixed :
    (((0, 1), (2, 0)) : Charge 4) ∈ twistGraph 2 ∧
      (((0, 1), (2, 0)) : Charge 4) ∉ twistGraph 0 ∧
      Nat.card (twistGraph (2 : ZMod 4)) = 16 := by
  refine ⟨by simp [mem_twistGraph, magneticTwist], ?_, twistGraph_card _⟩
  intro h
  have heq : (2 : ZMod 4) = 0 := by
    simpa [mem_twistGraph, magneticTwist] using congrArg Prod.fst ((mem_twistGraph _ _).mp h)
  exact (by decide : (2 : ZMod 4) ≠ 0) heq

end EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFT
