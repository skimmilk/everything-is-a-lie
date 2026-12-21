/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SymTFT.RankTwoSymTFTPrimeSquareStrata

/-!
# Complete classification of bosonic Lagrangian subgroups for `ℤ_{p²} × ℤ_{p²}` SymTFT

Completes the all-prime-square classification of bosonic Lagrangian subgroups of `Charge (p ^ 2)`
on top of the modulo-`p` reduction and rank-0/rank-1 strata in
`RankTwoSymTFTPrimeSquareStrata.lean`:

1. **Rank-2 lifts (`p * (2 * p + 2)` subgroups):** Every bosonic Lagrangian subgroup of `Charge p`
   admits exactly `p` bosonic Lagrangian lifts to `Charge (p ^ 2)`, obtained from `twistGraph`
   via `emDuality (p ^ 2)`, `partialSwap2 (p ^ 2)`, and `partialSwap1 (p ^ 2)`.
2. **Exact all-prime-square closed form (`3 * p ^ 2 + 4 * p + 2`):** Constructs the explicit
   bijection `lagrangianPrimeSqEquiv` and proves
   `Nat.card {L // IsLagrangian (p ^ 2) L} = 3 * p ^ 2 + 4 * p + 2 > 2 * p ^ 2 + 2` for every
   prime `p`.
3. **Prime-square and cubefree composite benchmarks:** Combines with `lagrangian_card_mul` to
   verify `4 ↦ 22`, `9 ↦ 41`, `25 ↦ 97`, `12 ↦ 176`, `18 ↦ 246`, and `36 ↦ 902`, summarized in
   `rankTwoSymTFT_primeSquare_master`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTPrimeSquare

open EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFT
open EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTComposite

/-! ### 1. Rank-2 lifts and exact per-fiber count `p` -/

private theorem redP_twistGraph {p : ℕ} [NeZero p] (a : ZMod (p ^ 2)) :
    (twistGraph a).map (redP p) = twistGraph (castP p a) := by
  ext ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  simp only [AddSubgroup.mem_map, mem_twistGraph, magneticTwist]
  refine ⟨fun ⟨⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩, hv, hred⟩ => ?_, fun hm =>
      ⟨(((e₁.val : ZMod (p ^ 2)), (e₂.val : ZMod (p ^ 2))),
        magneticTwist a ((e₁.val : ZMod (p ^ 2)), (e₂.val : ZMod (p ^ 2)))), rfl,
        Prod.ext (Prod.ext (castP_valLift e₁) (castP_valLift e₂)) (Prod.ext
          (by change castP p (a * (e₂.val : ZMod (p ^ 2))) = m₁
              rw [map_mul, castP_valLift]; exact (congrArg Prod.fst hm).symm)
          (by change castP p (-a * (e₁.val : ZMod (p ^ 2))) = m₂
              rw [map_mul, map_neg, castP_valLift]; exact (congrArg Prod.snd hm).symm))⟩⟩
  have h1 : v₁ = a * u₂ := congrArg Prod.fst hv
  have h2 : v₂ = -a * u₁ := congrArg Prod.snd hv
  have hr1 : castP p u₁ = e₁ := congrArg (fun z : Charge p => z.1.1) hred
  have hr2 : castP p u₂ = e₂ := congrArg (fun z : Charge p => z.1.2) hred
  have hr3 : castP p v₁ = m₁ := congrArg (fun z : Charge p => z.2.1) hred
  have hr4 : castP p v₂ = m₂ := congrArg (fun z : Charge p => z.2.2) hred
  exact Prod.ext (by rw [← hr3, h1, map_mul, hr2]) (by rw [← hr4, h2, map_mul, map_neg, hr1])

private theorem p_smul_eq_of_castP {p : ℕ} [NeZero p] {u v : ZMod (p ^ 2)}
    (h : castP p u = castP p v) : p • u = p • v := by
  have h0 : (p : ZMod (p ^ 2)) * (u - v) = 0 :=
    (p_mul_eq_zero_iff_castP (u - v)).mpr (by rw [map_sub, h, sub_self])
  rw [nsmul_eq_mul, nsmul_eq_mul]; exact sub_eq_zero.mp (by rw [← mul_sub]; exact h0)

private theorem exists_add_p_of_castP_eq {p : ℕ} [NeZero p] {a b : ZMod (p ^ 2)}
    (h : castP p a = castP p b) : ∃ c : ℕ, b + c • (p : ZMod (p ^ 2)) = a := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  obtain ⟨d, hd⟩ := (castP_eq_zero_iff (a - b)).mp (by rw [map_sub, h, sub_self])
  refine ⟨d.val, ?_⟩
  have h1 : d.val • (p : ZMod (p ^ 2)) = a - b := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm, ← nsmul_eq_mul, hd]
  rw [h1, add_sub_cancel]

private theorem lift_of_twistGraph_is_twistGraph {p : ℕ} [Fact p.Prime]
    {L : AddSubgroup (Charge (p ^ 2))} (hL : IsLagrangian (p ^ 2) L) {a₀ : ZMod p}
    (hred : L.map (redP p) = twistGraph a₀) :
    ∃ a : ZMod (p ^ 2), L = twistGraph a ∧ castP p a = a₀ := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨x₁, hx₁L, hrx₁⟩ : (((1, 0), magneticTwist a₀ (1, 0)) : Charge p) ∈ L.map (redP p) := by
    rw [hred]; rfl
  obtain ⟨x₂, hx₂L, hrx₂⟩ : (((0, 1), magneticTwist a₀ (0, 1)) : Charge p) ∈ L.map (redP p) := by
    rw [hred]; rfl
  have h1 : (p • x₁).1 = ((p : ZMod (p ^ 2)), 0) := Prod.ext
    (by have h := p_smul_eq_of_castP (u := x₁.1.1) (v := 1)
          (by rw [map_one]; exact congrArg (fun z : Charge p => z.1.1) hrx₁)
        simpa [nsmul_eq_mul] using h)
    (by have h := p_smul_eq_of_castP (u := x₁.1.2) (v := 0)
          (by rw [map_zero]; exact congrArg (fun z : Charge p => z.1.2) hrx₁)
        simpa using h)
  have h2 : (p • x₂).1 = (0, (p : ZMod (p ^ 2))) := Prod.ext
    (by have h := p_smul_eq_of_castP (u := x₂.1.1) (v := 0)
          (by rw [map_zero]; exact congrArg (fun z : Charge p => z.1.1) hrx₂)
        simpa using h)
    (by have h := p_smul_eq_of_castP (u := x₂.1.2) (v := 1)
          (by rw [map_one]; exact congrArg (fun z : Charge p => z.1.2) hrx₂)
        simpa [nsmul_eq_mul] using h)
  have hsurj : Function.Surjective (fun x : L => x.1.1) := fun e => by
    let base : Charge (p ^ 2) := e.1.val • x₁ + e.2.val • x₂
    have hrb : (redP p base).1 = (castP p e.1, castP p e.2) := by
      rw [show redP p base = e.1.val • redP p x₁ + e.2.val • redP p x₂ by
        simp only [base, map_add, map_nsmul], hrx₁, hrx₂]
      exact Prod.ext
        (by change e.1.val • (1 : ZMod p) + e.2.val • (0 : ZMod p) = castP p e.1
            rw [smul_zero, add_zero, nsmul_eq_mul, mul_one, castP_val])
        (by change e.1.val • (0 : ZMod p) + e.2.val • (1 : ZMod p) = castP p e.2
            rw [smul_zero, zero_add, nsmul_eq_mul, mul_one, castP_val])
    obtain ⟨c1, hc1⟩ := exists_add_p_of_castP_eq (congrArg Prod.fst hrb).symm
    obtain ⟨c2, hc2⟩ := exists_add_p_of_castP_eq (congrArg Prod.snd hrb).symm
    refine ⟨⟨base + c1 • (p • x₁) + c2 • (p • x₂),
      L.add_mem (L.add_mem (L.add_mem (L.nsmul_mem hx₁L _) (L.nsmul_mem hx₂L _))
        (L.nsmul_mem (L.nsmul_mem hx₁L p) c1)) (L.nsmul_mem (L.nsmul_mem hx₂L p) c2)⟩,
      Prod.ext
        (by change base.1.1 + c1 • (p • x₁).1.1 + c2 • (p • x₂).1.1 = e.1
            rw [h1, h2, smul_zero, add_zero, hc1])
        (by change base.1.2 + c1 • (p • x₁).1.2 + c2 • (p • x₂).1.2 = e.2
            rw [h1, h2, smul_zero, add_zero, hc2])⟩
  have htrans : Transverse L := by
    have : Fintype L := Fintype.ofFinite L
    exact (Fintype.bijective_iff_surjective_and_card (fun x : L => x.1.1)).mpr
      ⟨hsurj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hL.2]
                 simp [ChargeVector, pow_two]⟩
  obtain ⟨a, ha, _⟩ := existsUnique_twistGraph htrans hL.1
  rw [ha, redP_twistGraph] at hred
  exact ⟨a, ha, twistGraph_injective hred⟩

theorem partialSwap2_map_twistGraph {N : ℕ} (a : ZMod N) :
    (twistGraph a).map (partialSwap2 N).toAddMonoidHom = lineLagrangian (.finite (-a)) := by
  ext ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  rw [AddSubgroup.mem_map, mem_lineLagrangian, forall_pairing_line_iff]
  simp only [AddEquiv.coe_toAddMonoidHom, mem_twistGraph, magneticTwist, lineDir, pairing, one_mul]
  refine ⟨fun ⟨⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩, hv, hswap⟩ => ?_, fun ⟨he, hm⟩ =>
    ⟨((e₁, m₂), (m₁, e₂)), Prod.ext (by
      calc m₁ = (m₁ + -a * m₂) + a * m₂ := by ring
        _ = a * m₂ := by rw [hm, zero_add]) he, rfl⟩⟩
  have h1 : v₁ = a * u₂ := congrArg Prod.fst hv
  have h2 : v₂ = -a * u₁ := congrArg Prod.snd hv
  have hs1 : u₁ = e₁ := congrArg (fun z : Charge N => z.1.1) hswap
  have hs2 : v₂ = e₂ := congrArg (fun z : Charge N => z.1.2) hswap
  have hs3 : v₁ = m₁ := congrArg (fun z : Charge N => z.2.1) hswap
  have hs4 : u₂ = m₂ := congrArg (fun z : Charge N => z.2.2) hswap
  exact ⟨by change e₂ = -a * e₁; rw [← hs2, h2, hs1], by rw [← hs3, h1, hs4]; ring⟩

theorem partialSwap1_map_twistGraph_zero (N : ℕ) :
    (twistGraph (0 : ZMod N)).map (partialSwap1 N).toAddMonoidHom = lineLagrangian .infty := by
  ext ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  rw [AddSubgroup.mem_map, mem_lineLagrangian, forall_pairing_line_iff]
  simp only [AddEquiv.coe_toAddMonoidHom, mem_twistGraph, magneticTwist, lineDir, pairing,
    zero_mul, neg_zero, zero_add, one_mul]
  exact ⟨fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, hv, hswap⟩ =>
      ⟨(congrArg (fun z : Charge N => z.1.1) hswap).symm.trans (congrArg Prod.fst hv),
       (congrArg (fun z : Charge N => z.2.2) hswap).symm.trans (congrArg Prod.snd hv)⟩,
    fun ⟨he, hm⟩ => ⟨((m₁, e₂), (0, 0)), rfl, Prod.ext (Prod.ext he.symm rfl) (Prod.ext rfl hm.symm)⟩⟩

private noncomputable def castP_fiber_equiv {p : ℕ} [NeZero p] (a₀ : ZMod p) :
    ZMod p ≃ {a : ZMod (p ^ 2) // castP p a = a₀} :=
  Equiv.ofBijective
    (fun b => ⟨(a₀.val : ZMod (p ^ 2)) + mulEmbedZMod p b,
      by rw [map_add, castP_valLift, castP_mulEmbedZMod, add_zero]⟩)
    ⟨fun _ _ h => mulEmbedZMod_inj (add_left_cancel (congrArg Subtype.val h)),
     fun ⟨a, ha⟩ => by
      obtain ⟨b, hb⟩ := exists_mulEmbedZMod_of_castP_zero (a := a - (a₀.val : ZMod (p ^ 2)))
        (by rw [map_sub, ha, castP_valLift, sub_self])
      exact ⟨b, Subtype.ext (by change (a₀.val : ZMod (p ^ 2)) + mulEmbedZMod p b = a
                                rw [hb, add_sub_cancel])⟩⟩

/-- Every bosonic Lagrangian subgroup of `Charge p` admits exactly `p` bosonic Lagrangian lifts
to `Charge (p ^ 2)`. -/
theorem rankTwo_fiber_card {p : ℕ} [Fact p.Prime] {L₀ : AddSubgroup (Charge p)}
    (hL₀ : IsLagrangian p L₀) :
    Nat.card {L : AddSubgroup (Charge (p ^ 2)) // IsLagrangian (p ^ 2) L ∧ L.map (redP p) = L₀} =
      p := by
  have htw : ∀ a₀ : ZMod p,
      Nat.card {L : AddSubgroup (Charge (p ^ 2)) //
        IsLagrangian (p ^ 2) L ∧ L.map (redP p) = twistGraph a₀} = p := fun a₀ => by
    let e : {a : ZMod (p ^ 2) // castP p a = a₀} ≃
        {L : AddSubgroup (Charge (p ^ 2)) //
          IsLagrangian (p ^ 2) L ∧ L.map (redP p) = twistGraph a₀} :=
      Equiv.ofBijective
        (fun a => ⟨twistGraph a.1, twistGraph_isLagrangian a.1, by rw [redP_twistGraph, a.2]⟩)
        ⟨fun _ _ h => Subtype.ext (twistGraph_injective (congrArg Subtype.val h)),
         fun ⟨L, hL, hred⟩ => by
          obtain ⟨a, rfl, ha⟩ := lift_of_twistGraph_is_twistGraph hL hred
          exact ⟨⟨a, ha⟩, rfl⟩⟩
    rw [← Nat.card_congr ((castP_fiber_equiv a₀).trans e), Nat.card_zmod]
  have hsym : ∀ (e2 : Charge (p ^ 2) ≃+ Charge (p ^ 2)) (e1 : Charge p ≃+ Charge p),
      (∀ x, spinExponent (e2 x) = spinExponent x) →
      (∀ x, e2 (e2 x) = x) → (∀ x, e1 (e1 x) = x) → (∀ x, redP p (e2 x) = e1 (redP p x)) →
      ∀ a₀ : ZMod p,
        Nat.card {L : AddSubgroup (Charge (p ^ 2)) //
          IsLagrangian (p ^ 2) L ∧ L.map (redP p) = (twistGraph a₀).map e1.toAddMonoidHom} = p := by
    intro e2 e1 hsp hinv2 hinv1 hc a₀
    let eqv : {L : AddSubgroup (Charge (p ^ 2)) //
          IsLagrangian (p ^ 2) L ∧ L.map (redP p) = twistGraph a₀} ≃
        {L : AddSubgroup (Charge (p ^ 2)) //
          IsLagrangian (p ^ 2) L ∧ L.map (redP p) = (twistGraph a₀).map e1.toAddMonoidHom} :=
      { toFun := fun ⟨L, hL, hred⟩ =>
          ⟨L.map e2.toAddMonoidHom, isLagrangian_map_equiv e2 hsp hL,
            by rw [redP_map_comm e2 e1 hc, hred]⟩
        invFun := fun ⟨L, hL, hred⟩ =>
          ⟨L.map e2.toAddMonoidHom, isLagrangian_map_equiv e2 hsp hL,
            by rw [redP_map_comm e2 e1 hc, hred, map_involutive_eq e1 hinv1]⟩
        left_inv := fun ⟨L, _, _⟩ => Subtype.ext (map_involutive_eq e2 hinv2 L)
        right_inv := fun ⟨L, _, _⟩ => Subtype.ext (map_involutive_eq e2 hinv2 L) }
    rw [← Nat.card_congr eqv, htw a₀]
  rcases (isLagrangian_prime_iff L₀).mp hL₀ with rfl | ⟨ℓ, rfl⟩ | ⟨a₀, rfl⟩
  · have hpm : pureMagnetic p = (twistGraph (0 : ZMod p)).map (emDuality p).toAddMonoidHom := by
      rw [← emDuality_map_pureMagnetic, map_involutive_eq (emDuality p) emDuality_involutive]
    rw [hpm]
    exact hsym (emDuality (p ^ 2)) (emDuality p) emDuality_spinExponent emDuality_involutive
      emDuality_involutive (fun _ => rfl) 0
  · cases ℓ with
    | finite k =>
      have hll : lineLagrangian (.finite k) =
          (twistGraph (-k)).map (partialSwap2 p).toAddMonoidHom := by
        rw [partialSwap2_map_twistGraph, neg_neg]
      rw [hll]
      exact hsym (partialSwap2 (p ^ 2)) (partialSwap2 p) partialSwap2_spin (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (-k)
    | infty =>
      rw [← partialSwap1_map_twistGraph_zero p]
      exact hsym (partialSwap1 (p ^ 2)) (partialSwap1 p) partialSwap1_spin (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) 0
  · exact htw a₀

/-! ### 2. Complete all-prime-square bijection and exact closed form `3 * p ^ 2 + 4 * p + 2` -/

/-- Index type for all `3 * p ^ 2 + 4 * p + 2` bosonic Lagrangian subgroups of `Charge (p ^ 2)`:
`1` rank-0 (`squareSublattice p`), `(p + 1) ^ 2` rank-1 mixed (`mixedLagP`), and
`p ^ 2 + p + p ^ 2 + p = p * (2 * p + 2)` rank-2 lifts. -/
abbrev LagPrimeSqIndex (p : ℕ) :=
  Unit ⊕ IsoProjLine p ⊕ (ZMod (p ^ 2) ⊕ ZMod p ⊕ ZMod (p ^ 2) ⊕ ZMod p)

/-- Explicit constructor for each bosonic Lagrangian subgroup of `Charge (p ^ 2)`. -/
noncomputable def lagPrimeSqOfIndex {p : ℕ} [Fact p.Prime] :
    LagPrimeSqIndex p → AddSubgroup (Charge (p ^ 2))
  | Sum.inl () => squareSublattice p
  | Sum.inr (Sum.inl ℓ) => mixedLagP ℓ
  | Sum.inr (Sum.inr (Sum.inl a)) => twistGraph a
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) =>
      (twistGraph (mulEmbedZMod p b)).map (emDuality (p ^ 2)).toAddMonoidHom
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) =>
      (twistGraph a).map (partialSwap2 (p ^ 2)).toAddMonoidHom
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))) =>
      (twistGraph (mulEmbedZMod p b)).map (partialSwap1 (p ^ 2)).toAddMonoidHom

theorem lagPrimeSqOfIndex_isLagrangian {p : ℕ} [Fact p.Prime] (i : LagPrimeSqIndex p) :
    IsLagrangian (p ^ 2) (lagPrimeSqOfIndex i) := by
  rcases i with ⟨⟩ | ℓ | a | b | a | b <;> first
    | exact squareSublattice_isLagrangian p | exact mixedLagP_isLagrangian ℓ
    | exact twistGraph_isLagrangian _ | exact isLagrangian_map_emDuality (twistGraph_isLagrangian _)
    | exact isLagrangian_map_equiv (partialSwap2 (p ^ 2)) partialSwap2_spin (twistGraph_isLagrangian _)
    | exact isLagrangian_map_equiv (partialSwap1 (p ^ 2)) partialSwap1_spin (twistGraph_isLagrangian _)

private theorem redP_lagPrimeSqOfIndex_rank2 {p : ℕ} [Fact p.Prime]
    (j : ZMod (p ^ 2) ⊕ ZMod p ⊕ ZMod (p ^ 2) ⊕ ZMod p) :
    (lagPrimeSqOfIndex (Sum.inr (Sum.inr j))).map (redP p) = match j with
      | Sum.inl a => twistGraph (castP p a)
      | Sum.inr (Sum.inl _) => pureMagnetic p
      | Sum.inr (Sum.inr (Sum.inl a)) => lineLagrangian (.finite (-castP p a))
      | Sum.inr (Sum.inr (Sum.inr _)) => lineLagrangian .infty := by
  rcases j with a | b | a | b
  · exact redP_twistGraph a
  · rw [lagPrimeSqOfIndex, redP_map_comm (emDuality (p ^ 2)) (emDuality p) (fun _ => rfl),
      redP_twistGraph, castP_mulEmbedZMod, ← emDuality_map_pureMagnetic p,
      map_involutive_eq (emDuality p) emDuality_involutive]
  · rw [lagPrimeSqOfIndex, redP_map_comm (partialSwap2 (p ^ 2)) (partialSwap2 p) (fun _ => rfl),
      redP_twistGraph, partialSwap2_map_twistGraph]
  · rw [lagPrimeSqOfIndex, redP_map_comm (partialSwap1 (p ^ 2)) (partialSwap1 p) (fun _ => rfl),
      redP_twistGraph, castP_mulEmbedZMod, partialSwap1_map_twistGraph_zero]

private theorem redP_lagPrimeSqOfIndex_card {p : ℕ} [Fact p.Prime] (i : LagPrimeSqIndex p) :
    Nat.card ((lagPrimeSqOfIndex i).map (redP p)) = match i with
      | Sum.inl () => 1 | Sum.inr (Sum.inl _) => p | Sum.inr (Sum.inr _) => p ^ 2 := by
  rcases i with ⟨⟩ | ℓ | j
  · have hbot : (squareSublattice p).map (redP p) = ⊥ :=
      eq_bot_iff.mpr fun _ ⟨x, hx, h⟩ => h ▸ (redP_eq_zero_iff x).mpr hx
    rw [lagPrimeSqOfIndex, hbot]; exact Nat.card_unique
  · rw [lagPrimeSqOfIndex, redP_map_mixedLagP ℓ]; exact ℓ.2.2
  · rw [redP_lagPrimeSqOfIndex_rank2 j]
    rcases j with _ | _ | _ | _ <;>
      first | exact twistGraph_card _ | exact pureMagnetic_card p | exact lineLagrangian_card _

/-- Complete classification of bosonic Lagrangian subgroups of `Charge (p ^ 2)` for prime `p`. -/
theorem isLagrangian_primeSq_iff {p : ℕ} [Fact p.Prime] (L : AddSubgroup (Charge (p ^ 2))) :
    IsLagrangian (p ^ 2) L ↔ ∃ i : LagPrimeSqIndex p, L = lagPrimeSqOfIndex i := by
  refine ⟨fun hL => ?_, fun ⟨i, hi⟩ => hi ▸ lagPrimeSqOfIndex_isLagrangian i⟩
  obtain ⟨hbos, h1 | hp | hp2⟩ := redP_map_bosonic_and_card_cases hL.1
  · have hle : L ≤ squareSublattice p := fun x hx => (redP_eq_zero_iff x).mp (by
      have : Fintype (L.map (redP p)) := Fintype.ofFinite _
      have : Subsingleton (L.map (redP p)) :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
      exact congrArg Subtype.val (Subsingleton.elim ⟨redP p x, ⟨x, hx, rfl⟩⟩ (0 : L.map (redP p))))
    exact ⟨Sum.inl (), addSubgroup_eq_of_le_of_card_eq hle (hL.2.trans (squareSublattice_card p).symm)⟩
  · let ℓ : IsoProjLine p := ⟨L.map (redP p), hbos, hp⟩
    have huniq := (existsUnique_mixedLagP ℓ).unique ⟨hL, rfl⟩
      ⟨mixedLagP_isLagrangian ℓ, redP_map_mixedLagP ℓ⟩
    exact ⟨Sum.inr (Sum.inl ℓ), huniq⟩
  · rcases (isLagrangian_prime_iff (L.map (redP p))).mp ⟨hbos, hp2⟩ with hpm | ⟨ℓ, hℓ⟩ | ⟨a₀, ha₀⟩
    · obtain ⟨a, ha, hca⟩ := lift_of_twistGraph_is_twistGraph (isLagrangian_map_emDuality hL) (by
        rw [redP_map_comm (emDuality (p ^ 2)) (emDuality p) (fun _ => rfl), hpm,
          emDuality_map_pureMagnetic p])
      obtain ⟨b, rfl⟩ := exists_mulEmbedZMod_of_castP_zero hca
      exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl b))), by
        rw [lagPrimeSqOfIndex, ← ha, map_involutive_eq (emDuality (p ^ 2)) emDuality_involutive]⟩
    · cases ℓ with
      | finite k =>
        obtain ⟨a, ha, _⟩ := lift_of_twistGraph_is_twistGraph
          (isLagrangian_map_equiv (partialSwap2 (p ^ 2)) partialSwap2_spin hL) (by
            rw [redP_map_comm (partialSwap2 (p ^ 2)) (partialSwap2 p) (fun _ => rfl), hℓ,
              show lineLagrangian (.finite k) =
                (twistGraph (-k)).map (partialSwap2 p).toAddMonoidHom by
                rw [partialSwap2_map_twistGraph, neg_neg],
              map_involutive_eq (partialSwap2 p) (fun _ => rfl)])
        exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))), by
          rw [lagPrimeSqOfIndex, ← ha, map_involutive_eq (partialSwap2 (p ^ 2)) (fun _ => rfl)]⟩
      | infty =>
        obtain ⟨a, ha, hca⟩ := lift_of_twistGraph_is_twistGraph
          (isLagrangian_map_equiv (partialSwap1 (p ^ 2)) partialSwap1_spin hL) (by
            rw [redP_map_comm (partialSwap1 (p ^ 2)) (partialSwap1 p) (fun _ => rfl), hℓ,
              ← partialSwap1_map_twistGraph_zero p,
              map_involutive_eq (partialSwap1 p) (fun _ => rfl)])
        obtain ⟨b, rfl⟩ := exists_mulEmbedZMod_of_castP_zero hca
        exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))), by
          rw [lagPrimeSqOfIndex, ← ha, map_involutive_eq (partialSwap1 (p ^ 2)) (fun _ => rfl)]⟩
    · obtain ⟨a, ha, _⟩ := lift_of_twistGraph_is_twistGraph hL ha₀
      exact ⟨Sum.inr (Sum.inr (Sum.inl a)), ha⟩

private theorem lagPrimeSqOfIndex_injective {p : ℕ} [Fact p.Prime] :
    Function.Injective (lagPrimeSqOfIndex (p := p)) := fun i₁ i₂ h => by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1p : 1 ≠ p := by omega
  have h1p2 : 1 ≠ p ^ 2 := by nlinarith
  have hpp2 : p ≠ p ^ 2 := by nlinarith
  have hcard := congrArg (fun S : AddSubgroup (Charge (p ^ 2)) => Nat.card (S.map (redP p))) h
  rw [redP_lagPrimeSqOfIndex_card i₁, redP_lagPrimeSqOfIndex_card i₂] at hcard
  rcases i₁ with ⟨⟩ | ℓ₁ | j₁ <;> rcases i₂ with ⟨⟩ | ℓ₂ | j₂ <;> first
    | rfl | exact absurd hcard h1p | exact absurd hcard.symm h1p
    | exact absurd hcard h1p2 | exact absurd hcard.symm h1p2
    | exact absurd hcard hpp2 | exact absurd hcard.symm hpp2
    | exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (by
        have hr := congrArg (fun S : AddSubgroup (Charge (p ^ 2)) => S.map (redP p)) h
        simpa [lagPrimeSqOfIndex, redP_map_mixedLagP] using hr))
    | skip
  have hred := congrArg (fun S : AddSubgroup (Charge (p ^ 2)) => S.map (redP p)) h
  rw [redP_lagPrimeSqOfIndex_rank2 j₁, redP_lagPrimeSqOfIndex_rank2 j₂] at hred
  have hpm_tw : ∀ a : ZMod p, pureMagnetic p ≠ twistGraph a := fun a he => by
    have hm : (((1, 0), magneticTwist a (1, 0)) : Charge p) ∈ pureMagnetic p := he ▸ rfl
    exact one_ne_zero (congrArg Prod.fst hm)
  have hpm_ll : ∀ ℓ : ProjLine p, pureMagnetic p ≠ lineLagrangian ℓ := fun ℓ he => by
    have hm : (lineDir ℓ, (0 : ChargeVector p)) ∈ pureMagnetic p :=
      he ▸ ⟨lineDir_mem_line ℓ, fun _ _ => by simp [pairing]⟩
    cases ℓ <;> exact one_ne_zero (by first | exact congrArg Prod.fst hm | exact congrArg Prod.snd hm)
  have hll_tw : ∀ (ℓ : ProjLine p) (a : ZMod p), lineLagrangian ℓ ≠ twistGraph a := fun ℓ a he => by
    have hm : ((0 : ChargeVector p), perpDir ℓ) ∈ twistGraph a :=
      he ▸ ⟨(line ℓ).zero_mem, (forall_pairing_line_iff ℓ _).mpr (pairing_lineDir_perpDir ℓ)⟩
    rw [mem_twistGraph] at hm
    simp only [magneticTwist, Prod.fst_zero, Prod.snd_zero, mul_zero] at hm
    cases ℓ <;> exact one_ne_zero (by first | exact congrArg Prod.snd hm | exact congrArg Prod.fst hm)
  rcases j₁ with a₁ | b₁ | a₁ | b₁ <;> rcases j₂ with a₂ | b₂ | a₂ | b₂ <;> first
    | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (twistGraph_injective h)
    | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)
        (mulEmbedZMod_inj (twistGraph_injective
          (addSubgroup_map_injective (emDuality (p ^ 2)) emDuality_involutive h)))
    | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)
        (twistGraph_injective (addSubgroup_map_injective (partialSwap2 (p ^ 2)) (fun _ => rfl) h))
    | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)
        (mulEmbedZMod_inj (twistGraph_injective
          (addSubgroup_map_injective (partialSwap1 (p ^ 2)) (fun _ => rfl) h)))
    | exact absurd hred (hpm_tw _) | exact absurd hred.symm (hpm_tw _)
    | exact absurd hred (hpm_ll _) | exact absurd hred.symm (hpm_ll _)
    | exact absurd hred (hll_tw _ _) | exact absurd hred.symm (hll_tw _ _)
    | exact absurd (lineLagrangian_injective hred) (by intro hc; cases hc)

/-- Explicit bijection between `LagPrimeSqIndex p` and bosonic Lagrangian subgroups of
`Charge (p ^ 2)` for every prime `p`. -/
noncomputable def lagrangianPrimeSqEquiv {p : ℕ} [Fact p.Prime] :
    LagPrimeSqIndex p ≃ {L : AddSubgroup (Charge (p ^ 2)) // IsLagrangian (p ^ 2) L} :=
  Equiv.ofBijective (fun i => ⟨lagPrimeSqOfIndex i, lagPrimeSqOfIndex_isLagrangian i⟩)
    ⟨fun _ _ h => lagPrimeSqOfIndex_injective (congrArg Subtype.val h),
     fun ⟨L, hL⟩ => by obtain ⟨i, rfl⟩ := (isLagrangian_primeSq_iff L).mp hL; exact ⟨i, rfl⟩⟩

/-- Exact all-prime-square count of bosonic Lagrangian subgroups of `ℤ_{p²} × ℤ_{p²}` SymTFT:
`3 * p ^ 2 + 4 * p + 2`. -/
theorem lagrangian_prime_sq_card {p : ℕ} (hp : Nat.Prime p) :
    Nat.card {L : AddSubgroup (Charge (p ^ 2)) // IsLagrangian (p ^ 2) L} =
      3 * p ^ 2 + 4 * p + 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Finite (ProjLine p) := Finite.of_equiv _ (projLineEquiv p).symm
  have : Finite (IsoProjLine p) := Finite.of_equiv _ (segreEquiv (p := p))
  rw [← Nat.card_congr (lagrangianPrimeSqEquiv (p := p)),
    Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum,
    Nat.card_unique, isoProjLine_card, Nat.card_zmod, Nat.card_zmod]
  ring

/-- Every prime-square order strictly exceeds the naive prime formula `2 * p ^ 2 + 2`. -/
theorem lagrangian_prime_sq_gt_prime_formula {p : ℕ} (hp : Nat.Prime p) :
    Nat.card {L : AddSubgroup (Charge (p ^ 2)) // IsLagrangian (p ^ 2) L} > 2 * p ^ 2 + 2 := by
  rw [lagrangian_prime_sq_card hp]
  have := hp.two_le
  nlinarith

/-! ### 3. Exact prime-square and cubefree composite benchmarks & master theorem -/

theorem lagrangian_card_four_primeSq :
    Nat.card {L : AddSubgroup (Charge 4) // IsLagrangian 4 L} = 22 := by
  simpa using lagrangian_prime_sq_card Nat.prime_two

theorem lagrangian_card_nine :
    Nat.card {L : AddSubgroup (Charge 9) // IsLagrangian 9 L} = 41 := by
  simpa using lagrangian_prime_sq_card Nat.prime_three

theorem lagrangian_card_twentyFive :
    Nat.card {L : AddSubgroup (Charge 25) // IsLagrangian 25 L} = 97 := by
  simpa using lagrangian_prime_sq_card Nat.prime_five

theorem lagrangian_card_twelve :
    Nat.card {L : AddSubgroup (Charge 12) // IsLagrangian 12 L} = 176 := by
  have h := lagrangian_card_mul (m := 4) (n := 3) (by decide)
  rw [show 4 * 3 = 12 by norm_num, lagrangian_card_four_primeSq, lagrangian_card_three] at h
  exact h

theorem lagrangian_card_eighteen :
    Nat.card {L : AddSubgroup (Charge 18) // IsLagrangian 18 L} = 246 := by
  have h := lagrangian_card_mul (m := 2) (n := 9) (by decide)
  rw [show 2 * 9 = 18 by norm_num, lagrangian_card_two, lagrangian_card_nine] at h
  exact h

theorem lagrangian_card_thirtySix :
    Nat.card {L : AddSubgroup (Charge 36) // IsLagrangian 36 L} = 902 := by
  have h := lagrangian_card_mul (m := 4) (n := 9) (by decide)
  rw [show 4 * 9 = 36 by norm_num, lagrangian_card_four_primeSq, lagrangian_card_nine] at h
  exact h

/-- Master summary theorem for all-prime-square and cubefree composite rank-2 SymTFT bosonic
Lagrangian subgroups: kernel identity, mod-`p` rank trichotomy, Segre count `(p + 1) ^ 2` with
unique rank-1 lifts, exact `p`-to-`1` rank-2 fibers, closed form `3 * p ^ 2 + 4 * p + 2`,
strict excess over `2 * p ^ 2 + 2`, and concrete verified benchmarks
(`4 ↦ 22`, `9 ↦ 41`, `25 ↦ 97`, `12 ↦ 176`, `18 ↦ 246`, `36 ↦ 902`). -/
theorem rankTwoSymTFT_primeSquare_master :
    (∀ (p : ℕ) [Fact p.Prime],
      (redP p).ker = squareSublattice p ∧
      (∀ L : AddSubgroup (Charge (p ^ 2)), Bosonic L →
        Nat.card (L.map (redP p)) = 1 ∨ Nat.card (L.map (redP p)) = p ∨
          Nat.card (L.map (redP p)) = p ^ 2) ∧
      Nat.card (IsoProjLine p) = (p + 1) ^ 2 ∧
      (∀ ℓ : IsoProjLine p,
        ∃! L : AddSubgroup (Charge (p ^ 2)), IsLagrangian (p ^ 2) L ∧ L.map (redP p) = ℓ.1) ∧
      (∀ L₀ : AddSubgroup (Charge p), IsLagrangian p L₀ →
        Nat.card {L : AddSubgroup (Charge (p ^ 2)) //
          IsLagrangian (p ^ 2) L ∧ L.map (redP p) = L₀} = p)) ∧
    (∀ p : ℕ, Nat.Prime p →
      Nat.card {L : AddSubgroup (Charge (p ^ 2)) // IsLagrangian (p ^ 2) L} =
        3 * p ^ 2 + 4 * p + 2 ∧
      Nat.card {L : AddSubgroup (Charge (p ^ 2)) // IsLagrangian (p ^ 2) L} > 2 * p ^ 2 + 2) ∧
    Nat.card {L : AddSubgroup (Charge 4) // IsLagrangian 4 L} = 22 ∧
    Nat.card {L : AddSubgroup (Charge 9) // IsLagrangian 9 L} = 41 ∧
    Nat.card {L : AddSubgroup (Charge 25) // IsLagrangian 25 L} = 97 ∧
    Nat.card {L : AddSubgroup (Charge 12) // IsLagrangian 12 L} = 176 ∧
    Nat.card {L : AddSubgroup (Charge 18) // IsLagrangian 18 L} = 246 ∧
    Nat.card {L : AddSubgroup (Charge 36) // IsLagrangian 36 L} = 902 :=
  ⟨fun p _ => ⟨redP_ker_eq_squareSublattice p, fun _ hL => (redP_map_bosonic_and_card_cases hL).2,
      isoProjLine_card, existsUnique_mixedLagP, fun _ hL₀ => rankTwo_fiber_card hL₀⟩,
   fun _ hp => ⟨lagrangian_prime_sq_card hp, lagrangian_prime_sq_gt_prime_formula hp⟩,
   lagrangian_card_four_primeSq, lagrangian_card_nine, lagrangian_card_twentyFive,
   lagrangian_card_twelve, lagrangian_card_eighteen, lagrangian_card_thirtySix⟩

end EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFTPrimeSquare
