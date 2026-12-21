/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SymTFT.RankTwoSymTFT

/-!
# Classification of bosonic Lagrangian subgroups for `ℤ_p × ℤ_p` SymTFT

Every bosonic subgroup of `Charge N = (ZMod N × ZMod N) × (ZMod N × ZMod N)` of cardinality
`N ^ 2` defines a bosonic Lagrangian algebra of the `ℤ_N × ℤ_N` SymTFT. For prime order `p`,
these subgroups partition into three disjoint families:

1. The unique pure magnetic subgroup `pureMagnetic p = {(0, m)}`.
2. The `p + 1` rank-1 mixed subgroups `lineLagrangian ℓ` indexed by `ℓ : ProjLine p`, whose
   electric projection is `line ℓ` and whose magnetic component pairs trivially with `line ℓ`.
3. The `p` transverse alternating graphs `twistGraph a` (`a : ZMod p`).

This gives an explicit bijection `(Unit ⊕ ProjLine p ⊕ ZMod p) ≃ {L // IsLagrangian p L}`
and the exact count `2 * p + 2`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFT

variable {N : ℕ}

/-! ### Pairing helpers and Lagrangian definition -/

private theorem pairing_comm (e m : ChargeVector N) : pairing e m = pairing m e := by
  simp only [pairing]; ring
private theorem pairing_scale_left (c : ZMod N) (e m : ChargeVector N) :
    pairing (c * e.1, c * e.2) m = c * pairing e m := by simp only [pairing]; ring
private theorem pairing_add_right (e m₁ m₂ : ChargeVector N) :
    pairing e (m₁ + m₂) = pairing e m₁ + pairing e m₂ := by
  simp only [pairing, Prod.fst_add, Prod.snd_add]; ring
private theorem pairing_neg_right (e m : ChargeVector N) :
    pairing e (-m) = -pairing e m := by simp only [pairing, Prod.fst_neg, Prod.snd_neg]; ring
private theorem pairing_zero_right (e : ChargeVector N) : pairing e 0 = 0 := by simp [pairing]

private theorem scale_mem [NeZero N] (L : AddSubgroup (Charge N))
    (c : ZMod N) (e m : ChargeVector N) (h : (e, m) ∈ L) :
    (((c * e.1, c * e.2), (c * m.1, c * m.2)) : Charge N) ∈ L := by
  have heq : c.val • ((e, m) : Charge N) = ((c * e.1, c * e.2), (c * m.1, c * m.2)) := by
    ext <;> simp [nsmul_eq_mul]
  rw [← heq]
  exact L.nsmul_mem h c.val

/-- A bosonic Lagrangian subgroup of the `ℤ_N × ℤ_N` SymTFT charge group is a bosonic
subgroup of order `N ^ 2`. -/
def IsLagrangian (N : ℕ) (L : AddSubgroup (Charge N)) : Prop :=
  Bosonic L ∧ Nat.card L = N ^ 2

/-! ### Electric–magnetic duality -/

/-- Electric–magnetic duality swapping electric and magnetic charge vectors. -/
def emDuality (N : ℕ) : Charge N ≃+ Charge N where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem emDuality_apply (x : Charge N) : emDuality N x = (x.2, x.1) := rfl
theorem emDuality_involutive (x : Charge N) : emDuality N (emDuality N x) = x := rfl
theorem emDuality_spinExponent (x : Charge N) :
    spinExponent (emDuality N x) = spinExponent x := pairing_comm x.2 x.1

theorem emDuality_braidingExponent (x y : Charge N) :
    braidingExponent (emDuality N x) (emDuality N y) = braidingExponent x y := by
  simp only [braidingExponent, emDuality_apply]
  rw [pairing_comm x.2 y.1, pairing_comm y.2 x.1, add_comm]

theorem isLagrangian_map_emDuality {L : AddSubgroup (Charge N)} (hL : IsLagrangian N L) :
    IsLagrangian N (L.map (emDuality N).toAddMonoidHom) :=
  ⟨by rintro y ⟨x, hx, rfl⟩; rw [AddEquiv.coe_toAddMonoidHom, emDuality_spinExponent]; exact hL.1 x hx,
   by rw [← hL.2]; exact Nat.card_congr
        (AddSubgroup.equivMapOfInjective L (emDuality N).toAddMonoidHom
          (emDuality N).injective).symm.toEquiv⟩

theorem isLagrangian_map_emDuality_iff (L : AddSubgroup (Charge N)) :
    IsLagrangian N (L.map (emDuality N).toAddMonoidHom) ↔ IsLagrangian N L := by
  refine ⟨fun h => ?_, isLagrangian_map_emDuality⟩
  have hmap := isLagrangian_map_emDuality h
  have hcomp : (L.map (emDuality N).toAddMonoidHom).map (emDuality N).toAddMonoidHom = L := by
    ext x
    simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa [emDuality_involutive] using hz,
      fun hx => ⟨emDuality N x, ⟨x, hx, rfl⟩, emDuality_involutive x⟩⟩
  rwa [hcomp] at hmap

/-! ### Family 1: Pure magnetic subgroup -/

/-- The pure magnetic subgroup `{(0, m)}` of `Charge N`. -/
def pureMagnetic (N : ℕ) : AddSubgroup (Charge N) where
  carrier := {x | x.1 = 0}
  zero_mem' := rfl
  add_mem' := fun hx hy => by change _ + _ = 0; rw [hx, hy, add_zero]
  neg_mem' := fun hx => by change -_ = 0; rw [hx, neg_zero]

theorem mem_pureMagnetic (x : Charge N) : x ∈ pureMagnetic N ↔ x.1 = 0 := Iff.rfl

/-- Parameterization of `pureMagnetic N` by its magnetic component. -/
def pureMagneticEquiv (N : ℕ) : pureMagnetic N ≃ ChargeVector N where
  toFun x := x.1.2
  invFun m := ⟨(0, m), rfl⟩
  left_inv x := Subtype.ext <| Prod.ext x.2.symm rfl
  right_inv _ := rfl

theorem pureMagnetic_bosonic (N : ℕ) : Bosonic (pureMagnetic N) := by
  rintro ⟨e, m⟩ hm; change e = 0 at hm; subst e; simp [spinExponent, pairing]

theorem pureMagnetic_card (N : ℕ) : Nat.card (pureMagnetic N) = N ^ 2 := by
  rw [Nat.card_congr (pureMagneticEquiv N)]
  simp [ChargeVector, Nat.card_prod, Nat.card_zmod, pow_two]

theorem pureMagnetic_isLagrangian (N : ℕ) : IsLagrangian N (pureMagnetic N) :=
  ⟨pureMagnetic_bosonic N, pureMagnetic_card N⟩

/-! ### Family 2: Rank-1 mixed subgroups indexed by projective lines -/

/-- The projective line over `ZMod p`, indexing the `p + 1` lines in `ZMod p × ZMod p`:
`finite k` spans `(1, k)` and `infty` spans `(0, 1)`. -/
inductive ProjLine (p : ℕ) where
  | finite (k : ZMod p)
  | infty
deriving DecidableEq

/-- Explicit equivalence `ProjLine N ≃ ZMod N ⊕ Unit`. -/
def projLineEquiv (N : ℕ) : ProjLine N ≃ ZMod N ⊕ Unit where
  toFun
    | .finite k => Sum.inl k
    | .infty => Sum.inr ()
  invFun
    | Sum.inl k => .finite k
    | Sum.inr () => .infty
  left_inv ℓ := by cases ℓ <;> rfl
  right_inv x := by rcases x with k | ⟨⟩ <;> rfl

/-- Canonical generator vector of a projective line `ℓ`. -/
def lineDir {N : ℕ} : ProjLine N → ChargeVector N
  | .finite k => (1, k)
  | .infty => (0, 1)

/-- Canonical generator vector of the pairing-orthogonal complement of `line ℓ`. -/
def perpDir {N : ℕ} : ProjLine N → ChargeVector N
  | .finite k => (-k, 1)
  | .infty => (1, 0)

/-- The additive subgroup of `ChargeVector N` spanned by `lineDir ℓ`. -/
def line {N : ℕ} (ℓ : ProjLine N) : AddSubgroup (ChargeVector N) where
  carrier := match ℓ with | .finite k => {e | e.2 = k * e.1} | .infty => {e | e.1 = 0}
  zero_mem' := by cases ℓ <;> simp
  add_mem' := by
    intro a b ha hb
    cases ℓ with
    | finite k =>
      change a.2 = k * a.1 at ha; change b.2 = k * b.1 at hb
      change a.2 + b.2 = k * (a.1 + b.1); rw [ha, hb, mul_add]
    | infty =>
      change a.1 = 0 at ha; change b.1 = 0 at hb; change a.1 + b.1 = 0; rw [ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    cases ℓ with
    | finite k => change a.2 = k * a.1 at ha; change -a.2 = k * -a.1; rw [ha, mul_neg]
    | infty => change a.1 = 0 at ha; change -a.1 = 0; rw [ha, neg_zero]

theorem lineDir_mem_line (ℓ : ProjLine N) : lineDir ℓ ∈ line ℓ := by
  cases ℓ <;> simp [line, lineDir]

theorem mem_line_iff_exists_scale (ℓ : ProjLine N) (e : ChargeVector N) :
    e ∈ line ℓ ↔ ∃ c : ZMod N, e = (c * (lineDir ℓ).1, c * (lineDir ℓ).2) := by
  cases ℓ with
  | finite k =>
    refine ⟨fun he => ?_, by rintro ⟨c, rfl⟩; change c * k = k * (c * 1); ring⟩
    change e.2 = k * e.1 at he
    exact ⟨e.1, Prod.ext (by simp [lineDir]) (by simpa [lineDir, mul_comm] using he)⟩
  | infty =>
    refine ⟨fun he => ?_, by rintro ⟨c, rfl⟩; simp [line, lineDir]⟩
    change e.1 = 0 at he
    exact ⟨e.2, Prod.ext (by simpa [lineDir] using he) (by simp [lineDir])⟩

theorem pairing_lineDir_perpDir (ℓ : ProjLine N) : pairing (lineDir ℓ) (perpDir ℓ) = 0 := by
  cases ℓ with
  | finite k => simp only [lineDir, perpDir, pairing]; ring
  | infty => simp [lineDir, perpDir, pairing]

theorem forall_pairing_line_iff (ℓ : ProjLine N) (m : ChargeVector N) :
    (∀ e' ∈ line ℓ, pairing e' m = 0) ↔ pairing (lineDir ℓ) m = 0 :=
  ⟨fun h => h (lineDir ℓ) (lineDir_mem_line ℓ), fun hm e' he' => by
    obtain ⟨c, rfl⟩ := (mem_line_iff_exists_scale ℓ e').mp he'
    rw [pairing_scale_left, hm, mul_zero]⟩

/-- The rank-1 mixed Lagrangian subgroup attached to a projective line `ℓ`:
electric charges lie in `line ℓ` and magnetic charges pair trivially with `line ℓ`. -/
def lineLagrangian {N : ℕ} (ℓ : ProjLine N) : AddSubgroup (Charge N) where
  carrier := {x | x.1 ∈ line ℓ ∧ ∀ e' ∈ line ℓ, pairing e' x.2 = 0}
  zero_mem' := ⟨(line ℓ).zero_mem, fun e' _ => pairing_zero_right e'⟩
  add_mem' := by
    rintro x y ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩
    exact ⟨(line ℓ).add_mem hx₁ hy₁, fun e' he' => by
      rw [Prod.snd_add, pairing_add_right, hx₂ e' he', hy₂ e' he', add_zero]⟩
  neg_mem' := by
    rintro x ⟨hx₁, hx₂⟩
    exact ⟨(line ℓ).neg_mem hx₁, fun e' he' => by
      rw [Prod.snd_neg, pairing_neg_right, hx₂ e' he', neg_zero]⟩

theorem mem_lineLagrangian (ℓ : ProjLine N) (x : Charge N) :
    x ∈ lineLagrangian ℓ ↔ x.1 ∈ line ℓ ∧ ∀ e' ∈ line ℓ, pairing e' x.2 = 0 := Iff.rfl

/-- Parameterization of `lineLagrangian ℓ` by coordinates along `lineDir ℓ` and `perpDir ℓ`. -/
def lineLagrangianEquiv (ℓ : ProjLine N) : lineLagrangian ℓ ≃ ZMod N × ZMod N where
  toFun x := match ℓ with
    | .finite _ => (x.1.1.1, x.1.2.2)
    | .infty => (x.1.1.2, x.1.2.1)
  invFun ab :=
    ⟨((ab.1 * (lineDir ℓ).1, ab.1 * (lineDir ℓ).2),
      (ab.2 * (perpDir ℓ).1, ab.2 * (perpDir ℓ).2)),
     ⟨(mem_line_iff_exists_scale ℓ _).mpr ⟨ab.1, rfl⟩,
      (forall_pairing_line_iff ℓ _).mpr (by
        rw [pairing_comm, pairing_scale_left, pairing_comm, pairing_lineDir_perpDir, mul_zero])⟩⟩
  left_inv x := by
    apply Subtype.ext
    rcases x with ⟨⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩, he, hm⟩
    have hm' := (forall_pairing_line_iff ℓ (m₁, m₂)).mp hm
    cases ℓ with
    | finite k =>
      change e₂ = k * e₁ at he
      simp only [lineDir, perpDir, pairing] at hm' ⊢
      have hm₁ : m₁ = -k * m₂ := by
        calc m₁ = (1 * m₁ + k * m₂) - k * m₂ := by ring
          _ = 0 - k * m₂ := by rw [hm']
          _ = -k * m₂ := by ring
      refine Prod.ext (Prod.ext (by ring) ?_) (Prod.ext ?_ (by ring))
      · rw [he]; ring
      · rw [hm₁]; ring
    | infty =>
      change e₁ = 0 at he
      simp only [lineDir, perpDir, pairing] at hm' ⊢
      have hm₂ : m₂ = 0 := by simpa using hm'
      refine Prod.ext (Prod.ext ?_ (by ring)) (Prod.ext (by ring) ?_)
      · rw [he]; ring
      · rw [hm₂]; ring
  right_inv ab := by cases ℓ <;> ext <;> simp [lineDir, perpDir]

theorem lineLagrangian_bosonic (ℓ : ProjLine N) : Bosonic (lineLagrangian ℓ) := by
  rintro ⟨e, m⟩ ⟨he, hm⟩
  exact hm e he

theorem lineLagrangian_card (ℓ : ProjLine N) : Nat.card (lineLagrangian ℓ) = N ^ 2 := by
  rw [Nat.card_congr (lineLagrangianEquiv ℓ)]
  simp [Nat.card_prod, Nat.card_zmod, pow_two]

theorem lineLagrangian_isLagrangian (ℓ : ProjLine N) : IsLagrangian N (lineLagrangian ℓ) :=
  ⟨lineLagrangian_bosonic ℓ, lineLagrangian_card ℓ⟩

theorem lineLagrangian_injective [Nontrivial (ZMod N)] :
    Function.Injective (lineLagrangian (N := N)) := by
  intro ℓ₁ ℓ₂ h
  have h12 : lineDir ℓ₁ ∈ line ℓ₂ := by
    have hmem : (lineDir ℓ₁, (0 : ChargeVector N)) ∈ lineLagrangian ℓ₁ :=
      ⟨lineDir_mem_line ℓ₁, fun e' _ => pairing_zero_right e'⟩
    rw [h] at hmem; exact hmem.1
  cases ℓ₁ with
  | finite k₁ =>
    cases ℓ₂ with
    | finite k₂ => change k₁ = k₂ * 1 at h12; rw [mul_one] at h12; rw [h12]
    | infty => exact absurd (show (1 : ZMod N) = 0 from h12) one_ne_zero
  | infty =>
    cases ℓ₂ with
    | finite k₂ =>
      change (1 : ZMod N) = k₂ * 0 at h12; rw [mul_zero] at h12; exact absurd h12 one_ne_zero
    | infty => rfl

/-! ### Family 3: Transverse alternating graphs -/

theorem twistGraph_isLagrangian (a : ZMod N) : IsLagrangian N (twistGraph a) :=
  ⟨twistGraph_bosonic a, twistGraph_card a⟩

/-! ### Pairwise disjointness of the three families -/

private theorem pureMagnetic_ne_lineLagrangian [Nontrivial (ZMod N)] (ℓ : ProjLine N) :
    pureMagnetic N ≠ lineLagrangian ℓ := by
  intro h
  have hmem : (lineDir ℓ, (0 : ChargeVector N)) ∈ lineLagrangian ℓ :=
    ⟨lineDir_mem_line ℓ, fun e' _ => pairing_zero_right e'⟩
  rw [← h, mem_pureMagnetic] at hmem
  cases ℓ with
  | finite _ => exact one_ne_zero (congrArg Prod.fst hmem)
  | infty => exact one_ne_zero (congrArg Prod.snd hmem)

private theorem pureMagnetic_ne_twistGraph [Nontrivial (ZMod N)] (a : ZMod N) :
    pureMagnetic N ≠ twistGraph a := by
  intro h
  have hmem : (((1, 0), magneticTwist a (1, 0)) : Charge N) ∈ twistGraph a := rfl
  rw [← h, mem_pureMagnetic] at hmem
  exact one_ne_zero (congrArg Prod.fst hmem)

private theorem lineLagrangian_ne_twistGraph [Nontrivial (ZMod N)] (ℓ : ProjLine N) (a : ZMod N) :
    lineLagrangian ℓ ≠ twistGraph a := by
  intro h
  have hmem : ((0 : ChargeVector N), perpDir ℓ) ∈ lineLagrangian ℓ :=
    ⟨(line ℓ).zero_mem, (forall_pairing_line_iff ℓ (perpDir ℓ)).mpr (pairing_lineDir_perpDir ℓ)⟩
  rw [h, mem_twistGraph] at hmem
  simp only [magneticTwist, Prod.fst_zero, Prod.snd_zero, mul_zero] at hmem
  cases ℓ with
  | finite _ => exact one_ne_zero (congrArg Prod.snd hmem)
  | infty => exact one_ne_zero (congrArg Prod.fst hmem)

/-! ### Main classification theorem for prime order `p` -/

private theorem addSubgroup_eq_of_le_of_card_eq {α : Type*} [AddGroup α] [Finite α]
    {A B : AddSubgroup α} (hAB : A ≤ B) (hcard : Nat.card A = Nat.card B) : A = B := by
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  let f : A → B := fun x => ⟨x.1, hAB x.2⟩
  have hinj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (Subtype.val : B → α) h)
  have hfc : Fintype.card A = Fintype.card B := by
    simpa [Nat.card_eq_fintype_card] using hcard
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hfc⟩
  apply le_antisymm hAB
  intro x hx
  obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 ⟨x, hx⟩
  have hxy : y = x := congrArg (Subtype.val : B → α) hyx
  rwa [← hxy]

private theorem exists_projLine_of_ne_zero {p : ℕ} [Fact p.Prime] {e : ChargeVector p} (he : e ≠ 0) :
    ∃ (ℓ : ProjLine p) (c : ZMod p), c ≠ 0 ∧ e = (c * (lineDir ℓ).1, c * (lineDir ℓ).2) := by
  by_cases h1 : e.1 = 0
  · have h2 : e.2 ≠ 0 := fun h2 => he (Prod.ext h1 h2)
    refine ⟨.infty, e.2, h2, Prod.ext (by simp [lineDir, h1]) (by simp [lineDir])⟩
  · refine ⟨.finite (e.2 * e.1⁻¹), e.1, h1, Prod.ext (by simp [lineDir]) ?_⟩
    simp only [lineDir]
    rw [mul_comm e.2 e.1⁻¹, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]

/-- Complete classification of bosonic Lagrangian subgroups of `ℤ_p × ℤ_p` SymTFT for prime `p`. -/
theorem isLagrangian_prime_iff {p : ℕ} [Fact p.Prime] (L : AddSubgroup (Charge p)) :
    IsLagrangian p L ↔
      L = pureMagnetic p ∨
        (∃ ℓ : ProjLine p, L = lineLagrangian ℓ) ∨
        (∃ a : ZMod p, L = twistGraph a) := by
  constructor
  · rintro ⟨hspin, hcard⟩
    by_cases hzero : ∀ x ∈ L, x.1 = 0
    · left
      exact addSubgroup_eq_of_le_of_card_eq (fun x hx => hzero x hx)
        (hcard.trans (pureMagnetic_card p).symm)
    · push Not at hzero
      obtain ⟨⟨e₀, m₀⟩, hx₀, he₀⟩ := hzero
      change e₀ ≠ 0 at he₀
      obtain ⟨ℓ, c₀, hc₀, he₀_eq⟩ := exists_projLine_of_ne_zero he₀
      let m₁ : ChargeVector p := (c₀⁻¹ * m₀.1, c₀⁻¹ * m₀.2)
      have hd_mem : (lineDir ℓ, m₁) ∈ L := by
        have hs := scale_mem L c₀⁻¹ e₀ m₀ hx₀
        have he_simp : (c₀⁻¹ * e₀.1, c₀⁻¹ * e₀.2) = lineDir ℓ := by
          rw [he₀_eq]
          ext <;> simp [← mul_assoc, inv_mul_cancel₀ hc₀]
        simpa [he_simp, m₁] using hs
      by_cases hall : ∀ x ∈ L, x.1 ∈ line ℓ
      · right; left
        refine ⟨ℓ, addSubgroup_eq_of_le_of_card_eq ?_ (hcard.trans (lineLagrangian_card ℓ).symm)⟩
        rintro ⟨e, m⟩ hmem
        have he : e ∈ line ℓ := hall (e, m) hmem
        refine ⟨he, (forall_pairing_line_iff ℓ m).mpr ?_⟩
        obtain ⟨c, rfl⟩ := (mem_line_iff_exists_scale ℓ e).mp he
        have hbraid := hspin.braidingExponent_zero hd_mem hmem
        have hspin_d : pairing (lineDir ℓ) m₁ = 0 := hspin _ hd_mem
        simp only [braidingExponent] at hbraid
        rw [pairing_scale_left, hspin_d, mul_zero, add_zero] at hbraid
        exact hbraid
      · right; right
        push Not at hall
        obtain ⟨⟨e₂, m₂⟩, hx₂, he₂⟩ := hall
        have hsurj : Function.Surjective (fun x : L => x.1.1) := by
          intro ⟨u, v⟩
          cases ℓ with
          | finite k =>
            have hδ : e₂.2 - k * e₂.1 ≠ 0 := fun h0 => he₂ (sub_eq_zero.mp h0)
            let b : ZMod p := (v - k * u) * (e₂.2 - k * e₂.1)⁻¹
            let a : ZMod p := u - b * e₂.1
            have hmem := L.add_mem (scale_mem L a (lineDir (.finite k)) m₁ hd_mem)
              (scale_mem L b e₂ m₂ hx₂)
            refine ⟨⟨_, hmem⟩, Prod.ext ?_ ?_⟩
            · change a * 1 + b * e₂.1 = u; simp only [a]; ring
            · change (u - b * e₂.1) * k + b * e₂.2 = v
              have hcalc : (u - b * e₂.1) * k + b * e₂.2 = u * k + b * (e₂.2 - k * e₂.1) := by ring
              rw [hcalc]; simp only [b]
              rw [mul_assoc, inv_mul_cancel₀ hδ, mul_one]; ring
          | infty =>
            have hδ : e₂.1 ≠ 0 := he₂
            let b : ZMod p := u * e₂.1⁻¹
            let a : ZMod p := v - b * e₂.2
            have hmem := L.add_mem (scale_mem L a (lineDir .infty) m₁ hd_mem)
              (scale_mem L b e₂ m₂ hx₂)
            refine ⟨⟨_, hmem⟩, Prod.ext ?_ ?_⟩
            · change a * 0 + b * e₂.1 = u
              simp only [b]; rw [mul_zero, zero_add, mul_assoc, inv_mul_cancel₀ hδ, mul_one]
            · change a * 1 + b * e₂.2 = v; simp only [a]; ring
        have htrans : Transverse L := by
          have : Fintype L := Fintype.ofFinite L
          have hfc : Fintype.card L = Fintype.card (ChargeVector p) := by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]
            simp [ChargeVector, pow_two]
          exact (Fintype.bijective_iff_surjective_and_card (fun x : L => x.1.1)).mpr ⟨hsurj, hfc⟩
        obtain ⟨a, ha, _⟩ := existsUnique_twistGraph htrans hspin
        exact ⟨a, ha⟩
  · rintro (rfl | ⟨ℓ, rfl⟩ | ⟨a, rfl⟩)
    · exact pureMagnetic_isLagrangian p
    · exact lineLagrangian_isLagrangian ℓ
    · exact twistGraph_isLagrangian a

/-! ### Explicit equivalence and exact count -/

/-- Explicit bijection between `Unit ⊕ ProjLine p ⊕ ZMod p` and the bosonic Lagrangian
subgroups of `ℤ_p × ℤ_p` SymTFT for prime `p`. -/
noncomputable def lagrangianPrimeEquiv {p : ℕ} [Fact p.Prime] :
    (Unit ⊕ ProjLine p ⊕ ZMod p) ≃ {L : AddSubgroup (Charge p) // IsLagrangian p L} :=
  Equiv.ofBijective
    (fun s => match s with
      | Sum.inl () => ⟨pureMagnetic p, pureMagnetic_isLagrangian p⟩
      | Sum.inr (Sum.inl ℓ) => ⟨lineLagrangian ℓ, lineLagrangian_isLagrangian ℓ⟩
      | Sum.inr (Sum.inr a) => ⟨twistGraph a, twistGraph_isLagrangian a⟩)
    ⟨by
      rintro (⟨⟩ | ℓ₁ | a₁) (⟨⟩ | ℓ₂ | a₂) h
      · rfl
      · exact absurd (congrArg Subtype.val h) (pureMagnetic_ne_lineLagrangian ℓ₂)
      · exact absurd (congrArg Subtype.val h) (pureMagnetic_ne_twistGraph a₂)
      · exact absurd (congrArg Subtype.val h).symm (pureMagnetic_ne_lineLagrangian ℓ₁)
      · exact congrArg (Sum.inr ∘ Sum.inl) (lineLagrangian_injective (congrArg Subtype.val h))
      · exact absurd (congrArg Subtype.val h) (lineLagrangian_ne_twistGraph ℓ₁ a₂)
      · exact absurd (congrArg Subtype.val h).symm (pureMagnetic_ne_twistGraph a₁)
      · exact absurd (congrArg Subtype.val h).symm (lineLagrangian_ne_twistGraph ℓ₂ a₁)
      · exact congrArg (Sum.inr ∘ Sum.inr) (twistGraph_injective (congrArg Subtype.val h)),
     by
      rintro ⟨L, hL⟩
      rcases (isLagrangian_prime_iff L).mp hL with rfl | ⟨ℓ, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨Sum.inl (), rfl⟩
      · exact ⟨Sum.inr (Sum.inl ℓ), rfl⟩
      · exact ⟨Sum.inr (Sum.inr a), rfl⟩⟩

theorem projLine_card {p : ℕ} [NeZero p] : Nat.card (ProjLine p) = p + 1 := by
  rw [Nat.card_congr (projLineEquiv p), Nat.card_sum, Nat.card_zmod, Nat.card_unique]

/-- Exact count of bosonic Lagrangian subgroups for prime `p`: `2 * p + 2`. -/
theorem lagrangian_prime_card {p : ℕ} [Fact p.Prime] :
    Nat.card {L : AddSubgroup (Charge p) // IsLagrangian p L} = 2 * p + 2 := by
  have : Finite (ProjLine p) := Finite.of_equiv _ (projLineEquiv p).symm
  rw [← Nat.card_congr (lagrangianPrimeEquiv (p := p)),
    Nat.card_sum, Nat.card_sum, Nat.card_unique, projLine_card, Nat.card_zmod]
  omega

/-! ### Concrete benchmarks, EM duality action, and non-bosonic counterexample -/

theorem lagrangian_card_two :
    Nat.card {L : AddSubgroup (Charge 2) // IsLagrangian 2 L} = 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; simpa using (lagrangian_prime_card (p := 2))

theorem lagrangian_card_three :
    Nat.card {L : AddSubgroup (Charge 3) // IsLagrangian 3 L} = 8 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; simpa using (lagrangian_prime_card (p := 3))

theorem lagrangian_card_five :
    Nat.card {L : AddSubgroup (Charge 5) // IsLagrangian 5 L} = 12 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩; simpa using (lagrangian_prime_card (p := 5))

theorem emDuality_map_pureMagnetic (N : ℕ) :
    (pureMagnetic N).map (emDuality N).toAddMonoidHom = twistGraph (0 : ZMod N) := by
  ext ⟨e, m⟩
  simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, emDuality_apply,
    mem_pureMagnetic, mem_twistGraph, magneticTwist, zero_mul, neg_zero]
  refine ⟨?_, fun hm => ⟨(0, e), rfl, Prod.ext rfl hm.symm⟩⟩
  rintro ⟨⟨e', m'⟩, he', hpair⟩
  have hm : e' = m := congrArg Prod.snd hpair
  have he0 : e' = 0 := he'
  rw [← hm, he0]; rfl

theorem emDuality_map_pureMagnetic_two :
    (pureMagnetic 2).map (emDuality 2).toAddMonoidHom = twistGraph (0 : ZMod 2) :=
  emDuality_map_pureMagnetic 2

private theorem zmod2_neg (x : ZMod 2) : -x = x := by fin_cases x <;> rfl

theorem emDuality_map_twistGraph_one_two :
    (twistGraph (1 : ZMod 2)).map (emDuality 2).toAddMonoidHom = twistGraph (1 : ZMod 2) := by
  ext ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
  simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, emDuality_apply,
    mem_twistGraph, magneticTwist, one_mul, zmod2_neg]
  refine ⟨?_, fun hm =>
    ⟨((m₁, m₂), (e₁, e₂)), Prod.ext (congrArg Prod.snd hm).symm (congrArg Prod.fst hm).symm, rfl⟩⟩
  rintro ⟨⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩, hv, hpair⟩
  cases hpair
  exact Prod.ext (congrArg Prod.snd hv).symm (congrArg Prod.fst hv).symm

/-- The diagonal subgroup `{(e, e)}` has order `N ^ 2` but fails the bosonic condition
for every `N > 1`. -/
def diagonalSubgroup (N : ℕ) : AddSubgroup (Charge N) where
  carrier := {x | x.1 = x.2}
  zero_mem' := rfl
  add_mem' := fun hx hy => by change _ + _ = _ + _; rw [hx, hy]
  neg_mem' := fun hx => by change -_ = -_; rw [hx]

theorem diagonalSubgroup_card (N : ℕ) : Nat.card (diagonalSubgroup N) = N ^ 2 := by
  let e : diagonalSubgroup N ≃ ChargeVector N :=
    { toFun := fun x => x.1.1
      invFun := fun v => ⟨(v, v), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl x.2)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  simp [ChargeVector, Nat.card_prod, Nat.card_zmod, pow_two]

/-- Counterexample showing cardinality `N ^ 2` does not imply bosonic: the diagonal subgroup
at `p = 2` has cardinality `4`, contains `((1, 0), (1, 0))` of spin exponent `1 ≠ 0`, and is
therefore not bosonic and not Lagrangian. -/
theorem diagonalSubgroup_two_not_bosonic :
    Nat.card (diagonalSubgroup 2) = 4 ∧
      (((1, 0), (1, 0)) : Charge 2) ∈ diagonalSubgroup 2 ∧
      spinExponent (((1, 0), (1, 0)) : Charge 2) ≠ 0 ∧
      ¬ Bosonic (diagonalSubgroup 2) ∧
      ¬ IsLagrangian 2 (diagonalSubgroup 2) := by
  have hcard : Nat.card (diagonalSubgroup 2) = 4 := by simpa using diagonalSubgroup_card 2
  have hmem : (((1, 0), (1, 0)) : Charge 2) ∈ diagonalSubgroup 2 := rfl
  have hspin : spinExponent (((1, 0), (1, 0)) : Charge 2) ≠ 0 := by simp [spinExponent, pairing]
  have hnotbos : ¬ Bosonic (diagonalSubgroup 2) := fun h => hspin (h _ hmem)
  exact ⟨hcard, hmem, hspin, hnotbos, fun h => hnotbos h.1⟩

end EverythingIsALie.GeneralizedSymmetries.RankTwoSymTFT
