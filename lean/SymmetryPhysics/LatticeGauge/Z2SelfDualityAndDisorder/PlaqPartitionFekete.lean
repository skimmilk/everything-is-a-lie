/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder.DualCouplingAndTorusPartition
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.D4FreeEnergyDensity

/-!
# General Plaquette-Set Partition Functions and 4D Supermultiplicativity (Fekete's Lemma)

Establishes the unconditional (`∀ β ≥ 0`, with no small-`β` or large-`β` restriction) existence of
the infinite-volume free-energy density `z2FreeEnergyAllBeta β` of 4D pure `ℤ₂` lattice gauge theory
via 4D block-tiling supermultiplicativity (Fekete's lemma):

1. `Z_plaq P β`: closed-surface partition function on any finite plaquette set `P ⊆ PlaqZ4`,
   agreeing identically with free-BC `Z4D L β` on `boxPlaqs L`, obeying exact spin-average
   representation `Z_plaq_eq_spin_avg`, translation invariance, monotonicity, supermultiplicativity
   `Z_plaq P₁ β * Z_plaq P₂ β ≤ Z_plaq (P₁ ∪ P₂) β` for disjoint `P₁, P₂`, and boundary-plaquette
   perturbation `Z_plaq P₂ β ≤ exp (β * |P₂ \ P₁|) * Z_plaq P₁ β` for `P₁ ⊆ P₂`.
2. `halfOpenBoxPlaqs M`: exact `6 * ∏ μ, M μ`-plaquette half-open 4D boxes tiling cleanly without
   overlap.
3. `z2FreeEnergyAllBeta β` and `tendsto_halfOpen_freeEnergy_all_beta`: for EVERY `β ≥ 0` and EVERY
   sequence of 4D box side lengths `LSeq k` with `∀ μ, LSeq k μ → ∞`,
   `Real.log (Z_plaq (halfOpenBoxPlaqs (LSeq k)) β) / (∏ μ, LSeq k μ) → z2FreeEnergyAllBeta β`.
-/

namespace SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder

open scoped BigOperators Classical
open Filter Topology
open SymmetryPhysics.LatticeGauge
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy

noncomputable section

/-! ### 1. Finite Plaquette-Set Partition Function `Z_plaq` and Basic Properties -/

lemma mem_closedSurfacesIn_iff {P S : Finset PlaqZ4} :
    S ∈ closedSurfacesIn P ↔ S ⊆ P ∧ IsClosedSurfaceZ4 S := by
  unfold closedSurfacesIn
  simp only [Finset.mem_filter, Finset.mem_powerset]

/-- Closed-surface `ℤ₂` gauge partition function on an arbitrary finite plaquette set `P ⊆ PlaqZ4`. -/
def Z_plaq (P : Finset PlaqZ4) (β : ℝ) : ℝ :=
  (Real.cosh β) ^ P.card * ∑ S ∈ closedSurfacesIn P, (Real.tanh β) ^ S.card

lemma Z_plaq_boxPlaqs_eq_Z4D (L : Fin 4 → ℕ) (β : ℝ) :
    Z_plaq (boxPlaqs L) β = Z4D L β := by
  apply Complex.ofReal_injective
  rw [Z4D_eq_cosh_mul_polymerZ, boxPolymers, ← closedSurfacesIn_sum_eq_polymerZ]
  simp [Z_plaq]

lemma tanh_nonneg_of_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ Real.tanh β := by
  rcases eq_or_lt_of_le hβ with rfl | hlt
  · simp
  · exact (tanh_pos_of_pos' hlt).le

lemma one_le_cosh_all (β : ℝ) : 1 ≤ Real.cosh β := by
  rw [Real.cosh_eq]
  have hprod : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [sq_nonneg (Real.exp β - 1), Real.exp_pos β, Real.exp_pos (-β)]

lemma empty_mem_closedSurfacesIn (P : Finset PlaqZ4) : (∅ : Finset PlaqZ4) ∈ closedSurfacesIn P :=
  mem_closedSurfacesIn_iff.mpr ⟨Finset.empty_subset P, fun _ => by simp [boundaryZ4]⟩

theorem Z_plaq_ge_one {β : ℝ} (hβ : 0 ≤ β) (P : Finset PlaqZ4) : 1 ≤ Z_plaq P β := by
  unfold Z_plaq
  have h1 : (1 : ℝ) ≤ (Real.cosh β) ^ P.card := one_le_pow₀ (one_le_cosh_all β)
  have h2 : (1 : ℝ) ≤ ∑ S ∈ closedSurfacesIn P, (Real.tanh β) ^ S.card := by
    have hle := Finset.single_le_sum (f := fun S : Finset PlaqZ4 => (Real.tanh β) ^ S.card)
      (fun S _ => pow_nonneg (tanh_nonneg_of_nonneg hβ) _) (empty_mem_closedSurfacesIn P)
    simpa using hle
  nlinarith

theorem Z_plaq_pos {β : ℝ} (hβ : 0 ≤ β) (P : Finset PlaqZ4) : 0 < Z_plaq P β :=
  lt_of_lt_of_le zero_lt_one (Z_plaq_ge_one hβ P)

theorem Z_plaq_le_exp {β : ℝ} (hβ : 0 ≤ β) (P : Finset PlaqZ4) :
    Z_plaq P β ≤ Real.exp (β * (P.card : ℝ)) := by
  unfold Z_plaq
  have ht0 := tanh_nonneg_of_nonneg hβ
  have hSub : closedSurfacesIn P ⊆ P.powerset := fun S hS =>
    Finset.mem_powerset.mpr (mem_closedSurfacesIn_iff.mp hS).1
  have hsum : (∑ S ∈ closedSurfacesIn P, (Real.tanh β) ^ S.card) ≤
      (1 + Real.tanh β) ^ P.card := by
    calc (∑ S ∈ closedSurfacesIn P, (Real.tanh β) ^ S.card)
        ≤ ∑ S ∈ P.powerset, (Real.tanh β) ^ S.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => pow_nonneg ht0 _
      _ = ∑ S ∈ P.powerset, ∏ _p ∈ S, Real.tanh β := by simp [Finset.prod_const]
      _ = ∏ _p ∈ P, (1 + Real.tanh β) := (Finset.prod_one_add (f := fun _ : PlaqZ4 => Real.tanh β) P).symm
      _ = (1 + Real.tanh β) ^ P.card := by simp [Finset.prod_const]
  have hce : Real.cosh β * (1 + Real.tanh β) = Real.exp β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
    have hcs : Real.cosh β + Real.sinh β = Real.exp β := Real.cosh_add_sinh β
    field_simp [hc]; linarith
  calc (Real.cosh β) ^ P.card * ∑ S ∈ closedSurfacesIn P, (Real.tanh β) ^ S.card
      ≤ (Real.cosh β) ^ P.card * (1 + Real.tanh β) ^ P.card :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg (Real.cosh_pos β).le _)
    _ = (Real.cosh β * (1 + Real.tanh β)) ^ P.card := (mul_pow _ _ _).symm
    _ = (Real.exp β) ^ P.card := by rw [hce]
    _ = Real.exp (β * (P.card : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem Z_plaq_mono {β : ℝ} (hβ : 0 ≤ β) {P₁ P₂ : Finset PlaqZ4} (hSub : P₁ ⊆ P₂) :
    Z_plaq P₁ β ≤ Z_plaq P₂ β := by
  unfold Z_plaq
  have hC : (Real.cosh β) ^ P₁.card ≤ (Real.cosh β) ^ P₂.card :=
    pow_le_pow_right₀ (one_le_cosh_all β) (Finset.card_le_card hSub)
  have hS : (∑ S ∈ closedSurfacesIn P₁, (Real.tanh β) ^ S.card) ≤
      ∑ S ∈ closedSurfacesIn P₂, (Real.tanh β) ^ S.card :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun S hS => mem_closedSurfacesIn_iff.mpr
        ⟨(mem_closedSurfacesIn_iff.mp hS).1.trans hSub, (mem_closedSurfacesIn_iff.mp hS).2⟩)
      fun _ _ _ => pow_nonneg (tanh_nonneg_of_nonneg hβ) _
  have hSnn : 0 ≤ ∑ S ∈ closedSurfacesIn P₁, (Real.tanh β) ^ S.card :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (tanh_nonneg_of_nonneg hβ) _
  exact mul_le_mul hC hS hSnn (pow_nonneg (Real.cosh_pos β).le _)

/-- Exact supermultiplicativity of `Z_plaq` on disjoint finite plaquette sets (`∀ β ≥ 0`). -/
theorem Z_plaq_supermult {β : ℝ} (hβ : 0 ≤ β) {P₁ P₂ : Finset PlaqZ4} (hDisj : Disjoint P₁ P₂) :
    Z_plaq P₁ β * Z_plaq P₂ β ≤ Z_plaq (P₁ ∪ P₂) β := by
  unfold Z_plaq
  have hC : (Real.cosh β) ^ P₁.card * (Real.cosh β) ^ P₂.card = (Real.cosh β) ^ (P₁ ∪ P₂).card := by
    rw [← pow_add, Finset.card_union_of_disjoint hDisj]
  have hProd : (∑ S₁ ∈ closedSurfacesIn P₁, (Real.tanh β) ^ S₁.card) *
      (∑ S₂ ∈ closedSurfacesIn P₂, (Real.tanh β) ^ S₂.card) ≤
      ∑ S ∈ closedSurfacesIn (P₁ ∪ P₂), (Real.tanh β) ^ S.card := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hInj : Set.InjOn (fun x : Finset PlaqZ4 × Finset PlaqZ4 => x.1 ∪ x.2)
        ↑(closedSurfacesIn P₁ ×ˢ closedSurfacesIn P₂) := by
      rintro ⟨A₁, A₂⟩ hA ⟨B₁, B₂⟩ hB hEq
      dsimp only at hEq
      have hA' := Finset.mem_product.mp hA
      have hB' := Finset.mem_product.mp hB
      have hA1 : A₁ ⊆ P₁ := (mem_closedSurfacesIn_iff.mp hA'.1).1
      have hA2 : A₂ ⊆ P₂ := (mem_closedSurfacesIn_iff.mp hA'.2).1
      have hB1 : B₁ ⊆ P₁ := (mem_closedSurfacesIn_iff.mp hB'.1).1
      have hB2 : B₂ ⊆ P₂ := (mem_closedSurfacesIn_iff.mp hB'.2).1
      have h1 : A₁ = B₁ := by
        ext p; constructor
        · intro hp; have : p ∈ B₁ ∪ B₂ := hEq ▸ Finset.mem_union_left A₂ hp
          exact (Finset.mem_union.mp this).resolve_right fun h => Finset.disjoint_left.mp hDisj (hA1 hp) (hB2 h)
        · intro hp; have : p ∈ A₁ ∪ A₂ := hEq.symm ▸ Finset.mem_union_left B₂ hp
          exact (Finset.mem_union.mp this).resolve_right fun h => Finset.disjoint_left.mp hDisj (hB1 hp) (hA2 h)
      have h2 : A₂ = B₂ := by
        ext p; constructor
        · intro hp; have : p ∈ B₁ ∪ B₂ := hEq ▸ Finset.mem_union_right A₁ hp
          exact (Finset.mem_union.mp this).resolve_left fun h => Finset.disjoint_left.mp hDisj (hB1 h) (hA2 hp)
        · intro hp; have : p ∈ A₁ ∪ A₂ := hEq.symm ▸ Finset.mem_union_right B₁ hp
          exact (Finset.mem_union.mp this).resolve_left fun h => Finset.disjoint_left.mp hDisj (hA1 h) (hB2 hp)
      exact Prod.ext h1 h2
    have hVal : (∑ x ∈ closedSurfacesIn P₁ ×ˢ closedSurfacesIn P₂,
        (Real.tanh β) ^ x.1.card * (Real.tanh β) ^ x.2.card) =
        ∑ S ∈ (closedSurfacesIn P₁ ×ˢ closedSurfacesIn P₂).image (fun x => x.1 ∪ x.2),
          (Real.tanh β) ^ S.card := by
      rw [Finset.sum_image hInj]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_product.mp hx
      have h1 : x.1 ⊆ P₁ := (mem_closedSurfacesIn_iff.mp hx'.1).1
      have h2 : x.2 ⊆ P₂ := (mem_closedSurfacesIn_iff.mp hx'.2).1
      rw [← pow_add, Finset.card_union_of_disjoint (hDisj.mono h1 h2)]
    rw [hVal]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => pow_nonneg (tanh_nonneg_of_nonneg hβ) _
    rcases Finset.mem_image.mp hS with ⟨⟨A, B⟩, hAB, rfl⟩
    have hAB' := Finset.mem_product.mp hAB
    have hA := mem_closedSurfacesIn_iff.mp hAB'.1
    have hB := mem_closedSurfacesIn_iff.mp hAB'.2
    refine mem_closedSurfacesIn_iff.mpr ⟨Finset.union_subset_union hA.1 hB.1, fun e => ?_⟩
    rw [boundaryZ4_disjoint_union (hDisj.mono hA.1 hB.1), hA.2 e, hB.2 e, add_zero]
  calc (Real.cosh β) ^ P₁.card * (∑ S₁ ∈ closedSurfacesIn P₁, (Real.tanh β) ^ S₁.card) *
        ((Real.cosh β) ^ P₂.card * (∑ S₂ ∈ closedSurfacesIn P₂, (Real.tanh β) ^ S₂.card))
      = ((Real.cosh β) ^ P₁.card * (Real.cosh β) ^ P₂.card) *
        ((∑ S₁ ∈ closedSurfacesIn P₁, (Real.tanh β) ^ S₁.card) *
          (∑ S₂ ∈ closedSurfacesIn P₂, (Real.tanh β) ^ S₂.card)) := by ring
    _ ≤ (Real.cosh β) ^ (P₁ ∪ P₂).card * ∑ S ∈ closedSurfacesIn (P₁ ∪ P₂), (Real.tanh β) ^ S.card := by
        rw [hC]; exact mul_le_mul_of_nonneg_left hProd (pow_nonneg (Real.cosh_pos β).le _)

/-- Iterated supermultiplicativity on pairwise disjoint finite plaquette sets. -/
theorem prod_Z_plaq_le_biUnion {ι : Type*} [DecidableEq ι] {β : ℝ} (hβ : 0 ≤ β)
    (s : Finset ι) (f : ι → Finset PlaqZ4) (hDisj : (s : Set ι).PairwiseDisjoint f) :
    ∏ i ∈ s, Z_plaq (f i) β ≤ Z_plaq (s.biUnion f) β := by
  induction s using Finset.induction_on with
  | empty => simp [Z_plaq_ge_one hβ]
  | insert a t hat ih =>
    have hDt : Disjoint (f a) (t.biUnion f) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨b, hb, hpb⟩
        exact Finset.disjoint_left.mp
          (hDisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb) (fun h => hat (h ▸ hb))) h1 hpb
    have hPt : (t : Set ι).PairwiseDisjoint f := fun x hx y hy hxy =>
      hDisj (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hxy
    rw [Finset.prod_insert hat, Finset.biUnion_insert]
    exact (mul_le_mul_of_nonneg_left (ih hPt) (Z_plaq_pos hβ (f a)).le).trans
      (Z_plaq_supermult hβ hDt)

/-- Exact translation invariance of `Z_plaq` under `ℤ⁴` shifts. -/
theorem Z_plaq_shift (w : SiteZ4) (P : Finset PlaqZ4) (β : ℝ) :
    Z_plaq (P.map (shiftPlaqZ4 w)) β = Z_plaq P β := by
  unfold Z_plaq; rw [Finset.card_map]; congr 1
  have hShiftCl : ∀ S : Finset PlaqZ4, IsClosedSurfaceZ4 (S.map (shiftPlaqZ4 w)) ↔ IsClosedSurfaceZ4 S := fun S => by
    have hB : ∀ e : LinkZ4, boundaryZ4 (S.map (shiftPlaqZ4 w)) (shiftLinkZ4 w e) = boundaryZ4 S e := fun e => by
      rw [boundaryZ4, boundaryZ4, Finset.sum_map]
      exact Finset.sum_congr rfl fun p _ => by simp only [shiftPlaqZ4_edges, Finset.mem_map']
    constructor
    · intro h e; rw [← hB e]; exact h (shiftLinkZ4 w e)
    · intro h e
      let e' : LinkZ4 := (e.1, fun ρ => e.2 ρ - w ρ)
      have heq : shiftLinkZ4 w e' = e := Prod.ext rfl (funext fun ρ => by simp [shiftLinkZ4_apply, shiftSiteZ4, e'])
      rw [← heq, hB e']; exact h e'
  refine (Finset.sum_bij (fun S _ => S.map (shiftPlaqZ4 w)) ?_ ?_ ?_ (fun S _ => by rw [Finset.card_map])).symm
  · intro S hS; rcases mem_closedSurfacesIn_iff.mp hS with ⟨hSub, hCl⟩
    exact mem_closedSurfacesIn_iff.mpr ⟨Finset.map_subset_map.mpr hSub, (hShiftCl S).mpr hCl⟩
  · intro S₁ _ S₂ _ hEq; exact Finset.map_injective (shiftPlaqZ4 w) hEq
  · intro T hT; rcases mem_closedSurfacesIn_iff.mp hT with ⟨hSub, hCl⟩
    let S : Finset PlaqZ4 := P.filter fun p => shiftPlaqZ4 w p ∈ T
    have hMap : S.map (shiftPlaqZ4 w) = T := by
      ext q; simp only [S, Finset.mem_map, Finset.mem_filter]
      exact ⟨fun ⟨p, ⟨_, hq⟩, hEq⟩ => hEq ▸ hq, fun hq => by
        rcases Finset.mem_map.mp (hSub hq) with ⟨p, hp, rfl⟩
        exact ⟨p, ⟨hp, hq⟩, rfl⟩⟩
    exact ⟨S, mem_closedSurfacesIn_iff.mpr ⟨Finset.filter_subset _ P, (hShiftCl S).mp (hMap.symm ▸ hCl)⟩, hMap⟩

/-! ### 2. Exact Spin-Average Representation & Boundary-Plaquette Perturbation Bound -/

private lemma sum_z2Spin_dot_finset {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ZMod 2) :
    ∑ a : ι → ZMod 2, z2Spin (∑ i : ι, u i * a i) =
      if u = 0 then (2 : ℝ) ^ Fintype.card ι else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, z2Spin_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte,
      Nat.cast_pow, Nat.cast_ofNat]
  · rw [if_neg hu]
    rcases Function.ne_iff.mp hu with ⟨i₀, hi₀⟩
    have hui : u i₀ = 1 := (z2_cases (u i₀)).resolve_left hi₀
    let δ : ι → ZMod 2 := Pi.single (M := fun _ => ZMod 2) i₀ 1
    let S := ∑ a : ι → ZMod 2, z2Spin (∑ i : ι, u i * a i)
    have hneg : S = -S := by
      calc S = ∑ a : ι → ZMod 2, z2Spin (∑ i : ι, u i * (a + δ) i) :=
            (Fintype.sum_equiv (Equiv.addRight δ) _ _ fun _ => rfl).symm
        _ = ∑ a : ι → ZMod 2, -z2Spin (∑ i : ι, u i * a i) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hsum : (∑ i : ι, u i * (a + δ) i) = (∑ i : ι, u i * a i) + 1 := by
              simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; congr 1
              rw [Finset.sum_eq_single i₀]
              · simp [δ, hui]
              · intro i _ hi; simp [δ, Pi.single_eq_of_ne hi]
              · intro hm; exact absurd (Finset.mem_univ i₀) hm
            rw [hsum, z2Spin_add, z2Spin_one]; ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith

/-- Exact spin-average representation of `Z_plaq P β` on any finite link set `E` containing all
edges of `P`. -/
theorem Z_plaq_eq_spin_avg {P : Finset PlaqZ4} {E : Finset LinkZ4}
    (hE : ∀ p ∈ P, plaqEdgesZ4 p ⊆ E) (β : ℝ) :
    Z_plaq P β = (1 / (2 : ℝ) ^ E.card) *
      ∑ U : { e : LinkZ4 // e ∈ E } → ZMod 2,
        ∏ p ∈ P, Real.exp (β * z2Spin (∑ e ∈ plaqEdgesZ4 p, if he : e ∈ E then U ⟨e, he⟩ else 0)) := by
  have hprod : ∀ U : { e : LinkZ4 // e ∈ E } → ZMod 2,
      (∏ p ∈ P, Real.exp (β * z2Spin (∑ e ∈ plaqEdgesZ4 p, if he : e ∈ E then U ⟨e, he⟩ else 0))) =
        (Real.cosh β) ^ P.card * ∑ S ∈ P.powerset,
          (Real.tanh β) ^ S.card * z2Spin (∑ e : { e : LinkZ4 // e ∈ E }, boundaryZ4 S e.1 * U e) := fun U => by
    simp_rw [exp_z2Spin_char_all]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    let g : PlaqZ4 → ZMod 2 → ℝ := fun p s =>
      (if s = 1 then Real.tanh β else 1) * z2Spin (s * ∑ e ∈ plaqEdgesZ4 p, if he : e ∈ E then U ⟨e, he⟩ else 0)
    change (∏ p ∈ P, ∑ s : ZMod 2, g p s) = _
    rw [Finset.prod_sum]
    let toS : ((p : PlaqZ4) → p ∈ P → ZMod 2) → Finset PlaqZ4 :=
      fun f => P.filter fun p => ∃ hp : p ∈ P, f p hp = 1
    refine Finset.sum_bij (fun f _ => toS f) ?_ ?_ ?_ ?_
    · intro f _; exact Finset.mem_powerset.mpr (Finset.filter_subset _ P)
    · intro f₁ _ f₂ _ hEq; ext p hp
      have hmem : p ∈ toS f₁ ↔ p ∈ toS f₂ := by rw [hEq]
      simp only [toS, Finset.mem_filter] at hmem
      have h12 : f₁ p hp = 1 ↔ f₂ p hp = 1 :=
        ⟨fun h => (hmem.mp ⟨hp, hp, h⟩).2.2, fun h => (hmem.mpr ⟨hp, hp, h⟩).2.2⟩
      rcases z2_cases (f₁ p hp) with h1 | h1 <;> rcases z2_cases (f₂ p hp) with h2 | h2
      · rw [h1, h2]
      · exfalso; exact absurd (h12.mpr h2) (by rw [h1]; decide)
      · exfalso; exact absurd (h12.mp h1) (by rw [h2]; decide)
      · rw [h1, h2]
    · intro S hS; have hSP := Finset.mem_powerset.mp hS
      refine ⟨fun p _ => if p ∈ S then 1 else 0, Finset.mem_pi.mpr fun _ _ => Finset.mem_univ _, ?_⟩
      ext p; simp only [toS, Finset.mem_filter]
      exact ⟨fun ⟨_, _, h1⟩ => by by_contra h; simp [h] at h1, fun hp => ⟨hSP hp, hSP hp, by simp [hp]⟩⟩
    · intro f _
      set S := toS f
      have h1 : (∏ p ∈ P.attach, g p.1 (f p.1 p.2)) =
          (∏ p ∈ P.attach, if f p.1 p.2 = 1 then Real.tanh β else 1) *
          (∏ p ∈ P.attach, z2Spin (f p.1 p.2 * ∑ e ∈ plaqEdgesZ4 p.1, if he : e ∈ E then U ⟨e, he⟩ else 0)) :=
        Finset.prod_mul_distrib
      change (∏ p ∈ P.attach, g p.1 (f p.1 p.2)) = _
      rw [h1]
      have hA : (∏ p ∈ P.attach, if f p.1 p.2 = 1 then Real.tanh β else 1) = (Real.tanh β) ^ S.card := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 1; refine Finset.card_bij (fun p _ => p.1)
          (fun p hp => Finset.mem_filter.mpr ⟨p.2, p.2, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hp).2.2⟩, rfl⟩)
      have hB : (∏ p ∈ P.attach, z2Spin (f p.1 p.2 * ∑ e ∈ plaqEdgesZ4 p.1, if he : e ∈ E then U ⟨e, he⟩ else 0)) =
          z2Spin (∑ e : { e : LinkZ4 // e ∈ E }, boundaryZ4 S e.1 * U e) := by
        rw [← z2Spin_sum]; congr 1
        have hLHS : (∑ p ∈ P.attach, f p.1 p.2 * ∑ e ∈ plaqEdgesZ4 p.1, if he : e ∈ E then U ⟨e, he⟩ else 0) =
            ∑ p ∈ S, ∑ e : { e : LinkZ4 // e ∈ E }, (if e.1 ∈ plaqEdgesZ4 p then (1 : ZMod 2) else 0) * U e := by
          have hFilt : (∑ p ∈ P.attach, f p.1 p.2 * ∑ e ∈ plaqEdgesZ4 p.1, if he : e ∈ E then U ⟨e, he⟩ else 0) =
              ∑ p ∈ P.attach.filter (fun p => f p.1 p.2 = 1),
                ∑ e ∈ plaqEdgesZ4 p.1, if he : e ∈ E then U ⟨e, he⟩ else 0 := by
            rw [← Finset.sum_subset (Finset.filter_subset (fun p : { p // p ∈ P } => f p.1 p.2 = 1) P.attach)]
            · refine Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2, one_mul]
            · intro p _ hp; simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hp
              rw [(z2_cases (f p.1 p.2)).resolve_right hp, zero_mul]
          rw [hFilt]
          refine Finset.sum_bij (fun p _ => p.1)
            (fun p hp => Finset.mem_filter.mpr ⟨p.2, p.2, (Finset.mem_filter.mp hp).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hp).2.2⟩, rfl⟩)
            (fun p _ => ?_)
          simp_rw [ite_mul, one_mul, zero_mul]
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun e he => ⟨e, hE p.1 p.2 he⟩)
            (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun e he => ⟨e.1, (Finset.mem_filter.mp he).2, Subtype.ext rfl⟩)
            (fun e he => by simp [hE p.1 p.2 he])
        rw [hLHS, Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => by rw [boundaryZ4, Finset.sum_mul]
      rw [hA, hB]
  simp_rw [hprod, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ S ∈ P.powerset,
      (∑ U : { e : LinkZ4 // e ∈ E } → ZMod 2,
          (Real.tanh β) ^ S.card * z2Spin (∑ e : { e : LinkZ4 // e ∈ E }, boundaryZ4 S e.1 * U e)) =
        if IsClosedSurfaceZ4 S then (2 : ℝ) ^ E.card * (Real.tanh β) ^ S.card else 0 := fun S hS => by
    rw [← Finset.mul_sum, sum_z2Spin_dot_finset, Fintype.card_coe]
    have hiff : (fun e : { e : LinkZ4 // e ∈ E } => boundaryZ4 S e.1) = 0 ↔ IsClosedSurfaceZ4 S := by
      constructor
      · intro h e
        by_cases he : e ∈ E
        · exact congrFun h ⟨e, he⟩
        · exact Finset.sum_eq_zero fun p hp => if_neg fun hmem => he (hE p (Finset.mem_powerset.mp hS hp) hmem)
      · intro h; ext ⟨e, _⟩; exact h e
    by_cases hCl : IsClosedSurfaceZ4 S
    · rw [if_pos (hiff.mpr hCl), if_pos hCl, mul_comm]
    · rw [if_neg (mt hiff.mp hCl), if_neg hCl, mul_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum]
  have hFiltEq : P.powerset.filter IsClosedSurfaceZ4 = closedSurfacesIn P := by
    ext S; rw [Finset.mem_filter, Finset.mem_powerset, mem_closedSurfacesIn_iff]
  rw [hFiltEq]
  have h2ne : (2 : ℝ) ^ E.card ≠ 0 := by positivity
  unfold Z_plaq
  field_simp [h2ne]

/-- **Boundary-Plaquette Perturbation Bound (`∀ β ≥ 0`, `P₁ ⊆ P₂`):**
adding plaquettes `P₂ \ P₁` increases `Z_plaq` by at most `exp (β * |P₂ \ P₁|)`. -/
theorem Z_plaq_le_exp_mul_sub {β : ℝ} (hβ : 0 ≤ β) {P₁ P₂ : Finset PlaqZ4} (hSub : P₁ ⊆ P₂) :
    Z_plaq P₂ β ≤ Real.exp (β * ((P₂ \ P₁).card : ℝ)) * Z_plaq P₁ β := by
  set E := P₂.biUnion plaqEdgesZ4
  have hE2 : ∀ p ∈ P₂, plaqEdgesZ4 p ⊆ E := fun p hp => Finset.subset_biUnion_of_mem plaqEdgesZ4 hp
  have hE1 : ∀ p ∈ P₁, plaqEdgesZ4 p ⊆ E := fun p hp => hE2 p (hSub hp)
  rw [Z_plaq_eq_spin_avg hE2 β, Z_plaq_eq_spin_avg hE1 β, mul_left_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ E.card by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun U _ => ?_
  rw [← Finset.prod_sdiff hSub]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have h1 : ∀ p ∈ P₂ \ P₁, Real.exp (β * z2Spin (∑ e ∈ plaqEdgesZ4 p, if he : e ∈ E then U ⟨e, he⟩ else 0)) ≤
      Real.exp β := fun p _ => Real.exp_le_exp.mpr (by
    have hs : z2Spin (∑ e ∈ plaqEdgesZ4 p, if he : e ∈ E then U ⟨e, he⟩ else 0) ≤ 1 := by
      rcases z2_cases (∑ e ∈ plaqEdgesZ4 p, if he : e ∈ E then U ⟨e, he⟩ else 0) with h | h <;>
        simp [z2Spin, h]
    nlinarith)
  calc (∏ p ∈ P₂ \ P₁, Real.exp (β * z2Spin (∑ e ∈ plaqEdgesZ4 p, if he : e ∈ E then U ⟨e, he⟩ else 0)))
      ≤ ∏ _p ∈ P₂ \ P₁, Real.exp β := Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) h1
    _ = Real.exp (β * ((P₂ \ P₁).card : ℝ)) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring

/-! ### 3. Half-Open Boxes and 4D Supermultiplicativity Limit (Fekete's Lemma, `∀ β ≥ 0`) -/

/-- Exact embedding of `DirPair4 × (∀ μ, Fin (M μ))` into `PlaqZ4`. -/
def halfOpenPlaqEmb (M : Fin 4 → ℕ) : (DirPair4 × (∀ μ : Fin 4, Fin (M μ))) ↪ PlaqZ4 where
  toFun x := (x.1, fun μ => ((x.2 μ).val : ℤ))
  inj' x y h := by
    refine Prod.ext (congrArg (Prod.fst : PlaqZ4 → DirPair4) h) (funext fun μ => Fin.ext ?_)
    exact Int.ofNat.inj (congrFun (congrArg (Prod.snd : PlaqZ4 → SiteZ4) h) μ)

@[simp] lemma halfOpenPlaqEmb_apply (M : Fin 4 → ℕ) (x : DirPair4 × (∀ μ : Fin 4, Fin (M μ))) :
    halfOpenPlaqEmb M x = (x.1, fun μ => ((x.2 μ).val : ℤ)) := rfl

/-- Half-open 4D box plaquettes `[0, M₀) × [0, M₁) × [0, M₂) × [0, M₃)` (`6 * ∏ μ, M μ` plaquettes). -/
def halfOpenBoxPlaqs (M : Fin 4 → ℕ) : Finset PlaqZ4 :=
  (Finset.univ : Finset (DirPair4 × (∀ μ : Fin 4, Fin (M μ)))).map (halfOpenPlaqEmb M)

lemma card_halfOpenBoxPlaqs (M : Fin 4 → ℕ) :
    (halfOpenBoxPlaqs M).card = 6 * ∏ μ : Fin 4, M μ := by
  have hDir : Fintype.card DirPair4 = 6 := by decide
  simp [halfOpenBoxPlaqs, Fintype.card_pi, hDir]

lemma mem_halfOpenBoxPlaqs_iff {M : Fin 4 → ℕ} {p : PlaqZ4} :
    p ∈ halfOpenBoxPlaqs M ↔ ∀ μ : Fin 4, 0 ≤ p.2 μ ∧ p.2 μ < (M μ : ℤ) := by
  simp only [halfOpenBoxPlaqs, Finset.mem_map, Finset.mem_univ, true_and, halfOpenPlaqEmb_apply]
  constructor
  · rintro ⟨⟨d, v⟩, rfl⟩ μ
    exact ⟨Int.natCast_nonneg _, show ((v μ).val : ℤ) < (M μ : ℤ) by have := (v μ).isLt; omega⟩
  · intro h
    refine ⟨(p.1, fun μ => ⟨(p.2 μ).toNat, by have := h μ; omega⟩), ?_⟩
    exact Prod.ext rfl (funext fun μ => show (((p.2 μ).toNat : ℕ) : ℤ) = p.2 μ by have := (h μ).1; omega)

lemma halfOpenBoxPlaqs_subset_boxPlaqs (M : Fin 4 → ℕ) :
    halfOpenBoxPlaqs M ⊆ boxPlaqs M := fun p hp => by
  have h := mem_halfOpenBoxPlaqs_iff.mp hp
  exact mem_boxPlaqs_iff.mpr ⟨fun μ => (h μ).1, fun μ => (h μ).2.le, (h _).2, (h _).2⟩

/-- Unconditional infinite-volume per-site free-energy density of 4D pure `ℤ₂` lattice gauge theory
for every `β ≥ 0` (defined as the 4D supermultiplicative supremum over all half-open 4D boxes). -/
def z2FreeEnergyAllBeta (β : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ M : Fin 4 → ℕ, (∀ μ, 1 ≤ M μ) ∧
    r = Real.log (Z_plaq (halfOpenBoxPlaqs M) β) / (∏ μ : Fin 4, (M μ : ℝ)) }

/-- **4D Fekete's Lemma (`∀ β ≥ 0`):** along ANY growing sequence of 4D box dimensions
`LSeq : ℕ → (Fin 4 → ℕ)` with `∀ μ, LSeq k μ → ∞`, the half-open box free-energy density converges
to `z2FreeEnergyAllBeta β`. -/
theorem tendsto_halfOpen_freeEnergy_all_beta {β : ℝ} (hβ : 0 ≤ β)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ μ : Fin 4, Tendsto (fun k => LSeq k μ) atTop atTop) :
    Tendsto (fun k => Real.log (Z_plaq (halfOpenBoxPlaqs (LSeq k)) β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
      atTop (nhds (z2FreeEnergyAllBeta β)) := by
  set S : Set ℝ := { r : ℝ | ∃ M : Fin 4 → ℕ, (∀ μ, 1 ≤ M μ) ∧
    r = Real.log (Z_plaq (halfOpenBoxPlaqs M) β) / (∏ μ : Fin 4, (M μ : ℝ)) }
  have hNe : S.Nonempty := ⟨_, fun _ => 1, fun _ => le_rfl, rfl⟩
  have hBdd : BddAbove S := by
    refine ⟨6 * β, ?_⟩
    rintro r ⟨M, hM, rfl⟩
    have hVpos : (0 : ℝ) < ∏ μ : Fin 4, (M μ : ℝ) :=
      Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (hM μ)
    rw [div_le_iff₀ hVpos]
    have hle := Real.log_le_log (Z_plaq_pos hβ _) (Z_plaq_le_exp hβ (halfOpenBoxPlaqs M))
    rw [Real.log_exp, card_halfOpenBoxPlaqs, Nat.cast_mul, Nat.cast_prod, Nat.cast_ofNat] at hle
    linarith
  have hTile : ∀ (M L : Fin 4 → ℕ), (∀ μ, 1 ≤ M μ) → (∀ μ, M μ ≤ L μ) →
      (∏ μ : Fin 4, (((L μ / M μ) * M μ : ℕ) : ℝ)) / (∏ μ : Fin 4, (L μ : ℝ)) *
        (Real.log (Z_plaq (halfOpenBoxPlaqs M) β) / (∏ μ : Fin 4, (M μ : ℝ))) ≤
      Real.log (Z_plaq (halfOpenBoxPlaqs L) β) / (∏ μ : Fin 4, (L μ : ℝ)) := fun M L hM hML => by
    let q : Fin 4 → ℕ := fun μ => L μ / M μ
    let w : (∀ μ : Fin 4, Fin (q μ)) → SiteZ4 := fun c μ => ((c μ).val : ℤ) * (M μ : ℤ)
    let tile : (∀ μ : Fin 4, Fin (q μ)) → Finset PlaqZ4 := fun c => (halfOpenBoxPlaqs M).map (shiftPlaqZ4 (w c))
    have hDisj : ((Finset.univ : Finset (∀ μ, Fin (q μ))) : Set _).PairwiseDisjoint tile := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne (funext fun μ => Fin.ext ?_)
      rcases Finset.mem_map.mp hp1 with ⟨p₁, hp₁, h1⟩
      rcases Finset.mem_map.mp hp2 with ⟨p₂, hp₂, h2⟩
      have hB1 := mem_halfOpenBoxPlaqs_iff.mp hp₁ μ
      have hB2 := mem_halfOpenBoxPlaqs_iff.mp hp₂ μ
      have hEqμ : p₁.2 μ + w c₁ μ = p₂.2 μ + w c₂ μ := by
        have := congrFun (congrArg Prod.snd (h1.trans h2.symm)) μ
        simpa [shiftPlaqZ4_apply, shiftSiteZ4] using this
      dsimp only [w] at hEqμ
      have hMpos : (0 : ℤ) < (M μ : ℤ) := by have := hM μ; omega
      by_contra hneμ
      rcases lt_or_gt_of_ne hneμ with hlt | hgt
      · have h1le : (((c₁ μ).val : ℤ) + 1) * (M μ : ℤ) ≤ ((c₂ μ).val : ℤ) * (M μ : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) hMpos.le
        linarith
      · have h2le : (((c₂ μ).val : ℤ) + 1) * (M μ : ℤ) ≤ ((c₁ μ).val : ℤ) * (M μ : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) hMpos.le
        linarith
    have hSub : (Finset.univ.biUnion tile) ⊆ halfOpenBoxPlaqs L := fun p hp => by
      rcases Finset.mem_biUnion.mp hp with ⟨c, _, hpc⟩
      rcases Finset.mem_map.mp hpc with ⟨p₀, hp₀, rfl⟩
      refine mem_halfOpenBoxPlaqs_iff.mpr fun μ => ?_
      have h0 := mem_halfOpenBoxPlaqs_iff.mp hp₀ μ
      have hc : (c μ).val + 1 ≤ q μ := (c μ).isLt
      have hmul : ((c μ).val + 1) * M μ ≤ L μ :=
        (Nat.mul_le_mul_right (M μ) hc).trans (Nat.div_mul_le_self (L μ) (M μ))
      simp only [shiftPlaqZ4_apply, shiftSiteZ4, w]
      constructor
      · have h01 := h0.1
        have hnn : (0 : ℤ) ≤ ((c μ).val : ℤ) * (M μ : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        linarith
      · have hmulZ : (((c μ).val : ℤ) + 1) * (M μ : ℤ) ≤ (L μ : ℤ) := by exact_mod_cast hmul
        linarith
    have hPow : (Z_plaq (halfOpenBoxPlaqs M) β) ^ (∏ μ : Fin 4, q μ) ≤ Z_plaq (halfOpenBoxPlaqs L) β := by
      calc (Z_plaq (halfOpenBoxPlaqs M) β) ^ (∏ μ : Fin 4, q μ)
          = ∏ c : (∀ μ : Fin 4, Fin (q μ)), Z_plaq (tile c) β := by
              simp_rw [tile, Z_plaq_shift, Finset.prod_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin]
        _ ≤ Z_plaq (Finset.univ.biUnion tile) β := prod_Z_plaq_le_biUnion hβ _ tile hDisj
        _ ≤ Z_plaq (halfOpenBoxPlaqs L) β := Z_plaq_mono hβ hSub
    have hLog := Real.log_le_log (pow_pos (Z_plaq_pos hβ _) _) hPow
    rw [Real.log_pow, Nat.cast_prod] at hLog
    have hVMPos : (0 : ℝ) < ∏ μ : Fin 4, (M μ : ℝ) := Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (hM μ)
    have hVLPos : (0 : ℝ) < ∏ μ : Fin 4, (L μ : ℝ) :=
      Finset.prod_pos fun μ _ => Nat.cast_pos.mpr (lt_of_lt_of_le (hM μ) (hML μ))
    have hProdSplit : (∏ μ : Fin 4, (((q μ * M μ : ℕ) : ℝ))) =
        (∏ μ : Fin 4, (q μ : ℝ)) * (∏ μ : Fin 4, (M μ : ℝ)) := by
      simp_rw [Nat.cast_mul]; exact Finset.prod_mul_distrib
    have hAlg : (((∏ μ : Fin 4, (q μ : ℝ)) * ∏ μ : Fin 4, (M μ : ℝ)) / ∏ μ : Fin 4, (L μ : ℝ)) *
        (Real.log (Z_plaq (halfOpenBoxPlaqs M) β) / ∏ μ : Fin 4, (M μ : ℝ)) =
        (∏ μ : Fin 4, (q μ : ℝ)) * Real.log (Z_plaq (halfOpenBoxPlaqs M) β) / ∏ μ : Fin 4, (L μ : ℝ) := by
      field_simp [hVMPos.ne', hVLPos.ne']
    rw [hProdSplit, hAlg]
    exact div_le_div_of_nonneg_right hLog hVLPos.le
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨r₀, ⟨M, hM, rfl⟩, hr₀⟩ := exists_lt_of_lt_csSup hNe (by linarith : z2FreeEnergyAllBeta β - ε / 2 < z2FreeEnergyAllBeta β)
  have hRatioOne : Tendsto (fun k =>
      (∏ μ : Fin 4, (((LSeq k μ / M μ) * M μ : ℕ) : ℝ)) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) atTop (nhds 1) := by
    have hCoord : ∀ μ : Fin 4,
        Tendsto (fun k => (((LSeq k μ / M μ) * M μ : ℕ) : ℝ) / (LSeq k μ : ℝ)) atTop (nhds 1) := fun μ => by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun k => 1 - (M μ : ℝ) / (LSeq k μ : ℝ)) (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
      · have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (M μ : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp (hGrow μ)))
        simpa only [sub_zero, Function.comp_apply] using h1
      · filter_upwards [(hGrow μ).eventually_ge_atTop 1] with k hk
        have hLkPos : (0 : ℝ) < (LSeq k μ : ℝ) := Nat.cast_pos.mpr hk
        have hRem : LSeq k μ ≤ (LSeq k μ / M μ) * M μ + M μ := by
          have := Nat.div_add_mod (LSeq k μ) (M μ)
          have hmod : LSeq k μ % M μ < M μ := Nat.mod_lt _ (hM μ)
          rw [mul_comm]; omega
        have hRemR : (LSeq k μ : ℝ) ≤ (((LSeq k μ / M μ) * M μ : ℕ) : ℝ) + (M μ : ℝ) := by exact_mod_cast hRem
        rw [sub_le_iff_le_add, ← add_div, one_le_div hLkPos]; exact hRemR
      · filter_upwards [(hGrow μ).eventually_ge_atTop 1] with k hk
        rw [div_le_one (Nat.cast_pos.mpr hk)]
        exact_mod_cast Nat.div_mul_le_self (LSeq k μ) (M μ)
    have hP : Tendsto (fun k => ∏ μ : Fin 4, ((((LSeq k μ / M μ) * M μ : ℕ) : ℝ) / (LSeq k μ : ℝ))) atTop (nhds 1) := by
      simpa only [Finset.prod_const_one] using tendsto_finsetProd (Finset.univ : Finset (Fin 4)) fun μ _ => hCoord μ
    exact hP.congr fun k => by rw [Finset.prod_div_distrib]
  have hProdLim : Tendsto (fun k =>
      ((∏ μ : Fin 4, (((LSeq k μ / M μ) * M μ : ℕ) : ℝ)) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) *
        (Real.log (Z_plaq (halfOpenBoxPlaqs M) β) / (∏ μ : Fin 4, (M μ : ℝ))))
      atTop (nhds (Real.log (Z_plaq (halfOpenBoxPlaqs M) β) / (∏ μ : Fin 4, (M μ : ℝ)))) := by
    simpa only [one_mul] using hRatioOne.mul_const _
  have hEvM : ∀ᶠ k in atTop, ∀ μ : Fin 4, M μ ≤ LSeq k μ := by
    have h0 := (hGrow 0).eventually_ge_atTop (M 0)
    have h1 := (hGrow 1).eventually_ge_atTop (M 1)
    have h2 := (hGrow 2).eventually_ge_atTop (M 2)
    have h3 := (hGrow 3).eventually_ge_atTop (M 3)
    filter_upwards [h0, h1, h2, h3] with k c0 c1 c2 c3 μ
    fin_cases μ <;> assumption
  have hEvClose : ∀ᶠ k in atTop,
      z2FreeEnergyAllBeta β - ε <
        ((∏ μ : Fin 4, (((LSeq k μ / M μ) * M μ : ℕ) : ℝ)) / (∏ μ : Fin 4, (LSeq k μ : ℝ))) *
          (Real.log (Z_plaq (halfOpenBoxPlaqs M) β) / (∏ μ : Fin 4, (M μ : ℝ))) :=
    hProdLim.eventually (lt_mem_nhds (by linarith))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hEvM.and hEvClose)
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hML, hLow⟩ := hK k hk
  have hGe := hTile M (LSeq k) hM hML
  have hLe : Real.log (Z_plaq (halfOpenBoxPlaqs (LSeq k)) β) / (∏ μ : Fin 4, (LSeq k μ : ℝ)) ≤
      z2FreeEnergyAllBeta β :=
    le_csSup hBdd ⟨LSeq k, fun μ => le_trans (hM μ) (hML μ), rfl⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end
end SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder
