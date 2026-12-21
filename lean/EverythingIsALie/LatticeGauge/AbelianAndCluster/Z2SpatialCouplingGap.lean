/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D4AreaLaw

/-!
# 4D `ℤ₂` Wegner Lattice Gauge Theory: Volume-Uniform Spatial-Coupling Mass-Gap Bound

Proves **volume-uniform strong-coupling exponential decay of connected spatial plaquette–plaquette
correlations** at nonzero isotropic coupling `β > 0` on the coupled 4D Euclidean `ℤ₂` Wegner lattice
gauge theory (`LatticeZ2D4AreaLaw.lean`), via exact character ratios, duplicate-lattice switching
cancellation (`swapComp1`), minimal temporal cluster length (`Δt ≤ K.card`), bulk-cancelling
Klarner–Peierls cluster bounds (`connPlaqCorr4D_uniform_exp_decay`), and coupled 3-cube sanity checks
(`coupling_window_inhabited`, `connPlaqCorr4D_cube_exact`, `connPlaqCorr4D_cube_pos`).
**Scope boundary:** Abelian 4D `ℤ₂` strong-coupling lattice result, not continuum 4D Yang–Mills.
-/

namespace EverythingIsALie.LatticeGauge.Z2D4
open EverythingIsALie.LatticeGauge
open scoped BigOperators
section DefinitionsAndExpansion
variable {L : Fin 4 → ℕ}

noncomputable def plaqSetExpect4D (L : Fin 4 → ℕ) (A : Finset (Plaq4D L)) (β : ℝ) : ℝ :=
  (∑ U : Z2Config4D L, (∏ p ∈ A, z2Spin (plaqZ2_4D U p)) * boltzmannWeight4D β U) / partitionFn4D L β
noncomputable def plaqExpect4D (L : Fin 4 → ℕ) (p : Plaq4D L) (β : ℝ) : ℝ :=
  (∑ U : Z2Config4D L, z2Spin (plaqZ2_4D U p) * boltzmannWeight4D β U) / partitionFn4D L β
noncomputable def twoPlaqExpect4D (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L) (β : ℝ) : ℝ :=
  (∑ U : Z2Config4D L, z2Spin (plaqZ2_4D U p₁) * z2Spin (plaqZ2_4D U p₂) * boltzmannWeight4D β U) / partitionFn4D L β
/-- Connected two-plaquette correlator `⟨W(p₁) W(p₂)⟩ - ⟨W(p₁)⟩ ⟨W(p₂)⟩`. -/
noncomputable def connPlaqCorr4D (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L) (β : ℝ) : ℝ :=
  twoPlaqExpect4D L p₁ p₂ β - plaqExpect4D L p₁ β * plaqExpect4D L p₂ β
/-- Exact local 4D `ℤ₂` gauge invariance of the two-plaquette observable. -/
theorem twoPlaqObs4D_gauge_invariant (g : Z2GaugeTransform4D L) (U : Z2Config4D L) (p₁ p₂ : Plaq4D L) :
    z2Spin (plaqZ2_4D (z2GaugeAct4D g U) p₁) * z2Spin (plaqZ2_4D (z2GaugeAct4D g U) p₂) = z2Spin (plaqZ2_4D U p₁) * z2Spin (plaqZ2_4D U p₂) := by simp only [plaqZ2_4D_gauge_invariant]
private lemma tanh_nonneg_of_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ Real.tanh β :=
  Or.elim (eq_or_lt_of_le hβ) (fun h => by rw [← h]; simp) (fun h => le_of_lt (tanh_pos_of_pos h))
private def flipLink (e₀ : Link4D L) (U : Z2Config4D L) : Z2Config4D L := fun e => U e + if e = e₀ then 1 else 0
private lemma sum_z2Spin_plaqSubset_eq_zero (S : Finset (Plaq4D L)) (hOpen : ∃ e₀ : Link4D L, boundary4D S e₀ ≠ 0) : (∑ U : Z2Config4D L, ∏ p ∈ S, z2Spin (plaqZ2_4D U p)) = 0 := by
  rcases hOpen with ⟨e₀, he₀⟩; have hOne : boundary4D S e₀ = 1 := (z2_cases _).resolve_left he₀
  have hInv : Function.Involutive (flipLink e₀ : Z2Config4D L → Z2Config4D L) := fun U => by funext e; simp only [flipLink, add_assoc]; split_ifs <;> simp [z2_add_self]
  have hNeg : ∀ U : Z2Config4D L, (∏ p ∈ S, z2Spin (plaqZ2_4D (flipLink e₀ U) p)) = -(∏ p ∈ S, z2Spin (plaqZ2_4D U p)) := fun U => by
    rw [← z2Spin_sum, ← z2Spin_sum, sum_plaqZ2_4D_eq_sum_boundary4D, sum_plaqZ2_4D_eq_sum_boundary4D]
    have hFl : (∑ e : Link4D L, boundary4D S e * flipLink e₀ U e) = (∑ e : Link4D L, boundary4D S e * U e) + boundary4D S e₀ := by simp_rw [flipLink, mul_add, Finset.sum_add_distrib]; congr 1; simp [mul_ite]
    rw [hFl, hOne, z2Spin_add, z2Spin_one]; ring
  linarith [(Fintype.sum_equiv hInv.toPerm (fun U => ∏ p ∈ S, z2Spin (plaqZ2_4D (flipLink e₀ U) p)) (fun U => ∏ p ∈ S, z2Spin (plaqZ2_4D U p)) (fun _ => rfl)).symm.trans ((Finset.sum_congr rfl fun U _ => hNeg U).trans (Finset.sum_neg_distrib _))]
private lemma surface_selection (A : Finset (Plaq4D L)) (w : Finset (Plaq4D L) → ℝ) :
    (∑ S : Finset (Plaq4D L), w S * ∑ U : Z2Config4D L, ∏ p ∈ symmDiff A S, z2Spin (plaqZ2_4D U p)) = (Fintype.card (Z2Config4D L) : ℝ) * ∑ S ∈ spanningSurfaces4D A, w S := by
  rw [Finset.mul_sum, spanningSurfaces4D, Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hSpan : ∀ e : Link4D L, boundary4D S e = boundary4D A e
  · have hOne : ∀ U : Z2Config4D L, (∏ p ∈ symmDiff A S, z2Spin (plaqZ2_4D U p)) = 1 := fun U => by rw [← z2Spin_sum, sum_plaqZ2_4D_eq_sum_boundary4D]; simp [boundary4D_symmDiff, hSpan, z2_add_self, z2Spin_zero]
    rw [if_pos hSpan]; simp [hOne, mul_comm]
  · have hOp : ∃ e : Link4D L, boundary4D (symmDiff A S) e ≠ 0 := by
      rcases not_forall.mp hSpan with ⟨e, he⟩; refine ⟨e, fun h0 => he ?_⟩; rw [boundary4D_symmDiff] at h0
      calc boundary4D S e = boundary4D A e + (boundary4D A e + boundary4D S e) := by rw [← add_assoc, z2_add_self, zero_add]
        _ = boundary4D A e := by rw [h0, add_zero]
    rw [if_neg hSpan, sum_z2Spin_plaqSubset_eq_zero _ hOp, mul_zero]
private lemma boltzmannWeight_expand (β : ℝ) (U : Z2Config4D L) :
    boltzmannWeight4D β U = (Real.cosh β) ^ (Fintype.card (Plaq4D L)) * ∑ S : Finset (Plaq4D L), (Real.tanh β) ^ S.card * ∏ p ∈ S, z2Spin (plaqZ2_4D U p) := by
  have hE : ∀ a : ZMod 2, Real.exp (β * z2Spin a) = Real.cosh β * (1 + Real.tanh β * z2Spin a) := fun a => by rw [exp_mul_z2Spin, Real.tanh_eq_sinh_div_cosh]; have hC := ne_of_gt (Real.cosh_pos β); field_simp [hC]
  rw [boltzmannWeight4D, Finset.mul_sum, Real.exp_sum]; simp_rw [hE, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; congr 1
  simp_rw [show ∀ p : Plaq4D L, 1 + Real.tanh β * z2Spin (plaqZ2_4D U p) = Real.tanh β * z2Spin (plaqZ2_4D U p) + 1 from fun _ => add_comm _ _]
  rw [Finset.prod_add, show (Finset.univ : Finset (Plaq4D L)).powerset = Finset.univ by ext S; simp]; exact Finset.sum_congr rfl fun S _ => by simp [Finset.prod_mul_distrib, Finset.prod_const]
/-- Exact high-temperature character ratio for any plaquette subset `A`. -/
theorem plaqSetExpect4D_eq_ratio (L : Fin 4 → ℕ) (A : Finset (Plaq4D L)) (β : ℝ) :
    plaqSetExpect4D L A β = (∑ S ∈ spanningSurfaces4D A, (Real.tanh β) ^ S.card) / (∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card) := by
  have hMul : ∀ (f : Plaq4D L → ZMod 2) (B₁ B₂ : Finset (Plaq4D L)), (∏ p ∈ B₁, z2Spin (f p)) * (∏ p ∈ B₂, z2Spin (f p)) = ∏ p ∈ symmDiff B₁ B₂, z2Spin (f p) := fun f B₁ B₂ => by
    rw [← z2Spin_sum, ← z2Spin_sum, ← z2Spin_sum, ← z2Spin_add]; congr 1
    have hR : ∀ S : Finset (Plaq4D L), (∑ p ∈ S, f p) = ∑ p : Plaq4D L, if p ∈ S then f p else 0 := fun S => by rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hR B₁, hR B₂, hR (symmDiff B₁ B₂), ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => by by_cases h1 : p ∈ B₁ <;> by_cases h2 : p ∈ B₂ <;> simp [Finset.mem_symmDiff, h1, h2, z2_add_self]
  have hNum : (∑ U : Z2Config4D L, (∏ p ∈ A, z2Spin (plaqZ2_4D U p)) * boltzmannWeight4D β U) =
      (Fintype.card (Z2Config4D L) : ℝ) * (Real.cosh β) ^ (Fintype.card (Plaq4D L)) * ∑ S ∈ spanningSurfaces4D A, (Real.tanh β) ^ S.card := by
    have hTerm : ∀ U : Z2Config4D L, (∏ p ∈ A, z2Spin (plaqZ2_4D U p)) * boltzmannWeight4D β U =
        (Real.cosh β) ^ (Fintype.card (Plaq4D L)) * ∑ S : Finset (Plaq4D L), (Real.tanh β) ^ S.card * ∏ p ∈ symmDiff A S, z2Spin (plaqZ2_4D U p) := fun U => by
      rw [boltzmannWeight_expand, mul_left_comm, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun S _ => by rw [mul_left_comm, hMul]
    simp_rw [hTerm]; rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]; rw [surface_selection A (fun S => (Real.tanh β) ^ S.card)]; ring
  rw [plaqSetExpect4D, hNum, partitionFn4D_character_expansion]
  exact mul_div_mul_left _ _ (ne_of_gt (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩)) (pow_pos (Real.cosh_pos β) _)))
theorem plaqExpect4D_eq_ratio (L : Fin 4 → ℕ) (p : Plaq4D L) (β : ℝ) : plaqExpect4D L p β = (∑ S ∈ spanningSurfaces4D {p}, (Real.tanh β) ^ S.card) / (∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card) := by
  rw [← plaqSetExpect4D_eq_ratio L {p} β]; simp [plaqExpect4D, plaqSetExpect4D]
theorem twoPlaqExpect4D_eq_ratio (L : Fin 4 → ℕ) {p₁ p₂ : Plaq4D L} (hne : p₁ ≠ p₂) (β : ℝ) : twoPlaqExpect4D L p₁ p₂ β = (∑ S ∈ spanningSurfaces4D {p₁, p₂}, (Real.tanh β) ^ S.card) / (∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card) := by
  rw [← plaqSetExpect4D_eq_ratio L {p₁, p₂} β]; simp [twoPlaqExpect4D, plaqSetExpect4D, Finset.prod_pair hne]
/-- Exact duplicate-lattice expansion of the connected two-plaquette correlator. -/
theorem connPlaqCorr4D_eq_duplicate_diff (L : Fin 4 → ℕ) {p₁ p₂ : Plaq4D L} (hne : p₁ ≠ p₂) (β : ℝ) :
    connPlaqCorr4D L p₁ p₂ β = ((∑ S ∈ spanningSurfaces4D {p₁, p₂} ×ˢ closedSurfaces4D L, (Real.tanh β) ^ (S.1.card + S.2.card)) -
        (∑ T ∈ spanningSurfaces4D {p₁} ×ˢ spanningSurfaces4D {p₂}, (Real.tanh β) ^ (T.1.card + T.2.card))) / (∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card) ^ 2 := by
  have hZ : (∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card) ≠ 0 := ne_of_gt (closedSurfaces4D_sum_pos L β)
  rw [connPlaqCorr4D, twoPlaqExpect4D_eq_ratio L hne β, plaqExpect4D_eq_ratio, plaqExpect4D_eq_ratio]
  have hProd : ∀ (𝒜 ℬ : Finset (Finset (Plaq4D L))), (∑ S ∈ 𝒜, (Real.tanh β) ^ S.card) * (∑ T ∈ ℬ, (Real.tanh β) ^ T.card) = ∑ x ∈ 𝒜 ×ˢ ℬ, (Real.tanh β) ^ (x.1.card + x.2.card) := fun 𝒜 ℬ => by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']; exact Finset.sum_congr rfl fun x _ => (pow_add _ _ _).symm
  rw [← hProd, ← hProd]; field_simp [hZ]
end DefinitionsAndExpansion

section SwitchingAndClusterDecay
variable {L : Fin 4 → ℕ}
noncomputable def comp1 (p₁ : Plaq4D L) (U : Finset (Plaq4D L)) : Finset (Plaq4D L) := bdryComponent4D (plaq4DEdges p₁) U
def areLinked4D (p₁ p₂ : Plaq4D L) (U : Finset (Plaq4D L)) : Prop := ∃ q ∈ comp1 p₁ U, plaqSharesEdge4D p₂ q
noncomputable def linkedPairs4D (p₁ p₂ : Plaq4D L) (P : Finset (Finset (Plaq4D L) × Finset (Plaq4D L))) : Finset (Finset (Plaq4D L) × Finset (Plaq4D L)) := by
  classical exact P.filter (fun S => areLinked4D p₁ p₂ (S.1 ∪ S.2))
/-- Switching involution swapping the `p₁`-component between two plaquette configurations. -/
noncomputable def swapComp1 (p₁ : Plaq4D L) (S : Finset (Plaq4D L) × Finset (Plaq4D L)) : Finset (Plaq4D L) × Finset (Plaq4D L) :=
  let C := comp1 p₁ (S.1 ∪ S.2); ((S.1 ∩ C) ∪ (S.2 \ C), (S.2 ∩ C) ∪ (S.1 \ C))

private lemma mem_bdryComponent4D_iff {B : Finset (Link4D L)} {U : Finset (Plaq4D L)} {q : Plaq4D L} : q ∈ bdryComponent4D B U ↔ q ∈ U ∧ reachIn4D B U q := by unfold bdryComponent4D; simp
private lemma inter_union_sdiff' (A C : Finset (Plaq4D L)) : (A ∩ C) ∪ (A \ C) = A := by ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
private lemma disj_inter_sdiff' (A B C : Finset (Plaq4D L)) : Disjoint (A ∩ C) (B \ C) := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
private lemma swapComp1_union (p₁ : Plaq4D L) (S : Finset (Plaq4D L) × Finset (Plaq4D L)) : (swapComp1 p₁ S).1 ∪ (swapComp1 p₁ S).2 = S.1 ∪ S.2 := by
  ext x; simp only [swapComp1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
private lemma swapComp1_involutive (p₁ : Plaq4D L) : Function.Involutive (swapComp1 p₁ : Finset (Plaq4D L) × Finset (Plaq4D L) → _) := fun ⟨S₁, S₂⟩ => by
  have hU : (S₁ ∩ comp1 p₁ (S₁ ∪ S₂) ∪ S₂ \ comp1 p₁ (S₁ ∪ S₂)) ∪ (S₂ ∩ comp1 p₁ (S₁ ∪ S₂) ∪ S₁ \ comp1 p₁ (S₁ ∪ S₂)) = S₁ ∪ S₂ := swapComp1_union p₁ (S₁, S₂)
  unfold swapComp1; dsimp only; rw [hU]; apply Prod.ext <;> ext x <;> simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] <;> tauto
private lemma swapComp1_card_sum (p₁ : Plaq4D L) (S : Finset (Plaq4D L) × Finset (Plaq4D L)) : (swapComp1 p₁ S).1.card + (swapComp1 p₁ S).2.card = S.1.card + S.2.card := by
  unfold swapComp1; dsimp only; rw [Finset.card_union_of_disjoint (disj_inter_sdiff' _ _ _), Finset.card_union_of_disjoint (disj_inter_sdiff' _ _ _)]
  have := Finset.card_inter_add_card_sdiff S.1 (comp1 p₁ (S.1 ∪ S.2)); have := Finset.card_inter_add_card_sdiff S.2 (comp1 p₁ (S.1 ∪ S.2)); omega
private lemma boundary4D_singleton (p : Plaq4D L) (e : Link4D L) : boundary4D {p} e = if e ∈ plaq4DEdges p then (1 : ZMod 2) else 0 := by rw [boundary4D, Finset.sum_singleton]
private lemma boundary4D_pair_of_ne {p₁ p₂ : Plaq4D L} (hne : p₁ ≠ p₂) (e : Link4D L) : boundary4D {p₁, p₂} e = boundary4D {p₁} e + boundary4D {p₂} e := by
  rw [boundary4D, Finset.sum_pair hne, boundary4D_singleton, boundary4D_singleton]
private lemma comp1_no_share_outside (p₁ : Plaq4D L) (U : Finset (Plaq4D L)) {a b : Plaq4D L} (ha : a ∈ comp1 p₁ U) (hb : b ∈ U \ comp1 p₁ U) : ¬ plaqSharesEdge4D a b := fun hSh => by
  rcases mem_bdryComponent4D_iff.mp ha with ⟨haU, r, hrU, hrB, hra⟩
  exact (Finset.mem_sdiff.mp hb).2 (mem_bdryComponent4D_iff.mpr ⟨(Finset.mem_sdiff.mp hb).1, r, hrU, hrB, hra.tail ⟨haU, (Finset.mem_sdiff.mp hb).1, hSh⟩⟩)
private lemma boundary4D_split_on_comp1 (p₁ : Plaq4D L) {A U : Finset (Plaq4D L)} (hAU : A ⊆ U) (e : Link4D L) :
    (boundary4D (A ∩ comp1 p₁ U) e = boundary4D A e ∧ boundary4D (A \ comp1 p₁ U) e = 0) ∨ (boundary4D (A ∩ comp1 p₁ U) e = 0 ∧ boundary4D (A \ comp1 p₁ U) e = boundary4D A e) := by
  have hAdd : boundary4D A e = boundary4D (A ∩ comp1 p₁ U) e + boundary4D (A \ comp1 p₁ U) e := by
    conv_lhs => rw [← inter_union_sdiff' A (comp1 p₁ U)]; exact boundary4D_disjoint_union (disj_inter_sdiff' _ _ _) e
  by_cases hHit : ∃ a ∈ comp1 p₁ U, e ∈ plaq4DEdges a
  · rcases hHit with ⟨a, haC, hea⟩
    have hZ : boundary4D (A \ comp1 p₁ U) e = 0 := Finset.sum_eq_zero fun b hb => by
      simp [show e ∉ plaq4DEdges b from fun heb => comp1_no_share_outside p₁ U haC (Finset.mem_sdiff.mpr ⟨hAU (Finset.mem_sdiff.mp hb).1, (Finset.mem_sdiff.mp hb).2⟩) ⟨e, hea, heb⟩]
    exact Or.inl ⟨by rw [hAdd, hZ, add_zero], hZ⟩
  · have hZ : boundary4D (A ∩ comp1 p₁ U) e = 0 := Finset.sum_eq_zero fun a ha => by simp [show e ∉ plaq4DEdges a from fun hea => hHit ⟨a, (Finset.mem_inter.mp ha).2, hea⟩]
    exact Or.inr ⟨hZ, by rw [hAdd, hZ, zero_add]⟩
private lemma bdry_comp1_decomp {p₁ p₂ : Plaq4D L} (hDisj : Disjoint (plaq4DEdges p₁) (plaq4DEdges p₂)) {A U : Finset (Plaq4D L)} (hAU : A ⊆ U)
    (hUn : ¬ areLinked4D p₁ p₂ U) (c₁ c₂ : Bool) (hB : ∀ e, boundary4D A e = (if c₁ then boundary4D {p₁} e else 0) + (if c₂ then boundary4D {p₂} e else 0)) (e : Link4D L) :
    boundary4D (A ∩ comp1 p₁ U) e = (if c₁ then boundary4D {p₁} e else 0) ∧ boundary4D (A \ comp1 p₁ U) e = (if c₂ then boundary4D {p₂} e else 0) := by
  by_cases he1 : e ∈ plaq4DEdges p₁
  · have he2 : e ∉ plaq4DEdges p₂ := Finset.disjoint_left.mp hDisj he1
    have hD0 : boundary4D (A \ comp1 p₁ U) e = 0 := Finset.sum_eq_zero fun q hq => by
      simp [show e ∉ plaq4DEdges q from fun heq => (Finset.mem_sdiff.mp hq).2 (mem_bdryComponent4D_iff.mpr ⟨hAU (Finset.mem_sdiff.mp hq).1, q, hAU (Finset.mem_sdiff.mp hq).1, ⟨e, he1, heq⟩, .refl⟩)]
    cases c₁ <;> rcases boundary4D_split_on_comp1 p₁ hAU e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2, hB e, boundary4D_singleton, he2]
    · simp [h1, h2, hB e, boundary4D_singleton, he2]
    · simp [h1, h2, hB e, boundary4D_singleton, he1, he2]
    · exfalso; rw [hD0, hB e] at h2; simp [boundary4D_singleton, he1, he2] at h2
  · by_cases he2 : e ∈ plaq4DEdges p₂
    · have hC0 : boundary4D (A ∩ comp1 p₁ U) e = 0 := Finset.sum_eq_zero fun q hq => by simp [show e ∉ plaq4DEdges q from fun heq => hUn ⟨q, (Finset.mem_inter.mp hq).2, ⟨e, he2, heq⟩⟩]
      cases c₂ <;> rcases boundary4D_split_on_comp1 p₁ hAU e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2, hB e, boundary4D_singleton, he1]
      · simp [h1, h2, hB e, boundary4D_singleton, he1]
      · exfalso; rw [hC0, hB e] at h1; simp [boundary4D_singleton, he1, he2] at h1
      · simp [h1, h2, hB e, boundary4D_singleton, he1, he2]
    · rcases boundary4D_split_on_comp1 p₁ hAU e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hB e, boundary4D_singleton, he1, he2]

/-- **Exact Switching Cancellation:** All disconnected duplicate-lattice pairs cancel identically. -/
theorem connPlaqCorr4D_eq_linked_diff (L : Fin 4 → ℕ) {p₁ p₂ : Plaq4D L} (hDisj : Disjoint (plaq4DEdges p₁) (plaq4DEdges p₂)) (hne : p₁ ≠ p₂) (β : ℝ) :
    connPlaqCorr4D L p₁ p₂ β = ((∑ S ∈ linkedPairs4D p₁ p₂ (spanningSurfaces4D {p₁, p₂} ×ˢ closedSurfaces4D L), (Real.tanh β) ^ (S.1.card + S.2.card)) -
        (∑ T ∈ linkedPairs4D p₁ p₂ (spanningSurfaces4D {p₁} ×ˢ spanningSurfaces4D {p₂}), (Real.tanh β) ^ (T.1.card + T.2.card))) / (∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card) ^ 2 := by
  classical
  rw [connPlaqCorr4D_eq_duplicate_diff L hne β]; refine congrArg (· / (∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card) ^ 2) ?_
  set 𝒜 := spanningSurfaces4D {p₁, p₂} ×ˢ closedSurfaces4D L; set ℬ := spanningSurfaces4D {p₁} ×ˢ spanningSurfaces4D {p₂}
  set P : Finset (Plaq4D L) × Finset (Plaq4D L) → Prop := fun S => areLinked4D p₁ p₂ (S.1 ∪ S.2)
  have hUnEq : (∑ S ∈ 𝒜.filter (fun S => ¬ P S), (Real.tanh β) ^ (S.1.card + S.2.card)) = ∑ T ∈ ℬ.filter (fun T => ¬ P T), (Real.tanh β) ^ (T.1.card + T.2.card) := by
    refine Finset.sum_bij (fun S _ => swapComp1 p₁ S) ?_ (fun _ _ _ _ h => (swapComp1_involutive p₁).injective h) ?_ (fun S _ => by rw [swapComp1_card_sum])
    · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hA, hUn⟩; rcases Finset.mem_product.mp hA with ⟨hS1, hS2⟩
      have h1 := bdry_comp1_decomp hDisj Finset.subset_union_left hUn true true (fun e => by rw [(Finset.mem_filter.mp hS1).2 e, boundary4D_pair_of_ne hne]; simp)
      have h2 := bdry_comp1_decomp hDisj Finset.subset_union_right hUn false false (fun e => by simp [(Finset.mem_filter.mp hS2).2 e])
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ?_⟩⟩, by rwa [show P (swapComp1 p₁ S) = P S by simp [P, swapComp1_union]]⟩
      · unfold swapComp1; dsimp only; rw [boundary4D_disjoint_union (disj_inter_sdiff' _ _ _), (h1 e).1, (h2 e).2]; simp
      · unfold swapComp1; dsimp only; rw [boundary4D_disjoint_union (disj_inter_sdiff' _ _ _), (h2 e).1, (h1 e).2]; simp
    · intro T hT; rcases Finset.mem_filter.mp hT with ⟨hB, hUn⟩; rcases Finset.mem_product.mp hB with ⟨hT1, hT2⟩
      have h1 := bdry_comp1_decomp hDisj Finset.subset_union_left hUn true false (fun e => by simp [(Finset.mem_filter.mp hT1).2 e])
      have h2 := bdry_comp1_decomp hDisj Finset.subset_union_right hUn false true (fun e => by simp [(Finset.mem_filter.mp hT2).2 e])
      refine ⟨swapComp1 p₁ T, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ?_⟩⟩, by rwa [show P (swapComp1 p₁ T) = P T by simp [P, swapComp1_union]]⟩, swapComp1_involutive p₁ T⟩
      · unfold swapComp1; dsimp only; rw [boundary4D_disjoint_union (disj_inter_sdiff' _ _ _), (h1 e).1, (h2 e).2, boundary4D_pair_of_ne hne]; simp
      · unfold swapComp1; dsimp only; rw [boundary4D_disjoint_union (disj_inter_sdiff' _ _ _), (h2 e).1, (h1 e).2]; simp
  have hLinkA : linkedPairs4D p₁ p₂ 𝒜 = 𝒜.filter P := by ext S; simp [linkedPairs4D, P]
  have hLinkB : linkedPairs4D p₁ p₂ ℬ = ℬ.filter P := by ext S; simp [linkedPairs4D, P]
  have hSplitA := (Finset.sum_filter_add_sum_filter_not 𝒜 P (fun S => (Real.tanh β) ^ (S.1.card + S.2.card))).symm
  have hSplitB := (Finset.sum_filter_add_sum_filter_not ℬ P (fun T => (Real.tanh β) ^ (T.1.card + T.2.card))).symm
  rw [hLinkA, hLinkB]; linarith

/-! ### Minimal Temporal Length & Bulk-Cancelling Klarner–Peierls Cluster Bound -/

/-- Temporal separation `|t₂ - t₁|` between the base sites of two 4D plaquettes. -/
def plaqTimeDist (p₁ p₂ : Plaq4D L) : ℕ := Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ))
private lemma link_time_bounds (x : Plaq4D L) {e : Link4D L} (he : e ∈ plaq4DEdges x) : (x.2.2.1 3).1 ≤ (e.2.1 3).1 ∧ (e.2.1 3).1 ≤ (x.2.2.1 3).1 + 1 := by
  rcases x with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; have hμ3 : μ ≠ 3 := fun h => by subst h; exact absurd hlt (not_lt.mpr (Fin.le_last ν))
  simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨le_rfl, Nat.le_succ _⟩
  · simp [stepSite, hμ3.symm]
  · by_cases hν3 : ν = 3; (subst hν3; simp [stepSite]); simp [stepSite, Ne.symm hν3]
  · exact ⟨le_rfl, Nat.le_succ _⟩
private lemma spatial_link_time_eq {p : Plaq4D L} (hp : p.2.1 < 3) {e : Link4D L} (he : e ∈ plaq4DEdges p) : (e.2.1 3).1 = (p.2.2.1 3).1 := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; have hν3 : ν ≠ 3 := ne_of_lt hp; have hμ3 : μ ≠ 3 := ne_of_lt (lt_trans hlt hp)
  simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl | rfl <;> simp [stepSite, hμ3.symm, hν3.symm]
lemma spatial_plaqs_disjoint_edges {p₁ p₂ : Plaq4D L} (h₁ : p₁.2.1 < 3) (h₂ : p₂.2.1 < 3) (hDist : 1 ≤ plaqTimeDist p₁ p₂) : Disjoint (plaq4DEdges p₁) (plaq4DEdges p₂) ∧ p₁ ≠ p₂ := by
  refine ⟨Finset.disjoint_left.mpr fun e he1 he2 => ?_, fun hEq => by subst hEq; simp [plaqTimeDist] at hDist⟩
  have ht : (p₁.2.2.1 3).1 = (p₂.2.2.1 3).1 := (spatial_link_time_eq h₁ he1).symm.trans (spatial_link_time_eq h₂ he2); simp [plaqTimeDist, ht] at hDist
private lemma exists_time_slice_of_reach {K : Finset (Plaq4D L)} {p q : Plaq4D L} (hpK : p ∈ K)
    (hPath : Relation.ReflTransGen (adjIn4D K) p q) {e₁ e₂ : Link4D L} (he1 : e₁ ∈ plaq4DEdges p) (he2 : e₂ ∈ plaq4DEdges q) {k : ℕ}
    (hk : ((e₁.2.1 3).1 ≤ k ∧ k < (e₂.2.1 3).1) ∨ ((e₂.2.1 3).1 ≤ k ∧ k < (e₁.2.1 3).1)) : ∃ x ∈ K, (x.2.2.1 3).1 = k := by
  induction hPath generalizing e₂ with
  | refl => have := link_time_bounds p he1; have := link_time_bounds p he2; exact ⟨p, hpK, by omega⟩
  | @tail a b _ hab ih =>
    rcases hab with ⟨_, hbK, e_mid, hemA, hemB⟩; have := link_time_bounds b hemB; have := link_time_bounds b he2
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hm : k < (e_mid.2.1 3).1; exact ih hemA (Or.inl ⟨h1, hm⟩); exact ⟨b, hbK, by omega⟩
    · by_cases hm : (e_mid.2.1 3).1 ≤ k; exact ih hemA (Or.inr ⟨hm, h2⟩); exact ⟨b, hbK, by omega⟩
private lemma lift_path_to_bdryComponent {B : Finset (Link4D L)} {U : Finset (Plaq4D L)} {p q : Plaq4D L}
    (hpU : p ∈ U) {e₁ : Link4D L} (he1B : e₁ ∈ B) (he1p : e₁ ∈ plaq4DEdges p) (hPath : Relation.ReflTransGen (adjIn4D U) p q) :
    Relation.ReflTransGen (adjIn4D (bdryComponent4D B U)) p q := by
  have hSub : ∀ {x}, Relation.ReflTransGen (adjIn4D U) p x → x ∈ bdryComponent4D B U := fun hpx =>
    mem_bdryComponent4D_iff.mpr ⟨(by cases hpx with | refl => exact hpU | tail _ h => exact h.2.1), p, hpU, ⟨e₁, he1B, he1p⟩, hpx⟩
  induction hPath with | refl => exact .refl | @tail a b hpa hab ih => exact ih.tail ⟨hSub hpa, hSub (hpa.tail hab), hab.2.2⟩

/-- **Minimal Temporal Length:** Any linked boundary cluster joining spatial plaquettes separated by `Δt` time slices has cardinality `≥ Δt`. -/
theorem card_ge_timeDist_of_linked {p₁ p₂ : Plaq4D L} (h₁ : p₁.2.1 < 3) (h₂ : p₂.2.1 < 3) {U : Finset (Plaq4D L)} (hLink : areLinked4D p₁ p₂ U) :
    plaqTimeDist p₁ p₂ ≤ (bdryComponent4D (plaq4DEdges p₁ ∪ plaq4DEdges p₂) U).card := by
  set B := plaq4DEdges p₁ ∪ plaq4DEdges p₂; set K := bdryComponent4D B U
  rcases hLink with ⟨q, hqC, e₂, he2p, he2q⟩; rcases (mem_bdryComponent4D_iff.mp hqC).2 with ⟨p, hpU, ⟨e₁, he1p, he1p'⟩, hPath⟩
  have hpK : p ∈ K := mem_bdryComponent4D_iff.mpr ⟨hpU, p, hpU, ⟨e₁, Finset.mem_union_left _ he1p, he1p'⟩, .refl⟩
  have hPathK : Relation.ReflTransGen (adjIn4D K) p q := lift_path_to_bdryComponent hpU (Finset.mem_union_left _ he1p) he1p' hPath
  set t₁ := (p₁.2.2.1 3).1; set t₂ := (p₂.2.2.1 3).1
  have ht1 : (e₁.2.1 3).1 = t₁ := spatial_link_time_eq h₁ he1p; have ht2 : (e₂.2.1 3).1 = t₂ := spatial_link_time_eq h₂ he2p
  have hSubIco : Finset.Ico (min t₁ t₂) (max t₁ t₂) ⊆ K.image (fun x => (x.2.2.1 3).1) := fun k hk => by
    rcases Finset.mem_Ico.mp hk with ⟨hlo, hhi⟩; have hOrd : (t₁ ≤ k ∧ k < t₂) ∨ (t₂ ≤ k ∧ k < t₁) := by omega
    rw [← ht1, ← ht2] at hOrd; rcases exists_time_slice_of_reach hpK hPathK he1p' he2q hOrd with ⟨x, hxK, hxk⟩; exact Finset.mem_image.mpr ⟨x, hxK, hxk⟩
  calc plaqTimeDist p₁ p₂ = max t₁ t₂ - min t₁ t₂ := by simp only [plaqTimeDist, t₁, t₂]; omega
    _ = (Finset.Ico (min t₁ t₂) (max t₁ t₂)).card := (Nat.card_Ico _ _).symm
    _ ≤ (K.image (fun x => (x.2.2.1 3).1)).card := Finset.card_le_card hSubIco
    _ ≤ K.card := Finset.card_image_le

private lemma sdiff_bdryComponent_closed {B : Finset (Link4D L)} {A U : Finset (Plaq4D L)} (hAU : A ⊆ U)
    (hZeroOutside : ∀ e : Link4D L, e ∉ B → boundary4D A e = 0) : (A \ bdryComponent4D B U) ∈ closedSurfaces4D L := by
  set K := bdryComponent4D B U; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ?_⟩
  by_cases hHit : ∃ q ∈ A \ K, e ∈ plaq4DEdges q
  · rcases hHit with ⟨q, hqAK, heq⟩; have hqU : q ∈ U := hAU (Finset.mem_sdiff.mp hqAK).1; have hqNotK : q ∉ K := (Finset.mem_sdiff.mp hqAK).2
    have heNotB : e ∉ B := fun heB => hqNotK (mem_bdryComponent4D_iff.mpr ⟨hqU, q, hqU, ⟨e, heB, heq⟩, .refl⟩)
    have hNoK : ∀ p ∈ K, e ∉ plaq4DEdges p := fun p hpK hep => by
      rcases mem_bdryComponent4D_iff.mp hpK with ⟨hpU, r, hrU, hrB, hrp⟩; exact hqNotK (mem_bdryComponent4D_iff.mpr ⟨hqU, r, hrU, hrB, hrp.tail ⟨hpU, hqU, ⟨e, hep, heq⟩⟩⟩)
    have hK0 : boundary4D (A ∩ K) e = 0 := Finset.sum_eq_zero fun p hp => by simp [hNoK p (Finset.mem_inter.mp hp).2]
    have hA0 := hZeroOutside e heNotB; rw [← inter_union_sdiff' A K, boundary4D_disjoint_union (disj_inter_sdiff' _ _ _), hK0, zero_add] at hA0; exact hA0
  · exact Finset.sum_eq_zero fun q hq => by simp [show e ∉ plaq4DEdges q from fun heq => hHit ⟨q, hq, heq⟩]

private noncomputable def frontierClusters (F : Finset (Plaq4D L)) (m : ℕ) : Finset (Finset (Plaq4D L)) := by
  classical exact Finset.univ.filter fun S => S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (adjIn4D S) p q
private lemma mem_frontierClusters_iff {F S : Finset (Plaq4D L)} {m : ℕ} :
    S ∈ frontierClusters F m ↔ S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (adjIn4D S) p q := by unfold frontierClusters; simp
private lemma card_frontierClusters_le : ∀ (m : ℕ) (F : Finset (Plaq4D L)), (frontierClusters F m).card ≤ 2 ^ F.card * (2 ^ 20) ^ m
  | 0, F => by
    classical have hSub : frontierClusters F 0 ⊆ {∅} := fun S hS => Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (mem_frontierClusters_iff.mp hS).1)
    calc (frontierClusters F 0).card ≤ ({∅} : Finset (Finset (Plaq4D L))).card := Finset.card_le_card hSub
      _ = 1 := Finset.card_singleton _
      _ ≤ 2 ^ F.card * (2 ^ 20) ^ 0 := by simp; exact Nat.one_le_pow _ _ (by omega)
  | m + 1, F => by
    classical
    suffices hRec : ∀ (k : ℕ) (G : Finset (Plaq4D L)), G.card = k → (frontierClusters G (m + 1)).card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) from hRec F.card F rfl
    intro k; induction k with
    | zero =>
      intro G hG; have hEmp : frontierClusters G (m + 1) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS => by
        rcases mem_frontierClusters_iff.mp hS with ⟨hCardS, hReach⟩; rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨q, hq⟩
        rcases hReach q hq with ⟨p, _, hpG, _⟩; rw [Finset.card_eq_zero.mp hG] at hpG; exact Finset.notMem_empty p hpG
      rw [hEmp]; simp
    | succ k ihK =>
      intro G hG; rcases Finset.card_pos.mp (by omega : 0 < G.card) with ⟨r, hrG⟩
      set G' := G.erase r; have hG'Card : G'.card = k := by rw [Finset.card_erase_of_mem hrG, hG]; omega
      set C1 := (frontierClusters G (m + 1)).filter (fun S => r ∈ S); set C0 := (frontierClusters G (m + 1)).filter (fun S => r ∉ S)
      have hSplit : (frontierClusters G (m + 1)).card = C1.card + C0.card := by
        simp only [C1, C0, Finset.card_filter, ← Finset.sum_add_distrib]
        calc (frontierClusters G (m + 1)).card = ∑ _S ∈ frontierClusters G (m + 1), 1 := by simp
          _ = ∑ S ∈ frontierClusters G (m + 1), ((if r ∈ S then 1 else 0) + if r ∉ S then 1 else 0) := Finset.sum_congr rfl fun S _ => by by_cases h : r ∈ S <;> simp [h]
      have hC0 : C0.card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) := le_trans (Finset.card_le_card fun S hS => by
        rcases Finset.mem_filter.mp hS with ⟨hFC, hrNot⟩; rcases mem_frontierClusters_iff.mp hFC with ⟨hCard, hReach⟩
        refine mem_frontierClusters_iff.mpr ⟨hCard, fun q hq => ?_⟩
        rcases hReach q hq with ⟨p, hpS, hpG, hpq⟩; exact ⟨p, hpS, Finset.mem_erase.mpr ⟨fun hEq => hrNot (hEq ▸ hpS), hpG⟩, hpq⟩) (ihK G' hG'Card)
      have hC1 : C1.card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) := by
        have hMaps : ∀ S ∈ C1, S.erase r ∈ frontierClusters (G' ∪ plaqNeighbors4D r) m := fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hFC, hrS⟩; rcases mem_frontierClusters_iff.mp hFC with ⟨hCard, hReach⟩
          refine mem_frontierClusters_iff.mpr ⟨by rw [Finset.card_erase_of_mem hrS, hCard]; omega, fun q hq => ?_⟩
          rcases Finset.mem_erase.mp hq with ⟨hqr, hqS⟩; rcases hReach q hqS with ⟨p₀, hp₀S, hp₀G, hPath⟩
          have hLift : ∀ {b}, Relation.ReflTransGen (adjIn4D S) p₀ b → b ≠ r → ∃ p ∈ S.erase r, p ∈ G' ∪ plaqNeighbors4D r ∧ Relation.ReflTransGen (adjIn4D (S.erase r)) p b := by
            intro b hP; induction hP with
            | refl => intro hne; exact ⟨p₀, Finset.mem_erase.mpr ⟨hne, hp₀S⟩, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hp₀G⟩), .refl⟩
            | @tail a c _ hac ih =>
              intro hcr; by_cases har : a = r
              · subst har; exact ⟨c, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hcr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.2.2⟩⟩), .refl⟩
              · rcases ih har with ⟨p, hp, hpF, hpa⟩; exact ⟨p, hp, hpF, hpa.tail ⟨Finset.mem_erase.mpr ⟨har, hac.1⟩, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, hac.2.2⟩⟩
          exact hLift hPath hqr
        have hInj : Set.InjOn (fun S : Finset (Plaq4D L) => S.erase r) C1 := fun S₁ hS₁ S₂ hS₂ hEq => by
          dsimp only at hEq; rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2, ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, hEq]
        have hCardU : (G' ∪ plaqNeighbors4D r).card ≤ k + 20 := by have := Finset.card_union_le G' (plaqNeighbors4D r); have := card_plaqNeighbors4D_le_twenty r; omega
        calc C1.card ≤ (frontierClusters (G' ∪ plaqNeighbors4D r) m).card := Finset.card_le_card_of_injOn _ hMaps hInj
          _ ≤ 2 ^ (G' ∪ plaqNeighbors4D r).card * (2 ^ 20) ^ m := card_frontierClusters_le m _
          _ ≤ 2 ^ (k + 20) * (2 ^ 20) ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hCardU)
          _ = 2 ^ k * (2 ^ 20) ^ (m + 1) := by rw [pow_add, mul_assoc, ← pow_succ']
      rw [hSplit, pow_succ]; linarith
private lemma geom_sum_range_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) : (∑ k ∈ Finset.range n, q ^ k) ≤ 1 / (1 - q) := by
  have hId : (1 - q) * (∑ k ∈ Finset.range n, q ^ k) = 1 - q ^ n := by induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [le_div_iff₀' (by linarith : 0 < 1 - q), hId]; linarith [pow_nonneg hq0 n]
private lemma card_pair_roots_le (p₁ p₂ : Plaq4D L) : ((plaq4DEdges p₁ ∪ plaq4DEdges p₂).biUnion incidentPlaqs4D).card ≤ 48 := by
  have hE : ∀ p : Plaq4D L, (plaq4DEdges p).card ≤ 4 := fun ⟨_, _, ⟨_, _, _, _⟩⟩ =>
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))))
  calc ((plaq4DEdges p₁ ∪ plaq4DEdges p₂).biUnion incidentPlaqs4D).card ≤ ∑ e ∈ plaq4DEdges p₁ ∪ plaq4DEdges p₂, (incidentPlaqs4D e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ plaq4DEdges p₁ ∪ plaq4DEdges p₂, 6 := Finset.sum_le_sum fun e _ => card_incidentPlaqs4D_le_six e
    _ = (plaq4DEdges p₁ ∪ plaq4DEdges p₂).card * 6 := by simp
    _ ≤ ((plaq4DEdges p₁).card + (plaq4DEdges p₂).card) * 6 := Nat.mul_le_mul_right 6 (Finset.card_union_le _ _)
    _ ≤ 48 := by have := hE p₁; have := hE p₂; omega
private lemma bdryComponent_mem_frontierClusters (B : Finset (Link4D L)) (U : Finset (Plaq4D L)) :
    bdryComponent4D B U ∈ frontierClusters (B.biUnion incidentPlaqs4D) (bdryComponent4D B U).card :=
  mem_frontierClusters_iff.mpr ⟨rfl, fun q hq => by
    rcases (mem_bdryComponent4D_iff.mp hq).2 with ⟨r, hrU, ⟨e, heB, her⟩, hrq⟩
    exact ⟨r, mem_bdryComponent4D_iff.mpr ⟨hrU, r, hrU, ⟨e, heB, her⟩, .refl⟩, Finset.mem_biUnion.mpr ⟨e, heB, mem_incidentPlaqs4D_of_mem_edges her⟩, lift_path_to_bdryComponent hrU heB her hrq⟩⟩

private noncomputable def corePairsOf (K : Finset (Plaq4D L)) : Finset (Finset (Plaq4D L) × Finset (Plaq4D L)) := (K.powerset ×ˢ K.powerset).filter (fun A => A.1 ∪ A.2 = K)
private lemma core_sum_le (F : Finset (Plaq4D L)) (hF : F.card ≤ 48) (d N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 22 * Real.tanh β < 1) :
    (∑ m ∈ Finset.Icc d N, ∑ K ∈ frontierClusters F m, ∑ A ∈ corePairsOf K, (Real.tanh β) ^ (A.1.card + A.2.card)) ≤
      (2 : ℝ) ^ 48 / (1 - (2 : ℝ) ^ 22 * Real.tanh β) * ((2 : ℝ) ^ 22 * Real.tanh β) ^ d := by
  classical set t := Real.tanh β; set q := (2 : ℝ) ^ 22 * t
  have ht0 : 0 ≤ t := tanh_nonneg_of_nonneg hβ; have ht1 : t ≤ 1 := le_of_lt (tanh_lt_one β); have hq0 : 0 ≤ q := by positivity
  have hStep : ∀ m ∈ Finset.Icc d N, (∑ K ∈ frontierClusters F m, ∑ A ∈ corePairsOf K, t ^ (A.1.card + A.2.card)) ≤ (2 : ℝ) ^ 48 * q ^ m := fun m _ => by
    have hIn : ∀ K ∈ frontierClusters F m, (∑ A ∈ corePairsOf K, t ^ (A.1.card + A.2.card)) ≤ ((2 : ℝ) ^ 2) ^ m * t ^ m := fun K hK => by
      have hKm : K.card = m := (mem_frontierClusters_iff.mp hK).1
      calc ∑ A ∈ corePairsOf K, t ^ (A.1.card + A.2.card) ≤ ∑ _A ∈ corePairsOf K, t ^ m := Finset.sum_le_sum fun A hA =>
              pow_le_pow_of_le_one ht0 ht1 (by rw [← hKm, ← (Finset.mem_filter.mp hA).2]; exact Finset.card_union_le A.1 A.2)
        _ = ((corePairsOf K).card : ℝ) * t ^ m := by simp
        _ ≤ ((2 : ℝ) ^ 2) ^ m * t ^ m := mul_le_mul_of_nonneg_right (by
            have hC : (corePairsOf K).card ≤ (2 ^ 2) ^ m := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp [hKm, ← mul_pow])
            exact_mod_cast hC) (pow_nonneg ht0 m)
    calc ∑ K ∈ frontierClusters F m, ∑ A ∈ corePairsOf K, t ^ (A.1.card + A.2.card) ≤ ∑ _K ∈ frontierClusters F m, ((2 : ℝ) ^ 2) ^ m * t ^ m := Finset.sum_le_sum hIn
      _ = ((frontierClusters F m).card : ℝ) * (((2 : ℝ) ^ 2) ^ m * t ^ m) := by simp
      _ ≤ ((2 : ℝ) ^ 48 * ((2 : ℝ) ^ 20) ^ m) * (((2 : ℝ) ^ 2) ^ m * t ^ m) := mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (card_frontierClusters_le m F) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hF))) (by positivity)
      _ = (2 : ℝ) ^ 48 * q ^ m := by simp only [q]; rw [mul_assoc, ← mul_assoc (((2 : ℝ) ^ 20) ^ m), ← mul_pow, ← mul_pow]; norm_num
  have hGeom : (∑ m ∈ Finset.Icc d N, q ^ m) ≤ q ^ d / (1 - q) := by
    by_cases hLe : d ≤ N
    · have hR : (∑ m ∈ Finset.Icc d N, q ^ m) = q ^ d * ∑ k ∈ Finset.range (N + 1 - d), q ^ k := by
        rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => d + k) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
          (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - d, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_add])).symm
      rw [hR, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (geom_sum_range_le hq0 hHighT _) (pow_nonneg hq0 _)
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg (pow_nonneg hq0 _) (by linarith)
  calc _ ≤ ∑ m ∈ Finset.Icc d N, (2 : ℝ) ^ 48 * q ^ m := Finset.sum_le_sum hStep
    _ = (2 : ℝ) ^ 48 * ∑ m ∈ Finset.Icc d N, q ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ 48 * (q ^ d / (1 - q)) := mul_le_mul_of_nonneg_left hGeom (by positivity)
    _ = (2 : ℝ) ^ 48 / (1 - q) * q ^ d := by ring

private lemma linked_pair_sum_le (L : Fin 4 → ℕ) {p₁ p₂ : Plaq4D L} (h₁ : p₁.2.1 < 3) (h₂ : p₂.2.1 < 3)
    (P : Finset (Finset (Plaq4D L) × Finset (Plaq4D L))) (hLinked : ∀ S ∈ P, areLinked4D p₁ p₂ (S.1 ∪ S.2))
    (hZeroOut : ∀ S ∈ P, ∀ e : Link4D L, e ∉ plaq4DEdges p₁ ∪ plaq4DEdges p₂ → boundary4D S.1 e = 0 ∧ boundary4D S.2 e = 0)
    {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 22 * Real.tanh β < 1) :
    (∑ S ∈ P, (Real.tanh β) ^ (S.1.card + S.2.card)) ≤ ((2 : ℝ) ^ 48 / (1 - (2 : ℝ) ^ 22 * Real.tanh β) * ((2 : ℝ) ^ 22 * Real.tanh β) ^ plaqTimeDist p₁ p₂) * (∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card) ^ 2 := by
  classical
  set B := plaq4DEdges p₁ ∪ plaq4DEdges p₂; set F := B.biUnion incidentPlaqs4D; set t := Real.tanh β; set d := plaqTimeDist p₁ p₂; set N := Fintype.card (Plaq4D L)
  have ht0 : 0 ≤ t := tanh_nonneg_of_nonneg hβ; set Tcore := (Finset.Icc d N).biUnion (fun m => (frontierClusters F m).biUnion corePairsOf)
  let decomp : Finset (Plaq4D L) × Finset (Plaq4D L) → (Finset (Plaq4D L) × Finset (Plaq4D L)) × (Finset (Plaq4D L) × Finset (Plaq4D L)) :=
    fun S => let K := bdryComponent4D B (S.1 ∪ S.2); ((S.1 ∩ K, S.2 ∩ K), (S.1 \ K, S.2 \ K))
  have hInj : Set.InjOn decomp P := fun S₁ _ S₂ _ hEq => by
    have h1 : S₁.1 ∩ bdryComponent4D B (S₁.1 ∪ S₁.2) = S₂.1 ∩ bdryComponent4D B (S₂.1 ∪ S₂.2) := congrArg (fun x => x.1.1) hEq
    have h2 : S₁.2 ∩ bdryComponent4D B (S₁.1 ∪ S₁.2) = S₂.2 ∩ bdryComponent4D B (S₂.1 ∪ S₂.2) := congrArg (fun x => x.1.2) hEq
    have h3 : S₁.1 \ bdryComponent4D B (S₁.1 ∪ S₁.2) = S₂.1 \ bdryComponent4D B (S₂.1 ∪ S₂.2) := congrArg (fun x => x.2.1) hEq
    have h4 : S₁.2 \ bdryComponent4D B (S₁.1 ∪ S₁.2) = S₂.2 \ bdryComponent4D B (S₂.1 ∪ S₂.2) := congrArg (fun x => x.2.2) hEq
    exact Prod.ext (by rw [← inter_union_sdiff' S₁.1 _, ← inter_union_sdiff' S₂.1 _, h1, h3]) (by rw [← inter_union_sdiff' S₁.2 _, ← inter_union_sdiff' S₂.2 _, h2, h4])
  have hMaps : ∀ S ∈ P, decomp S ∈ Tcore ×ˢ (closedSurfaces4D L ×ˢ closedSurfaces4D L) := fun S hS => by
    set K := bdryComponent4D B (S.1 ∪ S.2); have hKSub : K ⊆ S.1 ∪ S.2 := fun x hx => (mem_bdryComponent4D_iff.mp hx).1
    have hUn : (S.1 ∩ K) ∪ (S.2 ∩ K) = K := by rw [← Finset.union_inter_distrib_right, Finset.inter_eq_right.mpr hKSub]
    refine Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨K.card, Finset.mem_Icc.mpr ⟨card_ge_timeDist_of_linked h₁ h₂ (hLinked S hS), Finset.card_le_univ K⟩,
      Finset.mem_biUnion.mpr ⟨K, bdryComponent_mem_frontierClusters B (S.1 ∪ S.2), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, Finset.mem_powerset.mpr Finset.inter_subset_right⟩, hUn⟩⟩⟩,
      Finset.mem_product.mpr ⟨sdiff_bdryComponent_closed Finset.subset_union_left (fun e he => (hZeroOut S hS e he).1), sdiff_bdryComponent_closed Finset.subset_union_right (fun e he => (hZeroOut S hS e he).2)⟩⟩
  have hTcoreEq : (∑ A ∈ Tcore, t ^ (A.1.card + A.2.card)) = ∑ m ∈ Finset.Icc d N, ∑ K ∈ frontierClusters F m, ∑ A ∈ corePairsOf K, t ^ (A.1.card + A.2.card) := by
    rw [Finset.sum_biUnion fun _ _ _ _ hne => Finset.disjoint_left.mpr fun A h1 h2 => by
      rcases Finset.mem_biUnion.mp h1 with ⟨K₁, hK1, hA1⟩; rcases Finset.mem_biUnion.mp h2 with ⟨K₂, hK2, hA2⟩
      exact hne ((mem_frontierClusters_iff.mp hK1).1.symm.trans (((Finset.mem_filter.mp hA1).2.symm.trans (Finset.mem_filter.mp hA2).2) ▸ (mem_frontierClusters_iff.mp hK2).1))]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_biUnion fun _ _ _ _ hne => Finset.disjoint_left.mpr fun A h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hFactor : (∑ S ∈ P, t ^ (S.1.card + S.2.card)) ≤ (∑ A ∈ Tcore, t ^ (A.1.card + A.2.card)) * (∑ C ∈ closedSurfaces4D L, t ^ C.card) ^ 2 := by
    calc ∑ S ∈ P, t ^ (S.1.card + S.2.card) = ∑ x ∈ P.image decomp, t ^ (x.1.1.card + x.1.2.card) * t ^ (x.2.1.card + x.2.2.card) := by
          rw [Finset.sum_image (fun x hx y hy h => hInj hx hy h)]; refine Finset.sum_congr rfl fun S _ => ?_; rw [← pow_add]; congr 1
          have := Finset.card_inter_add_card_sdiff S.1 (bdryComponent4D B (S.1 ∪ S.2)); have := Finset.card_inter_add_card_sdiff S.2 (bdryComponent4D B (S.1 ∪ S.2)); dsimp only [decomp]; omega
      _ ≤ ∑ x ∈ Tcore ×ˢ (closedSurfaces4D L ×ˢ closedSurfaces4D L), t ^ (x.1.1.card + x.1.2.card) * t ^ (x.2.1.card + x.2.2.card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hMaps) fun _ _ _ => mul_nonneg (pow_nonneg ht0 _) (pow_nonneg ht0 _)
      _ = (∑ A ∈ Tcore, t ^ (A.1.card + A.2.card)) * (∑ C ∈ closedSurfaces4D L, t ^ C.card) ^ 2 := by
          rw [Finset.sum_product]; dsimp only; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
          congr 1; rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']; exact Finset.sum_congr rfl fun x _ => pow_add t x.1.card x.2.card
  exact le_trans hFactor (mul_le_mul_of_nonneg_right (hTcoreEq ▸ core_sum_le F (card_pair_roots_le p₁ p₂) d N hβ hHighT) (sq_nonneg _))

noncomputable def glueballMassGapLower (β : ℝ) : ℝ := -Real.log ((2 : ℝ) ^ 22 * Real.tanh β)
noncomputable def glueballPrefactor (β : ℝ) : ℝ := (2 : ℝ) ^ 48 / (1 - (2 : ℝ) ^ 22 * Real.tanh β)
theorem glueballMassGapLower_pos {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 22 * Real.tanh β < 1) : 0 < glueballMassGapLower β := by
  unfold glueballMassGapLower; linarith [Real.log_neg (mul_pos (by positivity) (tanh_pos_of_pos hβ)) hHighT]
theorem glueballPrefactor_pos {β : ℝ} (hHighT : (2 : ℝ) ^ 22 * Real.tanh β < 1) : 0 < glueballPrefactor β := div_pos (by positivity) (by linarith)
/-- **Volume-Uniform Exponential Decay (Explicit Constants):** Independent of `L : Fin 4 → ℕ`. -/
theorem connPlaqCorr4D_uniform_exp_decay_explicit (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L) (h₁ : p₁.2.1 < 3) (h₂ : p₂.2.1 < 3)
    (hDist : 1 ≤ Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ))) {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 22 * Real.tanh β < 1) :
    |connPlaqCorr4D L p₁ p₂ β| ≤ glueballPrefactor β * Real.exp (-glueballMassGapLower β * (Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)) : ℝ)) := by
  classical
  have ⟨hDisj, hne⟩ := spatial_plaqs_disjoint_edges h₁ h₂ hDist
  set Z := ∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card; set M := glueballPrefactor β * ((2 : ℝ) ^ 22 * Real.tanh β) ^ plaqTimeDist p₁ p₂
  set P₁ := linkedPairs4D p₁ p₂ (spanningSurfaces4D {p₁, p₂} ×ˢ closedSurfaces4D L); set P₂ := linkedPairs4D p₁ p₂ (spanningSurfaces4D {p₁} ×ˢ spanningSurfaces4D {p₂})
  have hZpos : 0 < Z := closedSurfaces4D_sum_pos L β; have ht0 : 0 ≤ Real.tanh β := tanh_nonneg_of_nonneg (le_of_lt hβ)
  have hS1nonneg : 0 ≤ ∑ S ∈ P₁, (Real.tanh β) ^ (S.1.card + S.2.card) := Finset.sum_nonneg fun _ _ => pow_nonneg ht0 _
  have hS2nonneg : 0 ≤ ∑ T ∈ P₂, (Real.tanh β) ^ (T.1.card + T.2.card) := Finset.sum_nonneg fun _ _ => pow_nonneg ht0 _
  have hB1 : (∑ S ∈ P₁, (Real.tanh β) ^ (S.1.card + S.2.card)) ≤ M * Z ^ 2 := linked_pair_sum_le L h₁ h₂ P₁ (fun S hS => (Finset.mem_filter.mp hS).2) (fun S hS e he => by
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hS).1 with ⟨hA, hC⟩; have he1 : e ∉ plaq4DEdges p₁ := fun h => he (Finset.mem_union_left _ h); have he2 : e ∉ plaq4DEdges p₂ := fun h => he (Finset.mem_union_right _ h)
      exact ⟨by rw [(Finset.mem_filter.mp hA).2 e, boundary4D_pair_of_ne hne, boundary4D_singleton, boundary4D_singleton]; simp [he1, he2], (Finset.mem_filter.mp hC).2 e⟩) (le_of_lt hβ) hHighT
  have hB2 : (∑ T ∈ P₂, (Real.tanh β) ^ (T.1.card + T.2.card)) ≤ M * Z ^ 2 := linked_pair_sum_le L h₁ h₂ P₂ (fun T hT => (Finset.mem_filter.mp hT).2) (fun T hT e he => by
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hT).1 with ⟨hA1, hA2⟩; have he1 : e ∉ plaq4DEdges p₁ := fun h => he (Finset.mem_union_left _ h); have he2 : e ∉ plaq4DEdges p₂ := fun h => he (Finset.mem_union_right _ h)
      exact ⟨by rw [(Finset.mem_filter.mp hA1).2 e, boundary4D_singleton]; simp [he1], by rw [(Finset.mem_filter.mp hA2).2 e, boundary4D_singleton]; simp [he2]⟩) (le_of_lt hβ) hHighT
  have hExpEq : Real.exp (-glueballMassGapLower β * (plaqTimeDist p₁ p₂ : ℝ)) = ((2 : ℝ) ^ 22 * Real.tanh β) ^ plaqTimeDist p₁ p₂ := by
    rw [show -glueballMassGapLower β * (plaqTimeDist p₁ p₂ : ℝ) = (plaqTimeDist p₁ p₂ : ℝ) * Real.log ((2 : ℝ) ^ 22 * Real.tanh β) by unfold glueballMassGapLower; ring, ← Real.log_pow, Real.exp_log (pow_pos (mul_pos (by positivity) (tanh_pos_of_pos hβ)) _)]
  rw [connPlaqCorr4D_eq_linked_diff L hDisj hne β, abs_div, abs_of_pos (sq_pos_of_pos hZpos), div_le_iff₀ (sq_pos_of_pos hZpos),
    show Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)) = plaqTimeDist p₁ p₂ from rfl, hExpEq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- **Main Theorem (Volume-Uniform Strong-Coupling Glueball Mass-Gap Bound):** `C, m > 0` depend only on `β`. -/
theorem connPlaqCorr4D_uniform_exp_decay {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 22 * Real.tanh β < 1) :
    ∃ C > 0, ∃ m > 0, ∀ (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L), p₁.2.1 < 3 → p₂.2.1 < 3 →
      1 ≤ Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)) →
      |connPlaqCorr4D L p₁ p₂ β| ≤ C * Real.exp (-m * (Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)) : ℝ)) :=
  ⟨glueballPrefactor β, glueballPrefactor_pos hHighT, glueballMassGapLower β, glueballMassGapLower_pos hβ hHighT, fun L p₁ p₂ h₁ h₂ hDist => connPlaqCorr4D_uniform_exp_decay_explicit L p₁ p₂ h₁ h₂ hDist hβ hHighT⟩
end SwitchingAndClusterDecay

section SanityChecks
private lemma tanh_le_two_mul {β : ℝ} (hβ : 0 ≤ β) : Real.tanh β ≤ 2 * β := by
  have hE1 : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add]; simp
  have hE2 : Real.exp (-β) * Real.exp (-β) = Real.exp (-2 * β) := by rw [← Real.exp_add]; congr 1; ring
  have hDen : 0 < 1 + Real.exp (-2 * β) := by positivity
  have hEq : Real.tanh β = (1 - Real.exp (-2 * β)) / (1 + Real.exp (-2 * β)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_div_iff (by positivity) (ne_of_gt hDen)]
    calc (Real.exp β - Real.exp (-β)) * (1 + Real.exp (-2 * β)) = Real.exp β + (Real.exp β * Real.exp (-β)) * Real.exp (-β) - Real.exp (-β) - Real.exp (-β) * Real.exp (-2 * β) := by rw [← hE2]; ring
      _ = Real.exp β - (Real.exp β * Real.exp (-β)) * Real.exp (-β) + Real.exp (-β) - Real.exp (-β) * Real.exp (-2 * β) := by rw [hE1]; ring
      _ = (1 - Real.exp (-2 * β)) * (Real.exp β + Real.exp (-β)) := by rw [← hE2]; ring
  rw [hEq, div_le_iff₀ hDen]; have := Real.add_one_le_exp (-2 * β); nlinarith [Real.exp_pos (-2 * β)]
/-- Non-vacuity of the strong-coupling mass-gap window: `β = 1 / 2 ^ 24` lies inside it. -/
theorem coupling_window_inhabited : 0 < (1 : ℝ) / 2 ^ 24 ∧ (2 : ℝ) ^ 22 * Real.tanh ((1 : ℝ) / 2 ^ 24) < 1 :=
  ⟨by positivity, by nlinarith [tanh_le_two_mul (β := (1 : ℝ) / 2 ^ 24) (by positivity)]⟩
/-- Minimal 3D spatial×temporal cube lattice `L = ![1, 1, 0, 1]` (2 spatial, 4 temporal plaquettes). -/
abbrev cubeL : Fin 4 → ℕ := ![1, 1, 0, 1]
def cubeSpatialPlaq0 : Plaq4D cubeL := ⟨0, 1, ⟨rectSite4D 0 0 0 0, by decide, by decide, by decide⟩⟩
def cubeSpatialPlaq1 : Plaq4D cubeL := ⟨0, 1, ⟨rectSite4D 0 0 0 1, by decide, by decide, by decide⟩⟩
private def cubeTempQ0 : Plaq4D cubeL := ⟨0, 3, ⟨rectSite4D 0 0 0 0, by decide, by decide, by decide⟩⟩
private def cubeTempQ1 : Plaq4D cubeL := ⟨0, 3, ⟨rectSite4D 0 1 0 0, by decide, by decide, by decide⟩⟩
private def cubeTempR0 : Plaq4D cubeL := ⟨1, 3, ⟨rectSite4D 0 0 0 0, by decide, by decide, by decide⟩⟩
private def cubeTempR1 : Plaq4D cubeL := ⟨1, 3, ⟨rectSite4D 1 0 0 0, by decide, by decide, by decide⟩⟩
private lemma cubeL_plaq_cases (p : Plaq4D cubeL) :
    p = cubeSpatialPlaq0 ∨ p = cubeSpatialPlaq1 ∨ p = cubeTempQ0 ∨ p = cubeTempQ1 ∨ p = cubeTempR0 ∨ p = cubeTempR1 := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  have hP : ∀ (μ' ν' : Fin 4) (v' : Site4D cubeL) {h₁ h₂}, μ = μ' → ν = ν' → (v 0).1 = (v' 0).1 → (v 1).1 = (v' 1).1 → (v 3).1 = (v' 3).1 → (⟨μ, ν, ⟨v, h₁⟩⟩ : Plaq4D cubeL) = ⟨μ', ν', ⟨v', h₂⟩⟩ := fun μ' ν' v' _ _ hμ' hν' c0 c1 c3 => by
    subst hμ'; subst hν'; have hv : v = v' := funext fun ρ => Fin.ext (by fin_cases ρ; exact c0; exact c1; have := (v 2).2; have := (v' 2).2; simp [cubeL] at *; omega; exact c3); subst hv; rfl
  have hv0 := (v 0).2; have hv1 := (v 1).2; have hv3 := (v 3).2; simp [cubeL] at hμ hν hv0 hv1 hv3
  fin_cases μ <;> fin_cases ν <;> simp [cubeL] at hlt hμ hν
  · rcases (by omega : (v 3).1 = 0 ∨ (v 3).1 = 1) with h3 | h3
    · exact Or.inl (hP 0 1 (rectSite4D 0 0 0 0) rfl rfl (by simp [rectSite4D]; omega) (by simp [rectSite4D]; omega) (by simp [rectSite4D]; omega))
    · exact Or.inr (Or.inl (hP 0 1 (rectSite4D 0 0 0 1) rfl rfl (by simp [rectSite4D]; omega) (by simp [rectSite4D]; omega) (by simp [rectSite4D]; omega)))
  · rcases (by omega : (v 1).1 = 0 ∨ (v 1).1 = 1) with h1 | h1
    · exact Or.inr (Or.inr (Or.inl (hP 0 3 (rectSite4D 0 0 0 0) rfl rfl (by simp [rectSite4D]; omega) (by simp [rectSite4D]; omega) (by simp [rectSite4D]; omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hP 0 3 (rectSite4D 0 1 0 0) rfl rfl (by simp [rectSite4D]; omega) (by simp [rectSite4D]; omega) (by simp [rectSite4D]; omega)))))
  · rcases (by omega : (v 0).1 = 0 ∨ (v 0).1 = 1) with h0 | h0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hP 1 3 (rectSite4D 0 0 0 0) rfl rfl (by simp [rectSite4D]; omega) (by simp [rectSite4D]; omega) (by simp [rectSite4D]; omega))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hP 1 3 (rectSite4D 1 0 0 0) rfl rfl (by simp [rectSite4D]; omega) (by simp [rectSite4D]; omega) (by simp [rectSite4D]; omega))))))
private lemma cubeL_univ_eq : (Finset.univ : Finset (Plaq4D cubeL)) = {cubeSpatialPlaq0, cubeSpatialPlaq1, cubeTempQ0, cubeTempQ1, cubeTempR0, cubeTempR1} := by
  ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact cubeL_plaq_cases p
private lemma cubeL_card_univ : (Finset.univ : Finset (Plaq4D cubeL)).card = 6 := by rw [cubeL_univ_eq]; decide
private lemma cubeL_link_eq_iff (e₁ e₂ : Link4D cubeL) :
    e₁ = e₂ ↔ e₁.1 = e₂.1 ∧ (e₁.2.1 0).1 = (e₂.2.1 0).1 ∧ (e₁.2.1 1).1 = (e₂.2.1 1).1 ∧ (e₁.2.1 3).1 = (e₂.2.1 3).1 := by
  refine ⟨by rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩, ?_⟩; rcases e₁ with ⟨μ₁, ⟨v₁, h₁⟩⟩; rcases e₂ with ⟨μ₂, ⟨v₂, h₂⟩⟩; rintro ⟨rfl, c0, c1, c3⟩
  have hv : v₁ = v₂ := funext fun ρ => Fin.ext (by fin_cases ρ; exact c0; exact c1; have := (v₁ 2).2; have := (v₂ 2).2; simp [cubeL] at *; omega; exact c3); subst hv; rfl
private lemma cubeL_closedSurfaces : closedSurfaces4D cubeL = {∅, Finset.univ} := by
  have hUnivClosed : (Finset.univ : Finset (Plaq4D cubeL)) ∈ closedSurfaces4D cubeL := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ?_⟩; let U : Z2Config4D cubeL := fun e' => if e' = e then 1 else 0
    have hB := cube3Bianchi4D_identity U (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3) (rectSite4D 0 0 0 0) (by decide) (by decide) (by decide)
    have h1 : (⟨0, 1, ⟨stepSite (rectSite4D (L := cubeL) 0 0 0 0) 3 (by decide), by decide, by decide, by decide⟩⟩ : Plaq4D cubeL) = cubeSpatialPlaq1 := Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ρ => by fin_cases ρ <;> rfl)))))
    have h2 : (⟨0, 3, ⟨stepSite (rectSite4D (L := cubeL) 0 0 0 0) 1 (by decide), by decide, by decide, by decide⟩⟩ : Plaq4D cubeL) = cubeTempQ1 := Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ρ => by fin_cases ρ <;> rfl)))))
    have h3 : (⟨1, 3, ⟨stepSite (rectSite4D (L := cubeL) 0 0 0 0) 0 (by decide), by decide, by decide, by decide⟩⟩ : Plaq4D cubeL) = cubeTempR1 := Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ρ => by fin_cases ρ <;> rfl)))))
    rw [h1, h2, h3] at hB
    have hSum : (∑ p : Plaq4D cubeL, plaqZ2_4D U p) = 0 := by
      rw [cubeL_univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      change plaqZ2_4D U cubeSpatialPlaq0 + plaqZ2_4D U cubeSpatialPlaq1 + plaqZ2_4D U cubeTempQ0 + plaqZ2_4D U cubeTempQ1 + plaqZ2_4D U cubeTempR0 + plaqZ2_4D U cubeTempR1 = 0 at hB; rw [← hB]; ring
    rw [sum_plaqZ2_4D_eq_sum_boundary4D] at hSum; simpa [U, mul_ite] using hSum
  ext S; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hS => ?_, fun h => by rcases h with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by simp [boundary4D]⟩; exact hUnivClosed⟩
  have hMem : ∀ (e : Link4D cubeL) (p : Plaq4D cubeL), e ∈ plaq4DEdges p ↔
      e.1 = p.1 ∧ (e.2.1 0).1 = (p.2.2.1 0).1 ∧ (e.2.1 1).1 = (p.2.2.1 1).1 ∧ (e.2.1 3).1 = (p.2.2.1 3).1 ∨
      e.1 = p.2.1 ∧ (e.2.1 0).1 = (stepSite p.2.2.1 p.1 p.2.2.2.2.1 0).1 ∧ (e.2.1 1).1 = (stepSite p.2.2.1 p.1 p.2.2.2.2.1 1).1 ∧ (e.2.1 3).1 = (stepSite p.2.2.1 p.1 p.2.2.2.2.1 3).1 ∨
      e.1 = p.1 ∧ (e.2.1 0).1 = (stepSite p.2.2.1 p.2.1 p.2.2.2.2.2 0).1 ∧ (e.2.1 1).1 = (stepSite p.2.2.1 p.2.1 p.2.2.2.2.2 1).1 ∧ (e.2.1 3).1 = (stepSite p.2.2.1 p.2.1 p.2.2.2.2.2 3).1 ∨
      e.1 = p.2.1 ∧ (e.2.1 0).1 = (p.2.2.1 0).1 ∧ (e.2.1 1).1 = (p.2.2.1 1).1 ∧ (e.2.1 3).1 = (p.2.2.1 3).1 := fun e ⟨_, _, ⟨_, _, _, _⟩⟩ => by simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton, cubeL_link_eq_iff]
  have hEdgeIff : ∀ (e : Link4D cubeL) (a b : Plaq4D cubeL), a ≠ b → (∀ p : Plaq4D cubeL, e ∈ plaq4DEdges p ↔ p = a ∨ p = b) → (a ∈ S ↔ b ∈ S) := fun e a b hab hOnly => by
    have h0 := (Finset.mem_filter.mp hS).2 e
    have hR : boundary4D S e = ∑ p ∈ ({a, b} : Finset (Plaq4D cubeL)), if p ∈ S then (1 : ZMod 2) else 0 := by
      rw [boundary4D, show (∑ p ∈ S, if e ∈ plaq4DEdges p then (1 : ZMod 2) else 0) =
        ∑ p : Plaq4D cubeL, if p ∈ S then (if e ∈ plaq4DEdges p then (1 : ZMod 2) else 0) else 0 by rw [Finset.sum_ite_mem, Finset.univ_inter], ← Finset.sum_subset (Finset.subset_univ {a, b})]
      · exact Finset.sum_congr rfl fun p hp => by simp [(hOnly p).mpr (by simpa using hp)]
      · exact fun p _ hpNot => by simp [show e ∉ plaq4DEdges p from fun h => hpNot (by simpa using (hOnly p).mp h)]
    rw [hR, Finset.sum_pair hab] at h0; by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb] at h0 ⊢
  have hEq1 : cubeSpatialPlaq0 ∈ S ↔ cubeTempQ0 ∈ S := hEdgeIff ⟨0, ⟨rectSite4D 0 0 0 0, by decide⟩⟩ _ _ (by decide) fun p => by rcases cubeL_plaq_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hMem, cubeSpatialPlaq0, cubeSpatialPlaq1, cubeTempQ0, cubeTempQ1, cubeTempR0, cubeTempR1, stepSite, rectSite4D, Function.update] <;> decide
  have hEq2 : cubeSpatialPlaq0 ∈ S ↔ cubeTempQ1 ∈ S := hEdgeIff ⟨0, ⟨rectSite4D 0 1 0 0, by decide⟩⟩ _ _ (by decide) fun p => by rcases cubeL_plaq_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hMem, cubeSpatialPlaq0, cubeSpatialPlaq1, cubeTempQ0, cubeTempQ1, cubeTempR0, cubeTempR1, stepSite, rectSite4D, Function.update] <;> decide
  have hEq3 : cubeSpatialPlaq0 ∈ S ↔ cubeTempR0 ∈ S := hEdgeIff ⟨1, ⟨rectSite4D 0 0 0 0, by decide⟩⟩ _ _ (by decide) fun p => by rcases cubeL_plaq_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hMem, cubeSpatialPlaq0, cubeSpatialPlaq1, cubeTempQ0, cubeTempQ1, cubeTempR0, cubeTempR1, stepSite, rectSite4D, Function.update] <;> decide
  have hEq4 : cubeSpatialPlaq0 ∈ S ↔ cubeTempR1 ∈ S := hEdgeIff ⟨1, ⟨rectSite4D 1 0 0 0, by decide⟩⟩ _ _ (by decide) fun p => by rcases cubeL_plaq_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hMem, cubeSpatialPlaq0, cubeSpatialPlaq1, cubeTempQ0, cubeTempQ1, cubeTempR0, cubeTempR1, stepSite, rectSite4D, Function.update] <;> decide
  have hEq5 : cubeSpatialPlaq1 ∈ S ↔ cubeTempQ0 ∈ S := hEdgeIff ⟨0, ⟨rectSite4D 0 0 0 1, by decide⟩⟩ _ _ (by decide) fun p => by rcases cubeL_plaq_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hMem, cubeSpatialPlaq0, cubeSpatialPlaq1, cubeTempQ0, cubeTempQ1, cubeTempR0, cubeTempR1, stepSite, rectSite4D, Function.update] <;> decide
  by_cases h0 : cubeSpatialPlaq0 ∈ S
  · right; ext p; simp only [Finset.mem_univ, iff_true]; rcases cubeL_plaq_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  · left; ext p; simp only [Finset.notMem_empty, iff_false]; rcases cubeL_plaq_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
private lemma cubeL_spanningSurfaces (A : Finset (Plaq4D cubeL)) : spanningSurfaces4D A = {A, Finset.univ \ A} := by
  ext S; simp only [spanningSurfaces4D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  have hIff : (∀ e, boundary4D S e = boundary4D A e) ↔ symmDiff A S ∈ closedSurfaces4D cubeL := by
    simp only [closedSurfaces4D, Finset.mem_filter, Finset.mem_univ, true_and, boundary4D_symmDiff]
    refine ⟨fun h e => by rw [h e, z2_add_self], fun h e => ?_⟩
    calc boundary4D S e = boundary4D A e + (boundary4D A e + boundary4D S e) := by rw [← add_assoc, z2_add_self, zero_add]
      _ = boundary4D A e := by rw [h e, add_zero]
  rw [hIff, cubeL_closedSurfaces]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h => by rcases h with h | h; exact Or.inl (by rw [← symmDiff_symmDiff_cancel_left A S, h]; ext x; simp [Finset.mem_symmDiff]); exact Or.inr (by rw [← symmDiff_symmDiff_cancel_left A S, h]; ext x; simp [Finset.mem_symmDiff]),
    fun h => by rcases h with h | h <;> rw [h]; exact Or.inl (symmDiff_self A); exact Or.inr (by ext x; simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]; tauto)⟩
/-- **Exact Coupled 3-Cube Correlator:** `connPlaqCorr4D ![1,1,0,1] p₀ p₁ β = tanh^4 (1-tanh^2)^2 / (1+tanh^6)^2`. -/
theorem connPlaqCorr4D_cube_exact (β : ℝ) :
    connPlaqCorr4D cubeL cubeSpatialPlaq0 cubeSpatialPlaq1 β = (Real.tanh β) ^ 4 * (1 - (Real.tanh β) ^ 2) ^ 2 / (1 + (Real.tanh β) ^ 6) ^ 2 := by
  have hne : cubeSpatialPlaq0 ≠ cubeSpatialPlaq1 := by decide
  rw [connPlaqCorr4D, twoPlaqExpect4D_eq_ratio cubeL hne β, plaqExpect4D_eq_ratio, plaqExpect4D_eq_ratio, cubeL_closedSurfaces,
    cubeL_spanningSurfaces {cubeSpatialPlaq0, cubeSpatialPlaq1}, cubeL_spanningSurfaces {cubeSpatialPlaq0}, cubeL_spanningSurfaces {cubeSpatialPlaq1}]
  have hCardSdiff : ∀ A : Finset (Plaq4D cubeL), (Finset.univ \ A).card = 6 - A.card := fun A => by rw [Finset.card_sdiff, Finset.inter_univ, cubeL_card_univ]
  have hNeCard : ∀ {A B : Finset (Plaq4D cubeL)}, A.card ≠ B.card → A ≠ B := fun h hEq => h (congrArg Finset.card hEq)
  rw [Finset.sum_pair (hNeCard (by rw [hCardSdiff, Finset.card_pair hne]; decide)), Finset.sum_pair (hNeCard (by rw [cubeL_card_univ]; simp)),
    Finset.sum_pair (hNeCard (by rw [hCardSdiff]; simp)), Finset.sum_pair (hNeCard (by rw [hCardSdiff]; simp)),
    cubeL_card_univ, hCardSdiff, hCardSdiff, hCardSdiff, Finset.card_pair hne]
  simp only [Finset.card_empty, pow_zero, Finset.card_singleton]; norm_num
  have hPos : 0 < 1 + (Real.tanh β) ^ 6 := by positivity
  field_simp [ne_of_gt hPos]; ring
/-- **Nonzero Spatial-Coupling Positivity Sanity Check:** Strictly positive on `L = ![1, 1, 0, 1]` for all `β > 0`. -/
theorem connPlaqCorr4D_cube_pos {β : ℝ} (hβ : 0 < β) : 0 < connPlaqCorr4D cubeL cubeSpatialPlaq0 cubeSpatialPlaq1 β := by
  rw [connPlaqCorr4D_cube_exact]; have ht0 : 0 < Real.tanh β := tanh_pos_of_pos hβ; have ht1 : Real.tanh β < 1 := tanh_lt_one β
  have hSq : 0 < 1 - (Real.tanh β) ^ 2 := by nlinarith
  positivity
end SanityChecks
end EverythingIsALie.LatticeGauge.Z2D4
