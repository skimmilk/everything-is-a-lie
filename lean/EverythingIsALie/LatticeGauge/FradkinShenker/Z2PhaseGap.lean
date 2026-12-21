/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.FradkinShenker.Z2HiggsGap

/-!
# 4D `ℤ₂` Gauge–Higgs Lattice Theory: Small-`β` Strip, Fradkin–Shenker L-Region Mass Gap & Master Theorem

Completes the 4D Euclidean `ℤ₂` Fradkin–Shenker (1979) gauge–Higgs formalization:
- Exact high-temperature character expansion of 4D `ℤ₂` gauge–Higgs theory
  (`partitionFnProca4D_character_expansion`, `plaqSetExpectProca4D_eq_ht_ratio`).
- Exact plaquette-cluster switching cancellation (`connPlaqCorrProca4D_eq_linked_ht_diff`) and
  volume-uniform exponential decay across the entire small-`β` vertical strip
  (`2^22 * tanh β < 1`, ALL `κ ≥ 0`) (`connPlaqCorrGH4D_small_beta_exp_decay`).
- Connected **Fradkin–Shenker L-shaped mass-gapped confinement–Higgs region**
  (`fradkin_shenker_L_region_mass_gap`, `fradkin_shenker_confinement_higgs_connected`):
  unifies the small-`β` strip (`κ ∈ [0, ∞)`) and the deep-Higgs large-`κ` strip (`β ∈ [0, ∞)`)
  across their explicit overlap `(β₀, κ₀) = (1 / 2^24, 15)`.
- Concrete single-plaquette (`wilsonRectExpectGH4D_singlePlaq_exact`) and coupled 3-cube
  (`connPlaqCorrGH4D_cube_sanity`) sanity checks, and `fradkin_shenker_4d_z2_gauge_higgs_master`.
-/

namespace EverythingIsALie.LatticeGauge.FradkinShenkerZ2
open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.Z2D4 Filter Topology
open scoped BigOperators

/-! ### 1. Exact High-Temperature Character Expansion of 4D `ℤ₂` Gauge–Higgs -/

section HighTempExpansion
variable {L : Fin 4 → ℕ}

/-- High-temperature weight `(tanh β)^|S| * (tanh κ)^|∂(A Δ S)|` of a plaquette subset `S`. -/
noncomputable def htWeightGH4D (A : Finset (Plaq4D L)) (β κ : ℝ) (S : Finset (Plaq4D L)) : ℝ :=
  (Real.tanh β) ^ S.card * (Real.tanh κ) ^ (boundaryLinks4D (symmDiff A S)).card
noncomputable def htZGH4D (L : Fin 4 → ℕ) (β κ : ℝ) : ℝ := ∑ S : Finset (Plaq4D L), htWeightGH4D ∅ β κ S
private lemma tanh_nonneg_of_nonneg_ht {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x :=
  (eq_or_lt_of_le hx).elim (fun h => by rw [← h]; simp) (fun h => le_of_lt (tanh_pos_of_pos h))
lemma htWeightGH4D_nonneg (A : Finset (Plaq4D L)) {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (S : Finset (Plaq4D L)) :
    0 ≤ htWeightGH4D A β κ S := mul_nonneg (pow_nonneg (tanh_nonneg_of_nonneg_ht hβ) _) (pow_nonneg (tanh_nonneg_of_nonneg_ht hκ) _)
lemma htWeightGH4D_le_tanh_beta (A : Finset (Plaq4D L)) {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (S : Finset (Plaq4D L)) :
    htWeightGH4D A β κ S ≤ (Real.tanh β) ^ S.card := by
  have h1 : (Real.tanh κ) ^ (boundaryLinks4D (symmDiff A S)).card ≤ 1 := pow_le_one₀ (tanh_nonneg_of_nonneg_ht hκ) (tanh_lt_one κ).le
  have h2 : 0 ≤ (Real.tanh β) ^ S.card := pow_nonneg (tanh_nonneg_of_nonneg_ht hβ) _; unfold htWeightGH4D; nlinarith

private lemma boltzmannWeightProca4D_expand (β κ : ℝ) (U : Z2Config4D L) :
    boltzmannWeightProca4D β κ U =
      (Real.cosh β) ^ Fintype.card (Plaq4D L) * (Real.cosh κ) ^ Fintype.card (Link4D L) *
        ∑ S : Finset (Plaq4D L), ∑ M : Finset (Link4D L),
          (Real.tanh β) ^ S.card * (Real.tanh κ) ^ M.card *
            ((∏ p ∈ S, z2Spin (plaqZ2_4D U p)) * spinProd U M) := by
  have hE : ∀ (x : ℝ) (a : ZMod 2), Real.exp (x * z2Spin a) = Real.cosh x * (Real.tanh x * z2Spin a + 1) := fun x a => by
    have hC := ne_of_gt (Real.cosh_pos x)
    rw [exp_mul_z2Spin, Real.tanh_eq_sinh_div_cosh]; field_simp [hC]; ring
  have hP : Real.exp (β * ∑ p : Plaq4D L, z2Spin (plaqZ2_4D U p)) =
      (Real.cosh β) ^ Fintype.card (Plaq4D L) * ∑ S : Finset (Plaq4D L), (Real.tanh β) ^ S.card * ∏ p ∈ S, z2Spin (plaqZ2_4D U p) := by
    rw [Finset.mul_sum, Real.exp_sum]; simp_rw [hE, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; congr 1
    rw [Finset.prod_add, show (Finset.univ : Finset (Plaq4D L)).powerset = Finset.univ by ext; simp]
    exact Finset.sum_congr rfl fun S _ => by simp [Finset.prod_mul_distrib, Finset.prod_const]
  have hK : Real.exp (κ * ∑ e : Link4D L, z2Spin (U e)) =
      (Real.cosh κ) ^ Fintype.card (Link4D L) * ∑ M : Finset (Link4D L), (Real.tanh κ) ^ M.card * spinProd U M := by
    rw [Finset.mul_sum, Real.exp_sum]; simp_rw [hE, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; congr 1
    rw [Finset.prod_add, show (Finset.univ : Finset (Link4D L)).powerset = Finset.univ by ext; simp]
    exact Finset.sum_congr rfl fun M _ => by simp [Finset.prod_mul_distrib, Finset.prod_const, spinProd]
  rw [boltzmannWeightProca4D, procaAction4D, Real.exp_add, hP, hK,
    show ∀ (a b c d : ℝ), (a * b) * (c * d) = (a * c) * (b * d) from fun _ _ _ _ => by ring]
  congr 1; rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun M _ => by ring

private lemma sum_plaqProd_mul_spinProd (T : Finset (Plaq4D L)) (M : Finset (Link4D L)) :
    (∑ U : Z2Config4D L, (∏ p ∈ T, z2Spin (plaqZ2_4D U p)) * spinProd U M) =
      if M = boundaryLinks4D T then (Fintype.card (Z2Config4D L) : ℝ) else 0 := by
  have hEach : ∀ U : Z2Config4D L, (∏ p ∈ T, z2Spin (plaqZ2_4D U p)) * spinProd U M =
      spinProd U (symmDiff (boundaryLinks4D T) M) := fun U => by
    rw [← spinProd_mul_eq_symmDiff]; congr 1
    rw [← z2Spin_sum, sum_plaqZ2_4D_eq_sum_boundary4D, spinProd, ← z2Spin_sum]; congr 1
    rw [boundaryLinks4D, Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => by rcases z2_cases (boundary4D T e) with h | h <;> simp [h]
  have hEqIff : symmDiff (boundaryLinks4D T) M = ∅ ↔ M = boundaryLinks4D T := by
    simp only [Finset.ext_iff, Finset.notMem_empty, iff_false, Finset.mem_symmDiff]; constructor
    · intro h e; by_contra hne; have := h e; tauto
    · intro h e; have := h e; tauto
  simp_rw [hEach, sum_spinProd_eq, hEqIff]

private lemma plaqSet_proca_num_expand (A : Finset (Plaq4D L)) (β κ : ℝ) :
    (∑ U : Z2Config4D L, (∏ p ∈ A, z2Spin (plaqZ2_4D U p)) * boltzmannWeightProca4D β κ U) =
      (Fintype.card (Z2Config4D L) : ℝ) * (Real.cosh β) ^ Fintype.card (Plaq4D L) *
        (Real.cosh κ) ^ Fintype.card (Link4D L) * ∑ S : Finset (Plaq4D L), htWeightGH4D A β κ S := by
  have hMul : ∀ (U : Z2Config4D L) (B₁ B₂ : Finset (Plaq4D L)),
      (∏ p ∈ B₁, z2Spin (plaqZ2_4D U p)) * (∏ p ∈ B₂, z2Spin (plaqZ2_4D U p)) =
        ∏ p ∈ symmDiff B₁ B₂, z2Spin (plaqZ2_4D U p) := fun U B₁ B₂ => by
    rw [← z2Spin_sum, ← z2Spin_sum, ← z2Spin_sum, ← z2Spin_add]; congr 1
    have hR : ∀ S : Finset (Plaq4D L), (∑ p ∈ S, plaqZ2_4D U p) = ∑ p : Plaq4D L, if p ∈ S then plaqZ2_4D U p else 0 :=
      fun S => by rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hR B₁, hR B₂, hR (symmDiff B₁ B₂), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by by_cases h1 : p ∈ B₁ <;> by_cases h2 : p ∈ B₂ <;> simp [Finset.mem_symmDiff, h1, h2, z2_add_self]
  set c : ℝ := (Real.cosh β) ^ Fintype.card (Plaq4D L) * (Real.cosh κ) ^ Fintype.card (Link4D L)
  have hT : ∀ U : Z2Config4D L, (∏ p ∈ A, z2Spin (plaqZ2_4D U p)) * boltzmannWeightProca4D β κ U =
      c * ∑ S : Finset (Plaq4D L), ∑ M : Finset (Link4D L),
        ((Real.tanh β) ^ S.card * (Real.tanh κ) ^ M.card) *
          ((∏ p ∈ symmDiff A S, z2Spin (plaqZ2_4D U p)) * spinProd U M) := fun U => by
    rw [boltzmannWeightProca4D_expand, mul_left_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun S _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun M _ => ?_
      rw [← hMul U A S]; ring
  simp_rw [hT]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hInner : ∀ S : Finset (Plaq4D L),
      (∑ U : Z2Config4D L, ∑ M : Finset (Link4D L), ((Real.tanh β) ^ S.card * (Real.tanh κ) ^ M.card) *
          ((∏ p ∈ symmDiff A S, z2Spin (plaqZ2_4D U p)) * spinProd U M)) =
        (Fintype.card (Z2Config4D L) : ℝ) * htWeightGH4D A β κ S := fun S => by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, sum_plaqProd_mul_spinProd, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (boundaryLinks4D (symmDiff A S)), if_pos (Finset.mem_univ _)]
    unfold htWeightGH4D; ring
  simp_rw [hInner, ← Finset.mul_sum]; simp only [c]; ring

/-- **Exact High-Temperature Character Expansion of 4D `ℤ₂` Gauge–Higgs Partition Function.** -/
theorem partitionFnProca4D_character_expansion (L : Fin 4 → ℕ) (β κ : ℝ) :
    partitionFnProca4D L β κ = (Fintype.card (Z2Config4D L) : ℝ) * (Real.cosh β) ^ Fintype.card (Plaq4D L) * (Real.cosh κ) ^ Fintype.card (Link4D L) * htZGH4D L β κ := by
  simpa [partitionFnProca4D, htZGH4D] using plaqSet_proca_num_expand (L := L) ∅ β κ
theorem htZGH4D_pos (L : Fin 4 → ℕ) (β κ : ℝ) : 0 < htZGH4D L β κ := by
  have hZ := partitionFnProca4D_pos L β κ; rw [partitionFnProca4D_character_expansion] at hZ
  exact pos_of_mul_pos_right hZ (by positivity : 0 ≤ (Fintype.card (Z2Config4D L) : ℝ) * (Real.cosh β) ^ Fintype.card (Plaq4D L) * (Real.cosh κ) ^ Fintype.card (Link4D L))
/-- **Exact High-Temperature Character Ratio** for any plaquette product `∏_{p ∈ A} U_p`. -/
theorem plaqSetExpectProca4D_eq_ht_ratio (L : Fin 4 → ℕ) (A : Finset (Plaq4D L)) (β κ : ℝ) :
    expectProca4D L β κ (fun U => ∏ p ∈ A, z2Spin (plaqZ2_4D U p)) = (∑ S : Finset (Plaq4D L), htWeightGH4D A β κ S) / htZGH4D L β κ := by
  rw [expectProca4D, plaqSet_proca_num_expand, partitionFnProca4D_character_expansion]
  exact mul_div_mul_left _ _ (ne_of_gt (mul_pos (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩))
    (pow_pos (Real.cosh_pos β) _)) (pow_pos (Real.cosh_pos κ) _)))
end HighTempExpansion

/-! ### 2. Small-`β` Strip Mass Gap (Switching Cancellation + Bulk-Cancelling Klarner–Peierls) -/

section SmallBetaMassGap
variable {L : Fin 4 → ℕ}

private lemma plaqSharesEdge4D_refl (p : Plaq4D L) : plaqSharesEdge4D p p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  exact ⟨⟨μ, ⟨v, hμ⟩⟩, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩

private lemma htWeightGH4D_union_of_no_share (β κ : ℝ) {X' Y' A B X Y : Finset (Plaq4D L)}
    (hNoSh : ∀ p ∈ X', ∀ q ∈ Y', ¬ plaqSharesEdge4D p q)
    (hA : A ⊆ X') (hX : X ⊆ X') (hB : B ⊆ Y') (hY : Y ⊆ Y') :
    htWeightGH4D (A ∪ B) β κ (X ∪ Y) = htWeightGH4D A β κ X * htWeightGH4D B β κ Y := by
  have hDisj' : Disjoint X' Y' := Finset.disjoint_left.mpr fun p h1 h2 => hNoSh p h1 p h2 (plaqSharesEdge4D_refl p)
  have hDisjXY : Disjoint X Y := hDisj'.mono hX hY
  have hSDSubX : symmDiff A X ⊆ X' := fun p hp => (Finset.mem_symmDiff.mp hp).elim (fun h => hA h.1) (fun h => hX h.1)
  have hSDSubY : symmDiff B Y ⊆ Y' := fun p hp => (Finset.mem_symmDiff.mp hp).elim (fun h => hB h.1) (fun h => hY h.1)
  have hSDDisj : Disjoint (symmDiff A X) (symmDiff B Y) := hDisj'.mono hSDSubX hSDSubY
  have hSDEq : symmDiff (A ∪ B) (X ∪ Y) = symmDiff A X ∪ symmDiff B Y := by
    ext p; simp only [Finset.mem_symmDiff, Finset.mem_union]
    have hAB : ¬ (p ∈ A ∧ p ∈ B) := fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hDisj' (hA h1) (hB h2)
    have hAY : ¬ (p ∈ A ∧ p ∈ Y) := fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hDisj' (hA h1) (hY h2)
    have hBX : ¬ (p ∈ B ∧ p ∈ X) := fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hDisj' (hX h2) (hB h1)
    have hXY : ¬ (p ∈ X ∧ p ∈ Y) := fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hDisj' (hX h1) (hY h2)
    tauto
  have hBdryDisj : Disjoint (boundaryLinks4D (symmDiff A X)) (boundaryLinks4D (symmDiff B Y)) :=
    Finset.disjoint_left.mpr fun e h1 h2 => by
      have hEx : ∀ {S : Finset (Plaq4D L)}, e ∈ boundaryLinks4D S → ∃ p ∈ S, e ∈ plaq4DEdges p := fun {S} he => by
        by_contra hNone; push Not at hNone
        exact one_ne_zero ((Finset.mem_filter.mp he).2.symm.trans (Finset.sum_eq_zero fun p hp => by simp [hNone p hp]))
      rcases hEx h1 with ⟨p, hp, hep⟩; rcases hEx h2 with ⟨q, hq, heq⟩
      exact hNoSh p (hSDSubX hp) q (hSDSubY hq) ⟨e, hep, heq⟩
  have hBdryU : boundaryLinks4D (symmDiff (A ∪ B) (X ∪ Y)) = boundaryLinks4D (symmDiff A X) ∪ boundaryLinks4D (symmDiff B Y) := by
    ext e; simp only [boundaryLinks4D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      hSDEq, boundary4D_disjoint_union hSDDisj]
    by_cases h1 : boundary4D (symmDiff A X) e = 1
    · have h2 : boundary4D (symmDiff B Y) e = 0 := (z2_cases _).resolve_right fun h2 =>
        Finset.disjoint_left.mp hBdryDisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      simp [h1, h2]
    · have h10 : boundary4D (symmDiff A X) e = 0 := (z2_cases _).resolve_right h1
      simp [h10]
  unfold htWeightGH4D
  rw [Finset.card_union_of_disjoint hDisjXY, hBdryU, Finset.card_union_of_disjoint hBdryDisj, pow_add, pow_add]; ring

private lemma mem_bdryComponent4D_iff' {B : Finset (Link4D L)} {U : Finset (Plaq4D L)} {q : Plaq4D L} :
    q ∈ bdryComponent4D B U ↔ q ∈ U ∧ reachIn4D B U q := by unfold bdryComponent4D; simp
private lemma inter_union_sdiff_p (A C : Finset (Plaq4D L)) : (A ∩ C) ∪ (A \ C) = A := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
private lemma swapComp1_union' (p₁ : Plaq4D L) (S : Finset (Plaq4D L) × Finset (Plaq4D L)) :
    (swapComp1 p₁ S).1 ∪ (swapComp1 p₁ S).2 = S.1 ∪ S.2 := by
  ext x; simp only [swapComp1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
private lemma swapComp1_involutive' (p₁ : Plaq4D L) :
    Function.Involutive (swapComp1 p₁ : Finset (Plaq4D L) × Finset (Plaq4D L) → _) := fun ⟨S₁, S₂⟩ => by
  have hU := swapComp1_union' p₁ (S₁, S₂); unfold swapComp1 at hU ⊢; dsimp only at hU ⊢; rw [hU]
  apply Prod.ext <;> ext x <;> simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] <;> tauto

private lemma bdryComponent4D_no_share_outside (B : Finset (Link4D L)) (U : Finset (Plaq4D L)) {a b : Plaq4D L}
    (ha : a ∈ bdryComponent4D B U) (hb : b ∈ U \ bdryComponent4D B U) : ¬ plaqSharesEdge4D a b := fun hSh => by
  rcases mem_bdryComponent4D_iff'.mp ha with ⟨haU, r, hrU, hrB, hra⟩
  exact (Finset.mem_sdiff.mp hb).2 (mem_bdryComponent4D_iff'.mpr
    ⟨(Finset.mem_sdiff.mp hb).1, r, hrU, hrB, hra.tail ⟨haU, (Finset.mem_sdiff.mp hb).1, hSh⟩⟩)

private lemma swapComp1_htWeight_mul {p₁ p₂ : Plaq4D L} (hDisj : Disjoint (plaq4DEdges p₁) (plaq4DEdges p₂))
    (β κ : ℝ) (S : Finset (Plaq4D L) × Finset (Plaq4D L)) (hUn : ¬ areLinked4D p₁ p₂ (S.1 ∪ S.2)) :
    htWeightGH4D {p₁, p₂} β κ S.1 * htWeightGH4D ∅ β κ S.2 =
      htWeightGH4D {p₁} β κ (swapComp1 p₁ S).1 * htWeightGH4D {p₂} β κ (swapComp1 p₁ S).2 := by
  set C := comp1 p₁ (S.1 ∪ S.2); set X' := insert p₁ C; set Y' := insert p₂ ((S.1 ∪ S.2) \ C)
  have hNoSh : ∀ p ∈ X', ∀ q ∈ Y', ¬ plaqSharesEdge4D p q := fun p hp q hq hSh => by
    rcases Finset.mem_insert.mp hp with rfl | hpC <;> rcases Finset.mem_insert.mp hq with rfl | hqOut
    · rcases hSh with ⟨e, h1, h2⟩; exact Finset.disjoint_left.mp hDisj h1 h2
    · rcases hSh with ⟨e, hep1, heq⟩
      exact (Finset.mem_sdiff.mp hqOut).2 (mem_bdryComponent4D_iff'.mpr ⟨(Finset.mem_sdiff.mp hqOut).1, q, (Finset.mem_sdiff.mp hqOut).1, ⟨e, hep1, heq⟩, .refl⟩)
    · exact hUn ⟨p, hpC, let ⟨e, h1, h2⟩ := hSh; ⟨e, h2, h1⟩⟩
    · exact bdryComponent4D_no_share_outside (plaq4DEdges p₁) (S.1 ∪ S.2) hpC hqOut hSh
  have hSub1C : S.1 ∩ C ⊆ X' := Finset.inter_subset_right.trans (Finset.subset_insert _ _)
  have hSub2C : S.2 ∩ C ⊆ X' := Finset.inter_subset_right.trans (Finset.subset_insert _ _)
  have hSub1O : S.1 \ C ⊆ Y' := (Finset.sdiff_subset_sdiff Finset.subset_union_left Finset.Subset.rfl).trans (Finset.subset_insert _ _)
  have hSub2O : S.2 \ C ⊆ Y' := (Finset.sdiff_subset_sdiff Finset.subset_union_right Finset.Subset.rfl).trans (Finset.subset_insert _ _)
  have hp1X : ({p₁} : Finset (Plaq4D L)) ⊆ X' := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  have hp2Y : ({p₂} : Finset (Plaq4D L)) ⊆ Y' := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  have hPair : ({p₁, p₂} : Finset (Plaq4D L)) = {p₁} ∪ {p₂} := by ext; simp
  have hW1 : htWeightGH4D {p₁, p₂} β κ S.1 = htWeightGH4D {p₁} β κ (S.1 ∩ C) * htWeightGH4D {p₂} β κ (S.1 \ C) := by
    conv_lhs => rw [hPair, ← inter_union_sdiff_p S.1 C]
    exact htWeightGH4D_union_of_no_share β κ hNoSh hp1X hSub1C hp2Y hSub1O
  have hW2 : htWeightGH4D ∅ β κ S.2 = htWeightGH4D ∅ β κ (S.2 ∩ C) * htWeightGH4D ∅ β κ (S.2 \ C) := by
    conv_lhs => rw [show (∅ : Finset (Plaq4D L)) = ∅ ∪ ∅ from rfl, ← inter_union_sdiff_p S.2 C]
    exact htWeightGH4D_union_of_no_share β κ hNoSh (Finset.empty_subset _) hSub2C (Finset.empty_subset _) hSub2O
  have hT1 : htWeightGH4D {p₁} β κ (swapComp1 p₁ S).1 = htWeightGH4D {p₁} β κ (S.1 ∩ C) * htWeightGH4D ∅ β κ (S.2 \ C) := by
    unfold swapComp1; dsimp only; rw [show ({p₁} : Finset (Plaq4D L)) = {p₁} ∪ ∅ by simp]
    exact htWeightGH4D_union_of_no_share β κ hNoSh hp1X hSub1C (Finset.empty_subset _) hSub2O
  have hT2 : htWeightGH4D {p₂} β κ (swapComp1 p₁ S).2 = htWeightGH4D ∅ β κ (S.2 ∩ C) * htWeightGH4D {p₂} β κ (S.1 \ C) := by
    unfold swapComp1; dsimp only; rw [show ({p₂} : Finset (Plaq4D L)) = ∅ ∪ {p₂} by simp]
    exact htWeightGH4D_union_of_no_share β κ hNoSh (Finset.empty_subset _) hSub2C hp2Y hSub1O
  rw [hW1, hW2, hT1, hT2]; ring

noncomputable def linkedPlaqPairs4D (p₁ p₂ : Plaq4D L) : Finset (Finset (Plaq4D L) × Finset (Plaq4D L)) :=
  @Finset.filter _ (fun S : Finset (Plaq4D L) × Finset (Plaq4D L) => areLinked4D p₁ p₂ (S.1 ∪ S.2)) (Classical.decPred _) Finset.univ
private lemma sum_sub_eq_filter_of_swap {α : Type*} (U : Finset α) (P : α → Prop) [DecidablePred P] (f g : α → ℝ) (φ : α → α)
    (hInv : Function.Involutive φ) (hMem : ∀ x ∈ U, φ x ∈ U) (hPres : ∀ x, P (φ x) ↔ P x) (hEq : ∀ x ∈ U, ¬ P x → f x = g (φ x)) :
    (∑ x ∈ U, f x) - (∑ x ∈ U, g x) = (∑ x ∈ U.filter P, f x) - (∑ x ∈ U.filter P, g x) := by
  have hUn : ∑ x ∈ U.filter (fun x => ¬ P x), f x = ∑ x ∈ U.filter (fun x => ¬ P x), g x :=
    Finset.sum_bij (fun x _ => φ x)
      (fun x hx => Finset.mem_filter.mpr ⟨hMem x (Finset.mem_filter.mp hx).1, fun h => (Finset.mem_filter.mp hx).2 ((hPres x).mp h)⟩)
      (fun _ _ _ _ h => hInv.injective h)
      (fun y hy => ⟨φ y, Finset.mem_filter.mpr ⟨hMem y (Finset.mem_filter.mp hy).1, fun h => (Finset.mem_filter.mp hy).2 ((hPres y).mp h)⟩, hInv y⟩)
      (fun x hx => hEq x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
  have hF := (Finset.sum_filter_add_sum_filter_not U P f).symm; have hG := (Finset.sum_filter_add_sum_filter_not U P g).symm; linarith
private lemma connPlaqCorrProca4D_eq_ht_dup (L : Fin 4 → ℕ) {p₁ p₂ : Plaq4D L} (hne : p₁ ≠ p₂) (β κ : ℝ) :
    connPlaqCorrProca4D L p₁ p₂ β κ =
      ((∑ S : Finset (Plaq4D L) × Finset (Plaq4D L), htWeightGH4D {p₁, p₂} β κ S.1 * htWeightGH4D ∅ β κ S.2) -
       (∑ T : Finset (Plaq4D L) × Finset (Plaq4D L), htWeightGH4D {p₁} β κ T.1 * htWeightGH4D {p₂} β κ T.2)) / (htZGH4D L β κ) ^ 2 := by
  have hZ : htZGH4D L β κ ≠ 0 := ne_of_gt (htZGH4D_pos L β κ)
  have h1 : plaqExpectProca4D L p₁ β κ = (∑ S : Finset (Plaq4D L), htWeightGH4D {p₁} β κ S) / htZGH4D L β κ := by simpa [plaqExpectProca4D] using plaqSetExpectProca4D_eq_ht_ratio L {p₁} β κ
  have h2 : plaqExpectProca4D L p₂ β κ = (∑ S : Finset (Plaq4D L), htWeightGH4D {p₂} β κ S) / htZGH4D L β κ := by simpa [plaqExpectProca4D] using plaqSetExpectProca4D_eq_ht_ratio L {p₂} β κ
  have h12 : twoPlaqExpectProca4D L p₁ p₂ β κ = (∑ S : Finset (Plaq4D L), htWeightGH4D {p₁, p₂} β κ S) / htZGH4D L β κ := by simpa [twoPlaqExpectProca4D, Finset.prod_pair hne] using plaqSetExpectProca4D_eq_ht_ratio L {p₁, p₂} β κ
  have hP : ∀ (u v : Finset (Plaq4D L) → ℝ), (∑ S : Finset (Plaq4D L) × Finset (Plaq4D L), u S.1 * v S.2) = (∑ S : Finset (Plaq4D L), u S) * (∑ T : Finset (Plaq4D L), v T) := fun u v => by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [connPlaqCorrProca4D, h12, h1, h2, hP (htWeightGH4D {p₁, p₂} β κ) (htWeightGH4D ∅ β κ), hP (htWeightGH4D {p₁} β κ) (htWeightGH4D {p₂} β κ),
    show (∑ S : Finset (Plaq4D L), htWeightGH4D ∅ β κ S) = htZGH4D L β κ from rfl]; field_simp [hZ]
/-- **Exact Small-`β` Switching Cancellation (All `β, κ ∈ ℝ`):** All pairs `(S₁, S₂)` not linking
`p₁` and `p₂` cancel identically in the high-temperature expansion of `connPlaqCorrProca4D`. -/
theorem connPlaqCorrProca4D_eq_linked_ht_diff (L : Fin 4 → ℕ) {p₁ p₂ : Plaq4D L}
    (hDisj : Disjoint (plaq4DEdges p₁) (plaq4DEdges p₂)) (hne : p₁ ≠ p₂) (β κ : ℝ) :
    connPlaqCorrProca4D L p₁ p₂ β κ =
      ((∑ S ∈ linkedPlaqPairs4D p₁ p₂, htWeightGH4D {p₁, p₂} β κ S.1 * htWeightGH4D ∅ β κ S.2) -
       (∑ T ∈ linkedPlaqPairs4D p₁ p₂, htWeightGH4D {p₁} β κ T.1 * htWeightGH4D {p₂} β κ T.2)) / (htZGH4D L β κ) ^ 2 := by
  rw [connPlaqCorrProca4D_eq_ht_dup L hne β κ]; refine congrArg (· / (htZGH4D L β κ) ^ 2) ?_
  have hL : linkedPlaqPairs4D p₁ p₂ = @Finset.filter _ (fun S : Finset (Plaq4D L) × Finset (Plaq4D L) => areLinked4D p₁ p₂ (S.1 ∪ S.2)) (Classical.decPred _) Finset.univ := rfl
  rw [hL]; exact @sum_sub_eq_filter_of_swap _ Finset.univ
    (fun S : Finset (Plaq4D L) × Finset (Plaq4D L) => areLinked4D p₁ p₂ (S.1 ∪ S.2)) (Classical.decPred _)
    (fun S => htWeightGH4D {p₁, p₂} β κ S.1 * htWeightGH4D ∅ β κ S.2)
    (fun T => htWeightGH4D {p₁} β κ T.1 * htWeightGH4D {p₂} β κ T.2)
    (swapComp1 p₁) (swapComp1_involutive' p₁) (fun _ _ => Finset.mem_univ _)
    (fun S => by rw [swapComp1_union']) (fun S _ hUn => swapComp1_htWeight_mul hDisj β κ S hUn)

private noncomputable def plaqFrontier (F : Finset (Plaq4D L)) (m : ℕ) : Finset (Finset (Plaq4D L)) := by
  classical exact Finset.univ.filter fun S => S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (adjIn4D S) p q
private lemma mem_plaqFrontier_iff {F S : Finset (Plaq4D L)} {m : ℕ} :
    S ∈ plaqFrontier F m ↔ S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (adjIn4D S) p q := by unfold plaqFrontier; simp
private lemma card_plaqFrontier_le : ∀ (m : ℕ) (F : Finset (Plaq4D L)), (plaqFrontier F m).card ≤ 2 ^ F.card * (2 ^ 20) ^ m
  | 0, F => by
    classical
    calc (plaqFrontier F 0).card ≤ ({∅} : Finset (Finset (Plaq4D L))).card :=
            Finset.card_le_card fun S hS => Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (mem_plaqFrontier_iff.mp hS).1)
      _ ≤ 2 ^ F.card * (2 ^ 20) ^ 0 := by simp; exact Nat.one_le_pow _ _ (by omega)
  | m + 1, F => by
    classical
    suffices hRec : ∀ (k : ℕ) (G : Finset (Plaq4D L)), G.card = k → (plaqFrontier G (m + 1)).card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) from hRec F.card F rfl
    intro k; induction k with
    | zero =>
      intro G hG; have hEmp : plaqFrontier G (m + 1) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS => by
        rcases mem_plaqFrontier_iff.mp hS with ⟨hCardS, hReach⟩; rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨q, hq⟩
        rcases hReach q hq with ⟨p, _, hpG, _⟩; rw [Finset.card_eq_zero.mp hG] at hpG; exact Finset.notMem_empty p hpG
      rw [hEmp]; simp
    | succ k ihK =>
      intro G hG; rcases Finset.card_pos.mp (by omega : 0 < G.card) with ⟨r, hrG⟩
      set G' := G.erase r; have hG'Card : G'.card = k := by rw [Finset.card_erase_of_mem hrG, hG]; omega
      set C1 := (plaqFrontier G (m + 1)).filter (fun S => r ∈ S); set C0 := (plaqFrontier G (m + 1)).filter (fun S => r ∉ S)
      have hSplit : (plaqFrontier G (m + 1)).card = C1.card + C0.card := by
        simp only [C1, C0, Finset.card_filter, ← Finset.sum_add_distrib]
        calc (plaqFrontier G (m + 1)).card = ∑ _S ∈ plaqFrontier G (m + 1), 1 := by simp
          _ = ∑ S ∈ plaqFrontier G (m + 1), ((if r ∈ S then 1 else 0) + if r ∉ S then 1 else 0) :=
            Finset.sum_congr rfl fun S _ => by by_cases h : r ∈ S <;> simp [h]
      have hC0 : C0.card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) := le_trans (Finset.card_le_card fun S hS => by
        rcases Finset.mem_filter.mp hS with ⟨hFC, hrNot⟩; rcases mem_plaqFrontier_iff.mp hFC with ⟨hCard, hReach⟩
        refine mem_plaqFrontier_iff.mpr ⟨hCard, fun q hq => ?_⟩
        rcases hReach q hq with ⟨p, hpS, hpG, hpq⟩; exact ⟨p, hpS, Finset.mem_erase.mpr ⟨fun hEq => hrNot (hEq ▸ hpS), hpG⟩, hpq⟩) (ihK G' hG'Card)
      have hC1 : C1.card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) := by
        have hMaps : ∀ S ∈ C1, S.erase r ∈ plaqFrontier (G' ∪ plaqNeighbors4D r) m := fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hFC, hrS⟩; rcases mem_plaqFrontier_iff.mp hFC with ⟨hCard, hReach⟩
          refine mem_plaqFrontier_iff.mpr ⟨by rw [Finset.card_erase_of_mem hrS, hCard]; omega, fun q hq => ?_⟩
          rcases Finset.mem_erase.mp hq with ⟨hqr, hqS⟩; rcases hReach q hqS with ⟨p₀, hp₀S, hp₀G, hPath⟩
          have hLift : ∀ {b}, Relation.ReflTransGen (adjIn4D S) p₀ b → b ≠ r →
              ∃ p ∈ S.erase r, p ∈ G' ∪ plaqNeighbors4D r ∧ Relation.ReflTransGen (adjIn4D (S.erase r)) p b := by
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
        calc C1.card ≤ (plaqFrontier (G' ∪ plaqNeighbors4D r) m).card := Finset.card_le_card_of_injOn _ hMaps hInj
          _ ≤ 2 ^ (G' ∪ plaqNeighbors4D r).card * (2 ^ 20) ^ m := card_plaqFrontier_le m _
          _ ≤ 2 ^ (k + 20) * (2 ^ 20) ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hCardU)
          _ = 2 ^ k * (2 ^ 20) ^ (m + 1) := by rw [pow_add, mul_assoc, ← pow_succ']
      rw [hSplit, pow_succ]; linarith

private noncomputable def plaqCorePairs (K : Finset (Plaq4D L)) : Finset (Finset (Plaq4D L) × Finset (Plaq4D L)) :=
  (K.powerset ×ˢ K.powerset).filter (fun A => A.1 ∪ A.2 = K)
private lemma geom_sum_range_le_ht {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) : (∑ k ∈ Finset.range n, q ^ k) ≤ 1 / (1 - q) := by
  have hId : (1 - q) * (∑ k ∈ Finset.range n, q ^ k) = 1 - q ^ n := by induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [le_div_iff₀' (by linarith : 0 < 1 - q), hId]; linarith [pow_nonneg hq0 n]

private lemma plaq_core_sum_le (F : Finset (Plaq4D L)) (hF : F.card ≤ 48) (d N : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 22 * Real.tanh β < 1) :
    (∑ m ∈ Finset.Icc d N, ∑ K ∈ plaqFrontier F m, ∑ A ∈ plaqCorePairs K, (Real.tanh β) ^ (A.1.card + A.2.card)) ≤
      (2 : ℝ) ^ 48 / (1 - (2 : ℝ) ^ 22 * Real.tanh β) * ((2 : ℝ) ^ 22 * Real.tanh β) ^ d := by
  classical set t := Real.tanh β; set q := (2 : ℝ) ^ 22 * t
  have ht0 : 0 ≤ t := tanh_nonneg_of_nonneg_ht hβ; have ht1 : t ≤ 1 := (tanh_lt_one β).le; have hq0 : 0 ≤ q := by positivity
  have hStep : ∀ m ∈ Finset.Icc d N, (∑ K ∈ plaqFrontier F m, ∑ A ∈ plaqCorePairs K, t ^ (A.1.card + A.2.card)) ≤ (2 : ℝ) ^ 48 * q ^ m := fun m _ => by
    have hIn : ∀ K ∈ plaqFrontier F m, (∑ A ∈ plaqCorePairs K, t ^ (A.1.card + A.2.card)) ≤ ((2 : ℝ) ^ 2) ^ m * t ^ m := fun K hK => by
      have hKm : K.card = m := (mem_plaqFrontier_iff.mp hK).1
      calc ∑ A ∈ plaqCorePairs K, t ^ (A.1.card + A.2.card) ≤ ∑ _A ∈ plaqCorePairs K, t ^ m := Finset.sum_le_sum fun A hA =>
              pow_le_pow_of_le_one ht0 ht1 (by rw [← hKm, ← (Finset.mem_filter.mp hA).2]; exact Finset.card_union_le A.1 A.2)
        _ = ((plaqCorePairs K).card : ℝ) * t ^ m := by simp
        _ ≤ ((2 : ℝ) ^ 2) ^ m * t ^ m := mul_le_mul_of_nonneg_right (by
            have hC : (plaqCorePairs K).card ≤ (2 ^ 2) ^ m := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp [hKm, ← mul_pow])
            exact_mod_cast hC) (pow_nonneg ht0 m)
    calc _ ≤ ∑ _K ∈ plaqFrontier F m, ((2 : ℝ) ^ 2) ^ m * t ^ m := Finset.sum_le_sum hIn
      _ = ((plaqFrontier F m).card : ℝ) * (((2 : ℝ) ^ 2) ^ m * t ^ m) := by simp
      _ ≤ ((2 : ℝ) ^ 48 * ((2 : ℝ) ^ 20) ^ m) * (((2 : ℝ) ^ 2) ^ m * t ^ m) := mul_le_mul_of_nonneg_right (by
          exact_mod_cast le_trans (card_plaqFrontier_le m F) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hF))) (by positivity)
      _ = (2 : ℝ) ^ 48 * q ^ m := by simp only [q]; rw [mul_assoc, ← mul_assoc (((2 : ℝ) ^ 20) ^ m), ← mul_pow, ← mul_pow]; norm_num
  have hGeom : (∑ m ∈ Finset.Icc d N, q ^ m) ≤ q ^ d / (1 - q) := by
    by_cases hLe : d ≤ N
    · have hR : (∑ m ∈ Finset.Icc d N, q ^ m) = q ^ d * ∑ k ∈ Finset.range (N + 1 - d), q ^ k := by
        rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => d + k) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
          (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - d, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_add])).symm
      rw [hR, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (geom_sum_range_le_ht hq0 hHighT _) (pow_nonneg hq0 _)
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg (pow_nonneg hq0 _) (by linarith)
  calc _ ≤ ∑ m ∈ Finset.Icc d N, (2 : ℝ) ^ 48 * q ^ m := Finset.sum_le_sum hStep
    _ = (2 : ℝ) ^ 48 * ∑ m ∈ Finset.Icc d N, q ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ 48 * (q ^ d / (1 - q)) := mul_le_mul_of_nonneg_left hGeom (by positivity)
    _ = (2 : ℝ) ^ 48 / (1 - q) * q ^ d := by ring

private lemma linked_ht_sum_le (L : Fin 4 → ℕ) {p₁ p₂ : Plaq4D L} (h₁ : p₁.2.1 < 3) (h₂ : p₂.2.1 < 3)
    {A₁ A₂ : Finset (Plaq4D L)} (hA₁ : A₁ ⊆ {p₁, p₂}) (hA₂ : A₂ ⊆ {p₁, p₂})
    {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (hHighT : (2 : ℝ) ^ 22 * Real.tanh β < 1) :
    (∑ S ∈ linkedPlaqPairs4D p₁ p₂, htWeightGH4D A₁ β κ S.1 * htWeightGH4D A₂ β κ S.2) ≤
      (glueballPrefactor β * ((2 : ℝ) ^ 22 * Real.tanh β) ^ plaqTimeDist p₁ p₂) * (htZGH4D L β κ) ^ 2 := by
  classical
  set B := plaq4DEdges p₁ ∪ plaq4DEdges p₂; set F := B.biUnion incidentPlaqs4D; set t := Real.tanh β
  set d := plaqTimeDist p₁ p₂; set N := Fintype.card (Plaq4D L); set P := linkedPlaqPairs4D p₁ p₂
  have ht0 : 0 ≤ t := tanh_nonneg_of_nonneg_ht hβ
  have hFcard : F.card ≤ 48 := by
    have hE : ∀ p : Plaq4D L, (plaq4DEdges p).card ≤ 4 := fun ⟨_, _, ⟨_, _, _, _⟩⟩ =>
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))))
    calc F.card ≤ ∑ e ∈ B, (incidentPlaqs4D e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ B, 6 := Finset.sum_le_sum fun e _ => card_incidentPlaqs4D_le_six e
      _ = B.card * 6 := by simp
      _ ≤ 48 := by have hB : B.card ≤ (plaq4DEdges p₁).card + (plaq4DEdges p₂).card := Finset.card_union_le _ _; have := hE p₁; have := hE p₂; omega
  set Tcore := (Finset.Icc d N).biUnion (fun m => (plaqFrontier F m).biUnion plaqCorePairs)
  let decomp : Finset (Plaq4D L) × Finset (Plaq4D L) → (Finset (Plaq4D L) × Finset (Plaq4D L)) × (Finset (Plaq4D L) × Finset (Plaq4D L)) :=
    fun S => let K := bdryComponent4D B (S.1 ∪ S.2); ((S.1 ∩ K, S.2 ∩ K), (S.1 \ K, S.2 \ K))
  have hInj : Set.InjOn decomp P := fun S₁ _ S₂ _ hEq => by
    have h1 : S₁.1 ∩ bdryComponent4D B (S₁.1 ∪ S₁.2) = S₂.1 ∩ bdryComponent4D B (S₂.1 ∪ S₂.2) := congrArg (fun x => x.1.1) hEq
    have h2 : S₁.2 ∩ bdryComponent4D B (S₁.1 ∪ S₁.2) = S₂.2 ∩ bdryComponent4D B (S₂.1 ∪ S₂.2) := congrArg (fun x => x.1.2) hEq
    have h3 : S₁.1 \ bdryComponent4D B (S₁.1 ∪ S₁.2) = S₂.1 \ bdryComponent4D B (S₂.1 ∪ S₂.2) := congrArg (fun x => x.2.1) hEq
    have h4 : S₁.2 \ bdryComponent4D B (S₁.1 ∪ S₁.2) = S₂.2 \ bdryComponent4D B (S₂.1 ∪ S₂.2) := congrArg (fun x => x.2.2) hEq
    exact Prod.ext (by rw [← inter_union_sdiff_p S₁.1 _, ← inter_union_sdiff_p S₂.1 _, h1, h3])
      (by rw [← inter_union_sdiff_p S₁.2 _, ← inter_union_sdiff_p S₂.2 _, h2, h4])
  have hMaps : ∀ S ∈ P, decomp S ∈ Tcore ×ˢ (Finset.univ ×ˢ Finset.univ) := fun S hS => by
    set K := bdryComponent4D B (S.1 ∪ S.2); have hKSub : K ⊆ S.1 ∪ S.2 := fun x hx => (mem_bdryComponent4D_iff'.mp hx).1
    have hUn : (S.1 ∩ K) ∪ (S.2 ∩ K) = K := by rw [← Finset.union_inter_distrib_right, Finset.inter_eq_right.mpr hKSub]
    have hKFront : K ∈ plaqFrontier F K.card := mem_plaqFrontier_iff.mpr ⟨rfl, fun q hq => by
      rcases (mem_bdryComponent4D_iff'.mp hq).2 with ⟨r, hrU, ⟨e, heB, her⟩, hrq⟩; clear hq
      have hSub : ∀ {x}, Relation.ReflTransGen (adjIn4D (S.1 ∪ S.2)) r x → x ∈ K := fun hrx =>
        mem_bdryComponent4D_iff'.mpr ⟨(by cases hrx with | refl => exact hrU | tail _ h => exact h.2.1), r, hrU, ⟨e, heB, her⟩, hrx⟩
      have hLift : Relation.ReflTransGen (adjIn4D K) r q := by
        induction hrq with | refl => exact .refl | @tail a b hra hab ih => exact ih.tail ⟨hSub hra, hSub (hra.tail hab), hab.2.2⟩
      exact ⟨r, mem_bdryComponent4D_iff'.mpr ⟨hrU, r, hrU, ⟨e, heB, her⟩, .refl⟩, Finset.mem_biUnion.mpr ⟨e, heB, mem_incidentPlaqs4D_of_mem_edges her⟩, hLift⟩⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨K.card, Finset.mem_Icc.mpr ⟨card_ge_timeDist_of_linked h₁ h₂ (Finset.mem_filter.mp hS).2, Finset.card_le_univ K⟩,
      Finset.mem_biUnion.mpr ⟨K, hKFront, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, Finset.mem_powerset.mpr Finset.inter_subset_right⟩, hUn⟩⟩⟩, Finset.mem_univ _⟩
  have hWLe : ∀ S : Finset (Plaq4D L) × Finset (Plaq4D L),
      htWeightGH4D A₁ β κ S.1 * htWeightGH4D A₂ β κ S.2 ≤
        t ^ ((decomp S).1.1.card + (decomp S).1.2.card) * (htWeightGH4D ∅ β κ (decomp S).2.1 * htWeightGH4D ∅ β κ (decomp S).2.2) := fun S => by
    set K := bdryComponent4D B (S.1 ∪ S.2); set X' := ({p₁, p₂} : Finset (Plaq4D L)) ∪ K; set Y' := (S.1 ∪ S.2) \ K
    have hNoSh : ∀ p ∈ X', ∀ q ∈ Y', ¬ plaqSharesEdge4D p q := fun p hp q hq hSh => by
      rcases Finset.mem_union.mp hp with hp12 | hpK
      · rcases hSh with ⟨e, hep, heq⟩
        have heB : e ∈ B := by rcases Finset.mem_insert.mp hp12 with rfl | hp2; exact Finset.mem_union_left _ hep; rw [Finset.mem_singleton] at hp2; subst hp2; exact Finset.mem_union_right _ hep
        exact (Finset.mem_sdiff.mp hq).2 (mem_bdryComponent4D_iff'.mpr ⟨(Finset.mem_sdiff.mp hq).1, q, (Finset.mem_sdiff.mp hq).1, ⟨e, heB, heq⟩, .refl⟩)
      · exact bdryComponent4D_no_share_outside B (S.1 ∪ S.2) hpK hq hSh
    have hF1 : htWeightGH4D A₁ β κ S.1 = htWeightGH4D A₁ β κ (S.1 ∩ K) * htWeightGH4D ∅ β κ (S.1 \ K) := by
      conv_lhs => rw [show A₁ = A₁ ∪ ∅ by simp, ← inter_union_sdiff_p S.1 K]
      exact htWeightGH4D_union_of_no_share β κ hNoSh (hA₁.trans Finset.subset_union_left) (Finset.inter_subset_right.trans Finset.subset_union_right)
        (Finset.empty_subset _) (Finset.sdiff_subset_sdiff Finset.subset_union_left Finset.Subset.rfl)
    have hF2 : htWeightGH4D A₂ β κ S.2 = htWeightGH4D A₂ β κ (S.2 ∩ K) * htWeightGH4D ∅ β κ (S.2 \ K) := by
      conv_lhs => rw [show A₂ = A₂ ∪ ∅ by simp, ← inter_union_sdiff_p S.2 K]
      exact htWeightGH4D_union_of_no_share β κ hNoSh (hA₂.trans Finset.subset_union_left) (Finset.inter_subset_right.trans Finset.subset_union_right)
        (Finset.empty_subset _) (Finset.sdiff_subset_sdiff Finset.subset_union_right Finset.Subset.rfl)
    rw [hF1, hF2, show ∀ a b c d : ℝ, (a * b) * (c * d) = (a * c) * (b * d) from fun _ _ _ _ => by ring, pow_add]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (htWeightGH4D_nonneg ∅ hβ hκ _) (htWeightGH4D_nonneg ∅ hβ hκ _))
    exact mul_le_mul (htWeightGH4D_le_tanh_beta A₁ hβ hκ _) (htWeightGH4D_le_tanh_beta A₂ hβ hκ _) (htWeightGH4D_nonneg A₂ hβ hκ _) (pow_nonneg ht0 _)
  have hTcoreEq : (∑ A ∈ Tcore, t ^ (A.1.card + A.2.card)) = ∑ m ∈ Finset.Icc d N, ∑ K ∈ plaqFrontier F m, ∑ A ∈ plaqCorePairs K, t ^ (A.1.card + A.2.card) := by
    rw [Finset.sum_biUnion fun _ _ _ _ hne => Finset.disjoint_left.mpr fun A h1 h2 => by
      rcases Finset.mem_biUnion.mp h1 with ⟨K₁, hK1, hA1⟩; rcases Finset.mem_biUnion.mp h2 with ⟨K₂, hK2, hA2⟩
      exact hne ((mem_plaqFrontier_iff.mp hK1).1.symm.trans (((Finset.mem_filter.mp hA1).2.symm.trans (Finset.mem_filter.mp hA2).2) ▸ (mem_plaqFrontier_iff.mp hK2).1))]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_biUnion fun _ _ _ _ hne => Finset.disjoint_left.mpr fun A h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  let g : (Finset (Plaq4D L) × Finset (Plaq4D L)) × (Finset (Plaq4D L) × Finset (Plaq4D L)) → ℝ :=
    fun x => t ^ (x.1.1.card + x.1.2.card) * (htWeightGH4D ∅ β κ x.2.1 * htWeightGH4D ∅ β κ x.2.2)
  have hFactor : (∑ S ∈ P, htWeightGH4D A₁ β κ S.1 * htWeightGH4D A₂ β κ S.2) ≤ (∑ A ∈ Tcore, t ^ (A.1.card + A.2.card)) * (htZGH4D L β κ) ^ 2 := by
    calc _ ≤ ∑ S ∈ P, g (decomp S) := Finset.sum_le_sum fun S _ => hWLe S
      _ = ∑ x ∈ P.image decomp, g x := (Finset.sum_image (f := g) (fun x hx y hy h => hInj hx hy h)).symm
      _ ≤ ∑ x ∈ Tcore ×ˢ (Finset.univ ×ˢ Finset.univ), g x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hMaps) fun _ _ _ =>
          mul_nonneg (pow_nonneg ht0 _) (mul_nonneg (htWeightGH4D_nonneg ∅ hβ hκ _) (htWeightGH4D_nonneg ∅ hβ hκ _))
      _ = (∑ A ∈ Tcore, t ^ (A.1.card + A.2.card)) * (htZGH4D L β κ) ^ 2 := by
          simp only [g]; rw [Finset.sum_product]; dsimp only; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]; congr 1
          rw [sq, htZGH4D, Finset.sum_mul_sum, ← Finset.sum_product']
  exact hFactor.trans (mul_le_mul_of_nonneg_right (hTcoreEq ▸ plaq_core_sum_le F hFcard d N hβ hHighT) (sq_nonneg _))

/-- **Volume-Uniform Small-`β` Strip Mass-Gap Bound:** Holds for EVERY 4D box `L`, EVERY `β > 0`
with `2^22 * tanh β < 1`, and ALL Higgs couplings `κ ≥ 0`! -/
theorem connPlaqCorrGH4D_small_beta_exp_decay_explicit (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L)
    (h₁ : p₁.2.1 < 3) (h₂ : p₂.2.1 < 3)
    (hDist : 1 ≤ Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)))
    {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) (hHighT : (2 : ℝ) ^ 22 * Real.tanh β < 1) :
    |connPlaqCorrGH4D L p₁ p₂ β κ| ≤
      glueballPrefactor β * Real.exp (-glueballMassGapLower β * (Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)) : ℝ)) := by
  have ⟨hDisj, hne⟩ := spatial_plaqs_disjoint_edges h₁ h₂ hDist
  rw [(fradkin_shenker_unitary_gauge L β κ).2.2 p₁ p₂, connPlaqCorrProca4D_eq_linked_ht_diff L hDisj hne β κ]
  have hZpos := htZGH4D_pos L β κ
  have hB1 := linked_ht_sum_le L h₁ h₂ (A₁ := {p₁, p₂}) (A₂ := ∅) Finset.Subset.rfl (Finset.empty_subset _) hβ.le hκ hHighT
  have hB2 := linked_ht_sum_le L h₁ h₂ (A₁ := {p₁}) (A₂ := {p₂})
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hβ.le hκ hHighT
  have hNN1 : 0 ≤ ∑ S ∈ linkedPlaqPairs4D p₁ p₂, htWeightGH4D {p₁, p₂} β κ S.1 * htWeightGH4D ∅ β κ S.2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (htWeightGH4D_nonneg _ hβ.le hκ _) (htWeightGH4D_nonneg _ hβ.le hκ _)
  have hNN2 : 0 ≤ ∑ T ∈ linkedPlaqPairs4D p₁ p₂, htWeightGH4D {p₁} β κ T.1 * htWeightGH4D {p₂} β κ T.2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (htWeightGH4D_nonneg _ hβ.le hκ _) (htWeightGH4D_nonneg _ hβ.le hκ _)
  have hExpEq : Real.exp (-glueballMassGapLower β * (plaqTimeDist p₁ p₂ : ℝ)) = ((2 : ℝ) ^ 22 * Real.tanh β) ^ plaqTimeDist p₁ p₂ := by
    rw [show -glueballMassGapLower β * (plaqTimeDist p₁ p₂ : ℝ) = (plaqTimeDist p₁ p₂ : ℝ) * Real.log ((2 : ℝ) ^ 22 * Real.tanh β) by unfold glueballMassGapLower; ring,
      ← Real.log_pow, Real.exp_log (pow_pos (mul_pos (by positivity) (tanh_pos_of_pos hβ)) _)]
  rw [abs_div, abs_of_pos (sq_pos_of_pos hZpos), div_le_iff₀ (sq_pos_of_pos hZpos),
    show Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)) = plaqTimeDist p₁ p₂ from rfl, hExpEq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SmallBetaMassGap

/-! ### 3. Connected Fradkin–Shenker L-Shaped Region, Concrete Sanity Checks & Master Theorem -/

section FradkinShenkerMaster

/-- The Fradkin–Shenker L-shaped mass-gapped region: union of the vertical small-`β` strip
(`2^22 tanh β < 1`, all `κ ≥ 0`) and the horizontal deep-Higgs strip (`2^20 exp(-2κ) < 1`, all `β ≥ 0`). -/
def InFradkinShenkerGapRegion (β κ : ℝ) : Prop :=
  0 ≤ β ∧ 0 ≤ κ ∧ ((2 : ℝ) ^ 22 * Real.tanh β < 1 ∨ (2 : ℝ) ^ 20 * Real.exp (-2 * κ) < 1)
/-- **Uniform Mass Gap Across the Entire Fradkin–Shenker L-Shaped Region.** -/
theorem fradkin_shenker_L_region_mass_gap {β κ : ℝ} (hReg : InFradkinShenkerGapRegion β κ) :
    ∃ C > 0, ∃ m > 0, ∀ (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L), p₁.2.1 < 3 → p₂.2.1 < 3 →
      1 ≤ Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)) →
      |connPlaqCorrGH4D L p₁ p₂ β κ| ≤ C * Real.exp (-m * (Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)) : ℝ)) := by
  rcases hReg with ⟨hβ, hκ, hSmallB | hLargeK⟩
  · rcases eq_or_lt_of_le hβ with rfl | hβpos
    · refine ⟨1, one_pos, 1, one_pos, fun L p₁ p₂ h₁ h₂ hDist => ?_⟩
      rw [connPlaqCorrGH4D_zero_beta L (spatial_plaqs_disjoint_edges h₁ h₂ hDist).1 κ, abs_zero]; positivity
    · exact ⟨glueballPrefactor β, glueballPrefactor_pos hSmallB, glueballMassGapLower β, glueballMassGapLower_pos hβpos hSmallB,
        fun L p₁ p₂ h₁ h₂ hDist => connPlaqCorrGH4D_small_beta_exp_decay_explicit L p₁ p₂ h₁ h₂ hDist hβpos hκ hSmallB⟩
  · exact ⟨higgsPrefactor κ, higgsPrefactor_pos hLargeK, higgsMassGapLower κ, higgsMassGapLower_pos hLargeK,
      fun L p₁ p₂ h₁ h₂ hDist => connPlaqCorrGH4D_large_kappa_exp_decay_explicit L p₁ p₂ h₁ h₂ hDist hβ hκ hLargeK⟩
/-- **Connectedness of Confinement and Higgs Regimes:** The overlap corner `(β₀, κ₀) = (1/2^24, 15)`
joins the confining axis `(β₀, 0)` to arbitrarily large `β` deep-Higgs points `(β, κ₀)`. -/
theorem fradkin_shenker_confinement_higgs_connected :
    let β₀ : ℝ := 1 / 2 ^ 24; let κ₀ : ℝ := 15
    (0 < β₀ ∧ 0 < κ₀) ∧ ((2 : ℝ) ^ 22 * Real.tanh β₀ < 1 ∧ (2 : ℝ) ^ 20 * Real.exp (-2 * κ₀) < 1) ∧
    (∀ κ : ℝ, 0 ≤ κ → InFradkinShenkerGapRegion β₀ κ) ∧ (∀ β : ℝ, 0 ≤ β → InFradkinShenkerGapRegion β κ₀) :=
  ⟨⟨coupling_window_inhabited.1, higgs_gap_window_inhabited.1⟩, ⟨coupling_window_inhabited.2, higgs_gap_window_inhabited.2⟩,
   fun _ hκ => ⟨coupling_window_inhabited.1.le, hκ, Or.inl coupling_window_inhabited.2⟩,
   fun _ hβ => ⟨hβ, higgs_gap_window_inhabited.1.le, Or.inr higgs_gap_window_inhabited.2⟩⟩

private abbrev singlePlaqL : Fin 4 → ℕ := ![1, 1, 0, 0]
private def singlePlaq0 : Plaq4D singlePlaqL := ⟨0, 1, ⟨rectSite4D 0 0 0 0, by decide, by decide, by decide⟩⟩
private lemma card_plaq4DEdges_eq_four {L : Fin 4 → ℕ} (p : Plaq4D L) : (plaq4DEdges p).card = 4 := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; have hne : μ ≠ ν := ne_of_lt hlt
  have hD : ∀ {α β : Fin 4} {u w : Site4D L} {hα hβ}, α ≠ β → (⟨α, ⟨u, hα⟩⟩ : Link4D L) ≠ ⟨β, ⟨w, hβ⟩⟩ := fun h hEq => h (congrArg Sigma.fst hEq)
  have h13 : (⟨μ, ⟨v, hμ⟩⟩ : Link4D L) ≠ ⟨μ, ⟨stepSite v ν hν, by simpa [stepSite, hne] using hμ⟩⟩ := fun h => by have := congrArg (fun e : Link4D L => (e.2.1 ν).1) h; simp [stepSite] at this
  have h24 : (⟨ν, ⟨stepSite v μ hμ, by simpa [stepSite, hne.symm] using hν⟩⟩ : Link4D L) ≠ ⟨ν, ⟨v, hν⟩⟩ := fun h => by have := congrArg (fun e : Link4D L => (e.2.1 μ).1) h; simp [stepSite] at this
  simp only [plaq4DEdges, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
    Finset.mem_singleton, hD hne, hD hne.symm, h13, h24, or_self, not_false_eq_true]
/-- **Exact Single-Plaquette Sanity Check:** On `L = ![1, 1, 0, 0]`,
`⟨W(1 × 1)⟩_{GH}(β, κ) = (tanh β + tanh^4 κ) / (1 + tanh β · tanh^4 κ)` for ALL `β, κ ∈ ℝ`. -/
theorem wilsonRectExpectGH4D_singlePlaq_exact (β κ : ℝ) :
    wilsonRectExpectGH4D ![1, 1, 0, 0] 1 1 (by decide) (by decide) 0 0 β κ =
      (Real.tanh β + (Real.tanh κ) ^ 4) / (1 + Real.tanh β * (Real.tanh κ) ^ 4) := by
  have hUniq : ∀ p : Plaq4D singlePlaqL, p = singlePlaq0 := fun ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ => by
    have hv2 := (v 2).2; have hv3 := (v 3).2; simp [singlePlaqL] at hv2 hv3
    fin_cases μ <;> fin_cases ν <;> simp [singlePlaqL] at hlt hμ hν
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ρ => by
      fin_cases ρ <;> first | exact hμ | exact hν | exact Fin.ext (by change (v 2).1 = 0; omega) | exact Fin.ext (by change (v 3).1 = 0; omega))))))
  have hRect : rectPlaq4D (L := singlePlaqL) 1 1 (by decide) (by decide) 0 0 = {singlePlaq0} := by ext p; simp [rectPlaq4D, hUniq _]
  have hFinsets : (Finset.univ : Finset (Finset (Plaq4D singlePlaqL))) = {∅, {singlePlaq0}} := by
    ext S; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hE : S = ∅; exact Or.inl hE
    rcases Finset.nonempty_iff_ne_empty.mpr hE with ⟨q, hq⟩
    exact Or.inr (Finset.eq_singleton_iff_unique_mem.mpr ⟨hUniq q ▸ hq, fun r _ => hUniq r⟩)
  have hCardBdry : (boundaryLinks4D ({singlePlaq0} : Finset (Plaq4D singlePlaqL))).card = 4 := by
    have hEq : boundaryLinks4D ({singlePlaq0} : Finset (Plaq4D singlePlaqL)) = plaq4DEdges singlePlaq0 := by
      ext e; simp only [boundaryLinks4D, Finset.mem_filter, Finset.mem_univ, true_and, boundary4D, Finset.sum_singleton]
      by_cases h : e ∈ plaq4DEdges singlePlaq0 <;> simp [h]
    rw [hEq, card_plaq4DEdges_eq_four]
  have hBdryEmpty : (boundaryLinks4D (∅ : Finset (Plaq4D singlePlaqL))).card = 0 := by
    have : boundaryLinks4D (∅ : Finset (Plaq4D singlePlaqL)) = ∅ := by ext e; simp [boundaryLinks4D, boundary4D]
    rw [this, Finset.card_empty]
  change wilsonRectExpectGH4D singlePlaqL 1 1 (by decide) (by decide) 0 0 β κ = _
  rw [(fradkin_shenker_unitary_gauge singlePlaqL β κ).2.1, wilsonRectExpectProca4D,
    show wilsonRect4D (L := singlePlaqL) 1 1 (by decide) (by decide) 0 0 =
      fun U => ∏ p ∈ ({singlePlaq0} : Finset (Plaq4D singlePlaqL)), z2Spin (plaqZ2_4D U p) from
      funext fun U => by simp [wilsonRect4D, hRect], plaqSetExpectProca4D_eq_ht_ratio, htZGH4D, hFinsets]
  rw [Finset.sum_pair (by simp : (∅ : Finset (Plaq4D singlePlaqL)) ≠ {singlePlaq0}),
    Finset.sum_pair (by simp : (∅ : Finset (Plaq4D singlePlaqL)) ≠ {singlePlaq0})]
  have hSD1 : symmDiff ({singlePlaq0} : Finset (Plaq4D singlePlaqL)) ∅ = {singlePlaq0} := by ext; simp [Finset.mem_symmDiff]
  have hSD4 : symmDiff (∅ : Finset (Plaq4D singlePlaqL)) {singlePlaq0} = {singlePlaq0} := by ext; simp [Finset.mem_symmDiff]
  simp only [htWeightGH4D, hSD1, hSD4, symmDiff_self, Finset.bot_eq_empty, hCardBdry, hBdryEmpty,
    Finset.card_empty, Finset.card_singleton, pow_zero, pow_one, one_mul]; ring
/-- **Coupled 3-Cube Sanity Check (`L = ![1, 1, 0, 1]`):** Non-negativity, pure-gauge limit, `β = 0` decoupling, and `κ → ∞` frozen limit. -/
theorem connPlaqCorrGH4D_cube_sanity (β κ : ℝ) (hβ : 0 ≤ β) (hκ : 0 ≤ κ) :
    0 ≤ connPlaqCorrGH4D cubeL cubeSpatialPlaq0 cubeSpatialPlaq1 β κ ∧
    connPlaqCorrGH4D cubeL cubeSpatialPlaq0 cubeSpatialPlaq1 β 0 = (Real.tanh β) ^ 4 * (1 - (Real.tanh β) ^ 2) ^ 2 / (1 + (Real.tanh β) ^ 6) ^ 2 ∧
    connPlaqCorrGH4D cubeL cubeSpatialPlaq0 cubeSpatialPlaq1 0 κ = 0 ∧
    Tendsto (fun κ' : ℝ => connPlaqCorrGH4D cubeL cubeSpatialPlaq0 cubeSpatialPlaq1 β κ') atTop (nhds 0) :=
  ⟨connPlaqCorrGH4D_nonneg cubeL cubeSpatialPlaq0 cubeSpatialPlaq1 hβ hκ,
   (gaugeHiggs_zero_kappa_eq_pure_gauge cubeL β).2 cubeSpatialPlaq0 cubeSpatialPlaq1 ▸ connPlaqCorr4D_cube_exact β,
   connPlaqCorrGH4D_zero_beta cubeL (spatial_plaqs_disjoint_edges (by decide) (by decide) (by decide)).1 κ,
   tendsto_connPlaqCorrGH4D_kappa_atTop cubeL cubeSpatialPlaq0 cubeSpatialPlaq1 β⟩
/-- **Master Theorem (4D `ℤ₂` Fradkin–Shenker Gauge–Higgs Lattice Theory):** Unitary-gauge reduction,
fundamental-matter perimeter law & string breaking, charge-1 vs. charge-2 1-form dichotomy, and
volume-uniform exponential decay across the connected L-shaped confinement–Higgs mass-gap region. -/
theorem fradkin_shenker_4d_z2_gauge_higgs_master :
    (∀ (L : Fin 4 → ℕ) (β κ : ℝ),
      partitionFnGH4D L β κ = (2 : ℝ) ^ Fintype.card (Site4D L) * partitionFnProca4D L β κ ∧
      (∀ (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)),
        wilsonRectExpectGH4D L R T hR hT z₀ t₀ β κ = wilsonRectExpectProca4D L R T hR hT z₀ t₀ β κ)) ∧
    (∀ {β κ : ℝ}, 0 ≤ β → 0 < κ →
      (∀ (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)),
        (Real.tanh κ) ^ (2 * (R + T)) ≤ wilsonRectExpectGH4D L R T hR hT z₀ t₀ β κ ∧
        wilsonRectExpectGH4D L R T hR hT z₀ t₀ β κ ≤ 1) ∧
      (∀ {C σ : ℝ}, 0 < C → 0 < σ →
        ∃ N : ℕ, 1 ≤ N ∧ ∀ (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1)
          (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)), N ≤ R → N ≤ T →
          C * Real.exp (-σ * (R * T : ℝ)) < wilsonRectExpectGH4D L R T hR hT z₀ t₀ β κ)) ∧
    (∀ {β : ℝ}, 0 < β → (2 : ℝ) ^ 44 * Real.tanh β < 1 →
      ∀ (L : Fin 4 → ℕ) (κ₂ : ℝ) (R T : ℕ), 1 ≤ R → 1 ≤ T →
        ∀ (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)),
          wilsonRectExpectGHCharge4D 2 L R T hR hT z₀ t₀ β κ₂ ≤
            (1 / (1 - (2 : ℝ) ^ 20 * Real.tanh β)) * Real.exp (-wegner4dStringTensionLower β * (R * T : ℝ))) ∧
    (∀ (β κ : ℝ), InFradkinShenkerGapRegion β κ →
      ∃ C > 0, ∃ m > 0, ∀ (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L), p₁.2.1 < 3 → p₂.2.1 < 3 →
        1 ≤ Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)) →
        |connPlaqCorrGH4D L p₁ p₂ β κ| ≤ C * Real.exp (-m * (Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)) : ℝ))) ∧
    ((∀ κ : ℝ, 0 ≤ κ → InFradkinShenkerGapRegion (1 / 2 ^ 24) κ) ∧
      (∀ β : ℝ, 0 ≤ β → InFradkinShenkerGapRegion β 15)) :=
  ⟨fun L β κ => ⟨(fradkin_shenker_unitary_gauge L β κ).1, (fradkin_shenker_unitary_gauge L β κ).2.1⟩,
   fun hβ hκ => ⟨fun L R T hR hT z₀ t₀ => fundamental_higgs_perimeter_law L R T hR hT z₀ t₀ hβ hκ.le,
     fun hC hσ => fundamental_higgs_breaks_area_law hβ hκ hC hσ⟩,
   fun hβ hHighT L κ₂ R T hR1 hT1 hR hT z₀ t₀ =>
     ((fradkin_shenker_charge1_vs_charge2_dichotomy hβ hHighT).1 L κ₂ R T hR1 hT1 hR hT z₀ t₀).2,
   fun _ _ hReg => fradkin_shenker_L_region_mass_gap hReg,
   ⟨fradkin_shenker_confinement_higgs_connected.2.2.1, fradkin_shenker_confinement_higgs_connected.2.2.2⟩⟩

end FradkinShenkerMaster
end EverythingIsALie.LatticeGauge.FradkinShenkerZ2
