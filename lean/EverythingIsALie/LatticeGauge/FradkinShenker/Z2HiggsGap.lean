/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.FradkinShenker.Z2Base

/-!
# 4D `ℤ₂` Gauge–Higgs Lattice Theory: Deep-Higgs Defect-Link Mass Gap & Frozen Limit

Proves **volume-uniform exponential decay of connected spatial plaquette–plaquette correlations**
across the entire deep-Higgs horizontal strip (`2^20 * exp(-2κ) < 1`, ALL `β ≥ 0`) of 4D Euclidean
`ℤ₂` gauge–Higgs theory, together with the exact frozen limit `κ → ∞`:
- Defect-link representation (`U_e = 1` / `z2Spin (U e) = -1`) with vacuum-normalized weight
  `defectWeight4D β κ D = exp (-2 κ |D| - 2 β |Frust(D)|)`.
- Exact plaquette-separated factorization (`defectWeight4D_union_of_separated`).
- Link plaquette-adjacency graph (`linkAdj4D`, uniform degree `≤ 18`) and Klarner–Peierls link
  frontier counting (`card_linkFrontierClusters_le`).
- Exact duplicate-lattice defect-link switching cancellation (`connPlaqCorrProca4D_eq_linked_defect_sum`),
  minimal temporal length (`card_ge_timeDist_of_linksLinked`), and volume-uniform exponential decay
  (`connPlaqCorrGH4D_large_kappa_exp_decay`) for ALL `β ≥ 0` in the deep-Higgs strip.
- Exact `κ → ∞` frozen limit (`tendsto_expectGH4D_kappa_atTop`, `tendsto_wilsonRectExpectGH4D_kappa_atTop`,
  `tendsto_connPlaqCorrGH4D_kappa_atTop`) on every finite 4D box `L` and all `β ∈ ℝ`.
-/

namespace EverythingIsALie.LatticeGauge.FradkinShenkerZ2
open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.Z2D4 Filter Topology
open scoped BigOperators

/-! ### 1. Defect-Link Representation & Plaquette-Separated Factorization -/

section DefectRepresentation
variable {L : Fin 4 → ℕ}

def defectSet4D (U : Z2Config4D L) : Finset (Link4D L) := Finset.univ.filter (fun e => U e = 1)
def configOfDefects4D (D : Finset (Link4D L)) : Z2Config4D L := fun e => if e ∈ D then 1 else 0
def defectConfigEquiv4D (L : Fin 4 → ℕ) : Z2Config4D L ≃ Finset (Link4D L) where
  toFun := defectSet4D
  invFun := configOfDefects4D
  left_inv U := funext fun e => by
    simp only [configOfDefects4D, defectSet4D, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases z2_cases (U e) with h | h <;> simp [h]
  right_inv D := by ext e; simp [defectSet4D, configOfDefects4D]

def frustPlaqs4D (D : Finset (Link4D L)) : Finset (Plaq4D L) :=
  Finset.univ.filter (fun p => plaqZ2_4D (configOfDefects4D D) p = 1)
noncomputable def defectWeight4D (β κ : ℝ) (D : Finset (Link4D L)) : ℝ :=
  Real.exp (-2 * κ * (D.card : ℝ) - 2 * β * ((frustPlaqs4D D).card : ℝ))
noncomputable def defectZ4D (L : Fin 4 → ℕ) (β κ : ℝ) : ℝ := ∑ D : Finset (Link4D L), defectWeight4D β κ D

lemma defectWeight4D_pos (β κ : ℝ) (D : Finset (Link4D L)) : 0 < defectWeight4D β κ D := Real.exp_pos _
lemma defectWeight4D_empty (β κ : ℝ) : defectWeight4D (L := L) β κ ∅ = 1 := by
  have hF : frustPlaqs4D (L := L) ∅ = ∅ := by ext p; simp [frustPlaqs4D, plaqZ2_4D, configOfDefects4D]
  simp [defectWeight4D, hF]
lemma defectZ4D_pos (L : Fin 4 → ℕ) (β κ : ℝ) : 0 < defectZ4D L β κ :=
  Finset.sum_pos (fun D _ => defectWeight4D_pos β κ D) ⟨∅, Finset.mem_univ _⟩
lemma defectWeight4D_le_exp_neg_two_kappa {β : ℝ} (hβ : 0 ≤ β) (κ : ℝ) (D : Finset (Link4D L)) :
    defectWeight4D β κ D ≤ (Real.exp (-2 * κ)) ^ D.card := by
  rw [defectWeight4D, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by have hC : 0 ≤ ((frustPlaqs4D D).card : ℝ) := Nat.cast_nonneg _; nlinarith)

private lemma sum_z2Spin_eq_card_sub_two_filter {α : Type*} [Fintype α] [DecidableEq α] (f : α → ZMod 2) :
    (∑ a : α, z2Spin (f a)) = (Fintype.card α : ℝ) - 2 * ((Finset.univ.filter (fun a => f a = 1)).card : ℝ) := by
  have hEach : ∀ a : α, z2Spin (f a) = 1 - 2 * (if f a = 1 then (1 : ℝ) else 0) := fun a => by
    rcases z2_cases (f a) with h | h <;> simp [h, z2Spin_zero, z2Spin_one]; norm_num
  simp_rw [hEach, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, Finset.sum_boole]

lemma boltzmannWeightProca4D_eq_vac_mul_defect (β κ : ℝ) (D : Finset (Link4D L)) :
    boltzmannWeightProca4D β κ (configOfDefects4D D) =
      Real.exp (β * (Fintype.card (Plaq4D L) : ℝ) + κ * (Fintype.card (Link4D L) : ℝ)) * defectWeight4D β κ D := by
  rw [boltzmannWeightProca4D, procaAction4D, defectWeight4D, ← Real.exp_add]; congr 1
  have hP := sum_z2Spin_eq_card_sub_two_filter (fun p : Plaq4D L => plaqZ2_4D (configOfDefects4D D) p)
  have hE := sum_z2Spin_eq_card_sub_two_filter (configOfDefects4D D)
  have hFiltE : Finset.univ.filter (fun e : Link4D L => configOfDefects4D D e = 1) = D := by ext e; simp [configOfDefects4D]
  rw [hFiltE] at hE; rw [show Finset.univ.filter (fun p : Plaq4D L => plaqZ2_4D (configOfDefects4D D) p = 1) = frustPlaqs4D D from rfl] at hP
  rw [hP, hE]; ring

theorem expectProca4D_eq_defect_ratio (L : Fin 4 → ℕ) (β κ : ℝ) (F : Z2Config4D L → ℝ) :
    expectProca4D L β κ F =
      (∑ D : Finset (Link4D L), F (configOfDefects4D D) * defectWeight4D β κ D) / defectZ4D L β κ := by
  set c : ℝ := Real.exp (β * (Fintype.card (Plaq4D L) : ℝ) + κ * (Fintype.card (Link4D L) : ℝ))
  have hc : c ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hNum : (∑ U : Z2Config4D L, F U * boltzmannWeightProca4D β κ U) =
      c * ∑ D : Finset (Link4D L), F (configOfDefects4D D) * defectWeight4D β κ D := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (defectConfigEquiv4D L) _
      (fun D => c * (F (configOfDefects4D D) * defectWeight4D β κ D)) fun U => ?_
    have hU : configOfDefects4D (defectConfigEquiv4D L U) = U := (defectConfigEquiv4D L).left_inv U
    conv_lhs => rw [← hU]
    rw [boltzmannWeightProca4D_eq_vac_mul_defect]; ring
  have hDen : partitionFnProca4D L β κ = c * defectZ4D L β κ := by
    rw [partitionFnProca4D, defectZ4D, Finset.mul_sum]
    exact Fintype.sum_equiv (defectConfigEquiv4D L) _ (fun D => c * defectWeight4D β κ D) fun U => by
      have hU : configOfDefects4D (defectConfigEquiv4D L U) = U := (defectConfigEquiv4D L).left_inv U
      conv_lhs => rw [← hU]
      exact boltzmannWeightProca4D_eq_vac_mul_defect β κ (defectConfigEquiv4D L U)
  rw [expectProca4D, hNum, hDen]; exact mul_div_mul_left _ _ hc

/-- Two links are plaquette-adjacent if they coincide or lie in a common 4D plaquette. -/
def linkSharesPlaq4D (e₁ e₂ : Link4D L) : Prop := ∃ p : Plaq4D L, e₁ ∈ plaq4DEdges p ∧ e₂ ∈ plaq4DEdges p
def linkAdj4D (e₁ e₂ : Link4D L) : Prop := e₁ = e₂ ∨ linkSharesPlaq4D e₁ e₂
instance instDecidableLinkSharesPlaq4D (e₁ e₂ : Link4D L) : Decidable (linkSharesPlaq4D e₁ e₂) := by unfold linkSharesPlaq4D; infer_instance
instance instDecidableLinkAdj4D (e₁ e₂ : Link4D L) : Decidable (linkAdj4D e₁ e₂) := by unfold linkAdj4D; infer_instance
lemma linkAdj4D_refl (e : Link4D L) : linkAdj4D e e := Or.inl rfl
lemma linkAdj4D_symm {e₁ e₂ : Link4D L} (h : linkAdj4D e₁ e₂) : linkAdj4D e₂ e₁ :=
  h.elim (fun h => Or.inl h.symm) (fun ⟨p, h1, h2⟩ => Or.inr ⟨p, h2, h1⟩)
def linkNeighbors4D (e : Link4D L) : Finset (Link4D L) := (Finset.univ.filter (fun e' => linkAdj4D e e')).erase e

/-- **Uniform 4D Link Plaquette-Adjacency Degree Bound:** Every link has at most `6 × 3 = 18` neighbors. -/
theorem card_linkNeighbors4D_le_eighteen (e : Link4D L) : (linkNeighbors4D e).card ≤ 18 := by
  let P_e : Finset (Plaq4D L) := Finset.univ.filter (fun p => e ∈ plaq4DEdges p)
  have hPSub : P_e ⊆ incidentPlaqs4D e := fun p hp => mem_incidentPlaqs4D_of_mem_edges (Finset.mem_filter.mp hp).2
  have hSub : linkNeighbors4D e ⊆ P_e.biUnion (fun p => (plaq4DEdges p).erase e) := fun e' he' => by
    rcases Finset.mem_erase.mp he' with ⟨hne, hFilt⟩
    rcases (Finset.mem_filter.mp hFilt).2 with rfl | ⟨p, hep, he'p⟩
    · exact absurd rfl hne
    · exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hep⟩, Finset.mem_erase.mpr ⟨hne, he'p⟩⟩
  have hE4 : ∀ p : Plaq4D L, (plaq4DEdges p).card ≤ 4 := fun ⟨_, _, ⟨_, _, _, _⟩⟩ =>
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))))
  calc (linkNeighbors4D e).card ≤ (P_e.biUnion (fun p => (plaq4DEdges p).erase e)).card := Finset.card_le_card hSub
    _ ≤ ∑ p ∈ P_e, ((plaq4DEdges p).erase e).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P_e, 3 := Finset.sum_le_sum fun p hp => by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hp).2]; have := hE4 p; omega
    _ = P_e.card * 3 := by simp
    _ ≤ 18 := by have := (Finset.card_le_card hPSub).trans (card_incidentPlaqs4D_le_six e); omega

/-- **Exact Plaquette-Separated Defect Factorization:** Whenever no link of `A` is plaquette-adjacent
to any link of `B`, `defectWeight4D β κ (A ∪ B) = defectWeight4D β κ A * defectWeight4D β κ B`. -/
theorem defectWeight4D_union_of_separated (β κ : ℝ) {A B : Finset (Link4D L)}
    (hSep : ∀ e₁ ∈ A, ∀ e₂ ∈ B, ¬ linkAdj4D e₁ e₂) :
    defectWeight4D β κ (A ∪ B) = defectWeight4D β κ A * defectWeight4D β κ B := by
  have hDisj : Disjoint A B := Finset.disjoint_left.mpr fun e hA hB => hSep e hA e hB (Or.inl rfl)
  have hPlaq : ∀ p : Plaq4D L,
      (plaqZ2_4D (configOfDefects4D A) p = 0 ∧ plaqZ2_4D (configOfDefects4D (A ∪ B)) p = plaqZ2_4D (configOfDefects4D B) p) ∨
      (plaqZ2_4D (configOfDefects4D B) p = 0 ∧ plaqZ2_4D (configOfDefects4D (A ∪ B)) p = plaqZ2_4D (configOfDefects4D A) p) := fun p => by
    by_cases hHitA : ∃ e ∈ A, e ∈ plaq4DEdges p
    · rcases hHitA with ⟨eA, heA, heAp⟩; right
      have hNoB : ∀ e ∈ plaq4DEdges p, e ∉ B := fun e hep heB => hSep eA heA e heB (Or.inr ⟨p, heAp, hep⟩)
      exact ⟨Finset.sum_eq_zero fun e he => by simp [configOfDefects4D, hNoB e he],
        Finset.sum_congr rfl fun e he => by simp [configOfDefects4D, hNoB e he]⟩
    · left
      have hNoA : ∀ e ∈ plaq4DEdges p, e ∉ A := fun e hep heA => hHitA ⟨e, heA, hep⟩
      exact ⟨Finset.sum_eq_zero fun e he => by simp [configOfDefects4D, hNoA e he],
        Finset.sum_congr rfl fun e he => by simp [configOfDefects4D, hNoA e he]⟩
  have hFrustU : frustPlaqs4D (A ∪ B) = frustPlaqs4D A ∪ frustPlaqs4D B := by
    ext p; simp only [frustPlaqs4D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rcases hPlaq p with ⟨hA0, hEq⟩ | ⟨hB0, hEq⟩
    · simp [hA0, hEq]
    · simp [hB0, hEq]
  have hFrustDisj : Disjoint (frustPlaqs4D A) (frustPlaqs4D B) := Finset.disjoint_left.mpr fun p hA hB => by
    have h1 := (Finset.mem_filter.mp hA).2; have h2 := (Finset.mem_filter.mp hB).2
    rcases hPlaq p with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact zero_ne_one (h0.symm.trans h1)
    · exact zero_ne_one (h0.symm.trans h2)
  rw [defectWeight4D, defectWeight4D, defectWeight4D, ← Real.exp_add,
    Finset.card_union_of_disjoint hDisj, hFrustU, Finset.card_union_of_disjoint hFrustDisj]
  congr 1; push_cast; ring

end DefectRepresentation

/-! ### 2. Defect-Link Switching Cancellation, Link Klarner–Peierls Counting & Deep-Higgs Gap -/

section DeepHiggsMassGap
variable {L : Fin 4 → ℕ}

def linkAdjIn4D (S : Finset (Link4D L)) (e₁ e₂ : Link4D L) : Prop := e₁ ∈ S ∧ e₂ ∈ S ∧ linkAdj4D e₁ e₂
def linkReachIn4D (B S : Finset (Link4D L)) (e : Link4D L) : Prop :=
  ∃ e₀ ∈ S, e₀ ∈ B ∧ Relation.ReflTransGen (linkAdjIn4D S) e₀ e
noncomputable def linkComp4D (B S : Finset (Link4D L)) : Finset (Link4D L) := by
  classical exact S.filter (fun e => linkReachIn4D B S e)
def linksLinked4D (p₁ p₂ : Plaq4D L) (U : Finset (Link4D L)) : Prop :=
  ∃ e ∈ linkComp4D (plaq4DEdges p₁) U, e ∈ plaq4DEdges p₂
noncomputable def linkedDefectPairs4D (p₁ p₂ : Plaq4D L) : Finset (Finset (Link4D L) × Finset (Link4D L)) := by
  classical exact Finset.univ.filter (fun D => linksLinked4D p₁ p₂ (D.1 ∪ D.2))
noncomputable def swapLinkComp1 (p₁ : Plaq4D L) (D : Finset (Link4D L) × Finset (Link4D L)) :
    Finset (Link4D L) × Finset (Link4D L) :=
  let C := linkComp4D (plaq4DEdges p₁) (D.1 ∪ D.2); ((D.1 ∩ C) ∪ (D.2 \ C), (D.2 ∩ C) ∪ (D.1 \ C))

private lemma mem_linkComp4D_iff {B S : Finset (Link4D L)} {e : Link4D L} :
    e ∈ linkComp4D B S ↔ e ∈ S ∧ linkReachIn4D B S e := by unfold linkComp4D; simp
private lemma inter_union_sdiff_link (A C : Finset (Link4D L)) : (A ∩ C) ∪ (A \ C) = A := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
private lemma linkComp4D_sep_outside (B U : Finset (Link4D L)) {a b : Link4D L}
    (ha : a ∈ linkComp4D B U) (hb : b ∈ U \ linkComp4D B U) : ¬ linkAdj4D a b := fun hAdj => by
  rcases mem_linkComp4D_iff.mp ha with ⟨haU, r, hrU, hrB, hra⟩
  exact (Finset.mem_sdiff.mp hb).2 (mem_linkComp4D_iff.mpr
    ⟨(Finset.mem_sdiff.mp hb).1, r, hrU, hrB, hra.tail ⟨haU, (Finset.mem_sdiff.mp hb).1, hAdj⟩⟩)
private lemma swapLinkComp1_union (p₁ : Plaq4D L) (D : Finset (Link4D L) × Finset (Link4D L)) :
    (swapLinkComp1 p₁ D).1 ∪ (swapLinkComp1 p₁ D).2 = D.1 ∪ D.2 := by
  ext x; simp only [swapLinkComp1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
private lemma swapLinkComp1_involutive (p₁ : Plaq4D L) :
    Function.Involutive (swapLinkComp1 p₁ : Finset (Link4D L) × Finset (Link4D L) → _) := fun ⟨D₁, D₂⟩ => by
  have hU := swapLinkComp1_union p₁ (D₁, D₂); unfold swapLinkComp1 at hU ⊢; dsimp only at hU ⊢; rw [hU]
  apply Prod.ext <;> ext x <;> simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] <;> tauto
private lemma swapLinkComp1_weight_mul (β κ : ℝ) (p₁ : Plaq4D L) (D : Finset (Link4D L) × Finset (Link4D L)) :
    defectWeight4D β κ (swapLinkComp1 p₁ D).1 * defectWeight4D β κ (swapLinkComp1 p₁ D).2 =
      defectWeight4D β κ D.1 * defectWeight4D β κ D.2 := by
  set C := linkComp4D (plaq4DEdges p₁) (D.1 ∪ D.2)
  have hSep : ∀ {X Y : Finset (Link4D L)}, X ⊆ C → Y ⊆ (D.1 ∪ D.2) \ C → ∀ e₁ ∈ X, ∀ e₂ ∈ Y, ¬ linkAdj4D e₁ e₂ :=
    fun hX hY e₁ h1 e₂ h2 => linkComp4D_sep_outside (plaq4DEdges p₁) (D.1 ∪ D.2) (hX h1) (hY h2)
  have hS1 : D.1 \ C ⊆ (D.1 ∪ D.2) \ C := Finset.sdiff_subset_sdiff Finset.subset_union_left Finset.Subset.rfl
  have hS2 : D.2 \ C ⊆ (D.1 ∪ D.2) \ C := Finset.sdiff_subset_sdiff Finset.subset_union_right Finset.Subset.rfl
  unfold swapLinkComp1; dsimp only
  rw [defectWeight4D_union_of_separated β κ (hSep Finset.inter_subset_right hS2),
    defectWeight4D_union_of_separated β κ (hSep Finset.inter_subset_right hS1)]
  conv_rhs => rw [← inter_union_sdiff_link D.1 C, ← inter_union_sdiff_link D.2 C]
  rw [defectWeight4D_union_of_separated β κ (hSep Finset.inter_subset_right hS1),
    defectWeight4D_union_of_separated β κ (hSep Finset.inter_subset_right hS2)]; ring
private lemma plaqZ2_configOfDefects_congr {D₁ D₂ : Finset (Link4D L)} {p : Plaq4D L}
    (hEq : ∀ e ∈ plaq4DEdges p, e ∈ D₁ ↔ e ∈ D₂) :
    plaqZ2_4D (configOfDefects4D D₁) p = plaqZ2_4D (configOfDefects4D D₂) p :=
  Finset.sum_congr rfl fun e he => by simp [configOfDefects4D, hEq e he]

/-- **Exact Defect-Link Switching Cancellation:** All pairs `(D₁, D₂)` not linking `p₁` and `p₂`
cancel identically in the duplicate-lattice connected two-plaquette correlator. -/
theorem connPlaqCorrProca4D_eq_linked_defect_sum (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L) (β κ : ℝ) :
    connPlaqCorrProca4D L p₁ p₂ β κ =
      (∑ D ∈ linkedDefectPairs4D p₁ p₂,
        (z2Spin (plaqZ2_4D (configOfDefects4D D.1) p₁) * z2Spin (plaqZ2_4D (configOfDefects4D D.1) p₂) -
         z2Spin (plaqZ2_4D (configOfDefects4D D.1) p₁) * z2Spin (plaqZ2_4D (configOfDefects4D D.2) p₂)) *
        defectWeight4D β κ D.1 * defectWeight4D β κ D.2) / (defectZ4D L β κ) ^ 2 := by
  classical
  set f : Finset (Link4D L) × Finset (Link4D L) → ℝ := fun D =>
    (z2Spin (plaqZ2_4D (configOfDefects4D D.1) p₁) * z2Spin (plaqZ2_4D (configOfDefects4D D.1) p₂) -
     z2Spin (plaqZ2_4D (configOfDefects4D D.1) p₁) * z2Spin (plaqZ2_4D (configOfDefects4D D.2) p₂)) *
    defectWeight4D β κ D.1 * defectWeight4D β κ D.2
  have hZ : defectZ4D L β κ ≠ 0 := ne_of_gt (defectZ4D_pos L β κ)
  have hDup : connPlaqCorrProca4D L p₁ p₂ β κ = (∑ D : Finset (Link4D L) × Finset (Link4D L), f D) / (defectZ4D L β κ) ^ 2 := by
    rw [connPlaqCorrProca4D, twoPlaqExpectProca4D, plaqExpectProca4D, plaqExpectProca4D,
      expectProca4D_eq_defect_ratio, expectProca4D_eq_defect_ratio, expectProca4D_eq_defect_ratio]
    have hN : (∑ D : Finset (Link4D L) × Finset (Link4D L), f D) =
        (∑ D₁ : Finset (Link4D L), z2Spin (plaqZ2_4D (configOfDefects4D D₁) p₁) *
          z2Spin (plaqZ2_4D (configOfDefects4D D₁) p₂) * defectWeight4D β κ D₁) * defectZ4D L β κ -
        (∑ D₁ : Finset (Link4D L), z2Spin (plaqZ2_4D (configOfDefects4D D₁) p₁) * defectWeight4D β κ D₁) *
          (∑ D₂ : Finset (Link4D L), z2Spin (plaqZ2_4D (configOfDefects4D D₂) p₂) * defectWeight4D β κ D₂) := by
      rw [defectZ4D, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun D₁ _ => ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun D₂ _ => by simp only [f]; ring
    rw [hN]; field_simp [hZ]
  rw [hDup]; congr 1
  have hLinkEq : linkedDefectPairs4D p₁ p₂ = Finset.univ.filter (fun D : Finset (Link4D L) × Finset (Link4D L) => linksLinked4D p₁ p₂ (D.1 ∪ D.2)) := by
    ext D; simp [linkedDefectPairs4D]
  rw [hLinkEq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun D : Finset (Link4D L) × Finset (Link4D L) => linksLinked4D p₁ p₂ (D.1 ∪ D.2))]
  set S_un := Finset.univ.filter (fun D : Finset (Link4D L) × Finset (Link4D L) => ¬ linksLinked4D p₁ p₂ (D.1 ∪ D.2))
  suffices hUn : (∑ D ∈ S_un, f D) = 0 by linarith
  have hSwapNeg : ∀ D ∈ S_un, f (swapLinkComp1 p₁ D) = -f D := fun D hD => by
    have hNot : ¬ linksLinked4D p₁ p₂ (D.1 ∪ D.2) := (Finset.mem_filter.mp hD).2
    set C := linkComp4D (plaq4DEdges p₁) (D.1 ∪ D.2)
    have hp1 : plaqZ2_4D (configOfDefects4D (swapLinkComp1 p₁ D).1) p₁ = plaqZ2_4D (configOfDefects4D D.1) p₁ :=
      plaqZ2_configOfDefects_congr fun e he => by
        simp only [swapLinkComp1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        have hInC : e ∈ D.1 ∪ D.2 → e ∈ C := fun hU => mem_linkComp4D_iff.mpr ⟨hU, e, hU, he, .refl⟩
        exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => absurd (hInC (Finset.mem_union_right _ h2.1)) h2.2),
          fun h1 => Or.inl ⟨h1, hInC (Finset.mem_union_left _ h1)⟩⟩
    have hp2_1 : plaqZ2_4D (configOfDefects4D (swapLinkComp1 p₁ D).1) p₂ = plaqZ2_4D (configOfDefects4D D.2) p₂ :=
      plaqZ2_configOfDefects_congr fun e he => by have : e ∉ C := fun hC => hNot ⟨e, hC, he⟩; simp [swapLinkComp1, C, this]
    have hp2_2 : plaqZ2_4D (configOfDefects4D (swapLinkComp1 p₁ D).2) p₂ = plaqZ2_4D (configOfDefects4D D.1) p₂ :=
      plaqZ2_configOfDefects_congr fun e he => by have : e ∉ C := fun hC => hNot ⟨e, hC, he⟩; simp [swapLinkComp1, C, this]
    have hW := swapLinkComp1_weight_mul β κ p₁ D; simp only [f, hp1, hp2_1, hp2_2, mul_assoc]; rw [hW]; ring
  have hBij : (∑ D ∈ S_un, f (swapLinkComp1 p₁ D)) = ∑ D ∈ S_un, f D :=
    Finset.sum_bij (fun D _ => swapLinkComp1 p₁ D)
      (fun D hD => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [swapLinkComp1_union]; exact (Finset.mem_filter.mp hD).2⟩)
      (fun _ _ _ _ h => (swapLinkComp1_involutive p₁).injective h)
      (fun D hD => ⟨swapLinkComp1 p₁ D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [swapLinkComp1_union]; exact (Finset.mem_filter.mp hD).2⟩, swapLinkComp1_involutive p₁ D⟩)
      (fun _ _ => rfl)
  linarith [hBij.symm.trans ((Finset.sum_congr rfl hSwapNeg).trans (Finset.sum_neg_distrib _))]

private lemma link_time_bounds_plaq (x : Plaq4D L) {e : Link4D L} (he : e ∈ plaq4DEdges x) :
    (x.2.2.1 3).1 ≤ (e.2.1 3).1 ∧ (e.2.1 3).1 ≤ (x.2.2.1 3).1 + 1 := by
  rcases x with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  have hμ3 : μ ≠ 3 := fun h => by subst h; exact absurd hlt (not_lt.mpr (Fin.le_last ν))
  simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨le_rfl, Nat.le_succ _⟩
  · simp [stepSite, hμ3.symm]
  · by_cases hν3 : ν = 3; (subst hν3; simp [stepSite]); simp [stepSite, Ne.symm hν3]
  · exact ⟨le_rfl, Nat.le_succ _⟩
private lemma spatial_link_time_eq' {p : Plaq4D L} (hp : p.2.1 < 3) {e : Link4D L} (he : e ∈ plaq4DEdges p) :
    (e.2.1 3).1 = (p.2.2.1 3).1 := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; have hν3 : ν ≠ 3 := ne_of_lt hp; have hμ3 : μ ≠ 3 := ne_of_lt (lt_trans hlt hp)
  simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl | rfl <;> simp [stepSite, hμ3.symm, hν3.symm]
private lemma linkAdj4D_time_diff {e₁ e₂ : Link4D L} (h : linkAdj4D e₁ e₂) :
    (e₁.2.1 3).1 ≤ (e₂.2.1 3).1 + 1 ∧ (e₂.2.1 3).1 ≤ (e₁.2.1 3).1 + 1 := by
  rcases h with rfl | ⟨p, h1, h2⟩; omega; have := link_time_bounds_plaq p h1; have := link_time_bounds_plaq p h2; omega
private lemma exists_link_time_of_reach {K : Finset (Link4D L)} {e₁ e₂ : Link4D L}
    (hPath : Relation.ReflTransGen (linkAdjIn4D K) e₁ e₂) {k : ℕ}
    (hk : ((e₁.2.1 3).1 ≤ k ∧ k < (e₂.2.1 3).1) ∨ ((e₂.2.1 3).1 ≤ k ∧ k < (e₁.2.1 3).1)) : ∃ x ∈ K, (x.2.1 3).1 = k := by
  induction hPath with
  | refl => omega
  | @tail a b _ hab ih =>
    have := linkAdj4D_time_diff hab.2.2; rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hm : k < (a.2.1 3).1; exact ih (Or.inl ⟨h1, hm⟩); exact ⟨a, hab.1, by omega⟩
    · by_cases hm : (a.2.1 3).1 ≤ k; exact ih (Or.inr ⟨hm, h2⟩); exact ⟨b, hab.2.1, by omega⟩
private lemma lift_linkPath_to_comp (B U : Finset (Link4D L)) {e₁ e₂ : Link4D L}
    (he1U : e₁ ∈ U) (he1B : e₁ ∈ B) (hPath : Relation.ReflTransGen (linkAdjIn4D U) e₁ e₂) :
    Relation.ReflTransGen (linkAdjIn4D (linkComp4D B U)) e₁ e₂ := by
  have hSub : ∀ {x}, Relation.ReflTransGen (linkAdjIn4D U) e₁ x → x ∈ linkComp4D B U := fun hpx =>
    mem_linkComp4D_iff.mpr ⟨(by cases hpx with | refl => exact he1U | tail _ h => exact h.2.1), e₁, he1U, he1B, hpx⟩
  induction hPath with | refl => exact .refl | @tail a b hpa hab ih => exact ih.tail ⟨hSub hpa, hSub (hpa.tail hab), hab.2.2⟩
/-- **Minimal Temporal Length (Defect Links):** Any defect cluster linking spatial plaquettes
separated by `Δt` time slices has cardinality `≥ Δt`. -/
theorem card_ge_timeDist_of_linksLinked {p₁ p₂ : Plaq4D L} (h₁ : p₁.2.1 < 3) (h₂ : p₂.2.1 < 3)
    {U : Finset (Link4D L)} (hLink : linksLinked4D p₁ p₂ U) :
    plaqTimeDist p₁ p₂ ≤ (linkComp4D (plaq4DEdges p₁ ∪ plaq4DEdges p₂) U).card := by
  set B := plaq4DEdges p₁ ∪ plaq4DEdges p₂; set K := linkComp4D B U
  rcases hLink with ⟨e₂, he2C, he2p⟩; rcases (mem_linkComp4D_iff.mp he2C).2 with ⟨e₁, he1U, he1p, hPath⟩
  have hPathK := lift_linkPath_to_comp B U he1U (Finset.mem_union_left _ he1p) hPath
  set t₁ := (p₁.2.2.1 3).1; set t₂ := (p₂.2.2.1 3).1
  have ht1 : (e₁.2.1 3).1 = t₁ := spatial_link_time_eq' h₁ he1p; have ht2 : (e₂.2.1 3).1 = t₂ := spatial_link_time_eq' h₂ he2p
  have hSubIco : Finset.Ico (min t₁ t₂) (max t₁ t₂) ⊆ K.image (fun x => (x.2.1 3).1) := fun k hk => by
    rcases Finset.mem_Ico.mp hk with ⟨hlo, hhi⟩; have hOrd : (t₁ ≤ k ∧ k < t₂) ∨ (t₂ ≤ k ∧ k < t₁) := by omega
    rw [← ht1, ← ht2] at hOrd; rcases exists_link_time_of_reach hPathK hOrd with ⟨x, hxK, hxk⟩; exact Finset.mem_image.mpr ⟨x, hxK, hxk⟩
  calc plaqTimeDist p₁ p₂ = max t₁ t₂ - min t₁ t₂ := by simp only [plaqTimeDist, t₁, t₂]; omega
    _ = (Finset.Ico (min t₁ t₂) (max t₁ t₂)).card := (Nat.card_Ico _ _).symm
    _ ≤ (K.image (fun x => (x.2.1 3).1)).card := Finset.card_le_card hSubIco
    _ ≤ K.card := Finset.card_image_le
private noncomputable def linkFrontierClusters (F : Finset (Link4D L)) (m : ℕ) : Finset (Finset (Link4D L)) := by
  classical exact Finset.univ.filter fun S => S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (linkAdjIn4D S) p q
private lemma mem_linkFrontierClusters_iff {F S : Finset (Link4D L)} {m : ℕ} :
    S ∈ linkFrontierClusters F m ↔ S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (linkAdjIn4D S) p q := by unfold linkFrontierClusters; simp
private lemma card_linkFrontierClusters_le : ∀ (m : ℕ) (F : Finset (Link4D L)), (linkFrontierClusters F m).card ≤ 2 ^ F.card * (2 ^ 18) ^ m
  | 0, F => by
    classical
    calc (linkFrontierClusters F 0).card ≤ ({∅} : Finset (Finset (Link4D L))).card :=
            Finset.card_le_card fun S hS => Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (mem_linkFrontierClusters_iff.mp hS).1)
      _ ≤ 2 ^ F.card * (2 ^ 18) ^ 0 := by simp; exact Nat.one_le_pow _ _ (by omega)
  | m + 1, F => by
    classical
    suffices hRec : ∀ (k : ℕ) (G : Finset (Link4D L)), G.card = k → (linkFrontierClusters G (m + 1)).card ≤ 2 ^ k * (2 ^ 18) ^ (m + 1) from hRec F.card F rfl
    intro k; induction k with
    | zero =>
      intro G hG; have hEmp : linkFrontierClusters G (m + 1) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS => by
        rcases mem_linkFrontierClusters_iff.mp hS with ⟨hCardS, hReach⟩; rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨q, hq⟩
        rcases hReach q hq with ⟨p, _, hpG, _⟩; rw [Finset.card_eq_zero.mp hG] at hpG; exact Finset.notMem_empty p hpG
      rw [hEmp]; simp
    | succ k ihK =>
      intro G hG; rcases Finset.card_pos.mp (by omega : 0 < G.card) with ⟨r, hrG⟩
      set G' := G.erase r; have hG'Card : G'.card = k := by rw [Finset.card_erase_of_mem hrG, hG]; omega
      set C1 := (linkFrontierClusters G (m + 1)).filter (fun S => r ∈ S)
      set C0 := (linkFrontierClusters G (m + 1)).filter (fun S => r ∉ S)
      have hSplit : (linkFrontierClusters G (m + 1)).card = C1.card + C0.card := by
        simp only [C1, C0, Finset.card_filter, ← Finset.sum_add_distrib]
        calc (linkFrontierClusters G (m + 1)).card = ∑ _S ∈ linkFrontierClusters G (m + 1), 1 := by simp
          _ = ∑ S ∈ linkFrontierClusters G (m + 1), ((if r ∈ S then 1 else 0) + if r ∉ S then 1 else 0) :=
            Finset.sum_congr rfl fun S _ => by by_cases h : r ∈ S <;> simp [h]
      have hC0 : C0.card ≤ 2 ^ k * (2 ^ 18) ^ (m + 1) := le_trans (Finset.card_le_card fun S hS => by
        rcases Finset.mem_filter.mp hS with ⟨hFC, hrNot⟩; rcases mem_linkFrontierClusters_iff.mp hFC with ⟨hCard, hReach⟩
        refine mem_linkFrontierClusters_iff.mpr ⟨hCard, fun q hq => ?_⟩
        rcases hReach q hq with ⟨p, hpS, hpG, hpq⟩; exact ⟨p, hpS, Finset.mem_erase.mpr ⟨fun hEq => hrNot (hEq ▸ hpS), hpG⟩, hpq⟩) (ihK G' hG'Card)
      have hC1 : C1.card ≤ 2 ^ k * (2 ^ 18) ^ (m + 1) := by
        have hMaps : ∀ S ∈ C1, S.erase r ∈ linkFrontierClusters (G' ∪ linkNeighbors4D r) m := fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hFC, hrS⟩; rcases mem_linkFrontierClusters_iff.mp hFC with ⟨hCard, hReach⟩
          refine mem_linkFrontierClusters_iff.mpr ⟨by rw [Finset.card_erase_of_mem hrS, hCard]; omega, fun q hq => ?_⟩
          rcases Finset.mem_erase.mp hq with ⟨hqr, hqS⟩; rcases hReach q hqS with ⟨p₀, hp₀S, hp₀G, hPath⟩
          have hLift : ∀ {b}, Relation.ReflTransGen (linkAdjIn4D S) p₀ b → b ≠ r →
              ∃ p ∈ S.erase r, p ∈ G' ∪ linkNeighbors4D r ∧ Relation.ReflTransGen (linkAdjIn4D (S.erase r)) p b := by
            intro b hP; induction hP with
            | refl => intro hne; exact ⟨p₀, Finset.mem_erase.mpr ⟨hne, hp₀S⟩, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hp₀G⟩), .refl⟩
            | @tail a c _ hac ih =>
              intro hcr; by_cases har : a = r
              · subst har; exact ⟨c, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hcr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.2.2⟩⟩), .refl⟩
              · rcases ih har with ⟨p, hp, hpF, hpa⟩; exact ⟨p, hp, hpF, hpa.tail ⟨Finset.mem_erase.mpr ⟨har, hac.1⟩, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, hac.2.2⟩⟩
          exact hLift hPath hqr
        have hInj : Set.InjOn (fun S : Finset (Link4D L) => S.erase r) C1 := fun S₁ hS₁ S₂ hS₂ hEq => by
          dsimp only at hEq; rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2, ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, hEq]
        have hCardU : (G' ∪ linkNeighbors4D r).card ≤ k + 18 := by
          have := Finset.card_union_le G' (linkNeighbors4D r); have := card_linkNeighbors4D_le_eighteen r; omega
        calc C1.card ≤ (linkFrontierClusters (G' ∪ linkNeighbors4D r) m).card := Finset.card_le_card_of_injOn _ hMaps hInj
          _ ≤ 2 ^ (G' ∪ linkNeighbors4D r).card * (2 ^ 18) ^ m := card_linkFrontierClusters_le m _
          _ ≤ 2 ^ (k + 18) * (2 ^ 18) ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hCardU)
          _ = 2 ^ k * (2 ^ 18) ^ (m + 1) := by rw [pow_add, mul_assoc, ← pow_succ']
      rw [hSplit, pow_succ]; linarith

private lemma geom_sum_range_le_higgs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) : (∑ k ∈ Finset.range n, q ^ k) ≤ 1 / (1 - q) := by
  have hId : (1 - q) * (∑ k ∈ Finset.range n, q ^ k) = 1 - q ^ n := by induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [le_div_iff₀' (by linarith : 0 < 1 - q), hId]; linarith [pow_nonneg hq0 n]

private noncomputable def linkCorePairs (K : Finset (Link4D L)) : Finset (Finset (Link4D L) × Finset (Link4D L)) :=
  (K.powerset ×ˢ K.powerset).filter (fun A => A.1 ∪ A.2 = K)

private lemma link_core_sum_le (F : Finset (Link4D L)) (hF : F.card ≤ 8) (d N : ℕ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hDeep : (2 : ℝ) ^ 20 * Real.exp (-2 * κ) < 1) :
    (∑ m ∈ Finset.Icc d N, ∑ K ∈ linkFrontierClusters F m, ∑ A ∈ linkCorePairs K,
      (Real.exp (-2 * κ)) ^ (A.1.card + A.2.card)) ≤
      (2 : ℝ) ^ 8 / (1 - (2 : ℝ) ^ 20 * Real.exp (-2 * κ)) * ((2 : ℝ) ^ 20 * Real.exp (-2 * κ)) ^ d := by
  classical
  set e₂ := Real.exp (-2 * κ); set q := (2 : ℝ) ^ 20 * e₂
  have he2_nn : 0 ≤ e₂ := Real.exp_nonneg _; have he2_le1 : e₂ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hq0 : 0 ≤ q := by positivity
  have hStep : ∀ m ∈ Finset.Icc d N, (∑ K ∈ linkFrontierClusters F m, ∑ A ∈ linkCorePairs K, e₂ ^ (A.1.card + A.2.card)) ≤ (2 : ℝ) ^ 8 * q ^ m := fun m _ => by
    have hIn : ∀ K ∈ linkFrontierClusters F m, (∑ A ∈ linkCorePairs K, e₂ ^ (A.1.card + A.2.card)) ≤ ((2 : ℝ) ^ 2) ^ m * e₂ ^ m := fun K hK => by
      have hKm : K.card = m := (mem_linkFrontierClusters_iff.mp hK).1
      calc ∑ A ∈ linkCorePairs K, e₂ ^ (A.1.card + A.2.card) ≤ ∑ _A ∈ linkCorePairs K, e₂ ^ m := Finset.sum_le_sum fun A hA =>
              pow_le_pow_of_le_one he2_nn he2_le1 (by rw [← hKm, ← (Finset.mem_filter.mp hA).2]; exact Finset.card_union_le A.1 A.2)
        _ = ((linkCorePairs K).card : ℝ) * e₂ ^ m := by simp
        _ ≤ ((2 : ℝ) ^ 2) ^ m * e₂ ^ m := mul_le_mul_of_nonneg_right (by
            have hC : (linkCorePairs K).card ≤ (2 ^ 2) ^ m := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp [hKm, ← mul_pow])
            exact_mod_cast hC) (pow_nonneg he2_nn m)
    calc _ ≤ ∑ _K ∈ linkFrontierClusters F m, ((2 : ℝ) ^ 2) ^ m * e₂ ^ m := Finset.sum_le_sum hIn
      _ = ((linkFrontierClusters F m).card : ℝ) * (((2 : ℝ) ^ 2) ^ m * e₂ ^ m) := by simp
      _ ≤ ((2 : ℝ) ^ 8 * ((2 : ℝ) ^ 18) ^ m) * (((2 : ℝ) ^ 2) ^ m * e₂ ^ m) := mul_le_mul_of_nonneg_right (by
          exact_mod_cast le_trans (card_linkFrontierClusters_le m F) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hF))) (by positivity)
      _ = (2 : ℝ) ^ 8 * q ^ m := by simp only [q]; rw [mul_assoc, ← mul_assoc (((2 : ℝ) ^ 18) ^ m), ← mul_pow, ← mul_pow]; norm_num
  have hGeom : (∑ m ∈ Finset.Icc d N, q ^ m) ≤ q ^ d / (1 - q) := by
    by_cases hLe : d ≤ N
    · have hR : (∑ m ∈ Finset.Icc d N, q ^ m) = q ^ d * ∑ k ∈ Finset.range (N + 1 - d), q ^ k := by
        rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => d + k) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
          (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - d, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_add])).symm
      rw [hR, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (geom_sum_range_le_higgs hq0 hDeep _) (pow_nonneg hq0 _)
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg (pow_nonneg hq0 _) (by linarith)
  calc _ ≤ ∑ m ∈ Finset.Icc d N, (2 : ℝ) ^ 8 * q ^ m := Finset.sum_le_sum hStep
    _ = (2 : ℝ) ^ 8 * ∑ m ∈ Finset.Icc d N, q ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ 8 * (q ^ d / (1 - q)) := mul_le_mul_of_nonneg_left hGeom (by positivity)
    _ = (2 : ℝ) ^ 8 / (1 - q) * q ^ d := by ring

noncomputable def higgsMassGapLower (κ : ℝ) : ℝ := -Real.log ((2 : ℝ) ^ 20 * Real.exp (-2 * κ))
noncomputable def higgsPrefactor (κ : ℝ) : ℝ := (2 : ℝ) ^ 9 / (1 - (2 : ℝ) ^ 20 * Real.exp (-2 * κ))
theorem higgsMassGapLower_pos {κ : ℝ} (hDeep : (2 : ℝ) ^ 20 * Real.exp (-2 * κ) < 1) : 0 < higgsMassGapLower κ := by
  unfold higgsMassGapLower; linarith [Real.log_neg (by positivity : 0 < (2 : ℝ) ^ 20 * Real.exp (-2 * κ)) hDeep]
theorem higgsPrefactor_pos {κ : ℝ} (hDeep : (2 : ℝ) ^ 20 * Real.exp (-2 * κ) < 1) : 0 < higgsPrefactor κ :=
  div_pos (by positivity) (by linarith)

/-- **Volume-Uniform Deep-Higgs Mass-Gap Bound (Explicit Constants):** Holds for EVERY 4D box `L`,
EVERY `β ≥ 0`, and EVERY `κ ≥ 0` in the deep-Higgs strip `2^20 * exp(-2κ) < 1`. -/
theorem connPlaqCorrGH4D_large_kappa_exp_decay_explicit (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L)
    (h₁ : p₁.2.1 < 3) (h₂ : p₂.2.1 < 3)
    (_hDist : 1 ≤ Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)))
    {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (hDeep : (2 : ℝ) ^ 20 * Real.exp (-2 * κ) < 1) :
    |connPlaqCorrGH4D L p₁ p₂ β κ| ≤
      higgsPrefactor κ * Real.exp (-higgsMassGapLower κ * (Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)) : ℝ)) := by
  classical
  rw [(fradkin_shenker_unitary_gauge L β κ).2.2 p₁ p₂, connPlaqCorrProca4D_eq_linked_defect_sum L p₁ p₂ β κ]
  set B := plaq4DEdges p₁ ∪ plaq4DEdges p₂; set e₂ := Real.exp (-2 * κ); set q := (2 : ℝ) ^ 20 * e₂
  set d := plaqTimeDist p₁ p₂; set N := Fintype.card (Link4D L); set P := linkedDefectPairs4D p₁ p₂
  have he2_nn : 0 ≤ e₂ := Real.exp_nonneg _; have hZpos : 0 < defectZ4D L β κ := defectZ4D_pos L β κ
  have hBcard : B.card ≤ 8 := by
    have hE4 : ∀ p : Plaq4D L, (plaq4DEdges p).card ≤ 4 := fun ⟨_, _, ⟨_, _, _, _⟩⟩ =>
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))))
    exact (Finset.card_union_le _ _).trans (by have := hE4 p₁; have := hE4 p₂; omega)
  set Tcore := (Finset.Icc d N).biUnion (fun m => (linkFrontierClusters B m).biUnion linkCorePairs)
  let decomp : Finset (Link4D L) × Finset (Link4D L) → (Finset (Link4D L) × Finset (Link4D L)) × (Finset (Link4D L) × Finset (Link4D L)) :=
    fun D => let K := linkComp4D B (D.1 ∪ D.2); ((D.1 ∩ K, D.2 ∩ K), (D.1 \ K, D.2 \ K))
  have hInj : Set.InjOn decomp P := fun D₁ _ D₂ _ hEq => by
    have h1 : D₁.1 ∩ linkComp4D B (D₁.1 ∪ D₁.2) = D₂.1 ∩ linkComp4D B (D₂.1 ∪ D₂.2) := congrArg (fun x => x.1.1) hEq
    have h2 : D₁.2 ∩ linkComp4D B (D₁.1 ∪ D₁.2) = D₂.2 ∩ linkComp4D B (D₂.1 ∪ D₂.2) := congrArg (fun x => x.1.2) hEq
    have h3 : D₁.1 \ linkComp4D B (D₁.1 ∪ D₁.2) = D₂.1 \ linkComp4D B (D₂.1 ∪ D₂.2) := congrArg (fun x => x.2.1) hEq
    have h4 : D₁.2 \ linkComp4D B (D₁.1 ∪ D₁.2) = D₂.2 \ linkComp4D B (D₂.1 ∪ D₂.2) := congrArg (fun x => x.2.2) hEq
    exact Prod.ext (by rw [← inter_union_sdiff_link D₁.1 _, ← inter_union_sdiff_link D₂.1 _, h1, h3])
      (by rw [← inter_union_sdiff_link D₁.2 _, ← inter_union_sdiff_link D₂.2 _, h2, h4])
  have hMaps : ∀ D ∈ P, decomp D ∈ Tcore ×ˢ (Finset.univ ×ˢ Finset.univ) := fun D hD => by
    set K := linkComp4D B (D.1 ∪ D.2); have hKSub : K ⊆ D.1 ∪ D.2 := fun x hx => (mem_linkComp4D_iff.mp hx).1
    have hUn : (D.1 ∩ K) ∪ (D.2 ∩ K) = K := by rw [← Finset.union_inter_distrib_right, Finset.inter_eq_right.mpr hKSub]
    have hKFront : K ∈ linkFrontierClusters B K.card := mem_linkFrontierClusters_iff.mpr ⟨rfl, fun q hq => by
      rcases (mem_linkComp4D_iff.mp hq).2 with ⟨r, hrU, hrB, hrq⟩
      exact ⟨r, mem_linkComp4D_iff.mpr ⟨hrU, r, hrU, hrB, .refl⟩, hrB, lift_linkPath_to_comp B (D.1 ∪ D.2) hrU hrB hrq⟩⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨K.card, Finset.mem_Icc.mpr
      ⟨card_ge_timeDist_of_linksLinked h₁ h₂ (Finset.mem_filter.mp hD).2, Finset.card_le_univ K⟩,
      Finset.mem_biUnion.mpr ⟨K, hKFront, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, Finset.mem_powerset.mpr Finset.inter_subset_right⟩, hUn⟩⟩⟩,
      Finset.mem_univ _⟩
  have hWFac : ∀ D : Finset (Link4D L) × Finset (Link4D L),
      defectWeight4D β κ D.1 * defectWeight4D β κ D.2 ≤
        e₂ ^ ((decomp D).1.1.card + (decomp D).1.2.card) *
          (defectWeight4D β κ (decomp D).2.1 * defectWeight4D β κ (decomp D).2.2) := fun D => by
    set K := linkComp4D B (D.1 ∪ D.2)
    have hSep1 : ∀ e₁ ∈ D.1 ∩ K, ∀ e₂ ∈ D.1 \ K, ¬ linkAdj4D e₁ e₂ := fun e₁ h1 e₂ h2 =>
      linkComp4D_sep_outside B (D.1 ∪ D.2) (Finset.mem_inter.mp h1).2
        (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp h2).1, (Finset.mem_sdiff.mp h2).2⟩)
    have hSep2 : ∀ e₁ ∈ D.2 ∩ K, ∀ e₂ ∈ D.2 \ K, ¬ linkAdj4D e₁ e₂ := fun e₁ h1 e₂ h2 =>
      linkComp4D_sep_outside B (D.1 ∪ D.2) (Finset.mem_inter.mp h1).2
        (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp h2).1, (Finset.mem_sdiff.mp h2).2⟩)
    have hEq : defectWeight4D β κ D.1 * defectWeight4D β κ D.2 =
        (defectWeight4D β κ (decomp D).1.1 * defectWeight4D β κ (decomp D).1.2) *
          (defectWeight4D β κ (decomp D).2.1 * defectWeight4D β κ (decomp D).2.2) := by
      conv_lhs => rw [← inter_union_sdiff_link D.1 K, ← inter_union_sdiff_link D.2 K]
      rw [defectWeight4D_union_of_separated β κ hSep1, defectWeight4D_union_of_separated β κ hSep2]; simp only [decomp, K]; ring
    rw [hEq, pow_add]; refine mul_le_mul_of_nonneg_right ?_ (mul_pos (defectWeight4D_pos β κ _) (defectWeight4D_pos β κ _)).le
    exact mul_le_mul (defectWeight4D_le_exp_neg_two_kappa hβ κ _) (defectWeight4D_le_exp_neg_two_kappa hβ κ _) (defectWeight4D_pos β κ _).le (pow_nonneg he2_nn _)
  have hTcoreEq : (∑ A ∈ Tcore, e₂ ^ (A.1.card + A.2.card)) =
      ∑ m ∈ Finset.Icc d N, ∑ K ∈ linkFrontierClusters B m, ∑ A ∈ linkCorePairs K, e₂ ^ (A.1.card + A.2.card) := by
    rw [Finset.sum_biUnion fun _ _ _ _ hne => Finset.disjoint_left.mpr fun A h1 h2 => by
      rcases Finset.mem_biUnion.mp h1 with ⟨K₁, hK1, hA1⟩; rcases Finset.mem_biUnion.mp h2 with ⟨K₂, hK2, hA2⟩
      exact hne ((mem_linkFrontierClusters_iff.mp hK1).1.symm.trans (((Finset.mem_filter.mp hA1).2.symm.trans (Finset.mem_filter.mp hA2).2) ▸ (mem_linkFrontierClusters_iff.mp hK2).1))]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_biUnion fun _ _ _ _ hne => Finset.disjoint_left.mpr fun A h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hFactor : (∑ D ∈ P, defectWeight4D β κ D.1 * defectWeight4D β κ D.2) ≤
      (∑ A ∈ Tcore, e₂ ^ (A.1.card + A.2.card)) * (defectZ4D L β κ) ^ 2 := by
    let g : (Finset (Link4D L) × Finset (Link4D L)) × (Finset (Link4D L) × Finset (Link4D L)) → ℝ :=
      fun x => e₂ ^ (x.1.1.card + x.1.2.card) * (defectWeight4D β κ x.2.1 * defectWeight4D β κ x.2.2)
    calc ∑ D ∈ P, defectWeight4D β κ D.1 * defectWeight4D β κ D.2
        ≤ ∑ D ∈ P, g (decomp D) := Finset.sum_le_sum fun D _ => hWFac D
      _ = ∑ x ∈ P.image decomp, g x := (Finset.sum_image (f := g) (fun x hx y hy h => hInj hx hy h)).symm
      _ ≤ ∑ x ∈ Tcore ×ˢ (Finset.univ ×ˢ Finset.univ), g x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hMaps) fun _ _ _ =>
            mul_nonneg (pow_nonneg he2_nn _) (mul_pos (defectWeight4D_pos β κ _) (defectWeight4D_pos β κ _)).le
      _ = (∑ A ∈ Tcore, e₂ ^ (A.1.card + A.2.card)) * (defectZ4D L β κ) ^ 2 := by
          simp only [g]; rw [Finset.sum_product]; dsimp only; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]; congr 1
          rw [sq, defectZ4D, Finset.sum_mul_sum, ← Finset.sum_product']
  have hNumAbs : |∑ D ∈ P, (z2Spin (plaqZ2_4D (configOfDefects4D D.1) p₁) * z2Spin (plaqZ2_4D (configOfDefects4D D.1) p₂) -
      z2Spin (plaqZ2_4D (configOfDefects4D D.1) p₁) * z2Spin (plaqZ2_4D (configOfDefects4D D.2) p₂)) *
      defectWeight4D β κ D.1 * defectWeight4D β κ D.2| ≤ (higgsPrefactor κ * q ^ d) * (defectZ4D L β κ) ^ 2 := by
    have hEach : ∀ D ∈ P, |(z2Spin (plaqZ2_4D (configOfDefects4D D.1) p₁) * z2Spin (plaqZ2_4D (configOfDefects4D D.1) p₂) -
        z2Spin (plaqZ2_4D (configOfDefects4D D.1) p₁) * z2Spin (plaqZ2_4D (configOfDefects4D D.2) p₂)) *
        defectWeight4D β κ D.1 * defectWeight4D β κ D.2| ≤ 2 * (defectWeight4D β κ D.1 * defectWeight4D β κ D.2) := fun D _ => by
      rw [mul_assoc, abs_mul, abs_of_pos (mul_pos (defectWeight4D_pos β κ D.1) (defectWeight4D_pos β κ D.2))]
      refine mul_le_mul_of_nonneg_right ?_ (mul_pos (defectWeight4D_pos β κ D.1) (defectWeight4D_pos β κ D.2)).le
      have hSpin : ∀ a : ZMod 2, |z2Spin a| = 1 := fun a => by rcases z2_cases a with rfl | rfl <;> simp [z2Spin_zero, z2Spin_one]
      calc |z2Spin _ * z2Spin _ - z2Spin _ * z2Spin _| ≤ |z2Spin _ * z2Spin _| + |z2Spin _ * z2Spin _| := abs_sub _ _
        _ = 2 := by simp [abs_mul, hSpin]; norm_num
    have hC := hTcoreEq ▸ link_core_sum_le B hBcard d N hκ hDeep
    calc _ ≤ ∑ D ∈ P, 2 * (defectWeight4D β κ D.1 * defectWeight4D β κ D.2) := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hEach)
      _ = 2 * ∑ D ∈ P, defectWeight4D β κ D.1 * defectWeight4D β κ D.2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (((2 : ℝ) ^ 8 / (1 - q) * q ^ d) * (defectZ4D L β κ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hFactor.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))) (by positivity)
      _ = (higgsPrefactor κ * q ^ d) * (defectZ4D L β κ) ^ 2 := by unfold higgsPrefactor; ring
  have hExpEq : Real.exp (-higgsMassGapLower κ * (d : ℝ)) = q ^ d := by
    rw [show -higgsMassGapLower κ * (d : ℝ) = (d : ℝ) * Real.log q by unfold higgsMassGapLower; ring,
      ← Real.log_pow, Real.exp_log (pow_pos (by positivity : 0 < q) _)]
  rw [abs_div, abs_of_pos (sq_pos_of_pos hZpos), div_le_iff₀ (sq_pos_of_pos hZpos),
    show Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)) = d from rfl, hExpEq]
  exact hNumAbs

/-- **Main Deep-Higgs Mass-Gap Theorem:** Uniform in ALL 4D volumes `L` and ALL `β ≥ 0`! -/
theorem connPlaqCorrGH4D_large_kappa_exp_decay {κ : ℝ} (hκ : 0 ≤ κ) (hDeep : (2 : ℝ) ^ 20 * Real.exp (-2 * κ) < 1) :
    ∃ C > 0, ∃ m > 0, ∀ (L : Fin 4 → ℕ) {β : ℝ}, 0 ≤ β →
      ∀ (p₁ p₂ : Plaq4D L), p₁.2.1 < 3 → p₂.2.1 < 3 →
        1 ≤ Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)) →
        |connPlaqCorrGH4D L p₁ p₂ β κ| ≤ C * Real.exp (-m * (Int.natAbs (((p₂.2.2.1 3).1 : ℤ) - ((p₁.2.2.1 3).1 : ℤ)) : ℝ)) :=
  ⟨higgsPrefactor κ, higgsPrefactor_pos hDeep, higgsMassGapLower κ, higgsMassGapLower_pos hDeep,
    fun L {_} hβ p₁ p₂ h₁ h₂ hDist => connPlaqCorrGH4D_large_kappa_exp_decay_explicit L p₁ p₂ h₁ h₂ hDist hβ hκ hDeep⟩

/-- Non-vacuity of the deep-Higgs mass-gap strip: `κ = 15` satisfies `2^20 * exp(-30) < 1`. -/
theorem higgs_gap_window_inhabited : 0 < (15 : ℝ) ∧ (2 : ℝ) ^ 20 * Real.exp (-2 * 15) < 1 := by
  refine ⟨by norm_num, ?_⟩
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hPow : (2 : ℝ) ^ 30 ≤ Real.exp 30 := by
    calc (2 : ℝ) ^ 30 ≤ (Real.exp 1) ^ 30 := pow_le_pow_left₀ (by norm_num) h2e 30
      _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num
  rw [show (-2 : ℝ) * 15 = -(30 : ℝ) by norm_num, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 30)]
  have hStrict : (2 : ℝ) ^ 20 < (2 : ℝ) ^ 30 := by norm_num
  linarith

end DeepHiggsMassGap

/-! ### 3. Exact Frozen Limit (`κ → ∞`) on Any Finite 4D Box `L` and Any `β ∈ ℝ` -/

section FrozenLimit
private lemma tendsto_defectWeight4D_ne_empty (L : Fin 4 → ℕ) (β : ℝ) {D : Finset (Link4D L)} (hD : D ≠ ∅) :
    Tendsto (fun κ : ℝ => defectWeight4D β κ D) atTop (nhds 0) := by
  have hCard : (1 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hD)
  have h1 : Tendsto (fun κ : ℝ => (-2 * (D.card : ℝ)) * κ) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith : -2 * (D.card : ℝ) < 0) tendsto_id
  have hEq : (fun κ : ℝ => -2 * κ * (D.card : ℝ) - 2 * β * ((frustPlaqs4D D).card : ℝ)) =
      fun κ => (-2 * (D.card : ℝ)) * κ + (-2 * β * ((frustPlaqs4D D).card : ℝ)) := funext fun κ => by ring
  exact Real.tendsto_exp_atBot.comp (hEq ▸ h1.atBot_add tendsto_const_nhds)
/-- **Exact `κ → ∞` Frozen Limit:** On any finite 4D box `L` and any `β ∈ ℝ`, every gauge-invariant
observable converges to its frozen vacuum value `F 0` as `κ → ∞`. -/
theorem tendsto_expectGH4D_kappa_atTop (L : Fin 4 → ℕ) (β : ℝ) (F : Z2Config4D L → ℝ)
    (hInv : ∀ g U, F (z2GaugeAct4D g U) = F U) :
    Tendsto (fun κ : ℝ => expectGH4D L β κ F) atTop (nhds (F (fun _ => 0))) := by
  have h0 : configOfDefects4D (L := L) ∅ = fun _ => 0 := funext fun _ => by simp [configOfDefects4D]
  have hEq : (fun κ : ℝ => expectGH4D L β κ F) =
      fun κ : ℝ => (∑ D : Finset (Link4D L), F (configOfDefects4D D) * defectWeight4D β κ D) / defectZ4D L β κ :=
    funext fun κ => by rw [expectGH4D_eq_proca L β κ F hInv, expectProca4D_eq_defect_ratio]
  rw [hEq]
  have hNum : Tendsto (fun κ : ℝ => ∑ D : Finset (Link4D L), F (configOfDefects4D D) * defectWeight4D β κ D)
      atTop (nhds (F (fun _ => 0))) := by
    have hSum : (∑ D : Finset (Link4D L), if D = ∅ then F (configOfDefects4D D) else 0) = F (fun _ => 0) := by simp [h0]
    rw [← hSum]; refine tendsto_finsetSum _ fun D _ => ?_
    by_cases hD : D = ∅; (subst hD; simp [defectWeight4D_empty])
    simp only [if_neg hD]; simpa only [mul_zero] using (tendsto_defectWeight4D_ne_empty L β hD).const_mul (F (configOfDefects4D D))
  have hDen : Tendsto (fun κ : ℝ => defectZ4D L β κ) atTop (nhds 1) := by
    have hSum : (∑ D : Finset (Link4D L), if D = ∅ then (1 : ℝ) else 0) = 1 := by simp
    rw [← hSum]; refine tendsto_finsetSum _ fun D _ => ?_
    by_cases hD : D = ∅; (subst hD; simp [defectWeight4D_empty])
    simp only [if_neg hD]; exact tendsto_defectWeight4D_ne_empty L β hD
  have hDiv := hNum.div hDen one_ne_zero; rw [div_one] at hDiv; exact hDiv
theorem tendsto_wilsonRectExpectGH4D_kappa_atTop (L : Fin 4 → ℕ) (R T : ℕ)
    (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) (β : ℝ) :
    Tendsto (fun κ : ℝ => wilsonRectExpectGH4D L R T hR hT z₀ t₀ β κ) atTop (nhds 1) := by
  have h0 : wilsonRect4D R T hR hT z₀ t₀ (fun _ => 0) = 1 := by simp [wilsonRect4D, plaqZ2_4D, z2Spin_zero]
  simpa [wilsonRectExpectGH4D, wilsonRectExpectGHCharge4D, h0] using
    tendsto_expectGH4D_kappa_atTop L β (wilsonRect4D R T hR hT z₀ t₀) (wilsonRect4D_gauge_invariant R T hR hT z₀ t₀)
theorem tendsto_connPlaqCorrGH4D_kappa_atTop (L : Fin 4 → ℕ) (p₁ p₂ : Plaq4D L) (β : ℝ) :
    Tendsto (fun κ : ℝ => connPlaqCorrGH4D L p₁ p₂ β κ) atTop (nhds 0) := by
  have h12 := tendsto_expectGH4D_kappa_atTop L β (fun U => z2Spin (plaqZ2_4D U p₁) * z2Spin (plaqZ2_4D U p₂)) (fun g U => twoPlaqObs4D_gauge_invariant g U p₁ p₂)
  have h1 := tendsto_expectGH4D_kappa_atTop L β (fun U => z2Spin (plaqZ2_4D U p₁)) (fun g U => congrArg z2Spin (plaqZ2_4D_gauge_invariant g U p₁))
  have h2 := tendsto_expectGH4D_kappa_atTop L β (fun U => z2Spin (plaqZ2_4D U p₂)) (fun g U => congrArg z2Spin (plaqZ2_4D_gauge_invariant g U p₂))
  simpa [connPlaqCorrGH4D, twoPlaqExpectGH4D, plaqExpectGH4D, plaqZ2_4D, z2Spin_zero] using h12.sub (h1.mul h2)
end FrozenLimit
end EverythingIsALie.LatticeGauge.FradkinShenkerZ2
