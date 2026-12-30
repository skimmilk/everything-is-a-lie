/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.LinkGeometryZ4
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.LinkDistanceGeometry

/-!
# Ambient 4D Duplicate-Lattice Defect-Link Switching Engine

Proves the abstract duplicate-lattice defect-link switching bounds on finite link subsets
`Λ₁, Λ₂ ⊆ LinkZ4` used across the deep-Higgs (large-`κ`) Fradkin–Shenker region:

1. **Link-Adjacency Distance Geometry (`linkDistZ4_le_one_of_linkAdjZ4`,
   `linkDistZ4_le_card_sub_one_of_reach`):** Every plaquette-adjacency step changes `linkDistZ4`
   by at most `1`, so any plaquette-connected cluster `K` satisfies `linkDistZ4 e₁ e₂ + 1 ≤ |K|`.
2. **Bad-Cluster & Bad-Pair Weight Bound (`sum_bad_pairs_weight_le`):** Shared Klarner–Peierls
   sum bound for duplicate-lattice defect configurations containing a large connected component
   touching a seed support `S`.
3. **Duplicate-Lattice Comparison Bound (`abs_defectExpect_diff_le`):** Compares expectations of
   any local observable `f` supported on `S ⊆ G ⊆ Λ₁ ∩ Λ₂` under two positive defect weights
   `W₁, W₂` matching on interior clusters `A ⊆ G` and obeying a cluster splitting bound `q ^ |A|`
   with `2^20 * q ≤ 1 / 2`, yielding `|𝔼₁[f] - 𝔼₂[f]| ≤ 152 * M * |S| * (2^20 * q)^d`.
-/

open scoped BigOperators Real Topology
open Set Filter

namespace SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap

noncomputable section

lemma finset_inter_union_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∩ B) ∪ (A \ B) = A := by
  ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

/-! ### 1. Link-Adjacency `ℓ∞` Distance & Cluster Reachability -/

lemma linkDistZ4_refl (e : LinkZ4) : linkDistZ4 e e = 0 := by
  unfold linkDistZ4; simp

lemma linkDistZ4_symm (e₁ e₂ : LinkZ4) : linkDistZ4 e₁ e₂ = linkDistZ4 e₂ e₁ := by
  unfold linkDistZ4; refine Finset.sup_congr rfl fun ρ _ => ?_; omega

lemma linkDistZ4_triangle (e₁ e₂ e₃ : LinkZ4) :
    linkDistZ4 e₁ e₃ ≤ linkDistZ4 e₁ e₂ + linkDistZ4 e₂ e₃ := by
  unfold linkDistZ4
  rw [Finset.sup_le_iff]; intro ρ _
  have h1 : (e₁.2 ρ - e₂.2 ρ).natAbs ≤ (Finset.univ : Finset (Fin 4)).sup fun σ => (e₁.2 σ - e₂.2 σ).natAbs :=
    Finset.le_sup (f := fun σ => (e₁.2 σ - e₂.2 σ).natAbs) (Finset.mem_univ ρ)
  have h2 : (e₂.2 ρ - e₃.2 ρ).natAbs ≤ (Finset.univ : Finset (Fin 4)).sup fun σ => (e₂.2 σ - e₃.2 σ).natAbs :=
    Finset.le_sup (f := fun σ => (e₂.2 σ - e₃.2 σ).natAbs) (Finset.mem_univ ρ)
  omega

lemma linkDistZ4_le_one_of_linkAdjZ4 {e₁ e₂ : LinkZ4} (h : linkAdjZ4 e₁ e₂) :
    linkDistZ4 e₁ e₂ ≤ 1 := by
  rcases h with rfl | hSh
  · rw [linkDistZ4_refl]; omega
  · rcases linkSharesPlaqZ4_iff.mp hSh with ⟨⟨⟨⟨α, β⟩, hlt⟩, w⟩, h1, h2⟩
    have hEdge : ∀ e ∈ plaqEdgesZ4 (⟨⟨(α, β), hlt⟩, w⟩), ∀ ρ : Fin 4, w ρ ≤ e.2 ρ ∧ e.2 ρ ≤ w ρ + 1 := by
      intro e he ρ
      simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        (simp only [stepZ4, Function.update_apply]; (try split_ifs with h) <;> (try subst h) <;> omega)
    unfold linkDistZ4; rw [Finset.sup_le_iff]; intro ρ _
    have := hEdge e₁ h1 ρ; have := hEdge e₂ h2 ρ; omega

lemma linkDistZ4_le_card_sub_one_of_reach :
    ∀ (n : ℕ) (K : Finset LinkZ4), K.card = n →
      ∀ {e₁ e₂ : LinkZ4}, e₁ ∈ K → e₂ ∈ K →
        Relation.ReflTransGen (linkAdjInZ4 K) e₁ e₂ → linkDistZ4 e₁ e₂ + 1 ≤ n := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K hCard e₁ e₂ he₁ he₂ hPath
    by_cases hEq : e₁ = e₂
    · subst hEq; rw [linkDistZ4_refl, ← hCard]; exact Finset.card_pos.mpr ⟨e₁, he₁⟩
    · have hStep : ∃ u ∈ K.erase e₁, linkAdjZ4 e₁ u ∧
          Relation.ReflTransGen (linkAdjInZ4 (K.erase e₁)) u e₂ := by
        have hAux : ∀ {x}, Relation.ReflTransGen (linkAdjInZ4 K) e₁ x → x ≠ e₁ →
            ∃ u ∈ K.erase e₁, linkAdjZ4 e₁ u ∧ Relation.ReflTransGen (linkAdjInZ4 (K.erase e₁)) u x := by
          intro x hP hxne
          induction hP with
          | refl => exact absurd rfl hxne
          | @tail a b hab hstep ihP =>
            by_cases ha : a = e₁
            · subst ha
              exact ⟨b, Finset.mem_erase.mpr ⟨hxne, hstep.2.1⟩, hstep.2.2, .refl⟩
            · obtain ⟨u, hu, h1u, hub⟩ := ihP ha
              exact ⟨u, hu, h1u, hub.tail ⟨Finset.mem_erase.mpr ⟨ha, hstep.1⟩,
                Finset.mem_erase.mpr ⟨hxne, hstep.2.1⟩, hstep.2.2⟩⟩
        exact hAux hPath (Ne.symm hEq)
      obtain ⟨u, hu, h1u, hu2⟩ := hStep
      have hCardE : (K.erase e₁).card = n - 1 := by rw [Finset.card_erase_of_mem he₁, hCard]
      have hPos : 1 ≤ n := by rw [← hCard]; exact Finset.card_pos.mpr ⟨e₁, he₁⟩
      have hSub := ih (n - 1) (by omega) (K.erase e₁) hCardE hu (Finset.mem_erase.mpr ⟨Ne.symm hEq, he₂⟩) hu2
      have hTri := linkDistZ4_triangle e₁ u e₂
      have h1 := linkDistZ4_le_one_of_linkAdjZ4 h1u
      omega

private lemma linkAdjInZ4_symm_rtc {U : Finset LinkZ4} {a b : LinkZ4}
    (h : Relation.ReflTransGen (linkAdjInZ4 U) a b) :
    Relation.ReflTransGen (linkAdjInZ4 U) b a := by
  induction h with
  | refl => exact .refl
  | @tail u v _ huv ih => exact Relation.ReflTransGen.head ⟨huv.2.1, huv.1, linkAdjZ4_symm huv.2.2⟩ ih

/-- All links in `U` reachable from `S` through `linkAdjZ4` steps inside `S ∪ U`. -/
def reachFrom (S U : Finset LinkZ4) : Finset LinkZ4 := by
  classical
  exact U.filter fun e => ∃ s ∈ S, Relation.ReflTransGen (linkAdjInZ4 (S ∪ U)) s e

lemma mem_reachFrom_iff {S U : Finset LinkZ4} {e : LinkZ4} :
    e ∈ reachFrom S U ↔ e ∈ U ∧ ∃ s ∈ S, Relation.ReflTransGen (linkAdjInZ4 (S ∪ U)) s e := by
  classical
  unfold reachFrom; simp only [Finset.mem_filter]

lemma reachFrom_subset (S U : Finset LinkZ4) : reachFrom S U ⊆ U := fun _ he =>
  (mem_reachFrom_iff.mp he).1

lemma inter_subset_reachFrom (S U : Finset LinkZ4) : S ∩ U ⊆ reachFrom S U := fun e he => by
  rcases Finset.mem_inter.mp he with ⟨heS, heU⟩
  exact mem_reachFrom_iff.mpr ⟨heU, e, heS, .refl⟩

lemma reachFrom_separated (S U : Finset LinkZ4) :
    ∀ a ∈ reachFrom S U, ∀ r ∈ U \ reachFrom S U, ¬ linkAdjZ4 a r := by
  intro a ha r hr hAdj
  rcases mem_reachFrom_iff.mp ha with ⟨haU, s, hsS, hPath⟩
  rcases Finset.mem_sdiff.mp hr with ⟨hrU, hrNot⟩
  exact hrNot (mem_reachFrom_iff.mpr ⟨hrU, s, hsS,
    hPath.tail ⟨Finset.mem_union_right _ haU, Finset.mem_union_right _ hrU, hAdj⟩⟩)

/-- Connected component of `e` inside `U` under `linkAdjZ4`. -/
def linkCompOf (U : Finset LinkZ4) (e : LinkZ4) : Finset LinkZ4 := by
  classical
  exact U.filter fun x => Relation.ReflTransGen (linkAdjInZ4 U) e x

lemma mem_linkCompOf_iff {U : Finset LinkZ4} {e x : LinkZ4} :
    x ∈ linkCompOf U e ↔ x ∈ U ∧ Relation.ReflTransGen (linkAdjInZ4 U) e x := by
  classical
  unfold linkCompOf; simp only [Finset.mem_filter]

lemma linkCompOf_spec {U : Finset LinkZ4} {e : LinkZ4} (he : e ∈ U) :
    (linkCompOf U e).Nonempty ∧ IsPlaqConnectedLinkZ4 (linkCompOf U e) ∧
    (∀ a ∈ linkCompOf U e, ∀ r ∈ U \ linkCompOf U e, ¬ linkAdjZ4 a r) := by
  have heC : e ∈ linkCompOf U e := mem_linkCompOf_iff.mpr ⟨he, .refl⟩
  refine ⟨⟨e, heC⟩, fun x hx y hy => ?_, fun a ha r hr hAdj => ?_⟩
  · have hSub : ∀ {a b}, a ∈ linkCompOf U e → Relation.ReflTransGen (linkAdjInZ4 U) a b →
        Relation.ReflTransGen (linkAdjInZ4 (linkCompOf U e)) a b := by
      intro a b ha hP; induction hP with
      | refl => exact .refl
      | @tail u v huv hStep ih =>
        exact ih.tail ⟨mem_linkCompOf_iff.mpr ⟨hStep.1, (mem_linkCompOf_iff.mp ha).2.trans huv⟩,
          mem_linkCompOf_iff.mpr ⟨hStep.2.1, (mem_linkCompOf_iff.mp ha).2.trans (huv.tail hStep)⟩, hStep.2.2⟩
    exact hSub hx ((linkAdjInZ4_symm_rtc (mem_linkCompOf_iff.mp hx).2).trans (mem_linkCompOf_iff.mp hy).2)
  · exact (Finset.mem_sdiff.mp hr).2 (mem_linkCompOf_iff.mpr ⟨(Finset.mem_sdiff.mp hr).1,
      (mem_linkCompOf_iff.mp ha).2.tail ⟨(mem_linkCompOf_iff.mp ha).1, (Finset.mem_sdiff.mp hr).1, hAdj⟩⟩)

/-- Any link `e_bad ∈ reachFrom S U` not in `S` lies in a single connected component `K` of `U`
that touches `S` via a single adjacency step and obeys `linkDistZ4 s e_bad ≤ |K|`. -/
lemma exists_bad_linkCluster {S U : Finset LinkZ4} {e_bad : LinkZ4}
    (hBad : e_bad ∈ reachFrom S U) (hNotS : e_bad ∉ S) :
    ∃ K : LinkClusterZ4, K ∈ linkClustersIn U ∧ e_bad ∈ K.links ∧
      (∀ a ∈ K.links, ∀ r ∈ U \ K.links, ¬ linkAdjZ4 a r) ∧
      ∃ s ∈ S, (∃ e₁ ∈ K.links, linkAdjZ4 s e₁) ∧ linkDistZ4 s e_bad ≤ K.links.card := by
  rcases mem_reachFrom_iff.mp hBad with ⟨heU, s₀, hs₀, hPath⟩
  have hExit : ∀ {x}, Relation.ReflTransGen (linkAdjInZ4 (S ∪ U)) s₀ x → x ∉ S →
      ∃ s ∈ S, ∃ e₁ ∈ U, linkAdjZ4 s e₁ ∧ Relation.ReflTransGen (linkAdjInZ4 U) e₁ x := by
    intro x hP hxNotS
    induction hP with
    | refl => exact absurd hs₀ hxNotS
    | @tail a b hab hstep ih =>
      have hbU : b ∈ U := (Finset.mem_union.mp hstep.2.1).resolve_left hxNotS
      by_cases haS : a ∈ S
      · exact ⟨a, haS, b, hbU, hstep.2.2, .refl⟩
      · have haU : a ∈ U := (Finset.mem_union.mp hstep.1).resolve_left haS
        obtain ⟨s, hs, e₁, he₁U, hse₁, he₁a⟩ := ih haS
        exact ⟨s, hs, e₁, he₁U, hse₁, he₁a.tail ⟨haU, hbU, hstep.2.2⟩⟩
  obtain ⟨s, hs, e₁, he₁U, hse₁, he₁Bad⟩ := hExit hPath hNotS
  have hSpec := linkCompOf_spec he₁U
  let K : LinkClusterZ4 := ⟨linkCompOf U e₁, hSpec.1, hSpec.2.1⟩
  have hKIn : K ∈ linkClustersIn U := mem_linkClustersIn_iff.mpr fun _ hx => (mem_linkCompOf_iff.mp hx).1
  have he₁K : e₁ ∈ K.links := mem_linkCompOf_iff.mpr ⟨he₁U, .refl⟩
  have hBadK : e_bad ∈ K.links := mem_linkCompOf_iff.mpr ⟨heU, he₁Bad⟩
  have hDist1 : linkDistZ4 e₁ e_bad + 1 ≤ K.links.card :=
    linkDistZ4_le_card_sub_one_of_reach K.links.card K.links rfl he₁K hBadK (K.connected e₁ he₁K e_bad hBadK)
  have hDist := (linkDistZ4_triangle s e₁ e_bad).trans (Nat.add_le_add_right (linkDistZ4_le_one_of_linkAdjZ4 hse₁) _)
  exact ⟨K, hKIn, hBadK, hSpec.2.2, s, hs, ⟨e₁, he₁K, hse₁⟩, by omega⟩

/-! ### 2. Bad-Cluster & Bad-Pair Weight Sum Bounds -/

private lemma sum_bad_clusters_weight_le {U S : Finset LinkZ4} {q : ℝ}
    (hq0 : 0 ≤ q) (hqSmall : (2 : ℝ) ^ 20 * q ≤ 1 / 2) (d : ℕ) :
    let Bad := (linkClustersIn U).filter fun K =>
      (∃ s ∈ S, ∃ e₁ ∈ K.links, linkAdjZ4 s e₁) ∧ d ≤ K.links.card
    ∑ K ∈ Bad, (4 * q) ^ K.links.card ≤ 76 * (S.card : ℝ) * ((2 : ℝ) ^ 20 * q) ^ d := by
  classical
  intro Bad
  set r : ℝ := (2 : ℝ) ^ 20 * q
  have hr0 : 0 ≤ r := by positivity
  have hOne : ∀ s : LinkZ4,
      ∑ K ∈ (linkClustersIn U).filter (fun K => (∃ e₁ ∈ K.links, linkAdjZ4 s e₁) ∧ d ≤ K.links.card),
        (4 * q) ^ K.links.card ≤ 76 * r ^ d := fun s => by
    set Ts := (linkClustersIn U).filter (fun K => (∃ e₁ ∈ K.links, linkAdjZ4 s e₁) ∧ d ≤ K.links.card)
    have hCard : ∀ m : ℕ, (Ts.filter (fun K => K.links.card = m)).card ≤ 38 * (2 ^ 18) ^ m := fun m => by
      let R := insert s (linkNeighborsZ4 s)
      have hRcard : R.card ≤ 19 := (Finset.card_insert_le s _).trans (by have := card_linkNeighborsZ4_le_eighteen s; omega)
      have hMaps : ∀ K ∈ Ts.filter (fun K => K.links.card = m),
          K.links ∈ R.biUnion (fun e₁ => linkFrontierClustersZ4 U {e₁} m) := fun K hK => by
        rcases Finset.mem_filter.mp hK with ⟨hTs, hC⟩
        rcases Finset.mem_filter.mp hTs with ⟨hIn, ⟨e₁, he₁K, hAdj⟩, _⟩
        exact Finset.mem_biUnion.mpr ⟨e₁,
          if heq : e₁ = s then heq ▸ Finset.mem_insert_self _ _
          else Finset.mem_insert_of_mem (mem_linkNeighborsZ4_iff.mpr ⟨heq, hAdj⟩),
          mem_linkFrontierClustersZ4_iff.mpr ⟨mem_linkClustersIn_iff.mp hIn, hC,
            fun x hx => ⟨e₁, he₁K, Finset.mem_singleton_self e₁, K.connected e₁ he₁K x hx⟩⟩⟩
      calc (Ts.filter (fun K => K.links.card = m)).card
          ≤ (R.biUnion (fun e₁ => linkFrontierClustersZ4 U {e₁} m)).card :=
            Finset.card_le_card_of_injOn LinkClusterZ4.links hMaps (fun _ _ _ _ h => LinkClusterZ4.ext h)
        _ ≤ ∑ e₁ ∈ R, (linkFrontierClustersZ4 U {e₁} m).card := Finset.card_biUnion_le
        _ ≤ ∑ _e₁ ∈ R, 2 * (2 ^ 18) ^ m := Finset.sum_le_sum fun e₁ _ => by
            simpa using card_linkFrontierClustersZ4_le U m {e₁}
        _ ≤ 19 * (2 * (2 ^ 18) ^ m) := by
            simp only [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hRcard
        _ = 38 * (2 ^ 18) ^ m := by ring
    calc ∑ K ∈ Ts, (4 * q) ^ K.links.card
        = ∑ m ∈ Finset.Icc (max 1 d) U.card,
            ((Ts.filter (fun K => K.links.card = m)).card : ℝ) * (4 * q) ^ m := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun K : LinkClusterZ4 => K.links.card)
            (t := Finset.Icc (max 1 d) U.card)]
          · exact Finset.sum_congr rfl fun m _ => by
              rw [Finset.sum_congr rfl fun K hK => by rw [(Finset.mem_filter.mp hK).2],
                Finset.sum_const, nsmul_eq_mul]
          · intro K hK
            rcases Finset.mem_filter.mp hK with ⟨hIn, _, hd⟩
            exact Finset.mem_Icc.mpr ⟨max_le (Finset.card_pos.mpr K.nonempty) hd,
              Finset.card_le_card (mem_linkClustersIn_iff.mp hIn)⟩
      _ ≤ ∑ m ∈ Finset.Icc (max 1 d) U.card, 38 * r ^ m := Finset.sum_le_sum fun m _ => by
          have hC : ((Ts.filter (fun K => K.links.card = m)).card : ℝ) ≤ 38 * ((2 : ℝ) ^ 18) ^ m := by
            exact_mod_cast hCard m
          have hPow : ((2 : ℝ) ^ 18) ^ m * (4 * q) ^ m = r ^ m := by
            rw [← mul_pow]; congr 1; simp only [r]; ring
          exact (mul_le_mul_of_nonneg_right hC (pow_nonneg (by positivity) m)).trans_eq
            (by rw [mul_assoc, hPow])
      _ = 38 * ∑ m ∈ Finset.Icc (max 1 d) U.card, r ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 38 * (r ^ (max 1 d) / (1 - r)) :=
          mul_le_mul_of_nonneg_left (geom_sum_Icc_le hr0 (by linarith) (max 1 d) U.card) (by norm_num)
      _ ≤ 38 * (r ^ d / (1 / 2)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div₀ (pow_nonneg hr0 _) (pow_le_pow_of_le_one hr0 (by linarith) (le_max_right 1 d))
              (by norm_num) (by linarith)) (by norm_num)
      _ = 76 * r ^ d := by ring
  have hSub : Bad ⊆ S.biUnion fun s =>
      (linkClustersIn U).filter (fun K : LinkClusterZ4 => (∃ e₁ ∈ K.links, linkAdjZ4 s e₁) ∧ d ≤ K.links.card) := fun K hK => by
    rcases Finset.mem_filter.mp hK with ⟨hIn, ⟨s, hs, hAdj⟩, hd⟩
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hIn, hAdj, hd⟩⟩
  calc ∑ K ∈ Bad, (4 * q) ^ K.links.card
      ≤ ∑ K ∈ S.biUnion (fun s => (linkClustersIn U).filter (fun K : LinkClusterZ4 =>
          (∃ e₁ ∈ K.links, linkAdjZ4 s e₁) ∧ d ≤ K.links.card)), (4 * q) ^ K.links.card :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => pow_nonneg (by positivity) _
    _ ≤ ∑ s ∈ S, ∑ K ∈ (linkClustersIn U).filter (fun K : LinkClusterZ4 => (∃ e₁ ∈ K.links, linkAdjZ4 s e₁) ∧ d ≤ K.links.card),
          (4 * q) ^ K.links.card :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ => pow_nonneg (by positivity) _
    _ ≤ ∑ _s ∈ S, 76 * r ^ d := Finset.sum_le_sum fun s _ => hOne s
    _ = 76 * (S.card : ℝ) * r ^ d := by rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma sum_pairs_with_component_le {Λ₁ Λ₂ : Finset LinkZ4}
    {W₁ W₂ : Finset LinkZ4 → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hW₁pos : ∀ D ⊆ Λ₁, 0 ≤ W₁ D) (hW₂pos : ∀ D ⊆ Λ₂, 0 ≤ W₂ D)
    (hSplit₁ : ∀ A ⊆ Λ₁, ∀ R ⊆ Λ₁, (∀ a ∈ A, ∀ r ∈ R, ¬ linkAdjZ4 a r) → W₁ (A ∪ R) ≤ q ^ A.card * W₁ R)
    (hSplit₂ : ∀ A ⊆ Λ₂, ∀ R ⊆ Λ₂, (∀ a ∈ A, ∀ r ∈ R, ¬ linkAdjZ4 a r) → W₂ (A ∪ R) ≤ q ^ A.card * W₂ R)
    (K : LinkClusterZ4) :
    let P_K := (Λ₁.powerset ×ˢ Λ₂.powerset).filter fun x =>
      K.links ⊆ x.1 ∪ x.2 ∧ ∀ a ∈ K.links, ∀ r ∈ (x.1 ∪ x.2) \ K.links, ¬ linkAdjZ4 a r
    ∑ x ∈ P_K, W₁ x.1 * W₂ x.2 ≤
      (4 * q) ^ K.links.card * (∑ D₁ ∈ Λ₁.powerset, W₁ D₁) * (∑ D₂ ∈ Λ₂.powerset, W₂ D₂) := by
  classical
  intro P_K
  let φ : (Finset LinkZ4 × Finset LinkZ4) →
      (Finset LinkZ4 × Finset LinkZ4) × (Finset LinkZ4 × Finset LinkZ4) :=
    fun x => ((x.1 ∩ K.links, x.2 ∩ K.links), (x.1 \ K.links, x.2 \ K.links))
  have hInj : Set.InjOn φ P_K := fun x _ y _ hEq => by
    simp only [φ, Prod.mk.injEq] at hEq
    exact Prod.ext
      (by rw [← finset_inter_union_sdiff x.1 K.links, ← finset_inter_union_sdiff y.1 K.links, hEq.1.1, hEq.2.1])
      (by rw [← finset_inter_union_sdiff x.2 K.links, ← finset_inter_union_sdiff y.2 K.links, hEq.1.2, hEq.2.2])
  let T := (K.links.powerset ×ˢ K.links.powerset) ×ˢ (Λ₁.powerset ×ˢ Λ₂.powerset)
  have hMaps : ∀ x ∈ P_K, φ x ∈ T := fun x hx => by
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hx).1 with ⟨h1, h2⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, Finset.mem_powerset.mpr Finset.inter_subset_right⟩,
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp h1)),
        Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp h2))⟩⟩
  have hTerm : ∀ x ∈ P_K, W₁ x.1 * W₂ x.2 ≤ q ^ K.links.card * (W₁ (x.1 \ K.links) * W₂ (x.2 \ K.links)) := fun x hx => by
    rcases Finset.mem_filter.mp hx with ⟨hP, hSubK, hSep⟩
    rcases Finset.mem_product.mp hP with ⟨h1, h2⟩
    have h1Sub := Finset.mem_powerset.mp h1; have h2Sub := Finset.mem_powerset.mp h2
    have h1Eq : x.1 = (x.1 ∩ K.links) ∪ (x.1 \ K.links) := (finset_inter_union_sdiff _ _).symm
    have h2Eq : x.2 = (x.2 ∩ K.links) ∪ (x.2 \ K.links) := (finset_inter_union_sdiff _ _).symm
    have hS1 := hSplit₁ (x.1 ∩ K.links) (Finset.inter_subset_left.trans h1Sub)
      (x.1 \ K.links) (Finset.sdiff_subset.trans h1Sub) fun a ha r hr =>
        hSep a (Finset.mem_inter.mp ha).2 r (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hr).1, (Finset.mem_sdiff.mp hr).2⟩)
    have hS2 := hSplit₂ (x.2 ∩ K.links) (Finset.inter_subset_left.trans h2Sub)
      (x.2 \ K.links) (Finset.sdiff_subset.trans h2Sub) fun a ha r hr =>
        hSep a (Finset.mem_inter.mp ha).2 r (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hr).1, (Finset.mem_sdiff.mp hr).2⟩)
    rw [← h1Eq] at hS1; rw [← h2Eq] at hS2
    have hCardGe : K.links.card ≤ (x.1 ∩ K.links).card + (x.2 ∩ K.links).card := by
      calc K.links.card = ((x.1 ∩ K.links) ∪ (x.2 ∩ K.links)).card := by
              congr 1; ext e; simp only [Finset.mem_union, Finset.mem_inter]
              exact ⟨fun he => by rcases Finset.mem_union.mp (hSubK he) with h | h; exact Or.inl ⟨h, he⟩; exact Or.inr ⟨h, he⟩,
                fun h => h.elim And.right And.right⟩
        _ ≤ _ := Finset.card_union_le _ _
    have hQ : q ^ (x.1 ∩ K.links).card * q ^ (x.2 ∩ K.links).card ≤ q ^ K.links.card := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hq0 hq1 hCardGe
    have hW1R : 0 ≤ W₁ (x.1 \ K.links) := hW₁pos _ (Finset.sdiff_subset.trans h1Sub)
    have hW2R : 0 ≤ W₂ (x.2 \ K.links) := hW₂pos _ (Finset.sdiff_subset.trans h2Sub)
    calc W₁ x.1 * W₂ x.2
        ≤ (q ^ (x.1 ∩ K.links).card * W₁ (x.1 \ K.links)) * (q ^ (x.2 ∩ K.links).card * W₂ (x.2 \ K.links)) :=
          mul_le_mul hS1 hS2 (hW₂pos _ h2Sub) (mul_nonneg (pow_nonneg hq0 _) hW1R)
      _ = (q ^ (x.1 ∩ K.links).card * q ^ (x.2 ∩ K.links).card) * (W₁ (x.1 \ K.links) * W₂ (x.2 \ K.links)) := by ring
      _ ≤ q ^ K.links.card * (W₁ (x.1 \ K.links) * W₂ (x.2 \ K.links)) :=
          mul_le_mul_of_nonneg_right hQ (mul_nonneg hW1R hW2R)
  calc ∑ x ∈ P_K, W₁ x.1 * W₂ x.2
      ≤ ∑ x ∈ P_K, q ^ K.links.card * (W₁ (φ x).2.1 * W₂ (φ x).2.2) := Finset.sum_le_sum hTerm
    _ = ∑ y ∈ P_K.image φ, q ^ K.links.card * (W₁ y.2.1 * W₂ y.2.2) :=
        (Finset.sum_image (f := fun y : (Finset LinkZ4 × Finset LinkZ4) × (Finset LinkZ4 × Finset LinkZ4) =>
          q ^ K.links.card * (W₁ y.2.1 * W₂ y.2.2)) (fun x hx y hy h => hInj hx hy h)).symm
    _ ≤ ∑ y ∈ T, q ^ K.links.card * (W₁ y.2.1 * W₂ y.2.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hMaps) fun y hy _ => by
          rcases Finset.mem_product.mp (Finset.mem_product.mp hy).2 with ⟨h1, h2⟩
          exact mul_nonneg (pow_nonneg hq0 _) (mul_nonneg (hW₁pos _ (Finset.mem_powerset.mp h1))
            (hW₂pos _ (Finset.mem_powerset.mp h2)))
    _ = ((K.links.powerset ×ˢ K.links.powerset).card : ℝ) *
          (q ^ K.links.card * (∑ D₁ ∈ Λ₁.powerset, W₁ D₁) * (∑ D₂ ∈ Λ₂.powerset, W₂ D₂)) := by
        rw [Finset.sum_product]; dsimp only
        rw [Finset.sum_const, nsmul_eq_mul]; congr 1
        rw [Finset.sum_product]; dsimp only
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, mul_assoc]
    _ = (4 * q) ^ K.links.card * (∑ D₁ ∈ Λ₁.powerset, W₁ D₁) * (∑ D₂ ∈ Λ₂.powerset, W₂ D₂) := by
        rw [Finset.card_product, Finset.card_powerset, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [mul_pow, show (4 : ℝ) ^ K.links.card = (2 : ℝ) ^ K.links.card * (2 : ℝ) ^ K.links.card by
          rw [← mul_pow]; norm_num]
        ring

/-- Shared duplicate-lattice weight bound for any set `BadP ⊆ Λ₁.powerset ×ˢ Λ₂.powerset` whose
pairs each contain a connected component `K` of `x.1 ∪ x.2` of size `≥ d` touching `S`. -/
lemma sum_bad_pairs_weight_le {Λ₁ Λ₂ S : Finset LinkZ4}
    {W₁ W₂ : Finset LinkZ4 → ℝ} {q : ℝ} {d : ℕ}
    (hq0 : 0 ≤ q) (hqSmall : (2 : ℝ) ^ 20 * q ≤ 1 / 2)
    (hW₁pos : ∀ D ⊆ Λ₁, 0 < W₁ D) (hW₂pos : ∀ D ⊆ Λ₂, 0 < W₂ D)
    (hSplit₁ : ∀ A ⊆ Λ₁, ∀ R ⊆ Λ₁, (∀ a ∈ A, ∀ r ∈ R, ¬ linkAdjZ4 a r) → W₁ (A ∪ R) ≤ q ^ A.card * W₁ R)
    (hSplit₂ : ∀ A ⊆ Λ₂, ∀ R ⊆ Λ₂, (∀ a ∈ A, ∀ r ∈ R, ¬ linkAdjZ4 a r) → W₂ (A ∪ R) ≤ q ^ A.card * W₂ R)
    {BadP : Finset (Finset LinkZ4 × Finset LinkZ4)}
    (hBadSub : BadP ⊆ Λ₁.powerset ×ˢ Λ₂.powerset)
    (hBadCover : ∀ x ∈ BadP, ∃ K : LinkClusterZ4, K ∈ linkClustersIn (Λ₁ ∪ Λ₂) ∧
      (∃ s ∈ S, ∃ e₁ ∈ K.links, linkAdjZ4 s e₁) ∧ d ≤ K.links.card ∧
      K.links ⊆ x.1 ∪ x.2 ∧ ∀ a ∈ K.links, ∀ r ∈ (x.1 ∪ x.2) \ K.links, ¬ linkAdjZ4 a r) :
    ∑ x ∈ BadP, W₁ x.1 * W₂ x.2 ≤
      76 * (S.card : ℝ) * ((2 : ℝ) ^ 20 * q) ^ d *
        ((∑ D₁ ∈ Λ₁.powerset, W₁ D₁) * (∑ D₂ ∈ Λ₂.powerset, W₂ D₂)) := by
  classical
  have hq1 : q ≤ 1 := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
  set P := Λ₁.powerset ×ˢ Λ₂.powerset
  set Z₁ : ℝ := ∑ D₁ ∈ Λ₁.powerset, W₁ D₁
  set Z₂ : ℝ := ∑ D₂ ∈ Λ₂.powerset, W₂ D₂
  have hZ₁pos : 0 < Z₁ := Finset.sum_pos (fun D hD => hW₁pos D (Finset.mem_powerset.mp hD))
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hZ₂pos : 0 < Z₂ := Finset.sum_pos (fun D hD => hW₂pos D (Finset.mem_powerset.mp hD))
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  let BadClust := (linkClustersIn (Λ₁ ∪ Λ₂)).filter fun K =>
    (∃ s ∈ S, ∃ e₁ ∈ K.links, linkAdjZ4 s e₁) ∧ d ≤ K.links.card
  have hCover : BadP ⊆ BadClust.biUnion fun K =>
      P.filter fun x => K.links ⊆ x.1 ∪ x.2 ∧ ∀ a ∈ K.links, ∀ r ∈ (x.1 ∪ x.2) \ K.links, ¬ linkAdjZ4 a r := fun x hx => by
    obtain ⟨K, hKIn, hTouch, hCard, hSub, hSep⟩ := hBadCover x hx
    exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hKIn, hTouch, hCard⟩,
      Finset.mem_filter.mpr ⟨hBadSub hx, hSub, hSep⟩⟩
  let wPair : Finset LinkZ4 × Finset LinkZ4 → ℝ := fun x => if x ∈ P then W₁ x.1 * W₂ x.2 else 0
  have hwPairNN : ∀ x, 0 ≤ wPair x := fun x => by
    dsimp only [wPair]; split_ifs with hx
    · rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
      exact mul_nonneg (hW₁pos _ (Finset.mem_powerset.mp h1)).le (hW₂pos _ (Finset.mem_powerset.mp h2)).le
    · exact le_rfl
  have hwPairEq : ∀ {T : Finset (Finset LinkZ4 × Finset LinkZ4)}, T ⊆ P →
      ∑ x ∈ T, W₁ x.1 * W₂ x.2 = ∑ x ∈ T, wPair x := fun hT =>
    Finset.sum_congr rfl fun x hx => by simp only [wPair, if_pos (hT hx)]
  calc ∑ x ∈ BadP, W₁ x.1 * W₂ x.2 = ∑ x ∈ BadP, wPair x := hwPairEq hBadSub
    _ ≤ ∑ x ∈ BadClust.biUnion _, wPair x :=
        Finset.sum_le_sum_of_subset_of_nonneg hCover fun x _ _ => hwPairNN x
    _ ≤ ∑ K ∈ BadClust, ∑ x ∈ P.filter (fun x => K.links ⊆ x.1 ∪ x.2 ∧ ∀ a ∈ K.links, ∀ r ∈ (x.1 ∪ x.2) \ K.links, ¬ linkAdjZ4 a r),
          wPair x := sum_biUnion_le_of_nonneg _ _ _ hwPairNN
    _ = ∑ K ∈ BadClust, ∑ x ∈ P.filter (fun x => K.links ⊆ x.1 ∪ x.2 ∧ ∀ a ∈ K.links, ∀ r ∈ (x.1 ∪ x.2) \ K.links, ¬ linkAdjZ4 a r),
          W₁ x.1 * W₂ x.2 := Finset.sum_congr rfl fun K _ => (hwPairEq (Finset.filter_subset _ _)).symm
    _ ≤ ∑ K ∈ BadClust, (4 * q) ^ K.links.card * (Z₁ * Z₂) := Finset.sum_le_sum fun K _ =>
          (sum_pairs_with_component_le hq0 hq1 (fun D hD => (hW₁pos D hD).le)
            (fun D hD => (hW₂pos D hD).le) hSplit₁ hSplit₂ K).trans_eq (by ring)
    _ = (∑ K ∈ BadClust, (4 * q) ^ K.links.card) * (Z₁ * Z₂) := (Finset.sum_mul _ _ _).symm
    _ ≤ (76 * (S.card : ℝ) * ((2 : ℝ) ^ 20 * q) ^ d) * (Z₁ * Z₂) :=
          mul_le_mul_of_nonneg_right (sum_bad_clusters_weight_le hq0 hqSmall d) (mul_pos hZ₁pos hZ₂pos).le

/-! ### 3. Master Switching Comparison Theorem -/

/-- **Master Duplicate-Lattice Expectation Comparison Bound:** Compares expectations of a local
observable `f` (supported on `S ⊆ G ⊆ Λ₁ ∩ Λ₂`, bounded by `M`) under two defect weights matching
on interior clusters `A ⊆ G` and obeying a cluster splitting bound `q ^ |A|`. -/
theorem abs_defectExpect_diff_le {Λ₁ Λ₂ S G : Finset LinkZ4}
    {W₁ W₂ W_int f : Finset LinkZ4 → ℝ} {M q : ℝ} {d : ℕ}
    (hSG : S ⊆ G) (hG1 : G ⊆ Λ₁) (hG2 : G ⊆ Λ₂)
    (hDist : ∀ e ∈ Λ₁ ∪ Λ₂, e ∉ G → ∀ s ∈ S, d ≤ linkDistZ4 s e)
    (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hqSmall : (2 : ℝ) ^ 20 * q ≤ 1 / 2)
    (hW₁pos : ∀ D ⊆ Λ₁, 0 < W₁ D) (hW₂pos : ∀ D ⊆ Λ₂, 0 < W₂ D)
    (hMatch₁ : ∀ A ⊆ G, ∀ R ⊆ Λ₁, (∀ a ∈ A, ∀ r ∈ R, ¬ linkAdjZ4 a r) → W₁ (A ∪ R) = W_int A * W₁ R)
    (hMatch₂ : ∀ A ⊆ G, ∀ R ⊆ Λ₂, (∀ a ∈ A, ∀ r ∈ R, ¬ linkAdjZ4 a r) → W₂ (A ∪ R) = W_int A * W₂ R)
    (hSplit₁ : ∀ A ⊆ Λ₁, ∀ R ⊆ Λ₁, (∀ a ∈ A, ∀ r ∈ R, ¬ linkAdjZ4 a r) → W₁ (A ∪ R) ≤ q ^ A.card * W₁ R)
    (hSplit₂ : ∀ A ⊆ Λ₂, ∀ R ⊆ Λ₂, (∀ a ∈ A, ∀ r ∈ R, ¬ linkAdjZ4 a r) → W₂ (A ∪ R) ≤ q ^ A.card * W₂ R)
    (hfB : ∀ D, |f D| ≤ M)
    (hfDep : ∀ D₁ D₂, D₁ ∩ S = D₂ ∩ S → f D₁ = f D₂) :
    |(∑ D₁ ∈ Λ₁.powerset, f D₁ * W₁ D₁) / (∑ D₁ ∈ Λ₁.powerset, W₁ D₁) -
      (∑ D₂ ∈ Λ₂.powerset, f D₂ * W₂ D₂) / (∑ D₂ ∈ Λ₂.powerset, W₂ D₂)| ≤
      152 * M * (S.card : ℝ) * ((2 : ℝ) ^ 20 * q) ^ d := by
  classical
  set Z₁ : ℝ := ∑ D₁ ∈ Λ₁.powerset, W₁ D₁
  set Z₂ : ℝ := ∑ D₂ ∈ Λ₂.powerset, W₂ D₂
  have hZ₁pos : 0 < Z₁ := Finset.sum_pos (fun D hD => hW₁pos D (Finset.mem_powerset.mp hD))
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hZ₂pos : 0 < Z₂ := Finset.sum_pos (fun D hD => hW₂pos D (Finset.mem_powerset.mp hD))
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  set P := Λ₁.powerset ×ˢ Λ₂.powerset
  set Good := P.filter fun x => reachFrom S (x.1 ∪ x.2) ⊆ G
  set BadP := P.filter fun x => ¬ reachFrom S (x.1 ∪ x.2) ⊆ G
  have hDiffEq : (∑ D₁ ∈ Λ₁.powerset, f D₁ * W₁ D₁) / Z₁ - (∑ D₂ ∈ Λ₂.powerset, f D₂ * W₂ D₂) / Z₂ =
      (∑ x ∈ P, (f x.1 - f x.2) * (W₁ x.1 * W₂ x.2)) / (Z₁ * Z₂) := by
    have hNum : ∑ x ∈ P, (f x.1 - f x.2) * (W₁ x.1 * W₂ x.2) =
        (∑ D₁ ∈ Λ₁.powerset, f D₁ * W₁ D₁) * Z₂ - (∑ D₂ ∈ Λ₂.powerset, f D₂ * W₂ D₂) * Z₁ := by
      rw [Finset.sum_product]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun D₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun D₂ _ => by ring
      · rw [Finset.sum_mul, Finset.sum_comm]; refine Finset.sum_congr rfl fun D₂ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun D₁ _ => by ring
    rw [hNum]; field_simp [hZ₁pos.ne', hZ₂pos.ne']
  have hGoodZero : ∑ x ∈ Good, (f x.1 - f x.2) * (W₁ x.1 * W₂ x.2) = 0 := by
    let sw : Finset LinkZ4 × Finset LinkZ4 → Finset LinkZ4 × Finset LinkZ4 := fun x =>
      let C := reachFrom S (x.1 ∪ x.2)
      ((x.1 \ C) ∪ (x.2 ∩ C), (x.2 \ C) ∪ (x.1 ∩ C))
    have hUnion : ∀ x, (sw x).1 ∪ (sw x).2 = x.1 ∪ x.2 := fun x => by
      ext e; simp only [sw, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hInv : ∀ x, sw (sw x) = x := fun x => by
      have hC : reachFrom S ((sw x).1 ∪ (sw x).2) = reachFrom S (x.1 ∪ x.2) := by rw [hUnion]
      apply Prod.ext <;> (ext e; simp only [sw, hC, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto)
    have hMem : ∀ x ∈ Good, sw x ∈ Good := fun x hx => by
      rcases Finset.mem_filter.mp hx with ⟨hP, hG⟩
      rcases Finset.mem_product.mp hP with ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr ?_⟩, ?_⟩
      · exact Finset.union_subset (Finset.sdiff_subset.trans (Finset.mem_powerset.mp h1))
          (Finset.inter_subset_right.trans (hG.trans hG1))
      · exact Finset.union_subset (Finset.sdiff_subset.trans (Finset.mem_powerset.mp h2))
          (Finset.inter_subset_right.trans (hG.trans hG2))
      · rw [hUnion]; exact hG
    have hNeg : ∀ x ∈ Good, -((f x.1 - f x.2) * (W₁ x.1 * W₂ x.2)) =
        (f (sw x).1 - f (sw x).2) * (W₁ (sw x).1 * W₂ (sw x).2) := fun x hx => by
      rcases Finset.mem_filter.mp hx with ⟨hP, hG⟩
      rcases Finset.mem_product.mp hP with ⟨h1, h2⟩
      have h1Sub := Finset.mem_powerset.mp h1; have h2Sub := Finset.mem_powerset.mp h2
      set C := reachFrom S (x.1 ∪ x.2)
      have hSep := reachFrom_separated S (x.1 ∪ x.2)
      have hW1 : W₁ x.1 = W_int (x.1 ∩ C) * W₁ (x.1 \ C) := by
        conv_lhs => rw [← finset_inter_union_sdiff x.1 C]
        exact hMatch₁ (x.1 ∩ C) (Finset.inter_subset_right.trans hG) (x.1 \ C) (Finset.sdiff_subset.trans h1Sub)
          fun a ha r hr => hSep a (Finset.mem_inter.mp ha).2 r
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hr).1, (Finset.mem_sdiff.mp hr).2⟩)
      have hW2 : W₂ x.2 = W_int (x.2 ∩ C) * W₂ (x.2 \ C) := by
        conv_lhs => rw [← finset_inter_union_sdiff x.2 C]
        exact hMatch₂ (x.2 ∩ C) (Finset.inter_subset_right.trans hG) (x.2 \ C) (Finset.sdiff_subset.trans h2Sub)
          fun a ha r hr => hSep a (Finset.mem_inter.mp ha).2 r
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hr).1, (Finset.mem_sdiff.mp hr).2⟩)
      have hW1' : W₁ (sw x).1 = W_int (x.2 ∩ C) * W₁ (x.1 \ C) := by
        change W₁ ((x.1 \ C) ∪ (x.2 ∩ C)) = _; rw [Finset.union_comm]
        exact hMatch₁ (x.2 ∩ C) (Finset.inter_subset_right.trans hG) (x.1 \ C) (Finset.sdiff_subset.trans h1Sub)
          fun a ha r hr => hSep a (Finset.mem_inter.mp ha).2 r
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hr).1, (Finset.mem_sdiff.mp hr).2⟩)
      have hW2' : W₂ (sw x).2 = W_int (x.1 ∩ C) * W₂ (x.2 \ C) := by
        change W₂ ((x.2 \ C) ∪ (x.1 ∩ C)) = _; rw [Finset.union_comm]
        exact hMatch₂ (x.1 ∩ C) (Finset.inter_subset_right.trans hG) (x.2 \ C) (Finset.sdiff_subset.trans h2Sub)
          fun a ha r hr => hSep a (Finset.mem_inter.mp ha).2 r
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hr).1, (Finset.mem_sdiff.mp hr).2⟩)
      have hf1 : f (sw x).1 = f x.2 := hfDep _ _ (by
        ext e; simp only [sw, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun ⟨h, heS⟩ => ⟨h.elim (fun ⟨h1e, hnc⟩ => absurd (inter_subset_reachFrom S (x.1 ∪ x.2)
          (Finset.mem_inter.mpr ⟨heS, Finset.mem_union_left _ h1e⟩)) hnc) And.left, heS⟩,
          fun ⟨h2e, heS⟩ => ⟨Or.inr ⟨h2e, inter_subset_reachFrom S (x.1 ∪ x.2)
            (Finset.mem_inter.mpr ⟨heS, Finset.mem_union_right _ h2e⟩)⟩, heS⟩⟩)
      have hf2 : f (sw x).2 = f x.1 := hfDep _ _ (by
        ext e; simp only [sw, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun ⟨h, heS⟩ => ⟨h.elim (fun ⟨h2e, hnc⟩ => absurd (inter_subset_reachFrom S (x.1 ∪ x.2)
          (Finset.mem_inter.mpr ⟨heS, Finset.mem_union_right _ h2e⟩)) hnc) And.left, heS⟩,
          fun ⟨h1e, heS⟩ => ⟨Or.inr ⟨h1e, inter_subset_reachFrom S (x.1 ∪ x.2)
            (Finset.mem_inter.mpr ⟨heS, Finset.mem_union_left _ h1e⟩)⟩, heS⟩⟩)
      rw [hf1, hf2, hW1', hW2', hW1, hW2]; ring
    have hEq := Finset.sum_nbij' sw sw
      (f := fun x => -((f x.1 - f x.2) * (W₁ x.1 * W₂ x.2)))
      (g := fun x => (f x.1 - f x.2) * (W₁ x.1 * W₂ x.2))
      hMem hMem (fun x _ => hInv x) (fun x _ => hInv x) hNeg
    rw [Finset.sum_neg_distrib] at hEq; linarith
  have hSplitSum : ∑ x ∈ P, (f x.1 - f x.2) * (W₁ x.1 * W₂ x.2) =
      ∑ x ∈ BadP, (f x.1 - f x.2) * (W₁ x.1 * W₂ x.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not P (fun x => reachFrom S (x.1 ∪ x.2) ⊆ G), hGoodZero, zero_add]
  have hBadBound : ∑ x ∈ BadP, W₁ x.1 * W₂ x.2 ≤ 76 * (S.card : ℝ) * ((2 : ℝ) ^ 20 * q) ^ d * (Z₁ * Z₂) :=
    sum_bad_pairs_weight_le hq0 hqSmall hW₁pos hW₂pos hSplit₁ hSplit₂ (Finset.filter_subset _ _) fun x hx => by
      rcases Finset.mem_filter.mp hx with ⟨hP, hNotG⟩
      rcases Finset.mem_product.mp hP with ⟨h1, h2⟩
      have hSubU : x.1 ∪ x.2 ⊆ Λ₁ ∪ Λ₂ := Finset.union_subset_union (Finset.mem_powerset.mp h1) (Finset.mem_powerset.mp h2)
      rw [Finset.subset_iff] at hNotG; push Not at hNotG
      obtain ⟨e_bad, heBadR, heNotG⟩ := hNotG
      obtain ⟨K, hKIn, _, hKSep, s, hsS, hTouch, hDistK⟩ :=
        exists_bad_linkCluster heBadR (fun h => heNotG (hSG h))
      have hDistD : d ≤ linkDistZ4 s e_bad := hDist e_bad (hSubU (reachFrom_subset S _ heBadR)) heNotG s hsS
      exact ⟨K, mem_linkClustersIn_iff.mpr ((mem_linkClustersIn_iff.mp hKIn).trans hSubU),
        ⟨s, hsS, hTouch⟩, le_trans hDistD hDistK, mem_linkClustersIn_iff.mp hKIn, hKSep⟩
  rw [hDiffEq, hSplitSum, abs_div, abs_of_pos (mul_pos hZ₁pos hZ₂pos), div_le_iff₀ (mul_pos hZ₁pos hZ₂pos)]
  calc |∑ x ∈ BadP, (f x.1 - f x.2) * (W₁ x.1 * W₂ x.2)|
      ≤ ∑ x ∈ BadP, |(f x.1 - f x.2) * (W₁ x.1 * W₂ x.2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ BadP, (2 * M) * (W₁ x.1 * W₂ x.2) := Finset.sum_le_sum fun x hx => by
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hx).1 with ⟨h1, h2⟩
          rw [abs_mul, abs_of_pos (mul_pos (hW₁pos _ (Finset.mem_powerset.mp h1)) (hW₂pos _ (Finset.mem_powerset.mp h2)))]
          exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hfB x.1, hfB x.2]))
            (mul_pos (hW₁pos _ (Finset.mem_powerset.mp h1)) (hW₂pos _ (Finset.mem_powerset.mp h2))).le
    _ = (2 * M) * ∑ x ∈ BadP, W₁ x.1 * W₂ x.2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * M) * (76 * (S.card : ℝ) * ((2 : ℝ) ^ 20 * q) ^ d * (Z₁ * Z₂)) :=
          mul_le_mul_of_nonneg_left hBadBound (by linarith)
    _ = 152 * M * (S.card : ℝ) * ((2 : ℝ) ^ 20 * q) ^ d * (Z₁ * Z₂) := by ring

end
end SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
