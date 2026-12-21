/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.FradkinShenker.SUNSuperPolymer

/-!
# Rectangle Crossing Locality, Tree-Sum Bound & Super-Polymer Kotecký–Preiss Convergence

Establishes volume-uniform and rank-uniform (`∀ N ≥ 2`) Kotecký–Preiss convergence for the
4D `SU(N)` fundamental gauge–Higgs super-polymer gas on arbitrary `R × T` Wilson loops:
1. Rectangle crossing locality (`rectLoopCoord03_crossing_d1_le`, `card_rectLoop_ball_le`,
   `d1_03_le_of_mem_plaqSetEdges`).
2. Inductive exponential tree-sum bound (`connSets`, `sum_connSet_le`).
3. Coupled window (`InCoupledHiggsWindow`, `coupledHiggsWindow_nonempty`) and super-polymer
   Kotecký–Preiss convergence with linear-in-perimeter touching-cluster weight bounds
   (`koteckyPreissCond_superBox_and_touch_bounds`).
-/

namespace EverythingIsALie.LatticeGauge.FradkinShenkerSUN
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.SUND4Coupled EverythingIsALie.LatticeGauge.PolymerCluster
open EverythingIsALie.LatticeGauge.Z2D4 MeasureTheory
open SU2D4Coupled (PolymerBox4D incompat4D incompat4D_refl incompat4D_symm
  frontierClusters4D plaqSetEdges plaqSharesEdge4D_refl components4D components4D_mem_valid
  biUnion_components4D mem_PolymerBox4D mem_frontierClusters4D_iff
  card_frontierClusters4D_le geom_sum_range_le' sum_biUnion_le_of_nonneg)
noncomputable section

private abbrev Plaq4D' (L : Fin 4 → ℕ) := Z2D4.Plaq4D L

/-! ### 1. Rectangle Crossing Locality & Pinned-Edge Plaquette Count -/

section CrossingLocality
variable {L : Fin 4 → ℕ}

private lemma d1_03_plaqEdges_le (p : Plaq4D' L) {e₁ e₂ : Link4D L} (h1 : e₁ ∈ plaq4DEdges p) (h2 : e₂ ∈ plaq4DEdges p) :
    d1_03 ((e₁.2.1 0).1, (e₁.2.1 3).1) ((e₂.2.1 0).1, (e₂.2.1 3).1) ≤ 2 := by
  have hStep : ∀ e ∈ plaq4DEdges p, d1_03 ((p.2.2.1 0).1, (p.2.2.1 3).1) ((e.2.1 0).1, (e.2.1 3).1) ≤ 1 := fun e he => by
    rw [SU2D4Coupled.plaq4DEdges_eq_four] at he; rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · simp [SU2D4Coupled.plaqEdge1, d1_03]
    · simp only [SU2D4Coupled.plaqEdge2, stepSite, d1_03]; fin_cases μ <;> simp
    · simp only [SU2D4Coupled.plaqEdge3, stepSite, d1_03]; fin_cases ν <;> simp
    · simp [SU2D4Coupled.plaqEdge4, d1_03]
  have := d1_03_triangle ((e₁.2.1 0).1, (e₁.2.1 3).1) ((p.2.2.1 0).1, (p.2.2.1 3).1) ((e₂.2.1 0).1, (e₂.2.1 3).1)
  rw [d1_03_symm ((e₁.2.1 0).1, (e₁.2.1 3).1) ((p.2.2.1 0).1, (p.2.2.1 3).1)] at this
  exact this.trans (Nat.add_le_add (hStep e₁ h1) (hStep e₂ h2))

theorem d1_03_le_of_mem_plaqSetEdges {γ : Finset (Plaq4D' L)} (hγ : γ ∈ PolymerBox4D L)
    {e₁ e₂ : Link4D L} (h1 : e₁ ∈ plaqSetEdges γ) (h2 : e₂ ∈ plaqSetEdges γ) :
    d1_03 ((e₁.2.1 0).1, (e₁.2.1 3).1) ((e₂.2.1 0).1, (e₂.2.1 3).1) ≤ 2 * γ.card := by
  classical
  rcases Finset.mem_biUnion.mp h1 with ⟨p₁, hp₁, he₁⟩; rcases Finset.mem_biUnion.mp h2 with ⟨p₂, hp₂, he₂⟩
  let ball : ℕ → Finset (Plaq4D' L) := fun k => Nat.rec {p₁} (fun _ S => S ∪ γ.filter fun q => ∃ p ∈ S, plaqSharesEdge4D p q) k
  have hSub : ∀ k, ball k ⊆ γ := fun k => by induction k with | zero => simp [ball, hp₁] | succ k ih => exact Finset.union_subset ih (Finset.filter_subset _ _)
  have hMono : ∀ k, ball k ⊆ ball (k + 1) := fun k => Finset.subset_union_left
  have hDist : ∀ k, ∀ q ∈ ball k, ∀ e ∈ plaq4DEdges q,
      d1_03 ((e₁.2.1 0).1, (e₁.2.1 3).1) ((e.2.1 0).1, (e.2.1 3).1) ≤ 2 * (k + 1) := fun k => by
    induction k with
    | zero => intro q hq e he; rw [show q = p₁ from Finset.mem_singleton.mp hq] at he; exact d1_03_plaqEdges_le p₁ he₁ he
    | succ k ih =>
      intro q hq e he; rcases Finset.mem_union.mp hq with hqk | hqNew
      · exact (ih q hqk e he).trans (by omega)
      · rcases (Finset.mem_filter.mp hqNew).2 with ⟨p, hp, em, hmp, hmq⟩
        have t := d1_03_triangle ((e₁.2.1 0).1, (e₁.2.1 3).1) ((em.2.1 0).1, (em.2.1 3).1) ((e.2.1 0).1, (e.2.1 3).1)
        have h1' := ih p hp em hmp; have h2' := d1_03_plaqEdges_le q hmq he; omega
  have hStab : ∃ k < γ.card, ball (k + 1) = ball k := Classical.byContradiction fun hNo => by
    push Not at hNo
    have hGrow : ∀ k ≤ γ.card, k + 1 ≤ (ball k).card := fun k => by
      induction k with
      | zero => intro _; simp [ball]
      | succ k ih => intro hk; have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hMono k, (hNo k (by omega)).symm⟩); have := ih (by omega); omega
    have h1' := hGrow γ.card le_rfl; have h2' := Finset.card_le_card (hSub γ.card); omega
  obtain ⟨k, hkLt, hkEq⟩ := hStab
  have hp₁In : ∀ m, p₁ ∈ ball m := fun m => by induction m with | zero => simp [ball] | succ m ih => exact hMono m ih
  have hReachIn : ∀ {q}, Relation.ReflTransGen (adjIn4D γ) p₁ q → q ∈ ball k := fun hr => by
    induction hr with | refl => exact hp₁In k | @tail a b _ hab ih => rw [← hkEq]; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hab.2.1, a, ih, hab.2.2⟩)
  exact (hDist k p₂ (hReachIn ((mem_PolymerBox4D.mp hγ).2 p₁ hp₁ p₂ hp₂)) e₂ he₂).trans (by omega)

lemma card_plaqsContainingEdge4D_le (e : Link4D L) :
    ((Finset.univ : Finset (Plaq4D' L)).filter fun q => e ∈ plaq4DEdges q).card ≤ 21 := by
  classical
  set S := (Finset.univ : Finset (Plaq4D' L)).filter fun q => e ∈ plaq4DEdges q
  by_cases hE : S = ∅; (simp [hE])
  obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
  have hSub : S ⊆ insert p₀ (plaqNeighbors4D p₀) := fun q hq => by
    by_cases hEq : q = p₀; (subst hEq; exact Finset.mem_insert_self _ _)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, (Finset.mem_filter.mp hp₀).2, (Finset.mem_filter.mp hq).2⟩⟩⟩)
  exact (Finset.card_le_card hSub).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_plaqNeighbors4D_le_twenty p₀)))

end CrossingLocality

/-! ### 2. Inductive Exponential Tree-Sum Bound -/

section TreeSumBound

def connSets {α : Type*} [DecidableEq α] (V : Finset α) (Rel : α → α → Prop) [DecidableRel Rel]
    (K : ℕ) (γ₀ : α) : Finset (Finset α) := by
  classical exact V.powerset.filter fun 𝒞 => γ₀ ∈ 𝒞 ∧ 𝒞.card ≤ K ∧
    ∀ γ ∈ 𝒞, Relation.ReflTransGen (fun x y => x ∈ 𝒞 ∧ y ∈ 𝒞 ∧ Rel x y) γ₀ γ

lemma mem_connSets {α : Type*} [DecidableEq α] {V : Finset α} {Rel : α → α → Prop} [DecidableRel Rel]
    {K : ℕ} {γ₀ : α} {𝒞 : Finset α} :
    𝒞 ∈ connSets V Rel K γ₀ ↔ 𝒞 ⊆ V ∧ γ₀ ∈ 𝒞 ∧ 𝒞.card ≤ K ∧
      ∀ γ ∈ 𝒞, Relation.ReflTransGen (fun x y => x ∈ 𝒞 ∧ y ∈ 𝒞 ∧ Rel x y) γ₀ γ := by
  classical simp [connSets]

theorem sum_connSet_le {α : Type*} [DecidableEq α] (V : Finset α) (Rel : α → α → Prop) [DecidableRel Rel]
    (hSymm : ∀ x y, Rel x y → Rel y x) (sz : α → ℕ) (w : α → ℝ) (hw : ∀ γ ∈ V, 0 ≤ w γ) (a : ℝ)
    (hDom : ∀ γ ∈ V, ∑ r ∈ V.filter (Rel γ), w r * Real.exp ((a + 1) * (sz r : ℝ)) ≤ (sz γ : ℝ)) :
    ∀ (K : ℕ) (γ₀ : α), γ₀ ∈ V →
      ∑ 𝒞 ∈ connSets V Rel K γ₀, (∏ γ ∈ 𝒞, w γ) * Real.exp (a * ∑ γ ∈ 𝒞, (sz γ : ℝ)) ≤
        w γ₀ * Real.exp ((a + 1) * (sz γ₀ : ℝ)) := by
  classical
  intro K; induction K with
  | zero =>
    intro γ₀ hγ₀
    have hEmp : connSets V Rel 0 γ₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun 𝒞 h𝒞 => by
      rcases mem_connSets.mp h𝒞 with ⟨_, hMem, hCard, _⟩; have := Finset.card_pos.mpr ⟨γ₀, hMem⟩; omega
    rw [hEmp, Finset.sum_empty]; exact mul_nonneg (hw γ₀ hγ₀) (Real.exp_nonneg _)
  | succ K ih =>
    intro γ₀ hγ₀; set Nb := V.filter (Rel γ₀)
    let W : Finset α → ℝ := fun 𝒞 => (∏ γ ∈ 𝒞, w γ) * Real.exp (a * ∑ γ ∈ 𝒞, (sz γ : ℝ))
    let compOf : Finset α → α → Finset α := fun S r => S.filter fun x => Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ Rel u v) r x
    let repOf : Finset α → Finset α → α := fun _ C => if h : (C ∩ Nb).Nonempty then h.choose else γ₀
    let encode : Finset α → (∀ _ : Nb, Option (Finset α)) := fun 𝒞 r => if _ : r.1 ∈ 𝒞.erase γ₀ ∧ repOf (𝒞.erase γ₀) (compOf (𝒞.erase γ₀) r.1) = r.1 then some (compOf (𝒞.erase γ₀) r.1) else none
    let optVal : ∀ _ : Nb, Option (Finset α) → ℝ := fun _ o => match o with | none => 1 | some C => W C
    let optFin : ∀ r : Nb, Finset (Option (Finset α)) := fun r => insert none ((connSets V Rel K r.1).image some)
    have hRev : ∀ (S : Finset α) {x y}, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ Rel u v) x y →
        Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ Rel u v) y x := fun S {x y} h => by
      induction h with | refl => exact .refl | @tail u v _ huv ih' => exact (Relation.ReflTransGen.single ⟨huv.2.1, huv.1, hSymm _ _ huv.2.2⟩).trans ih'
    have hMemComp : ∀ 𝒞 ∈ connSets V Rel (K + 1) γ₀, ∀ x ∈ 𝒞.erase γ₀, (compOf (𝒞.erase γ₀) x ∩ Nb).Nonempty := fun 𝒞 h𝒞 x hx => by
      rcases mem_connSets.mp h𝒞 with ⟨hSubV, _, _, hConn⟩
      have hStep : ∀ {y}, Relation.ReflTransGen (fun u v => u ∈ 𝒞 ∧ v ∈ 𝒞 ∧ Rel u v) γ₀ y → y ∈ 𝒞.erase γ₀ →
          ∃ r ∈ 𝒞.erase γ₀, r ∈ Nb ∧ Relation.ReflTransGen (fun u v => u ∈ 𝒞.erase γ₀ ∧ v ∈ 𝒞.erase γ₀ ∧ Rel u v) r y := fun hp => by
        induction hp with
        | refl => intro h; exact absurd rfl (Finset.ne_of_mem_erase h)
        | @tail u v _ huv ih' =>
          intro hv; by_cases hu : u = γ₀
          · subst hu; exact ⟨v, hv, Finset.mem_filter.mpr ⟨hSubV (Finset.mem_of_mem_erase hv), huv.2.2⟩, .refl⟩
          · obtain ⟨r, hr, hrNb, hru⟩ := ih' (Finset.mem_erase.mpr ⟨hu, huv.1⟩)
            exact ⟨r, hr, hrNb, hru.tail ⟨Finset.mem_erase.mpr ⟨hu, huv.1⟩, hv, huv.2.2⟩⟩
      obtain ⟨r, hr, hrNb, hrx⟩ := hStep (hConn x (Finset.mem_of_mem_erase hx)) hx
      exact ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hr, hRev _ hrx⟩, hrNb⟩⟩
    have hCompSymm : ∀ (S : Finset α) {x y}, y ∈ compOf S x → compOf S y = compOf S x := fun S {x y} hy => by
      rcases Finset.mem_filter.mp hy with ⟨_, hxy⟩
      ext z; simp only [compOf, Finset.mem_filter]; exact ⟨fun ⟨hz, hyz⟩ => ⟨hz, hxy.trans hyz⟩, fun ⟨hz, hxz⟩ => ⟨hz, (hRev S hxy).trans hxz⟩⟩
    have hRecon : ∀ 𝒞 ∈ connSets V Rel (K + 1) γ₀,
        𝒞 = insert γ₀ ((Finset.univ : Finset Nb).biUnion fun r => (encode 𝒞 r).getD ∅) := fun 𝒞 h𝒞 => by
      have hγ₀𝒞 := (mem_connSets.mp h𝒞).2.1
      ext x; simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]; constructor
      · intro hx; by_cases hx0 : x = γ₀; (exact Or.inl hx0)
        right; have hxE : x ∈ 𝒞.erase γ₀ := Finset.mem_erase.mpr ⟨hx0, hx⟩
        have hne := hMemComp 𝒞 h𝒞 x hxE; set r₀ := hne.choose
        rcases Finset.mem_inter.mp hne.choose_spec with ⟨hr₀C, hr₀Nb⟩
        refine ⟨⟨r₀, hr₀Nb⟩, ?_⟩
        have hEqC : compOf (𝒞.erase γ₀) r₀ = compOf (𝒞.erase γ₀) x := hCompSymm (𝒞.erase γ₀) hr₀C
        have hrep : repOf (𝒞.erase γ₀) (compOf (𝒞.erase γ₀) r₀) = r₀ := by simp only [repOf, hEqC, dif_pos hne]; rfl
        change x ∈ (if _ : r₀ ∈ 𝒞.erase γ₀ ∧ repOf (𝒞.erase γ₀) (compOf (𝒞.erase γ₀) r₀) = r₀ then some (compOf (𝒞.erase γ₀) r₀) else none).getD ∅
        rw [dif_pos ⟨(Finset.mem_filter.mp hr₀C).1, hrep⟩, Option.getD_some, hEqC]
        exact Finset.mem_filter.mpr ⟨hxE, .refl⟩
      · rintro (rfl | ⟨r, hx⟩); (exact hγ₀𝒞)
        simp only [encode] at hx; split_ifs at hx with h
        · simp only [Option.getD_some] at hx; exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
        · simp at hx
    have hDisjEnc : ∀ 𝒞 ∈ connSets V Rel (K + 1) γ₀, ∀ r₁ r₂ : Nb, r₁ ≠ r₂ →
        Disjoint ((encode 𝒞 r₁).getD ∅) ((encode 𝒞 r₂).getD ∅) := fun 𝒞 _ r₁ r₂ hne => by
      simp only [encode]; split_ifs with ha hb
      · simp only [Option.getD_some]; refine Finset.disjoint_left.mpr fun x hx1 hx2 => hne (Subtype.ext ?_)
        have hEq : compOf (𝒞.erase γ₀) r₁.1 = compOf (𝒞.erase γ₀) r₂.1 := (hCompSymm _ hx1).symm.trans (hCompSymm _ hx2)
        rw [← ha.2, hEq, hb.2]
      all_goals simp
    have hWeight : ∀ 𝒞 ∈ connSets V Rel (K + 1) γ₀,
        W 𝒞 = w γ₀ * Real.exp (a * (sz γ₀ : ℝ)) * ∏ r : Nb, optVal r (encode 𝒞 r) := fun 𝒞 h𝒞 => by
      have hRec := hRecon 𝒞 h𝒞
      have hNotIn : γ₀ ∉ (Finset.univ : Finset Nb).biUnion (fun r => (encode 𝒞 r).getD ∅) := fun h => by
        rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; simp only [encode] at hr; split_ifs at hr with h'
        · simp only [Option.getD_some] at hr; exact (Finset.ne_of_mem_erase (Finset.mem_filter.mp hr).1) rfl
        · simp at hr
      have hPW : Set.PairwiseDisjoint ((Finset.univ : Finset Nb) : Set Nb) (fun r => (encode 𝒞 r).getD ∅) := fun r₁ _ r₂ _ hne => hDisjEnc 𝒞 h𝒞 r₁ r₂ hne
      have hProd : ∏ γ ∈ 𝒞, w γ = w γ₀ * ∏ r : Nb, ∏ γ ∈ (encode 𝒞 r).getD ∅, w γ := by conv_lhs => rw [hRec]; rw [Finset.prod_insert hNotIn, Finset.prod_biUnion hPW]
      have hSumSz : ∑ γ ∈ 𝒞, (sz γ : ℝ) = (sz γ₀ : ℝ) + ∑ r : Nb, ∑ γ ∈ (encode 𝒞 r).getD ∅, (sz γ : ℝ) := by conv_lhs => rw [hRec]; rw [Finset.sum_insert hNotIn, Finset.sum_biUnion hPW]
      have hOptEq : ∀ r : Nb, optVal r (encode 𝒞 r) = (∏ γ ∈ (encode 𝒞 r).getD ∅, w γ) * Real.exp (a * ∑ γ ∈ (encode 𝒞 r).getD ∅, (sz γ : ℝ)) := fun r => by cases encode 𝒞 r <;> simp [optVal, W]
      dsimp only [W]; rw [hProd, hSumSz, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
      simp_rw [hOptEq, Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum]; ring
    have hInOpt : ∀ 𝒞 ∈ connSets V Rel (K + 1) γ₀, ∀ r : Nb, encode 𝒞 r ∈ optFin r := fun 𝒞 h𝒞 r => by
      simp only [encode, optFin]; split_ifs with h
      · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨compOf (𝒞.erase γ₀) r.1, ?_, rfl⟩)
        rcases mem_connSets.mp h𝒞 with ⟨hSubV, hγ₀𝒞, hCard, _⟩; have hSubE : compOf (𝒞.erase γ₀) r.1 ⊆ 𝒞.erase γ₀ := Finset.filter_subset _ _
        refine mem_connSets.mpr ⟨hSubE.trans ((Finset.erase_subset _ _).trans hSubV),
          Finset.mem_filter.mpr ⟨h.1, .refl⟩, (Finset.card_le_card hSubE).trans (by have := Finset.card_erase_of_mem hγ₀𝒞; omega), fun x hx => ?_⟩
        have hPath : ∀ {y}, Relation.ReflTransGen (fun u v => u ∈ 𝒞.erase γ₀ ∧ v ∈ 𝒞.erase γ₀ ∧ Rel u v) r.1 y →
            Relation.ReflTransGen (fun u v => u ∈ compOf (𝒞.erase γ₀) r.1 ∧ v ∈ compOf (𝒞.erase γ₀) r.1 ∧ Rel u v) r.1 y := fun hp => by
          induction hp with | refl => exact .refl | @tail u v hru huv ih' => exact ih'.tail ⟨Finset.mem_filter.mpr ⟨huv.1, hru⟩, Finset.mem_filter.mpr ⟨huv.2.1, hru.tail huv⟩, huv.2.2⟩
        exact hPath (Finset.mem_filter.mp hx).2
      · exact Finset.mem_insert_self _ _
    have hInj : Set.InjOn encode (connSets V Rel (K + 1) γ₀) := fun 𝒞₁ h₁ 𝒞₂ h₂ hEq => by rw [hRecon 𝒞₁ h₁, hRecon 𝒞₂ h₂, hEq]
    have hSumLe : ∑ 𝒞 ∈ connSets V Rel (K + 1) γ₀, W 𝒞 ≤
        w γ₀ * Real.exp (a * (sz γ₀ : ℝ)) * ∏ r : Nb, (1 + ∑ C ∈ connSets V Rel K r.1, W C) := by
      rw [show ∑ 𝒞 ∈ connSets V Rel (K + 1) γ₀, W 𝒞 = w γ₀ * Real.exp (a * (sz γ₀ : ℝ)) * ∑ 𝒞 ∈ connSets V Rel (K + 1) γ₀, ∏ r : Nb, optVal r (encode 𝒞 r) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun 𝒞 h𝒞 => hWeight 𝒞 h𝒞]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw γ₀ hγ₀) (Real.exp_nonneg _))
      have hLePi : ∑ 𝒞 ∈ connSets V Rel (K + 1) γ₀, ∏ r : Nb, optVal r (encode 𝒞 r) ≤
          ∑ f ∈ Fintype.piFinset optFin, ∏ r : Nb, optVal r (f r) := by
        rw [← Finset.sum_image (f := fun f : Nb → Option (Finset α) => ∏ r : Nb, optVal r (f r)) hInj]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun f hf => by
          rcases Finset.mem_image.mp hf with ⟨𝒞, h𝒞, rfl⟩; exact Fintype.mem_piFinset.mpr fun r => hInOpt 𝒞 h𝒞 r)
          fun f hfPi _ => Finset.prod_nonneg fun r _ => ?_
        cases hf' : f r with
        | none => simp [optVal]
        | some C =>
          have hC : C ∈ connSets V Rel K r.1 := by
            have hmem := Fintype.mem_piFinset.mp hfPi r; rw [hf'] at hmem
            rcases Finset.mem_insert.mp hmem with h | h; (exact absurd h (by simp))
            rcases Finset.mem_image.mp h with ⟨C', hC', hEq⟩; cases hEq; exact hC'
          exact mul_nonneg (Finset.prod_nonneg fun γ hγ => hw γ ((mem_connSets.mp hC).1 hγ)) (Real.exp_nonneg _)
      have hOptSum : ∀ r : Nb, ∑ o ∈ optFin r, optVal r o = 1 + ∑ C ∈ connSets V Rel K r.1, W C := fun r => by
        simp only [optFin]; rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
      rw [(Finset.prod_univ_sum optFin optVal).symm] at hLePi; simpa only [hOptSum] using hLePi
    calc ∑ 𝒞 ∈ connSets V Rel (K + 1) γ₀, W 𝒞
        ≤ w γ₀ * Real.exp (a * (sz γ₀ : ℝ)) * ∏ r : Nb, (1 + ∑ C ∈ connSets V Rel K r.1, W C) := hSumLe
      _ ≤ w γ₀ * Real.exp (a * (sz γ₀ : ℝ)) * ∏ r : Nb, Real.exp (∑ C ∈ connSets V Rel K r.1, W C) :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun r _ => by
            have hnn : 0 ≤ ∑ C ∈ connSets V Rel K r.1, W C := Finset.sum_nonneg fun C hC =>
              mul_nonneg (Finset.prod_nonneg fun γ hγ => hw γ ((mem_connSets.mp hC).1 hγ)) (Real.exp_nonneg _)
            linarith) fun r _ => by linarith [Real.add_one_le_exp (∑ C ∈ connSets V Rel K r.1, W C)]) (mul_nonneg (hw γ₀ hγ₀) (Real.exp_nonneg _))
      _ = w γ₀ * Real.exp (a * (sz γ₀ : ℝ)) * Real.exp (∑ r : Nb, ∑ C ∈ connSets V Rel K r.1, W C) := by rw [Real.exp_sum]
      _ ≤ w γ₀ * Real.exp (a * (sz γ₀ : ℝ)) * Real.exp (∑ r ∈ Nb, w r * Real.exp ((a + 1) * (sz r : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            rw [← Finset.sum_coe_sort Nb (fun r => w r * Real.exp ((a + 1) * (sz r : ℝ)))]
            exact Finset.sum_le_sum fun r _ => ih r.1 (Finset.mem_filter.mp r.2).1)) (mul_nonneg (hw γ₀ hγ₀) (Real.exp_nonneg _))
      _ ≤ w γ₀ * Real.exp (a * (sz γ₀ : ℝ)) * Real.exp (sz γ₀ : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hDom γ₀ hγ₀)) (mul_nonneg (hw γ₀ hγ₀) (Real.exp_nonneg _))
      _ = w γ₀ * Real.exp ((a + 1) * (sz γ₀ : ℝ)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end TreeSumBound

/-! ### 3. Coupled Window & Super-Polymer Kotecký–Preiss Convergence -/

section SuperPolymerKP

def InCoupledHiggsWindow (N : ℕ) (β κ : ℝ) : Prop :=
  0 ≤ β ∧ 0 < κ ∧ 8484 * ((2 : ℝ) ^ 21 * Real.exp 2 * ((Real.exp (2 * β) - 1) / (fundEigenvalue N κ) ^ 4)) ≤ 1

theorem coupledHiggsWindow_nonempty {N : ℕ} (hN : 2 ≤ N) {κ : ℝ} (hκ : 0 < κ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ InCoupledHiggsWindow N β₀ κ := by
  have hlamP : 0 < fundEigenvalue N κ := (fundEigenvalue_bounds hN hκ).1
  set M : ℝ := 8484 * ((2 : ℝ) ^ 21 * Real.exp 2 / (fundEigenvalue N κ) ^ 4); have hM : 0 < M := by positivity
  have hlog : 0 < Real.log (1 + 1 / M) := Real.log_pos (by linarith [div_pos one_pos hM])
  refine ⟨(1 / 2) * Real.log (1 + 1 / M), by positivity, by positivity, hκ, ?_⟩
  have hexp : Real.exp (2 * ((1 / 2) * Real.log (1 + 1 / M))) - 1 = 1 / M := by
    rw [show 2 * ((1 / 2) * Real.log (1 + 1 / M)) = Real.log (1 + 1 / M) by ring, Real.exp_log (by linarith [div_pos one_pos hM])]; ring
  rw [hexp, show 8484 * ((2 : ℝ) ^ 21 * Real.exp 2 * (1 / M / (fundEigenvalue N κ) ^ 4)) = M * (1 / M) by simp only [M]; ring, mul_one_div_cancel hM.ne']

private lemma geom_Icc_sum_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, u ^ m ≤ u / (1 - u) := by
  by_cases hN : 1 ≤ N
  · have hRe : ∑ m ∈ Finset.Icc 1 N, u ^ m = u * ∑ k ∈ Finset.range N, u ^ k := by
      rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => k + 1) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
        (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - 1, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_succ'])).symm
    rw [hRe, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (SU2D4Coupled.geom_sum_range_le' hu0 hu1 N) hu0
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg hu0 (by linarith)

private lemma mem_SuperBox {L : Fin 4 → ℕ} {ls : List (Link4D L × Bool)} {S : Finset (Plaq4D' L)} :
    S ∈ SuperBox L ls ↔ S.Nonempty ∧ ∀ γ₁ ∈ components4D S, ∀ γ₂ ∈ components4D S,
      Relation.ReflTransGen (fun A B => A ∈ components4D S ∧ B ∈ components4D S ∧ crossRel ls A B) γ₁ γ₂ := by
  classical simp [SuperBox]

private def superContaining {L : Fin 4 → ℕ} (ls : List (Link4D L × Bool)) (r₀ : Finset (Plaq4D' L)) : Finset (Finset (Plaq4D' L)) := by
  classical exact (SuperBox L ls).filter fun S => r₀ ∈ components4D S

private lemma mem_superContaining {L : Fin 4 → ℕ} {ls : List (Link4D L × Bool)} {r₀ S : Finset (Plaq4D' L)} :
    S ∈ superContaining ls r₀ ↔ S ∈ SuperBox L ls ∧ r₀ ∈ components4D S := by
  classical simp [superContaining]

private lemma pinned_e2_and_incompat_dom (L : Fin 4 → ℕ) {ε u : ℝ} (hε0 : 0 ≤ ε)
    (huEq : u = (2 : ℝ) ^ 21 * Real.exp 2 * ε) (huHalf : u ≤ 1 / 2) :
    (∀ q₀ : Plaq4D' L, ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'), ε ^ γ'.card * Real.exp (2 * (γ'.card : ℝ)) ≤ 4 * u) ∧
    (∀ γ₁ ∈ PolymerBox4D L, ∑ r ∈ (PolymerBox4D L).filter (incompat4D γ₁), ε ^ r.card * Real.exp (2 * (r.card : ℝ)) ≤ 84 * u * (γ₁.card : ℝ)) := by
  have hu0 : 0 ≤ u := by rw [huEq]; positivity
  have huDiv : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; nlinarith
  set Np := Fintype.card (Plaq4D' L)
  have hPinned2 : ∀ q₀ : Plaq4D' L, ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'), ε ^ γ'.card * Real.exp (2 * (γ'.card : ℝ)) ≤ 4 * u := fun q₀ => by
    set P₀ := (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')
    have hSub : P₀ ⊆ (Finset.Icc 1 Np).biUnion (fun m => frontierClusters4D {q₀} m) := fun γ' hγ' => by
      rcases Finset.mem_filter.mp hγ' with ⟨hBox, hq₀⟩; rcases mem_PolymerBox4D.mp hBox with ⟨hNe, hConn⟩
      exact Finset.mem_biUnion.mpr ⟨γ'.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hNe, Finset.card_le_univ γ'⟩,
        mem_frontierClusters4D_iff.mpr ⟨rfl, fun q hq => ⟨q₀, hq₀, Finset.mem_singleton_self q₀, hConn q₀ hq₀ q hq⟩⟩⟩
    have hDisjM : Set.PairwiseDisjoint (Finset.Icc 1 Np : Set ℕ) (fun m => frontierClusters4D {q₀} m) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne ((mem_frontierClusters4D_iff.mp h1).1.symm.trans (mem_frontierClusters4D_iff.mp h2).1)
    have hTerm : ∀ m ∈ Finset.Icc 1 Np, ∑ γ' ∈ frontierClusters4D {q₀} m, ε ^ γ'.card * Real.exp (2 * (γ'.card : ℝ)) ≤ 2 * u ^ m := fun m _ => by
      calc ∑ γ' ∈ frontierClusters4D {q₀} m, ε ^ γ'.card * Real.exp (2 * (γ'.card : ℝ))
          = ((frontierClusters4D {q₀} m).card : ℝ) * (ε * Real.exp 2) ^ m := by
            rw [Finset.sum_congr rfl fun γ' hγ' => (show ε ^ γ'.card * Real.exp (2 * (γ'.card : ℝ)) = (ε * Real.exp 2) ^ m by
              rw [(mem_frontierClusters4D_iff.mp hγ').1, mul_pow, ← Real.exp_nat_mul]; ring_nf)]; simp
        _ ≤ (2 * ((2 : ℝ) ^ 20) ^ m) * (ε * Real.exp 2) ^ m := mul_le_mul_of_nonneg_right (by
              have hc := card_frontierClusters4D_le m ({q₀} : Finset (Plaq4D' L)); simp only [Finset.card_singleton, pow_one] at hc; exact_mod_cast hc) (by positivity)
        _ ≤ (2 * ((2 : ℝ) ^ 21) ^ m) * (ε * Real.exp 2) ^ m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) m) (by positivity)) (by positivity)
        _ = 2 * u ^ m := by rw [mul_assoc, ← mul_pow, huEq]; congr 2; ring
    calc ∑ γ' ∈ P₀, ε ^ γ'.card * Real.exp (2 * (γ'.card : ℝ))
        ≤ ∑ m ∈ Finset.Icc 1 Np, ∑ γ' ∈ frontierClusters4D {q₀} m, ε ^ γ'.card * Real.exp (2 * (γ'.card : ℝ)) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity).trans (by rw [Finset.sum_biUnion hDisjM])
      _ ≤ 2 * ∑ m ∈ Finset.Icc 1 Np, u ^ m := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hTerm
      _ ≤ 2 * (u / (1 - u)) := mul_le_mul_of_nonneg_left (geom_Icc_sum_le hu0 (by linarith) Np) (by norm_num)
      _ ≤ 4 * u := by linarith
  refine ⟨hPinned2, fun γ₁ hγ₁ => ?_⟩
  have hSub : (PolymerBox4D L).filter (incompat4D γ₁) ⊆ γ₁.biUnion fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ => (PolymerBox4D L).filter (fun r => q₀ ∈ r) := fun r hr => by
    rcases Finset.mem_filter.mp hr with ⟨hBox, hInc⟩
    have hPair : ∃ p ∈ γ₁, ∃ q₀ ∈ r, plaqSharesEdge4D p q₀ := hInc.elim
      (fun hEq => by subst hEq; obtain ⟨p, hp⟩ := (mem_PolymerBox4D.mp hγ₁).1; exact ⟨p, hp, p, hp, SU2D4Coupled.plaqSharesEdge4D_refl p⟩) id
    rcases hPair with ⟨p, hp, q₀, hq₀, hSh⟩
    refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨q₀, ?_, Finset.mem_filter.mpr ⟨hBox, hq₀⟩⟩⟩
    by_cases hEq : q₀ = p; (subst hEq; exact Finset.mem_insert_self _ _); exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSh⟩⟩)
  calc ∑ r ∈ (PolymerBox4D L).filter (incompat4D γ₁), ε ^ r.card * Real.exp (2 * (r.card : ℝ))
      ≤ ∑ p ∈ γ₁, ∑ q₀ ∈ insert p (plaqNeighbors4D p), ∑ r ∈ (PolymerBox4D L).filter (fun r => q₀ ∈ r), ε ^ r.card * Real.exp (2 * (r.card : ℝ)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity).trans
          ((SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity).trans (Finset.sum_le_sum fun p _ => SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity))
    _ ≤ ∑ _p ∈ γ₁, (84 * u) := Finset.sum_le_sum fun p _ => (Finset.sum_le_sum fun q₀ _ => hPinned2 q₀).trans (by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hc : ((insert p (plaqNeighbors4D p)).card : ℝ) ≤ 21 := by exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_plaqNeighbors4D_le_twenty p))
          nlinarith)
    _ = 84 * u * (γ₁.card : ℝ) := by simp [mul_comm]

private lemma crossDom_rectLoop (L : Fin 4 → ℕ) {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) {ε u : ℝ} (hε0 : 0 ≤ ε)
    (huEq : u = (2 : ℝ) ^ 21 * Real.exp 2 * ε) (huHalf : u ≤ 1 / 2) :
    ∀ γ₁ ∈ PolymerBox4D L,
      ∑ r ∈ (PolymerBox4D L).filter (crossRel (rectLoopList4D hR hT y₀ z₀) γ₁), ε ^ r.card * Real.exp (2 * (r.card : ℝ)) ≤
        8400 * u * (γ₁.card : ℝ) := by
  have hu0 : 0 ≤ u := by rw [huEq]; positivity
  have huDiv : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; nlinarith
  set ls := rectLoopList4D hR hT y₀ z₀; set Np := Fintype.card (Plaq4D' L)
  intro γ₁ hγ₁; by_cases hT1 : (touchedIdx ls (plaqSetEdges γ₁)).Nonempty
  · set a₀ := (touchedIdx ls (plaqSetEdges γ₁)).min' hT1
    have ha₀Mem := Finset.min'_mem _ hT1; have ha₀Lt : a₀ < ls.length := (Finset.mem_filter.mp ha₀Mem).2.1
    have ha₀E : (ls[a₀]'ha₀Lt).1 ∈ plaqSetEdges γ₁ := (Finset.mem_filter.mp ha₀Mem).2.2
    set p₀ := rectLoopCoord03 R T a₀
    have hp₀Eq : (((ls[a₀]'ha₀Lt).1.2.1 0).1, ((ls[a₀]'ha₀Lt).1.2.1 3).1) = p₀ := rectLoopList4D_getElem_coord03 hR hT y₀ z₀ a₀ ha₀Lt
    set Slice : ℕ → Finset (Finset (Plaq4D' L)) := fun m₂ => ((PolymerBox4D L).filter (crossRel ls γ₁)).filter fun r => r.card = m₂
    have hSubSlice : (PolymerBox4D L).filter (crossRel ls γ₁) ⊆ (Finset.Icc 1 Np).biUnion Slice := fun r hr =>
      Finset.mem_biUnion.mpr ⟨r.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (mem_PolymerBox4D.mp (Finset.mem_filter.mp hr).1).1, Finset.card_le_univ r⟩, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
    have hDisjS : Set.PairwiseDisjoint (Finset.Icc 1 Np : Set ℕ) Slice :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hCardSlice : ∀ m₂ ∈ Finset.Icc 1 Np, ((Slice m₂).card : ℝ) ≤ 4200 * (γ₁.card : ℝ) * ((2 : ℝ) ^ 21) ^ m₂ := fun m₂ hm₂ => by
      have hm₁ : 1 ≤ γ₁.card := Finset.card_pos.mpr (mem_PolymerBox4D.mp hγ₁).1; have hm₂Pos : 1 ≤ m₂ := (Finset.mem_Icc.mp hm₂).1
      set D := 4 * γ₁.card + 2 * m₂ + 6; set Ball := (Finset.range (2 * (R + T))).filter fun c => d1_03 p₀ (rectLoopCoord03 R T c) ≤ D
      have hCover : Slice m₂ ⊆ Ball.attach.biUnion fun c =>
          ((Finset.univ : Finset (Plaq4D' L)).filter fun q => (ls[c.1]'(by rw [rectLoopList4D_length]; exact Finset.mem_range.mp (Finset.mem_filter.mp c.2).1)).1 ∈ plaq4DEdges q).biUnion
            fun q₀ => frontierClusters4D {q₀} m₂ := fun r hr => by
        rcases Finset.mem_filter.mp hr with ⟨hrF, hrm₂⟩; rcases Finset.mem_filter.mp hrF with ⟨hrBox, ⟨a, ha, b, hb, c, hc, d, hd, hord⟩⟩
        have haLt := (Finset.mem_filter.mp ha).2.1; have hbLt := (Finset.mem_filter.mp hb).2.1
        have hcLt := (Finset.mem_filter.mp hc).2.1; have hdLt := (Finset.mem_filter.mp hd).2.1
        have hLen := rectLoopList4D_length hR hT y₀ z₀
        have hd1ab : d1_03 (rectLoopCoord03 R T a) (rectLoopCoord03 R T b) ≤ 2 * γ₁.card := by
          rw [← rectLoopList4D_getElem_coord03 hR hT y₀ z₀ a haLt, ← rectLoopList4D_getElem_coord03 hR hT y₀ z₀ b hbLt]
          exact d1_03_le_of_mem_plaqSetEdges hγ₁ (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hb).2.2
        have hd1cd : d1_03 (rectLoopCoord03 R T c) (rectLoopCoord03 R T d) ≤ 2 * m₂ := by
          rw [← rectLoopList4D_getElem_coord03 hR hT y₀ z₀ c hcLt, ← rectLoopList4D_getElem_coord03 hR hT y₀ z₀ d hdLt, ← hrm₂]
          exact d1_03_le_of_mem_plaqSetEdges hrBox (Finset.mem_filter.mp hc).2.2 (Finset.mem_filter.mp hd).2.2
        have hd1a0a : d1_03 p₀ (rectLoopCoord03 R T a) ≤ 2 * γ₁.card := by
          rw [← hp₀Eq, ← rectLoopList4D_getElem_coord03 hR hT y₀ z₀ a haLt]; exact d1_03_le_of_mem_plaqSetEdges hγ₁ ha₀E (Finset.mem_filter.mp ha).2.2
        have hd1ac : d1_03 (rectLoopCoord03 R T a) (rectLoopCoord03 R T c) ≤ 2 * γ₁.card + 2 * m₂ + 6 := by
          rcases hord with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact (rectLoopCoord03_crossing_d1_le h1 h2 h3 (hLen ▸ hdLt)).trans (by omega)
          · rw [d1_03_symm]; exact (rectLoopCoord03_crossing_d1_le h1 h2 h3 (hLen ▸ hbLt)).trans (by omega)
        have hcBall : c ∈ Ball := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hLen ▸ hcLt),
          (d1_03_triangle p₀ (rectLoopCoord03 R T a) (rectLoopCoord03 R T c)).trans (by omega)⟩
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hc).2.2 with ⟨q₀, hq₀r, hcq₀⟩
        refine Finset.mem_biUnion.mpr ⟨⟨c, hcBall⟩, Finset.mem_attach _ _, Finset.mem_biUnion.mpr ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcq₀⟩,
          mem_frontierClusters4D_iff.mpr ⟨hrm₂, fun q hq => ⟨q₀, hq₀r, Finset.mem_singleton_self q₀, (mem_PolymerBox4D.mp hrBox).2 q₀ hq₀r q hq⟩⟩⟩⟩
      have hCardNat : (Slice m₂).card ≤ 4200 * γ₁.card * (2 ^ 21) ^ m₂ := by
        have hStep1 : (Slice m₂).card ≤ Ball.card * (21 * (2 * (2 ^ 20) ^ m₂)) :=
          (Finset.card_le_card hCover).trans <| Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun c _ =>
            Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun q₀ _ => by
              have hc := card_frontierClusters4D_le m₂ ({q₀} : Finset (Plaq4D' L)); simpa using hc).trans (by
                simp only [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_plaqsContainingEdge4D_le _)))).trans (by simp)
        have hBallLe : Ball.card ≤ 100 * γ₁.card * m₂ := (card_rectLoop_ball_le R T p₀ D).trans (by dsimp only [D]; nlinarith)
        calc (Slice m₂).card ≤ (100 * γ₁.card * m₂) * (21 * (2 * (2 ^ 20) ^ m₂)) := hStep1.trans (Nat.mul_le_mul_right _ hBallLe)
          _ = 4200 * γ₁.card * (m₂ * (2 ^ 20) ^ m₂) := by ring
          _ ≤ 4200 * γ₁.card * (2 ^ m₂ * (2 ^ 20) ^ m₂) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
          _ = 4200 * γ₁.card * (2 ^ 21) ^ m₂ := by rw [← mul_pow]; norm_num
      exact_mod_cast hCardNat
    calc ∑ r ∈ (PolymerBox4D L).filter (crossRel ls γ₁), ε ^ r.card * Real.exp (2 * (r.card : ℝ))
        ≤ ∑ m₂ ∈ Finset.Icc 1 Np, ∑ r ∈ Slice m₂, ε ^ r.card * Real.exp (2 * (r.card : ℝ)) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hSubSlice fun _ _ _ => by positivity).trans (by rw [Finset.sum_biUnion hDisjS])
      _ ≤ 4200 * (γ₁.card : ℝ) * ∑ m₂ ∈ Finset.Icc 1 Np, u ^ m₂ := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m₂ hm₂ => ?_
          rw [Finset.sum_congr rfl fun r hr => (show ε ^ r.card * Real.exp (2 * (r.card : ℝ)) = (ε * Real.exp 2) ^ m₂ by
            rw [(Finset.mem_filter.mp hr).2, mul_pow, ← Real.exp_nat_mul]; ring_nf)]
          simp only [Finset.sum_const, nsmul_eq_mul]
          calc ((Slice m₂).card : ℝ) * (ε * Real.exp 2) ^ m₂ ≤ (4200 * (γ₁.card : ℝ) * ((2 : ℝ) ^ 21) ^ m₂) * (ε * Real.exp 2) ^ m₂ :=
                mul_le_mul_of_nonneg_right (hCardSlice m₂ hm₂) (by positivity)
            _ = 4200 * (γ₁.card : ℝ) * u ^ m₂ := by rw [mul_assoc, ← mul_pow, huEq]; congr 2; ring
      _ ≤ 4200 * (γ₁.card : ℝ) * (u / (1 - u)) := mul_le_mul_of_nonneg_left (geom_Icc_sum_le hu0 (by linarith) Np) (by positivity)
      _ ≤ 8400 * u * (γ₁.card : ℝ) := by nlinarith
  · have hEmp : (PolymerBox4D L).filter (crossRel ls γ₁) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr =>
      not_crosses_empty_right _ (crosses_symm (by simpa [crossRel, Finset.not_nonempty_iff_eq_empty.mp hT1] using (Finset.mem_filter.mp hr).2))
    rw [hEmp, Finset.sum_empty]; positivity

private lemma card_components4D_sum {L : Fin 4 → ℕ} (S : Finset (Plaq4D' L)) :
    S.card = ∑ γ ∈ components4D S, γ.card := by
  have hDisj : Set.PairwiseDisjoint (components4D S : Set (Finset (Plaq4D' L))) id := fun γ₁ h₁ γ₂ h₂ hne =>
    Finset.disjoint_left.mpr fun p hp1 hp2 => (Finset.mem_filter.mp (components4D_mem_valid S)).2 γ₁ h₁ γ₂ h₂ hne (Or.inr ⟨p, hp1, p, hp2, SU2D4Coupled.plaqSharesEdge4D_refl p⟩)
  conv_lhs => rw [← biUnion_components4D S]
  simpa only [id_eq] using Finset.card_biUnion hDisj

private lemma superTree_le {N : ℕ} (hN : 2 ≤ N) (L : Fin 4 → ℕ) (ls : List (Link4D L × Bool))
    (hnd : (ls.map Prod.fst).Nodup) {β κ u : ℝ} (hβ : 0 ≤ β) (hκ : 0 < κ) (hSmall : 8484 * u ≤ 1)
    (hCrossDom : ∀ γ₁ ∈ PolymerBox4D L, ∑ r ∈ (PolymerBox4D L).filter (crossRel ls γ₁),
      ((Real.exp (2 * β) - 1) / (fundEigenvalue N κ) ^ 4) ^ r.card * Real.exp (2 * (r.card : ℝ)) ≤ 8400 * u * (γ₁.card : ℝ)) :
    ∀ r₀ ∈ PolymerBox4D L, ∑ S ∈ superContaining ls r₀, |superActivity N β κ ls S| * Real.exp (S.card : ℝ) ≤
      ((Real.exp (2 * β) - 1) / (fundEigenvalue N κ) ^ 4) ^ r₀.card * Real.exp (2 * (r₀.card : ℝ)) := by
  have hlamP : 0 < fundEigenvalue N κ := (fundEigenvalue_bounds hN hκ).1
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  set ε : ℝ := (Real.exp (2 * β) - 1) / (fundEigenvalue N κ) ^ 4
  have hε0 : 0 ≤ ε := div_nonneg he2β (pow_nonneg hlamP.le 4)
  intro r₀ hr₀
  have hMap : ∀ S ∈ superContaining ls r₀,
      components4D S ∈ connSets (PolymerBox4D L) (crossRel ls) (PolymerBox4D L).card r₀ := fun S hS => by
    rcases mem_superContaining.mp hS with ⟨hSB, hr₀S⟩; have hSubP := Finset.mem_powerset.mp (Finset.mem_filter.mp (components4D_mem_valid S)).1
    exact mem_connSets.mpr ⟨hSubP, hr₀S, Finset.card_le_card hSubP, fun γ hγ => (mem_SuperBox.mp hSB).2 r₀ hr₀S γ hγ⟩
  have hInj : Set.InjOn (components4D (L := L)) (superContaining ls r₀) := fun S₁ _ S₂ _ hEq => by
    rw [← biUnion_components4D S₁, ← biUnion_components4D S₂, hEq]
  calc ∑ S ∈ superContaining ls r₀, |superActivity N β κ ls S| * Real.exp (S.card : ℝ)
      ≤ ∑ S ∈ superContaining ls r₀, (∏ γ ∈ components4D S, ε ^ γ.card) * Real.exp (1 * ∑ γ ∈ components4D S, (γ.card : ℝ)) :=
        Finset.sum_le_sum fun S _ => by
          rw [one_mul, ← Nat.cast_sum, ← card_components4D_sum S, Finset.prod_pow_eq_pow_sum, ← card_components4D_sum S]
          exact mul_le_mul_of_nonneg_right (abs_superActivity_le hN hβ hκ ls hnd S) (Real.exp_nonneg _)
    _ ≤ ∑ 𝒞 ∈ connSets (PolymerBox4D L) (crossRel ls) (PolymerBox4D L).card r₀, (∏ γ ∈ 𝒞, ε ^ γ.card) * Real.exp (1 * ∑ γ ∈ 𝒞, (γ.card : ℝ)) := by
        classical
        rw [← Finset.sum_image (f := fun 𝒞 => (∏ γ ∈ 𝒞, ε ^ γ.card) * Real.exp (1 * ∑ γ ∈ 𝒞, (γ.card : ℝ))) hInj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun 𝒞 h𝒞 => by rcases Finset.mem_image.mp h𝒞 with ⟨S, hS, rfl⟩; exact hMap S hS)
          fun _ _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Real.exp_nonneg _)
    _ ≤ ε ^ r₀.card * Real.exp ((1 + 1) * (r₀.card : ℝ)) :=
        sum_connSet_le (PolymerBox4D L) (crossRel ls) (fun _ _ => crossRel_symm) Finset.card (fun γ => ε ^ γ.card)
          (fun _ _ => by positivity) 1 (fun γ₁ hγ₁ => by
            rw [show ((1 : ℝ) + 1) = 2 by norm_num]
            exact (hCrossDom γ₁ hγ₁).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) γ₁.card])) _ r₀ hr₀
    _ = ε ^ r₀.card * Real.exp (2 * (r₀.card : ℝ)) := by norm_num

private lemma superIncompat_exists_comp {L : Fin 4 → ℕ} {ls : List (Link4D L × Bool)}
    {S₀ S : Finset (Plaq4D' L)} (hS₀ : S₀ ∈ SuperBox L ls) (hS : S ∈ SuperBox L ls) (hInc : superIncompat ls S₀ S) :
    ∃ γ₁ ∈ components4D S₀, ∃ r₀ ∈ components4D S, incompat4D γ₁ r₀ ∨ crossRel ls γ₁ r₀ := by
  by_cases hEdge : ∃ γ₁ ∈ components4D S₀, ∃ r₀ ∈ components4D S, incompat4D γ₁ r₀
  · rcases hEdge with ⟨γ₁, h₁, r₀, h₂, h⟩; exact ⟨γ₁, h₁, r₀, h₂, Or.inl h⟩
  · push Not at hEdge
    rcases hInc with hI | hCr
    · rcases hI with rfl | ⟨p, hp, q, hq, hSh⟩
      · obtain ⟨p, hp⟩ := (mem_SuperBox.mp hS₀).1; rw [← biUnion_components4D S₀] at hp
        rcases Finset.mem_biUnion.mp hp with ⟨γ₁, hγ₁, _⟩; exact absurd (incompat4D_refl γ₁) (hEdge γ₁ hγ₁ γ₁ hγ₁)
      · rw [← biUnion_components4D S₀] at hp; rw [← biUnion_components4D S] at hq
        rcases Finset.mem_biUnion.mp hp with ⟨γ₁, h₁, hp₁⟩; rcases Finset.mem_biUnion.mp hq with ⟨r₀, h₂, hq₂⟩
        exact absurd (Or.inr ⟨p, hp₁, q, hq₂, hSh⟩) (hEdge γ₁ h₁ r₀ h₂)
    · have hDisjT : ∀ A ∈ components4D S₀, ∀ B ∈ components4D S, Disjoint (touchedIdx ls (plaqSetEdges A)) (touchedIdx ls (plaqSetEdges B)) :=
        fun A hA B hB => Finset.disjoint_left.mpr fun r hr1 hr2 => by
          rcases (Finset.mem_filter.mp hr1).2 with ⟨_, he1⟩; rcases (Finset.mem_filter.mp hr2).2 with ⟨_, he2⟩
          rcases Finset.mem_biUnion.mp he1 with ⟨p, hp, hep⟩; rcases Finset.mem_biUnion.mp he2 with ⟨q, hq, heq⟩
          exact hEdge A hA B hB (Or.inr ⟨p, hp, q, hq, ⟨_, hep, heq⟩⟩)
      rw [crossRel, show S₀ = (components4D S₀).biUnion id from (biUnion_components4D S₀).symm,
        show S = (components4D S).biUnion id from (biUnion_components4D S).symm,
        plaqSetEdges_biUnion, plaqSetEdges_biUnion, touchedIdx_biUnion, touchedIdx_biUnion] at hCr
      rw [crosses_biUnion_iff _ _ (mem_SuperBox.mp hS₀).2 _ (fun A hA => Finset.disjoint_right.mpr fun r hr hA' => by
        rcases Finset.mem_biUnion.mp hr with ⟨B, hB, hrB⟩; exact Finset.disjoint_left.mp (hDisjT A hA B hB) hA' hrB)] at hCr
      rcases hCr with ⟨γ₁, hγ₁, hCr1⟩; have hCr1' := crosses_symm hCr1
      rw [crosses_biUnion_iff _ _ (mem_SuperBox.mp hS).2 _ (fun B hB => (hDisjT γ₁ hγ₁ B hB).symm)] at hCr1'
      rcases hCr1' with ⟨r₀, hr₀, hCr2⟩; exact ⟨γ₁, hγ₁, r₀, hr₀, Or.inr (crosses_symm hCr2)⟩

private lemma superBox_kp_of_tree {N : ℕ} (L : Fin 4 → ℕ) (ls : List (Link4D L × Bool))
    {β κ ε u : ℝ} (hε0 : 0 ≤ ε) (hSmall : 8484 * u ≤ 1)
    (hIncDom : ∀ γ₁ ∈ PolymerBox4D L, ∑ r ∈ (PolymerBox4D L).filter (incompat4D γ₁),
      ε ^ r.card * Real.exp (2 * (r.card : ℝ)) ≤ 84 * u * (γ₁.card : ℝ))
    (hCrossDom : ∀ γ₁ ∈ PolymerBox4D L, ∑ r ∈ (PolymerBox4D L).filter (crossRel ls γ₁),
      ε ^ r.card * Real.exp (2 * (r.card : ℝ)) ≤ 8400 * u * (γ₁.card : ℝ))
    (hTree : ∀ r₀ ∈ PolymerBox4D L, ∑ S ∈ superContaining ls r₀, |superActivity N β κ ls S| * Real.exp (S.card : ℝ) ≤
      ε ^ r₀.card * Real.exp (2 * (r₀.card : ℝ))) :
    KoteckyPreissCond (superIncompat ls) (fun S => (superActivity N β κ ls S : ℂ)) (fun S => (S.card : ℝ)) (SuperBox L ls) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun S₀ hS₀ => ?_⟩
  have hSubNb : closedNbhd (superIncompat ls) (SuperBox L ls) S₀ ⊆
      (components4D S₀).biUnion fun γ₁ => ((PolymerBox4D L).filter fun r₀ => incompat4D γ₁ r₀ ∨ crossRel ls γ₁ r₀).biUnion fun r₀ =>
        superContaining ls r₀ := fun S hS => by
    rcases Finset.mem_filter.mp hS with ⟨hSB, hInc⟩
    rcases superIncompat_exists_comp hS₀ hSB hInc with ⟨γ₁, hγ₁, r₀, hr₀, h⟩
    exact Finset.mem_biUnion.mpr ⟨γ₁, hγ₁, Finset.mem_biUnion.mpr ⟨r₀,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp (components4D_mem_valid S)).1 hr₀, h⟩, mem_superContaining.mpr ⟨hSB, hr₀⟩⟩⟩
  simp_rw [Complex.norm_real, Real.norm_eq_abs]
  calc ∑ S ∈ closedNbhd (superIncompat ls) (SuperBox L ls) S₀, |superActivity N β κ ls S| * Real.exp (S.card : ℝ)
      ≤ ∑ γ₁ ∈ components4D S₀, ∑ r₀ ∈ (PolymerBox4D L).filter (fun r₀ => incompat4D γ₁ r₀ ∨ crossRel ls γ₁ r₀),
          ∑ S ∈ superContaining ls r₀, |superActivity N β κ ls S| * Real.exp (S.card : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hSubNb fun _ _ _ => by positivity).trans
          ((SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity).trans (Finset.sum_le_sum fun γ₁ _ => SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity))
    _ ≤ ∑ γ₁ ∈ components4D S₀, ∑ r₀ ∈ (PolymerBox4D L).filter (fun r₀ => incompat4D γ₁ r₀ ∨ crossRel ls γ₁ r₀), ε ^ r₀.card * Real.exp (2 * (r₀.card : ℝ)) :=
        Finset.sum_le_sum fun γ₁ _ => Finset.sum_le_sum fun r₀ hr₀ => hTree r₀ (Finset.mem_filter.mp hr₀).1
    _ ≤ ∑ γ₁ ∈ components4D S₀, (γ₁.card : ℝ) := Finset.sum_le_sum fun γ₁ hγ₁ => by
        have hγ₁Box := Finset.mem_powerset.mp (Finset.mem_filter.mp (components4D_mem_valid S₀)).1 hγ₁
        have hU : (PolymerBox4D L).filter (fun r₀ => incompat4D γ₁ r₀ ∨ crossRel ls γ₁ r₀) ⊆
            (PolymerBox4D L).filter (incompat4D γ₁) ∪ (PolymerBox4D L).filter (crossRel ls γ₁) := fun r hr => by
          rcases Finset.mem_filter.mp hr with ⟨hB, h1 | h2⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB, h2⟩)
        have hUI := Finset.sum_union_inter (s₁ := (PolymerBox4D L).filter (incompat4D γ₁)) (s₂ := (PolymerBox4D L).filter (crossRel ls γ₁))
          (f := fun r₀ => ε ^ r₀.card * Real.exp (2 * (r₀.card : ℝ)))
        have hnn : 0 ≤ ∑ r₀ ∈ (PolymerBox4D L).filter (incompat4D γ₁) ∩ (PolymerBox4D L).filter (crossRel ls γ₁), ε ^ r₀.card * Real.exp (2 * (r₀.card : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
        have h1 := hIncDom γ₁ hγ₁Box; have h2 := hCrossDom γ₁ hγ₁Box
        exact (Finset.sum_le_sum_of_subset_of_nonneg hU fun _ _ _ => by positivity).trans (by nlinarith)
    _ = (S₀.card : ℝ) := by rw [← Nat.cast_sum, ← card_components4D_sum S₀]

/-- **Volume-Uniform Super-Polymer Kotecký–Preiss Convergence & Touching-Cluster Weight Bounds.** -/
theorem koteckyPreissCond_superBox_and_touch_bounds {N : ℕ} (hN : 2 ≤ N) (L : Fin 4 → ℕ)
    {R T : ℕ} (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1))
    {β κ : ℝ} (hWin : InCoupledHiggsWindow N β κ) :
    let ls := rectLoopList4D hR hT y₀ z₀
    let SuperTouchB := (SuperBox L ls).filter fun S => (touchedIdx ls (plaqSetEdges S)).Nonempty
    let TouchB := (PolymerBox4D L).filter fun γ => (touchedIdx ls (plaqSetEdges γ)).Nonempty
    KoteckyPreissCond (superIncompat ls) (fun S => (superActivity N β κ ls S : ℂ)) (fun S => (S.card : ℝ)) (SuperBox L ls) ∧
    KoteckyPreissCond (@incompat4D L) (fun γ => (polymerActivity4D_prod N (tiltedLinkMeasure N κ) β γ : ℂ)) (fun γ => (γ.card : ℝ)) (PolymerBox4D L) ∧
    (∑ S ∈ SuperTouchB, |superActivity N β κ ls S| * Real.exp (S.card : ℝ)) ≤ (1 / 4) * (2 * (R + T) : ℝ) ∧
    (∑ γ ∈ TouchB, |polymerActivity4D_prod N (tiltedLinkMeasure N κ) β γ| * Real.exp (γ.card : ℝ)) ≤ (1 / 4) * (2 * (R + T) : ℝ) := by
  intro ls SuperTouchB TouchB; rcases hWin with ⟨hβ, hκ, hSmall⟩
  have hbd := fundEigenvalue_bounds hN hκ; have hlamP : 0 < fundEigenvalue N κ := hbd.1
  have hlamLe : fundEigenvalue N κ ≤ 1 := (lt_of_le_of_lt hbd.2.1 hbd.2.2).le
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  set ε : ℝ := (Real.exp (2 * β) - 1) / (fundEigenvalue N κ) ^ 4; have hε0 : 0 ≤ ε := div_nonneg he2β (pow_nonneg hlamP.le 4)
  set u : ℝ := (2 : ℝ) ^ 21 * Real.exp 2 * ε; have hu0 : 0 ≤ u := mul_nonneg (by positivity) hε0
  obtain ⟨hPinned2, hIncDom⟩ := pinned_e2_and_incompat_dom L hε0 rfl (by linarith)
  have hCrossDom := crossDom_rectLoop L hR hT y₀ z₀ hε0 rfl (by linarith)
  have hTree := superTree_le hN L ls (rectLoopList4D_links_nodup hR1 hT1 hR hT y₀ z₀) hβ hκ hSmall hCrossDom
  have hKP_super := superBox_kp_of_tree L ls hε0 hSmall hIncDom hCrossDom hTree
  have hKP_den : KoteckyPreissCond (@incompat4D L) (fun γ => (polymerActivity4D_prod N (tiltedLinkMeasure N κ) β γ : ℂ)) (fun γ => (γ.card : ℝ)) (PolymerBox4D L) := by
    have hDenSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ≤ 1 := by
      have hεGe : Real.exp (2 * β) - 1 ≤ ε := le_div_iff₀ (pow_pos hlamP 4) |>.mpr (mul_le_of_le_one_right he2β (pow_le_one₀ hlamP.le hlamLe))
      have hProd : (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1) ≤ u :=
        mul_le_mul (mul_le_mul (by norm_num : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 21) (Real.exp_le_exp.mpr (by norm_num)) (Real.exp_nonneg 1) (by positivity)) hεGe he2β (by positivity)
      linarith
    exact koteckyPreissCond_suN_4d_prod (tiltedLinkMeasure N κ) L hβ hDenSmall
  set Rng := (Finset.range (2 * (R + T))).attach; have hLen : ls.length = 2 * (R + T) := rectLoopList4D_length hR hT y₀ z₀
  have hEdgeSum : ∑ c ∈ Rng, ∑ q₀ ∈ (Finset.univ : Finset (Plaq4D' L)).filter (fun q => (ls[c.1]'(by rw [hLen]; exact Finset.mem_range.mp c.2)).1 ∈ plaq4DEdges q),
      ∑ r₀ ∈ (PolymerBox4D L).filter (fun r => q₀ ∈ r), ε ^ r₀.card * Real.exp (2 * (r₀.card : ℝ)) ≤ (1 / 4) * (2 * (R + T) : ℝ) := by
    calc _ ≤ ∑ _c ∈ Rng, (84 * u) := Finset.sum_le_sum fun c _ => (Finset.sum_le_sum fun q₀ _ => hPinned2 q₀).trans (by
            simp only [Finset.sum_const, nsmul_eq_mul]
            have hc : (((Finset.univ : Finset (Plaq4D' L)).filter fun q => (ls[c.1]'(by rw [hLen]; exact Finset.mem_range.mp c.2)).1 ∈ plaq4DEdges q).card : ℝ) ≤ 21 := by
              exact_mod_cast card_plaqsContainingEdge4D_le (ls[c.1]'(by rw [hLen]; exact Finset.mem_range.mp c.2)).1
            have huEq : u = (2 : ℝ) ^ 21 * Real.exp 2 * ε := rfl; nlinarith)
      _ = (84 * u) * (2 * (R + T) : ℝ) := by simp [Rng, mul_comm]
      _ ≤ (1 / 4) * (2 * (R + T) : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨hKP_super, hKP_den, ?_, ?_⟩
  · have hSubST : SuperTouchB ⊆ Rng.biUnion fun c =>
        ((Finset.univ : Finset (Plaq4D' L)).filter fun q => (ls[c.1]'(by rw [hLen]; exact Finset.mem_range.mp c.2)).1 ∈ plaq4DEdges q).biUnion fun q₀ =>
          ((PolymerBox4D L).filter fun r => q₀ ∈ r).biUnion fun r₀ => superContaining ls r₀ := fun S hS => by
      rcases Finset.mem_filter.mp hS with ⟨hSB, ⟨r, hr⟩⟩; rcases Finset.mem_filter.mp hr with ⟨hRg, _, he⟩
      rcases Finset.mem_biUnion.mp he with ⟨q₀, hq₀S, hre⟩; rw [← biUnion_components4D S] at hq₀S
      rcases Finset.mem_biUnion.mp hq₀S with ⟨r₀, hr₀S, hq₀r₀⟩
      exact Finset.mem_biUnion.mpr ⟨⟨r, by rwa [← hLen]⟩, Finset.mem_attach _ _, Finset.mem_biUnion.mpr ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre⟩,
        Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp (components4D_mem_valid S)).1 hr₀S, hq₀r₀⟩, mem_superContaining.mpr ⟨hSB, hr₀S⟩⟩⟩⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSubST fun _ _ _ => by positivity).trans
      (((SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity).trans (Finset.sum_le_sum fun c _ => (SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity).trans
        (Finset.sum_le_sum fun q₀ _ => (SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity).trans (Finset.sum_le_sum fun r₀ hr₀ => hTree r₀ (Finset.mem_filter.mp hr₀).1)))).trans hEdgeSum)
  · have hSubT : TouchB ⊆ Rng.biUnion fun c =>
        ((Finset.univ : Finset (Plaq4D' L)).filter fun q => (ls[c.1]'(by rw [hLen]; exact Finset.mem_range.mp c.2)).1 ∈ plaq4DEdges q).biUnion fun q₀ =>
          (PolymerBox4D L).filter fun r => q₀ ∈ r := fun γ hγ => by
      rcases Finset.mem_filter.mp hγ with ⟨hBox, ⟨r, hr⟩⟩; rcases Finset.mem_filter.mp hr with ⟨hRg, _, he⟩
      rcases Finset.mem_biUnion.mp he with ⟨q₀, hq₀γ, hre⟩
      exact Finset.mem_biUnion.mpr ⟨⟨r, by rwa [← hLen]⟩, Finset.mem_attach _ _, Finset.mem_biUnion.mpr ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre⟩, Finset.mem_filter.mpr ⟨hBox, hq₀γ⟩⟩⟩
    have hTermLe : ∀ γ : Finset (Plaq4D' L), |polymerActivity4D_prod N (tiltedLinkMeasure N κ) β γ| * Real.exp (γ.card : ℝ) ≤ ε ^ γ.card * Real.exp (2 * (γ.card : ℝ)) := fun γ =>
      mul_le_mul ((abs_polymerActivity4D_prod_le hβ γ).trans (pow_le_pow_left₀ he2β (le_div_iff₀ (pow_pos hlamP 4) |>.mpr (mul_le_of_le_one_right he2β (pow_le_one₀ hlamP.le hlamLe))) _))
        (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])) (Real.exp_nonneg _) (by positivity)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSubT fun _ _ _ => by positivity).trans
      (((SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity).trans (Finset.sum_le_sum fun c _ => (SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => by positivity).trans
        (Finset.sum_le_sum fun q₀ _ => Finset.sum_le_sum fun r _ => hTermLe r))).trans hEdgeSum)

end SuperPolymerKP
end
end EverythingIsALie.LatticeGauge.FradkinShenkerSUN
