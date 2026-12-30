/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.LinkGeometryZ4
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 4D `ℤ⁴` Link-Cluster Free-Energy Density Engine (Complex & Real)

Builds on `LinkGeometryZ4.lean` to provide:
1. **Shifted Box Links & Boundary Distance (`shiftedBoxLinks`, `linkBoxPolymers`,
   `linkClusterDistToBoxBdry`):** Triangle inequality `linkClusterDistToBoxBdry_tri` and origin
   lower bound `linkOrigin_dist_add_card_ge`.
2. **Complex Centered Increments (`centeredLinkIncC`, `norm_centeredLinkIncC_sub_le`):**
   Uniform exponential Cauchy bound `≤ 3 * exp (-d)` for complex link-cluster activities obeying
   `KoteckyPreissDecayCond` and origin-anchor sum `≤ 1 / 4`.
3. **Real Infinite-Volume Free-Energy Density Limit (`tendsto_log_linkPolymerZR_div_volume`):**
   Proves `Real.log (polymerZR incompatLink zR (linkBoxPolymers 0 (LSeq k))) / (∏ ρ, LSeq k ρ) → linkFreeEnergyDensity zR`
   for EVERY translation-invariant real activity `zR` and EVERY growing 4D box sequence `LSeq`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter Complex

namespace SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy.PlaqPolymerSystem4D

noncomputable section

/-! ### 1. Shifted Box Links & Boundary Distance -/

def linkLoZ4 (e : LinkZ4) (ρ : Fin 4) : ℤ := e.2 ρ
def linkHiZ4 (e : LinkZ4) (ρ : Fin 4) : ℤ := e.2 ρ + if ρ = e.1 then 1 else 0

def boxLinks (L : Fin 4 → ℕ) : Finset LinkZ4 := (Finset.univ : Finset (Link4D L)).map embedLink4D
def shiftedBoxLinks (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset LinkZ4 := (boxLinks L).map (shiftLinkZ4 lo)
def linkBoxPolymers (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset LinkClusterZ4 := linkClustersIn (shiftedBoxLinks lo L)

lemma mem_shiftedBoxLinks_iff {lo : SiteZ4} {L : Fin 4 → ℕ} {e : LinkZ4} :
    e ∈ shiftedBoxLinks lo L ↔ ∀ ρ : Fin 4, lo ρ ≤ linkLoZ4 e ρ ∧ linkHiZ4 e ρ ≤ lo ρ + (L ρ : ℤ) := by
  have hEmbL : ∀ q : Link4D L, embedLink4D q = (q.1, embedSite4D q.2.1) := fun _ => rfl
  simp only [shiftedBoxLinks, boxLinks, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨⟨μ, ⟨v, hμ⟩⟩, rfl⟩, rfl⟩ ρ
    rw [hEmbL]
    simp only [linkLoZ4, linkHiZ4, shiftLinkZ4_apply, shiftSiteZ4, embedSite4D]
    have hv := (v ρ).2; split_ifs with h
    · subst h; omega
    · omega
  · intro h
    have hμ : (e.2 e.1 - lo e.1).toNat < L e.1 := by have := h e.1; simp [linkLoZ4, linkHiZ4] at this; omega
    let v : Site4D L := fun ρ => ⟨(e.2 ρ - lo ρ).toNat, by have := h ρ; simp [linkLoZ4, linkHiZ4] at this; split_ifs at this <;> omega⟩
    refine ⟨embedLink4D (⟨e.1, ⟨v, hμ⟩⟩ : Link4D L), ⟨⟨e.1, ⟨v, hμ⟩⟩, rfl⟩, ?_⟩
    rw [hEmbL]; refine Prod.ext rfl (funext fun ρ => ?_)
    have hρ := (h ρ).1
    simp only [shiftLinkZ4_apply, shiftSiteZ4, embedSite4D, v, linkLoZ4] at hρ ⊢
    omega

lemma shiftedBoxLinks_mono {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h : BoxLe lo₁ L₁ lo₂ L₂) :
    shiftedBoxLinks lo₁ L₁ ⊆ shiftedBoxLinks lo₂ L₂ := fun e he => by
  rw [mem_shiftedBoxLinks_iff] at he ⊢; intro ρ; have := he ρ; have := h ρ; omega

lemma linkBoxPolymers_mono {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h : BoxLe lo₁ L₁ lo₂ L₂) :
    linkBoxPolymers lo₁ L₁ ⊆ linkBoxPolymers lo₂ L₂ := fun _ hδ =>
  mem_linkClustersIn_iff.mpr ((mem_linkClustersIn_iff.mp hδ).trans (shiftedBoxLinks_mono h))

lemma map_shift_linkBoxPolymers (w lo : SiteZ4) (L : Fin 4 → ℕ) :
    (linkBoxPolymers lo L).map (shiftLinkClusterEmb w) = linkBoxPolymers (shiftSiteZ4 w lo) L := by
  have hEmb : ∀ δ : LinkClusterZ4, shiftLinkClusterEmb w δ = shiftLinkClusterZ4 w δ := fun _ => rfl
  ext δ; simp only [Finset.mem_map, linkBoxPolymers, mem_linkClustersIn_iff, hEmb]
  constructor
  · rintro ⟨δ₀, hδ₀, rfl⟩ e he
    change e ∈ δ₀.links.map (shiftLinkZ4 w) at he
    rw [Finset.mem_map] at he; rcases he with ⟨e₀, he₀, rfl⟩
    rw [mem_shiftedBoxLinks_iff]; intro ρ; have := (mem_shiftedBoxLinks_iff.mp (hδ₀ he₀)) ρ
    simp only [linkLoZ4, linkHiZ4, shiftLinkZ4_apply, shiftSiteZ4] at this ⊢; omega
  · intro hδ; let nw : SiteZ4 := fun ρ => -w ρ
    refine ⟨shiftLinkClusterZ4 nw δ, fun e he => ?_, LinkClusterZ4.ext ?_⟩
    · change e ∈ δ.links.map (shiftLinkZ4 nw) at he
      rw [Finset.mem_map] at he; rcases he with ⟨e₀, he₀, rfl⟩
      rw [mem_shiftedBoxLinks_iff]; intro ρ; have := (mem_shiftedBoxLinks_iff.mp (hδ he₀)) ρ
      simp only [linkLoZ4, linkHiZ4, shiftLinkZ4_apply, shiftSiteZ4, nw] at this ⊢; omega
    · change (δ.links.map (shiftLinkZ4 nw)).map (shiftLinkZ4 w) = δ.links
      rw [Finset.map_map]; ext e
      simp only [Finset.mem_map, Function.Embedding.trans_apply, shiftLinkZ4_apply]
      have hId : ∀ q : LinkZ4, (q.1, shiftSiteZ4 w (shiftSiteZ4 nw q.2)) = q := fun q =>
        Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4, nw])
      simp [hId]

/-- Two-sided `ℓ∞` distance from an ambient link `e` to the boundary of `[lo, lo + L]`. -/
def linkDistToBoxBdry (lo : SiteZ4) (L : Fin 4 → ℕ) (e : LinkZ4) : ℕ :=
  (Finset.univ : Finset (Fin 4)).inf' ⟨0, Finset.mem_univ _⟩ fun ρ =>
    min (linkLoZ4 e ρ - lo ρ).toNat (lo ρ + (L ρ : ℤ) - linkHiZ4 e ρ).toNat

def linkClusterDistToBoxBdry (lo : SiteZ4) (L : Fin 4 → ℕ) (δ : LinkClusterZ4) : ℕ :=
  δ.links.inf' δ.nonempty (linkDistToBoxBdry lo L)

lemma linkDistToBoxBdry_eq_zero_of_not_mem {lo : SiteZ4} {L : Fin 4 → ℕ} {e : LinkZ4}
    (he : e ∉ shiftedBoxLinks lo L) : linkDistToBoxBdry lo L e = 0 := by
  rw [mem_shiftedBoxLinks_iff] at he; push Not at he
  rcases he with ⟨ρ, hρ⟩
  have hLe : linkDistToBoxBdry lo L e ≤ min (linkLoZ4 e ρ - lo ρ).toNat (lo ρ + (L ρ : ℤ) - linkHiZ4 e ρ).toNat :=
    Finset.inf'_le _ (Finset.mem_univ ρ)
  by_cases h1 : lo ρ ≤ linkLoZ4 e ρ
  · have h2 := hρ h1; omega
  · omega

lemma linkDistToBoxBdry_step_of_adj (lo : SiteZ4) (L : Fin 4 → ℕ) {e₁ e₂ : LinkZ4} (h : linkAdjZ4 e₁ e₂) :
    linkDistToBoxBdry lo L e₁ ≤ linkDistToBoxBdry lo L e₂ + 1 := by
  have hStep : ∀ ρ : Fin 4, linkLoZ4 e₁ ρ - 1 ≤ linkLoZ4 e₂ ρ ∧ linkHiZ4 e₂ ρ ≤ linkHiZ4 e₁ ρ + 1 := by
    intro ρ; rcases h with rfl | hSh
    · omega
    · rcases linkSharesPlaqZ4_iff.mp hSh with ⟨⟨⟨⟨α, β⟩, hlt⟩, w⟩, h1, h2⟩
      have hαβ : α ≠ β := ne_of_lt hlt
      simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
        by_cases hA : ρ = α <;> by_cases hB : ρ = β <;>
        simp [linkLoZ4, linkHiZ4, stepZ4, hA, hB, hαβ, hαβ.symm] <;> omega
  obtain ⟨ρ, _, hEq⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_univ _⟩
    (fun ρ : Fin 4 => min (linkLoZ4 e₂ ρ - lo ρ).toNat (lo ρ + (L ρ : ℤ) - linkHiZ4 e₂ ρ).toNat)
  have h1 : linkDistToBoxBdry lo L e₁ ≤ min (linkLoZ4 e₁ ρ - lo ρ).toNat (lo ρ + (L ρ : ℤ) - linkHiZ4 e₁ ρ).toNat :=
    Finset.inf'_le _ (Finset.mem_univ ρ)
  have h2 := hStep ρ; change linkDistToBoxBdry lo L e₂ = _ at hEq; omega

private lemma linkDistToBoxBdry_le_of_reach (lo : SiteZ4) (L : Fin 4 → ℕ) :
    ∀ (n : ℕ) (U : Finset LinkZ4) {e₁ e₂ : LinkZ4}, U.card = n → e₁ ∈ U →
      Relation.ReflTransGen (linkAdjInZ4 U) e₁ e₂ → linkDistToBoxBdry lo L e₁ ≤ linkDistToBoxBdry lo L e₂ + (n - 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U e₁ e₂ hCard he₁ hPath; by_cases hEq : e₂ = e₁; (subst hEq; omega)
    have hLift : ∀ {b}, Relation.ReflTransGen (linkAdjInZ4 U) e₁ b → b ≠ e₁ →
        ∃ r ∈ U.erase e₁, linkAdjZ4 e₁ r ∧ Relation.ReflTransGen (linkAdjInZ4 (U.erase e₁)) r b := by
      intro b hP; induction hP with
      | refl => intro hne; exact absurd rfl hne
      | @tail a c _ hac ihP =>
        intro hce; by_cases hae : a = e₁
        · subst hae; exact ⟨c, Finset.mem_erase.mpr ⟨hce, hac.2.1⟩, hac.2.2, .refl⟩
        · rcases ihP hae with ⟨r, hr, her, hra⟩
          exact ⟨r, hr, her, hra.tail ⟨Finset.mem_erase.mpr ⟨hae, hac.1⟩, Finset.mem_erase.mpr ⟨hce, hac.2.1⟩, hac.2.2⟩⟩
    rcases hLift hPath hEq with ⟨r, hr, her, hre⟩
    have hn2 : 2 ≤ n := by have := Finset.card_pos.mpr ⟨r, hr⟩; have := Finset.card_erase_lt_of_mem he₁; omega
    have := ih (n - 1) (by omega) (U.erase e₁) (by rw [Finset.card_erase_of_mem he₁, hCard]) hr hre
    have := linkDistToBoxBdry_step_of_adj lo L her; omega

lemma linkClusterDistToBoxBdry_eq_zero_of_not_mem {lo : SiteZ4} {L : Fin 4 → ℕ} {δ : LinkClusterZ4}
    (hδ : δ ∉ linkBoxPolymers lo L) : linkClusterDistToBoxBdry lo L δ = 0 := by
  rw [linkBoxPolymers, mem_linkClustersIn_iff, Finset.not_subset] at hδ; rcases hδ with ⟨e, heδ, heNot⟩
  exact Nat.eq_zero_of_le_zero ((Finset.inf'_le (linkDistToBoxBdry lo L) heδ).trans_eq
    (linkDistToBoxBdry_eq_zero_of_not_mem heNot))

lemma linkClusterDistToBoxBdry_tri (lo : SiteZ4) (L : Fin 4 → ℕ) {δ δ' : LinkClusterZ4}
    (hInc : incompatLink δ δ') :
    linkClusterDistToBoxBdry lo L δ ≤ linkClusterDistToBoxBdry lo L δ' + δ'.links.card := by
  rcases hInc with ⟨e, he, e', he', hAdj⟩
  rcases Finset.exists_mem_eq_inf' δ'.nonempty (linkDistToBoxBdry lo L) with ⟨q', hq', hEq⟩
  have h1 : linkClusterDistToBoxBdry lo L δ ≤ linkDistToBoxBdry lo L e := Finset.inf'_le _ he
  have h2 := linkDistToBoxBdry_step_of_adj lo L hAdj
  have h3 := linkDistToBoxBdry_le_of_reach lo L δ'.links.card δ'.links rfl he' (δ'.connected e' he' q' hq')
  have h4 : 1 ≤ δ'.links.card := Finset.card_pos.mpr δ'.nonempty
  change linkClusterDistToBoxBdry lo L δ' = _ at hEq; omega

lemma linkOrigin_dist_add_card_ge (d : ℕ) {δ : LinkClusterZ4} (hAnc : linkAnchor δ = 0) :
    d ≤ linkClusterDistToBoxBdry (centeredBox d).lo (centeredBox d).L δ + δ.links.card := by
  obtain ⟨e₀, he₀, he₀Eq⟩ := exists_link_base_eq_anchor δ; rw [hAnc] at he₀Eq
  rcases Finset.exists_mem_eq_inf' δ.nonempty (linkDistToBoxBdry (centeredBox d).lo (centeredBox d).L) with ⟨q, hq, hEq⟩
  have heDist : d - 1 ≤ linkDistToBoxBdry (centeredBox d).lo (centeredBox d).L e₀ := by
    rw [linkDistToBoxBdry]; refine Finset.le_inf' _ _ fun ρ _ => ?_
    have h0 : e₀.2 ρ = 0 := congrFun he₀Eq ρ
    simp only [linkLoZ4, linkHiZ4, centeredBox, h0]; split_ifs <;> omega
  have h1 : 1 ≤ δ.links.card := Finset.card_pos.mpr δ.nonempty
  have := linkDistToBoxBdry_le_of_reach (centeredBox d).lo (centeredBox d).L δ.links.card δ.links rfl he₀ (δ.connected e₀ he₀ q hq)
  change linkClusterDistToBoxBdry (centeredBox d).lo (centeredBox d).L δ = _ at hEq; omega

/-! ### 2. Complex Centered Increments & Real Free-Energy Density Engine -/

def centeredLinkIncC (zC : LinkClusterZ4 → ℂ) (d : ℕ) : ℂ :=
  let Λ := linkBoxPolymers (centeredBox d).lo (centeredBox d).L
  let B := lexLe linkAnchor Λ 0
  let T := lexEq linkAnchor Λ 0;
  -(Complex.log (polymerZ incompatLink zC (B \ T) / polymerZ incompatLink zC B))

def centeredLinkIncR (zR : LinkClusterZ4 → ℝ) (d : ℕ) : ℝ :=
  localFreeEnergy incompatLink zR linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0

def linkFreeEnergyDensity (zR : LinkClusterZ4 → ℝ) : ℝ :=
  limUnder atTop (centeredLinkIncR zR)

lemma localFreeEnergy_link_translate (zR : LinkClusterZ4 → ℝ)
    (hShift : ∀ w δ, zR (shiftLinkClusterZ4 w δ) = zR δ) (w lo : SiteZ4) (L : Fin 4 → ℕ) (v : SiteZ4) :
    localFreeEnergy incompatLink zR linkAnchor (linkBoxPolymers (shiftSiteZ4 w lo) L) (shiftSiteZ4 w v) =
      localFreeEnergy incompatLink zR linkAnchor (linkBoxPolymers lo L) v := by
  have hEmb : ∀ δ : LinkClusterZ4, shiftLinkClusterEmb w δ = shiftLinkClusterZ4 w δ := fun _ => rfl
  unfold localFreeEnergy
  have hLe : lexLe linkAnchor (linkBoxPolymers (shiftSiteZ4 w lo) L) (shiftSiteZ4 w v) =
      (lexLe linkAnchor (linkBoxPolymers lo L) v).map (shiftLinkClusterEmb w) := by
    rw [← map_shift_linkBoxPolymers w lo L]; ext δ
    simp only [lexLe, Finset.mem_filter, Finset.mem_map, hEmb]
    constructor
    · rintro ⟨⟨δ₀, hδ₀, rfl⟩, hle⟩; exact ⟨δ₀, ⟨hδ₀, (toSiteLex_shiftSiteZ4_le_iff w _ _).mp (linkAnchor_shift w δ₀ ▸ hle)⟩, rfl⟩
    · rintro ⟨δ₀, ⟨hδ₀, hle⟩, rfl⟩; exact ⟨⟨δ₀, hδ₀, rfl⟩, linkAnchor_shift w δ₀ ▸ (toSiteLex_shiftSiteZ4_le_iff w _ _).mpr hle⟩
  have hSdiff : lexLe linkAnchor (linkBoxPolymers (shiftSiteZ4 w lo) L) (shiftSiteZ4 w v) \
        lexEq linkAnchor (linkBoxPolymers (shiftSiteZ4 w lo) L) (shiftSiteZ4 w v) =
      (lexLe linkAnchor (linkBoxPolymers lo L) v \ lexEq linkAnchor (linkBoxPolymers lo L) v).map (shiftLinkClusterEmb w) := by
    rw [hLe, ← map_shift_linkBoxPolymers w lo L]; ext δ
    simp only [Finset.mem_sdiff, Finset.mem_map, lexLe, lexEq, Finset.mem_filter, hEmb]
    constructor
    · rintro ⟨⟨δ₀, ⟨hδ₀, hle⟩, rfl⟩, hNot⟩
      exact ⟨δ₀, ⟨⟨hδ₀, hle⟩, fun hEq => hNot ⟨⟨δ₀, hδ₀, rfl⟩, by rw [linkAnchor_shift, hEq.2]⟩⟩, rfl⟩
    · rintro ⟨δ₀, ⟨⟨hδ₀, hle⟩, hNot⟩, rfl⟩
      refine ⟨⟨δ₀, ⟨hδ₀, hle⟩, rfl⟩, fun h => hNot ⟨hδ₀, funext fun ρ => ?_⟩⟩
      have := congrFun (linkAnchor_shift w δ₀ ▸ h.2) ρ; simp [shiftSiteZ4] at this; omega
  rw [hSdiff, hLe,
    polymerZR_map_eq (shiftLinkClusterEmb w) zR zR _ (incompatLink_shift_iff w) (hShift w),
    polymerZR_map_eq (shiftLinkClusterEmb w) zR zR _ (incompatLink_shift_iff w) (hShift w)]

private lemma link_ratio_diff_core {zC : LinkClusterZ4 → ℂ}
    (hKP : ∀ U : Finset LinkZ4, KoteckyPreissDecayCond incompatLink zC aLink bLink (linkClustersIn U))
    (hOrig : ∀ U : Finset LinkZ4, ∑ δ ∈ lexEq linkAnchor (linkClustersIn U) 0,
      ‖zC δ‖ * Real.exp (aLink δ + bLink δ) ≤ 1 / 4)
    {d : ℕ} {lo : SiteZ4} {L : Fin 4 → ℕ} (hSub : BoxLe (centeredBox d).lo (centeredBox d).L lo L) :
    let B := lexLe linkAnchor (linkBoxPolymers lo L) 0
    let A := lexLe linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0
    let TB := lexEq linkAnchor (linkBoxPolymers lo L) 0
    let TA := lexEq linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0
    ‖polymerZ incompatLink zC (B \ TB) / polymerZ incompatLink zC B -
      polymerZ incompatLink zC (A \ TA) / polymerZ incompatLink zC A‖ ≤
      (3 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ)) := by
  intro B A TB TA
  set Bbox := linkBoxPolymers lo L; set Abox := linkBoxPolymers (centeredBox d).lo (centeredBox d).L
  set E := TB \ A
  have hABbox : Abox ⊆ Bbox := linkBoxPolymers_mono hSub
  have hAB : A ⊆ B := fun δ hδ => Finset.mem_filter.mpr ⟨hABbox (Finset.mem_filter.mp hδ).1, (Finset.mem_filter.mp hδ).2⟩
  have hTAsubA : TA ⊆ A := fun δ hδ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hδ).1, by rw [(Finset.mem_filter.mp hδ).2]⟩
  have hTBsubB : TB ⊆ B := fun δ hδ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hδ).1, by rw [(Finset.mem_filter.mp hδ).2]⟩
  have hTATB : TA ⊆ TB := fun δ hδ => Finset.mem_filter.mpr ⟨hABbox (Finset.mem_filter.mp hδ).1, (Finset.mem_filter.mp hδ).2⟩
  have hUnionT : TA ∪ E = TB := by
    ext δ; simp only [Finset.mem_union, E, Finset.mem_sdiff, TA, TB, A, lexEq, lexLe, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun ⟨hA, h0⟩ => ⟨hABbox hA, h0⟩) (fun h => h.1),
      fun ⟨hB, h0⟩ => by by_cases hA : δ ∈ Abox; exact Or.inl ⟨hA, h0⟩; exact Or.inr ⟨⟨hB, h0⟩, fun h => hA h.1⟩⟩
  have hDisjT : Disjoint TA E := Finset.disjoint_left.mpr fun δ h1 h2 => (Finset.mem_sdiff.mp h2).2 (hTAsubA h1)
  have hEsub : E ⊆ B \ TA := fun δ hδ => Finset.mem_sdiff.mpr ⟨hTBsubB (Finset.mem_sdiff.mp hδ).1, fun hTA => (Finset.mem_sdiff.mp hδ).2 (hTAsubA hTA)⟩
  have hDecB : KoteckyPreissDecayCond incompatLink zC aLink bLink B :=
    (hKP (shiftedBoxLinks lo L)).mono (A := B) (Finset.filter_subset _ _)
  have hKPB := hDecB.toKoteckyPreissCond
  have hSumTB : ∑ δ ∈ TB, ‖zC δ‖ * Real.exp (aLink δ + bLink δ) ≤ 1 / 4 := hOrig _
  have hSumTBx : ∑ δ ∈ TB, ‖zC δ‖ * Real.exp (aLink δ) ≤ 1 / 4 :=
    (Finset.sum_le_sum fun δ _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by unfold bLink; linarith [Nat.cast_nonneg (α := ℝ) δ.links.card]))
      (norm_nonneg _)).trans hSumTB
  have hSumTAx : ∑ δ ∈ TA, ‖zC δ‖ * Real.exp (aLink δ) ≤ 1 / 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans hSumTBx
  have hNotAbox : ∀ δ ∈ B \ A, δ ∉ Abox := fun δ hδ hAbox =>
    (Finset.mem_sdiff.mp hδ).2 (Finset.mem_filter.mpr ⟨hAbox, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hδ).1).2⟩)
  have hPiece1 : ‖polymerZ incompatLink zC (B \ TB) / polymerZ incompatLink zC B -
      polymerZ incompatLink zC (B \ TA) / polymerZ incompatLink zC B‖ ≤
      (1 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ)) := by
    have hEq : B \ TB = (B \ TA) \ E := by
      rw [← hUnionT]; ext δ; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩⟩
    have hneBTA := polymerZ_ne_zero incompatLink_refl incompatLink_symm (hKPB.mono (A := B \ TA) Finset.sdiff_subset)
    set zBTB := polymerZ incompatLink zC (B \ TB); set zBTA := polymerZ incompatLink zC (B \ TA); set zB := polymerZ incompatLink zC B
    rw [show zBTB / zB - zBTA / zB = (zBTA / zB) * (zBTB / zBTA - 1) by field_simp [hneBTA], norm_mul,
      show zBTB = polymerZ incompatLink zC ((B \ TA) \ E) by simp only [zBTB, hEq]]
    have hR1 := polymerZ_sdiff_ratio_le incompatLink_refl incompatLink_symm hKPB (hTAsubA.trans hAB)
    have hR2 := (polymerZ_sdiff_ratio_sub_one_le incompatLink_refl incompatLink_symm
      (hKPB.mono (A := B \ TA) Finset.sdiff_subset) hEsub).trans (exp_sub_one_le_mul_exp_real _)
    have hSumE : ∑ δ ∈ E, ‖zC δ‖ * Real.exp (aLink δ) ≤ (1 / 4) * Real.exp (-(d : ℝ)) := by
      calc _ ≤ Real.exp (-(d : ℝ)) * ∑ δ ∈ E, ‖zC δ‖ * Real.exp (aLink δ + bLink δ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun δ hδ => ?_
            have hZero := linkClusterDistToBoxBdry_eq_zero_of_not_mem (hNotAbox δ (Finset.mem_sdiff.mpr ⟨hTBsubB (Finset.mem_sdiff.mp hδ).1, (Finset.mem_sdiff.mp hδ).2⟩))
            have hCardGe : d ≤ δ.links.card := by have := linkOrigin_dist_add_card_ge d (Finset.mem_filter.mp (Finset.mem_sdiff.mp hδ).1).2; omega
            have hExpLe : Real.exp (aLink δ) ≤ Real.exp (-(d : ℝ)) * Real.exp (aLink δ + bLink δ) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
              have : (d : ℝ) ≤ (δ.links.card : ℝ) := by exact_mod_cast hCardGe
              unfold bLink; linarith
            exact (mul_le_mul_of_nonneg_left hExpLe (norm_nonneg _)).trans_eq (by ring)
        _ ≤ Real.exp (-(d : ℝ)) * ∑ δ ∈ TB, ‖zC δ‖ * Real.exp (aLink δ + bLink δ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ (1 / 4) * Real.exp (-(d : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ))]
    have hExpTB : Real.exp (∑ δ ∈ TA, ‖zC δ‖ * Real.exp (aLink δ)) *
        Real.exp (∑ δ ∈ E, ‖zC δ‖ * Real.exp (aLink δ)) ≤ Real.exp (1 / 4) := by
      rw [← Real.exp_add, ← Finset.sum_union hDisjT, hUnionT]; exact Real.exp_le_exp.mpr hSumTBx
    have hProd := mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)
    calc _ ≤ (∑ δ ∈ E, ‖zC δ‖ * Real.exp (aLink δ)) *
          (Real.exp (∑ δ ∈ TA, ‖zC δ‖ * Real.exp (aLink δ)) * Real.exp (∑ δ ∈ E, ‖zC δ‖ * Real.exp (aLink δ))) := by linarith [hProd]
      _ ≤ ((1 / 4) * Real.exp (-(d : ℝ))) * Real.exp (1 / 4) :=
          mul_le_mul hSumE hExpTB (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (by positivity)
      _ = (1 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ)) := by ring
  have hPiece2 : ‖polymerZ incompatLink zC (B \ TA) / polymerZ incompatLink zC B -
      polymerZ incompatLink zC (A \ TA) / polymerZ incompatLink zC A‖ ≤
      2 * (1 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ)) := by
    have hM := polymerRatio_diff_le_metric incompatLink_refl incompatLink_symm (size := fun δ : LinkClusterZ4 => δ.links.card)
      (dist := linkClusterDistToBoxBdry (centeredBox d).lo (centeredBox d).L) (δ := 1) (by norm_num) hAB hTAsubA hDecB
      (fun δ _ => Finset.card_pos.mpr δ.nonempty) (fun δ _ => by unfold aLink bLink; linarith)
      (fun δ hδ => linkClusterDistToBoxBdry_eq_zero_of_not_mem (hNotAbox δ hδ))
      (fun _ _ _ _ hInc => linkClusterDistToBoxBdry_tri _ _ hInc)
    have hSumW : ∑ δ ∈ TA, ‖zC δ‖ * Real.exp (aLink δ) * (1 + aLink δ) *
        Real.exp (-(1 : ℝ) * (linkClusterDistToBoxBdry (centeredBox d).lo (centeredBox d).L δ : ℝ)) ≤ (1 / 4) * Real.exp (-(d : ℝ)) := by
      calc _ ≤ Real.exp (-(d : ℝ)) * ∑ δ ∈ TA, ‖zC δ‖ * Real.exp (aLink δ + bLink δ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun δ hδ => ?_
            have hD := linkOrigin_dist_add_card_ge d (Finset.mem_filter.mp hδ).2
            have h1 : (1 + aLink δ) * Real.exp (-(1 : ℝ) * (linkClusterDistToBoxBdry (centeredBox d).lo (centeredBox d).L δ : ℝ)) ≤
                Real.exp (-(d : ℝ)) * Real.exp (bLink δ) := by
              have hle : aLink δ + -(1 : ℝ) * (linkClusterDistToBoxBdry (centeredBox d).lo (centeredBox d).L δ : ℝ) ≤ -(d : ℝ) + bLink δ := by
                have : (d : ℝ) ≤ (linkClusterDistToBoxBdry (centeredBox d).lo (centeredBox d).L δ : ℝ) + (δ.links.card : ℝ) := by exact_mod_cast hD
                unfold aLink bLink; linarith
              exact (((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (aLink δ)] : 1 + aLink δ ≤ Real.exp (aLink δ))
                (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr hle)).trans_eq (Real.exp_add _ _)
            calc _ = ‖zC δ‖ * Real.exp (aLink δ) *
                  ((1 + aLink δ) * Real.exp (-(1 : ℝ) * (linkClusterDistToBoxBdry (centeredBox d).lo (centeredBox d).L δ : ℝ))) := by ring
              _ ≤ ‖zC δ‖ * Real.exp (aLink δ) * (Real.exp (-(d : ℝ)) * Real.exp (bLink δ)) :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
              _ = Real.exp (-(d : ℝ)) * (‖zC δ‖ * Real.exp (aLink δ + bLink δ)) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp (-(d : ℝ)) * ∑ δ ∈ TB, ‖zC δ‖ * Real.exp (aLink δ + bLink δ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ (1 / 4) * Real.exp (-(d : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ))]
    have hExpTA : Real.exp (∑ δ ∈ TA, ‖zC δ‖ * Real.exp (aLink δ)) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hSumTAx
    calc _ ≤ 2 * ((1 / 4) * Real.exp (-(d : ℝ))) * Real.exp (1 / 4) :=
          hM.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSumW (by norm_num)) hExpTA (Real.exp_nonneg _) (by positivity))
      _ = 2 * (1 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ)) := by ring
  set u := polymerZ incompatLink zC (B \ TB) / polymerZ incompatLink zC B
  set w := polymerZ incompatLink zC (B \ TA) / polymerZ incompatLink zC B
  set v := polymerZ incompatLink zC (A \ TA) / polymerZ incompatLink zC A
  have hTri : ‖u - v‖ ≤ ‖u - w‖ + ‖w - v‖ := by rw [show u - v = (u - w) + (w - v) by ring]; exact norm_add_le _ _
  linarith

private lemma exp_quarter_le_three_halves : Real.exp (1 / 4) ≤ 3 / 2 := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h4 : (Real.exp (1 / 4)) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  by_contra hGt; push Not at hGt
  have : (3 / 2 : ℝ) ^ 4 < (Real.exp (1 / 4)) ^ 4 := pow_lt_pow_left₀ hGt (by norm_num) (by norm_num)
  rw [h4] at this; norm_num at this; linarith

lemma link_ratio_in_half_ball {zC : LinkClusterZ4 → ℂ}
    (hKP : ∀ U : Finset LinkZ4, KoteckyPreissDecayCond incompatLink zC aLink bLink (linkClustersIn U))
    (hOrig : ∀ U : Finset LinkZ4, ∑ δ ∈ lexEq linkAnchor (linkClustersIn U) 0,
      ‖zC δ‖ * Real.exp (aLink δ + bLink δ) ≤ 1 / 4) (d : ℕ) :
    let Λ := linkBoxPolymers (centeredBox d).lo (centeredBox d).L
    let B := lexLe linkAnchor Λ 0
    let T := lexEq linkAnchor Λ 0
    ‖polymerZ incompatLink zC (B \ T) / polymerZ incompatLink zC B - 1‖ ≤ 1 / 2 := by
  intro Λ B T
  have hDecB := (hKP (shiftedBoxLinks (centeredBox d).lo (centeredBox d).L)).mono (A := B) (Finset.filter_subset _ _)
  have hSub : T ⊆ B := fun δ hδ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hδ).1, by rw [(Finset.mem_filter.mp hδ).2]⟩
  have hSumLe : ∑ δ ∈ T, ‖zC δ‖ * Real.exp (aLink δ) ≤ 1 / 4 :=
    (Finset.sum_le_sum fun δ _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by unfold bLink; linarith [Nat.cast_nonneg (α := ℝ) δ.links.card]))
      (norm_nonneg _)).trans (hOrig _)
  have h1 := polymerZ_sdiff_ratio_sub_one_le incompatLink_refl incompatLink_symm hDecB.toKoteckyPreissCond hSub
  exact h1.trans (by linarith [Real.exp_le_exp.mpr hSumLe, exp_quarter_le_three_halves])

/-- Uniform exponential Cauchy bound for complex link-cluster centered increments. -/
theorem norm_centeredLinkIncC_sub_le {zC : LinkClusterZ4 → ℂ}
    (hKP : ∀ U : Finset LinkZ4, KoteckyPreissDecayCond incompatLink zC aLink bLink (linkClustersIn U))
    (hOrig : ∀ U : Finset LinkZ4, ∑ δ ∈ lexEq linkAnchor (linkClustersIn U) 0,
      ‖zC δ‖ * Real.exp (aLink δ + bLink δ) ≤ 1 / 4)
    {d m : ℕ} (hdm : d ≤ m) :
    ‖centeredLinkIncC zC m - centeredLinkIncC zC d‖ ≤ 3 * Real.exp (-(d : ℝ)) := by
  have hDiff := link_ratio_diff_core hKP hOrig (d := d) (lo := (centeredBox m).lo) (L := (centeredBox m).L)
    (fun _ => by simp [centeredBox]; omega)
  have hLog := norm_complex_log_sub_le (link_ratio_in_half_ball hKP hOrig m) (link_ratio_in_half_ball hKP hOrig d)
  set u := polymerZ incompatLink zC (lexLe linkAnchor (linkBoxPolymers (centeredBox m).lo (centeredBox m).L) 0 \
      lexEq linkAnchor (linkBoxPolymers (centeredBox m).lo (centeredBox m).L) 0) /
    polymerZ incompatLink zC (lexLe linkAnchor (linkBoxPolymers (centeredBox m).lo (centeredBox m).L) 0)
  set v := polymerZ incompatLink zC (lexLe linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0 \
      lexEq linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0) /
    polymerZ incompatLink zC (lexLe linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0)
  change ‖-(Complex.log u) - -(Complex.log v)‖ ≤ _
  rw [show -(Complex.log u) - -(Complex.log v) = -(Complex.log u - Complex.log v) by ring, norm_neg]
  calc _ ≤ 2 * ((3 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ))) := hLog.trans (mul_le_mul_of_nonneg_left hDiff (by norm_num))
    _ ≤ 3 * Real.exp (-(d : ℝ)) := by nlinarith [exp_quarter_le_three_halves, Real.exp_pos (-(d : ℝ))]

/-- **Infinite-Volume Real Link-Polymer Free-Energy Density Limit:** For ANY translation-invariant
real activity `zR` obeying `KoteckyPreissDecayCond` and origin-anchor sum `≤ 1 / 4`, and ANY
growing box sequence `LSeq` (`∀ ρ, LSeq k ρ → ∞`),
`Real.log (polymerZR incompatLink zR (linkBoxPolymers 0 (LSeq k))) / (∏ ρ, LSeq k ρ) → linkFreeEnergyDensity zR`. -/
theorem tendsto_log_linkPolymerZR_div_volume {zR : LinkClusterZ4 → ℝ}
    (hShift : ∀ w δ, zR (shiftLinkClusterZ4 w δ) = zR δ)
    (hKP : ∀ U : Finset LinkZ4, KoteckyPreissDecayCond incompatLink (fun δ => (zR δ : ℂ)) aLink bLink (linkClustersIn U))
    (hOrig : ∀ U : Finset LinkZ4, ∑ δ ∈ lexEq linkAnchor (linkClustersIn U) 0,
      ‖(zR δ : ℂ)‖ * Real.exp (aLink δ + bLink δ) ≤ 1 / 4)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => Real.log (polymerZR incompatLink zR (linkBoxPolymers 0 (LSeq k))) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (linkFreeEnergyDensity zR)) ∧
    Tendsto (centeredLinkIncR zR) atTop (𝓝 (linkFreeEnergyDensity zR)) := by
  have hLocBound : ∀ lo L v, |localFreeEnergy incompatLink zR linkAnchor (linkBoxPolymers lo L) v| ≤ 1 / 4 := fun lo L v => by
    let w : SiteZ4 := fun ρ => -v ρ; have hv0 : shiftSiteZ4 w v = 0 := funext fun ρ => by simp [shiftSiteZ4, w]
    rw [← localFreeEnergy_link_translate zR hShift w lo L v, hv0]; unfold localFreeEnergy; rw [abs_neg]
    set Λ := linkBoxPolymers (shiftSiteZ4 w lo) L
    have hDec := (hKP (shiftedBoxLinks (shiftSiteZ4 w lo) L)).mono (A := lexLe linkAnchor Λ 0) (Finset.filter_subset _ _)
    have hSub : lexEq linkAnchor Λ 0 ⊆ lexLe linkAnchor Λ 0 := fun δ hδ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hδ).1, by rw [(Finset.mem_filter.mp hδ).2]⟩
    calc _ ≤ ∑ δ ∈ lexEq linkAnchor Λ 0, |zR δ| * Real.exp (aLink δ) :=
          abs_log_polymerZR_sdiff_ratio_le incompatLink_refl incompatLink_symm hDec.toKoteckyPreissCond hSub
      _ ≤ ∑ δ ∈ lexEq linkAnchor Λ 0, ‖(zR δ : ℂ)‖ * Real.exp (aLink δ + bLink δ) := Finset.sum_le_sum fun δ _ => by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by unfold bLink; linarith [Nat.cast_nonneg (α := ℝ) δ.links.card])) (abs_nonneg _)
      _ ≤ 1 / 4 := hOrig _
  have hSubDiff : ∀ {d : ℕ} {lo : SiteZ4} {L : Fin 4 → ℕ}, BoxLe (centeredBox d).lo (centeredBox d).L lo L →
      |localFreeEnergy incompatLink zR linkAnchor (linkBoxPolymers lo L) 0 - centeredLinkIncR zR d| ≤
        2 * Real.exp (-(d : ℝ)) := fun {d lo L} hSub => by
    have hC := link_ratio_diff_core hKP hOrig hSub
    set B := lexLe linkAnchor (linkBoxPolymers lo L) 0; set TB := lexEq linkAnchor (linkBoxPolymers lo L) 0
    set A := lexLe linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0
    set TA := lexEq linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0
    set rB : ℝ := polymerZR incompatLink zR (B \ TB) / polymerZR incompatLink zR B
    set rA : ℝ := polymerZR incompatLink zR (A \ TA) / polymerZR incompatLink zR A
    have hDiffR : |rB - rA| ≤ (3 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ)) := by
      have hEq : |rB - rA| = ‖polymerZ incompatLink (fun δ => (zR δ : ℂ)) (B \ TB) / polymerZ incompatLink (fun δ => (zR δ : ℂ)) B -
          polymerZ incompatLink (fun δ => (zR δ : ℂ)) (A \ TA) / polymerZ incompatLink (fun δ => (zR δ : ℂ)) A‖ := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div,
          polymerZR_ofReal, polymerZR_ofReal, polymerZR_ofReal, polymerZR_ofReal]
      rwa [hEq]
    have hLo : ∀ (lo' : SiteZ4) (L' : Fin 4 → ℕ),
        Real.exp (-(1 / 4 : ℝ)) ≤ polymerZR incompatLink zR (lexLe linkAnchor (linkBoxPolymers lo' L') 0 \ lexEq linkAnchor (linkBoxPolymers lo' L') 0) /
          polymerZR incompatLink zR (lexLe linkAnchor (linkBoxPolymers lo' L') 0) := fun lo' L' => by
      have hK := ((hKP (shiftedBoxLinks lo' L')).mono (A := lexLe linkAnchor (linkBoxPolymers lo' L') 0) (Finset.filter_subset _ _)).toKoteckyPreissCond
      have hSub' : lexEq linkAnchor (linkBoxPolymers lo' L') 0 ⊆ lexLe linkAnchor (linkBoxPolymers lo' L') 0 :=
        fun δ hδ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hδ).1, by rw [(Finset.mem_filter.mp hδ).2]⟩
      have hSum : ∑ δ ∈ lexEq linkAnchor (linkBoxPolymers lo' L') 0, |zR δ| * Real.exp (aLink δ) ≤ 1 / 4 :=
        (Finset.sum_le_sum fun δ _ => by
          rw [← Real.norm_eq_abs, ← Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold bLink; linarith [Nat.cast_nonneg (α := ℝ) δ.links.card])) (norm_nonneg _)).trans (hOrig _)
      exact (Real.exp_le_exp.mpr (neg_le_neg hSum)).trans (polymerZR_sdiff_ratio_bounds incompatLink_refl incompatLink_symm hK hSub').1
    have hLog := abs_log_sub_log_le (Real.exp_pos (-(1 / 4 : ℝ))) (hLo lo L) (hLo (centeredBox d).lo (centeredBox d).L)
    have hGoal : |localFreeEnergy incompatLink zR linkAnchor (linkBoxPolymers lo L) 0 - centeredLinkIncR zR d| = |Real.log rB - Real.log rA| := by
      unfold centeredLinkIncR localFreeEnergy; rw [← abs_neg]; congr 1; ring
    rw [hGoal]
    calc |Real.log rB - Real.log rA| ≤ |rB - rA| / Real.exp (-(1 / 4 : ℝ)) := hLog
      _ = |rB - rA| * Real.exp (1 / 4) := by rw [Real.exp_neg, div_inv_eq_mul]
      _ ≤ ((3 / 4) * Real.exp (1 / 4) * Real.exp (-(d : ℝ))) * Real.exp (1 / 4) := mul_le_mul_of_nonneg_right hDiffR (Real.exp_nonneg _)
      _ ≤ 2 * Real.exp (-(d : ℝ)) := by
          have hProd : Real.exp (1 / 4) * Real.exp (1 / 4) ≤ 9 / 4 := by
            have := exp_quarter_le_three_halves; nlinarith [Real.exp_pos (1 / 4)]
          nlinarith [Real.exp_pos (-(d : ℝ))]
  have hExp0 : Tendsto (fun d : ℕ => 2 * Real.exp (-(d : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ => Real.exp (-(d : ℝ))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le)
        (inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]))).congr
        fun d => by rw [inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
    simpa only [mul_zero] using h1.const_mul 2
  have hCauchy : CauchySeq (centeredLinkIncR zR) := by
    rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨N, hN⟩ := ((tendsto_order.mp hExp0).2 ε hε).exists
    refine ⟨N, fun m hm n hn => ?_⟩; rw [Real.dist_eq]
    rcases le_total n m with hnm | hmn
    · exact lt_of_le_of_lt ((hSubDiff (d := n) (fun _ => by simp [centeredBox]; omega)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast (show -(n : ℤ) ≤ -(N : ℤ) by omega))) (by norm_num))) hN
    · rw [abs_sub_comm]; exact lt_of_le_of_lt ((hSubDiff (d := m) (fun _ => by simp [centeredBox]; omega)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast (show -(m : ℤ) ≤ -(N : ℤ) by omega))) (by norm_num))) hN
  obtain ⟨Linf, hLim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hEqLim : linkFreeEnergyDensity zR = Linf := hLim.limUnder_eq
  rw [hEqLim]
  have hFbound : |Linf| ≤ 1 / 4 := le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hLim) (Eventually.of_forall fun d => hLocBound _ _ 0)
  have hTail : ∀ d : ℕ, |centeredLinkIncR zR d - Linf| ≤ 2 * Real.exp (-(d : ℝ)) := fun d => by
    rw [abs_sub_comm]
    exact le_of_tendsto ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hLim)
      (Filter.eventually_atTop.mpr ⟨d, fun m hm => hSubDiff (fun _ => by simp [centeredBox]; omega)⟩)
  have hSites : Tendsto (fun k => Real.log (polymerZR incompatLink zR (linkBoxPolymers 0 (LSeq k))) / ((boxSites (LSeq k)).card : ℝ)) atTop (𝓝 Linf) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨d, hd⟩ := ((tendsto_order.mp (by simpa only [mul_zero] using hExp0.const_mul 2)).2 (ε / 2) (half_pos hε)).exists
    have hBdry0 : Tendsto (fun k => (1 / 2 : ℝ) * ∑ ρ : Fin 4, (2 * (d : ℝ)) / ((LSeq k ρ + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hTerm : ∀ ρ : Fin 4, Tendsto (fun k => (2 * (d : ℝ)) / ((LSeq k ρ + 1 : ℕ) : ℝ)) atTop (𝓝 0) := fun ρ =>
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp (hGrow ρ)))
      simpa only [Finset.sum_const_zero, mul_zero] using (tendsto_finsetSum _ fun ρ _ => hTerm ρ).const_mul (1 / 2 : ℝ)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hBdry0).2 (ε / 2) (half_pos hε))
    refine ⟨K, fun k hk => ?_⟩; rw [Real.dist_eq]
    have hAnc : ∀ δ ∈ linkBoxPolymers 0 (LSeq k), linkAnchor δ ∈ boxSites (LSeq k) := fun δ hδ => by
      obtain ⟨e, he, heEq⟩ := exists_link_base_eq_anchor δ; rw [← heEq, mem_boxSites_iff]; intro ρ
      have hB := (mem_shiftedBoxLinks_iff.mp (mem_linkClustersIn_iff.mp hδ he)) ρ
      simp only [linkLoZ4, linkHiZ4, Pi.zero_apply, zero_add] at hB; split_ifs at hB <;> omega
    have hTele := log_polymerZR_eq_sum_localFreeEnergy incompatLink_refl incompatLink_symm linkAnchor (boxSites (LSeq k))
      (linkBoxPolymers 0 (LSeq k)) (hKP (shiftedBoxLinks 0 (LSeq k))).toKoteckyPreissCond hAnc
    have hBoxPos : (0 : ℝ) < ((boxSites (LSeq k)).card : ℝ) := by rw [card_boxSites]; positivity
    rw [show Real.log (polymerZR incompatLink zR (linkBoxPolymers 0 (LSeq k))) / ((boxSites (LSeq k)).card : ℝ) - Linf =
        (∑ v ∈ boxSites (LSeq k), (localFreeEnergy incompatLink zR linkAnchor (linkBoxPolymers 0 (LSeq k)) v - Linf)) / ((boxSites (LSeq k)).card : ℝ) by
      rw [hTele, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hBoxPos.ne'],
      abs_div, abs_of_pos hBoxPos, div_lt_iff₀ hBoxPos]
    have hInt : ∀ v ∈ interiorSites (LSeq k) d, |localFreeEnergy incompatLink zR linkAnchor (linkBoxPolymers 0 (LSeq k)) v - Linf| ≤ 4 * Real.exp (-(d : ℝ)) := fun v hv => by
      let w : SiteZ4 := fun ρ => -v ρ; have hv0 : shiftSiteZ4 w v = 0 := funext fun ρ => by simp [shiftSiteZ4, w]
      have hBox : BoxLe (centeredBox d).lo (centeredBox d).L (shiftSiteZ4 w 0) (LSeq k) := fun ρ => by
        have := (Finset.mem_filter.mp hv).2 ρ; simp [centeredBox, shiftSiteZ4, w]; omega
      rw [← localFreeEnergy_link_translate zR hShift w 0 (LSeq k) v, hv0]
      have h1 := hSubDiff hBox; have h2 := hTail d
      calc _ = |(localFreeEnergy incompatLink zR linkAnchor (linkBoxPolymers (shiftSiteZ4 w 0) (LSeq k)) 0 - centeredLinkIncR zR d) + (centeredLinkIncR zR d - Linf)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    have hUnion : interiorSites (LSeq k) d ∪ boundarySites (LSeq k) d = boxSites (LSeq k) := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hIntCard : ((interiorSites (LSeq k) d).card : ℝ) ≤ ((boxSites (LSeq k)).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hBdryFrac := (div_le_iff₀ hBoxPos).mp (card_boundarySites_div_le (LSeq k) d)
    have hSumLe : |∑ v ∈ boxSites (LSeq k), (localFreeEnergy incompatLink zR linkAnchor (linkBoxPolymers 0 (LSeq k)) v - Linf)| ≤
        (4 * Real.exp (-(d : ℝ)) + (1 / 2 : ℝ) * ∑ ρ : Fin 4, (2 * (d : ℝ)) / ((LSeq k ρ + 1 : ℕ) : ℝ)) * ((boxSites (LSeq k)).card : ℝ) := by
      calc _ ≤ ∑ v ∈ boxSites (LSeq k), |localFreeEnergy incompatLink zR linkAnchor (linkBoxPolymers 0 (LSeq k)) v - Linf| := Finset.abs_sum_le_sum_abs _ _
        _ = (∑ v ∈ interiorSites (LSeq k) d, _) + (∑ v ∈ boundarySites (LSeq k) d, _) := by rw [← hUnion, Finset.sum_union disjoint_sdiff_self_right]
        _ ≤ ((interiorSites (LSeq k) d).card : ℝ) * (4 * Real.exp (-(d : ℝ))) + ((boundarySites (LSeq k) d).card : ℝ) * (1 / 2 : ℝ) :=
            add_le_add ((Finset.sum_le_sum hInt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
              ((Finset.sum_le_sum (fun v _ => (abs_sub _ _).trans (by linarith [hLocBound 0 (LSeq k) v, hFbound]) :
                ∀ v ∈ boundarySites (LSeq k) d, |localFreeEnergy incompatLink zR linkAnchor (linkBoxPolymers 0 (LSeq k)) v - Linf| ≤ (1 / 2 : ℝ))).trans_eq
                (by rw [Finset.sum_const, nsmul_eq_mul]))
        _ ≤ ((boxSites (LSeq k)).card : ℝ) * (4 * Real.exp (-(d : ℝ))) +
            ((∑ ρ : Fin 4, (2 * (d : ℝ)) / ((LSeq k ρ + 1 : ℕ) : ℝ)) * ((boxSites (LSeq k)).card : ℝ)) * (1 / 2 : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_right hIntCard (by positivity)) (mul_le_mul_of_nonneg_right hBdryFrac (by positivity))
        _ = _ := by ring
    have hd4 : 4 * Real.exp (-(d : ℝ)) < ε / 2 := by linarith
    exact hSumLe.trans_lt (mul_lt_mul_of_pos_right (by linarith [hK k hk]) hBoxPos)
  have hRatio : Tendsto (fun k => ((boxSites (LSeq k)).card : ℝ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (𝓝 1) := by
    have hCoord : ∀ ρ : Fin 4, Tendsto (fun k => ((LSeq k ρ + 1 : ℕ) : ℝ) / (LSeq k ρ : ℝ)) atTop (𝓝 1) := fun ρ => by
      have h1 : Tendsto (fun k => (1 : ℝ) + (1 : ℝ) / (LSeq k ρ : ℝ)) atTop (𝓝 1) := by
        simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp (hGrow ρ)))
      refine h1.congr' ?_
      filter_upwards [(tendsto_atTop.mp (hGrow ρ)) 1] with k hk
      have hpos : (LSeq k ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hpos]
    simpa only [Finset.prod_const_one, card_boxSites, Nat.cast_prod, Finset.prod_div_distrib] using tendsto_finsetProd _ fun ρ _ => hCoord ρ
  have hMul := hSites.mul hRatio; rw [mul_one] at hMul
  exact ⟨hMul.congr' (Eventually.of_forall fun k => by
    dsimp only; have hBoxNe : ((boxSites (LSeq k)).card : ℝ) ≠ 0 := by rw [card_boxSites]; positivity
    field_simp [hBoxNe]), hLim⟩

end
end SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
