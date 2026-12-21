/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.QCDPolymer

/-!
# Coupled 4D Dynamical-Quark QCD: Infinite-Volume Free-Energy Density (Pressure)

Proves the existence and volume-shape independence of the infinite-volume free-energy density
(pressure) for coupled 4D `SU(N)` Lattice QCD with `N_f` dynamical Wilson quarks (`N ≥ 2, N_f ≥ 1`)
throughout `InCoupledQCDWindow N Nf β κ`:

1. Lexicographic anchor `qcdAnchor`, translation equivariance, vertex-touching exponential cluster
   sum bound `sum_linkClusters_touching_vertex_le` (`c ≤ 5`), and origin-anchor bound `M₀ = 1`.
2. Box-boundary distance `qcdDistToBoxBdry` with triangle inequality across vertex-incompatible
   clusters and exponential bulk stabilization `abs_qcdLocalFreeEnergy_sub_centered_le`.
3. Shape-independent thermodynamic limit `tendsto_qcd_4d_freeEnergyDensity` for every growing
   sequence of 4D boxes `LSeq : ℕ → Fin 4 → ℕ`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.LatticeGauge.SUNTemporal EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.LatticeGauge.SUND4Bulk EverythingIsALie.LatticeGauge.Z2D4
open EverythingIsALie.LatticeGauge.Z2D4Thermo EverythingIsALie.LatticeGauge.SU2D4Bulk
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.LatticeFreeEnergy
open EverythingIsALie.LatticeGauge.LatticeFreeEnergy.PlaqPolymerSystem4D
open EverythingIsALie.Lie MeasureTheory Filter Topology
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Link-Cluster Anchor, Vertex-Touching Sum & Box-Boundary Distance -/

def qcdAnchor (F : LinkClusterZ4) : SiteZ4 := (F.1.sup' F.2.1 fun e => toSiteLex e.2).val

lemma exists_link_base_eq_qcdAnchor (F : LinkClusterZ4) : ∃ e ∈ F.1, e.2 = qcdAnchor F := by
  obtain ⟨e, he, hEq⟩ := Finset.exists_mem_eq_sup' F.2.1 (fun e : LinkZ4 => toSiteLex e.2)
  exact ⟨e, he, by rw [qcdAnchor, hEq]; rfl⟩

lemma qcdAnchor_shift (w : SiteZ4) (F : LinkClusterZ4) :
    qcdAnchor (shiftLinkClusterZ4 w F) = Z2D4Bulk.shiftSiteZ4 w (qcdAnchor F) := by
  apply toSiteLex_injective
  have h1 : ∀ e ∈ (shiftLinkClusterZ4 w F).1, toSiteLex e.2 ≤ toSiteLex (Z2D4Bulk.shiftSiteZ4 w (qcdAnchor F)) := fun e he => by
    rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    change toSiteLex (Z2D4Bulk.shiftSiteZ4 w e₀.2) ≤ _
    rw [toSiteLex_shiftSiteZ4_le_iff]; exact Finset.le_sup' (fun r : LinkZ4 => toSiteLex r.2) he₀
  obtain ⟨e₀, he₀, he₀Eq⟩ := exists_link_base_eq_qcdAnchor F
  have h2 : toSiteLex (Z2D4Bulk.shiftSiteZ4 w (qcdAnchor F)) ≤ toSiteLex (qcdAnchor (shiftLinkClusterZ4 w F)) := by
    have hMem : shiftLinkZ4Emb w e₀ ∈ (shiftLinkClusterZ4 w F).1 := Finset.mem_map_of_mem _ he₀
    have hle := Finset.le_sup' (f := fun r : LinkZ4 => toSiteLex r.2) hMem
    have hEqL : toSiteLex (shiftLinkZ4Emb w e₀).2 = toSiteLex (Z2D4Bulk.shiftSiteZ4 w (qcdAnchor F)) := by
      rw [shiftLinkZ4Emb_apply, he₀Eq]; rfl
    exact hEqL ▸ hle
  exact le_antisymm (Finset.sup'_le (shiftLinkClusterZ4 w F).2.1 _ h1) h2

lemma boxLinkPolymers_mono {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h : Z2D4Bulk.BoxLe lo₁ L₁ lo₂ L₂) :
    boxLinkPolymers lo₁ L₁ ⊆ boxLinkPolymers lo₂ L₂ := fun _ hF =>
  mem_boxLinkPolymers_iff.mpr fun e he => by
    have h1 := (exists_embedLinkZ4_iff lo₁ e).mp (mem_boxLinksZ4_iff.mp (mem_boxLinkPolymers_iff.mp hF he))
    refine mem_boxLinksZ4_iff.mpr ((exists_embedLinkZ4_iff lo₂ e).mpr ⟨fun ρ => ?_, ?_⟩)
    · have := h ρ; have := h1.1 ρ; omega
    · have := h e.1; have := h1.2; omega

lemma map_shift_boxLinkPolymers (w lo : SiteZ4) (L : Fin 4 → ℕ) :
    (boxLinkPolymers lo L).map (shiftLinkClusterZ4 w) = boxLinkPolymers (Z2D4Bulk.shiftSiteZ4 w lo) L := by
  ext F; simp only [Finset.mem_map, mem_boxLinkPolymers_iff]; constructor
  · rintro ⟨F₀, hF₀, rfl⟩ e he; rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    have h1 := (exists_embedLinkZ4_iff lo e₀).mp (mem_boxLinksZ4_iff.mp (hF₀ he₀))
    exact mem_boxLinksZ4_iff.mpr ((exists_embedLinkZ4_iff (Z2D4Bulk.shiftSiteZ4 w lo) _).mpr
      ⟨fun ρ => by have := h1.1 ρ; simp [Z2D4Bulk.shiftSiteZ4, shiftSiteZ4]; omega,
       by have := h1.2; simp [Z2D4Bulk.shiftSiteZ4, shiftSiteZ4]; omega⟩)
  · intro hF; let nw : SiteZ4 := fun ρ => -w ρ
    refine ⟨shiftLinkClusterZ4 nw F, fun e he => ?_, Subtype.ext ?_⟩
    · rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
      have h1 := (exists_embedLinkZ4_iff (Z2D4Bulk.shiftSiteZ4 w lo) e₀).mp (mem_boxLinksZ4_iff.mp (hF he₀))
      exact mem_boxLinksZ4_iff.mpr ((exists_embedLinkZ4_iff lo _).mpr
        ⟨fun ρ => by have := h1.1 ρ; simp [Z2D4Bulk.shiftSiteZ4, shiftSiteZ4, nw] at this ⊢; omega,
         by have := h1.2; simp [Z2D4Bulk.shiftSiteZ4, shiftSiteZ4, nw] at this ⊢; omega⟩)
    · ext e; simp only [shiftLinkClusterZ4_val, Finset.mem_map]
      have hId : ∀ e₀ : LinkZ4, shiftLinkZ4Emb w (shiftLinkZ4Emb nw e₀) = e₀ :=
        fun e₀ => Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4, nw])
      exact ⟨fun ⟨_, ⟨e₀, he₀, rfl⟩, h⟩ => by rw [← h, hId]; exact he₀, fun he => ⟨_, ⟨e, he, rfl⟩, hId e⟩⟩

lemma sum_biUnion_le_nn {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]; linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) fun b _ => hf b]
    linarith

/-- Uniform vertex-touching cluster sum bound for exponential weight `exp(c) / 2^32` (`c ≤ 5`). -/
lemma sum_linkClusters_touching_vertex_le (U : Finset LinkZ4) (v : SiteZ4) {c : ℝ} (hc : c ≤ 5) :
    ∑ F ∈ (linkPolymersIn U).filter (fun F => v ∈ linkVertsZ4 F.1),
      (Real.exp c / (2 : ℝ) ^ 32) ^ F.1.card ≤ 1 := by
  have hq : (2 : ℝ) ^ 17 * (Real.exp c / (2 : ℝ) ^ 32) ≤ 1 / 32 := by
    have hec : Real.exp c ≤ 1024 := by
      have h1 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp c ≤ Real.exp 5 := Real.exp_le_exp.mpr hc
      have h3 : (Real.exp 1) ^ 5 ≤ (4 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_nonneg 1) exp_one_le_four 5
      linarith [show (4 : ℝ) ^ 5 = 1024 by norm_num]
    nlinarith
  have hlink : ∀ e : LinkZ4, ∑ F ∈ (linkPolymersIn U).filter (fun F => e ∈ F.1),
      (Real.exp c / (2 : ℝ) ^ 32) ^ F.1.card ≤ 1 / 8 := fun e => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun F : LinkClusterZ4 => F.1.card) (t := Finset.Icc 1 U.card)
      (fun F hF => Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr F.2.1,
        Finset.card_le_card (mem_linkPolymersIn_iff.mp (Finset.mem_filter.mp hF).1)⟩)]
    have hterm : ∀ m ∈ Finset.Icc 1 U.card,
        ∑ F ∈ ((linkPolymersIn U).filter (fun F => e ∈ F.1)).filter (fun F => F.1.card = m),
          (Real.exp c / (2 : ℝ) ^ 32) ^ F.1.card ≤ 2 * ((2 : ℝ) ^ 17 * (Real.exp c / (2 : ℝ) ^ 32)) ^ m := fun m _ => by
      have hfilt : ((linkPolymersIn U).filter (fun F => e ∈ F.1)).filter (fun F => F.1.card = m) =
          (linkPolymersIn U).filter (fun F => e ∈ F.1 ∧ F.1.card = m) := by ext F; simp [and_assoc]
      rw [hfilt, Finset.sum_congr rfl fun F hF => by rw [(Finset.mem_filter.mp hF).2.2], Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ (2 * ((2 : ℝ) ^ 17) ^ m) * (Real.exp c / (2 : ℝ) ^ 32) ^ m :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_linkClusters_containing_le U e m) (by positivity)
        _ = 2 * ((2 : ℝ) ^ 17 * (Real.exp c / (2 : ℝ) ^ 32)) ^ m := by rw [mul_pow]; ring
    have hgeom : ∑ m ∈ Finset.Icc 1 U.card, ((2 : ℝ) ^ 17 * (Real.exp c / (2 : ℝ) ^ 32)) ^ m ≤
        2 * ((2 : ℝ) ^ 17 * (Real.exp c / (2 : ℝ) ^ 32)) := by
      have h1 := geom_sum_Icc_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 17 * (Real.exp c / (2 : ℝ) ^ 32)) (by linarith) 1 U.card
      rw [pow_one] at h1
      exact h1.trans (by rw [div_le_iff₀ (by linarith)]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 17 * (Real.exp c / (2 : ℝ) ^ 32) by positivity])
    calc _ ≤ ∑ m ∈ Finset.Icc 1 U.card, 2 * ((2 : ℝ) ^ 17 * (Real.exp c / (2 : ℝ) ^ 32)) ^ m := Finset.sum_le_sum hterm
      _ = 2 * ∑ m ∈ Finset.Icc 1 U.card, ((2 : ℝ) ^ 17 * (Real.exp c / (2 : ℝ) ^ 32)) ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (2 * ((2 : ℝ) ^ 17 * (Real.exp c / (2 : ℝ) ^ 32))) := mul_le_mul_of_nonneg_left hgeom zero_le_two
      _ ≤ 1 / 8 := by linarith
  calc ∑ F ∈ (linkPolymersIn U).filter (fun F => v ∈ linkVertsZ4 F.1), (Real.exp c / (2 : ℝ) ^ 32) ^ F.1.card
      ≤ ∑ F ∈ (linkPolymersIn U).filter (fun F => v ∈ linkVertsZ4 F.1),
          ∑ e ∈ siteIncidentLinksZ4 v, if e ∈ F.1 then (Real.exp c / (2 : ℝ) ^ 32) ^ F.1.card else 0 := Finset.sum_le_sum fun F hF => by
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hF).2 with ⟨e₀, he₀F, hve₀⟩
        exact (if_pos he₀F).symm.le.trans (Finset.single_le_sum (f := fun e => if e ∈ F.1 then (Real.exp c / (2 : ℝ) ^ 32) ^ F.1.card else 0)
          (fun e _ => by split_ifs <;> positivity) (mem_siteIncidentLinksZ4_iff.mpr hve₀))
    _ = ∑ e ∈ siteIncidentLinksZ4 v, ∑ F ∈ (linkPolymersIn U).filter (fun F => v ∈ linkVertsZ4 F.1),
          if e ∈ F.1 then (Real.exp c / (2 : ℝ) ^ 32) ^ F.1.card else 0 := Finset.sum_comm
    _ ≤ ∑ e ∈ siteIncidentLinksZ4 v, ∑ F ∈ (linkPolymersIn U).filter (fun F => e ∈ F.1),
          (Real.exp c / (2 : ℝ) ^ 32) ^ F.1.card := Finset.sum_le_sum fun e _ => by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun F hF => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).1, (Finset.mem_filter.mp hF).2⟩)
          fun _ _ _ => by positivity
    _ ≤ ∑ _e ∈ siteIncidentLinksZ4 v, (1 / 8 : ℝ) := Finset.sum_le_sum fun e _ => hlink e
    _ = ((siteIncidentLinksZ4 v).card : ℝ) * (1 / 8 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 8 * (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast card_siteIncidentLinksZ4_le v) (by positivity)
    _ = 1 := by norm_num

lemma qcd_origin_sum_le_one {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ) (U : Finset LinkZ4) :
    ∑ F ∈ lexEq qcdAnchor (linkPolymersIn U) 0,
      |qcdPolymerActivity N Nf β κ F| * Real.exp (aQCD F + bQCD F) ≤ 1 := by
  have hsub : lexEq qcdAnchor (linkPolymersIn U) 0 ⊆ (linkPolymersIn U).filter (fun F => (0 : SiteZ4) ∈ linkVertsZ4 F.1) := fun F hF => by
    have ⟨hFU, hAnc⟩ := Finset.mem_filter.mp hF
    obtain ⟨e, heF, he0⟩ := exists_link_base_eq_qcdAnchor F
    exact Finset.mem_filter.mpr ⟨hFU, Finset.mem_biUnion.mpr ⟨e, heF, by rw [← hAnc, ← he0]; simp [linkEndsZ4]⟩⟩
  calc _ ≤ ∑ F ∈ (linkPolymersIn U).filter (fun F => (0 : SiteZ4) ∈ linkVertsZ4 F.1),
            (Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (Finset.sum_le_sum fun F _ => ?_)
          rw [aQCD, bQCD, show (F.1.card : ℝ) + 2 * (F.1.card : ℝ) = (F.1.card : ℝ) * 3 by ring, Real.exp_nat_mul]
          calc |qcdPolymerActivity N Nf β κ F| * (Real.exp 3) ^ F.1.card
              ≤ (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card * (Real.exp 3) ^ F.1.card :=
                mul_le_mul_of_nonneg_right (abs_qcdPolymerActivity_le hW F) (by positivity)
            _ = (Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card := by rw [← mul_pow, div_mul_eq_mul_div, ← Real.exp_add]; norm_num
    _ ≤ 1 := sum_linkClusters_touching_vertex_le U 0 (by norm_num)

/-! ### 2. Infinite-Volume Free-Energy Density (Pressure) of Coupled 4D Dynamical-Quark QCD -/

def linkDistToBoxBdry (lo : SiteZ4) (L : Fin 4 → ℕ) (e : LinkZ4) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun ρ : Fin 4 =>
    if lo ρ ≤ e.2 ρ ∧ e.2 ρ + (if ρ = e.1 then 1 else 0) ≤ lo ρ + (L ρ : ℤ) then
      min (e.2 ρ - lo ρ).toNat (lo ρ + (L ρ : ℤ) - (e.2 ρ + (if ρ = e.1 then 1 else 0))).toNat
    else 0

def qcdDistToBoxBdry (lo : SiteZ4) (L : Fin 4 → ℕ) (F : LinkClusterZ4) : ℕ :=
  F.1.inf' F.2.1 (linkDistToBoxBdry lo L)

private lemma linkDistToBoxBdry_eq_zero_of_not_mem {lo : SiteZ4} {L : Fin 4 → ℕ} {e : LinkZ4}
    (he : e ∉ boxLinksZ4 lo L) : linkDistToBoxBdry lo L e = 0 := by
  have hnot : ¬ ((∀ ρ : Fin 4, lo ρ ≤ e.2 ρ ∧ e.2 ρ ≤ lo ρ + (L ρ : ℤ)) ∧ e.2 e.1 < lo e.1 + (L e.1 : ℤ)) :=
    fun h => he (mem_boxLinksZ4_iff.mpr ((exists_embedLinkZ4_iff lo e).mpr h))
  have hex : ∃ ρ : Fin 4, ¬ (lo ρ ≤ e.2 ρ ∧ e.2 ρ + (if ρ = e.1 then 1 else 0) ≤ lo ρ + (L ρ : ℤ)) := by
    by_contra hall; push Not at hall; apply hnot; refine ⟨fun ρ => ?_, ?_⟩
    · have := hall ρ; split_ifs at this <;> omega
    · have := hall e.1; simp at this; omega
  rcases hex with ⟨ρ, hρ⟩
  exact Nat.eq_zero_of_le_zero ((Finset.inf'_le (f := fun σ : Fin 4 =>
    if lo σ ≤ e.2 σ ∧ e.2 σ + (if σ = e.1 then 1 else 0) ≤ lo σ + (L σ : ℤ) then
      min (e.2 σ - lo σ).toNat (lo σ + (L σ : ℤ) - (e.2 σ + (if σ = e.1 then 1 else 0))).toNat else 0) (Finset.mem_univ ρ)).trans_eq (if_neg hρ))

private lemma linkDistToBoxBdry_le_add_one_of_share {lo : SiteZ4} {L : Fin 4 → ℕ} {e₁ e₂ : LinkZ4}
    (h : ¬ Disjoint (linkEndsZ4 e₁) (linkEndsZ4 e₂)) :
    linkDistToBoxBdry lo L e₁ ≤ linkDistToBoxBdry lo L e₂ + 1 := by
  rcases Finset.not_disjoint_iff.mp h with ⟨v, hv₁, hv₂⟩
  have hdiff : ∀ ρ : Fin 4, (e₁.2 ρ - e₂.2 ρ).natAbs ≤ 1 ∧
      ((e₁.2 ρ + (if ρ = e₁.1 then 1 else 0)) - (e₂.2 ρ + (if ρ = e₂.1 then 1 else 0))).natAbs ≤ 1 := fun ρ => by
    simp only [linkEndsZ4, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
    have h1 : e₁.2 ρ = v ρ ∨ e₁.2 ρ + (if ρ = e₁.1 then 1 else 0) = v ρ := by
      rcases hv₁ with rfl | rfl; exact Or.inl rfl
      by_cases hρ : ρ = e₁.1 <;> simp [stepZ4, hρ]
    have h2 : e₂.2 ρ = v ρ ∨ e₂.2 ρ + (if ρ = e₂.1 then 1 else 0) = v ρ := by
      rcases hv₂ with rfl | rfl; exact Or.inl rfl
      by_cases hρ : ρ = e₂.1 <;> simp [stepZ4, hρ]
    split_ifs at h1 h2 ⊢ <;> omega
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun ρ : Fin 4 =>
    if lo ρ ≤ e₂.2 ρ ∧ e₂.2 ρ + (if ρ = e₂.1 then 1 else 0) ≤ lo ρ + (L ρ : ℤ) then
      min (e₂.2 ρ - lo ρ).toNat (lo ρ + (L ρ : ℤ) - (e₂.2 ρ + (if ρ = e₂.1 then 1 else 0))).toNat else 0) with ⟨ρ, _, hEq⟩
  have hle : linkDistToBoxBdry lo L e₁ ≤ (if lo ρ ≤ e₁.2 ρ ∧ e₁.2 ρ + (if ρ = e₁.1 then 1 else 0) ≤ lo ρ + (L ρ : ℤ) then
      min (e₁.2 ρ - lo ρ).toNat (lo ρ + (L ρ : ℤ) - (e₁.2 ρ + (if ρ = e₁.1 then 1 else 0))).toNat else 0) :=
    Finset.inf'_le _ (Finset.mem_univ ρ)
  have hd := hdiff ρ; change linkDistToBoxBdry lo L e₂ = _ at hEq
  rw [hEq]; split_ifs at hle ⊢ <;> omega

private lemma linkDistToBoxBdry_le_of_reach (lo : SiteZ4) (L : Fin 4 → ℕ) :
    ∀ (n : ℕ) (U : Finset LinkZ4) {a b : LinkZ4}, U.card = n → a ∈ U →
      Relation.ReflTransGen (linkAdjInZ4 U) a b → linkDistToBoxBdry lo L a ≤ linkDistToBoxBdry lo L b + (n - 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U a b hCard ha hPath; by_cases hba : b = a; (subst hba; omega)
    have hLift : ∀ {c}, Relation.ReflTransGen (linkAdjInZ4 U) a c → c ≠ a →
        ∃ r ∈ U.erase a, ¬ Disjoint (linkEndsZ4 a) (linkEndsZ4 r) ∧ Relation.ReflTransGen (linkAdjInZ4 (U.erase a)) r c := by
      intro c hP; induction hP with
      | refl => intro hne; exact absurd rfl hne
      | @tail x y _ hxy ihP =>
        intro hya; by_cases hxa : x = a
        · subst hxa; exact ⟨y, Finset.mem_erase.mpr ⟨hya, hxy.2.1⟩, hxy.2.2, .refl⟩
        · rcases ihP hxa with ⟨r, hr, har, hrx⟩
          exact ⟨r, hr, har, hrx.tail ⟨Finset.mem_erase.mpr ⟨hxa, hxy.1⟩, Finset.mem_erase.mpr ⟨hya, hxy.2.1⟩, hxy.2.2⟩⟩
    rcases hLift hPath hba with ⟨r, hr, har, hrb⟩
    have hn2 : 2 ≤ n := by have := Finset.card_pos.mpr ⟨r, hr⟩; have := Finset.card_erase_lt_of_mem ha; omega
    have := ih (n - 1) (by omega) (U.erase a) (by rw [Finset.card_erase_of_mem ha, hCard]) hr hrb
    have := linkDistToBoxBdry_le_add_one_of_share (lo := lo) (L := L) har; omega

lemma qcdDistToBoxBdry_eq_zero_of_not_mem {lo : SiteZ4} {L : Fin 4 → ℕ} {F : LinkClusterZ4}
    (hF : F ∉ boxLinkPolymers lo L) : qcdDistToBoxBdry lo L F = 0 := by
  rw [mem_boxLinkPolymers_iff, Finset.not_subset] at hF; rcases hF with ⟨e, heF, heNot⟩
  exact Nat.eq_zero_of_le_zero ((Finset.inf'_le (linkDistToBoxBdry lo L) heF).trans_eq (linkDistToBoxBdry_eq_zero_of_not_mem heNot))

lemma qcdDistToBoxBdry_tri (lo : SiteZ4) (L : Fin 4 → ℕ) {F F' : LinkClusterZ4} (hInc : vertIncompat F F') :
    qcdDistToBoxBdry lo L F ≤ qcdDistToBoxBdry lo L F' + F'.1.card := by
  rcases Finset.not_disjoint_iff.mp hInc with ⟨v, hvF, hvF'⟩
  rcases Finset.mem_biUnion.mp hvF with ⟨e, heF, hve⟩
  rcases Finset.mem_biUnion.mp hvF' with ⟨e', heF', hve'⟩
  rcases Finset.exists_mem_eq_inf' F'.2.1 (linkDistToBoxBdry lo L) with ⟨q', hq', hEq⟩
  have h1 : qcdDistToBoxBdry lo L F ≤ linkDistToBoxBdry lo L e := Finset.inf'_le _ heF
  have h2 := linkDistToBoxBdry_le_add_one_of_share (lo := lo) (L := L) (Finset.not_disjoint_iff.mpr ⟨v, hve, hve'⟩)
  have h3 := linkDistToBoxBdry_le_of_reach lo L F'.1.card F'.1 rfl heF' (F'.2.2 e' heF' q' hq')
  have h4 : 1 ≤ F'.1.card := Finset.card_pos.mpr F'.2.1
  change qcdDistToBoxBdry lo L F' = _ at hEq; omega

lemma qcd_origin_dist_add_card_ge (d : ℕ) {F : LinkClusterZ4} (hAnc : qcdAnchor F = 0) :
    d ≤ qcdDistToBoxBdry (Z2D4Bulk.centeredBox d).lo (Z2D4Bulk.centeredBox d).L F + F.1.card := by
  obtain ⟨e₀, he₀, he₀Eq⟩ := exists_link_base_eq_qcdAnchor F; rw [hAnc] at he₀Eq
  rcases Finset.exists_mem_eq_inf' F.2.1 (linkDistToBoxBdry (Z2D4Bulk.centeredBox d).lo (Z2D4Bulk.centeredBox d).L) with ⟨q, hq, hEq⟩
  have heDist : d - 1 ≤ linkDistToBoxBdry (Z2D4Bulk.centeredBox d).lo (Z2D4Bulk.centeredBox d).L e₀ := by
    rw [linkDistToBoxBdry, Finset.le_inf'_iff]; intro ρ _; have h0 : e₀.2 ρ = 0 := congrFun he₀Eq ρ
    simp only [Z2D4Bulk.centeredBox, h0]; split_ifs <;> omega
  have h3 := linkDistToBoxBdry_le_of_reach (Z2D4Bulk.centeredBox d).lo (Z2D4Bulk.centeredBox d).L F.1.card F.1 rfl he₀ (F.2.2 e₀ he₀ q hq)
  have h4 : 1 ≤ F.1.card := Finset.card_pos.mpr F.2.1
  change qcdDistToBoxBdry _ _ F = _ at hEq; omega

def qcdCenteredIncrement (N Nf : ℕ) (β κ : ℝ) (d : ℕ) : ℝ :=
  localFreeEnergy vertIncompat (qcdPolymerActivity N Nf β κ) qcdAnchor
    (boxLinkPolymers (Z2D4Bulk.centeredBox d).lo (Z2D4Bulk.centeredBox d).L) 0

def qcdPolymerFreeEnergyDensity (N Nf : ℕ) (β κ : ℝ) : ℝ :=
  limUnder atTop (qcdCenteredIncrement N Nf β κ)

/-- Infinite-volume free-energy density (pressure) of coupled 4D dynamical-quark Lattice QCD. -/
def qcdFreeEnergyDensity (N Nf : ℕ) (β κ : ℝ) : ℝ :=
  6 * Real.log (linkPartition N β) + qcdPolymerFreeEnergyDensity N Nf β κ

private lemma qcdLocalFreeEnergy_translate (N Nf : ℕ) (β κ : ℝ) (w lo : SiteZ4) (L : Fin 4 → ℕ) (v : SiteZ4) :
    localFreeEnergy vertIncompat (qcdPolymerActivity N Nf β κ) qcdAnchor (boxLinkPolymers (Z2D4Bulk.shiftSiteZ4 w lo) L) (Z2D4Bulk.shiftSiteZ4 w v) =
      localFreeEnergy vertIncompat (qcdPolymerActivity N Nf β κ) qcdAnchor (boxLinkPolymers lo L) v := by
  unfold localFreeEnergy
  have hLe : lexLe qcdAnchor (boxLinkPolymers (Z2D4Bulk.shiftSiteZ4 w lo) L) (Z2D4Bulk.shiftSiteZ4 w v) =
      (lexLe qcdAnchor (boxLinkPolymers lo L) v).map (shiftLinkClusterZ4 w) := by
    rw [← map_shift_boxLinkPolymers w lo L]; ext F; simp only [lexLe, Finset.mem_filter, Finset.mem_map]; constructor
    · rintro ⟨⟨F₀, hF₀, rfl⟩, hle⟩; exact ⟨F₀, ⟨hF₀, (toSiteLex_shiftSiteZ4_le_iff w _ _).mp (qcdAnchor_shift w F₀ ▸ hle)⟩, rfl⟩
    · rintro ⟨F₀, ⟨hF₀, hle⟩, rfl⟩; exact ⟨⟨F₀, hF₀, rfl⟩, qcdAnchor_shift w F₀ ▸ (toSiteLex_shiftSiteZ4_le_iff w _ _).mpr hle⟩
  have hSdiff : lexLe qcdAnchor (boxLinkPolymers (Z2D4Bulk.shiftSiteZ4 w lo) L) (Z2D4Bulk.shiftSiteZ4 w v) \
        lexEq qcdAnchor (boxLinkPolymers (Z2D4Bulk.shiftSiteZ4 w lo) L) (Z2D4Bulk.shiftSiteZ4 w v) =
      (lexLe qcdAnchor (boxLinkPolymers lo L) v \ lexEq qcdAnchor (boxLinkPolymers lo L) v).map (shiftLinkClusterZ4 w) := by
    rw [hLe, ← map_shift_boxLinkPolymers w lo L]
    ext F; simp only [Finset.mem_sdiff, Finset.mem_map, lexLe, lexEq, Finset.mem_filter]; constructor
    · rintro ⟨⟨F₀, ⟨hF₀, hle⟩, rfl⟩, hNot⟩; exact ⟨F₀, ⟨⟨hF₀, hle⟩, fun hEq => hNot ⟨⟨F₀, hF₀, rfl⟩, by rw [qcdAnchor_shift, hEq.2]⟩⟩, rfl⟩
    · rintro ⟨F₀, ⟨⟨hF₀, hle⟩, hNot⟩, rfl⟩; exact ⟨⟨F₀, ⟨hF₀, hle⟩, rfl⟩, fun h => hNot ⟨hF₀, funext fun ρ => by
        have := congrFun (qcdAnchor_shift w F₀ ▸ h.2) ρ; simp [Z2D4Bulk.shiftSiteZ4] at this; omega⟩⟩
  rw [hSdiff, hLe, polymerZR_map_eq (shiftLinkClusterZ4 w) _ _ _ (vertIncompat_shift_iff w) (qcdPolymerActivity_shift N Nf β κ w),
    polymerZR_map_eq (shiftLinkClusterZ4 w) _ _ _ (vertIncompat_shift_iff w) (qcdPolymerActivity_shift N Nf β κ w)]

private lemma abs_qcdLocalFreeEnergy_le {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (lo : SiteZ4) (L : Fin 4 → ℕ) (v : SiteZ4) :
    |localFreeEnergy vertIncompat (qcdPolymerActivity N Nf β κ) qcdAnchor (boxLinkPolymers lo L) v| ≤ 1 := by
  let w : SiteZ4 := fun ρ => -v ρ; have hv0 : Z2D4Bulk.shiftSiteZ4 w v = 0 := funext fun ρ => by simp [Z2D4Bulk.shiftSiteZ4, w]
  rw [← qcdLocalFreeEnergy_translate N Nf β κ w lo L v, hv0]; unfold localFreeEnergy; rw [abs_neg]
  set Λ := boxLinkPolymers (Z2D4Bulk.shiftSiteZ4 w lo) L
  have hDec := (koteckyPreissDecayCond_qcd_4d hW (boxLinksZ4 (Z2D4Bulk.shiftSiteZ4 w lo) L)).mono (A := lexLe qcdAnchor Λ 0) (Finset.filter_subset _ _)
  have hSub : lexEq qcdAnchor Λ 0 ⊆ lexLe qcdAnchor Λ 0 := fun F hF => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hF).1, by rw [(Finset.mem_filter.mp hF).2]⟩
  calc _ ≤ ∑ F ∈ lexEq qcdAnchor Λ 0, |qcdPolymerActivity N Nf β κ F| * Real.exp (aQCD F) :=
          abs_log_polymerZR_sdiff_ratio_le vertIncompat_refl (fun _ _ => vertIncompat_symm) hDec.toKoteckyPreissCond hSub
    _ ≤ ∑ F ∈ lexEq qcdAnchor Λ 0, |qcdPolymerActivity N Nf β κ F| * Real.exp (aQCD F + bQCD F) :=
          Finset.sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold bQCD; linarith [Nat.cast_nonneg (α := ℝ) F.1.card])) (abs_nonneg _)
    _ ≤ 1 := qcd_origin_sum_le_one hW _

private lemma abs_qcdLocalFreeEnergy_sub_aux (zR : LinkClusterZ4 → ℝ) (Abox Bbox : Finset LinkClusterZ4)
    (d : ℕ) (dist : LinkClusterZ4 → ℕ) (hABbox : Abox ⊆ Bbox)
    (hDecB : KoteckyPreissDecayCond vertIncompat (fun F => (zR F : ℂ)) aQCD bQCD (lexLe qcdAnchor Bbox 0))
    (hSumTB : ∑ F ∈ lexEq qcdAnchor Bbox 0, |zR F| * Real.exp (aQCD F + bQCD F) ≤ 1)
    (hDist0 : ∀ F, F ∉ Abox → dist F = 0)
    (hDistTri : ∀ F F', vertIncompat F F' → dist F ≤ dist F' + F'.1.card)
    (hOrig : ∀ F, qcdAnchor F = 0 → d ≤ dist F + F.1.card) :
    |localFreeEnergy vertIncompat zR qcdAnchor Bbox 0 - localFreeEnergy vertIncompat zR qcdAnchor Abox 0| ≤
      3 * Real.exp 2 * Real.exp (-(d : ℝ)) := by
  set zC : LinkClusterZ4 → ℂ := fun F => (zR F : ℂ)
  set B := lexLe qcdAnchor Bbox 0; set A := lexLe qcdAnchor Abox 0
  set TB := lexEq qcdAnchor Bbox 0; set TA := lexEq qcdAnchor Abox 0; set E := TB \ A
  have hAB : A ⊆ B := fun F hF => Finset.mem_filter.mpr ⟨hABbox (Finset.mem_filter.mp hF).1, (Finset.mem_filter.mp hF).2⟩
  have hTAsubA : TA ⊆ A := fun F hF => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hF).1, by rw [(Finset.mem_filter.mp hF).2]⟩
  have hTBsubB : TB ⊆ B := fun F hF => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hF).1, by rw [(Finset.mem_filter.mp hF).2]⟩
  have hTATB : TA ⊆ TB := fun F hF => Finset.mem_filter.mpr ⟨hABbox (Finset.mem_filter.mp hF).1, (Finset.mem_filter.mp hF).2⟩
  have hUnionT : TA ∪ E = TB := by
    ext F; simp only [Finset.mem_union, E, Finset.mem_sdiff, TA, TB, A, lexEq, lexLe, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun ⟨hA, h0⟩ => ⟨hABbox hA, h0⟩) (fun h => h.1),
      fun ⟨hB, h0⟩ => by by_cases hA : F ∈ Abox; exact Or.inl ⟨hA, h0⟩; exact Or.inr ⟨⟨hB, h0⟩, fun h => hA h.1⟩⟩
  have hDisjT : Disjoint TA E := Finset.disjoint_left.mpr fun F h1 h2 => (Finset.mem_sdiff.mp h2).2 (hTAsubA h1)
  have hEsub : E ⊆ B \ TA := fun F hF => Finset.mem_sdiff.mpr ⟨hTBsubB (Finset.mem_sdiff.mp hF).1, fun hTA => (Finset.mem_sdiff.mp hF).2 (hTAsubA hTA)⟩
  have hKPB := hDecB.toKoteckyPreissCond
  have hSumTBx : ∑ F ∈ TB, |zR F| * Real.exp (aQCD F) ≤ 1 :=
    (Finset.sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold bQCD; linarith [Nat.cast_nonneg (α := ℝ) F.1.card])) (abs_nonneg _)).trans hSumTB
  have hSumTAx : ∑ F ∈ TA, |zR F| * Real.exp (aQCD F) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)).trans hSumTBx
  have hNotAbox : ∀ F ∈ B \ A, F ∉ Abox := fun F hF hAbox => (Finset.mem_sdiff.mp hF).2 (Finset.mem_filter.mpr ⟨hAbox, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hF).1).2⟩)
  have hPiece1 : ‖polymerZ vertIncompat zC (B \ TB) / polymerZ vertIncompat zC B - polymerZ vertIncompat zC (B \ TA) / polymerZ vertIncompat zC B‖ ≤
      Real.exp 1 * Real.exp (-(d : ℝ)) := by
    have hEq : B \ TB = (B \ TA) \ E := by
      rw [← hUnionT]; ext F; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩⟩
    have hneBTA := polymerZ_ne_zero vertIncompat_refl (fun _ _ => vertIncompat_symm) (hKPB.mono (A := B \ TA) Finset.sdiff_subset)
    set zBTB := polymerZ vertIncompat zC (B \ TB); set zBTA := polymerZ vertIncompat zC (B \ TA); set zB := polymerZ vertIncompat zC B
    rw [show zBTB / zB - zBTA / zB = (zBTA / zB) * (zBTB / zBTA - 1) by field_simp [hneBTA], norm_mul,
      show zBTB = polymerZ vertIncompat zC ((B \ TA) \ E) by simp only [zBTB, hEq]]
    have hR1 := polymerZ_sdiff_ratio_le vertIncompat_refl (fun _ _ => vertIncompat_symm) hKPB (hTAsubA.trans hAB)
    have hR2 := (polymerZ_sdiff_ratio_sub_one_le vertIncompat_refl (fun _ _ => vertIncompat_symm) (hKPB.mono (A := B \ TA) Finset.sdiff_subset) hEsub).trans (exp_sub_one_le_mul_exp_real _)
    have hNorm : ∀ U : Finset LinkClusterZ4, ∑ F ∈ U, ‖zC F‖ * Real.exp (aQCD F) = ∑ F ∈ U, |zR F| * Real.exp (aQCD F) :=
      fun U => Finset.sum_congr rfl fun F _ => by simp only [zC, Complex.norm_real, Real.norm_eq_abs]
    rw [hNorm] at hR1 hR2
    have hSumE : ∑ F ∈ E, |zR F| * Real.exp (aQCD F) ≤ Real.exp (-(d : ℝ)) := by
      calc _ ≤ Real.exp (-(d : ℝ)) * ∑ F ∈ E, |zR F| * Real.exp (aQCD F + bQCD F) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun F hF => ?_
            have hZero := hDist0 F (hNotAbox F (Finset.mem_sdiff.mpr ⟨hTBsubB (Finset.mem_sdiff.mp hF).1, (Finset.mem_sdiff.mp hF).2⟩))
            have hCardGe : d ≤ F.1.card := by have := hOrig F (Finset.mem_filter.mp (Finset.mem_sdiff.mp hF).1).2; omega
            have hExpLe : Real.exp (aQCD F) ≤ Real.exp (-(d : ℝ)) * Real.exp (aQCD F + bQCD F) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; unfold bQCD
              have hdR : (d : ℝ) ≤ (F.1.card : ℝ) := by exact_mod_cast hCardGe
              linarith
            exact (mul_le_mul_of_nonneg_left hExpLe (abs_nonneg _)).trans_eq (by ring)
        _ ≤ Real.exp (-(d : ℝ)) * ∑ F ∈ TB, |zR F| * Real.exp (aQCD F + bQCD F) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ Real.exp (-(d : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ))]
    have hExpTB : Real.exp (∑ F ∈ TA, |zR F| * Real.exp (aQCD F)) * Real.exp (∑ F ∈ E, |zR F| * Real.exp (aQCD F)) ≤ Real.exp 1 := by
      rw [← Real.exp_add, ← Finset.sum_union hDisjT, hUnionT]; exact Real.exp_le_exp.mpr hSumTBx
    have hProd := mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)
    calc _ ≤ (∑ F ∈ E, |zR F| * Real.exp (aQCD F)) * (Real.exp (∑ F ∈ TA, |zR F| * Real.exp (aQCD F)) * Real.exp (∑ F ∈ E, |zR F| * Real.exp (aQCD F))) := by linarith [hProd]
      _ ≤ Real.exp (-(d : ℝ)) * Real.exp 1 := mul_le_mul hSumE hExpTB (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = Real.exp 1 * Real.exp (-(d : ℝ)) := by ring
  have hPiece2 : ‖polymerZ vertIncompat zC (B \ TA) / polymerZ vertIncompat zC B - polymerZ vertIncompat zC (A \ TA) / polymerZ vertIncompat zC A‖ ≤
      2 * Real.exp 1 * Real.exp (-(d : ℝ)) := by
    have hM := polymerRatio_diff_le_metric vertIncompat_refl (fun _ _ => vertIncompat_symm) (size := fun F => F.1.card)
      (dist := dist) (δ := 1) (by norm_num) hAB hTAsubA hDecB
      (fun F _ => Finset.card_pos.mpr F.2.1) (fun F _ => by unfold aQCD bQCD; linarith)
      (fun F hF => hDist0 F (hNotAbox F hF)) (fun _ _ _ _ hInc => hDistTri _ _ hInc)
    have hSumW : ∑ F ∈ TA, ‖zC F‖ * Real.exp (aQCD F) * (1 + aQCD F) * Real.exp (-(1 : ℝ) * (dist F : ℝ)) ≤ Real.exp (-(d : ℝ)) := by
      calc _ ≤ Real.exp (-(d : ℝ)) * ∑ F ∈ TA, |zR F| * Real.exp (aQCD F + bQCD F) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun F hF => ?_
            have hD := hOrig F (Finset.mem_filter.mp hF).2
            have h1 : (1 + aQCD F) * Real.exp (-(1 : ℝ) * (dist F : ℝ)) ≤ Real.exp (-(d : ℝ)) * Real.exp (bQCD F) := by
              have hle : aQCD F + -(1 : ℝ) * (dist F : ℝ) ≤ -(d : ℝ) + bQCD F := by
                unfold aQCD bQCD
                have hdR : (d : ℝ) ≤ (dist F : ℝ) + (F.1.card : ℝ) := by exact_mod_cast hD
                linarith
              exact (((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (aQCD F)] : 1 + aQCD F ≤ Real.exp (aQCD F)) (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr hle)).trans_eq (Real.exp_add _ _)
            calc _ = |zR F| * Real.exp (aQCD F) * ((1 + aQCD F) * Real.exp (-(1 : ℝ) * (dist F : ℝ))) := by simp only [zC, Complex.norm_real, Real.norm_eq_abs]; ring
              _ ≤ |zR F| * Real.exp (aQCD F) * (Real.exp (-(d : ℝ)) * Real.exp (bQCD F)) := mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
              _ = Real.exp (-(d : ℝ)) * (|zR F| * Real.exp (aQCD F + bQCD F)) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp (-(d : ℝ)) * ∑ F ∈ TB, |zR F| * Real.exp (aQCD F + bQCD F) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ Real.exp (-(d : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ))]
    have hExpTA : Real.exp (∑ F ∈ TA, ‖zC F‖ * Real.exp (aQCD F)) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by simpa only [zC, Complex.norm_real, Real.norm_eq_abs] using hSumTAx)
    calc _ ≤ 2 * Real.exp (-(d : ℝ)) * Real.exp 1 := hM.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSumW (by norm_num)) hExpTA (Real.exp_nonneg _) (by positivity))
      _ = 2 * Real.exp 1 * Real.exp (-(d : ℝ)) := by ring
  set rB : ℝ := polymerZR vertIncompat zR (B \ TB) / polymerZR vertIncompat zR B
  set rA : ℝ := polymerZR vertIncompat zR (A \ TA) / polymerZR vertIncompat zR A
  have hDiffR : |rB - rA| ≤ 3 * Real.exp 1 * Real.exp (-(d : ℝ)) := by
    have hZ : ∀ U : Finset LinkClusterZ4, ((polymerZR vertIncompat zR U : ℝ) : ℂ) = polymerZ vertIncompat zC U := fun U => polymerZR_ofReal zR U
    have hC : |rB - rA| = ‖polymerZ vertIncompat zC (B \ TB) / polymerZ vertIncompat zC B - polymerZ vertIncompat zC (A \ TA) / polymerZ vertIncompat zC A‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div, hZ, hZ, hZ, hZ]
    rw [hC]; set x := polymerZ vertIncompat zC (B \ TB) / polymerZ vertIncompat zC B
    set y := polymerZ vertIncompat zC (B \ TA) / polymerZ vertIncompat zC B; set w := polymerZ vertIncompat zC (A \ TA) / polymerZ vertIncompat zC A
    have hTri : ‖x - w‖ ≤ ‖x - y‖ + ‖y - w‖ := by rw [show x - w = (x - y) + (y - w) by ring]; exact norm_add_le _ _
    linarith
  have hrB_lo : Real.exp (-1) ≤ rB := (Real.exp_le_exp.mpr (neg_le_neg hSumTBx)).trans (polymerZR_sdiff_ratio_bounds vertIncompat_refl (fun _ _ => vertIncompat_symm) hKPB hTBsubB).1
  have hrA_lo : Real.exp (-1) ≤ rA := (Real.exp_le_exp.mpr (neg_le_neg hSumTAx)).trans (polymerZR_sdiff_ratio_bounds vertIncompat_refl (fun _ _ => vertIncompat_symm) (hKPB.mono hAB) hTAsubA).1
  have hGoalEq : |localFreeEnergy vertIncompat zR qcdAnchor Bbox 0 - localFreeEnergy vertIncompat zR qcdAnchor Abox 0| = |Real.log rB - Real.log rA| := by
    unfold localFreeEnergy; rw [← abs_neg]; congr 1; ring
  rw [hGoalEq]
  calc |Real.log rB - Real.log rA| ≤ |rB - rA| / Real.exp (-1) := abs_log_sub_log_le (Real.exp_pos (-1)) hrB_lo hrA_lo
    _ = |rB - rA| * Real.exp 1 := by rw [Real.exp_neg, div_inv_eq_mul]
    _ ≤ (3 * Real.exp 1 * Real.exp (-(d : ℝ))) * Real.exp 1 := mul_le_mul_of_nonneg_right hDiffR (Real.exp_nonneg _)
    _ = 3 * Real.exp 2 * Real.exp (-(d : ℝ)) := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring

private lemma abs_qcdLocalFreeEnergy_sub_centered_le {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    {d : ℕ} {lo : SiteZ4} {L : Fin 4 → ℕ} (hSub : Z2D4Bulk.BoxLe (Z2D4Bulk.centeredBox d).lo (Z2D4Bulk.centeredBox d).L lo L) :
    |localFreeEnergy vertIncompat (qcdPolymerActivity N Nf β κ) qcdAnchor (boxLinkPolymers lo L) 0 - qcdCenteredIncrement N Nf β κ d| ≤
      3 * Real.exp 2 * Real.exp (-(d : ℝ)) :=
  abs_qcdLocalFreeEnergy_sub_aux (qcdPolymerActivity N Nf β κ)
    (boxLinkPolymers (Z2D4Bulk.centeredBox d).lo (Z2D4Bulk.centeredBox d).L) (boxLinkPolymers lo L)
    d (qcdDistToBoxBdry (Z2D4Bulk.centeredBox d).lo (Z2D4Bulk.centeredBox d).L) (boxLinkPolymers_mono hSub)
    ((koteckyPreissDecayCond_qcd_4d hW (boxLinksZ4 lo L)).mono (A := lexLe qcdAnchor (boxLinkPolymers lo L) 0) (Finset.filter_subset _ _))
    (qcd_origin_sum_le_one hW (boxLinksZ4 lo L))
    (fun _ hF => qcdDistToBoxBdry_eq_zero_of_not_mem hF)
    (fun _ _ hInc => qcdDistToBoxBdry_tri _ _ hInc)
    (fun _ hAnc => qcd_origin_dist_add_card_ge d hAnc)

private lemma tendsto_qcdCenteredIncrement {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ) :
    Tendsto (qcdCenteredIncrement N Nf β κ) atTop (nhds (qcdPolymerFreeEnergyDensity N Nf β κ)) ∧
      |qcdPolymerFreeEnergyDensity N Nf β κ| ≤ 1 ∧
      ∀ d : ℕ, |qcdCenteredIncrement N Nf β κ d - qcdPolymerFreeEnergyDensity N Nf β κ| ≤ 3 * Real.exp 2 * Real.exp (-(d : ℝ)) := by
  have hDiff : ∀ {d m : ℕ}, d ≤ m → |qcdCenteredIncrement N Nf β κ m - qcdCenteredIncrement N Nf β κ d| ≤ 3 * Real.exp 2 * Real.exp (-(d : ℝ)) :=
    fun hdm => abs_qcdLocalFreeEnergy_sub_centered_le hW (fun _ => by simp [Z2D4Bulk.centeredBox]; omega)
  have hExp0 : Tendsto (fun d : ℕ => 3 * Real.exp 2 * Real.exp (-(d : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun d : ℕ => Real.exp (-(d : ℝ))) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le) (inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]))).congr
        fun d => by rw [inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
    simpa only [mul_zero] using h1.const_mul (3 * Real.exp 2)
  have hCauchy : CauchySeq (qcdCenteredIncrement N Nf β κ) := by
    rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨K, hK⟩ := ((tendsto_order.mp hExp0).2 ε hε).exists
    refine ⟨K, fun m hm n hn => ?_⟩; rw [Real.dist_eq]
    rcases le_total n m with hnm | hmn
    · exact lt_of_le_of_lt ((hDiff hnm).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast (show -(n : ℤ) ≤ -(K : ℤ) by omega))) (by positivity))) hK
    · rw [abs_sub_comm]; exact lt_of_le_of_lt ((hDiff hmn).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast (show -(m : ℤ) ≤ -(K : ℤ) by omega))) (by positivity))) hK
  obtain ⟨Linf, hLim⟩ := cauchySeq_tendsto_of_complete hCauchy; rw [show qcdPolymerFreeEnergyDensity N Nf β κ = Linf from hLim.limUnder_eq]
  refine ⟨hLim, le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hLim) (Filter.Eventually.of_forall fun n => abs_qcdLocalFreeEnergy_le hW _ _ 0), fun d => ?_⟩
  rw [abs_sub_comm]; exact le_of_tendsto ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hLim) (Filter.eventually_atTop.mpr ⟨d, fun m hm => hDiff hm⟩)

/-- **Infinite-Volume Free-Energy Density (Pressure) of Coupled 4D Dynamical-Quark Lattice QCD:**
For ALL `N ≥ 2, N_f ≥ 1`, any `(β, κ)` in `InCoupledQCDWindow N Nf β κ`, and ANY growing sequence
of 4D boxes `LSeq : ℕ → Fin 4 → ℕ`, `(1 / ∏ ρ, LSeq k ρ) * log Z_QCD(LSeq k, β, κ, N_f)` converges
to the shape-independent infinite-volume pressure `qcdFreeEnergyDensity N Nf β κ`. -/
theorem tendsto_qcd_4d_freeEnergyDensity {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (LSeq : ℕ → Fin 4 → ℕ) (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => Real.log (qcdPartitionFnCoupled N (LSeq k) β κ Nf) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (nhds (qcdFreeEnergyDensity N Nf β κ)) := by
  have hDens := tendsto_qcdCenteredIncrement hW
  have hBoxErr : ∀ (L : Fin 4 → ℕ) (d : ℕ),
      |Real.log (polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (boxLinkPolymers 0 L)) / ((boxSites L).card : ℝ) -
        qcdPolymerFreeEnergyDensity N Nf β κ| ≤
        6 * Real.exp 2 * Real.exp (-(d : ℝ)) + 2 * ∑ ρ : Fin 4, (2 * (d : ℝ)) / ((L ρ + 1 : ℕ) : ℝ) := fun L d => by
    have hAnc : ∀ F ∈ boxLinkPolymers 0 L, qcdAnchor F ∈ boxSites L := fun F hF => by
      obtain ⟨e, heF, heEq⟩ := exists_link_base_eq_qcdAnchor F; rw [← heEq, mem_boxSites_iff]
      exact fun ρ => ((exists_embedLinkZ4_iff 0 e).mp (mem_boxLinksZ4_iff.mp (mem_boxLinkPolymers_iff.mp hF heF))).1 ρ |> fun h => by simpa using h
    have hTele := log_polymerZR_eq_sum_localFreeEnergy vertIncompat_refl (fun _ _ => vertIncompat_symm) qcdAnchor (boxSites L) (boxLinkPolymers 0 L)
      (koteckyPreissDecayCond_qcd_4d hW (boxLinksZ4 0 L)).toKoteckyPreissCond hAnc
    have hBoxPos : (0 : ℝ) < ((boxSites L).card : ℝ) := by rw [card_boxSites]; positivity
    rw [show Real.log (polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (boxLinkPolymers 0 L)) / ((boxSites L).card : ℝ) - qcdPolymerFreeEnergyDensity N Nf β κ =
        (∑ v ∈ boxSites L, (localFreeEnergy vertIncompat (qcdPolymerActivity N Nf β κ) qcdAnchor (boxLinkPolymers 0 L) v - qcdPolymerFreeEnergyDensity N Nf β κ)) / ((boxSites L).card : ℝ) by
      rw [hTele, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hBoxPos.ne'],
      abs_div, abs_of_pos hBoxPos, div_le_iff₀ hBoxPos]
    have hUnion : interiorSites L d ∪ boundarySites L d = boxSites L := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hInt : ∑ v ∈ interiorSites L d, |localFreeEnergy vertIncompat (qcdPolymerActivity N Nf β κ) qcdAnchor (boxLinkPolymers 0 L) v - qcdPolymerFreeEnergyDensity N Nf β κ| ≤
        ((interiorSites L d).card : ℝ) * (6 * Real.exp 2 * Real.exp (-(d : ℝ))) := by
      refine (Finset.sum_le_sum fun v hv => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      let w : SiteZ4 := fun ρ => -v ρ; have hv0 : Z2D4Bulk.shiftSiteZ4 w v = 0 := funext fun ρ => by simp [Z2D4Bulk.shiftSiteZ4, w]
      have hBox : Z2D4Bulk.BoxLe (Z2D4Bulk.centeredBox d).lo (Z2D4Bulk.centeredBox d).L (Z2D4Bulk.shiftSiteZ4 w 0) L := fun ρ => by
        have := (Finset.mem_filter.mp hv).2 ρ; simp [Z2D4Bulk.centeredBox, Z2D4Bulk.shiftSiteZ4, w]; omega
      rw [← qcdLocalFreeEnergy_translate N Nf β κ w 0 L v, hv0]
      have h1 := abs_qcdLocalFreeEnergy_sub_centered_le hW hBox; have h2 := hDens.2.2 d
      exact (show |localFreeEnergy vertIncompat (qcdPolymerActivity N Nf β κ) qcdAnchor (boxLinkPolymers (Z2D4Bulk.shiftSiteZ4 w 0) L) 0 - qcdPolymerFreeEnergyDensity N Nf β κ| =
        |(localFreeEnergy vertIncompat (qcdPolymerActivity N Nf β κ) qcdAnchor (boxLinkPolymers (Z2D4Bulk.shiftSiteZ4 w 0) L) 0 - qcdCenteredIncrement N Nf β κ d) +
         (qcdCenteredIncrement N Nf β κ d - qcdPolymerFreeEnergyDensity N Nf β κ)| by ring_nf) ▸ (abs_add_le _ _).trans (by linarith)
    have hBdry : ∑ v ∈ boundarySites L d, |localFreeEnergy vertIncompat (qcdPolymerActivity N Nf β κ) qcdAnchor (boxLinkPolymers 0 L) v - qcdPolymerFreeEnergyDensity N Nf β κ| ≤
        ((boundarySites L d).card : ℝ) * 2 :=
      (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => (abs_sub _ _).trans (by linarith [abs_qcdLocalFreeEnergy_le hW 0 L v, hDens.2.1])).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hIntCard : ((interiorSites L d).card : ℝ) ≤ ((boxSites L).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hBdryFrac := (div_le_iff₀ hBoxPos).mp (card_boundarySites_div_le L d)
    calc _ ≤ ∑ v ∈ boxSites L, |localFreeEnergy vertIncompat (qcdPolymerActivity N Nf β κ) qcdAnchor (boxLinkPolymers 0 L) v - qcdPolymerFreeEnergyDensity N Nf β κ| := Finset.abs_sum_le_sum_abs _ _
      _ = (∑ v ∈ interiorSites L d, _) + (∑ v ∈ boundarySites L d, _) := by rw [← hUnion, Finset.sum_union disjoint_sdiff_self_right]
      _ ≤ ((interiorSites L d).card : ℝ) * (6 * Real.exp 2 * Real.exp (-(d : ℝ))) + ((boundarySites L d).card : ℝ) * 2 := add_le_add hInt hBdry
      _ ≤ ((boxSites L).card : ℝ) * (6 * Real.exp 2 * Real.exp (-(d : ℝ))) + ((∑ ρ : Fin 4, (2 * (d : ℝ)) / ((L ρ + 1 : ℕ) : ℝ)) * ((boxSites L).card : ℝ)) * 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hIntCard (by positivity)) (mul_le_mul_of_nonneg_right hBdryFrac (by positivity))
      _ = _ := by ring
  have hPolySites : Tendsto (fun k => Real.log (polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (boxLinkPolymers 0 (LSeq k))) / ((boxSites (LSeq k)).card : ℝ))
      atTop (nhds (qcdPolymerFreeEnergyDensity N Nf β κ)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hExp0 : Tendsto (fun d : ℕ => 6 * Real.exp 2 * Real.exp (-(d : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun d : ℕ => Real.exp (-(d : ℝ))) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le) (inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]))).congr
          fun d => by rw [inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
      simpa only [mul_zero] using h1.const_mul (6 * Real.exp 2)
    obtain ⟨d, hd⟩ := ((tendsto_order.mp hExp0).2 (ε / 2) (half_pos hε)).exists
    have hBdry0 : Tendsto (fun k => 2 * ∑ ρ : Fin 4, (2 * (d : ℝ)) / ((LSeq k ρ + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have hTerm : ∀ ρ : Fin 4, Tendsto (fun k => (2 * (d : ℝ)) / ((LSeq k ρ + 1 : ℕ) : ℝ)) atTop (nhds 0) := fun ρ =>
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp (hGrow ρ)))
      simpa only [Finset.sum_const_zero, mul_zero] using (tendsto_finsetSum _ fun ρ _ => hTerm ρ).const_mul 2
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hBdry0).2 (ε / 2) (half_pos hε))
    exact ⟨K, fun k hk => by rw [Real.dist_eq]; exact lt_of_le_of_lt (hBoxErr (LSeq k) d) ((add_lt_add hd (hK k hk)).trans_eq (add_halves ε))⟩
  have hRatio : Tendsto (fun k => ((boxSites (LSeq k)).card : ℝ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (nhds 1) := by
    have hCoord : ∀ ρ : Fin 4, Tendsto (fun k => ((LSeq k ρ + 1 : ℕ) : ℝ) / (LSeq k ρ : ℝ)) atTop (nhds 1) := fun ρ => by
      have h1 : Tendsto (fun k => (1 : ℝ) + (1 : ℝ) / (LSeq k ρ : ℝ)) atTop (nhds 1) := by
        simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp (hGrow ρ)))
      refine h1.congr' ?_; filter_upwards [(tendsto_atTop.mp (hGrow ρ)) 1] with k hk
      have hpos : (LSeq k ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hpos]
    simpa only [Finset.prod_const_one, card_boxSites, Nat.cast_prod, Finset.prod_div_distrib] using tendsto_finsetProd _ fun ρ _ => hCoord ρ
  have hPolyVol : Tendsto (fun k => Real.log (polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (boxLinkPolymers 0 (LSeq k))) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (nhds (qcdPolymerFreeEnergyDensity N Nf β κ)) := by
    have hMul := hPolySites.mul hRatio; rw [mul_one] at hMul
    refine hMul.congr' (Filter.Eventually.of_forall fun k => by
      dsimp only; have hBoxNe : ((boxSites (LSeq k)).card : ℝ) ≠ 0 := by rw [card_boxSites]; positivity
      field_simp [hBoxNe])
  have hPlaq := (tendsto_card_plaq4D_div_volume LSeq hGrow).mul_const (Real.log (linkPartition N β))
  have hTot := hPlaq.add hPolyVol
  refine hTot.congr' (Filter.Eventually.of_forall fun k => ?_)
  dsimp only; rw [qcdPartitionFnCoupled_eq_polymerZR N Nf (LSeq k) 0 β hW.2.2.1]
  have hZ1 : 0 < (linkPartition N β) ^ Fintype.card (Z2D4.Plaq4D (LSeq k)) := pow_pos (linkPartition_pos N β) _
  have hZ2 : 0 < polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (boxLinkPolymers 0 (LSeq k)) :=
    (polymerZR_pos_and_erase_bounds vertIncompat_refl (fun _ _ => vertIncompat_symm)
      (koteckyPreissDecayCond_qcd_4d hW (boxLinksZ4 0 (LSeq k))).toKoteckyPreissCond _ Finset.Subset.rfl).1
  rw [Real.log_mul hZ1.ne' hZ2.ne', Real.log_pow, add_div, mul_div_right_comm]

end

end EverythingIsALie.LatticeGauge.WilsonFermions4D
