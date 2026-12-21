/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.QCDCorrelations
import EverythingIsALie.LatticeGauge.LatticeQCD.LoopScreening

/-!
# Concrete `(0, 3)` Rectangular Cycle, Leading Quark-Loop Weight & `ℤ_N`-Center Vanishing

Constructs the concrete `(0, 3)` rectangular `SimpleCycleZ4` (`rectCycleZ4`) of perimeter
`2 * (R + T)` (`2 ≤ R, 2 ≤ T`) and establishes the exact geometric and group-theoretic inputs
needed for dynamical quark-loop screening and string breaking in coupled 4D Lattice QCD:
1. Absence of interior plaquettes (`no_plaq_subset_rectCycleZ4`) and collapse of
   `qcdClusterIntegrand` on `rectClusterZ4` to the pure quark-loop perturbation
   (`qcdClusterIntegrand_rectClusterZ4`).
2. Exact leading Wilson-quark loop weight `+N_f (2 κ)^{2(R+T)} Re Tr(W_{R×T})` with
   `O((16 |κ|)^{4(R+T)})` remainder (`abs_quarkLoopLogWeight_rect_sub_leading_le`).
3. Single-link `ℤ_N`-center flip vanishing (`integral_wilsonLoop_prod_eq_zero_of_missing_edge`)
   and Haar-measure reduction for rectangular Wilson-loop observables
   (`integral_rectLoopHol4D_eq_haar`).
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
open EverythingIsALie.Lie MeasureTheory
open EverythingIsALie.LatticeGauge.SU2D4Coupled (site03 rectLink0 rectLink3 rectLoopEdges4D)
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Concrete `(0, 3)` Rectangle `rectCycleZ4` & Collapse of `qcdClusterIntegrand` -/

private def rectSiteZ4 (R T : ℕ) (y₀ z₀ : ℤ) (k : Fin (2 * (R + T))) : SiteZ4
  | ⟨0, _⟩ => if k.1 < R then (k.1 : ℤ) else if k.1 < R + T then (R : ℤ)
              else if k.1 < 2 * R + T then ((2 * R + T - k.1 : ℕ) : ℤ) else 0
  | ⟨1, _⟩ => y₀
  | ⟨2, _⟩ => z₀
  | ⟨3, _⟩ => if k.1 < R then 0 else if k.1 < R + T then ((k.1 - R : ℕ) : ℤ)
              else if k.1 < 2 * R + T then (T : ℤ) else ((2 * (R + T) - k.1 : ℕ) : ℤ)

private def rectDirZ4 (R T : ℕ) (k : Fin (2 * (R + T))) : DirStep :=
  if k.1 < R then (0, false) else if k.1 < R + T then (3, false)
  else if k.1 < 2 * R + T then (0, true) else (3, true)

private lemma stepLinkZ4_eq_iff {x y : SiteZ4} {d₁ d₂ : DirStep}
    (h : stepLinkZ4 x d₁ = stepLinkZ4 y d₂) :
    (x = y ∧ d₁ = d₂) ∨ (x = stepDirZ4 y d₂ ∧ d₁ = revDir d₂) := by
  have h1 : x ∈ linkEndsZ4 (stepLinkZ4 y d₂) := h ▸ (mem_linkEndsZ4_stepLinkZ4 x d₁).1
  have h2 : stepDirZ4 x d₁ ∈ linkEndsZ4 (stepLinkZ4 y d₂) := h ▸ (mem_linkEndsZ4_stepLinkZ4 x d₁).2
  have hend : ∀ z d, linkEndsZ4 (stepLinkZ4 z d) = {z, stepDirZ4 z d} := fun z ⟨μ, b⟩ => by
    cases b; simp [stepLinkZ4, stepDirZ4, linkEndsZ4]
    have hs : stepZ4 (unstepZ4 z μ) μ = z := funext fun ρ => by by_cases hρ : ρ = μ <;> simp [stepZ4, unstepZ4, hρ]
    ext w; simp [stepLinkZ4, stepDirZ4, linkEndsZ4, hs, or_comm]
  rw [hend] at h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have hne : stepDirZ4 x d₁ ≠ x := fun heq => by rcases d₁ with ⟨μ, b⟩; have := congrFun heq μ; cases b <;> simp [stepDirZ4, stepZ4, unstepZ4] at this
  have hdir : ∀ z d a, stepDirZ4 z d = stepDirZ4 z a → d = a := fun z ⟨μ₁, b₁⟩ ⟨μ₂, b₂⟩ heq => by
    by_cases hμ : μ₁ = μ₂
    · subst hμ; have h0 := congrFun heq μ₁; cases b₁ <;> cases b₂ <;> simp [stepDirZ4, stepZ4, unstepZ4] at h0 ⊢ <;> omega
    · exfalso; have h0 := congrFun heq μ₁; cases b₁ <;> cases b₂ <;> simp [stepDirZ4, stepZ4, unstepZ4, hμ] at h0
  rcases h1 with rfl | rfl
  · left; exact ⟨rfl, hdir x d₁ d₂ (h2.resolve_left hne)⟩
  · right; refine ⟨rfl, hdir (stepDirZ4 y d₂) d₁ (revDir d₂) ?_⟩
    rw [stepDirZ4_revDir]; exact h2.resolve_right hne

private lemma rect_step_fwd {R T : ℕ} (hR : 2 ≤ R) (hT : 2 ≤ T) (y₀ z₀ : ℤ) (i : Fin (2 * (R + T))) :
    stepDirZ4 (rectSiteZ4 R T y₀ z₀ i) (rectDirZ4 R T i) =
      rectSiteZ4 R T y₀ z₀ ⟨(i.1 + 1) % (2 * (R + T)), Nat.mod_lt _ (by omega)⟩ := by
  have hi := i.2
  by_cases h1 : i.1 < R
  · have hm : (i.1 + 1) % (2 * (R + T)) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    funext ρ; fin_cases ρ <;> simp [rectDirZ4, h1, stepDirZ4, stepZ4, rectSiteZ4, hm] <;> split_ifs <;> omega
  · by_cases h2 : i.1 < R + T
    · have hm : (i.1 + 1) % (2 * (R + T)) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      funext ρ; fin_cases ρ <;> simp [rectDirZ4, h1, h2, stepDirZ4, stepZ4, rectSiteZ4, hm] <;> split_ifs <;> omega
    · by_cases h3 : i.1 < 2 * R + T
      · have hm : (i.1 + 1) % (2 * (R + T)) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        funext ρ; fin_cases ρ <;> simp [rectDirZ4, h1, h2, h3, stepDirZ4, unstepZ4, rectSiteZ4, hm] <;> split_ifs <;> omega
      · by_cases h4 : i.1 + 1 < 2 * (R + T)
        · have hm : (i.1 + 1) % (2 * (R + T)) = i.1 + 1 := Nat.mod_eq_of_lt h4
          funext ρ; fin_cases ρ <;> simp [rectDirZ4, h1, h2, h3, stepDirZ4, unstepZ4, rectSiteZ4, hm] <;> split_ifs <;> omega
        · have hm : (i.1 + 1) % (2 * (R + T)) = 0 := by rw [show i.1 + 1 = 2 * (R + T) by omega, Nat.mod_self]
          funext ρ; fin_cases ρ <;> (simp [rectDirZ4, h1, h2, h3, stepDirZ4, unstepZ4, rectSiteZ4, hm, show 0 < R by omega]; try omega)

/-- Concrete `(0, 3)` rectangular `SimpleCycleZ4` of perimeter `2 * (R + T)` (`2 ≤ R, 2 ≤ T`). -/
def rectCycleZ4 {R T : ℕ} (hR : 2 ≤ R) (hT : 2 ≤ T) (y₀ z₀ : ℤ) : SimpleCycleZ4 (2 * (R + T)) where
  hP := by omega
  vert := rectSiteZ4 R T y₀ z₀
  vert_inj := fun i j hij => Fin.ext (by
    have h0 := congrFun hij 0; have h3 := congrFun hij 3; have hi := i.2; have hj := j.2
    simp only [rectSiteZ4] at h0 h3; split_ifs at h0 h3 <;> omega)
  fwdDir := rectDirZ4 R T
  step_fwd := rect_step_fwd hR hT y₀ z₀
  edges := Finset.univ.image (fun i : Fin (2 * (R + T)) => stepLinkZ4 (rectSiteZ4 R T y₀ z₀ i) (rectDirZ4 R T i))
  edges_eq := rfl
  deg_two := fun i d hd => by
    have hP0 : 0 < 2 * (R + T) := by omega
    have hinj : Function.Injective (rectSiteZ4 R T y₀ z₀) := fun a b hab => Fin.ext (by
      have h0 := congrFun hab 0; have h3 := congrFun hab 3; have ha := a.2; have hb := b.2
      simp only [rectSiteZ4] at h0 h3; split_ifs at h0 h3 <;> omega)
    rcases Finset.mem_image.mp hd with ⟨j, _, hj⟩
    rcases stepLinkZ4_eq_iff hj.symm with ⟨hx, hdEq⟩ | ⟨hx, hdEq⟩
    · left; rw [hinj hx]; exact hdEq
    · right; rw [rect_step_fwd hR hT y₀ z₀ j] at hx; have hij := congrArg Fin.val (hinj hx); dsimp at hij
      have hjEq : j = ⟨(i.1 + (2 * (R + T) - 1)) % (2 * (R + T)), Nat.mod_lt _ hP0⟩ := Fin.ext (by
        have hi := i.2; have hj2 := j.2; dsimp; rw [hij, Nat.mod_add_mod, show j.1 + 1 + (2 * (R + T) - 1) = j.1 + 2 * (R + T) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj2])
      rwa [← hjEq]

lemma card_rectCycleZ4_edges {R T : ℕ} (hR : 2 ≤ R) (hT : 2 ≤ T) (y₀ z₀ : ℤ) :
    (rectCycleZ4 hR hT y₀ z₀).edges.card = 2 * (R + T) := by
  change (Finset.univ.image fun i : Fin (2 * (R + T)) => stepLinkZ4 (rectSiteZ4 R T y₀ z₀ i) (rectDirZ4 R T i)).card = 2 * (R + T)
  rw [Finset.card_image_of_injective _ fun i j hij => by
    rcases stepLinkZ4_eq_iff hij with ⟨hx, _⟩ | ⟨hx, hdEq⟩
    · exact (rectCycleZ4 hR hT y₀ z₀).vert_inj hx
    · exfalso; have h1 := rect_step_fwd hR hT y₀ z₀ j; rw [h1] at hx
      have h2 := rect_step_fwd hR hT y₀ z₀ i; rw [hdEq, hx, ← h1, stepDirZ4_revDir] at h2
      have hval1 := congrArg Fin.val ((rectCycleZ4 hR hT y₀ z₀).vert_inj hx)
      have hval2 := congrArg Fin.val ((rectCycleZ4 hR hT y₀ z₀).vert_inj h2.symm); dsimp at hval1 hval2
      have hi := i.2; have hj := j.2
      by_cases hj1 : j.1 + 1 < 2 * (R + T) <;> by_cases hi1 : i.1 + 1 < 2 * (R + T)
      · rw [Nat.mod_eq_of_lt hj1] at hval1; rw [Nat.mod_eq_of_lt hi1] at hval2; omega
      · rw [Nat.mod_eq_of_lt hj1] at hval1; rw [show i.1 + 1 = 2 * (R + T) by omega, Nat.mod_self] at hval2; omega
      · rw [show j.1 + 1 = 2 * (R + T) by omega, Nat.mod_self] at hval1; rw [Nat.mod_eq_of_lt hi1] at hval2; omega
      · rw [show j.1 + 1 = 2 * (R + T) by omega, Nat.mod_self] at hval1; rw [show i.1 + 1 = 2 * (R + T) by omega, Nat.mod_self] at hval2; omega, Finset.card_univ, Fintype.card_fin]

lemma rectCycleZ4_edges_eq_image {L : Fin 4 → ℕ} {R T : ℕ} (hR : 2 ≤ R) (hT : 2 ≤ T)
    (hR' : R ≤ L 0) (hT' : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) :
    (rectCycleZ4 hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)).edges = (rectLoopEdges4D hR' hT' y₀ z₀).image (embedLinkZ4 0) := by
  ext e; simp only [rectCycleZ4, Finset.mem_image, Finset.mem_univ, true_and, rectLoopEdges4D, Finset.mem_union]
  constructor
  · rintro ⟨k, rfl⟩; have hk := k.2
    by_cases h1 : k.1 < R
    · refine ⟨rectLink0 hR' y₀ z₀ ⟨k.1, h1⟩ 0, Or.inl (Or.inl (Or.inl ⟨⟨k.1, h1⟩, rfl⟩)), Prod.ext (by simp [rectDirZ4, h1, stepLinkZ4, embedLinkZ4_eq, rectLink0]) (funext fun ρ => by fin_cases ρ <;> simp [rectDirZ4, h1, stepLinkZ4, rectSiteZ4, embedLinkZ4_eq, embedSiteZ4, rectLink0, site03])⟩
    · by_cases h2 : k.1 < R + T
      · refine ⟨rectLink3 hT' y₀ z₀ ⟨R, Nat.lt_succ_of_le hR'⟩ ⟨k.1 - R, by omega⟩, Or.inl (Or.inl (Or.inr ⟨⟨k.1 - R, by omega⟩, rfl⟩)), Prod.ext (by simp [rectDirZ4, h1, h2, stepLinkZ4, embedLinkZ4_eq, rectLink3]) (funext fun ρ => by fin_cases ρ <;> simp [rectDirZ4, h1, h2, stepLinkZ4, rectSiteZ4, embedLinkZ4_eq, embedSiteZ4, rectLink3, site03])⟩
      · by_cases h3 : k.1 < 2 * R + T
        · refine ⟨rectLink0 hR' y₀ z₀ ⟨2 * R + T - k.1 - 1, by omega⟩ ⟨T, Nat.lt_succ_of_le hT'⟩, Or.inl (Or.inr ⟨⟨2 * R + T - k.1 - 1, by omega⟩, rfl⟩), Prod.ext (by simp [rectDirZ4, h1, h2, h3, stepLinkZ4, embedLinkZ4_eq, rectLink0]) (funext fun ρ => by fin_cases ρ <;> (simp [rectDirZ4, h1, h2, h3, stepLinkZ4, rectSiteZ4, unstepZ4, embedLinkZ4_eq, embedSiteZ4, rectLink0, site03]; try omega))⟩
        · refine ⟨rectLink3 hT' y₀ z₀ 0 ⟨2 * (R + T) - k.1 - 1, by omega⟩, Or.inr ⟨⟨2 * (R + T) - k.1 - 1, by omega⟩, rfl⟩, Prod.ext (by simp [rectDirZ4, h1, h2, h3, stepLinkZ4, embedLinkZ4_eq, rectLink3]) (funext fun ρ => by fin_cases ρ <;> (simp [rectDirZ4, h1, h2, h3, stepLinkZ4, rectSiteZ4, unstepZ4, embedLinkZ4_eq, embedSiteZ4, rectLink3, site03]; try omega))⟩
  · rintro ⟨l, (((⟨x, rfl⟩ | ⟨t, rfl⟩) | ⟨x, rfl⟩) | ⟨t, rfl⟩), rfl⟩
    · refine ⟨⟨x.1, by omega⟩, Prod.ext (by simp [rectDirZ4, x.2, stepLinkZ4, embedLinkZ4_eq, rectLink0]) (funext fun ρ => by fin_cases ρ <;> simp [rectDirZ4, x.2, stepLinkZ4, rectSiteZ4, embedLinkZ4_eq, embedSiteZ4, rectLink0, site03])⟩
    · refine ⟨⟨R + t.1, by omega⟩, Prod.ext (by simp [rectDirZ4, show ¬ (R + t.1 < R) by omega, show R + t.1 < R + T by omega, stepLinkZ4, embedLinkZ4_eq, rectLink3]) (funext fun ρ => by fin_cases ρ <;> simp [rectDirZ4, show ¬ (R + t.1 < R) by omega, show R + t.1 < R + T by omega, stepLinkZ4, rectSiteZ4, embedLinkZ4_eq, embedSiteZ4, rectLink3, site03])⟩
    · refine ⟨⟨2 * R + T - 1 - x.1, by omega⟩, Prod.ext (by simp [rectDirZ4, show ¬ (2 * R + T - 1 - x.1 < R) by omega, show ¬ (2 * R + T - 1 - x.1 < R + T) by omega, show 2 * R + T - 1 - x.1 < 2 * R + T by omega, stepLinkZ4, embedLinkZ4_eq, rectLink0]) (funext fun ρ => by fin_cases ρ <;> (simp [rectDirZ4, show ¬ (2 * R + T - 1 - x.1 < R) by omega, show ¬ (2 * R + T - 1 - x.1 < R + T) by omega, show 2 * R + T - 1 - x.1 < 2 * R + T by omega, stepLinkZ4, rectSiteZ4, unstepZ4, embedLinkZ4_eq, embedSiteZ4, rectLink0, site03]; try omega))⟩
    · refine ⟨⟨2 * (R + T) - 1 - t.1, by omega⟩, Prod.ext (by simp [rectDirZ4, show ¬ (2 * (R + T) - 1 - t.1 < R) by omega, show ¬ (2 * (R + T) - 1 - t.1 < R + T) by omega, show ¬ (2 * (R + T) - 1 - t.1 < 2 * R + T) by omega, stepLinkZ4, embedLinkZ4_eq, rectLink3]) (funext fun ρ => by fin_cases ρ <;> (simp [rectDirZ4, show ¬ (2 * (R + T) - 1 - t.1 < R) by omega, show ¬ (2 * (R + T) - 1 - t.1 < R + T) by omega, show ¬ (2 * (R + T) - 1 - t.1 < 2 * R + T) by omega, stepLinkZ4, rectSiteZ4, unstepZ4, embedLinkZ4_eq, embedSiteZ4, rectLink3, site03]; try omega))⟩

/-- `rectCycleZ4` viewed as a connected `LinkClusterZ4`. -/
def rectClusterZ4 {R T : ℕ} (hR : 2 ≤ R) (hT : 2 ≤ T) (y₀ z₀ : ℤ) : LinkClusterZ4 :=
  let C := rectCycleZ4 hR hT y₀ z₀
  ⟨C.edges, ⟨C.edgeAt ⟨0, by omega⟩, by rw [C.edges_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, fun e₁ he₁ e₂ he₂ => by
    have hP0 : 0 < 2 * (R + T) := by omega
    have h0 : ∀ k : ℕ, ∀ hk : k < 2 * (R + T), Relation.ReflTransGen (linkAdjInZ4 C.edges) (C.edgeAt ⟨0, hP0⟩) (C.edgeAt ⟨k, hk⟩) := by
      intro k; induction k with
      | zero => intro _; exact .refl
      | succ k ih =>
        intro hk; refine (ih (by omega)).tail ⟨by rw [C.edges_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _),
          by rw [C.edges_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.not_disjoint_iff.mpr ⟨C.vert ⟨k + 1, hk⟩, ?_, (mem_linkEndsZ4_stepLinkZ4 _ _).1⟩⟩
        have h := (mem_linkEndsZ4_stepLinkZ4 (C.vert ⟨k, by omega⟩) (C.fwdDir ⟨k, by omega⟩)).2
        rw [C.step_fwd ⟨k, by omega⟩] at h; simpa [SimpleCycleZ4.edgeAt, Nat.mod_eq_of_lt hk] using h
    have hsymm : ∀ a b, Relation.ReflTransGen (linkAdjInZ4 C.edges) a b → Relation.ReflTransGen (linkAdjInZ4 C.edges) b a := fun a b hab => by
      induction hab with
      | refl => exact .refl
      | tail _ h ih => exact .head ⟨h.2.1, h.1, fun hd => h.2.2 hd.symm⟩ ih
    rw [C.edges_eq, Finset.mem_image] at he₁ he₂; rcases he₁ with ⟨i, _, rfl⟩; rcases he₂ with ⟨j, _, rfl⟩
    exact (hsymm _ _ (h0 i.1 i.2)).trans (h0 j.1 j.2)⟩

lemma no_plaq_subset_rectCycleZ4 {R T : ℕ} (hR : 2 ≤ R) (hT : 2 ≤ T) (y₀ z₀ : ℤ) :
    plaqsInLinks (rectCycleZ4 hR hT y₀ z₀).edges = ∅ := by
  let C := rectCycleZ4 hR hT y₀ z₀
  refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
  have hsub : plaqEdgesZ4 p ⊆ C.edges := (mem_plaqsInLinks_iff.mp hp)
  have hdir_in : ∀ e ∈ C.edges, e.1 = 0 ∨ e.1 = 3 := fun e he => by
    rw [C.edges_eq, Finset.mem_image] at he; rcases he with ⟨k, _, rfl⟩
    dsimp [C, rectCycleZ4, rectDirZ4]; split_ifs <;> simp [stepLinkZ4]
  have hμ : p.1.1.1 = 0 ∧ p.1.1.2 = 3 := by
    have h1 := hdir_in (p.1.1.1, p.2) (hsub (by simp [plaqEdgesZ4]))
    have h2 := hdir_in (p.1.1.2, p.2) (hsub (by simp [plaqEdgesZ4]))
    have hlt : p.1.1.1 < p.1.1.2 := p.1.2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
  have hv_bdry : ∀ v ∈ linkVertsZ4 C.edges, (v 0 = 0 ∨ v 0 = (R : ℤ) ∨ v 3 = 0 ∨ v 3 = (T : ℤ)) ∧ 0 ≤ v 0 ∧ v 0 ≤ (R : ℤ) ∧ 0 ≤ v 3 ∧ v 3 ≤ (T : ℤ) := fun v hv => by
    rw [C.linkVertsZ4_eq, Finset.mem_image] at hv; rcases hv with ⟨k, _, rfl⟩
    have hk := k.2; dsimp [C, rectCycleZ4, rectSiteZ4]; split_ifs <;> omega
  have hv_mem : ∀ e ∈ plaqEdgesZ4 p, ∀ v ∈ linkEndsZ4 e, v ∈ linkVertsZ4 C.edges := fun e he v hv => Finset.mem_biUnion.mpr ⟨e, hsub he, hv⟩
  have h00 := hv_bdry p.2 (hv_mem (p.1.1.1, p.2) (by simp [plaqEdgesZ4]) p.2 (by simp [linkEndsZ4]))
  have h10 := hv_bdry (stepZ4 p.2 0) (hv_mem (0, p.2) (by rw [← hμ.1]; simp [plaqEdgesZ4]) _ (by simp [linkEndsZ4]))
  have h01 := hv_bdry (stepZ4 p.2 3) (hv_mem (3, p.2) (by rw [← hμ.2]; simp [plaqEdgesZ4]) _ (by simp [linkEndsZ4]))
  have h11 := hv_bdry (stepZ4 (stepZ4 p.2 0) 3) (hv_mem (3, stepZ4 p.2 0) (by rw [← hμ.1, ← hμ.2]; simp [plaqEdgesZ4]) _ (by simp [linkEndsZ4]))
  simp only [stepZ4, Function.update_apply] at h10 h01 h11
  simp only [show (3 : Fin 4) ≠ 0 by decide, show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte] at h10 h01 h11; omega

/-- On `rectClusterZ4` (`2 ≤ R, 2 ≤ T`), `qcdClusterIntegrand` collapses to the single quark-loop perturbation. -/
lemma qcdClusterIntegrand_rectClusterZ4 {N Nf : ℕ} {β κ : ℝ} {R T : ℕ} (hR : 2 ≤ R) (hT : 2 ≤ T) (y₀ z₀ : ℤ)
    (U : LinkZ4 → CompactSU N) :
    qcdClusterIntegrand N Nf β κ (rectClusterZ4 hR hT y₀ z₀) U = quarkLoopPerturb N Nf κ (rectCycleZ4 hR hT y₀ z₀).edges U := by
  let C := rectCycleZ4 hR hT y₀ z₀; let F := rectClusterZ4 hR hT y₀ z₀
  have hP0 : plaqsInLinks F.1 = ∅ := no_plaq_subset_rectCycleZ4 hR hT y₀ z₀
  have hF_in : F.1 ∈ clustersInLinks F.1 := mem_clustersInLinks_iff.mpr ⟨Finset.Subset.rfl, F.2⟩
  have hMem : ((∅ : Finset PlaqZ4), ({F.1} : Finset (Finset LinkZ4))) ∈ coverPairs F.1 :=
    mem_coverPairs_iff.mpr ⟨Finset.empty_subset _, Finset.singleton_subset_iff.mpr hF_in, by simp⟩
  unfold qcdClusterIntegrand
  rw [Finset.sum_eq_single ((∅ : Finset PlaqZ4), ({F.1} : Finset (Finset LinkZ4)))]
  · simp [F, rectClusterZ4]
  · intro s hs hne; have ⟨hs1, hs2, hcov⟩ := mem_coverPairs_iff.mp hs
    have h1 : s.1 = ∅ := Finset.subset_empty.mp (hP0 ▸ hs1)
    by_cases hE : ∃ E ∈ s.2, E ≠ F.1
    · rcases hE with ⟨E, hEs, hEne⟩; have hEc := mem_clustersInLinks_iff.mp (hs2 hEs)
      obtain ⟨v, e₀, he₀, hv, huniq⟩ := C.proper_subset_has_deg_one hEc.2.1 (Finset.ssubset_iff_subset_ne.mpr ⟨hEc.1, hEne⟩)
      rw [Finset.prod_eq_zero hEs (quarkLoopPerturb_eq_zero_of_deg_one N Nf κ he₀ hv huniq U), mul_zero]
    · push Not at hE; exfalso; apply hne; apply Prod.ext h1
      by_cases hem : s.2 = ∅
      · rw [h1, hem] at hcov; simp at hcov; exact absurd hcov.symm F.2.1.ne_empty
      · obtain ⟨E, hEs⟩ := Finset.nonempty_iff_ne_empty.mpr hem
        exact Finset.ext fun X => ⟨fun hX => Finset.mem_singleton.mpr (hE X hX), fun hX => by rw [Finset.mem_singleton.mp hX, ← hE E hEs]; exact hEs⟩
  · intro h; exact absurd hMem h

/-! ### 2. Exact Leading Hopping Weight on `rectCycleZ4` -/

private lemma walkSpin_const_dir (d : DirStep) : ∀ k : ℕ, walkSpin (fun _ : Fin (k + 1) => d) = ((2 : ℂ) ^ k) • stepSpinMat d
  | 0 => by simp [walkSpin]
  | k + 1 => by
      change stepSpinMat d * walkSpin (fun _ : Fin (k + 1) => d) = _
      rw [walkSpin_const_dir d k, Matrix.mul_smul, ← pow_two, stepSpinMat_pow_dir d.1 d.2 1, smul_smul]; congr 1; ring

private lemma walkSpin_rectCycleZ4_traces {R T : ℕ} (hR : 2 ≤ R) (hT : 2 ≤ T) (y₀ z₀ : ℤ) :
    let C := rectCycleZ4 hR hT y₀ z₀
    (walkSpin (C.fwdSeq ⟨0, by omega⟩)).trace = -((2 : ℂ) ^ (2 * (R + T) - 1)) ∧
    (walkSpin (C.bwdSeq ⟨0, by omega⟩)).trace = -((2 : ℂ) ^ (2 * (R + T) - 1)) := by
  intro C; have hP0 : 0 < 2 * (R + T) := by omega
  have hcast : ∀ {m n : ℕ} (h : m = n) (f : Fin m → DirStep) (g : Fin n → DirStep), (∀ k : Fin m, f k = g ⟨k.1, h ▸ k.2⟩) → walkSpin f = walkSpin g := fun h f g hfg => by subst h; congr 1; funext k; exact hfg k
  have h4 : ∀ (a b c d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (d1 d2 d3 d4 : DirStep) (s : Fin (a + b + c + d) → DirStep),
      (∀ i : Fin a, s ⟨i.1, by omega⟩ = d1) → (∀ i : Fin b, s ⟨a + i.1, by omega⟩ = d2) →
      (∀ i : Fin c, s ⟨a + b + i.1, by omega⟩ = d3) → (∀ i : Fin d, s ⟨a + b + c + i.1, by omega⟩ = d4) →
      (walkSpin s).trace = (2 : ℂ) ^ (a + b + c + d - 4) * (stepSpinMat d1 * stepSpinMat d2 * stepSpinMat d3 * stepSpinMat d4).trace := by
    intro a b c d ha hb hc hd d1 d2 d3 d4 s h1 h2 h3 h4
    have hsplit : walkSpin s = walkSpin (fun _ : Fin a => d1) * walkSpin (fun _ : Fin b => d2) * walkSpin (fun _ : Fin c => d3) * walkSpin (fun _ : Fin d => d4) := by
      rw [SimpleCycleZ4.walkSpin_append (a := a + b + c) (b := d), SimpleCycleZ4.walkSpin_append (a := a + b) (b := c), SimpleCycleZ4.walkSpin_append (a := a) (b := b)]
      congr 1; congr 1; congr 1
      · exact hcast rfl _ _ fun i => h1 i
      · exact hcast rfl _ _ fun i => h2 i
      · exact hcast rfl _ _ fun i => h3 i
      · exact hcast rfl _ _ fun i => h4 i
    rw [hsplit, hcast (show a = (a - 1) + 1 by omega) _ (fun _ => d1) (fun _ => rfl), walkSpin_const_dir,
      hcast (show b = (b - 1) + 1 by omega) _ (fun _ => d2) (fun _ => rfl), walkSpin_const_dir,
      hcast (show c = (c - 1) + 1 by omega) _ (fun _ => d3) (fun _ => rfl), walkSpin_const_dir,
      hcast (show d = (d - 1) + 1 by omega) _ (fun _ => d4) (fun _ => rfl), walkSpin_const_dir]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1; rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  constructor
  · rw [hcast (show 2 * (R + T) = R + T + R + T by omega) (C.fwdSeq ⟨0, hP0⟩) (fun k => C.fwdSeq ⟨0, hP0⟩ ⟨k.1, by omega⟩) (fun _ => rfl),
      h4 R T R T (by omega) (by omega) (by omega) (by omega) (0, false) (3, false) (0, true) (3, true) _
        (fun i => by simp [C, SimpleCycleZ4.fwdSeq, rectCycleZ4, rectDirZ4, Nat.mod_eq_of_lt (by omega : i.1 < 2 * (R + T)), i.2])
        (fun i => by simp [C, SimpleCycleZ4.fwdSeq, rectCycleZ4, rectDirZ4, Nat.mod_eq_of_lt (by omega : R + i.1 < 2 * (R + T)), show ¬ (R + i.1 < R) by omega, show R + i.1 < R + T by omega])
        (fun i => by simp [C, SimpleCycleZ4.fwdSeq, rectCycleZ4, rectDirZ4, Nat.mod_eq_of_lt (by omega : R + T + i.1 < 2 * (R + T)), show ¬ (R + T + i.1 < R) by omega, show ¬ (R + T + i.1 < R + T) by omega, show R + T + i.1 < 2 * R + T by omega])
        (fun i => by simp [C, SimpleCycleZ4.fwdSeq, rectCycleZ4, rectDirZ4, Nat.mod_eq_of_lt (by omega : R + T + R + i.1 < 2 * (R + T)), show ¬ (R + T + R + i.1 < R) by omega, show ¬ (R + T + R + i.1 < R + T) by omega, show ¬ (R + T + R + i.1 < 2 * R + T) by omega]),
      rect_corner_spin_trace]
    rw [show (-8 : ℂ) = -((2 : ℂ) ^ 3) by norm_num, mul_neg, ← pow_add]; congr 2; omega
  · have hmod_bwd : ∀ k : ℕ, k < 2 * (R + T) → ((2 * (R + T) - 1) * (k + 1)) % (2 * (R + T)) = 2 * (R + T) - 1 - k := fun k hk => by
      have h1 : (2 * (R + T) - 1) * (k + 1) = (2 * (R + T) - 1 - k) + 2 * (R + T) * k := by zify [show 1 ≤ 2 * (R + T) by omega, show k ≤ 2 * (R + T) - 1 by omega]; ring
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hcast (show 2 * (R + T) = T + R + T + R by omega) (C.bwdSeq ⟨0, hP0⟩) (fun k => C.bwdSeq ⟨0, hP0⟩ ⟨k.1, by omega⟩) (fun _ => rfl),
      h4 T R T R (by omega) (by omega) (by omega) (by omega) (3, false) (0, false) (3, true) (0, true) _
        (fun i => by simp [C, SimpleCycleZ4.bwdSeq, rectCycleZ4, rectDirZ4, revDir, hmod_bwd i.1 (by omega), show ¬ (2 * (R + T) - 1 - i.1 < R) by omega, show ¬ (2 * (R + T) - 1 - i.1 < R + T) by omega, show ¬ (2 * (R + T) - 1 - i.1 < 2 * R + T) by omega])
        (fun i => by simp [C, SimpleCycleZ4.bwdSeq, rectCycleZ4, rectDirZ4, revDir, hmod_bwd (T + i.1) (by omega), show ¬ (2 * (R + T) - 1 - (T + i.1) < R) by omega, show ¬ (2 * (R + T) - 1 - (T + i.1) < R + T) by omega, show 2 * (R + T) - 1 - (T + i.1) < 2 * R + T by omega])
        (fun i => by simp [C, SimpleCycleZ4.bwdSeq, rectCycleZ4, rectDirZ4, revDir, hmod_bwd (T + R + i.1) (by omega), show ¬ (2 * (R + T) - 1 - (T + R + i.1) < R) by omega, show 2 * (R + T) - 1 - (T + R + i.1) < R + T by omega])
        (fun i => by simp [C, SimpleCycleZ4.bwdSeq, rectCycleZ4, rectDirZ4, revDir, hmod_bwd (T + R + T + i.1) (by omega), show 2 * (R + T) - 1 - (T + R + T + i.1) < R by omega]),
      rect_corner_spin_trace_rev]
    rw [show (-8 : ℂ) = -((2 : ℂ) ^ 3) by norm_num, mul_neg, ← pow_add]; congr 2; omega

private lemma prodPath_snoc {N n : ℕ} (f : Fin (n + 1) → CompactSU N) :
    prodPath f = prodPath (fun i : Fin n => f i.castSucc) * f (Fin.last n) := by
  induction n with
  | zero => simp [prodPath_one, prodPath_zero]
  | succ n ih => rw [prodPath_succ, prodPath_succ (fun i : Fin (n + 1) => f i.castSucc), ih (fun i : Fin (n + 1) => f i.succ), mul_assoc]; rfl

private lemma walkHol_const_fwd {N : ℕ} (U' : LinkZ4 → CompactSU N) :
    ∀ (k : ℕ) (x : SiteZ4) (μ : Fin 4),
      walkHol U' x (fun _ : Fin k => (μ, false)) =
        prodPath (fun i : Fin k => U' (μ, fun ρ => if ρ = μ then x ρ + (i.1 : ℤ) else x ρ))
  | 0, _, _ => by simp [walkHol, prodPath_zero]
  | k + 1, x, μ => by
      change U' (μ, x) * walkHol U' (stepZ4 x μ) (fun _ : Fin k => (μ, false)) = _
      rw [walkHol_const_fwd U' k (stepZ4 x μ) μ, prodPath_succ]
      refine congrArg₂ (· * ·) (congrArg U' (Prod.ext rfl (funext fun ρ => by by_cases hρ : ρ = μ <;> simp [hρ])))
        (prodPath_congr fun i => congrArg U' (Prod.ext rfl (funext fun ρ => by by_cases hρ : ρ = μ <;> simp [stepZ4, hρ]; ring)))

private lemma walkHol_const_bwd {N : ℕ} (U' : LinkZ4 → CompactSU N) :
    ∀ (k : ℕ) (x : SiteZ4) (μ : Fin 4),
      walkHol U' (fun ρ => if ρ = μ then x ρ + (k : ℤ) else x ρ) (fun _ : Fin k => (μ, true)) =
        (prodPath (fun i : Fin k => U' (μ, fun ρ => if ρ = μ then x ρ + (i.1 : ℤ) else x ρ)))⁻¹
  | 0, _, _ => by simp [walkHol, prodPath_zero]
  | k + 1, x, μ => by
      rw [prodPath_snoc, mul_inv_rev]
      change (U' (μ, unstepZ4 (fun ρ => if ρ = μ then x ρ + ((k + 1 : ℕ) : ℤ) else x ρ) μ))⁻¹ *
        walkHol U' (unstepZ4 (fun ρ => if ρ = μ then x ρ + ((k + 1 : ℕ) : ℤ) else x ρ) μ) (fun _ : Fin k => (μ, true)) = _
      have hun : unstepZ4 (fun ρ => if ρ = μ then x ρ + ((k + 1 : ℕ) : ℤ) else x ρ) μ = fun ρ => if ρ = μ then x ρ + (k : ℤ) else x ρ :=
        funext fun ρ => by by_cases hρ : ρ = μ <;> (simp [unstepZ4, hρ]; try omega)
      rw [hun, walkHol_const_bwd U' k x μ]; rfl

private lemma walkHol_rectCycleZ4_fwd {N : ℕ} {L : Fin 4 → ℕ} {R T : ℕ} (hR : 2 ≤ R) (hT : 2 ≤ T)
    (hR' : R ≤ L 0) (hT' : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (U : Config4D N L) :
    walkHol (extendBoxSUN 0 U) ((rectCycleZ4 hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)).vert ⟨0, by omega⟩)
      ((rectCycleZ4 hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)).fwdSeq ⟨0, by omega⟩) = rectLoopHol4D N hR' hT' y₀ z₀ U := by
  let C := rectCycleZ4 hR hT (y₀.1 : ℤ) (z₀.1 : ℤ); have hP0 : 0 < 2 * (R + T) := by omega
  have hcast : ∀ {m n : ℕ} (x : SiteZ4) (h : m = n) (f : Fin m → DirStep) (g : Fin n → DirStep), (∀ k : Fin m, f k = g ⟨k.1, h ▸ k.2⟩) → walkHol (extendBoxSUN 0 U) x f = walkHol (extendBoxSUN 0 U) x g := fun x h f g hfg => by subst h; congr 1; funext k; exact hfg k
  have hpos : ∀ k ≤ 2 * (R + T), walkPos (C.vert ⟨0, hP0⟩) (fun j : Fin (R + T + R + T) => C.fwdSeq ⟨0, hP0⟩ ⟨j.1, by omega⟩) k = C.vert ⟨k % (2 * (R + T)), Nat.mod_lt _ hP0⟩ := by
    intro k; induction k with
    | zero => intro _; rw [walkPos_zero]; simp
    | succ k ih => intro hk; rw [(walkPos_step_mem_edges _ _ ⟨k, by omega⟩).2, ih (by omega), show C.fwdSeq ⟨0, hP0⟩ ⟨k, by omega⟩ = C.fwdDir ⟨k % (2 * (R + T)), Nat.mod_lt _ hP0⟩ by simp [SimpleCycleZ4.fwdSeq], C.step_fwd]; congr 1; exact Fin.ext (by dsimp; rw [Nat.mod_add_mod])
  rw [hcast _ (show 2 * (R + T) = R + T + R + T by omega) (C.fwdSeq ⟨0, hP0⟩) (fun k => C.fwdSeq ⟨0, hP0⟩ ⟨k.1, by omega⟩) (fun _ => rfl),
    SimpleCycleZ4.walkHol_append (extendBoxSUN 0 U) _ (a := R + T + R) (b := T), SimpleCycleZ4.walkHol_append (extendBoxSUN 0 U) _ (a := R + T) (b := R), SimpleCycleZ4.walkHol_append (extendBoxSUN 0 U) _ (a := R) (b := T)]
  have hp1 : walkPos (C.vert ⟨0, hP0⟩) (fun i : Fin (R + T) => C.fwdSeq ⟨0, hP0⟩ ⟨i.1, by omega⟩) R = C.vert ⟨R, by omega⟩ := by
    have h := (hpos R (by omega)).trans (congrArg C.vert (show (⟨R % (2 * (R + T)), Nat.mod_lt _ hP0⟩ : Fin (2 * (R + T))) = ⟨R, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))))
    have heq : ∀ m ≤ R, walkPos (C.vert ⟨0, hP0⟩) (fun i : Fin (R + T) => C.fwdSeq ⟨0, hP0⟩ ⟨i.1, by omega⟩) m = walkPos (C.vert ⟨0, hP0⟩) (fun j : Fin (R + T + R + T) => C.fwdSeq ⟨0, hP0⟩ ⟨j.1, by omega⟩) m := by
      intro m; induction m with
      | zero => intros; rw [walkPos_zero, walkPos_zero]
      | succ m ihm => intro hm; rw [(walkPos_step_mem_edges _ _ ⟨m, by omega⟩).2, (walkPos_step_mem_edges _ _ ⟨m, by omega⟩).2, ihm (by omega)]
    rw [heq R le_rfl, h]
  have hp2 : walkPos (C.vert ⟨0, hP0⟩) (fun i : Fin (R + T + R) => C.fwdSeq ⟨0, hP0⟩ ⟨i.1, by omega⟩) (R + T) = C.vert ⟨R + T, by omega⟩ := by
    have h := (hpos (R + T) (by omega)).trans (congrArg C.vert (show (⟨(R + T) % (2 * (R + T)), Nat.mod_lt _ hP0⟩ : Fin (2 * (R + T))) = ⟨R + T, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))))
    have heq : ∀ m ≤ R + T, walkPos (C.vert ⟨0, hP0⟩) (fun i : Fin (R + T + R) => C.fwdSeq ⟨0, hP0⟩ ⟨i.1, by omega⟩) m = walkPos (C.vert ⟨0, hP0⟩) (fun j : Fin (R + T + R + T) => C.fwdSeq ⟨0, hP0⟩ ⟨j.1, by omega⟩) m := by
      intro m; induction m with
      | zero => intros; rw [walkPos_zero, walkPos_zero]
      | succ m ihm => intro hm; rw [(walkPos_step_mem_edges _ _ ⟨m, by omega⟩).2, (walkPos_step_mem_edges _ _ ⟨m, by omega⟩).2, ihm (by omega)]
    rw [heq (R + T) le_rfl, h]
  have hp3 : walkPos (C.vert ⟨0, hP0⟩) (fun j : Fin (R + T + R + T) => C.fwdSeq ⟨0, hP0⟩ ⟨j.1, by omega⟩) (R + T + R) = C.vert ⟨R + T + R, by omega⟩ :=
    (hpos (R + T + R) (by omega)).trans (congrArg C.vert (show (⟨(R + T + R) % (2 * (R + T)), Nat.mod_lt _ hP0⟩ : Fin (2 * (R + T))) = ⟨R + T + R, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))))
  let s00 : SiteZ4 := fun ρ => match ρ with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => (y₀.1 : ℤ) | ⟨2, _⟩ => (z₀.1 : ℤ) | ⟨3, _⟩ => 0
  let sR0 : SiteZ4 := fun ρ => match ρ with | ⟨0, _⟩ => (R : ℤ) | ⟨1, _⟩ => (y₀.1 : ℤ) | ⟨2, _⟩ => (z₀.1 : ℤ) | ⟨3, _⟩ => 0
  let s0T : SiteZ4 := fun ρ => match ρ with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => (y₀.1 : ℤ) | ⟨2, _⟩ => (z₀.1 : ℤ) | ⟨3, _⟩ => (T : ℤ)
  have hv0 : C.vert ⟨0, hP0⟩ = s00 := funext fun ρ => by fin_cases ρ <;> simp [C, rectCycleZ4, rectSiteZ4, s00, show 0 < R by omega]
  have hv1 : C.vert ⟨R, by omega⟩ = sR0 := funext fun ρ => by fin_cases ρ <;> simp [C, rectCycleZ4, rectSiteZ4, sR0, show R < R + T by omega]
  have hv2 : C.vert ⟨R + T, by omega⟩ = fun ρ => if ρ = 0 then s0T ρ + (R : ℤ) else s0T ρ := funext fun ρ => by
    fin_cases ρ <;> (simp [C, rectCycleZ4, rectSiteZ4, s0T, show ¬ (R + T < R) by omega, show R + T < 2 * R + T by omega]; try omega)
  have hv3 : C.vert ⟨R + T + R, by omega⟩ = fun ρ => if ρ = 3 then s00 ρ + (T : ℤ) else s00 ρ := funext fun ρ => by
    fin_cases ρ <;> (simp [C, rectCycleZ4, rectSiteZ4, s00, show ¬ (R + T + R < R) by omega, show ¬ (R + T + R < R + T) by omega, show ¬ (R + T + R < 2 * R + T) by omega]; try omega)
  rw [hp1, hp2, hp3]; unfold rectLoopHol4D; refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
  · rw [hcast _ rfl _ (fun _ : Fin R => (0, false)) fun i => by change rectDirZ4 R T ⟨(0 + i.1) % (2 * (R + T)), _⟩ = _; simp [rectDirZ4, Nat.mod_eq_of_lt (by omega : i.1 < 2 * (R + T)), i.2], hv0, walkHol_const_fwd]
    exact prodPath_congr fun x => by rw [← extendBoxSUN_embedLinkZ4 0 U]; exact congrArg (extendBoxSUN 0 U) (Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [s00, embedLinkZ4_eq, embedSiteZ4, rectLink0, site03]))
  · rw [hcast _ rfl _ (fun _ : Fin T => (3, false)) fun i => by change rectDirZ4 R T ⟨(0 + (R + i.1)) % (2 * (R + T)), _⟩ = _; simp [rectDirZ4, Nat.mod_eq_of_lt (by omega : R + i.1 < 2 * (R + T)), show ¬ (R + i.1 < R) by omega, show R + i.1 < R + T by omega], hv1, walkHol_const_fwd]
    exact prodPath_congr fun t => by rw [← extendBoxSUN_embedLinkZ4 0 U]; exact congrArg (extendBoxSUN 0 U) (Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [sR0, embedLinkZ4_eq, embedSiteZ4, rectLink3, site03]))
  · rw [hcast _ rfl _ (fun _ : Fin R => (0, true)) fun i => by change rectDirZ4 R T ⟨(0 + (R + T + i.1)) % (2 * (R + T)), _⟩ = _; simp [rectDirZ4, Nat.mod_eq_of_lt (by omega : R + T + i.1 < 2 * (R + T)), show ¬ (R + T + i.1 < R) by omega, show ¬ (R + T + i.1 < R + T) by omega, show R + T + i.1 < 2 * R + T by omega], hv2, walkHol_const_bwd]
    exact congrArg Inv.inv (prodPath_congr fun x => by rw [← extendBoxSUN_embedLinkZ4 0 U]; exact congrArg (extendBoxSUN 0 U) (Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [s0T, embedLinkZ4_eq, embedSiteZ4, rectLink0, site03])))
  · rw [hcast _ rfl _ (fun _ : Fin T => (3, true)) fun i => by change rectDirZ4 R T ⟨(0 + (R + T + R + i.1)) % (2 * (R + T)), _⟩ = _; simp [rectDirZ4, Nat.mod_eq_of_lt (by omega : R + T + R + i.1 < 2 * (R + T)), show ¬ (R + T + R + i.1 < R) by omega, show ¬ (R + T + R + i.1 < R + T) by omega, show ¬ (R + T + R + i.1 < 2 * R + T) by omega], hv3, walkHol_const_bwd]
    exact congrArg Inv.inv (prodPath_congr fun t => by rw [← extendBoxSUN_embedLinkZ4 0 U]; exact congrArg (extendBoxSUN 0 U) (Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [s00, embedLinkZ4_eq, embedSiteZ4, rectLink3, site03])))

/-- Exact leading Wilson-quark loop weight on a `(0, 3)` rectangle `R × T` (`2 ≤ R, 2 ≤ T`). -/
theorem abs_quarkLoopLogWeight_rect_sub_leading_le {N Nf : ℕ} {L : Fin 4 → ℕ} {κ : ℝ} (hκ : |κ| ≤ 1 / 32)
    {R T : ℕ} (hR : 2 ≤ R) (hT : 2 ≤ T) (hR' : R ≤ L 0) (hT' : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (U : Config4D N L) :
    |quarkLoopLogWeight N Nf κ (rectCycleZ4 hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)).edges (extendBoxSUN 0 U) -
      (Nf : ℝ) * (2 * κ) ^ (2 * (R + T)) * suNReTr N (rectLoopHol4D N hR' hT' y₀ z₀ U)| ≤
      16 * (Nf : ℝ) * (N : ℝ) * (16 * |κ|) ^ (4 * (R + T)) := by
  let C := rectCycleZ4 hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)
  have h1 := C.abs_quarkLoopLogWeight_sub_leading_le (N := N) (Nf := Nf) hκ (extendBoxSUN 0 U)
  have hwc := C.walkContrib_eq_at_P (extendBoxSUN 0 U)
  have htr := walkSpin_rectCycleZ4_traces hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)
  have hhol := walkHol_rectCycleZ4_fwd hR hT hR' hT' y₀ z₀ U
  dsimp only [C] at hwc h1 ⊢
  rw [htr.1, htr.2, hhol] at hwc
  have hre : (walkContrib (extendBoxSUN 0 U) (2 * (R + T)) (rectCycleZ4 hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)).edges).re =
      -(((2 * (R + T) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (R + T)) * suNReTr N (rectLoopHol4D N hR' hT' y₀ z₀ U)) := by
    rw [hwc]; set z : ℂ := (rectLoopHol4D N hR' hT' y₀ z₀ U).1.trace
    have hz : (-((2 : ℂ) ^ (2 * (R + T) - 1)) * z + -((2 : ℂ) ^ (2 * (R + T) - 1)) * star z) = -((2 : ℂ) ^ (2 * (R + T)) * ((z.re : ℝ) : ℂ)) := by
      have hzs : z + star z = 2 * ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [two_mul]
      have hp : (2 : ℂ) ^ (2 * (R + T) - 1) * 2 = (2 : ℂ) ^ (2 * (R + T)) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      linear_combination -((2 : ℂ) ^ (2 * (R + T) - 1)) * hzs - ((z.re : ℝ) : ℂ) * hp
    rw [hz]; simp only [mul_neg, Complex.neg_re]; norm_cast; simp [suNReTr, z, mul_assoc]
  have hlead : -(Nf : ℝ) * (κ ^ (2 * (R + T)) / ((2 * (R + T) : ℕ) : ℝ)) * (walkContrib (extendBoxSUN 0 U) (2 * (R + T)) (rectCycleZ4 hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)).edges).re =
      (Nf : ℝ) * (2 * κ) ^ (2 * (R + T)) * suNReTr N (rectLoopHol4D N hR' hT' y₀ z₀ U) := by
    rw [hre, mul_pow]; have hPne : ((2 * (R + T) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hPne]
  rw [hlead, show 2 * (2 * (R + T)) = 4 * (R + T) by omega] at h1; exact h1

/-! ### 3. Rectangle Edge Cardinality, `ℤ_N`-Center Flip Vanishing & Haar Reduction -/

lemma card_rectLoopEdges4D_eq {L : Fin 4 → ℕ} {R T : ℕ} (hR1 : 1 ≤ R) (hT1 : 1 ≤ T)
    (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) :
    ((rectLoopEdges4D hR hT y₀ z₀).image (embedLinkZ4 0)).card = 2 * (R + T) := by
  rw [Finset.card_image_of_injective _ (embedLinkZ4 0).injective, rectLoopEdges4D]
  have hinj0 : ∀ t : Fin (L 3 + 1), Function.Injective (fun x : Fin R => rectLink0 hR y₀ z₀ x t) := fun t x₁ x₂ h => Fin.ext (by
    have h0 := congrArg Fin.val (congrFun (congrArg (fun l : Link4D L => l.2.1) h) 0); simpa [rectLink0, site03] using h0)
  have hinj3 : ∀ x : Fin (L 0 + 1), Function.Injective (fun t : Fin T => rectLink3 hT y₀ z₀ x t) := fun x t₁ t₂ h => Fin.ext (by
    have h3 := congrArg Fin.val (congrFun (congrArg (fun l : Link4D L => l.2.1) h) 3); simpa [rectLink3, site03] using h3)
  have hd1 : Disjoint (Finset.univ.image fun x : Fin R => rectLink0 hR y₀ z₀ x 0) (Finset.univ.image fun t : Fin T => rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; exact absurd (congrArg Sigma.fst h) (by simp [rectLink3, rectLink0])
  have hd2 : Disjoint ((Finset.univ.image fun x : Fin R => rectLink0 hR y₀ z₀ x 0) ∪ (Finset.univ.image fun t : Fin T => rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t))
      (Finset.univ.image fun x : Fin R => rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      rcases Finset.mem_image.mp h2 with ⟨x₂, _, rfl⟩; rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_image.mp h1 with ⟨x₁, _, h⟩; have h3 := congrArg Fin.val (congrFun (congrArg (fun l : Link4D L => l.2.1) h) 3); simp [rectLink0, site03] at h3; omega
      · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩; exact absurd (congrArg Sigma.fst h) (by simp [rectLink3, rectLink0])
  have hd3 : Disjoint (((Finset.univ.image fun x : Fin R => rectLink0 hR y₀ z₀ x 0) ∪ (Finset.univ.image fun t : Fin T => rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t)) ∪
      (Finset.univ.image fun x : Fin R => rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩)) (Finset.univ.image fun t : Fin T => rectLink3 hT y₀ z₀ 0 t) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      rcases Finset.mem_image.mp h2 with ⟨t₂, _, rfl⟩; rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩; exact absurd (congrArg Sigma.fst h) (by simp [rectLink3, rectLink0])
        · rcases Finset.mem_image.mp h1 with ⟨t₁, _, h⟩; have h0 := congrArg Fin.val (congrFun (congrArg (fun l : Link4D L => l.2.1) h) 0); simp [rectLink3, site03] at h0; omega
      · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩; exact absurd (congrArg Sigma.fst h) (by simp [rectLink3, rectLink0])
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_image_of_injective _ (hinj0 _), Finset.card_image_of_injective _ (hinj3 _), Finset.card_image_of_injective _ (hinj0 _), Finset.card_image_of_injective _ (hinj3 _)]
  simp; omega

/-- Single-link `ℤ_N`-center flip vanishing: any cluster set missing an edge of `rectLoopEdges4D` integrates to `0`. -/
lemma integral_wilsonLoop_prod_eq_zero_of_missing_edge {N Nf : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ}
    {R T : ℕ} (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1))
    (β κ : ℝ) (Γ : Finset LinkClusterZ4) {l₀ : Link4D L} (hl₀ : l₀ ∈ rectLoopEdges4D hR hT y₀ z₀)
    (hmiss : ∀ F ∈ Γ, embedLinkZ4 0 l₀ ∉ F.1) :
    ∫ U : Config4D N L, wilsonLoop4D N hR hT y₀ z₀ U * ((∏ F ∈ Γ, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) : ℝ) : ℂ) ∂(μConfig4D N L) = 0 := by
  let c := suNCenterGen N hN; let flip : Config4D N L → Config4D N L := fun U e => if e = l₀ then c * U e else U e
  let flipInv : Config4D N L → Config4D N L := fun U e => if e = l₀ then c⁻¹ * U e else U e
  have hmeas : ∀ g : CompactSU N, Measurable (fun U : Config4D N L => fun e => if e = l₀ then g * U e else U e) := fun g =>
    measurable_pi_lambda _ fun e => by by_cases h : e = l₀; simp only [if_pos h]; exact ((continuous_const.mul continuous_id).measurable).comp (measurable_pi_apply e); simp only [if_neg h]; exact measurable_pi_apply e
  let eFlip : Config4D N L ≃ᵐ Config4D N L := ⟨⟨flip, flipInv, fun U => funext fun e => by dsimp [flip, flipInv]; split_ifs; rw [inv_mul_cancel_left]; rfl,
    fun U => funext fun e => by dsimp [flip, flipInv]; split_ifs; rw [mul_inv_cancel_left]; rfl⟩, hmeas c, hmeas c⁻¹⟩
  have hmp : MeasurePreserving eFlip (μConfig4D N L) (μConfig4D N L) :=
    measurePreserving_pi _ _ (f := fun (e : Link4D L) (u : CompactSU N) => if e = l₀ then c * u else u) fun e => by
      by_cases h : e = l₀; simp only [if_pos h]; exact measurePreserving_mul_left (suNHaarMeasure N) c; simp only [if_neg h]; exact MeasurePreserving.id _
  have hinv_prod : ∀ U : Config4D N L, ∏ F ∈ Γ, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 (flip U)) = ∏ F ∈ Γ, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) := fun U =>
    Finset.prod_congr rfl fun F hF => qcdClusterIntegrand_eq_of_eq_on fun e he => by
      by_cases hbox : e ∈ boxLinksZ4 0 L
      · rcases mem_boxLinksZ4_iff.mp hbox with ⟨l, rfl⟩; rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]
        have hne : l ≠ l₀ := fun h => hmiss F hF (h ▸ he); simp [flip, hne]
      · have hne : ¬ ∃ e4 : Link4D L, embedLinkZ4 0 e4 = e := fun ⟨e4, he4⟩ => hbox (mem_boxLinksZ4_iff.mpr ⟨e4, he4⟩)
        rw [extendBoxSUN, dif_neg hne, extendBoxSUN, dif_neg hne]
  have hphase : ∃ ζ : ℂ, ζ ≠ 1 ∧ ∀ U : Config4D N L, wilsonLoop4D N hR hT y₀ z₀ (flip U) = ζ * wilsonLoop4D N hR hT y₀ z₀ U := by
    have hcomm := suNCenterGen_mem_center hN
    have htr_inv : ∀ g : CompactSU N, (c⁻¹ * g).1.trace = star (suNCenterPhase N) * g.1.trace := fun g => by
      have h1 : (c⁻¹).1 = star (suNCenterPhase N) • (1 : Matrix (Fin N) (Fin N) ℂ) := by change star c.1 = _; simp [c, suNCenterGen_val]
      change ((c⁻¹).1 * g.1).trace = _; rw [h1, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have hstar_ne : star (suNCenterPhase N) ≠ 1 := fun h => suNCenterPhase_ne_one hN (by simpa using congrArg star h)
    simp only [rectLoopEdges4D, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hl₀
    rcases hl₀ with ((⟨x₀, rfl⟩ | ⟨t₀, rfl⟩) | ⟨x₀, rfl⟩) | ⟨t₀, rfl⟩
    · refine ⟨suNCenterPhase N, suNCenterPhase_ne_one hN, fun U => ?_⟩
      unfold wilsonLoop4D rectLoopHol4D
      have hb : prodPath (fun x : Fin R => flip U (rectLink0 hR y₀ z₀ x 0)) = c * prodPath (fun x : Fin R => U (rectLink0 hR y₀ z₀ x 0)) := by
        rw [← prodPath_center_flip hcomm x₀]; exact prodPath_congr fun x => by
          by_cases h : x = x₀
          · subst h; simp [flip, c]
          · have hne : rectLink0 hR y₀ z₀ x 0 ≠ rectLink0 hR y₀ z₀ x₀ 0 := fun heq => h (Fin.ext (by have := congrArg Fin.val (congrFun (congrArg (fun l : Link4D L => l.2.1) heq) 0); simpa [rectLink0, site03] using this))
            simp [flip, hne, h]
      have hr : prodPath (fun t : Fin T => flip U (rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t)) = prodPath (fun t : Fin T => U (rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t)) := prodPath_congr fun t => by simp [flip, show rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t ≠ rectLink0 hR y₀ z₀ x₀ 0 from fun h => by cases h]
      have ht : prodPath (fun x : Fin R => flip U (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩)) = prodPath (fun x : Fin R => U (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩)) := prodPath_congr fun x => by
        have hne : rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩ ≠ rectLink0 hR y₀ z₀ x₀ 0 := fun h => by have := congrArg Fin.val (congrFun (congrArg (fun l : Link4D L => l.2.1) h) 3); simp [rectLink0, site03] at this; omega
        simp [flip, hne]
      have hl : prodPath (fun t : Fin T => flip U (rectLink3 hT y₀ z₀ 0 t)) = prodPath (fun t : Fin T => U (rectLink3 hT y₀ z₀ 0 t)) := prodPath_congr fun t => by simp [flip, show rectLink3 hT y₀ z₀ 0 t ≠ rectLink0 hR y₀ z₀ x₀ 0 from fun h => by cases h]
      rw [hb, hr, ht, hl, mul_assoc c, mul_assoc c, mul_assoc c, trace_suNCenterGen_mul hN]; ring
    · refine ⟨suNCenterPhase N, suNCenterPhase_ne_one hN, fun U => ?_⟩
      unfold wilsonLoop4D rectLoopHol4D
      have hb : prodPath (fun x : Fin R => flip U (rectLink0 hR y₀ z₀ x 0)) = prodPath (fun x : Fin R => U (rectLink0 hR y₀ z₀ x 0)) := prodPath_congr fun x => by simp [flip, show rectLink0 hR y₀ z₀ x 0 ≠ rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t₀ from fun h => by cases h]
      have hr : prodPath (fun t : Fin T => flip U (rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t)) = c * prodPath (fun t : Fin T => U (rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t)) := by
        rw [← prodPath_center_flip hcomm t₀]; exact prodPath_congr fun t => by
          by_cases h : t = t₀
          · subst h; simp [flip, c]
          · have hne : rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t ≠ rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t₀ := fun heq => h (Fin.ext (by have := congrArg Fin.val (congrFun (congrArg (fun l : Link4D L => l.2.1) heq) 3); simpa [rectLink3, site03] using this))
            simp [flip, hne, h]
      have ht : prodPath (fun x : Fin R => flip U (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩)) = prodPath (fun x : Fin R => U (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩)) := prodPath_congr fun x => by simp [flip, show rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩ ≠ rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t₀ from fun h => by cases h]
      have hl : prodPath (fun t : Fin T => flip U (rectLink3 hT y₀ z₀ 0 t)) = prodPath (fun t : Fin T => U (rectLink3 hT y₀ z₀ 0 t)) := prodPath_congr fun t => by
        have hne : rectLink3 hT y₀ z₀ 0 t ≠ rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t₀ := fun h => by have := congrArg Fin.val (congrFun (congrArg (fun l : Link4D L => l.2.1) h) 0); simp [rectLink3, site03] at this; omega
        simp [flip, hne]
      rw [hb, hr, ht, hl, ← mul_assoc _ c, ← hcomm, mul_assoc c, mul_assoc c, mul_assoc c, trace_suNCenterGen_mul hN]; ring
    · refine ⟨star (suNCenterPhase N), hstar_ne, fun U => ?_⟩
      unfold wilsonLoop4D rectLoopHol4D
      have hb : prodPath (fun x : Fin R => flip U (rectLink0 hR y₀ z₀ x 0)) = prodPath (fun x : Fin R => U (rectLink0 hR y₀ z₀ x 0)) := prodPath_congr fun x => by
        have hne : rectLink0 hR y₀ z₀ x 0 ≠ rectLink0 hR y₀ z₀ x₀ ⟨T, Nat.lt_succ_of_le hT⟩ := fun h => by have := congrArg Fin.val (congrFun (congrArg (fun l : Link4D L => l.2.1) h) 3); simp [rectLink0, site03] at this; omega
        simp [flip, hne]
      have hr : prodPath (fun t : Fin T => flip U (rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t)) = prodPath (fun t : Fin T => U (rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t)) := prodPath_congr fun t => by simp [flip, show rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t ≠ rectLink0 hR y₀ z₀ x₀ ⟨T, Nat.lt_succ_of_le hT⟩ from fun h => by cases h]
      have ht : prodPath (fun x : Fin R => flip U (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩)) = c * prodPath (fun x : Fin R => U (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩)) := by
        rw [← prodPath_center_flip hcomm x₀]; exact prodPath_congr fun x => by
          by_cases h : x = x₀
          · subst h; simp [flip, c]
          · have hne : rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩ ≠ rectLink0 hR y₀ z₀ x₀ ⟨T, Nat.lt_succ_of_le hT⟩ := fun heq => h (Fin.ext (by have := congrArg Fin.val (congrFun (congrArg (fun l : Link4D L => l.2.1) heq) 0); simpa [rectLink0, site03] using this))
            simp [flip, hne, h]
      have hl : prodPath (fun t : Fin T => flip U (rectLink3 hT y₀ z₀ 0 t)) = prodPath (fun t : Fin T => U (rectLink3 hT y₀ z₀ 0 t)) := prodPath_congr fun t => by simp [flip, show rectLink3 hT y₀ z₀ 0 t ≠ rectLink0 hR y₀ z₀ x₀ ⟨T, Nat.lt_succ_of_le hT⟩ from fun h => by cases h]
      have hci : ∀ g : CompactSU N, g * c⁻¹ = c⁻¹ * g := fun g => inv_inj.mp (by rw [mul_inv_rev, mul_inv_rev, inv_inv, hcomm g⁻¹])
      rw [hb, hr, ht, hl, mul_inv_rev, ← mul_assoc _ _ c⁻¹, hci, mul_assoc c⁻¹, htr_inv]; ring
    · refine ⟨star (suNCenterPhase N), hstar_ne, fun U => ?_⟩
      unfold wilsonLoop4D rectLoopHol4D
      have hb : prodPath (fun x : Fin R => flip U (rectLink0 hR y₀ z₀ x 0)) = prodPath (fun x : Fin R => U (rectLink0 hR y₀ z₀ x 0)) := prodPath_congr fun x => by simp [flip, show rectLink0 hR y₀ z₀ x 0 ≠ rectLink3 hT y₀ z₀ 0 t₀ from fun h => by cases h]
      have hr : prodPath (fun t : Fin T => flip U (rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t)) = prodPath (fun t : Fin T => U (rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t)) := prodPath_congr fun t => by
        have hne : rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t ≠ rectLink3 hT y₀ z₀ 0 t₀ := fun h => by have := congrArg Fin.val (congrFun (congrArg (fun l : Link4D L => l.2.1) h) 0); simp [rectLink3, site03] at this; omega
        simp [flip, hne]
      have ht : prodPath (fun x : Fin R => flip U (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩)) = prodPath (fun x : Fin R => U (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩)) := prodPath_congr fun x => by simp [flip, show rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩ ≠ rectLink3 hT y₀ z₀ 0 t₀ from fun h => by cases h]
      have hl : prodPath (fun t : Fin T => flip U (rectLink3 hT y₀ z₀ 0 t)) = c * prodPath (fun t : Fin T => U (rectLink3 hT y₀ z₀ 0 t)) := by
        rw [← prodPath_center_flip hcomm t₀]; exact prodPath_congr fun t => by
          by_cases h : t = t₀
          · subst h; simp [flip, c]
          · have hne : rectLink3 hT y₀ z₀ 0 t ≠ rectLink3 hT y₀ z₀ 0 t₀ := fun heq => h (Fin.ext (by have := congrArg Fin.val (congrFun (congrArg (fun l : Link4D L => l.2.1) heq) 3); simpa [rectLink3, site03] using this))
            simp [flip, hne, h]
      have hci : ∀ g : CompactSU N, g * c⁻¹ = c⁻¹ * g := fun g => inv_inj.mp (by rw [mul_inv_rev, mul_inv_rev, inv_inv, hcomm g⁻¹])
      rw [hb, hr, ht, hl, mul_inv_rev, ← mul_assoc _ _ c⁻¹, hci, htr_inv]; ring
  rcases hphase with ⟨ζ, hζ, hWflip⟩
  have hshift : ∫ U : Config4D N L, wilsonLoop4D N hR hT y₀ z₀ U * ((∏ F ∈ Γ, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) : ℝ) : ℂ) ∂(μConfig4D N L) =
      ζ * ∫ U : Config4D N L, wilsonLoop4D N hR hT y₀ z₀ U * ((∏ F ∈ Γ, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) : ℝ) : ℂ) ∂(μConfig4D N L) := by
    conv_lhs => rw [← hmp.integral_comp']
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp [eFlip]; rw [hWflip U, hinv_prod U, mul_assoc])
  exact (mul_eq_zero.mp (show (1 - ζ) * _ = 0 by linear_combination hshift)).resolve_left (sub_ne_zero.mpr hζ.symm)

private lemma prodPath_split_first {N R : ℕ} (hR1 : 1 ≤ R) (f : Fin R → CompactSU N) :
    prodPath f = f ⟨0, by omega⟩ * prodPath (fun i : Fin (R - 1) => f ⟨i.1 + 1, by omega⟩) := by
  cases R with
  | zero => omega
  | succ r => rw [prodPath_succ]; rfl

private lemma splitLinkEquiv_symm_eq {N : ℕ} {L : Fin 4 → ℕ} (l₀ : Link4D L)
    (u : CompactSU N) (v : {l : Link4D L // l ≠ l₀} → CompactSU N) :
    (splitLinkEquiv N l₀).symm (u, v) l₀ = u := by simp [splitLinkEquiv]

private lemma splitLinkEquiv_symm_ne {N : ℕ} {L : Fin 4 → ℕ} {l₀ l : Link4D L} (h : l ≠ l₀)
    (u : CompactSU N) (v : {l : Link4D L // l ≠ l₀} → CompactSU N) :
    (splitLinkEquiv N l₀).symm (u, v) l = v ⟨l, h⟩ := by simp [splitLinkEquiv, h]

/-- Haar-measure reduction for any continuous function of the rectangular holonomy `rectLoopHol4D`. -/
lemma integral_rectLoopHol4D_eq_haar {N : ℕ} {L : Fin 4 → ℕ} {R T : ℕ} (hR1 : 1 ≤ R) (hT1 : 1 ≤ T)
    (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1))
    (f : CompactSU N → ℝ) (hf : Continuous f) :
    ∫ U : Config4D N L, f (rectLoopHol4D N hR hT y₀ z₀ U) ∂(μConfig4D N L) = ∫ g : CompactSU N, f g ∂(suNHaarMeasure N) := by
  let l₀ : Link4D L := rectLink0 hR y₀ z₀ ⟨0, by omega⟩ 0
  have hcont : Continuous (fun U : Config4D N L => f (rectLoopHol4D N hR hT y₀ z₀ U)) :=
    hf.comp ((((continuous_prodPath fun x => continuous_apply (rectLink0 hR y₀ z₀ x 0)).mul
      (continuous_prodPath fun t => continuous_apply (rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t))).mul
      (continuous_prodPath fun x => continuous_apply (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩)).inv).mul
      (continuous_prodPath fun t => continuous_apply (rectLink3 hT y₀ z₀ 0 t)).inv)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hInt : Integrable (fun z => f (rectLoopHol4D N hR hT y₀ z₀ ((splitLinkEquiv N l₀).symm z)))
      ((suNHaarMeasure N).prod (Measure.pi fun _ : {l : Link4D L // l ≠ l₀} => suNHaarMeasure N)) :=
    Integrable.of_bound (hcont.measurable.comp (splitLinkEquiv N l₀).symm.measurable).aestronglyMeasurable M (Filter.Eventually.of_forall fun z => hM _ (Set.mem_univ _))
  rw [← (measurePreserving_splitLinkEquiv_symm N l₀).integral_comp' (g := fun U => f (rectLoopHol4D N hR hT y₀ z₀ U)), integral_prod_symm _ hInt]
  have hne1 : ∀ x : Fin (R - 1), rectLink0 hR y₀ z₀ ⟨x.1 + 1, by omega⟩ 0 ≠ l₀ := fun x h => by
    have := congrArg Fin.val (congrFun (congrArg (fun l : Link4D L => l.2.1) h) 0); simp [rectLink0, site03, l₀] at this
  have hne2 : ∀ t : Fin T, rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t ≠ l₀ := fun t h => by
    simpa [l₀, rectLink3, rectLink0] using congrArg Sigma.fst h
  have hne3 : ∀ x : Fin R, rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩ ≠ l₀ := fun x h => by
    have := congrArg Fin.val (congrFun (congrArg (fun l : Link4D L => l.2.1) h) 3); simp [rectLink0, site03, l₀] at this; omega
  have hne4 : ∀ t : Fin T, rectLink3 hT y₀ z₀ 0 t ≠ l₀ := fun t h => by
    simpa [l₀, rectLink3, rectLink0] using congrArg Sigma.fst h
  have hInner : ∀ v : {l : Link4D L // l ≠ l₀} → CompactSU N, ∫ u, f (rectLoopHol4D N hR hT y₀ z₀ ((splitLinkEquiv N l₀).symm (u, v))) ∂(suNHaarMeasure N) = ∫ g, f g ∂(suNHaarMeasure N) := fun v => by
    let B : CompactSU N := prodPath (fun x : Fin (R - 1) => v ⟨rectLink0 hR y₀ z₀ ⟨x.1 + 1, by omega⟩ 0, hne1 x⟩) *
      prodPath (fun t : Fin T => v ⟨rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t, hne2 t⟩) *
      (prodPath (fun x : Fin R => v ⟨rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩, hne3 x⟩))⁻¹ *
      (prodPath (fun t : Fin T => v ⟨rectLink3 hT y₀ z₀ 0 t, hne4 t⟩))⁻¹
    have hfac : ∀ u : CompactSU N, rectLoopHol4D N hR hT y₀ z₀ ((splitLinkEquiv N l₀).symm (u, v)) = u * B := fun u => by
      unfold rectLoopHol4D; rw [prodPath_split_first hR1]
      change (splitLinkEquiv N l₀).symm (u, v) l₀ * _ * _ * _ * _ = u * B
      rw [splitLinkEquiv_symm_eq, mul_assoc, mul_assoc, mul_assoc]
      refine congrArg (u * ·) (by
        dsimp only [B]; rw [mul_assoc, mul_assoc]
        refine congrArg₂ (· * ·) (prodPath_congr fun x => splitLinkEquiv_symm_ne (hne1 x) u v) ?_
        refine congrArg₂ (· * ·) (prodPath_congr fun t => splitLinkEquiv_symm_ne (hne2 t) u v) ?_
        refine congrArg₂ (· * ·) (congrArg Inv.inv (prodPath_congr fun x => splitLinkEquiv_symm_ne (hne3 x) u v)) ?_
        exact congrArg Inv.inv (prodPath_congr fun t => splitLinkEquiv_symm_ne (hne4 t) u v))
    simp_rw [hfac]; exact integral_mul_right_eq_self (μ := suNHaarMeasure N) f B
  simp_rw [hInner]; rw [integral_const, probReal_univ, one_smul]

end

end EverythingIsALie.LatticeGauge.WilsonFermions4D
