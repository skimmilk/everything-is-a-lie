/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.PlaquettePerturbDecay
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.U1LocalAlgebra
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.Z2D4BulkExpectation

/-!
# Ambient Link-Set Distances, Shift-Distance Lower Bounds & Interior Plaquette Covers

Shared geometric helpers for transferring finite-box multi-plaquette exponential decay
(`ppConnCorr_uniform_exp_decay`) to arbitrary finite closed 1-chains (`ℤ₂`) and closed 1-currents
(`U(1)`) on ambient `ℤ⁴`:

1. **Ambient Link Distances (`linkDistZ4`, `linkSetDistZ4`, `linkSetDiameterZ4`):**
   4D `ℓ∞` base-site distance on `LinkZ4`, set-to-set minimum distance, and pairwise diameter.
2. **Universal Translation Distance Lower Bound (`shift_linkSetDistZ4_ge`,
   `exp_neg_linkSetDistZ4_shift_le`):** For any nonempty finite link sets `E₁, E₂ ⊆ LinkZ4`,
   any translation vector `w : SiteZ4`, and any coordinate `ρ : Fin 4`,
   `(w ρ).natAbs ≤ linkSetDiameterZ4 E₁ E₂ + linkSetDistZ4 E₁ (E₂.image (transLinkZ4Equiv w))`.
   Applies uniformly to Euclidean-time shifts (`ρ = 3`) and 3D spatial shifts (`ρ ∈ {0, 1, 2}`).
3. **Interior Link-to-Plaquette Cover (`coverPlaq4D`, `coverPlaqs4D`):** Maps any finite set of
   strictly interior links `B ⊆ Link4D L` (`∀ ρ, (e.2.1 ρ).1 < L ρ`) to a covering plaquette set
   `P ⊆ Plaq4D' L` with `B ⊆ plaqSetEdges P`, `P.card ≤ B.card`, and exact preservation of 4D `ℓ∞`
   set distance `plaqSetDist4D P₁ P₂ = linkSetDistZ4 (B₁.image (shiftedEmbedLink4D lo)) ...`.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SU2D4Coupled (plaqSetEdges)

noncomputable section

/-! ### 1. Ambient 4D Link Distances & Universal Shift-Distance Lower Bound -/

/-- Ambient 4D `ℓ∞` base-site distance between two links in `ℤ⁴`. -/
def linkDistZ4 (e₁ e₂ : LinkZ4) : ℕ :=
  (Finset.univ : Finset (Fin 4)).sup fun ρ => (e₁.2 ρ - e₂.2 ρ).natAbs

/-- Minimum 4D `ℓ∞` distance between two finite link sets in `ℤ⁴`. -/
def linkSetDistZ4 (E₁ E₂ : Finset LinkZ4) : ℕ :=
  if h : E₁.Nonempty ∧ E₂.Nonempty then
    (E₁ ×ˢ E₂).inf' (h.1.product h.2) fun x => linkDistZ4 x.1 x.2
  else 0

/-- Maximum 4D `ℓ∞` distance between pairs in `E₁ ×ˢ E₂`. -/
def linkSetDiameterZ4 (E₁ E₂ : Finset LinkZ4) : ℕ :=
  (E₁ ×ˢ E₂).sup fun x => linkDistZ4 x.1 x.2

lemma linkSetDistZ4_le_of_mem {E₁ E₂ : Finset LinkZ4} {e₁ e₂ : LinkZ4}
    (h₁ : e₁ ∈ E₁) (h₂ : e₂ ∈ E₂) : linkSetDistZ4 E₁ E₂ ≤ linkDistZ4 e₁ e₂ := by
  unfold linkSetDistZ4; rw [dif_pos ⟨⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩]
  have hMem : (e₁, e₂) ∈ E₁ ×ˢ E₂ := Finset.mem_product.mpr ⟨h₁, h₂⟩
  exact Finset.inf'_le (fun x : LinkZ4 × LinkZ4 => linkDistZ4 x.1 x.2) hMem

lemma exists_mem_eq_linkSetDistZ4 {E₁ E₂ : Finset LinkZ4} (h₁ : E₁.Nonempty) (h₂ : E₂.Nonempty) :
    ∃ e₁ ∈ E₁, ∃ e₂ ∈ E₂, linkDistZ4 e₁ e₂ = linkSetDistZ4 E₁ E₂ := by
  obtain ⟨⟨e₁, e₂⟩, hmem, hmin⟩ := Finset.exists_min_image (E₁ ×ˢ E₂)
    (fun x : LinkZ4 × LinkZ4 => linkDistZ4 x.1 x.2) (h₁.product h₂)
  rcases Finset.mem_product.mp hmem with ⟨he₁, he₂⟩
  refine ⟨e₁, he₁, e₂, he₂, le_antisymm ?_ (linkSetDistZ4_le_of_mem he₁ he₂)⟩
  unfold linkSetDistZ4; rw [dif_pos ⟨h₁, h₂⟩]
  exact Finset.le_inf' (h₁.product h₂) _ fun x hx => hmin x hx

/-- Universal shift-distance bound: translating `E₂` by `w : SiteZ4` separates `E₁` and `E₂ + w`
by at least `|w ρ| - linkSetDiameterZ4 E₁ E₂` along every coordinate `ρ : Fin 4`. -/
theorem shift_linkSetDistZ4_ge {E₁ E₂ : Finset LinkZ4} (h₁ : E₁.Nonempty) (h₂ : E₂.Nonempty)
    (w : SiteZ4) (ρ : Fin 4) :
    (w ρ).natAbs ≤ linkSetDiameterZ4 E₁ E₂ + linkSetDistZ4 E₁ (E₂.image (transLinkZ4Equiv w)) := by
  obtain ⟨e₁, he₁, e₂', he₂', hDist⟩ := exists_mem_eq_linkSetDistZ4 h₁ (h₂.image (transLinkZ4Equiv w))
  rcases Finset.mem_image.mp he₂' with ⟨e₂, he₂, rfl⟩
  have h1 : (e₁.2 ρ - (transLinkZ4Equiv w e₂).2 ρ).natAbs ≤ linkSetDistZ4 E₁ (E₂.image (transLinkZ4Equiv w)) := by
    rw [← hDist]; exact Finset.le_sup (f := fun σ : Fin 4 => (e₁.2 σ - (transLinkZ4Equiv w e₂).2 σ).natAbs) (Finset.mem_univ ρ)
  have h2 : (e₁.2 ρ - e₂.2 ρ).natAbs ≤ linkSetDiameterZ4 E₁ E₂ := by
    have hMem : (e₁, e₂) ∈ E₁ ×ˢ E₂ := Finset.mem_product.mpr ⟨he₁, he₂⟩
    exact (Finset.le_sup (f := fun σ : Fin 4 => (e₁.2 σ - e₂.2 σ).natAbs) (Finset.mem_univ ρ)).trans
      (Finset.le_sup (f := fun x : LinkZ4 × LinkZ4 => linkDistZ4 x.1 x.2) hMem)
  have hEq : w ρ = (e₁.2 ρ - e₂.2 ρ) - (e₁.2 ρ - (transLinkZ4Equiv w e₂).2 ρ) := by
    simp only [transLinkZ4Equiv_apply, transSiteZ4]; ring
  have hTri : (w ρ).natAbs ≤ (e₁.2 ρ - e₂.2 ρ).natAbs + (e₁.2 ρ - (transLinkZ4Equiv w e₂).2 ρ).natAbs := by
    rw [hEq]; omega
  omega

/-- Exponential form of `shift_linkSetDistZ4_ge`. -/
theorem exp_neg_linkSetDistZ4_shift_le {E₁ E₂ : Finset LinkZ4} (h₁ : E₁.Nonempty) (h₂ : E₂.Nonempty)
    (w : SiteZ4) (ρ : Fin 4) :
    Real.exp (-(linkSetDistZ4 E₁ (E₂.image (transLinkZ4Equiv w)) : ℝ)) ≤
      Real.exp (linkSetDiameterZ4 E₁ E₂ : ℝ) * Real.exp (-((w ρ).natAbs : ℝ)) := by
  rw [← Real.exp_add]
  have h := shift_linkSetDistZ4_ge h₁ h₂ w ρ
  have hR : ((w ρ).natAbs : ℝ) ≤
      (linkSetDiameterZ4 E₁ E₂ : ℝ) + (linkSetDistZ4 E₁ (E₂.image (transLinkZ4Equiv w)) : ℝ) := by
    exact_mod_cast h
  exact Real.exp_le_exp.mpr (by linarith)

lemma multiPlaqGapPrefactor_mono {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    multiPlaqGapPrefactor a₁ a₂ ≤ multiPlaqGapPrefactor b₁ b₂ := by
  unfold multiPlaqGapPrefactor
  have h1R : (a₁ : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast h₁
  have h12R : ((a₁ + a₂ : ℕ) : ℝ) ≤ ((b₁ + b₂ : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add h₁ h₂
  exact mul_le_mul
    (mul_le_mul (by linarith) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity))
    (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)

/-! ### 2. Interior Link-to-Plaquette Cover on Finite Boxes `Λ_L` -/

/-- Strict interiority of a link `e : Link4D L`: its base site lies strictly below `L ρ`
in every coordinate `ρ : Fin 4`, so `e` lies on a covering plaquette sharing its base site. -/
def LinkInterior4D {L : Fin 4 → ℕ} (e : Link4D L) : Prop :=
  ∀ ρ : Fin 4, (e.2.1 ρ).1 < L ρ

/-- Canonical covering plaquette of a strictly interior link `e : Link4D L`, sharing base site
`e.2.1` and containing `e` as one of its 4 boundary links. -/
def coverPlaq4D {L : Fin 4 → ℕ} (e : Link4D L) (hInt : LinkInterior4D e) : Plaq4D' L :=
  match e.1 with
  | ⟨0, _⟩ => ⟨0, 1, ⟨e.2.1, by decide, hInt 0, hInt 1⟩⟩
  | ⟨1, _⟩ => ⟨0, 1, ⟨e.2.1, by decide, hInt 0, hInt 1⟩⟩
  | ⟨2, _⟩ => ⟨0, 2, ⟨e.2.1, by decide, hInt 0, hInt 2⟩⟩
  | ⟨3, _⟩ => ⟨0, 3, ⟨e.2.1, by decide, hInt 0, hInt 3⟩⟩

lemma coverPlaq4D_base {L : Fin 4 → ℕ} (e : Link4D L) (hInt : LinkInterior4D e) :
    (coverPlaq4D e hInt).2.2.1 = e.2.1 := by
  rcases e with ⟨μ, ⟨v, hv⟩⟩; fin_cases μ <;> rfl

private lemma plaq4DEdges_mk {L : Fin 4 → ℕ} {μ ν : Fin 4} {v : Site4D L} {hlt : μ < ν}
    {hμ : (v μ).1 < L μ} {hν : (v ν).1 < L ν} :
    plaq4DEdges (⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ : Plaq4D' L) =
      {⟨μ, ⟨v, hμ⟩⟩, ⟨ν, ⟨stepSite v μ hμ, by simpa [stepSite, ne_of_gt hlt] using hν⟩⟩,
       ⟨μ, ⟨stepSite v ν hν, by simpa [stepSite, ne_of_lt hlt] using hμ⟩⟩, ⟨ν, ⟨v, hν⟩⟩} := rfl

lemma mem_plaq4DEdges_coverPlaq4D {L : Fin 4 → ℕ} (e : Link4D L) (hInt : LinkInterior4D e) :
    e ∈ plaq4DEdges (coverPlaq4D e hInt) := by
  rcases e with ⟨⟨i, hi⟩, ⟨v, hv⟩⟩
  interval_cases i
  · rw [show coverPlaq4D ⟨⟨0, hi⟩, ⟨v, hv⟩⟩ hInt = ⟨0, 1, ⟨v, by decide, hInt 0, hInt 1⟩⟩ from rfl,
      plaq4DEdges_mk (hlt := by decide) (hμ := hInt 0) (hν := hInt 1)]; simp
  · rw [show coverPlaq4D ⟨⟨1, hi⟩, ⟨v, hv⟩⟩ hInt = ⟨0, 1, ⟨v, by decide, hInt 0, hInt 1⟩⟩ from rfl,
      plaq4DEdges_mk (hlt := by decide) (hμ := hInt 0) (hν := hInt 1)]; simp
  · rw [show coverPlaq4D ⟨⟨2, hi⟩, ⟨v, hv⟩⟩ hInt = ⟨0, 2, ⟨v, by decide, hInt 0, hInt 2⟩⟩ from rfl,
      plaq4DEdges_mk (hlt := by decide) (hμ := hInt 0) (hν := hInt 2)]; simp
  · rw [show coverPlaq4D ⟨⟨3, hi⟩, ⟨v, hv⟩⟩ hInt = ⟨0, 3, ⟨v, by decide, hInt 0, hInt 3⟩⟩ from rfl,
      plaq4DEdges_mk (hlt := by decide) (hμ := hInt 0) (hν := hInt 3)]; simp

/-- Covering plaquette finset for a strictly interior finite link set `B ⊆ Link4D L`. -/
def coverPlaqs4D {L : Fin 4 → ℕ} (B : Finset (Link4D L))
    (hInt : ∀ e ∈ B, LinkInterior4D e) : Finset (Plaq4D' L) :=
  B.attach.image fun e => coverPlaq4D e.1 (hInt e.1 e.2)

lemma card_coverPlaqs4D_le {L : Fin 4 → ℕ} (B : Finset (Link4D L))
    (hInt : ∀ e ∈ B, LinkInterior4D e) : (coverPlaqs4D B hInt).card ≤ B.card :=
  (Finset.card_image_le).trans (by simp)

lemma subset_plaqSetEdges_coverPlaqs4D {L : Fin 4 → ℕ} (B : Finset (Link4D L))
    (hInt : ∀ e ∈ B, LinkInterior4D e) : B ⊆ plaqSetEdges (coverPlaqs4D B hInt) := fun e he =>
  Finset.mem_biUnion.mpr ⟨coverPlaq4D e (hInt e he),
    Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩,
    mem_plaq4DEdges_coverPlaq4D e (hInt e he)⟩

lemma plaqDist4D_coverPlaq4D_eq_linkDistZ4 (lo : SiteZ4) {L : Fin 4 → ℕ}
    {e₁ e₂ : Link4D L} (h₁ : LinkInterior4D e₁) (h₂ : LinkInterior4D e₂) :
    plaqDist4D (coverPlaq4D e₁ h₁) (coverPlaq4D e₂ h₂) =
      linkDistZ4 (shiftedEmbedLink4D lo e₁) (shiftedEmbedLink4D lo e₂) := by
  unfold plaqDist4D linkDistZ4
  refine Finset.sup_congr rfl fun ρ _ => ?_
  rw [coverPlaq4D_base, coverPlaq4D_base]
  simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D, natDist]
  omega

/-- Exact preservation of 4D `ℓ∞` set distance under `coverPlaqs4D` and `shiftedEmbedLink4D lo`. -/
theorem plaqSetDist4D_coverPlaqs4D_eq_linkSetDistZ4 (lo : SiteZ4) {L : Fin 4 → ℕ}
    (B₁ B₂ : Finset (Link4D L))
    (h₁ : ∀ e ∈ B₁, LinkInterior4D e) (h₂ : ∀ e ∈ B₂, LinkInterior4D e) :
    plaqSetDist4D (coverPlaqs4D B₁ h₁) (coverPlaqs4D B₂ h₂) =
      linkSetDistZ4 (B₁.image (shiftedEmbedLink4D lo)) (B₂.image (shiftedEmbedLink4D lo)) := by
  unfold plaqSetDist4D linkSetDistZ4
  have hNe₁ : (coverPlaqs4D B₁ h₁).Nonempty ↔ (B₁.image (shiftedEmbedLink4D lo)).Nonempty := by
    simp [coverPlaqs4D]
  have hNe₂ : (coverPlaqs4D B₂ h₂).Nonempty ↔ (B₂.image (shiftedEmbedLink4D lo)).Nonempty := by
    simp [coverPlaqs4D]
  by_cases h : (B₁.image (shiftedEmbedLink4D lo)).Nonempty ∧ (B₂.image (shiftedEmbedLink4D lo)).Nonempty
  · rw [dif_pos ⟨hNe₁.mpr h.1, hNe₂.mpr h.2⟩, dif_pos h]
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]; rintro ⟨x₁, x₂⟩ hx
      rcases Finset.mem_product.mp hx with ⟨hx₁, hx₂⟩
      rcases Finset.mem_image.mp hx₁ with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨e₂, he₂, rfl⟩
      have hm : (coverPlaq4D e₁ (h₁ e₁ he₁), coverPlaq4D e₂ (h₂ e₂ he₂)) ∈
          coverPlaqs4D B₁ h₁ ×ˢ coverPlaqs4D B₂ h₂ :=
        Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨⟨e₁, he₁⟩, Finset.mem_attach _ _, rfl⟩,
          Finset.mem_image.mpr ⟨⟨e₂, he₂⟩, Finset.mem_attach _ _, rfl⟩⟩
      exact (Finset.inf'_le (fun y : Plaq4D' L × Plaq4D' L => plaqDist4D y.1 y.2) hm).trans_eq
        (plaqDist4D_coverPlaq4D_eq_linkDistZ4 lo (h₁ e₁ he₁) (h₂ e₂ he₂))
    · rw [Finset.le_inf'_iff]; rintro ⟨p₁, p₂⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
      rcases Finset.mem_image.mp hp₁ with ⟨⟨e₁, he₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨⟨e₂, he₂⟩, _, rfl⟩
      have hm : (shiftedEmbedLink4D lo e₁, shiftedEmbedLink4D lo e₂) ∈
          B₁.image (shiftedEmbedLink4D lo) ×ˢ B₂.image (shiftedEmbedLink4D lo) :=
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he₁, Finset.mem_image_of_mem _ he₂⟩
      exact (Finset.inf'_le (fun x : LinkZ4 × LinkZ4 => linkDistZ4 x.1 x.2) hm).trans_eq
        (plaqDist4D_coverPlaq4D_eq_linkDistZ4 lo (h₁ e₁ he₁) (h₂ e₂ he₂)).symm
  · rw [dif_neg (fun ⟨a, b⟩ => h ⟨hNe₁.mp a, hNe₂.mp b⟩), dif_neg h]

end
end SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
