/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.Z2LinkMidBox

/-!
# Plaquette Partition & Crossing-Plaquette Character Expansion Across `t = 1/2` for 4D `ℤ₂`

Partitions `Z2D4.Plaq4D (z2LinkMidL n)` into crossing (`t_box = n`, temporal), positive-half
(`t_box ≥ n + 1`), and negative-half plaquettes, proving the exact crossing-plaquette character
expansion `boltzmannWeight4D_linkMid_expand`:

`boltzmannWeight4D β (mergeLinkMidZ2 n uCut uPlus uMinus) =`
`  posWtZ2 n β uPlus * posWtZ2 n β uMinus * (Real.cosh β) ^ |CutPlaq| *`
`  ∑ S : Finset (CutPlaqMidZ2 n), (Real.tanh β) ^ S.card * ...`
-/

namespace SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2

noncomputable section

section PlaqSplitZ2

variable (n : ℕ)

def isCutPlaqMidZ2 (p : Z2D4.Plaq4D (z2LinkMidL n)) : Prop := p.2.1 = 3 ∧ (p.2.2.1 3).1 = n
def isPosPlaqMidZ2 (p : Z2D4.Plaq4D (z2LinkMidL n)) : Prop := n + 1 ≤ (p.2.2.1 3).1
def isNegPlaqMidZ2 (p : Z2D4.Plaq4D (z2LinkMidL n)) : Prop :=
  (p.2.1 ≠ 3 ∧ (p.2.2.1 3).1 ≤ n) ∨ (p.2.1 = 3 ∧ (p.2.2.1 3).1 < n)

instance instDecIsCutPlaqMidZ2 : DecidablePred (isCutPlaqMidZ2 n) := fun _ => by unfold isCutPlaqMidZ2; infer_instance
instance instDecIsPosPlaqMidZ2 : DecidablePred (isPosPlaqMidZ2 n) := fun _ => by unfold isPosPlaqMidZ2; infer_instance
instance instDecIsNegPlaqMidZ2 : DecidablePred (isNegPlaqMidZ2 n) := fun _ => by unfold isNegPlaqMidZ2; infer_instance

/-- Positive-half plaquette Boltzmann weight (depends only on `uPlus`). -/
def posWtZ2 (β : ℝ) (uPlus : PosLinkMidZ2 n → ZMod 2) : ℝ :=
  ∏ p ∈ Finset.univ.filter (isPosPlaqMidZ2 n),
    Real.exp (β * z2Spin (plaqZ2_4D (mergeLinkMidZ2 n 0 uPlus 0) p))

/-- Crossing temporal plaquettes straddling `t = 1/2`. -/
abbrev CutPlaqMidZ2 (n : ℕ) := { p : Z2D4.Plaq4D (z2LinkMidL n) // isCutPlaqMidZ2 n p }

/-- Top (`t_box = n + 1`), left, and right edges of a crossing plaquette `p : CutPlaqMidZ2 n`. -/
def topCutEdgeZ2 (p : CutPlaqMidZ2 n) : PosLinkMidZ2 n :=
  ⟨⟨p.1.1, ⟨stepSite p.1.2.2.1 p.1.2.1 p.1.2.2.2.2.2, by
    simpa [stepSite, ne_of_lt p.1.2.2.2.1] using p.1.2.2.2.2.1⟩⟩, by
    rcases p with ⟨⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩, h3, ht⟩
    dsimp only at h3 ht ⊢; subst h3
    unfold isPosLinkMidZ2; simp only [stepSite, Function.update_self]; omega⟩

def leftCutEdgeZ2 (p : CutPlaqMidZ2 n) : CutLinkMidZ2 n :=
  ⟨⟨p.1.2.1, ⟨p.1.2.2.1, p.1.2.2.2.2.2⟩⟩, ⟨p.2.1, p.2.2⟩⟩

def rightCutEdgeZ2 (p : CutPlaqMidZ2 n) : CutLinkMidZ2 n :=
  ⟨⟨p.1.2.1, ⟨stepSite p.1.2.2.1 p.1.1 p.1.2.2.2.2.1, by
    simpa [stepSite, ne_of_gt p.1.2.2.2.1] using p.1.2.2.2.2.2⟩⟩, by
    rcases p with ⟨⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩, h3, ht⟩
    dsimp only at h3 ht ⊢; subst h3
    have hne : (3 : Fin 4) ≠ μ := (ne_of_lt hlt).symm
    exact ⟨rfl, by simp only [stepSite, Function.update_of_ne hne, ht]⟩⟩

private def reflectLinkMidPlaqZ2 : Z2D4.Plaq4D (z2LinkMidL n) → Z2D4.Plaq4D (z2LinkMidL n)
  | ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ =>
    if h3 : ν = 3 then
      ⟨μ, 3, ⟨reflectLinkMidTimeEdgeZ2 n v (h3 ▸ hν), h3 ▸ hlt,
        by have hμ3 : μ ≠ 3 := fun h => by subst h; exact absurd (h3 ▸ hlt) (lt_irrefl _)
           simpa [hμ3] using hμ,
        reflectLinkMidTimeEdgeZ2_lt n v (h3 ▸ hν)⟩⟩
    else
      ⟨μ, ν, ⟨reflectLinkMidSiteZ2 n v, hlt,
        by have hμ3 : μ ≠ 3 := fun h => by subst h; exact absurd hlt (not_lt.mpr (Fin.le_last ν))
           simpa [hμ3] using hμ,
        by simpa [h3] using hν⟩⟩

private lemma reflectLinkMidPlaqZ2_three {μ : Fin 4} {v : Site4D (z2LinkMidL n)}
    (hlt : μ < 3) (hμ : (v μ).1 < z2LinkMidL n μ) (hν : (v 3).1 < z2LinkMidL n 3) :
    reflectLinkMidPlaqZ2 n ⟨μ, 3, ⟨v, hlt, hμ, hν⟩⟩ =
      ⟨μ, 3, ⟨reflectLinkMidTimeEdgeZ2 n v hν, hlt, by simpa [ne_of_lt hlt] using hμ,
        reflectLinkMidTimeEdgeZ2_lt n v hν⟩⟩ := by
  dsimp only [reflectLinkMidPlaqZ2]; rw [dif_pos rfl]

private lemma reflectLinkMidPlaqZ2_spatial {μ ν : Fin 4} (h3 : ν ≠ 3) {v : Site4D (z2LinkMidL n)}
    (hlt : μ < ν) (hμ : (v μ).1 < z2LinkMidL n μ) (hν : (v ν).1 < z2LinkMidL n ν) :
    reflectLinkMidPlaqZ2 n ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ =
      ⟨μ, ν, ⟨reflectLinkMidSiteZ2 n v, hlt,
        by have hμ3 : μ ≠ 3 := fun h => by subst h; exact absurd hlt (not_lt.mpr (Fin.le_last ν))
           simpa [hμ3] using hμ, by simpa [h3] using hν⟩⟩ := by
  dsimp only [reflectLinkMidPlaqZ2]; rw [dif_neg h3]

private lemma reflectLinkMidPlaqZ2_invol (p : Z2D4.Plaq4D (z2LinkMidL n)) :
    reflectLinkMidPlaqZ2 n (reflectLinkMidPlaqZ2 n p) = p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; by_cases h3 : ν = 3
  · subst h3
    rw [reflectLinkMidPlaqZ2_three n hlt hμ hν,
      reflectLinkMidPlaqZ2_three n hlt (by simpa [ne_of_lt hlt] using hμ)
        (reflectLinkMidTimeEdgeZ2_lt n v hν)]
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext (reflectLinkMidTimeEdgeZ2_invol n v hν)))))
  · have hμ3 : μ ≠ 3 := fun h => by subst h; exact absurd hlt (not_lt.mpr (Fin.le_last ν))
    rw [reflectLinkMidPlaqZ2_spatial n h3 hlt hμ hν,
      reflectLinkMidPlaqZ2_spatial n h3 hlt (by simpa [hμ3] using hμ) (by simpa [h3] using hν)]
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext (reflectLinkMidSiteZ2_invol n v)))))

private lemma isPosPlaqMidZ2_reflect_iff (p : Z2D4.Plaq4D (z2LinkMidL n)) :
    isPosPlaqMidZ2 n (reflectLinkMidPlaqZ2 n p) ↔ isNegPlaqMidZ2 n p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; unfold isPosPlaqMidZ2 isNegPlaqMidZ2
  by_cases h3 : ν = 3
  · subst h3; rw [reflectLinkMidPlaqZ2_three n hlt hμ hν]
    simp only [reflectLinkMidTimeEdgeZ2_three, ne_eq, not_true_eq_false, false_and, true_and, false_or]
    have : (v 3).1 < 2 * n + 1 := by simpa [z2LinkMidL] using hν
    omega
  · rw [reflectLinkMidPlaqZ2_spatial n h3 hlt hμ hν]
    simp only [reflectLinkMidSiteZ2_three, h3, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    have := site_t_le_z2LinkMid n v; omega

private lemma plaqZ2_4D_reflectLinkMidConfig (U : Z2Config4D (z2LinkMidL n))
    (p : Z2D4.Plaq4D (z2LinkMidL n)) :
    plaqZ2_4D (reflectLinkMidConfigZ2 n U) p = plaqZ2_4D U (reflectLinkMidPlaqZ2 n p) := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  have hμ3 : μ ≠ 3 := fun h => by subst h; exact absurd hlt (not_lt.mpr (Fin.le_last ν))
  by_cases h3 : ν = 3
  · subst h3
    rw [reflectLinkMidPlaqZ2_three n hlt hμ hν, plaqZ2_4D_eq_four_sum, plaqZ2_4D_eq_four_sum]
    dsimp only [reflectLinkMidConfigZ2]
    have ht : (v 3).1 < 2 * n + 1 := by simpa [z2LinkMidL] using hν
    have hμ' : (reflectLinkMidTimeEdgeZ2 n v hν μ).1 < z2LinkMidL n μ := by simpa [hμ3] using hμ
    have hL1 : reflectLinkMidLinkZ2 n ⟨μ, ⟨v, hμ⟩⟩ =
        ⟨μ, ⟨stepSite (reflectLinkMidTimeEdgeZ2 n v hν) 3 (reflectLinkMidTimeEdgeZ2_lt n v hν),
          by unfold stepSite; rw [Function.update_of_ne hμ3]; exact hμ'⟩⟩ := by
      rw [reflectLinkMidLinkZ2_spatial n hμ3]
      exact link4D_mk_eq_lm (funext fun ρ => by
        by_cases hρ : ρ = 3
        · subst hρ; apply Fin.ext; simp only [reflectLinkMidSiteZ2_three, stepSite, Function.update_self,
            reflectLinkMidTimeEdgeZ2_three]; omega
        · unfold stepSite; rw [reflectLinkMidSiteZ2_ne n _ hρ, Function.update_of_ne hρ,
            reflectLinkMidTimeEdgeZ2_ne n _ _ hρ])
    have hL2 : reflectLinkMidLinkZ2 n ⟨3, ⟨stepSite v μ hμ, by unfold stepSite; rw [Function.update_of_ne hμ3.symm]; exact hν⟩⟩ =
        ⟨3, ⟨stepSite (reflectLinkMidTimeEdgeZ2 n v hν) μ hμ',
          by unfold stepSite; rw [Function.update_of_ne hμ3.symm]; exact reflectLinkMidTimeEdgeZ2_lt n v hν⟩⟩ := by
      rw [reflectLinkMidLinkZ2_three]
      exact link4D_mk_eq_lm (funext fun ρ => by
        by_cases hρ3 : ρ = 3
        · subst hρ3; apply Fin.ext; simp [stepSite, Function.update_of_ne hμ3.symm]
        · by_cases hρμ : ρ = μ
          · subst hρμ; apply Fin.ext; simp [stepSite, hρ3]
          · simp [stepSite, Function.update_of_ne hρμ, hρ3])
    have hL3 : reflectLinkMidLinkZ2 n ⟨μ, ⟨stepSite v 3 hν,
        by unfold stepSite; rw [Function.update_of_ne hμ3]; exact hμ⟩⟩ =
        ⟨μ, ⟨reflectLinkMidTimeEdgeZ2 n v hν, hμ'⟩⟩ := by
      rw [reflectLinkMidLinkZ2_spatial n hμ3]
      exact link4D_mk_eq_lm (funext fun ρ => by
        by_cases hρ : ρ = 3
        · subst hρ; apply Fin.ext; simp only [reflectLinkMidSiteZ2_three, stepSite, Function.update_self,
            reflectLinkMidTimeEdgeZ2_three]; omega
        · unfold stepSite; rw [reflectLinkMidSiteZ2_ne n _ hρ, Function.update_of_ne hρ,
            reflectLinkMidTimeEdgeZ2_ne n _ _ hρ])
    have hL4 : reflectLinkMidLinkZ2 n ⟨3, ⟨v, hν⟩⟩ =
        ⟨3, ⟨reflectLinkMidTimeEdgeZ2 n v hν, reflectLinkMidTimeEdgeZ2_lt n v hν⟩⟩ :=
      reflectLinkMidLinkZ2_three n
    have h4eq : ∀ a b c d a' b' c' d' : ZMod 2,
        a = c' → b = b' → c = a' → d = d' → a + b + c + d = a' + b' + c' + d' := by
      rintro a b c d a' b' c' d' rfl rfl rfl rfl; ring
    exact h4eq _ _ _ _ _ _ _ _ (congrArg U hL1) (congrArg U hL2) (congrArg U hL3) (congrArg U hL4)
  · rw [reflectLinkMidPlaqZ2_spatial n h3 hlt hμ hν, plaqZ2_4D_eq_four_sum, plaqZ2_4D_eq_four_sum]
    dsimp only [reflectLinkMidConfigZ2]
    have hStep : ∀ (α : Fin 4) (hα3 : α ≠ 3) (hα : (v α).1 < z2LinkMidL n α),
        reflectLinkMidSiteZ2 n (stepSite v α hα) =
          stepSite (reflectLinkMidSiteZ2 n v) α (by simpa [hα3] using hα) := fun α hα3 hα => by
      funext ρ; by_cases hρ3 : ρ = 3
      · subst hρ3; apply Fin.ext; simp [stepSite, Function.update_of_ne hα3.symm]
      · by_cases hρα : ρ = α
        · subst hρα; apply Fin.ext; simp [stepSite, hρ3]
        · simp [stepSite, Function.update_of_ne hρα, hρ3]
    have hL1 : reflectLinkMidLinkZ2 n ⟨μ, ⟨v, hμ⟩⟩ = ⟨μ, ⟨reflectLinkMidSiteZ2 n v, by simpa [hμ3] using hμ⟩⟩ :=
      reflectLinkMidLinkZ2_spatial n hμ3
    have hL2 : reflectLinkMidLinkZ2 n ⟨ν, ⟨stepSite v μ hμ, by simpa [stepSite, ne_of_gt hlt] using hν⟩⟩ =
        ⟨ν, ⟨stepSite (reflectLinkMidSiteZ2 n v) μ (by simpa [hμ3] using hμ),
          by simpa [stepSite, ne_of_gt hlt] using (by simpa [h3] using hν : (reflectLinkMidSiteZ2 n v ν).1 < z2LinkMidL n ν)⟩⟩ := by
      rw [reflectLinkMidLinkZ2_spatial n h3]; exact link4D_mk_eq_lm (hStep μ hμ3 hμ)
    have hL3 : reflectLinkMidLinkZ2 n ⟨μ, ⟨stepSite v ν hν, by simpa [stepSite, ne_of_lt hlt] using hμ⟩⟩ =
        ⟨μ, ⟨stepSite (reflectLinkMidSiteZ2 n v) ν (by simpa [h3] using hν),
          by simpa [stepSite, ne_of_lt hlt] using (by simpa [hμ3] using hμ : (reflectLinkMidSiteZ2 n v μ).1 < z2LinkMidL n μ)⟩⟩ := by
      rw [reflectLinkMidLinkZ2_spatial n hμ3]; exact link4D_mk_eq_lm (hStep ν h3 hν)
    have hL4 : reflectLinkMidLinkZ2 n ⟨ν, ⟨v, hν⟩⟩ = ⟨ν, ⟨reflectLinkMidSiteZ2 n v, by simpa [h3] using hν⟩⟩ :=
      reflectLinkMidLinkZ2_spatial n h3
    have h4eq : ∀ a b c d a' b' c' d' : ZMod 2,
        a = a' → b = b' → c = c' → d = d' → a + b + c + d = a' + b' + c' + d' := by
      rintro a b c d a' b' c' d' rfl rfl rfl rfl; rfl
    exact h4eq _ _ _ _ _ _ _ _ (congrArg U hL1) (congrArg U hL2) (congrArg U hL3) (congrArg U hL4)

private lemma plaqZ2_4D_merge_pos (uCut : CutLinkMidZ2 n → ZMod 2)
    (uPlus uMinus : PosLinkMidZ2 n → ZMod 2) {p : Z2D4.Plaq4D (z2LinkMidL n)} (hp : isPosPlaqMidZ2 n p) :
    plaqZ2_4D (mergeLinkMidZ2 n uCut uPlus uMinus) p =
      plaqZ2_4D (mergeLinkMidZ2 n 0 uPlus 0) p := by
  have hEdge : ∀ e ∈ plaq4DEdges p, isPosLinkMidZ2 n e := by
    rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
    unfold isPosPlaqMidZ2 at hp; dsimp only at hp
    simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton]
    rintro e (rfl | rfl | rfl | rfl)
    · exact hp
    · unfold isPosLinkMidZ2
      by_cases hμ3 : μ = 3
      · subst hμ3; dsimp only; unfold stepSite; rw [Function.update_self]; dsimp only; omega
      · dsimp only; unfold stepSite; rw [Function.update_of_ne (Ne.symm hμ3)]; exact hp
    · unfold isPosLinkMidZ2
      by_cases hν3 : ν = 3
      · subst hν3; dsimp only; unfold stepSite; rw [Function.update_self]; dsimp only; omega
      · dsimp only; unfold stepSite; rw [Function.update_of_ne (Ne.symm hν3)]; exact hp
    · exact hp
  unfold plaqZ2_4D; refine Finset.sum_congr rfl fun e he => ?_
  have hpe := hEdge e he
  have hce : ¬ isCutLinkMidZ2 n e := fun h => by unfold isPosLinkMidZ2 at hpe; rw [h.2] at hpe; omega
  simp only [mergeLinkMidZ2, dif_neg hce, dif_pos hpe]

private lemma z2Spin_plaq_merge_cut (uCut : CutLinkMidZ2 n → ZMod 2)
    (uPlus uMinus : PosLinkMidZ2 n → ZMod 2) (p : CutPlaqMidZ2 n) :
    z2Spin (plaqZ2_4D (mergeLinkMidZ2 n uCut uPlus uMinus) p.1) =
      z2Spin (uPlus (topCutEdgeZ2 n p)) * z2Spin (uMinus (topCutEdgeZ2 n p)) *
      z2Spin (uCut (leftCutEdgeZ2 n p)) * z2Spin (uCut (rightCutEdgeZ2 n p)) := by
  rcases p with ⟨⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩, h3, ht⟩
  dsimp only at h3 ht; subst h3
  have hμ3 : μ ≠ 3 := ne_of_lt hlt
  let pC : CutPlaqMidZ2 n := ⟨⟨μ, 3, ⟨v, hlt, hμ, hν⟩⟩, ⟨rfl, ht⟩⟩
  have hBot : mergeLinkMidZ2 n uCut uPlus uMinus ⟨μ, ⟨v, hμ⟩⟩ = uMinus (topCutEdgeZ2 n pC) := by
    have hc : ¬ isCutLinkMidZ2 n ⟨μ, ⟨v, hμ⟩⟩ := fun h => hμ3 h.1
    have hp' : ¬ isPosLinkMidZ2 n ⟨μ, ⟨v, hμ⟩⟩ := fun h => by
      unfold isPosLinkMidZ2 at h; change n + 1 ≤ (v 3).1 at h; omega
    unfold mergeLinkMidZ2; rw [dif_neg hc, dif_neg hp']
    congr 1; apply Subtype.ext; dsimp only; rw [reflectLinkMidLinkZ2_spatial n hμ3]
    refine link4D_mk_eq_lm (funext fun ρ => ?_)
    dsimp only [pC, topCutEdgeZ2]
    by_cases hρ : ρ = 3
    · subst hρ; apply Fin.ext; rw [reflectLinkMidSiteZ2_three]; unfold stepSite; rw [Function.update_self]; dsimp only; omega
    · rw [reflectLinkMidSiteZ2_ne n _ hρ]; unfold stepSite; rw [Function.update_of_ne hρ]
  have hTop : mergeLinkMidZ2 n uCut uPlus uMinus (topCutEdgeZ2 n pC).1 = uPlus (topCutEdgeZ2 n pC) := by
    have hpe := (topCutEdgeZ2 n pC).2
    have hce : ¬ isCutLinkMidZ2 n (topCutEdgeZ2 n pC).1 := fun h => by
      unfold isPosLinkMidZ2 at hpe; rw [h.2] at hpe; omega
    simp only [mergeLinkMidZ2, dif_neg hce, dif_pos hpe]
  have hLeft : mergeLinkMidZ2 n uCut uPlus uMinus (leftCutEdgeZ2 n pC).1 = uCut (leftCutEdgeZ2 n pC) := by
    simp only [mergeLinkMidZ2, dif_pos (leftCutEdgeZ2 n pC).2]
  have hRight : mergeLinkMidZ2 n uCut uPlus uMinus (rightCutEdgeZ2 n pC).1 = uCut (rightCutEdgeZ2 n pC) := by
    simp only [mergeLinkMidZ2, dif_pos (rightCutEdgeZ2 n pC).2]
  rw [plaqZ2_4D_eq_four_sum]
  change z2Spin (mergeLinkMidZ2 n uCut uPlus uMinus ⟨μ, ⟨v, hμ⟩⟩ +
    mergeLinkMidZ2 n uCut uPlus uMinus (rightCutEdgeZ2 n pC).1 +
    mergeLinkMidZ2 n uCut uPlus uMinus (topCutEdgeZ2 n pC).1 +
    mergeLinkMidZ2 n uCut uPlus uMinus (leftCutEdgeZ2 n pC).1) = _
  rw [hBot, hRight, hTop, hLeft, z2Spin_add, z2Spin_add, z2Spin_add]; ring

private lemma prod_exp_tanh_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (f : ι → ZMod 2) :
    (∏ i : ι, Real.exp (β * z2Spin (f i))) =
      (Real.cosh β) ^ Fintype.card ι *
        ∑ S : Finset ι, (Real.tanh β) ^ S.card * ∏ i ∈ S, z2Spin (f i) := by
  have hE : ∀ i : ι, Real.exp (β * z2Spin (f i)) = Real.cosh β * (Real.tanh β * z2Spin (f i) + 1) :=
    fun i => by
      rw [exp_mul_z2Spin, Real.tanh_eq_sinh_div_cosh]
      have hC := ne_of_gt (Real.cosh_pos β); field_simp [hC]; ring
  simp_rw [hE, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  rw [Finset.prod_add, show (Finset.univ : Finset ι).powerset = Finset.univ by ext S; simp]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]

/-- **Exact Crossing-Plaquette Character Expansion of `boltzmannWeight4D` Across `t = 1/2`.** -/
theorem boltzmannWeight4D_linkMid_expand (β : ℝ) (uCut : CutLinkMidZ2 n → ZMod 2)
    (uPlus uMinus : PosLinkMidZ2 n → ZMod 2) :
    boltzmannWeight4D β (mergeLinkMidZ2 n uCut uPlus uMinus) =
      posWtZ2 n β uPlus * posWtZ2 n β uMinus * (Real.cosh β) ^ Fintype.card (CutPlaqMidZ2 n) *
      ∑ S : Finset (CutPlaqMidZ2 n), (Real.tanh β) ^ S.card *
        (∏ p ∈ S, z2Spin (uPlus (topCutEdgeZ2 n p))) *
        (∏ p ∈ S, z2Spin (uMinus (topCutEdgeZ2 n p))) *
        (∏ p ∈ S, z2Spin (uCut (leftCutEdgeZ2 n p)) * z2Spin (uCut (rightCutEdgeZ2 n p))) := by
  let U := mergeLinkMidZ2 n uCut uPlus uMinus
  let Sc := Finset.univ.filter (isCutPlaqMidZ2 n)
  let Sp := Finset.univ.filter (isPosPlaqMidZ2 n)
  let Sn := Finset.univ.filter (isNegPlaqMidZ2 n)
  have hDcp : Disjoint Sc Sp := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
    unfold isPosPlaqMidZ2 at b; rw [a.2] at b; omega
  have hDcpn : Disjoint (Sc ∪ Sp) Sn := Finset.disjoint_left.mpr fun p h1 h2 => by
    have c := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have a := (Finset.mem_filter.mp h1).2; rcases c with ⟨h3, _⟩ | ⟨_, hlt⟩
      · exact h3 a.1
      · rw [a.2] at hlt; omega
    · have b := (Finset.mem_filter.mp h1).2; unfold isPosPlaqMidZ2 at b
      rcases c with ⟨_, hle⟩ | ⟨_, hlt⟩ <;> omega
  have hUniv : (Finset.univ : Finset (Z2D4.Plaq4D (z2LinkMidL n))) = (Sc ∪ Sp) ∪ Sn := by
    ext p; simp only [Sc, Sp, Sn, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    unfold isCutPlaqMidZ2 isPosPlaqMidZ2 isNegPlaqMidZ2
    by_cases h3 : p.2.1 = 3
    · rcases lt_trichotomy (p.2.2.1 3).1 n with ht | ht | ht
      · exact Or.inr (Or.inr ⟨h3, ht⟩)
      · exact Or.inl (Or.inl ⟨h3, ht⟩)
      · exact Or.inl (Or.inr (by omega))
    · by_cases ht : (p.2.2.1 3).1 ≤ n
      · exact Or.inr (Or.inl ⟨h3, ht⟩)
      · exact Or.inl (Or.inr (by omega))
  have hExpProd : boltzmannWeight4D β U =
      ∏ p : Z2D4.Plaq4D (z2LinkMidL n), Real.exp (β * z2Spin (plaqZ2_4D U p)) := by
    unfold boltzmannWeight4D; rw [Finset.mul_sum, Real.exp_sum]
  rw [hExpProd, hUniv, Finset.prod_union hDcpn, Finset.prod_union hDcp]
  have hPos : (∏ p ∈ Sp, Real.exp (β * z2Spin (plaqZ2_4D U p))) = posWtZ2 n β uPlus :=
    Finset.prod_congr rfl fun p hp => by
      dsimp only [U]; rw [plaqZ2_4D_merge_pos n uCut uPlus uMinus (Finset.mem_filter.mp hp).2]
  have hNeg : (∏ p ∈ Sn, Real.exp (β * z2Spin (plaqZ2_4D U p))) = posWtZ2 n β uMinus := by
    refine Finset.prod_bij (fun p _ => reflectLinkMidPlaqZ2 n p)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isPosPlaqMidZ2_reflect_iff n p).mpr (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h => by have := congrArg (reflectLinkMidPlaqZ2 n) h; rwa [reflectLinkMidPlaqZ2_invol, reflectLinkMidPlaqZ2_invol] at this)
      (fun p hp => ⟨reflectLinkMidPlaqZ2 n p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := isPosPlaqMidZ2_reflect_iff n (reflectLinkMidPlaqZ2 n p)
        rw [reflectLinkMidPlaqZ2_invol] at h; exact h.mp (Finset.mem_filter.mp hp).2⟩,
        reflectLinkMidPlaqZ2_invol n p⟩)
      (fun p hp => ?_)
    have hpR : isPosPlaqMidZ2 n (reflectLinkMidPlaqZ2 n p) :=
      (isPosPlaqMidZ2_reflect_iff n p).mpr (Finset.mem_filter.mp hp).2
    dsimp only [U]
    rw [← reflectLinkMidConfigZ2_invol n (mergeLinkMidZ2 n uCut uPlus uMinus),
      plaqZ2_4D_reflectLinkMidConfig n, reflectLinkMidConfigZ2_merge n,
      plaqZ2_4D_merge_pos n uCut uMinus uPlus hpR]
  have hSub : (∏ p ∈ Sc, Real.exp (β * z2Spin (plaqZ2_4D U p))) =
      ∏ p : CutPlaqMidZ2 n, Real.exp (β * z2Spin (plaqZ2_4D U p.1)) :=
    Finset.prod_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun p _ => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩) (fun _ _ => rfl)
  rw [hPos, hNeg, hSub, prod_exp_tanh_expand β (fun p : CutPlaqMidZ2 n => plaqZ2_4D U p.1)]
  have hSum : (∑ S : Finset (CutPlaqMidZ2 n), (Real.tanh β) ^ S.card * ∏ p ∈ S, z2Spin (plaqZ2_4D U p.1)) =
      ∑ S : Finset (CutPlaqMidZ2 n), (Real.tanh β) ^ S.card *
        (∏ p ∈ S, z2Spin (uPlus (topCutEdgeZ2 n p))) *
        (∏ p ∈ S, z2Spin (uMinus (topCutEdgeZ2 n p))) *
        (∏ p ∈ S, z2Spin (uCut (leftCutEdgeZ2 n p)) * z2Spin (uCut (rightCutEdgeZ2 n p))) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    have hP : (∏ p ∈ S, z2Spin (plaqZ2_4D U p.1)) =
        (∏ p ∈ S, z2Spin (uPlus (topCutEdgeZ2 n p))) *
        (∏ p ∈ S, z2Spin (uMinus (topCutEdgeZ2 n p))) *
        (∏ p ∈ S, z2Spin (uCut (leftCutEdgeZ2 n p)) * z2Spin (uCut (rightCutEdgeZ2 n p))) := by
      have hStep : ∀ p : CutPlaqMidZ2 n,
          z2Spin (plaqZ2_4D U p.1) =
            (z2Spin (uPlus (topCutEdgeZ2 n p)) * z2Spin (uMinus (topCutEdgeZ2 n p))) *
            (z2Spin (uCut (leftCutEdgeZ2 n p)) * z2Spin (uCut (rightCutEdgeZ2 n p))) := fun p => by
        dsimp only [U]; rw [z2Spin_plaq_merge_cut n uCut uPlus uMinus p]; ring
      rw [Finset.prod_congr rfl fun p _ => hStep p, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [hP]; ring
  rw [hSum]; ring

end PlaqSplitZ2

end
end SymmetryPhysics.LatticeGauge.LatticeTimeEvolution
