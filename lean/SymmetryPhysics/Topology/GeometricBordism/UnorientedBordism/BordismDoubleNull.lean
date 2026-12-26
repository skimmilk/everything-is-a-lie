/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismCornerProfile

/-!
# Null-Bordism of the Double Glued Along Arbitrary Collars

Proves that for any compact Hausdorff smooth `(d + 1)`-manifold with boundary `M`, any continuous
map `f : M → X`, and any two full-boundary collars `c₁, c₂ : BoundaryCollar (𝓡 d) ∞ N M` sharing
the same boundary identification `c₁.bdy = c₂.bdy`, the closed glued double `(M, c₁) ∪_N (M, c₂)`
bounds the smooth rounded slab `DoubleSpace c₁ c₂ h₁ h₂` and therefore vanishes in
`UnorientedBordismGroup (d + 1) X`:
`double_nullBordant_anyCollars : gluedClosedClass c₁ c₂ h₁ h₂ f f hf hf _ = 0`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

section DoubleBdyDiffeo

variable {d : ℕ} {N M : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [CompactSpace N]
  [TopologicalSpace M] [T2Space M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
  {c₁ c₂ : BoundaryCollar (𝓡 d) ∞ N M}
  {h₁ : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M}
  {h₂ : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M}

/-! ### 1. Top/Bottom Boundary Maps and Helper Lemmas -/

private def doubleToValTop (c₁ : BoundaryCollar (𝓡 d) ∞ N M) (p : M) : M × ℝ :=
  if hp : p ∈ c₁.target then
    let q := c₁.symmVal ⟨p, hp⟩; let lam := doubleKappaInv (1 - q.2.1 0)
    have ht : 1 - q.2.1 0 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [c₁.symmVal_mem_collar ⟨p, hp⟩], by linarith [q.2.2]⟩
    have hp' := curve_props (doubleKappaInv_nonneg_of_le_one ht (by linarith [q.2.2])) (doubleKappaInv_mapsTo ht).2
    (c₁.val ⟨(q.1, mkHalfClamped (curveS lam)), mkHalfClamped_mem_collar hp'.1 hp'.2.1⟩, curveU lam)
  else (p, doubleL)

private def doubleToValBot (c₂ : BoundaryCollar (𝓡 d) ∞ N M) (p : M) : M × ℝ :=
  if hp : p ∈ c₂.target then
    let q := c₂.symmVal ⟨p, hp⟩; let lam := -doubleKappaInv (1 + q.2.1 0)
    have ht : 1 + q.2.1 0 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [q.2.2], by linarith [c₂.symmVal_mem_collar ⟨p, hp⟩]⟩
    have hp' := curve_props (neg_nonneg.mpr (doubleKappaInv_nonpos_of_ge_one ht (by linarith [q.2.2]))) (by linarith [(doubleKappaInv_mapsTo ht).1])
    (c₂.val ⟨(q.1, mkHalfClamped (curveS lam)), mkHalfClamped_mem_collar hp'.1 hp'.2.1⟩, -curveU lam)
  else (p, -doubleL)

omit [IsManifold (𝓡 d) ∞ N] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
private lemma doubleToValTop_of_far {p : M} (hp : p ∈ collarFarOpen c₁) : doubleToValTop c₁ p = (p, doubleL) := by
  unfold doubleToValTop; split_ifs with hmem
  · dsimp only
    have hge : 1 / 2 ≤ (c₁.symmVal ⟨p, hmem⟩).2.1 0 := le_of_not_ge fun hle ↦ hp ⟨⟨c₁.symmVal ⟨p, hmem⟩, c₁.symmVal_mem_collar ⟨p, hmem⟩⟩, hle, c₁.val_symmVal ⟨p, hmem⟩⟩
    have hlam : doubleKappaInv (1 - (c₁.symmVal ⟨p, hmem⟩).2.1 0) = (c₁.symmVal ⟨p, hmem⟩).2.1 0 + doubleL := by
      rw [show 1 - (c₁.symmVal ⟨p, hmem⟩).2.1 0 = doubleKappa ((c₁.symmVal ⟨p, hmem⟩).2.1 0 + doubleL) by linarith [doubleKappa_of_ge (lam := (c₁.symmVal ⟨p, hmem⟩).2.1 0 + doubleL) (by linarith)], doubleKappaInv_doubleKappa]
    have hU : curveU (doubleKappaInv (1 - (c₁.symmVal ⟨p, hmem⟩).2.1 0)) = doubleL := by rw [hlam]; unfold curveU; rw [if_neg (by linarith [doubleL_pos]), if_neg (by linarith)]
    exact Prod.ext (collar_val_eq_of_snd c₁ hmem _ (by unfold curveS; rw [hU, hlam]; ring)) hU
  · rfl

omit [IsManifold (𝓡 d) ∞ N] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
private lemma doubleToValBot_of_far {p : M} (hp : p ∈ collarFarOpen c₂) : doubleToValBot c₂ p = (p, -doubleL) := by
  unfold doubleToValBot; split_ifs with hmem
  · dsimp only
    have hge : 1 / 2 ≤ (c₂.symmVal ⟨p, hmem⟩).2.1 0 := le_of_not_ge fun hle ↦ hp ⟨⟨c₂.symmVal ⟨p, hmem⟩, c₂.symmVal_mem_collar ⟨p, hmem⟩⟩, hle, c₂.val_symmVal ⟨p, hmem⟩⟩
    have hlam : -doubleKappaInv (1 + (c₂.symmVal ⟨p, hmem⟩).2.1 0) = (c₂.symmVal ⟨p, hmem⟩).2.1 0 + doubleL := by
      rw [show 1 + (c₂.symmVal ⟨p, hmem⟩).2.1 0 = doubleKappa (-((c₂.symmVal ⟨p, hmem⟩).2.1 0 + doubleL)) by linarith [doubleKappa_of_le (lam := -((c₂.symmVal ⟨p, hmem⟩).2.1 0 + doubleL)) (by linarith)], doubleKappaInv_doubleKappa]; ring
    have hU : curveU (-doubleKappaInv (1 + (c₂.symmVal ⟨p, hmem⟩).2.1 0)) = doubleL := by rw [hlam]; unfold curveU; rw [if_neg (by linarith [doubleL_pos]), if_neg (by linarith)]
    exact Prod.ext (collar_val_eq_of_snd c₂ hmem _ (by unfold curveS; rw [hU, hlam]; ring)) (by rw [hU])
  · rfl

omit [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
private lemma doubleToVal_agree (hbdy : c₁.bdy = c₂.bdy) (x : N) :
    doubleToValTop c₁ (c₁.bdy x) = doubleToValBot c₂ (c₂.bdy x) := by
  have hU0 : curveU 0 = 0 := by unfold curveU; rw [if_pos (by linarith [doubleL_pos])]
  have hS0 : curveS 0 = 0 := by unfold curveS; rw [hU0, sub_zero]
  unfold doubleToValTop doubleToValBot; rw [dif_pos (c₁.bdy_mem_target x), dif_pos (c₂.bdy_mem_target x)]; dsimp only
  have hs1 : (c₁.symmVal ⟨c₁.bdy x, c₁.bdy_mem_target x⟩).2.1 0 = 0 := by rw [c₁.symmVal_bdy x]; rfl
  have hs2 : (c₂.symmVal ⟨c₂.bdy x, c₂.bdy_mem_target x⟩).2.1 0 = 0 := by rw [c₂.symmVal_bdy x]; rfl
  refine Prod.ext ?_ (by simp [hs1, hs2, doubleKappaInv_one, hU0])
  exact (collar_val_eq_bdy c₁ _ (by rw [c₁.symmVal_bdy x]) (by rw [hs1, sub_zero, doubleKappaInv_one, hS0])).trans
    (hbdy ▸ (collar_val_eq_bdy c₂ _ (by rw [c₂.symmVal_bdy x]) (by rw [hs2, add_zero, doubleKappaInv_one, neg_zero, hS0])).symm)

private lemma mem_doubleBdy_of_top {p : M} {u : ℝ} (hu0 : 0 ≤ u) (huL : u ≤ doubleL)
    (heq : smoothRise (u / doubleL) + collarDecay c₁ p = 1) :
    ∃ hp : (p, u) ∈ doubleSet c₁ c₂,
      (⟨(p, u), hp⟩ : DoubleSpace c₁ c₂ h₁ h₂) ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂) :=
  ⟨⟨⟨by linarith [doubleL_pos], huL⟩, heq.le,
    by rw [smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith [doubleL_pos])), zero_add]; exact collarDecay_le_one c₂ p⟩,
   (DoubleSpace.mem_boundary_iff _).mpr (Or.inl ⟨hu0, heq⟩)⟩

private lemma mem_doubleBdy_of_bot {p : M} {u : ℝ} (hu0 : 0 ≤ u) (huL : u ≤ doubleL)
    (heq : smoothRise (u / doubleL) + collarDecay c₂ p = 1) :
    ∃ hp : (p, -u) ∈ doubleSet c₁ c₂,
      (⟨(p, -u), hp⟩ : DoubleSpace c₁ c₂ h₁ h₂) ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂) :=
  ⟨⟨⟨by linarith, by linarith [doubleL_pos]⟩,
    by rw [smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith [doubleL_pos])), zero_add]; exact collarDecay_le_one c₁ p,
    by dsimp only; rw [neg_neg]; exact heq.le⟩,
   (DoubleSpace.mem_boundary_iff _).mpr (Or.inr ⟨by linarith, by dsimp only; rw [neg_neg]; exact heq⟩)⟩

private lemma doubleToValTop_mem_bdy (p : M) :
    ∃ hp : doubleToValTop c₁ p ∈ doubleSet c₁ c₂,
      (⟨doubleToValTop c₁ p, hp⟩ : DoubleSpace c₁ c₂ h₁ h₂) ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂) := by
  unfold doubleToValTop; split_ifs with hm
  · dsimp only; set q := c₁.symmVal ⟨p, hm⟩; set lam := doubleKappaInv (1 - q.2.1 0)
    have ht : 1 - q.2.1 0 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [c₁.symmVal_mem_collar ⟨p, hm⟩], by linarith [q.2.2]⟩
    have hp' := curve_props (doubleKappaInv_nonneg_of_le_one ht (by linarith [q.2.2])) (doubleKappaInv_mapsTo ht).2
    refine mem_doubleBdy_of_top hp'.2.2.1 hp'.2.2.2.1 ?_
    unfold collarDecay; rw [dif_pos (c₁.val_mem_target _), c₁.symmVal_val, mkHalfClamped_val_zero, max_eq_left hp'.1]; exact hp'.2.2.2.2
  · exact mem_doubleBdy_of_top doubleL_pos.le le_rfl (by unfold collarDecay; rw [dif_neg hm, div_self doubleL_pos.ne', smoothRise_one, add_zero])

private lemma doubleToValBot_mem_bdy (p : M) :
    ∃ hp : doubleToValBot c₂ p ∈ doubleSet c₁ c₂,
      (⟨doubleToValBot c₂ p, hp⟩ : DoubleSpace c₁ c₂ h₁ h₂) ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂) := by
  unfold doubleToValBot; split_ifs with hm
  · dsimp only; set q := c₂.symmVal ⟨p, hm⟩; set lam := -doubleKappaInv (1 + q.2.1 0)
    have ht : 1 + q.2.1 0 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [q.2.2], by linarith [c₂.symmVal_mem_collar ⟨p, hm⟩]⟩
    have hp' := curve_props (neg_nonneg.mpr (doubleKappaInv_nonpos_of_ge_one ht (by linarith [q.2.2]))) (by linarith [(doubleKappaInv_mapsTo ht).1])
    refine mem_doubleBdy_of_bot hp'.2.2.1 hp'.2.2.2.1 ?_
    unfold collarDecay; rw [dif_pos (c₂.val_mem_target _), c₂.symmVal_val, mkHalfClamped_val_zero, max_eq_left hp'.1]; exact hp'.2.2.2.2
  · exact mem_doubleBdy_of_bot doubleL_pos.le le_rfl (by unfold collarDecay; rw [dif_neg hm, div_self doubleL_pos.ne', smoothRise_one, add_zero])

private def doubleToVal (hbdy : c₁.bdy = c₂.bdy) : (fullGluingData c₁ c₂ h₁ h₂).GluedManifold → M × ℝ :=
  (fullGluingData c₁ c₂ h₁ h₂).liftMap (doubleToValTop c₁) (doubleToValBot c₂) (doubleToVal_agree hbdy)

private lemma doubleToVal_mem_bdy (hbdy : c₁.bdy = c₂.bdy) (z : (fullGluingData c₁ c₂ h₁ h₂).GluedManifold) :
    ∃ hp : doubleToVal (h₁ := h₁) (h₂ := h₂) hbdy z ∈ doubleSet c₁ c₂,
      (⟨doubleToVal hbdy z, hp⟩ : DoubleSpace c₁ c₂ h₁ h₂) ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂) :=
  Quotient.inductionOn' z fun | .inl p => doubleToValTop_mem_bdy p | .inr p => doubleToValBot_mem_bdy p

private def doubleFromBdy (w : ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂)) :
    (fullGluingData c₁ c₂ h₁ h₂).GluedManifold :=
  let D := fullGluingData c₁ c₂ h₁ h₂
  if 0 ≤ w.1.val.2 then
    if hp : w.1.val.1 ∈ c₁.target then
      let q := c₁.symmVal ⟨w.1.val.1, hp⟩; D.seamInvFun q.1 (q.1, mkHalfClamped (doubleKappa (q.2.1 0 + w.1.val.2)))
    else D.ι₁ w.1.val.1
  else
    if hp : w.1.val.1 ∈ c₂.target then
      let q := c₂.symmVal ⟨w.1.val.1, hp⟩; D.seamInvFun q.1 (q.1, mkHalfClamped (doubleKappa (w.1.val.2 - q.2.1 0)))
    else D.ι₂ w.1.val.1

private lemma doubleFromBdy_of_top_mem {w : ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂)}
    {p : M} {u : ℝ} (hv : w.1.val = (p, u)) (hu : 0 ≤ u) (hp : p ∈ c₁.target) :
    doubleFromBdy w = (fullGluingData c₁ c₂ h₁ h₂).seamInvFun (c₁.symmVal ⟨p, hp⟩).1
      ((c₁.symmVal ⟨p, hp⟩).1, mkHalfClamped (doubleKappa ((c₁.symmVal ⟨p, hp⟩).2.1 0 + u))) := by
  rcases w with ⟨⟨⟨_, _⟩, _⟩, _⟩; cases hv; unfold doubleFromBdy; rw [if_pos hu, dif_pos hp]

private lemma doubleFromBdy_of_top_notMem {w : ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂)}
    {p : M} {u : ℝ} (hv : w.1.val = (p, u)) (hu : 0 ≤ u) (hp : p ∉ c₁.target) :
    doubleFromBdy w = (fullGluingData c₁ c₂ h₁ h₂).ι₁ p := by
  rcases w with ⟨⟨⟨_, _⟩, _⟩, _⟩; cases hv; unfold doubleFromBdy; rw [if_pos hu, dif_neg hp]

private lemma doubleFromBdy_of_bot_mem {w : ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂)}
    {p : M} {u : ℝ} (hv : w.1.val = (p, u)) (hu : u < 0) (hp : p ∈ c₂.target) :
    doubleFromBdy w = (fullGluingData c₁ c₂ h₁ h₂).seamInvFun (c₂.symmVal ⟨p, hp⟩).1
      ((c₂.symmVal ⟨p, hp⟩).1, mkHalfClamped (doubleKappa (u - (c₂.symmVal ⟨p, hp⟩).2.1 0))) := by
  rcases w with ⟨⟨⟨_, _⟩, _⟩, _⟩; cases hv; unfold doubleFromBdy; rw [if_neg (not_le.mpr hu), dif_pos hp]

private lemma doubleFromBdy_of_bot_notMem {w : ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂)}
    {p : M} {u : ℝ} (hv : w.1.val = (p, u)) (hu : u < 0) (hp : p ∉ c₂.target) :
    doubleFromBdy w = (fullGluingData c₁ c₂ h₁ h₂).ι₂ p := by
  rcases w with ⟨⟨⟨_, _⟩, _⟩, _⟩; cases hv; unfold doubleFromBdy; rw [if_neg (not_le.mpr hu), dif_neg hp]

omit [CompactSpace N] [T2Space M] in
private lemma doubleToVal_seam_nonneg (hbdy : c₁.bdy = c₂.bdy) (x₀ : N) (p : seamOpen N)
    (h0 : 0 ≤ doubleKappaInv (p.1.2.1 0)) :
    let lam := doubleKappaInv (p.1.2.1 0)
    have hp' := curve_props h0 (doubleKappaInv_mapsTo p.2).2
    doubleToVal (h₁ := h₁) (h₂ := h₂) hbdy ((fullGluingData c₁ c₂ h₁ h₂).seamInvFun x₀ p.1) =
      (c₁.val ⟨(p.1.1, mkHalfClamped (curveS lam)), mkHalfClamped_mem_collar hp'.1 hp'.2.1⟩, curveU lam) := by
  rcases p with ⟨⟨x, t⟩, ht⟩; dsimp only
  have hle : t.1 0 ≤ 1 := by by_contra hgt; push Not at hgt; have := doubleKappaInv_strictAntiOn (by norm_num) ht hgt; rw [doubleKappaInv_one] at this; linarith
  obtain ⟨hcol, hEq⟩ := (fullGluingData c₁ c₂ h₁ h₂).seamInvFun_of_le (p := (x, t)) x₀ ht.1 hle
  rw [hEq]; change doubleToValTop c₁ (c₁.val ⟨(x, mkHalfClamped (1 - t.1 0)), hcol⟩) = _
  unfold doubleToValTop; rw [dif_pos (c₁.val_mem_target _)]; dsimp only
  have h1 : 1 - (c₁.symmVal ⟨c₁.val ⟨(x, mkHalfClamped (1 - t.1 0)), hcol⟩, c₁.val_mem_target _⟩).2.1 0 = t.1 0 := by
    rw [c₁.symmVal_val, mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr hle), sub_sub_cancel]
  exact Prod.ext (congrArg c₁.val (Subtype.ext (Prod.ext (by dsimp only; rw [c₁.symmVal_val]) (by dsimp only; exact congrArg mkHalfClamped (congrArg curveS (congrArg doubleKappaInv h1))))))
    (by dsimp only; exact congrArg curveU (congrArg doubleKappaInv h1))

omit [CompactSpace N] [T2Space M] in
private lemma doubleToVal_seam_neg (hbdy : c₁.bdy = c₂.bdy) (x₀ : N) (p : seamOpen N)
    (hneg : doubleKappaInv (p.1.2.1 0) < 0) :
    let lam := -doubleKappaInv (p.1.2.1 0)
    have hp' := curve_props (by linarith) (by linarith [(doubleKappaInv_mapsTo p.2).1])
    doubleToVal (h₁ := h₁) (h₂ := h₂) hbdy ((fullGluingData c₁ c₂ h₁ h₂).seamInvFun x₀ p.1) =
      (c₂.val ⟨(p.1.1, mkHalfClamped (curveS lam)), mkHalfClamped_mem_collar hp'.1 hp'.2.1⟩, -curveU lam) := by
  rcases p with ⟨⟨x, t⟩, ht⟩; dsimp only
  have hgt : 1 < t.1 0 := by by_contra hle; push Not at hle; linarith [doubleKappaInv_nonneg_of_le_one ht hle]
  obtain ⟨hcol, hEq⟩ := (fullGluingData c₁ c₂ h₁ h₂).seamInvFun_of_gt (p := (x, t)) x₀ hgt ht.2
  rw [hEq]; change doubleToValBot c₂ (c₂.val ⟨(x, mkHalfClamped (t.1 0 - 1)), hcol⟩) = _
  unfold doubleToValBot; rw [dif_pos (c₂.val_mem_target _)]; dsimp only
  have h1 : 1 + (c₂.symmVal ⟨c₂.val ⟨(x, mkHalfClamped (t.1 0 - 1)), hcol⟩, c₂.val_mem_target _⟩).2.1 0 = t.1 0 := by
    rw [c₂.symmVal_val, mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr hgt.le), add_sub_cancel]
  exact Prod.ext (congrArg c₂.val (Subtype.ext (Prod.ext (by dsimp only; rw [c₂.symmVal_val]) (by dsimp only; exact congrArg mkHalfClamped (congrArg curveS (congrArg Neg.neg (congrArg doubleKappaInv h1)))))))
    (by dsimp only; exact congrArg Neg.neg (congrArg curveU (congrArg Neg.neg (congrArg doubleKappaInv h1))))

/-! ### 2. Bijection and Smoothness of `doubleBdyDiffeo` -/

private lemma doubleFromBdy_doubleToVal (hbdy : c₁.bdy = c₂.bdy) (z : (fullGluingData c₁ c₂ h₁ h₂).GluedManifold) :
    doubleFromBdy ⟨⟨doubleToVal (h₁ := h₁) (h₂ := h₂) hbdy z, (doubleToVal_mem_bdy hbdy z).1⟩, (doubleToVal_mem_bdy hbdy z).2⟩ = z := by
  let D := fullGluingData c₁ c₂ h₁ h₂
  refine Quotient.inductionOn' z fun | .inl p => ?_ | .inr p => ?_
  · change doubleFromBdy ⟨⟨doubleToVal hbdy (D.ι₁ p), _⟩, _⟩ = D.ι₁ p
    by_cases hp : p ∈ c₁.target
    · set q := c₁.symmVal ⟨p, hp⟩; set lam := doubleKappaInv (1 - q.2.1 0)
      have ht : 1 - q.2.1 0 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [c₁.symmVal_mem_collar ⟨p, hp⟩], by linarith [q.2.2]⟩
      have hp' := curve_props (doubleKappaInv_nonneg_of_le_one ht (by linarith [q.2.2])) (doubleKappaInv_mapsTo ht).2
      have hv : (⟨⟨doubleToVal hbdy (D.ι₁ p), (doubleToVal_mem_bdy hbdy (D.ι₁ p)).1⟩, (doubleToVal_mem_bdy hbdy (D.ι₁ p)).2⟩ : ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂)).1.val =
          (c₁.val ⟨(q.1, mkHalfClamped (curveS lam)), mkHalfClamped_mem_collar hp'.1 hp'.2.1⟩, curveU lam) := dif_pos hp
      rw [doubleFromBdy_of_top_mem hv hp'.2.2.1 (c₁.val_mem_target _), c₁.symmVal_val]; dsimp only
      rw [mkHalfClamped_val_zero, max_eq_left hp'.1, show curveS lam + curveU lam = lam by unfold curveS; ring, doubleKappa_doubleKappaInv ht]
      obtain ⟨_, hEq⟩ := D.seamInvFun_of_le (p := (q.1, mkHalfClamped (1 - q.2.1 0))) q.1
        (by rw [mkHalfClamped_val_zero, max_eq_left ht.1.le]; exact ht.1) (by rw [mkHalfClamped_val_zero, max_eq_left ht.1.le]; linarith [q.2.2])
      exact hEq.trans (congrArg D.ι₁ (collar_val_eq_of_snd c₁ hp _ (by rw [mkHalfClamped_val_zero, max_eq_left ht.1.le]; ring)))
    · exact doubleFromBdy_of_top_notMem (dif_neg hp) doubleL_pos.le hp
  · change doubleFromBdy ⟨⟨doubleToVal hbdy (D.ι₂ p), _⟩, _⟩ = D.ι₂ p
    by_cases hp : p ∈ c₂.target
    · set q := c₂.symmVal ⟨p, hp⟩; set lam := -doubleKappaInv (1 + q.2.1 0)
      have ht : 1 + q.2.1 0 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [q.2.2], by linarith [c₂.symmVal_mem_collar ⟨p, hp⟩]⟩
      have hp' := curve_props (neg_nonneg.mpr (doubleKappaInv_nonpos_of_ge_one ht (by linarith [q.2.2]))) (by linarith [(doubleKappaInv_mapsTo ht).1])
      have hv : (⟨⟨doubleToVal hbdy (D.ι₂ p), (doubleToVal_mem_bdy hbdy (D.ι₂ p)).1⟩, (doubleToVal_mem_bdy hbdy (D.ι₂ p)).2⟩ : ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂)).1.val =
          (c₂.val ⟨(q.1, mkHalfClamped (curveS lam)), mkHalfClamped_mem_collar hp'.1 hp'.2.1⟩, -curveU lam) := dif_pos hp
      by_cases hu0 : curveU lam = 0
      · have hlam0 : lam = 0 := by
          have := hp'.2.2.2.2; rw [hu0, zero_div, smoothRise_eq_zero_of_le (by norm_num), zero_add] at this
          have hs0 : curveS lam = 0 := by by_contra hne; linarith [smoothDecay_lt_one_of_pos (lt_of_le_of_ne hp'.1 (Ne.symm hne))]
          unfold curveS at hs0; linarith
        have hq0 : q.2.1 0 = 0 := by have := doubleKappa_doubleKappaInv ht; rw [show doubleKappaInv (1 + q.2.1 0) = 0 by linarith, doubleKappa_zero] at this; linarith
        have hpb : p = c₂.bdy q.1 := (c₂.val_symmVal ⟨p, hp⟩).symm.trans (congrArg c₂.val (Subtype.ext (Prod.ext rfl (by ext i; rw [Subsingleton.elim i 0]; exact hq0))))
        have hv' : (⟨⟨doubleToVal hbdy (D.ι₂ p), (doubleToVal_mem_bdy hbdy (D.ι₂ p)).1⟩, (doubleToVal_mem_bdy hbdy (D.ι₂ p)).2⟩ : ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂)).1.val = (c₁.bdy q.1, 0) :=
          hv.trans (Prod.ext ((collar_val_eq_bdy c₂ _ rfl (by unfold curveS; linarith)).trans (by rw [hbdy])) (by dsimp only; rw [hu0, neg_zero]))
        rw [doubleFromBdy_of_top_mem hv' le_rfl (c₁.bdy_mem_target q.1), c₁.symmVal_bdy q.1]; dsimp only
        rw [show ((0 : EuclideanHalfSpace 1).1 0) + 0 = 0 by norm_num, doubleKappa_zero]
        obtain ⟨_, hEq⟩ := D.seamInvFun_of_le (p := (q.1, mkHalfClamped 1)) q.1 (by simp [mkHalfClamped_val_zero]) (by simp [mkHalfClamped_val_zero])
        exact hEq.trans ((congrArg D.ι₁ (collar_val_eq_bdy c₁ _ rfl (by simp [mkHalfClamped_val_zero]))).trans ((D.ι₁_bdy_eq_ι₂_bdy q.1).trans (congrArg D.ι₂ hpb.symm)))
      · have huPos : 0 < curveU lam := lt_of_le_of_ne hp'.2.2.1 (Ne.symm hu0)
        rw [doubleFromBdy_of_bot_mem hv (by linarith) (c₂.val_mem_target _), c₂.symmVal_val]; dsimp only
        rw [mkHalfClamped_val_zero, max_eq_left hp'.1, show -curveU lam - curveS lam = doubleKappaInv (1 + q.2.1 0) by unfold curveS; linarith, doubleKappa_doubleKappaInv ht]
        have hqPos : 0 < q.2.1 0 := by
          by_contra hle; push Not at hle; have : lam = 0 := by simp [lam, le_antisymm hle q.2.2, doubleKappaInv_one]
          rw [this] at huPos; unfold curveU at huPos; rw [if_pos (by linarith [doubleL_pos])] at huPos; linarith
        obtain ⟨_, hEq⟩ := D.seamInvFun_of_gt (p := (q.1, mkHalfClamped (1 + q.2.1 0))) q.1
          (by rw [mkHalfClamped_val_zero, max_eq_left ht.1.le]; linarith) (by rw [mkHalfClamped_val_zero, max_eq_left ht.1.le]; exact ht.2)
        exact hEq.trans (congrArg D.ι₂ (collar_val_eq_of_snd c₂ hp _ (by rw [mkHalfClamped_val_zero, max_eq_left ht.1.le]; ring)))
    · exact doubleFromBdy_of_bot_notMem (dif_neg hp) (by linarith [doubleL_pos]) hp

private lemma doubleToVal_doubleFromBdy (hbdy : c₁.bdy = c₂.bdy)
    (w : ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂)) :
    doubleToVal (h₁ := h₁) (h₂ := h₂) hbdy (doubleFromBdy w) = w.1.val := by
  rcases w with ⟨w, hw⟩; have hbw := (DoubleSpace.mem_boundary_iff w).mp hw
  by_cases hu0 : 0 ≤ w.val.2
  · by_cases hp : w.val.1 ∈ c₁.target
    · rw [doubleFromBdy_of_top_mem (w := ⟨w, hw⟩) rfl hu0 hp]
      set q := c₁.symmVal ⟨w.val.1, hp⟩; set lam := q.2.1 0 + w.val.2
      have hkt := doubleKappa_mapsTo (x := lam) ⟨by linarith [doubleL_pos, q.2.2, hu0], by linarith [c₁.symmVal_mem_collar ⟨w.val.1, hp⟩, w.prop.1.2]⟩
      have hmk : (q.1, mkHalfClamped (doubleKappa lam)) ∈ seamOpen N := by change 0 < (mkHalfClamped _).1 0 ∧ (mkHalfClamped _).1 0 < 2; rw [mkHalfClamped_val_zero, max_eq_left hkt.1.le]; exact hkt
      have hlam_eq : doubleKappaInv ((mkHalfClamped (doubleKappa lam)).1 0) = lam := by rw [mkHalfClamped_val_zero, max_eq_left hkt.1.le, doubleKappaInv_doubleKappa]
      rw [doubleToVal_seam_nonneg hbdy q.1 ⟨(q.1, mkHalfClamped (doubleKappa lam)), hmk⟩ (by dsimp only; rw [hlam_eq]; linarith [q.2.2, hu0])]
      have heq1 : smoothRise (w.val.2 / doubleL) + smoothDecay (q.2.1 0) = 1 := by
        rcases hbw with ⟨_, htop⟩ | ⟨hle, hbot⟩
        · unfold collarDecay at htop; rwa [dif_pos hp] at htop
        · have hz : w.val.2 = 0 := le_antisymm hle hu0
          rw [hz, neg_zero, zero_div, smoothRise_eq_zero_of_le (by norm_num), zero_add, collarDecay_eq_one_iff, h₂, ← h₁, ← collarDecay_eq_one_iff] at hbot
          unfold collarDecay at hbot; rw [dif_pos hp] at hbot; rw [hz, zero_div, smoothRise_eq_zero_of_le (by norm_num), zero_add]; exact hbot
      obtain ⟨hU, hS⟩ := curve_unique q.2.2 hu0 w.prop.1.2 heq1
      exact Prod.ext (collar_val_eq_of_snd c₁ hp _ (by dsimp only; rw [hlam_eq]; exact hS.symm)) (by dsimp only; rw [hlam_eq]; exact hU.symm)
    · rw [doubleFromBdy_of_top_notMem (w := ⟨w, hw⟩) rfl hu0 hp]; change doubleToValTop c₁ w.val.1 = w.val; unfold doubleToValTop; rw [dif_neg hp]
      rcases hbw with ⟨_, htop⟩ | ⟨hle, hbot⟩
      · unfold collarDecay at htop; rw [dif_neg hp, add_zero] at htop
        exact Prod.ext rfl (by by_contra hne; linarith [smoothRise_lt_one_of_lt ((div_lt_one doubleL_pos).mpr (lt_of_le_of_ne w.prop.1.2 (Ne.symm hne)))])
      · have hz : w.val.2 = 0 := le_antisymm hle hu0
        rw [hz, neg_zero, zero_div, smoothRise_eq_zero_of_le (by norm_num), zero_add, collarDecay_eq_one_iff, h₂, ← h₁] at hbot
        obtain ⟨x, hx⟩ := hbot; exact absurd (hx ▸ c₁.bdy_mem_target x) hp
  · have hneg : w.val.2 < 0 := lt_of_not_ge hu0
    by_cases hp : w.val.1 ∈ c₂.target
    · rw [doubleFromBdy_of_bot_mem (w := ⟨w, hw⟩) rfl hneg hp]
      set q := c₂.symmVal ⟨w.val.1, hp⟩; set lam := w.val.2 - q.2.1 0
      have hkt := doubleKappa_mapsTo (x := lam) ⟨by linarith [c₂.symmVal_mem_collar ⟨w.val.1, hp⟩, w.prop.1.1], by linarith [doubleL_pos, q.2.2, hneg]⟩
      have hmk : (q.1, mkHalfClamped (doubleKappa lam)) ∈ seamOpen N := by change 0 < (mkHalfClamped _).1 0 ∧ (mkHalfClamped _).1 0 < 2; rw [mkHalfClamped_val_zero, max_eq_left hkt.1.le]; exact hkt
      have hlam_eq : doubleKappaInv ((mkHalfClamped (doubleKappa lam)).1 0) = lam := by rw [mkHalfClamped_val_zero, max_eq_left hkt.1.le, doubleKappaInv_doubleKappa]
      rw [doubleToVal_seam_neg hbdy q.1 ⟨(q.1, mkHalfClamped (doubleKappa lam)), hmk⟩ (by dsimp only; rw [hlam_eq]; linarith [q.2.2, hneg])]
      have heq1 : smoothRise (-w.val.2 / doubleL) + smoothDecay (q.2.1 0) = 1 := by
        rcases hbw with ⟨hge, _⟩ | ⟨_, hbot⟩; linarith; unfold collarDecay at hbot; rwa [dif_pos hp] at hbot
      obtain ⟨hU, hS⟩ := curve_unique q.2.2 (by linarith) (by linarith [w.prop.1.1]) heq1
      exact Prod.ext (collar_val_eq_of_snd c₂ hp _ (by dsimp only; rw [hlam_eq, show -lam = q.2.1 0 + (-w.val.2) by ring]; exact hS.symm))
        (by dsimp only; rw [hlam_eq, show -lam = q.2.1 0 + (-w.val.2) by ring, ← hU, neg_neg])
    · rw [doubleFromBdy_of_bot_notMem (w := ⟨w, hw⟩) rfl hneg hp]; change doubleToValBot c₂ w.val.1 = w.val; unfold doubleToValBot; rw [dif_neg hp]
      rcases hbw with ⟨hge, _⟩ | ⟨_, hbot⟩
      · linarith
      · unfold collarDecay at hbot; rw [dif_neg hp, add_zero] at hbot
        exact Prod.ext rfl (by by_contra hne; linarith [smoothRise_lt_one_of_lt ((div_lt_one doubleL_pos).mpr (lt_of_le_of_ne (by linarith [w.prop.1.1] : -w.val.2 ≤ doubleL) fun h ↦ hne (by linarith)))])

private lemma contMDiffAt_doubleToVal_far {U_side : Opens (fullGluingData c₁ c₂ h₁ h₂).GluedManifold}
    {V_side : Opens M} (e : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) V_side U_side ∞)
    (ι : M → (fullGluingData c₁ c₂ h₁ h₂).GluedManifold) (hι : ∀ x : V_side, (e x).1 = ι x.1)
    {c : BoundaryCollar (𝓡 d) ∞ N M} (hsub : (collarFarOpen c : Set M) ⊆ V_side)
    (hbdy : c₁.bdy = c₂.bdy) (u₀ : ℝ) (hEq : ∀ x ∈ collarFarOpen c, doubleToVal (h₁ := h₁) (h₂ := h₂) hbdy (ι x) = (x, u₀))
    {p : M} (hfar : p ∈ collarFarOpen c) :
    ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) (((𝓡 d).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ∞ (doubleToVal (h₁ := h₁) (h₂ := h₂) hbdy) (ι p) := by
  let U : Opens (fullGluingData c₁ c₂ h₁ h₂).GluedManifold := ⟨ι '' (collarFarOpen c : Set M), by
    have hSet : ι '' (collarFarOpen c : Set M) = Subtype.val '' (e.symm ⁻¹' (Subtype.val ⁻¹' (collarFarOpen c : Set M))) := by
      ext w; constructor
      · rintro ⟨x, hx, rfl⟩; refine ⟨e ⟨x, hsub hx⟩, ?_, hι ⟨x, hsub hx⟩⟩; change (e.symm (e ⟨x, hsub hx⟩)).1 ∈ collarFarOpen c; rw [e.symm_apply_apply]; exact hx
      · rintro ⟨y, hy, rfl⟩; refine ⟨(e.symm y).1, hy, ?_⟩; rw [← hι (e.symm y), e.apply_symm_apply]
    exact hSet ▸ U_side.isOpen.isOpenMap_subtype_val _ (((collarFarOpen c).isOpen.preimage continuous_subtype_val).preimage e.symm.continuous)⟩
  have hmem : ∀ w : U, w.1 ∈ U_side := fun w ↦ by rcases w.2 with ⟨x, hx, h⟩; rw [← h, ← hι ⟨x, hsub hx⟩]; exact (e ⟨x, hsub hx⟩).2
  have hincl : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun w : U ↦ (e.symm ⟨w.1, hmem w⟩).1) :=
    contMDiff_subtype_val.comp (e.symm.contMDiff.comp ((BoundaryCollar.contMDiff_opens_iff).mpr contMDiff_subtype_val))
  exact (contMDiffAt_subtype_iff (U := U) (f := doubleToVal hbdy) (x := ⟨ι p, ⟨p, hfar, rfl⟩⟩)).mp
    ((hincl.prodMk contMDiff_const).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      rcases w with ⟨_, x, hx, rfl⟩; dsimp only; rw [hEq x hx]; refine Prod.ext ?_ rfl
      have hsub' : (⟨ι x, hmem ⟨ι x, ⟨x, hx, rfl⟩⟩⟩ : U_side) = e ⟨x, hsub hx⟩ := Subtype.ext (hι ⟨x, hsub hx⟩).symm
      rw [hsub', e.symm_apply_apply]))

omit [CompactSpace N] [T2Space M] in
private lemma contMDiffAt_doubleToVal_side (hbdy : c₁.bdy = c₂.bdy) (x₀ : N) (p0 : seamOpen N)
    (c : BoundaryCollar (𝓡 d) ∞ N M) (σ : ℝ) (lam : seamOpen N → ℝ)
    (hlam_cd : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ lam) (hpos : 0 < lam p0) (hlt : lam p0 < doubleL + 1)
    (hEq : ∀ (p : seamOpen N) (hp0 : 0 < lam p) (hplt : lam p < doubleL + 1),
      let hp' := curve_props hp0.le hplt
      doubleToVal (h₁ := h₁) (h₂ := h₂) hbdy ((fullGluingData c₁ c₂ h₁ h₂).seamInvFun x₀ p.1) =
        (c.val ⟨(p.1.1, mkHalfClamped (curveS (lam p))), mkHalfClamped_mem_collar hp'.1 hp'.2.1⟩, σ * curveU (lam p))) :
    ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) (((𝓡 d).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : seamOpen N ↦ doubleToVal (h₁ := h₁) (h₂ := h₂) hbdy ((fullGluingData c₁ c₂ h₁ h₂).seamInvFun x₀ p.1)) p0 := by
  let D := fullGluingData c₁ c₂ h₁ h₂
  have hopenCol : ∀ (U : Opens (seamOpen N)) (gS gU : seamOpen N → ℝ),
      ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (fun p : U ↦ gS p.1) →
      ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (fun p : U ↦ gU p.1) →
      ∀ (hS_rng : ∀ p : U, 0 ≤ gS p.1 ∧ gS p.1 < 1),
      (∀ p : U, doubleToVal hbdy (D.seamInvFun x₀ p.1.1) = (c.val ⟨(p.1.1.1, mkHalfClamped (gS p.1)), mkHalfClamped_mem_collar (hS_rng p).1 (hS_rng p).2⟩, σ * gU p.1)) →
      p0 ∈ U → ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) (((𝓡 d).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ∞ (fun p : seamOpen N ↦ doubleToVal hbdy (D.seamInvFun x₀ p.1)) p0 :=
    fun U gS gU hgS hgU hS_rng hEq' hp0 ↦ by
      let gCol : U → collarOpen N := fun p ↦ ⟨(p.1.1.1, mkHalfClamped (gS p.1)), mkHalfClamped_mem_collar (hS_rng p).1 (hS_rng p).2⟩
      have hgCol : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ gCol :=
        (BoundaryCollar.contMDiff_opens_iff).mpr ((contMDiff_fst.comp (contMDiff_subtype_val.comp contMDiff_subtype_val)).prodMk
          (contMDiffOn_univ.mp (contMDiffOn_mkHalfClamped hgS.contMDiffOn fun p _ ↦ (hS_rng p).1)))
      exact (contMDiffAt_subtype_iff (U := U) (x := ⟨p0, hp0⟩)).mp
        (((contMDiff_subtype_val.comp (c.toDiffeomorph.contMDiff.comp hgCol)).prodMk (contMDiff_const.mul hgU)).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall hEq'))
  rcases lt_or_ge (lam p0) (doubleL + 1 / 2) with hA | hB
  · let U : Opens (seamOpen N) := ⟨{p | lam p ∈ Ioo 0 (doubleL + 1 / 2)}, isOpen_Ioo.preimage hlam_cd.continuous⟩
    have hU_cd : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (fun p : U ↦ cornerGAInv (lam p.1)) := fun p ↦
      (contDiffOn_cornerGAInv.contDiffAt (isOpen_Ioo.mem_nhds p.2)).contMDiffAt.comp p (hlam_cd.comp contMDiff_subtype_val).contMDiffAt
    exact hopenCol U (fun p ↦ lam p - cornerGAInv (lam p)) (fun p ↦ cornerGAInv (lam p))
      ((hlam_cd.comp contMDiff_subtype_val).sub hU_cd) hU_cd
      (fun p ↦ by have hp' := curve_props p.2.1.le (by linarith [p.2.2]); rw [show lam p.1 - cornerGAInv (lam p.1) = curveS (lam p.1) by unfold curveS; rw [curveU_eq_cornerGAInv p.2]]; exact ⟨hp'.1, hp'.2.1⟩)
      (fun p ↦ by rw [hEq p.1 p.2.1 (by linarith [p.2.2])]; exact Prod.ext (congrArg c.val (Subtype.ext (Prod.ext rfl (congrArg mkHalfClamped (by unfold curveS; rw [curveU_eq_cornerGAInv p.2]))))) (by dsimp only; rw [curveU_eq_cornerGAInv p.2])) ⟨hpos, hA⟩
  · let U : Opens (seamOpen N) := ⟨{p | lam p ∈ Ioo (doubleL / 2) (doubleL + 1)}, isOpen_Ioo.preimage hlam_cd.continuous⟩
    have hS_cd : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (fun p : U ↦ cornerGBInv (lam p.1)) := fun p ↦
      (contDiffOn_cornerGBInv.contDiffAt (isOpen_Ioo.mem_nhds p.2)).contMDiffAt.comp p (hlam_cd.comp contMDiff_subtype_val).contMDiffAt
    exact hopenCol U (fun p ↦ cornerGBInv (lam p)) (fun p ↦ lam p - cornerGBInv (lam p))
      hS_cd ((hlam_cd.comp contMDiff_subtype_val).sub hS_cd) (fun p ↦ ⟨(cornerGBInv_spec p.2).1.1.le, (cornerGBInv_spec p.2).1.2⟩)
      (fun p ↦ by rw [hEq p.1 (by linarith [doubleL_pos, p.2.1]) p.2.2]; exact Prod.ext (congrArg c.val (Subtype.ext (Prod.ext rfl (congrArg mkHalfClamped (curveS_eq_cornerGBInv p.2))))) (by dsimp only; rw [← curveS_eq_cornerGBInv p.2]; unfold curveS; ring)) ⟨by linarith [doubleL_pos], hlt⟩

private lemma contMDiff_doubleToVal (hbdy : c₁.bdy = c₂.bdy) :
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) (((𝓡 d).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ∞ (doubleToVal (h₁ := h₁) (h₂ := h₂) hbdy) := fun z ↦ by
  let D := fullGluingData c₁ c₂ h₁ h₂
  by_cases hz : z ∈ D.U_seam
  · obtain ⟨x₀⟩ := D.nonempty_N_of_mem_U_seam hz
    let p0 := seamDiffeo D x₀ ⟨z, hz⟩; let lam0 := doubleKappaInv (p0.1.2.1 0)
    have hlam0 : lam0 ∈ Ioo (-doubleL - 1) (doubleL + 1) := doubleKappaInv_mapsTo p0.2
    suffices hs : ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) (((𝓡 d).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ∞ (fun p : seamOpen N ↦ doubleToVal hbdy (D.seamInvFun x₀ p.1)) p0 by
      exact (contMDiffAt_subtype_iff (U := gluedSeamOpen D) (f := doubleToVal hbdy) (x := ⟨z, hz⟩)).mp
        ((hs.comp ⟨z, hz⟩ (seamDiffeo D x₀).contMDiff.contMDiffAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦ congrArg (doubleToVal hbdy) (congrArg Subtype.val ((seamDiffeo D x₀).symm_apply_apply w).symm)))
    have hlam_cd : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (fun p : seamOpen N ↦ doubleKappaInv (p.1.2.1 0)) := fun p ↦
      (contDiffOn_doubleKappaInv.contDiffAt (isOpen_Ioo.mem_nhds p.2)).contMDiffAt.comp p (contMDiff_halfCoord.comp (contMDiff_snd.comp contMDiff_subtype_val)).contMDiffAt
    by_cases hm : lam0 ∈ Ioo (-doubleL / 2) (doubleL / 2)
    · have hc1b : ContMDiff (𝓡 d) ((𝓡 d).prod (𝓡∂ 1)) ∞ c₁.bdy :=
        contMDiff_subtype_val.comp (c₁.toDiffeomorph.contMDiff.comp ((BoundaryCollar.contMDiff_opens_iff).mpr (contMDiff_id.prodMk contMDiff_const)))
      refine ((hc1b.comp (contMDiff_fst.comp contMDiff_subtype_val)).prodMk hlam_cd).contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_Ioo.preimage hlam_cd.continuous).mem_nhds hm) fun p hp ↦ ?_)
      dsimp only [Function.comp_apply]
      rcases le_or_gt 0 (doubleKappaInv (p.1.2.1 0)) with h0 | hneg
      · rw [doubleToVal_seam_nonneg hbdy x₀ p h0]; dsimp only
        have hU : curveU (doubleKappaInv (p.1.2.1 0)) = doubleKappaInv (p.1.2.1 0) := by unfold curveU; rw [if_pos hp.2.le]
        exact Prod.ext (collar_val_eq_bdy c₁ _ rfl (by unfold curveS; linarith)) hU
      · rw [doubleToVal_seam_neg hbdy x₀ p hneg]; dsimp only
        have hU : curveU (-doubleKappaInv (p.1.2.1 0)) = -doubleKappaInv (p.1.2.1 0) := by unfold curveU; rw [if_pos (by linarith [hp.1])]
        exact Prod.ext ((collar_val_eq_bdy c₂ _ rfl (by unfold curveS; linarith)).trans (by rw [hbdy])) (by dsimp only; rw [hU, neg_neg])
    · rcases lt_or_ge 0 lam0 with hpos | hnonpos
      · exact contMDiffAt_doubleToVal_side hbdy x₀ p0 c₁ 1 _ hlam_cd hpos hlam0.2 fun p h0 _ ↦ by
          rw [doubleToVal_seam_nonneg hbdy x₀ p h0.le, one_mul]
      · have hneg : lam0 < 0 := lt_of_le_of_ne hnonpos fun h0 ↦ hm ⟨by linarith [doubleL_pos], by linarith [doubleL_pos]⟩
        exact contMDiffAt_doubleToVal_side hbdy x₀ p0 c₂ (-1) (fun p ↦ -doubleKappaInv (p.1.2.1 0)) hlam_cd.neg (by linarith) (by linarith [hlam0.1]) fun p h0 _ ↦ by
          rw [doubleToVal_seam_neg hbdy x₀ p (by linarith), neg_one_mul]
  · rcases (D.mem_U_seam_or_U₁_or_U₂ z).resolve_left hz with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
    · exact contMDiffAt_doubleToVal_far D.openEmbedLeftDiffeo D.ι₁ (fun _ ↦ rfl)
        (fun x hx ⟨y, hy⟩ ↦ hx ⟨⟨(y, 0), mem_collarDomain_zero _⟩, by norm_num, hy⟩) hbdy doubleL (fun _ hx ↦ doubleToValTop_of_far hx)
        fun ⟨q, _, hq⟩ ↦ hz (Or.inl ⟨p, hq ▸ c₁.val_mem_target q, rfl⟩)
    · exact contMDiffAt_doubleToVal_far D.openEmbedRightDiffeo D.ι₂ (fun _ ↦ rfl)
        (fun x hx ⟨y, hy⟩ ↦ hx ⟨⟨(y, 0), mem_collarDomain_zero _⟩, by norm_num, hy⟩) hbdy (-doubleL) (fun _ hx ↦ doubleToValBot_of_far hx)
        fun ⟨q, _, hq⟩ ↦ hz (Or.inr ⟨p, hq ▸ c₂.val_mem_target q, rfl⟩)

private lemma contMDiffAt_doubleFromBdy_seam {U : Opens (((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂))}
    (c : BoundaryCollar (𝓡 d) ∞ N M) (hmem : ∀ q : U, q.1.1.val.1 ∈ c.target)
    (lamFn : U → ℝ) (hlam_cd : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ lamFn)
    (hkt : ∀ q : U, doubleKappa (lamFn q) ∈ Ioo 0 2)
    (hEq : ∀ q : U, doubleFromBdy q.1 = (fullGluingData c₁ c₂ h₁ h₂).seamInvFun (c.symmVal ⟨q.1.1.val.1, hmem q⟩).1
      ((c.symmVal ⟨q.1.1.val.1, hmem q⟩).1, mkHalfClamped (doubleKappa (lamFn q))))
    {w : ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂)} (hw : w ∈ U) :
    ContMDiffAt (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (doubleFromBdy (c₁ := c₁) (c₂ := c₂) (h₁ := h₁) (h₂ := h₂)) w := by
  let D := fullGluingData c₁ c₂ h₁ h₂; let x₀ := (c.symmVal ⟨w.1.val.1, hmem ⟨w, hw⟩⟩).1
  have hP : ContMDiff (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun q : U ↦ q.1.1.val.1) :=
    contMDiff_fst.comp (DoubleSpace.contMDiff_val.comp (contMDiff_boundary_val.comp contMDiff_subtype_val))
  have hsym : ContMDiff (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun q : U ↦ c.symmVal ⟨q.1.1.val.1, hmem q⟩) :=
    contMDiff_subtype_val.comp (c.toDiffeomorph.symm.contMDiff.comp ((BoundaryCollar.contMDiff_opens_iff).mpr hP))
  let gSeam : U → seamOpen N := fun q ↦ ⟨((c.symmVal ⟨q.1.1.val.1, hmem q⟩).1, mkHalfClamped (doubleKappa (lamFn q))), by
    change 0 < (mkHalfClamped _).1 0 ∧ (mkHalfClamped _).1 0 < 2; rw [mkHalfClamped_val_zero, max_eq_left (hkt q).1.le]; exact hkt q⟩
  have hgSeam : ContMDiff (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ gSeam :=
    (BoundaryCollar.contMDiff_opens_iff).mpr ((contMDiff_fst.comp hsym).prodMk
      (contMDiffOn_univ.mp (contMDiffOn_mkHalfClamped (contDiff_doubleKappa.contMDiff.comp hlam_cd).contMDiffOn fun q _ ↦ (hkt q).1.le)))
  exact (contMDiffAt_subtype_iff (U := U) (f := doubleFromBdy) (x := ⟨w, hw⟩)).mp
    ((contMDiff_subtype_val.comp ((seamDiffeo D x₀).symm.contMDiff.comp hgSeam)).contMDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ (hEq q).trans (seamInvFun_indep D _ x₀ _ (gSeam q).2)))

private lemma contMDiffAt_doubleFromBdy_far {U : Opens (((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂))}
    {V_side : Opens M} {U_side : Opens (fullGluingData c₁ c₂ h₁ h₂).GluedManifold}
    (e : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) V_side U_side ∞)
    (hmem : ∀ q : U, q.1.1.val.1 ∈ V_side)
    (hEq : ∀ q : U, doubleFromBdy (c₁ := c₁) (c₂ := c₂) (h₁ := h₁) (h₂ := h₂) q.1 = (e ⟨q.1.1.val.1, hmem q⟩).1)
    {w : ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂)} (hw : w ∈ U) :
    ContMDiffAt (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (doubleFromBdy (c₁ := c₁) (c₂ := c₂) (h₁ := h₁) (h₂ := h₂)) w := by
  let g : U → V_side := fun q ↦ ⟨q.1.1.val.1, hmem q⟩
  have hg : ContMDiff (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ g :=
    (BoundaryCollar.contMDiff_opens_iff).mpr (contMDiff_fst.comp (DoubleSpace.contMDiff_val.comp (contMDiff_boundary_val.comp contMDiff_subtype_val)))
  exact (contMDiffAt_subtype_iff (U := U) (f := doubleFromBdy) (x := ⟨w, hw⟩)).mp
    ((contMDiff_subtype_val.comp (e.contMDiff.comp hg)).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall hEq))

private lemma contMDiff_doubleFromBdy (hbdy : c₁.bdy = c₂.bdy) :
    ContMDiff (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (doubleFromBdy (c₁ := c₁) (c₂ := c₂) (h₁ := h₁) (h₂ := h₂)) := fun w ↦ by
  let D := fullGluingData c₁ c₂ h₁ h₂
  let B := ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂)
  have hvalB : ContMDiff (𝓡 (d + 1)) (((𝓡 d).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ∞ (fun q : B ↦ q.1.val) := DoubleSpace.contMDiff_val.comp contMDiff_boundary_val
  have hP : ContMDiff (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun q : B ↦ q.1.val.1) := contMDiff_fst.comp hvalB
  have hU : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ (fun q : B ↦ q.1.val.2) := contMDiff_snd.comp hvalB
  by_cases hm : w.1.val.2 ∈ Ioo (-doubleL / 2) (doubleL / 2)
  · have hp1 : w.1.val.1 ∈ c₁.target := by
      have hbw := (DoubleSpace.mem_boundary_iff w.1).mp w.2
      rw [smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith [hm.2])),
        smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith [hm.1])),
        zero_add, zero_add, collarDecay_eq_one_iff, collarDecay_eq_one_iff, h₁, h₂] at hbw
      obtain ⟨x, hx⟩ := h₁.symm ▸ (hbw.elim And.right And.right); exact hx ▸ c₁.bdy_mem_target x
    let U : Opens B := ⟨{q | q.1.val.2 ∈ Ioo (-doubleL / 2) (doubleL / 2) ∧ q.1.val.1 ∈ c₁.target},
      (isOpen_Ioo.preimage hU.continuous).inter (c₁.targetOpen.isOpen.preimage hP.continuous)⟩
    refine contMDiffAt_doubleFromBdy_seam (U := U) c₁ (fun q ↦ q.2.2) (fun q ↦ q.1.1.val.2) (hU.comp contMDiff_subtype_val)
      (fun q ↦ doubleKappa_mapsTo (x := q.1.1.val.2) ⟨by linarith [doubleL_pos, q.2.1.1], by linarith [doubleL_pos, q.2.1.2]⟩)
      (fun ⟨q, hq⟩ ↦ by
        have hbq := (DoubleSpace.mem_boundary_iff q.1).mp q.2
        rw [smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith [hq.1.2])),
          smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith [hq.1.1])),
          zero_add, zero_add, collarDecay_eq_one_iff, collarDecay_eq_one_iff, h₁, h₂] at hbq
        obtain ⟨x, hx⟩ := h₁.symm ▸ (hbq.elim And.right And.right)
        have hsym1 : c₁.symmVal ⟨q.1.val.1, hq.2⟩ = (x, 0) := by convert c₁.symmVal_bdy x using 2; exact Subtype.ext hx.symm
        have hp2 : q.1.val.1 ∈ c₂.target := (hbdy ▸ hx) ▸ c₂.bdy_mem_target x
        have hsym2 : c₂.symmVal ⟨q.1.val.1, hp2⟩ = (x, 0) := by convert c₂.symmVal_bdy x using 2; exact Subtype.ext (hbdy ▸ hx).symm
        by_cases hu0 : 0 ≤ q.1.val.2
        · rw [doubleFromBdy_of_top_mem rfl hu0 hq.2, hsym1]; dsimp only; rw [show ((0 : EuclideanHalfSpace 1).1 0) + q.1.val.2 = q.1.val.2 by simp]
        · rw [doubleFromBdy_of_bot_mem rfl (lt_of_not_ge hu0) hp2, hsym2, hsym1]; dsimp only; rw [show q.1.val.2 - ((0 : EuclideanHalfSpace 1).1 0) = q.1.val.2 by simp]) ⟨hm, hp1⟩
  · rcases lt_or_ge 0 w.1.val.2 with hpos | hnonpos
    · by_cases hp : w.1.val.1 ∈ c₁.target
      · let U : Opens B := ⟨{q | 0 < q.1.val.2 ∧ q.1.val.1 ∈ c₁.target}, (isOpen_Ioi.preimage hU.continuous).inter (c₁.targetOpen.isOpen.preimage hP.continuous)⟩
        have hsym : ContMDiff (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun q : U ↦ c₁.symmVal ⟨q.1.1.val.1, q.2.2⟩) :=
          contMDiff_subtype_val.comp (c₁.toDiffeomorph.symm.contMDiff.comp ((BoundaryCollar.contMDiff_opens_iff).mpr (hP.comp contMDiff_subtype_val)))
        exact contMDiffAt_doubleFromBdy_seam (U := U) c₁ (fun q ↦ q.2.2) (fun q ↦ (c₁.symmVal ⟨q.1.1.val.1, q.2.2⟩).2.1 0 + q.1.1.val.2)
          ((contMDiff_halfCoord.comp (contMDiff_snd.comp hsym)).add (hU.comp contMDiff_subtype_val))
          (fun q ↦ doubleKappa_mapsTo ⟨by linarith [doubleL_pos, (c₁.symmVal ⟨q.1.1.val.1, q.2.2⟩).2.2, q.2.1], by linarith [c₁.symmVal_mem_collar ⟨q.1.1.val.1, q.2.2⟩, q.1.1.prop.1.2]⟩)
          (fun q ↦ doubleFromBdy_of_top_mem rfl q.2.1.le q.2.2) ⟨hpos, hp⟩
      · let U : Opens B := ⟨{q | 0 < q.1.val.2 ∧ q.1.val.1 ∈ collarFarOpen c₁}, (isOpen_Ioi.preimage hU.continuous).inter ((collarFarOpen c₁).isOpen.preimage hP.continuous)⟩
        refine contMDiffAt_doubleFromBdy_far (U := U) D.openEmbedLeftDiffeo (fun q ⟨y, hy⟩ ↦ q.2.2 ⟨⟨(y, 0), mem_collarDomain_zero _⟩, by norm_num, hy⟩) (fun ⟨q, hq⟩ ↦ ?_) ⟨hpos, fun ⟨q, _, hq⟩ ↦ hp (hq ▸ c₁.val_mem_target q)⟩
        by_cases hm1 : q.1.val.1 ∈ c₁.target
        · rw [doubleFromBdy_of_top_mem rfl hq.1.le hm1]
          have hge : 1 / 2 ≤ (c₁.symmVal ⟨q.1.val.1, hm1⟩).2.1 0 := le_of_not_ge fun hle ↦ hq.2 ⟨⟨c₁.symmVal ⟨q.1.val.1, hm1⟩, c₁.symmVal_mem_collar ⟨q.1.val.1, hm1⟩⟩, hle, c₁.val_symmVal ⟨q.1.val.1, hm1⟩⟩
          have huL : q.1.val.2 = doubleL := by
            rcases (DoubleSpace.mem_boundary_iff q.1).mp q.2 with ⟨_, htop⟩ | ⟨hle, _⟩
            · rw [collarDecay_eq_zero_of_mem_farOpen c₁ hq.2, add_zero] at htop; by_contra hne; linarith [smoothRise_lt_one_of_lt ((div_lt_one doubleL_pos).mpr (lt_of_le_of_ne q.1.prop.1.2 hne))]
            · linarith [hq.1]
          have hlt := c₁.symmVal_mem_collar ⟨q.1.val.1, hm1⟩; have hnn := (c₁.symmVal ⟨q.1.val.1, hm1⟩).2.2
          rw [show doubleKappa ((c₁.symmVal ⟨q.1.val.1, hm1⟩).2.1 0 + q.1.val.2) = 1 - (c₁.symmVal ⟨q.1.val.1, hm1⟩).2.1 0 by rw [huL, doubleKappa_of_ge (by linarith)]; ring]
          obtain ⟨_, hEq⟩ := D.seamInvFun_of_le (p := ((c₁.symmVal ⟨q.1.val.1, hm1⟩).1, mkHalfClamped (1 - (c₁.symmVal ⟨q.1.val.1, hm1⟩).2.1 0))) (c₁.symmVal ⟨q.1.val.1, hm1⟩).1
            (by rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; linarith) (by rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; linarith)
          exact hEq.trans (congrArg D.ι₁ (collar_val_eq_of_snd c₁ hm1 _ (by rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; ring)))
        · exact doubleFromBdy_of_top_notMem rfl hq.1.le hm1
    · have hneg : w.1.val.2 < 0 := lt_of_le_of_ne hnonpos fun h0 ↦ hm ⟨by linarith [doubleL_pos], by linarith [doubleL_pos]⟩
      by_cases hp : w.1.val.1 ∈ c₂.target
      · let U : Opens B := ⟨{q | q.1.val.2 < 0 ∧ q.1.val.1 ∈ c₂.target}, (isOpen_Iio.preimage hU.continuous).inter (c₂.targetOpen.isOpen.preimage hP.continuous)⟩
        have hsym : ContMDiff (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun q : U ↦ c₂.symmVal ⟨q.1.1.val.1, q.2.2⟩) :=
          contMDiff_subtype_val.comp (c₂.toDiffeomorph.symm.contMDiff.comp ((BoundaryCollar.contMDiff_opens_iff).mpr (hP.comp contMDiff_subtype_val)))
        exact contMDiffAt_doubleFromBdy_seam (U := U) c₂ (fun q ↦ q.2.2) (fun q ↦ q.1.1.val.2 - (c₂.symmVal ⟨q.1.1.val.1, q.2.2⟩).2.1 0)
          ((hU.comp contMDiff_subtype_val).sub (contMDiff_halfCoord.comp (contMDiff_snd.comp hsym)))
          (fun q ↦ doubleKappa_mapsTo ⟨by linarith [c₂.symmVal_mem_collar ⟨q.1.1.val.1, q.2.2⟩, q.1.1.prop.1.1], by linarith [doubleL_pos, (c₂.symmVal ⟨q.1.1.val.1, q.2.2⟩).2.2, q.2.1]⟩)
          (fun q ↦ doubleFromBdy_of_bot_mem rfl q.2.1 q.2.2) ⟨hneg, hp⟩
      · let U : Opens B := ⟨{q | q.1.val.2 < 0 ∧ q.1.val.1 ∈ collarFarOpen c₂}, (isOpen_Iio.preimage hU.continuous).inter ((collarFarOpen c₂).isOpen.preimage hP.continuous)⟩
        refine contMDiffAt_doubleFromBdy_far (U := U) D.openEmbedRightDiffeo (fun q ⟨y, hy⟩ ↦ q.2.2 ⟨⟨(y, 0), mem_collarDomain_zero _⟩, by norm_num, hy⟩) (fun ⟨q, hq⟩ ↦ ?_) ⟨hneg, fun ⟨q, _, hq⟩ ↦ hp (hq ▸ c₂.val_mem_target q)⟩
        by_cases hm2 : q.1.val.1 ∈ c₂.target
        · rw [doubleFromBdy_of_bot_mem rfl hq.1 hm2]
          have hge : 1 / 2 ≤ (c₂.symmVal ⟨q.1.val.1, hm2⟩).2.1 0 := le_of_not_ge fun hle ↦ hq.2 ⟨⟨c₂.symmVal ⟨q.1.val.1, hm2⟩, c₂.symmVal_mem_collar ⟨q.1.val.1, hm2⟩⟩, hle, c₂.val_symmVal ⟨q.1.val.1, hm2⟩⟩
          have huL : q.1.val.2 = -doubleL := by
            rcases (DoubleSpace.mem_boundary_iff q.1).mp q.2 with ⟨hge', _⟩ | ⟨_, hbot⟩
            · linarith [hq.1]
            · rw [collarDecay_eq_zero_of_mem_farOpen c₂ hq.2, add_zero] at hbot
              by_contra hne; linarith [smoothRise_lt_one_of_lt ((div_lt_one doubleL_pos).mpr (lt_of_le_of_ne (by linarith [q.1.prop.1.1] : -q.1.val.2 ≤ doubleL) fun h ↦ hne (by linarith)))]
          have hlt := c₂.symmVal_mem_collar ⟨q.1.val.1, hm2⟩; have hnn := (c₂.symmVal ⟨q.1.val.1, hm2⟩).2.2
          rw [show doubleKappa (q.1.val.2 - (c₂.symmVal ⟨q.1.val.1, hm2⟩).2.1 0) = 1 + (c₂.symmVal ⟨q.1.val.1, hm2⟩).2.1 0 by rw [huL, doubleKappa_of_le (by linarith)]; ring]
          obtain ⟨_, hEq⟩ := D.seamInvFun_of_gt (p := ((c₂.symmVal ⟨q.1.val.1, hm2⟩).1, mkHalfClamped (1 + (c₂.symmVal ⟨q.1.val.1, hm2⟩).2.1 0))) (c₂.symmVal ⟨q.1.val.1, hm2⟩).1
            (by rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; linarith) (by rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; linarith)
          exact hEq.trans (congrArg D.ι₂ (collar_val_eq_of_snd c₂ hm2 _ (by rw [mkHalfClamped_val_zero, max_eq_left (by linarith)]; ring)))
        · exact doubleFromBdy_of_bot_notMem rfl hq.1 hm2

/-- Boundary diffeomorphism `EmptyBdyClosed d D.GluedManifold _ ≃ₘ^∞ ∂(DoubleSpace c₁ c₂ h₁ h₂)`. -/
def doubleBdyDiffeo (hbdy : c₁.bdy = c₂.bdy) :
    Diffeomorph (𝓡 (d + 1)) (𝓡 (d + 1))
      (EmptyBdyClosed d (fullGluingData c₁ c₂ h₁ h₂).GluedManifold (boundary_fullGluingData c₁ c₂ h₁ h₂))
      (((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂)) ∞ where
  toEquiv :=
    { toFun := fun z ↦ ⟨⟨doubleToVal hbdy z.val, (doubleToVal_mem_bdy hbdy z.val).1⟩, (doubleToVal_mem_bdy hbdy z.val).2⟩
      invFun := fun w ↦ ⟨doubleFromBdy w⟩
      left_inv := fun ⟨z⟩ ↦ EmptyBdyClosed.ext (doubleFromBdy_doubleToVal hbdy z)
      right_inv := fun w ↦ Subtype.ext (DoubleSpace.ext (doubleToVal_doubleFromBdy hbdy w)) }
  contMDiff_toFun := EmptyBdyClosed.contMDiff_from_iff.mpr (contMDiff_mk_boundary.mpr fun z ↦ DoubleSpace.contMDiffAt_iff_val.mpr (contMDiff_doubleToVal hbdy z))
  contMDiff_invFun := EmptyBdyClosed.contMDiff_to_iff.mpr (contMDiff_doubleFromBdy hbdy)

/-! ### 3. Null-Bordism of the Double with Arbitrary Collars -/

/-- For any compact smooth `(d + 1)`-manifold with boundary `M`, any continuous map `f : M → X`,
and any two full-boundary collars `c₁, c₂` with `c₁.bdy = c₂.bdy`, the closed double
`(M, c₁) ∪_N (M, c₂)` vanishes in `UnorientedBordismGroup (d + 1) X`. -/
theorem double_nullBordant_anyCollars [CompactSpace M] {X : Type*} [TopologicalSpace X]
    (c₁ c₂ : BoundaryCollar (𝓡 d) ∞ N M)
    (h₁ : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M)
    (h₂ : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M)
    (hbdy : c₁.bdy = c₂.bdy) (f : M → X) (hf : Continuous f) :
    gluedClosedClass c₁ c₂ h₁ h₂ f f hf hf (fun x ↦ congrArg f (congrFun hbdy x)) = 0 := by
  let D := fullGluingData c₁ c₂ h₁ h₂
  have hsTop_c : ContinuousOn (fun s ↦ curveS (doubleKappaInv (1 - s))) (Ico 0 1) :=
    continuousOn_curveS.comp (contDiffOn_doubleKappaInv.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      fun s hs ↦ ⟨by change 0 < 1 - s; linarith [hs.2], by change 1 - s < 2; linarith [hs.1]⟩) fun s hs ↦
        ⟨doubleKappaInv_nonneg_of_le_one ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith [hs.1]),
          (doubleKappaInv_mapsTo ⟨by linarith [hs.2], by linarith [hs.1]⟩).2⟩
  have hsBot_c : ContinuousOn (fun s ↦ curveS (-doubleKappaInv (1 + s))) (Ico 0 1) :=
    continuousOn_curveS.comp ((contDiffOn_doubleKappaInv.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ ⟨by change 0 < 1 + s; linarith [hs.1], by change 1 + s < 2; linarith [hs.2]⟩).neg) fun s hs ↦ by
        have h1 : 1 + s ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ⟨neg_nonneg.mpr (doubleKappaInv_nonpos_of_ge_one h1 (by linarith [hs.1])), by linarith [(doubleKappaInv_mapsTo h1).1]⟩
  obtain ⟨HP, hHP, hHP0, hHP1, hHPb⟩ := exists_collarHomotopy f hf c₁ (fun s ↦ curveS (doubleKappaInv (1 - s))) hsTop_c
    (fun s hs ↦ by have ht : 1 - s ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
                   have hp := curve_props (doubleKappaInv_nonneg_of_le_one ht (by linarith [hs.1])) (doubleKappaInv_mapsTo ht).2; exact ⟨hp.1, hp.2.1⟩)
    (fun s hs ↦ by have hlam : doubleKappaInv (1 - s) = s + doubleL := by rw [show 1 - s = doubleKappa (s + doubleL) by rw [doubleKappa_of_ge (by linarith [hs.1])]; ring, doubleKappaInv_doubleKappa]
                   rw [hlam]; unfold curveS curveU; rw [if_neg (by linarith [doubleL_pos, hs.1]), if_neg (by linarith [hs.1])]; ring)
    (by rw [sub_zero, doubleKappaInv_one]; unfold curveS curveU; rw [if_pos (by linarith [doubleL_pos]), sub_self])
  obtain ⟨HQ, hHQ, hHQ0, hHQ1, hHQb⟩ := exists_collarHomotopy f hf c₂ (fun s ↦ curveS (-doubleKappaInv (1 + s))) hsBot_c
    (fun s hs ↦ by have ht : 1 + s ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
                   have hp := curve_props (neg_nonneg.mpr (doubleKappaInv_nonpos_of_ge_one ht (by linarith [hs.1]))) (by linarith [(doubleKappaInv_mapsTo ht).1]); exact ⟨hp.1, hp.2.1⟩)
    (fun s hs ↦ by have hlam : -doubleKappaInv (1 + s) = s + doubleL := by rw [show 1 + s = doubleKappa (-(s + doubleL)) by rw [doubleKappa_of_le (by linarith [hs.1])]; ring, doubleKappaInv_doubleKappa]; ring
                   rw [hlam]; unfold curveS curveU; rw [if_neg (by linarith [doubleL_pos, hs.1]), if_neg (by linarith [hs.1])]; ring)
    (by rw [add_zero, doubleKappaInv_one, neg_zero]; unfold curveS curveU; rw [if_pos (by linarith [doubleL_pos]), sub_self])
  have hHP0' : ∀ p, HP (⊥, p) = f (doubleToValTop c₁ p).1 := fun p ↦ (hHP0 p).trans (by unfold doubleToValTop; split_ifs <;> rfl)
  have hHQ0' : ∀ p, HQ (⊥, p) = f (doubleToValBot c₂ p).1 := fun p ↦ (hHQ0 p).trans (by unfold doubleToValBot; split_ifs <;> rfl)
  have hfTop_c : Continuous (fun p ↦ f (doubleToValTop c₁ p).1) := (hHP.comp (continuous_const.prodMk continuous_id)).congr hHP0'
  have hfBot_c : Continuous (fun p ↦ f (doubleToValBot c₂ p).1) := (hHQ.comp (continuous_const.prodMk continuous_id)).congr hHQ0'
  have hag : ∀ x : N, f (doubleToValTop c₁ (c₁.bdy x)).1 = f (doubleToValBot c₂ (c₂.bdy x)).1 := fun x ↦ congrArg (fun z ↦ f z.1) (doubleToVal_agree hbdy x)
  rw [← gluedClosedClass_of_homotopy c₁ c₂ h₁ h₂ hfTop_c hf hfBot_c hf hag (fun x ↦ congrArg f (congrFun hbdy x)) HP HQ hHP hHQ hHP0' hHP1 hHQ0' hHQ1 (fun r x ↦ by rw [hHPb, hHQb, hbdy])]
  let U : UncollaredSmoothBordism
      (gluedClosedSingularManifold c₁ c₂ h₁ h₂ (fun p ↦ f (doubleToValTop c₁ p).1) (fun p ↦ f (doubleToValBot c₂ p).1) hfTop_c hfBot_c hag)
      (HausdorffSingularManifold.empty X PEmpty (𝓡 (d + 1))) :=
    { W := DoubleSpace c₁ c₂ h₁ h₂, F := fun w ↦ f w.val.1, hF := hf.comp (continuous_fst.comp DoubleSpace.continuous_val)
      bdyDiffeo := (Diffeomorph.sumEmpty (I := 𝓡 (d + 1)) (M := EmptyBdyClosed d D.GluedManifold (boundary_fullGluingData c₁ c₂ h₁ h₂)) (M' := PEmpty) (n := ∞)).trans (doubleBdyDiffeo hbdy)
      left_compat := fun ⟨z⟩ ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr _ => rfl
      right_compat := fun e ↦ e.elim }
  exact Quotient.sound U.exists_smoothBordism

end DoubleBdyDiffeo
end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
