/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.LinkMidAlgebra
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.Z2BulkState

/-!
# Finite-Box Link-Midpoint Geometry & 3-Way Link Split for 4D Pure `ℤ₂`

Sets up the link-midpoint time-symmetric 4D boxes `[-n, n]³ × [-n, n + 1]`
(`L ρ = if ρ = 3 then 2 * n + 1 else 2 * n`) reflecting across `t = 1/2`
(`t_box ↦ (2n + 1) - t_box`), proving:

1. **Exhaustion & Convergence (`isExhaustionZ4_z2LinkMidBox`, `tendsto_z2BoxState_z2LinkMidBox`).**
2. **Exact Link-Midpoint Reflection & Observable Reflection (`reflectLinkMidLinkZ2`,
   `reflectLinkMidConfigZ2`, `evalZ2ObsBox_linkMidReflect`).**
3. **3-Way Link Partition & Configuration Bijection (`mergeLinkMidZ2`, `linkMidConfigEquivZ2`,
   `reflectLinkMidConfigZ2_merge`).**
-/

namespace SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

open scoped Real BigOperators
open Filter _root_.Topology
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. Link-Midpoint Symmetric Boxes & Convergence to `z2BulkState` -/

/-- Lower corner `(-n, -n, -n, -n)` of the `ℤ₂` link-midpoint symmetric box. -/
def z2LinkMidLo (n : ℕ) : SiteZ4 := fun _ => -(n : ℤ)

/-- Edge lengths `(2n, 2n, 2n, 2n + 1)` of the `ℤ₂` link-midpoint symmetric box. -/
def z2LinkMidL (n : ℕ) (ρ : Fin 4) : ℕ := if ρ = 3 then 2 * n + 1 else 2 * n

@[simp] lemma z2LinkMidL_three (n : ℕ) : z2LinkMidL n 3 = 2 * n + 1 := rfl
@[simp] lemma z2LinkMidL_ne_three (n : ℕ) {ρ : Fin 4} (h : ρ ≠ 3) : z2LinkMidL n ρ = 2 * n := if_neg h

lemma isExhaustionZ4_z2LinkMidBox : IsExhaustionZ4 z2LinkMidLo z2LinkMidL := fun ρ => by
  constructor
  · exact Filter.tendsto_atBot.mpr fun b => Filter.eventually_atTop.mpr
      ⟨(-b).toNat, fun n hn => by simp only [z2LinkMidLo]; omega⟩
  · exact Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr
      ⟨b.toNat, fun n hn => by by_cases h : ρ = 3 <;> simp [z2LinkMidLo, z2LinkMidL, h] <;> omega⟩

lemma tendsto_z2BoxState_z2LinkMidBox {β : ℝ} (hβ : 0 ≤ β) (F : Z2LocalObs) :
    Tendsto (fun n => z2BoxState (z2LinkMidLo n) (z2LinkMidL n) β F) atTop
      (nhds (z2BulkState β F)) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [z2BoxState_zero]
  | add a b iha ihb => simp_rw [z2BoxState_add, map_add]; exact iha.add ihb
  | single J c =>
    have hS : z2BulkState β (AddMonoidAlgebra.single J c) = c * (z2BulkWilson β J : ℂ) := by
      have hEq : AddMonoidAlgebra.single J c = c • z2WilsonObs J := by
        rw [z2WilsonObs, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hEq, map_smul, z2BulkState_wilson, smul_eq_mul]
    rw [hS]
    obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_chain J.1
    have hLim : Tendsto (fun n => c * (z2ChainBoxExpect (z2LinkMidLo n) (z2LinkMidL n) J.1 β : ℂ))
        atTop (nhds (c * (z2BulkWilson β J : ℂ))) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_z2ChainBoxExpect_arbitrary_exhaustion z2LinkMidLo z2LinkMidL
          isExhaustionZ4_z2LinkMidBox J hβ)).const_mul c
    refine hLim.congr' ?_
    filter_upwards [isExhaustionZ4_z2LinkMidBox.eventually_boxLe lo₀ L₀] with n hLe
    rw [z2BoxState_single, z2ChainBoxExpect, if_pos (chainInBoxZ2_mono hLe hIn₀)]

/-! ### 2. Finite-Box Link-Midpoint Reflection & 3-Way Link Partition -/

section BoxLinkMidZ2

variable (n : ℕ)

lemma link4D_mk_eq_lm {L : Fin 4 → ℕ} {μ : Fin 4} {v₁ v₂ : Site4D L}
    {h₁ : (v₁ μ).1 < L μ} {h₂ : (v₂ μ).1 < L μ} (h : v₁ = v₂) :
    (⟨μ, ⟨v₁, h₁⟩⟩ : Link4D L) = ⟨μ, ⟨v₂, h₂⟩⟩ := by subst h; rfl

lemma site_t_le_z2LinkMid (v : Site4D (z2LinkMidL n)) : (v 3).1 ≤ 2 * n + 1 := by
  have h : (v 3).1 < 2 * n + 2 := (v 3).2; omega

/-- Site reflection `t_box ↦ (2n + 1) - t_box` on `Site4D (z2LinkMidL n)`. -/
def reflectLinkMidSiteZ2 (v : Site4D (z2LinkMidL n)) : Site4D (z2LinkMidL n) :=
  Function.update v 3 ⟨2 * n + 1 - (v 3).1, by have := site_t_le_z2LinkMid n v; show 2 * n + 1 - (v 3).1 < 2 * n + 2; omega⟩

/-- Temporal-edge base reflection `t_box ↦ 2n - t_box` for `t_box < 2n + 1`. -/
def reflectLinkMidTimeEdgeZ2 (v : Site4D (z2LinkMidL n)) (_ht : (v 3).1 < z2LinkMidL n 3) :
    Site4D (z2LinkMidL n) :=
  Function.update v 3 ⟨2 * n - (v 3).1, by have : (v 3).1 < 2 * n + 1 := _ht; show 2 * n - (v 3).1 < 2 * n + 2; omega⟩

@[simp] lemma reflectLinkMidSiteZ2_three (v : Site4D (z2LinkMidL n)) :
    (reflectLinkMidSiteZ2 n v 3).1 = 2 * n + 1 - (v 3).1 := by
  unfold reflectLinkMidSiteZ2; rw [Function.update_self]

@[simp] lemma reflectLinkMidSiteZ2_ne (v : Site4D (z2LinkMidL n)) {ρ : Fin 4} (h : ρ ≠ 3) :
    reflectLinkMidSiteZ2 n v ρ = v ρ := Function.update_of_ne h _ v

@[simp] lemma reflectLinkMidTimeEdgeZ2_three (v : Site4D (z2LinkMidL n))
    (ht : (v 3).1 < z2LinkMidL n 3) :
    (reflectLinkMidTimeEdgeZ2 n v ht 3).1 = 2 * n - (v 3).1 := by
  unfold reflectLinkMidTimeEdgeZ2; rw [Function.update_self]

@[simp] lemma reflectLinkMidTimeEdgeZ2_ne (v : Site4D (z2LinkMidL n))
    (ht : (v 3).1 < z2LinkMidL n 3) {ρ : Fin 4} (h : ρ ≠ 3) :
    reflectLinkMidTimeEdgeZ2 n v ht ρ = v ρ := Function.update_of_ne h _ v

lemma reflectLinkMidSiteZ2_invol (v : Site4D (z2LinkMidL n)) :
    reflectLinkMidSiteZ2 n (reflectLinkMidSiteZ2 n v) = v := by
  funext ρ; by_cases h : ρ = 3
  · subst h; apply Fin.ext; simp only [reflectLinkMidSiteZ2_three]; have := site_t_le_z2LinkMid n v; omega
  · simp [h]

lemma reflectLinkMidTimeEdgeZ2_lt (v : Site4D (z2LinkMidL n)) (ht : (v 3).1 < z2LinkMidL n 3) :
    (reflectLinkMidTimeEdgeZ2 n v ht 3).1 < z2LinkMidL n 3 := by
  have ht' : (v 3).1 < 2 * n + 1 := ht; rw [reflectLinkMidTimeEdgeZ2_three]
  show 2 * n - (v 3).1 < 2 * n + 1; omega

lemma reflectLinkMidTimeEdgeZ2_invol (v : Site4D (z2LinkMidL n)) (ht : (v 3).1 < z2LinkMidL n 3) :
    reflectLinkMidTimeEdgeZ2 n (reflectLinkMidTimeEdgeZ2 n v ht)
      (reflectLinkMidTimeEdgeZ2_lt n v ht) = v := by
  have ht' : (v 3).1 < 2 * n + 1 := ht; funext ρ; by_cases h : ρ = 3
  · subst h; apply Fin.ext; simp only [reflectLinkMidTimeEdgeZ2_three]; omega
  · simp [h]

private def reflectLinkMidLinkFunZ2 (e : Link4D (z2LinkMidL n)) : Link4D (z2LinkMidL n) :=
  if h3 : e.1 = 3 then
    ⟨3, ⟨reflectLinkMidTimeEdgeZ2 n e.2.1 (h3 ▸ e.2.2),
      reflectLinkMidTimeEdgeZ2_lt n e.2.1 (h3 ▸ e.2.2)⟩⟩
  else ⟨e.1, ⟨reflectLinkMidSiteZ2 n e.2.1, by simpa [h3] using e.2.2⟩⟩

private lemma reflectLinkMidLinkFunZ2_three {v : Site4D (z2LinkMidL n)} {ht : (v 3).1 < z2LinkMidL n 3} :
    reflectLinkMidLinkFunZ2 n ⟨3, ⟨v, ht⟩⟩ =
      ⟨3, ⟨reflectLinkMidTimeEdgeZ2 n v ht, reflectLinkMidTimeEdgeZ2_lt n v ht⟩⟩ := by
  unfold reflectLinkMidLinkFunZ2; rw [dif_pos rfl]

private lemma reflectLinkMidLinkFunZ2_spatial {μ : Fin 4} (h3 : μ ≠ 3)
    {v : Site4D (z2LinkMidL n)} {hμ : (v μ).1 < z2LinkMidL n μ} :
    reflectLinkMidLinkFunZ2 n ⟨μ, ⟨v, hμ⟩⟩ =
      ⟨μ, ⟨reflectLinkMidSiteZ2 n v, by simpa [h3] using hμ⟩⟩ := by
  unfold reflectLinkMidLinkFunZ2; rw [dif_neg h3]

private lemma reflectLinkMidLinkFunZ2_invol (e : Link4D (z2LinkMidL n)) :
    reflectLinkMidLinkFunZ2 n (reflectLinkMidLinkFunZ2 n e) = e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3
  · subst h3; rw [reflectLinkMidLinkFunZ2_three, reflectLinkMidLinkFunZ2_three]
    exact link4D_mk_eq_lm (reflectLinkMidTimeEdgeZ2_invol n v hμ)
  · rw [reflectLinkMidLinkFunZ2_spatial n h3, reflectLinkMidLinkFunZ2_spatial n h3]
    exact link4D_mk_eq_lm (reflectLinkMidSiteZ2_invol n v)

/-- Link-midpoint reflection equivalence on `Link4D (z2LinkMidL n)`. -/
def reflectLinkMidLinkZ2 : Link4D (z2LinkMidL n) ≃ Link4D (z2LinkMidL n) :=
  ⟨reflectLinkMidLinkFunZ2 n, reflectLinkMidLinkFunZ2 n,
    reflectLinkMidLinkFunZ2_invol n, reflectLinkMidLinkFunZ2_invol n⟩

@[simp] lemma reflectLinkMidLinkZ2_invol (e : Link4D (z2LinkMidL n)) :
    reflectLinkMidLinkZ2 n (reflectLinkMidLinkZ2 n e) = e := (reflectLinkMidLinkZ2 n).left_inv e

lemma reflectLinkMidLinkZ2_three {v : Site4D (z2LinkMidL n)} {ht : (v 3).1 < z2LinkMidL n 3} :
    reflectLinkMidLinkZ2 n ⟨3, ⟨v, ht⟩⟩ =
      ⟨3, ⟨reflectLinkMidTimeEdgeZ2 n v ht, reflectLinkMidTimeEdgeZ2_lt n v ht⟩⟩ :=
  reflectLinkMidLinkFunZ2_three n

lemma reflectLinkMidLinkZ2_spatial {μ : Fin 4} (h3 : μ ≠ 3)
    {v : Site4D (z2LinkMidL n)} {hμ : (v μ).1 < z2LinkMidL n μ} :
    reflectLinkMidLinkZ2 n ⟨μ, ⟨v, hμ⟩⟩ =
      ⟨μ, ⟨reflectLinkMidSiteZ2 n v, by simpa [h3] using hμ⟩⟩ :=
  reflectLinkMidLinkFunZ2_spatial n h3

lemma shiftedEmbedLink4D_reflectLinkMidLinkZ2 (e : Link4D (z2LinkMidL n)) :
    shiftedEmbedLink4D (z2LinkMidLo n) (reflectLinkMidLinkZ2 n e) =
      linkMidReflectLinkZ4 (shiftedEmbedLink4D (z2LinkMidLo n) e) := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩
  by_cases h3 : μ = 3
  · subst h3; rw [reflectLinkMidLinkZ2_three]
    refine Prod.ext rfl (funext fun ρ => ?_)
    unfold linkMidReflectLinkZ4
    simp only [shiftedEmbedLink4D_apply, ↓reduceIte, shiftSiteZ4, embedSite4D, z2LinkMidLo]
    have ht : (v 3).1 < 2 * n + 1 := hμ
    by_cases hρ : ρ = 3
    · subst hρ; simp only [reflectLinkMidTimeEdgeZ2_three, Function.update_self]; omega
    · simp only [reflectLinkMidTimeEdgeZ2_ne n v hμ hρ, Function.update_of_ne hρ, shiftSiteZ4,
        embedSite4D, z2LinkMidLo]
  · rw [reflectLinkMidLinkZ2_spatial n h3]
    unfold linkMidReflectLinkZ4; simp only [shiftedEmbedLink4D_apply, h3, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    have hv := site_t_le_z2LinkMid n v
    by_cases hρ : ρ = 3
    · subst hρ; simp only [reflectLinkMidSiteZ2_three, linkMidReflectSiteZ4_three, shiftSiteZ4,
        embedSite4D, z2LinkMidLo]; omega
    · simp only [reflectLinkMidSiteZ2_ne n v hρ, linkMidReflectSiteZ4_ne _ hρ, shiftSiteZ4,
        embedSite4D]

/-- Link-midpoint reflection on `Z2Config4D (z2LinkMidL n)`. -/
def reflectLinkMidConfigZ2 (U : Z2Config4D (z2LinkMidL n)) : Z2Config4D (z2LinkMidL n) :=
  fun e => U (reflectLinkMidLinkZ2 n e)

lemma reflectLinkMidConfigZ2_invol (U : Z2Config4D (z2LinkMidL n)) :
    reflectLinkMidConfigZ2 n (reflectLinkMidConfigZ2 n U) = U := by
  funext e; simp [reflectLinkMidConfigZ2]

lemma evalZ2ObsBox_linkMidReflect (F : Z2LocalObs) (U : Z2Config4D (z2LinkMidL n)) :
    evalZ2ObsBox (z2LinkMidLo n) (z2LinkMidL n) (z2ObsLinkMidReflect F) U =
      starRingEnd ℂ (evalZ2ObsBox (z2LinkMidLo n) (z2LinkMidL n) F (reflectLinkMidConfigZ2 n U)) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [evalZ2ObsBox_zero]
  | add a b iha ihb => rw [map_add, evalZ2ObsBox_add, evalZ2ObsBox_add, map_add, iha, ihb]
  | single J c =>
    rw [z2ObsLinkMidReflect, groupAlgAntiInvol_single, evalZ2ObsBox_single, evalZ2ObsBox_single,
      map_mul, Complex.conj_ofReal]
    congr 2; unfold spinProd
    refine Finset.prod_bij (fun e _ => reflectLinkMidLinkZ2 n e)
      (fun e he => by
        simp only [restrictChainZ2, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        rw [show (linkMidReflectChainZ2 J).1 = linkMidReflectChainZ2Raw J.1 from rfl,
          linkMidReflectChainZ2Raw_apply] at he
        rwa [shiftedEmbedLink4D_reflectLinkMidLinkZ2])
      (fun _ _ _ _ h => (reflectLinkMidLinkZ2 n).injective h)
      (fun e he => ⟨reflectLinkMidLinkZ2 n e, by
        simp only [restrictChainZ2, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        rw [show (linkMidReflectChainZ2 J).1 = linkMidReflectChainZ2Raw J.1 from rfl,
          linkMidReflectChainZ2Raw_apply]
        rwa [shiftedEmbedLink4D_reflectLinkMidLinkZ2, linkMidReflectLinkZ4_invol],
        reflectLinkMidLinkZ2_invol n e⟩)
      (fun e _ => by simp [reflectLinkMidConfigZ2])

/-- 3-way partition of `Link4D (z2LinkMidL n)` across `t = 1/2`. -/
def isCutLinkMidZ2 (e : Link4D (z2LinkMidL n)) : Prop := e.1 = 3 ∧ (e.2.1 3).1 = n
def isPosLinkMidZ2 (e : Link4D (z2LinkMidL n)) : Prop := n + 1 ≤ (e.2.1 3).1
def isNegLinkMidZ2 (e : Link4D (z2LinkMidL n)) : Prop :=
  (e.1 ≠ 3 ∧ (e.2.1 3).1 ≤ n) ∨ (e.1 = 3 ∧ (e.2.1 3).1 < n)

instance instDecIsCutLinkMidZ2 : DecidablePred (isCutLinkMidZ2 n) := fun _ => by unfold isCutLinkMidZ2; infer_instance
instance instDecIsPosLinkMidZ2 : DecidablePred (isPosLinkMidZ2 n) := fun _ => by unfold isPosLinkMidZ2; infer_instance
instance instDecIsNegLinkMidZ2 : DecidablePred (isNegLinkMidZ2 n) := fun _ => by unfold isNegLinkMidZ2; infer_instance

lemma isCutLinkMidZ2_reflect_eq {e : Link4D (z2LinkMidL n)} (hc : isCutLinkMidZ2 n e) :
    reflectLinkMidLinkZ2 n e = e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; rcases hc with ⟨rfl, ht⟩
  have hlt : (v 3).1 < 2 * n + 1 := by simpa [z2LinkMidL] using hμ
  rw [reflectLinkMidLinkZ2_three]; refine link4D_mk_eq_lm (funext fun ρ => ?_)
  by_cases hρ : ρ = 3
  · subst hρ; apply Fin.ext; simp only [reflectLinkMidTimeEdgeZ2_three]; change (v 3).1 = n at ht; omega
  · simp [hρ]

lemma isPosLinkMidZ2_reflect_iff (e : Link4D (z2LinkMidL n)) :
    isPosLinkMidZ2 n (reflectLinkMidLinkZ2 n e) ↔ isNegLinkMidZ2 n e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; unfold isPosLinkMidZ2 isNegLinkMidZ2
  by_cases h3 : μ = 3
  · subst h3; rw [reflectLinkMidLinkZ2_three]
    simp only [reflectLinkMidTimeEdgeZ2_three, ne_eq, not_true_eq_false, false_and, true_and, false_or]
    have : (v 3).1 < 2 * n + 1 := hμ; omega
  · rw [reflectLinkMidLinkZ2_spatial n h3]
    simp only [reflectLinkMidSiteZ2_three, h3, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    have := site_t_le_z2LinkMid n v; omega

lemma isNegLinkMidZ2_reflect_iff (e : Link4D (z2LinkMidL n)) :
    isNegLinkMidZ2 n (reflectLinkMidLinkZ2 n e) ↔ isPosLinkMidZ2 n e := by
  have h := isPosLinkMidZ2_reflect_iff n (reflectLinkMidLinkZ2 n e)
  rw [reflectLinkMidLinkZ2_invol] at h; exact h.symm

abbrev CutLinkMidZ2 (n : ℕ) := { e : Link4D (z2LinkMidL n) // isCutLinkMidZ2 n e }
abbrev PosLinkMidZ2 (n : ℕ) := { e : Link4D (z2LinkMidL n) // isPosLinkMidZ2 n e }

private lemma isNegLinkMidZ2_of_not_cut_not_pos {e : Link4D (z2LinkMidL n)}
    (hc : ¬ isCutLinkMidZ2 n e) (hp : ¬ isPosLinkMidZ2 n e) : isNegLinkMidZ2 n e := by
  unfold isCutLinkMidZ2 at hc; unfold isPosLinkMidZ2 at hp; unfold isNegLinkMidZ2
  by_cases h3 : e.1 = 3
  · exact Or.inr ⟨h3, by omega⟩
  · exact Or.inl ⟨h3, by omega⟩

/-- Reconstruct a full `Z2Config4D (z2LinkMidL n)` from `(uCut, uPlus, uMinus)`. -/
def mergeLinkMidZ2 (uCut : CutLinkMidZ2 n → ZMod 2) (uPlus uMinus : PosLinkMidZ2 n → ZMod 2) :
    Z2Config4D (z2LinkMidL n) :=
  fun e =>
    if hc : isCutLinkMidZ2 n e then uCut ⟨e, hc⟩
    else if hp : isPosLinkMidZ2 n e then uPlus ⟨e, hp⟩
    else uMinus ⟨reflectLinkMidLinkZ2 n e, (isPosLinkMidZ2_reflect_iff n e).mpr (isNegLinkMidZ2_of_not_cut_not_pos n hc hp)⟩

lemma reflectLinkMidConfigZ2_merge (uCut : CutLinkMidZ2 n → ZMod 2)
    (uPlus uMinus : PosLinkMidZ2 n → ZMod 2) :
    reflectLinkMidConfigZ2 n (mergeLinkMidZ2 n uCut uPlus uMinus) =
      mergeLinkMidZ2 n uCut uMinus uPlus := by
  funext e; unfold reflectLinkMidConfigZ2
  by_cases hc : isCutLinkMidZ2 n e
  · rw [isCutLinkMidZ2_reflect_eq n hc]; simp only [mergeLinkMidZ2, dif_pos hc]
  · by_cases hp : isPosLinkMidZ2 n e
    · have hnR : isNegLinkMidZ2 n (reflectLinkMidLinkZ2 n e) := (isNegLinkMidZ2_reflect_iff n e).mpr hp
      have hcR : ¬ isCutLinkMidZ2 n (reflectLinkMidLinkZ2 n e) := fun h => by
        rcases hnR with ⟨h3, _⟩ | ⟨_, hlt⟩; exact h3 h.1; rw [h.2] at hlt; omega
      have hpR : ¬ isPosLinkMidZ2 n (reflectLinkMidLinkZ2 n e) := fun h => by
        unfold isPosLinkMidZ2 at h; rcases hnR with ⟨_, hle⟩ | ⟨_, hlt⟩ <;> omega
      unfold mergeLinkMidZ2; rw [dif_neg hcR, dif_neg hpR, dif_neg hc, dif_pos hp]
      congr 1; exact Subtype.ext (reflectLinkMidLinkZ2_invol n e)
    · have hn := isNegLinkMidZ2_of_not_cut_not_pos n hc hp
      have hpR : isPosLinkMidZ2 n (reflectLinkMidLinkZ2 n e) := (isPosLinkMidZ2_reflect_iff n e).mpr hn
      have hcR : ¬ isCutLinkMidZ2 n (reflectLinkMidLinkZ2 n e) := fun h => by
        unfold isPosLinkMidZ2 at hpR; rw [h.2] at hpR; omega
      unfold mergeLinkMidZ2; rw [dif_neg hcR, dif_pos hpR, dif_neg hc, dif_neg hp]

/-- Exact bijection `Z2Config4D (z2LinkMidL n) ≃ (uCut, uPlus, uMinus)`. -/
def linkMidConfigEquivZ2 :
    Z2Config4D (z2LinkMidL n) ≃
      (CutLinkMidZ2 n → ZMod 2) × (PosLinkMidZ2 n → ZMod 2) × (PosLinkMidZ2 n → ZMod 2) where
  toFun U := (fun e => U e.1, fun e => U e.1, fun e => U (reflectLinkMidLinkZ2 n e.1))
  invFun p := mergeLinkMidZ2 n p.1 p.2.1 p.2.2
  left_inv U := by
    funext e; dsimp only; unfold mergeLinkMidZ2
    split_ifs <;> simp [reflectLinkMidLinkZ2_invol]
  right_inv p := by
    rcases p with ⟨uCut, uPlus, uMinus⟩
    refine Prod.ext (funext fun ⟨e, hc⟩ => by simp [mergeLinkMidZ2, hc])
      (Prod.ext (funext fun ⟨e, hp⟩ => by
        have hc : ¬ isCutLinkMidZ2 n e := fun h => by unfold isPosLinkMidZ2 at hp; rw [h.2] at hp; omega
        simp [mergeLinkMidZ2, hc, hp])
      (funext fun ⟨e, hp⟩ => by
        have hnR : isNegLinkMidZ2 n (reflectLinkMidLinkZ2 n e) := (isNegLinkMidZ2_reflect_iff n e).mpr hp
        have hcR : ¬ isCutLinkMidZ2 n (reflectLinkMidLinkZ2 n e) := fun h => by
          rcases hnR with ⟨h3, _⟩ | ⟨_, hlt⟩; exact h3 h.1; rw [h.2] at hlt; omega
        have hpR : ¬ isPosLinkMidZ2 n (reflectLinkMidLinkZ2 n e) := fun h => by
          unfold isPosLinkMidZ2 at h; rcases hnR with ⟨_, hle⟩ | ⟨_, hlt⟩ <;> omega
        dsimp only; unfold mergeLinkMidZ2; rw [dif_neg hcR, dif_neg hpR]
        congr 1; exact Subtype.ext (reflectLinkMidLinkZ2_invol n e)))

end BoxLinkMidZ2

end
end SymmetryPhysics.LatticeGauge.LatticeTimeEvolution
