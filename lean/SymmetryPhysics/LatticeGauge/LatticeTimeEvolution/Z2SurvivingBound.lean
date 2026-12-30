/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.Z2LinkMidReflection

/-!
# Volume-Uniform Surviving-State Lower Bound for 4D Pure `ℤ₂` (`∀ β > 0`)

Proves the volume-uniform strictly positive lower bound on the one-step connected transfer
expectation of the centered `t = 0` spatial plaquette fluctuation
`F₀ = W_{p₀} - ω_β(W_{p₀}) · 1` (`⊥ Ω`):

`(1 / 4) * (Real.tanh β) ^ 4 * (1 - (z2BulkWilson β refSpatialPlaqChainZ2.1) ^ 2) ^ 2 ≤`
`  (z2BulkState β (Θ_0(F₀) * τ_1(F₀))).re`

by pairing each cut-closed crossing-plaquette subset `S` with `S △ S*` (where `S*` consists of the
4 side temporal plaquettes of the unit cube connecting `p₀` at `t = 0` to `τ_1 p₀` at `t = 1`),
uniformly over all finite link-midpoint boxes `n ≥ 2` and passing directly to infinite volume.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

open scoped Real BigOperators
open Filter _root_.Topology
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-- Elementary two-variable quadratic lower bound used for both `ℤ₂` and `U(1)` volume-uniform
surviving-state bounds: for `0 ≤ c ≤ 1` and all `x, y ∈ ℝ`,
`(1/2) (1 - c^2)^2 x^2 ≤ (x - c y)^2 + (y - c x)^2`. -/
lemma two_var_sq_bound {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (1 / 2 : ℝ) * (1 - c ^ 2) ^ 2 * x ^ 2 ≤ (x - c * y) ^ 2 + (y - c * x) ^ 2 := by
  have hId : (1 - c ^ 2) * x = (x - c * y) + c * (y - c * x) := by ring
  have hSq : ((x - c * y) + c * (y - c * x)) ^ 2 ≤
      2 * (x - c * y) ^ 2 + 2 * (c * (y - c * x)) ^ 2 := by
    nlinarith [sq_nonneg ((x - c * y) - c * (y - c * x))]
  have hcSq : c ^ 2 ≤ 1 := by nlinarith
  have hC : 2 * (c * (y - c * x)) ^ 2 ≤ 2 * (y - c * x) ^ 2 := by
    have : (c * (y - c * x)) ^ 2 = c ^ 2 * (y - c * x) ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg (y - c * x)]
  have hL : (1 - c ^ 2) ^ 2 * x ^ 2 = ((1 - c ^ 2) * x) ^ 2 := by ring
  linarith [hL, hId]

private lemma sum_symmDiff_z2 {ι : Type*} [DecidableEq ι] (f : ι → ZMod 2)
    (S₁ S₂ : Finset ι) :
    ∑ i ∈ symmDiff S₁ S₂, f i = ∑ i ∈ S₁, f i + ∑ i ∈ S₂, f i := by
  have hSD : symmDiff S₁ S₂ = (S₁ \ S₂) ∪ (S₂ \ S₁) := symmDiff_def S₁ S₂
  have hDisj : Disjoint (S₁ \ S₂) (S₂ \ S₁) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hSD, Finset.sum_union hDisj]
  have hs1 : ∑ i ∈ S₁ \ S₂, f i + ∑ i ∈ S₁ ∩ S₂, f i = ∑ i ∈ S₁, f i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S₁ S₂), Finset.sdiff_union_inter]
  have hs2 : ∑ i ∈ S₂ \ S₁, f i + ∑ i ∈ S₁ ∩ S₂, f i = ∑ i ∈ S₂, f i := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S₂ S₁), Finset.sdiff_union_inter]
  have hDouble : ∑ i ∈ S₁ ∩ S₂, f i + ∑ i ∈ S₁ ∩ S₂, f i = 0 := z2_add_self _
  calc ∑ i ∈ S₁ \ S₂, f i + ∑ i ∈ S₂ \ S₁, f i
      = (∑ i ∈ S₁ \ S₂, f i + ∑ i ∈ S₁ ∩ S₂, f i) +
        (∑ i ∈ S₂ \ S₁, f i + ∑ i ∈ S₁ ∩ S₂, f i) -
        (∑ i ∈ S₁ ∩ S₂, f i + ∑ i ∈ S₁ ∩ S₂, f i) := by ring
    _ = ∑ i ∈ S₁, f i + ∑ i ∈ S₂, f i := by rw [hs1, hs2, hDouble, sub_zero]

private lemma cutParityZ2_symmDiff (n : ℕ) (S₁ S₂ : Finset (CutPlaqMidZ2 n)) (e : CutLinkMidZ2 n) :
    cutParityZ2 n (symmDiff S₁ S₂) e = cutParityZ2 n S₁ e + cutParityZ2 n S₂ e := by
  classical
  exact sum_symmDiff_z2 (fun p =>
    (if leftCutEdgeZ2 n p = e then 1 else 0) + (if rightCutEdgeZ2 n p = e then 1 else 0)) S₁ S₂

private lemma prod_z2Spin_symmDiff {ι : Type*} [DecidableEq ι] (f : ι → ZMod 2)
    (S₁ S₂ : Finset ι) :
    (∏ i ∈ S₂, z2Spin (f i)) * (∏ i ∈ S₁, z2Spin (f i)) =
      ∏ i ∈ symmDiff S₁ S₂, z2Spin (f i) := by
  rw [← z2Spin_sum, ← z2Spin_sum, ← z2Spin_sum, ← z2Spin_add, sum_symmDiff_z2, add_comm]

private lemma symmDiff_pairing_bound {ι : Type*} [DecidableEq ι]
    (Ccl : Finset (Finset ι)) (Sstar : Finset ι)
    (hClosed : ∀ S ∈ Ccl, symmDiff S Sstar ∈ Ccl) (hCard : Sstar.card ≤ 4)
    (a : Finset ι → ℝ) {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (1 / 2 : ℝ) * t ^ 4 * (1 - c ^ 2) ^ 2 * (∑ S ∈ Ccl, t ^ S.card * (a S) ^ 2) ≤
      2 * (∑ S ∈ Ccl, t ^ S.card * (a (symmDiff S Sstar) - c * a S) ^ 2) := by
  let w : Finset ι → ℝ := fun S => t ^ S.card
  have hWtShift : ∀ S : Finset ι, t ^ 4 * w S ≤ w (symmDiff S Sstar) := fun S => by
    dsimp only [w]; rw [← pow_add]
    have hCardLe : (symmDiff S Sstar).card ≤ 4 + S.card := by
      have h1 : symmDiff S Sstar ⊆ S ∪ Sstar := by
        rw [symmDiff_def]
        exact Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
          (Finset.sdiff_subset.trans Finset.subset_union_right)
      have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le S Sstar)
      omega
    exact pow_le_pow_of_le_one ht0 ht1 hCardLe
  have hPt : ∀ S ∈ Ccl,
      (1 / 2 : ℝ) * t ^ 4 * (1 - c ^ 2) ^ 2 * (w S * (a S) ^ 2) ≤
        w (symmDiff S Sstar) * (a S - c * a (symmDiff S Sstar)) ^ 2 +
        w S * (a (symmDiff S Sstar) - c * a S) ^ 2 := fun S _ => by
    have hB := two_var_sq_bound hc0 hc1 (x := a S) (y := a (symmDiff S Sstar))
    have hW1 : t ^ 4 * w S ≤ w (symmDiff S Sstar) := hWtShift S
    have hW2 : t ^ 4 * w S ≤ w S := by
      have h4 : t ^ 4 ≤ 1 := pow_le_one₀ ht0 ht1
      nlinarith [pow_nonneg ht0 S.card]
    have hMul := mul_le_mul_of_nonneg_left hB (mul_nonneg (pow_nonneg ht0 4) (pow_nonneg ht0 S.card))
    calc (1 / 2 : ℝ) * t ^ 4 * (1 - c ^ 2) ^ 2 * (w S * (a S) ^ 2)
        = (t ^ 4 * w S) * ((1 / 2 : ℝ) * (1 - c ^ 2) ^ 2 * (a S) ^ 2) := by ring
      _ ≤ (t ^ 4 * w S) * ((a S - c * a (symmDiff S Sstar)) ^ 2 +
            (a (symmDiff S Sstar) - c * a S) ^ 2) := hMul
      _ ≤ w (symmDiff S Sstar) * (a S - c * a (symmDiff S Sstar)) ^ 2 +
            w S * (a (symmDiff S Sstar) - c * a S) ^ 2 := by
            nlinarith [sq_nonneg (a S - c * a (symmDiff S Sstar)),
              sq_nonneg (a (symmDiff S Sstar) - c * a S)]
  have hReindex : (∑ S ∈ Ccl, w (symmDiff S Sstar) * (a S - c * a (symmDiff S Sstar)) ^ 2) =
      ∑ S ∈ Ccl, w S * (a (symmDiff S Sstar) - c * a S) ^ 2 := by
    refine Finset.sum_bij (fun S _ => symmDiff S Sstar) hClosed
      (fun S₁ _ S₂ _ h => by
        have := congrArg (fun X => symmDiff X Sstar) h
        rwa [symmDiff_symmDiff_cancel_right, symmDiff_symmDiff_cancel_right] at this)
      (fun S hS => ⟨symmDiff S Sstar, hClosed S hS, symmDiff_symmDiff_cancel_right Sstar S⟩)
      (fun S _ => by rw [symmDiff_symmDiff_cancel_right])
  have hSumIneq := Finset.sum_le_sum hPt
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hReindex, ← two_mul] at hSumIneq
  exact hSumIneq

private lemma exists_z2_cube_side_plaqs (n : ℕ) (hn : 2 ≤ n) :
    ∃ Sstar : Finset (CutPlaqMidZ2 n),
      Sstar.card ≤ 4 ∧ isCutClosedZ2 n Sstar ∧
      ∀ uPlus : PosLinkMidZ2 n → ZMod 2,
        spinProd (mergeLinkMidZ2 n 0 uPlus 0)
          (restrictChainZ2 (z2LinkMidLo n) (z2LinkMidL n) (z2PosToStrictPos refSpatialPlaqChainZ2).1.1) =
        ∏ p ∈ Sstar, z2Spin (uPlus (topCutEdgeZ2 n p)) := by
  let L := z2LinkMidL n
  let lo := z2LinkMidLo n
  let mkSite (a b : ℕ) (ha : a ≤ 2 * n) (hb : b ≤ 2 * n) : Site4D L := fun ρ =>
    if h0 : ρ = 0 then ⟨a, by subst h0; simp [L]; omega⟩
    else if h1 : ρ = 1 then ⟨b, by subst h1; simp [L]; omega⟩
    else if h2 : ρ = 2 then ⟨n, by subst h2; simp [L]; omega⟩
    else ⟨n, by
      have h3 : ρ = 3 := by fin_cases ρ <;> first | rfl | contradiction
      subst h3; simp [L]; omega⟩
  let v00 := mkSite n n (by omega) (by omega)
  let v10 := mkSite (n + 1) n (by omega) (by omega)
  let v01 := mkSite n (n + 1) (by omega) (by omega)
  let q₁ : CutPlaqMidZ2 n := ⟨⟨0, 3, ⟨v00, by decide, by simp [v00, mkSite, L, z2LinkMidL]; omega,
    by simp [v00, mkSite, L, z2LinkMidL]; omega⟩⟩, ⟨rfl, by simp [v00, mkSite]⟩⟩
  let q₂ : CutPlaqMidZ2 n := ⟨⟨1, 3, ⟨v10, by decide, by simp [v10, mkSite, L, z2LinkMidL]; omega,
    by simp [v10, mkSite, L, z2LinkMidL]; omega⟩⟩, ⟨rfl, by simp [v10, mkSite]⟩⟩
  let q₃ : CutPlaqMidZ2 n := ⟨⟨0, 3, ⟨v01, by decide, by simp [v01, mkSite, L, z2LinkMidL]; omega,
    by simp [v01, mkSite, L, z2LinkMidL]; omega⟩⟩, ⟨rfl, by simp [v01, mkSite]⟩⟩
  let q₄ : CutPlaqMidZ2 n := ⟨⟨1, 3, ⟨v00, by decide, by simp [v00, mkSite, L, z2LinkMidL]; omega,
    by simp [v00, mkSite, L, z2LinkMidL]; omega⟩⟩, ⟨rfl, by simp [v00, mkSite]⟩⟩
  have h12 : q₁ ≠ q₂ := fun h => by have := congrArg (fun q : CutPlaqMidZ2 n => q.1.1) h; simp [q₁, q₂] at this
  have h13 : q₁ ≠ q₃ := fun h => by
    have := congrArg (fun q : CutPlaqMidZ2 n => (q.1.2.2.1 1).1) h; simp [q₁, q₃, v00, v01, mkSite] at this
  have h14 : q₁ ≠ q₄ := fun h => by have := congrArg (fun q : CutPlaqMidZ2 n => q.1.1) h; simp [q₁, q₄] at this
  have h23 : q₂ ≠ q₃ := fun h => by have := congrArg (fun q : CutPlaqMidZ2 n => q.1.1) h; simp [q₂, q₃] at this
  have h24 : q₂ ≠ q₄ := fun h => by
    have := congrArg (fun q : CutPlaqMidZ2 n => (q.1.2.2.1 0).1) h; simp [q₂, q₄, v10, v00, mkSite] at this
  have h34 : q₃ ≠ q₄ := fun h => by have := congrArg (fun q : CutPlaqMidZ2 n => q.1.1) h; simp [q₃, q₄] at this
  let Sstar : Finset (CutPlaqMidZ2 n) := {q₁, q₂, q₃, q₄}
  have hSstarCard : Sstar.card ≤ 4 := by
    simp only [Sstar, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true, Finset.card_singleton]; omega
  have hL1L4 : leftCutEdgeZ2 n q₁ = leftCutEdgeZ2 n q₄ := rfl
  have hR1L2 : rightCutEdgeZ2 n q₁ = leftCutEdgeZ2 n q₂ := by
    apply Subtype.ext; refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ρ => ?_)))
    fin_cases ρ <;> apply Fin.ext <;> simp [rightCutEdgeZ2, leftCutEdgeZ2, q₁, q₂, v00, v10, mkSite, stepSite]
  have hR2R3 : rightCutEdgeZ2 n q₂ = rightCutEdgeZ2 n q₃ := by
    apply Subtype.ext; refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ρ => ?_)))
    fin_cases ρ <;> apply Fin.ext <;> simp [rightCutEdgeZ2, q₂, q₃, v10, v01, mkSite, stepSite]
  have hL3R4 : leftCutEdgeZ2 n q₃ = rightCutEdgeZ2 n q₄ := by
    apply Subtype.ext; refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ρ => ?_)))
    fin_cases ρ <;> apply Fin.ext <;> simp [leftCutEdgeZ2, rightCutEdgeZ2, q₃, q₄, v01, v00, mkSite, stepSite]
  have hSstarClosed : isCutClosedZ2 n Sstar := fun e => by
    unfold cutParityZ2 Sstar
    rw [Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_insert (by simp [h34]), Finset.sum_singleton, hL1L4, hR1L2, hR2R3, hL3R4]
    have h2 : (2 : ZMod 2) = 0 := rfl
    ring_nf; simp [h2]
  have hEmbTop : ∀ (p : CutPlaqMidZ2 n),
      shiftedEmbedLink4D lo (topCutEdgeZ2 n p).1 =
        (p.1.1, fun ρ => if ρ = 3 then 1 else -(n : ℤ) + (p.1.2.2.1 ρ).1) := fun p => by
    rcases p with ⟨⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩, h3, ht⟩
    dsimp only at h3 ht ⊢; subst h3
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ; simp only [shiftedEmbedLink4D_apply, topCutEdgeZ2, shiftSiteZ4, embedSite4D,
        lo, z2LinkMidLo, stepSite, Function.update_self, ↓reduceIte, ht]; omega
    · simp only [shiftedEmbedLink4D_apply, topCutEdgeZ2, shiftSiteZ4, embedSite4D,
        lo, z2LinkMidLo, stepSite, Function.update_of_ne hρ, hρ, ↓reduceIte]; ring
  have he1 : shiftedEmbedLink4D lo (topCutEdgeZ2 n q₁).1 = (0, fun ρ => if ρ = 3 then 1 else 0) := by
    rw [hEmbTop]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [q₁, v00, mkSite]
  have he2 : shiftedEmbedLink4D lo (topCutEdgeZ2 n q₂).1 = (1, fun ρ => if ρ = 0 then 1 else if ρ = 3 then 1 else 0) := by
    rw [hEmbTop]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [q₂, v10, mkSite]
  have he3 : shiftedEmbedLink4D lo (topCutEdgeZ2 n q₃).1 = (0, fun ρ => if ρ = 1 then 1 else if ρ = 3 then 1 else 0) := by
    rw [hEmbTop]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [q₃, v01, mkSite]
  have he4 : shiftedEmbedLink4D lo (topCutEdgeZ2 n q₄).1 = (1, fun ρ => if ρ = 3 then 1 else 0) := by
    rw [hEmbTop]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [q₄, v00, mkSite]
  have hTopLoop : ∀ uPlus : PosLinkMidZ2 n → ZMod 2,
      spinProd (mergeLinkMidZ2 n 0 uPlus 0)
        (restrictChainZ2 lo L (z2PosToStrictPos refSpatialPlaqChainZ2).1.1) =
      ∏ p ∈ Sstar, z2Spin (uPlus (topCutEdgeZ2 n p)) := fun uPlus => by
    have hTopImg : restrictChainZ2 lo L (z2PosToStrictPos refSpatialPlaqChainZ2).1.1 =
        {(topCutEdgeZ2 n q₁).1, (topCutEdgeZ2 n q₂).1, (topCutEdgeZ2 n q₃).1, (topCutEdgeZ2 n q₄).1} := by
      ext e; simp only [restrictChainZ2, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      change transChainZ2Raw (timeShiftVecZ4 1) (plaqChainZ2Raw refSpatialPlaqZ4) (shiftedEmbedLink4D lo e) = 1 ↔ _
      rw [transChainZ2Raw_apply, plaqChainZ2Raw_apply]
      have hIff1 : (if (transLinkZ4Equiv (timeShiftVecZ4 1)).symm (shiftedEmbedLink4D lo e) ∈
          plaqEdgesZ4 refSpatialPlaqZ4 then (1 : ZMod 2) else 0) = 1 ↔
          (transLinkZ4Equiv (timeShiftVecZ4 1)).symm (shiftedEmbedLink4D lo e) ∈
            plaqEdgesZ4 refSpatialPlaqZ4 := by split_ifs with h <;> simp [h]
      rw [hIff1]
      have hE : ∀ f : Link4D L,
          (transLinkZ4Equiv (timeShiftVecZ4 1)).symm (shiftedEmbedLink4D lo e) =
            (transLinkZ4Equiv (timeShiftVecZ4 1)).symm (shiftedEmbedLink4D lo f) ↔ e = f := fun f =>
        ⟨fun h => (shiftedEmbedLink4D lo).injective ((transLinkZ4Equiv (timeShiftVecZ4 1)).symm.injective h),
         fun h => by rw [h]⟩
      have hT1 : (transLinkZ4Equiv (timeShiftVecZ4 1)).symm (shiftedEmbedLink4D lo (topCutEdgeZ2 n q₁).1) = (0, 0) := by
        rw [he1]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [transLinkZ4Equiv, transSiteZ4, timeShiftVecZ4]
      have hT2 : (transLinkZ4Equiv (timeShiftVecZ4 1)).symm (shiftedEmbedLink4D lo (topCutEdgeZ2 n q₂).1) = (1, stepZ4 0 0) := by
        rw [he2]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [transLinkZ4Equiv, transSiteZ4, timeShiftVecZ4, stepZ4]
      have hT3 : (transLinkZ4Equiv (timeShiftVecZ4 1)).symm (shiftedEmbedLink4D lo (topCutEdgeZ2 n q₃).1) = (0, stepZ4 0 1) := by
        rw [he3]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [transLinkZ4Equiv, transSiteZ4, timeShiftVecZ4, stepZ4]
      have hT4 : (transLinkZ4Equiv (timeShiftVecZ4 1)).symm (shiftedEmbedLink4D lo (topCutEdgeZ2 n q₄).1) = (1, 0) := by
        rw [he4]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [transLinkZ4Equiv, transSiteZ4, timeShiftVecZ4]
      simp only [refSpatialPlaqZ4, plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton,
        ← hT1, ← hT2, ← hT3, ← hT4, hE]
    have ht12 : (topCutEdgeZ2 n q₁).1 ≠ (topCutEdgeZ2 n q₂).1 := fun h => by
      have := congrArg (fun e => (shiftedEmbedLink4D lo e).1) h; rw [he1, he2] at this; exact absurd this (by decide)
    have ht13 : (topCutEdgeZ2 n q₁).1 ≠ (topCutEdgeZ2 n q₃).1 := fun h => by
      have := congrArg (fun e => (shiftedEmbedLink4D lo e).2 1) h; rw [he1, he3] at this; exact absurd this (by decide)
    have ht14 : (topCutEdgeZ2 n q₁).1 ≠ (topCutEdgeZ2 n q₄).1 := fun h => by
      have := congrArg (fun e => (shiftedEmbedLink4D lo e).1) h; rw [he1, he4] at this; exact absurd this (by decide)
    have ht23 : (topCutEdgeZ2 n q₂).1 ≠ (topCutEdgeZ2 n q₃).1 := fun h => by
      have := congrArg (fun e => (shiftedEmbedLink4D lo e).1) h; rw [he2, he3] at this; exact absurd this (by decide)
    have ht24 : (topCutEdgeZ2 n q₂).1 ≠ (topCutEdgeZ2 n q₄).1 := fun h => by
      have := congrArg (fun e => (shiftedEmbedLink4D lo e).2 0) h; rw [he2, he4] at this; exact absurd this (by decide)
    have ht34 : (topCutEdgeZ2 n q₃).1 ≠ (topCutEdgeZ2 n q₄).1 := fun h => by
      have := congrArg (fun e => (shiftedEmbedLink4D lo e).1) h; rw [he3, he4] at this; exact absurd this (by decide)
    have hVal : ∀ q : CutPlaqMidZ2 n,
        mergeLinkMidZ2 n 0 uPlus 0 (topCutEdgeZ2 n q).1 = uPlus (topCutEdgeZ2 n q) := fun q => by
      have hp := (topCutEdgeZ2 n q).2
      have hc : ¬ isCutLinkMidZ2 n (topCutEdgeZ2 n q).1 := fun h => by
        unfold isPosLinkMidZ2 at hp; rw [h.2] at hp; omega
      simp only [mergeLinkMidZ2, dif_neg hc, dif_pos hp]
    unfold spinProd; rw [hTopImg]
    simp only [Sstar, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      ht12, ht13, ht14, ht23, ht24, ht34, h12, h13, h14, h23, h24, h34,
      or_self, not_false_eq_true, Finset.prod_singleton, hVal]
  exact ⟨Sstar, hSstarCard, hSstarClosed, hTopLoop⟩

/-- **Volume-Uniform Surviving-State Lower Bound for 4D Pure `ℤ₂` (`∀ β > 0`):**
For the centered `t = 0` spatial plaquette fluctuation `F₀ = W_{p₀} - ω_β(W_{p₀}) · 1`,
`(1 / 4) * (Real.tanh β) ^ 4 * (1 - (z2BulkWilson β refSpatialPlaqChainZ2.1) ^ 2) ^ 2 ≤`
`  (z2BulkState β (Θ_0(F₀) * τ_1(F₀))).re`
uniformly from every finite box `n ≥ 2` and hence in infinite volume. -/
theorem z2_linkMid_surviving_lower_bound {β : ℝ} (hβ : 0 < β) :
    let c : ℝ := z2BulkWilson β refSpatialPlaqChainZ2.1
    let F₀ : Z2PosTimeObs :=
      AddMonoidAlgebra.single refSpatialPlaqChainZ2 1 - (c : ℂ) • (1 : Z2PosTimeObs)
    (1 / 4 : ℝ) * (Real.tanh β) ^ 4 * (1 - c ^ 2) ^ 2 ≤
      (z2BulkState β (z2ObsSitePlaneReflect (z2PosToLocal F₀) *
        z2PosToLocal (z2PosTimeShift 1 F₀))).re := by
  intro c F₀
  have hcB := z2BulkWilson_bounds refSpatialPlaqChainZ2.1 hβ.le
  have hTanhPos : 0 < Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    have hExp : Real.exp (-β) < Real.exp β := Real.exp_lt_exp.mpr (by linarith)
    exact div_pos (by linarith) (Real.cosh_pos β)
  have hTanhLe : Real.tanh β ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos β)]
    linarith [Real.exp_pos (-β), Real.sinh_eq β, Real.cosh_eq β]
  have hIdObs : z2ObsSitePlaneReflect (z2PosToLocal F₀) * z2PosToLocal (z2PosTimeShift 1 F₀) =
      z2ObsLinkMidReflect (z2StrictPosToLocal (z2PosObsToStrictPos F₀)) *
        z2StrictPosToLocal (z2PosObsToStrictPos F₀) := by
    rw [← z2ObsLinkMidReflect_posTimeShift_one F₀, z2StrictPosToLocal_posToStrict F₀]
  rw [hIdObs]
  refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_z2BoxState_z2LinkMidBox hβ.le _)) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  let L := z2LinkMidL n
  let lo := z2LinkMidLo n
  obtain ⟨Sstar, hSstarCard, hSstarClosed, hTopLoop⟩ := exists_z2_cube_side_plaqs n hn
  let a : Finset (CutPlaqMidZ2 n) → ℝ := fun S =>
    ∑ uPlus : PosLinkMidZ2 n → ZMod 2,
      (∏ p ∈ S, z2Spin (uPlus (topCutEdgeZ2 n p))) * posWtZ2 n β uPlus
  let w : Finset (CutPlaqMidZ2 n) → ℝ := fun S => (Real.tanh β) ^ S.card
  let Ccl : Finset (Finset (CutPlaqMidZ2 n)) := Finset.univ.filter (isCutClosedZ2 n)
  let Fbox := evalZ2ObsBox lo L (z2StrictPosToLocal (z2PosObsToStrictPos F₀))
  have hFboxVal : ∀ uPlus : PosLinkMidZ2 n → ZMod 2,
      Fbox (mergeLinkMidZ2 n 0 uPlus 0) =
        (((∏ p ∈ Sstar, z2Spin (uPlus (topCutEdgeZ2 n p))) - c : ℝ) : ℂ) := fun uPlus => by
    have hMap : z2StrictPosToLocal (z2PosObsToStrictPos F₀) =
        AddMonoidAlgebra.single (z2PosToStrictPos refSpatialPlaqChainZ2).1 (1 : ℂ) +
        AddMonoidAlgebra.single (0 : ClosedChainZ2) (-c : ℂ) := by
      dsimp only [F₀]
      rw [sub_eq_add_neg, map_add, map_add, map_neg, map_neg, map_smul, map_smul, map_one, map_one]
      have h1 : z2StrictPosToLocal (z2PosObsToStrictPos (AddMonoidAlgebra.single refSpatialPlaqChainZ2 (1 : ℂ))) =
          AddMonoidAlgebra.single (z2PosToStrictPos refSpatialPlaqChainZ2).1 (1 : ℂ) := by
        simp [z2StrictPosToLocal, z2PosObsToStrictPos]
      have h2 : -((c : ℂ) • (1 : Z2LocalObs)) = AddMonoidAlgebra.single (0 : ClosedChainZ2) (-c : ℂ) := by
        change -((c : ℂ) • AddMonoidAlgebra.single (0 : ClosedChainZ2) (1 : ℂ)) = _
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, ← AddMonoidAlgebra.single_neg]
      rw [h1, h2]
    dsimp only [Fbox]; rw [hMap, evalZ2ObsBox_add, evalZ2ObsBox_single, evalZ2ObsBox_single,
      AddSubgroup.coe_zero, restrictChainZ2_zero,
      show spinProd (mergeLinkMidZ2 n 0 uPlus 0) ∅ = 1 by simp [spinProd],
      hTopLoop uPlus]
    simp [sub_eq_add_neg]
  have hAmpF : ∀ S : Finset (CutPlaqMidZ2 n),
      z2CutAmp n β Fbox S = ((a (symmDiff S Sstar) - c * a S : ℝ) : ℂ) := fun S => by
    unfold z2CutAmp; simp_rw [hFboxVal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    apply congrArg Complex.ofReal
    dsimp only [a]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun uPlus _ => ?_
    have hProdSD := prod_z2Spin_symmDiff (fun p : CutPlaqMidZ2 n => uPlus (topCutEdgeZ2 n p)) S Sstar
    calc ((∏ p ∈ Sstar, z2Spin (uPlus (topCutEdgeZ2 n p))) - c) *
          ((∏ p ∈ S, z2Spin (uPlus (topCutEdgeZ2 n p))) * posWtZ2 n β uPlus)
        = ((∏ p ∈ Sstar, z2Spin (uPlus (topCutEdgeZ2 n p))) *
            (∏ p ∈ S, z2Spin (uPlus (topCutEdgeZ2 n p)))) * posWtZ2 n β uPlus -
          c * ((∏ p ∈ S, z2Spin (uPlus (topCutEdgeZ2 n p))) * posWtZ2 n β uPlus) := by ring
      _ = (∏ p ∈ symmDiff S Sstar, z2Spin (uPlus (topCutEdgeZ2 n p))) * posWtZ2 n β uPlus -
          c * ((∏ p ∈ S, z2Spin (uPlus (topCutEdgeZ2 n p))) * posWtZ2 n β uPlus) := by rw [hProdSD]
  have hAmp1 : ∀ S : Finset (CutPlaqMidZ2 n), z2CutAmp n β (fun _ => (1 : ℂ)) S = (a S : ℂ) := fun S => by
    unfold z2CutAmp; simp [a, Complex.ofReal_sum]
  let Ppre : ℝ := (Real.cosh β) ^ Fintype.card (CutPlaqMidZ2 n) *
    (Fintype.card (CutLinkMidZ2 n → ZMod 2) : ℝ)
  have hPprePos : 0 < Ppre := mul_pos (pow_pos (Real.cosh_pos β) _)
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩))
  have hDenEq : partitionFn4D L β = Ppre * ∑ S ∈ Ccl, w S * (a S) ^ 2 := by
    have hExp1 := congrArg Complex.re (z2_box_linkMid_expansion n β (fun _ => (1 : ℂ)) (fun _ _ _ => rfl))
    simp only [map_one, one_mul, Complex.re_sum, Complex.ofReal_re, hAmp1, Complex.conj_ofReal,
      Complex.re_ofReal_mul] at hExp1
    have hL : partitionFn4D L β = ∑ U : Z2Config4D L, boltzmannWeight4D β U := rfl
    rw [hL, hExp1]; dsimp only [Ppre, Ccl, w]; apply congrArg (Ppre * ·)
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [show ((Real.tanh β) ^ S.card : ℂ) = (((Real.tanh β) ^ S.card : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have hNumEq : (∑ U : Z2Config4D L,
      evalZ2ObsBox lo L (z2ObsLinkMidReflect (z2StrictPosToLocal (z2PosObsToStrictPos F₀)) *
        z2StrictPosToLocal (z2PosObsToStrictPos F₀)) U * (boltzmannWeight4D β U : ℂ)).re =
      Ppre * ∑ S ∈ Ccl, w S * (a (symmDiff S Sstar) - c * a S) ^ 2 := by
    have hEqSum : (∑ U : Z2Config4D L,
        evalZ2ObsBox lo L (z2ObsLinkMidReflect (z2StrictPosToLocal (z2PosObsToStrictPos F₀)) *
          z2StrictPosToLocal (z2PosObsToStrictPos F₀)) U * (boltzmannWeight4D β U : ℂ)) =
        ∑ U : Z2Config4D L, starRingEnd ℂ (Fbox (reflectLinkMidConfigZ2 n U)) * Fbox U *
          (boltzmannWeight4D β U : ℂ) :=
      Finset.sum_congr rfl fun U _ => by rw [evalZ2ObsBox_mul, evalZ2ObsBox_linkMidReflect]
    rw [hEqSum, z2_box_linkMid_expansion n β Fbox (evalZ2ObsBox_strictPos_indep n _),
      Complex.re_ofReal_mul, Complex.re_sum]
    dsimp only [Ppre, Ccl, w]; apply congrArg (Ppre * ·)
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hAmpF S, Complex.conj_ofReal,
      show ((Real.tanh β) ^ S.card : ℂ) = (((Real.tanh β) ^ S.card : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have hClosedSD : ∀ S ∈ Ccl, symmDiff S Sstar ∈ Ccl := fun S hS => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ?_⟩
    rw [cutParityZ2_symmDiff, (Finset.mem_filter.mp hS).2 e, hSstarClosed e, add_zero]
  have hSumIneq := symmDiff_pairing_bound Ccl Sstar hClosedSD hSstarCard a hTanhPos.le hTanhLe hcB.1 hcB.2
  have hDenPos : 0 < ∑ S ∈ Ccl, w S * (a S) ^ 2 := by
    have hZ := partitionFn4D_pos L β; rw [hDenEq] at hZ; nlinarith
  dsimp only [Function.comp_apply, z2BoxState]
  rw [Complex.div_ofReal_re, hNumEq, hDenEq, mul_div_mul_left _ _ hPprePos.ne']
  rw [le_div_iff₀ hDenPos]; linarith

end
end SymmetryPhysics.LatticeGauge.LatticeTimeEvolution
