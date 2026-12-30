/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.U1LinkMidReflection
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.Z2SurvivingBound

/-!
# Volume-Uniform Surviving-State Lower Bound for 4D Compact `U(1)` Villain (`∀ β > 0`)

Proves the volume-uniform strictly positive lower bound on the one-step connected transfer
expectation of the centered `t = 0` spatial plaquette fluctuation
`F₀ = W_{p₀} - ω_β(W_{p₀}) · 1` (`⊥ Ω`):

`(1 / 8) * Real.exp (-2 / β) * (1 - (u1BulkWilson β refSpatialPlaqCurrentZ4.1) ^ 2) ^ 2 ≤`
`  (u1BulkState β (Θ_0(F₀) * τ_1(F₀))).re`

for EVERY `β > 0`, by pairing each cut-closed integer flux configuration `m` with `m ± m*`
(where `m*` is supported on the 4 crossing side plaquettes of the unit cube over `refSpatialPlaqZ4`
with `‖m*‖₂² = 4`), uniformly over all link-midpoint boxes `n ≥ 2` and passing to infinite volume.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

open scoped Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

section U1Surviving

private lemma u1CutAmp_one_neg_and_conj (n : ℕ) (β : ℝ) (m : CutPlaqU1 n → ℤ) :
    u1CutAmp n β (fun _ => 1) (-m) = u1CutAmp n β (fun _ => 1) m ∧
    starRingEnd ℂ (u1CutAmp n β (fun _ => 1) m) = u1CutAmp n β (fun _ => 1) m := by
  let negEquiv : (PosLinkU1 n → U1) ≃ᵐ (PosLinkU1 n → U1) :=
    MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.neg U1
  have hMPNeg : MeasurePreserving negEquiv (μU1Torus (PosLinkU1 n)) (μU1Torus (PosLinkU1 n)) := by
    unfold μU1Torus
    have : ∀ _ : PosLinkU1 n, SigmaFinite u1HaarMeasure := fun _ => inferInstance
    refine MeasureTheory.measurePreserving_pi (fun _ => u1HaarMeasure) (fun _ => u1HaarMeasure) fun _ => ?_
    exact measurePreserving_neg_u1
  have hNegApply : ∀ (uPlus : PosLinkU1 n → U1), negEquiv uPlus = -uPlus := fun uPlus => by
    funext e; rfl
  have hEven : u1CutAmp n β (fun _ => 1) (-m) = u1CutAmp n β (fun _ => 1) m := by
    unfold u1CutAmp
    rw [← hMPNeg.integral_comp' (g := fun uPlus =>
      (1 : ℂ) * (posVillainWtU1 n β uPlus : ℂ) *
        ∏ p : CutPlaqU1 n, u1Char (-m p) (uPlus (topCutEdgeU1 n p)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun uPlus => ?_)
    dsimp only; rw [hNegApply, posVillainWtU1_neg]; congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [Pi.neg_apply, neg_neg]
    induction uPlus (topCutEdgeU1 n p) using QuotientAddGroup.induction_on with | H x =>
    rw [← QuotientAddGroup.mk_neg, u1Char_coe, u1Char_coe]; congr 1; push_cast; ring
  have hReal : starRingEnd ℂ (u1CutAmp n β (fun _ => 1) m) = u1CutAmp n β (fun _ => 1) m := by
    conv_rhs => rw [← hEven]
    unfold u1CutAmp; rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun uPlus => ?_)
    simp only [map_mul, map_one, Complex.conj_ofReal, map_prod, Pi.neg_apply, neg_neg]
    congr 1; refine Finset.prod_congr rfl fun p _ => ?_
    induction uPlus (topCutEdgeU1 n p) using QuotientAddGroup.induction_on with | H x =>
    rw [u1Char_coe, u1Char_coe, ← Complex.exp_conj]; congr 1
    have hInt : starRingEnd ℂ (m p : ℂ) = (m p : ℂ) := by simp
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg, map_neg, hInt]; ring
  exact ⟨hEven, hReal⟩

private lemma u1CutWeight_shift_bound {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (m mStar : CutPlaqU1 n → ℤ)
    (hNorm4 : ∑ p : CutPlaqU1 n, (mStar p : ℝ) ^ 2 = 4) :
    Real.exp (-2 / β) * u1CutWeight n β m ≤ u1CutWeight n β (m + mStar) ∨
    Real.exp (-2 / β) * u1CutWeight n β m ≤ u1CutWeight n β (m - mStar) := by
  have hPlus : ∑ p : CutPlaqU1 n, ((m + mStar) p : ℝ) ^ 2 =
      (∑ p : CutPlaqU1 n, (m p : ℝ) ^ 2) + 4 + 2 * ∑ p : CutPlaqU1 n, (m p : ℝ) * (mStar p : ℝ) := by
    rw [← hNorm4, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by simp only [Pi.add_apply, Int.cast_add]; ring
  have hMinus : ∑ p : CutPlaqU1 n, ((m - mStar) p : ℝ) ^ 2 =
      (∑ p : CutPlaqU1 n, (m p : ℝ) ^ 2) + 4 - 2 * ∑ p : CutPlaqU1 n, (m p : ℝ) * (mStar p : ℝ) := by
    rw [← hNorm4, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by simp only [Pi.sub_apply, Int.cast_sub]; ring
  have hExpEq : Real.exp (-2 / β) * u1CutWeight n β m =
      Real.exp (-(((∑ p : CutPlaqU1 n, (m p : ℝ) ^ 2) + 4) / (2 * β))) := by
    unfold u1CutWeight; rw [← Real.exp_add]; congr 1; field_simp [hβ.ne']; ring
  rw [hExpEq]
  by_cases hDot : ∑ p : CutPlaqU1 n, (m p : ℝ) * (mStar p : ℝ) ≤ 0
  · left; unfold u1CutWeight; apply Real.exp_le_exp.mpr
    rw [hPlus]
    have hNum : (∑ p : CutPlaqU1 n, (m p : ℝ) ^ 2) + 4 +
        2 * ∑ p : CutPlaqU1 n, (m p : ℝ) * (mStar p : ℝ) ≤ (∑ p : CutPlaqU1 n, (m p : ℝ) ^ 2) + 4 := by
      linarith
    have hDiv := div_le_div_of_nonneg_right hNum (by linarith : (0 : ℝ) ≤ 2 * β)
    linarith
  · right; unfold u1CutWeight; apply Real.exp_le_exp.mpr
    rw [hMinus]
    have hNum : (∑ p : CutPlaqU1 n, (m p : ℝ) ^ 2) + 4 -
        2 * ∑ p : CutPlaqU1 n, (m p : ℝ) * (mStar p : ℝ) ≤ (∑ p : CutPlaqU1 n, (m p : ℝ) ^ 2) + 4 := by
      linarith
    have hDiv := div_le_div_of_nonneg_right hNum (by linarith : (0 : ℝ) ≤ 2 * β)
    linarith

private lemma dir1Equiv_symm_eq_of_mem {d : Dir 1} {μ : Fin 4} (h : μ ∈ d.1) :
    dir1Equiv.symm d = μ := by
  have hSet : ({dir1Equiv.symm d} : Finset (Fin 4)) = d.1 :=
    congrArg Subtype.val (dir1Equiv.apply_symm_apply d)
  rw [← hSet] at h; exact (Finset.mem_singleton.mp h).symm

private lemma boxStep_val_eq {L : Fin 4 → ℕ} (v : BoxVertex L) (μ : Fin 4)
    (h : (v μ).val + 1 < L μ) (ρ : Fin 4) :
    (boxStep v μ h ρ).val = (v ρ).val + if ρ = μ then 1 else 0 := by
  by_cases hρ : ρ = μ
  · subst hρ; simp [boxStep]
  · simp [boxStep, hρ]

private lemma exists_u1_cube_side_flux (n : ℕ) (hn : 2 ≤ n) :
    ∃ mStar : CutPlaqU1 n → ℤ,
      isU1CutClosed n mStar ∧
      (∑ p : CutPlaqU1 n, (mStar p : ℝ) ^ 2 = 4) ∧
      ∀ uPlus : PosLinkU1 n → U1,
        boxWilsonLoop (u1LinkMidL n) 1
          (restrictCurrentToBox (u1LinkMidLo n) (u1LinkMidL n) (u1PosToStrictPos refSpatialPlaqCurrentZ4).1.1)
          (mergeU1LinkMidConfig n 0 uPlus 0) =
        ∏ p : CutPlaqU1 n, u1Char (-mStar p) (uPlus (topCutEdgeU1 n p)) := by
  let L := u1LinkMidL n
  let lo := u1LinkMidLo n
  let mkV (a b : ℕ) (ha : a < 2 * n + 3) (hb : b < 2 * n + 3) : BoxVertex L := fun ρ =>
    if h0 : ρ = 0 then ⟨a, by subst h0; simp [L]; omega⟩
    else if h1 : ρ = 1 then ⟨b, by subst h1; simp [L]; omega⟩
    else if h2 : ρ = 2 then ⟨n + 1, by subst h2; simp [L]; omega⟩
    else ⟨n, by
      have h3 : ρ = 3 := by fin_cases ρ <;> first | rfl | contradiction
      subst h3; simp [L]; omega⟩
  let v00 := mkV (n + 1) (n + 1) (by omega) (by omega)
  let v10 := mkV (n + 2) (n + 1) (by omega) (by omega)
  let v01 := mkV (n + 1) (n + 2) (by omega) (by omega)
  let dir03 : Dir 2 := ⟨{0, 3}, by decide⟩
  let dir13 : Dir 2 := ⟨{1, 3}, by decide⟩
  let q₁ : CutPlaqU1 n := ⟨⟨(dir03, v00), fun μ hμ => by
    simp only [dir03, Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl <;> simp [v00, mkV, L, u1LinkMidL] <;> omega⟩,
    ⟨by simp [dir03], by simp [v00, mkV]⟩⟩
  let q₂ : CutPlaqU1 n := ⟨⟨(dir13, v10), fun μ hμ => by
    simp only [dir13, Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl <;> simp [v10, mkV, L, u1LinkMidL] <;> omega⟩,
    ⟨by simp [dir13], by simp [v10, mkV]⟩⟩
  let q₃ : CutPlaqU1 n := ⟨⟨(dir03, v01), fun μ hμ => by
    simp only [dir03, Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl <;> simp [v01, mkV, L, u1LinkMidL] <;> omega⟩,
    ⟨by simp [dir03], by simp [v01, mkV]⟩⟩
  let q₄ : CutPlaqU1 n := ⟨⟨(dir13, v00), fun μ hμ => by
    simp only [dir13, Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl <;> simp [v00, mkV, L, u1LinkMidL] <;> omega⟩,
    ⟨by simp [dir13], by simp [v00, mkV]⟩⟩
  have hDirQ1 : cutPlaqSpatialDir n q₁ = 0 := by
    have hMem := cutPlaqSpatialDir_mem n q₁; have hNe := cutPlaqSpatialDir_ne_three n q₁
    simp only [q₁, dir03, Finset.mem_insert, Finset.mem_singleton] at hMem
    exact hMem.resolve_right hNe
  have hDirQ2 : cutPlaqSpatialDir n q₂ = 1 := by
    have hMem := cutPlaqSpatialDir_mem n q₂; have hNe := cutPlaqSpatialDir_ne_three n q₂
    simp only [q₂, dir13, Finset.mem_insert, Finset.mem_singleton] at hMem
    exact hMem.resolve_right hNe
  have hDirQ3 : cutPlaqSpatialDir n q₃ = 0 := by
    have hMem := cutPlaqSpatialDir_mem n q₃; have hNe := cutPlaqSpatialDir_ne_three n q₃
    simp only [q₃, dir03, Finset.mem_insert, Finset.mem_singleton] at hMem
    exact hMem.resolve_right hNe
  have hDirQ4 : cutPlaqSpatialDir n q₄ = 1 := by
    have hMem := cutPlaqSpatialDir_mem n q₄; have hNe := cutPlaqSpatialDir_ne_three n q₄
    simp only [q₄, dir13, Finset.mem_insert, Finset.mem_singleton] at hMem
    exact hMem.resolve_right hNe
  have h12 : q₁ ≠ q₂ := fun h => by have := congrArg (cutPlaqSpatialDir n) h; rw [hDirQ1, hDirQ2] at this; exact absurd this (by decide)
  have h13 : q₁ ≠ q₃ := fun h => by have := congrArg (fun q : CutPlaqU1 n => (q.1.1.2 1).val) h; simp [q₁, q₃, v00, v01, mkV] at this
  have h14 : q₁ ≠ q₄ := fun h => by have := congrArg (cutPlaqSpatialDir n) h; rw [hDirQ1, hDirQ4] at this; exact absurd this (by decide)
  have h23 : q₂ ≠ q₃ := fun h => by have := congrArg (cutPlaqSpatialDir n) h; rw [hDirQ2, hDirQ3] at this; exact absurd this (by decide)
  have h24 : q₂ ≠ q₄ := fun h => by have := congrArg (fun q : CutPlaqU1 n => (q.1.1.2 0).val) h; simp [q₂, q₄, v10, v00, mkV] at this
  have h34 : q₃ ≠ q₄ := fun h => by have := congrArg (cutPlaqSpatialDir n) h; rw [hDirQ3, hDirQ4] at this; exact absurd this (by decide)
  have hL1L4 : leftCutEdgeU1 n q₁ = leftCutEdgeU1 n q₄ := by
    apply Subtype.ext; refine boxCell_ext ?_ fun ρ => ?_
    · change q₁.1.1.1.1.erase (cutPlaqSpatialDir n q₁) = q₄.1.1.1.1.erase (cutPlaqSpatialDir n q₄)
      rw [hDirQ1, hDirQ4]; dsimp only [q₁, q₄, dir03, dir13]; decide
    · rfl
  have hR1L2 : rightCutEdgeU1 n q₁ = leftCutEdgeU1 n q₂ := by
    apply Subtype.ext; refine boxCell_ext ?_ fun ρ => ?_
    · change q₁.1.1.1.1.erase (cutPlaqSpatialDir n q₁) = q₂.1.1.1.1.erase (cutPlaqSpatialDir n q₂)
      rw [hDirQ1, hDirQ2]; dsimp only [q₁, q₂, dir03, dir13]; decide
    · change (boxStep v00 (cutPlaqSpatialDir n q₁) _ ρ).val = (v10 ρ).val
      rw [boxStep_val_eq, hDirQ1]; fin_cases ρ <;> simp [v00, v10, mkV]
  have hR2R3 : rightCutEdgeU1 n q₂ = rightCutEdgeU1 n q₃ := by
    apply Subtype.ext; refine boxCell_ext ?_ fun ρ => ?_
    · change q₂.1.1.1.1.erase (cutPlaqSpatialDir n q₂) = q₃.1.1.1.1.erase (cutPlaqSpatialDir n q₃)
      rw [hDirQ2, hDirQ3]; dsimp only [q₂, q₃, dir03, dir13]; decide
    · change (boxStep v10 (cutPlaqSpatialDir n q₂) _ ρ).val = (boxStep v01 (cutPlaqSpatialDir n q₃) _ ρ).val
      rw [boxStep_val_eq, boxStep_val_eq, hDirQ2, hDirQ3]; fin_cases ρ <;> simp [v10, v01, mkV]
  have hL3R4 : leftCutEdgeU1 n q₃ = rightCutEdgeU1 n q₄ := by
    apply Subtype.ext; refine boxCell_ext ?_ fun ρ => ?_
    · change q₃.1.1.1.1.erase (cutPlaqSpatialDir n q₃) = q₄.1.1.1.1.erase (cutPlaqSpatialDir n q₄)
      rw [hDirQ3, hDirQ4]; dsimp only [q₃, q₄, dir03, dir13]; decide
    · change (v01 ρ).val = (boxStep v00 (cutPlaqSpatialDir n q₄) _ ρ).val
      rw [boxStep_val_eq, hDirQ4]; fin_cases ρ <;> simp [v01, v00, mkV]
  let mStar : CutPlaqU1 n → ℤ := fun p =>
    if p = q₁ then -1 else if p = q₂ then -1 else if p = q₃ then 1 else if p = q₄ then 1 else 0
  have hmStarQ1 : mStar q₁ = -1 := by simp [mStar]
  have hmStarQ2 : mStar q₂ = -1 := by simp [mStar, h12.symm]
  have hmStarQ3 : mStar q₃ = 1 := by simp [mStar, h13.symm, h23.symm]
  have hmStarQ4 : mStar q₄ = 1 := by simp [mStar, h14.symm, h24.symm, h34.symm]
  let S4 : Finset (CutPlaqU1 n) := {q₁, q₂, q₃, q₄}
  have hmStarOut : ∀ p : CutPlaqU1 n, p ∉ S4 → mStar p = 0 := fun p hp => by
    simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [mStar, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  have hmStarClosed : isU1CutClosed n mStar := fun e => by
    unfold u1CutDiv
    rw [← Finset.sum_subset (Finset.subset_univ S4) (fun p _ hp => by simp [hmStarOut p hp])]
    dsimp only [S4]
    rw [Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_insert (by simp [h34]), Finset.sum_singleton,
      hmStarQ1, hmStarQ2, hmStarQ3, hmStarQ4, hL1L4, hR1L2, hR2R3, hL3R4]
    by_cases h1 : leftCutEdgeU1 n q₄ = e <;> by_cases h2 : rightCutEdgeU1 n q₃ = e <;>
      by_cases h3 : leftCutEdgeU1 n q₂ = e <;> by_cases h4 : rightCutEdgeU1 n q₄ = e <;>
      simp [h1, h2, h3, h4]
  have hmStarNorm : ∑ p : CutPlaqU1 n, (mStar p : ℝ) ^ 2 = 4 := by
    rw [← Finset.sum_subset (Finset.subset_univ S4) (fun p _ hp => by simp [hmStarOut p hp])]
    dsimp only [S4]
    rw [Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_insert (by simp [h34]), Finset.sum_singleton,
      hmStarQ1, hmStarQ2, hmStarQ3, hmStarQ4]
    norm_num
  have hEmbTop : ∀ (p : CutPlaqU1 n),
      embedBoxCell1 lo (topCutEdgeU1 n p).1 =
        (cutPlaqSpatialDir n p, fun ρ => if ρ = 3 then 1 else -(n + 1 : ℤ) + (p.1.1.2 ρ).val) := fun p => by
    have hDirMem : cutPlaqSpatialDir n p ∈ (topCutEdgeU1 n p).1.1.1.1 := by
      change cutPlaqSpatialDir n p ∈ p.1.1.1.1.erase 3
      exact Finset.mem_erase.mpr ⟨cutPlaqSpatialDir_ne_three n p, cutPlaqSpatialDir_mem n p⟩
    refine Prod.ext (dir1Equiv_symm_eq_of_mem hDirMem) (funext fun ρ => ?_)
    dsimp only [embedBoxCell1, topCutEdgeU1, boxFacePlus, lo]
    by_cases hρ : ρ = 3
    · subst hρ; rw [boxStep_self, u1LinkMidLo_three, p.2.2]; simp
    · rw [boxStep_ne _ _ hρ]; simp [u1LinkMidLo, hρ]
  have he1 : embedBoxCell1 lo (topCutEdgeU1 n q₁).1 = (0, fun ρ => if ρ = 3 then 1 else 0) := by
    rw [hEmbTop, hDirQ1]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [q₁, v00, mkV]
  have he2 : embedBoxCell1 lo (topCutEdgeU1 n q₂).1 = (1, fun ρ => if ρ = 0 then 1 else if ρ = 3 then 1 else 0) := by
    rw [hEmbTop, hDirQ2]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [q₂, v10, mkV]
  have he3 : embedBoxCell1 lo (topCutEdgeU1 n q₃).1 = (0, fun ρ => if ρ = 1 then 1 else if ρ = 3 then 1 else 0) := by
    rw [hEmbTop, hDirQ3]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [q₃, v01, mkV]
  have he4 : embedBoxCell1 lo (topCutEdgeU1 n q₄).1 = (1, fun ρ => if ρ = 3 then 1 else 0) := by
    rw [hEmbTop, hDirQ4]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [q₄, v00, mkV]
  have ht12 : (topCutEdgeU1 n q₁).1 ≠ (topCutEdgeU1 n q₂).1 := fun h => by
    have := congrArg (fun e => (embedBoxCell1 lo e).1) h; rw [he1, he2] at this; exact absurd this (by decide)
  have ht13 : (topCutEdgeU1 n q₁).1 ≠ (topCutEdgeU1 n q₃).1 := fun h => by
    have := congrArg (fun e => (embedBoxCell1 lo e).2 1) h; rw [he1, he3] at this; exact absurd this (by decide)
  have ht14 : (topCutEdgeU1 n q₁).1 ≠ (topCutEdgeU1 n q₄).1 := fun h => by
    have := congrArg (fun e => (embedBoxCell1 lo e).1) h; rw [he1, he4] at this; exact absurd this (by decide)
  have ht23 : (topCutEdgeU1 n q₂).1 ≠ (topCutEdgeU1 n q₃).1 := fun h => by
    have := congrArg (fun e => (embedBoxCell1 lo e).1) h; rw [he2, he3] at this; exact absurd this (by decide)
  have ht24 : (topCutEdgeU1 n q₂).1 ≠ (topCutEdgeU1 n q₄).1 := fun h => by
    have := congrArg (fun e => (embedBoxCell1 lo e).2 0) h; rw [he2, he4] at this; exact absurd this (by decide)
  have ht34 : (topCutEdgeU1 n q₃).1 ≠ (topCutEdgeU1 n q₄).1 := fun h => by
    have := congrArg (fun e => (embedBoxCell1 lo e).1) h; rw [he3, he4] at this; exact absurd this (by decide)
  have hTopLoop : ∀ uPlus : PosLinkU1 n → U1,
      boxWilsonLoop L 1 (restrictCurrentToBox lo L (u1PosToStrictPos refSpatialPlaqCurrentZ4).1.1)
        (mergeU1LinkMidConfig n 0 uPlus 0) =
      ∏ p : CutPlaqU1 n, u1Char (-mStar p) (uPlus (topCutEdgeU1 n p)) := fun uPlus => by
    let E4 : Finset (BoxCell L 1) :=
      {(topCutEdgeU1 n q₁).1, (topCutEdgeU1 n q₂).1, (topCutEdgeU1 n q₃).1, (topCutEdgeU1 n q₄).1}
    have hVal : ∀ e : BoxCell L 1,
        restrictCurrentToBox lo L (u1PosToStrictPos refSpatialPlaqCurrentZ4).1.1 e =
        if e = (topCutEdgeU1 n q₁).1 then 1
        else if e = (topCutEdgeU1 n q₂).1 then 1
        else if e = (topCutEdgeU1 n q₃).1 then -1
        else if e = (topCutEdgeU1 n q₄).1 then -1
        else 0 := fun e => by
      change transCurrentRaw (timeShiftVecZ4 1) (plaqCurrentRaw refSpatialPlaqZ4) (embedBoxCell1 lo e) = _
      rw [transCurrentRaw_apply]
      have hInj := embedBoxCell1_injective lo (L := L)
      have hSh : ∀ (k : LinkZ4),
          (transLinkZ4Equiv (timeShiftVecZ4 1)).symm (embedBoxCell1 lo e) = k ↔
          embedBoxCell1 lo e = transLinkZ4Equiv (timeShiftVecZ4 1) k := fun k =>
        (transLinkZ4Equiv (timeShiftVecZ4 1)).symm_apply_eq
      have hT1 : transLinkZ4Equiv (timeShiftVecZ4 1) ((0 : Fin 4), (0 : SiteZ4)) = embedBoxCell1 lo (topCutEdgeU1 n q₁).1 := by
        rw [he1]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [transLinkZ4Equiv, transSiteZ4, timeShiftVecZ4]
      have hT2 : transLinkZ4Equiv (timeShiftVecZ4 1) ((1 : Fin 4), stepZ4 (0 : SiteZ4) 0) = embedBoxCell1 lo (topCutEdgeU1 n q₂).1 := by
        rw [he2]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [transLinkZ4Equiv, transSiteZ4, timeShiftVecZ4, stepZ4]
      have hT3 : transLinkZ4Equiv (timeShiftVecZ4 1) ((0 : Fin 4), stepZ4 (0 : SiteZ4) 1) = embedBoxCell1 lo (topCutEdgeU1 n q₃).1 := by
        rw [he3]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [transLinkZ4Equiv, transSiteZ4, timeShiftVecZ4, stepZ4]
      have hT4 : transLinkZ4Equiv (timeShiftVecZ4 1) ((1 : Fin 4), (0 : SiteZ4)) = embedBoxCell1 lo (topCutEdgeU1 n q₄).1 := by
        rw [he4]; refine Prod.ext rfl (funext fun ρ => ?_); fin_cases ρ <;> simp [transLinkZ4Equiv, transSiteZ4, timeShiftVecZ4]
      unfold plaqCurrentRaw refSpatialPlaqZ4
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, eq_comm (b := (transLinkZ4Equiv _).symm _),
        hSh, hT1, hT2, hT3, hT4, hInj.eq_iff]
      by_cases h1 : e = (topCutEdgeU1 n q₁).1
      · subst h1; simp [ht12, ht13, ht14]
      · by_cases h2 : e = (topCutEdgeU1 n q₂).1
        · subst h2; simp [ht12.symm, ht23, ht24]
        · by_cases h3 : e = (topCutEdgeU1 n q₃).1
          · subst h3; simp [ht13.symm, ht23.symm, ht34]
          · by_cases h4 : e = (topCutEdgeU1 n q₄).1
            · subst h4; simp [ht14.symm, ht24.symm, ht34.symm]
            · simp [h1, h2, h3, h4]
    have hMergeTop : ∀ p : CutPlaqU1 n, mergeU1LinkMidConfig n 0 uPlus 0 (topCutEdgeU1 n p).1 = uPlus (topCutEdgeU1 n p) := fun p => by
      have hp := (topCutEdgeU1 n p).2
      have hc : ¬ isCutU1MidCell n (topCutEdgeU1 n p).1 := fun h => by unfold isPosU1MidCell at hp; rw [h.2] at hp; omega
      simp only [mergeU1LinkMidConfig, dif_neg hc, dif_pos hp]
    unfold boxWilsonLoop
    rw [← Finset.prod_subset (Finset.subset_univ E4) (fun e _ he => by
      simp only [E4, Finset.mem_insert, Finset.mem_singleton, not_or] at he
      rw [hVal e, if_neg he.1, if_neg he.2.1, if_neg he.2.2.1, if_neg he.2.2.2, mul_zero, u1Char_zero_charge])]
    rw [← Finset.prod_subset (Finset.subset_univ S4) (fun p _ hp => by rw [hmStarOut p hp, neg_zero, u1Char_zero_charge])]
    dsimp only [E4, S4]
    rw [Finset.prod_insert (by simp [ht12, ht13, ht14]), Finset.prod_insert (by simp [ht23, ht24]),
      Finset.prod_insert (by simp [ht34]), Finset.prod_singleton,
      Finset.prod_insert (by simp [h12, h13, h14]), Finset.prod_insert (by simp [h23, h24]),
      Finset.prod_insert (by simp [h34]), Finset.prod_singleton]
    simp only [hVal, hMergeTop, ht12.symm, ht13.symm, ht14.symm, ht23.symm, ht24.symm, ht34.symm,
      hmStarQ1, hmStarQ2, hmStarQ3, hmStarQ4, ↓reduceIte, mul_one, mul_neg, neg_neg]
  exact ⟨mStar, hmStarClosed, hmStarNorm, hTopLoop⟩

/-- **Volume-Uniform Surviving-State Lower Bound for 4D Compact `U(1)` Villain (`∀ β > 0`):**
For the centered `t = 0` spatial plaquette fluctuation `F₀ = W_{p₀} - ω_β(W_{p₀}) · 1`,
`(1 / 8) * Real.exp (-2 / β) * (1 - (u1BulkWilson β refSpatialPlaqCurrentZ4.1) ^ 2) ^ 2 ≤`
`  (u1BulkState β (Θ_0(F₀) * τ_1(F₀))).re`
uniformly from every finite link-midpoint box `n ≥ 2` and hence in infinite volume. -/
theorem u1_linkMid_surviving_lower_bound {β : ℝ} (hβ : 0 < β) :
    let c : ℝ := u1BulkWilson β refSpatialPlaqCurrentZ4.1
    let F₀ : U1PosTimeObs :=
      AddMonoidAlgebra.single refSpatialPlaqCurrentZ4 1 - (c : ℂ) • (1 : U1PosTimeObs)
    (1 / 8 : ℝ) * Real.exp (-2 / β) * (1 - c ^ 2) ^ 2 ≤
      (u1BulkState β (u1ObsSitePlaneReflect (u1PosToLocal F₀) *
        u1PosToLocal (u1PosTimeShift 1 F₀))).re := by
  intro c F₀
  have hcB := u1BulkWilson_bounds refSpatialPlaqCurrentZ4.1 hβ
  have hExpLe1 : Real.exp (-2 / β) ≤ 1 := Real.exp_le_one_iff.mpr (by
    rw [neg_div]; have : 0 < 2 / β := div_pos (by norm_num) hβ; linarith)
  have hIdObs : u1ObsSitePlaneReflect (u1PosToLocal F₀) * u1PosToLocal (u1PosTimeShift 1 F₀) =
      u1ObsLinkMidReflect (u1StrictPosToLocal (u1PosObsToStrictPos F₀)) *
        u1StrictPosToLocal (u1PosObsToStrictPos F₀) := by
    rw [← u1ObsLinkMidReflect_posTimeShift_one F₀, u1StrictPosToLocal_posToStrict F₀]
  rw [hIdObs]
  refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_u1BoxState_u1LinkMidBox hβ _)) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  let L := u1LinkMidL n
  let lo := u1LinkMidLo n
  obtain ⟨mStar, hmStarClosed, hmStarNorm, hTopLoop⟩ := exists_u1_cube_side_flux n hn
  let F_n : BoxConfig4D L → ℂ := evalU1ObsBox lo L (u1StrictPosToLocal (u1PosObsToStrictPos F₀))
  have hFnVal : ∀ uPlus : PosLinkU1 n → U1,
      F_n (mergeU1LinkMidConfig n 0 uPlus 0) =
        (∏ p : CutPlaqU1 n, u1Char (-mStar p) (uPlus (topCutEdgeU1 n p))) - (c : ℂ) := fun uPlus => by
    have hMap : u1StrictPosToLocal (u1PosObsToStrictPos F₀) =
        AddMonoidAlgebra.single (u1PosToStrictPos refSpatialPlaqCurrentZ4).1 (1 : ℂ) +
        AddMonoidAlgebra.single (0 : ClosedCurrentZ4) (-c : ℂ) := by
      dsimp only [F₀]
      rw [sub_eq_add_neg, map_add, map_add, map_neg, map_neg, map_smul, map_smul, map_one, map_one]
      have h1 : u1StrictPosToLocal (u1PosObsToStrictPos (AddMonoidAlgebra.single refSpatialPlaqCurrentZ4 (1 : ℂ))) =
          AddMonoidAlgebra.single (u1PosToStrictPos refSpatialPlaqCurrentZ4).1 (1 : ℂ) := by
        simp [u1StrictPosToLocal, u1PosObsToStrictPos]
      have h2 : -((c : ℂ) • (1 : U1LocalObs)) = AddMonoidAlgebra.single (0 : ClosedCurrentZ4) (-c : ℂ) := by
        change -((c : ℂ) • AddMonoidAlgebra.single (0 : ClosedCurrentZ4) (1 : ℂ)) = _
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, ← AddMonoidAlgebra.single_neg]
      rw [h1, h2]
    have hZeroLoop : boxWilsonLoop L 1 (restrictCurrentToBox lo L (0 : ClosedCurrentZ4).1)
        (mergeU1LinkMidConfig n 0 uPlus 0) = 1 := by
      unfold boxWilsonLoop restrictCurrentToBox
      exact Finset.prod_eq_one fun e _ => by simp
    dsimp only [F_n]
    rw [hMap, evalU1ObsBox_add, evalU1ObsBox_single, evalU1ObsBox_single, hZeroLoop,
      one_mul, mul_one, hTopLoop uPlus, sub_eq_add_neg]
  have hAmpShift : ∀ m : CutPlaqU1 n → ℤ,
      u1CutAmp n β F_n m =
        u1CutAmp n β (fun _ => 1) (m + mStar) - (c : ℂ) * u1CutAmp n β (fun _ => 1) m := fun m => by
    unfold u1CutAmp
    have hIntA : Integrable (fun uPlus : PosLinkU1 n → U1 =>
        (1 : ℂ) * (posVillainWtU1 n β uPlus : ℂ) *
          ∏ p : CutPlaqU1 n, u1Char (-(m + mStar) p) (uPlus (topCutEdgeU1 n p))) (μU1Torus (PosLinkU1 n)) :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_posVillainWtU1 n hβ))).mul
        (continuous_finsetProd _ fun p _ => (continuous_u1Char (-(m + mStar) p)).comp
          (continuous_apply (topCutEdgeU1 n p)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hIntB : Integrable (fun uPlus : PosLinkU1 n → U1 =>
        (c : ℂ) * ((1 : ℂ) * (posVillainWtU1 n β uPlus : ℂ) *
          ∏ p : CutPlaqU1 n, u1Char (-m p) (uPlus (topCutEdgeU1 n p)))) (μU1Torus (PosLinkU1 n)) :=
      (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_posVillainWtU1 n hβ))).mul
        (continuous_finsetProd _ fun p _ => (continuous_u1Char (-m p)).comp
          (continuous_apply (topCutEdgeU1 n p))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_const_mul, ← integral_sub hIntA hIntB]
    refine integral_congr_ae (Filter.Eventually.of_forall fun uPlus => ?_)
    dsimp only; rw [hFnVal uPlus]
    have hProd : (∏ p : CutPlaqU1 n, u1Char (-mStar p) (uPlus (topCutEdgeU1 n p))) *
        (∏ p : CutPlaqU1 n, u1Char (-m p) (uPlus (topCutEdgeU1 n p))) =
        ∏ p : CutPlaqU1 n, u1Char (-(m + mStar) p) (uPlus (topCutEdgeU1 n p)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun p _ => ?_
      induction uPlus (topCutEdgeU1 n p) using QuotientAddGroup.induction_on with | H x =>
      rw [u1Char_coe, u1Char_coe, u1Char_coe, ← Complex.exp_add]; congr 1
      simp only [Pi.add_apply, neg_add, Int.cast_add, Int.cast_neg]; ring
    linear_combination (posVillainWtU1 n β uPlus : ℂ) * hProd
  let a : (CutPlaqU1 n → ℤ) → ℝ := fun m => (u1CutAmp n β (fun _ => 1) m).re
  have haEven : ∀ m, a (-m) = a m := fun m => by dsimp only [a]; rw [(u1CutAmp_one_neg_and_conj n β m).1]
  have haReal : ∀ m, (u1CutAmp n β (fun _ => 1) m) = (a m : ℂ) := fun m => by
    have hC := (u1CutAmp_one_neg_and_conj n β m).2
    refine Complex.ext rfl ?_
    have hIm := congrArg Complex.im hC
    simp only [Complex.conj_im] at hIm
    simp only [Complex.ofReal_im]; linarith
  let Ppre : ℝ := (Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (CutPlaqU1 n)
  have hPprePos : 0 < Ppre := pow_pos (Real.sqrt_pos.mpr (by positivity)) _
  let DTerm : (CutPlaqU1 n → ℤ) → ℝ := fun m => if isU1CutClosed n m then u1CutWeight n β m * (a m) ^ 2 else 0
  let NTerm : (CutPlaqU1 n → ℤ) → ℝ := fun m =>
    if isU1CutClosed n m then u1CutWeight n β m * (a (m + mStar) - c * a m) ^ 2 else 0
  have hSumD : Summable DTerm := by
    have hS := Complex.reCLM.summable (summable_u1CutWeight_mul_amp_sq n hβ (fun _ => 1) continuous_const)
    refine hS.congr fun m => ?_
    change (if isU1CutClosed n m then (u1CutWeight n β m : ℂ) *
      (starRingEnd ℂ (u1CutAmp n β (fun _ => 1) m) * u1CutAmp n β (fun _ => 1) m) else 0).re = DTerm m
    dsimp only [DTerm]; by_cases hC : isU1CutClosed n m
    · simp only [hC, ↓reduceIte, haReal m, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
    · simp [hC]
  have hSumN : Summable NTerm := by
    have hS := Complex.reCLM.summable (summable_u1CutWeight_mul_amp_sq n hβ F_n (continuous_evalU1ObsBox lo L _))
    refine hS.congr fun m => ?_
    change (if isU1CutClosed n m then (u1CutWeight n β m : ℂ) *
      (starRingEnd ℂ (u1CutAmp n β F_n m) * u1CutAmp n β F_n m) else 0).re = NTerm m
    dsimp only [NTerm]; by_cases hC : isU1CutClosed n m
    · simp only [hC, ↓reduceIte, hAmpShift m, haReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.conj_ofReal, Complex.ofReal_re, sq]
    · simp [hC]
  have hDenEq : boxVillainZ L β = Ppre * ∑' m, DTerm m := by
    have hExp1 := congrArg Complex.re (u1_box_linkMid_expansion n hβ (fun _ => 1) continuous_const (fun _ _ _ => rfl))
    have hL : (∫ A : BoxConfig4D L, starRingEnd ℂ (1 : ℂ) * 1 * (boxVillainWeight L β A : ℂ) ∂(μBox4D L)).re =
        boxVillainZ L β := by
      simp only [map_one, mul_one, one_mul]
      have hLift : ((boxVillainZ L β : ℝ) : ℂ) =
          ∫ A : BoxConfig4D L, (boxVillainWeight L β A : ℂ) ∂(μBox4D L) := integral_ofReal.symm
      rw [← hLift, Complex.ofReal_re]
    rw [hL, Complex.re_ofReal_mul,
      show (∑' m : CutPlaqU1 n → ℤ, if isU1CutClosed n m then (u1CutWeight n β m : ℂ) *
        (starRingEnd ℂ (u1CutAmp n β (fun _ => 1) m) * u1CutAmp n β (fun _ => 1) m) else 0).re =
        ∑' m, DTerm m from by
          change Complex.reCLM (∑' m : CutPlaqU1 n → ℤ, if isU1CutClosed n m then (u1CutWeight n β m : ℂ) *
            (starRingEnd ℂ (u1CutAmp n β (fun _ => 1) m) * u1CutAmp n β (fun _ => 1) m) else 0) = _
          rw [Complex.reCLM.map_tsum (summable_u1CutWeight_mul_amp_sq n hβ (fun _ => 1) continuous_const)]
          refine tsum_congr fun m => ?_
          change (if isU1CutClosed n m then (u1CutWeight n β m : ℂ) *
            (starRingEnd ℂ (u1CutAmp n β (fun _ => 1) m) * u1CutAmp n β (fun _ => 1) m) else 0).re = DTerm m
          dsimp only [DTerm]; by_cases hC : isU1CutClosed n m
          · simp only [hC, ↓reduceIte, haReal m, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
          · simp [hC]] at hExp1
    exact hExp1
  have hNumEq : (∫ A : BoxConfig4D L, evalU1ObsBox lo L
      (u1ObsLinkMidReflect (u1StrictPosToLocal (u1PosObsToStrictPos F₀)) *
        u1StrictPosToLocal (u1PosObsToStrictPos F₀)) A * (boxVillainWeight L β A : ℂ) ∂(μBox4D L)).re =
      Ppre * ∑' m, NTerm m := by
    have hEqInt : (∫ A : BoxConfig4D L, evalU1ObsBox lo L
        (u1ObsLinkMidReflect (u1StrictPosToLocal (u1PosObsToStrictPos F₀)) *
          u1StrictPosToLocal (u1PosObsToStrictPos F₀)) A * (boxVillainWeight L β A : ℂ) ∂(μBox4D L)) =
        ∫ A : BoxConfig4D L, starRingEnd ℂ (F_n (reflectU1LinkMidConfig n A)) * F_n A *
          (boxVillainWeight L β A : ℂ) ∂(μBox4D L) :=
      integral_congr_ae (Filter.Eventually.of_forall fun A => by
        dsimp only [F_n]; rw [evalU1ObsBox_mul, evalU1ObsBox_linkMidReflect])
    rw [hEqInt, u1_box_linkMid_expansion n hβ F_n (continuous_evalU1ObsBox lo L _)
      (evalU1ObsBox_strictPos_indep n (u1PosObsToStrictPos F₀)), Complex.re_ofReal_mul]
    congr 1
    change Complex.reCLM (∑' m : CutPlaqU1 n → ℤ, if isU1CutClosed n m then (u1CutWeight n β m : ℂ) *
      (starRingEnd ℂ (u1CutAmp n β F_n m) * u1CutAmp n β F_n m) else 0) = _
    rw [Complex.reCLM.map_tsum (summable_u1CutWeight_mul_amp_sq n hβ F_n (continuous_evalU1ObsBox lo L _))]
    refine tsum_congr fun m => ?_
    change (if isU1CutClosed n m then (u1CutWeight n β m : ℂ) *
      (starRingEnd ℂ (u1CutAmp n β F_n m) * u1CutAmp n β F_n m) else 0).re = NTerm m
    dsimp only [NTerm]; by_cases hC : isU1CutClosed n m
    · simp only [hC, ↓reduceIte, hAmpShift m, haReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.conj_ofReal, Complex.ofReal_re, sq]
    · simp [hC]
  have hPointLe : ∀ m : CutPlaqU1 n → ℤ,
      (1 / 2 : ℝ) * Real.exp (-2 / β) * (1 - c ^ 2) ^ 2 * DTerm m ≤
        NTerm m + NTerm (m - mStar) + NTerm (-m) + NTerm (-(m + mStar)) := fun m => by
    have hNN : ∀ k, 0 ≤ NTerm k := fun k => by
      dsimp only [NTerm]; split_ifs
      · exact mul_nonneg (u1CutWeight_pos n β k).le (sq_nonneg _)
      · exact le_rfl
    by_cases hC : isU1CutClosed n m
    · have hCm : isU1CutClosed n (m - mStar) := isU1CutClosed_sub hC hmStarClosed
      have hCneg : isU1CutClosed n (-m) := isU1CutClosed_neg hC
      have hCnegP : isU1CutClosed n (-(m + mStar)) := isU1CutClosed_neg (isU1CutClosed_add hC hmStarClosed)
      have hT1 : NTerm m = u1CutWeight n β m * (a (m + mStar) - c * a m) ^ 2 := by
        dsimp only [NTerm]; rw [if_pos hC]
      have hT2 : NTerm (m - mStar) = u1CutWeight n β (m - mStar) * (a m - c * a (m - mStar)) ^ 2 := by
        dsimp only [NTerm]; rw [if_pos hCm, sub_add_cancel]
      have hT3 : NTerm (-m) = u1CutWeight n β m * (a (m - mStar) - c * a m) ^ 2 := by
        dsimp only [NTerm]; rw [if_pos hCneg, u1CutWeight_neg, haEven m]
        have hEq : -m + mStar = -(m - mStar) := by abel
        rw [hEq, haEven]
      have hT4 : NTerm (-(m + mStar)) = u1CutWeight n β (m + mStar) * (a m - c * a (m + mStar)) ^ 2 := by
        dsimp only [NTerm]; rw [if_pos hCnegP, u1CutWeight_neg, haEven (m + mStar)]
        have hEq : -(m + mStar) + mStar = -m := by abel
        rw [hEq, haEven]
      have hDm : DTerm m = u1CutWeight n β m * (a m) ^ 2 := by dsimp only [DTerm]; rw [if_pos hC]
      rw [hDm]
      have hW0 : Real.exp (-2 / β) * u1CutWeight n β m ≤ u1CutWeight n β m :=
        mul_le_of_le_one_left (u1CutWeight_pos n β m).le hExpLe1
      rcases u1CutWeight_shift_bound hβ m mStar hmStarNorm with hWPlus | hWMinus
      · have hQ := two_var_sq_bound (x := a m) (y := a (m + mStar)) hcB.1 hcB.2
        have hMul := mul_le_mul_of_nonneg_left hQ (mul_nonneg (Real.exp_pos (-2 / β)).le (u1CutWeight_pos n β m).le)
        have hA : Real.exp (-2 / β) * u1CutWeight n β m * (a m - c * a (m + mStar)) ^ 2 ≤ NTerm (-(m + mStar)) := by
          rw [hT4]; exact mul_le_mul_of_nonneg_right hWPlus (sq_nonneg _)
        have hB : Real.exp (-2 / β) * u1CutWeight n β m * (a (m + mStar) - c * a m) ^ 2 ≤ NTerm m := by
          rw [hT1]; exact mul_le_mul_of_nonneg_right hW0 (sq_nonneg _)
        linarith [hNN (m - mStar), hNN (-m)]
      · have hQ := two_var_sq_bound (x := a m) (y := a (m - mStar)) hcB.1 hcB.2
        have hMul := mul_le_mul_of_nonneg_left hQ (mul_nonneg (Real.exp_pos (-2 / β)).le (u1CutWeight_pos n β m).le)
        have hA : Real.exp (-2 / β) * u1CutWeight n β m * (a m - c * a (m - mStar)) ^ 2 ≤ NTerm (m - mStar) := by
          rw [hT2]; exact mul_le_mul_of_nonneg_right hWMinus (sq_nonneg _)
        have hB : Real.exp (-2 / β) * u1CutWeight n β m * (a (m - mStar) - c * a m) ^ 2 ≤ NTerm (-m) := by
          rw [hT3]; exact mul_le_mul_of_nonneg_right hW0 (sq_nonneg _)
        linarith [hNN m, hNN (-(m + mStar))]
    · have hDm : DTerm m = 0 := by dsimp only [DTerm]; rw [if_neg hC]
      rw [hDm, mul_zero]; linarith [hNN m, hNN (m - mStar), hNN (-m), hNN (-(m + mStar))]
  let eSub : (CutPlaqU1 n → ℤ) ≃ (CutPlaqU1 n → ℤ) := Equiv.subRight mStar
  let eNeg : (CutPlaqU1 n → ℤ) ≃ (CutPlaqU1 n → ℤ) := Equiv.neg _
  let eNegAdd : (CutPlaqU1 n → ℤ) ≃ (CutPlaqU1 n → ℤ) := (Equiv.addRight mStar).trans (Equiv.neg _)
  have hS2 : Summable (fun m => NTerm (m - mStar)) := hSumN.comp_injective eSub.injective
  have hS3 : Summable (fun m => NTerm (-m)) := hSumN.comp_injective eNeg.injective
  have hS4 : Summable (fun m => NTerm (-(m + mStar))) := hSumN.comp_injective eNegAdd.injective
  have hTsumLe : (1 / 2 : ℝ) * Real.exp (-2 / β) * (1 - c ^ 2) ^ 2 * (∑' m, DTerm m) ≤ 4 * (∑' m, NTerm m) := by
    rw [← tsum_mul_left]
    calc (∑' m, (1 / 2 : ℝ) * Real.exp (-2 / β) * (1 - c ^ 2) ^ 2 * DTerm m)
        ≤ ∑' m, (NTerm m + NTerm (m - mStar) + NTerm (-m) + NTerm (-(m + mStar))) :=
          (hSumD.mul_left _).tsum_le_tsum hPointLe (((hSumN.add hS2).add hS3).add hS4)
      _ = (∑' m, NTerm m) + (∑' m, NTerm (m - mStar)) + (∑' m, NTerm (-m)) + (∑' m, NTerm (-(m + mStar))) := by
          rw [((hSumN.add hS2).add hS3).tsum_add hS4, (hSumN.add hS2).tsum_add hS3, hSumN.tsum_add hS2]
      _ = 4 * ∑' m, NTerm m := by
          change (∑' m, NTerm m) + (∑' m, NTerm (eSub m)) + (∑' m, NTerm (eNeg m)) +
            (∑' m, NTerm (eNegAdd m)) = 4 * ∑' m, NTerm m
          rw [eSub.tsum_eq NTerm, eNeg.tsum_eq NTerm, eNegAdd.tsum_eq NTerm]; ring
  dsimp only [Function.comp_apply, u1BoxState]
  rw [Complex.div_ofReal_re, hNumEq, hDenEq]
  have hDenPos : 0 < Ppre * ∑' m, DTerm m := by rw [← hDenEq]; exact boxVillainZ_pos L hβ
  have hSumDPos : 0 < ∑' m, DTerm m := by
    by_contra hLe; push Not at hLe; nlinarith [mul_nonpos_of_nonneg_of_nonpos hPprePos.le hLe]
  rw [mul_div_mul_left _ _ hPprePos.ne', le_div_iff₀ hSumDPos]
  linarith

end U1Surviving

end
end SymmetryPhysics.LatticeGauge.LatticeTimeEvolution
