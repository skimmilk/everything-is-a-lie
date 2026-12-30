/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.GinibreMonotonicity
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DThreePhaseMaster

/-!
# Box-Volume Monotonicity & Unconditional `ℤ⁴` Infinite-Volume Wilson-Loop Limit (`q ≥ 1`)

Establishes full box-volume monotonicity and the unconditional `ℤ⁴` infinite-volume rectangular
Wilson-loop limit for the unified 4D `U(1)` charge-`q` gauge–Higgs model (`q ≥ 1`, `β > 0`, `κ ≥ 0`):

1. **Box-Volume Monotonicity (`u1ChargeQRectBulkExpect_mono_box`):**
   For `[lo₁, lo₁ + L₁) ⊆ [lo₂, lo₂ + L₂)` containing `(v₀, R, T)`,
   `u1ChargeQRectBulkExpect q lo₁ L₁ v₀ r R T β κ ≤ u1ChargeQRectBulkExpect q lo₂ L₂ v₀ r R T β κ`.
2. **Unconditional `ℤ⁴` Infinite-Volume Limit (`u1ChargeQBulkWilson`):**
   - Convergence along centered cubes `[-n, n]⁴` (`tendsto_u1ChargeQRectBulk_centeredBox`),
   - Exhaustion independence along arbitrary `IsExhaustionU1` (`tendsto_u1ChargeQRectBulk_arbitrary_exhaustion`),
   - Full `ℤ⁴` translation invariance (`u1ChargeQBulkWilson_translation_invariant`),
   - Coupling monotonicity in `β > 0` and `κ ≥ 0` (`u1ChargeQBulkWilson_mono_beta`,
     `u1ChargeQBulkWilson_mono_kappa`),
   - Exact bulk sandwich `u1VillainBulkWilson β v₀ r R T ≤ u1ChargeQBulkWilson q β κ v₀ r R T ≤ znFreeBulkWilson q β v₀ r R T`.
-/

namespace SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D

open scoped Real ENNReal BigOperators
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

noncomputable section

/-- Real part of the charge-`r` rectangular `R × T` Wilson-loop expectation at `v₀ ∈ ℤ⁴` in the
finite free-boundary box `[lo, lo + L)` for the 4D `U(1)` charge-`q` gauge–Higgs model. -/
def u1ChargeQRectBulkExpect (q : ℕ) (lo : SiteZ4U1) (L : Fin 4 → ℕ) (v₀ : SiteZ4U1)
    (r : ℤ) (R T : ℕ) (β κ : ℝ) : ℝ :=
  if RectInBoxU1 lo L v₀ R T then
    u1ChargeQUnitaryWilsonExpectRe L q β κ r
      (boxInteriorRectLoopCurrent L (fun μ => (v₀ μ - lo μ).toNat) R T)
  else 0

lemma u1ChargeQRectBulkExpect_translate (q : ℕ) (lo : SiteZ4U1) (L : Fin 4 → ℕ) (v₀ w : SiteZ4U1)
    (r : ℤ) (R T : ℕ) (β κ : ℝ) :
    u1ChargeQRectBulkExpect q (shiftSite w lo) L (shiftSite w v₀) r R T β κ =
      u1ChargeQRectBulkExpect q lo L v₀ r R T β κ := by
  have hIff : RectInBoxU1 (shiftSite w lo) L (shiftSite w v₀) R T ↔ RectInBoxU1 lo L v₀ R T := by
    unfold RectInBoxU1 BoxLeU1 shiftSite
    constructor <;> (rintro ⟨hR, hT, hB⟩; refine ⟨hR, hT, fun μ => ?_⟩; have := hB μ; omega)
  have hDiff : (fun μ => (shiftSite w v₀ μ - shiftSite w lo μ).toNat) = fun μ => (v₀ μ - lo μ).toNat :=
    funext fun μ => by simp [shiftSite]
  unfold u1ChargeQRectBulkExpect
  by_cases hIn : RectInBoxU1 lo L v₀ R T
  · rw [if_pos (hIff.mpr hIn), if_pos hIn, hDiff]
  · rw [if_neg (mt hIff.mp hIn), if_neg hIn]

lemma u1ChargeQRectBulkExpect_sandwich (q : ℕ) [NeZero q] (lo : SiteZ4U1) (L : Fin 4 → ℕ)
    (v₀ : SiteZ4U1) (r : ℤ) (R T : ℕ) {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) :
    u1VillainRectBulkExpect lo L v₀ r R T β ≤ u1ChargeQRectBulkExpect q lo L v₀ r R T β κ ∧
    u1ChargeQRectBulkExpect q lo L v₀ r R T β κ ≤ znFreeRectBulkExpect lo L q v₀ r R T β := by
  unfold u1VillainRectBulkExpect u1ChargeQRectBulkExpect znFreeRectBulkExpect
  split_ifs with hIn
  · have hS := u1ChargeQ_sandwich_u1_zn L q hβ hκ r
      (boxInteriorRectLoopCurrent L (fun μ => (v₀ μ - lo μ).toNat) R T)
    refine ⟨hS.1, hS.2.trans_eq (congrArg (znFreeWilsonExpectRe L q β) (funext fun e => ?_))⟩
    unfold znRectLoopCurrent; simp only [Int.cast_mul]
  · exact ⟨le_rfl, le_rfl⟩

lemma u1ChargeQRectBulkExpect_mono_beta (q : ℕ) (lo : SiteZ4U1) (L : Fin 4 → ℕ) (v₀ : SiteZ4U1)
    (r : ℤ) (R T : ℕ) {β₁ β₂ κ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) (hκ : 0 ≤ κ) :
    u1ChargeQRectBulkExpect q lo L v₀ r R T β₁ κ ≤ u1ChargeQRectBulkExpect q lo L v₀ r R T β₂ κ := by
  unfold u1ChargeQRectBulkExpect; split_ifs
  · exact u1ChargeQUnitaryWilsonExpectRe_mono_beta L q hβ₁ hLe hκ r _
  · exact le_rfl

lemma u1ChargeQRectBulkExpect_mono_kappa (q : ℕ) (lo : SiteZ4U1) (L : Fin 4 → ℕ) (v₀ : SiteZ4U1)
    (r : ℤ) (R T : ℕ) {β κ₁ κ₂ : ℝ} (hβ : 0 < β) (hκ₁ : 0 ≤ κ₁) (hLe : κ₁ ≤ κ₂) :
    u1ChargeQRectBulkExpect q lo L v₀ r R T β κ₁ ≤ u1ChargeQRectBulkExpect q lo L v₀ r R T β κ₂ := by
  unfold u1ChargeQRectBulkExpect; split_ifs
  · exact u1ChargeQUnitaryWilsonExpectRe_mono_kappa L q hβ hκ₁ hLe r _
  · exact le_rfl

private lemma integral_restrict_higgs_emb {L₁ L₂ : Fin 4 → ℕ} (q : ℕ) [NeZero q] (κ : ℝ)
    (s : Fin 4 → ℕ) (hs : ∀ μ, s μ + L₁ μ ≤ L₂ μ) (F : BoxConfig4D L₁ → ℝ) (_hF : Continuous F) :
    ∫ A : BoxConfig4D L₂,
      F (fun e => A (embBoxCellShift s hs e)) * (∏ e : BoxCell L₂ 1, higgsLinkWeight q κ (A e)) ∂(μBox4D L₂) =
    (z1HiggsR κ) ^ (Fintype.card (BoxCell L₂ 1) - Fintype.card (BoxCell L₁ 1)) *
      ∫ A₁ : BoxConfig4D L₁, F A₁ * (∏ e : BoxCell L₁ 1, higgsLinkWeight q κ (A₁ e)) ∂(μBox4D L₁) := by
  let p : BoxCell L₂ 1 → Prop := fun e => ∃ e₁ : BoxCell L₁ 1, embBoxCellShift s hs e₁ = e
  let _ : DecidablePred p := Classical.decPred p
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : BoxCell L₂ 1 => U1) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : BoxCell L₂ 1 => u1HaarMeasure) p
  let e1 : BoxCell L₁ 1 ≃ Subtype p :=
    { toFun := fun e => ⟨embBoxCellShift s hs e, ⟨e, rfl⟩⟩
      invFun := fun x => x.2.choose
      left_inv := fun e => embBoxCellShift_injective s hs (Exists.choose_spec (⟨e, rfl⟩ : p (embBoxCellShift s hs e)))
      right_inv := fun x => Subtype.ext x.2.choose_spec }
  let eqv1 : BoxConfig4D L₁ ≃ᵐ (Subtype p → U1) := MeasurableEquiv.piCongrLeft (fun _ => U1) e1
  have hmp1 : MeasurePreserving eqv1 (μBox4D L₁) (Measure.pi fun _ : Subtype p => u1HaarMeasure) :=
    measurePreserving_piCongrLeft (fun _ => u1HaarMeasure) e1
  have hSplitProd : ∀ A : BoxConfig4D L₂,
      (∏ e : BoxCell L₂ 1, higgsLinkWeight q κ (A e)) =
        (∏ e₁ : BoxCell L₁ 1, higgsLinkWeight q κ (A (embBoxCellShift s hs e₁))) *
          (∏ e₂ : { e : BoxCell L₂ 1 // ¬ p e }, higgsLinkWeight q κ (A e₂.1)) := fun A => by
    have hP : (∏ e : { x // p x }, higgsLinkWeight q κ (A e.1)) *
        (∏ e : { x // ¬ p x }, higgsLinkWeight q κ (A e.1)) =
        ∏ e : BoxCell L₂ 1, higgsLinkWeight q κ (A e) :=
      Fintype.prod_subtype_mul_prod_subtype p (fun e : BoxCell L₂ 1 => higgsLinkWeight q κ (A e))
    rw [← hP]; congr 1; exact (Fintype.prod_equiv e1 _ _ fun _ => rfl).symm
  let G1 : (Subtype p → U1) → ℝ := fun u =>
    F (fun e => u (e1 e)) * ∏ e : BoxCell L₁ 1, higgsLinkWeight q κ (u (e1 e))
  let G2 : ({ e : BoxCell L₂ 1 // ¬ p e } → U1) → ℝ := fun v =>
    ∏ e : { e : BoxCell L₂ 1 // ¬ p e }, higgsLinkWeight q κ (v e)
  have hEqFun : ∀ A : BoxConfig4D L₂,
      F (fun e => A (embBoxCellShift s hs e)) * (∏ e : BoxCell L₂ 1, higgsLinkWeight q κ (A e)) =
        G1 (eqv A).1 * G2 (eqv A).2 := fun A => by
    rw [hSplitProd A, ← mul_assoc]; rfl
  simp_rw [hEqFun]
  have h1 : ∫ A : BoxConfig4D L₂, G1 (eqv A).1 * G2 (eqv A).2 ∂(μBox4D L₂) =
      ∫ z : (Subtype p → U1) × ({ e : BoxCell L₂ 1 // ¬ p e } → U1),
        G1 (eqv (eqv.symm z)).1 * G2 (eqv (eqv.symm z)).2
        ∂((Measure.pi fun _ : Subtype p => u1HaarMeasure).prod
          (Measure.pi fun _ : { e : BoxCell L₂ 1 // ¬ p e } => u1HaarMeasure)) :=
    (hmp.symm.integral_comp' (g := fun A => G1 (eqv A).1 * G2 (eqv A).2)).symm
  have h2 : ∫ z : (Subtype p → U1) × ({ e : BoxCell L₂ 1 // ¬ p e } → U1),
      G1 (eqv (eqv.symm z)).1 * G2 (eqv (eqv.symm z)).2
      ∂((Measure.pi fun _ : Subtype p => u1HaarMeasure).prod
        (Measure.pi fun _ : { e : BoxCell L₂ 1 // ¬ p e } => u1HaarMeasure)) =
      (∫ u : Subtype p → U1, G1 u ∂(Measure.pi fun _ : Subtype p => u1HaarMeasure)) *
      (∫ v : { e : BoxCell L₂ 1 // ¬ p e } → U1, G2 v ∂(Measure.pi fun _ => u1HaarMeasure)) := by
    simp_rw [eqv.apply_symm_apply]; exact integral_prod_mul G1 G2
  have h3 : ∫ u : Subtype p → U1, G1 u ∂(Measure.pi fun _ : Subtype p => u1HaarMeasure) =
      ∫ A₁ : BoxConfig4D L₁, F A₁ * (∏ e : BoxCell L₁ 1, higgsLinkWeight q κ (A₁ e)) ∂(μBox4D L₁) := by
    rw [← hmp1.integral_comp' (g := G1)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A₁ => ?_)
    dsimp only [G1, eqv1, MeasurableEquiv.piCongrLeft]
    have hE : ∀ e : BoxCell L₁ 1, Equiv.piCongrLeft (fun _ => U1) e1 A₁ (e1 e) = A₁ e := fun e => by
      simp [Equiv.piCongrLeft]
    congr 1
    · congr 1; exact funext hE
    · exact Finset.prod_congr rfl fun e _ => congrArg (higgsLinkWeight q κ) (hE e)
  have h4 : ∫ v : { e : BoxCell L₂ 1 // ¬ p e } → U1, G2 v ∂(Measure.pi fun _ => u1HaarMeasure) =
      (z1HiggsR κ) ^ (Fintype.card (BoxCell L₂ 1) - Fintype.card (BoxCell L₁ 1)) := by
    dsimp only [G2]; rw [integral_fintype_prod_eq_prod]
    simp_rw [integral_higgsLinkWeight q κ, Finset.prod_const, Finset.card_univ]
    congr 1
    have hCardSub : Fintype.card (Subtype p) = Fintype.card (BoxCell L₁ 1) := (Fintype.card_congr e1).symm
    have hCardCompl := Fintype.card_subtype_compl p
    change Fintype.card { x : BoxCell L₂ 1 // ¬ p x } = Fintype.card (BoxCell L₂ 1) - Fintype.card (Subtype p) at hCardCompl
    rw [hCardCompl, hCardSub]
  rw [h1, h2, h3, h4, mul_comm]

/-- **Box-Volume Monotonicity for Charge-`q` Gauge–Higgs (`∀ q ≥ 1, β > 0, κ ≥ 0, r : ℤ`).** -/
theorem u1ChargeQRectBulkExpect_mono_box (q : ℕ) [NeZero q] {lo₁ lo₂ : SiteZ4U1} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLeU1 lo₁ L₁ lo₂ L₂) {v₀ : SiteZ4U1} {r : ℤ} {R T : ℕ}
    (hIn1 : RectInBoxU1 lo₁ L₁ v₀ R T) {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) :
    u1ChargeQRectBulkExpect q lo₁ L₁ v₀ r R T β κ ≤ u1ChargeQRectBulkExpect q lo₂ L₂ v₀ r R T β κ := by
  have hIn2 : RectInBoxU1 lo₂ L₂ v₀ R T := rectInBoxU1_mono h12 hIn1
  let s : Fin 4 → ℕ := fun μ => (lo₁ μ - lo₂ μ).toNat
  have hs : ∀ μ, s μ + L₁ μ ≤ L₂ μ := fun μ => by have := h12 μ; dsimp only [s]; omega
  let x₁ : Fin 4 → ℕ := fun μ => (v₀ μ - lo₁ μ).toNat
  let x₂ : Fin 4 → ℕ := fun μ => (v₀ μ - lo₂ μ).toNat
  have hxEq : ∀ μ, x₂ μ = s μ + x₁ μ := fun μ => by
    have hB := hIn1.2.2 μ; have hL := h12 μ; dsimp only [x₁, x₂, s]; omega
  have hV1 : InteriorRectValid L₁ x₁ R T := rectInBoxU1_to_interiorValid hIn1
  have hV2 : InteriorRectValid L₂ x₂ R T := rectInBoxU1_to_interiorValid hIn2
  let J₁ := boxInteriorRectLoopCurrent L₁ x₁ R T
  let J₂ := boxInteriorRectLoopCurrent L₂ x₂ R T
  have hJemb : ∀ e₁ : BoxCell L₁ 1, J₂ (embBoxCellShift s hs e₁) = J₁ e₁ := fun e₁ => by
    dsimp only [J₁, J₂]
    rw [boxInteriorRectLoopCurrent_apply L₂ x₂ R T hV2, boxInteriorRectLoopCurrent_apply L₁ x₁ R T hV1]
    simp only [embBoxCellShift, hxEq 0, hxEq 1, hxEq 2, hxEq 3]
    by_cases h0 : e₁.1.1 = dir1 0
    · simp only [h0, ↓reduceIte]
      have c1 : (s 0 + x₁ 0 ≤ s 0 + (e₁.1.2 0).val ∧ s 0 + (e₁.1.2 0).val < s 0 + x₁ 0 + R ∧
          s 1 + (e₁.1.2 1).val = s 1 + x₁ 1 ∧ s 2 + (e₁.1.2 2).val = s 2 + x₁ 2 ∧ s 3 + (e₁.1.2 3).val = s 3 + x₁ 3) ↔
          (x₁ 0 ≤ (e₁.1.2 0).val ∧ (e₁.1.2 0).val < x₁ 0 + R ∧ (e₁.1.2 1).val = x₁ 1 ∧ (e₁.1.2 2).val = x₁ 2 ∧ (e₁.1.2 3).val = x₁ 3) := by omega
      have c2 : (s 0 + x₁ 0 ≤ s 0 + (e₁.1.2 0).val ∧ s 0 + (e₁.1.2 0).val < s 0 + x₁ 0 + R ∧
          s 1 + (e₁.1.2 1).val = s 1 + x₁ 1 ∧ s 2 + (e₁.1.2 2).val = s 2 + x₁ 2 ∧ s 3 + (e₁.1.2 3).val = s 3 + x₁ 3 + T) ↔
          (x₁ 0 ≤ (e₁.1.2 0).val ∧ (e₁.1.2 0).val < x₁ 0 + R ∧ (e₁.1.2 1).val = x₁ 1 ∧ (e₁.1.2 2).val = x₁ 2 ∧ (e₁.1.2 3).val = x₁ 3 + T) := by omega
      simp only [c1, c2]
    · simp only [h0, ↓reduceIte]
      by_cases h3 : e₁.1.1 = dir1 3
      · simp only [h3, ↓reduceIte]
        have c1 : (s 0 + (e₁.1.2 0).val = s 0 + x₁ 0 + R ∧ s 1 + (e₁.1.2 1).val = s 1 + x₁ 1 ∧
            s 2 + (e₁.1.2 2).val = s 2 + x₁ 2 ∧ s 3 + x₁ 3 ≤ s 3 + (e₁.1.2 3).val ∧ s 3 + (e₁.1.2 3).val < s 3 + x₁ 3 + T) ↔
            ((e₁.1.2 0).val = x₁ 0 + R ∧ (e₁.1.2 1).val = x₁ 1 ∧ (e₁.1.2 2).val = x₁ 2 ∧ x₁ 3 ≤ (e₁.1.2 3).val ∧ (e₁.1.2 3).val < x₁ 3 + T) := by omega
        have c2 : (s 0 + (e₁.1.2 0).val = s 0 + x₁ 0 ∧ s 1 + (e₁.1.2 1).val = s 1 + x₁ 1 ∧
            s 2 + (e₁.1.2 2).val = s 2 + x₁ 2 ∧ s 3 + x₁ 3 ≤ s 3 + (e₁.1.2 3).val ∧ s 3 + (e₁.1.2 3).val < s 3 + x₁ 3 + T) ↔
            ((e₁.1.2 0).val = x₁ 0 ∧ (e₁.1.2 1).val = x₁ 1 ∧ (e₁.1.2 2).val = x₁ 2 ∧ x₁ 3 ≤ (e₁.1.2 3).val ∧ (e₁.1.2 3).val < x₁ 3 + T) := by omega
        simp only [c1, c2]
      · simp only [h3, ↓reduceIte]
  have hJout : ∀ e₂ : BoxCell L₂ 1, e₂ ∉ Set.range (embBoxCellShift s hs (k := 1)) → J₂ e₂ = 0 := fun e₂ he₂ => by
    by_contra hne
    have hSupp : ∀ μ, s μ ≤ (e₂.1.2 μ).val ∧ (e₂.1.2 μ).val + (if μ ∈ e₂.1.1.1 then 1 else 0) < s μ + L₁ μ := by
      dsimp only [J₂] at hne
      rw [boxInteriorRectLoopCurrent_apply L₂ x₂ R T hV2] at hne
      have hRL1 := hV1.2.1; have h1L1 := hV1.2.2.1; have h2L1 := hV1.2.2.2.1; have hTL1 := hV1.2.2.2.2.2
      by_cases h0 : e₂.1.1 = dir1 0
      · rw [if_pos h0] at hne
        split_ifs at hne with hb ht
        · intro μ; fin_cases μ <;> simp [h0, dir1, hxEq] at hb ⊢ <;> omega
        · intro μ; fin_cases μ <;> simp [h0, dir1, hxEq] at ht ⊢ <;> omega
        · exact absurd rfl hne
      · rw [if_neg h0] at hne
        by_cases h3 : e₂.1.1 = dir1 3
        · rw [if_pos h3] at hne
          split_ifs at hne with hr hl
          · intro μ; fin_cases μ <;> simp [h3, dir1, hxEq] at hr ⊢ <;> omega
          · intro μ; fin_cases μ <;> simp [h3, dir1, hxEq] at hl ⊢ <;> omega
          · exact absurd rfl hne
        · rw [if_neg h3] at hne; exact absurd rfl hne
    let e₁ : BoxCell L₁ 1 :=
      ⟨(e₂.1.1, fun μ => ⟨(e₂.1.2 μ).val - s μ, by have := hSupp μ; split_ifs at this <;> omega⟩),
        fun μ hμ => by dsimp only; have := hSupp μ; simp [hμ] at this; omega⟩
    exact he₂ ⟨e₁, boxCell_ext rfl fun μ => by
      have h1 : s μ ≤ (e₂.1.2 μ).val := (hSupp μ).1
      exact Nat.add_sub_of_le h1⟩
  let P₁ : Finset (BoxCell L₂ 2) := Finset.univ.image (embBoxCellShift s hs (k := 2))
  have hCosEq : ∀ A : BoxConfig4D L₂,
      u1TorusCos (fun e => r * J₂ e) A = u1TorusCos (fun e => r * J₁ e) (fun e => A (embBoxCellShift s hs e)) := fun A => by
    unfold u1TorusCos u1TorusChar; congr 1
    let E₁ : Finset (BoxCell L₂ 1) := Finset.univ.image (embBoxCellShift s hs (k := 1))
    rw [← Finset.prod_subset (Finset.subset_univ E₁) (fun e₂ _ hnot => by
      dsimp only
      have h0 : J₂ e₂ = 0 := hJout e₂ (fun ⟨e₁, he₁⟩ => hnot (Finset.mem_image.mpr ⟨e₁, Finset.mem_univ _, he₁⟩))
      rw [h0, mul_zero]; induction A e₂ using QuotientAddGroup.induction_on with | H t => rw [u1Char_coe]; simp)]
    rw [Finset.prod_image (fun _ _ _ _ h => embBoxCellShift_injective s hs h)]
    exact Finset.prod_congr rfl fun e₁ _ => by dsimp only; rw [hJemb e₁]
  have hPlaqEq : ∀ A : BoxConfig4D L₂,
      (∏ p ∈ P₁, hatVillainR β (boxPlaqAngle L₂ A p)) =
        ∏ p : BoxCell L₁ 2, hatVillainR β (boxPlaqAngle L₁ (fun e => A (embBoxCellShift s hs e)) p) := fun A => by
    dsimp only [P₁]
    rw [Finset.prod_image (fun _ _ _ _ h => embBoxCellShift_injective s hs h)]
    exact Finset.prod_congr rfl fun p _ => by rw [boxPlaqAngle_embBoxCellShift]
  have hEqSub : u1ChargeQSubsetExpectRe L₂ q β κ P₁ r J₂ = u1ChargeQUnitaryWilsonExpectRe L₁ q β κ r J₁ := by
    unfold u1ChargeQSubsetExpectRe u1ChargeQSubsetWeight u1ChargeQUnitaryWilsonExpectRe u1ChargeQUnitaryZ u1ChargeQUnitaryWeight
    let Fp : BoxConfig4D L₁ → ℝ := fun A₁ => ∏ p : BoxCell L₁ 2, hatVillainR β (boxPlaqAngle L₁ A₁ p)
    have hFp : Continuous Fp := continuous_finsetProd _ fun p _ => (continuous_hatVillainR β).comp (continuous_boxPlaqAngle L₁ p)
    have hNum : (∫ A : BoxConfig4D L₂, u1TorusCos (fun e => r * J₂ e) A *
          ((∏ p ∈ P₁, hatVillainR β (boxPlaqAngle L₂ A p)) * (∏ e : BoxCell L₂ 1, higgsLinkWeight q κ (A e))) ∂(μBox4D L₂)) =
        (z1HiggsR κ) ^ (Fintype.card (BoxCell L₂ 1) - Fintype.card (BoxCell L₁ 1)) *
          ∫ A₁ : BoxConfig4D L₁, u1TorusCos (fun e => r * J₁ e) A₁ *
            (Fp A₁ * ∏ e : BoxCell L₁ 1, higgsLinkWeight q κ (A₁ e)) ∂(μBox4D L₁) := by
      have hL := integral_restrict_higgs_emb q κ s hs (fun A₁ => u1TorusCos (fun e => r * J₁ e) A₁ * Fp A₁)
        ((continuous_u1TorusCos _).mul hFp)
      have hL1 : (∫ A : BoxConfig4D L₂, u1TorusCos (fun e => r * J₂ e) A *
            ((∏ p ∈ P₁, hatVillainR β (boxPlaqAngle L₂ A p)) * (∏ e : BoxCell L₂ 1, higgsLinkWeight q κ (A e))) ∂(μBox4D L₂)) =
          ∫ A : BoxConfig4D L₂, (u1TorusCos (fun e => r * J₁ e) (fun e => A (embBoxCellShift s hs e)) *
            Fp (fun e => A (embBoxCellShift s hs e))) * (∏ e : BoxCell L₂ 1, higgsLinkWeight q κ (A e)) ∂(μBox4D L₂) :=
        integral_congr_ae (Filter.Eventually.of_forall fun A => by dsimp only [Fp]; rw [hCosEq A, hPlaqEq A]; ring)
      rw [hL1, hL]; congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun A₁ => by ring)
    have hDen := integral_restrict_higgs_emb q κ s hs Fp hFp
    have hDen1 : (∫ A : BoxConfig4D L₂,
          (∏ p ∈ P₁, hatVillainR β (boxPlaqAngle L₂ A p)) * (∏ e : BoxCell L₂ 1, higgsLinkWeight q κ (A e)) ∂(μBox4D L₂)) =
        ∫ A : BoxConfig4D L₂, Fp (fun e => A (embBoxCellShift s hs e)) * (∏ e : BoxCell L₂ 1, higgsLinkWeight q κ (A e)) ∂(μBox4D L₂) :=
      integral_congr_ae (Filter.Eventually.of_forall fun A => by dsimp only [Fp]; rw [hPlaqEq A])
    rw [hNum, hDen1, hDen, mul_div_mul_left _ _ (pow_pos (z1HiggsR_pos κ) _).ne']
  unfold u1ChargeQRectBulkExpect
  rw [if_pos hIn1, if_pos hIn2, ← hEqSub, ← u1ChargeQSubsetExpectRe_univ]
  exact u1ChargeQSubsetExpectRe_mono_subset L₂ q hβ hκ (Finset.subset_univ P₁) r J₂

/-! ### 2. Unconditional `ℤ⁴` Infinite-Volume Limit & Bulk Sandwich (`∀ q ≥ 1, β > 0, κ ≥ 0`) -/

/-- Unconditional infinite-volume `ℤ⁴` charge-`r` rectangular `R × T` Wilson-loop expectation
for the 4D `U(1)` charge-`q` gauge–Higgs model (`q ≥ 1`, `β > 0`, `κ ≥ 0`). -/
def u1ChargeQBulkWilson (q : ℕ) (β κ : ℝ) (v₀ : SiteZ4U1) (r : ℤ) (R T : ℕ) : ℝ :=
  ⨆ n : ℕ, u1ChargeQRectBulkExpect q (centeredBoxLo n) (centeredBoxL n) v₀ r R T β κ

private lemma centeredBox_le_succ (n : ℕ) :
    BoxLeU1 (centeredBoxLo n) (centeredBoxL n) (centeredBoxLo (n + 1)) (centeredBoxL (n + 1)) := fun _ => by
  simp [centeredBoxLo, centeredBoxL, isoL]; omega

lemma u1ChargeQRectBulkExpect_le_one (q : ℕ) [NeZero q] (lo : SiteZ4U1) (L : Fin 4 → ℕ)
    (v₀ : SiteZ4U1) (r : ℤ) (R T : ℕ) {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) :
    u1ChargeQRectBulkExpect q lo L v₀ r R T β κ ≤ 1 := by
  have hS := (u1ChargeQRectBulkExpect_sandwich q lo L v₀ r R T hβ hκ).2
  unfold znFreeRectBulkExpect at hS; split_ifs at hS with hIn
  · exact hS.trans (znFreeWilsonExpectRe_le_one L q hβ _)
  · exact hS.trans zero_le_one

/-- Convergence along centered cubes `[-n, n]⁴` (`∀ q ≥ 1, β > 0, κ ≥ 0`). -/
theorem tendsto_u1ChargeQRectBulk_centeredBox (q : ℕ) [NeZero q] (v₀ : SiteZ4U1) (r : ℤ) (R T : ℕ)
    (_hR : 1 ≤ R) (_hT : 1 ≤ T) {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) :
    Tendsto (fun n => u1ChargeQRectBulkExpect q (centeredBoxLo n) (centeredBoxL n) v₀ r R T β κ)
      atTop (nhds (u1ChargeQBulkWilson q β κ v₀ r R T)) := by
  have hMono : Monotone (fun n => u1ChargeQRectBulkExpect q (centeredBoxLo n) (centeredBoxL n) v₀ r R T β κ) :=
    monotone_nat_of_le_succ fun n => by
      by_cases hIn : RectInBoxU1 (centeredBoxLo n) (centeredBoxL n) v₀ R T
      · exact u1ChargeQRectBulkExpect_mono_box q (centeredBox_le_succ n) hIn hβ hκ
      · rw [u1ChargeQRectBulkExpect, if_neg hIn]
        have hLo := (u1ChargeQRectBulkExpect_sandwich q (centeredBoxLo (n + 1)) (centeredBoxL (n + 1)) v₀ r R T hβ hκ).1
        have hU1nn : 0 ≤ u1VillainRectBulkExpect (centeredBoxLo (n + 1)) (centeredBoxL (n + 1)) v₀ r R T β := by
          unfold u1VillainRectBulkExpect; split_ifs with hIn'
          · exact (u1VillainRectBulkExpect_bounds (centeredBoxLo (n + 1)) (centeredBoxL (n + 1)) v₀ r R T hIn' hβ).1.trans'
              (Real.exp_pos _).le |> fun h => by simpa [u1VillainRectBulkExpect, hIn'] using h
          · exact le_rfl
        exact hU1nn.trans hLo
  have hBdd : BddAbove (Set.range fun n => u1ChargeQRectBulkExpect q (centeredBoxLo n) (centeredBoxL n) v₀ r R T β κ) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact u1ChargeQRectBulkExpect_le_one q _ _ _ _ _ _ hβ hκ⟩
  exact tendsto_atTop_ciSup hMono hBdd

/-- **Exhaustion Independence (`∀ q ≥ 1, β > 0, κ ≥ 0`):** Along EVERY finite-box exhaustion
`IsExhaustionU1 loSeq LSeq`, `u1ChargeQRectBulkExpect` converges to `u1ChargeQBulkWilson`. -/
theorem tendsto_u1ChargeQRectBulk_arbitrary_exhaustion (q : ℕ) [NeZero q]
    (loSeq : ℕ → SiteZ4U1) (LSeq : ℕ → (Fin 4 → ℕ)) (hEx : IsExhaustionU1 loSeq LSeq)
    (v₀ : SiteZ4U1) (r : ℤ) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) :
    Tendsto (fun k => u1ChargeQRectBulkExpect q (loSeq k) (LSeq k) v₀ r R T β κ)
      atTop (nhds (u1ChargeQBulkWilson q β κ v₀ r R T)) := by
  have hCen := tendsto_u1ChargeQRectBulk_centeredBox q v₀ r R T hR hT hβ hκ
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hCen) ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (isExhaustionU1_centeredBox v₀ (minBoxL R T))
  set N := max N₀ N₁
  have hInN : RectInBoxU1 (centeredBoxLo N) (centeredBoxL N) v₀ R T := ⟨hR, hT, hN₁ N (le_max_right _ _)⟩
  have hCloseN : u1ChargeQBulkWilson q β κ v₀ r R T - ε <
      u1ChargeQRectBulkExpect q (centeredBoxLo N) (centeredBoxL N) v₀ r R T β κ := by
    have h := hN₀ N (le_max_left _ _); rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hEx (centeredBoxLo N) (centeredBoxL N))
  refine ⟨K₀, fun k hk => ?_⟩
  have hBoxN : BoxLeU1 (centeredBoxLo N) (centeredBoxL N) (loSeq k) (LSeq k) := hK₀ k hk
  have hLo : u1ChargeQRectBulkExpect q (centeredBoxLo N) (centeredBoxL N) v₀ r R T β κ ≤
      u1ChargeQRectBulkExpect q (loSeq k) (LSeq k) v₀ r R T β κ :=
    u1ChargeQRectBulkExpect_mono_box q hBoxN hInN hβ hκ
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (isExhaustionU1_centeredBox (loSeq k) (LSeq k))
  have hInK : RectInBoxU1 (loSeq k) (LSeq k) v₀ R T := rectInBoxU1_mono hBoxN hInN
  have hUp : u1ChargeQRectBulkExpect q (loSeq k) (LSeq k) v₀ r R T β κ ≤
      u1ChargeQBulkWilson q β κ v₀ r R T := by
    have hStep := u1ChargeQRectBulkExpect_mono_box q (r := r) (hM M le_rfl) hInK hβ hκ
    have hBdd : BddAbove (Set.range fun n => u1ChargeQRectBulkExpect q (centeredBoxLo n) (centeredBoxL n) v₀ r R T β κ) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; exact u1ChargeQRectBulkExpect_le_one q _ _ _ _ _ _ hβ hκ⟩
    exact hStep.trans (le_ciSup hBdd M)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Exact Bulk Sandwich (`∀ q ≥ 1, β > 0, κ ≥ 0, v₀, r, 1 ≤ R, T`):**
`u1VillainBulkWilson β v₀ r R T ≤ u1ChargeQBulkWilson q β κ v₀ r R T ≤ znFreeBulkWilson q β v₀ r R T`. -/
theorem u1ChargeQBulkWilson_sandwich_u1_zn (q : ℕ) [NeZero q] (v₀ : SiteZ4U1) (r : ℤ) (R T : ℕ)
    (hR : 1 ≤ R) (hT : 1 ≤ T) {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) :
    u1VillainBulkWilson β v₀ r R T ≤ u1ChargeQBulkWilson q β κ v₀ r R T ∧
    u1ChargeQBulkWilson q β κ v₀ r R T ≤ znFreeBulkWilson q β v₀ r R T := by
  have hU1 := tendsto_u1VillainRectBulk_centeredBox v₀ r R T hR hT hβ
  have hQ := tendsto_u1ChargeQRectBulk_centeredBox q v₀ r R T hR hT hβ hκ
  have hZN := tendsto_znFreeRectBulk_centeredBox q v₀ r R T hR hT hβ
  exact ⟨le_of_tendsto_of_tendsto hU1 hQ (Eventually.of_forall fun n =>
      (u1ChargeQRectBulkExpect_sandwich q (centeredBoxLo n) (centeredBoxL n) v₀ r R T hβ hκ).1),
    le_of_tendsto_of_tendsto hQ hZN (Eventually.of_forall fun n =>
      (u1ChargeQRectBulkExpect_sandwich q (centeredBoxLo n) (centeredBoxL n) v₀ r R T hβ hκ).2)⟩

theorem u1ChargeQBulkWilson_translation_invariant (q : ℕ) [NeZero q] (v₀ w : SiteZ4U1) (r : ℤ)
    (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) :
    u1ChargeQBulkWilson q β κ (shiftSite w v₀) r R T = u1ChargeQBulkWilson q β κ v₀ r R T := by
  have h1 := tendsto_u1ChargeQRectBulk_arbitrary_exhaustion q (fun n => shiftSite w (centeredBoxLo n))
    centeredBoxL (isExhaustionU1_shiftedCenteredBox w) (shiftSite w v₀) r R T hR hT hβ hκ
  have h2 := tendsto_u1ChargeQRectBulk_centeredBox q v₀ r R T hR hT hβ hκ
  have hEq : (fun n => u1ChargeQRectBulkExpect q (shiftSite w (centeredBoxLo n)) (centeredBoxL n) (shiftSite w v₀) r R T β κ) =
      fun n => u1ChargeQRectBulkExpect q (centeredBoxLo n) (centeredBoxL n) v₀ r R T β κ :=
    funext fun n => u1ChargeQRectBulkExpect_translate q _ _ _ _ _ _ _ _ _
  rw [hEq] at h1; exact tendsto_nhds_unique h1 h2

theorem u1ChargeQBulkWilson_mono_beta (q : ℕ) [NeZero q] (v₀ : SiteZ4U1) (r : ℤ) (R T : ℕ)
    (hR : 1 ≤ R) (hT : 1 ≤ T) {β₁ β₂ κ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) (hκ : 0 ≤ κ) :
    u1ChargeQBulkWilson q β₁ κ v₀ r R T ≤ u1ChargeQBulkWilson q β₂ κ v₀ r R T :=
  le_of_tendsto_of_tendsto (tendsto_u1ChargeQRectBulk_centeredBox q v₀ r R T hR hT hβ₁ hκ)
    (tendsto_u1ChargeQRectBulk_centeredBox q v₀ r R T hR hT (lt_of_lt_of_le hβ₁ hLe) hκ)
    (Eventually.of_forall fun _ => u1ChargeQRectBulkExpect_mono_beta q _ _ _ _ _ _ hβ₁ hLe hκ)

theorem u1ChargeQBulkWilson_mono_kappa (q : ℕ) [NeZero q] (v₀ : SiteZ4U1) (r : ℤ) (R T : ℕ)
    (hR : 1 ≤ R) (hT : 1 ≤ T) {β κ₁ κ₂ : ℝ} (hβ : 0 < β) (hκ₁ : 0 ≤ κ₁) (hLe : κ₁ ≤ κ₂) :
    u1ChargeQBulkWilson q β κ₁ v₀ r R T ≤ u1ChargeQBulkWilson q β κ₂ v₀ r R T :=
  le_of_tendsto_of_tendsto (tendsto_u1ChargeQRectBulk_centeredBox q v₀ r R T hR hT hβ hκ₁)
    (tendsto_u1ChargeQRectBulk_centeredBox q v₀ r R T hR hT hβ (hκ₁.trans hLe))
    (Eventually.of_forall fun _ => u1ChargeQRectBulkExpect_mono_kappa q _ _ _ _ _ _ hβ hκ₁ hLe)

end
end SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D
