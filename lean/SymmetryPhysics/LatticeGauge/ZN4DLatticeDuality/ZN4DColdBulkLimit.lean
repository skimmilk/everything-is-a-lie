/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DFreeBulkLimit

/-!
# Cold-BC Rectangular Wilson Loop: Volume Antitonicity & Unconditional `ℤ⁴` Bulk Limit

Establishes box-volume antitonicity and the unconditional `ℤ⁴` infinite-volume limit for cold-BC
rectangular Wilson loops in 4D `ℤ_N` (`N ≥ 1`) Villain lattice gauge theory (`∀ β > 0`), together
with exact Free ≤ Cold ordering `u1VillainBulkWilson ≤ znFreeBulkWilson ≤ znColdBulkWilson ≤ 1`.
-/

namespace SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

open scoped Real BigOperators
open Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement

noncomputable section


/-! ### 3. Cold-BC Rectangular Wilson Loop: Volume Antitonicity & Bulk Limit (`∀ N ≥ 1, ∀ β > 0`) -/

section ColdBulkLimit

/-- Strict containment of the `R × T` rectangle anchored at `v₀` inside the cold-interior links
`ColdIntCell L 1` of the dual box `[lo, lo + L]`. -/
def RectInColdBoxU1 (lo : SiteZ4U1) (L : Fin 4 → ℕ) (v₀ : SiteZ4U1) (R T : ℕ) : Prop :=
  1 ≤ R ∧ 1 ≤ T ∧ BoxLeU1 (fun μ => v₀ μ - 1) (fun μ => minBoxL R T μ + 1) lo L

instance instDecidableRectInColdBoxU1 (lo : SiteZ4U1) (L : Fin 4 → ℕ) (v₀ : SiteZ4U1) (R T : ℕ) :
    Decidable (RectInColdBoxU1 lo L v₀ R T) :=
  inferInstanceAs (Decidable (1 ≤ R ∧ 1 ≤ T ∧ BoxLeU1 (fun μ => v₀ μ - 1) (fun μ => minBoxL R T μ + 1) lo L))

lemma rectInColdBoxU1_mono {lo₁ lo₂ : SiteZ4U1} {L₁ L₂ : Fin 4 → ℕ} {v₀ : SiteZ4U1} {R T : ℕ}
    (h12 : BoxLeU1 lo₁ L₁ lo₂ L₂) (hIn : RectInColdBoxU1 lo₁ L₁ v₀ R T) :
    RectInColdBoxU1 lo₂ L₂ v₀ R T :=
  ⟨hIn.1, hIn.2.1, hIn.2.2.trans h12⟩

lemma rectInColdBoxU1_to_rectInBoxDual {lo : SiteZ4U1} {L : Fin 4 → ℕ} {v₀ : SiteZ4U1} {R T : ℕ}
    (hIn : RectInColdBoxU1 lo L v₀ R T) : RectInBoxU1 lo (boxDualL L) v₀ R T := by
  refine ⟨hIn.1, hIn.2.1, fun μ => ?_⟩
  have h := hIn.2.2 μ; dsimp only at h; dsimp only [boxDualL]; omega

lemma znRectLoopCurrent_eq_zero_of_not_coldInt {lo : SiteZ4U1} {L : Fin 4 → ℕ} {v₀ : SiteZ4U1}
    {R T : ℕ} (hIn : RectInColdBoxU1 lo L v₀ R T) (N : ℕ) (q : ℤ)
    {e : BoxCell (boxDualL L) 1} (he : ¬ IsColdIntCell L e) :
    znRectLoopCurrent (boxDualL L) N (fun μ => (v₀ μ - lo μ).toNat) q R T e = 0 := by
  suffices h0 : boxInteriorRectLoopCurrent (boxDualL L) (fun μ => (v₀ μ - lo μ).toNat) R T e = 0 by
    simp [znRectLoopCurrent, h0]
  have hV := rectInBoxU1_to_interiorValid (rectInColdBoxU1_to_rectInBoxDual hIn)
  have h0 := hIn.2.2 0; have h1 := hIn.2.2 1; have h2 := hIn.2.2 2; have h3 := hIn.2.2 3
  simp [minBoxL] at h0 h1 h2 h3
  by_contra hne
  rw [boxInteriorRectLoopCurrent_apply (boxDualL L) _ R T hV e] at hne
  apply he; intro α hα
  by_cases hd0 : e.1.1 = dir1 0
  · rw [if_pos hd0] at hne
    have hαne : α ≠ 0 := fun h => hα (by rw [congrArg Subtype.val hd0, h]; exact Finset.mem_singleton_self 0)
    split_ifs at hne with hc1 hc2
    · match α with
      | 0 => exact absurd rfl hαne
      | 1 => omega
      | 2 => omega
      | 3 => omega
    · match α with
      | 0 => exact absurd rfl hαne
      | 1 => omega
      | 2 => omega
      | 3 => omega
    · exact absurd rfl hne
  · rw [if_neg hd0] at hne
    by_cases hd3 : e.1.1 = dir1 3
    · rw [if_pos hd3] at hne
      have hαne : α ≠ 3 := fun h => hα (by rw [congrArg Subtype.val hd3, h]; exact Finset.mem_singleton_self 3)
      split_ifs at hne with hc1 hc2
      · match α with
        | 0 => omega
        | 1 => omega
        | 2 => omega
        | 3 => exact absurd rfl hαne
      · match α with
        | 0 => omega
        | 1 => omega
        | 2 => omega
        | 3 => exact absurd rfl hαne
      · exact absurd rfl hne
    · rw [if_neg hd3] at hne; exact absurd rfl hne

/-- Cold-BC 4D `ℤ_N` Villain rectangular `R × T` Wilson-loop expectation at `v₀ ∈ ℤ⁴` on the
cold dual box `Λ_{boxDualL L}` (all boundary links pinned to `0 ∈ ZMod N`). -/
def znColdRectBulkExpect (lo : SiteZ4U1) (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (v₀ : SiteZ4U1)
    (q : ℤ) (R T : ℕ) (β : ℝ) : ℝ :=
  if RectInColdBoxU1 lo L v₀ R T then
    znColdWilsonExpectRe L N β
      (fun e : ColdIntCell L 1 => znRectLoopCurrent (boxDualL L) N (fun μ => (v₀ μ - lo μ).toNat) q R T e.1)
  else 1

lemma znColdRectBulkExpect_translate (lo : SiteZ4U1) (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    (v₀ w : SiteZ4U1) (q : ℤ) (R T : ℕ) (β : ℝ) :
    znColdRectBulkExpect (shiftSite w lo) L N (shiftSite w v₀) q R T β =
      znColdRectBulkExpect lo L N v₀ q R T β := by
  have hIff : RectInColdBoxU1 (shiftSite w lo) L (shiftSite w v₀) R T ↔ RectInColdBoxU1 lo L v₀ R T := by
    unfold RectInColdBoxU1 BoxLeU1 shiftSite
    constructor <;> (rintro ⟨hR, hT, hB⟩; refine ⟨hR, hT, fun μ => ?_⟩; have := hB μ; dsimp only at this ⊢; omega)
  have hDiff : (fun μ => (shiftSite w v₀ μ - shiftSite w lo μ).toNat) = fun μ => (v₀ μ - lo μ).toNat :=
    funext fun μ => by simp [shiftSite]
  unfold znColdRectBulkExpect
  by_cases hIn : RectInColdBoxU1 lo L v₀ R T
  · rw [if_pos (hIff.mpr hIn), if_pos hIn, hDiff]
  · rw [if_neg (mt hIff.mp hIn), if_neg hIn]

lemma znColdRectBulkExpect_le_one (lo : SiteZ4U1) (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) {β : ℝ} (hβ : 0 < β) :
    znColdRectBulkExpect lo L N v₀ q R T β ≤ 1 := by
  unfold znColdRectBulkExpect; split_ifs
  · exact znColdWilsonExpectRe_le_one L N hβ _
  · exact le_rfl

lemma znColdRectBulkExpect_mono_beta (lo : SiteZ4U1) (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) :
    znColdRectBulkExpect lo L N v₀ q R T β₁ ≤ znColdRectBulkExpect lo L N v₀ q R T β₂ := by
  unfold znColdRectBulkExpect; split_ifs
  · exact znColdWilsonExpectRe_mono_beta L N hβ₁ hLe _
  · exact le_rfl

/-- **Finite-Box Free ≤ Cold Ordering (`∀ N ≥ 1`, `∀ β > 0`).** -/
theorem znFreeRectBulkExpect_le_znColdRectBulkExpect (lo : SiteZ4U1) (L : Fin 4 → ℕ)
    (N : ℕ) [NeZero N] (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) {β : ℝ} (hβ : 0 < β) :
    znFreeRectBulkExpect lo (boxDualL L) N v₀ q R T β ≤ znColdRectBulkExpect lo L N v₀ q R T β := by
  unfold znColdRectBulkExpect; split_ifs with hIn
  · have hInF := rectInColdBoxU1_to_rectInBoxDual hIn
    unfold znFreeRectBulkExpect; rw [if_pos hInF]
    have hExt : extendColdZero (ZMod N) L
        (fun e : ColdIntCell L 1 => znRectLoopCurrent (boxDualL L) N (fun μ => (v₀ μ - lo μ).toNat) q R T e.1) =
        znRectLoopCurrent (boxDualL L) N (fun μ => (v₀ μ - lo μ).toNat) q R T := by
      ext e; unfold extendColdZero; by_cases he : IsColdIntCell L e
      · simp [he]
      · simp [he, znRectLoopCurrent_eq_zero_of_not_coldInt hIn N q he]
    exact (congrArg (znFreeWilsonExpectRe (boxDualL L) N β) hExt.symm).trans_le
      (znFreeWilsonExpectRe_le_znColdWilsonExpectRe L N hβ _)
  · exact znFreeRectBulkExpect_le_one lo (boxDualL L) N v₀ q R T hβ

private lemma sum_pi_image_bij {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (N : ℕ) [NeZero N] (emb : α → β) (hInj : Function.Injective emb)
    (P : β → Prop) [DecidablePred P] (hPiff : ∀ b, P b ↔ b ∈ Finset.univ.image emb)
    (f : ({ b : β // P b } → ZMod N) → ℝ) :
    (∑ b : { b : β // P b } → ZMod N, f b) =
      ∑ a : α → ZMod N, f (fun b => a (Classical.choose (Finset.mem_image.mp ((hPiff b.1).mp b.2)))) := by
  let lift : (α → ZMod N) → ({ b : β // P b } → ZMod N) :=
    fun a b => a (Classical.choose (Finset.mem_image.mp ((hPiff b.1).mp b.2)))
  symm
  refine Finset.sum_bij (fun a _ => lift a) (fun _ _ => Finset.mem_univ _)
    (fun a₁ _ a₂ _ hEq => funext fun x => by
      have hPx : P (emb x) := (hPiff (emb x)).mpr (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
      have h := congrFun hEq ⟨emb x, hPx⟩
      dsimp only [lift] at h
      rwa [hInj (Classical.choose_spec (Finset.mem_image.mp ((hPiff (emb x)).mp hPx))).2] at h)
    (fun b _ => ⟨fun x => b ⟨emb x, (hPiff (emb x)).mpr (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)⟩,
      Finset.mem_univ _, funext fun ⟨y, hy⟩ => by
        dsimp only [lift]; congr 1
        exact Subtype.ext (Classical.choose_spec (Finset.mem_image.mp ((hPiff y).mp hy))).2⟩)
    (fun _ _ => rfl)

/-- **Cold-BC Box-Volume Antitonicity (`∀ N ≥ 1`, `∀ β > 0`):**
Enlarging the cold box `[lo₁, lo₁ + L₁] ⊆ [lo₂, lo₂ + L₂]` monotonically **decreases**
`znColdRectBulkExpect` (by `ℤ_N` Ginibre pinning of all outer cold-interior links to `0`). -/
theorem znColdRectBulkExpect_antitone_box {lo₁ lo₂ : SiteZ4U1} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLeU1 lo₁ L₁ lo₂ L₂) (N : ℕ) [NeZero N] {v₀ : SiteZ4U1} {q : ℤ} {R T : ℕ}
    (hIn1 : RectInColdBoxU1 lo₁ L₁ v₀ R T) {β : ℝ} (hβ : 0 < β) :
    znColdRectBulkExpect lo₂ L₂ N v₀ q R T β ≤ znColdRectBulkExpect lo₁ L₁ N v₀ q R T β := by
  have hIn2 : RectInColdBoxU1 lo₂ L₂ v₀ R T := rectInColdBoxU1_mono h12 hIn1
  let s : Fin 4 → ℕ := fun μ => (lo₁ μ - lo₂ μ).toNat
  have hs : ∀ μ, s μ + boxDualL L₁ μ ≤ boxDualL L₂ μ := fun μ => by
    have := h12 μ; dsimp only [s, boxDualL]; omega
  let emb1 : ColdIntCell L₁ 1 → ColdIntCell L₂ 1 := fun e =>
    ⟨embBoxCellShift s hs e.1, fun α hα => by
      have hB := e.2 α hα; have hL := h12 α; dsimp only [embBoxCellShift, s] at hB ⊢; omega⟩
  have hInj1 : Function.Injective emb1 := fun a b h =>
    Subtype.ext (embBoxCellShift_injective s hs (congrArg Subtype.val h))
  let emb2 : ColdIntCell L₁ 2 → ColdIntCell L₂ 2 := fun p =>
    ⟨embBoxCellShift s hs p.1, fun α hα => by
      have hB := p.2 α hα; have hL := h12 α; dsimp only [embBoxCellShift, s] at hB ⊢; omega⟩
  have hInj2 : Function.Injective emb2 := fun a b h =>
    Subtype.ext (embBoxCellShift_injective s hs (congrArg Subtype.val h))
  let P1 : ColdIntCell L₂ 1 → Prop := fun e => e ∈ Finset.univ.image emb1
  let : DecidablePred P1 := fun e => Finset.decidableMem e (Finset.univ.image emb1)
  let : DecidableEq { e : ColdIntCell L₂ 1 // P1 e } := Subtype.instDecidableEq
  let : Fintype { e : ColdIntCell L₂ 1 // P1 e } := Subtype.fintype P1
  let : Fintype ({ e : ColdIntCell L₂ 1 // P1 e } → ZMod N) := Pi.instFintype
  have hInc : ∀ (B₁ : ColdIntCell L₁ 1 → ZMod N) (e : BoxCell (boxDualL L₂) 1),
      extendColdZero (ZMod N) L₂
        (fun e' => if h : P1 e' then B₁ (Classical.choose (Finset.mem_image.mp h)) else 0) e =
        if h : e ∈ Finset.univ.image (fun e₁ : BoxCell (boxDualL L₁) 1 => embBoxCellShift s hs e₁) then
          extendColdZero (ZMod N) L₁ B₁ (Classical.choose (Finset.mem_image.mp h))
        else 0 := fun B₁ e => by
    dsimp only [extendColdZero]
    by_cases hIn : IsColdIntCell L₂ e
    · rw [dif_pos hIn]
      by_cases hP : P1 ⟨e, hIn⟩
      · rw [dif_pos hP]
        let e₁ : ColdIntCell L₁ 1 := Classical.choose (Finset.mem_image.mp hP)
        have he₁ : emb1 e₁ = ⟨e, hIn⟩ := (Classical.choose_spec (Finset.mem_image.mp hP)).2
        have hIm : e ∈ Finset.univ.image (fun e' : BoxCell (boxDualL L₁) 1 => embBoxCellShift s hs e') :=
          Finset.mem_image.mpr ⟨e₁.1, Finset.mem_univ _, congrArg Subtype.val he₁⟩
        rw [dif_pos hIm]
        have hCh : Classical.choose (Finset.mem_image.mp hIm) = e₁.1 :=
          embBoxCellShift_injective s hs ((Classical.choose_spec (Finset.mem_image.mp hIm)).2.trans (congrArg Subtype.val he₁).symm)
        rw [hCh, dif_pos e₁.2]
      · rw [dif_neg hP]
        by_cases hIm : e ∈ Finset.univ.image (fun e' : BoxCell (boxDualL L₁) 1 => embBoxCellShift s hs e')
        · rw [dif_pos hIm]
          let e' := Classical.choose (Finset.mem_image.mp hIm)
          have he' : embBoxCellShift s hs e' = e := (Classical.choose_spec (Finset.mem_image.mp hIm)).2
          by_cases hInt1 : IsColdIntCell L₁ e'
          · exact absurd (Finset.mem_image.mpr ⟨⟨e', hInt1⟩, Finset.mem_univ _, Subtype.ext he'⟩) hP
          · rw [dif_neg hInt1]
        · rw [dif_neg hIm]
    · rw [dif_neg hIn]
      by_cases hIm : e ∈ Finset.univ.image (fun e' : BoxCell (boxDualL L₁) 1 => embBoxCellShift s hs e')
      · rw [dif_pos hIm]
        let e' := Classical.choose (Finset.mem_image.mp hIm)
        have he' : embBoxCellShift s hs e' = e := (Classical.choose_spec (Finset.mem_image.mp hIm)).2
        by_cases hInt1 : IsColdIntCell L₁ e'
        · exact absurd (he' ▸ (emb1 ⟨e', hInt1⟩).2) hIn
        · rw [dif_neg hInt1]
      · rw [dif_neg hIm]
  -- Define Ginibre weight on `U1Torus (ColdIntCell L₂ 1)`
  let inc2 : ColdIntCell L₂ 2 → ColdIntCell L₂ 1 → ℤ := fun p e => plaqInc (boxDualL L₂) p.1 e.1
  let W₂ : U1Torus (ColdIntCell L₂ 1) → ℝ := fun θ =>
    ∏ p : ColdIntCell L₂ 2, villainWeightU1 β (linearU1Hom (inc2 p) θ)
  have hW₂ : IsGinibreWeight W₂ :=
    isGinibreWeight_finset_prod Finset.univ _ fun p _ =>
      isGinibreWeight_villainWeightU1_comp hβ (linearU1Hom (inc2 p)) (continuous_linearU1Hom _)
  have hW₂zn : ∀ B : ColdIntCell L₂ 1 → ZMod N,
      W₂ (fun e => znToU1 N (B e)) = znColdDualWeight L₂ N β B := fun B => by
    unfold W₂ znColdDualWeight
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← villainWeightU1_znToU1]; congr 1
    rw [boxPlaqAngle_znToU1 (boxDualL L₂) N (extendColdZero (ZMod N) L₂ B) p.1 |>.symm, boxPlaqAngle_eq_linearU1Hom]
    unfold linearU1Hom; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← Fintype.sum_subtype_add_sum_subtype (IsColdIntCell L₂)
      (fun e : BoxCell (boxDualL L₂) 1 => plaqInc (boxDualL L₂) p.1 e • znToU1 N (extendColdZero (ZMod N) L₂ B e))]
    have hOut : (∑ e : { e : BoxCell (boxDualL L₂) 1 // ¬ IsColdIntCell L₂ e },
        plaqInc (boxDualL L₂) p.1 e.1 • znToU1 N (extendColdZero (ZMod N) L₂ B e.1)) = 0 :=
      Finset.sum_eq_zero fun e _ => by simp [extendColdZero, e.2]
    rw [hOut, add_zero]
    exact Finset.sum_congr rfl fun e _ => by simp [inc2, extendColdZero, e.2]
  let x₁ : Fin 4 → ℕ := fun μ => (v₀ μ - lo₁ μ).toNat
  let x₂ : Fin 4 → ℕ := fun μ => (v₀ μ - lo₂ μ).toNat
  have hxEq : ∀ μ, x₂ μ = s μ + x₁ μ := fun μ => by
    have hB := (rectInColdBoxU1_to_rectInBoxDual hIn1).2.2 μ; have hL := h12 μ; dsimp only [x₁, x₂, s]; omega
  let J₁ : ColdIntCell L₁ 1 → ZMod N := fun e => znRectLoopCurrent (boxDualL L₁) N x₁ q R T e.1
  let J₂ : ColdIntCell L₂ 1 → ZMod N := fun e => znRectLoopCurrent (boxDualL L₂) N x₂ q R T e.1
  have hPin := znPinning_mono_pred N hW₂
    (fun B => by rw [hW₂zn]; exact znColdDualWeight_pos L₂ N hβ B)
    (isPosCos_u1TorusCos (fun e => (J₂ e).val)) P1
  have hLHS : znColdWilsonExpectRe L₂ N β J₂ =
      (∑ B : ColdIntCell L₂ 1 → ZMod N,
        u1TorusCos (fun e => (J₂ e).val) (fun e => znToU1 N (B e)) * W₂ (fun e => znToU1 N (B e))) /
      (∑ B : ColdIntCell L₂ 1 → ZMod N, W₂ (fun e => znToU1 N (B e))) := by
    unfold znColdWilsonExpectRe znColdWilsonExpect
    rw [Complex.div_ofReal_re, Complex.re_sum]
    exact div_sum_congr_fintype _ _ _ _
      (fun B => by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hW₂zn]
        rfl)
      (fun B => (hW₂zn B).symm)
  -- Identify the pinned RHS with `znColdWilsonExpectRe L₁ N β J₁`
  let c0 : ℝ := (znVillainWeight N β 0) ^ (Fintype.card (ColdIntCell L₂ 2) - Fintype.card (ColdIntCell L₁ 2))
  have hc0Pos : 0 < c0 := pow_pos (znVillainWeight_pos hβ 0) _
  have hZeroOutPlaq : ∀ (B₁ : ColdIntCell L₁ 1 → ZMod N) (q₂ : ColdIntCell L₂ 2),
      q₂ ∉ Finset.univ.image emb2 →
      bd (ZMod N) (boxDualL L₂) 1 (extendColdZero (ZMod N) L₂
        (fun e => if h : P1 e then B₁ (Classical.choose (Finset.mem_image.mp h)) else 0)) q₂.1 = 0 := by
    intro B₁ q₂ hq₂
    simp only [bd, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases hμ : μ ∈ q₂.1.1.1.1
    · rw [dif_pos hμ]
      have hNotP1 : ∀ (e : BoxCell (boxDualL L₂) 1),
          (e = boxFacePlus q₂.1 μ hμ ∨ e = boxFaceMinus q₂.1 μ hμ) →
          extendColdZero (ZMod N) L₂
            (fun e => if h : P1 e then B₁ (Classical.choose (Finset.mem_image.mp h)) else 0) e = 0 := fun e he => by
        unfold extendColdZero; split_ifs with heInt
        · dsimp only; split_ifs with heP
          · exfalso
            rcases Finset.mem_image.mp heP with ⟨e₁, _, he₁⟩
            -- `e = embBoxCellShift s hs e₁.1` with `e₁ ∈ ColdIntCell L₁ 1` implies `q₂ ∈ image emb2`!
            have hDirQ : q₂.1.1.1.1 = insert μ e₁.1.1.1.1 := by
              have hEqD : e.1.1.1 = q₂.1.1.1.1.erase μ := by rcases he with rfl | rfl <;> rfl
              have hE1 : e₁.1.1.1.1 = e.1.1.1 := congrArg (fun c : ColdIntCell L₂ 1 => c.1.1.1.1) he₁
              rw [hE1, hEqD, Finset.insert_erase hμ]
            have hμNot : μ ∉ e₁.1.1.1.1 := by
              have hEqD : e.1.1.1 = q₂.1.1.1.1.erase μ := by rcases he with rfl | rfl <;> rfl
              have hE1 : e₁.1.1.1.1 = e.1.1.1 := congrArg (fun c : ColdIntCell L₂ 1 => c.1.1.1.1) he₁
              rw [hE1, hEqD]; exact Finset.notMem_erase μ _
            have hCoord : ∀ ρ : Fin 4, s ρ ≤ (q₂.1.1.2 ρ).val ∧ (q₂.1.1.2 ρ).val < s ρ + boxDualL L₁ ρ := fun ρ => by
              have hE1ρ := congrArg (fun c : ColdIntCell L₂ 1 => (c.1.1.2 ρ).val) he₁
              dsimp only [emb1, embBoxCellShift] at hE1ρ
              by_cases hρμ : ρ = μ
              · subst hρμ
                have hBμ := e₁.2 ρ hμNot
                rcases he with rfl | rfl
                · simp only [boxFacePlus, boxStep_self] at hE1ρ; dsimp only [boxDualL]; omega
                · simp only [boxFaceMinus] at hE1ρ; dsimp only [boxDualL]; omega
              · have hStep : (e.1.2 ρ).val = (q₂.1.1.2 ρ).val := by
                  rcases he with rfl | rfl
                  · simp [boxFacePlus, boxStep_ne _ _ hρμ]
                  · rfl
                have hLt := (e₁.1.1.2 ρ).isLt; omega
            let q₁ : BoxCell (boxDualL L₁) 2 :=
              ⟨(q₂.1.1.1, fun ρ => ⟨(q₂.1.1.2 ρ).val - s ρ, by have := hCoord ρ; omega⟩),
                fun ρ hρ => by
                  have hE1ρ := congrArg (fun c : ColdIntCell L₂ 1 => (c.1.1.2 ρ).val) he₁
                  dsimp only [emb1, embBoxCellShift] at hE1ρ
                  by_cases hρμ : ρ = μ
                  · subst hρμ
                    have hBμ := e₁.2 ρ hμNot
                    rcases he with rfl | rfl
                    · simp only [boxFacePlus, boxStep_self] at hE1ρ; dsimp only [boxDualL]; omega
                    · simp only [boxFaceMinus] at hE1ρ; dsimp only [boxDualL]; omega
                  · have hρe : ρ ∈ e₁.1.1.1.1 := by
                      rw [hDirQ] at hρ; exact (Finset.mem_insert.mp hρ).resolve_left hρμ
                    have hBρ := e₁.1.2 ρ hρe
                    have hStep : (e.1.2 ρ).val = (q₂.1.1.2 ρ).val := by
                      rcases he with rfl | rfl
                      · simp [boxFacePlus, boxStep_ne _ _ hρμ]
                      · rfl
                    dsimp only; omega⟩
            have hIntQ1 : IsColdIntCell L₁ q₁ := fun α hα => by
              have hαe : α ∉ e₁.1.1.1.1 := fun h => hα (by rw [hDirQ]; exact Finset.mem_insert_of_mem h)
              have hαμ : α ≠ μ := fun h => hα (h ▸ hμ)
              have hBα := e₁.2 α hαe
              have hE1α := congrArg (fun c : ColdIntCell L₂ 1 => (c.1.1.2 α).val) he₁
              dsimp only [emb1, embBoxCellShift] at hE1α
              have hStep : (e.1.2 α).val = (q₂.1.1.2 α).val := by
                rcases he with rfl | rfl
                · simp [boxFacePlus, boxStep_ne _ _ hαμ]
                · rfl
              dsimp only [q₁]; omega
            refine hq₂ (Finset.mem_image.mpr ⟨⟨q₁, hIntQ1⟩, Finset.mem_univ _, Subtype.ext ?_⟩)
            refine boxCell_ext rfl fun ρ => ?_; dsimp only [emb2, embBoxCellShift, q₁]
            have := hCoord ρ; omega
          · rfl
        · rfl
      rw [hNotP1 _ (Or.inl rfl), hNotP1 _ (Or.inr rfl), sub_self, mul_zero]
    · rw [dif_neg hμ]
  have hWtPin : ∀ B₁ : ColdIntCell L₁ 1 → ZMod N,
      znColdDualWeight L₂ N β (fun e => if h : P1 e then B₁ (Classical.choose (Finset.mem_image.mp h)) else 0) =
        c0 * znColdDualWeight L₁ N β B₁ := fun B₁ => by
    let B₂ : ColdIntCell L₂ 1 → ZMod N := fun e =>
      if h : P1 e then B₁ (Classical.choose (Finset.mem_image.mp h)) else 0
    let S2 : Finset (ColdIntCell L₂ 2) := Finset.univ.image emb2
    have hCardS2 : S2.card = Fintype.card (ColdIntCell L₁ 2) := by
      rw [Finset.card_image_of_injective _ hInj2, Finset.card_univ]
    have hCardComp : (Finset.univ \ S2).card = Fintype.card (ColdIntCell L₂ 2) - Fintype.card (ColdIntCell L₁ 2) := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hCardS2]
    unfold znColdDualWeight
    rw [← Finset.prod_sdiff (Finset.subset_univ S2)]
    have hComp : (∏ q ∈ Finset.univ \ S2, znVillainWeight N β (bd (ZMod N) (boxDualL L₂) 1 (extendColdZero (ZMod N) L₂ B₂) q.1)) = c0 := by
      rw [show (∏ q ∈ Finset.univ \ S2, znVillainWeight N β (bd (ZMod N) (boxDualL L₂) 1 (extendColdZero (ZMod N) L₂ B₂) q.1)) =
          ∏ _q ∈ Finset.univ \ S2, znVillainWeight N β 0 from
        Finset.prod_congr rfl fun q hq => by rw [hZeroOutPlaq B₁ q (Finset.mem_sdiff.mp hq).2],
        Finset.prod_const, hCardComp]
    have hIn : (∏ q ∈ S2, znVillainWeight N β (bd (ZMod N) (boxDualL L₂) 1 (extendColdZero (ZMod N) L₂ B₂) q.1)) =
        ∏ q₁ : ColdIntCell L₁ 2, znVillainWeight N β (bd (ZMod N) (boxDualL L₁) 1 (extendColdZero (ZMod N) L₁ B₁) q₁.1) := by
      rw [Finset.prod_image (fun _ _ _ _ h => hInj2 h)]
      refine Finset.prod_congr rfl fun q₁ _ => congrArg (znVillainWeight N β) ?_
      change bd (ZMod N) (boxDualL L₂) 1 (extendColdZero (ZMod N) L₂ B₂) (embBoxCellShift s hs q₁.1) = _
      rw [bd_embBoxCellShift s hs N]
      refine congrArg (fun f => bd (ZMod N) (boxDualL L₁) 1 f q₁.1) (funext fun e₁ => ?_)
      rw [hInc B₁ (embBoxCellShift s hs e₁)]
      have hIm : embBoxCellShift s hs e₁ ∈ Finset.univ.image (fun e' : BoxCell (boxDualL L₁) 1 => embBoxCellShift s hs e') :=
        Finset.mem_image.mpr ⟨e₁, Finset.mem_univ _, rfl⟩
      rw [dif_pos hIm, embBoxCellShift_injective s hs (Classical.choose_spec (Finset.mem_image.mp hIm)).2]
    rw [hComp, hIn]
  have hLoopPin : ∀ B₁ : ColdIntCell L₁ 1 → ZMod N,
      u1TorusCos (fun e => (J₂ e).val) (fun e => znToU1 N (if h : P1 e then B₁ (Classical.choose (Finset.mem_image.mp h)) else 0)) =
        (∏ e₁ : ColdIntCell L₁ 1, znChar N (J₁ e₁) (B₁ e₁)).re := fun B₁ => by
    unfold u1TorusCos u1TorusChar; congr 1
    let S1 : Finset (ColdIntCell L₂ 1) := Finset.univ.image emb1
    rw [← Finset.prod_subset (Finset.subset_univ S1) fun e₂ _ hNot => by
      have hNotP : ¬ P1 e₂ := hNot
      simp only [dif_neg hNotP, map_zero]
      rw [show (0 : U1) = ((0 : ℝ) : U1) from rfl, u1Char_coe]; simp]
    rw [Finset.prod_image (fun _ _ _ _ h => hInj1 h)]
    refine Finset.prod_congr rfl fun e₁ _ => ?_
    have hP : P1 (emb1 e₁) := Finset.mem_image.mpr ⟨e₁, Finset.mem_univ _, rfl⟩
    dsimp only
    rw [dif_pos hP, hInj1 (Classical.choose_spec (Finset.mem_image.mp hP)).2]
    have hJ : J₂ (emb1 e₁) = J₁ e₁ := by
      have hV1 := rectInBoxU1_to_interiorValid (rectInColdBoxU1_to_rectInBoxDual hIn1)
      have hV2 := rectInBoxU1_to_interiorValid (rectInColdBoxU1_to_rectInBoxDual hIn2)
      dsimp only [J₁, J₂, znRectLoopCurrent, emb1]; congr 2
      rw [boxInteriorRectLoopCurrent_apply (boxDualL L₂) x₂ R T hV2,
        boxInteriorRectLoopCurrent_apply (boxDualL L₁) x₁ R T hV1]
      simp only [embBoxCellShift, hxEq 0, hxEq 1, hxEq 2, hxEq 3]
      by_cases h0 : e₁.1.1.1 = dir1 0
      · simp only [h0, ↓reduceIte]
        have c1 : (s 0 + x₁ 0 ≤ s 0 + (e₁.1.1.2 0).val ∧ s 0 + (e₁.1.1.2 0).val < s 0 + x₁ 0 + R ∧
            s 1 + (e₁.1.1.2 1).val = s 1 + x₁ 1 ∧ s 2 + (e₁.1.1.2 2).val = s 2 + x₁ 2 ∧ s 3 + (e₁.1.1.2 3).val = s 3 + x₁ 3) ↔
            (x₁ 0 ≤ (e₁.1.1.2 0).val ∧ (e₁.1.1.2 0).val < x₁ 0 + R ∧ (e₁.1.1.2 1).val = x₁ 1 ∧ (e₁.1.1.2 2).val = x₁ 2 ∧ (e₁.1.1.2 3).val = x₁ 3) := by omega
        have c2 : (s 0 + x₁ 0 ≤ s 0 + (e₁.1.1.2 0).val ∧ s 0 + (e₁.1.1.2 0).val < s 0 + x₁ 0 + R ∧
            s 1 + (e₁.1.1.2 1).val = s 1 + x₁ 1 ∧ s 2 + (e₁.1.1.2 2).val = s 2 + x₁ 2 ∧ s 3 + (e₁.1.1.2 3).val = s 3 + x₁ 3 + T) ↔
            (x₁ 0 ≤ (e₁.1.1.2 0).val ∧ (e₁.1.1.2 0).val < x₁ 0 + R ∧ (e₁.1.1.2 1).val = x₁ 1 ∧ (e₁.1.1.2 2).val = x₁ 2 ∧ (e₁.1.1.2 3).val = x₁ 3 + T) := by omega
        simp only [c1, c2]
      · simp only [h0, ↓reduceIte]
        by_cases h3 : e₁.1.1.1 = dir1 3
        · simp only [h3, ↓reduceIte]
          have c1 : (s 0 + (e₁.1.1.2 0).val = s 0 + x₁ 0 + R ∧ s 1 + (e₁.1.1.2 1).val = s 1 + x₁ 1 ∧
              s 2 + (e₁.1.1.2 2).val = s 2 + x₁ 2 ∧ s 3 + x₁ 3 ≤ s 3 + (e₁.1.1.2 3).val ∧ s 3 + (e₁.1.1.2 3).val < s 3 + x₁ 3 + T) ↔
              ((e₁.1.1.2 0).val = x₁ 0 + R ∧ (e₁.1.1.2 1).val = x₁ 1 ∧ (e₁.1.1.2 2).val = x₁ 2 ∧ x₁ 3 ≤ (e₁.1.1.2 3).val ∧ (e₁.1.1.2 3).val < x₁ 3 + T) := by omega
          have c2 : (s 0 + (e₁.1.1.2 0).val = s 0 + x₁ 0 ∧ s 1 + (e₁.1.1.2 1).val = s 1 + x₁ 1 ∧
              s 2 + (e₁.1.1.2 2).val = s 2 + x₁ 2 ∧ s 3 + x₁ 3 ≤ s 3 + (e₁.1.1.2 3).val ∧ s 3 + (e₁.1.1.2 3).val < s 3 + x₁ 3 + T) ↔
              ((e₁.1.1.2 0).val = x₁ 0 ∧ (e₁.1.1.2 1).val = x₁ 1 ∧ (e₁.1.1.2 2).val = x₁ 2 ∧ x₁ 3 ≤ (e₁.1.1.2 3).val ∧ (e₁.1.1.2 3).val < x₁ 3 + T) := by omega
          simp only [c1, c2]
        · simp [h3]
    rw [hJ]; rfl
  have hRHS : (∑ b : { e : ColdIntCell L₂ 1 // P1 e } → ZMod N,
        u1TorusCos (fun e => (J₂ e).val) (fun e => znToU1 N (if h : P1 e then b ⟨e, h⟩ else 0)) *
          W₂ (fun e => znToU1 N (if h : P1 e then b ⟨e, h⟩ else 0))) /
      (∑ b : { e : ColdIntCell L₂ 1 // P1 e } → ZMod N,
        W₂ (fun e => znToU1 N (if h : P1 e then b ⟨e, h⟩ else 0))) =
      znColdWilsonExpectRe L₁ N β J₁ := by
    have hNumEq : (∑ b : { e : ColdIntCell L₂ 1 // P1 e } → ZMod N,
        u1TorusCos (fun e => (J₂ e).val) (fun e => znToU1 N (if h : P1 e then b ⟨e, h⟩ else 0)) *
          W₂ (fun e => znToU1 N (if h : P1 e then b ⟨e, h⟩ else 0))) =
        c0 * ∑ B₁ : ColdIntCell L₁ 1 → ZMod N, (∏ e₁ : ColdIntCell L₁ 1, znChar N (J₁ e₁) (B₁ e₁)).re * znColdDualWeight L₁ N β B₁ := by
      rw [sum_pi_image_bij N emb1 hInj1 P1 (fun _ => Iff.rfl), Finset.mul_sum]
      refine Finset.sum_congr rfl fun B₁ _ => ?_
      rw [hLoopPin B₁, hW₂zn, hWtPin B₁]; ring
    have hDenEq : (∑ b : { e : ColdIntCell L₂ 1 // P1 e } → ZMod N,
        W₂ (fun e => znToU1 N (if h : P1 e then b ⟨e, h⟩ else 0))) =
        c0 * ∑ B₁ : ColdIntCell L₁ 1 → ZMod N, znColdDualWeight L₁ N β B₁ := by
      rw [sum_pi_image_bij N emb1 hInj1 P1 (fun _ => Iff.rfl), Finset.mul_sum]
      refine Finset.sum_congr rfl fun B₁ _ => ?_
      rw [hW₂zn, hWtPin B₁]
    rw [hNumEq, hDenEq, mul_div_mul_left _ _ hc0Pos.ne']
    unfold znColdWilsonExpectRe znColdWilsonExpect
    rw [Complex.div_ofReal_re, Complex.re_sum]
    exact div_sum_congr_fintype _ _ _ _
      (fun B₁ => by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero])
      (fun _ => rfl)
  unfold znColdRectBulkExpect; rw [if_pos hIn1, if_pos hIn2]
  rw [hLHS, ← hRHS]
  refine le_trans (le_of_eq (div_sum_congr_fintype _ _ _ _ (fun _ => rfl) (fun _ => rfl)))
    (hPin.trans (le_of_eq (div_sum_congr_fintype _ _ _ _ (fun _ => rfl) (fun _ => rfl))))

/-- **Infinite-volume `ℤ⁴` cold-BC `ℤ_N` Villain Wilson-loop expectation** (`∀ N ≥ 1, ∀ β > 0`). -/
def znColdBulkWilson (N : ℕ) [NeZero N] (β : ℝ) (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) : ℝ :=
  limUnder atTop (fun n : ℕ => znColdRectBulkExpect (centeredBoxLo n) (centeredBoxL n) N v₀ q R T β)

theorem tendsto_znColdRectBulk_centeredBox (N : ℕ) [NeZero N] (v₀ : SiteZ4U1) (q : ℤ)
    (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n => znColdRectBulkExpect (centeredBoxLo n) (centeredBoxL n) N v₀ q R T β)
      atTop (nhds (znColdBulkWilson N β v₀ q R T)) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (isExhaustionU1_centeredBox (fun μ => v₀ μ - 1) (fun μ => minBoxL R T μ + 1))
  let f : ℕ → ℝ := fun k =>
    znColdRectBulkExpect (centeredBoxLo (k + N₀)) (centeredBoxL (k + N₀)) N v₀ q R T β
  have hAnti : Antitone f := fun a b hab => by
    have hBox : BoxLeU1 (centeredBoxLo (a + N₀)) (centeredBoxL (a + N₀))
        (centeredBoxLo (b + N₀)) (centeredBoxL (b + N₀)) := fun μ => by
      simp only [centeredBoxLo, centeredBoxL, isoL]; omega
    exact znColdRectBulkExpect_antitone_box hBox N ⟨hR, hT, hN₀ (a + N₀) (by omega)⟩ hβ
  have hBdd : BddBelow (Set.range f) := ⟨0, by
    rintro _ ⟨k, rfl⟩
    have hInF := rectInColdBoxU1_to_rectInBoxDual ⟨hR, hT, hN₀ (k + N₀) (by omega)⟩
    have hLo := (u1VillainRectBulkExpect_bounds _ _ v₀ q R T hInF hβ).1
    have h1 := u1VillainRectBulkExpect_le_znFreeRectBulkExpect
      (centeredBoxLo (k + N₀)) (boxDualL (centeredBoxL (k + N₀))) N v₀ q R T hβ
    have h2 := znFreeRectBulkExpect_le_znColdRectBulkExpect (centeredBoxLo (k + N₀)) (centeredBoxL (k + N₀)) N v₀ q R T hβ
    linarith [Real.exp_pos (-(((q : ℝ) ^ 2 * ((R * T : ℕ) : ℝ)) / (2 * β)))]⟩
  have hLim : Tendsto (fun n => znColdRectBulkExpect (centeredBoxLo n) (centeredBoxL n) N v₀ q R T β)
      atTop (nhds (⨅ k, f k)) := (tendsto_add_atTop_iff_nat N₀).mp (tendsto_atTop_ciInf hAnti hBdd)
  rw [znColdBulkWilson, hLim.limUnder_eq]; exact hLim

theorem znColdBulkWilson_le_rect (lo : SiteZ4U1) (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) (hIn : RectInColdBoxU1 lo L v₀ R T) {β : ℝ} (hβ : 0 < β) :
    znColdBulkWilson N β v₀ q R T ≤ znColdRectBulkExpect lo L N v₀ q R T β := by
  refine le_of_tendsto (tendsto_znColdRectBulk_centeredBox N v₀ q R T hIn.1 hIn.2.1 hβ) ?_
  filter_upwards [isExhaustionU1_centeredBox lo L] with n hLe
  exact znColdRectBulkExpect_antitone_box hLe N hIn hβ

theorem tendsto_znColdRectBulk_arbitrary_exhaustion (N : ℕ) [NeZero N]
    (loSeq : ℕ → SiteZ4U1) (LSeq : ℕ → (Fin 4 → ℕ)) (hEx : IsExhaustionU1 loSeq LSeq)
    (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k => znColdRectBulkExpect (loSeq k) (LSeq k) N v₀ q R T β) atTop
      (nhds (znColdBulkWilson N β v₀ q R T)) := by
  have hLimC := tendsto_znColdRectBulk_centeredBox N v₀ q R T hR hT hβ
  rw [Metric.tendsto_atTop] at hLimC ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hLimC ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (isExhaustionU1_centeredBox (fun μ => v₀ μ - 1) (fun μ => minBoxL R T μ + 1))
  set n := max N₁ N₀
  have hInN : RectInColdBoxU1 (centeredBoxLo n) (centeredBoxL n) v₀ R T := ⟨hR, hT, hN₀ n (le_max_right _ _)⟩
  have hCloseN : |znColdRectBulkExpect (centeredBoxLo n) (centeredBoxL n) N v₀ q R T β -
      znColdBulkWilson N β v₀ q R T| < ε := by simpa [Real.dist_eq] using hN₁ n (le_max_left _ _)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hEx (centeredBoxLo n) (centeredBoxL n))
  refine ⟨K, fun k hk => ?_⟩
  have hLe1 := znColdRectBulkExpect_antitone_box (hK k hk) N hInN (q := q) hβ
  have hLe2 := znColdBulkWilson_le_rect (loSeq k) (LSeq k) N v₀ q R T (rectInColdBoxU1_mono (hK k hk) hInN) hβ
  rw [abs_lt] at hCloseN; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

theorem znColdBulkWilson_translation_invariant (N : ℕ) [NeZero N] (v₀ w : SiteZ4U1)
    (q : ℤ) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    znColdBulkWilson N β (shiftSite w v₀) q R T = znColdBulkWilson N β v₀ q R T := by
  have h1 := tendsto_znColdRectBulk_arbitrary_exhaustion N
    (fun n => shiftSite w (centeredBoxLo n)) centeredBoxL
    (isExhaustionU1_shiftedCenteredBox w) (shiftSite w v₀) q R T hR hT hβ
  have h2 := tendsto_znColdRectBulk_centeredBox N v₀ q R T hR hT hβ
  have hEq : (fun n => znColdRectBulkExpect (shiftSite w (centeredBoxLo n)) (centeredBoxL n) N (shiftSite w v₀) q R T β) =
      (fun n => znColdRectBulkExpect (centeredBoxLo n) (centeredBoxL n) N v₀ q R T β) :=
    funext fun n => znColdRectBulkExpect_translate (centeredBoxLo n) (centeredBoxL n) N v₀ w q R T β
  rw [hEq] at h1; exact tendsto_nhds_unique h1 h2

theorem znColdBulkWilson_mono_beta (N : ℕ) [NeZero N] (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ)
    (hR : 1 ≤ R) (hT : 1 ≤ T) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) :
    znColdBulkWilson N β₁ v₀ q R T ≤ znColdBulkWilson N β₂ v₀ q R T :=
  le_of_tendsto_of_tendsto (tendsto_znColdRectBulk_centeredBox N v₀ q R T hR hT hβ₁)
    (tendsto_znColdRectBulk_centeredBox N v₀ q R T hR hT (lt_of_lt_of_le hβ₁ hLe))
    (Eventually.of_forall fun _ => znColdRectBulkExpect_mono_beta _ _ N v₀ q R T hβ₁ hLe)

/-- **Infinite-Volume Free ≤ Cold Ordering & Universal Bounds (`∀ N ≥ 1, ∀ β > 0`):**
`u1VillainBulkWilson β v₀ q R T ≤ znFreeBulkWilson N β v₀ q R T ≤ znColdBulkWilson N β v₀ q R T ≤ 1`. -/
theorem znFreeBulkWilson_le_znColdBulkWilson (N : ℕ) [NeZero N] (v₀ : SiteZ4U1)
    (q : ℤ) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    znFreeBulkWilson N β v₀ q R T ≤ znColdBulkWilson N β v₀ q R T ∧
    znColdBulkWilson N β v₀ q R T ≤ 1 := by
  have hExDual : IsExhaustionU1 centeredBoxLo (fun n => boxDualL (centeredBoxL n)) := fun lo L => by
    filter_upwards [isExhaustionU1_centeredBox lo L] with n hn μ
    have := hn μ; dsimp only [boxDualL]; omega
  refine ⟨le_of_tendsto_of_tendsto
      (tendsto_znFreeRectBulk_arbitrary_exhaustion N centeredBoxLo (fun n => boxDualL (centeredBoxL n)) hExDual v₀ q R T hR hT hβ)
      (tendsto_znColdRectBulk_centeredBox N v₀ q R T hR hT hβ)
      (Eventually.of_forall fun n => znFreeRectBulkExpect_le_znColdRectBulkExpect (centeredBoxLo n) (centeredBoxL n) N v₀ q R T hβ),
    le_of_tendsto (tendsto_znColdRectBulk_centeredBox N v₀ q R T hR hT hβ)
      (Eventually.of_forall fun _ => znColdRectBulkExpect_le_one _ _ N v₀ q R T hβ)⟩

end ColdBulkLimit


end
end SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality
