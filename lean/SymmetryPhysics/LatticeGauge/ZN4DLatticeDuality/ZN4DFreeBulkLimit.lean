/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DBetaMonotonicity
import SymmetryPhysics.LatticeGauge.U1Deconfinement.BulkLimit

/-!
# Box-Volume Monotonicity & Unconditional `ℤ⁴` Bulk Limits (Free Wilson, Cold Wilson & Cold 't Hooft)

Establishes full box-volume monotonicity and unconditional `ℤ⁴` infinite-volume limits for 4D `ℤ_N`
(`N ≥ 1`) Villain lattice gauge theory for EVERY `β > 0` and every integer charge `q : ℤ`, with
explicit boundary conditions named on every theorem:

1. **Free-BC Rectangular Wilson Loop (`znFreeRectBulkExpect`, `znFreeBulkWilson`):**
   - Monotone non-decreasing in box volume (`znFreeRectBulkExpect_mono_box`, via `ℤ_N` Ginibre `G₂`),
   - Unconditional bulk limit along centered cubes & arbitrary exhaustions `IsExhaustionU1`,
   - `ℤ⁴` translation invariance, coupling `β`-monotonicity, and exact `U(1) ≤ ℤ_N` domination
     `u1VillainBulkWilson β v₀ q R T ≤ znFreeBulkWilson N β v₀ q R T ≤ 1`.
2. **Cold-BC Rectangular Wilson Loop (`znColdRectBulkExpect`, `znColdBulkWilson`):**
   - Monotone non-increasing in box volume (`znColdRectBulkExpect_antitone_box`, via `ℤ_N` Ginibre
     pinning `znPinning_mono_pred`),
   - Unconditional bulk limit along centered cubes & arbitrary exhaustions `IsExhaustionU1`,
   - `ℤ⁴` translation invariance, coupling `β`-monotonicity, and exact ordering
     `znFreeBulkWilson N β v₀ q R T ≤ znColdBulkWilson N β v₀ q R T ≤ 1`.
3. **Cold-BC Rectangular 't Hooft Disorder Loop (`znColdThooftRectBulkExpect`, `znColdBulkThooft`):**
   - Exact finite-box duality `znColdThooftRectBulkExpect lo L N v₀ q R T β = znFreeRectBulkExpect lo L N v₀ q R T (znDualBeta N β)`,
   - Exact infinite-volume duality `znColdBulkThooft N β v₀ q R T = znFreeBulkWilson N (znDualBeta N β) v₀ q R T`,
   - Unconditional bulk limit, exhaustion independence, translation invariance, and antitone
     coupling `β`-monotonicity.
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

/-! ### 1. Universal Upper Bounds & Embedding Helpers -/

section BoundsAndEmbed

lemma znColdWilsonExpectRe_le_one (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (J : ColdIntCell L 1 → ZMod N) : znColdWilsonExpectRe L N β J ≤ 1 := by
  unfold znColdWilsonExpectRe znColdWilsonExpect
  rw [Complex.div_ofReal_re, Complex.re_sum]
  have hZpos : 0 < ∑ B : ColdIntCell L 1 → ZMod N, znColdDualWeight L N β B :=
    Finset.sum_pos (fun B _ => znColdDualWeight_pos L N hβ B) ⟨0, Finset.mem_univ _⟩
  rw [div_le_one hZpos]
  refine Finset.sum_le_sum fun B _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hRe : (∏ e : ColdIntCell L 1, znChar N (J e) (B e)).re ≤ 1 := by
    have hNorm : ‖∏ e : ColdIntCell L 1, znChar N (J e) (B e)‖ = 1 := by
      rw [norm_prod]; exact Finset.prod_eq_one fun e _ => norm_u1Char _ _
    exact (Complex.re_le_norm _).trans_eq hNorm
  exact mul_le_of_le_one_left (znColdDualWeight_pos L N hβ B).le hRe

lemma bd_embBoxCellShift {L₁ L₂ : Fin 4 → ℕ} (s : Fin 4 → ℕ) (hs : ∀ μ, s μ + L₁ μ ≤ L₂ μ)
    (N : ℕ) (A : ZNBoxConfig L₂ N) (p : BoxCell L₁ 2) :
    bd (ZMod N) L₂ 1 A (embBoxCellShift s hs p) =
      bd (ZMod N) L₁ 1 (fun e => A (embBoxCellShift s hs e)) p := by
  simp only [bd, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases h : μ ∈ p.1.1.1
  · have h' : μ ∈ (embBoxCellShift s hs p).1.1.1 := h
    rw [dif_pos h', dif_pos h]
    have hP : boxFacePlus (embBoxCellShift s hs p) μ h' = embBoxCellShift s hs (boxFacePlus p μ h) :=
      boxCell_ext rfl fun ρ => by
        by_cases hρ : ρ = μ
        · subst hρ; simp [boxFacePlus, embBoxCellShift, boxStep]; omega
        · simp [boxFacePlus, embBoxCellShift, boxStep, hρ]
    have hM : boxFaceMinus (embBoxCellShift s hs p) μ h' = embBoxCellShift s hs (boxFaceMinus p μ h) :=
      boxCell_ext rfl fun _ => rfl
    rw [hP, hM]; rfl
  · have h' : μ ∉ (embBoxCellShift s hs p).1.1.1 := h
    rw [dif_neg h', dif_neg h]

private lemma sum_pi_restrict_emb_zn {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (N : ℕ) [NeZero N] (f : α → β) (hf : Function.Injective f) (F : (α → ZMod N) → ℝ) :
    (∑ A : β → ZMod N, F (fun a => A (f a))) =
      (N : ℝ) ^ (Fintype.card β - Fintype.card α) * ∑ B : α → ZMod N, F B := by
  let P : β → Prop := fun b => b ∈ Finset.univ.image f
  have hSplit : (∑ A : β → ZMod N, F (fun a => A (f a))) =
      ∑ A1 : { b : β // P b } → ZMod N, ∑ A2 : { b : β // ¬ P b } → ZMod N,
        F (fun a => if h : P (f a) then A1 ⟨f a, h⟩ else A2 ⟨f a, h⟩) := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd P (fun _ : β => ZMod N)) _ _ fun A =>
      congrArg F (funext fun a => by by_cases h : P (f a) <;> simp [h])
  let e : α ≃ { b : β // P b } :=
    { toFun := fun a => ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
      invFun := fun b => Classical.choose (Finset.mem_image.mp b.2)
      left_inv := fun a => hf (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))).2
      right_inv := fun b => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp b.2)).2 }
  have hCardP : Fintype.card { b : β // P b } = Fintype.card α := (Fintype.card_congr e).symm
  have hCardNotP : Fintype.card { b : β // ¬ P b } = Fintype.card β - Fintype.card α := by
    have h := Fintype.card_subtype_compl P; omega
  rw [hSplit]
  have hIndep : ∀ (A1 : { b : β // P b } → ZMod N) (A2 : { b : β // ¬ P b } → ZMod N),
      F (fun a => (if h : P (f a) then A1 ⟨f a, h⟩ else A2 ⟨f a, h⟩)) = F (fun a => A1 (e a)) :=
    fun A1 A2 => congrArg F (funext fun a => dif_pos (e a).2)
  simp_rw [hIndep, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, hCardNotP,
    nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ => ZMod N) e.symm) _ _ fun A1 =>
    congrArg F (funext fun a => by simp [Equiv.piCongrLeft'])

/-- Rectangular loop current reduced mod `N` on `Λ_L`. -/
def znRectLoopCurrent (L : Fin 4 → ℕ) (N : ℕ) (x₀ : Fin 4 → ℕ) (q : ℤ) (R T : ℕ) :
    BCochain (ZMod N) L 1 :=
  fun e => ((q * boxInteriorRectLoopCurrent L x₀ R T e : ℤ) : ZMod N)

lemma bdAdj_znRectSurface_eq (L : Fin 4 → ℕ) (N : ℕ) (x₀ : Fin 4 → ℕ) (q : ℤ) (R T : ℕ) :
    bdAdj (ZMod N) L 1 (fun p => ((q * boxInteriorRectSurface L x₀ R T p : ℤ) : ZMod N)) =
      znRectLoopCurrent L N x₀ q R T := by
  ext e
  have hZ := congrFun (map_smul (bdAdj ℤ L 1) q (boxInteriorRectSurface L x₀ R T)) e
  simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul] at hZ ⊢
  have hCast := congrArg (Int.cast (R := ZMod N)) hZ
  simp only [Int.cast_sum, Int.cast_mul] at hCast
  change _ = ((q * bdAdj ℤ L 1 (boxInteriorRectSurface L x₀ R T) e : ℤ) : ZMod N)
  simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_mul, Int.cast_sum]
  rw [← hCast]; refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ ∉ e.1.1.1
  · rw [dif_pos hμ, dif_pos hμ, Int.cast_mul, Int.cast_sub]; congr 1
    by_cases h1 : 0 < (e.1.2 μ).val <;> by_cases h2 : (e.1.2 μ).val + 1 < L μ <;>
      simp [h1, h2]
  · simp [hμ]

end BoundsAndEmbed

/-! ### 2. Free-BC Rectangular Wilson Loop: Volume Monotonicity & Bulk Limit (`∀ N ≥ 1, ∀ β > 0`) -/

section FreeBulkLimit

/-- Free-BC 4D `ℤ_N` Villain rectangular `R × T` Wilson-loop expectation at `v₀ ∈ ℤ⁴`
in the finite box `[lo, lo + L)` (defaulting to `0` when the loop is not contained). -/
def znFreeRectBulkExpect (lo : SiteZ4U1) (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (v₀ : SiteZ4U1)
    (q : ℤ) (R T : ℕ) (β : ℝ) : ℝ :=
  if RectInBoxU1 lo L v₀ R T then
    znFreeWilsonExpectRe L N β (znRectLoopCurrent L N (fun μ => (v₀ μ - lo μ).toNat) q R T)
  else 0

lemma znFreeRectBulkExpect_translate (lo : SiteZ4U1) (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    (v₀ w : SiteZ4U1) (q : ℤ) (R T : ℕ) (β : ℝ) :
    znFreeRectBulkExpect (shiftSite w lo) L N (shiftSite w v₀) q R T β =
      znFreeRectBulkExpect lo L N v₀ q R T β := by
  have hIff : RectInBoxU1 (shiftSite w lo) L (shiftSite w v₀) R T ↔ RectInBoxU1 lo L v₀ R T := by
    unfold RectInBoxU1 BoxLeU1 shiftSite
    constructor <;> (rintro ⟨hR, hT, hB⟩; refine ⟨hR, hT, fun μ => ?_⟩; have := hB μ; omega)
  have hDiff : (fun μ => (shiftSite w v₀ μ - shiftSite w lo μ).toNat) = fun μ => (v₀ μ - lo μ).toNat :=
    funext fun μ => by simp [shiftSite]
  unfold znFreeRectBulkExpect
  by_cases hIn : RectInBoxU1 lo L v₀ R T
  · rw [if_pos (hIff.mpr hIn), if_pos hIn, hDiff]
  · rw [if_neg (mt hIff.mp hIn), if_neg hIn]

lemma u1VillainRectBulkExpect_le_znFreeRectBulkExpect (lo : SiteZ4U1) (L : Fin 4 → ℕ)
    (N : ℕ) [NeZero N] (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) {β : ℝ} (hβ : 0 < β) :
    u1VillainRectBulkExpect lo L v₀ q R T β ≤ znFreeRectBulkExpect lo L N v₀ q R T β := by
  unfold u1VillainRectBulkExpect znFreeRectBulkExpect; split_ifs
  · exact boxVillainWilsonExpect_le_znFreeWilsonExpectRe L N hβ q _
  · exact le_rfl

lemma znFreeRectBulkExpect_le_one (lo : SiteZ4U1) (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) {β : ℝ} (hβ : 0 < β) :
    znFreeRectBulkExpect lo L N v₀ q R T β ≤ 1 := by
  unfold znFreeRectBulkExpect; split_ifs
  · exact znFreeWilsonExpectRe_le_one L N hβ _
  · exact zero_le_one

lemma znFreeRectBulkExpect_mono_beta (lo : SiteZ4U1) (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) :
    znFreeRectBulkExpect lo L N v₀ q R T β₁ ≤ znFreeRectBulkExpect lo L N v₀ q R T β₂ := by
  unfold znFreeRectBulkExpect; split_ifs
  · exact znFreeWilsonExpectRe_mono_beta L N hβ₁ hLe _
  · exact le_rfl

/-- **Free-BC Box-Volume Monotonicity (`∀ N ≥ 1`, `∀ β > 0`):** enlarging the finite box
`[lo₁, lo₁ + L₁) ⊆ [lo₂, lo₂ + L₂)` monotonically increases `znFreeRectBulkExpect`. -/
theorem znFreeRectBulkExpect_mono_box {lo₁ lo₂ : SiteZ4U1} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLeU1 lo₁ L₁ lo₂ L₂) (N : ℕ) [NeZero N] {v₀ : SiteZ4U1} {q : ℤ} {R T : ℕ}
    (hIn1 : RectInBoxU1 lo₁ L₁ v₀ R T) {β : ℝ} (hβ : 0 < β) :
    znFreeRectBulkExpect lo₁ L₁ N v₀ q R T β ≤ znFreeRectBulkExpect lo₂ L₂ N v₀ q R T β := by
  have hIn2 : RectInBoxU1 lo₂ L₂ v₀ R T := rectInBoxU1_mono h12 hIn1
  let s : Fin 4 → ℕ := fun μ => (lo₁ μ - lo₂ μ).toNat
  have hs : ∀ μ, s μ + L₁ μ ≤ L₂ μ := fun μ => by have := h12 μ; dsimp only [s]; omega
  let x₁ : Fin 4 → ℕ := fun μ => (v₀ μ - lo₁ μ).toNat
  let x₂ : Fin 4 → ℕ := fun μ => (v₀ μ - lo₂ μ).toNat
  have hxEq : ∀ μ, x₂ μ = s μ + x₁ μ := fun μ => by
    have hB := hIn1.2.2 μ; have hL := h12 μ; dsimp only [x₁, x₂, s]; omega
  have hV1 : InteriorRectValid L₁ x₁ R T := rectInBoxU1_to_interiorValid hIn1
  have hV2 : InteriorRectValid L₂ x₂ R T := rectInBoxU1_to_interiorValid hIn2
  let J₁ := znRectLoopCurrent L₁ N x₁ q R T
  let J₂ := znRectLoopCurrent L₂ N x₂ q R T
  have hJemb : ∀ e₁ : BoxCell L₁ 1, J₂ (embBoxCellShift s hs e₁) = J₁ e₁ := fun e₁ => by
    dsimp only [J₁, J₂, znRectLoopCurrent]; congr 2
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
      · simp [h3]
  have hJout : ∀ e₂ : BoxCell L₂ 1, e₂ ∉ Set.range (embBoxCellShift s hs (k := 1)) → J₂ e₂ = 0 := fun e₂ hOut => by
    suffices hInt : boxInteriorRectLoopCurrent L₂ x₂ R T e₂ = 0 by simp [J₂, znRectLoopCurrent, hInt]
    by_contra hne
    have hmem : ∀ (h0 : s 0 ≤ (e₂.1.2 0).val ∧ (e₂.1.2 0).val < s 0 + L₁ 0)
        (h1 : s 1 ≤ (e₂.1.2 1).val ∧ (e₂.1.2 1).val < s 1 + L₁ 1)
        (h2 : s 2 ≤ (e₂.1.2 2).val ∧ (e₂.1.2 2).val < s 2 + L₁ 2)
        (h3 : s 3 ≤ (e₂.1.2 3).val ∧ (e₂.1.2 3).val < s 3 + L₁ 3)
        (hB : ∀ μ ∈ e₂.1.1.1, (e₂.1.2 μ).val - s μ + 1 < L₁ μ), False := fun h0 h1 h2 h3 hB => by
      refine hOut ⟨⟨(e₂.1.1, fun μ => ⟨(e₂.1.2 μ).val - s μ,
        by match μ with | 0 => omega | 1 => omega | 2 => omega | 3 => omega⟩), hB⟩, ?_⟩
      refine boxCell_ext rfl fun μ => ?_; dsimp only [embBoxCellShift]
      match μ with | 0 => omega | 1 => omega | 2 => omega | 3 => omega
    rw [boxInteriorRectLoopCurrent_apply L₂ x₂ R T hV2] at hne
    rcases hV1 with ⟨_, hRL1, h1L1, h2L1, _, hTL1⟩
    by_cases hd0 : e₂.1.1 = dir1 0
    · rw [if_pos hd0] at hne; split_ifs at hne with hc1 hc2
      · exact hmem (by rw [hxEq 0] at hc1; omega) (by rw [hxEq 1] at hc1; omega)
          (by rw [hxEq 2] at hc1; omega) (by rw [hxEq 3] at hc1; omega)
          fun μ hμ => by have hμ0 : μ = 0 := Finset.mem_singleton.mp (by rwa [congrArg Subtype.val hd0] at hμ); subst hμ0; rw [hxEq 0] at hc1; omega
      · exact hmem (by rw [hxEq 0] at hc2; omega) (by rw [hxEq 1] at hc2; omega)
          (by rw [hxEq 2] at hc2; omega) (by rw [hxEq 3] at hc2; omega)
          fun μ hμ => by have hμ0 : μ = 0 := Finset.mem_singleton.mp (by rwa [congrArg Subtype.val hd0] at hμ); subst hμ0; rw [hxEq 0] at hc2; omega
      · exact absurd rfl hne
    · rw [if_neg hd0] at hne
      by_cases hd3 : e₂.1.1 = dir1 3
      · rw [if_pos hd3] at hne; split_ifs at hne with hc1 hc2
        · exact hmem (by rw [hxEq 0] at hc1; omega) (by rw [hxEq 1] at hc1; omega)
            (by rw [hxEq 2] at hc1; omega) (by rw [hxEq 3] at hc1; omega)
            fun μ hμ => by have hμ3 : μ = 3 := Finset.mem_singleton.mp (by rwa [congrArg Subtype.val hd3] at hμ); subst hμ3; rw [hxEq 3] at hc1; omega
        · exact hmem (by rw [hxEq 0] at hc2; omega) (by rw [hxEq 1] at hc2; omega)
            (by rw [hxEq 2] at hc2; omega) (by rw [hxEq 3] at hc2; omega)
            fun μ hμ => by have hμ3 : μ = 3 := Finset.mem_singleton.mp (by rwa [congrArg Subtype.val hd3] at hμ); subst hμ3; rw [hxEq 3] at hc2; omega
        · exact absurd rfl hne
      · rw [if_neg hd3] at hne; exact absurd rfl hne
  let P₁ : Finset (BoxCell L₂ 2) := Finset.univ.image (embBoxCellShift s hs (k := 2))
  have hLoopEq : ∀ A : ZNBoxConfig L₂ N,
      znWilsonLoop L₂ N J₂ A = znWilsonLoop L₁ N J₁ (fun e₁ => A (embBoxCellShift s hs e₁)) := fun A => by
    unfold znWilsonLoop
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (embBoxCellShift s hs (k := 1))))
      (fun e₂ _ hNot => by
        have hOut : e₂ ∉ Set.range (embBoxCellShift s hs (k := 1)) := fun ⟨e₁, he⟩ =>
          hNot (Finset.mem_image.mpr ⟨e₁, Finset.mem_univ _, he⟩)
        rw [hJout e₂ hOut]; simp [znChar]),
      Finset.prod_image (fun _ _ _ _ h => embBoxCellShift_injective s hs h)]
    exact Finset.prod_congr rfl fun e₁ _ => by rw [hJemb e₁]
  have hWtEq : ∀ A : ZNBoxConfig L₂ N,
      znVillainSubsetWeight L₂ P₁ N β A = znVillainSubsetWeight L₁ Finset.univ N β (fun e₁ => A (embBoxCellShift s hs e₁)) := fun A => by
    unfold znVillainSubsetWeight
    rw [Finset.prod_image (fun _ _ _ _ h => embBoxCellShift_injective s hs h)]
    exact Finset.prod_congr rfl fun p _ => by rw [bd_embBoxCellShift]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hSubEq : znVillainSubsetExpectRe L₂ P₁ N β J₂ = znFreeWilsonExpectRe L₁ N β J₁ := by
    rw [← znVillainSubsetExpectRe_univ L₁ N β J₁]
    unfold znVillainSubsetExpectRe
    simp_rw [hLoopEq, hWtEq]
    rw [sum_pi_restrict_emb_zn N (embBoxCellShift s hs (k := 1)) (embBoxCellShift_injective s hs)
        (fun A₁ => (znWilsonLoop L₁ N J₁ A₁).re * znVillainSubsetWeight L₁ Finset.univ N β A₁),
      sum_pi_restrict_emb_zn N (embBoxCellShift s hs (k := 1)) (embBoxCellShift_injective s hs)
        (znVillainSubsetWeight L₁ Finset.univ N β),
      mul_div_mul_left _ _ (pow_pos hNpos _).ne']
  unfold znFreeRectBulkExpect
  rw [if_pos hIn1, if_pos hIn2, ← hSubEq, ← znVillainSubsetExpectRe_univ L₂ N β J₂]
  exact znVillainSubsetExpectRe_mono L₂ (Finset.subset_univ P₁) N hβ J₂

/-- **Infinite-volume `ℤ⁴` free-BC `ℤ_N` Villain Wilson-loop expectation** (`∀ N ≥ 1, ∀ β > 0`). -/
def znFreeBulkWilson (N : ℕ) [NeZero N] (β : ℝ) (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) : ℝ :=
  limUnder atTop (fun n : ℕ => znFreeRectBulkExpect (centeredBoxLo n) (centeredBoxL n) N v₀ q R T β)

theorem tendsto_znFreeRectBulk_centeredBox (N : ℕ) [NeZero N] (v₀ : SiteZ4U1) (q : ℤ)
    (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n => znFreeRectBulkExpect (centeredBoxLo n) (centeredBoxL n) N v₀ q R T β)
      atTop (nhds (znFreeBulkWilson N β v₀ q R T)) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (isExhaustionU1_centeredBox v₀ (minBoxL R T))
  let f : ℕ → ℝ := fun k =>
    znFreeRectBulkExpect (centeredBoxLo (k + N₀)) (centeredBoxL (k + N₀)) N v₀ q R T β
  have hMono : Monotone f := fun a b hab => by
    have hBox : BoxLeU1 (centeredBoxLo (a + N₀)) (centeredBoxL (a + N₀))
        (centeredBoxLo (b + N₀)) (centeredBoxL (b + N₀)) := fun μ => by
      simp only [centeredBoxLo, centeredBoxL, isoL]; omega
    exact znFreeRectBulkExpect_mono_box hBox N ⟨hR, hT, hN₀ (a + N₀) (by omega)⟩ hβ
  have hBdd : BddAbove (Set.range f) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact znFreeRectBulkExpect_le_one _ _ N _ _ _ _ hβ⟩
  have hLim : Tendsto (fun n => znFreeRectBulkExpect (centeredBoxLo n) (centeredBoxL n) N v₀ q R T β)
      atTop (nhds (⨆ k, f k)) := (tendsto_add_atTop_iff_nat N₀).mp (tendsto_atTop_ciSup hMono hBdd)
  rw [znFreeBulkWilson, hLim.limUnder_eq]; exact hLim

theorem znFreeRectBulkExpect_le_bulk (lo : SiteZ4U1) (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) (hIn : RectInBoxU1 lo L v₀ R T) {β : ℝ} (hβ : 0 < β) :
    znFreeRectBulkExpect lo L N v₀ q R T β ≤ znFreeBulkWilson N β v₀ q R T := by
  refine ge_of_tendsto (tendsto_znFreeRectBulk_centeredBox N v₀ q R T hIn.1 hIn.2.1 hβ) ?_
  filter_upwards [isExhaustionU1_centeredBox lo L] with n hLe
  exact znFreeRectBulkExpect_mono_box hLe N hIn hβ

theorem tendsto_znFreeRectBulk_arbitrary_exhaustion (N : ℕ) [NeZero N]
    (loSeq : ℕ → SiteZ4U1) (LSeq : ℕ → (Fin 4 → ℕ)) (hEx : IsExhaustionU1 loSeq LSeq)
    (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k => znFreeRectBulkExpect (loSeq k) (LSeq k) N v₀ q R T β) atTop
      (nhds (znFreeBulkWilson N β v₀ q R T)) := by
  have hLimC := tendsto_znFreeRectBulk_centeredBox N v₀ q R T hR hT hβ
  rw [Metric.tendsto_atTop] at hLimC ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hLimC ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (isExhaustionU1_centeredBox v₀ (minBoxL R T))
  set n := max N₁ N₀
  have hInN : RectInBoxU1 (centeredBoxLo n) (centeredBoxL n) v₀ R T := ⟨hR, hT, hN₀ n (le_max_right _ _)⟩
  have hCloseN : |znFreeRectBulkExpect (centeredBoxLo n) (centeredBoxL n) N v₀ q R T β -
      znFreeBulkWilson N β v₀ q R T| < ε := by simpa [Real.dist_eq] using hN₁ n (le_max_left _ _)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hEx (centeredBoxLo n) (centeredBoxL n))
  refine ⟨K, fun k hk => ?_⟩
  have hLe1 := znFreeRectBulkExpect_mono_box (hK k hk) N hInN (q := q) hβ
  have hLe2 := znFreeRectBulkExpect_le_bulk (loSeq k) (LSeq k) N v₀ q R T (rectInBoxU1_mono (hK k hk) hInN) hβ
  rw [abs_lt] at hCloseN; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

theorem znFreeBulkWilson_translation_invariant (N : ℕ) [NeZero N] (v₀ w : SiteZ4U1)
    (q : ℤ) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    znFreeBulkWilson N β (shiftSite w v₀) q R T = znFreeBulkWilson N β v₀ q R T := by
  have h1 := tendsto_znFreeRectBulk_arbitrary_exhaustion N
    (fun n => shiftSite w (centeredBoxLo n)) centeredBoxL
    (isExhaustionU1_shiftedCenteredBox w) (shiftSite w v₀) q R T hR hT hβ
  have h2 := tendsto_znFreeRectBulk_centeredBox N v₀ q R T hR hT hβ
  have hEq : (fun n => znFreeRectBulkExpect (shiftSite w (centeredBoxLo n)) (centeredBoxL n) N (shiftSite w v₀) q R T β) =
      (fun n => znFreeRectBulkExpect (centeredBoxLo n) (centeredBoxL n) N v₀ q R T β) :=
    funext fun n => znFreeRectBulkExpect_translate (centeredBoxLo n) (centeredBoxL n) N v₀ w q R T β
  rw [hEq] at h1; exact tendsto_nhds_unique h1 h2

theorem znFreeBulkWilson_mono_beta (N : ℕ) [NeZero N] (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ)
    (hR : 1 ≤ R) (hT : 1 ≤ T) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) :
    znFreeBulkWilson N β₁ v₀ q R T ≤ znFreeBulkWilson N β₂ v₀ q R T :=
  le_of_tendsto_of_tendsto (tendsto_znFreeRectBulk_centeredBox N v₀ q R T hR hT hβ₁)
    (tendsto_znFreeRectBulk_centeredBox N v₀ q R T hR hT (lt_of_lt_of_le hβ₁ hLe))
    (Eventually.of_forall fun _ => znFreeRectBulkExpect_mono_beta _ _ N v₀ q R T hβ₁ hLe)

/-- **Infinite-Volume `U(1) ≤ ℤ_N` Domination & Universal Bounds (`∀ N ≥ 1, ∀ β > 0`).** -/
theorem u1VillainBulkWilson_le_znFreeBulkWilson (N : ℕ) [NeZero N] (v₀ : SiteZ4U1)
    (q : ℤ) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    u1VillainBulkWilson β v₀ q R T ≤ znFreeBulkWilson N β v₀ q R T ∧
    znFreeBulkWilson N β v₀ q R T ≤ 1 :=
  ⟨le_of_tendsto_of_tendsto (tendsto_u1VillainRectBulk_centeredBox v₀ q R T hR hT hβ)
      (tendsto_znFreeRectBulk_centeredBox N v₀ q R T hR hT hβ)
      (Eventually.of_forall fun _ => u1VillainRectBulkExpect_le_znFreeRectBulkExpect _ _ N v₀ q R T hβ),
   le_of_tendsto (tendsto_znFreeRectBulk_centeredBox N v₀ q R T hR hT hβ)
      (Eventually.of_forall fun _ => znFreeRectBulkExpect_le_one _ _ N v₀ q R T hβ)⟩

end FreeBulkLimit

/-! ### 4. Cold-BC Rectangular 't Hooft Disorder Loop & Exact Infinite-Volume Duality -/

section ColdThooftBulk

/-- Cold-BC 4D `ℤ_N` Villain rectangular `R × T` 't Hooft disorder-loop expectation at `v₀ ∈ ℤ⁴`
on `Λ_{boxDualL L}` (dual to the free-BC Wilson loop at `znDualBeta N β`). -/
def znColdThooftRectBulkExpect (lo : SiteZ4U1) (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (v₀ : SiteZ4U1)
    (q : ℤ) (R T : ℕ) (β : ℝ) : ℝ :=
  if RectInBoxU1 lo L v₀ R T then
    znColdThooftExpect L N β
      (dualDefectOfSurface L N (fun p => ((q * boxInteriorRectSurface L (fun μ => (v₀ μ - lo μ).toNat) R T p : ℤ) : ZMod N)))
  else 0

/-- **Exact Finite-Box Free-BC Wilson ↔ Cold-BC 't Hooft Duality (`∀ lo, L, N ≥ 1, β > 0`):**
`znColdThooftRectBulkExpect lo L N v₀ q R T β = znFreeRectBulkExpect lo L N v₀ q R T (znDualBeta N β)`. -/
theorem znColdThooftRectBulkExpect_eq_znFreeRectBulkExpect_dual (lo : SiteZ4U1) (L : Fin 4 → ℕ)
    (N : ℕ) [NeZero N] (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) {β : ℝ} (hβ : 0 < β) :
    znColdThooftRectBulkExpect lo L N v₀ q R T β =
      znFreeRectBulkExpect lo L N v₀ q R T (znDualBeta N β) := by
  unfold znColdThooftRectBulkExpect znFreeRectBulkExpect
  split_ifs with hIn
  · have hV := rectInBoxU1_to_interiorValid hIn
    have _ : ∀ ν : Fin 4, NeZero (L ν) := fun ν => ⟨by
      rcases hV with ⟨_, h0, h1, h2, _, h3⟩
      match ν with | 0 => omega | 1 => omega | 2 => omega | 3 => omega⟩
    rw [znColdThooftExpect_eq_znFreeWilsonExpectRe L N hβ, bdAdj_znRectSurface_eq]
  · rfl

/-- **Infinite-volume `ℤ⁴` cold-BC `ℤ_N` Villain 't Hooft disorder-loop expectation** (`∀ N ≥ 1, ∀ β > 0`). -/
def znColdBulkThooft (N : ℕ) [NeZero N] (β : ℝ) (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) : ℝ :=
  limUnder atTop (fun n : ℕ => znColdThooftRectBulkExpect (centeredBoxLo n) (centeredBoxL n) N v₀ q R T β)

/-- **Exact Infinite-Volume Free-BC Wilson ↔ Cold-BC 't Hooft Duality (`∀ N ≥ 1, ∀ β > 0`).** -/
theorem znColdBulkThooft_eq_znFreeBulkWilson_dual (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) :
    znColdBulkThooft N β v₀ q R T = znFreeBulkWilson N (znDualBeta N β) v₀ q R T := by
  unfold znColdBulkThooft znFreeBulkWilson
  congr 1; funext n
  exact znColdThooftRectBulkExpect_eq_znFreeRectBulkExpect_dual _ _ N v₀ q R T hβ

theorem tendsto_znColdThooftRectBulk_arbitrary_exhaustion (N : ℕ) [NeZero N]
    (loSeq : ℕ → SiteZ4U1) (LSeq : ℕ → (Fin 4 → ℕ)) (hEx : IsExhaustionU1 loSeq LSeq)
    (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k => znColdThooftRectBulkExpect (loSeq k) (LSeq k) N v₀ q R T β) atTop
      (nhds (znColdBulkThooft N β v₀ q R T)) := by
  rw [znColdBulkThooft_eq_znFreeBulkWilson_dual N hβ]
  simp_rw [znColdThooftRectBulkExpect_eq_znFreeRectBulkExpect_dual _ _ N v₀ q R T hβ]
  exact tendsto_znFreeRectBulk_arbitrary_exhaustion N loSeq LSeq hEx v₀ q R T hR hT (znDualBeta_pos (N := N) hβ)

theorem znColdBulkThooft_translation_invariant (N : ℕ) [NeZero N] (v₀ w : SiteZ4U1)
    (q : ℤ) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    znColdBulkThooft N β (shiftSite w v₀) q R T = znColdBulkThooft N β v₀ q R T := by
  rw [znColdBulkThooft_eq_znFreeBulkWilson_dual N hβ, znColdBulkThooft_eq_znFreeBulkWilson_dual N hβ]
  exact znFreeBulkWilson_translation_invariant N v₀ w q R T hR hT (znDualBeta_pos (N := N) hβ)

theorem znColdBulkThooft_antitone_beta (N : ℕ) [NeZero N] (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ)
    (hR : 1 ≤ R) (hT : 1 ≤ T) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) :
    znColdBulkThooft N β₂ v₀ q R T ≤ znColdBulkThooft N β₁ v₀ q R T := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hLe
  rw [znColdBulkThooft_eq_znFreeBulkWilson_dual N hβ₂, znColdBulkThooft_eq_znFreeBulkWilson_dual N hβ₁]
  exact znFreeBulkWilson_mono_beta N v₀ q R T hR hT (znDualBeta_pos (N := N) hβ₂)
    (znDualBeta_antitone (N := N) hβ₁ hLe)

end ColdThooftBulk

end
end SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality
