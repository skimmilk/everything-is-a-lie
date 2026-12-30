/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Deconfinement.VillainMonotonicity
import SymmetryPhysics.LatticeGauge.U1Deconfinement.InteriorAreaLaw

/-!
# Volume Monotonicity & Unconditional `ℤ⁴` Infinite-Volume Limit for 4D `U(1)` Villain LGT

Establishes full box-volume monotonicity and the unconditional infinite-volume `ℤ⁴` Wilson-loop
limit for 4D compact `U(1)` Villain lattice gauge theory for **EVERY `β > 0`**:

1. **Box-Volume Monotonicity** (`u1VillainRectBulkExpect_mono_box`):
   For any finite boxes `[lo₁, lo₁ + L₁] ⊆ [lo₂, lo₂ + L₂]` in `ℤ⁴` containing `(v₀, R, T)` and
   every `β > 0`, `q : ℤ`,
   `u1VillainRectBulkExpect lo₁ L₁ v₀ q R T β ≤ u1VillainRectBulkExpect lo₂ L₂ v₀ q R T β`.
2. **Universal Finite- and Infinite-Volume Bounds** (`u1VillainRectBulkExpect_bounds`,
   `u1VillainBulkWilson_bounds`):
   `exp(-(q² R T) / (2 β)) ≤ u1VillainBulkWilson β v₀ q R T ≤ 1` for EVERY `β > 0`, `q : ℤ`,
   `1 ≤ R, T`.
3. **Unconditional Infinite-Volume `ℤ⁴` Limit (`∀ β > 0`)**:
   - Convergence along centered cubes `[-n, n]⁴` (`tendsto_u1VillainRectBulk_centeredBox`);
   - Exhaustion independence along ANY growing finite-box exhaustion `IsExhaustionU1`
     (`tendsto_u1VillainRectBulk_arbitrary_exhaustion`);
   - Full `ℤ⁴` translation invariance (`u1VillainBulkWilson_translation_invariant`);
   - Coupling monotonicity in `β > 0` (`u1VillainBulkWilson_mono_beta`).
4. **Infinite-Volume Area Law & Perimeter Law** (`u1VillainBulkWilson_area_law`,
   `u1VillainBulkWilson_perimeter_law`):
   - Small `β` (`0 < β ≤ 1 / 210`, `q ≠ 0`): `0 < u1VillainBulkWilson β v₀ q R T ≤ exp(-(1 / (4 β)) R T)`.
   - Large `β` (`170 ≤ β`, all `q : ℤ`):
     `exp(-((1 / (2 β) + 1) q² · 108 · (2 R + 2 T))) ≤ u1VillainBulkWilson β v₀ q R T ≤ 1`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Deconfinement

open scoped Real BigOperators
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

/-! ### 1. `ℤ⁴` Box Geometry, Exhaustions & Finite-Box Expectation -/

section BoxGeometry

/-- Lattice site on `ℤ⁴`. -/
abbrev SiteZ4U1 := Fin 4 → ℤ

/-- Lattice translation `v ↦ w + v` on `ℤ⁴`. -/
def shiftSite (w v : SiteZ4U1) : SiteZ4U1 := fun μ => w μ + v μ

/-- Inclusion of finite 4D cubical boxes `[lo₁, lo₁ + L₁) ⊆ [lo₂, lo₂ + L₂)` in `ℤ⁴`. -/
def BoxLeU1 (lo₁ : SiteZ4U1) (L₁ : Fin 4 → ℕ) (lo₂ : SiteZ4U1) (L₂ : Fin 4 → ℕ) : Prop :=
  ∀ μ : Fin 4, lo₂ μ ≤ lo₁ μ ∧ lo₁ μ + (L₁ μ : ℤ) ≤ lo₂ μ + (L₂ μ : ℤ)

instance instDecidableBoxLeU1 (lo₁ : SiteZ4U1) (L₁ : Fin 4 → ℕ) (lo₂ : SiteZ4U1) (L₂ : Fin 4 → ℕ) :
    Decidable (BoxLeU1 lo₁ L₁ lo₂ L₂) :=
  Fintype.decidableForallFintype

lemma BoxLeU1.trans {lo₁ lo₂ lo₃ : SiteZ4U1} {L₁ L₂ L₃ : Fin 4 → ℕ}
    (h12 : BoxLeU1 lo₁ L₁ lo₂ L₂) (h23 : BoxLeU1 lo₂ L₂ lo₃ L₃) : BoxLeU1 lo₁ L₁ lo₃ L₃ :=
  fun μ => ⟨(h23 μ).1.trans (h12 μ).1, (h12 μ).2.trans (h23 μ).2⟩

/-- Containment of the `R × T` rectangle anchored at `v₀` in the `(0, 3)` plane inside `[lo, lo + L)`. -/
def RectInBoxU1 (lo : SiteZ4U1) (L : Fin 4 → ℕ) (v₀ : SiteZ4U1) (R T : ℕ) : Prop :=
  1 ≤ R ∧ 1 ≤ T ∧ BoxLeU1 v₀ (minBoxL R T) lo L

instance instDecidableRectInBoxU1 (lo : SiteZ4U1) (L : Fin 4 → ℕ) (v₀ : SiteZ4U1) (R T : ℕ) :
    Decidable (RectInBoxU1 lo L v₀ R T) :=
  inferInstanceAs (Decidable (1 ≤ R ∧ 1 ≤ T ∧ BoxLeU1 v₀ (minBoxL R T) lo L))

lemma rectInBoxU1_to_interiorValid {lo : SiteZ4U1} {L : Fin 4 → ℕ} {v₀ : SiteZ4U1} {R T : ℕ}
    (hIn : RectInBoxU1 lo L v₀ R T) :
    InteriorRectValid L (fun μ => (v₀ μ - lo μ).toNat) R T := by
  rcases hIn with ⟨hR, hT, hBox⟩
  have h0 := hBox 0; have h1 := hBox 1; have h2 := hBox 2; have h3 := hBox 3
  simp [minBoxL] at h0 h1 h2 h3
  exact ⟨hR, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hT, by dsimp only; omega⟩

lemma rectInBoxU1_mono {lo₁ lo₂ : SiteZ4U1} {L₁ L₂ : Fin 4 → ℕ} {v₀ : SiteZ4U1} {R T : ℕ}
    (h12 : BoxLeU1 lo₁ L₁ lo₂ L₂) (hIn : RectInBoxU1 lo₁ L₁ v₀ R T) :
    RectInBoxU1 lo₂ L₂ v₀ R T :=
  ⟨hIn.1, hIn.2.1, hIn.2.2.trans h12⟩

/-- Centered cube `[-n, n]⁴` with vertex count `2 n + 1` along each axis. -/
def centeredBoxLo (n : ℕ) : SiteZ4U1 := fun _ => -(n : ℤ)
def centeredBoxL (n : ℕ) : Fin 4 → ℕ := isoL (2 * n + 1)

/-- Growing finite-box exhaustion of `ℤ⁴`. -/
def IsExhaustionU1 (loSeq : ℕ → SiteZ4U1) (LSeq : ℕ → (Fin 4 → ℕ)) : Prop :=
  ∀ (lo : SiteZ4U1) (L : Fin 4 → ℕ), ∀ᶠ k in atTop, BoxLeU1 lo L (loSeq k) (LSeq k)

lemma isExhaustionU1_centeredBox : IsExhaustionU1 centeredBoxLo centeredBoxL := fun lo L => by
  let M : ℕ := (Finset.univ : Finset (Fin 4)).sup fun μ => max (-lo μ).toNat (lo μ + (L μ : ℤ)).toNat
  refine Filter.eventually_atTop.mpr ⟨M, fun n hn μ => ?_⟩
  have hle : max (-lo μ).toNat (lo μ + (L μ : ℤ)).toNat ≤ n :=
    (Finset.le_sup (f := fun μ : Fin 4 => max (-lo μ).toNat (lo μ + (L μ : ℤ)).toNat) (Finset.mem_univ μ)).trans hn
  simp only [centeredBoxLo, centeredBoxL, isoL]
  omega

lemma isExhaustionU1_shiftedCenteredBox (w : SiteZ4U1) :
    IsExhaustionU1 (fun n => shiftSite w (centeredBoxLo n)) centeredBoxL := fun lo L => by
  filter_upwards [isExhaustionU1_centeredBox (fun μ => lo μ - w μ) L] with n hn μ
  have hμ := hn μ; simp only [shiftSite] at hμ ⊢; omega

/-- Real part of the charge-`q` rectangular `R × T` Wilson-loop expectation at `v₀ ∈ ℤ⁴`
in the finite free-boundary box `[lo, lo + L)` (defaulting to `0` when the loop is not contained). -/
def u1VillainRectBulkExpect (lo : SiteZ4U1) (L : Fin 4 → ℕ) (v₀ : SiteZ4U1)
    (q : ℤ) (R T : ℕ) (β : ℝ) : ℝ :=
  if RectInBoxU1 lo L v₀ R T then
    (boxVillainWilsonExpect L β q (boxInteriorRectLoopCurrent L (fun μ => (v₀ μ - lo μ).toNat) R T)).re
  else 0

lemma u1VillainRectBulkExpect_translate (lo : SiteZ4U1) (L : Fin 4 → ℕ) (v₀ w : SiteZ4U1)
    (q : ℤ) (R T : ℕ) (β : ℝ) :
    u1VillainRectBulkExpect (shiftSite w lo) L (shiftSite w v₀) q R T β =
      u1VillainRectBulkExpect lo L v₀ q R T β := by
  have hIff : RectInBoxU1 (shiftSite w lo) L (shiftSite w v₀) R T ↔ RectInBoxU1 lo L v₀ R T := by
    unfold RectInBoxU1 BoxLeU1 shiftSite
    constructor <;> (rintro ⟨hR, hT, hB⟩; refine ⟨hR, hT, fun μ => ?_⟩; have := hB μ; omega)
  have hDiff : (fun μ => (shiftSite w v₀ μ - shiftSite w lo μ).toNat) = fun μ => (v₀ μ - lo μ).toNat :=
    funext fun μ => by simp [shiftSite]
  unfold u1VillainRectBulkExpect
  by_cases hIn : RectInBoxU1 lo L v₀ R T
  · rw [if_pos (hIff.mpr hIn), if_pos hIn, hDiff]
  · rw [if_neg (mt hIff.mp hIn), if_neg hIn]

lemma u1VillainRectBulkExpect_le_one (lo : SiteZ4U1) (L : Fin 4 → ℕ) (v₀ : SiteZ4U1)
    (q : ℤ) (R T : ℕ) {β : ℝ} (hβ : 0 < β) :
    u1VillainRectBulkExpect lo L v₀ q R T β ≤ 1 := by
  unfold u1VillainRectBulkExpect; split_ifs with hIn
  · have hV := rectInBoxU1_to_interiorValid hIn
    have : ∀ ν : Fin 4, NeZero (L ν) := fun ν => ⟨by
      rcases hV with ⟨_, h0, h1, h2, _, h3⟩
      match ν with | 0 => omega | 1 => omega | 2 => omega | 3 => omega⟩
    exact boxVillainWilsonExpect_re_le_one L hβ q _
  · exact zero_le_one

lemma u1VillainRectBulkExpect_mono_beta (lo : SiteZ4U1) (L : Fin 4 → ℕ) (v₀ : SiteZ4U1)
    (q : ℤ) (R T : ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) :
    u1VillainRectBulkExpect lo L v₀ q R T β₁ ≤ u1VillainRectBulkExpect lo L v₀ q R T β₂ := by
  unfold u1VillainRectBulkExpect; split_ifs
  · exact boxVillainWilsonExpect_mono_beta L hβ₁ hLe q _
  · exact le_rfl

end BoxGeometry

/-! ### 2. Box-Volume Monotonicity via Cell Embedding & Ginibre `G₂` -/

section VolumeMonotonicity

/-- Coordinate-shifted embedding `Λ_{L₁} ↪ Λ_{L₂}` for `s μ + L₁ μ ≤ L₂ μ`. -/
def embBoxCellShift {L₁ L₂ : Fin 4 → ℕ} (s : Fin 4 → ℕ) (hs : ∀ μ, s μ + L₁ μ ≤ L₂ μ) {k : ℕ}
    (c : BoxCell L₁ k) : BoxCell L₂ k :=
  ⟨(c.1.1, fun μ => ⟨s μ + (c.1.2 μ).val, by have := (c.1.2 μ).isLt; have := hs μ; omega⟩),
    fun μ hμ => by dsimp only; have := c.2 μ hμ; have := hs μ; omega⟩

lemma embBoxCellShift_injective {L₁ L₂ : Fin 4 → ℕ} (s : Fin 4 → ℕ) (hs : ∀ μ, s μ + L₁ μ ≤ L₂ μ)
    {k : ℕ} : Function.Injective (embBoxCellShift s hs (k := k)) := fun c₁ c₂ hEq => by
  refine boxCell_ext (congrArg (fun c : BoxCell L₂ k => c.1.1.1) hEq) fun μ => ?_
  have hv := congrArg (fun c : BoxCell L₂ k => (c.1.2 μ).val) hEq
  dsimp only [embBoxCellShift] at hv; omega

lemma boxPlaqAngle_embBoxCellShift {L₁ L₂ : Fin 4 → ℕ} (s : Fin 4 → ℕ) (hs : ∀ μ, s μ + L₁ μ ≤ L₂ μ)
    (A : BoxConfig4D L₂) (p : BoxCell L₁ 2) :
    boxPlaqAngle L₂ A (embBoxCellShift s hs p) = boxPlaqAngle L₁ (fun e => A (embBoxCellShift s hs e)) p := by
  unfold boxPlaqAngle; refine Finset.sum_congr rfl fun μ _ => ?_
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

/-- Integrating out link variables outside an embedded sub-box `Λ_{L₁} ↪ Λ_{L₂}` leaves any
`Λ_{L₁}`-local observable unchanged. -/
private lemma integral_restrict_embBoxCellShift {L₁ L₂ : Fin 4 → ℕ} (s : Fin 4 → ℕ)
    (hs : ∀ μ, s μ + L₁ μ ≤ L₂ μ) (F : BoxConfig4D L₁ → ℝ) (hF : Continuous F) :
    ∫ A : BoxConfig4D L₂, F (fun e => A (embBoxCellShift s hs e)) ∂(μBox4D L₂) =
      ∫ A₁ : BoxConfig4D L₁, F A₁ ∂(μBox4D L₁) := by
  let p : BoxCell L₂ 1 → Prop := fun e => e ∈ Set.range (embBoxCellShift s hs (k := 1))
  let _ : DecidablePred p := Classical.decPred p
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : BoxCell L₂ 1 => U1) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : BoxCell L₂ 1 => u1HaarMeasure) p
  let e1 : BoxCell L₁ 1 ≃ Subtype p := Equiv.ofInjective _ (embBoxCellShift_injective s hs (k := 1))
  let eqv1 : BoxConfig4D L₁ ≃ᵐ (Subtype p → U1) := MeasurableEquiv.piCongrLeft (fun _ => U1) e1
  have hmp1 : MeasurePreserving eqv1 (μBox4D L₁) (@Measure.pi (Subtype p) _ (Subtype.fintype p) _ fun _ => u1HaarMeasure) := by
    convert measurePreserving_piCongrLeft (fun _ => u1HaarMeasure) e1 using 1
    · rfl
    · congr 1; exact Subsingleton.elim _ _
  let G : (Subtype p → U1) → ℝ := fun u => F (fun e => u (e1 e))
  have hContG : Continuous G := hF.comp (continuous_pi fun e => continuous_apply (e1 e))
  have hEqFun : ∀ A : BoxConfig4D L₂, F (fun e => A (embBoxCellShift s hs e)) = G (eqv A).1 := fun A => rfl
  simp_rw [hEqFun]
  have h1 := (hmp.symm.integral_comp' (g := fun A => G (eqv A).1)).symm
  have h2 : ∫ z : (Subtype p → U1) × ({ e : BoxCell L₂ 1 // ¬ p e } → U1), G (eqv (eqv.symm z)).1
      ∂((@Measure.pi (Subtype p) _ (Subtype.fintype p) _ fun _ => u1HaarMeasure).prod
        (Measure.pi fun _ : { e : BoxCell L₂ 1 // ¬ p e } => u1HaarMeasure)) =
      ∫ u : Subtype p → U1, G u ∂(@Measure.pi (Subtype p) _ (Subtype.fintype p) _ fun _ => u1HaarMeasure) := by
    simp_rw [eqv.apply_symm_apply]
    rw [integral_prod (fun z : (Subtype p → U1) × ({ e : BoxCell L₂ 1 // ¬ p e } → U1) => G z.1)
      ((hContG.comp continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp_rw [integral_const, probReal_univ, one_smul]
  have h3 : ∫ u : Subtype p → U1, G u ∂(@Measure.pi (Subtype p) _ (Subtype.fintype p) _ fun _ => u1HaarMeasure) =
      ∫ A₁ : BoxConfig4D L₁, F A₁ ∂(μBox4D L₁) := by
    rw [← hmp1.integral_comp' (g := G)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A₁ => ?_)
    dsimp only [G, eqv1, MeasurableEquiv.piCongrLeft]; congr 1; ext e
    simp [Equiv.piCongrLeft]
  exact h1.trans (h2.trans h3)

/-- **Ginibre-`G₂` Box-Volume Monotonicity:** Enlarging the finite box `[lo₁, lo₁ + L₁) ⊆ [lo₂, lo₂ + L₂)`
monotonically increases `u1VillainRectBulkExpect` for EVERY `β > 0` and `q : ℤ`. -/
theorem u1VillainRectBulkExpect_mono_box {lo₁ lo₂ : SiteZ4U1} {L₁ L₂ : Fin 4 → ℕ}
    (h12 : BoxLeU1 lo₁ L₁ lo₂ L₂) {v₀ : SiteZ4U1} {q : ℤ} {R T : ℕ}
    (hIn1 : RectInBoxU1 lo₁ L₁ v₀ R T) {β : ℝ} (hβ : 0 < β) :
    u1VillainRectBulkExpect lo₁ L₁ v₀ q R T β ≤ u1VillainRectBulkExpect lo₂ L₂ v₀ q R T β := by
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
      · simp [h3]
  have hJout : ∀ e₂ : BoxCell L₂ 1, e₂ ∉ Set.range (embBoxCellShift s hs (k := 1)) → J₂ e₂ = 0 := fun e₂ hOut => by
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
    dsimp only [J₂] at hne; rw [boxInteriorRectLoopCurrent_apply L₂ x₂ R T hV2] at hne
    rcases hV1 with ⟨_, hRL1, h1L1, h2L1, _, hTL1⟩
    by_cases hd0 : e₂.1.1 = dir1 0
    · rw [if_pos hd0] at hne; split_ifs at hne with hc1 hc2
      · exact hmem (by rw [hxEq 0] at hc1; omega) (by rw [hxEq 1] at hc1; omega)
          (by rw [hxEq 2] at hc1; omega) (by rw [hxEq 3] at hc1; omega)
          fun μ hμ => by
            have hμ0 : μ = 0 := Finset.mem_singleton.mp (by rwa [congrArg Subtype.val hd0] at hμ)
            subst hμ0; rw [hxEq 0] at hc1; omega
      · exact hmem (by rw [hxEq 0] at hc2; omega) (by rw [hxEq 1] at hc2; omega)
          (by rw [hxEq 2] at hc2; omega) (by rw [hxEq 3] at hc2; omega)
          fun μ hμ => by
            have hμ0 : μ = 0 := Finset.mem_singleton.mp (by rwa [congrArg Subtype.val hd0] at hμ)
            subst hμ0; rw [hxEq 0] at hc2; omega
      · exact absurd rfl hne
    · rw [if_neg hd0] at hne
      by_cases hd3 : e₂.1.1 = dir1 3
      · rw [if_pos hd3] at hne; split_ifs at hne with hc1 hc2
        · exact hmem (by rw [hxEq 0] at hc1; omega) (by rw [hxEq 1] at hc1; omega)
            (by rw [hxEq 2] at hc1; omega) (by rw [hxEq 3] at hc1; omega)
            fun μ hμ => by
              have hμ3 : μ = 3 := Finset.mem_singleton.mp (by rwa [congrArg Subtype.val hd3] at hμ)
              subst hμ3; rw [hxEq 3] at hc1; omega
        · exact hmem (by rw [hxEq 0] at hc2; omega) (by rw [hxEq 1] at hc2; omega)
            (by rw [hxEq 2] at hc2; omega) (by rw [hxEq 3] at hc2; omega)
            fun μ hμ => by
              have hμ3 : μ = 3 := Finset.mem_singleton.mp (by rwa [congrArg Subtype.val hd3] at hμ)
              subst hμ3; rw [hxEq 3] at hc2; omega
        · exact absurd rfl hne
      · rw [if_neg hd3] at hne; exact absurd rfl hne
  let P₁ : Finset (BoxCell L₂ 2) := Finset.univ.image (embBoxCellShift s hs (k := 2))
  have hCosEq : ∀ A : BoxConfig4D L₂, u1TorusCos (fun e => q * J₂ e) A =
      u1TorusCos (fun e₁ => q * J₁ e₁) (fun e₁ => A (embBoxCellShift s hs e₁)) := fun A => by
    unfold u1TorusCos u1TorusChar; congr 1
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (embBoxCellShift s hs (k := 1))))
      (fun e₂ _ hNot => by
        have hOut : e₂ ∉ Set.range (embBoxCellShift s hs (k := 1)) := fun ⟨e₁, he⟩ =>
          hNot (Finset.mem_image.mpr ⟨e₁, Finset.mem_univ _, he⟩)
        dsimp only; rw [hJout e₂ hOut, mul_zero, u1Char_zero_charge]),
      Finset.prod_image (fun _ _ _ _ h => embBoxCellShift_injective s hs h)]
    exact Finset.prod_congr rfl fun e₁ _ => by dsimp only; rw [hJemb e₁]
  have hWtEq : ∀ A : BoxConfig4D L₂, boxVillainSubsetWeight L₂ P₁ β A =
      boxVillainSubsetWeight L₁ Finset.univ β (fun e₁ => A (embBoxCellShift s hs e₁)) := fun A => by
    unfold boxVillainSubsetWeight
    rw [Finset.prod_image (fun _ _ _ _ h => embBoxCellShift_injective s hs h)]
    exact Finset.prod_congr rfl fun p _ => by rw [boxPlaqAngle_embBoxCellShift]
  have hSubEq : boxVillainSubsetExpectRe L₂ P₁ β q J₂ = (boxVillainWilsonExpect L₁ β q J₁).re := by
    rw [← boxVillainSubsetExpectRe_univ L₁ hβ q J₁]
    unfold boxVillainSubsetExpectRe boxVillainSubsetZ
    simp_rw [hCosEq, hWtEq]
    rw [integral_restrict_embBoxCellShift s hs
        (fun A₁ => u1TorusCos (fun e₁ => q * J₁ e₁) A₁ * boxVillainSubsetWeight L₁ Finset.univ β A₁)
        ((continuous_u1TorusCos _).mul (continuous_boxVillainSubsetWeight L₁ Finset.univ hβ)),
      integral_restrict_embBoxCellShift s hs (boxVillainSubsetWeight L₁ Finset.univ β)
        (continuous_boxVillainSubsetWeight L₁ Finset.univ hβ)]
  unfold u1VillainRectBulkExpect
  rw [if_pos hIn1, if_pos hIn2, ← hSubEq, ← boxVillainSubsetExpectRe_univ L₂ hβ q J₂]
  exact boxVillainSubsetExpectRe_mono L₂ (Finset.subset_univ P₁) hβ q J₂

/-- Universal finite-box bounds `exp(-(q² R T)/(2β)) ≤ u1VillainRectBulkExpect ≤ 1`. -/
theorem u1VillainRectBulkExpect_bounds (lo : SiteZ4U1) (L : Fin 4 → ℕ) (v₀ : SiteZ4U1)
    (q : ℤ) (R T : ℕ) (hIn : RectInBoxU1 lo L v₀ R T) {β : ℝ} (hβ : 0 < β) :
    Real.exp (-(((q : ℝ) ^ 2 * ((R * T : ℕ) : ℝ)) / (2 * β))) ≤
      u1VillainRectBulkExpect lo L v₀ q R T β ∧
    u1VillainRectBulkExpect lo L v₀ q R T β ≤ 1 := by
  refine ⟨?_, u1VillainRectBulkExpect_le_one lo L v₀ q R T hβ⟩
  have hMinIn : RectInBoxU1 v₀ (minBoxL R T) v₀ R T := ⟨hIn.1, hIn.2.1, fun _ => ⟨le_rfl, le_rfl⟩⟩
  have hMono := u1VillainRectBulkExpect_mono_box hIn.2.2 hMinIn (q := q) hβ
  have hMinEq : u1VillainRectBulkExpect v₀ (minBoxL R T) v₀ q R T β =
      Real.exp (-(((q : ℝ) ^ 2 * ((R * T : ℕ) : ℝ)) / (2 * β))) := by
    unfold u1VillainRectBulkExpect; rw [if_pos hMinIn]
    simp only [sub_self, Int.toNat_zero]
    exact boxVillain_minimalBox_exact hβ q R T
  linarith

end VolumeMonotonicity

/-! ### 3. Infinite-Volume `ℤ⁴` Limit (`∀ β > 0`), Translation Invariance & Area/Perimeter Laws -/

section InfiniteVolumeLimit

/-- **Infinite-volume `ℤ⁴` compact `U(1)` Villain Wilson-loop expectation** for any `β > 0`,
anchor `v₀ ∈ ℤ⁴`, integer charge `q`, and rectangle `R × T`. -/
def u1VillainBulkWilson (β : ℝ) (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) : ℝ :=
  limUnder atTop (fun n : ℕ => u1VillainRectBulkExpect (centeredBoxLo n) (centeredBoxL n) v₀ q R T β)

/-- **Unconditional Bulk Convergence Along Centered Cubes (`∀ β > 0`):**
Monotonicity in box volume + upper bound `≤ 1` yields existence of `u1VillainBulkWilson β v₀ q R T`
for EVERY `β > 0`. -/
theorem tendsto_u1VillainRectBulk_centeredBox (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ)
    (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n => u1VillainRectBulkExpect (centeredBoxLo n) (centeredBoxL n) v₀ q R T β)
      atTop (nhds (u1VillainBulkWilson β v₀ q R T)) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (isExhaustionU1_centeredBox v₀ (minBoxL R T))
  let f : ℕ → ℝ := fun k =>
    u1VillainRectBulkExpect (centeredBoxLo (k + N₀)) (centeredBoxL (k + N₀)) v₀ q R T β
  have hMono : Monotone f := fun a b hab => by
    have hBox : BoxLeU1 (centeredBoxLo (a + N₀)) (centeredBoxL (a + N₀))
        (centeredBoxLo (b + N₀)) (centeredBoxL (b + N₀)) := fun μ => by
      simp only [centeredBoxLo, centeredBoxL, isoL]; omega
    exact u1VillainRectBulkExpect_mono_box hBox ⟨hR, hT, hN₀ (a + N₀) (by omega)⟩ hβ
  have hBdd : BddAbove (Set.range f) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact u1VillainRectBulkExpect_le_one _ _ _ _ _ _ hβ⟩
  have hLimShift : Tendsto f atTop (nhds (⨆ k, f k)) := tendsto_atTop_ciSup hMono hBdd
  have hLim : Tendsto (fun n => u1VillainRectBulkExpect (centeredBoxLo n) (centeredBoxL n) v₀ q R T β)
      atTop (nhds (⨆ k, f k)) := (tendsto_add_atTop_iff_nat N₀).mp hLimShift
  rw [u1VillainBulkWilson, hLim.limUnder_eq]; exact hLim

theorem u1VillainRectBulkExpect_le_bulk (lo : SiteZ4U1) (L : Fin 4 → ℕ) (v₀ : SiteZ4U1)
    (q : ℤ) (R T : ℕ) (hIn : RectInBoxU1 lo L v₀ R T) {β : ℝ} (hβ : 0 < β) :
    u1VillainRectBulkExpect lo L v₀ q R T β ≤ u1VillainBulkWilson β v₀ q R T := by
  have hLim := tendsto_u1VillainRectBulk_centeredBox v₀ q R T hIn.1 hIn.2.1 hβ
  have hEv : ∀ᶠ n in atTop, u1VillainRectBulkExpect lo L v₀ q R T β ≤
      u1VillainRectBulkExpect (centeredBoxLo n) (centeredBoxL n) v₀ q R T β := by
    filter_upwards [isExhaustionU1_centeredBox lo L] with n hLe
    exact u1VillainRectBulkExpect_mono_box hLe hIn hβ
  exact ge_of_tendsto hLim hEv

/-- **Unconditional Exhaustion Independence (`∀ β > 0`):** Along ANY growing finite-box exhaustion
`IsExhaustionU1` of `ℤ⁴`, `u1VillainRectBulkExpect` converges to the exact same bulk limit. -/
theorem tendsto_u1VillainRectBulk_arbitrary_exhaustion
    (loSeq : ℕ → SiteZ4U1) (LSeq : ℕ → (Fin 4 → ℕ)) (hEx : IsExhaustionU1 loSeq LSeq)
    (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k => u1VillainRectBulkExpect (loSeq k) (LSeq k) v₀ q R T β) atTop
      (nhds (u1VillainBulkWilson β v₀ q R T)) := by
  have hLimC := tendsto_u1VillainRectBulk_centeredBox v₀ q R T hR hT hβ
  rw [Metric.tendsto_atTop] at hLimC ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hLimC ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (isExhaustionU1_centeredBox v₀ (minBoxL R T))
  set n := max N₁ N₀
  have hInN : RectInBoxU1 (centeredBoxLo n) (centeredBoxL n) v₀ R T := ⟨hR, hT, hN₀ n (le_max_right _ _)⟩
  have hCloseN : |u1VillainRectBulkExpect (centeredBoxLo n) (centeredBoxL n) v₀ q R T β -
      u1VillainBulkWilson β v₀ q R T| < ε := by
    simpa [Real.dist_eq] using hN₁ n (le_max_left _ _)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hEx (centeredBoxLo n) (centeredBoxL n))
  refine ⟨K, fun k hk => ?_⟩
  have hLe1 := u1VillainRectBulkExpect_mono_box (hK k hk) hInN (q := q) hβ
  have hLe2 := u1VillainRectBulkExpect_le_bulk (loSeq k) (LSeq k) v₀ q R T (rectInBoxU1_mono (hK k hk) hInN) hβ
  rw [abs_lt] at hCloseN; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Full `ℤ⁴` Translation Invariance (`∀ β > 0`).** -/
theorem u1VillainBulkWilson_translation_invariant (v₀ w : SiteZ4U1) (q : ℤ) (R T : ℕ)
    (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    u1VillainBulkWilson β (shiftSite w v₀) q R T = u1VillainBulkWilson β v₀ q R T := by
  have h1 := tendsto_u1VillainRectBulk_arbitrary_exhaustion
    (fun n => shiftSite w (centeredBoxLo n)) centeredBoxL
    (isExhaustionU1_shiftedCenteredBox w) (shiftSite w v₀) q R T hR hT hβ
  have h2 := tendsto_u1VillainRectBulk_centeredBox v₀ q R T hR hT hβ
  have hEqFun : (fun n => u1VillainRectBulkExpect (shiftSite w (centeredBoxLo n)) (centeredBoxL n) (shiftSite w v₀) q R T β) =
      (fun n => u1VillainRectBulkExpect (centeredBoxLo n) (centeredBoxL n) v₀ q R T β) :=
    funext fun n => u1VillainRectBulkExpect_translate (centeredBoxLo n) (centeredBoxL n) v₀ w q R T β
  rw [hEqFun] at h1; exact tendsto_nhds_unique h1 h2

/-- **Coupling Monotonicity of the Infinite-Volume Limit (`∀ 0 < β₁ ≤ β₂`).** -/
theorem u1VillainBulkWilson_mono_beta (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ)
    (hR : 1 ≤ R) (hT : 1 ≤ T) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) :
    u1VillainBulkWilson β₁ v₀ q R T ≤ u1VillainBulkWilson β₂ v₀ q R T :=
  le_of_tendsto_of_tendsto (tendsto_u1VillainRectBulk_centeredBox v₀ q R T hR hT hβ₁)
    (tendsto_u1VillainRectBulk_centeredBox v₀ q R T hR hT (lt_of_lt_of_le hβ₁ hLe))
    (Eventually.of_forall fun _ => u1VillainRectBulkExpect_mono_beta _ _ v₀ q R T hβ₁ hLe)

/-- Universal infinite-volume bounds `exp(-(q² R T)/(2β)) ≤ u1VillainBulkWilson ≤ 1` (`∀ β > 0`). -/
theorem u1VillainBulkWilson_bounds (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ)
    (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    Real.exp (-(((q : ℝ) ^ 2 * ((R * T : ℕ) : ℝ)) / (2 * β))) ≤ u1VillainBulkWilson β v₀ q R T ∧
    u1VillainBulkWilson β v₀ q R T ≤ 1 := by
  have hLim := tendsto_u1VillainRectBulk_centeredBox v₀ q R T hR hT hβ
  have hLo : ∀ᶠ n in atTop, Real.exp (-(((q : ℝ) ^ 2 * ((R * T : ℕ) : ℝ)) / (2 * β))) ≤
      u1VillainRectBulkExpect (centeredBoxLo n) (centeredBoxL n) v₀ q R T β := by
    filter_upwards [isExhaustionU1_centeredBox v₀ (minBoxL R T)] with n hBox
    exact (u1VillainRectBulkExpect_bounds _ _ v₀ q R T ⟨hR, hT, hBox⟩ hβ).1
  exact ⟨ge_of_tendsto hLim hLo,
    le_of_tendsto hLim (Eventually.of_forall fun _ => u1VillainRectBulkExpect_le_one _ _ _ _ _ _ hβ)⟩

/-- **Infinite-Volume Small-`β` Area Law (`0 < β ≤ 1 / 210`, `q ≠ 0`).** -/
theorem u1VillainBulkWilson_area_law {β : ℝ} (hβ : 0 < β) (hSmall : β ≤ 1 / 210)
    (v₀ : SiteZ4U1) {q : ℤ} (hq : q ≠ 0) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) :
    0 < u1VillainBulkWilson β v₀ q R T ∧
    u1VillainBulkWilson β v₀ q R T ≤ Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)) := by
  refine ⟨lt_of_lt_of_le (Real.exp_pos _) (u1VillainBulkWilson_bounds v₀ q R T hR hT hβ).1, ?_⟩
  have hLim := tendsto_u1VillainRectBulk_centeredBox v₀ q R T hR hT hβ
  have hHi : ∀ᶠ n in atTop,
      u1VillainRectBulkExpect (centeredBoxLo n) (centeredBoxL n) v₀ q R T β ≤
        Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)) := by
    filter_upwards [isExhaustionU1_centeredBox v₀ (minBoxL R T)] with n hBox
    have hIn : RectInBoxU1 (centeredBoxLo n) (centeredBoxL n) v₀ R T := ⟨hR, hT, hBox⟩
    unfold u1VillainRectBulkExpect; rw [if_pos hIn]
    exact (boxVillain_interiorRect_area_law hβ hSmall hq _ _ R T (rectInBoxU1_to_interiorValid hIn)).2
  exact le_of_tendsto hLim hHi

/-- **Infinite-Volume Large-`β` Perimeter Law (`170 ≤ β`, all `q : ℤ`).** -/
theorem u1VillainBulkWilson_perimeter_law {β : ℝ} (hβ : 170 ≤ β)
    (v₀ : SiteZ4U1) (q : ℤ) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) :
    Real.exp (-((1 / (2 * β) + 1) * (q : ℝ) ^ 2 * 108 * (2 * (R : ℝ) + 2 * (T : ℝ)))) ≤
      u1VillainBulkWilson β v₀ q R T ∧
    u1VillainBulkWilson β v₀ q R T ≤ 1 := by
  have hβPos : 0 < β := by linarith
  refine ⟨?_, (u1VillainBulkWilson_bounds v₀ q R T hR hT hβPos).2⟩
  have hLim := tendsto_u1VillainRectBulk_centeredBox v₀ q R T hR hT hβPos
  have hLo : ∀ᶠ n in atTop,
      Real.exp (-((1 / (2 * β) + 1) * (q : ℝ) ^ 2 * 108 * (2 * (R : ℝ) + 2 * (T : ℝ)))) ≤
        u1VillainRectBulkExpect (centeredBoxLo n) (centeredBoxL n) v₀ q R T β := by
    filter_upwards [isExhaustionU1_centeredBox v₀ (minBoxL R T), Filter.eventually_ge_atTop 1] with n hBox hn1
    have hIn : RectInBoxU1 (centeredBoxLo n) (centeredBoxL n) v₀ R T := ⟨hR, hT, hBox⟩
    unfold u1VillainRectBulkExpect; rw [if_pos hIn]
    exact (boxVillain_interiorRect_perimeter_law hβ q (2 * n + 1) _ R T (by omega)
      (rectInBoxU1_to_interiorValid hIn)).1
  exact ge_of_tendsto hLim hLo

end InfiniteVolumeLimit

end
end SymmetryPhysics.LatticeGauge.U1Deconfinement
