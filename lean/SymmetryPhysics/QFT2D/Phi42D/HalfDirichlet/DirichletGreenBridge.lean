/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletHeatKernel
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeDirichletGreenImages

/-!
# Translation Bridge Between Centered and Corner-Anchored Rotated-Square Dirichlet Kernels

Identifies the centered rotated-square Dirichlet geometry and kernels (`dirSquare`,
`dirGreenKernel`, `dirWickShift` from `DirichletBase.lean` / `DirichletHeatKernel.lean`) with the
corner-anchored method-of-images rotated-square geometry and kernels (`rotSquare`,
`rotSquareDirichletGreen`, `rotSquareWickShift` from `LatticeDirichletGreenImages.lean`):

1. **Corner Translation (`dirSquareCorner`, `dirSquare_eq_rotSquare`):**
   `dirSquare θ a L = rotSquare θ (dirSquareCorner θ a L) L`, where
   `dirSquareCorner θ a L = a - rot2D θ (L / 2, L / 2)`.
2. **Exact Heat-Kernel Image Expansion:**
   expresses the rescaled 2D Dirichlet heat kernel as the exact method-of-images sum over `ImgIdx`.
3. **Exact Kernel and Wick-Shift Identifications (`dirWickShift_eq_rotSquareWickShift`,
   `dirGreenKernel_eq_rotSquareDirichletGreen`):**
   proves pointwise equality of the Dirichlet Green functions (`x ≠ y`) and the Half-Dirichlet
   Wick shifts (`x ∈ dirSquare θ a L`) for all `m > 0`, `θ : ℝ`, `a : ℝ × ℝ`, and `L > 0`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Set Topology

noncomputable section

/-! ### 1. Exact Geometric Identification `dirSquare θ a L = rotSquare θ c L` -/

/-- Bottom-left corner of the centered rotated square `dirSquare θ a L`:
`c = a - rot2D θ (L / 2, L / 2)`. -/
def dirSquareCorner (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) : ℝ × ℝ :=
  (a.1 - (rot2D θ (L / 2, L / 2)).1, a.2 - (rot2D θ (L / 2, L / 2)).2)

theorem euclidIsom_dirSquareCorner (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (u : ℝ × ℝ) :
    euclidIsom θ (dirSquareCorner θ a L) u = euclidIsom θ a (u.1 - L / 2, u.2 - L / 2) := by
  unfold euclidIsom dirSquareCorner rot2D; ext <;> dsimp only <;> ring

/-- **Exact Geometric Identification:** `dirSquare θ a L = rotSquare θ (dirSquareCorner θ a L) L`. -/
theorem dirSquare_eq_rotSquare (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) :
    dirSquare θ a L = rotSquare θ (dirSquareCorner θ a L) L := by
  ext x; constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z.1 + L / 2, z.2 + L / 2), ?_, ?_⟩
    · exact ⟨by linarith [hz.1.1], by linarith [hz.1.2], by linarith [hz.2.1], by linarith [hz.2.2]⟩
    · rw [euclidIsom_dirSquareCorner]; congr 1; ext <;> dsimp only <;> ring
  · rintro ⟨u, hu, rfl⟩
    rw [euclidIsom_dirSquareCorner]
    exact ⟨(u.1 - L / 2, u.2 - L / 2),
      ⟨⟨by linarith [hu.1], by linarith [hu.2.1]⟩, ⟨by linarith [hu.2.2.1], by linarith [hu.2.2.2]⟩⟩, rfl⟩

theorem dirSquareToUnit_eq_euclidIsomInv_div (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L) (x : ℝ × ℝ) :
    dirSquareToUnit θ a L x =
      ((euclidIsomInv θ (dirSquareCorner θ a L) x).1 / L,
        (euclidIsomInv θ (dirSquareCorner θ a L) x).2 / L) := by
  set u := euclidIsomInv θ (dirSquareCorner θ a L) x
  have hx : x = euclidIsom θ a (u.1 - L / 2, u.2 - L / 2) := by
    rw [← euclidIsom_dirSquareCorner, euclidIsom_euclidIsomInv]
  rw [hx]; unfold dirSquareToUnit; dsimp only
  have hsub : ((euclidIsom θ a (u.1 - L / 2, u.2 - L / 2)).1 - a.1,
      (euclidIsom θ a (u.1 - L / 2, u.2 - L / 2)).2 - a.2) = rot2D θ (u.1 - L / 2, u.2 - L / 2) := by
    unfold euclidIsom; ext <;> simp
  rw [hsub, rot2D_neg_rot2D]
  ext <;> dsimp only <;> field_simp [hL.ne'] <;> ring

/-! ### 2. Exact Heat-Kernel Image Expansion on `(0, L)²` -/

private lemma summable_freeHeat1D_img {t L : ℝ} (ht : 0 < t) (hL : 0 < L) (ε : Bool) (u v : ℝ) :
    Summable (fun n : ℤ => freeHeat1D t (u - imgPt1D L n ε v)) := by
  have ht4 : 0 < t / (4 * L ^ 2) := by positivity
  let s : ℝ := if ε then (u - v) / (2 * L) else (u + v) / (2 * L)
  have h1 := ((summable_exp_neg_sub_sq ht4 s).comp_injective neg_injective).mul_left (Real.sqrt (4 * Real.pi * t))⁻¹
  refine h1.congr fun n => ?_
  dsimp only [Function.comp_apply]; unfold freeHeat1D imgPt1D boolSign; congr 2
  cases ε
  · dsimp only [s]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; field_simp [hL.ne', ht.ne']; ring
  · dsimp only [s]; simp only [↓reduceIte]; push_cast; field_simp [hL.ne', ht.ne']; ring

private lemma dirHeatKernel1D_eq_tsum_img {t L : ℝ} (ht : 0 < t) (hL : 0 < L) (u v : ℝ) :
    dirHeatKernel1D (t / L ^ 2) (u / L) (v / L) =
      L * ∑' p : ℤ × Bool, boolSign p.2 * freeHeat1D t (u - imgPt1D L p.1 p.2 v) := by
  have hsq : Real.sqrt (4 * Real.pi * (t / L ^ 2 / 4)) = Real.sqrt (4 * Real.pi * t) / (2 * L) := by
    rw [show 4 * Real.pi * (t / L ^ 2 / 4) = (4 * Real.pi * t) / (2 * L) ^ 2 by field_simp [hL.ne']; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have hcoeff : (1 / 2 : ℝ) * (Real.sqrt (4 * Real.pi * (t / L ^ 2 / 4)))⁻¹ =
      L * (Real.sqrt (4 * Real.pi * t))⁻¹ := by
    rw [hsq, inv_div]; field_simp [hL.ne']
  have h4t : 4 * (t / L ^ 2 / 4) = t / L ^ 2 := by ring
  have hpos : (Real.sqrt (4 * Real.pi * t))⁻¹ *
      ∑' n : ℤ, Real.exp (-((n : ℝ) - (u / L - v / L) / 2) ^ 2 / (4 * (t / L ^ 2 / 4))) =
      ∑' n : ℤ, freeHeat1D t (u - imgPt1D L n true v) := by
    rw [← Equiv.tsum_eq (Equiv.neg ℤ), ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    unfold freeHeat1D imgPt1D boolSign; simp only [Equiv.neg_apply, ↓reduceIte, one_mul, Int.cast_neg, h4t]
    congr 2; rw [div_div_eq_mul_div, show -(-(n : ℝ) - (u / L - v / L) / 2) ^ 2 * L ^ 2 = -((u - (v - 2 * (n : ℝ) * L)) ^ 2) / 4 by
      field_simp [hL.ne']; ring]; ring
  have hneg : (Real.sqrt (4 * Real.pi * t))⁻¹ *
      ∑' n : ℤ, Real.exp (-((n : ℝ) - (u / L + v / L) / 2) ^ 2 / (4 * (t / L ^ 2 / 4))) =
      ∑' n : ℤ, freeHeat1D t (u - imgPt1D L n false v) := by
    rw [← Equiv.tsum_eq (Equiv.neg ℤ), ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    unfold freeHeat1D imgPt1D boolSign; simp only [Equiv.neg_apply, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, h4t]
    congr 2; rw [div_div_eq_mul_div, show -(-(n : ℝ) - (u / L + v / L) / 2) ^ 2 * L ^ 2 = -((u - (-1 * v - 2 * (n : ℝ) * L)) ^ 2) / 4 by
      field_simp [hL.ne']; ring]; ring
  have hsT := summable_freeHeat1D_img ht hL true u v
  have hsF := summable_freeHeat1D_img ht hL false u v
  let eB : ℤ ⊕ ℤ ≃ ℤ × Bool :=
    ⟨Sum.elim (fun n => (n, true)) (fun n => (n, false)),
     fun p => if p.2 then Sum.inl p.1 else Sum.inr p.1,
     fun s => by cases s <;> rfl,
     fun ⟨n, b⟩ => by cases b <;> rfl⟩
  have hprod : ∑' p : ℤ × Bool, boolSign p.2 * freeHeat1D t (u - imgPt1D L p.1 p.2 v) =
      (∑' n : ℤ, freeHeat1D t (u - imgPt1D L n true v)) -
        ∑' n : ℤ, freeHeat1D t (u - imgPt1D L n false v) := by
    let g : ℤ ⊕ ℤ → ℝ := fun s => boolSign (eB s).2 * freeHeat1D t (u - imgPt1D L (eB s).1 (eB s).2 v)
    rw [← eB.tsum_eq (fun p : ℤ × Bool => boolSign p.2 * freeHeat1D t (u - imgPt1D L p.1 p.2 v))]
    have h1 : Summable (g ∘ Sum.inl) := hsT.congr fun n => by simp [g, eB, boolSign]
    have h2 : Summable (g ∘ Sum.inr) := hsF.neg.congr fun n => by simp [g, eB, boolSign]
    change ∑' s : ℤ ⊕ ℤ, g s = _
    rw [h1.tsum_sum h2]
    have ht1 : (∑' n : ℤ, g (Sum.inl n)) = ∑' n : ℤ, freeHeat1D t (u - imgPt1D L n true v) :=
      tsum_congr fun _ => by simp [g, eB, boolSign]
    have ht2 : (∑' n : ℤ, g (Sum.inr n)) = -(∑' n : ℤ, freeHeat1D t (u - imgPt1D L n false v)) := by
      rw [← tsum_neg]; exact tsum_congr fun _ => by simp [g, eB, boolSign]
    rw [ht1, ht2, sub_eq_add_neg]
  unfold dirHeatKernel1D heatKernel1D
  set S1 := ∑' n : ℤ, Real.exp (-((n : ℝ) - (u / L - v / L) / 2) ^ 2 / (4 * (t / L ^ 2 / 4)))
  set S2 := ∑' n : ℤ, Real.exp (-((n : ℝ) - (u / L + v / L) / 2) ^ 2 / (4 * (t / L ^ 2 / 4)))
  calc (1 / 2 : ℝ) * ((Real.sqrt (4 * Real.pi * (t / L ^ 2 / 4)))⁻¹ * S1 -
        (Real.sqrt (4 * Real.pi * (t / L ^ 2 / 4)))⁻¹ * S2)
      = ((1 / 2 : ℝ) * (Real.sqrt (4 * Real.pi * (t / L ^ 2 / 4)))⁻¹) * (S1 - S2) := by ring
    _ = (L * (Real.sqrt (4 * Real.pi * t))⁻¹) * (S1 - S2) := by rw [hcoeff]
    _ = L * ((Real.sqrt (4 * Real.pi * t))⁻¹ * S1 - (Real.sqrt (4 * Real.pi * t))⁻¹ * S2) := by ring
    _ = L * ((∑' n : ℤ, freeHeat1D t (u - imgPt1D L n true v)) -
          ∑' n : ℤ, freeHeat1D t (u - imgPt1D L n false v)) := by rw [hpos, hneg]
    _ = _ := by rw [← hprod]

private lemma dirHeatKernel2D_eq_tsum_imgIdx {t L : ℝ} (ht : 0 < t) (hL : 0 < L) (u v : ℝ × ℝ) :
    (L ^ 2)⁻¹ * (dirHeatKernel1D (t / L ^ 2) (u.1 / L) (v.1 / L) *
      dirHeatKernel1D (t / L ^ 2) (u.2 / L) (v.2 / L)) =
      ∑' idx : ImgIdx, imgSign idx *
        (freeHeat1D t (u.1 - (imgPt L idx v).1) * freeHeat1D t (u.2 - (imgPt L idx v).2)) := by
  rw [dirHeatKernel1D_eq_tsum_img ht hL u.1 v.1, dirHeatKernel1D_eq_tsum_img ht hL u.2 v.2]
  have hcan : (L ^ 2)⁻¹ * (L * (∑' p : ℤ × Bool, boolSign p.2 * freeHeat1D t (u.1 - imgPt1D L p.1 p.2 v.1)) *
      (L * ∑' q : ℤ × Bool, boolSign q.2 * freeHeat1D t (u.2 - imgPt1D L q.1 q.2 v.2))) =
      (∑' p : ℤ × Bool, boolSign p.2 * freeHeat1D t (u.1 - imgPt1D L p.1 p.2 v.1)) *
      (∑' q : ℤ × Bool, boolSign q.2 * freeHeat1D t (u.2 - imgPt1D L q.1 q.2 v.2)) := by
    field_simp [hL.ne']
  rw [hcan]
  have hs1 : Summable (fun p : ℤ × Bool => ‖boolSign p.2 * freeHeat1D t (u.1 - imgPt1D L p.1 p.2 v.1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      (((summable_freeHeat1D_img ht hL true u.1 v.1).add (summable_freeHeat1D_img ht hL false u.1 v.1)).mul_of_nonneg
        (summable_of_hasFiniteSupport (Set.toFinite _)) (fun _ => by unfold freeHeat1D; positivity) (fun _ => zero_le_one))
    rw [Real.norm_eq_abs, abs_mul, show |boolSign p.2| = 1 by unfold boolSign; cases p.2 <;> simp, one_mul, mul_one,
      abs_of_nonneg (by unfold freeHeat1D; positivity)]
    cases p.2 <;> [exact le_add_of_nonneg_left (by unfold freeHeat1D; positivity);
      exact le_add_of_nonneg_right (by unfold freeHeat1D; positivity)]
  have hs2 : Summable (fun q : ℤ × Bool => ‖boolSign q.2 * freeHeat1D t (u.2 - imgPt1D L q.1 q.2 v.2)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
      (((summable_freeHeat1D_img ht hL true u.2 v.2).add (summable_freeHeat1D_img ht hL false u.2 v.2)).mul_of_nonneg
        (summable_of_hasFiniteSupport (Set.toFinite _)) (fun _ => by unfold freeHeat1D; positivity) (fun _ => zero_le_one))
    rw [Real.norm_eq_abs, abs_mul, show |boolSign q.2| = 1 by unfold boolSign; cases q.2 <;> simp, one_mul, mul_one,
      abs_of_nonneg (by unfold freeHeat1D; positivity)]
    cases q.2 <;> [exact le_add_of_nonneg_left (by unfold freeHeat1D; positivity);
      exact le_add_of_nonneg_right (by unfold freeHeat1D; positivity)]
  rw [tsum_mul_tsum_of_summable_norm hs1 hs2]
  let e : ImgIdx ≃ (ℤ × Bool) × (ℤ × Bool) :=
    ⟨fun idx => ((idx.1.1, idx.2.1), (idx.1.2, idx.2.2)),
     fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)),
     fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl⟩
  rw [← e.tsum_eq]
  refine tsum_congr fun idx => ?_
  dsimp only [e, Equiv.coe_fn_mk, imgSign, imgPt]; ring

private lemma integrableOn_freeHeat2D_of_ne {m : ℝ} (hm : 0 < m) {z : ℝ × ℝ} (hz : 0 < z.1 ^ 2 + z.2 ^ 2) :
    IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t) * freeHeat1D t z.1 * freeHeat1D t z.2) (Set.Ioi 0) volume := by
  have h1 := integrableOn_exp_mul_Ioi (by nlinarith [sq_pos_of_pos hm] : -(m ^ 2) < 0) 0
  refine (h1.const_mul (1 / (Real.pi * (z.1 ^ 2 + z.2 ^ 2)))).mono'
    (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
      ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv.mul
        (Real.continuous_exp.measurable.comp (measurable_const.div (measurable_const.mul measurable_id))))).mul
      ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv.mul
        (Real.continuous_exp.measurable.comp (measurable_const.div (measurable_const.mul measurable_id))))).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      have ht0 : 0 < t := ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold freeHeat1D; positivity), mul_assoc, freeHeat1D_mul_freeHeat1D ht0 z]
      have hexp : Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / (4 * t))) ≤ (4 * t) / (z.1 ^ 2 + z.2 ^ 2) := by
        have hpos : 0 < (z.1 ^ 2 + z.2 ^ 2) / (4 * t) := div_pos hz (by positivity)
        rw [Real.exp_neg]
        exact (inv_anti₀ hpos (by linarith [Real.add_one_le_exp ((z.1 ^ 2 + z.2 ^ 2) / (4 * t))])).trans_eq (by rw [inv_div])
      have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (4 * Real.pi * t)⁻¹)
      have hsimp : (4 * Real.pi * t)⁻¹ * ((4 * t) / (z.1 ^ 2 + z.2 ^ 2)) = 1 / (Real.pi * (z.1 ^ 2 + z.2 ^ 2)) := by
        field_simp [ht0.ne', Real.pi_ne_zero, hz.ne']
      rw [hsimp] at hmul; nlinarith [Real.exp_pos (-(m ^ 2) * t)])

private lemma integral_Ioi_scale_inv_sq {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), f s = (L ^ 2)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), f (t / L ^ 2) := by
  have h1 := Measure.integral_comp_mul_left (g := Set.indicator (Set.Ioi (0 : ℝ)) f) ((L ^ 2)⁻¹)
  simp only [inv_inv, abs_of_pos (sq_pos_of_pos hL), smul_eq_mul] at h1
  have h2 : (fun t : ℝ => (Set.Ioi (0 : ℝ)).indicator f ((L ^ 2)⁻¹ * t)) =
      Set.indicator (Set.Ioi (0 : ℝ)) (fun t => f (t / L ^ 2)) := funext fun t => by
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · have ht0 : (0 : ℝ) < t := ht
      have ht' : (L ^ 2)⁻¹ * t ∈ Set.Ioi (0 : ℝ) := mul_pos (inv_pos.mpr (sq_pos_of_pos hL)) ht0
      rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht, div_eq_inv_mul]
    · have ht' : (L ^ 2)⁻¹ * t ∉ Set.Ioi (0 : ℝ) := fun h =>
        ht (pos_of_mul_pos_right (Set.mem_Ioi.mp h) (inv_pos.mpr (sq_pos_of_pos hL)).le)
      rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
  rw [h2, integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi] at h1
  have h3 := congrArg ((L ^ 2)⁻¹ * ·) h1.symm
  rwa [← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hL).ne', one_mul] at h3

private lemma integral_dirHeatKernel_sub_free {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    {u v : ℝ × ℝ} (hu : u ∈ openSquare L) (hv : v ∈ openSquare L) :
    IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t) *
        (freeHeat1D t (u.1 - v.1) * freeHeat1D t (u.2 - v.2) -
          (L ^ 2)⁻¹ * (dirHeatKernel1D (t / L ^ 2) (u.1 / L) (v.1 / L) *
            dirHeatKernel1D (t / L ^ 2) (u.2 / L) (v.2 / L)))) (Set.Ioi 0) volume ∧
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) *
        (freeHeat1D t (u.1 - v.1) * freeHeat1D t (u.2 - v.2) -
          (L ^ 2)⁻¹ * (dirHeatKernel1D (t / L ^ 2) (u.1 / L) (v.1 / L) *
            dirHeatKernel1D (t / L ^ 2) (u.2 / L) (v.2 / L))) =
      rotSquareHarmonicCorr m 0 (0, 0) L u v := by
  let f : ImgIdx → ℝ → ℝ := fun idx t =>
    if idx = idIdx then 0 else
      -(imgSign idx * (Real.exp (-(m ^ 2) * t) *
        (freeHeat1D t (u.1 - (imgPt L idx v).1) * freeHeat1D t (u.2 - (imgPt L idx v).2))))
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(m ^ 2) * t) *
        (freeHeat1D t (u.1 - v.1) * freeHeat1D t (u.2 - v.2) -
          (L ^ 2)⁻¹ * (dirHeatKernel1D (t / L ^ 2) (u.1 / L) (v.1 / L) *
            dirHeatKernel1D (t / L ^ 2) (u.2 / L) (v.2 / L))) =
      ∑' idx : ImgIdx, f idx t := fun t ht => by
    rw [dirHeatKernel2D_eq_tsum_imgIdx ht hL u v]
    have hsum_all : Summable (fun idx : ImgIdx => imgSign idx *
        (freeHeat1D t (u.1 - (imgPt L idx v).1) * freeHeat1D t (u.2 - (imgPt L idx v).2))) := by
      let e : ImgIdx ≃ (ℤ × Bool) × (ℤ × Bool) :=
        ⟨fun idx => ((idx.1.1, idx.2.1), (idx.1.2, idx.2.2)),
         fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)),
         fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl⟩
      have hs1 := (summable_freeHeat1D_img ht hL true u.1 v.1).add (summable_freeHeat1D_img ht hL false u.1 v.1)
      have hs2 := (summable_freeHeat1D_img ht hL true u.2 v.2).add (summable_freeHeat1D_img ht hL false u.2 v.2)
      have h1 : Summable (fun p : ℤ × Bool => freeHeat1D t (u.1 - imgPt1D L p.1 p.2 v.1)) :=
        Summable.of_nonneg_of_le (fun _ => by unfold freeHeat1D; positivity)
          (fun p => by cases p.2 <;> [exact le_add_of_nonneg_left (by unfold freeHeat1D; positivity);
            exact le_add_of_nonneg_right (by unfold freeHeat1D; positivity)])
          ((hs1.mul_of_nonneg (summable_of_hasFiniteSupport (Set.toFinite _)) (fun _ => by unfold freeHeat1D; positivity) (fun _ => zero_le_one)).congr fun _ => mul_one _)
      have h2 : Summable (fun q : ℤ × Bool => freeHeat1D t (u.2 - imgPt1D L q.1 q.2 v.2)) :=
        Summable.of_nonneg_of_le (fun _ => by unfold freeHeat1D; positivity)
          (fun q => by cases q.2 <;> [exact le_add_of_nonneg_left (by unfold freeHeat1D; positivity);
            exact le_add_of_nonneg_right (by unfold freeHeat1D; positivity)])
          ((hs2.mul_of_nonneg (summable_of_hasFiniteSupport (Set.toFinite _)) (fun _ => by unfold freeHeat1D; positivity) (fun _ => zero_le_one)).congr fun _ => mul_one _)
      have hprod_s := (h1.mul_of_nonneg h2 (fun _ => by unfold freeHeat1D; positivity) (fun _ => by unfold freeHeat1D; positivity)).of_norm_bounded
        (f := fun p : (ℤ × Bool) × (ℤ × Bool) => boolSign p.1.2 * boolSign p.2.2 *
          (freeHeat1D t (u.1 - imgPt1D L p.1.1 p.1.2 v.1) * freeHeat1D t (u.2 - imgPt1D L p.2.1 p.2.2 v.2))) fun p => by
        rw [Real.norm_eq_abs, abs_mul, show |boolSign p.1.2 * boolSign p.2.2| = 1 by
          unfold boolSign; cases p.1.2 <;> cases p.2.2 <;> simp, one_mul, abs_of_nonneg (by unfold freeHeat1D; positivity)]
      exact (hprod_s.comp_injective e.injective).congr fun idx => by dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, imgSign, imgPt]
    have hsplit := hsum_all.tsum_eq_add_tsum_ite idIdx
    have hid : imgSign idIdx * (freeHeat1D t (u.1 - (imgPt L idIdx v).1) * freeHeat1D t (u.2 - (imgPt L idIdx v).2)) =
        freeHeat1D t (u.1 - v.1) * freeHeat1D t (u.2 - v.2) := by
      rw [imgPt_idIdx]; simp [idIdx, imgSign, boolSign]
    rw [hsplit, hid, sub_add_cancel_left, mul_neg, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun idx => ?_
    dsimp only [f]; split_ifs <;> ring
  have hae_pt : (fun t : ℝ => Real.exp (-(m ^ 2) * t) *
      (freeHeat1D t (u.1 - v.1) * freeHeat1D t (u.2 - v.2) -
        (L ^ 2)⁻¹ * (dirHeatKernel1D (t / L ^ 2) (u.1 / L) (v.1 / L) *
          dirHeatKernel1D (t / L ^ 2) (u.2 / L) (v.2 / L)))) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun t => ∑' idx : ImgIdx, f idx t :=
    (ae_restrict_mem measurableSet_Ioi).mono hpt
  have hf_meas : ∀ idx : ImgIdx, AEStronglyMeasurable (f idx) (volume.restrict (Set.Ioi 0)) := fun idx => by
    dsimp only [f]; split_ifs
    · exact aestronglyMeasurable_const
    · exact (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        (((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv.mul
          (Real.continuous_exp.measurable.comp (measurable_const.div (measurable_const.mul measurable_id)))).mul
         ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv.mul
          (Real.continuous_exp.measurable.comp (measurable_const.div (measurable_const.mul measurable_id)))))).const_mul _).neg.aestronglyMeasurable
  have hlint_eq : ∀ idx : ImgIdx,
      ∫⁻ t in Set.Ioi (0 : ℝ), ‖f idx t‖ₑ =
        ENNReal.ofReal (if idx = idIdx then 0 else freeGreenR2 m (u.1 - (imgPt L idx v).1, u.2 - (imgPt L idx v).2)) := fun idx => by
    dsimp only [f]; split_ifs with h
    · simp
    · have hsign : |imgSign idx| = 1 := by unfold imgSign boolSign; cases idx.2.1 <;> cases idx.2.2 <;> simp
      have hpos_int : ∀ t : ℝ, ‖-(imgSign idx * (Real.exp (-(m ^ 2) * t) *
          (freeHeat1D t (u.1 - (imgPt L idx v).1) * freeHeat1D t (u.2 - (imgPt L idx v).2))))‖ₑ =
          ENNReal.ofReal (Real.exp (-(m ^ 2) * t) * freeHeat1D t (u.1 - (imgPt L idx v).1) *
            freeHeat1D t (u.2 - (imgPt L idx v).2)) := fun t => by
        rw [Real.enorm_eq_ofReal_abs, abs_neg, abs_mul, hsign, one_mul,
          abs_of_nonneg (by unfold freeHeat1D; positivity), mul_assoc]
      simp_rw [hpos_int]
      have hsep := imgPt_dist_ge hL (u := u) hv ⟨by linarith [hu.1, squareBoundaryDist_pos_of_mem hv],
        by linarith [hu.2.1, squareBoundaryDist_pos_of_mem hv], by linarith [hu.2.2.1, squareBoundaryDist_pos_of_mem hv],
        by linarith [hu.2.2.2, squareBoundaryDist_pos_of_mem hv]⟩ h
      have hr_sq : 0 < (u.1 - (imgPt L idx v).1) ^ 2 + (u.2 - (imgPt L idx v).2) ^ 2 :=
        Real.sqrt_pos.mp (lt_of_lt_of_le (half_pos (squareBoundaryDist_pos_of_mem hv)) hsep.1)
      have hint := integrableOn_freeHeat2D_of_ne hm (z := (u.1 - (imgPt L idx v).1, u.2 - (imgPt L idx v).2)) hr_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by unfold freeHeat1D; positivity)]
      rfl
  have hsum_ne_top : ∑' idx : ImgIdx, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f idx t‖ₑ ≠ ∞ := by
    simp_rw [hlint_eq]
    have hs_real : Summable (fun idx : ImgIdx => if idx = idIdx then (0 : ℝ) else
        freeGreenR2 m (u.1 - (imgPt L idx v).1, u.2 - (imgPt L idx v).2)) := by
      have h0 := summable_rotSquareHarmonicCorr (θ := 0) (a := (0, 0)) hm hL
        (x := u) (y := v) (by rw [mem_rotSquare_iff]; simpa [euclidIsomInv, rot2D_zero] using hv)
        (by
          have hr := squareBoundaryDist_pos_of_mem hv
          simpa [rotSquareBoundaryDist, euclidIsomInv, rot2D_zero] using
            (⟨by linarith [hu.1], by linarith [hu.2.1], by linarith [hu.2.2.1], by linarith [hu.2.2.2]⟩ :
              -(squareBoundaryDist L v / 2) ≤ u.1 ∧ u.1 ≤ L + squareBoundaryDist L v / 2 ∧
              -(squareBoundaryDist L v / 2) ≤ u.2 ∧ u.2 ≤ L + squareBoundaryDist L v / 2))
      refine h0.norm.congr fun idx => ?_
      by_cases h : idx = idIdx
      · simp [h]
      · simp only [h, ↓reduceIte, Real.norm_eq_abs, abs_mul, rotImgPt, euclidIsom, euclidIsomInv, neg_zero, rot2D_zero,
          sub_zero, add_zero]
        rw [show |imgSign idx| = 1 by unfold imgSign boolSign; cases idx.2.1 <;> cases idx.2.2 <;> simp, one_mul,
          abs_of_nonneg (freeGreenR2_nonneg m _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun idx => by split_ifs; exact le_rfl; exact freeGreenR2_nonneg m _) hs_real]
    exact ENNReal.ofReal_ne_top
  have hsum_t : ∀ t ∈ Set.Ioi (0 : ℝ), Summable (fun idx : ImgIdx => f idx t) := fun t ht => by
    let e : ImgIdx ≃ (ℤ × Bool) × (ℤ × Bool) :=
      ⟨fun idx => ((idx.1.1, idx.2.1), (idx.1.2, idx.2.2)),
       fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)),
       fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl⟩
    have hs1 := (summable_freeHeat1D_img ht hL true u.1 v.1).add (summable_freeHeat1D_img ht hL false u.1 v.1)
    have hs2 := (summable_freeHeat1D_img ht hL true u.2 v.2).add (summable_freeHeat1D_img ht hL false u.2 v.2)
    have h1 : Summable (fun p : ℤ × Bool => freeHeat1D t (u.1 - imgPt1D L p.1 p.2 v.1)) :=
      Summable.of_nonneg_of_le (fun _ => by unfold freeHeat1D; positivity)
        (fun p => by cases p.2 <;> [exact le_add_of_nonneg_left (by unfold freeHeat1D; positivity);
          exact le_add_of_nonneg_right (by unfold freeHeat1D; positivity)])
        ((hs1.mul_of_nonneg (summable_of_hasFiniteSupport (Set.toFinite _)) (fun _ => by unfold freeHeat1D; positivity) (fun _ => zero_le_one)).congr fun _ => mul_one _)
    have h2 : Summable (fun q : ℤ × Bool => freeHeat1D t (u.2 - imgPt1D L q.1 q.2 v.2)) :=
      Summable.of_nonneg_of_le (fun _ => by unfold freeHeat1D; positivity)
        (fun q => by cases q.2 <;> [exact le_add_of_nonneg_left (by unfold freeHeat1D; positivity);
          exact le_add_of_nonneg_right (by unfold freeHeat1D; positivity)])
        ((hs2.mul_of_nonneg (summable_of_hasFiniteSupport (Set.toFinite _)) (fun _ => by unfold freeHeat1D; positivity) (fun _ => zero_le_one)).congr fun _ => mul_one _)
    have hall : Summable (fun idx : ImgIdx => Real.exp (-(m ^ 2) * t) *
        (freeHeat1D t (u.1 - (imgPt L idx v).1) * freeHeat1D t (u.2 - (imgPt L idx v).2))) :=
      (((h1.mul_of_nonneg h2 (fun _ => by unfold freeHeat1D; positivity) (fun _ => by unfold freeHeat1D; positivity)).comp_injective e.injective).mul_left
        (Real.exp (-(m ^ 2) * t))).congr fun idx => by dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk, imgPt]
    refine Summable.of_norm_bounded hall fun idx => ?_
    dsimp only [f]; split_ifs
    · rw [norm_zero]; unfold freeHeat1D; positivity
    · rw [Real.norm_eq_abs, abs_neg, abs_mul,
        show |imgSign idx| = 1 by unfold imgSign boolSign; cases idx.2.1 <;> cases idx.2.2 <;> simp,
        one_mul, abs_of_nonneg (by unfold freeHeat1D; positivity)]
  have htsum_int : Integrable (fun t => ∑' idx : ImgIdx, f idx t) (volume.restrict (Set.Ioi 0)) := by
    let box : ℕ → Finset ImgIdx := fun N =>
      (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.univ : Finset (Bool × Bool))
    have hmeas_tsum : AEStronglyMeasurable (fun t => ∑' idx : ImgIdx, f idx t) (volume.restrict (Set.Ioi 0)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N t => ∑ idx ∈ box N, f idx t)
        (fun N => (Finset.aestronglyMeasurable_sum (box N) fun idx _ => hf_meas idx).congr
          (Eventually.of_forall fun t => by simp [Finset.sum_apply]))
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      refine (hsum_t t ht).hasSum.comp (tendsto_atTop_atTop.mpr fun s => ?_)
      refine ⟨s.sup (fun idx : ImgIdx => max idx.1.1.natAbs idx.1.2.natAbs), fun M hM idx hidx => ?_⟩
      simp only [box, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
      have hle : max idx.1.1.natAbs idx.1.2.natAbs ≤ M :=
        (Finset.le_sup (f := fun idx : ImgIdx => max idx.1.1.natAbs idx.1.2.natAbs) hidx).trans hM
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    refine ⟨hmeas_tsum, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ t in Set.Ioi (0 : ℝ), ‖∑' idx : ImgIdx, f idx t‖ₑ
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ∑' idx : ImgIdx, ‖f idx t‖ₑ :=
          lintegral_mono fun t => enorm_tsum_le_tsum_enorm
      _ = ∑' idx : ImgIdx, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f idx t‖ₑ :=
          lintegral_tsum fun idx => (hf_meas idx).enorm
      _ < ∞ := lt_top_iff_ne_top.mpr hsum_ne_top
  refine ⟨htsum_int.congr hae_pt.symm, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, MeasureTheory.integral_tsum hf_meas hsum_ne_top]
  unfold rotSquareHarmonicCorr; rw [← tsum_neg]
  refine tsum_congr fun idx => ?_
  dsimp only [f]; split_ifs with h
  · simp
  · rw [integral_neg, integral_const_mul]
    have hpt0 : rotImgPt 0 (0, 0) L idx v = imgPt L idx v := by simp [rotImgPt, euclidIsom, euclidIsomInv, rot2D_zero]
    rw [hpt0]; unfold freeGreenR2; simp_rw [mul_assoc]

/-! ### 3. Main Bridge Theorems: `dirWickShift` and `dirGreenKernel` -/

/-- **Exact Continuum Wick-Shift Identification:**
for every `m > 0`, `θ : ℝ`, `a : ℝ × ℝ`, `L > 0`, and `x ∈ dirSquare θ a L`,
`dirWickShift m θ a L x = rotSquareWickShift m θ (dirSquareCorner θ a L) L x`. -/
theorem dirWickShift_eq_rotSquareWickShift {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ)
    {L : ℝ} (hL : 0 < L) {x : ℝ × ℝ} (hx : x ∈ dirSquare θ a L) :
    dirWickShift m θ a L x = rotSquareWickShift m θ (dirSquareCorner θ a L) L x := by
  let c := dirSquareCorner θ a L
  let u := euclidIsomInv θ c x
  have hu : u ∈ openSquare L := (mem_rotSquare_iff θ c L x).mp (dirSquare_eq_rotSquare θ a L ▸ hx)
  have hx_eq : x = euclidIsom θ c u := (euclidIsom_euclidIsomInv θ c x).symm
  rw [dirWickShift, if_pos hx, dirSquareToUnit_eq_euclidIsomInv_div θ a hL x]
  conv_rhs => rw [hx_eq, rotSquareWickShift, rotSquareHarmonicCorr_euclidIsom]
  rw [← (integral_dirHeatKernel_sub_free hm hL hu hu).2]
  unfold dirWickShiftUnit
  rw [integral_Ioi_scale_inv_sq hL, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h1 : (L * m) ^ 2 * (t / L ^ 2) = m ^ 2 * t := by field_simp [hL.ne']
  have h2 : freeHeat1D t (u.1 - u.1) * freeHeat1D t (u.2 - u.2) = (4 * Real.pi * t)⁻¹ := by
    simp only [sub_self]; rw [freeHeat1D_mul_freeHeat1D ht (0, 0)]; simp
  dsimp only [c, u]; rw [h2, show -(L * m) ^ 2 * (t / L ^ 2) = -(m ^ 2) * t by linarith]
  field_simp [hL.ne', Real.pi_ne_zero, ht.out.ne']

/-- **Exact Continuum Dirichlet Green Kernel Identification:**
for every `m > 0`, `θ : ℝ`, `a : ℝ × ℝ`, `L > 0`, and distinct `x, y ∈ dirSquare θ a L`,
`dirGreenKernel m θ a L x y = rotSquareDirichletGreen m θ (dirSquareCorner θ a L) L x y`. -/
theorem dirGreenKernel_eq_rotSquareDirichletGreen {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ)
    {L : ℝ} (hL : 0 < L) {x y : ℝ × ℝ} (hx : x ∈ dirSquare θ a L) (hy : y ∈ dirSquare θ a L)
    (hxy : x ≠ y) :
    dirGreenKernel m θ a L x y = rotSquareDirichletGreen m θ (dirSquareCorner θ a L) L x y := by
  let c := dirSquareCorner θ a L
  let u := euclidIsomInv θ c x; let v := euclidIsomInv θ c y
  have hu : u ∈ openSquare L := (mem_rotSquare_iff θ c L x).mp (dirSquare_eq_rotSquare θ a L ▸ hx)
  have hv : v ∈ openSquare L := (mem_rotSquare_iff θ c L y).mp (dirSquare_eq_rotSquare θ a L ▸ hy)
  have hx_eq : x = euclidIsom θ c u := (euclidIsom_euclidIsomInv θ c x).symm
  have hy_eq : y = euclidIsom θ c v := (euclidIsom_euclidIsomInv θ c y).symm
  have huv : u ≠ v := fun h => hxy (by rw [hx_eq, hy_eq, h])
  have hdiff := integral_dirHeatKernel_sub_free hm hL hu hv
  rw [dirGreenKernel, if_pos ⟨hx, hy⟩, dirSquareToUnit_eq_euclidIsomInv_div θ a hL x,
    dirSquareToUnit_eq_euclidIsomInv_div θ a hL y]
  conv_rhs => rw [hx_eq, hy_eq, rotSquareDirichletGreen_euclidIsom, rotSquareDirichletGreen, ← hdiff.2]
  unfold dirGreenKernelUnit freeGreenR2
  have hr_sq : 0 < (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 := by
    rcases (show u.1 ≠ v.1 ∨ u.2 ≠ v.2 by by_contra h; push Not at h; exact huv (Prod.ext h.1 h.2)) with h1 | h2
    · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h1), sq_nonneg (u.2 - v.2)]
    · linarith [sq_nonneg (u.1 - v.1), sq_pos_of_ne_zero (sub_ne_zero.mpr h2)]
  have hfree_int := integrableOn_freeHeat2D_of_ne hm (z := (u.1 - v.1, u.2 - v.2)) hr_sq
  rw [integral_Ioi_scale_inv_sq hL, ← integral_const_mul, ← integral_sub hfree_int hdiff.1]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have h1 : (L * m) ^ 2 * (t / L ^ 2) = m ^ 2 * t := by field_simp [hL.ne']
  dsimp only [c, u, v]; rw [show -(L * m) ^ 2 * (t / L ^ 2) = -(m ^ 2) * t by linarith]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
