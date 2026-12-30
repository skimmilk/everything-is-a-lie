/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.PolytubeLaplace

/-!
# Nested Convex Polydisc Exhaustion of `RightPolytube (LCIdx d)`

Provides the open convex polydisc exhaustion
`Polydisc d R = {w | ∀ ι, ‖w ι - R / 2‖ < R / 2}` (`R > 0`) of `RightPolytube (LCIdx d)`,
quantitative boundary-margin estimates via `polydiscRadius`, and the open convex Euclidean
real slice `RealSlice d R = {(τ, y) | ∀ j, (τ j - R)^2 + (y j)^2 < R^2}`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open Complex

noncomputable section

lemma differentiable_tubeToLC (k : ℕ) : Differentiable ℂ (tubeToLC (k := k)) :=
  differentiable_pi.mpr fun ⟨j, b⟩ => by
    cases b <;> unfold tubeToLC
    · simp only [Bool.false_eq_true, ↓reduceIte, div_eq_mul_inv]
      exact (((differentiable_fst.comp (differentiable_apply j)).sub
        ((differentiable_const I).mul (differentiable_snd.comp (differentiable_apply j)))).mul
        (differentiable_const ((2 : ℂ)⁻¹)))
    · simp only [↓reduceIte, div_eq_mul_inv]
      exact (((differentiable_fst.comp (differentiable_apply j)).add
        ((differentiable_const I).mul (differentiable_snd.comp (differentiable_apply j)))).mul
        (differentiable_const ((2 : ℂ)⁻¹)))

lemma tubeToLC_const_zero (d : ℕ) (R : ℝ) :
    tubeToLC (fun _ : Fin d => ((R : ℂ), (0 : ℂ))) = fun _ : LCIdx d => ((R / 2 : ℝ) : ℂ) := by
  ext ⟨j, b⟩; cases b <;> simp [tubeToLC]

/-- Open polydisc `{w | ∀ ι, ‖w ι - R / 2‖ < R / 2}` exhausting `RightPolytube (LCIdx d)`. -/
def Polydisc (d : ℕ) (R : ℝ) : Set (LCIdx d → ℂ) :=
  {w | ∀ ι : LCIdx d, ‖w ι - ((R / 2 : ℝ) : ℂ)‖ < R / 2}

lemma norm_sub_half_sq (z : ℂ) (R : ℝ) :
    ‖z - ((R / 2 : ℝ) : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - R * z.re + (R / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  ring

lemma mem_polydisc_iff {d : ℕ} {R : ℝ} (hR : 0 < R) (w : LCIdx d → ℂ) :
    w ∈ Polydisc d R ↔ ∀ ι : LCIdx d, ‖w ι‖ ^ 2 < R * (w ι).re := by
  refine forall_congr' fun ι => ?_
  have h1 : ‖w ι - ((R / 2 : ℝ) : ℂ)‖ < R / 2 ↔ ‖w ι - ((R / 2 : ℝ) : ℂ)‖ ^ 2 < (R / 2) ^ 2 :=
    ⟨fun h => sq_lt_sq' (by linarith [norm_nonneg (w ι - ((R / 2 : ℝ) : ℂ)), hR]) h,
     fun h => lt_of_pow_lt_pow_left₀ 2 (half_pos hR).le h⟩
  rw [h1, norm_sub_half_sq]
  constructor <;> intro h <;> linarith

lemma polydisc_subset_rightPolytube {d : ℕ} {R : ℝ} (hR : 0 < R) :
    Polydisc d R ⊆ RightPolytube (LCIdx d) := fun w hw ι => by
  have h1 := (mem_polydisc_iff hR w).mp hw ι
  have h2 : 0 < R * (w ι).re := lt_of_le_of_lt (sq_nonneg _) h1
  nlinarith

lemma polydisc_mono {d : ℕ} {Rₐ R_b : ℝ} (hRa : 0 < Rₐ) (hle : Rₐ ≤ R_b) :
    Polydisc d Rₐ ⊆ Polydisc d R_b := fun w hw => by
  have hRb : 0 < R_b := lt_of_lt_of_le hRa hle
  rw [mem_polydisc_iff hRb]
  intro ι
  have h1 := (mem_polydisc_iff hRa w).mp hw ι
  have hpos : 0 < (w ι).re := polydisc_subset_rightPolytube hRa hw ι
  exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hle hpos.le)

lemma polydisc_isOpen (d : ℕ) (R : ℝ) : IsOpen (Polydisc d R) := by
  have heq : Polydisc d R = ⋂ ι : LCIdx d, {w : LCIdx d → ℂ | ‖w ι - ((R / 2 : ℝ) : ℂ)‖ < R / 2} := by
    ext w; simp [Polydisc]
  rw [heq]
  exact isOpen_iInter_of_finite fun ι =>
    isOpen_lt (((continuous_apply ι).sub continuous_const).norm) continuous_const

lemma polydisc_convex (d : ℕ) (R : ℝ) : Convex ℝ (Polydisc d R) := by
  have heq : Polydisc d R = ⋂ ι : LCIdx d, {w : LCIdx d → ℂ | ‖w ι - ((R / 2 : ℝ) : ℂ)‖ < R / 2} := by
    ext w; simp [Polydisc]
  rw [heq]
  refine convex_iInter fun ι x hx y hy a b ha hb hab => ?_
  change ‖(a • x + b • y) ι - ((R / 2 : ℝ) : ℂ)‖ < R / 2
  have hsplit : (a • x + b • y) ι - ((R / 2 : ℝ) : ℂ) =
      a • (x ι - ((R / 2 : ℝ) : ℂ)) + b • (y ι - ((R / 2 : ℝ) : ℂ)) := by
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination ((R / 2 : ℝ) : ℂ) * habC
  rw [hsplit]
  calc ‖a • (x ι - ((R / 2 : ℝ) : ℂ)) + b • (y ι - ((R / 2 : ℝ) : ℂ))‖
      ≤ ‖a • (x ι - ((R / 2 : ℝ) : ℂ))‖ + ‖b • (y ι - ((R / 2 : ℝ) : ℂ))‖ := norm_add_le _ _
    _ = a * ‖x ι - ((R / 2 : ℝ) : ℂ)‖ + b * ‖y ι - ((R / 2 : ℝ) : ℂ)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * (R / 2) + b * (R / 2) := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy
        · rcases eq_or_lt_of_le hb with rfl | hb'
          · have ha1 : a = 1 := by linarith
            subst ha1; simpa using hx
          · exact add_lt_add (mul_lt_mul_of_pos_left hx ha') (mul_lt_mul_of_pos_left hy hb')
    _ = R / 2 := by rw [← add_mul, hab, one_mul]

/-- Explicit polydisc radius enclosing `w ∈ RightPolytube (LCIdx d)` with quantitative margin. -/
def polydiscRadius {d : ℕ} (w : LCIdx d → ℂ) : ℝ :=
  2 * (1 + ∑ ι : LCIdx d, ‖w ι‖ ^ 2 / (w ι).re)

lemma polydiscRadius_ge_two {d : ℕ} {w : LCIdx d → ℂ} (hw : w ∈ RightPolytube (LCIdx d)) :
    2 ≤ polydiscRadius w := by
  have hnn : 0 ≤ ∑ ι : LCIdx d, ‖w ι‖ ^ 2 / (w ι).re :=
    Finset.sum_nonneg fun ι _ => div_nonneg (sq_nonneg _) (hw ι).le
  unfold polydiscRadius; linarith

lemma mem_polydisc_polydiscRadius {d : ℕ} {w : LCIdx d → ℂ} (hw : w ∈ RightPolytube (LCIdx d)) :
    w ∈ Polydisc d (polydiscRadius w) := by
  have hR : 0 < polydiscRadius w := lt_of_lt_of_le zero_lt_two (polydiscRadius_ge_two hw)
  rw [mem_polydisc_iff hR]
  intro ι
  have hle : ‖w ι‖ ^ 2 / (w ι).re ≤ ∑ κ : LCIdx d, ‖w κ‖ ^ 2 / (w κ).re :=
    Finset.single_le_sum (f := fun κ : LCIdx d => ‖w κ‖ ^ 2 / (w κ).re)
      (fun κ _ => div_nonneg (sq_nonneg _) (hw κ).le) (Finset.mem_univ ι)
  have hnn : 0 ≤ ‖w ι‖ ^ 2 / (w ι).re := div_nonneg (sq_nonneg _) (hw ι).le
  have hlt : ‖w ι‖ ^ 2 / (w ι).re < polydiscRadius w := by unfold polydiscRadius; linarith
  exact (div_lt_iff₀ (hw ι)).mp hlt

lemma one_sub_ratio_inv_le_polydiscRadius {d : ℕ} {w : LCIdx d → ℂ}
    (hw : w ∈ RightPolytube (LCIdx d)) (ι : LCIdx d) :
    (1 - ‖w ι - ((polydiscRadius w / 2 : ℝ) : ℂ)‖ / (polydiscRadius w / 2))⁻¹ ≤
      polydiscRadius w / (w ι).re := by
  set R := polydiscRadius w
  have hR : 0 < R := lt_of_lt_of_le zero_lt_two (polydiscRadius_ge_two hw)
  have hR2 : 0 < R / 2 := half_pos hR
  have hre : 0 < (w ι).re := hw ι
  set x : ℝ := ‖w ι - ((R / 2 : ℝ) : ℂ)‖ / (R / 2)
  have hx0 : 0 ≤ x := div_nonneg (norm_nonneg _) hR2.le
  have hx1 : x < 1 := (div_lt_one hR2).mpr (mem_polydisc_polydiscRadius hw ι)
  have hle_sum : ‖w ι‖ ^ 2 / (w ι).re ≤ R / 2 := by
    have h1 : ‖w ι‖ ^ 2 / (w ι).re ≤ ∑ κ : LCIdx d, ‖w κ‖ ^ 2 / (w κ).re :=
      Finset.single_le_sum (f := fun κ : LCIdx d => ‖w κ‖ ^ 2 / (w κ).re)
        (fun κ _ => div_nonneg (sq_nonneg _) (hw κ).le) (Finset.mem_univ ι)
    dsimp only [R, polydiscRadius]; linarith
  have hsq_le : ‖w ι‖ ^ 2 ≤ (R / 2) * (w ι).re := (div_le_iff₀ hre).mp hle_sum
  have h1mx2 : 1 - x ^ 2 = (R * (w ι).re - ‖w ι‖ ^ 2) / (R / 2) ^ 2 := by
    dsimp only [x]
    rw [div_pow, norm_sub_half_sq]
    field_simp [hR2.ne']
    ring
  have hlow : (w ι).re / R ≤ 1 - x := by
    have hnum : (R / 2) * (w ι).re ≤ R * (w ι).re - ‖w ι‖ ^ 2 := by linarith
    have h1 : 2 * ((w ι).re / R) ≤ 1 - x ^ 2 := by
      rw [h1mx2]
      calc 2 * ((w ι).re / R) = ((R / 2) * (w ι).re) / (R / 2) ^ 2 := by field_simp [hR.ne']
        _ ≤ (R * (w ι).re - ‖w ι‖ ^ 2) / (R / 2) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    have h2 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    have h3 : (1 - x) * (1 + x) ≤ (1 - x) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hpos_rhs : 0 < (w ι).re / R := div_pos hre hR
  calc (1 - x)⁻¹ ≤ ((w ι).re / R)⁻¹ := inv_anti₀ hpos_rhs hlow
    _ = R / (w ι).re := inv_div _ _

lemma polydiscRadius_le_prod {d : ℕ} {w : LCIdx d → ℂ} (hw : w ∈ RightPolytube (LCIdx d)) :
    polydiscRadius w ≤ (2 * (2 * (d : ℝ) + 1)) * ∏ ι : LCIdx d, ((1 + ‖w ι‖) ^ 2 * (1 + (w ι).re⁻¹)) := by
  let a : LCIdx d → ℝ := fun ι => (1 + ‖w ι‖) ^ 2 * (1 + (w ι).re⁻¹)
  have ha1 (ι : LCIdx d) : 1 ≤ a ι := by
    have h1 : 1 ≤ (1 + ‖w ι‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg (w ι)])
    have h2 : 1 ≤ 1 + (w ι).re⁻¹ := by linarith [inv_pos.mpr (hw ι)]
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hprod1 : 1 ≤ ∏ ι : LCIdx d, a ι := Finset.one_le_prod fun ι _ => ha1 ι
  have hterm (ι : LCIdx d) : ‖w ι‖ ^ 2 / (w ι).re ≤ ∏ κ : LCIdx d, a κ := by
    have h1 : ‖w ι‖ ^ 2 / (w ι).re ≤ a ι := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
        (by linarith) (inv_nonneg.mpr (hw ι).le) (by positivity)
    have h2 : a ι ≤ ∏ κ : LCIdx d, a κ := by
      rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ ι)]
      exact le_mul_of_one_le_right (le_trans zero_le_one (ha1 ι))
        (Finset.one_le_prod fun κ _ => ha1 κ)
    exact h1.trans h2
  have hsum : ∑ ι : LCIdx d, ‖w ι‖ ^ 2 / (w ι).re ≤ (2 * (d : ℝ)) * ∏ κ : LCIdx d, a κ := by
    calc ∑ ι : LCIdx d, ‖w ι‖ ^ 2 / (w ι).re
        ≤ ∑ _ι : LCIdx d, ∏ κ : LCIdx d, a κ := Finset.sum_le_sum fun ι _ => hterm ι
      _ = ((Fintype.card (LCIdx d) : ℕ) : ℝ) * ∏ κ : LCIdx d, a κ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 * (d : ℝ)) * ∏ κ : LCIdx d, a κ := by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
  unfold polydiscRadius
  calc 2 * (1 + ∑ ι : LCIdx d, ‖w ι‖ ^ 2 / (w ι).re)
      ≤ 2 * (∏ κ : LCIdx d, a κ + (2 * (d : ℝ)) * ∏ κ : LCIdx d, a κ) := by linarith
    _ = (2 * (2 * (d : ℝ) + 1)) * ∏ κ : LCIdx d, a κ := by ring

/-- Open Euclidean real slice of `Polydisc d R`: product of open discs `(τ j - R)^2 + y j^2 < R^2`. -/
def RealSlice (d : ℕ) (R : ℝ) : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
  {p | ∀ j : Fin d, (p.1 j - R) ^ 2 + (p.2 j) ^ 2 < R ^ 2}

lemma tubeToLC_mem_polydisc_iff {d : ℕ} {R : ℝ} (hR : 0 < R) (τ y : Fin d → ℝ) :
    tubeToLC (fun j => ((τ j : ℂ), (y j : ℂ))) ∈ Polydisc d R ↔ (τ, y) ∈ RealSlice d R := by
  rw [mem_polydisc_iff hR]
  constructor
  · intro h j
    have h1 := h (j, false)
    simp only [tubeToLC, Bool.false_eq_true, ↓reduceIte, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at h1
    nlinarith
  · intro h ⟨j, b⟩
    have hj := h j
    cases b <;>
    · simp only [tubeToLC, Bool.false_eq_true, ↓reduceIte, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      nlinarith

lemma realSlice_isOpen (d : ℕ) (R : ℝ) : IsOpen (RealSlice d R) := by
  have heq : RealSlice d R = ⋂ j : Fin d,
      {p : (Fin d → ℝ) × (Fin d → ℝ) | (p.1 j - R) ^ 2 + (p.2 j) ^ 2 < R ^ 2} := by
    ext p; simp [RealSlice]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (((continuous_apply j).comp continuous_fst |>.sub continuous_const |>.pow 2).add
      ((continuous_apply j).comp continuous_snd |>.pow 2)) continuous_const

lemma realSlice_convex (d : ℕ) (R : ℝ) : Convex ℝ (RealSlice d R) := by
  have heq : RealSlice d R = ⋂ j : Fin d,
      {p : (Fin d → ℝ) × (Fin d → ℝ) | (p.1 j - R) ^ 2 + (p.2 j) ^ 2 < R ^ 2} := by
    ext p; simp [RealSlice]
  rw [heq]
  refine convex_iInter fun j x hx y hy a b ha hb hab => ?_
  change ((a * x.1 j + b * y.1 j) - R) ^ 2 + (a * x.2 j + b * y.2 j) ^ 2 < R ^ 2
  have h1 : (a * x.1 j + b * y.1 j) - R = a * (x.1 j - R) + b * (y.1 j - R) := by
    linear_combination R * hab
  rw [h1]
  have hconv : (a * (x.1 j - R) + b * (y.1 j - R)) ^ 2 + (a * x.2 j + b * y.2 j) ^ 2 ≤
      a * ((x.1 j - R) ^ 2 + (x.2 j) ^ 2) + b * ((y.1 j - R) ^ 2 + (y.2 j) ^ 2) := by
    have hident : a * ((x.1 j - R) ^ 2 + (x.2 j) ^ 2) + b * ((y.1 j - R) ^ 2 + (y.2 j) ^ 2) -
        ((a * (x.1 j - R) + b * (y.1 j - R)) ^ 2 + (a * x.2 j + b * y.2 j) ^ 2) =
        a * b * (((x.1 j - R) - (y.1 j - R)) ^ 2 + (x.2 j - y.2 j) ^ 2) +
        (1 - (a + b)) * (a * ((x.1 j - R) ^ 2 + (x.2 j) ^ 2) + b * ((y.1 j - R) ^ 2 + (y.2 j) ^ 2)) := by
      ring
    rw [hab, sub_self, zero_mul, add_zero] at hident
    have hnn : 0 ≤ a * b * (((x.1 j - R) - (y.1 j - R)) ^ 2 + (x.2 j - y.2 j) ^ 2) := by positivity
    linarith
  refine lt_of_le_of_lt hconv ?_
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hx
    · calc a * ((x.1 j - R) ^ 2 + (x.2 j) ^ 2) + b * ((y.1 j - R) ^ 2 + (y.2 j) ^ 2)
          < a * R ^ 2 + b * R ^ 2 := add_lt_add (mul_lt_mul_of_pos_left hx ha') (mul_lt_mul_of_pos_left hy hb')
        _ = R ^ 2 := by rw [← add_mul, hab, one_mul]

lemma realSlice_pos_fst {d : ℕ} {R : ℝ} (hR : 0 < R) {p : (Fin d → ℝ) × (Fin d → ℝ)}
    (hp : p ∈ RealSlice d R) (j : Fin d) : 0 < p.1 j := by
  have hj := hp j
  nlinarith [sq_nonneg (p.2 j), hR]

end

end SymmetryPhysics.QFT2D.Phi42D
