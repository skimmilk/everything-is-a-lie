/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.CommutativeSchur
import SymmetryPhysics.Spacetime.Wigner.SU2PeterWeylClassification
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# `SL(2, ℂ)` Cartan `KAK` Decomposition & `SU(2)` Transpose Haar Invariance

Provides the group-theoretic foundation for `SL(2, ℂ)` spherical Hecke commutativity:
1. Matrix transpose anti-automorphisms `sl2cTranspose : SL2C → SL2C` and `su2Transpose : SU2 → SU2`,
   together with right-invariance, inversion-invariance, and transpose-invariance of `su2Haar`.
2. Diagonal boost subgroup `sl2cDiagBoost t = diag(e^t, e^{-t})`, diagonal torus `su2Torus u`,
   and the Cartan `KAK` (singular-value) decomposition `sl2c_exists_KAK`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory MackeyPolar
open scoped Matrix InnerProductSpace Topology MackeyPolar
noncomputable section

/-! ### Section 1: Transpose Anti-Automorphism & `SU(2)` Haar Invariance -/

/-- Matrix transpose `A ↦ Aᵀ` as an involutive anti-automorphism of `SL(2, ℂ)`. -/
def sl2cTranspose (A : SL2C) : SL2C :=
  ⟨A.1ᵀ, by rw [Matrix.det_transpose]; exact A.2⟩

lemma sl2cTranspose_mul (A B : SL2C) :
    sl2cTranspose (A * B) = sl2cTranspose B * sl2cTranspose A :=
  Subtype.ext (Matrix.transpose_mul A.1 B.1)

lemma sl2cTranspose_invol (A : SL2C) : sl2cTranspose (sl2cTranspose A) = A :=
  Subtype.ext (Matrix.transpose_transpose A.1)

/-- Matrix transpose restricted to `SU(2)`. -/
def su2Transpose (k : SU2) : SU2 :=
  ⟨sl2cTranspose k.1, by
    have hmul : k.1.1ᴴ * k.1.1 = 1 := mul_eq_one_comm.mp k.2
    have htr := congr_arg Matrix.transpose hmul
    rw [Matrix.transpose_mul, Matrix.transpose_one] at htr
    change k.1.1ᵀ * (k.1.1ᵀ)ᴴ = 1
    have h1 : (k.1.1ᵀ)ᴴ = (k.1.1ᴴ)ᵀ := by ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rwa [h1]⟩

lemma su2Transpose_val (k : SU2) : (su2Transpose k).1 = sl2cTranspose k.1 := rfl

lemma su2Transpose_mul (k₁ k₂ : SU2) :
    su2Transpose (k₁ * k₂) = su2Transpose k₂ * su2Transpose k₁ :=
  Subtype.ext (sl2cTranspose_mul k₁.1 k₂.1)

lemma su2Transpose_invol (k : SU2) : su2Transpose (su2Transpose k) = k :=
  Subtype.ext (sl2cTranspose_invol k.1)

lemma continuous_su2Transpose : Continuous su2Transpose :=
  continuous_induced_rng.mpr <| continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).comp ((continuous_apply j).comp
      ((continuous_subtype_val : Continuous fun A : SL2C => A.1).comp
        (continuous_subtype_val : Continuous fun k : SU2 => k.1)))

/-- Entrywise complex conjugation automorphism `k ↦ k̄` on `SU(2)`. -/
private def su2ConjAut : SU2 ≃* SU2 :=
  let f (k : SU2) : SU2 :=
    ⟨⟨k.1.1.map (starRingEnd ℂ), by
      have h := congr_arg (starRingEnd ℂ) k.1.2
      rw [Matrix.det_fin_two] at h ⊢; simpa [map_sub, map_mul] using h⟩, by
      have h := congr_arg (Matrix.map · (starRingEnd ℂ)) k.2
      ext i j; have hij := congr_fun (congr_fun h i) j
      fin_cases i <;> fin_cases j <;>
        simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, map_add, map_mul] using hij⟩
  { toFun := f, invFun := f
    left_inv := fun k => Subtype.ext <| Subtype.ext <| by ext i j; simp [f]
    right_inv := fun k => Subtype.ext <| Subtype.ext <| by ext i j; simp [f]
    map_mul' := fun k₁ k₂ => Subtype.ext <| Subtype.ext <| by
      ext i j; change (k₁.1.1 * k₂.1.1).map (starRingEnd ℂ) i j =
        (k₁.1.1.map (starRingEnd ℂ) * k₂.1.1.map (starRingEnd ℂ)) i j
      simp [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul] }

/-- On compact `SU(2)`, the normalized left Haar measure `su2Haar` is also right-invariant. -/
instance instIsMulRightInvariantSU2Haar : su2Haar.IsMulRightInvariant := ⟨fun g => by
  have hleft : (Measure.map (· * g) su2Haar).IsMulLeftInvariant := ⟨fun h => by
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable,
      show (fun x => h * x) ∘ (fun x => x * g) = (fun x => x * g) ∘ (fun x => h * x) from
        funext fun x => (mul_assoc h x g).symm,
      ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable,
      Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
  have hprob : IsProbabilityMeasure (Measure.map (· * g) su2Haar) :=
    Measure.isProbabilityMeasure_map (continuous_mul_const g).measurable.aemeasurable
  have heq := Measure.haarMeasure_unique (Measure.map (· * g) su2Haar) ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  change Measure.map (· * g) su2Haar = (Measure.map (· * g) su2Haar) Set.univ • su2Haar at heq
  rw [measure_univ, one_smul] at heq
  exact heq⟩

/-- On compact `SU(2)`, `su2Haar` is inversion-invariant. -/
instance instIsInvInvariantSU2Haar : su2Haar.IsInvInvariant := ⟨by
  have hleft : (Measure.map Inv.inv su2Haar).IsMulLeftInvariant := ⟨fun g => by
    rw [Measure.map_map (continuous_const_mul g).measurable continuous_inv.measurable,
      show (fun x => g * x) ∘ (Inv.inv : SU2 → SU2) = Inv.inv ∘ (fun x => x * g⁻¹) from
        funext fun x => by simp [_root_.mul_inv_rev],
      ← Measure.map_map continuous_inv.measurable (continuous_mul_const g⁻¹).measurable,
      Measure.IsMulRightInvariant.map_mul_right_eq_self]⟩
  have hprob : IsProbabilityMeasure (Measure.map Inv.inv su2Haar) :=
    Measure.isProbabilityMeasure_map continuous_inv.measurable.aemeasurable
  have heq := Measure.haarMeasure_unique (Measure.map Inv.inv su2Haar) ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  change Measure.map Inv.inv su2Haar = (Measure.map Inv.inv su2Haar) Set.univ • su2Haar at heq
  rw [measure_univ, one_smul] at heq
  exact heq⟩

/-- `su2Transpose` preserves the normalized Haar probability measure `su2Haar` on `SU(2)`. -/
theorem measurePreserving_su2Transpose : MeasurePreserving su2Transpose su2Haar su2Haar := by
  have htr_eq : su2Transpose = fun k => (su2ConjAut k)⁻¹ := funext fun k => by
    apply eq_inv_of_mul_eq_one_left
    apply Subtype.ext; apply Subtype.ext
    change k.1.1ᵀ * k.1.1.map (starRingEnd ℂ) = 1
    have hmul : k.1.1ᴴ * k.1.1 = 1 := mul_eq_one_comm.mp k.2
    have htr := congr_arg Matrix.transpose hmul
    rw [Matrix.transpose_mul, Matrix.transpose_one] at htr
    have hmap : (k.1.1ᴴ)ᵀ = k.1.1.map (starRingEnd ℂ) := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rwa [hmap] at htr
  have hconj_cont : Continuous (su2ConjAut : SU2 → SU2) :=
    continuous_induced_rng.mpr <| continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j =>
      Complex.continuous_conj.comp ((continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_subtype_val : Continuous fun A : SL2C => A.1).comp
          (continuous_subtype_val : Continuous fun k : SU2 => k.1))))
  have hconj_mp : MeasurePreserving su2ConjAut su2Haar su2Haar := by
    refine ⟨hconj_cont.measurable, ?_⟩
    have hleft : (Measure.map su2ConjAut su2Haar).IsMulLeftInvariant := ⟨fun g => by
      rw [Measure.map_map (continuous_const_mul g).measurable hconj_cont.measurable,
        show (fun x => g * x) ∘ (su2ConjAut : SU2 → SU2) = su2ConjAut ∘ (fun x => su2ConjAut.symm g * x) from
          funext fun x => by simp [map_mul],
        ← Measure.map_map hconj_cont.measurable (continuous_const_mul _).measurable,
        Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
    have hprob : IsProbabilityMeasure (Measure.map su2ConjAut su2Haar) :=
      Measure.isProbabilityMeasure_map hconj_cont.measurable.aemeasurable
    have heq := Measure.haarMeasure_unique (Measure.map su2ConjAut su2Haar) ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
    change Measure.map su2ConjAut su2Haar = (Measure.map su2ConjAut su2Haar) Set.univ • su2Haar at heq
    rw [measure_univ, one_smul] at heq
    exact heq
  have hinv_mp : MeasurePreserving (Inv.inv : SU2 → SU2) su2Haar su2Haar :=
    ⟨continuous_inv.measurable, Measure.map_inv_eq_self su2Haar⟩
  rw [htr_eq]
  exact hinv_mp.comp hconj_mp

/-! ### Section 2: Diagonal Boosts & Cartan `KAK` (SVD) Decomposition of `SL(2, ℂ)` -/

/-- Diagonal positive hyperbolic boost `diag(e^t, e^{-t}) ∈ SL(2, ℂ)`. -/
def sl2cDiagBoost (t : ℝ) : SL2C :=
  ⟨!![((Real.exp t : ℝ) : ℂ), 0; 0, ((Real.exp (-t) : ℝ) : ℂ)], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, sub_zero, ← Complex.ofReal_mul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, Complex.ofReal_one]⟩

lemma sl2cTranspose_diagBoost (t : ℝ) : sl2cTranspose (sl2cDiagBoost t) = sl2cDiagBoost t :=
  Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cTranspose, sl2cDiagBoost]

lemma sl2cDiagBoost_zero : sl2cDiagBoost 0 = 1 :=
  Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cDiagBoost]

lemma sl2cDiagBoost_add (s t : ℝ) : sl2cDiagBoost (s + t) = sl2cDiagBoost s * sl2cDiagBoost t :=
  Subtype.ext <| by
    change (sl2cDiagBoost (s + t)).1 = (sl2cDiagBoost s).1 * (sl2cDiagBoost t).1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2cDiagBoost, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_add, mul_comm]

/-- Diagonal torus `M = { diag(u, ū) | u ∈ Circle } ⊆ SU(2)`. -/
def su2Torus (u : Circle) : SU2 :=
  ⟨⟨!![(u : ℂ), 0; 0, star (u : ℂ)], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, sub_zero, Complex.star_def]
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num⟩, by
    have hmul : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hmul, mul_comm (starRingEnd ℂ (u : ℂ))]⟩

lemma sl2cDiagBoost_comm_torus (t : ℝ) (u : Circle) :
    sl2cDiagBoost t * (su2Torus u).1 = (su2Torus u).1 * sl2cDiagBoost t :=
  Subtype.ext <| by
    change (sl2cDiagBoost t).1 * (su2Torus u).1.1 = (su2Torus u).1.1 * (sl2cDiagBoost t).1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2cDiagBoost, su2Torus, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- **Cartan `KAK` (Singular-Value) Decomposition of `SL(2, ℂ)`:**
every `A : SL2C` factors as `k₁.1 * sl2cDiagBoost t * k₂.1` with `k₁, k₂ : SU2` and `t : ℝ`. -/
theorem sl2c_exists_KAK (A : SL2C) :
    ∃ (k₁ k₂ : SU2) (t : ℝ), A = k₁.1 * sl2cDiagBoost t * k₂.1 := by
  set P : Matrix (Fin 2) (Fin 2) ℂ := A.1 * A.1ᴴ
  have hP_herm : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hP_det : P.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, A.2, star_one, mul_one]
  have h00_re : P 0 0 = ((‖A.1 0 0‖ ^ 2 + ‖A.1 0 1‖ ^ 2 : ℝ) : ℂ) := by
    have hms (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    simp only [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hms, Complex.ofReal_add]
  have h11_re : P 1 1 = ((‖A.1 1 0‖ ^ 2 + ‖A.1 1 1‖ ^ 2 : ℝ) : ℂ) := by
    have hms (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    simp only [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hms, Complex.ofReal_add]
  have h10_eq : P 1 0 = star (P 0 1) := by
    have h := congr_fun (congr_fun hP_herm 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  set p0 : ℝ := ‖A.1 0 0‖ ^ 2 + ‖A.1 0 1‖ ^ 2
  set p1 : ℝ := ‖A.1 1 0‖ ^ 2 + ‖A.1 1 1‖ ^ 2
  set b : ℂ := P 0 1
  have hp0_nn : 0 ≤ p0 := by positivity
  have hp1_nn : 0 ≤ p1 := by positivity
  have hdet_r : p0 * p1 - ‖b‖ ^ 2 = 1 := by
    have h1 := hP_det
    rw [Matrix.det_fin_two, h00_re, h11_re, h10_eq,
      show b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) by rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow],
      ← Complex.ofReal_mul, ← Complex.ofReal_sub] at h1
    exact Complex.ofReal_injective (by simpa using h1)
  have hdisc_nn : 0 ≤ (p0 - p1) ^ 2 + 4 * ‖b‖ ^ 2 := by positivity
  have htr_ge : 2 ≤ p0 + p1 := by nlinarith [sq_nonneg (p0 - p1), sq_nonneg ‖b‖, hdet_r]
  set s : ℝ := Real.sqrt ((p0 - p1) ^ 2 + 4 * ‖b‖ ^ 2)
  have hs_sq : s ^ 2 = (p0 - p1) ^ 2 + 4 * ‖b‖ ^ 2 := Real.sq_sqrt hdisc_nn
  set lam : ℝ := (p0 + p1 + s) / 2
  have hlam_ge : 1 ≤ lam := by dsimp [lam]; linarith [Real.sqrt_nonneg ((p0 - p1) ^ 2 + 4 * ‖b‖ ^ 2)]
  have hlam_pos : 0 < lam := by linarith
  have hlam_eq : lam ^ 2 - (p0 + p1) * lam + 1 = 0 := by
    dsimp [lam]; nlinarith [hs_sq, hdet_r]
  have hlam_ge_p0 : p0 ≤ lam := by
    have h1 : p0 - p1 ≤ s := by
      have : (p0 - p1) ^ 2 ≤ s ^ 2 := by nlinarith [sq_nonneg ‖b‖, hs_sq]
      nlinarith [Real.sqrt_nonneg ((p0 - p1) ^ 2 + 4 * ‖b‖ ^ 2)]
    dsimp [lam]; linarith
  have hex_k1 : ∃ k₁ : SU2, k₁.1.1ᴴ * P * k₁.1.1 = !![((lam : ℝ) : ℂ), 0; 0, ((lam⁻¹ : ℝ) : ℂ)] := by
    by_cases hb : b = 0
    · have hprod : p0 * p1 = 1 := by rw [hb, norm_zero, zero_pow two_ne_zero, sub_zero] at hdet_r; exact hdet_r
      have hlam_cases : lam = p0 ∨ lam = p1 := by
        have hfac : (lam - p0) * (lam - p1) = 0 := by linear_combination hlam_eq + hprod
        rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> linarith
      rcases hlam_cases with hlp0 | hlp1
      · refine ⟨1, ?_⟩
        have hp1_eq : p1 = lam⁻¹ := eq_inv_of_mul_eq_one_right (by rw [hlp0]; exact hprod)
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [h00_re, h11_re, h10_eq, b, hb, hlp0, hp1_eq]
      · let J : SU2 := ⟨⟨!![0, (1 : ℂ); -1, 0], by rw [Matrix.det_fin_two]; simp⟩, by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]⟩
        refine ⟨J, ?_⟩
        have hp0_eq : p0 = lam⁻¹ := eq_inv_of_mul_eq_one_left (by rw [hlp1]; exact hprod)
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
            h00_re, h11_re, h10_eq, b, hb, hlp1, hp0_eq]
    · set w0 : ℂ := b
      set w1 : ℂ := ((lam - p0 : ℝ) : ℂ)
      have hw_pos : 0 < ‖w0‖ ^ 2 + ‖w1‖ ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hb)) (sq_nonneg _)
      set n : ℝ := Real.sqrt (‖w0‖ ^ 2 + ‖w1‖ ^ 2)
      have hn_pos : 0 < n := Real.sqrt_pos.mpr hw_pos
      have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
      set v0 : ℂ := w0 / (n : ℂ)
      set v1 : ℂ := w1 / (n : ℂ)
      have hms (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      have hv_norm : ‖v0‖ ^ 2 + ‖v1‖ ^ 2 = 1 := by
        simp only [v0, v1, norm_div, Complex.norm_real, Real.norm_of_nonneg hn_pos.le, div_pow, ← add_div]
        rw [show n ^ 2 = ‖w0‖ ^ 2 + ‖w1‖ ^ 2 from Real.sq_sqrt hw_pos.le, div_self hw_pos.ne']
      have hv_one : v0 * star v0 + v1 * star v1 = 1 := by
        rw [hms, hms, ← Complex.ofReal_add, hv_norm, Complex.ofReal_one]
      have hv_one_conj : v0 * starRingEnd ℂ v0 + v1 * starRingEnd ℂ v1 = 1 := by
        simpa [Complex.star_def] using hv_one
      let k₁ : SU2 := ⟨⟨!![v0, -star v1; v1, star v0], by
        rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one]; linear_combination hv_one⟩, by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
          first | linear_combination hv_one_conj | ring⟩
      refine ⟨k₁, ?_⟩
      have heig0 : P 0 0 * v0 + P 0 1 * v1 = (lam : ℂ) * v0 := by
        rw [h00_re]; simp only [v0, v1, w0, w1, b]; field_simp [hn_ne]; push_cast; ring
      have heig1 : P 1 0 * v0 + P 1 1 * v1 = (lam : ℂ) * v1 := by
        rw [h10_eq, h11_re]; simp only [v0, v1, w0, w1]
        have hbb : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
        have halg : ((‖b‖ ^ 2 : ℝ) : ℂ) + (p1 : ℂ) * ((lam - p0 : ℝ) : ℂ) = (lam : ℂ) * ((lam - p0 : ℝ) : ℂ) := by
          have hr : ‖b‖ ^ 2 + p1 * (lam - p0) = lam * (lam - p0) := by linear_combination -hlam_eq - hdet_r
          exact_mod_cast hr
        field_simp [hn_ne]; rw [show star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) from hbb]; linear_combination halg
      have hlam_inv_eq : (p0 + p1 - lam : ℝ) = lam⁻¹ := by
        apply eq_inv_of_mul_eq_one_left; linear_combination -hlam_eq
      have heig0' : P 0 0 * (-star v1) + P 0 1 * star v0 = ((lam⁻¹ : ℝ) : ℂ) * (-star v1) := by
        have h1 : (p0 : ℂ) * (-star v1) + b * star v0 = ((p0 + p1 - lam : ℝ) : ℂ) * (-star v1) := by
          simp only [v0, v1, w0, w1, star_div₀]
          have hbb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
          have halg : -((p0 : ℂ) * ((lam - p0 : ℝ) : ℂ)) + ((‖b‖ ^ 2 : ℝ) : ℂ) =
              -((p0 + p1 - lam : ℝ) : ℂ) * ((lam - p0 : ℝ) : ℂ) := by
            have hr : -(p0 * (lam - p0)) + ‖b‖ ^ 2 = -(p0 + p1 - lam) * (lam - p0) := by
              linear_combination -hlam_eq - hdet_r
            exact_mod_cast hr
          rw [show star ((n : ℂ)) = (n : ℂ) by simp, show star (((lam - p0 : ℝ) : ℂ)) = ((lam - p0 : ℝ) : ℂ) by simp]
          field_simp [hn_ne]; rw [hbb]; linear_combination halg
        rw [h00_re, ← hlam_inv_eq]; exact h1
      have heig1' : P 1 0 * (-star v1) + P 1 1 * star v0 = ((lam⁻¹ : ℝ) : ℂ) * star v0 := by
        have h1 : star b * (-star v1) + (p1 : ℂ) * star v0 = ((p0 + p1 - lam : ℝ) : ℂ) * star v0 := by
          simp only [v0, v1, w0, w1, star_div₀, show star (n : ℂ) = (n : ℂ) by simp,
            show star (((lam - p0 : ℝ) : ℂ)) = ((lam - p0 : ℝ) : ℂ) by simp]
          field_simp [hn_ne]; push_cast; ring
        rw [h10_eq, h11_re, ← hlam_inv_eq]; exact h1
      have hPk : P * k₁.1.1 = k₁.1.1 * !![((lam : ℝ) : ℂ), 0; 0, ((lam⁻¹ : ℝ) : ℂ)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [k₁, Matrix.mul_apply, Fin.sum_univ_two]
        · exact heig0.trans (mul_comm _ _)
        · simpa [Complex.star_def, Complex.ofReal_inv] using heig0'.trans (mul_comm _ _)
        · exact heig1.trans (mul_comm _ _)
        · simpa [Complex.star_def, Complex.ofReal_inv] using heig1'.trans (mul_comm _ _)
      calc k₁.1.1ᴴ * P * k₁.1.1 = k₁.1.1ᴴ * (P * k₁.1.1) := Matrix.mul_assoc _ _ _
        _ = k₁.1.1ᴴ * (k₁.1.1 * !![((lam : ℝ) : ℂ), 0; 0, ((lam⁻¹ : ℝ) : ℂ)]) := by rw [hPk]
        _ = (k₁.1.1ᴴ * k₁.1.1) * !![((lam : ℝ) : ℂ), 0; 0, ((lam⁻¹ : ℝ) : ℂ)] := (Matrix.mul_assoc _ _ _).symm
        _ = !![((lam : ℝ) : ℂ), 0; 0, ((lam⁻¹ : ℝ) : ℂ)] := by rw [mul_eq_one_comm.mp k₁.2, Matrix.one_mul]
  obtain ⟨k₁, hk₁⟩ := hex_k1
  set t : ℝ := Real.log lam / 2
  have hexp2 : Complex.exp (t : ℂ) * Complex.exp (t : ℂ) = (lam : ℂ) := by
    rw [← Complex.exp_add, ← Complex.ofReal_add, ← Complex.ofReal_exp,
      show t + t = Real.log lam by dsimp [t]; ring, Real.exp_log hlam_pos]
  have hexp2_neg : Complex.exp (-(t : ℂ)) * Complex.exp (-(t : ℂ)) = ((lam⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.exp_add, ← neg_add, ← Complex.ofReal_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      show -(t + t) = -Real.log lam by dsimp [t]; ring, Real.exp_neg, Real.exp_log hlam_pos]
  have hD_sq : (sl2cDiagBoost t).1 * (sl2cDiagBoost t).1 = !![((lam : ℝ) : ℂ), 0; 0, ((lam⁻¹ : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cDiagBoost, Matrix.mul_apply, Fin.sum_univ_two, hexp2, hexp2_neg]
  let M₂ : SL2C := (sl2cDiagBoost t)⁻¹ * k₁.1⁻¹ * A
  have hk₁_inv : (k₁.1⁻¹).1 = k₁.1.1ᴴ := by
    have h1 : (k₁.1⁻¹).1 * k₁.1.1 = 1 := congr_arg Subtype.val (inv_mul_cancel k₁.1)
    calc (k₁.1⁻¹).1 = (k₁.1⁻¹).1 * (k₁.1.1 * k₁.1.1ᴴ) := by rw [k₁.2, Matrix.mul_one]
      _ = ((k₁.1⁻¹).1 * k₁.1.1) * k₁.1.1ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = k₁.1.1ᴴ := by rw [h1, Matrix.one_mul]
  have hD_inv_herm : ((sl2cDiagBoost t)⁻¹).1ᴴ = ((sl2cDiagBoost t)⁻¹).1 := by
    have hinv : (sl2cDiagBoost t)⁻¹ = sl2cDiagBoost (-t) :=
      inv_eq_of_mul_eq_one_left (by rw [← sl2cDiagBoost_add, neg_add_cancel, sl2cDiagBoost_zero])
    rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2cDiagBoost, Matrix.conjTranspose_apply, ← Complex.exp_conj]
  have hM₂_unitary : M₂.1 * M₂.1ᴴ = 1 := by
    change ((sl2cDiagBoost t)⁻¹.1 * (k₁.1⁻¹).1 * A.1) * ((sl2cDiagBoost t)⁻¹.1 * (k₁.1⁻¹).1 * A.1)ᴴ = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hk₁_inv, Matrix.conjTranspose_conjTranspose, hD_inv_herm]
    have hDL : (sl2cDiagBoost t)⁻¹.1 * (sl2cDiagBoost t).1 = 1 :=
      congr_arg Subtype.val (inv_mul_cancel (sl2cDiagBoost t))
    have hDR : (sl2cDiagBoost t).1 * (sl2cDiagBoost t)⁻¹.1 = 1 :=
      congr_arg Subtype.val (mul_inv_cancel (sl2cDiagBoost t))
    calc (sl2cDiagBoost t)⁻¹.1 * k₁.1.1ᴴ * A.1 * (A.1ᴴ * (k₁.1.1 * (sl2cDiagBoost t)⁻¹.1))
        = (sl2cDiagBoost t)⁻¹.1 * (k₁.1.1ᴴ * P * k₁.1.1) * (sl2cDiagBoost t)⁻¹.1 := by simp only [P, Matrix.mul_assoc]
      _ = (sl2cDiagBoost t)⁻¹.1 * ((sl2cDiagBoost t).1 * (sl2cDiagBoost t).1) * (sl2cDiagBoost t)⁻¹.1 := by rw [hk₁, ← hD_sq]
      _ = ((sl2cDiagBoost t)⁻¹.1 * (sl2cDiagBoost t).1) * ((sl2cDiagBoost t).1 * (sl2cDiagBoost t)⁻¹.1) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDL, hDR, Matrix.one_mul]
  refine ⟨k₁, ⟨M₂, hM₂_unitary⟩, t, ?_⟩
  change A = k₁.1 * sl2cDiagBoost t * ((sl2cDiagBoost t)⁻¹ * k₁.1⁻¹ * A)
  group

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
