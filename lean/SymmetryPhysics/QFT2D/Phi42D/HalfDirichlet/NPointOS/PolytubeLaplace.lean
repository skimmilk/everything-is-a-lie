/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.PolytubeLaplaceBase
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanNPointBase

/-!
# Vladimirov–Laplace Representation Theorem for `DirHDTemperedNPointData k`

Establishes the exact lightcone-coordinate biholomorphism between the 2D `k`-variable forward tube
`ForwardTube2D k = {ζ : Fin k → ℂ × ℂ | ∀ j, |Im ζ_{j,2}| < Re ζ_{j,1}}` and the right-half-plane
polytube `RightPolytube (Fin k × Bool)`, and proves:

**Theorem (`polytubeLaplaceData`, `polytubeLaplaceData_tube_eq`):**
every jointly holomorphic function `W : (Fin k → ℂ × ℂ) → ℂ` on `ForwardTube2D k` satisfying a
joint polynomial boundary-growth bound
`‖W ζ‖ ≤ C * ∏ j, (1 + ‖ζ j‖)^P * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹)^Q`
is represented identically on `ForwardTube2D k` as `dirHDTemperedTube D ζ = W ζ` for an explicit
`D : DirHDTemperedNPointData k` with `derivOrder = P + 2`, continuous polynomially bounded
density, and Lebesgue-weighted forward-cone measure.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

/-! ### 1. Lightcone Coordinates Between `ForwardTube2D k` and `RightPolytube (Fin k × Bool)` -/

/-- Lightcone index type for `k` 2D spacetime separation variables (`false` = `+`, `true` = `-`). -/
abbrev LCIdx (k : ℕ) := Fin k × Bool

/-- Maps `ζ ∈ (ℂ × ℂ)^k` to lightcone coordinates `z_j^+ = (ζ_{j,1} - i ζ_{j,2}) / 2`,
`z_j^- = (ζ_{j,1} + i ζ_{j,2}) / 2`. -/
def tubeToLC {k : ℕ} (ζ : Fin k → ℂ × ℂ) (ι : LCIdx k) : ℂ :=
  if ι.2 then ((ζ ι.1).1 + I * (ζ ι.1).2) / 2 else ((ζ ι.1).1 - I * (ζ ι.1).2) / 2

/-- Inverse lightcone map `z ↦ (z_j^+ + z_j^-, i (z_j^+ - z_j^-))`. -/
def lcToTube {k : ℕ} (z : LCIdx k → ℂ) (j : Fin k) : ℂ × ℂ :=
  (z (j, false) + z (j, true), I * (z (j, false) - z (j, true)))

lemma lcToTube_tubeToLC {k : ℕ} (ζ : Fin k → ℂ × ℂ) : lcToTube (tubeToLC ζ) = ζ := by
  funext j; apply Prod.ext
  · change (((ζ j).1 - I * (ζ j).2) / 2 + ((ζ j).1 + I * (ζ j).2) / 2) = (ζ j).1; ring
  · change I * (((ζ j).1 - I * (ζ j).2) / 2 - ((ζ j).1 + I * (ζ j).2) / 2) = (ζ j).2
    linear_combination -(ζ j).2 * Complex.I_sq

lemma tubeToLC_lcToTube {k : ℕ} (z : LCIdx k → ℂ) : tubeToLC (lcToTube z) = z := by
  funext ⟨j, b⟩; cases b
  · change ((z (j, false) + z (j, true)) - I * (I * (z (j, false) - z (j, true)))) / 2 = z (j, false)
    linear_combination -(z (j, false) - z (j, true)) / 2 * Complex.I_sq
  · change ((z (j, false) + z (j, true)) + I * (I * (z (j, false) - z (j, true)))) / 2 = z (j, true)
    linear_combination (z (j, false) - z (j, true)) / 2 * Complex.I_sq

lemma differentiable_lcToTube (k : ℕ) : Differentiable ℂ (lcToTube (k := k)) :=
  differentiable_pi.mpr fun j => by
    unfold lcToTube
    exact ((differentiable_apply (j, false)).add (differentiable_apply (j, true))).prodMk
      ((differentiable_const I).mul ((differentiable_apply (j, false)).sub (differentiable_apply (j, true))))

lemma tubeToLC_mem_rightPolytube {k : ℕ} {ζ : Fin k → ℂ × ℂ} (hζ : ζ ∈ ForwardTube2D k) :
    tubeToLC ζ ∈ RightPolytube (LCIdx k) := by
  rintro ⟨j, b⟩
  have hj : |(ζ j).2.im| < (ζ j).1.re := hζ j
  cases b <;> dsimp [tubeToLC]
  · simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, zero_sub, sub_neg_eq_add]
    linarith [(abs_lt.mp hj).1]
  · simp only [Complex.div_ofNat_re, Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, zero_sub]
    linarith [(abs_lt.mp hj).2]

lemma lcToTube_margin {k : ℕ} (z : LCIdx k → ℂ) (j : Fin k) :
    (lcToTube z j).1.re - |(lcToTube z j).2.im| =
      2 * min (z (j, false)).re (z (j, true)).re := by
  dsimp only [lcToTube]
  simp only [Complex.add_re, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
    zero_add, Complex.sub_re]
  rcases le_total (z (j, false)).re (z (j, true)).re with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

lemma lcToTube_mem_forwardTube {k : ℕ} {z : LCIdx k → ℂ} (hz : z ∈ RightPolytube (LCIdx k)) :
    lcToTube z ∈ ForwardTube2D k := fun j => by
  have hm := lcToTube_margin z j
  have hpos : 0 < min (z (j, false)).re (z (j, true)).re := lt_min (hz (j, false)) (hz (j, true))
  change |(lcToTube z j).2.im| < (lcToTube z j).1.re
  linarith

lemma tubeDerivPoly_lcToTube {k : ℕ} (d : ℕ) (z : LCIdx k → ℂ) :
    tubeDerivPoly d (lcToTube z) =
      (4 : ℂ) ^ (k * d) * ∏ ι : LCIdx k, (z ι) ^ d := by
  unfold tubeDerivPoly
  have hsq (j : Fin k) :
      ((lcToTube z j).1 ^ 2 + (lcToTube z j).2 ^ 2) ^ d =
        (4 : ℂ) ^ d * ((z (j, false)) ^ d * (z (j, true)) ^ d) := by
    dsimp only [lcToTube]
    have h1 : (z (j, false) + z (j, true)) ^ 2 + (I * (z (j, false) - z (j, true))) ^ 2 =
        4 * (z (j, false) * z (j, true)) := by
      rw [mul_pow, Complex.I_sq]; ring
    rw [h1, mul_pow, mul_pow]
  simp_rw [hsq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm d k]
  congr 1
  rw [← Finset.prod_mul_distrib]
  change ∏ j : Fin k, z (j, false) ^ d * z (j, true) ^ d = ∏ ι : Fin k × Bool, z ι ^ d
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [mul_comm]

/-- Lightcone-to-momentum linear bijection `u ↦ E + i p = ((u⁺ + u⁻)/2) + i ((u⁺ - u⁻)/2)`. -/
def lcToMom {k : ℕ} (u : LCIdx k → ℝ) (j : Fin k) : ℂ :=
  ⟨(u (j, false) + u (j, true)) / 2, (u (j, false) - u (j, true)) / 2⟩

/-- Momentum-to-lightcone linear bijection `p ↦ (E + p, E - p)`. -/
def momToLC {k : ℕ} (p : Fin k → ℂ) (ι : LCIdx k) : ℝ :=
  if ι.2 then (p ι.1).re - (p ι.1).im else (p ι.1).re + (p ι.1).im

lemma momToLC_lcToMom {k : ℕ} (u : LCIdx k → ℝ) : momToLC (lcToMom u) = u := by
  funext ⟨j, b⟩; cases b <;> simp [momToLC, lcToMom] <;> ring

lemma lcToMom_momToLC {k : ℕ} (p : Fin k → ℂ) : lcToMom (momToLC p) = p := by
  funext j; apply Complex.ext <;> simp [lcToMom, momToLC]

lemma continuous_lcToMom (k : ℕ) : Continuous (lcToMom (k := k)) :=
  continuous_pi fun j => by
    have heq : (fun u : LCIdx k → ℝ => lcToMom u j) = fun u =>
        (((u (j, false) + u (j, true)) / 2 : ℝ) : ℂ) +
          (((u (j, false) - u (j, true)) / 2 : ℝ) : ℂ) * I := by
      funext u; apply Complex.ext <;> simp [lcToMom]
    rw [heq]; fun_prop

lemma continuous_momToLC (k : ℕ) : Continuous (momToLC (k := k)) :=
  continuous_pi fun ⟨j, b⟩ => by
    cases b <;> dsimp [momToLC] <;> fun_prop

lemma lcToMom_cone {k : ℕ} {u : LCIdx k → ℝ} (hu : ∀ ι, 0 ≤ u ι) (j : Fin k) :
    |(lcToMom u j).im| ≤ (lcToMom u j).re := by
  simp only [lcToMom, abs_le]
  have h1 := hu (j, false); have h2 := hu (j, true)
  constructor <;> linarith

lemma coneExpKernel_lc_eq {k : ℕ} (z : LCIdx k → ℂ) (u : LCIdx k → ℝ) :
    (∏ j : Fin k, coneExpKernel (lcToTube z j) (lcToMom u j)) =
      Complex.exp (-∑ ι : LCIdx k, z ι * (u ι : ℂ)) := by
  unfold coneExpKernel
  rw [← Complex.exp_sum]; congr 1
  rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  dsimp only [lcToTube, lcToMom]
  push_cast
  linear_combination ((z (j, false) - z (j, true)) * ((u (j, false) : ℂ) - (u (j, true) : ℂ)) / 2) * Complex.I_sq

/-! ### 2. Vladimirov–Laplace Representation Theorem (`polytubeLaplaceData`) -/

private lemma norm_div_polytube_bound {k P Q : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {W : (Fin k → ℂ × ℂ) → ℂ}
    (hW_bd : ∀ ζ ∈ ForwardTube2D k,
      ‖W ζ‖ ≤ C * ∏ j : Fin k, (1 + ‖ζ j‖) ^ P * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ Q)
    (σ t : LCIdx k → ℝ) (hσ : ∀ ι, 0 < σ ι) :
    let z : LCIdx k → ℂ := fun ι => (σ ι : ℂ) + (t ι : ℂ) * I
    ‖W (lcToTube z) / tubeDerivPoly (P + 2) (lcToTube z)‖ ≤
      C * ∏ ι : LCIdx k, (1 + (σ ι)⁻¹) ^ (P + Q) * ((σ ι) ^ 2 + (t ι) ^ 2)⁻¹ := by
  intro z
  have hz : z ∈ RightPolytube (LCIdx k) := fun ι => by simp [z, hσ ι]
  have hW_z := hW_bd (lcToTube z) (lcToTube_mem_forwardTube hz)
  have h1norm (j : Fin k) : 1 + ‖lcToTube z j‖ ≤ (1 + ‖z (j, false)‖) * (1 + ‖z (j, true)‖) := by
    have hfst : ‖(lcToTube z j).1‖ ≤ ‖z (j, false)‖ + ‖z (j, true)‖ := norm_add_le _ _
    have hsnd : ‖(lcToTube z j).2‖ ≤ ‖z (j, false)‖ + ‖z (j, true)‖ := by
      dsimp only [lcToTube]; rw [norm_mul, Complex.norm_I, one_mul]; exact norm_sub_le _ _
    have hmax : ‖lcToTube z j‖ ≤ ‖z (j, false)‖ + ‖z (j, true)‖ := max_le hfst hsnd
    nlinarith [norm_nonneg (z (j, false)), norm_nonneg (z (j, true))]
  have h1marg (j : Fin k) :
      1 + ((lcToTube z j).1.re - |(lcToTube z j).2.im|)⁻¹ ≤
        (1 + (σ (j, false))⁻¹) * (1 + (σ (j, true))⁻¹) := by
    rw [lcToTube_margin]
    have hre1 : (z (j, false)).re = σ (j, false) := by simp [z]
    have hre2 : (z (j, true)).re = σ (j, true) := by simp [z]
    rw [hre1, hre2]
    have ha := hσ (j, false); have hb := hσ (j, true)
    have hmin_pos : 0 < min (σ (j, false)) (σ (j, true)) := lt_min ha hb
    have h2le : (2 * min (σ (j, false)) (σ (j, true)))⁻¹ ≤ (min (σ (j, false)) (σ (j, true)))⁻¹ :=
      inv_anti₀ hmin_pos (by linarith)
    have hmin_inv : (min (σ (j, false)) (σ (j, true)))⁻¹ ≤ (σ (j, false))⁻¹ + (σ (j, true))⁻¹ := by
      rcases le_total (σ (j, false)) (σ (j, true)) with h | h
      · rw [min_eq_left h]; linarith [inv_pos.mpr hb]
      · rw [min_eq_right h]; linarith [inv_pos.mpr ha]
    nlinarith [inv_pos.mpr ha, inv_pos.mpr hb]
  have hnum : ‖W (lcToTube z)‖ ≤
      C * ∏ ι : LCIdx k, (1 + ‖z ι‖) ^ P * (1 + (σ ι)⁻¹) ^ Q := by
    refine hW_z.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [Fintype.prod_prod_type]
    refine Finset.prod_le_prod (fun j _ => by
      have hpos : 0 < (lcToTube z j).1.re - |(lcToTube z j).2.im| := sub_pos.mpr (lcToTube_mem_forwardTube hz j)
      positivity) fun j _ => ?_
    rw [Fintype.prod_bool]
    have hP := pow_le_pow_left₀ (by positivity) (h1norm j) P
    have hQ := pow_le_pow_left₀ (by
      have hpos : 0 < (lcToTube z j).1.re - |(lcToTube z j).2.im| := sub_pos.mpr (lcToTube_mem_forwardTube hz j)
      positivity) (h1marg j) Q
    rw [mul_pow] at hP hQ
    calc (1 + ‖lcToTube z j‖) ^ P * (1 + ((lcToTube z j).1.re - |(lcToTube z j).2.im|)⁻¹) ^ Q
        ≤ ((1 + ‖z (j, false)‖) ^ P * (1 + ‖z (j, true)‖) ^ P) *
            ((1 + (σ (j, false))⁻¹) ^ Q * (1 + (σ (j, true))⁻¹) ^ Q) :=
          mul_le_mul hP hQ (by
            have hpos : 0 < (lcToTube z j).1.re - |(lcToTube z j).2.im| := sub_pos.mpr (lcToTube_mem_forwardTube hz j)
            positivity) (by positivity)
      _ = ((1 + ‖z (j, true)‖) ^ P * (1 + (σ (j, true))⁻¹) ^ Q) *
            ((1 + ‖z (j, false)‖) ^ P * (1 + (σ (j, false))⁻¹) ^ Q) := by ring
  have hden : ∏ ι : LCIdx k, ‖z ι‖ ^ (P + 2) ≤ ‖tubeDerivPoly (P + 2) (lcToTube z)‖ := by
    rw [tubeDerivPoly_lcToTube, norm_mul, norm_pow, Complex.norm_ofNat, norm_prod]
    simp_rw [norm_pow]
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (k * (P + 2)) := one_le_pow₀ (by norm_num)
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity) h4
  have hden_pos : 0 < ∏ ι : LCIdx k, ‖z ι‖ ^ (P + 2) :=
    Finset.prod_pos fun ι _ => pow_pos (norm_pos_iff.mpr (fun h0 => by
      have := congr_arg Complex.re h0; simp [z] at this; linarith [hσ ι])) _
  rw [norm_div]
  calc ‖W (lcToTube z)‖ / ‖tubeDerivPoly (P + 2) (lcToTube z)‖
      ≤ (C * ∏ ι : LCIdx k, (1 + ‖z ι‖) ^ P * (1 + (σ ι)⁻¹) ^ Q) / ∏ ι : LCIdx k, ‖z ι‖ ^ (P + 2) :=
        div_le_div₀ (mul_nonneg hC (Finset.prod_nonneg fun ι _ => by have := hσ ι; positivity))
          hnum hden_pos hden
    _ = C * ∏ ι : LCIdx k, ((1 + ‖z ι‖) ^ P * (1 + (σ ι)⁻¹) ^ Q / ‖z ι‖ ^ (P + 2)) := by
        have hdiv : (∏ ι : LCIdx k, (1 + ‖z ι‖) ^ P * (1 + (σ ι)⁻¹) ^ Q) / ∏ ι : LCIdx k, ‖z ι‖ ^ (P + 2) =
            ∏ ι : LCIdx k, ((1 + ‖z ι‖) ^ P * (1 + (σ ι)⁻¹) ^ Q / ‖z ι‖ ^ (P + 2)) :=
          (Finset.prod_div_distrib
            (fun ι : LCIdx k => (1 + ‖z ι‖) ^ P * (1 + (σ ι)⁻¹) ^ Q)
            (fun ι : LCIdx k => ‖z ι‖ ^ (P + 2))).symm
        rw [mul_div_assoc, hdiv]
    _ ≤ C * ∏ ι : LCIdx k, (1 + (σ ι)⁻¹) ^ (P + Q) * ((σ ι) ^ 2 + (t ι) ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun ι _ => by have := hσ ι; positivity) fun ι _ => ?_) hC
        have hnz_pos : 0 < ‖z ι‖ := norm_pos_iff.mpr fun h0 => by
          have := congr_arg Complex.re h0; simp [z] at this; linarith [hσ ι]
        have hσ_le : σ ι ≤ ‖z ι‖ := by
          have hre := Complex.re_le_norm (z ι); simpa [z] using hre
        have h1z : 1 + ‖z ι‖ ≤ (1 + (σ ι)⁻¹) * ‖z ι‖ := by
          have h1 : 1 ≤ (σ ι)⁻¹ * ‖z ι‖ := (inv_mul_eq_div (σ ι) ‖z ι‖).symm ▸ (one_le_div (hσ ι)).mpr hσ_le
          linarith
        have h1zP : (1 + ‖z ι‖) ^ P ≤ (1 + (σ ι)⁻¹) ^ P * ‖z ι‖ ^ P := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1z P
        have hsq_eq : ‖z ι‖ ^ 2 = (σ ι) ^ 2 + (t ι) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z, sq]
        rw [pow_add (1 + (σ ι)⁻¹) P Q, div_le_iff₀ (pow_pos hnz_pos (P + 2)), pow_add ‖z ι‖ P 2, hsq_eq]
        have hpos_sq : 0 < (σ ι) ^ 2 + (t ι) ^ 2 := by have := hσ ι; positivity
        calc (1 + ‖z ι‖) ^ P * (1 + (σ ι)⁻¹) ^ Q
            ≤ ((1 + (σ ι)⁻¹) ^ P * ‖z ι‖ ^ P) * (1 + (σ ι)⁻¹) ^ Q :=
              mul_le_mul_of_nonneg_right h1zP (by have := hσ ι; positivity)
          _ = (1 + (σ ι)⁻¹) ^ P * (1 + (σ ι)⁻¹) ^ Q * ((σ ι) ^ 2 + (t ι) ^ 2)⁻¹ *
                (‖z ι‖ ^ P * ((σ ι) ^ 2 + (t ι) ^ 2)) := by
              field_simp [hpos_sq.ne']

/-- **Vladimirov–Laplace Representation Theorem for `DirHDTemperedNPointData k`:**
every jointly holomorphic, polynomially bounded function `W` on `ForwardTube2D k` is represented
identically on `ForwardTube2D k` as `dirHDTemperedTube D ζ = W ζ` for an explicit
`D : DirHDTemperedNPointData k` with `derivOrder = P + 2`. -/
def polytubeLaplaceData {k P Q : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {W : (Fin k → ℂ × ℂ) → ℂ}
    (hW_diff : DifferentiableOn ℂ W (ForwardTube2D k))
    (hW_bd : ∀ ζ ∈ ForwardTube2D k,
      ‖W ζ‖ ≤ C * ∏ j : Fin k, (1 + ‖ζ j‖) ^ P * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ Q) :
    DirHDTemperedNPointData k :=
  let d : ℕ := P + 2
  let M : ℕ := P + Q
  let H : (LCIdx k → ℂ) → ℂ := fun z => W (lcToTube z) / tubeDerivPoly d (lcToTube z)
  have hH_diff : DifferentiableOn ℂ H (RightPolytube (LCIdx k)) := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun w => W (lcToTube w)) z :=
      DifferentiableAt.comp z
        (hW_diff.differentiableAt ((isOpen_forwardTube2D k).mem_nhds (lcToTube_mem_forwardTube hz)))
        (differentiable_lcToTube k z)
    have h2 : DifferentiableAt ℂ (fun w => tubeDerivPoly d (lcToTube w)) z :=
      ((differentiable_tubeDerivPoly d).comp (differentiable_lcToTube k)) z
    have hne : tubeDerivPoly d (lcToTube z) ≠ 0 := by
      rw [tubeDerivPoly_lcToTube]
      refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun ι _ => ?_)
      exact pow_ne_zero _ fun h0 => by have := congr_arg Complex.re h0; simp at this; linarith [hz ι]
    have hdiv : DifferentiableAt ℂ (fun w => W (lcToTube w) * (tubeDerivPoly d (lcToTube w))⁻¹) z :=
      h1.mul ((differentiableAt_inv hne).comp z h2)
    simpa only [H, div_eq_mul_inv] using hdiv.differentiableWithinAt
  have hH_bd : ∀ (σ t : LCIdx k → ℝ), (∀ ι, 0 < σ ι) →
      ‖H (fun ι => (σ ι : ℂ) + (t ι : ℂ) * I)‖ ≤
        C * ∏ ι : LCIdx k, (1 + (σ ι)⁻¹) ^ M * ((σ ι) ^ 2 + (t ι) ^ 2)⁻¹ :=
    fun σ t hσ => norm_div_polytube_bound hC hW_bd σ t hσ
  let F : (LCIdx k → ℝ) → ℂ := polytubeInvLaplace H
  let orthant : Set (LCIdx k → ℝ) := {u | ∀ ι, 0 ≤ u ι}
  have horth_m : MeasurableSet orthant := by
    have heq : orthant = ⋂ ι : LCIdx k, (fun u : LCIdx k → ℝ => u ι) ⁻¹' Set.Ici 0 := by
      ext u; simp [orthant]
    rw [heq]; exact MeasurableSet.iInter fun ι => measurableSet_Ici.preimage (measurable_pi_apply ι)
  let weight : (LCIdx k → ℝ) → ℝ := fun u => ∏ ι : LCIdx k, (1 + max (u ι) 0) ^ (M + 1)
  have hw_m : Measurable weight :=
    Finset.measurable_prod Finset.univ fun ι _ =>
      (measurable_const.add ((measurable_pi_apply ι).max measurable_const)).pow_const _
  let μ_orth : Measure (LCIdx k → ℝ) :=
    ((volume : Measure (LCIdx k → ℝ)).restrict orthant).withDensity fun u => ENNReal.ofReal (weight u)
  let C₁ : ℝ := C * (Real.exp 1 * (2 : ℝ) ^ M) ^ Fintype.card (LCIdx k)
  { derivOrder := d
    ν := μ_orth.map lcToMom
    coneSupp := by
      have hms : MeasurableSet {p : Fin k → ℂ | ∀ j : Fin k, |(p j).im| ≤ (p j).re} := by
        rw [show {p : Fin k → ℂ | ∀ j : Fin k, |(p j).im| ≤ (p j).re} =
            ⋂ j : Fin k, {p : Fin k → ℂ | |(p j).im| ≤ (p j).re} by ext; simp]
        exact MeasurableSet.iInter fun j => measurableSet_le
          ((Complex.continuous_im.comp (continuous_apply j)).abs.measurable)
          (Complex.continuous_re.comp (continuous_apply j)).measurable
      refine (ae_map_iff (continuous_lcToMom k).measurable.aemeasurable hms).mpr ?_
      exact (withDensity_absolutelyContinuous _ _).ae_le
        ((ae_restrict_mem horth_m).mono fun u hu => lcToMom_cone hu)
    deg := 2 * (M + 1) + 4
    tempered := by
      have hmf : Measurable (fun p : Fin k → ℂ => ∏ j : Fin k, (1 + (p j).re)⁻¹ ^ (2 * (M + 1) + 4)) :=
        Finset.measurable_prod Finset.univ fun j _ =>
          (measurable_const.add (Complex.continuous_re.comp (continuous_apply j)).measurable).inv.pow_const _
      rw [integrable_map_measure hmf.aestronglyMeasurable (continuous_lcToMom k).measurable.aemeasurable]
      change Integrable ((fun p : Fin k → ℂ => ∏ j : Fin k, (1 + (p j).re)⁻¹ ^ (2 * (M + 1) + 4)) ∘ lcToMom)
        (((volume : Measure (LCIdx k → ℝ)).restrict orthant).withDensity (ENNReal.ofReal ∘ weight))
      rw [integrable_withDensity_iff_integrable_smul₀' (ENNReal.measurable_ofReal.comp hw_m).aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have h1d : Integrable (fun r : ℝ => if 0 ≤ r then (1 + r)⁻¹ ^ 2 else 0) volume := by
        have hpos : IntegrableOn (fun r : ℝ => (1 + r)⁻¹ ^ 2) (Set.Ici 0) volume := by
          have hdom : IntegrableOn (fun r : ℝ => 2 * (1 + r ^ 2)⁻¹) (Set.Ici 0) volume :=
            (integrable_inv_one_add_sq.const_mul 2).integrableOn
          refine hdom.mono' (by
            have hcont : ContinuousOn (fun r : ℝ => (1 + r)⁻¹ ^ 2) (Set.Ici 0) :=
              ((continuousOn_const.add continuousOn_id).inv₀ fun r hr =>
                (by linarith [Set.mem_Ici.mp hr] : (0 : ℝ) < 1 + r).ne').pow 2
            exact hcont.aestronglyMeasurable measurableSet_Ici)
            ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun r (hr : 0 ≤ r) => ?_))
          rw [Real.norm_of_nonneg (by positivity), inv_pow]
          have h1 : 1 + r ^ 2 ≤ 2 * (1 + r) ^ 2 := by nlinarith
          have hpos1 : 0 < 1 + r ^ 2 := by positivity
          have hpos2 : 0 < (1 + r) ^ 2 := by positivity
          have hle := inv_anti₀ hpos1 h1
          rw [mul_inv] at hle
          calc ((1 + r) ^ 2)⁻¹ = 2 * (2⁻¹ * ((1 + r) ^ 2)⁻¹) := by ring
            _ ≤ 2 * (1 + r ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hle zero_le_two
        rw [← integrable_indicator_iff measurableSet_Ici] at hpos
        exact hpos.congr (ae_of_all _ fun r => by by_cases hr : 0 ≤ r <;> simp [hr])
      let K_deg : ℝ := ((4 : ℝ) ^ (M + 1 + 2)) ^ k
      have hdom_all : Integrable (fun u : LCIdx k → ℝ => K_deg * ∏ ι : LCIdx k, if 0 ≤ u ι then (1 + u ι)⁻¹ ^ 2 else 0)
          (volume.restrict orthant) :=
        ((Integrable.fintype_prod fun _ : LCIdx k => h1d).const_mul K_deg).integrableOn
      refine hdom_all.mono' ?_ ((ae_restrict_mem horth_m).mono fun u hu => ?_)
      · exact ((ENNReal.measurable_ofReal.comp hw_m).ennreal_toReal.aestronglyMeasurable.smul
          (hmf.comp (continuous_lcToMom k).measurable).aestronglyMeasurable)
      · dsimp only [Function.comp_apply]
        have hw_nn : 0 ≤ weight u := Finset.prod_nonneg fun ι _ => by positivity
        rw [ENNReal.toReal_ofReal hw_nn, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hw_nn
          (Finset.prod_nonneg fun j _ => by have := (abs_nonneg _).trans (lcToMom_cone hu j); positivity))]
        have hfac (j : Fin k) :
            (1 + max (u (j, false)) 0) ^ (M + 1) * (1 + max (u (j, true)) 0) ^ (M + 1) *
              (1 + (lcToMom u j).re)⁻¹ ^ (2 * (M + 1) + 4) ≤
            (4 : ℝ) ^ (M + 1 + 2) * ((1 + u (j, false))⁻¹ ^ 2 * (1 + u (j, true))⁻¹ ^ 2) := by
          have ha := hu (j, false); have hb := hu (j, true)
          rw [max_eq_left ha, max_eq_left hb]
          have hE : (lcToMom u j).re = (u (j, false) + u (j, true)) / 2 := rfl
          have h1a : 1 + u (j, false) ≤ 2 * (1 + (lcToMom u j).re) := by rw [hE]; linarith
          have h1b : 1 + u (j, true) ≤ 2 * (1 + (lcToMom u j).re) := by rw [hE]; linarith
          have hprod_le : (1 + u (j, false)) * (1 + u (j, true)) ≤ 4 * (1 + (lcToMom u j).re) ^ 2 := by
            have := mul_le_mul h1a h1b (by linarith) (by rw [hE]; linarith); linarith
          have hpow := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hprod_le (M + 1 + 2)
          rw [mul_pow, mul_pow, ← pow_mul] at hpow
          have hEpos : 0 < (1 + (lcToMom u j).re) ^ (2 * (M + 1 + 2)) := by
            rw [hE]; exact pow_pos (by linarith) _
          have hpos_ab : 0 < (1 + u (j, false)) ^ 2 * (1 + u (j, true)) ^ 2 :=
            mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))
          rw [inv_pow, inv_pow, inv_pow, show 2 * (M + 1) + 4 = 2 * (M + 1 + 2) by omega,
            ← div_eq_mul_inv, div_le_iff₀ hEpos, ← mul_inv, mul_right_comm, ← div_eq_mul_inv,
            le_div_iff₀ hpos_ab]
          have hrew : (1 + u (j, false)) ^ (M + 1) * (1 + u (j, true)) ^ (M + 1) *
              ((1 + u (j, false)) ^ 2 * (1 + u (j, true)) ^ 2) =
              (1 + u (j, false)) ^ (M + 1 + 2) * (1 + u (j, true)) ^ (M + 1 + 2) := by
            rw [pow_add, pow_add]; ring
          rw [hrew]; linarith
        have hLHS : weight u * ∏ j : Fin k, (1 + (lcToMom u j).re)⁻¹ ^ (2 * (M + 1) + 4) =
            ∏ j : Fin k, ((1 + max (u (j, false)) 0) ^ (M + 1) * (1 + max (u (j, true)) 0) ^ (M + 1) *
              (1 + (lcToMom u j).re)⁻¹ ^ (2 * (M + 1) + 4)) := by
          dsimp only [weight]
          rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Fintype.prod_bool, mul_comm ((1 + max (u (j, true)) 0) ^ (M + 1))]
        have hRHS : K_deg * ∏ ι : LCIdx k, (if 0 ≤ u ι then (1 + u ι)⁻¹ ^ 2 else 0) =
            ∏ j : Fin k, ((4 : ℝ) ^ (M + 1 + 2) * ((1 + u (j, false))⁻¹ ^ 2 * (1 + u (j, true))⁻¹ ^ 2)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1; rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Fintype.prod_bool, if_pos (hu (j, true)), if_pos (hu (j, false)), mul_comm]
        rw [hLHS, hRHS]
        exact Finset.prod_le_prod (fun j _ => by
          have := (abs_nonneg _).trans (lcToMom_cone hu j); positivity) fun j _ => hfac j
    ρ := fun p => F (momToLC p) / (weight (momToLC p) : ℂ)
    ρ_meas := by
      have hFc : Continuous F := polytubeInvLaplace_continuous hH_diff hH_bd
      have h1 : Continuous (fun p : Fin k → ℂ => F (momToLC p)) := hFc.comp (continuous_momToLC k)
      have h2 : Measurable (fun p : Fin k → ℂ => (weight (momToLC p) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (hw_m.comp (continuous_momToLC k).measurable)
      exact (h1.measurable.div h2).aestronglyMeasurable
    ρ_bound := C₁
    ρ_bound_nonneg := mul_nonneg hC (by positivity)
    ρ_le := by
      have hms : MeasurableSet {p : Fin k → ℂ | ‖F (momToLC p) / (weight (momToLC p) : ℂ)‖ ≤ C₁} := by
        have hFc : Continuous F := polytubeInvLaplace_continuous hH_diff hH_bd
        exact measurableSet_le (((hFc.comp (continuous_momToLC k)).measurable.div
          (Complex.continuous_ofReal.measurable.comp (hw_m.comp (continuous_momToLC k).measurable))).norm)
          measurable_const
      refine (ae_map_iff (continuous_lcToMom k).measurable.aemeasurable hms).mpr ?_
      refine (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_mem horth_m).mono fun u hu => ?_)
      rw [momToLC_lcToMom, norm_div, Complex.norm_real]
      have hw_pos : 0 < weight u := Finset.prod_pos fun ι _ => by positivity
      rw [Real.norm_of_nonneg hw_pos.le, div_le_iff₀ hw_pos]
      have hpb := polytubeInvLaplace_poly_bound hH_diff hC hH_bd hu
      have hw_eq : weight u = ∏ ι : LCIdx k, (1 + u ι) ^ (M + 1) :=
        Finset.prod_congr rfl fun ι _ => by rw [max_eq_left (hu ι)]
      rw [hw_eq]; exact hpb }

/-- **Exact Representation Identity:** `dirHDTemperedTube (polytubeLaplaceData hC hW_diff hW_bd) ζ = W ζ`
for every `ζ ∈ ForwardTube2D k`. -/
theorem polytubeLaplaceData_tube_eq {k P Q : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {W : (Fin k → ℂ × ℂ) → ℂ}
    (hW_diff : DifferentiableOn ℂ W (ForwardTube2D k))
    (hW_bd : ∀ ζ ∈ ForwardTube2D k,
      ‖W ζ‖ ≤ C * ∏ j : Fin k, (1 + ‖ζ j‖) ^ P * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ Q)
    {ζ : Fin k → ℂ × ℂ} (hζ : ζ ∈ ForwardTube2D k) :
    dirHDTemperedTube (polytubeLaplaceData hC hW_diff hW_bd) ζ = W ζ := by
  let d : ℕ := P + 2
  let M : ℕ := P + Q
  let H : (LCIdx k → ℂ) → ℂ := fun z => W (lcToTube z) / tubeDerivPoly d (lcToTube z)
  have hH_diff : DifferentiableOn ℂ H (RightPolytube (LCIdx k)) := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun w => W (lcToTube w)) z :=
      DifferentiableAt.comp z
        (hW_diff.differentiableAt ((isOpen_forwardTube2D k).mem_nhds (lcToTube_mem_forwardTube hz)))
        (differentiable_lcToTube k z)
    have h2 : DifferentiableAt ℂ (fun w => tubeDerivPoly d (lcToTube w)) z :=
      ((differentiable_tubeDerivPoly d).comp (differentiable_lcToTube k)) z
    have hne : tubeDerivPoly d (lcToTube z) ≠ 0 := by
      rw [tubeDerivPoly_lcToTube]
      refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun ι _ => ?_)
      exact pow_ne_zero _ fun h0 => by have := congr_arg Complex.re h0; simp at this; linarith [hz ι]
    have hdiv : DifferentiableAt ℂ (fun w => W (lcToTube w) * (tubeDerivPoly d (lcToTube w))⁻¹) z :=
      h1.mul ((differentiableAt_inv hne).comp z h2)
    simpa only [H, div_eq_mul_inv] using hdiv.differentiableWithinAt
  have hH_bd : ∀ (σ t : LCIdx k → ℝ), (∀ ι, 0 < σ ι) →
      ‖H (fun ι => (σ ι : ℂ) + (t ι : ℂ) * I)‖ ≤
        C * ∏ ι : LCIdx k, (1 + (σ ι)⁻¹) ^ M * ((σ ι) ^ 2 + (t ι) ^ 2)⁻¹ :=
    fun σ t hσ => norm_div_polytube_bound hC hW_bd σ t hσ
  let z : LCIdx k → ℂ := tubeToLC ζ
  have hz : z ∈ RightPolytube (LCIdx k) := tubeToLC_mem_rightPolytube hζ
  have hrecon := polytube_eq_laplace_of_invLaplace hH_diff hC hH_bd hz
  have htube_ne : tubeDerivPoly d ζ ≠ 0 := by
    rw [← lcToTube_tubeToLC ζ, tubeDerivPoly_lcToTube]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun ι _ => ?_)
    exact pow_ne_zero _ fun h0 => by have := congr_arg Complex.re h0; simp at this; linarith [hz ι]
  have hHz : tubeDerivPoly d ζ * H z = W ζ := by
    dsimp only [H, z]; rw [lcToTube_tubeToLC, mul_div_cancel₀ _ htube_ne]
  rw [← hHz, hrecon]
  unfold dirHDTemperedTube polytubeLaplaceData; dsimp only
  congr 1
  let weight : (LCIdx k → ℝ) → ℝ := fun u => ∏ ι : LCIdx k, (1 + max (u ι) 0) ^ (M + 1)
  have hw_m : Measurable weight :=
    Finset.measurable_prod Finset.univ fun ι _ =>
      (measurable_const.add ((measurable_pi_apply ι).max measurable_const)).pow_const _
  let orthant : Set (LCIdx k → ℝ) := {u | ∀ ι, 0 ≤ u ι}
  have horth_m : MeasurableSet orthant := by
    have heq : orthant = ⋂ ι : LCIdx k, (fun u : LCIdx k → ℝ => u ι) ⁻¹' Set.Ici 0 := by
      ext u; simp [orthant]
    rw [heq]; exact MeasurableSet.iInter fun ι => measurableSet_Ici.preimage (measurable_pi_apply ι)
  have hmeas_int : AEStronglyMeasurable
      (fun p : Fin k → ℂ => (polytubeInvLaplace H (momToLC p) / (weight (momToLC p) : ℂ)) *
        ∏ j : Fin k, coneExpKernel (ζ j) (p j))
      ((((volume : Measure (LCIdx k → ℝ)).restrict orthant).withDensity fun u => ENNReal.ofReal (weight u)).map lcToMom) := by
    have hFc : Continuous (polytubeInvLaplace H) := polytubeInvLaplace_continuous hH_diff hH_bd
    have h1 : Measurable (fun p : Fin k → ℂ => polytubeInvLaplace H (momToLC p) / (weight (momToLC p) : ℂ)) :=
      (hFc.comp (continuous_momToLC k)).measurable.div
        (Complex.continuous_ofReal.measurable.comp (hw_m.comp (continuous_momToLC k).measurable))
    have h2 : Continuous (fun p : Fin k → ℂ => ∏ j : Fin k, coneExpKernel (ζ j) (p j)) :=
      continuous_finsetProd Finset.univ fun j _ => by unfold coneExpKernel; fun_prop
    exact (h1.mul h2.measurable).aestronglyMeasurable
  rw [integral_map (continuous_lcToMom k).measurable.aemeasurable hmeas_int]
  change (∫ u : LCIdx k → ℝ,
      (polytubeInvLaplace H (momToLC (lcToMom u)) / (weight (momToLC (lcToMom u)) : ℂ)) *
        ∏ j : Fin k, coneExpKernel (ζ j) (lcToMom u j)
      ∂(((volume : Measure (LCIdx k → ℝ)).restrict orthant).withDensity (ENNReal.ofReal ∘ weight))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hw_m)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_indicator horth_m]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  by_cases hu : u ∈ orthant
  · rw [Set.indicator_of_mem hu]
    dsimp only [Function.comp_apply]
    have hw_pos : 0 < weight u := Finset.prod_pos fun ι _ => by positivity
    rw [ENNReal.toReal_ofReal hw_pos.le, Complex.real_smul, momToLC_lcToMom,
      ← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw_pos.ne')]
    congr 1
    rw [← lcToTube_tubeToLC ζ]
    exact coneExpKernel_lc_eq z u
  · rw [Set.indicator_of_notMem hu]
    have hnot : ¬ ∀ ι : LCIdx k, 0 ≤ u ι := hu
    push Not at hnot
    rcases hnot with ⟨ι₀, hι₀⟩
    have h0 : polytubeInvLaplace H u = 0 := polytubeInvLaplace_eq_zero_of_neg hH_diff hC hH_bd hι₀
    dsimp only; rw [h0, zero_mul]

end

end SymmetryPhysics.QFT2D.Phi42D
