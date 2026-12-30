/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanOSGrowth
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.GevreyBump
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.PolytubeLaplace

/-!
# Complex Positive-Time Polynomial Algebra and Shift Differentiability in `DirHDOSHilbertC`

Constructs the positive-time partial derivatives, the Gevrey-2 `PosTestFnR2` mollifier, the
complexified positive-time polynomial algebra `CPosPolyR2` with Leibniz lightcone derivatives
`D^+ = -(∂₁ + i ∂₂)` and `D^- = -(∂₁ - i ∂₂)`, and proves Fréchet differentiability of time
and space shifts in `DirHDOSHilbertC`:

1. `PosTestFnR2.partial1`, `PosTestFnR2.partial2`, `gevreyPosBump`, `gevreyPosBump_reflect1_shift`.
2. `TestFnR2.supNorm_translate_fst_sub_le`, `TestFnR2.supNorm_translate_snd_sub_le`,
   `TestFnR2.supNorm_translate_fst_diffQuot_le`, `TestFnR2.supNorm_translate_snd_diffQuot_le`.
3. `CPosPolyR2`, `dirHDOSMkCLin`, `dirHDOSMkCLin_inner`, `dirHDOSMkCLin_coneClosedC_real`.
4. `mkCLin_slot_linComb_norm_le`: uniform `E0'` Hilbert-norm bound for linear combinations in a
   single monomial slot.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-! ### 1. Positive-Time Partial Derivatives, Gevrey Bump, and Translation Difference Quotients -/

namespace PosTestFnR2

private lemma dirDeriv_posSupp (v : ℝ × ℝ) (f : PosTestFnR2) :
    ∀ x : ℝ × ℝ, x.1 ≤ 0 → (TestFnR2.dirDeriv v f.fn).toFun x = 0 := by
  have hlt : ∀ y : ℝ × ℝ, y.1 < 0 → (TestFnR2.dirDeriv v f.fn).toFun y = 0 := fun y hy => by
    have h0 : f.fn.toFun =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hy] with z hz
      exact f.posSupp z (le_of_lt hz)
    dsimp [TestFnR2.dirDeriv]; rw [h0.fderiv_eq, fderiv_const_apply]; rfl
  intro x hx
  rcases lt_or_eq_of_le hx with h | h
  · exact hlt x h
  · have ht : Tendsto (fun n : ℕ => (x.1 - 1 / ((n : ℝ) + 1), x.2)) atTop (𝓝 x) := by
      have h1 : Tendsto (fun n : ℕ => x.1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (x.1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.prodMk_nhds tendsto_const_nhds
    have hzero : ∀ n : ℕ, (TestFnR2.dirDeriv v f.fn).toFun (x.1 - 1 / ((n : ℝ) + 1), x.2) = 0 := fun n => by
      apply hlt
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp only; linarith
    exact tendsto_nhds_unique (((TestFnR2.dirDeriv v f.fn).continuous.continuousAt.tendsto.comp ht).congr hzero)
      tendsto_const_nhds

/-- First partial derivative `∂₁ f` preserving `PosTestFnR2`. -/
def partial1 (f : PosTestFnR2) : PosTestFnR2 where
  fn := f.fn.partial1
  posSupp := dirDeriv_posSupp (1, 0) f

/-- Second partial derivative `∂₂ f` preserving `PosTestFnR2`. -/
def partial2 (f : PosTestFnR2) : PosTestFnR2 where
  fn := f.fn.partial2
  posSupp := dirDeriv_posSupp (0, 1) f

lemma partial1_translate (a : ℝ × ℝ) (f : TestFnR2) :
    (f.translate a).partial1 = f.partial1.translate a := by
  ext x
  have h1 := (f.translate a).hasDerivAt_fst x
  have h2 : HasDerivAt (fun s => f.toFun (s - a.1, x.2 - a.2)) (f.partial1.toFun (x.1 - a.1, x.2 - a.2)) x.1 := by
    have hcomp := (f.hasDerivAt_fst (x.1 - a.1, x.2 - a.2)).comp x.1 ((hasDerivAt_id x.1).sub_const a.1)
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  exact h1.unique h2

lemma partial2_translate (a : ℝ × ℝ) (f : TestFnR2) :
    (f.translate a).partial2 = f.partial2.translate a := by
  ext x
  have h1 := (f.translate a).hasDerivAt_snd x
  have h2 : HasDerivAt (fun s => f.toFun (x.1 - a.1, s - a.2)) (f.partial2.toFun (x.1 - a.1, x.2 - a.2)) x.2 := by
    have hcomp := (f.hasDerivAt_snd (x.1 - a.1, x.2 - a.2)).comp x.2 ((hasDerivAt_id x.2).sub_const a.2)
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  exact h1.unique h2

lemma partial1_translateTime {t : ℝ} (ht : 0 ≤ t) (f : PosTestFnR2) :
    (f.translateTime t ht).partial1 = f.partial1.translateTime t ht := by
  ext x; exact congr_arg (fun g : TestFnR2 => g.toFun x) (partial1_translate (t, 0) f.fn)

lemma partial2_translateTime {t : ℝ} (ht : 0 ≤ t) (f : PosTestFnR2) :
    (f.translateTime t ht).partial2 = f.partial2.translateTime t ht := by
  ext x; exact congr_arg (fun g : TestFnR2 => g.toFun x) (partial2_translate (t, 0) f.fn)

lemma partial1_translateSpace (a : ℝ) (f : PosTestFnR2) :
    (f.translateSpace a).partial1 = f.partial1.translateSpace a := by
  ext x; exact congr_arg (fun g : TestFnR2 => g.toFun x) (partial1_translate (0, a) f.fn)

lemma partial2_translateSpace (a : ℝ) (f : PosTestFnR2) :
    (f.translateSpace a).partial2 = f.partial2.translateSpace a := by
  ext x; exact congr_arg (fun g : TestFnR2 => g.toFun x) (partial2_translate (0, a) f.fn)

end PosTestFnR2

/-- Normalized positive-time Gevrey-2 mollifier supported in `[0, ε] × [-ε/2, ε/2]`. -/
def gevreyPosBump (ε : ℝ) (hε : 0 < ε) : PosTestFnR2 where
  fn := (gevreyScaledBump ε hε).fn.translate (ε / 2, 0)
  posSupp := fun x hx => by
    change (gevreyScaledBump ε hε).fn.toFun (x.1 - ε / 2, x.2 - 0) = 0
    simp only [gevreyScaledBump, gevreyDiskBump, gevreyBump1D, gevreyRaw1D, mul_eq_zero]
    right; left; right; apply expNegInvGlue.zero_of_nonpos
    have h1 : ε⁻¹ * (x.1 - ε / 2) ≤ -(1 / 2 : ℝ) := by
      rw [← div_eq_inv_mul, div_le_iff₀ hε]; linarith
    nlinarith

lemma gevreyScaledBump_reflect1 (ε : ℝ) (hε : 0 < ε) :
    (gevreyScaledBump ε hε).fn.reflect1 = (gevreyScaledBump ε hε).fn := by
  ext x
  simp only [TestFnR2.reflect1_toFun, gevreyScaledBump, gevreyDiskBump, gevreyBump1D, gevreyRaw1D]
  congr 1; congr 1; congr 1; congr 1; ring

lemma gevreyPosBump_reflect1_shift (ε : ℝ) (hε : 0 < ε) :
    ((gevreyPosBump ε hε).fn.translate (-ε, 0)).reflect1 = (gevreyPosBump ε hε).fn := by
  ext x
  have hev := congr_arg (fun g : TestFnR2 => g.toFun (x.1 - ε / 2, x.2)) (gevreyScaledBump_reflect1 ε hε)
  simp only [TestFnR2.reflect1_toFun, TestFnR2.translate_toFun, gevreyPosBump] at hev ⊢
  have h1 : (-x.1 - -ε - ε / 2, x.2 - 0 - 0) = (-(x.1 - ε / 2), x.2) := by ext <;> ring
  have h2 : (x.1 - ε / 2, x.2 - 0) = (x.1 - ε / 2, x.2) := by ext <;> ring
  rw [h1, h2]; exact hev

lemma TestFnR2.supNorm_translate_fst_sub_le (f : TestFnR2) (t a h : ℝ) :
    (f.translate (t + h, a) - f.translate (t, a)).supNorm ≤ |h| * f.partial1.supNorm := by
  refine TestFnR2.supNorm_le _ fun x => ?_
  change |f.toFun (x.1 - (t + h), x.2 - a) - f.toFun (x.1 - t, x.2 - a)| ≤ |h| * f.partial1.supNorm
  let ψ : ℝ → ℝ := fun r => f.toFun (x.1 - r, x.2 - a)
  have hψ_d (r : ℝ) : HasDerivAt ψ (-f.partial1.toFun (x.1 - r, x.2 - a)) r := by
    have hc := (f.hasDerivAt_fst (x.1 - r, x.2 - a)).comp r ((hasDerivAt_const r x.1).sub (hasDerivAt_id r))
    have hc' : HasDerivAt ψ (f.partial1.toFun (x.1 - r, x.2 - a) * (0 - 1)) r := hc
    exact hc'.congr_deriv (by ring)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ)
    (f' := fun r => -f.partial1.toFun (x.1 - r, x.2 - a))
    (s := Set.uIcc t (t + h)) (C := f.partial1.supNorm)
    (fun r _ => (hψ_d r).hasDerivWithinAt)
    (fun r _ => by rw [Real.norm_eq_abs, abs_neg]; exact f.partial1.abs_le_supNorm _)
    (convex_uIcc t (t + h)) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [ψ, Real.norm_eq_abs, mul_comm] using hmvt

lemma TestFnR2.supNorm_translate_snd_sub_le (f : TestFnR2) (t a h : ℝ) :
    (f.translate (t, a + h) - f.translate (t, a)).supNorm ≤ |h| * f.partial2.supNorm := by
  refine TestFnR2.supNorm_le _ fun x => ?_
  change |f.toFun (x.1 - t, x.2 - (a + h)) - f.toFun (x.1 - t, x.2 - a)| ≤ |h| * f.partial2.supNorm
  let ψ : ℝ → ℝ := fun r => f.toFun (x.1 - t, x.2 - r)
  have hψ_d (r : ℝ) : HasDerivAt ψ (-f.partial2.toFun (x.1 - t, x.2 - r)) r := by
    have hc := (f.hasDerivAt_snd (x.1 - t, x.2 - r)).comp r ((hasDerivAt_const r x.2).sub (hasDerivAt_id r))
    have hc' : HasDerivAt ψ (f.partial2.toFun (x.1 - t, x.2 - r) * (0 - 1)) r := hc
    exact hc'.congr_deriv (by ring)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ)
    (f' := fun r => -f.partial2.toFun (x.1 - t, x.2 - r))
    (s := Set.uIcc a (a + h)) (C := f.partial2.supNorm)
    (fun r _ => (hψ_d r).hasDerivWithinAt)
    (fun r _ => by rw [Real.norm_eq_abs, abs_neg]; exact f.partial2.abs_le_supNorm _)
    (convex_uIcc a (a + h)) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [ψ, Real.norm_eq_abs, mul_comm] using hmvt

lemma TestFnR2.supNorm_translate_fst_diffQuot_le (f : TestFnR2) (t a h : ℝ) (hh : h ≠ 0) :
    ((h⁻¹) • (f.translate (t + h, a) - f.translate (t, a)) + f.partial1.translate (t, a)).supNorm ≤
      |h| * f.partial1.partial1.supNorm := by
  refine TestFnR2.supNorm_le _ fun x => ?_
  change |h⁻¹ * (f.toFun (x.1 - (t + h), x.2 - a) - f.toFun (x.1 - t, x.2 - a)) +
    f.partial1.toFun (x.1 - t, x.2 - a)| ≤ |h| * f.partial1.partial1.supNorm
  let φ : ℝ → ℝ := fun s => f.toFun (x.1 - s, x.2 - a) + (s - t) * f.partial1.toFun (x.1 - t, x.2 - a)
  have hφ_deriv (s : ℝ) : HasDerivAt φ
      (-f.partial1.toFun (x.1 - s, x.2 - a) + f.partial1.toFun (x.1 - t, x.2 - a)) s := by
    have hc := (f.hasDerivAt_fst (x.1 - s, x.2 - a)).comp s ((hasDerivAt_const s x.1).sub (hasDerivAt_id s))
    have hc' : HasDerivAt (fun r => f.toFun (x.1 - r, x.2 - a)) (f.partial1.toFun (x.1 - s, x.2 - a) * (0 - 1)) s := hc
    have h1 : HasDerivAt (fun r => f.toFun (x.1 - r, x.2 - a)) (-f.partial1.toFun (x.1 - s, x.2 - a)) s :=
      hc'.congr_deriv (by ring)
    have h2 : HasDerivAt (fun r => (r - t) * f.partial1.toFun (x.1 - t, x.2 - a)) (f.partial1.toFun (x.1 - t, x.2 - a)) s := by
      simpa [one_mul] using ((hasDerivAt_id s).sub_const t).mul_const (f.partial1.toFun (x.1 - t, x.2 - a))
    exact h1.add h2
  have hφ'_bd (s : ℝ) (hs : s ∈ Set.uIcc t (t + h)) :
      ‖-f.partial1.toFun (x.1 - s, x.2 - a) + f.partial1.toFun (x.1 - t, x.2 - a)‖ ≤
        |h| * f.partial1.partial1.supNorm := by
    have hst : |s - t| ≤ |h| := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have hsub := f.partial1.supNorm_translate_fst_sub_le t a (s - t)
    have hval := (f.partial1.translate (t + (s - t), a) - f.partial1.translate (t, a)).abs_le_supNorm x
    have heq : |(f.partial1.translate (t + (s - t), a) - f.partial1.translate (t, a)).toFun x| =
        ‖-f.partial1.toFun (x.1 - s, x.2 - a) + f.partial1.toFun (x.1 - t, x.2 - a)‖ := by
      rw [Real.norm_eq_abs, ← abs_neg]; congr 1
      change -(f.partial1.toFun (x.1 - (t + (s - t)), x.2 - a) - f.partial1.toFun (x.1 - t, x.2 - a)) = _
      rw [add_sub_cancel]; ring
    rw [← heq]
    exact (hval.trans hsub).trans (mul_le_mul_of_nonneg_right hst f.partial1.partial1.supNorm_nonneg)
  have hmain := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ)
    (s := Set.uIcc t (t + h)) (C := |h| * f.partial1.partial1.supNorm)
    (fun s _ => (hφ_deriv s).hasDerivWithinAt) hφ'_bd
    (convex_uIcc t (t + h)) Set.left_mem_uIcc Set.right_mem_uIcc
  have hdiff : φ (t + h) - φ t =
      h * (h⁻¹ * (f.toFun (x.1 - (t + h), x.2 - a) - f.toFun (x.1 - t, x.2 - a)) +
        f.partial1.toFun (x.1 - t, x.2 - a)) := by
    dsimp [φ]; field_simp [hh]; ring
  rw [hdiff, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, add_sub_cancel_left] at hmain
  exact le_of_mul_le_mul_left (by nlinarith : |h| * _ ≤ |h| * (|h| * f.partial1.partial1.supNorm)) (abs_pos.mpr hh)

lemma TestFnR2.supNorm_translate_snd_diffQuot_le (f : TestFnR2) (t a h : ℝ) (hh : h ≠ 0) :
    ((h⁻¹) • (f.translate (t, a + h) - f.translate (t, a)) + f.partial2.translate (t, a)).supNorm ≤
      |h| * f.partial2.partial2.supNorm := by
  refine TestFnR2.supNorm_le _ fun x => ?_
  change |h⁻¹ * (f.toFun (x.1 - t, x.2 - (a + h)) - f.toFun (x.1 - t, x.2 - a)) +
    f.partial2.toFun (x.1 - t, x.2 - a)| ≤ |h| * f.partial2.partial2.supNorm
  let φ : ℝ → ℝ := fun s => f.toFun (x.1 - t, x.2 - s) + (s - a) * f.partial2.toFun (x.1 - t, x.2 - a)
  have hφ_deriv (s : ℝ) : HasDerivAt φ
      (-f.partial2.toFun (x.1 - t, x.2 - s) + f.partial2.toFun (x.1 - t, x.2 - a)) s := by
    have hc := (f.hasDerivAt_snd (x.1 - t, x.2 - s)).comp s ((hasDerivAt_const s x.2).sub (hasDerivAt_id s))
    have hc' : HasDerivAt (fun r => f.toFun (x.1 - t, x.2 - r)) (f.partial2.toFun (x.1 - t, x.2 - s) * (0 - 1)) s := hc
    have h1 : HasDerivAt (fun r => f.toFun (x.1 - t, x.2 - r)) (-f.partial2.toFun (x.1 - t, x.2 - s)) s :=
      hc'.congr_deriv (by ring)
    have h2 : HasDerivAt (fun r => (r - a) * f.partial2.toFun (x.1 - t, x.2 - a)) (f.partial2.toFun (x.1 - t, x.2 - a)) s := by
      simpa [one_mul] using ((hasDerivAt_id s).sub_const a).mul_const (f.partial2.toFun (x.1 - t, x.2 - a))
    exact h1.add h2
  have hφ'_bd (s : ℝ) (hs : s ∈ Set.uIcc a (a + h)) :
      ‖-f.partial2.toFun (x.1 - t, x.2 - s) + f.partial2.toFun (x.1 - t, x.2 - a)‖ ≤
        |h| * f.partial2.partial2.supNorm := by
    have hst : |s - a| ≤ |h| := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have hsub := f.partial2.supNorm_translate_snd_sub_le t a (s - a)
    have hval := (f.partial2.translate (t, a + (s - a)) - f.partial2.translate (t, a)).abs_le_supNorm x
    have heq : |(f.partial2.translate (t, a + (s - a)) - f.partial2.translate (t, a)).toFun x| =
        ‖-f.partial2.toFun (x.1 - t, x.2 - s) + f.partial2.toFun (x.1 - t, x.2 - a)‖ := by
      rw [Real.norm_eq_abs, ← abs_neg]; congr 1
      change -(f.partial2.toFun (x.1 - t, x.2 - (a + (s - a))) - f.partial2.toFun (x.1 - t, x.2 - a)) = _
      rw [add_sub_cancel]; ring
    rw [← heq]
    exact (hval.trans hsub).trans (mul_le_mul_of_nonneg_right hst f.partial2.partial2.supNorm_nonneg)
  have hmain := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ)
    (s := Set.uIcc a (a + h)) (C := |h| * f.partial2.partial2.supNorm)
    (fun s _ => (hφ_deriv s).hasDerivWithinAt) hφ'_bd
    (convex_uIcc a (a + h)) Set.left_mem_uIcc Set.right_mem_uIcc
  have hdiff : φ (a + h) - φ a =
      h * (h⁻¹ * (f.toFun (x.1 - t, x.2 - (a + h)) - f.toFun (x.1 - t, x.2 - a)) +
        f.partial2.toFun (x.1 - t, x.2 - a)) := by
    dsimp [φ]; field_simp [hh]; ring
  rw [hdiff, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, add_sub_cancel_left] at hmain
  exact le_of_mul_le_mul_left (by nlinarith : |h| * _ ≤ |h| * (|h| * f.partial2.partial2.supNorm)) (abs_pos.mpr hh)

/-! ### 2. Complexified Positive-Time Polynomial Algebra and Leibniz Derivatives -/

/-- Finite complex linear combinations of positive-time field monomials. -/
abbrev CPosPolyR2 := (List PosTestFnR2) →₀ ℂ

namespace CPosPolyR2

/-- Spatial shift linear map `a ↦ (l ↦ l.map (translateSpace a))` on `CPosPolyR2`. -/
def spaceShift (a : ℝ) : CPosPolyR2 →ₗ[ℂ] CPosPolyR2 :=
  Finsupp.lmapDomain ℂ ℂ (List.map (PosTestFnR2.translateSpace a))

/-- Positive-time shift linear map `t ↦ (l ↦ l.map (translateTime t ht))` on `CPosPolyR2`. -/
def timeShift (t : ℝ) (ht : 0 ≤ t) : CPosPolyR2 →ₗ[ℂ] CPosPolyR2 :=
  Finsupp.lmapDomain ℂ ℂ (List.map (PosTestFnR2.translateTime t ht))

/-- Leibniz lift of a unary operation `op : PosTestFnR2 → PosTestFnR2` to monomials. -/
def leibnizList (op : PosTestFnR2 → PosTestFnR2) : List PosTestFnR2 → CPosPolyR2
  | [] => 0
  | f :: tl => Finsupp.single (op f :: tl) 1 + Finsupp.lmapDomain ℂ ℂ (List.cons f) (leibnizList op tl)

/-- Leibniz linear operator on `CPosPolyR2` applying `op` to one factor in each monomial. -/
def leibniz (op : PosTestFnR2 → PosTestFnR2) : CPosPolyR2 →ₗ[ℂ] CPosPolyR2 :=
  Finsupp.lift CPosPolyR2 ℂ (List PosTestFnR2) (leibnizList op)

/-- Algebraic time-derivative operator `∑_i ∂₁^{(i)}` on `CPosPolyR2`. -/
def deriv1 : CPosPolyR2 →ₗ[ℂ] CPosPolyR2 := leibniz PosTestFnR2.partial1

/-- Algebraic space-derivative operator `∑_i ∂₂^{(i)}` on `CPosPolyR2`. -/
def deriv2 : CPosPolyR2 →ₗ[ℂ] CPosPolyR2 := leibniz PosTestFnR2.partial2

/-- Algebraic lightcone derivative operator `D^+ = -(∂₁ + i ∂₂)` (`false`) and
`D^- = -(∂₁ - i ∂₂)` (`true`) on `CPosPolyR2`. -/
def derivLC (b : Bool) : CPosPolyR2 →ₗ[ℂ] CPosPolyR2 :=
  if b then -deriv1 + I • deriv2 else -deriv1 - I • deriv2

/-- Iterated lightcone derivative `(D^+)^a (D^-)^b` on `CPosPolyR2`. -/
def derivLCIter (a b : ℕ) (P : CPosPolyR2) : CPosPolyR2 :=
  (derivLC false)^[a] ((derivLC true)^[b] P)

lemma leibnizList_eq_sum (op : PosTestFnR2 → PosTestFnR2) :
    ∀ l : List PosTestFnR2,
      leibnizList op l = ∑ j : Fin l.length, Finsupp.single (l.set j.1 (op (l.get j))) 1
  | [] => by simp [leibnizList]
  | f :: tl => by
    rw [leibnizList, leibnizList_eq_sum op tl, map_sum]
    change Finsupp.single (op f :: tl) 1 + _ =
      ∑ j : Fin (tl.length + 1), Finsupp.single ((f :: tl).set j.1 (op ((f :: tl).get j))) 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.set_cons_zero, List.get_eq_getElem,
      List.getElem_cons_zero, Fin.val_succ, List.set_cons_succ, List.getElem_cons_succ,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private lemma leibnizList_map (op tr : PosTestFnR2 → PosTestFnR2)
    (hcomm : ∀ f, op (tr f) = tr (op f)) :
    ∀ l : List PosTestFnR2, leibnizList op (l.map tr) = Finsupp.lmapDomain ℂ ℂ (List.map tr) (leibnizList op l)
  | [] => by simp [leibnizList]
  | f :: tl => by
    simp only [List.map_cons, leibnizList, map_add, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      hcomm f, leibnizList_map op tr hcomm tl]
    congr 1; rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl

lemma deriv1_timeShift {t : ℝ} (ht : 0 ≤ t) (P : CPosPolyR2) :
    deriv1 (timeShift t ht P) = timeShift t ht (deriv1 P) := by
  refine Finsupp.induction_linear P (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun l c => ?_
  simp only [deriv1, leibniz, timeShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, map_smul]
  congr 1; exact leibnizList_map _ _ (PosTestFnR2.partial1_translateTime ht) l

lemma deriv2_timeShift {t : ℝ} (ht : 0 ≤ t) (P : CPosPolyR2) :
    deriv2 (timeShift t ht P) = timeShift t ht (deriv2 P) := by
  refine Finsupp.induction_linear P (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun l c => ?_
  simp only [deriv2, leibniz, timeShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, map_smul]
  congr 1; exact leibnizList_map _ _ (PosTestFnR2.partial2_translateTime ht) l

lemma deriv1_spaceShift (a : ℝ) (P : CPosPolyR2) :
    deriv1 (spaceShift a P) = spaceShift a (deriv1 P) := by
  refine Finsupp.induction_linear P (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun l c => ?_
  simp only [deriv1, leibniz, spaceShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, map_smul]
  congr 1; exact leibnizList_map _ _ (PosTestFnR2.partial1_translateSpace a) l

lemma deriv2_spaceShift (a : ℝ) (P : CPosPolyR2) :
    deriv2 (spaceShift a P) = spaceShift a (deriv2 P) := by
  refine Finsupp.induction_linear P (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun l c => ?_
  simp only [deriv2, leibniz, spaceShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, map_smul]
  congr 1; exact leibnizList_map _ _ (PosTestFnR2.partial2_translateSpace a) l

end CPosPolyR2

section OSHilbertLinear

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- Canonical `ℂ`-linear map `CPosPolyR2 →ₗ[ℂ] DirHDOSHilbertC`. -/
def dirHDOSMkCLin :
    CPosPolyR2 →ₗ[ℂ] DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) :=
  Finsupp.lift _ ℂ (List PosTestFnR2) fun l =>
    dirHDOSMkC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) (Finsupp.single l 1)

lemma dirHDOSMkCLin_single (l : List PosTestFnR2) (c : ℂ) :
    dirHDOSMkCLin hm hlam (Finsupp.single l c) =
      c • dirHDOSMkC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)
        (Finsupp.single l 1) := by
  simp [dirHDOSMkCLin]

theorem dirHDOSMkCLin_inner (P Q : CPosPolyR2) :
    ⟪dirHDOSMkCLin hm hlam P, dirHDOSMkCLin hm hlam Q⟫_ℂ =
      P.sum fun l₁ c₁ => Q.sum fun l₂ c₂ =>
        starRingEnd ℂ c₁ * c₂ *
          (dirHDInfListSchwinger m hm lam hlam
            ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) : ℂ) := by
  refine Finsupp.induction_linear P (by simp) (fun P₁ P₂ h1 h2 => ?_) fun l₁ c₁ => ?_
  · rw [map_add, inner_add_left, h1, h2, Finsupp.sum_add_index']
    · intro l; simp
    · intro l a b; rw [← Finsupp.sum_add]; refine Finsupp.sum_congr fun l₂ _ => by rw [map_add]; ring
  · rw [Finsupp.sum_single_index (by simp)]
    refine Finsupp.induction_linear Q (by simp) (fun Q₁ Q₂ h1 h2 => ?_) fun l₂ c₂ => ?_
    · rw [map_add, inner_add_right, h1, h2, Finsupp.sum_add_index']
      · intro l; simp
      · intro l a b; ring
    · rw [Finsupp.sum_single_index (by simp), dirHDOSMkCLin_single, dirHDOSMkCLin_single,
        inner_smul_left, inner_smul_right, dirHDOSMkC_inner]
      simp [dirHDInfOSBilinFun, mul_assoc]

theorem dirHDOSMkCLin_coneClosedC_real (P : CPosPolyR2) {σ : ℝ} (hσ : 0 ≤ σ) (a : ℝ) :
    dirHDConeClosedC (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)
        ((σ : ℂ), (a : ℂ)) (by simpa [closedEuclidTube2D] using hσ) (dirHDOSMkCLin hm hlam P) =
      dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift σ hσ (CPosPolyR2.spaceShift a P)) := by
  refine Finsupp.induction_linear P (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun l c => ?_
  simp only [CPosPolyR2.spaceShift, CPosPolyR2.timeShift, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, dirHDOSMkCLin_single, map_smul]
  congr 1
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  rw [dirHDConeClosedC_real_eq hMB hσ a]
  change HilbertComplexification.complexifyCLM (dirHDTransferCLM m hm lam hlam hMB σ hσ)
      (HilbertComplexification.complexifyCLM (dirHDSpaceCLM m hm lam hlam hMB a)
        (HilbertComplexification.ofReal (dirHDOSMk m hm lam hlam hMB (Finsupp.single l 1)))) = _
  rw [HilbertComplexification.complexifyCLM_ofReal, dirHDSpaceCLM_mk,
    HilbertComplexification.complexifyCLM_ofReal, dirHDTransferCLM_mk, ← dirHDOSMkC]
  simp [posPolySpaceShift, posPolyTimeShift]

/-! ### 3. Hilbert-Norm Continuity and Fréchet Differentiability of Shifts -/

private lemma dirHDInfSchwinger_congr_len {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (f : Fin n₁ → TestFnR2) (g : Fin n₂ → TestFnR2) (hf : ∀ i : Fin n₁, f i = g (i.cast h)) :
    dirHDInfSchwinger m hm lam hlam n₁ f = dirHDInfSchwinger m hm lam hlam n₂ g := by
  subst h; congr 1; funext i; exact hf i

private lemma dirHDInfListSchwinger_set_eq_update (L : List TestFnR2) (idx : ℕ) (hidx : idx < L.length)
    (x : TestFnR2) :
    dirHDInfListSchwinger m hm lam hlam (L.set idx x) =
      dirHDInfSchwinger m hm lam hlam L.length (Function.update (fun j : Fin L.length => L.get j) ⟨idx, hidx⟩ x) := by
  unfold dirHDInfListSchwinger
  refine dirHDInfSchwinger_congr_len hm hlam (List.length_set) _ _ fun j => ?_
  by_cases hj : j.1 = idx
  · have hcast : j.cast (List.length_set) = ⟨idx, hidx⟩ := Fin.ext hj
    rw [hcast, Function.update_self]; simp [List.get_eq_getElem, hj]
  · have hne : j.cast (List.length_set) ≠ ⟨idx, hidx⟩ := fun h => hj (congr_arg Fin.val h)
    rw [Function.update_of_ne hne]
    simp [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hj)]

private lemma dirHDInfListSchwinger_set_add (L : List TestFnR2) (idx : ℕ) (hidx : idx < L.length)
    (a b : TestFnR2) :
    dirHDInfListSchwinger m hm lam hlam (L.set idx (a + b)) =
      dirHDInfListSchwinger m hm lam hlam (L.set idx a) +
        dirHDInfListSchwinger m hm lam hlam (L.set idx b) := by
  simp_rw [dirHDInfListSchwinger_set_eq_update hm hlam L idx hidx]
  exact dirHDInfSchwinger_update_add (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) _ _ a b

private lemma dirHDInfListSchwinger_set_smul (L : List TestFnR2) (idx : ℕ) (hidx : idx < L.length)
    (r : ℝ) (a : TestFnR2) :
    dirHDInfListSchwinger m hm lam hlam (L.set idx (r • a)) =
      r * dirHDInfListSchwinger m hm lam hlam (L.set idx a) := by
  simp_rw [dirHDInfListSchwinger_set_eq_update hm hlam L idx hidx]
  exact dirHDInfSchwinger_update_smul (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) _ _ r a

/-- Uniform `E0'` Hilbert-norm bound for a 3-term linear combination in slot `k` of a monomial. -/
lemma mkCLin_slot_linComb_norm_le {R : ℕ} (_hR : 1 ≤ R) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (l : List PosTestFnR2) (_hlen : l.length = n) (k : ℕ) (hk : k < l.length)
      (c₁ c₂ c₃ : ℝ) (h₁ h₂ h₃ : PosTestFnR2),
      (∀ j : Fin l.length, j.1 ≠ k → (l.get j).fn.SupportedIn R) →
      (c₁ • h₁.fn + c₂ • h₂.fn + c₃ • h₃.fn).SupportedIn R →
      ‖(c₁ : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single (l.set k h₁) 1) +
       (c₂ : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single (l.set k h₂) 1) +
       (c₃ : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single (l.set k h₃) 1)‖ ≤
        Real.sqrt (((2 * n).factorial : ℝ) * A ^ (2 * n)) *
          (∏ j ∈ Finset.univ.erase (⟨k, hk⟩ : Fin l.length), (l.get j).fn.supNorm) *
          (c₁ • h₁.fn + c₂ • h₂.fn + c₃ • h₃.fn).supNorm := by
  obtain ⟨A, hA, hE0⟩ := phi4R2HDSchwinger_euclidAct_os_linear_growth hm hlam (R := R + 1) (by omega)
  refine ⟨A, hA, fun l hlen k hk c₁ c₂ c₃ h₁ h₂ h₃ hlR hsupp => ?_⟩
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  set D : TestFnR2 := c₁ • h₁.fn + c₂ • h₂.fn + c₃ • h₃.fn
  set v : DirHDOSHilbertC m hm lam hlam hMB :=
    (c₁ : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single (l.set k h₁) 1) +
    (c₂ : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single (l.set k h₂) 1) +
    (c₃ : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single (l.set k h₃) 1)
  have hnorm_sq : ‖v‖ ^ 2 = dirHDInfListSchwinger m hm lam hlam
      ((l.map fun f => f.fn.reflect1).set k D.reflect1 ++ (l.map PosTestFnR2.fn).set k D) := by
    have hre : (‖v‖ ^ 2 : ℂ) = ⟪v, v⟫_ℂ := (inner_self_eq_norm_sq_to_K v).symm
    have hD_ref : D.reflect1 = c₁ • h₁.fn.reflect1 + c₂ • h₂.fn.reflect1 + c₃ • h₃.fn.reflect1 := by
      ext x; simp [D]
    have hS (a b : PosTestFnR2) :
        ⟪dirHDOSMkCLin hm hlam (Finsupp.single (l.set k a) 1),
         dirHDOSMkCLin hm hlam (Finsupp.single (l.set k b) 1)⟫_ℂ =
          (dirHDInfListSchwinger m hm lam hlam
            ((l.map fun f => f.fn.reflect1).set k a.fn.reflect1 ++ (l.map PosTestFnR2.fn).set k b.fn) : ℂ) := by
      rw [dirHDOSMkCLin_inner]; simp [List.map_set]
    simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hS] at hre
    have hset_L (L₁ L₂ : List TestFnR2) (x : TestFnR2) (hidx : k < L₁.length) :
        L₁.set k x ++ L₂ = (L₁ ++ L₂).set k x := by
      simp [hidx]
    have hset_R (L₁ L₂ : List TestFnR2) (x : TestFnR2) :
        L₁ ++ L₂.set k x = (L₁ ++ L₂).set (L₁.length + k) x := by
      simp
    have hlin_R (a : TestFnR2) :
        c₁ * dirHDInfListSchwinger m hm lam hlam ((l.map fun f => f.fn.reflect1).set k a ++ (l.map PosTestFnR2.fn).set k h₁.fn) +
        c₂ * dirHDInfListSchwinger m hm lam hlam ((l.map fun f => f.fn.reflect1).set k a ++ (l.map PosTestFnR2.fn).set k h₂.fn) +
        c₃ * dirHDInfListSchwinger m hm lam hlam ((l.map fun f => f.fn.reflect1).set k a ++ (l.map PosTestFnR2.fn).set k h₃.fn) =
        dirHDInfListSchwinger m hm lam hlam ((l.map fun f => f.fn.reflect1).set k a ++ (l.map PosTestFnR2.fn).set k D) := by
      simp only [hset_R]
      have hk2 : ((l.map fun f => f.fn.reflect1).set k a).length + k <
          (((l.map fun f => f.fn.reflect1).set k a) ++ l.map PosTestFnR2.fn).length := by simp; omega
      rw [← dirHDInfListSchwinger_set_smul hm hlam _ _ hk2, ← dirHDInfListSchwinger_set_smul hm hlam _ _ hk2,
        ← dirHDInfListSchwinger_set_smul hm hlam _ _ hk2, ← dirHDInfListSchwinger_set_add hm hlam _ _ hk2,
        ← dirHDInfListSchwinger_set_add hm hlam _ _ hk2]
    have hlin_L :
        c₁ * dirHDInfListSchwinger m hm lam hlam ((l.map fun f => f.fn.reflect1).set k h₁.fn.reflect1 ++ (l.map PosTestFnR2.fn).set k D) +
        c₂ * dirHDInfListSchwinger m hm lam hlam ((l.map fun f => f.fn.reflect1).set k h₂.fn.reflect1 ++ (l.map PosTestFnR2.fn).set k D) +
        c₃ * dirHDInfListSchwinger m hm lam hlam ((l.map fun f => f.fn.reflect1).set k h₃.fn.reflect1 ++ (l.map PosTestFnR2.fn).set k D) =
        dirHDInfListSchwinger m hm lam hlam ((l.map fun f => f.fn.reflect1).set k D.reflect1 ++ (l.map PosTestFnR2.fn).set k D) := by
      have hk1 : k < (l.map fun f => f.fn.reflect1).length := by simp [hk]
      simp only [hset_L _ _ _ hk1]
      have hk1' : k < (l.map (fun f => f.fn.reflect1) ++ (l.map PosTestFnR2.fn).set k D).length := by simp; omega
      rw [← dirHDInfListSchwinger_set_smul hm hlam _ _ hk1', ← dirHDInfListSchwinger_set_smul hm hlam _ _ hk1',
        ← dirHDInfListSchwinger_set_smul hm hlam _ _ hk1', ← dirHDInfListSchwinger_set_add hm hlam _ _ hk1',
        ← dirHDInfListSchwinger_set_add hm hlam _ _ hk1', ← hD_ref]
    have h1 := congr_arg Complex.re hre
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h1
    rw [← hlin_L, ← hlin_R, ← hlin_R, ← hlin_R]; linarith
  have hE0_bd : ‖v‖ ^ 2 ≤
      (((2 * n).factorial : ℝ) * A ^ (2 * n)) *
        (∏ j ∈ Finset.univ.erase (⟨k, hk⟩ : Fin l.length), (l.get j).fn.supNorm) ^ 2 * D.supNorm ^ 2 := by
    rw [hnorm_sq]; refine (le_abs_self _).trans ?_
    let L₁ := (l.map fun f => f.fn.reflect1).set k D.reflect1
    let L₂ := (l.map PosTestFnR2.fn).set k D
    let Ltot := L₁ ++ L₂
    have hL1_len : L₁.length = l.length := by simp [L₁]
    have hL2_len : L₂.length = l.length := by simp [L₂]
    have htot_len : Ltot.length = 2 * n := by simp [Ltot, hL1_len, hL2_len, hlen]; omega
    have href_supp {g : TestFnR2} (hg : g.SupportedIn R) : g.reflect1.SupportedIn (R + 1) := fun x hx =>
      hg (-x.1, x.2) (by
        have hcast : ((R + 1 : ℕ) : ℝ) = (R : ℝ) + 1 := by push_cast; rfl
        rcases hx with h | h | h | h
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (by linarith))))
    have hmono {g : TestFnR2} (hg : g.SupportedIn R) : g.SupportedIn (R + 1) := fun x hx =>
      hg x (by
        have hcast : ((R + 1 : ℕ) : ℝ) = (R : ℝ) + 1 := by push_cast; rfl
        rcases hx with h | h | h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (by linarith))))
    have hbd := hE0 Ltot.length (fun j => Ltot.get j) (fun _ => 0) (fun _ => (0, 0)) fun j => by
      by_cases hj : j.1 < L₁.length
      · have hget : Ltot.get j = L₁[j.1] := by simp [Ltot, List.get_eq_getElem, List.getElem_append_left hj]
        rw [hget]
        by_cases hjk : j.1 = k
        · simp only [L₁, List.getElem_set, hjk, ↓reduceIte]; exact href_supp hsupp
        · have hj' : j.1 < l.length := by rwa [hL1_len] at hj
          simp only [L₁, List.getElem_set_ne (Ne.symm hjk), List.getElem_map]
          exact href_supp (hlR ⟨j.1, hj'⟩ hjk)
      · have hj2 : j.1 - L₁.length < L₂.length := by
          have := j.2; simp only [Ltot, List.length_append] at this; omega
        have hget : Ltot.get j = L₂[j.1 - L₁.length] := by
          simp [Ltot, List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_lt hj)]
        rw [hget]
        by_cases hjk : j.1 - L₁.length = k
        · simp only [L₂, List.getElem_set, hjk, ↓reduceIte]; exact hmono hsupp
        · have hj' : j.1 - L₁.length < l.length := by rwa [hL2_len] at hj2
          simp only [L₂, List.getElem_set_ne (Ne.symm hjk), List.getElem_map]
          exact hmono (hlR ⟨j.1 - L₁.length, hj'⟩ hjk)
    have heu : (fun j : Fin Ltot.length => (Ltot.get j).euclidAct 0 (0, 0)) = fun j => Ltot.get j :=
      funext fun j => by ext x; simp [TestFnR2.euclidAct, rot2D]
    rw [heu] at hbd
    change |phi4R2HDSchwinger m hm lam hlam Ltot.length (fun j => Ltot.get j)| ≤ _
    refine hbd.trans ?_
    have hfac_eq : (Ltot.length.factorial : ℝ) * A ^ Ltot.length = ((2 * n).factorial : ℝ) * A ^ (2 * n) := by
      rw [htot_len]
    rw [hfac_eq]
    have hprod_eq : (∏ j : Fin Ltot.length, (Ltot.get j).supNorm) =
        (∏ j ∈ Finset.univ.erase (⟨k, hk⟩ : Fin l.length), (l.get j).fn.supNorm) ^ 2 * D.supNorm ^ 2 := by
      have hlist_prod : ∀ (L : List TestFnR2), (∏ j : Fin L.length, (L.get j).supNorm) = (L.map TestFnR2.supNorm).prod := by
        intro L; induction L with
        | nil => simp
        | cons a tl ih => simp [Fin.prod_univ_succ]
      rw [hlist_prod, List.map_append, List.prod_append]
      have hmap_ref : (L₁.map TestFnR2.supNorm) = L₂.map TestFnR2.supNorm := by
        simp only [L₁, L₂, List.map_set, TestFnR2.supNorm_reflect1, List.map_map]
        congr 1; exact List.map_congr_left fun f _ => TestFnR2.supNorm_reflect1 f.fn
      rw [hmap_ref, ← sq]
      have hL2_prod : (L₂.map TestFnR2.supNorm).prod =
          D.supNorm * ∏ j ∈ Finset.univ.erase (⟨k, hk⟩ : Fin l.length), (l.get j).fn.supNorm := by
        rw [← hlist_prod L₂]
        have hcast : (∏ j : Fin L₂.length, (L₂.get j).supNorm) =
            ∏ j : Fin l.length, (L₂.get (j.cast hL2_len.symm)).supNorm :=
          (Finset.prod_equiv (finCongr hL2_len.symm) (by simp) fun j _ => rfl).symm
        rw [hcast, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin l.length))]
        congr 1
        · simp [L₂, List.get_eq_getElem]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j.1 ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          simp [L₂, List.get_eq_getElem, List.getElem_set_ne (Ne.symm hne)]
      rw [hL2_prod, mul_pow]; ring
    rw [hprod_eq]; ring_nf; exact le_rfl
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (((2 * n).factorial : ℝ) * A ^ (2 * n)) *
      (∏ j ∈ Finset.univ.erase (⟨k, hk⟩ : Fin l.length), (l.get j).fn.supNorm) * D.supNorm) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; exact hE0_bd
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Finset.prod_nonneg fun _ _ => TestFnR2.supNorm_nonneg _)) D.supNorm_nonneg)

end OSHilbertLinear

end

end SymmetryPhysics.QFT2D.Phi42D
