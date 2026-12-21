/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.FreeScalarExtendedTube4D
import EverythingIsALie.Spacetime.Wightman.FreeScalarMicrocausality4D
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Schwartz-to-`L²(H_m⁺)` Bridge and Full-Generality Schwartz Spacelike Microcausality

1. **Schwartz-to-`L²(H_m⁺)` Bridge (`memLp_fourierOnShell_schwartz`, `schwartzToFreeTestFn`):**
   Applies `(1 - ∂₁²)(1 - ∂₂²)(1 - ∂₃²)` integration by parts to prove that every Schwartz test
   function `f : TestFn4D` has square-integrable on-shell Fourier transform in `L²(H_m⁺, dμ_m)`.
2. **Full-Generality Schwartz Spacelike Microcausality (`freeScalarW2_spacelike_comm_zero_schwartz`):**
   For any two Schwartz test functions `f g : TestFn4D` satisfying `SpacelikeSeparated f g` (with
   no compact-support or slab restriction), proves `freeScalarW2 hm (conjFn f) g = freeScalarW2 hm (conjFn g) f`
   by combining the `ε → 0⁺` cross-correlation Fubini identity, `freeScalarW2Kernel_eq_ext`,
   a 4th-order light-cone boundary Taylor bound (`(r - |t|)⁴ ≤ (-ξ²)²`), and dominated convergence.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open MeasureTheory Filter Topology
open _root_.Complex hiding eta
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Schwartz-to-`L²(H_m⁺)` Bridge -/

/-- Directional Schwartz derivative `∂_μ f` along coordinate `μ : Fin 4`. -/
def schwartzCoordDeriv (μ : Fin 4) (f : TestFn4D) : TestFn4D :=
  LineDeriv.lineDerivOp (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) f
private lemma schwartz_bound_zero (φ : TestFn4D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Momentum, ‖φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := φ.decay' 0 0
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have hx : ‖φ x‖ ≤ C := by have h := hC x; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
  exact hx.trans (le_max_left _ _)
private lemma hasDerivAt_update_coord (x : Momentum) (μ : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x μ s) (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) t :=
  hasDerivAt_pi.mpr fun ν => by
    by_cases hν : ν = μ; · subst hν; simpa [Function.update] using hasDerivAt_id' t
    · simpa [Function.update, hν] using hasDerivAt_const t (x ν)
lemma coordDeriv_schwartz_eq (μ : Fin 4) (f : TestFn4D) :
    coordDeriv μ f = schwartzCoordDeriv μ f := funext fun x => by
  unfold coordDeriv schwartzCoordDeriv; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hcomp := (f.hasFDerivAt (Function.update x μ (x μ))).comp_hasDerivAt (x μ) (hasDerivAt_update_coord x μ (x μ))
  simp only [Function.update_eq_self] at hcomp; exact hcomp.deriv

private lemma integrable_phase_schwartz (p : Momentum) (f : TestFn4D) :
    Integrable (fun x : Momentum => Complex.exp (I * (minkDot p x : ℂ)) * f x) volume :=
  f.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (by unfold minkDot; fun_prop)))).aestronglyMeasurable.mul f.continuous.aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
private lemma fourier4D_one_sub_sq_deriv (μ : Fin 4) (f : TestFn4D) (p : Momentum) :
    fourier4D (⇑(f - schwartzCoordDeriv μ (schwartzCoordDeriv μ f))) p =
      ((1 + p μ ^ 2 : ℝ) : ℂ) * fourier4D f p := by
  have hdiff (h : TestFn4D) (x : Momentum) : Differentiable ℝ (fun t : ℝ => h (Function.update x μ t)) := fun t =>
    ((h.hasFDerivAt _).comp_hasDerivAt t (hasDerivAt_update_coord x μ t)).differentiableAt
  have h2 : fourier4D (schwartzCoordDeriv μ (schwartzCoordDeriv μ f)) p = -((p μ ^ 2 : ℝ) : ℂ) * fourier4D f p := by
    rw [← coordDeriv_schwartz_eq, ← coordDeriv_schwartz_eq,
      fourier4D_coordDeriv μ _ p (by rw [coordDeriv_schwartz_eq]; exact hdiff _)
        (by rw [coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ f).integrable)
        (by rw [coordDeriv_schwartz_eq, coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ _).integrable),
      fourier4D_coordDeriv μ f p (hdiff f) f.integrable (by rw [coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ f).integrable)]
    have heta2 : etaDiag μ * etaDiag μ = 1 := by fin_cases μ <;> simp [etaDiag]
    rw [← mul_assoc]; congr 1; push_cast
    linear_combination ((etaDiag μ : ℂ) * (p μ : ℂ)) ^ 2 * Complex.I_sq -
      (p μ : ℂ) ^ 2 * (by exact_mod_cast heta2 : (etaDiag μ : ℂ) * (etaDiag μ : ℂ) = 1)
  have hsub : fourier4D (⇑(f - schwartzCoordDeriv μ (schwartzCoordDeriv μ f))) p =
      fourier4D f p - fourier4D (schwartzCoordDeriv μ (schwartzCoordDeriv μ f)) p := by
    unfold fourier4D; rw [← integral_sub (integrable_phase_schwartz p f) (integrable_phase_schwartz p _)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_sub])
  rw [hsub, h2]; push_cast; ring

/-- Every Schwartz test function `f : TestFn4D` has `L²(H_m⁺)` on-shell Fourier transform. -/
theorem memLp_fourierOnShell_schwartz {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    MemLp (fourierOnShell hm f) 2 (onShellMeasure m) := by
  let L (μ : Fin 4) (h : TestFn4D) : TestFn4D := h - schwartzCoordDeriv μ (schwartzCoordDeriv μ h)
  let g : TestFn4D := L 1 (L 2 (L 3 f)); set C := ∫ x : Momentum, ‖g x‖
  have hfg (p : Momentum) : ((1 + p 1 ^ 2 : ℝ) : ℂ) * ((1 + p 2 ^ 2 : ℝ) : ℂ) *
      ((1 + p 3 ^ 2 : ℝ) : ℂ) * fourier4D f p = fourier4D g p := by
    dsimp only [g, L]; rw [fourier4D_one_sub_sq_deriv, fourier4D_one_sub_sq_deriv, fourier4D_one_sub_sq_deriv]; ring
  have hbd (q : Fin 3 → ℝ) : ‖fourierOnShell hm f q‖ ^ 2 ≤ C ^ 2 * ∏ i : Fin 3, (1 + q i ^ 2)⁻¹ := by
    have hnorm_g : ‖fourier4D g (onShellFourMom hm q)‖ ≤ C :=
      (norm_integral_le_integral_norm _).trans (integral_mono (integrable_phase_schwartz _ g).norm g.integrable.norm
        fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hmul : (1 + q 0 ^ 2) * (1 + q 1 ^ 2) * (1 + q 2 ^ 2) * ‖fourierOnShell hm f q‖ ≤ C := by
      have h1 := congr_arg norm (hfg (onShellFourMom hm q))
      simp only [norm_mul, Complex.norm_real, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three] at h1
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1
      exact h1.le.trans hnorm_g
    set A := (1 + q 0 ^ 2) * (1 + q 1 ^ 2) * (1 + q 2 ^ 2); have hpos : 0 < A := by positivity
    have hge1 : 1 ≤ A := by
      have : 1 ≤ (1 + q 0 ^ 2) * (1 + q 1 ^ 2) := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      nlinarith [sq_nonneg (q 2)]
    rw [Fin.prod_univ_three]
    calc ‖fourierOnShell hm f q‖ ^ 2 ≤ (C / A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀' hpos).mpr hmul) 2
      _ = C ^ 2 / (A * A) := by rw [div_pow, sq A]
      _ ≤ C ^ 2 / A := div_le_div_of_nonneg_left (sq_nonneg C) hpos (le_mul_of_one_le_right hpos.le hge1)
      _ = C ^ 2 * ((1 + q 0 ^ 2)⁻¹ * (1 + q 1 ^ 2)⁻¹ * (1 + q 2 ^ 2)⁻¹) := by simp only [A]; field_simp [hpos.ne']
  have hcont_f : Continuous (fourierOnShell hm f) :=
    continuous_of_dominated (bound := fun x : Momentum => ‖f x‖)
      (fun q => (integrable_phase_schwartz (onShellFourMom hm q) f).aestronglyMeasurable)
      (fun q => ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
      f.integrable.norm (ae_of_all _ fun x => by
        have hdot : Continuous fun q : Fin 3 → ℝ => minkDot (onShellFourMom hm q) x := by
          unfold minkDot; simp only [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three]
          exact ((((continuous_massShellEnergy m).mul continuous_const).sub ((continuous_apply 0).mul continuous_const)).sub
            ((continuous_apply 1).mul continuous_const)).sub ((continuous_apply 2).mul continuous_const)
        exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot))).mul continuous_const)
  have hint_m : Integrable (fun q : Fin 3 → ℝ => C ^ 2 * ∏ i : Fin 3, (1 + q i ^ 2)⁻¹) (onShellMeasure m) := by
    have hint_vol : Integrable (fun q : Fin 3 → ℝ => C ^ 2 * ∏ i : Fin 3, (1 + q i ^ 2)⁻¹) volume := by
      refine Integrable.const_mul ?_ (C ^ 2); rw [volume_pi]
      exact Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
        (f := fun _ x => (1 + x ^ 2)⁻¹) fun _ => integrable_inv_one_add_sq
    exact (hint_vol.smul_measure ENNReal.ofReal_ne_top).mono_measure (lorentzInvMeasure_le_volume hm)
  exact (memLp_two_iff_integrable_sq_norm hcont_f.aestronglyMeasurable).mpr
    (hint_m.mono' (hcont_f.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd q))

/-- Bridge from Schwartz `TestFn4D` to `EverythingIsALie.Spacetime.WightmanTube.TestFn4D hm`. -/
def schwartzToFreeTestFn {m : ℝ} (hm : 0 < m) (f : TestFn4D) : EverythingIsALie.Spacetime.WightmanTube.TestFn4D hm :=
  ⟨f, memLp_fourierOnShell_schwartz hm f, memLp_fourierOnShell_schwartz hm (conjTestFn f)⟩

/-! ### Section 2: Cross-Correlation, Boundary Taylor Bound, & Schwartz Microcausality -/

/-- Cross-correlation `h(ξ) = ∫ f(y + ξ) g(y) d⁴y` of two Schwartz test functions. -/
def schwartzCrossCorr (f g : TestFn4D) (ξ : Momentum) : ℂ := ∫ y : Momentum, f (y + ξ) * g y
private def spatialRad (ξ : Momentum) : ℝ := Real.sqrt (ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2)
private lemma continuous_spatialRad : Continuous spatialRad :=
  Real.continuous_sqrt.comp ((((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add ((continuous_apply 3).pow 2))
private def shearEquiv : (Momentum × Momentum) ≃ᵐ (Momentum × Momentum) :=
  { toFun := fun p => (p.1 + p.2, p.1), invFun := fun p => (p.2, p.1 - p.2),
    left_inv := fun p => by ext <;> simp, right_inv := fun p => by ext <;> simp,
    measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_fst,
    measurable_invFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd) }
private lemma measurePreserving_shear :
    MeasurePreserving shearEquiv (volume.prod volume) (volume.prod volume) := by
  have hm2 : Measurable (fun p : Momentum × Momentum => (p.1 + p.2, p.2)) :=
    (measurable_fst.add measurable_snd).prodMk measurable_snd
  have h2 : MeasurePreserving (fun p : Momentum × Momentum => (p.1 + p.2, p.2)) (volume.prod volume) (volume.prod volume) := by
    refine ⟨hm2, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hm2 hs, Measure.prod_apply_symm (hm2 hs), Measure.prod_apply_symm hs]
    exact lintegral_congr fun y => (measurePreserving_add_right volume y).measure_preimage
      (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
  have heq : (shearEquiv : Momentum × Momentum → Momentum × Momentum) =
      (fun p : Momentum × Momentum => (p.1 + p.2, p.2)) ∘ (fun p => (p.2, p.1)) :=
    funext fun p => by ext <;> simp [shearEquiv, add_comm]
  rw [heq]; exact h2.comp Measure.measurePreserving_swap
private lemma continuous_schwartzCrossCorr (f g : TestFn4D) : Continuous (schwartzCrossCorr f g) := by
  obtain ⟨Cf, _, hCf⟩ := schwartz_bound_zero f
  exact continuous_of_dominated (bound := fun y : Momentum => Cf * ‖g y‖)
    (fun ξ => ((f.continuous.comp (continuous_id.add continuous_const)).mul g.continuous).aestronglyMeasurable)
    (fun ξ => ae_of_all _ fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCf _) (norm_nonneg _))
    (g.integrable.norm.const_mul _) (ae_of_all _ fun y => (f.continuous.comp (continuous_const.add continuous_id)).mul continuous_const)
private lemma integrable_schwartzCrossCorr (f g : TestFn4D) : Integrable (schwartzCrossCorr f g) volume :=
  ((measurePreserving_shear.integrable_comp_emb shearEquiv.measurableEmbedding).mpr
    (f.integrable.mul_prod g.integrable)).integral_prod_right
private lemma schwartzCrossCorr_eq_zero_of_not_spacelike {f g : TestFn4D} (hsep : SpacelikeSeparated f g)
    {ξ : Momentum} (hξ : ξ ∉ SpacelikeSet) : schwartzCrossCorr f g ξ = 0 :=
  integral_eq_zero_of_ae (ae_of_all _ fun y => by
    by_cases hf0 : f (y + ξ) = 0; · simp [hf0]
    · by_cases hg0 : g y = 0; · simp [hg0]
      · exact False.elim (hξ (by simpa [add_sub_cancel_left] using hsep (y + ξ) y hf0 hg0)))
private lemma crossCorr_hasDerivAt (φ g : TestFn4D) (ξ : Momentum) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => schwartzCrossCorr φ g (Function.update ξ 0 t))
      (schwartzCrossCorr (schwartzCoordDeriv 0 φ) g (Function.update ξ 0 t₀)) t₀ := by
  obtain ⟨B, _, hB⟩ := schwartz_bound_zero (schwartzCoordDeriv 0 φ); obtain ⟨Cφ, _, hCφ⟩ := schwartz_bound_zero φ
  have hcont_upd : Continuous fun p : ℝ × Momentum => p.2 + Function.update ξ 0 p.1 :=
    continuous_snd.add (continuous_pi fun μ => by
      by_cases hμ : μ = 0; · subst hμ; simpa [Function.update] using continuous_fst
      · simpa [Function.update, hμ] using continuous_const)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Momentum)) (s := Set.univ) (x₀ := t₀)
    (F := fun t y => φ (y + Function.update ξ 0 t) * g y)
    (F' := fun t y => schwartzCoordDeriv 0 φ (y + Function.update ξ 0 t) * g y) (bound := fun y => B * ‖g y‖) Filter.univ_mem
    (Eventually.of_forall fun t => ((φ.continuous.comp (hcont_upd.comp (continuous_const.prodMk continuous_id))).mul g.continuous).aestronglyMeasurable)
    ((g.integrable.norm.const_mul Cφ).mono'
      ((φ.continuous.comp (hcont_upd.comp (continuous_const.prodMk continuous_id))).mul g.continuous).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCφ _) (norm_nonneg _)))
    (((schwartzCoordDeriv 0 φ).continuous.comp (hcont_upd.comp (continuous_const.prodMk continuous_id))).mul g.continuous).aestronglyMeasurable
    (ae_of_all _ fun y t _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
    (g.integrable.norm.const_mul B) (ae_of_all _ fun y t _ => by
      have hpath : HasDerivAt (fun s : ℝ => y + Function.update ξ 0 s) (Pi.single (M := fun _ : Fin 4 => ℝ) 0 (1 : ℝ)) t :=
        hasDerivAt_pi.mpr fun ν => by
          by_cases hν : ν = 0; · subst hν; simpa [Function.update] using (hasDerivAt_id' t).const_add (y 0)
          · simpa [Function.update, hν] using hasDerivAt_const t (y ν + ξ ν)
      simpa [schwartzCoordDeriv, SchwartzMap.lineDerivOp_apply_eq_fderiv] using
        ((φ.hasFDerivAt (y + Function.update ξ 0 t)).comp_hasDerivAt t hpath).mul_const (g y))).2
private lemma norm_le_pow4_right {φ0 φ1 φ2 φ3 φ4 : ℝ → ℂ} {r M : ℝ} (hM : 0 ≤ M)
    (hd0 : ∀ t, HasDerivAt φ0 (φ1 t) t) (hd1 : ∀ t, HasDerivAt φ1 (φ2 t) t)
    (hd2 : ∀ t, HasDerivAt φ2 (φ3 t) t) (hd3 : ∀ t, HasDerivAt φ3 (φ4 t) t)
    (h0_r : ∀ t, r ≤ t → φ0 t = 0) (hbd4 : ∀ t, ‖φ4 t‖ ≤ M) {s : ℝ} (hs : s ≤ r) :
    ‖φ0 s‖ ≤ M * (r - s) ^ 4 := by
  have dv (f g : ℝ → ℂ) (hd : ∀ t, HasDerivAt f (g t) t) (h : ∀ t, r ≤ t → f t = 0) : ∀ t, r ≤ t → g t = 0 := fun t ht =>
    ((hd t).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t)).symm.trans
      (((hasDerivWithinAt_const t (Set.Ioi t) (0 : ℂ)).congr (fun u (hu : t < u) => h u (ht.trans hu.le)) (h t ht)).derivWithin (uniqueDiffWithinAt_Ioi t))
  have step (f g : ℝ → ℂ) (k : ℕ) (hd : ∀ t, HasDerivAt f (g t) t) (hr : f r = 0)
      (hb : ∀ t ≤ r, ‖g t‖ ≤ M * (r - t) ^ k) : ∀ t ≤ r, ‖f t‖ ≤ M * (r - t) ^ (k + 1) := fun t ht => by
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc t r) (f := f) (f' := g)
      (C := M * (r - t) ^ k) (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => (hb x hx.2).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hx.2]) (by linarith [hx.1]) k) hM))
      (convex_Icc t r) (Set.right_mem_Icc.mpr ht) (Set.left_mem_Icc.mpr ht)
    rw [hr, sub_zero, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub, mul_assoc, ← pow_succ] at h1; exact h1
  have h1_r := dv φ0 φ1 hd0 h0_r; have h2_r := dv φ1 φ2 hd1 h1_r; have h3_r := dv φ2 φ3 hd2 h2_r
  have b3 := step φ3 φ4 0 hd3 (h3_r r le_rfl) fun t _ => by rw [pow_zero, mul_one]; exact hbd4 t
  exact step φ0 φ1 3 hd0 (h0_r r le_rfl) (step φ1 φ2 2 hd1 (h1_r r le_rfl) (step φ2 φ3 1 hd2 (h2_r r le_rfl) b3)) s hs
private lemma one_add_pow8_le {r : ℝ} (hr : 0 ≤ r) : (1 + r) ^ 8 ≤ 256 * (1 + r ^ 8) := by
  rcases le_total 1 r with h | h
  · have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + r) (by linarith : 1 + r ≤ 2 * r) 8
    rw [mul_pow] at h2; norm_num at h2; linarith
  · have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + r) (by linarith : 1 + r ≤ 2) 8
    norm_num at h2; nlinarith [pow_nonneg hr 8]
private lemma crossCorr_decay_pow8 (φ g : TestFn4D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Momentum, ‖schwartzCrossCorr φ g ξ‖ ≤ C / (1 + spatialRad ξ) ^ 8 := by
  obtain ⟨C0, _, hC0⟩ := schwartz_bound_zero φ; obtain ⟨C8, hC8⟩ := φ.decay' 8 0
  have hφ_bd (x : Momentum) : (1 + ‖x‖) ^ 8 * ‖φ x‖ ≤ 256 * (C0 + max C8 0) := by
    have h8' : ‖x‖ ^ 8 * ‖φ x‖ ≤ C8 := by have h := hC8 x; rw [norm_iteratedFDeriv_zero] at h; exact h
    calc (1 + ‖x‖) ^ 8 * ‖φ x‖ ≤ 256 * (1 + ‖x‖ ^ 8) * ‖φ x‖ := mul_le_mul_of_nonneg_right (one_add_pow8_le (norm_nonneg x)) (norm_nonneg _)
      _ = 256 * (‖φ x‖ + ‖x‖ ^ 8 * ‖φ x‖) := by ring
      _ ≤ 256 * (C0 + max C8 0) := by linarith [hC0 x, h8'.trans (le_max_left C8 0)]
  have hg_int : Integrable (fun y : Momentum => (1 + ‖y‖) ^ 8 * ‖g y‖) volume :=
    ((g.integrable.norm.add (g.integrable_pow_mul volume 8)).const_mul 256).mono'
      (((continuous_const.add continuous_norm).pow 8).mul g.continuous.norm).aestronglyMeasurable
      (ae_of_all _ fun y => by simp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]; nlinarith [one_add_pow8_le (norm_nonneg y), norm_nonneg (g y)])
  set B := 256 * (C0 + max C8 0); set C := 256 * B * ∫ y : Momentum, (1 + ‖y‖) ^ 8 * ‖g y‖
  refine ⟨C, by positivity, fun ξ => ?_⟩
  have hpos : 0 < (1 + spatialRad ξ) ^ 8 := by unfold spatialRad; positivity
  rw [le_div_iff₀ hpos]
  have hrad_le : 1 + spatialRad ξ ≤ 2 * (1 + ‖ξ‖) := by
    have h1 (μ : Fin 4) : ξ μ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ξ μ) 2
    have hsq : spatialRad ξ ≤ 2 * ‖ξ‖ := by
      unfold spatialRad; rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖ξ‖)]; exact Real.sqrt_le_sqrt (by nlinarith [h1 1, h1 2, h1 3, sq_nonneg ‖ξ‖])
    linarith
  have htri (y : Momentum) : (1 + spatialRad ξ) ^ 8 ≤ 256 * ((1 + ‖y + ξ‖) ^ 8 * (1 + ‖y‖) ^ 8) := by
    have h1 : 1 + ‖ξ‖ ≤ (1 + ‖y + ξ‖) * (1 + ‖y‖) := by
      have hsub : ‖ξ‖ ≤ ‖y + ξ‖ + ‖y‖ := by simpa [add_sub_cancel_left] using norm_sub_le (y + ξ) y
      nlinarith [norm_nonneg (y + ξ), norm_nonneg y]
    have h3 := pow_le_pow_left₀ (by unfold spatialRad; positivity) (by linarith : 1 + spatialRad ξ ≤ 2 * ((1 + ‖y + ξ‖) * (1 + ‖y‖))) 8
    rw [mul_pow, mul_pow] at h3; norm_num at h3; exact h3
  have hint_pt : Integrable (fun y : Momentum => ‖φ (y + ξ) * g y‖) volume :=
    (g.integrable.norm.const_mul C0).mono'
      ((φ.continuous.comp (continuous_id.add continuous_const)).mul g.continuous).norm.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]; exact mul_le_mul_of_nonneg_right (hC0 _) (norm_nonneg _))
  calc ‖schwartzCrossCorr φ g ξ‖ * (1 + spatialRad ξ) ^ 8
      ≤ (∫ y : Momentum, ‖φ (y + ξ) * g y‖) * (1 + spatialRad ξ) ^ 8 := mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) hpos.le
    _ = ∫ y : Momentum, (1 + spatialRad ξ) ^ 8 * (‖φ (y + ξ)‖ * ‖g y‖) := by
          rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [norm_mul]; ring)
    _ ≤ ∫ y : Momentum, 256 * B * ((1 + ‖y‖) ^ 8 * ‖g y‖) := by
          refine integral_mono ((hint_pt.mul_const ((1 + spatialRad ξ) ^ 8)).congr (ae_of_all _ fun y => by dsimp only; rw [norm_mul]; ring))
            (hg_int.const_mul _) fun y => ?_
          calc (1 + spatialRad ξ) ^ 8 * (‖φ (y + ξ)‖ * ‖g y‖)
              ≤ (256 * ((1 + ‖y + ξ‖) ^ 8 * (1 + ‖y‖) ^ 8)) * (‖φ (y + ξ)‖ * ‖g y‖) := mul_le_mul_of_nonneg_right (htri y) (by positivity)
            _ = 256 * ((1 + ‖y + ξ‖) ^ 8 * ‖φ (y + ξ)‖) * ((1 + ‖y‖) ^ 8 * ‖g y‖) := by ring
            _ ≤ 256 * B * ((1 + ‖y‖) ^ 8 * ‖g y‖) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hφ_bd (y + ξ)) (by norm_num)) (by positivity)
    _ = C := by rw [integral_const_mul]
private lemma crossCorr_spacelike_taylor {f g : TestFn4D} (hsep : SpacelikeSeparated f g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ SpacelikeSet,
      ‖schwartzCrossCorr f g ξ‖ ≤ C * (-minkNormSq ξ) ^ 2 / (1 + spatialRad ξ) ^ 8 := by
  let f1 := schwartzCoordDeriv 0 f; let f2 := schwartzCoordDeriv 0 f1
  let f3 := schwartzCoordDeriv 0 f2; let f4 := schwartzCoordDeriv 0 f3
  obtain ⟨C, hC, hC4⟩ := crossCorr_decay_pow8 f4 g
  refine ⟨C, hC, fun ξ hξ => ?_⟩
  set r := spatialRad ξ; have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hneg_sq : -minkNormSq ξ = r ^ 2 - ξ 0 ^ 2 := by rw [minkNormSq_eq, hr_sq]; ring
  let φ0 (t : ℝ) := schwartzCrossCorr f g (Function.update ξ 0 t); let φ1 (t : ℝ) := schwartzCrossCorr f1 g (Function.update ξ 0 t)
  let φ2 (t : ℝ) := schwartzCrossCorr f2 g (Function.update ξ 0 t); let φ3 (t : ℝ) := schwartzCrossCorr f3 g (Function.update ξ 0 t)
  let φ4 (t : ℝ) := schwartzCrossCorr f4 g (Function.update ξ 0 t)
  have hd0 (t : ℝ) : HasDerivAt φ0 (φ1 t) t := crossCorr_hasDerivAt f g ξ t; have hd1 (t : ℝ) : HasDerivAt φ1 (φ2 t) t := crossCorr_hasDerivAt f1 g ξ t
  have hd2 (t : ℝ) : HasDerivAt φ2 (φ3 t) t := crossCorr_hasDerivAt f2 g ξ t; have hd3 (t : ℝ) : HasDerivAt φ3 (φ4 t) t := crossCorr_hasDerivAt f3 g ξ t
  have h0_out (t : ℝ) (ht : r ≤ |t|) : φ0 t = 0 := schwartzCrossCorr_eq_zero_of_not_spacelike hsep fun hsp => by
    change minkNormSq (Function.update ξ 0 t) < 0 at hsp; rw [minkNormSq_eq] at hsp; simp [Function.update] at hsp
    have ht2 : r ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ hr0 ht 2
    linarith [hr_sq]
  set M := C / (1 + r) ^ 8; have hM : 0 ≤ M := by positivity
  have hbd4 (t : ℝ) : ‖φ4 t‖ ≤ M := by simpa [φ4, M, spatialRad, r, Function.update] using hC4 (Function.update ξ 0 t)
  have hξ_lt : |ξ 0| < r := by
    have hpos : 0 < r ^ 2 - ξ 0 ^ 2 := by rw [← hneg_sq]; exact neg_pos.mpr hξ
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr0]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hpow4 : ‖φ0 (ξ 0)‖ ≤ M * (r - |ξ 0|) ^ 4 := by
    rcases le_total 0 (ξ 0) with h0 | h0
    · rw [abs_of_nonneg h0]
      exact norm_le_pow4_right hM hd0 hd1 hd2 hd3 (fun t ht => h0_out t (ht.trans (le_abs_self t))) hbd4 (by linarith [abs_of_nonneg h0])
    · rw [abs_of_nonpos h0]
      have hd_neg (u v : ℝ → ℂ) (hd : ∀ t, HasDerivAt u (v t) t) (t : ℝ) : HasDerivAt (fun s => u (-s)) (-v (-t)) t := by
        simpa [Function.comp_def] using (hd (-t)).scomp t (hasDerivAt_neg t)
      have hres := norm_le_pow4_right (φ0 := fun t => φ0 (-t)) (φ1 := fun t => -φ1 (-t)) (φ2 := fun t => φ2 (-t))
        (φ3 := fun t => -φ3 (-t)) (φ4 := fun t => φ4 (-t)) hM
        (hd_neg φ0 φ1 hd0) (fun t => by have h := (hd_neg φ1 φ2 hd1 t).neg; rw [neg_neg] at h; exact h)
        (hd_neg φ2 φ3 hd2) (fun t => by have h := (hd_neg φ3 φ4 hd3 t).neg; rw [neg_neg] at h; exact h)
        (fun t ht => h0_out (-t) (by rw [abs_neg]; exact ht.trans (le_abs_self t))) (fun t => hbd4 (-t)) (s := -ξ 0) (by linarith [abs_of_nonpos h0])
      simpa using hres
  have hdiff4 : (r - |ξ 0|) ^ 4 ≤ (-minkNormSq ξ) ^ 2 := by
    rw [show (r - |ξ 0|) ^ 4 = ((r - |ξ 0|) ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) (by rw [hneg_sq, ← sq_abs (ξ 0)]; nlinarith [abs_nonneg (ξ 0), hξ_lt]) 2
  calc ‖schwartzCrossCorr f g ξ‖ = ‖φ0 (ξ 0)‖ := by simp [φ0]
    _ ≤ M * (r - |ξ 0|) ^ 4 := hpow4
    _ ≤ M * (-minkNormSq ξ) ^ 2 := mul_le_mul_of_nonneg_left hdiff4 hM
    _ = C * (-minkNormSq ξ) ^ 2 / (1 + r) ^ 8 := by simp only [M]; ring

private lemma regVec_mem_forwardTube (ξ : Momentum) {ε : ℝ} (hε : 0 < ε) : regVec ξ e0Vec ε ∈ ForwardTube :=
  ⟨by simp [regVec, e0Vec, hε], by simp [minkNormSq_eq, regVec, e0Vec]; positivity⟩
private lemma norm_freeScalarW2Ext_reg_le {m : ℝ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) (ξ : Momentum) :
    ‖freeScalarW2Ext hm (regVec ξ e0Vec ε)‖ ≤ ∫ q : Fin 3 → ℝ, Real.exp (-ε * omegaMass m q) ∂(onShellMeasure m) := by
  rw [← freeScalarW2Kernel_eq_ext hm (regVec_mem_forwardTube ξ hε)]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_freeScalarW2Kernel hm ⟨by simp [regVec, e0Vec, hε], by simp [regVec, e0Vec, hε]⟩).norm
    (integrable_exp_neg_mul_omegaMass hm hε) fun q => ?_)
  rw [Complex.norm_exp, re_neg_I_mul_minkowskiPairRC,
    show minkDot (onShellFourMom hm q) (fun μ => (regVec ξ e0Vec ε μ).im) = -ε * omegaMass m q by unfold minkDot regVec e0Vec; simp [onShellFourMom_zero]; ring]
private lemma continuous_freeScalarW2Ext_reg {m : ℝ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun ξ : Momentum => freeScalarW2Ext hm (regVec ξ e0Vec ε) := by
  rw [show (fun ξ : Momentum => freeScalarW2Ext hm (regVec ξ e0Vec ε)) = fun ξ => freeScalarW2Kernel hm (regVec ξ e0Vec ε) from
    funext fun ξ => (freeScalarW2Kernel_eq_ext hm (regVec_mem_forwardTube ξ hε)).symm]
  exact continuous_of_dominated (bound := fun q => Real.exp (-ε * omegaMass m q))
    (fun ξ => (integrable_freeScalarW2Kernel hm ⟨by simp [regVec, e0Vec, hε], by simp [regVec, e0Vec, hε]⟩).aestronglyMeasurable)
    (fun ξ => ae_of_all _ fun q => by
      rw [Complex.norm_exp, re_neg_I_mul_minkowskiPairRC,
        show minkDot (onShellFourMom hm q) (fun μ => (regVec ξ e0Vec ε μ).im) = -ε * omegaMass m q by unfold minkDot regVec e0Vec; simp [onShellFourMom_zero]; ring])
    (integrable_exp_neg_mul_omegaMass hm hε) (ae_of_all _ fun q => by unfold minkowskiPairRC minkowskiBilinC regVec e0Vec; fun_prop)
private lemma sqrt_neg_minkNormSq_le_re_extTubeSqrt {ξ s : Momentum} (hξ : ξ ∈ SpacelikeSet)
    (hs : minkNormSq s = minkNormSq ξ) (ε : ℝ) :
    Real.sqrt (-minkNormSq ξ) ≤ (extTubeSqrt (regVec s e0Vec ε)).re := by
  have hre_q : (-minkQuadC (regVec s e0Vec ε)).re = -minkNormSq ξ + ε ^ 2 := by
    rw [← hs, Complex.neg_re, minkQuadC, minkNormSq_eq]; simp [regVec, e0Vec, sq, Complex.mul_re]; ring
  calc Real.sqrt (-minkNormSq ξ) ≤ Real.sqrt ((-minkQuadC (regVec s e0Vec ε)).re) :=
        Real.sqrt_le_sqrt (by rw [hre_q]; linarith [sq_nonneg ε])
    _ ≤ (extTubeSqrt (regVec s e0Vec ε)).re :=
        sqrt_re_le_re_cpow_half (by rw [hre_q]; linarith [neg_pos.mpr (show minkNormSq ξ < 0 from hξ), sq_nonneg ε])
private lemma freeScalarW2_reg_fubini {m : ℝ} (hm : 0 < m) (u v : TestFn4D) {ε : ℝ} (hε : 0 < ε) :
    (∫ q : Fin 3 → ℝ, Complex.exp (-((ε * omegaMass m q : ℝ) : ℂ)) *
      (star (fourierOnShell hm (conjFn u) q) * fourierOnShell hm v q) ∂(onShellMeasure m)) =
    ∫ ξ : Momentum, schwartzCrossCorr u v ξ * freeScalarW2Ext hm (regVec ξ e0Vec ε) := by
  have hstar (q : Fin 3 → ℝ) : star (fourierOnShell hm (conjFn u) q) =
      ∫ x : Momentum, Complex.exp (-I * (minkDot (onShellFourMom hm q) x : ℂ)) * u x := by
    unfold fourierOnShell fourier4D; rw [Complex.star_def, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [map_mul, ← Complex.exp_conj]; simp [conjFn, Complex.conj_I])
  have hprod_int : Integrable (fun p : (Fin 3 → ℝ) × (Momentum × Momentum) =>
      Complex.exp (-I * minkowskiPairRC (onShellFourMom hm p.1) (regVec (p.2.1 - p.2.2) e0Vec ε)) *
        (u p.2.1 * v p.2.2)) ((onShellMeasure m).prod (volume.prod volume)) := by
    refine ((integrable_exp_neg_mul_omegaMass hm hε).mul_prod (u.integrable.norm.mul_prod v.integrable.norm)).mono' ?_
      (ae_of_all _ fun p => by
        rw [norm_mul, norm_mul, Complex.norm_exp, re_neg_I_mul_minkowskiPairRC,
          show minkDot (onShellFourMom hm p.1) (fun μ => (regVec (p.2.1 - p.2.2) e0Vec ε μ).im) = -ε * omegaMass m p.1 by
            unfold minkDot regVec e0Vec; simp [onShellFourMom_zero]; ring])
    refine ((Complex.continuous_exp.comp (continuous_const.mul ?_)).mul
      ((u.continuous.comp (continuous_fst.comp continuous_snd)).mul (v.continuous.comp (continuous_snd.comp continuous_snd)))).aestronglyMeasurable
    unfold minkowskiPairRC minkowskiBilinC regVec e0Vec
    simp only [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three]
    have hc (μ : Fin 4) : Continuous fun p : (Fin 3 → ℝ) × (Momentum × Momentum) => ((p.2.1 - p.2.2) μ : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_apply μ).comp ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))
    exact ((((Complex.continuous_ofReal.comp ((continuous_massShellEnergy m).comp continuous_fst)).mul ((hc 0).sub continuous_const)).sub
      ((Complex.continuous_ofReal.comp ((continuous_apply 0).comp continuous_fst)).mul ((hc 1).sub continuous_const))).sub
      ((Complex.continuous_ofReal.comp ((continuous_apply 1).comp continuous_fst)).mul ((hc 2).sub continuous_const))).sub
      ((Complex.continuous_ofReal.comp ((continuous_apply 2).comp continuous_fst)).mul ((hc 3).sub continuous_const))
  have h1 : (∫ q : Fin 3 → ℝ, Complex.exp (-((ε * omegaMass m q : ℝ) : ℂ)) *
        (star (fourierOnShell hm (conjFn u) q) * fourierOnShell hm v q) ∂(onShellMeasure m)) =
      ∫ q : Fin 3 → ℝ, ∫ xy : Momentum × Momentum,
        Complex.exp (-I * minkowskiPairRC (onShellFourMom hm q) (regVec (xy.1 - xy.2) e0Vec ε)) *
          (u xy.1 * v xy.2) ∂(volume.prod volume) ∂(onShellMeasure m) := by
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only; rw [hstar q, fourierOnShell, fourier4D, ← integral_prod_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun xy => ?_); dsimp only
    calc Complex.exp (-((ε * omegaMass m q : ℝ) : ℂ)) * ((Complex.exp (-I * (minkDot (onShellFourMom hm q) xy.1 : ℂ)) * u xy.1) *
            (Complex.exp (I * (minkDot (onShellFourMom hm q) xy.2 : ℂ)) * v xy.2))
        = (Complex.exp (-((ε * omegaMass m q : ℝ) : ℂ)) * Complex.exp (-I * (minkDot (onShellFourMom hm q) xy.1 : ℂ)) *
            Complex.exp (I * (minkDot (onShellFourMom hm q) xy.2 : ℂ))) * (u xy.1 * v xy.2) := by ring
      _ = _ := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 2
          simp only [minkowskiPairRC, minkowskiBilinC, regVec, e0Vec, minkDot,
            onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three, Pi.sub_apply]
          push_cast; linear_combination -(omegaMass m q : ℂ) * (ε : ℂ) * Complex.I_sq
  have hxy_int : Integrable (fun xy : Momentum × Momentum =>
      (u xy.1 * v xy.2) * freeScalarW2Ext hm (regVec (xy.1 - xy.2) e0Vec ε)) (volume.prod volume) :=
    ((u.integrable.norm.mul_prod v.integrable.norm).mul_const _).mono'
      (((u.continuous.comp continuous_fst).mul (v.continuous.comp continuous_snd)).mul
        ((continuous_freeScalarW2Ext_reg hm hε).comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun xy => by rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (norm_freeScalarW2Ext_reg_le hm hε _) (by positivity))
  have hyξ_int : Integrable (fun yξ : Momentum × Momentum =>
      (u (yξ.1 + yξ.2) * v yξ.1) * freeScalarW2Ext hm (regVec yξ.2 e0Vec ε)) (volume.prod volume) :=
    ((measurePreserving_shear.integrable_comp_emb shearEquiv.measurableEmbedding).mpr hxy_int).congr
      (ae_of_all _ fun p => by simp [shearEquiv, add_sub_cancel_left])
  rw [h1, integral_integral_swap hprod_int,
    show (∫ xy : Momentum × Momentum, ∫ q : Fin 3 → ℝ,
        Complex.exp (-I * minkowskiPairRC (onShellFourMom hm q) (regVec (xy.1 - xy.2) e0Vec ε)) *
          (u xy.1 * v xy.2) ∂(onShellMeasure m) ∂(volume.prod volume)) =
      ∫ xy : Momentum × Momentum, (u xy.1 * v xy.2) * freeScalarW2Ext hm (regVec (xy.1 - xy.2) e0Vec ε) ∂(volume.prod volume) from
      integral_congr_ae (ae_of_all _ fun xy => by
        dsimp only; rw [integral_mul_const, mul_comm]
        change u xy.1 * v xy.2 * freeScalarW2Kernel hm (regVec (xy.1 - xy.2) e0Vec ε) = _
        rw [freeScalarW2Kernel_eq_ext hm (regVec_mem_forwardTube _ hε)]),
    integral_prod_symm _ hxy_int,
    show (∫ y : Momentum, ∫ x : Momentum, (u x * v y) * freeScalarW2Ext hm (regVec (x - y) e0Vec ε)) =
      ∫ y : Momentum, ∫ ξ : Momentum, (u (y + ξ) * v y) * freeScalarW2Ext hm (regVec ξ e0Vec ε) from
      integral_congr_ae (ae_of_all _ fun y => by
        dsimp only; rw [← integral_add_left_eq_self (fun ξ => (u ξ * v y) * freeScalarW2Ext hm (regVec (ξ - y) e0Vec ε)) y]
        exact integral_congr_ae (ae_of_all _ fun ξ => by simp [add_sub_cancel_left])),
    integral_integral_swap hyξ_int]
  exact integral_congr_ae (ae_of_all _ fun ξ => integral_mul_const _ _)

private lemma integrable_spacelike_dom {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C) :
    Integrable (Set.indicator SpacelikeSet fun ξ : Momentum =>
      (216 * C / m) * spatialRad ξ / (1 + spatialRad ξ) ^ 8) volume := by
  let dom : Momentum → ℝ := Set.indicator SpacelikeSet fun ξ => (216 * C / m) * spatialRad ξ / (1 + spatialRad ξ) ^ 8
  let e : Momentum ≃ᵐ ℝ × (Fin 3 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => (volume : Measure ℝ)) 0).symm
  have hmeas_sp : MeasurableSet SpacelikeSet := (isOpen_lt (by unfold minkNormSq minkDot; fun_prop) continuous_const).measurableSet
  have hdom_m : AEStronglyMeasurable (fun p : ℝ × (Fin 3 → ℝ) => dom (e.symm p))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))) :=
    ((((continuous_const.mul continuous_spatialRad).div ((continuous_const.add continuous_spatialRad).pow 8)
      (fun ξ => (show 0 < (1 + spatialRad ξ) ^ 8 by unfold spatialRad; positivity).ne')).measurable.indicator hmeas_sp).comp
      e.symm.measurable).aestronglyMeasurable
  have he_cons (t : ℝ) (q : Fin 3 → ℝ) : e.symm (t, q) = Fin.cons t q := by ext μ; cases μ using Fin.cases <;> simp [e]
  have hslice (q : Fin 3 → ℝ) (t : ℝ) :
      dom (e.symm (t, q)) =
        Set.indicator (Set.Ioo (-Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) (Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)))
          (fun _ => (216 * C / m) * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) / (1 + Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) ^ 8) t := by
    set rq := Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2); have hrq_sq : rq ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := Real.sq_sqrt (by positivity)
    have hsp_iff : e.symm (t, q) ∈ SpacelikeSet ↔ t ∈ Set.Ioo (-rq) rq := by
      change minkNormSq (e.symm (t, q)) < 0 ↔ -rq < t ∧ t < rq
      rw [he_cons, minkNormSq_eq, Fin.cons_zero, show Fin.cons (α := fun _ => ℝ) t q 1 = q 0 from rfl,
        show Fin.cons (α := fun _ => ℝ) t q 2 = q 1 from rfl, show Fin.cons (α := fun _ => ℝ) t q 3 = q 2 from rfl]
      constructor
      · intro h; exact abs_lt.mp (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith [hrq_sq]))
      · rintro ⟨ha, hb⟩
        have hsq : t ^ 2 < rq ^ 2 := by rw [← sq_abs t]; exact pow_lt_pow_left₀ (abs_lt.mpr ⟨ha, hb⟩) (abs_nonneg t) (by norm_num)
        linarith [hrq_sq]
    by_cases ht : t ∈ Set.Ioo (-rq) rq
    · dsimp only [dom]; rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hsp_iff.mpr ht), he_cons]; rfl
    · dsimp only [dom]; rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hsp_iff.mp ht)]
  have hprod_int : Integrable (fun p : ℝ × (Fin 3 → ℝ) => dom (e.symm p))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))) := by
    rw [integrable_prod_iff' hdom_m]
    refine ⟨ae_of_all _ fun q => by simp_rw [hslice q]; exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo, ?_⟩
    have hval (q : Fin 3 → ℝ) : ∫ t : ℝ, ‖dom (e.symm (t, q))‖ = (2 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) *
        ((216 * C / m) * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) / (1 + Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) ^ 8) := by
      set rq := Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2); have hc_nn : 0 ≤ (216 * C / m) * rq / (1 + rq) ^ 8 := by positivity
      rw [show (∫ t : ℝ, ‖dom (e.symm (t, q))‖) = ∫ t : ℝ, Set.indicator (Set.Ioo (-rq) rq) (fun _ => (216 * C / m) * rq / (1 + rq) ^ 8) t from
          integral_congr_ae (ae_of_all _ fun t => by
            dsimp only; rw [hslice q t]; by_cases ht : t ∈ Set.Ioo (-rq) rq
            · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg hc_nn]
            · rw [Set.indicator_of_notMem ht, norm_zero]),
        integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)])]; ring
    simp_rw [hval]
    have hq_int : Integrable (fun q : Fin 3 → ℝ => (432 * C / m) * ∏ i : Fin 3, (1 + q i ^ 2)⁻¹)
        (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) :=
      (Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ)) (f := fun _ x => (1 + x ^ 2)⁻¹) fun _ => integrable_inv_one_add_sq).const_mul _
    have hrq_cont : Continuous fun q : Fin 3 → ℝ => Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) :=
      Real.continuous_sqrt.comp ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add ((continuous_apply 2).pow 2))
    refine hq_int.mono' (((continuous_const.mul hrq_cont).mul ((continuous_const.mul hrq_cont).div
      ((continuous_const.add hrq_cont).pow 8) (fun q => (show 0 < (1 + Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) ^ 8 by positivity).ne'))).aestronglyMeasurable)
      (ae_of_all _ fun q => ?_)
    set rq := Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2); rw [Real.norm_of_nonneg (by positivity)]
    have h1 (i : Fin 3) : 1 + q i ^ 2 ≤ (1 + rq) ^ 2 := by
      have hqi : q i ^ 2 ≤ rq ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]
      nlinarith [Real.sqrt_nonneg (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)]
    have hprod_le : (1 + q 0 ^ 2) * (1 + q 1 ^ 2) * (1 + q 2 ^ 2) ≤ (1 + rq) ^ 6 := by
      have h123 := mul_le_mul (mul_le_mul (h1 0) (h1 1) (by positivity) (by positivity)) (h1 2) (by positivity) (by positivity)
      linarith [show ((1 + rq) ^ 2 * (1 + rq) ^ 2) * (1 + rq) ^ 2 = (1 + rq) ^ 6 by ring]
    have hp_pos : 0 < (1 + q 0 ^ 2) * (1 + q 1 ^ 2) * (1 + q 2 ^ 2) := by positivity
    rw [Fin.prod_univ_three]
    calc (2 * rq) * ((216 * C / m) * rq / (1 + rq) ^ 8) = (432 * C / m) * (rq ^ 2 / (1 + rq) ^ 8) := by ring
      _ ≤ (432 * C / m) * ((1 + rq) ^ 2 / (1 + rq) ^ 8) := by gcongr; nlinarith [Real.sqrt_nonneg (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)]
      _ = (432 * C / m) * ((1 + rq) ^ 6)⁻¹ := by rw [show (1 + rq) ^ 8 = (1 + rq) ^ 2 * (1 + rq) ^ 6 by ring, div_mul_eq_div_div, div_self (pow_ne_zero 2 (by positivity)), one_div]
      _ ≤ (432 * C / m) * ((1 + q 0 ^ 2) * (1 + q 1 ^ 2) * (1 + q 2 ^ 2))⁻¹ := mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) hp_pos).mpr hprod_le) (by positivity)
      _ = (432 * C / m) * ((1 + q 0 ^ 2)⁻¹ * (1 + q 1 ^ 2)⁻¹ * (1 + q 2 ^ 2)⁻¹) := by field_simp [hp_pos.ne']
  rw [volume_pi]; exact (hmp.integrable_comp_emb e.symm.measurableEmbedding).mp hprod_int

/-- **Full-Generality Schwartz Spacelike Microcausality:** for any two Schwartz test functions
`f g : TestFn4D` with `SpacelikeSeparated f g`, `freeScalarW2 hm (conjFn f) g = freeScalarW2 hm (conjFn g) f`. -/
theorem freeScalarW2_spacelike_comm_zero_schwartz {m : ℝ} (hm : 0 < m) {f g : TestFn4D}
    (hsep : SpacelikeSeparated f g) : freeScalarW2 hm (conjFn f) g = freeScalarW2 hm (conjFn g) f := by
  let εs : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹; have hεs_pos (n : ℕ) : 0 < εs n := inv_pos.mpr (by positivity)
  have hεs_lim : Tendsto εs atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Δ : ℕ → ℂ := fun n => ∫ q : Fin 3 → ℝ, Complex.exp (-((εs n * omegaMass m q : ℝ) : ℂ)) *
    (star (fourierOnShell hm (conjFn f) q) * fourierOnShell hm g q -
     star (fourierOnShell hm (conjFn g) q) * fourierOnShell hm f q) ∂(onShellMeasure m)
  have hf_int : Integrable (fun q => star (fourierOnShell hm (conjFn f) q) * fourierOnShell hm g q) (onShellMeasure m) :=
    (memLp_fourierOnShell_schwartz hm (conjTestFn f)).star.integrable_mul (memLp_fourierOnShell_schwartz hm g)
  have hg_int : Integrable (fun q => star (fourierOnShell hm (conjFn g) q) * fourierOnShell hm f q) (onShellMeasure m) :=
    (memLp_fourierOnShell_schwartz hm (conjTestFn g)).star.integrable_mul (memLp_fourierOnShell_schwartz hm f)
  have hL_lim : Tendsto Δ atTop (𝓝 (freeScalarW2 hm (conjFn f) g - freeScalarW2 hm (conjFn g) f)) := by
    rw [freeScalarW2, freeScalarW2, ← integral_sub hf_int hg_int]
    refine tendsto_integral_of_dominated_convergence
      (fun q => ‖star (fourierOnShell hm (conjFn f) q) * fourierOnShell hm g q -
        star (fourierOnShell hm (conjFn g) q) * fourierOnShell hm f q‖)
      (fun n => ((Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_massShellEnergy m))).neg).aestronglyMeasurable).mul (hf_int.sub hg_int).aestronglyMeasurable)
      (hf_int.sub hg_int).norm
      (fun n => ae_of_all _ fun q => by
        rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hεs_pos n).le (massShellEnergy_pos hm q).le))))
      (ae_of_all _ fun q => by
        have hc : Continuous fun ε : ℝ => Complex.exp (-((ε * omegaMass m q : ℝ) : ℂ)) := by fun_prop
        simpa using ((hc.continuousAt (x := (0 : ℝ))).tendsto.comp hεs_lim).mul_const _)
  have hΔ_eq (n : ℕ) : Δ n = ∫ ξ : Momentum, schwartzCrossCorr f g ξ *
      (freeScalarW2Ext hm (regVec ξ e0Vec (εs n)) - freeScalarW2Ext hm (regVec (-ξ) e0Vec (εs n))) := by
    have hi (h : (Fin 3 → ℝ) → ℂ) (hh : Integrable h (onShellMeasure m)) :
        Integrable (fun q => Complex.exp (-((εs n * omegaMass m q : ℝ) : ℂ)) * h q) (onShellMeasure m) :=
      hh.norm.mono' ((Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_massShellEnergy m))).neg).aestronglyMeasurable.mul hh.aestronglyMeasurable)
        (ae_of_all _ fun q => by
          rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hεs_pos n).le (massShellEnergy_pos hm q).le))))
    have hflip : ∫ ξ : Momentum, schwartzCrossCorr g f ξ * freeScalarW2Ext hm (regVec ξ e0Vec (εs n)) =
        ∫ ξ : Momentum, schwartzCrossCorr f g ξ * freeScalarW2Ext hm (regVec (-ξ) e0Vec (εs n)) := by
      rw [← integral_neg_eq_self (fun ξ : Momentum => schwartzCrossCorr g f ξ * freeScalarW2Ext hm (regVec ξ e0Vec (εs n)))]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_); dsimp only; congr 1
      unfold schwartzCrossCorr; rw [← integral_add_right_eq_self (fun y => g (y + -ξ) * f y) ξ]
      exact integral_congr_ae (ae_of_all _ fun y => by simp [add_assoc, mul_comm, add_comm])
    have hW_int (s : Momentum → Momentum) (hs : Continuous s) :
        Integrable (fun ξ : Momentum => schwartzCrossCorr f g ξ * freeScalarW2Ext hm (regVec (s ξ) e0Vec (εs n))) volume :=
      ((integrable_schwartzCrossCorr f g).norm.mul_const _).mono'
        ((continuous_schwartzCrossCorr f g).mul ((continuous_freeScalarW2Ext_reg hm (hεs_pos n)).comp hs)).aestronglyMeasurable
        (ae_of_all _ fun ξ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_freeScalarW2Ext_reg_le hm (hεs_pos n) _) (norm_nonneg _))
    rw [show Δ n = (∫ q, Complex.exp (-((εs n * omegaMass m q : ℝ) : ℂ)) * (star (fourierOnShell hm (conjFn f) q) * fourierOnShell hm g q) ∂(onShellMeasure m)) -
          (∫ q, Complex.exp (-((εs n * omegaMass m q : ℝ) : ℂ)) * (star (fourierOnShell hm (conjFn g) q) * fourierOnShell hm f q) ∂(onShellMeasure m)) by
        rw [← integral_sub (hi _ hf_int) (hi _ hg_int)]; exact integral_congr_ae (ae_of_all _ fun q => by ring),
      freeScalarW2_reg_fubini hm f g (hεs_pos n), freeScalarW2_reg_fubini hm g f (hεs_pos n), hflip,
      ← integral_sub (hW_int (fun ξ => ξ) continuous_id) (hW_int Neg.neg continuous_neg)]
    exact integral_congr_ae (ae_of_all _ fun ξ => by ring)
  obtain ⟨C, hC, hC_bd⟩ := crossCorr_spacelike_taylor hsep
  have hR_lim : Tendsto Δ atTop (𝓝 0) := by
    rw [show Δ = fun n => ∫ ξ : Momentum, schwartzCrossCorr f g ξ *
        (freeScalarW2Ext hm (regVec ξ e0Vec (εs n)) - freeScalarW2Ext hm (regVec (-ξ) e0Vec (εs n))) from funext hΔ_eq,
      show (0 : ℂ) = ∫ _ : Momentum, (0 : ℂ) from (integral_zero _ _).symm]
    refine tendsto_integral_of_dominated_convergence
      (Set.indicator SpacelikeSet fun ξ => (216 * C / m) * spatialRad ξ / (1 + spatialRad ξ) ^ 8)
      (fun n => ((continuous_schwartzCrossCorr f g).mul ((continuous_freeScalarW2Ext_reg hm (hεs_pos n)).sub
        ((continuous_freeScalarW2Ext_reg hm (hεs_pos n)).comp continuous_neg))).aestronglyMeasurable)
      (integrable_spacelike_dom hm hC) ?_ (ae_of_all _ fun ξ => ?_)
    · intro n; refine ae_of_all _ fun ξ => ?_
      by_cases hξ : ξ ∈ SpacelikeSet
      · rw [Set.indicator_of_mem hξ]
        have hpos : 0 < -minkNormSq ξ := neg_pos.mpr hξ; have hu_pos : 0 < Real.sqrt (-minkNormSq ξ) := Real.sqrt_pos.mpr hpos
        have hW1 := norm_freeScalarW2Ext_le hm hu_pos (sqrt_neg_minkNormSq_le_re_extTubeSqrt hξ rfl (εs n))
        have hW2 := norm_freeScalarW2Ext_le hm hu_pos (sqrt_neg_minkNormSq_le_re_extTubeSqrt (s := -ξ) hξ (by simp [minkNormSq_eq]) (εs n))
        have hsum : 108 / (m * Real.sqrt (-minkNormSq ξ) ^ 3) + 108 / (m * Real.sqrt (-minkNormSq ξ) ^ 3) = 216 / (m * Real.sqrt (-minkNormSq ξ) ^ 3) := by ring
        have hsqrt_le : Real.sqrt (-minkNormSq ξ) ≤ spatialRad ξ := by
          unfold spatialRad; exact Real.sqrt_le_sqrt (by rw [minkNormSq_eq]; linarith [sq_nonneg (ξ 0)])
        calc ‖schwartzCrossCorr f g ξ * (freeScalarW2Ext hm (regVec ξ e0Vec (εs n)) - freeScalarW2Ext hm (regVec (-ξ) e0Vec (εs n)))‖
            = ‖schwartzCrossCorr f g ξ‖ * ‖freeScalarW2Ext hm (regVec ξ e0Vec (εs n)) - freeScalarW2Ext hm (regVec (-ξ) e0Vec (εs n))‖ := norm_mul _ _
          _ ≤ (C * (-minkNormSq ξ) ^ 2 / (1 + spatialRad ξ) ^ 8) * (216 / (m * Real.sqrt (-minkNormSq ξ) ^ 3)) :=
              mul_le_mul (hC_bd ξ hξ) ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) (by positivity)
          _ = (216 * C / m) * Real.sqrt (-minkNormSq ξ) / (1 + spatialRad ξ) ^ 8 := by
              have hcube : Real.sqrt (-minkNormSq ξ) ^ 3 = (-minkNormSq ξ) * Real.sqrt (-minkNormSq ξ) := by
                rw [pow_succ, Real.sq_sqrt hpos.le, mul_comm]
              have h3 : (1 + spatialRad ξ) ^ 8 ≠ 0 := (show 0 < (1 + spatialRad ξ) ^ 8 by unfold spatialRad; positivity).ne'
              rw [hcube]; field_simp [hm.ne', hpos.ne', hu_pos.ne', h3]; rw [Real.sq_sqrt hpos.le]; ring
          _ ≤ (216 * C / m) * spatialRad ξ / (1 + spatialRad ξ) ^ 8 := by gcongr
      · rw [schwartzCrossCorr_eq_zero_of_not_spacelike hsep hξ, zero_mul, norm_zero, Set.indicator_of_notMem hξ]
    · by_cases hξ : ξ ∈ SpacelikeSet
      · have hpos : 0 < -minkNormSq ξ := neg_pos.mpr hξ
        have hlim_W (s : Momentum) (hs : minkNormSq s = minkNormSq ξ) :
            Tendsto (fun n => freeScalarW2Ext hm (regVec s e0Vec (εs n))) atTop (𝓝 (freeScalarW2Ext hm (realVecC ξ))) := by
          have hq_lim : Tendsto (fun n => -minkQuadC (regVec s e0Vec (εs n))) atTop (𝓝 ((-minkNormSq ξ : ℝ) : ℂ)) := by
            have heq (n : ℕ) : -minkQuadC (regVec s e0Vec (εs n)) =
                ((-minkNormSq ξ + εs n ^ 2 : ℝ) : ℂ) + I * ((2 * s 0 * εs n : ℝ) : ℂ) := by
              rw [← hs, minkQuadC, minkNormSq_eq]; simp [regVec, e0Vec, sq]
              linear_combination -(εs n : ℂ) ^ 2 * Complex.I_sq
            simp_rw [heq]
            have hc : Continuous fun ε : ℝ => ((-minkNormSq ξ + ε ^ 2 : ℝ) : ℂ) + I * ((2 * s 0 * ε : ℝ) : ℂ) := by fun_prop
            simpa [Function.comp_def] using (hc.continuousAt (x := (0 : ℝ))).tendsto.comp hεs_lim
          have hw_lim : Tendsto (fun n => extTubeSqrt (regVec s e0Vec (εs n))) atTop (𝓝 (extTubeSqrt (realVecC ξ))) := by
            have hslit : ((-minkNormSq ξ : ℝ) : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hpos))
            rw [show extTubeSqrt (realVecC ξ) = ((-minkNormSq ξ : ℝ) : ℂ) ^ (1 / 2 : ℂ) by simp [extTubeSqrt, minkQuadC_realVecC]]
            exact (Complex.hasStrictDerivAt_cpow_const hslit).hasDerivAt.continuousAt.tendsto.comp hq_lim
          refine tendsto_integral_of_dominated_convergence
            (fun q => Real.exp (-Real.sqrt (-minkNormSq ξ) * omegaMass m q))
            (fun n => (integrable_freeScalarW2Ext_of_re_pos hm (extTubeSqrt_re_pos_of_mem_extendedTube
              (forwardTube_subset_extendedTube (regVec_mem_forwardTube s (hεs_pos n))))).aestronglyMeasurable)
            (integrable_exp_neg_mul_omegaMass hm (Real.sqrt_pos.mpr hpos))
            (fun n => ae_of_all _ fun q => by
              rw [Complex.norm_exp, show (-extTubeSqrt (regVec s e0Vec (εs n)) * (omegaMass m q : ℂ)).re =
                -(extTubeSqrt (regVec s e0Vec (εs n))).re * omegaMass m q by simp]
              exact Real.exp_le_exp.mpr (by nlinarith [sqrt_neg_minkNormSq_le_re_extTubeSqrt hξ hs (εs n), massShellEnergy_pos hm q]))
            (ae_of_all _ fun q => (Complex.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousAt.tendsto.comp hw_lim)
        simpa [sub_self, mul_zero] using ((hlim_W ξ rfl).sub (hlim_W (-ξ) (by simp [minkNormSq_eq]))).const_mul (schwartzCrossCorr f g ξ)
      · have h0 := schwartzCrossCorr_eq_zero_of_not_spacelike hsep hξ
        have hzero : (fun n : ℕ => schwartzCrossCorr f g ξ *
            (freeScalarW2Ext hm (regVec ξ e0Vec (εs n)) - freeScalarW2Ext hm (regVec (-ξ) e0Vec (εs n)))) = fun _ => 0 :=
          funext fun n => by rw [h0, zero_mul]
        rw [hzero]; exact tendsto_const_nhds
  exact sub_eq_zero.mp (tendsto_nhds_unique hL_lim hR_lim)

end
end EverythingIsALie.Spacetime.Wightman
