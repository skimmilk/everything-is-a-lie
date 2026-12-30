/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanKernel

/-!
# Unconditional Interacting 2-Point Minkowski Wightman Distribution for Arbitrary `TestFnR2`

Removes the radial-test-function restriction completely for the unconditional `ISO(2)`-invariant
Half-Dirichlet continuum `φ⁴₂` limit (`m > 0, lam ≥ 0`):

1. **Definition (`dirHDWightman2`)**: for EVERY pair `f, g : TestFnR2` (with NO radial, positivity,
   or support-location restriction),
   `dirHDWightman2 hm hlam f g := ∫ z, star (minkFourier f z) * minkFourier g z ∂ν_W`.
2. **Bilinearity, Hermiticity, Wightman Positivity, and Spectral Condition `H ≥ |P|`:**
   `dirHDWightman2_add_left`, `dirHDWightman2_add_right`, `dirHDWightman2_smul_left`,
   `dirHDWightman2_smul_right`, `dirHDWightman2_hermitian`, `dirHDWightman2_self_nonneg`,
   `dirHDWightman2_eq_zero_of_eqOn_cone`.
3. **Exact 1+1D Poincaré (`SO⁺(1, 1) ⋉ ℝ^{1,1}`) Covariance (`dirHDWightman2_poincare_invariant`):**
   `dirHDWightman2 hm hlam (f.poincareAct β a) (g.poincareAct β a) = dirHDWightman2 hm hlam f g`
   for EVERY `β : ℝ`, `a : ℝ × ℝ`, and arbitrary `f, g : TestFnR2`.
4. **Exact 1+1D Spacelike Locality (`dirHDWightman2_spacelike_locality`):**
   `dirHDWightman2 hm hlam f g = dirHDWightman2 hm hlam g f` whenever `tsupport f.toFun` and
   `tsupport g.toFun` are spacelike separated (`∀ x ∈ tsupport f.toFun, ∀ y ∈ tsupport g.toFun,
   (x.1 - y.1)² < (x.2 - y.2)²`).
5. **Exact Euclidean Schwinger Match (`dirHDWightman2_euclid_match`):**
   connects `dirHDWightmanMeasure2` directly to `phi4R2HDSchwinger 2` for all `f, g : PosTestFnR2`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section GeneralTwoPointWightman

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-! ### 1. Sigma-Finiteness of `dirHDWightmanMeasure2` and Definition of `dirHDWightman2` -/

lemma sigmaFinite_dirHDWightmanMeasure2 : SigmaFinite (dirHDWightmanMeasure2 hm hlam) := by
  obtain ⟨C, _, hbd⟩ := dirHDWightmanMeasure2_Iic_le hm hlam
  refine ⟨⟨{
    set := fun n => {z : ℂ | z.re ≤ (n : ℝ) + 1}
    set_mem := fun _ => trivial
    finite := fun n => lt_of_le_of_lt (hbd (by linarith [Nat.cast_nonneg (α := ℝ) n])) ENNReal.ofReal_lt_top
    spanning := Set.eq_univ_iff_forall.mpr fun z =>
      Set.mem_iUnion.mpr ⟨Nat.ceil (max z.re 0), by
        have h1 : z.re ≤ max z.re 0 := le_max_left _ _
        have h2 : max z.re 0 ≤ (Nat.ceil (max z.re 0) : ℝ) := Nat.le_ceil _
        change z.re ≤ (Nat.ceil (max z.re 0) : ℝ) + 1
        linarith⟩ }⟩⟩

/-- **Unconditional Interacting 2-Point Minkowski Wightman Distribution** for arbitrary
`f, g : TestFnR2` (`m > 0, lam ≥ 0`, with NO radial or support restriction). -/
def dirHDWightman2 (f g : TestFnR2) : ℂ :=
  ∫ z, starRingEnd ℂ (minkFourier f z) * minkFourier g z ∂(dirHDWightmanMeasure2 hm hlam)

theorem dirHDWightman2_integrable (f g : TestFnR2) :
    Integrable (fun z : ℂ => starRingEnd ℂ (minkFourier f z) * minkFourier g z)
      (dirHDWightmanMeasure2 hm hlam) := by
  let Cf : ℝ := (2 : ℝ) ^ 3 * ((∫ x : ℝ × ℝ, |f.toFun x|) + (∫ x : ℝ × ℝ, |(f.partial1Iter 3).toFun x|))
  let Cg : ℝ := (2 : ℝ) ^ 3 * ((∫ x : ℝ × ℝ, |g.toFun x|) + (∫ x : ℝ × ℝ, |(g.partial1Iter 3).toFun x|))
  have hCf_nn : 0 ≤ Cf := by
    dsimp only [Cf]
    exact mul_nonneg (by positivity) (add_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _))
  have hCg_nn : 0 ≤ Cg := by
    dsimp only [Cg]
    exact mul_nonneg (by positivity) (add_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _))
  refine ((dirHDWightmanMeasure2_integrable_inv_pow6 hm hlam).const_mul (Cf * Cg)).mono'
    ((Complex.continuous_conj.comp (continuous_minkFourier f)).mul
      (continuous_minkFourier g)).aestronglyMeasurable
    ((dirHDWightmanMeasure2_ae_cone hm hlam).mono fun z hz => ?_)
  have hnn : 0 ≤ z.re := (abs_nonneg _).trans hz
  have hf := minkFourier_poly_decay 3 f z
  have hg := minkFourier_poly_decay 3 g z
  rw [abs_of_nonneg hnn] at hf hg
  rw [norm_mul, Complex.norm_conj]
  calc ‖minkFourier f z‖ * ‖minkFourier g z‖
      ≤ (Cf * (1 + z.re)⁻¹ ^ 3) * (Cg * (1 + z.re)⁻¹ ^ 3) :=
        mul_le_mul hf hg (norm_nonneg _) (mul_nonneg hCf_nn (by positivity))
    _ = Cf * Cg * (1 + z.re)⁻¹ ^ 6 := by ring

/-! ### 2. Bilinearity, Hermiticity, Positivity, and Spectral Condition `H ≥ |P|` -/

theorem dirHDWightman2_add_left (f₁ f₂ g : TestFnR2) :
    dirHDWightman2 hm hlam (f₁ + f₂) g = dirHDWightman2 hm hlam f₁ g + dirHDWightman2 hm hlam f₂ g := by
  unfold dirHDWightman2
  rw [← integral_add (dirHDWightman2_integrable hm hlam f₁ g) (dirHDWightman2_integrable hm hlam f₂ g)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only; rw [minkFourier_add, map_add, add_mul]

theorem dirHDWightman2_add_right (f g₁ g₂ : TestFnR2) :
    dirHDWightman2 hm hlam f (g₁ + g₂) = dirHDWightman2 hm hlam f g₁ + dirHDWightman2 hm hlam f g₂ := by
  unfold dirHDWightman2
  rw [← integral_add (dirHDWightman2_integrable hm hlam f g₁) (dirHDWightman2_integrable hm hlam f g₂)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only; rw [minkFourier_add, mul_add]

theorem dirHDWightman2_smul_left (c : ℝ) (f g : TestFnR2) :
    dirHDWightman2 hm hlam (c • f) g = (c : ℂ) * dirHDWightman2 hm hlam f g := by
  unfold dirHDWightman2; rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only; rw [minkFourier_smul, map_mul, Complex.conj_ofReal, mul_assoc]

theorem dirHDWightman2_smul_right (c : ℝ) (f g : TestFnR2) :
    dirHDWightman2 hm hlam f (c • g) = (c : ℂ) * dirHDWightman2 hm hlam f g := by
  unfold dirHDWightman2; rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only; rw [minkFourier_smul]; ring

theorem dirHDWightman2_hermitian (f g : TestFnR2) :
    starRingEnd ℂ (dirHDWightman2 hm hlam f g) = dirHDWightman2 hm hlam g f := by
  unfold dirHDWightman2; rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only; rw [map_mul, Complex.conj_conj, mul_comm]

theorem dirHDWightman2_self_nonneg (f : TestFnR2) :
    (dirHDWightman2 hm hlam f f).im = 0 ∧ 0 ≤ (dirHDWightman2 hm hlam f f).re := by
  have hreal : dirHDWightman2 hm hlam f f =
      ((∫ z, ‖minkFourier f z‖ ^ 2 ∂(dirHDWightmanMeasure2 hm hlam) : ℝ) : ℂ) := by
    unfold dirHDWightman2
    change _ = Complex.ofRealCLM (∫ z, ‖minkFourier f z‖ ^ 2 ∂(dirHDWightmanMeasure2 hm hlam))
    rw [← Complex.ofRealCLM.integral_comp_comm ((dirHDWightman2_integrable hm hlam f f).norm.congr
      (ae_of_all _ fun z => by dsimp only; rw [norm_mul, Complex.norm_conj, sq]))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [Complex.ofRealCLM_apply]
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [hreal, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, integral_nonneg fun _ => sq_nonneg _⟩

theorem dirHDWightman2_eq_zero_of_eqOn_cone (f g : TestFnR2)
    (hg : ∀ z : ℂ, |z.im| ≤ z.re → minkFourier g z = 0) :
    dirHDWightman2 hm hlam f g = 0 := by
  unfold dirHDWightman2
  have hae : (fun z : ℂ => starRingEnd ℂ (minkFourier f z) * minkFourier g z) =ᵐ[dirHDWightmanMeasure2 hm hlam]
      fun _ => (0 : ℂ) :=
    (dirHDWightmanMeasure2_ae_cone hm hlam).mono fun z hz => by simp [hg z hz]
  rw [integral_congr_ae hae, integral_zero]

/-! ### 3. Exact 1+1D Poincaré (`SO⁺(1, 1) ⋉ ℝ^{1,1}`) Covariance for Arbitrary `f, g : TestFnR2` -/

/-- **Unconditional Exact 1+1D Poincaré Covariance of `dirHDWightman2`** for ALL `f, g : TestFnR2`
(`m > 0, lam ≥ 0`, with NO radial restriction). -/
theorem dirHDWightman2_poincare_invariant (β : ℝ) (a : ℝ × ℝ) (f g : TestFnR2) :
    dirHDWightman2 hm hlam (f.poincareAct β a) (g.poincareAct β a) = dirHDWightman2 hm hlam f g := by
  unfold dirHDWightman2
  have hmap := dirHDWightmanMeasure2_map_minkMomBoost hm hlam β
  have hmeas_fg : AEStronglyMeasurable (fun z : ℂ => starRingEnd ℂ (minkFourier f z) * minkFourier g z)
      ((dirHDWightmanMeasure2 hm hlam).map (minkMomBoost β)) :=
    ((Complex.continuous_conj.comp (continuous_minkFourier f)).mul
      (continuous_minkFourier g)).aestronglyMeasurable
  conv_rhs => rw [← hmap]
  rw [integral_map (measurable_minkMomBoost β).aemeasurable hmeas_fg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only; rw [minkFourier_poincareAct, minkFourier_poincareAct, map_mul]
  have hunit : starRingEnd ℂ (coneExpKernel (I * (a.1 : ℂ), (a.2 : ℂ)) z) *
      coneExpKernel (I * (a.1 : ℂ), (a.2 : ℂ)) z = 1 := by
    rw [coneExpKernel_conj]; unfold coneExpKernel; rw [← Complex.exp_add]
    have h0 : (-((starRingEnd ℂ (I * (a.1 : ℂ)), -starRingEnd ℂ (a.2 : ℂ)).1) * (z.re : ℂ) +
        I * (starRingEnd ℂ (I * (a.1 : ℂ)), -starRingEnd ℂ (a.2 : ℂ)).2 * (z.im : ℂ)) +
        (-(I * (a.1 : ℂ)) * (z.re : ℂ) + I * (a.2 : ℂ) * (z.im : ℂ)) = 0 := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [h0, Complex.exp_zero]
  linear_combination (starRingEnd ℂ (minkFourier f (minkMomBoost β z)) * minkFourier g (minkMomBoost β z)) * hunit

/-! ### 4. Regularized Kernel Representation & Exact 1+1D Spacelike Locality -/

private lemma dirHDWightman2_eps_eq_kernel {ε : ℝ} (hε : 0 < ε) (f g : TestFnR2) :
    (∫ z, Complex.exp (-((ε : ℝ) : ℂ) * (z.re : ℂ)) * starRingEnd ℂ (minkFourier f z) * minkFourier g z
      ∂(dirHDWightmanMeasure2 hm hlam)) =
    ∫ p : (ℝ × ℝ) × (ℝ × ℝ), ((f.toFun p.1 * g.toFun p.2 : ℝ) : ℂ) *
      dirHDTwoPointKernel hm hlam ((ε : ℂ) + I * ((p.2.1 - p.1.1 : ℝ) : ℂ), ((p.2.2 - p.1.2 : ℝ) : ℂ)) := by
  let ν := dirHDWightmanMeasure2 hm hlam
  have : SigmaFinite ν := sigmaFinite_dirHDWightmanMeasure2 hm hlam
  let F : ℂ → (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun z p =>
    ((f.toFun p.1 * g.toFun p.2 : ℝ) : ℂ) *
      coneExpKernel ((ε : ℂ) + I * ((p.2.1 - p.1.1 : ℝ) : ℂ), ((p.2.2 - p.1.2 : ℝ) : ℂ)) z
  have hF_z (z : ℂ) : (∫ p : (ℝ × ℝ) × (ℝ × ℝ), F z p) =
      Complex.exp (-((ε : ℝ) : ℂ) * (z.re : ℂ)) * starRingEnd ℂ (minkFourier f z) * minkFourier g z := by
    have hprod_int : Integrable (F z) (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) := by
      have hf_i : Integrable (fun x : ℝ × ℝ => starRingEnd ℂ (((f.toFun x : ℝ) : ℂ) *
          coneExpKernel (I * (x.1 : ℂ), (x.2 : ℂ)) z)) (volume : Measure (ℝ × ℝ)) :=
        Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_minkFourier_integrand f z)
      have hg_i := integrable_minkFourier_integrand g z
      have hp := (hf_i.mul_prod hg_i).const_mul (Complex.exp (-((ε : ℝ) : ℂ) * (z.re : ℂ)))
      refine hp.congr (ae_of_all _ fun p => ?_)
      dsimp only [F]
      rw [map_mul, Complex.conj_ofReal, coneExpKernel_conj, Complex.ofReal_mul]
      have hker : Complex.exp (-((ε : ℝ) : ℂ) * (z.re : ℂ)) *
            (coneExpKernel (I * (p.1.1 : ℂ), (p.1.2 : ℂ)) z |> starRingEnd ℂ) *
            coneExpKernel (I * (p.2.1 : ℂ), (p.2.2 : ℂ)) z =
          coneExpKernel ((ε : ℂ) + I * ((p.2.1 - p.1.1 : ℝ) : ℂ), ((p.2.2 - p.1.2 : ℝ) : ℂ)) z := by
        rw [coneExpKernel_conj]; unfold coneExpKernel; rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
      rw [coneExpKernel_conj] at hker
      linear_combination ((f.toFun p.1 : ℂ) * (g.toFun p.2 : ℂ)) * hker
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    have hinner (x : ℝ × ℝ) : (∫ y : ℝ × ℝ, F z (x, y)) =
        Complex.exp (-((ε : ℝ) : ℂ) * (z.re : ℂ)) *
          (((f.toFun x : ℝ) : ℂ) * starRingEnd ℂ (coneExpKernel (I * (x.1 : ℂ), (x.2 : ℂ)) z)) *
          minkFourier g z := by
      unfold minkFourier; rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [F]; rw [Complex.ofReal_mul]
      have hker : coneExpKernel ((ε : ℂ) + I * ((y.1 - x.1 : ℝ) : ℂ), ((y.2 - x.2 : ℝ) : ℂ)) z =
          Complex.exp (-((ε : ℝ) : ℂ) * (z.re : ℂ)) *
            starRingEnd ℂ (coneExpKernel (I * (x.1 : ℂ), (x.2 : ℂ)) z) *
            coneExpKernel (I * (y.1 : ℂ), (y.2 : ℂ)) z := by
        rw [coneExpKernel_conj]; unfold coneExpKernel; rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
      rw [hker]; ring
    simp_rw [hinner, integral_mul_const, integral_const_mul]
    have hconj_f : (∫ x : ℝ × ℝ, ((f.toFun x : ℝ) : ℂ) * starRingEnd ℂ (coneExpKernel (I * (x.1 : ℂ), (x.2 : ℂ)) z)) =
        starRingEnd ℂ (minkFourier f z) := by
      unfold minkFourier; rw [← integral_conj]
      exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [map_mul, Complex.conj_ofReal])
    rw [hconj_f]
  have hF_joint : Integrable (Function.uncurry F) (ν.prod (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ)))) := by
    have hcont_F : Continuous (Function.uncurry F) := by
      unfold Function.uncurry F coneExpKernel
      have hf_c := f.continuous; have hg_c := g.continuous; fun_prop
    have hf_l1 : Integrable (fun x : ℝ × ℝ => |f.toFun x|) (volume : Measure (ℝ × ℝ)) :=
      (f.continuous.abs).integrable_of_hasCompactSupport (f.hasCompactSupport.comp_left abs_zero)
    have hg_l1 : Integrable (fun y : ℝ × ℝ => |g.toFun y|) (volume : Measure (ℝ × ℝ)) :=
      (g.continuous.abs).integrable_of_hasCompactSupport (g.hasCompactSupport.comp_left abs_zero)
    have hp_l1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |f.toFun p.1 * g.toFun p.2|)
        (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) := by
      rw [Measure.volume_eq_prod]
      exact (hf_l1.mul_prod hg_l1).congr (ae_of_all _ fun p => by simp [abs_mul])
    have hdom := (dirHDWightmanMeasure2_integrable_exp_neg hm hlam hε).mul_prod hp_l1
    refine hdom.mono' hcont_F.aestronglyMeasurable (ae_of_all _ fun ⟨z, p⟩ => ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hker_norm : ‖coneExpKernel ((ε : ℂ) + I * ((p.2.1 - p.1.1 : ℝ) : ℂ), ((p.2.2 - p.1.2 : ℝ) : ℂ)) z‖ =
        Real.exp (-ε * z.re) := by
      unfold coneExpKernel; rw [Complex.norm_exp]; congr 1
      simp [Complex.add_re, Complex.mul_re]
    rw [hker_norm, mul_comm]
  simp_rw [← hF_z]
  rw [integral_integral_swap hF_joint]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only [F]; rw [integral_const_mul]; rfl

theorem dirHDWightman2_spacelike_kernel_eq (f g : TestFnR2)
    (hsep : ∀ x ∈ tsupport f.toFun, ∀ y ∈ tsupport g.toFun, (x.1 - y.1) ^ 2 < (x.2 - y.2) ^ 2) :
    dirHDWightman2 hm hlam f g =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), ((f.toFun p.1 * g.toFun p.2 : ℝ) : ℂ) *
        dirHDTwoPointKernelExt hm hlam (I * ((p.2.1 - p.1.1 : ℝ) : ℂ), ((p.2.2 - p.1.2 : ℝ) : ℂ)) := by
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := tsupport f.toFun ×ˢ tsupport g.toFun
  have hS_comp : IsCompact S := f.hasCompactSupport.prod g.hasCompactSupport
  let Φ : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ → (Fin 1 → ℂ × ℂ) := fun q _ =>
    (((q.2 : ℝ) : ℂ) + I * ((q.1.2.1 - q.1.1.1 : ℝ) : ℂ), ((q.1.2.2 - q.1.1.2 : ℝ) : ℂ))
  have hΦ_cont : Continuous Φ := continuous_pi fun _ => by unfold Φ; fun_prop
  have hU_open : IsOpen (Φ ⁻¹' ExtendedTube2D 1) := (isOpen_extendedTube2D 1).preimage hΦ_cont
  have hS0_sub : S ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ Φ ⁻¹' ExtendedTube2D 1 := by
    rintro ⟨⟨x, y⟩, ε⟩ ⟨⟨hx, hy⟩, hε0⟩
    rw [Set.mem_singleton_iff] at hε0; subst hε0
    change (fun _ : Fin 1 => ((0 : ℂ) + I * ((y.1 - x.1 : ℝ) : ℂ), ((y.2 - x.2 : ℝ) : ℂ))) ∈ ExtendedTube2D 1
    rw [show (fun _ : Fin 1 => ((0 : ℂ) + I * ((y.1 - x.1 : ℝ) : ℂ), ((y.2 - x.2 : ℝ) : ℂ))) =
        (fun _ : Fin 1 => (I * ((y.1 - x.1 : ℝ) : ℂ), ((y.2 - x.2 : ℝ) : ℂ))) by funext _; simp]
    have hsq : (y.1 - x.1) ^ 2 < (y.2 - x.2) ^ 2 := by
      have h := hsep x hx y hy; linarith [show (y.1 - x.1) ^ 2 = (x.1 - y.1) ^ 2 by ring,
        show (y.2 - x.2) ^ 2 = (x.2 - y.2) ^ 2 by ring]
    exact spacelike_mem_extendedTube2D_one hsq
  obtain ⟨U, V, hU_op, hV_op, hSU, h0V, hUV⟩ :=
    generalized_tube_lemma hS_comp isCompact_singleton hU_open hS0_sub
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_op 0 (h0V (Set.mem_singleton 0))
  let ε₀ : ℝ := r / 2
  have hε₀ : 0 < ε₀ := half_pos hr
  have hSε_sub : S ×ˢ Set.Icc 0 ε₀ ⊆ Φ ⁻¹' ExtendedTube2D 1 := fun ⟨p, ε⟩ ⟨hp, hε⟩ =>
    hUV ⟨hSU hp, hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε.1]
      have hle : ε ≤ ε₀ := hε.2; dsimp only [ε₀] at hle; linarith)⟩
  have hKext_cont : ContinuousOn (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
      dirHDTwoPointKernelExt hm hlam (Φ q 0)) (S ×ˢ Set.Icc 0 ε₀) := by
    have hd := (dirHDTwoPointKernelExt_differentiableOn hm hlam).continuousOn
    exact hd.comp ((continuous_apply 0).comp hΦ_cont).continuousOn fun q hq => hSε_sub hq
  obtain ⟨M, hM⟩ := (hS_comp.prod isCompact_Icc).exists_bound_of_continuousOn hKext_cont
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  let ε (n : ℕ) : ℝ := ε₀ / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε_le (n : ℕ) : ε n ≤ ε₀ := div_le_self hε₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := ε₀) |>.mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [ε, div_eq_mul_inv] using h
  -- LHS limit as `n → ∞`
  have hLHS : Tendsto (fun n : ℕ => ∫ z, Complex.exp (-((ε n : ℝ) : ℂ) * (z.re : ℂ)) *
        starRingEnd ℂ (minkFourier f z) * minkFourier g z ∂(dirHDWightmanMeasure2 hm hlam))
      atTop (𝓝 (dirHDWightman2 hm hlam f g)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun z => ‖starRingEnd ℂ (minkFourier f z) * minkFourier g z‖)
      (fun n => (((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_re))).mul
        (Complex.continuous_conj.comp (continuous_minkFourier f))).mul (continuous_minkFourier g)).aestronglyMeasurable)
      (dirHDWightman2_integrable hm hlam f g).norm
      (fun n => (dirHDWightmanMeasure2_ae_cone hm hlam).mono fun z hz => by
        rw [mul_assoc, norm_mul, Complex.norm_exp]
        have hre : (-((ε n : ℝ) : ℂ) * (z.re : ℂ)).re = -(ε n) * z.re := by simp
        rw [hre]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hε_pos n, (abs_nonneg _).trans hz])))
      (ae_of_all _ fun z => by
        have h1 : Tendsto (fun n : ℕ => Complex.exp (-((ε n : ℝ) : ℂ) * (z.re : ℂ))) atTop (𝓝 1) := by
          have harg : Tendsto (fun n : ℕ => -((ε n : ℝ) : ℂ) * (z.re : ℂ)) atTop (𝓝 0) := by
            simpa using ((Complex.continuous_ofReal.tendsto 0).comp hε_tend).neg.mul_const (z.re : ℂ)
          simpa using harg.cexp
        simpa using (h1.mul_const (starRingEnd ℂ (minkFourier f z))).mul_const (minkFourier g z))
  -- RHS limit as `n → ∞`
  have hbound_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |f.toFun p.1 * g.toFun p.2| * M')
      (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) := by
    have hf_l1 : Integrable (fun x : ℝ × ℝ => |f.toFun x|) (volume : Measure (ℝ × ℝ)) :=
      (f.continuous.abs).integrable_of_hasCompactSupport (f.hasCompactSupport.comp_left abs_zero)
    have hg_l1 : Integrable (fun y : ℝ × ℝ => |g.toFun y|) (volume : Measure (ℝ × ℝ)) :=
      (g.continuous.abs).integrable_of_hasCompactSupport (g.hasCompactSupport.comp_left abs_zero)
    rw [Measure.volume_eq_prod]
    exact ((hf_l1.mul_prod hg_l1).congr (ae_of_all _ fun p => by simp [abs_mul])).mul_const M'
  have hRHS_eq (n : ℕ) : (∫ p : (ℝ × ℝ) × (ℝ × ℝ), ((f.toFun p.1 * g.toFun p.2 : ℝ) : ℂ) *
        dirHDTwoPointKernel hm hlam ((ε n : ℂ) + I * ((p.2.1 - p.1.1 : ℝ) : ℂ), ((p.2.2 - p.1.2 : ℝ) : ℂ))) =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), ((f.toFun p.1 * g.toFun p.2 : ℝ) : ℂ) *
        dirHDTwoPointKernelExt hm hlam (Φ (p, ε n) 0) :=
    integral_congr_ae (ae_of_all _ fun p => by
      have htube : Φ (p, ε n) 0 ∈ euclidTube2D := by
        change |((p.2.2 - p.1.2 : ℝ) : ℂ).im| < (((ε n : ℝ) : ℂ) + I * ((p.2.1 - p.1.1 : ℝ) : ℂ)).re
        simpa using hε_pos n
      dsimp only; rw [dirHDTwoPointKernelExt_eq_on_tube hm hlam htube])
  have hRHS : Tendsto (fun n : ℕ => ∫ p : (ℝ × ℝ) × (ℝ × ℝ), ((f.toFun p.1 * g.toFun p.2 : ℝ) : ℂ) *
        dirHDTwoPointKernelExt hm hlam (Φ (p, ε n) 0))
      atTop (𝓝 (∫ p : (ℝ × ℝ) × (ℝ × ℝ), ((f.toFun p.1 * g.toFun p.2 : ℝ) : ℂ) *
        dirHDTwoPointKernelExt hm hlam (I * ((p.2.1 - p.1.1 : ℝ) : ℂ), ((p.2.2 - p.1.2 : ℝ) : ℂ)))) := by
    refine tendsto_integral_of_dominated_convergence (bound := fun p => |f.toFun p.1 * g.toFun p.2| * M')
      (fun n => by
        have hcont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((f.toFun p.1 * g.toFun p.2 : ℝ) : ℂ) *
            dirHDTwoPointKernel hm hlam ((ε n : ℂ) + I * ((p.2.1 - p.1.1 : ℝ) : ℂ), ((p.2.2 - p.1.2 : ℝ) : ℂ))) := by
          have hd := (dirHDTwoPointKernel_differentiableOn hm hlam).continuousOn
          have hcomp := hd.comp_continuous (by fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
            ((ε n : ℂ) + I * ((p.2.1 - p.1.1 : ℝ) : ℂ), ((p.2.2 - p.1.2 : ℝ) : ℂ)))
            (fun p => by
              change |((p.2.2 - p.1.2 : ℝ) : ℂ).im| < ((ε n : ℂ) + I * ((p.2.1 - p.1.1 : ℝ) : ℂ)).re
              simpa using hε_pos n)
          exact (Complex.continuous_ofReal.comp ((f.continuous.comp continuous_fst).mul
            (g.continuous.comp continuous_snd))).mul hcomp
        exact hcont.aestronglyMeasurable.congr (ae_of_all _ fun p => by
          have htube : Φ (p, ε n) 0 ∈ euclidTube2D := by
            change |((p.2.2 - p.1.2 : ℝ) : ℂ).im| < (((ε n : ℝ) : ℂ) + I * ((p.2.1 - p.1.1 : ℝ) : ℂ)).re
            simpa using hε_pos n
          dsimp only; rw [dirHDTwoPointKernelExt_eq_on_tube hm hlam htube]))
      hbound_int
      (fun n => ae_of_all _ fun p => by
        by_cases hp : p ∈ S
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((hM (p, ε n) ⟨hp, (hε_pos n).le, hε_le n⟩).trans (le_max_left _ _))
            (abs_nonneg _)
        · have h0 : f.toFun p.1 * g.toFun p.2 = 0 := by
            by_cases hf : p.1 ∈ tsupport f.toFun
            · have hg : p.2 ∉ tsupport g.toFun := fun hg => hp ⟨hf, hg⟩
              rw [image_eq_zero_of_notMem_tsupport hg, mul_zero]
            · rw [image_eq_zero_of_notMem_tsupport hf, zero_mul]
          simp [h0])
      (ae_of_all _ fun p => by
        by_cases hp : p ∈ S
        · have h0_eq : Φ (p, 0) 0 = (I * ((p.2.1 - p.1.1 : ℝ) : ℂ), ((p.2.2 - p.1.2 : ℝ) : ℂ)) := by
            simp [Φ]
          have hpt : Tendsto (fun n : ℕ => dirHDTwoPointKernelExt hm hlam (Φ (p, ε n) 0))
              atTop (𝓝 (dirHDTwoPointKernelExt hm hlam (Φ (p, 0) 0))) := by
            refine (hKext_cont.continuousWithinAt ⟨hp, le_rfl, hε₀.le⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (tendsto_const_nhds.prodMk_nhds hε_tend)
                (Eventually.of_forall fun n => ⟨hp, (hε_pos n).le, hε_le n⟩))
          rw [h0_eq] at hpt
          exact tendsto_const_nhds.mul hpt
        · have h0 : f.toFun p.1 * g.toFun p.2 = 0 := by
            by_cases hf : p.1 ∈ tsupport f.toFun
            · have hg : p.2 ∉ tsupport g.toFun := fun hg => hp ⟨hf, hg⟩
              rw [image_eq_zero_of_notMem_tsupport hg, mul_zero]
            · rw [image_eq_zero_of_notMem_tsupport hf, zero_mul]
          simp [h0])
  exact tendsto_nhds_unique (hLHS.congr fun n => (dirHDWightman2_eps_eq_kernel hm hlam (hε_pos n) f g).trans (hRHS_eq n))
    hRHS

/-- **Unconditional Exact 1+1D Spacelike Locality of `dirHDWightman2`** for ALL `f, g : TestFnR2`
(`m > 0, lam ≥ 0`, with NO radial restriction):
`dirHDWightman2 hm hlam f g = dirHDWightman2 hm hlam g f` whenever `tsupport f.toFun` and
`tsupport g.toFun` are spacelike separated. -/
theorem dirHDWightman2_spacelike_locality (f g : TestFnR2)
    (hsep : ∀ x ∈ tsupport f.toFun, ∀ y ∈ tsupport g.toFun, (x.1 - y.1) ^ 2 < (x.2 - y.2) ^ 2) :
    dirHDWightman2 hm hlam f g = dirHDWightman2 hm hlam g f := by
  have hsep_sym : ∀ y ∈ tsupport g.toFun, ∀ x ∈ tsupport f.toFun, (y.1 - x.1) ^ 2 < (y.2 - x.2) ^ 2 := by
    intro y hy x hx
    have h := hsep x hx y hy
    linarith [show (y.1 - x.1) ^ 2 = (x.1 - y.1) ^ 2 by ring,
      show (y.2 - x.2) ^ 2 = (x.2 - y.2) ^ 2 by ring]
  rw [dirHDWightman2_spacelike_kernel_eq hm hlam f g hsep,
    dirHDWightman2_spacelike_kernel_eq hm hlam g f hsep_sym]
  rw [Measure.volume_eq_prod]
  have hswap := Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure (ℝ × ℝ)))
  rw [← hswap.integral_comp' (f := MeasurableEquiv.prodComm)]
  refine integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ => ?_)
  change ((f.toFun y * g.toFun x : ℝ) : ℂ) *
      dirHDTwoPointKernelExt hm hlam (I * ((x.1 - y.1 : ℝ) : ℂ), ((x.2 - y.2 : ℝ) : ℂ)) =
    ((g.toFun x * f.toFun y : ℝ) : ℂ) *
      dirHDTwoPointKernelExt hm hlam (I * ((y.1 - x.1 : ℝ) : ℂ), ((y.2 - x.2 : ℝ) : ℂ))
  by_cases hp : y ∈ tsupport f.toFun ∧ x ∈ tsupport g.toFun
  · have hmem : (fun _ : Fin 1 => (I * ((y.1 - x.1 : ℝ) : ℂ), ((y.2 - x.2 : ℝ) : ℂ))) ∈ ExtendedTube2D 1 :=
      spacelike_mem_extendedTube2D_one (hsep y hp.1 x hp.2)
    have hneg : (I * ((x.1 - y.1 : ℝ) : ℂ), ((x.2 - y.2 : ℝ) : ℂ)) =
        -(I * ((y.1 - x.1 : ℝ) : ℂ), ((y.2 - x.2 : ℝ) : ℂ)) := by
      apply Prod.ext <;> (simp only [Prod.fst_neg, Prod.snd_neg]; push_cast; ring)
    rw [hneg, dirHDTwoPointKernelExt_pt_invariant hm hlam hmem, mul_comm (f.toFun y)]
  · rw [not_and_or] at hp
    rcases hp with hf | hg
    · simp [image_eq_zero_of_notMem_tsupport hf]
    · simp [image_eq_zero_of_notMem_tsupport hg]

/-! ### 5. Exact Euclidean Schwinger Match -/

/-- **Unconditional Exact Euclidean Schwinger Match:**
connects the interacting 2-point Wightman spectral measure `dirHDWightmanMeasure2 hm hlam` directly
to `phi4R2HDSchwinger 2` for EVERY pair `f, g : PosTestFnR2` (with NO radial restriction). -/
theorem dirHDWightman2_euclid_match (f g : PosTestFnR2) {σ : ℝ} (hσ : 0 ≤ σ) (a : ℝ) :
    ((phi4R2HDSchwinger m hm lam hlam 2
        ![f.fn.reflect1, ((g.translateSpace a).translateTime σ hσ).fn] : ℝ) : ℂ) =
      ∫ z, coneExpKernel ((σ : ℂ), (a : ℂ)) z * starRingEnd ℂ (euclidLF f.fn z) * euclidLF g.fn z
        ∂(dirHDWightmanMeasure2 hm hlam) := by
  rw [← dirHDTwoPointTube_euclid_eq hm hlam f g hσ a,
    dirHDTwoPointTube_eq_wightmanMeasure2 hm hlam f g (by simpa [closedEuclidTube2D] using hσ)]

end GeneralTwoPointWightman

end

end SymmetryPhysics.QFT2D.Phi42D
