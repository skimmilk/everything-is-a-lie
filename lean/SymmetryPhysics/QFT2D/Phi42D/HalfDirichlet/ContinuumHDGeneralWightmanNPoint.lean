/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanNPointPoly

/-!
# `(m + 1)`-Point Tempered Wightman Reconstruction and Poincaré Covariance

Constructs the smeared `(m + 1)`-point Minkowski Wightman distribution `dirHDTemperedWightman D`
on arbitrary tuples `f : Fin (m + 1) → TestFnR2` from any finite-order polynomially tempered
`m`-variable forward-cone distribution `D : DirHDTemperedNPointData m`, and proves:

- multilinearity in every test-function slot (`dirHDTemperedWightman_update_add`,
  `dirHDTemperedWightman_update_smul`),
- exact translation invariance (`dirHDTemperedWightman_translate`),
- spectral support `H ≥ |P|` in every difference variable (`dirHDTemperedWightman_spectral_support`),
- exact forward-tube regularized Fubini identity (`dirHDTemperedWightman_reg_eq_tube`) and
  `ε → 0⁺` boundary-value convergence (`dirHDTemperedWightman_boundary_value`),
- exact 1+1D Poincaré (`SO⁺(1, 1) ⋉ ℝ^{1,1}`) covariance on arbitrary `TestFnR2` tuples from
  `SO(2)` invariance of `dirHDTemperedTube D` (`dirHDTemperedWightman_poincare_invariant`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section TemperedNPointWightman

/-! ### 1. Definition, Multilinearity, Translation Invariance, and `H ≥ |P|` Spectral Support -/

/-- Smeared `(m + 1)`-point Minkowski Wightman distribution on arbitrary `f : Fin (m + 1) → TestFnR2`
associated to finite-order tempered `m`-variable forward-cone distribution data `D`. -/
def dirHDTemperedWightman {m : ℕ} (D : DirHDTemperedNPointData m) (f : Fin (m + 1) → TestFnR2) : ℂ :=
  ∫ p : Fin m → ℂ, D.ρ p * nPointWeightedMinkFourier D.derivOrder f p ∂D.ν

lemma dirHDTemperedWightman_zero_order {m : ℕ} (D : DirHDTemperedNPointData m)
    (hd : D.derivOrder = 0) (f : Fin (m + 1) → TestFnR2) :
    dirHDTemperedWightman D f = ∫ p : Fin m → ℂ, D.ρ p * nPointMinkFourier f p ∂D.ν := by
  unfold dirHDTemperedWightman
  rw [hd]
  simp_rw [nPointWeightedMinkFourier_zero_order]

private lemma nPointMinkFourier_update_add {m : ℕ} (f : Fin (m + 1) → TestFnR2) (i : Fin (m + 1))
    (g₁ g₂ : TestFnR2) (p : Fin m → ℂ) :
    nPointMinkFourier (Function.update f i (g₁ + g₂)) p =
      nPointMinkFourier (Function.update f i g₁) p + nPointMinkFourier (Function.update f i g₂) p := by
  dsimp only [nPointMinkFourier]
  have hsplit (h : TestFnR2) :
      (∏ j : Fin (m + 1), minkFourier (Function.update f i h j) (vertexMom p j)) =
      minkFourier h (vertexMom p i) *
        ∏ j ∈ Finset.univ.erase i, minkFourier (f j) (vertexMom p j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hsplit (g₁ + g₂), hsplit g₁, hsplit g₂, minkFourier_add]; ring

private lemma nPointMinkFourier_update_smul {m : ℕ} (f : Fin (m + 1) → TestFnR2) (i : Fin (m + 1))
    (c : ℝ) (g : TestFnR2) (p : Fin m → ℂ) :
    nPointMinkFourier (Function.update f i (c • g)) p =
      (c : ℂ) * nPointMinkFourier (Function.update f i g) p := by
  dsimp only [nPointMinkFourier]
  have hsplit (h : TestFnR2) :
      (∏ j : Fin (m + 1), minkFourier (Function.update f i h j) (vertexMom p j)) =
      minkFourier h (vertexMom p i) *
        ∏ j ∈ Finset.univ.erase i, minkFourier (f j) (vertexMom p j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hsplit (c • g), hsplit g, minkFourier_smul]; ring

theorem dirHDTemperedWightman_update_add {m : ℕ} (D : DirHDTemperedNPointData m)
    (f : Fin (m + 1) → TestFnR2) (i : Fin (m + 1)) (g₁ g₂ : TestFnR2) :
    dirHDTemperedWightman D (Function.update f i (g₁ + g₂)) =
      dirHDTemperedWightman D (Function.update f i g₁) +
      dirHDTemperedWightman D (Function.update f i g₂) := by
  unfold dirHDTemperedWightman nPointWeightedMinkFourier
  rw [← integral_add (D.integrable_nPointShiftedWeightedMinkFourier _ _ _)
    (D.integrable_nPointShiftedWeightedMinkFourier _ _ _)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  simp only [nPointShiftedWeightedMinkFourier_eq_sum]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun α _ => ?_
  have hupd (h : TestFnR2) :
      (fun j : Fin (m + 1) => (Function.update f i h j).mulMonomial (tubeExpA α j) (tubeExpB α j)) =
      Function.update (fun j => (f j).mulMonomial (tubeExpA α j) (tubeExpB α j)) i
        (h.mulMonomial (tubeExpA α i) (tubeExpB α i)) := by
    funext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hupd (g₁ + g₂), hupd g₁, hupd g₂, TestFnR2.mulMonomial_add, nPointMinkFourier_update_add]; ring

theorem dirHDTemperedWightman_update_smul {m : ℕ} (D : DirHDTemperedNPointData m)
    (f : Fin (m + 1) → TestFnR2) (i : Fin (m + 1)) (c : ℝ) (g : TestFnR2) :
    dirHDTemperedWightman D (Function.update f i (c • g)) =
      (c : ℂ) * dirHDTemperedWightman D (Function.update f i g) := by
  unfold dirHDTemperedWightman; rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  simp only [nPointWeightedMinkFourier, nPointShiftedWeightedMinkFourier_eq_sum]
  rw [← mul_assoc, mul_comm (c : ℂ) (D.ρ p), mul_assoc]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hupd (h : TestFnR2) :
      (fun j : Fin (m + 1) => (Function.update f i h j).mulMonomial (tubeExpA α j) (tubeExpB α j)) =
      Function.update (fun j => (f j).mulMonomial (tubeExpA α j) (tubeExpB α j)) i
        (h.mulMonomial (tubeExpA α i) (tubeExpB α i)) := by
    funext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hupd (c • g), hupd g, TestFnR2.mulMonomial_smul, nPointMinkFourier_update_smul]; ring

/-- **Exact `(m + 1)`-Point Translation Invariance** for arbitrary `TestFnR2` tuples. -/
theorem dirHDTemperedWightman_translate {m : ℕ} (D : DirHDTemperedNPointData m)
    (a : ℝ × ℝ) (f : Fin (m + 1) → TestFnR2) :
    dirHDTemperedWightman D (fun i => (f i).translate a) = dirHDTemperedWightman D f := by
  unfold dirHDTemperedWightman
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only; congr 1
  unfold nPointWeightedMinkFourier nPointShiftedWeightedMinkFourier
  let e : (Fin (m + 1) → ℝ × ℝ) ≃ᵐ (Fin (m + 1) → ℝ × ℝ) :=
    MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.addRight a
  have hmp : MeasurePreserving e volume volume := by
    refine ⟨e.measurable, ?_⟩
    change Measure.map (fun x i => x i + a) (Measure.pi fun _ => volume) = Measure.pi fun _ => volume
    rw [Measure.pi_map_pi fun _ => (measurable_add_const a).aemeasurable]
    congr 1; funext _; exact (measurePreserving_add_right volume a).map_eq
  rw [← hmp.integral_comp' (f := e)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hex (i : Fin (m + 1)) : e x i = x i + a := rfl
  have hdiff1 (k : Fin m) : (e x k.succ).1 - (e x k.castSucc).1 = (x k.succ).1 - (x k.castSucc).1 := by
    simp [hex]
  have hdiff2 (k : Fin m) : (e x k.succ).2 - (e x k.castSucc).2 = (x k.succ).2 - (x k.castSucc).2 := by
    simp [hex]
  have hf_eq (i : Fin (m + 1)) : ((f i).translate a).toFun (e x i) = (f i).toFun (x i) := by
    rw [hex, TestFnR2.translate_toFun]; congr 1; apply Prod.ext <;> simp
  simp_rw [hdiff1, hdiff2, hf_eq]

/-- **Exact `(m + 1)`-Point Spectral Condition `H ≥ |P|` in Every Difference Variable:**
if `nPointWeightedMinkFourier D.derivOrder f` vanishes on `Γ_+^m`, then
`dirHDTemperedWightman D f = 0`. -/
theorem dirHDTemperedWightman_spectral_support {m : ℕ} (D : DirHDTemperedNPointData m)
    (f : Fin (m + 1) → TestFnR2)
    (hf : ∀ p : Fin m → ℂ, (∀ k : Fin m, |(p k).im| ≤ (p k).re) →
      nPointWeightedMinkFourier D.derivOrder f p = 0) :
    dirHDTemperedWightman D f = 0 := by
  unfold dirHDTemperedWightman
  have hae : (fun p : Fin m → ℂ => D.ρ p * nPointWeightedMinkFourier D.derivOrder f p) =ᵐ[D.ν]
      fun _ => (0 : ℂ) :=
    D.coneSupp.mono fun p hp => by simp [hf p hp]
  rw [integral_congr_ae hae, integral_zero]

/-! ### 2. Regularized Fubini Identity and `ε → 0⁺` Boundary Values -/

/-- **General Forward-Tube Regularized Fubini Identity:**
for every `w₀ ∈ ForwardTube2D m` and arbitrary `f : Fin (m + 1) → TestFnR2`,
`∫ p, D.ρ p * (∏ k, coneExpKernel (w₀ k) (p k)) * nPointShiftedWeightedMinkFourier D.derivOrder w₀ f p ∂D.ν`
equals the smeared position-space integral against `dirHDTemperedTube D`. -/
theorem dirHDTemperedWightman_reg_eq_tube {m : ℕ} (D : DirHDTemperedNPointData m)
    {w₀ : Fin m → ℂ × ℂ} (hw₀ : w₀ ∈ ForwardTube2D m) (f : Fin (m + 1) → TestFnR2) :
    (∫ p : Fin m → ℂ, D.ρ p * (∏ k : Fin m, coneExpKernel (w₀ k) (p k)) *
        nPointShiftedWeightedMinkFourier D.derivOrder w₀ f p ∂D.ν) =
      ∫ x : Fin (m + 1) → ℝ × ℝ, (∏ i : Fin (m + 1), ((f i).toFun (x i) : ℂ)) *
        dirHDTemperedTube D (fun k => (w₀ k) +
          (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ), (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) := by
  have : SigmaFinite D.ν := D.sigmaFinite
  let P : (Fin (m + 1) → ℝ × ℝ) → ℂ := fun x =>
    tubeDerivPoly D.derivOrder (fun k => (w₀ k) +
      (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ), (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)))
  have hP_cont : Continuous P :=
    (differentiable_tubeDerivPoly D.derivOrder).continuous.comp (continuous_pi fun k => by fun_prop)
  let F : (Fin m → ℂ) → (Fin (m + 1) → ℝ × ℝ) → ℂ := fun p x =>
    D.ρ p * P x * (∏ i : Fin (m + 1), ((f i).toFun (x i) : ℂ)) *
      ∏ k : Fin m, coneExpKernel ((w₀ k) +
        (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ), (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) (p k)
  have hF_p (p : Fin m → ℂ) : (∫ x : Fin (m + 1) → ℝ × ℝ, F p x) =
      D.ρ p * (∏ k : Fin m, coneExpKernel (w₀ k) (p k)) *
        nPointShiftedWeightedMinkFourier D.derivOrder w₀ f p := by
    unfold nPointShiftedWeightedMinkFourier
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [F, P]
    have hsplit : (∏ k : Fin m, coneExpKernel ((w₀ k) +
          (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ), (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) (p k)) =
        (∏ k : Fin m, coneExpKernel (w₀ k) (p k)) *
        (∏ k : Fin m, coneExpKernel
          (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ), (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)) (p k)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => coneExpKernel_add _ _ (p k)
    rw [hsplit]; ring
  have hF_joint : Integrable (Function.uncurry F) (D.ν.prod (volume : Measure (Fin (m + 1) → ℝ × ℝ))) := by
    let S : Set (Fin (m + 1) → ℝ × ℝ) := Set.univ.pi fun i => tsupport (f i).toFun
    have hS_comp : IsCompact S := isCompact_univ_pi fun i => (f i).hasCompactSupport
    obtain ⟨MP, hMP⟩ := hS_comp.exists_bound_of_continuousOn hP_cont.continuousOn
    let M : ℝ := max MP 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    let δ : Fin m → ℝ := fun k => (w₀ k).1.re - |(w₀ k).2.im|
    have hδ : ∀ k, 0 < δ k := fun k => sub_pos.mpr (hw₀ k)
    have hf_l1 (i : Fin (m + 1)) : Integrable (fun y : ℝ × ℝ => |(f i).toFun y|) (volume : Measure (ℝ × ℝ)) :=
      ((f i).continuous.abs).integrable_of_hasCompactSupport ((f i).hasCompactSupport.comp_left abs_zero)
    have hx_l1 : Integrable (fun x : Fin (m + 1) → ℝ × ℝ => ∏ i : Fin (m + 1), |(f i).toFun (x i)|)
        (volume : Measure (Fin (m + 1) → ℝ × ℝ)) :=
      Integrable.fintype_prod hf_l1
    have hdom := (((D.integrable_exp_neg hδ).const_mul (D.ρ_bound * M)).mul_prod hx_l1)
    have hcont_ker : Continuous (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℝ × ℝ) =>
        P q.2 * (∏ i : Fin (m + 1), ((f i).toFun (q.2 i) : ℂ)) *
          ∏ k : Fin m, coneExpKernel ((w₀ k) +
            (I * (((q.2 k.succ).1 - (q.2 k.castSucc).1 : ℝ) : ℂ),
              (((q.2 k.succ).2 - (q.2 k.castSucc).2 : ℝ) : ℂ))) (q.1 k)) := by
      refine ((hP_cont.comp continuous_snd).mul
        (continuous_finsetProd Finset.univ fun i _ =>
          Complex.continuous_ofReal.comp ((f i).continuous.comp ((continuous_apply i).comp continuous_snd)))).mul
        (continuous_finsetProd Finset.univ fun k _ => by unfold coneExpKernel; fun_prop)
    have hm_F : AEStronglyMeasurable (Function.uncurry F) (D.ν.prod volume) := by
      have h1 : AEStronglyMeasurable (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℝ × ℝ) => D.ρ q.1) (D.ν.prod volume) :=
        D.ρ_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      exact (h1.mul hcont_ker.aestronglyMeasurable).congr (ae_of_all _ fun ⟨p, x⟩ => by
        dsimp only [Pi.mul_apply, Function.uncurry, F]; ring)
    refine hdom.mono' hm_F ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (D.coneSupp.and D.ρ_le)] with ⟨p, x⟩ ⟨hcone, hρ⟩
    dsimp only [Function.uncurry, F]
    by_cases hxS : x ∈ S
    · rw [norm_mul, norm_mul, norm_mul, norm_prod, norm_prod]
      have hf_norm : (∏ i : Fin (m + 1), ‖((f i).toFun (x i) : ℂ)‖) = ∏ i : Fin (m + 1), |(f i).toFun (x i)| :=
        Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]
      have hker_le : (∏ k : Fin m, ‖coneExpKernel ((w₀ k) +
            (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
              (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) (p k)‖) ≤
          ∏ k : Fin m, Real.exp (-(δ k) * (p k).re) := by
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => ?_
        rw [coneExpKernel_add, norm_mul]
        have hunit : ‖coneExpKernel (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
            (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)) (p k)‖ = 1 := by
          unfold coneExpKernel; rw [Complex.norm_exp]; simp
        rw [hunit, mul_one]; unfold coneExpKernel; rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre : (-(w₀ k).1 * ((p k).re : ℂ) + I * (w₀ k).2 * ((p k).im : ℂ)).re =
            -(w₀ k).1.re * (p k).re - (w₀ k).2.im * (p k).im := by simp [Complex.add_re, Complex.mul_re]; ring
        rw [hre]
        have h1 : -((w₀ k).2.im * (p k).im) ≤ |(w₀ k).2.im| * |(p k).im| := by rw [← abs_mul]; exact neg_le_abs _
        have h2 : |(w₀ k).2.im| * |(p k).im| ≤ |(w₀ k).2.im| * (p k).re := mul_le_mul_of_nonneg_left (hcone k) (abs_nonneg _)
        dsimp only [δ]; nlinarith
      have hPx : ‖P x‖ ≤ M := (hMP x hxS).trans (le_max_left _ _)
      rw [hf_norm]
      have h1 : ‖D.ρ p‖ * ‖P x‖ ≤ D.ρ_bound * M :=
        mul_le_mul hρ hPx (norm_nonneg _) D.ρ_bound_nonneg
      calc ‖D.ρ p‖ * ‖P x‖ * (∏ i : Fin (m + 1), |(f i).toFun (x i)|) *
            (∏ k : Fin m, ‖coneExpKernel ((w₀ k) +
              (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
                (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) (p k)‖)
          = (‖D.ρ p‖ * ‖P x‖ * ∏ k : Fin m, ‖coneExpKernel ((w₀ k) +
              (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
                (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) (p k)‖) *
            (∏ i : Fin (m + 1), |(f i).toFun (x i)|) := by ring
        _ ≤ (D.ρ_bound * M * ∏ k : Fin m, Real.exp (-(δ k) * (p k).re)) *
            (∏ i : Fin (m + 1), |(f i).toFun (x i)|) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h1 hker_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (mul_nonneg D.ρ_bound_nonneg hM_nn))
              (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    · have h0 : (∏ i : Fin (m + 1), ((f i).toFun (x i) : ℂ)) = 0 := by
        have : ∃ i, x i ∉ tsupport (f i).toFun := by
          by_contra hall; push Not at hall; exact hxS fun i _ => hall i
        rcases this with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi])
      simp only [h0, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg D.ρ_bound_nonneg hM_nn)
        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
        (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  simp_rw [← hF_p]
  rw [integral_integral_swap hF_joint]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [F, P, dirHDTemperedTube]; rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_); dsimp only; ring

/-- **Exact `ε → 0⁺` Boundary-Value Convergence** of `dirHDTemperedTube D` from `ForwardTube2D m`
to the smeared Minkowski Wightman distribution `dirHDTemperedWightman D f`. -/
theorem dirHDTemperedWightman_boundary_value {m : ℕ} (D : DirHDTemperedNPointData m)
    (f : Fin (m + 1) → TestFnR2) :
    Tendsto (fun n : ℕ => ∫ x : Fin (m + 1) → ℝ × ℝ, (∏ i : Fin (m + 1), ((f i).toFun (x i) : ℂ)) *
        dirHDTemperedTube D (fun k => ((((1 / ((n : ℝ) + 1) : ℝ) : ℂ) +
          I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ)), (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))))
      atTop (𝓝 (dirHDTemperedWightman D f)) := by
  let w₀ (n : ℕ) : Fin m → ℂ × ℂ := fun _ => ((((1 / ((n : ℝ) + 1) : ℝ) : ℂ), 0))
  have hw₀_mem (n : ℕ) : w₀ n ∈ ForwardTube2D m := fun _ => by
    change |(0 : ℂ).im| < ((1 / ((n : ℝ) + 1) : ℝ) : ℂ).re
    simp only [Complex.zero_im, abs_zero, Complex.ofReal_re]; positivity
  have hw₀_zero : Tendsto w₀ atTop (𝓝 (fun _ => (0, 0))) :=
    tendsto_pi_nhds.mpr fun _ =>
      (((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds
        tendsto_const_nhds).congr fun _ => rfl
  have hrew (n : ℕ) :
      (∫ p : Fin m → ℂ, D.ρ p * (∏ k : Fin m, coneExpKernel (w₀ n k) (p k)) *
          nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) f p ∂D.ν) =
      ∫ x : Fin (m + 1) → ℝ × ℝ, (∏ i : Fin (m + 1), ((f i).toFun (x i) : ℂ)) *
        dirHDTemperedTube D (fun k => ((((1 / ((n : ℝ) + 1) : ℝ) : ℂ) +
          I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ)), (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) := by
    refine (dirHDTemperedWightman_reg_eq_tube D (hw₀_mem n) f).trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    dsimp only; congr 1; congr 1; funext k; apply Prod.ext <;> simp [w₀]
  exact (D.tendsto_reg_wightman hw₀_mem hw₀_zero f).congr hrew

/-! ### 3. Exact `(m + 1)`-Point `SO⁺(1, 1) ⋉ ℝ^{1,1}` Poincaré Covariance -/

/-- **Exact `(m + 1)`-Point 1+1D Poincaré Covariance** on arbitrary `f : Fin (m + 1) → TestFnR2`:
if `dirHDTemperedTube D` is `SO(2)`-invariant on `ForwardTube2D m`, then `dirHDTemperedWightman D`
is strictly invariant under ALL `SO⁺(1, 1) ⋉ ℝ^{1,1}` transformations. -/
theorem dirHDTemperedWightman_poincare_invariant {m : ℕ} (D : DirHDTemperedNPointData m)
    (hso2 : ∀ (θ : ℝ) (ζ : Fin m → ℂ × ℂ), ζ ∈ ForwardTube2D m →
      rot2DCVec m (θ : ℂ) ζ ∈ ForwardTube2D m → dirHDTemperedTube D (rot2DCVec m (θ : ℂ) ζ) = dirHDTemperedTube D ζ)
    (β : ℝ) (a : ℝ × ℝ) (f : Fin (m + 1) → TestFnR2) :
    dirHDTemperedWightman D (fun i => (f i).poincareAct β a) = dirHDTemperedWightman D f := by
  have htr : dirHDTemperedWightman D (fun i => (f i).poincareAct β a) =
      dirHDTemperedWightman D (fun i => (f i).minkBoost β) :=
    dirHDTemperedWightman_translate D a (fun i => (f i).minkBoost β)
  rw [htr]
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  let w₀ (n : ℕ) : Fin m → ℂ × ℂ := lorentzBoost2DVec m β (fun _ => (((ε n : ℝ) : ℂ), 0))
  have hw₀_mem (n : ℕ) : w₀ n ∈ ForwardTube2D m := fun _ =>
    lorentzBoost2D_mem_euclidTube2D β (by change |(0 : ℂ).im| < ((ε n : ℝ) : ℂ).re; simpa using hε_pos n)
  have hw₀_zero : Tendsto w₀ atTop (𝓝 (fun _ => (0, 0))) := by
    refine tendsto_pi_nhds.mpr fun _ => ?_
    have hcont : Continuous (lorentzBoost2D β) := by unfold lorentzBoost2D rot2DC; fun_prop
    have h0 : lorentzBoost2D β (0, 0) = (0, 0) := by unfold lorentzBoost2D rot2DC; simp
    have harg : Tendsto (fun n : ℕ => (((ε n : ℝ) : ℂ), (0 : ℂ))) atTop (𝓝 (0, 0)) :=
      (((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds
        tendsto_const_nhds).congr fun _ => rfl
    change Tendsto (fun n : ℕ => lorentzBoost2D β (((ε n : ℝ) : ℂ), (0 : ℂ))) atTop (𝓝 (0, 0))
    simpa [Function.comp_def, h0] using (hcont.tendsto (0, 0)).comp harg
  have hLHS := D.tendsto_reg_wightman hw₀_mem hw₀_zero (fun i => (f i).minkBoost β)
  have hstep (n : ℕ) :
      (∫ p : Fin m → ℂ, D.ρ p * (∏ k : Fin m, coneExpKernel (w₀ n k) (p k)) *
        nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) (fun i => (f i).minkBoost β) p ∂D.ν) =
      ∫ x : Fin (m + 1) → ℝ × ℝ, (∏ i : Fin (m + 1), ((f i).toFun (x i) : ℂ)) *
        dirHDTemperedTube D (fun k => ((((ε n : ℝ) : ℂ) +
          I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ)), (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) := by
    rw [dirHDTemperedWightman_reg_eq_tube D (hw₀_mem n) (fun i => (f i).minkBoost β)]
    let e : (Fin (m + 1) → ℝ × ℝ) ≃ᵐ (Fin (m + 1) → ℝ × ℝ) :=
      MeasurableEquiv.piCongrRight fun _ => minkBoost2DMeasurableEquiv β
    have hmp : MeasurePreserving e volume volume := by
      refine ⟨e.measurable, ?_⟩
      have : SigmaFinite (Measure.map (minkBoost2D β) (volume : Measure (ℝ × ℝ))) := by
        rw [(measurePreserving_minkBoost2D β).map_eq]; infer_instance
      change Measure.map (fun x i => minkBoost2D β (x i)) (Measure.pi fun _ => volume) = Measure.pi fun _ => volume
      rw [Measure.pi_map_pi fun _ => (measurePreserving_minkBoost2D β).measurable.aemeasurable]
      congr 1; funext _; exact (measurePreserving_minkBoost2D β).map_eq
    rw [← hmp.integral_comp' (f := e)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hprod_f : (∏ i : Fin (m + 1), (((f i).minkBoost β).toFun (e x i) : ℂ)) =
        ∏ i : Fin (m + 1), ((f i).toFun (x i) : ℂ) :=
      Finset.prod_congr rfl fun i _ => by
        change (((f i).minkBoost β).toFun (minkBoost2D β (x i)) : ℂ) = _
        rw [TestFnR2.minkBoost_toFun, minkBoost2D_neg_minkBoost2D]
    rw [hprod_f]; congr 1
    let ζ : Fin m → ℂ × ℂ := fun k =>
      ((((ε n : ℝ) : ℂ) + I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ)),
        (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))
    have hζ_mem : ζ ∈ ForwardTube2D m := fun k => by
      change |(((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ).im| <
        (((ε n : ℝ) : ℂ) + I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ)).re
      simpa using hε_pos n
    have harg_eq : (fun k : Fin m => (w₀ n k) +
          (I * (((e x k.succ).1 - (e x k.castSucc).1 : ℝ) : ℂ),
            (((e x k.succ).2 - (e x k.castSucc).2 : ℝ) : ℂ))) =
        lorentzBoost2DVec m β ζ := by
      funext k
      have hlin : (I * (((e x k.succ).1 - (e x k.castSucc).1 : ℝ) : ℂ),
            (((e x k.succ).2 - (e x k.castSucc).2 : ℝ) : ℂ)) =
          lorentzBoost2D β (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
            (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)) := by
        rw [lorentzBoost2D_minkowski]
        apply Prod.ext
        · dsimp only; congr 1
          change (((minkBoost2D β (x k.succ)).1 - (minkBoost2D β (x k.castSucc)).1 : ℝ) : ℂ) = _
          unfold minkBoost2D; push_cast; ring
        · dsimp only
          change (((minkBoost2D β (x k.succ)).2 - (minkBoost2D β (x k.castSucc)).2 : ℝ) : ℂ) = _
          unfold minkBoost2D; push_cast; ring
      rw [hlin]; change lorentzBoost2D β (((ε n : ℝ) : ℂ), 0) + _ = lorentzBoost2D β (ζ k)
      unfold lorentzBoost2D rot2DC ζ; apply Prod.ext <;> simp <;> ring
    rw [harg_eq]
    exact bhwExtend2D_lorentzBoost_invariant (dirHDTemperedTube_differentiableOn D) hso2 β hζ_mem
  exact tendsto_nhds_unique (hLHS.congr hstep) (dirHDTemperedWightman_boundary_value D f)

end TemperedNPointWightman

end

end SymmetryPhysics.QFT2D.Phi42D
