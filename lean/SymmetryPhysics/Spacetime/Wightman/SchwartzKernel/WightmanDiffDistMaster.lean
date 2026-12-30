/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.SchwartzKernel.TranslationFactorization
import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.StandardFreeDiracInstance

/-!
# Unconditional General-Spinor `(n - 1)`-Variable Wightman Difference Distributions & Joint Forward-Cone Support

Single master module for the 4D Multilinear Schwartz Kernel Theorem and unconditional general-spinor
Wightman distributions derived directly from `StandardWightmanField4D`:

1. **Unconditional General-Spinor Difference Distributions (`wightmanDiffDist`):**
   For every `F : StandardWightmanField4D ρ H` (arbitrary `d : ℕ` and arbitrary spinor
   representation `ρ : SpinorRep d`), every `m : ℕ`, every field/adjoint word
   `b : Fin (m + 1) → Bool`, and every spinor multi-index `α : Fin (m + 1) → Fin d`, constructs the
   unique `m`-variable tempered difference distribution `wightmanDiffDist F b α : SchwartzConfig m →L[ℂ] ℂ`
   such that:
   - `wightmanDist F b α (diffLift m F₀ G) = (∫ u, F₀ u) * wightmanDiffDist F b α G`
   - `wightmanDist F b α Φ = wightmanDiffDist F b α (diffMarginal m Φ)`
   - `wightmanDiffDist F b α (diffConvSchwartz f) = ⟪F.Ω, evalPureStarWord F ...⟫_ℂ`.
2. **Exact Real `SL(2, ℂ)` Spinor Covariance (`wightmanDiffDist_sl2c_covariant`,
   `wightmanDiffDist_sl2c_covariant_pure`):**
   Tracks `ρ.toRealRep A` on fields (`b k = false`) and `star (ρ.toRealRep A)` on adjoint fields
   (`b k = true`) simultaneously in all `m + 1` spinor indices.
3. **Joint Forward-Cone Momentum-Space Spectral Support (`wightmanDiffDist_fourierSupport`):**
   Proves `HasForwardConeFourierSupport m (wightmanDiffDist F b α)` — vanishing of the Fourier
   transform outside the joint forward cone `(ClosedForwardCone)^m` in all `m` difference momentum
   variables together — directly from `F.spectral_condition` (the SNAG momentum PVM), for all
   mixed field/adjoint words `b` and all spinor indices `α`.
4. **Non-Vacuous Concrete Instantiations (`freeScalar_wightmanDiffDist_instantiation`,
   `freeDirac_wightmanDiffDist_instantiation`):**
   Instantiates the full theorem package on both 4D free massive Klein–Gordon (`scalarSpinorRep`)
   and 4D free massive Dirac (`diracSpinorRep4D`) for `m > 0`, with explicit non-vanishing 2-point
   difference-distribution witnesses.

**Scope Note:** This package establishes the unconditional multilinear Schwartz Kernel Theorem on
`TestFn4D` and unconditional general-spinor `n`-point covariant Wightman distributions and
`(n - 1)`-variable difference distributions with joint forward-cone spectral support directly from
`StandardWightmanField4D`. It does not yet prove the full general-spinor dynamical CPT theorem,
which further requires general-spinor Bargmann–Hall–Wightman analytic continuation of arbitrary
tempered distributions, locality with spin-statistics signs, and construction of the antiunitary
CPT operator `Θ`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.SchwartzKernel

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Unconditional General-Spinor Difference Tempered Distributions -/

/-- **Unconditional General-Spinor `m`-Variable Difference Tempered Distribution:**
Obtained by factoring the translation-invariant `(m + 1)`-point Wightman distribution
`wightmanDist F b α` through `diffLiftCLM m unitGauss4D`. -/
def wightmanDiffDist {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m : ℕ} (b : Fin (m + 1) → Bool)
    (α : Fin (m + 1) → Fin d) : SchwartzConfig m →L[ℂ] ℂ :=
  (wightmanDist F b α).comp (diffLiftCLM m unitGauss4D)

theorem wightmanDiffDist_factorization {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m : ℕ} (b : Fin (m + 1) → Bool)
    (α : Fin (m + 1) → Fin d) (F₀ : TestFn4D) (G : SchwartzConfig m) :
    wightmanDist F b α (diffLift m F₀ G) =
      (∫ u : Momentum, F₀ u) * wightmanDiffDist F b α G :=
  (translation_invariant_factorization (wightmanDist F b α)
    (wightmanDist_trans_invariant F b α)).1 F₀ G

theorem wightmanDiffDist_marginal {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m : ℕ} (b : Fin (m + 1) → Bool)
    (α : Fin (m + 1) → Fin d) (Φ : SchwartzConfig (m + 1)) :
    wightmanDist F b α Φ = wightmanDiffDist F b α (diffMarginal m Φ) :=
  (translation_invariant_factorization (wightmanDist F b α)
    (wightmanDist_trans_invariant F b α)).2.1 Φ

theorem wightmanDiffDist_diffConvSchwartz {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m : ℕ} (b : Fin (m + 1) → Bool)
    (α : Fin (m + 1) → Fin d) (f : Fin (m + 1) → TestFn4D) :
    wightmanDiffDist F b α (diffConvSchwartz f) =
      ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, f k)) : H)⟫_ℂ := by
  unfold wightmanDiffDist
  rw [← (translation_invariant_factorization (wightmanDist F b α)
    (wightmanDist_trans_invariant F b α)).2.2.1 f, wightmanDist_prodSchwartz]

theorem wightmanDiffDist_unique {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m : ℕ} (b : Fin (m + 1) → Bool)
    (α : Fin (m + 1) → Fin d) {W' : SchwartzConfig m →L[ℂ] ℂ}
    (hW' : ∀ (F₀ : TestFn4D) (G : SchwartzConfig m),
      wightmanDist F b α (diffLift m F₀ G) = (∫ u : Momentum, F₀ u) * W' G) :
    W' = wightmanDiffDist F b α :=
  (translation_invariant_factorization (wightmanDist F b α)
    (wightmanDist_trans_invariant F b α)).2.2.2 W' hW'

/-! ### Section 2: Exact Real `SL(2, ℂ)` Spinor Covariance of `wightmanDiffDist` -/

/-- **Exact Real `SL(2, ℂ)` Spinor Covariance of `wightmanDiffDist`:**
For arbitrary mixed field/adjoint words `b : Fin (m + 1) → Bool` and spinor indices
`α : Fin (m + 1) → Fin d`. -/
theorem wightmanDiffDist_sl2c_covariant {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m : ℕ} (b : Fin (m + 1) → Bool)
    (α : Fin (m + 1) → Fin d) (A : SL2C) (G : SchwartzConfig m) :
    wightmanDiffDist F b α (sl2ActSchwartz m A G) =
      ∑ β : Fin (m + 1) → Fin d,
        (∏ k : Fin (m + 1), spinorOrConjEntry ρ (b k) A (α k) (β k)) *
          wightmanDiffDist F b β G := by
  have hlift_eq : sl2ActSchwartz (m + 1) A (diffLift m unitGauss4D G) =
      diffLift m (poincareTestAct (poincareRot A) unitGauss4D) (sl2ActSchwartz m A G) := by
    ext x
    simp only [sl2ActSchwartz_apply, diffLift_apply, poincareTestAct_apply, poincareRot,
      sub_zero, sl2ActConfig]
    congr 2; funext j; exact (map_sub (sl2ActCLE A⁻¹) (x j.succ) (x j.castSucc)).symm
  have hint_rot : ∫ u : Momentum, poincareTestAct (poincareRot A) unitGauss4D u = 1 := by
    have hact (u : Momentum) : poincareTestAct (poincareRot A) unitGauss4D u =
        unitGauss4D (sl2Act A⁻¹ u) := by simp [poincareTestAct_apply, poincareRot]
    simp_rw [hact]
    have hemb : MeasurableEmbedding (sl2ActCLE A⁻¹) :=
      (sl2ActCLE A⁻¹).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [(measurePreserving_sl2Act_volume A⁻¹).integral_comp hemb unitGauss4D, integral_unitGauss4D]
  calc wightmanDiffDist F b α (sl2ActSchwartz m A G)
      = (∫ u : Momentum, poincareTestAct (poincareRot A) unitGauss4D u) *
          wightmanDiffDist F b α (sl2ActSchwartz m A G) := by rw [hint_rot, one_mul]
    _ = wightmanDist F b α (diffLift m (poincareTestAct (poincareRot A) unitGauss4D) (sl2ActSchwartz m A G)) :=
        (wightmanDiffDist_factorization F b α _ _).symm
    _ = wightmanDist F b α (sl2ActSchwartz (m + 1) A (diffLift m unitGauss4D G)) := by rw [← hlift_eq]
    _ = ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), spinorOrConjEntry ρ (b k) A (α k) (β k)) *
            wightmanDist F b β (diffLift m unitGauss4D G) :=
        wightmanDist_sl2c_covariant F b α A _
    _ = ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), spinorOrConjEntry ρ (b k) A (α k) (β k)) *
            wightmanDiffDist F b β G := rfl

/-- Specialization of `wightmanDiffDist_sl2c_covariant` to pure-field words (`b = fun _ => false`),
matching the covariance interface of `unconditional_tempered_bhw_spinor`. -/
theorem wightmanDiffDist_sl2c_covariant_pure {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m : ℕ} (α : Fin (m + 1) → Fin d)
    (A : SL2C) (G : SchwartzConfig m) :
    wightmanDiffDist F (fun _ => false) α (sl2ActSchwartz m A G) =
      ∑ β : Fin (m + 1) → Fin d,
        (∏ k : Fin (m + 1), ρ.holoRep (realSL2CEmbed A) (α k) (β k)) *
          wightmanDiffDist F (fun _ => false) β G :=
  wightmanDiffDist_sl2c_covariant F (fun _ => false) α A G

/-! ### Section 3: Joint Forward-Cone Spectral Support in All `m` Difference Variables Together -/

private def divCompactSchwartz' {m : ℕ} (η A : SchwartzConfig m)
    (hη : HasCompactSupport (η : (Fin m → Momentum) → ℂ)) (hA : ∀ p, A p ≠ 0) : SchwartzConfig m :=
  have hinv : ContDiff ℝ (⊤ : ℕ∞) (fun p => (A p)⁻¹) :=
    contDiff_iff_contDiffAt.mpr fun p =>
      ((contDiffAt_inv (𝕜 := ℂ) (n := (⊤ : ℕ∞)) (hA p)).restrict_scalars ℝ).comp p (A.smooth ⊤).contDiffAt
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun p => η p / A p) := by
    simpa only [div_eq_mul_inv] using (η.smooth ⊤).mul hinv
  { toFun := fun p => η p / A p
    smooth' := hcd
    decay' := fun K N => by
      have hcont : Continuous fun p : Fin m → Momentum =>
          ‖p‖ ^ K * ‖iteratedFDeriv ℝ N (fun q => η q / A q) p‖ :=
        (continuous_norm.pow K).mul ((hcd.continuous_iteratedFDeriv (m := N) (WithTop.coe_le_coe.mpr le_top)).norm)
      obtain ⟨C, hC⟩ := hη.isCompact.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max C 0, fun p => ?_⟩
      by_cases hp : p ∈ tsupport (η : (Fin m → Momentum) → ℂ)
      · have hbd := hC p hp
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg p) K) (norm_nonneg _))] at hbd
        exact hbd.trans (le_max_left _ _)
      · have hev : (fun q => η q / A q) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
          Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hp) fun q hq => by
            have h0 : η q = 0 := by by_contra hne; exact hq (subset_closure hne)
            dsimp only; rw [h0, zero_div]
        rw [(hev.iteratedFDeriv ℝ N).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
        exact le_max_right _ _ }

private def radCutoff' (m : ℕ) (R : ℝ) (p : Fin m → Momentum) : ℂ :=
  ((Real.smoothTransition (2 - ‖eucConfigEquiv m p‖ ^ 2 / R ^ 2) : ℝ) : ℂ)

private lemma hasTemperateGrowth_radCutoff' (m : ℕ) (R : ℝ) :
    Function.HasTemperateGrowth (radCutoff' m R) := by
  have hsq : Function.HasTemperateGrowth (fun p : Fin m → Momentum => ‖eucConfigEquiv m p‖ ^ 2) :=
    (Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin (m * 4)))).comp (eucConfigEquiv m).hasTemperateGrowth
  have hdiv : Function.HasTemperateGrowth (fun p : Fin m → Momentum => ‖eucConfigEquiv m p‖ ^ 2 / R ^ 2) := by
    rw [show (fun p : Fin m → Momentum => ‖eucConfigEquiv m p‖ ^ 2 / R ^ 2) =
      fun p => ‖eucConfigEquiv m p‖ ^ 2 * (R ^ 2)⁻¹ from funext fun _ => div_eq_mul_inv _ _]
    exact hsq.mul (Function.HasTemperateGrowth.const _)
  exact Function.Complex.hasTemperateGrowth_ofReal.comp
    (hasTemperateGrowth_smoothTransition.comp ((Function.HasTemperateGrowth.const 2).sub hdiv))

private lemma hasCompactSupport_radCutoff'_smul {m : ℕ} (R : ℝ) (hR : 1 ≤ R) (ψ : SchwartzConfig m) :
    HasCompactSupport (⇑(SchwartzMap.smulLeftCLM ℂ (radCutoff' m R) ψ) : (Fin m → Momentum) → ℂ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m * 4))) (Real.sqrt 2 * R)).image
      (eucConfigEquiv m).symm.continuous) fun p hp => ?_
  have hcut_ne : radCutoff' m R p ≠ 0 := fun h0 => hp (by
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_radCutoff' m R), h0, zero_smul])
  have hpos : 0 < 2 - ‖eucConfigEquiv m p‖ ^ 2 / R ^ 2 := by
    by_contra hle; push Not at hle
    exact hcut_ne (by simp [radCutoff', Real.smoothTransition.zero_of_nonpos hle])
  have hRpos : 0 < R := by linarith
  have hsq : ‖eucConfigEquiv m p‖ ^ 2 ≤ 2 * R ^ 2 := by
    have := (div_lt_iff₀ (pow_pos hRpos 2)).mp (by linarith : ‖eucConfigEquiv m p‖ ^ 2 / R ^ 2 < 2); linarith
  refine ⟨eucConfigEquiv m p, ?_, (eucConfigEquiv m).symm_apply_apply p⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq2 : ‖eucConfigEquiv m p‖ ^ 2 ≤ (Real.sqrt 2 * R) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hsq
  nlinarith [norm_nonneg (eucConfigEquiv m p), mul_nonneg (Real.sqrt_nonneg 2) hRpos.le]

private lemma tendsto_radCutoff'_smul {m : ℕ} (ψ : SchwartzConfig m) :
    Tendsto (fun R : ℝ => SchwartzMap.smulLeftCLM ℂ (radCutoff' m R) ψ) atTop (𝓝 ψ) := by
  rw [(schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ).tendsto_nhds _ _]
  rintro ⟨k, n⟩ ε hε
  obtain ⟨cE, hcE_pos, hcE⟩ : ∃ c > 0, ∀ p : Fin m → Momentum, ‖eucConfigEquiv m p‖ ≤ c * ‖p‖ :=
    ⟨‖(eucConfigEquiv m).toContinuousLinearMap‖ + 1, by positivity, fun p =>
      ((eucConfigEquiv m).toContinuousLinearMap.le_opNorm p).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg p))⟩
  have hderiv_bd (i : ℕ) : ∃ (M : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R → ∀ p : Fin m → Momentum,
      ‖iteratedFDeriv ℝ i (fun q => (1 : ℂ) - radCutoff' m R q) p‖ ≤ B * (1 + ‖p‖) ^ M := by
    let g₁ : (Fin m → Momentum) → ℂ := fun q => (1 : ℂ) - radCutoff' m 1 q
    have hg₁_temp : Function.HasTemperateGrowth g₁ :=
      (Function.HasTemperateGrowth.const 1).sub (hasTemperateGrowth_radCutoff' m 1)
    obtain ⟨M, C, hC⟩ := hg₁_temp.2 i
    refine ⟨M, max C 0, le_max_right _ _, fun R hR p => ?_⟩
    have hRpos : 0 < R := by linarith
    let S_R : (Fin m → Momentum) →L[ℝ] (Fin m → Momentum) := R⁻¹ • ContinuousLinearMap.id ℝ _
    have hcomp_eq : (fun q => (1 : ℂ) - radCutoff' m R q) = g₁ ∘ ⇑S_R := funext fun q => by
      simp only [Function.comp_apply, g₁, radCutoff', S_R, smul_apply,
        ContinuousLinearMap.id_apply, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
      congr 2; field_simp [hRpos.ne']
    rw [hcomp_eq, S_R.iteratedFDeriv_comp_right (n := (i : ℕ∞))
      (hg₁_temp.1.of_le (WithTop.coe_le_coe.mpr le_top)) p (by rfl)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hS_norm : ‖S_R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      change ‖R⁻¹ • q‖ ≤ 1 * ‖q‖
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le), one_mul]
      exact mul_le_of_le_one_left (norm_nonneg q) (inv_le_one_of_one_le₀ hR)
    have hSp_norm : ‖S_R p‖ ≤ ‖p‖ := (S_R.le_opNorm p).trans (mul_le_of_le_one_left (norm_nonneg p) hS_norm)
    have hpow_le : (1 + ‖S_R p‖) ^ M ≤ (1 + ‖p‖) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
    have hnorm_p : ‖iteratedFDeriv ℝ i g₁ (S_R p)‖ ≤ max C 0 * (1 + ‖p‖) ^ M :=
      (hC (S_R p)).trans (mul_le_mul (le_max_left C 0) hpow_le (by positivity) (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hS_norm) (norm_nonneg _)).trans (by simpa using hnorm_p)
  choose M B hB_nn hB using hderiv_bd
  let C_tot : ℝ := cE * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i *
    ((2 : ℝ) ^ M i * (SchwartzMap.seminorm ℂ (k + 1) (n - i) ψ + SchwartzMap.seminorm ℂ (k + 1 + M i) (n - i) ψ))
  have hC_nn : 0 ≤ C_tot := mul_nonneg hcE_pos.le (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB_nn i)) (mul_nonneg (by positivity)
      (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))))
  refine Filter.eventually_atTop.mpr ⟨max 1 (C_tot / ε + 1), fun R hR => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hR_gt : C_tot / ε < R := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hR)
  have hsem : SchwartzMap.seminorm ℂ k n (SchwartzMap.smulLeftCLM ℂ (radCutoff' m R) ψ - ψ) ≤ C_tot / R := by
    rw [← map_neg_eq_map, neg_sub]
    refine SchwartzMap.seminorm_le_bound ℂ k n _ (div_nonneg hC_nn hR_pos.le) fun p => ?_
    have hfn : (⇑(ψ - SchwartzMap.smulLeftCLM ℂ (radCutoff' m R) ψ) : (Fin m → Momentum) → ℂ) =
        fun q => ((1 : ℂ) - radCutoff' m R q) * ψ q := funext fun q => by
      change ψ q - SchwartzMap.smulLeftCLM ℂ (radCutoff' m R) ψ q = _
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_radCutoff' m R), smul_eq_mul]; ring
    by_cases hsmall : ‖eucConfigEquiv m p‖ < R
    · have hopen : IsOpen { q : Fin m → Momentum | ‖eucConfigEquiv m q‖ < R } :=
        isOpen_lt (continuous_norm.comp (eucConfigEquiv m).continuous) continuous_const
      have hev : (⇑(ψ - SchwartzMap.smulLeftCLM ℂ (radCutoff' m R) ψ) : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hsmall) fun q hq => by
          change (⇑(ψ - SchwartzMap.smulLeftCLM ℂ (radCutoff' m R) ψ)) q = 0; rw [hfn]
          have hsq : ‖eucConfigEquiv m q‖ ^ 2 < R ^ 2 :=
            sq_lt_sq' (by linarith [norm_nonneg (eucConfigEquiv m q)]) hq
          have hge1 : 1 ≤ 2 - ‖eucConfigEquiv m q‖ ^ 2 / R ^ 2 := by
            have : ‖eucConfigEquiv m q‖ ^ 2 / R ^ 2 < 1 := (div_lt_one (pow_pos hR_pos 2)).mpr hsq; linarith
          simp [radCutoff', Real.smoothTransition.one_of_one_le hge1]
      rw [(hev.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact div_nonneg hC_nn hR_pos.le
    · push Not at hsmall
      have hmul_le : R * (‖p‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(ψ - SchwartzMap.smulLeftCLM ℂ (radCutoff' m R) ψ)) p‖) ≤ C_tot := by
        have hleib : ‖iteratedFDeriv ℝ n (⇑(ψ - SchwartzMap.smulLeftCLM ℂ (radCutoff' m R) ψ)) p‖ ≤
            ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun q => (1 : ℂ) - radCutoff' m R q) p‖ *
              ‖iteratedFDeriv ℝ (n - i) ψ p‖ := by
          rw [hfn]
          exact norm_iteratedFDeriv_mul_le (𝕜 := ℝ)
            ((Function.HasTemperateGrowth.const 1).sub (hasTemperateGrowth_radCutoff' m R)).1
            (ψ.smooth ⊤) p (WithTop.coe_le_coe.mpr le_top)
        calc R * (‖p‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(ψ - SchwartzMap.smulLeftCLM ℂ (radCutoff' m R) ψ)) p‖)
            ≤ (cE * ‖p‖) * (‖p‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(ψ - SchwartzMap.smulLeftCLM ℂ (radCutoff' m R) ψ)) p‖) :=
              mul_le_mul_of_nonneg_right (by linarith [hcE p]) (mul_nonneg (pow_nonneg (norm_nonneg p) k) (norm_nonneg _))
          _ = cE * (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n (⇑(ψ - SchwartzMap.smulLeftCLM ℂ (radCutoff' m R) ψ)) p‖) := by rw [pow_succ]; ring
          _ ≤ cE * (‖p‖ ^ (k + 1) * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun q => (1 : ℂ) - radCutoff' m R q) p‖ * ‖iteratedFDeriv ℝ (n - i) ψ p‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) _)) hcE_pos.le
          _ = cE * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun q => (1 : ℂ) - radCutoff' m R q) p‖ *
                (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) ψ p‖) := by
              congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ C_tot := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hcE_pos.le
              have hBi := (hB i R hR1 p).trans
                (mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow ‖p‖ (norm_nonneg p) (M i)) (hB_nn i))
              calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q => (1 : ℂ) - radCutoff' m R q) p‖ *
                    (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) ψ p‖)
                  ≤ (n.choose i : ℝ) * (B i * ((2 : ℝ) ^ M i * (1 + ‖p‖ ^ M i))) *
                      (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) ψ p‖) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBi (Nat.cast_nonneg _)) (by positivity)
                _ = (n.choose i : ℝ) * B i * ((2 : ℝ) ^ M i *
                      (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) ψ p‖ +
                       ‖p‖ ^ (k + 1 + M i) * ‖iteratedFDeriv ℝ (n - i) ψ p‖)) := by rw [pow_add]; ring
                _ ≤ (n.choose i : ℝ) * B i * ((2 : ℝ) ^ M i *
                      (SchwartzMap.seminorm ℂ (k + 1) (n - i) ψ +
                       SchwartzMap.seminorm ℂ (k + 1 + M i) (n - i) ψ)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                      (add_le_add (SchwartzMap.le_seminorm ℂ (k + 1) (n - i) ψ p)
                        (SchwartzMap.le_seminorm ℂ (k + 1 + M i) (n - i) ψ p)) (by positivity))
                      (mul_nonneg (Nat.cast_nonneg _) (hB_nn i))
      exact (le_div_iff₀' hR_pos).mpr hmul_le
  exact hsem.trans_lt ((div_lt_iff₀ hR_pos).mpr (by have := (div_lt_iff₀ hε).mp hR_gt; linarith))

/-- **Joint Forward-Cone Momentum-Space Spectral Support for General Mixed Field/Adjoint Words:**
Directly from `F.spectral_condition` (the SNAG momentum PVM), `wightmanDiffDist F b α` has
distributional Fourier support inside the joint forward cone `(ClosedForwardCone)^m` in all `m`
difference momentum variables together (`HasForwardConeFourierSupport m (wightmanDiffDist F b α)`). -/
theorem wightmanDiffDist_fourierSupport {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m : ℕ} (b : Fin (m + 1) → Bool)
    (α : Fin (m + 1) → Fin d) :
    HasForwardConeFourierSupport m (wightmanDiffDist F b α) := by
  let W_diff : SchwartzConfig m →L[ℂ] ℂ := wightmanDiffDist F b α
  let T_hat : SchwartzConfig m →L[ℂ] ℂ := W_diff.comp (nPointMinkFourierPosCLE m).symm.toContinuousLinearMap
  let g₀ : SchwartzConfig m := diffConvSchwartz fun _ : Fin (m + 1) => gaussChi0
  let A₀ : SchwartzConfig m := nPointMinkFourierPosCLE m g₀
  have hA₀_ne : ∀ p, A₀ p ≠ 0 := nPointMinkFourierPosCLE_diffConvSchwartz_gaussChi0_ne_zero
  have hmod_eq (ξ : Fin m → Momentum) :
      T_hat (modulateSchwartz A₀ ξ) =
        ⟪F.Ω, (shiftedGapWordVec F.toPureWightmanField4D b α (fun _ => gaussChi0) (Fin.cons 0 ξ) : H)⟫_ℂ := by
    let a : Fin (m + 1) → Momentum := Fin.cases 0 (prefixSumConfig ξ)
    have hdiff : (fun j : Fin m => a j.succ - a j.castSucc) = ξ := by
      funext j
      by_cases hj : j.1 = 0
      · have hcast0 : j.castSucc = 0 := Fin.ext hj
        rw [hcast0]; simp only [a, Fin.cases_succ, Fin.cases_zero, sub_zero, prefixSumConfig]
        simp_rw [show ∀ i : Fin m, (if i.1 ≤ j.1 then ξ i else 0) = if i = j then ξ i else 0 from fun i => by
          by_cases hi : i = j
          · subst hi; simp
          · have : i.1 ≠ 0 := fun h0 => hi (Fin.ext (by omega))
            simp [hi, hj, show ¬ i.1 ≤ 0 by omega]]
        simp
      · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj
        let j' : Fin m := ⟨j.1 - 1, by omega⟩
        have hcast : j.castSucc = j'.succ := Fin.ext (by simp [j']; omega)
        rw [hcast]; simp only [a, Fin.cases_succ, prefixSumConfig]
        rw [← Finset.sum_sub_distrib]
        simp_rw [show ∀ i : Fin m, (if i.1 ≤ j.1 then ξ i else 0) - (if i.1 ≤ j'.1 then ξ i else 0) =
            if i = j then ξ i else 0 from fun i => by
          by_cases hi : i = j
          · subst hi; simp [j', show ¬ i.1 ≤ i.1 - 1 by omega]
          · have hne : i.1 ≠ j.1 := fun h => hi (Fin.ext h)
            by_cases hle : i.1 ≤ j.1
            · simp [hi, hle, j', show i.1 ≤ j.1 - 1 by omega]
            · simp [hi, hle, j', show ¬ i.1 ≤ j.1 - 1 by omega]]
        simp
    have hgap : shiftGapConfig a = Fin.cons 0 ξ := by
      funext k
      refine Fin.cases (by simp [shiftGapConfig, a]) (fun j => ?_) k
      unfold shiftGapConfig
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Fin.cons_succ]
      have hprev : (⟨j.1 + 1 - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := Fin.ext (by simp)
      rw [hprev]; exact congr_fun hdiff j
    have htr := nPointMinkFourierPosCLE_diffConvSchwartz_trans (fun _ : Fin (m + 1) => gaussChi0) a
    rw [hdiff] at htr
    change W_diff ((nPointMinkFourierPosCLE m).symm (modulateSchwartz A₀ ξ)) = _
    rw [← htr, ContinuousLinearEquiv.symm_apply_apply, wightmanDiffDist_diffConvSchwartz,
      evalPureStarWord_trans_eq_shiftedGapWordVec, hgap]
  refine hasForwardConeFourierSupport_of_coordConeVanishing fun k η hη => ?_
  have hcomp_zero (ηc : SchwartzConfig m)
      (hηc_comp : HasCompactSupport (ηc : (Fin m → Momentum) → ℂ))
      (hηc_van : ∀ p : Fin m → Momentum, p k ∈ Spacetime.WightmanTube.ClosedForwardCone → ηc p = 0) :
      T_hat ηc = 0 := by
    let ψ : SchwartzConfig m := divCompactSchwartz' ηc A₀ hηc_comp hA₀_ne
    have hψ_mul : SchwartzMap.smulLeftCLM ℂ ψ A₀ = ηc := by
      ext p; rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul]
      exact div_mul_cancel₀ _ (hA₀_ne p)
    have hψ_van : ∀ p : Fin m → Momentum, p k ∈ Spacetime.WightmanTube.ClosedForwardCone → ψ p = 0 :=
      fun p hp => by change ηc p / A₀ p = 0; rw [hηc_van p hp, zero_div]
    rw [← hψ_mul]
    set φ : SchwartzConfig m := (nPointMinkFourierPosCLE m).symm ψ
    rw [← ContinuousLinearEquiv.apply_symm_apply (nPointMinkFourierPosCLE m) ψ,
      ← integral_schwartz_mul_apply_modulateSchwartz T_hat A₀ φ]
    cases m with
    | zero => exact Fin.elim0 k
    | succ m' =>
      obtain ⟨s, C_T, -, hT_bd⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin (m' + 1) → Momentum) ℂ)
        ((normSeminorm ℂ ℂ).comp T_hat.toLinearMap) (continuous_norm.comp T_hat.continuous)
      have hT_sum (χ : SchwartzConfig (m' + 1)) :
          ‖T_hat χ‖ ≤ (C_T : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 χ := by
        refine (hT_bd χ).trans (mul_le_mul_of_nonneg_left ?_ C_T.coe_nonneg)
        clear hT_bd; induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sup_insert, Finset.sum_insert ha, Seminorm.sup_apply]
          exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
            (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
      let N_max : ℕ := s.sup Prod.snd
      obtain ⟨B, hB_nn, hB_bd⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ : Fin (m' + 1) → Momentum,
          ‖T_hat (modulateSchwartz A₀ ξ)‖ ≤ B * (1 + ‖ξ‖) ^ N_max := by
        choose Bkn hBkn_nn hBkn using fun kn : ℕ × ℕ => seminorm_modulateSchwartz_le A₀ kn.1 kn.2
        refine ⟨(C_T : ℝ) * ∑ kn ∈ s, Bkn kn, mul_nonneg C_T.coe_nonneg (Finset.sum_nonneg fun kn _ => hBkn_nn kn),
          fun ξ => (hT_sum _).trans ?_⟩
        rw [mul_assoc, Finset.sum_mul]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun kn hkn => (hBkn kn ξ).trans ?_) C_T.coe_nonneg
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg ξ])
          (Finset.le_sup (f := Prod.snd) hkn)) (hBkn_nn kn)
      have hF_int : Integrable (fun ξ : Fin (m' + 1) → Momentum => φ ξ * T_hat (modulateSchwartz A₀ ξ)) volume := by
        have h1 : Integrable (fun ξ : Fin (m' + 1) → Momentum =>
            (B * (2 : ℝ) ^ N_max) * (‖φ ξ‖ + ‖ξ‖ ^ N_max * ‖φ ξ‖)) volume :=
          ((schwartz_config_integrable φ).norm.add (schwartz_config_integrable_pow_mul φ N_max)).const_mul _
        refine h1.mono' (φ.continuous.mul (continuous_apply_modulateSchwartz T_hat A₀)).aestronglyMeasurable
          (ae_of_all _ fun ξ => ?_)
        rw [norm_mul]
        calc ‖φ ξ‖ * ‖T_hat (modulateSchwartz A₀ ξ)‖
            ≤ ‖φ ξ‖ * (B * (1 + ‖ξ‖) ^ N_max) := mul_le_mul_of_nonneg_left (hB_bd ξ) (norm_nonneg _)
          _ ≤ ‖φ ξ‖ * (B * ((2 : ℝ) ^ N_max * (1 + ‖ξ‖ ^ N_max))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (one_add_pow_le_two_pow ‖ξ‖ (norm_nonneg ξ) N_max) hB_nn) (norm_nonneg _)
          _ = (B * (2 : ℝ) ^ N_max) * (‖φ ξ‖ + ‖ξ‖ ^ N_max * ‖φ ξ‖) := by ring
      let e : (Fin (m' + 1) → Momentum) ≃ᵐ Momentum × (Fin m' → Momentum) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => Momentum) k
      have hmp : MeasurePreserving e.symm
          ((volume : Measure Momentum).prod (volume : Measure (Fin m' → Momentum)))
          (volume : Measure (Fin (m' + 1) → Momentum)) := by
        rw [volume_pi, volume_pi]
        exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) => (volume : Measure Momentum)) k).symm
      have hprod_int : Integrable (fun z : Momentum × (Fin m' → Momentum) =>
          φ (e.symm z) * T_hat (modulateSchwartz A₀ (e.symm z))) (volume.prod volume) :=
        (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int
      rw [← hmp.integral_comp' (g := fun ξ => φ ξ * T_hat (modulateSchwartz A₀ ξ)),
        MeasureTheory.integral_prod_symm _ hprod_int]
      refine MeasureTheory.integral_eq_zero_of_ae (ae_of_all _ fun r => ?_)
      let x₀ : Fin (m' + 1) → Momentum := e.symm (0, r)
      have hupd (u : Momentum) : e.symm (u, r) = Function.update x₀ k u := by
        funext i
        by_cases hi : i = k
        · subst hi; simp [e, x₀, Function.update_self]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; simp [e, x₀, hi]
      have hvan_slice : ∀ q ∈ Spacetime.WightmanTube.ClosedForwardCone,
          minkFourierPos (sliceSchwartz k x₀ φ) q = 0 :=
        fun q hq => minkFourierPos_slice_nPointMinkFourierInv_eq_zero k ψ x₀ q (fun p hp => hψ_van p (hp ▸ hq))
      obtain ⟨Φ, χ, hΦχ⟩ := shiftedGapWordVec_split F.toPureWightmanField4D k.succ b α
        (fun _ => gaussChi0) (Fin.cons 0 x₀) ⟨F.Ω, F.Ω_mem_domain⟩
      have hcons_upd (u : Momentum) :
          (Fin.cons (α := fun _ => Momentum) 0 (Function.update x₀ k u) : Fin (m' + 2) → Momentum) =
            Function.update (Fin.cons (α := fun _ => Momentum) 0 x₀ : Fin (m' + 2) → Momentum) k.succ u := by
        funext i; refine Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]) (fun j => ?_) i
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj, (Fin.succ_injective _).ne hj]
      change ∫ u : Momentum, φ (e.symm (u, r)) * T_hat (modulateSchwartz A₀ (e.symm (u, r))) = 0
      simp_rw [hupd, hmod_eq, hcons_upd, hΦχ]
      exact snag_integral_inner_eq_zero F.U F.U_trans_cont F.spectral_condition (Φ : H) (χ : H) hvan_slice
  have htend_val : Tendsto (fun R : ℝ => T_hat (SchwartzMap.smulLeftCLM ℂ (radCutoff' m R) η)) atTop (𝓝 (T_hat η)) :=
    (T_hat.continuous.tendsto η).comp (tendsto_radCutoff'_smul η)
  have hzero_R : ∀ R : ℝ, 1 ≤ R → T_hat (SchwartzMap.smulLeftCLM ℂ (radCutoff' m R) η) = 0 := fun R hR =>
    hcomp_zero _ (hasCompactSupport_radCutoff'_smul R hR η) fun p hp => by
      change SchwartzMap.smulLeftCLM ℂ (radCutoff' m R) η p = 0
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_radCutoff' m R), hη p hp, smul_zero]
  exact tendsto_nhds_unique htend_val
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun R hR => (hzero_R R hR).symm⟩))

/-! ### Section 4: Non-Vacuous Concrete Instantiations on Free Scalar and Free Dirac (`m > 0`) -/

private lemma twoPoint_diffDist_ne_zero_of_norm_pos {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (α : Fin d) {f : TestFn4D}
    (hpos : 0 < ‖(F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ : H)‖) :
    wightmanDiffDist F ![true, false] ![α, α] (diffConvSchwartz ![conjTestFn f, f]) ≠ 0 := by
  rw [wightmanDiffDist_diffConvSchwartz]
  have heval : (evalPureStarWord F.toPureWightmanField4D
      (List.ofFn fun k : Fin 2 => ((![true, false] : Fin 2 → Bool) k, (![α, α] : Fin 2 → Fin d) k,
        (![conjTestFn f, f] : Fin 2 → TestFn4D) k)) : H) =
      (F.fieldAdj α (conjTestFn f) (F.field α f ⟨F.Ω, F.Ω_mem_domain⟩) : H) := rfl
  rw [heval, ← F.field_adj_inner α f ⟨F.Ω, F.Ω_mem_domain⟩ (F.field α f ⟨F.Ω, F.Ω_mem_domain⟩),
    inner_self_eq_norm_sq_to_K]
  exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hpos.ne')

/-- **Concrete Instantiation on 4D Free Massive Klein–Gordon (`m > 0`):**
Delivers unconditional `n`-point covariant Wightman distributions, `(n - 1)`-variable difference
distributions with joint forward-cone spectral support, and an explicit non-zero 2-point witness. -/
theorem freeScalar_wightmanDiffDist_instantiation {m : ℝ} (hm : 0 < m) :
    let F := freeScalarStandardWightmanField hm
    (∀ (k : ℕ) (b : Fin (k + 1) → Bool) (α : Fin (k + 1) → Fin 1),
      (∀ (F₀ : TestFn4D) (G : SchwartzConfig k),
        wightmanDist F b α (diffLift k F₀ G) = (∫ u : Momentum, F₀ u) * wightmanDiffDist F b α G) ∧
      (∀ (A : SL2C) (G : SchwartzConfig k),
        wightmanDiffDist F b α (sl2ActSchwartz k A G) =
          ∑ β : Fin (k + 1) → Fin 1,
            (∏ j : Fin (k + 1), spinorOrConjEntry scalarSpinorRep (b j) A (α j) (β j)) *
              wightmanDiffDist F b β G) ∧
      HasForwardConeFourierSupport k (wightmanDiffDist F b α)) ∧
    (∃ G : SchwartzConfig 1, wightmanDiffDist F ![true, false] ![0, 0] G ≠ 0) := by
  let F := freeScalarStandardWightmanField hm
  refine ⟨fun k b α => ⟨wightmanDiffDist_factorization F b α,
    wightmanDiffDist_sl2c_covariant F b α, wightmanDiffDist_fourierSupport F b α⟩, ?_⟩
  obtain ⟨f, _, hpos⟩ := (freeScalar_reeh_schlieder_unit_ball_witness hm).2.2
  exact ⟨diffConvSchwartz ![conjTestFn f, f], twoPoint_diffDist_ne_zero_of_norm_pos F 0 hpos⟩

/-- **Concrete Instantiation on 4D Free Massive Dirac (`m > 0`):**
Delivers unconditional general-spinor `n`-point covariant Wightman distributions (`diracSpinorRep4D`,
`d = 4`), `(n - 1)`-variable difference distributions with exact real `SL(2, ℂ)` spinor covariance
and joint forward-cone spectral support, and an explicit non-zero 2-point witness. -/
theorem freeDirac_wightmanDiffDist_instantiation {m : ℝ} (hm : 0 < m) :
    let F := freeDiracStandardWightmanField hm
    (∀ (k : ℕ) (b : Fin (k + 1) → Bool) (α : Fin (k + 1) → Fin 4),
      (∀ (F₀ : TestFn4D) (G : SchwartzConfig k),
        wightmanDist F b α (diffLift k F₀ G) = (∫ u : Momentum, F₀ u) * wightmanDiffDist F b α G) ∧
      (∀ (A : SL2C) (G : SchwartzConfig k),
        wightmanDiffDist F b α (sl2ActSchwartz k A G) =
          ∑ β : Fin (k + 1) → Fin 4,
            (∏ j : Fin (k + 1), spinorOrConjEntry diracSpinorRep4D (b j) A (α j) (β j)) *
              wightmanDiffDist F b β G) ∧
      HasForwardConeFourierSupport k (wightmanDiffDist F b α)) ∧
    (∃ G : SchwartzConfig 1, wightmanDiffDist F ![true, false] ![0, 0] G ≠ 0) := by
  let F := freeDiracStandardWightmanField hm
  refine ⟨fun k b α => ⟨wightmanDiffDist_factorization F b α,
    wightmanDiffDist_sl2c_covariant F b α, wightmanDiffDist_fourierSupport F b α⟩, ?_⟩
  obtain ⟨f, _, hpos, _⟩ := (freeDirac_reeh_schlieder_unit_ball_witness hm).2.2
  exact ⟨diffConvSchwartz ![conjTestFn f, f], twoPoint_diffDist_ne_zero_of_norm_pos F 0 hpos⟩

end
end SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
