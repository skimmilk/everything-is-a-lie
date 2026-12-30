/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeScalarNPointReehSchlieder4D

/-!
# Spatial Fourier Uniqueness and Local Bump Density on `L²((H_m⁺)^n)`

Provides the multidimensional Fourier uniqueness and local bump-function covering infrastructure
used by `FreeScalarReehSchliederCyclicity4D`:

1. **Multidimensional Spatial Fourier Uniqueness (`ae_eq_zero_of_complex_spatialFourier_zero`):**
   Uses `Measure.ext_of_charFun` on `EuclideanSpace ℝ (Fin n × Fin 3)` together with the
   Radon–Nikodym theorem to show that any `L¹` function on `(onShellMeasure m)^n` whose
   all-spatial-translation Fourier transform vanishes is zero a.e.
2. **Plane-Wave-Modulated Local Bump Covering (`exists_local_nonvanishing_bump_family`):**
   Multiplies a fixed nonnegative smooth compactly supported bump in `Metric.ball x₀ r` by
   on-shell plane waves `e^{-i p(q₀)·x}` and extracts a countable Lindelöf covering of `ℝ³`.
3. **Sector Completeness (`sector_eq_zero_of_orth_local_shifted_prod`):**
   Proves that any `n`-particle bosonic Fock sector state orthogonal to all translated local
   product states `createSectorProd (shiftedPos (a k) (f k))` (`supp (f k) ⊆ Metric.ball x₀ r`)
   vanishes identically.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal InnerProductSpace ContDiff

noncomputable section

/-! ### Section 1: Multidimensional Spatial Fourier Uniqueness on `(onShellMeasure m)^n` -/

private abbrev EucN3 (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 3)

private def prodToEucHomeo (n : ℕ) : (Fin n → (Fin 3 → ℝ)) ≃ₜ EucN3 n where
  toFun q := WithLp.toLp 2 (Function.uncurry q)
  invFun v := Function.curry (WithLp.ofLp v)
  left_inv q := by ext k i; rfl
  right_inv v := by ext ⟨k, i⟩; rfl
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ⟨k, i⟩ =>
    (continuous_apply i).comp (continuous_apply k))
  continuous_invFun := continuous_pi fun k => continuous_pi fun i =>
    (continuous_apply (k, i)).comp (PiLp.continuous_ofLp 2 _)

private def prodToEuc (n : ℕ) : (Fin n → (Fin 3 → ℝ)) ≃ᵐ EucN3 n :=
  (prodToEucHomeo n).toMeasurableEquiv

private lemma prodToEuc_apply (n : ℕ) (q : Fin n → (Fin 3 → ℝ)) (p : Fin n × Fin 3) :
    (prodToEuc n q).ofLp p = q p.1 p.2 := rfl

private def spatialShift {n : ℕ} (v : EucN3 n) : Fin n → Momentum :=
  fun k => ![0, -v.ofLp (k, 0), -v.ofLp (k, 1), -v.ofLp (k, 2)]

private lemma sum_minkDot_spatialShift {m : ℝ} (hm : 0 < m) {n : ℕ}
    (q : Fin n → (Fin 3 → ℝ)) (v : EucN3 n) :
    ∑ k : Fin n, minkDot (onShellFourMom hm (q k)) (spatialShift v k) =
      inner ℝ (prodToEuc n q) v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_three]
  simp only [minkDot, onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two,
    onShellFourMom_three, star_trivial, prodToEuc_apply]
  have h0 : spatialShift v k 0 = 0 := rfl
  have h1 : spatialShift v k 1 = -v.ofLp (k, 0) := rfl
  have h2 : spatialShift v k 2 = -v.ofLp (k, 1) := rfl
  have h3 : spatialShift v k 3 = -v.ofLp (k, 2) := rfl
  rw [h0, h1, h2, h3]; ring

private lemma ae_eq_zero_of_real_charFun_zero {m : ℝ} {n : ℕ}
    {r : (Fin n → (Fin 3 → ℝ)) → ℝ}
    (hr : Integrable r (prodMeasure (onShellMeasure m) n))
    (h0 : ∀ v : EucN3 n,
      ∫ q, (r q : ℂ) * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ))
        ∂(prodMeasure (onShellMeasure m) n) = 0) :
    r =ᵐ[prodMeasure (onShellMeasure m) n] 0 := by
  let μn := prodMeasure (onShellMeasure m) n
  let r' : (Fin n → (Fin 3 → ℝ)) → ℝ := hr.aestronglyMeasurable.mk r
  have hr'_ae : r =ᵐ[μn] r' := hr.aestronglyMeasurable.ae_eq_mk
  have hr'_meas : Measurable r' := hr.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hr'_int : Integrable r' μn := hr.congr hr'_ae
  let rPos : (Fin n → (Fin 3 → ℝ)) → ℝ := fun q => max (r' q) 0
  let rNeg : (Fin n → (Fin 3 → ℝ)) → ℝ := fun q => max (-r' q) 0
  have hrPos_meas : Measurable rPos := hr'_meas.max measurable_const
  have hrNeg_meas : Measurable rNeg := hr'_meas.neg.max measurable_const
  have hrPos_int : Integrable rPos μn := hr'_int.sup (integrable_zero _ _ μn)
  have hrNeg_int : Integrable rNeg μn := hr'_int.neg.sup (integrable_zero _ _ μn)
  have hrPos_nn : ∀ q, 0 ≤ rPos q := fun _ => le_max_right _ _
  have hrNeg_nn : ∀ q, 0 ≤ rNeg q := fun _ => le_max_right _ _
  let μPos : Measure (Fin n → (Fin 3 → ℝ)) := μn.withDensity (fun q => ENNReal.ofReal (rPos q))
  let μNeg : Measure (Fin n → (Fin 3 → ℝ)) := μn.withDensity (fun q => ENNReal.ofReal (rNeg q))
  have : IsFiniteMeasure μPos := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hrPos_int (ae_of_all _ hrPos_nn)]
    exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μNeg := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hrNeg_int (ae_of_all _ hrNeg_nn)]
    exact ENNReal.ofReal_lt_top⟩
  have hcf_eval (f : (Fin n → (Fin 3 → ℝ)) → ℝ) (hf_meas : Measurable f) (hf_nn : ∀ q, 0 ≤ f q)
      (v : EucN3 n) :
      charFun ((μn.withDensity (fun q => ENNReal.ofReal (f q))).map (prodToEuc n)) v =
        ∫ q, (f q : ℂ) * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ)) ∂μn := by
    have hcont : Continuous fun w : EucN3 n => Complex.exp ((inner ℝ w v : ℂ) * I) := by fun_prop
    rw [charFun_apply,
      integral_map (prodToEuc n).measurable.aemeasurable hcont.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hf_nn q), Complex.real_smul, mul_comm I]
  have hcf : charFun (μPos.map (prodToEuc n)) = charFun (μNeg.map (prodToEuc n)) := by
    ext v; rw [hcf_eval rPos hrPos_meas hrPos_nn v, hcf_eval rNeg hrNeg_meas hrNeg_nn v]
    have hsub_int (f : (Fin n → (Fin 3 → ℝ)) → ℝ) (hf : Integrable f μn) :
        Integrable (fun q => (f q : ℂ) * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ))) μn :=
      (Complex.ofRealCLM.integrable_comp hf).norm.mono'
        ((Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable.mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((prodToEucHomeo n).continuous.inner continuous_const)))).aestronglyMeasurable)
        (ae_of_all _ fun q => by
          rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact le_rfl)
    apply sub_eq_zero.mp
    rw [← integral_sub (hsub_int rPos hrPos_int) (hsub_int rNeg hrNeg_int)]
    have hpt : (fun q => (rPos q : ℂ) * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ)) -
        (rNeg q : ℂ) * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ))) =ᵐ[μn]
        fun q => (r q : ℂ) * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ)) :=
      hr'_ae.mono fun q hq => by
        dsimp only
        have hdecomp : rPos q - rNeg q = r' q := by
          dsimp only [rPos, rNeg]; rcases le_total 0 (r' q) with h | h <;> simp [h]
        rw [← sub_mul, ← Complex.ofReal_sub, hdecomp, ← hq]
    rw [integral_congr_ae hpt]; exact h0 v
  have hmap : μPos.map (prodToEuc n) = μNeg.map (prodToEuc n) := Measure.ext_of_charFun hcf
  have hmeq : μPos = μNeg := by
    have hback := congr_arg (Measure.map (prodToEuc n).symm) hmap
    rw [Measure.map_map (prodToEuc n).symm.measurable (prodToEuc n).measurable,
      Measure.map_map (prodToEuc n).symm.measurable (prodToEuc n).measurable] at hback
    simpa [MeasurableEquiv.symm_comp_self] using hback
  have hrn : (fun q => ENNReal.ofReal (rPos q)) =ᵐ[μn] fun q => ENNReal.ofReal (rNeg q) := by
    have h1 := Measure.rnDeriv_withDensity μn hrPos_meas.ennreal_ofReal
    have h2 := Measure.rnDeriv_withDensity μn hrNeg_meas.ennreal_ofReal
    change μPos.rnDeriv μn =ᵐ[μn] _ at h1
    change μNeg.rnDeriv μn =ᵐ[μn] _ at h2
    rw [hmeq] at h1
    exact h1.symm.trans h2
  filter_upwards [hr'_ae, hrn] with q hq hrnq
  have hreq : rPos q = rNeg q := (ENNReal.ofReal_eq_ofReal_iff (hrPos_nn q) (hrNeg_nn q)).mp hrnq
  have hdecomp : rPos q - rNeg q = r' q := by
    dsimp only [rPos, rNeg]; rcases le_total 0 (r' q) with h | h <;> simp [h]
  change r q = 0; linarith

lemma ae_eq_zero_of_complex_spatialFourier_zero {m : ℝ} (hm : 0 < m) {n : ℕ}
    {H : (Fin n → (Fin 3 → ℝ)) → ℂ}
    (hH : Integrable H (prodMeasure (onShellMeasure m) n))
    (h0 : ∀ a : Fin n → Momentum,
      ∫ q, H q * Complex.exp (I * ((∑ k : Fin n, minkDot (onShellFourMom hm (q k)) (a k) : ℝ) : ℂ))
        ∂(prodMeasure (onShellMeasure m) n) = 0) :
    H =ᵐ[prodMeasure (onShellMeasure m) n] 0 := by
  let μn := prodMeasure (onShellMeasure m) n
  have hEuc : ∀ v : EucN3 n,
      ∫ q, H q * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ)) ∂μn = 0 := fun v => by
    simpa only [sum_minkDot_spatialShift hm _ v] using h0 (spatialShift v)
  have hStar : ∀ v : EucN3 n,
      ∫ q, star (H q) * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ)) ∂μn = 0 := fun v => by
    have hv := congr_arg (starRingEnd ℂ) (hEuc (-v))
    rw [map_zero] at hv
    have hconj := (Complex.conjCLE.integral_comp_comm (μ := μn)
      (φ := fun q => H q * Complex.exp (I * (inner ℝ (prodToEuc n q) (-v) : ℂ)))).symm
    change (starRingEnd ℂ) _ = _ at hconj
    rw [hconj] at hv
    refine (integral_congr_ae (ae_of_all _ fun q => ?_)).symm.trans hv
    dsimp only [Complex.conjCLE_apply]
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, inner_neg_right,
      Complex.ofReal_neg, ← Complex.star_def]
    ring_nf
  have hHstar : Integrable (fun q => star (H q)) μn :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hH
  have hint_e (F : (Fin n → (Fin 3 → ℝ)) → ℂ) (hF : Integrable F μn) (v : EucN3 n) :
      Integrable (fun q => F q * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ))) μn :=
    hF.norm.mono'
      (hF.aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((prodToEucHomeo n).continuous.inner continuous_const)))).aestronglyMeasurable)
      (ae_of_all _ fun q => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hre : (fun q => (H q).re) =ᵐ[μn] 0 := ae_eq_zero_of_real_charFun_zero hH.re fun v => by
    have hadd := congr_arg (fun z : ℂ => (1 / 2 : ℂ) * z) (congr_arg₂ (· + ·) (hEuc v) (hStar v))
    rw [add_zero, mul_zero, ← integral_add (hint_e H hH v) (hint_e _ hHstar v),
      ← integral_const_mul] at hadd
    refine (integral_congr_ae (ae_of_all _ fun q => ?_)).symm.trans hadd
    have hre_id : (1 / 2 : ℂ) * (H q + star (H q)) = ((H q).re : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]; push_cast; ring
    calc (1 / 2 : ℂ) * (H q * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ)) +
          star (H q) * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ)))
        = ((1 / 2 : ℂ) * (H q + star (H q))) * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ)) := by ring
      _ = ((H q).re : ℂ) * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ)) := by rw [hre_id]
  have him : (fun q => (H q).im) =ᵐ[μn] 0 := ae_eq_zero_of_real_charFun_zero hH.im fun v => by
    have hsub := congr_arg (fun z : ℂ => (1 / (2 * I) : ℂ) * z) (congr_arg₂ (· - ·) (hEuc v) (hStar v))
    rw [sub_self, mul_zero, ← integral_sub (hint_e H hH v) (hint_e _ hHstar v),
      ← integral_const_mul] at hsub
    refine (integral_congr_ae (ae_of_all _ fun q => ?_)).symm.trans hsub
    have him_id : (1 / (2 * I) : ℂ) * (H q - star (H q)) = ((H q).im : ℂ) := by
      rw [Complex.star_def, Complex.sub_conj]; push_cast; field_simp [Complex.I_ne_zero]
    calc (1 / (2 * I) : ℂ) * (H q * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ)) -
          star (H q) * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ)))
        = ((1 / (2 * I) : ℂ) * (H q - star (H q))) * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ)) := by ring
      _ = ((H q).im : ℂ) * Complex.exp (I * (inner ℝ (prodToEuc n q) v : ℂ)) := by rw [him_id]
  filter_upwards [hre, him] with q hqr hqi
  exact Complex.ext hqr hqi

/-! ### Section 2: Plane-Wave-Modulated Local Bump Covering & Sector Completeness -/

lemma continuous_fourierOnShell {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    Continuous (fourierOnShell hm f) :=
  continuous_of_dominated (bound := fun x : Momentum => ‖f x‖)
    (fun q => ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (by unfold minkDot; fun_prop)))).mul f.continuous).aestronglyMeasurable)
    (fun q => ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
    f.integrable.norm (ae_of_all _ fun x => by
      have hdot : Continuous fun q : Fin 3 → ℝ => minkDot (onShellFourMom hm q) x := by
        unfold minkDot; simp only [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three]
        exact ((((continuous_massShellEnergy m).mul continuous_const).sub ((continuous_apply 0).mul continuous_const)).sub
          ((continuous_apply 1).mul continuous_const)).sub ((continuous_apply 2).mul continuous_const)
      exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot))).mul continuous_const)

lemma exists_local_nonvanishing_bump_family {m : ℝ} (hm : 0 < m)
    (x₀ : Momentum) {r : ℝ} (hr : 0 < r) :
    ∃ (ι : Type) (_ : Countable ι) (b : ι → TestFn4D),
      (∀ i, Function.support (b i) ⊆ Metric.ball x₀ r) ∧
      (∀ q : Fin 3 → ℝ, ∃ i : ι, fourierOnShell hm (b i) q ≠ 0) := by
  obtain ⟨χ, htsupp, hcomp, hsmooth, hrange, hx₀⟩ :=
    exists_contDiff_tsupport_subset (s := Metric.ball x₀ r) (x := x₀) (n := (⊤ : ℕ∞))
      (Metric.ball_mem_nhds x₀ hr)
  have hχ_nn : ∀ x : Momentum, 0 ≤ χ x := fun x => (hrange ⟨x, rfl⟩).1
  have hχ_pos : 0 < ∫ x : Momentum, χ x :=
    hsmooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x₀) hcomp hχ_nn (by simp [hx₀])
  have hphase_smooth (q₀ : Fin 3 → ℝ) :
      ContDiff ℝ (⊤ : ℕ∞) fun x : Momentum =>
        Complex.exp (-I * (minkDot (onShellFourMom hm q₀) x : ℂ)) := by
    have hdot : ContDiff ℝ (⊤ : ℕ∞) fun x : Momentum => minkDot (onShellFourMom hm q₀) x := by
      unfold minkDot
      exact (((contDiff_const.mul (contDiff_apply ℝ ℝ 0)).sub
        (contDiff_const.mul (contDiff_apply ℝ ℝ 1))).sub
        (contDiff_const.mul (contDiff_apply ℝ ℝ 2))).sub
        (contDiff_const.mul (contDiff_apply ℝ ℝ 3))
    exact ((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hdot))
  let g : (Fin 3 → ℝ) → TestFn4D := fun q₀ =>
    ((hcomp.comp_left Complex.ofReal_zero).mul_left).toSchwartzMap
      ((hphase_smooth q₀).mul (Complex.ofRealCLM.contDiff.comp hsmooth))
  have hg_supp (q₀ : Fin 3 → ℝ) : Function.support (g q₀) ⊆ Metric.ball x₀ r := fun x hx =>
    htsupp (subset_tsupport χ fun h0 => hx (by
      change Complex.exp (-I * (minkDot (onShellFourMom hm q₀) x : ℂ)) * (χ x : ℂ) = 0; simp [h0]))
  have hg_nz (q₀ : Fin 3 → ℝ) : fourierOnShell hm (g q₀) q₀ ≠ 0 := by
    have hval : fourierOnShell hm (g q₀) q₀ = ((∫ x : Momentum, χ x : ℝ) : ℂ) := by
      unfold fourierOnShell fourier4D
      have hpt : (fun x : Momentum => Complex.exp (I * (minkDot (onShellFourMom hm q₀) x : ℂ)) * g q₀ x) =
          fun x => (χ x : ℂ) := funext fun x => by
        change Complex.exp (I * (minkDot (onShellFourMom hm q₀) x : ℂ)) *
          (Complex.exp (-I * (minkDot (onShellFourMom hm q₀) x : ℂ)) * (χ x : ℂ)) = (χ x : ℂ)
        rw [← mul_assoc, ← Complex.exp_add, show I * (minkDot (onShellFourMom hm q₀) x : ℂ) +
          -I * (minkDot (onShellFourMom hm q₀) x : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
      rw [hpt]
      exact Complex.ofRealCLM.integral_comp_comm (hsmooth.continuous.integrable_of_hasCompactSupport hcomp)
    rw [hval, Complex.ofReal_ne_zero]; exact hχ_pos.ne'
  let U : (Fin 3 → ℝ) → Set (Fin 3 → ℝ) := fun q₀ => { q | fourierOnShell hm (g q₀) q ≠ 0 }
  obtain ⟨S, hS_cnt, hS_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable U fun q₀ => isOpen_ne.preimage (continuous_fourierOnShell hm (g q₀))
  have huniv : (⋃ q₀ ∈ S, U q₀) = Set.univ := by
    rw [hS_cov]; exact Set.eq_univ_of_forall fun q => Set.mem_iUnion.mpr ⟨q, hg_nz q⟩
  refine ⟨S, hS_cnt.to_subtype, fun i => g i.1, fun i => hg_supp i.1, fun q => ?_⟩
  rcases Set.mem_iUnion₂.mp (huniv.symm ▸ Set.mem_univ q) with ⟨q₀, hq₀S, hqU⟩
  exact ⟨⟨q₀, hq₀S⟩, hqU⟩

private lemma scalarOneParticleUnitary_trans_coeFn_cyc {m : ℝ} (hm : 0 < m) (b : Momentum)
    (w : Lp ℂ 2 (onShellMeasure m)) :
    scalarOneParticleUnitary hm (poincareTrans b) w =ᵐ[onShellMeasure m]
      fun q => Complex.exp (I * (minkDot (onShellFourMom hm q) b : ℂ)) * w q := by
  filter_upwards [scalarOneParticleUnitary_coeFn hm (poincareTrans b) w] with q hq
  rw [hq, show boostSpatial hm (poincareTrans b).rot⁻¹ q = q by
    change boostSpatial hm (1 : SL2C)⁻¹ q = q; rw [inv_one, boostSpatial_one]; rfl]
  congr 2; rw [minkDot_comm]; rfl

lemma sector_eq_zero_of_orth_local_shifted_prod {m : ℝ} (hm : 0 < m)
    {x₀ : Momentum} {r : ℝ} (hr : 0 < r) {n : ℕ}
    (g : SectorLp (onShellMeasure m) true n)
    (horth : ∀ (f : Fin n → TestFn4D) (a : Fin n → Momentum),
      (∀ k, Function.support (f k) ⊆ Metric.ball x₀ r) →
      ⟪g.1, (createSectorProd (onShellMeasure m) fun k => shiftedPos hm (a k) (f k)).1⟫_ℂ = 0) :
    g = 0 := by
  obtain ⟨ι, hcnt, b, hb_supp, hb_cover⟩ := exists_local_nonvanishing_bump_family hm x₀ hr
  have : Countable ι := hcnt
  let μn := prodMeasure (onShellMeasure m) n
  have hae_alpha (α : Fin n → ι) :
      ∀ᵐ q ∂μn, star (g.1 q) * ∏ k : Fin n, fourierOnShell hm (b (α k)) (q k) = 0 := by
    let H : (Fin n → (Fin 3 → ℝ)) → ℂ :=
      fun q => star (g.1 q) * ∏ k : Fin n, fourierOnShell hm (b (α k)) (q k)
    have hu_ae (k : Fin n) :
        ∀ᵐ q ∂μn, posShellLp hm (schwartzToFreeTestFn hm (b (α k))) (q k) =
          fourierOnShell hm (b (α k)) (q k) :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => onShellMeasure m) k).ae
        (schwartzToFreeTestFn hm (b (α k))).mem_pos.coeFn_toLp
    have hH_int : Integrable H μn :=
      ((Lp.memLp g.1).star.integrable_mul
        (memLp_fin_prod (onShellMeasure m) fun k => posShellLp hm (schwartzToFreeTestFn hm (b (α k))))).congr
        ((ae_all_iff.mpr hu_ae).mono fun q hq => by
          change star (g.1 q) * ∏ k : Fin n, posShellLp hm (schwartzToFreeTestFn hm (b (α k))) (q k) = H q
          dsimp only [H]; congr 1; exact Finset.prod_congr rfl fun k _ => hq k)
    refine ae_eq_zero_of_complex_spatialFourier_zero hm hH_int fun a => ?_
    have hzero := horth (fun k => b (α k)) a (fun k => hb_supp (α k))
    rw [inner_sector_createSectorProd (onShellMeasure m) g] at hzero
    have hsqrt_ne : (Real.sqrt (Nat.factorial n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
    have hint0 := (mul_eq_zero.mp hzero).resolve_left hsqrt_ne
    have hshift_ae (k : Fin n) :
        ∀ᵐ q ∂μn, shiftedPos hm (a k) (b (α k)) (q k) =
          Complex.exp (I * (minkDot (onShellFourMom hm (q k)) (a k) : ℂ)) *
            fourierOnShell hm (b (α k)) (q k) :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => onShellMeasure m) k).ae (by
        filter_upwards [scalarOneParticleUnitary_trans_coeFn_cyc hm (a k)
            (posShellLp hm (schwartzToFreeTestFn hm (b (α k)))),
          (schwartzToFreeTestFn hm (b (α k))).mem_pos.coeFn_toLp] with p h1 h2
        exact h1.trans (congr_arg _ h2))
    rw [← hint0]
    refine (integral_congr_ae ((ae_all_iff.mpr hshift_ae).mono fun q hq => ?_)).symm
    change star (g.1 q) * (∏ k : Fin n, shiftedPos hm (a k) (b (α k)) (q k)) =
      (star (g.1 q) * ∏ k : Fin n, fourierOnShell hm (b (α k)) (q k)) *
        Complex.exp (I * ((∑ k : Fin n, minkDot (onShellFourMom hm (q k)) (a k) : ℝ) : ℂ))
    rw [Finset.prod_congr rfl fun k _ => hq k, Finset.prod_mul_distrib, ← Complex.exp_sum,
      ← Finset.mul_sum, Complex.ofReal_sum]
    ring
  apply Subtype.ext; apply Lp.ext
  filter_upwards [ae_all_iff.mpr hae_alpha, Lp.coeFn_zero ℂ 2 μn] with q hq h0
  change g.1 q = (0 : Lp ℂ 2 μn) q; rw [h0]; dsimp only [Pi.zero_apply]
  choose α hα using fun k : Fin n => hb_cover (q k)
  have hprod_ne : (∏ k : Fin n, fourierOnShell hm (b (α k)) (q k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => hα k
  simpa using congr_arg star ((mul_eq_zero.mp (hq α)).resolve_right hprod_ne)

end
end SymmetryPhysics.Spacetime.Wightman
