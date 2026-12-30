/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.Box4DHodge

/-!
# Multivariate Tree-Gauge Gaussian Ratios & Exact `2π`-Shift Tiling on `U(1)^ι`

Provides the analytic integration infrastructure for the exact spin-wave × monopole factorization on
the contractible free-boundary 4D cubical box `Λ_L = ∏_{μ=0}^3 {0, ..., L_μ - 1}`
(`H²(Λ_L; ℤ) = H³(Λ_L; ℤ) = 0`):

1. `free1_gaussian_ratio` & `integrable_free1_gaussian`: exact multivariate Gaussian Fourier ratio
   and integrability/positivity on the tree-gauge space `Free1 L`.
2. `integral_pi_u1_tsum_eq_volume` & `lintegral_pi_u1_tsum_enorm_eq_volume`: exact `2π`-shift
   tiling relating `∫_{A ∈ U(1)^ι} ∑'_{g ∈ ℤ^ι} F(A + 2π g)` to `(2π)^{-|ι|} ∫_{x ∈ ℝ^ι} F(x)`.
3. `free1MeasEquiv` & `measurePreserving_free1MeasEquiv`: volume-preserving isometry
   `({e : BoxCell L 1 // ¬ isTreeEdge e} → ℝ) ≃ᵐ Free1 L`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real ENNReal BigOperators
open MeasureTheory SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain

noncomputable section

section GaussianRatio

/-- Exact 1D Gaussian Fourier ratio on `ℝ`:
`(∫ exp(-(a/2) t² + i c t)) / (∫ exp(-(a/2) t²)) = exp(-c² / (2a))`. -/
lemma gaussian_1d_ratio' {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∫ t : ℝ, Complex.exp ((-(a / 2) * t ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (c : ℂ) * (t : ℂ))) /
      (∫ t : ℝ, Complex.exp ((-(a / 2) * t ^ 2 : ℝ) : ℂ)) =
      (Real.exp (-(c ^ 2 / (2 * a))) : ℂ) := by
  have haC : 0 < ((a / (2 * Real.pi) : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hFG : ∀ m : ℝ, (∫ t : ℝ, Complex.exp ((-(a / 2) * t ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) =
      1 / ((a / (2 * Real.pi) : ℝ) : ℂ) ^ (1 / 2 : ℂ) * Complex.exp ((-(m ^ 2 / (2 * a)) : ℝ) : ℂ) := fun m => by
    have h := congrFun (fourier_gaussian_pi' haC 0) (-m / (2 * Real.pi))
    have hL : (∫ t : ℝ, Complex.exp ((-(a / 2) * t ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) =
        ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((-m / (2 * Real.pi) : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-Real.pi * ((a / (2 * Real.pi) : ℝ) : ℂ) * (t : ℂ) ^ 2 + 2 * Real.pi * 0 * (t : ℂ)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun t => by
        dsimp only; rw [mul_comm, ← Complex.exp_add, ← Complex.exp_add]; congr 1
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        push_cast; field_simp [hpi]; ring)
    have hR : 1 / ((a / (2 * Real.pi) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-Real.pi / ((a / (2 * Real.pi) : ℝ) : ℂ) * (((-m / (2 * Real.pi) : ℝ) : ℂ) + Complex.I * 0) ^ 2) =
        1 / ((a / (2 * Real.pi) : ℝ) : ℂ) ^ (1 / 2 : ℂ) * Complex.exp ((-(m ^ 2 / (2 * a)) : ℝ) : ℂ) := by
      congr 2; have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have haNe : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      push_cast; field_simp [hpi, haNe]; ring
    rw [hL, ← hR]; simpa [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using h
  have h0 := hFG 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, zero_pow two_ne_zero, zero_div, neg_zero] at h0
  rw [hFG c, h0]
  have hDenNe : (1 : ℂ) / ((a / (2 * Real.pi) : ℝ) : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    div_ne_zero one_ne_zero fun h => by
      rw [Complex.cpow_eq_zero_iff] at h; exact (Complex.ofReal_ne_zero.mpr (by positivity)) h.1
  rw [mul_div_cancel_left₀ _ hDenNe, Complex.ofReal_exp]

/-- Exact multivariate Gaussian Fourier ratio on `Free1 L` with quadratic form `β ⟨A, freeOp1 A⟩`. -/
lemma free1_gaussian_ratio (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β)
    (q : ℤ) (S : BCochain ℤ L 2) :
    (∫ A : Free1 L, Complex.exp ((-(β / 2) * inner ℝ A (freeOp1 L A) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (q : ℂ) * (bDot ℝ A.1.ofLp (fun e => (bdAdj ℤ L 1 S e : ℝ)) : ℂ))) /
      (∫ A : Free1 L, Complex.exp ((-(β / 2) * inner ℝ A (freeOp1 L A) : ℝ) : ℂ)) =
      (Real.exp (-((q : ℝ) ^ 2 / (2 * β)) * bDot ℝ (spinWaveField2 L (fun p => (S p : ℝ)))
        (spinWaveField2 L (fun p => (S p : ℝ)))) : ℂ) := by
  let hS := freeOp1_isSymmetric L; let d := Module.finrank ℝ (Free1 L)
  let e := hS.eigenvectorBasis (n := d) rfl; let μ := hS.eigenvalues (n := d) rfl
  have hμPos : ∀ k : Fin d, 0 < μ k := fun k => by
    have h := freeOp1_posDef L (e.orthonormal.ne_zero k)
    rwa [hS.apply_eigenvectorBasis (n := d) rfl k, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, mul_one] at h
  let SR : BCochain ℝ L 2 := fun p => (S p : ℝ)
  let rhs : Free1 L := ⟨WithLp.toLp 2 (fun e => if isTreeEdge e then 0 else bdAdj ℝ L 1 SR e), fun e he => by simp [he]⟩
  have hDotRhs : ∀ A : Free1 L, bDot ℝ A.1.ofLp (fun e => (bdAdj ℤ L 1 S e : ℝ)) = inner ℝ rhs A := fun A => by
    rw [inner_free1_eq_bDot, bDot_comm]; unfold bDot; refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : isTreeEdge x
    · rw [A.2 x hx, mul_zero, mul_zero]
    · simp only [rhs, hx, ↓reduceIte]; congr 1
      simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum, SR]
      refine Finset.sum_congr rfl fun ν _ => ?_; split_ifs <;> push_cast <;> ring
  let eqv : (Fin d → ℝ) ≃ᵐ Free1 L := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans e.repr.symm.toMeasurableEquiv
  have hMP : MeasurePreserving eqv volume volume :=
    e.repr.symm.measurePreserving.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hCoord : ∀ y : Fin d → ℝ, eqv y = ∑ k : Fin d, y k • e k := fun y => by
    conv_lhs => rw [← e.sum_repr' (eqv y)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← e.repr_apply_apply, show e.repr (eqv y) = WithLp.toLp 2 y from e.repr.apply_symm_apply _]
  have hQuad : ∀ y : Fin d → ℝ, inner ℝ (eqv y) (freeOp1 L (eqv y)) = ∑ k : Fin d, μ k * (y k) ^ 2 := fun y => by
    rw [hCoord y, map_sum, sum_inner]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum, Finset.sum_eq_single k (fun j _ hj => by
      rw [map_smul, hS.apply_eigenvectorBasis (n := d) rfl j, smul_smul,
        real_inner_smul_left (e k) _ (y k), real_inner_smul_right (e k) _ _,
        e.orthonormal.2 hj.symm]; ring) (fun h => absurd (Finset.mem_univ k) h),
      map_smul, hS.apply_eigenvectorBasis (n := d) rfl k, smul_smul,
      real_inner_smul_left (e k) _ (y k), real_inner_smul_right (e k) _ _,
      real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow]; dsimp only [μ]; simp only [RCLike.ofReal_real_eq_id, id_eq]; ring
  have hLin : ∀ y : Fin d → ℝ, inner ℝ rhs (eqv y) = ∑ k : Fin d, inner ℝ rhs (e k) * y k := fun y => by
    rw [hCoord y, inner_sum]; exact Finset.sum_congr rfl fun k _ => (real_inner_smul_right rhs (e k) (y k)).trans (mul_comm _ _)
  have hInt : ∀ c : ℤ, (∫ A : Free1 L, Complex.exp ((-(β / 2) * inner ℝ A (freeOp1 L A) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (c : ℂ) * (inner ℝ rhs A : ℂ))) =
      ∏ k : Fin d, ∫ t : ℝ, Complex.exp ((-((β * μ k) / 2) * t ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((c : ℝ) * inner ℝ rhs (e k) : ℝ) : ℂ) * (t : ℂ)) := fun c => by
    rw [← hMP.integral_comp']
    have hProd : (fun y : Fin d → ℝ => Complex.exp ((-(β / 2) * inner ℝ (eqv y) (freeOp1 L (eqv y)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (c : ℂ) * (inner ℝ rhs (eqv y) : ℂ))) =
        fun y => ∏ k : Fin d, Complex.exp ((-((β * μ k) / 2) * (y k) ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((c : ℝ) * inner ℝ rhs (e k) : ℝ) : ℂ) * (y k : ℂ)) := funext fun y => by
      rw [hQuad y, hLin y, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
      congr 2; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hProd]
    exact integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d => ℝ) (fun k t =>
      Complex.exp ((-((β * μ k) / 2) * t ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((c : ℝ) * inner ℝ rhs (e k) : ℝ) : ℂ) * (t : ℂ)))
  simp_rw [hDotRhs]
  have hDen0 := hInt 0; simp only [Int.cast_zero, zero_mul, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at hDen0
  rw [hInt q, hDen0, ← Finset.prod_div_distrib]
  simp_rw [fun k => gaussian_1d_ratio' (mul_pos hβ (hμPos k)) ((q : ℝ) * inner ℝ rhs (e k))]
  rw [← Complex.ofReal_prod, ← Real.exp_sum]; congr 2
  have hGreen : bDot ℝ (spinWaveField2 L SR) (spinWaveField2 L SR) = ∑ k : Fin d, inner ℝ rhs (e k) ^ 2 / μ k := by
    let A_S := symmPosDefInv (freeOp1_isSymmetric L) (fun _ h => freeOp1_posDef L h) rhs
    have hEq : bDot ℝ (spinWaveField2 L SR) (spinWaveField2 L SR) = inner ℝ rhs A_S := by
      rw [← symmPosDefInv_apply_left (freeOp1_isSymmetric L) (fun _ h => freeOp1_posDef L h) rhs,
        freeOp1_isSymmetric L, inner_freeOp1_eq_bDot_bd]; rfl
    rw [hEq]; simp only [A_S, symmPosDefInv, LinearMap.coe_mk, AddHom.coe_mk, inner_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_right, real_inner_comm (e k) rhs]; ring
  rw [hGreen, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [hβ.ne', (hμPos k).ne']

/-- Integrability and positivity of the centered Gaussian density on `Free1 L`. -/
lemma integrable_free1_gaussian (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β) :
    Integrable (fun A : Free1 L => Real.exp (-(β / 2) * inner ℝ A (freeOp1 L A))) volume ∧
    0 < ∫ A : Free1 L, Real.exp (-(β / 2) * inner ℝ A (freeOp1 L A)) := by
  let hS := freeOp1_isSymmetric L; let d := Module.finrank ℝ (Free1 L)
  let e := hS.eigenvectorBasis (n := d) rfl; let μ := hS.eigenvalues (n := d) rfl
  have hμPos : ∀ k : Fin d, 0 < μ k := fun k => by
    have h := freeOp1_posDef L (e.orthonormal.ne_zero k)
    rwa [hS.apply_eigenvectorBasis (n := d) rfl k, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, mul_one] at h
  let eqv : (Fin d → ℝ) ≃ᵐ Free1 L := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans e.repr.symm.toMeasurableEquiv
  have hMP : MeasurePreserving eqv volume volume :=
    e.repr.symm.measurePreserving.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hQuad : ∀ y : Fin d → ℝ, inner ℝ (eqv y) (freeOp1 L (eqv y)) = ∑ k : Fin d, μ k * (y k) ^ 2 := fun y => by
    have hCoord : eqv y = ∑ k : Fin d, y k • e k := by
      conv_lhs => rw [← e.sum_repr' (eqv y)]
      exact Finset.sum_congr rfl fun k _ => by
        rw [← e.repr_apply_apply, show e.repr (eqv y) = WithLp.toLp 2 y from e.repr.apply_symm_apply _]
    rw [hCoord, map_sum, sum_inner]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum, Finset.sum_eq_single k (fun j _ hj => by
      rw [map_smul, hS.apply_eigenvectorBasis (n := d) rfl j, smul_smul,
        real_inner_smul_left (e k) _ (y k), real_inner_smul_right (e k) _ _,
        e.orthonormal.2 hj.symm]; ring) (fun h => absurd (Finset.mem_univ k) h),
      map_smul, hS.apply_eigenvectorBasis (n := d) rfl k, smul_smul,
      real_inner_smul_left (e k) _ (y k), real_inner_smul_right (e k) _ _,
      real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow]; dsimp only [μ]; simp only [RCLike.ofReal_real_eq_id, id_eq]; ring
  have hProd : (fun y : Fin d → ℝ => Real.exp (-(β / 2) * inner ℝ (eqv y) (freeOp1 L (eqv y)))) =
      fun y => ∏ k : Fin d, Real.exp (-((β * μ k) / 2) * (y k) ^ 2) := funext fun y => by
    rw [hQuad y, ← Real.exp_sum, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  have hInt1 : ∀ k : Fin d, Integrable (fun t : ℝ => Real.exp (-((β * μ k) / 2) * t ^ 2)) volume := fun k =>
    integrable_exp_neg_mul_sq (by have := hμPos k; positivity)
  have hIntProd : Integrable (fun y : Fin d → ℝ => ∏ k : Fin d, Real.exp (-((β * μ k) / 2) * (y k) ^ 2)) volume :=
    Integrable.fintype_prod hInt1
  refine ⟨(hMP.integrable_comp_emb eqv.measurableEmbedding).mp
    (show Integrable (fun y : Fin d → ℝ => Real.exp (-(β / 2) * inner ℝ (eqv y) (freeOp1 L (eqv y)))) volume by
      rw [hProd]; exact hIntProd), ?_⟩
  rw [← hMP.integral_comp', hProd, integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d => ℝ)
    (fun k t => Real.exp (-((β * μ k) / 2) * t ^ 2))]
  refine Finset.prod_pos fun k _ => ?_
  rw [integral_gaussian ((β * μ k) / 2)]; exact Real.sqrt_pos.mpr (by have := hμPos k; positivity)

end GaussianRatio

/-! ### 2. Exact `2π`-Shift Tiling on `U(1)^ι` & `Free1 L` Isometry -/

section PiTiling

private lemma measurable_lift1 : Measurable (fun u : U1 => (AddCircle.equivIco (2 * Real.pi) 0 u : ℝ)) :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable

private lemma map_lift_pi_u1 {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measure.map (fun (A : ι → U1) (i : ι) => (AddCircle.equivIco (2 * Real.pi) 0 (A i) : ℝ))
      (Measure.pi fun _ : ι => u1HaarMeasure) =
      (ENNReal.ofReal (1 / (2 * Real.pi)) ^ Fintype.card ι) •
        volume.restrict (Set.univ.pi fun _ : ι => Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  let lift1 : U1 → ℝ := fun u => (AddCircle.equivIco (2 * Real.pi) 0 u : ℝ)
  let μIco : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))
  have hMap1 : Measure.map lift1 u1HaarMeasure = ENNReal.ofReal (1 / (2 * Real.pi)) • μIco := by
    have hMPmk := AddCircle.measurePreserving_mk (2 * Real.pi) 0
    have hVolU1 : (volume : Measure U1) Set.univ = ENNReal.ofReal (2 * Real.pi) := by
      rw [← hMPmk.map_eq, Measure.map_apply AddCircle.measurable_mk' MeasurableSet.univ,
        Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, add_sub_cancel_left]
    have hHaar : u1HaarMeasure = (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure U1) := by
      rw [u1HaarMeasure, AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top, one_smul]
    rw [hHaar, Measure.map_smul, ← ENNReal.ofReal_inv_of_pos (by positivity), ← one_div]; congr 1
    rw [← hMPmk.map_eq, Measure.map_map measurable_lift1 AddCircle.measurable_mk']
    have hAe : (lift1 ∘ (QuotientAddGroup.mk : ℝ → U1)) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (0 + 2 * Real.pi))] id := by
      change ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) (0 + 2 * Real.pi)), (lift1 ∘ (QuotientAddGroup.mk : ℝ → U1)) x = id x
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (2 * Real.pi))] with x hx hxIoc
      have hxIco : x ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := ⟨hxIoc.1.le, lt_of_le_of_ne hxIoc.2 (by simpa using hx)⟩
      dsimp only [Function.comp_apply, lift1, id_eq]
      exact congrArg Subtype.val (AddCircle.equivIco_coe_eq hxIco)
    rw [Measure.map_congr hAe, Measure.map_id, zero_add]
    exact Measure.restrict_congr_set Ico_ae_eq_Ioc.symm
  have hPi1 : Measure.map (fun (A : ι → U1) (i : ι) => lift1 (A i)) (Measure.pi fun _ : ι => u1HaarMeasure) =
      Measure.pi fun _ : ι => Measure.map lift1 u1HaarMeasure := by
    symm; refine Measure.pi_eq fun s hs => ?_
    have hLiftMeas : Measurable (fun (A : ι → U1) (i : ι) => lift1 (A i)) :=
      measurable_pi_lambda _ fun i => measurable_lift1.comp (measurable_pi_apply i)
    rw [Measure.map_apply hLiftMeas (MeasurableSet.univ_pi hs)]
    have hPre : (fun (A : ι → U1) (i : ι) => lift1 (A i)) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => lift1 ⁻¹' s i := by ext A; simp
    rw [hPre, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ => (Measure.map_apply measurable_lift1 (hs i)).symm
  rw [hPi1]; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  have hInter : Set.univ.pi s ∩ Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) (2 * Real.pi)) =
      Set.univ.pi fun i => s i ∩ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    ext x; simp; exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [hInter, show (volume : Measure (ι → ℝ)) = Measure.pi (fun _ : ι => (volume : Measure ℝ)) from rfl,
    Measure.pi_pi, show ENNReal.ofReal (1 / (2 * Real.pi)) ^ Fintype.card ι =
      ∏ _i : ι, ENNReal.ofReal (1 / (2 * Real.pi)) by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [hMap1, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hs i)]

private def tilingCell {ι : Type*} (g : ι → ℤ) : Set (ι → ℝ) :=
  Set.univ.pi fun i => Set.Ico (2 * Real.pi * (g i : ℝ)) (2 * Real.pi * ((g i : ℝ) + 1))

private lemma measurableSet_tilingCell {ι : Type*} [Fintype ι] (g : ι → ℤ) :
    MeasurableSet (tilingCell g) := MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma pairwise_disjoint_tilingCell {ι : Type*} :
    Pairwise (fun g₁ g₂ : ι → ℤ => Disjoint (tilingCell g₁) (tilingCell g₂)) := fun g₁ g₂ hne => by
  obtain ⟨i, hi⟩ : ∃ i, g₁ i ≠ g₂ i := by by_contra h; push Not at h; exact hne (funext h)
  refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
  have h1 := hx1 i (Set.mem_univ i); have h2 := hx2 i (Set.mem_univ i)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hZ1 : g₁ i < g₂ i + 1 := by exact_mod_cast (show (g₁ i : ℝ) < (g₂ i : ℝ) + 1 by nlinarith [h1.1, h2.2])
  have hZ2 : g₂ i < g₁ i + 1 := by exact_mod_cast (show (g₂ i : ℝ) < (g₁ i : ℝ) + 1 by nlinarith [h2.1, h1.2])
  omega

private lemma iUnion_tilingCell {ι : Type*} : (⋃ g : ι → ℤ, tilingCell g) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, tilingCell, Set.mem_pi, Set.mem_Ico]
  refine ⟨fun i => ⌊x i / (2 * Real.pi)⌋, fun i _ => ?_⟩
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  exact ⟨by rw [mul_comm]; exact (le_div_iff₀ h2pi).mp (Int.floor_le _),
    by rw [mul_comm]; exact (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)⟩

private lemma preimage_addRight_tilingCell {ι : Type*} (g : ι → ℤ) :
    (fun x : ι → ℝ => x + fun i => 2 * Real.pi * (g i : ℝ)) ⁻¹' tilingCell g =
      Set.univ.pi fun _ : ι => Set.Ico (0 : ℝ) (2 * Real.pi) := by
  ext x; simp only [Set.mem_preimage, tilingCell, Set.mem_univ_pi, Set.mem_Ico, Pi.add_apply]
  exact forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- Exact `lintegral` `2π`-tiling on `ι → U1`. -/
lemma lintegral_pi_u1_tsum_enorm_eq_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ℂ) (hFCont : Continuous F) :
    (∫⁻ A : ι → U1, (∑' g : ι → ℤ, ‖F (fun i => ((AddCircle.equivIco (2 * Real.pi) 0 (A i) : ℝ) + 2 * Real.pi * (g i : ℝ)))‖ₑ)
        ∂(Measure.pi fun _ : ι => u1HaarMeasure)) =
      (ENNReal.ofReal (1 / (2 * Real.pi)) ^ Fintype.card ι) * ∫⁻ x : ι → ℝ, ‖F x‖ₑ := by
  let μPi : Measure (ι → U1) := Measure.pi fun _ : ι => u1HaarMeasure
  let lift : (ι → U1) → (ι → ℝ) := fun A i => (AddCircle.equivIco (2 * Real.pi) 0 (A i) : ℝ)
  have hLiftMeas : Measurable lift := measurable_pi_lambda _ fun i => measurable_lift1.comp (measurable_pi_apply i)
  have hMeasG : ∀ g : ι → ℤ, AEMeasurable (fun A : ι → U1 => ‖F (fun i => lift A i + 2 * Real.pi * (g i : ℝ))‖ₑ) μPi := fun g =>
    ((hFCont.comp (continuous_pi fun i => (continuous_apply i).add continuous_const)).enorm.measurable.comp hLiftMeas).aemeasurable
  rw [lintegral_tsum hMeasG]
  have hLint : ∀ g : ι → ℤ,
      (∫⁻ A : ι → U1, ‖F (fun i => lift A i + 2 * Real.pi * (g i : ℝ))‖ₑ ∂μPi) =
      (ENNReal.ofReal (1 / (2 * Real.pi)) ^ Fintype.card ι) * ∫⁻ x in tilingCell g, ‖F x‖ₑ := fun g => by
    let Fg : (ι → ℝ) → ℂ := fun x => F (fun i => x i + 2 * Real.pi * (g i : ℝ))
    have hFgCont : Continuous Fg := hFCont.comp (continuous_pi fun i => (continuous_apply i).add continuous_const)
    rw [show (∫⁻ A : ι → U1, ‖Fg (lift A)‖ₑ ∂μPi) = ∫⁻ x : ι → ℝ, ‖Fg x‖ₑ ∂(Measure.map lift μPi) from
      (lintegral_map hFgCont.enorm.measurable hLiftMeas).symm,
      map_lift_pi_u1, lintegral_smul_measure, smul_eq_mul]; congr 1
    let shiftG := MeasurableEquiv.addRight (fun i : ι => 2 * Real.pi * (g i : ℝ))
    have hMP := measurePreserving_add_right (volume : Measure (ι → ℝ)) (fun i : ι => 2 * Real.pi * (g i : ℝ))
    rw [← hMP.setLIntegral_comp_preimage_emb shiftG.measurableEmbedding (fun x => ‖F x‖ₑ) (tilingCell g),
      preimage_addRight_tilingCell g]; rfl
  simp_rw [hLint]; rw [ENNReal.tsum_mul_left, ← lintegral_iUnion measurableSet_tilingCell pairwise_disjoint_tilingCell,
    iUnion_tilingCell, Measure.restrict_univ]

/-- Exact Bochner integral `2π`-tiling on `ι → U1`. -/
lemma integral_pi_u1_tsum_eq_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ℂ) (hFCont : Continuous F) (hFInt : Integrable F volume) :
    (∫ A : ι → U1, (∑' g : ι → ℤ, F (fun i => ((AddCircle.equivIco (2 * Real.pi) 0 (A i) : ℝ) + 2 * Real.pi * (g i : ℝ))))
        ∂(Measure.pi fun _ : ι => u1HaarMeasure)) =
      ((1 / (2 * Real.pi)) ^ Fintype.card ι : ℝ) • ∫ x : ι → ℝ, F x := by
  let μPi : Measure (ι → U1) := Measure.pi fun _ : ι => u1HaarMeasure
  let lift : (ι → U1) → (ι → ℝ) := fun A i => (AddCircle.equivIco (2 * Real.pi) 0 (A i) : ℝ)
  have hLiftMeas : Measurable lift := measurable_pi_lambda _ fun i => measurable_lift1.comp (measurable_pi_apply i)
  have hMeasG : ∀ g : ι → ℤ, AEMeasurable (fun A : ι → U1 => ‖F (fun i => lift A i + 2 * Real.pi * (g i : ℝ))‖ₑ) μPi := fun g =>
    ((hFCont.comp (continuous_pi fun i => (continuous_apply i).add continuous_const)).enorm.measurable.comp hLiftMeas).aemeasurable
  have hSumTop : (∑' g : ι → ℤ, ∫⁻ A : ι → U1, ‖F (fun i => lift A i + 2 * Real.pi * (g i : ℝ))‖ₑ ∂μPi) ≠ ⊤ := by
    rw [← lintegral_tsum hMeasG, lintegral_pi_u1_tsum_enorm_eq_volume F hFCont]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hFInt.2.ne
  have hAESM : ∀ g : ι → ℤ, AEStronglyMeasurable (fun A : ι → U1 => F (fun i => lift A i + 2 * Real.pi * (g i : ℝ))) μPi := fun g =>
    ((hFCont.comp (continuous_pi fun i => (continuous_apply i).add continuous_const)).measurable.comp hLiftMeas).aestronglyMeasurable
  rw [integral_tsum hAESM hSumTop]
  have hOneCell : ∀ g : ι → ℤ,
      (∫ A : ι → U1, F (fun i => lift A i + 2 * Real.pi * (g i : ℝ)) ∂μPi) =
      ((1 / (2 * Real.pi)) ^ Fintype.card ι : ℝ) • ∫ x in tilingCell g, F x := fun g => by
    let Fg : (ι → ℝ) → ℂ := fun x => F (fun i => x i + 2 * Real.pi * (g i : ℝ))
    have hFgCont : Continuous Fg := hFCont.comp (continuous_pi fun i => (continuous_apply i).add continuous_const)
    rw [show (∫ A : ι → U1, Fg (lift A) ∂μPi) = ∫ x : ι → ℝ, Fg x ∂(Measure.map lift μPi) from
      (integral_map hLiftMeas.aemeasurable hFgCont.aestronglyMeasurable).symm,
      map_lift_pi_u1, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]; congr 1
    let shiftG := MeasurableEquiv.addRight (fun i : ι => 2 * Real.pi * (g i : ℝ))
    have hMP := measurePreserving_add_right (volume : Measure (ι → ℝ)) (fun i : ι => 2 * Real.pi * (g i : ℝ))
    rw [← hMP.setIntegral_preimage_emb shiftG.measurableEmbedding F (tilingCell g), preimage_addRight_tilingCell g]; rfl
  simp_rw [hOneCell]; rw [tsum_const_smul'' ((1 / (2 * Real.pi)) ^ Fintype.card ι : ℝ),
    ← setIntegral_univ, ← iUnion_tilingCell, integral_iUnion measurableSet_tilingCell pairwise_disjoint_tilingCell hFInt.integrableOn]

/-- Linear isometry `EuclideanSpace ℝ {e // ¬ isTreeEdge e} ≃ₗᵢ[ℝ] Free1 L`. -/
def free1LinearIsometry (L : Fin 4 → ℕ) :
    EuclideanSpace ℝ { e : BoxCell L 1 // ¬ isTreeEdge e } ≃ₗᵢ[ℝ] Free1 L where
  toFun x := ⟨WithLp.toLp 2 (fun e => if h : isTreeEdge e then 0 else x.ofLp ⟨e, h⟩), fun e he => by simp [he]⟩
  invFun A := WithLp.toLp 2 (fun e => A.1.ofLp e.1)
  left_inv x := by ext ⟨e, he⟩; simp [he]
  right_inv A := Subtype.ext (by ext e; by_cases he : isTreeEdge e; (simp [he, A.2 e he]); simp [he])
  map_add' x y := Subtype.ext (by ext e; by_cases he : isTreeEdge e <;> simp [he])
  map_smul' r x := Subtype.ext (by ext e; by_cases he : isTreeEdge e <;> simp [he])
  norm_map' x := by
    have hSq : ‖(⟨WithLp.toLp 2 (fun e => if h : isTreeEdge e then 0 else x.ofLp ⟨e, h⟩), fun e he => by simp [he]⟩ : Free1 L)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_free1_eq_bDot]
      change ∑ e : BoxCell L 1, (if h : isTreeEdge e then 0 else x.ofLp ⟨e, h⟩) * (if h : isTreeEdge e then 0 else x.ofLp ⟨e, h⟩) =
        ∑ e : { e : BoxCell L 1 // ¬ isTreeEdge e }, x.ofLp e * x.ofLp e
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : BoxCell L 1 => isTreeEdge e)]
      have hT0 : ∑ e ∈ Finset.univ.filter (fun e : BoxCell L 1 => isTreeEdge e),
          (if h : isTreeEdge e then 0 else x.ofLp ⟨e, h⟩) * (if h : isTreeEdge e then 0 else x.ofLp ⟨e, h⟩) = 0 :=
        Finset.sum_eq_zero fun e he => by simp [(Finset.mem_filter.mp he).2]
      rw [hT0, zero_add]
      refine Finset.sum_bij (fun e he => (⟨e, (Finset.mem_filter.mp he).2⟩ : { e : BoxCell L 1 // ¬ isTreeEdge e }))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
        (fun e he => by simp [(Finset.mem_filter.mp he).2])
    change ‖(⟨WithLp.toLp 2 (fun e => if h : isTreeEdge e then 0 else x.ofLp ⟨e, h⟩), fun e he => by simp [he]⟩ : Free1 L)‖ = ‖x‖
    nlinarith [norm_nonneg x, norm_nonneg (⟨WithLp.toLp 2 (fun e => if h : isTreeEdge e then 0 else x.ofLp ⟨e, h⟩), fun e he => by simp [he]⟩ : Free1 L)]

/-- Measure-preserving linear isometry equivalence `({e // ¬ isTreeEdge e} → ℝ) ≃ᵐ Free1 L`. -/
def free1MeasEquiv (L : Fin 4 → ℕ) : ({ e : BoxCell L 1 // ¬ isTreeEdge e } → ℝ) ≃ᵐ Free1 L :=
  (MeasurableEquiv.toLp 2 ({ e : BoxCell L 1 // ¬ isTreeEdge e } → ℝ)).trans
    (free1LinearIsometry L).toHomeomorph.toMeasurableEquiv

lemma measurePreserving_free1MeasEquiv (L : Fin 4 → ℕ) :
    MeasurePreserving (free1MeasEquiv L) volume volume :=
  (free1LinearIsometry L).measurePreserving.comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp { e : BoxCell L 1 // ¬ isTreeEdge e }).symm

end PiTiling

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
