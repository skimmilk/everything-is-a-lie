/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CFourier
import SymmetryPhysics.Spacetime.Wigner.FullExhaustiveness
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Borel-Subgroup Irreducibility on Weighted `L²(ℂ)` & `SL(2, ℂ)` Principal-Series Irreducibility

Proves that any closed subspace of `L²(ℂ, w dξ)` (for a positive measurable weight `w` with
`e^{-π |ξ|²} ∈ L²(w dξ)`) invariant under Fourier phase multiplications `fourierPhase2D b` and
complex dilations `ξ ↦ star a ^ 2 * ξ` (`a ≠ 0`) is either `⊥` or `⊤`. Immediately implies
topological irreducibility of `sl2cPrincipalSeriesRep ν m` and `wignerZeroPrincipalSeriesRep ν m`
for all `(ν : ℝ, m : ℤ)`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory SchwartzMap FourierTransform
open scoped Matrix InnerProductSpace RealInnerProductSpace ENNReal Topology FourierTransform
noncomputable section

/-! ### Section 2: Weighted Borel-Subgroup Irreducibility & Principal-Series Irreducibility -/

private lemma mulBoundedLp_tendsto_of_dominated {μ : Measure ℂ} {φs : ℕ → ℂ → ℂ} {φ : ℂ → ℂ}
    (hφs : ∀ k, Measurable (φs k)) (hφ : Measurable φ) {C : ℝ} (hCs : ∀ k z, ‖φs k z‖ ≤ C)
    (hC : ∀ z, ‖φ z‖ ≤ C) (hlim : ∀ z, Filter.Tendsto (fun k => φs k z) Filter.atTop (nhds (φ z)))
    (ψ : Lp ℂ 2 μ) :
    Filter.Tendsto (fun k => mulBoundedLp (μ := μ) (φs k) (hφs k) ⟨C, hCs k⟩ ψ) Filter.atTop
      (nhds (mulBoundedLp (μ := μ) φ hφ ⟨C, hC⟩ ψ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let F : ℕ → ℂ → ℝ := fun k z => ‖(φs k z - φ z) * ψ z‖ ^ 2
  have hnorm_sq (k : ℕ) : ‖mulBoundedLp (μ := μ) (φs k) (hφs k) ⟨C, hCs k⟩ ψ -
      mulBoundedLp (μ := μ) φ hφ ⟨C, hC⟩ ψ‖ ^ 2 = ∫ z, F k z ∂μ := by
    let δ := mulBoundedLp (μ := μ) (φs k) (hφs k) ⟨C, hCs k⟩ ψ - mulBoundedLp (μ := μ) φ hφ ⟨C, hC⟩ ψ
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ)
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi
    rw [show ‖δ‖ ^ 2 = ∫ z, ‖δ z‖ ^ 2 ∂μ by simpa only [inner_self_eq_norm_sq] using hi]
    exact integral_congr_ae (by
      filter_upwards [Lp.coeFn_sub (mulBoundedLp (μ := μ) (φs k) (hφs k) ⟨C, hCs k⟩ ψ)
        (mulBoundedLp (μ := μ) φ hφ ⟨C, hC⟩ ψ),
        mulBoundedLp_coeFn (φs k) (hφs k) ⟨C, hCs k⟩ ψ,
        mulBoundedLp_coeFn φ hφ ⟨C, hC⟩ ψ]
        with z hs h1 h2; simp only [δ, F, hs, Pi.sub_apply, h1, h2, sub_mul])
  have htend_sq : Filter.Tendsto (fun k => ‖mulBoundedLp (μ := μ) (φs k) (hφs k) ⟨C, hCs k⟩ ψ -
      mulBoundedLp (μ := μ) φ hφ ⟨C, hC⟩ ψ‖ ^ 2) Filter.atTop (nhds 0) := by
    simp_rw [hnorm_sq]
    have hint_ψ : Integrable (fun z => ‖ψ z‖ ^ 2) μ := by
      simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re
    have hlim0 := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => (0 : ℝ)) (fun z => (2 * C) ^ 2 * ‖ψ z‖ ^ 2)
      (fun k => ((((hφs k).sub hφ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ)).norm).pow 2)
      (hint_ψ.const_mul _)
      (fun k => ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hCs k z, hC z])) 2) (sq_nonneg _))
      (ae_of_all _ fun z => by
        have h0 : (‖φ z - φ z‖ * ‖ψ z‖) ^ 2 = 0 := by simp
        have ht : Filter.Tendsto (fun k => ‖(φs k z - φ z) * ψ z‖ ^ 2) Filter.atTop (nhds (‖(φ z - φ z) * ψ z‖ ^ 2)) :=
          (((hlim z).sub tendsto_const_nhds).mul tendsto_const_nhds).norm.pow 2
        simpa [F, norm_mul, h0] using ht)
    simpa only [integral_zero] using hlim0
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq

private lemma comm_mul_hasCompactSupport_2d {μ : Measure ℂ} (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ (b : ℂ) (ψ : Lp ℂ 2 μ),
      T (mulUnitaryLp (fourierPhase2D b) (measurable_fourierPhase2D b) (ae_of_all _ (norm_fourierPhase2D b)) ψ) =
        mulUnitaryLp (fourierPhase2D b) (measurable_fourierPhase2D b) (ae_of_all _ (norm_fourierPhase2D b)) (T ψ))
    {h : ℂ → ℂ} (hh_c : Continuous h) (hh_s : HasCompactSupport h) (hb : ∃ C : ℝ, ∀ z, ‖h z‖ ≤ C) (ψ : Lp ℂ 2 μ) :
    T (mulBoundedLp (μ := μ) h hh_c.measurable hb ψ) = mulBoundedLp (μ := μ) h hh_c.measurable hb (T ψ) := by
  have hT_torus (N : ℕ) (f : C(Fin 2 → Circle, ℂ)) (χ : Lp ℂ 2 μ) :
      let ev : ℂ → ℂ := fun z => f ![Circle.exp ((Real.pi / (N : ℝ)) * z.re), Circle.exp ((Real.pi / (N : ℝ)) * z.im)]
      let hm : Measurable ev := (f.continuous.comp (continuous_pi fun i => by
        fin_cases i <;> [exact Circle.exp.continuous.comp (continuous_const.mul Complex.continuous_re);
          exact Circle.exp.continuous.comp (continuous_const.mul Complex.continuous_im)])).measurable
      let hbf : ∃ C : ℝ, ∀ z, ‖ev z‖ ≤ C := ⟨‖f‖, fun z => ContinuousMap.norm_coe_le_norm f _⟩
      T (mulBoundedLp (μ := μ) ev hm hbf χ) = mulBoundedLp (μ := μ) ev hm hbf (T χ) := by
    let ev (g : C(Fin 2 → Circle, ℂ)) : ℂ → ℂ :=
      fun z => g ![Circle.exp ((Real.pi / (N : ℝ)) * z.re), Circle.exp ((Real.pi / (N : ℝ)) * z.im)]
    have hm (g : C(Fin 2 → Circle, ℂ)) : Measurable (ev g) :=
      (g.continuous.comp (continuous_pi fun i => by
        fin_cases i <;> [exact Circle.exp.continuous.comp (continuous_const.mul Complex.continuous_re);
          exact Circle.exp.continuous.comp (continuous_const.mul Complex.continuous_im)])).measurable
    have hbg (g : C(Fin 2 → Circle, ℂ)) : ∃ C : ℝ, ∀ z, ‖ev g z‖ ≤ C := ⟨‖g‖, fun z => ContinuousMap.norm_coe_le_norm g _⟩
    let P (g : C(Fin 2 → Circle, ℂ)) : Prop := ∀ ξ : Lp ℂ 2 μ,
      T (mulBoundedLp (μ := μ) (ev g) (hm g) (hbg g) ξ) = mulBoundedLp (μ := μ) (ev g) (hm g) (hbg g) (T ξ)
    have hP_mul {g₁ g₂} (h1 : P g₁) (h2 : P g₂) : P (g₁ * g₂) := fun ξ => by
      have hm12 (ζ : Lp ℂ 2 μ) : mulBoundedLp (μ := μ) (ev (g₁ * g₂)) (hm _) (hbg _) ζ =
          mulBoundedLp (μ := μ) (ev g₁) (hm g₁) (hbg g₁) (mulBoundedLp (μ := μ) (ev g₂) (hm g₂) (hbg g₂) ζ) :=
        Lp.ext (by filter_upwards [mulBoundedLp_coeFn (ev (g₁ * g₂)) _ _ ζ, mulBoundedLp_coeFn (ev g₁) _ _ _, mulBoundedLp_coeFn (ev g₂) _ _ ζ] with z h0 h1' h2'; rw [h0, h1', h2']; simp [ev, mul_assoc])
      rw [hm12, hm12, h1, h2]
    have hP_add {g₁ g₂} (h1 : P g₁) (h2 : P g₂) : P (g₁ + g₂) := fun ξ => by
      have ha12 (ζ : Lp ℂ 2 μ) : mulBoundedLp (μ := μ) (ev (g₁ + g₂)) (hm _) (hbg _) ζ =
          mulBoundedLp (μ := μ) (ev g₁) (hm g₁) (hbg g₁) ζ + mulBoundedLp (μ := μ) (ev g₂) (hm g₂) (hbg g₂) ζ :=
        Lp.ext (by filter_upwards [mulBoundedLp_coeFn (ev (g₁ + g₂)) _ _ ζ, mulBoundedLp_coeFn (ev g₁) _ _ ζ, mulBoundedLp_coeFn (ev g₂) _ _ ζ, Lp.coeFn_add (mulBoundedLp (μ := μ) (ev g₁) _ _ ζ) (mulBoundedLp (μ := μ) (ev g₂) _ _ ζ)] with z h0 h1' h2' ha; rw [h0, ha, Pi.add_apply, h1', h2']; simp [ev, add_mul])
      rw [ha12, ha12, map_add, h1, h2]
    have hP_const (c : ℂ) : P (algebraMap ℂ C(Fin 2 → Circle, ℂ) c) := fun ξ => by
      have hc (ζ : Lp ℂ 2 μ) : mulBoundedLp (μ := μ) (ev (algebraMap ℂ _ c)) (hm _) (hbg _) ζ = c • ζ :=
        Lp.ext (by filter_upwards [mulBoundedLp_coeFn (ev (algebraMap ℂ _ c)) _ _ ζ, Lp.coeFn_smul c ζ] with z h1 h2; rw [h1, h2, Pi.smul_apply]; rfl)
      rw [hc, hc, map_smul]
    let A : StarSubalgebra ℂ C(Fin 2 → Circle, ℂ) :=
      { carrier := {g | P g ∧ P (star g)}
        mul_mem' := fun h1 h2 => ⟨hP_mul h1.1 h2.1, by rw [star_mul]; exact hP_mul h2.2 h1.2⟩
        add_mem' := fun h1 h2 => ⟨hP_add h1.1 h2.1, by rw [star_add]; exact hP_add h1.2 h2.2⟩
        algebraMap_mem' := fun c => ⟨hP_const c, by rw [show star (algebraMap ℂ C(Fin 2 → Circle, ℂ) c) = algebraMap ℂ _ (star c) by ext u; rfl]; exact hP_const (star c)⟩
        star_mem' := fun hg => ⟨hg.2, by simpa using hg.1⟩ }
    let coord (i : Fin 2) : C(Fin 2 → Circle, ℂ) := ⟨fun u => (u i : ℂ), continuous_subtype_val.comp (continuous_apply i)⟩
    have hcoord_mem (i : Fin 2) : coord i ∈ A := by
      have haux (s : ℝ) (g : C(Fin 2 → Circle, ℂ)) (hg : ∀ u : Fin 2 → ℝ, g ![Circle.exp (u 0), Circle.exp (u 1)] = Complex.exp (I * ((s * u i : ℝ) : ℂ))) : P g := fun ξ => by
        let b : ℂ := match i with | ⟨0, _⟩ => ⟨-s / (2 * (N : ℝ)), 0⟩ | ⟨1, _⟩ => ⟨0, -s / (2 * (N : ℝ))⟩
        have hph (z : ℂ) : ev g z = fourierPhase2D b z := by
          have h1 := hg ![(Real.pi / (N : ℝ)) * z.re, (Real.pi / (N : ℝ)) * z.im]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
          simp only [ev, fourierPhase2D, real_inner_complex_eq]
          fin_cases i
          · rw [h1]; simp only [b, zero_mul, add_zero]; congr 1; push_cast; ring
          · rw [h1]; simp only [b, zero_mul, zero_add]; congr 1; push_cast; ring
        have heq (ζ : Lp ℂ 2 μ) : mulBoundedLp (μ := μ) (ev g) (hm g) (hbg g) ζ =
            mulUnitaryLp (fourierPhase2D b) (measurable_fourierPhase2D b) (ae_of_all _ (norm_fourierPhase2D b)) ζ :=
          Lp.ext (by filter_upwards [mulBoundedLp_coeFn (ev g) _ _ ζ, mulUnitaryLp_coeFn _ _ _ ζ] with z h1 h2; rw [h1, h2, hph])
        rw [heq, heq, hT b ξ]
      exact ⟨haux 1 (coord i) fun u => by fin_cases i <;> simp [coord, Circle.coe_exp, mul_comm],
        haux (-1) (star (coord i)) fun u => by
          fin_cases i <;> (change star (Circle.exp _ : ℂ) = _; rw [Circle.coe_exp, Complex.star_def, ← Complex.exp_conj]; congr 1; simp [mul_comm])⟩
    have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A fun u v huv => by
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, u i ≠ v i := by by_contra h'; push Not at h'; exact huv (funext h')
      exact ⟨coord i, ⟨coord i, hcoord_mem i, rfl⟩, fun h' => hi (Subtype.ext h')⟩
    have hcl : IsClosed (A : Set C(Fin 2 → Circle, ℂ)) := by
      have hcont (ξ : Lp ℂ 2 μ) : Continuous fun g : C(Fin 2 → Circle, ℂ) => mulBoundedLp (μ := μ) (ev g) (hm g) (hbg g) ξ :=
        continuous_iff_continuousAt.mpr fun g₀ => Metric.continuousAt_iff.mpr fun ε hε => ⟨ε / (‖ξ‖ + 1), by positivity, fun g hg => by
          rw [dist_eq_norm] at hg ⊢
          rw [show mulBoundedLp (μ := μ) (ev g) (hm g) (hbg g) ξ - mulBoundedLp (μ := μ) (ev g₀) (hm g₀) (hbg g₀) ξ =
            mulBoundedLp (μ := μ) (ev (g - g₀)) (hm (g - g₀)) (hbg (g - g₀)) ξ from Lp.ext (by
              filter_upwards [Lp.coeFn_sub (mulBoundedLp (μ := μ) (ev g) _ _ ξ) (mulBoundedLp (μ := μ) (ev g₀) _ _ ξ),
                mulBoundedLp_coeFn (ev g) _ _ ξ, mulBoundedLp_coeFn (ev g₀) _ _ ξ, mulBoundedLp_coeFn (ev (g - g₀)) _ _ ξ]
                with z hs h1 h2 h3; rw [hs, Pi.sub_apply, h1, h2, h3]; simp [ev, sub_mul])]
          exact (mulBoundedLp_norm_le (ev (g - g₀)) (hm (g - g₀)) (fun z => ContinuousMap.norm_coe_le_norm (g - g₀) _) ξ).trans_lt
            ((by nlinarith [norm_nonneg ξ, norm_nonneg (g - g₀)] : ‖g - g₀‖ * ‖ξ‖ < (ε / (‖ξ‖ + 1)) * (‖ξ‖ + 1)).trans_eq (div_mul_cancel₀ ε (by positivity)))⟩
      have hC1 : IsClosed {g : C(Fin 2 → Circle, ℂ) | P g} := by
        rw [show {g : C(Fin 2 → Circle, ℂ) | P g} = ⋂ ξ : Lp ℂ 2 μ, {g | T (mulBoundedLp (μ := μ) (ev g) (hm g) (hbg g) ξ) = mulBoundedLp (μ := μ) (ev g) (hm g) (hbg g) (T ξ)} by ext g; simp [P]]
        exact isClosed_iInter fun ξ => isClosed_eq (T.continuous.comp (hcont ξ)) (hcont (T ξ))
      exact hC1.inter (hC1.preimage continuous_star)
    have hf_cl : f ∈ (A : Set C(Fin 2 → Circle, ℂ)) := by
      rw [← hcl.closure_eq]; change f ∈ (A.topologicalClosure : Set C(Fin 2 → Circle, ℂ)); rw [hdense]; trivial
    exact hf_cl.1 χ
  obtain ⟨M, hM⟩ := hh_s.exists_bound_of_continuous hh_c
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_ball (0 : ℂ) |>.mp hh_s.isBounded
  let N (k : ℕ) : ℕ := ⌈2 * max R 1⌉₊ + k + 1
  have hN_gt (k : ℕ) : 2 * max R 1 < (N k : ℝ) := by have := Nat.le_ceil (2 * max R 1); dsimp only [N]; push_cast; linarith
  have hN_pos (k : ℕ) : (0 : ℝ) < (N k : ℝ) := by linarith [hN_gt k, le_max_right R 1]
  let F (k : ℕ) : (Fin 2 → Circle) → ℂ := fun u => h ⟨((N k : ℝ) / Real.pi) * Complex.arg (u 0 : ℂ), ((N k : ℝ) / Real.pi) * Complex.arg (u 1 : ℂ)⟩
  have hF_cont (k : ℕ) : Continuous (F k) := continuous_iff_continuousAt.mpr fun u₀ => by
    by_cases hneg : ∃ i : Fin 2, (u₀ i : ℂ).re < 0
    · obtain ⟨i, hi⟩ := hneg
      have hopen : IsOpen {u : Fin 2 → Circle | (u i : ℂ).re < 0} := isOpen_lt (Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_apply i))) continuous_const
      refine (continuousAt_const (y := (0 : ℂ))).congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds hi) fun u hu => Eq.symm ?_)
      have harg : Real.pi / 2 < |Complex.arg (u i : ℂ)| := by
        by_contra hle; push Not at hle
        have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩
        rw [Complex.cos_arg (Circle.coe_ne_zero (u i)), Circle.norm_coe, div_one] at hcos; linarith [show (u i : ℂ).re < 0 from hu]
      let z : ℂ := ⟨((N k : ℝ) / Real.pi) * Complex.arg (u 0 : ℂ), ((N k : ℝ) / Real.pi) * Complex.arg (u 1 : ℂ)⟩
      have h1 : (N k : ℝ) / 2 < ‖z‖ := by
        have hlt := mul_lt_mul_of_pos_left harg (div_pos (hN_pos k) Real.pi_pos)
        rw [show (N k : ℝ) / Real.pi * (Real.pi / 2) = (N k : ℝ) / 2 by field_simp [Real.pi_pos.ne']] at hlt
        fin_cases i
        · exact hlt.trans_le ((le_of_eq (by change (N k : ℝ) / Real.pi * |(u 0 : ℂ).arg| = _; rw [abs_mul, abs_of_pos (div_pos (hN_pos k) Real.pi_pos)])).trans (Complex.abs_re_le_norm z))
        · exact hlt.trans_le ((le_of_eq (by change (N k : ℝ) / Real.pi * |(u 1 : ℂ).arg| = _; rw [abs_mul, abs_of_pos (div_pos (hN_pos k) Real.pi_pos)])).trans (Complex.abs_im_le_norm z))
      exact image_eq_zero_of_notMem_tsupport (f := h) fun hm => by
        have hb' : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hm
        linarith [hN_gt k, le_max_left R 1]
    · push Not at hneg
      have hslit (i : Fin 2) : (u₀ i : ℂ) ∈ Complex.slitPlane := by
        by_cases h0 : (u₀ i : ℂ).re = 0
        · right; intro him; have := Circle.norm_coe (u₀ i); rw [Complex.norm_def, Complex.normSq_apply, h0, him] at this; norm_num at this
        · left; exact lt_of_le_of_ne (hneg i) (Ne.symm h0)
      have hc0 : ContinuousAt (fun u : Fin 2 → Circle => ((N k : ℝ) / Real.pi) * Complex.arg (u 0 : ℂ)) u₀ :=
        continuousAt_const.mul ((Complex.continuousAt_arg (hslit 0)).comp
          (f := fun u : Fin 2 → Circle => (u 0 : ℂ))
          (Continuous.continuousAt (continuous_subtype_val.comp (continuous_apply (0 : Fin 2)))))
      have hc1 : ContinuousAt (fun u : Fin 2 → Circle => ((N k : ℝ) / Real.pi) * Complex.arg (u 1 : ℂ)) u₀ :=
        continuousAt_const.mul ((Complex.continuousAt_arg (hslit 1)).comp
          (f := fun u : Fin 2 → Circle => (u 1 : ℂ))
          (Continuous.continuousAt (continuous_subtype_val.comp (continuous_apply (1 : Fin 2)))))
      have hpair : ContinuousAt (fun u : Fin 2 → Circle => (⟨((N k : ℝ) / Real.pi) * Complex.arg (u 0 : ℂ),
          ((N k : ℝ) / Real.pi) * Complex.arg (u 1 : ℂ)⟩ : ℂ)) u₀ := by
        have h1 : ContinuousAt (fun u : Fin 2 → Circle => (((((N k : ℝ) / Real.pi) * Complex.arg (u 0 : ℂ) : ℝ) : ℂ) +
            ((((N k : ℝ) / Real.pi) * Complex.arg (u 1 : ℂ) : ℝ) : ℂ) * I)) u₀ :=
          (Complex.continuous_ofReal.continuousAt.comp hc0).add ((Complex.continuous_ofReal.continuousAt.comp hc1).mul continuousAt_const)
        exact h1.congr (Filter.Eventually.of_forall fun u => by apply Complex.ext <;> simp)
      exact hh_c.continuousAt.comp hpair
  let φs (k : ℕ) (z : ℂ) : ℂ := F k ![Circle.exp ((Real.pi / (N k : ℝ)) * z.re), Circle.exp ((Real.pi / (N k : ℝ)) * z.im)]
  have hφs_m (k : ℕ) : Measurable (φs k) := ((hF_cont k).comp (continuous_pi fun i => by
    fin_cases i <;> [exact Circle.exp.continuous.comp (continuous_const.mul Complex.continuous_re);
      exact Circle.exp.continuous.comp (continuous_const.mul Complex.continuous_im)])).measurable
  have hlim (z : ℂ) : Filter.Tendsto (fun k => φs k z) Filter.atTop (nhds (h z)) := by
    obtain ⟨K, hK⟩ := exists_nat_gt ‖z‖; refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk => ?_
    have harg_eq (r : ℝ) (hr : |r| < (N k : ℝ)) : ((N k : ℝ) / Real.pi) * Complex.arg (Circle.exp ((Real.pi / (N k : ℝ)) * r) : ℂ) = r := by
      have hlt : |(Real.pi / (N k : ℝ)) * r| < Real.pi := by rw [abs_mul, abs_of_pos (div_pos Real.pi_pos (hN_pos k)), div_mul_eq_mul_div, div_lt_iff₀ (hN_pos k)]; nlinarith [Real.pi_pos]
      rw [Circle.arg_exp (abs_lt.mp hlt).1 (abs_lt.mp hlt).2.le]; field_simp [Real.pi_pos.ne', (hN_pos k).ne']
    have hre : |z.re| < (N k : ℝ) := (Complex.abs_re_le_norm z).trans_lt (hK.trans_le (by dsimp only [N]; exact_mod_cast (hk.trans (by omega : k ≤ ⌈2 * max R 1⌉₊ + k + 1))))
    have him : |z.im| < (N k : ℝ) := (Complex.abs_im_le_norm z).trans_lt (hK.trans_le (by dsimp only [N]; exact_mod_cast (hk.trans (by omega : k ≤ ⌈2 * max R 1⌉₊ + k + 1))))
    simp only [φs, F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, harg_eq _ hre, harg_eq _ him]
  rw [mulBoundedLp_congr hh_c.measurable hh_c.measurable hb ⟨M, hM⟩ Filter.EventuallyEq.rfl ψ,
    mulBoundedLp_congr hh_c.measurable hh_c.measurable hb ⟨M, hM⟩ Filter.EventuallyEq.rfl (T ψ)]
  exact tendsto_nhds_unique ((T.continuous.continuousAt.tendsto.comp (mulBoundedLp_tendsto_of_dominated hφs_m hh_c.measurable (fun k z => hM _) hM hlim ψ)).congr fun k =>
    hT_torus (N k) ⟨F k, hF_cont k⟩ ψ) (mulBoundedLp_tendsto_of_dominated hφs_m hh_c.measurable (fun k z => hM _) hM hlim (T ψ))

private lemma ae_const_of_complex_dilation_invariant {φ : ℂ → ℂ} (hφ : Measurable φ)
    (hinv : ∀ (c : ℂ), c ≠ 0 → ∀ᵐ z ∂(volume : Measure ℂ), φ (c * z) = φ z) :
    ∃ v : ℂ, ∀ᵐ z ∂(volume : Measure ℂ), φ z = v := by
  -- Use multiplicative Haar measure `dμ(z) = ‖z‖⁻² dz` (strictly positive on `ℂ \ {0}`, equivalent to `volume`)
  -- and Fubini on `ℂ × ℂ` for the function `(c, z) ↦ φ (c * z) - φ z`:
  have hzero : (volume : Measure ℂ) {0} = 0 := measure_singleton 0
  have hnz_ae : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := by
    rw [ae_iff]; convert hzero using 2; ext z; simp
  have hprod_ae : ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume), φ (p.1 * p.2) = φ p.2 := by
    change ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume), (φ ∘ fun p : ℂ × ℂ => p.1 * p.2) p = (φ ∘ Prod.snd) p
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hφ.comp measurable_mul) (hφ.comp measurable_snd))]
    filter_upwards [hnz_ae] with c hc
    exact hinv c hc
  have hprod_swap : ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume), φ (p.2 * p.1) = φ p.1 :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℂ)) (ν := volume)).quasiMeasurePreserving.ae hprod_ae
  have hae_z : ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ c ∂(volume : Measure ℂ), φ (c * z) = φ z :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hφ.comp (measurable_snd.mul measurable_fst)) (hφ.comp measurable_fst))).mp hprod_swap
  obtain ⟨z₀, hz₀_ne, hz₀⟩ : ∃ z₀ : ℂ, z₀ ≠ 0 ∧ ∀ᵐ c ∂(volume : Measure ℂ), φ (c * z₀) = φ z₀ := by
    have hboth := hnz_ae.and hae_z
    have hne : (volume : Measure ℂ) ≠ 0 := by intro h; have := Metric.measure_ball_pos (volume : Measure ℂ) 0 zero_lt_one; rw [h] at this; simp at this
    have : NeZero (volume : Measure ℂ) := ⟨hne⟩
    exact hboth.exists
  refine ⟨φ z₀, ?_⟩
  have hqmp : Measure.QuasiMeasurePreserving (fun w : ℂ => w * z₀⁻¹) (volume : Measure ℂ) volume := by
    simpa only [mul_comm _ z₀⁻¹] using qmp_complex_mul_left (inv_ne_zero hz₀_ne)
  filter_upwards [hqmp.ae hz₀] with w hw
  simpa [mul_assoc, inv_mul_cancel₀ hz₀_ne] using hw

/-- **Weighted Borel-Subgroup Irreducibility Theorem:** Let `w : ℂ → ℝ` be a measurable weight
that is strictly positive a.e. (`∀ᵐ ξ, 0 < w ξ`), such that `μ := volume.withDensity (ENNReal.ofReal ∘ w)`
is regular (e.g. locally finite) and `g₀(ξ) = e^{-π |ξ|²}` belongs to `Lp ℂ 2 μ`. Then any closed
subspace `K ≤ Lp ℂ 2 μ` invariant under all Fourier phase multiplications `fourierPhase2D b` and
all complex dilations `ξ ↦ star a ^ 2 * ξ` (`a ≠ 0`, with nonzero scalar factors) is `⊥` or `⊤`. -/
theorem borel_weighted_l2_irreducible {μ : Measure ℂ}
    (hvol_ac : (volume : Measure ℂ) ≪ μ) (hμ_ac : μ ≪ volume)
    (hreg : μ.Regular)
    (hg0_mem : MemLp (fun ξ : ℂ => ((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ)) 2 μ)
    (K : Submodule ℂ (Lp ℂ 2 μ))
    (hK_cl : IsClosed (K : Set (Lp ℂ 2 μ)))
    (hK_phase : ∀ (b : ℂ) (ψ : Lp ℂ 2 μ), ψ ∈ K →
      mulUnitaryLp (fourierPhase2D b) (measurable_fourierPhase2D b) (ae_of_all _ (norm_fourierPhase2D b)) ψ ∈ K)
    (hK_dil : ∀ (a : ℂ) (_ha : a ≠ 0), ∃ (D : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (c : ℂ), c ≠ 0 ∧
      (∀ ψ, D ψ =ᵐ[μ] fun ξ => c * ψ (star a ^ 2 * ξ)) ∧
      (∀ ψ ∈ K, D ψ ∈ K) ∧ (∀ ψ ∈ K, D.symm ψ ∈ K)) :
    K = ⊥ ∨ K = ⊤ := by
  have : μ.Regular := hreg
  have : CompleteSpace K := hK_cl.completeSpace_coe
  let P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := K.starProjection
  have hP_mem (ψ : Lp ℂ 2 μ) : P ψ ∈ K := K.starProjection_apply_mem ψ
  have hP_self {ψ : Lp ℂ 2 μ} (hψ : ψ ∈ K) : P ψ = ψ := K.starProjection_eq_self_iff.mpr hψ
  have hP_orth_zero {ψ : Lp ℂ 2 μ} (hψ : ψ ∈ Kᗮ) : P ψ = 0 := K.starProjection_apply_eq_zero_iff.mpr hψ
  have hP_comm_unitary (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (hU : ∀ ψ ∈ K, U ψ ∈ K)
      (hUinv : ∀ ψ ∈ K, U.symm ψ ∈ K) (ψ : Lp ℂ 2 μ) : P (U ψ) = U (P ψ) := by
    have hK_orth (φ : Lp ℂ 2 μ) (hφ : φ ∈ Kᗮ) : U φ ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      have h0 := hφ (U.symm u) (hUinv u hu)
      rw [← U.inner_map_map (U.symm u) φ, U.apply_symm_apply] at h0; exact h0
    have h1 : U ψ = U (P ψ) + U (ψ - P ψ) := by rw [← map_add, add_sub_cancel]
    have h2 : P (U ψ) = P (U (P ψ)) + P (U (ψ - P ψ)) := by rw [h1, map_add]
    rw [h2, hP_self (hU _ (hP_mem ψ)), hP_orth_zero (hK_orth _ (K.sub_starProjection_mem_orthogonal ψ)), add_zero]
  have hP_phase (b : ℂ) (ψ : Lp ℂ 2 μ) :
      P (mulUnitaryLp (fourierPhase2D b) (measurable_fourierPhase2D b) (ae_of_all _ (norm_fourierPhase2D b)) ψ) =
        mulUnitaryLp (fourierPhase2D b) (measurable_fourierPhase2D b) (ae_of_all _ (norm_fourierPhase2D b)) (P ψ) := by
    let U := mulUnitaryLp (μ := μ) (fourierPhase2D b) (measurable_fourierPhase2D b) (ae_of_all _ (norm_fourierPhase2D b))
    let V := mulUnitaryLp (μ := μ) (fourierPhase2D (-b)) (measurable_fourierPhase2D (-b)) (ae_of_all _ (norm_fourierPhase2D (-b)))
    have hUV (χ : Lp ℂ 2 μ) : U (V χ) = χ := Lp.ext <| by
      filter_upwards [mulUnitaryLp_coeFn _ _ _ (V χ), mulUnitaryLp_coeFn _ _ _ χ] with ξ h1 h2
      rw [h1, h2, ← mul_assoc, fourierPhase2D, fourierPhase2D, ← Complex.exp_add,
        show (((-2 * Real.pi * ⟪b, ξ⟫_ℝ : ℝ) : ℂ) * I) + (((-2 * Real.pi * ⟪-b, ξ⟫_ℝ : ℝ) : ℂ) * I) = 0 by
          simp [inner_neg_left]; ring, Complex.exp_zero, one_mul]
    have hVU (χ : Lp ℂ 2 μ) : V (U χ) = χ := Lp.ext <| by
      filter_upwards [mulUnitaryLp_coeFn _ _ _ (U χ), mulUnitaryLp_coeFn _ _ _ χ] with ξ h1 h2
      rw [h1, h2, ← mul_assoc, fourierPhase2D, fourierPhase2D, ← Complex.exp_add,
        show (((-2 * Real.pi * ⟪-b, ξ⟫_ℝ : ℝ) : ℂ) * I) + (((-2 * Real.pi * ⟪b, ξ⟫_ℝ : ℝ) : ℂ) * I) = 0 by
          simp [inner_neg_left]; ring, Complex.exp_zero, one_mul]
    let Ue : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ := LinearIsometryEquiv.ofLinearIsometry U V.toLinearMap
      (LinearMap.ext fun χ => hUV χ) (LinearMap.ext fun χ => hVU χ)
    exact hP_comm_unitary Ue (hK_phase b) (hK_phase (-b)) ψ
  -- Extract the multiplier `φ = (P g₀) / g₀`:
  let g₀fn : ℂ → ℂ := fun ξ => ((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ)
  let g₀ : Lp ℂ 2 μ := hg0_mem.toLp g₀fn
  have hg₀_ne (ξ : ℂ) : g₀fn ξ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hg₀_cont : Continuous g₀fn := Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
  let φ : ℂ → ℂ := fun ξ => ((P g₀ : ℂ → ℂ) ξ) / g₀fn ξ
  have hφ_meas : Measurable φ := (Lp.stronglyMeasurable (P g₀)).measurable.div hg₀_cont.measurable
  -- For every `f ∈ C_c(ℂ, ℂ)`, `P (f.toLp) =ᵐ[μ] φ * f`:
  have hP_cc (f : ℂ → ℂ) (hf_c : Continuous f) (hf_s : HasCompactSupport f) (hf_m : MemLp f 2 μ) :
      (P (hf_m.toLp f) : ℂ → ℂ) =ᵐ[μ] fun ξ => φ ξ * f ξ := by
    let h : ℂ → ℂ := fun ξ => f ξ / g₀fn ξ
    have hh_c : Continuous h := hf_c.div hg₀_cont hg₀_ne
    have hh_s : HasCompactSupport h := hf_s.mono (fun ξ hξ => by intro h0; apply hξ; simp [h, h0])
    obtain ⟨M, hM⟩ := hh_s.exists_bound_of_continuous hh_c
    have hmul_eq : mulBoundedLp (μ := μ) h hh_c.measurable ⟨M, hM⟩ g₀ = hf_m.toLp f := Lp.ext <| by
      filter_upwards [mulBoundedLp_coeFn h hh_c.measurable ⟨M, hM⟩ g₀, hg0_mem.coeFn_toLp, hf_m.coeFn_toLp] with ξ h1 h2 h3
      rw [h1, h2, h3]; exact div_mul_cancel₀ _ (hg₀_ne ξ)
    have hcomm := comm_mul_hasCompactSupport_2d P hP_phase hh_c hh_s ⟨M, hM⟩ g₀
    rw [hmul_eq] at hcomm
    filter_upwards [hcomm ▸ mulBoundedLp_coeFn h hh_c.measurable ⟨M, hM⟩ (P g₀)] with ξ hξ
    rw [hξ]; dsimp only [h, φ]; field_simp [hg₀_ne ξ]
  -- Extend `P ψ =ᵐ[μ] φ * ψ` to ALL `ψ ∈ Lp ℂ 2 μ` by density of `C_c(ℂ, ℂ)`:
  have hP_mul (ψ : Lp ℂ 2 μ) : (P ψ : ℂ → ℂ) =ᵐ[μ] fun ξ => φ ξ * ψ ξ := by
    have hseq : ∀ n : ℕ, ∃ (f : ℂ → ℂ) (hf_m : MemLp f 2 μ), HasCompactSupport f ∧ Continuous f ∧ ‖ψ - hf_m.toLp f‖ < (1 / ((n : ℝ) + 1)) := fun n => by
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨f, hf_s, hf_d, hf_c, hf_m⟩ := (Lp.memLp ψ).exists_hasCompactSupport_eLpNorm_sub_le (by simp)
        (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
      refine ⟨f, hf_m, hf_s, hf_c, ?_⟩
      have hnorm : ‖ψ - hf_m.toLp f‖ = (eLpNorm ((ψ : ℂ → ℂ) - f) 2 μ).toReal := by
        rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ψ (hf_m.toLp f), hf_m.coeFn_toLp] with z hs hto; rw [hs, Pi.sub_apply, hto]; rfl
      rw [hnorm]; exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hf_d).trans_eq (ENNReal.toReal_ofReal (half_pos hε).le)).trans_lt (half_lt_self hε)
    choose fn hfn_m hfn_s hfn_c hfn_d using hseq
    have htend : Filter.Tendsto (fun n => (hfn_m n).toLp (fn n)) Filter.atTop (nhds ψ) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact (hfn_d n).le) h0
    obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
    obtain ⟨ms, hms_mono, hms_ae⟩ := (tendstoInMeasure_of_tendsto_Lp ((P.continuous.continuousAt.tendsto.comp htend).comp hns_mono.tendsto_atTop)).exists_seq_tendsto_ae
    filter_upwards [hns_ae, hms_ae, ae_all_iff.mpr fun r => hP_cc (fn (ns (ms r))) (hfn_c _) (hfn_s _) (hfn_m _),
      ae_all_iff.mpr fun r => (hfn_m (ns (ms r))).coeFn_toLp] with ξ h1 h2 h3 h4
    exact tendsto_nhds_unique h2 (((continuous_const.mul continuous_id).continuousAt.tendsto.comp (h1.comp hms_mono.tendsto_atTop)).congr fun r => by
      change φ ξ * ((hfn_m (ns (ms r))).toLp (fn (ns (ms r))) : ℂ → ℂ) ξ = (P ((hfn_m (ns (ms r))).toLp (fn (ns (ms r)))) : ℂ → ℂ) ξ
      rw [h4 r, ← h3 r])
  -- Dilation invariance of `φ` a.e. w.r.t. `volume`:
  have hφ_dil (c : ℂ) (hc : c ≠ 0) : ∀ᵐ ξ ∂(volume : Measure ℂ), φ (c * ξ) = φ ξ := by
    obtain ⟨a, ha_eq⟩ : ∃ a : ℂ, star a ^ 2 = c := ⟨star (c ^ (1 / 2 : ℂ)), by
      rw [star_star, sq, ← Complex.cpow_add _ _ hc]; norm_num⟩
    have ha : a ≠ 0 := fun h0 => hc (by rw [← ha_eq, h0]; simp)
    obtain ⟨D, d₀, hd₀, hD_ae, hDK, hDKinv⟩ := hK_dil a ha
    have hPD : P (D g₀) = D (P g₀) := hP_comm_unitary D hDK hDKinv g₀
    have hg0_comp : (fun ξ : ℂ => (g₀ : ℂ → ℂ) (c * ξ)) =ᵐ[μ] fun ξ => g₀fn (c * ξ) :=
      hμ_ac.ae_eq ((qmp_complex_mul_left hc).ae_eq_comp (hvol_ac.ae_eq hg0_mem.coeFn_toLp))
    have hPg0_comp : (fun ξ : ℂ => (P g₀ : ℂ → ℂ) (c * ξ)) =ᵐ[μ] fun ξ => φ (c * ξ) * (g₀ : ℂ → ℂ) (c * ξ) :=
      hμ_ac.ae_eq ((qmp_complex_mul_left hc).ae_eq_comp (hvol_ac.ae_eq (hP_mul g₀)))
    have h1 : (P (D g₀) : ℂ → ℂ) =ᵐ[μ] fun ξ => φ ξ * (d₀ * g₀fn (c * ξ)) := by
      filter_upwards [hP_mul (D g₀), hD_ae g₀, hg0_comp] with ξ hp hd hg
      rw [hp, hd, ha_eq, hg]
    have h2 : (D (P g₀) : ℂ → ℂ) =ᵐ[μ] fun ξ => d₀ * (φ (c * ξ) * g₀fn (c * ξ)) := by
      filter_upwards [hD_ae (P g₀), hPg0_comp, hg0_comp] with ξ hd hp hg
      rw [hd, ha_eq, hp, hg]
    have h3 : (fun ξ => φ ξ * (d₀ * g₀fn (c * ξ))) =ᵐ[μ] fun ξ => d₀ * (φ (c * ξ) * g₀fn (c * ξ)) :=
      h1.symm.trans (by rw [hPD]; exact h2)
    filter_upwards [hvol_ac.ae_eq h3] with ξ hξ
    have hne : d₀ * g₀fn (c * ξ) ≠ 0 := mul_ne_zero hd₀ (hg₀_ne _)
    exact (mul_right_cancel₀ hne (by
      calc φ (c * ξ) * (d₀ * g₀fn (c * ξ)) = d₀ * (φ (c * ξ) * g₀fn (c * ξ)) := by ring
        _ = φ ξ * (d₀ * g₀fn (c * ξ)) := hξ.symm))
  obtain ⟨v, hv⟩ := ae_const_of_complex_dilation_invariant hφ_meas hφ_dil
  have hP_const (ψ : Lp ℂ 2 μ) : P ψ = v • ψ := Lp.ext <| by
    filter_upwards [hP_mul ψ, hμ_ac.ae_eq hv, Lp.coeFn_smul v ψ] with ξ h1 h2 h3
    rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul]
  have hv_idem : v ^ 2 = v := by
    have hPP : P (P g₀) = P g₀ := hP_self (hP_mem g₀)
    rw [hP_const, hP_const, smul_smul, ← pow_two] at hPP
    have hg₀_nz : g₀ ≠ 0 := fun h0 => by
      have hae0 : (g₀ : ℂ → ℂ) =ᵐ[μ] 0 := by rw [h0]; exact Lp.coeFn_zero ℂ 2 μ
      have hae : g₀fn =ᵐ[volume] 0 := hvol_ac.ae_eq (hg0_mem.coeFn_toLp.symm.trans hae0)
      have : (volume : Measure ℂ) ≠ 0 := by intro h; have := Metric.measure_ball_pos (volume : Measure ℂ) 0 zero_lt_one; rw [h] at this; simp at this
      have : NeZero (volume : Measure ℂ) := ⟨this⟩
      obtain ⟨ξ, hξ⟩ := hae.exists; exact hg₀_ne ξ hξ
    exact smul_left_injective ℂ hg₀_nz hPP
  rcases mul_eq_zero.mp (show v * (v - 1) = 0 by linear_combination hv_idem) with hv0 | hv1
  · left; exact eq_bot_iff.mpr fun ψ hψ => by
      have h1 : P ψ = ψ := hP_self hψ
      rw [hP_const, hv0, zero_smul] at h1; exact h1.symm
  · right; exact eq_top_iff.mpr fun ψ _ => by
      have hv_eq : v = 1 := sub_eq_zero.mp hv1
      have h1 : P ψ = ψ := by rw [hP_const, hv_eq, one_smul]
      rw [← h1]; exact hP_mem ψ

private def sl2cPrincipalSeriesEquiv (ν : ℝ) (m : ℤ) (g : SL2C) :
    SL2CPrincipalSeriesL2 ≃ₗᵢ[ℂ] SL2CPrincipalSeriesL2 :=
  LinearIsometryEquiv.ofLinearIsometry
    (sl2cPrincipalSeriesRep ν m g)
    (sl2cPrincipalSeriesRep ν m g⁻¹).toLinearMap
    (LinearMap.ext fun ψ => by
      change (sl2cPrincipalSeriesRep ν m g * sl2cPrincipalSeriesRep ν m g⁻¹) ψ = ψ
      rw [← map_mul, mul_inv_cancel, map_one]; rfl)
    (LinearMap.ext fun ψ => by
      change (sl2cPrincipalSeriesRep ν m g⁻¹ * sl2cPrincipalSeriesRep ν m g) ψ = ψ
      rw [← map_mul, inv_mul_cancel, map_one]; rfl)

private lemma sl2c_gaussian_memLp :
    MemLp (fun ξ : ℂ => ((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ)) 2 volume := by
  refine ⟨(Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  have hint : Integrable (fun ξ : ℂ => Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2)) volume := by
    have h1 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ)
      (b := ((2 * Real.pi : ℝ) : ℂ)) (by simpa using (by positivity : 0 < 2 * Real.pi)) 0 0).re
    refine h1.congr (ae_of_all _ fun ξ => ?_)
    change (Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 0 * (⟪(0 : ℂ), ξ⟫_ℝ : ℂ))).re =
      Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2)
    rw [zero_mul, add_zero, show -((2 * Real.pi : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2 =
        ((-2 * Real.pi * ‖ξ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hcongr : (fun ξ : ℂ => ‖((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ)‖ₑ ^ (2 : ℝ)) =
      fun ξ : ℂ => ENNReal.ofReal (Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2)) := funext fun ξ => by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [ENNReal.toReal_ofNat, hcongr]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp hint.hasFiniteIntegral

private lemma sl2cPrincipalSeriesEquiv_apply (ν : ℝ) (m : ℤ) (g : SL2C) (ψ : SL2CPrincipalSeriesL2) :
    sl2cPrincipalSeriesEquiv ν m g ψ = sl2cPrincipalSeriesRep ν m g ψ := rfl

private lemma sl2cPrincipalSeriesEquiv_symm_apply (ν : ℝ) (m : ℤ) (g : SL2C) (ψ : SL2CPrincipalSeriesL2) :
    (sl2cPrincipalSeriesEquiv ν m g).symm ψ = sl2cPrincipalSeriesRep ν m g⁻¹ ψ := rfl

private def sl2cPrincipalFourierDiag (ν : ℝ) (m : ℤ) {a : ℂ} (ha : a ≠ 0) :
    SL2CPrincipalSeriesL2 ≃ₗᵢ[ℂ] SL2CPrincipalSeriesL2 :=
  (sl2cFourier.symm.trans (sl2cPrincipalSeriesEquiv ν m (diagSL2C a ha))).trans sl2cFourier

private lemma sl2cPrincipalFourierDiag_apply (ν : ℝ) (m : ℤ) {a : ℂ} (ha : a ≠ 0)
    (ψ : SL2CPrincipalSeriesL2) :
    sl2cPrincipalFourierDiag ν m ha ψ =
      sl2cFourier (sl2cPrincipalSeriesRep ν m (diagSL2C a ha) (sl2cFourier.symm ψ)) := by
  simp only [sl2cPrincipalFourierDiag, LinearIsometryEquiv.trans_apply, sl2cPrincipalSeriesEquiv_apply]

private lemma sl2cPrincipalFourierDiag_coeFn (ν : ℝ) (m : ℤ) {a : ℂ} (ha : a ≠ 0)
    (ψ : SL2CPrincipalSeriesL2) :
    ((sl2cPrincipalFourierDiag ν m ha ψ : SL2CPrincipalSeriesL2) : ℂ → ℂ) =ᵐ[volume] fun ξ =>
      (((‖a‖ ^ 2 : ℝ) : ℂ) * Complex.exp (I * ((ν * Real.log ‖a‖ : ℝ) : ℂ)) *
        (a / (‖a‖ : ℂ)) ^ m) * (ψ : ℂ → ℂ) (star a ^ 2 * ξ) := by
  rw [sl2cPrincipalFourierDiag_apply]
  have h := fourier_diagSL2_coeFn ν m ha (sl2cFourier.symm ψ)
  rwa [sl2cFourier.apply_symm_apply] at h

private lemma sl2cPrincipalFourierDiag_symm_apply (ν : ℝ) (m : ℤ) {a : ℂ} (ha : a ≠ 0)
    (ψ : SL2CPrincipalSeriesL2) :
    (sl2cPrincipalFourierDiag ν m ha).symm ψ =
      sl2cFourier (sl2cPrincipalSeriesRep ν m (diagSL2C a ha)⁻¹ (sl2cFourier.symm ψ)) := by
  apply (sl2cPrincipalFourierDiag ν m ha).injective
  rw [LinearIsometryEquiv.apply_symm_apply, sl2cPrincipalFourierDiag_apply, sl2cFourier.symm_apply_apply]
  symm
  change sl2cFourier ((sl2cPrincipalSeriesRep ν m (diagSL2C a ha) *
    sl2cPrincipalSeriesRep ν m (diagSL2C a ha)⁻¹) (sl2cFourier.symm ψ)) = ψ
  rw [← map_mul, mul_inv_cancel, map_one]; exact sl2cFourier.apply_symm_apply ψ

private lemma sl2cPrincipalSeriesL2_nontrivial (ν : ℝ) (m : ℤ) : Nontrivial SL2CPrincipalSeriesL2 := by
  obtain ⟨A, hA⟩ := sl2cPrincipalSeriesRep_nontrivial ν m
  by_contra h; rw [not_nontrivial_iff_subsingleton] at h
  exact hA (LinearIsometry.ext fun ψ => Subsingleton.elim _ _)

private lemma sl2cPrincipal_fourierSub_phase (ν : ℝ) (m : ℤ) (K : Submodule ℂ SL2CPrincipalSeriesL2)
    (hK_inv : ∀ (A : SL2C) (ψ : SL2CPrincipalSeriesL2), ψ ∈ K → sl2cPrincipalSeriesRep ν m A ψ ∈ K)
    (b : ℂ) (ψ : SL2CPrincipalSeriesL2) (hψ : sl2cFourier.symm ψ ∈ K) :
    sl2cFourier.symm (mulUnitaryLp (fourierPhase2D b) (measurable_fourierPhase2D b)
      (ae_of_all _ (norm_fourierPhase2D b)) ψ) ∈ K := by
  have h1 := fourier_upperUnip_eq ν m b (sl2cFourier.symm ψ)
  rw [sl2cFourier.apply_symm_apply] at h1
  rw [← h1, sl2cFourier.symm_apply_apply]; exact hK_inv (upperUnipSL2 b) _ hψ

private lemma sl2cPrincipal_fourierSub_dil (ν : ℝ) (m : ℤ) (K : Submodule ℂ SL2CPrincipalSeriesL2)
    (hK_inv : ∀ (A : SL2C) (ψ : SL2CPrincipalSeriesL2), ψ ∈ K → sl2cPrincipalSeriesRep ν m A ψ ∈ K)
    (a : ℂ) (ha : a ≠ 0) :
    ∃ (D : SL2CPrincipalSeriesL2 ≃ₗᵢ[ℂ] SL2CPrincipalSeriesL2) (c : ℂ), c ≠ 0 ∧
      (∀ ψ, D ψ =ᵐ[volume] fun ξ => c * ψ (star a ^ 2 * ξ)) ∧
      (∀ ψ ∈ K.comap sl2cFourier.symm.toLinearMap, D ψ ∈ K.comap sl2cFourier.symm.toLinearMap) ∧
      (∀ ψ ∈ K.comap sl2cFourier.symm.toLinearMap, D.symm ψ ∈ K.comap sl2cFourier.symm.toLinearMap) :=
  ⟨sl2cPrincipalFourierDiag ν m ha,
    ((‖a‖ ^ 2 : ℝ) : ℂ) * Complex.exp (I * ((ν * Real.log ‖a‖ : ℝ) : ℂ)) * (a / (‖a‖ : ℂ)) ^ m,
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _))
      (zpow_ne_zero m (div_ne_zero ha (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)))),
    sl2cPrincipalFourierDiag_coeFn ν m ha,
    fun ψ hψ => by
      rw [Submodule.mem_comap] at hψ ⊢
      have h1 : sl2cFourier.symm.toLinearMap (sl2cPrincipalFourierDiag ν m ha ψ) =
          sl2cPrincipalSeriesRep ν m (diagSL2C a ha) (sl2cFourier.symm ψ) := by
        change sl2cFourier.symm (sl2cPrincipalFourierDiag ν m ha ψ) = _
        rw [sl2cPrincipalFourierDiag_apply, sl2cFourier.symm_apply_apply]
      rw [h1]; exact hK_inv (diagSL2C a ha) _ hψ,
    fun ψ hψ => by
      rw [Submodule.mem_comap] at hψ ⊢
      have h1 : sl2cFourier.symm.toLinearMap ((sl2cPrincipalFourierDiag ν m ha).symm ψ) =
          sl2cPrincipalSeriesRep ν m (diagSL2C a ha)⁻¹ (sl2cFourier.symm ψ) := by
        change sl2cFourier.symm ((sl2cPrincipalFourierDiag ν m ha).symm ψ) = _
        rw [sl2cPrincipalFourierDiag_symm_apply, sl2cFourier.symm_apply_apply]
      rw [h1]; exact hK_inv (diagSL2C a ha)⁻¹ _ hψ⟩

/-- **Topological Irreducibility of the Full `SL(2, ℂ)` Principal Series** `sl2cPrincipalSeriesRep ν m`
for ALL `(ν : ℝ, m : ℤ)` (proved via Borel-subgroup irreducibility in Fourier space). -/
theorem sl2cPrincipalSeriesRep_isTopologicallyIrreducible (ν : ℝ) (m : ℤ) :
    IsUnitaryIrreducible (sl2cPrincipalSeriesRep ν m) := by
  refine ⟨sl2cPrincipalSeriesL2_nontrivial ν m, fun K hK_cl hK_inv => ?_⟩
  let K' : Submodule ℂ (Lp ℂ 2 (volume : Measure ℂ)) := K.comap sl2cFourier.symm.toLinearMap
  have hK'_cl : IsClosed (K' : Set (Lp ℂ 2 (volume : Measure ℂ))) := hK_cl.preimage sl2cFourier.symm.continuous
  have hres := borel_weighted_l2_irreducible Measure.AbsolutelyContinuous.rfl
    Measure.AbsolutelyContinuous.rfl inferInstance sl2c_gaussian_memLp K' hK'_cl
    (fun b ψ hψ => Submodule.mem_comap.mpr (sl2cPrincipal_fourierSub_phase ν m K hK_inv b ψ (Submodule.mem_comap.mp hψ)))
    (sl2cPrincipal_fourierSub_dil ν m K hK_inv)
  rcases hres with hbot | htop
  · left; exact eq_bot_iff.mpr fun ψ hψ => by
      have hmem : sl2cFourier ψ ∈ K' := Submodule.mem_comap.mpr (by
        change sl2cFourier.symm (sl2cFourier ψ) ∈ K; rwa [sl2cFourier.symm_apply_apply])
      have h0 : sl2cFourier ψ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hmem)
      simpa [h0] using (sl2cFourier.symm_apply_apply ψ).symm
  · right; exact eq_top_iff.mpr fun ψ _ => by
      have hmem' : sl2cFourier ψ ∈ K' := by rw [htop]; trivial
      have hmem : sl2cFourier.symm (sl2cFourier ψ) ∈ K := Submodule.mem_comap.mp hmem'
      rwa [sl2cFourier.symm_apply_apply] at hmem

/-- **Topological Irreducibility of the Induced Zero-Momentum Principal Series**
`wignerZeroPrincipalSeriesRep ν m` on `PoincareCover` for all `(ν : ℝ, m : ℤ)`. -/
theorem wignerZeroPrincipalSeriesRep_isTopologicallyIrreducible (ν : ℝ) (m : ℤ) :
    IsTopologicallyIrreducible (wignerZeroPrincipalSeriesRep ν m) := by
  have hirr := sl2cPrincipalSeriesRep_isTopologicallyIrreducible ν m
  refine ⟨hirr.1, fun K hK_cl hK_inv => hirr.2 K hK_cl fun A ψ hψ => hK_inv (poincareRot A) ψ hψ⟩


end
end SymmetryPhysics.Spacetime.Wigner
