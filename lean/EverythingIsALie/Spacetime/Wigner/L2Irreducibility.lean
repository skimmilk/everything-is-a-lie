/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.L2StrongContinuity
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Hilbert-Space Schur's Lemma & Topological Irreducibility of Wigner's `L²` Representations
`L²` Schur's lemma and topological irreducibility for `WignerMasslessL2` (helicity `k/2`)
and `WignerMassiveL2 m n` (`m > 0`, spin `n/2`), via Stone–Weierstrass on `Fin 3 → Circle`,
dominated convergence, lower-triangular boost orbits, and finite-dimensional `SU(2)` Schur. -/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory
open scoped Matrix InnerProductSpace ENNReal Topology
noncomputable section

/-! ### Section 1: Bounded Multiplication Operators & `C_c` Commutant via Stone–Weierstrass -/

section MulOps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure (Fin 3 → ℝ)}

private lemma eLpNorm_smul_bounded_le (φ : (Fin 3 → ℝ) → ℂ) {C : ℝ} (hC : ∀ q, ‖φ q‖ ≤ C) (ψ : Lp E 2 μ) :
    eLpNorm (fun q => φ q • ψ q) 2 μ ≤ ENNReal.ofReal C * eLpNorm ψ 2 μ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h1 : eLpNorm (fun q => φ q • ψ q) 2 μ ≤ eLpNorm (C • (ψ : (Fin 3 → ℝ) → E)) 2 μ := eLpNorm_mono_ae (ae_of_all _ fun q => by change ‖φ q • ψ q‖ ≤ ‖C • ψ q‖; rw [norm_smul, norm_smul, Real.norm_of_nonneg hC0]; exact mul_le_mul_of_nonneg_right (hC q) (norm_nonneg _))
  exact h1.trans_eq (by rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC0])
private lemma memLp_smul_bounded (φ : (Fin 3 → ℝ) → ℂ) (hφ : Measurable φ) (hC : ∃ C : ℝ, ∀ q, ‖φ q‖ ≤ C) (ψ : Lp E 2 μ) : MemLp (fun q => φ q • ψ q) 2 μ :=
  let ⟨_, hC⟩ := hC; ⟨hφ.aestronglyMeasurable.smul (Lp.aestronglyMeasurable ψ), (eLpNorm_smul_bounded_le φ hC ψ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top ψ))⟩
private def mulLp (φ : (Fin 3 → ℝ) → ℂ) (hφ : Measurable φ) (hC : ∃ C : ℝ, ∀ q, ‖φ q‖ ≤ C) (ψ : Lp E 2 μ) : Lp E 2 μ := (memLp_smul_bounded φ hφ hC ψ).toLp _
private lemma mulLp_coeFn (φ : (Fin 3 → ℝ) → ℂ) (hφ : Measurable φ) (hC : ∃ C : ℝ, ∀ q, ‖φ q‖ ≤ C) (ψ : Lp E 2 μ) : mulLp φ hφ hC ψ =ᵐ[μ] fun q => φ q • ψ q := (memLp_smul_bounded φ hφ hC ψ).coeFn_toLp
private lemma mulLp_norm_le (φ : (Fin 3 → ℝ) → ℂ) (hφ : Measurable φ) {C : ℝ} (hC : ∀ q, ‖φ q‖ ≤ C) (ψ : Lp E 2 μ) : ‖mulLp φ hφ ⟨C, hC⟩ ψ‖ ≤ C * ‖ψ‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0); rw [mulLp, Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hC0, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top ψ).ne) (eLpNorm_smul_bounded_le φ hC ψ)
private lemma mulLp_congr {φ₁ φ₂ : (Fin 3 → ℝ) → ℂ} (h₁ : Measurable φ₁) (h₂ : Measurable φ₂) (hC₁ : ∃ C : ℝ, ∀ q, ‖φ₁ q‖ ≤ C) (hC₂ : ∃ C : ℝ, ∀ q, ‖φ₂ q‖ ≤ C) (heq : φ₁ =ᵐ[μ] φ₂) (ψ : Lp E 2 μ) : mulLp φ₁ h₁ hC₁ ψ = mulLp φ₂ h₂ hC₂ ψ :=
  Lp.ext (by filter_upwards [mulLp_coeFn φ₁ h₁ hC₁ ψ, mulLp_coeFn φ₂ h₂ hC₂ ψ, heq] with q h1 h2 h; rw [h1, h2, h])
private lemma mulLp_tendsto_of_dominated {φs : ℕ → (Fin 3 → ℝ) → ℂ} {φ : (Fin 3 → ℝ) → ℂ}
    (hφs : ∀ k, Measurable (φs k)) (hφ : Measurable φ) {C : ℝ} (hCs : ∀ k q, ‖φs k q‖ ≤ C) (hC : ∀ q, ‖φ q‖ ≤ C)
    (hlim : ∀ q, Filter.Tendsto (fun k => φs k q) Filter.atTop (nhds (φ q))) (ψ : Lp E 2 μ) :
    Filter.Tendsto (fun k => mulLp (φs k) (hφs k) ⟨C, hCs k⟩ ψ) Filter.atTop (nhds (mulLp φ hφ ⟨C, hC⟩ ψ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]; let F : ℕ → (Fin 3 → ℝ) → ℝ := fun k q => ‖(φs k q - φ q) • ψ q‖ ^ 2
  have hnorm_sq (k : ℕ) : ‖mulLp (φs k) (hφs k) ⟨C, hCs k⟩ ψ - mulLp φ hφ ⟨C, hC⟩ ψ‖ ^ 2 = ∫ q, F k q ∂μ := by
    let δ := mulLp (φs k) (hφs k) ⟨C, hCs k⟩ ψ - mulLp φ hφ ⟨C, hC⟩ ψ
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ); rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi
    rw [show ‖δ‖ ^ 2 = ∫ q, ‖δ q‖ ^ 2 ∂μ by simpa only [inner_self_eq_norm_sq] using hi]
    exact integral_congr_ae (by filter_upwards [Lp.coeFn_sub (mulLp (φs k) (hφs k) ⟨C, hCs k⟩ ψ) (mulLp φ hφ ⟨C, hC⟩ ψ), mulLp_coeFn (φs k) (hφs k) ⟨C, hCs k⟩ ψ, mulLp_coeFn φ hφ ⟨C, hC⟩ ψ] with q hs h1 h2; simp only [δ, F, hs, Pi.sub_apply, h1, h2, sub_smul])
  have htend_sq : Filter.Tendsto (fun k => ‖mulLp (φs k) (hφs k) ⟨C, hCs k⟩ ψ - mulLp φ hφ ⟨C, hC⟩ ψ‖ ^ 2) Filter.atTop (nhds 0) := by
    simp_rw [hnorm_sq]; have hlimI := tendsto_integral_of_dominated_convergence (F := F) (fun q => (2 * C) ^ 2 * ‖ψ q‖ ^ 2)
      (fun k => ((((hφs k).sub hφ).aestronglyMeasurable.smul (Lp.aestronglyMeasurable ψ)).norm).pow 2)
      (((by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re : Integrable (fun q => ‖ψ q‖ ^ 2) μ)).const_mul _)
      (fun k => ae_of_all _ fun q => by rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hCs k q, hC q])) 2) (sq_nonneg _))
      (ae_of_all _ fun q => by simpa [F] using ((((hlim q).sub tendsto_const_nhds).smul tendsto_const_nhds).norm.pow 2 : Filter.Tendsto (fun k => ‖(φs k q - φ q) • ψ q‖ ^ 2) Filter.atTop (nhds (‖(φ q - φ q) • ψ q‖ ^ 2))))
    simpa only [integral_zero] using hlimI
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq
private def expPhase (x : Fin 3 → ℝ) (q : Fin 3 → ℝ) : ℂ := Complex.exp (I * ((∑ i : Fin 3, x i * q i : ℝ) : ℂ))
private lemma measurable_expPhase (x : Fin 3 → ℝ) : Measurable (expPhase x) := (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))))).measurable
private lemma bounded_expPhase (x : Fin 3 → ℝ) : ∃ C : ℝ, ∀ q, ‖expPhase x q‖ ≤ C := ⟨1, fun q => by unfold expPhase; rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]⟩
private lemma commMul_continuous_torus (T : Lp E 2 μ →L[ℂ] Lp E 2 μ)
    (hT_exp : ∀ (x : Fin 3 → ℝ) (ψ : Lp E 2 μ), T (mulLp (expPhase x) (measurable_expPhase x) (bounded_expPhase x) ψ) = mulLp (expPhase x) (measurable_expPhase x) (bounded_expPhase x) (T ψ))
    (N : ℕ) (f : C(Fin 3 → Circle, ℂ)) (hmf : Measurable fun q : Fin 3 → ℝ => f (fun i => Circle.exp ((Real.pi / (N : ℝ)) * q i)))
    (hbf : ∃ C : ℝ, ∀ q : Fin 3 → ℝ, ‖f (fun i => Circle.exp ((Real.pi / (N : ℝ)) * q i))‖ ≤ C) (ψ : Lp E 2 μ) :
    T (mulLp (fun q => f (fun i => Circle.exp ((Real.pi / (N : ℝ)) * q i))) hmf hbf ψ) = mulLp (fun q => f (fun i => Circle.exp ((Real.pi / (N : ℝ)) * q i))) hmf hbf (T ψ) := by
  let eval (g : C(Fin 3 → Circle, ℂ)) : (Fin 3 → ℝ) → ℂ := fun q => g (fun i => Circle.exp ((Real.pi / (N : ℝ)) * q i))
  have hm (g : C(Fin 3 → Circle, ℂ)) : Measurable (eval g) := (g.continuous.comp (continuous_pi fun i => Circle.exp.continuous.comp (continuous_const.mul (continuous_apply i)))).measurable
  have hb (g : C(Fin 3 → Circle, ℂ)) : ∃ C : ℝ, ∀ q, ‖eval g q‖ ≤ C := ⟨‖g‖, fun q => ContinuousMap.norm_coe_le_norm g _⟩
  let P (g : C(Fin 3 → Circle, ℂ)) : Prop := ∀ χ : Lp E 2 μ, T (mulLp (eval g) (hm g) (hb g) χ) = mulLp (eval g) (hm g) (hb g) (T χ)
  have hP_mul {g₁ g₂} (h1 : P g₁) (h2 : P g₂) : P (g₁ * g₂) := fun χ => by
    have h (ξ : Lp E 2 μ) : mulLp (eval (g₁ * g₂)) (hm _) (hb _) ξ = mulLp (eval g₁) (hm g₁) (hb g₁) (mulLp (eval g₂) (hm g₂) (hb g₂) ξ) := Lp.ext (by filter_upwards [mulLp_coeFn (eval (g₁ * g₂)) _ _ ξ, mulLp_coeFn (eval g₁) _ _ (mulLp (eval g₂) _ _ ξ), mulLp_coeFn (eval g₂) _ _ ξ] with q h12 hq1 hq2; rw [h12, hq1, hq2]; simp [eval, mul_smul])
    rw [h χ, h (T χ), h1, h2]
  have hP_add {g₁ g₂} (h1 : P g₁) (h2 : P g₂) : P (g₁ + g₂) := fun χ => by
    have h (ξ : Lp E 2 μ) : mulLp (eval (g₁ + g₂)) (hm _) (hb _) ξ = mulLp (eval g₁) (hm g₁) (hb g₁) ξ + mulLp (eval g₂) (hm g₂) (hb g₂) ξ := Lp.ext (by filter_upwards [mulLp_coeFn (eval (g₁ + g₂)) _ _ ξ, mulLp_coeFn (eval g₁) _ _ ξ, mulLp_coeFn (eval g₂) _ _ ξ, Lp.coeFn_add (mulLp (eval g₁) _ _ ξ) (mulLp (eval g₂) _ _ ξ)] with q h12 hq1 hq2 ha; rw [h12, ha, Pi.add_apply, hq1, hq2]; simp [eval, add_smul])
    rw [h χ, h (T χ), map_add, h1, h2]
  have hP_const (c : ℂ) : P (algebraMap ℂ C(Fin 3 → Circle, ℂ) c) := fun χ => by
    have h (ξ : Lp E 2 μ) : mulLp (eval (algebraMap ℂ _ c)) (hm _) (hb _) ξ = c • ξ := Lp.ext (by filter_upwards [mulLp_coeFn _ _ _ ξ, Lp.coeFn_smul c ξ] with q h1 h2; rw [h1, h2, Pi.smul_apply]; rfl)
    rw [h χ, h (T χ), map_smul]
  let A : StarSubalgebra ℂ C(Fin 3 → Circle, ℂ) :=
    { carrier := {g | P g ∧ P (star g)}, mul_mem' := fun h1 h2 => ⟨hP_mul h1.1 h2.1, by rw [star_mul]; exact hP_mul h2.2 h1.2⟩,
      add_mem' := fun h1 h2 => ⟨hP_add h1.1 h2.1, by rw [star_add]; exact hP_add h1.2 h2.2⟩,
      algebraMap_mem' := fun c => ⟨hP_const c, by rw [show star (algebraMap ℂ C(Fin 3 → Circle, ℂ) c) = algebraMap ℂ _ (star c) by ext u; rfl]; exact hP_const (star c)⟩, star_mem' := fun hg => ⟨hg.2, by simpa using hg.1⟩ }
  let coord (i : Fin 3) : C(Fin 3 → Circle, ℂ) := ⟨fun u => (u i : ℂ), continuous_subtype_val.comp (continuous_apply i)⟩
  have hcoord_mem (i : Fin 3) : coord i ∈ A := by
    have haux (s : ℝ) (g : C(Fin 3 → Circle, ℂ)) (hg : ∀ u : Fin 3 → ℝ, g (fun j => Circle.exp (u j)) = Complex.exp (I * ((s * u i : ℝ) : ℂ))) : P g := fun χ => by
      let x : Fin 3 → ℝ := Pi.single i (s * (Real.pi / (N : ℝ)))
      have heq : eval g =ᵐ[μ] expPhase x := ae_of_all _ fun q => by
        have hsum : ∑ j : Fin 3, x j * q j = s * ((Real.pi / (N : ℝ)) * q i) := by rw [Finset.sum_eq_single i (fun j _ hj => by simp [x, Pi.single_eq_of_ne hj]) (by simp)]; simp [x, mul_assoc]
        simp only [eval, expPhase, hg, hsum]
      rw [mulLp_congr (hm g) (measurable_expPhase x) (hb g) (bounded_expPhase x) heq χ, mulLp_congr (hm g) (measurable_expPhase x) (hb g) (bounded_expPhase x) heq (T χ), hT_exp x]
    exact ⟨haux 1 (coord i) fun u => by change (Circle.exp (u i) : ℂ) = _; rw [Circle.coe_exp, one_mul, mul_comm],
      haux (-1) (star (coord i)) fun u => by change star (Circle.exp (u i) : ℂ) = _; rw [Circle.coe_exp, Complex.star_def, ← Complex.exp_conj]; congr 1; simp [mul_comm]⟩
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A fun u v huv => by
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, u i ≠ v i := by by_contra h; push Not at h; exact huv (funext h)
    exact ⟨coord i, ⟨coord i, hcoord_mem i, rfl⟩, fun h => hi (Subtype.ext h)⟩
  have hcl : IsClosed (A : Set C(Fin 3 → Circle, ℂ)) := by
    have hcont (χ : Lp E 2 μ) : Continuous fun g : C(Fin 3 → Circle, ℂ) => mulLp (eval g) (hm g) (hb g) χ :=
      continuous_iff_continuousAt.mpr fun g₀ => Metric.continuousAt_iff.mpr fun ε hε => ⟨ε / (‖χ‖ + 1), by positivity, fun g hg => by
        rw [dist_eq_norm] at hg ⊢; rw [show mulLp (eval g) (hm g) (hb g) χ - mulLp (eval g₀) (hm g₀) (hb g₀) χ = mulLp (eval (g - g₀)) (hm (g - g₀)) (hb (g - g₀)) χ from Lp.ext (by filter_upwards [Lp.coeFn_sub (mulLp (eval g) _ _ χ) (mulLp (eval g₀) _ _ χ), mulLp_coeFn (eval g) _ _ χ, mulLp_coeFn (eval g₀) _ _ χ, mulLp_coeFn (eval (g - g₀)) _ _ χ] with q hs h1 h2 h3; rw [hs, Pi.sub_apply, h1, h2, h3]; simp [eval, sub_smul])]
        exact (mulLp_norm_le (eval (g - g₀)) (hm (g - g₀)) (fun q => ContinuousMap.norm_coe_le_norm (g - g₀) _) χ).trans_lt ((by nlinarith [norm_nonneg χ, norm_nonneg (g - g₀)] : ‖g - g₀‖ * ‖χ‖ < (ε / (‖χ‖ + 1)) * (‖χ‖ + 1)).trans_eq (div_mul_cancel₀ ε (by positivity)))⟩
    have hC1 : IsClosed {g : C(Fin 3 → Circle, ℂ) | P g} := by rw [show {g : C(Fin 3 → Circle, ℂ) | P g} = ⋂ χ : Lp E 2 μ, {g | T (mulLp (eval g) (hm g) (hb g) χ) = mulLp (eval g) (hm g) (hb g) (T χ)} by ext g; simp [P]]; exact isClosed_iInter fun χ => isClosed_eq (T.continuous.comp (hcont χ)) (hcont (T χ))
    exact hC1.inter (hC1.preimage continuous_star)
  have hf_cl : f ∈ (A : Set C(Fin 3 → Circle, ℂ)) := by rw [← hcl.closure_eq]; change f ∈ (A.topologicalClosure : Set C(Fin 3 → Circle, ℂ)); rw [hdense]; trivial
  rw [mulLp_congr hmf (hm f) hbf (hb f) Filter.EventuallyEq.rfl ψ, mulLp_congr hmf (hm f) hbf (hb f) Filter.EventuallyEq.rfl (T ψ)]; exact hf_cl.1 ψ
private lemma commMul_hasCompactSupport (T : Lp E 2 μ →L[ℂ] Lp E 2 μ)
    (hT_exp : ∀ (x : Fin 3 → ℝ) (ψ : Lp E 2 μ), T (mulLp (expPhase x) (measurable_expPhase x) (bounded_expPhase x) ψ) = mulLp (expPhase x) (measurable_expPhase x) (bounded_expPhase x) (T ψ))
    {h : (Fin 3 → ℝ) → ℂ} (hh_c : Continuous h) (hh_s : HasCompactSupport h) (hb : ∃ C : ℝ, ∀ q, ‖h q‖ ≤ C) (ψ : Lp E 2 μ) :
    T (mulLp h hh_c.measurable hb ψ) = mulLp h hh_c.measurable hb (T ψ) := by
  obtain ⟨M, hM⟩ := hh_s.exists_bound_of_continuous hh_c; obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_ball (0 : Fin 3 → ℝ) |>.mp hh_s.isBounded
  let N (k : ℕ) : ℕ := ⌈2 * max R 1⌉₊ + k + 1
  have hN_gt (k : ℕ) : 2 * max R 1 < (N k : ℝ) := by have := Nat.le_ceil (2 * max R 1); dsimp only [N]; push_cast; linarith
  have hN_pos (k : ℕ) : (0 : ℝ) < (N k : ℝ) := by linarith [hN_gt k, le_max_right R 1]
  let F (k : ℕ) : (Fin 3 → Circle) → ℂ := fun u => h (fun i => ((N k : ℝ) / Real.pi) * Complex.arg (u i : ℂ))
  have hF_cont (k : ℕ) : Continuous (F k) := continuous_iff_continuousAt.mpr fun u₀ => by
    by_cases hneg : ∃ i : Fin 3, (u₀ i : ℂ).re < 0
    · obtain ⟨i, hi⟩ := hneg; have hopen : IsOpen {u : Fin 3 → Circle | (u i : ℂ).re < 0} := isOpen_lt (Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_apply i))) continuous_const
      refine (continuousAt_const (y := (0 : ℂ))).congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds hi) fun u hu => Eq.symm ?_)
      have harg : Real.pi / 2 < |Complex.arg (u i : ℂ)| := by by_contra hle; push Not at hle; have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩; rw [Complex.cos_arg (Circle.coe_ne_zero (u i)), Circle.norm_coe, div_one] at hcos; linarith [show (u i : ℂ).re < 0 from hu]
      have h1 : (N k : ℝ) / 2 < ‖fun j : Fin 3 => ((N k : ℝ) / Real.pi) * Complex.arg (u j : ℂ)‖ := by
        have hlt := mul_lt_mul_of_pos_left harg (div_pos (hN_pos k) Real.pi_pos); rw [show (N k : ℝ) / Real.pi * (Real.pi / 2) = (N k : ℝ) / 2 by field_simp [Real.pi_pos.ne']] at hlt
        exact hlt.trans_le ((le_of_eq (by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (hN_pos k) Real.pi_pos)])).trans (norm_le_pi_norm (fun j : Fin 3 => ((N k : ℝ) / Real.pi) * Complex.arg (u j : ℂ)) i))
      exact image_eq_zero_of_notMem_tsupport (f := h) fun hm => by have hb' : ‖fun j : Fin 3 => ((N k : ℝ) / Real.pi) * Complex.arg (u j : ℂ)‖ < R := (by simpa [Metric.mem_ball, dist_zero_right] using hR hm); linarith [hN_gt k, le_max_left R 1]
    · push Not at hneg
      have hslit (i : Fin 3) : (u₀ i : ℂ) ∈ Complex.slitPlane := by
        by_cases h0 : (u₀ i : ℂ).re = 0
        · right; intro him; have := Circle.norm_coe (u₀ i); rw [Complex.norm_def, Complex.normSq_apply, h0, him] at this; norm_num at this
        · left; exact lt_of_le_of_ne (hneg i) (Ne.symm h0)
      exact hh_c.continuousAt.comp (continuousAt_pi.mpr fun i => continuousAt_const.mul (ContinuousAt.comp (g := Complex.arg) (f := fun u : Fin 3 → Circle => (u i : ℂ)) (Complex.continuousAt_arg (hslit i)) (continuous_subtype_val.comp (continuous_apply i)).continuousAt))
  let φs (k : ℕ) (q : Fin 3 → ℝ) : ℂ := F k (fun i => Circle.exp ((Real.pi / (N k : ℝ)) * q i))
  have hφs_m (k : ℕ) : Measurable (φs k) := ((hF_cont k).comp (continuous_pi fun i => Circle.exp.continuous.comp (continuous_const.mul (continuous_apply i)))).measurable
  have hlim (q : Fin 3 → ℝ) : Filter.Tendsto (fun k => φs k q) Filter.atTop (nhds (h q)) := by
    obtain ⟨K, hK⟩ := exists_nat_gt ‖q‖; refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk => ?_
    have harg_eq (i : Fin 3) : ((N k : ℝ) / Real.pi) * Complex.arg (Circle.exp ((Real.pi / (N k : ℝ)) * q i) : ℂ) = q i := by
      have hqi : |q i| < (N k : ℝ) := lt_of_le_of_lt (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm q i) (hK.trans_le (by dsimp only [N]; exact_mod_cast (hk.trans (by omega : k ≤ ⌈2 * max R 1⌉₊ + k + 1))))
      have hlt : |(Real.pi / (N k : ℝ)) * q i| < Real.pi := by rw [abs_mul, abs_of_pos (div_pos Real.pi_pos (hN_pos k)), div_mul_eq_mul_div, div_lt_iff₀ (hN_pos k)]; nlinarith [Real.pi_pos]
      rw [Circle.arg_exp (abs_lt.mp hlt).1 (abs_lt.mp hlt).2.le]; field_simp [Real.pi_pos.ne', (hN_pos k).ne']
    simp only [φs, F, harg_eq]
  rw [mulLp_congr hh_c.measurable hh_c.measurable hb ⟨M, hM⟩ Filter.EventuallyEq.rfl ψ, mulLp_congr hh_c.measurable hh_c.measurable hb ⟨M, hM⟩ Filter.EventuallyEq.rfl (T ψ)]
  exact tendsto_nhds_unique ((T.continuous.continuousAt.tendsto.comp (mulLp_tendsto_of_dominated hφs_m hh_c.measurable (fun k q => hM _) hM hlim ψ)).congr fun k =>
      commMul_continuous_torus T hT_exp (N k) ⟨F k, hF_cont k⟩ (hφs_m k) ⟨M, fun q => hM _⟩ ψ) (mulLp_tendsto_of_dominated hφs_m hh_c.measurable (fun k q => hM _) hM hlim (T ψ))
private lemma isClosed_ae_eq_pointwise (T : Lp E 2 μ →L[ℂ] Lp E 2 μ) (F : (Fin 3 → ℝ) → E → E) (hF_cont : ∀ q, Continuous (F q)) : IsClosed {ψ : Lp E 2 μ | T ψ =ᵐ[μ] fun q => F q (ψ q)} := by
  rw [← isSeqClosed_iff_isClosed]; intro φ ψ hφ hlim; obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  obtain ⟨ms, hms_mono, hms_ae⟩ := (tendstoInMeasure_of_tendsto_Lp ((T.continuous.continuousAt.tendsto.comp hlim).comp hns_mono.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hns_ae, hms_ae, ae_all_iff.mpr fun r => hφ (ns (ms r))] with q hq1 hq2 hq3; exact tendsto_nhds_unique hq2 (((hF_cont q).continuousAt.tendsto.comp (hq1.comp hms_mono.tendsto_atTop)).congr fun r => (hq3 r).symm)
end MulOps

/-! ### Section 2: Lower-Triangular Boosts, Orbit Chart & Null-Set Preservation -/

private lemma measurable_ite_of_continuousOn_open {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {U : Set X} (hU : IsOpen U) [DecidablePred (· ∈ U)] {f : X → Y} (hf : ContinuousOn f U) (c : Y) :
    Measurable fun x => if x ∈ U then f x else c := by
  rw [BorelSpace.measurable_eq (α := Y)]; refine measurable_generateFrom fun V hV => ?_
  rw [show (fun x => if x ∈ U then f x else c) ⁻¹' V = (U ∩ f ⁻¹' V) ∪ (Uᶜ ∩ {x | c ∈ V}) by ext x; by_cases hx : x ∈ U <;> simp [hx]]
  refine (hf.isOpen_inter_preimage hU hV).measurableSet.union (hU.measurableSet.compl.inter ?_); by_cases hc : c ∈ V <;> simp [hc]
private def posHalfSpace : Set (Fin 3 → ℝ) := {v | 0 < v 2}
private lemma isOpen_posHalfSpace : IsOpen posHalfSpace := isOpen_lt continuous_const (continuous_apply 2)
private def lowerBoost (v : Fin 3 → ℝ) : SL2C :=
  if h : 0 < v 2 then ⟨!![(Real.sqrt (v 2) : ℂ), 0; ((v 0 : ℂ) + (v 1 : ℂ) * I) / (Real.sqrt (v 2) : ℂ), (Real.sqrt (v 2) : ℂ)⁻¹], by have hr : (Real.sqrt (v 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'; rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ hr]⟩ else 1
private lemma continuousOn_lowerBoost : ContinuousOn lowerBoost posHalfSpace := by
  rw [continuousOn_iff_continuous_domRestrict]; refine continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j => ?_
  have hc (k : Fin 3) : Continuous fun v : posHalfSpace => v.1 k := (continuous_apply k).comp continuous_subtype_val
  have hr : Continuous fun v : posHalfSpace => (Real.sqrt (v.1 2) : ℂ) := Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (hc 2))
  have hr_ne (v : posHalfSpace) : (Real.sqrt (v.1 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr v.2).ne'
  change Continuous fun v : posHalfSpace => (lowerBoost v.1).1 i j
  rw [show (fun v : posHalfSpace => (lowerBoost v.1).1 i j) = fun v => (!![(Real.sqrt (v.1 2) : ℂ), 0; ((v.1 0 : ℂ) + (v.1 1 : ℂ) * I) / (Real.sqrt (v.1 2) : ℂ), (Real.sqrt (v.1 2) : ℂ)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) i j from funext fun v => by simp [lowerBoost, show 0 < v.1 2 from v.2]]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] <;>
    first | exact hr | exact continuous_const | exact hr.inv₀ hr_ne | exact ((Complex.continuous_ofReal.comp (hc 0)).add ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const)).div hr hr_ne
private def orbitChart (m : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ := ![u 0, u 1, (u 2 - (m ^ 2 + u 0 ^ 2 + u 1 ^ 2) / u 2) / 2]
private def orbitChartInv (m : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ := ![q 0, q 1, Real.sqrt (m ^ 2 + ∑ i : Fin 3, q i ^ 2) + q 2]
private lemma orbitChartInv_orbitChart (m : ℝ) {u : Fin 3 → ℝ} (hu : 0 < u 2) : orbitChartInv m (orbitChart m u) = u := by
  ext i; fin_cases i <;> try simp [orbitChartInv, orbitChart]
  change Real.sqrt (m ^ 2 + ∑ j : Fin 3, orbitChart m u j ^ 2) + orbitChart m u 2 = u 2
  simp only [orbitChart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three]; set a : ℝ := m ^ 2 + u 0 ^ 2 + u 1 ^ 2
  rw [show m ^ 2 + (u 0 ^ 2 + u 1 ^ 2 + ((u 2 - a / u 2) / 2) ^ 2) = ((u 2 + a / u 2) / 2) ^ 2 by field_simp [hu.ne']; dsimp only [a]; ring, Real.sqrt_sq (div_nonneg (add_nonneg hu.le (div_nonneg (by positivity) hu.le)) (by norm_num))]; ring
private lemma orbitChart_orbitChartInv (m : ℝ) {q : Fin 3 → ℝ} (hq : 0 < Real.sqrt (m ^ 2 + ∑ i : Fin 3, q i ^ 2) + q 2) : orbitChart m (orbitChartInv m q) = q := by
  ext i; fin_cases i <;> try simp [orbitChart, orbitChartInv]
  change ((Real.sqrt (m ^ 2 + ∑ i : Fin 3, q i ^ 2) + q 2) - (m ^ 2 + q 0 ^ 2 + q 1 ^ 2) / (Real.sqrt (m ^ 2 + ∑ i : Fin 3, q i ^ 2) + q 2)) / 2 = q 2
  set E : ℝ := Real.sqrt (m ^ 2 + ∑ i : Fin 3, q i ^ 2); have hE2 : E ^ 2 = m ^ 2 + q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by rw [Real.sq_sqrt (by positivity), Fin.sum_univ_three]; ring
  rw [show (m ^ 2 + q 0 ^ 2 + q 1 ^ 2) / (E + q 2) = E - q 2 by rw [div_eq_iff hq.ne']; linarith]; ring
private lemma sl2Act_lowerBoost_spatial {m : ℝ} {p : Momentum} (hp : minkNormSq p = m ^ 2) (hs : 0 < p 0 + p 3) {v : Fin 3 → ℝ} (hv : 0 < v 2) :
    (fun i : Fin 3 => sl2Act (lowerBoost v) p i.succ) = orbitChart m ![(p 0 + p 3) * v 0 + p 1, (p 0 + p 3) * v 1 + p 2, (p 0 + p 3) * v 2] := by
  set s₀ : ℝ := p 0 + p 3; set r : ℝ := Real.sqrt (v 2); set p' := sl2Act (lowerBoost v) p
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv).ne'; have hr2 : (r : ℂ) ^ 2 = (v 2 : ℂ) := by exact_mod_cast Real.sq_sqrt hv.le
  have hM : (lowerBoost v).1 = !![(r : ℂ), 0; ((v 0 : ℂ) + (v 1 : ℂ) * I) / (r : ℂ), (r : ℂ)⁻¹] := by simp [lowerBoost, hv, r]
  have hH : pauliMat p' = (lowerBoost v).1 * pauliMat p * (lowerBoost v).1ᴴ := pauliMat_sl2Act _ _
  have h00 : p' 0 + p' 3 = s₀ * v 2 := by
    have h := congr_arg Complex.re (congr_fun (congr_fun hH 0) 0); rw [hM] at h
    have heval : ((!![(r : ℂ), 0; ((v 0 : ℂ) + (v 1 : ℂ) * I) / (r : ℂ), (r : ℂ)⁻¹] * pauliMat p * !![(r : ℂ), 0; ((v 0 : ℂ) + (v 1 : ℂ) * I) / (r : ℂ), (r : ℂ)⁻¹]ᴴ) 0 0) = ((s₀ * v 2 : ℝ) : ℂ) := by
      simp only [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def, Complex.conj_ofReal, map_zero, mul_zero, zero_mul, add_zero]
      rw [show (r : ℂ) * ((p 0 + p 3 : ℝ) : ℂ) * (r : ℂ) = ((p 0 + p 3 : ℝ) : ℂ) * (r : ℂ) ^ 2 by ring, hr2]; simp [s₀]
    rw [heval, Complex.ofReal_re] at h; simpa [pauliMat] using h
  have h01 : (pauliMat p') 0 1 = (((s₀ * v 0 + p 1 : ℝ) : ℂ) - ((s₀ * v 1 + p 2 : ℝ) : ℂ) * I) := by
    have h := congr_fun (congr_fun hH 0) 1; rw [hM] at h; rw [h]
    simp only [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_inv₀, s₀]; push_cast; field_simp [hr_ne]; ring
  have hp1 : p' 1 = s₀ * v 0 + p 1 := by simpa [pauliMat] using congr_arg Complex.re h01
  have hp2 : p' 2 = s₀ * v 1 + p 2 := by have h := congr_arg Complex.im h01; simp [pauliMat] at h; linarith
  have hp3 : p' 3 = (s₀ * v 2 - (m ^ 2 + (s₀ * v 0 + p 1) ^ 2 + (s₀ * v 1 + p 2) ^ 2) / (s₀ * v 2)) / 2 := by
    have hnorm : p' 0 ^ 2 - p' 1 ^ 2 - p' 2 ^ 2 - p' 3 ^ 2 = m ^ 2 := (by rw [← minkNormSq_eq, sl2Act_preserves_minkNormSq, hp])
    have hdiff : p' 0 - p' 3 = (m ^ 2 + (s₀ * v 0 + p 1) ^ 2 + (s₀ * v 1 + p 2) ^ 2) / (s₀ * v 2) := (by rw [eq_div_iff (mul_pos hs hv).ne', ← h00, ← hp1, ← hp2]; linarith)
    linarith
  ext i; fin_cases i <;> simp [p', orbitChart, hp1, hp2, hp3]
private lemma ae_of_ae_lowerBoost_orbit (m : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) (q₀ : Fin 3 → ℝ) {P : (Fin 3 → ℝ) → Prop} (hP_m : MeasurableSet {q | P q})
    (hP : ∀ᵐ v ∂(volume.restrict posHalfSpace), P (orbitChart m ![s₀ * v 0 + q₀ 0, s₀ * v 1 + q₀ 1, s₀ * v 2])) :
    ∀ᵐ q ∂(volume.restrict {q : Fin 3 → ℝ | 0 < Real.sqrt (m ^ 2 + ∑ i : Fin 3, q i ^ 2) + q 2}), P q := by
  classical
  let Ω : Set (Fin 3 → ℝ) := {q | 0 < Real.sqrt (m ^ 2 + ∑ i : Fin 3, q i ^ 2) + q 2}
  let Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v => orbitChart m ![s₀ * v 0 + q₀ 0, s₀ * v 1 + q₀ 1, s₀ * v 2]
  let S : Set (Fin 3 → ℝ) := posHalfSpace ∩ {v | ¬ P (Ψ v)}
  have hΨ_diff : ∀ v ∈ posHalfSpace, DifferentiableAt ℝ Ψ v := fun v hv => differentiableAt_pi.mpr fun i => by
    fin_cases i
    · change DifferentiableAt ℝ (fun x : Fin 3 → ℝ => s₀ * x 0 + q₀ 0) v; fun_prop
    · change DifferentiableAt ℝ (fun x : Fin 3 → ℝ => s₀ * x 1 + q₀ 1) v; fun_prop
    · change DifferentiableAt ℝ (fun x : Fin 3 → ℝ => (s₀ * x 2 - (m ^ 2 + (s₀ * x 0 + q₀ 0) ^ 2 + (s₀ * x 1 + q₀ 1) ^ 2) / (s₀ * x 2)) / 2) v; have hne : s₀ * v 2 ≠ 0 := (mul_pos hs₀ hv).ne'; fun_prop (disch := assumption)
  have hS_meas : MeasurableSet S := by rw [show S = posHalfSpace ∩ ((fun v => if v ∈ posHalfSpace then Ψ v else 0) ⁻¹' {q | ¬ P q}) by ext v; by_cases hv : v ∈ posHalfSpace <;> simp [S, hv]]; exact isOpen_posHalfSpace.measurableSet.inter ((measurable_ite_of_continuousOn_open isOpen_posHalfSpace (fun v hv => (hΨ_diff v hv).continuousAt.continuousWithinAt) 0) hP_m.compl)
  have hS_zero : (volume : Measure (Fin 3 → ℝ)) S = 0 := by rw [ae_restrict_iff' isOpen_posHalfSpace.measurableSet, ae_iff] at hP; simpa [S, Set.ofPred_and, Set.inter_comm] using hP
  have hΨ_inj : Set.InjOn Ψ posHalfSpace := fun v₁ hv₁ v₂ hv₂ h => by
    have hinv := congr_arg (orbitChartInv m) h; rw [orbitChartInv_orbitChart m (mul_pos hs₀ hv₁), orbitChartInv_orbitChart m (mul_pos hs₀ hv₂)] at hinv
    ext i; fin_cases i <;> [(have h0 := congr_fun hinv 0; simp at h0; exact h0.resolve_right hs₀.ne'); (have h1 := congr_fun hinv 1; simp at h1; exact h1.resolve_right hs₀.ne'); (have h2 := congr_fun hinv 2; simp at h2; exact h2.resolve_right hs₀.ne')]
  have hImg_sub : Ω ∩ {q | ¬ P q} ⊆ Ψ '' S := fun q ⟨hqΩ, hqP⟩ => by
    let v : Fin 3 → ℝ := ![(q 0 - q₀ 0) / s₀, (q 1 - q₀ 1) / s₀, (Real.sqrt (m ^ 2 + ∑ i : Fin 3, q i ^ 2) + q 2) / s₀]
    have hΨv : Ψ v = q := by simp only [Ψ]; rw [show ![s₀ * v 0 + q₀ 0, s₀ * v 1 + q₀ 1, s₀ * v 2] = orbitChartInv m q by ext i; fin_cases i <;> simp [v, orbitChartInv, mul_div_cancel₀ _ hs₀.ne']]; exact orbitChart_orbitChartInv m hqΩ
    exact ⟨v, ⟨div_pos hqΩ hs₀, show ¬ P (Ψ v) by rwa [hΨv]⟩, hΨv⟩
  have hImg_zero : (volume : Measure (Fin 3 → ℝ)) (Ψ '' S) = 0 := by simpa [setLIntegral_measure_zero S _ hS_zero] using lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas (fun v hv => (hΨ_diff v hv.1).hasFDerivAt.hasFDerivWithinAt) (hΨ_inj.mono Set.inter_subset_left) (fun _ => 1)
  have hΩ_m : MeasurableSet Ω := (isOpen_lt continuous_const ((Real.continuous_sqrt.comp (continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2))).add (continuous_apply 2))).measurableSet
  rw [ae_restrict_iff' hΩ_m, ae_iff]; exact measure_mono_null (fun q hq => by simp only [Set.mem_ofPred_eq, Classical.not_imp] at hq; exact hImg_sub hq) hImg_zero

/-! ### Section 3: Massless Helicity-`(k/2)` `L²` Schur's Lemma & Topological Irreducibility -/

private lemma lorentzNullMeasure_ae_iff_volume {P : (Fin 3 → ℝ) → Prop} : (∀ᵐ q ∂lorentzNullMeasure, P q) ↔ (∀ᵐ q ∂volume, P q) := by
  rw [lorentzNullMeasure, ae_withDensity_iff measurable_invNullEnergyDensity.ennreal_ofReal]
  exact ⟨fun h => by filter_upwards [h, compl_mem_ae_iff.mpr volume_singleton_zero] with q hq hq0; exact hq (ENNReal.ofReal_pos.mpr (invNullEnergyDensity_pos hq0)).ne', fun h => h.mono fun _ hp _ => hp⟩
private lemma lorentzInvMeasure_ae_iff_volume {m : ℝ} (hm : 0 < m) {P : (Fin 3 → ℝ) → Prop} : (∀ᵐ q ∂lorentzInvMeasure m, P q) ↔ (∀ᵐ q ∂volume, P q) := by
  rw [lorentzInvMeasure, ae_withDensity_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal]
  exact ⟨fun h => h.mono fun q hq => hq (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne', fun h => h.mono fun _ hp _ => hp⟩
private lemma irreducible_of_schur {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hschur : ∀ T : H →L[ℂ] H, (∀ g : PoincareCover, T.comp (U g).toContinuousLinearMap = (U g).toContinuousLinearMap.comp T) → ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ H)
    (V : Submodule ℂ H) [IsClosed (V : Set H)] (hinv : ∀ g : PoincareCover, ∀ v ∈ V, U g v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  have : CompleteSpace V := IsClosed.completeSpace_coe; have : V.HasOrthogonalProjection := inferInstance; let P : H →L[ℂ] H := V.starProjection
  have hcomm (g : PoincareCover) : P.comp (U g).toContinuousLinearMap = (U g).toContinuousLinearMap.comp P := by
    ext x; change V.starProjection (U g x) = U g (V.starProjection x)
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hinv g _ (V.starProjection_apply_mem x)) fun w hw => ?_
    have hw' : U g (U g⁻¹ w) = w := (by simpa using congr_arg (fun f : H →ₗᵢ[ℂ] H => f w) (show U g * U g⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one]))
    rw [← map_sub, ← hw', (U g).inner_map_map]; exact V.starProjection_inner_eq_zero x (U g⁻¹ w) (hinv g⁻¹ w hw)
  obtain ⟨c, hc⟩ := hschur P hcomm; obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hidem : P (P x₀) = P x₀ := Submodule.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x₀)
  rw [hc] at hidem; simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_smul] at hidem
  rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination smul_left_injective ℂ hx₀ hidem) with rfl | h1
  · left; rw [Submodule.eq_bot_iff]; intro v hv; simpa [P, hc] using (Submodule.starProjection_eq_self_iff.mpr hv).symm
  · right; rw [Submodule.eq_top_iff']; intro x; rw [← Submodule.starProjection_eq_self_iff]; simp [P, hc, sub_eq_zero.mp h1]

/-- **Hilbert-Space Schur's Lemma for Massless Helicity-`(k/2)` `L²` Representations.** -/
theorem wignerMasslessL2_schur (k : ℤ) (T : WignerMasslessL2 →L[ℂ] WignerMasslessL2)
    (hT : ∀ g : PoincareCover, T.comp (wignerMasslessL2Rep k g).toContinuousLinearMap = (wignerMasslessL2Rep k g).toContinuousLinearMap.comp T) :
    ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ WignerMasslessL2 := by
  classical
  have hne0 : ∀ᵐ q ∂lorentzNullMeasure, q ≠ 0 := ae_iff.mpr (by simp)
  have hT_exp (x : Fin 3 → ℝ) (ψ : WignerMasslessL2) : T (mulLp (expPhase x) (measurable_expPhase x) (bounded_expPhase x) ψ) = mulLp (expPhase x) (measurable_expPhase x) (bounded_expPhase x) (T ψ) := by
    let a : Momentum := ![0, -x 0, -x 1, -x 2]
    have hU (χ : WignerMasslessL2) : wignerMasslessL2Rep k (poincareTrans a) χ = mulLp (expPhase x) (measurable_expPhase x) (bounded_expPhase x) χ := Lp.ext (by
      filter_upwards [wignerMasslessL2Op_coeFn k (poincareTrans a) χ, mulLp_coeFn (expPhase x) _ _ χ, hne0] with q hq hmul hq0
      change (wignerMasslessL2Op k (poincareTrans a) χ) q = _; rw [hq, hmul]; simp only [wignerMasslessMultiplier, poincareTrans, hq0, ↓reduceDIte, inv_one, boostSpatialNull_one, id_eq, wignerPhaseCircle_one, _root_.one_zpow, Circle.coe_one, mul_one, expPhase, smul_eq_mul]; congr 2; unfold minkDot; simp [a, lightConeChart, lightConeVec, Fin.sum_univ_three])
    have hc := congr_arg (fun L : WignerMasslessL2 →L[ℂ] WignerMasslessL2 => L ψ) (hT (poincareTrans a)); dsimp at hc; rwa [hU ψ, hU (T ψ)] at hc
  have hnull_ne (q : Fin 3 → ℝ) (hq : q ≠ 0) : nullWaveFn q ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos (lightConeEnergy_pos hq) (Real.exp_pos _)).ne'
  have hnw : nullWavepacket =ᵐ[lorentzNullMeasure] nullWaveFn := nullWaveFn_memLp.coeFn_toLp
  let rep : (Fin 3 → ℝ) → ℂ := (Lp.aestronglyMeasurable (T nullWavepacket)).mk _
  let a : (Fin 3 → ℝ) → ℂ := fun q => if q = 0 then 0 else rep q / nullWaveFn q
  have ha_m : Measurable a := Measurable.ite (measurableSet_singleton 0) measurable_const ((Lp.aestronglyMeasurable (T nullWavepacket)).stronglyMeasurable_mk.measurable.div continuous_nullWaveFn.measurable)
  have ha_eq (ψ : WignerMasslessL2) : T ψ =ᵐ[lorentzNullMeasure] fun q => a q * ψ q := by
    have hcl := isClosed_ae_eq_pointwise T (fun q z => a q * z) fun q => continuous_const.mul continuous_id
    have hmem : ψ ∈ closure {χ : WignerMasslessL2 | T χ =ᵐ[lorentzNullMeasure] fun q => a q * χ q} := Metric.mem_closure_iff.mpr fun ε hε => by
      obtain ⟨f, hf_mem, hf_supp, hf_sub, hf_cont, hdist⟩ := exists_hasCompactSupport_subset_nullRegOpen_dist_lt ψ hε; refine ⟨hf_mem.toLp f, ?_, by rwa [dist_eq_norm]⟩
      let h : (Fin 3 → ℝ) → ℂ := fun q => if q = 0 then 0 else f q / nullWaveFn q
      have hh_c : Continuous h := continuous_iff_continuousAt.mpr fun q => by
        by_cases hq : q = 0
        · subst hq; exact (continuousAt_const (y := (0 : ℂ))).congr (Filter.eventuallyEq_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds fun hm => (ne_zero_of_mem_nullRegOpen (hf_sub hm)) rfl) fun x hx => by simp [h, image_eq_zero_of_notMem_tsupport hx])
        · exact (hf_cont.continuousAt.div continuous_nullWaveFn.continuousAt (hnull_ne q hq)).congr (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hq) fun x hx => by simp [h, show x ≠ 0 from hx])
      have hh_s : HasCompactSupport h := hf_supp.of_isClosed_subset (isClosed_tsupport h) (closure_minimal (fun q hq => subset_tsupport f fun hf0 => hq (by simp [h, hf0])) (isClosed_tsupport f))
      obtain ⟨M, hM⟩ := hh_s.exists_bound_of_continuous hh_c
      have hmul_eq : hf_mem.toLp f = mulLp h hh_c.measurable ⟨M, hM⟩ nullWavepacket := Lp.ext (by filter_upwards [hf_mem.coeFn_toLp, mulLp_coeFn h _ _ nullWavepacket, hnw, hne0] with q h1 h2 h3 hq0; rw [h1, h2, h3]; simp [h, hq0, div_mul_cancel₀ _ (hnull_ne q hq0)])
      filter_upwards [mulLp_coeFn h hh_c.measurable ⟨M, hM⟩ (T nullWavepacket), (Lp.aestronglyMeasurable (T nullWavepacket)).ae_eq_mk, hf_mem.coeFn_toLp, hne0] with q h1 h2 h3 hq0
      rw [show (T (hf_mem.toLp f)) q = (mulLp h hh_c.measurable ⟨M, hM⟩ (T nullWavepacket)) q by rw [hmul_eq, commMul_hasCompactSupport T hT_exp hh_c hh_s ⟨M, hM⟩ nullWavepacket], h1, h2, h3]; simp only [h, a, hq0, ↓reduceIte, smul_eq_mul]; ring
    rwa [hcl.closure_eq] at hmem
  have ha_inv (B : SL2C) : ∀ᵐ q ∂volume, a (boostSpatialNull B q) = a q := by
    rw [← lorentzNullMeasure_ae_iff_volume]; have hcomm := congr_arg (fun L : WignerMasslessL2 →L[ℂ] WignerMasslessL2 => L nullWavepacket) (hT (poincareRot B))
    have h3 : ∀ᵐ q ∂lorentzNullMeasure, a q * (wignerMasslessMultiplier k (poincareRot B) q * nullWavepacket (boostSpatialNull B⁻¹ q)) = wignerMasslessMultiplier k (poincareRot B) q * (a (boostSpatialNull B⁻¹ q) * nullWavepacket (boostSpatialNull B⁻¹ q)) := by
      filter_upwards [ha_eq (wignerMasslessL2Rep k (poincareRot B) nullWavepacket), wignerMasslessL2Op_coeFn k (poincareRot B) nullWavepacket, wignerMasslessL2Op_coeFn k (poincareRot B) (T nullWavepacket), (measurePreserving_boostSpatialNull B⁻¹).quasiMeasurePreserving.ae_eq_comp (ha_eq nullWavepacket)] with q h1 h2 h3 h4
      have hEq : (T (wignerMasslessL2Rep k (poincareRot B) nullWavepacket)) q = (wignerMasslessL2Rep k (poincareRot B) (T nullWavepacket)) q := congr_arg (fun χ : WignerMasslessL2 => χ q) hcomm
      rw [h1] at hEq; change a q * (wignerMasslessL2Op k (poincareRot B) nullWavepacket) q = (wignerMasslessL2Op k (poincareRot B) (T nullWavepacket)) q at hEq; rw [h2, h3] at hEq
      change a q * (wignerMasslessMultiplier k (poincareRot B) q * nullWavepacket (boostSpatialNull B⁻¹ q)) = wignerMasslessMultiplier k (poincareRot B) q * (T nullWavepacket) (boostSpatialNull B⁻¹ q) at hEq; simp only [Function.comp_apply] at h4; rwa [h4] at hEq
    filter_upwards [(measurePreserving_boostSpatialNull B).quasiMeasurePreserving.ae_eq_comp h3, hnw, hne0] with q hq hψ hq0; simp only [Function.comp_apply] at hq
    rw [show boostSpatialNull B⁻¹ (boostSpatialNull B q) = q by rw [← Function.comp_apply (f := boostSpatialNull B⁻¹), ← boostSpatialNull_mul, inv_mul_cancel, boostSpatialNull_one]; rfl, hψ] at hq
    have hw : wignerMasslessMultiplier k (poincareRot B) (boostSpatialNull B q) ≠ 0 := norm_ne_zero_iff.mp (by rw [wignerMasslessMultiplier_norm]; norm_num)
    exact mul_right_cancel₀ (mul_ne_zero hw (hnull_ne q hq0)) (by linear_combination hq)
  let actNull : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z => if z ∈ posHalfSpace ×ˢ Set.univ then boostSpatialNull (lowerBoost z.1) z.2 else 0
  have hact_m : Measurable actNull := measurable_ite_of_continuousOn_open (isOpen_posHalfSpace.prod isOpen_univ) (continuous_boostSpatialNull_joint.comp_continuousOn ((continuousOn_lowerBoost.comp continuous_fst.continuousOn fun _ hz => hz.1).prodMk continuous_snd.continuousOn)) 0
  have hfub : ∀ᵐ q ∂(volume : Measure (Fin 3 → ℝ)), ∀ᵐ v ∂(volume.restrict posHalfSpace), a (actNull (v, q)) = a q :=
    (Measure.ae_ae_comm (μ := volume.restrict posHalfSpace) (ν := (volume : Measure (Fin 3 → ℝ))) (p := fun v q => a (actNull (v, q)) = a q) (measurableSet_eq_fun (ha_m.comp hact_m) (ha_m.comp measurable_snd))).mp
      (by rw [ae_restrict_iff' isOpen_posHalfSpace.measurableSet]; exact ae_of_all _ fun v hv => (ha_inv (lowerBoost v)).mono fun q hq => by simpa [actNull, hv] using hq)
  have hnull_reg : ∀ᵐ q ∂(volume : Measure (Fin 3 → ℝ)), q ∈ nullRegOpen := lorentzNullMeasure_ae_iff_volume.mp (by rw [ae_iff]; exact lorentzNullMeasure_compl_nullRegOpen)
  obtain ⟨q₀, hq₀_fub, hq₀_reg⟩ := (hfub.and hnull_reg).exists; have hq₀_pos : 0 < lightConeEnergy q₀ + q₀ 2 := (nullRegOpen_iff q₀).mp hq₀_reg
  have hq₀_orb : ∀ᵐ v ∂(volume.restrict posHalfSpace), a (orbitChart 0 ![(lightConeEnergy q₀ + q₀ 2) * v 0 + q₀ 0, (lightConeEnergy q₀ + q₀ 2) * v 1 + q₀ 1, (lightConeEnergy q₀ + q₀ 2) * v 2]) = a q₀ := by
    rw [ae_restrict_iff' isOpen_posHalfSpace.measurableSet] at hq₀_fub ⊢; filter_upwards [hq₀_fub] with v hv hvpos
    have h0 := ne_zero_of_mem_nullRegOpen hq₀_reg
    have hsp : boostSpatialNull (lowerBoost v) q₀ = orbitChart 0 ![(lightConeEnergy q₀ + q₀ 2) * v 0 + q₀ 0, (lightConeEnergy q₀ + q₀ 2) * v 1 + q₀ 1, (lightConeEnergy q₀ + q₀ 2) * v 2] := by
      have h1 := sl2Act_lowerBoost_spatial (m := 0) (p := (lightConeChart q₀ h0).1) (by simpa using (lightConeChart q₀ h0).2.1) (by rw [lightConeChart_zero h0, show (lightConeChart q₀ h0).1 3 = q₀ 2 from lightConeChart_succ h0 2]; exact hq₀_pos) hvpos
      rw [show boostSpatialNull (lowerBoost v) q₀ = fun i : Fin 3 => sl2Act (lowerBoost v) (lightConeChart q₀ h0).1 i.succ by simp [boostSpatialNull, h0, sl2ActLightCone]; rfl, h1, lightConeChart_zero h0, show (lightConeChart q₀ h0).1 1 = q₀ 0 from lightConeChart_succ h0 0, show (lightConeChart q₀ h0).1 2 = q₀ 1 from lightConeChart_succ h0 1, show (lightConeChart q₀ h0).1 3 = q₀ 2 from lightConeChart_succ h0 2]
    simpa [actNull, hvpos, hsp] using hv hvpos
  have ha_const : ∀ᵐ q ∂lorentzNullMeasure, a q = a q₀ := by
    have hreg := ae_of_ae_lowerBoost_orbit 0 hq₀_pos q₀ (P := fun q => a q = a q₀) (measurableSet_eq_fun ha_m measurable_const) hq₀_orb
    rw [lorentzNullMeasure_ae_iff_volume]; rw [show {q : Fin 3 → ℝ | 0 < Real.sqrt (0 ^ 2 + ∑ i : Fin 3, q i ^ 2) + q 2} = nullRegOpen from Set.ext fun q => by simp [nullRegOpen_iff, lightConeEnergy], ae_restrict_iff' isOpen_nullRegOpen.measurableSet] at hreg
    filter_upwards [hreg, hnull_reg] with q hq hr; exact hq hr
  exact ⟨a q₀, ContinuousLinearMap.ext fun ψ => Lp.ext (by filter_upwards [ha_eq ψ, ha_const, Lp.coeFn_smul (a q₀) ψ] with q h1 h2 h3; rw [h1, h2, _root_.smul_apply, ContinuousLinearMap.id_apply, h3, Pi.smul_apply, smul_eq_mul])⟩

/-- **Topological Irreducibility of Massless Helicity-`(k/2)` `L²` Poincaré Representations.** -/
theorem wignerMasslessL2_irreducible (k : ℤ) (V : Submodule ℂ WignerMasslessL2) [IsClosed (V : Set WignerMasslessL2)] (hinv : ∀ g : PoincareCover, ∀ v ∈ V, wignerMasslessL2Rep k g v ∈ V) : V = ⊥ ∨ V = ⊤ :=
  have : Nontrivial WignerMasslessL2 := ⟨⟨nullWavepacket, 0, nullWavepacket_ne_zero⟩⟩; irreducible_of_schur (wignerMasslessL2Rep k) (wignerMasslessL2_schur k) V hinv

/-! ### Section 4: Finite-Dimensional `SU(2)` Schur, Massive Spin-`j` `L²` Schur & Irreducibility -/

private lemma spinPoly_inj (n : ℕ) : Function.Injective (spinPoly n) := fun c₁ c₂ h => by
  ext k; have hc := congr_arg (fun P => extractSpin n P k) h
  have hex (c : SpinRep n) : extractSpin n (spinPoly n c) k = c k := by
    simp only [extractSpin, spinPoly, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single k (fun j _ hjk => by rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg, mul_zero]; intro heq; have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq; simp only [Finsupp.add_apply, Finsupp.single_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, zero_add] at h1; exact hjk (Fin.ext h1)) (by simp),
      mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
  rwa [hex c₁, hex c₂] at hc
private lemma spinPoly_su2SpinRep (n : ℕ) (R : SU2) (v : SpinRep n) : spinPoly n (su2SpinRep n R v) = MvPolynomial.aeval ![MvPolynomial.C (R.1.1 0 0) * MvPolynomial.X 0 + MvPolynomial.C (R.1.1 1 0) * MvPolynomial.X 1, MvPolynomial.C (R.1.1 0 1) * MvPolynomial.X 0 + MvPolynomial.C (R.1.1 1 1) * MvPolynomial.X 1] (spinPoly n v) := spinPoly_spinAction n R.1.1 v
private def rotZSU2 (θ : ℝ) : SU2 := ⟨rotZ θ, rotZ_mem_su2 θ⟩
private def rotYHalfPiSU2 : SU2 :=
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hs2 : s * s = (2 : ℂ)⁻¹ := by have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := (by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)); dsimp only [s]; rw [← mul_inv, ← sq, h2]
  ⟨⟨!![s, s; -s, s], by rw [Matrix.det_fin_two]; simp; linear_combination 2 * hs2⟩, by change !![s, s; -s, s] * !![s, s; -s, s]ᴴ = 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, s] <;> linear_combination 2 * hs2⟩
private lemma su2SpinRep_rotZ_single (n : ℕ) (θ : ℝ) (k : Fin (n + 1)) :
    su2SpinRep n (rotZSU2 θ) (Pi.single k (1 : ℂ)) = Complex.exp (I * (((n : ℝ) - 2 * (k.1 : ℝ)) * (θ / 2) : ℝ)) • Pi.single k (1 : ℂ) := by
  apply spinPoly_inj n; rw [spinPoly_su2SpinRep]; unfold spinPoly
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same, Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, map_one, one_mul, map_mul, rotZSU2, rotZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val_fin_one, map_zero, zero_mul, add_zero, zero_add]
  rw [map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, ← map_pow]
  rw [show Complex.exp (I * (((n : ℝ) - 2 * (k.1 : ℝ)) * (θ / 2) : ℝ)) = Complex.exp (I * ((θ / 2 : ℝ) : ℂ)) ^ (n - k.1) * Complex.exp (-(I * ((θ / 2 : ℝ) : ℂ))) ^ k.1 by rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; rw [Nat.cast_sub (Nat.le_of_lt_succ k.2)]; push_cast; ring, map_mul]; ring
private lemma su2SpinRep_rotYHalfPi_single0 (n : ℕ) (k : Fin (n + 1)) : su2SpinRep n rotYHalfPiSU2 (Pi.single (0 : Fin (n + 1)) (1 : ℂ)) k ≠ 0 := by
  have hsingle : Pi.single (0 : Fin (n + 1)) (1 : ℂ) = coherentSpin n ![1, 0] := by ext j; by_cases hj : j = 0 <;> [(subst hj; simp [coherentSpin]); simp [Pi.single_eq_of_ne hj, coherentSpin, zero_pow (fun h => hj (Fin.ext h))]]
  have hact : su2SpinRep n rotYHalfPiSU2 (coherentSpin n ![1, 0]) = coherentSpin n (rotYHalfPiSU2.1.1 *ᵥ ![1, 0]) := by
    apply spinPoly_inj n
    have hcoh (u : Fin 2 → ℂ) : spinPoly n (coherentSpin n u) = (MvPolynomial.C (u 1) * MvPolynomial.X 1 + MvPolynomial.C (u 0) * MvPolynomial.X 0) ^ n := by
      rw [add_pow]; unfold spinPoly coherentSpin; rw [Fin.sum_univ_eq_sum_range (fun k => MvPolynomial.C ((n.choose k : ℂ) * u 0 ^ (n - k) * u 1 ^ k) * MvPolynomial.X 0 ^ (n - k) * MvPolynomial.X 1 ^ k) (n + 1)]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, mul_pow, ← map_pow, ← map_pow]; simp only [map_mul, map_natCast]; ring
    rw [spinPoly_su2SpinRep, hcoh, hcoh, map_pow]; congr 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hsingle, hact, coherentSpin]; have hs_ne : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  rw [show (rotYHalfPiSU2.1.1 *ᵥ ![1, 0]) 0 = (Real.sqrt 2 : ℂ)⁻¹ by simp [rotYHalfPiSU2, Matrix.mulVec, dotProduct, Fin.sum_univ_two], show (rotYHalfPiSU2.1.1 *ᵥ ![1, 0]) 1 = -(Real.sqrt 2 : ℂ)⁻¹ by simp [rotYHalfPiSU2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ k.2)).ne') (pow_ne_zero _ hs_ne)) (pow_ne_zero _ (neg_ne_zero.mpr hs_ne))

/-- **Finite-Dimensional `SU(2)` Schur's Lemma on `SpinHilb n`.** -/
theorem su2SpinHilbRep_schur (n : ℕ) (L : SpinHilb n →ₗ[ℂ] SpinHilb n)
    (hL : ∀ R : SU2, L.comp (su2SpinHilbRep n R).toLinearMap = (su2SpinHilbRep n R).toLinearMap.comp L) : ∃ c : ℂ, L = c • LinearMap.id := by
  let M : SpinRep n →ₗ[ℂ] SpinRep n := (spinEquiv n).symm.toLinearMap.comp (L.comp (spinEquiv n).toLinearMap)
  have hM (R : SU2) : M.comp (su2SpinRep n R) = (su2SpinRep n R).comp M := LinearMap.ext fun v => by simpa [M, su2SpinHilbRep] using congr_arg (fun f : SpinHilb n →ₗ[ℂ] SpinHilb n => (spinEquiv n).symm (f (spinEquiv n v))) (hL R)
  set θ : ℝ := 2 * Real.pi / ((n : ℝ) + 2); let lam (k : Fin (n + 1)) : ℂ := Complex.exp (I * (((n : ℝ) - 2 * (k.1 : ℝ)) * (θ / 2) : ℝ))
  have hlam_inj : Function.Injective lam := fun j k hjk => by
    let α (i : Fin (n + 1)) : ℝ := ((n : ℝ) - 2 * (i.1 : ℝ)) * (θ / 2)
    have hα_lt (i : Fin (n + 1)) : -Real.pi < α i ∧ α i ≤ Real.pi := by
      have hi : (i.1 : ℝ) ≤ n := (by exact_mod_cast Nat.le_of_lt_succ i.2); have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [show α i = (((n : ℝ) - 2 * (i.1 : ℝ)) / ((n : ℝ) + 2)) * Real.pi by dsimp only [α, θ]; ring]
      exact ⟨by have := (lt_div_iff₀ hden).mpr (show -1 * ((n : ℝ) + 2) < (n : ℝ) - 2 * (i.1 : ℝ) by linarith); nlinarith [Real.pi_pos],
        by have := (div_le_iff₀ hden).mpr (show (n : ℝ) - 2 * (i.1 : ℝ) ≤ 1 * ((n : ℝ) + 2) by linarith [Nat.cast_nonneg (α := ℝ) i.1]); nlinarith [Real.pi_pos]⟩
    have heq : α j = α k := by rw [← Circle.arg_exp (hα_lt j).1 (hα_lt j).2, ← Circle.arg_exp (hα_lt k).1 (hα_lt k).2, show Circle.exp (α j) = Circle.exp (α k) from Subtype.ext (by simpa only [Circle.coe_exp, mul_comm I, lam, α] using hjk)]
    exact Fin.ext (Nat.cast_injective (by linarith [mul_right_cancel₀ (show (0 : ℝ) < θ / 2 by dsimp only [θ]; positivity).ne' heq] : (j.1 : ℝ) = (k.1 : ℝ)))
  have hdiag (j k : Fin (n + 1)) (hjk : j ≠ k) : M (Pi.single k (1 : ℂ)) j = 0 := by
    have hcomm := congr_fun (congr_arg (fun f => f (Pi.single k (1 : ℂ))) (hM (rotZSU2 θ))) j; simp only [LinearMap.comp_apply, su2SpinRep_rotZ_single, map_smul, Pi.smul_apply, smul_eq_mul] at hcomm
    have hrhs : (su2SpinRep n (rotZSU2 θ) (M (Pi.single k (1 : ℂ)))) j = lam j * M (Pi.single k (1 : ℂ)) j := by
      have hd : M (Pi.single k (1 : ℂ)) = ∑ m : Fin (n + 1), M (Pi.single k (1 : ℂ)) m • Pi.single m (1 : ℂ) := by ext m; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hd]
      simp only [map_sum, map_smul, su2SpinRep_rotZ_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_eq_single j (fun m _ hm => by simp [Pi.single_eq_of_ne hm.symm]) (by simp)]; simp [lam, mul_comm]
    rw [hrhs] at hcomm; exact (mul_eq_zero.mp (show (lam k - lam j) * M (Pi.single k 1) j = 0 by linear_combination hcomm)).resolve_left (sub_ne_zero.mpr fun h => hjk (hlam_inj h).symm)
  let d (k : Fin (n + 1)) : ℂ := M (Pi.single k (1 : ℂ)) k
  have hM_diag (v : SpinRep n) (j : Fin (n + 1)) : M v j = d j * v j := by
    have hv : v = ∑ k : Fin (n + 1), v k • Pi.single k (1 : ℂ) := by ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_eq_single j (fun k _ hk => by rw [hdiag j k hk.symm, mul_zero]) (by simp)]; simp [d, mul_comm]
  have hd_eq (k : Fin (n + 1)) : d k = d 0 := by
    have hcomm := congr_fun (congr_arg (fun f => f (Pi.single (0 : Fin (n + 1)) (1 : ℂ))) (hM rotYHalfPiSU2)) k; simp only [LinearMap.comp_apply, hM_diag] at hcomm
    rw [show M (Pi.single (0 : Fin (n + 1)) (1 : ℂ)) = d 0 • Pi.single (0 : Fin (n + 1)) (1 : ℂ) by ext j; rw [hM_diag]; by_cases hj : j = 0 <;> simp [hj], map_smul, Pi.smul_apply, smul_eq_mul] at hcomm
    exact mul_right_cancel₀ (su2SpinRep_rotYHalfPi_single0 n k) hcomm
  exact ⟨d 0, LinearMap.ext fun v => (spinEquiv n).symm.injective (by ext k; rw [show (spinEquiv n).symm (L v) k = M ((spinEquiv n).symm v) k by simp [M], hM_diag, hd_eq k]; simp)⟩

private lemma massShellChart_zero_eq_restPoint {m : ℝ} (hm : 0 < m) : massShellChart hm 0 = restPoint hm := by
  apply Subtype.ext; ext μ; fin_cases μ <;> [simp [massShellChart_zero, massShellEnergy, restPoint, massiveRep, Real.sqrt_sq hm.le]; exact massShellChart_succ hm 0 0; exact massShellChart_succ hm 0 1; exact massShellChart_succ hm 0 2]
private lemma continuous_su2_inv : Continuous (Inv.inv : SU2 → SU2) := continuous_induced_rng.mpr (continuous_inv.comp continuous_subtype_val)
private def spinBasis (n : ℕ) (k : Fin (n + 1)) : SpinHilb n := WithLp.toLp 2 (Pi.single k (1 : ℂ))
private def spinMat (n : ℕ) (R : SU2) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j => (su2SpinHilbRep n R (spinBasis n j)).ofLp i
private lemma spinMat_mulVec (n : ℕ) (R : SU2) (v : SpinHilb n) : WithLp.toLp 2 (spinMat n R *ᵥ v.ofLp) = su2SpinHilbRep n R v := by
  have hv : v = ∑ j : Fin (n + 1), v.ofLp j • spinBasis n j := by ext i; simp [spinBasis, Pi.single_apply]
  ext i; conv_rhs => rw [hv]
  simp [spinMat, Matrix.mulVec, dotProduct, map_sum, map_smul, mul_comm]
private lemma spinMat_mul (n : ℕ) (R₁ R₂ : SU2) : spinMat n (R₁ * R₂) = spinMat n R₁ * spinMat n R₂ := by
  ext i j; have h1 : WithLp.toLp 2 ((spinMat n R₁ * spinMat n R₂) *ᵥ (spinBasis n j).ofLp) = su2SpinHilbRep n (R₁ * R₂) (spinBasis n j) := by rw [← Matrix.mulVec_mulVec, spinMat_mulVec, spinMat_mulVec, map_mul]; rfl
  simpa [spinMat, Matrix.mulVec, dotProduct, spinBasis, Pi.single_apply] using (congr_arg (fun v : SpinHilb n => v.ofLp i) h1).symm
private lemma spinMat_one (n : ℕ) : spinMat n 1 = 1 := by ext i j; simp [spinMat, spinBasis, Matrix.one_apply]
private lemma continuous_spinMat_entry (n : ℕ) (i j : Fin (n + 1)) : Continuous fun R : SU2 => spinMat n R i j := by
  have hm : (0 : ℝ) < 1 := zero_lt_one; have hrest := massShellChart_zero_eq_restPoint hm
  have hval : (fun R : SU2 => spinMat n R i j) = fun R => (wignerFiberUnitary hm n (poincareRot R.1) 0 (spinBasis n j)).ofLp i := funext fun R => by
    have hfix : boostSpatial hm R.1⁻¹ 0 = 0 := by unfold boostSpatial; rw [hrest, show sl2ActMassShell R.1⁻¹ (restPoint hm) = restPoint hm from Subtype.ext ((stabilizer_massive_eq_SU2 hm.ne' R.1⁻¹).mpr (SU2Subgroup.inv_mem R.2)), ← hrest, spatialOfMassShell_massShellChart]
    have hwig : wignerRotSU2 hm R.1 (massShellChart hm (boostSpatial hm R.1⁻¹ 0)) = R := by rw [hfix, hrest]; exact Subtype.ext (wignerRot_at_rest_su2 hm R.2)
    rw [show wignerFiberUnitary hm n (poincareRot R.1) 0 (spinBasis n j) = su2SpinHilbRep n R (spinBasis n j) by unfold wignerFiberUnitary; simp only [LinearIsometry.coe_mk, LinearIsometry.coe_toLinearMap, poincareRot, minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, hwig]]; rfl
  rw [hval]; exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) => ℂ))).comp ((continuous_wignerFiberUnitary_apply_joint hm n (spinBasis n j)).comp (f := fun R : SU2 => (poincareRot R.1, (0 : Fin 3 → ℝ))) ((continuous_poincareRot.comp continuous_subtype_val).prodMk continuous_const))
private lemma continuous_matConj {X : Type*} [TopologicalSpace X] {n : ℕ} {W : X → SU2} {M : X → Fin (n + 1) → Fin (n + 1) → ℂ} (hW : Continuous W) (hM : Continuous M) : Continuous fun x => fun i j => (spinMat n (W x) * Matrix.of (M x) * spinMat n (W x)⁻¹) i j := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  rw [show (fun x => (spinMat n (W x) * Matrix.of (M x) * spinMat n (W x)⁻¹) i j) = fun x => ∑ l : Fin (n + 1), (∑ k : Fin (n + 1), spinMat n (W x) i k * M x k l) * spinMat n (W x)⁻¹ l j from funext fun x => by simp only [Matrix.mul_apply, Matrix.of_apply]]
  exact continuous_finsetSum _ fun l _ => (continuous_finsetSum _ fun k _ => ((continuous_spinMat_entry n i k).comp hW).mul ((continuous_apply l).comp ((continuous_apply k).comp hM))).mul ((continuous_spinMat_entry n l j).comp (continuous_su2_inv.comp hW))
private def gaussScalar (q : Fin 3 → ℝ) : ℂ := Complex.ofReal (Real.exp (-(∑ i : Fin 3, q i ^ 2)))
private lemma gaussScalar_ne_zero (q : Fin 3 → ℝ) : gaussScalar q ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
private lemma continuous_gaussScalar : Continuous gaussScalar := Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).neg)
private lemma gaussVec_memLp {m : ℝ} (hm : 0 < m) (n : ℕ) (j : Fin (n + 1)) : MemLp (fun q => gaussScalar q • spinBasis n j) 2 (lorentzInvMeasure m) := by
  refine ⟨(continuous_gaussScalar.smul continuous_const).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]; simp only [ENNReal.toReal_ofNat, one_div]; refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hnorm (q : Fin 3 → ℝ) : ‖gaussScalar q • spinBasis n j‖ = Real.exp (-(∑ i : Fin 3, q i ^ 2)) := by rw [norm_smul, show ‖spinBasis n j‖ = 1 by rw [EuclideanSpace.norm_eq, Finset.sum_eq_single j (fun k _ hk => by simp only [spinBasis, WithLp.ofLp_toLp, Pi.single_eq_of_ne hk, norm_zero, sq, mul_zero]) (by simp)]; simp [spinBasis], mul_one, gaussScalar, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hint : Integrable (fun q : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-2 * q i ^ 2)) volume := by rw [volume_pi]; exact Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ)) (f := fun _ x => Real.exp (-2 * x ^ 2)) fun _ => integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have hle : (∫⁻ q : Fin 3 → ℝ, ‖gaussScalar q • spinBasis n j‖ₑ ^ (2 : ℝ) ∂lorentzInvMeasure m) ≤ ENNReal.ofReal (1 / (2 * m)) * ∫⁻ q : Fin 3 → ℝ, ENNReal.ofReal (∏ i : Fin 3, Real.exp (-2 * q i ^ 2)) ∂volume := by
    refine (lintegral_mono' (lorentzInvMeasure_le_volume hm) le_rfl).trans ?_; rw [lintegral_smul_measure]; refine mul_le_mul_of_nonneg_left (lintegral_mono fun q : Fin 3 → ℝ => ?_) bot_le
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm]; exact ENNReal.ofReal_le_ofReal (le_of_eq (by rw [← Real.exp_nat_mul, Fin.sum_univ_three, Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add]; congr 1; ring))
  exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (lintegral_mono fun q : Fin 3 → ℝ => by rw [← ofReal_norm, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]) hint.hasFiniteIntegral))).ne
private lemma massive_fubini_continuous {m : ℝ} (hm : 0 < m) (n : ℕ) (A : (Fin 3 → ℝ) → (Fin (n + 1) → Fin (n + 1) → ℂ)) (hA_m : Measurable A)
    (hA_equiv : ∀ B : SL2C, ∀ᵐ q ∂volume, Matrix.of (A (boostSpatial hm B q)) = spinMat n (wignerRotSU2 hm B (massShellChart hm q)) * Matrix.of (A q) * spinMat n (wignerRotSU2 hm B (massShellChart hm q))⁻¹) :
    ∃ A_cont : (Fin 3 → ℝ) → (Fin (n + 1) → Fin (n + 1) → ℂ), Continuous A_cont ∧ A =ᵐ[volume] A_cont := by
  classical
  let U : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := posHalfSpace ×ˢ Set.univ; have hU : IsOpen U := isOpen_posHalfSpace.prod isOpen_univ
  let actM : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z => if z ∈ U then boostSpatial hm (lowerBoost z.1) z.2 else 0
  have hactM_m : Measurable actM := measurable_ite_of_continuousOn_open hU ((continuous_boostSpatial_joint hm).comp_continuousOn ((continuousOn_lowerBoost.comp continuous_fst.continuousOn fun _ hz => hz.1).prodMk continuous_snd.continuousOn)) 0
  have hW_c : ContinuousOn (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => wignerRotSU2 hm (lowerBoost z.1) (massShellChart hm z.2)) U := (continuous_wignerRotSU2_joint hm).comp_continuousOn (f := fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (lowerBoost z.1, z.2)) ((continuousOn_lowerBoost.comp continuous_fst.continuousOn fun _ hz => hz.1).prodMk continuous_snd.continuousOn)
  let S (i k : Fin (n + 1)) (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℂ := if z ∈ U then spinMat n (wignerRotSU2 hm (lowerBoost z.1) (massShellChart hm z.2)) i k else 0
  let Si (l j : Fin (n + 1)) (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℂ := if z ∈ U then spinMat n (wignerRotSU2 hm (lowerBoost z.1) (massShellChart hm z.2))⁻¹ l j else 0
  let conjM (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i j : Fin (n + 1)) : ℂ := ∑ l : Fin (n + 1), (∑ k : Fin (n + 1), S i k z * A z.2 k l) * Si l j z
  have hconjM_m : Measurable conjM := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => Finset.measurable_sum _ fun l _ =>
    (Finset.measurable_sum _ fun k _ => (measurable_ite_of_continuousOn_open hU ((continuous_spinMat_entry n i k).comp_continuousOn hW_c) 0).mul (((measurable_pi_apply l).comp ((measurable_pi_apply k).comp hA_m)).comp measurable_snd)).mul (measurable_ite_of_continuousOn_open hU ((continuous_spinMat_entry n l j).comp_continuousOn (continuous_su2_inv.comp_continuousOn hW_c)) 0)
  have hfub : ∀ᵐ q ∂(volume : Measure (Fin 3 → ℝ)), ∀ᵐ v ∂(volume.restrict posHalfSpace), A (actM (v, q)) = conjM (v, q) :=
    (Measure.ae_ae_comm (μ := volume.restrict posHalfSpace) (ν := (volume : Measure (Fin 3 → ℝ))) (p := fun v q => A (actM (v, q)) = conjM (v, q)) (measurableSet_eq_fun (hA_m.comp hactM_m) hconjM_m)).mp
      (by rw [ae_restrict_iff' isOpen_posHalfSpace.measurableSet]; exact ae_of_all _ fun v hv => (hA_equiv (lowerBoost v)).mono fun q hq => by ext i j; have hmem : (v, q) ∈ U := ⟨hv, trivial⟩; simpa [actM, conjM, S, Si, hmem, Matrix.mul_apply] using congr_fun (congr_fun hq i) j)
  obtain ⟨q₀, hq₀⟩ := hfub.exists
  have hE_gt (p : Fin 3 → ℝ) : 0 < massShellEnergy m p + p 2 := by have hlt : |p 2| < massShellEnergy m p := (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [Fin.sum_univ_three]; nlinarith [sq_pos_of_pos hm, sq_nonneg (p 0), sq_nonneg (p 1)])); linarith [(abs_lt.mp hlt).1]
  set s₀ : ℝ := massShellEnergy m q₀ + q₀ 2; have hs₀ : 0 < s₀ := hE_gt q₀
  let invOrb (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![(p 0 - q₀ 0) / s₀, (p 1 - q₀ 1) / s₀, (massShellEnergy m p + p 2) / s₀]
  have hinvOrb_c : Continuous invOrb := continuous_pi fun i => by fin_cases i <;> first | exact ((continuous_apply _).sub continuous_const).div_const _ | exact ((continuous_massShellEnergy m).add (continuous_apply (2 : Fin 3))).div_const s₀
  let A_cont (p : Fin 3 → ℝ) : Fin (n + 1) → Fin (n + 1) → ℂ := fun i j => (spinMat n (wignerRotSU2 hm (lowerBoost (invOrb p)) (massShellChart hm q₀)) * Matrix.of (A q₀) * spinMat n (wignerRotSU2 hm (lowerBoost (invOrb p)) (massShellChart hm q₀))⁻¹) i j
  have hA_cont_c : Continuous A_cont := continuous_matConj ((continuous_wignerRotSU2_joint hm).comp (f := fun p : Fin 3 → ℝ => (lowerBoost (invOrb p), q₀)) ((continuousOn_lowerBoost.comp_continuous hinvOrb_c fun p => div_pos (hE_gt p) hs₀).prodMk continuous_const)) continuous_const
  refine ⟨A_cont, hA_cont_c, ?_⟩
  have horb : ∀ᵐ v ∂(volume.restrict posHalfSpace), A (orbitChart m ![s₀ * v 0 + q₀ 0, s₀ * v 1 + q₀ 1, s₀ * v 2]) = A_cont (orbitChart m ![s₀ * v 0 + q₀ 0, s₀ * v 1 + q₀ 1, s₀ * v 2]) := by
    rw [ae_restrict_iff' isOpen_posHalfSpace.measurableSet] at hq₀ ⊢; filter_upwards [hq₀] with v hv hvpos
    have hsp : boostSpatial hm (lowerBoost v) q₀ = orbitChart m ![s₀ * v 0 + q₀ 0, s₀ * v 1 + q₀ 1, s₀ * v 2] := by
      have h1 := sl2Act_lowerBoost_spatial (m := m) (p := (massShellChart hm q₀).1) (massShellChart hm q₀).2.1 (by rw [massShellChart_zero hm q₀, show (massShellChart hm q₀).1 3 = q₀ 2 from massShellChart_succ hm q₀ 2]; exact hs₀) hvpos
      rw [show boostSpatial hm (lowerBoost v) q₀ = fun i : Fin 3 => sl2Act (lowerBoost v) (massShellChart hm q₀).1 i.succ from rfl, h1, massShellChart_zero hm q₀, show (massShellChart hm q₀).1 1 = q₀ 0 from massShellChart_succ hm q₀ 0, show (massShellChart hm q₀).1 2 = q₀ 1 from massShellChart_succ hm q₀ 1, show (massShellChart hm q₀).1 3 = q₀ 2 from massShellChart_succ hm q₀ 2]
    have hinv_eq : invOrb (orbitChart m ![s₀ * v 0 + q₀ 0, s₀ * v 1 + q₀ 1, s₀ * v 2]) = v := by
      have h := orbitChartInv_orbitChart m (u := ![s₀ * v 0 + q₀ 0, s₀ * v 1 + q₀ 1, s₀ * v 2]) (mul_pos hs₀ hvpos)
      ext i; have hi := congr_fun h i; fin_cases i <;> [simp [invOrb, orbitChartInv] at hi ⊢; simp [invOrb, orbitChartInv] at hi ⊢; simp [invOrb, orbitChartInv, massShellEnergy] at hi ⊢] <;> (try rw [hi]; field_simp [hs₀.ne']; try linarith)
    have hmem : (v, q₀) ∈ U := ⟨hvpos, trivial⟩; simpa [actM, conjM, S, Si, A_cont, hmem, hsp, hinv_eq, Matrix.mul_apply] using hv hvpos
  change ∀ᵐ p ∂volume, A p = A_cont p; simpa [show {q : Fin 3 → ℝ | 0 < Real.sqrt (m ^ 2 + ∑ i : Fin 3, q i ^ 2) + q 2} = Set.univ from Set.eq_univ_of_forall hE_gt] using ae_of_ae_lowerBoost_orbit m hs₀ q₀ (P := fun p => A p = A_cont p) (measurableSet_eq_fun hA_m hA_cont_c.measurable) horb
private lemma massive_cont_equiv_implies_scalar {m : ℝ} (hm : 0 < m) (n : ℕ) (A A_cont : (Fin 3 → ℝ) → (Fin (n + 1) → Fin (n + 1) → ℂ)) (hA_cont_c : Continuous A_cont) (hA_ae_cont : A =ᵐ[volume] A_cont)
    (hA_equiv : ∀ B : SL2C, ∀ᵐ q ∂volume, Matrix.of (A (boostSpatial hm B q)) = spinMat n (wignerRotSU2 hm B (massShellChart hm q)) * Matrix.of (A q) * spinMat n (wignerRotSU2 hm B (massShellChart hm q))⁻¹) :
    ∃ c : ℂ, ∀ p : Fin 3 → ℝ, Matrix.of (A_cont p) = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  have hA_cont_equiv (B : SL2C) (q : Fin 3 → ℝ) : Matrix.of (A_cont (boostSpatial hm B q)) = spinMat n (wignerRotSU2 hm B (massShellChart hm q)) * Matrix.of (A_cont q) * spinMat n (wignerRotSU2 hm B (massShellChart hm q))⁻¹ := by
    let R (x : Fin 3 → ℝ) : Fin (n + 1) → Fin (n + 1) → ℂ := fun i j => (spinMat n (wignerRotSU2 hm B (massShellChart hm x)) * Matrix.of (A_cont x) * spinMat n (wignerRotSU2 hm B (massShellChart hm x))⁻¹) i j
    have hae : (fun x => A_cont (boostSpatial hm B x)) =ᵐ[volume] R := by
      change ∀ᵐ x ∂volume, A_cont (boostSpatial hm B x) = R x; rw [← lorentzInvMeasure_ae_iff_volume hm]
      filter_upwards [(measurePreserving_boostSpatial hm B).quasiMeasurePreserving.ae_eq_comp ((lorentzInvMeasure_ae_iff_volume hm).mpr hA_ae_cont), (lorentzInvMeasure_ae_iff_volume hm).mpr hA_ae_cont, (lorentzInvMeasure_ae_iff_volume hm).mpr (hA_equiv B)] with x hx1 hx2 hx3
      simp only [Function.comp_apply] at hx1; ext i j; rw [← hx1]; simpa [R, hx2] using congr_fun (congr_fun hx3 i) j
    exact Matrix.ext fun i j => congr_fun (congr_fun (congr_fun (Measure.eq_of_ae_eq hae (hA_cont_c.comp (continuous_boostSpatial hm B)) (continuous_matConj ((continuous_wignerRotSU2_joint hm).comp (f := fun x : Fin 3 → ℝ => (B, x)) (continuous_const.prodMk continuous_id)) hA_cont_c)) q) i) j
  have hrest := massShellChart_zero_eq_restPoint hm
  let L0 : SpinHilb n →ₗ[ℂ] SpinHilb n := ⟨⟨fun v => WithLp.toLp 2 (Matrix.of (A_cont 0) *ᵥ v.ofLp), fun _ _ => by ext i; simp [Matrix.mulVec_add]⟩, fun _ _ => by ext i; simp [Matrix.mulVec_smul]⟩
  have hL0_comm (R : SU2) : L0.comp (su2SpinHilbRep n R).toLinearMap = (su2SpinHilbRep n R).toLinearMap.comp L0 := by
    have hfix : boostSpatial hm R.1 0 = 0 := by unfold boostSpatial; rw [hrest, show sl2ActMassShell R.1 (restPoint hm) = restPoint hm from Subtype.ext ((stabilizer_massive_eq_SU2 hm.ne' R.1).mpr R.2), ← hrest, spatialOfMassShell_massShellChart]
    have heq0 := hA_cont_equiv R.1 0; rw [hfix, hrest, show wignerRotSU2 hm R.1 (restPoint hm) = R from Subtype.ext (wignerRot_at_rest_su2 hm R.2)] at heq0
    have hmul : Matrix.of (A_cont 0) * spinMat n R = spinMat n R * Matrix.of (A_cont 0) := by
      conv_lhs => rw [heq0]
      rw [Matrix.mul_assoc, ← spinMat_mul, inv_mul_cancel, spinMat_one, Matrix.mul_one]
    ext v i; simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, L0, LinearMap.coe_mk, AddHom.coe_mk]; rw [← spinMat_mulVec, ← spinMat_mulVec]; simp only [Matrix.mulVec_mulVec, hmul]
  obtain ⟨c, hc⟩ := su2SpinHilbRep_schur n L0 hL0_comm
  have hA0_scal : Matrix.of (A_cont 0) = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by ext i j; simpa [L0, spinBasis, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using congr_arg (fun v : SpinHilb n => v.ofLp i) (congr_arg (fun f : SpinHilb n →ₗ[ℂ] SpinHilb n => f (spinBasis n j)) hc)
  refine ⟨c, fun p => ?_⟩; have h := hA_cont_equiv (massiveBoost hm (massShellChart hm p)) 0
  rw [show boostSpatial hm (massiveBoost hm (massShellChart hm p)) 0 = p by unfold boostSpatial; rw [hrest, show sl2ActMassShell (massiveBoost hm (massShellChart hm p)) (restPoint hm) = massShellChart hm p from Subtype.ext (sl2Act_massiveBoost hm (massShellChart hm p)), spatialOfMassShell_massShellChart], hA0_scal] at h
  rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← spinMat_mul, mul_inv_cancel, spinMat_one]

/-- **Hilbert-Space Schur's Lemma for Massive Spin-`j` (`n = 2j`) `L²` Representations.** -/
theorem wignerMassiveL2_schur {m : ℝ} (hm : 0 < m) (n : ℕ) (T : WignerMassiveL2 m n →L[ℂ] WignerMassiveL2 m n)
    (hT : ∀ g : PoincareCover, T.comp (wignerMassiveL2Rep hm n g).toContinuousLinearMap = (wignerMassiveL2Rep hm n g).toContinuousLinearMap.comp T) :
    ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ (WignerMassiveL2 m n) := by
  have hT_exp (x : Fin 3 → ℝ) (ψ : WignerMassiveL2 m n) : T (mulLp (expPhase x) (measurable_expPhase x) (bounded_expPhase x) ψ) = mulLp (expPhase x) (measurable_expPhase x) (bounded_expPhase x) (T ψ) := by
    let a : Momentum := ![0, -x 0, -x 1, -x 2]
    have hU (χ : WignerMassiveL2 m n) : wignerMassiveL2Rep hm n (poincareTrans a) χ = mulLp (expPhase x) (measurable_expPhase x) (bounded_expPhase x) χ := Lp.ext (by
      filter_upwards [wignerMassiveL2Op_coeFn hm n (poincareTrans a) χ, mulLp_coeFn (expPhase x) _ _ χ] with q hq hmul
      change (wignerMassiveL2Op hm n (poincareTrans a) χ) q = _; rw [hq, hmul]; simp only [wignerFiberUnitary, poincareTrans, inv_one, boostSpatial_one, id_eq, wignerRotSU2_one, map_one, LinearIsometry.coe_mk, expPhase]
      rw [show minkDot a (massShellChart hm q).1 = ∑ i : Fin 3, x i * q i by unfold minkDot; simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, neg_mul, sub_neg_eq_add, Fin.sum_univ_three]; rw [show (massShellChart hm q).1 1 = q 0 from massShellChart_succ hm q 0, show (massShellChart hm q).1 2 = q 1 from massShellChart_succ hm q 1, show (massShellChart hm q).1 3 = q 2 from massShellChart_succ hm q 2]; ring]; rfl)
    have hc := congr_arg (fun L : WignerMassiveL2 m n →L[ℂ] WignerMassiveL2 m n => L ψ) (hT (poincareTrans a)); dsimp at hc; rwa [hU ψ, hU (T ψ)] at hc
  let ψg (j : Fin (n + 1)) : WignerMassiveL2 m n := (gaussVec_memLp hm n j).toLp _
  let rep (j : Fin (n + 1)) : (Fin 3 → ℝ) → SpinHilb n := (Lp.aestronglyMeasurable (T (ψg j))).mk _
  let A : (Fin 3 → ℝ) → (Fin (n + 1) → Fin (n + 1) → ℂ) := fun q i j => ((rep j q).ofLp i) / gaussScalar q
  have hA_m : Measurable A := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => (((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) => ℂ))).measurable.comp (Lp.aestronglyMeasurable (T (ψg j))).stronglyMeasurable_mk.measurable).div continuous_gaussScalar.measurable
  have hA_eq (ψ : WignerMassiveL2 m n) : T ψ =ᵐ[lorentzInvMeasure m] fun q => WithLp.toLp 2 (Matrix.of (A q) *ᵥ (ψ q).ofLp) := by
    have hcl := isClosed_ae_eq_pointwise T (fun q v => WithLp.toLp 2 (Matrix.of (A q) *ᵥ v.ofLp)) fun q => LinearMap.continuous_of_finiteDimensional (⟨⟨fun v : SpinHilb n => WithLp.toLp 2 (Matrix.of (A q) *ᵥ v.ofLp), fun _ _ => by ext i; simp [Matrix.mulVec_add]⟩, fun _ _ => by ext i; simp [Matrix.mulVec_smul]⟩ : SpinHilb n →ₗ[ℂ] SpinHilb n)
    have hmem : ψ ∈ closure {χ : WignerMassiveL2 m n | T χ =ᵐ[lorentzInvMeasure m] fun q => WithLp.toLp 2 (Matrix.of (A q) *ᵥ (χ q).ofLp)} := Metric.mem_closure_iff.mpr fun ε hε => by
      obtain ⟨f, hf_mem, hf_supp, hf_cont, hdist⟩ := exists_hasCompactSupport_massive_dist_lt hm n ψ hε; refine ⟨hf_mem.toLp f, ?_, by rwa [dist_eq_norm]⟩
      let h (j : Fin (n + 1)) (q : Fin 3 → ℝ) : ℂ := ((f q).ofLp j) / gaussScalar q
      have hh_c (j : Fin (n + 1)) : Continuous (h j) := (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp hf_cont).div continuous_gaussScalar gaussScalar_ne_zero
      have hh_s (j : Fin (n + 1)) : HasCompactSupport (h j) := hf_supp.of_isClosed_subset (isClosed_tsupport (h j)) (closure_minimal (fun q hq => subset_tsupport f fun hf0 => hq (by simp [h, hf0])) (isClosed_tsupport f))
      have hh_b (j : Fin (n + 1)) : ∃ M : ℝ, ∀ q, ‖h j q‖ ≤ M := (hh_s j).exists_bound_of_continuous (hh_c j)
      have coeFn_sum : ∀ (s : Finset (Fin (n + 1))) (g : Fin (n + 1) → WignerMassiveL2 m n), (∑ j ∈ s, g j : WignerMassiveL2 m n) =ᵐ[lorentzInvMeasure m] fun q => ∑ j ∈ s, (g j) q := fun s g => by
        classical induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero (SpinHilb n) 2 (lorentzInvMeasure m)
        | insert a s ha ih => simp only [Finset.sum_insert ha]; filter_upwards [Lp.coeFn_add (g a) (∑ j ∈ s, g j), ih] with q h1 h2; rw [h1, Pi.add_apply, h2]
      have hdecomp : hf_mem.toLp f = ∑ j : Fin (n + 1), mulLp (h j) (hh_c j).measurable (hh_b j) (ψg j) := Lp.ext (by
        have hterm (j : Fin (n + 1)) : mulLp (h j) (hh_c j).measurable (hh_b j) (ψg j) =ᵐ[lorentzInvMeasure m] fun q => ((f q).ofLp j) • spinBasis n j := by filter_upwards [mulLp_coeFn (h j) _ _ (ψg j), (gaussVec_memLp hm n j).coeFn_toLp] with q h1 h2; rw [h1, h2, smul_smul, div_mul_cancel₀ _ (gaussScalar_ne_zero q)]
        filter_upwards [hf_mem.coeFn_toLp, coeFn_sum Finset.univ (fun j => mulLp (h j) (hh_c j).measurable (hh_b j) (ψg j)), ae_all_iff.mpr hterm] with q h1 h2 h3; rw [h1, h2, Finset.sum_congr rfl fun j _ => h3 j]; ext i; simp [spinBasis, Pi.single_apply])
      have hT_sum : T (hf_mem.toLp f) = ∑ j : Fin (n + 1), mulLp (h j) (hh_c j).measurable (hh_b j) (T (ψg j)) := by rw [hdecomp, map_sum]; exact Finset.sum_congr rfl fun j _ => commMul_hasCompactSupport T hT_exp (hh_c j) (hh_s j) (hh_b j) (ψg j)
      have hterm2 (j : Fin (n + 1)) : mulLp (h j) (hh_c j).measurable (hh_b j) (T (ψg j)) =ᵐ[lorentzInvMeasure m] fun q => h j q • rep j q := by filter_upwards [mulLp_coeFn (h j) _ _ (T (ψg j)), (Lp.aestronglyMeasurable (T (ψg j))).ae_eq_mk] with q h1 h2; rw [h1, h2]
      filter_upwards [coeFn_sum Finset.univ (fun j => mulLp (h j) (hh_c j).measurable (hh_b j) (T (ψg j))), ae_all_iff.mpr hterm2, hf_mem.coeFn_toLp] with q h1 h2 h3
      rw [hT_sum, h1, Finset.sum_congr rfl fun j _ => h2 j, h3]; ext i; simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply, A, h]; exact Finset.sum_congr rfl fun j _ => by ring
    rwa [hcl.closure_eq] at hmem
  have hA_equiv (B : SL2C) : ∀ᵐ q ∂volume, Matrix.of (A (boostSpatial hm B q)) = spinMat n (wignerRotSU2 hm B (massShellChart hm q)) * Matrix.of (A q) * spinMat n (wignerRotSU2 hm B (massShellChart hm q))⁻¹ := by
    rw [← lorentzInvMeasure_ae_iff_volume hm]
    have hcol (j : Fin (n + 1)) : ∀ᵐ q ∂lorentzInvMeasure m, (Matrix.of (A (boostSpatial hm B q)) * spinMat n (wignerRotSU2 hm B (massShellChart hm q))) *ᵥ (spinBasis n j).ofLp = (spinMat n (wignerRotSU2 hm B (massShellChart hm q)) * Matrix.of (A q)) *ᵥ (spinBasis n j).ofLp := by
      have hcomm := congr_arg (fun L : WignerMassiveL2 m n →L[ℂ] WignerMassiveL2 m n => L (ψg j)) (hT (poincareRot B))
      have h3 : ∀ᵐ q ∂lorentzInvMeasure m, (Matrix.of (A q) * spinMat n (wignerRotSU2 hm B (massShellChart hm (boostSpatial hm B⁻¹ q)))) *ᵥ (ψg j (boostSpatial hm B⁻¹ q)).ofLp = (spinMat n (wignerRotSU2 hm B (massShellChart hm (boostSpatial hm B⁻¹ q))) * Matrix.of (A (boostSpatial hm B⁻¹ q))) *ᵥ (ψg j (boostSpatial hm B⁻¹ q)).ofLp := by
        filter_upwards [hA_eq (wignerMassiveL2Rep hm n (poincareRot B) (ψg j)), wignerMassiveL2Op_coeFn hm n (poincareRot B) (ψg j), wignerMassiveL2Op_coeFn hm n (poincareRot B) (T (ψg j)), (measurePreserving_boostSpatial hm B⁻¹).quasiMeasurePreserving.ae_eq_comp (hA_eq (ψg j))] with q h1 h2 h3 h4
        have hEq : (T (wignerMassiveL2Rep hm n (poincareRot B) (ψg j))) q = (wignerMassiveL2Rep hm n (poincareRot B) (T (ψg j))) q := congr_arg (fun χ : WignerMassiveL2 m n => χ q) hcomm
        rw [h1] at hEq; change WithLp.toLp 2 (Matrix.of (A q) *ᵥ ((wignerMassiveL2Op hm n (poincareRot B) (ψg j)) q).ofLp) = (wignerMassiveL2Op hm n (poincareRot B) (T (ψg j))) q at hEq; rw [h2, h3] at hEq
        change WithLp.toLp 2 (Matrix.of (A q) *ᵥ (wignerFiberUnitary hm n (poincareRot B) q (ψg j (boostSpatial hm B⁻¹ q))).ofLp) = wignerFiberUnitary hm n (poincareRot B) q ((T (ψg j)) (boostSpatial hm B⁻¹ q)) at hEq; simp only [Function.comp_apply] at h4; rw [h4] at hEq
        simp only [wignerFiberUnitary, poincareRot, minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, LinearIsometry.coe_mk, LinearIsometry.coe_toLinearMap] at hEq; rw [← spinMat_mulVec, ← spinMat_mulVec] at hEq; simpa only [Matrix.mulVec_mulVec] using congr_arg WithLp.ofLp hEq
      filter_upwards [(measurePreserving_boostSpatial hm B).quasiMeasurePreserving.ae_eq_comp h3, (gaussVec_memLp hm n j).coeFn_toLp] with q hq hψ; simp only [Function.comp_apply] at hq
      rw [show boostSpatial hm B⁻¹ (boostSpatial hm B q) = q by rw [← Function.comp_apply (f := boostSpatial hm B⁻¹), ← boostSpatial_mul, inv_mul_cancel, boostSpatial_one]; rfl, hψ] at hq
      ext i; exact mul_left_cancel₀ (gaussScalar_ne_zero q) (by simpa [Matrix.mulVec_smul] using congr_fun hq i)
    filter_upwards [ae_all_iff.mpr hcol] with q hq
    have hmul : Matrix.of (A (boostSpatial hm B q)) * spinMat n (wignerRotSU2 hm B (massShellChart hm q)) = spinMat n (wignerRotSU2 hm B (massShellChart hm q)) * Matrix.of (A q) := by ext i j; simpa [spinBasis, Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun (hq j) i
    rw [← Matrix.mul_one (Matrix.of (A (boostSpatial hm B q))), ← spinMat_one n, ← mul_inv_cancel (wignerRotSU2 hm B (massShellChart hm q)), spinMat_mul, ← Matrix.mul_assoc, hmul]
  obtain ⟨A_cont, hA_cont_c, hA_ae_cont⟩ := massive_fubini_continuous hm n A hA_m hA_equiv
  obtain ⟨c, hc⟩ := massive_cont_equiv_implies_scalar hm n A A_cont hA_cont_c hA_ae_cont hA_equiv
  exact ⟨c, ContinuousLinearMap.ext fun ψ => Lp.ext (by filter_upwards [hA_eq ψ, (lorentzInvMeasure_ae_iff_volume hm).mpr hA_ae_cont, Lp.coeFn_smul c ψ] with q h1 h2 h3; rw [h1, h2, hc q, _root_.smul_apply, ContinuousLinearMap.id_apply, h3]; ext i; simp [Matrix.smul_mulVec])⟩

/-- **Topological Irreducibility of Massive Spin-`j` (`n = 2j`) `L²` Poincaré Representations.** -/
theorem wignerMassiveL2_irreducible {m : ℝ} (hm : 0 < m) (n : ℕ) (V : Submodule ℂ (WignerMassiveL2 m n)) [IsClosed (V : Set (WignerMassiveL2 m n))] (hinv : ∀ g : PoincareCover, ∀ v ∈ V, wignerMassiveL2Rep hm n g v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  have : Nontrivial (WignerMassiveL2 m n) := ⟨⟨(gaussVec_memLp hm n 0).toLp _, 0, fun h0 => by
    obtain ⟨q, hq⟩ := ((lorentzInvMeasure_ae_iff_volume hm).mp (by filter_upwards [(gaussVec_memLp hm n 0).coeFn_toLp, Lp.coeFn_zero (SpinHilb n) 2 (lorentzInvMeasure m)] with q h1 h2; rw [← h1, h0, h2]; rfl : ∀ᵐ q ∂lorentzInvMeasure m, gaussScalar q • spinBasis n 0 = 0)).exists
    exact gaussScalar_ne_zero q (by simpa [spinBasis] using congr_arg (fun v : SpinHilb n => v.ofLp 0) hq)⟩⟩
  exact irreducible_of_schur (wignerMassiveL2Rep hm n) (wignerMassiveL2_schur hm n) V hinv

/-! ### Section 5: Master Summary Theorem -/

/-- **Master Theorem for `L²` Schur's Lemma & Topological Irreducibility of Wigner's Poincaré Representations.** -/
theorem wigner_l2_irreducibility_master {m : ℝ} (hm : 0 < m) (n : ℕ) (k : ℤ) :
    (∀ L : SpinHilb n →ₗ[ℂ] SpinHilb n, (∀ R : SU2, L.comp (su2SpinHilbRep n R).toLinearMap = (su2SpinHilbRep n R).toLinearMap.comp L) → ∃ c : ℂ, L = c • LinearMap.id) ∧
    (∀ T : WignerMassiveL2 m n →L[ℂ] WignerMassiveL2 m n, (∀ g : PoincareCover, T.comp (wignerMassiveL2Rep hm n g).toContinuousLinearMap = (wignerMassiveL2Rep hm n g).toContinuousLinearMap.comp T) → ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ (WignerMassiveL2 m n)) ∧
    (∀ (V : Submodule ℂ (WignerMassiveL2 m n)) [IsClosed (V : Set (WignerMassiveL2 m n))], (∀ g : PoincareCover, ∀ v ∈ V, wignerMassiveL2Rep hm n g v ∈ V) → V = ⊥ ∨ V = ⊤) ∧
    (∀ T : WignerMasslessL2 →L[ℂ] WignerMasslessL2, (∀ g : PoincareCover, T.comp (wignerMasslessL2Rep k g).toContinuousLinearMap = (wignerMasslessL2Rep k g).toContinuousLinearMap.comp T) → ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ WignerMasslessL2) ∧
    (∀ (V : Submodule ℂ WignerMasslessL2) [IsClosed (V : Set WignerMasslessL2)], (∀ g : PoincareCover, ∀ v ∈ V, wignerMasslessL2Rep k g v ∈ V) → V = ⊥ ∨ V = ⊤) :=
  ⟨su2SpinHilbRep_schur n, wignerMassiveL2_schur hm n, fun V _ h => wignerMassiveL2_irreducible hm n V h, wignerMasslessL2_schur k, fun V _ h => wignerMasslessL2_irreducible k V h⟩

end
end EverythingIsALie.Spacetime.Wigner