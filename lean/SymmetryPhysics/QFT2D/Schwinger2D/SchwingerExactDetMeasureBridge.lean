/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerExactDetMaxwell
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerOSHilbert

/-!
# 2D Schwinger Model (`QED₂`): Non-Perturbative Determinant-to-Measure Bridge Theorem on `T²`

Derives `schwingerGaugeMeasure` **as a theorem** (NOT a definition) by Radon–Nikodym tilting the
free 2D Euclidean Maxwell Gaussian measure `maxwellGaugeMeasure` with the continuum `L²`-martingale
limit of the exact all-orders regulated fermion determinant from `SchwingerExactDet`:

1. **`L²`-Martingale Convergence (`integral_qed2DensityCutoff_sub_sq`,
   `exists_qed2RadonNikodymDensity_L2`, `qed2RadonNikodymDensity`, `qed2TiltedMeasure`):**
   Proves that the UV-cutoff normalized fermion determinant densities
   `ρ_N(ω) = Z_N⁻¹ exp(-(e²/(2π)) ∑_{k ∈ box2D N} λ_k ω_k²)` satisfy exact martingale orthogonality
   `E[(ρ_N - ρ_M)²] = E[ρ_N²] - E[ρ_M²]` for `M ≤ N` and uniform `L²` boundedness
   `E[ρ_N²] ≤ exp((1/2) ∑'_{k ≠ 0} (m_γ² / λ_k)²) < ∞`, yielding a global nonnegative continuum
   Radon–Nikodym density `qed2RadonNikodymDensity e he` and tilted measure `qed2TiltedMeasure e he`.
2. **Exact Determinant-to-Measure Identity (`qed2TiltedMeasure_eq_schwingerGaugeMeasure`):**
   Proves `qed2TiltedMeasure e he = schwingerGaugeMeasure e he` via `Measure.eq_infinitePi`.
3. **Derived Physics Corollaries (`qed2TiltedMeasure_derived_physics`):**
   Derives the probability-measure property, the massive photon mode variance
   `(λ_k (λ_k + e²/π))⁻¹`, exact field-strength two-point bosonization, and exact all-`n` neutral
   chiral-vertex bosonization directly from the fermion-determinant-tilted Maxwell path integral
   (the separate 1-particle `L²(ℝ)` OS transfer gap `m_γ = |e| / √π` lives in `SchwingerOSHilbert.lean`).

**Scope & Wick Subtraction:** Both `maxwellGaugeMeasure` and `schwingerGaugeMeasure` live on
zero-flux non-constant Hodge modes on `T²`, excluding flat connections (`k = (0, 0)` harmonic modes)
and nonzero topological flux / Dirac zero-mode sectors. Under `maxwellGaugeMeasure`, the bare sum
`∑_{k ≠ 0} λ_k ω_k²` diverges logarithmically (`∑ λ_k⁻¹ = ∞`); the continuum density
`qed2RadonNikodymDensity` is constructed rigorously as the `L²(maxwellGaugeMeasure)` limit of the
Wick-normalized finite-box densities `ρ_N = Z_N⁻¹ exp(-(e²/(2π)) ∑_{k ∈ box2D N} λ_k ω_k²)`, where
`Z_N⁻¹ = ∏_{k ∈ box2D N \ {0}} (1 + m_γ² / λ_k)^{1/2}` supplies the exact vacuum-energy subtraction
and yields finite Kakutani `L²` bound `exp((1/2) ∑'_{k ≠ 0} (m_γ² / λ_k)²) < ∞`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.YangMills2D.WhiteNoise

noncomputable section

/-- Exact `L²` martingale orthogonality: for `M ≤ N`, `E[(ρ_N - ρ_M)²] = E[ρ_N²] - E[ρ_M²]`. -/
theorem integral_qed2DensityCutoff_sub_sq (e : ℝ) (he : e ≠ 0) {M N : ℕ} (hMN : M ≤ N) :
    ∫ ω, (qed2DensityCutoff e N ω - qed2DensityCutoff e M ω) ^ 2 ∂maxwellGaugeMeasure =
      (∫ ω, (qed2DensityCutoff e N ω) ^ 2 ∂maxwellGaugeMeasure) -
      (∫ ω, (qed2DensityCutoff e M ω) ^ 2 ∂maxwellGaugeMeasure) := by
  have hsub : box2D M ⊆ box2D N := fun k hk => by
    simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; omega
  have hint_N := memLp_qed2DensityCutoff e N
  have hint_M := memLp_qed2DensityCutoff e M
  have hcross : ∫ ω, qed2DensityCutoff e N ω * qed2DensityCutoff e M ω ∂maxwellGaugeMeasure =
      ∫ ω, (qed2DensityCutoff e M ω) ^ 2 ∂maxwellGaugeMeasure := by
    have hprod : ∀ ω : GFFSample,
        qed2DensityCutoff e N ω * qed2DensityCutoff e M ω =
        ∏ k : box2D N, (if k.1 ∈ box2D M then (qed2ModeTilt e k.1 (ω k.1)) ^ 2
          else qed2ModeTilt e k.1 (ω k.1)) := fun ω => by
      rw [qed2DensityCutoff_eq_prod, qed2DensityCutoff_eq_prod, ← Finset.prod_sdiff hsub,
        mul_assoc, ← Finset.prod_mul_distrib]
      have hsq : ∏ k ∈ box2D M, qed2ModeTilt e k (ω k) * qed2ModeTilt e k (ω k) =
          ∏ k ∈ box2D M, (qed2ModeTilt e k (ω k)) ^ 2 :=
        Finset.prod_congr rfl fun _ _ => (sq _).symm
      rw [hsq, Finset.univ_eq_attach,
        Finset.prod_attach (box2D N) (fun k => if k ∈ box2D M then (qed2ModeTilt e k (ω k)) ^ 2
          else qed2ModeTilt e k (ω k)),
        ← Finset.prod_sdiff hsub]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => (if_neg (Finset.mem_sdiff.mp hk).2).symm
      · refine Finset.prod_congr rfl fun k hk => (if_pos hk).symm
    simp_rw [hprod]
    rw [(maxwellGauge_iIndepFun.precomp Subtype.val_injective).integral_fun_prod_comp
        (f := fun (k : box2D N) (x : ℝ) =>
          if k.1 ∈ box2D M then (qed2ModeTilt e k.1 x) ^ 2 else qed2ModeTilt e k.1 x)
        (fun k => (measurable_pi_apply k.1).aemeasurable)
        (fun k => by
          have hm : Continuous (qed2ModeTilt e k.1) := by unfold qed2ModeTilt; split_ifs <;> fun_prop
          split_ifs <;> exact (by fun_prop : Continuous _).aestronglyMeasurable)]
    have h1d : ∀ k : box2D N,
        ∫ ω, (if k.1 ∈ box2D M then (qed2ModeTilt e k.1 (ω k.1)) ^ 2 else qed2ModeTilt e k.1 (ω k.1))
          ∂maxwellGaugeMeasure =
        if k.1 ∈ box2D M then ∫ x, (qed2ModeTilt e k.1 x) ^ 2 ∂(gaussianReal 0 (maxwellHodgeVar k.1))
        else 1 := fun k => by
      have hmap := integral_map (μ := maxwellGaugeMeasure) (φ := fun ω : GFFSample => ω k.1)
        (f := fun x : ℝ => if k.1 ∈ box2D M then (qed2ModeTilt e k.1 x) ^ 2 else qed2ModeTilt e k.1 x)
        (measurable_pi_apply k.1).aemeasurable
        (by
          have hm : Continuous (qed2ModeTilt e k.1) := by unfold qed2ModeTilt; split_ifs <;> fun_prop
          by_cases hkM : k.1 ∈ box2D M <;> simp only [hkM, ↓reduceIte]
          · exact (hm.pow 2).aestronglyMeasurable
          · exact hm.aestronglyMeasurable)
      rw [maxwellGaugeMeasure_map_eval] at hmap; rw [← hmap]
      split_ifs
      · rfl
      · exact integral_modeTilt_one e he k.1
    simp_rw [h1d]
    rw [Finset.univ_eq_attach,
      Finset.prod_attach (box2D N) (fun k => if k ∈ box2D M then
        ∫ x, (qed2ModeTilt e k x) ^ 2 ∂(gaussianReal 0 (maxwellHodgeVar k)) else 1),
      Finset.prod_ite_mem, Finset.inter_eq_right.mpr hsub]
    have hM2 : ∫ ω, (qed2DensityCutoff e M ω) ^ 2 ∂maxwellGaugeMeasure =
        ∏ k ∈ box2D M, ∫ x, (qed2ModeTilt e k x) ^ 2 ∂(gaussianReal 0 (maxwellHodgeVar k)) := by
      have hp2 : ∀ ω, (qed2DensityCutoff e M ω) ^ 2 = ∏ k : box2D M, (qed2ModeTilt e k.1 (ω k.1)) ^ 2 := fun ω => by
        rw [qed2DensityCutoff_eq_prod, ← Finset.prod_pow, Finset.univ_eq_attach,
          Finset.prod_attach (box2D M) (fun k => (qed2ModeTilt e k (ω k)) ^ 2)]
      simp_rw [hp2]
      rw [(maxwellGauge_iIndepFun.precomp Subtype.val_injective).integral_fun_prod_comp
          (f := fun (k : box2D M) (x : ℝ) => (qed2ModeTilt e k.1 x) ^ 2)
          (fun k => (measurable_pi_apply k.1).aemeasurable)
          (fun k => by
            have hm : Continuous (qed2ModeTilt e k.1) := by unfold qed2ModeTilt; split_ifs <;> fun_prop
            exact (hm.pow 2).aestronglyMeasurable)]
      have h1dM : ∀ k : box2D M,
          ∫ ω, (qed2ModeTilt e k.1 (ω k.1)) ^ 2 ∂maxwellGaugeMeasure =
          ∫ x, (qed2ModeTilt e k.1 x) ^ 2 ∂(gaussianReal 0 (maxwellHodgeVar k.1)) := fun k => by
        have hmap := integral_map (μ := maxwellGaugeMeasure) (φ := fun ω : GFFSample => ω k.1)
          (f := fun x : ℝ => (qed2ModeTilt e k.1 x) ^ 2)
          (measurable_pi_apply k.1).aemeasurable
          (by
            have hm : Continuous (qed2ModeTilt e k.1) := by unfold qed2ModeTilt; split_ifs <;> fun_prop
            exact (hm.pow 2).aestronglyMeasurable)
        rw [maxwellGaugeMeasure_map_eval] at hmap; exact hmap.symm
      simp_rw [h1dM]
      rw [Finset.univ_eq_attach, Finset.prod_attach (box2D M)
        (fun k => ∫ x, (qed2ModeTilt e k x) ^ 2 ∂(gaussianReal 0 (maxwellHodgeVar k)))]
    exact hM2.symm
  have hexp : (fun ω : GFFSample => (qed2DensityCutoff e N ω - qed2DensityCutoff e M ω) ^ 2) =
      fun ω => ((qed2DensityCutoff e N ω) ^ 2 + (qed2DensityCutoff e M ω) ^ 2) -
        2 * (qed2DensityCutoff e N ω * qed2DensityCutoff e M ω) := funext fun _ => by ring
  rw [hexp, integral_sub (f := fun ω => (qed2DensityCutoff e N ω) ^ 2 + (qed2DensityCutoff e M ω) ^ 2)
      (g := fun ω => 2 * (qed2DensityCutoff e N ω * qed2DensityCutoff e M ω))
      ((hint_N.integrable_sq).add (hint_M.integrable_sq))
      ((hint_N.integrable_mul hint_M).const_mul 2),
    integral_add hint_N.integrable_sq hint_M.integrable_sq, integral_const_mul, hcross]
  ring

private lemma summable_schwingerMass_div_lapEig_sq (e : ℝ) :
    Summable (fun k : ℤ × ℤ => (if k = (0, 0) then 0 else schwingerMass e ^ 2 / lapEig k) ^ 2 / 2) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    ((summable_modeWeight_rpow (by norm_num : (1 : ℝ) < 2)).mul_left
      ((schwingerMass e ^ 2 / ((2 * Real.pi) ^ 2 / 2)) ^ 2 / 2))
  split_ifs with hk
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (modeWeight_pos k).le (-2))
  · have hmw_le : modeWeight k ≤ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
      unfold modeWeight
      have hge1 : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
        have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
        have h1 : (1 : ℤ) ≤ k.1 ^ 2 + k.2 ^ 2 := by
          rcases hne with h1 | h2
          · have := Int.one_le_abs h1; nlinarith [sq_abs k.1, sq_nonneg k.2]
          · have := Int.one_le_abs h2; nlinarith [sq_abs k.2, sq_nonneg k.1]
        exact_mod_cast h1
      linarith
    have hlap : (2 * Real.pi) ^ 2 / 2 * modeWeight k ≤ lapEig k := by
      unfold lapEig; nlinarith [sq_nonneg (2 * Real.pi)]
    have hdiv : schwingerMass e ^ 2 / lapEig k ≤
        (schwingerMass e ^ 2 / ((2 * Real.pi) ^ 2 / 2)) * (modeWeight k)⁻¹ := by
      calc schwingerMass e ^ 2 / lapEig k
          ≤ schwingerMass e ^ 2 / ((2 * Real.pi) ^ 2 / 2 * modeWeight k) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by positivity) (modeWeight_pos k)) hlap
        _ = (schwingerMass e ^ 2 / ((2 * Real.pi) ^ 2 / 2)) * (modeWeight k)⁻¹ := by
            rw [div_mul_eq_div_div, div_eq_mul_inv]
    have hsq := pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (lapEig_nonneg k)) hdiv 2
    rw [mul_pow, inv_pow] at hsq
    have hrpow : ((modeWeight k) ^ 2)⁻¹ = modeWeight k ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (modeWeight_pos k).le, Real.rpow_natCast]
    rw [hrpow] at hsq
    linarith

/-- **Convergence of `{qed2DensityCutoff e N}` in `L²(maxwellGaugeMeasure)`:**
there exists a unique `L²` continuum Radon–Nikodym density `ρ_∞ ∈ Lp ℝ 2 maxwellGaugeMeasure`
such that `qed2DensityCutoff e N → ρ_∞` in `L²(maxwellGaugeMeasure)` as `N → ∞`. -/
theorem exists_qed2RadonNikodymDensity_L2 (e : ℝ) (he : e ≠ 0) :
    ∃ ρ : Lp ℝ 2 maxwellGaugeMeasure,
      Tendsto (fun N : ℕ => (memLp_qed2DensityCutoff e N).toLp (qed2DensityCutoff e N))
        atTop (nhds ρ) := by
  let a : ℕ → ℝ := fun N => ∫ ω, (qed2DensityCutoff e N ω) ^ 2 ∂maxwellGaugeMeasure
  have ha_eq : ∀ N : ℕ, a N = ∏ k ∈ box2D N, ∫ x, (qed2ModeTilt e k x) ^ 2 ∂(gaussianReal 0 (maxwellHodgeVar k)) := by
    intro N; dsimp only [a]
    have hp2 : ∀ ω, (qed2DensityCutoff e N ω) ^ 2 = ∏ k : box2D N, (qed2ModeTilt e k.1 (ω k.1)) ^ 2 := fun ω => by
      rw [qed2DensityCutoff_eq_prod, ← Finset.prod_pow, Finset.univ_eq_attach,
        Finset.prod_attach (box2D N) (fun k => (qed2ModeTilt e k (ω k)) ^ 2)]
    simp_rw [hp2]
    rw [(maxwellGauge_iIndepFun.precomp Subtype.val_injective).integral_fun_prod_comp
        (f := fun (k : box2D N) (x : ℝ) => (qed2ModeTilt e k.1 x) ^ 2)
        (fun k => (measurable_pi_apply k.1).aemeasurable)
        (fun k => by
          have hm : Continuous (qed2ModeTilt e k.1) := by unfold qed2ModeTilt; split_ifs <;> fun_prop
          exact (hm.pow 2).aestronglyMeasurable)]
    have h1dN : ∀ k : box2D N,
        ∫ ω, (qed2ModeTilt e k.1 (ω k.1)) ^ 2 ∂maxwellGaugeMeasure =
        ∫ x, (qed2ModeTilt e k.1 x) ^ 2 ∂(gaussianReal 0 (maxwellHodgeVar k.1)) := fun k => by
      have hmap := integral_map (μ := maxwellGaugeMeasure) (φ := fun ω : GFFSample => ω k.1)
        (f := fun x : ℝ => (qed2ModeTilt e k.1 x) ^ 2)
        (measurable_pi_apply k.1).aemeasurable
        (by
          have hm : Continuous (qed2ModeTilt e k.1) := by unfold qed2ModeTilt; split_ifs <;> fun_prop
          exact (hm.pow 2).aestronglyMeasurable)
      rw [maxwellGaugeMeasure_map_eval] at hmap; exact hmap.symm
    simp_rw [h1dN]
    rw [Finset.univ_eq_attach, Finset.prod_attach (box2D N)
      (fun k => ∫ x, (qed2ModeTilt e k x) ^ 2 ∂(gaussianReal 0 (maxwellHodgeVar k)))]
  have ha_mono : Monotone a := fun M N hMN => by
    have hnn : 0 ≤ ∫ ω, (qed2DensityCutoff e N ω - qed2DensityCutoff e M ω) ^ 2 ∂maxwellGaugeMeasure :=
      integral_nonneg fun _ => sq_nonneg _
    rw [integral_qed2DensityCutoff_sub_sq e he hMN] at hnn; linarith
  have ha_bdd : BddAbove (Set.range a) := by
    refine ⟨Real.exp (∑' k : ℤ × ℤ, (if k = (0, 0) then 0 else schwingerMass e ^ 2 / lapEig k) ^ 2 / 2), ?_⟩
    rintro _ ⟨N, rfl⟩
    rw [ha_eq N]
    calc ∏ k ∈ box2D N, ∫ x, (qed2ModeTilt e k x) ^ 2 ∂(gaussianReal 0 (maxwellHodgeVar k))
        ≤ ∏ k ∈ box2D N, Real.exp ((if k = (0, 0) then 0 else schwingerMass e ^ 2 / lapEig k) ^ 2 / 2) :=
          Finset.prod_le_prod (fun k _ => by linarith [(integral_modeTilt_sq e k).1])
            fun k _ => (integral_modeTilt_sq e k).2
      _ = Real.exp (∑ k ∈ box2D N, (if k = (0, 0) then 0 else schwingerMass e ^ 2 / lapEig k) ^ 2 / 2) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' k : ℤ × ℤ, (if k = (0, 0) then 0 else schwingerMass e ^ 2 / lapEig k) ^ 2 / 2) :=
          Real.exp_le_exp.mpr ((summable_schwingerMass_div_lapEig_sq e).sum_le_tsum (box2D N)
            fun _ _ => by positivity)
  have ha_cauchy : CauchySeq a := (tendsto_atTop_ciSup ha_mono ha_bdd).cauchySeq
  have hL2_cauchy : CauchySeq (fun N : ℕ => (memLp_qed2DensityCutoff e N).toLp (qed2DensityCutoff e N)) := by
    rw [Metric.cauchySeq_iff] at ha_cauchy ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := ha_cauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun M hM N hN => ?_⟩
    have hnorm_sq : ∀ {p q : ℕ}, p ≤ q →
        ‖(memLp_qed2DensityCutoff e q).toLp (qed2DensityCutoff e q) -
          (memLp_qed2DensityCutoff e p).toLp (qed2DensityCutoff e p)‖ ^ 2 = a q - a p := fun {p q} hpq => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun ω => inner ℝ
          (((memLp_qed2DensityCutoff e q).toLp _ - (memLp_qed2DensityCutoff e p).toLp _) ω)
          (((memLp_qed2DensityCutoff e q).toLp _ - (memLp_qed2DensityCutoff e p).toLp _) ω)) =ᵐ[maxwellGaugeMeasure]
          fun ω => (qed2DensityCutoff e q ω - qed2DensityCutoff e p ω) ^ 2 := by
        filter_upwards [Lp.coeFn_sub ((memLp_qed2DensityCutoff e q).toLp _)
            ((memLp_qed2DensityCutoff e p).toLp _),
          (memLp_qed2DensityCutoff e q).coeFn_toLp,
          (memLp_qed2DensityCutoff e p).coeFn_toLp] with ω hsub hq hp
        rw [hsub, Pi.sub_apply, hq, hp, RCLike.inner_apply, conj_trivial]; ring
      rw [integral_congr_ae hae, integral_qed2DensityCutoff_sub_sq e he hpq]
    have hdist_sq : dist ((memLp_qed2DensityCutoff e M).toLp _) ((memLp_qed2DensityCutoff e N).toLp _) ^ 2 < ε ^ 2 := by
      rcases le_total M N with hMN | hNM
      · rw [dist_comm, dist_eq_norm, hnorm_sq hMN]
        have hd := hN₀ N hN M hM
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ha_mono hMN))] at hd; exact hd
      · rw [dist_eq_norm, hnorm_sq hNM]
        have hd := hN₀ M hM N hN
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ha_mono hNM))] at hd; exact hd
    nlinarith [dist_nonneg (x := (memLp_qed2DensityCutoff e M).toLp (qed2DensityCutoff e M))
      (y := (memLp_qed2DensityCutoff e N).toLp (qed2DensityCutoff e N))]
  exact cauchySeq_tendsto_of_complete hL2_cauchy

/-- Continuum `L²` Radon–Nikodym density `ρ_∞ = lim_{N → ∞} Z_N⁻¹ det_reg(D(A_N))` under `maxwellGaugeMeasure`. -/
def qed2RadonNikodymLp (e : ℝ) (he : e ≠ 0) : Lp ℝ 2 maxwellGaugeMeasure :=
  Classical.choose (exists_qed2RadonNikodymDensity_L2 e he)

theorem tendsto_qed2DensityCutoff_L2 (e : ℝ) (he : e ≠ 0) :
    Tendsto (fun N : ℕ => (memLp_qed2DensityCutoff e N).toLp (qed2DensityCutoff e N))
      atTop (nhds (qed2RadonNikodymLp e he)) :=
  Classical.choose_spec (exists_qed2RadonNikodymDensity_L2 e he)

/-- Pointwise representative of the continuum fermion-determinant Radon–Nikodym density `ρ_∞ ≥ 0`. -/
def qed2RadonNikodymDensity (e : ℝ) (he : e ≠ 0) (ω : GFFSample) : ℝ :=
  max 0 ((qed2RadonNikodymLp e he : GFFSample → ℝ) ω)

/-- **Fermion-Determinant-Tilted QED₂ Measure on `T²`:**
defined directly as the Radon–Nikodym tilt of the free 2D Euclidean Maxwell measure by the
continuum limit `ρ_∞ = lim_{N → ∞} Z_N⁻¹ det_reg(D(A_N))` of the exact all-orders fermion determinant. -/
def qed2TiltedMeasure (e : ℝ) (he : e ≠ 0) : Measure GFFSample :=
  maxwellGaugeMeasure.withDensity (fun ω => ENNReal.ofReal (qed2RadonNikodymDensity e he ω))

private lemma l1_norm_sub_le_l2 (e : ℝ) (he : e ≠ 0) (N : ℕ) :
    ∫ ω, ‖qed2DensityCutoff e N ω - (qed2RadonNikodymLp e he : GFFSample → ℝ) ω‖ ∂maxwellGaugeMeasure ≤
      ‖(memLp_qed2DensityCutoff e N).toLp (qed2DensityCutoff e N) - qed2RadonNikodymLp e he‖ := by
  have h2eq : (ENNReal.ofReal (2 : ℝ)) = (2 : ℝ≥0∞) := by norm_num
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (ae_of_all _ fun ω => norm_nonneg (qed2DensityCutoff e N ω - (qed2RadonNikodymLp e he : GFFSample → ℝ) ω))
    (ae_of_all _ fun _ => zero_le_one)
    (by rw [h2eq]; exact ((memLp_qed2DensityCutoff e N).sub (Lp.memLp (qed2RadonNikodymLp e he))).norm)
    (by rw [h2eq]; exact memLp_const (1 : ℝ))
  simp only [mul_one] at hcs
  refine hcs.trans_eq ?_
  have hsq : ‖(memLp_qed2DensityCutoff e N).toLp (qed2DensityCutoff e N) - qed2RadonNikodymLp e he‖ ^ 2 =
      ∫ ω, ‖qed2DensityCutoff e N ω - (qed2RadonNikodymLp e he : GFFSample → ℝ) ω‖ ^ (2 : ℝ)
        ∂maxwellGaugeMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((memLp_qed2DensityCutoff e N).toLp _) (qed2RadonNikodymLp e he),
      (memLp_qed2DensityCutoff e N).coeFn_toLp] with ω hsub hN
    rw [hsub, Pi.sub_apply, hN, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
      Real.rpow_two, sq_abs]; ring
  rw [← hsq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  have h1 : (∫ _ω : GFFSample, (1 : ℝ) ^ (2 : ℝ) ∂maxwellGaugeMeasure) ^ (1 / 2 : ℝ) = 1 := by
    simp [Real.one_rpow]
  rw [h1, mul_one]

/-- **Non-Perturbative Determinant-to-Measure Bridge Theorem for 2D `QED₂`:**
tilting the free 2D Euclidean Maxwell Gaussian measure `maxwellGaugeMeasure` by the exact
all-orders regulated fermion determinant weight `det_reg(D(A)) = exp(-(e²/(2π)) ∫ |∇φ|²)`
produces the **exact** bosonized Schwinger probability measure `schwingerGaugeMeasure e he`
on `GFFSample`! -/
theorem qed2TiltedMeasure_eq_schwingerGaugeMeasure (e : ℝ) (he : e ≠ 0) :
    qed2TiltedMeasure e he = schwingerGaugeMeasure e he := by
  have hL1 : Tendsto (fun N : ℕ => ∫ ω, ‖qed2DensityCutoff e N ω - (qed2RadonNikodymLp e he : GFFSample → ℝ) ω‖
      ∂maxwellGaugeMeasure) atTop (nhds 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (l1_norm_sub_le_l2 e he)
      (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_qed2DensityCutoff_L2 e he))
  have hρ_ae_nn : 0 ≤ᵐ[maxwellGaugeMeasure] (qed2RadonNikodymLp e he : GFFSample → ℝ) := by
    have hmeas_neg : MeasurableSet {ω | (qed2RadonNikodymLp e he : GFFSample → ℝ) ω < 0} :=
      measurableSet_lt (Lp.stronglyMeasurable _).measurable measurable_const
    have hneg_zero : ∫ ω in {ω | (qed2RadonNikodymLp e he : GFFSample → ℝ) ω < 0},
        (-(qed2RadonNikodymLp e he : GFFSample → ℝ) ω) ∂maxwellGaugeMeasure = 0 := by
      have hle : ∀ N : ℕ,
          ∫ ω in {ω | (qed2RadonNikodymLp e he : GFFSample → ℝ) ω < 0},
            (-(qed2RadonNikodymLp e he : GFFSample → ℝ) ω) ∂maxwellGaugeMeasure ≤
          ∫ ω, ‖qed2DensityCutoff e N ω - (qed2RadonNikodymLp e he : GFFSample → ℝ) ω‖
            ∂maxwellGaugeMeasure := fun N => by
        rw [← integral_indicator hmeas_neg]
        refine integral_mono (((Lp.memLp (qed2RadonNikodymLp e he)).integrable one_le_two).neg.indicator hmeas_neg)
          (((memLp_qed2DensityCutoff e N).integrable one_le_two).sub
            ((Lp.memLp (qed2RadonNikodymLp e he)).integrable one_le_two)).norm fun ω => ?_
        by_cases hω : ω ∈ {ω | (qed2RadonNikodymLp e he : GFFSample → ℝ) ω < 0}
        · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (by linarith [qed2DensityCutoff_nonneg e N ω, show (qed2RadonNikodymLp e he : GFFSample → ℝ) ω < 0 from hω])]
          linarith [qed2DensityCutoff_nonneg e N ω]
        · rw [Set.indicator_of_notMem hω]; exact norm_nonneg _
      have hge0 : 0 ≤ ∫ ω in {ω | (qed2RadonNikodymLp e he : GFFSample → ℝ) ω < 0},
          (-(qed2RadonNikodymLp e he : GFFSample → ℝ) ω) ∂maxwellGaugeMeasure :=
        setIntegral_nonneg hmeas_neg fun ω hω => by linarith [show (qed2RadonNikodymLp e he : GFFSample → ℝ) ω < 0 from hω]
      exact le_antisymm (ge_of_tendsto hL1 (Eventually.of_forall hle)) hge0
    have hae_neg := (setIntegral_eq_zero_iff_of_nonneg_ae
      (f := fun ω => -((qed2RadonNikodymLp e he : GFFSample → ℝ) ω))
      (ae_restrict_of_forall_mem hmeas_neg fun ω hω =>
        show (0 : ℝ) ≤ -((qed2RadonNikodymLp e he : GFFSample → ℝ) ω) by
          linarith [show (qed2RadonNikodymLp e he : GFFSample → ℝ) ω < 0 from hω])
      ((Lp.memLp (qed2RadonNikodymLp e he)).integrable one_le_two).neg.integrableOn).mp hneg_zero
    rw [EventuallyEq, ae_restrict_iff' hmeas_neg] at hae_neg
    filter_upwards [hae_neg] with ω hω
    change (0 : ℝ) ≤ (qed2RadonNikodymLp e he : GFFSample → ℝ) ω
    by_contra hlt; push Not at hlt
    have hz : -((qed2RadonNikodymLp e he : GFFSample → ℝ) ω) = 0 := hω hlt
    linarith
  have hρ_eq_ae : qed2RadonNikodymDensity e he =ᵐ[maxwellGaugeMeasure] (qed2RadonNikodymLp e he : GFFSample → ℝ) :=
    hρ_ae_nn.mono fun _ hω => max_eq_right hω
  have hρ_int : Integrable (qed2RadonNikodymDensity e he) maxwellGaugeMeasure :=
    ((Lp.memLp (qed2RadonNikodymLp e he)).integrable one_le_two).congr hρ_eq_ae.symm
  unfold schwingerGaugeMeasure
  refine Measure.eq_infinitePi (fun k => gaussianReal 0 (schwingerHodgeVar e he k)) (fun s t ht => ?_)
  have hpi_meas : MeasurableSet (Set.pi (s : Set (ℤ × ℤ)) t) :=
    MeasurableSet.pi s.countable_toSet fun k _ => ht k
  let N₀ : ℕ := s.sup fun k => max k.1.natAbs k.2.natAbs
  have hsN : ∀ N ≥ N₀, s ⊆ box2D N := fun N hN k hk => by
    have hle : max k.1.natAbs k.2.natAbs ≤ N₀ :=
      Finset.le_sup (f := fun m : ℤ × ℤ => max m.1.natAbs m.2.natAbs) hk
    simp only [box2D, Finset.mem_product, Finset.mem_Icc]; omega
  have hset_lim : Tendsto (fun N : ℕ => ∫ ω in Set.pi (s : Set (ℤ × ℤ)) t,
      qed2DensityCutoff e N ω ∂maxwellGaugeMeasure) atTop
      (nhds (∫ ω in Set.pi (s : Set (ℤ × ℤ)) t, qed2RadonNikodymDensity e he ω ∂maxwellGaugeMeasure)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hL1
    rw [setIntegral_congr_ae hpi_meas (hρ_eq_ae.mono fun _ h _ => h),
      ← integral_sub ((memLp_qed2DensityCutoff e N).integrable one_le_two).integrableOn
        ((Lp.memLp (qed2RadonNikodymLp e he)).integrable one_le_two).integrableOn]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral
      (((memLp_qed2DensityCutoff e N).integrable one_le_two).sub
        ((Lp.memLp (qed2RadonNikodymLp e he)).integrable one_le_two)).norm
      (Eventually.of_forall fun _ => norm_nonneg _))
  have hconst_lim : Tendsto (fun N : ℕ => ∫ ω in Set.pi (s : Set (ℤ × ℤ)) t,
      qed2DensityCutoff e N ω ∂maxwellGaugeMeasure) atTop
      (nhds (∏ k ∈ s, (gaussianReal 0 (schwingerHodgeVar e he k)).real (t k))) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN =>
      (integral_qed2DensityCutoff_pi e he ht (hsN N hN)).symm⟩)
  have hint_eq : ∫ ω in Set.pi (s : Set (ℤ × ℤ)) t, qed2RadonNikodymDensity e he ω ∂maxwellGaugeMeasure =
      ∏ k ∈ s, (gaussianReal 0 (schwingerHodgeVar e he k)).real (t k) :=
    tendsto_nhds_unique hset_lim hconst_lim
  unfold qed2TiltedMeasure
  rw [withDensity_apply _ hpi_meas,
    ← ofReal_integral_eq_lintegral_ofReal hρ_int.integrableOn
      (Eventually.of_forall fun ω => le_max_left 0 _),
    hint_eq]
  simp_rw [Measure.real_def]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  exact Finset.prod_congr rfl fun k _ => ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- **Derived Massive Photon Variance & Bosonization Corollaries of `qed2TiltedMeasure`:**
the massive photon mode variance `(λ_k (λ_k + e²/π))⁻¹`, exact field-strength 2-point
bosonization, and exact all-`n` neutral chiral-vertex bosonization all follow directly from the
fermion-determinant-tilted Maxwell measure `qed2TiltedMeasure`. -/
theorem qed2TiltedMeasure_derived_physics (e : ℝ) (he : e ≠ 0) :
    IsProbabilityMeasure (qed2TiltedMeasure e he) ∧
    (∀ k : ℤ × ℤ, ∫ ω, (ω k) ^ 2 ∂qed2TiltedMeasure e he = (schwingerHodgeVar e he k : ℝ)) ∧
    (∀ (N : ℕ) (x y : ℝ × ℝ),
      ∫ ω, fieldStrengthCutoff N ω x * fieldStrengthCutoff N ω y ∂qed2TiltedMeasure e he =
        (∑ k ∈ box2D N, fourierBasis2D k x * fourierBasis2D k y) -
          schwingerMass e ^ 2 * gffCov (schwingerMass e) N x y) ∧
    (∀ (N n : ℕ) (x y : Fin n → ℝ × ℝ),
      ∫ ω, Real.exp (2 * e * ∑ j : Fin n, (gffCutoff N ω (x j) - gffCutoff N ω (y j)))
        ∂qed2TiltedMeasure e he =
      Real.exp (4 * Real.pi * (n : ℝ) * (masslessTorusVar N - gffVar (schwingerMass e) N)) *
        Real.exp (4 * Real.pi * neutralPairEnergy (masslessTorusCov N) x y) *
        (∫ ω, (∏ j : Fin n, wickVertexCutoff (schwingerMass e) N (2 * Real.sqrt Real.pi) 1 ω (x j)) *
              (∏ j : Fin n, wickVertexCutoff (schwingerMass e) N (2 * Real.sqrt Real.pi) (-1) ω (y j))
          ∂gffMeasure (schwingerMass e) (schwingerMass_pos he)).re) := by
  rw [qed2TiltedMeasure_eq_schwingerGaugeMeasure e he]
  exact ⟨inferInstance,
    integral_schwingerGauge_eval_sq e he,
    schwinger_fieldStrength_two_point e he,
    schwinger_neutral_chiral_vertex_identity e he⟩

/-- Concrete non-vacuity sanity check at `e = 1, k = (1, 0)`:
verifies pure Maxwell white-noise variance `1`, exact determinant-to-measure equality, and
derived massive photon mode variance `((2π)² ((2π)² + 1/π))⁻¹`. -/
theorem schwinger_measureBridge_nonvacuity_check :
    ∫ ω, (lapEig (1, 0) * ω (1, 0)) ^ 2 ∂maxwellGaugeMeasure = 1 ∧
    qed2TiltedMeasure 1 one_ne_zero = schwingerGaugeMeasure 1 one_ne_zero ∧
    ∫ ω, (ω (1, 0)) ^ 2 ∂qed2TiltedMeasure 1 one_ne_zero =
      (lapEig (1, 0) * (lapEig (1, 0) + 1 / Real.pi))⁻¹ := by
  refine ⟨maxwell_fieldStrength_mode_var (by decide),
    qed2TiltedMeasure_eq_schwingerGaugeMeasure 1 one_ne_zero, ?_⟩
  rw [(qed2TiltedMeasure_derived_physics 1 one_ne_zero).2.1 (1, 0), schwingerHodgeVar_coe,
    if_neg (by decide : ((1 : ℤ), (0 : ℤ)) ≠ (0, 0)), gffEig_eq_lapEig_add, schwingerMass_sq]
  norm_num

end

end SymmetryPhysics.QFT2D.Schwinger2D
