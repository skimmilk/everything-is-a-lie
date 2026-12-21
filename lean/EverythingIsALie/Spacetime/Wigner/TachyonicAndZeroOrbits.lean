/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.TachyonicOrbit

/-!
# Full 4-Sector Pairwise Unitary Inequivalence & Zero/Tachyonic Wigner Classification Master

1. **General Unitary Equivalence `PoincareRepEquiv`:** Intertwining linear isometry equivalence
   between unitary `PoincareCover` representations.
2. **Zero-Momentum Sector Disjointness (`zero_sector_disjoint`):** Both `wignerZeroTrivialRep`
   and `wignerZeroPrincipalSeriesRep ν m` are unitarily inequivalent to every massive, massless,
   and tachyonic `L²` representation (via trivial vs. nontrivial translations), and to each other
   (via trivial vs. nontrivial `SL(2, ℂ)` action).
3. **Tachyonic vs. Massive and Massless Disjointness:** Generalized Gaussian time-translation
   spectral filter separating the negative-energy tachyonic branch from non-negative energy orbits
   (`not_tachyonic_massive_l2_equiv`, `not_tachyonic_massless_l2_equiv`).
4. **Master Theorem (`wigner_tachyonic_and_zero_orbits_master`) & Sanity Checks.**
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory
open scoped Matrix InnerProductSpace ENNReal Topology
noncomputable section

/-- General unitary equivalence intertwining two unitary `PoincareCover` representations. -/
structure PoincareRepEquiv {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (ρ₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)) (ρ₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)) where
  toEquiv : H₁ ≃ₗᵢ[ℂ] H₂
  intertwine : ∀ g ψ, toEquiv (ρ₁ g ψ) = ρ₂ g (toEquiv ψ)

def PoincareRepEquiv.symm {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {ρ₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)} {ρ₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)}
    (e : PoincareRepEquiv ρ₁ ρ₂) : PoincareRepEquiv ρ₂ ρ₁ :=
  ⟨e.toEquiv.symm, fun g ψ => e.toEquiv.injective (by rw [e.toEquiv.apply_symm_apply, e.intertwine, e.toEquiv.apply_symm_apply])⟩

private lemma not_poincareRepEquiv_of_trivial_vs_nontrivial {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {ρ₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)} {ρ₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)}
    (g : PoincareCover) (h₁ : ρ₁ g = 1) (h₂ : ρ₂ g ≠ 1) : IsEmpty (PoincareRepEquiv ρ₁ ρ₂) := ⟨fun e => h₂ <|
  LinearIsometry.ext fun ψ => by have h := e.intertwine g (e.toEquiv.symm ψ); rw [h₁] at h; simpa using h.symm⟩

private lemma trans_nontrivial_of_energy_window {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ν : Measure X} {ρ : PoincareCover →* (Lp E 2 ν →ₗᵢ[ℂ] Lp E 2 ν)}
    {ω : X → ℝ} {t : ℝ} {s : Set X} {v : E} (hv : v ≠ 0) (hs_pos : 0 < ν s)
    (hmem : MemLp (s.indicator fun _ => v) 2 ν)
    (hae : ρ (poincareTrans ![t, 0, 0, 0]) (hmem.toLp _) =ᵐ[ν] fun x => Complex.exp (I * ((t * ω x : ℝ) : ℂ)) • (hmem.toLp _) x)
    (hwin : ∀ x ∈ s, 0 < t * ω x ∧ t * ω x < Real.pi) :
    ∃ a : Momentum, ρ (poincareTrans a) ≠ 1 := by
  refine ⟨![t, 0, 0, 0], fun h1 => ?_⟩
  have heq : ρ (poincareTrans ![t, 0, 0, 0]) (hmem.toLp _) = hmem.toLp _ := by rw [h1]; rfl
  have hzero := ae_iff.mp (hae.and hmem.coeFn_toLp)
  refine hs_pos.ne' (measure_mono_null (fun x hx => ?_) hzero); rintro ⟨hop, hψ⟩
  simp only [heq, hψ, Set.indicator_of_mem hx] at hop
  have hexp : Complex.exp (I * ((t * ω x : ℝ) : ℂ)) = 1 := smul_left_injective ℂ hv (by simpa using hop.symm)
  have him := congr_arg Complex.im hexp; rw [mul_comm, Complex.exp_ofReal_mul_I_im] at him
  exact (Real.sin_pos_of_pos_of_lt_pi (hwin x hx).1 (hwin x hx).2).ne' (by simpa using him)

/-- Zero-momentum representations (`wignerZeroTrivialRep`, `wignerZeroPrincipalSeriesRep`) are
unitarily inequivalent to every massive, massless, and tachyonic representation, and to each other. -/
theorem zero_sector_disjoint {ν m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (n : ℕ) (k m₀ : ℤ) :
    IsEmpty (PoincareRepEquiv wignerZeroTrivialRep (wignerMassiveL2Rep hm n)) ∧
    IsEmpty (PoincareRepEquiv wignerZeroTrivialRep (wignerMasslessL2Rep k)) ∧
    IsEmpty (PoincareRepEquiv wignerZeroTrivialRep (wignerTachyonicL2Rep μ)) ∧
    IsEmpty (PoincareRepEquiv (wignerZeroPrincipalSeriesRep ν m₀) (wignerMassiveL2Rep hm n)) ∧
    IsEmpty (PoincareRepEquiv (wignerZeroPrincipalSeriesRep ν m₀) (wignerMasslessL2Rep k)) ∧
    IsEmpty (PoincareRepEquiv (wignerZeroPrincipalSeriesRep ν m₀) (wignerTachyonicL2Rep μ)) ∧
    IsEmpty (PoincareRepEquiv wignerZeroTrivialRep (wignerZeroPrincipalSeriesRep ν m₀)) := by
  have ham : ∃ a, wignerMassiveL2Rep hm n (poincareTrans a) ≠ 1 := by
    have : IsLocallyFiniteMeasure (lorentzInvMeasure m) := lorentzInvMeasure_isLocallyFinite hm
    let v : SpinHilb n := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ)
    have hmem : MemLp ((Metric.ball (0 : Fin 3 → ℝ) (m / 2)).indicator fun _ => v) 2 (lorentzInvMeasure m) :=
      memLp_indicator_const 2 measurableSet_ball v (Or.inr ((measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne)
    refine trans_nontrivial_of_energy_window (ω := massShellEnergy m) (t := 1 / (2 * m))
      (fun h => by have := congr_fun (congr_arg WithLp.ofLp h) 0; simp [v] at this) ?_ hmem ?_ fun q hq => ?_
    · rw [lorentzInvMeasure, withDensity_apply _ measurableSet_ball]
      refine (setLIntegral_pos_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mpr ?_
      have hs : Function.support (fun x => ENNReal.ofReal (invEnergyDensity m x)) = Set.univ :=
        Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne'
      rw [hs, Set.univ_inter]; exact Metric.measure_ball_pos volume 0 (by positivity)
    · filter_upwards [wignerMassiveL2Op_coeFn hm n (poincareTrans ![1 / (2 * m), 0, 0, 0]) (hmem.toLp _)] with q hq
      change (wignerMassiveL2Op hm n (poincareTrans ![1 / (2 * m), 0, 0, 0]) _) q = _
      rw [hq]; simp [wignerFiberUnitary, poincareTrans, wignerRotSU2_one, minkDot, massShellChart_zero]
    · have hc (i : Fin 3) : q i ^ 2 ≤ (m / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.dist_eq] using ((dist_pi_lt_iff (by positivity : 0 < m / 2)).mp (Metric.mem_ball.mp hq) i).le) 2
      have hE_le : massShellEnergy m q ≤ 2 * m := by
        rw [massShellEnergy, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * m)]; exact Real.sqrt_le_sqrt (by rw [Fin.sum_univ_three]; nlinarith [hc 0, hc 1, hc 2])
      exact ⟨mul_pos (by positivity) (massShellEnergy_pos hm q), by
        have : 1 / (2 * m) * massShellEnergy m q ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact hE_le
        linarith [Real.two_le_pi]⟩
  have hal : ∃ a, wignerMasslessL2Rep k (poincareTrans a) ≠ 1 := by
    have : IsLocallyFiniteMeasure lorentzNullMeasure := lorentzNullMeasure_isLocallyFinite
    let B : Set (Fin 3 → ℝ) := Metric.ball ![1, 0, 0] (1 / 2)
    have hq0 (q : Fin 3 → ℝ) (hq : q ∈ B) : q ≠ 0 := fun h0 => by
      subst h0; have := ((dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp (Metric.mem_ball.mp hq) 0); simp [Real.dist_eq] at this; linarith
    have hmem : MemLp (B.indicator fun _ => (1 : ℂ)) 2 lorentzNullMeasure :=
      memLp_indicator_const 2 measurableSet_ball (1 : ℂ) (Or.inr ((measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne)
    refine trans_nontrivial_of_energy_window (ω := lightConeEnergy) (t := 1) one_ne_zero ?_ hmem ?_ fun q hq => ?_
    · rw [lorentzNullMeasure, withDensity_apply _ measurableSet_ball]
      exact (setLIntegral_pos_iff measurable_invNullEnergyDensity.ennreal_ofReal).mpr
        ((Metric.measure_ball_pos volume ![1, 0, 0] (by norm_num)).trans_le
          (measure_mono fun q hq => ⟨(ENNReal.ofReal_pos.mpr (invNullEnergyDensity_pos (hq0 q hq))).ne', hq⟩))
    · filter_upwards [wignerMasslessL2Op_coeFn k (poincareTrans ![1, 0, 0, 0]) (hmem.toLp _),
        show ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0 by rw [ae_iff]; simp] with q hq hne
      change (wignerMasslessL2Op k (poincareTrans ![1, 0, 0, 0]) _) q = _
      rw [hq]; simp [wignerMasslessMultiplier, poincareTrans, hne, wignerPhaseCircle_one, minkDot, lightConeChart_zero]
    · have hd := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp (Metric.mem_ball.mp hq)
      have h0 : |q 0 - 1| < 1 / 2 := by simpa [Real.dist_eq] using hd 0
      have h1 : |q 1| < 1 / 2 := by simpa [Real.dist_eq] using hd 1
      have h2 : |q 2| < 1 / 2 := by simpa [Real.dist_eq] using hd 2
      have hE_lt : lightConeEnergy q < 2 := by
        rw [lightConeEnergy, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by rw [Fin.sum_univ_three]; positivity)
          (by rw [Fin.sum_univ_three]; nlinarith [(abs_lt.mp h0).1, (abs_lt.mp h0).2, (abs_lt.mp h1).1, (abs_lt.mp h1).2, (abs_lt.mp h2).1, (abs_lt.mp h2).2])
      exact ⟨by simpa using lightConeEnergy_pos (hq0 q hq), by linarith [Real.two_le_pi]⟩
  have hat : ∃ a, wignerTachyonicL2Rep μ (poincareTrans a) ≠ 1 := by
    refine trans_nontrivial_of_energy_window (ω := fun x => tachyonSign x.1 * tachyonEnergy μ x.2) (t := 1 / (μ + 2))
      one_ne_zero (tachyonSheetBall_measure hμ true).1 (tachyonSheetPacket_memLp hμ true) ?_ fun x hx => ?_
    · filter_upwards [wignerTachyonicL2Rep_trans_coeFn μ ![1 / (μ + 2), 0, 0, 0] (tachyonWavepacket hμ true)] with x hx
      change (wignerTachyonicL2Rep μ (poincareTrans ![1 / (μ + 2), 0, 0, 0]) (tachyonWavepacket hμ true)) x = _
      rw [hx]; simp [minkDot, tachyonVec, tachyonWavepacket]
    · obtain ⟨hx1, hq⟩ := hx; obtain ⟨hext, _, hhi⟩ := tachyonBall_bounds hμ hq
      rw [Set.mem_singleton_iff.mp hx1]; simp only [tachyonSign, ↓reduceIte, one_mul]
      exact ⟨mul_pos (by positivity) (tachyonEnergy_pos hext), by
        have : 1 / (μ + 2) * tachyonEnergy μ x.2 ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by linarith)]; exact hhi
        linarith [Real.two_le_pi]⟩
  obtain ⟨am, ham⟩ := ham; obtain ⟨al, hal⟩ := hal; obtain ⟨at_, hat⟩ := hat
  obtain ⟨A, hA⟩ := sl2cPrincipalSeriesRep_nontrivial ν m₀
  exact ⟨not_poincareRepEquiv_of_trivial_vs_nontrivial (poincareTrans am) rfl ham,
    not_poincareRepEquiv_of_trivial_vs_nontrivial (poincareTrans al) rfl hal,
    not_poincareRepEquiv_of_trivial_vs_nontrivial (poincareTrans at_) rfl hat,
    not_poincareRepEquiv_of_trivial_vs_nontrivial (poincareTrans am) (wignerZeroPrincipalSeriesRep_trans ν m₀ am) ham,
    not_poincareRepEquiv_of_trivial_vs_nontrivial (poincareTrans al) (wignerZeroPrincipalSeriesRep_trans ν m₀ al) hal,
    not_poincareRepEquiv_of_trivial_vs_nontrivial (poincareTrans at_) (wignerZeroPrincipalSeriesRep_trans ν m₀ at_) hat,
    not_poincareRepEquiv_of_trivial_vs_nontrivial (poincareRot A) rfl hA⟩

private lemma gaussFilter_gen {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {μ : Measure X} [SFinite μ]
    (T : ℝ → (Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ)) (ω : X → ℝ) (hω : Measurable ω)
    (hT_cont : ∀ ψ, Continuous fun t => T t ψ)
    (hT_ae : ∀ t ψ, T t ψ =ᵐ[μ] fun x => Complex.exp (I * ((t * ω x : ℝ) : ℂ)) • ψ x) (ω₀ : ℝ) (ψ : Lp E 2 μ) :
    let gw : X → ℂ := fun x => ((Real.sqrt Real.pi * Real.exp (-((ω x - ω₀) ^ 2 / 4)) : ℝ) : ℂ)
    ∃ hmem : MemLp (fun x => gw x • ψ x) 2 μ,
      Integrable (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) • T t ψ) volume ∧
      (∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) • T t ψ ∂volume) = hmem.toLp _ := by
  intro gw
  have hgw_meas : Measurable gw :=
    Complex.continuous_ofReal.measurable.comp (measurable_const.mul (Real.continuous_exp.measurable.comp ((((hω.sub measurable_const).pow_const 2).div_const 4).neg)))
  have hmem : MemLp (fun x => gw x • ψ x) 2 μ := by
    refine ((Lp.memLp ψ).norm.const_mul (Real.sqrt Real.pi)).mono' (hgw_meas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable ψ)) (ae_of_all _ fun x => ?_)
    rw [norm_smul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simp only [gw, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hc_cont : Continuous fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) :=
    Complex.continuous_exp.comp (((Complex.continuous_ofReal.pow 2).neg).sub (continuous_const.mul Complex.continuous_ofReal))
  have hint_fn : Integrable (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) • T t ψ) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).mul_const ‖ψ‖).mono'
      (hc_cont.aestronglyMeasurable.smul (hT_cont ψ).aestronglyMeasurable) (ae_of_all _ fun t => by rw [norm_smul, (T t).norm_map, Complex.norm_exp]; simp [sq])
  refine ⟨hmem, hint_fn, ext_inner_left ℂ fun φ => ?_⟩
  rw [← innerSL_apply_apply (𝕜 := ℂ) φ, ← (innerSL ℂ φ).integral_comp_comm hint_fn]; simp only [innerSL_apply_apply, inner_smul_right]
  have hinner_t (t : ℝ) : ⟪φ, T t ψ⟫_ℂ = ∫ x, Complex.exp (I * ((t * ω x : ℝ) : ℂ)) * ⟪φ x, ψ x⟫_ℂ ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_; filter_upwards [hT_ae t ψ] with x hx; rw [hx, inner_smul_right]
  simp_rw [hinner_t, ← integral_const_mul]
  let G : ℝ → X → ℂ := fun t x => Complex.exp (I * (((ω x - ω₀ : ℝ) : ℂ)) * (t : ℂ)) * Complex.exp (-1 * (t : ℂ) ^ 2) * ⟪φ x, ψ x⟫_ℂ
  simp_rw [show ∀ (t : ℝ) x, Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) * (Complex.exp (I * ((t * ω x : ℝ) : ℂ)) * ⟪φ x, ψ x⟫_ℂ) = G t x
    from fun t x => by dsimp only [G]; rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring]
  have hG_int : Integrable (Function.uncurry G) (volume.prod μ) := by
    have h1 : Measurable fun p : ℝ × X => Complex.exp (I * (((ω p.2 - ω₀ : ℝ) : ℂ)) * (p.1 : ℂ)) * Complex.exp (-1 * (p.1 : ℂ) ^ 2) :=
      (Complex.continuous_exp.measurable.comp ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        ((hω.comp measurable_snd).sub measurable_const))).mul (Complex.continuous_ofReal.measurable.comp measurable_fst))).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul ((Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const 2)))
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).mul_prod (L2.integrable_inner (𝕜 := ℂ) φ ψ).norm).mono'
      (h1.aestronglyMeasurable.mul (L2.integrable_inner (𝕜 := ℂ) φ ψ).aestronglyMeasurable.comp_snd) (ae_of_all _ fun ⟨t, x⟩ => ?_)
    dsimp only [Function.uncurry, G]; rw [norm_mul, norm_mul,
      show ‖Complex.exp (I * (((ω x - ω₀ : ℝ) : ℂ)) * (t : ℂ))‖ = 1 by
        rw [show I * (((ω x - ω₀ : ℝ) : ℂ)) * (t : ℂ) = (((ω x - ω₀) * t : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I],
      one_mul, show ‖Complex.exp (-1 * (t : ℂ) ^ 2)‖ = Real.exp (-1 * t ^ 2) by rw [Complex.norm_exp]; congr 1; simp [sq]]
  rw [integral_integral_swap hG_int]; dsimp only [G]; simp_rw [integral_mul_const]; rw [L2.inner_def]
  refine integral_congr_ae ?_; filter_upwards [hmem.coeFn_toLp] with x hx
  rw [hx, inner_smul_right]; congr 1; rw [fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (((ω x - ω₀ : ℝ) : ℂ))]
  simp only [gw, div_one, mul_one]
  rw [show (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) by rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num,
    show Complex.exp (-(((ω x - ω₀ : ℝ) : ℂ) ^ 2) / 4) = (Real.exp (-((ω x - ω₀) ^ 2 / 4)) : ℂ) by rw [Complex.ofReal_exp]; congr 1; push_cast; ring]
  push_cast; rfl

private lemma tachyonic_disjoint_of_nonneg_energy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ν : Measure (Fin 3 → ℝ)} [SFinite ν] {μ : ℝ} (hμ : 0 < μ)
    (ρ : PoincareCover →* (Lp E 2 ν →ₗᵢ[ℂ] Lp E 2 ν)) (ω : (Fin 3 → ℝ) → ℝ) (hω : Measurable ω) (hω_nn : ∀ q, 0 ≤ ω q)
    (hρ_cont : ∀ ψ, Continuous fun a : Momentum => ρ (poincareTrans a) ψ)
    (hρ_ae : ∀ (t : ℝ) ψ, ρ (poincareTrans ![t, 0, 0, 0]) ψ =ᵐ[ν] fun q => Complex.exp (I * ((t * ω q : ℝ) : ℂ)) • ψ q) :
    IsEmpty (PoincareRepEquiv (wignerTachyonicL2Rep μ) ρ) := ⟨fun e => by
  have hcont_t : Continuous fun t : ℝ => (![t, 0, 0, 0] : Momentum) :=
    continuous_pi fun i => by fin_cases i <;> [exact continuous_id; exact continuous_const; exact continuous_const; exact continuous_const]
  let ω₁ : TachyonChart → ℝ := fun x => tachyonSign x.1 * tachyonEnergy μ x.2
  have hω₁ : Measurable ω₁ := (((continuous_of_discreteTopology (f := tachyonSign)).comp continuous_fst).mul ((continuous_tachyonEnergy μ).comp continuous_snd)).measurable
  have hT₁_ae (t : ℝ) (ψ : WignerTachyonicL2 μ) :
      wignerTachyonicL2Rep μ (poincareTrans ![t, 0, 0, 0]) ψ =ᵐ[lorentzTachyonicMeasure μ]
        fun x => Complex.exp (I * ((t * ω₁ x : ℝ) : ℂ)) • ψ x := by
    filter_upwards [wignerTachyonicL2Rep_trans_coeFn μ ![t, 0, 0, 0] ψ] with x hx; rw [hx]; simp [minkDot, tachyonVec, ω₁]
  set ω₀ : ℝ := -(μ + 2); set a : ℝ := (μ + 2) - Real.sqrt (μ + 1 / 4); set b : ℝ := μ + 2
  have ha : 0 ≤ a := by
    have : Real.sqrt (μ + 1 / 4) ≤ μ + 2 := by rw [← Real.sqrt_sq (by linarith : 0 ≤ μ + 2)]; exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hab : a < b := by linarith [Real.sqrt_pos.mpr (by linarith : 0 < μ + 1 / 4)]
  let ψ := tachyonWavepacket hμ false
  obtain ⟨hm₁, hint₁, heq₁⟩ := gaussFilter_gen (fun t => wignerTachyonicL2Rep μ (poincareTrans ![t, 0, 0, 0])) ω₁ hω₁
    (fun φ => (wignerTachyonicL2Rep_trans_continuous μ φ).comp hcont_t) hT₁_ae ω₀ ψ
  obtain ⟨hm₂, _, heq₂⟩ := gaussFilter_gen (fun t => ρ (poincareTrans ![t, 0, 0, 0])) ω hω
    (fun φ => (hρ_cont φ).comp hcont_t) hρ_ae ω₀ (e.toEquiv ψ)
  have hnorm_sq {X F : Type} [MeasurableSpace X] [NormedAddCommGroup F] [InnerProductSpace ℂ F] {m : Measure X} (φ : Lp F 2 m) :
      ‖φ‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 ∂m := by
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) φ φ)
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) φ φ)] at hi; simpa only [inner_self_eq_norm_sq] using hi
  have hint_sq {X F : Type} [MeasurableSpace X] [NormedAddCommGroup F] [InnerProductSpace ℂ F] {m : Measure X} (φ : Lp F 2 m) :
      Integrable (fun x => ‖φ x‖ ^ 2) m := by
    simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) φ φ).re
  have hU_filt : e.toEquiv (∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) • wignerTachyonicL2Rep μ (poincareTrans ![t, 0, 0, 0]) ψ ∂volume) =
      ∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) • ρ (poincareTrans ![t, 0, 0, 0]) (e.toEquiv ψ) ∂volume := by
    have hcomm := e.toEquiv.toLinearIsometry.toContinuousLinearMap.integral_comp_comm hint₁
    change ∫ t : ℝ, e.toEquiv _ ∂volume = e.toEquiv (∫ t : ℝ, _ ∂volume) at hcomm
    rw [← hcomm]; exact integral_congr_ae (ae_of_all _ fun t => by simp [map_smul, e.intertwine])
  have hnorm_eq : ∫ x, ‖(hm₁.toLp _) x‖ ^ 2 ∂lorentzTachyonicMeasure μ = ∫ q, ‖(hm₂.toLp _) q‖ ^ 2 ∂ν := by
    rw [← hnorm_sq, ← hnorm_sq, ← heq₁, ← heq₂, ← hU_filt, e.toEquiv.norm_map]
  have hlow : (Real.sqrt Real.pi * Real.exp (-(a ^ 2 / 4))) ^ 2 * ‖ψ‖ ^ 2 ≤ ∫ x, ‖(hm₁.toLp _) x‖ ^ 2 ∂lorentzTachyonicMeasure μ := by
    rw [hnorm_sq, ← integral_const_mul]; refine integral_mono_ae ((hint_sq ψ).const_mul _) (hint_sq _) ?_
    filter_upwards [(tachyonSheetPacket_memLp hμ false).coeFn_toLp, hm₁.coeFn_toLp] with x hx hto
    rw [hto, norm_smul, mul_pow (‖_‖)]; by_cases h0 : ψ x = 0
    · simp [h0]
    · have hmem : x ∈ ({false} ×ˢ tachyonBall μ) := by
        by_contra hnot; dsimp only [ψ, tachyonWavepacket] at h0; rw [hx, Set.indicator_of_notMem hnot] at h0; exact h0 rfl
      obtain ⟨hf, hq⟩ := hmem; obtain ⟨_, hlo, hhi⟩ := tachyonBall_bounds hμ hq
      have habs : |ω₁ x - ω₀| ≤ a := by
        simp only [ω₁, ω₀, Set.mem_singleton_iff.mp hf, tachyonSign, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, sub_neg_eq_add]
        rw [abs_of_nonneg (by linarith)]; linarith
      have hle : (ω₁ x - ω₀) ^ 2 ≤ a ^ 2 := by rw [← sq_abs (ω₁ x - ω₀)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)) 2) (sq_nonneg _)
  have hhigh : ∫ q, ‖(hm₂.toLp _) q‖ ^ 2 ∂ν ≤ (Real.sqrt Real.pi * Real.exp (-(b ^ 2 / 4))) ^ 2 * ‖e.toEquiv ψ‖ ^ 2 := by
    rw [hnorm_sq, ← integral_const_mul]; refine integral_mono_ae (hint_sq _) ((hint_sq (e.toEquiv ψ)).const_mul _) ?_
    filter_upwards [hm₂.coeFn_toLp] with q hto
    rw [hto, norm_smul, mul_pow (‖_‖), Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
    have hge : b ^ 2 ≤ (ω q - ω₀) ^ 2 := by
      have : b ≤ |ω q - ω₀| := by simp only [ω₀, b, sub_neg_eq_add]; rw [abs_of_nonneg (by linarith [hω_nn q])]; linarith [hω_nn q]
      rw [← sq_abs (ω q - ω₀)]; exact pow_le_pow_left₀ (by linarith) this 2
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)) 2) (sq_nonneg _)
  have hcmp : (Real.sqrt Real.pi * Real.exp (-(a ^ 2 / 4))) ^ 2 * ‖ψ‖ ^ 2 ≤ (Real.sqrt Real.pi * Real.exp (-(b ^ 2 / 4))) ^ 2 * ‖ψ‖ ^ 2 := by
    have := hlow.trans (hnorm_eq.le.trans hhigh); rwa [e.toEquiv.norm_map] at this
  have hsq_le := le_of_mul_le_mul_right hcmp (sq_pos_of_pos (norm_pos_iff.mpr (tachyonWavepacket_ne_zero hμ false)))
  have hle1 : Real.sqrt Real.pi * Real.exp (-(a ^ 2 / 4)) ≤ Real.sqrt Real.pi * Real.exp (-(b ^ 2 / 4)) := by
    nlinarith [mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.exp_pos (-(a ^ 2 / 4))), mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.exp_pos (-(b ^ 2 / 4)))]
  have hba : b ^ 2 ≤ a ^ 2 := by linarith [Real.exp_le_exp.mp (le_of_mul_le_mul_left hle1 (Real.sqrt_pos.mpr Real.pi_pos))]
  nlinarith⟩

/-- **Tachyonic–Massive Disjointness:** No tachyonic `L²` representation is unitarily equivalent to a massive one. -/
theorem not_tachyonic_massive_l2_equiv {μ m : ℝ} (hμ : 0 < μ) (hm : 0 < m) (n : ℕ) :
    IsEmpty (PoincareRepEquiv (wignerTachyonicL2Rep μ) (wignerMassiveL2Rep hm n)) :=
  tachyonic_disjoint_of_nonneg_energy hμ (wignerMassiveL2Rep hm n) (massShellEnergy m) (continuous_massShellEnergy m).measurable
    (fun q => (massShellEnergy_pos hm q).le) (wignerMassiveL2Rep_trans_continuous hm n) fun t ψ => by
      filter_upwards [wignerMassiveL2Op_coeFn hm n (poincareTrans ![t, 0, 0, 0]) ψ] with q hq
      change (wignerMassiveL2Op hm n (poincareTrans ![t, 0, 0, 0]) ψ) q = _
      rw [hq]; simp [wignerFiberUnitary, poincareTrans, wignerRotSU2_one, minkDot, massShellChart_zero]

/-- **Tachyonic–Massless Disjointness:** No tachyonic `L²` representation is unitarily equivalent to a massless one. -/
theorem not_tachyonic_massless_l2_equiv {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    IsEmpty (PoincareRepEquiv (wignerTachyonicL2Rep μ) (wignerMasslessL2Rep k)) :=
  tachyonic_disjoint_of_nonneg_energy hμ (wignerMasslessL2Rep k) lightConeEnergy continuous_lightConeEnergy.measurable
    lightConeEnergy_nonneg (wignerMasslessL2Rep_trans_continuous k) fun t ψ => by
      filter_upwards [wignerMasslessL2Op_coeFn k (poincareTrans ![t, 0, 0, 0]) ψ,
        show ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0 by rw [ae_iff]; simp] with q hq hq0
      change (wignerMasslessL2Op k (poincareTrans ![t, 0, 0, 0]) ψ) q = _
      rw [hq]; simp [wignerMasslessMultiplier, poincareTrans, hq0, wignerPhaseCircle_one, minkDot, lightConeChart_zero]

/-- **Massive–Massless Disjointness** in terms of `PoincareRepEquiv`. -/
theorem not_massive_massless_poincareRepEquiv {m : ℝ} (hm : 0 < m) (n : ℕ) (k : ℤ) :
    IsEmpty (PoincareRepEquiv (wignerMassiveL2Rep hm n) (wignerMasslessL2Rep k)) :=
  ⟨fun e => (not_massive_massless_l2_equiv hm n k).false ⟨e.toEquiv, e.intertwine⟩⟩

/-- **Master Theorem for Zero-Momentum and Tachyonic Wigner Unitary Representations:**
combines finite-dimensional `SL(2, ℂ)` unitary triviality, infinite-dimensional principal-series
unitarity and parity, the `SU(1, 1) ≃* SL(2, ℝ)` tachyonic little-group isomorphism, Lorentz-invariant
tachyonic `L²` representation with strong translation continuity and non-vacuity, and full 4-sector
pairwise unitary inequivalence. -/
theorem wigner_tachyonic_and_zero_orbits_master {ν m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (n : ℕ) (k m₀ : ℤ) :
    (∀ (d : ℕ) (ρ : SL2C →* (EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d))),
      (∀ v, Continuous fun A : SL2C => ρ A v) → ∀ A, ρ A = 1) ∧
    (∀ ψ : SL2CPrincipalSeriesL2, wignerZeroPrincipalSeriesRep ν m₀ (poincareRot (-1)) ψ = ((-1 : ℂ) ^ m₀) • ψ) ∧
    (∃ A : SL2C, sl2cPrincipalSeriesRep ν m₀ A ≠ 1) ∧
    Nonempty (SU11 ≃* SL2R) ∧
    (∀ A : SL2C, Measure.map (boostTachyon μ A) (lorentzTachyonicMeasure μ) = lorentzTachyonicMeasure μ) ∧
    (∀ ψ : WignerTachyonicL2 μ, Continuous fun a : Momentum => wignerTachyonicL2Rep μ (poincareTrans a) ψ) ∧
    (tachyonWavepacket hμ true ≠ 0) ∧
    IsEmpty (PoincareRepEquiv wignerZeroTrivialRep (wignerMassiveL2Rep hm n)) ∧
    IsEmpty (PoincareRepEquiv wignerZeroTrivialRep (wignerMasslessL2Rep k)) ∧
    IsEmpty (PoincareRepEquiv wignerZeroTrivialRep (wignerTachyonicL2Rep μ)) ∧
    IsEmpty (PoincareRepEquiv (wignerZeroPrincipalSeriesRep ν m₀) (wignerMassiveL2Rep hm n)) ∧
    IsEmpty (PoincareRepEquiv (wignerZeroPrincipalSeriesRep ν m₀) (wignerMasslessL2Rep k)) ∧
    IsEmpty (PoincareRepEquiv (wignerZeroPrincipalSeriesRep ν m₀) (wignerTachyonicL2Rep μ)) ∧
    IsEmpty (PoincareRepEquiv (wignerTachyonicL2Rep μ) (wignerMassiveL2Rep hm n)) ∧
    IsEmpty (PoincareRepEquiv (wignerTachyonicL2Rep μ) (wignerMasslessL2Rep k)) ∧
    IsEmpty (PoincareRepEquiv (wignerMassiveL2Rep hm n) (wignerMasslessL2Rep k)) :=
  let hz := zero_sector_disjoint (ν := ν) (m := m) (μ := μ) hm hμ n k m₀
  ⟨fun _ ρ hc A => sl2c_finite_dim_unitary_trivial ρ hc A,
   wignerZeroPrincipalSeriesRep_neg_one ν m₀, sl2cPrincipalSeriesRep_nontrivial ν m₀, ⟨su11MulEquivSL2R⟩,
   lorentzTachyonicMeasure_map_boostTachyon μ, wignerTachyonicL2Rep_trans_continuous μ, tachyonWavepacket_ne_zero hμ true,
   hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1,
   not_tachyonic_massive_l2_equiv hμ hm n, not_tachyonic_massless_l2_equiv hμ k, not_massive_massless_poincareRepEquiv hm n k⟩

/-- Sanity checks: principal-series boson/fermion parity, Cayley isomorphism, and concrete 4-sector separation. -/
example (ψ : SL2CPrincipalSeriesL2) :
    wignerZeroPrincipalSeriesRep 1 2 (poincareRot (-1)) ψ = ψ ∧
    wignerZeroPrincipalSeriesRep 1 1 (poincareRot (-1)) ψ = -ψ ∧
    IsEmpty (PoincareRepEquiv (wignerTachyonicL2Rep 1) (wignerMassiveL2Rep zero_lt_one 0)) ∧
    IsEmpty (PoincareRepEquiv (wignerTachyonicL2Rep 1) (wignerMasslessL2Rep 0)) :=
  ⟨by simpa using wignerZeroPrincipalSeriesRep_neg_one 1 2 ψ, by simpa using wignerZeroPrincipalSeriesRep_neg_one 1 1 ψ,
   not_tachyonic_massive_l2_equiv zero_lt_one zero_lt_one 0, not_tachyonic_massless_l2_equiv zero_lt_one 0⟩

end
end EverythingIsALie.Spacetime.Wigner