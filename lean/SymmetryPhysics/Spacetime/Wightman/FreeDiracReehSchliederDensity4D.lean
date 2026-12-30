/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeDiracReehSchliederFL4D

/-!
# Fermionic CAR Sector Completeness and Unconditional Local Reeh–Schlieder Cyclicity (4D Dirac)

Discharges global translated mixed-word density unconditionally on the full fermionic CAR Fock
space `FermionicFockHilbert m` (`m > 0`) for every nonempty open spacetime region `𝒪 ⊆ ℝ⁴`:

1. **Spinor Inversion & Fermionic Sector Completeness
   (`dirac_sector_eq_zero_of_orth_local_shifted_prod`):**
   Combines spatial Fourier uniqueness (`ae_eq_zero_of_complex_spatialFourier_zero`), plane-wave
   local bump coverings (`exists_local_nonvanishing_bump_family`), and spinor orthogonality
   (`uSpinorBar_dot_uSpinor`, `vSpinorBar_dot_vSpinor`) to prove that any `n`-particle antisymmetric
   fermionic sector state orthogonal to all translated local creation products vanishes identically.
2. **Top-Sector Extraction & Unconditional Global Mixed-Word Density
   (`freeDirac_global_translated_monomials_dense`):**
   Strong induction on particle number `n` establishes density of translated local mixed `ψ`/`ψ†`
   monomials in `FermionicFockHilbert m`.
3. **Unconditional Local Reeh–Schlieder Cyclicity (`freeDirac_reeh_schlieder_local_cyclicity`):**
   Concludes that `localStarFieldMonomials (freeDiracWightmanField hm) 𝒪` has dense span in
   `FermionicFockHilbert m` for every nonempty open `𝒪 ⊆ ℝ⁴`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

/-! ### Section 1: Spinor Inversion & Product-Measure Splitting -/

private def diracSpinorCoeff {m : ℝ} (hm : 0 < m) (isAnti : Bool) (α : Fin 4) (s : Fin 2)
    (q : Fin 3 → ℝ) : ℂ :=
  if isAnti then vSpinor hm q s α else star (uSpinor hm q s α)

private def diracDualSpinorCoeff {m : ℝ} (hm : 0 < m) (isAnti : Bool) (t : Fin 2) (α : Fin 4)
    (q : Fin 3 → ℝ) : ℂ :=
  if isAnti then (-(2 * m : ℂ))⁻¹ * vSpinorBar hm q t α
  else (2 * m : ℂ)⁻¹ * star (uSpinorBar hm q t α)

private lemma sum_diracDual_mul_spinor {m : ℝ} (hm : 0 < m) (isAnti : Bool) (q : Fin 3 → ℝ)
    (t s : Fin 2) :
    ∑ α : Fin 4, diracDualSpinorCoeff hm isAnti t α q * diracSpinorCoeff hm isAnti α s q =
      if t = s then 1 else 0 := by
  have h2m : (2 * m : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * m := by positivity
    exact_mod_cast this.ne'
  cases isAnti
  · simp only [diracDualSpinorCoeff, diracSpinorCoeff, Bool.false_eq_true, ↓reduceIte,
      mul_assoc, ← Finset.mul_sum]
    have hstar : ∑ α : Fin 4, star (uSpinorBar hm q t α) * star (uSpinor hm q s α) =
        star (∑ α : Fin 4, uSpinorBar hm q t α * uSpinor hm q s α) := by
      rw [star_sum]; exact Finset.sum_congr rfl fun α _ => (star_mul' _ _).symm
    rw [hstar, uSpinorBar_dot_uSpinor hm q t s]
    by_cases hts : t = s
    · subst hts
      have hre : star (2 * (m : ℂ)) = 2 * (m : ℂ) := by
        rw [star_mul', Complex.star_def, map_ofNat, Complex.conj_ofReal, mul_comm]
      simp only [↓reduceIte, hre]; exact inv_mul_cancel₀ h2m
    · simp [hts]
  · simp only [diracDualSpinorCoeff, diracSpinorCoeff, ↓reduceIte, mul_assoc, ← Finset.mul_sum,
      vSpinorBar_dot_vSpinor hm q t s]
    by_cases hts : t = s
    · subst hts; simp only [↓reduceIte]; exact inv_mul_cancel₀ (neg_ne_zero.mpr h2m)
    · simp [hts]

private def diracModeSplitEquiv (n : ℕ) :
    (Fin n → DiracModeIdx) ≃ᵐ ((Fin n → Bool) × (Fin n → Fin 2)) × (Fin n → (Fin 3 → ℝ)) where
  toFun x := ((fun k => (x k).1, fun k => (x k).2.1), fun k => (x k).2.2)
  invFun p k := (p.1.1 k, p.1.2 k, p.2 k)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((measurable_pi_lambda _ fun k => measurable_fst.comp (measurable_pi_apply k)).prodMk
      (measurable_pi_lambda _ fun k => (measurable_fst.comp measurable_snd).comp (measurable_pi_apply k))).prodMk
      (measurable_pi_lambda _ fun k => (measurable_snd.comp measurable_snd).comp (measurable_pi_apply k))
  measurable_invFun := measurable_pi_lambda _ fun k =>
    ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)).prodMk
      (((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_pi_apply k).comp measurable_snd))

private lemma measurePreserving_diracModeSplitEquiv_symm (m : ℝ) (n : ℕ) :
    MeasurePreserving (diracModeSplitEquiv n).symm
      (((Measure.count : Measure (Fin n → Bool)).prod (Measure.count : Measure (Fin n → Fin 2))).prod
        (prodMeasure (onShellMeasure m) n))
      (prodMeasure (diracModeMeasure m) n) := by
  refine ⟨(diracModeSplitEquiv n).symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (diracModeSplitEquiv n).symm.measurable (MeasurableSet.univ_pi hs),
    Measure.prod_apply ((diracModeSplitEquiv n).symm.measurable (MeasurableSet.univ_pi hs)),
    MeasureTheory.lintegral_prod _ (measurable_of_countable _).aemeasurable]
  simp only [lintegral_count, tsum_fintype]
  have hslice (b : Fin n → Bool) (t : Fin n → Fin 2) :
      prodMeasure (onShellMeasure m) n (Prod.mk (b, t) ⁻¹' ((diracModeSplitEquiv n).symm ⁻¹' Set.univ.pi s)) =
      ∏ k : Fin n, onShellMeasure m { qk : Fin 3 → ℝ | (b k, t k, qk) ∈ s k } := by
    have hset : Prod.mk (b, t) ⁻¹' ((diracModeSplitEquiv n).symm ⁻¹' Set.univ.pi s) =
        Set.univ.pi (fun k : Fin n => { qk : Fin 3 → ℝ | (b k, t k, qk) ∈ s k }) := by
      ext q; simp [diracModeSplitEquiv]
    rw [hset, prodMeasure, Measure.pi_pi]
  simp_rw [hslice]
  let eSplit : (Fin n → Bool × Fin 2) ≃ (Fin n → Bool) × (Fin n → Fin 2) :=
    { toFun := fun f => (fun k => (f k).1, fun k => (f k).2),
      invFun := fun p k => (p.1 k, p.2 k), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type',
    ← Equiv.sum_comp eSplit
      (fun p : (Fin n → Bool) × (Fin n → Fin 2) => ∏ k : Fin n, onShellMeasure m { qk : Fin 3 → ℝ | (p.1 k, p.2 k, qk) ∈ s k })]
  simp only [eSplit, Equiv.coe_fn_mk]
  rw [← Fintype.prod_sum fun k (p : Bool × Fin 2) =>
      onShellMeasure m { qk : Fin 3 → ℝ | (p.1, p.2, qk) ∈ s k }]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  rw [diracModeMeasure, Measure.prod_apply (hs k), lintegral_count, tsum_fintype]
  refine Finset.sum_congr rfl fun bk _ => ?_
  rw [Measure.prod_apply (measurable_prodMk_left (hs k)), lintegral_count, tsum_fintype]
  rfl

private lemma integral_prodDiracMode_eq_sum {m : ℝ} {n : ℕ} {F : (Fin n → DiracModeIdx) → ℂ}
    (hF : Integrable F (prodMeasure (diracModeMeasure m) n)) :
    ∫ x : Fin n → DiracModeIdx, F x ∂(prodMeasure (diracModeMeasure m) n) =
      ∑ isAnti : Fin n → Bool, ∑ s : Fin n → Fin 2,
        ∫ q : Fin n → (Fin 3 → ℝ), F (fun k => (isAnti k, s k, q k)) ∂(prodMeasure (onShellMeasure m) n) := by
  let mp := measurePreserving_diracModeSplitEquiv_symm m n
  have hF' : Integrable (fun p : ((Fin n → Bool) × (Fin n → Fin 2)) × (Fin n → (Fin 3 → ℝ)) =>
      F ((diracModeSplitEquiv n).symm p))
      (((Measure.count : Measure (Fin n → Bool)).prod (Measure.count : Measure (Fin n → Fin 2))).prod
        (prodMeasure (onShellMeasure m) n)) :=
    (mp.integrable_comp_emb (diracModeSplitEquiv n).symm.measurableEmbedding).mpr hF
  rw [← mp.integral_comp (diracModeSplitEquiv n).symm.measurableEmbedding F,
    integral_prod _ hF', integral_fintype Integrable.of_finite]
  have hmeas_one (p : (Fin n → Bool) × (Fin n → Fin 2)) :
      (((Measure.count : Measure (Fin n → Bool)).prod (Measure.count : Measure (Fin n → Fin 2))).real {p}) = 1 := by
    rw [Measure.real, show ({p} : Set _) = {p.1} ×ˢ {p.2} by ext x; simp [Prod.ext_iff],
      Measure.prod_prod, Measure.count_singleton, Measure.count_singleton, mul_one, ENNReal.toReal_one]
  simp_rw [hmeas_one, one_smul]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl

private lemma diracShiftedCreate_coeFn {m : ℝ} (hm : 0 < m) (isAnti : Bool) (α : Fin 4)
    (a : Momentum) (f : TestFn4D) :
    diracShiftedCreate hm (!isAnti) α a f =ᵐ[diracModeMeasure m]
      fun x => Complex.exp (I * (minkDot (onShellFourMom hm x.2.2) a : ℂ)) *
        if x.1 = isAnti then diracSpinorCoeff hm isAnti α x.2.1 x.2.2 * fourierOnShell hm f x.2.2 else 0 := by
  cases isAnti
  · filter_upwards [diracOneParticleUnitary_trans_coeFn hm a (diracCreateMode hm true α f),
      (memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm f α)).coeFn_toLp] with x h1 h2
    exact h1.trans (congr_arg _ (by simpa [diracCreateMode, diracModeLp, diracSectorFn, diracSpinorCoeff] using h2))
  · filter_upwards [diracOneParticleUnitary_trans_coeFn hm a (diracCreateMode hm false α f),
      (memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm f α)).coeFn_toLp] with x h1 h2
    exact h1.trans (congr_arg _ (by simpa [diracCreateMode, diracModeLp, diracSectorFn, diracSpinorCoeff] using h2))

/-! ### Section 2: Fermionic `n`-Particle Sector Completeness -/

lemma dirac_sector_eq_zero_of_orth_local_shifted_prod {m : ℝ} (hm : 0 < m)
    {x₀ : Momentum} {r : ℝ} (hr : 0 < r) {n : ℕ}
    (g : SectorLp (diracModeMeasure m) false n)
    (horth : ∀ (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
      (∀ k, Function.support (f k) ⊆ Metric.ball x₀ r) →
      ⟪g.1, (createSectorProdFermi (diracModeMeasure m)
        fun k => diracShiftedCreate hm (b k) (α k) (a k) (f k)).1⟫_ℂ = 0) :
    g = 0 := by
  obtain ⟨ι, hcnt, bump, hbump_supp, hbump_cover⟩ := exists_local_nonvanishing_bump_family hm x₀ hr
  have : Countable ι := hcnt
  let μq := prodMeasure (onShellMeasure m) n
  let μx := prodMeasure (diracModeMeasure m) n
  have hg_slice (isAnti : Fin n → Bool) (s : Fin n → Fin 2) :
      MemLp (fun q : Fin n → (Fin 3 → ℝ) => g.1 (fun k => (isAnti k, s k, q k))) 2 μq := by
    have hsq : Integrable (fun x : Fin n → DiracModeIdx => ‖g.1 x‖ ^ 2) μx :=
      (Lp.memLp g.1).norm.integrable_sq
    let mp := measurePreserving_diracModeSplitEquiv_symm m n
    have hsq' : Integrable (fun p : ((Fin n → Bool) × (Fin n → Fin 2)) × (Fin n → (Fin 3 → ℝ)) =>
        ‖g.1 ((diracModeSplitEquiv n).symm p)‖ ^ 2)
        (((Measure.count : Measure (Fin n → Bool)).prod (Measure.count : Measure (Fin n → Fin 2))).prod μq) :=
      (mp.integrable_comp_emb (diracModeSplitEquiv n).symm.measurableEmbedding).mpr hsq
    have hmeas' : AEStronglyMeasurable
        (fun p : ((Fin n → Bool) × (Fin n → Fin 2)) × (Fin n → (Fin 3 → ℝ)) =>
          g.1 ((diracModeSplitEquiv n).symm p))
        (((Measure.count : Measure (Fin n → Bool)).prod (Measure.count : Measure (Fin n → Fin 2))).prod μq) :=
      (Lp.aestronglyMeasurable g.1).comp_measurePreserving mp
    have hdiscrete_ae : ∀ {P : ((Fin n → Bool) × (Fin n → Fin 2)) → Prop},
        (∀ᵐ d ∂((Measure.count : Measure (Fin n → Bool)).prod (Measure.count : Measure (Fin n → Fin 2))), P d) →
        P (isAnti, s) := fun hP => by
      by_contra hnot
      have h0 : ((Measure.count : Measure (Fin n → Bool)).prod (Measure.count : Measure (Fin n → Fin 2)))
          {(isAnti, s)} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp hP)
      rw [show ({(isAnti, s)} : Set _) = {isAnti} ×ˢ {s} by ext x; simp [Prod.ext_iff],
        Measure.prod_prod, Measure.count_singleton, Measure.count_singleton, mul_one] at h0
      exact one_ne_zero h0
    have hslice_int : Integrable (fun q : Fin n → (Fin 3 → ℝ) => ‖g.1 (fun k => (isAnti k, s k, q k))‖ ^ 2) μq :=
      hdiscrete_ae hsq'.prod_right_ae
    have hslice_meas : AEStronglyMeasurable (fun q : Fin n → (Fin 3 → ℝ) => g.1 (fun k => (isAnti k, s k, q k))) μq :=
      ⟨fun q => hmeas'.mk _ ((isAnti, s), q),
       hmeas'.stronglyMeasurable_mk.comp_measurable (measurable_const.prodMk measurable_id),
       hdiscrete_ae (Measure.ae_ae_of_ae_prod hmeas'.ae_eq_mk)⟩
    exact (memLp_two_iff_integrable_sq_norm hslice_meas).mpr hslice_int
  have hspin_sum_zero (isAnti : Fin n → Bool) (α : Fin n → Fin 4) :
      ∀ᵐ q ∂μq, ∑ s : Fin n → Fin 2,
        star (g.1 (fun k => (isAnti k, s k, q k))) *
          ∏ k : Fin n, diracSpinorCoeff hm (isAnti k) (α k) (s k) (q k) = 0 := by
    have hae_idx (idx : Fin n → ι) :
        ∀ᵐ q ∂μq, (∑ s : Fin n → Fin 2,
          star (g.1 (fun k => (isAnti k, s k, q k))) *
            ∏ k : Fin n, diracSpinorCoeff hm (isAnti k) (α k) (s k) (q k)) *
          (∏ k : Fin n, fourierOnShell hm (bump (idx k)) (q k)) = 0 := by
      let f : Fin n → TestFn4D := fun k => bump (idx k)
      let H : (Fin n → (Fin 3 → ℝ)) → ℂ := fun q =>
        (∑ s : Fin n → Fin 2, star (g.1 (fun k => (isAnti k, s k, q k))) *
          ∏ k : Fin n, diracSpinorCoeff hm (isAnti k) (α k) (s k) (q k)) *
          (∏ k : Fin n, fourierOnShell hm (f k) (q k))
      have hspin_memLp (k : Fin n) (sk : Fin 2) :
          MemLp (fun q : Fin 3 → ℝ => diracSpinorCoeff hm (isAnti k) (α k) sk q * fourierOnShell hm (f k) q) 2
            (onShellMeasure m) := by
        cases h : isAnti k
        · exact memLp_uSpinor_mul_fourierOnShell hm (f k) (α k) sk
        · exact memLp_vSpinor_mul_fourierOnShell hm (f k) (α k) sk
      have hprod_memLp (s : Fin n → Fin 2) :
          MemLp (fun q : Fin n → (Fin 3 → ℝ) =>
            ∏ k : Fin n, diracSpinorCoeff hm (isAnti k) (α k) (s k) (q k) * fourierOnShell hm (f k) (q k)) 2 μq := by
        have h1 := memLp_fin_prod (onShellMeasure m) fun k : Fin n => (hspin_memLp k (s k)).toLp _
        refine h1.ae_eq ?_
        have hk (k : Fin n) : ∀ᵐ q ∂μq, (hspin_memLp k (s k)).toLp _ (q k) =
            diracSpinorCoeff hm (isAnti k) (α k) (s k) (q k) * fourierOnShell hm (f k) (q k) :=
          (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => onShellMeasure m) k).ae
            (hspin_memLp k (s k)).coeFn_toLp
        filter_upwards [ae_all_iff.mpr hk] with q hq
        exact Finset.prod_congr rfl fun k _ => hq k
      have hH_int : Integrable H μq := by
        have hsum : Integrable (fun q : Fin n → (Fin 3 → ℝ) =>
            ∑ s : Fin n → Fin 2, star (g.1 (fun k => (isAnti k, s k, q k))) *
              ∏ k : Fin n, diracSpinorCoeff hm (isAnti k) (α k) (s k) (q k) * fourierOnShell hm (f k) (q k)) μq :=
          integrable_finsetSum Finset.univ fun s _ => (hg_slice isAnti s).star.integrable_mul (hprod_memLp s)
        exact hsum.congr (ae_of_all _ fun q => by
          dsimp only [H]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by rw [Finset.prod_mul_distrib]; ring)
      refine ae_eq_zero_of_complex_spatialFourier_zero hm hH_int fun a => ?_
      have hzero := horth (fun k => !(isAnti k)) α f a (fun k => hbump_supp (idx k))
      rw [inner_sector_createSectorProdFermi (diracModeMeasure m) g] at hzero
      have hsqrt_ne : (Real.sqrt (Nat.factorial n : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
      have hint0 := (mul_eq_zero.mp hzero).resolve_left hsqrt_ne
      have hint_x : Integrable (fun x : Fin n → DiracModeIdx =>
          star (g.1 x) * ∏ k : Fin n, diracShiftedCreate hm (!(isAnti k)) (α k) (a k) (f k) (x k)) μx :=
        (Lp.memLp g.1).star.integrable_mul (memLp_fin_prod (diracModeMeasure m) _)
      have hae_prod : ∀ᵐ x ∂μx,
          star (g.1 x) * (∏ k : Fin n, diracShiftedCreate hm (!(isAnti k)) (α k) (a k) (f k) (x k)) =
          star (g.1 x) * (∏ k : Fin n,
            Complex.exp (I * (minkDot (onShellFourMom hm (x k).2.2) (a k) : ℂ)) *
              if (x k).1 = isAnti k then diracSpinorCoeff hm (isAnti k) (α k) (x k).2.1 (x k).2.2 *
                fourierOnShell hm (f k) (x k).2.2 else 0) := by
        have hk (k : Fin n) := (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => diracModeMeasure m) k).ae
          (diracShiftedCreate_coeFn hm (isAnti k) (α k) (a k) (f k))
        filter_upwards [ae_all_iff.mpr hk] with x hx
        congr 1; exact Finset.prod_congr rfl fun k _ => hx k
      rw [integral_congr_ae hae_prod, integral_prodDiracMode_eq_sum (hint_x.congr hae_prod)] at hint0
      rw [Finset.sum_eq_single isAnti] at hint0
      · have hint_s (s : Fin n → Fin 2) : Integrable (fun q : Fin n → (Fin 3 → ℝ) =>
            star (g.1 (fun k => (isAnti k, s k, q k))) *
              ∏ k : Fin n, Complex.exp (I * (minkDot (onShellFourMom hm (q k)) (a k) : ℂ)) *
                (diracSpinorCoeff hm (isAnti k) (α k) (s k) (q k) * fourierOnShell hm (f k) (q k))) μq := by
          have hbase := (hg_slice isAnti s).star.integrable_mul (hprod_memLp s)
          have hcont_exp : Continuous fun q : Fin n → (Fin 3 → ℝ) =>
              Complex.exp (I * ((∑ k : Fin n, minkDot (onShellFourMom hm (q k)) (a k) : ℝ) : ℂ)) :=
            Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_finsetSum _ fun k _ => by
                have hq : Continuous fun q : Fin n → (Fin 3 → ℝ) => onShellFourMom hm (q k) :=
                  (continuous_onShellFourMom hm).comp (continuous_apply k)
                unfold minkDot
                exact (((((continuous_apply 0).comp hq).mul continuous_const).sub (((continuous_apply 1).comp hq).mul continuous_const)).sub
                  (((continuous_apply 2).comp hq).mul continuous_const)).sub (((continuous_apply 3).comp hq).mul continuous_const))))
          refine (hbase.norm.mono' (hbase.aestronglyMeasurable.mul hcont_exp.aestronglyMeasurable)
            (ae_of_all _ fun q => by
              change ‖(star (g.1 (fun k => (isAnti k, s k, q k))) * _) * Complex.exp _‖ ≤
                ‖star (g.1 (fun k => (isAnti k, s k, q k))) * _‖
              rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])).congr
            (ae_of_all _ fun q => by
              change (star (g.1 (fun k => (isAnti k, s k, q k))) *
                  ∏ k : Fin n, diracSpinorCoeff hm (isAnti k) (α k) (s k) (q k) * fourierOnShell hm (f k) (q k)) *
                  Complex.exp (I * ((∑ k : Fin n, minkDot (onShellFourMom hm (q k)) (a k) : ℝ) : ℂ)) =
                star (g.1 (fun k => (isAnti k, s k, q k))) *
                  ∏ k : Fin n, Complex.exp (I * (minkDot (onShellFourMom hm (q k)) (a k) : ℂ)) *
                    (diracSpinorCoeff hm (isAnti k) (α k) (s k) (q k) * fourierOnShell hm (f k) (q k))
              rw [Finset.prod_mul_distrib (f := fun k : Fin n => Complex.exp _), ← Complex.exp_sum,
                ← Finset.mul_sum, Complex.ofReal_sum]; ring)
        simp only [↓reduceIte] at hint0
        rw [← integral_finsetSum _ fun s _ => hint_s s] at hint0
        rw [← hint0]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        dsimp only [H]; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_sum]
        ring
      · intro b' _ hne
        obtain ⟨k₀, hk₀⟩ : ∃ k₀, b' k₀ ≠ isAnti k₀ := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        refine Finset.sum_eq_zero fun s _ => integral_eq_zero_of_ae (ae_of_all _ fun q => ?_)
        change star (g.1 _) * _ = 0
        rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ isAnti) h
    filter_upwards [ae_all_iff.mpr hae_idx] with q hq
    choose idx hidx using fun k : Fin n => hbump_cover (q k)
    have hprod_ne : (∏ k : Fin n, fourierOnShell hm (bump (idx k)) (q k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => hidx k
    exact (mul_eq_zero.mp (hq idx)).resolve_right hprod_ne
  have hpointwise_zero (isAnti : Fin n → Bool) (t : Fin n → Fin 2) :
      ∀ᵐ q ∂μq, g.1 (fun k => (isAnti k, t k, q k)) = 0 := by
    filter_upwards [ae_all_iff.mpr (hspin_sum_zero isAnti)] with q hq
    have hinv : ∑ α : Fin n → Fin 4,
        (∏ k : Fin n, diracDualSpinorCoeff hm (isAnti k) (t k) (α k) (q k)) *
        (∑ s : Fin n → Fin 2, star (g.1 (fun k => (isAnti k, s k, q k))) *
          ∏ k : Fin n, diracSpinorCoeff hm (isAnti k) (α k) (s k) (q k)) = 0 :=
      Finset.sum_eq_zero fun α _ => by rw [hq α, mul_zero]
    have hswap : ∑ α : Fin n → Fin 4,
        (∏ k : Fin n, diracDualSpinorCoeff hm (isAnti k) (t k) (α k) (q k)) *
        (∑ s : Fin n → Fin 2, star (g.1 (fun k => (isAnti k, s k, q k))) *
          ∏ k : Fin n, diracSpinorCoeff hm (isAnti k) (α k) (s k) (q k)) =
        star (g.1 (fun k => (isAnti k, t k, q k))) := by
      calc _ = ∑ α : Fin n → Fin 4, ∑ s : Fin n → Fin 2,
              star (g.1 (fun k => (isAnti k, s k, q k))) *
                ∏ k : Fin n, diracDualSpinorCoeff hm (isAnti k) (t k) (α k) (q k) *
                  diracSpinorCoeff hm (isAnti k) (α k) (s k) (q k) :=
            Finset.sum_congr rfl fun α _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.prod_mul_distrib]; ring
        _ = ∑ s : Fin n → Fin 2, star (g.1 (fun k => (isAnti k, s k, q k))) *
              ∑ α : Fin n → Fin 4, ∏ k : Fin n,
                diracDualSpinorCoeff hm (isAnti k) (t k) (α k) (q k) *
                  diracSpinorCoeff hm (isAnti k) (α k) (s k) (q k) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ s : Fin n → Fin 2, star (g.1 (fun k => (isAnti k, s k, q k))) *
              ∏ k : Fin n, (if t k = s k then (1 : ℂ) else 0) :=
            Finset.sum_congr rfl fun s _ => by
              congr 1
              rw [← Fintype.prod_sum fun k αk =>
                diracDualSpinorCoeff hm (isAnti k) (t k) αk (q k) *
                  diracSpinorCoeff hm (isAnti k) αk (s k) (q k)]
              exact Finset.prod_congr rfl fun k _ => sum_diracDual_mul_spinor hm (isAnti k) (q k) (t k) (s k)
        _ = star (g.1 (fun k => (isAnti k, t k, q k))) := by
            rw [Finset.sum_eq_single t]
            · simp
            · intro s _ hne
              obtain ⟨k₀, hk₀⟩ : ∃ k₀, t k₀ ≠ s k₀ := by
                by_contra hall; push Not at hall; exact hne (funext fun k => (hall k).symm)
              rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀]), mul_zero]
            · intro h; exact absurd (Finset.mem_univ t) h
    rw [hswap] at hinv; simpa using congr_arg star hinv
  apply Subtype.ext
  have hnorm0 : ‖g.1‖ ^ 2 = 0 := by
    rw [lp_norm_sq_eq_integral_dirac g.1]
    have hnorm_c : ((∫ x : Fin n → DiracModeIdx, ‖g.1 x‖ ^ 2 ∂μx : ℝ) : ℂ) = 0 := by
      change Complex.ofRealCLM (∫ x : Fin n → DiracModeIdx, ‖g.1 x‖ ^ 2 ∂μx) = 0
      rw [← Complex.ofRealCLM.integral_comp_comm (Lp.memLp g.1).norm.integrable_sq]
      rw [integral_prodDiracMode_eq_sum (Complex.ofRealCLM.integrable_comp (Lp.memLp g.1).norm.integrable_sq)]
      exact Finset.sum_eq_zero fun isAnti _ => Finset.sum_eq_zero fun t _ =>
        integral_eq_zero_of_ae ((hpointwise_zero isAnti t).mono fun q hq => by simp [hq])
    exact_mod_cast hnorm_c
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

/-! ### Section 3: Top-Sector Extraction & Unconditional Local Reeh–Schlieder Cyclicity -/

private lemma fermiCreate_apply_succ (m : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m))
    (Φ : FermionicFockDom m) (k : ℕ) :
    fermiCreate m ψ Φ (k + 1) = createSector (diracModeMeasure m) false ψ (Φ k) := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ' _ _ ih =>
    rw [map_add, DFinsupp.add_apply, DFinsupp.add_apply, map_add, ih, createOp_single]
    congr 1
    by_cases hnk : n = k
    · subst hnk; simp
    · rw [DFinsupp.single_eq_of_ne (by omega : k + 1 ≠ n + 1),
        DFinsupp.single_eq_of_ne (by omega : k ≠ n), map_zero]

private lemma fermiAnnihil_apply (m : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m))
    (Φ : FermionicFockDom m) (k : ℕ) :
    fermiAnnihil m ψ Φ k = annihilSector (diracModeMeasure m) false ψ (Φ (k + 1)) := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ' _ _ ih =>
    rw [map_add, DFinsupp.add_apply, DFinsupp.add_apply, map_add, ih]
    congr 1
    cases n with
    | zero =>
      rw [annihilOp_single_zero, DFinsupp.zero_apply,
        DFinsupp.single_eq_of_ne (Nat.succ_ne_zero k), map_zero]
    | succ n' =>
      rw [annihilOp_single_succ]
      by_cases hnk : n' = k
      · subst hnk; simp
      · rw [DFinsupp.single_eq_of_ne (by omega : k ≠ n'),
          DFinsupp.single_eq_of_ne (by omega : k + 1 ≠ n' + 1), map_zero]

private lemma diracLetter_foldr_top_sector {m : ℝ} (hm : 0 < m) :
    ∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin 4) (g : Fin n → TestFn4D),
      let Φ := (List.ofFn fun k : Fin n => (b k, α k, g k)).foldr
        (fun p u => diracLetterOp hm p.1 p.2.1 p.2.2 u) (diracVac m)
      (∀ k, n < k → Φ k = 0) ∧
      Φ n = createSectorProdFermi (diracModeMeasure m) (fun k => diracCreateMode hm (b k) (α k) (g k))
  | 0, _, _, _ =>
    ⟨fun k hk => by simp [diracVac, fockVac, DFinsupp.single_eq_of_ne (by omega : k ≠ 0)],
     by simp [diracVac, fockVac, createSectorProdFermi]⟩
  | n + 1, b, α, g => by
    obtain ⟨hhi, htop⟩ := diracLetter_foldr_top_sector (hm := hm)
      (fun k : Fin n => b k.succ) (fun k => α k.succ) (fun k => g k.succ)
    set Φ' := (List.ofFn fun k : Fin n => (b k.succ, α k.succ, g k.succ)).foldr
      (fun p u => diracLetterOp hm p.1 p.2.1 p.2.2 u) (diracVac m)
    have hstep : (List.ofFn fun k : Fin (n + 1) => (b k, α k, g k)).foldr
          (fun p u => diracLetterOp hm p.1 p.2.1 p.2.2 u) (diracVac m) =
        fermiAnnihil m (diracAnnihilMode hm (b 0) (α 0) (g 0)) Φ' +
          fermiCreate m (diracCreateMode hm (b 0) (α 0) (g 0)) Φ' := by
      rw [List.ofFn_succ, List.foldr_cons]; rfl
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [hstep, DFinsupp.add_apply, fermiAnnihil_apply, hhi (k + 1) (by omega), map_zero, zero_add]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [fermiCreate_apply_succ, hhi k' (by omega), map_zero]
    · rw [hstep, DFinsupp.add_apply, fermiAnnihil_apply, hhi (n + 2) (by omega), map_zero, zero_add,
        fermiCreate_apply_succ, htop]; rfl

private lemma dirac_inner_evalWord_of_lower_zero {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m)
    {n : ℕ} (hlow : ∀ k < n, Ψ k = 0) (b : Fin n → Bool) (α : Fin n → Fin 4)
    (f : Fin n → TestFn4D) (a : Fin n → Momentum) :
    ⟪Ψ, (evalWord (freeDiracWightmanField hm)
      (List.ofFn fun k : Fin n => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k))) :
      FermionicFockHilbert m)⟫_ℂ =
    ⟪(Ψ n).1, (createSectorProdFermi (diracModeMeasure m)
      fun k => diracShiftedCreate hm (b k) (α k) (a k) (f k)).1⟫_ℂ := by
  let g : Fin n → TestFn4D := fun k => poincareTestAct (poincareTrans (a k)) (f k)
  have hcoe : (evalWord (freeDiracWightmanField hm) (List.ofFn fun k : Fin n => (b k, α k, g k)) :
      FermionicFockHilbert m) =
      fermionicDomEmbed m ((List.ofFn fun k : Fin n => (b k, α k, g k)).foldr
        (fun p u => diracLetterOp hm p.1 p.2.1 p.2.2 u) (diracVac m)) :=
    (fermionicFockDomain_coe_eq m _).trans
      (congr_arg (fermionicDomEmbed m) (fermionicDomEquiv_symm_evalWord hm _))
  have hsec := diracLetter_foldr_top_sector (hm := hm) b α g
  have hshift_eq : (fun k : Fin n => diracCreateMode hm (b k) (α k) (g k)) =
      fun k => diracShiftedCreate hm (b k) (α k) (a k) (f k) := funext fun k =>
    diracCreateMode_poincareTrans hm (b k) (α k) (a k) (f k)
  rw [hcoe, lp.inner_eq_tsum, tsum_eq_single n]
  · rw [fermionicDomEmbed_apply, hsec.2, hshift_eq]; rfl
  · intro k hk
    by_cases hlt : k < n
    · rw [hlow k hlt, inner_zero_left]
    · rw [fermionicDomEmbed_apply, hsec.1 k (by omega), inner_zero_right]

private lemma dirac_orth_to_all_shifted_eq_zero {m : ℝ} (hm : 0 < m) {x₀ : Momentum} {r : ℝ} (hr : 0 < r)
    (Ψ : FermionicFockHilbert m)
    (horth : ∀ (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
      (∀ k, Function.support (f k) ⊆ Metric.ball x₀ r) →
      ⟪Ψ, (evalWord (freeDiracWightmanField hm)
        (List.ofFn fun k : Fin n => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k))) :
        FermionicFockHilbert m)⟫_ℂ = 0) :
    Ψ = 0 := by
  have hsec : ∀ n : ℕ, Ψ n = 0 := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      refine dirac_sector_eq_zero_of_orth_local_shifted_prod hm (x₀ := x₀) hr (Ψ n) fun b α f a hf => ?_
      rw [← dirac_inner_evalWord_of_lower_zero hm Ψ ih b α f a]
      exact horth n b α f a hf
  exact lp.ext (funext hsec)

private lemma support_poincareTrans_subset_open_d {𝒪 : Set Momentum} {x₀ : Momentum} {R : ℝ}
    (hball : Metric.ball x₀ R ⊆ 𝒪) {f : TestFn4D} (hf : Function.support f ⊆ Metric.ball x₀ (R / 2))
    {c : Momentum} (hc : ‖c‖ < R / 2) :
    Function.support (poincareTestAct (poincareTrans c) f) ⊆ 𝒪 := by
  intro x hx
  have hfx : f (x - c) ≠ 0 := by simpa [poincareTestAct_apply, poincareTrans, sl2Act_one] using hx
  have hxc : ‖x - c - x₀‖ < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hf hfx
  exact hball (Metric.mem_ball.mpr (by
    rw [dist_eq_norm]
    calc ‖x - x₀‖ = ‖(x - c - x₀) + c‖ := by congr 1; abel
      _ ≤ ‖x - c - x₀‖ + ‖c‖ := norm_add_le _ _
      _ < R / 2 + R / 2 := add_lt_add hxc hc
      _ = R := add_halves R))

/-- **Unconditional Global Density of Translated Mixed Local Dirac Monomials:**
For every `m > 0` and every nonempty open `𝒪 ⊆ ℝ⁴`, the span of all spacetime-translated mixed
`ψ`/`ψ†` monomials smeared strictly inside `𝒪` is dense in `FermionicFockHilbert m`. -/
theorem freeDirac_global_translated_monomials_dense {m : ℝ} (hm : 0 < m) {𝒪 : Set Momentum}
    (h𝒪_open : IsOpen 𝒪) (h𝒪_ne : 𝒪.Nonempty) :
    Dense (Submodule.span ℂ
      { v : FermionicFockHilbert m | ∃ (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin 4)
        (f : Fin n → TestFn4D) (a : Fin n → Momentum),
        (∀ k, Function.support (f k) ⊆ 𝒪) ∧
        (∃ ε > 0, ∀ k, ∀ c : Momentum, ‖c‖ < ε → Function.support (poincareTestAct (poincareTrans c) (f k)) ⊆ 𝒪) ∧
        v = (evalWord (freeDiracWightmanField hm)
          (List.ofFn fun k => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k))) : FermionicFockHilbert m) } :
      Set (FermionicFockHilbert m)) :=
  Exists.elim h𝒪_ne fun x₀ hx₀ =>
    Exists.elim (Metric.isOpen_iff.mp h𝒪_open x₀ hx₀) fun R hR =>
      dense_span_of_orth_eq_zero fun Ψ hΨ =>
        dirac_orth_to_all_shifted_eq_zero hm (half_pos hR.1) Ψ fun n b α f a hf =>
          hΨ _ ⟨n, b, α, f, a,
            fun k _ hx => hR.2 (Metric.ball_subset_ball (half_le_self hR.1.le) (hf k hx)),
            ⟨R / 2, half_pos hR.1, fun k _ hc => support_poincareTrans_subset_open_d hR.2 (hf k) hc⟩, rfl⟩

/-- **Unconditional 4D Free Massive Dirac Local Reeh–Schlieder Cyclicity:**
For every `m > 0` and every nonempty open spacetime region `𝒪 ⊆ ℝ⁴`, the local `*-algebra`
polynomial subspace `𝒜*(𝒪) Ω` generated by mixed words of `ψ` and `ψ†` (equivalently `ψ` and `ψ̄`)
smeared inside `𝒪` is dense in `FermionicFockHilbert m`. -/
theorem freeDirac_reeh_schlieder_local_cyclicity {m : ℝ} (hm : 0 < m) {𝒪 : Set Momentum}
    (h𝒪_open : IsOpen 𝒪) (h𝒪_ne : 𝒪.Nonempty) :
    Dense (Submodule.span ℂ (localStarFieldMonomials (freeDiracWightmanField hm) 𝒪) :
      Set (FermionicFockHilbert m)) :=
  freeDirac_reeh_schlieder_star_wightman_cyclicity hm
    (freeDirac_global_translated_monomials_dense hm h𝒪_open h𝒪_ne)

end
end SymmetryPhysics.Spacetime.Wightman
