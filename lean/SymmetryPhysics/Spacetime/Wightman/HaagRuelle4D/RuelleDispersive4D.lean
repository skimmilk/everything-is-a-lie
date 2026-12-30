/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.RuelleExteriorBounds4D

/-!
# Ruelle `O((1 + |t|)^{-3/2})` Dispersive Decay of Massive 4D Klein–Gordon Wave Packets

Proves the stationary-phase Ruelle dispersive estimate (`kgWavePacket_dispersive_bound`) for
positive-frequency massive Klein–Gordon wave packets `kgWavePacket hm g` (`m > 0`,
`g ∈ C_c^∞(ℝ³)`):

- Outside a velocity-ball neighborhood `U ⊇ g.velocitySupport hm`, `kgWavePacket_rapid_decay_outside_nhd`
  already gives `O((1 + |t|)^{-2}) ≤ O((1 + |t|)^{-3/2})`.
- Inside `U` (for `|t| ≥ 1`), `kgWavePacket_stationary_bound` splits around the unique stationary
  point `p₀(x/t)` with a smooth cutoff at radius `ρ = |t|^{-1/2}`, giving an inner ball bound
  `O(ρ³) = O(|t|^{-3/2})` and an exterior two-step IBP bound `O(|t|⁻² ∫_{‖u‖ ≥ ρ/√3} ‖u‖⁻⁴ du)
  = O(|t|^{-3/2})`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace ENNReal

noncomputable section

/-- Explicit constant for the exterior double-IBP bound in `kgWavePacket_stationary_bound`. -/
private def stationaryExtConst (M₁ M₂ c₀ R_r T₁ T₂ H₀ H₁ H₂ : ℝ) : ℝ :=
  let K₀ := M₁ / c₀
  let K₁ := M₁ / c₀ + 6 * M₁ ^ 3 / c₀ ^ 2
  let C_Q2 := 6 * (M₁ ^ 2 + M₁ * R_r * M₂)
  let K₂ := M₂ * c₀⁻¹ * R_r + 12 * M₁ ^ 3 * c₀⁻¹ ^ 2 + M₁ * C_Q2 * c₀⁻¹ ^ 2 + 72 * M₁ ^ 5 * c₀⁻¹ ^ 3
  let L₁ := 4 * T₁ * H₀ + R_r * H₁
  let L₂ := (16 * T₂ + 4 * T₁) * H₀ + 8 * T₁ * R_r * H₁ + R_r ^ 2 * H₂
  K₁ ^ 2 * H₀ + K₀ * K₂ * H₀ + 3 * K₀ * K₁ * L₁ + K₀ ^ 2 * L₂

private lemma norm_add6_le {a b c d e f : ℂ} {A B C D E F : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ C) (hd : ‖d‖ ≤ D) (he : ‖e‖ ≤ E) (hf : ‖f‖ ≤ F) :
    ‖a + b + c + d + e + f‖ ≤ A + B + C + D + E + F :=
  (norm_add_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <| add_le_add
    ((norm_add_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <| add_le_add
      ((norm_add_le _ _).trans (add_le_add ha hb)) hc) hd) he) hf

/-- Stationary-phase `O(|t|^{-3/2})` bound for `∫ kgPhase hm t x p * h0.fn p` when `|t| ≥ 1` and
the stationary point `p₀` (`massVelocity hm p₀ = t⁻¹ • x`) lies in `closedBall 0 R`. -/
private lemma kgWavePacket_stationary_bound {m : ℝ} (hm : 0 < m) (h0 : MomProfile3D)
    {R M₁ M₂ c₀ R_r T₁ T₂ H₀ H₁ H₂ : ℝ}
    (hR_nn : 0 ≤ R) (hM₁_pos : 0 < M₁) (hM₂_nn : 0 ≤ M₂) (hc₀_pos : 0 < c₀) (hRr_pos : 0 < R_r)
    (hT₁_nn : 0 ≤ T₁) (hT₂_nn : 0 ≤ T₂) (hH₀_nn : 0 ≤ H₀) (hH₁_nn : 0 ≤ H₁) (hH₂_nn : 0 ≤ H₂)
    (hRr_eq : R_r = 2 * Real.sqrt 3 * R)
    (hc₀_eq : c₀ = (m ^ 2 / (Real.sqrt (m ^ 2 + 3 * R ^ 2)) ^ 3) ^ 2)
    (hsupp_R : tsupport h0.fn ⊆ Metric.closedBall (0 : Fin 3 → ℝ) R)
    (hM₁_fderiv : ∀ (j : Fin 3) (q : Fin 3 → ℝ), q ∈ Metric.closedBall (0 : Fin 3 → ℝ) R →
      ‖fderiv ℝ (fun y => massVelocity hm y j) q‖ ≤ M₁)
    (hM₂_bd : ∀ (j k l : Fin 3) (q : Fin 3 → ℝ), q ∈ Metric.closedBall (0 : Fin 3 → ℝ) R →
      |coordDeriv3R l (coordDeriv3R k (fun y => massVelocity hm y j)) q| ≤ M₂)
    (hT₁_bd : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ T₁)
    (hT₂_bd : ∀ s : ℝ, |deriv (deriv Real.smoothTransition) s| ≤ T₂)
    (hpH0 : ∀ p, ‖h0.fn p‖ ≤ H₀)
    (hH₁_bd : ∀ k p, ‖coordDeriv3 k h0.fn p‖ ≤ H₁)
    (hH₂_bd : ∀ k l p, ‖coordDeriv3 l (coordDeriv3 k h0.fn) p‖ ≤ H₂)
    {t : ℝ} {x p₀ : Fin 3 → ℝ} (ht1 : 1 ≤ |t|)
    (hp₀_norm : ‖p₀‖ ≤ R) (hp₀_vel : massVelocity hm p₀ = t⁻¹ • x) :
    ‖∫ p : Fin 3 → ℝ, kgPhase hm t x p * h0.fn p‖ ≤
      (64 * H₀ + 9 * stationaryExtConst M₁ M₂ c₀ R_r T₁ T₂ H₀ H₁ H₂ * (24 * Real.sqrt 3)) *
        |t| ^ (-(3 : ℝ) / 2) := by
  set C_ext : ℝ := stationaryExtConst M₁ M₂ c₀ R_r T₁ T₂ H₀ H₁ H₂
  set K₀ : ℝ := M₁ / c₀
  set K₁ : ℝ := M₁ / c₀ + 6 * M₁ ^ 3 / c₀ ^ 2
  set C_Q2 : ℝ := 6 * (M₁ ^ 2 + M₁ * R_r * M₂)
  set K₂ : ℝ := M₂ * c₀⁻¹ * R_r + 12 * M₁ ^ 3 * c₀⁻¹ ^ 2 + M₁ * C_Q2 * c₀⁻¹ ^ 2 + 72 * M₁ ^ 5 * c₀⁻¹ ^ 3
  set L₁ : ℝ := 4 * T₁ * H₀ + R_r * H₁
  set L₂ : ℝ := (16 * T₂ + 4 * T₁) * H₀ + 8 * T₁ * R_r * H₁ + R_r ^ 2 * H₂
  have hC_ext_eq : C_ext = K₁ ^ 2 * H₀ + K₀ * K₂ * H₀ + 3 * K₀ * K₁ * L₁ + K₀ ^ 2 * L₂ := rfl
  have hK₀_nn : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂_nn : 0 ≤ K₂ := by dsimp only [K₂, C_Q2]; positivity
  have hL₁_nn : 0 ≤ L₁ := by dsimp only [L₁]; positivity
  have hL₂_nn : 0 ≤ L₂ := by dsimp only [L₂]; positivity
  have hC_ext_nn : 0 ≤ C_ext := by
    rw [hC_ext_eq]; positivity
  have hT_sm : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
  have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
  set v₀ : Fin 3 → ℝ := t⁻¹ • x
  set ρ : ℝ := |t| ^ (-(1 : ℝ) / 2)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos ht_pos _
  have hρ_cube : ρ ^ 3 = |t| ^ (-(3 : ℝ) / 2) := by
    dsimp only [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
  let χ_in : (Fin 3 → ℝ) → ℝ := fun p => Real.smoothTransition (2 - euc3Sq (p - p₀) / ρ ^ 2)
  let χ_out : (Fin 3 → ℝ) → ℝ := fun p => 1 - χ_in p
  have hχ_in_sm : ContDiff ℝ (⊤ : ℕ∞) χ_in :=
    hT_sm.comp (contDiff_const.sub ((contDiff_euc3Sq.comp (contDiff_id.sub contDiff_const)).div_const _))
  have hχ_out_sm : ContDiff ℝ (⊤ : ℕ∞) χ_out := contDiff_const.sub hχ_in_sm
  let h_in : (Fin 3 → ℝ) → ℂ := fun p => ((χ_in p : ℝ) : ℂ) * h0.fn p
  let h_out : (Fin 3 → ℝ) → ℂ := fun p => ((χ_out p : ℝ) : ℂ) * h0.fn p
  have hh_in_sm : ContDiff ℝ (⊤ : ℕ∞) h_in := (Complex.ofRealCLM.contDiff.comp hχ_in_sm).mul h0.smooth
  have hh_out_sm : ContDiff ℝ (⊤ : ℕ∞) h_out := (Complex.ofRealCLM.contDiff.comp hχ_out_sm).mul h0.smooth
  have hh_in_comp : HasCompactSupport h_in := h0.compact.mul_left
  have hh_out_comp : HasCompactSupport h_out := h0.compact.mul_left
  have hint_in : Integrable (fun p : Fin 3 → ℝ => kgPhase hm t x p * h_in p) volume :=
    ((contDiff_kgPhase hm t x).continuous.mul hh_in_sm.continuous).integrable_of_hasCompactSupport hh_in_comp.mul_left
  have hint_out : Integrable (fun p : Fin 3 → ℝ => kgPhase hm t x p * h_out p) volume :=
    ((contDiff_kgPhase hm t x).continuous.mul hh_out_sm.continuous).integrable_of_hasCompactSupport hh_out_comp.mul_left
  have hsplit : (∫ p : Fin 3 → ℝ, kgPhase hm t x p * h0.fn p) =
      (∫ p : Fin 3 → ℝ, kgPhase hm t x p * h_in p) + (∫ p : Fin 3 → ℝ, kgPhase hm t x p * h_out p) := by
    rw [← integral_add hint_in hint_out]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [h_in, h_out, χ_out]; push_cast; ring
  have h_inner_bd : ‖∫ p : Fin 3 → ℝ, kgPhase hm t x p * h_in p‖ ≤ 64 * H₀ * |t| ^ (-(3 : ℝ) / 2) := by
    let B : Set (Fin 3 → ℝ) := Metric.closedBall p₀ (2 * ρ)
    have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
    have hB_vol : (volume B).toReal = 64 * |t| ^ (-(3 : ℝ) / 2) := by
      have hbox : B = Set.pi Set.univ fun i : Fin 3 => Set.Icc (p₀ i - 2 * ρ) (p₀ i + 2 * ρ) := by
        ext p; simp only [B, Metric.mem_closedBall, dist_eq_norm, Set.mem_univ_pi, Set.mem_Icc]
        rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * ρ)]
        exact forall_congr' fun i => by
          rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
          exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
      rw [hbox, MeasureTheory.volume_pi, Measure.pi_pi]
      simp_rw [Real.volume_Icc, show ∀ i : Fin 3, p₀ i + 2 * ρ - (p₀ i - 2 * ρ) = 4 * ρ by intro i; ring]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity)]
      calc (4 * ρ) ^ 3 = 64 * ρ ^ 3 := by ring
        _ = 64 * |t| ^ (-(3 : ℝ) / 2) := by rw [hρ_cube]
    have hpt : ∀ p : Fin 3 → ℝ, ‖kgPhase hm t x p * h_in p‖ ≤ B.indicator (fun _ => H₀) p := fun p => by
      by_cases hp : p ∈ B
      · rw [Set.indicator_of_mem hp, norm_mul, norm_kgPhase, one_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (hpH0 p)
      · rw [Set.indicator_of_notMem hp]
        have hgt : 2 * ρ < ‖p - p₀‖ := by rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hp; exact hp
        have hsq : 2 * ρ ^ 2 ≤ euc3Sq (p - p₀) := by
          have h1 : (2 * ρ) ^ 2 ≤ ‖p - p₀‖ ^ 2 := pow_le_pow_left₀ (by positivity) hgt.le 2
          nlinarith [norm_sq_le_euc3Sq (p - p₀), sq_pos_of_pos hρ_pos]
        have hχ0 : χ_in p = 0 := Real.smoothTransition.zero_of_nonpos (by
          rw [sub_nonpos, le_div_iff₀ (sq_pos_of_pos hρ_pos)]; exact hsq)
        simp [h_in, hχ0]
    have hint_B : Integrable (B.indicator (fun _ => H₀)) volume :=
      (integrableOn_const (hs := (isCompact_closedBall p₀ (2 * ρ)).measure_lt_top.ne)).integrable_indicator hB_meas
    calc ‖∫ p : Fin 3 → ℝ, kgPhase hm t x p * h_in p‖
        ≤ ∫ p : Fin 3 → ℝ, ‖kgPhase hm t x p * h_in p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p : Fin 3 → ℝ, B.indicator (fun _ => H₀) p :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint_B (ae_of_all _ hpt)
      _ = (volume B).toReal * H₀ := by rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, Measure.real]
      _ = 64 * H₀ * |t| ^ (-(3 : ℝ) / 2) := by rw [hB_vol]; ring
  let Δ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j p => v₀ j - massVelocity hm p j
  let Q : (Fin 3 → ℝ) → ℝ := fun p => euc3Sq (v₀ - massVelocity hm p)
  let ψ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j p => Δ j p * (Q p)⁻¹
  let w : Fin 3 → (Fin 3 → ℝ) → ℂ := fun j p => ((t⁻¹ * ψ j p : ℝ) : ℂ)
  have hΔ_sm (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (Δ j) :=
    contDiff_const.sub ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp (contDiff_massVelocity hm))
  have hQ_sm : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_euc3Sq.comp (contDiff_const.sub (contDiff_massVelocity hm))
  have htsupp_out : tsupport h_out ⊆ tsupport h0.fn ∩ {p | ρ ^ 2 ≤ euc3Sq (p - p₀)} := fun p hp => by
    refine ⟨tsupport_mul_subset_right hp, ?_⟩
    by_contra hlt
    have hlt' : euc3Sq (p - p₀) < ρ ^ 2 := lt_of_not_ge hlt
    have hopen : IsOpen {q : Fin 3 → ℝ | euc3Sq (q - p₀) < ρ ^ 2} :=
      isOpen_lt (contDiff_euc3Sq.comp (contDiff_id.sub contDiff_const)).continuous continuous_const
    have hev : h_out =ᶠ[𝓝 p] 0 := Filter.eventually_of_mem (hopen.mem_nhds hlt') fun q hq => by
      have h1 : 1 ≤ 2 - euc3Sq (q - p₀) / ρ ^ 2 := by
        have : euc3Sq (q - p₀) / ρ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hρ_pos)).mpr hq.le
        linarith
      simp [h_out, χ_out, χ_in, Real.smoothTransition.one_of_one_le h1]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hp
  have hQ_lb (p : Fin 3 → ℝ) (hp : ‖p‖ ≤ R) : c₀ * euc3Sq (p - p₀) ≤ Q p := by
    have h := massVelocity_coercive hm hR_nn hp hp₀_norm
    rw [hp₀_vel, ← hc₀_eq] at h
    have hsym : euc3Sq (massVelocity hm p - v₀) = Q p := by unfold Q euc3Sq; simp [Pi.sub_apply]; ring
    rwa [hsym] at h
  have hQ_pos_on (p : Fin 3 → ℝ) (hp : p ∈ tsupport h_out) : 0 < Q p := by
    have hp_mem := htsupp_out hp
    have hpR : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hsupp_R hp_mem.1
    exact lt_of_lt_of_le (mul_pos hc₀_pos (lt_of_lt_of_le (sq_pos_of_pos hρ_pos) hp_mem.2)) (hQ_lb p hpR)
  have hψ_at (j : Fin 3) (p : Fin 3 → ℝ) (hp : p ∈ tsupport h_out) : ContDiffAt ℝ (⊤ : ℕ∞) (ψ j) p :=
    (hΔ_sm j).contDiffAt.mul (hQ_sm.contDiffAt.inv (hQ_pos_on p hp).ne')
  have hw_at (j : Fin 3) (p : Fin 3 → ℝ) (hp : p ∈ tsupport h_out) : ContDiffAt ℝ (⊤ : ℕ∞) (w j) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_const.mul (hψ_at j p hp))
  have hwh_sm (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p => w j p * h_out p) := by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases hp : p ∈ tsupport h_out
    · exact (hw_at j p hp).mul hh_out_sm.contDiffAt
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp hp).mono fun q hq => by change w j q * h_out q = 0; rw [hq, Pi.zero_apply, mul_zero])
  have hwh_comp (j : Fin 3) : HasCompactSupport (fun p => w j p * h_out p) := hh_out_comp.mul_left
  let g1 : Fin 3 → (Fin 3 → ℝ) → ℂ := fun j => coordDeriv3 j (fun q => w j q * h_out q)
  have hg1_sub (j : Fin 3) : tsupport (g1 j) ⊆ tsupport h_out :=
    (tsupport_coordDeriv3_subset j).trans tsupport_mul_subset_right
  have hwg1_sm (j₁ j₂ : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p => w j₂ p * g1 j₁ p) := by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases hp : p ∈ tsupport (g1 j₁)
    · exact (hw_at j₂ p (hg1_sub j₁ hp)).mul (contDiff_coordDeriv3 (hwh_sm j₁) j₁).contDiffAt
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp hp).mono fun q hq => by change w j₂ q * g1 j₁ q = 0; rw [hq, Pi.zero_apply, mul_zero])
  have hwg1_comp (j₁ j₂ : Fin 3) : HasCompactSupport (fun p => w j₂ p * g1 j₁ p) :=
    (hasCompactSupport_coordDeriv3 (hwh_comp j₁) j₁).mul_left
  have hdot1 (p : Fin 3 → ℝ) (hp : p ∈ tsupport h_out) :
      ∑ j : Fin 3, w j p * ((x j - t * massVelocity hm p j : ℝ) : ℂ) = 1 := by
    have hQ_ne : Q p ≠ 0 := (hQ_pos_on p hp).ne'
    have hreal : ∑ j : Fin 3, (t⁻¹ * ψ j p) * (x j - t * massVelocity hm p j) = 1 := by
      have hterm (j : Fin 3) : (t⁻¹ * ψ j p) * (x j - t * massVelocity hm p j) = (Δ j p) ^ 2 * (Q p)⁻¹ := by
        have hx_eq : x j = t * v₀ j := by simp [v₀, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ ht_ne]
        rw [hx_eq]; dsimp only [ψ, Δ]; field_simp [ht_ne]
      simp_rw [hterm, ← Finset.sum_mul]
      have hsumQ : ∑ j : Fin 3, Δ j p ^ 2 = Q p := by rw [Fin.sum_univ_three]; unfold Q euc3Sq Δ; simp [Pi.sub_apply]
      rw [hsumQ]; exact mul_inv_cancel₀ hQ_ne
    simpa [w, Complex.ofReal_sum, Complex.ofReal_mul] using congr_arg Complex.ofReal hreal
  have h_ibp2 : ∫ p : Fin 3 → ℝ, kgPhase hm t x p * h_out p =
      -(∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
        ∫ p : Fin 3 → ℝ, kgPhase hm t x p * coordDeriv3 j₂ (fun q => w j₂ q * g1 j₁ q) p) := by
    rw [kgWavePacket_ibp_vecField hm t x w hwh_sm hwh_comp hdot1]
    have hstep (j₁ : Fin 3) : ∫ p : Fin 3 → ℝ, kgPhase hm t x p * g1 j₁ p =
        I * ∑ j₂ : Fin 3, ∫ p : Fin 3 → ℝ, kgPhase hm t x p * coordDeriv3 j₂ (fun q => w j₂ q * g1 j₁ q) p :=
      kgWavePacket_ibp_vecField hm t x w (hwg1_sm j₁) (hwg1_comp j₁) (fun p hp => hdot1 p (hg1_sub j₁ hp))
    change I * ∑ j₁ : Fin 3, ∫ p : Fin 3 → ℝ, kgPhase hm t x p * g1 j₁ p = _
    simp_rw [hstep]
    rw [← Finset.mul_sum, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hterm_pt (j₁ j₂ : Fin 3) (p : Fin 3 → ℝ) :
      ‖kgPhase hm t x p * coordDeriv3 j₂ (fun q => w j₂ q * g1 j₁ q) p‖ ≤
        C_ext * |t|⁻¹ ^ 2 * ({y : Fin 3 → ℝ | ρ / Real.sqrt 3 ≤ ‖y‖}).indicator (fun y => (‖y‖ ^ 4)⁻¹) (p - p₀) := by
    by_cases hp : p ∈ tsupport h_out
    · have hp_mem := htsupp_out hp
      have hp_R : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hsupp_R hp_mem.1
      have hp_ball : p ∈ Metric.closedBall (0 : Fin 3 → ℝ) R := by rwa [Metric.mem_closedBall, dist_zero_right]
      have hp₀_ball : p₀ ∈ Metric.closedBall (0 : Fin 3 → ℝ) R := by rwa [Metric.mem_closedBall, dist_zero_right]
      set r : ℝ := Real.sqrt (euc3Sq (p - p₀))
      have hr_ge_ρ : ρ ≤ r := Real.le_sqrt_of_sq_le hp_mem.2
      have hr_pos : 0 < r := lt_of_lt_of_le hρ_pos hr_ge_ρ
      have hr_sq : r ^ 2 = euc3Sq (p - p₀) := Real.sq_sqrt (euc3Sq_nonneg _)
      have hr_le_Rr : r ≤ R_r := by
        have h1 : ‖p - p₀‖ ≤ 2 * R := (norm_sub_le p p₀).trans (by linarith only [hp_R, hp₀_norm])
        have h2 : euc3Sq (p - p₀) ≤ 3 * (2 * R) ^ 2 :=
          (euc3Sq_le_three_norm_sq _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by norm_num))
        refine Real.sqrt_le_iff.mpr ⟨hRr_pos.le, ?_⟩
        have h3 : R_r ^ 2 = 3 * (2 * R) ^ 2 := by rw [hRr_eq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
        linarith only [h2, h3]
      have hQ_pos : 0 < Q p := hQ_pos_on p hp
      obtain ⟨hψ_bd, hd1_ψ, hd2_ψ⟩ := psi_deriv_bounds hm hR_nn hM₁_pos hM₂_nn hc₀_pos hRr_pos
        hM₁_fderiv hM₂_bd hp₀_ball hp_ball hp₀_vel hr_pos hr_le_Rr (hQ_lb p hp_R)
      obtain ⟨hhout0, hhout1, hhout2⟩ := cutoff_hout_deriv_bounds hT₁_nn hT₂_nn hH₁_nn hH₂_nn hρ_pos
        hT₁_bd hT₂_bd h0.smooth hpH0 hH₁_bd hH₂_bd hr_pos hr_le_Rr
      have hopenQ : IsOpen {q : Fin 3 → ℝ | 0 < Q q} := isOpen_lt continuous_const hQ_sm.continuous
      have hg1_ev : g1 j₁ =ᶠ[𝓝 p] fun q =>
          ((t⁻¹ * coordDeriv3R j₁ (ψ j₁) q : ℝ) : ℂ) * h_out q + ((t⁻¹ * ψ j₁ q : ℝ) : ℂ) * coordDeriv3 j₁ h_out q := by
        filter_upwards [hopenQ.mem_nhds hQ_pos] with q hq
        have hψq : DifferentiableAt ℝ (ψ j₁) q :=
          ((hΔ_sm j₁).differentiable (by simp) q).fun_mul ((hQ_sm.differentiable (by simp) q).fun_inv hq.ne')
        have htψq : DifferentiableAt ℝ (fun y => t⁻¹ * ψ j₁ y) q :=
          (differentiableAt_const (c := t⁻¹)).fun_mul hψq
        have hwq : DifferentiableAt ℝ (w j₁) q := Complex.ofRealCLM.differentiableAt.comp q htψq
        dsimp only [g1]
        rw [coordDeriv3_mul j₁ hwq (hh_out_sm.differentiable (by simp) q),
          coordDeriv3_ofReal j₁ htψq, coordDeriv3R_mul j₁ (differentiableAt_const (c := t⁻¹)) hψq]
        have hc0 : coordDeriv3R j₁ (fun _ => t⁻¹) q = 0 := by change fderiv ℝ (fun _ => t⁻¹) q _ = 0; simp
        rw [hc0, zero_mul, zero_add]
      have hd_w2 : DifferentiableAt ℝ (w j₂) p := (hw_at j₂ p hp).differentiableAt (by simp)
      have hd_g1 : DifferentiableAt ℝ (g1 j₁) p := (contDiff_coordDeriv3 (hwh_sm j₁) j₁).differentiable (by simp) p
      have hd_ψ1 : DifferentiableAt ℝ (ψ j₁) p := (hψ_at j₁ p hp).differentiableAt (by simp)
      have hd_ψ2 : DifferentiableAt ℝ (ψ j₂) p := (hψ_at j₂ p hp).differentiableAt (by simp)
      have hd_d1ψ1 : DifferentiableAt ℝ (coordDeriv3R j₁ (ψ j₁)) p :=
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin 3 => ℝ) j₁ (1 : ℝ))).contDiff.contDiffAt.comp p
          ((hψ_at j₁ p hp).fderiv_right (m := (⊤ : ℕ∞)) (by simp))).differentiableAt (by simp)
      have htψ1 : DifferentiableAt ℝ (fun y => t⁻¹ * ψ j₁ y) p := (differentiableAt_const (c := t⁻¹)).fun_mul hd_ψ1
      have htψ2 : DifferentiableAt ℝ (fun y => t⁻¹ * ψ j₂ y) p := (differentiableAt_const (c := t⁻¹)).fun_mul hd_ψ2
      have htd1ψ1 : DifferentiableAt ℝ (fun y => t⁻¹ * coordDeriv3R j₁ (ψ j₁) y) p :=
        (differentiableAt_const (c := t⁻¹)).fun_mul hd_d1ψ1
      have hC_td1ψ1 : DifferentiableAt ℝ (fun y => ((t⁻¹ * coordDeriv3R j₁ (ψ j₁) y : ℝ) : ℂ)) p :=
        Complex.ofRealCLM.differentiableAt.comp p htd1ψ1
      have hC_tψ1 : DifferentiableAt ℝ (fun y => ((t⁻¹ * ψ j₁ y : ℝ) : ℂ)) p :=
        Complex.ofRealCLM.differentiableAt.comp p htψ1
      have hexpand : coordDeriv3 j₂ (fun q => w j₂ q * g1 j₁ q) p =
          ((t⁻¹ ^ 2 : ℝ) : ℂ) * (
            ((coordDeriv3R j₂ (ψ j₂) p * coordDeriv3R j₁ (ψ j₁) p : ℝ) : ℂ) * h_out p
            + ((coordDeriv3R j₂ (ψ j₂) p * ψ j₁ p : ℝ) : ℂ) * coordDeriv3 j₁ h_out p
            + ((ψ j₂ p * coordDeriv3R j₂ (coordDeriv3R j₁ (ψ j₁)) p : ℝ) : ℂ) * h_out p
            + ((ψ j₂ p * coordDeriv3R j₁ (ψ j₁) p : ℝ) : ℂ) * coordDeriv3 j₂ h_out p
            + ((ψ j₂ p * coordDeriv3R j₂ (ψ j₁) p : ℝ) : ℂ) * coordDeriv3 j₁ h_out p
            + ((ψ j₂ p * ψ j₁ p : ℝ) : ℂ) * coordDeriv3 j₂ (coordDeriv3 j₁ h_out) p) := by
        rw [coordDeriv3_mul j₂ hd_w2 hd_g1, coordDeriv3_ofReal j₂ htψ2,
          coordDeriv3R_mul j₂ (differentiableAt_const (c := t⁻¹)) hd_ψ2]
        have hc0 : coordDeriv3R j₂ (fun _ => t⁻¹) p = 0 := by change fderiv ℝ (fun _ => t⁻¹) p _ = 0; simp
        rw [hc0, zero_mul, zero_add]
        have hg1_p := hg1_ev.eq_of_nhds
        have hdg1_p : coordDeriv3 j₂ (g1 j₁) p =
            coordDeriv3 j₂ (fun q => ((t⁻¹ * coordDeriv3R j₁ (ψ j₁) q : ℝ) : ℂ) * h_out q) p +
            coordDeriv3 j₂ (fun q => ((t⁻¹ * ψ j₁ q : ℝ) : ℂ) * coordDeriv3 j₁ h_out q) p := by
          have heq_f : coordDeriv3 j₂ (g1 j₁) p = coordDeriv3 j₂ (fun q =>
              ((t⁻¹ * coordDeriv3R j₁ (ψ j₁) q : ℝ) : ℂ) * h_out q + ((t⁻¹ * ψ j₁ q : ℝ) : ℂ) * coordDeriv3 j₁ h_out q) p := by
            change fderiv ℝ _ p _ = fderiv ℝ _ p _; rw [hg1_ev.fderiv_eq]
          rw [heq_f]
          have hA := hC_td1ψ1.fun_mul (hh_out_sm.differentiable (by simp) p)
          have hB := hC_tψ1.fun_mul ((contDiff_coordDeriv3 hh_out_sm j₁).differentiable (by simp) p)
          change fderiv ℝ _ p _ = _; rw [(hA.hasFDerivAt.fun_add hB.hasFDerivAt).fderiv]; simp [coordDeriv3]
        rw [hg1_p, hdg1_p,
          coordDeriv3_mul j₂ hC_td1ψ1 (hh_out_sm.differentiable (by simp) p),
          coordDeriv3_mul j₂ hC_tψ1 ((contDiff_coordDeriv3 hh_out_sm j₁).differentiable (by simp) p),
          coordDeriv3_ofReal j₂ htd1ψ1, coordDeriv3R_mul j₂ (differentiableAt_const (c := t⁻¹)) hd_d1ψ1,
          coordDeriv3_ofReal j₂ htψ1, coordDeriv3R_mul j₂ (differentiableAt_const (c := t⁻¹)) hd_ψ1,
          hc0]
        simp only [w, zero_mul, zero_add]; push_cast; ring
      have h6_bd : ‖coordDeriv3 j₂ (fun q => w j₂ q * g1 j₁ q) p‖ ≤ C_ext * |t|⁻¹ ^ 2 * r⁻¹ ^ 4 := by
        rw [hexpand, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_inv,
          show C_ext * |t|⁻¹ ^ 2 * r⁻¹ ^ 4 = |t|⁻¹ ^ 2 * (C_ext * r⁻¹ ^ 4) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr (abs_nonneg t)) 2)
        have hr_inv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
        have hr2_nn : 0 ≤ r⁻¹ ^ 2 := pow_nonneg hr_inv_nn 2
        have hb1 : ‖((coordDeriv3R j₂ (ψ j₂) p * coordDeriv3R j₁ (ψ j₁) p : ℝ) : ℂ) * h_out p‖ ≤ K₁ ^ 2 * H₀ * r⁻¹ ^ 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          refine (mul_le_mul (mul_le_mul (hd1_ψ j₂ j₂) (hd1_ψ j₁ j₁) (abs_nonneg _)
            (mul_nonneg hK₁_nn hr2_nn)) hhout0 (norm_nonneg _) (mul_nonneg (mul_nonneg hK₁_nn hr2_nn) (mul_nonneg hK₁_nn hr2_nn))).trans_eq (by ring)
        have hb2 : ‖((coordDeriv3R j₂ (ψ j₂) p * ψ j₁ p : ℝ) : ℂ) * coordDeriv3 j₁ h_out p‖ ≤ K₀ * K₁ * L₁ * r⁻¹ ^ 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          refine (mul_le_mul (mul_le_mul (hd1_ψ j₂ j₂) (hψ_bd j₁) (abs_nonneg _)
            (mul_nonneg hK₁_nn hr2_nn)) (hhout1 j₁) (norm_nonneg _) (mul_nonneg (mul_nonneg hK₁_nn hr2_nn) (mul_nonneg hK₀_nn hr_inv_nn))).trans_eq (by ring)
        have hb3 : ‖((ψ j₂ p * coordDeriv3R j₂ (coordDeriv3R j₁ (ψ j₁)) p : ℝ) : ℂ) * h_out p‖ ≤ K₀ * K₂ * H₀ * r⁻¹ ^ 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          refine (mul_le_mul (mul_le_mul (hψ_bd j₂) (hd2_ψ j₁ j₁ j₂) (abs_nonneg _)
            (mul_nonneg hK₀_nn hr_inv_nn)) hhout0 (norm_nonneg _) (mul_nonneg (mul_nonneg hK₀_nn hr_inv_nn) (mul_nonneg hK₂_nn (pow_nonneg hr_inv_nn 3)))).trans_eq (by ring)
        have hb4 : ‖((ψ j₂ p * coordDeriv3R j₁ (ψ j₁) p : ℝ) : ℂ) * coordDeriv3 j₂ h_out p‖ ≤ K₀ * K₁ * L₁ * r⁻¹ ^ 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          refine (mul_le_mul (mul_le_mul (hψ_bd j₂) (hd1_ψ j₁ j₁) (abs_nonneg _)
            (mul_nonneg hK₀_nn hr_inv_nn)) (hhout1 j₂) (norm_nonneg _) (mul_nonneg (mul_nonneg hK₀_nn hr_inv_nn) (mul_nonneg hK₁_nn hr2_nn))).trans_eq (by ring)
        have hb5 : ‖((ψ j₂ p * coordDeriv3R j₂ (ψ j₁) p : ℝ) : ℂ) * coordDeriv3 j₁ h_out p‖ ≤ K₀ * K₁ * L₁ * r⁻¹ ^ 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          refine (mul_le_mul (mul_le_mul (hψ_bd j₂) (hd1_ψ j₁ j₂) (abs_nonneg _)
            (mul_nonneg hK₀_nn hr_inv_nn)) (hhout1 j₁) (norm_nonneg _) (mul_nonneg (mul_nonneg hK₀_nn hr_inv_nn) (mul_nonneg hK₁_nn hr2_nn))).trans_eq (by ring)
        have hb6 : ‖((ψ j₂ p * ψ j₁ p : ℝ) : ℂ) * coordDeriv3 j₂ (coordDeriv3 j₁ h_out) p‖ ≤ K₀ ^ 2 * L₂ * r⁻¹ ^ 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          refine (mul_le_mul (mul_le_mul (hψ_bd j₂) (hψ_bd j₁) (abs_nonneg _)
            (mul_nonneg hK₀_nn hr_inv_nn)) (hhout2 j₁ j₂) (norm_nonneg _) (mul_nonneg (mul_nonneg hK₀_nn hr_inv_nn) (mul_nonneg hK₀_nn hr_inv_nn))).trans_eq (by ring)
        exact (norm_add6_le hb1 hb2 hb3 hb4 hb5 hb6).trans_eq (by rw [hC_ext_eq]; ring)
      have hmem_ext : (p - p₀) ∈ ({y : Fin 3 → ℝ | ρ / Real.sqrt 3 ≤ ‖y‖} : Set (Fin 3 → ℝ)) := by
        change ρ / Real.sqrt 3 ≤ ‖p - p₀‖
        have h1 : ρ ^ 2 ≤ 3 * ‖p - p₀‖ ^ 2 := hp_mem.2.trans (euc3Sq_le_three_norm_sq _)
        have h2 : (ρ / Real.sqrt 3) ^ 2 ≤ ‖p - p₀‖ ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), div_le_iff₀ (by norm_num)]; linarith only [h1]
        nlinarith only [h2, norm_nonneg (p - p₀), div_nonneg hρ_pos.le (Real.sqrt_nonneg 3)]
      have hr4_le : r⁻¹ ^ 4 ≤ (‖p - p₀‖ ^ 4)⁻¹ := by
        rw [inv_pow]
        have hnorm_pos : 0 < ‖p - p₀‖ := lt_of_lt_of_le (div_pos hρ_pos (Real.sqrt_pos.mpr (by norm_num))) hmem_ext
        have hle : ‖p - p₀‖ ^ 4 ≤ r ^ 4 := by
          have h1 : ‖p - p₀‖ ^ 2 ≤ r ^ 2 := by rw [hr_sq]; exact norm_sq_le_euc3Sq _
          have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
          rwa [← pow_mul, ← pow_mul] at h2
        exact inv_anti₀ (pow_pos hnorm_pos 4) hle
      rw [norm_mul, norm_kgPhase, one_mul, Set.indicator_of_mem hmem_ext]
      exact h6_bd.trans (mul_le_mul_of_nonneg_left hr4_le (mul_nonneg hC_ext_nn (pow_nonneg (inv_nonneg.mpr (abs_nonneg t)) 2)))
    · have hnot : p ∉ tsupport (coordDeriv3 j₂ (fun q => w j₂ q * g1 j₁ q)) := fun h =>
        hp (hg1_sub j₁ (tsupport_mul_subset_right (tsupport_coordDeriv3_subset j₂ h)))
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hC_ext_nn (pow_nonneg (inv_nonneg.mpr (abs_nonneg t)) 2))
        (Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 4)) _)
  have h_outer_bd : ‖∫ p : Fin 3 → ℝ, kgPhase hm t x p * h_out p‖ ≤
      9 * C_ext * (24 * Real.sqrt 3) * |t| ^ (-(3 : ℝ) / 2) := by
    rw [h_ibp2, norm_neg]
    obtain ⟨hext_int, hext_val⟩ := integral_exterior_inv_norm_pow_four (ρ := ρ / Real.sqrt 3) (by positivity)
    have hshift_int : Integrable (fun p : Fin 3 → ℝ => C_ext * |t|⁻¹ ^ 2 *
        ({y : Fin 3 → ℝ | ρ / Real.sqrt 3 ≤ ‖y‖}).indicator (fun y => (‖y‖ ^ 4)⁻¹) (p - p₀)) volume :=
      (hext_int.comp_sub_right p₀).const_mul _
    have hpair (j₁ j₂ : Fin 3) :
        ‖∫ p : Fin 3 → ℝ, kgPhase hm t x p * coordDeriv3 j₂ (fun q => w j₂ q * g1 j₁ q) p‖ ≤
          C_ext * (24 * Real.sqrt 3) * |t| ^ (-(3 : ℝ) / 2) := by
      calc ‖∫ p : Fin 3 → ℝ, kgPhase hm t x p * coordDeriv3 j₂ (fun q => w j₂ q * g1 j₁ q) p‖
          ≤ ∫ p : Fin 3 → ℝ, ‖kgPhase hm t x p * coordDeriv3 j₂ (fun q => w j₂ q * g1 j₁ q) p‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ p : Fin 3 → ℝ, C_ext * |t|⁻¹ ^ 2 *
              ({y : Fin 3 → ℝ | ρ / Real.sqrt 3 ≤ ‖y‖}).indicator (fun y => (‖y‖ ^ 4)⁻¹) (p - p₀) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hshift_int (ae_of_all _ (hterm_pt j₁ j₂))
        _ = C_ext * |t|⁻¹ ^ 2 * ∫ y : Fin 3 → ℝ,
              ({y : Fin 3 → ℝ | ρ / Real.sqrt 3 ≤ ‖y‖}).indicator (fun y => (‖y‖ ^ 4)⁻¹) y := by
            rw [integral_const_mul, integral_sub_right_eq_self]
        _ ≤ C_ext * |t|⁻¹ ^ 2 * (24 * (ρ / Real.sqrt 3)⁻¹) :=
            mul_le_mul_of_nonneg_left hext_val (mul_nonneg hC_ext_nn (by positivity))
        _ = C_ext * (24 * Real.sqrt 3) * |t| ^ (-(3 : ℝ) / 2) := by
            have hinv_ρ : ρ⁻¹ = |t| ^ ((1 : ℝ) / 2) := by
              dsimp only [ρ]; rw [← Real.rpow_neg ht_pos.le]; norm_num
            have hpow_comb : |t|⁻¹ ^ 2 * |t| ^ ((1 : ℝ) / 2) = |t| ^ (-(3 : ℝ) / 2) := by
              rw [show |t|⁻¹ ^ 2 = |t| ^ ((-2 : ℝ)) by
                rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast, inv_pow]]
              rw [← Real.rpow_add ht_pos]; norm_num
            rw [inv_div, div_eq_mul_inv, hinv_ρ]
            calc C_ext * |t|⁻¹ ^ 2 * (24 * (Real.sqrt 3 * |t| ^ ((1 : ℝ) / 2)))
                = C_ext * (24 * Real.sqrt 3) * (|t|⁻¹ ^ 2 * |t| ^ ((1 : ℝ) / 2)) := by ring
              _ = C_ext * (24 * Real.sqrt 3) * |t| ^ (-(3 : ℝ) / 2) := by rw [hpow_comb]
    calc ‖∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∫ p, kgPhase hm t x p * coordDeriv3 j₂ (fun q => w j₂ q * g1 j₁ q) p‖
        ≤ ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ‖∫ p, kgPhase hm t x p * coordDeriv3 j₂ (fun q => w j₂ q * g1 j₁ q) p‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _j₁ : Fin 3, ∑ _j₂ : Fin 3, C_ext * (24 * Real.sqrt 3) * |t| ^ (-(3 : ℝ) / 2) :=
          Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => hpair j₁ j₂
      _ = 9 * C_ext * (24 * Real.sqrt 3) * |t| ^ (-(3 : ℝ) / 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
  calc ‖∫ p : Fin 3 → ℝ, kgPhase hm t x p * h0.fn p‖
      ≤ ‖∫ p, kgPhase hm t x p * h_in p‖ + ‖∫ p, kgPhase hm t x p * h_out p‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ (64 * H₀ + 9 * C_ext * (24 * Real.sqrt 3)) * |t| ^ (-(3 : ℝ) / 2) :=
      (add_le_add h_inner_bd h_outer_bd).trans_eq (by ring)

/-- **Ruelle Dispersive Bound for Massive 4D Klein–Gordon Wave Packets:**
For every `m > 0` and `g : MomProfile3D`, there exists `C ≥ 0` such that
`‖kgWavePacket hm g (mkMomentum t x)‖ ≤ C * (1 + |t|)^{-3/2}` for all `t ∈ ℝ`, `x ∈ ℝ³`. -/
theorem kgWavePacket_dispersive_bound {m : ℝ} (hm : 0 < m) (g : MomProfile3D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x : Fin 3 → ℝ),
      ‖kgWavePacket hm g (mkMomentum t x)‖ ≤ C * (1 + |t|) ^ (-(3 : ℝ) / 2) := by
  let h0 := g.divTwoOmega hm
  have hK_sub : tsupport h0.fn ⊆ tsupport g.fn := tsupport_mul_subset_right
  have hL1_int : Integrable (fun p : Fin 3 → ℝ => ‖h0.fn p‖) volume :=
    h0.smooth.continuous.norm.integrable_of_hasCompactSupport h0.compact.norm
  let C₀ : ℝ := ∫ p : Fin 3 → ℝ, ‖h0.fn p‖
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ => norm_nonneg _
  have hC₀_bd (t : ℝ) (x : Fin 3 → ℝ) : ‖kgWavePacket hm g (mkMomentum t x)‖ ≤ C₀ := by
    rw [kgWavePacket_eq_lebesgue]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hL1_int
      (ae_of_all _ fun p => by change ‖kgPhase hm t x p * h0.fn p‖ ≤ ‖h0.fn p‖; rw [norm_mul, norm_kgPhase, one_mul]))
  obtain ⟨Rg', hRg'⟩ := g.compact.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
  let Rg : ℝ := max Rg' 0
  have hRg_nn : 0 ≤ Rg := le_max_right _ _
  have hRg : tsupport g.fn ⊆ Metric.closedBall (0 : Fin 3 → ℝ) Rg :=
    hRg'.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let v_max_sq : ℝ := 3 * Rg ^ 2 / (m ^ 2 + 3 * Rg ^ 2)
  have hv_max_lt1 : v_max_sq < 1 := by
    dsimp only [v_max_sq]; rw [div_lt_one (by positivity)]; linarith [sq_pos_of_pos hm]
  let v_hi_sq : ℝ := (1 + v_max_sq) / 2
  have hv_hi_lt1 : v_hi_sq < 1 := by dsimp only [v_hi_sq]; linarith
  have hv_max_lt_hi : v_max_sq < v_hi_sq := by dsimp only [v_hi_sq]; linarith
  let U : Set (Fin 3 → ℝ) := {v : Fin 3 → ℝ | euc3Sq v < v_hi_sq}
  have hU_open : IsOpen U := isOpen_lt contDiff_euc3Sq.continuous continuous_const
  have hU_sub : g.velocitySupport hm ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    change euc3Sq (massVelocity hm p) < v_hi_sq
    have hp_le : ‖p‖ ≤ Rg := by simpa [Metric.mem_closedBall, dist_zero_right] using hRg hp
    have heuc_le : euc3Sq p ≤ 3 * Rg ^ 2 :=
      (euc3Sq_le_three_norm_sq p).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg p) hp_le 2) (by norm_num))
    have hvel_sq : euc3Sq (massVelocity hm p) = euc3Sq p / (m ^ 2 + euc3Sq p) := by
      have hω := omegaMass_sq_eq m p
      have hpos : 0 < omegaMass m p := massShellEnergy_pos hm p
      have h1 : euc3Sq (massVelocity hm p) = euc3Sq p / omegaMass m p ^ 2 := by
        unfold euc3Sq massVelocity; simp [Pi.smul_apply, smul_eq_mul]; field_simp [hpos.ne']
      rw [h1, hω]
    rw [hvel_sq]
    have hle : euc3Sq p / (m ^ 2 + euc3Sq p) ≤ v_max_sq := by
      dsimp only [v_max_sq]
      rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) (euc3Sq_nonneg p)) (by positivity)]
      nlinarith [sq_pos_of_pos hm]
    exact lt_of_le_of_lt hle hv_max_lt_hi
  obtain ⟨C_out, hC_out_nn, hC_out⟩ := kgWavePacket_rapid_decay_outside_nhd hm g hU_open hU_sub 2
  set R_hi : ℝ := Real.sqrt (m ^ 2 / (1 - v_hi_sq)); set R : ℝ := max Rg R_hi + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_left Rg R_hi, hRg_nn]
  have hR_nn : 0 ≤ R := hR_pos.le
  set W : ℝ := Real.sqrt (m ^ 2 + 3 * R ^ 2); have hW_pos : 0 < W := Real.sqrt_pos.mpr (by positivity)
  set c₀ : ℝ := (m ^ 2 / W ^ 3) ^ 2; have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  set R_r : ℝ := 2 * Real.sqrt 3 * R; have hRr_pos : 0 < R_r := by dsimp only [R_r]; positivity
  have hv_fderiv_bd (j : Fin 3) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Metric.closedBall (0 : Fin 3 → ℝ) R,
      ‖fderiv ℝ (fun q => massVelocity hm q j) p‖ ≤ M := by
    have hc : Continuous fun q => ‖fderiv ℝ (fun y => massVelocity hm y j) q‖ :=
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp
        (contDiff_massVelocity hm)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous).norm
    obtain ⟨p₁, _, hp₁⟩ := (isCompact_closedBall (0 : Fin 3 → ℝ) R).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hR_nn⟩ hc.continuousOn
    exact ⟨‖fderiv ℝ (fun y => massVelocity hm y j) p₁‖, norm_nonneg _, fun p hp => hp₁ hp⟩
  choose Mv1 hMv1_nn hMv1 using hv_fderiv_bd
  let M₁ : ℝ := max 1 (∑ j : Fin 3, Mv1 j)
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM₁_fderiv (j : Fin 3) (p : Fin 3 → ℝ) (hp : p ∈ Metric.closedBall (0 : Fin 3 → ℝ) R) :
      ‖fderiv ℝ (fun q => massVelocity hm q j) p‖ ≤ M₁ :=
    (hMv1 j p hp).trans ((Finset.single_le_sum (fun j' _ => hMv1_nn j') (Finset.mem_univ j)).trans (le_max_right _ _))
  have hv_d2_bd (j k l : Fin 3) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Metric.closedBall (0 : Fin 3 → ℝ) R,
      |coordDeriv3R l (coordDeriv3R k (fun q => massVelocity hm q j)) p| ≤ M := by
    have hv_sm : ContDiff ℝ (⊤ : ℕ∞) (fun q => massVelocity hm q j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp (contDiff_massVelocity hm)
    have hd1 : ContDiff ℝ (⊤ : ℕ∞) (coordDeriv3R k (fun q => massVelocity hm q j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin 3 => ℝ) k (1 : ℝ))).contDiff.comp
        (hv_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have hd2 : ContDiff ℝ (⊤ : ℕ∞) (coordDeriv3R l (coordDeriv3R k (fun q => massVelocity hm q j))) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin 3 => ℝ) l (1 : ℝ))).contDiff.comp
        (hd1.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    obtain ⟨p₁, _, hp₁⟩ := (isCompact_closedBall (0 : Fin 3 → ℝ) R).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hR_nn⟩ hd2.continuous.abs.continuousOn
    exact ⟨|coordDeriv3R l (coordDeriv3R k (fun q => massVelocity hm q j)) p₁|, abs_nonneg _, fun p hp => hp₁ hp⟩
  choose Mv2 hMv2_nn hMv2 using hv_d2_bd
  let M₂ : ℝ := ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, Mv2 j k l
  have hM₂_nn : 0 ≤ M₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hMv2_nn _ _ _
  have hM₂_bd (j k l : Fin 3) (p : Fin 3 → ℝ) (hp : p ∈ Metric.closedBall (0 : Fin 3 → ℝ) R) :
      |coordDeriv3R l (coordDeriv3R k (fun q => massVelocity hm q j)) p| ≤ M₂ := by
    calc |coordDeriv3R l (coordDeriv3R k (fun q => massVelocity hm q j)) p|
        ≤ Mv2 j k l := hMv2 j k l p hp
      _ ≤ ∑ l' : Fin 3, Mv2 j k l' := Finset.single_le_sum (fun l' _ => hMv2_nn j k l') (Finset.mem_univ l)
      _ ≤ ∑ k' : Fin 3, ∑ l' : Fin 3, Mv2 j k' l' :=
          Finset.single_le_sum (fun k' _ => Finset.sum_nonneg fun l' _ => hMv2_nn j k' l') (Finset.mem_univ k)
      _ ≤ M₂ := Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun k' _ =>
          Finset.sum_nonneg fun l' _ => hMv2_nn j' k' l') (Finset.mem_univ j)
  obtain ⟨T₁, T₂, hT₁_nn, hT₂_nn, hT₁_bd, hT₂_bd⟩ := exists_smoothTransition_deriv_bounds
  obtain ⟨pH0, hpH0⟩ := h0.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport h0.compact.norm
  let H₀ : ℝ := ‖h0.fn pH0‖
  have hH₀_nn : 0 ≤ H₀ := norm_nonneg _
  have hh0_d1 (k : Fin 3) : ∃ H : ℝ, 0 ≤ H ∧ ∀ p, ‖coordDeriv3 k h0.fn p‖ ≤ H := by
    obtain ⟨q, hq⟩ := (contDiff_coordDeriv3 h0.smooth k).continuous.norm.exists_forall_ge_of_hasCompactSupport
      (hasCompactSupport_coordDeriv3 h0.compact k).norm
    exact ⟨‖coordDeriv3 k h0.fn q‖, norm_nonneg _, hq⟩
  choose H1f hH1f_nn hH1f using hh0_d1
  let H₁ : ℝ := ∑ k : Fin 3, H1f k
  have hH₁_nn : 0 ≤ H₁ := Finset.sum_nonneg fun k _ => hH1f_nn k
  have hH₁_bd (k : Fin 3) (p : Fin 3 → ℝ) : ‖coordDeriv3 k h0.fn p‖ ≤ H₁ :=
    (hH1f k p).trans (Finset.single_le_sum (fun k' _ => hH1f_nn k') (Finset.mem_univ k))
  have hh0_d2 (k l : Fin 3) : ∃ H : ℝ, 0 ≤ H ∧ ∀ p, ‖coordDeriv3 l (coordDeriv3 k h0.fn) p‖ ≤ H := by
    obtain ⟨q, hq⟩ := (contDiff_coordDeriv3 (contDiff_coordDeriv3 h0.smooth k) l).continuous.norm.exists_forall_ge_of_hasCompactSupport
      (hasCompactSupport_coordDeriv3 (hasCompactSupport_coordDeriv3 h0.compact k) l).norm
    exact ⟨‖coordDeriv3 l (coordDeriv3 k h0.fn) q‖, norm_nonneg _, hq⟩
  choose H2f hH2f_nn hH2f using hh0_d2
  let H₂ : ℝ := ∑ k : Fin 3, ∑ l : Fin 3, H2f k l
  have hH₂_nn : 0 ≤ H₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hH2f_nn _ _
  have hH₂_bd (k l : Fin 3) (p : Fin 3 → ℝ) : ‖coordDeriv3 l (coordDeriv3 k h0.fn) p‖ ≤ H₂ := by
    calc ‖coordDeriv3 l (coordDeriv3 k h0.fn) p‖ ≤ H2f k l := hH2f k l p
      _ ≤ ∑ l' : Fin 3, H2f k l' := Finset.single_le_sum (fun l' _ => hH2f_nn k l') (Finset.mem_univ l)
      _ ≤ H₂ := Finset.single_le_sum (fun k' _ => Finset.sum_nonneg fun l' _ => hH2f_nn k' l') (Finset.mem_univ k)
  let C_ext : ℝ := stationaryExtConst M₁ M₂ c₀ R_r T₁ T₂ H₀ H₁ H₂
  have hC_ext_nn : 0 ≤ C_ext := by
    unfold C_ext stationaryExtConst; positivity
  let C_stat : ℝ := 64 * H₀ + 9 * C_ext * (24 * Real.sqrt 3); have hC_stat_nn : 0 ≤ C_stat := by dsimp only [C_stat]; positivity
  let C : ℝ := max (C₀ * (2 : ℝ) ^ ((3 : ℝ) / 2)) (max C_out (C_stat * (2 : ℝ) ^ ((3 : ℝ) / 2)))
  have hC_nn : 0 ≤ C := le_trans (mul_nonneg hC₀_nn (by positivity)) (le_max_left _ _)
  refine ⟨C, hC_nn, fun t x => ?_⟩
  have h1t_pos : 0 < 1 + |t| := by positivity
  by_cases ht1 : |t| < 1
  · have hle2 : 1 + |t| ≤ 2 := by linarith
    have hpow : (2 : ℝ) ^ (-(3 : ℝ) / 2) ≤ (1 + |t|) ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos h1t_pos hle2 (by norm_num)
    have hmul1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * (1 + |t|) ^ (-(3 : ℝ) / 2) := by
      calc (1 : ℝ) = (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
        _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * (1 + |t|) ^ (-(3 : ℝ) / 2) := mul_le_mul_of_nonneg_left hpow (by positivity)
    calc ‖kgWavePacket hm g (mkMomentum t x)‖ ≤ C₀ := hC₀_bd t x
      _ ≤ C₀ * ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 + |t|) ^ (-(3 : ℝ) / 2)) := le_mul_of_one_le_right hC₀_nn hmul1
      _ = (C₀ * (2 : ℝ) ^ ((3 : ℝ) / 2)) * (1 + |t|) ^ (-(3 : ℝ) / 2) := by ring
      _ ≤ C * (1 + |t|) ^ (-(3 : ℝ) / 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  push Not at ht1
  by_cases hxU : t⁻¹ • x ∉ U
  · have hbd := hC_out t x ht1 hxU
    have hinv_le : (1 + |t| + ‖x‖)⁻¹ ^ 2 ≤ (1 + |t|) ^ (-(3 : ℝ) / 2) := by
      have h1 : (1 + |t| + ‖x‖)⁻¹ ≤ (1 + |t|)⁻¹ := inv_anti₀ h1t_pos (by linarith [norm_nonneg x])
      have h2 : (1 + |t| + ‖x‖)⁻¹ ^ 2 ≤ (1 + |t|)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (1 + |t|)⁻¹ ^ 2 = (1 + |t|) ^ ((-2 : ℝ)) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1t_pos.le, Real.rpow_natCast, inv_pow]
      have h4 : (1 + |t|) ^ ((-2 : ℝ)) ≤ (1 + |t|) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by norm_num)
      linarith
    exact hbd.trans (mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) hinv_le (by positivity) hC_nn)
  push Not at hxU
  set v₀ : Fin 3 → ℝ := t⁻¹ • x
  have hv₀_lt : euc3Sq v₀ < 1 := lt_trans hxU hv_hi_lt1
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
  set p₀ : Fin 3 → ℝ := (m / Real.sqrt (1 - euc3Sq v₀)) • v₀
  have hp₀_props := massVelocity_inv_eq hm hv₀_lt
  have hp₀_norm : ‖p₀‖ ≤ R := by
    have hsq1 : ‖p₀‖ ^ 2 ≤ m ^ 2 / (1 - v_hi_sq) := by
      calc ‖p₀‖ ^ 2 ≤ euc3Sq p₀ := norm_sq_le_euc3Sq p₀
        _ = m ^ 2 * euc3Sq v₀ / (1 - euc3Sq v₀) := hp₀_props.2
        _ ≤ m ^ 2 * 1 / (1 - v_hi_sq) := by
            have h1 : 0 < 1 - v_hi_sq := sub_pos.mpr hv_hi_lt1
            have h2 : 0 < 1 - euc3Sq v₀ := sub_pos.mpr hv₀_lt
            have h3 : 1 - v_hi_sq ≤ 1 - euc3Sq v₀ := by linarith [show euc3Sq v₀ < v_hi_sq from hxU]
            rw [div_le_div_iff₀ h2 h1]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hv₀_lt.le (sq_nonneg m)) h3 h1.le (by positivity)
        _ = m ^ 2 / (1 - v_hi_sq) := by ring
    have hle_hi : ‖p₀‖ ≤ R_hi := Real.le_sqrt_of_sq_le hsq1
    linarith [le_max_right Rg R_hi]
  have hsupp_R : tsupport h0.fn ⊆ Metric.closedBall (0 : Fin 3 → ℝ) R :=
    hK_sub.trans (hRg.trans (Metric.closedBall_subset_closedBall (by linarith [le_max_left Rg R_hi])))
  have hstat := kgWavePacket_stationary_bound hm h0 hR_nn hM₁_pos hM₂_nn hc₀_pos hRr_pos
    hT₁_nn hT₂_nn hH₀_nn hH₁_nn hH₂_nn rfl rfl hsupp_R hM₁_fderiv hM₂_bd hT₁_bd hT₂_bd
    hpH0 hH₁_bd hH₂_bd ht1 hp₀_norm hp₀_props.1
  have ht_conv : |t| ^ (-(3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * (1 + |t|) ^ (-(3 : ℝ) / 2) := by
    have h1 : 1 + |t| ≤ 2 * |t| := by linarith
    have h2 : (2 * |t|) ^ (-(3 : ℝ) / 2) ≤ (1 + |t|) ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos h1t_pos h1 (by norm_num)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht_pos.le] at h2
    calc |t| ^ (-(3 : ℝ) / 2)
        = (2 : ℝ) ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ (-(3 : ℝ) / 2) * |t| ^ (-(3 : ℝ) / 2)) := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
      _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * (1 + |t|) ^ (-(3 : ℝ) / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [kgWavePacket_eq_lebesgue]
  calc ‖∫ p : Fin 3 → ℝ, kgPhase hm t x p * h0.fn p‖
      ≤ C_stat * |t| ^ (-(3 : ℝ) / 2) := hstat
    _ ≤ C_stat * ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 + |t|) ^ (-(3 : ℝ) / 2)) := mul_le_mul_of_nonneg_left ht_conv hC_stat_nn
    _ = (C_stat * (2 : ℝ) ^ ((3 : ℝ) / 2)) * (1 + |t|) ^ (-(3 : ℝ) / 2) := by ring
    _ ≤ C * (1 + |t|) ^ (-(3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity)

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
