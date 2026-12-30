/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.OscillatoryIBP4D

/-!
# Rapid Non-Stationary Decay Outside the Velocity Cone `t · V(g)`

Proves rapid decay of positive-frequency massive Klein–Gordon wave packets `kgWavePacket hm g`
(`m > 0`) outside any neighborhood of the velocity cone `t · V(g)`:

1. **Velocity-Cone Rapid Decay (`kgWavePacket_rapid_decay_outside_cone`):**
   Using the rescaled non-stationary phase operator `R = 1 + |t| + ‖x‖` and `N`-fold oscillatory
   integration by parts (`kgWavePacket_ibp_vecField`), proves that for every `g : MomProfile3D`,
   `δ > 0`, and `N : ℕ`, there exists `C ≥ 0` such that whenever
   `∀ p ∈ tsupport g.fn, δ * (|t| + ‖x‖) ≤ ‖x - t • massVelocity hm p‖`:
   `‖kgWavePacket hm g (mkMomentum t x)‖ ≤ C * (1 + |t| + ‖x‖)⁻¹ ^ N`.
2. **Open-Neighborhood Cone Corollary (`kgWavePacket_rapid_decay_outside_nhd`):**
   For any open neighborhood `U` of `g.velocitySupport hm` and any `N : ℕ`, `kgWavePacket hm g`
   decays as `O((1 + |t| + ‖x‖)^{-N})` whenever `|t| ≥ 1` and `t⁻¹ • x ∉ U`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace ENNReal

noncomputable section

private lemma tsupport_fin3_sum_subset (f : Fin 3 → (Fin 3 → ℝ) → ℂ) :
    tsupport (fun p => ∑ j : Fin 3, f j p) ⊆ ⋃ j : Fin 3, tsupport (f j) := by
  refine closure_minimal (fun p hp => ?_) (isClosed_iUnion_of_finite fun j => isClosed_closure)
  by_contra hnot
  simp only [Set.mem_iUnion, not_exists] at hnot
  have h0 (j : Fin 3) : f j p = 0 := image_eq_zero_of_notMem_tsupport (hnot j)
  exact hp (by simp [h0])

/-- **Velocity-Cone Rapid Decay (Non-Stationary Phase):**
For every `m > 0`, `g : MomProfile3D`, `δ > 0`, and `N : ℕ`, there exists `C ≥ 0` such that
for all `t : ℝ` and `x : Fin 3 → ℝ` satisfying
`∀ p ∈ tsupport g.fn, δ * (|t| + ‖x‖) ≤ ‖x - t • massVelocity hm p‖`:
`‖kgWavePacket hm g (mkMomentum t x)‖ ≤ C * (1 + |t| + ‖x‖)⁻¹ ^ N`. -/
theorem kgWavePacket_rapid_decay_outside_cone {m : ℝ} (hm : 0 < m) (g : MomProfile3D)
    {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x : Fin 3 → ℝ),
      (∀ p ∈ tsupport g.fn, δ * (|t| + ‖x‖) ≤ ‖x - t • massVelocity hm p‖) →
      ‖kgWavePacket hm g (mkMomentum t x)‖ ≤ C * (1 + |t| + ‖x‖)⁻¹ ^ N := by
  let h0 := g.divTwoOmega hm
  have hK_sub : tsupport h0.fn ⊆ tsupport g.fn := tsupport_mul_subset_right
  have hL1 : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (t : ℝ) (x : Fin 3 → ℝ),
      ‖kgWavePacket hm g (mkMomentum t x)‖ ≤ C₀ := by
    have hint : Integrable (fun p : Fin 3 → ℝ => ‖h0.fn p‖) volume :=
      h0.smooth.continuous.norm.integrable_of_hasCompactSupport h0.compact.norm
    refine ⟨∫ p, ‖h0.fn p‖, integral_nonneg fun _ => norm_nonneg _, fun t x => ?_⟩
    rw [kgWavePacket_eq_lebesgue]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint
      (ae_of_all _ fun p => ?_))
    change ‖kgPhase hm t x p * h0.fn p‖ ≤ ‖h0.fn p‖
    rw [norm_mul, norm_kgPhase, one_mul]
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hL1
  obtain ⟨Rg, hRg⟩ := h0.compact.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
  let Kball : Set (Fin 3 → ℝ) := Metric.closedBall (0 : Fin 3 → ℝ) (max Rg 0 + 1)
  have hKball_comp : IsCompact Kball := isCompact_closedBall 0 _
  have hv_bd (j : Fin 3) (r : ℕ) : ∃ Mv : ℝ, 0 ≤ Mv ∧ ∀ p ∈ Kball,
      ‖iteratedFDeriv ℝ r (fun q => massVelocity hm q j) p‖ ≤ Mv := by
    have hc : Continuous fun q : Fin 3 → ℝ => ‖iteratedFDeriv ℝ r (fun q => massVelocity hm q j) q‖ :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp
        (contDiff_massVelocity hm)).continuous_iteratedFDeriv (m := r) (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨p₀, _, hp₀⟩ := hKball_comp.exists_isMaxOn ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hc.continuousOn
    exact ⟨‖iteratedFDeriv ℝ r (fun q => massVelocity hm q j) p₀‖, norm_nonneg _, fun p hp => hp₀ hp⟩
  choose Mv hMv_nn hMv using hv_bd
  let Mq : ℕ → ℝ := fun r => if r = 0 then 1 + ∑ j : Fin 3, Mv j 0 else ∑ j : Fin 3, Mv j r
  have hMq_nn (r : ℕ) : 0 ≤ Mq r := by
    dsimp only [Mq]; split_ifs
    · exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => hMv_nn j 0)
    · exact Finset.sum_nonneg fun j _ => hMv_nn j r
  let MQ : ℕ → ℝ := fun r => 3 * ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * Mq l * Mq (r - l)
  have hMQ_nn (r : ℕ) : 0 ≤ MQ r :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMq_nn l)) (hMq_nn (r - l)))
  have hc_pos : 0 < (δ / 4) ^ 2 := by positivity
  have hBinv : ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (U : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ),
      IsOpen U → ContDiffOn ℝ (⊤ : ℕ∞) f U → (∀ y ∈ U, (δ / 4) ^ 2 ≤ f y) →
      (∀ l ≤ r, ∀ y ∈ U, ‖iteratedFDeriv ℝ l f y‖ ≤ MQ l) →
      ∀ y ∈ U, ‖iteratedFDeriv ℝ r (fun z => (f z)⁻¹) y‖ ≤ B :=
    fun r => norm_iteratedFDeriv_inv_le_of_lower r hc_pos MQ hMQ_nn
  choose Binv hBinv_nn hBinv using hBinv
  let Bψ : ℕ → ℝ := fun r => ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * Mq l * Binv (r - l)
  have hBψ_nn (r : ℕ) : 0 ≤ Bψ r :=
    Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMq_nn l)) (hBinv_nn _)
  have hh0_bd (r : ℕ) : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ p : Fin 3 → ℝ, ‖iteratedFDeriv ℝ r h0.fn p‖ ≤ M0 := by
    have hc : Continuous fun p => ‖iteratedFDeriv ℝ r h0.fn p‖ :=
      (h0.smooth.continuous_iteratedFDeriv (m := r) (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨p₀, hp₀⟩ := hc.exists_forall_ge_of_hasCompactSupport (h0.compact.iteratedFDeriv r).norm
    exact ⟨‖iteratedFDeriv ℝ r h0.fn p₀‖, norm_nonneg _, hp₀⟩
  choose M0 hM0_nn hM0 using hh0_bd
  let A : ℕ → ℕ → ℝ := Nat.rec M0 fun _ prev r =>
    3 * ∑ l ∈ Finset.range (r + 2), ((r + 1).choose l : ℝ) * Bψ l * prev (r + 1 - l)
  have hA_nn (n r : ℕ) : 0 ≤ A n r := by
    induction n generalizing r with
    | zero => exact hM0_nn r
    | succ n ih =>
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBψ_nn l)) (ih _))
  have hstep_main : ∀ (t : ℝ) (x : Fin 3 → ℝ),
      1 ≤ |t| + ‖x‖ →
      (∀ p ∈ tsupport g.fn, δ * (|t| + ‖x‖) ≤ ‖x - t • massVelocity hm p‖) →
      ∀ n : ℕ, ∃ hn : (Fin 3 → ℝ) → ℂ,
        ContDiff ℝ (⊤ : ℕ∞) hn ∧ HasCompactSupport hn ∧ tsupport hn ⊆ tsupport h0.fn ∧
        (∫ p : Fin 3 → ℝ, kgPhase hm t x p * h0.fn p = ∫ p : Fin 3 → ℝ, kgPhase hm t x p * hn p) ∧
        (∀ r : ℕ, ∀ p : Fin 3 → ℝ, ‖iteratedFDeriv ℝ r hn p‖ ≤ A n r * (1 + |t| + ‖x‖)⁻¹ ^ n) := by
    intro t x htx_ge1 hcone
    let R : ℝ := 1 + |t| + ‖x‖
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    let q : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j p => R⁻¹ * (x j - t * massVelocity hm p j)
    let Q : (Fin 3 → ℝ) → ℝ := fun p => ∑ j : Fin 3, (q j p) ^ 2
    have hq_sm (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (q j) :=
      contDiff_const.mul (contDiff_const.sub (contDiff_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp (contDiff_massVelocity hm))))
    have hQ_sm : ContDiff ℝ (⊤ : ℕ∞) Q := ContDiff.sum fun j _ => (hq_sm j).pow 2
    let U : Set (Fin 3 → ℝ) := Metric.ball (0 : Fin 3 → ℝ) (max Rg 0 + 1) ∩ {p | (δ / 4) ^ 2 < Q p}
    have hU_open : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const hQ_sm.continuous)
    have hU_sub_Kball : U ⊆ Kball := fun p hp => Metric.ball_subset_closedBall hp.1
    have hK_sub_U : tsupport h0.fn ⊆ U := fun p hp => by
      refine ⟨?_, ?_⟩
      · have hle : ‖p‖ ≤ Rg := by simpa [Metric.mem_closedBall, dist_zero_right] using hRg hp
        rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_left Rg 0]
      · have hnorm_ge : (δ / 2) * R ≤ ‖x - t • massVelocity hm p‖ := by
          have h1 := hcone p (hK_sub hp)
          have h2 : (δ / 2) * R ≤ δ * (|t| + ‖x‖) := by dsimp only [R]; nlinarith
          exact h2.trans h1
        have hQ_eq : Q p = R⁻¹ ^ 2 * euc3Sq (x - t • massVelocity hm p) := by
          simp only [Q, q, euc3Sq, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hge2 : (δ / 2) ^ 2 ≤ Q p := by
          rw [hQ_eq]
          have hsq : ((δ / 2) * R) ^ 2 ≤ euc3Sq (x - t • massVelocity hm p) :=
            (pow_le_pow_left₀ (by positivity) hnorm_ge 2).trans (norm_sq_le_euc3Sq _)
          calc (δ / 2) ^ 2 = R⁻¹ ^ 2 * ((δ / 2) * R) ^ 2 := by field_simp [hR_pos.ne']
            _ ≤ R⁻¹ ^ 2 * euc3Sq (x - t • massVelocity hm p) := mul_le_mul_of_nonneg_left hsq (by positivity)
        change (δ / 4) ^ 2 < Q p; nlinarith [hδ]
    let ψ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j p => q j p * (Q p)⁻¹
    let w : Fin 3 → (Fin 3 → ℝ) → ℂ := fun j p => ((R⁻¹ * ψ j p : ℝ) : ℂ)
    have hψ_on (j : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞) (ψ j) U :=
      (hq_sm j).contDiffOn.mul (hQ_sm.contDiffOn.inv fun p hp => (lt_trans hc_pos hp.2).ne')
    have hq_bd (j : Fin 3) (r : ℕ) (p : Fin 3 → ℝ) (hp : p ∈ U) :
        ‖iteratedFDeriv ℝ r (q j) p‖ ≤ Mq r := by
      have hR_t : |t| / R ≤ 1 := (div_le_one hR_pos).mpr (by dsimp only [R]; linarith [norm_nonneg x])
      have hR_x : |x j| / R ≤ 1 := (div_le_one hR_pos).mpr (by
        have h1 : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
        dsimp only [R]; linarith [abs_nonneg t])
      cases r with
      | zero =>
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        have hv0 := hMv j 0 p (hU_sub_Kball hp)
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hv0
        have hle : |q j p| ≤ 1 + Mv j 0 := by
          dsimp only [q]
          rw [abs_mul, abs_inv, abs_of_pos hR_pos]
          calc R⁻¹ * |x j - t * massVelocity hm p j|
              ≤ R⁻¹ * (|x j| + |t| * |massVelocity hm p j|) := by
                refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR_pos.le)
                simpa [abs_mul] using abs_sub (x j) (t * massVelocity hm p j)
            _ = |x j| / R + (|t| / R) * |massVelocity hm p j| := by ring
            _ ≤ 1 + 1 * Mv j 0 := add_le_add hR_x (mul_le_mul hR_t hv0 (abs_nonneg _) zero_le_one)
            _ = 1 + Mv j 0 := by ring
        have hsum : Mv j 0 ≤ ∑ k : Fin 3, Mv k 0 :=
          Finset.single_le_sum (fun k _ => hMv_nn k 0) (Finset.mem_univ j)
        simpa [Mq] using hle.trans (by linarith)
      | succ r' =>
        let vj : (Fin 3 → ℝ) → ℝ := fun y => massVelocity hm y j
        have hvj_sm : ContDiff ℝ (⊤ : ℕ∞) vj :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp (contDiff_massVelocity hm)
        have hq_eq : q j = (fun _ => R⁻¹ * x j) + (-(R⁻¹ * t)) • vj :=
          funext fun y => by simp [q, vj]; ring
        have hadd := iteratedFDeriv_add_apply (f := fun _ : Fin 3 → ℝ => R⁻¹ * x j)
          (g := (-(R⁻¹ * t)) • vj) (i := r' + 1) (x := p) contDiffAt_const
          ((contDiff_const.smul hvj_sm).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
        rw [hq_eq, hadd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r'), Pi.zero_apply, zero_add,
          iteratedFDeriv_const_smul_apply (hvj_sm.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_inv, abs_of_pos hR_pos]
        have hle1 : R⁻¹ * |t| ≤ 1 := by simpa [div_eq_inv_mul] using hR_t
        have hv_r := hMv j (r' + 1) p (hU_sub_Kball hp)
        have hsum : Mv j (r' + 1) ≤ ∑ k : Fin 3, Mv k (r' + 1) :=
          Finset.single_le_sum (fun k _ => hMv_nn k (r' + 1)) (Finset.mem_univ j)
        calc R⁻¹ * |t| * ‖iteratedFDeriv ℝ (r' + 1) vj p‖
            ≤ 1 * Mv j (r' + 1) := mul_le_mul hle1 hv_r (norm_nonneg _) zero_le_one
          _ ≤ Mq (r' + 1) := by simpa [Mq] using hsum
    have hQ_bd (r : ℕ) (p : Fin 3 → ℝ) (hp : p ∈ U) : ‖iteratedFDeriv ℝ r Q p‖ ≤ MQ r := by
      have hsum_eq : Q = ∑ j : Fin 3, fun y => q j y * q j y :=
        funext fun y => by simp [Q, sq]
      rw [hsum_eq, iteratedFDeriv_sum_apply fun j _ =>
        (((hq_sm j).mul (hq_sm j)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
      refine (norm_sum_le _ _).trans ?_
      have hterm (j : Fin 3) : ‖iteratedFDeriv ℝ r (fun y => q j y * q j y) p‖ ≤
          ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * Mq l * Mq (r - l) := by
        have hml := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := r) (hq_sm j) (hq_sm j) p (WithTop.coe_le_coe.mpr le_top)
        exact hml.trans (Finset.sum_le_sum fun l _ =>
          mul_le_mul (mul_le_mul_of_nonneg_left (hq_bd j l p hp) (Nat.cast_nonneg _))
            (hq_bd j (r - l) p hp) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hMq_nn l)))
      calc ∑ j : Fin 3, ‖iteratedFDeriv ℝ r (fun y => q j y * q j y) p‖
          ≤ ∑ _j : Fin 3, ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * Mq l * Mq (r - l) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = MQ r := by simp [MQ]
    have hψ_bd (j : Fin 3) (r : ℕ) (p : Fin 3 → ℝ) (hp : p ∈ U) :
        ‖iteratedFDeriv ℝ r (ψ j) p‖ ≤ Bψ r := by
      have hml := norm_iteratedFDeriv_mul_le_at r
        (hq_sm j).contDiffAt (hQ_sm.contDiffAt.inv (lt_trans hc_pos hp.2).ne')
      refine hml.trans (Finset.sum_le_sum fun l _ => ?_)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hq_bd j l p hp) (Nat.cast_nonneg _))
        (hBinv (r - l) U Q hU_open hQ_sm.contDiffOn (fun y hy => hy.2.le) (fun s _ => hQ_bd s) p hp)
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hMq_nn l))
    intro n; induction n with
    | zero =>
      exact ⟨h0.fn, h0.smooth, h0.compact, Set.Subset.rfl, rfl, fun r p => by simpa [A] using hM0 r p⟩
    | succ n ih =>
      obtain ⟨hn, hhn_sm, hhn_comp, hhn_sub, hhn_int, hhn_bd⟩ := ih
      have hwh_sm (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p => w j p * hn p) := by
        rw [contDiff_iff_contDiffAt]; intro p
        by_cases hp : p ∈ tsupport hn
        · have hpU : p ∈ U := hK_sub_U (hhn_sub hp)
          have hw_at : ContDiffAt ℝ (⊤ : ℕ∞) (w j) p :=
            Complex.ofRealCLM.contDiff.contDiffAt.comp p
              (contDiffAt_const.mul ((hψ_on j).contDiffAt (hU_open.mem_nhds hpU)))
          exact hw_at.mul hhn_sm.contDiffAt
        · have hev : (fun y => w j y * hn y) =ᶠ[𝓝 p] 0 :=
            (notMem_tsupport_iff_eventuallyEq.mp hp).mono fun y hy => by simp [hy]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hwh_comp (j : Fin 3) : HasCompactSupport (fun p => w j p * hn p) := hhn_comp.mul_left
      let hn1 : (Fin 3 → ℝ) → ℂ := fun p => I * ∑ j : Fin 3, coordDeriv3 j (fun y => w j y * hn y) p
      have hhn1_sm : ContDiff ℝ (⊤ : ℕ∞) hn1 :=
        contDiff_const.mul (ContDiff.sum fun j _ => contDiff_coordDeriv3 (hwh_sm j) j)
      have hhn1_sub : tsupport hn1 ⊆ tsupport h0.fn := by
        have hsub1 : tsupport hn1 ⊆ ⋃ j : Fin 3, tsupport (coordDeriv3 j (fun y => w j y * hn y)) :=
          tsupport_mul_subset_right.trans (tsupport_fin3_sum_subset _)
        refine hsub1.trans (Set.iUnion_subset fun j => ?_)
        exact (tsupport_coordDeriv3_subset j).trans (tsupport_mul_subset_right.trans hhn_sub)
      have hhn1_comp : HasCompactSupport hn1 :=
        HasCompactSupport.of_support_subset_isCompact h0.compact (subset_tsupport hn1 |>.trans hhn1_sub)
      have hdot1 : ∀ p ∈ tsupport hn,
          ∑ j : Fin 3, w j p * ((x j - t * massVelocity hm p j : ℝ) : ℂ) = 1 := fun p hp => by
        have hpU : p ∈ U := hK_sub_U (hhn_sub hp)
        have hQ_ne : Q p ≠ 0 := (lt_trans hc_pos hpU.2).ne'
        have hreal : ∑ j : Fin 3, (R⁻¹ * ψ j p) * (x j - t * massVelocity hm p j) = 1 := by
          have hterm (j : Fin 3) : R⁻¹ * ψ j p * (x j - t * massVelocity hm p j) = (q j p) ^ 2 * (Q p)⁻¹ := by
            dsimp only [ψ, q]; ring
          simp_rw [hterm, ← Finset.sum_mul]
          exact mul_inv_cancel₀ hQ_ne
        have hC := congr_arg Complex.ofReal hreal
        simpa [w, Complex.ofReal_sum, Complex.ofReal_mul] using hC
      have hhn1_int : ∫ p : Fin 3 → ℝ, kgPhase hm t x p * h0.fn p =
          ∫ p : Fin 3 → ℝ, kgPhase hm t x p * hn1 p := by
        rw [hhn_int, kgWavePacket_ibp_vecField hm t x w hwh_sm hwh_comp hdot1]
        have hint (j : Fin 3) : Integrable (fun p : Fin 3 → ℝ =>
            kgPhase hm t x p * coordDeriv3 j (fun y => w j y * hn y) p) volume :=
          ((contDiff_kgPhase hm t x).continuous.mul (contDiff_coordDeriv3 (hwh_sm j) j).continuous).integrable_of_hasCompactSupport
            (hasCompactSupport_coordDeriv3 (hwh_comp j) j).mul_left
        rw [← integral_finsetSum _ fun j _ => hint j, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        change I * ∑ j : Fin 3, kgPhase hm t x p * coordDeriv3 j (fun y => w j y * hn y) p =
          kgPhase hm t x p * (I * ∑ j : Fin 3, coordDeriv3 j (fun y => w j y * hn y) p)
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      refine ⟨hn1, hhn1_sm, hhn1_comp, hhn1_sub, hhn1_int, fun r p => ?_⟩
      by_cases hp : p ∈ tsupport hn
      · have hpU : p ∈ U := hK_sub_U (hhn_sub hp)
        have hI_pull : ‖iteratedFDeriv ℝ r hn1 p‖ ≤
            ∑ j : Fin 3, ‖iteratedFDeriv ℝ r (coordDeriv3 j (fun y => w j y * hn y)) p‖ := by
          let Sfun : (Fin 3 → ℝ) → ℂ := ∑ j : Fin 3, coordDeriv3 j (fun z => w j z * hn z)
          have hS_sm : ContDiff ℝ (⊤ : ℕ∞) Sfun := by
            have hS_eq : Sfun = fun z => ∑ j : Fin 3, coordDeriv3 j (fun y => w j y * hn y) z :=
              funext fun z => by simp [Sfun]
            rw [hS_eq]; exact ContDiff.sum fun j _ => contDiff_coordDeriv3 (hwh_sm j) j
          have h1 : hn1 = I • Sfun := funext fun y => by simp [hn1, Sfun]
          have hsmul := iteratedFDeriv_const_smul_apply (a := I) (f := Sfun) (i := r) (x := p)
            (hS_sm.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          have hsum := iteratedFDeriv_sum_apply (u := (Finset.univ : Finset (Fin 3)))
            (f := fun j => coordDeriv3 j (fun z => w j z * hn z)) (n := r) (x := p) fun j _ =>
              ((contDiff_coordDeriv3 (hwh_sm j) j).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          rw [h1, hsmul, norm_smul, Complex.norm_I, one_mul, hsum]
          exact norm_sum_le _ _
        refine hI_pull.trans ?_
        have hterm (j : Fin 3) :
            ‖iteratedFDeriv ℝ r (coordDeriv3 j (fun y => w j y * hn y)) p‖ ≤
              (∑ l ∈ Finset.range (r + 2), ((r + 1).choose l : ℝ) * Bψ l * A n (r + 1 - l)) *
                R⁻¹ ^ (n + 1) := by
          let ev : ((Fin 3 → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
            ContinuousLinearMap.apply ℝ ℂ (Pi.single (M := fun _ : Fin 3 => ℝ) j (1 : ℝ))
          have hev_norm : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
            calc ‖L (Pi.single (M := fun _ : Fin 3 => ℝ) j (1 : ℝ))‖
                ≤ ‖L‖ * ‖Pi.single (M := fun _ : Fin 3 => ℝ) j (1 : ℝ)‖ := L.le_opNorm _
              _ ≤ 1 * ‖L‖ := by
                  have h1 : ‖Pi.single (M := fun _ : Fin 3 => ℝ) j (1 : ℝ)‖ ≤ 1 := by
                    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k
                    by_cases hk : k = j <;> simp [hk]
                  nlinarith [ContinuousLinearMap.opNorm_nonneg L]
          have hstep1 : ‖iteratedFDeriv ℝ r (coordDeriv3 j (fun y => w j y * hn y)) p‖ ≤
              ‖iteratedFDeriv ℝ (r + 1) (fun y => w j y * hn y) p‖ := by
            have hcomp : coordDeriv3 j (fun y => w j y * hn y) = ev ∘ fderiv ℝ (fun y => w j y * hn y) := rfl
            rw [hcomp, ev.iteratedFDeriv_comp_left
                (((hwh_sm j).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).of_le
                  (WithTop.coe_le_coe.mpr le_top)).contDiffAt le_rfl]
            refine (ev.norm_compContinuousMultilinearMap_le _).trans ?_
            have hsucc : ‖iteratedFDeriv ℝ r (fderiv ℝ fun y => w j y * hn y) p‖ =
                ‖iteratedFDeriv ℝ (r + 1) (fun y => w j y * hn y) p‖ := by
              rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
                (continuousMultilinearCurryRightEquiv' ℝ r (Fin 3 → ℝ) ℂ).symm.norm_map]
            rw [hsucc]; exact mul_le_of_le_one_left (norm_nonneg _) hev_norm
          refine hstep1.trans ?_
          have hw_at : ContDiffAt ℝ (⊤ : ℕ∞) (w j) p :=
            Complex.ofRealCLM.contDiff.contDiffAt.comp p
              (contDiffAt_const.mul ((hψ_on j).contDiffAt (hU_open.mem_nhds hpU)))
          refine (norm_iteratedFDeriv_mul_le_at (r + 1) hw_at hhn_sm.contDiffAt).trans ?_
          have hw_der (l : ℕ) : ‖iteratedFDeriv ℝ l (w j) p‖ ≤ R⁻¹ * Bψ l := by
            have hcomp_w : w j = Complex.ofRealCLM ∘ (fun y => R⁻¹ • ψ j y) := rfl
            rw [hcomp_w, Complex.ofRealCLM.iteratedFDeriv_comp_left
                ((((hψ_on j).contDiffAt (hU_open.mem_nhds hpU)).const_smul R⁻¹).of_le
                  (WithTop.coe_le_coe.mpr le_top)) le_rfl]
            refine (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans ?_
            have hof : ‖Complex.ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
              simp [Complex.norm_real]
            refine (mul_le_of_le_one_left (norm_nonneg _) hof).trans ?_
            change ‖iteratedFDeriv ℝ l (R⁻¹ • ψ j) p‖ ≤ R⁻¹ * Bψ l
            rw [iteratedFDeriv_const_smul_apply (((hψ_on j).contDiffAt (hU_open.mem_nhds hpU)).of_le
              (WithTop.coe_le_coe.mpr le_top)), norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR_pos]
            exact mul_le_mul_of_nonneg_left (hψ_bd j l p hpU) (inv_nonneg.mpr hR_pos.le)
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun l _ => ?_
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hw_der l) (Nat.cast_nonneg ((r + 1).choose l)))
            (hhn_bd (r + 1 - l) p) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg ((r + 1).choose l)) (mul_nonneg (inv_nonneg.mpr hR_pos.le) (hBψ_nn l)))
          refine h1.trans_eq ?_; rw [pow_succ]; ring
        calc ∑ j : Fin 3, ‖iteratedFDeriv ℝ r (coordDeriv3 j (fun y => w j y * hn y)) p‖
            ≤ ∑ _j : Fin 3, (∑ l ∈ Finset.range (r + 2), ((r + 1).choose l : ℝ) * Bψ l * A n (r + 1 - l)) *
                R⁻¹ ^ (n + 1) := Finset.sum_le_sum fun j _ => hterm j
          _ = A (n + 1) r * R⁻¹ ^ (n + 1) := by simp [A, mul_assoc]
      · have hev : hn1 =ᶠ[𝓝 p] 0 := by
          have hev0 : hn =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hp
          have hev_wh (j : Fin 3) : (fun y => w j y * hn y) =ᶠ[𝓝 p] 0 :=
            hev0.mono fun y hy => by simp [hy]
          have hev_d (j : Fin 3) : coordDeriv3 j (fun y => w j y * hn y) =ᶠ[𝓝 p] 0 :=
            ((hev_wh j).fderiv (𝕜 := ℝ)).mono fun y hy => by change (fderiv ℝ _ y) _ = 0; rw [hy]; simp
          filter_upwards [hev_d 0, hev_d 1, hev_d 2] with y h0y h1y h2y
          simp [hn1, Fin.sum_univ_three, h0y, h1y, h2y]
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev r).eq_of_nhds]; simp
        exact mul_nonneg (hA_nn (n + 1) r) (inv_nonneg.mpr (pow_nonneg hR_pos.le (n + 1)))
  let C : ℝ := max (C₀ * 2 ^ N) (A N 0 * (volume (tsupport h0.fn)).toReal)
  refine ⟨C, le_trans (mul_nonneg hC₀_nn (by positivity)) (le_max_left _ _), fun t x hcone => ?_⟩
  by_cases hge1 : 1 ≤ |t| + ‖x‖
  · obtain ⟨hN, _, _, hhN_sub, hhN_int, hhN_bd⟩ := hstep_main t x hge1 hcone N
    rw [kgWavePacket_eq_lebesgue]
    change ‖∫ p : Fin 3 → ℝ, kgPhase hm t x p * h0.fn p‖ ≤ _
    rw [hhN_int]
    have hbd_pt : ∀ p : Fin 3 → ℝ, ‖kgPhase hm t x p * hN p‖ ≤
        (tsupport h0.fn).indicator (fun _ => A N 0 * (1 + |t| + ‖x‖)⁻¹ ^ N) p := fun p => by
      by_cases hp : p ∈ tsupport h0.fn
      · rw [Set.indicator_of_mem hp, norm_mul, norm_kgPhase, one_mul]
        simpa [norm_iteratedFDeriv_zero] using hhN_bd 0 p
      · rw [Set.indicator_of_notMem hp]
        have hnot : p ∉ tsupport hN := fun h => hp (hhN_sub h)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    have hint_ind : Integrable ((tsupport h0.fn).indicator (fun _ => A N 0 * (1 + |t| + ‖x‖)⁻¹ ^ N)) volume :=
      (integrableOn_const (hs := h0.compact.measure_lt_top.ne)).integrable_indicator h0.compact.isClosed.measurableSet
    calc ‖∫ p : Fin 3 → ℝ, kgPhase hm t x p * hN p‖
        ≤ ∫ p : Fin 3 → ℝ, ‖kgPhase hm t x p * hN p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p : Fin 3 → ℝ, (tsupport h0.fn).indicator (fun _ => A N 0 * (1 + |t| + ‖x‖)⁻¹ ^ N) p :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint_ind (ae_of_all _ hbd_pt)
      _ = (volume (tsupport h0.fn)).toReal * (A N 0 * (1 + |t| + ‖x‖)⁻¹ ^ N) := by
          rw [integral_indicator h0.compact.isClosed.measurableSet, setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ C * (1 + |t| + ‖x‖)⁻¹ ^ N := by
          have hle : A N 0 * (volume (tsupport h0.fn)).toReal ≤ C := le_max_right _ _
          have hnn : 0 ≤ (1 + |t| + ‖x‖)⁻¹ ^ N := pow_nonneg (inv_nonneg.mpr (by positivity)) N
          calc (volume (tsupport h0.fn)).toReal * (A N 0 * (1 + |t| + ‖x‖)⁻¹ ^ N)
              = (A N 0 * (volume (tsupport h0.fn)).toReal) * (1 + |t| + ‖x‖)⁻¹ ^ N := by ring
            _ ≤ C * (1 + |t| + ‖x‖)⁻¹ ^ N := mul_le_mul_of_nonneg_right hle hnn
  · push Not at hge1
    have hR_le2 : 1 + |t| + ‖x‖ ≤ 2 := by linarith
    have hinv_ge : (2 : ℝ)⁻¹ ≤ (1 + |t| + ‖x‖)⁻¹ := inv_anti₀ (by positivity) hR_le2
    have hpow : 1 ≤ (2 : ℝ) ^ N * (1 + |t| + ‖x‖)⁻¹ ^ N := by
      have h1 : ((2 : ℝ)⁻¹) ^ N ≤ (1 + |t| + ‖x‖)⁻¹ ^ N := pow_le_pow_left₀ (by positivity) hinv_ge N
      calc (1 : ℝ) = (2 : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ N := by rw [← mul_pow]; norm_num
        _ ≤ (2 : ℝ) ^ N * (1 + |t| + ‖x‖)⁻¹ ^ N := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc ‖kgWavePacket hm g (mkMomentum t x)‖
        ≤ C₀ := hC₀ t x
      _ ≤ C₀ * ((2 : ℝ) ^ N * (1 + |t| + ‖x‖)⁻¹ ^ N) := le_mul_of_one_le_right hC₀_nn hpow
      _ = (C₀ * 2 ^ N) * (1 + |t| + ‖x‖)⁻¹ ^ N := by ring
      _ ≤ C * (1 + |t| + ‖x‖)⁻¹ ^ N :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (inv_nonneg.mpr (by positivity)) N)

/-- **Velocity-Cone Rapid Decay Outside Any Open Neighborhood `U ⊇ V(g)`:**
For any open set `U` containing `g.velocitySupport hm` and any `N : ℕ`, there exists `C ≥ 0`
such that for all `|t| ≥ 1` and `x : Fin 3 → ℝ` with `t⁻¹ • x ∉ U`:
`‖kgWavePacket hm g (mkMomentum t x)‖ ≤ C * (1 + |t| + ‖x‖)⁻¹ ^ N`. -/
theorem kgWavePacket_rapid_decay_outside_nhd {m : ℝ} (hm : 0 < m) (g : MomProfile3D)
    {U : Set (Fin 3 → ℝ)} (hU_open : IsOpen U) (hU_sub : g.velocitySupport hm ⊆ U) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x : Fin 3 → ℝ), 1 ≤ |t| → t⁻¹ • x ∉ U →
      ‖kgWavePacket hm g (mkMomentum t x)‖ ≤ C * (1 + |t| + ‖x‖)⁻¹ ^ N := by
  obtain ⟨r, hr_pos, hr_sub⟩ : ∃ r : ℝ, 0 < r ∧ ∀ v ∈ g.velocitySupport hm, ∀ w : Fin 3 → ℝ,
      ‖w - v‖ < r → w ∈ U := by
    by_cases hV : (g.velocitySupport hm).Nonempty
    · by_cases hUc : Uᶜ.Nonempty
      · have hc : Continuous fun v : Fin 3 → ℝ => Metric.infDist v Uᶜ := Metric.continuous_infDist_pt Uᶜ
        obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := (g.isCompact_velocitySupport hm).exists_isMinOn hV hc.continuousOn
        have hr : 0 < Metric.infDist v₀ Uᶜ := by
          rw [← hU_open.isClosed_compl.notMem_iff_infDist_pos hUc]
          exact fun h => h (hU_sub hv₀_mem)
        refine ⟨Metric.infDist v₀ Uᶜ, hr, fun v hv w hw => ?_⟩
        by_contra hw_not
        have hle : Metric.infDist v Uᶜ ≤ dist v w := Metric.infDist_le_dist_of_mem hw_not
        rw [dist_eq_norm, norm_sub_rev] at hle
        have hmin : Metric.infDist v₀ Uᶜ ≤ Metric.infDist v Uᶜ := hv₀_min hv
        linarith
      · refine ⟨1, zero_lt_one, fun _ _ w _ => ?_⟩
        by_contra hw; exact hUc ⟨w, hw⟩
    · refine ⟨1, zero_lt_one, fun v hv => absurd ⟨v, hv⟩ hV⟩
  let δ : ℝ := min (r / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨C, hC_nn, hC⟩ := kgWavePacket_rapid_decay_outside_cone hm g hδ N
  refine ⟨C, hC_nn, fun t x ht hxU => hC t x fun p hp => ?_⟩
  have hv_lt1 : ‖massVelocity hm p‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i
    unfold massVelocity; rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos (massShellEnergy_pos hm p), inv_mul_le_iff₀ (massShellEnergy_pos hm p), mul_one]
    exact abs_le_omegaMass m p i
  have ht_ne : t ≠ 0 := by intro h; rw [h, abs_zero] at ht; linarith
  have hw_ge : r ≤ ‖t⁻¹ • x - massVelocity hm p‖ := by
    by_contra hlt; push Not at hlt
    exact hxU (hr_sub (massVelocity hm p) ⟨p, hp, rfl⟩ (t⁻¹ • x) hlt)
  have hxv_ge : r * |t| ≤ ‖x - t • massVelocity hm p‖ := by
    have heq : x - t • massVelocity hm p = t • (t⁻¹ • x - massVelocity hm p) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ht_ne, one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, mul_comm |t|]
    exact mul_le_mul_of_nonneg_right hw_ge (abs_nonneg t)
  by_cases hbig : 2 * |t| ≤ ‖x‖
  · have htri : ‖x‖ - |t| ≤ ‖x - t • massVelocity hm p‖ := by
      have h1 : ‖t • massVelocity hm p‖ ≤ |t| := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg t) hv_lt1
      have h2 := norm_sub_norm_le x (t • massVelocity hm p)
      linarith
    have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
    have h1 : (1 / 4) * (|t| + ‖x‖) ≤ ‖x‖ - |t| := by linarith
    exact (mul_le_mul_of_nonneg_right hδ_le (by positivity)).trans (h1.trans htri)
  · push Not at hbig
    have hδ_le : δ ≤ r / 4 := min_le_left _ _
    have h1 : (r / 4) * (|t| + ‖x‖) ≤ r * |t| := by nlinarith
    exact (mul_le_mul_of_nonneg_right hδ_le (by positivity)).trans (h1.trans hxv_ge)

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
