/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.FockResolvent4D

/-!
# Uniqueness of the Full Fock-Space Polar Decomposition `S = J · Δ^{1/2}`

Instantiates `antilinear_polar_decomposition_unique` for the full Fock-space modular operator
`fockDeltaHalf hm` (`Δ^{1/2}`) and antiunitary wedge conjugation `wedgeConjFock hm` (`J`) on
`BosonicFockHilbert m`: any antiunitary `J'` and positive self-adjoint `D` on `dom(Δ^{1/2})`
satisfying `J' ∘ D = J ∘ Δ^{1/2}` must satisfy `D = Δ^{1/2}` and `J' = J`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

private lemma fock_single_dom2 {m : ℝ} (hm : 0 < m) (n r : ℕ)
    (f : SectorLp (onShellMeasure m) true n) :
    ∃ u : fockDeltaHalfDomain hm, fockDeltaHalf hm u ∈ fockDeltaHalfDomain hm ∧
      u.1 = singleSector m n (exists_sector_ball_trunc hm n r f).choose.1 := by
  set u0 := (exists_sector_ball_trunc hm n r f).choose
  have hu02 : sectorDeltaHalf hm n u0 ∈ sectorDeltaHalfDomain hm n :=
    (exists_sector_ball_trunc hm n r f).choose_spec.1
  have h1_sec (k : ℕ) : singleSector m n u0.1 k ∈ sectorDeltaHalfDomain hm k := by
    by_cases hkn : k = n
    · subst hkn; rw [singleSector_apply_same]; exact u0.2
    · rw [singleSector_apply_ne m hkn]; exact (sectorDeltaHalfDomain hm k).zero_mem
  have h1 : singleSector m n u0.1 ∈ fockDeltaHalfDomain hm :=
    ⟨h1_sec, summable_of_ne_finset_zero (s := {n}) fun k hk => by
      have hkn : k ≠ n := Finset.notMem_singleton.mp hk
      have hz : (⟨singleSector m n u0.1 k, h1_sec k⟩ : sectorDeltaHalfDomain hm k) = 0 :=
        Subtype.ext (singleSector_apply_ne m hkn u0.1)
      change ‖sectorDeltaHalf hm k ⟨singleSector m n u0.1 k, h1_sec k⟩‖ ^ 2 = 0
      rw [hz, map_zero, norm_zero, zero_pow two_ne_zero]⟩
  have h2_sec (k : ℕ) : (fockDeltaHalf hm ⟨singleSector m n u0.1, h1⟩) k ∈ sectorDeltaHalfDomain hm k := by
    by_cases hkn : k = n
    · subst hkn; change sectorDeltaHalf hm k ⟨singleSector m k u0.1 k, h1_sec k⟩ ∈ sectorDeltaHalfDomain hm k
      have heq : (⟨singleSector m k u0.1 k, h1_sec k⟩ : sectorDeltaHalfDomain hm k) = u0 :=
        Subtype.ext (singleSector_apply_same m k u0.1)
      rw [heq]; exact hu02
    · change sectorDeltaHalf hm k ⟨singleSector m n u0.1 k, h1_sec k⟩ ∈ sectorDeltaHalfDomain hm k
      have hz : (⟨singleSector m n u0.1 k, h1_sec k⟩ : sectorDeltaHalfDomain hm k) = 0 :=
        Subtype.ext (singleSector_apply_ne m hkn u0.1)
      rw [hz, map_zero]; exact (sectorDeltaHalfDomain hm k).zero_mem
  have h2 : fockDeltaHalf hm ⟨singleSector m n u0.1, h1⟩ ∈ fockDeltaHalfDomain hm :=
    ⟨h2_sec, summable_of_ne_finset_zero (s := {n}) fun k hk => by
      have hkn : k ≠ n := Finset.notMem_singleton.mp hk
      have hz1 : (⟨singleSector m n u0.1 k, h1_sec k⟩ : sectorDeltaHalfDomain hm k) = 0 :=
        Subtype.ext (singleSector_apply_ne m hkn u0.1)
      have hz2 : (⟨(fockDeltaHalf hm ⟨singleSector m n u0.1, h1⟩) k, h2_sec k⟩ : sectorDeltaHalfDomain hm k) = 0 :=
        Subtype.ext (by change sectorDeltaHalf hm k _ = 0; rw [hz1, map_zero])
      change ‖sectorDeltaHalf hm k _‖ ^ 2 = 0; rw [hz2, map_zero, norm_zero, zero_pow two_ne_zero]⟩
  exact ⟨⟨singleSector m n u0.1, h1⟩, h2, rfl⟩

private lemma sectorDeltaHalf_re_inner_eq_zero_imp {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : sectorDeltaHalfDomain hm n) (h0 : (⟪f.1, sectorDeltaHalf hm n f⟫_ℂ).re = 0) :
    f.1 = 0 := by
  have hterm : (⟪f.1, sectorDeltaHalf hm n f⟫_ℂ).re =
      ∫ ξ : E3N n, fockWeight n ξ * ‖rapidityFourierN hm n f.1.1 ξ‖ ^ 2 := by
    rw [← sectorWeightOp_symm hm n (fockWeight n) (fockWeight_permE3N n) f f, sectorWeightOp_inner]
    have hint : Integrable (fun ξ : E3N n =>
        (fockWeight n ξ : ℂ) * star (rapidityFourierN hm n f.1.1 ξ) * rapidityFourierN hm n f.1.1 ξ) volume :=
      (L2.integrable_inner (𝕜 := ℂ) (rapidityFourierN hm n (sectorDeltaHalf hm n f).1)
        (rapidityFourierN hm n f.1.1)).congr (by
        filter_upwards [rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) f] with ξ hξ
        rw [hξ, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def]; ring)
    change Complex.reCLM (∫ ξ, _) = _
    rw [← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    change ((fockWeight n ξ : ℂ) * star (rapidityFourierN hm n f.1.1 ξ) * rapidityFourierN hm n f.1.1 ξ).re = _
    rw [mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [hterm] at h0
  have hint_n : Integrable (fun ξ : E3N n => fockWeight n ξ * ‖rapidityFourierN hm n f.1.1 ξ‖ ^ 2) volume := by
    refine (Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) (rapidityFourierN hm n f.1.1)
      (rapidityFourierN hm n (sectorDeltaHalf hm n f).1))).congr ?_
    filter_upwards [rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) f] with ξ hξ
    change (⟪rapidityFourierN hm n f.1.1 ξ, rapidityFourierN hm n (sectorDeltaHalf hm n f).1 ξ⟫_ℂ).re = _
    rw [hξ, RCLike.inner_apply, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm (rapidityFourierN hm n f.1.1 ξ), ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hae := (integral_eq_zero_iff_of_nonneg (fun ξ => by have := fockWeight_pos n ξ; positivity) hint_n).mp h0
  refine Subtype.ext ((rapidityFourierN hm n).injective (by rw [ZeroMemClass.coe_zero, map_zero]; exact Lp.ext (by
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure (E3N n))] with ξ h1 h2
    have hsq : ‖rapidityFourierN hm n f.1.1 ξ‖ ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left (fockWeight_pos n _).ne'
    exact (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)).trans h2.symm)))

private lemma fockDeltaHalf_strictPos {m : ℝ} (hm : 0 < m)
    (u : fockDeltaHalfDomain hm) (hu0 : (⟪u.1, fockDeltaHalf hm u⟫_ℂ).re = 0) : u.1 = 0 := by
  have hsum : Summable fun n : ℕ => ⟪u.1 n, (fockDeltaHalf hm u) n⟫_ℂ := Summable.of_norm (by
    refine ((bosonicFockHilbert_summable_norm_sq m u.1).add
      (bosonicFockHilbert_summable_norm_sq m (fockDeltaHalf hm u))).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (u.1 n) ((fockDeltaHalf hm u) n)
    nlinarith [sq_nonneg (‖u.1 n‖ - ‖(fockDeltaHalf hm u) n‖)])
  rw [lp.inner_eq_tsum (𝕜 := ℂ) u.1 (fockDeltaHalf hm u), Complex.re_tsum hsum] at hu0
  have hterm_nn (n : ℕ) : 0 ≤ (⟪u.1 n, (fockDeltaHalf hm u) n⟫_ℂ).re :=
    sectorWeightOp_nonneg hm n (fockWeight n) (fockWeight_pos n) (fockWeight_permE3N n) ⟨u.1 n, u.2.1 n⟩
  have hre_sum : Summable fun n : ℕ => (⟪u.1 n, (fockDeltaHalf hm u) n⟫_ℂ).re := Complex.reCLM.summable hsum
  refine lp.ext (funext fun n => ?_)
  have hn0 : (⟪u.1 n, sectorDeltaHalf hm n ⟨u.1 n, u.2.1 n⟩⟫_ℂ).re = 0 := by
    by_contra hne
    have hpos : 0 < (⟪u.1 n, (fockDeltaHalf hm u) n⟫_ℂ).re := lt_of_le_of_ne (hterm_nn n) (Ne.symm hne)
    have hle : (⟪u.1 n, (fockDeltaHalf hm u) n⟫_ℂ).re ≤ ∑' k : ℕ, (⟪u.1 k, (fockDeltaHalf hm u) k⟫_ℂ).re :=
      hre_sum.le_tsum n fun k _ => hterm_nn k
    linarith
  exact sectorDeltaHalf_re_inner_eq_zero_imp hm n ⟨u.1 n, u.2.1 n⟩ hn0

private lemma tendsto_integral_ball_indicator_sub {n : ℕ}
    (g : Lp ℂ 2 (volume : Measure (E3N n))) :
    Tendsto (fun r : ℕ => ∫ ξ : E3N n, ‖(Metric.closedBall (0 : E3N n) r).indicator g ξ - g ξ‖ ^ 2)
      atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∫ _ : E3N n, (0 : ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence (fun ξ => ‖g ξ‖ ^ 2)
    (fun r => (((Lp.aestronglyMeasurable g).indicator measurableSet_closedBall).sub (Lp.aestronglyMeasurable g)).norm.pow 2)
    (Lp.memLp g).norm.integrable_sq
    (fun r => ae_of_all _ fun ξ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hS : ξ ∈ Metric.closedBall (0 : E3N n) r
      · rw [Set.indicator_of_mem hS, sub_self, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [Set.indicator_of_notMem hS, zero_sub, norm_neg])
    (ae_of_all _ fun ξ => tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖ξ‖) fun r hr => by
      rw [Set.indicator_of_mem (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hr))),
        sub_self, norm_zero, zero_pow two_ne_zero])

private lemma sector_ball_trunc_tendsto_val {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : SectorLp (onShellMeasure m) true n) :
    Tendsto (fun r : ℕ => (exists_sector_ball_trunc hm n r f).choose.1) atTop (𝓝 f) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hsq : Tendsto (fun r : ℕ => ‖(exists_sector_ball_trunc hm n r f).choose.1 - f‖ ^ 2) atTop (𝓝 0) := by
    have heq (r : ℕ) : ‖(exists_sector_ball_trunc hm n r f).choose.1 - f‖ ^ 2 =
        ∫ ξ : E3N n, ‖(Metric.closedBall (0 : E3N n) r).indicator
          (rapidityFourierN hm n f.1) ξ - rapidityFourierN hm n f.1 ξ‖ ^ 2 := by
      change ‖((exists_sector_ball_trunc hm n r f).choose.1.1 - f.1)‖ ^ 2 = _
      rw [← (rapidityFourierN hm n).norm_map, map_sub, lp_norm_sq_eq_integral']
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (rapidityFourierN hm n (exists_sector_ball_trunc hm n r f).choose.1.1)
          (rapidityFourierN hm n f.1), (exists_sector_ball_trunc hm n r f).choose_spec.2] with ξ hs htr
      rw [hs, Pi.sub_apply, htr]
    simp_rw [heq]; exact tendsto_integral_ball_indicator_sub (rapidityFourierN hm n f.1)
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.continuousAt.tendsto.comp hsq

private lemma sector_ball_trunc_tendsto_delta {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : sectorDeltaHalfDomain hm n) :
    Tendsto (fun r : ℕ => sectorDeltaHalf hm n (exists_sector_ball_trunc hm n r f.1).choose) atTop
      (𝓝 (sectorDeltaHalf hm n f)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hsq : Tendsto (fun r : ℕ => ‖sectorDeltaHalf hm n (exists_sector_ball_trunc hm n r f.1).choose - sectorDeltaHalf hm n f‖ ^ 2) atTop (𝓝 0) := by
    have heq (r : ℕ) : ‖sectorDeltaHalf hm n (exists_sector_ball_trunc hm n r f.1).choose - sectorDeltaHalf hm n f‖ ^ 2 =
        ∫ ξ : E3N n, ‖(Metric.closedBall (0 : E3N n) r).indicator
          (rapidityFourierN hm n (sectorDeltaHalf hm n f).1) ξ - rapidityFourierN hm n (sectorDeltaHalf hm n f).1 ξ‖ ^ 2 := by
      change ‖(sectorDeltaHalf hm n _).1 - (sectorDeltaHalf hm n f).1‖ ^ 2 = _
      rw [← (rapidityFourierN hm n).norm_map, map_sub, lp_norm_sq_eq_integral']
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (rapidityFourierN hm n (sectorDeltaHalf hm n (exists_sector_ball_trunc hm n r f.1).choose).1)
          (rapidityFourierN hm n (sectorDeltaHalf hm n f).1),
        rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) (exists_sector_ball_trunc hm n r f.1).choose,
        rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) f,
        (exists_sector_ball_trunc hm n r f.1).choose_spec.2] with ξ hs h1 h2 htr
      rw [hs, Pi.sub_apply, h1, htr, h2]
      by_cases hS : ξ ∈ Metric.closedBall (0 : E3N n) r
      · rw [Set.indicator_of_mem hS, Set.indicator_of_mem hS, h2]
      · rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hS, mul_zero]
    simp_rw [heq]; exact tendsto_integral_ball_indicator_sub (rapidityFourierN hm n (sectorDeltaHalf hm n f).1)
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.continuousAt.tendsto.comp hsq

private lemma inner_eq_of_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v : ℕ → E} {a b c d : E}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (heq : ∀ r, ⟪u r, c⟫_ℂ = ⟪v r, d⟫_ℂ) : ⟪a, c⟫_ℂ = ⟪b, d⟫_ℂ :=
  tendsto_nhds_unique ((continuous_id.inner continuous_const).continuousAt.tendsto.comp hu)
    (((continuous_id.inner continuous_const).continuousAt.tendsto.comp hv).congr fun r => (heq r).symm)

private lemma fockDeltaHalf_single_dom2_inner {m : ℝ} (hm : 0 < m) (n r : ℕ)
    (f : SectorLp (onShellMeasure m) true n) (χ : BosonicFockHilbert m)
    {u : fockDeltaHalfDomain hm}
    (hueq : u.1 = singleSector m n (exists_sector_ball_trunc hm n r f).choose.1) :
    ⟪fockDeltaHalf hm u, χ⟫_ℂ =
      ⟪sectorDeltaHalf hm n (exists_sector_ball_trunc hm n r f).choose, χ n⟫_ℂ := by
  rw [lp.inner_eq_tsum (𝕜 := ℂ) (fockDeltaHalf hm u) χ, tsum_eq_single n fun k hk => ?_]
  · exact congr_arg (fun x => ⟪x, χ n⟫_ℂ) ((fockDeltaHalf_apply hm u n).trans
      (congr_arg (sectorDeltaHalf hm n) (Subtype.ext ((congr_arg (fun z : BosonicFockHilbert m => z n) hueq).trans
        (singleSector_apply_same m n _)))))
  · have hzk : (⟨u.1 k, u.2.1 k⟩ : sectorDeltaHalfDomain hm k) = 0 :=
      Subtype.ext ((congr_arg (fun z : BosonicFockHilbert m => z k) hueq).trans
        (singleSector_apply_ne m hk _))
    have h0k : (fockDeltaHalf hm u) k = 0 :=
      (fockDeltaHalf_apply hm u k).trans ((congr_arg (sectorDeltaHalf hm k) hzk).trans (map_zero _))
    rw [h0k, inner_zero_left]

private lemma fockDeltaHalf_sa_on_dom2 {m : ℝ} (hm : 0 < m) {χ η : BosonicFockHilbert m}
    (hadj : ∀ u : fockDeltaHalfDomain hm, fockDeltaHalf hm u ∈ fockDeltaHalfDomain hm →
      ⟪fockDeltaHalf hm u, χ⟫_ℂ = ⟪u.1, η⟫_ℂ) :
    ∃ hχ : χ ∈ fockDeltaHalfDomain hm, fockDeltaHalf hm ⟨χ, hχ⟩ = η := by
  refine fockDeltaHalf_selfAdjoint hm fun Φ => ?_
  have hsec (n : ℕ) : ⟪(fockDeltaHalf hm Φ) n, χ n⟫_ℂ = ⟪Φ.1 n, η n⟫_ℂ := by
    have hterm (r : ℕ) : ⟪sectorDeltaHalf hm n (exists_sector_ball_trunc hm n r (Φ.1 n)).choose, χ n⟫_ℂ =
        ⟪(exists_sector_ball_trunc hm n r (Φ.1 n)).choose.1, η n⟫_ℂ := by
      obtain ⟨u, hu2, hueq⟩ := fock_single_dom2 hm n r (Φ.1 n)
      exact (fockDeltaHalf_single_dom2_inner hm n r (Φ.1 n) χ hueq).symm.trans
        ((hadj u hu2).trans ((congr_arg (fun z => ⟪z, η⟫_ℂ) hueq).trans (inner_singleSector_left m n _ η)))
    rw [fockDeltaHalf_apply hm Φ n]
    exact inner_eq_of_tendsto (sector_ball_trunc_tendsto_delta hm n ⟨Φ.1 n, Φ.2.1 n⟩)
      (sector_ball_trunc_tendsto_val hm n (Φ.1 n)) hterm
  rw [lp.inner_eq_tsum (𝕜 := ℂ) (fockDeltaHalf hm Φ) χ, lp.inner_eq_tsum (𝕜 := ℂ) Φ.1 η]
  exact tsum_congr hsec

private lemma fockDeltaHalf_dom2_dense {m : ℝ} (hm : 0 < m) {v : BosonicFockHilbert m}
    (hv : ∀ u : fockDeltaHalfDomain hm, fockDeltaHalf hm u ∈ fockDeltaHalfDomain hm → ⟪u.1, v⟫_ℂ = 0) :
    v = 0 := by
  refine lp.ext (funext fun n => ?_)
  have hlim : Tendsto (fun r : ℕ => ‖(exists_sector_ball_trunc hm n r (v n)).choose.1‖ ^ 2) atTop (𝓝 (‖v n‖ ^ 2)) := by
    have heq (r : ℕ) : ‖(exists_sector_ball_trunc hm n r (v n)).choose.1‖ ^ 2 =
        ∫ ξ : E3N n, ‖(Metric.closedBall (0 : E3N n) r).indicator (rapidityFourierN hm n (v n).1) ξ‖ ^ 2 := by
      change ‖(exists_sector_ball_trunc hm n r (v n)).choose.1.1‖ ^ 2 = _
      rw [← (rapidityFourierN hm n).norm_map, lp_norm_sq_eq_integral']
      refine integral_congr_ae ?_; filter_upwards [(exists_sector_ball_trunc hm n r (v n)).choose_spec.2] with ξ hξ; rw [hξ]
    simp_rw [heq]; change Tendsto _ _ (𝓝 (‖(v n).1‖ ^ 2))
    rw [← (rapidityFourierN hm n).norm_map, lp_norm_sq_eq_integral']
    refine tendsto_integral_of_dominated_convergence (fun ξ => ‖rapidityFourierN hm n (v n).1 ξ‖ ^ 2)
      (fun r => ((Lp.aestronglyMeasurable _).indicator measurableSet_closedBall).norm.pow 2)
      (Lp.memLp _).norm.integrable_sq
      (fun r => ae_of_all _ fun ξ => by by_cases hS : ξ ∈ Metric.closedBall (0 : E3N n) r <;> simp [hS])
      (ae_of_all _ fun ξ => tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖ξ‖) fun r hr => by
        rw [Set.indicator_of_mem (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hr)))])
  have hzero_r (r : ℕ) : ‖(exists_sector_ball_trunc hm n r (v n)).choose.1‖ ^ 2 = 0 := by
    obtain ⟨u, hu2, hueq⟩ := fock_single_dom2 hm n r (v n)
    have h0 : ⟪(exists_sector_ball_trunc hm n r (v n)).choose.1, v n⟫_ℂ = 0 := by
      have := hv u hu2; rwa [hueq, inner_singleSector_left] at this
    have heq : ⟪(exists_sector_ball_trunc hm n r (v n)).choose.1, (exists_sector_ball_trunc hm n r (v n)).choose.1⟫_ℂ =
        ⟪(exists_sector_ball_trunc hm n r (v n)).choose.1, v n⟫_ℂ := by
      change ⟪(exists_sector_ball_trunc hm n r (v n)).choose.1.1, (exists_sector_ball_trunc hm n r (v n)).choose.1.1⟫_ℂ =
        ⟪(exists_sector_ball_trunc hm n r (v n)).choose.1.1, (v n).1⟫_ℂ
      rw [← (rapidityFourierN hm n).inner_map_map, ← (rapidityFourierN hm n).inner_map_map, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(exists_sector_ball_trunc hm n r (v n)).choose_spec.2] with ξ hξ
      rw [hξ, RCLike.inner_apply, RCLike.inner_apply]
      by_cases hS : ξ ∈ Metric.closedBall (0 : E3N n) r <;> simp [hS]
    rw [h0, inner_self_eq_norm_sq_to_K] at heq
    exact Complex.ofReal_eq_zero.mp (by simpa [Complex.coe_algebraMap, Complex.ofReal_pow] using heq)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr fun r => (hzero_r r).symm)))

private lemma sectorDeltaRes_comm_delta {m : ℝ} (hm : 0 < m) (n : ℕ) (s : ℝ) (hs : 0 < s)
    (f : sectorDeltaHalfDomain hm n) (hf2 : sectorDeltaHalf hm n f ∈ sectorDeltaHalfDomain hm n)
    (h1 : sectorDeltaRes hm n s hs f.1 ∈ sectorDeltaHalfDomain hm n)
    (h2 : sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f.1, h1⟩ ∈ sectorDeltaHalfDomain hm n) :
    sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f.1, h1⟩, h2⟩ =
      sectorDeltaRes hm n s hs (sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n f, hf2⟩) := by
  refine Subtype.ext ((rapidityFourierN hm n).injective (Lp.ext ?_))
  filter_upwards [rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, h2⟩,
    rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, h1⟩,
    rapidityFourierN_sectorDeltaRes hm n s hs f.1,
    rapidityFourierN_sectorDeltaRes hm n s hs (sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n f, hf2⟩),
    rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, hf2⟩,
    rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) f] with ξ ha hb hc hd he hf
  rw [ha, hb, hc, hd, he, hf]; ring

/-- **Uniqueness of the Full Fock-Space Polar Decomposition `S = J · Δ^{1/2}`:**
Any antiunitary `J'` and positive self-adjoint `D` on `dom(Δ^{1/2})` satisfying
`J' (D Φ) = J (Δ^{1/2} Φ)` for all `Φ ∈ dom(Δ^{1/2})` must satisfy `D = Δ^{1/2}` and `J' = J`. -/
theorem fock_polar_decomposition_unique {m : ℝ} (hm : 0 < m)
    (J' : BosonicFockHilbert m ≃ₗᵢ⋆[ℂ] BosonicFockHilbert m)
    (D : fockDeltaHalfDomain hm →ₗ[ℂ] BosonicFockHilbert m)
    (hD_symm : ∀ Φ Ψ : fockDeltaHalfDomain hm, ⟪D Φ, Ψ.1⟫_ℂ = ⟪Φ.1, D Ψ⟫_ℂ)
    (hD_pos : ∀ Φ : fockDeltaHalfDomain hm, 0 ≤ (⟪Φ.1, D Φ⟫_ℂ).re ∧ (⟪Φ.1, D Φ⟫_ℂ).im = 0)
    (hD_sa : ∀ {χ η : BosonicFockHilbert m},
      (∀ Φ : fockDeltaHalfDomain hm, ⟪D Φ, χ⟫_ℂ = ⟪Φ.1, η⟫_ℂ) →
      ∃ hχ : χ ∈ fockDeltaHalfDomain hm, D ⟨χ, hχ⟩ = η)
    (hpol : ∀ Φ : fockDeltaHalfDomain hm, J' (D Φ) = wedgeConjFock hm (fockDeltaHalf hm Φ)) :
    (∀ Φ : fockDeltaHalfDomain hm, D Φ = fockDeltaHalf hm Φ) ∧
      (∀ Ψ : BosonicFockHilbert m, J' Ψ = wedgeConjFock hm Ψ) := by
  refine antilinear_polar_decomposition_unique (fockDeltaHalf hm) D (wedgeConjFock hm) J'
    (fockDeltaHalf_symm hm)
    (fun u => ⟨fockDeltaHalf_nonneg hm u, by
      have h := (fockDeltaHalf_symm hm u u).symm.trans (inner_conj_symm (fockDeltaHalf hm u) u.1).symm
      have him := congr_arg Complex.im h; simp only [Complex.conj_im] at him; linarith⟩)
    (fockDeltaHalf_strictPos hm) (fun hadj => fockDeltaHalf_sa_on_dom2 hm hadj)
    hD_symm hD_pos hD_sa hpol
    (fockDeltaRes hm)
    (fun s hs Φ Ψ => by
      rw [lp.inner_eq_tsum (𝕜 := ℂ) (fockDeltaRes hm s hs Φ) Ψ,
        lp.inner_eq_tsum (𝕜 := ℂ) Φ (fockDeltaRes hm s hs Ψ)]
      exact tsum_congr fun n => sectorWeightOp_symm hm n (resWeight n s) (resWeight_perm n s)
        ⟨Φ n, mem_sectorWeightDomain_res hm n s hs (Φ n)⟩ ⟨Ψ n, mem_sectorWeightDomain_res hm n s hs (Ψ n)⟩)
    (fockDeltaRes_inv hm)
    (fun s hs u hu2 h1 h2 =>
      lp.ext (funext fun n => sectorDeltaRes_comm_delta hm n s hs ⟨u.1 n, u.2.1 n⟩ (hu2.1 n) (h1.1 n) (h2.1 n)))
    (fockDeltaHalf_balakrishnan hm)
    (fun v hv => fockDeltaHalf_dom2_dense hm hv)
    (fun v hv => by
      obtain ⟨hmem, hδ0⟩ := fockDeltaHalf_selfAdjoint hm (y := v) (z := 0) (fun Φ => by rw [hv Φ, inner_zero_right])
      exact congr_arg Subtype.val (fockDeltaHalf_injective hm (hδ0.trans (map_zero (fockDeltaHalf hm)).symm)))

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
