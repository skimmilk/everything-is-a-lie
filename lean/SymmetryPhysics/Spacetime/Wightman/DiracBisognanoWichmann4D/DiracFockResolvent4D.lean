/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracFockModular4D

/-!
# Spectral Resolvent `(Δ + s² I)⁻¹`, Core Property & Strict Positivity on `FermionicFockHilbert m`

Constructs the sector and full-Fock spectral resolvent `diracFockResolvent hm s hs = (Δ + s² I)⁻¹`
on `FermionicFockHilbert m`, establishes symmetry, exact resolvent inversion
`(Δ + s² I) R_s = I`, commutation with `Δ`, strict positivity of `Δ^{1/2}`, and the core property
of `dom(Δ)` for `Δ^{1/2}`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Sector & Fock Spectral Resolvent `(Δ + s² I)⁻¹` -/

def diracSectorResolvent {m : ℝ} (hm : 0 < m) (n : ℕ) (s : ℝ) (hs : 0 < s)
    (f : SectorLp (diracModeMeasure m) false n) : SectorLp (diracModeMeasure m) false n :=
  have hmem : f ∈ diracSectorWeightDomain hm n (fun ξ => (fockWeight n ξ ^ 2 + s ^ 2)⁻¹) := fun bs =>
    ((Lp.memLp (diracRapidityFourierN hm n f.1 bs)).norm.const_mul (s ^ 2)⁻¹).mono'
      ((Complex.continuous_ofReal.comp ((((continuous_fockWeight n).pow 2).add continuous_const).inv₀
        fun ξ => ne_of_gt (add_pos (sq_pos_of_pos (fockWeight_pos n ξ)) (sq_pos_of_pos hs)))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _))
      (ae_of_all _ fun ξ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := fockWeight_pos n ξ; positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact inv_anti₀ (sq_pos_of_pos hs) (le_add_of_nonneg_left (sq_nonneg _)))
  diracSectorWeightOp hm n (fun ξ => (fockWeight n ξ ^ 2 + s ^ 2)⁻¹)
    (fun σ ξ => by rw [fockWeight_permE3N]) ⟨f, hmem⟩

lemma diracRapidityFourierN_sectorResolvent {m : ℝ} (hm : 0 < m) (n : ℕ) (s : ℝ) (hs : 0 < s)
    (f : SectorLp (diracModeMeasure m) false n) (bs : Fin n → Bool × Fin 2) :
    (diracRapidityFourierN hm n (diracSectorResolvent hm n s hs f).1 bs : E3N n → ℂ) =ᵐ[volume]
      fun ξ => (((fockWeight n ξ ^ 2 + s ^ 2)⁻¹ : ℝ) : ℂ) * diracRapidityFourierN hm n f.1 bs ξ :=
  diracRapidityFourierN_sectorWeightOp hm n (fun ξ => (fockWeight n ξ ^ 2 + s ^ 2)⁻¹)
    (fun σ ξ => by rw [fockWeight_permE3N]) _ bs

private lemma norm_diracSectorResolvent_le {m : ℝ} (hm : 0 < m) (n : ℕ) (s : ℝ) (hs : 0 < s)
    (f : SectorLp (diracModeMeasure m) false n) :
    ‖diracSectorResolvent hm n s hs f‖ ≤ (s ^ 2)⁻¹ * ‖f‖ := by
  have hsq : ‖(diracSectorResolvent hm n s hs f).1‖ ^ 2 ≤ ((s ^ 2)⁻¹ * ‖f.1‖) ^ 2 := by
    rw [← (diracRapidityFourierN hm n).norm_map, ← (diracRapidityFourierN hm n).norm_map,
      PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun bs _ => ?_
    rw [lp_norm_sq_eq_integral', lp_norm_sq_eq_integral', ← integral_const_mul]
    refine integral_mono_ae (Lp.memLp _).norm.integrable_sq ((Lp.memLp _).norm.integrable_sq.const_mul _) ?_
    filter_upwards [diracRapidityFourierN_sectorResolvent hm n s hs f bs] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := fockWeight_pos n ξ; positivity), mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by have := fockWeight_pos n ξ; positivity) ?_ 2) (sq_nonneg _)
    exact inv_anti₀ (sq_pos_of_pos hs) (le_add_of_nonneg_left (sq_nonneg _))
  change ‖(diracSectorResolvent hm n s hs f).1‖ ≤ (s ^ 2)⁻¹ * ‖f.1‖
  nlinarith [norm_nonneg (diracSectorResolvent hm n s hs f).1,
    mul_nonneg (by positivity : (0 : ℝ) ≤ (s ^ 2)⁻¹) (norm_nonneg f.1)]

def diracFockResolvent {m : ℝ} (hm : 0 < m) (s : ℝ) (hs : 0 < s)
    (Ψ : FermionicFockHilbert m) : FermionicFockHilbert m :=
  ⟨fun n => diracSectorResolvent hm n s hs (Ψ n), memℓp_gen (by
    have hsum : Summable fun n : ℕ => ‖diracSectorResolvent hm n s hs (Ψ n)‖ ^ 2 :=
      ((fermionicFockHilbert_summable_norm_sq m Ψ).mul_left (((s ^ 2)⁻¹) ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => by
        have := norm_diracSectorResolvent_le hm n s hs (Ψ n)
        nlinarith [norm_nonneg (diracSectorResolvent hm n s hs (Ψ n)),
          mul_nonneg (by positivity : (0 : ℝ) ≤ (s ^ 2)⁻¹) (norm_nonneg (Ψ n))]
    simpa using hsum)⟩

lemma diracFockResolvent_symm {m : ℝ} (hm : 0 < m) (s : ℝ) (hs : 0 < s)
    (Φ Ψ : FermionicFockHilbert m) :
    ⟪diracFockResolvent hm s hs Φ, Ψ⟫_ℂ = ⟪Φ, diracFockResolvent hm s hs Ψ⟫_ℂ :=
  (lp.inner_eq_tsum (𝕜 := ℂ) (diracFockResolvent hm s hs Φ) Ψ).trans
    ((tsum_congr fun n => diracSectorWeightOp_symm hm n _ _ ⟨Φ n, _⟩ ⟨Ψ n, _⟩).trans
      (lp.inner_eq_tsum (𝕜 := ℂ) Φ (diracFockResolvent hm s hs Ψ)).symm)

/-! ### Section 2: Core Property & Strict Positivity of `Δ^{1/2}` -/

private lemma diracSectorDeltaHalf_trunc {m : ℝ} (hm : 0 < m) (n : ℕ)
    (v : diracSectorDeltaHalfDomain hm n) (R : ℕ) :
    ∃ vR : diracSectorDeltaHalfDomain hm n,
      diracSectorDeltaHalf hm n vR ∈ diracSectorDeltaHalfDomain hm n ∧
      ∀ bs : Fin n → Bool × Fin 2,
        (diracRapidityFourierN hm n vR.1.1 bs : E3N n → ℂ) =ᵐ[volume]
          (Metric.closedBall (0 : E3N n) R).indicator (diracRapidityFourierN hm n v.1.1 bs) := by
  let S : Set (E3N n) := Metric.closedBall 0 R
  have hS_perm (σ : Equiv.Perm (Fin n)) (ξ : E3N n) : permE3N n σ ξ ∈ S ↔ ξ ∈ S := by
    simp [S, Metric.mem_closedBall, dist_zero_right, (permE3N n σ).norm_map]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3N n) R).exists_bound_of_continuousOn (continuous_fockWeight n).continuousOn
  have hmem (bs : Fin n → Bool × Fin 2) : MemLp (S.indicator (diracRapidityFourierN hm n v.1.1 bs)) 2 volume :=
    (Lp.memLp _).indicator measurableSet_closedBall
  let vLp : PiLp 2 (fun _ : Fin n → Bool × Fin 2 => Lp ℂ 2 (volume : Measure (E3N n))) :=
    WithLp.toLp 2 fun bs => (hmem bs).toLp _
  let w0 : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n) := (diracRapidityFourierN hm n).symm vLp
  have hw0_f : diracRapidityFourierN hm n w0 = vLp := LinearIsometryEquiv.apply_symm_apply _ _
  have hw0_sec : w0 ∈ SectorLp (diracModeMeasure m) false n := fun σ => by
    apply (diracRapidityFourierN hm n).injective; rw [map_smul, hw0_f]
    ext bs : 1; apply Lp.ext
    filter_upwards [diracRapidityFourierN_perm hm n σ w0 bs,
      (permE3N n σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp (hmem (bs ∘ σ)).coeFn_toLp,
      Lp.coeFn_smul (permSign false σ) (vLp bs), (hmem bs).coeFn_toLp,
      diracRapidityFourierN_perm hm n σ v.1.1 bs,
      Lp.ext_iff.mp (congr_arg (fun g => diracRapidityFourierN hm n g bs) (v.1.2 σ)),
      Lp.coeFn_smul (permSign false σ) (diracRapidityFourierN hm n v.1.1 bs)] with ξ h1 h2 h3 h4 hv1 hv2 hv3
    simp only [Function.comp_apply] at h2
    rw [PiLp.smul_apply, h1, hw0_f, show vLp (bs ∘ σ) (permE3N n σ ξ) = _ from h2, h3, Pi.smul_apply,
      show vLp bs ξ = _ from h4]
    by_cases hξ : ξ ∈ S
    · rw [Set.indicator_of_mem ((hS_perm σ ξ).mpr hξ), Set.indicator_of_mem hξ, ← hv1, hv2, map_smul, PiLp.smul_apply, hv3, Pi.smul_apply]
    · rw [Set.indicator_of_notMem (mt (hS_perm σ ξ).mp hξ), Set.indicator_of_notMem hξ, smul_zero]
  let wSec : SectorLp (diracModeMeasure m) false n := ⟨w0, hw0_sec⟩
  have hw1 : wSec ∈ diracSectorDeltaHalfDomain hm n := fun bs => by
    change MemLp (fun ξ => (fockWeight n ξ : ℂ) * diracRapidityFourierN hm n w0 bs ξ) 2 volume
    rw [hw0_f]
    exact ((Lp.memLp (vLp bs)).norm.const_mul C).mono'
      ((Complex.continuous_ofReal.comp (continuous_fockWeight n)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      ((hmem bs).coeFn_toLp.mono fun ξ hξ => by
        by_cases hξS : ξ ∈ S
        · rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (hC ξ hξS) (norm_nonneg _)
        · rw [show vLp bs ξ = _ from hξ, Set.indicator_of_notMem hξS, mul_zero, norm_zero, mul_zero])
  have hw2 : diracSectorDeltaHalf hm n ⟨wSec, hw1⟩ ∈ diracSectorDeltaHalfDomain hm n := fun bs =>
    ((Lp.memLp (vLp bs)).norm.const_mul (C ^ 2)).mono'
      ((Complex.continuous_ofReal.comp (continuous_fockWeight n)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (by
        filter_upwards [diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨wSec, hw1⟩ bs,
          (hmem bs).coeFn_toLp] with ξ hδ hξ
        rw [hδ, hw0_f]
        by_cases hξS : ξ ∈ S
        · rw [norm_mul, norm_mul, Complex.norm_real, ← mul_assoc, ← sq]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC ξ hξS) 2) (norm_nonneg _)
        · rw [show vLp bs ξ = _ from hξ, Set.indicator_of_notMem hξS, mul_zero, mul_zero, norm_zero, mul_zero])
  exact ⟨⟨wSec, hw1⟩, hw2, fun bs => by rw [hw0_f]; exact (hmem bs).coeFn_toLp⟩

private lemma indicator_closedBall_tendsto {n : ℕ} {g : E3N n → ℂ} (hg : Integrable g volume) :
    Tendsto (fun R : ℕ => ∫ ξ : E3N n, (Metric.closedBall (0 : E3N n) R).indicator g ξ) atTop (𝓝 (∫ ξ : E3N n, g ξ)) :=
  tendsto_integral_of_dominated_convergence (fun ξ => ‖g ξ‖)
    (fun _ => hg.aestronglyMeasurable.indicator measurableSet_closedBall) hg.norm
    (fun R => ae_of_all _ fun ξ => by
      by_cases hS : ξ ∈ Metric.closedBall (0 : E3N n) R
      · rw [Set.indicator_of_mem hS]
      · rw [Set.indicator_of_notMem hS, norm_zero]; exact norm_nonneg _)
    (ae_of_all _ fun ξ => tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖ξ‖) fun R hR =>
      Set.indicator_of_mem (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hR))) _)

private lemma diracSectorDeltaHalf_trunc_tendsto_left {m : ℝ} (hm : 0 < m) (n : ℕ)
    (v : diracSectorDeltaHalfDomain hm n) (vR : ℕ → diracSectorDeltaHalfDomain hm n)
    (hvRae : ∀ R bs, (diracRapidityFourierN hm n (vR R).1.1 bs : E3N n → ℂ) =ᵐ[volume]
      (Metric.closedBall (0 : E3N n) R).indicator (diracRapidityFourierN hm n v.1.1 bs))
    (χn : SectorLp (diracModeMeasure m) false n) :
    Tendsto (fun R : ℕ => ⟪diracSectorDeltaHalf hm n (vR R), χn⟫_ℂ) atTop (𝓝 ⟪diracSectorDeltaHalf hm n v, χn⟫_ℂ) := by
  have hrew (R : ℕ) : ⟪diracSectorDeltaHalf hm n (vR R), χn⟫_ℂ =
      ∑ bs : Fin n → Bool × Fin 2, ∫ ξ : E3N n, (Metric.closedBall (0 : E3N n) R).indicator
        (fun ξ => ⟪diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs ξ, diracRapidityFourierN hm n χn.1 bs ξ⟫_ℂ) ξ := by
    change ⟪(diracSectorDeltaHalf hm n (vR R)).1, χn.1⟫_ℂ = _
    rw [← (diracRapidityFourierN hm n).inner_map_map, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun bs _ => ?_; rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) (vR R) bs,
      diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v bs, hvRae R bs] with ξ h1 h2 h3
    rw [h1, h3]; by_cases hS : ξ ∈ Metric.closedBall (0 : E3N n) R
    · rw [Set.indicator_of_mem hS, Set.indicator_of_mem hS, h2]
    · rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hS, mul_zero, inner_zero_left]
  have hlim_rhs : ⟪diracSectorDeltaHalf hm n v, χn⟫_ℂ =
      ∑ bs : Fin n → Bool × Fin 2, ∫ ξ : E3N n,
        ⟪diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs ξ, diracRapidityFourierN hm n χn.1 bs ξ⟫_ℂ := by
    change ⟪(diracSectorDeltaHalf hm n v).1, χn.1⟫_ℂ = _
    rw [← (diracRapidityFourierN hm n).inner_map_map, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun bs _ => L2.inner_def _ _
  simp_rw [hrew]; rw [hlim_rhs]
  exact tendsto_finsetSum Finset.univ fun bs _ => indicator_closedBall_tendsto
    (L2.integrable_inner (𝕜 := ℂ) (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs)
      (diracRapidityFourierN hm n χn.1 bs))

private lemma diracSectorDeltaHalf_trunc_tendsto_right {m : ℝ} (hm : 0 < m) (n : ℕ)
    (v : diracSectorDeltaHalfDomain hm n) (vR : ℕ → diracSectorDeltaHalfDomain hm n)
    (hvRae : ∀ R bs, (diracRapidityFourierN hm n (vR R).1.1 bs : E3N n → ℂ) =ᵐ[volume]
      (Metric.closedBall (0 : E3N n) R).indicator (diracRapidityFourierN hm n v.1.1 bs))
    (ηn : SectorLp (diracModeMeasure m) false n) :
    Tendsto (fun R : ℕ => ⟪(vR R).1, ηn⟫_ℂ) atTop (𝓝 ⟪v.1, ηn⟫_ℂ) := by
  have hrew (R : ℕ) : ⟪(vR R).1, ηn⟫_ℂ =
      ∑ bs : Fin n → Bool × Fin 2, ∫ ξ : E3N n, (Metric.closedBall (0 : E3N n) R).indicator
        (fun ξ => ⟪diracRapidityFourierN hm n v.1.1 bs ξ, diracRapidityFourierN hm n ηn.1 bs ξ⟫_ℂ) ξ := by
    change ⟪(vR R).1.1, ηn.1⟫_ℂ = _
    rw [← (diracRapidityFourierN hm n).inner_map_map, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun bs _ => ?_; rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hvRae R bs] with ξ h3
    rw [h3]; by_cases hS : ξ ∈ Metric.closedBall (0 : E3N n) R
    · rw [Set.indicator_of_mem hS, Set.indicator_of_mem hS]
    · rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hS, inner_zero_left]
  have hlim_rhs : ⟪v.1, ηn⟫_ℂ =
      ∑ bs : Fin n → Bool × Fin 2, ∫ ξ : E3N n,
        ⟪diracRapidityFourierN hm n v.1.1 bs ξ, diracRapidityFourierN hm n ηn.1 bs ξ⟫_ℂ := by
    change ⟪v.1.1, ηn.1⟫_ℂ = _
    rw [← (diracRapidityFourierN hm n).inner_map_map, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun bs _ => L2.inner_def _ _
  simp_rw [hrew]; rw [hlim_rhs]
  exact tendsto_finsetSum Finset.univ fun bs _ => indicator_closedBall_tendsto
    (L2.integrable_inner (𝕜 := ℂ) (diracRapidityFourierN hm n v.1.1 bs) (diracRapidityFourierN hm n ηn.1 bs))

private lemma diracFockDeltaHalf_core_single {m : ℝ} (hm : 0 < m) {χ η : FermionicFockHilbert m}
    (hadj : ∀ u : diracFockDeltaHalfDomain hm,
      diracFockDeltaHalf hm u ∈ diracFockDeltaHalfDomain hm → ⟪diracFockDeltaHalf hm u, χ⟫_ℂ = ⟪u.1, η⟫_ℂ)
    (n : ℕ) (v : diracSectorDeltaHalfDomain hm n)
    (hv2 : diracSectorDeltaHalf hm n v ∈ diracSectorDeltaHalfDomain hm n) :
    ⟪diracSectorDeltaHalf hm n v, χ n⟫_ℂ = ⟪v.1, η n⟫_ℂ := by
  let Udom : FermionicFockDom m := DFinsupp.single n v.1
  let U : FermionicFockHilbert m := fermionicDomEmbed m Udom
  have hU1 (k : ℕ) : U k ∈ diracSectorDeltaHalfDomain hm k := by
    by_cases hk : k = n
    · subst hk; change Udom k ∈ _; simp only [Udom, DFinsupp.single_eq_same]; exact v.2
    · change Udom k ∈ _; rw [show Udom k = 0 from DFinsupp.single_eq_of_ne hk]; exact (diracSectorDeltaHalfDomain hm k).zero_mem
  have hU1s : Summable fun k : ℕ => ‖diracSectorDeltaHalf hm k ⟨U k, hU1 k⟩‖ ^ 2 :=
    summable_of_ne_finset_zero (s := {n}) fun k hk => by
      have hz : (⟨U k, hU1 k⟩ : diracSectorDeltaHalfDomain hm k) = 0 :=
        Subtype.ext (DFinsupp.single_eq_of_ne (Finset.notMem_singleton.mp hk))
      rw [hz, map_zero, norm_zero, zero_pow two_ne_zero]
  have hU2 (k : ℕ) : diracFockDeltaHalf hm ⟨U, hU1, hU1s⟩ k ∈ diracSectorDeltaHalfDomain hm k := by
    by_cases hk : k = n
    · subst hk
      have heq : (⟨U k, hU1 k⟩ : diracSectorDeltaHalfDomain hm k) = v := Subtype.ext DFinsupp.single_eq_same
      change diracSectorDeltaHalf hm k ⟨U k, hU1 k⟩ ∈ _; rw [heq]; exact hv2
    · have hz : (⟨U k, hU1 k⟩ : diracSectorDeltaHalfDomain hm k) = 0 := Subtype.ext (DFinsupp.single_eq_of_ne hk)
      change diracSectorDeltaHalf hm k ⟨U k, hU1 k⟩ ∈ _; rw [hz, map_zero]; exact (diracSectorDeltaHalfDomain hm k).zero_mem
  have hU2s : Summable fun k : ℕ => ‖diracSectorDeltaHalf hm k ⟨diracFockDeltaHalf hm ⟨U, hU1, hU1s⟩ k, hU2 k⟩‖ ^ 2 :=
    summable_of_ne_finset_zero (s := {n}) fun k hk => by
      have hz1 : (⟨U k, hU1 k⟩ : diracSectorDeltaHalfDomain hm k) = 0 :=
        Subtype.ext (DFinsupp.single_eq_of_ne (Finset.notMem_singleton.mp hk))
      have hz2 : (⟨diracFockDeltaHalf hm ⟨U, hU1, hU1s⟩ k, hU2 k⟩ : diracSectorDeltaHalfDomain hm k) = 0 :=
        Subtype.ext (by change diracSectorDeltaHalf hm k ⟨U k, hU1 k⟩ = 0; rw [hz1, map_zero])
      rw [hz2, map_zero, norm_zero, zero_pow two_ne_zero]
  have hts : (∑' k : ℕ, ⟪diracFockDeltaHalf hm ⟨U, hU1, hU1s⟩ k, χ k⟫_ℂ) = ∑' k : ℕ, ⟪U k, η k⟫_ℂ :=
    (lp.inner_eq_tsum (𝕜 := ℂ) (diracFockDeltaHalf hm ⟨U, hU1, hU1s⟩) χ).symm.trans
      ((hadj ⟨U, hU1, hU1s⟩ ⟨hU2, hU2s⟩).trans (lp.inner_eq_tsum (𝕜 := ℂ) U η))
  have hL : (∑' k : ℕ, ⟪diracFockDeltaHalf hm ⟨U, hU1, hU1s⟩ k, χ k⟫_ℂ) = ⟪diracSectorDeltaHalf hm n v, χ n⟫_ℂ :=
    (tsum_eq_single n fun k hk => by
      have hz : (⟨U k, hU1 k⟩ : diracSectorDeltaHalfDomain hm k) = 0 := Subtype.ext (DFinsupp.single_eq_of_ne hk)
      change ⟪diracSectorDeltaHalf hm k ⟨U k, hU1 k⟩, χ k⟫_ℂ = 0; rw [hz, map_zero, inner_zero_left]).trans
      (congr_arg (fun x => ⟪diracSectorDeltaHalf hm n x, χ n⟫_ℂ) (Subtype.ext DFinsupp.single_eq_same))
  have hR : (∑' k : ℕ, ⟪U k, η k⟫_ℂ) = ⟪v.1, η n⟫_ℂ :=
    (tsum_eq_single n fun k hk => by
      change ⟪Udom k, η k⟫_ℂ = 0; rw [show Udom k = 0 from DFinsupp.single_eq_of_ne hk, inner_zero_left]).trans
      (congr_arg (fun x => ⟪x, η n⟫_ℂ) DFinsupp.single_eq_same)
  exact (hL.symm.trans hts).trans hR

lemma diracFockDeltaHalf_core {m : ℝ} (hm : 0 < m) {χ η : FermionicFockHilbert m}
    (hadj : ∀ u : diracFockDeltaHalfDomain hm,
      diracFockDeltaHalf hm u ∈ diracFockDeltaHalfDomain hm → ⟪diracFockDeltaHalf hm u, χ⟫_ℂ = ⟪u.1, η⟫_ℂ) :
    ∃ hχ : χ ∈ diracFockDeltaHalfDomain hm, diracFockDeltaHalf hm ⟨χ, hχ⟩ = η := by
  refine diracFockDeltaHalf_selfAdjoint hm fun u => ?_
  have hsec (n : ℕ) : ∃ hχn : χ n ∈ diracSectorDeltaHalfDomain hm n,
      diracSectorDeltaHalf hm n ⟨χ n, hχn⟩ = η n := by
    refine diracSectorWeightOp_selfAdjoint hm n (fockWeight n) (continuous_fockWeight n) (fockWeight_permE3N n) fun v => ?_
    choose vR hvR2 hvRae using diracSectorDeltaHalf_trunc hm n v
    exact tendsto_nhds_unique (diracSectorDeltaHalf_trunc_tendsto_left hm n v vR hvRae (χ n))
      ((diracSectorDeltaHalf_trunc_tendsto_right hm n v vR hvRae (η n)).congr fun R =>
        (diracFockDeltaHalf_core_single hm hadj n (vR R) (hvR2 R)).symm)
  exact (lp.inner_eq_tsum (𝕜 := ℂ) (diracFockDeltaHalf hm u) χ).trans
    ((tsum_congr fun n => (diracSectorWeightOp_symm hm n (fockWeight n) (fockWeight_permE3N n) ⟨u.1 n, u.2.1 n⟩ ⟨χ n, (hsec n).1⟩).trans
      (congr_arg (fun x => ⟪u.1 n, x⟫_ℂ) (hsec n).2)).trans (lp.inner_eq_tsum (𝕜 := ℂ) u.1 η).symm)

private lemma diracSectorDeltaHalf_strict {m : ℝ} (hm : 0 < m) (n : ℕ)
    (v : diracSectorDeltaHalfDomain hm n) (hv : (⟪v.1, diracSectorDeltaHalf hm n v⟫_ℂ).re = 0) :
    v.1.1 = 0 := (diracRapidityFourierN hm n).injective (by
  rw [map_zero]; ext bs : 1; apply Lp.ext
  have hre_mul (w : ℝ) (z : ℂ) : (⟪z, (w : ℂ) * z⟫_ℂ).re = w * ‖z‖ ^ 2 := by
    rw [RCLike.inner_apply, show ((w : ℂ) * z) * starRingEnd ℂ z = (w : ℂ) * (z * starRingEnd ℂ z) by ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hre_eq : (⟪v.1, diracSectorDeltaHalf hm n v⟫_ℂ).re =
      ∑ b : Fin n → Bool × Fin 2, ∫ ξ : E3N n, fockWeight n ξ * ‖diracRapidityFourierN hm n v.1.1 b ξ‖ ^ 2 := by
    change (⟪v.1.1, (diracSectorDeltaHalf hm n v).1⟫_ℂ).re = _
    rw [← (diracRapidityFourierN hm n).inner_map_map, PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [L2.inner_def]
    change Complex.reCLM (∫ a, ⟪diracRapidityFourierN hm n v.1.1 b a, diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 b a⟫_ℂ) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v b] with ξ hξ
    change (⟪diracRapidityFourierN hm n v.1.1 b ξ, diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 b ξ⟫_ℂ).re = _
    rw [hξ]; exact hre_mul _ _
  have hint_bs : Integrable (fun ξ : E3N n => fockWeight n ξ * ‖diracRapidityFourierN hm n v.1.1 bs ξ‖ ^ 2) volume := by
    refine (Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) (diracRapidityFourierN hm n v.1.1 bs)
      (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs))).congr ?_
    filter_upwards [diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v bs] with ξ hξ
    change (⟪diracRapidityFourierN hm n v.1.1 bs ξ, diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs ξ⟫_ℂ).re = _
    rw [hξ]; exact hre_mul _ _
  have hbs0 : ∫ ξ : E3N n, fockWeight n ξ * ‖diracRapidityFourierN hm n v.1.1 bs ξ‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => integral_nonneg fun ξ =>
      mul_nonneg (fockWeight_pos n ξ).le (sq_nonneg _)).mp (hre_eq.symm.trans hv) bs (Finset.mem_univ _)
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun ξ => mul_nonneg (fockWeight_pos n ξ).le (sq_nonneg _)) hint_bs).mp hbs0
  filter_upwards [hae0, Lp.coeFn_zero ℂ 2 (volume : Measure (E3N n))] with ξ hξ hz
  change diracRapidityFourierN hm n v.1.1 bs ξ = (0 : Lp ℂ 2 (volume : Measure (E3N n))) ξ
  rw [hz, Pi.zero_apply]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hξ).resolve_left (fockWeight_pos n ξ).ne')))

lemma diracFockDeltaHalf_strict {m : ℝ} (hm : 0 < m)
    (u : diracFockDeltaHalfDomain hm) (hu : (⟪u.1, diracFockDeltaHalf hm u⟫_ℂ).re = 0) :
    u.1 = 0 := by
  have hsum := lp.summable_inner (𝕜 := ℂ) u.1 (diracFockDeltaHalf hm u)
  have hre_sum : Summable fun n : ℕ => (⟪u.1 n, diracSectorDeltaHalf hm n ⟨u.1 n, u.2.1 n⟩⟫_ℂ).re :=
    Complex.reCLM.summable hsum
  have hre_nn (n : ℕ) : 0 ≤ (⟪u.1 n, diracSectorDeltaHalf hm n ⟨u.1 n, u.2.1 n⟩⟫_ℂ).re :=
    diracSectorWeightOp_nonneg hm n (fockWeight n) (fockWeight_pos n) (fockWeight_permE3N n) ⟨u.1 n, u.2.1 n⟩
  have hts : (∑' n : ℕ, (⟪u.1 n, diracSectorDeltaHalf hm n ⟨u.1 n, u.2.1 n⟩⟫_ℂ).re) = 0 := by
    have h1 := congr_arg Complex.re (lp.inner_eq_tsum (𝕜 := ℂ) u.1 (diracFockDeltaHalf hm u))
    rw [hu, Complex.re_tsum hsum] at h1; exact h1.symm
  have hsec0 (n : ℕ) : (u.1 n).1 = 0 :=
    diracSectorDeltaHalf_strict hm n ⟨u.1 n, u.2.1 n⟩
      (le_antisymm ((hre_sum.le_tsum n fun k _ => hre_nn k).trans_eq hts) (hre_nn n))
  exact lp.ext (funext fun n => (Subtype.ext (hsec0 n)).trans
    (congr_fun (lp.coeFn_zero (fun k => SectorLp (diracModeMeasure m) false k) 2) n).symm)

/-! ### Section 3: Resolvent Inversion & Commutation with `Δ` -/

private lemma diracSectorResolvent_inv_dom1 {m : ℝ} (hm : 0 < m) (n : ℕ) (s : ℝ) (hs : 0 < s)
    (f : SectorLp (diracModeMeasure m) false n) :
    ∃ h1 : diracSectorResolvent hm n s hs f ∈ diracSectorDeltaHalfDomain hm n,
      ‖diracSectorDeltaHalf hm n ⟨diracSectorResolvent hm n s hs f, h1⟩‖ ^ 2 ≤ ((2 * s)⁻¹) ^ 2 * ‖f‖ ^ 2 := by
  have hbd1 (ξ : E3N n) : fockWeight n ξ * (fockWeight n ξ ^ 2 + s ^ 2)⁻¹ ≤ (2 * s)⁻¹ := by
    have hw := fockWeight_pos n ξ
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ (by positivity), div_inv_eq_mul]
    nlinarith [sq_nonneg (fockWeight n ξ - s)]
  have h1 : diracSectorResolvent hm n s hs f ∈ diracSectorDeltaHalfDomain hm n := fun bs =>
    ((Lp.memLp (diracRapidityFourierN hm n f.1 bs)).norm.const_mul (2 * s)⁻¹).mono'
      ((Complex.continuous_ofReal.comp (continuous_fockWeight n)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      ((diracRapidityFourierN_sectorResolvent hm n s hs f bs).mono fun ξ hξ => by
        rw [hξ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (fockWeight_pos n ξ).le, Real.norm_of_nonneg (by have := fockWeight_pos n ξ; positivity), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hbd1 ξ) (norm_nonneg _))
  refine ⟨h1, ?_⟩
  change ‖(diracSectorDeltaHalf hm n ⟨_, h1⟩).1‖ ^ 2 ≤ ((2 * s)⁻¹) ^ 2 * ‖f.1‖ ^ 2
  rw [← (diracRapidityFourierN hm n).norm_map, ← (diracRapidityFourierN hm n).norm_map f.1,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun bs _ => ?_
  rw [lp_norm_sq_eq_integral', lp_norm_sq_eq_integral', ← integral_const_mul]
  refine integral_mono_ae (Lp.memLp (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n ⟨_, h1⟩).1 bs)).norm.integrable_sq
    ((Lp.memLp (diracRapidityFourierN hm n f.1 bs)).norm.integrable_sq.const_mul _) ?_
  filter_upwards [diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, h1⟩ bs,
    diracRapidityFourierN_sectorResolvent hm n s hs f bs] with ξ hδ hξ
  rw [hδ, hξ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (fockWeight_pos n ξ).le, Real.norm_of_nonneg (by have := fockWeight_pos n ξ; positivity),
    ← mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by have := fockWeight_pos n ξ; positivity) (hbd1 ξ) 2) (sq_nonneg _)

private lemma diracSectorResolvent_inv_dom2 {m : ℝ} (hm : 0 < m) (n : ℕ) (s : ℝ) (hs : 0 < s)
    (f : SectorLp (diracModeMeasure m) false n)
    (h1 : diracSectorResolvent hm n s hs f ∈ diracSectorDeltaHalfDomain hm n) :
    ∃ h2 : diracSectorDeltaHalf hm n ⟨diracSectorResolvent hm n s hs f, h1⟩ ∈ diracSectorDeltaHalfDomain hm n,
      ‖diracSectorDeltaHalf hm n ⟨diracSectorDeltaHalf hm n ⟨diracSectorResolvent hm n s hs f, h1⟩, h2⟩‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hbd2 (ξ : E3N n) : fockWeight n ξ * (fockWeight n ξ * (fockWeight n ξ ^ 2 + s ^ 2)⁻¹) ≤ 1 := by
    rw [← mul_assoc, ← sq, ← div_eq_mul_inv, div_le_one (by have := fockWeight_pos n ξ; positivity)]
    exact le_add_of_nonneg_right (sq_nonneg s)
  have h2 : diracSectorDeltaHalf hm n ⟨diracSectorResolvent hm n s hs f, h1⟩ ∈ diracSectorDeltaHalfDomain hm n := fun bs =>
    (Lp.memLp (diracRapidityFourierN hm n f.1 bs)).norm.mono'
      ((Complex.continuous_ofReal.comp (continuous_fockWeight n)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (by
        filter_upwards [diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, h1⟩ bs,
          diracRapidityFourierN_sectorResolvent hm n s hs f bs] with ξ hδ hξ
        rw [hδ, hξ, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (fockWeight_pos n ξ).le, Real.norm_of_nonneg (by have := fockWeight_pos n ξ; positivity)]
        calc _ = (fockWeight n ξ * (fockWeight n ξ * (fockWeight n ξ ^ 2 + s ^ 2)⁻¹)) * ‖diracRapidityFourierN hm n f.1 bs ξ‖ := by ring
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hbd2 ξ) (norm_nonneg _)
          _ = _ := one_mul _)
  refine ⟨h2, ?_⟩
  change ‖(diracSectorDeltaHalf hm n ⟨_, h2⟩).1‖ ^ 2 ≤ ‖f.1‖ ^ 2
  rw [← (diracRapidityFourierN hm n).norm_map, ← (diracRapidityFourierN hm n).norm_map f.1,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun bs _ => ?_
  rw [lp_norm_sq_eq_integral', lp_norm_sq_eq_integral']
  refine integral_mono_ae (Lp.memLp (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n ⟨_, h2⟩).1 bs)).norm.integrable_sq
    (Lp.memLp (diracRapidityFourierN hm n f.1 bs)).norm.integrable_sq ?_
  filter_upwards [diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, h2⟩ bs,
    diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, h1⟩ bs,
    diracRapidityFourierN_sectorResolvent hm n s hs f bs] with ξ hδ2 hδ1 hξ
  rw [hδ2, hδ1, hξ, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (fockWeight_pos n ξ).le, Real.norm_of_nonneg (by have := fockWeight_pos n ξ; positivity)]
  have h1' : fockWeight n ξ * (fockWeight n ξ * ((fockWeight n ξ ^ 2 + s ^ 2)⁻¹ * ‖diracRapidityFourierN hm n f.1 bs ξ‖)) ≤
      ‖diracRapidityFourierN hm n f.1 bs ξ‖ := by
    calc _ = (fockWeight n ξ * (fockWeight n ξ * (fockWeight n ξ ^ 2 + s ^ 2)⁻¹)) * ‖diracRapidityFourierN hm n f.1 bs ξ‖ := by ring
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hbd2 ξ) (norm_nonneg _)
      _ = _ := one_mul _
  exact pow_le_pow_left₀ (by have := fockWeight_pos n ξ; positivity) h1' 2

private lemma diracSectorResolvent_inv_eq {m : ℝ} (hm : 0 < m) (n : ℕ) (s : ℝ) (hs : 0 < s)
    (f : SectorLp (diracModeMeasure m) false n)
    (h1 : diracSectorResolvent hm n s hs f ∈ diracSectorDeltaHalfDomain hm n)
    (h2 : diracSectorDeltaHalf hm n ⟨diracSectorResolvent hm n s hs f, h1⟩ ∈ diracSectorDeltaHalfDomain hm n) :
    diracSectorDeltaHalf hm n ⟨diracSectorDeltaHalf hm n ⟨diracSectorResolvent hm n s hs f, h1⟩, h2⟩ +
      ((s ^ 2 : ℝ) : ℂ) • diracSectorResolvent hm n s hs f = f :=
  Subtype.ext ((diracRapidityFourierN hm n).injective (by
    ext bs : 1
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n ⟨_, h2⟩).1 bs) _,
      Lp.coeFn_smul ((s ^ 2 : ℝ) : ℂ) (diracRapidityFourierN hm n (diracSectorResolvent hm n s hs f).1 bs),
      diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, h2⟩ bs,
      diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, h1⟩ bs,
      diracRapidityFourierN_sectorResolvent hm n s hs f bs] with ξ hadd hsm hδ2 hδ1 hres
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hδ2, hδ1, hres]
    have hpos : ((fockWeight n ξ ^ 2 + s ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos (sq_pos_of_pos (fockWeight_pos n ξ)) (sq_pos_of_pos hs)))
    push_cast at hpos ⊢; field_simp [hpos]))

lemma diracFockResolvent_inv {m : ℝ} (hm : 0 < m) (s : ℝ) (hs : 0 < s) (Φ : FermionicFockHilbert m) :
    ∃ h1 : diracFockResolvent hm s hs Φ ∈ diracFockDeltaHalfDomain hm,
      ∃ h2 : diracFockDeltaHalf hm ⟨diracFockResolvent hm s hs Φ, h1⟩ ∈ diracFockDeltaHalfDomain hm,
        diracFockDeltaHalf hm ⟨diracFockDeltaHalf hm ⟨diracFockResolvent hm s hs Φ, h1⟩, h2⟩ +
          ((s ^ 2 : ℝ) : ℂ) • diracFockResolvent hm s hs Φ = Φ := by
  have hsec1 (n : ℕ) := diracSectorResolvent_inv_dom1 hm n s hs (Φ n)
  have h1 : diracFockResolvent hm s hs Φ ∈ diracFockDeltaHalfDomain hm :=
    ⟨fun n => (hsec1 n).1, ((fermionicFockHilbert_summable_norm_sq m Φ).mul_left (((2 * s)⁻¹) ^ 2)).of_nonneg_of_le
      (fun _ => sq_nonneg _) fun n => (hsec1 n).2⟩
  have hsec2 (n : ℕ) := diracSectorResolvent_inv_dom2 hm n s hs (Φ n) (hsec1 n).1
  have h2 : diracFockDeltaHalf hm ⟨diracFockResolvent hm s hs Φ, h1⟩ ∈ diracFockDeltaHalfDomain hm :=
    ⟨fun n => (hsec2 n).1, (fermionicFockHilbert_summable_norm_sq m Φ).of_nonneg_of_le
      (fun _ => sq_nonneg _) fun n => (hsec2 n).2⟩
  refine ⟨h1, h2, lp.ext (funext fun n => ?_)⟩
  have hadd_n : (diracFockDeltaHalf hm ⟨diracFockDeltaHalf hm ⟨diracFockResolvent hm s hs Φ, h1⟩, h2⟩ +
      ((s ^ 2 : ℝ) : ℂ) • diracFockResolvent hm s hs Φ) n =
      diracSectorDeltaHalf hm n ⟨_, (hsec2 n).1⟩ + ((s ^ 2 : ℝ) : ℂ) • diracSectorResolvent hm n s hs (Φ n) :=
    (congr_fun (lp.coeFn_add (diracFockDeltaHalf hm ⟨diracFockDeltaHalf hm ⟨diracFockResolvent hm s hs Φ, h1⟩, h2⟩)
      (((s ^ 2 : ℝ) : ℂ) • diracFockResolvent hm s hs Φ)) n).trans
      (congr_arg (diracSectorDeltaHalf hm n ⟨_, (hsec2 n).1⟩ + ·)
        (congr_fun (lp.coeFn_smul ((s ^ 2 : ℝ) : ℂ) (diracFockResolvent hm s hs Φ)) n))
  exact hadd_n.trans (diracSectorResolvent_inv_eq hm n s hs (Φ n) (hsec1 n).1 (hsec2 n).1)

private lemma diracSectorResolvent_comm_Asq {m : ℝ} (hm : 0 < m) (n : ℕ) (s : ℝ) (hs : 0 < s)
    (v : diracSectorDeltaHalfDomain hm n)
    (hv2 : diracSectorDeltaHalf hm n v ∈ diracSectorDeltaHalfDomain hm n)
    (h1 : diracSectorResolvent hm n s hs v.1 ∈ diracSectorDeltaHalfDomain hm n)
    (h2 : diracSectorDeltaHalf hm n ⟨diracSectorResolvent hm n s hs v.1, h1⟩ ∈ diracSectorDeltaHalfDomain hm n) :
    diracSectorDeltaHalf hm n ⟨diracSectorDeltaHalf hm n ⟨diracSectorResolvent hm n s hs v.1, h1⟩, h2⟩ =
      diracSectorResolvent hm n s hs (diracSectorDeltaHalf hm n ⟨diracSectorDeltaHalf hm n v, hv2⟩) :=
  Subtype.ext ((diracRapidityFourierN hm n).injective (by
    ext bs : 1; apply Lp.ext
    filter_upwards [diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, h2⟩ bs,
      diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, h1⟩ bs,
      diracRapidityFourierN_sectorResolvent hm n s hs v.1 bs,
      diracRapidityFourierN_sectorResolvent hm n s hs (diracSectorDeltaHalf hm n ⟨_, hv2⟩) bs,
      diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, hv2⟩ bs,
      diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v bs]
      with ξ hL2 hL1 hLr hRr hR2 hR1
    rw [hL2, hL1, hLr, hRr, hR2, hR1]; ring))

lemma diracFockResolvent_comm_Asq {m : ℝ} (hm : 0 < m) (s : ℝ) (hs : 0 < s)
    (u : diracFockDeltaHalfDomain hm) (hu2 : diracFockDeltaHalf hm u ∈ diracFockDeltaHalfDomain hm)
    (h1 : diracFockResolvent hm s hs u.1 ∈ diracFockDeltaHalfDomain hm)
    (h2 : diracFockDeltaHalf hm ⟨diracFockResolvent hm s hs u.1, h1⟩ ∈ diracFockDeltaHalfDomain hm) :
    diracFockDeltaHalf hm ⟨diracFockDeltaHalf hm ⟨diracFockResolvent hm s hs u.1, h1⟩, h2⟩ =
      diracFockResolvent hm s hs (diracFockDeltaHalf hm ⟨diracFockDeltaHalf hm u, hu2⟩) :=
  lp.ext (funext fun n => diracSectorResolvent_comm_Asq hm n s hs ⟨u.1 n, u.2.1 n⟩ (hu2.1 n) (h1.1 n) (h2.1 n))

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
