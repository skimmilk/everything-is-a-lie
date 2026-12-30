/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.FockRapiditySpectral4D

/-!
# Sectorwise & Full-Fock Spectral Multiplication Operators in Rapidity–Fourier Space

Constructs general permutation-invariant real spectral multiplication operators `sectorWeightOp`
on `SectorLp (onShellMeasure m) true n` and their Hilbert direct sum `fockWeightOp` on
`BosonicFockHilbert m`, proving exact symmetry, self-adjointness, and closed graph.
Instantiated in `FockModularOperator4D` for both `Δ^{1/2}` (`fockWeight`) and `Δ^{-1/2}`
(`(fockWeight ·)⁻¹`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-- `n`-particle modular weight `W_n(ξ) = exp(2 π² ∑_{k : Fin n} ξ(k, 0))`. -/
def fockWeight (n : ℕ) (ξ : E3N n) : ℝ :=
  Real.exp (2 * Real.pi ^ 2 * totalRapDual n ξ)

lemma fockWeight_pos (n : ℕ) (ξ : E3N n) : 0 < fockWeight n ξ := Real.exp_pos _
lemma continuous_fockWeight (n : ℕ) : Continuous (fockWeight n) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_totalRapDual n))
lemma fockWeight_zero (ξ : E3N 0) : fockWeight 0 ξ = 1 := by simp [fockWeight, totalRapDual]
lemma fockWeight_flipCoord0N (n : ℕ) (ξ : E3N n) :
    fockWeight n (flipCoord0N n ξ) = (fockWeight n ξ)⁻¹ := by
  rw [fockWeight, totalRapDual_flipCoord0N, mul_neg, Real.exp_neg]; rfl
lemma fockWeight_permE3N (n : ℕ) (σ : Equiv.Perm (Fin n)) (ξ : E3N n) :
    fockWeight n (permE3N n σ ξ) = fockWeight n ξ := by
  rw [fockWeight, totalRapDual_permE3N]; rfl
lemma fockWeight_split {n : ℕ} (k : Fin (n + 1)) (ξ : E3N (n + 1)) :
    fockWeight (n + 1) ξ = deltaOneHalfWeight (evalE3N k ξ) * fockWeight n (succAboveE3N k ξ) := by
  unfold fockWeight deltaOneHalfWeight; rw [← Real.exp_add]; congr 1
  have hsum : totalRapDual (n + 1) ξ = (evalE3N k ξ) 0 + totalRapDual n (succAboveE3N k ξ) := by
    unfold totalRapDual; rw [Fin.sum_univ_succAbove _ k]; rfl
  rw [hsum]; ring

/-- General sectorwise multiplication domain for a real weight `w` in `n`-particle Fourier–rapidity space. -/
def sectorWeightDomain {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ) :
    Submodule ℂ (SectorLp (onShellMeasure m) true n) where
  carrier := { f | MemLp (fun ξ : E3N n => (w ξ : ℂ) * rapidityFourierN hm n f.1 ξ) 2 volume }
  zero_mem' := (MemLp.zero (p := 2) (μ := (volume : Measure (E3N n)))).ae_eq (by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (E3N n))] with ξ hξ
    change (0 : ℂ) = (w ξ : ℂ) * (rapidityFourierN hm n (0 : Lp ℂ 2 _)) ξ
    rw [map_zero, hξ]; simp)
  add_mem' {f g} hf hg := (hf.add hg).ae_eq (by
    filter_upwards [Lp.coeFn_add (rapidityFourierN hm n f.1) (rapidityFourierN hm n g.1)] with ξ hξ
    change (w ξ : ℂ) * rapidityFourierN hm n f.1 ξ + (w ξ : ℂ) * rapidityFourierN hm n g.1 ξ =
      (w ξ : ℂ) * rapidityFourierN hm n (f.1 + g.1) ξ
    rw [map_add, hξ, Pi.add_apply, mul_add])
  smul_mem' c {f} hf := (hf.const_mul c).ae_eq (by
    filter_upwards [Lp.coeFn_smul c (rapidityFourierN hm n f.1)] with ξ hξ
    change c * ((w ξ : ℂ) * rapidityFourierN hm n f.1 ξ) =
      (w ξ : ℂ) * rapidityFourierN hm n (c • f.1) ξ
    rw [map_smul, hξ, Pi.smul_apply, smul_eq_mul]; ring)

private lemma sectorWeightOp_mem_sector {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (f : sectorWeightDomain hm n w) :
    (rapidityFourierN hm n).symm (f.2.toLp _) ∈ SectorLp (onShellMeasure m) true n := fun σ => by
  apply (rapidityFourierN hm n).injective
  rw [map_smul, LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  filter_upwards [rapidityFourierN_perm hm n σ ((rapidityFourierN hm n).symm (f.2.toLp _)),
    (permE3N n σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (show (rapidityFourierN hm n ((rapidityFourierN hm n).symm (f.2.toLp _)) : E3N n → ℂ) =ᵐ[volume]
          fun ξ => (w ξ : ℂ) * rapidityFourierN hm n f.1.1 ξ by
        rw [LinearIsometryEquiv.apply_symm_apply]; exact f.2.coeFn_toLp),
    Lp.coeFn_smul (permSign true σ) (f.2.toLp _), f.2.coeFn_toLp,
    rapidityFourierN_perm hm n σ f.1.1,
    Lp.ext_iff.mp (congr_arg (rapidityFourierN hm n) (f.1.2 σ)),
    Lp.coeFn_smul (permSign true σ) (rapidityFourierN hm n f.1.1)] with ξ h1 h2 h3 h4 h5 h6 h7
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3, Pi.smul_apply, h4, hw_perm σ ξ, ← h5, h6, map_smul, h7, Pi.smul_apply]
  simp [permSign]

/-- General sectorwise multiplication operator on `sectorWeightDomain hm n w`. -/
def sectorWeightOp {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ) :
    sectorWeightDomain hm n w →ₗ[ℂ] SectorLp (onShellMeasure m) true n where
  toFun f := ⟨(rapidityFourierN hm n).symm (f.2.toLp _), sectorWeightOp_mem_sector hm n w hw_perm f⟩
  map_add' f g := Subtype.ext ((rapidityFourierN hm n).injective (by
    change rapidityFourierN hm n ((rapidityFourierN hm n).symm ((f + g).2.toLp _)) =
      rapidityFourierN hm n ((rapidityFourierN hm n).symm (f.2.toLp _) + (rapidityFourierN hm n).symm (g.2.toLp _))
    rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    filter_upwards [(f + g).2.coeFn_toLp, Lp.coeFn_add (f.2.toLp _) (g.2.toLp _), f.2.coeFn_toLp, g.2.coeFn_toLp,
      Lp.coeFn_add (rapidityFourierN hm n f.1.1) (rapidityFourierN hm n g.1.1)] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    change (w ξ : ℂ) * rapidityFourierN hm n (f.1.1 + g.1.1) ξ = _
    rw [map_add, h5, Pi.add_apply, mul_add]))
  map_smul' c f := Subtype.ext ((rapidityFourierN hm n).injective (by
    change rapidityFourierN hm n ((rapidityFourierN hm n).symm ((c • f).2.toLp _)) =
      rapidityFourierN hm n (c • (rapidityFourierN hm n).symm (f.2.toLp _))
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    filter_upwards [(c • f).2.coeFn_toLp, Lp.coeFn_smul c (f.2.toLp _), f.2.coeFn_toLp,
      Lp.coeFn_smul c (rapidityFourierN hm n f.1.1)] with ξ h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
    change (w ξ : ℂ) * rapidityFourierN hm n (c • f.1.1) ξ = _
    rw [map_smul, h4, Pi.smul_apply, smul_eq_mul]; ring))

lemma rapidityFourierN_sectorWeightOp {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (f : sectorWeightDomain hm n w) :
    (rapidityFourierN hm n (sectorWeightOp hm n w hw_perm f).1 : E3N n → ℂ) =ᵐ[volume]
      fun ξ => (w ξ : ℂ) * rapidityFourierN hm n f.1.1 ξ := by
  change (rapidityFourierN hm n ((rapidityFourierN hm n).symm (f.2.toLp _)) : E3N n → ℂ) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]; exact f.2.coeFn_toLp

lemma sectorWeightOp_inner {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (f : sectorWeightDomain hm n w) (g : SectorLp (onShellMeasure m) true n) :
    ⟪sectorWeightOp hm n w hw_perm f, g⟫_ℂ =
      ∫ ξ : E3N n, (w ξ : ℂ) * star (rapidityFourierN hm n f.1.1 ξ) * rapidityFourierN hm n g.1 ξ := by
  change ⟪(sectorWeightOp hm n w hw_perm f).1, g.1⟫_ℂ = _
  rw [← (rapidityFourierN hm n).inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rapidityFourierN_sectorWeightOp hm n w hw_perm f] with ξ hξ
  rw [hξ, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def]; ring

lemma sectorWeightOp_symm {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (f g : sectorWeightDomain hm n w) :
    ⟪sectorWeightOp hm n w hw_perm f, g.1⟫_ℂ = ⟪f.1, sectorWeightOp hm n w hw_perm g⟫_ℂ := by
  rw [sectorWeightOp_inner]
  change _ = ⟪f.1.1, (sectorWeightOp hm n w hw_perm g).1⟫_ℂ
  rw [← (rapidityFourierN hm n).inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rapidityFourierN_sectorWeightOp hm n w hw_perm g] with ξ hξ
  rw [hξ, RCLike.inner_apply, ← Complex.star_def]; ring

lemma sectorWeightOp_selfAdjoint {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_cont : Continuous w) (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    {y z : SectorLp (onShellMeasure m) true n}
    (h : ∀ u : sectorWeightDomain hm n w, ⟪sectorWeightOp hm n w hw_perm u, y⟫_ℂ = ⟪u.1, z⟫_ℂ) :
    ∃ hy : y ∈ sectorWeightDomain hm n w, sectorWeightOp hm n w hw_perm ⟨y, hy⟩ = z := by
  have hae : (fun ξ : E3N n => (w ξ : ℂ) * rapidityFourierN hm n y.1 ξ) =ᵐ[volume]
      rapidityFourierN hm n z.1 := by
    have hball (r : ℕ) : (Metric.closedBall (0 : E3N n) r).indicator
        (fun ξ => (w ξ : ℂ) * rapidityFourierN hm n y.1 ξ - rapidityFourierN hm n z.1 ξ) =ᵐ[volume] 0 := by
      let S := Metric.closedBall (0 : E3N n) r
      have hS_meas : MeasurableSet S := measurableSet_closedBall
      have hS_perm (σ : Equiv.Perm (Fin n)) (ξ : E3N n) : permE3N n σ ξ ∈ S ↔ ξ ∈ S := by
        simp [S, Metric.mem_closedBall, dist_zero_right]
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3N n) r).exists_bound_of_continuousOn hw_cont.continuousOn
      have hC_nn : 0 ≤ C := (norm_nonneg (w 0)).trans (hC 0 (Metric.mem_closedBall_self (Nat.cast_nonneg r)))
      have hdiff_mem : MemLp (S.indicator fun ξ =>
          (w ξ : ℂ) * rapidityFourierN hm n y.1 ξ - rapidityFourierN hm n z.1 ξ) 2 volume := by
        have h1 : MemLp (S.indicator fun ξ => (w ξ : ℂ) * rapidityFourierN hm n y.1 ξ) 2 volume :=
          ((Lp.memLp (rapidityFourierN hm n y.1)).norm.const_mul C).mono'
            (((Complex.continuous_ofReal.comp hw_cont).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable _)).indicator hS_meas)
            (ae_of_all _ fun ξ => by
              by_cases hξ : ξ ∈ S
              · rw [Set.indicator_of_mem hξ, norm_mul, Complex.norm_real]
                exact mul_le_mul_of_nonneg_right (hC ξ hξ) (norm_nonneg _)
              · rw [Set.indicator_of_notMem hξ, norm_zero]
                exact mul_nonneg hC_nn (norm_nonneg _))
        have h2 : MemLp (S.indicator (rapidityFourierN hm n z.1)) 2 volume :=
          (Lp.memLp (rapidityFourierN hm n z.1)).indicator hS_meas
        exact (h1.sub h2).ae_eq (ae_of_all _ fun ξ => by by_cases hξ : ξ ∈ S <;> simp [hξ])
      let vLp : Lp ℂ 2 (volume : Measure (E3N n)) := hdiff_mem.toLp _
      let u0 : Lp ℂ 2 (prodMeasure (onShellMeasure m) n) := (rapidityFourierN hm n).symm vLp
      have hu0_fourier : rapidityFourierN hm n u0 = vLp := LinearIsometryEquiv.apply_symm_apply _ _
      have hu0_sec : u0 ∈ SectorLp (onShellMeasure m) true n := fun σ => by
        apply (rapidityFourierN hm n).injective
        rw [map_smul, hu0_fourier]
        apply Lp.ext
        filter_upwards [rapidityFourierN_perm hm n σ u0,
          (permE3N n σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp hdiff_mem.coeFn_toLp,
          Lp.coeFn_smul (permSign true σ) vLp, hdiff_mem.coeFn_toLp,
          rapidityFourierN_perm hm n σ y.1, Lp.ext_iff.mp (congr_arg (rapidityFourierN hm n) (y.2 σ)),
          Lp.coeFn_smul (permSign true σ) (rapidityFourierN hm n y.1),
          rapidityFourierN_perm hm n σ z.1, Lp.ext_iff.mp (congr_arg (rapidityFourierN hm n) (z.2 σ)),
          Lp.coeFn_smul (permSign true σ) (rapidityFourierN hm n z.1)] with ξ h1 h2 h3 h4 hy1 hy2 hy3 hz1 hz2 hz3
        simp only [Function.comp_apply] at h2
        rw [h1, hu0_fourier, show vLp (permE3N n σ ξ) = _ from h2, h3, Pi.smul_apply,
          show vLp ξ = _ from h4]
        simp only [permSign, ↓reduceIte, one_smul]
        by_cases hξ : ξ ∈ S
        · rw [Set.indicator_of_mem ((hS_perm σ ξ).mpr hξ), Set.indicator_of_mem hξ, hw_perm σ ξ,
            ← hy1, hy2, map_smul, hy3, ← hz1, hz2, map_smul, hz3]; simp [permSign]
        · rw [Set.indicator_of_notMem (mt (hS_perm σ ξ).mp hξ), Set.indicator_of_notMem hξ]
      let uSec : SectorLp (onShellMeasure m) true n := ⟨u0, hu0_sec⟩
      have hu_dom : uSec ∈ sectorWeightDomain hm n w := by
        show MemLp (fun ξ : E3N n => (w ξ : ℂ) * rapidityFourierN hm n u0 ξ) 2 volume
        rw [hu0_fourier]
        exact ((Lp.memLp vLp).norm.const_mul C).mono'
          ((Complex.continuous_ofReal.comp hw_cont).aestronglyMeasurable.mul (Lp.aestronglyMeasurable vLp))
          (hdiff_mem.coeFn_toLp.mono fun ξ hξ => by
            by_cases hS : ξ ∈ S
            · rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (hC ξ hS) (norm_nonneg _)
            · rw [show vLp ξ = _ from hξ, Set.indicator_of_notMem hS, mul_zero, norm_zero, mul_zero])
      have h0 : ⟪sectorWeightOp hm n w hw_perm ⟨uSec, hu_dom⟩, y⟫_ℂ - ⟪uSec, z⟫_ℂ = 0 :=
        sub_eq_zero.mpr (h ⟨uSec, hu_dom⟩)
      have hv0 : vLp = 0 := by
        have hinner : ⟪vLp, vLp⟫_ℂ = 0 := by
          rw [L2.inner_def]
          have h1 : ⟪sectorWeightOp hm n w hw_perm ⟨uSec, hu_dom⟩, y⟫_ℂ =
              ∫ ξ : E3N n, star (vLp ξ) * ((w ξ : ℂ) * rapidityFourierN hm n y.1 ξ) := by
            rw [sectorWeightOp_inner]
            exact integral_congr_ae (ae_of_all _ fun ξ => by rw [hu0_fourier]; ring)
          have h2 : ⟪uSec, z⟫_ℂ = ∫ ξ : E3N n, star (vLp ξ) * rapidityFourierN hm n z.1 ξ := by
            change ⟪u0, z.1⟫_ℂ = _
            rw [← (rapidityFourierN hm n).inner_map_map, hu0_fourier, L2.inner_def]
            exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; rw [RCLike.inner_apply, ← Complex.star_def]; ring)
          rw [h1, h2, ← integral_sub] at h0
          · rw [← h0]; refine integral_congr_ae ?_
            filter_upwards [hdiff_mem.coeFn_toLp] with ξ hξ
            rw [RCLike.inner_apply, ← Complex.star_def, mul_comm]
            by_cases hS : ξ ∈ S
            · rw [show vLp ξ = _ from hξ, Set.indicator_of_mem hS]; ring
            · rw [show vLp ξ = _ from hξ, Set.indicator_of_notMem hS]; simp
          · refine (L2.integrable_inner (𝕜 := ℂ) (rapidityFourierN hm n (sectorWeightOp hm n w hw_perm ⟨uSec, hu_dom⟩).1)
              (rapidityFourierN hm n y.1)).congr ?_
            filter_upwards [rapidityFourierN_sectorWeightOp hm n w hw_perm ⟨uSec, hu_dom⟩] with ξ hξ
            rw [hξ, hu0_fourier, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def]; ring
          · exact (L2.integrable_inner (𝕜 := ℂ) vLp (rapidityFourierN hm n z.1)).congr (ae_of_all _ fun ξ => by
              dsimp only; rw [RCLike.inner_apply, ← Complex.star_def]; ring)
        exact (inner_self_eq_zero (𝕜 := ℂ)).mp hinner
      filter_upwards [hdiff_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure (E3N n))] with ξ h1 h2
      rw [← h1]; change vLp ξ = 0; rw [hv0, h2]; rfl
    filter_upwards [ae_all_iff.mpr hball] with ξ hξ
    have hmem : ξ ∈ Metric.closedBall (0 : E3N n) (Nat.ceil ‖ξ‖) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact Nat.le_ceil ‖ξ‖
    have h0 := hξ (Nat.ceil ‖ξ‖)
    rw [Set.indicator_of_mem hmem] at h0; exact sub_eq_zero.mp h0
  have hy : y ∈ sectorWeightDomain hm n w := (Lp.memLp (rapidityFourierN hm n z.1)).ae_eq hae.symm
  refine ⟨hy, Subtype.ext ((rapidityFourierN hm n).injective (Lp.ext ?_))⟩
  exact (rapidityFourierN_sectorWeightOp hm n w hw_perm ⟨y, hy⟩).trans hae

lemma sectorWeightOp_nonneg {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_pos : ∀ ξ, 0 < w ξ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ)
    (f : sectorWeightDomain hm n w) :
    0 ≤ (⟪f.1, sectorWeightOp hm n w hw_perm f⟫_ℂ).re := by
  rw [← sectorWeightOp_symm hm n w hw_perm f f, sectorWeightOp_inner]
  have hint : Integrable (fun ξ : E3N n =>
      (w ξ : ℂ) * star (rapidityFourierN hm n f.1.1 ξ) * rapidityFourierN hm n f.1.1 ξ) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (rapidityFourierN hm n (sectorWeightOp hm n w hw_perm f).1)
      (rapidityFourierN hm n f.1.1)).congr (by
      filter_upwards [rapidityFourierN_sectorWeightOp hm n w hw_perm f] with ξ hξ
      rw [hξ, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def]; ring)
  change 0 ≤ Complex.reCLM (∫ ξ : E3N n,
    (w ξ : ℂ) * star (rapidityFourierN hm n f.1.1 ξ) * rapidityFourierN hm n f.1.1 ξ)
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_nonneg_of_ae (ae_of_all _ fun ξ => ?_)
  change 0 ≤ ((w ξ : ℂ) * star (rapidityFourierN hm n f.1.1 ξ) * rapidityFourierN hm n f.1.1 ξ).re
  rw [mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  exact mul_nonneg (hw_pos ξ).le (sq_nonneg _)

lemma sectorWeightOp_injective {m : ℝ} (hm : 0 < m) (n : ℕ) (w : E3N n → ℝ)
    (hw_pos : ∀ ξ, 0 < w ξ)
    (hw_perm : ∀ (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w (permE3N n σ ξ) = w ξ) :
    Function.Injective (sectorWeightOp hm n w hw_perm) := by
  intro f g h
  refine Subtype.ext (Subtype.ext ((rapidityFourierN hm n).injective (Lp.ext ?_)))
  filter_upwards [rapidityFourierN_sectorWeightOp hm n w hw_perm f,
    rapidityFourierN_sectorWeightOp hm n w hw_perm g] with ξ hf hg
  have heq : (w ξ : ℂ) * rapidityFourierN hm n f.1.1 ξ =
      (w ξ : ℂ) * rapidityFourierN hm n g.1.1 ξ := by
    rw [← hf, ← hg, h]
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hw_pos ξ).ne') heq

/-- General full-Fock weight domain `⨁_n sectorWeightDomain hm n (w n)`. -/
def fockWeightDomain {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ) :
    Submodule ℂ (BosonicFockHilbert m) where
  carrier := { Φ | ∃ h : ∀ n, Φ n ∈ sectorWeightDomain hm n (w n),
    Summable fun n : ℕ => ‖sectorWeightOp hm n (w n) (hw_perm n) ⟨Φ n, h n⟩‖ ^ 2 }
  zero_mem' := ⟨fun n => (sectorWeightDomain hm n (w n)).zero_mem, by
    have hz (n : ℕ) : (⟨(0 : BosonicFockHilbert m) n, (sectorWeightDomain hm n (w n)).zero_mem⟩ :
        sectorWeightDomain hm n (w n)) = 0 := Subtype.ext rfl
    simp_rw [hz, map_zero, norm_zero, zero_pow two_ne_zero]; exact summable_zero⟩
  add_mem' {Φ Ψ} := fun ⟨hΦ, sΦ⟩ ⟨hΨ, sΨ⟩ =>
    ⟨fun n => (sectorWeightDomain hm n (w n)).add_mem (hΦ n) (hΨ n),
      ((sΦ.mul_left 2).add (sΨ.mul_left 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => by
        have hsub : (⟨(Φ + Ψ) n, (sectorWeightDomain hm n (w n)).add_mem (hΦ n) (hΨ n)⟩ :
            sectorWeightDomain hm n (w n)) = ⟨Φ n, hΦ n⟩ + ⟨Ψ n, hΨ n⟩ := Subtype.ext rfl
        rw [hsub, map_add]
        have htri := norm_add_le (sectorWeightOp hm n (w n) (hw_perm n) ⟨Φ n, hΦ n⟩)
          (sectorWeightOp hm n (w n) (hw_perm n) ⟨Ψ n, hΨ n⟩)
        nlinarith [sq_nonneg (‖sectorWeightOp hm n (w n) (hw_perm n) ⟨Φ n, hΦ n⟩‖ -
          ‖sectorWeightOp hm n (w n) (hw_perm n) ⟨Ψ n, hΨ n⟩‖),
          norm_nonneg (sectorWeightOp hm n (w n) (hw_perm n) ⟨Φ n, hΦ n⟩ +
            sectorWeightOp hm n (w n) (hw_perm n) ⟨Ψ n, hΨ n⟩)]⟩
  smul_mem' c {Φ} := fun ⟨hΦ, sΦ⟩ =>
    ⟨fun n => (sectorWeightDomain hm n (w n)).smul_mem c (hΦ n), by
      have hsc : (fun n : ℕ => ‖sectorWeightOp hm n (w n) (hw_perm n)
          ⟨(c • Φ) n, (sectorWeightDomain hm n (w n)).smul_mem c (hΦ n)⟩‖ ^ 2) =
          fun n => ‖c‖ ^ 2 * ‖sectorWeightOp hm n (w n) (hw_perm n) ⟨Φ n, hΦ n⟩‖ ^ 2 := funext fun n => by
        have hsub : (⟨(c • Φ) n, (sectorWeightDomain hm n (w n)).smul_mem c (hΦ n)⟩ :
            sectorWeightDomain hm n (w n)) = c • ⟨Φ n, hΦ n⟩ := Subtype.ext rfl
        rw [hsub, map_smul, norm_smul, mul_pow]
      rw [hsc]; exact sΦ.mul_left _⟩

private def fockWeightOpFun {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    (Φ : fockWeightDomain hm w hw_perm) : BosonicFockHilbert m :=
  ⟨fun n => sectorWeightOp hm n (w n) (hw_perm n) ⟨Φ.1 n, Φ.2.1 n⟩,
    memℓp_gen (by simpa using Φ.2.2)⟩

private lemma fockWeightOpFun_apply {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    (Φ : fockWeightDomain hm w hw_perm) (n : ℕ) :
    fockWeightOpFun hm w hw_perm Φ n = sectorWeightOp hm n (w n) (hw_perm n) ⟨Φ.1 n, Φ.2.1 n⟩ := rfl

private lemma fockWeightOpFun_add {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    (Φ Ψ : fockWeightDomain hm w hw_perm) :
    fockWeightOpFun hm w hw_perm (Φ + Ψ) =
      fockWeightOpFun hm w hw_perm Φ + fockWeightOpFun hm w hw_perm Ψ := by
  refine lp.ext (funext fun n => ?_)
  have hsub : (⟨(Φ + Ψ).1 n, (Φ + Ψ).2.1 n⟩ : sectorWeightDomain hm n (w n)) =
      ⟨Φ.1 n, Φ.2.1 n⟩ + ⟨Ψ.1 n, Ψ.2.1 n⟩ := Subtype.ext rfl
  exact (congr_arg (sectorWeightOp hm n (w n) (hw_perm n)) hsub).trans
    ((sectorWeightOp hm n (w n) (hw_perm n)).map_add' ⟨Φ.1 n, Φ.2.1 n⟩ ⟨Ψ.1 n, Ψ.2.1 n⟩)

private lemma fockWeightOpFun_smul {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    (c : ℂ) (Φ : fockWeightDomain hm w hw_perm) :
    fockWeightOpFun hm w hw_perm (c • Φ) = c • fockWeightOpFun hm w hw_perm Φ := by
  refine lp.ext (funext fun n => ?_)
  have hsub : (⟨(c • Φ).1 n, (c • Φ).2.1 n⟩ : sectorWeightDomain hm n (w n)) =
      c • ⟨Φ.1 n, Φ.2.1 n⟩ := Subtype.ext rfl
  exact (congr_arg (sectorWeightOp hm n (w n) (hw_perm n)) hsub).trans
    ((sectorWeightOp hm n (w n) (hw_perm n)).map_smul' c ⟨Φ.1 n, Φ.2.1 n⟩)

def fockWeightOp {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ) :
    fockWeightDomain hm w hw_perm →ₗ[ℂ] BosonicFockHilbert m where
  toFun := fockWeightOpFun hm w hw_perm
  map_add' := fockWeightOpFun_add hm w hw_perm
  map_smul' := fockWeightOpFun_smul hm w hw_perm

/-- Embed a single `n`-particle sector state into `BosonicFockHilbert m`. -/
def singleSector (m : ℝ) (n : ℕ) (f : SectorLp (onShellMeasure m) true n) : BosonicFockHilbert m :=
  fockDomEmbed m (DFinsupp.single n f)

lemma singleSector_apply_same (m : ℝ) (n : ℕ) (f : SectorLp (onShellMeasure m) true n) :
    singleSector m n f n = f := DFinsupp.single_eq_same
lemma singleSector_apply_ne (m : ℝ) {n k : ℕ} (h : k ≠ n) (f : SectorLp (onShellMeasure m) true n) :
    singleSector m n f k = 0 := DFinsupp.single_eq_of_ne h
lemma inner_singleSector_left (m : ℝ) (n : ℕ) (f : SectorLp (onShellMeasure m) true n) (Ψ : BosonicFockHilbert m) :
    ⟪singleSector m n f, Ψ⟫_ℂ = ⟪f, Ψ n⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_eq_single n fun k hk => by rw [singleSector_apply_ne m hk, inner_zero_left],
    singleSector_apply_same]

lemma fockWeightOp_selfAdjoint {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_cont : ∀ n, Continuous (w n))
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    {y z : BosonicFockHilbert m}
    (h : ∀ u : fockWeightDomain hm w hw_perm, ⟪fockWeightOp hm w hw_perm u, y⟫_ℂ = ⟪u.1, z⟫_ℂ) :
    ∃ hy : y ∈ fockWeightDomain hm w hw_perm, fockWeightOp hm w hw_perm ⟨y, hy⟩ = z := by
  have hsec (n : ℕ) : ∃ hyn : y n ∈ sectorWeightDomain hm n (w n),
      sectorWeightOp hm n (w n) (hw_perm n) ⟨y n, hyn⟩ = z n := by
    refine sectorWeightOp_selfAdjoint hm n (w n) (hw_cont n) (hw_perm n) fun u => ?_
    have hu_sec : ∀ k, singleSector m n u.1 k ∈ sectorWeightDomain hm k (w k) := fun k => by
      by_cases hkn : k = n
      · subst hkn; rw [singleSector_apply_same]; exact u.2
      · rw [singleSector_apply_ne m hkn]; exact (sectorWeightDomain hm k (w k)).zero_mem
    have hu_dom : singleSector m n u.1 ∈ fockWeightDomain hm w hw_perm :=
      ⟨hu_sec, summable_of_ne_finset_zero (s := {n}) fun k hk => by
        have hkn : k ≠ n := Finset.notMem_singleton.mp hk
        have hz : (⟨singleSector m n u.1 k, hu_sec k⟩ : sectorWeightDomain hm k (w k)) = 0 :=
          Subtype.ext (singleSector_apply_ne m hkn u.1)
        rw [hz, map_zero, norm_zero, zero_pow two_ne_zero]⟩
    have heq := h ⟨singleSector m n u.1, hu_dom⟩
    have hlhs : ⟪fockWeightOp hm w hw_perm ⟨singleSector m n u.1, hu_dom⟩, y⟫_ℂ =
        ⟪sectorWeightOp hm n (w n) (hw_perm n) u, y n⟫_ℂ := by
      rw [lp.inner_eq_tsum, tsum_eq_single n fun k hk => ?_]
      · change ⟪sectorWeightOp hm n (w n) (hw_perm n) ⟨singleSector m n u.1 n, hu_dom.1 n⟩, y n⟫_ℂ = _
        congr 2; exact Subtype.ext (singleSector_apply_same m n u.1)
      · have hz : (⟨singleSector m n u.1 k, hu_dom.1 k⟩ : sectorWeightDomain hm k (w k)) = 0 :=
          Subtype.ext (singleSector_apply_ne m hk u.1)
        change ⟪sectorWeightOp hm k (w k) (hw_perm k) ⟨singleSector m n u.1 k, hu_dom.1 k⟩, y k⟫_ℂ = 0
        rw [hz, map_zero, inner_zero_left]
    rw [hlhs, inner_singleSector_left] at heq; exact heq
  choose hyn hzeq using hsec
  exact ⟨⟨hyn, by simp_rw [hzeq]; exact bosonicFockHilbert_summable_norm_sq m z⟩, lp.ext (funext hzeq)⟩

lemma fockWeightOp_apply {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    (Φ : fockWeightDomain hm w hw_perm) (n : ℕ) :
    fockWeightOp hm w hw_perm Φ n = sectorWeightOp hm n (w n) (hw_perm n) ⟨Φ.1 n, Φ.2.1 n⟩ := rfl

lemma fockWeightOp_symm {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    (u v : fockWeightDomain hm w hw_perm) :
    ⟪fockWeightOp hm w hw_perm u, v.1⟫_ℂ = ⟪u.1, fockWeightOp hm w hw_perm v⟫_ℂ := by
  have h1 := lp.inner_eq_tsum (𝕜 := ℂ) (fockWeightOp hm w hw_perm u) v.1
  have h2 := lp.inner_eq_tsum (𝕜 := ℂ) u.1 (fockWeightOp hm w hw_perm v)
  refine h1.trans ((tsum_congr fun n => ?_).trans h2.symm)
  exact (congr_arg₂ (inner ℂ) (fockWeightOp_apply hm w hw_perm u n) rfl).trans
    ((sectorWeightOp_symm hm n (w n) (hw_perm n) ⟨u.1 n, u.2.1 n⟩ ⟨v.1 n, v.2.1 n⟩).trans
      (congr_arg₂ (inner ℂ) rfl (fockWeightOp_apply hm w hw_perm v n).symm))

lemma fockWeightOp_closed {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_cont : ∀ n, Continuous (w n))
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ) :
    IsClosed { p : BosonicFockHilbert m × BosonicFockHilbert m |
      ∃ h : p.1 ∈ fockWeightDomain hm w hw_perm, fockWeightOp hm w hw_perm ⟨p.1, h⟩ = p.2 } := by
  refine IsSeqClosed.isClosed fun seq p hseq hlim => ?_
  have h1 : Tendsto (fun k => (seq k).1) atTop (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp hlim
  have h2 : Tendsto (fun k => (seq k).2) atTop (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp hlim
  exact fockWeightOp_selfAdjoint hm w hw_cont hw_perm fun u =>
    tendsto_nhds_unique
      ((continuous_const.inner continuous_id).continuousAt.tendsto.comp h1)
      (((continuous_const.inner continuous_id).continuousAt.tendsto.comp h2).congr fun k => by
        obtain ⟨hk, hkeq⟩ := hseq k
        exact ((fockWeightOp_symm hm w hw_perm u ⟨(seq k).1, hk⟩).trans (congr_arg (inner ℂ u.1) hkeq)).symm)

lemma wedgeConjFock_fockWeightOp_closed {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_cont : ∀ n, Continuous (w n))
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ) :
    IsClosed { p : BosonicFockHilbert m × BosonicFockHilbert m |
      ∃ h : p.1 ∈ fockWeightDomain hm w hw_perm,
        wedgeConjFock hm (fockWeightOp hm w hw_perm ⟨p.1, h⟩) = p.2 } := by
  have hpre :
      { p : BosonicFockHilbert m × BosonicFockHilbert m |
        ∃ h : p.1 ∈ fockWeightDomain hm w hw_perm,
          wedgeConjFock hm (fockWeightOp hm w hw_perm ⟨p.1, h⟩) = p.2 } =
      (fun p : BosonicFockHilbert m × BosonicFockHilbert m => (p.1, wedgeConjFock hm p.2)) ⁻¹'
        { p : BosonicFockHilbert m × BosonicFockHilbert m |
          ∃ h : p.1 ∈ fockWeightDomain hm w hw_perm, fockWeightOp hm w hw_perm ⟨p.1, h⟩ = p.2 } := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨hx, hxy⟩; exact ⟨hx, by rw [← hxy, wedgeConjFock_involutive]⟩
    · rintro ⟨hx, hxy⟩; exact ⟨hx, by rw [hxy, wedgeConjFock_involutive]⟩
  rw [hpre]
  exact (fockWeightOp_closed hm w hw_cont hw_perm).preimage
    (continuous_fst.prodMk ((wedgeConjFock hm).continuous.comp continuous_snd))

lemma fockWeightOp_nonneg {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_pos : ∀ n ξ, 0 < w n ξ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ)
    (Φ : fockWeightDomain hm w hw_perm) :
    0 ≤ (⟪Φ.1, fockWeightOp hm w hw_perm Φ⟫_ℂ).re := by
  have hsum : Summable fun n : ℕ => ⟪Φ.1 n, fockWeightOp hm w hw_perm Φ n⟫_ℂ :=
    Summable.of_norm (((bosonicFockHilbert_summable_norm_sq m Φ.1).add
      (bosonicFockHilbert_summable_norm_sq m (fockWeightOp hm w hw_perm Φ))).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => by
        have hcs := norm_inner_le_norm (𝕜 := ℂ) (Φ.1 n) (fockWeightOp hm w hw_perm Φ n)
        nlinarith [sq_nonneg (‖Φ.1 n‖ - ‖fockWeightOp hm w hw_perm Φ n‖)])
  rw [lp.inner_eq_tsum (𝕜 := ℂ) Φ.1 (fockWeightOp hm w hw_perm Φ), Complex.re_tsum hsum]
  refine tsum_nonneg fun n => ?_
  rw [fockWeightOp_apply hm w hw_perm Φ n]
  exact sectorWeightOp_nonneg hm n (w n) (hw_pos n) (hw_perm n) ⟨Φ.1 n, Φ.2.1 n⟩

lemma fockWeightOp_injective {m : ℝ} (hm : 0 < m) (w : ∀ n, E3N n → ℝ)
    (hw_pos : ∀ n ξ, 0 < w n ξ)
    (hw_perm : ∀ n (σ : Equiv.Perm (Fin n)) (ξ : E3N n), w n (permE3N n σ ξ) = w n ξ) :
    Function.Injective (fockWeightOp hm w hw_perm) := by
  intro Φ Ψ h
  refine Subtype.ext (lp.ext (funext fun n => ?_))
  have hn : sectorWeightOp hm n (w n) (hw_perm n) ⟨Φ.1 n, Φ.2.1 n⟩ =
      sectorWeightOp hm n (w n) (hw_perm n) ⟨Ψ.1 n, Ψ.2.1 n⟩ := by
    have h1 := congr_arg (fun x : BosonicFockHilbert m => x n) h
    simpa only [fockWeightOp_apply] using h1
  exact congr_arg Subtype.val (sectorWeightOp_injective hm n (w n) (hw_pos n) (hw_perm n) hn)

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
