/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.FockModularOperator4D

/-!
# Gaussian-Mollification Core Criterion for `Δ^{1/2}`, `Δ^{-1/2}`, and `J · Δ^{±1/2}`

Proves the Fock-space modular core theorem (`fockDeltaHalf_core_of_dense_invariant` and
`fockWedgeConjDeltaHalf_core_of_dense_invariant`): any dense `ℂ`-submodule `𝒟 ≤ dom(Δ^{1/2})`
invariant under the boost modular group `fockDeltaIt hm t = U(Λ₁(-2π t))` is a core for `Δ^{1/2}`
and for `J · Δ^{1/2}`, and symmetrically for `Δ^{-1/2}` and `J · Δ^{-1/2}`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Bounded Strictly Positive Gaussian-Modular Multiplier `T_M` -/

private lemma continuous_gaussModWeight : Continuous gaussModWeight := by
  unfold gaussModWeight; fun_prop

private def gaussModSector {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : SectorLp (onShellMeasure m) true n) : SectorLp (onShellMeasure m) true n :=
  have hf_mem : f ∈ sectorWeightDomain hm n (fun ξ => gaussModWeight (totalRapDual n ξ)) :=
    ((Lp.memLp (rapidityFourierN hm n f.1)).norm.const_mul (Real.sqrt Real.pi * (1 + Real.exp 1))).mono'
      ((Complex.continuous_ofReal.comp (continuous_gaussModWeight.comp (continuous_totalRapDual n))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _))
      (ae_of_all _ fun ξ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussModWeight_pos _).le]
        exact mul_le_mul_of_nonneg_right (gaussModWeight_le _) (norm_nonneg _))
  sectorWeightOp hm n (fun ξ => gaussModWeight (totalRapDual n ξ))
    (fun σ ξ => congr_arg gaussModWeight (totalRapDual_permE3N n σ ξ)) ⟨f, hf_mem⟩

private lemma rapidityFourierN_gaussModSector {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : SectorLp (onShellMeasure m) true n) :
    (rapidityFourierN hm n (gaussModSector hm n f).1 : E3N n → ℂ) =ᵐ[volume]
      fun ξ => (gaussModWeight (totalRapDual n ξ) : ℂ) * rapidityFourierN hm n f.1 ξ :=
  rapidityFourierN_sectorWeightOp hm n (fun ξ => gaussModWeight (totalRapDual n ξ))
    (fun σ ξ => congr_arg gaussModWeight (totalRapDual_permE3N n σ ξ)) _

private lemma norm_gaussModSector_le {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : SectorLp (onShellMeasure m) true n) :
    ‖gaussModSector hm n f‖ ≤ (Real.sqrt Real.pi * (1 + Real.exp 1)) * ‖f‖ := by
  set C := Real.sqrt Real.pi * (1 + Real.exp 1)
  have hC : 0 ≤ C := by positivity
  have hsq : ‖gaussModSector hm n f‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
    change ‖(gaussModSector hm n f).1‖ ^ 2 ≤ (C * ‖f.1‖) ^ 2
    rw [← (rapidityFourierN hm n).norm_map, ← (rapidityFourierN hm n).norm_map,
      lp_norm_sq_eq_integral', mul_pow, lp_norm_sq_eq_integral', ← integral_const_mul]
    refine integral_mono_ae (Lp.memLp _).norm.integrable_sq ((Lp.memLp _).norm.integrable_sq.const_mul _) ?_
    filter_upwards [rapidityFourierN_gaussModSector hm n f] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussModWeight_pos _).le, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gaussModWeight_pos _).le (gaussModWeight_le _) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (gaussModSector hm n f), mul_nonneg hC (norm_nonneg f)]

private lemma gaussModFockOp_summable {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) :
    Summable fun n : ℕ => ‖gaussModSector hm n (Ψ n)‖ ^ 2 := by
  set C := Real.sqrt Real.pi * (1 + Real.exp 1)
  have hC : 0 ≤ C := by positivity
  exact ((bosonicFockHilbert_summable_norm_sq m Ψ).mul_left (C ^ 2)).of_nonneg_of_le
    (fun _ => sq_nonneg _) fun n => by
      have h := norm_gaussModSector_le hm n (Ψ n)
      nlinarith [norm_nonneg (gaussModSector hm n (Ψ n)), mul_nonneg hC (norm_nonneg (Ψ n))]

private def gaussModFockOp {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) : BosonicFockHilbert m :=
  ⟨fun n => gaussModSector hm n (Ψ n), memℓp_gen (by simpa using gaussModFockOp_summable hm Ψ)⟩

private lemma gaussModFockOp_injective {m : ℝ} (hm : 0 < m) {Ψ : BosonicFockHilbert m}
    (h : gaussModFockOp hm Ψ = 0) : Ψ = 0 := by
  refine lp.ext (funext fun n => Subtype.ext ((rapidityFourierN hm n).injective (Lp.ext ?_)))
  have hn : gaussModSector hm n (Ψ n) = 0 := congr_arg (fun x : BosonicFockHilbert m => x n) h
  filter_upwards [rapidityFourierN_gaussModSector hm n (Ψ n),
    Lp.coeFn_zero ℂ 2 (volume : Measure (E3N n))] with ξ hξ hz
  have hzero : rapidityFourierN hm n (gaussModSector hm n (Ψ n)).1 = 0 := by rw [hn]; exact map_zero _
  rw [hzero, hz] at hξ
  have hne : (gaussModWeight (totalRapDual n ξ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (gaussModWeight_pos _).ne'
  change rapidityFourierN hm n (Ψ n).1 ξ = rapidityFourierN hm n (0 : Lp ℂ 2 _) ξ
  rw [map_zero, hz]; exact (mul_eq_zero.mp hξ.symm).resolve_left hne

/-! ### Section 2: Gaussian Mollification Identity on `BosonicFockHilbert m` -/

private lemma sector_gaussian_mollify_inner {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f g : sectorDeltaHalfDomain hm n) :
    (∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) *
      (⟪f.1, fockSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ g.1⟫_ℂ +
       ⟪sectorDeltaHalf hm n f, fockSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ (sectorDeltaHalf hm n g)⟫_ℂ)) =
      ⟪f.1, gaussModSector hm n g.1⟫_ℂ := by
  set φf := rapidityFourierN hm n f.1.1
  set φg := rapidityFourierN hm n g.1.1
  have hδint : Integrable (fun ξ : E3N n => ((fockWeight n ξ ^ 2 : ℝ) : ℂ) * (star (φf ξ) * φg ξ)) volume := by
    refine (L2.integrable_inner (𝕜 := ℂ) (rapidityFourierN hm n (sectorDeltaHalf hm n f).1)
      (rapidityFourierN hm n (sectorDeltaHalf hm n g).1)).congr ?_
    filter_upwards [rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) f,
      rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) g] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def]; push_cast; ring
  have h0int : Integrable (fun ξ : E3N n => star (φf ξ) * φg ξ) volume :=
    (L2.integrable_inner (𝕜 := ℂ) φf φg).congr (ae_of_all _ fun ξ => by
      dsimp only; rw [RCLike.inner_apply, ← Complex.star_def]; ring)
  have hsum_int : Integrable (fun ξ : E3N n => ((1 + fockWeight n ξ ^ 2 : ℝ) : ℂ) * (star (φf ξ) * φg ξ)) volume :=
    (h0int.add hδint).congr (ae_of_all _ fun ξ => by dsimp only [Pi.add_apply]; push_cast; ring)
  have hrow (t : ℝ) :
      ⟪f.1, fockSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ g.1⟫_ℂ +
      ⟪sectorDeltaHalf hm n f, fockSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ (sectorDeltaHalf hm n g)⟫_ℂ =
      ∫ ξ : E3N n, Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) *
        (((1 + fockWeight n ξ ^ 2 : ℝ) : ℂ) * (star (φf ξ) * φg ξ)) := by
    have h1 : ⟪f.1, fockSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ g.1⟫_ℂ =
        ∫ ξ : E3N n, Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) * (star (φf ξ) * φg ξ) := by
      change ⟪f.1.1, fockLpUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ g.1.1⟫_ℂ = _
      rw [← (rapidityFourierN hm n).inner_map_map, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [rapidityFourierN_deltaIt hm n t g.1.1] with ξ hξ
      rw [hξ, RCLike.inner_apply, ← Complex.star_def]; ring
    have h2 : ⟪sectorDeltaHalf hm n f, fockSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ (sectorDeltaHalf hm n g)⟫_ℂ =
        ∫ ξ : E3N n, Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) *
          (((fockWeight n ξ ^ 2 : ℝ) : ℂ) * (star (φf ξ) * φg ξ)) := by
      change ⟪(sectorDeltaHalf hm n f).1, fockLpUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ (sectorDeltaHalf hm n g).1⟫_ℂ = _
      rw [← (rapidityFourierN hm n).inner_map_map, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [rapidityFourierN_deltaIt hm n t (sectorDeltaHalf hm n g).1,
        rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) f,
        rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) g] with ξ h1' h2' h3'
      rw [h1', h2', h3', RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def]; push_cast; ring
    have hi1 : Integrable (fun ξ : E3N n =>
        Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) * (star (φf ξ) * φg ξ)) volume :=
      h0int.norm.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_totalRapDual n))).mul continuous_const)).aestronglyMeasurable.mul
        h0int.aestronglyMeasurable) (ae_of_all _ fun ξ => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hi2 : Integrable (fun ξ : E3N n =>
        Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) *
          (((fockWeight n ξ ^ 2 : ℝ) : ℂ) * (star (φf ξ) * φg ξ))) volume :=
      hδint.norm.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_totalRapDual n))).mul continuous_const)).aestronglyMeasurable.mul
        hδint.aestronglyMeasurable) (ae_of_all _ fun ξ => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    rw [h1, h2, ← integral_add hi1 hi2]
    exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; push_cast; ring)
  simp_rw [hrow, ← integral_const_mul]
  have hprod : Integrable (Function.uncurry fun (t : ℝ) (ξ : E3N n) =>
      (Real.exp (-t ^ 2) : ℂ) * (Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) *
        (((1 + fockWeight n ξ ^ 2 : ℝ) : ℂ) * (star (φf ξ) * φg ξ)))) (volume.prod volume) := by
    have hgauss : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) volume := by
      simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    refine (hgauss.mul_prod hsum_int.norm).mono' ?_ (ae_of_all _ fun ⟨t, ξ⟩ => by
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_exp_ofReal_mul_I, one_mul])
    have hc1 : Continuous fun p : ℝ × E3N n =>
        (Real.exp (-p.1 ^ 2) : ℂ) * Complex.exp (((4 * Real.pi ^ 2 * p.1 * totalRapDual n p.2 : ℝ) : ℂ) * I) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_fst.pow 2).neg)).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_fst).mul ((continuous_totalRapDual n).comp continuous_snd))).mul continuous_const))
    exact (hc1.aestronglyMeasurable.mul hsum_int.aestronglyMeasurable.comp_snd).congr
      (ae_of_all _ fun ⟨t, ξ⟩ => by dsimp only [Function.uncurry, Pi.mul_apply]; ring)
  rw [integral_integral_swap hprod]
  have hinner_eq : ⟪f.1, gaussModSector hm n g.1⟫_ℂ =
      ∫ ξ : E3N n, (gaussModWeight (totalRapDual n ξ) : ℂ) * (star (φf ξ) * φg ξ) := by
    change ⟪f.1.1, (gaussModSector hm n g.1).1⟫_ℂ = _
    rw [← (rapidityFourierN hm n).inner_map_map, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [rapidityFourierN_gaussModSector hm n g.1] with ξ hξ
    rw [hξ, RCLike.inner_apply, ← Complex.star_def]; ring
  rw [hinner_eq]; refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  have hfact : (fun t : ℝ => (Real.exp (-t ^ 2) : ℂ) *
      (Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) *
        (((1 + fockWeight n ξ ^ 2 : ℝ) : ℂ) * (star (φf ξ) * φg ξ)))) =
      fun t => ((Real.exp (-t ^ 2) : ℂ) * Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I)) *
        (((1 + fockWeight n ξ ^ 2 : ℝ) : ℂ) * (star (φf ξ) * φg ξ)) := funext fun t => by ring
  rw [hfact, integral_mul_const, gaussian_boost_fourier (totalRapDual n ξ)]
  have hexp_sq : fockWeight n ξ ^ 2 = Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ) := by
    unfold fockWeight; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp_sq]; unfold gaussModWeight; push_cast; ring

private lemma continuous_sector_boost_inner {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : SectorLp (onShellMeasure m) true n) :
    Continuous fun t : ℝ => ⟪u, fockSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ v⟫_ℂ := by
  have hrew : (fun t : ℝ => ⟪u, fockSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ v⟫_ℂ) =
      fun t => ∫ ξ : E3N n, Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) *
        (star (rapidityFourierN hm n u.1 ξ) * rapidityFourierN hm n v.1 ξ) := funext fun t => by
    change ⟪u.1, fockLpUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ v.1⟫_ℂ = _
    rw [← (rapidityFourierN hm n).inner_map_map, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [rapidityFourierN_deltaIt hm n t v.1] with ξ hξ
    rw [hξ, RCLike.inner_apply, ← Complex.star_def]; ring
  rw [hrew]
  refine continuous_of_dominated (bound := fun ξ => ‖star (rapidityFourierN hm n u.1 ξ) * rapidityFourierN hm n v.1 ξ‖)
    (fun t => (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_totalRapDual n))).mul continuous_const)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _)))
    (fun t => ae_of_all _ fun ξ => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    ((L2.integrable_inner (𝕜 := ℂ) (rapidityFourierN hm n u.1) (rapidityFourierN hm n v.1)).norm.congr
      (ae_of_all _ fun ξ => by dsimp only; rw [RCLike.inner_apply, ← Complex.star_def, mul_comm]))
    (ae_of_all _ fun ξ => (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)).mul continuous_const)

private def fockGaussTerm {m : ℝ} (hm : 0 < m)
    (Φ Ψ : fockDeltaHalfDomain hm) (n : ℕ) (t : ℝ) : ℂ :=
  (Real.exp (-t ^ 2) : ℂ) *
    (⟪Φ.1 n, fockSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ (Ψ.1 n)⟫_ℂ +
     ⟪(fockDeltaHalf hm Φ) n, fockSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ ((fockDeltaHalf hm Ψ) n)⟫_ℂ)

private lemma fockGaussTerm_tsum {m : ℝ} (hm : 0 < m)
    (Φ Ψ : fockDeltaHalfDomain hm) (t : ℝ) :
    (Real.exp (-t ^ 2) : ℂ) *
      (⟪Φ.1, fockDeltaIt hm t Ψ.1⟫_ℂ + ⟪fockDeltaHalf hm Φ, fockDeltaIt hm t (fockDeltaHalf hm Ψ)⟫_ℂ) =
      ∑' n : ℕ, fockGaussTerm hm Φ Ψ n t := by
  have hs1 : Summable fun n : ℕ => ⟪Φ.1 n, (fockDeltaIt hm t Ψ.1) n⟫_ℂ := Summable.of_norm (by
    refine ((bosonicFockHilbert_summable_norm_sq m Φ.1).add
      (bosonicFockHilbert_summable_norm_sq m (fockDeltaIt hm t Ψ.1))).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (Φ.1 n) ((fockDeltaIt hm t Ψ.1) n)
    nlinarith [sq_nonneg (‖Φ.1 n‖ - ‖(fockDeltaIt hm t Ψ.1) n‖)])
  have hs2 : Summable fun n : ℕ => ⟪(fockDeltaHalf hm Φ) n, (fockDeltaIt hm t (fockDeltaHalf hm Ψ)) n⟫_ℂ :=
    Summable.of_norm (by
      refine ((bosonicFockHilbert_summable_norm_sq m (fockDeltaHalf hm Φ)).add
        (bosonicFockHilbert_summable_norm_sq m (fockDeltaIt hm t (fockDeltaHalf hm Ψ)))).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun n => ?_
      have hcs := norm_inner_le_norm (𝕜 := ℂ) ((fockDeltaHalf hm Φ) n) ((fockDeltaIt hm t (fockDeltaHalf hm Ψ)) n)
      nlinarith [sq_nonneg (‖(fockDeltaHalf hm Φ) n‖ - ‖(fockDeltaIt hm t (fockDeltaHalf hm Ψ)) n‖)])
  rw [lp.inner_eq_tsum (𝕜 := ℂ) Φ.1 (fockDeltaIt hm t Ψ.1),
    lp.inner_eq_tsum (𝕜 := ℂ) (fockDeltaHalf hm Φ) (fockDeltaIt hm t (fockDeltaHalf hm Ψ)),
    ← hs1.tsum_add hs2, ← tsum_mul_left]; rfl

private lemma norm_exp_neg_sq_mul_add_le (t : ℝ) (z₁ z₂ : ℂ) (c₁ c₂ : ℝ)
    (h1 : ‖z₁‖ ≤ c₁) (h2 : ‖z₂‖ ≤ c₂) :
    ‖(Real.exp (-t ^ 2) : ℂ) * (z₁ + z₂)‖ ≤ Real.exp (-t ^ 2) * (c₁ + c₂) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left ((norm_add_le z₁ z₂).trans (add_le_add h1 h2)) (Real.exp_pos _).le

private lemma lintegral_enorm_le_of_exp_neg_sq_mul (g : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, ‖g t‖ ≤ Real.exp (-t ^ 2) * C) :
    (∫⁻ t : ℝ, ‖g t‖ₑ) ≤ ENNReal.ofReal ((∫ t : ℝ, Real.exp (-t ^ 2)) * C) := by
  have hgauss : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) volume := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  calc (∫⁻ t : ℝ, ‖g t‖ₑ)
      ≤ ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-t ^ 2) * C) :=
        lintegral_mono fun t => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbd t)
    _ = ENNReal.ofReal (∫ t : ℝ, Real.exp (-t ^ 2) * C) :=
        (ofReal_integral_eq_lintegral_ofReal (hgauss.mul_const C)
          (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le hC)).symm
    _ = ENNReal.ofReal ((∫ t : ℝ, Real.exp (-t ^ 2)) * C) := by rw [integral_mul_const]

private lemma fockGaussTerm_norm_le {m : ℝ} (hm : 0 < m)
    (Φ Ψ : fockDeltaHalfDomain hm) (n : ℕ) (t : ℝ) :
    ‖fockGaussTerm hm Φ Ψ n t‖ ≤ Real.exp (-t ^ 2) *
      (‖Φ.1 n‖ * ‖Ψ.1 n‖ + ‖(fockDeltaHalf hm Φ) n‖ * ‖(fockDeltaHalf hm Ψ) n‖) :=
  norm_exp_neg_sq_mul_add_le t _ _ _ _
    ((norm_inner_le_norm (𝕜 := ℂ) (Φ.1 n) _).trans_eq
      (congr_arg (‖Φ.1 n‖ * ·) ((fockSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩).norm_map (Ψ.1 n))))
    ((norm_inner_le_norm (𝕜 := ℂ) ((fockDeltaHalf hm Φ) n) _).trans_eq
      (congr_arg (‖(fockDeltaHalf hm Φ) n‖ * ·)
        ((fockSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩).norm_map ((fockDeltaHalf hm Ψ) n))))

private lemma fock_gaussian_mollify_inner {m : ℝ} (hm : 0 < m)
    (Φ Ψ : fockDeltaHalfDomain hm) :
    (∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) *
      (⟪Φ.1, fockDeltaIt hm t Ψ.1⟫_ℂ + ⟪fockDeltaHalf hm Φ, fockDeltaIt hm t (fockDeltaHalf hm Ψ)⟫_ℂ)) =
      ⟪Φ.1, gaussModFockOp hm Ψ.1⟫_ℂ := by
  simp_rw [fockGaussTerm_tsum hm Φ Ψ]
  have ha_meas (n : ℕ) : AEStronglyMeasurable (fockGaussTerm hm Φ Ψ n) volume :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.pow 2).neg)).mul
      ((continuous_sector_boost_inner hm n (Φ.1 n) (Ψ.1 n)).add
        (continuous_sector_boost_inner hm n ((fockDeltaHalf hm Φ) n) ((fockDeltaHalf hm Ψ) n)))).aestronglyMeasurable
  have hsum_lint : (∑' n : ℕ, ∫⁻ t : ℝ, ‖fockGaussTerm hm Φ Ψ n t‖ₑ) ≠ ⊤ := by
    let c : ℕ → ℝ := fun n => ‖Φ.1 n‖ * ‖Ψ.1 n‖ + ‖(fockDeltaHalf hm Φ) n‖ * ‖(fockDeltaHalf hm Ψ) n‖
    have hc_nn (n : ℕ) : 0 ≤ c n := add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hcoeff_sum : Summable c := by
      have h1 := (bosonicFockHilbert_summable_norm_sq m Φ.1).add (bosonicFockHilbert_summable_norm_sq m Ψ.1)
      have h2 := (bosonicFockHilbert_summable_norm_sq m (fockDeltaHalf hm Φ)).add
        (bosonicFockHilbert_summable_norm_sq m (fockDeltaHalf hm Ψ))
      refine (h1.add h2).of_nonneg_of_le hc_nn fun n => ?_
      nlinarith [sq_nonneg (‖Φ.1 n‖ - ‖Ψ.1 n‖), sq_nonneg (‖(fockDeltaHalf hm Φ) n‖ - ‖(fockDeltaHalf hm Ψ) n‖)]
    have hterm_le (n : ℕ) : (∫⁻ t : ℝ, ‖fockGaussTerm hm Φ Ψ n t‖ₑ) ≤
        ENNReal.ofReal ((∫ t : ℝ, Real.exp (-t ^ 2)) * c n) :=
      lintegral_enorm_le_of_exp_neg_sq_mul (fockGaussTerm hm Φ Ψ n) (c n) (hc_nn n)
        (fockGaussTerm_norm_le hm Φ Ψ n)
    have hI_nn : 0 ≤ ∫ t : ℝ, Real.exp (-t ^ 2) := integral_nonneg fun _ => (Real.exp_pos _).le
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hI_nn (hc_nn n)) (hcoeff_sum.mul_left _)]
      exact ENNReal.tsum_le_tsum hterm_le)
  rw [MeasureTheory.integral_tsum ha_meas hsum_lint, lp.inner_eq_tsum (𝕜 := ℂ) Φ.1 (gaussModFockOp hm Ψ.1)]
  exact tsum_congr fun n => sector_gaussian_mollify_inner hm n ⟨Φ.1 n, Φ.2.1 n⟩ ⟨Ψ.1 n, Ψ.2.1 n⟩

/-! ### Section 3: Modular Core Theorems for `Δ^{1/2}`, `Δ^{-1/2}`, and `J · Δ^{±1/2}` -/

private def pairHomeo (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    PiLp 2 (fun _ : Fin 2 => E) ≃ₜ E × E where
  toFun u := (u 0, u 1)
  invFun p := WithLp.toLp 2 ![p.1, p.2]
  left_inv u := by ext i; fin_cases i <;> rfl
  right_inv p := rfl
  continuous_toFun := ((PiLp.continuous_apply 2 _ (0 : Fin 2)).prodMk (PiLp.continuous_apply 2 _ (1 : Fin 2)))
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd)

private def linearGraphSubmodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Submodule ℂ E} (T : D →ₗ[ℂ] E) (𝒟 : Submodule ℂ E) (hsub : 𝒟 ≤ D) :
    Submodule ℂ (PiLp 2 (fun _ : Fin 2 => E)) where
  carrier := { u | ∃ h : u 0 ∈ 𝒟, T ⟨u 0, hsub h⟩ = u 1 }
  zero_mem' := ⟨𝒟.zero_mem, by
    change T (0 : D) = 0; exact map_zero T⟩
  add_mem' {u v} := fun ⟨hu, hue⟩ ⟨hv, hve⟩ => ⟨𝒟.add_mem hu hv, by
    change T (⟨u 0, hsub hu⟩ + ⟨v 0, hsub hv⟩) = u 1 + v 1; rw [map_add, hue, hve]⟩
  smul_mem' c {u} := fun ⟨hu, hue⟩ => ⟨𝒟.smul_mem c hu, by
    change T (c • (⟨u 0, hsub hu⟩ : D)) = c • u 1; rw [map_smul, hue]⟩

private lemma closed_graph_core_of_orth_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} (T : D →ₗ[ℂ] E)
    (hclosed : IsClosed { p : E × E | ∃ h : p.1 ∈ D, T ⟨p.1, h⟩ = p.2 })
    (𝒟 : Submodule ℂ E) (hsub : 𝒟 ≤ D)
    (horth_zero : ∀ v : D, (∀ Φ (hΦ : Φ ∈ 𝒟), ⟪Φ, v.1⟫_ℂ + ⟪T ⟨Φ, hsub hΦ⟩, T v⟫_ℂ = 0) → v.1 = 0) :
    closure { p : E × E | ∃ h : p.1 ∈ 𝒟, T ⟨p.1, hsub h⟩ = p.2 } =
      { p : E × E | ∃ h : p.1 ∈ D, T ⟨p.1, h⟩ = p.2 } := by
  let M_𝒟 := (linearGraphSubmodule T 𝒟 hsub).topologicalClosure
  let M_full := linearGraphSubmodule T D le_rfl
  have hM_full_closed : IsClosed (M_full : Set (PiLp 2 (fun _ : Fin 2 => E))) :=
    hclosed.preimage (pairHomeo E).continuous
  have hM_le : M_𝒟 ≤ M_full := (linearGraphSubmodule T 𝒟 hsub).topologicalClosure_minimal
    (fun _ ⟨hu, he⟩ => ⟨hsub hu, he⟩) hM_full_closed
  have hM_eq : M_𝒟 = M_full := by
    refine le_antisymm hM_le fun w hw => ?_
    have : CompleteSpace M_𝒟 := (linearGraphSubmodule T 𝒟 hsub).isClosed_topologicalClosure.completeSpace_coe
    obtain ⟨u, hu, v, hv, hwuv⟩ := M_𝒟.exists_add_mem_mem_orthogonal w
    have hv_full : v ∈ M_full := by
      have : v = w - u := by rw [hwuv]; abel
      rw [this]; exact M_full.sub_mem hw (hM_le hu)
    obtain ⟨hv0, hv1⟩ := hv_full
    have hv0_zero : v 0 = 0 := horth_zero ⟨v 0, hv0⟩ fun Φ hΦ => by
      let x : PiLp 2 (fun _ : Fin 2 => E) := WithLp.toLp 2 ![Φ, T ⟨Φ, hsub hΦ⟩]
      have hx : x ∈ M_𝒟 := (linearGraphSubmodule T 𝒟 hsub).le_topologicalClosure ⟨hΦ, rfl⟩
      have h0 : ⟪x, v⟫_ℂ = 0 := (Submodule.mem_orthogonal M_𝒟 v).mp hv x hx
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
      simpa only [x, Matrix.cons_val_zero, Matrix.cons_val_one, hv1] using h0
    have hv1_zero : v 1 = 0 := by
      rw [← hv1]; have hz : (⟨v 0, hv0⟩ : D) = 0 := Subtype.ext hv0_zero; rw [hz, map_zero]
    have hv_zero : v = 0 := by ext i; fin_cases i; exact hv0_zero; exact hv1_zero
    rw [hwuv, hv_zero, add_zero]; exact hu
  have himg := congr_arg (fun s : Set (PiLp 2 (fun _ : Fin 2 => E)) => (pairHomeo E) '' s)
    (congr_arg SetLike.coe hM_eq)
  change (pairHomeo E) '' closure (linearGraphSubmodule T 𝒟 hsub : Set _) =
    (pairHomeo E) '' (M_full : Set _) at himg
  rw [(pairHomeo E).image_closure] at himg
  have h1 : (pairHomeo E) '' (linearGraphSubmodule T 𝒟 hsub : Set _) =
      { p : E × E | ∃ h : p.1 ∈ 𝒟, T ⟨p.1, hsub h⟩ = p.2 } := by
    ext ⟨x, y⟩; constructor
    · rintro ⟨u, ⟨hu, he⟩, hxy⟩; rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩; exact ⟨hu, he⟩
    · rintro ⟨hx, he⟩; exact ⟨(pairHomeo E).symm (x, y), ⟨hx, he⟩, rfl⟩
  have h2 : (pairHomeo E) '' (M_full : Set _) = { p : E × E | ∃ h : p.1 ∈ D, T ⟨p.1, h⟩ = p.2 } := by
    ext ⟨x, y⟩; constructor
    · rintro ⟨u, ⟨hu, he⟩, hxy⟩; rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩; exact ⟨hu, he⟩
    · rintro ⟨hx, he⟩; exact ⟨(pairHomeo E).symm (x, y), ⟨hx, he⟩, rfl⟩
  rw [h1, h2] at himg; exact himg

private lemma eq_zero_of_inner_dense_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S : Set E} (hS : Dense S) {w : E} (hw : ∀ x ∈ S, ⟪x, w⟫_ℂ = 0) : w = 0 :=
  (inner_self_eq_zero (𝕜 := ℂ)).mp
    ((isClosed_eq (continuous_id.inner continuous_const) continuous_const).closure_subset_iff.mpr hw (hS w))

private lemma fock_orth_deltaHalf_eq_zero {m : ℝ} (hm : 0 < m)
    (𝒟 : Submodule ℂ (BosonicFockHilbert m)) (hsub : 𝒟 ≤ fockDeltaHalfDomain hm)
    (hdense : Dense (𝒟 : Set (BosonicFockHilbert m)))
    (hinv : ∀ (t : ℝ) (Φ : BosonicFockHilbert m), Φ ∈ 𝒟 → fockDeltaIt hm t Φ ∈ 𝒟)
    (v : fockDeltaHalfDomain hm)
    (horth_D : ∀ Φ (hΦ : Φ ∈ 𝒟),
      ⟪Φ, v.1⟫_ℂ + ⟪fockDeltaHalf hm ⟨Φ, hsub hΦ⟩, fockDeltaHalf hm v⟫_ℂ = 0) :
    v.1 = 0 := by
  have hT0 : gaussModFockOp hm v.1 = 0 :=
    eq_zero_of_inner_dense_zero hdense fun Φ hΦ => by
      rw [← fock_gaussian_mollify_inner hm ⟨Φ, hsub hΦ⟩ v]
      refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
      have h0 := horth_D (fockDeltaIt hm (-t) Φ) (hinv (-t) Φ hΦ)
      have hsh (A B : BosonicFockHilbert m) : ⟪fockDeltaIt hm (-t) A, B⟫_ℂ = ⟪A, fockDeltaIt hm t B⟫_ℂ :=
        ((fockDeltaIt hm t).inner_map_map (fockDeltaIt hm (-t) A) B).symm.trans
          (by rw [← fockDeltaIt_add, add_neg_cancel, fockDeltaIt_zero])
      have hcomm : fockDeltaHalf hm ⟨fockDeltaIt hm (-t) Φ, hsub (hinv (-t) Φ hΦ)⟩ =
          fockDeltaIt hm (-t) (fockDeltaHalf hm ⟨Φ, hsub hΦ⟩) :=
        (congr_arg (fockDeltaHalf hm) (Subtype.ext rfl)).trans (fockDeltaHalf_fockDeltaIt hm (-t) ⟨Φ, hsub hΦ⟩)
      have h1 : ⟪Φ, fockDeltaIt hm t v.1⟫_ℂ = ⟪fockDeltaIt hm (-t) Φ, v.1⟫_ℂ := (hsh Φ v.1).symm
      have h2 : ⟪fockDeltaHalf hm ⟨Φ, hsub hΦ⟩, fockDeltaIt hm t (fockDeltaHalf hm v)⟫_ℂ =
          ⟪fockDeltaHalf hm ⟨fockDeltaIt hm (-t) Φ, hsub (hinv (-t) Φ hΦ)⟩, fockDeltaHalf hm v⟫_ℂ :=
        (hsh (fockDeltaHalf hm ⟨Φ, hsub hΦ⟩) (fockDeltaHalf hm v)).symm.trans
          (congr_arg (fun x : BosonicFockHilbert m => ⟪x, fockDeltaHalf hm v⟫_ℂ) hcomm.symm)
      exact (congr_arg ((Real.exp (-t ^ 2) : ℂ) * ·) ((congr_arg₂ (· + ·) h1 h2).trans h0)).trans (mul_zero _)
  exact gaussModFockOp_injective hm hT0

/-- **Fock-Space Modular Core Criterion for `Δ^{1/2}`:**
Every dense `fockDeltaIt`-invariant `ℂ`-submodule `𝒟 ≤ dom(Δ^{1/2})` is a core for `Δ^{1/2}`. -/
theorem fockDeltaHalf_core_of_dense_invariant {m : ℝ} (hm : 0 < m)
    (𝒟 : Submodule ℂ (BosonicFockHilbert m)) (hsub : 𝒟 ≤ fockDeltaHalfDomain hm)
    (hdense : Dense (𝒟 : Set (BosonicFockHilbert m)))
    (hinv : ∀ (t : ℝ) (Φ : BosonicFockHilbert m), Φ ∈ 𝒟 → fockDeltaIt hm t Φ ∈ 𝒟) :
    closure { p : BosonicFockHilbert m × BosonicFockHilbert m |
        ∃ h : p.1 ∈ 𝒟, fockDeltaHalf hm ⟨p.1, hsub h⟩ = p.2 } =
      { p : BosonicFockHilbert m × BosonicFockHilbert m |
        ∃ h : p.1 ∈ fockDeltaHalfDomain hm, fockDeltaHalf hm ⟨p.1, h⟩ = p.2 } :=
  closed_graph_core_of_orth_eq_zero (fockDeltaHalf hm) (fockDeltaHalf_closed hm) 𝒟 hsub
    (fock_orth_deltaHalf_eq_zero hm 𝒟 hsub hdense hinv)

private lemma closure_eq_of_homeo_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A B : Set X} {A' B' : Set Y}
    (hcl : closure A = B) (hA : e '' A = A') (hB : e '' B = B') :
    closure A' = B' := by
  rw [← hA, ← e.image_closure, hcl, hB]

/-- **Fock-Space Core Criterion for `J · Δ^{1/2}`:**
Every dense `fockDeltaIt`-invariant `ℂ`-submodule `𝒟 ≤ dom(Δ^{1/2})` is a core for `J · Δ^{1/2}`. -/
theorem fockWedgeConjDeltaHalf_core_of_dense_invariant {m : ℝ} (hm : 0 < m)
    (𝒟 : Submodule ℂ (BosonicFockHilbert m)) (hsub : 𝒟 ≤ fockDeltaHalfDomain hm)
    (hdense : Dense (𝒟 : Set (BosonicFockHilbert m)))
    (hinv : ∀ (t : ℝ) (Φ : BosonicFockHilbert m), Φ ∈ 𝒟 → fockDeltaIt hm t Φ ∈ 𝒟) :
    closure { p : BosonicFockHilbert m × BosonicFockHilbert m |
        ∃ h : p.1 ∈ 𝒟, wedgeConjFock hm (fockDeltaHalf hm ⟨p.1, hsub h⟩) = p.2 } =
      { p : BosonicFockHilbert m × BosonicFockHilbert m |
        ∃ h : p.1 ∈ fockDeltaHalfDomain hm, wedgeConjFock hm (fockDeltaHalf hm ⟨p.1, h⟩) = p.2 } := by
  let eJ : (BosonicFockHilbert m × BosonicFockHilbert m) ≃ₜ (BosonicFockHilbert m × BosonicFockHilbert m) :=
    (Homeomorph.refl _).prodCongr (wedgeConjFock hm).toHomeomorph
  refine closure_eq_of_homeo_image eJ (fockDeltaHalf_core_of_dense_invariant hm 𝒟 hsub hdense hinv) ?_ ?_
  · ext ⟨x, y⟩; constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hab⟩, hxy⟩
      have hxa : a = x := congr_arg Prod.fst hxy
      have hyb : wedgeConjFock hm b = y := congr_arg Prod.snd hxy
      subst hxa; exact ⟨ha, (congr_arg (wedgeConjFock hm) hab).trans hyb⟩
    · rintro ⟨hx, hxy⟩
      exact ⟨(x, fockDeltaHalf hm ⟨x, hsub hx⟩), ⟨hx, rfl⟩, Prod.ext rfl hxy⟩
  · ext ⟨x, y⟩; constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hab⟩, hxy⟩
      have hxa : a = x := congr_arg Prod.fst hxy
      have hyb : wedgeConjFock hm b = y := congr_arg Prod.snd hxy
      subst hxa; exact ⟨ha, (congr_arg (wedgeConjFock hm) hab).trans hyb⟩
    · rintro ⟨hx, hxy⟩
      exact ⟨(x, fockDeltaHalf hm ⟨x, hx⟩), ⟨hx, rfl⟩, Prod.ext rfl hxy⟩

private lemma image_prodCongr_involutive_graph {X : Type*} [TopologicalSpace X] (e : X ≃ₜ X)
    (he : ∀ x, e (e x) = x) (P : X → Prop) (P' : X → Prop)
    (f : ∀ x, P x → X) (f' : ∀ x, P' x → X)
    (hP : ∀ x, P x → P' (e x)) (hP' : ∀ x, P' x → P (e x))
    (hf : ∀ x (hx : P x), e (f x hx) = f' (e x) (hP x hx))
    (hf' : ∀ x (hx : P' x), e (f' x hx) = f (e x) (hP' x hx)) :
    (e.prodCongr e) '' { p : X × X | ∃ h : P p.1, f p.1 h = p.2 } =
      { p : X × X | ∃ h : P' p.1, f' p.1 h = p.2 } := by
  ext ⟨x, y⟩; constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hab⟩, hxy⟩
    dsimp only at ha hab
    have hxa : e a = x := congr_arg Prod.fst hxy
    have hyb : e b = y := congr_arg Prod.snd hxy
    subst hxa; exact ⟨hP a ha, (hf a ha).symm.trans ((congr_arg e hab).trans hyb)⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨(e x, e y), ⟨hP' x hx, (hf' x hx).symm.trans (congr_arg e hxy)⟩, Prod.ext (he x) (he y)⟩

/-- **Fock-Space Core Criterion for `J · Δ^{-1/2}` (Left-Wedge Modular Operator):**
Every dense `fockDeltaIt`-invariant `ℂ`-submodule `𝒟' ≤ dom(Δ^{-1/2})` is a core for `J · Δ^{-1/2}`. -/
theorem fockWedgeConjDeltaInvHalf_core_of_dense_invariant {m : ℝ} (hm : 0 < m)
    (𝒟' : Submodule ℂ (BosonicFockHilbert m)) (hsub' : 𝒟' ≤ fockDeltaInvHalfDomain hm)
    (hdense' : Dense (𝒟' : Set (BosonicFockHilbert m)))
    (hinv' : ∀ (t : ℝ) (Φ : BosonicFockHilbert m), Φ ∈ 𝒟' → fockDeltaIt hm t Φ ∈ 𝒟') :
    closure { p : BosonicFockHilbert m × BosonicFockHilbert m |
        ∃ h : p.1 ∈ 𝒟', wedgeConjFock hm (fockDeltaInvHalf hm ⟨p.1, hsub' h⟩) = p.2 } =
      { p : BosonicFockHilbert m × BosonicFockHilbert m |
        ∃ h : p.1 ∈ fockDeltaInvHalfDomain hm, wedgeConjFock hm (fockDeltaInvHalf hm ⟨p.1, h⟩) = p.2 } := by
  let 𝒟 : Submodule ℂ (BosonicFockHilbert m) :=
    { carrier := { Φ | wedgeConjFock hm Φ ∈ 𝒟' }
      zero_mem' := by simp [map_zero, 𝒟'.zero_mem]
      add_mem' := fun ha hb => by simpa [map_add] using 𝒟'.add_mem ha hb
      smul_mem' := fun c _ ha => by simpa [map_smulₛₗ] using 𝒟'.smul_mem (starRingEnd ℂ c) ha }
  have hsub : 𝒟 ≤ fockDeltaHalfDomain hm := fun Φ hΦ => by
    have h := wedgeConjFock_mem_deltaHalfDomain_of_inv hm (hsub' hΦ)
    rwa [wedgeConjFock_involutive] at h
  have hdense : Dense (𝒟 : Set (BosonicFockHilbert m)) := fun Ψ => by
    have hcl := hdense' (wedgeConjFock hm Ψ)
    have hmem : Ψ ∈ (wedgeConjFock hm).toHomeomorph '' closure (𝒟' : Set (BosonicFockHilbert m)) :=
      ⟨wedgeConjFock hm Ψ, hcl, wedgeConjFock_involutive hm Ψ⟩
    rw [(wedgeConjFock hm).toHomeomorph.image_closure] at hmem
    have hset : (wedgeConjFock hm).toHomeomorph '' (𝒟' : Set (BosonicFockHilbert m)) = (𝒟 : Set (BosonicFockHilbert m)) := by
      ext Φ; constructor
      · rintro ⟨χ, hχ, rfl⟩; show wedgeConjFock hm (wedgeConjFock hm χ) ∈ 𝒟'; rwa [wedgeConjFock_involutive]
      · intro hΦ; exact ⟨wedgeConjFock hm Φ, hΦ, wedgeConjFock_involutive hm Φ⟩
    rwa [hset] at hmem
  have hinv : ∀ (t : ℝ) (Φ : BosonicFockHilbert m), Φ ∈ 𝒟 → fockDeltaIt hm t Φ ∈ 𝒟 := fun t Φ hΦ => by
    show wedgeConjFock hm (fockDeltaIt hm t Φ) ∈ 𝒟'
    rw [wedgeConjFock_comm_fockDeltaIt]; exact hinv' t _ hΦ
  let eJ := (wedgeConjFock hm).toHomeomorph
  refine closure_eq_of_homeo_image (eJ.prodCongr eJ)
    (fockWedgeConjDeltaHalf_core_of_dense_invariant hm 𝒟 hsub hdense hinv) ?_ ?_
  · exact image_prodCongr_involutive_graph eJ (wedgeConjFock_involutive hm)
      (fun x => x ∈ 𝒟) (fun x => x ∈ 𝒟')
      (fun x hx => wedgeConjFock hm (fockDeltaHalf hm ⟨x, hsub hx⟩))
      (fun x hx => wedgeConjFock hm (fockDeltaInvHalf hm ⟨x, hsub' hx⟩))
      (fun _ hx => hx)
      (fun x hx => by show wedgeConjFock hm (wedgeConjFock hm x) ∈ 𝒟'; rwa [wedgeConjFock_involutive])
      (fun x hx =>
        (congr_arg (wedgeConjFock hm) (wedgeConjFock_deltaHalf_eq hm ⟨x, hsub hx⟩)).trans
          (congr_arg (wedgeConjFock hm) (congr_arg (fockDeltaInvHalf hm) (Subtype.ext rfl))))
      (fun x hx =>
        (congr_arg (wedgeConjFock hm) (wedgeConjFock_deltaInvHalf_eq hm ⟨x, hsub' hx⟩)).trans
          (congr_arg (wedgeConjFock hm) (congr_arg (fockDeltaHalf hm) (Subtype.ext rfl))))
  · exact image_prodCongr_involutive_graph eJ (wedgeConjFock_involutive hm)
      (fun x => x ∈ fockDeltaHalfDomain hm) (fun x => x ∈ fockDeltaInvHalfDomain hm)
      (fun x hx => wedgeConjFock hm (fockDeltaHalf hm ⟨x, hx⟩))
      (fun x hx => wedgeConjFock hm (fockDeltaInvHalf hm ⟨x, hx⟩))
      (fun _ hx => wedgeConjFock_mem_deltaInvHalfDomain hm hx)
      (fun _ hx => wedgeConjFock_mem_deltaHalfDomain_of_inv hm hx)
      (fun x hx => congr_arg (wedgeConjFock hm) (wedgeConjFock_deltaHalf_eq hm ⟨x, hx⟩))
      (fun x hx => congr_arg (wedgeConjFock hm) (wedgeConjFock_deltaInvHalf_eq hm ⟨x, hx⟩))

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
