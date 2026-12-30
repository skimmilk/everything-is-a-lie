/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracFockModular4D
import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.OneParticleBW4D

/-!
# Gaussian-Mollification Core Criterion for Fermionic `Δ^{1/2}`, `Δ^{-1/2}`, and `J · Δ^{±1/2}`

Proves the fermionic Fock-space modular core criteria
(`diracFockDeltaHalf_core_of_dense_invariant`, `diracFockWedgeConjDeltaHalf_core_of_dense_invariant`,
`diracFockWedgeConjDeltaInvHalf_core_of_dense_invariant`): any dense `ℂ`-submodule
`𝒟 ≤ dom(Δ^{1/2})` invariant under `diracFockDeltaIt hm t = U(Λ₁(-2π t))` is a core for `Δ^{1/2}`
and `J · Δ^{1/2}`, and symmetrically for `Δ^{-1/2}` and `J · Δ^{-1/2}`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Bounded Strictly Positive Gaussian-Modular Multiplier `T_M` -/

private lemma continuous_gaussModWeight_dirac : Continuous gaussModWeight := by
  unfold gaussModWeight; fun_prop

private def diracGaussModSector {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : SectorLp (diracModeMeasure m) false n) : SectorLp (diracModeMeasure m) false n :=
  have hf_mem : f ∈ diracSectorWeightDomain hm n (fun ξ => gaussModWeight (totalRapDual n ξ)) := fun bs =>
    ((Lp.memLp (diracRapidityFourierN hm n f.1 bs)).norm.const_mul (Real.sqrt Real.pi * (1 + Real.exp 1))).mono'
      ((Complex.continuous_ofReal.comp (continuous_gaussModWeight_dirac.comp (continuous_totalRapDual n))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _))
      (ae_of_all _ fun ξ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussModWeight_pos _).le]
        exact mul_le_mul_of_nonneg_right (gaussModWeight_le _) (norm_nonneg _))
  diracSectorWeightOp hm n (fun ξ => gaussModWeight (totalRapDual n ξ))
    (fun σ ξ => congr_arg gaussModWeight (totalRapDual_permE3N n σ ξ)) ⟨f, hf_mem⟩

private lemma diracRapidityFourierN_gaussModSector {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : SectorLp (diracModeMeasure m) false n) (bs : Fin n → Bool × Fin 2) :
    (diracRapidityFourierN hm n (diracGaussModSector hm n f).1 bs : E3N n → ℂ) =ᵐ[volume]
      fun ξ => (gaussModWeight (totalRapDual n ξ) : ℂ) * diracRapidityFourierN hm n f.1 bs ξ :=
  diracRapidityFourierN_sectorWeightOp hm n (fun ξ => gaussModWeight (totalRapDual n ξ))
    (fun σ ξ => congr_arg gaussModWeight (totalRapDual_permE3N n σ ξ)) _ bs

private lemma norm_diracGaussModSector_le {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : SectorLp (diracModeMeasure m) false n) :
    ‖diracGaussModSector hm n f‖ ≤ (Real.sqrt Real.pi * (1 + Real.exp 1)) * ‖f‖ := by
  set C := Real.sqrt Real.pi * (1 + Real.exp 1)
  have hC : 0 ≤ C := by positivity
  have hsq : ‖diracGaussModSector hm n f‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
    change ‖(diracGaussModSector hm n f).1‖ ^ 2 ≤ (C * ‖f.1‖) ^ 2
    rw [← (diracRapidityFourierN hm n).norm_map, ← (diracRapidityFourierN hm n).norm_map,
      PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun bs _ => ?_
    rw [lp_norm_sq_eq_integral', lp_norm_sq_eq_integral', ← integral_const_mul]
    refine integral_mono_ae (Lp.memLp _).norm.integrable_sq ((Lp.memLp _).norm.integrable_sq.const_mul _) ?_
    filter_upwards [diracRapidityFourierN_gaussModSector hm n f bs] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussModWeight_pos _).le, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gaussModWeight_pos _).le (gaussModWeight_le _) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (diracGaussModSector hm n f), mul_nonneg hC (norm_nonneg f)]

private lemma diracGaussModFockOp_summable {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) :
    Summable fun n : ℕ => ‖diracGaussModSector hm n (Ψ n)‖ ^ 2 := by
  set C := Real.sqrt Real.pi * (1 + Real.exp 1)
  have hC : 0 ≤ C := by positivity
  exact ((fermionicFockHilbert_summable_norm_sq m Ψ).mul_left (C ^ 2)).of_nonneg_of_le
    (fun _ => sq_nonneg _) fun n => by
      have h := norm_diracGaussModSector_le hm n (Ψ n)
      nlinarith [norm_nonneg (diracGaussModSector hm n (Ψ n)), mul_nonneg hC (norm_nonneg (Ψ n))]

private def diracGaussModFockOp {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) : FermionicFockHilbert m :=
  ⟨fun n => diracGaussModSector hm n (Ψ n), memℓp_gen (by simpa using diracGaussModFockOp_summable hm Ψ)⟩

private lemma diracGaussModFockOp_injective {m : ℝ} (hm : 0 < m) {Ψ : FermionicFockHilbert m}
    (h : diracGaussModFockOp hm Ψ = 0) : Ψ = 0 := by
  have hsec0 (n : ℕ) : (Ψ n).1 = 0 := (diracRapidityFourierN hm n).injective (by
    rw [map_zero]; ext bs : 1; apply Lp.ext
    filter_upwards [diracRapidityFourierN_gaussModSector hm n (Ψ n) bs,
      Lp.coeFn_zero ℂ 2 (volume : Measure (E3N n))] with ξ h1 h0
    have hsec : (diracGaussModSector hm n (Ψ n)).1 = 0 :=
      (congr_arg Subtype.val (congr_arg (fun Φ : FermionicFockHilbert m => Φ n) h)).trans
        (congr_arg Subtype.val (congr_fun (lp.coeFn_zero (fun k => SectorLp (diracModeMeasure m) false k) 2) n))
    rw [hsec, map_zero, PiLp.zero_apply, h0] at h1
    have hmul : (gaussModWeight (totalRapDual n ξ) : ℂ) * diracRapidityFourierN hm n (Ψ n).1 bs ξ = 0 := h1.symm
    have hpos : (gaussModWeight (totalRapDual n ξ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (gaussModWeight_pos _).ne'
    change diracRapidityFourierN hm n (Ψ n).1 bs ξ = (0 : Lp ℂ 2 (volume : Measure (E3N n))) ξ
    rw [h0]; exact (mul_eq_zero.mp hmul).resolve_left hpos)
  exact lp.ext (funext fun n => (Subtype.ext (hsec0 n)).trans
    (congr_fun (lp.coeFn_zero (fun k => SectorLp (diracModeMeasure m) false k) 2) n).symm)

/-! ### Section 2: Gaussian Mollification Identity on `FermionicFockHilbert m` -/

private lemma dirac_sector_boost_inner_eq {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : SectorLp (diracModeMeasure m) false n) (t : ℝ) :
    ⟪u, diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ v⟫_ℂ =
      ∑ bs : Fin n → Bool × Fin 2, ∫ ξ : E3N n,
        Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) *
          (star (diracRapidityFourierN hm n u.1 bs ξ) * diracRapidityFourierN hm n v.1 bs ξ) := by
  change ⟪u.1, diracLpUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ v.1⟫_ℂ = _
  rw [← (diracRapidityFourierN hm n).inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun bs _ => ?_
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [diracRapidityFourierN_deltaIt hm n t v.1 bs] with ξ hξ
  rw [hξ, RCLike.inner_apply, ← Complex.star_def]; ring

private lemma dirac_sector_boost_delta_eq {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f g : diracSectorDeltaHalfDomain hm n) (t : ℝ) :
    ⟪diracSectorDeltaHalf hm n f, diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ (diracSectorDeltaHalf hm n g)⟫_ℂ =
      ∑ bs : Fin n → Bool × Fin 2, ∫ ξ : E3N n,
        Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) *
          (((fockWeight n ξ ^ 2 : ℝ) : ℂ) *
            (star (diracRapidityFourierN hm n f.1.1 bs ξ) * diracRapidityFourierN hm n g.1.1 bs ξ)) := by
  rw [dirac_sector_boost_inner_eq hm n (diracSectorDeltaHalf hm n f) (diracSectorDeltaHalf hm n g) t]
  refine Finset.sum_congr rfl fun bs _ => integral_congr_ae ?_
  filter_upwards [diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) f bs,
    diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) g bs] with ξ h1' h2'
  rw [h1', h2', star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, Complex.ofReal_pow]; ring

private lemma integrable_exp_totalRapDual_mul {n : ℕ} (t : ℝ) {g : E3N n → ℂ} (hg : Integrable g volume) :
    Integrable (fun ξ : E3N n =>
      Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) * g ξ) volume :=
  hg.norm.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_totalRapDual n))).mul continuous_const)).aestronglyMeasurable.mul
    hg.aestronglyMeasurable) (ae_of_all _ fun ξ => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])

private lemma dirac_sector_pair_integrable {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f g : diracSectorDeltaHalfDomain hm n) (bs : Fin n → Bool × Fin 2) :
    Integrable (fun ξ : E3N n =>
      star (diracRapidityFourierN hm n f.1.1 bs ξ) * diracRapidityFourierN hm n g.1.1 bs ξ) volume ∧
    Integrable (fun ξ : E3N n =>
      ((fockWeight n ξ ^ 2 : ℝ) : ℂ) *
        (star (diracRapidityFourierN hm n f.1.1 bs ξ) * diracRapidityFourierN hm n g.1.1 bs ξ)) volume :=
  ⟨(L2.integrable_inner (𝕜 := ℂ) (diracRapidityFourierN hm n f.1.1 bs) (diracRapidityFourierN hm n g.1.1 bs)).congr
      (ae_of_all _ fun ξ => by dsimp only; rw [RCLike.inner_apply, ← Complex.star_def]; ring),
   (L2.integrable_inner (𝕜 := ℂ) (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n f).1 bs)
      (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n g).1 bs)).congr (by
      filter_upwards [diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) f bs,
        diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) g bs] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def, Complex.ofReal_pow]; ring)⟩

private lemma dirac_sector_boost_row {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f g : diracSectorDeltaHalfDomain hm n) (t : ℝ) :
    ⟪f.1, diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ g.1⟫_ℂ +
    ⟪diracSectorDeltaHalf hm n f, diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ (diracSectorDeltaHalf hm n g)⟫_ℂ =
    ∫ ξ : E3N n, Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) *
      (((1 + fockWeight n ξ ^ 2 : ℝ) : ℂ) *
        ∑ bs : Fin n → Bool × Fin 2, star (diracRapidityFourierN hm n f.1.1 bs ξ) * diracRapidityFourierN hm n g.1.1 bs ξ) := by
  have hi1 (bs : Fin n → Bool × Fin 2) := integrable_exp_totalRapDual_mul t (dirac_sector_pair_integrable hm n f g bs).1
  have hi2 (bs : Fin n → Bool × Fin 2) := integrable_exp_totalRapDual_mul t (dirac_sector_pair_integrable hm n f g bs).2
  rw [dirac_sector_boost_inner_eq hm n f.1 g.1 t, dirac_sector_boost_delta_eq hm n f g t,
    ← integral_finsetSum Finset.univ fun bs _ => hi1 bs, ← integral_finsetSum Finset.univ fun bs _ => hi2 bs,
    ← integral_add (integrable_finsetSum Finset.univ fun bs _ => hi1 bs) (integrable_finsetSum Finset.univ fun bs _ => hi2 bs)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only; rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun bs _ => by rw [Complex.ofReal_add, Complex.ofReal_one]; ring

private lemma dirac_sector_gaussian_mollify_inner {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f g : diracSectorDeltaHalfDomain hm n) :
    (∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) *
      (⟪f.1, diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ g.1⟫_ℂ +
       ⟪diracSectorDeltaHalf hm n f, diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ (diracSectorDeltaHalf hm n g)⟫_ℂ)) =
      ⟪f.1, diracGaussModSector hm n g.1⟫_ℂ := by
  let φf := diracRapidityFourierN hm n f.1.1
  let φg := diracRapidityFourierN hm n g.1.1
  have h0int (bs : Fin n → Bool × Fin 2) : Integrable (fun ξ : E3N n => star (φf bs ξ) * φg bs ξ) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (φf bs) (φg bs)).congr (ae_of_all _ fun ξ => by
      dsimp only; rw [RCLike.inner_apply, ← Complex.star_def]; ring)
  have hδint (bs : Fin n → Bool × Fin 2) :
      Integrable (fun ξ : E3N n => ((fockWeight n ξ ^ 2 : ℝ) : ℂ) * (star (φf bs ξ) * φg bs ξ)) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n f).1 bs)
      (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n g).1 bs)).congr (by
      filter_upwards [diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) f bs,
        diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) g bs] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def, Complex.ofReal_pow]; ring)
  have hsum_int : Integrable (fun ξ : E3N n =>
      ((1 + fockWeight n ξ ^ 2 : ℝ) : ℂ) * ∑ bs : Fin n → Bool × Fin 2, star (φf bs ξ) * φg bs ξ) volume :=
    (integrable_finsetSum Finset.univ fun bs _ => (h0int bs).add (hδint bs)).congr (ae_of_all _ fun ξ => by
      dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun bs _ => ?_
      dsimp only [Pi.add_apply]; rw [Complex.ofReal_add, Complex.ofReal_one]; ring)
  simp_rw [dirac_sector_boost_row hm n f g, ← integral_const_mul]
  have hprod : Integrable (Function.uncurry fun (t : ℝ) (ξ : E3N n) =>
      (Real.exp (-t ^ 2) : ℂ) * (Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) *
        (((1 + fockWeight n ξ ^ 2 : ℝ) : ℂ) * ∑ bs : Fin n → Bool × Fin 2, star (φf bs ξ) * φg bs ξ))) (volume.prod volume) := by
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
  have hinner_eq : ⟪f.1, diracGaussModSector hm n g.1⟫_ℂ =
      ∫ ξ : E3N n, (gaussModWeight (totalRapDual n ξ) : ℂ) * ∑ bs : Fin n → Bool × Fin 2, star (φf bs ξ) * φg bs ξ := by
    change ⟪f.1.1, (diracGaussModSector hm n g.1).1⟫_ℂ = _
    rw [← (diracRapidityFourierN hm n).inner_map_map, PiLp.inner_apply]
    have hterm (bs : Fin n → Bool × Fin 2) : ⟪φf bs, diracRapidityFourierN hm n (diracGaussModSector hm n g.1).1 bs⟫_ℂ =
        ∫ ξ : E3N n, (gaussModWeight (totalRapDual n ξ) : ℂ) * (star (φf bs ξ) * φg bs ξ) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [diracRapidityFourierN_gaussModSector hm n g.1 bs] with ξ hξ
      rw [hξ, RCLike.inner_apply, ← Complex.star_def]; ring
    have hint_g (bs : Fin n → Bool × Fin 2) : Integrable (fun ξ : E3N n =>
        (gaussModWeight (totalRapDual n ξ) : ℂ) * (star (φf bs ξ) * φg bs ξ)) volume :=
      ((h0int bs).norm.const_mul (Real.sqrt Real.pi * (1 + Real.exp 1))).mono'
        ((Complex.continuous_ofReal.comp (continuous_gaussModWeight_dirac.comp (continuous_totalRapDual n))).aestronglyMeasurable.mul
          (h0int bs).aestronglyMeasurable) (ae_of_all _ fun ξ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussModWeight_pos _).le]
          exact mul_le_mul_of_nonneg_right (gaussModWeight_le _) (norm_nonneg _))
    rw [Finset.sum_congr rfl fun bs _ => hterm bs, ← integral_finsetSum Finset.univ fun bs _ => hint_g bs]
    exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; rw [Finset.mul_sum])
  rw [hinner_eq]; refine integral_congr_ae (ae_of_all _ fun ξ => ?_); dsimp only
  have hfact : (fun t : ℝ => (Real.exp (-t ^ 2) : ℂ) *
      (Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) *
        (((1 + fockWeight n ξ ^ 2 : ℝ) : ℂ) * ∑ bs, star (φf bs ξ) * φg bs ξ))) =
      fun t => ((Real.exp (-t ^ 2) : ℂ) * Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I)) *
        (((1 + fockWeight n ξ ^ 2 : ℝ) : ℂ) * ∑ bs, star (φf bs ξ) * φg bs ξ) := funext fun t => by ring
  rw [hfact, integral_mul_const, gaussian_boost_fourier (totalRapDual n ξ)]
  have hexp_sq : fockWeight n ξ ^ 2 = Real.exp (4 * Real.pi ^ 2 * totalRapDual n ξ) := by
    unfold fockWeight; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp_sq]; unfold gaussModWeight; push_cast; ring

private lemma continuous_dirac_sector_boost_inner {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u v : SectorLp (diracModeMeasure m) false n) :
    Continuous fun t : ℝ => ⟪u, diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ v⟫_ℂ := by
  have hrew : (fun t : ℝ => ⟪u, diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ v⟫_ℂ) =
      fun t => ∑ bs : Fin n → Bool × Fin 2, ∫ ξ : E3N n,
        Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) *
          (star (diracRapidityFourierN hm n u.1 bs ξ) * diracRapidityFourierN hm n v.1 bs ξ) := funext fun t => by
    change ⟪u.1, diracLpUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ v.1⟫_ℂ = _
    rw [← (diracRapidityFourierN hm n).inner_map_map, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun bs _ => ?_
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [diracRapidityFourierN_deltaIt hm n t v.1 bs] with ξ hξ
    rw [hξ, RCLike.inner_apply, ← Complex.star_def]; ring
  rw [hrew]; refine continuous_finsetSum Finset.univ fun bs _ => ?_
  refine continuous_of_dominated
    (bound := fun ξ => ‖star (diracRapidityFourierN hm n u.1 bs ξ) * diracRapidityFourierN hm n v.1 bs ξ‖)
    (fun t => (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_totalRapDual n))).mul continuous_const)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _)))
    (fun t => ae_of_all _ fun ξ => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    ((L2.integrable_inner (𝕜 := ℂ) (diracRapidityFourierN hm n u.1 bs) (diracRapidityFourierN hm n v.1 bs)).norm.congr
      (ae_of_all _ fun ξ => by dsimp only; rw [RCLike.inner_apply, ← Complex.star_def, mul_comm]))
    (ae_of_all _ fun ξ => (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)).mul continuous_const)

private def diracFockGaussTerm {m : ℝ} (hm : 0 < m)
    (Φ Ψ : diracFockDeltaHalfDomain hm) (n : ℕ) (t : ℝ) : ℂ :=
  (Real.exp (-t ^ 2) : ℂ) *
    (⟪Φ.1 n, diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ (Ψ.1 n)⟫_ℂ +
     ⟪(diracFockDeltaHalf hm Φ) n, diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ ((diracFockDeltaHalf hm Ψ) n)⟫_ℂ)

private lemma hilbert_norm_gaussTerm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H →ₗᵢ[ℂ] H) (a b c d : H) (t : ℝ) :
    ‖(Real.exp (-t ^ 2) : ℂ) * (⟪a, U b⟫_ℂ + ⟪c, U d⟫_ℂ)‖ ≤
      Real.exp (-t ^ 2) * (‖a‖ * ‖b‖ + ‖c‖ * ‖d‖) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (Real.exp_pos _).le
  · exact (norm_inner_le_norm (𝕜 := ℂ) a (U b)).trans_eq (congr_arg (‖a‖ * ·) (U.norm_map b))
  · exact (norm_inner_le_norm (𝕜 := ℂ) c (U d)).trans_eq (congr_arg (‖c‖ * ·) (U.norm_map d))

private lemma norm_diracFockGaussTerm_le {m : ℝ} (hm : 0 < m)
    (Φ Ψ : diracFockDeltaHalfDomain hm) (n : ℕ) (t : ℝ) :
    ‖diracFockGaussTerm hm Φ Ψ n t‖ ≤
      Real.exp (-t ^ 2) * (‖Φ.1 n‖ * ‖Ψ.1 n‖ + ‖(diracFockDeltaHalf hm Φ) n‖ * ‖(diracFockDeltaHalf hm Ψ) n‖) :=
  hilbert_norm_gaussTerm (diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩)
    (Φ.1 n) (Ψ.1 n) ((diracFockDeltaHalf hm Φ) n) ((diracFockDeltaHalf hm Ψ) n) t

private lemma dirac_fock_gaussTerm_lintegral_ne_top {m : ℝ} (hm : 0 < m)
    (Φ Ψ : diracFockDeltaHalfDomain hm) :
    (∑' n : ℕ, ∫⁻ t : ℝ, ‖diracFockGaussTerm hm Φ Ψ n t‖ₑ) ≠ ⊤ := by
  let c : ℕ → ℝ := fun n => ‖Φ.1 n‖ * ‖Ψ.1 n‖ + ‖(diracFockDeltaHalf hm Φ) n‖ * ‖(diracFockDeltaHalf hm Ψ) n‖
  have hc_nn (n : ℕ) : 0 ≤ c n := add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcoeff_sum : Summable c := by
    have h1 := (fermionicFockHilbert_summable_norm_sq m Φ.1).add (fermionicFockHilbert_summable_norm_sq m Ψ.1)
    have h2 := (fermionicFockHilbert_summable_norm_sq m (diracFockDeltaHalf hm Φ)).add
      (fermionicFockHilbert_summable_norm_sq m (diracFockDeltaHalf hm Ψ))
    refine (h1.add h2).of_nonneg_of_le hc_nn fun n => ?_
    nlinarith [sq_nonneg (‖Φ.1 n‖ - ‖Ψ.1 n‖), sq_nonneg (‖(diracFockDeltaHalf hm Φ) n‖ - ‖(diracFockDeltaHalf hm Ψ) n‖)]
  have hgauss : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) volume := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hterm_le (n : ℕ) : (∫⁻ t : ℝ, ‖diracFockGaussTerm hm Φ Ψ n t‖ₑ) ≤
      ENNReal.ofReal ((∫ t : ℝ, Real.exp (-t ^ 2)) * c n) := by
    calc (∫⁻ t : ℝ, ‖diracFockGaussTerm hm Φ Ψ n t‖ₑ)
        ≤ ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-t ^ 2) * c n) :=
          lintegral_mono fun t => by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_diracFockGaussTerm_le hm Φ Ψ n t)
      _ = ENNReal.ofReal (∫ t : ℝ, Real.exp (-t ^ 2) * c n) :=
          (ofReal_integral_eq_lintegral_ofReal (hgauss.mul_const (c n))
            (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (hc_nn n))).symm
      _ = ENNReal.ofReal ((∫ t : ℝ, Real.exp (-t ^ 2)) * c n) := by rw [integral_mul_const]
  have hI_nn : 0 ≤ ∫ t : ℝ, Real.exp (-t ^ 2) := integral_nonneg fun _ => (Real.exp_pos _).le
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hI_nn (hc_nn n)) (hcoeff_sum.mul_left _)]
    exact ENNReal.tsum_le_tsum hterm_le)

private lemma dirac_fock_gaussian_mollify_inner {m : ℝ} (hm : 0 < m)
    (Φ Ψ : diracFockDeltaHalfDomain hm) :
    (∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) *
      (⟪Φ.1, diracFockDeltaIt hm t Ψ.1⟫_ℂ + ⟪diracFockDeltaHalf hm Φ, diracFockDeltaIt hm t (diracFockDeltaHalf hm Ψ)⟫_ℂ)) =
      ⟪Φ.1, diracGaussModFockOp hm Ψ.1⟫_ℂ := by
  have htsum (t : ℝ) : (Real.exp (-t ^ 2) : ℂ) *
      (⟪Φ.1, diracFockDeltaIt hm t Ψ.1⟫_ℂ + ⟪diracFockDeltaHalf hm Φ, diracFockDeltaIt hm t (diracFockDeltaHalf hm Ψ)⟫_ℂ) =
      ∑' n : ℕ, diracFockGaussTerm hm Φ Ψ n t := by
    have hs1 : Summable fun n : ℕ => ⟪Φ.1 n, (diracFockDeltaIt hm t Ψ.1) n⟫_ℂ :=
      lp.summable_inner (𝕜 := ℂ) Φ.1 (diracFockDeltaIt hm t Ψ.1)
    have hs2 : Summable fun n : ℕ => ⟪(diracFockDeltaHalf hm Φ) n, (diracFockDeltaIt hm t (diracFockDeltaHalf hm Ψ)) n⟫_ℂ :=
      lp.summable_inner (𝕜 := ℂ) (diracFockDeltaHalf hm Φ) (diracFockDeltaIt hm t (diracFockDeltaHalf hm Ψ))
    exact (congr_arg ((Real.exp (-t ^ 2) : ℂ) * ·)
      ((congr_arg₂ (· + ·) (lp.inner_eq_tsum (𝕜 := ℂ) Φ.1 (diracFockDeltaIt hm t Ψ.1))
        (lp.inner_eq_tsum (𝕜 := ℂ) (diracFockDeltaHalf hm Φ) (diracFockDeltaIt hm t (diracFockDeltaHalf hm Ψ)))).trans
        (hs1.tsum_add hs2).symm)).trans tsum_mul_left.symm
  have ha_meas (n : ℕ) : AEStronglyMeasurable (diracFockGaussTerm hm Φ Ψ n) volume :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.pow 2).neg)).mul
      ((continuous_dirac_sector_boost_inner hm n (Φ.1 n) (Ψ.1 n)).add
        (continuous_dirac_sector_boost_inner hm n ((diracFockDeltaHalf hm Φ) n) ((diracFockDeltaHalf hm Ψ) n)))).aestronglyMeasurable
  exact (integral_congr_ae (ae_of_all _ htsum)).trans <|
    (integral_tsum ha_meas (dirac_fock_gaussTerm_lintegral_ne_top hm Φ Ψ)).trans <|
      (tsum_congr fun n => dirac_sector_gaussian_mollify_inner hm n ⟨Φ.1 n, Φ.2.1 n⟩ ⟨Ψ.1 n, Ψ.2.1 n⟩).trans
        (lp.inner_eq_tsum (𝕜 := ℂ) Φ.1 (diracGaussModFockOp hm Ψ.1)).symm

/-! ### Section 3: Core Criteria for `Δ^{1/2}`, `J · Δ^{1/2}`, and `J · Δ^{-1/2}` -/

private def diracPairHomeo (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    PiLp 2 (fun _ : Fin 2 => E) ≃ₜ E × E where
  toFun u := (u 0, u 1)
  invFun p := WithLp.toLp 2 ![p.1, p.2]
  left_inv u := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := (PiLp.continuous_apply 2 _ (0 : Fin 2)).prodMk (PiLp.continuous_apply 2 _ (1 : Fin 2))
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd)

private def diracLinearGraphSubmodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Submodule ℂ E} (T : D →ₗ[ℂ] E) (𝒟 : Submodule ℂ E) (hsub : 𝒟 ≤ D) :
    Submodule ℂ (PiLp 2 (fun _ : Fin 2 => E)) where
  carrier := { u | ∃ h : u 0 ∈ 𝒟, T ⟨u 0, hsub h⟩ = u 1 }
  zero_mem' := ⟨𝒟.zero_mem, by change T (0 : D) = 0; exact map_zero T⟩
  add_mem' {u v} := fun ⟨hu, hue⟩ ⟨hv, hve⟩ => ⟨𝒟.add_mem hu hv, by
    change T (⟨u 0, hsub hu⟩ + ⟨v 0, hsub hv⟩) = u 1 + v 1; rw [map_add, hue, hve]⟩
  smul_mem' c {u} := fun ⟨hu, hue⟩ => ⟨𝒟.smul_mem c hu, by
    change T (c • (⟨u 0, hsub hu⟩ : D)) = c • u 1; rw [map_smul, hue]⟩

private lemma dirac_closed_graph_core {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} (T : D →ₗ[ℂ] E)
    (hclosed : IsClosed { p : E × E | ∃ h : p.1 ∈ D, T ⟨p.1, h⟩ = p.2 })
    (𝒟 : Submodule ℂ E) (hsub : 𝒟 ≤ D)
    (horth_zero : ∀ v : D, (∀ Φ (hΦ : Φ ∈ 𝒟), ⟪Φ, v.1⟫_ℂ + ⟪T ⟨Φ, hsub hΦ⟩, T v⟫_ℂ = 0) → v.1 = 0) :
    closure { p : E × E | ∃ h : p.1 ∈ 𝒟, T ⟨p.1, hsub h⟩ = p.2 } =
      { p : E × E | ∃ h : p.1 ∈ D, T ⟨p.1, h⟩ = p.2 } := by
  let M_𝒟 := (diracLinearGraphSubmodule T 𝒟 hsub).topologicalClosure
  let M_full := diracLinearGraphSubmodule T D le_rfl
  have hM_le : M_𝒟 ≤ M_full := (diracLinearGraphSubmodule T 𝒟 hsub).topologicalClosure_minimal
    (fun _ ⟨hu, he⟩ => ⟨hsub hu, he⟩) (hclosed.preimage (diracPairHomeo E).continuous)
  have hM_eq : M_𝒟 = M_full := le_antisymm hM_le fun w hw => by
    have : CompleteSpace M_𝒟 := (diracLinearGraphSubmodule T 𝒟 hsub).isClosed_topologicalClosure.completeSpace_coe
    obtain ⟨u, hu, v, hv, hwuv⟩ := M_𝒟.exists_add_mem_mem_orthogonal w
    have hv_full : v ∈ M_full := by
      have : v = w - u := by rw [hwuv]; abel
      rw [this]; exact M_full.sub_mem hw (hM_le hu)
    obtain ⟨hv0, hv1⟩ := hv_full
    have hv0_zero : v 0 = 0 := horth_zero ⟨v 0, hv0⟩ fun Φ hΦ => by
      let x : PiLp 2 (fun _ : Fin 2 => E) := WithLp.toLp 2 ![Φ, T ⟨Φ, hsub hΦ⟩]
      have h0 : ⟪x, v⟫_ℂ = 0 := (Submodule.mem_orthogonal M_𝒟 v).mp hv x
        ((diracLinearGraphSubmodule T 𝒟 hsub).le_topologicalClosure ⟨hΦ, rfl⟩)
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
      simpa only [x, Matrix.cons_val_zero, Matrix.cons_val_one, hv1] using h0
    have hv1_zero : v 1 = 0 := by
      rw [← hv1]; have hz : (⟨v 0, hv0⟩ : D) = 0 := Subtype.ext hv0_zero; rw [hz, map_zero]
    have hv_zero : v = 0 := by ext i; fin_cases i; exact hv0_zero; exact hv1_zero
    rw [hwuv, hv_zero, add_zero]; exact hu
  have himg := congr_arg (fun s : Set (PiLp 2 (fun _ : Fin 2 => E)) => (diracPairHomeo E) '' s) (congr_arg SetLike.coe hM_eq)
  change (diracPairHomeo E) '' closure (diracLinearGraphSubmodule T 𝒟 hsub : Set _) = (diracPairHomeo E) '' (M_full : Set _) at himg
  rw [(diracPairHomeo E).image_closure] at himg
  have h1 : (diracPairHomeo E) '' (diracLinearGraphSubmodule T 𝒟 hsub : Set _) = { p : E × E | ∃ h : p.1 ∈ 𝒟, T ⟨p.1, hsub h⟩ = p.2 } := by
    ext ⟨x, y⟩; constructor
    · rintro ⟨u, ⟨hu, he⟩, hxy⟩; rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩; exact ⟨hu, he⟩
    · rintro ⟨hx, he⟩; exact ⟨(diracPairHomeo E).symm (x, y), ⟨hx, he⟩, rfl⟩
  have h2 : (diracPairHomeo E) '' (M_full : Set _) = { p : E × E | ∃ h : p.1 ∈ D, T ⟨p.1, h⟩ = p.2 } := by
    ext ⟨x, y⟩; constructor
    · rintro ⟨u, ⟨hu, he⟩, hxy⟩; rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩; exact ⟨hu, he⟩
    · rintro ⟨hx, he⟩; exact ⟨(diracPairHomeo E).symm (x, y), ⟨hx, he⟩, rfl⟩
  rw [h1, h2] at himg; exact himg

/-- **Fermionic Fock-Space Modular Core Criterion for `Δ^{1/2}`:** -/
theorem diracFockDeltaHalf_core_of_dense_invariant {m : ℝ} (hm : 0 < m)
    (𝒟 : Submodule ℂ (FermionicFockHilbert m)) (hsub : 𝒟 ≤ diracFockDeltaHalfDomain hm)
    (hdense : Dense (𝒟 : Set (FermionicFockHilbert m)))
    (hinv : ∀ (t : ℝ) (Φ : FermionicFockHilbert m), Φ ∈ 𝒟 → diracFockDeltaIt hm t Φ ∈ 𝒟) :
    closure { p : FermionicFockHilbert m × FermionicFockHilbert m |
        ∃ h : p.1 ∈ 𝒟, diracFockDeltaHalf hm ⟨p.1, hsub h⟩ = p.2 } =
      { p : FermionicFockHilbert m × FermionicFockHilbert m |
        ∃ h : p.1 ∈ diracFockDeltaHalfDomain hm, diracFockDeltaHalf hm ⟨p.1, h⟩ = p.2 } :=
  dirac_closed_graph_core (diracFockDeltaHalf hm) (diracFockDeltaHalf_closed hm) 𝒟 hsub fun v horth_D => by
    have hT0 : diracGaussModFockOp hm v.1 = 0 :=
      (inner_self_eq_zero (𝕜 := ℂ)).mp ((isClosed_eq (continuous_id.inner continuous_const) continuous_const).closure_subset_iff.mpr
        (fun Φ hΦ => by
          change ⟪Φ, diracGaussModFockOp hm v.1⟫_ℂ = 0
          refine (dirac_fock_gaussian_mollify_inner hm ⟨Φ, hsub hΦ⟩ v).symm.trans (integral_eq_zero_of_ae (ae_of_all _ fun t => ?_))
          have h0 := horth_D (diracFockDeltaIt hm (-t) Φ) (hinv (-t) Φ hΦ)
          have hsh (A B : FermionicFockHilbert m) : ⟪diracFockDeltaIt hm (-t) A, B⟫_ℂ = ⟪A, diracFockDeltaIt hm t B⟫_ℂ :=
            ((diracFockDeltaIt hm t).inner_map_map (diracFockDeltaIt hm (-t) A) B).symm.trans
              (congr_arg (fun x => ⟪x, diracFockDeltaIt hm t B⟫_ℂ)
                ((diracFockDeltaIt_add hm t (-t) A).symm.trans
                  ((congr_arg (fun r => diracFockDeltaIt hm r A) (add_neg_cancel t)).trans (diracFockDeltaIt_zero hm A))))
          have hcomm : diracFockDeltaHalf hm ⟨diracFockDeltaIt hm (-t) Φ, hsub (hinv (-t) Φ hΦ)⟩ =
              diracFockDeltaIt hm (-t) (diracFockDeltaHalf hm ⟨Φ, hsub hΦ⟩) :=
            (congr_arg (diracFockDeltaHalf hm) (Subtype.ext rfl)).trans (diracFockDeltaHalf_fockDeltaIt hm (-t) ⟨Φ, hsub hΦ⟩)
          have h1 : ⟪Φ, diracFockDeltaIt hm t v.1⟫_ℂ = ⟪diracFockDeltaIt hm (-t) Φ, v.1⟫_ℂ := (hsh Φ v.1).symm
          have h2 : ⟪diracFockDeltaHalf hm ⟨Φ, hsub hΦ⟩, diracFockDeltaIt hm t (diracFockDeltaHalf hm v)⟫_ℂ =
              ⟪diracFockDeltaHalf hm ⟨diracFockDeltaIt hm (-t) Φ, hsub (hinv (-t) Φ hΦ)⟩, diracFockDeltaHalf hm v⟫_ℂ :=
            (hsh _ _).symm.trans (congr_arg (fun x => ⟪x, diracFockDeltaHalf hm v⟫_ℂ) hcomm.symm)
          exact (congr_arg ((Real.exp (-t ^ 2) : ℂ) * ·) ((congr_arg₂ (· + ·) h1 h2).trans h0)).trans (mul_zero _))
        (hdense (diracGaussModFockOp hm v.1)))
    exact diracGaussModFockOp_injective hm hT0

private lemma closure_eq_of_homeo_image_dirac {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A B : Set X} {A' B' : Set Y}
    (hcl : closure A = B) (hA : e '' A = A') (hB : e '' B = B') : closure A' = B' := by
  rw [← hA, ← e.image_closure, hcl, hB]

private lemma hilbert_conj_graph_core {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (J : H ≃ₗᵢ⋆[ℂ] H)
    (𝒟 : Submodule ℂ H) (hsub : 𝒟 ≤ D)
    (hcore : closure { p : H × H | ∃ h : p.1 ∈ 𝒟, T ⟨p.1, hsub h⟩ = p.2 } =
      { p : H × H | ∃ h : p.1 ∈ D, T ⟨p.1, h⟩ = p.2 }) :
    closure { p : H × H | ∃ h : p.1 ∈ 𝒟, J (T ⟨p.1, hsub h⟩) = p.2 } =
      { p : H × H | ∃ h : p.1 ∈ D, J (T ⟨p.1, h⟩) = p.2 } := by
  let eJ : (H × H) ≃ₜ (H × H) := (Homeomorph.refl _).prodCongr J.toHomeomorph
  refine closure_eq_of_homeo_image_dirac eJ hcore ?_ ?_
  · ext ⟨x, y⟩; constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hab⟩, hxy⟩; rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩
      exact ⟨ha, congr_arg J hab⟩
    · rintro ⟨hx, hxy⟩; exact ⟨(x, T ⟨x, hsub hx⟩), ⟨hx, rfl⟩, Prod.ext rfl hxy⟩
  · ext ⟨x, y⟩; constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hab⟩, hxy⟩; rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩
      exact ⟨ha, congr_arg J hab⟩
    · rintro ⟨hx, hxy⟩; exact ⟨(x, T ⟨x, hx⟩), ⟨hx, rfl⟩, Prod.ext rfl hxy⟩

private lemma hilbert_inv_conj_graph_core {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D Dinv : Submodule ℂ H} (T : D →ₗ[ℂ] H) (Tinv : Dinv →ₗ[ℂ] H)
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ_inv : ∀ x : H, J (J x) = x)
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (hJU : ∀ t x, J (U t x) = U t (J x))
    (hJD : ∀ {x}, x ∈ D → J x ∈ Dinv) (hJDinv : ∀ {x}, x ∈ Dinv → J x ∈ D)
    (hJT : ∀ x : D, J (T x) = Tinv ⟨J x.1, hJD x.2⟩)
    (hJTinv : ∀ x : Dinv, J (Tinv x) = T ⟨J x.1, hJDinv x.2⟩)
    (hcore_gen : ∀ (𝒟 : Submodule ℂ H) (hsub : 𝒟 ≤ D), Dense (𝒟 : Set H) →
      (∀ t x, x ∈ 𝒟 → U t x ∈ 𝒟) →
      closure { p : H × H | ∃ h : p.1 ∈ 𝒟, J (T ⟨p.1, hsub h⟩) = p.2 } =
        { p : H × H | ∃ h : p.1 ∈ D, J (T ⟨p.1, h⟩) = p.2 })
    (𝒟' : Submodule ℂ H) (hsub' : 𝒟' ≤ Dinv) (hdense' : Dense (𝒟' : Set H))
    (hinv' : ∀ t x, x ∈ 𝒟' → U t x ∈ 𝒟') :
    closure { p : H × H | ∃ h : p.1 ∈ 𝒟', J (Tinv ⟨p.1, hsub' h⟩) = p.2 } =
      { p : H × H | ∃ h : p.1 ∈ Dinv, J (Tinv ⟨p.1, h⟩) = p.2 } := by
  let 𝒟 : Submodule ℂ H :=
    { carrier := { x | J x ∈ 𝒟' }
      zero_mem' := by simp [map_zero, 𝒟'.zero_mem]
      add_mem' := fun ha hb => by simpa [map_add] using 𝒟'.add_mem ha hb
      smul_mem' := fun c _ ha => by simpa [map_smulₛₗ] using 𝒟'.smul_mem (starRingEnd ℂ c) ha }
  have hsub : 𝒟 ≤ D := fun x hx => by have h := hJDinv (hsub' hx); rwa [hJ_inv] at h
  have hdense : Dense (𝒟 : Set H) := fun y => by
    have hmem : y ∈ J.toHomeomorph '' closure (𝒟' : Set H) := ⟨J y, hdense' (J y), hJ_inv y⟩
    rw [J.toHomeomorph.image_closure] at hmem
    have hset : J.toHomeomorph '' (𝒟' : Set H) = (𝒟 : Set H) := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩; show J (J z) ∈ 𝒟'; rwa [hJ_inv]
      · intro hx; exact ⟨J x, hx, hJ_inv x⟩
    rwa [hset] at hmem
  have hinv : ∀ t x, x ∈ 𝒟 → U t x ∈ 𝒟 := fun t x hx => by
    show J (U t x) ∈ 𝒟'; rw [hJU]; exact hinv' t _ hx
  let eJ := J.toHomeomorph
  refine closure_eq_of_homeo_image_dirac (eJ.prodCongr eJ) (hcore_gen 𝒟 hsub hdense hinv) ?_ ?_
  · ext ⟨x, y⟩; constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hab⟩, hxy⟩; rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩
      refine ⟨ha, ?_⟩
      have h1 := congr_arg J (hJT ⟨a, hsub ha⟩)
      exact (congr_arg J (congr_arg Tinv (Subtype.ext rfl))).trans (h1.symm.trans (congr_arg J hab))
    · rintro ⟨hx, hxy⟩
      have hJx : J x ∈ 𝒟 := by show J (J x) ∈ 𝒟'; rwa [hJ_inv]
      refine ⟨(J x, J y), ⟨hJx, ?_⟩, Prod.ext (hJ_inv x) (hJ_inv y)⟩
      have h1 := congr_arg J (hJTinv ⟨x, hsub' hx⟩)
      exact (congr_arg J (congr_arg T (Subtype.ext rfl))).trans (h1.symm.trans (congr_arg J hxy))
  · ext ⟨x, y⟩; constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hab⟩, hxy⟩; rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩
      refine ⟨hJD ha, ?_⟩
      exact (congr_arg J (hJT ⟨a, ha⟩)).symm.trans (congr_arg J hab)
    · rintro ⟨hx, hxy⟩
      refine ⟨(J x, J y), ⟨hJDinv hx, ?_⟩, Prod.ext (hJ_inv x) (hJ_inv y)⟩
      exact (congr_arg J (hJTinv ⟨x, hx⟩)).symm.trans (congr_arg J hxy)

/-- **Fermionic Fock-Space Core Criterion for `J · Δ^{1/2}`:** -/
theorem diracFockWedgeConjDeltaHalf_core_of_dense_invariant {m : ℝ} (hm : 0 < m)
    (𝒟 : Submodule ℂ (FermionicFockHilbert m)) (hsub : 𝒟 ≤ diracFockDeltaHalfDomain hm)
    (hdense : Dense (𝒟 : Set (FermionicFockHilbert m)))
    (hinv : ∀ (t : ℝ) (Φ : FermionicFockHilbert m), Φ ∈ 𝒟 → diracFockDeltaIt hm t Φ ∈ 𝒟) :
    closure { p : FermionicFockHilbert m × FermionicFockHilbert m |
        ∃ h : p.1 ∈ 𝒟, diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨p.1, hsub h⟩) = p.2 } =
      { p : FermionicFockHilbert m × FermionicFockHilbert m |
        ∃ h : p.1 ∈ diracFockDeltaHalfDomain hm, diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨p.1, h⟩) = p.2 } :=
  hilbert_conj_graph_core (diracFockDeltaHalf hm) (diracWedgeConjFock hm) 𝒟 hsub
    (diracFockDeltaHalf_core_of_dense_invariant hm 𝒟 hsub hdense hinv)

/-- **Fermionic Fock-Space Core Criterion for `J · Δ^{-1/2}`:** -/
theorem diracFockWedgeConjDeltaInvHalf_core_of_dense_invariant {m : ℝ} (hm : 0 < m)
    (𝒟' : Submodule ℂ (FermionicFockHilbert m)) (hsub' : 𝒟' ≤ diracFockDeltaInvHalfDomain hm)
    (hdense' : Dense (𝒟' : Set (FermionicFockHilbert m)))
    (hinv' : ∀ (t : ℝ) (Φ : FermionicFockHilbert m), Φ ∈ 𝒟' → diracFockDeltaIt hm t Φ ∈ 𝒟') :
    closure { p : FermionicFockHilbert m × FermionicFockHilbert m |
        ∃ h : p.1 ∈ 𝒟', diracWedgeConjFock hm (diracFockDeltaInvHalf hm ⟨p.1, hsub' h⟩) = p.2 } =
      { p : FermionicFockHilbert m × FermionicFockHilbert m |
        ∃ h : p.1 ∈ diracFockDeltaInvHalfDomain hm, diracWedgeConjFock hm (diracFockDeltaInvHalf hm ⟨p.1, h⟩) = p.2 } :=
  hilbert_inv_conj_graph_core (diracFockDeltaHalf hm) (diracFockDeltaInvHalf hm)
    (diracWedgeConjFock hm) (diracWedgeConjFock_involutive hm)
    (diracFockDeltaIt hm) (diracWedgeConjFock_comm_fockDeltaIt hm)
    (diracWedgeConjFock_mem_deltaInvHalfDomain hm) (diracWedgeConjFock_mem_deltaHalfDomain hm)
    (diracWedgeConjFock_deltaHalf_eq hm) (diracWedgeConjFock_deltaInvHalf_eq hm)
    (diracFockWedgeConjDeltaHalf_core_of_dense_invariant hm)
    𝒟' hsub' hdense' hinv'

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
