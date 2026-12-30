/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.FockModularOperator4D
import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.PolarUniqueness4D

/-!
# Full Fock-Space Modular Resolvent `(Δ + s²)⁻¹` and Balakrishnan Formula

Provides the sectorwise and full-Fock resolvent `(Δ + s²)⁻¹` (`fockDeltaRes hm s hs`), the
Balakrishnan square-root integral identity (`fockDeltaHalf_balakrishnan`), and finite-ball
rapidity-Fourier truncations (`exists_sector_ball_trunc`) used to establish uniqueness of the
full Fock-space Tomita–Takesaki polar decomposition `S = J · Δ^{1/2}`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Sectorwise and Full-Fock Resolvent `(Δ + s²)⁻¹` -/

def resWeight (n : ℕ) (s : ℝ) (ξ : E3N n) : ℝ :=
  (fockWeight n ξ ^ 2 + s ^ 2)⁻¹

lemma resWeight_perm (n : ℕ) (s : ℝ) (σ : Equiv.Perm (Fin n)) (ξ : E3N n) :
    resWeight n s (permE3N n σ ξ) = resWeight n s ξ := by
  simp [resWeight, fockWeight_permE3N]

lemma mem_sectorWeightDomain_res {m : ℝ} (hm : 0 < m) (n : ℕ) (s : ℝ) (hs : 0 < s)
    (f : SectorLp (onShellMeasure m) true n) :
    f ∈ sectorWeightDomain hm n (resWeight n s) := by
  have hcont : Continuous fun ξ : E3N n => (resWeight n s ξ : ℂ) :=
    Complex.continuous_ofReal.comp (((continuous_fockWeight n).pow 2 |>.add continuous_const).inv₀
      fun ξ => (add_pos (pow_pos (fockWeight_pos n ξ) 2) (pow_pos hs 2)).ne')
  refine ((Lp.memLp (rapidityFourierN hm n f.1)).norm.const_mul (s ^ 2)⁻¹).mono'
    (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) (ae_of_all _ fun ξ => ?_)
  have hw := fockWeight_pos n ξ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold resWeight; positivity)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg _))) (norm_nonneg _)

def sectorDeltaRes {m : ℝ} (hm : 0 < m) (n : ℕ) (s : ℝ) (hs : 0 < s)
    (f : SectorLp (onShellMeasure m) true n) : SectorLp (onShellMeasure m) true n :=
  sectorWeightOp hm n (resWeight n s) (resWeight_perm n s) ⟨f, mem_sectorWeightDomain_res hm n s hs f⟩

lemma rapidityFourierN_sectorDeltaRes {m : ℝ} (hm : 0 < m) (n : ℕ) (s : ℝ) (hs : 0 < s)
    (f : SectorLp (onShellMeasure m) true n) :
    (rapidityFourierN hm n (sectorDeltaRes hm n s hs f).1 : E3N n → ℂ) =ᵐ[volume]
      fun ξ => (resWeight n s ξ : ℂ) * rapidityFourierN hm n f.1 ξ :=
  rapidityFourierN_sectorWeightOp hm n (resWeight n s) (resWeight_perm n s)
    ⟨f, mem_sectorWeightDomain_res hm n s hs f⟩

lemma norm_sectorDeltaRes_le {m : ℝ} (hm : 0 < m) (n : ℕ) (s : ℝ) (hs : 0 < s)
    (f : SectorLp (onShellMeasure m) true n) :
    ‖sectorDeltaRes hm n s hs f‖ ≤ (s ^ 2)⁻¹ * ‖f‖ := by
  have hsq : ‖sectorDeltaRes hm n s hs f‖ ^ 2 ≤ ((s ^ 2)⁻¹ * ‖f‖) ^ 2 := by
    change ‖(sectorDeltaRes hm n s hs f).1‖ ^ 2 ≤ ((s ^ 2)⁻¹ * ‖f.1‖) ^ 2
    rw [← (rapidityFourierN hm n).norm_map, ← (rapidityFourierN hm n).norm_map,
      lp_norm_sq_eq_integral', mul_pow, lp_norm_sq_eq_integral', ← integral_const_mul]
    refine integral_mono_ae (Lp.memLp _).norm.integrable_sq ((Lp.memLp _).norm.integrable_sq.const_mul _) ?_
    filter_upwards [rapidityFourierN_sectorDeltaRes hm n s hs f] with ξ hξ
    have hw := fockWeight_pos n ξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold resWeight; positivity), mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg _))) 2)
      (sq_nonneg _)
  nlinarith [norm_nonneg (sectorDeltaRes hm n s hs f), mul_nonneg (by positivity : 0 ≤ (s ^ 2)⁻¹) (norm_nonneg f)]

private lemma fockDeltaRes_summable {m : ℝ} (hm : 0 < m) (s : ℝ) (hs : 0 < s)
    (Ψ : BosonicFockHilbert m) :
    Summable fun n : ℕ => ‖sectorDeltaRes hm n s hs (Ψ n)‖ ^ 2 :=
  ((bosonicFockHilbert_summable_norm_sq m Ψ).mul_left (((s ^ 2)⁻¹) ^ 2)).of_nonneg_of_le
    (fun _ => sq_nonneg _) fun n => by
      have h := norm_sectorDeltaRes_le hm n s hs (Ψ n)
      nlinarith [norm_nonneg (sectorDeltaRes hm n s hs (Ψ n)), mul_nonneg (by positivity : 0 ≤ (s ^ 2)⁻¹) (norm_nonneg (Ψ n))]

def fockDeltaRes {m : ℝ} (hm : 0 < m) (s : ℝ) (hs : 0 < s)
    (Ψ : BosonicFockHilbert m) : BosonicFockHilbert m :=
  ⟨fun n => sectorDeltaRes hm n s hs (Ψ n), memℓp_gen (by simpa using fockDeltaRes_summable hm s hs Ψ)⟩

private lemma sectorDeltaRes_inv {m : ℝ} (hm : 0 < m) (n : ℕ) (s : ℝ) (hs : 0 < s)
    (f : SectorLp (onShellMeasure m) true n) :
    ∃ h1 : sectorDeltaRes hm n s hs f ∈ sectorDeltaHalfDomain hm n,
      ‖sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f, h1⟩‖ ≤ (1 / (2 * s)) * ‖f‖ ∧
      ∃ h2 : sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f, h1⟩ ∈ sectorDeltaHalfDomain hm n,
        ‖sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f, h1⟩, h2⟩‖ ≤ ‖f‖ ∧
        sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f, h1⟩, h2⟩ +
          ((s ^ 2 : ℝ) : ℂ) • sectorDeltaRes hm n s hs f = f := by
  have h1 : sectorDeltaRes hm n s hs f ∈ sectorDeltaHalfDomain hm n := by
    refine ((Lp.memLp (rapidityFourierN hm n f.1)).norm.const_mul (1 / (2 * s))).mono'
      ((Complex.continuous_ofReal.comp (continuous_fockWeight n)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [rapidityFourierN_sectorDeltaRes hm n s hs f] with ξ hξ
    have hw := fockWeight_pos n ξ
    rw [hξ, ← mul_assoc, norm_mul, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by unfold resWeight; positivity)]
    exact mul_le_mul_of_nonneg_right (by
      unfold resWeight; rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (fockWeight n ξ - s)]) (norm_nonneg _)
  have h1_norm : ‖sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f, h1⟩‖ ≤ (1 / (2 * s)) * ‖f‖ := by
    have hsq : ‖sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f, h1⟩‖ ^ 2 ≤ ((1 / (2 * s)) * ‖f‖) ^ 2 := by
      change ‖(sectorDeltaHalf hm n _).1‖ ^ 2 ≤ ((1 / (2 * s)) * ‖f.1‖) ^ 2
      rw [← (rapidityFourierN hm n).norm_map, ← (rapidityFourierN hm n).norm_map,
        lp_norm_sq_eq_integral', mul_pow, lp_norm_sq_eq_integral', ← integral_const_mul]
      refine integral_mono_ae (Lp.memLp _).norm.integrable_sq ((Lp.memLp _).norm.integrable_sq.const_mul _) ?_
      filter_upwards [rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨sectorDeltaRes hm n s hs f, h1⟩,
        rapidityFourierN_sectorDeltaRes hm n s hs f] with ξ h1' h2'
      have hw := fockWeight_pos n ξ
      rw [h1', h2', ← mul_assoc, norm_mul, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by unfold resWeight; positivity), mul_pow]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold resWeight; positivity) ?_ 2) (sq_nonneg _)
      unfold resWeight; rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (fockWeight n ξ - s)]
    nlinarith [norm_nonneg (sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f, h1⟩),
      mul_nonneg (by positivity : 0 ≤ 1 / (2 * s)) (norm_nonneg f)]
  have h2_ae : (fun ξ : E3N n => (fockWeight n ξ : ℂ) *
      rapidityFourierN hm n (sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f, h1⟩).1 ξ) =ᵐ[volume]
      fun ξ => (((fockWeight n ξ ^ 2 * resWeight n s ξ : ℝ) : ℂ) * rapidityFourierN hm n f.1 ξ) := by
    filter_upwards [rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨sectorDeltaRes hm n s hs f, h1⟩,
      rapidityFourierN_sectorDeltaRes hm n s hs f] with ξ ha hb
    rw [ha, hb]; push_cast; ring
  have h2 : sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f, h1⟩ ∈ sectorDeltaHalfDomain hm n := by
    refine ((Lp.memLp (rapidityFourierN hm n f.1)).norm.const_mul 1).mono'
      ((Complex.continuous_ofReal.comp (continuous_fockWeight n)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [h2_ae] with ξ hξ
    have hw := fockWeight_pos n ξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold resWeight; positivity), one_mul]
    exact (mul_le_mul_of_nonneg_right (by
      unfold resWeight; rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith [sq_nonneg s]) (norm_nonneg _)).trans (one_mul _).le
  have h2_norm : ‖sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f, h1⟩, h2⟩‖ ≤ ‖f‖ := by
    have hsq : ‖sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f, h1⟩, h2⟩‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      change ‖(sectorDeltaHalf hm n _).1‖ ^ 2 ≤ ‖f.1‖ ^ 2
      rw [← (rapidityFourierN hm n).norm_map, ← (rapidityFourierN hm n).norm_map,
        lp_norm_sq_eq_integral', lp_norm_sq_eq_integral']
      refine integral_mono_ae (Lp.memLp _).norm.integrable_sq (Lp.memLp _).norm.integrable_sq ?_
      filter_upwards [rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, h2⟩, h2_ae] with ξ h1' h2'
      have hw := fockWeight_pos n ξ
      rw [h1', h2', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold resWeight; positivity), mul_pow]
      have hle : fockWeight n ξ ^ 2 * resWeight n s ξ ≤ 1 := by
        unfold resWeight; rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith [sq_nonneg s]
      have hnn : 0 ≤ fockWeight n ξ ^ 2 * resWeight n s ξ := by unfold resWeight; positivity
      have hle2 : (fockWeight n ξ ^ 2 * resWeight n s ξ) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖rapidityFourierN hm n f.1 ξ‖]
    nlinarith [norm_nonneg (sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f, h1⟩, h2⟩), norm_nonneg f]
  refine ⟨h1, h1_norm, h2, h2_norm, Subtype.ext ((rapidityFourierN hm n).injective (Lp.ext ?_))⟩
  filter_upwards [Lp.coeFn_add (rapidityFourierN hm n (sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f, h1⟩, h2⟩).1)
      (rapidityFourierN hm n (((s ^ 2 : ℝ) : ℂ) • (sectorDeltaRes hm n s hs f).1)),
    Lp.coeFn_smul ((s ^ 2 : ℝ) : ℂ) (rapidityFourierN hm n (sectorDeltaRes hm n s hs f).1),
    rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, h2⟩,
    h2_ae, rapidityFourierN_sectorDeltaRes hm n s hs f] with ξ ha hs1 hδ2 h2a hRa
  change rapidityFourierN hm n ((sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs f, h1⟩, h2⟩).1 +
    ((s ^ 2 : ℝ) : ℂ) • (sectorDeltaRes hm n s hs f).1) ξ = rapidityFourierN hm n f.1 ξ
  rw [map_add, ha, Pi.add_apply, map_smul, hs1, Pi.smul_apply, smul_eq_mul, hδ2, h2a, hRa]
  have hw := fockWeight_pos n ξ
  have hpos : (fockWeight n ξ ^ 2 + s ^ 2 : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc ((s ^ 2 : ℝ) : ℂ), ← add_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    show fockWeight n ξ ^ 2 * resWeight n s ξ + s ^ 2 * resWeight n s ξ = 1 by unfold resWeight; field_simp [hpos],
    Complex.ofReal_one, one_mul]

lemma fockDeltaRes_inv {m : ℝ} (hm : 0 < m) (s : ℝ) (hs : 0 < s) (Ψ : BosonicFockHilbert m) :
    ∃ h1 : fockDeltaRes hm s hs Ψ ∈ fockDeltaHalfDomain hm,
      ∃ h2 : fockDeltaHalf hm ⟨fockDeltaRes hm s hs Ψ, h1⟩ ∈ fockDeltaHalfDomain hm,
        fockDeltaHalf hm ⟨fockDeltaHalf hm ⟨fockDeltaRes hm s hs Ψ, h1⟩, h2⟩ +
          ((s ^ 2 : ℝ) : ℂ) • fockDeltaRes hm s hs Ψ = Ψ := by
  have hsec (n : ℕ) := sectorDeltaRes_inv hm n s hs (Ψ n)
  have h1 : fockDeltaRes hm s hs Ψ ∈ fockDeltaHalfDomain hm :=
    ⟨fun n => (hsec n).choose,
      ((bosonicFockHilbert_summable_norm_sq m Ψ).mul_left ((1 / (2 * s)) ^ 2)).of_nonneg_of_le
        (fun _ => sq_nonneg _) fun n => by
          have h := (hsec n).choose_spec.1
          change ‖sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs (Ψ n), (hsec n).choose⟩‖ ^ 2 ≤ _
          nlinarith [norm_nonneg (sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs (Ψ n), (hsec n).choose⟩),
            mul_nonneg (by positivity : 0 ≤ 1 / (2 * s)) (norm_nonneg (Ψ n))]⟩
  have h2_sec (n : ℕ) : (fockDeltaHalf hm ⟨fockDeltaRes hm s hs Ψ, h1⟩) n ∈ sectorDeltaHalfDomain hm n :=
    (hsec n).choose_spec.2.choose
  have h2 : fockDeltaHalf hm ⟨fockDeltaRes hm s hs Ψ, h1⟩ ∈ fockDeltaHalfDomain hm :=
    ⟨h2_sec, (bosonicFockHilbert_summable_norm_sq m Ψ).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => by
      have h := (hsec n).choose_spec.2.choose_spec.1
      change ‖sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs (Ψ n), (hsec n).choose⟩,
        (hsec n).choose_spec.2.choose⟩‖ ^ 2 ≤ _
      nlinarith [norm_nonneg (sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n ⟨sectorDeltaRes hm n s hs (Ψ n), (hsec n).choose⟩,
        (hsec n).choose_spec.2.choose⟩), norm_nonneg (Ψ n)]⟩
  refine ⟨h1, h2, lp.ext (funext fun n => (hsec n).choose_spec.2.choose_spec.2)⟩

/-! ### Section 2: Balakrishnan Integral & Finite-Sector Ball Truncation -/

private lemma sector_balakrishnan_pt {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u : sectorDeltaHalfDomain hm n) (hu2 : sectorDeltaHalf hm n u ∈ sectorDeltaHalfDomain hm n)
    (w : SectorLp (onShellMeasure m) true n) (s : ℝ) (hs : 0 < s) :
    ⟪w, sectorDeltaRes hm n s hs (sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n u, hu2⟩)⟫_ℂ =
      ∫ ξ : E3N n, (((fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2) : ℝ) : ℂ) *
        (star (rapidityFourierN hm n w.1 ξ) * rapidityFourierN hm n u.1.1 ξ)) := by
  change ⟪w.1, (sectorDeltaRes hm n s hs _).1⟫_ℂ = _
  rw [← (rapidityFourierN hm n).inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rapidityFourierN_sectorDeltaRes hm n s hs (sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n u, hu2⟩),
    rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨sectorDeltaHalf hm n u, hu2⟩,
    rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) u] with ξ h1 h2 h3
  rw [h1, h2, h3, RCLike.inner_apply, ← Complex.star_def, resWeight, div_eq_mul_inv]; push_cast; ring

private lemma sector_balakrishnan_prod_integrable {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u : sectorDeltaHalfDomain hm n) (w : SectorLp (onShellMeasure m) true n) :
    Integrable (fun p : ℝ × E3N n =>
      (fockWeight n p.2 ^ 2 / (fockWeight n p.2 ^ 2 + p.1 ^ 2)) *
        ‖star (rapidityFourierN hm n w.1 p.2) * rapidityFourierN hm n u.1.1 p.2‖)
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
  refine (integrable_prod_iff' (by
    have hc : Continuous fun p : ℝ × E3N n => fockWeight n p.2 ^ 2 / (fockWeight n p.2 ^ 2 + p.1 ^ 2) :=
      ((continuous_fockWeight n).comp continuous_snd).pow 2 |>.div
        ((((continuous_fockWeight n).comp continuous_snd).pow 2).add (continuous_fst.pow 2))
        fun p => (add_pos_of_pos_of_nonneg (pow_pos (fockWeight_pos n p.2) 2) (sq_nonneg p.1)).ne'
    exact hc.aestronglyMeasurable.mul (((Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _)).norm.comp_snd))).mpr ?_
  refine ⟨ae_of_all _ fun ξ => by simpa using (integrableOn_Ioi_sq_div_sq_add_sq (fockWeight_pos n ξ)).mul_const _, ?_⟩
  have hnorm_eq : (fun ξ : E3N n => ∫ s : ℝ in Set.Ioi 0,
      ‖(fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2)) *
        ‖star (rapidityFourierN hm n w.1 ξ) * rapidityFourierN hm n u.1.1 ξ‖‖) =
      fun ξ => (Real.pi / 2) * (fockWeight n ξ * ‖star (rapidityFourierN hm n w.1 ξ) * rapidityFourierN hm n u.1.1 ξ‖) :=
    funext fun ξ => by
      have h1 (s : ℝ) : ‖(fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2)) *
          ‖star (rapidityFourierN hm n w.1 ξ) * rapidityFourierN hm n u.1.1 ξ‖‖ =
          (fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2)) *
            ‖star (rapidityFourierN hm n w.1 ξ) * rapidityFourierN hm n u.1.1 ξ‖ :=
        Real.norm_of_nonneg (by have := fockWeight_pos n ξ; positivity)
      simp_rw [h1, integral_mul_const, integral_Ioi_sq_div_sq_add_sq (fockWeight_pos n ξ)]; ring
  rw [hnorm_eq]
  refine ((L2.integrable_inner (𝕜 := ℂ) (rapidityFourierN hm n w.1)
    (rapidityFourierN hm n (sectorDeltaHalf hm n u).1)).norm.congr ?_).const_mul _
  filter_upwards [rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) u] with ξ hξ
  rw [hξ, RCLike.inner_apply, ← Complex.star_def, mul_comm, mul_left_comm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (fockWeight_pos n _).le]

lemma sector_balakrishnan {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u : sectorDeltaHalfDomain hm n) (hu2 : sectorDeltaHalf hm n u ∈ sectorDeltaHalfDomain hm n)
    (w : SectorLp (onShellMeasure m) true n) :
    ((2 / Real.pi : ℝ) : ℂ) * ∫ s : ℝ in Set.Ioi 0,
      (if hs : 0 < s then ⟪w, sectorDeltaRes hm n s hs (sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n u, hu2⟩)⟫_ℂ else 0) =
      ⟪w, sectorDeltaHalf hm n u⟫_ℂ := by
  have hfub_int : Integrable (fun p : ℝ × E3N n =>
      ((fockWeight n p.2 ^ 2 / (fockWeight n p.2 ^ 2 + p.1 ^ 2) : ℝ) : ℂ) *
        (star (rapidityFourierN hm n w.1 p.2) * rapidityFourierN hm n u.1.1 p.2))
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
    refine (sector_balakrishnan_prod_integrable hm n u w).mono' ?_ (ae_of_all _ fun p => by
      have hw := fockWeight_pos n p.2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)])
    have hc : Continuous fun p : ℝ × E3N n =>
        ((fockWeight n p.2 ^ 2 / (fockWeight n p.2 ^ 2 + p.1 ^ 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (((continuous_fockWeight n).comp continuous_snd).pow 2 |>.div
        ((((continuous_fockWeight n).comp continuous_snd).pow 2).add (continuous_fst.pow 2))
        fun p => (add_pos_of_pos_of_nonneg (pow_pos (fockWeight_pos n p.2) 2) (sq_nonneg p.1)).ne')
    exact hc.aestronglyMeasurable.mul (((Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _)).comp_snd)
  have hstep1 : (∫ s : ℝ in Set.Ioi 0, if hs : 0 < s then ⟪w, sectorDeltaRes hm n s hs (sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n u, hu2⟩)⟫_ℂ else 0) =
      ∫ s : ℝ in Set.Ioi 0, ∫ ξ : E3N n,
        ((fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2) : ℝ) : ℂ) *
          (star (rapidityFourierN hm n w.1 ξ) * rapidityFourierN hm n u.1.1 ξ) :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs => by
      have hs' : 0 < s := hs; rw [dif_pos hs', sector_balakrishnan_pt hm n u hu2 w s hs']
  rw [hstep1, integral_integral_swap hfub_int, ← integral_const_mul]
  change _ = ⟪w.1, (sectorDeltaHalf hm n u).1⟫_ℂ
  rw [← (rapidityFourierN hm n).inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) u] with ξ hξ
  rw [integral_mul_const,
    show (∫ s : ℝ in Set.Ioi 0, ((fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2) : ℝ) : ℂ)) =
        ((∫ s : ℝ in Set.Ioi 0, fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2) : ℝ) : ℂ) from
      Complex.ofRealCLM.integral_comp_comm (integrableOn_Ioi_sq_div_sq_add_sq (fockWeight_pos n ξ)),
    integral_Ioi_sq_div_sq_add_sq (fockWeight_pos n ξ), hξ,
    RCLike.inner_apply, ← Complex.star_def, ← mul_assoc, ← Complex.ofReal_mul]
  have hpi : (2 / Real.pi) * (Real.pi / 2 * fockWeight n ξ) = fockWeight n ξ := by field_simp [Real.pi_ne_zero]
  rw [hpi]; ring

private lemma sector_balakrishnan_term_meas {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u : sectorDeltaHalfDomain hm n) (hu2 : sectorDeltaHalf hm n u ∈ sectorDeltaHalfDomain hm n)
    (w : SectorLp (onShellMeasure m) true n) :
    AEStronglyMeasurable (fun s : ℝ =>
      if hs : 0 < s then ⟪w, sectorDeltaRes hm n s hs (sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n u, hu2⟩)⟫_ℂ else 0)
      (volume.restrict (Set.Ioi 0)) := by
  have hcont : ContinuousOn (fun s : ℝ => ∫ ξ : E3N n,
      ((fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2) : ℝ) : ℂ) *
        (star (rapidityFourierN hm n w.1 ξ) * rapidityFourierN hm n u.1.1 ξ)) (Set.Ioi 0) :=
    continuousOn_of_dominated (bound := fun ξ => ‖star (rapidityFourierN hm n w.1 ξ) * rapidityFourierN hm n u.1.1 ξ‖)
      (fun s _ => ((Complex.continuous_ofReal.comp ((continuous_fockWeight n).pow 2 |>.div
        (((continuous_fockWeight n).pow 2).add continuous_const)
        fun ξ => (add_pos_of_pos_of_nonneg (pow_pos (fockWeight_pos n ξ) 2) (sq_nonneg s)).ne')).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _))))
      (fun s _ => ae_of_all _ fun ξ => by
        have hw := fockWeight_pos n ξ
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_right (div_le_one (by positivity) |>.mpr (by linarith [sq_nonneg s])) (norm_nonneg _)).trans (one_mul _).le)
      ((L2.integrable_inner (𝕜 := ℂ) (rapidityFourierN hm n w.1) (rapidityFourierN hm n u.1.1)).norm.congr
        (ae_of_all _ fun ξ => by dsimp only; rw [RCLike.inner_apply, ← Complex.star_def, mul_comm]))
      (ae_of_all _ fun ξ => ((Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.add (continuous_id.pow 2))
        fun s => (add_pos_of_pos_of_nonneg (pow_pos (fockWeight_pos n ξ) 2) (sq_nonneg s)).ne')).mul continuous_const).continuousOn)
  refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  rw [dif_pos hs', sector_balakrishnan_pt hm n u hu2 w s hs']

private lemma sector_balakrishnan_lintegral_le {m : ℝ} (hm : 0 < m) (n : ℕ)
    (u : sectorDeltaHalfDomain hm n) (hu2 : sectorDeltaHalf hm n u ∈ sectorDeltaHalfDomain hm n)
    (w : SectorLp (onShellMeasure m) true n) :
    (∫⁻ s : ℝ in Set.Ioi 0,
      ‖if hs : 0 < s then ⟪w, sectorDeltaRes hm n s hs (sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n u, hu2⟩)⟫_ℂ else 0‖ₑ) ≤
      ENNReal.ofReal ((Real.pi / 2) * (‖w‖ * ‖sectorDeltaHalf hm n u‖)) := by
  have hbd (s : ℝ) (hs : 0 < s) :
      ‖if hs : 0 < s then ⟪w, sectorDeltaRes hm n s hs (sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n u, hu2⟩)⟫_ℂ else 0‖ ≤
        ∫ ξ : E3N n, (fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2)) *
          ‖star (rapidityFourierN hm n w.1 ξ) * rapidityFourierN hm n u.1.1 ξ‖ := by
    rw [dif_pos hs, sector_balakrishnan_pt hm n u hu2 w s hs]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun ξ => ?_))
    dsimp only; have hw := fockWeight_pos n ξ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hprod_nn := sector_balakrishnan_prod_integrable hm n u w
  have hint_val : (∫ s : ℝ in Set.Ioi 0, ∫ ξ : E3N n,
      (fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2)) *
        ‖star (rapidityFourierN hm n w.1 ξ) * rapidityFourierN hm n u.1.1 ξ‖) ≤
      (Real.pi / 2) * (‖w‖ * ‖sectorDeltaHalf hm n u‖) := by
    rw [integral_integral_swap hprod_nn]
    have heq_ξ : (fun ξ : E3N n => ∫ s : ℝ in Set.Ioi 0,
        (fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2)) *
          ‖star (rapidityFourierN hm n w.1 ξ) * rapidityFourierN hm n u.1.1 ξ‖) =
        fun ξ => (Real.pi / 2) * (‖rapidityFourierN hm n w.1 ξ‖ *
          (fockWeight n ξ * ‖rapidityFourierN hm n u.1.1 ξ‖)) := funext fun ξ => by
      rw [integral_mul_const, integral_Ioi_sq_div_sq_add_sq (fockWeight_pos n ξ), norm_mul, norm_star]; ring
    rw [heq_ξ, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hle : ∫ ξ : E3N n, ‖rapidityFourierN hm n w.1 ξ‖ * (fockWeight n ξ * ‖rapidityFourierN hm n u.1.1 ξ‖) =
        ∫ ξ : E3N n, ‖rapidityFourierN hm n w.1 ξ‖ * ‖rapidityFourierN hm n (sectorDeltaHalf hm n u).1 ξ‖ := by
      refine integral_congr_ae ?_
      filter_upwards [rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) u] with ξ hξ
      rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (fockWeight_pos n _).le]
    rw [hle]
    have hcs2 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) (Real.HolderConjugate.two_two)
      (ae_of_all _ fun ξ => norm_nonneg (rapidityFourierN hm n w.1 ξ))
      (ae_of_all _ fun ξ => norm_nonneg (rapidityFourierN hm n (sectorDeltaHalf hm n u).1 ξ))
      (by simpa using (Lp.memLp (rapidityFourierN hm n w.1)).norm)
      (by simpa using (Lp.memLp (rapidityFourierN hm n (sectorDeltaHalf hm n u).1)).norm)
    have hL2 (v : SectorLp (onShellMeasure m) true n) :
        (∫ ξ : E3N n, ‖rapidityFourierN hm n v.1 ξ‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖v‖ := by
      have h2 : (∫ ξ : E3N n, ‖rapidityFourierN hm n v.1 ξ‖ ^ (2 : ℝ)) = ‖v‖ ^ 2 := by
        change _ = ‖v.1‖ ^ 2; rw [← (rapidityFourierN hm n).norm_map, lp_norm_sq_eq_integral']
        exact integral_congr_ae (ae_of_all _ fun ξ => by norm_cast)
      rw [h2, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg v)]
    rw [hL2 w, hL2 (sectorDeltaHalf hm n u)] at hcs2; exact hcs2
  calc (∫⁻ s : ℝ in Set.Ioi 0,
        ‖if hs : 0 < s then ⟪w, sectorDeltaRes hm n s hs (sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n u, hu2⟩)⟫_ℂ else 0‖ₑ)
      ≤ ∫⁻ s : ℝ in Set.Ioi 0, ENNReal.ofReal (∫ ξ : E3N n,
          (fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2)) *
            ‖star (rapidityFourierN hm n w.1 ξ) * rapidityFourierN hm n u.1.1 ξ‖) :=
        setLIntegral_mono_ae (hprod_nn.integral_prod_left.aemeasurable.ennreal_ofReal)
          (ae_of_all _ fun s hs => by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbd s hs))
    _ = ENNReal.ofReal (∫ s : ℝ in Set.Ioi 0, ∫ ξ : E3N n,
          (fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2)) *
            ‖star (rapidityFourierN hm n w.1 ξ) * rapidityFourierN hm n u.1.1 ξ‖) :=
        (ofReal_integral_eq_lintegral_ofReal hprod_nn.integral_prod_left
          (ae_of_all _ fun s => integral_nonneg fun ξ => by have := fockWeight_pos n ξ; positivity)).symm
    _ ≤ ENNReal.ofReal ((Real.pi / 2) * (‖w‖ * ‖sectorDeltaHalf hm n u‖)) := ENNReal.ofReal_le_ofReal hint_val

lemma fockDeltaHalf_balakrishnan {m : ℝ} (hm : 0 < m)
    (u : fockDeltaHalfDomain hm) (hu2 : fockDeltaHalf hm u ∈ fockDeltaHalfDomain hm)
    (w : BosonicFockHilbert m) :
    ((2 / Real.pi : ℝ) : ℂ) * ∫ s : ℝ in Set.Ioi 0,
      (if hs : 0 < s then ⟪w, fockDeltaRes hm s hs (fockDeltaHalf hm ⟨fockDeltaHalf hm u, hu2⟩)⟫_ℂ else 0) =
      ⟪w, fockDeltaHalf hm u⟫_ℂ := by
  let b : ℕ → ℝ → ℂ := fun n s =>
    if hs : 0 < s then ⟪w n, sectorDeltaRes hm n s hs (sectorDeltaHalf hm n ⟨sectorDeltaHalf hm n ⟨u.1 n, u.2.1 n⟩, hu2.1 n⟩)⟫_ℂ else 0
  have hsum_s (s : ℝ) : (if hs : 0 < s then ⟪w, fockDeltaRes hm s hs (fockDeltaHalf hm ⟨fockDeltaHalf hm u, hu2⟩)⟫_ℂ else 0) =
      ∑' n : ℕ, b n s := by
    by_cases hs : 0 < s
    · rw [dif_pos hs, lp.inner_eq_tsum (𝕜 := ℂ) w (fockDeltaRes hm s hs (fockDeltaHalf hm ⟨fockDeltaHalf hm u, hu2⟩))]
      exact tsum_congr fun n => by simp only [b, dif_pos hs]; rfl
    · simp only [b, dif_neg hs, tsum_zero]
  simp_rw [hsum_s]
  have hb_meas (n : ℕ) : AEStronglyMeasurable (b n) (volume.restrict (Set.Ioi 0)) :=
    sector_balakrishnan_term_meas hm n ⟨u.1 n, u.2.1 n⟩ (hu2.1 n) (w n)
  have hsum_lint : (∑' n : ℕ, ∫⁻ s : ℝ in Set.Ioi 0, ‖b n s‖ₑ) ≠ ⊤ := by
    have hcoeff : Summable fun n : ℕ => ‖w n‖ * ‖(fockDeltaHalf hm u) n‖ :=
      ((bosonicFockHilbert_summable_norm_sq m w).add (bosonicFockHilbert_summable_norm_sq m (fockDeltaHalf hm u))).of_nonneg_of_le
        (fun _ => by positivity) fun n => by nlinarith [sq_nonneg (‖w n‖ - ‖(fockDeltaHalf hm u) n‖)]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hcoeff.mul_left (Real.pi / 2))]
      exact ENNReal.tsum_le_tsum fun n =>
        sector_balakrishnan_lintegral_le hm n ⟨u.1 n, u.2.1 n⟩ (hu2.1 n) (w n))
  rw [MeasureTheory.integral_tsum hb_meas hsum_lint, ← tsum_mul_left,
    lp.inner_eq_tsum (𝕜 := ℂ) w (fockDeltaHalf hm u)]
  exact tsum_congr fun n => sector_balakrishnan hm n ⟨u.1 n, u.2.1 n⟩ (hu2.1 n) (w n)

lemma exists_sector_ball_trunc {m : ℝ} (hm : 0 < m) (n r : ℕ)
    (f : SectorLp (onShellMeasure m) true n) :
    ∃ u : sectorDeltaHalfDomain hm n, sectorDeltaHalf hm n u ∈ sectorDeltaHalfDomain hm n ∧
      (rapidityFourierN hm n u.1.1 : E3N n → ℂ) =ᵐ[volume]
        (Metric.closedBall (0 : E3N n) r).indicator (rapidityFourierN hm n f.1) := by
  let S := Metric.closedBall (0 : E3N n) r
  have hmem : MemLp (S.indicator (rapidityFourierN hm n f.1)) 2 volume :=
    (Lp.memLp (rapidityFourierN hm n f.1)).indicator measurableSet_closedBall
  let vLp := hmem.toLp _
  let u0 := (rapidityFourierN hm n).symm vLp
  have hu0 : (rapidityFourierN hm n u0 : E3N n → ℂ) =ᵐ[volume] S.indicator (rapidityFourierN hm n f.1) := by
    dsimp only [u0]; rw [(rapidityFourierN hm n).apply_symm_apply]; exact hmem.coeFn_toLp
  have hu0_sec : u0 ∈ SectorLp (onShellMeasure m) true n := fun σ => by
    apply (rapidityFourierN hm n).injective
    rw [map_smul, show rapidityFourierN hm n u0 = vLp from LinearIsometryEquiv.apply_symm_apply _ _]
    apply Lp.ext
    filter_upwards [rapidityFourierN_perm hm n σ u0,
      (permE3N n σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp hmem.coeFn_toLp,
      Lp.coeFn_smul (permSign true σ) vLp, hmem.coeFn_toLp,
      rapidityFourierN_perm hm n σ f.1, Lp.ext_iff.mp (congr_arg (rapidityFourierN hm n) (f.2 σ)),
      Lp.coeFn_smul (permSign true σ) (rapidityFourierN hm n f.1)] with ξ h1 h2 h3 h4 hf1 hf2 hf3
    simp only [Function.comp_apply] at h2
    rw [h1, show rapidityFourierN hm n u0 = vLp from LinearIsometryEquiv.apply_symm_apply _ _,
      show vLp (permE3N n σ ξ) = _ from h2, h3, Pi.smul_apply, show vLp ξ = _ from h4]
    simp only [permSign, ↓reduceIte, one_smul]
    have hSp : permE3N n σ ξ ∈ S ↔ ξ ∈ S := by simp [S, Metric.mem_closedBall, dist_zero_right]
    by_cases hξ : ξ ∈ S
    · rw [Set.indicator_of_mem (hSp.mpr hξ), Set.indicator_of_mem hξ, ← hf1, hf2, map_smul, hf3]; simp [permSign]
    · rw [Set.indicator_of_notMem (mt hSp.mp hξ), Set.indicator_of_notMem hξ]
  let uSec : SectorLp (onShellMeasure m) true n := ⟨u0, hu0_sec⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3N n) r).exists_bound_of_continuousOn (continuous_fockWeight n).continuousOn
  have hC_nn : 0 ≤ C := (norm_nonneg (fockWeight n 0)).trans (hC 0 (Metric.mem_closedBall_self (Nat.cast_nonneg r)))
  have h1 : uSec ∈ sectorDeltaHalfDomain hm n := by
    refine ((Lp.memLp (rapidityFourierN hm n f.1)).norm.const_mul C).mono'
      ((Complex.continuous_ofReal.comp (continuous_fockWeight n)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hu0] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real]
    by_cases hS : ξ ∈ S
    · rw [Set.indicator_of_mem hS]; exact mul_le_mul_of_nonneg_right (hC ξ hS) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hS, norm_zero, mul_zero]; exact mul_nonneg hC_nn (norm_nonneg _)
  have h2 : sectorDeltaHalf hm n ⟨uSec, h1⟩ ∈ sectorDeltaHalfDomain hm n := by
    refine ((Lp.memLp (rapidityFourierN hm n f.1)).norm.const_mul (C * C)).mono'
      ((Complex.continuous_ofReal.comp (continuous_fockWeight n)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨uSec, h1⟩, hu0] with ξ hδ hξ
    rw [hδ, hξ, ← mul_assoc, norm_mul, norm_mul, Complex.norm_real]
    by_cases hS : ξ ∈ S
    · rw [Set.indicator_of_mem hS]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hC ξ hS) (hC ξ hS) (norm_nonneg _) hC_nn) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hS, norm_zero, mul_zero]; exact mul_nonneg (mul_nonneg hC_nn hC_nn) (norm_nonneg _)
  exact ⟨⟨uSec, h1⟩, h2, hu0⟩

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
