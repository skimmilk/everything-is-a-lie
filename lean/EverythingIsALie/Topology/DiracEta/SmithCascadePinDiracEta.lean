/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import EverythingIsALie.Topology.DiracEta.LensSpaceDiracEtaZ16
import EverythingIsALie.Topology.DiracEta.RP4PinPlusDiracEtaZ16
import EverythingIsALie.Topology.DiracEta.LensSpace3DDiracEta
import EverythingIsALie.Topology.DiracEta.RP2PinMinusDiracEtaZ8
import EverythingIsALie.Topology.AdamsBordism.CyclicClassifyingHomologyAndWu

/-!
# Numerical Relations Among 5D–1D `Spin`/`Pin±` Dirac `η`-Invariants & `ℝℙ³` `Pin⁻` Dichotomy

Computes the 1D `S¹` and 3D `ℝℙ³` Dirac invariants and records numerical relations among the five
separately constructed Dirac invariants along `ℝℙ⁵ ⊃ ℝℙ⁴ ⊃ ℝℙ³ ⊃ ℝℙ² ⊃ ℝℙ¹ = S¹`:
1. **1D `S¹` (`D = -i ∂_θ`):** Analytic Fourier modes `e^{i(n + α)θ}` and algebraic `diracS1 α` on `ℤ →₀ ℂ`.
   Uses the modified invariant `η̄ = (η + h)/2` (whereas the 5D, 4D, 3D, and 2D entries use `η`):
   antiperiodic (NS, `α = 1/2`) has zero kernel, `η̄(S¹_AP) = 0`, phase `+1`;
   periodic (R, `α = 0`) has 1D kernel, `η̄(S¹_P) = 1/2`, exact `ℤ₂` phase `-1` (`phase^N = 1 ↔ 2 ∣ N`).
2. **3D `ℝℙ³` `Pin⁻` vs. `Spin(Bℤ₂)` Dichotomy (from `Cl(4)` on `S³`):** Antipodal `Spin(4)` lift gives
   `η_Spin(ℝℙ³) = ∓1/4` and primitive 8th-root phase `exp(∓iπ/4)` (`phase^N = 1 ↔ 8 ∣ N`). Explicit
   `Pin⁻(4)` reflection `R_- = (i γ_3) ∘ r*` (`R_-² = -1`) and `Pin⁺(4)` reflection `R_+ = γ_3 ∘ r*` (`R_+² = +1`)
   anticommute with `dirac4D`, swap `ker(diracPlus k) ≃ₗ[ℂ] ker(diracMinus k)`, interchange the two Spin
   structures on `ℝℙ³`, and force exact spectral symmetry (`η_{Pin⁻}(ℝℙ³) = 0`) on the `Pin⁻` spectrum.
3. **Numerical `η`-Relations & Stiefel–Whitney Recurrence:** Exact magnitude relations (`1/8, 1/8, 1/4, 1/4, 1/2`),
   Dai–Freed phase-power relations (`16, 16, 8, 8, 2`), and Stiefel–Whitney hyperplane recurrence / mod-4
   periodicity across `ℝℙ⁵` (`Spin-ℤ₄`), `ℝℙ⁴` (`Pin⁺`), `ℝℙ³` (`Spin`), `ℝℙ²` (`Pin⁻`), `ℝℙ¹ = S¹` (`Spin`).
   No Smith homomorphism is constructed here; in the bordism literature (Kirby–Taylor 1990;
   Tachikawa–Yonekura 2018), standard Smith isomorphisms pair `Ω₅^{Spin-ℤ₄} ≅ Ω₄^{Pin⁺}` and
   `Ω₃^{Spin}(Bℤ₂) ≅ Ω₂^{Pin⁻}` (not 4D–3D or 2D–1D). Bordism-group identifications
   (`Ω₅^{Spin-ℤ₄} ≅ ℤ₁₆`, `Ω₄^{Pin⁺} ≅ ℤ₁₆`, `Ω₃^{Spin}(Bℤ₂) ≅ ℤ₈`, `Ω₃^{Pin⁻} = 0`,
   `Ω₂^{Pin⁻} ≅ ℤ₈`, `Ω₁^{Spin} = Ω₁^{Pin⁻} ≅ ℤ₂`) are cited from Kirby–Taylor 1990,
   Witten 2016 (RMP 88, 035001), and Tachikawa–Yonekura 2018; Lean proves the spectral invariants,
   phase orders, numerical relations, and characteristic-class identities.
-/

noncomputable section
namespace EverythingIsALie.Topology.SmithCascadePin
open Complex Real Filter _root_.Topology Matrix BigOperators

/-! ## Part 1: 1D Circle `S¹` Dirac Operator (`D = -i ∂_θ`), Periodic vs. Antiperiodic -/

/-- Fourier mode `θ ↦ exp(i (n + α) θ)` on `S¹ = ℝ / 2πℤ` (`α = 0` periodic, `α = 1/2` antiperiodic). -/
def fourierMode (α : ℝ) (n : ℤ) (θ : ℝ) : ℂ := Complex.exp (Complex.I * (((n : ℝ) + α : ℝ) : ℂ) * (θ : ℂ))
theorem hasDerivAt_fourierMode (α : ℝ) (n : ℤ) (θ : ℝ) :
    HasDerivAt (fourierMode α n) (Complex.I * (((n : ℝ) + α : ℝ) : ℂ) * fourierMode α n θ) θ := by
  have h := ((Complex.hasDerivAt_exp (Complex.I * (((n : ℝ) + α : ℝ) : ℂ) * (θ : ℂ))).comp (θ : ℂ)
    ((hasDerivAt_id' (θ : ℂ)).const_mul (Complex.I * (((n : ℝ) + α : ℝ) : ℂ)))).comp_ofReal
  convert h using 1
  · rfl
  · unfold fourierMode; ring
/-- Analytic eigenvalue equation `-i ∂_θ e^{i(n + α)θ} = (n + α) e^{i(n + α)θ}` and monodromy around `S¹`. -/
theorem diracS1_eigen_analytic (α : ℝ) (n : ℤ) (θ : ℝ) :
    -Complex.I * deriv (fourierMode α n) θ = (((n : ℝ) + α : ℝ) : ℂ) * fourierMode α n θ := by
  rw [(hasDerivAt_fourierMode α n θ).deriv]
  calc -Complex.I * (Complex.I * (((n : ℝ) + α : ℝ) : ℂ) * fourierMode α n θ)
      = -(Complex.I * Complex.I) * ((((n : ℝ) + α : ℝ) : ℂ) * fourierMode α n θ) := by ring
    _ = (((n : ℝ) + α : ℝ) : ℂ) * fourierMode α n θ := by rw [Complex.I_mul_I]; ring
theorem fourierMode_monodromy (α : ℝ) (n : ℤ) (θ : ℝ) :
    fourierMode α n (θ + 2 * Real.pi) = Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) * fourierMode α n θ := by
  unfold fourierMode; rw [← Complex.exp_add]
  have harg : Complex.I * (((n : ℝ) + α : ℝ) : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      (n : ℂ) * (2 * Real.pi * Complex.I) + (2 * Real.pi * Complex.I * (α : ℂ) + Complex.I * (((n : ℝ) + α : ℝ) : ℂ) * (θ : ℂ)) := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
theorem fourierMode_periodic (n : ℤ) (θ : ℝ) : fourierMode 0 n (θ + 2 * Real.pi) = fourierMode 0 n θ := by rw [fourierMode_monodromy]; simp
theorem fourierMode_antiperiodic (n : ℤ) (θ : ℝ) : fourierMode (1 / 2) n (θ + 2 * Real.pi) = -fourierMode (1 / 2) n θ := by
  rw [fourierMode_monodromy, show (2 : ℂ) * Real.pi * Complex.I * (((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]; ring

/-- Algebraic 1D Dirac operator `D_α` acting diagonally by `n + α` on finite Fourier spinors `ℤ →₀ ℂ`. -/
def diracS1 (α : ℝ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) where
  toFun f := Finsupp.onFinset f.support (fun n => (((n : ℝ) + α : ℝ) : ℂ) * f n) (fun n hn => Finsupp.mem_support_iff.mpr fun h => hn (by simp [h]))
  map_add' f g := by ext n; simp [mul_add]
  map_smul' c f := by ext n; simp [mul_left_comm]
theorem diracS1_apply (α : ℝ) (f : ℤ →₀ ℂ) (n : ℤ) : diracS1 α f n = (((n : ℝ) + α : ℝ) : ℂ) * f n := rfl
theorem diracS1_single (α : ℝ) (n : ℤ) : diracS1 α (Finsupp.single n (1 : ℂ)) = (((n : ℝ) + α : ℝ) : ℂ) • Finsupp.single n 1 := by
  ext m; rw [diracS1_apply, Finsupp.smul_apply, smul_eq_mul]; by_cases hm : m = n; · subst hm; rfl
  · simp [Ne.symm hm]
theorem s1AP_eig_ne_zero (n : ℤ) : (n : ℝ) + 1 / 2 ≠ 0 := fun h => by
  have h2 : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast (show ((2 * n + 1 : ℤ) : ℝ) = 0 by push_cast; linarith)
  omega
theorem s1AP_eig_symm (n : ℤ) : ((-1 - n : ℤ) : ℝ) + 1 / 2 = -((n : ℝ) + 1 / 2) := by push_cast; ring

/-- Antiperiodic (`α = 1/2`, NS) has `dim ker D_AP = 0`; periodic (`α = 0`, R) has `dim ker D_P = 1`. -/
theorem ker_diracS1_antiperiodic : LinearMap.ker (diracS1 (1 / 2)) = ⊥ := by
  ext f; simp only [LinearMap.mem_ker, Submodule.mem_bot]
  refine ⟨fun hf => Finsupp.ext fun n => ?_, fun h => by subst h; exact map_zero _⟩
  exact (mul_eq_zero.mp (by simpa [diracS1_apply] using DFunLike.congr_fun hf n)).resolve_left (Complex.ofReal_ne_zero.mpr (s1AP_eig_ne_zero n))
theorem finrank_ker_diracS1_antiperiodic : Module.finrank ℂ (LinearMap.ker (diracS1 (1 / 2))) = 0 := by rw [ker_diracS1_antiperiodic, finrank_bot]

theorem ker_diracS1_periodic : LinearMap.ker (diracS1 0) = Submodule.span ℂ ({Finsupp.single (0 : ℤ) (1 : ℂ)} : Set (ℤ →₀ ℂ)) := by
  ext f; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]; constructor
  · intro hf; refine ⟨f 0, Finsupp.ext fun n => ?_⟩
    by_cases hn : n = 0
    · subst hn; simp
    · have hfn : ((n : ℝ) : ℂ) * f n = 0 := by simpa [diracS1_apply] using DFunLike.congr_fun hf n
      simp [Ne.symm hn, (mul_eq_zero.mp hfn).resolve_left (Complex.ofReal_ne_zero.mpr (Int.cast_ne_zero.mpr hn))]
  · rintro ⟨c, rfl⟩; ext n; rw [diracS1_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hn : n = 0; · subst hn; simp
    · simp [Ne.symm hn]
theorem finrank_ker_diracS1_periodic : Module.finrank ℂ (LinearMap.ker (diracS1 0)) = 1 := by
  rw [ker_diracS1_periodic]; exact finrank_span_singleton (Finsupp.single_ne_zero.mpr one_ne_zero)

/-- Symmetric cutoff spectral asymmetry vanishes identically on `S¹_AP` and on nonzero modes of `S¹_P` for every `N` and weight `w`. -/
theorem s1AP_cutoff_asym_zero (N : ℕ) (w : ℝ → ℝ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ) - 1) N, (if (0 : ℝ) < (n : ℝ) + 1 / 2 then (1 : ℝ) else -1) * w |(n : ℝ) + 1 / 2| = 0 := by
  set S := ∑ n ∈ Finset.Icc (-(N : ℤ) - 1) N, (if (0 : ℝ) < (n : ℝ) + 1 / 2 then (1 : ℝ) else -1) * w |(n : ℝ) + 1 / 2|
  have hneg : S = -S := by
    have hbij : S = ∑ n ∈ Finset.Icc (-(N : ℤ) - 1) N, (if (0 : ℝ) < ((-1 - n : ℤ) : ℝ) + 1 / 2 then (1 : ℝ) else -1) * w |((-1 - n : ℤ) : ℝ) + 1 / 2| :=
      Finset.sum_bij (fun n _ => -1 - n) (fun n hn => by rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ hab => by omega) (fun m hm => ⟨-1 - m, by rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun n _ => by rw [show (-1 - (-1 - n) : ℤ) = n by omega])
    conv_lhs => rw [hbij]
    rw [show -S = ∑ n ∈ Finset.Icc (-(N : ℤ) - 1) N, -((if (0 : ℝ) < (n : ℝ) + 1 / 2 then (1 : ℝ) else -1) * w |(n : ℝ) + 1 / 2|) by simp [S, Finset.sum_neg_distrib]]
    refine Finset.sum_congr rfl fun n _ => ?_; rw [s1AP_eig_symm, abs_neg]; have hne := s1AP_eig_ne_zero n
    by_cases hp : (0 : ℝ) < (n : ℝ) + 1 / 2
    · rw [if_pos hp, if_neg (by linarith)]; ring
    · rw [if_neg hp, if_pos (by rcases lt_or_gt_of_ne hne with h | h <;> linarith)]; ring
  linarith

theorem s1P_cutoff_asym_zero (N : ℕ) (w : ℝ → ℝ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (if n = 0 then (0 : ℝ) else if (0 : ℤ) < n then (1 : ℝ) else -1) * w |(n : ℝ)| = 0 := by
  set S := ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (if n = 0 then (0 : ℝ) else if (0 : ℤ) < n then (1 : ℝ) else -1) * w |(n : ℝ)|
  have hneg : S = -S := by
    have hbij : S = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (if -n = 0 then (0 : ℝ) else if (0 : ℤ) < -n then (1 : ℝ) else -1) * w |((-n : ℤ) : ℝ)| :=
      Finset.sum_bij (fun n _ => -n) (fun n hn => by rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ hab => by omega) (fun m hm => ⟨-m, by rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun n _ => by rw [neg_neg])
    conv_lhs => rw [hbij]
    rw [show -S = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, -((if n = 0 then (0 : ℝ) else if (0 : ℤ) < n then (1 : ℝ) else -1) * w |(n : ℝ)|) by simp [S, Finset.sum_neg_distrib]]
    refine Finset.sum_congr rfl fun n _ => ?_; rw [Int.cast_neg, abs_neg]
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases hp : (0 : ℤ) < n
      · rw [if_neg (by omega), if_neg (by omega), if_neg h0, if_pos hp]; ring
      · rw [if_neg (by omega), if_pos (by omega), if_neg h0, if_neg hp]; ring
  linarith

/-- Paired Abel-regularized spectral asymmetry series, reduced APS invariants `η̄`, and `ℤ₂` phase on `S¹`. -/
def s1APAbelSeries (t : ℝ) : ℝ := ∑' n : ℕ, ((1 : ℝ) * t ^ ((n : ℝ) + 1 / 2) + (-1 : ℝ) * t ^ ((n : ℝ) + 1 / 2))
def s1PAbelSeries (t : ℝ) : ℝ := ∑' n : ℕ, ((1 : ℝ) * t ^ ((n + 1 : ℕ) : ℝ) + (-1 : ℝ) * t ^ ((n + 1 : ℕ) : ℝ))
theorem s1APAbelSeries_eq_zero (t : ℝ) : s1APAbelSeries t = 0 := by simp [s1APAbelSeries]
theorem s1PAbelSeries_eq_zero (t : ℝ) : s1PAbelSeries t = 0 := by simp [s1PAbelSeries]
private lemma nhdsWithin_one_Iio_neBot : (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact Set.mem_Iic.mpr (le_refl 1))
theorem tendsto_s1APAbelSeries : Tendsto s1APAbelSeries (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  rw [show s1APAbelSeries = fun _ => 0 from funext s1APAbelSeries_eq_zero]; exact tendsto_const_nhds
theorem tendsto_s1PAbelSeries : Tendsto s1PAbelSeries (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  rw [show s1PAbelSeries = fun _ => 0 from funext s1PAbelSeries_eq_zero]; exact tendsto_const_nhds

def etaBarS1AP : ℝ := (limUnder (nhdsWithin (1 : ℝ) (Set.Iio 1)) s1APAbelSeries + (Module.finrank ℂ (LinearMap.ker (diracS1 (1 / 2))) : ℝ)) / 2
def etaBarS1P : ℝ := (limUnder (nhdsWithin (1 : ℝ) (Set.Iio 1)) s1PAbelSeries + (Module.finrank ℂ (LinearMap.ker (diracS1 0)) : ℝ)) / 2
def s1AntiperiodicDaiFreedPhase (N : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (etaBarS1AP : ℂ)))
def s1PeriodicDaiFreedPhase (N : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (etaBarS1P : ℂ)))
theorem etaBarS1AP_eq : etaBarS1AP = 0 := by have := nhdsWithin_one_Iio_neBot; rw [etaBarS1AP, tendsto_s1APAbelSeries.limUnder_eq, finrank_ker_diracS1_antiperiodic]; norm_num
theorem etaBarS1P_eq : etaBarS1P = 1 / 2 := by have := nhdsWithin_one_Iio_neBot; rw [etaBarS1P, tendsto_s1PAbelSeries.limUnder_eq, finrank_ker_diracS1_periodic]; norm_num
theorem s1AntiperiodicDaiFreedPhase_eq_one (N : ℤ) : s1AntiperiodicDaiFreedPhase N = 1 := by simp [s1AntiperiodicDaiFreedPhase, etaBarS1AP_eq]
theorem s1PeriodicDaiFreedPhase_one : s1PeriodicDaiFreedPhase 1 = -1 := by
  rw [s1PeriodicDaiFreedPhase, etaBarS1P_eq, show (2 : ℂ) * Real.pi * Complex.I * (((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

private lemma exp_two_pi_I_rat_eq_one_iff (q : ℕ) (hq : 0 < q) (s : ℂ) (hs : s = 1 ∨ s = -1) (N : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (s / (q : ℂ)))) = 1 ↔ (q : ℤ) ∣ N := by
  rw [Complex.exp_eq_one_iff]
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  constructor
  · rintro ⟨k, hk⟩; have hdiv : (N : ℂ) * (s / (q : ℂ)) = (k : ℂ) := mul_right_cancel₀ h2piI (by linear_combination hk)
    rcases hs with rfl | rfl
    · exact ⟨k, Int.cast_injective (show (N : ℂ) = (((q : ℤ) * k : ℤ) : ℂ) by push_cast; field_simp [hqC] at hdiv; linear_combination hdiv)⟩
    · exact ⟨-k, Int.cast_injective (show (N : ℂ) = (((q : ℤ) * (-k) : ℤ) : ℂ) by push_cast; field_simp [hqC] at hdiv; linear_combination -hdiv)⟩
  · rintro ⟨k, rfl⟩; rcases hs with rfl | rfl <;> [exact ⟨k, by push_cast; field_simp [hqC]⟩; exact ⟨-k, by push_cast; field_simp [hqC]⟩]

/-- Exact `ℤ₂` periodicity of the periodic circle Dai–Freed phase (`phase(S¹_P)^N = 1 ↔ 2 ∣ N`). -/
theorem s1Periodic_z2_anomaly_iff (N : ℤ) : s1PeriodicDaiFreedPhase N = 1 ↔ (2 : ℤ) ∣ N := by
  rw [s1PeriodicDaiFreedPhase, etaBarS1P_eq]; simpa using exp_two_pi_I_rat_eq_one_iff 2 (by decide) 1 (Or.inl rfl) N

/-! ## Part 2: 3D `ℝℙ³` Exact `Pin⁻` vs. `Spin(Bℤ₂)` Dichotomy (from `Cl(4)` on `S³`) -/

private def swap02 : Fin 4 ≃ Fin 4 where
  toFun | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3
  invFun | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma rename_swap02_mem_homPoly4 {k : ℕ} {p : MvPolynomial (Fin 4) ℂ} (hp : p ∈ LensSpace3DDiracEta.HomPoly4 k) :
    MvPolynomial.rename swap02 p ∈ LensSpace3DDiracEta.HomPoly4 k := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢; intro m hm
  have h1 := MvPolynomial.coeff_rename_mapDomain swap02 swap02.injective p (m.mapDomain swap02)
  rw [← Finsupp.mapDomain_comp, show (swap02 ∘ swap02 : Fin 4 → Fin 4) = id from funext swap02.left_inv, Finsupp.mapDomain_id] at h1
  rw [h1] at hm
  have hw : Finsupp.weight (1 : Fin 4 → ℕ) (m.mapDomain swap02) = Finsupp.weight (1 : Fin 4 → ℕ) m := by
    have hdeg : ∀ d : Fin 4 →₀ ℕ, Finsupp.weight (1 : Fin 4 → ℕ) d = d 0 + d 1 + d 2 + d 3 := fun d => by
      rw [show (1 : Fin 4 → ℕ) = fun _ => 1 from rfl, DFunLike.congr_fun Finsupp.degree_eq_weight_one.symm d, Finsupp.degree_apply, ← Fin.sum_univ_four]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
    have hval : ∀ i : Fin 4, (m.mapDomain swap02) i = m (swap02 i) := fun i => by
      have h := Finsupp.mapDomain_apply swap02.injective m (swap02 i); rwa [show swap02 (swap02 i) = i from swap02.left_inv i] at h
    rw [hdeg, hdeg, hval 0, hval 1, hval 2, hval 3]; simp only [swap02, Equiv.coe_fn_mk]; omega
  rw [← hw]; exact hp hm

/-- Polynomial reflection `r : (z₁, z₂, z̄₁, z̄₂) ↦ (z̄₁, z₂, z₁, z̄₂)` (i.e. `x₃ ↦ -x₃` in `ℝ⁴`). -/
def reflPoly4 (k : ℕ) : LensSpace3DDiracEta.HomPoly4 k →ₗ[ℂ] LensSpace3DDiracEta.HomPoly4 k where
  toFun p := ⟨MvPolynomial.rename swap02 p.1, rename_swap02_mem_homPoly4 p.2⟩
  map_add' p q := Subtype.ext (map_add (MvPolynomial.rename swap02) p.1 q.1)
  map_smul' c p := Subtype.ext (by simp [Algebra.smul_def])
theorem reflPoly4_sq (k : ℕ) : (reflPoly4 k).comp (reflPoly4 k) = LinearMap.id :=
  LinearMap.ext fun p => Subtype.ext <| by
    change MvPolynomial.rename swap02 (MvPolynomial.rename swap02 p.1) = p.1
    rw [MvPolynomial.rename_rename, show (swap02 ∘ swap02 : Fin 4 → Fin 4) = id from funext swap02.left_inv]
    exact congrArg (fun f => f p.1) (MvPolynomial.rename_id (R := ℂ) (σ := Fin 4))
private lemma pderivHom_comp_reflPoly4 (i : Fin 4) (k : ℕ) :
    (LensSpace3DDiracEta.pderivHom i k).comp (reflPoly4 (k + 1)) = (reflPoly4 k).comp (LensSpace3DDiracEta.pderivHom (swap02 i) k) := by
  refine LinearMap.ext fun p => Subtype.ext ?_
  change MvPolynomial.pderiv i (MvPolynomial.rename swap02 p.1) = MvPolynomial.rename swap02 (MvPolynomial.pderiv (swap02 i) p.1)
  induction p.1 using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a j ha =>
    simp only [map_mul, MvPolynomial.rename_X, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, ha, Pi.single_apply]
    have hiff : swap02 j = i ↔ j = swap02 i := by fin_cases i <;> fin_cases j <;> decide
    by_cases h1 : swap02 j = i
    · rw [if_pos h1, if_pos (hiff.mp h1)]; simp
    · rw [if_neg h1, if_neg (mt hiff.mpr h1)]; simp
theorem dCoordHom_comp_reflPoly4 (k : ℕ) (μ : Fin 4) :
    (LensSpace3DDiracEta.dCoordHom k μ).comp (reflPoly4 (k + 1)) =
      (if μ = 3 then (-1 : ℂ) else 1) • (reflPoly4 k).comp (LensSpace3DDiracEta.dCoordHom k μ) := by
  have h := fun i p => LinearMap.congr_fun (pderivHom_comp_reflPoly4 i k) p
  fin_cases μ <;> refine LinearMap.ext fun p => ?_
  · rw [if_neg (by decide), one_smul]; have h0 := h 0 p; have h2 := h 2 p
    simp only [LensSpace3DDiracEta.dCoordHom, LinearMap.comp_apply, LinearMap.add_apply, map_add, swap02, Equiv.coe_fn_mk] at h0 h2 ⊢; rw [h0, h2, add_comm]
  · rw [if_neg (by decide), one_smul]; have h1 := h 1 p; have h3 := h 3 p
    simp only [LensSpace3DDiracEta.dCoordHom, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, swap02, Equiv.coe_fn_mk] at h1 h3 ⊢; rw [h1, h3]
  · rw [if_neg (by decide), one_smul]; have h1 := h 1 p; have h3 := h 3 p
    simp only [LensSpace3DDiracEta.dCoordHom, LinearMap.comp_apply, LinearMap.add_apply, map_add, swap02, Equiv.coe_fn_mk] at h1 h3 ⊢; rw [h1, h3]
  · rw [if_pos (by decide)]; have h0 := h 0 p; have h2 := h 2 p
    simp only [LensSpace3DDiracEta.dCoordHom, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, swap02, Equiv.coe_fn_mk] at h0 h2 ⊢; rw [h0, h2, neg_one_smul]; module

/-- Explicit `Pin⁺(4)` reflection `R_+ = γ_3 ∘ r*` (`R_+² = +1`) and `Pin⁻(4)` reflection `R_- = (i γ_3) ∘ r*` (`R_-² = -1`). -/
def pinPlusRefl4 (k : ℕ) : (Fin 4 → LensSpace3DDiracEta.HomPoly4 k) →ₗ[ℂ] (Fin 4 → LensSpace3DDiracEta.HomPoly4 k) where
  toFun ψ a := ∑ b : Fin 4, LensSpace3DDiracEta.cliffordGamma 3 a b • reflPoly4 k (ψ b)
  map_add' _ _ := by ext; simp [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c _ := by ext; simp [map_smul, smul_comm c, Finset.smul_sum]
def pinMinusRefl4 (k : ℕ) : (Fin 4 → LensSpace3DDiracEta.HomPoly4 k) →ₗ[ℂ] (Fin 4 → LensSpace3DDiracEta.HomPoly4 k) := Complex.I • pinPlusRefl4 k
private lemma cliffordGamma3_sq : LensSpace3DDiracEta.cliffordGamma 3 * LensSpace3DDiracEta.cliffordGamma 3 = 1 :=
  smul_right_injective (Matrix (Fin 4) (Fin 4) ℂ) (by norm_num : (2 : ℂ) ≠ 0) (by simpa [two_smul] using LensSpace3DDiracEta.cliffordGamma_anticomm 3 3)
private lemma cliffordGamma3_mul_comm (μ : Fin 4) :
    LensSpace3DDiracEta.cliffordGamma μ * LensSpace3DDiracEta.cliffordGamma 3 =
      (if μ = 3 then (1 : ℂ) else -1) • (LensSpace3DDiracEta.cliffordGamma 3 * LensSpace3DDiracEta.cliffordGamma μ) := by
  by_cases hμ : μ = 3; · subst hμ; simp
  · have ha := LensSpace3DDiracEta.cliffordGamma_anticomm μ 3; rw [if_neg hμ, zero_smul] at ha
    rw [if_neg hμ, neg_smul, one_smul]; exact eq_neg_of_add_eq_zero_left ha
theorem pinPlusRefl4_sq (k : ℕ) : (pinPlusRefl4 k).comp (pinPlusRefl4 k) = LinearMap.id := by
  refine LinearMap.ext fun ψ => funext fun a => ?_
  have hr : ∀ c : Fin 4, reflPoly4 k (reflPoly4 k (ψ c)) = ψ c := fun c => LinearMap.congr_fun (reflPoly4_sq k) (ψ c)
  calc (pinPlusRefl4 k) (pinPlusRefl4 k ψ) a
      = ∑ b : Fin 4, ∑ c : Fin 4, (LensSpace3DDiracEta.cliffordGamma 3 a b * LensSpace3DDiracEta.cliffordGamma 3 b c) • ψ c := by simp only [pinPlusRefl4, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hr, Finset.smul_sum, smul_smul]
    _ = ∑ c : Fin 4, (LensSpace3DDiracEta.cliffordGamma 3 * LensSpace3DDiracEta.cliffordGamma 3) a c • ψ c := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_apply, Finset.sum_smul]
    _ = ψ a := by rw [cliffordGamma3_sq]; simp [Matrix.one_apply]
theorem pinMinusRefl4_sq (k : ℕ) : (pinMinusRefl4 k).comp (pinMinusRefl4 k) = -LinearMap.id := by
  refine LinearMap.ext fun ψ => ?_; have h := LinearMap.congr_fun (pinPlusRefl4_sq k) ψ
  simp only [pinMinusRefl4, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul, Complex.I_mul_I, LinearMap.neg_apply, LinearMap.id_apply] at h ⊢; rw [h]; exact neg_one_smul ℂ ψ

/-- Both `Pin⁺(4)` and `Pin⁻(4)` reflections anticommute with the 4D Euclidean Dirac operator `dirac4D`. -/
theorem dirac4D_anticomm_pinPlusRefl4 (k : ℕ) :
    (LensSpace3DDiracEta.dirac4D k).comp (pinPlusRefl4 (k + 1)) = -((pinPlusRefl4 k).comp (LensSpace3DDiracEta.dirac4D k)) := by
  refine LinearMap.ext fun ψ => funext fun a => ?_
  have hL : LensSpace3DDiracEta.dirac4D k (pinPlusRefl4 (k + 1) ψ) a =
      ∑ μ : Fin 4, ∑ c : Fin 4, ((if μ = 3 then (-1 : ℂ) else 1) * (LensSpace3DDiracEta.cliffordGamma μ * LensSpace3DDiracEta.cliffordGamma 3) a c) •
        reflPoly4 k (LensSpace3DDiracEta.dCoordHom k μ (ψ c)) := by
    simp only [LensSpace3DDiracEta.dirac4D, pinPlusRefl4, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun μ _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
    have hd := LinearMap.congr_fun (dCoordHom_comp_reflPoly4 k μ) (ψ c); simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hd
    simp_rw [hd, smul_smul, ← Finset.sum_smul]; congr 1; rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  have hR : -pinPlusRefl4 k (LensSpace3DDiracEta.dirac4D k ψ) a =
      ∑ μ : Fin 4, ∑ c : Fin 4, (-((LensSpace3DDiracEta.cliffordGamma 3 * LensSpace3DDiracEta.cliffordGamma μ) a c)) •
        reflPoly4 k (LensSpace3DDiracEta.dCoordHom k μ (ψ c)) := by
    have hpos : pinPlusRefl4 k (LensSpace3DDiracEta.dirac4D k ψ) a =
        ∑ μ : Fin 4, ∑ c : Fin 4, ((LensSpace3DDiracEta.cliffordGamma 3 * LensSpace3DDiracEta.cliffordGamma μ) a c) •
          reflPoly4 k (LensSpace3DDiracEta.dCoordHom k μ (ψ c)) := by
      simp only [LensSpace3DDiracEta.dirac4D, pinPlusRefl4, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_smul, Matrix.mul_apply]
    rw [hpos, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun μ _ => ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => (neg_smul _ _).symm
  change LensSpace3DDiracEta.dirac4D k (pinPlusRefl4 (k + 1) ψ) a = -pinPlusRefl4 k (LensSpace3DDiracEta.dirac4D k ψ) a
  rw [hL, hR]; refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun c _ => ?_
  rw [cliffordGamma3_mul_comm μ, Matrix.smul_apply, smul_eq_mul]; by_cases hμ : μ = 3 <;> simp [hμ]

theorem dirac4D_anticomm_pinMinusRefl4 (k : ℕ) :
    (LensSpace3DDiracEta.dirac4D k).comp (pinMinusRefl4 (k + 1)) = -((pinMinusRefl4 k).comp (LensSpace3DDiracEta.dirac4D k)) := by
  refine LinearMap.ext fun ψ => ?_; have h := LinearMap.congr_fun (dirac4D_anticomm_pinPlusRefl4 k) ψ
  simp only [pinMinusRefl4, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.neg_apply, map_smul] at h ⊢; rw [h, smul_neg]

/-- Chiral blocks of `pinMinusRefl4`: `pinMinusReflPM : P_k ⊗ Δ₄⁺ → P_k ⊗ Δ₄⁻` and `pinMinusReflMP : P_k ⊗ Δ₄⁻ → P_k ⊗ Δ₄⁺`. -/
def pinMinusReflPM (k : ℕ) : (LensSpace3DDiracEta.HomPoly4 k × LensSpace3DDiracEta.HomPoly4 k) →ₗ[ℂ] (LensSpace3DDiracEta.HomPoly4 k × LensSpace3DDiracEta.HomPoly4 k) :=
  LinearMap.prodMap (reflPoly4 k) (-(reflPoly4 k))
def pinMinusReflMP (k : ℕ) : (LensSpace3DDiracEta.HomPoly4 k × LensSpace3DDiracEta.HomPoly4 k) →ₗ[ℂ] (LensSpace3DDiracEta.HomPoly4 k × LensSpace3DDiracEta.HomPoly4 k) :=
  LinearMap.prodMap (-(reflPoly4 k)) (reflPoly4 k)

theorem pinMinusRefl4_chiral_blocks (k : ℕ) (ψ : Fin 4 → LensSpace3DDiracEta.HomPoly4 k) :
    (pinMinusRefl4 k ψ 0, pinMinusRefl4 k ψ 1) = pinMinusReflMP k (ψ 2, ψ 3) ∧ (pinMinusRefl4 k ψ 2, pinMinusRefl4 k ψ 3) = pinMinusReflPM k (ψ 0, ψ 1) := by
  have hfin : (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 ∧ (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 ∧
      (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 ∧ (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 :=
    ⟨Equiv.symm_apply_eq _ |>.mpr rfl, Equiv.symm_apply_eq _ |>.mpr rfl, Equiv.symm_apply_eq _ |>.mpr rfl, Equiv.symm_apply_eq _ |>.mpr rfl⟩
  have hcomp : ∀ a : Fin 4, pinMinusRefl4 k ψ a = match a with
      | 0 => (pinMinusReflMP k (ψ 2, ψ 3)).1 | 1 => (pinMinusReflMP k (ψ 2, ψ 3)).2
      | 2 => (pinMinusReflPM k (ψ 0, ψ 1)).1 | 3 => (pinMinusReflPM k (ψ 0, ψ 1)).2 := fun a => by
    fin_cases a <;> simp [pinMinusRefl4, pinPlusRefl4, pinMinusReflMP, pinMinusReflPM, LensSpace3DDiracEta.cliffordGamma,
      LensSpace3DDiracEta.sigmaBlock, LensSpace3DDiracEta.sigmaBarBlock, Fin.sum_univ_four, Matrix.coe_reindexAlgEquiv,
      Matrix.reindex_apply, Matrix.submatrix_apply, hfin, Matrix.fromBlocks, smul_smul, Complex.I_mul_I]
  exact ⟨Prod.ext (hcomp 0) (hcomp 1), Prod.ext (hcomp 2) (hcomp 3)⟩

theorem pinMinusReflMP_comp_PM (k : ℕ) : (pinMinusReflMP k).comp (pinMinusReflPM k) = -LinearMap.id := by
  have hsq : ∀ p, reflPoly4 k (reflPoly4 k p) = p := fun p => LinearMap.congr_fun (reflPoly4_sq k) p
  refine LinearMap.ext fun ⟨p, q⟩ => Prod.ext ?_ ?_ <;> simp [pinMinusReflMP, pinMinusReflPM, hsq]
theorem pinMinusReflPM_comp_MP (k : ℕ) : (pinMinusReflPM k).comp (pinMinusReflMP k) = -LinearMap.id := by
  have hsq : ∀ p, reflPoly4 k (reflPoly4 k p) = p := fun p => LinearMap.congr_fun (reflPoly4_sq k) p
  refine LinearMap.ext fun ⟨p, q⟩ => Prod.ext ?_ ?_ <;> simp [pinMinusReflMP, pinMinusReflPM, hsq]

theorem diracMinus_comp_pinMinusReflPM (k : ℕ) :
    (LensSpace3DDiracEta.diracMinus k).comp (pinMinusReflPM k) = -((pinMinusReflMP (k - 1)).comp (LensSpace3DDiracEta.diracPlus k)) := by
  cases k with
  | zero => ext x <;> simp [LensSpace3DDiracEta.diracMinus, LensSpace3DDiracEta.diracPlus]
  | succ k =>
    refine LinearMap.ext fun ⟨p, q⟩ => ?_; let ψ : Fin 4 → LensSpace3DDiracEta.HomPoly4 (k + 1) := ![p, q, 0, 0]
    have h4 := LinearMap.congr_fun (dirac4D_anticomm_pinMinusRefl4 k) ψ
    have hpair : (LensSpace3DDiracEta.dirac4D k (pinMinusRefl4 (k + 1) ψ) 0, LensSpace3DDiracEta.dirac4D k (pinMinusRefl4 (k + 1) ψ) 1) =
        -(pinMinusRefl4 k (LensSpace3DDiracEta.dirac4D k ψ) 0, pinMinusRefl4 k (LensSpace3DDiracEta.dirac4D k ψ) 1) := Prod.ext (congrFun h4 0) (congrFun h4 1)
    rw [(LensSpace3DDiracEta.dirac4D_eq_chiral_blocks k _).1, (pinMinusRefl4_chiral_blocks (k + 1) ψ).2, (pinMinusRefl4_chiral_blocks k _).1, (LensSpace3DDiracEta.dirac4D_eq_chiral_blocks k ψ).2] at hpair
    simpa [ψ] using hpair

theorem diracPlus_comp_pinMinusReflMP (k : ℕ) :
    (LensSpace3DDiracEta.diracPlus k).comp (pinMinusReflMP k) = -((pinMinusReflPM (k - 1)).comp (LensSpace3DDiracEta.diracMinus k)) := by
  cases k with
  | zero => ext x <;> simp [LensSpace3DDiracEta.diracMinus, LensSpace3DDiracEta.diracPlus]
  | succ k =>
    refine LinearMap.ext fun ⟨p, q⟩ => ?_; let ψ : Fin 4 → LensSpace3DDiracEta.HomPoly4 (k + 1) := ![0, 0, p, q]
    have h4 := LinearMap.congr_fun (dirac4D_anticomm_pinMinusRefl4 k) ψ
    have hpair : (LensSpace3DDiracEta.dirac4D k (pinMinusRefl4 (k + 1) ψ) 2, LensSpace3DDiracEta.dirac4D k (pinMinusRefl4 (k + 1) ψ) 3) =
        -(pinMinusRefl4 k (LensSpace3DDiracEta.dirac4D k ψ) 2, pinMinusRefl4 k (LensSpace3DDiracEta.dirac4D k ψ) 3) := Prod.ext (congrFun h4 2) (congrFun h4 3)
    rw [(LensSpace3DDiracEta.dirac4D_eq_chiral_blocks k _).2, (pinMinusRefl4_chiral_blocks (k + 1) ψ).1, (pinMinusRefl4_chiral_blocks k _).2, (LensSpace3DDiracEta.dirac4D_eq_chiral_blocks k ψ).1] at hpair
    simpa [ψ] using hpair

/-- Exact `Pin⁻(4)` reflection isomorphism swapping the `+(k + 3/2)` and `-(k + 3/2)` Dirac eigenspaces on `S³`. -/
def s3HarmSwapEquiv (k : ℕ) : LinearMap.ker (LensSpace3DDiracEta.diracPlus k) ≃ₗ[ℂ] LinearMap.ker (LensSpace3DDiracEta.diracMinus k) where
  toFun x := ⟨pinMinusReflPM k x.1, by rw [LinearMap.mem_ker]; have h := LinearMap.congr_fun (diracMinus_comp_pinMinusReflPM k) x.1; simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.mem_ker.mp x.2, map_zero, neg_zero] at h; exact h⟩
  invFun y := ⟨-pinMinusReflMP k y.1, by rw [LinearMap.mem_ker, map_neg]; have h := LinearMap.congr_fun (diracPlus_comp_pinMinusReflMP k) y.1; simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.mem_ker.mp y.2, map_zero, neg_zero] at h; rw [h, neg_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv x := Subtype.ext <| by have h := LinearMap.congr_fun (pinMinusReflMP_comp_PM k) x.1; simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at h; simp [h]
  right_inv y := Subtype.ext <| by have h := LinearMap.congr_fun (pinMinusReflPM_comp_MP k) y.1; simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at h; simp [map_neg, h]

/-- At `θ = π` (antipodal map on `S³`), `gPoly π k = (-1)^k`, `gSpinPlus π k = (-1)^{k+1}`, `gSpinMinus π k = (-1)^k`. -/
theorem gPoly_pi (k : ℕ) : LensSpace3DDiracEta.gPoly Real.pi k = ((-1 : ℂ) ^ k) • LinearMap.id := by
  apply (LensSpace3DDiracEta.homPoly4Basis k).ext; intro d
  simp only [LensSpace3DDiracEta.gPoly, Module.Basis.constr_basis, LinearMap.smul_apply, LinearMap.id_apply]; congr 1
  have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by rw [show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  have hd : d.1 0 + d.1 1 + d.1 2 + d.1 3 = k := (Finset.mem_filter.mp d.2).2
  have hsub : ((d.1 0 + d.1 1 : ℤ) - (d.1 2 + d.1 3 : ℤ)) = (k : ℤ) - 2 * (d.1 2 + d.1 3 : ℤ) := by omega
  rw [hexp, hsub, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, show (2 * (d.1 2 + d.1 3 : ℤ)) = ((2 * (d.1 2 + d.1 3) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul]; norm_num
theorem gSpinPlus_pi (k : ℕ) : LensSpace3DDiracEta.gSpinPlus Real.pi k = ((-1 : ℂ) ^ (k + 1)) • LinearMap.id := by
  have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by rw [show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  refine LinearMap.ext fun ⟨p, q⟩ => Prod.ext ?_ ?_ <;> simp [LensSpace3DDiracEta.gSpinPlus, gPoly_pi, hexp, smul_smul, pow_succ']
theorem gSpinMinus_pi (k : ℕ) : LensSpace3DDiracEta.gSpinMinus Real.pi k = ((-1 : ℂ) ^ k) • LinearMap.id := by
  refine LinearMap.ext fun ⟨p, q⟩ => Prod.ext ?_ ?_ <;> simp [LensSpace3DDiracEta.gSpinMinus, gPoly_pi]

/-- Surviving `+(k + 3/2)` and `-(k + 3/2)` Dirac eigenspaces on `ℝℙ³` for Spin structure `s : Bool`. -/
def rp3SpinPos (s : Bool) (k : ℕ) : Submodule ℂ (LensSpace3DDiracEta.HomPoly4 k × LensSpace3DDiracEta.HomPoly4 k) :=
  LinearMap.ker (LensSpace3DDiracEta.diracPlus k) ⊓ LinearMap.ker (LensSpace3DDiracEta.gSpinPlus Real.pi k - (if s then (1 : ℂ) else -1) • LinearMap.id)
def rp3SpinNeg (s : Bool) (k : ℕ) : Submodule ℂ (LensSpace3DDiracEta.HomPoly4 k × LensSpace3DDiracEta.HomPoly4 k) :=
  LinearMap.ker (LensSpace3DDiracEta.diracMinus k) ⊓ LinearMap.ker (LensSpace3DDiracEta.gSpinMinus Real.pi k - (if s then (1 : ℂ) else -1) • LinearMap.id)

/-- The `Pin⁻(4)` reflection swaps `+(k + 3/2)` modes of Spin structure `s` with `-(k + 3/2)` modes of `!s`. -/
def rp3SpinSwapPosToNeg (s : Bool) (k : ℕ) : rp3SpinPos s k ≃ₗ[ℂ] rp3SpinNeg (!s) k where
  toFun x := ⟨pinMinusReflPM k x.1, by
    refine ⟨(s3HarmSwapEquiv k ⟨x.1, x.2.1⟩).2, ?_⟩
    have hx := LinearMap.mem_ker.mp x.2.2; show pinMinusReflPM k x.1 ∈ LinearMap.ker _; rw [LinearMap.mem_ker]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, gSpinPlus_pi, gSpinMinus_pi, sub_eq_zero] at hx ⊢
    rw [show ((-1 : ℂ) ^ k) • pinMinusReflPM k x.1 = -pinMinusReflPM k (((-1 : ℂ) ^ (k + 1)) • x.1) by rw [map_smul, pow_succ', neg_one_mul]; module, hx, map_smul]
    cases s
    · simp; module
    · simp⟩
  invFun y := ⟨-pinMinusReflMP k y.1, by
    refine ⟨((s3HarmSwapEquiv k).symm ⟨y.1, y.2.1⟩).2, ?_⟩
    have hy := LinearMap.mem_ker.mp y.2.2; show -pinMinusReflMP k y.1 ∈ LinearMap.ker _; rw [LinearMap.mem_ker]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, gSpinPlus_pi, gSpinMinus_pi, sub_eq_zero] at hy ⊢
    rw [show ((-1 : ℂ) ^ (k + 1)) • -pinMinusReflMP k y.1 = pinMinusReflMP k (((-1 : ℂ) ^ k) • y.1) by rw [map_smul, pow_succ', neg_one_mul]; module, hy, map_smul]
    cases s
    · simp
    · simp; module⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv x := Subtype.ext <| by have h := LinearMap.congr_fun (pinMinusReflMP_comp_PM k) x.1; simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at h; simp [h]
  right_inv y := Subtype.ext <| by have h := LinearMap.congr_fun (pinMinusReflPM_comp_MP k) y.1; simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at h; simp [map_neg, h]

private lemma ker_sign_smul_sub (a b : ℂ) {V : Type*} [AddCommGroup V] [Module ℂ V] :
    LinearMap.ker ((a • LinearMap.id : V →ₗ[ℂ] V) - b • LinearMap.id) = if a = b then ⊤ else ⊥ := by
  have heq : (a • LinearMap.id : V →ₗ[ℂ] V) - b • LinearMap.id = (a - b) • LinearMap.id := by ext x; simp [sub_smul]
  rw [heq]; by_cases hab : a = b; · subst hab; simp
  · simp [hab, LinearMap.ker_smul _ _ (sub_ne_zero.mpr hab)]

theorem finrank_rp3SpinPos (s : Bool) (k : ℕ) : Module.finrank ℂ (rp3SpinPos s k) = if s = decide (Odd k) then (k + 1) * (k + 2) else 0 := by
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  rw [rp3SpinPos, gSpinPlus_pi, ker_sign_smul_sub]
  rcases Nat.even_or_odd k with he | ho
  · have hp : (-1 : ℂ) ^ (k + 1) = -1 := by rw [pow_succ, he.neg_one_pow]; norm_num
    have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr he
    rw [hp]; cases s
    · rw [show (if false then (1 : ℂ) else -1) = -1 from rfl, if_pos rfl, inf_top_eq, LensSpace3DDiracEta.finrank_ker_diracPlus]; simp [hno]
    · rw [show (if true then (1 : ℂ) else -1) = 1 from rfl, if_neg hne, inf_bot_eq, finrank_bot]; simp [hno]
  · have hp : (-1 : ℂ) ^ (k + 1) = 1 := by rw [pow_succ, ho.neg_one_pow]; norm_num
    rw [hp]; cases s
    · rw [show (if false then (1 : ℂ) else -1) = -1 from rfl, if_neg hne.symm, inf_bot_eq, finrank_bot]; simp [ho]
    · rw [show (if true then (1 : ℂ) else -1) = 1 from rfl, if_pos rfl, inf_top_eq, LensSpace3DDiracEta.finrank_ker_diracPlus]; simp [ho]

theorem finrank_rp3SpinNeg (s : Bool) (k : ℕ) : Module.finrank ℂ (rp3SpinNeg s k) = if s = decide (Even k) then (k + 1) * (k + 2) else 0 := by
  have heq := LinearEquiv.finrank_eq (rp3SpinSwapPosToNeg (!s) k); rw [Bool.not_not] at heq; rw [← heq, finrank_rp3SpinPos]
  rcases Nat.even_or_odd k with he | ho
  · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr he; cases s <;> simp [he, hno]
  · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr ho; cases s <;> simp [ho, hne]

theorem rp3Spin_level_asym (s : Bool) (k : ℕ) :
    (Module.finrank ℂ (rp3SpinPos s k) : ℂ) - (Module.finrank ℂ (rp3SpinNeg s k) : ℂ) =
      (if s then (1 : ℂ) else -1) * ((2 : ℂ)⁻¹ * LensSpace3DDiracEta.s3DiracCharDiff k Real.pi) := by
  rw [finrank_rp3SpinPos, finrank_rp3SpinNeg, LensSpace3DDiracEta.s3DiracCharDiff_pi]
  rcases Nat.even_or_odd k with he | ho
  · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr he; cases s <;> simp [he, hno, pow_succ, he.neg_one_pow] <;> ring
  · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr ho; cases s <;> simp [ho, hne, pow_succ, ho.neg_one_pow] <;> ring

theorem rp3Spin_abel_series_eq (s : Bool) (t : ℝ) :
    (∑' k : ℕ, ((Module.finrank ℂ (rp3SpinPos s k) : ℂ) - (Module.finrank ℂ (rp3SpinNeg s k) : ℂ)) * (t : ℂ) ^ k) =
      if s then LensSpace3DDiracEta.lensSpace3DAbelSeries 2 t else LensSpace3DDiracEta.rp3OppositeSpinSeries t := by
  have h0 : ∑' k : ℕ, LensSpace3DDiracEta.s3DiracCharDiff k 0 * (t : ℂ) ^ k = 0 := by simp_rw [LensSpace3DDiracEta.s3DiracCharDiff_zero, zero_mul, tsum_zero]
  have hterm : (fun k : ℕ => ((Module.finrank ℂ (rp3SpinPos s k) : ℂ) - (Module.finrank ℂ (rp3SpinNeg s k) : ℂ)) * (t : ℂ) ^ k) =
      fun k : ℕ => ((if s then (1 : ℂ) else -1) * (2 : ℂ)⁻¹) * (LensSpace3DDiracEta.s3DiracCharDiff k Real.pi * (t : ℂ) ^ k) := by ext k; rw [rp3Spin_level_asym]; ring
  rw [hterm, tsum_mul_left]; cases s <;> simp [LensSpace3DDiracEta.rp3OppositeSpinSeries, LensSpace3DDiracEta.lensSpace3DAbelSeries, Finset.sum_range_succ, h0]
/-- Exact `ℝℙ³` `Spin(Bℤ₂)` `η`-invariant (`-1/4`) and primitive 8th-root Dai–Freed phase (`ℤ₈` periodicity). -/
def etaSpinRP3 : ℝ := LensSpace3DDiracEta.lensSpace3DEta 2
def rp3SpinDaiFreedPhase (N : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (etaSpinRP3 / 2 : ℂ)))
theorem etaSpinRP3_eq : etaSpinRP3 = -(1 / 4 : ℝ) := LensSpace3DDiracEta.lensSpace3D_eta_rp3
theorem rp3Spin_abel_limits :
    Tendsto (fun t : ℝ => ∑' k : ℕ, ((Module.finrank ℂ (rp3SpinPos true k) : ℂ) - (Module.finrank ℂ (rp3SpinNeg true k) : ℂ)) * (t : ℂ) ^ k) (nhdsWithin 1 (Set.Iio 1)) (nhds (etaSpinRP3 : ℂ)) ∧
    Tendsto (fun t : ℝ => ∑' k : ℕ, ((Module.finrank ℂ (rp3SpinPos false k) : ℂ) - (Module.finrank ℂ (rp3SpinNeg false k) : ℂ)) * (t : ℂ) ^ k) (nhdsWithin 1 (Set.Iio 1)) (nhds (-(etaSpinRP3 : ℂ))) :=
  ⟨by simpa [rp3Spin_abel_series_eq true, etaSpinRP3] using LensSpace3DDiracEta.lensSpace3D_dirac_eta_exact 2 (le_refl 2),
   by simpa [rp3Spin_abel_series_eq false, etaSpinRP3_eq] using LensSpace3DDiracEta.rp3_opposite_spin_eta_exact⟩
theorem rp3SpinDaiFreedPhase_eq_exp_pi (N : ℤ) : rp3SpinDaiFreedPhase N = Complex.exp (Real.pi * Complex.I * ((N : ℂ) * (etaSpinRP3 : ℂ))) := by unfold rp3SpinDaiFreedPhase; congr 1; ring
theorem rp3_spin_z8_anomaly_iff (N : ℤ) : rp3SpinDaiFreedPhase N = 1 ↔ (8 : ℤ) ∣ N := by
  have h := exp_two_pi_I_rat_eq_one_iff 8 (by decide) (-1) (Or.inr rfl) N
  rwa [show Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (-1 / ((8 : ℕ) : ℂ)))) = rp3SpinDaiFreedPhase N by rw [rp3SpinDaiFreedPhase, etaSpinRP3_eq]; congr 1; push_cast; ring] at h
theorem rp3_spin_order_8_lower_bound : (∀ N : ℤ, 1 ≤ N → N < 8 → rp3SpinDaiFreedPhase N ≠ 1) ∧ rp3SpinDaiFreedPhase 8 = 1 :=
  ⟨fun N h1 h8 h => by obtain ⟨k, hk⟩ := (rp3_spin_z8_anomaly_iff N).mp h; omega, (rp3_spin_z8_anomaly_iff 8).mpr (dvd_refl 8)⟩

/-- `Pin⁻` reflection-invariant spectral asymmetry on `ℝℙ³` vanishes identically at every level `k`, giving `η_{Pin⁻}(ℝℙ³) = 0`. -/
def rp3PinMinusAsym (k : ℕ) : ℂ :=
  ((Module.finrank ℂ (rp3SpinPos true k) + Module.finrank ℂ (rp3SpinPos false k) : ℕ) : ℂ) -
    ((Module.finrank ℂ (rp3SpinNeg true k) + Module.finrank ℂ (rp3SpinNeg false k) : ℕ) : ℂ)
theorem rp3PinMinusAsym_eq_zero (k : ℕ) : rp3PinMinusAsym k = 0 := by
  have h1 : Module.finrank ℂ (rp3SpinPos true k) = Module.finrank ℂ (rp3SpinNeg false k) := LinearEquiv.finrank_eq (rp3SpinSwapPosToNeg true k)
  have h2 : Module.finrank ℂ (rp3SpinPos false k) = Module.finrank ℂ (rp3SpinNeg true k) := LinearEquiv.finrank_eq (rp3SpinSwapPosToNeg false k)
  unfold rp3PinMinusAsym; rw [h1, h2, add_comm, sub_self]
def rp3PinMinusAbelSeries (t : ℝ) : ℂ := ∑' k : ℕ, rp3PinMinusAsym k * (t : ℂ) ^ k
def etaPinMinusRP3 : ℝ := (limUnder (nhdsWithin (1 : ℝ) (Set.Iio 1)) rp3PinMinusAbelSeries).re
theorem rp3PinMinusAbelSeries_eq_zero (t : ℝ) : rp3PinMinusAbelSeries t = 0 := by simp [rp3PinMinusAbelSeries, rp3PinMinusAsym_eq_zero]
theorem tendsto_rp3PinMinusAbelSeries : Tendsto rp3PinMinusAbelSeries (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  rw [show rp3PinMinusAbelSeries = fun _ => 0 from funext rp3PinMinusAbelSeries_eq_zero]; exact tendsto_const_nhds
theorem etaPinMinusRP3_eq_zero : etaPinMinusRP3 = 0 := by have := nhdsWithin_one_Iio_neBot; rw [etaPinMinusRP3, tendsto_rp3PinMinusAbelSeries.limUnder_eq, Complex.zero_re]

/-- Direct `Pin⁻(4)` commutation with the scalar antipodal map `gPoly π k = (-1)^k` on `ker D_k^±`
induces an explicit positive/negative eigenspace isomorphism at every level `k`. -/
def rp3PolyAntipodalSwap (k : ℕ) :
    ↥(LinearMap.ker (LensSpace3DDiracEta.diracPlus k) ⊓ LinearMap.ker (LensSpace3DDiracEta.gSpinMinus Real.pi k - LinearMap.id)) ≃ₗ[ℂ]
      ↥(LinearMap.ker (LensSpace3DDiracEta.diracMinus k) ⊓ LinearMap.ker (LensSpace3DDiracEta.gSpinMinus Real.pi k - LinearMap.id)) where
  toFun x := ⟨pinMinusReflPM k x.1, by
    refine ⟨(s3HarmSwapEquiv k ⟨x.1, x.2.1⟩).2, ?_⟩
    have hx := LinearMap.mem_ker.mp x.2.2; show pinMinusReflPM k x.1 ∈ LinearMap.ker _; rw [LinearMap.mem_ker]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, gSpinMinus_pi, sub_eq_zero] at hx ⊢; rw [← map_smul, hx]⟩
  invFun y := ⟨-pinMinusReflMP k y.1, by
    refine ⟨((s3HarmSwapEquiv k).symm ⟨y.1, y.2.1⟩).2, ?_⟩
    have hy := LinearMap.mem_ker.mp y.2.2; show -pinMinusReflMP k y.1 ∈ LinearMap.ker _; rw [LinearMap.mem_ker]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, gSpinMinus_pi, sub_eq_zero] at hy ⊢; rw [smul_neg, ← map_smul, hy]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv x := Subtype.ext <| by have h := LinearMap.congr_fun (pinMinusReflMP_comp_PM k) x.1; simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at h; simp [h]
  right_inv y := Subtype.ext <| by have h := LinearMap.congr_fun (pinMinusReflPM_comp_MP k) y.1; simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at h; simp [map_neg, h]

/-- 3D `Pin⁺` vs. `Pin⁻` Clifford algebraic dichotomy: `R_+² = +1` vs. `R_-² = -1` in `Cl(4)`,
and `(σ₁σ₂σ₃)² = -I₂` (`Cl(3,0)`) vs. `((iσ₁)(iσ₂)(iσ₃))² = +I₂` (`Cl(0,3)`). -/
theorem pin3D_plus_vs_minus_algebraic_dichotomy (k : ℕ) :
    (pinPlusRefl4 k).comp (pinPlusRefl4 k) = LinearMap.id ∧ (pinMinusRefl4 k).comp (pinMinusRefl4 k) = -LinearMap.id ∧
    (RP2PinMinusDiracEta.pauli3D 0 * RP2PinMinusDiracEta.pauli3D 1 * RP2PinMinusDiracEta.pauli3D 2) ^ 2 = -1 ∧
    ((Complex.I • RP2PinMinusDiracEta.pauli3D 0) * (Complex.I • RP2PinMinusDiracEta.pauli3D 1) * (Complex.I • RP2PinMinusDiracEta.pauli3D 2)) ^ 2 = 1 :=
  ⟨pinPlusRefl4_sq k, pinMinusRefl4_sq k,
   by rw [RP2PinMinusDiracEta.pauli3D_volume_element, sq, smul_mul_smul_comm, Complex.I_mul_I, Matrix.mul_one, neg_one_smul],
   by rw [RP2PinMinusDiracEta.pinMinus3D_clifford_and_volume.2, one_pow]⟩

/-! ## Part 3: Unified 5D → 4D → 3D → 2D → 1D Smith-Cascade Theorem -/

/-- Dai–Freed phase `exp(2πi N η_DF(ℝℙ⁵))` of `N` `Spin-ℤ₄` fermions on `ℝℙ⁵` (exact `ℤ₁₆` periodicity). -/
def rp5DaiFreedPhase (N : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * ((etaDaiFreedRP5 : ℚ) : ℂ)))
theorem rp5_z16_phase_iff (N : ℤ) : rp5DaiFreedPhase N = 1 ↔ (16 : ℤ) ∣ N := by
  have h := exp_two_pi_I_rat_eq_one_iff 16 (by decide) (-1) (Or.inr rfl) N
  rwa [show Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (-1 / ((16 : ℕ) : ℂ)))) = rp5DaiFreedPhase N by rw [rp5DaiFreedPhase, etaDaiFreedRP5_eq]; congr 1; push_cast; ring] at h

/-- Exact magnitude cascade across all five dimensions (`1/8, 1/8, 1/4, 1/4, 1/2`). -/
theorem smith_cascade_eta_magnitudes :
    |(etaRP5 : ℝ)| = 1 / 8 ∧ |(RP4PinPlusDiracEta.etaPinPlusRP4).re| = 1 / 8 ∧
    |etaSpinRP3| = 1 / 4 ∧ |RP2PinMinusDiracEta.etaPinMinusRP2| = 1 / 4 ∧ etaBarS1P = 1 / 2 ∧
    |(etaRP5 : ℝ)| = |(RP4PinPlusDiracEta.etaPinPlusRP4).re| ∧ |(RP4PinPlusDiracEta.etaPinPlusRP4).re| = (1 / 2) * |etaSpinRP3| ∧
    |etaSpinRP3| = |RP2PinMinusDiracEta.etaPinMinusRP2| ∧ |RP2PinMinusDiracEta.etaPinMinusRP2| = (1 / 2) * etaBarS1P ∧
    |(etaRP5 : ℝ)| = (1 / 4) * etaBarS1P := by
  rw [show (etaRP5 : ℝ) = -(1 / 8 : ℝ) by unfold etaRP5; norm_num, RP4PinPlusDiracEta.etaPinPlusRP4_eq, etaSpinRP3_eq, RP2PinMinusDiracEta.etaPinMinusRP2_eq, etaBarS1P_eq]; norm_num

/-- Exact Dai–Freed phase-power cascade across 5D (`ℤ₁₆`), 4D (`ℤ₁₆`), 3D (`ℤ₈`), 2D (`ℤ₈`), and 1D (`ℤ₂`). -/
theorem smith_cascade_phase_powers (N : ℤ) :
    rp5DaiFreedPhase N ^ 2 = rp3SpinDaiFreedPhase N ∧ RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase N ^ 2 = RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase N ∧
    RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase N ^ 4 = s1PeriodicDaiFreedPhase N ∧ rp3SpinDaiFreedPhase N ^ 4 = s1PeriodicDaiFreedPhase N ∧
    rp5DaiFreedPhase N ^ 8 = s1PeriodicDaiFreedPhase N ∧ RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase N ^ 8 = s1PeriodicDaiFreedPhase N ∧
    rp5DaiFreedPhase N * RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase N = 1 ∧ rp3SpinDaiFreedPhase N * RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase N = 1 := by
  have h53 : rp5DaiFreedPhase N ^ 2 = rp3SpinDaiFreedPhase N := by rw [rp5DaiFreedPhase, rp3SpinDaiFreedPhase, etaDaiFreedRP5_eq, etaSpinRP3_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h42 : RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase N ^ 2 = RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase N := by rw [RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase, RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase, RP4PinPlusDiracEta.etaPinPlusRP4_eq, RP2PinMinusDiracEta.etaPinMinusRP2_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h21 : RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase N ^ 4 = s1PeriodicDaiFreedPhase N := by rw [RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase, s1PeriodicDaiFreedPhase, RP2PinMinusDiracEta.etaPinMinusRP2_eq, etaBarS1P_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h31 : rp3SpinDaiFreedPhase N ^ 4 = s1PeriodicDaiFreedPhase N := by rw [rp3SpinDaiFreedPhase, s1PeriodicDaiFreedPhase, etaSpinRP3_eq, etaBarS1P_eq, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]; exact ⟨-N, by push_cast; ring⟩
  have h54 : rp5DaiFreedPhase N * RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase N = 1 := by rw [rp5DaiFreedPhase, RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase, etaDaiFreedRP5_eq, RP4PinPlusDiracEta.etaPinPlusRP4_eq, ← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
  have h32 : rp3SpinDaiFreedPhase N * RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase N = 1 := by rw [rp3SpinDaiFreedPhase, RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase, etaSpinRP3_eq, RP2PinMinusDiracEta.etaPinMinusRP2_eq, ← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
  exact ⟨h53, h42, h21, h31, by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, h53, h31], by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, h42, h21], h54, h32⟩
theorem smith_cascade_phase_orders (N : ℤ) :
    (rp5DaiFreedPhase N = 1 ↔ (16 : ℤ) ∣ N) ∧ (RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase N = 1 ↔ (16 : ℤ) ∣ N) ∧
    (rp3SpinDaiFreedPhase N = 1 ↔ (8 : ℤ) ∣ N) ∧ (RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase N = 1 ↔ (8 : ℤ) ∣ N) ∧ (s1PeriodicDaiFreedPhase N = 1 ↔ (2 : ℤ) ∣ N) :=
  ⟨rp5_z16_phase_iff N, RP4PinPlusDiracEta.rp4_pinPlus_z16_anomaly_iff N, rp3_spin_z8_anomaly_iff N, RP2PinMinusDiracEta.rp2_pinMinus_z8_anomaly_iff N, s1Periodic_z2_anomaly_iff N⟩

/-! ## Part 4: Algebraic Smith-Homomorphism & Stiefel–Whitney Parity Bridge (`BordismHomology`) -/

/-- Hyperplane-restriction Whitney sum recurrence `Tℝℙ^{n+1}|_{ℝℙⁿ} ≅ Tℝℙⁿ ⊕ 𝒪(1)` in degrees `1` and `2`. -/
theorem rpSW_hyperplane_step_one (n : ℕ) (hn : 1 ≤ n) : BordismHomology.rpSW (n + 1) 1 = BordismHomology.rpSW n 1 + 1 := by
  rw [BordismHomology.rpSW_one (n + 1) (by omega), BordismHomology.rpSW_one n hn]; push_cast; rfl
theorem rpSW_hyperplane_step_two (n : ℕ) (hn : 2 ≤ n) : BordismHomology.rpSW (n + 1) 2 = BordismHomology.rpSW n 2 + BordismHomology.rpSW n 1 := by
  rw [BordismHomology.rpSW_eq_choose (n + 1) 2 (by omega), BordismHomology.rpSW_eq_choose n 2 hn, BordismHomology.rpSW_eq_choose n 1 (by omega), Nat.choose_succ_succ (n + 1) 1, Nat.cast_add, add_comm]
theorem rpSW_hyperplane_step_pinMinus (n : ℕ) (hn : 2 ≤ n) :
    BordismHomology.rpSW (n + 1) 2 + (BordismHomology.rpSW (n + 1) 1) ^ 2 = BordismHomology.rpSW n 2 + 1 := by
  rw [rpSW_hyperplane_step_two n hn, rpSW_hyperplane_step_one n (by omega)]
  have hsq : ∀ a : ZMod 2, a + (a + 1) ^ 2 = 1 := by decide
  linear_combination hsq (BordismHomology.rpSW n 1)

/-- Exact mod-4 Bott periodicity of `(w₁, w₂)` along the hyperplane cascade `ℝℙⁿ ⊃ ℝℙ^{n-1}` for all `n ≥ 2`. -/
theorem rpSW_mod4_periodicity (n : ℕ) (hn : 2 ≤ n) :
    BordismHomology.rpSW (n + 4) 1 = BordismHomology.rpSW n 1 ∧ BordismHomology.rpSW (n + 4) 2 = BordismHomology.rpSW n 2 := by
  have h1 := rpSW_hyperplane_step_one n (by omega); have h1' := rpSW_hyperplane_step_one (n + 1) (by omega)
  have h1'' := rpSW_hyperplane_step_one (n + 2) (by omega); have h1''' := rpSW_hyperplane_step_one (n + 3) (by omega)
  have h2 := rpSW_hyperplane_step_two n hn; have h2' := rpSW_hyperplane_step_two (n + 1) (by omega)
  have h2'' := rpSW_hyperplane_step_two (n + 2) (by omega); have h2''' := rpSW_hyperplane_step_two (n + 3) (by omega)
  rw [h1''', h1'', h1', h1, h2''', h2'', h2', h2, h1'', h1', h1]
  have hz : ∀ a b : ZMod 2, a + 1 + 1 + 1 + 1 = a ∧ b + a + (a + 1) + (a + 1 + 1) + (a + 1 + 1 + 1) = b := by decide
  exact hz (BordismHomology.rpSW n 1) (BordismHomology.rpSW n 2)

/-- Exact tangential-structure classification across `ℝℙ⁵ (Spin-ℤ₄) ⊃ ℝℙ⁴ (Pin⁺) ⊃ ℝℙ³ (Spin) ⊃ ℝℙ² (Pin⁻) ⊃ ℝℙ¹ = S¹ (Spin)`. -/
theorem rp_cascade_tangential_classification :
    (BordismHomology.rpSW 5 1 = 0 ∧ BordismHomology.rpSW 5 2 = 1 ∧ BordismHomology.rpSW 5 2 + (BordismHomology.rpSW 5 1) ^ 2 = 1) ∧
    (BordismHomology.rpSW 4 1 = 1 ∧ BordismHomology.rpSW 4 2 = 0 ∧ BordismHomology.rpSW 4 2 + (BordismHomology.rpSW 4 1) ^ 2 = 1) ∧
    (BordismHomology.rpSW 3 1 = 0 ∧ BordismHomology.rpSW 3 2 = 0 ∧ BordismHomology.rpSW 3 2 + (BordismHomology.rpSW 3 1) ^ 2 = 0) ∧
    (BordismHomology.rpSW 2 1 = 1 ∧ BordismHomology.rpSW 2 2 = 1 ∧ BordismHomology.rpSW 2 2 + (BordismHomology.rpSW 2 1) ^ 2 = 0) ∧
    (BordismHomology.rpSW 1 1 = 0 ∧ BordismHomology.rpSW 1 2 = 0 ∧ BordismHomology.rpSW 1 2 + (BordismHomology.rpSW 1 1) ^ 2 = 0) :=
  let h := BordismHomology.rp_low_dim_sanity; ⟨h.2.2.2.2.1, h.2.2.2.1, h.2.2.1, h.2.1, h.1⟩

/-! ## Part 5: Master Summary Theorem & Sanity Checks -/

theorem smith_cascade_pin_dirac_eta_master :
    (Module.finrank ℂ (LinearMap.ker (diracS1 (1 / 2))) = 0 ∧ etaBarS1AP = 0 ∧ (∀ N : ℤ, s1AntiperiodicDaiFreedPhase N = 1) ∧
      Module.finrank ℂ (LinearMap.ker (diracS1 0)) = 1 ∧ etaBarS1P = 1 / 2 ∧ s1PeriodicDaiFreedPhase 1 = -1 ∧ (∀ N : ℤ, s1PeriodicDaiFreedPhase N = 1 ↔ (2 : ℤ) ∣ N)) ∧
    (etaSpinRP3 = -(1 / 4 : ℝ) ∧ (∀ N : ℤ, rp3SpinDaiFreedPhase N = 1 ↔ (8 : ℤ) ∣ N) ∧
      (∀ k : ℕ, (pinMinusRefl4 k).comp (pinMinusRefl4 k) = -LinearMap.id ∧ (pinPlusRefl4 k).comp (pinPlusRefl4 k) = LinearMap.id ∧ rp3PinMinusAsym k = 0) ∧ etaPinMinusRP3 = 0) ∧
    (|(etaRP5 : ℝ)| = |(RP4PinPlusDiracEta.etaPinPlusRP4).re| ∧ |(RP4PinPlusDiracEta.etaPinPlusRP4).re| = (1 / 2) * |etaSpinRP3| ∧
      |etaSpinRP3| = |RP2PinMinusDiracEta.etaPinMinusRP2| ∧ |RP2PinMinusDiracEta.etaPinMinusRP2| = (1 / 2) * etaBarS1P) ∧
    (∀ N : ℤ, rp5DaiFreedPhase N ^ 2 = rp3SpinDaiFreedPhase N ∧ RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase N ^ 2 = RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase N ∧
      RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase N ^ 4 = s1PeriodicDaiFreedPhase N ∧ rp3SpinDaiFreedPhase N ^ 4 = s1PeriodicDaiFreedPhase N) ∧
    ((∀ n : ℕ, 2 ≤ n → BordismHomology.rpSW (n + 4) 1 = BordismHomology.rpSW n 1 ∧ BordismHomology.rpSW (n + 4) 2 = BordismHomology.rpSW n 2) ∧
      (BordismHomology.rpSW 5 1 = 0 ∧ BordismHomology.rpSW 5 2 = 1) ∧ (BordismHomology.rpSW 4 1 = 1 ∧ BordismHomology.rpSW 4 2 = 0) ∧
      (BordismHomology.rpSW 3 1 = 0 ∧ BordismHomology.rpSW 3 2 = 0) ∧ (BordismHomology.rpSW 2 1 = 1 ∧ BordismHomology.rpSW 2 2 + (BordismHomology.rpSW 2 1) ^ 2 = 0) ∧
      (BordismHomology.rpSW 1 1 = 0 ∧ BordismHomology.rpSW 1 2 = 0)) :=
  ⟨⟨finrank_ker_diracS1_antiperiodic, etaBarS1AP_eq, s1AntiperiodicDaiFreedPhase_eq_one, finrank_ker_diracS1_periodic, etaBarS1P_eq, s1PeriodicDaiFreedPhase_one, s1Periodic_z2_anomaly_iff⟩,
   ⟨etaSpinRP3_eq, rp3_spin_z8_anomaly_iff, fun k => ⟨pinMinusRefl4_sq k, pinPlusRefl4_sq k, rp3PinMinusAsym_eq_zero k⟩, etaPinMinusRP3_eq_zero⟩,
   ⟨smith_cascade_eta_magnitudes.2.2.2.2.2.1, smith_cascade_eta_magnitudes.2.2.2.2.2.2.1, smith_cascade_eta_magnitudes.2.2.2.2.2.2.2.1, smith_cascade_eta_magnitudes.2.2.2.2.2.2.2.2.1⟩,
   fun N => ⟨(smith_cascade_phase_powers N).1, (smith_cascade_phase_powers N).2.1, (smith_cascade_phase_powers N).2.2.1, (smith_cascade_phase_powers N).2.2.2.1⟩,
   ⟨rpSW_mod4_periodicity, ⟨rp_cascade_tangential_classification.1.1, rp_cascade_tangential_classification.1.2.1⟩, ⟨rp_cascade_tangential_classification.2.1.1, rp_cascade_tangential_classification.2.1.2.1⟩,
    ⟨rp_cascade_tangential_classification.2.2.1.1, rp_cascade_tangential_classification.2.2.1.2.1⟩, ⟨rp_cascade_tangential_classification.2.2.2.1.1, rp_cascade_tangential_classification.2.2.2.1.2.2⟩,
    ⟨rp_cascade_tangential_classification.2.2.2.2.1, rp_cascade_tangential_classification.2.2.2.2.2.1⟩⟩⟩

/-- Concrete sanity checks across all 5 dimensions (`ℝℙ⁵, ℝℙ⁴, ℝℙ³, ℝℙ², S¹`). -/
example : Module.finrank ℂ (rp3SpinPos true 0) = 0 ∧ Module.finrank ℂ (rp3SpinNeg true 0) = 2 ∧
    Module.finrank ℂ (rp3SpinPos true 1) = 6 ∧ Module.finrank ℂ (rp3SpinNeg true 1) = 0 ∧
    rp3PinMinusAsym 0 = 0 ∧ rp3PinMinusAsym 1 = 0 ∧ rp3SpinDaiFreedPhase 4 = -1 ∧ rp3SpinDaiFreedPhase 8 = 1 ∧
    rp5DaiFreedPhase 8 = -1 ∧ rp5DaiFreedPhase 16 = 1 ∧ s1PeriodicDaiFreedPhase 1 = -1 ∧ s1PeriodicDaiFreedPhase 2 = 1 :=
  ⟨by rw [finrank_rp3SpinPos]; decide, by rw [finrank_rp3SpinNeg]; decide, by rw [finrank_rp3SpinPos]; decide, by rw [finrank_rp3SpinNeg]; decide,
   rp3PinMinusAsym_eq_zero 0, rp3PinMinusAsym_eq_zero 1,
   by rw [rp3SpinDaiFreedPhase, etaSpinRP3_eq, show 2 * (Real.pi : ℂ) * Complex.I * ((4 : ℤ) * (((-(1 / 4 : ℝ) : ℝ) : ℂ) / 2)) = -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one],
   rp3_spin_order_8_lower_bound.2,
   by rw [rp5DaiFreedPhase, etaDaiFreedRP5_eq, show 2 * (Real.pi : ℂ) * Complex.I * ((8 : ℤ) * ((-(1 / 16 : ℚ) : ℚ) : ℂ)) = -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one],
   (rp5_z16_phase_iff 16).mpr (dvd_refl 16), s1PeriodicDaiFreedPhase_one, (s1Periodic_z2_anomaly_iff 2).mpr (dvd_refl 2)⟩

end EverythingIsALie.Topology.SmithCascadePin
