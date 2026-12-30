/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop.TorusHeatBounds1D
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# 3D Lattice Green's Function & Exact Momentum-Space Fourier Representations

Defines the 3D lattice Green's function `green3D R` and the 3D static dipole potential
`staticPotential3D R := 2 * (green3D 0 - green3D R)` via the continuous-time simple random walk
heat kernel `rw1D t n` (`RW1DKernel.lean`), and establishes their exact Brillouin-zone momentum
integrals via Tonelli and Fubini:

1. `integrableOn_rw1D_cube`, `green3D_zero_le`: `green3D 0 ≤ 5 / 4`.
2. `integrableOn_inv_lapSymbol3D`: `1 / lapSymbol3D` is integrable on `brillouin3D = [-π, π)³`.
3. `green3D_eq_fourier` and `staticPotential3D_eq_fourier`:
   - `green3D R = (1 / (2π)³) ∫_{[-π, π)³} cos(R q₂) / lapSymbol3D(q) dq`,
   - `staticPotential3D R = (1 / (2π)³) ∫_{[-π, π)³} (4 sin²(R q₂ / 2)) / lapSymbol3D(q) dq`.
4. `staticPotential3D_pos`: `0 < staticPotential3D R` for every `R ≥ 1`.
-/

open scoped Real ENNReal BigOperators
open MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop

noncomputable section

/-- 3D lattice Laplacian Fourier symbol `λ₃(q) = ∑_{ν=0}^2 4 sin²(q_ν / 2)`. -/
def lapSymbol3D (q : Fin 3 → ℝ) : ℝ :=
  ∑ ν : Fin 3, 4 * (Real.sin (q ν / 2)) ^ 2

/-- 3D Brillouin zone `[-π, π)³`. -/
def brillouin3D : Set (Fin 3 → ℝ) :=
  Set.univ.pi fun _ : Fin 3 => Set.Ico (-Real.pi) Real.pi

/-- 3D lattice Green's function `G_{3D}(0, 0, R) = ∫_0^∞ (p_t(0))² p_t(R) dt`. -/
def green3D (R : ℕ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (rw1D t 0) ^ 2 * rw1D t (R : ℤ)

/-- 3D static dipole potential `V_{3D}(R) = 2 (G_{3D}(0) - G_{3D}(R))`. -/
def staticPotential3D (R : ℕ) : ℝ :=
  2 * (green3D 0 - green3D R)

lemma lapSymbol3D_nonneg (q : Fin 3 → ℝ) : 0 ≤ lapSymbol3D q :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma lapSymbol3D_pos_of_mem_brillouin3D {q : Fin 3 → ℝ} (hq : q ∈ brillouin3D) (hne : q ≠ 0) :
    0 < lapSymbol3D q := by
  have hEx : ∃ ν : Fin 3, q ν ≠ 0 := by
    by_contra hAll; push Not at hAll; exact hne (funext hAll)
  obtain ⟨ν, hν⟩ := hEx
  have hB : -Real.pi ≤ q ν ∧ q ν < Real.pi := hq ν (Set.mem_univ ν)
  have hSinNe : Real.sin (q ν / 2) ≠ 0 := by
    intro h0
    rcases Real.sin_eq_zero_iff.mp h0 with ⟨k, hk⟩
    have hEq : q ν = 2 * (k : ℝ) * Real.pi := by linarith
    have hk0 : k = 0 := by
      have hPiPos := Real.pi_pos
      have h1 : -(1 : ℝ) ≤ 2 * (k : ℝ) := by nlinarith
      have h2 : 2 * (k : ℝ) < 1 := by nlinarith
      have hk1 : -1 ≤ 2 * k := by exact_mod_cast h1
      have hk2 : 2 * k < 1 := by exact_mod_cast h2
      omega
    rw [hk0, Int.cast_zero, mul_zero, zero_mul] at hEq
    exact hν hEq
  have hTermPos : 0 < 4 * (Real.sin (q ν / 2)) ^ 2 := by positivity
  have hLe : 4 * (Real.sin (q ν / 2)) ^ 2 ≤ lapSymbol3D q :=
    Finset.single_le_sum (f := fun i => 4 * (Real.sin (q i / 2)) ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ ν)
  linarith

lemma continuousOn_rw1D (n : ℤ) : ContinuousOn (fun t : ℝ => rw1D t n) (Set.Ici 0) := by
  have hEq : Set.EqOn (fun t : ℝ => rw1D t n)
      (fun t : ℝ => (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) * Real.cos ((n : ℝ) * θ)) (Set.Ici 0) :=
    fun t ht => rw1D_eq_integral ht n
  refine ContinuousOn.congr (ContinuousOn.mul continuousOn_const ?_) hEq
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ : ℝ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro t _; exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro t ht
    filter_upwards with θ
    rw [Real.norm_eq_abs, abs_mul]
    have hExp : Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.sin (θ / 2)), Set.mem_Ici.mp ht])
    calc |Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2)| * |Real.cos ((n : ℝ) * θ)|
        ≤ 1 * 1 := mul_le_mul (by rw [abs_of_pos (Real.exp_pos _)]; exact hExp) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · exact integrableOn_const (by simp [Real.volume_Ioo])
  · filter_upwards with θ; exact Continuous.continuousOn (by fun_prop)

lemma integrableOn_rw1D_cube (n : ℤ) :
    IntegrableOn (fun t : ℝ => (rw1D t 0) ^ 2 * rw1D t n) (Set.Ioi 0) := by
  have hSplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h => if h1 : t ≤ 1 then Or.inl ⟨h, h1⟩ else Or.inr (lt_of_not_ge h1),
      fun h => h.elim (fun h => h.1) (fun h => lt_trans zero_lt_one h)⟩
  rw [hSplit, integrableOn_union]
  have hCont : ContinuousOn (fun t : ℝ => (rw1D t 0) ^ 2 * rw1D t n) (Set.Ici 0) :=
    ((continuousOn_rw1D 0).pow 2).mul (continuousOn_rw1D n)
  constructor
  · have hIcc : ContinuousOn (fun t : ℝ => (rw1D t 0) ^ 2 * rw1D t n) (Set.Icc (0 : ℝ) 1) :=
      hCont.mono fun t ht => ht.1
    exact hIcc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · have hDom : IntegrableOn (fun t : ℝ => (1 / 8 : ℝ) * t ^ (-(3 / 2 : ℝ))) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul (1 / 8)
    have hIoi : ContinuousOn (fun t : ℝ => (rw1D t 0) ^ 2 * rw1D t n) (Set.Ioi (1 : ℝ)) :=
      hCont.mono fun t ht => le_of_lt (lt_trans zero_lt_one (Set.mem_Ioi.mp ht))
    refine Integrable.mono' hDom (hIoi.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (rw1D_nonneg ht0.le n))]
    have h0 : rw1D t 0 ≤ 1 / (2 * Real.sqrt t) := rw1D_zero_le_inv_two_sqrt ht0
    have hn : rw1D t n ≤ rw1D t 0 := rw1D_le_rw1D_zero ht0.le n
    calc (rw1D t 0) ^ 2 * rw1D t n
        ≤ (1 / (2 * Real.sqrt t)) ^ 2 * (1 / (2 * Real.sqrt t)) :=
          mul_le_mul (pow_le_pow_left₀ (rw1D_nonneg ht0.le 0) h0 2) (hn.trans h0)
            (rw1D_nonneg ht0.le n) (by positivity)
      _ = (1 / 8 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by
          have : (Real.sqrt t) ^ 3 = t ^ (3 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
          rw [Real.rpow_neg ht0.le, ← this]; ring

lemma green3D_zero_le : green3D 0 ≤ 5 / 4 := by
  have hInt := integrableOn_rw1D_cube 0
  have hSplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h => if h1 : t ≤ 1 then Or.inl ⟨h, h1⟩ else Or.inr (lt_of_not_ge h1),
      fun h => h.elim (fun h => h.1) (fun h => lt_trans zero_lt_one h)⟩
  have hDisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  unfold green3D; rw [Nat.cast_zero, hSplit, setIntegral_union hDisj measurableSet_Ioi
    (hInt.mono_set (by rw [hSplit]; exact Set.subset_union_left))
    (hInt.mono_set (by rw [hSplit]; exact Set.subset_union_right))]
  have h1 : ∫ t in Set.Ioc (0 : ℝ) 1, (rw1D t 0) ^ 2 * rw1D t 0 ≤ 1 := by
    have hM := setIntegral_mono_on (hInt.mono_set (by rw [hSplit]; exact Set.subset_union_left))
      (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc fun t ht => by
        have hle := rw1D_le_one ht.1.le 0; have hnn := rw1D_nonneg ht.1.le 0; nlinarith
    simpa [Real.volume_Ioc] using hM
  have h2 : ∫ t in Set.Ioi (1 : ℝ), (rw1D t 0) ^ 2 * rw1D t 0 ≤ 1 / 4 := by
    have hDom : IntegrableOn (fun t : ℝ => (1 / 8 : ℝ) * t ^ (-(3 / 2 : ℝ))) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul (1 / 8)
    have hM := setIntegral_mono_on (hInt.mono_set (by rw [hSplit]; exact Set.subset_union_right))
      hDom measurableSet_Ioi fun t ht => by
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        have h0 := rw1D_zero_le_inv_two_sqrt ht0; have hnn := rw1D_nonneg ht0.le 0
        calc (rw1D t 0) ^ 2 * rw1D t 0
            ≤ (1 / (2 * Real.sqrt t)) ^ 2 * (1 / (2 * Real.sqrt t)) :=
              mul_le_mul (pow_le_pow_left₀ hnn h0 2) h0 hnn (by positivity)
          _ = (1 / 8 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by
              have : (Real.sqrt t) ^ 3 = t ^ (3 / 2 : ℝ) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
              rw [Real.rpow_neg ht0.le, ← this]; ring
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one] at hM
    norm_num at hM; linarith
  linarith

private lemma integral_Ico_eq_rw1D {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    ∫ θ in Set.Ico (-Real.pi) Real.pi,
      Real.cos ((n : ℝ) * θ) * Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) =
      2 * Real.pi * rw1D t n := by
  rw [rw1D_eq_integral ht n, integral_Ico_eq_integral_Ioo]
  have hComm : (fun θ : ℝ => Real.cos ((n : ℝ) * θ) * Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2)) =
      fun θ => Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) * Real.cos ((n : ℝ) * θ) :=
    funext fun _ => mul_comm _ _
  rw [hComm, ← mul_assoc, mul_one_div_cancel (by positivity : 2 * Real.pi ≠ 0), one_mul]

lemma integral_brillouin3D_exp_lap {t : ℝ} (ht : 0 ≤ t) (R : ℕ) :
    ∫ q in brillouin3D, Real.cos ((R : ℝ) * q 2) * Real.exp (-t * lapSymbol3D q) =
      (2 * Real.pi) ^ 3 * ((rw1D t 0) ^ 2 * rw1D t (R : ℤ)) := by
  have hMeas : MeasurableSet brillouin3D := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [← integral_indicator hMeas]
  let f : Fin 3 → ℝ → ℝ := fun ν θ =>
    (Set.Ico (-Real.pi) Real.pi).indicator
      (fun θ => (if ν = 2 then Real.cos ((R : ℝ) * θ) else 1) *
        Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2)) θ
  have hEq : Set.indicator brillouin3D
      (fun q : Fin 3 → ℝ => Real.cos ((R : ℝ) * q 2) * Real.exp (-t * lapSymbol3D q)) =
      fun q => ∏ ν : Fin 3, f ν (q ν) := by
    ext q; unfold brillouin3D f
    by_cases hq : q ∈ Set.univ.pi fun _ : Fin 3 => Set.Ico (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem hq]
      have hEach : ∀ ν : Fin 3, q ν ∈ Set.Ico (-Real.pi) Real.pi := fun ν => hq ν (Set.mem_univ ν)
      simp_rw [Set.indicator_of_mem (hEach _)]
      rw [Fin.prod_univ_three]
      simp only [Fin.reduceEq, ↓reduceIte, one_mul, lapSymbol3D, Fin.sum_univ_three]
      rw [show -t * (4 * Real.sin (q 0 / 2) ^ 2 + 4 * Real.sin (q 1 / 2) ^ 2 + 4 * Real.sin (q 2 / 2) ^ 2) =
        (-4 * t * Real.sin (q 0 / 2) ^ 2) + (-4 * t * Real.sin (q 1 / 2) ^ 2) + (-4 * t * Real.sin (q 2 / 2) ^ 2) by ring,
        Real.exp_add, Real.exp_add]; ring
    · rw [Set.indicator_of_notMem hq]
      have hNot : ∃ ν : Fin 3, q ν ∉ Set.Ico (-Real.pi) Real.pi := by
        by_contra hAll; push Not at hAll; exact hq fun ν _ => hAll ν
      obtain ⟨ν, hν⟩ := hNot
      symm; refine Finset.prod_eq_zero (Finset.mem_univ ν) ?_
      exact Set.indicator_of_notMem hν _
  rw [hEq, integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 3 => ℝ) f, Fin.prod_univ_three]
  simp only [f, integral_indicator measurableSet_Ico, Fin.reduceEq, ↓reduceIte, one_mul]
  have h0 : ∫ θ in Set.Ico (-Real.pi) Real.pi, Real.exp (-4 * t * Real.sin (θ / 2) ^ 2) =
      2 * Real.pi * rw1D t 0 := by simpa using integral_Ico_eq_rw1D ht 0
  have h2 := integral_Ico_eq_rw1D ht (R : ℤ)
  rw [h0, show (∫ θ in Set.Ico (-Real.pi) Real.pi, Real.cos ((R : ℝ) * θ) * Real.exp (-4 * t * Real.sin (θ / 2) ^ 2)) =
    2 * Real.pi * rw1D t (R : ℤ) by simpa using h2]; ring

lemma ae_lapSymbol3D_pos_brillouin3D :
    ∀ᵐ q ∂(volume.restrict brillouin3D), 0 < lapSymbol3D q := by
  have hNull : volume ({(0 : Fin 3 → ℝ)} : Set (Fin 3 → ℝ)) = 0 := measure_singleton 0
  have hRestr : (volume.restrict brillouin3D) ({(0 : Fin 3 → ℝ)} : Set (Fin 3 → ℝ)) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hNull.le)
  have hNe0 : ∀ᵐ q ∂(volume.restrict brillouin3D), q ≠ 0 := by rw [ae_iff]; simp [hRestr]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico), hNe0] with q hq hne
  exact lapSymbol3D_pos_of_mem_brillouin3D hq hne

lemma integrableOn_prod_exp_lap :
    Integrable (fun p : ℝ × (Fin 3 → ℝ) => Real.exp (-p.1 * lapSymbol3D p.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict brillouin3D)) := by
  have hMeas : AEStronglyMeasurable (fun p : ℝ × (Fin 3 → ℝ) => Real.exp (-p.1 * lapSymbol3D p.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict brillouin3D)) :=
    Continuous.aestronglyMeasurable (by unfold lapSymbol3D; fun_prop)
  refine ⟨hMeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le),
    lintegral_prod _ hMeas.aemeasurable.ennreal_ofReal]
  have hInner : ∀ t : ℝ, 0 < t →
      ∫⁻ q in brillouin3D, ENNReal.ofReal (Real.exp (-t * lapSymbol3D q)) =
        ENNReal.ofReal ((2 * Real.pi) ^ 3 * ((rw1D t 0) ^ 2 * rw1D t 0)) := fun t ht => by
    have hIntQ : IntegrableOn (fun q : Fin 3 → ℝ => Real.exp (-t * lapSymbol3D q)) brillouin3D := by
      have hFin : volume brillouin3D < ⊤ := by
        unfold brillouin3D; rw [MeasureTheory.volume_pi_pi]
        exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Ico]
      refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := hFin.ne))
        (Continuous.aestronglyMeasurable (by unfold lapSymbol3D; fun_prop)) ?_
      filter_upwards with q
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [lapSymbol3D_nonneg q])
    rw [← ofReal_integral_eq_lintegral_ofReal hIntQ (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    congr 1; simpa using integral_brillouin3D_exp_lap ht.le 0
  have hEqAE : (fun t : ℝ => ∫⁻ q in brillouin3D, ENNReal.ofReal (Real.exp (-t * lapSymbol3D q)))
      =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ => ENNReal.ofReal ((2 * Real.pi) ^ 3 * ((rw1D t 0) ^ 2 * rw1D t 0)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hInner t ht
  rw [lintegral_congr_ae hEqAE]
  have hIntT : IntegrableOn (fun t : ℝ => (2 * Real.pi) ^ 3 * ((rw1D t 0) ^ 2 * rw1D t 0)) (Set.Ioi 0) :=
    (integrableOn_rw1D_cube 0).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hIntT
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (rw1D_nonneg (le_of_lt ht) 0)))]
  exact ENNReal.ofReal_lt_top

lemma integrableOn_inv_lapSymbol3D :
    IntegrableOn (fun q : Fin 3 → ℝ => 1 / lapSymbol3D q) brillouin3D := by
  have hIntQ := integrableOn_prod_exp_lap.swap.integral_prod_left
  refine hIntQ.congr ?_
  filter_upwards [ae_lapSymbol3D_pos_brillouin3D] with q hq
  dsimp only [Function.comp_apply, Prod.swap_prod_mk]
  have hEq : (fun t : ℝ => Real.exp (-t * lapSymbol3D q)) = fun t => Real.exp (-lapSymbol3D q * t) :=
    funext fun t => by ring_nf
  rw [hEq, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero, neg_div, one_div]; rw [inv_neg, neg_neg]

/-- **Exact 3D Momentum-Space Representation of `green3D R`:**
`green3D R = (1 / (2π)³) ∫_{q ∈ [-π, π)³} cos(R q₂) / lapSymbol3D(q) dq`. -/
theorem green3D_eq_fourier (R : ℕ) :
    green3D R = (1 / (2 * Real.pi) ^ 3) *
      ∫ q in brillouin3D, Real.cos ((R : ℝ) * q 2) / lapSymbol3D q := by
  have hProd : Integrable (Function.uncurry fun (t : ℝ) (q : Fin 3 → ℝ) =>
      Real.cos ((R : ℝ) * q 2) * Real.exp (-t * lapSymbol3D q))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict brillouin3D)) := by
    refine integrableOn_prod_exp_lap.mono'
      (Continuous.aestronglyMeasurable (by unfold Function.uncurry lapSymbol3D; fun_prop)) ?_
    filter_upwards with ⟨t, q⟩
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |Real.cos ((R : ℝ) * q 2)| * Real.exp (-t * lapSymbol3D q)
        ≤ 1 * Real.exp (-t * lapSymbol3D q) :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ = Real.exp (-t * lapSymbol3D q) := one_mul _
  have hSwap := integral_integral_swap hProd
  have hLHS : (∫ t in Set.Ioi (0 : ℝ), ∫ q in brillouin3D,
      Real.cos ((R : ℝ) * q 2) * Real.exp (-t * lapSymbol3D q)) =
      (2 * Real.pi) ^ 3 * green3D R := by
    unfold green3D; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => integral_brillouin3D_exp_lap (le_of_lt ht) R
  have hRHS : (∫ q in brillouin3D, ∫ t in Set.Ioi (0 : ℝ),
      Real.cos ((R : ℝ) * q 2) * Real.exp (-t * lapSymbol3D q)) =
      ∫ q in brillouin3D, Real.cos ((R : ℝ) * q 2) / lapSymbol3D q := by
    refine integral_congr_ae ?_
    filter_upwards [ae_lapSymbol3D_pos_brillouin3D] with q hq
    rw [integral_const_mul,
      show (fun t : ℝ => Real.exp (-t * lapSymbol3D q)) = fun t => Real.exp (-lapSymbol3D q * t) by
        ext t; ring_nf,
      integral_exp_mul_Ioi (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]; field_simp [hq.ne']
  rw [hLHS, hRHS] at hSwap
  have hPi : (2 * Real.pi) ^ 3 ≠ 0 := by positivity
  rw [← hSwap]; field_simp [hPi]

/-- **Exact 3D Momentum-Space Representation of `staticPotential3D R`:**
`staticPotential3D R = (1 / (2π)³) ∫_{q ∈ [-π, π)³} (4 sin²(R q₂ / 2)) / lapSymbol3D(q) dq`. -/
theorem staticPotential3D_eq_fourier (R : ℕ) :
    staticPotential3D R = (1 / (2 * Real.pi) ^ 3) *
      ∫ q in brillouin3D, (4 * (Real.sin ((R : ℝ) * q 2 / 2)) ^ 2) / lapSymbol3D q := by
  have hIntR : IntegrableOn (fun q : Fin 3 → ℝ => Real.cos ((R : ℝ) * q 2) / lapSymbol3D q) brillouin3D := by
    have hC1 : Continuous (fun q : Fin 3 → ℝ => Real.cos ((R : ℝ) * q 2)) := by fun_prop
    have hC2 : Continuous lapSymbol3D := by unfold lapSymbol3D; fun_prop
    refine integrableOn_inv_lapSymbol3D.mono' (hC1.measurable.div hC2.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_lapSymbol3D_pos_brillouin3D] with q hq
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hq]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hq.le
  unfold staticPotential3D
  rw [green3D_eq_fourier 0, green3D_eq_fourier R]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
  rw [← mul_sub, ← integral_sub integrableOn_inv_lapSymbol3D hIntR, ← mul_assoc,
    show 2 * (1 / (2 * Real.pi) ^ 3) = (1 / (2 * Real.pi) ^ 3) * 2 by ring, mul_assoc, ← integral_const_mul]
  congr 1; refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ico) fun q _ => ?_
  have hTrig : 2 * (1 - Real.cos ((R : ℝ) * q 2)) = 4 * (Real.sin ((R : ℝ) * q 2 / 2)) ^ 2 := by
    have hCos := Real.cos_two_mul ((R : ℝ) * q 2 / 2)
    have hSq := Real.sin_sq_add_cos_sq ((R : ℝ) * q 2 / 2)
    rw [show 2 * ((R : ℝ) * q 2 / 2) = (R : ℝ) * q 2 by ring] at hCos; linarith
  rw [← sub_div, ← mul_div_assoc, hTrig]

lemma staticPotential3D_pos {R : ℕ} (hR : 1 ≤ R) : 0 < staticPotential3D R := by
  rw [staticPotential3D_eq_fourier R]
  refine mul_pos (by positivity) ?_
  have hRPos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  let box : Set (Fin 3 → ℝ) := Set.univ.pi fun ν : Fin 3 =>
    if ν = 2 then Set.Ioo (Real.pi / (2 * (R : ℝ))) (Real.pi / (R : ℝ)) else Set.Ioo (0 : ℝ) (1 : ℝ)
  have hSub : box ⊆ brillouin3D := fun q hq ν _ => by
    have hν := hq ν (Set.mem_univ ν); dsimp only [box] at hν
    by_cases h2 : ν = 2
    · rw [if_pos h2] at hν
      have h1 : Real.pi / (R : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast hR)
      exact ⟨by linarith [hν.1, Real.pi_pos, show 0 < Real.pi / (2 * (R : ℝ)) by positivity], lt_of_lt_of_le hν.2 h1⟩
    · rw [if_neg h2] at hν
      exact ⟨by linarith [hν.1, Real.pi_pos], by linarith [hν.2, Real.pi_gt_three]⟩
  have hVolPos : 0 < volume box := by
    dsimp only [box]; rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_three]
    simp only [Fin.reduceEq, ↓reduceIte, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
    have hLen : 0 < Real.pi / (R : ℝ) - Real.pi / (2 * (R : ℝ)) := by
      rw [show Real.pi / (R : ℝ) - Real.pi / (2 * (R : ℝ)) = Real.pi / (2 * (R : ℝ)) by ring]; positivity
    exact ENNReal.mul_pos (ENNReal.mul_pos one_ne_zero one_ne_zero).ne' (ENNReal.ofReal_pos.mpr hLen).ne'
  have hVolLt : volume box < ⊤ := by
    dsimp only [box]; rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_three]
    simp only [Fin.reduceEq, ↓reduceIte, Real.volume_Ioo]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hIntAll : IntegrableOn (fun q : Fin 3 → ℝ => (4 * (Real.sin ((R : ℝ) * q 2 / 2)) ^ 2) / lapSymbol3D q) brillouin3D := by
    have hC1 : Continuous (fun q : Fin 3 → ℝ => 4 * (Real.sin ((R : ℝ) * q 2 / 2)) ^ 2) := by fun_prop
    have hC2 : Continuous lapSymbol3D := by unfold lapSymbol3D; fun_prop
    refine (integrableOn_inv_lapSymbol3D.const_mul 4).mono' (hC1.measurable.div hC2.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_lapSymbol3D_pos_brillouin3D] with q hq
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hq, abs_of_nonneg (by positivity), mul_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.sin_sq_le_one ((R : ℝ) * q 2 / 2)]) hq.le
  have hMono1 : ∫ q in box, (4 * (Real.sin ((R : ℝ) * q 2 / 2)) ^ 2) / lapSymbol3D q ≤
      ∫ q in brillouin3D, (4 * (Real.sin ((R : ℝ) * q 2 / 2)) ^ 2) / lapSymbol3D q :=
    setIntegral_mono_set hIntAll
      (ae_of_all _ fun q => div_nonneg (by positivity) (lapSymbol3D_nonneg q)) hSub.eventuallyLE
  have hLb : ∀ q ∈ box, (1 / 12 : ℝ) ≤ (4 * (Real.sin ((R : ℝ) * q 2 / 2)) ^ 2) / lapSymbol3D q := fun q hq => by
    have hq2 := hq 2 (Set.mem_univ 2); dsimp only [box] at hq2; simp only [↓reduceIte] at hq2
    have hLapLe : lapSymbol3D q ≤ 12 := by
      unfold lapSymbol3D; rw [Fin.sum_univ_three]
      nlinarith [Real.sin_sq_le_one (q 0 / 2), Real.sin_sq_le_one (q 1 / 2), Real.sin_sq_le_one (q 2 / 2)]
    have hLapPos : 0 < lapSymbol3D q := by
      have h0 := hq 0 (Set.mem_univ 0); dsimp only [box] at h0; simp only [Fin.reduceEq, ↓reduceIte] at h0
      exact lapSymbol3D_pos_of_mem_brillouin3D (hSub hq) (fun hEq => by have := congrFun hEq 0; simp at this; linarith [h0.1])
    have hArg1 : Real.pi / 4 ≤ (R : ℝ) * q 2 / 2 := by
      have := mul_le_mul_of_nonneg_left hq2.1.le hRPos.le
      rw [show (R : ℝ) * (Real.pi / (2 * (R : ℝ))) = Real.pi / 2 by field_simp [hRPos.ne']] at this; linarith
    have hArg2 : (R : ℝ) * q 2 / 2 ≤ Real.pi / 2 := by
      have := mul_le_mul_of_nonneg_left hq2.2.le hRPos.le
      rw [show (R : ℝ) * (Real.pi / (R : ℝ)) = Real.pi by field_simp [hRPos.ne']] at this; linarith
    have hSin : (1 / 2 : ℝ) ^ 2 ≤ (Real.sin ((R : ℝ) * q 2 / 2)) ^ 2 := by
      have hJ : (2 / Real.pi) * (Real.pi / 4) ≤ Real.sin ((R : ℝ) * q 2 / 2) :=
        (mul_le_mul_of_nonneg_left hArg1 (by positivity)).trans (Real.mul_le_sin (by linarith [Real.pi_pos]) hArg2)
      have hEq : (2 / Real.pi) * (Real.pi / 4) = 1 / 2 := by field_simp [Real.pi_pos.ne']; ring
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rw [le_div_iff₀ hLapPos]; nlinarith
  have hMeasBox : MeasurableSet box := MeasurableSet.univ_pi fun ν => by
    split_ifs <;> exact measurableSet_Ioo
  have hM := setIntegral_mono_on (integrableOn_const (C := (1 / 12 : ℝ)) (hs := hVolLt.ne)) (hIntAll.mono_set hSub) hMeasBox hLb
  simp only [setIntegral_const, smul_eq_mul, Measure.real] at hM
  have hPos : 0 < (volume box).toReal * (1 / 12 : ℝ) :=
    mul_pos (ENNReal.toReal_pos hVolPos.ne' hVolLt.ne) (by norm_num)
  linarith

end
end SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop
