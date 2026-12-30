/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.HodgeFluxSpace
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.JacobiThetaTorus
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerExactDetMeasureBridge

/-!
# Flat Connections (`Q = 0`), Finite-Mode Twisted Dirac Spectrum & Factorized `Q = 0` Product Measure

Studies constant flat `U(1)` connections on the unit square torus `T² = [0, 1]²` and constructs
the factorized `Q = 0` product probability measure on `T²_flat × Ω_osc`:

1. **Exact Finite-Mode Dirac Spectrum with Constant Flat Connection (`constGaugeAhat`,
   `diracModeMat_add_constGauge`, `det_diracModeMat_constGauge`):**
   Proves that adding a constant flat connection `a = (a₀, a₁)` to `diracModeMat S ν e A_osc`
   shifts the boundary twist `ν ↦ ν + e a`, yielding exact finite-mode determinant
   `∏_{k ∈ S} ((2π k₀ - ν₀ - e a₀)² + (2π k₁ - ν₁ - e a₁)²)` at `A_osc = 0`, exact vanishing
   with two explicit constant chiral zero modes at `a = 0` for periodic BCs (`ν = 0`), strict
   positivity for antiperiodic BCs (`ν = (π, 0)`), and the exact finite-mode algebraic splitting
   `det(D_S(ν, a + A_osc)) = det(D_S(ν, a)) · (det(D_S(ν + e a, A_osc)) / det(D_S(ν + e a, 0)))`.
2. **Factorized `Q = 0` Product Probability Measure (`flatHolonomyMeasure`,
   `qed2FullZeroFluxMeasure`):**
   Defines the normalized probability measure on `T²_flat × Ω_osc` as the product of the
   Jacobi-theta holonomy law `flatHolonomyMeasure` (`Z_flat⁻¹ W_flat(a) da` on `T²_flat = [0, 1]²`)
   and the antiperiodic-twist nonconstant-mode determinant-tilted Maxwell measure
   `qed2TiltedMeasure e he = schwingerGaugeMeasure e he` from `SchwingerExactDetMeasureBridge`.

**Scope & regularization note:** Both the Jacobi-theta holonomy density `flatHolonomyWeight`
(standard Ray–Singer / zeta-regularized square-torus formula) and the product factorization
`flatHolonomyMeasure.prod (qed2TiltedMeasure e he)` are explicit definitions built from the
literature formula and the antiperiodic-twist oscillating-mode measure; neither the convergence
of the finite-mode free twisted determinant ratio to `flatHolonomyWeight` nor twist-independence
of the `K → ∞` oscillating-mode determinant limit for general non-singular twists `ν + e a ∉ 2π ℤ²`
is proved here.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real ENNReal NNReal BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Exact Finite-Mode Dirac Spectrum with Constant Flat Connection -/

/-- Periodic fermion boundary twist `ν = (0, 0)` on `T²`. -/
def periodicTwist : Fin 2 → ℝ := fun _ => 0

/-- Fourier coefficients of a constant flat gauge potential `A_μ(x) = a_μ`. -/
def constGaugeAhat (a : Fin 2 → ℝ) (μ : Fin 2) (m : ℤ × ℤ) : ℂ :=
  if m = (0, 0) then (a μ : ℂ) else 0

theorem constGaugeAhat_real (a : Fin 2 → ℝ) (μ : Fin 2) (m : ℤ × ℤ) :
    conj (constGaugeAhat a μ m) = constGaugeAhat a μ (-m) := by
  unfold constGaugeAhat
  by_cases hm : m = (0, 0)
  · subst hm; simp
  · have hnm : -m ≠ (0, 0) := fun h => hm (neg_eq_zero.mp h)
    simp [hm, hnm]

/-- **Exact Flat-Connection Shift Theorem:**
adding a constant flat gauge potential `a` to any oscillating gauge potential `A_osc` shifts the
boundary twist `ν ↦ ν + e a` identically inside `diracModeMat`. -/
theorem diracModeMat_add_constGauge (S : Finset (ℤ × ℤ)) (ν : Fin 2 → ℝ) (e : ℝ)
    (a : Fin 2 → ℝ) (Aosc : Fin 2 → (ℤ × ℤ) → ℂ) :
    diracModeMat S ν e (fun μ m => constGaugeAhat a μ m + Aosc μ m) =
      diracModeMat S (fun μ => ν μ + e * a μ) e Aosc := by
  ext ⟨k, α⟩ ⟨l, β⟩
  simp only [diracModeMat, Matrix.of_apply, constGaugeAhat]
  by_cases hkl : k = l
  · subst hkl
    have hsub : k.1 - k.1 = (0, 0) := sub_self k.1
    simp only [↓reduceIte, hsub, Fin.sum_univ_two, diracMomentum, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul]
    ring
  · have hsub : k.1 - l.1 ≠ (0, 0) := sub_ne_zero.mpr fun h => hkl (Subtype.ext h)
    simp only [hkl, hsub, ↓reduceIte, zero_add]

theorem diracModeMat_constGauge (S : Finset (ℤ × ℤ)) (ν : Fin 2 → ℝ) (e : ℝ) (a : Fin 2 → ℝ) :
    diracModeMat S ν e (constGaugeAhat a) =
      diracModeMat S (fun μ => ν μ + e * a μ) e (fun _ _ => 0) := by
  simpa only [add_zero] using diracModeMat_add_constGauge S ν e a (fun _ _ => 0)

/-- **Exact Flat-Connection Finite-Mode Dirac Determinant:**
`det(D_S(ν, a)) = ∏_{k ∈ S} ((2π k₀ - ν₀ - e a₀)² + (2π k₁ - ν₁ - e a₁)²)`. -/
theorem det_diracModeMat_constGauge (S : Finset (ℤ × ℤ)) (ν : Fin 2 → ℝ) (e : ℝ) (a : Fin 2 → ℝ) :
    (diracModeMat S ν e (constGaugeAhat a)).det =
      ∏ k ∈ S, ((normSq2D (diracMomentum (fun μ => ν μ + e * a μ) k) : ℝ) : ℂ) := by
  rw [diracModeMat_constGauge, det_freeDiracModeMat]

/-- **Periodic Zero Modes & Determinant Vanishing at `a = (0, 0)`:**
for periodic boundary conditions `ν = (0, 0)` and `(0, 0) ∈ S`, both constant chiral basis spinors
`δ_{(0,0), 0}` and `δ_{(0,0), 1}` lie in `ker(D_S(0))` (index `1 - 1 = 0`) and `det(D_S(0)) = 0`. -/
theorem periodic_flat_zero_modes_and_det_zero {S : Finset (ℤ × ℤ)} (h0 : (0, 0) ∈ S) (e : ℝ) :
    (diracModeMat S periodicTwist e (constGaugeAhat (fun _ => 0))).det = 0 ∧
    (diracModeMat S periodicTwist e (constGaugeAhat (fun _ => 0))).mulVec
      (Pi.single ((⟨(0, 0), h0⟩ : S), (0 : Fin 2)) 1) = 0 ∧
    (diracModeMat S periodicTwist e (constGaugeAhat (fun _ => 0))).mulVec
      (Pi.single ((⟨(0, 0), h0⟩ : S), (1 : Fin 2)) 1) = 0 := by
  have hker : ∀ α : Fin 2,
      (diracModeMat S periodicTwist e (constGaugeAhat (fun _ => 0))).mulVec
        (Pi.single ((⟨(0, 0), h0⟩ : S), α) 1) = 0 := fun α => by
    rw [diracModeMat_constGauge]
    ext ⟨k, β⟩
    rw [Matrix.mulVec_single_one]
    change diracModeMat S (fun μ => periodicTwist μ + e * 0) e (fun _ _ => 0)
      (k, β) (⟨(0, 0), h0⟩, α) = 0
    simp only [diracModeMat, Matrix.of_apply, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero]
    split_ifs with hk
    · subst hk; simp [diracMomentum, periodicTwist, Fin.sum_univ_two]
    · rfl
  refine ⟨?_, hker 0, hker 1⟩
  rw [det_diracModeMat_constGauge]
  exact Finset.prod_eq_zero h0 (by simp [normSq2D, diracMomentum, periodicTwist])

/-- **Antiperiodic Non-Vanishing at `a = (0, 0)`:**
for antiperiodic time boundary conditions `ν = (π, 0)`, `det(D_S(ν, 0)) > 0` for every finite `S`. -/
theorem antiperiodic_flat_det_pos (S : Finset (ℤ × ℤ)) (e : ℝ) :
    0 < ((diracModeMat S antiperiodicTwist e (constGaugeAhat (fun _ => 0))).det).re := by
  rw [det_diracModeMat_constGauge, ← Complex.ofReal_prod, Complex.ofReal_re]
  refine Finset.prod_pos fun k _ => ?_
  have hfun : (fun μ => antiperiodicTwist μ + e * (fun _ : Fin 2 => (0 : ℝ)) μ) = antiperiodicTwist := by
    ext μ; simp
  rw [hfun]; exact normSq2D_antiperiodic_pos k

/-- **Exact Finite-Mode Factorization of Flat and Oscillating Determinant Ratios.** -/
theorem det_diracModeMat_flat_osc_factorization (S : Finset (ℤ × ℤ)) (h h_ref : Fin 2 → ℝ) (e : ℝ)
    (Aosc : Fin 2 → (ℤ × ℤ) → ℂ)
    (hh : ∀ k ∈ S, normSq2D (diracMomentum h k) ≠ 0) :
    (diracModeMat S h e Aosc).det / (diracModeMat S h_ref e (fun _ _ => 0)).det =
      ((diracModeMat S h e (fun _ _ => 0)).det / (diracModeMat S h_ref e (fun _ _ => 0)).det) *
      ((diracModeMat S h e Aosc).det / (diracModeMat S h e (fun _ _ => 0)).det) := by
  have hdet_ne : (diracModeMat S h e (fun _ _ => 0)).det ≠ 0 := by
    rw [det_freeDiracModeMat]
    exact Finset.prod_ne_zero_iff.mpr fun k hk => Complex.ofReal_ne_zero.mpr (hh k hk)
  field_simp [hdet_ne]

/-! ### 2. Full `Q = 0` Factorized `QED₂` Probability Measure on `T²_flat × Ω_osc` -/

/-- Normalization constant `Z_flat = ∫_{[0,1]²} W_flat(a) da > 0` for the flat-connection holonomy torus. -/
def flatHolonomyPartition : ℝ :=
  ∫ a in unitSquare, flatHolonomyWeight a

theorem integrableOn_flatHolonomyWeight : IntegrableOn flatHolonomyWeight unitSquare volume :=
  continuous_flatHolonomyWeight.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem flatHolonomyPartition_pos : 0 < flatHolonomyPartition := by
  unfold flatHolonomyPartition
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun a => flatHolonomyWeight_nonneg a) integrableOn_flatHolonomyWeight]
  have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ⊆
      Function.support flatHolonomyWeight ∩ unitSquare := by
    rintro ⟨a₁, a₂⟩ ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    refine ⟨?_, ⟨h1l.le, h1u.le⟩, ⟨h2l.le, h2u.le⟩⟩
    rw [Function.mem_support]
    intro h0
    obtain ⟨⟨n, hn⟩, _⟩ := (flatHolonomyWeight_eq_zero_iff (a₁, a₂)).mp h0
    have hlt0 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
    have hlt1 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < (1 : ℝ) by linarith)
    omega
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  simp

/-- Normalized flat-connection holonomy probability measure `Z_flat⁻¹ W_flat(a) da` on `T²_flat = [0, 1]²`. -/
def flatHolonomyMeasure : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal flatHolonomyPartition⁻¹) •
    (volume.restrict unitSquare).withDensity (fun a => ENNReal.ofReal (flatHolonomyWeight a))

instance instIsProbabilityMeasure_flatHolonomyMeasure : IsProbabilityMeasure flatHolonomyMeasure := by
  constructor
  rw [flatHolonomyMeasure, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal integrableOn_flatHolonomyWeight
      (Eventually.of_forall fun a => flatHolonomyWeight_nonneg a)]
  have hZ := flatHolonomyPartition_pos
  change ENNReal.ofReal flatHolonomyPartition⁻¹ * ENNReal.ofReal flatHolonomyPartition = 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- Factorized `Q = 0` product probability measure on `T²_flat × Ω_osc`, defined as the product of
the Jacobi-theta holonomy law `flatHolonomyMeasure` and the antiperiodic-twist oscillating-mode
measure `qed2TiltedMeasure e he`. -/
def qed2FullZeroFluxMeasure (e : ℝ) (he : e ≠ 0) : Measure ((ℝ × ℝ) × GFFSample) :=
  flatHolonomyMeasure.prod (qed2TiltedMeasure e he)

instance instIsProbabilityMeasure_qed2FullZeroFluxMeasure (e : ℝ) (he : e ≠ 0) :
    IsProbabilityMeasure (qed2FullZeroFluxMeasure e he) := by
  have : IsProbabilityMeasure (qed2TiltedMeasure e he) := (qed2TiltedMeasure_derived_physics e he).1
  unfold qed2FullZeroFluxMeasure; infer_instance

/-- Exact factorization and marginal recovery theorem for `qed2FullZeroFluxMeasure`. -/
theorem qed2FullZeroFluxMeasure_factorization (e : ℝ) (he : e ≠ 0) :
    qed2FullZeroFluxMeasure e he = flatHolonomyMeasure.prod (schwingerGaugeMeasure e he) ∧
    (qed2FullZeroFluxMeasure e he).map Prod.fst = flatHolonomyMeasure ∧
    (qed2FullZeroFluxMeasure e he).map Prod.snd = schwingerGaugeMeasure e he ∧
    (∀ (f : ℝ × ℝ → ℝ) (g : GFFSample → ℝ),
      ∫ p, f p.1 * g p.2 ∂qed2FullZeroFluxMeasure e he =
        (∫ a, f a ∂flatHolonomyMeasure) * (∫ ω, g ω ∂qed2TiltedMeasure e he)) := by
  have : IsProbabilityMeasure (qed2TiltedMeasure e he) := (qed2TiltedMeasure_derived_physics e he).1
  refine ⟨by rw [qed2FullZeroFluxMeasure, qed2TiltedMeasure_eq_schwingerGaugeMeasure e he],
    ?_, ?_, fun f g => ?_⟩
  · unfold qed2FullZeroFluxMeasure; rw [Measure.map_fst_prod, measure_univ, one_smul]
  · rw [qed2FullZeroFluxMeasure, qed2TiltedMeasure_eq_schwingerGaugeMeasure e he,
      Measure.map_snd_prod, measure_univ, one_smul]
  · unfold qed2FullZeroFluxMeasure; exact integral_prod_mul f g

/-- Concrete non-vacuity sanity check for `Q = 0` flat connections. -/
theorem flatConnectionTheta_nonvacuity_check :
    flatHolonomyWeight (0, 0) = 0 ∧
    0 < flatHolonomyWeight (1 / 2, 0) ∧
    flatHolonomyWeight (3 / 2, 1) = flatHolonomyWeight (1 / 2, 0) ∧
    0 < flatHolonomyPartition ∧
    (qed2FullZeroFluxMeasure 1 one_ne_zero).map Prod.snd = schwingerGaugeMeasure 1 one_ne_zero := by
  refine ⟨flatHolonomyWeight_periodic_zero, flatHolonomyWeight_antiperiodic_pos, ?_,
    flatHolonomyPartition_pos, (qed2FullZeroFluxMeasure_factorization 1 one_ne_zero).2.2.1⟩
  have h1 := (flatHolonomyWeight_periodic (1 / 2, 0)).1
  have h2 := (flatHolonomyWeight_periodic (1 / 2 + 1, 0)).2
  have heq : ((3 / 2 : ℝ), (1 : ℝ)) = (1 / 2 + 1, 0 + 1) := by ext <;> norm_num
  rw [heq, h2, h1]

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
