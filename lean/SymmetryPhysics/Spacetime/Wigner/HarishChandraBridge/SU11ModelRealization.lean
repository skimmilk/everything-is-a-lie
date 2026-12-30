/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SU11ModelRealizationCore
import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11PrincipalIrred
import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11Irred
import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11IrredCont

/-!
# Concrete Hilbert-Space Realization of All `SU(1, 1)` Bargmann Families

Matches every constructor `F : BargmannFamily` (`trivial`, `discretePos n` for `n ≥ 1`,
`discreteNeg n` for `n ≥ 1`, `principalEven s` for `s ≥ 0`, `principalOdd s` for `s > 0`, and
`complementary σ` for `0 < σ < 1/2`) to its concrete strongly continuous topologically irreducible
unitary Hilbert-space representation in `SymmetryPhysics`, proving surjectivity of the
Harish-Chandra classification map (`su11_bargmann_realization`).

**Discrete-series sign convention:** Under the `K`-generator convention `H = -i d/dθ |_{θ=0} U(su11Rot θ)`
used in `su11IrredToGKModule`, the holomorphic Bergman action `su11DiscretePosRep n` (with
`U(su11Rot θ) z^k = e^{-i(n+2k)θ/2} z^k`) carries negative `H`-weights `{-n, -n-2, …}` and therefore
realizes `BargmannFamily.discreteNeg n`, while `su11DiscreteNegRep n` carries positive `H`-weights
`{n, n+2, …}` and realizes `BargmannFamily.discretePos n` (and likewise for the two limits of
discrete series `su11LimitDiscretePosRep` / `su11LimitDiscreteNegRep`).

Together with `su11_unconditional_gk_classification`, `su11_global_unitary_equiv_of_same_family`, and
the proved converse `su11_unitary_equiv_iff_same_family` in `SU11ModelRealizationCore.lean`, this gives
an exact proved bijection between global unitary equivalence classes of strongly continuous irreducible
unitary Hilbert-space representations of `SU(1, 1)` and `BargmannFamily`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory Filter Topology
open scoped Matrix InnerProductSpace ENNReal Real
noncomputable section

section SU11Realization

/-! ### Section 1: Trivial & Discrete Series Realizations -/

/-- Exact realization of `BargmannFamily.trivial` by `su11TrivialRep`. -/
theorem su11TrivialRep_realizes_trivial :
    Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule su11TrivialRep su11TrivialRep_strongly_continuous su11TrivialRep_isIrreducible)
      (bargmannModel .trivial)) := by
  obtain ⟨F, ⟨e⟩, _⟩ := (su11_unconditional_gk_classification su11TrivialRep
    su11TrivialRep_strongly_continuous su11TrivialRep_isIrreducible).2
  have h1 : (1 : ℂ) ∈ su11WeightSpace su11TrivialRep 0 := fun θ => by
    change (1 : ℂ) = _; simp
  have h0 : (0 : ℤ) ∈ bargmannWeights F := (su11_mem_bargmannWeights_iff _ _ _ e 0).mpr fun hbot =>
    one_ne_zero ((Submodule.mem_bot ℂ).mp (hbot ▸ h1))
  have h2 : (2 : ℤ) ∉ bargmannWeights F := fun h => ((su11_mem_bargmannWeights_iff _ _ _ e 2).mp h) <|
    eq_bot_iff.mpr fun z hz => by
      have hpi := hz Real.pi
      change z = _ at hpi
      have hexp : Complex.exp (I * (((2 : ℤ) : ℝ) / 2 * Real.pi : ℝ)) = -1 := by
        have : I * ((((2 : ℤ) : ℝ) / 2 * Real.pi : ℝ) : ℂ) = Real.pi * I := by push_cast; ring
        rw [this, Complex.exp_pi_mul_I]
      rw [hexp, neg_one_smul] at hpi
      have h2z : (2 : ℂ) * z = 0 := by linear_combination hpi
      exact (mul_eq_zero.mp h2z).resolve_left two_ne_zero
  have hF : F = .trivial := by
    cases F with
    | trivial => rfl
    | discretePos n hn => obtain ⟨r, hr⟩ := h0; omega
    | discreteNeg n hn => obtain ⟨r, hr⟩ := h0; omega
    | principalEven _ _ => exact absurd even_two h2
    | principalOdd _ _ => exact absurd h0 (by simp [bargmannWeights])
    | complementary _ _ _ => exact absurd even_two h2
  subst hF; exact ⟨e⟩

/-- Exact realization of the limit of discrete series `.discreteNeg 1` by `su11LimitDiscretePosRep`. -/
theorem su11LimitDiscretePosRep_realizes_discreteNeg_one :
    Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule su11LimitDiscretePosRep su11LimitDiscretePosRep_strongly_continuous
        su11LimitDiscretePosRep_isIrreducible)
      (bargmannModel (.discreteNeg 1 le_rfl))) := by
  let e : ℕ → SU11HardyPos := fun r =>
    ⟨su11FourierVec (r : ℤ), Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨r, rfl⟩)⟩
  refine su11_realizes_discreteNeg_of_weights su11LimitDiscretePosRep
    su11LimitDiscretePosRep_strongly_continuous su11LimitDiscretePosRep_isIrreducible le_rfl e
    (fun r h0 => (orthonormal_fourier (T := 2 * Real.pi)).ne_zero (r : ℤ) (congr_arg Subtype.val h0))
    (span_range_topClosure_eq_top (fun r : ℕ => su11FourierVec (r : ℤ)))
    (fun r θ => Subtype.ext <| by
      change su11PrincipalRep 0 true (su11Rot θ) (su11FourierVec (r : ℤ)) = _
      rw [su11PrincipalRep_rot]; simp only [↓reduceIte]; congr 3; push_cast; ring)

/-- Exact realization of the limit of discrete series `.discretePos 1` by `su11LimitDiscreteNegRep`. -/
theorem su11LimitDiscreteNegRep_realizes_discretePos_one :
    Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule su11LimitDiscreteNegRep su11LimitDiscreteNegRep_strongly_continuous
        su11LimitDiscreteNegRep_isIrreducible)
      (bargmannModel (.discretePos 1 le_rfl))) := by
  let e : ℕ → SU11HardyNeg := fun r => ⟨su11FourierVec (-(r : ℤ) - 1), su11FourierVec_neg_mem_hardyNeg r⟩
  have he_dense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤ := by
    rw [eq_top_iff]; intro φ _
    rw [← (Submodule.span ℂ (Set.range e)).topologicalClosure.orthogonal_orthogonal]
    intro u hu
    have hu_zero : u.1 = 0 := by
      have hrepr (m : ℤ) : (fourierBasis (T := 2 * Real.pi)).repr u.1 m = 0 := by
        rw [HilbertBasis.repr_apply_apply]
        have hEq : fourierBasis (T := 2 * Real.pi) m = su11FourierVec m := by simp [su11FourierVec, fourierBasis]
        rw [hEq]
        by_cases hm : 0 ≤ m
        · lift m to ℕ using hm
          exact (Submodule.mem_orthogonal SU11HardyPos u.1).mp u.2 _ (su11FourierVec_mem_hardyPos m)
        · push Not at hm
          obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
          exact (Submodule.mem_orthogonal _ _).mp hu (e k)
            (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))
      apply (fourierBasis (T := 2 * Real.pi)).repr.injective
      ext m; rw [hrepr m, map_zero]; rfl
    rw [show u = 0 from Subtype.ext hu_zero, inner_zero_left]
  refine su11_realizes_discretePos_of_weights su11LimitDiscreteNegRep
    su11LimitDiscreteNegRep_strongly_continuous su11LimitDiscreteNegRep_isIrreducible le_rfl e
    (fun r h0 => (orthonormal_fourier (T := 2 * Real.pi)).ne_zero (-(r : ℤ) - 1) (congr_arg Subtype.val h0))
    he_dense
    (fun r θ => Subtype.ext <| by
      change su11PrincipalRep 0 true (su11Rot θ) (su11FourierVec (-(r : ℤ) - 1)) = _
      rw [su11PrincipalRep_rot]; simp only [↓reduceIte]; congr 3; push_cast; ring)

private lemma bergmanMono_ne_zero (n : ℕ) (_hn : 2 ≤ n) (r : ℕ) : bergmanMono n r ≠ 0 := fun h0 => by
  classical
  have hae : (fun z : ℂ => z ^ r) =ᵐ[bergmanMeasure n] 0 := by
    have h1 := bergmanMono_coeFn n r; rw [h0] at h1; exact h1.symm.trans (Lp.coeFn_zero ℂ 2 _)
  have hpos : 0 < bergmanMeasure n (Metric.ball (0 : ℂ) 1 \ {0}) := by
    have hball : 0 < bergmanMeasure n (Metric.ball (0 : ℂ) 1) := by
      rw [bergmanMeasure, withDensity_apply _ measurableSet_ball]
      refine (setLIntegral_pos_iff (Measurable.ite measurableSet_ball
        ((continuous_const.sub (continuous_norm.pow 2)).pow (n - 2)).measurable.ennreal_ofReal measurable_const)).mpr ?_
      have hsub : Metric.ball (0 : ℂ) (1 / 2) ⊆
          {z | (if z ∈ Metric.ball (0 : ℂ) 1 then ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (n - 2)) else 0) ≠ 0} ∩
            Metric.ball (0 : ℂ) 1 := fun z hz => by
        have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by norm_num) hz
        have hnorm : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
        refine ⟨?_, hz1⟩
        show (if z ∈ Metric.ball (0 : ℂ) 1 then ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (n - 2)) else 0) ≠ 0
        rw [if_pos hz1]
        exact (ENNReal.ofReal_pos.mpr (pow_pos (by nlinarith [norm_nonneg z]) (n - 2))).ne'
      exact (Metric.measure_ball_pos volume (0 : ℂ) (by norm_num)).trans_le (measure_mono hsub)
    have hzero : bergmanMeasure n {0} = 0 := by
      rw [bergmanMeasure, withDensity_apply _ (measurableSet_singleton 0)]
      exact setLIntegral_measure_zero _ _ (measure_singleton 0)
    rwa [measure_sdiff_null hzero]
  exact hpos.ne' (measure_mono_null (fun z hz hz0 => hz.2 (eq_zero_of_pow_eq_zero hz0)) (ae_iff.mp hae))

private lemma su11DiscretePosRep_rot_mono (n : ℕ) (hn : 2 ≤ n) (r : ℕ) (θ : ℝ) :
    su11DiscretePosRep n hn (su11Rot θ)
      ⟨bergmanMono n r, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨r, rfl⟩)⟩ =
      Complex.exp (I * ((((-(n : ℤ) - 2 * (r : ℤ) : ℤ) : ℝ) / 2 * θ : ℝ) : ℂ)) •
        ⟨bergmanMono n r, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨r, rfl⟩)⟩ := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [su11BergmanAmbientRep_coeFn n hn (su11Rot θ) (bergmanMono n r),
    (qmp_su11Act_bergman n (su11Rot θ)⁻¹).ae_eq_comp (bergmanMono_coeFn n r),
    Lp.coeFn_smul (Complex.exp (I * ((((-(n : ℤ) - 2 * (r : ℤ) : ℤ) : ℝ) / 2 * θ : ℝ) : ℂ))) (bergmanMono n r),
    bergmanMono_coeFn n r] with z hact hf hsm hm
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hf hsm
  change (su11BergmanAmbientRep n hn (su11Rot θ) (bergmanMono n r) : ℂ → ℂ) z =
    ((Complex.exp (I * ((((-(n : ℤ) - 2 * (r : ℤ) : ℤ) : ℝ) / 2 * θ : ℝ) : ℂ)) •
      bergmanMono n r : Lp ℂ 2 (bergmanMeasure n)) : ℂ → ℂ) z
  rw [hact, hf, hsm, hm, su11Denom_rot_inv, su11Act_rot_inv, mul_pow,
    _root_.zpow_neg, zpow_natCast, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul,
    ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Exact realization of `.discreteNeg n` (`n ≥ 2`) by `su11DiscretePosRep n hn`. -/
theorem su11DiscretePosRep_realizes_discreteNeg (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule (su11DiscretePosRep n hn) (su11DiscretePosRep_strongly_continuous n hn)
        (su11DiscretePosRep_isIrreducible n hn))
      (bargmannModel (.discreteNeg n (by omega)))) :=
  su11_realizes_discreteNeg_of_weights (su11DiscretePosRep n hn)
    (su11DiscretePosRep_strongly_continuous n hn) (su11DiscretePosRep_isIrreducible n hn) (by omega)
    (fun r => ⟨bergmanMono n r, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨r, rfl⟩)⟩)
    (fun r h0 => bergmanMono_ne_zero n hn r (congr_arg Subtype.val h0))
    (span_range_topClosure_eq_top (bergmanMono n))
    (fun r θ => su11DiscretePosRep_rot_mono n hn r θ)

/-- Exact realization of `.discretePos n` (`n ≥ 2`) by `su11DiscreteNegRep n hn`. -/
theorem su11DiscreteNegRep_realizes_discretePos (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule (su11DiscreteNegRep n hn) (su11DiscreteNegRep_strongly_continuous n hn)
        (su11DiscreteNegRep_isIrreducible n hn))
      (bargmannModel (.discretePos n (by omega)))) := by
  have hconj_rot (θ : ℝ) : su11Conj (su11Rot θ) = su11Rot (-θ) := su11_ext_top_row
    (by change (starRingEnd ℂ) (Complex.exp (((θ / 2 : ℝ) : ℂ) * I)) = Complex.exp ((((-θ) / 2 : ℝ) : ℂ) * I)
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 1; push_cast; ring)
    (by change (starRingEnd ℂ) (0 : ℂ) = 0; simp)
  refine su11_realizes_discretePos_of_weights (su11DiscreteNegRep n hn)
    (su11DiscreteNegRep_strongly_continuous n hn) (su11DiscreteNegRep_isIrreducible n hn) (by omega)
    (fun r => ⟨bergmanMono n r, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨r, rfl⟩)⟩)
    (fun r h0 => bergmanMono_ne_zero n hn r (congr_arg Subtype.val h0))
    (span_range_topClosure_eq_top (bergmanMono n))
    (fun r θ => by
      change su11DiscretePosRep n hn (su11Conj (su11Rot θ)) _ = _
      rw [hconj_rot θ, su11DiscretePosRep_rot_mono n hn r (-θ)]; congr 3; push_cast; ring)

/-! ### Section 2: Principal & Complementary Series Realizations -/

private lemma conj_circleToℂ_inv (x : SU11Circle) :
    (starRingEnd ℂ) ((circleToℂ x) ^ (-1 : ℤ)) = circleToℂ x := by
  have hmul : circleToℂ x * (starRingEnd ℂ) (circleToℂ x) = 1 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, circleToℂ_norm]; norm_num
  rw [_root_.zpow_neg_one, map_inv₀]
  exact inv_eq_of_mul_eq_one_left hmul

/-- Exact realization of `.principalEven s hs` (`s ≥ 0`) by `su11PrincipalRep s false`. -/
theorem su11PrincipalRep_even_realizes (s : ℝ) (hs : 0 ≤ s) :
    Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule (su11PrincipalRep s false) (su11PrincipalRep_strongly_continuous s false)
        (su11PrincipalRep_even_isIrreducible s))
      (bargmannModel (.principalEven s hs))) := by
  obtain ⟨F, ⟨e⟩, _⟩ := (su11_unconditional_gk_classification (su11PrincipalRep s false)
    (su11PrincipalRep_strongly_continuous s false) (su11PrincipalRep_even_isIrreducible s)).2
  have hwt (m : ℤ) : su11FourierVec m ∈ su11WeightSpace (su11PrincipalRep s false) (-2 * m) := fun θ => by
    rw [su11PrincipalRep_rot]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; congr 3; push_cast; ring
  have hmem (m : ℤ) : (-2 * m) ∈ bargmannWeights F :=
    (su11_mem_bargmannWeights_iff _ _ _ e (-2 * m)).mpr fun hbot =>
      (orthonormal_fourier (T := 2 * Real.pi)).ne_zero m ((Submodule.mem_bot ℂ).mp (hbot ▸ hwt m))
  have h0 := hmem 0; have h2 := hmem (-1)
  simp only [mul_zero, mul_neg, mul_one, neg_neg] at h0 h2
  have hderiv : HasDerivAt
      (fun t : ℝ => ⟪su11FourierVec (-1), su11PrincipalRep s false (su11Boost t) (su11FourierVec 0)⟫_ℂ)
      ((1 / 2 : ℂ) + I * (s : ℂ)) 0 := by
    have heq : (fun t : ℝ => ⟪su11FourierVec (-1), su11PrincipalRep s false (su11Boost t) (su11FourierVec 0)⟫_ℂ) =
        fun t : ℝ => ∫ x : SU11Circle,
          circleToℂ x *
            Complex.exp ((-(1 / 2 : ℂ) - I * (s : ℂ)) *
              ((Real.log (Real.cosh t ^ 2 - 2 * Real.cosh t * Real.sinh t * (circleToℂ x).re + Real.sinh t ^ 2) : ℝ) : ℂ)) *
            (if false then star ((Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x) else 1)
          ∂AddCircle.haarAddCircle := funext fun t => by
      rw [L2.inner_def (𝕜 := ℂ)]; refine integral_congr_ae ?_
      filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := -1),
        su11PrincipalRep_coeFn s false (su11Boost t) (su11FourierVec 0),
        (qmp_su11CircleMap (su11Boost t)⁻¹).ae_eq_comp (coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := 0))] with x h1 h2 h3
      simp only [Function.comp_apply] at h3
      rw [h1, h2, h3, fourier_eq_circleToℂ_zpow, fourier_eq_circleToℂ_zpow, zpow_zero, mul_one,
        RCLike.inner_apply, conj_circleToℂ_inv]
      have hden : su11Denom (su11Boost t)⁻¹ (circleToℂ x) = (Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x := by
        rw [su11Boost_inv]; simp [su11Denom, mobiusDenom, su11Boost]; ring
      have hne : (Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x ≠ 0 := by
        rw [← hden]; exact su11Denom_ne_zero _ (circleToℂ_norm x).le
      have hpos : 0 < ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ := norm_pos_iff.mpr hne
      rw [hden, su11PSChar, if_neg hne, ← su11_boost_denom_norm_sq t (circleToℂ_norm x),
        Real.log_pow, Nat.cast_ofNat]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      have hpow : (((‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖⁻¹ : ℝ) : ℂ)) *
          Complex.exp (I * ((-2 * s * Real.log ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ : ℝ) : ℂ)) =
          Complex.exp ((-(1 / 2 : ℂ) - I * (s : ℂ)) * ((2 * Real.log ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ : ℝ) : ℂ)) := by
        rw [show ((-(1 / 2 : ℂ) - I * (s : ℂ)) * ((2 * Real.log ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ : ℝ) : ℂ)) =
          ((-Real.log ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ : ℝ) : ℂ) +
            I * ((-2 * s * Real.log ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hpos]
      rw [hpow]; ring
    rw [heq]
    exact (hasDerivAt_su11_circle_kernel (-(1 / 2 : ℂ) - I * (s : ℂ)) false).congr_deriv (by simp; ring)
  have hcas := su11_casimir_eq_of_boost_deriv (su11PrincipalRep s false)
    (su11PrincipalRep_strongly_continuous s false) (su11PrincipalRep_even_isIrreducible s) e
    (k := 0) (by simpa using hwt 0) (by simpa using hwt (-1))
    ((orthonormal_fourier (T := 2 * Real.pi)).1 0) ((orthonormal_fourier (T := 2 * Real.pi)).1 (-1)) hderiv
  have hnorm_sq : ‖(1 / 2 : ℂ) + I * (s : ℂ)‖ ^ 2 = 1 / 4 + s ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [hnorm_sq] at hcas
  have hq : bargmannCasimir F = -(1 / 4) - s ^ 2 := by linarith
  have hF : F = .principalEven s hs := by
    cases F with
    | trivial => simp [bargmannWeights] at h2
    | discretePos n hn => obtain ⟨r, hr⟩ := h0; omega
    | discreteNeg n hn => obtain ⟨r, hr⟩ := h0; omega
    | principalEven s' hs' =>
      simp only [bargmannCasimir] at hq
      have hss : s' = s := by nlinarith
      subst hss; rfl
    | principalOdd _ _ => exact absurd h0 (by simp [bargmannWeights])
    | complementary σ hσ0 hσ1 =>
      simp only [bargmannCasimir] at hq; nlinarith [sq_nonneg s, sq_pos_of_pos hσ0]
  subst hF; exact ⟨e⟩

/-- Exact realization of `.principalOdd s hs` (`s > 0`) by `su11PrincipalRep s true`. -/
theorem su11PrincipalRep_odd_realizes (s : ℝ) (hs : 0 < s) :
    Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule (su11PrincipalRep s true) (su11PrincipalRep_strongly_continuous s true)
        (su11PrincipalRep_odd_isIrreducible hs.ne'))
      (bargmannModel (.principalOdd s hs))) := by
  obtain ⟨F, ⟨e⟩, _⟩ := (su11_unconditional_gk_classification (su11PrincipalRep s true)
    (su11PrincipalRep_strongly_continuous s true) (su11PrincipalRep_odd_isIrreducible hs.ne')).2
  have hwt (m : ℤ) : su11FourierVec m ∈ su11WeightSpace (su11PrincipalRep s true) (-2 * m - 1) := fun θ => by
    rw [su11PrincipalRep_rot]; simp only [↓reduceIte]; congr 3; push_cast; ring
  have hm1 : (-1 : ℤ) ∈ bargmannWeights F :=
    (su11_mem_bargmannWeights_iff _ _ _ e (-1)).mpr fun hbot =>
      (orthonormal_fourier (T := 2 * Real.pi)).ne_zero 0 ((Submodule.mem_bot ℂ).mp (hbot ▸ (by simpa using hwt 0)))
  have hp1 : (1 : ℤ) ∈ bargmannWeights F :=
    (su11_mem_bargmannWeights_iff _ _ _ e 1).mpr fun hbot =>
      (orthonormal_fourier (T := 2 * Real.pi)).ne_zero (-1) ((Submodule.mem_bot ℂ).mp (hbot ▸ (by simpa using hwt (-1))))
  have hderiv : HasDerivAt
      (fun t : ℝ => ⟪su11FourierVec (-1), su11PrincipalRep s true (su11Boost t) (su11FourierVec 0)⟫_ℂ)
      (I * (s : ℂ)) 0 := by
    have heq : (fun t : ℝ => ⟪su11FourierVec (-1), su11PrincipalRep s true (su11Boost t) (su11FourierVec 0)⟫_ℂ) =
        fun t : ℝ => ∫ x : SU11Circle,
          circleToℂ x *
            Complex.exp ((-1 - I * (s : ℂ)) *
              ((Real.log (Real.cosh t ^ 2 - 2 * Real.cosh t * Real.sinh t * (circleToℂ x).re + Real.sinh t ^ 2) : ℝ) : ℂ)) *
            (if true then star ((Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x) else 1)
          ∂AddCircle.haarAddCircle := funext fun t => by
      rw [L2.inner_def (𝕜 := ℂ)]; refine integral_congr_ae ?_
      filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := -1),
        su11PrincipalRep_coeFn s true (su11Boost t) (su11FourierVec 0),
        (qmp_su11CircleMap (su11Boost t)⁻¹).ae_eq_comp (coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := 0))] with x h1 h2 h3
      simp only [Function.comp_apply] at h3
      rw [h1, h2, h3, fourier_eq_circleToℂ_zpow, fourier_eq_circleToℂ_zpow, zpow_zero, mul_one,
        RCLike.inner_apply, conj_circleToℂ_inv]
      have hden : su11Denom (su11Boost t)⁻¹ (circleToℂ x) = (Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x := by
        rw [su11Boost_inv]; simp [su11Denom, mobiusDenom, su11Boost]; ring
      have hne : (Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x ≠ 0 := by
        rw [← hden]; exact su11Denom_ne_zero _ (circleToℂ_norm x).le
      have hpos : 0 < ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ := norm_pos_iff.mpr hne
      rw [hden, su11PSChar, if_neg hne, ← su11_boost_denom_norm_sq t (circleToℂ_norm x),
        Real.log_pow, Nat.cast_ofNat]
      simp only [↓reduceIte]
      have hpow : (((‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖⁻¹ : ℝ) : ℂ)) *
          Complex.exp (I * ((-2 * s * Real.log ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ : ℝ) : ℂ)) *
          (star ((Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x) /
            ((‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ : ℝ) : ℂ)) =
          Complex.exp ((-1 - I * (s : ℂ)) * ((2 * Real.log ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ : ℝ) : ℂ)) *
            star ((Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x) := by
        rw [show ((-1 - I * (s : ℂ)) * ((2 * Real.log ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ : ℝ) : ℂ)) =
          ((-2 * Real.log ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ : ℝ) : ℂ) +
            I * ((-2 * s * Real.log ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, ← Complex.ofReal_exp, show -2 * Real.log ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ =
            -(Real.log ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ + Real.log ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖) by ring,
          Real.exp_neg, Real.exp_add, Real.exp_log hpos, mul_inv, Complex.ofReal_mul,
          Complex.ofReal_inv, div_eq_mul_inv]
        push_cast; ring
      rw [hpow]; ring
    rw [heq]
    exact (hasDerivAt_su11_circle_kernel (-1 - I * (s : ℂ)) true).congr_deriv (by simp)
  have hcas := su11_casimir_eq_of_boost_deriv (su11PrincipalRep s true)
    (su11PrincipalRep_strongly_continuous s true) (su11PrincipalRep_odd_isIrreducible hs.ne') e
    (k := -1) (by simpa using hwt 0) (by simpa using hwt (-1))
    ((orthonormal_fourier (T := 2 * Real.pi)).1 0) ((orthonormal_fourier (T := 2 * Real.pi)).1 (-1)) hderiv
  have hnorm_sq : ‖I * (s : ℂ)‖ ^ 2 = s ^ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq] at hcas
  have hq : bargmannCasimir F = -(1 / 4) - s ^ 2 := by linarith
  have hF : F = .principalOdd s hs := by
    cases F with
    | trivial => simp [bargmannWeights] at hp1
    | discretePos n hn => obtain ⟨r, hr⟩ := hm1; omega
    | discreteNeg n hn => obtain ⟨r, hr⟩ := hp1; omega
    | principalEven _ _ => exact absurd hp1 (by simp [bargmannWeights])
    | principalOdd s' hs' =>
      simp only [bargmannCasimir] at hq
      have hss : s' = s := by nlinarith
      subst hss; rfl
    | complementary _ _ _ => exact absurd hp1 (by simp [bargmannWeights])
  subst hF; exact ⟨e⟩

/-- Exact realization of `.complementary σ hσ0 hσ1` (`0 < σ < 1/2`) by `su11ComplementaryRep σ hσ0 hσ1`. -/
theorem su11ComplementaryRep_realizes {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    Nonempty (SU11GKUnitaryEquiv
      (su11IrredToGKModule (su11ComplementaryRep σ hσ0 hσ1)
        (su11ComplementaryRep_strongly_continuous σ hσ0 hσ1)
        (su11ComplementaryRep_isIrreducible hσ0 hσ1))
      (bargmannModel (.complementary σ hσ0 hσ1))) := by
  obtain ⟨F, ⟨e⟩, _⟩ := (su11_unconditional_gk_classification (su11ComplementaryRep σ hσ0 hσ1)
    (su11ComplementaryRep_strongly_continuous σ hσ0 hσ1) (su11ComplementaryRep_isIrreducible hσ0 hσ1)).2
  have hto (m : ℤ) : su11CompContEmb σ hσ0 hσ1 (fourier (T := 2 * Real.pi) m) =
      ((Real.sqrt (su11CompWeight σ m) : ℝ) : ℂ) • su11CompBasis m := by
    have h1 : su11ContToL2 (fourier (T := 2 * Real.pi) m) = su11FourierVec m := Lp.ext <| by
      filter_upwards [su11ContToL2_coeFn (fourier (T := 2 * Real.pi) m),
        coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := m)] with x h1 h2; rw [h1, h2]
    change su11CompEmbed σ hσ0 hσ1 (su11ContToL2 (fourier m)) = _
    rw [h1, su11CompEmbed_fourier]
  have hwt (m : ℤ) : su11CompBasis m ∈ su11WeightSpace (su11ComplementaryRep σ hσ0 hσ1) (-2 * m) := fun θ => by
    have hw_pos : 0 < Real.sqrt (su11CompWeight σ m) := Real.sqrt_pos.mpr (su11CompWeight_pos_and_le hσ0 hσ1 m).1
    have hw_ne : ((Real.sqrt (su11CompWeight σ m) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
    have hact : su11CompActC σ (su11Rot θ) (fourier (T := 2 * Real.pi) m) =
        Complex.exp (I * ((((-2 * m : ℤ) : ℝ) / 2 * θ : ℝ) : ℂ)) • fourier (T := 2 * Real.pi) m := by
      ext x
      rw [su11CompActC_apply, ContinuousMap.smul_apply, smul_eq_mul, su11Denom_rot_inv,
        Complex.norm_exp_ofReal_mul_I, Real.one_rpow, Complex.ofReal_one, one_mul,
        fourier_eq_circleToℂ_zpow, fourier_eq_circleToℂ_zpow, circleToℂ_su11CircleMap,
        su11Act_rot_inv, mul_zpow, ← Complex.exp_int_mul]
      congr 2; push_cast; ring
    apply smul_right_injective SU11ComplementaryHilb hw_ne
    dsimp only
    rw [← map_smul, ← hto m, su11ComplementaryRep_apply_cont, hact, map_smul, hto m, smul_comm]
  have hb_norm (m : ℤ) : ‖su11CompBasis m‖ = 1 := by simp [su11CompBasis, lp.norm_single]
  have hmem (m : ℤ) : (-2 * m) ∈ bargmannWeights F :=
    (su11_mem_bargmannWeights_iff _ _ _ e (-2 * m)).mpr fun hbot => by
      have h0 : su11CompBasis m = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hwt m)
      have := hb_norm m; rw [h0, norm_zero] at this; exact zero_ne_one this
  have h0 := hmem 0; have h2 := hmem (-1)
  simp only [mul_zero, mul_neg, mul_one, neg_neg] at h0 h2
  let w0 := su11CompWeight σ 0; let w1 := su11CompWeight σ (-1)
  have hw0_pos : 0 < w0 := (su11CompWeight_pos_and_le hσ0 hσ1 0).1
  have hw1_pos : 0 < w1 := (su11CompWeight_pos_and_le hσ0 hσ1 (-1)).1
  have hratio : w1 / w0 = (1 / 2 - σ) / (1 / 2 + σ) := by
    have hrec := su11CompWeight_succ hσ0 hσ1 0
    simp only [Int.cast_zero, zero_add] at hrec
    have hneg : w1 = su11CompWeight σ 1 := su11CompWeight_neg σ 1
    rw [hneg]; dsimp only [w0]
    rw [div_eq_div_iff hw0_pos.ne' (by linarith : (1 / 2 + σ : ℝ) ≠ 0)]; linarith
  let scale : ℝ := Real.sqrt (w1 / w0)
  have hderiv : HasDerivAt
      (fun t : ℝ => ⟪su11CompBasis (-1), su11ComplementaryRep σ hσ0 hσ1 (su11Boost t) (su11CompBasis 0)⟫_ℂ)
      ((scale : ℂ) * (((1 / 2 + σ : ℝ) : ℂ))) 0 := by
    have heq : (fun t : ℝ => ⟪su11CompBasis (-1), su11ComplementaryRep σ hσ0 hσ1 (su11Boost t) (su11CompBasis 0)⟫_ℂ) =
        fun t : ℝ => (scale : ℂ) * ∫ x : SU11Circle,
          circleToℂ x *
            Complex.exp ((-(((1 / 2 + σ : ℝ) : ℂ))) *
              ((Real.log (Real.cosh t ^ 2 - 2 * Real.cosh t * Real.sinh t * (circleToℂ x).re + Real.sinh t ^ 2) : ℝ) : ℂ)) *
            (if false then star ((Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x) else 1)
          ∂AddCircle.haarAddCircle := funext fun t => by
      have hw0_ne : ((Real.sqrt w0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw0_pos).ne'
      have hb0 : su11CompBasis 0 = ((Real.sqrt w0 : ℝ) : ℂ)⁻¹ • su11CompContEmb σ hσ0 hσ1 (fourier (T := 2 * Real.pi) 0) := by
        rw [hto 0, smul_smul, inv_mul_cancel₀ hw0_ne, one_smul]
      rw [hb0, map_smul, su11ComplementaryRep_apply_cont, inner_smul_right]
      change ((Real.sqrt w0 : ℝ) : ℂ)⁻¹ * ⟪su11CompBasis (-1), su11CompEmbed σ hσ0 hσ1 (su11ContToL2 (su11CompActC σ (su11Boost t) (fourier 0)))⟫_ℂ = _
      have hcoord : ⟪su11CompBasis (-1), su11CompEmbed σ hσ0 hσ1 (su11ContToL2 (su11CompActC σ (su11Boost t) (fourier 0)))⟫_ℂ =
          ((Real.sqrt w1 : ℝ) : ℂ) * ⟪su11FourierVec (-1), su11ContToL2 (su11CompActC σ (su11Boost t) (fourier 0))⟫_ℂ := by
        simp only [su11CompBasis, lp.inner_single_left, su11CompEmbed_apply, w1]
        rw [RCLike.inner_apply, map_one, mul_one]; congr 1
        rw [HilbertBasis.repr_apply_apply]; simp [su11FourierVec, fourierBasis]
      rw [hcoord, ← mul_assoc, show ((Real.sqrt w0 : ℝ) : ℂ)⁻¹ * ((Real.sqrt w1 : ℝ) : ℂ) = (scale : ℂ) by
        dsimp only [scale]; rw [Real.sqrt_div hw1_pos.le, Complex.ofReal_div]; ring]
      congr 1; rw [L2.inner_def (𝕜 := ℂ)]; refine integral_congr_ae ?_
      filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := -1),
        su11ContToL2_coeFn (su11CompActC σ (su11Boost t) (fourier 0))] with x h1 h2
      rw [h1, h2, su11CompActC_apply, fourier_eq_circleToℂ_zpow, fourier_eq_circleToℂ_zpow, zpow_zero, mul_one,
        RCLike.inner_apply, conj_circleToℂ_inv]
      have hden : su11Denom (su11Boost t)⁻¹ (circleToℂ x) = (Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x := by
        rw [su11Boost_inv]; simp [su11Denom, mobiusDenom, su11Boost]; ring
      have hne : (Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x ≠ 0 := by
        rw [← hden]; exact su11Denom_ne_zero _ (circleToℂ_norm x).le
      have hpos : 0 < ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ := norm_pos_iff.mpr hne
      rw [hden, ← su11_boost_denom_norm_sq t (circleToℂ_norm x), Real.log_pow, Nat.cast_ofNat]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      have hpow : ((‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ ^ (-(1 + 2 * σ)) : ℝ) : ℂ) =
          Complex.exp ((-(((1 / 2 + σ : ℝ) : ℂ))) * ((2 * Real.log ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x‖ : ℝ) : ℂ)) := by
        rw [Real.rpow_def_of_pos hpos, Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hpow]; ring
    rw [heq]
    exact ((hasDerivAt_su11_circle_kernel (-(((1 / 2 + σ : ℝ) : ℂ))) false).const_mul (scale : ℂ)).congr_deriv
      (by simp)
  have hcas := su11_casimir_eq_of_boost_deriv (su11ComplementaryRep σ hσ0 hσ1)
    (su11ComplementaryRep_strongly_continuous σ hσ0 hσ1) (su11ComplementaryRep_isIrreducible hσ0 hσ1) e
    (k := 0) (by simpa using hwt 0) (by simpa using hwt (-1)) (hb_norm 0) (hb_norm (-1)) hderiv
  have hnorm_sq : ‖(scale : ℂ) * (((1 / 2 + σ : ℝ) : ℂ))‖ ^ 2 = 1 / 4 - σ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Real.sq_sqrt (div_nonneg hw1_pos.le hw0_pos.le), hratio]
    field_simp [show (1 / 2 + σ : ℝ) ≠ 0 by linarith]; ring
  rw [hnorm_sq] at hcas
  have hq : bargmannCasimir F = σ ^ 2 - 1 / 4 := by linarith
  have hF : F = .complementary σ hσ0 hσ1 := by
    cases F with
    | trivial => simp [bargmannWeights] at h2
    | discretePos n hn => obtain ⟨r, hr⟩ := h0; omega
    | discreteNeg n hn => obtain ⟨r, hr⟩ := h0; omega
    | principalEven s' _ =>
      simp only [bargmannCasimir] at hq; nlinarith [sq_nonneg s', sq_pos_of_pos hσ0]
    | principalOdd _ _ => exact absurd h0 (by simp [bargmannWeights])
    | complementary σ' hσ'0 hσ'1 =>
      simp only [bargmannCasimir] at hq
      have hss : σ' = σ := by nlinarith
      subst hss; rfl
  subst hF; exact ⟨e⟩

/-! ### Section 3: Complete Surjectivity Theorem for `SU(1, 1)` -/

/-- **Surjectivity / Concrete Hilbert-Space Realization of `SU(1, 1)`:**
EVERY `F : BargmannFamily` is realized by a concrete strongly continuous topologically irreducible
unitary Hilbert-space representation of `SU(1, 1)` whose canonical `(𝔰𝔲(1, 1), U(1))`-module is
unitarily `(𝔤, K)`-isomorphic to `bargmannModel F`. -/
theorem su11_bargmann_realization (F : BargmannFamily) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (U : SU11 →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
      (hirr : IsUnitaryIrreducible U),
      Nonempty (SU11GKUnitaryEquiv (su11IrredToGKModule U hU hirr) (bargmannModel F)) := by
  cases F with
  | trivial =>
    exact ⟨ℂ, inferInstance, inferInstance, inferInstance, su11TrivialRep,
      su11TrivialRep_strongly_continuous, su11TrivialRep_isIrreducible, su11TrivialRep_realizes_trivial⟩
  | discretePos n hn =>
    by_cases h1 : n = 1
    · subst h1
      exact ⟨SU11HardyNeg, inferInstance, inferInstance, inferInstance, su11LimitDiscreteNegRep,
        su11LimitDiscreteNegRep_strongly_continuous, su11LimitDiscreteNegRep_isIrreducible,
        su11LimitDiscreteNegRep_realizes_discretePos_one⟩
    · have hn2 : 2 ≤ n := by omega
      exact ⟨SU11BergmanSpace n, inferInstance, inferInstance, inferInstance, su11DiscreteNegRep n hn2,
        su11DiscreteNegRep_strongly_continuous n hn2, su11DiscreteNegRep_isIrreducible n hn2,
        su11DiscreteNegRep_realizes_discretePos n hn2⟩
  | discreteNeg n hn =>
    by_cases h1 : n = 1
    · subst h1
      exact ⟨SU11HardyPos, inferInstance, inferInstance, inferInstance, su11LimitDiscretePosRep,
        su11LimitDiscretePosRep_strongly_continuous, su11LimitDiscretePosRep_isIrreducible,
        su11LimitDiscretePosRep_realizes_discreteNeg_one⟩
    · have hn2 : 2 ≤ n := by omega
      exact ⟨SU11BergmanSpace n, inferInstance, inferInstance, inferInstance, su11DiscretePosRep n hn2,
        su11DiscretePosRep_strongly_continuous n hn2, su11DiscretePosRep_isIrreducible n hn2,
        su11DiscretePosRep_realizes_discreteNeg n hn2⟩
  | principalEven s hs =>
    exact ⟨SU11CircleL2, inferInstance, inferInstance, inferInstance, su11PrincipalRep s false,
      su11PrincipalRep_strongly_continuous s false, su11PrincipalRep_even_isIrreducible s,
      su11PrincipalRep_even_realizes s hs⟩
  | principalOdd s hs =>
    exact ⟨SU11CircleL2, inferInstance, inferInstance, inferInstance, su11PrincipalRep s true,
      su11PrincipalRep_strongly_continuous s true, su11PrincipalRep_odd_isIrreducible hs.ne',
      su11PrincipalRep_odd_realizes s hs⟩
  | complementary σ hσ0 hσ1 =>
    exact ⟨SU11ComplementaryHilb, inferInstance, inferInstance, inferInstance,
      su11ComplementaryRep σ hσ0 hσ1, su11ComplementaryRep_strongly_continuous σ hσ0 hσ1,
      su11ComplementaryRep_isIrreducible hσ0 hσ1, su11ComplementaryRep_realizes hσ0 hσ1⟩

end SU11Realization

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
