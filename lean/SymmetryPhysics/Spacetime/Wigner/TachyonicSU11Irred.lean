/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11IrredCore

/-!
# Topological Irreducibility of `SU(1, 1)` Discrete Series (`D_{1/2}^±` and `D_{n/2}^±`)

Proves topological irreducibility for all four discrete-series families of `SU(1, 1)`:
1. Limits of discrete series `D_{1/2}^+` (`su11LimitDiscretePosRep_isIrreducible`) and
   `D_{1/2}^-` (`su11LimitDiscreteNegRep_isIrreducible`).
2. Bergman discrete series `D_{n/2}^+` (`su11DiscretePosRep_isIrreducible`) and
   `D_{n/2}^-` (`su11DiscreteNegRep_isIrreducible`) for all `n ≥ 2`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal Topology Real Classical
noncomputable section

/-! ### Section 3: Topological Irreducibility of Discrete Series `D_{1/2}^±` and `D_{n/2}^±` (`n ≥ 2`) -/

private lemma tanh_one_bounds : 0 < Real.tanh 1 ∧ Real.tanh 1 < 1 := by
  have hsh : 0 < Real.sinh 1 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-1) < Real.exp 1 := Real.exp_strictMono (by norm_num)
    linarith
  have hch : 0 < Real.cosh 1 := Real.cosh_pos 1
  rw [Real.tanh_eq_sinh_div_cosh]
  refine ⟨div_pos hsh hch, (div_lt_one hch).mpr ?_⟩
  nlinarith [Real.cosh_sq_sub_sinh_sq 1]

private lemma cosh_mul_tanh_one : ((Real.cosh 1 : ℝ) : ℂ) * ((Real.tanh 1 : ℝ) : ℂ) = ((Real.sinh 1 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (Real.cosh_pos 1).ne']

/-- **Topological Irreducibility of Limit of Discrete Series `D_{1/2}^+`.** -/
theorem su11LimitDiscretePosRep_isIrreducible : IsUnitaryIrreducible su11LimitDiscretePosRep := by
  let e : ℕ → SU11HardyPos := fun k => ⟨su11FourierVec (k : ℤ), su11FourierVec_mem_hardyPos k⟩
  have he_ne (k : ℕ) : e k ≠ 0 := fun h0 => by
    have h1 : ‖su11FourierVec (k : ℤ)‖ = 1 := (orthonormal_fourier (T := 2 * Real.pi)).1 k
    rw [show su11FourierVec (k : ℤ) = 0 from congr_arg Subtype.val h0, norm_zero] at h1; norm_num at h1
  have he_orth (i j : ℕ) (hij : i ≠ j) : ⟪e i, e j⟫_ℂ = 0 :=
    (orthonormal_fourier (T := 2 * Real.pi)).2 (by exact_mod_cast hij)
  have he_dense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤ := by
    rw [eq_top_iff]; intro φ _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    have hmem : φ.1 ∈ closure (Submodule.span ℂ (Set.range fun k : ℕ => su11FourierVec (k : ℤ)) : Set SU11CircleL2) :=
      Submodule.topologicalClosure_coe (Submodule.span ℂ (Set.range fun k : ℕ => su11FourierVec (k : ℤ))) ▸ φ.2
    obtain ⟨u, hu, hdu⟩ := Metric.mem_closure_iff.mp hmem ε hε
    have hu_mem : u ∈ SU11HardyPos := Submodule.le_topologicalClosure _ hu
    refine ⟨⟨u, hu_mem⟩, ?_, hdu⟩
    have hsub : Submodule.span ℂ (Set.range fun k : ℕ => su11FourierVec (k : ℤ)) ≤
        (Submodule.span ℂ (Set.range e)).map SU11HardyPos.subtype := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      exact ⟨e k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩
    obtain ⟨v, hv, hv_eq⟩ := hsub hu
    exact (show v = ⟨u, hu_mem⟩ from Subtype.ext hv_eq) ▸ hv
  have he_rot (k : ℕ) (θ : ℝ) : su11LimitDiscretePosRep (su11Rot θ) (e k) =
      Complex.exp (I * ((((-(k : ℤ) : ℤ) : ℝ) + (-(1 / 2 : ℝ))) * θ : ℝ)) • e k := by
    apply Subtype.ext
    change su11PrincipalRep 0 true (su11Rot θ) (su11FourierVec (k : ℤ)) = _
    simpa [e] using su11PrincipalRep_rot 0 true (k : ℤ) θ
  refine su11_irred_of_cyclic_mode su11LimitDiscretePosRep su11LimitDiscretePosRep_strongly_continuous
    e (fun k : ℕ => -(k : ℤ)) (-(1 / 2 : ℝ)) (fun i j h => by dsimp only at h; omega) he_ne he_orth he_dense he_rot 0 (su11Boost 1) ?_
  intro k
  -- Compute `⟪e_k, su11PrincipalRep 0 true (su11Boost 1) e_0⟫ = (cosh 1)⁻¹ * (tanh 1)^k ≠ 0`
  have hu_pos : 0 < Real.tanh 1 := tanh_one_bounds.1
  have hu_lt_real : Real.tanh 1 < 1 := tanh_one_bounds.2
  have hu_lt : ‖((Real.tanh 1 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hu_pos.le]; exact hu_lt_real
  have hc_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hinner : ⟪e k, su11LimitDiscretePosRep (su11Boost 1) (e 0)⟫_ℂ =
      (((Real.cosh 1)⁻¹ * (Real.tanh 1) ^ k : ℝ) : ℂ) := by
    change ⟪su11FourierVec (k : ℤ), su11PrincipalRep 0 true (su11Boost 1) (su11FourierVec 0)⟫_ℂ = _
    rw [L2.inner_def (𝕜 := ℂ)]
    have hcoe : (fun x : SU11Circle => ⟪(su11FourierVec (k : ℤ) : SU11Circle → ℂ) x,
        (su11PrincipalRep 0 true (su11Boost 1) (su11FourierVec 0) : SU11Circle → ℂ) x⟫_ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun x => (((Real.cosh 1)⁻¹ : ℝ) : ℂ) * ∑' m : ℕ, (((Real.tanh 1) ^ m : ℝ) : ℂ) *
          (star ((circleToℂ x) ^ k) * (circleToℂ x) ^ m) := by
      filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := (k : ℤ)),
        su11PrincipalRep_coeFn 0 true (su11Boost 1) (su11FourierVec 0),
        (qmp_su11CircleMap (su11Boost 1)⁻¹).ae_eq_comp (coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := 0))] with x hfk hact hf0
      simp only [Function.comp_apply] at hf0
      rw [hfk, hact, hf0, fourier_eq_circleToℂ_pow, fourier_zero, mul_one,
        su11PSChar_zero_odd (su11Denom_ne_zero (su11Boost 1)⁻¹ (circleToℂ_norm x).le),
        RCLike.inner_apply, Complex.star_def, mul_comm]
      have hden : su11Denom (su11Boost 1)⁻¹ (circleToℂ x) =
          ((Real.cosh 1 : ℝ) : ℂ) * (1 - ((Real.tanh 1 : ℝ) : ℂ) * circleToℂ x) := by
        rw [su11Boost_inv]; simp only [su11Denom, mobiusDenom, su11Boost, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cosh_neg,
          Real.sinh_neg, Complex.ofReal_neg]
        rw [mul_sub, mul_one, ← mul_assoc, cosh_mul_tanh_one]; ring
      rw [hden, mul_inv, ← Complex.ofReal_inv]
      have hw : ‖((Real.tanh 1 : ℝ) : ℂ) * circleToℂ x‖ < 1 := by
        rw [norm_mul, circleToℂ_norm, mul_one]; exact hu_lt
      have hsum := (hasSum_geometric_of_norm_lt_one hw).tsum_eq
      rw [← hsum, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      congr 1; funext m; rw [mul_pow, ← Complex.ofReal_pow]; ring
    rw [integral_congr_ae hcoe, integral_const_mul]
    have hterm_int (m : ℕ) : Integrable (fun x : SU11Circle =>
        (((Real.tanh 1) ^ m : ℝ) : ℂ) * (star ((circleToℂ x) ^ k) * (circleToℂ x) ^ m)) AddCircle.haarAddCircle :=
      (continuous_const.mul ((continuous_circleToℂ.pow k).star.mul (continuous_circleToℂ.pow m))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnorm_lt_top : (∑' m : ℕ, ∫⁻ x : SU11Circle,
        ‖(((Real.tanh 1) ^ m : ℝ) : ℂ) * (star ((circleToℂ x) ^ k) * (circleToℂ x) ^ m)‖ₑ ∂AddCircle.haarAddCircle) ≠ ⊤ := by
      have hterm (m : ℕ) : ∫⁻ x : SU11Circle,
          ‖(((Real.tanh 1) ^ m : ℝ) : ℂ) * (star ((circleToℂ x) ^ k) * (circleToℂ x) ^ m)‖ₑ ∂AddCircle.haarAddCircle =
          ENNReal.ofReal ((Real.tanh 1) ^ m) := by
        have h1 (x : SU11Circle) : ‖(((Real.tanh 1) ^ m : ℝ) : ℂ) * (star ((circleToℂ x) ^ k) * (circleToℂ x) ^ m)‖ₑ =
            ENNReal.ofReal ((Real.tanh 1) ^ m) := by
          rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (pow_nonneg hu_pos.le m), norm_star, norm_pow, norm_pow,
            circleToℂ_norm, one_pow, one_pow, mul_one, mul_one]
        rw [lintegral_congr h1, lintegral_const, measure_univ, mul_one]
      simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun m => pow_nonneg hu_pos.le m)
        (summable_geometric_of_lt_one hu_pos.le hu_lt_real)]
      exact ENNReal.ofReal_ne_top
    rw [integral_tsum (fun m => (hterm_int m).aestronglyMeasurable) hnorm_lt_top]
    have horth_term (m : ℕ) :
        ∫ x : SU11Circle, (((Real.tanh 1) ^ m : ℝ) : ℂ) * (star ((circleToℂ x) ^ k) * (circleToℂ x) ^ m)
          ∂AddCircle.haarAddCircle = if m = k then (((Real.tanh 1) ^ k : ℝ) : ℂ) else 0 := by
      rw [integral_const_mul]
      have hinner_f : ∫ x : SU11Circle, star ((circleToℂ x) ^ k) * (circleToℂ x) ^ m ∂AddCircle.haarAddCircle =
          ⟪su11FourierVec (k : ℤ), su11FourierVec (m : ℤ)⟫_ℂ := by
        rw [L2.inner_def (𝕜 := ℂ)]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := (k : ℤ)),
          coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := (m : ℤ))] with x hk' hm'
        rw [hk', hm', fourier_eq_circleToℂ_pow, fourier_eq_circleToℂ_pow, RCLike.inner_apply, Complex.star_def, mul_comm]
      rw [hinner_f]
      by_cases hmk : m = k
      · subst hmk
        rw [if_pos rfl, inner_self_eq_norm_sq_to_K, (orthonormal_fourier (T := 2 * Real.pi)).1 (m : ℤ)]
        simp
      · rw [if_neg hmk, (orthonormal_fourier (T := 2 * Real.pi)).2 (by exact_mod_cast Ne.symm hmk), mul_zero]
    simp_rw [horth_term, tsum_ite_eq, ← Complex.ofReal_mul]
  rw [hinner]
  exact Complex.ofReal_ne_zero.mpr (mul_pos (inv_pos.mpr hc_pos) (pow_pos hu_pos k)).ne'

/-- **Topological Irreducibility of Limit of Discrete Series `D_{1/2}^-`.** -/
theorem su11LimitDiscreteNegRep_isIrreducible : IsUnitaryIrreducible su11LimitDiscreteNegRep := by
  let e : ℕ → SU11HardyNeg := fun k => ⟨su11FourierVec (-(k : ℤ) - 1), su11FourierVec_neg_mem_hardyNeg k⟩
  have he_ne (k : ℕ) : e k ≠ 0 := fun h0 => by
    have h1 : ‖su11FourierVec (-(k : ℤ) - 1)‖ = 1 := (orthonormal_fourier (T := 2 * Real.pi)).1 _
    rw [show su11FourierVec (-(k : ℤ) - 1) = 0 from congr_arg Subtype.val h0, norm_zero] at h1; norm_num at h1
  have he_orth (i j : ℕ) (hij : i ≠ j) : ⟪e i, e j⟫_ℂ = 0 :=
    (orthonormal_fourier (T := 2 * Real.pi)).2 (by omega)
  have he_dense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤ := by
    rw [eq_top_iff]; intro φ _
    rw [← (Submodule.span ℂ (Set.range e)).topologicalClosure.orthogonal_orthogonal]
    intro u hu
    have hu_zero : u.1 = 0 := by
      have hrepr : ∀ n : ℤ, (fourierBasis (T := 2 * Real.pi)).repr u.1 n = 0 := fun n => by
        rw [HilbertBasis.repr_apply_apply]
        have hEq : fourierBasis (T := 2 * Real.pi) n = su11FourierVec n := by simp [su11FourierVec, fourierBasis]
        rw [hEq]
        by_cases hn : 0 ≤ n
        · lift n to ℕ using hn
          exact (Submodule.mem_orthogonal SU11HardyPos u.1).mp u.2 _ (su11FourierVec_mem_hardyPos n)
        · push Not at hn
          obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
          subst hk
          exact (Submodule.mem_orthogonal _ _).mp hu (e k)
            (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))
      apply (fourierBasis (T := 2 * Real.pi)).repr.injective
      ext n; rw [hrepr n, map_zero]; rfl
    rw [show u = 0 from Subtype.ext hu_zero, inner_zero_left]
  have he_rot (k : ℕ) (θ : ℝ) : su11LimitDiscreteNegRep (su11Rot θ) (e k) =
      Complex.exp (I * (((((k : ℤ) + 1 : ℤ) : ℝ) + (-(1 / 2 : ℝ))) * θ : ℝ)) • e k := by
    apply Subtype.ext
    change su11PrincipalRep 0 true (su11Rot θ) (su11FourierVec (-(k : ℤ) - 1)) = _
    have h := su11PrincipalRep_rot 0 true (-(k : ℤ) - 1) θ
    have heq : -(-(k : ℤ) - 1) = (k : ℤ) + 1 := by ring
    simpa [e, heq] using h
  refine su11_irred_of_cyclic_mode su11LimitDiscreteNegRep su11LimitDiscreteNegRep_strongly_continuous
    e (fun k : ℕ => (k : ℤ) + 1) (-(1 / 2 : ℝ)) (fun i j h => by dsimp only at h; omega) he_ne he_orth he_dense he_rot 0 (su11Boost 1) ?_
  intro k
  have hu_pos : 0 < Real.tanh 1 := tanh_one_bounds.1
  have hu_lt_real : Real.tanh 1 < 1 := tanh_one_bounds.2
  have hu_lt : ‖((Real.tanh 1 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hu_pos.le]; exact hu_lt_real
  have hc_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hinner : ⟪e k, su11LimitDiscreteNegRep (su11Boost 1) (e 0)⟫_ℂ =
      (((Real.cosh 1)⁻¹ * (Real.tanh 1) ^ k : ℝ) : ℂ) := by
    change ⟪su11FourierVec (-(k : ℤ) - 1), su11PrincipalRep 0 true (su11Boost 1) (su11FourierVec (-1))⟫_ℂ = _
    rw [L2.inner_def (𝕜 := ℂ)]
    have hcoe : (fun x : SU11Circle => ⟪(su11FourierVec (-(k : ℤ) - 1) : SU11Circle → ℂ) x,
        (su11PrincipalRep 0 true (su11Boost 1) (su11FourierVec (-1)) : SU11Circle → ℂ) x⟫_ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun x => (((Real.cosh 1)⁻¹ : ℝ) : ℂ) * ∑' m : ℕ, (((Real.tanh 1) ^ m : ℝ) : ℂ) *
          (star ((circleToℂ x) ^ (-(k : ℤ) - 1)) * (circleToℂ x) ^ (-(m : ℤ) - 1)) := by
      filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := -(k : ℤ) - 1),
        su11PrincipalRep_coeFn 0 true (su11Boost 1) (su11FourierVec (-1)),
        (qmp_su11CircleMap (su11Boost 1)⁻¹).ae_eq_comp (coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := -1))] with x hfk hact hf1
      simp only [Function.comp_apply] at hf1
      rw [hfk, hact, hf1, fourier_eq_circleToℂ_zpow, fourier_eq_circleToℂ_zpow, circleToℂ_su11CircleMap,
        su11PSChar_zero_odd (su11Denom_ne_zero (su11Boost 1)⁻¹ (circleToℂ_norm x).le),
        RCLike.inner_apply, Complex.star_def, mul_comm, _root_.zpow_neg_one]
      have hz_ne : circleToℂ x ≠ 0 := norm_ne_zero_iff.mp (by rw [circleToℂ_norm]; exact one_ne_zero)
      have hact_prod : (su11Denom (su11Boost 1)⁻¹ (circleToℂ x))⁻¹ * (su11Act (su11Boost 1)⁻¹ (circleToℂ x))⁻¹ =
          (((Real.cosh 1)⁻¹ : ℝ) : ℂ) * (circleToℂ x)⁻¹ * (1 - ((Real.tanh 1 : ℝ) : ℂ) * (circleToℂ x)⁻¹)⁻¹ := by
        have hden_ne : su11Denom (su11Boost 1)⁻¹ (circleToℂ x) ≠ 0 :=
          su11Denom_ne_zero (su11Boost 1)⁻¹ (circleToℂ_norm x).le
        have hnum_eq : ((su11Boost 1)⁻¹).1.1 0 0 * circleToℂ x + ((su11Boost 1)⁻¹).1.1 0 1 =
            ((Real.cosh 1 : ℝ) : ℂ) * circleToℂ x * (1 - ((Real.tanh 1 : ℝ) : ℂ) * (circleToℂ x)⁻¹) := by
          rw [su11Boost_inv]; simp only [su11Boost, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg]
          calc ((Real.cosh 1 : ℝ) : ℂ) * circleToℂ x + -((Real.sinh 1 : ℝ) : ℂ)
              = ((Real.cosh 1 : ℝ) : ℂ) * circleToℂ x - ((Real.cosh 1 : ℝ) : ℂ) * ((Real.tanh 1 : ℝ) : ℂ) := by
                rw [cosh_mul_tanh_one]; ring
            _ = ((Real.cosh 1 : ℝ) : ℂ) * circleToℂ x * (1 - ((Real.tanh 1 : ℝ) : ℂ) * (circleToℂ x)⁻¹) := by
                rw [mul_sub, mul_one]; congr 1
                calc ((Real.cosh 1 : ℝ) : ℂ) * ((Real.tanh 1 : ℝ) : ℂ)
                    = ((Real.cosh 1 : ℝ) : ℂ) * ((Real.tanh 1 : ℝ) : ℂ) * (circleToℂ x * (circleToℂ x)⁻¹) := by
                      rw [mul_inv_cancel₀ hz_ne, mul_one]
                  _ = ((Real.cosh 1 : ℝ) : ℂ) * circleToℂ x * (((Real.tanh 1 : ℝ) : ℂ) * (circleToℂ x)⁻¹) := by ring
        have hact_eq : su11Act (su11Boost 1)⁻¹ (circleToℂ x) =
            (((su11Boost 1)⁻¹).1.1 0 0 * circleToℂ x + ((su11Boost 1)⁻¹).1.1 0 1) / su11Denom (su11Boost 1)⁻¹ (circleToℂ x) := rfl
        rw [hact_eq, inv_div, ← mul_div_assoc, inv_mul_cancel₀ hden_ne, one_div, hnum_eq, mul_inv, mul_inv,
          ← Complex.ofReal_inv]
      rw [hact_prod]
      have hw : ‖((Real.tanh 1 : ℝ) : ℂ) * (circleToℂ x)⁻¹‖ < 1 := by
        rw [norm_mul, norm_inv, circleToℂ_norm, inv_one, mul_one]; exact hu_lt
      rw [← (hasSum_geometric_of_norm_lt_one hw).tsum_eq, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      congr 1; funext m
      rw [mul_pow, ← Complex.ofReal_pow, show (circleToℂ x) ^ (-(m : ℤ) - 1) = (circleToℂ x)⁻¹ * ((circleToℂ x)⁻¹) ^ m by
        rw [sub_eq_add_neg, zpow_add₀ hz_ne, _root_.zpow_neg_one, _root_.zpow_neg, zpow_natCast, inv_pow, mul_comm]]
      ring
    rw [integral_congr_ae hcoe, integral_const_mul]
    have hterm_int (m : ℕ) : Integrable (fun x : SU11Circle =>
        (((Real.tanh 1) ^ m : ℝ) : ℂ) * (star ((circleToℂ x) ^ (-(k : ℤ) - 1)) * (circleToℂ x) ^ (-(m : ℤ) - 1)))
        AddCircle.haarAddCircle :=
      (continuous_const.mul (((continuous_circleToℂ.zpow₀ _ fun x => Or.inl (norm_ne_zero_iff.mp (by rw [circleToℂ_norm]; exact one_ne_zero))).star).mul
        (continuous_circleToℂ.zpow₀ _ fun x => Or.inl (norm_ne_zero_iff.mp (by rw [circleToℂ_norm]; exact one_ne_zero))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnorm_lt_top : (∑' m : ℕ, ∫⁻ x : SU11Circle,
        ‖(((Real.tanh 1) ^ m : ℝ) : ℂ) * (star ((circleToℂ x) ^ (-(k : ℤ) - 1)) * (circleToℂ x) ^ (-(m : ℤ) - 1))‖ₑ
        ∂AddCircle.haarAddCircle) ≠ ⊤ := by
      have hterm (m : ℕ) : ∫⁻ x : SU11Circle,
          ‖(((Real.tanh 1) ^ m : ℝ) : ℂ) * (star ((circleToℂ x) ^ (-(k : ℤ) - 1)) * (circleToℂ x) ^ (-(m : ℤ) - 1))‖ₑ
          ∂AddCircle.haarAddCircle = ENNReal.ofReal ((Real.tanh 1) ^ m) := by
        have h1 (x : SU11Circle) :
            ‖(((Real.tanh 1) ^ m : ℝ) : ℂ) * (star ((circleToℂ x) ^ (-(k : ℤ) - 1)) * (circleToℂ x) ^ (-(m : ℤ) - 1))‖ₑ =
            ENNReal.ofReal ((Real.tanh 1) ^ m) := by
          rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (pow_nonneg hu_pos.le m), norm_star, norm_zpow, norm_zpow,
            circleToℂ_norm, _root_.one_zpow, _root_.one_zpow, mul_one, mul_one]
        rw [lintegral_congr h1, lintegral_const, measure_univ, mul_one]
      simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun m => pow_nonneg hu_pos.le m)
        (summable_geometric_of_lt_one hu_pos.le hu_lt_real)]
      exact ENNReal.ofReal_ne_top
    rw [integral_tsum (fun m => (hterm_int m).aestronglyMeasurable) hnorm_lt_top]
    have horth_term (m : ℕ) :
        ∫ x : SU11Circle, (((Real.tanh 1) ^ m : ℝ) : ℂ) *
          (star ((circleToℂ x) ^ (-(k : ℤ) - 1)) * (circleToℂ x) ^ (-(m : ℤ) - 1))
          ∂AddCircle.haarAddCircle = if m = k then (((Real.tanh 1) ^ k : ℝ) : ℂ) else 0 := by
      rw [integral_const_mul]
      have hinner_f : ∫ x : SU11Circle, star ((circleToℂ x) ^ (-(k : ℤ) - 1)) * (circleToℂ x) ^ (-(m : ℤ) - 1)
          ∂AddCircle.haarAddCircle = ⟪su11FourierVec (-(k : ℤ) - 1), su11FourierVec (-(m : ℤ) - 1)⟫_ℂ := by
        rw [L2.inner_def (𝕜 := ℂ)]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := -(k : ℤ) - 1),
          coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := -(m : ℤ) - 1)] with x hk' hm'
        rw [hk', hm', fourier_eq_circleToℂ_zpow, fourier_eq_circleToℂ_zpow, RCLike.inner_apply, Complex.star_def, mul_comm]
      rw [hinner_f]
      by_cases hmk : m = k
      · subst hmk
        rw [if_pos rfl, inner_self_eq_norm_sq_to_K, (orthonormal_fourier (T := 2 * Real.pi)).1 _]; simp
      · rw [if_neg hmk, (orthonormal_fourier (T := 2 * Real.pi)).2 (by omega), mul_zero]
    simp_rw [horth_term, tsum_ite_eq, ← Complex.ofReal_mul]
  rw [hinner]
  exact Complex.ofReal_ne_zero.mpr (mul_pos (inv_pos.mpr hc_pos) (pow_pos hu_pos k)).ne'

/-- **Topological Irreducibility of Bergman Discrete Series `D_{n/2}^+` (`n ≥ 2`).** -/
theorem su11DiscretePosRep_isIrreducible (n : ℕ) (hn : 2 ≤ n) :
    IsUnitaryIrreducible (su11DiscretePosRep n hn) := by
  let e : ℕ → SU11BergmanSpace n := fun k =>
    ⟨bergmanMono n k, Submodule.le_topologicalClosure
      (Submodule.span ℂ (Set.range (bergmanMono n)) : Submodule ℂ (Lp ℂ 2 (bergmanMeasure n)))
      (Submodule.subset_span ⟨k, rfl⟩)⟩
  have he_rot (k : ℕ) (θ : ℝ) : su11DiscretePosRep n hn (su11Rot θ) (e k) =
      Complex.exp (I * ((((-(k : ℤ) : ℤ) : ℝ) + (-((n : ℝ) / 2))) * θ : ℝ)) • e k := by
    apply Subtype.ext; apply Lp.ext
    filter_upwards [su11BergmanAmbientRep_coeFn n hn (su11Rot θ) (bergmanMono n k),
      (qmp_su11Act_bergman n (su11Rot θ)⁻¹).ae_eq_comp (bergmanMono_coeFn n k),
      Lp.coeFn_smul (Complex.exp (I * ((((-(k : ℤ) : ℤ) : ℝ) + (-((n : ℝ) / 2))) * θ : ℝ))) (bergmanMono n k),
      bergmanMono_coeFn n k] with z hact hf hsm hm
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hf hsm
    change (su11BergmanAmbientRep n hn (su11Rot θ) (bergmanMono n k) : ℂ → ℂ) z =
      ((Complex.exp (I * ((((-(k : ℤ) : ℤ) : ℝ) + (-((n : ℝ) / 2))) * θ : ℝ)) • bergmanMono n k : Lp ℂ 2 (bergmanMeasure n)) : ℂ → ℂ) z
    rw [hact, hf, hsm, hm, su11Denom_rot_inv, su11Act_rot_inv, mul_pow,
      _root_.zpow_neg, zpow_natCast, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul,
      ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have he_ne (k : ℕ) : e k ≠ 0 := fun h0 => by
    have hae : (fun z : ℂ => z ^ k) =ᵐ[bergmanMeasure n] 0 := by
      have h1 := bergmanMono_coeFn n k
      rw [show bergmanMono n k = 0 from congr_arg Subtype.val h0] at h1
      exact h1.symm.trans (Lp.coeFn_zero ℂ 2 _)
    have hpos : 0 < bergmanMeasure n (Metric.ball (0 : ℂ) 1 \ {0}) := by
      have hball : 0 < bergmanMeasure n (Metric.ball (0 : ℂ) 1) := by
        rw [bergmanMeasure, withDensity_apply _ measurableSet_ball]
        refine (setLIntegral_pos_iff (by
          refine Measurable.ite measurableSet_ball ?_ measurable_const
          exact ((continuous_const.sub (continuous_norm.pow 2)).pow (n - 2)).measurable.ennreal_ofReal)).mpr ?_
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
      have h0 : bergmanMeasure n {0} = 0 := by
        rw [bergmanMeasure, withDensity_apply _ (measurableSet_singleton 0)]
        exact setLIntegral_measure_zero _ _ (measure_singleton 0)
      have hdiff : bergmanMeasure n (Metric.ball (0 : ℂ) 1 \ {0}) = bergmanMeasure n (Metric.ball (0 : ℂ) 1) := by
        rw [measure_sdiff_null h0]
      rwa [hdiff]
    exact hpos.ne' (measure_mono_null (fun z hz => by
      intro hz0; exact hz.2 (eq_zero_of_pow_eq_zero hz0)) (ae_iff.mp hae))
  have he_orth (i j : ℕ) (hij : i ≠ j) : ⟪e i, e j⟫_ℂ = 0 := by
    -- Rotation invariance: `⟪e i, e j⟫ = ⟪π(su11Rot θ) e i, π(su11Rot θ) e j⟫ = e^{i (i - j) θ} ⟪e i, e j⟫`
    have hrot (θ : ℝ) : ⟪e i, e j⟫_ℂ = Complex.exp (I * ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ : ℝ)) * ⟪e i, e j⟫_ℂ := by
      have h1 := (su11DiscretePosRep n hn (su11Rot θ)).inner_map_map (e i) (e j)
      rw [he_rot i θ, he_rot j θ] at h1
      change ⟪Complex.exp (I * ((((-(i : ℤ) : ℤ) : ℝ) + (-((n : ℝ) / 2))) * θ : ℝ)) • (e i).1,
        Complex.exp (I * ((((-(j : ℤ) : ℤ) : ℝ) + (-((n : ℝ) / 2))) * θ : ℝ)) • (e j).1⟫_ℂ = ⟪(e i).1, (e j).1⟫_ℂ at h1
      rw [inner_smul_left, inner_smul_right, ← Complex.exp_conj,
        map_mul, Complex.conj_I, Complex.conj_ofReal, ← mul_assoc, ← Complex.exp_add] at h1
      change ⟪(e i).1, (e j).1⟫_ℂ = _
      rw [← h1]; congr 2; push_cast; ring
    have hpi : ∃ θ : ℝ, Complex.exp (I * ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ : ℝ)) ≠ 1 := by
      refine ⟨Real.pi / ((i : ℝ) - (j : ℝ)), ?_⟩
      have hne : (i : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
      rw [show ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * (Real.pi / ((i : ℝ) - (j : ℝ))) : ℝ) = Real.pi by
        push_cast; field_simp [hne], mul_comm, Complex.exp_pi_mul_I]
      norm_num
    obtain ⟨θ, hθ⟩ := hpi
    have h0 := hrot θ
    have hfac : (1 - Complex.exp (I * ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ : ℝ))) * ⟪e i, e j⟫_ℂ = 0 := by
      linear_combination h0
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hθ.symm)
  have he_dense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤ := by
    rw [eq_top_iff]; intro φ _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    have hmem : φ.1 ∈ closure (Submodule.span ℂ (Set.range (bergmanMono n)) : Set (Lp ℂ 2 (bergmanMeasure n))) :=
      Submodule.topologicalClosure_coe (Submodule.span ℂ (Set.range (bergmanMono n))) ▸ φ.2
    obtain ⟨u, hu, hdu⟩ := Metric.mem_closure_iff.mp hmem ε hε
    have hu_mem : u ∈ SU11BergmanSpace n := Submodule.le_topologicalClosure _ hu
    refine ⟨⟨u, hu_mem⟩, ?_, hdu⟩
    have hsub : Submodule.span ℂ (Set.range (bergmanMono n)) ≤
        (Submodule.span ℂ (Set.range e)).map (SU11BergmanSpace n).subtype := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact ⟨e k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩
    obtain ⟨v, hv, hv_eq⟩ := hsub hu
    exact (show v = ⟨u, hu_mem⟩ from Subtype.ext hv_eq) ▸ hv
  refine su11_irred_of_cyclic_mode (su11DiscretePosRep n hn) (su11DiscretePosRep_strongly_continuous n hn)
    e (fun k : ℕ => -(k : ℤ)) (-((n : ℝ) / 2)) (fun i j h => by dsimp only at h; omega) he_ne he_orth he_dense he_rot 0 (su11Boost 1) ?_
  intro k
  have hu_pos : 0 < Real.tanh 1 := tanh_one_bounds.1
  have hu_lt_real : Real.tanh 1 < 1 := tanh_one_bounds.2
  have hu_lt : ‖((Real.tanh 1 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hu_pos.le]; exact hu_lt_real
  have hc_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hinner : ⟪e k, su11DiscretePosRep n hn (su11Boost 1) (e 0)⟫_ℂ =
      (((Real.cosh 1) ^ n)⁻¹ * (Nat.choose (k + n - 1) k : ℝ) * (Real.tanh 1) ^ k : ℝ) * ⟪e k, e k⟫_ℂ := by
    change ⟪bergmanMono n k, su11BergmanAmbientRep n hn (su11Boost 1) (bergmanMono n 0)⟫_ℂ = _
    rw [L2.inner_def (𝕜 := ℂ)]
    have hcoe : (fun z : ℂ => ⟪(bergmanMono n k : ℂ → ℂ) z,
        (su11BergmanAmbientRep n hn (su11Boost 1) (bergmanMono n 0) : ℂ → ℂ) z⟫_ℂ) =ᵐ[bergmanMeasure n]
        fun z => ((((Real.cosh 1) ^ n)⁻¹ : ℝ) : ℂ) * ∑' m : ℕ,
          (((Nat.choose (m + n - 1) m : ℝ) * (Real.tanh 1) ^ m : ℝ) : ℂ) * (star (z ^ k) * z ^ m) := by
      filter_upwards [bergmanMono_coeFn n k,
        su11BergmanAmbientRep_coeFn n hn (su11Boost 1) (bergmanMono n 0),
        (qmp_su11Act_bergman n (su11Boost 1)⁻¹).ae_eq_comp (bergmanMono_coeFn n 0),
        ae_iff.mpr (bergmanMeasure_compl_ball n)] with z hfk hact hf0 hz_ball
      have hz_lt : ‖z‖ < 1 := by simpa using hz_ball
      simp only [Function.comp_apply] at hf0
      rw [hfk, hact, hf0, pow_zero, mul_one, RCLike.inner_apply, Complex.star_def, mul_comm,
        _root_.zpow_neg, zpow_natCast]
      have hden : su11Denom (su11Boost 1)⁻¹ z =
          ((Real.cosh 1 : ℝ) : ℂ) * (1 - ((Real.tanh 1 : ℝ) : ℂ) * z) := by
        rw [su11Boost_inv]; simp only [su11Denom, mobiusDenom, su11Boost, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cosh_neg,
          Real.sinh_neg, Complex.ofReal_neg]
        rw [mul_sub, mul_one, ← mul_assoc, cosh_mul_tanh_one]; ring
      rw [hden, mul_pow, mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
      have hw : ‖((Real.tanh 1 : ℝ) : ℂ) * z‖ < 1 := by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hz_lt.le).trans_lt hu_lt
      rw [← (hasSum_inv_one_sub_pow n (by omega) hw).tsum_eq, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      congr 1; funext m; rw [mul_pow, ← Complex.ofReal_pow, Complex.ofReal_mul]; ring
    rw [integral_congr_ae hcoe, integral_const_mul]
    have hterm_int (m : ℕ) : Integrable (fun z : ℂ =>
        (((Nat.choose (m + n - 1) m : ℝ) * (Real.tanh 1) ^ m : ℝ) : ℂ) * (star (z ^ k) * z ^ m)) (bergmanMeasure n) := by
      refine Integrable.of_bound ((continuous_const.mul ((continuous_id.pow k).star.mul (continuous_id.pow m))).aestronglyMeasurable)
        ((Nat.choose (m + n - 1) m : ℝ) * (Real.tanh 1) ^ m) ?_
      filter_upwards [ae_iff.mpr (bergmanMeasure_compl_ball n)] with z hz_ball
      have hz_le : ‖z‖ ≤ 1 := (by simpa using hz_ball : ‖z‖ < 1).le
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_star, norm_pow, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (pow_le_one₀ (norm_nonneg z) hz_le) (by positivity) (pow_le_one₀ (norm_nonneg z) hz_le))
    have hsum_coeff : Summable fun m : ℕ => (Nat.choose (m + n - 1) m : ℝ) * (Real.tanh 1) ^ m := by
      have h := (hasSum_inv_one_sub_pow n (by omega) hu_lt).summable
      have hre := Complex.reCLM.summable h
      exact hre.congr fun m => by
        rw [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hnorm_lt_top : (∑' m : ℕ, ∫⁻ z : ℂ,
        ‖(((Nat.choose (m + n - 1) m : ℝ) * (Real.tanh 1) ^ m : ℝ) : ℂ) * (star (z ^ k) * z ^ m)‖ₑ
        ∂(bergmanMeasure n)) ≠ ⊤ := by
      have hle_m (m : ℕ) : ∫⁻ z : ℂ,
          ‖(((Nat.choose (m + n - 1) m : ℝ) * (Real.tanh 1) ^ m : ℝ) : ℂ) * (star (z ^ k) * z ^ m)‖ₑ
          ∂(bergmanMeasure n) ≤ ENNReal.ofReal ((Nat.choose (m + n - 1) m : ℝ) * (Real.tanh 1) ^ m) *
          bergmanMeasure n Set.univ := by
        calc ∫⁻ z : ℂ, ‖(((Nat.choose (m + n - 1) m : ℝ) * (Real.tanh 1) ^ m : ℝ) : ℂ) * (star (z ^ k) * z ^ m)‖ₑ ∂(bergmanMeasure n)
            ≤ ∫⁻ _ : ℂ, ENNReal.ofReal ((Nat.choose (m + n - 1) m : ℝ) * (Real.tanh 1) ^ m) ∂(bergmanMeasure n) := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_iff.mpr (bergmanMeasure_compl_ball n)] with z hz_ball
              have hz_le : ‖z‖ ≤ 1 := (by simpa using hz_ball : ‖z‖ < 1).le
              rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
                norm_star, norm_pow, norm_pow]
              exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
                (mul_le_one₀ (pow_le_one₀ (norm_nonneg z) hz_le) (by positivity) (pow_le_one₀ (norm_nonneg z) hz_le)))
          _ = ENNReal.ofReal ((Nat.choose (m + n - 1) m : ℝ) * (Real.tanh 1) ^ m) * bergmanMeasure n Set.univ := by simp
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle_m)
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum_coeff]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (bergmanMeasure n) Set.univ)
    rw [integral_tsum (fun m => (hterm_int m).aestronglyMeasurable) hnorm_lt_top]
    have horth_term (m : ℕ) :
        ∫ z : ℂ, (((Nat.choose (m + n - 1) m : ℝ) * (Real.tanh 1) ^ m : ℝ) : ℂ) * (star (z ^ k) * z ^ m)
          ∂(bergmanMeasure n) =
        if m = k then (((Nat.choose (k + n - 1) k : ℝ) * (Real.tanh 1) ^ k : ℝ) : ℂ) * ⟪e k, e k⟫_ℂ else 0 := by
      rw [integral_const_mul]
      have hinner_b : ∫ z : ℂ, star (z ^ k) * z ^ m ∂(bergmanMeasure n) = ⟪e k, e m⟫_ℂ := by
        change _ = ⟪bergmanMono n k, bergmanMono n m⟫_ℂ
        rw [L2.inner_def (𝕜 := ℂ)]
        refine integral_congr_ae ?_
        filter_upwards [bergmanMono_coeFn n k, bergmanMono_coeFn n m] with z hk' hm'
        rw [hk', hm', RCLike.inner_apply, Complex.star_def, mul_comm]
      rw [hinner_b]
      by_cases hmk : m = k
      · subst hmk; rw [if_pos rfl]
      · rw [if_neg hmk, he_orth k m (Ne.symm hmk), mul_zero]
    simp_rw [horth_term, tsum_ite_eq]; push_cast; ring
  rw [hinner]
  have hch_pos : (0 : ℝ) < (Nat.choose (k + n - 1) k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (inner_self_ne_zero.mpr (he_ne k))

/-- **Topological Irreducibility of Antiholomorphic Bergman Discrete Series `D_{n/2}^-` (`n ≥ 2`).** -/
theorem su11DiscreteNegRep_isIrreducible (n : ℕ) (hn : 2 ≤ n) :
    IsUnitaryIrreducible (su11DiscreteNegRep n hn) := by
  obtain ⟨hnt, hirr⟩ := su11DiscretePosRep_isIrreducible n hn
  refine ⟨hnt, fun K hK_cl hK_inv => hirr K hK_cl fun A v hv => ?_⟩
  have h := hK_inv (su11Conj.symm A) v hv
  simpa [su11DiscreteNegRep] using h

end
end SymmetryPhysics.Spacetime.Wigner
