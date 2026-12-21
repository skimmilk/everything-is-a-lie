/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.ISO2ContinuousSpinModel

/-!
# Complete Irreducible Unitary Classification of `ISO(2)` (Double Cover `U(1) ⋉ ℂ`)

Classifies every topologically irreducible strongly continuous unitary representation of the
massless little group double cover `ISO2 = U(1) ⋉ ℂ` on any complex Hilbert space `K` into
exactly two disjoint families:

1. **Zero-Radius Case (`ρ = 0`, `iso2_irred_zero_radius`):** Translations act trivially and
   irreducibility forces `Module.finrank ℂ K = 1` with a unique helicity character
   `g ↦ (g.angle : ℂ)^k` (`k : ℤ`).
2. **Irreducibility & Uniqueness of Continuous-Spin Models (`iso2ContinuousSpinRep_isIrreducible`,
   `iso2ContinuousSpinRep_equiv_imp_eq`):** Proves topological irreducibility of
   `iso2ContinuousSpinRep ρ ε` (`ρ > 0`, `ε : Fin 2`) on `ContinuousSpinFiber = L²(S¹)` and
   uniqueness of the parameters `(ρ, ε)` up to unitary equivalence.
3. **Master Classification (`iso2_irred_unitary_classification`,
   `iso2_irred_unitaryIsom_classification`, `iso2_irred_finrank_eq_one_of_finiteDimensional`):**
   Every irreducible strongly continuous unitary representation of `ISO(2)` is EITHER a unique 1D
   helicity character OR a unique continuous-spin representation (in particular ruling out all
   finite dimensions `1 < finrank ℂ K < ∞`), with concrete non-vacuity sanity checks on both
   branches.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex MeasureTheory Filter Topology Function MackeyMassless
open scoped InnerProductSpace ENNReal Topology MackeyMassless

noncomputable section

private local instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private local instance fact_two_ne_top : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩

/-! ### Section 1: Zero-Radius Case (`ρ = 0`) — 1D Helicity Classification -/

private lemma zpow_circle_eq_imp_eq {k₁ k₂ : ℤ} (h : ∀ u : Circle, (u : ℂ) ^ k₁ = (u : ℂ) ^ k₂) :
    k₁ = k₂ := by
  by_contra hne
  let d : ℤ := k₁ - k₂
  have hd : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
  let u : Circle := Circle.exp (Real.pi / (d : ℝ))
  have hu1 : (u : ℂ) ^ d = 1 := by
    dsimp only [d]; rw [zpow_sub₀ (Circle.coe_ne_zero u), h u, div_self (zpow_ne_zero _ (Circle.coe_ne_zero u))]
  have hu2 : (u : ℂ) ^ d = -1 := by
    rw [show (u : ℂ) = Complex.exp (((Real.pi / (d : ℝ) : ℝ) : ℂ) * I) from Circle.coe_exp _,
      ← Complex.exp_int_mul]
    have harg : (d : ℂ) * (((Real.pi / (d : ℝ) : ℝ) : ℂ) * I) = (Real.pi : ℂ) * I := by
      push_cast; field_simp [hd]
    rw [harg, Complex.exp_pi_mul_I]
  have h0 := hu1.symm.trans hu2; norm_num at h0

/-- When the translation PVM concentrates at `{0}`, an irreducible unitary `ISO(2)` representation
is 1-dimensional and equivalent to a unique helicity character `g ↦ (g.angle : ℂ)^k` (`k : ℤ`). -/
theorem iso2_irred_zero_radius {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (σ₀ : ISO2 →* (K →ₗᵢ[ℂ] K))
    (hcont : ∀ v : K, Continuous fun g : ISO2 => σ₀ g v)
    (hirr : IsUnitaryIrreducible σ₀)
    (h0 : (iso2TransPVM σ₀ fun v => (hcont v).comp continuous_iso2Trans_map).E {0} = 1) :
    FiniteDimensional ℂ K ∧ Module.finrank ℂ K = 1 ∧
      ∃! k : ℤ, Nonempty { W : K ≃ₗᵢ[ℂ] ℂ // ∀ g v, W (σ₀ g v) = ((g.angle : ℂ) ^ k) * W v } := by
  have : Nontrivial K := hirr.1
  have htriv : ∀ w : ℂ, ∀ v : K, σ₀ (iso2Trans w) v = v :=
    iso2_trans_trivial_of_concentrated_at_zero (iso2TransPVM σ₀ fun v => (hcont v).comp continuous_iso2Trans_map) h0
  obtain ⟨m, v₀, hv₀_norm, hv₀_rot⟩ := exists_iso2Rot_eigenvector σ₀ fun v => (hcont v).comp continuous_iso2Rot
  have hv₀_act (g : ISO2) : σ₀ g v₀ = ((g.angle : ℂ) ^ m) • v₀ := by
    conv_lhs => rw [iso2_decomp g, ← iso2_mul_apply]
    rw [hv₀_rot g.angle, map_smul, htriv g.trans v₀]
  let S : Submodule ℂ K := ℂ ∙ v₀
  have hS_inv : ∀ g : ISO2, ∀ v ∈ S, σ₀ g v ∈ S := by
    intro g v hv; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, hv₀_act g, smul_smul]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  have hS_top : S = ⊤ := (hirr.2 S (Submodule.closed_of_finiteDimensional S) hS_inv).resolve_left fun hbot => by
    have hv0 : v₀ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_span_singleton_self v₀)
    rw [hv0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
  let L : ℂ →ₗᵢ[ℂ] K :=
    { toLinearMap := { toFun := fun c => c • v₀, map_add' := fun a b => add_smul a b v₀, map_smul' := fun a b => mul_smul a b v₀ }
      norm_map' := fun c => by change ‖c • v₀‖ = ‖c‖; rw [norm_smul, hv₀_norm, mul_one] }
  have hL_surj : Function.Surjective L := fun v => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hS_top ▸ Submodule.mem_top (x := v)); exact ⟨c, hc⟩
  let W : K ≃ₗᵢ[ℂ] ℂ := (LinearIsometryEquiv.ofSurjective L hL_surj).symm
  have hW_int (g : ISO2) (v : K) : W (σ₀ g v) = ((g.angle : ℂ) ^ m) * W v := by
    apply (LinearIsometryEquiv.ofSurjective L hL_surj).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hv : v = (W v) • v₀ := ((LinearIsometryEquiv.ofSurjective L hL_surj).apply_symm_apply v).symm
    change σ₀ g v = (((g.angle : ℂ) ^ m) * W v) • v₀
    conv_lhs => rw [hv]
    rw [map_smul, hv₀_act g, smul_smul, mul_comm]
  refine ⟨W.symm.toLinearEquiv.finiteDimensional,
    by rw [W.toLinearEquiv.finrank_eq, Module.finrank_self], m, ⟨⟨W, hW_int⟩⟩, ?_⟩
  rintro k ⟨⟨W', hW'⟩⟩
  refine zpow_circle_eq_imp_eq (fun u => ?_)
  have h1 := hW' (iso2Rot u) v₀; rw [hv₀_rot u, map_smul, smul_eq_mul] at h1
  have hne : W' v₀ ≠ 0 := fun h0 => by
    have := W'.norm_map v₀; rw [h0, norm_zero, hv₀_norm] at this; norm_num at this
  exact mul_right_cancel₀ hne h1.symm

/-! ### Section 2: Irreducibility & Uniqueness of `iso2ContinuousSpinRep` -/

/-- **Irreducibility of Continuous-Spin Representations:** For every `ρ > 0` and `ε : Fin 2`,
`iso2ContinuousSpinRep ρ ε` is topologically irreducible on `ContinuousSpinFiber = L²(S¹)`. -/
theorem iso2ContinuousSpinRep_isIrreducible {ρ : ℝ} (hρ : 0 < ρ) (ε : Fin 2) :
    IsUnitaryIrreducible (iso2ContinuousSpinRep ρ ε) := by
  refine ⟨⟨⟨continuousSpinMode 0, 0, fun h => by
    have := continuousSpinMode_orthonormal.1 0; rw [h, norm_zero] at this; norm_num at this⟩⟩, fun S hScl hSinv => ?_⟩
  have : CompleteSpace S := hScl.completeSpace_coe
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  let P := S.starProjection
  have hPcomm := (starProjection_comm_unitary (iso2ContinuousSpinRep ρ ε) S).mp hSinv
  have hP_off (m n : ℤ) (hmn : m ≠ n) : ⟪continuousSpinMode m, P (continuousSpinMode n)⟫_ℂ = 0 := by
    let d : ℤ := 2 * (m - n)
    have hd : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hmn))
    let u : Circle := Circle.exp (Real.pi / (d : ℝ))
    have hu_d : (u : ℂ) ^ d = -1 := by
      rw [show (u : ℂ) = Complex.exp (((Real.pi / (d : ℝ) : ℝ) : ℂ) * I) from Circle.coe_exp _, ← Complex.exp_int_mul]
      have harg : (d : ℂ) * (((Real.pi / (d : ℝ) : ℝ) : ℂ) * I) = (Real.pi : ℂ) * I := by push_cast; field_simp [hd]
      rw [harg, Complex.exp_pi_mul_I]
    have hcomm_u : P (iso2ContinuousSpinRep ρ ε (iso2Rot u) (continuousSpinMode n)) =
        iso2ContinuousSpinRep ρ ε (iso2Rot u) (P (continuousSpinMode n)) :=
      congr_arg (fun L : ContinuousSpinFiber →L[ℂ] ContinuousSpinFiber => L (continuousSpinMode n)) (hPcomm (iso2Rot u))
    have h1 : ⟪continuousSpinMode m, P (iso2ContinuousSpinRep ρ ε (iso2Rot u) (continuousSpinMode n))⟫_ℂ =
        ((u : ℂ) ^ ((ε.1 : ℤ) - 2 * n)) * ⟪continuousSpinMode m, P (continuousSpinMode n)⟫_ℂ := by
      rw [iso2ContinuousSpinRep_rot_mode, map_smul, inner_smul_right]
    have h2 : ⟪continuousSpinMode m, iso2ContinuousSpinRep ρ ε (iso2Rot u) (P (continuousSpinMode n))⟫_ℂ =
        ((u : ℂ) ^ ((ε.1 : ℤ) - 2 * m)) * ⟪continuousSpinMode m, P (continuousSpinMode n)⟫_ℂ := by
      rw [iso2_inner_inv_left, iso2Rot_inv, iso2ContinuousSpinRep_rot_mode, inner_smul_left,
        map_zpow₀, ← Circle.coe_inv_eq_conj, inv_inv]
    have heq := h1.symm.trans ((congr_arg (fun x => ⟪continuousSpinMode m, x⟫_ℂ) hcomm_u).trans h2)
    have hne : (u : ℂ) ^ ((ε.1 : ℤ) - 2 * n) - (u : ℂ) ^ ((ε.1 : ℤ) - 2 * m) ≠ 0 := by
      intro h0
      have hdiv : (u : ℂ) ^ d = 1 := by
        have h' : (u : ℂ) ^ ((ε.1 : ℤ) - 2 * n) = (u : ℂ) ^ ((ε.1 : ℤ) - 2 * m) := sub_eq_zero.mp h0
        rw [show d = ((ε.1 : ℤ) - 2 * n) - ((ε.1 : ℤ) - 2 * m) by dsimp [d]; ring,
          zpow_sub₀ (Circle.coe_ne_zero u), h', div_self (zpow_ne_zero _ (Circle.coe_ne_zero u))]
      rw [hu_d] at hdiv; norm_num at hdiv
    exact (mul_eq_zero.mp (show ((u : ℂ) ^ ((ε.1 : ℤ) - 2 * n) - (u : ℂ) ^ ((ε.1 : ℤ) - 2 * m)) *
      ⟪continuousSpinMode m, P (continuousSpinMode n)⟫_ℂ = 0 by linear_combination heq)).resolve_left hne
  let B := @fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩
  have hP_mode (n : ℤ) : continuousSpinMode n ∈ S ∨ continuousSpinMode n ∈ Sᗮ := by
    have hv : P (continuousSpinMode n) = (B.repr (P (continuousSpinMode n)) n) • continuousSpinMode n := by
      have hs : HasSum (fun m : ℤ => B.repr (P (continuousSpinMode n)) m • B m) (B.repr (P (continuousSpinMode n)) n • B n) :=
        hasSum_single n fun m hm => by
          rw [HilbertBasis.repr_apply_apply, show B m = continuousSpinMode m from by simp [B], hP_off m n hm, zero_smul]
      simpa [B] using (HilbertBasis.hasSum_repr B (P (continuousSpinMode n))).unique hs
    set c := B.repr (P (continuousSpinMode n)) n
    have hcc : c * c = c := by
      have hid := Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S (continuousSpinMode n))
      rw [hv, map_smul, hv, smul_smul] at hid
      have h1 := congr_arg (fun x => ⟪continuousSpinMode n, x⟫_ℂ) hid
      rw [inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, continuousSpinMode_orthonormal.1 n] at h1
      simpa using h1
    rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hcc) with hc0 | hc1
    · right; rw [Submodule.mem_orthogonal]; intro u hu
      rw [← Submodule.starProjection_eq_self_iff.mpr hu, ← ContinuousLinearMap.adjoint_inner_right P,
        starProjection_selfAdj, hv, hc0, zero_smul, inner_zero_right]
    · left; rw [← Submodule.starProjection_eq_self_iff, hv, sub_eq_zero.mp hc1, one_smul]
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ n₀ : ℤ, continuousSpinMode n₀ ∈ S := by
      by_contra hnone; push Not at hnone
      have hzero_orth {y : ContinuousSpinFiber} (hy : y ∈ Sᗮ) : P y = 0 :=
        (Submodule.mem_bot ℂ).mp (Submodule.inf_orthogonal_eq_bot (K := S) ▸
          ⟨Submodule.starProjection_apply_mem S y, by simpa using Sᗮ.sub_mem hy (Submodule.sub_starProjection_mem_orthogonal (K := S) y)⟩)
      have hP0 : P = 0 := by
        have hsp : ∀ f ∈ Submodule.span ℂ (Set.range continuousSpinMode), P f = 0 := fun f hf =>
          Submodule.span_induction (by rintro _ ⟨n, rfl⟩; exact hzero_orth ((hP_mode n).resolve_left (hnone n)))
            (map_zero P) (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
            (fun c _ _ hx => by rw [map_smul, hx, smul_zero]) hf
        refine ContinuousLinearMap.ext fun f => ?_
        have hmem : f ∈ (Submodule.span ℂ (Set.range continuousSpinMode)).topologicalClosure := by
          rw [span_fourierLp_closure_eq_top (T := 2 * Real.pi) (p := 2) (by simp)]; trivial
        exact (isClosed_eq P.continuous continuous_const).closure_subset_iff.mpr hsp hmem
      apply hbot; rw [eq_bot_iff]; intro v hv
      have h1 : P v = v := Submodule.starProjection_eq_self_iff.mpr hv
      rw [hP0] at h1; exact h1.symm
    obtain ⟨n₀, hn₀⟩ := hex
    have hall (m : ℤ) : continuousSpinMode m ∈ S := by
      by_contra hm_not
      have hm_orth : continuousSpinMode m ∈ Sᗮ := (hP_mode m).resolve_left hm_not
      let fp (θ : AddCircle (2 * Real.pi)) : ℝ := ‖fourier (T := 2 * Real.pi) n₀ θ + fourier (T := 2 * Real.pi) m θ‖ ^ 2
      let fm (θ : AddCircle (2 * Real.pi)) : ℝ := ‖fourier (T := 2 * Real.pi) n₀ θ - fourier (T := 2 * Real.pi) m θ‖ ^ 2
      have hfp_c : Continuous fp := ((fourier n₀).continuous.add (fourier m).continuous).norm.pow 2
      have hfm_c : Continuous fm := ((fourier n₀).continuous.sub (fourier m).continuous).norm.pow 2
      let νp : Measure (AddCircle (2 * Real.pi)) := CircleHaar.withDensity fun θ => ENNReal.ofReal (fp θ)
      let νm : Measure (AddCircle (2 * Real.pi)) := CircleHaar.withDensity fun θ => ENNReal.ofReal (fm θ)
      have hfin_wd (g : AddCircle (2 * Real.pi) → ℝ) (hgc : Continuous g) :
          IsFiniteMeasure (CircleHaar.withDensity fun θ => ENNReal.ofReal (g θ)) := ⟨by
        obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hgc.continuousOn
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        refine (lintegral_mono fun θ => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC θ trivial))).trans_lt ?_
        simp [ENNReal.ofReal_lt_top]⟩
      have : IsFiniteMeasure νp := hfin_wd fp hfp_c; have : IsFiniteMeasure νm := hfin_wd fm hfm_c
      have hmap_eq : νp.map (circleChart ρ) = νm.map (circleChart ρ) := by
        refine measure_eq_of_complexFourier_eq fun w => ?_
        have hfour_pm (s : ℝ) (g : AddCircle (2 * Real.pi) → ℝ) (hgc : Continuous g)
            (hg : ∀ θ, g θ = ‖fourier (T := 2 * Real.pi) n₀ θ + (s : ℂ) • fourier (T := 2 * Real.pi) m θ‖ ^ 2) :
            ∫ z, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂((CircleHaar.withDensity fun θ => ENNReal.ofReal (g θ)).map (circleChart ρ)) =
              ⟪continuousSpinMode n₀ + (s : ℂ) • continuousSpinMode m,
                iso2ContinuousSpinRep ρ ε (iso2Trans w) (continuousSpinMode n₀ + (s : ℂ) • continuousSpinMode m)⟫_ℂ := by
          rw [integral_map (continuous_circleChart ρ).measurable.aemeasurable (continuous_cexp_complex w).aestronglyMeasurable,
            integral_withDensity_eq_integral_toReal_smul hgc.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
            L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [iso2ContinuousSpinOp_coeFn ρ ε (iso2Trans w) (continuousSpinMode n₀ + (s : ℂ) • continuousSpinMode m),
            Lp.coeFn_add (continuousSpinMode n₀) ((s : ℂ) • continuousSpinMode m),
            Lp.coeFn_smul (s : ℂ) (continuousSpinMode m),
            coeFn_fourierLp (T := 2 * Real.pi) 2 n₀, coeFn_fourierLp (T := 2 * Real.pi) 2 m] with θ h1 h2 h3 h4 h5
          have h1' : (iso2ContinuousSpinRep ρ ε (iso2Trans w) (continuousSpinMode n₀ + (s : ℂ) • continuousSpinMode m)) θ =
              iso2Char ρ ε (iso2Trans w) θ * (continuousSpinMode n₀ + (s : ℂ) • continuousSpinMode m) (θ + iso2AngleShift (iso2Trans w).angle) := h1
          change ((ENNReal.ofReal (g θ)).toReal : ℝ) • _ = ⟪(continuousSpinMode n₀ + (s : ℂ) • continuousSpinMode m) θ, (iso2ContinuousSpinRep ρ ε (iso2Trans w) _) θ⟫_ℂ
          rw [h1', show (iso2Trans w).angle = 1 from rfl, iso2AngleShift_one_eq, add_zero, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5,
            hg θ, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul,
            show iso2Char ρ ε (iso2Trans w) θ = Complex.exp (I * (((starRingEnd ℂ w * circleChart ρ θ).re : ℝ) : ℂ)) by
              simp only [iso2Char, iso2Trans, Circle.coe_one, one_pow, mul_one, circleChart]
              rw [show starRingEnd ℂ w * ((ρ : ℂ) * (AddCircle.toCircle θ : ℂ)) = (ρ : ℂ) * (starRingEnd ℂ w * (AddCircle.toCircle θ : ℂ)) by ring,
                Complex.re_ofReal_mul]]
          rw [show Complex.exp (I * (((starRingEnd ℂ w * circleChart ρ θ).re : ℝ) : ℂ)) *
                (fourier (T := 2 * Real.pi) n₀ θ + (s : ℂ) • fourier (T := 2 * Real.pi) m θ) =
              Complex.exp (I * (((starRingEnd ℂ w * circleChart ρ θ).re : ℝ) : ℂ)) •
                (fourier (T := 2 * Real.pi) n₀ θ + (s : ℂ) • fourier (T := 2 * Real.pi) m θ) from rfl,
            inner_smul_right, inner_self_eq_norm_sq_to_K]; simp [mul_comm]
        rw [hfour_pm 1 fp hfp_c (fun θ => by simp [fp]), hfour_pm (-1) fm hfm_c (fun θ => by simp [fm, sub_eq_add_neg])]
        have h01 : ⟪continuousSpinMode m, iso2ContinuousSpinRep ρ ε (iso2Trans w) (continuousSpinMode n₀)⟫_ℂ = 0 := by
          rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp hm_orth _ (hSinv (iso2Trans w) _ hn₀), map_zero]
        have h02 : ⟪continuousSpinMode n₀, iso2ContinuousSpinRep ρ ε (iso2Trans w) (continuousSpinMode m)⟫_ℂ = 0 := by
          rw [iso2_inner_inv_left, iso2Trans_inv]
          exact (Submodule.mem_orthogonal _ _).mp hm_orth _ (hSinv (iso2Trans (-w)) _ hn₀)
        simp only [Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul, map_add, map_neg,
          inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, h01, h02]; ring
      have hν_eq : νp = νm := by
        have h := congr_arg (Measure.map (circleChartInv ρ)) hmap_eq
        rw [Measure.map_map (measurable_circleChartInv ρ) (continuous_circleChart ρ).measurable,
          Measure.map_map (measurable_circleChartInv ρ) (continuous_circleChart ρ).measurable,
          show circleChartInv ρ ∘ circleChart ρ = id from funext (circleChartInv_circleChart hρ)] at h
        simpa using h
      let U : Set (AddCircle (2 * Real.pi)) := {θ | 2 < fp θ - fm θ}
      have hU_open : IsOpen U := isOpen_lt continuous_const (hfp_c.sub hfm_c)
      have h0U : (0 : AddCircle (2 * Real.pi)) ∈ U := by
        change 2 < fp 0 - fm 0
        have hfp0 : fp 0 = 4 := by
          dsimp [fp]; simp only [smul_zero, AddCircle.toCircle_zero, Circle.coe_one]
          norm_num
        have hfm0 : fm 0 = 0 := by
          dsimp [fm]; simp only [smul_zero, AddCircle.toCircle_zero, Circle.coe_one, sub_self, norm_zero, zero_pow two_ne_zero]
        linarith
      have hU_pos : 0 < CircleHaar.real U := by
        rw [Measure.real]; exact ENNReal.toReal_pos (hU_open.measure_pos CircleHaar ⟨0, h0U⟩).ne' (measure_ne_top CircleHaar U)
      have hint_p : Integrable fp CircleHaar := hfp_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_m : Integrable fm CircleHaar := hfm_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hreal_p : νp.real U = ∫ θ in U, fp θ ∂CircleHaar := by
        rw [Measure.real, withDensity_apply _ hU_open.measurableSet,
          ← ofReal_integral_eq_lintegral_ofReal hint_p.integrableOn (ae_of_all _ fun _ => sq_nonneg _),
          ENNReal.toReal_ofReal (setIntegral_nonneg hU_open.measurableSet fun _ _ => sq_nonneg _)]
      have hreal_m : νm.real U = ∫ θ in U, fm θ ∂CircleHaar := by
        rw [Measure.real, withDensity_apply _ hU_open.measurableSet,
          ← ofReal_integral_eq_lintegral_ofReal hint_m.integrableOn (ae_of_all _ fun _ => sq_nonneg _),
          ENNReal.toReal_ofReal (setIntegral_nonneg hU_open.measurableSet fun _ _ => sq_nonneg _)]
      have hle : ∫ θ in U, (fm θ + 2) ∂CircleHaar ≤ ∫ θ in U, fp θ ∂CircleHaar :=
        setIntegral_mono_on (hint_m.integrableOn.add (integrable_const (2 : ℝ)).integrableOn) hint_p.integrableOn
          hU_open.measurableSet fun θ hθ => by change 2 < fp θ - fm θ at hθ; linarith
      rw [integral_add hint_m.integrableOn (integrable_const (2 : ℝ)).integrableOn,
        setIntegral_const, smul_eq_mul, ← hreal_p, ← hreal_m, hν_eq] at hle
      linarith
    rw [eq_top_iff]; intro f _
    have hmem : f ∈ (Submodule.span ℂ (Set.range continuousSpinMode)).topologicalClosure := by
      rw [span_fourierLp_closure_eq_top (T := 2 * Real.pi) (p := 2) (by simp)]; trivial
    exact hScl.closure_subset_iff.mpr (Submodule.span_le.mpr (Set.range_subset_iff.mpr hall)) hmem

/-- **Uniqueness of `(ρ, ε)` for Continuous-Spin Representations:** Any unitary equivalence between
`iso2ContinuousSpinRep ρ₁ ε₁` and `iso2ContinuousSpinRep ρ₂ ε₂` (`ρ₁, ρ₂ > 0`) forces
`ρ₁ = ρ₂` and `ε₁ = ε₂`. -/
theorem iso2ContinuousSpinRep_equiv_imp_eq {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (ε₁ ε₂ : Fin 2)
    (W : ContinuousSpinFiber ≃ₗᵢ[ℂ] ContinuousSpinFiber)
    (hW : ∀ g f, W (iso2ContinuousSpinRep ρ₁ ε₁ g f) = iso2ContinuousSpinRep ρ₂ ε₂ g (W f)) :
    ρ₁ = ρ₂ ∧ ε₁ = ε₂ := by
  let f₀ := continuousSpinMode 0
  have hf₀_ne : W f₀ ≠ 0 := fun h0 => by
    have := W.norm_map f₀; rw [h0, norm_zero, continuousSpinMode_orthonormal.1 0] at this; norm_num at this
  have hε : ε₁ = ε₂ := by
    have h1 := hW (iso2Rot (-1)) f₀
    rw [iso2ContinuousSpinRep_neg_one, iso2ContinuousSpinRep_neg_one, map_smul] at h1
    have h2 : ((-1 : ℂ) ^ ε₁.1) = ((-1 : ℂ) ^ ε₂.1) := smul_left_injective ℂ hf₀_ne h1
    fin_cases ε₁ <;> fin_cases ε₂ <;> first | rfl | (norm_num at h2)
  refine ⟨?_, hε⟩
  let g := (Lp.aestronglyMeasurable (W f₀)).mk (W f₀)
  have hg_ae : W f₀ =ᵐ[CircleHaar] g := (Lp.aestronglyMeasurable _).ae_eq_mk
  have hg_int : Integrable (fun θ => ‖g θ‖ ^ 2) CircleHaar :=
    (show Integrable (fun θ => ‖(W f₀) θ‖ ^ 2) CircleHaar by
      simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) (W f₀) (W f₀)).re).congr
      (hg_ae.mono fun θ hθ => by dsimp only; rw [hθ])
  let ν₂ : Measure (AddCircle (2 * Real.pi)) := CircleHaar.withDensity fun θ => ENNReal.ofReal (‖g θ‖ ^ 2)
  have hν₂_fin : IsFiniteMeasure ν₂ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ => sq_nonneg _)]; exact ENNReal.ofReal_lt_top⟩
  have hmap : CircleHaar.map (circleChart ρ₁) = ν₂.map (circleChart ρ₂) := by
    refine measure_eq_of_complexFourier_eq fun w => ?_
    have hL : ∫ z, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂(CircleHaar.map (circleChart ρ₁)) =
        ⟪f₀, iso2ContinuousSpinRep ρ₁ ε₁ (iso2Trans w) f₀⟫_ℂ := by
      rw [integral_map (continuous_circleChart ρ₁).measurable.aemeasurable (continuous_cexp_complex w).aestronglyMeasurable, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [iso2ContinuousSpinOp_coeFn ρ₁ ε₁ (iso2Trans w) f₀, coeFn_fourierLp (T := 2 * Real.pi) 2 0] with θ h1 h2
      have h1' : (iso2ContinuousSpinRep ρ₁ ε₁ (iso2Trans w) f₀) θ = iso2Char ρ₁ ε₁ (iso2Trans w) θ * f₀ (θ + iso2AngleShift (iso2Trans w).angle) := h1
      change _ = ⟪f₀ θ, (iso2ContinuousSpinRep ρ₁ ε₁ (iso2Trans w) f₀) θ⟫_ℂ
      rw [h1', show (iso2Trans w).angle = 1 from rfl, iso2AngleShift_one_eq, add_zero, h2]
      simp only [fourier_apply, zero_smul, AddCircle.toCircle_zero, Circle.coe_one, mul_one,
        RCLike.inner_apply, map_one, iso2Char, iso2Trans, one_pow, circleChart]
      rw [show starRingEnd ℂ w * ((ρ₁ : ℂ) * (AddCircle.toCircle θ : ℂ)) = (ρ₁ : ℂ) * (starRingEnd ℂ w * (AddCircle.toCircle θ : ℂ)) by ring,
        Complex.re_ofReal_mul]
    have hR : ∫ z, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂(ν₂.map (circleChart ρ₂)) =
        ⟪W f₀, iso2ContinuousSpinRep ρ₂ ε₂ (iso2Trans w) (W f₀)⟫_ℂ := by
      have hg_m : Measurable fun θ => ENNReal.ofReal (‖g θ‖ ^ 2) :=
        (((Lp.aestronglyMeasurable _).stronglyMeasurable_mk.norm.measurable).pow_const 2).ennreal_ofReal
      rw [integral_map (continuous_circleChart ρ₂).measurable.aemeasurable (continuous_cexp_complex w).aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hg_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [iso2ContinuousSpinOp_coeFn ρ₂ ε₂ (iso2Trans w) (W f₀), hg_ae] with θ h1 h2
      have h1' : (iso2ContinuousSpinRep ρ₂ ε₂ (iso2Trans w) (W f₀)) θ = iso2Char ρ₂ ε₂ (iso2Trans w) θ * (W f₀) (θ + iso2AngleShift (iso2Trans w).angle) := h1
      change ((ENNReal.ofReal (‖g θ‖ ^ 2)).toReal : ℝ) • _ = ⟪(W f₀) θ, (iso2ContinuousSpinRep ρ₂ ε₂ (iso2Trans w) (W f₀)) θ⟫_ℂ
      rw [h1', show (iso2Trans w).angle = 1 from rfl, iso2AngleShift_one_eq, add_zero,
        ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, ← h2,
        show iso2Char ρ₂ ε₂ (iso2Trans w) θ * (W f₀) θ = iso2Char ρ₂ ε₂ (iso2Trans w) θ • (W f₀) θ from rfl,
        inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp only [iso2Char, iso2Trans, Circle.coe_one, one_pow, mul_one, circleChart, RCLike.ofReal_eq_complex_ofReal]
      rw [show starRingEnd ℂ w * ((ρ₂ : ℂ) * (AddCircle.toCircle θ : ℂ)) = (ρ₂ : ℂ) * (starRingEnd ℂ w * (AddCircle.toCircle θ : ℂ)) by ring,
        Complex.re_ofReal_mul, Complex.ofReal_pow]; ring
    rw [hL, hR, ← hW (iso2Trans w) f₀, W.inner_map_map]
  by_contra hne
  have hm := congr_arg (fun μ : Measure ℂ => μ {z : ℂ | ‖z‖ = ρ₁}) hmap
  have hS_m : MeasurableSet {z : ℂ | ‖z‖ = ρ₁} := (isClosed_eq continuous_norm continuous_const).measurableSet
  rw [Measure.map_apply (continuous_circleChart ρ₁).measurable hS_m,
    Measure.map_apply (continuous_circleChart ρ₂).measurable hS_m] at hm
  have h1 : circleChart ρ₁ ⁻¹' {z : ℂ | ‖z‖ = ρ₁} = Set.univ := Set.eq_univ_of_forall fun θ => circleChart_norm hρ₁ θ
  have h2 : circleChart ρ₂ ⁻¹' {z : ℂ | ‖z‖ = ρ₁} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun θ hθ => hne (hθ.symm.trans (circleChart_norm hρ₂ θ))
  rw [h1, h2, measure_univ, measure_empty] at hm; exact one_ne_zero hm

/-! ### Section 3: Master Classification Theorems & Concrete Non-Vacuity Sanity Checks -/

/-- **Complete Irreducible Unitary Classification of `ISO(2)` (Linear-Isometry Form):** Every
topologically irreducible strongly continuous unitary `σ₀ : ISO2 →* (K →ₗᵢ[ℂ] K)` on any complex
Hilbert space `K` is EITHER a 1D helicity character `g ↦ (g.angle : ℂ)^k` (`k : ℤ`) OR a
continuous-spin representation `iso2ContinuousSpinRep ρ ε` (`ρ > 0`, `ε : Fin 2`). -/
theorem iso2_irred_unitaryIsom_classification {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (σ₀ : ISO2 →* (K →ₗᵢ[ℂ] K))
    (hcont : ∀ v : K, Continuous fun g : ISO2 => σ₀ g v)
    (hirr : IsUnitaryIrreducible σ₀) :
    (FiniteDimensional ℂ K ∧ Module.finrank ℂ K = 1 ∧
      ∃! k : ℤ, Nonempty { W : K ≃ₗᵢ[ℂ] ℂ // ∀ g v, W (σ₀ g v) = ((g.angle : ℂ) ^ k) * W v }) ∨
    (¬ FiniteDimensional ℂ K ∧
      ∃! p : {ρ : ℝ // 0 < ρ} × Fin 2,
        Nonempty { W : K ≃ₗᵢ[ℂ] ContinuousSpinFiber // ∀ g v, W (σ₀ g v) = iso2ContinuousSpinRep p.1.1 p.2 g (W v) }) := by
  obtain ⟨ρ, ⟨hρ_nn, hρ1⟩, _⟩ := iso2TransPVM_unique_radius σ₀ (fun v => (hcont v).comp continuous_iso2Trans_map) hirr
  rcases eq_or_lt_of_le hρ_nn with rfl | hρ_pos
  · left
    have h0 : (iso2TransPVM σ₀ fun v => (hcont v).comp continuous_iso2Trans_map).E {0} = 1 := by
      simpa [show {z : ℂ | ‖z‖ = 0} = {0} from Set.ext fun z => norm_eq_zero] using hρ1
    exact iso2_irred_zero_radius σ₀ hcont hirr h0
  · right
    obtain ⟨ε, ⟨⟨W, hW⟩⟩⟩ := iso2_irred_pos_radius σ₀ hcont hirr hρ_pos hρ1
    refine ⟨fun hfin => ?_, ⟨⟨ρ, hρ_pos⟩, ε⟩, ⟨⟨W, hW⟩⟩, ?_⟩
    · have : FiniteDimensional ℂ ContinuousSpinFiber := W.toLinearEquiv.finiteDimensional
      have hbot := iso2ContinuousSpinRep_no_finite_dim_invariant hρ_pos ε ⊤ (fun _ _ _ => trivial)
      have h0 : continuousSpinMode 0 = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_top)
      have hn := continuousSpinMode_orthonormal.1 0; rw [h0, norm_zero] at hn; norm_num at hn
    · rintro ⟨⟨ρ', hρ'_pos⟩, ε'⟩ ⟨⟨W', hW'⟩⟩
      obtain ⟨hρ_eq, hε_eq⟩ := iso2ContinuousSpinRep_equiv_imp_eq hρ'_pos hρ_pos ε' ε (W'.symm.trans W) fun g f => by
        change W (W'.symm (iso2ContinuousSpinRep ρ' ε' g f)) = iso2ContinuousSpinRep ρ ε g (W (W'.symm f))
        rw [← hW g (W'.symm f)]; congr 1; apply W'.injective
        rw [W'.apply_symm_apply, hW' g (W'.symm f), W'.apply_symm_apply]
      exact Prod.ext (Subtype.ext hρ_eq) hε_eq

/-- **Complete Irreducible Unitary Classification of `ISO(2)` (`K ≃ₗᵢ[ℂ] K` Form):** Classifies
every strongly continuous topologically irreducible unitary representation `σ₀ : ISO2 →* (K ≃ₗᵢ[ℂ] K)`
on any complex Hilbert space `K` into EITHER a unique 1D helicity character `g ↦ (g.angle : ℂ)^k`
OR a unique continuous-spin representation `iso2ContinuousSpinRep ρ ε` (`ρ > 0`, `ε : Fin 2`). -/
theorem iso2_irred_unitary_classification {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (σ₀ : ISO2 →* (K ≃ₗᵢ[ℂ] K))
    (hcont : ∀ v : K, Continuous fun g : ISO2 => σ₀ g v)
    (hirr : Nontrivial K ∧ ∀ (S : Submodule ℂ K), IsClosed (S : Set K) → (∀ g : ISO2, ∀ v ∈ S, σ₀ g v ∈ S) → S = ⊥ ∨ S = ⊤) :
    (FiniteDimensional ℂ K ∧ Module.finrank ℂ K = 1 ∧
      ∃! k : ℤ, Nonempty { W : K ≃ₗᵢ[ℂ] ℂ // ∀ g v, W (σ₀ g v) = ((g.angle : ℂ) ^ k) * W v }) ∨
    (¬ FiniteDimensional ℂ K ∧
      ∃! p : {ρ : ℝ // 0 < ρ} × Fin 2,
        Nonempty { W : K ≃ₗᵢ[ℂ] ContinuousSpinFiber // ∀ g v, W (σ₀ g v) = iso2ContinuousSpinRep p.1.1 p.2 g (W v) }) :=
  iso2_irred_unitaryIsom_classification
    { toFun := fun g => (σ₀ g).toLinearIsometry, map_one' := by ext v; simp [map_one], map_mul' := fun _ _ => by ext v; simp }
    hcont hirr

/-- Corollary: no irreducible strongly continuous unitary `ISO(2)` representation has finite
dimension `> 1`. -/
theorem iso2_irred_finrank_eq_one_of_finiteDimensional {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    (σ₀ : ISO2 →* (K ≃ₗᵢ[ℂ] K)) (hcont : ∀ v : K, Continuous fun g : ISO2 => σ₀ g v)
    (hirr : Nontrivial K ∧ ∀ (S : Submodule ℂ K), IsClosed (S : Set K) → (∀ g : ISO2, ∀ v ∈ S, σ₀ g v ∈ S) → S = ⊥ ∨ S = ⊤) :
    Module.finrank ℂ K = 1 :=
  (iso2_irred_unitary_classification σ₀ hcont hirr).elim (fun h => h.2.1) (fun h => absurd ‹FiniteDimensional ℂ K› h.1)

/-- The 1D helicity character `g ↦ (g.angle : ℂ)^k` as a unitary `ISO(2)` representation on `ℂ`. -/
def iso2HelicityRep (k : ℤ) : ISO2 →* (ℂ ≃ₗᵢ[ℂ] ℂ) where
  toFun g :=
    { toLinearEquiv :=
        { toFun := fun z => ((g.angle : ℂ) ^ k) * z
          invFun := fun z => ((g.angle : ℂ) ^ (-k)) * z
          map_add' := fun a b => mul_add _ a b
          map_smul' := fun c z => by simp [mul_left_comm]
          left_inv := fun z => by dsimp only; rw [← mul_assoc, ← zpow_add₀ (Circle.coe_ne_zero g.angle), neg_add_cancel, zpow_zero, one_mul]
          right_inv := fun z => by dsimp only; rw [← mul_assoc, ← zpow_add₀ (Circle.coe_ne_zero g.angle), add_neg_cancel, zpow_zero, one_mul] }
      norm_map' := fun z => by change ‖((g.angle : ℂ) ^ k) * z‖ = ‖z‖; rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul] }
  map_one' := LinearIsometryEquiv.ext fun z => by change ((1 : Circle) : ℂ) ^ k * z = z; simp
  map_mul' g₁ g₂ := LinearIsometryEquiv.ext fun z => by
    change (((g₁.angle * g₂.angle : Circle) : ℂ) ^ k) * z = ((g₁.angle : ℂ) ^ k) * (((g₂.angle : ℂ) ^ k) * z)
    rw [Circle.coe_mul, mul_zpow, mul_assoc]

/-- Non-vacuity check (helicity branch): `iso2_irred_unitary_classification` recovers every 1D
helicity representation `iso2HelicityRep k` (`k : ℤ`). -/
theorem iso2_irred_unitary_classification_sanity_helicity (k : ℤ) :
    (FiniteDimensional ℂ ℂ ∧ Module.finrank ℂ ℂ = 1 ∧
      ∃! m : ℤ, Nonempty { W : ℂ ≃ₗᵢ[ℂ] ℂ // ∀ g v, W (iso2HelicityRep k g v) = ((g.angle : ℂ) ^ m) * W v }) ∨
    (¬ FiniteDimensional ℂ ℂ ∧
      ∃! p : {ρ : ℝ // 0 < ρ} × Fin 2,
        Nonempty { W : ℂ ≃ₗᵢ[ℂ] ContinuousSpinFiber // ∀ g v, W (iso2HelicityRep k g v) = iso2ContinuousSpinRep p.1.1 p.2 g (W v) }) :=
  iso2_irred_unitary_classification (iso2HelicityRep k)
    (fun v => ((continuous_subtype_val.comp continuous_iso2_angle).zpow₀ k fun g => Or.inl (Circle.coe_ne_zero g.angle)).mul continuous_const)
    ⟨inferInstance, fun S _ _ => by
      by_cases h : S = ⊥
      · exact Or.inl h
      · right; obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
        rw [eq_top_iff]; intro w _
        have hmul : (w / z) • z = w := by simp [smul_eq_mul, div_mul_cancel₀ w hz0]
        exact hmul ▸ S.smul_mem (w / z) hz⟩

/-- Non-vacuity check (continuous-spin branch): `iso2_irred_unitaryIsom_classification` recovers
`iso2ContinuousSpinRep ρ ε` for every `ρ > 0` and `ε : Fin 2` (in particular `ρ = 1, ε = 0, 1`). -/
theorem iso2_irred_unitary_classification_sanity_continuousSpin {ρ : ℝ} (hρ : 0 < ρ) (ε : Fin 2) :
    (FiniteDimensional ℂ ContinuousSpinFiber ∧ Module.finrank ℂ ContinuousSpinFiber = 1 ∧
      ∃! k : ℤ, Nonempty { W : ContinuousSpinFiber ≃ₗᵢ[ℂ] ℂ // ∀ g v, W (iso2ContinuousSpinRep ρ ε g v) = ((g.angle : ℂ) ^ k) * W v }) ∨
    (¬ FiniteDimensional ℂ ContinuousSpinFiber ∧
      ∃! p : {r : ℝ // 0 < r} × Fin 2,
        Nonempty { W : ContinuousSpinFiber ≃ₗᵢ[ℂ] ContinuousSpinFiber // ∀ g v, W (iso2ContinuousSpinRep ρ ε g v) = iso2ContinuousSpinRep p.1.1 p.2 g (W v) }) :=
  iso2_irred_unitaryIsom_classification (iso2ContinuousSpinRep ρ ε)
    (iso2ContinuousSpinRep_continuous ρ ε) (iso2ContinuousSpinRep_isIrreducible hρ ε)

end
end EverythingIsALie.Spacetime.Wigner