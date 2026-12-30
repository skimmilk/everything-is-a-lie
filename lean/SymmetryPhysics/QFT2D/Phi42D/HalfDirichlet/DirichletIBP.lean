/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletHalfMeasure

/-!
# Dirichlet Sine-Basis Orthonormality, `L²` Rescaling, and Integration by Parts

Establishes the spectral identities for the 2D Dirichlet sine basis `sin2D` on `unitSquare = [0, 1]²`
and smooth test functions `f : TestFnR2` supported strictly inside `(-L/2, L/2)²`:

1. **Orthonormality and Linear Smeared Field Expansion (`integral_unitSquare_sin2D_mul`,
   `dirWick_one_eq_sum`):** proves exact `L²([0, 1]²)` orthonormality of `{sin2D n : 1 ≤ n₁, n₂}`
   and `dirWick m K 1 g ω = ∑ k ∈ posBox2D K, 2 * ω k * dirCoeff g k`.
2. **Exact `L²` Rescaling and Massive-Laplacian IBP (`integral_dirPullback_mul_eq_l2Inner`,
   `dirCoeff_dirPullback_massiveLap`, `dirCoeff_dirPullback_massiveLap_gffEig`):** proves
   `4 * L² * dirCoeff (dirPullback 0 (0, 0) L (f.massiveLap m)) k = gffEig (2 * (L * m)) k * dirCoeff (dirPullback 0 (0, 0) L f) k`
   and `L² ∫_{[0,1]²} dirPullback f * dirPullback g = ⟨f, g⟩_{L²(ℝ²)}`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Dirichlet Sine Coefficients, Partial Sums, and Orthonormality -/

/-- Dirichlet sine-basis coefficient `∫_{[0,1]²} g(x) sin2D(k₁, k₂)(x) dx`. -/
def dirCoeff (g : ℝ × ℝ → ℝ) (k : ℤ × ℤ) : ℝ :=
  ∫ x in unitSquare, g x * sin2D (k.1.toNat, k.2.toNat) x

/-- Dirichlet sine-basis partial sum over `posBox2D K = [1, K]²`. -/
def dirPartialSum (K : ℕ) (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ k ∈ posBox2D K, dirCoeff g k * sin2D (k.1.toNat, k.2.toNat) x

private lemma intervalIntegral_cos_pi_mul_zero {c : ℤ} (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * (c : ℝ) * t) = 0 := by
  have hpi : Real.pi * (c : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hc)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => Real.sin (Real.pi * (c : ℝ) * s) / (Real.pi * (c : ℝ)))
        (Real.cos (Real.pi * (c : ℝ) * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => Real.pi * (c : ℝ) * s) (Real.pi * (c : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi * (c : ℝ))
    exact (h1.sin.div_const (Real.pi * (c : ℝ))).congr_deriv (by field_simp [hpi])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  have h1 : Real.sin (Real.pi * (c : ℝ)) = 0 := by
    rw [mul_comm]; exact Real.sin_int_mul_pi c
  simp [h1]

private lemma integral_sin1D_mul_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∫ t in (0 : ℝ)..1, sin1D n t * sin1D m t = if n = m then 1 else 0 := by
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hpt : ∀ t : ℝ, sin1D n t * sin1D m t =
      Real.cos (Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) -
        Real.cos (Real.pi * (((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * t) := fun t => by
    simp only [sin1D, hn0, hm0, ↓reduceIte, Int.cast_sub, Int.cast_add, Int.cast_natCast]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsub : Real.pi * ((n : ℝ) - (m : ℝ)) * t = Real.pi * (n : ℝ) * t - Real.pi * (m : ℝ) * t := by ring
    have hadd : Real.pi * ((n : ℝ) + (m : ℝ)) * t = Real.pi * (n : ℝ) * t + Real.pi * (m : ℝ) * t := by ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    calc Real.sqrt 2 * Real.sin (Real.pi * (n : ℝ) * t) * (Real.sqrt 2 * Real.sin (Real.pi * (m : ℝ) * t))
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.sin (Real.pi * (n : ℝ) * t) * Real.sin (Real.pi * (m : ℝ) * t)) := by ring
      _ = _ := by rw [hsq2]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    intervalIntegral_cos_pi_mul_zero (by omega : (n : ℤ) + (m : ℤ) ≠ 0), sub_zero]
  by_cases hnm : n = m
  · subst hnm; simp
  · rw [if_neg hnm]; exact intervalIntegral_cos_pi_mul_zero (by omega)

theorem integral_unitSquare_sin2D_mul {j k : ℕ × ℕ}
    (hj₁ : 1 ≤ j.1) (hj₂ : 1 ≤ j.2) (hk₁ : 1 ≤ k.1) (hk₂ : 1 ≤ k.2) :
    ∫ x in unitSquare, sin2D j x * sin2D k x = if j = k then 1 else 0 := by
  have hint : IntegrableOn (fun x : ℝ × ℝ => sin2D j x * sin2D k x) unitSquare volume :=
    ((continuous_sin2D j).mul (continuous_sin2D k)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [integral_unitSquare_eq hint]
  have hfac : ∀ x₁ : ℝ, ∫ x₂ in (0 : ℝ)..1, sin2D j (x₁, x₂) * sin2D k (x₁, x₂) =
      (sin1D j.1 x₁ * sin1D k.1 x₁) * ∫ x₂ in (0 : ℝ)..1, sin1D j.2 x₂ * sin1D k.2 x₂ := fun x₁ => by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x₂ _ => by unfold sin2D; ring
  simp_rw [hfac, intervalIntegral.integral_mul_const, integral_sin1D_mul_pos hj₁ hk₁, integral_sin1D_mul_pos hj₂ hk₂]
  by_cases h1 : j.1 = k.1 <;> by_cases h2 : j.2 = k.2
  · have hjk : j = k := Prod.ext h1 h2; simp [hjk]
  · have hjk : j ≠ k := fun h => h2 (congrArg Prod.snd h); simp [h2, hjk]
  · have hjk : j ≠ k := fun h => h1 (congrArg Prod.fst h); simp [h1, hjk]
  · have hjk : j ≠ k := fun h => h1 (congrArg Prod.fst h); simp [h1, hjk]

theorem dirWick_one_eq_sum (m : ℝ) (K : ℕ) {g : ℝ × ℝ → ℝ}
    (hg_meas : Measurable g) (hg_int : IntegrableOn g unitSquare volume) (ω : GFFSample) :
    dirWick m K 1 g ω = ∑ k ∈ posBox2D K, 2 * ω k * dirCoeff g k := by
  unfold dirWick phiDir linMode dirCoeff
  simp_rw [wickPoly_one, Finset.sum_mul]
  rw [integral_finsetSum (μ := volume.restrict unitSquare) (posBox2D K)
    (f := fun k x => 2 * sin2D (k.1.toNat, k.2.toNat) x * ω k * g x) fun k _ =>
      (hg_int.norm.const_mul (4 * |ω k|)).mono'
        ((((continuous_const.mul (continuous_sin2D _)).mul continuous_const).measurable).mul hg_meas).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs]
          have h2 : |sin2D (k.1.toNat, k.2.toNat) x| ≤ 2 := abs_sin2D_le _ x
          have hnn : 0 ≤ |ω k| * |g x| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
          nlinarith)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrew : (fun x => 2 * sin2D (k.1.toNat, k.2.toNat) x * ω k * g x) =
      fun x => (2 * ω k) * (g x * sin2D (k.1.toNat, k.2.toNat) x) := funext fun x => by ring
  rw [hrew, integral_const_mul]

/-! ### 2. Exact `L²` Rescaling and Dirichlet Integration by Parts for `massiveLap` -/

theorem integral_dirPullback_mul_eq_l2Inner {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    (f g : TestFnR2) (hf : f.SupportedIn R) (_hg : g.SupportedIn R) :
    L ^ 2 * ∫ y in unitSquare, dirPullback 0 (0, 0) L f y * dirPullback 0 (0, 0) L g y =
      TestFnR2.l2Inner f g := by
  have hint_fg : IntegrableOn (fun y => dirPullback 0 (0, 0) L f y * dirPullback 0 (0, 0) L g y) unitSquare volume :=
    ((continuous_dirPullback 0 (0, 0) L f).mul (continuous_dirPullback 0 (0, 0) L g)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [integral_unitSquare_eq hint_fg]
  have h1d : ∀ (φ : ℝ → ℝ),
      L * ∫ t in (0 : ℝ)..1, φ (L * (t - 1 / 2)) = ∫ s in (-L / 2)..(L / 2), φ s := fun φ => by
    have hcomp := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1) (c := L) (d := L / 2)
      (f := φ) hL.ne'
    have hpt : (fun t => φ (L * (t - 1 / 2))) = fun t => φ (L * t - L / 2) := funext fun t => by ring_nf
    rw [hpt, hcomp, show L * 0 - L / 2 = -L / 2 by ring, show L * 1 - L / 2 = L / 2 by ring,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  have hbox : L ^ 2 * ∫ y₁ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1,
        dirPullback 0 (0, 0) L f (y₁, y₂) * dirPullback 0 (0, 0) L g (y₁, y₂) =
      ∫ x₁ in (-L / 2)..(L / 2), ∫ x₂ in (-L / 2)..(L / 2), f.toFun (x₁, x₂) * g.toFun (x₁, x₂) := by
    have hrew : ∀ y₁ y₂ : ℝ, dirPullback 0 (0, 0) L f (y₁, y₂) * dirPullback 0 (0, 0) L g (y₁, y₂) =
        f.toFun (L * (y₁ - 1 / 2), L * (y₂ - 1 / 2)) * g.toFun (L * (y₁ - 1 / 2), L * (y₂ - 1 / 2)) :=
      fun y₁ y₂ => by unfold dirPullback unitToDirSquare euclidIsom; simp [rot2D_zero]
    simp_rw [hrew]
    calc L ^ 2 * ∫ y₁ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1,
          f.toFun (L * (y₁ - 1 / 2), L * (y₂ - 1 / 2)) * g.toFun (L * (y₁ - 1 / 2), L * (y₂ - 1 / 2))
        = L * ∫ y₁ in (0 : ℝ)..1, (L * ∫ y₂ in (0 : ℝ)..1,
            f.toFun (L * (y₁ - 1 / 2), L * (y₂ - 1 / 2)) * g.toFun (L * (y₁ - 1 / 2), L * (y₂ - 1 / 2))) := by
          rw [intervalIntegral.integral_const_mul, ← mul_assoc, sq]
      _ = L * ∫ y₁ in (0 : ℝ)..1, ∫ x₂ in (-L / 2)..(L / 2),
            f.toFun (L * (y₁ - 1 / 2), x₂) * g.toFun (L * (y₁ - 1 / 2), x₂) := by
          congr 1; refine intervalIntegral.integral_congr fun y₁ _ => ?_
          exact h1d (fun s => f.toFun (L * (y₁ - 1 / 2), s) * g.toFun (L * (y₁ - 1 / 2), s))
      _ = _ := h1d (fun s => ∫ x₂ in (-L / 2)..(L / 2), f.toFun (s, x₂) * g.toFun (s, x₂))
  rw [hbox]
  have hprod_int : Integrable (fun x : ℝ × ℝ => f.toFun x * g.toFun x) volume :=
    (f.integrable.norm.const_mul g.supNorm).mono' (f.continuous.mul g.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (g.abs_le_supNorm x) (abs_nonneg _))
  have hbox_eq : ∫ x₁ in (-L / 2)..(L / 2), ∫ x₂ in (-L / 2)..(L / 2), f.toFun (x₁, x₂) * g.toFun (x₁, x₂) =
      ∫ x in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2), f.toFun x * g.toFun x := by
    have hle : -L / 2 ≤ L / 2 := by linarith
    simp_rw [intervalIntegral.integral_of_le hle]
    have hint_p : Integrable (fun x : ℝ × ℝ => f.toFun x * g.toFun x)
        ((volume.restrict (Set.Ioc (-L / 2) (L / 2))).prod (volume.restrict (Set.Ioc (-L / 2) (L / 2)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hprod_int.integrableOn
    rw [← integral_prod _ hint_p, Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [hbox_eq]
  unfold TestFnR2.l2Inner
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have hout : x.1 < -(R : ℝ) ∨ (R : ℝ) ≤ x.1 ∨ x.2 < -(R : ℝ) ∨ (R : ℝ) ≤ x.2 := by
    have hnot : ¬((-L / 2 < x.1 ∧ x.1 ≤ L / 2) ∧ (-L / 2 < x.2 ∧ x.2 ≤ L / 2)) := fun h => hx ⟨h.1, h.2⟩
    by_contra hall; push Not at hall
    exact hnot ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hf x hout, zero_mul]

private lemma intervalIntegral_ibp_twice_dir {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (hu'0 : deriv u 0 = 0) (hu'1 : deriv u 1 = 0) :
    ∫ t in (0 : ℝ)..1, deriv (deriv u) t * v t = ∫ t in (0 : ℝ)..1, u t * deriv (deriv v) t := by
  have hu1_cd : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hv1_cd : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hu'_cd : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) u by norm_num; exact hu)).2.2
  have hv'_cd : ContDiff ℝ 1 (deriv v) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) v by norm_num; exact hv)).2.2
  have h1 : ∫ t in (0 : ℝ)..1, deriv (deriv u) t * v t = -(∫ t in (0 : ℝ)..1, deriv u t * deriv v t) := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := v) (u' := deriv v) (v := deriv u) (v' := deriv (deriv u))
      (fun t _ => (hv1_cd.differentiable (by norm_num) t).hasDerivAt)
      (fun t _ => (hu'_cd.differentiable (by norm_num) t).hasDerivAt)
      (hv'_cd.continuous.intervalIntegrable 0 1)
      ((hu'_cd.continuous_deriv (by norm_num)).intervalIntegrable 0 1)
    rw [hu'0, hu'1, mul_zero, mul_zero, sub_self, zero_sub] at hibp
    simpa only [mul_comm] using hibp
  have h2 : ∫ t in (0 : ℝ)..1, deriv u t * deriv v t = -(∫ t in (0 : ℝ)..1, u t * deriv (deriv v) t) := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := u) (u' := deriv u) (v := deriv v) (v' := deriv (deriv v))
      (fun t _ => (hu1_cd.differentiable (by norm_num) t).hasDerivAt)
      (fun t _ => (hv'_cd.differentiable (by norm_num) t).hasDerivAt)
      (hu'_cd.continuous.intervalIntegrable 0 1)
      ((hv'_cd.continuous_deriv (by norm_num)).intervalIntegrable 0 1)
    rw [hu0, hu1, zero_mul, zero_mul, sub_self, zero_sub] at hibp; linarith
  rw [h1, h2, neg_neg]

private lemma deriv2_sin1D (n : ℕ) (t : ℝ) :
    deriv (deriv (sin1D n)) t = -((Real.pi * (n : ℝ)) ^ 2) * sin1D n t := by
  by_cases hn : n = 0
  · subst hn
    have h0 : sin1D 0 = fun _ => 0 := funext fun _ => by simp [sin1D]
    rw [h0]; simp
  · have hfn : sin1D n = fun s => Real.sqrt 2 * Real.sin ((Real.pi * (n : ℝ)) * s) := funext fun s => by
      simp [sin1D, hn]
    rw [hfn]
    have hd1 : deriv (fun s => Real.sqrt 2 * Real.sin ((Real.pi * (n : ℝ)) * s)) =
        fun u => (Real.sqrt 2 * (Real.pi * (n : ℝ))) * Real.cos ((Real.pi * (n : ℝ)) * u) := funext fun u => by
      have h := (((hasDerivAt_id u).const_mul (Real.pi * (n : ℝ))).sin.const_mul (Real.sqrt 2)).deriv
      dsimp only [id_eq] at h; rw [h]; ring
    rw [hd1]
    have h2 := (((hasDerivAt_id t).const_mul (Real.pi * (n : ℝ))).cos.const_mul (Real.sqrt 2 * (Real.pi * (n : ℝ)))).deriv
    dsimp only [id_eq] at h2; rw [h2]; ring

/-- Exact Dirichlet sine-basis integration by parts for the massive Laplacian `-Δ + m²`. -/
theorem dirCoeff_dirPullback_massiveLap {L : ℝ} (_hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    (m : ℝ) (f : TestFnR2) (hf : f.SupportedIn R) (k : ℤ × ℤ) :
    L ^ 2 * dirCoeff (dirPullback 0 (0, 0) L (f.massiveLap m)) k =
      dirEig (L * m) (k.1.toNat, k.2.toNat) * dirCoeff (dirPullback 0 (0, 0) L f) k := by
  have hfp1_supp : f.partial1.SupportedIn R := TestFnR2.dirDeriv_supportedIn (1, 0) hf
  have hfp2_supp : f.partial2.SupportedIn R := TestFnR2.dirDeriv_supportedIn (0, 1) hf
  let n : ℕ × ℕ := (k.1.toNat, k.2.toNat)
  let F : ℝ × ℝ → ℝ := fun y => f.toFun (L * (y.1 - 1 / 2), L * (y.2 - 1 / 2))
  let F11 : ℝ × ℝ → ℝ := fun y => L ^ 2 * f.partial1.partial1.toFun (L * (y.1 - 1 / 2), L * (y.2 - 1 / 2))
  let F22 : ℝ × ℝ → ℝ := fun y => L ^ 2 * f.partial2.partial2.toFun (L * (y.1 - 1 / 2), L * (y.2 - 1 / 2))
  have hpb : ∀ g : TestFnR2, ∀ y : ℝ × ℝ, dirPullback 0 (0, 0) L g y = g.toFun (L * (y.1 - 1 / 2), L * (y.2 - 1 / 2)) :=
    fun g y => by unfold dirPullback unitToDirSquare euclidIsom; simp [rot2D_zero]
  have hF_d1 : ∀ y : ℝ × ℝ, deriv (fun t => F (t, y.2)) y.1 =
      L * f.partial1.toFun (L * (y.1 - 1 / 2), L * (y.2 - 1 / 2)) := fun y => by
    have h1 := f.hasDerivAt_fst (L * (y.1 - 1 / 2), L * (y.2 - 1 / 2))
    have h2 : HasDerivAt (fun t : ℝ => L * (t - 1 / 2)) L y.1 := by
      simpa using ((hasDerivAt_id y.1).sub_const (1 / 2 : ℝ)).const_mul L
    have h3 := (h1.comp y.1 h2).deriv
    change deriv (fun t => f.toFun (L * (t - 1 / 2), L * (y.2 - 1 / 2))) y.1 = _ at h3 ⊢; linarith
  have hF_d11 : ∀ y : ℝ × ℝ, deriv (deriv (fun t => F (t, y.2))) y.1 = F11 y := fun y => by
    rw [show deriv (fun t => F (t, y.2)) = fun t => L * f.partial1.toFun (L * (t - 1 / 2), L * (y.2 - 1 / 2)) from
      funext fun t => hF_d1 (t, y.2)]
    have h1 := f.partial1.hasDerivAt_fst (L * (y.1 - 1 / 2), L * (y.2 - 1 / 2))
    have h2 : HasDerivAt (fun t : ℝ => L * (t - 1 / 2)) L y.1 := by
      simpa using ((hasDerivAt_id y.1).sub_const (1 / 2 : ℝ)).const_mul L
    have h3 := ((h1.comp y.1 h2).const_mul L).deriv
    change deriv (fun t => L * f.partial1.toFun (L * (t - 1 / 2), L * (y.2 - 1 / 2))) y.1 = _ at h3
    dsimp only [F11]; linarith
  have hF_d2 : ∀ y : ℝ × ℝ, deriv (fun t => F (y.1, t)) y.2 =
      L * f.partial2.toFun (L * (y.1 - 1 / 2), L * (y.2 - 1 / 2)) := fun y => by
    have h1 := f.hasDerivAt_snd (L * (y.1 - 1 / 2), L * (y.2 - 1 / 2))
    have h2 : HasDerivAt (fun t : ℝ => L * (t - 1 / 2)) L y.2 := by
      simpa using ((hasDerivAt_id y.2).sub_const (1 / 2 : ℝ)).const_mul L
    have h3 := (h1.comp y.2 h2).deriv
    change deriv (fun t => f.toFun (L * (y.1 - 1 / 2), L * (t - 1 / 2))) y.2 = _ at h3 ⊢; linarith
  have hF_d22 : ∀ y : ℝ × ℝ, deriv (deriv (fun t => F (y.1, t))) y.2 = F22 y := fun y => by
    rw [show deriv (fun t => F (y.1, t)) = fun t => L * f.partial2.toFun (L * (y.1 - 1 / 2), L * (t - 1 / 2)) from
      funext fun t => hF_d2 (y.1, t)]
    have h1 := f.partial2.hasDerivAt_snd (L * (y.1 - 1 / 2), L * (y.2 - 1 / 2))
    have h2 : HasDerivAt (fun t : ℝ => L * (t - 1 / 2)) L y.2 := by
      simpa using ((hasDerivAt_id y.2).sub_const (1 / 2 : ℝ)).const_mul L
    have h3 := ((h1.comp y.2 h2).const_mul L).deriv
    change deriv (fun t => L * f.partial2.toFun (L * (y.1 - 1 / 2), L * (t - 1 / 2))) y.2 = _ at h3
    dsimp only [F22]; linarith
  have hcd_s1 : ∀ r : ℕ, ContDiff ℝ 2 (sin1D r) := fun r => by unfold sin1D; split_ifs <;> fun_prop
  have hF_cd1 : ∀ y₂ : ℝ, ContDiff ℝ 2 (fun t => F (t, y₂)) := fun y₂ =>
    (f.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp (by fun_prop)
  have hF_cd2 : ∀ y₁ : ℝ, ContDiff ℝ 2 (fun t => F (y₁, t)) := fun y₁ =>
    (f.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp (by fun_prop)
  have hiF : IntegrableOn (fun y => F y * sin2D n y) unitSquare volume :=
    ((f.continuous.comp (by fun_prop)).mul (continuous_sin2D n)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hiF11 : IntegrableOn (fun y => F11 y * sin2D n y) unitSquare volume :=
    ((continuous_const.mul (f.partial1.partial1.continuous.comp (by fun_prop))).mul
      (continuous_sin2D n)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hiF22 : IntegrableOn (fun y => F22 y * sin2D n y) unitSquare volume :=
    ((continuous_const.mul (f.partial2.partial2.continuous.comp (by fun_prop))).mul
      (continuous_sin2D n)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hibp1 : ∫ y in unitSquare, F11 y * sin2D n y = -((Real.pi * (n.1 : ℝ)) ^ 2) * ∫ y in unitSquare, F y * sin2D n y := by
    have hswap : ∀ g : ℝ × ℝ → ℝ, IntegrableOn g unitSquare volume →
        ∫ y in unitSquare, g y = ∫ y₂ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, g (y₁, y₂) := fun g hg => by
      have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (volume.restrict unitSquare) (volume.restrict unitSquare) := by
        rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact Measure.measurePreserving_swap
      rw [← hmp.integral_comp' (f := MeasurableEquiv.prodComm) g]
      exact integral_unitSquare_eq ((hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hg)
    rw [← integral_const_mul, hswap _ hiF11, hswap _ (hiF.const_mul _)]
    refine intervalIntegral.integral_congr fun y₂ _ => ?_
    have h1 := intervalIntegral_ibp_twice_dir (hF_cd1 y₂) (hcd_s1 n.1)
      (hf _ (Or.inl (by dsimp; linarith))) (hf _ (Or.inr (Or.inl (by dsimp; linarith))))
      (by rw [hF_d1 (0, y₂), hfp1_supp _ (Or.inl (by dsimp; linarith)), mul_zero])
      (by rw [hF_d1 (1, y₂), hfp1_supp _ (Or.inr (Or.inl (by dsimp; linarith))), mul_zero])
    calc ∫ y₁ in (0 : ℝ)..1, F11 (y₁, y₂) * sin2D n (y₁, y₂)
        = (∫ y₁ in (0 : ℝ)..1, deriv (deriv (fun t => F (t, y₂))) y₁ * sin1D n.1 y₁) * sin1D n.2 y₂ := by
          rw [← intervalIntegral.integral_mul_const]
          exact intervalIntegral.integral_congr fun y₁ _ => by rw [hF_d11 (y₁, y₂)]; unfold sin2D; ring
      _ = (∫ y₁ in (0 : ℝ)..1, F (y₁, y₂) * deriv (deriv (sin1D n.1)) y₁) * sin1D n.2 y₂ := by rw [h1]
      _ = ∫ y₁ in (0 : ℝ)..1, -((Real.pi * (n.1 : ℝ)) ^ 2) * (F (y₁, y₂) * sin2D n (y₁, y₂)) := by
          rw [← intervalIntegral.integral_mul_const]
          exact intervalIntegral.integral_congr fun y₁ _ => by rw [deriv2_sin1D]; unfold sin2D; ring
  have hibp2 : ∫ y in unitSquare, F22 y * sin2D n y = -((Real.pi * (n.2 : ℝ)) ^ 2) * ∫ y in unitSquare, F y * sin2D n y := by
    rw [← integral_const_mul, integral_unitSquare_eq hiF22, integral_unitSquare_eq (hiF.const_mul _)]
    refine intervalIntegral.integral_congr fun y₁ _ => ?_
    have h1 := intervalIntegral_ibp_twice_dir (hF_cd2 y₁) (hcd_s1 n.2)
      (hf _ (Or.inr (Or.inr (Or.inl (by dsimp; linarith))))) (hf _ (Or.inr (Or.inr (Or.inr (by dsimp; linarith)))))
      (by rw [hF_d2 (y₁, 0), hfp2_supp _ (Or.inr (Or.inr (Or.inl (by dsimp; linarith)))), mul_zero])
      (by rw [hF_d2 (y₁, 1), hfp2_supp _ (Or.inr (Or.inr (Or.inr (by dsimp; linarith)))), mul_zero])
    calc ∫ y₂ in (0 : ℝ)..1, F22 (y₁, y₂) * sin2D n (y₁, y₂)
        = sin1D n.1 y₁ * ∫ y₂ in (0 : ℝ)..1, deriv (deriv (fun t => F (y₁, t))) y₂ * sin1D n.2 y₂ := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun y₂ _ => by rw [hF_d22 (y₁, y₂)]; unfold sin2D; ring
      _ = sin1D n.1 y₁ * ∫ y₂ in (0 : ℝ)..1, F (y₁, y₂) * deriv (deriv (sin1D n.2)) y₂ := by rw [h1]
      _ = ∫ y₂ in (0 : ℝ)..1, -((Real.pi * (n.2 : ℝ)) ^ 2) * (F (y₁, y₂) * sin2D n (y₁, y₂)) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun y₂ _ => by rw [deriv2_sin1D]; unfold sin2D; ring
  unfold dirCoeff; simp_rw [hpb]
  have hlhs : L ^ 2 * ∫ y in unitSquare, (f.massiveLap m).toFun (L * (y.1 - 1 / 2), L * (y.2 - 1 / 2)) * sin2D n y =
      -((∫ y in unitSquare, F11 y * sin2D n y) + (∫ y in unitSquare, F22 y * sin2D n y)) +
        (L * m) ^ 2 * ∫ y in unitSquare, F y * sin2D n y := by
    have hi12 : IntegrableOn (fun y => -(F11 y * sin2D n y + F22 y * sin2D n y)) unitSquare volume := (hiF11.add hiF22).neg
    rw [← integral_const_mul, ← integral_add hiF11 hiF22, ← integral_neg, ← integral_const_mul,
      ← integral_add hi12 (hiF.const_mul _)]
    refine setIntegral_congr_fun measurableSet_unitSquare fun y _ => ?_
    dsimp only [TestFnR2.massiveLap, TestFnR2.add_toFun, TestFnR2.neg_toFun, TestFnR2.smul_toFun, F, F11, F22]; ring
  change L ^ 2 * ∫ y in unitSquare, (f.massiveLap m).toFun (L * (y.1 - 1 / 2), L * (y.2 - 1 / 2)) * sin2D n y =
    dirEig (L * m) n * ∫ y in unitSquare, F y * sin2D n y
  rw [hlhs, hibp1, hibp2]; unfold dirEig neuEig; ring

theorem dirCoeff_dirPullback_massiveLap_gffEig {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    (m : ℝ) (f : TestFnR2) (hf : f.SupportedIn R) {k : ℤ × ℤ} (hk₁ : 0 ≤ k.1) (hk₂ : 0 ≤ k.2) :
    4 * L ^ 2 * dirCoeff (dirPullback 0 (0, 0) L (f.massiveLap m)) k =
      gffEig (2 * (L * m)) k * dirCoeff (dirPullback 0 (0, 0) L f) k := by
  have heig : gffEig (2 * (L * m)) k = 4 * dirEig (L * m) (k.1.toNat, k.2.toNat) := by
    unfold gffEig dirEig neuEig
    have h1 : ((k.1.toNat : ℕ) : ℝ) = (k.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk₁
    have h2 : ((k.2.toNat : ℕ) : ℝ) = (k.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk₂
    rw [h1, h2]; ring
  rw [heig, mul_assoc (4 : ℝ) (L ^ 2), dirCoeff_dirPullback_massiveLap hL R hLR m f hf k]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
