/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11IrredCore

/-!
# Topological Irreducibility of `SU(1, 1)` Complementary Series (`C_σ`)

Proves topological irreducibility for the complementary series `C_σ` (`0 < σ < 1/2`,
`su11ComplementaryRep_isIrreducible`) of `SU(1, 1)` via an exact real-ODE positive binomial
factorization `‖1 - u z‖^{-(1 + 2σ)} = ‖∑ b_k u^k z^k‖²` showing every Fourier mode of
`su11Boost 1` applied to the spherical vector is strictly positive, combined with
`su11_irred_of_cyclic_mode`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal Topology Real Classical
noncomputable section

/-! ### Section 1: Complementary Series `C_σ` (`0 < σ < 1/2`) Irreducibility -/

private def compBinom (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => compBinom α k * (α + (k : ℝ)) / ((k : ℝ) + 1)

private lemma compBinom_pos_and_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ k : ℕ, 0 < compBinom α k ∧ compBinom α k ≤ 1 := by
  intro k
  induction k with
  | zero => exact ⟨zero_lt_one, le_rfl⟩
  | succ k ih =>
    have hpos : 0 < compBinom α (k + 1) := by
      simp only [compBinom]; have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact div_pos (mul_pos ih.1 (by linarith)) (by linarith)
    have hle : compBinom α (k + 1) ≤ 1 := by
      simp only [compBinom]
      have hfrac : (α + (k : ℝ)) / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc compBinom α k * (α + (k : ℝ)) / ((k : ℝ) + 1)
          = compBinom α k * ((α + (k : ℝ)) / ((k : ℝ) + 1)) := by ring
        _ ≤ 1 * 1 := mul_le_mul ih.2 hfrac (by positivity) zero_le_one
        _ = 1 := one_mul 1
    exact ⟨hpos, hle⟩

private lemma compBinom_recurrence (α : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * compBinom α (k + 1) = (α + (k : ℝ)) * compBinom α k := by
  simp only [compBinom]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]

private lemma compSeries_norm_sq_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - (u : ℂ) * z‖ ^ (-(2 * α)) =
      ‖∑' k : ℕ, ((compBinom α k * u ^ k : ℝ) : ℂ) * z ^ k‖ ^ 2 := by
  let r : ℝ := (u + 1) / 2
  have hur : u < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hr0 : 0 < r := by dsimp only [r]; linarith
  let F : ℝ → ℂ := fun t => ∑' k : ℕ, ((compBinom α k * t ^ k : ℝ) : ℂ) * z ^ k
  let F' : ℝ → ℂ := fun t => ∑' k : ℕ, ((((k : ℝ) + 1) * compBinom α (k + 1) * t ^ k : ℝ) : ℂ) * z ^ (k + 1)
  have hsum_F (t : ℝ) (ht : |t| ≤ r) :
      Summable fun k : ℕ => ‖((compBinom α k * t ^ k : ℝ) : ℂ) * z ^ k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_geometric_of_lt_one hr0.le hr1)
    rw [norm_mul, Complex.norm_real, norm_pow, hz, one_pow, mul_one, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (compBinom_pos_and_le_one hα0 hα1 k).1]
    exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg t) k) (compBinom_pos_and_le_one hα0 hα1 k).2).trans
      (pow_le_pow_left₀ (abs_nonneg t) ht k)
  have hsum_F'_bound : Summable fun k : ℕ => ((k : ℝ) + 1) * r ^ k := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa [Real.norm_of_nonneg hr0.le] using hr1 : ‖r‖ < 1)
    have h2 := summable_geometric_of_lt_one hr0.le hr1
    exact (h1.add h2).congr fun k => by simp [pow_one]; ring
  have hderiv_F (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) u) : HasDerivAt F (F' t) t := by
    have ht_ball : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hur
    have hterm_deriv (k : ℕ) (s : ℝ) :
        HasDerivAt (fun x : ℝ => ((compBinom α k * x ^ k : ℝ) : ℂ) * z ^ k)
          ((((k : ℝ) * compBinom α k * s ^ (k - 1) : ℝ) : ℂ) * z ^ k) s := by
      cases k with
      | zero =>
        simp only [compBinom, pow_zero, mul_one, Nat.cast_zero, zero_mul, Complex.ofReal_one, Complex.ofReal_zero]
        exact hasDerivAt_const s (1 : ℂ)
      | succ m =>
        have h1 : HasDerivAt (fun x : ℝ => compBinom α (m + 1) * x ^ (m + 1))
            (compBinom α (m + 1) * (((m + 1 : ℕ) : ℝ) * s ^ m)) s :=
          (hasDerivAt_pow (m + 1) s).const_mul _
        have h2 := h1.ofReal_comp.mul_const (z ^ (m + 1))
        refine h2.congr_deriv ?_; push_cast; ring
    have hbound (k : ℕ) (s : ℝ) (hs : s ∈ Metric.ball (0 : ℝ) r) :
        ‖((((k : ℝ) * compBinom α k * s ^ (k - 1) : ℝ) : ℂ) * z ^ k)‖ ≤
          (if k = 0 then 0 else ((k : ℝ)) * r ^ (k - 1)) := by
      cases k with
      | zero => simp
      | succ m =>
        rw [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel, norm_mul, Complex.norm_real, norm_pow, hz, one_pow,
          mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos (compBinom_pos_and_le_one hα0 hα1 (m + 1)).1]
        have hs_le : |s| ≤ r := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs; exact hs.le
        calc ((m + 1 : ℕ) : ℝ) * compBinom α (m + 1) * |s| ^ m
            ≤ ((m + 1 : ℕ) : ℝ) * 1 * r ^ m :=
              mul_le_mul (mul_le_mul_of_nonneg_left (compBinom_pos_and_le_one hα0 hα1 (m + 1)).2 (by positivity))
                (pow_le_pow_left₀ (abs_nonneg s) hs_le m) (pow_nonneg (abs_nonneg s) m) (by positivity)
          _ = ((m + 1 : ℕ) : ℝ) * r ^ m := by rw [mul_one]
    have hbound_sum : Summable fun k : ℕ => if k = 0 then (0 : ℝ) else (k : ℝ) * r ^ (k - 1) := by
      rw [← summable_nat_add_iff 1]
      exact hsum_F'_bound.congr fun m => by simp
    have hhas := hasDerivAt_tsum_of_isPreconnected (g := fun k x => ((compBinom α k * x ^ k : ℝ) : ℂ) * z ^ k)
      (g' := fun k x => ((((k : ℝ) * compBinom α k * x ^ (k - 1) : ℝ) : ℂ) * z ^ k))
      hbound_sum Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected
      (fun k s _ => hterm_deriv k s) hbound (y₀ := 0) (Metric.mem_ball_self hr0)
      (Summable.of_norm (hsum_F 0 (by simp [hr0.le]))) ht_ball
    refine hhas.congr_deriv ?_
    have hshift : Summable fun k : ℕ => ((((k : ℝ) * compBinom α k * t ^ (k - 1) : ℝ) : ℂ) * z ^ k) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hbound k t ht_ball) hbound_sum)
    rw [hshift.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, Complex.ofReal_zero, zero_add, Nat.add_sub_cancel, F']
    congr 1; ext m; push_cast; ring
  have hode (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) u) :
      (1 - (t : ℂ) * z) * F' t = (α : ℂ) * z * F t := by
    have hsum1 : Summable fun k : ℕ => (((α * compBinom α k * t ^ k : ℝ) : ℂ) * z ^ (k + 1)) := by
      have h := (Summable.of_norm (hsum_F t (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hur.le))).mul_left ((α : ℂ) * z)
      exact h.congr fun k => by rw [pow_succ]; push_cast; ring
    have hsum2 : Summable fun k : ℕ => ((((k : ℝ) * compBinom α k * t ^ k : ℝ) : ℂ) * z ^ (k + 1)) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_F'_bound)
      rw [norm_mul, Complex.norm_real, norm_pow, hz, one_pow, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos (compBinom_pos_and_le_one hα0 hα1 k).1,
        abs_of_nonneg (pow_nonneg ht.1 k)]
      have h1 : (k : ℝ) * compBinom α k ≤ (k : ℝ) + 1 := by
        nlinarith [(compBinom_pos_and_le_one hα0 hα1 k).2, Nat.cast_nonneg (α := ℝ) k]
      exact mul_le_mul h1 (pow_le_pow_left₀ ht.1 (ht.2.trans hur.le) k) (pow_nonneg ht.1 k) (by positivity)
    have hF'_split : F' t = (α : ℂ) * z * F t + (t : ℂ) * z * F' t := by
      calc F' t
          = ∑' k : ℕ, ((((α * compBinom α k * t ^ k : ℝ) : ℂ) * z ^ (k + 1)) +
              ((((k : ℝ) * compBinom α k * t ^ k : ℝ) : ℂ) * z ^ (k + 1))) := by
            dsimp only [F']; congr 1; funext k; rw [compBinom_recurrence]; push_cast; ring
        _ = (∑' k : ℕ, (((α * compBinom α k * t ^ k : ℝ) : ℂ) * z ^ (k + 1))) +
              (∑' k : ℕ, ((((k : ℝ) * compBinom α k * t ^ k : ℝ) : ℂ) * z ^ (k + 1))) := hsum1.tsum_add hsum2
        _ = (α : ℂ) * z * F t + (t : ℂ) * z * F' t := by
            congr 1
            · dsimp only [F]; rw [← tsum_mul_left]; congr 1; funext k; rw [pow_succ]; push_cast; ring
            · rw [hsum2.tsum_eq_zero_add]
              simp only [Nat.cast_zero, zero_mul, Complex.ofReal_zero, zero_add]
              dsimp only [F']; rw [← tsum_mul_left]; congr 1; funext m; rw [pow_succ, pow_succ]; push_cast; ring
    linear_combination hF'_split
  -- Now differentiate `H(t) := (‖1 - t z‖²)^α * ‖F t‖²` on `[0, u]` and show `H'(t) = 0`!
  let Q : ℝ → ℝ := fun t => 1 - 2 * t * z.re + t ^ 2
  have hQ_eq (t : ℝ) : Q t = ‖1 - (t : ℂ) * z‖ ^ 2 := by
    have hnz : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq z; rw [hz, one_pow, Complex.normSq_apply] at h; nlinarith
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Q]; linear_combination -t ^ 2 * hnz
  have hQ_pos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) u) : 0 < Q t := by
    rw [hQ_eq]; apply sq_pos_of_pos; rw [norm_pos_iff]
    intro h0; have h1 : (t : ℂ) * z = 1 := by linear_combination -h0
    have hn := congr_arg norm h1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hz, mul_one, norm_one] at hn
    linarith [ht.2]
  let H : ℝ → ℝ := fun t => (Q t) ^ α * ‖F t‖ ^ 2
  have hH_deriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) u) : HasDerivAt H 0 t := by
    have hQ' : HasDerivAt Q (2 * (t - z.re)) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * x * z.re + x ^ 2) (0 - 2 * 1 * z.re + 2 * t ^ (2 - 1)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id t).const_mul 2).mul_const z.re)).add (hasDerivAt_pow 2 t)
      exact h1.congr_deriv (by ring)
    have hQa' : HasDerivAt (fun x => (Q x) ^ α) (α * (Q t) ^ (α - 1) * (2 * (t - z.re))) t := by
      have h1 := (Real.hasDerivAt_rpow_const (p := α) (Or.inl (hQ_pos t ht).ne')).comp t hQ'
      exact h1.congr_deriv (by ring)
    have hF_re : HasDerivAt (fun x => (F x).re) (F' t).re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hderiv_F t ht)
    have hF_im : HasDerivAt (fun x => (F x).im) (F' t).im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hderiv_F t ht)
    have hFnorm_eq : (fun x => ‖F x‖ ^ 2) = fun x => (F x).re ^ 2 + (F x).im ^ 2 := funext fun x => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hFn' : HasDerivAt (fun x => ‖F x‖ ^ 2) (2 * (F' t * star (F t)).re) t := by
      rw [hFnorm_eq]
      have h1 := (hF_re.pow 2).add (hF_im.pow 2)
      refine h1.congr_deriv ?_; simp; ring
    have h1tz_ne : (1 - (t : ℂ) * z) ≠ 0 := by
      intro h0; have := hQ_pos t ht; rw [hQ_eq, h0, norm_zero, zero_pow two_ne_zero] at this; exact lt_irrefl _ this
    have hRe_eq : (F' t * star (F t)).re = α * ((z.re - t) / Q t) * ‖F t‖ ^ 2 := by
      have hF'_val : F' t = ((α : ℂ) * z / (1 - (t : ℂ) * z)) * F t := by
        rw [div_mul_eq_mul_div, eq_div_iff h1tz_ne, mul_comm]; exact hode t ht
      rw [hF'_val, mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      have hdiv : z / (1 - (t : ℂ) * z) = (z - (t : ℂ)) / ((Q t : ℝ) : ℂ) := by
        have hzz : z * star z = 1 := by
          rw [Complex.star_def, Complex.mul_conj', hz, Complex.ofReal_one, one_pow]
        have hden : (1 - (t : ℂ) * z) * star (1 - (t : ℂ) * z) = ((Q t : ℝ) : ℂ) := by
          rw [hQ_eq, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
        rw [div_eq_div_iff h1tz_ne (Complex.ofReal_ne_zero.mpr (hQ_pos t ht).ne'), ← hden]
        rw [star_sub, star_one, star_mul, show star (t : ℂ) = (t : ℂ) from Complex.conj_ofReal t]
        linear_combination -(t : ℂ) * (1 - (t : ℂ) * z) * hzz
      rw [mul_div_assoc, hdiv, show (α : ℂ) * ((z - (t : ℂ)) / (Q t : ℂ)) * ((‖F t‖ ^ 2 : ℝ) : ℂ) =
        (((α * ‖F t‖ ^ 2 / Q t : ℝ) : ℂ)) * (z - (t : ℂ)) by push_cast; ring]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
        zero_mul, sub_zero]; ring
    have hprod := hQa'.mul hFn'
    refine hprod.congr_deriv ?_
    rw [hRe_eq]
    have hQp := hQ_pos t ht
    have hpow_split : (Q t) ^ α / Q t = (Q t) ^ (α - 1) := by
      rw [Real.rpow_sub hQp, Real.rpow_one]
    calc α * Q t ^ (α - 1) * (2 * (t - z.re)) * ‖F t‖ ^ 2 +
          Q t ^ α * (2 * (α * ((z.re - t) / Q t) * ‖F t‖ ^ 2))
        = 2 * α * ‖F t‖ ^ 2 * ((t - z.re) * Q t ^ (α - 1) + (z.re - t) * (Q t ^ α / Q t)) := by ring
      _ = 0 := by rw [hpow_split]; ring
  have hconst : H u = H 0 := by
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · rfl
    · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope H (fun _ => 0) hu_pos
        (fun t ht => (hH_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hH_deriv t (Set.Ioo_subset_Icc_self ht))
      have h0 : H u - H 0 = 0 := by
        have hne : u - 0 ≠ 0 := by linarith
        exact (div_eq_zero_iff.mp hslope.symm).resolve_right hne
      linarith
  have hH0 : H 0 = 1 := by
    have hF0 : F 0 = 1 := by
      dsimp only [F]
      rw [tsum_eq_single 0 (fun m hm => by simp [zero_pow hm])]
      simp [compBinom]
    simp [H, Q, hF0]
  rw [hH0] at hconst
  have hQu_pos : 0 < ‖1 - (u : ℂ) * z‖ := by
    have hsq := hQ_pos u (Set.right_mem_Icc.mpr hu0); rw [hQ_eq] at hsq
    exact norm_pos_iff.mpr fun h0 => by rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; exact lt_irrefl _ hsq
  have h1 : (‖1 - (u : ℂ) * z‖ ^ (2 * α)) * ‖F u‖ ^ 2 = 1 := by
    dsimp only [H] at hconst
    rw [hQ_eq, ← Real.rpow_natCast ‖1 - (u : ℂ) * z‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat] at hconst
    exact hconst
  rw [Real.rpow_neg (norm_nonneg _)]
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos hQu_pos _).ne'
    (by rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hQu_pos _).ne', h1])

/-- **Topological Irreducibility of Complementary Series `C_σ` (`0 < σ < 1/2`).** -/
theorem su11ComplementaryRep_isIrreducible {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    IsUnitaryIrreducible (su11ComplementaryRep σ hσ0 hσ1) := by
  have he_ne (m : ℤ) : su11CompBasis m ≠ 0 := fun h0 => by
    have h1 := congr_fun (congr_arg Subtype.val h0) m
    simp [su11CompBasis, lp.single_apply] at h1
  have he_orth (i j : ℤ) (hij : i ≠ j) : ⟪su11CompBasis i, su11CompBasis j⟫_ℂ = 0 := by
    rw [su11CompBasis, su11CompBasis, lp.inner_single_left]; simp [lp.single_apply, hij.symm]
  have he_dense : (Submodule.span ℂ (Set.range su11CompBasis)).topologicalClosure = ⊤ := by
    rw [eq_top_iff]; intro v _
    rw [← (Submodule.span ℂ (Set.range su11CompBasis)).topologicalClosure.orthogonal_orthogonal]
    intro w hw
    have hw0 : w = 0 := by
      ext m
      have h0 : ⟪su11CompBasis m, w⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hw _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, rfl⟩))
      simpa [su11CompBasis, lp.inner_single_left] using h0
    rw [hw0, inner_zero_left]
  have he_rot (m : ℤ) (θ : ℝ) : su11ComplementaryRep σ hσ0 hσ1 (su11Rot θ) (su11CompBasis m) =
      Complex.exp (I * ((((-m : ℤ) : ℝ) + 0) * θ : ℝ)) • su11CompBasis m := by
    have hw_pos : 0 < Real.sqrt (su11CompWeight σ m) := Real.sqrt_pos.mpr (su11CompWeight_pos_and_le hσ0 hσ1 m).1
    have hw_ne : ((Real.sqrt (su11CompWeight σ m) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
    have hto : su11CompContEmb σ hσ0 hσ1 (fourier (T := 2 * Real.pi) m) =
        ((Real.sqrt (su11CompWeight σ m) : ℝ) : ℂ) • su11CompBasis m := by
      have h1 : su11ContToL2 (fourier (T := 2 * Real.pi) m) = su11FourierVec m := Lp.ext <| by
        filter_upwards [su11ContToL2_coeFn (fourier (T := 2 * Real.pi) m),
          coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := m)] with x h1 h2; rw [h1, h2]
      change su11CompEmbed σ hσ0 hσ1 (su11ContToL2 (fourier m)) = _
      rw [h1, su11CompEmbed_fourier]
    have hact : su11CompActC σ (su11Rot θ) (fourier (T := 2 * Real.pi) m) =
        Complex.exp (I * ((((-m : ℤ) : ℝ) + 0) * θ : ℝ)) • fourier (T := 2 * Real.pi) m := by
      ext x
      rw [su11CompActC_apply, ContinuousMap.smul_apply, smul_eq_mul, su11Denom_rot_inv,
        Complex.norm_exp_ofReal_mul_I, Real.one_rpow, Complex.ofReal_one, one_mul,
        fourier_eq_circleToℂ_zpow, fourier_eq_circleToℂ_zpow, circleToℂ_su11CircleMap,
        su11Act_rot_inv, mul_zpow, ← Complex.exp_int_mul]
      congr 2; push_cast; ring
    apply smul_right_injective SU11ComplementaryHilb hw_ne
    dsimp only
    rw [← map_smul, ← hto, su11ComplementaryRep_apply_cont, hact, map_smul, hto, smul_comm]
  refine su11_irred_of_cyclic_mode (su11ComplementaryRep σ hσ0 hσ1)
    (su11ComplementaryRep_strongly_continuous σ hσ0 hσ1)
    su11CompBasis (fun m : ℤ => -m) 0 (fun i j h => by dsimp only at h; omega) he_ne he_orth he_dense he_rot 0 (su11Boost 1) ?_
  intro m
  have hw0_pos : 0 < Real.sqrt (su11CompWeight σ 0) := Real.sqrt_pos.mpr (su11CompWeight_pos_and_le hσ0 hσ1 0).1
  have hwm_pos : 0 < Real.sqrt (su11CompWeight σ m) := Real.sqrt_pos.mpr (su11CompWeight_pos_and_le hσ0 hσ1 m).1
  have hw0_ne : ((Real.sqrt (su11CompWeight σ 0) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0_pos.ne'
  have hto0 : su11CompContEmb σ hσ0 hσ1 (fourier (T := 2 * Real.pi) 0) =
      ((Real.sqrt (su11CompWeight σ 0) : ℝ) : ℂ) • su11CompBasis 0 := by
    have h1 : su11ContToL2 (fourier (T := 2 * Real.pi) 0) = su11FourierVec 0 := Lp.ext <| by
      filter_upwards [su11ContToL2_coeFn (fourier 0), coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := 0)] with x h1 h2
      rw [h1, h2]
    change su11CompEmbed σ hσ0 hσ1 (su11ContToL2 (fourier 0)) = _; rw [h1, su11CompEmbed_fourier]
  -- Reduce to showing the `m`-th Fourier coefficient of `su11CompActC σ (su11Boost 1) (fourier 0)` is nonzero!
  have hinner_eq : ((Real.sqrt (su11CompWeight σ 0) : ℝ) : ℂ) *
      ⟪su11CompBasis m, su11ComplementaryRep σ hσ0 hσ1 (su11Boost 1) (su11CompBasis 0)⟫_ℂ =
      ((Real.sqrt (su11CompWeight σ m) : ℝ) : ℂ) *
        ∫ x : SU11Circle, star ((circleToℂ x) ^ m) * su11CompActC σ (su11Boost 1) (fourier 0) x ∂AddCircle.haarAddCircle := by
    rw [← inner_smul_right, ← map_smul, ← hto0, su11ComplementaryRep_apply_cont]
    change ⟪su11CompBasis m, su11CompEmbed σ hσ0 hσ1 (su11ContToL2 (su11CompActC σ (su11Boost 1) (fourier 0)))⟫_ℂ = _
    rw [su11CompBasis, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, su11CompEmbed_apply]
    congr 1
    rw [HilbertBasis.repr_apply_apply]
    have hEq : fourierBasis (T := 2 * Real.pi) m = su11FourierVec m := by simp [su11FourierVec, fourierBasis]
    rw [hEq, L2.inner_def (𝕜 := ℂ)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := m),
      su11ContToL2_coeFn (su11CompActC σ (su11Boost 1) (fourier 0))] with x hfm hact
    rw [hfm, hact, fourier_eq_circleToℂ_zpow, RCLike.inner_apply, Complex.star_def, mul_comm]
  intro hzero
  rw [hzero, mul_zero] at hinner_eq
  have hint_zero : ∫ x : SU11Circle, star ((circleToℂ x) ^ m) * su11CompActC σ (su11Boost 1) (fourier 0) x
      ∂AddCircle.haarAddCircle = 0 :=
    (mul_eq_zero.mp hinner_eq.symm).resolve_left (Complex.ofReal_ne_zero.mpr hwm_pos.ne')
  -- Evaluate the integral explicitly via `compSeries_norm_sq_eq` with `α = 1/2 + σ ∈ (1/2, 1)` and `u = tanh 1`!
  let α : ℝ := 1 / 2 + σ
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα1 : α < 1 := by dsimp only [α]; linarith
  let u : ℝ := Real.tanh 1
  have hsh1 : 0 < Real.sinh 1 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-1) < Real.exp 1 := Real.exp_strictMono (by norm_num)
    linarith
  have hc_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hu0 : 0 < u := by dsimp only [u]; rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsh1 hc_pos
  have hu1 : u < 1 := by
    dsimp only [u]; rw [Real.tanh_eq_sinh_div_cosh, div_lt_one hc_pos]
    nlinarith [Real.cosh_sq_sub_sinh_sq 1]
  have hch_tanh : ((Real.cosh 1 : ℝ) : ℂ) * (u : ℂ) = ((Real.sinh 1 : ℝ) : ℂ) := by
    dsimp only [u]; rw [← Complex.ofReal_mul, Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ hc_pos.ne']
  -- The real part of the integral for `m` equals that for `|m|`, which equals `(cosh 1)^{-2α} * ∑' j, b_{j + |m|} * b_j * u^{2j + |m|} > 0`!
  let k : ℕ := m.natAbs
  have hfac (x : SU11Circle) :
      su11CompActC σ (su11Boost 1) (fourier 0) x =
        (((Real.cosh 1) ^ (-(1 + 2 * σ)) : ℝ) : ℂ) *
          (((‖1 - (u : ℂ) * circleToℂ x‖ ^ (-(2 * α)) : ℝ) : ℂ)) := by
    rw [su11CompActC_apply, fourier_zero, mul_one]
    have hden : su11Denom (su11Boost 1)⁻¹ (circleToℂ x) =
        ((Real.cosh 1 : ℝ) : ℂ) * (1 - (u : ℂ) * circleToℂ x) := by
      rw [su11Boost_inv]; simp only [su11Denom, mobiusDenom, su11Boost, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cosh_neg,
        Real.sinh_neg, Complex.ofReal_neg]
      rw [mul_sub, mul_one, ← mul_assoc, hch_tanh]; ring
    rw [hden, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      Real.mul_rpow hc_pos.le (norm_nonneg _), Complex.ofReal_mul, show -(1 + 2 * σ) = -(2 * α) by dsimp only [α]; ring]
  have hint_pos : 0 < (∫ x : SU11Circle,
      star ((circleToℂ x) ^ (k : ℤ)) * ((‖1 - (u : ℂ) * circleToℂ x‖ ^ (-(2 * α)) : ℝ) : ℂ) ∂AddCircle.haarAddCircle).re := by
    let F : SU11Circle → ℂ := fun x => ∑' j : ℕ, ((compBinom α j * u ^ j : ℝ) : ℂ) * (circleToℂ x) ^ j
    have hpt (x : SU11Circle) : ((‖1 - (u : ℂ) * circleToℂ x‖ ^ (-(2 * α)) : ℝ) : ℂ) = F x * star (F x) := by
      rw [compSeries_norm_sq_eq hα0 hα1 hu0.le hu1 (circleToℂ_norm x), Complex.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow]
    have hF_cont : Continuous F := by
      refine continuous_tsum (fun j => continuous_const.mul (continuous_circleToℂ.pow j))
        (summable_geometric_of_lt_one hu0.le hu1) fun j x => ?_
      rw [norm_mul, Complex.norm_real, norm_pow, circleToℂ_norm, one_pow, mul_one,
        Real.norm_of_nonneg (mul_nonneg (compBinom_pos_and_le_one hα0 hα1 j).1.le (pow_nonneg hu0.le j))]
      exact mul_le_of_le_one_left (pow_nonneg hu0.le j) (compBinom_pos_and_le_one hα0 hα1 j).2
    have hF_bd : ∃ M : ℝ, ∀ x : SU11Circle, ‖F x‖ ≤ M :=
      (isCompact_univ.image (continuous_norm.comp hF_cont)).isBounded.exists_norm_le.imp fun M hM x => by
        simpa using hM ‖F x‖ ⟨x, trivial, rfl⟩
    obtain ⟨M, hM⟩ := hF_bd
    have hM_nn : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0)
    -- Compute `∫ x, star(z^k) * F(x) * star(F(x)) = ⟪z^k · F, F⟫` using Parseval on Fourier modes of `F`!
    let Φ : SU11CircleL2 := su11ContToL2 ⟨F, hF_cont⟩
    let Ψ : SU11CircleL2 := su11ContToL2 ⟨fun x => (circleToℂ x) ^ k * F x, (continuous_circleToℂ.pow k).mul hF_cont⟩
    have hinner_eq' : ∫ x : SU11Circle, star ((circleToℂ x) ^ (k : ℤ)) * (F x * star (F x)) ∂AddCircle.haarAddCircle =
        ⟪Ψ, Φ⟫_ℂ := by
      rw [L2.inner_def (𝕜 := ℂ)]
      refine integral_congr_ae ?_
      filter_upwards [su11ContToL2_coeFn ⟨fun x => (circleToℂ x) ^ k * F x, _⟩,
        su11ContToL2_coeFn ⟨F, hF_cont⟩] with x hΨ hΦ
      rw [hΨ, hΦ, RCLike.inner_apply, Complex.star_def]; simp only [ContinuousMap.coe_mk, zpow_natCast, map_mul]
      ring
    -- Fourier coefficients of `Φ` and `Ψ`!
    have hcoeff_Φ (n : ℤ) : (fourierBasis (T := 2 * Real.pi)).repr Φ n =
        if hn : 0 ≤ n then ((compBinom α n.toNat * u ^ n.toNat : ℝ) : ℂ) else 0 := by
      rw [HilbertBasis.repr_apply_apply]
      have hEq : fourierBasis (T := 2 * Real.pi) n = su11FourierVec n := by simp [su11FourierVec, fourierBasis]
      rw [hEq, L2.inner_def (𝕜 := ℂ)]
      have hcoe : (fun x : SU11Circle => ⟪(su11FourierVec n : SU11Circle → ℂ) x, (Φ : SU11Circle → ℂ) x⟫_ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun x => ∑' j : ℕ, ((compBinom α j * u ^ j : ℝ) : ℂ) * (star ((circleToℂ x) ^ n) * (circleToℂ x) ^ j) := by
        filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := n), su11ContToL2_coeFn ⟨F, hF_cont⟩] with x hf hΦ
        rw [hf, hΦ, fourier_eq_circleToℂ_zpow, RCLike.inner_apply, Complex.star_def, mul_comm]
        simp only [ContinuousMap.coe_mk, F]; rw [← tsum_mul_left]; congr 1; ext j; ring
      rw [integral_congr_ae hcoe]
      have hlt_top : (∑' j : ℕ, ∫⁻ x : SU11Circle,
          ‖((compBinom α j * u ^ j : ℝ) : ℂ) * (star ((circleToℂ x) ^ n) * (circleToℂ x) ^ j)‖ₑ ∂AddCircle.haarAddCircle) ≠ ⊤ := by
        have hle (j : ℕ) : ∫⁻ x : SU11Circle,
            ‖((compBinom α j * u ^ j : ℝ) : ℂ) * (star ((circleToℂ x) ^ n) * (circleToℂ x) ^ j)‖ₑ ∂AddCircle.haarAddCircle ≤
            ENNReal.ofReal (u ^ j) := by
          calc ∫⁻ x : SU11Circle, _ ∂AddCircle.haarAddCircle
              ≤ ∫⁻ _ : SU11Circle, ENNReal.ofReal (u ^ j) ∂AddCircle.haarAddCircle := lintegral_mono fun x => by
                rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (mul_nonneg (compBinom_pos_and_le_one hα0 hα1 j).1.le (pow_nonneg hu0.le j)),
                  norm_star, norm_zpow, norm_pow, circleToℂ_norm, _root_.one_zpow, one_pow, mul_one, mul_one]
                exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (pow_nonneg hu0.le j) (compBinom_pos_and_le_one hα0 hα1 j).2)
            _ = ENNReal.ofReal (u ^ j) := by simp
        refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => pow_nonneg hu0.le j) (summable_geometric_of_lt_one hu0.le hu1)]
        exact ENNReal.ofReal_ne_top
      rw [integral_tsum (f := fun j (x : SU11Circle) =>
        ((compBinom α j * u ^ j : ℝ) : ℂ) * (star ((circleToℂ x) ^ n) * (circleToℂ x) ^ j))
        (fun j => (continuous_const.mul ((continuous_circleToℂ.zpow₀ n fun x =>
        Or.inl (norm_ne_zero_iff.mp (by rw [circleToℂ_norm]; exact one_ne_zero))).star.mul (continuous_circleToℂ.pow j))).aestronglyMeasurable) hlt_top]
      have hterm (j : ℕ) : ∫ x : SU11Circle, ((compBinom α j * u ^ j : ℝ) : ℂ) * (star ((circleToℂ x) ^ n) * (circleToℂ x) ^ j)
          ∂AddCircle.haarAddCircle = if (j : ℤ) = n then ((compBinom α j * u ^ j : ℝ) : ℂ) else 0 := by
        rw [integral_const_mul]
        have h1 : ∫ x : SU11Circle, star ((circleToℂ x) ^ n) * (circleToℂ x) ^ j ∂AddCircle.haarAddCircle =
            ⟪su11FourierVec n, su11FourierVec (j : ℤ)⟫_ℂ := by
          rw [L2.inner_def (𝕜 := ℂ)]; refine integral_congr_ae ?_
          filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := n),
            coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := (j : ℤ))] with x h1 h2
          rw [h1, h2, fourier_eq_circleToℂ_zpow, fourier_eq_circleToℂ_pow, RCLike.inner_apply, Complex.star_def, mul_comm]
        rw [h1]
        by_cases hjn : (j : ℤ) = n
        · rw [if_pos hjn, ← hjn, inner_self_eq_norm_sq_to_K, (orthonormal_fourier (T := 2 * Real.pi)).1 _]; simp
        · rw [if_neg hjn, (orthonormal_fourier (T := 2 * Real.pi)).2 (Ne.symm hjn), mul_zero]
      simp_rw [hterm]
      split_ifs with hn
      · rw [tsum_eq_single n.toNat (fun j hj => if_neg (by omega)), if_pos (Int.toNat_of_nonneg hn)]
      · simp [show ∀ j : ℕ, ¬((j : ℤ) = n) from fun j => by omega]
    have hcoeff_Ψ (n : ℤ) : (fourierBasis (T := 2 * Real.pi)).repr Ψ n =
        (fourierBasis (T := 2 * Real.pi)).repr Φ (n - k) := by
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
      have hEq (r : ℤ) : fourierBasis (T := 2 * Real.pi) r = su11FourierVec r := by simp [su11FourierVec, fourierBasis]
      rw [hEq n, hEq (n - k), L2.inner_def (𝕜 := ℂ), L2.inner_def (𝕜 := ℂ)]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := n),
        coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := n - k),
        su11ContToL2_coeFn ⟨fun x => (circleToℂ x) ^ k * F x, _⟩,
        su11ContToL2_coeFn ⟨F, hF_cont⟩] with x hn hnk hΨ hΦ
      rw [hn, hnk, hΨ, hΦ, fourier_eq_circleToℂ_zpow, fourier_eq_circleToℂ_zpow, RCLike.inner_apply, RCLike.inner_apply]
      simp only [ContinuousMap.coe_mk]
      have hbar : (starRingEnd ℂ) (circleToℂ x) = (circleToℂ x)⁻¹ := by
        have h1 : circleToℂ x * (starRingEnd ℂ) (circleToℂ x) = 1 := by
          rw [Complex.mul_conj', circleToℂ_norm, Complex.ofReal_one, one_pow]
        exact eq_inv_of_mul_eq_one_right h1
      have hz_ne : circleToℂ x ≠ 0 := norm_ne_zero_iff.mp (by rw [circleToℂ_norm]; exact one_ne_zero)
      rw [map_zpow₀, map_zpow₀, hbar, sub_eq_add_neg, zpow_add₀ (inv_ne_zero hz_ne), _root_.zpow_neg, zpow_natCast,
        inv_pow, inv_inv]
      ring
    -- Parseval gives `⟪Ψ, Φ⟫ = ∑' n, star (repr Ψ n) * repr Φ n` with all terms real `≥ 0` and term `n = k` strictly `> 0`!
    simp_rw [hpt]; rw [hinner_eq']
    have hparseval : ⟪Ψ, Φ⟫_ℂ = ∑' n : ℤ, star ((fourierBasis (T := 2 * Real.pi)).repr Ψ n) *
        (fourierBasis (T := 2 * Real.pi)).repr Φ n := by
      have h := (fourierBasis (T := 2 * Real.pi)).repr.inner_map_map Ψ Φ
      rw [← h, lp.inner_eq_tsum]; congr 1; ext n; rw [RCLike.inner_apply, Complex.star_def, mul_comm]
    rw [hparseval]
    have hterm_real (n : ℤ) :
        star ((fourierBasis (T := 2 * Real.pi)).repr Ψ n) * (fourierBasis (T := 2 * Real.pi)).repr Φ n =
          ((if (k : ℤ) ≤ n then compBinom α (n - k).toNat * u ^ (n - k).toNat *
            (compBinom α n.toNat * u ^ n.toNat) else 0 : ℝ) : ℂ) := by
      rw [hcoeff_Ψ, hcoeff_Φ, hcoeff_Φ]
      split_ifs with h1 h2 h3
      · simp [Complex.conj_ofReal]
      · omega
      · omega
      · simp
      · omega
      · simp
      · omega
      · simp
    have hsum_all : Summable fun n : ℤ => star ((fourierBasis (T := 2 * Real.pi)).repr Ψ n) *
        (fourierBasis (T := 2 * Real.pi)).repr Φ n := by
      have h := lp.summable_inner (𝕜 := ℂ) ((fourierBasis (T := 2 * Real.pi)).repr Ψ)
        ((fourierBasis (T := 2 * Real.pi)).repr Φ)
      exact h.congr fun n => by rw [RCLike.inner_apply, Complex.star_def, mul_comm]
    have hsum_re : Summable fun n : ℤ =>
        (if (k : ℤ) ≤ n then compBinom α (n - k).toNat * u ^ (n - k).toNat * (compBinom α n.toNat * u ^ n.toNat) else 0 : ℝ) :=
      (Complex.reCLM.summable hsum_all).congr fun n => by rw [Complex.reCLM_apply, hterm_real n, Complex.ofReal_re]
    rw [show (∑' n : ℤ, star ((fourierBasis (T := 2 * Real.pi)).repr Ψ n) * (fourierBasis (T := 2 * Real.pi)).repr Φ n).re =
        ∑' n : ℤ, (if (k : ℤ) ≤ n then compBinom α (n - k).toNat * u ^ (n - k).toNat * (compBinom α n.toNat * u ^ n.toNat) else 0 : ℝ) by
      rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum_all]; congr 1; ext n; rw [Complex.reCLM_apply, hterm_real n, Complex.ofReal_re]]
    have hle_single := hsum_re.le_tsum (k : ℤ) (fun n _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (compBinom_pos_and_le_one hα0 hα1 _).1.le (pow_nonneg hu0.le _))
          (mul_nonneg (compBinom_pos_and_le_one hα0 hα1 _).1.le (pow_nonneg hu0.le _))
      · exact le_rfl)
    refine lt_of_lt_of_le ?_ hle_single
    simp only [le_refl, ↓reduceIte, sub_self, Int.toNat_zero, pow_zero, mul_one, compBinom, one_mul, Int.toNat_natCast]
    exact mul_pos (compBinom_pos_and_le_one hα0 hα1 k).1 (pow_pos hu0 k)
  -- Finally connect `m` to `k = m.natAbs`: for `m ≥ 0` it's identical, for `m < 0` take complex conjugate!
  have hreal_m : (∫ x : SU11Circle, star ((circleToℂ x) ^ m) * ((‖1 - (u : ℂ) * circleToℂ x‖ ^ (-(2 * α)) : ℝ) : ℂ)
      ∂AddCircle.haarAddCircle).re =
      (∫ x : SU11Circle, star ((circleToℂ x) ^ (k : ℤ)) * ((‖1 - (u : ℂ) * circleToℂ x‖ ^ (-(2 * α)) : ℝ) : ℂ)
      ∂AddCircle.haarAddCircle).re := by
    by_cases hm : 0 ≤ m
    · rw [show (k : ℤ) = m from Int.natAbs_of_nonneg hm]
    · push Not at hm
      have hmk : (k : ℤ) = -m := by dsimp only [k]; omega
      rw [hmk]
      have hconj := congr_arg Complex.re (integral_conj (μ := AddCircle.haarAddCircle)
        (f := fun x : SU11Circle => star ((circleToℂ x) ^ m) * ((‖1 - (u : ℂ) * circleToℂ x‖ ^ (-(2 * α)) : ℝ) : ℂ)))
      simp only [Complex.conj_re] at hconj
      rw [← hconj]; congr 1; refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_star]
      congr 1
      have hbar : star (circleToℂ x) = (circleToℂ x)⁻¹ := by
        have h1 : circleToℂ x * star (circleToℂ x) = 1 := by
          rw [Complex.star_def, Complex.mul_conj', circleToℂ_norm, Complex.ofReal_one, one_pow]
        exact eq_inv_of_mul_eq_one_right h1
      rw [_root_.zpow_neg, star_inv₀, star_zpow₀, hbar, _root_.inv_zpow, inv_inv]
  simp_rw [hfac, show ∀ x, star ((circleToℂ x) ^ m) * ((((Real.cosh 1) ^ (-(1 + 2 * σ)) : ℝ) : ℂ) *
      ((‖1 - (u : ℂ) * circleToℂ x‖ ^ (-(2 * α)) : ℝ) : ℂ)) =
    (((Real.cosh 1) ^ (-(1 + 2 * σ)) : ℝ) : ℂ) *
      (star ((circleToℂ x) ^ m) * ((‖1 - (u : ℂ) * circleToℂ x‖ ^ (-(2 * α)) : ℝ) : ℂ)) by intros; ring,
    integral_const_mul] at hint_zero
  have hint_m0 := (mul_eq_zero.mp hint_zero).resolve_left
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hc_pos _).ne')
  have hre0 := congr_arg Complex.re hint_m0
  rw [hreal_m, Complex.zero_re] at hre0
  linarith

end
end SymmetryPhysics.Spacetime.Wigner
