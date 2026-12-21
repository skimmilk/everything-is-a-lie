/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SpKConjugacyAndDensity
import EverythingIsALie.CompactLie.Classical.SpKHaarSchur
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# All-Rank Haar-Measure Weyl Integration and Schur Character Orthogonality for `CompactSp k`

Combines maximal-torus conjugacy, Stone–Weierstrass uniform character density, and Haar-measure
Schur character vanishing on `CompactSp k` (`k ≥ 1`) to prove:
1. **Regular-Locus Cancellation (`spK_eq_zero_of_weylDenom_mul_eq_zero`) and Exact Global Character
   Identification (`spKClassChar_eq_groupIrrep_trace`):**
   for every `k ≥ 1`, dominant weight `lam : Fin k → ℕ` (`Antitone lam`), and `U : CompactSp k`,
   `spKClassChar k lam U = LinearMap.trace ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrep k hk lam hlam U)`.
2. **All-Rank `Sp(k)` Weyl Torus Integral Functionals (`spKWeylHaar` and `spKWeylHaarReal`):**
   linearity, normalization (`spKWeylHaar_one`), character evaluation (`spKWeylHaar_classChar`),
   and exact sup-norm bound (`norm_spKWeylHaar_le`).
3. **All-Rank (`k ≥ 1`) Mathlib Haar-Measure Weyl Integration Formula & Schur Orthogonality:**
   `compact_spK_haar_weyl_integration` (complex and real-valued), `compact_spK_haar_schur_orthogonality`,
   and `compact_spK_haar_irrep_char_orthogonality`.

The quotient descent to `CompactPSp k = CompactSp k ⧸ spKCenter k`, concrete `k = 1, 2, 3` sanity
checks, and unified master theorem live in `CompactPSpKHaarWeylIntegration.lean`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open scoped Matrix BigOperators ENNReal Topology
open MeasureTheory Set
noncomputable section

/-! ### 1. Regular-Locus Cancellation, Global Character Match, and `Sp(k)` Character Haar Integrals -/

private lemma base_repr_inj {k : ℕ} (B : ℕ) (hB : 0 < B) :
    ∀ {a b : Fin k → ℤ}, (∀ i, |a i - b i| < B) →
      (∑ i : Fin k, a i * (B : ℤ) ^ i.1) = (∑ i : Fin k, b i * (B : ℤ) ^ i.1) → a = b := by
  induction k with
  | zero => intro _ _ _ _; exact Subsingleton.elim _ _
  | succ m ih =>
    intro a b hbd hsum
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    have hmod : (B : ℤ) ∣ (a 0 - b 0) := by
      refine ⟨∑ i : Fin m, (b i.succ - a i.succ) * (B : ℤ) ^ i.1, ?_⟩
      have hsub : (B : ℤ) * ∑ i : Fin m, (b i.succ - a i.succ) * (B : ℤ) ^ i.1 =
          (∑ i : Fin m, b i.succ * (B : ℤ) ^ (i.1 + 1)) - ∑ i : Fin m, a i.succ * (B : ℤ) ^ (i.1 + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at hsum
      linarith
    have h0 : a 0 = b 0 := by
      obtain ⟨q, hq⟩ := hmod
      have habs := hbd 0; rw [hq, abs_mul, abs_of_pos (Int.natCast_pos.mpr hB)] at habs
      have hq0 : q = 0 := by by_contra hq'; have := Int.one_le_abs hq'; nlinarith
      rw [hq0, mul_zero] at hq; omega
    have htail : (fun i : Fin m => a i.succ) = fun i : Fin m => b i.succ := ih (fun i => hbd i.succ) <| by
      have hB0 : (B : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hB)
      apply mul_left_cancel₀ hB0
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, h0] at hsum
      have h1 := add_left_cancel hsum
      rw [Finset.mul_sum, Finset.mul_sum]
      exact (Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring).symm.trans <|
        h1.trans (Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring)
    exact funext fun i => Fin.cases h0 (fun j => congrFun htail j) i

private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [if_neg hm]
    let c : ℂ := (m : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    rw [show (fun t : ℝ => Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)) = fun t : ℝ => Complex.exp (c * (t : ℂ)) from
        funext fun t => by simp only [c]; congr 1; ring,
      integral_exp_mul_complex hc,
      show Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 by
        rw [show c * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by simp only [c]; push_cast; ring,
          Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow],
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

/-- **Regular-Locus Cancellation on `T^k ⊂ CompactSp k`:** if `G : (Fin k → ℝ) → ℂ` is continuous
and `spWeylDenom k θ * G θ = 0` everywhere, then `G θ = 0` for every `θ : Fin k → ℝ`. -/
theorem spK_eq_zero_of_weylDenom_mul_eq_zero (k : ℕ) {G : (Fin k → ℝ) → ℂ} (hG : Continuous G)
    (h0 : ∀ θ, spWeylDenom k θ * G θ = 0) (θ : Fin k → ℝ) : G θ = 0 := by
  let B : ℕ := 2 * k + 1
  let v : Fin k → ℝ := fun i => ((B ^ i.1 : ℕ) : ℝ)
  let ρ : Fin k → ℤ := fun j => (spRhoWeight k j : ℤ)
  let F : ℂ → ℂ := fun z =>
    ∑ w : SignedPerm k, (signedPermSign w : ℂ) *
      ∏ i : Fin k, Complex.exp ((signedFreq k w ρ i : ℂ) * ((θ i : ℂ) + z * (v i : ℂ)) * Complex.I)
  have hF_real (t : ℝ) : F (t : ℂ) = spWeylDenom k (θ + t • v) := by
    unfold spWeylDenom spWeylAlt spAlt; refine Finset.sum_congr rfl fun w _ => congrArg _ <|
      Finset.prod_congr rfl fun i _ => by congr 1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ρ]; push_cast; ring
  have hF_an : AnalyticOnNhd ℂ F Set.univ :=
    Finset.analyticOnNhd_fun_sum _ fun w _ => analyticOnNhd_const.mul <|
      Finset.analyticOnNhd_fun_prod _ fun i _ =>
        ((analyticOnNhd_const.mul (analyticOnNhd_const.add (analyticOnNhd_id.mul analyticOnNhd_const))).mul analyticOnNhd_const).cexp
  have hF_ne : ∃ t : ℝ, F (t : ℂ) ≠ 0 := by
    let w0 : SignedPerm k := (1, fun _ => false)
    let freq (w : SignedPerm k) : ℤ := ∑ i : Fin k, signedFreq k w ρ i * (B : ℤ) ^ i.1
    let coeff (w : SignedPerm k) : ℂ := (signedPermSign w : ℂ) * ∏ i : Fin k, eSp (signedFreq k w ρ i) (θ i)
    have hfreq_inj (w : SignedPerm k) (h : freq w = freq w0) : w = w0 := by
      have hsf : signedFreq k w ρ = signedFreq k w0 ρ := base_repr_inj B (by omega) (fun i => by
        have h1 : |signedFreq k w ρ i| ≤ (k : ℤ) := by
          unfold signedFreq; cases w.2 i <;> simp only [↓reduceIte, Bool.false_eq_true, abs_neg, ρ, spRhoWeight] <;>
            rw [abs_of_nonneg (by omega)] <;> omega
        have h2 : |signedFreq k w0 ρ i| ≤ (k : ℤ) := by
          simp only [w0, signedFreq, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.coe_one, id_eq, ρ, spRhoWeight]
          rw [abs_of_nonneg (by omega)]; omega
        have htri := abs_sub (signedFreq k w ρ i) (signedFreq k w0 ρ i)
        dsimp only [B]; omega) h
      have hρ_sa : StrictAnti ρ := fun i j hij => by dsimp only [ρ, spRhoWeight]; omega
      have hρ_pos : ∀ i, 0 < ρ i := fun i => by dsimp only [ρ, spRhoWeight]; omega
      exact (signedFreq_injective hρ_sa hρ_pos hρ_sa hρ_pos hsf).2
    have hexpand (t : ℝ) : F (t : ℂ) * Complex.exp (-(freq w0 : ℂ) * (t : ℂ) * Complex.I) =
        ∑ w : SignedPerm k, coeff w * Complex.exp (((freq w - freq w0 : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
      simp only [F, Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ => ?_
      have hprod : (∏ i : Fin k, Complex.exp ((signedFreq k w ρ i : ℂ) * ((θ i : ℂ) + (t : ℂ) * (v i : ℂ)) * Complex.I)) =
          (∏ i : Fin k, eSp (signedFreq k w ρ i) (θ i)) * Complex.exp ((freq w : ℂ) * (t : ℂ) * Complex.I) := by
        have hterm (i : Fin k) : Complex.exp ((signedFreq k w ρ i : ℂ) * ((θ i : ℂ) + (t : ℂ) * (v i : ℂ)) * Complex.I) =
            eSp (signedFreq k w ρ i) (θ i) * Complex.exp ((signedFreq k w ρ i : ℂ) * (v i : ℂ) * (t : ℂ) * Complex.I) := by
          unfold eSp; rw [← Complex.exp_add]; congr 1; ring
        simp_rw [hterm, Finset.prod_mul_distrib, ← Complex.exp_sum]; congr 2
        simp only [freq, v, Int.cast_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by push_cast; rfl
      rw [mul_assoc, hprod, mul_assoc, ← Complex.exp_add, ← mul_assoc]
      simp only [coeff]; congr 2; push_cast; ring
    have hint : ∫ t in (0 : ℝ)..(2 * Real.pi), F (t : ℂ) * Complex.exp (-(freq w0 : ℂ) * (t : ℂ) * Complex.I) =
        coeff w0 * (2 * Real.pi : ℂ) := by
      simp_rw [hexpand]
      rw [intervalIntegral.integral_finsetSum (f := fun w (t : ℝ) => coeff w * Complex.exp (((freq w - freq w0 : ℤ) : ℂ) * (t : ℂ) * Complex.I))
        fun w _ => (continuous_const.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _]
      rw [Finset.sum_eq_single w0]
      · simp [mul_comm]
      · intro w _ hne; rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I, if_neg (sub_ne_zero.mpr fun h => hne (hfreq_inj w h)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hne0 : coeff w0 * (2 * Real.pi : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _))
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      simp [w0, signedPermSign]
    by_contra hall; push Not at hall
    have hz : ∫ t in (0 : ℝ)..(2 * Real.pi), F (t : ℂ) * Complex.exp (-(freq w0 : ℂ) * (t : ℂ) * Complex.I) = 0 := by
      simp [hall]
    exact hne0 (hint.symm.trans hz)
  have hne_nhds : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z ≠ 0 :=
    ((hF_an 0 trivial).eventually_eq_zero_or_eventually_ne_zero).resolve_left fun hzero => by
      obtain ⟨t, ht⟩ := hF_ne
      exact ht (hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hzero trivial)
  have htend : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => Complex.ofReal_ne_zero.mpr ht.ne')
  have hG0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), G (θ + t • v) = 0 :=
    (htend.eventually hne_nhds).mono fun t ht => (mul_eq_zero.mp (h0 (θ + t • v))).resolve_left (by rwa [← hF_real t])
  have hc : Continuous (fun t : ℝ => G (θ + t • v)) := hG.comp (continuous_const.add (continuous_id.smul continuous_const))
  exact tendsto_nhds_unique (by simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hG0.mono fun _ h => h.symm))

/-- **Exact Global Character Identification on `CompactSp k` (`k ≥ 1`):**
for every dominant weight `lam : Fin k → ℕ` (`Antitone lam`) and every `U : CompactSp k`,
the Jacobi–Trudi class character `spKClassChar k lam U` equals `Tr(spKGroupIrrep k hk lam hlam U)`. -/
theorem spKClassChar_eq_groupIrrep_trace {k : ℕ} (hk : 1 ≤ k)
    (lam : Fin k → ℕ) (hlam : Antitone lam) (U : CompactSp k) :
    spKClassChar k lam U = LinearMap.trace ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrep k hk lam hlam U) := by
  have htorus (θ : Fin k → ℝ) :
      spKClassChar k lam (spTorus k θ) = LinearMap.trace ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrep k hk lam hlam (spTorus k θ)) := by
    have hG : Continuous (fun φ : Fin k → ℝ =>
        spKClassChar k lam (spTorus k φ) - LinearMap.trace ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrep k hk lam hlam (spTorus k φ))) :=
      ((continuous_spKClassChar k lam).comp (continuous_spKTorus k)).sub
        ((continuous_spKGroupIrrep_char k hk lam hlam).comp (continuous_spKTorus k))
    refine sub_eq_zero.mp (spK_eq_zero_of_weylDenom_mul_eq_zero k hG (fun φ => ?_) θ)
    rw [mul_sub, spKWeylDenom_mul_spKClassChar k lam φ, spKGroupIrrep_torus_weyl_character hk hlam φ, sub_self]
  obtain ⟨V, θ, hV⟩ := spK_exists_conj_torus k U
  have htr_conj : LinearMap.trace ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrep k hk lam hlam (V * U * V⁻¹)) =
      LinearMap.trace ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrep k hk lam hlam U) := by
    rw [map_mul (spKGroupIrrep k hk lam hlam), map_mul (spKGroupIrrep k hk lam hlam), LinearMap.trace_mul_cycle,
      ← map_mul (spKGroupIrrep k hk lam hlam), inv_mul_cancel, map_one, one_mul]
  rw [← spKClassChar_conj k lam V U, ← htr_conj, hV]
  exact htorus θ

/-- **All-Rank `CompactSp k` Haar Integral of `spKClassChar` (arbitrary bi-invariant probability measure).** -/
theorem spK_haar_integral_classChar_measure {k : ℕ} (hk : 1 ≤ k)
    (lam : Fin k → ℕ) (hlam : Antitone lam)
    (μ : Measure (CompactSp k)) [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    [IsProbabilityMeasure μ] :
    ∫ U : CompactSp k, spKClassChar k lam U ∂μ = if lam = 0 then (1 : ℂ) else 0 := by
  simp_rw [spKClassChar_eq_groupIrrep_trace hk lam hlam]
  exact spK_haar_integral_irrep_char hk hlam μ

/-- **All-Rank `CompactSp k` Haar Integral of `spKClassChar` against `spKHaarMeasure k`.** -/
theorem spK_haar_integral_classChar {k : ℕ} (hk : 1 ≤ k)
    (lam : Fin k → ℕ) (hlam : Antitone lam) :
    ∫ U : CompactSp k, spKClassChar k lam U ∂(spKHaarMeasure k) = if lam = 0 then (1 : ℂ) else 0 :=
  spK_haar_integral_classChar_measure hk lam hlam (spKHaarMeasure k)

/-! ### 2. All-Rank `Sp(k)` Torus Weyl Integral Functionals (`spKWeylHaar` and `spKWeylHaarReal`) -/

/-- Normalized `k`-dimensional Weyl torus integral functional on `T^k ⊂ CompactSp k`:
`(1 / (2^k k! · (2π)^k)) ∫_{[0, 2π]^k} g(θ) |Δ_{C_k}(θ)|² dθ`. -/
def spKWeylHaar (k : ℕ) (g : (Fin k → ℝ) → ℂ) : ℂ :=
  ((1 : ℂ) / ((2 ^ k * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)) *
    torusInt k (fun θ => g θ * ((‖spWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))

/-- Real iterated `k`-dimensional torus integral over `[0, 2π]^k`. -/
def torusIntReal : (k : ℕ) → ((Fin k → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | k + 1, f => ∫ t in (0 : ℝ)..(2 * Real.pi), torusIntReal k (fun v => f (Fin.cons t v))

/-- Real-valued normalized `k`-dimensional Weyl torus integral functional on `T^k ⊂ CompactSp k`. -/
def spKWeylHaarReal (k : ℕ) (g : (Fin k → ℝ) → ℝ) : ℝ :=
  ((1 : ℝ) / ((2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k)) *
    torusIntReal k (fun θ => g θ * ‖spWeylDenom k θ‖ ^ 2)

private lemma continuous_spWeylDenom (k : ℕ) : Continuous (spWeylDenom k) := by
  have heq : spWeylDenom k = weylAlt (spCompactWeylData k) (fun i => (spRhoWeight k i : ℤ)) :=
    funext fun θ => spAlt_eq_weylAlt k _ θ
  rw [heq]; exact continuous_weylAlt _ _

private lemma continuous_spWeylDensityReal (k : ℕ) : Continuous (fun θ : Fin k → ℝ => ‖spWeylDenom k θ‖ ^ 2) :=
  (continuous_norm.comp (continuous_spWeylDenom k)).pow 2

private lemma continuous_spWeylDensityC (k : ℕ) : Continuous (fun θ : Fin k → ℝ => ((‖spWeylDenom k θ‖ ^ 2 : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp (continuous_spWeylDensityReal k)

private lemma spK_shifted_strictAnti {k : ℕ} {lam : Fin k → ℕ} (hlam : Antitone lam) :
    StrictAnti (fun i : Fin k => lam i + (k - i.1)) := fun i j hij => by
  have hle : lam j ≤ lam i := hlam hij.le; have hlt : i.1 < j.1 := hij; have hjk : j.1 < k := j.isLt; dsimp only; omega

private lemma spK_shifted_pos {k : ℕ} (lam : Fin k → ℕ) (i : Fin k) : 1 ≤ lam i + (k - i.1) := by
  have hik : i.1 < k := i.isLt; omega

private lemma spK_shifted_eq_iff {k : ℕ} (lam₁ lam₂ : Fin k → ℕ) :
    (fun i : Fin k => lam₁ i + (k - i.1)) = (fun i : Fin k => lam₂ i + (k - i.1)) ↔ lam₁ = lam₂ :=
  ⟨fun h => funext fun i => by have hi := congrFun h i; omega, fun h => h ▸ rfl⟩

/-- Exact Weyl torus integral of every dominant `Sp(k)` class character `spKClassChar k lam`. -/
theorem spKWeylHaar_classChar {k : ℕ} (lam : Fin k → ℕ) (hlam : Antitone lam) :
    spKWeylHaar k (fun θ => spKClassChar k lam (spTorus k θ)) = if lam = 0 then (1 : ℂ) else 0 := by
  unfold spKWeylHaar
  have heq : (fun θ : Fin k → ℝ => spKClassChar k lam (spTorus k θ) * ((‖spWeylDenom k θ‖ ^ 2 : ℝ) : ℂ)) =
      fun θ => spWeylAlt k (fun i => lam i + (k - i.1)) θ * star (spWeylAlt k (spRhoWeight k) θ) := funext fun θ => by
    rw [show ((‖spWeylDenom k θ‖ ^ 2 : ℝ) : ℂ) = spWeylDenom k θ * star (spWeylDenom k θ) by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow],
      ← mul_assoc, mul_comm (spKClassChar k lam (spTorus k θ)), spKWeylDenom_mul_spKClassChar k lam θ]; rfl
  rw [heq, sp_weylAlt_orthogonality k _ (spRhoWeight k) (spK_shifted_strictAnti hlam) (spK_shifted_pos lam)
    (fun _ _ _ => by unfold spRhoWeight; omega) (fun i => by unfold spRhoWeight; omega)]
  have hiff : (fun i : Fin k => lam i + (k - i.1)) = spRhoWeight k ↔ lam = 0 := by
    have h0 : spRhoWeight k = fun i : Fin k => (0 : Fin k → ℕ) i + (k - i.1) := funext fun i => by simp [spRhoWeight]
    rw [h0]; exact spK_shifted_eq_iff lam 0
  simp [hiff]

/-- Normalization of the `k`-dimensional `Sp(k)` Weyl torus integral: `spKWeylHaar k 1 = 1`. -/
theorem spKWeylHaar_one (k : ℕ) : spKWeylHaar k (fun _ => 1) = 1 := by
  simpa [spKClassChar_zero] using spKWeylHaar_classChar (k := k) 0 antitone_const

theorem spKWeylHaar_zero (k : ℕ) : spKWeylHaar k (fun _ => 0) = 0 := by
  simp [spKWeylHaar, torusInt, torusIntegral_zero_fun]

theorem spKWeylHaar_const_mul (k : ℕ) (c : ℂ) (g : (Fin k → ℝ) → ℂ) :
    spKWeylHaar k (fun θ => c * g θ) = c * spKWeylHaar k g := by
  unfold spKWeylHaar; simp_rw [mul_assoc, torusInt_const_mul]; ring

theorem spKWeylHaar_add (k : ℕ) {f g : (Fin k → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    spKWeylHaar k (fun θ => f θ + g θ) = spKWeylHaar k f + spKWeylHaar k g := by
  unfold spKWeylHaar torusInt; simp_rw [add_mul]
  have hf' : Continuous (fun θ => f θ * ((‖spWeylDenom k θ‖ ^ 2 : ℝ) : ℂ)) := hf.mul (continuous_spWeylDensityC k)
  have hg' : Continuous (fun θ => g θ * ((‖spWeylDenom k θ‖ ^ 2 : ℝ) : ℂ)) := hg.mul (continuous_spWeylDensityC k)
  rw [torusIntegral_add k hf' hg', mul_add]

theorem spKWeylHaar_sub (k : ℕ) {f g : (Fin k → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    spKWeylHaar k (fun θ => f θ - g θ) = spKWeylHaar k f - spKWeylHaar k g := by
  have hg' : Continuous (fun θ => (-1 : ℂ) * g θ) := continuous_const.mul hg
  rw [show (fun θ => f θ - g θ) = fun θ => f θ + (-1 : ℂ) * g θ from funext fun _ => by ring,
    spKWeylHaar_add k hf hg', spKWeylHaar_const_mul]; ring

theorem spKWeylHaar_finset_sum (k : ℕ) {ι : Type*} (S : Finset ι)
    (f : ι → (Fin k → ℝ) → ℂ) (hf : ∀ i ∈ S, Continuous (f i)) :
    spKWeylHaar k (fun θ => ∑ i ∈ S, f i θ) = ∑ i ∈ S, spKWeylHaar k (f i) := by
  unfold spKWeylHaar; simp_rw [Finset.sum_mul]
  rw [torusInt_finsetSum S (fun i θ => f i θ * ((‖spWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))
    (fun i hi => (hf i hi).mul (continuous_spWeylDensityC k)), Finset.mul_sum]

private lemma continuous_finCons_sp (k : ℕ) :
    Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) :=
  continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i

private lemma continuous_torusIntReal {X : Type*} [TopologicalSpace X] :
    ∀ (k : ℕ) {F : X → (Fin k → ℝ) → ℝ}, Continuous (Function.uncurry F) →
      Continuous (fun x => torusIntReal k (F x))
  | 0, _, hF => hF.comp (continuous_id.prodMk continuous_const)
  | k + 1, F, hF => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_torusIntReal k (F := fun (p : X × ℝ) v => F p.1 (Fin.cons p.2 v)) <|
        hF.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_finCons_sp k).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))) 0 (2 * Real.pi)

private lemma torusInt_ofReal :
    ∀ (k : ℕ) (w : (Fin k → ℝ) → ℝ), torusInt k (fun θ => (w θ : ℂ)) = ((torusIntReal k w : ℝ) : ℂ)
  | 0, _ => rfl
  | k + 1, w => by simp only [torusInt, torusIntegral, torusIntReal, torusInt_ofReal k, intervalIntegral.integral_ofReal]

private lemma torusIntReal_const_mul :
    ∀ (k : ℕ) (c : ℝ) (w : (Fin k → ℝ) → ℝ), torusIntReal k (fun θ => c * w θ) = c * torusIntReal k w
  | 0, _, _ => rfl
  | k + 1, c, w => by simp only [torusIntReal, torusIntReal_const_mul k c, intervalIntegral.integral_const_mul]

private lemma norm_torusInt_le_real :
    ∀ (k : ℕ) {f : (Fin k → ℝ) → ℂ} {w : (Fin k → ℝ) → ℝ},
      Continuous f → Continuous w → (∀ θ, ‖f θ‖ ≤ w θ) → ‖torusInt k f‖ ≤ torusIntReal k w
  | 0, _, _, _, _, hle => hle Fin.elim0
  | k + 1, f, w, hf, hw, hle => by
      have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hcf : Continuous (fun t : ℝ => torusInt k (fun v => f (Fin.cons t v))) :=
        continuous_torusIntegral k (hf.comp (continuous_finCons_sp k))
      have hcw : Continuous (fun t : ℝ => torusIntReal k (fun v => w (Fin.cons t v))) :=
        continuous_torusIntReal k (hw.comp (continuous_finCons_sp k))
      calc ‖torusInt (k + 1) f‖
          ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖torusInt k (fun v => f (Fin.cons t v))‖ :=
            intervalIntegral.norm_integral_le_integral_norm h2pi
        _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), torusIntReal k (fun v => w (Fin.cons t v)) :=
            intervalIntegral.integral_mono_on h2pi ((continuous_norm.comp hcf).intervalIntegrable _ _)
              (hcw.intervalIntegrable _ _) fun t _ =>
                norm_torusInt_le_real k (hf.comp ((continuous_finCons_sp k).comp (continuous_const.prodMk continuous_id)))
                  (hw.comp ((continuous_finCons_sp k).comp (continuous_const.prodMk continuous_id))) fun v => hle (Fin.cons t v)

theorem spKWeylHaar_ofReal (k : ℕ) (g : (Fin k → ℝ) → ℝ) :
    spKWeylHaar k (fun θ => (g θ : ℂ)) = ((spKWeylHaarReal k g : ℝ) : ℂ) := by
  unfold spKWeylHaar spKWeylHaarReal
  simp_rw [← Complex.ofReal_mul, torusInt_ofReal]; push_cast; rfl

private lemma torusIntReal_spWeylDensity (k : ℕ) :
    torusIntReal k (fun θ => ‖spWeylDenom k θ‖ ^ 2) = (2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k := by
  have h1 := spKWeylHaar_one k
  unfold spKWeylHaar at h1; simp only [one_mul, torusInt_ofReal] at h1
  have hden_ne : (2 ^ k * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero k two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
      (pow_ne_zero k (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hmul := congrArg (fun z : ℂ => ((2 ^ k * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k) * z) h1
  rw [← mul_assoc, mul_one_div_cancel hden_ne, one_mul, mul_one] at hmul
  exact Complex.ofReal_injective (by exact_mod_cast hmul)

/-- Exact sup-norm bound for `spKWeylHaar k`: if `g` is continuous and `∀ θ, ‖g θ‖ ≤ C`,
then `‖spKWeylHaar k g‖ ≤ C`. -/
theorem norm_spKWeylHaar_le (k : ℕ) {g : (Fin k → ℝ) → ℂ} (hg : Continuous g) {C : ℝ}
    (hbound : ∀ θ, ‖g θ‖ ≤ C) : ‖spKWeylHaar k g‖ ≤ C := by
  have hden_pos : (0 : ℝ) < (2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k := by
    have hf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k); positivity
  have hnorm_coeff : ‖(1 : ℂ) / ((2 ^ k * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)‖ =
      ((2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k)⁻¹ := by
    rw [show ((2 ^ k * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k) =
        (((2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k : ℝ) : ℂ) by push_cast; rfl,
      one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  have hinner : ‖torusInt k (fun θ => g θ * ((‖spWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))‖ ≤
      C * ((2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k) := by
    calc ‖torusInt k (fun θ => g θ * ((‖spWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))‖
        ≤ torusIntReal k (fun θ => C * ‖spWeylDenom k θ‖ ^ 2) :=
          norm_torusInt_le_real k (hg.mul (continuous_spWeylDensityC k))
            (continuous_const.mul (continuous_spWeylDensityReal k)) fun θ => by
              have hnn : 0 ≤ ‖spWeylDenom k θ‖ ^ 2 := sq_nonneg _
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
              exact mul_le_mul_of_nonneg_right (hbound θ) hnn
      _ = C * ((2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k) := by
          rw [torusIntReal_const_mul, torusIntReal_spWeylDensity k]
  calc ‖spKWeylHaar k g‖
      = ((2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k)⁻¹ *
          ‖torusInt k (fun θ => g θ * ((‖spWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))‖ := by
        rw [spKWeylHaar, norm_mul, hnorm_coeff]
    _ ≤ ((2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k)⁻¹ *
          (C * ((2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k)) :=
        mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hden_pos.le)
    _ = C := by field_simp [hden_pos.ne']

/-! ### 3. All-Rank `CompactSp k` Haar-Measure Weyl Integration and Schur Orthogonality -/

/-- **All-Rank (`k ≥ 1`) Mathlib Haar-Measure Weyl Integration Formula for `CompactSp k`**
(arbitrary bi-invariant Borel probability measure `μ`). -/
theorem compact_spK_haar_weyl_integration_measure {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (CompactSp k)) [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    [IsProbabilityMeasure μ] (f : CompactSp k → ℂ) (hcont : Continuous f)
    (hclass : ∀ V U : CompactSp k, f (V * U * V⁻¹) = f U) :
    ∫ U : CompactSp k, f U ∂μ = spKWeylHaar k (fun θ => f (spTorus k θ)) := by
  apply sub_eq_zero.mp; apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _); rw [zero_add]
  obtain ⟨S, c, happrox⟩ := spK_class_function_uniform_approx_by_chars k f hcont (fun g h => hclass h g) (half_pos hε)
  let h : CompactSp k → ℂ := fun U => ∑ lam ∈ S, c lam * spKClassChar k lam.1 U
  have hterm_cont : ∀ lam ∈ S, Continuous (fun U : CompactSp k => c lam * spKClassChar k lam.1 U) :=
    fun lam _ => continuous_const.mul (continuous_spKClassChar k lam.1)
  have hh_cont : Continuous h := continuous_finsetSum S hterm_cont
  have hf_tor : Continuous (fun θ : Fin k → ℝ => f (spTorus k θ)) := hcont.comp (continuous_spKTorus k)
  have hh_tor : Continuous (fun θ : Fin k → ℝ => h (spTorus k θ)) := hh_cont.comp (continuous_spKTorus k)
  have h_eq : ∫ U : CompactSp k, h U ∂μ = spKWeylHaar k (fun θ => h (spTorus k θ)) := by
    rw [integral_finsetSum S fun lam hlam => (hterm_cont lam hlam).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      spKWeylHaar_finset_sum k S (fun lam θ => c lam * spKClassChar k lam.1 (spTorus k θ))
        (fun lam hlam => (hterm_cont lam hlam).comp (continuous_spKTorus k))]
    exact Finset.sum_congr rfl fun lam _ => by
      rw [integral_const_mul, spKWeylHaar_const_mul, spK_haar_integral_classChar_measure hk lam.1 lam.2 μ,
        spKWeylHaar_classChar lam.1 lam.2]
  have hdiff : (∫ U : CompactSp k, f U ∂μ) - spKWeylHaar k (fun θ => f (spTorus k θ)) =
      (∫ U : CompactSp k, (f U - h U) ∂μ) - spKWeylHaar k (fun θ => f (spTorus k θ) - h (spTorus k θ)) := by
    rw [integral_sub (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      spKWeylHaar_sub k hf_tor hh_tor, h_eq]; ring
  rw [hdiff]
  have hH_le : ‖∫ U : CompactSp k, (f U - h U) ∂μ‖ ≤ ε / 2 := by
    simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall fun U => (happrox U).le)
  calc ‖(∫ U : CompactSp k, (f U - h U) ∂μ) - spKWeylHaar k (fun θ => f (spTorus k θ) - h (spTorus k θ))‖
      ≤ ‖∫ U : CompactSp k, (f U - h U) ∂μ‖ + ‖spKWeylHaar k (fun θ => f (spTorus k θ) - h (spTorus k θ))‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hH_le
        (norm_spKWeylHaar_le k (hf_tor.sub hh_tor) fun θ => (happrox (spTorus k θ)).le)
    _ = ε := add_halves ε

/-- **All-Rank (`k ≥ 1`) Mathlib Haar-Measure Weyl Integration Formula for `CompactSp k`:**
for every continuous class function `f : CompactSp k → ℂ`,
`∫ U, f U ∂(spKHaarMeasure k) = spKWeylHaar k (fun θ => f (spTorus k θ))`. -/
theorem compact_spK_haar_weyl_integration {k : ℕ} (hk : 1 ≤ k)
    (f : CompactSp k → ℂ) (hcont : Continuous f)
    (hclass : ∀ V U : CompactSp k, f (V * U * V⁻¹) = f U) :
    ∫ U : CompactSp k, f U ∂(spKHaarMeasure k) = spKWeylHaar k (fun θ => f (spTorus k θ)) :=
  compact_spK_haar_weyl_integration_measure hk (spKHaarMeasure k) f hcont hclass

/-- **All-Rank (`k ≥ 1`) Real-Valued Haar-Measure Weyl Integration Formula for `CompactSp k`.** -/
theorem compact_spK_haar_weyl_integration_real {k : ℕ} (hk : 1 ≤ k)
    (f : CompactSp k → ℝ) (hcont : Continuous f)
    (hclass : ∀ V U : CompactSp k, f (V * U * V⁻¹) = f U) :
    ∫ U : CompactSp k, f U ∂(spKHaarMeasure k) = spKWeylHaarReal k (fun θ => f (spTorus k θ)) := by
  apply Complex.ofReal_injective
  have hof : ((∫ U : CompactSp k, f U ∂(spKHaarMeasure k) : ℝ) : ℂ) =
      ∫ U : CompactSp k, (f U : ℂ) ∂(spKHaarMeasure k) :=
    (Complex.ofRealCLM.integral_comp_comm (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  rw [hof, compact_spK_haar_weyl_integration hk (fun U => (f U : ℂ)) (Complex.continuous_ofReal.comp hcont)
    (fun V U => congrArg Complex.ofReal (hclass V U)), spKWeylHaar_ofReal]

/-- **All-Rank (`k ≥ 1`) Haar-Measure Schur Character Orthogonality on `CompactSp k`**
(for Jacobi–Trudi class characters `spKClassChar k lam`). -/
theorem compact_spK_haar_schur_orthogonality {k : ℕ} (hk : 1 ≤ k)
    (lam₁ lam₂ : Fin k → ℕ) (hlam₁ : Antitone lam₁) (hlam₂ : Antitone lam₂) :
    ∫ U : CompactSp k, spKClassChar k lam₁ U * star (spKClassChar k lam₂ U) ∂(spKHaarMeasure k) =
      if lam₁ = lam₂ then (1 : ℂ) else 0 := by
  rw [compact_spK_haar_weyl_integration hk (fun U => spKClassChar k lam₁ U * star (spKClassChar k lam₂ U))
    ((continuous_spKClassChar k lam₁).mul (continuous_star.comp (continuous_spKClassChar k lam₂)))
    (fun V U => by rw [spKClassChar_conj, spKClassChar_conj])]
  unfold spKWeylHaar
  have heq : (fun θ : Fin k → ℝ => spKClassChar k lam₁ (spTorus k θ) * star (spKClassChar k lam₂ (spTorus k θ)) * ((‖spWeylDenom k θ‖ ^ 2 : ℝ) : ℂ)) =
      fun θ => spWeylAlt k (fun i => lam₁ i + (k - i.1)) θ * star (spWeylAlt k (fun i => lam₂ i + (k - i.1)) θ) := funext fun θ => by
    rw [show ((‖spWeylDenom k θ‖ ^ 2 : ℝ) : ℂ) = spWeylDenom k θ * star (spWeylDenom k θ) by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow],
      ← spKWeylDenom_mul_spKClassChar k lam₁ θ, ← spKWeylDenom_mul_spKClassChar k lam₂ θ, star_mul']; ring
  rw [heq, sp_weylAlt_orthogonality k _ _ (spK_shifted_strictAnti hlam₁) (spK_shifted_pos lam₁)
    (spK_shifted_strictAnti hlam₂) (spK_shifted_pos lam₂)]
  simp [spK_shifted_eq_iff]

/-- **All-Rank (`k ≥ 1`) Haar-Measure Irrep Character Orthogonality on `CompactSp k`**
(stated directly for `LinearMap.trace ℂ _ (spKGroupIrrep k hk lam hlam U)`). -/
theorem compact_spK_haar_irrep_char_orthogonality {k : ℕ} (hk : 1 ≤ k)
    (lam₁ lam₂ : Fin k → ℕ) (hlam₁ : Antitone lam₁) (hlam₂ : Antitone lam₂) :
    ∫ U : CompactSp k,
      LinearMap.trace ℂ (spKGroupIrrepSpace k lam₁) (spKGroupIrrep k hk lam₁ hlam₁ U) *
      star (LinearMap.trace ℂ (spKGroupIrrepSpace k lam₂) (spKGroupIrrep k hk lam₂ hlam₂ U)) ∂(spKHaarMeasure k) =
      if lam₁ = lam₂ then (1 : ℂ) else 0 := by
  simp_rw [← spKClassChar_eq_groupIrrep_trace hk lam₁ hlam₁, ← spKClassChar_eq_groupIrrep_trace hk lam₂ hlam₂]
  exact compact_spK_haar_schur_orthogonality hk lam₁ lam₂ hlam₁ hlam₂

end
end EverythingIsALie.CompactLie