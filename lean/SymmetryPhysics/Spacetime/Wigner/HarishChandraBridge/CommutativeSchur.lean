/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hilbert-Space Commutative Schur Lemma & Uniform Analytic Continuation

Provides the two general functional-analytic pillars underlying the Harish-Chandra
admissibility and `(𝔤, K)`-module bridge:

1. **Hilbert-Space Commutative Schur's Lemma (`hilbert_commutative_schur_finrank_le_one`):**
   Using the continuous functional calculus on `E →L[ℂ] E`, any bounded self-adjoint operator
   commuting with a topologically irreducible family `ℱ ⊆ E →L[ℂ] E` on a complex Hilbert space
   is a real scalar multiple of the identity; consequently, any commutative `*`-closed family
   acting topologically irreducibly on `E` forces `FiniteDimensional ℂ E` and
   `Module.finrank ℂ E ≤ 1`.
2. **Global Analytic Uniqueness (`analytic_eq_zero_of_derivs_zero`):**
   If a smooth curve `f : ℝ → ℂ` satisfies a uniform Cauchy bound
   `‖f^{(n)}(t)‖ ≤ C · M^n · n!` for all `n : ℕ` and `t : ℝ` and vanishes to all orders at `0`,
   then `f` vanishes identically on `ℝ`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open Complex MeasureTheory Filter
open scoped InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section

/-! ### Section 1: Hilbert-Space Commutative Schur's Lemma -/

/-- A family `ℱ` of bounded operators on a complex Hilbert space `E` acts topologically
irreducibly if every closed `ℱ`-invariant subspace is `⊥` or `⊤`. -/
def IsTopologicallyIrreducibleFamily {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ℱ : Set (E →L[ℂ] E)) : Prop :=
  ∀ S : Submodule ℂ E, IsClosed (S : Set E) → (∀ T ∈ ℱ, ∀ v ∈ S, T v ∈ S) → S = ⊥ ∨ S = ⊤

/-- **Self-Adjoint Schur's Lemma:** On a nontrivial complex Hilbert space `E`, any bounded
self-adjoint operator commuting with a topologically irreducible family `ℱ` is a real scalar
multiple of `1`. -/
theorem hilbert_selfAdjoint_commutant_scalar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {ℱ : Set (E →L[ℂ] E)} (hirr : IsTopologicallyIrreducibleFamily ℱ)
    {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hcomm : ∀ S ∈ ℱ, Commute A S) :
    ∃ c : ℝ, A = algebraMap ℝ (E →L[ℂ] E) c := by
  have hsub : (spectrum ℝ A).Subsingleton := by
    intro x₁ hx₁ x₂ hx₂
    by_contra hne
    wlog hlt : x₁ < x₂ generalizing x₁ x₂
    · exact this hx₂ hx₁ (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    let m : ℝ := (x₁ + x₂) / 2
    let f : ℝ → ℝ := fun t => max 0 (m - t)
    let g : ℝ → ℝ := fun t => max 0 (t - m)
    have hf_cont : Continuous f := continuous_const.max (continuous_const.sub continuous_id)
    have hg_cont : Continuous g := continuous_const.max (continuous_id.sub continuous_const)
    have hfg : f * g = 0 := funext fun t => by
      simp only [Pi.mul_apply, Pi.zero_apply, f, g]
      rcases le_total t m with h | h
      · rw [max_eq_left (sub_nonpos.mpr h), mul_zero]
      · rw [max_eq_left (sub_nonpos.mpr h), zero_mul]
    have hcf_ne : cfc f A ≠ 0 := by
      have hgr := IsGreatest.norm_cfc f A hf_cont.continuousOn hA
      have hpos : 0 < ‖f x₁‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        exact lt_of_lt_of_le (by dsimp [m]; linarith) (le_max_right 0 (m - x₁))
      have hle : ‖f x₁‖ ≤ ‖cfc f A‖ := hgr.2 ⟨x₁, hx₁, rfl⟩
      exact norm_pos_iff.mp (hpos.trans_le hle)
    have hcg_ne : cfc g A ≠ 0 := by
      have hgr := IsGreatest.norm_cfc g A hg_cont.continuousOn hA
      have hpos : 0 < ‖g x₂‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        exact lt_of_lt_of_le (by dsimp [m]; linarith) (le_max_right 0 (x₂ - m))
      have hle : ‖g x₂‖ ≤ ‖cfc g A‖ := hgr.2 ⟨x₂, hx₂, rfl⟩
      exact norm_pos_iff.mp (hpos.trans_le hle)
    have hprod : cfc f A * cfc g A = 0 := by
      rw [← cfc_mul f g A hf_cont.continuousOn hg_cont.continuousOn,
        show (fun x => f x * g x) = (0 : ℝ → ℝ) from hfg, cfc_zero ℝ A]
    let K : Submodule ℂ E := LinearMap.ker (cfc f A).toLinearMap
    have hK_cl : IsClosed (K : Set E) := by
      change IsClosed ((fun v : E => cfc f A v) ⁻¹' {0})
      exact isClosed_singleton.preimage (cfc f A).continuous
    have hK_inv : ∀ S ∈ ℱ, ∀ v ∈ K, S v ∈ K := fun S hS v hv => by
      change cfc f A (S v) = 0
      have hc : Commute (cfc f A) S := (hcomm S hS).cfc_real f
      have h1 : (cfc f A * S) v = (S * cfc f A) v := congr_arg (fun L : E →L[ℂ] E => L v) hc.eq
      change cfc f A (S v) = S (cfc f A v) at h1
      rw [h1, show cfc f A v = 0 from hv, map_zero]
    rcases hirr K hK_cl hK_inv with hbot | htop
    · obtain ⟨v, hv⟩ : ∃ v : E, cfc g A v ≠ 0 := by
        by_contra h; push Not at h; exact hcg_ne (ContinuousLinearMap.ext h)
      have hmem : cfc g A v ∈ K := by
        change cfc f A (cfc g A v) = 0
        have h1 := congr_arg (fun L : E →L[ℂ] E => L v) hprod
        simpa using h1
      exact hv ((Submodule.mem_bot ℂ).mp (hbot ▸ hmem))
    · apply hcf_ne; ext v
      have hmem : v ∈ K := htop ▸ Submodule.mem_top
      exact hmem
  have hne : (spectrum ℝ A).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty A hA
  obtain ⟨c, hc⟩ := hne
  have hspec_eq : spectrum ℝ A = {c} := Set.Subset.antisymm (fun x hx => hsub hx hc) (Set.singleton_subset_iff.mpr hc)
  refine ⟨c, ?_⟩
  have hdiff : cfc (fun x : ℝ => x - c) A = A - algebraMap ℝ (E →L[ℂ] E) c := by
    rw [cfc_sub (fun x : ℝ => x) (fun _ : ℝ => c) A continuousOn_id continuousOn_const,
      cfc_id' ℝ A, cfc_const c A]
  have hgr := IsGreatest.norm_cfc (fun x : ℝ => x - c) A (continuous_id.sub continuous_const).continuousOn hA
  have hnorm0 : ‖cfc (fun x : ℝ => x - c) A‖ = 0 := by
    obtain ⟨x, hx, hxeq⟩ := hgr.1
    rw [hspec_eq, Set.mem_singleton_iff] at hx
    subst hx; simpa using hxeq.symm
  rw [hdiff, norm_eq_zero, sub_eq_zero] at hnorm0
  exact hnorm0

/-- **Hilbert-Space Commutative Schur's Lemma:** Any commutative `*`-closed family `ℱ` of bounded
operators acting topologically irreducibly on a complex Hilbert space `E` forces
`FiniteDimensional ℂ E` and `Module.finrank ℂ E ≤ 1`. -/
theorem hilbert_commutative_schur_finrank_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    {ℱ : Set (E →L[ℂ] E)} (hirr : IsTopologicallyIrreducibleFamily ℱ)
    (hcomm : ∀ T₁ ∈ ℱ, ∀ T₂ ∈ ℱ, Commute T₁ T₂)
    (hstar : ∀ T ∈ ℱ, star T ∈ ℱ) :
    FiniteDimensional ℂ E ∧ Module.finrank ℂ E ≤ 1 := by
  by_cases hnt : Nontrivial E
  · have hscalar : ∀ T ∈ ℱ, ∃ z : ℂ, T = z • (1 : E →L[ℂ] E) := fun T hT => by
      let A : E →L[ℂ] E := (1 / 2 : ℝ) • (T + star T)
      let B : E →L[ℂ] E := (-(I / 2 : ℂ)) • (T - star T)
      have hA_sa : IsSelfAdjoint A := by
        show star A = A
        simp only [A, star_smul, star_add, star_star, star_trivial, add_comm]
      have hB_sa : IsSelfAdjoint B := by
        show star B = B
        simp only [B, star_smul, star_sub, star_star]
        have hst : star (-(I / 2 : ℂ)) = (I / 2 : ℂ) := by
          simp; ring
        rw [hst, ← neg_sub T (star T), smul_neg, ← neg_smul]
      have hA_comm : ∀ S ∈ ℱ, Commute A S := fun S hS =>
        ((hcomm T hT S hS).add_left (hcomm (star T) (hstar T hT) S hS)).smul_left _
      have hB_comm : ∀ S ∈ ℱ, Commute B S := fun S hS =>
        ((hcomm T hT S hS).sub_left (hcomm (star T) (hstar T hT) S hS)).smul_left _
      obtain ⟨a, ha⟩ := hilbert_selfAdjoint_commutant_scalar hirr hA_sa hA_comm
      obtain ⟨b, hb⟩ := hilbert_selfAdjoint_commutant_scalar hirr hB_sa hB_comm
      refine ⟨(a : ℂ) + I * (b : ℂ), ?_⟩
      have hdecomp : T = A + I • B := by
        ext v
        simp only [A, B, add_apply, smul_apply, sub_apply]
        rw [show (1 / 2 : ℝ) • (T v + (star T) v) = ((1 / 2 : ℝ) : ℂ) • (T v + (star T) v) by
          rw [Complex.coe_smul], smul_smul,
          show I * -(I / 2) = (1 / 2 : ℂ) by linear_combination -(1 / 2 : ℂ) * Complex.I_sq]
        push_cast; module
      rw [hdecomp, ha, hb]
      ext v
      simp only [Algebra.algebraMap_eq_smul_one, add_apply, smul_apply, one_apply_eq_self]
      rw [← Complex.coe_smul, ← Complex.coe_smul, add_smul, mul_smul]
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    let L : Submodule ℂ E := Submodule.span ℂ ({v₀} : Set E)
    have hL_cl : IsClosed (L : Set E) := Submodule.closed_of_finiteDimensional L
    have hL_inv : ∀ T ∈ ℱ, ∀ v ∈ L, T v ∈ L := fun T hT v hv => by
      obtain ⟨z, hz⟩ := hscalar T hT
      rw [hz]; exact L.smul_mem z hv
    have hL_ne : L ≠ ⊥ := fun hbot => hv₀ ((Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton v₀)))
    have hL_top : L = ⊤ := (hirr L hL_cl hL_inv).resolve_left hL_ne
    have hfin : FiniteDimensional ℂ E := by
      have : FiniteDimensional ℂ L := inferInstance
      exact Module.Finite.equiv (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ L hL_top.symm)).symm
    refine ⟨hfin, ?_⟩
    have hrank : Module.finrank ℂ L = Module.finrank ℂ E := by rw [hL_top, finrank_top]
    rw [← hrank, finrank_span_singleton hv₀]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩

/-! ### Section 2: Integral Taylor Remainder & Global Analytic Uniqueness -/

/-- Exact integral Taylor remainder formula for a sequence of successive derivatives `f : ℕ → ℝ → ℂ`. -/
lemma taylor_integral_remainder (f : ℕ → ℝ → ℂ)
    (hf : ∀ n t, HasDerivAt (f n) (f (n + 1) t) t) (a t : ℝ) :
    ∀ N : ℕ, f 0 t - ∑ k ∈ Finset.range (N + 1),
        ((((t - a) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) * f k a =
      ∫ s in a..t, ((((t - s) ^ N / (N.factorial : ℝ) : ℝ) : ℂ)) * f (N + 1) s := by
  have hcont : ∀ n, Continuous (f n) := fun n => continuous_iff_continuousAt.mpr fun x => (hf n x).continuousAt
  intro N
  induction N with
  | zero =>
    rw [Finset.sum_range_one]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one, one_mul]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf 0 s)
      ((hcont 1).intervalIntegrable a t)).symm
  | succ N ih =>
    let u : ℝ → ℂ := fun s => (((-(t - s) ^ (N + 1) / ((N + 1).factorial : ℝ) : ℝ) : ℂ))
    let u' : ℝ → ℂ := fun s => ((((t - s) ^ N / (N.factorial : ℝ) : ℝ) : ℂ))
    have hu_deriv : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s => by
      have h1 : HasDerivAt (fun x : ℝ => t - x) (-1 : ℝ) s := by
        simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
      have h2 : HasDerivAt (fun x : ℝ => -(t - x) ^ (N + 1) / ((N + 1).factorial : ℝ))
          ((t - s) ^ N / (N.factorial : ℝ)) s := by
        have hp := ((h1.pow (N + 1)).neg).div_const (((N + 1).factorial : ℝ))
        have heq_val : -(((N + 1 : ℕ) : ℝ) * (t - s) ^ (N + 1 - 1) * (-1)) / ((N + 1).factorial : ℝ) =
            (t - s) ^ N / (N.factorial : ℝ) := by
          have hfac : ((N + 1).factorial : ℝ) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
          have hNf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
          rw [hfac, Nat.add_sub_cancel]; field_simp [hN1, hNf]
        rw [heq_val] at hp
        exact hp
      exact h2.ofReal_comp
    have hu'_cont : Continuous u' :=
      Complex.continuous_ofReal.comp (((continuous_const.sub continuous_id).pow N).div_const _)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := t) (u := u) (v := f (N + 1)) (u' := u') (v' := f (N + 2))
      (fun s _ => hu_deriv s) (fun s _ => hf (N + 1) s)
      (hu'_cont.intervalIntegrable a t) ((hcont (N + 2)).intervalIntegrable a t)
    have hstep : ∫ s in a..t, u' s * f (N + 1) s =
        ((((t - a) ^ (N + 1) / ((N + 1).factorial : ℝ) : ℝ) : ℂ)) * f (N + 1) a +
        ∫ s in a..t, ((((t - s) ^ (N + 1) / ((N + 1).factorial : ℝ) : ℝ) : ℂ)) * f (N + 2) s := by
      have hut : u t = 0 := by simp [u, zero_pow (Nat.succ_ne_zero N)]
      have hua : -u a = ((((t - a) ^ (N + 1) / ((N + 1).factorial : ℝ) : ℝ) : ℂ)) := by
        simp only [u, neg_div, Complex.ofReal_neg, neg_neg]
      have hneg_int : -(∫ s in a..t, u s * f (N + 2) s) =
          ∫ s in a..t, ((((t - s) ^ (N + 1) / ((N + 1).factorial : ℝ) : ℝ) : ℂ)) * f (N + 2) s := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [u, neg_div, Complex.ofReal_neg, neg_mul, neg_neg]
      have hlin : ∫ s in a..t, u' s * f (N + 1) s =
          (u t * f (N + 1) t - u a * f (N + 1) a) - ∫ s in a..t, u s * f (N + 2) s := by
        linear_combination hibp
      rw [hlin, hut, zero_mul, zero_sub, ← neg_mul, hua, sub_eq_add_neg, hneg_int]
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
    change (∫ s in a..t, u' s * f (N + 1) s) -
      ((((t - a) ^ (N + 1) / ((N + 1).factorial : ℝ) : ℝ) : ℂ)) * f (N + 1) a = _
    rw [hstep, add_sub_cancel_left]

/-- **Global Analytic Uniqueness:** If `f : ℕ → ℝ → ℂ` satisfies `f (n + 1) = (f n)'` everywhere,
a uniform Cauchy growth bound `‖f n t‖ ≤ C · M^n · n!`, and `f n 0 = 0` for all `n`, then
`f 0 t = 0` for every `t : ℝ`. -/
theorem analytic_eq_zero_of_derivs_zero (f : ℕ → ℝ → ℂ)
    (hf : ∀ n t, HasDerivAt (f n) (f (n + 1) t) t)
    {M C : ℝ} (hM : 0 < M) (hC : 0 ≤ C)
    (hbound : ∀ n t, ‖f n t‖ ≤ C * M ^ n * (n.factorial : ℝ))
    (hzero : ∀ n, f n 0 = 0) (t : ℝ) :
    f 0 t = 0 := by
  have hlocal : ∀ a x : ℝ, (∀ n, f n a = 0) → |x - a| ≤ 1 / (2 * M) → f 0 x = 0 := fun a x ha hdist => by
    refine norm_le_zero_iff.mp ?_
    have hrem_bound : ∀ N : ℕ, ‖f 0 x‖ ≤ C * (N + 1 : ℝ) * (1 / 2 : ℝ) ^ (N + 1) := fun N => by
      have hrem := taylor_integral_remainder f hf a x N
      have hsum0 : ∑ k ∈ Finset.range (N + 1),
          ((((x - a) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) * f k a = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [ha k, mul_zero]
      rw [hsum0, sub_zero] at hrem
      rw [hrem]
      have hdom : ∀ s ∈ Set.uIoc a x,
          ‖((((x - s) ^ N / (N.factorial : ℝ) : ℝ) : ℂ)) * f (N + 1) s‖ ≤
            (|x - a| ^ N / (N.factorial : ℝ)) * (C * M ^ (N + 1) * ((N + 1).factorial : ℝ)) := fun s hs => by
        have hxs : |x - s| ≤ |x - a| := by
          rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr (h1.le.trans h2))]; linarith
          · rw [abs_of_nonpos (sub_nonpos.mpr h1.le), abs_of_nonpos (sub_nonpos.mpr (h1.le.trans h2))]; linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos N) : (0 : ℝ) < (N.factorial : ℝ))]
        exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxs N) (Nat.cast_nonneg _))
          (hbound (N + 1) s) (norm_nonneg _) (div_nonneg (pow_nonneg (abs_nonneg _) N) (Nat.cast_nonneg _))
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hdom
      have hfac : ((N + 1).factorial : ℝ) / (N.factorial : ℝ) = (N + 1 : ℝ) := by
        rw [Nat.factorial_succ]; push_cast
        exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
      have hMxa : M * |x - a| ≤ 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hdist hM.le
        rwa [show M * (1 / (2 * M)) = 1 / 2 by field_simp [hM.ne']] at h1
      have hcalc : (|x - a| ^ N / (N.factorial : ℝ)) * (C * M ^ (N + 1) * ((N + 1).factorial : ℝ)) * |x - a| =
          C * (N + 1 : ℝ) * (M * |x - a|) ^ (N + 1) := by
        rw [mul_pow, pow_succ, ← hfac]; ring
      rw [hcalc] at hint
      exact hint.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hM.le (abs_nonneg _)) hMxa (N + 1))
        (mul_nonneg hC (by positivity)))
    have htend : Tendsto (fun N : ℕ => C * ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ (N + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ (N + 1)) atTop (nhds 0) := by
        have hpow := tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        have hshift := hpow.comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def, pow_one, Nat.cast_add, Nat.cast_one] using hshift
      simpa [mul_assoc] using h1.const_mul C
    exact ge_of_tendsto' htend hrem_bound
  have hderiv_ball : ∀ (a r : ℝ), 0 < r → (∀ x, |x - a| < r → f 0 x = 0) → ∀ n, f n a = 0 := by
    intro a r hr hball n
    suffices ∀ k : ℕ, ∀ x, |x - a| < r → f k x = 0 from this n a (by simpa using hr)
    intro k; induction k with
    | zero => exact hball
    | succ k ih =>
      intro x hx
      have hopen : IsOpen {y : ℝ | |y - a| < r} := isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
      have hev : f k =ᶠ[nhds x] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => ih y hy
      have h0 : HasDerivAt (f k) 0 x := (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev
      exact (hf k x).unique h0
  let r : ℝ := 1 / (4 * M)
  have hr_pos : 0 < r := by positivity
  have hind : ∀ m : ℕ, ∀ x : ℝ, |x| < (m + 1 : ℝ) * r → f 0 x = 0 := fun m => by
    induction m with
    | zero =>
      intro x hx
      refine hlocal 0 x hzero ?_
      rw [sub_zero]
      have h1 : r ≤ 1 / (2 * M) := by dsimp [r]; field_simp [hM.ne']; norm_num
      have hx' : |x| < r := by simpa using hx
      linarith
    | succ m ih =>
      intro x hx
      rcases lt_or_ge |x| ((m + 1 : ℝ) * r) with hlt | hge
      · exact ih x hlt
      · let a : ℝ := if 0 ≤ x then (m + 1 / 2 : ℝ) * r else -((m + 1 / 2 : ℝ) * r)
        have ha_ball : ∀ y, |y - a| < r / 2 → f 0 y = 0 := fun y hy => ih y (by
          have h1 : |a| = (m + 1 / 2 : ℝ) * r := by
            dsimp [a]; split_ifs
            · exact abs_of_pos (by positivity)
            · rw [abs_neg]; exact abs_of_pos (by positivity)
          have htri : |y| ≤ |y - a| + |a| := by simpa using abs_add_le (y - a) a
          linarith)
        have hxa : |x - a| ≤ 1 / (2 * M) := by
          have h2r : 2 * r = 1 / (2 * M) := by dsimp [r]; field_simp [hM.ne']; ring
          rw [← h2r]
          dsimp [a]
          split_ifs with hx0
          · rw [abs_of_nonneg hx0] at hge hx
            rw [abs_of_nonneg (by nlinarith : 0 ≤ x - (m + 1 / 2 : ℝ) * r)]
            have hcast : ((m + 1 : ℕ) + 1 : ℝ) = (m : ℝ) + 2 := by push_cast; ring
            rw [hcast] at hx; linarith
          · push Not at hx0
            rw [abs_of_neg hx0] at hge hx
            rw [sub_neg_eq_add, abs_of_nonpos (by nlinarith : x + (m + 1 / 2 : ℝ) * r ≤ 0)]
            have hcast : ((m + 1 : ℕ) + 1 : ℝ) = (m : ℝ) + 2 := by push_cast; ring
            rw [hcast] at hx; linarith
        exact hlocal a x (hderiv_ball a (r / 2) (by positivity) ha_ball) hxa
  obtain ⟨m, hm⟩ := exists_nat_gt (|t| / r)
  refine hind m t ?_
  have h1 := (div_lt_iff₀ hr_pos).mp hm
  linarith

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
