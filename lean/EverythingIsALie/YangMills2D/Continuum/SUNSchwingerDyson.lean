/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.TemporalTransfer
import EverythingIsALie.YangMills2D.Continuum.FierzIdentities
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Exact All-`N` `SU(N)` One-Parameter Subgroups, Schwinger–Dyson Identity, and Fierz Decomposition

Constructs explicit smooth one-parameter subgroups `suNExpGen N a s : CompactSU N` tangent to
`i • suNGen N a` for every orthonormal traceless Hermitian generator `a : SUNGenIdx N`
(`Tr(T^a T^b) = (1 / 2) δ_{ab}`), and proves:

1. **Exact All-`N` (`N ≥ 1`) Single-Plaquette Schwinger–Dyson Identity (`suN_plaq_schwinger_dyson`):**
   `((N² - 1) / (2 N)) ∫ exp(κ Re Tr U) Re Tr U dμ = κ ∫ exp(κ Re Tr U) ∑_a (Im Tr(T^a U))² dμ`.
2. **Exact All-`N` (`N ≥ 2`) Fierz Remainder Identity (`suN_fierz_im_sq_identity`):**
   `N - Re Tr U - ∑_a (Im Tr(T^a U))² = (1 / 8) Re Tr((2 I - U - Uᴴ)²) + (1 / (2 N)) (Im Tr U)²`.
-/

namespace EverythingIsALie.YangMills2D.GrossWittenWadia
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped BigOperators Matrix Real ENNReal
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.YangMills2D.FierzIdentities MeasureTheory

noncomputable section

/-! ### 1. Explicit Smooth One-Parameter Subgroups and Exact All-`N` Schwinger–Dyson Identity -/

private lemma suNCartanGen_diag_im_zero {N : ℕ} (m : Fin (N - 1)) (r : Fin N) :
    (suNCartanGen m r r).im = 0 := by
  have h := congrArg Complex.im (congrFun (congrFun (suNGen_isHermitian N (Sum.inl m)) r) r)
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, suNGen] at h
  linarith

private lemma suNCartanGen_diag_conj {N : ℕ} (m : Fin (N - 1)) (r : Fin N) :
    starRingEnd ℂ (suNCartanGen m r r) = suNCartanGen m r r :=
  Complex.conj_eq_iff_im.mpr (suNCartanGen_diag_im_zero m r)

private lemma suNCartanGen_offDiag {N : ℕ} (m : Fin (N - 1)) {i j : Fin N} (hij : i ≠ j) :
    suNCartanGen m i j = 0 := by simp [suNCartanGen, hij]

private def suNExpCartan {N : ℕ} (m : Fin (N - 1)) (s : ℝ) : CompactSU N :=
  ⟨Matrix.diagonal (fun r => Complex.exp (Complex.I * (s : ℂ) * suNCartanGen m r r)), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]; refine ⟨?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hstar (k : Fin N) :
          star (Matrix.diagonal (fun r => Complex.exp (Complex.I * (s : ℂ) * suNCartanGen m r r))) k j =
            if k = j then Complex.exp (-(Complex.I * (s : ℂ) * suNCartanGen m k k)) else 0 := by
        rw [Matrix.star_apply]
        by_cases hkj : k = j
        · subst hkj
          rw [Matrix.diagonal_apply_eq, if_pos rfl, Complex.star_def, ← Complex.exp_conj,
            map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, suNCartanGen_diag_conj]
          congr 1; ring
        · simp [Matrix.diagonal, hkj, Ne.symm hkj]
      rw [Finset.sum_eq_single i (fun k _ hki => by simp [Matrix.diagonal, Ne.symm hki])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Matrix.diagonal_apply_eq, hstar i]
      by_cases hij : i = j
      · subst hij; simp [← Complex.exp_add]
      · simp [hij]
    · rw [Matrix.det_diagonal, ← Complex.exp_sum]
      have htr : ∑ r : Fin N, Complex.I * (s : ℂ) * suNCartanGen m r r = 0 := by
        rw [← Finset.mul_sum]
        have h0 : ∑ r : Fin N, suNCartanGen m r r = 0 := suNGen_trace_zero N (Sum.inl m)
        rw [h0, mul_zero]
      rw [htr, Complex.exp_zero]⟩

private lemma suNBlock_sym_norm (s : ℝ) :
    (Real.cos (s / 2) : ℂ) * star (Real.cos (s / 2) : ℂ) +
      (Complex.I * (Real.sin (s / 2) : ℂ)) * star (Complex.I * (Real.sin (s / 2) : ℂ)) = 1 := by
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have h : (Real.cos (s / 2) : ℂ) ^ 2 + (Real.sin (s / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (s / 2)
  linear_combination h - (Real.sin (s / 2) : ℂ) ^ 2 * Complex.I_sq

private lemma suNBlock_anti_norm (s : ℝ) :
    (Real.cos (s / 2) : ℂ) * star (Real.cos (s / 2) : ℂ) +
      (Real.sin (s / 2) : ℂ) * star (Real.sin (s / 2) : ℂ) = 1 := by
  simp only [Complex.star_def, Complex.conj_ofReal]
  have h : (Real.cos (s / 2) : ℂ) ^ 2 + (Real.sin (s / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (s / 2)
  linear_combination h

/-- Explicit smooth one-parameter subgroup `s ↦ exp(i s T^a) ∈ CompactSU N` for every `a : SUNGenIdx N`. -/
def suNExpGen (N : ℕ) : SUNGenIdx N → ℝ → CompactSU N
  | Sum.inl m, s => suNExpCartan m s
  | Sum.inr (Sum.inl pq), s =>
      suNBlock pq.1.1 pq.1.2 (ne_of_lt pq.2) (Real.cos (s / 2) : ℂ) (Complex.I * (Real.sin (s / 2) : ℂ)) (suNBlock_sym_norm s)
  | Sum.inr (Sum.inr pq), s =>
      suNBlock pq.1.1 pq.1.2 (ne_of_lt pq.2) (Real.cos (s / 2) : ℂ) (Real.sin (s / 2) : ℂ) (suNBlock_anti_norm s)

theorem suNExpGen_zero (N : ℕ) (a : SUNGenIdx N) : suNExpGen N a 0 = 1 := by
  rcases a with m | ⟨⟨p, q⟩, hpq⟩ | ⟨⟨p, q⟩, hpq⟩ <;> apply Subtype.ext <;> ext i j
  · by_cases hij : i = j <;> simp [suNExpGen, suNExpCartan, hij]
  · have hne : p ≠ q := ne_of_lt hpq
    simp only [suNExpGen, suNBlock, Matrix.of_apply, zero_div, Real.cos_zero, Real.sin_zero,
      Complex.ofReal_one, Complex.ofReal_zero, mul_zero, star_zero, neg_zero, star_one, OneMemClass.coe_one, Matrix.one_apply]
    by_cases h1 : i = p ∧ j = p
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · by_cases h2 : i = p ∧ j = q
      · rcases h2 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
      · by_cases h3 : i = q ∧ j = p
        · rcases h3 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
        · by_cases h4 : i = q ∧ j = q
          · rcases h4 with ⟨rfl, rfl⟩; simp [hne.symm]
          · simp [h1, h2, h3, h4]
  · have hne : p ≠ q := ne_of_lt hpq
    simp only [suNExpGen, suNBlock, Matrix.of_apply, zero_div, Real.cos_zero, Real.sin_zero,
      Complex.ofReal_one, Complex.ofReal_zero, star_zero, neg_zero, star_one, OneMemClass.coe_one, Matrix.one_apply]
    by_cases h1 : i = p ∧ j = p
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · by_cases h2 : i = p ∧ j = q
      · rcases h2 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
      · by_cases h3 : i = q ∧ j = p
        · rcases h3 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
        · by_cases h4 : i = q ∧ j = q
          · rcases h4 with ⟨rfl, rfl⟩; simp [hne.symm]
          · simp [h1, h2, h3, h4]

private lemma hasDerivAt_cos_half (s : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.cos (t / 2) : ℂ)) ((-(Real.sin (s / 2) / 2) : ℝ) : ℂ) s := by
  have h1 : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-(Real.sin (s / 2) / 2)) s := by
    have h := (Real.hasDerivAt_cos (s / 2)).comp s ((hasDerivAt_id s).div_const 2)
    exact h.congr_deriv (by ring)
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1

private lemma hasDerivAt_sin_half (s : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.sin (t / 2) : ℂ)) ((Real.cos (s / 2) / 2 : ℝ) : ℂ) s := by
  have h1 : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (s / 2) / 2) s := by
    have h := (Real.hasDerivAt_sin (s / 2)).comp s ((hasDerivAt_id s).div_const 2)
    exact h.congr_deriv (by ring)
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1

private lemma hasDerivAt_suNBlock_offDiag {N : ℕ} (p q : Fin N) (hpq : p ≠ q)
    (a b : ℝ → ℂ) (a' b' : ℂ) (h : ∀ t, a t * star (a t) + b t * star (b t) = 1)
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    (ha_star : HasDerivAt (fun t => star (a t)) (star a') s)
    (hb_star : HasDerivAt (fun t => -(star (b t))) (-(star b')) s) (i j : Fin N) :
    HasDerivAt (fun t : ℝ => (suNBlock p q hpq (a t) (b t) (h t)).1 i j)
      (if i = p ∧ j = p then a' else if i = p ∧ j = q then b' else if i = q ∧ j = p then -(star b')
        else if i = q ∧ j = q then star a' else 0) s := by
  simp only [suNBlock, Matrix.of_apply]
  by_cases h1 : i = p ∧ j = p
  · rcases h1 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; exact ha
  · by_cases h2 : i = p ∧ j = q
    · rcases h2 with ⟨rfl, rfl⟩; simp only [hpq.symm, and_self, and_false, ↓reduceIte]; exact hb
    · by_cases h3 : i = q ∧ j = p
      · rcases h3 with ⟨rfl, rfl⟩; simp only [hpq.symm, and_self, false_and, ↓reduceIte]; exact hb_star
      · by_cases h4 : i = q ∧ j = q
        · rcases h4 with ⟨rfl, rfl⟩; simp only [hpq.symm, and_self, and_false, false_and, ↓reduceIte]; exact ha_star
        · simp only [h1, h2, h3, h4, ↓reduceIte]; exact hasDerivAt_const s _

/-- Exact entrywise derivative `d/ds (suNExpGen N a s) = (suNExpGen N a s) * (i • suNGen N a)`. -/
theorem hasDerivAt_suNExpGen_entry (N : ℕ) (a : SUNGenIdx N) (s : ℝ) (i j : Fin N) :
    HasDerivAt (fun t : ℝ => (suNExpGen N a t).1 i j)
      (((suNExpGen N a s).1 * (Complex.I • suNGen N a)) i j) s := by
  rcases a with m | ⟨⟨p, q⟩, hpq⟩ | ⟨⟨p, q⟩, hpq⟩
  · simp only [suNExpGen, suNExpCartan, suNGen, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun k _ hki => by simp [Matrix.diagonal, Ne.symm hki])
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * suNCartanGen m i i)
          (Complex.I * suNCartanGen m i i) s := by
        simpa [mul_comm, mul_assoc] using
          ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).mul_const (suNCartanGen m i i)
      simpa [mul_comm, mul_assoc] using hlin.cexp
    · simp only [Matrix.diagonal_apply_ne _ hij, suNCartanGen_offDiag m hij, mul_zero]
      exact hasDerivAt_const s 0
  · have hne : p ≠ q := ne_of_lt hpq
    have hmul :
        (((suNExpGen N (Sum.inr (Sum.inl ⟨(p, q), hpq⟩)) s).1 *
          (Complex.I • suNGen N (Sum.inr (Sum.inl ⟨(p, q), hpq⟩)))) i j) =
        if i = p ∧ j = p then ((-(Real.sin (s / 2) / 2) : ℝ) : ℂ)
        else if i = p ∧ j = q then Complex.I * ((Real.cos (s / 2) / 2 : ℝ) : ℂ)
        else if i = q ∧ j = p then -(star (Complex.I * ((Real.cos (s / 2) / 2 : ℝ) : ℂ)))
        else if i = q ∧ j = q then star ((-(Real.sin (s / 2) / 2) : ℝ) : ℂ) else 0 := by
      rw [Matrix.mul_apply]
      have hT (k : Fin N) :
          (Complex.I • suNGen N (Sum.inr (Sum.inl ⟨(p, q), hpq⟩))) k j =
            (if k = p ∧ j = q then Complex.I * (1 / 2 : ℂ) else 0) +
            (if k = q ∧ j = p then Complex.I * (1 / 2 : ℂ) else 0) := by
        simp [suNGen, offDiagSymGen, offDiagGen, mul_add]
      simp_rw [hT]
      by_cases hjq : j = q
      · rw [hjq]
        rw [Finset.sum_eq_single p (fun k _ hkp => by simp [hkp, hne.symm]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [hne.symm, and_self, and_false, ↓reduceIte, add_zero, suNExpGen, suNBlock, Matrix.of_apply,
          Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
        by_cases hip : i = p
        · rw [hip]; simp only [and_self, ↓reduceIte]; push_cast; ring
        · by_cases hiq : i = q
          · rw [hiq]; simp only [hne.symm, and_self, false_and, ↓reduceIte]; push_cast
            linear_combination (Complex.sin ((s : ℂ) / 2) / 2) * Complex.I_sq
          · simp [hip, hiq]
      · by_cases hjp : j = p
        · rw [hjp]
          rw [Finset.sum_eq_single q (fun k _ hkq => by simp [hkq, hne]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [hne, and_self, and_false, ↓reduceIte, zero_add, suNExpGen, suNBlock, Matrix.of_apply,
            Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
          by_cases hip : i = p
          · rw [hip]; simp only [hne.symm, and_self, and_false, ↓reduceIte]; push_cast
            linear_combination (Complex.sin ((s : ℂ) / 2) / 2) * Complex.I_sq
          · by_cases hiq : i = q
            · rw [hiq]; simp only [hne.symm, and_self, and_false, false_and, ↓reduceIte]; push_cast; ring
            · simp [hip, hiq]
        · rw [Finset.sum_eq_zero fun k _ => by simp [hjp, hjq]]; simp [hjp, hjq]
    rw [hmul]
    refine hasDerivAt_suNBlock_offDiag p q hne (fun t => (Real.cos (t / 2) : ℂ))
      (fun t => Complex.I * (Real.sin (t / 2) : ℂ)) _ _ suNBlock_sym_norm (hasDerivAt_cos_half s)
      ((hasDerivAt_sin_half s).const_mul Complex.I) ?_ ?_ i j
    · simp only [Complex.star_def, Complex.conj_ofReal]; exact hasDerivAt_cos_half s
    · simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
      exact (hasDerivAt_sin_half s).const_mul Complex.I
  · have hne : p ≠ q := ne_of_lt hpq
    have hmul :
        (((suNExpGen N (Sum.inr (Sum.inr ⟨(p, q), hpq⟩)) s).1 *
          (Complex.I • suNGen N (Sum.inr (Sum.inr ⟨(p, q), hpq⟩)))) i j) =
        if i = p ∧ j = p then ((-(Real.sin (s / 2) / 2) : ℝ) : ℂ)
        else if i = p ∧ j = q then ((Real.cos (s / 2) / 2 : ℝ) : ℂ)
        else if i = q ∧ j = p then -(star ((Real.cos (s / 2) / 2 : ℝ) : ℂ))
        else if i = q ∧ j = q then star ((-(Real.sin (s / 2) / 2) : ℝ) : ℂ) else 0 := by
      rw [Matrix.mul_apply]
      have hT (k : Fin N) :
          (Complex.I • suNGen N (Sum.inr (Sum.inr ⟨(p, q), hpq⟩))) k j =
            (if k = p ∧ j = q then (1 / 2 : ℂ) else 0) +
            (if k = q ∧ j = p then -(1 / 2 : ℂ) else 0) := by
        simp only [Matrix.smul_apply, smul_eq_mul, suNGen, offDiagAntiGen, offDiagGen, Matrix.of_apply,
          star_neg, star_div₀, Complex.star_def, Complex.conj_I, star_ofNat, mul_add]
        have h1 : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by linear_combination -(1 / 2 : ℂ) * Complex.I_sq
        have h2 : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by linear_combination -(1 / 2 : ℂ) * Complex.I_sq
        by_cases ha : k = p ∧ j = q
        · rcases ha with ⟨rfl, rfl⟩; simp [hne, h1]
        · by_cases hb : k = q ∧ j = p
          · rcases hb with ⟨rfl, rfl⟩; simp [hne.symm, h2]
          · simp [ha, hb]
      simp_rw [hT]
      by_cases hjq : j = q
      · rw [hjq]
        rw [Finset.sum_eq_single p (fun k _ hkp => by simp [hkp, hne.symm]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [hne.symm, and_self, and_false, ↓reduceIte, add_zero, suNExpGen, suNBlock, Matrix.of_apply,
          Complex.star_def, Complex.conj_ofReal]
        by_cases hip : i = p
        · rw [hip]; simp only [and_self, ↓reduceIte]; push_cast; ring
        · by_cases hiq : i = q
          · rw [hiq]; simp only [hne.symm, and_self, false_and, ↓reduceIte]; push_cast; ring
          · simp [hip, hiq]
      · by_cases hjp : j = p
        · rw [hjp]
          rw [Finset.sum_eq_single q (fun k _ hkq => by simp [hkq, hne]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [hne, and_self, and_false, ↓reduceIte, zero_add, suNExpGen, suNBlock, Matrix.of_apply,
            Complex.star_def, Complex.conj_ofReal]
          by_cases hip : i = p
          · rw [hip]; simp only [hne.symm, and_self, and_false, ↓reduceIte]; push_cast; ring
          · by_cases hiq : i = q
            · rw [hiq]; simp only [hne.symm, and_self, and_false, false_and, ↓reduceIte]; push_cast; ring
            · simp [hip, hiq]
        · rw [Finset.sum_eq_zero fun k _ => by simp [hjp, hjq]]; simp [hjp, hjq]
    rw [hmul]
    refine hasDerivAt_suNBlock_offDiag p q hne (fun t => (Real.cos (t / 2) : ℂ))
      (fun t => (Real.sin (t / 2) : ℂ)) _ _ suNBlock_anti_norm (hasDerivAt_cos_half s)
      (hasDerivAt_sin_half s) ?_ ?_ i j
    · simp only [Complex.star_def, Complex.conj_ofReal]; exact hasDerivAt_cos_half s
    · simp only [Complex.star_def, Complex.conj_ofReal]; exact (hasDerivAt_sin_half s).neg

private lemma continuous_trace_mul_suN (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun W : CompactSU N => (M * W.1).trace) := by
  have heq : (fun W : CompactSU N => (M * W.1).trace) =
      fun W => ∑ i : Fin N, ∑ k : Fin N, M i k * W.1 k i := funext fun W => rfl
  rw [heq]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
    continuous_const.mul (continuous_suN_entry N k i)

private lemma hasDerivAt_trace_mul_suNExpGen (N : ℕ) (a : SUNGenIdx N) (M : Matrix (Fin N) (Fin N) ℂ)
    (U : CompactSU N) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (M * (U * suNExpGen N a t).1).trace)
      (Complex.I * (suNGen N a * M * (U * suNExpGen N a s).1).trace) s := by
  have hfn : (fun t : ℝ => (M * (U * suNExpGen N a t).1).trace) =
      fun t => ∑ i : Fin N, ∑ k : Fin N, (M * U.1) i k * (suNExpGen N a t).1 k i := funext fun t => by
    have hmul : M * (U * suNExpGen N a t).1 = (M * U.1) * (suNExpGen N a t).1 := by
      change M * (U.1 * (suNExpGen N a t).1) = (M * U.1) * (suNExpGen N a t).1
      rw [Matrix.mul_assoc]
    rw [hmul]; rfl
  have hd : HasDerivAt (fun t : ℝ => ∑ i : Fin N, ∑ k : Fin N, (M * U.1) i k * (suNExpGen N a t).1 k i)
      (∑ i : Fin N, ∑ k : Fin N, (M * U.1) i k * (((suNExpGen N a s).1 * (Complex.I • suNGen N a)) k i)) s :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun k _ =>
      (hasDerivAt_suNExpGen_entry N a s k i).const_mul ((M * U.1) i k)
  rw [hfn]; refine hd.congr_deriv ?_
  calc ∑ i : Fin N, ∑ k : Fin N, (M * U.1) i k * (((suNExpGen N a s).1 * (Complex.I • suNGen N a)) k i)
      = ((M * U.1) * ((suNExpGen N a s).1 * (Complex.I • suNGen N a))).trace := rfl
    _ = ((M * (U * suNExpGen N a s).1) * (Complex.I • suNGen N a)).trace := by
        change ((M * U.1) * ((suNExpGen N a s).1 * _)).trace = ((M * (U.1 * (suNExpGen N a s).1)) * _).trace
        simp only [Matrix.mul_assoc]
    _ = Complex.I * (suNGen N a * M * (U * suNExpGen N a s).1).trace := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, Matrix.mul_assoc]

private lemma norm_trace_mul_suN_le (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (W : CompactSU N) :
    ‖(M * W.1).trace‖ ≤ ∑ i : Fin N, ∑ k : Fin N, ‖M i k‖ := by
  calc ‖(M * W.1).trace‖ = ‖∑ i : Fin N, ∑ k : Fin N, M i k * W.1 k i‖ := rfl
    _ ≤ ∑ i : Fin N, ‖∑ k : Fin N, M i k * W.1 k i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ∑ k : Fin N, ‖M i k * W.1 k i‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ∑ k : Fin N, ‖M i k‖ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (entry_norm_bound_of_unitary W.2.1 k i)

private lemma suN_plaq_schwinger_dyson_gen (N : ℕ) (κ : ℝ) (a : SUNGenIdx N) :
    ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) *
        (((suNGen N a * suNGen N a * U.1).trace).re - κ * ((suNGen N a * U.1).trace).im ^ 2)
        ∂(suNHaarMeasure N) = 0 := by
  let F : ℝ → CompactSU N → ℝ := fun s U =>
    Real.exp (κ * ((U * suNExpGen N a s).1.trace).re) * ((suNGen N a * (U * suNExpGen N a s).1).trace).im
  let F' : ℝ → CompactSU N → ℝ := fun s U =>
    Real.exp (κ * ((U * suNExpGen N a s).1.trace).re) *
      (((suNGen N a * suNGen N a * (U * suNExpGen N a s).1).trace).re -
        κ * ((suNGen N a * (U * suNExpGen N a s).1).trace).im ^ 2)
  have hdiff (U : CompactSU N) (s : ℝ) : HasDerivAt (fun t => F t U) (F' s U) s := by
    have htr1 : HasDerivAt (fun t => ((U * suNExpGen N a t).1.trace).re)
        (-((suNGen N a * (U * suNExpGen N a s).1).trace).im) s := by
      have h0 : HasDerivAt (fun t => (U * suNExpGen N a t).1.trace)
          (Complex.I * (suNGen N a * (U * suNExpGen N a s).1).trace) s := by
        simpa [Matrix.one_mul, Matrix.mul_one] using hasDerivAt_trace_mul_suNExpGen N a 1 U s
      have h : HasDerivAt (fun t => ((U * suNExpGen N a t).1.trace).re)
          (Complex.I * (suNGen N a * (U * suNExpGen N a s).1).trace).re s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h0
      exact h.congr_deriv (by simp [Complex.mul_re])
    have htr2 : HasDerivAt (fun t => ((suNGen N a * (U * suNExpGen N a t).1).trace).im)
        (((suNGen N a * suNGen N a * (U * suNExpGen N a s).1).trace).re) s := by
      have h : HasDerivAt (fun t => ((suNGen N a * (U * suNExpGen N a t).1).trace).im)
          (Complex.I * (suNGen N a * suNGen N a * (U * suNExpGen N a s).1).trace).im s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_trace_mul_suNExpGen N a (suNGen N a) U s)
      exact h.congr_deriv (by simp [Complex.mul_im])
    exact ((htr1.const_mul κ).exp.mul htr2).congr_deriv (by dsimp only [F']; ring)
  have hcont_F (s : ℝ) : Continuous (F s) := by
    have hmul : Continuous (fun U : CompactSU N => U * suNExpGen N a s) := continuous_id.mul continuous_const
    exact (Real.continuous_exp.comp (continuous_const.mul ((suNReTr_continuous N).comp hmul))).mul
      (Complex.continuous_im.comp ((continuous_trace_mul_suN N (suNGen N a)).comp hmul))
  have hcont_F'0 : Continuous (F' 0) := by
    have hmul : Continuous (fun U : CompactSU N => U * suNExpGen N a 0) := continuous_id.mul continuous_const
    exact (Real.continuous_exp.comp (continuous_const.mul ((suNReTr_continuous N).comp hmul))).mul
      ((Complex.continuous_re.comp ((continuous_trace_mul_suN N (suNGen N a * suNGen N a)).comp hmul)).sub
        (continuous_const.mul ((Complex.continuous_im.comp ((continuous_trace_mul_suN N (suNGen N a)).comp hmul)).pow 2)))
  let B₁ : ℝ := ∑ i : Fin N, ∑ k : Fin N, ‖(suNGen N a * suNGen N a) i k‖
  let B₂ : ℝ := ∑ i : Fin N, ∑ k : Fin N, ‖suNGen N a i k‖
  let C : ℝ := Real.exp (|κ| * (N : ℝ)) * (B₁ + |κ| * B₂ ^ 2)
  have hbound (U : CompactSU N) (s : ℝ) : ‖F' s U‖ ≤ C := by
    set W := U * suNExpGen N a s
    have htrW : |W.1.trace.re| ≤ (N : ℝ) := abs_suNReTr_le N W
    have hexp_le : Real.exp (κ * W.1.trace.re) ≤ Real.exp (|κ| * (N : ℝ)) := by
      refine Real.exp_le_exp.mpr ((le_abs_self (κ * W.1.trace.re)).trans ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left htrW (abs_nonneg κ)
    have h1 : |((suNGen N a * suNGen N a * W.1).trace).re| ≤ B₁ :=
      (Complex.abs_re_le_norm _).trans (norm_trace_mul_suN_le N _ W)
    have h2 : |((suNGen N a * W.1).trace).im| ≤ B₂ :=
      (Complex.abs_im_le_norm _).trans (norm_trace_mul_suN_le N _ W)
    have hpart : |((suNGen N a * suNGen N a * W.1).trace).re - κ * ((suNGen N a * W.1).trace).im ^ 2| ≤
        B₁ + |κ| * B₂ ^ 2 :=
      calc |((suNGen N a * suNGen N a * W.1).trace).re - κ * ((suNGen N a * W.1).trace).im ^ 2|
          ≤ |((suNGen N a * suNGen N a * W.1).trace).re| + |κ * ((suNGen N a * W.1).trace).im ^ 2| := abs_sub _ _
        _ = |((suNGen N a * suNGen N a * W.1).trace).re| + |κ| * |((suNGen N a * W.1).trace).im| ^ 2 := by
            rw [abs_mul, abs_pow]
        _ ≤ B₁ + |κ| * B₂ ^ 2 := add_le_add h1 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h2 2) (abs_nonneg κ))
    dsimp only [F']; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp_le hpart (abs_nonneg _) (Real.exp_nonneg _)
  have hd_int : HasDerivAt (fun s => ∫ U : CompactSU N, F s U ∂(suNHaarMeasure N))
      (∫ U : CompactSU N, F' 0 U ∂(suNHaarMeasure N)) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
      (Filter.Eventually.of_forall fun s => (hcont_F s).aestronglyMeasurable)
      ((hcont_F 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hcont_F'0.aestronglyMeasurable
      (Filter.Eventually.of_forall fun U s _ => hbound U s)
      (integrable_const C)
      (Filter.Eventually.of_forall fun U s _ => hdiff U s)).2
  have hconst : (fun s => ∫ U : CompactSU N, F s U ∂(suNHaarMeasure N)) =
      fun _ => ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) * ((suNGen N a * U.1).trace).im ∂(suNHaarMeasure N) :=
    funext fun s => integral_mul_right_eq_self (μ := suNHaarMeasure N)
      (fun U : CompactSU N => Real.exp (κ * (U.1.trace).re) * ((suNGen N a * U.1).trace).im) (suNExpGen N a s)
  have hd_zero : HasDerivAt (fun s => ∫ U : CompactSU N, F s U ∂(suNHaarMeasure N)) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 _
  have heq0 := hd_int.unique hd_zero
  have hF'0 : (fun U : CompactSU N => F' 0 U) = fun U =>
      Real.exp (κ * (U.1.trace).re) *
        (((suNGen N a * suNGen N a * U.1).trace).re - κ * ((suNGen N a * U.1).trace).im ^ 2) :=
    funext fun U => by dsimp only [F']; rw [suNExpGen_zero, mul_one]
  rwa [hF'0] at heq0

/-- **Exact All-`N` (`N ≥ 1`) `SU(N)` Single-Plaquette Schwinger–Dyson Identity:**
`((N² - 1) / (2 N)) ∫ exp(κ Re Tr U) Re Tr U dμ = κ ∫ exp(κ Re Tr U) ∑_a (Im Tr(T^a U))² dμ`. -/
theorem suN_plaq_schwinger_dyson {N : ℕ} (hN : 1 ≤ N) (κ : ℝ) :
    (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) *
      ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) * (U.1.trace).re ∂(suNHaarMeasure N) =
    κ * ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) *
      (∑ a : SUNGenIdx N, ((suNGen N a * U.1).trace).im ^ 2) ∂(suNHaarMeasure N) := by
  have hint_a (a : SUNGenIdx N) : Integrable (fun U : CompactSU N =>
      Real.exp (κ * (U.1.trace).re) *
        (((suNGen N a * suNGen N a * U.1).trace).re - κ * ((suNGen N a * U.1).trace).im ^ 2)) (suNHaarMeasure N) :=
    ((Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))).mul
      ((Complex.continuous_re.comp (continuous_trace_mul_suN N (suNGen N a * suNGen N a))).sub
        (continuous_const.mul ((Complex.continuous_im.comp (continuous_trace_mul_suN N (suNGen N a))).pow 2)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum0 : ∫ U : CompactSU N, ∑ a : SUNGenIdx N, Real.exp (κ * (U.1.trace).re) *
      (((suNGen N a * suNGen N a * U.1).trace).re - κ * ((suNGen N a * U.1).trace).im ^ 2) ∂(suNHaarMeasure N) = 0 := by
    rw [integral_finsetSum _ fun a _ => hint_a a]
    exact Finset.sum_eq_zero fun a _ => suN_plaq_schwinger_dyson_gen N κ a
  have hcas (U : CompactSU N) :
      ∑ a : SUNGenIdx N, ((suNGen N a * suNGen N a * U.1).trace).re =
        (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * (U.1.trace).re := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, suN_fund_casimir hN,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have hcast : (((N : ℂ) ^ 2 - 1) / (2 * (N : ℂ))) = ((((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
  have hpt (U : CompactSU N) :
      ∑ a : SUNGenIdx N, Real.exp (κ * (U.1.trace).re) *
        (((suNGen N a * suNGen N a * U.1).trace).re - κ * ((suNGen N a * U.1).trace).im ^ 2) =
      (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * (Real.exp (κ * (U.1.trace).re) * (U.1.trace).re) -
      κ * (Real.exp (κ * (U.1.trace).re) * (∑ a : SUNGenIdx N, ((suNGen N a * U.1).trace).im ^ 2)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcas U, ← Finset.mul_sum]; ring
  simp_rw [hpt] at hsum0
  have hint1 : Integrable (fun U : CompactSU N => Real.exp (κ * (U.1.trace).re) * (U.1.trace).re) (suNHaarMeasure N) :=
    ((Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))).mul
      (suNReTr_continuous N)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun U : CompactSU N =>
      Real.exp (κ * (U.1.trace).re) * (∑ a : SUNGenIdx N, ((suNGen N a * U.1).trace).im ^ 2)) (suNHaarMeasure N) :=
    ((Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))).mul
      (continuous_finsetSum _ fun a _ => (Complex.continuous_im.comp (continuous_trace_mul_suN N (suNGen N a))).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul] at hsum0
  linarith

/-! ### 2. Exact All-`N` Fierz Decomposition of `N - Re Tr U - ∑_a (Im Tr(T^a U))²` -/

private lemma suN_fierz_trace_mul_trace {N : ℕ} (hN : 1 ≤ N) (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∑ a : SUNGenIdx N, (suNGen N a * A).trace * (suNGen N a * B).trace =
      (1 / 2 : ℂ) * ((A * B).trace - (1 / (N : ℂ)) * A.trace * B.trace) := by
  have hexp : ∑ a : SUNGenIdx N, (suNGen N a * A).trace * (suNGen N a * B).trace =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (∑ a : SUNGenIdx N, suNGen N a i j * suNGen N a k l) * (A j i * B l k) := by
    have hterm (a : SUNGenIdx N) : (suNGen N a * A).trace * (suNGen N a * B).trace =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, (suNGen N a i j * suNGen N a k l) * (A j i * B l k) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
  rw [hexp]; simp_rw [suN_fierz_completeness hN]
  have hinner (i : Fin N) :
      ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        ((1 / 2 : ℂ) * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (1 / (N : ℂ)) * (if i = j then 1 else 0) * (if k = l then 1 else 0))) * (A j i * B l k) =
      (1 / 2 : ℂ) * ((∑ j : Fin N, A j i * B i j) - (1 / (N : ℂ)) * A i i * ∑ k : Fin N, B k k) := by
    have hsplit : ∀ j k l : Fin N,
        ((1 / 2 : ℂ) * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (1 / (N : ℂ)) * (if i = j then 1 else 0) * (if k = l then 1 else 0))) * (A j i * B l k) =
        ((1 / 2 : ℂ) * (if i = l then 1 else 0) * (if j = k then 1 else 0)) * (A j i * B l k) -
        ((1 / 2 : ℂ) * (1 / (N : ℂ)) * (if i = j then 1 else 0) * (if k = l then 1 else 0)) * (A j i * B l k) :=
      fun _ _ _ => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 : ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        ((1 / 2 : ℂ) * (if i = l then 1 else 0) * (if j = k then 1 else 0)) * (A j i * B l k) =
        (1 / 2 : ℂ) * ∑ j : Fin N, A j i * B i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j (fun k _ hkj => Finset.sum_eq_zero fun l _ => by simp [Ne.symm hkj])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single i (fun l _ hli => by simp [Ne.symm hli]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    have h2 : ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        ((1 / 2 : ℂ) * (1 / (N : ℂ)) * (if i = j then 1 else 0) * (if k = l then 1 else 0)) * (A j i * B l k) =
        (1 / 2 : ℂ) * ((1 / (N : ℂ)) * A i i * ∑ k : Fin N, B k k) := by
      rw [Finset.sum_eq_single i (fun j _ hji => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by simp [Ne.symm hji])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k (fun l _ hlk => by simp [Ne.symm hlk]) (fun h => absurd (Finset.mem_univ _) h)]; simp; ring
    rw [h1, h2]; ring
  simp_rw [hinner, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 1; congr 1; rw [Finset.sum_comm]; rfl

/-- Exact non-negative Fierz remainder `R(U) = (1 / 8) Re Tr((2 I - U - Uᴴ)²) + (1 / (2 N)) (Im Tr U)²`. -/
def suNRem (N : ℕ) (U : CompactSU N) : ℝ :=
  (1 / 8 : ℝ) * (((2 • (1 : Matrix (Fin N) (Fin N) ℂ) - U.1 - U.1ᴴ) ^ 2).trace).re +
    (1 / (2 * (N : ℝ))) * ((U.1.trace).im) ^ 2

/-- **Exact All-`N` (`N ≥ 2`) Fierz Decomposition of `N - Re Tr U - ∑_a (Im Tr(T^a U))²`:**
equals `(1 / 8) Re Tr((2 I - U - Uᴴ)²) + (1 / (2 N)) (Im Tr U)²` for every `U : CompactSU N`. -/
theorem suN_fierz_im_sq_identity {N : ℕ} (hN : 2 ≤ N) (U : CompactSU N) :
    (N : ℝ) - (U.1.trace).re - ∑ a : SUNGenIdx N, ((suNGen N a * U.1).trace).im ^ 2 =
      (1 / 8 : ℝ) * (((2 • (1 : Matrix (Fin N) (Fin N) ℂ) - U.1 - U.1ᴴ) ^ 2).trace).re +
        (1 / (2 * (N : ℝ))) * ((U.1.trace).im) ^ 2 := by
  have hUUh : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2.1
  have hUhU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2.1
  have him_eq (a : SUNGenIdx N) :
      (((suNGen N a * U.1).trace).im : ℂ) ^ 2 = -(1 / 4 : ℂ) * ((suNGen N a * (U.1 - U.1ᴴ)).trace) ^ 2 := by
    have hconj : starRingEnd ℂ (suNGen N a * U.1).trace = (suNGen N a * U.1ᴴ).trace := by
      rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        suNGen_isHermitian N a, Matrix.trace_mul_comm]
    have h2i : (2 * Complex.I) * (((suNGen N a * U.1).trace).im : ℂ) = (suNGen N a * (U.1 - U.1ᴴ)).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub, ← hconj, Complex.sub_conj]; push_cast; ring
    have hsq := congrArg (fun z : ℂ => z ^ 2) h2i
    linear_combination -(1 / 4 : ℂ) * hsq + (((suNGen N a * U.1).trace).im : ℂ) ^ 2 * Complex.I_sq
  have hsum_c : (∑ a : SUNGenIdx N, (((suNGen N a * U.1).trace).im : ℂ) ^ 2) =
      -(1 / 8 : ℂ) * (((U.1 - U.1ᴴ) ^ 2).trace - (1 / (N : ℂ)) * ((U.1 - U.1ᴴ).trace) ^ 2) := by
    simp_rw [him_eq, ← Finset.mul_sum, sq]
    rw [suN_fierz_trace_mul_trace (by omega) (U.1 - U.1ᴴ) (U.1 - U.1ᴴ), ← sq, ← sq]; ring
  have htr_sub : (U.1 - U.1ᴴ).trace = 2 * Complex.I * ((U.1.trace).im : ℂ) := by
    rw [Matrix.trace_sub, Matrix.trace_conjTranspose, Complex.star_def, Complex.sub_conj]; push_cast; ring
  have hsq_diff : ((2 • (1 : Matrix (Fin N) (Fin N) ℂ) - U.1 - U.1ᴴ) ^ 2) =
      (U.1 - U.1ᴴ) ^ 2 + (8 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - (4 : ℂ) • U.1 - (4 : ℂ) • U.1ᴴ := by
    simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      hUUh, hUhU]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have htr_re_Uh : (U.1ᴴ.trace).re = (U.1.trace).re := by
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  have hre_sum : ∑ a : SUNGenIdx N, ((suNGen N a * U.1).trace).im ^ 2 =
      -(1 / 8 : ℝ) * (((U.1 - U.1ᴴ) ^ 2).trace).re - (1 / (2 * (N : ℝ))) * ((U.1.trace).im) ^ 2 := by
    have hre := congrArg Complex.re hsum_c
    rw [Complex.re_sum] at hre
    have hlhs : ∑ a : SUNGenIdx N, ((((suNGen N a * U.1).trace).im : ℂ) ^ 2).re =
        ∑ a : SUNGenIdx N, ((suNGen N a * U.1).trace).im ^ 2 :=
      Finset.sum_congr rfl fun a _ => by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hlhs, htr_sub] at hre
    have hrhs_c : -(1 / 8 : ℂ) * (((U.1 - U.1ᴴ) ^ 2).trace - (1 / (N : ℂ)) * (2 * Complex.I * ((U.1.trace).im : ℂ)) ^ 2) =
        ((-(1 / 8 : ℝ) : ℝ) : ℂ) * ((U.1 - U.1ᴴ) ^ 2).trace - ((1 / (2 * (N : ℝ)) * ((U.1.trace).im) ^ 2 : ℝ) : ℂ) := by
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      have hsqI : (2 * Complex.I * ((U.1.trace).im : ℂ)) ^ 2 = -4 * ((U.1.trace).im : ℂ) ^ 2 := by
        linear_combination (4 * ((U.1.trace).im : ℂ) ^ 2) * Complex.I_sq
      rw [hsqI]; field_simp [hN0]; ring
    rw [hrhs_c, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hre
    exact hre
  have htr_re2 : (((2 • (1 : Matrix (Fin N) (Fin N) ℂ) - U.1 - U.1ᴴ) ^ 2).trace).re =
      (((U.1 - U.1ᴴ) ^ 2).trace).re + 8 * (N : ℝ) - 8 * (U.1.trace).re := by
    rw [hsq_diff, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, htr_re_Uh]; ring
  linarith

end
end EverythingIsALie.YangMills2D.GrossWittenWadia
