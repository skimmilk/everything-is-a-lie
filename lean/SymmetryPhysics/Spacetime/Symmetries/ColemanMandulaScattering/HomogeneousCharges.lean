/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering.PolynomialRigidity

/-!
# Classification of Homogeneous Conserved Momentum Polynomials

Classifies homogeneous degree-`n` (`n ≥ 2`) polynomial momentum charges conserved in boosted 2 → 2
elastic scattering in `3 + 1` dimensions:

1. **Minkowski Polynomials and Homogeneous Cone Scaling (`minkNormSqPoly`, `minkDotPoly`,
   `affinePoly`, `homogeneous_eq_zero_of_vanish_massShell`):** Any homogeneous polynomial vanishing
   on `MassShell m` (`m > 0`) vanishes on the open future timelike cone, hence is identically zero.
2. **Even-Degree Pure-Trace Theorem (`homogeneous_even_conserved_eq_trace_power`):** Any
   homogeneous degree-`2r` (`r ≥ 1`) polynomial conserved in boosted 2 → 2 elastic scattering equals
   `C c * minkNormSqPoly ^ r` identically on `ℝ^{1,3}` (constant `c · m^(2r)` on `MassShell m`).
3. **Odd-Degree Linear-Trace Theorem (`homogeneous_odd_conserved_eq_linear_trace_power`):** Any
   homogeneous degree-`(2r + 1)` (`r ≥ 1`) polynomial conserved in boosted 2 → 2 elastic scattering
   equals `minkDotPoly b * minkNormSqPoly ^ r` identically on `ℝ^{1,3}`.
-/

namespace SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering

open SymmetryPhysics.Spacetime.Wigner
open MvPolynomial
open scoped BigOperators

noncomputable section

/-! ### Section 1: Minkowski Polynomials and Homogeneous Cone Scaling -/

/-- Minkowski sign `η_μ ∈ {+1, -1}` in signature `(+,-,-,-)`. -/
def etaSign (μ : Fin 4) : ℝ := if μ = 0 then 1 else -1

/-- The homogeneous quadratic Minkowski norm polynomial `p₀² - p₁² - p₂² - p₃²`. -/
def minkNormSqPoly : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2 - MvPolynomial.X 3 ^ 2

/-- The homogeneous linear Minkowski inner-product polynomial `b · p`. -/
def minkDotPoly (b : Momentum) : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.C (b 0) * MvPolynomial.X 0 - MvPolynomial.C (b 1) * MvPolynomial.X 1 -
    MvPolynomial.C (b 2) * MvPolynomial.X 2 - MvPolynomial.C (b 3) * MvPolynomial.X 3

/-- The affine linear polynomial `a + b · p`. -/
def affinePoly (a : ℝ) (b : Momentum) : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.C a + minkDotPoly b

lemma eval_minkNormSqPoly (p : Momentum) :
    MvPolynomial.eval p minkNormSqPoly = minkNormSq p := by
  simp [minkNormSqPoly, minkNormSq_eq]

lemma eval_minkDotPoly (b p : Momentum) :
    MvPolynomial.eval p (minkDotPoly b) = minkDot b p := by
  simp [minkDotPoly, minkDot]

lemma eval_affinePoly (a : ℝ) (b p : Momentum) :
    MvPolynomial.eval p (affinePoly a b) = a + minkDot b p := by
  simp [affinePoly, eval_minkDotPoly]

lemma isHomogeneous_minkNormSqPoly : minkNormSqPoly.IsHomogeneous 2 := by
  have hX (i : Fin 4) : (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℝ i).pow 2
  exact (((hX 0).sub (hX 1)).sub (hX 2)).sub (hX 3)

lemma isHomogeneous_minkDotPoly (b : Momentum) : (minkDotPoly b).IsHomogeneous 1 := by
  have hCX (i : Fin 4) :
      (MvPolynomial.C (b i) * MvPolynomial.X i : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (b i)).mul (MvPolynomial.isHomogeneous_X ℝ i)
  exact (((hCX 0).sub (hCX 1)).sub (hCX 2)).sub (hCX 3)

/-- **Homogeneous Cone Scaling:** Any homogeneous `P : MvPolynomial (Fin 4) ℝ` vanishing on
`MassShell m` (`m > 0`) vanishes on the entire open future timelike cone, hence `P = 0`. -/
theorem homogeneous_eq_zero_of_vanish_massShell {m : ℝ} (hm : 0 < m) {n : ℕ}
    {P : MvPolynomial (Fin 4) ℝ} (hP : P.IsHomogeneous n)
    (hvan : ∀ p ∈ MassShell m, MvPolynomial.eval p P = 0) : P = 0 := by
  refine mvPoly_eq_zero_of_eq_zero_on_futureTimelikeCone P fun p hp0 hpn => ?_
  set c : ℝ := m / Real.sqrt (minkNormSq p)
  have hc_pos : 0 < c := div_pos hm (Real.sqrt_pos.mpr hpn)
  have hmem : c • p ∈ MassShell m := by
    refine ⟨mul_pos hc_pos hp0, ?_⟩
    have hsq : minkNormSq (c • p) = c ^ 2 * minkNormSq p := by
      simp only [minkNormSq_eq, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsq]
    have hrt : (Real.sqrt (minkNormSq p)) ^ 2 = minkNormSq p := Real.sq_sqrt hpn.le
    dsimp [c]
    rw [div_pow, hrt]
    field_simp [hpn.ne']
  have h0 := hvan (c • p) hmem
  rw [eval_smul_of_isHomogeneous hP] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n hc_pos.ne')

/-! ### Section 2: Parity Classification of Homogeneous Conserved Polynomials -/

/-- Degree-parity irrationality of `√(m² + s)`: `p(s)² = (m² + s) q(s)²` implies `p = q = 0`. -/
private lemma poly_sq_eq_linear_mul_sq_zero (m : ℝ) (p q : Polynomial ℝ)
    (h : p ^ 2 = (Polynomial.X + Polynomial.C (m ^ 2)) * q ^ 2) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sq_eq_zero_iff] at h
    exact ⟨h, rfl⟩
  · exfalso
    have hmon : (Polynomial.X + Polynomial.C (m ^ 2)).Monic := Polynomial.monic_X_add_C (m ^ 2)
    have hdegL : (Polynomial.X + Polynomial.C (m ^ 2)).natDegree = 1 :=
      Polynomial.natDegree_X_add_C (m ^ 2)
    have hL0 : Polynomial.X + Polynomial.C (m ^ 2) ≠ 0 := hmon.ne_zero
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
    have h1 : (p ^ 2).natDegree = 2 * p.natDegree := Polynomial.natDegree_pow p 2
    have h2 : ((Polynomial.X + Polynomial.C (m ^ 2)) * q ^ 2).natDegree = 1 + 2 * q.natDegree := by
      rw [Polynomial.natDegree_mul hL0 hq2, hdegL, Polynomial.natDegree_pow]
    rw [h] at h1
    omega

/-- Univariate polynomial vanishing on `(0, ∞)` is identically zero. -/
private lemma poly_eq_zero_of_eq_zero_on_pos (q : Polynomial ℝ)
    (hq : ∀ s : ℝ, 0 < s → q.eval s = 0) : q = 0 := by
  by_contra hne
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ (q.roots.toFinset : Set ℝ) := by
    intro s hs
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hq s hs.1
  exact (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)) ((q.roots.toFinset.finite_toSet).subset hsub)

/-- On-shell momentum along a single spatial axis `j ∈ {0, 1, 2}`: `![E, t e_j]`. -/
private def axisMomentum (j : Fin 3) (E t : ℝ) : Momentum :=
  fun μ => if μ = 0 then E else if μ = j.succ then t else 0

private lemma axisMomentum_mem_massShell {m : ℝ} (hm : 0 < m) (j : Fin 3) (t : ℝ) :
    axisMomentum j (Real.sqrt (m ^ 2 + t ^ 2)) t ∈ MassShell m := by
  refine ⟨by simpa [axisMomentum] using Real.sqrt_pos.mpr (by positivity : 0 < m ^ 2 + t ^ 2), ?_⟩
  rw [minkNormSq_eq]
  have hsq : Real.sqrt (m ^ 2 + t ^ 2) ^ 2 = m ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  fin_cases j <;> simp [axisMomentum] <;> linarith

private lemma pow_even_eq {x : ℝ} {n : ℕ} (hn : n % 2 = 0) : x ^ n = (x ^ 2) ^ (n / 2) := by
  rw [← pow_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn)]

private lemma pow_odd_eq {x : ℝ} {n : ℕ} (hn : n % 2 = 1) : x ^ n = x * (x ^ 2) ^ (n / 2) := by
  rw [← pow_mul, ← pow_succ']; congr 1; omega

private lemma neg_pow_even {x : ℝ} {n : ℕ} (hn : n % 2 = 0) : (-x) ^ n = x ^ n := by
  rw [pow_even_eq hn, pow_even_eq hn, neg_sq]

private lemma neg_pow_odd {x : ℝ} {n : ℕ} (hn : n % 2 = 1) : (-x) ^ n = -(x ^ n) := by
  rw [pow_odd_eq hn, pow_odd_eq hn, neg_sq]; ring

private lemma eval_axisMomentum_parity_even {m : ℝ} {r : ℕ} (j : Fin 3)
    {P : MvPolynomial (Fin 4) ℝ} (hP : P.IsHomogeneous (2 * r)) :
    ∃ (pEven pOdd : Polynomial ℝ), ∀ t : ℝ,
      MvPolynomial.eval (axisMomentum j (Real.sqrt (m ^ 2 + t ^ 2)) t) P +
        MvPolynomial.eval (axisMomentum j (Real.sqrt (m ^ 2 + t ^ 2)) (-t)) P =
        pEven.eval (t ^ 2) ∧
      MvPolynomial.eval (axisMomentum j (Real.sqrt (m ^ 2 + t ^ 2)) t) P -
        MvPolynomial.eval (axisMomentum j (Real.sqrt (m ^ 2 + t ^ 2)) (-t)) P =
        2 * Real.sqrt (m ^ 2 + t ^ 2) * t * pOdd.eval (t ^ 2) := by
  let L : Polynomial ℝ := Polynomial.X + Polynomial.C (m ^ 2)
  let axisOnly (d : Fin 4 →₀ ℕ) : Prop := ∀ i : Fin 4, i ≠ 0 → i ≠ j.succ → d i = 0
  let pEven : Polynomial ℝ :=
    ∑ d ∈ P.support.filter (fun d => axisOnly d ∧ d 0 % 2 = 0),
      Polynomial.C (2 * P.coeff d) * L ^ (d 0 / 2) * Polynomial.X ^ (d j.succ / 2)
  let pOdd : Polynomial ℝ :=
    ∑ d ∈ P.support.filter (fun d => axisOnly d ∧ d 0 % 2 = 1),
      Polynomial.C (P.coeff d) * L ^ (d 0 / 2) * Polynomial.X ^ (d j.succ / 2)
  refine ⟨pEven, pOdd, fun t => ?_⟩
  set E := Real.sqrt (m ^ 2 + t ^ 2)
  have hEsq : E ^ 2 = m ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hL : L.eval (t ^ 2) = E ^ 2 := by simp [L, hEsq, add_comm]
  have hmon (d : Fin 4 →₀ ℕ) (s : ℝ) :
      ∏ i : Fin 4, axisMomentum j E s i ^ d i =
        if axisOnly d then E ^ d 0 * s ^ d j.succ else 0 := by
    by_cases hall : axisOnly d
    · rw [if_pos hall, Fin.prod_univ_four]
      fin_cases j
      · have h2 := hall 2 (by decide) (by decide); have h3 := hall 3 (by decide) (by decide)
        simp [axisMomentum, h2, h3]
      · have h1 := hall 1 (by decide) (by decide); have h3 := hall 3 (by decide) (by decide)
        simp [axisMomentum, h1, h3]
      · have h1 := hall 1 (by decide) (by decide); have h2 := hall 2 (by decide) (by decide)
        simp [axisMomentum, h1, h2]
    · rw [if_neg hall]
      have hne : ∃ i : Fin 4, i ≠ 0 ∧ i ≠ j.succ ∧ d i ≠ 0 := by
        by_contra h; push Not at h; exact hall h
      obtain ⟨i, hi0, hij, hdi⟩ := hne
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [axisMomentum, hi0, hij, zero_pow hdi]
  have hdeg (d : Fin 4 →₀ ℕ) (hd : d ∈ P.support) (hall : axisOnly d) : d 0 + d j.succ = 2 * r := by
    have hsum : d 0 + d 1 + d 2 + d 3 = 2 * r := by
      have := hP (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four] using this
    fin_cases j
    · have h2 := hall 2 (by decide) (by decide); have h3 := hall 3 (by decide) (by decide)
      change d 0 + d 1 = 2 * r; omega
    · have h1 := hall 1 (by decide) (by decide); have h3 := hall 3 (by decide) (by decide)
      change d 0 + d 2 = 2 * r; omega
    · have h1 := hall 1 (by decide) (by decide); have h2 := hall 2 (by decide) (by decide)
      change d 0 + d 3 = 2 * r; omega
  constructor
  · rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_add_distrib]
    simp only [pEven, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, hL]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hmon d t, hmon d (-t)]
    by_cases hall : axisOnly d
    · have htot := hdeg d hd hall
      by_cases hmod : d 0 % 2 = 0
      · have heven : d j.succ % 2 = 0 := by omega
        simp only [hall, hmod, and_self, ↓reduceIte]
        rw [neg_pow_even heven, pow_even_eq hmod, pow_even_eq heven]; ring
      · have hodd : d j.succ % 2 = 1 := by omega
        simp only [hall, hmod, and_false, ↓reduceIte]
        rw [neg_pow_odd hodd]; ring
    · simp [hall]
  · rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_sub_distrib]
    simp only [pOdd, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, hL, Finset.mul_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hmon d t, hmon d (-t)]
    by_cases hall : axisOnly d
    · have htot := hdeg d hd hall
      by_cases hmod : d 0 % 2 = 1
      · have hodd : d j.succ % 2 = 1 := by omega
        simp only [hall, hmod, and_self, ↓reduceIte]
        rw [neg_pow_odd hodd, pow_odd_eq hmod, pow_odd_eq hodd]; ring
      · have heven : d j.succ % 2 = 0 := by omega
        simp only [hall, hmod, and_false, ↓reduceIte]
        rw [neg_pow_even heven]; ring
    · simp [hall]

private lemma eval_axisMomentum_parity_odd {m : ℝ} {r : ℕ}
    {P : MvPolynomial (Fin 4) ℝ} (hP : P.IsHomogeneous (2 * r + 1)) :
    ∃ pOdd : Polynomial ℝ, ∀ t : ℝ,
      MvPolynomial.eval (axisMomentum 0 (Real.sqrt (m ^ 2 + t ^ 2)) t) P +
        MvPolynomial.eval (axisMomentum 0 (Real.sqrt (m ^ 2 + t ^ 2)) (-t)) P =
        2 * Real.sqrt (m ^ 2 + t ^ 2) * pOdd.eval (t ^ 2) := by
  let L : Polynomial ℝ := Polynomial.X + Polynomial.C (m ^ 2)
  let pOdd : Polynomial ℝ :=
    ∑ d ∈ P.support.filter (fun d => d 2 = 0 ∧ d 3 = 0 ∧ d 0 % 2 = 1),
      Polynomial.C (P.coeff d) * L ^ (d 0 / 2) * Polynomial.X ^ (d 1 / 2)
  refine ⟨pOdd, fun t => ?_⟩
  set E := Real.sqrt (m ^ 2 + t ^ 2)
  have hEsq : E ^ 2 = m ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hL : L.eval (t ^ 2) = E ^ 2 := by simp [L, hEsq, add_comm]
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_add_distrib]
  simp only [pOdd, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, hL, Finset.mul_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hsum : d 0 + d 1 + d 2 + d 3 = 2 * r + 1 := by
    have := hP (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four] using this
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [axisMomentum, Fin.succ_zero_eq_one, ite_true, Fin.reduceEq, ite_false]
  by_cases h23 : d 2 = 0 ∧ d 3 = 0
  · rcases h23 with ⟨h2, h3⟩
    rw [h2, h3, pow_zero, mul_one, mul_one]
    by_cases hmod : d 0 % 2 = 1
    · have heven : d 1 % 2 = 0 := by omega
      simp only [hmod, and_self, ↓reduceIte]
      rw [neg_pow_even heven, pow_odd_eq hmod, pow_even_eq heven]; ring
    · have hodd : d 1 % 2 = 1 := by omega
      simp only [hmod, and_false, ↓reduceIte]
      rw [neg_pow_odd hodd]; ring
  · rw [if_neg (fun h => h23 ⟨h.1, h.2.1⟩)]
    by_cases h2 : d 2 = 0
    · have h3 : d 3 ≠ 0 := fun h => h23 ⟨h2, h⟩
      simp [zero_pow h3]
    · simp [zero_pow h2]

/-- **Even-Degree Homogeneous Conserved Polynomials are Pure Trace Powers `(p²)^r`:**
Any homogeneous degree-`2r` (`r ≥ 1`) polynomial conserved in boosted 2 → 2 elastic scattering
equals `C c * minkNormSqPoly ^ r` identically on `ℝ^{1,3}`. -/
theorem homogeneous_even_conserved_eq_trace_power {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {U : Set UnitSphere2} (hU : IsOpen U) (hne : U.Nonempty)
    {r : ℕ} (_ : 1 ≤ r) (P : MvPolynomial (Fin 4) ℝ) (hP : P.IsHomogeneous (2 * r))
    (hcons : ∀ (A : SL2C), ∀ u ∈ U,
      MvPolynomial.eval (sl2Act A (cmIn₁ m k)) P + MvPolynomial.eval (sl2Act A (cmIn₂ m k)) P =
      MvPolynomial.eval (sl2Act A (cmOut₁ m k u.1)) P + MvPolynomial.eval (sl2Act A (cmOut₂ m k u.1)) P) :
    ∃ c : ℝ, P = MvPolynomial.C c * minkNormSqPoly ^ r := by
  obtain ⟨a, b, hab⟩ := poly_charge_2to2_rigidity_fixed_k hm hk hU hne P hcons
  have hb0 : b 0 = 0 := by
    obtain ⟨pEven, _, hp⟩ := eval_axisMomentum_parity_even (m := m) 0 hP
    have hpoly : (pEven - Polynomial.C (2 * a)) ^ 2 =
        (Polynomial.X + Polynomial.C (m ^ 2)) * (Polynomial.C (2 * b 0)) ^ 2 := by
      apply sub_eq_zero.mp
      refine poly_eq_zero_of_eq_zero_on_pos _ fun s hs => ?_
      set t := Real.sqrt s
      have ht2 : t ^ 2 = s := Real.sq_sqrt hs.le
      have h1 := hab _ (axisMomentum_mem_massShell hm 0 t)
      have h2 := hab _ (axisMomentum_mem_massShell hm 0 (-t))
      rw [neg_sq] at h2
      have hsum := (hp t).1
      simp only [axisMomentum, minkDot, Fin.succ_zero_eq_one, ite_true, Fin.reduceEq, ite_false,
        mul_zero, sub_zero] at h1 h2
      have heq : pEven.eval s - 2 * a = 2 * b 0 * Real.sqrt (m ^ 2 + s) := by
        rw [← ht2]; linarith
      have hsq : Real.sqrt (m ^ 2 + s) ^ 2 = m ^ 2 + s := Real.sq_sqrt (by positivity)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      have hsq_eq : (pEven.eval s - 2 * a) ^ 2 = (2 * b 0 * Real.sqrt (m ^ 2 + s)) ^ 2 :=
        congrArg (· ^ 2) heq
      rw [hsq_eq, mul_pow, hsq]; ring
    have hq := (poly_sq_eq_linear_mul_sq_zero m _ _ hpoly).2
    have h0 := congr_arg (fun q : Polynomial ℝ => q.eval 0) hq
    simp at h0; linarith
  have hb_sp : ∀ j : Fin 3, b j.succ = 0 := by
    intro j
    obtain ⟨_, pOdd, hp⟩ := eval_axisMomentum_parity_even (m := m) j hP
    have hpoly : (Polynomial.C (-b j.succ)) ^ 2 =
        (Polynomial.X + Polynomial.C (m ^ 2)) * pOdd ^ 2 := by
      apply sub_eq_zero.mp
      refine poly_eq_zero_of_eq_zero_on_pos _ fun s hs => ?_
      set t := Real.sqrt s
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hs
      have ht2 : t ^ 2 = s := Real.sq_sqrt hs.le
      have h1 := hab _ (axisMomentum_mem_massShell hm j t)
      have h2 := hab _ (axisMomentum_mem_massShell hm j (-t))
      rw [neg_sq] at h2
      have hdiff := (hp t).2
      have hsub_val : MvPolynomial.eval (axisMomentum j (Real.sqrt (m ^ 2 + t ^ 2)) t) P -
          MvPolynomial.eval (axisMomentum j (Real.sqrt (m ^ 2 + t ^ 2)) (-t)) P =
          -2 * b j.succ * t := by
        rw [h1, h2]; fin_cases j <;> simp [axisMomentum, minkDot] <;> ring
      rw [hsub_val] at hdiff
      have hlin : (2 * t) * (-b j.succ - Real.sqrt (m ^ 2 + s) * pOdd.eval s) = 0 := by
        rw [← ht2]; linarith
      have heq : -b j.succ = Real.sqrt (m ^ 2 + s) * pOdd.eval s := by
        linarith [(mul_eq_zero.mp hlin).resolve_left (by positivity)]
      have hsq : Real.sqrt (m ^ 2 + s) ^ 2 = m ^ 2 + s := Real.sq_sqrt (by positivity)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      have hsq_eq : (-b j.succ) ^ 2 = (Real.sqrt (m ^ 2 + s) * pOdd.eval s) ^ 2 :=
        congrArg (· ^ 2) heq
      rw [hsq_eq, mul_pow, hsq]; ring
    have hp0 := (poly_sq_eq_linear_mul_sq_zero m _ _ hpoly).1
    have h0 := congr_arg (fun q : Polynomial ℝ => q.eval 0) hp0
    simp at h0; exact h0
  have hb_zero : b = 0 := by
    ext i; refine Fin.cases hb0 (fun j => hb_sp j) i
  refine ⟨a / m ^ (2 * r), ?_⟩
  have hhom : (P - MvPolynomial.C (a / m ^ (2 * r)) * minkNormSqPoly ^ r).IsHomogeneous (2 * r) := by
    refine hP.sub ?_
    have h1 := (MvPolynomial.isHomogeneous_C (Fin 4) (a / m ^ (2 * r))).mul
      (isHomogeneous_minkNormSqPoly.pow r)
    simpa [mul_comm] using h1
  have hvan : ∀ p ∈ MassShell m,
      MvPolynomial.eval p (P - MvPolynomial.C (a / m ^ (2 * r)) * minkNormSqPoly ^ r) = 0 := by
    intro p hp
    rw [map_sub, map_mul, map_pow, MvPolynomial.eval_C, eval_minkNormSqPoly, hab p hp,
      hb_zero, hp.2]
    have hdot0 : minkDot 0 p = 0 := by simp [minkDot]
    rw [hdot0, add_zero, ← pow_mul]
    have hm_ne : m ^ (2 * r) ≠ 0 := pow_ne_zero _ hm.ne'
    field_simp [hm_ne]
    ring
  exact sub_eq_zero.mp (homogeneous_eq_zero_of_vanish_massShell hm hhom hvan)

/-- **Odd-Degree Homogeneous Conserved Polynomials are `(b · p) · (p²)^r`:**
Any homogeneous degree-`(2r + 1)` (`r ≥ 1`) polynomial conserved in boosted 2 → 2 elastic
scattering equals `minkDotPoly b * minkNormSqPoly ^ r` identically on `ℝ^{1,3}`. -/
theorem homogeneous_odd_conserved_eq_linear_trace_power {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {U : Set UnitSphere2} (hU : IsOpen U) (hne : U.Nonempty)
    {r : ℕ} (_ : 1 ≤ r) (P : MvPolynomial (Fin 4) ℝ) (hP : P.IsHomogeneous (2 * r + 1))
    (hcons : ∀ (A : SL2C), ∀ u ∈ U,
      MvPolynomial.eval (sl2Act A (cmIn₁ m k)) P + MvPolynomial.eval (sl2Act A (cmIn₂ m k)) P =
      MvPolynomial.eval (sl2Act A (cmOut₁ m k u.1)) P + MvPolynomial.eval (sl2Act A (cmOut₂ m k u.1)) P) :
    ∃ b : Momentum, P = minkDotPoly b * minkNormSqPoly ^ r := by
  obtain ⟨a, b, hab⟩ := poly_charge_2to2_rigidity_fixed_k hm hk hU hne P hcons
  have ha0 : a = 0 := by
    obtain ⟨pOdd, hp⟩ := eval_axisMomentum_parity_odd (m := m) hP
    have hpoly : (Polynomial.C a) ^ 2 =
        (Polynomial.X + Polynomial.C (m ^ 2)) * (pOdd - Polynomial.C (b 0)) ^ 2 := by
      apply sub_eq_zero.mp
      refine poly_eq_zero_of_eq_zero_on_pos _ fun s hs => ?_
      set t := Real.sqrt s
      have ht2 : t ^ 2 = s := Real.sq_sqrt hs.le
      have h1 := hab _ (axisMomentum_mem_massShell hm 0 t)
      have h2 := hab _ (axisMomentum_mem_massShell hm 0 (-t))
      rw [neg_sq] at h2
      have hsum := hp t
      simp only [axisMomentum, minkDot, Fin.succ_zero_eq_one, ite_true, Fin.reduceEq, ite_false,
        mul_zero, sub_zero] at h1 h2
      have heq : a = Real.sqrt (m ^ 2 + s) * (pOdd.eval s - b 0) := by
        rw [← ht2]; linarith
      have hsq : Real.sqrt (m ^ 2 + s) ^ 2 = m ^ 2 + s := Real.sq_sqrt (by positivity)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      have hsq_eq : a ^ 2 = (Real.sqrt (m ^ 2 + s) * (pOdd.eval s - b 0)) ^ 2 :=
        congrArg (· ^ 2) heq
      rw [hsq_eq, mul_pow, hsq]; ring
    have hp0 := (poly_sq_eq_linear_mul_sq_zero m _ _ hpoly).1
    have h0 := congr_arg (fun q : Polynomial ℝ => q.eval 0) hp0
    simpa using h0
  let b' : Momentum := (m ^ (2 * r))⁻¹ • b
  refine ⟨b', ?_⟩
  have hhom : (P - minkDotPoly b' * minkNormSqPoly ^ r).IsHomogeneous (2 * r + 1) := by
    refine hP.sub ?_
    have h1 := (isHomogeneous_minkDotPoly b').mul (isHomogeneous_minkNormSqPoly.pow r)
    simpa [add_comm, mul_comm] using h1
  have hvan : ∀ p ∈ MassShell m,
      MvPolynomial.eval p (P - minkDotPoly b' * minkNormSqPoly ^ r) = 0 := by
    intro p hp
    rw [map_sub, map_mul, map_pow, eval_minkDotPoly, eval_minkNormSqPoly, hab p hp, ha0,
      zero_add, hp.2, ← pow_mul]
    have hdot : minkDot b' p = (m ^ (2 * r))⁻¹ * minkDot b p := by
      simp only [b', minkDot, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdot]
    have hm_ne : m ^ (2 * r) ≠ 0 := pow_ne_zero _ hm.ne'
    field_simp [hm_ne]
    ring
  exact sub_eq_zero.mp (homogeneous_eq_zero_of_vanish_massShell hm hhom hvan)

end

end SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering
