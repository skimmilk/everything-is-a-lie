/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering.SphereZariski
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Canonical Mass-Shell Normal Form and Homogeneous Light-Cone Asymptotics

Helper algebra and asymptotics for the kinematic 2 → 2 elastic scattering rigidity step of
Coleman–Mandula:

1. **Canonical Mass-Shell Normal Form (`canonicalPoly`):** Every `P : MvPolynomial (Fin 4) ℝ`
   agrees on `MassShell m` with `embed3 (massShellEven m P) + X 0 * embed3 (massShellOdd m P)`.
2. **Homogeneous Components & Asymptotics (`tendsto_inv_pow_mul_eval`):** For `P.totalDegree ≤ D`
   and `t⁻¹ • x t → v`, `(t ^ D)⁻¹ * eval (x t) P → eval v (P.homogeneousComponent D)`.
3. **Light-Cone Parity Vanishing (`canonical_homogeneous_eq_zero_of_vanish_futureLightCone`):**
   If the degree-`D` (`D ≥ 2`) homogeneous component of `canonicalPoly m P` vanishes on all future
   null vectors `sl2Act R masslessRep`, then that component is identically zero.
4. **Degree-1 Affine Representation & Uniqueness (`eval_eq_affine_of_totalDegree_le_one`,
   `affine_on_massShell_unique`).**
-/

namespace SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering

open SymmetryPhysics.Spacetime.Wigner
open MvPolynomial Filter Topology
open scoped BigOperators

noncomputable section

/-! ### Section 1: Spatial Embedding and Canonical Mass-Shell Normal Form -/

/-- Spatial 3-momentum projection `(p₁, p₂, p₃)` of a 4-momentum `p`. -/
def spatialPart (p : Momentum) : Fin 3 → ℝ := fun i => p i.succ

/-- Algebra embedding `ℝ[p₁, p₂, p₃] →ₐ[ℝ] ℝ[p₀, p₁, p₂, p₃]` shifting variables by `Fin.succ`. -/
def embed3 : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.rename Fin.succ

lemma eval_embed3 (p : Momentum) (A : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.eval p (embed3 A) = MvPolynomial.eval (spatialPart p) A := by
  simp only [embed3, MvPolynomial.eval_rename]
  rfl

/-- The polynomial `m² + p₁² + p₂² + p₃²` representing `p₀²` on `MassShell m`. -/
def massShellSqPoly (m : ℝ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.C (m ^ 2) + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2

lemma eval_massShellSqPoly {m : ℝ} {p : Momentum} (hp : p ∈ MassShell m) :
    MvPolynomial.eval (spatialPart p) (massShellSqPoly m) = p 0 ^ 2 := by
  have hm : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = m ^ 2 := by
    rw [← minkNormSq_eq]; exact hp.2
  simp only [massShellSqPoly, spatialPart, map_add, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  change m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = p 0 ^ 2
  linarith

/-- Even `p₀`-power part `A ∈ ℝ[p₁, p₂, p₃]` of `P` reduced modulo `p₀² = m² + |p⃗|²`. -/
def massShellEven (m : ℝ) (P : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 3) ℝ :=
  let Q := MvPolynomial.finSuccEquiv ℝ 3 P
  ∑ k ∈ Q.support.filter (fun k => k % 2 = 0), Q.coeff k * massShellSqPoly m ^ (k / 2)

/-- Odd `p₀`-power part `B ∈ ℝ[p₁, p₂, p₃]` of `P` reduced modulo `p₀² = m² + |p⃗|²`. -/
def massShellOdd (m : ℝ) (P : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 3) ℝ :=
  let Q := MvPolynomial.finSuccEquiv ℝ 3 P
  ∑ k ∈ Q.support.filter (fun k => k % 2 = 1), Q.coeff k * massShellSqPoly m ^ (k / 2)

/-- Canonical normal form `A(p⃗) + p₀ B(p⃗)` of `P` on the mass shell `MassShell m`. -/
def canonicalPoly (m : ℝ) (P : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  embed3 (massShellEven m P) + MvPolynomial.X 0 * embed3 (massShellOdd m P)

/-- `canonicalPoly m P` agrees with `P` at every point of `MassShell m`. -/
theorem eval_canonicalPoly_eq {m : ℝ} (P : MvPolynomial (Fin 4) ℝ) {p : Momentum}
    (hp : p ∈ MassShell m) :
    MvPolynomial.eval p (canonicalPoly m P) = MvPolynomial.eval p P := by
  have hcons : Fin.cons (p 0) (spatialPart p) = p := by
    ext i; refine Fin.cases rfl (fun j => rfl) i
  have hfe : MvPolynomial.eval p P =
      ((MvPolynomial.finSuccEquiv ℝ 3 P).map (MvPolynomial.eval (spatialPart p))).eval (p 0) := by
    conv_lhs => rw [← hcons]
    simp [MvPolynomial.eval_eq_eval_mv_eval']
  rw [hfe, canonicalPoly, map_add, map_mul, MvPolynomial.eval_X, eval_embed3, eval_embed3]
  set Q := MvPolynomial.finSuccEquiv ℝ 3 P
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]
  change MvPolynomial.eval (spatialPart p) (massShellEven m P) +
      p 0 * MvPolynomial.eval (spatialPart p) (massShellOdd m P) =
    ∑ k ∈ Q.support, MvPolynomial.eval (spatialPart p) (Q.coeff k) * p 0 ^ k
  have hsplit : Q.support =
      Q.support.filter (fun k => k % 2 = 0) ∪ Q.support.filter (fun k => k % 2 = 1) := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hk; rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · exact Or.inl ⟨hk, h0⟩
      · exact Or.inr ⟨hk, h1⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hdisj : Disjoint (Q.support.filter (fun k => k % 2 = 0))
      (Q.support.filter (fun k => k % 2 = 1)) := by
    rw [Finset.disjoint_left]
    intro k h0 h1
    simp only [Finset.mem_filter] at h0 h1
    omega
  rw [hsplit, Finset.sum_union hdisj, massShellEven, massShellOdd,
    map_sum, map_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_filter] at hk
    rw [map_mul, map_pow, eval_massShellSqPoly hp, ← pow_mul,
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk.2)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_filter] at hk
    rw [map_mul, map_pow, eval_massShellSqPoly hp]
    have hpow_k : p 0 ^ k = p 0 * (p 0 ^ 2) ^ (k / 2) := by
      rw [← pow_mul, ← pow_succ']; congr 1; omega
    rw [hpow_k]; ring

/-! ### Section 2: Homogeneous Components, Asymptotics, and Light-Cone Parity -/

lemma eval_smul_of_isHomogeneous {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous d) (c : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (c • x) P = c ^ d * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : Fin n, m i = d := by
    have := hP (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private lemma finsupp_degree_eq_sum {n : ℕ} (m : Fin n →₀ ℕ) :
    m.degree = m.sum (fun _ e => e) := by
  simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]

private lemma homogeneousComponent_embed3 (d : ℕ) (A : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.homogeneousComponent d (embed3 A) =
      embed3 (MvPolynomial.homogeneousComponent d A) := by
  induction A using MvPolynomial.induction_on' with
  | monomial m a =>
    have hdeg_map : (Finsupp.mapDomain Fin.succ m).degree = m.degree := by
      rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum,
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change MvPolynomial.homogeneousComponent d (MvPolynomial.rename Fin.succ (MvPolynomial.monomial m a)) =
      MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m a))
    rw [MvPolynomial.rename_monomial]
    by_cases h : m.degree = d
    · have h1 : MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m a) =
          MvPolynomial.monomial m a := by
        ext s; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
        by_cases hms : m = s
        · subst hms; simp [h]
        · simp [hms]
      have h2 : MvPolynomial.homogeneousComponent d
          (MvPolynomial.monomial (Finsupp.mapDomain Fin.succ m) a) =
          MvPolynomial.monomial (Finsupp.mapDomain Fin.succ m) a := by
        ext s; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
        by_cases hms : Finsupp.mapDomain Fin.succ m = s
        · subst hms; simp [hdeg_map, h]
        · simp [hms]
      rw [h1, h2, MvPolynomial.rename_monomial]
    · have h1 : MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m a) = 0 := by
        ext s; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero,
          MvPolynomial.coeff_monomial]
        by_cases hms : m = s
        · subst hms; simp [h]
        · simp [hms]
      have h2 : MvPolynomial.homogeneousComponent d
          (MvPolynomial.monomial (Finsupp.mapDomain Fin.succ m) a) = 0 := by
        ext s; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero,
          MvPolynomial.coeff_monomial]
        by_cases hms : Finsupp.mapDomain Fin.succ m = s
        · subst hms; simp [hdeg_map, h]
        · simp [hms]
      rw [h1, h2, map_zero]
  | add p q hp hq => simp [hp, hq]

private lemma homogeneousComponent_X0_mul (d : ℕ) (P : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial.homogeneousComponent (d + 1) (MvPolynomial.X 0 * P) =
      MvPolynomial.X 0 * MvPolynomial.homogeneousComponent d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    have hmul : MvPolynomial.X (0 : Fin 4) * MvPolynomial.monomial m a =
        MvPolynomial.monomial (Finsupp.single 0 1 + m) a := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have hdeg_add : (Finsupp.single (0 : Fin 4) 1 + m).degree = m.degree + 1 := by
      rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, add_comm]
    by_cases h : m.degree = d
    · have h1 : MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m a) =
          MvPolynomial.monomial m a := by
        ext s; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
        by_cases hms : m = s
        · subst hms; simp [h]
        · simp [hms]
      have h2 : MvPolynomial.homogeneousComponent (d + 1)
          (MvPolynomial.monomial (Finsupp.single 0 1 + m) a) =
          MvPolynomial.monomial (Finsupp.single 0 1 + m) a := by
        ext s; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
        by_cases hms : Finsupp.single (0 : Fin 4) 1 + m = s
        · subst hms; simp [hdeg_add, h]
        · simp [hms]
      rw [hmul, h1, h2, hmul]
    · have h1 : MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m a) = 0 := by
        ext s; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero,
          MvPolynomial.coeff_monomial]
        by_cases hms : m = s
        · subst hms; simp [h]
        · simp [hms]
      have h2 : MvPolynomial.homogeneousComponent (d + 1)
          (MvPolynomial.monomial (Finsupp.single 0 1 + m) a) = 0 := by
        ext s; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero,
          MvPolynomial.coeff_monomial]
        by_cases hms : Finsupp.single (0 : Fin 4) 1 + m = s
        · subst hms; simp [hdeg_add, h]
        · simp [hms]
      rw [hmul, h1, h2, mul_zero]
  | add p q hp hq => simp [mul_add, hp, hq]

/-- Leading homogeneous component of `P` is nonzero when `P.totalDegree ≥ 1`. -/
lemma homogeneousComponent_totalDegree_ne_zero {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hdeg : 1 ≤ P.totalDegree) :
    MvPolynomial.homogeneousComponent P.totalDegree P ≠ 0 := by
  have hP0 : P ≠ 0 := by
    intro h; rw [h, MvPolynomial.totalDegree_zero] at hdeg; omega
  have hsup : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP0
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image P.support (fun s => s.sum (fun _ e => e)) hsup
  have hmeq : m.degree = P.totalDegree := by
    rw [finsupp_degree_eq_sum]
    apply le_antisymm (MvPolynomial.le_totalDegree hm)
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun s hs => hmax s hs
  intro hzero
  have hc := congr_arg (fun q => MvPolynomial.coeff m q) hzero
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero, if_pos hmeq] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc

/-- Leading homogeneous asymptotics: if `P.totalDegree ≤ D` and `t⁻¹ • x t → v` as `t → ∞`, then
`(t ^ D)⁻¹ * eval (x t) P → eval v (P.homogeneousComponent D)`. -/
theorem tendsto_inv_pow_mul_eval {D : ℕ} (P : MvPolynomial (Fin 4) ℝ)
    (hD : P.totalDegree ≤ D) {x : ℝ → Momentum} {v : Momentum}
    (hx : Tendsto (fun t : ℝ => t⁻¹ • x t) atTop (nhds v)) :
    Tendsto (fun t : ℝ => (t ^ D)⁻¹ * MvPolynomial.eval (x t) P) atTop
      (nhds (MvPolynomial.eval v (MvPolynomial.homogeneousComponent D P))) := by
  have hsumP : P = ∑ r ∈ Finset.range (D + 1), MvPolynomial.homogeneousComponent r P := by
    ext s
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_homogeneousComponent]
    rw [Finset.sum_ite_eq]
    by_cases hs : s.degree ∈ Finset.range (D + 1)
    · rw [if_pos hs]
    · rw [if_neg hs]
      by_contra hc
      have hmem : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hc
      have hle : s.degree ≤ P.totalDegree := by
        rw [finsupp_degree_eq_sum]; exact MvPolynomial.le_totalDegree hmem
      exact hs (Finset.mem_range.mpr (by omega))
  have hterm : ∀ r ∈ Finset.range (D + 1),
      Tendsto (fun t : ℝ => (t ^ D)⁻¹ * MvPolynomial.eval (x t) (MvPolynomial.homogeneousComponent r P))
        atTop (nhds (if r = D then MvPolynomial.eval v (MvPolynomial.homogeneousComponent D P) else 0)) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hrle : r ≤ D := Nat.lt_succ_iff.mp hr
    have hev : Tendsto (fun t : ℝ => MvPolynomial.eval (t⁻¹ • x t) (MvPolynomial.homogeneousComponent r P))
        atTop (nhds (MvPolynomial.eval v (MvPolynomial.homogeneousComponent r P))) :=
      ((continuous_mvPoly_eval _).tendsto v).comp hx
    have hcongr : (fun t : ℝ => (t ^ D)⁻¹ * MvPolynomial.eval (x t) (MvPolynomial.homogeneousComponent r P))
        =ᶠ[atTop] fun t : ℝ =>
          (t ^ (D - r))⁻¹ * MvPolynomial.eval (t⁻¹ • x t) (MvPolynomial.homogeneousComponent r P) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have ht0 : t ≠ 0 := ht.ne'
      have hx_eq : x t = t • (t⁻¹ • x t) := by rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
      conv_lhs => rw [hx_eq]
      rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous r P)]
      have hpow : t ^ D = t ^ (D - r) * t ^ r := by rw [← pow_add, Nat.sub_add_cancel hrle]
      rw [hpow]
      field_simp [ht0]
    refine Tendsto.congr' hcongr.symm ?_
    by_cases hEq : r = D
    · subst hEq
      simpa using hev
    · rw [if_neg hEq]
      have hpos : 0 < D - r := by omega
      have hinv : Tendsto (fun t : ℝ => (t ^ (D - r))⁻¹) atTop (nhds 0) := by
        have h1 : Tendsto (fun t : ℝ => (t⁻¹) ^ (D - r)) atTop (nhds (0 ^ (D - r))) :=
          tendsto_inv_atTop_zero.pow (D - r)
        rw [zero_pow hpos.ne'] at h1
        exact h1.congr fun t => inv_pow t (D - r)
      simpa using hinv.mul hev
  have hsum_tend := tendsto_finsetSum (Finset.range (D + 1)) hterm
  rw [Finset.sum_ite_eq' (Finset.range (D + 1)) D] at hsum_tend
  simp only [Finset.mem_range, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte] at hsum_tend
  refine hsum_tend.congr fun t => ?_
  conv_rhs => rw [hsumP]
  rw [map_sum, Finset.mul_sum]

/-- If `canonicalPoly m P` has degree `D ≥ 2` and its degree-`D` homogeneous component vanishes on
all future null vectors `sl2Act R masslessRep`, then that component is identically zero. -/
theorem canonical_homogeneous_eq_zero_of_vanish_futureLightCone {m : ℝ} {D : ℕ}
    (hD : 2 ≤ D) (P : MvPolynomial (Fin 4) ℝ)
    (hvan : ∀ R : SL2C,
      MvPolynomial.eval (sl2Act R masslessRep)
        (MvPolynomial.homogeneousComponent D (canonicalPoly m P)) = 0) :
    MvPolynomial.homogeneousComponent D (canonicalPoly m P) = 0 := by
  set A := massShellEven m P
  set B := massShellOdd m P
  set A_D := MvPolynomial.homogeneousComponent D A
  set B_Dm1 := MvPolynomial.homogeneousComponent (D - 1) B
  have hH : MvPolynomial.homogeneousComponent D (canonicalPoly m P) =
      embed3 A_D + MvPolynomial.X 0 * embed3 B_Dm1 := by
    have hD1 : D = (D - 1) + 1 := by omega
    unfold canonicalPoly
    rw [map_add, homogeneousComponent_embed3]
    conv_lhs => rw [hD1]
    rw [homogeneousComponent_X0_mul, homogeneousComponent_embed3, ← hD1]
  have hnull : ∀ v : Fin 3 → ℝ, v ≠ 0 →
      MvPolynomial.eval v A_D = 0 ∧ MvPolynomial.eval v B_Dm1 = 0 := by
    intro v hv
    set r : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
    have hr_pos : 0 < r := by
      refine Real.sqrt_pos.mpr ?_
      by_contra hle
      push Not at hle
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      exact hv (by ext i; fin_cases i <;> assumption)
    have hr_sq : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := Real.sq_sqrt (by positivity)
    let qPos : Momentum := ![r, v 0, v 1, v 2]
    let qNeg : Momentum := ![r, -v 0, -v 1, -v 2]
    have hqPos_null : minkNormSq qPos = 0 := by rw [minkNormSq_eq]; simp [qPos]; linarith
    have hqNeg_null : minkNormSq qNeg = 0 := by rw [minkNormSq_eq]; simp [qNeg]; linarith
    obtain ⟨R₁, hR₁⟩ := sl2Act_futureMassless_transitive hqPos_null (by simpa [qPos] using hr_pos)
    obtain ⟨R₂, hR₂⟩ := sl2Act_futureMassless_transitive hqNeg_null (by simpa [qNeg] using hr_pos)
    have he1 : MvPolynomial.eval v A_D + r * MvPolynomial.eval v B_Dm1 = 0 := by
      have h := hvan R₁
      rw [hR₁, hH, map_add, map_mul, MvPolynomial.eval_X, eval_embed3, eval_embed3] at h
      have hsp : spatialPart qPos = v := by ext i; fin_cases i <;> rfl
      simpa [qPos, hsp] using h
    have he2 : MvPolynomial.eval (-v) A_D + r * MvPolynomial.eval (-v) B_Dm1 = 0 := by
      have h := hvan R₂
      rw [hR₂, hH, map_add, map_mul, MvPolynomial.eval_X, eval_embed3, eval_embed3] at h
      have hsp : spatialPart qNeg = -v := by ext i; fin_cases i <;> rfl
      simpa [qNeg, hsp] using h
    have hnegA : MvPolynomial.eval (-v) A_D = (-1 : ℝ) ^ D * MvPolynomial.eval v A_D := by
      rw [show (-v : Fin 3 → ℝ) = (-1 : ℝ) • v by ext i; simp]
      exact eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous D A) (-1) v
    have hnegB : MvPolynomial.eval (-v) B_Dm1 = -((-1 : ℝ) ^ D * MvPolynomial.eval v B_Dm1) := by
      rw [show (-v : Fin 3 → ℝ) = (-1 : ℝ) • v by ext i; simp,
        eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous (D - 1) B) (-1) v]
      have hpow : (-1 : ℝ) ^ D = (-1 : ℝ) * (-1 : ℝ) ^ (D - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow]; ring
    rw [hnegA, hnegB] at he2
    have hfactor : (-1 : ℝ) ^ D * (MvPolynomial.eval v A_D - r * MvPolynomial.eval v B_Dm1) = 0 := by
      linarith
    have hsign : (-1 : ℝ) ^ D ≠ 0 := pow_ne_zero D (by norm_num)
    have he2' : MvPolynomial.eval v A_D - r * MvPolynomial.eval v B_Dm1 = 0 :=
      (mul_eq_zero.mp hfactor).resolve_left hsign
    have hA0 : MvPolynomial.eval v A_D = 0 := by linarith
    have hB0 : MvPolynomial.eval v B_Dm1 = 0 := by
      have : r * MvPolynomial.eval v B_Dm1 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hr_pos.ne'
    exact ⟨hA0, hB0⟩
  have hA_zero : A_D = 0 := by
    refine mvPoly_eq_zero_of_eq_zero_on_box (fun _ => 1) (fun _ => 2) (fun _ => by norm_num) A_D ?_
    intro v hv
    have hv0 : v ≠ 0 := fun h => by have := (hv 0).1; rw [h] at this; norm_num at this
    exact (hnull v hv0).1
  have hB_zero : B_Dm1 = 0 := by
    refine mvPoly_eq_zero_of_eq_zero_on_box (fun _ => 1) (fun _ => 2) (fun _ => by norm_num) B_Dm1 ?_
    intro v hv
    have hv0 : v ≠ 0 := fun h => by have := (hv 0).1; rw [h] at this; norm_num at this
    exact (hnull v hv0).2
  rw [hH, hA_zero, hB_zero]; simp

/-! ### Section 3: Degree-1 Characterization and Mass-Shell Affine Uniqueness -/

/-- Any 4-variable polynomial of total degree `≤ 1` is an affine Minkowski linear functional. -/
theorem eval_eq_affine_of_totalDegree_le_one (P : MvPolynomial (Fin 4) ℝ)
    (hdeg : P.totalDegree ≤ 1) :
    ∃ (a : ℝ) (b : Momentum), ∀ p : Momentum, MvPolynomial.eval p P = a + minkDot b p := by
  let S : Finset (Fin 4 →₀ ℕ) :=
    {0, Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1, Finsupp.single 3 1}
  have hsub : P.support ⊆ S := by
    intro m hm
    have h1 : m 0 + m 1 + m 2 + m 3 ≤ 1 := by
      have hle := MvPolynomial.le_totalDegree hm
      have hsum : m.sum (fun _ e => e) = m 0 + m 1 + m 2 + m 3 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
      omega
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    have hcases : (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0) ∨
        (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0) ∨
        (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0 ∧ m 3 = 0) ∨
        (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1 ∧ m 3 = 0) ∨
        (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 1) := by omega
    rcases hcases with ⟨h0, h1', h2, h3⟩ | ⟨h0, h1', h2, h3⟩ | ⟨h0, h1', h2, h3⟩ |
      ⟨h0, h1', h2, h3⟩ | ⟨h0, h1', h2, h3⟩
    · left; ext i; fin_cases i <;> simp [h0, h1', h2, h3]
    · right; left; ext i; fin_cases i <;> simp [h0, h1', h2, h3]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1', h2, h3]
    · right; right; right; left; ext i; fin_cases i <;> simp [h0, h1', h2, h3]
    · right; right; right; right; ext i; fin_cases i <;> simp [h0, h1', h2, h3]
  refine ⟨P.coeff 0,
    ![P.coeff (Finsupp.single 0 1), -P.coeff (Finsupp.single 1 1),
      -P.coeff (Finsupp.single 2 1), -P.coeff (Finsupp.single 3 1)], fun p => ?_⟩
  rw [MvPolynomial.eval_eq']
  have hsum_eq : ∑ d ∈ P.support, P.coeff d * ∏ i : Fin 4, p i ^ d i =
      ∑ d ∈ S, P.coeff d * ∏ i : Fin 4, p i ^ d i := by
    refine Finset.sum_subset hsub ?_
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [hsum_eq]
  have hd01 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h; have := Finsupp.ext_iff.mp h 0; simp at this
  have hd02 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h; have := Finsupp.ext_iff.mp h 1; simp at this
  have hd03 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 2 1 := by
    intro h; have := Finsupp.ext_iff.mp h 2; simp at this
  have hd04 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 3 1 := by
    intro h; have := Finsupp.ext_iff.mp h 3; simp at this
  have hne : ∀ {i j : Fin 4}, i ≠ j → Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := by
    intro i j hij h; have := Finsupp.ext_iff.mp h i; simp [hij] at this
  simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    hd01, hd02, hd03, hd04, hne (by decide : (0 : Fin 4) ≠ 1), hne (by decide : (0 : Fin 4) ≠ 2),
    hne (by decide : (0 : Fin 4) ≠ 3), hne (by decide : (1 : Fin 4) ≠ 2),
    hne (by decide : (1 : Fin 4) ≠ 3), hne (by decide : (2 : Fin 4) ≠ 3),
    or_self, not_false_eq_true, Fin.prod_univ_four, Finsupp.coe_zero, Pi.zero_apply,
    pow_zero, Finsupp.single_apply, minkDot]
  simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false, pow_one, pow_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Uniqueness of Affine Representation on `MassShell m`:** If `a₁ + b₁ · p = a₂ + b₂ · p`
for all `p ∈ MassShell m` (`m > 0`), then `a₁ = a₂` and `b₁ = b₂`. -/
theorem affine_on_massShell_unique {m : ℝ} (hm : 0 < m) {a₁ a₂ : ℝ} {b₁ b₂ : Momentum}
    (h : ∀ p ∈ MassShell m, a₁ + minkDot b₁ p = a₂ + minkDot b₂ p) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 := h (massiveRep m) (massiveRep_mem_massShell hm)
  have hE_gt : m < cmEnergy m 1 := by
    have h1 : m ^ 2 < cmEnergy m 1 ^ 2 := by rw [cmEnergy_sq]; linarith
    nlinarith [cmEnergy_pos hm 1, sq_nonneg (cmEnergy m 1 - m)]
  have h1p := h (cmMomentum m 1 e1Dir) (cmMomentum_onShell hm 1 e1Dir_mem_unitSphere2)
  have h1m := h (cmMomentum m 1 (-e1Dir)) (cmMomentum_onShell hm 1 (neg_mem_unitSphere2 e1Dir_mem_unitSphere2))
  have h2p := h (cmMomentum m 1 e2Dir) (cmMomentum_onShell hm 1 e2Dir_mem_unitSphere2)
  have h2m := h (cmMomentum m 1 (-e2Dir)) (cmMomentum_onShell hm 1 (neg_mem_unitSphere2 e2Dir_mem_unitSphere2))
  have h3p := h (cmMomentum m 1 e3Dir) (cmMomentum_onShell hm 1 e3Dir_mem_unitSphere2)
  have h3m := h (cmMomentum m 1 (-e3Dir)) (cmMomentum_onShell hm 1 (neg_mem_unitSphere2 e3Dir_mem_unitSphere2))
  simp only [massiveRep, cmMomentum, e1Dir, e2Dir, e3Dir, minkDot,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.neg_apply, mul_one, mul_zero, mul_neg, neg_zero, sub_zero, sub_neg_eq_add] at h0 h1p h1m h2p h2m h3p h3m
  have hb1 : b₁ 1 = b₂ 1 := by linarith
  have hb2 : b₁ 2 = b₂ 2 := by linarith
  have hb3 : b₁ 3 = b₂ 3 := by linarith
  have hdiff : (b₁ 0 - b₂ 0) * (cmEnergy m 1 - m) = 0 := by linarith
  have hb0 : b₁ 0 = b₂ 0 := by
    have hne : cmEnergy m 1 - m ≠ 0 := by linarith
    linarith [(mul_eq_zero.mp hdiff).resolve_right hne]
  have ha : a₁ = a₂ := by rw [hb0] at h0; linarith
  exact ⟨ha, by ext i; fin_cases i <;> assumption⟩

end

end SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering
