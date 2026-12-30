/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering.Kinematics
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Zariski Density of Open Subsets on `ℝⁿ`, the Future Timelike Cone, and the 2-Sphere `S²`

Elementary polynomial vanishing theorems used in the kinematic 2 → 2 elastic scattering rigidity
step of Coleman–Mandula:

1. **Open-Box and Open-Set Vanishing (`mvPoly_eq_zero_of_eq_zero_on_box`,
   `mvPoly_eq_zero_of_eq_zero_on_open`):** A real multivariate polynomial `P : MvPolynomial (Fin n) ℝ`
   vanishing on a nonempty open box (or any nonempty open set) in `Fin n → ℝ` is identically zero.
2. **Future Timelike Cone Vanishing (`mvPoly_eq_zero_of_eq_zero_on_futureTimelikeCone`):** Any
   `P : MvPolynomial (Fin 4) ℝ` vanishing on `{ p | 0 < p 0 ∧ 0 < minkNormSq p }` is zero.
3. **2-Sphere Zariski Density (`mvPoly_eq_zero_of_eq_zero_on_open_sphere2`):** Via explicit
   rational stereographic projection `ℝ² → S² \ {(0, 0, -1)}`, any `P : MvPolynomial (Fin 3) ℝ`
   vanishing on a nonempty open subset `U ⊆ UnitSphere2` vanishes on all of `UnitSphere2`.
-/

namespace SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering

open SymmetryPhysics.Spacetime.Wigner
open MvPolynomial Filter Topology
open scoped BigOperators

noncomputable section

/-! ### Section 1: Polynomial Vanishing on Nonempty Open Boxes and Open Sets -/

/-- A real univariate polynomial vanishing on a nonempty open interval `(a, b)` is zero. -/
private lemma poly_eq_zero_of_eq_zero_on_Ioo {a b : ℝ} (hab : a < b) (q : Polynomial ℝ)
    (hq : ∀ t ∈ Set.Ioo a b, q.eval t = 0) : q = 0 := by
  by_contra hne
  have hsub : Set.Ioo a b ⊆ (q.roots.toFinset : Set ℝ) := by
    intro t ht
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hq t ht
  exact (Set.Ioo_infinite hab) ((q.roots.toFinset.finite_toSet).subset hsub)

/-- A real multivariate polynomial vanishing on a nonempty open box `∏ i, (a i, b i)` is zero. -/
theorem mvPoly_eq_zero_of_eq_zero_on_box :
    ∀ {n : ℕ} (a b : Fin n → ℝ) (_ : ∀ i, a i < b i) (P : MvPolynomial (Fin n) ℝ),
      (∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Ioo (a i) (b i)) → MvPolynomial.eval x P = 0) →
      P = 0
  | 0, _, _, _, P, hP => by
    have h0 : MvPolynomial.eval Fin.elim0 P = 0 := hP Fin.elim0 (fun i => Fin.elim0 i)
    have heq : P = MvPolynomial.C (P.coeff 0) :=
      ((MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).symm_apply_apply P).symm
    have hcoeff : P.coeff 0 = 0 := by
      have := congr_arg (MvPolynomial.eval Fin.elim0) heq
      simpa [h0] using this.symm
    rw [heq, hcoeff, map_zero]
  | n + 1, a, b, hab, P, hP => by
    set Q : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n P
    have hQ : Q = 0 := by
      apply Polynomial.ext
      intro d
      simp only [Polynomial.coeff_zero]
      refine mvPoly_eq_zero_of_eq_zero_on_box (fun i => a i.succ) (fun i => b i.succ)
        (fun i => hab i.succ) (Q.coeff d) (fun y hy => ?_)
      set qy : Polynomial ℝ := Q.map (MvPolynomial.eval y)
      have hqy : qy = 0 := by
        refine poly_eq_zero_of_eq_zero_on_Ioo (hab 0) qy (fun t ht => ?_)
        have hcons : ∀ i : Fin (n + 1), Fin.cons (α := fun _ => ℝ) t y i ∈ Set.Ioo (a i) (b i) :=
          fun i => Fin.cases ht hy i
        have heval : qy.eval t = MvPolynomial.eval (Fin.cons (α := fun _ => ℝ) t y) P := by
          simp only [qy, Q, MvPolynomial.eval_eq_eval_mv_eval']
        rw [heval]
        exact hP (Fin.cons (α := fun _ => ℝ) t y) hcons
      have hcoeff := congr_arg (fun f : Polynomial ℝ => f.coeff d) hqy
      simpa [qy, Polynomial.coeff_map] using hcoeff
    exact (MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [Q] using hQ)

/-- A real multivariate polynomial vanishing on a nonempty open subset of `Fin n → ℝ` is zero. -/
theorem mvPoly_eq_zero_of_eq_zero_on_open {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : IsOpen V) (hne : V.Nonempty) (P : MvPolynomial (Fin n) ℝ)
    (hP : ∀ x ∈ V, MvPolynomial.eval x P = 0) : P = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  refine mvPoly_eq_zero_of_eq_zero_on_box (fun i => x₀ i - ε) (fun i => x₀ i + ε)
    (fun i => by linarith) P (fun x hx => hP x (hball ?_))
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

/-- Any `P : MvPolynomial (Fin 4) ℝ` vanishing on the open future timelike cone is zero. -/
theorem mvPoly_eq_zero_of_eq_zero_on_futureTimelikeCone (P : MvPolynomial (Fin 4) ℝ)
    (hP : ∀ p : Momentum, 0 < p 0 → 0 < minkNormSq p → MvPolynomial.eval p P = 0) : P = 0 := by
  let a : Fin 4 → ℝ := ![2, -(1 / 2 : ℝ), -(1 / 2 : ℝ), -(1 / 2 : ℝ)]
  let b : Fin 4 → ℝ := ![3, (1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)]
  refine mvPoly_eq_zero_of_eq_zero_on_box a b ?_ P (fun p hp => hP p ?_ ?_)
  · intro i; fin_cases i <;> norm_num [a, b]
  · have h0 := (hp 0).1; simp [a] at h0; linarith
  · rw [minkNormSq_eq]
    have h0 := (hp 0).1; have h1a := (hp 1).1; have h1b := (hp 1).2
    have h2a := (hp 2).1; have h2b := (hp 2).2; have h3a := (hp 3).1; have h3b := (hp 3).2
    simp [a, b] at h0 h1a h1b h2a h2b h3a h3b
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]

/-! ### Section 2: Rational Stereographic Projection and 2-Sphere Zariski Density -/

/-- Inverse stereographic projection `ℝ² → S² \ {(0, 0, -1)}` from the south pole. -/
def stereoInv (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let r2 := x 0 ^ 2 + x 1 ^ 2
  ![(2 * x 0) / (1 + r2), (2 * x 1) / (1 + r2), (1 - r2) / (1 + r2)]

private lemma stereoDenom_pos (x : Fin 2 → ℝ) : 0 < 1 + (x 0 ^ 2 + x 1 ^ 2) := by
  positivity

lemma stereoInv_mem_unitSphere2 (x : Fin 2 → ℝ) : stereoInv x ∈ UnitSphere2 := by
  have hd : 1 + (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := (stereoDenom_pos x).ne'
  change (stereoInv x 0) ^ 2 + (stereoInv x 1) ^ 2 + (stereoInv x 2) ^ 2 = 1
  simp only [stereoInv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hd]
  ring

lemma continuous_stereoInv : Continuous stereoInv := by
  rw [continuous_pi_iff]
  intro i
  have hden : Continuous (fun x : Fin 2 → ℝ => 1 + (x 0 ^ 2 + x 1 ^ 2)) := by fun_prop
  have hne : ∀ x : Fin 2 → ℝ, 1 + (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := fun x => (stereoDenom_pos x).ne'
  fin_cases i
  · exact (Continuous.div (by fun_prop) hden hne)
  · exact (Continuous.div (by fun_prop) hden hne)
  · exact (Continuous.div (by fun_prop) hden hne)

/-- Every point of `S²` other than the south pole `(0, 0, -1)` lies in the image of `stereoInv`. -/
lemma stereoInv_surj_of_ne_south {u : Fin 3 → ℝ} (hu : u ∈ UnitSphere2) (h2 : u 2 ≠ -1) :
    ∃ x : Fin 2 → ℝ, stereoInv x = u := by
  have h12 : 1 + u 2 ≠ 0 := by intro h; apply h2; linarith
  refine ⟨![u 0 / (1 + u 2), u 1 / (1 + u 2)], ?_⟩
  have hu' : u 0 ^ 2 + u 1 ^ 2 = 1 - u 2 ^ 2 := by
    have : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := hu; linarith
  have hr2 : (u 0 / (1 + u 2)) ^ 2 + (u 1 / (1 + u 2)) ^ 2 = (1 - u 2) / (1 + u 2) := by
    field_simp [h12]
    nlinarith [hu']
  have hden : 1 + ((u 0 / (1 + u 2)) ^ 2 + (u 1 / (1 + u 2)) ^ 2) = 2 / (1 + u 2) := by
    rw [hr2]; field_simp [h12]; ring
  have hnum2 : 1 - ((u 0 / (1 + u 2)) ^ 2 + (u 1 / (1 + u 2)) ^ 2) = (2 * u 2) / (1 + u 2) := by
    rw [hr2]; field_simp [h12]; ring
  ext i
  fin_cases i
  · change (2 * (u 0 / (1 + u 2))) / (1 + ((u 0 / (1 + u 2)) ^ 2 + (u 1 / (1 + u 2)) ^ 2)) = u 0
    rw [hden]; field_simp [h12]
  · change (2 * (u 1 / (1 + u 2))) / (1 + ((u 0 / (1 + u 2)) ^ 2 + (u 1 / (1 + u 2)) ^ 2)) = u 1
    rw [hden]; field_simp [h12]
  · change (1 - ((u 0 / (1 + u 2)) ^ 2 + (u 1 / (1 + u 2)) ^ 2)) /
        (1 + ((u 0 / (1 + u 2)) ^ 2 + (u 1 / (1 + u 2)) ^ 2)) = u 2
    rw [hden, hnum2]; field_simp [h12]

/-- Cleared-denominator polynomial in `ℝ[s, t]` representing `(1 + s² + t²)^d · P(stereoInv(s, t))`. -/
private def stereoClearedPoly (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 2) ℝ :=
  let d := P.totalDegree
  let X0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  let den : MvPolynomial (Fin 2) ℝ := 1 + X0 ^ 2 + X1 ^ 2
  let num2 : MvPolynomial (Fin 2) ℝ := 1 - X0 ^ 2 - X1 ^ 2
  ∑ m ∈ P.support,
    MvPolynomial.C (P.coeff m) *
      (2 * X0) ^ (m 0) * (2 * X1) ^ (m 1) * num2 ^ (m 2) *
      den ^ (d - (m 0 + m 1 + m 2))

private lemma eval_stereoClearedPoly (P : MvPolynomial (Fin 3) ℝ) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (stereoClearedPoly P) =
      (1 + (x 0 ^ 2 + x 1 ^ 2)) ^ P.totalDegree * MvPolynomial.eval (stereoInv x) P := by
  have hd : 1 + (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := (stereoDenom_pos x).ne'
  rw [stereoClearedPoly, map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m 0 + m 1 + m 2 ≤ P.totalDegree := by
    have h1 : m.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
    have h2 : m.sum (fun _ e => e) = m 0 + m 1 + m 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
    omega
  rw [Fin.prod_univ_three]
  simp only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat,
    MvPolynomial.eval_C, MvPolynomial.eval_X, stereoInv,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hpow : (1 + (x 0 ^ 2 + x 1 ^ 2)) ^ P.totalDegree =
      (1 + (x 0 ^ 2 + x 1 ^ 2)) ^ (m 0 + m 1 + m 2) *
        (1 + (x 0 ^ 2 + x 1 ^ 2)) ^ (P.totalDegree - (m 0 + m 1 + m 2)) := by
    rw [← pow_add, Nat.add_sub_of_le hdeg]
  rw [hpow, div_pow, div_pow, div_pow]
  have hsum : (1 + (x 0 ^ 2 + x 1 ^ 2)) ^ (m 0 + m 1 + m 2) =
      (1 + (x 0 ^ 2 + x 1 ^ 2)) ^ (m 0) * (1 + (x 0 ^ 2 + x 1 ^ 2)) ^ (m 1) *
        (1 + (x 0 ^ 2 + x 1 ^ 2)) ^ (m 2) := by
    rw [pow_add, pow_add]
  rw [hsum]
  have hden_eq : 1 + x 0 ^ 2 + x 1 ^ 2 = 1 + (x 0 ^ 2 + x 1 ^ 2) := by ring
  have hnum_eq : 1 - x 0 ^ 2 - x 1 ^ 2 = 1 - (x 0 ^ 2 + x 1 ^ 2) := by ring
  rw [hden_eq, hnum_eq]
  field_simp [hd]

/-- Sequence `stereoInv ![t, 0]` converges to the south pole `![0, 0, -1]` as `t → ∞`. -/
private lemma tendsto_stereoInv_south :
    Tendsto (fun t : ℝ => stereoInv ![t, 0]) atTop (nhds (![0, 0, -1] : Fin 3 → ℝ)) := by
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · have h0 : Tendsto (fun t : ℝ => 2 * t⁻¹ / (t⁻¹ ^ 2 + 1)) atTop (nhds (2 * 0 / (0 ^ 2 + 1))) :=
      ((tendsto_inv_atTop_zero.const_mul 2).div
        ((tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds) (by norm_num))
    simp only [mul_zero, zero_div] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : t ≠ 0 := ht.ne'
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    change 2 * t⁻¹ / (t⁻¹ ^ 2 + 1) = (2 * t) / (1 + (t ^ 2 + (0 : ℝ) ^ 2))
    field_simp [ht0, hden]; ring
  · simp [stereoInv]
  · have h0 : Tendsto (fun t : ℝ => (t⁻¹ ^ 2 - 1) / (t⁻¹ ^ 2 + 1)) atTop
        (nhds ((0 ^ 2 - 1) / (0 ^ 2 + 1))) :=
      (((tendsto_inv_atTop_zero.pow 2).sub tendsto_const_nhds).div
        ((tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds) (by norm_num))
    norm_num at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : t ≠ 0 := ht.ne'
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    change ((t ^ 2)⁻¹ - 1) / ((t ^ 2)⁻¹ + 1) =
      (1 - (t ^ 2 + (0 : ℝ) ^ 2)) / (1 + (t ^ 2 + (0 : ℝ) ^ 2))
    field_simp [ht0, hden]; ring

/-- Evaluation of a fixed `MvPolynomial (Fin n) ℝ` is continuous in the evaluation point. -/
lemma continuous_mvPoly_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    have h : (fun x : Fin n → ℝ => MvPolynomial.eval x (p + q)) =
        fun x => MvPolynomial.eval x p + MvPolynomial.eval x q := by ext x; simp
    rw [h]; exact hp.add hq
  | mul_X p i hp =>
    have h : (fun x : Fin n → ℝ => MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x => MvPolynomial.eval x p * x i := by ext x; simp
    rw [h]; exact hp.mul (continuous_apply i)

private lemma sphere2_vanish_of_open_ne_south {U : Set UnitSphere2} (hU : IsOpen U)
    {u₀ : UnitSphere2} (hu₀ : u₀ ∈ U) (hsouth : u₀.1 2 ≠ -1)
    (P : MvPolynomial (Fin 3) ℝ) (hP : ∀ u ∈ U, MvPolynomial.eval u.1 P = 0) :
    ∀ u ∈ UnitSphere2, MvPolynomial.eval u P = 0 := by
  let φ : (Fin 2 → ℝ) → UnitSphere2 := fun x => ⟨stereoInv x, stereoInv_mem_unitSphere2 x⟩
  have hφ : Continuous φ := continuous_stereoInv.subtype_mk stereoInv_mem_unitSphere2
  obtain ⟨x₀, hx₀⟩ := stereoInv_surj_of_ne_south u₀.2 hsouth
  have hW_open : IsOpen (φ ⁻¹' U) := hU.preimage hφ
  have hW_ne : (φ ⁻¹' U).Nonempty := ⟨x₀, by change ⟨stereoInv x₀, _⟩ ∈ U; simpa [hx₀] using hu₀⟩
  have hQ0 : stereoClearedPoly P = 0 := by
    refine mvPoly_eq_zero_of_eq_zero_on_open hW_open hW_ne (stereoClearedPoly P) (fun x hx => ?_)
    rw [eval_stereoClearedPoly, hP (φ x) hx, mul_zero]
  have hall_ne : ∀ x : Fin 2 → ℝ, MvPolynomial.eval (stereoInv x) P = 0 := fun x => by
    have h := eval_stereoClearedPoly P x
    rw [hQ0, map_zero] at h
    have hpos : (1 + (x 0 ^ 2 + x 1 ^ 2)) ^ P.totalDegree ≠ 0 :=
      pow_ne_zero _ (stereoDenom_pos x).ne'
    exact (mul_eq_zero.mp h.symm).resolve_left hpos
  intro u hu
  by_cases h2 : u 2 = -1
  · have hu_eq : u = ![0, 0, -1] := by
      have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := hu
      rw [h2] at hu'
      have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      ext i; fin_cases i <;> simp [h0, h1, h2]
    rw [hu_eq]
    have htend : Tendsto (fun t : ℝ => MvPolynomial.eval (stereoInv ![t, 0]) P) atTop
        (nhds (MvPolynomial.eval (![0, 0, -1] : Fin 3 → ℝ) P)) :=
      ((continuous_mvPoly_eval P).tendsto _).comp tendsto_stereoInv_south
    have hconst : (fun t : ℝ => MvPolynomial.eval (stereoInv ![t, 0]) P) = fun _ => 0 := by
      ext t; exact hall_ne ![t, 0]
    rw [hconst] at htend
    exact (tendsto_nhds_unique htend tendsto_const_nhds)
  · obtain ⟨x, rfl⟩ := stereoInv_surj_of_ne_south hu h2
    exact hall_ne x

/-- **2-Sphere Zariski Density:** Any real polynomial `P : MvPolynomial (Fin 3) ℝ` vanishing
on a nonempty open subset `U ⊆ UnitSphere2` vanishes everywhere on `UnitSphere2`. -/
theorem mvPoly_eq_zero_of_eq_zero_on_open_sphere2 {U : Set UnitSphere2}
    (hU : IsOpen U) (hne : U.Nonempty) (P : MvPolynomial (Fin 3) ℝ)
    (hP : ∀ u ∈ U, MvPolynomial.eval u.1 P = 0) :
    ∀ u ∈ UnitSphere2, MvPolynomial.eval u P = 0 := by
  obtain ⟨u₀, hu₀⟩ := hne
  by_cases hsouth : u₀.1 2 ≠ -1
  · exact sphere2_vanish_of_open_ne_south hU hu₀ hsouth P hP
  · push Not at hsouth
    let negMap : UnitSphere2 → UnitSphere2 := fun u => ⟨-u.1, neg_mem_unitSphere2 u.2⟩
    have hneg_cont : Continuous negMap :=
      (continuous_neg.comp continuous_subtype_val).subtype_mk (fun u => neg_mem_unitSphere2 u.2)
    let U' : Set UnitSphere2 := negMap ⁻¹' U
    have hU'_open : IsOpen U' := hU.preimage hneg_cont
    have hu₀' : negMap u₀ ∈ U' := by
      change negMap (negMap u₀) ∈ U
      have : negMap (negMap u₀) = u₀ := Subtype.ext (neg_neg u₀.1)
      rwa [this]
    have hsouth' : (negMap u₀).1 2 ≠ -1 := by
      change -(u₀.1 2) ≠ -1
      rw [hsouth]; norm_num
    let P' : MvPolynomial (Fin 3) ℝ := MvPolynomial.bind₁ (fun i : Fin 3 => -MvPolynomial.X i) P
    have hevalP' : ∀ (Q : MvPolynomial (Fin 3) ℝ) (v : Fin 3 → ℝ),
        MvPolynomial.eval v (MvPolynomial.bind₁ (fun i : Fin 3 => -MvPolynomial.X i) Q) =
          MvPolynomial.eval (-v) Q := by
      intro Q v
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp => simp [map_mul, hp]
    have hvan' := sphere2_vanish_of_open_ne_south hU'_open hu₀' hsouth' P' (fun u hu => by
      dsimp [P']; rw [hevalP']; exact hP (negMap u) hu)
    intro u hu
    have h := hvan' (-u) (neg_mem_unitSphere2 hu)
    dsimp [P'] at h
    rwa [hevalP', neg_neg] at h

end

end SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering
