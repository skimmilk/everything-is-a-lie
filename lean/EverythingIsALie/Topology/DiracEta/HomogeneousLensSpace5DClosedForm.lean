/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.DiracEta.HomogeneousLensSpace5DEta
import EverythingIsALie.Topology.DiracEta.LensSpace3DDiracEta

/-!
# Closed-Form Dirac Abel Limit on Five-Dimensional Homogeneous Lens Spaces

Evaluates the Abel limit of the Dirac spectral asymmetry on the homogeneous
five-dimensional lens space `L₅(m) = S⁵ / ℤ_m` for every cyclic order `m ≥ 2`
and every odd auxiliary twist `q = 2r + 1` with `0 ≤ r < m`:

1. Real trigonometric reduction of the finite equivariant average to
   `-1 / (4m) * ∑_{j=1}^{m-1} sin(π q j / m) / sin³(π j / m)`.
2. Exact closed form for `∑_{j=1}^{m-1} sin(π (2r + 1) j / m) / sin³(π j / m)`
   via second-difference induction and the Dirichlet kernel sum.
3. Closed-form Abel limits for general odd twist `q = 2r + 1`, canonical twist
   `q = 1` (`-(m² - 1) / (12m)`), and twist `q = 3` (`-(m - 1)(m - 3) / (4m)`),
   together with concrete evaluations and exact Dai–Freed phase periodicity.
-/

namespace EverythingIsALie.Topology
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open EverythingIsALie.Lie
open Filter
open scoped _root_.Topology

/-! ## Part 1: Real Trigonometric Reduction -/

private lemma eqAsymTerm_at_one' {z u : ℂ} (hz : z ≠ 0) (hd : z⁻¹ - z ≠ 0) :
    eqAsymTerm z u 1 = -2 * u / (z⁻¹ - z) ^ 3 := by
  have hprod : (1 - z ^ 2) * (1 - z⁻¹ ^ 2) = -(z⁻¹ - z) ^ 2 := by field_simp; ring
  simp only [eqAsymTerm, Complex.ofReal_one, one_mul]
  rw [← mul_pow, hprod, show (-((z⁻¹ - z) ^ 2)) ^ 3 = -((z⁻¹ - z) ^ 6) by ring]
  exact (div_eq_div_iff (neg_ne_zero.mpr (pow_ne_zero 6 hd)) (pow_ne_zero 3 hd)).2 (by ring)

private lemma sin_pi_mul_div_pos {m j : ℕ} (hj : j ∈ Finset.Ico 1 m) :
    0 < Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) := by
  rcases Finset.mem_Ico.mp hj with ⟨hj1, hjm⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hjm' : (j : ℝ) < m := by exact_mod_cast hjm
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos]))

private lemma halfAngle_pow_eq_exp (m k : ℕ) :
    homogeneousLensSpace5DHalfAngle m ^ k =
      Complex.exp (((Real.pi * (k : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [homogeneousLensSpace5DHalfAngle, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma halfAngle_pow_inv_sub (m j : ℕ) :
    (homogeneousLensSpace5DHalfAngle m ^ j)⁻¹ - homogeneousLensSpace5DHalfAngle m ^ j =
      -2 * Complex.I * (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ) := by
  set θ : ℝ := Real.pi * (j : ℝ) / (m : ℝ)
  have hpos : homogeneousLensSpace5DHalfAngle m ^ j =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [halfAngle_pow_eq_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hneg : (homogeneousLensSpace5DHalfAngle m ^ j)⁻¹ =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [halfAngle_pow_eq_exp, ← Complex.exp_neg,
      show -(((θ : ℝ) : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hneg, hpos]; ring

private lemma sum_Ico_reflect {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Ico 1 m, f (m - j) = ∑ j ∈ Finset.Ico 1 m, f j := by
  refine Finset.sum_nbij (fun j => m - j)
    (fun j hj => by rcases Finset.mem_Ico.mp hj with ⟨_, _⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun a ha b hb hab => by
      dsimp only at hab; rcases Finset.mem_Ico.mp ha with ⟨_, _⟩
      rcases Finset.mem_Ico.mp hb with ⟨_, _⟩; omega)
    (fun j hj => by
      rcases Finset.mem_Ico.mp hj with ⟨_, _⟩
      exact ⟨m - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩)
    (fun _ _ => rfl)

/-- For every cyclic order `m ≥ 2` and odd twist `q`, the finite equivariant average in the
5D homogeneous lens-space Abel limit reduces to a purely real trigonometric sum. -/
theorem homogeneousLensSpace5D_sum_eq_real_trig {m q : ℕ} (hm : 2 ≤ m) (hq : Odd q) :
    let ζ := homogeneousLensSpace5DHalfAngle m
    (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m, eqAsymTerm (ζ ^ j) ((ζ ^ q) ^ j) 1 =
      ((-1 / (4 * (m : ℝ)) *
        ∑ j ∈ Finset.Ico 1 m,
          Real.sin (Real.pi * (q : ℝ) * (j : ℝ) / (m : ℝ)) /
            Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) ^ 3 : ℝ) : ℂ) := by
  dsimp only
  set ζ := homogeneousLensSpace5DHalfAngle m
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hterm : ∀ j ∈ Finset.Ico 1 m,
      eqAsymTerm (ζ ^ j) ((ζ ^ q) ^ j) 1 =
        (Complex.I / 4) *
          Complex.exp (((Real.pi * (q : ℝ) * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) /
          (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ) ^ 3 := by
    intro j hj
    have hsin_ne : (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (sin_pi_mul_div_pos hj))
    have hd_eq : (ζ ^ j)⁻¹ - ζ ^ j =
        -2 * Complex.I * (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ) :=
      halfAngle_pow_inv_sub m j
    have hd_ne : (ζ ^ j)⁻¹ - ζ ^ j ≠ 0 := by
      rw [hd_eq]; exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hsin_ne
    have hcube : ((ζ ^ j)⁻¹ - ζ ^ j) ^ 3 =
        8 * Complex.I * (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ) ^ 3 := by
      rw [hd_eq]; linear_combination -8 * Complex.I * (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ) ^ 3 * Complex.I_sq
    have hu : (ζ ^ q) ^ j =
        Complex.exp (((Real.pi * (q : ℝ) * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [← pow_mul, halfAngle_pow_eq_exp]; congr 2; push_cast; ring
    rw [eqAsymTerm_at_one' (pow_ne_zero j hζ0) hd_ne, hcube, hu]
    have h8 : (8 : ℂ) * Complex.I * (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (pow_ne_zero 3 hsin_ne)
    field_simp [h8, hsin_ne, Complex.I_ne_zero]
    linear_combination -8 * Complex.I_sq
  let F : ℕ → ℂ := fun j =>
    Complex.exp (((Real.pi * (q : ℝ) * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) /
      (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ) ^ 3
  have hsum_eq : ∑ j ∈ Finset.Ico 1 m, eqAsymTerm (ζ ^ j) ((ζ ^ q) ^ j) 1 =
      (Complex.I / 4) * ∑ j ∈ Finset.Ico 1 m, F j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [hterm j hj, mul_div_assoc]
  have hpair : ∀ j ∈ Finset.Ico 1 m,
      F j + F (m - j) =
        2 * Complex.I * (Real.sin (Real.pi * (q : ℝ) * (j : ℝ) / (m : ℝ)) : ℂ) /
          (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ) ^ 3 := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨_, hjm⟩
    have hjm_le : j ≤ m := le_of_lt hjm
    have hsin_refl : Real.sin (Real.pi * ((m - j : ℕ) : ℝ) / (m : ℝ)) =
        Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) := by
      rw [Nat.cast_sub hjm_le,
        show Real.pi * ((m : ℝ) - (j : ℝ)) / (m : ℝ) = Real.pi - Real.pi * (j : ℝ) / (m : ℝ) by
          field_simp [hm0],
        Real.sin_pi_sub]
    set φ : ℝ := Real.pi * (q : ℝ) * (j : ℝ) / (m : ℝ)
    have harg_refl :
        (((Real.pi * (q : ℝ) * ((m - j : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        (q : ℂ) * (Real.pi * Complex.I) + (((-φ : ℝ) : ℂ) * Complex.I) := by
      rw [Nat.cast_sub hjm_le,
        show Real.pi * (q : ℝ) * ((m : ℝ) - (j : ℝ)) / (m : ℝ) = (q : ℝ) * Real.pi - φ by
          dsimp [φ]; field_simp [hm0]]
      push_cast; ring
    have hexp_refl :
        Complex.exp (((Real.pi * (q : ℝ) * ((m - j : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        -Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
      rw [harg_refl, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, hq.neg_one_pow]
      ring
    have hdiff : Complex.exp (((φ : ℝ) : ℂ) * Complex.I) + -Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) =
        2 * Complex.I * (Real.sin φ : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    dsimp only [F]
    rw [hsin_refl, hexp_refl, ← add_div, hdiff]
  have h2S : 2 * ∑ j ∈ Finset.Ico 1 m, F j =
      2 * Complex.I * ∑ j ∈ Finset.Ico 1 m,
        (Real.sin (Real.pi * (q : ℝ) * (j : ℝ) / (m : ℝ)) : ℂ) /
          (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ) ^ 3 := by
    calc 2 * ∑ j ∈ Finset.Ico 1 m, F j
        = (∑ j ∈ Finset.Ico 1 m, F j) + (∑ j ∈ Finset.Ico 1 m, F (m - j)) := by
          rw [sum_Ico_reflect m F, two_mul]
      _ = ∑ j ∈ Finset.Ico 1 m, (F j + F (m - j)) := (Finset.sum_add_distrib).symm
      _ = ∑ j ∈ Finset.Ico 1 m,
            2 * Complex.I * (Real.sin (Real.pi * (q : ℝ) * (j : ℝ) / (m : ℝ)) : ℂ) /
              (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ) ^ 3 := Finset.sum_congr rfl hpair
      _ = 2 * Complex.I * ∑ j ∈ Finset.Ico 1 m,
            (Real.sin (Real.pi * (q : ℝ) * (j : ℝ) / (m : ℝ)) : ℂ) /
              (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ) ^ 3 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hS : ∑ j ∈ Finset.Ico 1 m, F j =
      Complex.I * ∑ j ∈ Finset.Ico 1 m,
        (Real.sin (Real.pi * (q : ℝ) * (j : ℝ) / (m : ℝ)) : ℂ) /
          (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ) ^ 3 := by
    apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num); rw [h2S]; ring
  rw [hsum_eq, hS]
  have hcoeff : (m : ℂ)⁻¹ * (Complex.I / 4) * Complex.I = -1 / (4 * (m : ℂ)) := by
    field_simp [hmC]; linear_combination Complex.I_sq
  rw [← mul_assoc, ← mul_assoc, hcoeff]
  push_cast; rfl

/-! ## Part 2: Closed-Form Trigonometric Sum -/

/-- The odd-harmonic inverse-sine-cubed sum `∑_{j=1}^{m-1} sin((2r+1) π j / m) / sin³(π j / m)`. -/
noncomputable def sinOddCubeSum (m r : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 m,
    Real.sin (Real.pi * (2 * (r : ℝ) + 1) * (j : ℝ) / (m : ℝ)) /
      Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) ^ 3

private lemma sin_odd_div_sin_eq_dirichlet (k : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Real.sin ((2 * (k : ℝ) + 1) * θ) / Real.sin θ =
      1 + 2 * ∑ l ∈ Finset.Ico 1 (k + 1), Real.cos (2 * (l : ℝ) * θ) := by
  induction k with
  | zero => simp [div_self hsin]
  | succ k ih =>
    have hstep : Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) -
        Real.sin ((2 * (k : ℝ) + 1) * θ) =
        2 * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      have ha : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = 2 * ((k + 1 : ℕ) : ℝ) * θ + θ := by
        push_cast; ring
      have hb : (2 * (k : ℝ) + 1) * θ = 2 * ((k + 1 : ℕ) : ℝ) * θ - θ := by
        push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
    have hdiv : Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) / Real.sin θ =
        Real.sin ((2 * (k : ℝ) + 1) * θ) / Real.sin θ +
          2 * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * θ) := by
      rw [div_eq_iff hsin, add_mul (Real.sin ((2 * (k : ℝ) + 1) * θ) / Real.sin θ),
        div_mul_cancel₀ _ hsin]
      linarith
    rw [hdiv, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]; ring

private lemma sum_cos_two_pi_mul_div {m l : ℕ} (hm : 2 ≤ m) (hl1 : 1 ≤ l) (hlm : l < m) :
    ∑ j ∈ Finset.Ico 1 m, Real.cos (2 * Real.pi * (l : ℝ) * (j : ℝ) / (m : ℝ)) = -1 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hprim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
  set ω : ℂ := ζ ^ l
  have hω_ne : ω ≠ 1 := hprim.pow_ne_one_of_pos_of_lt (by omega) hlm
  have hω_pow : ω ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  have hgeom : ∑ j ∈ Finset.range m, ω ^ j = 0 := by
    rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div]
  have hIco : ∑ j ∈ Finset.Ico 1 m, ω ^ j = -1 := by
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < m), pow_zero] at hgeom
    linear_combination hgeom
  have hre : (∑ j ∈ Finset.Ico 1 m, ω ^ j).re = -1 := by rw [hIco]; simp
  rw [Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hωj : ω ^ j =
      Complex.exp (((2 * Real.pi * (l : ℝ) * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
    dsimp [ω, ζ]; rw [← pow_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hωj, Complex.exp_ofReal_mul_I_re]

private lemma sum_dirichlet_kernel_Ico {m k : ℕ} (hm : 2 ≤ m) (hk : k < m) :
    ∑ j ∈ Finset.Ico 1 m,
      Real.sin (Real.pi * (2 * (k : ℝ) + 1) * (j : ℝ) / (m : ℝ)) /
        Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) =
      (m : ℝ) - 1 - 2 * (k : ℝ) := by
  have hterm : ∀ j ∈ Finset.Ico 1 m,
      Real.sin (Real.pi * (2 * (k : ℝ) + 1) * (j : ℝ) / (m : ℝ)) /
        Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) =
        1 + 2 * ∑ l ∈ Finset.Ico 1 (k + 1),
          Real.cos (2 * Real.pi * (l : ℝ) * (j : ℝ) / (m : ℝ)) := by
    intro j hj
    have hsin_ne : Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) ≠ 0 :=
      ne_of_gt (sin_pi_mul_div_pos hj)
    have harg : Real.pi * (2 * (k : ℝ) + 1) * (j : ℝ) / (m : ℝ) =
        (2 * (k : ℝ) + 1) * (Real.pi * (j : ℝ) / (m : ℝ)) := by ring
    rw [harg, sin_odd_div_sin_eq_dirichlet k hsin_ne]
    congr 2
    exact Finset.sum_congr rfl fun l _ => by congr 1; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∑ l ∈ Finset.Ico 1 (k + 1),
      ∑ j ∈ Finset.Ico 1 m, Real.cos (2 * Real.pi * (l : ℝ) * (j : ℝ) / (m : ℝ)) = -(k : ℝ) := by
    have hconst : ∀ l ∈ Finset.Ico 1 (k + 1),
        ∑ j ∈ Finset.Ico 1 m, Real.cos (2 * Real.pi * (l : ℝ) * (j : ℝ) / (m : ℝ)) = -1 := by
      intro l hl
      rcases Finset.mem_Ico.mp hl with ⟨hl1, hlk⟩
      exact sum_cos_two_pi_mul_div hm hl1 (by omega)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico,
      show k + 1 - 1 = k by omega, nsmul_eq_mul]
    ring
  rw [hinner, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  ring

private lemma sin_second_diff_identity (r : ℕ) (θ : ℝ) :
    Real.sin ((2 * (r : ℝ) + 5) * θ) - 2 * Real.sin ((2 * (r : ℝ) + 3) * θ) +
        Real.sin ((2 * (r : ℝ) + 1) * θ) =
      -4 * Real.sin θ ^ 2 * Real.sin ((2 * (r : ℝ) + 3) * θ) := by
  have hplus : (2 * (r : ℝ) + 5) * θ = (2 * (r : ℝ) + 3) * θ + 2 * θ := by ring
  have hminus : (2 * (r : ℝ) + 1) * θ = (2 * (r : ℝ) + 3) * θ - 2 * θ := by ring
  rw [hplus, hminus, Real.sin_add, Real.sin_sub, Real.cos_two_mul']
  linear_combination 2 * Real.sin ((2 * (r : ℝ) + 3) * θ) * Real.sin_sq_add_cos_sq θ

/-- Closed-form evaluation of `sinOddCubeSum m r` for all `m ≥ 2` and `0 ≤ r < m`. -/
theorem sin_odd_div_sin_cube_sum {m r : ℕ} (hm : 2 ≤ m) (hr : r < m) :
    sinOddCubeSum m r =
      ((2 * (r : ℝ) + 1) * (m : ℝ) ^ 2 - 6 * (r : ℝ) * ((r : ℝ) + 1) * (m : ℝ) +
        (2 * (r : ℝ) + 1) * (2 * (r : ℝ) ^ 2 + 2 * (r : ℝ) - 1)) / 3 := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 =>
      have h0 : sinOddCubeSum m 0 =
          ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) ^ 2 := by
        unfold sinOddCubeSum
        refine Finset.sum_congr rfl fun j hj => ?_
        have hsin_ne : Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) ≠ 0 :=
          ne_of_gt (sin_pi_mul_div_pos hj)
        rw [show Real.pi * (2 * ((0 : ℕ) : ℝ) + 1) * (j : ℝ) / (m : ℝ) =
            Real.pi * (j : ℝ) / (m : ℝ) by simp]
        field_simp [hsin_ne]
      rw [h0, LensSpace3DDiracEta.sum_inv_sin_sq_eq m hm]; simp; ring
    | 1 =>
      have h1 : sinOddCubeSum m 1 =
          3 * (∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) ^ 2) -
            4 * ((m : ℝ) - 1) := by
        unfold sinOddCubeSum
        have hterm : ∀ j ∈ Finset.Ico 1 m,
            Real.sin (Real.pi * (2 * ((1 : ℕ) : ℝ) + 1) * (j : ℝ) / (m : ℝ)) /
              Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) ^ 3 =
            3 * ((1 : ℝ) / Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) ^ 2) - 4 := by
          intro j hj
          have hsin_ne : Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) ≠ 0 :=
            ne_of_gt (sin_pi_mul_div_pos hj)
          rw [show Real.pi * (2 * ((1 : ℕ) : ℝ) + 1) * (j : ℝ) / (m : ℝ) =
              3 * (Real.pi * (j : ℝ) / (m : ℝ)) by norm_num; ring,
            Real.sin_three_mul]
          field_simp [hsin_ne]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        ring
      rw [h1, LensSpace3DDiracEta.sum_inv_sin_sq_eq m hm]; push_cast; ring
    | r + 2 =>
      have hr0 := ih r (by omega) (by omega)
      have hr1 := ih (r + 1) (by omega) (by omega)
      have hdiff : sinOddCubeSum m (r + 2) - 2 * sinOddCubeSum m (r + 1) + sinOddCubeSum m r =
          -4 * ∑ j ∈ Finset.Ico 1 m,
            Real.sin (Real.pi * (2 * ((r + 1 : ℕ) : ℝ) + 1) * (j : ℝ) / (m : ℝ)) /
              Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) := by
        unfold sinOddCubeSum
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        set θ : ℝ := Real.pi * (j : ℝ) / (m : ℝ)
        have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt (sin_pi_mul_div_pos hj)
        have ha : Real.pi * (2 * ((r + 2 : ℕ) : ℝ) + 1) * (j : ℝ) / (m : ℝ) =
            (2 * (r : ℝ) + 5) * θ := by dsimp [θ]; push_cast; ring
        have hb : Real.pi * (2 * ((r + 1 : ℕ) : ℝ) + 1) * (j : ℝ) / (m : ℝ) =
            (2 * (r : ℝ) + 3) * θ := by dsimp [θ]; push_cast; ring
        have hc : Real.pi * (2 * (r : ℝ) + 1) * (j : ℝ) / (m : ℝ) =
            (2 * (r : ℝ) + 1) * θ := by dsimp [θ]; ring
        rw [ha, hb, hc,
          show 2 * (Real.sin ((2 * (r : ℝ) + 3) * θ) / Real.sin θ ^ 3) =
            (2 * Real.sin ((2 * (r : ℝ) + 3) * θ)) / Real.sin θ ^ 3 by ring,
          ← sub_div, ← add_div, sin_second_diff_identity r θ]
        have hs2 : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hsin_ne
        calc -4 * Real.sin θ ^ 2 * Real.sin ((2 * (r : ℝ) + 3) * θ) / Real.sin θ ^ 3
            = (-4 * Real.sin ((2 * (r : ℝ) + 3) * θ) * Real.sin θ ^ 2) /
                (Real.sin θ * Real.sin θ ^ 2) := by ring
          _ = -4 * Real.sin ((2 * (r : ℝ) + 3) * θ) / Real.sin θ :=
                mul_div_mul_right _ _ hs2
          _ = -4 * (Real.sin ((2 * (r : ℝ) + 3) * θ) / Real.sin θ) := by ring
      rw [sum_dirichlet_kernel_Ico hm (by omega : r + 1 < m)] at hdiff
      push_cast at hr1 hdiff ⊢
      linear_combination hdiff + 2 * hr1 - hr0

/-- Equivalent form of `sin_odd_div_sin_cube_sum` in terms of the odd twist `q = 2r + 1`. -/
theorem sin_odd_div_sin_cube_sum_q {m r : ℕ} (hm : 2 ≤ m) (hr : r < m) :
    sinOddCubeSum m r =
      (2 * (2 * (r : ℝ) + 1) * (m : ℝ) ^ 2 - 3 * ((2 * (r : ℝ) + 1) ^ 2 - 1) * (m : ℝ) +
        (2 * (r : ℝ) + 1) * ((2 * (r : ℝ) + 1) ^ 2 - 3)) / 6 := by
  rw [sin_odd_div_sin_cube_sum hm hr]; ring

/-! ## Part 3: Closed-Form 5D Abel Limits, Benchmarks, and Dai–Freed Periodicity -/

/-- Closed-form Abel limit on `L₅(m)` for every order `m ≥ 2` and every odd twist `q = 2r + 1`
with `0 ≤ r < m`. -/
theorem homogeneousLensSpace5D_closed_form_abel_limit {m r : ℕ} (hm : 2 ≤ m) (hr : r < m) :
    Tendsto
      (homogeneousLensSpace5DAbelSeries (ζ := homogeneousLensSpace5DHalfAngle m)
        (Complex.exp_ne_zero _) (homogeneousLensSpace5DHalfAngle m ^ (2 * r + 1)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (((-(2 * (2 * (r : ℝ) + 1) * (m : ℝ) ^ 2 - 3 * ((2 * (r : ℝ) + 1) ^ 2 - 1) * (m : ℝ) +
        (2 * (r : ℝ) + 1) * ((2 * (r : ℝ) + 1) ^ 2 - 3)) / (24 * (m : ℝ)) : ℝ) : ℂ))) := by
  have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
  obtain ⟨hnorm, hζm, hum, hprim⟩ :=
    homogeneousLensSpace5D_canonical_phases (m := m) (q := 2 * r + 1) (by omega) hodd
  have hlim := homogeneousLensSpace5D_abel_limit hm hnorm hζm hum hprim
  have htrig := homogeneousLensSpace5D_sum_eq_real_trig hm hodd
  dsimp only at htrig
  have hsum_cast :
      (∑ j ∈ Finset.Ico 1 m,
        Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * (j : ℝ) / (m : ℝ)) /
          Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) ^ 3) = sinOddCubeSum m r := by
    unfold sinOddCubeSum
    exact Finset.sum_congr rfl fun j _ => by push_cast; rfl
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval :
      (m : ℂ)⁻¹ *
        ∑ j ∈ Finset.Ico 1 m,
          eqAsymTerm (homogeneousLensSpace5DHalfAngle m ^ j)
            ((homogeneousLensSpace5DHalfAngle m ^ (2 * r + 1)) ^ j) 1 =
      (((-(2 * (2 * (r : ℝ) + 1) * (m : ℝ) ^ 2 - 3 * ((2 * (r : ℝ) + 1) ^ 2 - 1) * (m : ℝ) +
        (2 * (r : ℝ) + 1) * ((2 * (r : ℝ) + 1) ^ 2 - 3)) / (24 * (m : ℝ))) : ℝ) : ℂ) := by
    rw [htrig, hsum_cast, sin_odd_div_sin_cube_sum_q hm hr]
    congr 1; field_simp [hm0]; ring
  rw [hval] at hlim
  exact hlim

/-- Canonical twist `q = 1`: the Abel limit on `L₅(m)` equals `-(m² - 1) / (12m)` for all `m ≥ 2`. -/
theorem homogeneousLensSpace5D_canonical_abel_limit {m : ℕ} (hm : 2 ≤ m) :
    Tendsto
      (homogeneousLensSpace5DAbelSeries (ζ := homogeneousLensSpace5DHalfAngle m)
        (Complex.exp_ne_zero _) (homogeneousLensSpace5DHalfAngle m))
      (𝓝[<] (1 : ℝ))
      (𝓝 (((-((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ)) : ℝ) : ℂ))) := by
  have h := homogeneousLensSpace5D_closed_form_abel_limit (m := m) (r := 0) hm (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq :
      (-(2 * (2 * ((0 : ℕ) : ℝ) + 1) * (m : ℝ) ^ 2 -
        3 * ((2 * ((0 : ℕ) : ℝ) + 1) ^ 2 - 1) * (m : ℝ) +
        (2 * ((0 : ℕ) : ℝ) + 1) * ((2 * ((0 : ℕ) : ℝ) + 1) ^ 2 - 3)) / (24 * (m : ℝ))) =
      -((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ)) := by field_simp [hm0]; ring
  simpa only [mul_zero, zero_add, pow_one, heq] using h

/-- Twist `q = 3`: the Abel limit on `L₅(m)` equals `-(m - 1)(m - 3) / (4m)` for all `m ≥ 2`. -/
theorem homogeneousLensSpace5D_twist3_abel_limit {m : ℕ} (hm : 2 ≤ m) :
    Tendsto
      (homogeneousLensSpace5DAbelSeries (ζ := homogeneousLensSpace5DHalfAngle m)
        (Complex.exp_ne_zero _) (homogeneousLensSpace5DHalfAngle m ^ 3))
      (𝓝[<] (1 : ℝ))
      (𝓝 (((-(((m : ℝ) - 1) * ((m : ℝ) - 3)) / (4 * (m : ℝ)) : ℝ) : ℂ))) := by
  have h := homogeneousLensSpace5D_closed_form_abel_limit (m := m) (r := 1) hm (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq :
      (-(2 * (2 * ((1 : ℕ) : ℝ) + 1) * (m : ℝ) ^ 2 -
        3 * ((2 * ((1 : ℕ) : ℝ) + 1) ^ 2 - 1) * (m : ℝ) +
        (2 * ((1 : ℕ) : ℝ) + 1) * ((2 * ((1 : ℕ) : ℝ) + 1) ^ 2 - 3)) / (24 * (m : ℝ))) =
      -(((m : ℝ) - 1) * ((m : ℝ) - 3)) / (4 * (m : ℝ)) := by field_simp [hm0]; ring
  simpa only [show 2 * 1 + 1 = 3 by rfl, heq] using h

/-- Concrete benchmark Abel limits on `L₅(2)` through `L₅(6)`. -/
theorem homogeneousLensSpace5D_benchmarks :
    Tendsto (homogeneousLensSpace5DAbelSeries (ζ := homogeneousLensSpace5DHalfAngle 2)
      (Complex.exp_ne_zero _) (homogeneousLensSpace5DHalfAngle 2)) (𝓝[<] (1 : ℝ))
      (𝓝 (-(1 / 8 : ℂ))) ∧
    Tendsto (homogeneousLensSpace5DAbelSeries (ζ := homogeneousLensSpace5DHalfAngle 3)
      (Complex.exp_ne_zero _) (homogeneousLensSpace5DHalfAngle 3)) (𝓝[<] (1 : ℝ))
      (𝓝 (-(2 / 9 : ℂ))) ∧
    Tendsto (homogeneousLensSpace5DAbelSeries (ζ := homogeneousLensSpace5DHalfAngle 4)
      (Complex.exp_ne_zero _) (homogeneousLensSpace5DHalfAngle 4)) (𝓝[<] (1 : ℝ))
      (𝓝 (-(5 / 16 : ℂ))) ∧
    Tendsto (homogeneousLensSpace5DAbelSeries (ζ := homogeneousLensSpace5DHalfAngle 4)
      (Complex.exp_ne_zero _) (homogeneousLensSpace5DHalfAngle 4 ^ 3)) (𝓝[<] (1 : ℝ))
      (𝓝 (-(3 / 16 : ℂ))) ∧
    Tendsto (homogeneousLensSpace5DAbelSeries (ζ := homogeneousLensSpace5DHalfAngle 5)
      (Complex.exp_ne_zero _) (homogeneousLensSpace5DHalfAngle 5)) (𝓝[<] (1 : ℝ))
      (𝓝 (-(2 / 5 : ℂ))) ∧
    Tendsto (homogeneousLensSpace5DAbelSeries (ζ := homogeneousLensSpace5DHalfAngle 6)
      (Complex.exp_ne_zero _) (homogeneousLensSpace5DHalfAngle 6)) (𝓝[<] (1 : ℝ))
      (𝓝 (-(35 / 72 : ℂ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert homogeneousLensSpace5D_canonical_abel_limit (m := 2) (by omega) using 2; norm_num
  · convert homogeneousLensSpace5D_canonical_abel_limit (m := 3) (by omega) using 2; norm_num
  · convert homogeneousLensSpace5D_canonical_abel_limit (m := 4) (by omega) using 2; norm_num
  · convert homogeneousLensSpace5D_twist3_abel_limit (m := 4) (by omega) using 2; norm_num
  · convert homogeneousLensSpace5D_canonical_abel_limit (m := 5) (by omega) using 2; norm_num
  · convert homogeneousLensSpace5D_canonical_abel_limit (m := 6) (by omega) using 2; norm_num

/-- Exact Dai–Freed phase periodicity for the canonical `q = 1` twist on `L₅(m)`:
`exp(2π i N (η / 2)) = 1` if and only if `(24m / gcd(m² - 1, 24m)) ∣ N`. -/
theorem homogeneousLensSpace5D_dai_freed_phase_eq_one_iff {m : ℕ} (hm : 2 ≤ m) (N : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) *
        (((-((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ))) / 2 : ℝ) : ℂ)) = 1 ↔
      (24 * m / Nat.gcd (m ^ 2 - 1) (24 * m)) ∣ N := by
  set a : ℕ := m ^ 2 - 1
  set b : ℕ := 24 * m
  have ha_cast : (a : ℝ) = (m : ℝ) ^ 2 - 1 := by
    dsimp [a]; rw [Nat.cast_sub (by nlinarith : 1 ≤ m ^ 2)]; push_cast; rfl
  have hb_pos : 0 < b := by omega
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a hb_pos
  have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hratio : (N : ℝ) * ((-((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ))) / 2) =
      -((N : ℝ) * (a : ℝ) / (b : ℝ)) := by
    rw [ha_cast]; dsimp [b]; push_cast; field_simp [hm_ne]; ring
  rw [Complex.exp_eq_one_iff]
  have hstep1 :
      (∃ k : ℤ,
        2 * Real.pi * Complex.I * (N : ℂ) *
          (((-((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ))) / 2 : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I)) ↔
      (∃ k : ℤ, ((N : ℝ) * (a : ℝ)) / (b : ℝ) = (k : ℝ)) := by
    constructor
    · rintro ⟨k, hk⟩; refine ⟨-k, ?_⟩
      have hC : (N : ℂ) * (((-((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ))) / 2 : ℝ) : ℂ) = (k : ℂ) :=
        mul_left_cancel₀ hpi_ne (by linear_combination hk)
      have hR : (N : ℝ) * ((-((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ))) / 2) = (k : ℝ) := by exact_mod_cast hC
      rw [hratio] at hR; push_cast; linarith
    · rintro ⟨k, hk⟩; refine ⟨-k, ?_⟩
      have hR : (N : ℝ) * ((-((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ))) / 2) = ((-k : ℤ) : ℝ) := by
        rw [hratio]; push_cast; linarith
      have hC : (N : ℂ) * (((-((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ))) / 2 : ℝ) : ℂ) = ((-k : ℤ) : ℂ) := by
        exact_mod_cast hR
      linear_combination (2 * Real.pi * Complex.I) * hC
  rw [hstep1]
  have hstep2 : (∃ k : ℤ, ((N : ℝ) * (a : ℝ)) / (b : ℝ) = (k : ℝ)) ↔ b ∣ N * a := by
    constructor
    · rintro ⟨k, hk⟩
      have hk_mul : ((N * a : ℕ) : ℝ) = (k : ℝ) * (b : ℝ) := by push_cast; exact (div_eq_iff hb_ne).mp hk
      have hk_nonneg : 0 ≤ k := by
        have hnonneg : (0 : ℝ) ≤ (k : ℝ) * (b : ℝ) := by rw [← hk_mul]; positivity
        exact_mod_cast nonneg_of_mul_nonneg_left hnonneg (by exact_mod_cast hb_pos : (0 : ℝ) < b)
      have hk_eq : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nonneg
      exact ⟨k.toNat, by exact_mod_cast (show ((N * a : ℕ) : ℝ) = ((b * k.toNat : ℕ) : ℝ) by
        rw [hk_mul, Nat.cast_mul b k.toNat, hk_eq, mul_comm])⟩
    · rintro ⟨q, hq⟩; refine ⟨(q : ℤ), ?_⟩
      rw [div_eq_iff hb_ne]; exact_mod_cast (show N * a = q * b by linarith)
  rw [hstep2]
  set g := Nat.gcd a b
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hcop : Nat.Coprime (b / g) (a / g) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  constructor
  · intro hdvd
    have hmul : g * (b / g) ∣ g * (N * (a / g)) := by
      rw [Nat.mul_div_cancel' hgb, ← mul_left_comm, Nat.mul_div_cancel' hga]; exact hdvd
    exact hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left hg_pos).mp hmul)
  · intro hdvd
    have hmul : g * (b / g) ∣ g * (N * (a / g)) :=
      Nat.mul_dvd_mul_left g (dvd_mul_of_dvd_left hdvd (a / g))
    rw [Nat.mul_div_cancel' hgb, ← mul_left_comm, Nat.mul_div_cancel' hga] at hmul
    exact hmul

/-- Concrete Dai–Freed phase periodicity at `m = 2` (`16 ∣ N`), `m = 3` (`9 ∣ N`),
and `m = 4` (`32 ∣ N`). -/
theorem homogeneousLensSpace5D_dai_freed_periodicity_benchmarks (N : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) *
        (((-((2 : ℝ) ^ 2 - 1) / (12 * (2 : ℝ))) / 2 : ℝ) : ℂ)) = 1 ↔ 16 ∣ N) ∧
    (Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) *
        (((-((3 : ℝ) ^ 2 - 1) / (12 * (3 : ℝ))) / 2 : ℝ) : ℂ)) = 1 ↔ 9 ∣ N) ∧
    (Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) *
        (((-((4 : ℝ) ^ 2 - 1) / (12 * (4 : ℝ))) / 2 : ℝ) : ℂ)) = 1 ↔ 32 ∣ N) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [show 24 * 2 / Nat.gcd (2 ^ 2 - 1) (24 * 2) = 16 by decide] using
      homogeneousLensSpace5D_dai_freed_phase_eq_one_iff (m := 2) (by omega) N
  · simpa [show 24 * 3 / Nat.gcd (3 ^ 2 - 1) (24 * 3) = 9 by decide] using
      homogeneousLensSpace5D_dai_freed_phase_eq_one_iff (m := 3) (by omega) N
  · simpa [show 24 * 4 / Nat.gcd (4 ^ 2 - 1) (24 * 4) = 32 by decide] using
      homogeneousLensSpace5D_dai_freed_phase_eq_one_iff (m := 4) (by omega) N

end EverythingIsALie.Topology