/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.HigherForm.MaxwellHodgeFrame
import Mathlib.MeasureTheory.Group.Integral

/-!
# 4D Abelian Maxwell `SL(2, ℤ)` S-Duality on Closed 4-Manifolds

This module proves Witten's (1995) exact modular transformation law for the flux (instanton) sum
of the four-dimensional Abelian Maxwell partition function (excluding the one-loop oscillator
determinant factor, which shifts weights from `(b₊/2, b₋/2)` to `((χ+σ)/4, (χ−σ)/4)`) on any closed
oriented 4-manifold with unimodular symmetric intersection form `Q : Matrix (Fin n) (Fin n) ℤ` and
any compatible positive-definite Hodge period metric `G : Matrix (Fin n) (Fin n) ℝ` satisfying
`Q G⁻¹ Q = G` (equivalently `⋆² = 1` for the Hodge star `⋆ = G⁻¹ Q` on `H²(M⁴; ℝ)`):

1. **Exact Twisted S-Duality and Mixed 1-Form Anomaly (`maxwellZTwisted_S_duality`):**
   For any background magnetic and electric 2-form fluxes `B, E : Fin n → ℝ`,
   `Z(−1/τ; −E, B) = (−i τ)^(b₊/2) (i conj τ)^(b₋/2) exp(−2πi Bᵀ Q E) Z(τ; B, E)`.
2. **Untwisted and Pure-Magnetic S-Duality (`maxwellZ_S_duality`, `maxwellZTwisted_S_duality_magnetic`):**
   Recovers the exact modular anomaly `(b₊/2, b₋/2)` and the exchange of magnetic background flux
   `B ∈ (1/N) ℤⁿ` with electric background phase under `S : τ ↦ −1/τ`.
3. **Spin vs. Non-Spin `θ`-Periodicity Dichotomy:** Even unimodular `Q` satisfies `Z(τ + 1) = Z(τ)`;
   arbitrary symmetric `Q` satisfies `Z(τ + 2) = Z(τ)`; shifting by a characteristic (Wu) vector
   `w / 2` yields the universal gravitational phase `exp(πi σ(Q) / 4)` via Van der Blij's theorem;
   and non-Spin `ℂℙ²` strictly breaks `2π`-periodicity (`Z(i + 1) ≠ Z(i)`).
4. **Concrete 4-Manifold Benchmarks:** Explicit modular laws for `S² × S²`, `ℂℙ²`, `E₈`, and `K3`,
   packaged in `maxwell_s_duality_4manifold_master`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.MaxwellSDuality

open Matrix Complex Real MeasureTheory EverythingIsALie.Topology.VanDerBlij
open scoped Matrix BigOperators Real

noncomputable section

/-- Twisted flux (instanton) sum of the 4D Abelian Maxwell partition function (excluding the
one-loop oscillator factor) on a closed 4-manifold with intersection form `Q`, Hodge metric `G`,
coupling `τ ∈ ℍ`, background magnetic 2-form flux `B`, and background electric 2-form flux `E`. -/
def maxwellZTwisted {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (τ : UHP) (B E : Fin n → ℝ) : ℂ :=
  ∑' k : Fin n → ℤ,
    Complex.exp (-π * quadC (maxwellMat Q G τ) (fun i => (k i : ℝ) + B i) +
      2 * π * I * (((E ⬝ᵥ (latticeReal Q *ᵥ (fun i => (k i : ℝ) + B i))) : ℝ) : ℂ))

/-- Untwisted flux (instanton) sum of the 4D Abelian Maxwell partition function (excluding the
one-loop oscillator factor): `Z_Q(G, τ) = ∑_{x ∈ ℤⁿ} exp(−π xᵀ A(τ) x)`. -/
def maxwellZ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (τ : UHP) : ℂ :=
  maxwellZTwisted Q G τ 0 0

lemma maxwellZ_eq_tsum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (τ : UHP) :
    maxwellZ Q G τ = ∑' k : Fin n → ℤ,
      Complex.exp (-π * quadC (maxwellMat Q G τ) (fun i => (k i : ℝ))) := by
  simp [maxwellZ, maxwellZTwisted]

private lemma latticeReal_dot_int {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n → ℤ) :
    (fun i => (a i : ℝ)) ⬝ᵥ (latticeReal Q *ᵥ (fun i => (b i : ℝ))) = ((a ⬝ᵥ (Q *ᵥ b) : ℤ) : ℝ) := by
  simp only [dotProduct, Matrix.mulVec, latticeReal, Matrix.map_apply]; push_cast; rfl

/-- **Witten (1995) Exact Twisted S-Duality on Any Unimodular 4-Manifold:**
For every unimodular symmetric intersection form `Q`, compatible Hodge metric `G`, coupling `τ ∈ ℍ`,
and background magnetic/electric 2-form fluxes `B, E : Fin n → ℝ`,
`Z(−1/τ; −E, B) = (−i τ)^(b₊/2) (i conj τ)^(b₋/2) exp(−2πi Bᵀ Q E) Z(τ; B, E)`. -/
theorem maxwellZTwisted_S_duality {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det)
    (hG : IsHodgeMetric Q G) (τ : UHP) (B E : Fin n → ℝ) :
    maxwellZTwisted Q G (sl2Act sl2S τ) (-E) B =
      (-I * τ.1) ^ ((posCount Q : ℂ) / 2) *
        (I * starRingEnd ℂ τ.1) ^ ((negCount Q : ℂ) / 2) *
        Complex.exp (-2 * π * I * (((B ⬝ᵥ (latticeReal Q *ᵥ E)) : ℝ) : ℂ)) *
        maxwellZTwisted Q G τ B E := by
  let A := maxwellMat Q G τ
  have hAsymm : A.IsSymm := maxwellMat_isSymm hSymm hG τ
  have hApos : (EverythingIsALie.Topology.VanDerBlij.realPart A).PosDef := realPart_maxwellMat_posDef hG τ
  have hQT : (latticeReal Q)ᵀ = latticeReal Q := transpose_latticeReal hSymm
  let C_BE : ℂ := Complex.exp (-π * quadC A B + 2 * π * I * (((E ⬝ᵥ (latticeReal Q *ᵥ B)) : ℝ) : ℂ))
  let b_BE : Fin n → ℂ := fun i =>
    -(∑ j : Fin n, A i j * (B j : ℂ)) + I * ((latticeReal Q *ᵥ E) i : ℂ)
  have hshift_fn : ∀ x : Fin n → ℝ,
      Complex.exp (-π * quadC A (fun i => x i + B i) +
          2 * π * I * (((E ⬝ᵥ (latticeReal Q *ᵥ (fun i => x i + B i))) : ℝ) : ℂ)) =
        C_BE * gaussFn A b_BE x := fun x => by
    dsimp only [C_BE, gaussFn]; rw [← Complex.exp_add]; congr 1
    have hq : quadC A (fun i => x i + B i) =
        quadC A x + 2 * (∑ i : Fin n, (∑ j : Fin n, A i j * (B j : ℂ)) * (x i : ℂ)) + quadC A B := by
      simp only [quadC, Complex.ofReal_add]
      have hcross : (∑ i : Fin n, ∑ j : Fin n, A i j * (B i : ℂ) * (x j : ℂ)) =
          ∑ i : Fin n, ∑ j : Fin n, A i j * (x i : ℂ) * (B j : ℂ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hAsymm.apply j i]; ring
      have hexp : (∑ i : Fin n, ∑ j : Fin n, A i j * ((x i : ℂ) + (B i : ℂ)) * ((x j : ℂ) + (B j : ℂ))) =
          (∑ i : Fin n, ∑ j : Fin n, A i j * (x i : ℂ) * (x j : ℂ)) +
          (∑ i : Fin n, ∑ j : Fin n, A i j * (x i : ℂ) * (B j : ℂ)) +
          (∑ i : Fin n, ∑ j : Fin n, A i j * (B i : ℂ) * (x j : ℂ)) +
          (∑ i : Fin n, ∑ j : Fin n, A i j * (B i : ℂ) * (B j : ℂ)) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : (∑ i : Fin n, (∑ j : Fin n, A i j * (B j : ℂ)) * (x i : ℂ)) =
          ∑ i : Fin n, ∑ j : Fin n, A i j * (x i : ℂ) * (B j : ℂ) :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, hcross, h2]; ring
    have hE_lin : (((E ⬝ᵥ (latticeReal Q *ᵥ (fun i => x i + B i))) : ℝ) : ℂ) =
        (((E ⬝ᵥ (latticeReal Q *ᵥ B)) : ℝ) : ℂ) +
          ∑ i : Fin n, ((latticeReal Q *ᵥ E) i : ℂ) * (x i : ℂ) := by
      have hr : E ⬝ᵥ (latticeReal Q *ᵥ (x + B)) =
          E ⬝ᵥ (latticeReal Q *ᵥ B) + (latticeReal Q *ᵥ E) ⬝ᵥ x := by
        rw [Matrix.mulVec_add, dotProduct_add, add_comm]
        congr 1; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQT]
      change (((E ⬝ᵥ (latticeReal Q *ᵥ (x + B))) : ℝ) : ℂ) = _
      rw [hr]; simp [dotProduct]
    have hlin_b : linC b_BE x =
        -(∑ i : Fin n, (∑ j : Fin n, A i j * (B j : ℂ)) * (x i : ℂ)) +
          I * ∑ i : Fin n, ((latticeReal Q *ᵥ E) i : ℂ) * (x i : ℂ) := by
      simp only [linC, b_BE, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hq, hE_lin, hlin_b]; ring
  have hpoiss : maxwellZTwisted Q G τ B E =
      ∑' m : Fin n → ℤ, ∫ x : Fin n → ℝ,
        Complex.exp (-2 * π * I * ∑ i : Fin n, (m i : ℂ) * (x i : ℂ)) *
          Complex.exp (-π * quadC A (fun i => x i + B i) +
            2 * π * I * (((E ⬝ᵥ (latticeReal Q *ᵥ (fun i => x i + B i))) : ℝ) : ℂ)) := by
    change (∑' k : Fin n → ℤ, Complex.exp (-π * quadC A (fun i => (k i : ℝ) + B i) +
        2 * π * I * (((E ⬝ᵥ (latticeReal Q *ᵥ (fun i => (k i : ℝ) + B i))) : ℝ) : ℂ))) = _
    simp_rw [hshift_fn, tsum_mul_left]
    rw [gaussian_poisson_summation A hAsymm hApos b_BE, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [← MeasureTheory.integral_const_mul]; congr 1 with x; ring
  let eQ : (Fin n → ℤ) ≃ (Fin n → ℤ) :=
    { toFun := fun k => Q *ᵥ k
      invFun := fun m => Q.det • (Q.adjugate *ᵥ m)
      left_inv := fun k => by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
          smul_smul, det_sq_eq_one_of_isUnit hUnim, one_smul]
      right_inv := fun m => by
        dsimp only
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
          Matrix.one_mulVec, smul_smul, det_sq_eq_one_of_isUnit hUnim, one_smul] }
  have hpoiss_Q : maxwellZTwisted Q G τ B E =
      (-I * τ.1) ^ (-((posCount Q : ℂ) / 2)) *
        (I * starRingEnd ℂ τ.1) ^ (-((negCount Q : ℂ) / 2)) *
        Complex.exp (2 * π * I * (((B ⬝ᵥ (latticeReal Q *ᵥ E)) : ℝ) : ℂ)) *
        maxwellZTwisted Q G (sl2Act sl2S τ) (-E) B := by
    rw [hpoiss, ← eQ.tsum_eq]
    have hterm : ∀ k : Fin n → ℤ,
        (∫ x : Fin n → ℝ,
            Complex.exp (-2 * π * I * ∑ i : Fin n, ((eQ k i : ℤ) : ℂ) * (x i : ℂ)) *
              Complex.exp (-π * quadC A (fun i => x i + B i) +
                2 * π * I * (((E ⬝ᵥ (latticeReal Q *ᵥ (fun i => x i + B i))) : ℝ) : ℂ))) =
          (-I * τ.1) ^ (-((posCount Q : ℂ) / 2)) *
            (I * starRingEnd ℂ τ.1) ^ (-((negCount Q : ℂ) / 2)) *
            Complex.exp (2 * π * I * (((B ⬝ᵥ (latticeReal Q *ᵥ E)) : ℝ) : ℂ)) *
            Complex.exp (-π * quadC (maxwellMat Q G (sl2Act sl2S τ)) (fun i => (k i : ℝ) + (-E) i) +
              2 * π * I * (((B ⬝ᵥ (latticeReal Q *ᵥ (fun i => (k i : ℝ) + (-E) i))) : ℝ) : ℂ)) := by
      intro k
      let v : Fin n → ℝ := fun i => (k i : ℝ) + (-E) i
      have hshift_int := (MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun y : Fin n → ℝ =>
          Complex.exp (-2 * π * I * ∑ i : Fin n, ((eQ k i : ℤ) : ℂ) * ((y i - B i : ℝ) : ℂ)) *
            Complex.exp (-π * quadC A y +
              2 * π * I * (((E ⬝ᵥ (latticeReal Q *ᵥ y)) : ℝ) : ℂ))) B).symm
      have hEq_k : (fun i => ((eQ k i : ℤ) : ℝ)) = latticeReal Q *ᵥ (fun i => (k i : ℝ)) := by
        ext i; simp [eQ, latticeReal, Matrix.mulVec, dotProduct]
      have hsub_v : latticeReal Q *ᵥ v = (fun i => ((eQ k i : ℤ) : ℝ)) - latticeReal Q *ᵥ E := by
        rw [show v = (fun i => (k i : ℝ)) - E by ext i; simp [v, sub_eq_add_neg],
          Matrix.mulVec_sub, hEq_k]
      have hrew : (∫ x : Fin n → ℝ,
            Complex.exp (-2 * π * I * ∑ i : Fin n, ((eQ k i : ℤ) : ℂ) * (x i : ℂ)) *
              Complex.exp (-π * quadC A (fun i => x i + B i) +
                2 * π * I * (((E ⬝ᵥ (latticeReal Q *ᵥ (fun i => x i + B i))) : ℝ) : ℂ))) =
          Complex.exp (2 * π * I * (((B ⬝ᵥ (latticeReal Q *ᵥ (fun i => (k i : ℝ)))) : ℝ) : ℂ)) *
            ∫ y : Fin n → ℝ,
              Complex.exp (-2 * π * I * ∑ i : Fin n, ((latticeReal Q *ᵥ v) i : ℂ) * (y i : ℂ)) *
                Complex.exp (-π * quadC A y) := by
        calc (∫ x : Fin n → ℝ, _)
            = ∫ y : Fin n → ℝ,
                Complex.exp (-2 * π * I * ∑ i : Fin n, ((eQ k i : ℤ) : ℂ) * ((y i - B i : ℝ) : ℂ)) *
                  Complex.exp (-π * quadC A y +
                    2 * π * I * (((E ⬝ᵥ (latticeReal Q *ᵥ y)) : ℝ) : ℂ)) := by
              rw [hshift_int]; congr 1 with x
              simp_rw [show ∀ i, (x + B) i - B i = x i from fun i => by simp]; rfl
          _ = _ := by
              rw [← MeasureTheory.integral_const_mul]; congr 1 with y
              rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
              have hdot1 : (∑ i : Fin n, ((eQ k i : ℤ) : ℂ) * (B i : ℂ)) =
                  (((B ⬝ᵥ (latticeReal Q *ᵥ (fun i => (k i : ℝ)))) : ℝ) : ℂ) := by
                rw [show B ⬝ᵥ (latticeReal Q *ᵥ (fun i => (k i : ℝ))) =
                  ∑ i : Fin n, ((eQ k i : ℤ) : ℝ) * B i by rw [← hEq_k]; simp [dotProduct, mul_comm]]
                simp
              have hdot2 : (∑ i : Fin n, ((latticeReal Q *ᵥ v) i : ℂ) * (y i : ℂ)) =
                  (∑ i : Fin n, ((eQ k i : ℤ) : ℂ) * (y i : ℂ)) -
                    (((E ⬝ᵥ (latticeReal Q *ᵥ y)) : ℝ) : ℂ) := by
                have hr : (latticeReal Q *ᵥ v) ⬝ᵥ y =
                    (fun i => ((eQ k i : ℤ) : ℝ)) ⬝ᵥ y - E ⬝ᵥ (latticeReal Q *ᵥ y) := by
                  rw [hsub_v, sub_dotProduct]
                  congr 1; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQT]
                rw [show (∑ i : Fin n, ((latticeReal Q *ᵥ v) i : ℂ) * (y i : ℂ)) =
                  (((latticeReal Q *ᵥ v) ⬝ᵥ y : ℝ) : ℂ) by simp [dotProduct], hr]
                simp [dotProduct]
              have hsplit_yB : (∑ i : Fin n, ((eQ k i : ℤ) : ℂ) * ((y i - B i : ℝ) : ℂ)) =
                  (∑ i : Fin n, ((eQ k i : ℤ) : ℂ) * (y i : ℂ)) -
                    (∑ i : Fin n, ((eQ k i : ℤ) : ℂ) * (B i : ℂ)) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ => by push_cast; ring
              rw [hsplit_yB, hdot1, hdot2]; ring
      rw [hrew, fourier_maxwell_gaussian hSymm hUnim hG τ v]
      have hphase : B ⬝ᵥ (latticeReal Q *ᵥ (fun i => (k i : ℝ))) =
          B ⬝ᵥ (latticeReal Q *ᵥ E) + B ⬝ᵥ (latticeReal Q *ᵥ v) := by
        conv_lhs => rw [show (fun i => (k i : ℝ)) = E + v by ext i; simp [v],
          Matrix.mulVec_add, dotProduct_add]
      rw [hphase]
      have hexp_split :
          Complex.exp (2 * π * I * (((B ⬝ᵥ (latticeReal Q *ᵥ E) + B ⬝ᵥ (latticeReal Q *ᵥ v)) : ℝ) : ℂ)) *
            Complex.exp (-π * quadC (maxwellMat Q G (sl2Act sl2S τ)) v) =
          Complex.exp (2 * π * I * (((B ⬝ᵥ (latticeReal Q *ᵥ E)) : ℝ) : ℂ)) *
            Complex.exp (-π * quadC (maxwellMat Q G (sl2Act sl2S τ)) v +
              2 * π * I * (((B ⬝ᵥ (latticeReal Q *ᵥ v)) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [mul_left_comm (Complex.exp _), hexp_split]; ring
    simp_rw [hterm, tsum_mul_left]; rfl
  have hap_ne : -I * τ.1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [τ.2]
  have ham_ne : I * starRingEnd ℂ τ.1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith [τ.2]
  have hp_inv : (-I * τ.1) ^ ((posCount Q : ℂ) / 2) * (-I * τ.1) ^ (-((posCount Q : ℂ) / 2)) = 1 := by
    rw [← Complex.cpow_add _ _ hap_ne, add_neg_cancel, Complex.cpow_zero]
  have hm_inv : (I * starRingEnd ℂ τ.1) ^ ((negCount Q : ℂ) / 2) *
      (I * starRingEnd ℂ τ.1) ^ (-((negCount Q : ℂ) / 2)) = 1 := by
    rw [← Complex.cpow_add _ _ ham_ne, add_neg_cancel, Complex.cpow_zero]
  have hexp_inv : Complex.exp (-2 * π * I * (((B ⬝ᵥ (latticeReal Q *ᵥ E)) : ℝ) : ℂ)) *
      Complex.exp (2 * π * I * (((B ⬝ᵥ (latticeReal Q *ᵥ E)) : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero; ring
  rw [hpoiss_Q]
  calc maxwellZTwisted Q G (sl2Act sl2S τ) (-E) B
      = ((-I * τ.1) ^ ((posCount Q : ℂ) / 2) * (-I * τ.1) ^ (-((posCount Q : ℂ) / 2))) *
          ((I * starRingEnd ℂ τ.1) ^ ((negCount Q : ℂ) / 2) *
            (I * starRingEnd ℂ τ.1) ^ (-((negCount Q : ℂ) / 2))) *
          (Complex.exp (-2 * π * I * (((B ⬝ᵥ (latticeReal Q *ᵥ E)) : ℝ) : ℂ)) *
            Complex.exp (2 * π * I * (((B ⬝ᵥ (latticeReal Q *ᵥ E)) : ℝ) : ℂ))) *
          maxwellZTwisted Q G (sl2Act sl2S τ) (-E) B := by rw [hp_inv, hm_inv, hexp_inv]; ring
    _ = _ := by ring

/-- **Witten (1995) Exact Untwisted S-Duality on Any Unimodular 4-Manifold:**
`Z_Q(G, −1/τ) = (−i τ)^(b₊/2) (i conj τ)^(b₋/2) Z_Q(G, τ)`. -/
theorem maxwellZ_S_duality {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det)
    (hG : IsHodgeMetric Q G) (τ : UHP) :
    maxwellZ Q G (sl2Act sl2S τ) =
      (-I * τ.1) ^ ((posCount Q : ℂ) / 2) *
        (I * starRingEnd ℂ τ.1) ^ ((negCount Q : ℂ) / 2) *
        maxwellZ Q G τ := by
  simpa [maxwellZ] using maxwellZTwisted_S_duality hSymm hUnim hG τ 0 0

/-- Pure magnetic background flux S-duality (e.g. `B ∈ (1/N) ℤⁿ` for `ℤ_N` 1-form symmetry gauging):
S-duality exchanges a magnetic background flux `B` with an electric background phase `B`. -/
theorem maxwellZTwisted_S_duality_magnetic {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det)
    (hG : IsHodgeMetric Q G) (τ : UHP) (B : Fin n → ℝ) :
    maxwellZTwisted Q G (sl2Act sl2S τ) 0 B =
      (-I * τ.1) ^ ((posCount Q : ℂ) / 2) *
        (I * starRingEnd ℂ τ.1) ^ ((negCount Q : ℂ) / 2) *
        maxwellZTwisted Q G τ B 0 := by
  simpa using maxwellZTwisted_S_duality hSymm hUnim hG τ B 0

private lemma quadC_maxwellMat_T {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (G : Matrix (Fin n) (Fin n) ℝ) (τ : UHP) (x : Fin n → ℝ) :
    -π * quadC (maxwellMat Q G (sl2Act sl2T τ)) x =
      -π * quadC (maxwellMat Q G τ) x +
        π * I * (((x ⬝ᵥ (latticeReal Q *ᵥ x)) : ℝ) : ℂ) := by
  have hre : (sl2Act sl2T τ).1.re = τ.1.re + 1 := by rw [sl2Act_T]; simp
  have him : (sl2Act sl2T τ).1.im = τ.1.im := by rw [sl2Act_T]; simp
  rw [quadC_maxwellMat_eq, quadC_maxwellMat_eq, hre, him]; push_cast; ring

/-- **Spin 4-Manifold `2π`-Periodicity:** For every even symmetric intersection form `Q`,
`Z_Q(G, τ + 1) = Z_Q(G, τ)`. -/
theorem maxwellZ_T_even {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hEven : ∀ x : Fin n → ℤ, (2 : ℤ) ∣ x ⬝ᵥ (Q *ᵥ x))
    (G : Matrix (Fin n) (Fin n) ℝ) (τ : UHP) :
    maxwellZ Q G (sl2Act sl2T τ) = maxwellZ Q G τ := by
  rw [maxwellZ_eq_tsum, maxwellZ_eq_tsum]; refine tsum_congr fun k => ?_
  rw [quadC_maxwellMat_T, Complex.exp_add, latticeReal_dot_int]
  obtain ⟨m, hm⟩ := hEven k
  have h1 : Complex.exp (π * I * (((k ⬝ᵥ (Q *ᵥ k) : ℤ) : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_intCast, hm, Complex.exp_eq_one_iff]; exact ⟨m, by push_cast; ring⟩
  rw [h1, mul_one]

/-- **Universal `4π`-Periodicity:** For every symmetric integer intersection form `Q` (Spin or
non-Spin), `Z_Q(G, τ + 2) = Z_Q(G, τ)`. -/
theorem maxwellZ_T_sq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (G : Matrix (Fin n) (Fin n) ℝ) (τ : UHP) :
    maxwellZ Q G (sl2Act (sl2T ^ 2) τ) = maxwellZ Q G τ := by
  rw [sq, sl2Act_mul, maxwellZ_eq_tsum, maxwellZ_eq_tsum]; refine tsum_congr fun k => ?_
  rw [quadC_maxwellMat_T, quadC_maxwellMat_T, add_assoc, Complex.exp_add, latticeReal_dot_int]
  have h1 : Complex.exp (π * I * (((k ⬝ᵥ (Q *ᵥ k) : ℤ) : ℝ) : ℂ) +
      π * I * (((k ⬝ᵥ (Q *ᵥ k) : ℤ) : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_intCast, Complex.exp_eq_one_iff]; exact ⟨k ⬝ᵥ (Q *ᵥ k), by ring⟩
  rw [h1, mul_one]

/-- On any closed 4-manifold with characteristic (Wu) vector `w`, shifting `θ ↦ θ + 2π` turns on
the electric background flux `E = w / 2`: `Z_Q(G, τ + 1) = Z_Q^{tw}(G, τ; 0, w / 2)`. -/
theorem maxwellZ_T_char_shift {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} {w : Fin n → ℤ}
    (hSymm : Q.IsSymm) (hChar : IsCharacteristic Q w) (G : Matrix (Fin n) (Fin n) ℝ) (τ : UHP) :
    maxwellZ Q G (sl2Act sl2T τ) = maxwellZTwisted Q G τ 0 (fun i => (w i : ℝ) / 2) := by
  rw [maxwellZ_eq_tsum, maxwellZTwisted]; refine tsum_congr fun k => ?_
  simp only [Pi.zero_apply, add_zero]
  rw [quadC_maxwellMat_T, Complex.exp_add, Complex.exp_add, latticeReal_dot_int]
  congr 1
  have hlin : (fun i => (w i : ℝ) / 2) ⬝ᵥ (latticeReal Q *ᵥ (fun i => (k i : ℝ))) =
      ((k ⬝ᵥ (Q *ᵥ w) : ℤ) : ℝ) / 2 := by
    have hwk : w ⬝ᵥ (Q *ᵥ k) = k ⬝ᵥ (Q *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hSymm.eq]
    rw [show (fun i => (w i : ℝ) / 2) = (1 / 2 : ℝ) • (fun i => (w i : ℝ)) by
      ext i; simp [div_eq_inv_mul], smul_dotProduct, smul_eq_mul, latticeReal_dot_int, hwk]; ring
  rw [hlin, Complex.ofReal_intCast, Complex.ofReal_div, Complex.ofReal_intCast,
    Complex.ofReal_ofNat, Complex.exp_eq_exp_iff_exists_int]
  rcases (show (2 : ℤ) ∣ (k ⬝ᵥ (Q *ᵥ k) - k ⬝ᵥ (Q *ᵥ w)) by have := hChar k; omega) with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hmc : ((k ⬝ᵥ (Q *ᵥ k) : ℤ) : ℂ) - ((k ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hm
  calc π * I * ((k ⬝ᵥ (Q *ᵥ k) : ℤ) : ℂ)
      = π * I * (((k ⬝ᵥ (Q *ᵥ k) : ℤ) : ℂ) - ((k ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ)) +
          π * I * ((k ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ) := by ring
    _ = 2 * π * I * (((k ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ) / 2) + (m : ℂ) * (2 * π * I) := by rw [hmc]; ring

/-- **`Spinᶜ` Gravitational `T`-Phase via Van der Blij's Theorem:** With magnetic `w₂`-flux
`B = w / 2` for any characteristic vector `w`, shifting `τ ↦ τ + 1` multiplies the partition
function by the universal signature phase `exp(πi σ(Q) / 4)`. -/
theorem maxwellZTwisted_T_spinc_phase {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} {w : Fin n → ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) (hChar : IsCharacteristic Q w)
    (G : Matrix (Fin n) (Fin n) ℝ) (τ : UHP) :
    maxwellZTwisted Q G (sl2Act sl2T τ) (fun i => (w i : ℝ) / 2) 0 =
      Complex.exp (π * I * (latticeSignature Q : ℂ) / 4) *
        maxwellZTwisted Q G τ (fun i => (w i : ℝ) / 2) 0 := by
  unfold maxwellZTwisted; rw [← tsum_mul_left]; refine tsum_congr fun k => ?_
  simp only [zero_dotProduct, Complex.ofReal_zero, mul_zero, add_zero]
  rw [quadC_maxwellMat_T, Complex.exp_add, mul_comm (Complex.exp (-π * quadC (maxwellMat Q G τ) _))]
  congr 1
  have hexp_q : (fun i => (k i : ℝ) + (w i : ℝ) / 2) ⬝ᵥ
      (latticeReal Q *ᵥ (fun i => (k i : ℝ) + (w i : ℝ) / 2)) =
      ((k ⬝ᵥ (Q *ᵥ k) + k ⬝ᵥ (Q *ᵥ w) : ℤ) : ℝ) + ((w ⬝ᵥ (Q *ᵥ w) : ℤ) : ℝ) / 4 := by
    have hsplit : (fun i => (k i : ℝ) + (w i : ℝ) / 2) =
        (fun i => (k i : ℝ)) + (1 / 2 : ℝ) • (fun i => (w i : ℝ)) := by ext i; simp [div_eq_inv_mul]
    have hwk : w ⬝ᵥ (Q *ᵥ k) = k ⬝ᵥ (Q *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hSymm.eq]
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      add_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      latticeReal_dot_int Q k k, latticeReal_dot_int Q w k, latticeReal_dot_int Q k w,
      latticeReal_dot_int Q w w, hwk]
    push_cast; ring
  rw [hexp_q, Complex.exp_eq_exp_iff_exists_int]
  rcases (show (2 : ℤ) ∣ (k ⬝ᵥ (Q *ᵥ k) + k ⬝ᵥ (Q *ᵥ w)) by have := hChar k; omega) with ⟨m₁, hm₁⟩
  rcases van_der_blij hSymm hUnim hChar with ⟨m₂, hm₂⟩
  refine ⟨m₁ + m₂, ?_⟩
  have h1c : ((k ⬝ᵥ (Q *ᵥ k) : ℤ) : ℂ) + ((k ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ) = 2 * (m₁ : ℂ) := by
    exact_mod_cast hm₁
  have h2c : ((w ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ) = (latticeSignature Q : ℂ) + 8 * (m₂ : ℂ) := by
    have : w ⬝ᵥ (Q *ᵥ w) = latticeSignature Q + 8 * m₂ := by linarith
    exact_mod_cast this
  push_cast; rw [h1c, h2c]; ring

/-! ### Concrete 4-Manifold Benchmarks (`ℂℙ²`, `S² × S²`, `E₈`, `K3`) -/

theorem cp2Form_counts : posCount cp2Form = 1 ∧ negCount cp2Form = 0 := by
  have h1 := posCount_add_negCount cp2Form_isSymm cp2Form_isUnit_det
  have h2 := posCount_sub_negCount cp2Form_isSymm; rw [cp2Form_signature] at h2; omega

theorem s2xs2Form_counts : posCount s2xs2Form = 1 ∧ negCount s2xs2Form = 1 := by
  have h1 := posCount_add_negCount s2xs2Form_isSymm s2xs2Form_isUnit_det
  have h2 := posCount_sub_negCount s2xs2Form_isSymm; rw [s2xs2Form_signature] at h2; omega

theorem e8Form_counts : posCount e8Form = 8 ∧ negCount e8Form = 0 := by
  have h1 := posCount_add_negCount e8Form_isSymm e8Form_isUnit_det
  have h2 := posCount_sub_negCount e8Form_isSymm; rw [e8Form_signature] at h2; omega

theorem k3Form_counts : posCount k3Form = 3 ∧ negCount k3Form = 19 := by
  have h1 := posCount_add_negCount k3Form_isSymm k3Form_isUnit_det
  have h2 := posCount_sub_negCount k3Form_isSymm; rw [k3Form_signature] at h2; omega

/-- On `S² × S²` (`b₊ = 1, b₋ = 1`, even), Maxwell theory obeys `Z(−1/τ) = ‖τ‖ Z(τ)` and
`Z(τ + 1) = Z(τ)` for every compatible Hodge metric `G`. -/
theorem maxwellZ_s2xs2 {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : IsHodgeMetric s2xs2Form G) (τ : UHP) :
    maxwellZ s2xs2Form G (sl2Act sl2S τ) = (‖τ.1‖ : ℂ) * maxwellZ s2xs2Form G τ ∧
      maxwellZ s2xs2Form G (sl2Act sl2T τ) = maxwellZ s2xs2Form G τ := by
  refine ⟨?_, maxwellZ_T_even s2xs2Form_even G τ⟩
  have hS := maxwellZ_S_duality s2xs2Form_isSymm s2xs2Form_isUnit_det hG τ
  rw [s2xs2Form_counts.1, s2xs2Form_counts.2, Nat.cast_one] at hS
  have hfac : (-I * τ.1) ^ ((1 : ℂ) / 2) * (I * starRingEnd ℂ τ.1) ^ ((1 : ℂ) / 2) = (‖τ.1‖ : ℂ) := by
    have hz_ne : -I * τ.1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [τ.2]
    have harg : (I * starRingEnd ℂ τ.1).arg ≠ π := fun h => by
      have := (Complex.arg_eq_pi_iff.mp h).1; simp at this; linarith [τ.2]
    have hcp : (I * starRingEnd ℂ τ.1) ^ ((1 : ℂ) / 2) =
        starRingEnd ℂ ((-I * τ.1) ^ ((1 : ℂ) / 2)) := by
      have h1 := Complex.cpow_conj (I * starRingEnd ℂ τ.1) ((1 : ℂ) / 2) harg
      rw [show starRingEnd ℂ ((1 : ℂ) / 2) = (1 : ℂ) / 2 by rw [map_div₀, map_one, map_ofNat],
        show starRingEnd ℂ (I * starRingEnd ℂ τ.1) = -I * τ.1 by simp] at h1
      exact h1
    rw [hcp, Complex.mul_conj', Complex.norm_cpow_of_ne_zero hz_ne,
      show ((1 : ℂ) / 2).re = 1 / 2 by norm_num, show ((1 : ℂ) / 2).im = 0 by norm_num,
      mul_zero, Real.exp_zero, div_one, norm_mul, norm_neg, Complex.norm_I, one_mul,
      ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hfac] at hS; exact hS

/-- On `E₈` (`b₊ = 8, b₋ = 0`, even), the Maxwell partition function is a holomorphic weight-4
modular form: `Z(−1/τ) = τ⁴ Z(τ)` and `Z(τ + 1) = Z(τ)`. -/
theorem maxwellZ_e8 {G : Matrix (Fin 8) (Fin 8) ℝ} (hG : IsHodgeMetric e8Form G) (τ : UHP) :
    maxwellZ e8Form G (sl2Act sl2S τ) = τ.1 ^ 4 * maxwellZ e8Form G τ ∧
      maxwellZ e8Form G (sl2Act sl2T τ) = maxwellZ e8Form G τ := by
  refine ⟨?_, maxwellZ_T_even e8Form_even G τ⟩
  have hS := maxwellZ_S_duality e8Form_isSymm e8Form_isUnit_det hG τ
  rw [e8Form_counts.1, e8Form_counts.2] at hS
  rw [show ((8 : ℕ) : ℂ) / 2 = ((4 : ℕ) : ℂ) by norm_num, show ((0 : ℕ) : ℂ) / 2 = 0 by norm_num,
    Complex.cpow_natCast, Complex.cpow_zero, mul_one] at hS
  have hpow : (-I * τ.1) ^ 4 = τ.1 ^ 4 := by
    ring_nf; rw [show I ^ 4 = (I ^ 2) ^ 2 by ring, Complex.I_sq]; ring
  rw [hpow] at hS; exact hS

/-- On `K3` (`b₊ = 3, b₋ = 19`, even), Maxwell theory obeys
`Z(−1/τ) = (−i τ)^(3/2) (i conj τ)^(19/2) Z(τ)` and `Z(τ + 1) = Z(τ)`. -/
theorem maxwellZ_k3 {G : Matrix (Fin 22) (Fin 22) ℝ} (hG : IsHodgeMetric k3Form G) (τ : UHP) :
    maxwellZ k3Form G (sl2Act sl2S τ) =
      (-I * τ.1) ^ ((3 : ℂ) / 2) * (I * starRingEnd ℂ τ.1) ^ ((19 : ℂ) / 2) *
        maxwellZ k3Form G τ ∧
      maxwellZ k3Form G (sl2Act sl2T τ) = maxwellZ k3Form G τ := by
  refine ⟨?_, maxwellZ_T_even k3Form_even G τ⟩
  have hS := maxwellZ_S_duality k3Form_isSymm k3Form_isUnit_det hG τ
  rw [k3Form_counts.1, k3Form_counts.2] at hS; simpa using hS

/-- On non-Spin `ℂℙ²` (`b₊ = 1, b₋ = 0`, odd), Maxwell theory obeys `Z(−1/τ) = (−i τ)^(1/2) Z(τ)`
and `4π`-periodicity `Z(τ + 2) = Z(τ)`, while `2π`-periodicity strictly fails (`Z(i + 1) ≠ Z(i)`)
for every compatible Hodge metric `G`. -/
theorem maxwellZ_cp2 {G : Matrix (Fin 1) (Fin 1) ℝ} (hG : IsHodgeMetric cp2Form G) (τ : UHP) :
    maxwellZ cp2Form G (sl2Act sl2S τ) = (-I * τ.1) ^ ((1 : ℂ) / 2) * maxwellZ cp2Form G τ ∧
      maxwellZ cp2Form G (sl2Act (sl2T ^ 2) τ) = maxwellZ cp2Form G τ ∧
      maxwellZ cp2Form G (sl2Act sl2T uhpI) ≠ maxwellZ cp2Form G uhpI := by
  refine ⟨?_, maxwellZ_T_sq cp2Form G τ, ?_⟩
  · have hS := maxwellZ_S_duality cp2Form_isSymm cp2Form_isUnit_det hG τ
    rw [cp2Form_counts.1, cp2Form_counts.2] at hS; simpa using hS
  · have hcp00 : latticeReal cp2Form 0 0 = 1 := by
      show ((cp2Form 0 0 : ℤ) : ℝ) = 1; norm_num [cp2Form]
    have hG00 : G 0 0 = 1 := by
      have hpos : 0 < G 0 0 := by
        simpa [dotProduct, Matrix.mulVec] using (Matrix.posDef_iff_dotProduct_mulVec.mp hG.1).2
          (x := ![1]) (fun h => by have := congrFun h 0; norm_num at this)
      have hsq := congrFun (congrFun hG.2 0) 0
      have hinv00 : G⁻¹ 0 0 = (G 0 0)⁻¹ := by
        have hm := congrFun (congrFun (Matrix.mul_nonsing_inv G
          (isUnit_iff_ne_zero.mpr hG.1.det_pos.ne')) 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hm
        exact eq_inv_of_mul_eq_one_right hm
      simp only [Matrix.mul_apply, Fin.sum_univ_one, hcp00, hinv00, one_mul, mul_one] at hsq
      have hsq1 : (G 0 0) ^ 2 = 1 := by
        calc (G 0 0) ^ 2 = G 0 0 * G 0 0 := sq _
          _ = G 0 0 * (G 0 0)⁻¹ := by nth_rw 2 [← hsq]
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      exact (sq_eq_one_iff.mp hsq1).resolve_right (by linarith)
    intro heq
    let e1 : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
    have hZ_I : maxwellZ cp2Form G uhpI = ∑' k : ℤ, (Real.exp (-π * (k : ℝ) ^ 2) : ℂ) := by
      rw [maxwellZ_eq_tsum, ← e1.symm.tsum_eq]; refine tsum_congr fun k => ?_
      rw [Complex.ofReal_exp]; congr 1; simp [e1, quadC, maxwellMat, uhpI, hG00, sq]
    have hZ_TI : maxwellZ cp2Form G (sl2Act sl2T uhpI) =
        ∑' k : ℤ, (((-1 : ℝ) ^ k.natAbs * Real.exp (-π * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [maxwellZ_eq_tsum, ← e1.symm.tsum_eq]; refine tsum_congr fun k => ?_
      have hquad : -π * quadC (maxwellMat cp2Form G (sl2Act sl2T uhpI)) (fun i => ((e1.symm k i : ℤ) : ℝ)) =
          ((-π * (k : ℝ) ^ 2 : ℝ) : ℂ) + π * I * ((k ^ 2 : ℤ) : ℂ) := by
        have hre : (sl2Act sl2T uhpI).1.re = 1 := by rw [sl2Act_T]; simp [uhpI]
        have him : (sl2Act sl2T uhpI).1.im = 1 := by rw [sl2Act_T]; simp [uhpI]
        rw [quadC_maxwellMat_eq, hre, him]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hG00, hcp00,
          show e1.symm k 0 = k from rfl]
        push_cast; ring
      rw [hquad, Complex.exp_add, Complex.ofReal_mul, mul_comm]
      have hdiv2 : (2 : ℤ) ∣ (k ^ 2 - (k.natAbs : ℤ)) := by
        have hsq : k ^ 2 = (k.natAbs : ℤ) * (k.natAbs : ℤ) := by
          rw [sq, ← Int.natAbs_mul_self]; simp
        rw [hsq, show (k.natAbs : ℤ) * (k.natAbs : ℤ) - (k.natAbs : ℤ) =
          (k.natAbs : ℤ) * ((k.natAbs : ℤ) - 1) by ring]
        rcases Int.even_or_odd (k.natAbs : ℤ) with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * ((k.natAbs : ℤ) - 1), by rw [hr]; ring⟩
        · exact ⟨(k.natAbs : ℤ) * r, by rw [hr]; ring⟩
      rcases hdiv2 with ⟨q, hq⟩
      have hsign : Complex.exp (π * I * ((k ^ 2 : ℤ) : ℂ)) =
          Complex.exp (π * I * ((k.natAbs : ℤ) : ℂ)) := by
        rw [Complex.exp_eq_exp_iff_exists_int]; refine ⟨q, ?_⟩
        have hqc : ((k ^ 2 : ℤ) : ℂ) - ((k.natAbs : ℤ) : ℂ) = 2 * (q : ℂ) := by exact_mod_cast hq
        calc π * I * ((k ^ 2 : ℤ) : ℂ)
            = π * I * (((k ^ 2 : ℤ) : ℂ) - ((k.natAbs : ℤ) : ℂ)) + π * I * ((k.natAbs : ℤ) : ℂ) := by ring
          _ = π * I * ((k.natAbs : ℤ) : ℂ) + (q : ℂ) * (2 * π * I) := by rw [hqc]; ring
      rw [hsign, Int.cast_natCast, mul_comm (π * I), Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      push_cast; rfl
    rw [hZ_TI, hZ_I] at heq
    have hs1 : Summable (fun k : ℤ => Real.exp (-π * (k : ℝ) ^ 2)) :=
      summable_exp_neg_mul_int_sq pi_pos
    have hs2 : Summable (fun k : ℤ => (-1 : ℝ) ^ k.natAbs * Real.exp (-π * (k : ℝ) ^ 2)) :=
      Summable.of_norm_bounded hs1 fun k => by
        rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow, one_mul,
          Real.norm_of_nonneg (Real.exp_pos _).le]
    have hre_eq : (∑' k : ℤ, (-1 : ℝ) ^ k.natAbs * Real.exp (-π * (k : ℝ) ^ 2)) =
        ∑' k : ℤ, Real.exp (-π * (k : ℝ) ^ 2) := by
      apply Complex.ofReal_injective; rw [Complex.ofReal_tsum, Complex.ofReal_tsum]; exact heq
    have hdiff_zero : (∑' k : ℤ, (1 - (-1 : ℝ) ^ k.natAbs) * Real.exp (-π * (k : ℝ) ^ 2)) = 0 := by
      rw [show (fun k : ℤ => (1 - (-1 : ℝ) ^ k.natAbs) * Real.exp (-π * (k : ℝ) ^ 2)) =
        fun k : ℤ => Real.exp (-π * (k : ℝ) ^ 2) - (-1 : ℝ) ^ k.natAbs * Real.exp (-π * (k : ℝ) ^ 2)
        by ext k; ring, hs1.tsum_sub hs2, hre_eq, sub_self]
    have hs_diff : Summable (fun k : ℤ => (1 - (-1 : ℝ) ^ k.natAbs) * Real.exp (-π * (k : ℝ) ^ 2)) :=
      (hs1.sub hs2).congr fun k => by ring
    have hnn : ∀ k : ℤ, 0 ≤ (1 - (-1 : ℝ) ^ k.natAbs) * Real.exp (-π * (k : ℝ) ^ 2) := fun k => by
      have hle : (-1 : ℝ) ^ k.natAbs ≤ 1 := by
        rcases Nat.even_or_odd k.natAbs with h | h
        · rw [h.neg_one_pow]
        · rw [h.neg_one_pow]; norm_num
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have h1_le := hs_diff.le_tsum (1 : ℤ) (fun k _ => hnn k)
    rw [hdiff_zero] at h1_le
    have hpos1 : (0 : ℝ) < (1 - (-1 : ℝ) ^ (1 : ℤ).natAbs) * Real.exp (-π * ((1 : ℤ) : ℝ) ^ 2) := by
      norm_num; exact Real.exp_pos _
    linarith

/-- **Master Summary Theorem for 4D Abelian Maxwell `SL(2, ℤ)` S-Duality on Closed 4-Manifolds.** -/
theorem maxwell_s_duality_4manifold_master :
    (∀ {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}, Q.IsSymm → IsUnit Q.det →
      IsHodgeMetric Q (canonicalHodgeMetric Q)) ∧
    (∀ {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} {G : Matrix (Fin n) (Fin n) ℝ},
      Q.IsSymm → IsUnit Q.det → IsHodgeMetric Q G → ∀ τ : UHP,
      maxwellZ Q G (sl2Act sl2S τ) =
        (-I * τ.1) ^ ((posCount Q : ℂ) / 2) * (I * starRingEnd ℂ τ.1) ^ ((negCount Q : ℂ) / 2) *
          maxwellZ Q G τ) ∧
    (∀ {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} {G : Matrix (Fin n) (Fin n) ℝ},
      Q.IsSymm → IsUnit Q.det → IsHodgeMetric Q G → ∀ (τ : UHP) (B E : Fin n → ℝ),
      maxwellZTwisted Q G (sl2Act sl2S τ) (-E) B =
        (-I * τ.1) ^ ((posCount Q : ℂ) / 2) * (I * starRingEnd ℂ τ.1) ^ ((negCount Q : ℂ) / 2) *
          Complex.exp (-2 * π * I * (((B ⬝ᵥ (latticeReal Q *ᵥ E)) : ℝ) : ℂ)) *
          maxwellZTwisted Q G τ B E) ∧
    (∀ {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}, (∀ x, (2 : ℤ) ∣ x ⬝ᵥ (Q *ᵥ x)) →
      ∀ G τ, maxwellZ Q G (sl2Act sl2T τ) = maxwellZ Q G τ) ∧
    (∀ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) G τ,
      maxwellZ Q G (sl2Act (sl2T ^ 2) τ) = maxwellZ Q G τ) ∧
    (∀ {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} {w : Fin n → ℤ},
      Q.IsSymm → IsUnit Q.det → IsCharacteristic Q w → ∀ G τ,
      maxwellZTwisted Q G (sl2Act sl2T τ) (fun i => (w i : ℝ) / 2) 0 =
        Complex.exp (π * I * (latticeSignature Q : ℂ) / 4) *
          maxwellZTwisted Q G τ (fun i => (w i : ℝ) / 2) 0) ∧
    (∀ {G} (_ : IsHodgeMetric s2xs2Form G) τ,
      maxwellZ s2xs2Form G (sl2Act sl2S τ) = (‖τ.1‖ : ℂ) * maxwellZ s2xs2Form G τ ∧
        maxwellZ s2xs2Form G (sl2Act sl2T τ) = maxwellZ s2xs2Form G τ) ∧
    (∀ {G} (_ : IsHodgeMetric e8Form G) τ,
      maxwellZ e8Form G (sl2Act sl2S τ) = τ.1 ^ 4 * maxwellZ e8Form G τ ∧
        maxwellZ e8Form G (sl2Act sl2T τ) = maxwellZ e8Form G τ) ∧
    (∀ {G} (_ : IsHodgeMetric k3Form G) τ,
      maxwellZ k3Form G (sl2Act sl2S τ) =
        (-I * τ.1) ^ ((3 : ℂ) / 2) * (I * starRingEnd ℂ τ.1) ^ ((19 : ℂ) / 2) *
          maxwellZ k3Form G τ ∧
        maxwellZ k3Form G (sl2Act sl2T τ) = maxwellZ k3Form G τ) ∧
    (∀ {G} (_ : IsHodgeMetric cp2Form G) τ,
      maxwellZ cp2Form G (sl2Act sl2S τ) = (-I * τ.1) ^ ((1 : ℂ) / 2) * maxwellZ cp2Form G τ ∧
        maxwellZ cp2Form G (sl2Act (sl2T ^ 2) τ) = maxwellZ cp2Form G τ ∧
        maxwellZ cp2Form G (sl2Act sl2T uhpI) ≠ maxwellZ cp2Form G uhpI) :=
  ⟨fun hS hU => isHodgeMetric_canonical hS hU,
   fun hS hU hG τ => maxwellZ_S_duality hS hU hG τ,
   fun hS hU hG τ B E => maxwellZTwisted_S_duality hS hU hG τ B E,
   fun hE G τ => maxwellZ_T_even hE G τ,
   fun Q G τ => maxwellZ_T_sq Q G τ,
   fun hS hU hC G τ => maxwellZTwisted_T_spinc_phase hS hU hC G τ,
   fun hG τ => maxwellZ_s2xs2 hG τ,
   fun hG τ => maxwellZ_e8 hG τ,
   fun hG τ => maxwellZ_k3 hG τ,
   fun hG τ => maxwellZ_cp2 hG τ⟩

end

end EverythingIsALie.GeneralizedSymmetries.MaxwellSDuality
