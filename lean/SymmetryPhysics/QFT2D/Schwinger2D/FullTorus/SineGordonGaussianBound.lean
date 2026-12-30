/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.SineGordonKernelDom
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Finite-Grid Gaussian PSD Comparison & Neutral Coulomb-Gas Domination for 2D Sine-Gordon

Proves the finite-grid exponential moment upper bound reducing the `gffMeasure m hm` exponential
expectation of any nonnegative-weighted Wick cosine sum on a translated quarter-torus grid
`pts i + shift` (`pts i ∈ quarterSquare`) to the neutral Coulomb-gas series with dominating
kernel `sgDomBigKernel m δ`:

1. **Elementary Neutrality Bound (`exp_le_four_mul_tsum_even_div_fac_sq`):** proves
   `exp r ≤ 4 ∑'_{n : ℕ} r^{2n} / (n!)²` for every `r ≥ 0`.
2. **PSD Matrix Square Root & Product-Space Gaussian Comparison (`exists_posSemidef_sqrt_gram`,
   `stdGaussPi`, `integral_cexp_linear_heatFieldCutoff`, `heatCov_add_shift`):** lifts
   `heatFieldCutoff` to `GFFSample × (Fin M → ℝ)` by adding an independent finite-dimensional
   Gaussian with covariance `sgDomBigKernel m δ - heatCov m δ N`, applies Jensen's inequality
   to `exp`, and expands the dominating moment into the exact neutral Coulomb-gas series
   (`integral_exp_grid_wickCosineHeat_le_neutral`).
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real ENNReal NNReal BigOperators Matrix ComplexConjugate MatrixOrder
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Elementary Even-Series Neutrality Bound `exp r ≤ 4 ∑ r^{2n} / (n!)²` -/

theorem summable_even_div_fac_sq (r : ℝ) :
    Summable (fun n : ℕ => r ^ (2 * n) / ((n.factorial : ℝ) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun n => by rw [pow_mul]; positivity) (fun n => ?_)
    (Real.summable_pow_div_factorial (r ^ 2))
  rw [pow_mul, div_eq_mul_inv, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)) ?_) (pow_nonneg (sq_nonneg r) n)
  have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  nlinarith

theorem exp_le_four_mul_tsum_even_div_fac_sq {r : ℝ} (hr : 0 ≤ r) :
    Real.exp r ≤ 4 * ∑' n : ℕ, r ^ (2 * n) / ((n.factorial : ℝ) ^ 2) := by
  have hodd : ∀ n : ℕ, r ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) ≤
      r ^ (2 * n) / ((2 * n).factorial : ℝ) + 2 * (r ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ)) := fun n => by
    have hf1 : ((2 * n + 1).factorial : ℝ) = ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (2 * n)
    have hf2 : ((2 * n + 2).factorial : ℝ) = ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (2 * n + 1)
    rcases le_total r ((2 * n + 1 : ℕ) : ℝ) with hle | hge
    · have h1 : r ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) ≤ r ^ (2 * n) / ((2 * n).factorial : ℝ) := by
        rw [pow_succ, hf1, show r ^ (2 * n) * r / (((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ)) =
          (r ^ (2 * n) / ((2 * n).factorial : ℝ)) * (r / ((2 * n + 1 : ℕ) : ℝ)) by ring]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hle)
      linarith [show 0 ≤ 2 * (r ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ)) by positivity]
    · have h2 : r ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) ≤
          2 * (r ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ)) := by
        have hrat : 1 ≤ 2 * r / ((2 * n + 2 : ℕ) : ℝ) := by
          rw [one_le_div (by positivity)]
          have : ((2 * n + 2 : ℕ) : ℝ) ≤ 2 * ((2 * n + 1 : ℕ) : ℝ) := by push_cast; linarith
          linarith
        have hrew : 2 * (r ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ)) =
            (r ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) * (2 * r / ((2 * n + 2 : ℕ) : ℝ)) := by
          rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ r (2 * n + 1), hf2]; ring
        rw [hrew]; exact le_mul_of_one_le_right (by positivity) hrat
      linarith [show 0 ≤ r ^ (2 * n) / ((2 * n).factorial : ℝ) by positivity]
  have hs_all := Real.summable_pow_div_factorial r
  have hs_even : Summable (fun n : ℕ => r ^ (2 * n) / ((2 * n).factorial : ℝ)) :=
    hs_all.comp_injective fun a b h => by omega
  have hs_odd : Summable (fun n : ℕ => r ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) :=
    hs_all.comp_injective fun a b h => by omega
  have hsplit : Real.exp r =
      (∑' n : ℕ, r ^ (2 * n) / ((2 * n).factorial : ℝ)) +
      (∑' n : ℕ, r ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
    let e : ℕ ⊕ ℕ ≃ ℕ :=
      { toFun := Sum.elim (fun n => 2 * n) (fun n => 2 * n + 1)
        invFun := fun k => if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr (k / 2)
        left_inv := fun s => by cases s with | inl n => simp | inr n => simp; omega
        right_inv := fun k => by dsimp; split_ifs with h <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega }
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; dsimp only
    rw [← e.tsum_eq (fun k : ℕ => r ^ k / (k.factorial : ℝ)),
      Summable.tsum_sum (f := fun s => r ^ (e s) / ((e s).factorial : ℝ)) hs_even hs_odd]; rfl
  have hs_shift : Summable (fun n : ℕ => r ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ)) :=
    (hs_even.comp_injective Nat.succ_injective).congr fun n => by simp [Nat.mul_succ]
  have hodd_sum : ∑' n : ℕ, r ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) ≤
      3 * ∑' n : ℕ, r ^ (2 * n) / ((2 * n).factorial : ℝ) := by
    have h1 := hs_odd.tsum_le_tsum hodd (hs_even.add (hs_shift.mul_left 2))
    rw [hs_even.tsum_add (hs_shift.mul_left 2), tsum_mul_left] at h1
    have hsh_le : ∑' n : ℕ, r ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ) ≤
        ∑' n : ℕ, r ^ (2 * n) / ((2 * n).factorial : ℝ) := by
      have h0 := hs_even.tsum_eq_zero_add
      have hrew : (∑' n : ℕ, r ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ)) =
          ∑' n : ℕ, r ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := tsum_congr fun n => by ring_nf
      rw [hrew]; linarith [show 0 ≤ r ^ (2 * 0) / ((2 * 0).factorial : ℝ) by positivity]
    linarith
  have hfac_le : ∀ n : ℕ, r ^ (2 * n) / ((2 * n).factorial : ℝ) ≤ r ^ (2 * n) / ((n.factorial : ℝ) ^ 2) := fun n => by
    refine div_le_div_of_nonneg_left (pow_nonneg hr _) (by positivity) ?_
    have hch : n.factorial * n.factorial ≤ (2 * n).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rw [show 2 * n - n = n by omega] at h
      have hpos : 1 ≤ (2 * n).choose n := Nat.choose_pos (by omega)
      nlinarith
    have hchR : ((n.factorial : ℝ) * (n.factorial : ℝ)) ≤ ((2 * n).factorial : ℝ) := by exact_mod_cast hch
    linarith [sq (n.factorial : ℝ)]
  linarith [hs_even.tsum_le_tsum hfac_le (summable_even_div_fac_sq r)]

/-! ### 2. PSD Matrix Square Root & Finite-Dimensional Gaussian Characteristic Functions -/

/-- Every real symmetric positive semidefinite matrix `A` admits a Gram square root `B`
with `∑ k, B i k * B j k = A i j`. -/
theorem exists_posSemidef_sqrt_gram {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (hsym : ∀ i j, A i j = A j i)
    (hpsd : ∀ v : Fin M → ℝ, 0 ≤ ∑ i : Fin M, ∑ j : Fin M, v i * v j * A i j) :
    ∃ B : Matrix (Fin M) (Fin M) ℝ, ∀ i j : Fin M, ∑ k : Fin M, B i k * B j k = A i j := by
  have hH : A.IsHermitian := by ext i j; simp [Matrix.conjTranspose_apply, hsym i j]
  have hP : A.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x => by
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hpsd x⟩
  let B : Matrix (Fin M) (Fin M) ℝ := CFC.sqrt A
  have hBH : B.IsHermitian := by simpa [B] using (CFC.sqrt_nonneg A).1
  have hBsq : B * B = A := by rw [← sq]; exact CFC.sq_sqrt A (ha := hP.nonneg)
  refine ⟨B, fun i j => ?_⟩
  have hij := congrFun (congrFun hBsq i) j
  rw [Matrix.mul_apply] at hij; rw [← hij]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hkj : B k j = B j k := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hBH j) k
  rw [hkj]

/-- Standard `M`-dimensional i.i.d. `N(0, 1)` Gaussian probability measure on `Fin M → ℝ`. -/
def stdGaussPi (M : ℕ) : Measure (Fin M → ℝ) :=
  Measure.pi (fun _ : Fin M => gaussianReal 0 1)

instance instIsProbabilityMeasure_stdGaussPi (M : ℕ) : IsProbabilityMeasure (stdGaussPi M) := by
  unfold stdGaussPi; infer_instance

theorem integral_cexp_linear_stdGaussPi {M : ℕ} (c : Fin M → ℝ) :
    ∫ z : Fin M → ℝ, Complex.exp (Complex.I * ((∑ k : Fin M, c k * z k : ℝ) : ℂ)) ∂stdGaussPi M =
      ((Real.exp (-(1 / 2) * ∑ k : Fin M, (c k) ^ 2) : ℝ) : ℂ) := by
  have hprod : (fun z : Fin M → ℝ => Complex.exp (Complex.I * ((∑ k : Fin M, c k * z k : ℝ) : ℂ))) =
      fun z => ∏ k : Fin M, Complex.exp (((c k * z k : ℝ) : ℂ) * Complex.I) := funext fun z => by
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hprod, stdGaussPi, integral_fintype_prod_eq_prod
    (f := fun (k : Fin M) (x : ℝ) => Complex.exp (((c k * x : ℝ) : ℂ) * Complex.I))]
  have h1d : ∀ k : Fin M, ∫ x : ℝ, Complex.exp (((c k * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (((-(1 / 2) * (c k) ^ 2 : ℝ) : ℂ)) := fun k => by
    have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) (c k)
    rw [charFun_apply_real] at hcf
    convert hcf using 1
    · congr 1; ext x; congr 1; push_cast; ring
    · congr 1; push_cast; ring
  simp_rw [h1d]; rw [← Complex.exp_sum, Complex.ofReal_exp]; congr 1; push_cast; rw [Finset.mul_sum]

theorem heatCov_diag_eq_heatVar (m δ : ℝ) (N : ℕ) (x : ℝ × ℝ) :
    heatCov m δ N x x = heatVar m δ N := by
  have hneg : ∑ k ∈ box2D N, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ * fourierBasis2D (-k) x * fourierBasis2D (-k) x =
      heatCov m δ N x x :=
    Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => neg_mem_box2D hk)
      (fun _ hk => neg_mem_box2D hk) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
      (fun k _ => by rw [gffEig_neg])
  have h2 : 2 * heatCov m δ N x x = 2 * heatVar m δ N := by
    rw [two_mul]; nth_rw 2 [← hneg]; unfold heatCov heatVar
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by linear_combination (Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹) * fourierBasis2D_pair_sq k x
  linarith

theorem heatCov_add_shift (m δ : ℝ) (N : ℕ) (x y shift : ℝ × ℝ) :
    heatCov m δ N (x + shift) (y + shift) = heatCov m δ N x y := by
  have hpair : ∀ (a b : ℝ × ℝ), 2 * heatCov m δ N a b =
      ∑ k ∈ box2D N, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ *
        (2 * Real.cos (2 * Real.pi * ((k.1 : ℝ) * (a.1 - b.1) + (k.2 : ℝ) * (a.2 - b.2)))) := fun a b => by
    have hneg : ∑ k ∈ box2D N, Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹ * fourierBasis2D (-k) a * fourierBasis2D (-k) b =
        heatCov m δ N a b :=
      Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => neg_mem_box2D hk)
        (fun _ hk => neg_mem_box2D hk) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
        (fun k _ => by rw [gffEig_neg])
    rw [two_mul]; nth_rw 2 [← hneg]; unfold heatCov
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpm := fourierBasis2D_pair_mul k a b
    have hcos : Real.cos (2 * Real.pi * (((-k).1 : ℝ) * (a.1 - b.1) + ((-k).2 : ℝ) * (a.2 - b.2))) =
        Real.cos (2 * Real.pi * ((k.1 : ℝ) * (a.1 - b.1) + (k.2 : ℝ) * (a.2 - b.2))) := by
      rw [show 2 * Real.pi * (((-k).1 : ℝ) * (a.1 - b.1) + ((-k).2 : ℝ) * (a.2 - b.2)) =
        -(2 * Real.pi * ((k.1 : ℝ) * (a.1 - b.1) + (k.2 : ℝ) * (a.2 - b.2))) by simp; ring, Real.cos_neg]
    rw [hcos] at hpm
    linear_combination (Real.exp (-δ * gffEig m k) * (gffEig m k)⁻¹) * hpm
  have h2 := hpair (x + shift) (y + shift)
  rw [show (x + shift).1 - (y + shift).1 = x.1 - y.1 by simp,
    show (x + shift).2 - (y + shift).2 = x.2 - y.2 by simp, ← hpair x y] at h2
  linarith

theorem heatCov_symm (m δ : ℝ) (N : ℕ) (x y : ℝ × ℝ) :
    heatCov m δ N x y = heatCov m δ N y x := by
  unfold heatCov; exact Finset.sum_congr rfl fun _ _ => by ring

theorem integral_cexp_linear_heatFieldCutoff {m : ℝ} (hm : 0 < m) (δ : ℝ) (N : ℕ)
    {M : ℕ} (pts : Fin M → ℝ × ℝ) (c : Fin M → ℝ) :
    ∫ ω : GFFSample, Complex.exp (Complex.I * ((∑ i : Fin M, c i * heatFieldCutoff m δ N ω (pts i) : ℝ) : ℂ))
      ∂gffMeasure m hm =
      ((Real.exp (-(1 / 2) * ∑ i : Fin M, ∑ j : Fin M, c i * c j * heatCov m δ N (pts i) (pts j)) : ℝ) : ℂ) := by
  let a : (ℤ × ℤ) → ℝ := fun k => ∑ i : Fin M, c i * Real.exp (-δ * gffEig m k / 2) * fourierBasis2D k (pts i)
  have hlin : ∀ ω : GFFSample, ∑ i : Fin M, c i * heatFieldCutoff m δ N ω (pts i) =
      ∑ k ∈ box2D N, a k * ω k := fun ω => by
    unfold heatFieldCutoff; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => by dsimp [a]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hvar : ∑ k ∈ box2D N, (a k) ^ 2 * (gffEig m k)⁻¹ =
      ∑ i : Fin M, ∑ j : Fin M, c i * c j * heatCov m δ N (pts i) (pts j) := by
    unfold heatCov; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [a]; rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
    have hexp : Real.exp (-δ * gffEig m k / 2) * Real.exp (-δ * gffEig m k / 2) = Real.exp (-δ * gffEig m k) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (c i * c j * fourierBasis2D k (pts i) * fourierBasis2D k (pts j) * (gffEig m k)⁻¹) * hexp
  simp_rw [hlin]; rw [integral_cexp_linear_gff m hm N a, hvar]

/-! ### 3. PSD Gaussian Comparison + Exact Neutral Coulomb-Gas Domination -/

theorem neutralPairEnergy_eq_quad {n : ℕ} (G : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hsym : ∀ x y, G x y = G y x) (x y : Fin n → ℝ × ℝ) :
    2 * neutralPairEnergy G x y =
      ((∑ i : Fin n, ∑ j : Fin n, G (x i) (x j)) +
       (∑ i : Fin n, ∑ j : Fin n, G (y i) (y j)) -
       2 * ∑ i : Fin n, ∑ j : Fin n, G (x i) (y j)) -
      (∑ i : Fin n, G (x i) (x i)) - (∑ j : Fin n, G (y j) (y j)) := by
  have hdiag : ∀ f : Fin n → ℝ × ℝ,
      2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), G (f i) (f j)) +
      (∑ i : Fin n, G (f i) (f i)) = ∑ i : Fin n, ∑ j : Fin n, G (f i) (f j) := fun f => by
    have hsplit : ∀ i : Fin n, ∑ j : Fin n, G (f i) (f j) =
        G (f i) (f i) + (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), G (f i) (f j)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), G (f i) (f j)) := fun i => by
      have h1 : Finset.univ = {i} ∪ (Finset.univ.filter (fun j : Fin n => i < j) ∪
          Finset.univ.filter (fun j : Fin n => j < i)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy i j with h | rfl | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      have hd1 : Disjoint ({i} : Finset (Fin n)) (Finset.univ.filter (fun j : Fin n => i < j) ∪
          Finset.univ.filter (fun j : Fin n => j < i)) :=
        Finset.disjoint_singleton_left.mpr (by simp)
      have hd2 : Disjoint (Finset.univ.filter (fun j : Fin n => i < j))
          (Finset.univ.filter (fun j : Fin n => j < i)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
      conv_lhs => rw [h1]
      rw [Finset.sum_union hd1, Finset.sum_singleton, Finset.sum_union hd2]; ring
    have hlow : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), G (f i) (f j) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), G (f i) (f j) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by split_ifs <;> [exact hsym _ _; rfl]
    simp_rw [hsplit, Finset.sum_add_distrib, hlow]; ring
  unfold neutralPairEnergy; linarith [hdiag x, hdiag y]

/-- **Headline Finite-Grid Gaussian Comparison & Neutral Coulomb-Gas Domination Theorem:**
for any `m > 0`, `δ ∈ (0, 1]`, `N : ℕ`, `β θ μ : ℝ`, `shift : ℝ × ℝ`, and any nonnegative-weighted
grid `pts : Fin M → quarterSquare`, the `gffMeasure m hm` exponential expectation of
`μ ∑_i w_i wickCosineHeat m δ N β θ ω (pts i + shift)` is bounded above by the exact neutral
Coulomb-gas series with dominating kernel `sgDomBigKernel m δ`. -/
theorem integral_exp_grid_wickCosineHeat_le_neutral {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (N : ℕ) (β θ μ : ℝ) (shift : ℝ × ℝ) {M : ℕ} (pts : Fin M → ℝ × ℝ)
    (hpts : ∀ i : Fin M, pts i ∈ quarterSquare) (w : Fin M → ℝ) (hw : ∀ i : Fin M, 0 ≤ w i) :
    ∫ ω : GFFSample,
      Real.exp (μ * ∑ i : Fin M, w i * wickCosineHeat m δ N β θ ω (pts i + shift)) ∂gffMeasure m hm ≤
    4 * ∑' n : ℕ, (|μ| ^ (2 * n) / ((n.factorial : ℝ) ^ 2)) *
      ∑ I : Fin n → Fin M, ∑ J : Fin n → Fin M,
        (∏ r : Fin n, w (I r) * w (J r)) *
          Real.exp (-(β ^ 2 * neutralPairEnergy (sgDomBigKernel m δ) (pts ∘ I) (pts ∘ J))) := by
  let M_diff : Matrix (Fin M) (Fin M) ℝ :=
    Matrix.of fun i j => sgDomBigKernel m δ (pts i) (pts j) - heatCov m δ N (pts i) (pts j)
  obtain ⟨B, hB⟩ := exists_posSemidef_sqrt_gram M_diff
    (fun i j => by dsimp [M_diff]; rw [sgDomBigKernel_symm hδ hδ1, heatCov_symm])
    (fun v => isPDOn_sgDomBigKernel_sub_heatCov hm hδ hδ1 N M pts v hpts)
  let X₁ : GFFSample → Fin M → ℝ := fun ω i => heatFieldCutoff m δ N ω (pts i + shift)
  let Y : (Fin M → ℝ) → Fin M → ℝ := fun z i => ∑ k : Fin M, B i k * z k
  let Z : GFFSample × (Fin M → ℝ) → Fin M → ℝ := fun p i => X₁ p.1 i + Y p.2 i
  let P : Measure (GFFSample × (Fin M → ℝ)) := (gffMeasure m hm).prod (stdGaussPi M)
  have hP_prob : IsProbabilityMeasure P := by unfold P; infer_instance
  let g_cos : Fin M → ℝ → ℝ := fun i x =>
    Real.exp (β ^ 2 / 2 * sgDomBigKernel m δ (pts i) (pts i)) * Real.cos (β * x + θ)
  have hY_cos : ∀ (ω : GFFSample) (i : Fin M),
      ∫ z : Fin M → ℝ, g_cos i (X₁ ω i + Y z i) ∂stdGaussPi M =
        wickCosineHeat m δ N β θ ω (pts i + shift) := fun ω i => by
    let c : Fin M → ℝ := fun k => β * B i k
    have hlin : ∀ z : Fin M → ℝ, β * Y z i = ∑ k : Fin M, c k * z k := fun z => by
      dsimp [Y, c]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hc_sq : ∑ k : Fin M, (c k) ^ 2 = β ^ 2 * M_diff i i := by
      dsimp [c]; rw [← hB i i, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hce : ∫ z : Fin M → ℝ, Complex.exp (Complex.I * ((β * (X₁ ω i + Y z i) + θ : ℝ) : ℂ)) ∂stdGaussPi M =
        Complex.exp (Complex.I * ((β * X₁ ω i + θ : ℝ) : ℂ)) *
          ((Real.exp (-(1 / 2) * (β ^ 2 * M_diff i i)) : ℝ) : ℂ) := by
      have hrew : (fun z : Fin M → ℝ => Complex.exp (Complex.I * ((β * (X₁ ω i + Y z i) + θ : ℝ) : ℂ))) =
          fun z => Complex.exp (Complex.I * ((β * X₁ ω i + θ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((∑ k : Fin M, c k * z k : ℝ) : ℂ)) := funext fun z => by
        rw [← Complex.exp_add, ← hlin z]; congr 1; push_cast; ring
      rw [hrew, integral_const_mul, integral_cexp_linear_stdGaussPi c, hc_sq]
    have hint_c : Integrable (fun z : Fin M → ℝ =>
        Complex.exp (Complex.I * ((β * (X₁ ω i + Y z i) + θ : ℝ) : ℂ))) (stdGaussPi M) :=
      (integrable_const (1 : ℝ)).mono'
        (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          ((measurable_const.mul (measurable_const.add
            (Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)))).add measurable_const)))).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
    have hre := congrArg Complex.re hce
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_c] at hre
    have hre_rhs : (Complex.exp (Complex.I * ((β * X₁ ω i + θ : ℝ) : ℂ)) *
        ((Real.exp (-(1 / 2) * (β ^ 2 * M_diff i i)) : ℝ) : ℂ)).re =
        Real.cos (β * X₁ ω i + θ) * Real.exp (-(1 / 2) * (β ^ 2 * M_diff i i)) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm Complex.I, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [hre_rhs] at hre
    have hcos_eq : ∫ z : Fin M → ℝ, Real.cos (β * (X₁ ω i + Y z i) + θ) ∂stdGaussPi M =
        Real.cos (β * X₁ ω i + θ) * Real.exp (-(1 / 2) * (β ^ 2 * M_diff i i)) := by
      rw [← hre]; refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [Complex.reCLM_apply, mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re,
        Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
        Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    dsimp only [g_cos]; unfold wickCosineHeat
    rw [integral_const_mul, hcos_eq]
    calc Real.exp (β ^ 2 / 2 * sgDomBigKernel m δ (pts i) (pts i)) *
          (Real.cos (β * X₁ ω i + θ) * Real.exp (-(1 / 2) * (β ^ 2 * M_diff i i)))
        = (Real.exp (β ^ 2 / 2 * sgDomBigKernel m δ (pts i) (pts i)) *
            Real.exp (-(1 / 2) * (β ^ 2 * M_diff i i))) * Real.cos (β * X₁ ω i + θ) := by ring
      _ = Real.exp (β ^ 2 / 2 * heatVar m δ N) * Real.cos (β * X₁ ω i + θ) := by
          rw [← Real.exp_add]; congr 2; dsimp [M_diff]; rw [heatCov_diag_eq_heatVar]; ring
  let S_big : GFFSample × (Fin M → ℝ) → ℝ := fun p => ∑ i : Fin M, w i * g_cos i (Z p i)
  let B_W : ℝ := ∑ i : Fin M, w i * Real.exp (β ^ 2 / 2 * sgDomBigKernel m δ (pts i) (pts i))
  have hS_bd : ∀ p, |S_big p| ≤ B_W := fun p =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      dsimp [g_cos]; rw [abs_mul, abs_mul, abs_of_nonneg (hw i), abs_of_pos (Real.exp_pos _), ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (hw i) (Real.exp_pos _).le) (Real.abs_cos_le_one _))
  have hZ_meas : ∀ i : Fin M, Measurable (fun p : GFFSample × (Fin M → ℝ) => Z p i) := fun i =>
    (Finset.measurable_sum _ fun k _ => (measurable_const.mul ((measurable_pi_apply k).comp measurable_fst)).mul measurable_const).add
      (Finset.measurable_sum _ fun k _ => measurable_const.mul ((measurable_pi_apply k).comp measurable_snd))
  have hS_meas : Measurable S_big :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_const.mul
      (Real.continuous_cos.measurable.comp ((measurable_const.mul (hZ_meas i)).add measurable_const)))
  have hint_P : Integrable (fun p => Real.exp (μ * S_big p)) P :=
    (integrable_const (Real.exp (|μ| * B_W))).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul hS_meas)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hS_bd p) (abs_nonneg _))))
  have hjen : ∫ ω : GFFSample, Real.exp (μ * ∑ i : Fin M, w i * wickCosineHeat m δ N β θ ω (pts i + shift)) ∂gffMeasure m hm ≤
      ∫ p, Real.exp (μ * S_big p) ∂P := by
    have hpt_jen : ∀ ω : GFFSample,
        Real.exp (μ * ∑ i : Fin M, w i * wickCosineHeat m δ N β θ ω (pts i + shift)) ≤
          ∫ z : Fin M → ℝ, Real.exp (μ * S_big (ω, z)) ∂stdGaussPi M := fun ω => by
      have hint_z : Integrable (fun z : Fin M → ℝ => μ * S_big (ω, z)) (stdGaussPi M) :=
        (integrable_const (|μ| * B_W)).mono'
          (measurable_const.mul (hS_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hS_bd (ω, z)) (abs_nonneg _))
      have hint_ez : Integrable (fun z : Fin M → ℝ => Real.exp (μ * S_big (ω, z))) (stdGaussPi M) :=
        (integrable_const (Real.exp (|μ| * B_W))).mono'
          (Real.continuous_exp.measurable.comp (measurable_const.mul (hS_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hS_bd (ω, z)) (abs_nonneg _))))
      have hmean : ∫ z : Fin M → ℝ, μ * S_big (ω, z) ∂stdGaussPi M =
          μ * ∑ i : Fin M, w i * wickCosineHeat m δ N β θ ω (pts i + shift) := by
        rw [integral_const_mul]; congr 1; dsimp only [S_big]
        have hint_i : ∀ i : Fin M, Integrable (fun z : Fin M → ℝ => w i * g_cos i (Z (ω, z) i)) (stdGaussPi M) := fun i =>
          (integrable_const (w i * Real.exp (β ^ 2 / 2 * sgDomBigKernel m δ (pts i) (pts i)))).mono'
            (measurable_const.mul (measurable_const.mul (Real.continuous_cos.measurable.comp
              ((measurable_const.mul ((hZ_meas i).comp (measurable_const.prodMk measurable_id))).add measurable_const)))).aestronglyMeasurable
            (Eventually.of_forall fun z => by
              dsimp [g_cos]; rw [abs_mul, abs_mul, abs_of_nonneg (hw i), abs_of_pos (Real.exp_pos _), ← mul_assoc]
              exact mul_le_of_le_one_right (mul_nonneg (hw i) (Real.exp_pos _).le) (Real.abs_cos_le_one _))
        rw [integral_finsetSum _ fun i _ => hint_i i]
        exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, hY_cos ω i]
      rw [← hmean]
      exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Eventually.of_forall fun _ => Set.mem_univ _) hint_z hint_ez
    have hint_L : Integrable (fun ω => Real.exp (μ * ∑ i : Fin M, w i * wickCosineHeat m δ N β θ ω (pts i + shift))) (gffMeasure m hm) :=
      (integrable_const (Real.exp (|μ| * (∑ i : Fin M, w i * Real.exp (β ^ 2 / 2 * heatVar m δ N))))).mono'
        (Real.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          measurable_const.mul (measurable_const.mul (Real.continuous_cos.measurable.comp
            ((measurable_const.mul (Finset.measurable_sum _ fun k _ => (measurable_const.mul (measurable_pi_apply k)).mul measurable_const)).add measurable_const)))))).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (abs_nonneg _)
          unfold wickCosineHeat; rw [abs_mul, abs_mul, abs_of_nonneg (hw i), abs_of_pos (Real.exp_pos _), ← mul_assoc]
          exact mul_le_of_le_one_right (mul_nonneg (hw i) (Real.exp_pos _).le) (Real.abs_cos_le_one _))
    rw [integral_prod _ hint_P]; exact integral_mono hint_L hint_P.integral_prod_left hpt_jen
  let W_pos : GFFSample × (Fin M → ℝ) → ℂ := fun p =>
    ∑ i : Fin M, ((w i * Real.exp (β ^ 2 / 2 * sgDomBigKernel m δ (pts i) (pts i)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((β * Z p i + θ : ℝ) : ℂ))
  have hW_meas : Measurable W_pos :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp ((measurable_const.mul (hZ_meas i)).add measurable_const))))
  have hS_le_W : ∀ p, μ * S_big p ≤ |μ| * ‖W_pos p‖ := fun p => by
    have hre : (W_pos p).re = S_big p := by
      dsimp only [W_pos, S_big, g_cos]; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, mul_assoc]
    calc μ * S_big p ≤ |μ * S_big p| := le_abs_self _
      _ = |μ| * |(W_pos p).re| := by rw [abs_mul, hre]
      _ ≤ |μ| * ‖W_pos p‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  have hW_bd : ∀ p, ‖W_pos p‖ ≤ B_W := fun p =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw i) (Real.exp_pos _).le),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hterm_le : ∀ (n : ℕ) (p : GFFSample × (Fin M → ℝ)),
      (|μ| * ‖W_pos p‖) ^ (2 * n) / ((n.factorial : ℝ) ^ 2) ≤ (|μ| * B_W) ^ (2 * n) / ((n.factorial : ℝ) ^ 2) := fun n p =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hW_bd p) (abs_nonneg _)) _) (by positivity)
  have hZ_cf : ∀ c : Fin M → ℝ,
      ∫ p, Complex.exp (Complex.I * ((∑ i : Fin M, c i * Z p i : ℝ) : ℂ)) ∂P =
        ((Real.exp (-(1 / 2) * ∑ i : Fin M, ∑ j : Fin M, c i * c j * sgDomBigKernel m δ (pts i) (pts j)) : ℝ) : ℂ) := by
    intro c
    have hfac : (fun p : GFFSample × (Fin M → ℝ) => Complex.exp (Complex.I * ((∑ i : Fin M, c i * Z p i : ℝ) : ℂ))) =
        fun p => Complex.exp (Complex.I * ((∑ i : Fin M, c i * X₁ p.1 i : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((∑ k : Fin M, (∑ i : Fin M, c i * B i k) * p.2 k : ℝ) : ℂ)) := funext fun ⟨ω, z⟩ => by
      rw [← Complex.exp_add]; congr 1
      have hsumY : ∑ i : Fin M, c i * Y z i = ∑ k : Fin M, (∑ i : Fin M, c i * B i k) * z k := by
        dsimp [Y]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hlin : ∑ i : Fin M, c i * Z (ω, z) i = (∑ i : Fin M, c i * X₁ ω i) +
          ∑ k : Fin M, (∑ i : Fin M, c i * B i k) * z k := by dsimp [Z]; simp_rw [mul_add, Finset.sum_add_distrib, hsumY]
      rw [hlin]; push_cast; ring
    dsimp only [P]
    rw [hfac, integral_prod_mul (f := fun (ω : GFFSample) => Complex.exp (Complex.I * ((∑ i : Fin M, c i * X₁ ω i : ℝ) : ℂ))) (g := fun (z : Fin M → ℝ) => Complex.exp (Complex.I * ((∑ k : Fin M, (∑ i : Fin M, c i * B i k) * z k : ℝ) : ℂ))),
      integral_cexp_linear_heatFieldCutoff hm δ N (fun i => pts i + shift) c,
      integral_cexp_linear_stdGaussPi, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    have hB_quad : ∑ k : Fin M, (∑ i : Fin M, c i * B i k) ^ 2 =
        ∑ i : Fin M, ∑ j : Fin M, c i * c j * M_diff i j := by
      simp_rw [sq, Finset.sum_mul_sum]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [← hB i j, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hB_quad]
    simp_rw [heatCov_add_shift m δ N _ _ shift, M_diff, Matrix.of_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (-(1 / 2) * ·) (Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
  have hmom : ∀ n : ℕ, ∫ p, ‖W_pos p‖ ^ (2 * n) ∂P =
      ∑ I : Fin n → Fin M, ∑ J : Fin n → Fin M, (∏ r : Fin n, w (I r) * w (J r)) *
        Real.exp (-(β ^ 2 * neutralPairEnergy (sgDomBigKernel m δ) (pts ∘ I) (pts ∘ J))) := fun n => by
    have hnorm_c : ∀ p, ((‖W_pos p‖ ^ (2 * n) : ℝ) : ℂ) =
        ∑ I : Fin n → Fin M, ∑ J : Fin n → Fin M,
          (((∏ r : Fin n, w (I r) * w (J r)) *
            Real.exp (β ^ 2 / 2 * ((∑ r : Fin n, sgDomBigKernel m δ (pts (I r)) (pts (I r))) +
              ∑ r : Fin n, sgDomBigKernel m δ (pts (J r)) (pts (J r)))) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((∑ r : Fin n, β * Z p (I r) - ∑ r : Fin n, β * Z p (J r) : ℝ) : ℂ)) := fun p => by
      rw [pow_mul, Complex.ofReal_pow, show ((‖W_pos p‖ ^ 2 : ℝ) : ℂ) = W_pos p * conj (W_pos p) by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq], mul_pow]
      have hWp : (W_pos p) ^ n = ∑ I : Fin n → Fin M,
          ∏ r : Fin n, ((w (I r) * Real.exp (β ^ 2 / 2 * sgDomBigKernel m δ (pts (I r)) (pts (I r))) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((β * Z p (I r) + θ : ℝ) : ℂ)) := by
        dsimp [W_pos]; rw [Finset.sum_pow', Fintype.piFinset_univ]
      have hWc : (conj (W_pos p)) ^ n = ∑ J : Fin n → Fin M,
          ∏ r : Fin n, ((w (J r) * Real.exp (β ^ 2 / 2 * sgDomBigKernel m δ (pts (J r)) (pts (J r))) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * ((β * Z p (J r) + θ : ℝ) : ℂ))) := by
        dsimp [W_pos]; rw [map_sum, Finset.sum_pow', Fintype.piFinset_univ]
        refine Finset.sum_congr rfl fun J _ => Finset.prod_congr rfl fun r _ => ?_
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; congr 2; ring
      rw [hWp, hWc, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.prod_mul_distrib]
      have hterm : ∀ r : Fin n,
          (((w (I r) * Real.exp (β ^ 2 / 2 * sgDomBigKernel m δ (pts (I r)) (pts (I r))) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((β * Z p (I r) + θ : ℝ) : ℂ))) *
          (((w (J r) * Real.exp (β ^ 2 / 2 * sgDomBigKernel m δ (pts (J r)) (pts (J r))) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * ((β * Z p (J r) + θ : ℝ) : ℂ)))) =
          (((w (I r) * w (J r) : ℝ) : ℂ) *
            ((Real.exp (β ^ 2 / 2 * (sgDomBigKernel m δ (pts (I r)) (pts (I r)) + sgDomBigKernel m δ (pts (J r)) (pts (J r)))) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((β * Z p (I r) - β * Z p (J r) : ℝ) : ℂ)) := fun r => by
        rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Complex.exp_add]
        have h1 : w (I r) * Real.exp (β ^ 2 / 2 * sgDomBigKernel m δ (pts (I r)) (pts (I r))) *
            (w (J r) * Real.exp (β ^ 2 / 2 * sgDomBigKernel m δ (pts (J r)) (pts (J r)))) =
            (w (I r) * w (J r)) * Real.exp (β ^ 2 / 2 * (sgDomBigKernel m δ (pts (I r)) (pts (I r)) + sgDomBigKernel m δ (pts (J r)) (pts (J r)))) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
        rw [h1, Complex.ofReal_mul]; congr 2; push_cast; ring
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.ofReal_prod,
        ← Real.exp_sum, ← Complex.exp_sum, ← Complex.ofReal_mul]
      congr 1
      · congr 2; rw [← Finset.mul_sum, Finset.sum_add_distrib]
      · congr 1; push_cast; rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hlin_c : ∀ (I J : Fin n → Fin M),
        ∫ p, Complex.exp (Complex.I * ((∑ r : Fin n, β * Z p (I r) - ∑ r : Fin n, β * Z p (J r) : ℝ) : ℂ)) ∂P =
        ((Real.exp (-(β ^ 2 / 2) *
          ((∑ r : Fin n, ∑ s : Fin n, sgDomBigKernel m δ (pts (I r)) (pts (I s))) +
           (∑ r : Fin n, ∑ s : Fin n, sgDomBigKernel m δ (pts (J r)) (pts (J s))) -
           2 * ∑ r : Fin n, ∑ s : Fin n, sgDomBigKernel m δ (pts (I r)) (pts (J s)))) : ℝ) : ℂ) := fun I J => by
      let f : Fin M → ℝ := fun i => ∑ r : Fin n, if I r = i then (1 : ℝ) else 0
      let g : Fin M → ℝ := fun i => ∑ r : Fin n, if J r = i then (1 : ℝ) else 0
      let c : Fin M → ℝ := fun i => β * (f i - g i)
      have hc_lin : ∀ p, ∑ r : Fin n, β * Z p (I r) - ∑ r : Fin n, β * Z p (J r) = ∑ i : Fin M, c i * Z p i := fun p => by
        have h1 : ∀ K : Fin n → Fin M, ∑ i : Fin M, (∑ r : Fin n, if K r = i then (1 : ℝ) else 0) * Z p i =
            ∑ r : Fin n, Z p (K r) := fun K => by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by simp
        dsimp [c, f, g]; simp_rw [mul_sub, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
      have hbil : ∀ (K₁ K₂ : Fin n → Fin M),
          ∑ i : Fin M, ∑ j : Fin M,
            (∑ r : Fin n, if K₁ r = i then (1 : ℝ) else 0) * (∑ s : Fin n, if K₂ s = j then (1 : ℝ) else 0) *
              sgDomBigKernel m δ (pts i) (pts j) =
          ∑ r : Fin n, ∑ s : Fin n, sgDomBigKernel m δ (pts (K₁ r)) (pts (K₂ s)) := fun K₁ K₂ => by
        have hstep : ∀ i : Fin M, ∑ j : Fin M,
            (∑ r : Fin n, if K₁ r = i then (1 : ℝ) else 0) * (∑ s : Fin n, if K₂ s = j then (1 : ℝ) else 0) *
              sgDomBigKernel m δ (pts i) (pts j) =
            (∑ r : Fin n, if K₁ r = i then (1 : ℝ) else 0) * ∑ s : Fin n, sgDomBigKernel m δ (pts i) (pts (K₂ s)) := fun i => by
          simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => by simp
        simp_rw [hstep, Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by simp
      have hc_quad : ∑ i : Fin M, ∑ j : Fin M, c i * c j * sgDomBigKernel m δ (pts i) (pts j) =
          β ^ 2 * ((∑ r : Fin n, ∑ s : Fin n, sgDomBigKernel m δ (pts (I r)) (pts (I s))) +
           (∑ r : Fin n, ∑ s : Fin n, sgDomBigKernel m δ (pts (J r)) (pts (J s))) -
           2 * ∑ r : Fin n, ∑ s : Fin n, sgDomBigKernel m δ (pts (I r)) (pts (J s))) := by
        simp_rw [show ∀ i j, c i * c j * sgDomBigKernel m δ (pts i) (pts j) =
          β ^ 2 * (f i * f j * sgDomBigKernel m δ (pts i) (pts j) + g i * g j * sgDomBigKernel m δ (pts i) (pts j) -
            f i * g j * sgDomBigKernel m δ (pts i) (pts j) - g i * f j * sgDomBigKernel m δ (pts i) (pts j)) by
          intros; dsimp [c]; ring, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        dsimp only [f, g]; rw [hbil I I, hbil J J, hbil I J, hbil J I]
        have hsym_IJ : ∑ r : Fin n, ∑ s : Fin n, sgDomBigKernel m δ (pts (J r)) (pts (I s)) =
            ∑ r : Fin n, ∑ s : Fin n, sgDomBigKernel m δ (pts (I r)) (pts (J s)) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sgDomBigKernel_symm hδ hδ1 _ _
        rw [hsym_IJ]; ring
      simp_rw [hc_lin]; rw [hZ_cf c, hc_quad]; congr 2; ring
    have hc_int : ((∫ p, ‖W_pos p‖ ^ (2 * n) ∂P : ℝ) : ℂ) = ∫ p, ((‖W_pos p‖ ^ (2 * n) : ℝ) : ℂ) ∂P :=
      (integral_ofReal).symm
    have hce_eval : ∫ p, ((‖W_pos p‖ ^ (2 * n) : ℝ) : ℂ) ∂P =
        ((∑ I : Fin n → Fin M, ∑ J : Fin n → Fin M, (∏ r : Fin n, w (I r) * w (J r)) *
          Real.exp (-(β ^ 2 * neutralPairEnergy (sgDomBigKernel m δ) (pts ∘ I) (pts ∘ J))) : ℝ) : ℂ) := by
      simp_rw [hnorm_c]
      have hint_term : ∀ (I J : Fin n → Fin M), Integrable (fun p =>
          (((∏ r : Fin n, w (I r) * w (J r)) *
            Real.exp (β ^ 2 / 2 * ((∑ r : Fin n, sgDomBigKernel m δ (pts (I r)) (pts (I r))) +
              ∑ r : Fin n, sgDomBigKernel m δ (pts (J r)) (pts (J r)))) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((∑ r : Fin n, β * Z p (I r) - ∑ r : Fin n, β * Z p (J r) : ℝ) : ℂ))) P := fun I J =>
        (integrable_const _).mono'
          (measurable_const.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp
              ((Finset.measurable_sum _ fun r _ => measurable_const.mul (hZ_meas (I r))).sub
               (Finset.measurable_sum _ fun r _ => measurable_const.mul (hZ_meas (J r)))))))).aestronglyMeasurable
          (Eventually.of_forall fun p => by rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one])
      rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hint_term I J,
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [integral_finsetSum _ fun J _ => hint_term I J, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [integral_const_mul, hlin_c I J, ← Complex.ofReal_mul, mul_assoc, ← Real.exp_add]
      congr 2; congr 1
      have hne := neutralPairEnergy_eq_quad (sgDomBigKernel m δ) (sgDomBigKernel_symm hδ hδ1) (pts ∘ I) (pts ∘ J)
      simp only [Function.comp_apply] at hne; linear_combination (β ^ 2 / 2) * hne
    exact Complex.ofReal_injective (hc_int.trans hce_eval)
  refine hjen.trans ?_
  have hsum_int : Integrable (fun p => 4 * ∑' n : ℕ, (|μ| * ‖W_pos p‖) ^ (2 * n) / ((n.factorial : ℝ) ^ 2)) P :=
    (integrable_const (4 * ∑' n : ℕ, (|μ| * B_W) ^ (2 * n) / ((n.factorial : ℝ) ^ 2))).mono'
      (measurable_const.mul (Measurable.tsum fun n => ((measurable_const.mul hW_meas.norm).pow_const (2 * n)).div_const _)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity))]
        exact mul_le_mul_of_nonneg_left ((summable_even_div_fac_sq (|μ| * ‖W_pos p‖)).tsum_le_tsum
          (fun n => hterm_le n p) (summable_even_div_fac_sq (|μ| * B_W))) (by norm_num))
  refine (integral_mono hint_P hsum_int fun p => (Real.exp_le_exp.mpr (hS_le_W p)).trans
    (exp_le_four_mul_tsum_even_div_fac_sq (mul_nonneg (abs_nonneg _) (norm_nonneg _)))).trans ?_
  rw [integral_const_mul]
  have hswap := MeasureTheory.integral_tsum (μ := P)
    (f := fun n p => (|μ| * ‖W_pos p‖) ^ (2 * n) / ((n.factorial : ℝ) ^ 2))
    (fun n => (((measurable_const.mul hW_meas.norm).pow_const (2 * n)).div_const _).aestronglyMeasurable)
    (by
      have hB_W_nn : 0 ≤ B_W := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le
      have hne : ∑' n : ℕ, ∫⁻ p, ‖(|μ| * ‖W_pos p‖) ^ (2 * n) / ((n.factorial : ℝ) ^ 2)‖ₑ ∂P ≤
          ∑' n : ℕ, ENNReal.ofReal ((|μ| * B_W) ^ (2 * n) / ((n.factorial : ℝ) ^ 2)) :=
        ENNReal.tsum_le_tsum fun n => by
          calc ∫⁻ p, ‖(|μ| * ‖W_pos p‖) ^ (2 * n) / ((n.factorial : ℝ) ^ 2)‖ₑ ∂P
              ≤ ∫⁻ _p, ENNReal.ofReal ((|μ| * B_W) ^ (2 * n) / ((n.factorial : ℝ) ^ 2)) ∂P :=
                lintegral_mono fun p => by
                  rw [Real.enorm_eq_ofReal (by positivity)]
                  exact ENNReal.ofReal_le_ofReal (hterm_le n p)
            _ = ENNReal.ofReal ((|μ| * B_W) ^ (2 * n) / ((n.factorial : ℝ) ^ 2)) := by
                rw [lintegral_const, measure_univ, mul_one]
      refine ne_of_lt (lt_of_le_of_lt hne ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_even_div_fac_sq (|μ| * B_W))]
      exact ENNReal.ofReal_lt_top)
  rw [hswap]
  refine mul_le_mul_of_nonneg_left (le_of_eq (tsum_congr fun n => ?_)) (by norm_num)
  rw [show (fun p => (|μ| * ‖W_pos p‖) ^ (2 * n) / ((n.factorial : ℝ) ^ 2)) =
    fun p => (|μ| ^ (2 * n) / ((n.factorial : ℝ) ^ 2)) * ‖W_pos p‖ ^ (2 * n) from funext fun _ => by rw [mul_pow]; ring,
    integral_const_mul, hmom n]

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
