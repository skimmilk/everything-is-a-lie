/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1NoMassGap.BoxHodgeFactorization

/-!
# Exact Master Field-Strength Variance Identity & Universal Lower Bound on `Λ_L`

Differentiates the exact tree-gauge Hodge factorization `boxVillainSourceZ_div_eq` twice at
`ε = 0` and equates it with the Schwinger–Dyson identity `hasDerivAt_boxVillainSourceZ_deriv_zero`
to obtain the exact decomposition of the Villain field-strength variance on every free-boundary
box `Λ_L`:

1. `boxFieldQuadExpect_eq_hodge_monopole`: for EVERY `β > 0`, box `Λ_L`, and real 2-form `f`:
   `boxFieldQuadExpect L β f = (1 / β) ‖f_∥‖₂² - ∑_p f_p² ⟨Var_p⟩ + 4π² 𝔼_mon[⟨ρ, G₃ d₂ f⟩²]`.
2. `boxFieldQuadExpect_ge_long_sub_condVar`: for EVERY `β ≥ 1`,
   `(1 / β) ‖f_∥‖₂² - condVarExpectBound β * ‖f‖₂² ≤ boxFieldQuadExpect L β f`.
-/

open scoped Real BigOperators Topology
open MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1NoMassGap

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

private lemma hasDerivAt_cosh_mul (c y : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cosh (s * c)) (c * Real.sinh (y * c)) y := by
  have hEq : (fun s : ℝ => Real.cosh (s * c)) = fun s => (Real.exp (s * c) + Real.exp (-(s * c))) / 2 :=
    funext fun s => Real.cosh_eq (s * c)
  rw [hEq, Real.sinh_eq]
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (s * c)) (Real.exp (y * c) * (1 * c)) y :=
    ((hasDerivAt_id y).mul_const c).exp
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(s * c))) (Real.exp (-(y * c)) * (-(1 * c))) y :=
    ((hasDerivAt_id y).mul_const c).neg.exp
  exact ((h1.add h2).div_const 2).congr_deriv (by ring)

private lemma hasDerivAt_sinh_mul (c y : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sinh (s * c)) (c * Real.cosh (y * c)) y := by
  have hEq : (fun s : ℝ => Real.sinh (s * c)) = fun s => (Real.exp (s * c) - Real.exp (-(s * c))) / 2 :=
    funext fun s => Real.sinh_eq (s * c)
  rw [hEq, Real.cosh_eq]
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (s * c)) (Real.exp (y * c) * (1 * c)) y :=
    ((hasDerivAt_id y).mul_const c).exp
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(s * c))) (Real.exp (-(y * c)) * (-(1 * c))) y :=
    ((hasDerivAt_id y).mul_const c).neg.exp
  exact ((h1.sub h2).div_const 2).congr_deriv (by ring)

/-- **Exact Master Field-Strength Variance Identity (Valid at EVERY `β > 0`, EVERY box `Λ_L`,
and EVERY real 2-form `f`):**
`⟨(E, f)²⟩_{Λ_L, β} = (1 / β) ‖f_∥‖₂² - ∑_p f_p² ⟨Var_p⟩_{Λ_L, β} + 4π² 𝔼_mon[⟨ρ, G₃ d₂ f⟩²]`. -/
theorem boxFieldQuadExpect_eq_hodge_monopole (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] {β : ℝ} (hβ : 0 < β)
    (f : BCochain ℝ L 2) :
    boxFieldQuadExpect L β f =
      (1 / β) * bDot ℝ (boxLongProj L f) (boxLongProj L f) -
        (∑ p : BoxCell L 2, (f p) ^ 2 * boxCondVarExpect L β p) +
        4 * Real.pi ^ 2 * monopoleQuadMoment L β f := by
  let K3 := { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 }
  let w (ρ : K3) : ℝ := Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)))
  let a (ρ : K3) : ℝ := 2 * Real.pi * β * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))
  let F (ε : ℝ) : ℝ := ∑' ρ : K3, w ρ * Real.cosh (ε * a ρ)
  let F' (ε : ℝ) : ℝ := ∑' ρ : K3, w ρ * (a ρ * Real.sinh (ε * a ρ))
  let F'' (ε : ℝ) : ℝ := ∑' ρ : K3, w ρ * ((a ρ) ^ 2 * Real.cosh (ε * a ρ))
  have hDom : ∀ (k : ℕ), ∃ u : K3 → ℝ, Summable u ∧ ∀ (ρ : K3) (ε : ℝ), |ε| ≤ 2 →
      w ρ * (|a ρ| ^ k * Real.exp (2 * |a ρ|)) ≤ u ρ := fun k => by
    let Q := bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f)
    let c : ℝ := Real.pi ^ 2 * β / 2
    have hc : 0 < c := by positivity
    let M : ℝ := 2 * Real.pi * β * Real.sqrt Q + 1
    let C : ℝ := (2 * M) ^ k * (1 + (k.factorial : ℝ) / c ^ k) * Real.exp (8 * β * Q)
    refine ⟨fun ρ => C * Real.exp (-2 * Real.pi ^ 2 * (β / 2) * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))),
      (summable_monopole_weight L (half_pos hβ)).mul_left C, fun ρ _ _ => ?_⟩
    set r : ℝ := inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))
    have hr0 : 0 ≤ r := (mul_nonneg (by norm_num) (real_inner_self_nonneg (x := intToW3 ρ))).trans (inner_op3Inv_ge L _)
    have hA_le : |a ρ| ≤ M * Real.sqrt r := by
      have hSq : |a ρ| ^ 2 ≤ (2 * Real.pi * β * Real.sqrt Q * Real.sqrt r) ^ 2 := by
        rw [sq_abs]
        have hL : (a ρ) ^ 2 = (4 * Real.pi ^ 2 * β ^ 2) * (inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) ^ 2 := by
          dsimp only [a]; ring
        have hR : (2 * Real.pi * β * Real.sqrt Q * Real.sqrt r) ^ 2 = (4 * Real.pi ^ 2 * β ^ 2) * (r * Q) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (bDot_nonneg _), Real.sq_sqrt hr0]; ring
        rw [hL, hR]; exact mul_le_mul_of_nonneg_left (inner_op3Inv_bd2_sq_le L f ρ) (by positivity)
      exact (le_of_sq_le_sq hSq (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (Real.sqrt_nonneg _))
    have hExpA : 2 * |a ρ| ≤ (Real.pi ^ 2 * β / 2) * r + 8 * β * Q := by
      have hSq : (2 * |a ρ|) ^ 2 ≤ ((Real.pi ^ 2 * β / 2) * r + 8 * β * Q) ^ 2 := by
        rw [mul_pow, sq_abs]
        have hL : 2 ^ 2 * (a ρ) ^ 2 = (16 * Real.pi ^ 2 * β ^ 2) * (inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) ^ 2 := by
          dsimp only [a]; ring
        have h1 : 2 ^ 2 * (a ρ) ^ 2 ≤ 4 * ((Real.pi ^ 2 * β / 2) * r) * (8 * β * Q) := by
          rw [hL]
          exact (mul_le_mul_of_nonneg_left (inner_op3Inv_bd2_sq_le L f ρ) (by positivity)).trans_eq (by ring)
        nlinarith [sq_nonneg ((Real.pi ^ 2 * β / 2) * r - 8 * β * Q)]
      exact le_of_sq_le_sq hSq (add_nonneg (by positivity) (mul_nonneg (by positivity) (bDot_nonneg _)))
    have hPowA : |a ρ| ^ k ≤ (2 * M) ^ k * (1 + (k.factorial : ℝ) / c ^ k) * Real.exp (c * r) := by
      have hsr : Real.sqrt r ≤ 1 + r := by nlinarith [sq_nonneg (Real.sqrt r - 1), Real.sq_sqrt hr0]
      have hExpR : (c * r) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * r) :=
        Real.pow_div_factorial_le_exp (c * r) (by positivity) k
      have hRk : r ^ k ≤ ((k.factorial : ℝ) / c ^ k) * Real.exp (c * r) := by
        rw [mul_pow, div_le_iff₀ (by positivity)] at hExpR
        have h2 : r ^ k ≤ ((k.factorial : ℝ) * Real.exp (c * r)) / c ^ k := by rw [le_div_iff₀' (by positivity)]; linarith
        simpa [div_mul_eq_mul_div] using h2
      have hBin : (1 + r) ^ k ≤ 2 ^ k * (1 + r ^ k) := by
        by_cases hr1 : r ≤ 1
        · calc (1 + r) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
            _ = 2 ^ k * 1 := (mul_one _).symm
            _ ≤ 2 ^ k * (1 + r ^ k) := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hr0 k]) (by positivity)
        · push Not at hr1
          calc (1 + r) ^ k ≤ (2 * r) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
            _ = 2 ^ k * r ^ k := mul_pow _ _ _
            _ ≤ 2 ^ k * (1 + r ^ k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h1e : (1 : ℝ) ≤ Real.exp (c * r) := Real.one_le_exp (by positivity)
      calc |a ρ| ^ k ≤ (M * (1 + r)) ^ k := pow_le_pow_left₀ (abs_nonneg _) (hA_le.trans (mul_le_mul_of_nonneg_left hsr (by positivity))) k
        _ = M ^ k * (1 + r) ^ k := mul_pow _ _ _
        _ ≤ M ^ k * (2 ^ k * (1 + r ^ k)) := mul_le_mul_of_nonneg_left hBin (by positivity)
        _ = (2 * M) ^ k * (1 + r ^ k) := by rw [mul_pow]; ring
        _ ≤ (2 * M) ^ k * (1 * Real.exp (c * r) + ((k.factorial : ℝ) / c ^ k) * Real.exp (c * r)) :=
            mul_le_mul_of_nonneg_left (add_le_add (by linarith) hRk) (by positivity)
        _ = _ := by ring
    have hExpComb : w ρ * (Real.exp (c * r) * Real.exp ((Real.pi ^ 2 * β / 2) * r + 8 * β * Q)) =
        Real.exp (8 * β * Q) * Real.exp (-2 * Real.pi ^ 2 * (β / 2) * r) := by
      dsimp only [w, c]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc w ρ * (|a ρ| ^ k * Real.exp (2 * |a ρ|))
        ≤ w ρ * (((2 * M) ^ k * (1 + (k.factorial : ℝ) / c ^ k) * Real.exp (c * r)) *
            Real.exp ((Real.pi ^ 2 * β / 2) * r + 8 * β * Q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hPowA (Real.exp_le_exp.mpr hExpA) (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le
      _ = ((2 * M) ^ k * (1 + (k.factorial : ℝ) / c ^ k)) *
            (w ρ * (Real.exp (c * r) * Real.exp ((Real.pi ^ 2 * β / 2) * r + 8 * β * Q))) := by ring
      _ = C * Real.exp (-2 * Real.pi ^ 2 * (β / 2) * r) := by rw [hExpComb]; dsimp only [C]; ring
  have hF1 : ∀ ε : ℝ, |ε| ≤ 1 / 2 → HasDerivAt F (F' ε) ε := fun ε hε => by
    obtain ⟨u, hu, hB⟩ := hDom 1
    refine hasDerivAt_tsum_local (g := fun ρ s => w ρ * Real.cosh (s * a ρ))
      (g' := fun ρ s => w ρ * (a ρ * Real.sinh (s * a ρ))) (x₀ := ε) hu
      (fun ρ y _ => (hasDerivAt_cosh_mul (a ρ) y).const_mul (w ρ))
      (fun ρ y hy => by
        have hy2 : |y| ≤ 2 := by have := abs_add_le (y - ε) ε; simp only [sub_add_cancel] at this; linarith
        have hSinh : |Real.sinh (y * a ρ)| ≤ Real.exp (2 * |a ρ|) := by
          rw [Real.sinh_eq]
          have h1 : |y * a ρ| ≤ 2 * |a ρ| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hy2 (abs_nonneg _)
          have h2 : |Real.exp (y * a ρ) - Real.exp (-(y * a ρ))| ≤ Real.exp (2 * |a ρ|) + Real.exp (2 * |a ρ|) := by
            calc _ ≤ |Real.exp (y * a ρ)| + |Real.exp (-(y * a ρ))| := abs_sub _ _
              _ = Real.exp (y * a ρ) + Real.exp (-(y * a ρ)) := by rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
              _ ≤ Real.exp (2 * |a ρ|) + Real.exp (2 * |a ρ|) := add_le_add (Real.exp_le_exp.mpr ((le_abs_self _).trans h1))
                  (Real.exp_le_exp.mpr ((neg_le_abs _).trans h1))
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc w ρ * (|a ρ| * |Real.sinh (y * a ρ)|)
            ≤ w ρ * (|a ρ| ^ 1 * Real.exp (2 * |a ρ|)) := by
              rw [pow_one]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSinh (abs_nonneg _)) (Real.exp_pos _).le
          _ ≤ u ρ := hB ρ y hy2)
      ((summable_monopole_cosh L hβ f ε).congr fun ρ => by dsimp only [w, a]; congr 2; ring)
  have hF2 : HasDerivAt F' (F'' 0) 0 := by
    obtain ⟨u, hu, hB⟩ := hDom 2
    refine hasDerivAt_tsum_local (g := fun ρ s => w ρ * (a ρ * Real.sinh (s * a ρ)))
      (g' := fun ρ s => w ρ * ((a ρ) ^ 2 * Real.cosh (s * a ρ))) (x₀ := 0) hu
      (fun ρ y _ => (((hasDerivAt_sinh_mul (a ρ) y).const_mul (a ρ)).const_mul (w ρ)).congr_deriv (by ring))
      (fun ρ y hy => by
        have hy2 : |y| ≤ 2 := by
          have hy1 : |y| ≤ 1 := by simpa using hy
          linarith
        have hCosh : |Real.cosh (y * a ρ)| ≤ Real.exp (2 * |a ρ|) := by
          rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
          have h1 : |y * a ρ| ≤ 2 * |a ρ| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hy2 (abs_nonneg _)
          have := Real.exp_le_exp.mpr ((le_abs_self (y * a ρ)).trans h1)
          have := Real.exp_le_exp.mpr ((neg_le_abs (y * a ρ)).trans h1); linarith
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _), ← sq_abs (a ρ)]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCosh (sq_nonneg _)) (Real.exp_pos _).le).trans (hB ρ y hy2))
      (by simp only [zero_mul, Real.sinh_zero, mul_zero]; exact summable_zero)
  let G (ε : ℝ) : ℝ := Real.exp (-(β / 2) * ε ^ 2 * bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f))
  let G' (ε : ℝ) : ℝ := (-β * ε * bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f)) * G ε
  have hG1 : ∀ ε : ℝ, HasDerivAt G (G' ε) ε := fun ε => by
    have h1 : HasDerivAt (fun s : ℝ => -(β / 2) * s ^ 2 * bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f))
        (-β * ε * bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f)) ε :=
      ((((hasDerivAt_id ε).pow 2).const_mul (-(β / 2))).mul_const _).congr_deriv (by simp only [id_eq]; ring)
    exact ((Real.hasDerivAt_exp _).comp ε h1).congr_deriv (by ring)
  have hG2 : HasDerivAt G' (-β * bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f)) 0 := by
    have hLin : HasDerivAt (fun s : ℝ => -β * s * bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f))
        (-β * bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (-β)).mul_const _).congr_deriv (by ring)
    refine (hLin.mul (hG1 0)).congr_deriv ?_
    simp only [G, G', zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, Real.exp_zero]; ring
  have hEqFun : (fun ε : ℝ => boxVillainSourceZ L β f ε / boxVillainZ L β) =
      fun ε => G ε * (F ε / monopoleZ L β) := funext fun ε => by
    rw [boxVillainSourceZ_div_eq L hβ f ε]; dsimp only [G, F, w, a]
    congr 2; exact tsum_congr fun ρ => by congr 2; ring
  have hDeriv1Eq : (fun ε => G' ε * (F ε / monopoleZ L β) + G ε * (F' ε / monopoleZ L β)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε => (∫ A : BoxConfig4D L, boxVillainSourceWeightDeriv L β f ε A ∂(μBox4D L)) / boxVillainZ L β := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hε' : |ε| ≤ 1 / 2 := (by simpa [Real.dist_eq] using hε : |ε| < 1 / 2).le
    have hL : HasDerivAt (fun s => boxVillainSourceZ L β f s / boxVillainZ L β)
        ((∫ A : BoxConfig4D L, boxVillainSourceWeightDeriv L β f ε A ∂(μBox4D L)) / boxVillainZ L β) ε :=
      (hasDerivAt_boxVillainSourceZ L hβ f ε).div_const _
    have hR : HasDerivAt (fun s => G s * (F s / monopoleZ L β))
        (G' ε * (F ε / monopoleZ L β) + G ε * (F' ε / monopoleZ L β)) ε :=
      (hG1 ε).mul ((hF1 ε hε').div_const _)
    rw [hEqFun] at hL; exact hR.unique hL
  have hD2L : HasDerivAt (fun ε => (∫ A : BoxConfig4D L, boxVillainSourceWeightDeriv L β f ε A ∂(μBox4D L)) / boxVillainZ L β)
      (β ^ 2 * boxFieldQuadExpect L β f - β * bDot ℝ f f +
        β ^ 2 * ∑ p : BoxCell L 2, (f p) ^ 2 * boxCondVarExpect L β p) 0 := by
    have h := (hasDerivAt_boxVillainSourceZ_deriv_zero L hβ f).div_const (boxVillainZ L β)
    exact h.congr_deriv (mul_div_cancel_left₀ _ (boxVillainZ_pos L hβ).ne')
  have hD2R : HasDerivAt (fun ε => G' ε * (F ε / monopoleZ L β) + G ε * (F' ε / monopoleZ L β))
      (-β * bDot ℝ (boxTransverseProj L f) (boxTransverseProj L f) + F'' 0 / monopoleZ L β) 0 := by
    have h1 := hG2.mul ((hF1 0 (by norm_num)).div_const (monopoleZ L β))
    have h2 := (hG1 0).mul (hF2.div_const (monopoleZ L β))
    refine (h1.add h2).congr_deriv ?_
    have hF0 : F 0 = monopoleZ L β := by simp [F, w, monopoleZ]; rfl
    have hF'0 : F' 0 = 0 := by simp [F']
    have hG0 : G 0 = 1 := by simp [G]
    have hG'0 : G' 0 = 0 := by simp [G']
    rw [hF0, hF'0, hG0, hG'0, div_self (monopoleZ_pos L hβ).ne']; ring
  have hEq2 := (hD2L.congr_of_eventuallyEq hDeriv1Eq).unique hD2R
  have hF''0 : F'' 0 / monopoleZ L β = 4 * Real.pi ^ 2 * β ^ 2 * monopoleQuadMoment L β f := by
    unfold monopoleQuadMoment; dsimp only [F'', w, a]
    simp only [zero_mul, Real.cosh_zero, mul_one]
    have hPull : (∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        (2 * Real.pi * β * inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) ^ 2) =
        (4 * Real.pi ^ 2 * β ^ 2) * ∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
          (inner ℝ (intToW3 ρ) (op3Inv L (bd2ToW3 L f))) ^ 2 := by
      rw [← tsum_mul_left]; exact tsum_congr fun ρ => by ring
    rw [hPull]; ring
  rw [hF''0, bDot_eq_long_add_transverse L f] at hEq2
  field_simp [hβ.ne']; nlinarith

/-- **Universal Finite-Box Lower Bound (`∀ β ≥ 1`):**
`(1 / β) ‖f_∥‖₂² - condVarExpectBound β * ‖f‖₂² ≤ boxFieldQuadExpect L β f`. -/
theorem boxFieldQuadExpect_ge_long_sub_condVar (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {β : ℝ} (hβ : 1 ≤ β) (f : BCochain ℝ L 2) :
    (1 / β) * bDot ℝ (boxLongProj L f) (boxLongProj L f) - condVarExpectBound β * bDot ℝ f f ≤
      boxFieldQuadExpect L β f := by
  have hβPos : 0 < β := by linarith
  rw [boxFieldQuadExpect_eq_hodge_monopole L hβPos f]
  have hMon : 0 ≤ 4 * Real.pi ^ 2 * monopoleQuadMoment L β f :=
    mul_nonneg (by positivity) (monopoleQuadMoment_nonneg L hβPos f)
  have hVar : (∑ p : BoxCell L 2, (f p) ^ 2 * boxCondVarExpect L β p) ≤ condVarExpectBound β * bDot ℝ f f := by
    calc ∑ p : BoxCell L 2, (f p) ^ 2 * boxCondVarExpect L β p
        ≤ ∑ p : BoxCell L 2, (f p) ^ 2 * condVarExpectBound β :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (boxCondVarExpect_le L hβ p) (sq_nonneg _)
      _ = condVarExpectBound β * bDot ℝ f f := by
          rw [← Finset.sum_mul, mul_comm]; congr 1; unfold bDot
          exact Finset.sum_congr rfl fun p _ => sq (f p)
  linarith

end
end SymmetryPhysics.LatticeGauge.U1NoMassGap
