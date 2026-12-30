/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.WightmanTubeAndJost
import SymmetryPhysics.Spacetime.Wigner.InducedRepresentations

/-!
# Haag's `SO⁺(1, 3)`-Orbit Geometry for `m ≤ 3` & `m = 4` Obstruction Witness

Establishes the exact Lorentz-geometric mechanism underlying Haag's theorem in 4D Minkowski space:

1. **4D Minkowski Hodge Normal (`minkNormal3`):**
   Constructs `minkNormal3 (ξ : Fin 3 → Momentum) : Momentum` via the 4×4 determinant
   `η_{μμ} det ![e_μ, ξ₀, ξ₁, ξ₂]`, proving `minkDot (minkNormal3 ξ) (ξ k) = 0` for all `k : Fin 3`
   and `minkNormal3 ![e₁, e₂, e₃] = e₀ ∈ OpenForwardCone`.
2. **Haag's `SO⁺(1, 3)`-Orbit Theorem for `m ≤ 3` (`exists_open_jost_orbit_t0`):**
   For every `m ≤ 3` (corresponding to `n = m + 1 ∈ {1, 2, 3, 4}` spacetime points), constructs a
   nonempty open subset `U` of real Jost configurations in `ExtendedTube m` such that every `ξ ∈ U`
   can be Lorentz-transformed by some `A ∈ SL(2, ℂ)` into the equal-time hyperplane `t = 0` while
   remaining a Jost point.
3. **`n = 5` (`m = 4`) Geometric Obstruction Witness (`exists_jost_four_not_coplanar`):**
   Exhibits an explicit 4-vector real Jost configuration `ξ₄` (spanning all of `ℝ^{1,3}`) that
   cannot be moved into the `t = 0` hyperplane by any `A ∈ SL(2, ℂ)`, witnessing why equal-time
   coincidence + Lorentz covariance directly determines `W_n` for `n ≤ 4` while `n ≥ 5` requires
   additional input (such as Jost–Schroer).
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
open Matrix Topology

noncomputable section

/-! ### Section 1: 4D Minkowski Hodge Normal `*(ξ₀ ∧ ξ₁ ∧ ξ₂)` -/

/-- 4D Minkowski Hodge normal `*(ξ₀ ∧ ξ₁ ∧ ξ₂)` of three 4-vectors `ξ : Fin 3 → Momentum`,
satisfying `minkDot (minkNormal3 ξ) (ξ k) = 0` for all `k : Fin 3`. -/
def minkNormal3 (ξ : Fin 3 → Momentum) : Momentum :=
  fun μ => etaDiag μ * Matrix.det (Matrix.of ![Pi.single μ (1 : ℝ), ξ 0, ξ 1, ξ 2])

private lemma det_row0_expand (ξ : Fin 3 → Momentum) (v : Momentum) :
    Matrix.det (Matrix.of ![v, ξ 0, ξ 1, ξ 2]) =
      ∑ μ : Fin 4, v μ * Matrix.det (Matrix.of ![Pi.single μ (1 : ℝ), ξ 0, ξ 1, ξ 2]) := by
  have hexp (w : Momentum) :
      Matrix.det (Matrix.of ![w, ξ 0, ξ 1, ξ 2]) =
        ∑ μ : Fin 4, (-1 : ℝ) ^ (μ : ℕ) * w μ *
          Matrix.det ((Matrix.of ![w, ξ 0, ξ 1, ξ 2]).submatrix Fin.succ μ.succAbove) := by
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun μ _ => rfl
  have hsub_eq (w₁ w₂ : Momentum) (μ : Fin 4) :
      (Matrix.of ![w₁, ξ 0, ξ 1, ξ 2]).submatrix Fin.succ μ.succAbove =
        (Matrix.of ![w₂, ξ 0, ξ 1, ξ 2]).submatrix Fin.succ μ.succAbove := by
    ext i j; fin_cases i <;> rfl
  rw [hexp v]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hexp (Pi.single μ (1 : ℝ)), Finset.sum_eq_single μ]
  · simp only [Pi.single_eq_same, mul_one]
    rw [hsub_eq (Pi.single μ (1 : ℝ)) v μ]; ring
  · intro ν _ hν; simp [Pi.single_eq_of_ne hν]
  · intro h; exact (h (Finset.mem_univ μ)).elim

lemma minkDot_minkNormal3 (ξ : Fin 3 → Momentum) (v : Momentum) :
    minkDot (minkNormal3 ξ) v = Matrix.det (Matrix.of ![v, ξ 0, ξ 1, ξ 2]) := by
  rw [det_row0_expand]
  have he0 : etaDiag 0 = 1 := rfl
  have he1 : etaDiag 1 = -1 := rfl
  have he2 : etaDiag 2 = -1 := rfl
  have he3 : etaDiag 3 = -1 := rfl
  simp only [minkDot, minkNormal3, Fin.sum_univ_four, he0, he1, he2, he3]
  ring

lemma minkDot_minkNormal3_self (ξ : Fin 3 → Momentum) (k : Fin 3) :
    minkDot (minkNormal3 ξ) (ξ k) = 0 := by
  rw [minkDot_minkNormal3]
  refine Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := k.succ) (Fin.succ_ne_zero k).symm ?_
  fin_cases k <;> rfl

lemma continuous_minkNormal3 : Continuous minkNormal3 := by
  refine continuous_pi fun μ => continuous_const.mul ?_
  have hmat : Continuous fun ξ : Fin 3 → Momentum =>
      Matrix.of ![Pi.single μ (1 : ℝ), ξ 0, ξ 1, ξ 2] :=
    continuous_pi fun i => continuous_pi fun j => by
      fin_cases i
      · exact continuous_const
      · exact (continuous_apply j).comp (continuous_apply 0)
      · exact (continuous_apply j).comp (continuous_apply 1)
      · exact (continuous_apply j).comp (continuous_apply 2)
  exact hmat.matrix_det

/-! ### Section 2: Haag's `SO⁺(1, 3)`-Orbit Theorem for `m ≤ 3` -/

private def stdSpatialBasis (m : ℕ) (hm : m ≤ 3) : Fin m → Momentum :=
  fun k => Pi.single ⟨k.1 + 1, by omega⟩ (1 : ℝ)

private def padTo3 {m : ℕ} (ξ : Fin m → Momentum) : Fin 3 → Momentum :=
  fun j => if hj : j.1 < m then ξ ⟨j.1, hj⟩ else Pi.single j.succ (1 : ℝ)

private lemma continuous_padTo3 {m : ℕ} : Continuous (padTo3 (m := m)) :=
  continuous_pi fun j => by
    unfold padTo3
    split_ifs with hj
    · exact continuous_apply (⟨j.1, hj⟩ : Fin m)
    · exact continuous_const

private lemma minkNormal3_padTo3_std {m : ℕ} (hm : m ≤ 3) :
    minkNormal3 (padTo3 (stdSpatialBasis m hm)) = ![1, 0, 0, 0] := by
  have hpad (j : Fin 3) : padTo3 (stdSpatialBasis m hm) j = Pi.single j.succ (1 : ℝ) := by
    unfold padTo3 stdSpatialBasis
    split_ifs with hj <;> rfl
  ext μ
  unfold minkNormal3
  rw [hpad 0, hpad 1, hpad 2]
  fin_cases μ
  · have h1 : Matrix.of ![Pi.single (0 : Fin 4) (1 : ℝ), Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    simp [etaDiag, h1]
  · have h0 : Matrix.det (Matrix.of ![Pi.single (1 : Fin 4) (1 : ℝ), Pi.single 1 1, Pi.single 2 1, Pi.single 3 1]) = 0 :=
      Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := 1) (by decide) rfl
    simp [h0]
  · have h0 : Matrix.det (Matrix.of ![Pi.single (2 : Fin 4) (1 : ℝ), Pi.single 1 1, Pi.single 2 1, Pi.single 3 1]) = 0 :=
      Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := 2) (by decide) rfl
    simp [h0]
  · have h0 : Matrix.det (Matrix.of ![Pi.single (3 : Fin 4) (1 : ℝ), Pi.single 1 1, Pi.single 2 1, Pi.single 3 1]) = 0 :=
      Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := 3) (by decide) rfl
    simp [h0]

private lemma isJostPoint_stdSpatialBasis {m : ℕ} (hm : m ≤ 3) :
    IsJostPoint m (stdSpatialBasis m hm) := by
  intro c hc ⟨k₀, hk₀⟩
  set s : Momentum := ∑ k : Fin m, c k • stdSpatialBasis m hm k
  have hs0 : s 0 = 0 := by
    simp only [s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdSpatialBasis]
    exact Finset.sum_eq_zero fun k _ => by
      have hne : (0 : Fin 4) ≠ ⟨k.1 + 1, by omega⟩ := fun h => by
        have hv := congr_arg Fin.val h; exact Nat.succ_ne_zero k.1 hv.symm
      rw [Pi.single_eq_of_ne hne, mul_zero]
  have hsk₀ : s ⟨k₀.1 + 1, by omega⟩ = c k₀ := by
    simp only [s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdSpatialBasis]
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk
      have hne : (⟨k₀.1 + 1, by omega⟩ : Fin 4) ≠ ⟨k.1 + 1, by omega⟩ := fun h => by
        have hv := congr_arg Fin.val h
        exact hk (Fin.ext (Nat.succ.inj hv.symm))
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro h; exact (h (Finset.mem_univ k₀)).elim
  have hpos : 0 < s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 := by
    have hk_sq : 0 < s ⟨k₀.1 + 1, by omega⟩ ^ 2 := by rw [hsk₀]; exact sq_pos_of_pos hk₀
    have hk0_lt : k₀.1 < 3 := lt_of_lt_of_le k₀.2 hm
    have hidx : k₀.1 = 0 ∨ k₀.1 = 1 ∨ k₀.1 = 2 := by omega
    rcases hidx with h0 | h1 | h2
    · have : (⟨k₀.1 + 1, by omega⟩ : Fin 4) = 1 := Fin.ext (by simp [h0])
      rw [this] at hk_sq; nlinarith [sq_nonneg (s 2), sq_nonneg (s 3)]
    · have : (⟨k₀.1 + 1, by omega⟩ : Fin 4) = 2 := Fin.ext (by simp [h1])
      rw [this] at hk_sq; nlinarith [sq_nonneg (s 1), sq_nonneg (s 3)]
    · have : (⟨k₀.1 + 1, by omega⟩ : Fin 4) = 3 := Fin.ext (by simp [h2])
      rw [this] at hk_sq; nlinarith [sq_nonneg (s 1), sq_nonneg (s 2)]
  simp only [minkowskiQuad, hs0]
  linarith

/-- **Haag's `SO⁺(1, 3)`-Orbit Theorem for `m ≤ 3`:**
For every `m ≤ 3` (`n = m + 1 ∈ {1, 2, 3, 4}`), there is a nonempty open subset `U` of real
configurations in `ExtendedTube m` such that every `ξ ∈ U` can be rotated by some `A ∈ SL(2, ℂ)`
into the equal-time hyperplane `t = 0` while remaining a Jost point. -/
theorem exists_open_jost_orbit_t0 {m : ℕ} (hm : m ≤ 3) :
    ∃ U : Set (Fin m → Momentum), IsOpen U ∧ U.Nonempty ∧
      (∀ ξ ∈ U, ofRealConfig ξ ∈ Spacetime.WightmanTube.ExtendedTube m) ∧
      (∀ ξ ∈ U, ∃ A : SL2C,
        IsJostPoint m (fun k => sl2Act A (ξ k)) ∧ ∀ k : Fin m, sl2Act A (ξ k) 0 = 0) := by
  let U : Set (Fin m → Momentum) :=
    { ξ | ofRealConfig ξ ∈ Spacetime.WightmanTube.ExtendedTube m } ∩
    (fun ξ => minkNormal3 (padTo3 ξ)) ⁻¹' Spacetime.WightmanTube.ForwardCone
  refine ⟨U, (isOpen_realPoints_extendedTube m).inter
    (isOpen_forwardCone.preimage (continuous_minkNormal3.comp continuous_padTo3)),
    ⟨stdSpatialBasis m hm, (mem_extendedTube_iff_isJostPoint _).mpr (isJostPoint_stdSpatialBasis hm), by
      change minkNormal3 (padTo3 (stdSpatialBasis m hm)) ∈ Spacetime.WightmanTube.ForwardCone
      rw [minkNormal3_padTo3_std hm]
      exact ⟨by simp, by simp [minkowskiQuad]⟩⟩,
    fun ξ hξ => hξ.1, fun ξ hξ => ?_⟩
  set v : Momentum := minkNormal3 (padTo3 ξ)
  have hv : v ∈ Spacetime.WightmanTube.ForwardCone := hξ.2
  have hv_sq : 0 < minkNormSq v := by rw [minkNormSq_eq]; exact hv.2
  set mv : ℝ := Real.sqrt (minkNormSq v)
  have hmv_pos : 0 < mv := Real.sqrt_pos.mpr hv_sq
  let p_shell : MassShell mv := ⟨v, (Real.sq_sqrt hv_sq.le).symm, hv.1⟩
  let B : SL2C := massiveBoost hmv_pos p_shell
  have hB : sl2Act B (massiveRep mv) = v := sl2Act_massiveBoost hmv_pos p_shell
  refine ⟨B⁻¹, ?_, fun k => ?_⟩
  · intro c hc hpos
    have hlin : ∑ k : Fin m, c k • sl2Act B⁻¹ (ξ k) = sl2Act B⁻¹ (∑ k : Fin m, c k • ξ k) := by
      have hsum : ∀ s : Finset (Fin m), sl2Act B⁻¹ (∑ k ∈ s, c k • ξ k) =
          ∑ k ∈ s, c k • sl2Act B⁻¹ (ξ k) := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simp [sl2Act_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, sl2Act_add, sl2Act_smul, ih, Finset.sum_insert ha]
      exact (hsum Finset.univ).symm
    rw [hlin, show minkowskiQuad (sl2Act B⁻¹ _) = minkNormSq (sl2Act B⁻¹ _) from (minkNormSq_eq _).symm,
      sl2Act_preserves_minkNormSq, minkNormSq_eq]
    exact ((mem_extendedTube_iff_isJostPoint ξ).mp hξ.1) c hc hpos
  · have hv_orth : minkDot v (ξ k) = 0 := by
      have hk3 : k.1 < 3 := lt_of_lt_of_le k.2 hm
      have hpad_k : padTo3 ξ ⟨k.1, hk3⟩ = ξ k := by simp [padTo3, k.2]
      rw [← hpad_k]; exact minkDot_minkNormal3_self (padTo3 ξ) ⟨k.1, hk3⟩
    have hBinv_v : sl2Act B⁻¹ v = massiveRep mv := by
      rw [← hB, ← sl2Act_mul, inv_mul_cancel, sl2Act_one]
    have hdot : minkDot (massiveRep mv) (sl2Act B⁻¹ (ξ k)) = 0 := by
      rw [← hBinv_v, sl2Act_preserves_minkDot, hv_orth]
    have hmv_mul : mv * sl2Act B⁻¹ (ξ k) 0 = 0 := by simpa [minkDot, massiveRep] using hdot
    exact (mul_eq_zero.mp hmv_mul).resolve_left hmv_pos.ne'

/-! ### Section 3: `n = 5` (`m = 4`) Geometric Obstruction Witness -/

/-- **Geometric Obstruction at `n = 5` (`m = 4` difference vectors):**
Exhibits an explicit 4-vector real Jost configuration `ξ₄` (spanning all of `ℝ^{1,3}`) that
cannot be rotated into the `t = 0` hyperplane by any `A ∈ SL(2, ℂ)`. -/
theorem exists_jost_four_not_coplanar :
    ∃ ξ : Fin 4 → Momentum, IsJostPoint 4 ξ ∧
      ¬ ∃ A : SL2C, ∀ k : Fin 4, sl2Act A (ξ k) 0 = 0 := by
  let ξ : Fin 4 → Momentum :=
    ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1 / 2, 1, 1, 1]]
  refine ⟨ξ, ?_, ?_⟩
  · intro c hc ⟨k₀, hk₀⟩
    set w : Momentum := ![c 3 / 2, c 0 + c 3, c 1 + c 3, c 2 + c 3]
    have hs : ∑ k : Fin 4, c k • ξ k = w := by
      ext μ; simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, ξ, w]
      fin_cases μ <;> (simp; try ring)
    rw [hs]
    have hw0 : w 0 = c 3 / 2 := rfl
    have hw1 : w 1 = c 0 + c 3 := rfl
    have hw2 : w 2 = c 1 + c 3 := rfl
    have hw3 : w 3 = c 2 + c 3 := rfl
    simp only [minkowskiQuad, hw0, hw1, hw2, hw3]
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
    have hpos : 0 < c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 := by
      have hle : c k₀ ^ 2 ≤ ∑ k : Fin 4, c k ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k₀)
      rw [Fin.sum_univ_four] at hle
      linarith [sq_pos_of_pos hk₀]
    nlinarith [mul_nonneg h3 h0, mul_nonneg h3 h1, mul_nonneg h3 h2]
  · rintro ⟨A, hA⟩
    let u : Momentum := sl2Act A⁻¹ ![1, 0, 0, 0]
    have hu_dot (k : Fin 4) : minkDot u (ξ k) = 0 := by
      change minkDot (sl2Act A⁻¹ ![1, 0, 0, 0]) (ξ k) = 0
      have h := minkDot_sl2Act_left A⁻¹ ![1, 0, 0, 0] (ξ k)
      rw [inv_inv] at h
      rw [h]; simpa [minkDot] using hA k
    have h1 : u 1 = 0 := by have := hu_dot 0; simp [minkDot, ξ] at this; linarith
    have h2 : u 2 = 0 := by have := hu_dot 1; simp [minkDot, ξ] at this; linarith
    have h3 : u 3 = 0 := by have := hu_dot 2; simp [minkDot, ξ] at this; linarith
    have h0 : u 0 = 0 := by have := hu_dot 3; simp [minkDot, ξ, h1, h2, h3] at this; linarith
    have hnorm : minkNormSq u = 1 := by
      change minkNormSq (sl2Act A⁻¹ ![1, 0, 0, 0]) = 1
      rw [sl2Act_preserves_minkNormSq]; simp [minkNormSq_eq]
    have hnorm0 : minkNormSq u = 0 := by simp [minkNormSq_eq, h0, h1, h2, h3]
    linarith

end
end SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D
