/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11Reps
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Hardy Decomposition & Limits of Discrete Series `D_{1/2}^±` of `SU(1, 1)`

1. Uniform holomorphic polynomial approximation `su11_holomorphic_cocycle_uniform_poly` for
   `(su11Denom A z)^{-n} (su11Act A z)^k` on the closed unit disk `‖z‖ ≤ 1`.
2. Hardy-space orthogonal decomposition `P_0^{1/2} = SU11HardyPos ⊕ SU11HardyNeg` inside
   `SU11CircleL2` (`su11Principal_zero_odd_decomp`), giving the strongly continuous unitary
   limit-of-discrete-series representations `su11LimitDiscretePosRep` (`D_{1/2}^+`) and
   `su11LimitDiscreteNegRep` (`D_{1/2}^-`).

Weighted Bergman discrete series `D_{n/2}^±` (`n ≥ 2`) are constructed in `TachyonicSU11Bergman`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal Topology Real
noncomputable section

/-! ### Section 1: Uniform Polynomial Approximation of `SU(1, 1)` Holomorphic Cocycle on `𝔻̄` -/

/-- On the closed unit disk `‖z‖ ≤ 1`, `(su11Denom A z)^{-n} (su11Act A z)^k` is a uniform limit of
holomorphic polynomials in `z`. -/
lemma su11_holomorphic_cocycle_uniform_poly (A : SU11) (n k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℕ → ℂ), ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖(su11Denom A z) ^ (-(n : ℤ)) * (su11Act A z) ^ k - ∑ m ∈ Finset.range N, c m * z ^ m‖ < ε := by
  set α : ℂ := A.1.1 0 0; set β : ℂ := A.1.1 0 1
  have h11 : A.1.1 1 1 = star α := (su11_entries_eq A).1
  have h10 : A.1.1 1 0 = star β := (su11_entries_eq A).2
  have hα_ge : 1 ≤ ‖α‖ := su11_one_le_norm_00 A
  have hα_ne : star α ≠ 0 := star_ne_zero.mpr (norm_pos_iff.mp (by linarith))
  set w : ℂ := -(star β / star α)
  have hw_lt : ‖w‖ < 1 := by
    rw [norm_neg, norm_div, norm_star, norm_star, div_lt_one (by linarith)]
    exact su11_norm_01_lt_00 A
  -- Geometric series `G_M(z) = (star α)⁻¹ ∑_{m<M} w^m z^m → (su11Denom A z)⁻¹` uniformly on `‖z‖ ≤ 1`
  let G (M : ℕ) (z : ℂ) : ℂ := (star α)⁻¹ * ∑ m ∈ Finset.range M, (w * z) ^ m
  have hG_err (M : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ‖(su11Denom A z)⁻¹ - G M z‖ ≤ ‖w‖ ^ M / (1 - ‖w‖) := by
    have h1wz : 1 - w * z ≠ 0 := by
      intro h0
      have : ‖w * z‖ = 1 := by rw [show w * z = 1 from (sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_mul] at this; nlinarith [norm_nonneg w, norm_nonneg z]
    have hden_eq : su11Denom A z = star α * (1 - w * z) := by
      simp only [su11Denom, mobiusDenom, h10, h11, w]; field_simp [hα_ne]; ring
    have hgeom : ∑ m ∈ Finset.range M, (w * z) ^ m = (1 - (w * z) ^ M) / (1 - w * z) := by
      have hwz_ne : w * z ≠ 1 := fun h1 => h1wz (by rw [h1, sub_self])
      have h1 : w * z - 1 ≠ 0 := sub_ne_zero.mpr hwz_ne
      have h := geom_sum_eq (x := w * z) hwz_ne M
      rw [h]; field_simp [h1wz, h1]; ring
    have hdiff : (su11Denom A z)⁻¹ - G M z = (star α)⁻¹ * ((w * z) ^ M / (1 - w * z)) := by
      dsimp only [G]; rw [hden_eq, hgeom, mul_inv]; ring
    rw [hdiff, norm_mul, norm_inv, norm_star, norm_div, norm_pow, norm_mul, mul_pow]
    have hden_lb : 1 - ‖w‖ ≤ ‖1 - w * z‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (w * z)
      rw [norm_one, norm_mul] at h1
      nlinarith [norm_nonneg w]
    have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
    have hzw : ‖w‖ ^ M * ‖z‖ ^ M ≤ ‖w‖ ^ M :=
      mul_le_of_le_one_right (pow_nonneg (norm_nonneg w) M) (pow_le_one₀ (norm_nonneg z) hz)
    calc ‖α‖⁻¹ * (‖w‖ ^ M * ‖z‖ ^ M / ‖1 - w * z‖)
        ≤ 1 * (‖w‖ ^ M / (1 - ‖w‖)) := by
          gcongr; exact inv_le_one_of_one_le₀ hα_ge
      _ = ‖w‖ ^ M / (1 - ‖w‖) := one_mul _
  -- Uniform bound `C_inv` on `‖(su11Denom A z)⁻¹‖` and `‖G M z‖` on `‖z‖ ≤ 1`
  let C_inv : ℝ := (1 - ‖w‖)⁻¹ + 1
  have hC_inv_pos : 0 < C_inv := by have : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt; positivity
  have hden_bd (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(su11Denom A z)⁻¹‖ ≤ C_inv := by
    have h1 := hG_err 0 z hz
    simp only [G, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, pow_zero] at h1
    linarith [show (1 : ℝ) / (1 - ‖w‖) = (1 - ‖w‖)⁻¹ from one_div _]
  have hG_bd (M : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖G M z‖ ≤ C_inv := by
    have h1 := hG_err M z hz
    have h2 : ‖w‖ ^ M / (1 - ‖w‖) ≤ (1 - ‖w‖)⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hw_lt).le)
        (pow_le_one₀ (norm_nonneg w) hw_lt.le)
    -- Direct geometric triangle inequality is even cleaner:
    dsimp only [G]; rw [norm_mul, norm_inv, norm_star]
    have hsum : ‖∑ m ∈ Finset.range M, (w * z) ^ m‖ ≤ (1 - ‖w‖)⁻¹ := by
      calc ‖∑ m ∈ Finset.range M, (w * z) ^ m‖
          ≤ ∑ m ∈ Finset.range M, ‖(w * z) ^ m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range M, ‖w‖ ^ m := Finset.sum_le_sum fun m _ => by
            rw [norm_pow, norm_mul, mul_pow]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg w) m) (pow_le_one₀ (norm_nonneg z) hz)
        _ = (1 - ‖w‖ ^ M) / (1 - ‖w‖) := by
            have h := geom_sum_eq (ne_of_lt hw_lt) M
            rw [h]; field_simp [sub_ne_zero.mpr (ne_of_lt hw_lt), sub_ne_zero.mpr (ne_of_gt hw_lt)]; ring
        _ ≤ 1 / (1 - ‖w‖) := div_le_div_of_nonneg_right (by linarith [pow_nonneg (norm_nonneg w) M]) (sub_pos.mpr hw_lt).le
        _ = (1 - ‖w‖)⁻¹ := one_div _
    calc ‖α‖⁻¹ * ‖∑ m ∈ Finset.range M, (w * z) ^ m‖
        ≤ 1 * (1 - ‖w‖)⁻¹ := mul_le_mul (inv_le_one_of_one_le₀ hα_ge) hsum (norm_nonneg _) zero_le_one
      _ ≤ C_inv := by dsimp only [C_inv]; linarith
  -- Choose `M` large so `‖α z + β‖^k * (n + k) * C_inv^(n+k) * ‖w‖^M / (1 - ‖w‖) < ε`
  let K_fac : ℝ := (‖α‖ + ‖β‖) ^ k * (((n + k : ℕ) : ℝ) * C_inv ^ (n + k) + 1)
  have hK_pos : 0 < K_fac := by positivity
  have htend : Filter.Tendsto (fun M : ℕ => K_fac * (‖w‖ ^ M / (1 - ‖w‖))) Filter.atTop (nhds 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) hw_lt).div_const (1 - ‖w‖)).const_mul K_fac
    simpa using h
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend ε hε)
  -- Express `(α z + β)^k * (G M z)^(n + k)` as a polynomial `P : Polynomial ℂ`
  let P_lin : Polynomial ℂ := Polynomial.C β + Polynomial.C α * Polynomial.X
  let P_geo : Polynomial ℂ := Polynomial.C (star α)⁻¹ * ∑ m ∈ Finset.range M, Polynomial.C (w ^ m) * Polynomial.X ^ m
  let P : Polynomial ℂ := P_lin ^ k * P_geo ^ (n + k)
  refine ⟨P.natDegree + 1, fun m => P.coeff m, fun z hz => ?_⟩
  have hP_eval : ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * z ^ m = P.eval z :=
    (Polynomial.eval_eq_sum_range (p := P) z).symm
  rw [hP_eval]
  have hPeval_eq : P.eval z = (α * z + β) ^ k * (G M z) ^ (n + k) := by
    simp only [P, P_lin, P_geo, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_finsetSum, G, mul_pow]
    ring
  have htarget_eq : (su11Denom A z) ^ (-(n : ℤ)) * (su11Act A z) ^ k = (α * z + β) ^ k * ((su11Denom A z)⁻¹) ^ (n + k) := by
    rw [_root_.zpow_neg, zpow_natCast, su11Act, mobiusAct, div_pow, div_eq_mul_inv, pow_add, inv_pow, inv_pow]
    change (su11Denom A z ^ n)⁻¹ * ((α * z + β) ^ k * (su11Denom A z ^ k)⁻¹) = _; ring
  rw [hPeval_eq, htarget_eq, ← mul_sub, norm_mul]
  have hpow_diff : ∀ (d : ℕ) (u v : ℂ), ‖u‖ ≤ C_inv → ‖v‖ ≤ C_inv →
      ‖u ^ d - v ^ d‖ ≤ (d : ℝ) * C_inv ^ d * ‖u - v‖ := fun d u v hu hv => by
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : u ^ (d + 1) - v ^ (d + 1) = u * (u ^ d - v ^ d) + (u - v) * v ^ d := by ring
      have hC_ge1 : 1 ≤ C_inv := by
        dsimp only [C_inv]; have : 0 < (1 - ‖w‖)⁻¹ := inv_pos.mpr (sub_pos.mpr hw_lt); linarith
      calc ‖u ^ (d + 1) - v ^ (d + 1)‖
          ≤ ‖u‖ * ‖u ^ d - v ^ d‖ + ‖u - v‖ * ‖v‖ ^ d := by
            rw [h1]; exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, norm_pow])
        _ ≤ C_inv * ((d : ℝ) * C_inv ^ d * ‖u - v‖) + ‖u - v‖ * C_inv ^ d := by
            gcongr
        _ ≤ C_inv * ((d : ℝ) * C_inv ^ d * ‖u - v‖) + C_inv * (C_inv ^ d * ‖u - v‖) := by
            have hle : C_inv ^ d * ‖u - v‖ ≤ C_inv * (C_inv ^ d * ‖u - v‖) :=
              le_mul_of_one_le_left (mul_nonneg (pow_nonneg hC_inv_pos.le d) (norm_nonneg _)) hC_ge1
            linarith
        _ = ((d + 1 : ℕ) : ℝ) * C_inv ^ (d + 1) * ‖u - v‖ := by push_cast; ring
  have hnum_bd : ‖(α * z + β) ^ k‖ ≤ (‖α‖ + ‖β‖) ^ k := by
    rw [norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ k
    calc ‖α * z + β‖ ≤ ‖α * z‖ + ‖β‖ := norm_add_le _ _
      _ = ‖α‖ * ‖z‖ + ‖β‖ := by rw [norm_mul]
      _ ≤ ‖α‖ * 1 + ‖β‖ := by gcongr
      _ = ‖α‖ + ‖β‖ := by rw [mul_one]
  have hM' := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_pos.le (div_nonneg (pow_nonneg (norm_nonneg w) M) (sub_pos.mpr hw_lt).le))] at hM'
  calc ‖(α * z + β) ^ k‖ * ‖((su11Denom A z)⁻¹) ^ (n + k) - (G M z) ^ (n + k)‖
      ≤ (‖α‖ + ‖β‖) ^ k * (((n + k : ℕ) : ℝ) * C_inv ^ (n + k) * ‖(su11Denom A z)⁻¹ - G M z‖) :=
        mul_le_mul hnum_bd (hpow_diff (n + k) _ _ (hden_bd z hz) (hG_bd M z hz)) (norm_nonneg _) (pow_nonneg (by positivity) k)
    _ ≤ K_fac * (‖w‖ ^ M / (1 - ‖w‖)) := by
        have h1 : ((n + k : ℕ) : ℝ) * C_inv ^ (n + k) * ‖(su11Denom A z)⁻¹ - G M z‖ ≤
            (((n + k : ℕ) : ℝ) * C_inv ^ (n + k) + 1) * (‖w‖ ^ M / (1 - ‖w‖)) := by
          have hnn : 0 ≤ ‖w‖ ^ M / (1 - ‖w‖) := div_nonneg (pow_nonneg (norm_nonneg w) M) (sub_pos.mpr hw_lt).le
          calc ((n + k : ℕ) : ℝ) * C_inv ^ (n + k) * ‖(su11Denom A z)⁻¹ - G M z‖
              ≤ ((n + k : ℕ) : ℝ) * C_inv ^ (n + k) * (‖w‖ ^ M / (1 - ‖w‖)) := by gcongr; exact hG_err M z hz
            _ ≤ (((n + k : ℕ) : ℝ) * C_inv ^ (n + k) + 1) * (‖w‖ ^ M / (1 - ‖w‖)) := by nlinarith
        dsimp only [K_fac]; rw [mul_assoc (a := (‖α‖ + ‖β‖) ^ k)]
        exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using h1)
          (pow_nonneg (add_nonneg (norm_nonneg α) (norm_nonneg β)) k)
    _ < ε := hM'

/-! ### Section 2: Hardy Spaces & Limits of Discrete Series `D_{1/2}^+` and `D_{1/2}^-` -/

/-- `n`-th Fourier basis vector `e_n(θ) = e^{i n θ}` in `SU11CircleL2 = L²(S¹, haarAddCircle)`. -/
abbrev su11FourierVec (n : ℤ) : SU11CircleL2 := fourierLp (T := 2 * Real.pi) 2 n

lemma fourier_eq_circleToℂ_zpow (n : ℤ) (x : SU11Circle) :
    fourier (T := 2 * Real.pi) n x = (circleToℂ x) ^ n := by
  refine QuotientAddGroup.induction_on x fun θ => ?_
  rw [fourier_coe_apply, circleToℂ_coe, circleParam, ← Complex.exp_int_mul]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

lemma fourier_eq_circleToℂ_pow (k : ℕ) (x : SU11Circle) :
    fourier (T := 2 * Real.pi) (k : ℤ) x = (circleToℂ x) ^ k := by
  rw [fourier_eq_circleToℂ_zpow, zpow_natCast]

/-- Holomorphic Hardy subspace `H²_+(S¹) = cl(span {e_k | k ≥ 0})` carrying `D_{1/2}^+`. -/
def SU11HardyPos : Submodule ℂ SU11CircleL2 :=
  (Submodule.span ℂ (Set.range fun k : ℕ => su11FourierVec (k : ℤ))).topologicalClosure

/-- Antiholomorphic Hardy subspace `H²_-(S¹) = (H²_+)ᗮ` carrying `D_{1/2}^-`. -/
def SU11HardyNeg : Submodule ℂ SU11CircleL2 := SU11HardyPosᗮ

instance : CompleteSpace SU11HardyPos := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
instance : CompleteSpace SU11HardyNeg := SU11HardyPos.isClosed_orthogonal.completeSpace_coe

lemma su11FourierVec_mem_hardyPos (k : ℕ) : su11FourierVec (k : ℤ) ∈ SU11HardyPos :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

lemma su11FourierVec_neg_mem_hardyNeg (k : ℕ) : su11FourierVec (-(k : ℤ) - 1) ∈ SU11HardyNeg := by
  rw [SU11HardyNeg, Submodule.mem_orthogonal]
  intro u hu
  have hle : SU11HardyPos ≤ LinearMap.ker (innerSL ℂ (su11FourierVec (-(k : ℤ) - 1))).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    rw [Submodule.span_le]; rintro _ ⟨m, rfl⟩
    change ⟪su11FourierVec (-(k : ℤ) - 1), su11FourierVec (m : ℤ)⟫_ℂ = 0
    exact (orthonormal_fourier (T := 2 * Real.pi)).2 (by omega)
  exact inner_eq_zero_symm.mp (hle hu)

lemma su11Principal_zero_odd_preserves_hardyPos (A : SU11) {φ : SU11CircleL2} (hφ : φ ∈ SU11HardyPos) :
    su11PrincipalRep 0 true A φ ∈ SU11HardyPos := by
  have hgen (k : ℕ) : su11PrincipalRep 0 true A (su11FourierVec (k : ℤ)) ∈ SU11HardyPos := by
    rw [SU11HardyPos, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, c, hc⟩ := su11_holomorphic_cocycle_uniform_poly A⁻¹ 1 k (half_pos hε)
    let approx : SU11CircleL2 := ∑ m ∈ Finset.range N, c m • su11FourierVec (m : ℤ)
    have happrox_mem : approx ∈ (Submodule.span ℂ (Set.range fun m : ℕ => su11FourierVec (m : ℤ)) : Set SU11CircleL2) :=
      Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    refine ⟨approx, happrox_mem, ?_⟩
    rw [dist_eq_norm]
    have hcoe_approx : (approx : SU11Circle → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun x => ∑ m ∈ Finset.range N, c m * (circleToℂ x) ^ m := by
      have hsum : ∀ n : ℕ, ((∑ m ∈ Finset.range n, c m • su11FourierVec (m : ℤ) : SU11CircleL2) : SU11Circle → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun x => ∑ m ∈ Finset.range n, c m * (circleToℂ x) ^ m := fun n => by
        induction n with
        | zero => simp; exact Lp.coeFn_zero ℂ 2 _
        | succ n ih =>
          rw [Finset.sum_range_succ]
          filter_upwards [Lp.coeFn_add (∑ m ∈ Finset.range n, c m • su11FourierVec (m : ℤ)) (c n • su11FourierVec (n : ℤ)),
            ih, Lp.coeFn_smul (c n) (su11FourierVec (n : ℤ)),
            coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := (n : ℤ))] with x ha h1 hs hf
          rw [ha, Pi.add_apply, h1, hs, Pi.smul_apply, smul_eq_mul, hf, fourier_eq_circleToℂ_pow, Finset.sum_range_succ]
      exact hsum N
    have hbound : ∀ᵐ x ∂AddCircle.haarAddCircle,
        ‖((su11PrincipalRep 0 true A (su11FourierVec (k : ℤ)) - approx : SU11CircleL2) : SU11Circle → ℂ) x‖ ≤ ε / 2 := by
      filter_upwards [Lp.coeFn_sub (su11PrincipalRep 0 true A (su11FourierVec (k : ℤ))) approx,
        su11PrincipalRep_coeFn 0 true A (su11FourierVec (k : ℤ)),
        (qmp_su11CircleMap A⁻¹).ae_eq_comp (coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := (k : ℤ))),
        hcoe_approx] with x hsub hact hf hax
      simp only [Function.comp_apply] at hf
      rw [hsub, Pi.sub_apply, hact, hf, hax, fourier_eq_circleToℂ_pow, circleToℂ_su11CircleMap,
        su11PSChar_zero_odd (su11Denom_ne_zero A⁻¹ (circleToℂ_norm x).le)]
      have h1 := hc (circleToℂ x) (circleToℂ_norm x).le
      simpa only [Nat.cast_one, _root_.zpow_neg_one] using h1.le
    have hsq : ‖su11PrincipalRep 0 true A (su11FourierVec (k : ℤ)) - approx‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      let δ := su11PrincipalRep 0 true A (su11FourierVec (k : ℤ)) - approx
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi
      simp only [inner_self_eq_norm_sq] at hi
      rw [hi]
      have hint : Integrable (fun x : SU11Circle => ‖(δ : SU11Circle → ℂ) x‖ ^ 2) AddCircle.haarAddCircle := by
        simpa only [inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) δ δ).re
      have hle := integral_mono_ae hint (integrable_const ((ε / 2) ^ 2))
        (hbound.mono fun x hx => by nlinarith [norm_nonneg ((δ : SU11Circle → ℂ) x)])
      simpa [integral_const] using hle
    exact (le_of_pow_le_pow_left₀ two_ne_zero (half_pos hε).le hsq).trans_lt (half_lt_self hε)
  have hsub : Submodule.span ℂ (Set.range fun k : ℕ => su11FourierVec (k : ℤ)) ≤
      SU11HardyPos.comap (su11PrincipalRep 0 true A).toLinearMap := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hgen k
  have hle : SU11HardyPos ≤ SU11HardyPos.comap (su11PrincipalRep 0 true A).toLinearMap :=
    Submodule.topologicalClosure_minimal _ hsub
      ((Submodule.isClosed_topologicalClosure _).preimage (su11PrincipalRep 0 true A).continuous)
  exact hle hφ

lemma su11Principal_zero_odd_preserves_hardyNeg (A : SU11) {φ : SU11CircleL2} (hφ : φ ∈ SU11HardyNeg) :
    su11PrincipalRep 0 true A φ ∈ SU11HardyNeg := by
  rw [SU11HardyNeg, Submodule.mem_orthogonal]; intro u hu
  have hinv : su11PrincipalRep 0 true A⁻¹ u ∈ SU11HardyPos := su11Principal_zero_odd_preserves_hardyPos A⁻¹ hu
  have h0 := hφ _ hinv
  have h1 := (su11PrincipalRep 0 true A).inner_map_map (su11PrincipalRep 0 true A⁻¹ u) φ
  have hcancel : su11PrincipalRep 0 true A (su11PrincipalRep 0 true A⁻¹ u) = u := by
    change (su11PrincipalRep 0 true A * su11PrincipalRep 0 true A⁻¹) u = u
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  rw [hcancel] at h1; rw [h1, h0]

/-- **Limit of Discrete Series `D_{1/2}^+` of `SU(1, 1)`** on the holomorphic Hardy space `SU11HardyPos`. -/
def su11LimitDiscretePosRep : SU11 →* (SU11HardyPos →ₗᵢ[ℂ] SU11HardyPos) where
  toFun A :=
    { toLinearMap := (su11PrincipalRep 0 true A).toLinearMap.restrict
        (fun _ hφ => su11Principal_zero_odd_preserves_hardyPos A hφ)
      norm_map' := fun φ => (su11PrincipalRep 0 true A).norm_map φ.1 }
  map_one' := LinearIsometry.ext fun φ => Subtype.ext <| by
    change su11PrincipalRep 0 true 1 φ.1 = φ.1; rw [map_one]; rfl
  map_mul' A B := LinearIsometry.ext fun φ => Subtype.ext <| by
    change su11PrincipalRep 0 true (A * B) φ.1 = su11PrincipalRep 0 true A (su11PrincipalRep 0 true B φ.1)
    rw [map_mul]; rfl

/-- **Limit of Discrete Series `D_{1/2}^-` of `SU(1, 1)`** on the antiholomorphic Hardy space `SU11HardyNeg`. -/
def su11LimitDiscreteNegRep : SU11 →* (SU11HardyNeg →ₗᵢ[ℂ] SU11HardyNeg) where
  toFun A :=
    { toLinearMap := (su11PrincipalRep 0 true A).toLinearMap.restrict
        (fun _ hφ => su11Principal_zero_odd_preserves_hardyNeg A hφ)
      norm_map' := fun φ => (su11PrincipalRep 0 true A).norm_map φ.1 }
  map_one' := LinearIsometry.ext fun φ => Subtype.ext <| by
    change su11PrincipalRep 0 true 1 φ.1 = φ.1; rw [map_one]; rfl
  map_mul' A B := LinearIsometry.ext fun φ => Subtype.ext <| by
    change su11PrincipalRep 0 true (A * B) φ.1 = su11PrincipalRep 0 true A (su11PrincipalRep 0 true B φ.1)
    rw [map_mul]; rfl

theorem su11LimitDiscretePosRep_strongly_continuous (φ : SU11HardyPos) :
    Continuous fun A : SU11 => su11LimitDiscretePosRep A φ :=
  continuous_induced_rng.mpr (su11PrincipalRep_strongly_continuous 0 true φ.1)

theorem su11LimitDiscreteNegRep_strongly_continuous (φ : SU11HardyNeg) :
    Continuous fun A : SU11 => su11LimitDiscreteNegRep A φ :=
  continuous_induced_rng.mpr (su11PrincipalRep_strongly_continuous 0 true φ.1)

/-- **Orthogonal Decomposition `P_0^{1/2} = D_{1/2}^+ ⊕ D_{1/2}^-`:** the odd `s = 0` principal series
splits into two nontrivial closed orthogonal `SU(1, 1)`-invariant Hardy subspaces. -/
theorem su11Principal_zero_odd_decomp :
    SU11HardyPos ⊔ SU11HardyNeg = ⊤ ∧ SU11HardyPos ⊓ SU11HardyNeg = ⊥ ∧
    SU11HardyPos ≠ ⊥ ∧ SU11HardyNeg ≠ ⊥ ∧
    (∀ A : SU11, ∀ φ ∈ SU11HardyPos, su11PrincipalRep 0 true A φ ∈ SU11HardyPos) ∧
    (∀ A : SU11, ∀ φ ∈ SU11HardyNeg, su11PrincipalRep 0 true A φ ∈ SU11HardyNeg) := by
  have hpos_ne : SU11HardyPos ≠ ⊥ := fun hbot => by
    have h0 : su11FourierVec 0 = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ su11FourierVec_mem_hardyPos 0)
    have hn : ‖su11FourierVec 0‖ = 1 := (orthonormal_fourier (T := 2 * Real.pi)).1 0
    rw [h0, norm_zero] at hn; norm_num at hn
  have hneg_ne : SU11HardyNeg ≠ ⊥ := fun hbot => by
    have h0 : su11FourierVec (-1) = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ su11FourierVec_neg_mem_hardyNeg 0)
    have hn : ‖su11FourierVec (-1)‖ = 1 := (orthonormal_fourier (T := 2 * Real.pi)).1 (-1)
    rw [h0, norm_zero] at hn; norm_num at hn
  have hsup : SU11HardyPos ⊔ SU11HardyNeg = ⊤ := eq_top_iff.mpr fun φ _ => by
    have hsum : SU11HardyPos.starProjection φ + (φ - SU11HardyPos.starProjection φ) = φ := add_sub_cancel _ _
    rw [← hsum]
    exact Submodule.add_mem_sup (SU11HardyPos.starProjection_apply_mem φ)
      (SU11HardyPos.sub_starProjection_mem_orthogonal φ)
  exact ⟨hsup, Submodule.inf_orthogonal_eq_bot SU11HardyPos,
    hpos_ne, hneg_ne, fun A _ => su11Principal_zero_odd_preserves_hardyPos A,
    fun A _ => su11Principal_zero_odd_preserves_hardyNeg A⟩

end
end SymmetryPhysics.Spacetime.Wigner
