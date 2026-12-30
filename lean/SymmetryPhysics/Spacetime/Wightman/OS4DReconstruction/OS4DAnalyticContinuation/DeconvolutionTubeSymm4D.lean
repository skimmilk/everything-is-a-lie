/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.DyadicDeconv4D

/-!
# Convolution Symmetry of `regTube4D` and Integral Action of `timeDiffOp4D`

Provides the two structural ingredients for regularization convolution consistency:
1. `nPointMinkFourierPosCLE_compSubConst`: Fourier transform intertwines spatial-temporal
   translation `compSubConstCLM ℂ a` with `modulateSchwartz · a`.
2. `regTube4D_conv_symm`: via `integral_schwartz_mul_apply_modulateSchwartz` and commutativity
   of pointwise multiplication in Fourier space, the `regBumpWeight m ε₂`-convolution of
   `regTube4D E m ε₁` is identically symmetric in `(ε₁, ε₂)`.
3. `timeDiffOp4D_eval_integral_on_open`: differentiation under compactly-supported `u`-integrals
   for `timeDiffOp4D m P`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical

noncomputable section

/-! ### Fourier Intertwining of Translation and `regTube4D` Convolution Symmetry -/

/-- `nPointMinkFourierPosCLE` intertwines `SchwartzMap.compSubConstCLM ℂ a` with `modulateSchwartz · a`. -/
lemma nPointMinkFourierPosCLE_compSubConst {n : ℕ} (a : Fin n → Momentum) (φ : SchwartzConfig n) :
    nPointMinkFourierPosCLE n (SchwartzMap.compSubConstCLM ℂ a φ) =
      modulateSchwartz (nPointMinkFourierPosCLE n φ) a := by
  ext p
  rw [modulateSchwartz_apply, nPointMinkFourierPosCLE_apply, nPointMinkFourierPosCLE_apply]
  unfold nPointMinkFourierPos
  have htr : (∫ x : Fin n → Momentum, SchwartzMap.compSubConstCLM ℂ a φ x *
      Complex.exp (I * ∑ k : Fin n, ((minkowskiBilin (p k) (x k) : ℝ) : ℂ))) =
      ∫ z : Fin n → Momentum, φ z *
        Complex.exp (I * ∑ k : Fin n, ((minkowskiBilin (p k) ((z + a) k) : ℝ) : ℂ)) := by
    have h := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure (Fin n → Momentum)))
      (fun z : Fin n → Momentum => φ z *
        Complex.exp (I * ∑ k : Fin n, ((minkowskiBilin (p k) ((z + a) k) : ℝ) : ℂ))) a
    rw [← h]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change φ (x - a) * _ = φ (x - a) * _
    rw [sub_add_cancel]
  rw [htr, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  have hsum : (∑ k : Fin n, ((minkowskiBilin (p k) ((z + a) k) : ℝ) : ℂ)) =
      (∑ k : Fin n, ((minkowskiBilin (p k) (z k) : ℝ) : ℂ)) +
      (∑ k : Fin n, ((minkowskiBilin (p k) (a k) : ℝ) : ℂ)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
    have hlin : minkowskiBilin (p k) (z k + a k) = minkowskiBilin (p k) (z k) + minkowskiBilin (p k) (a k) := by
      simp [minkowskiBilin, minkDot]; ring
    change ((minkowskiBilin (p k) (z k + a k) : ℝ) : ℂ) = _
    rw [hlin, Complex.ofReal_add]
  have hph : phaseCLM (ofRealConfig a) p = I * ∑ k : Fin n, ((minkowskiBilin (p k) (a k) : ℝ) : ℂ) := by
    rw [phaseCLM_apply]; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [minkowskiBilinC, minkowskiBilin, minkDot, ofRealVec, ofRealConfig]
  rw [hsum, mul_add, Complex.exp_add, hph]; ring

/-- Shifted time differences `τ_j + ε₂ + u_{j+1}⁰ - u_j⁰`. -/
def shiftedTau {m : ℕ} (ε₂ : ℝ) (τ : Fin m → ℝ) (u : Fin (m + 1) → Momentum) : Fin m → ℝ :=
  fun j => τ j + ε₂ + u j.succ 0 - u j.castSucc 0

/-- Shifted spatial differences `u_{j+1}^{sp} - u_j^{sp}`. -/
def shiftedDeltaY {m : ℕ} (u : Fin (m + 1) → Momentum) : Fin m → Fin 3 → ℝ :=
  fun j a => u j.succ a.succ - u j.castSucc a.succ

lemma shiftedTau_pos {m : ℕ} {ε₂ : ℝ} {τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j)
    {u : Fin (m + 1) → Momentum} (hu : ‖u‖ ≤ ε₂ / 2) (j : Fin m) :
    0 < shiftedTau ε₂ τ u j := by
  have h1 := abs_le.mp (show |u j.succ 0| ≤ ε₂ / 2 by
    simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u j.succ) 0).trans (norm_le_pi_norm u j.succ)).trans hu)
  have h2 := abs_le.mp (show |u j.castSucc 0| ≤ ε₂ / 2 by
    simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u j.castSucc) 0).trans (norm_le_pi_norm u j.castSucc)).trans hu)
  unfold shiftedTau; linarith [hτ j]

lemma shiftedTau_ge {m : ℕ} {ε₂ : ℝ} (τ : Fin m → ℝ)
    {u : Fin (m + 1) → Momentum} (hu : ‖u‖ ≤ ε₂ / 2) (j : Fin m) :
    τ j ≤ shiftedTau ε₂ τ u j := by
  have h1 := abs_le.mp (show |u j.succ 0| ≤ ε₂ / 2 by
    simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u j.succ) 0).trans (norm_le_pi_norm u j.succ)).trans hu)
  have h2 := abs_le.mp (show |u j.castSucc 0| ≤ ε₂ / 2 by
    simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u j.castSucc) 0).trans (norm_le_pi_norm u j.castSucc)).trans hu)
  unfold shiftedTau; linarith

/-- Exact symmetry in `(ε₁, ε₂)` of the `regBumpWeight`-convolved `regTube4D`! -/
theorem regTube4D_conv_symm (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂ : 0 < ε₂) (hε₂1 : ε₂ ≤ 1)
    (τ : Fin m → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin m → Fin 3 → ℝ) :
    (∫ u : Fin (m + 1) → Momentum,
      (regBumpWeight m ε₂ u : ℂ) *
        regTube4D E m ε₁ hε₁ (fun j => (shiftedTau ε₂ τ u j : ℂ)) (y + shiftedDeltaY u)) =
    (∫ u : Fin (m + 1) → Momentum,
      (regBumpWeight m ε₁ u : ℂ) *
        regTube4D E m ε₂ hε₂ (fun j => (shiftedTau ε₁ τ u j : ℂ)) (y + shiftedDeltaY u)) := by
  let a : Fin (m + 1) → Momentum := fun k =>
    euclidTimeVec ((k.1 : ℝ) * (ε₁ + ε₂) + ∑ j : Fin m, if j.1 < k.1 then τ j else 0) +
    euclidSpaceVec (∑ j : Fin m, if j.1 < k.1 then y j else 0)
  let B (ε : ℝ) (hε : 0 < ε) : SchwartzConfig (m + 1) := prodSchwartz fun _ : Fin (m + 1) => gevreyBump4D ε hε
  obtain ⟨Wext, hWext⟩ := exists_s0_continuous_extension (E.S (m + 1))
  let T_hat : SchwartzConfig (m + 1) →L[ℂ] ℂ :=
    Wext.comp (nPointMinkFourierPosCLE (m + 1)).symm.toContinuousLinearMap
  have heval (εa εb : ℝ) (hεa : 0 < εa) (hεa1 : εa ≤ 1) (hεb : 0 < εb) (hab : εa + εb = ε₁ + ε₂) :
      (∫ u : Fin (m + 1) → Momentum,
        (regBumpWeight m εb u : ℂ) *
          regTube4D E m εa hεa (fun j => (shiftedTau εb τ u j : ℂ)) (y + shiftedDeltaY u)) =
      T_hat (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE (m + 1) (B εb hεb))
        (modulateSchwartz (nPointMinkFourierPosCLE (m + 1) (B εa hεa)) a)) := by
    have hpair := integral_schwartz_mul_apply_modulateSchwartz T_hat
      (nPointMinkFourierPosCLE (m + 1) (SchwartzMap.compSubConstCLM ℂ a (B εa hεa))) (B εb hεb)
    rw [nPointMinkFourierPosCLE_compSubConst a (B εa hεa)] at hpair
    rw [← hpair]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    by_cases hu : ‖u‖ ≤ εb / 2
    · have hB_eq : B εb hεb u = (regBumpWeight m εb u : ℂ) := by
        change (∏ k : Fin (m + 1), gevreyBump4D εb hεb (u k)) = (regBumpWeight m εb u : ℂ)
        simp [gevreyBump4D_apply, regBumpWeight]
      rw [hB_eq]; congr 1
      rw [regTube4D_ofReal_eq_schwinger E m hεa hεa1 (shiftedTau εb τ u) (shiftedTau_pos hτ hu) (y + shiftedDeltaY u)]
      have hmod : T_hat (modulateSchwartz (modulateSchwartz (nPointMinkFourierPosCLE (m + 1) (B εa hεa)) a) u) =
          Wext (SchwartzMap.compSubConstCLM ℂ u (SchwartzMap.compSubConstCLM ℂ a (B εa hεa))) := by
        dsimp only [T_hat]
        rw [← nPointMinkFourierPosCLE_compSubConst a (B εa hεa),
          ← nPointMinkFourierPosCLE_compSubConst u (SchwartzMap.compSubConstCLM ℂ a (B εa hεa)),
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply]
      rw [hmod]
      have htrans : SchwartzMap.compSubConstCLM ℂ u (SchwartzMap.compSubConstCLM ℂ a (B εa hεa)) =
          transConfigSchwartz (m + 1) (u 0)
            (prodSchwartz (shiftedGevreyBumps4D εa hεa m (shiftedTau εb τ u) (y + shiftedDeltaY u))) := by
        ext x
        rw [transConfigSchwartz_apply]
        change (∏ k : Fin (m + 1), gevreyBump4D εa hεa ((x - u - a) k)) =
          ∏ k : Fin (m + 1), shiftedGevreyBumps4D εa hεa m (shiftedTau εb τ u) (y + shiftedDeltaY u) k (x k - u 0)
        simp only [shiftedGevreyBumps4D, euclidTransTestFn_apply]
        refine Finset.prod_congr rfl fun k _ => ?_
        congr 1; ext μ
        have hsum_diff (f : Fin (m + 1) → ℝ) :
            ∑ j : Fin m, (if j.1 < k.1 then f j.succ - f j.castSucc else 0) = f k - f 0 := by
          obtain ⟨kv, hkv⟩ := k
          induction kv with
          | zero => simp
          | succ n ih =>
            have hsplit : ∀ j : Fin m, (if j.1 < n + 1 then f j.succ - f j.castSucc else 0) =
                (if j.1 < n then f j.succ - f j.castSucc else 0) +
                (if j.1 = n then f j.succ - f j.castSucc else 0) := fun j => by
              by_cases h1 : j.1 < n
              · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero]
              · by_cases h2 : j.1 = n
                · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
                · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]
            simp_rw [hsplit, Finset.sum_add_distrib]
            rw [ih (by omega) (Finset.mem_univ _)]
            have hsingle : (∑ j : Fin m, if j.1 = n then f j.succ - f j.castSucc else 0) =
                f ⟨n + 1, hkv⟩ - f ⟨n, by omega⟩ := by
              rw [Finset.sum_eq_single ⟨n, by omega⟩]
              · simp
              · intro j _ hne; rw [if_neg]; intro heq; exact hne (Fin.ext heq)
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsingle]; ring
        have hsum_const : ∑ j : Fin m, (if j.1 < k.1 then εb else 0) = (k.1 : ℝ) * εb := by
          have h1 := hsum_diff (fun i : Fin (m + 1) => (i.1 : ℝ) * εb)
          have h2 : ∀ j : Fin m, ((j.succ.1 : ℝ) * εb - (j.castSucc.1 : ℝ) * εb) = εb := fun j => by
            simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
          simp_rw [h2] at h1; simpa using h1
        fin_cases μ
        · have h0 := hsum_diff (fun i : Fin (m + 1) => u i 0)
          have htau_sum : ∑ j : Fin m, (if j.1 < k.1 then shiftedTau εb τ u j else 0) =
              (∑ j : Fin m, if j.1 < k.1 then τ j else 0) + (k.1 : ℝ) * εb + (u k 0 - u 0 0) := by
            have hsp : ∀ j : Fin m, (if j.1 < k.1 then shiftedTau εb τ u j else 0) =
                (if j.1 < k.1 then τ j else 0) + (if j.1 < k.1 then εb else 0) +
                (if j.1 < k.1 then u j.succ 0 - u j.castSucc 0 else 0) := fun j => by
              split_ifs
              · unfold shiftedTau; ring
              · ring
            simp_rw [hsp, Finset.sum_add_distrib, hsum_const, h0]
          change (x k 0 - u k 0) - a k 0 = _
          simp [a, euclidTimeVec, euclidSpaceVec, htau_sum]; rw [← hab]; ring
        · have ha' := hsum_diff (fun i : Fin (m + 1) => u i 1)
          have hysum : (∑ c : Fin m, (if c.1 < k.1 then y c + shiftedDeltaY u c else 0) 0) =
              (∑ c : Fin m, (if c.1 < k.1 then y c else 0) 0) + (u k 1 - u 0 1) := by
            rw [← ha', ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [shiftedDeltaY]
          change (x k 1 - u k 1) - a k 1 = _
          simp [a, euclidTimeVec, euclidSpaceVec, hysum]; ring
        · have ha' := hsum_diff (fun i : Fin (m + 1) => u i 2)
          have hysum : (∑ c : Fin m, (if c.1 < k.1 then y c + shiftedDeltaY u c else 0) 1) =
              (∑ c : Fin m, (if c.1 < k.1 then y c else 0) 1) + (u k 2 - u 0 2) := by
            rw [← ha', ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [shiftedDeltaY]
          change (x k 2 - u k 2) - a k 2 = _
          simp [a, euclidTimeVec, euclidSpaceVec, hysum]; ring
        · have ha' := hsum_diff (fun i : Fin (m + 1) => u i 3)
          have hysum : (∑ c : Fin m, (if c.1 < k.1 then y c + shiftedDeltaY u c else 0) 2) =
              (∑ c : Fin m, (if c.1 < k.1 then y c else 0) 2) + (u k 3 - u 0 3) := by
            rw [← ha', ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [shiftedDeltaY]
          change (x k 3 - u k 3) - a k 3 = _
          simp [a, euclidTimeVec, euclidSpaceVec, hysum]; ring
      have hmem_s0 := shiftedGevreyBumps4D_mem_zeroAtCoincidences hεa (shiftedTau_pos hτ hu) (y + shiftedDeltaY u)
      rw [htrans]
      change _ = Wext (transS0Config (m + 1) (u 0) ⟨_, hmem_s0⟩).1
      rw [hWext, E.trans_inv]
    · push Not at hu
      have h0 : regBumpWeight m εb u = 0 := regBumpWeight_eq_zero_of_norm_ge hεb hu.le
      have hB0 : B εb hεb u = 0 := by
        have : B εb hεb u = (regBumpWeight m εb u : ℂ) := by
          change (∏ k : Fin (m + 1), gevreyBump4D εb hεb (u k)) = (regBumpWeight m εb u : ℂ)
          simp [gevreyBump4D_apply, regBumpWeight]
        rw [this, h0, Complex.ofReal_zero]
      rw [h0, hB0]; simp
  rw [heval ε₁ ε₂ hε₁ hε₁1 hε₂ rfl, heval ε₂ ε₁ hε₂ hε₂1 hε₁ (add_comm _ _)]
  congr 1; ext p
  rw [SchwartzMap.smulLeftCLM_apply_apply (nPointMinkFourierPosCLE (m + 1) (B ε₂ hε₂)).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (nPointMinkFourierPosCLE (m + 1) (B ε₁ hε₁)).hasTemperateGrowth,
    smul_eq_mul, smul_eq_mul, modulateSchwartz_apply, modulateSchwartz_apply]; ring

/-! ### Action of `timeDiffOp4D m P` Under Compactly-Supported `u`-Integrals -/

/-- Action of `timeDiffOp4D m P` on a Schwartz function that agrees on an open set `U` with a
compactly-supported `u`-integral of `c(u, p_sp) * exp (-∑ a(u, j) * p_j⁰)`. -/
theorem timeDiffOp4D_eval_integral_on_open {m : ℕ} (P : ℕ) {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    {U : Set (Fin m → Momentum)} (hU : IsOpen U)
    (a : (Fin (m + 1) → Momentum) → Fin m → ℝ) (ha_cont : Continuous a)
    (c : (Fin (m + 1) → Momentum) → (Fin m → Fin 3 → ℝ) → ℂ)
    (hc_cont : ∀ p_sp, Continuous fun u => c u p_sp)
    {ψ : SchwartzConfig m}
    (hψ : ∀ p ∈ U, ψ p = ∫ u : Fin (m + 1) → Momentum,
      (regBumpWeight m ε₂ u : ℂ) * c u (fun j b => p j b.succ) *
        Complex.exp (-∑ j : Fin m, (a u j : ℂ) * (p j 0 : ℂ))) :
    ∀ p ∈ U, timeDiffOp4D m P ψ p = ∫ u : Fin (m + 1) → Momentum,
      (regBumpWeight m ε₂ u : ℂ) * (∏ j : Fin m, (1 + (a u j : ℂ)) ^ (P + 2)) *
        c u (fun j b => p j b.succ) * Complex.exp (-∑ j : Fin m, (a u j : ℂ) * (p j 0 : ℂ)) := by
  have hstep (j₀ : Fin m) (w : (Fin (m + 1) → Momentum) → ℂ) (hw_cont : Continuous w)
      (φ : SchwartzConfig m)
      (hφ : ∀ p ∈ U, φ p = ∫ u : Fin (m + 1) → Momentum,
        (regBumpWeight m ε₂ u : ℂ) * w u * c u (fun j b => p j b.succ) *
          Complex.exp (-∑ j : Fin m, (a u j : ℂ) * (p j 0 : ℂ))) :
      ∀ p ∈ U, oneSubTimeDerivCLM m j₀ φ p = ∫ u : Fin (m + 1) → Momentum,
        (regBumpWeight m ε₂ u : ℂ) * ((1 + (a u j₀ : ℂ)) * w u) * c u (fun j b => p j b.succ) *
          Complex.exp (-∑ j : Fin m, (a u j : ℂ) * (p j 0 : ℂ)) := by
    intro p hp
    change φ p - coordDerivCLM m j₀ 0 φ p = _
    rw [coordDerivCLM_apply]
    let p_sp : Fin m → Fin 3 → ℝ := fun j b => p j b.succ
    let g_fn (t : ℝ) (u : Fin (m + 1) → Momentum) : ℂ :=
      (regBumpWeight m ε₂ u : ℂ) * w u * c u p_sp *
        Complex.exp (-∑ j : Fin m, (a u j : ℂ) * ((p + t • basisVec4D m j₀ 0) j 0 : ℂ))
    let g'_fn (t : ℝ) (u : Fin (m + 1) → Momentum) : ℂ :=
      (regBumpWeight m ε₂ u : ℂ) * (-(a u j₀ : ℂ) * w u) * c u p_sp *
        Complex.exp (-∑ j : Fin m, (a u j : ℂ) * ((p + t • basisVec4D m j₀ 0) j 0 : ℂ))
    have hcont_g (t : ℝ) : Continuous (g_fn t) := by
      refine (((Complex.continuous_ofReal.comp (regBumpWeight_continuous ε₂)).mul hw_cont).mul (hc_cont p_sp)).mul ?_
      refine Complex.continuous_exp.comp (Continuous.neg (continuous_finsetSum _ fun j _ => ?_))
      exact (Complex.continuous_ofReal.comp ((continuous_apply j).comp ha_cont)).mul continuous_const
    have hcont_g' : Continuous (g'_fn 0) := by
      refine (((Complex.continuous_ofReal.comp (regBumpWeight_continuous ε₂)).mul
        ((Complex.continuous_ofReal.comp ((continuous_apply j₀).comp ha_cont)).neg.mul hw_cont)).mul (hc_cont p_sp)).mul ?_
      refine Complex.continuous_exp.comp (Continuous.neg (continuous_finsetSum _ fun j _ => ?_))
      exact (Complex.continuous_ofReal.comp ((continuous_apply j).comp ha_cont)).mul continuous_const
    have hint_g (t : ℝ) : Integrable (g_fn t) volume :=
      (hcont_g t).integrable_of_hasCompactSupport ((regBumpWeight_hasCompactSupport hε₂).mono fun u hu h0 => hu (by simp [g_fn, h0]))
    have hint_g' : Integrable (g'_fn 0) volume :=
      hcont_g'.integrable_of_hasCompactSupport ((regBumpWeight_hasCompactSupport hε₂).mono fun u hu h0 => hu (by simp [g'_fn, h0]))
    have hcont_bd : Continuous (fun u : Fin (m + 1) → Momentum =>
        ‖-(a u j₀ : ℂ) * w u * c u p_sp‖ * Real.exp (∑ j : Fin m, |a u j| * (|p j 0| + 1))) := by
      refine (((Complex.continuous_ofReal.comp ((continuous_apply j₀).comp ha_cont)).neg.mul hw_cont).mul
        (hc_cont p_sp)).norm.mul ?_
      exact Real.continuous_exp.comp (continuous_finsetSum _ fun j _ =>
        (((continuous_apply j).comp ha_cont).abs).mul continuous_const)
    obtain ⟨M_bd, hM_bd⟩ := (isCompact_closedBall (0 : Fin (m + 1) → Momentum) (ε₂ / 2)).exists_bound_of_continuousOn
      hcont_bd.continuousOn
    have hdiff_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball (0 : ℝ) 1)
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (Eventually.of_forall fun t => (hint_g t).aestronglyMeasurable)
      (hint_g 0) hcont_g'.aestronglyMeasurable
      (bound := fun u => regBumpWeight m ε₂ u * max M_bd 0)
      (ae_of_all _ fun u t ht => by
        by_cases hu : ‖u‖ ≤ ε₂ / 2
        · have hmem : u ∈ Metric.closedBall (0 : Fin (m + 1) → Momentum) (ε₂ / 2) := by
            rwa [Metric.mem_closedBall, dist_zero_right]
          have ht1 : |t| ≤ 1 := by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht; exact ht.le
          have hnorm_e : ‖Complex.exp (-∑ j : Fin m, (a u j : ℂ) * ((p + t • basisVec4D m j₀ 0) j 0 : ℂ))‖ ≤
              Real.exp (∑ j : Fin m, |a u j| * (|p j 0| + 1)) := by
            rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
            rw [Complex.neg_re, Complex.re_sum]
            refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            by_cases hj : j = j₀
            · subst hj; simp [basisVec4D]; exact (abs_add_le _ _).trans (by linarith)
            · simp [basisVec4D, hj]
          have hbd_u := hM_bd u hmem
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)] at hbd_u
          dsimp only [g'_fn]
          rw [show (regBumpWeight m ε₂ u : ℂ) * (-(a u j₀ : ℂ) * w u) * c u p_sp *
                Complex.exp (-∑ j : Fin m, (a u j : ℂ) * ((p + t • basisVec4D m j₀ 0) j 0 : ℂ)) =
              (regBumpWeight m ε₂ u : ℂ) * ((-(a u j₀ : ℂ) * w u * c u p_sp) *
                Complex.exp (-∑ j : Fin m, (a u j : ℂ) * ((p + t • basisVec4D m j₀ 0) j 0 : ℂ))) by ring,
            norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (regBumpWeight_nonneg hε₂ u)]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hnorm_e (norm_nonneg _)).trans (hbd_u.trans (le_max_left _ _)))
            (regBumpWeight_nonneg hε₂ u)
        · push Not at hu
          dsimp only [g'_fn]; rw [regBumpWeight_eq_zero_of_norm_ge hε₂ hu.le]; simp)
      ((regBumpWeight_integrable hε₂).mul_const _)
      (ae_of_all _ fun u t _ => by
        have hlin : ∀ s : ℝ, (-∑ j : Fin m, (a u j : ℂ) * ((p + s • basisVec4D m j₀ 0) j 0 : ℂ)) =
            (-∑ j : Fin m, (a u j : ℂ) * (p j 0 : ℂ)) + (s : ℂ) * (-(a u j₀ : ℂ)) := fun s => by
          have hterm (j : Fin m) : (a u j : ℂ) * ((p + s • basisVec4D m j₀ 0) j 0 : ℂ) =
              (a u j : ℂ) * (p j 0 : ℂ) + if j = j₀ then (s : ℂ) * (a u j₀ : ℂ) else 0 := by
            by_cases hj : j = j₀
            · subst hj; simp [basisVec4D]; ring
            · simp [basisVec4D, hj]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
        have hd_e : HasDerivAt (fun s : ℝ => Complex.exp (-∑ j : Fin m, (a u j : ℂ) * ((p + s • basisVec4D m j₀ 0) j 0 : ℂ)))
            (-(a u j₀ : ℂ) * Complex.exp (-∑ j : Fin m, (a u j : ℂ) * ((p + t • basisVec4D m j₀ 0) j 0 : ℂ))) t := by
          simp_rw [hlin]
          have h1 : HasDerivAt (fun s : ℝ => (-∑ j : Fin m, (a u j : ℂ) * (p j 0 : ℂ)) + (s : ℂ) * (-(a u j₀ : ℂ)))
              (-(a u j₀ : ℂ)) t := by
            have hl : HasDerivAt (fun s : ℝ => (s : ℂ) * (-(a u j₀ : ℂ))) (-(a u j₀ : ℂ)) t := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (-(a u j₀ : ℂ))
            exact hl.const_add (-∑ j : Fin m, (a u j : ℂ) * (p j 0 : ℂ))
          simpa [mul_comm] using h1.cexp
        have hd_mul := hd_e.const_mul ((regBumpWeight m ε₂ u : ℂ) * w u * c u p_sp)
        exact hd_mul.congr_deriv (by dsimp only [g'_fn]; ring))
    have hray_eq : (fun t : ℝ => φ (p + t • basisVec4D m j₀ 0)) =ᶠ[𝓝 (0 : ℝ)] fun t => ∫ u, g_fn t u := by
      have hcont_ray : Continuous (fun t : ℝ => p + t • basisVec4D m j₀ 0) := by fun_prop
      have hmem0 : (0 : ℝ) ∈ (fun t : ℝ => p + t • basisVec4D m j₀ 0) ⁻¹' U := by simpa using hp
      filter_upwards [(hU.preimage hcont_ray).mem_nhds hmem0] with t ht
      rw [hφ _ ht]; refine integral_congr_ae (ae_of_all _ fun u => ?_)
      have hsp_eq : (fun j b => (p + t • basisVec4D m j₀ 0) j b.succ) = p_sp := by
        ext j b; by_cases hj : j = j₀ <;> simp [p_sp, basisVec4D, hj]
      simp only [g_fn, hsp_eq]
    have hfd_φ : HasDerivAt (fun t : ℝ => φ (p + t • basisVec4D m j₀ 0))
        (fderiv ℝ (⇑φ) p (basisVec4D m j₀ 0)) 0 := by
      have h1 : HasFDerivAt (⇑φ) (fderiv ℝ (⇑φ) p) (p + (0 : ℝ) • basisVec4D m j₀ 0) := by
        simpa using ((φ.smooth ⊤).differentiable (by simp) p).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => p + t • basisVec4D m j₀ 0) (basisVec4D m j₀ 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4D m j₀ 0)).const_add p
      exact h1.comp_hasDerivAt 0 h2
    have hderiv_eq : fderiv ℝ (⇑φ) p (basisVec4D m j₀ 0) = ∫ u, g'_fn 0 u :=
      hfd_φ.unique (hdiff_int.2.congr_of_eventuallyEq hray_eq)
    rw [hφ p hp, hderiv_eq, ← integral_sub (by simpa [g_fn] using hint_g 0) hint_g']
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only [g'_fn, p_sp]; simp only [zero_smul, add_zero]; ring
  have hiter (j₀ : Fin m) (k : ℕ) (w : (Fin (m + 1) → Momentum) → ℂ) (hw_cont : Continuous w)
      (φ : SchwartzConfig m)
      (hφ : ∀ p ∈ U, φ p = ∫ u : Fin (m + 1) → Momentum,
        (regBumpWeight m ε₂ u : ℂ) * w u * c u (fun j b => p j b.succ) *
          Complex.exp (-∑ j : Fin m, (a u j : ℂ) * (p j 0 : ℂ))) :
      ∀ p ∈ U, iterCLM k (oneSubTimeDerivCLM m j₀) φ p = ∫ u : Fin (m + 1) → Momentum,
        (regBumpWeight m ε₂ u : ℂ) * ((1 + (a u j₀ : ℂ)) ^ k * w u) * c u (fun j b => p j b.succ) *
          Complex.exp (-∑ j : Fin m, (a u j : ℂ) * (p j 0 : ℂ)) := by
    induction k with
    | zero => intro p hp; change φ p = _; simpa using hφ p hp
    | succ k ih =>
      intro p hp
      rw [iterCLM_succ_apply]
      have h1 := hstep j₀ (fun u => (1 + (a u j₀ : ℂ)) ^ k * w u)
        (((continuous_const.add (Complex.continuous_ofReal.comp ((continuous_apply j₀).comp ha_cont))).pow k).mul hw_cont)
        (iterCLM k (oneSubTimeDerivCLM m j₀) φ) ih p hp
      rw [h1]; refine integral_congr_ae (ae_of_all _ fun u => ?_); dsimp only; rw [pow_succ']; ring
  have hfold : ∀ (L : List (Fin m)) (acc : SchwartzConfig m →L[ℂ] SchwartzConfig m)
      (w : (Fin (m + 1) → Momentum) → ℂ) (_hw : Continuous w),
      (∀ p ∈ U, acc ψ p = ∫ u : Fin (m + 1) → Momentum,
        (regBumpWeight m ε₂ u : ℂ) * w u * c u (fun j b => p j b.succ) *
          Complex.exp (-∑ j : Fin m, (a u j : ℂ) * (p j 0 : ℂ))) →
      ∀ p ∈ U, (L.foldl (fun a_op j => (iterCLM (P + 2) (oneSubTimeDerivCLM m j)).comp a_op) acc) ψ p =
        ∫ u : Fin (m + 1) → Momentum,
          (regBumpWeight m ε₂ u : ℂ) * ((L.map fun j => (1 + (a u j : ℂ)) ^ (P + 2)).prod * w u) *
            c u (fun j b => p j b.succ) * Complex.exp (-∑ j : Fin m, (a u j : ℂ) * (p j 0 : ℂ)) := by
    intro L; induction L with
    | nil => intro acc w _ hacc p hp; simpa using hacc p hp
    | cons j₀ rest ih =>
      intro acc w hw hacc p hp
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      have hnext := ih ((iterCLM (P + 2) (oneSubTimeDerivCLM m j₀)).comp acc)
        (fun u => (1 + (a u j₀ : ℂ)) ^ (P + 2) * w u)
        (((continuous_const.add (Complex.continuous_ofReal.comp ((continuous_apply j₀).comp ha_cont))).pow (P + 2)).mul hw)
        (fun q hq => hiter j₀ (P + 2) w hw (acc ψ) hacc q hq) p hp
      rw [hnext]; refine integral_congr_ae (ae_of_all _ fun u => ?_); ring
  intro p hp
  have hmain := hfold (List.finRange m) (ContinuousLinearMap.id ℂ _) (fun _ => 1) continuous_const
    (fun q hq => by simpa using hψ q hq) p hp
  unfold timeDiffOp4D; rw [hmain]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hprod : ((List.finRange m).map fun j => (1 + (a u j : ℂ)) ^ (P + 2)).prod =
      ∏ j : Fin m, (1 + (a u j : ℂ)) ^ (P + 2) := by
    rw [Finset.prod_eq_multiset_prod]; rfl
  dsimp only; rw [hprod, mul_one]

/-! ### Auxiliary Decay, Integrability, and Continuity Helpers -/

lemma real_mem_rightPolytube {m : ℕ} {τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j) :
    (fun j : Fin m => (τ j : ℂ)) ∈ RightPolytube (Fin m) := fun j => by simpa using hτ j

lemma integrable_inv_one_add_norm_pow_six_mul (m : ℕ) :
    Integrable (fun y : Fin m → Fin 3 → ℝ => (1 + ‖y‖)⁻¹ ^ (6 * m)) volume := by
  have hy1 : Integrable (fun v : Fin 3 → ℝ => ∏ a : Fin 3, (1 + (v a) ^ 2)⁻¹) volume :=
    Integrable.fintype_prod fun _ : Fin 3 => by
      simpa [one_pow] using integrable_inv_sq_add_sq zero_lt_one
  have hprod : Integrable (fun y : Fin m → Fin 3 → ℝ => ∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹) volume :=
    Integrable.fintype_prod fun _ : Fin m => hy1
  refine (hprod.const_mul ((2 : ℝ) ^ (3 * m))).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hle_prod : ∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2) ≤ (2 : ℝ) ^ (3 * m) * (1 + ‖y‖) ^ (6 * m) := by
    calc ∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)
        ≤ ∏ _j : Fin m, ∏ _a : Fin 3, (2 * (1 + ‖y‖) ^ 2) := Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg
          fun _ _ => by positivity) fun j _ => Finset.prod_le_prod (fun _ _ => by positivity) fun a _ => by
            have hy1 : |y j a| ≤ ‖y‖ := by
              simpa [Real.norm_eq_abs] using (norm_le_pi_norm (y j) a).trans (norm_le_pi_norm y j)
            have hsq : (y j a) ^ 2 ≤ ‖y‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy1 2
            nlinarith [norm_nonneg y]
      _ = (2 : ℝ) ^ (3 * m) * (1 + ‖y‖) ^ (6 * m) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul]
  have hpos_p : (0 : ℝ) < ∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2) :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by positivity
  have hinv := inv_anti₀ hpos_p hle_prod
  rw [mul_inv] at hinv
  have hprod_inv : (∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2))⁻¹ =
      ∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ := by
    simp [Finset.prod_inv_distrib]
  rw [hprod_inv] at hinv
  calc (1 + ‖y‖)⁻¹ ^ (6 * m)
      = (2 : ℝ) ^ (3 * m) * (((2 : ℝ) ^ (3 * m))⁻¹ * ((1 + ‖y‖) ^ (6 * m))⁻¹) := by
        rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ (2 : ℝ) ^ (3 * m) * ∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by positivity)

lemma norm_schwartz_space_decay {m : ℕ} (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ) (K : ℕ)
    (y : Fin m → Fin 3 → ℝ) :
    (1 + ‖y‖) ^ K * ‖g y‖ ≤ (2 : ℝ) ^ K * (SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ K 0 g) := by
  have h1 : (1 + ‖y‖) ^ K ≤ (2 : ℝ) ^ K * (1 + ‖y‖ ^ K) := by
    have hmax : 1 + ‖y‖ ≤ 2 * max 1 ‖y‖ := by
      have := le_max_left 1 ‖y‖; have := le_max_right 1 ‖y‖; linarith
    calc (1 + ‖y‖) ^ K
        ≤ (2 * max 1 ‖y‖) ^ K := pow_le_pow_left₀ (by positivity) hmax _
      _ = (2 : ℝ) ^ K * (max 1 ‖y‖) ^ K := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ K * (1 + ‖y‖ ^ K) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total 1 ‖y‖ with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg y) K]
  have h0 : ‖g y‖ ≤ SchwartzMap.seminorm ℂ 0 0 g := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 g y
  have hk : ‖y‖ ^ K * ‖g y‖ ≤ SchwartzMap.seminorm ℂ K 0 g := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ K 0 g y
  calc (1 + ‖y‖) ^ K * ‖g y‖
      ≤ (2 : ℝ) ^ K * (1 + ‖y‖ ^ K) * ‖g y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = (2 : ℝ) ^ K * (‖g y‖ + ‖y‖ ^ K * ‖g y‖) := by ring
    _ ≤ (2 : ℝ) ^ K * (SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ K 0 g) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 hk) (by positivity)

lemma norm_shiftedDeltaY_le {m : ℕ} {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    {u : Fin (m + 1) → Momentum} (hu : ‖u‖ ≤ ε₂ / 2) :
    ‖shiftedDeltaY u‖ ≤ ε₂ :=
  (pi_norm_le_iff_of_nonneg hε₂.le).mpr fun j =>
    (pi_norm_le_iff_of_nonneg hε₂.le).mpr fun b => by
      have h1 := abs_le.mp (show |u j.succ b.succ| ≤ ε₂ / 2 by
        simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u j.succ) b.succ).trans (norm_le_pi_norm u j.succ)).trans hu)
      have h2 := abs_le.mp (show |u j.castSucc b.succ| ≤ ε₂ / 2 by
        simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u j.castSucc) b.succ).trans (norm_le_pi_norm u j.castSucc)).trans hu)
      rw [Real.norm_eq_abs, abs_le]; unfold shiftedDeltaY; constructor <;> linarith

lemma continuous_regBumpWeight_mul_regTube4D (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂ : 0 < ε₂)
    {τ : Fin m → ℝ} (hτ : ∀ j, 0 < τ j) :
    Continuous (fun q : (Fin (m + 1) → Momentum) × (Fin m → Fin 3 → ℝ) =>
      (regBumpWeight m ε₂ q.1 : ℂ) *
        regTube4D E m ε₁ hε₁ (fun j => (shiftedTau ε₂ τ q.1 j : ℂ)) (q.2 + shiftedDeltaY q.1)) := by
  have ha_cont : Continuous (fun u : Fin (m + 1) → Momentum => shiftedTau ε₂ τ u) := by
    refine continuous_pi fun j => ?_; unfold shiftedTau; fun_prop
  have hdy_cont : Continuous (fun u : Fin (m + 1) → Momentum => shiftedDeltaY u) := by
    refine continuous_pi fun j => continuous_pi fun b => ?_; unfold shiftedDeltaY; fun_prop
  rw [continuous_iff_continuousAt]; rintro ⟨u₀, y₀⟩
  by_cases hpos_u : ∀ j : Fin m, 0 < shiftedTau ε₂ τ u₀ j
  · have hmem : (fun j : Fin m => (shiftedTau ε₂ τ u₀ j : ℂ)) ∈ RightPolytube (Fin m) := fun j => by
      simpa using hpos_u j
    let f_map : (Fin (m + 1) → Momentum) × (Fin m → Fin 3 → ℝ) → (Fin m → ℂ) × (Fin m → Fin 3 → ℝ) :=
      fun q => (fun j => (shiftedTau ε₂ τ q.1 j : ℂ), q.2 + shiftedDeltaY q.1)
    have hf_cont : Continuous f_map :=
      (continuous_pi fun j => Complex.continuous_ofReal.comp (((continuous_apply j).comp ha_cont).comp continuous_fst)).prodMk
        (continuous_snd.add (hdy_cont.comp continuous_fst))
    have hjoint : ContinuousAt (fun p : (Fin m → ℂ) × (Fin m → Fin 3 → ℝ) => regTube4D E m ε₁ hε₁ p.1 p.2) (f_map (u₀, y₀)) :=
      (regTube4D_continuousOn_joint E m hε₁ hε₁1).continuousAt
        ((isOpen_rightPolytube.prod isOpen_univ).mem_nhds ⟨hmem, trivial⟩)
    have htube_ca : ContinuousAt (fun q => regTube4D E m ε₁ hε₁ (f_map q).1 (f_map q).2) (u₀, y₀) :=
      ContinuousAt.comp (g := fun p : (Fin m → ℂ) × (Fin m → Fin 3 → ℝ) => regTube4D E m ε₁ hε₁ p.1 p.2)
        hjoint hf_cont.continuousAt
    exact (Complex.continuous_ofReal.comp ((regBumpWeight_continuous ε₂).comp continuous_fst)).continuousAt.mul htube_ca
  · push Not at hpos_u; rcases hpos_u with ⟨j₀, hj₀⟩
    have hgt : ε₂ / 2 < ‖u₀‖ := by
      by_contra hle; push Not at hle; linarith [shiftedTau_pos hτ hle j₀]
    have hopen : IsOpen {q : (Fin (m + 1) → Momentum) × (Fin m → Fin 3 → ℝ) | ε₂ / 2 < ‖q.1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
    have hev : (fun q : (Fin (m + 1) → Momentum) × (Fin m → Fin 3 → ℝ) =>
        (regBumpWeight m ε₂ q.1 : ℂ) *
          regTube4D E m ε₁ hε₁ (fun j => (shiftedTau ε₂ τ q.1 j : ℂ)) (q.2 + shiftedDeltaY q.1)) =ᶠ[𝓝 (u₀, y₀)]
        fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hgt) fun q hq => by
        simp [regBumpWeight_eq_zero_of_norm_ge hε₂ hq.le]
    exact continuousAt_const.congr hev.symm

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
