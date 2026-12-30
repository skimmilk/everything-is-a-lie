/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder.DualCouplingAndTorusPartition

/-!
# Exact Finite-Torus `T⁴(L)` Wilson ↔ 't Hooft Disorder-Loop Duality

Defines untwisted and `H²(T⁴; ℤ₂)`-twist-summed Wilson loops and 't Hooft disorder loops on every
periodic 4-torus `T⁴(L)` (`∀ μ, NeZero (L μ)`) and proves:

1. **'t Hooft Disorder Loops & Homological Surface Independence:**
   Flipping `β ↦ -β` on a defect 2-cochain `D : C²(T⁴)` (equivalently inserting
   `∏_{p : D p = 1} exp(-2 β z2Spin (d₁ a p))`) defines `thooftExpect_T4 L β D` (untwisted
   periodic `T⁴(L)` BC) and `thooftExpect_T4_twistSum L β D` (summed over all `64` classes of
   twisted sectors `[B'] ∈ H²(T⁴; ℤ₂)`). Both are invariant under homological deformations
   `D₁ + D₂ = d₁ λ` (`★D₁ - ★D₂ = ∂^*(★λ)`, dual-volume gauge-spin flips), i.e., surface-independent
   within one homology class.
2. **Exact Twisted Wilson ↔ 't Hooft Fourier Duality (`wegner_4d_wilson_thooft_twisted_duality`):**
   On every periodic 4-torus `T⁴(L)`, every `β > 0`, every spanning surface `S₀ : C²(T⁴)` with
   Wilson loop `J = d₁ᵀ S₀` and dual defect surface `D = ★S₀`:
   - **Untwisted periodic-torus Wilson loop ↔ `H²`-twist-summed 't Hooft disorder loop:**
     `wilsonExpect_T4 L β (d₁ᵀ S₀) = thooftExpect_T4_twistSum L (dualBeta β) (★S₀)`.
   - **Untwisted periodic-torus 't Hooft disorder loop ↔ `H²`-twist-summed Wilson loop:**
     `thooftExpect_T4 L β (★S₀) = wilsonExpect_T4_twistSum L (dualBeta β) S₀`.
   - **Exact dual-cocycle ratio representation** and **unconditional upper bound**
     `0 < thooftExpect_T4 L β (★S₀) ≤ 64 * wilsonExpect_T4 L (dualBeta β) (d₁ᵀ S₀)`.
3. **Concrete `L = 2` (`T⁴(2, 2, 2, 2)`) Self-Duality & Wilson ↔ 't Hooft Witness.**
-/

namespace SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder

open scoped BigOperators
open SymmetryPhysics.LatticeGauge
open SymmetryPhysics.LatticeGauge.WegnerDuality4D

private instance instDecMemKerD1T (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    DecidablePred (· ∈ LinearMap.ker (d1T L)) :=
  fun S => decidable_of_iff (d1T L S = 0) LinearMap.mem_ker.symm

private instance instDecMemKerD2 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    DecidablePred (· ∈ LinearMap.ker (d2 L)) :=
  fun B => decidable_of_iff (d2 L B = 0) LinearMap.mem_ker.symm

/-! ### 1. Wilson & 't Hooft Disorder-Loop Correlators on `T⁴(L)` -/

/-- Unnormalized Wilson-loop correlator on `T⁴(L)` in background 2-form field `B : C2 L`. -/
noncomputable def Z_T4_Wilson (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : C2 L) (J : C1 L) : ℝ :=
  (1 / (2 : ℝ) ^ Fintype.card (Cell L 1)) *
    ∑ a : C1 L, z2Spin (dot L 1 J a) * ∏ p : Cell L 2, Real.exp (β * z2Spin (d1 L a p + B p))

/-- Background 1-form gauge-invariant Wilson-surface correlator `(-1)^⟨S₀, B⟩ Z_T4_Wilson(β, B, ∂S₀)`. -/
noncomputable def Z_T4_WilsonSurf (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : C2 L) (S₀ : C2 L) : ℝ :=
  z2Spin (dot L 2 S₀ B) * Z_T4_Wilson L β B (d1T L S₀)

lemma Z_T4_WilsonSurf_zero_bg (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) (S₀ : C2 L) :
    Z_T4_WilsonSurf L β 0 S₀ = Z_T4_Wilson L β 0 (d1T L S₀) := by
  unfold Z_T4_WilsonSurf
  have h0 : dot L 2 S₀ 0 = 0 := by simp [dot]
  rw [h0, z2Spin_zero, one_mul]

/-- Exact background 1-form gauge invariance of `Z_T4_WilsonSurf`: shifting `B ↦ B + d₁ λ`
leaves `Z_T4_WilsonSurf` invariant. -/
theorem Z_T4_WilsonSurf_gauge_invariant (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : C2 L) (S₀ : C2 L) (lam : C1 L) :
    Z_T4_WilsonSurf L β (B + d1 L lam) S₀ = Z_T4_WilsonSurf L β B S₀ := by
  unfold Z_T4_WilsonSurf Z_T4_Wilson
  rw [dot_add_right, z2Spin_add]
  have hmul : z2Spin (dot L 2 S₀ B) * z2Spin (dot L 2 S₀ (d1 L lam)) *
      ((1 / (2 : ℝ) ^ Fintype.card (Cell L 1)) *
        ∑ a : C1 L, z2Spin (dot L 1 (d1T L S₀) a) *
          ∏ p : Cell L 2, Real.exp (β * z2Spin (d1 L a p + (B + d1 L lam) p))) =
      z2Spin (dot L 2 S₀ B) *
      ((1 / (2 : ℝ) ^ Fintype.card (Cell L 1)) *
        ∑ a : C1 L, z2Spin (dot L 2 S₀ (d1 L lam)) * (z2Spin (dot L 1 (d1T L S₀) a) *
          ∏ p : Cell L 2, Real.exp (β * z2Spin (d1 L a p + (B + d1 L lam) p)))) := by
    rw [← Finset.mul_sum]; ring
  rw [hmul]; congr 2
  refine Fintype.sum_equiv (Equiv.addRight lam) _ _ fun a => ?_
  have hphase : dot L 2 S₀ (d1 L lam) + dot L 1 (d1T L S₀) a = dot L 1 (d1T L S₀) (a + lam) := by
    rw [dot_add_right, dot_comm L 2 S₀ (d1 L lam), dot_coboundary, dot_comm L 1 lam (d1T L S₀),
      add_comm]
  have hprod : (∏ p : Cell L 2, Real.exp (β * z2Spin (d1 L a p + (B + d1 L lam) p))) =
      ∏ p : Cell L 2, Real.exp (β * z2Spin (d1 L (a + lam) p + B p)) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    have harg : d1 L a p + (B + d1 L lam) p = d1 L (a + lam) p + B p := by
      simp only [Pi.add_apply, map_add]; ring
    rw [harg]
  rw [← mul_assoc, ← z2Spin_add, hphase, hprod]; rfl

/-- Descended Wilson-surface correlator on `H²(T⁴; ℤ₂)`. -/
noncomputable def Z_T4_WilsonSurf_H2 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (S₀ : C2 L) : H2 L → ℝ :=
  Quotient.lift (fun B : LinearMap.ker (d2 L) => Z_T4_WilsonSurf L β B.1 S₀) (by
    intro B₁ B₂ hrel
    rcases (Submodule.quotientRel_def (coboundarySubmodule L 1)).mp hrel with ⟨lam, hlam⟩
    have hEq : B₁.1 = B₂.1 + d1 L lam := by
      have h1 : B₁.1 + B₂.1 = d1 L lam := by simpa [z2fun_sub_eq_add] using hlam.symm
      calc B₁.1 = B₂.1 + (B₁.1 + B₂.1) := by
            rw [add_comm B₁.1 B₂.1, ← add_assoc, z2fun_add_self, zero_add]
        _ = B₂.1 + d1 L lam := by rw [h1]
    rw [hEq, Z_T4_WilsonSurf_gauge_invariant])

/-- Descended shifted-defect partition function `[B'] ↦ Z_T4 L β (D + B')` on `H²(T⁴; ℤ₂)`. -/
noncomputable def Z_T4_shifted_H2 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (D : C2 L) : H2 L → ℝ :=
  Quotient.lift (fun B : LinearMap.ker (d2 L) => Z_T4 L β (D + B.1)) (by
    intro B₁ B₂ hrel
    rcases (Submodule.quotientRel_def (coboundarySubmodule L 1)).mp hrel with ⟨lam, hlam⟩
    have hB : B₁.1 = B₂.1 + d1 L lam := by
      have h1 : B₁.1 + B₂.1 = d1 L lam := by simpa [z2fun_sub_eq_add] using hlam.symm
      calc B₁.1 = B₂.1 + (B₁.1 + B₂.1) := by
            rw [add_comm B₁.1 B₂.1, ← add_assoc, z2fun_add_self, zero_add]
        _ = B₂.1 + d1 L lam := by rw [h1]
    have hEq : D + B₁.1 = (D + B₂.1) + d1 L lam := by
      ext p; simp only [Pi.add_apply, hB]; ring
    rw [hEq, Z_T4_gauge_invariant])

@[simp]
lemma Z_T4_WilsonSurf_H2_mk (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (S₀ : C2 L) (B : C2 L) (hB : d2 L B = 0) :
    Z_T4_WilsonSurf_H2 L β S₀ (mkH2 L B hB) = Z_T4_WilsonSurf L β B S₀ := rfl

@[simp]
lemma Z_T4_shifted_H2_mk (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (D : C2 L) (B : C2 L) (hB : d2 L B = 0) :
    Z_T4_shifted_H2 L β D (mkH2 L B hB) = Z_T4 L β (D + B) := rfl

/-- Untwisted periodic-torus Wilson-loop expectation `⟨W_J⟩_{T⁴(L)}(β)` (summing over all link
configurations on `T⁴(L)`, including all `16` flat holonomy sectors). -/
noncomputable def wilsonExpect_T4 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (J : C1 L) : ℝ :=
  Z_T4_Wilson L β 0 J / Z_T4 L β 0

/-- `H²(T⁴; ℤ₂)`-twist-summed Wilson-loop expectation on `T⁴(L)` (summing over all `64` background
2-form flux sectors `[B] ∈ H²(T⁴; ℤ₂)`). -/
noncomputable def wilsonExpect_T4_twistSum (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (S₀ : C2 L) : ℝ :=
  (∑ B : H2 L, Z_T4_WilsonSurf_H2 L β S₀ B) / (∑ B : H2 L, Z_T4_H2 L β B)

/-- Untwisted periodic-torus 't Hooft disorder-loop expectation `⟨V_D⟩_{T⁴(L)}(β)` on `T⁴(L)`,
obtained by flipping `β ↦ -β` on the defect 2-cochain `D` (equivalently inserting
`∏_{p : D p = 1} exp(-2 β z2Spin (d₁ a p))`). -/
noncomputable def thooftExpect_T4 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (D : C2 L) : ℝ :=
  Z_T4 L β D / Z_T4 L β 0

/-- `H²(T⁴; ℤ₂)`-twist-summed 't Hooft disorder-loop expectation on `T⁴(L)`, summing over all `64`
classes of dual twisted sectors `[B'] ∈ H²(T⁴; ℤ₂)`. -/
noncomputable def thooftExpect_T4_twistSum (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (D : C2 L) : ℝ :=
  (∑ B' : H2 L, Z_T4_shifted_H2 L β D B') / (∑ B' : H2 L, Z_T4_H2 L β B')

/-- Equivalent defect-insertion form of `thooftExpect_T4`: flipping `β ↦ -β` on `D` equals
inserting `∏_{p : D p = 1} exp(-2 β z2Spin (d₁ a p))`. -/
theorem thooftExpect_T4_eq_defect_insertion (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (D : C2 L) :
    thooftExpect_T4 L β D =
      ((1 / (2 : ℝ) ^ Fintype.card (Cell L 1)) *
        ∑ a : C1 L,
          (∏ p ∈ Finset.univ.filter (fun p : Cell L 2 => D p = 1),
            Real.exp (-2 * β * z2Spin (d1 L a p))) *
          ∏ p : Cell L 2, Real.exp (β * z2Spin (d1 L a p))) /
      Z_T4 L β 0 := by
  unfold thooftExpect_T4 Z_T4
  congr 1; congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (∏ p ∈ Finset.univ.filter (fun p : Cell L 2 => D p = 1),
      Real.exp (-2 * β * z2Spin (d1 L a p))) =
      ∏ p : Cell L 2, if D p = 1 then Real.exp (-2 * β * z2Spin (d1 L a p)) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rcases z2_cases (D p) with hp | hp
  · simp [hp]
  · simp only [hp, ↓reduceIte, ← Real.exp_add, z2Spin_add, z2Spin_one]
    congr 1; ring

theorem thooftExpect_T4_pos (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) (D : C2 L) :
    0 < thooftExpect_T4 L β D :=
  div_pos (Z_T4_pos L β D) (Z_T4_pos L β 0)

/-- **Exact Homological Surface Independence of 't Hooft Disorder Loops on `T⁴(L)`:**
whenever two dual 2-surfaces `D₁, D₂` lie in the same homology class (`∃ λ : C1 L, D₁ + D₂ = d₁ λ`,
equivalently `★D₁ - ★D₂ = ∂^*(★λ)` by a dual-volume gauge-spin flip — automatically sharing the
same dual boundary `∂^* D₁ = ∂^* D₂`), both untwisted and `H²`-twist-summed 't Hooft disorder-loop
expectations coincide identically. -/
theorem thooftExpect_T4_surface_independent (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) {D₁ D₂ : C2 L} (hHom : ∃ lam : C1 L, D₁ + D₂ = d1 L lam) :
    d1T L (hodge22 L D₁) = d1T L (hodge22 L D₂) ∧
    thooftExpect_T4 L β D₁ = thooftExpect_T4 L β D₂ ∧
    thooftExpect_T4_twistSum L β D₁ = thooftExpect_T4_twistSum L β D₂ := by
  rcases hHom with ⟨lam, hlam⟩
  have hEq : D₁ = D₂ + d1 L lam := by
    calc D₁ = D₂ + (D₁ + D₂) := by rw [add_comm D₁ D₂, ← add_assoc, z2fun_add_self, zero_add]
      _ = D₂ + d1 L lam := by rw [hlam]
  have hBdry : d1T L (hodge22 L D₁) = d1T L (hodge22 L D₂) := by
    apply (hodge13 L).injective
    rw [← d2_hodge22, ← d2_hodge22, hodge22_involutive, hodge22_involutive, hEq, map_add]
    have hd2d1 : d2 L (d1 L lam) = 0 := congrFun (congrArg DFunLike.coe (d2_comp_d1 L)) lam
    rw [hd2d1, add_zero]
  have hUntw : thooftExpect_T4 L β D₁ = thooftExpect_T4 L β D₂ := by
    unfold thooftExpect_T4; rw [hEq, Z_T4_gauge_invariant]
  have hTw : thooftExpect_T4_twistSum L β D₁ = thooftExpect_T4_twistSum L β D₂ := by
    unfold thooftExpect_T4_twistSum
    refine congrArg (· / ∑ B' : H2 L, Z_T4_H2 L β B') (Finset.sum_congr rfl fun B' _ => ?_)
    induction B' using Submodule.Quotient.induction_on with | _ B'sub =>
    change Z_T4 L β (D₁ + B'sub.1) = Z_T4 L β (D₂ + B'sub.1)
    have hAdd : D₁ + B'sub.1 = (D₂ + B'sub.1) + d1 L lam := by
      ext p; simp only [Pi.add_apply, hEq]; ring
    rw [hAdd, Z_T4_gauge_invariant]
  exact ⟨hBdry, hUntw, hTw⟩

/-! ### 2. Exact High-Temperature Expansion & Twisted Wilson ↔ 't Hooft Fourier Duality -/

/-- Exact dual-cocycle expansion of `Z_T4_WilsonSurf L β B S₀`. -/
theorem Z_T4_WilsonSurf_dual_cocycle_expansion (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : C2 L) (S₀ : C2 L) :
    Z_T4_WilsonSurf L β B S₀ =
      (Real.cosh β) ^ Fintype.card (Cell L 2) *
        ∑ C : LinearMap.ker (d2 L),
          z2Spin (dot L 2 (hodge22 L C.1) B) * (Real.tanh β) ^ hammingWeight (hodge22 L S₀ + C.1) := by
  have hprod_tanh : ∀ S : C2 L,
      ∏ p : Cell L 2, (if S p = 1 then Real.tanh β else 1) = (Real.tanh β) ^ hammingWeight S := fun S => by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hammingWeight]
  unfold Z_T4_WilsonSurf Z_T4_Wilson
  have hprod : ∀ a : C1 L,
      z2Spin (dot L 1 (d1T L S₀) a) * ∏ p : Cell L 2, Real.exp (β * z2Spin (d1 L a p + B p)) =
        (Real.cosh β) ^ Fintype.card (Cell L 2) *
          ∑ S : C2 L, (Real.tanh β) ^ hammingWeight S *
            z2Spin (dot L 2 S B) * z2Spin (dot L 1 (d1T L (S + S₀)) a) := fun a => by
    simp_rw [exp_z2Spin_char_all]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_sum,
      ← mul_assoc, mul_comm (z2Spin (dot L 1 (d1T L S₀) a)), mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, hprod_tanh, ← z2Spin_sum]
    have hdot : (∑ p : Cell L 2, S p * (d1 L a p + B p)) = dot L 2 S B + dot L 1 (d1T L S) a := by
      have h1 : (∑ p : Cell L 2, S p * (d1 L a p + B p)) = dot L 2 S (d1 L a) + dot L 2 S B := by
        simp [dot, mul_add, Finset.sum_add_distrib]
      rw [h1, dot_comm L 2 S (d1 L a), dot_coboundary, dot_comm L 1 a (d1T L S), add_comm]
    rw [hdot, z2Spin_add, map_add, dot_add_left, z2Spin_add]; ring
  simp_rw [hprod, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ S : C2 L,
      (∑ a : C1 L, (Real.tanh β) ^ hammingWeight S * z2Spin (dot L 2 S B) *
          z2Spin (dot L 1 (d1T L (S + S₀)) a)) =
        if d1T L (S + S₀) = 0 then
          (2 : ℝ) ^ Fintype.card (Cell L 1) * (z2Spin (dot L 2 S B) * (Real.tanh β) ^ hammingWeight S)
        else 0 := fun S => by
    rw [← Finset.mul_sum, sum_z2Spin_dot1_all]
    split_ifs <;> ring
  simp_rw [hinner]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hshift : (∑ S ∈ Finset.univ.filter (fun S : C2 L => d1T L (S + S₀) = 0),
        z2Spin (dot L 2 S B) * (Real.tanh β) ^ hammingWeight S) =
      ∑ S' : LinearMap.ker (d1T L),
        z2Spin (dot L 2 S₀ B) * (z2Spin (dot L 2 S'.1 B) * (Real.tanh β) ^ hammingWeight (S₀ + S'.1)) := by
    refine Finset.sum_bij (fun S hS => ⟨S + S₀, LinearMap.mem_ker.mpr (Finset.mem_filter.mp hS).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun S₁ _ S₂ _ h => add_right_cancel (congrArg Subtype.val h))
      (fun S' _ => ⟨S₀ + S'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have : S₀ + S'.1 + S₀ = S'.1 := by rw [add_comm S₀ S'.1, add_assoc, z2fun_add_self, add_zero]
        rw [this]; exact LinearMap.mem_ker.mp S'.2⟩, Subtype.ext (by
          change S₀ + S'.1 + S₀ = S'.1; rw [add_comm S₀ S'.1, add_assoc, z2fun_add_self, add_zero])⟩)
      (fun S _ => by
        have hS : S = S₀ + (S + S₀) := by rw [add_comm S S₀, ← add_assoc, z2fun_add_self, zero_add]
        conv_lhs => rw [hS]
        rw [dot_add_left, z2Spin_add]; ring)
  rw [hshift, ← Finset.mul_sum]
  have h2ne : (2 : ℝ) ^ Fintype.card (Cell L 1) ≠ 0 := by positivity
  have hsp : z2Spin (dot L 2 S₀ B) * z2Spin (dot L 2 S₀ B) = 1 := by
    rcases z2_cases (dot L 2 S₀ B) with h | h <;> simp [z2Spin, h]
  have hcancel : z2Spin (dot L 2 S₀ B) * (1 / (2 : ℝ) ^ Fintype.card (Cell L 1) *
      ((Real.cosh β) ^ Fintype.card (Cell L 2) *
        ((2 : ℝ) ^ Fintype.card (Cell L 1) *
          (z2Spin (dot L 2 S₀ B) *
            ∑ S' : LinearMap.ker (d1T L),
              z2Spin (dot L 2 S'.1 B) * (Real.tanh β) ^ hammingWeight (S₀ + S'.1))))) =
      (Real.cosh β) ^ Fintype.card (Cell L 2) *
        ∑ S' : LinearMap.ker (d1T L),
          z2Spin (dot L 2 S'.1 B) * (Real.tanh β) ^ hammingWeight (S₀ + S'.1) := by
    calc _ = (z2Spin (dot L 2 S₀ B) * z2Spin (dot L 2 S₀ B)) *
          ((2 : ℝ) ^ Fintype.card (Cell L 1) / (2 : ℝ) ^ Fintype.card (Cell L 1)) *
          ((Real.cosh β) ^ Fintype.card (Cell L 2) *
            ∑ S' : LinearMap.ker (d1T L),
              z2Spin (dot L 2 S'.1 B) * (Real.tanh β) ^ hammingWeight (S₀ + S'.1)) := by ring
      _ = _ := by rw [hsp, div_self h2ne, one_mul, one_mul]
  rw [hcancel]; congr 1
  refine Fintype.sum_equiv (hodge22KerEquiv L).toEquiv _ _ fun S' => ?_
  change z2Spin (dot L 2 S'.1 B) * (Real.tanh β) ^ hammingWeight (S₀ + S'.1) =
    z2Spin (dot L 2 (hodge22 L (hodge22 L S'.1)) B) *
      (Real.tanh β) ^ hammingWeight (hodge22 L S₀ + hodge22 L S'.1)
  rw [hodge22_involutive, ← map_add, hammingWeight_hodge22]

/-- **Exact Twisted Wilson ↔ 't Hooft Fourier Duality on `T⁴(L)` (`∀ L, ∀ β > 0, ∀ S₀, ∀ B'`):**
the 4D 1-form gauging Fourier transform over all `64` classes `[B] ∈ H²(T⁴; ℤ₂)` maps
`Z_T4_WilsonSurf_H2 L β S₀` to `Z_T4_shifted_H2 L (dualBeta β) (★S₀)` with exact prefactor
`(sinh(2β))^(|C²|/2)`. -/
theorem wegner_4d_wilson_thooft_twisted_duality (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 < β) (S₀ : C2 L) (B' : H2 L) :
    (1 / 8 : ℝ) * ∑ B : H2 L, z2Spin (h2Pairing L B B') * Z_T4_WilsonSurf_H2 L β S₀ B =
      (Real.sinh (2 * β)) ^ (Fintype.card (Cell L 2) / 2) *
        Z_T4_shifted_H2 L (dualBeta β) (hodge22 L S₀) B' := by
  induction B' using Submodule.Quotient.induction_on with | _ B'sub =>
  rcases B'sub with ⟨B', hB'⟩
  have hB'0 : d2 L B' = 0 := LinearMap.mem_ker.mp hB'
  change (1 / 8 : ℝ) * ∑ B : H2 L, z2Spin (h2Pairing L B (mkH2 L B' hB'0)) * Z_T4_WilsonSurf_H2 L β S₀ B =
    (Real.sinh (2 * β)) ^ (Fintype.card (Cell L 2) / 2) * Z_T4 L (dualBeta β) (hodge22 L S₀ + B')
  have hexp : ∀ B : H2 L,
      Z_T4_WilsonSurf_H2 L β S₀ B = (Real.cosh β) ^ Fintype.card (Cell L 2) *
        ∑ C : LinearMap.ker (d2 L),
          z2Spin (h2Pairing L B (mkH2 L C.1 (LinearMap.mem_ker.mp C.2))) *
            (Real.tanh β) ^ hammingWeight (hodge22 L S₀ + C.1) := fun B => by
    induction B using Submodule.Quotient.induction_on with | _ Bsub =>
    rcases Bsub with ⟨B0, hB0⟩
    change Z_T4_WilsonSurf L β B0 S₀ = _
    rw [Z_T4_WilsonSurf_dual_cocycle_expansion]; congr 1
    refine Finset.sum_congr rfl fun C _ => ?_
    congr 2; change dot L 2 (hodge22 L C.1) B0 = dot L 2 B0 (hodge22 L C.1); rw [dot_comm]
  simp_rw [hexp, mul_left_comm (z2Spin _) ((Real.cosh β) ^ _), ← Finset.mul_sum]
  have hswap : (∑ B : H2 L, z2Spin (h2Pairing L B (mkH2 L B' hB'0)) *
      ∑ C : LinearMap.ker (d2 L), z2Spin (h2Pairing L B (mkH2 L C.1 (LinearMap.mem_ker.mp C.2))) *
          (Real.tanh β) ^ hammingWeight (hodge22 L S₀ + C.1)) =
    ∑ C : LinearMap.ker (d2 L), ∑ B : H2 L, z2Spin (h2Pairing L B (mkH2 L B' hB'0)) *
        (z2Spin (h2Pairing L B (mkH2 L C.1 (LinearMap.mem_ker.mp C.2))) *
          (Real.tanh β) ^ hammingWeight (hodge22 L S₀ + C.1)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ C : LinearMap.ker (d2 L),
      (∑ B : H2 L, z2Spin (h2Pairing L B (mkH2 L B' hB'0)) *
          (z2Spin (h2Pairing L B (mkH2 L C.1 (LinearMap.mem_ker.mp C.2))) *
            (Real.tanh β) ^ hammingWeight (hodge22 L S₀ + C.1))) =
        64 * (if mkH2 L C.1 (LinearMap.mem_ker.mp C.2) = mkH2 L B' hB'0
              then (Real.tanh β) ^ hammingWeight (hodge22 L S₀ + C.1) else 0) := fun C => by
    have hrewrite : ∀ B : H2 L,
        z2Spin (h2Pairing L B (mkH2 L B' hB'0)) *
          (z2Spin (h2Pairing L B (mkH2 L C.1 (LinearMap.mem_ker.mp C.2))) *
            (Real.tanh β) ^ hammingWeight (hodge22 L S₀ + C.1)) =
        z2Spin (h2Pairing L B (mkH2 L C.1 (LinearMap.mem_ker.mp C.2) + mkH2 L B' hB'0)) *
          (Real.tanh β) ^ hammingWeight (hodge22 L S₀ + C.1) := fun B => by
      rw [map_add, z2Spin_add]; ring
    simp_rw [hrewrite, ← Finset.sum_mul, sum_z2Spin_h2Pairing_all]
    have hself : mkH2 L B' hB'0 + mkH2 L B' hB'0 = 0 := by
      change Submodule.Quotient.mk (⟨B', hB'⟩ + ⟨B', hB'⟩ : LinearMap.ker (d2 L)) = 0
      rw [show (⟨B', hB'⟩ + ⟨B', hB'⟩ : LinearMap.ker (d2 L)) = 0 from Subtype.ext (z2fun_add_self B')]
      rfl
    have hzero : (mkH2 L C.1 (LinearMap.mem_ker.mp C.2) + mkH2 L B' hB'0 = 0) ↔
        mkH2 L C.1 (LinearMap.mem_ker.mp C.2) = mkH2 L B' hB'0 :=
      ⟨fun h => by
        calc mkH2 L C.1 (LinearMap.mem_ker.mp C.2)
            = mkH2 L C.1 (LinearMap.mem_ker.mp C.2) + (mkH2 L B' hB'0 + mkH2 L B' hB'0) := by
                rw [hself, add_zero]
          _ = (mkH2 L C.1 (LinearMap.mem_ker.mp C.2) + mkH2 L B' hB'0) + mkH2 L B' hB'0 := by abel
          _ = mkH2 L B' hB'0 := by rw [h, zero_add],
       fun h => by rw [h, hself]⟩
    by_cases hC : mkH2 L C.1 (LinearMap.mem_ker.mp C.2) = mkH2 L B' hB'0
    · rw [if_pos (hzero.mpr hC), if_pos hC]
    · rw [if_neg (mt hzero.mp hC), if_neg hC]; ring
  rw [Finset.sum_congr rfl (fun C _ => hinner C), ← Finset.mul_sum]
  rw [sum_coset_eq_inv_card_ker_d1_all L B' hB'0 (fun F => (Real.tanh β) ^ hammingWeight (hodge22 L S₀ + F))]
  have hreord : ∀ a : C1 L, hodge22 L S₀ + (d1 L a + B') = d1 L a + (hodge22 L S₀ + B') := fun a => by
    abel
  simp_rw [hreord, tanh_pow_hammingWeight_eq_dual_boltzmann_all L hβ, ← Finset.mul_sum]
  unfold Z_T4
  exact tor_duality_prefactor_alg L hβ _

/-- **Exact Untwisted 't Hooft ↔ `H²`-Twist-Summed Wilson Duality on `T⁴(L)` (`∀ L, ∀ β > 0`):**
the untwisted periodic-torus 't Hooft disorder-loop expectation at `β` equals the `H²(T⁴; ℤ₂)`-
twist-summed Wilson-loop expectation at `dualBeta β`. -/
theorem thooftExpect_T4_eq_wilson_twistSum (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 < β) (S₀ : C2 L) :
    thooftExpect_T4 L β (hodge22 L S₀) = wilsonExpect_T4_twistSum L (dualBeta β) S₀ := by
  have hβ' : 0 < dualBeta β := dualBeta_pos hβ
  have hNum := wegner_4d_wilson_thooft_twisted_duality L hβ' S₀ 0
  have hDen := wegner_4d_gauging_identity L hβ'
  have h0 : (0 : H2 L) = mkH2 L 0 (map_zero _) := rfl
  simp only [map_zero, z2Spin_zero, one_mul, dualBeta_involutive hβ] at hNum hDen
  rw [h0, Z_T4_shifted_H2_mk, add_zero] at hNum
  have hShPos : 0 < (Real.sinh (2 * dualBeta β)) ^ (Fintype.card (Cell L 2) / 2) := by
    have hsp : 0 < Real.sinh (2 * dualBeta β) := by
      rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -(2 * dualBeta β) < 2 * dualBeta β by linarith)]
    exact pow_pos hsp _
  have hZ0Pos : 0 < Z_T4 L β 0 := Z_T4_pos L β 0
  have hDenPos : 0 < ∑ B : H2 L, Z_T4_H2 L (dualBeta β) B :=
    Finset.sum_pos (fun B _ => Z_T4_H2_pos L (dualBeta β) B) ⟨0, Finset.mem_univ _⟩
  unfold thooftExpect_T4 wilsonExpect_T4_twistSum
  rw [div_eq_div_iff hZ0Pos.ne' hDenPos.ne']
  have hPrefNe : (1 / 8 : ℝ) * (Real.sinh (2 * dualBeta β)) ^ (Fintype.card (Cell L 2) / 2) ≠ 0 := by
    positivity
  apply mul_left_cancel₀ hPrefNe
  calc (1 / 8 : ℝ) * (Real.sinh (2 * dualBeta β)) ^ (Fintype.card (Cell L 2) / 2) *
        (Z_T4 L β (hodge22 L S₀) * ∑ B : H2 L, Z_T4_H2 L (dualBeta β) B)
      = ((Real.sinh (2 * dualBeta β)) ^ (Fintype.card (Cell L 2) / 2) * Z_T4 L β (hodge22 L S₀)) *
          ((1 / 8 : ℝ) * ∑ B : H2 L, Z_T4_H2 L (dualBeta β) B) := by ring
    _ = ((1 / 8 : ℝ) * ∑ B : H2 L, Z_T4_WilsonSurf_H2 L (dualBeta β) S₀ B) *
          ((Real.sinh (2 * dualBeta β)) ^ (Fintype.card (Cell L 2) / 2) * Z_T4 L β 0) := by
          rw [← hNum, hDen]
    _ = (1 / 8 : ℝ) * (Real.sinh (2 * dualBeta β)) ^ (Fintype.card (Cell L 2) / 2) *
          ((∑ B : H2 L, Z_T4_WilsonSurf_H2 L (dualBeta β) S₀ B) * Z_T4 L β 0) := by ring

/-- **Exact Untwisted Wilson ↔ `H²`-Twist-Summed 't Hooft Duality on `T⁴(L)` (`∀ L, ∀ β > 0`):**
the untwisted periodic-torus Wilson-loop expectation at `β` equals the `H²(T⁴; ℤ₂)`-twist-summed
't Hooft disorder-loop expectation (summed over all `64` dual flux sectors) at `dualBeta β`. -/
theorem wilsonExpect_T4_eq_thooft_twistSum (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 < β) (S₀ : C2 L) :
    wilsonExpect_T4 L β (d1T L S₀) = thooftExpect_T4_twistSum L (dualBeta β) (hodge22 L S₀) := by
  have hSumEq : ∀ (f : H2 L → ℝ) (g : H2 L → ℝ) (c : ℝ),
      (∀ B' : H2 L, (1 / 8 : ℝ) * ∑ B : H2 L, z2Spin (h2Pairing L B B') * f B = c * g B') →
      c * ∑ B' : H2 L, g B' = 8 * f 0 := fun f g c h => by
    rw [Finset.mul_sum]
    calc ∑ B' : H2 L, c * g B'
        = ∑ B' : H2 L, (1 / 8 : ℝ) * ∑ B : H2 L, z2Spin (h2Pairing L B B') * f B :=
            Finset.sum_congr rfl fun B' _ => (h B').symm
      _ = (1 / 8 : ℝ) * ∑ B : H2 L, (∑ B' : H2 L, z2Spin (h2Pairing L B' B)) * f B := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun B _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun B' _ => by rw [h2Pairing_symm]
      _ = (1 / 8 : ℝ) * ∑ B : H2 L, (if B = 0 then (64 : ℝ) else 0) * f B := by
            congr 1; refine Finset.sum_congr rfl fun B _ => by rw [sum_z2Spin_h2Pairing_all]
      _ = 8 * f 0 := by
            rw [Finset.sum_eq_single (0 : H2 L)]
            · simp; ring
            · intro B _ hB; simp [hB]
            · intro h; exact absurd (Finset.mem_univ (0 : H2 L)) h
  set c := (Real.sinh (2 * β)) ^ (Fintype.card (Cell L 2) / 2)
  have hNum := hSumEq (Z_T4_WilsonSurf_H2 L β S₀) (Z_T4_shifted_H2 L (dualBeta β) (hodge22 L S₀)) c
    (wegner_4d_wilson_thooft_twisted_duality L hβ S₀)
  have hDen := hSumEq (Z_T4_H2 L β) (Z_T4_H2 L (dualBeta β)) c
    (wegner_4d_twisted_duality L hβ)
  have hW0 : Z_T4_WilsonSurf_H2 L β S₀ 0 = Z_T4_Wilson L β 0 (d1T L S₀) := by
    change Z_T4_WilsonSurf L β 0 S₀ = _; exact Z_T4_WilsonSurf_zero_bg L β S₀
  have hZ0 : Z_T4_H2 L β 0 = Z_T4 L β 0 := rfl
  rw [hW0] at hNum; rw [hZ0] at hDen
  have hcPos : 0 < c := by
    have hsp : 0 < Real.sinh (2 * β) := by
      rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -(2 * β) < 2 * β by linarith)]
    exact pow_pos hsp _
  have hZ0Pos : 0 < Z_T4 L β 0 := Z_T4_pos L β 0
  have hDenPos : 0 < ∑ B' : H2 L, Z_T4_H2 L (dualBeta β) B' :=
    Finset.sum_pos (fun B' _ => Z_T4_H2_pos L (dualBeta β) B') ⟨0, Finset.mem_univ _⟩
  unfold wilsonExpect_T4 thooftExpect_T4_twistSum
  rw [div_eq_div_iff hZ0Pos.ne' hDenPos.ne']
  have h8cNe : 8 * c ≠ 0 := by positivity
  apply mul_left_cancel₀ h8cNe
  calc 8 * c * (Z_T4_Wilson L β 0 (d1T L S₀) * ∑ B' : H2 L, Z_T4_H2 L (dualBeta β) B')
      = (8 * Z_T4_Wilson L β 0 (d1T L S₀)) * (c * ∑ B' : H2 L, Z_T4_H2 L (dualBeta β) B') := by ring
    _ = (c * ∑ B' : H2 L, Z_T4_shifted_H2 L (dualBeta β) (hodge22 L S₀) B') * (8 * Z_T4 L β 0) := by
        rw [← hNum, hDen]
    _ = 8 * c * ((∑ B' : H2 L, Z_T4_shifted_H2 L (dualBeta β) (hodge22 L S₀) B') * Z_T4 L β 0) := by ring

/-- Exact dual-cocycle ratio formula for `thooftExpect_T4 L β (★S₀)` (`∀ L, ∀ β > 0`). -/
theorem thooftExpect_T4_eq_dual_cocycle_ratio (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 < β) (S₀ : C2 L) :
    thooftExpect_T4 L β (hodge22 L S₀) =
      (∑ C : LinearMap.ker (d2 L),
        z2Spin (dot L 2 S₀ C.1) * (Real.exp (-2 * dualBeta β)) ^ hammingWeight C.1) /
      (∑ C : LinearMap.ker (d2 L), (Real.exp (-2 * dualBeta β)) ^ hammingWeight C.1) := by
  unfold thooftExpect_T4
  rw [Z_T4_dual_cocycle_expansion, Z_T4_dual_cocycle_expansion]
  have hcNe : (Real.cosh β) ^ Fintype.card (Cell L 2) ≠ 0 := pow_ne_zero _ (Real.cosh_pos β).ne'
  rw [mul_div_mul_left _ _ hcNe, exp_neg_two_mul_dualBeta hβ]
  congr 1
  · refine Finset.sum_congr rfl fun C _ => ?_
    rw [hodge22_self_adjoint, hodge22_involutive, dot_comm]
  · refine Finset.sum_congr rfl fun C _ => ?_
    have h0 : dot L 2 (hodge22 L C.1) 0 = 0 := by simp [dot]
    rw [h0, z2Spin_zero, one_mul]

/-- **Unconditional Finite-Torus Upper Bound (`∀ L, ∀ β > 0`):**
`0 < thooftExpect_T4 L β (★S₀) ≤ 64 * wilsonExpect_T4 L (dualBeta β) (d₁ᵀ S₀)`. -/
theorem thooftExpect_T4_le_64_wilson (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 < β) (S₀ : C2 L) :
    thooftExpect_T4 L β (hodge22 L S₀) ≤ 64 * wilsonExpect_T4 L (dualBeta β) (d1T L S₀) := by
  have hD := wilsonExpect_T4_eq_thooft_twistSum L (dualBeta_pos hβ) S₀
  rw [dualBeta_involutive hβ] at hD
  rw [hD]
  unfold thooftExpect_T4 thooftExpect_T4_twistSum
  have hNumGe : Z_T4 L β (hodge22 L S₀) ≤ ∑ B' : H2 L, Z_T4_shifted_H2 L β (hodge22 L S₀) B' := by
    have h0 : Z_T4_shifted_H2 L β (hodge22 L S₀) 0 = Z_T4 L β (hodge22 L S₀) := by
      change Z_T4 L β (hodge22 L S₀ + 0) = _; rw [add_zero]
    rw [← h0]
    exact Finset.single_le_sum (fun B' _ => by
      induction B' using Submodule.Quotient.induction_on with | _ B'sub => exact (Z_T4_pos L β _).le)
      (Finset.mem_univ (0 : H2 L))
  have hDenLe : ∑ B' : H2 L, Z_T4_H2 L β B' ≤ 64 * Z_T4 L β 0 := by
    calc ∑ B' : H2 L, Z_T4_H2 L β B'
        ≤ ∑ _B' : H2 L, Z_T4 L β 0 := Finset.sum_le_sum fun B' _ => Z_T4_H2_le_untwisted L hβ.le B'
      _ = 64 * Z_T4 L β 0 := by
          rw [Finset.sum_const, Finset.card_univ, card_H2 L, nsmul_eq_mul]; norm_num
  have hDenPos : 0 < ∑ B' : H2 L, Z_T4_H2 L β B' :=
    Finset.sum_pos (fun B' _ => Z_T4_H2_pos L β B') ⟨0, Finset.mem_univ _⟩
  have hZ0Pos : 0 < Z_T4 L β 0 := Z_T4_pos L β 0
  rw [mul_div_assoc', div_le_div_iff₀ hZ0Pos hDenPos]
  nlinarith [Z_T4_pos L β (hodge22 L S₀)]

/-! ### 3. Concrete `L = 2` (`T⁴(2, 2, 2, 2)`) Self-Duality & Wilson ↔ 't Hooft Witness -/

/-- Elementary single-plaquette surface `S₀` in the `(0, 1)`-plane at the origin on `T⁴(2, 2, 2, 2)`. -/
def unitPlaqSurf2222 : C2 L2222 :=
  Pi.single ((⟨{0, 1}, by decide⟩ : Dir 2), (0 : Vertex L2222)) (1 : ZMod 2)

/-- Concrete non-vacuous `L = 2` witness on `T⁴(2, 2, 2, 2)`: verifies all `16` flat holonomy
sectors, all `64` dual `H²` sectors, exact partition-function self-duality at `β > 0` and `β_sd`,
and exact Wilson ↔ 't Hooft duality for the elementary plaquette loop at `β_sd ∈ (0.44, 0.45)`. -/
theorem sanity_L2_self_duality_and_disorder :
    Fintype.card (H1 L2222) = 16 ∧ Fintype.card (H2 L2222) = 64 ∧
    Nat.card (LinearMap.ker (d1 L2222)) = 16 * 2 ^ 15 ∧
    ((0.44 : ℝ) < betaCrit ∧ betaCrit < 0.45) ∧
    (∀ β : ℝ, 0 < β →
      (1 / 8 : ℝ) * ∑ B : H2 L2222, Z_T4_H2 L2222 β B =
        (Real.sinh (2 * β)) ^ 48 * Z_T4 L2222 (dualBeta β) 0 ∧
      wilsonExpect_T4 L2222 β (d1T L2222 unitPlaqSurf2222) =
        thooftExpect_T4_twistSum L2222 (dualBeta β) (hodge22 L2222 unitPlaqSurf2222) ∧
      thooftExpect_T4 L2222 β (hodge22 L2222 unitPlaqSurf2222) =
        wilsonExpect_T4_twistSum L2222 (dualBeta β) unitPlaqSurf2222) ∧
    (0 < thooftExpect_T4 L2222 betaCrit (hodge22 L2222 unitPlaqSurf2222) ∧
      wilsonExpect_T4 L2222 betaCrit (d1T L2222 unitPlaqSurf2222) =
        thooftExpect_T4_twistSum L2222 betaCrit (hodge22 L2222 unitPlaqSurf2222)) := by
  have hV : Fintype.card (Vertex L2222) = 16 := by rw [card_vertex, Fin.prod_univ_four]; decide
  have hKer : Nat.card (LinearMap.ker (d1 L2222)) = 16 * 2 ^ 15 := by
    rw [card_ker_d1_eq_16_mul L2222, hV]
  have hC2half : Fintype.card (Cell L2222 2) / 2 = 48 := by
    have := card_cell_2_eq L2222; omega
  refine ⟨card_H1 L2222, card_H2 L2222, hKer, betaCrit_bounds, fun β hβ => ?_,
    thooftExpect_T4_pos L2222 betaCrit _, ?_⟩
  · have hG := wegner_4d_gauging_identity L2222 hβ
    rw [hC2half] at hG
    exact ⟨hG, wilsonExpect_T4_eq_thooft_twistSum L2222 hβ unitPlaqSurf2222,
      thooftExpect_T4_eq_wilson_twistSum L2222 hβ unitPlaqSurf2222⟩
  · have hW := wilsonExpect_T4_eq_thooft_twistSum L2222 betaCrit_pos unitPlaqSurf2222
    rwa [dualBeta_betaCrit] at hW

end SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder
