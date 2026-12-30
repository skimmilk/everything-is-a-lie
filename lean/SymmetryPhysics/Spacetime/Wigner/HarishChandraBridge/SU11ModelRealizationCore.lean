/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SU11GKBridge
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Core Weight-Spectrum & Boost-Derivative Helpers for `SU(1, 1)` Model Realization

Provides the three shared tools used in `SU11ModelRealization.lean` to match every constructor of
`BargmannFamily` to its concrete Hilbert-space model:
1. `su11_mem_bargmannWeights_iff`: `k ∈ bargmannWeights F ↔ su11WeightSpace U k ≠ ⊥`.
2. `su11_casimir_eq_of_boost_deriv`: exact Casimir eigenvalue `bargmannCasimir F` from a single
   boost matrix-element derivative `t ↦ ⟪w, U (su11Boost t) v⟫_ℂ` at `t = 0`.
3. `hasDerivAt_su11_circle_kernel`: unified parametric boost-integral derivative on `S¹` covering
   the even principal, odd principal, and complementary series simultaneously.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory Filter Topology
open scoped Matrix InnerProductSpace ENNReal Real
noncomputable section

section SU11RealizationCore

/-- For any strongly continuous irreducible unitary representation `(H, U)` of `SU(1, 1)` with
`e : SU11GKUnitaryEquiv (su11IrredToGKModule U hU hirr) (bargmannModel F)`, a doubled weight `k : ℤ`
belongs to `bargmannWeights F` if and only if `su11WeightSpace U k ≠ ⊥`. -/
lemma su11_mem_bargmannWeights_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : SU11 →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) {F : BargmannFamily}
    (e : SU11GKUnitaryEquiv (su11IrredToGKModule U hU hirr) (bargmannModel F)) (k : ℤ) :
    k ∈ bargmannWeights F ↔ su11WeightSpace U k ≠ ⊥ := by
  let M := su11IrredToGKModule U hU hirr
  constructor
  · intro hk hbot
    let w : BargmannCarrier F := bargmannBasis F k hk
    have hw_ne : w ≠ 0 := fun h0 => by
      have hin := bargmannBasis_inner F hk hk
      change ⟪w, w⟫_ℂ = _ at hin
      rw [h0, inner_zero_left, if_pos rfl] at hin; exact zero_ne_one hin
    have hw_H : (bargmannModel F).H w = (((k : ℝ) / 2 : ℝ) : ℂ) • w := by
      simp [bargmannModel, bargmannShiftOp_basis, hk, w]
    let v : SU11KFinite U := e.toEquiv.symm w
    have hv_ne : v ≠ 0 := fun h0 => hw_ne (by simpa [v] using congr_arg e.toEquiv h0)
    have hv_H : M.H v = (((k : ℝ) / 2 : ℝ) : ℂ) • v := by
      apply e.toEquiv.injective
      rw [e.map_H, map_smul, LinearIsometryEquiv.apply_symm_apply]; exact hw_H
    have hv_mem : v.1 ∈ su11WeightSpace U k :=
      (su11IrredToGKModule_weightSpace_iff U hU hirr k v).mp (M.mem_weightSpace.mpr hv_H)
    exact hv_ne (Subtype.ext ((Submodule.mem_bot ℂ).mp (hbot ▸ hv_mem)))
  · intro hne
    obtain ⟨v, hvW, hv0⟩ : ∃ v ∈ su11WeightSpace U k, v ≠ 0 := by
      by_contra h; push Not at h; exact hne (eq_bot_iff.mpr h)
    let vK : SU11KFinite U := ⟨v, Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, hvW⟩)⟩
    have hvK_H : M.H vK = (((k : ℝ) / 2 : ℝ) : ℂ) • vK :=
      M.mem_weightSpace.mp ((su11IrredToGKModule_weightSpace_iff U hU hirr k vK).mpr hvW)
    let w : BargmannCarrier F := e.toEquiv vK
    have hw_ne : w ≠ 0 := fun h0 => hv0 (congr_arg Subtype.val (e.toEquiv.injective (by simpa [w] using h0)))
    have hw_H : (bargmannModel F).H w = (((k : ℝ) / 2 : ℝ) : ℂ) • w := by
      simpa [w, M, e.map_H] using congr_arg e.toEquiv hvK_H
    by_contra hnot
    let s := (bargmann_finite_supp F w).1.toFinset
    have hs : {j : ℤ | bargmannCoord F w j ≠ 0} ⊆ (s : Set ℤ) := fun j hj =>
      Finset.mem_coe.mpr ((bargmann_finite_supp F w).1.mem_toFinset.mpr hj)
    have hcoord0 (j : ℤ) (hj : j ∈ bargmannWeights F) : bargmannCoord F w j = 0 := by
      have hjk : j ≠ k := fun h => hnot (h ▸ hj)
      have hHerm := (bargmannModel F).H_herm (bargmannBasis F j hj) w
      have hHj : (bargmannModel F).H (bargmannBasis F j hj) = (((j : ℝ) / 2 : ℝ) : ℂ) • bargmannBasis F j hj := by
        simp [bargmannModel, bargmannShiftOp_basis, hj]
      rw [hHj, hw_H, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hHerm
      have hneC : ((((j : ℝ) / 2 : ℝ) : ℂ) - (((k : ℝ) / 2 : ℝ) : ℂ)) ≠ 0 := fun h0 =>
        hjk (Int.cast_injective (by linarith [Complex.ofReal_injective (sub_eq_zero.mp h0)] : (j : ℝ) = (k : ℝ)))
      have hin0 : ⟪bargmannBasis F j hj, w⟫_ℂ = 0 :=
        mul_left_cancel₀ hneC (by rw [mul_zero]; linear_combination -hHerm)
      have hcoord : ⟪bargmannBasis F j hj, w⟫_ℂ = bargmannCoord F w j := by
        change ⟪lp.single (E := fun _ : ℤ => ℂ) 2 j (1 : ℂ), w.1⟫_ℂ = _
        simp [lp.inner_single_left, bargmannCoord]
      exact hcoord.symm.trans hin0
    have hw0 : w = 0 := by
      rw [bargmann_repr F w s hs]; refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · rw [hcoord0 j hj, zero_smul]
      · rfl
    exact hw_ne hw0

/-- **Exact Casimir Identification from a Single Boost Matrix Element:**
If `v ∈ su11WeightSpace U k` and `w ∈ su11WeightSpace U (k + 2)` are unit vectors and
`t ↦ ⟪w, U (su11Boost t) v⟫_ℂ` has derivative `c` at `0`, then the Bargmann family `F`
classifying `(H, U)` satisfies `bargmannCasimir F = (k / 2) * (k / 2 + 1) - ‖c‖ ^ 2`. -/
lemma su11_casimir_eq_of_boost_deriv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : SU11 →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) {F : BargmannFamily}
    (e : SU11GKUnitaryEquiv (su11IrredToGKModule U hU hirr) (bargmannModel F))
    {k : ℤ} {v w : H} (hvW : v ∈ su11WeightSpace U k) (hwW : w ∈ su11WeightSpace U (k + 2))
    (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1) {c : ℂ}
    (hderiv : HasDerivAt (fun t : ℝ => ⟪w, U (su11Boost t) v⟫_ℂ) c 0) :
    bargmannCasimir F = ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - ‖c‖ ^ 2 := by
  let M := su11IrredToGKModule U hU hirr
  let vK : SU11KFinite U := ⟨v, Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, hvW⟩)⟩
  let wK : SU11KFinite U := ⟨w, Submodule.subset_span (Set.mem_iUnion.mpr ⟨k + 2, hwW⟩)⟩
  have hvK_W : vK ∈ M.weightSpace k := (su11IrredToGKModule_weightSpace_iff U hU hirr k vK).mpr hvW
  have hwK_W : wK ∈ M.weightSpace (k + 2) := (su11IrredToGKModule_weightSpace_iff U hU hirr (k + 2) wK).mpr hwW
  have hQ : ∀ x : SU11KFinite U, M.casimir x = (bargmannCasimir F : ℂ) • x := fun x => by
    apply e.toEquiv.injective
    have hcas_e : e.toEquiv (M.casimir x) = (bargmannModel F).casimir (e.toEquiv x) := by
      simp only [SU11UnitaryGKModule.casimir, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.smul_apply, map_add, map_smul]
      dsimp only [M]; rw [e.map_H, e.map_H, e.map_Ep, e.map_Em, e.map_Em, e.map_Ep]
    rw [hcas_e, map_smul, bargmannModel_casimir F]
  have hd_gk : HasDerivAt (fun t : ℝ => ⟪w, U (su11Boost t) v⟫_ℂ) ⟪wK, M.Ep vK + M.Em vK⟫_ℂ 0 := by
    have h1 := ((innerSL ℂ w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (su11IrredToGKModule_hasDerivAt_boost U hU hirr vK 0)
    have h2 : (⇑((innerSL ℂ w).restrictScalars ℝ) ∘ fun t : ℝ => U (su11Boost t) vK.1) =
        fun t : ℝ => ⟪w, U (su11Boost t) v⟫_ℂ := rfl
    rw [h2] at h1
    exact h1.congr_deriv (by
      simp only [su11Boost_zero, map_one, LinearIsometry.coe_one, id_eq,
        ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply]; rfl)
  have hc_eq : c = ⟪wK, M.Ep vK + M.Em vK⟫_ℂ := hderiv.unique hd_gk
  have hEp_W : M.Ep vK ∈ M.weightSpace (k + 2) := M.Ep_mem_weightSpace hvK_W
  have hEm_W : M.Em vK ∈ M.weightSpace (k - 2) := M.Em_mem_weightSpace hvK_W
  have horth : ⟪wK, M.Em vK⟫_ℂ = 0 := M.weightSpace_orth (by omega : k + 2 ≠ k - 2) hwK_W hEm_W
  have hc_Ep : c = ⟪wK, M.Ep vK⟫_ℂ := by rw [hc_eq, inner_add_right, horth, add_zero]
  have hfin1 : Module.finrank ℂ (M.weightSpace (k + 2)) ≤ 1 :=
    (su11_bargmann_classification M (su11IrredToGKModule_isIrreducible U hU hirr)).1 (k + 2)
  have : FiniteDimensional ℂ (M.weightSpace (k + 2)) := M.weight_finDim (k + 2)
  have hEp_smul : M.Ep vK = c • wK := by
    have hdep : ¬ LinearIndependent ℂ ![ (⟨wK, hwK_W⟩ : M.weightSpace (k + 2)), ⟨M.Ep vK, hEp_W⟩ ] := fun hli => by
      have := hli.fintype_card_le_finrank; simp only [Fintype.card_fin] at this; omega
    rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
    obtain ⟨g, hsum, i, hgi⟩ := hdep
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsum
    have hval : g 0 • wK + g 1 • M.Ep vK = 0 := congr_arg Subtype.val hsum
    have hg1 : g 1 ≠ 0 := fun h1 => by
      have hg0 : g 0 ≠ 0 := by fin_cases i; exact hgi; exact absurd h1 hgi
      rw [h1, zero_smul, add_zero] at hval
      have hw0 : wK = 0 := (smul_eq_zero.mp hval).resolve_left hg0
      have : ‖w‖ = 0 := by rw [show w = 0 from congr_arg Subtype.val hw0, norm_zero]
      linarith
    have hcol : M.Ep vK = (-(g 0 / g 1)) • wK := by
      have : g 1 • M.Ep vK = (-g 0) • wK := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hval
      calc M.Ep vK = (g 1)⁻¹ • (g 1 • M.Ep vK) := by rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
        _ = (g 1)⁻¹ • ((-g 0) • wK) := by rw [this]
        _ = (-(g 0 / g 1)) • wK := by rw [smul_smul]; congr 1; ring
    have hwK_in : ⟪wK, wK⟫_ℂ = 1 := by
      change ⟪w, w⟫_ℂ = 1; rw [inner_self_eq_norm_sq_to_K, hw1]; norm_num
    rw [hcol, inner_smul_right, hwK_in, mul_one] at hc_Ep
    rw [hc_Ep]; exact hcol
  have hnorm_sq := M.norm_sq_Ep_weight hQ hvK_W
  have hvK1 : ‖vK‖ = 1 := hv1
  have hwK1 : ‖wK‖ = 1 := hw1
  rw [hEp_smul, norm_smul, hvK1, hwK1, mul_one, one_pow, mul_one] at hnorm_sq
  linarith

/-! ### Section 2: Unified Parametric Boost Derivative on `S¹` -/

/-- Unified parametric derivative at `t = 0` for the `(j = -1, k = 0)` boost matrix element on `S¹`:
covers `su11PrincipalRep s false`, `su11PrincipalRep s true`, and `su11ComplementaryRep σ`. -/
lemma hasDerivAt_su11_circle_kernel (α : ℂ) (ε : Bool) :
    HasDerivAt
      (fun t : ℝ => ∫ x : SU11Circle,
        circleToℂ x *
          Complex.exp (α * ((Real.log (Real.cosh t ^ 2 - 2 * Real.cosh t * Real.sinh t * (circleToℂ x).re +
            Real.sinh t ^ 2) : ℝ) : ℂ)) *
          (if ε then star ((Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x) else 1)
        ∂AddCircle.haarAddCircle)
      (-α - if ε then 1 else 0) 0 := by
  let q : ℝ → SU11Circle → ℝ := fun t x =>
    Real.cosh t ^ 2 - 2 * Real.cosh t * Real.sinh t * (circleToℂ x).re + Real.sinh t ^ 2
  let q' : ℝ → SU11Circle → ℝ := fun t x =>
    2 * Real.cosh t * Real.sinh t - 2 * (Real.sinh t ^ 2 + Real.cosh t ^ 2) * (circleToℂ x).re +
      2 * Real.sinh t * Real.cosh t
  let g : ℝ → SU11Circle → ℂ := fun t x =>
    circleToℂ x * Complex.exp (α * ((Real.log (q t x) : ℝ) : ℂ)) *
      (if ε then star ((Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x) else 1)
  let g' : ℝ → SU11Circle → ℂ := fun t x =>
    circleToℂ x *
      (Complex.exp (α * ((Real.log (q t x) : ℝ) : ℂ)) * (α * (((q' t x / q t x : ℝ) : ℂ))) *
        (if ε then star ((Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x) else 1) +
       Complex.exp (α * ((Real.log (q t x) : ℝ) : ℂ)) *
        (if ε then ((Real.sinh t : ℂ) - (Real.cosh t : ℂ) * star (circleToℂ x)) else 0))
  have hq_pos (t : ℝ) (x : SU11Circle) : 0 < q t x := by
    have hnorm := su11_boost_denom_norm_sq t (circleToℂ_norm x)
    have hden : su11Denom (su11Boost t)⁻¹ (circleToℂ x) = (Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x := by
      rw [su11Boost_inv]; simp [su11Denom, mobiusDenom, su11Boost]; ring
    have hne : (Real.cosh t : ℂ) - (Real.sinh t : ℂ) * circleToℂ x ≠ 0 := by
      rw [← hden]; exact su11Denom_ne_zero _ (circleToℂ_norm x).le
    change 0 < Real.cosh t ^ 2 - 2 * Real.cosh t * Real.sinh t * (circleToℂ x).re + Real.sinh t ^ 2
    rw [← hnorm]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hq_deriv (t : ℝ) (x : SU11Circle) : HasDerivAt (fun s => q s x) (q' t x) t := by
    have hch := Real.hasDerivAt_cosh t; have hsh := Real.hasDerivAt_sinh t
    exact (((hch.pow 2).sub (((hch.const_mul 2).mul hsh).mul_const (circleToℂ x).re)).add (hsh.pow 2)).congr_deriv
      (by dsimp only [q']; ring)
  have hg_deriv (t : ℝ) (x : SU11Circle) : HasDerivAt (fun s => g s x) (g' t x) t := by
    have hlog : HasDerivAt (fun s => Real.log (q s x)) (q' t x / q t x) t := (hq_deriv t x).log (hq_pos t x).ne'
    have hexp : HasDerivAt (fun s => Complex.exp (α * ((Real.log (q s x) : ℝ) : ℂ)))
        (Complex.exp (α * ((Real.log (q t x) : ℝ) : ℂ)) * (α * (((q' t x / q t x : ℝ) : ℂ)))) t :=
      ((hlog.ofReal_comp.const_mul α).cexp).congr_deriv (by ring)
    have hfac : HasDerivAt (fun s => if ε then star ((Real.cosh s : ℂ) - (Real.sinh s : ℂ) * circleToℂ x) else 1)
        (if ε then ((Real.sinh t : ℂ) - (Real.cosh t : ℂ) * star (circleToℂ x)) else 0) t := by
      cases ε
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hasDerivAt_const t (1 : ℂ)
      · simp only [↓reduceIte]
        have hrew : (fun s : ℝ => star ((Real.cosh s : ℂ) - (Real.sinh s : ℂ) * circleToℂ x)) =
            fun s : ℝ => (Real.cosh s : ℂ) - (Real.sinh s : ℂ) * star (circleToℂ x) := funext fun s => by
          rw [Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
        rw [hrew]
        exact (Real.hasDerivAt_cosh t).ofReal_comp.sub ((Real.hasDerivAt_sinh t).ofReal_comp.mul_const _)
    exact ((hexp.const_mul (circleToℂ x)).mul hfac).congr_deriv (by dsimp only [g']; ring)
  have hg'_cont : Continuous fun p : ℝ × SU11Circle => g' p.1 p.2 := by
    have hq_c : Continuous fun p : ℝ × SU11Circle => q p.1 p.2 :=
      (((Real.continuous_cosh.comp continuous_fst).pow 2).sub
        ((((continuous_const.mul (Real.continuous_cosh.comp continuous_fst)).mul
          (Real.continuous_sinh.comp continuous_fst))).mul (Complex.continuous_re.comp (continuous_circleToℂ.comp continuous_snd)))).add
        ((Real.continuous_sinh.comp continuous_fst).pow 2)
    have hq'_c : Continuous fun p : ℝ × SU11Circle => q' p.1 p.2 :=
      ((((continuous_const.mul (Real.continuous_cosh.comp continuous_fst)).mul (Real.continuous_sinh.comp continuous_fst)).sub
        ((continuous_const.mul (((Real.continuous_sinh.comp continuous_fst).pow 2).add
          ((Real.continuous_cosh.comp continuous_fst).pow 2))).mul (Complex.continuous_re.comp (continuous_circleToℂ.comp continuous_snd)))).add
        ((continuous_const.mul (Real.continuous_sinh.comp continuous_fst)).mul (Real.continuous_cosh.comp continuous_fst)))
    have hexp_c : Continuous fun p : ℝ × SU11Circle => Complex.exp (α * ((Real.log (q p.1 p.2) : ℝ) : ℂ)) :=
      Complex.continuous_exp.comp <| continuous_const.mul <|
        Complex.continuous_ofReal.comp <| hq_c.log fun p => (hq_pos p.1 p.2).ne'
    have hquot_c : Continuous fun p : ℝ × SU11Circle => (((q' p.1 p.2 / q p.1 p.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hq'_c.div hq_c fun p => (hq_pos p.1 p.2).ne')
    have hfac1 : Continuous fun p : ℝ × SU11Circle =>
        if ε then star ((Real.cosh p.1 : ℂ) - (Real.sinh p.1 : ℂ) * circleToℂ p.2) else 1 := by
      cases ε
      · exact continuous_const
      · exact continuous_star.comp ((Complex.continuous_ofReal.comp (Real.continuous_cosh.comp continuous_fst)).sub
          ((Complex.continuous_ofReal.comp (Real.continuous_sinh.comp continuous_fst)).mul (continuous_circleToℂ.comp continuous_snd)))
    have hfac2 : Continuous fun p : ℝ × SU11Circle =>
        if ε then ((Real.sinh p.1 : ℂ) - (Real.cosh p.1 : ℂ) * star (circleToℂ p.2)) else 0 := by
      cases ε
      · exact continuous_const
      · exact (Complex.continuous_ofReal.comp (Real.continuous_sinh.comp continuous_fst)).sub
          ((Complex.continuous_ofReal.comp (Real.continuous_cosh.comp continuous_fst)).mul
            (continuous_star.comp (continuous_circleToℂ.comp continuous_snd)))
    exact (continuous_circleToℂ.comp continuous_snd).mul <|
      ((hexp_c.mul (continuous_const.mul hquot_c)).mul hfac1).add (hexp_c.mul hfac2)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ (Set.univ : Set SU11Circle)) hg'_cont.continuousOn
  have hg_cont (t : ℝ) : Continuous (g t) := by
    have hq_c : Continuous fun x : SU11Circle => q t x :=
      (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp continuous_circleToℂ))).add continuous_const
    exact (continuous_circleToℂ.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (hq_c.log fun x => (hq_pos t x).ne'))))).mul
      (by cases ε; exact continuous_const; exact continuous_star.comp (continuous_const.sub (continuous_const.mul continuous_circleToℂ)))
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := AddCircle.haarAddCircle)
    (F := g) (F' := g') (x₀ := 0) (s := Metric.ball (0 : ℝ) (1 / 2)) (bound := fun _ => C)
    (Metric.ball_mem_nhds 0 (by norm_num))
    (Filter.Eventually.of_forall fun t => (hg_cont t).aestronglyMeasurable)
    ((hg_cont 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hg'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun x t ht => by
      have habs : |t| ≤ 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using (Metric.mem_ball.mp ht).le
      exact hC (t, x) ⟨⟨by linarith [neg_abs_le t], (le_abs_self t).trans habs⟩, trivial⟩)
    (integrable_const C)
    (ae_of_all _ fun x t _ => hg_deriv t x)).2
  have hint_val : ∫ x : SU11Circle, g' 0 x ∂AddCircle.haarAddCircle = -α - if ε then 1 else 0 := by
    have hpt (x : SU11Circle) :
        g' 0 x = (-α) * (circleToℂ x) ^ 2 + (-α - if ε then 1 else 0) := by
      have hre : ((2 * (circleToℂ x).re : ℝ) : ℂ) = circleToℂ x + star (circleToℂ x) := by
        rw [Complex.star_def, Complex.add_conj]
      have hmul : circleToℂ x * (starRingEnd ℂ) (circleToℂ x) = 1 := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, circleToℂ_norm]; norm_num
      have hsimp : g' 0 x = circleToℂ x * (α * (-((2 * (circleToℂ x).re : ℝ) : ℂ))) +
          (if ε then -(circleToℂ x * (starRingEnd ℂ) (circleToℂ x)) else 0) := by
        cases ε <;> simp [g', q, q', mul_add]
      rw [hsimp, hre, hmul]; cases ε <;> simp <;> linear_combination -α * hmul
    simp_rw [hpt]
    have hI1 : Integrable (fun x : SU11Circle => (-α) * (circleToℂ x) ^ 2) AddCircle.haarAddCircle :=
      (continuous_const.mul (continuous_circleToℂ.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add hI1 (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    have hz2 : ∫ x : SU11Circle, (circleToℂ x) ^ 2 ∂AddCircle.haarAddCircle = 0 := by
      have h1 : ⟪su11FourierVec 0, su11FourierVec 2⟫_ℂ = 0 := by
        have horth := (orthonormal_iff_ite (v := fun n : ℤ => su11FourierVec n)).mp (orthonormal_fourier (T := 2 * Real.pi)) 0 2
        simpa using horth
      rw [L2.inner_def (𝕜 := ℂ)] at h1
      have hae : (fun x : SU11Circle => ⟪(su11FourierVec 0 : SU11Circle → ℂ) x, (su11FourierVec 2 : SU11Circle → ℂ) x⟫_ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun x : SU11Circle => (circleToℂ x) ^ 2 := by
        filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := 0),
          coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := 2)] with x h0 h2
        rw [h0, h2, fourier_eq_circleToℂ_zpow, fourier_eq_circleToℂ_zpow]; simp [RCLike.inner_apply]
      rw [← integral_congr_ae hae]; exact h1
    rw [hz2, mul_zero, zero_add]
  exact hmain.congr_deriv hint_val

/-- Helper: if an irreducible `SU(1, 1)` representation has a dense span of nonzero weight vectors
`e_vec r` at weights `n + 2 * r` (`n ≥ 1`), then its Bargmann family is `.discretePos n hn`. -/
lemma su11_realizes_discretePos_of_weights
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : SU11 →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) {n : ℕ} (hn : 1 ≤ n)
    (e_vec : ℕ → H) (he_ne : ∀ r, e_vec r ≠ 0)
    (he_dense : (Submodule.span ℂ (Set.range e_vec)).topologicalClosure = ⊤)
    (he_wt : ∀ r : ℕ, e_vec r ∈ su11WeightSpace U ((n : ℤ) + 2 * (r : ℤ))) :
    Nonempty (SU11GKUnitaryEquiv (su11IrredToGKModule U hU hirr) (bargmannModel (.discretePos n hn))) := by
  obtain ⟨F, ⟨e⟩, _⟩ := (su11_unconditional_gk_classification U hU hirr).2
  have h0w : e_vec 0 ∈ su11WeightSpace U (n : ℤ) := by have := he_wt 0; simpa using this
  have hn_mem : (n : ℤ) ∈ bargmannWeights F := (su11_mem_bargmannWeights_iff U hU hirr e (n : ℤ)).mpr fun hbot =>
    he_ne 0 ((Submodule.mem_bot ℂ).mp (hbot ▸ h0w))
  have hlt_not (k : ℤ) (hk : k < (n : ℤ)) : k ∉ bargmannWeights F := fun hmem =>
    ((su11_mem_bargmannWeights_iff U hU hirr e k).mp hmem) <| eq_bot_iff.mpr fun v hv => by
      have horth : ∀ x ∈ Submodule.span ℂ (Set.range e_vec), ⟪v, x⟫_ℂ = 0 := fun x hx =>
        Submodule.span_induction (by rintro _ ⟨r, rfl⟩; exact su11WeightSpace_orth (by omega : k ≠ (n : ℤ) + 2 * (r : ℤ)) hv (he_wt r))
          (by simp) (fun _ _ _ _ ha hb => by simp [inner_add_right, ha, hb])
          (fun c _ _ ha => by simp [inner_smul_right, ha]) hx
      have hcl : ∀ x ∈ (Submodule.span ℂ (Set.range e_vec)).topologicalClosure, ⟪v, x⟫_ℂ = 0 :=
        (isClosed_eq (innerSL ℂ v).continuous continuous_const).closure_subset_iff.mpr horth
      exact inner_self_eq_zero (𝕜 := ℂ) |>.mp (hcl v (he_dense ▸ Submodule.mem_top))
  have hF : F = .discretePos n hn := by
    cases F with
    | trivial => simp [bargmannWeights] at hn_mem; omega
    | discretePos m hm =>
      have h1 : m ≤ n := by obtain ⟨r, hr⟩ := hn_mem; omega
      have h2 : ¬ m < n := fun hlt => hlt_not (m : ℤ) (by omega) ⟨0, by ring⟩
      have hmn : m = n := by omega
      subst hmn; rfl
    | discreteNeg m hm => obtain ⟨r, hr⟩ := hn_mem; omega
    | principalEven _ _ =>
      have hev : Even (n : ℤ) := hn_mem
      exact absurd (hev.sub even_two) (hlt_not ((n : ℤ) - 2) (by omega))
    | principalOdd _ _ =>
      have hod : Odd (n : ℤ) := hn_mem
      exact absurd (hod.sub_even even_two) (hlt_not ((n : ℤ) - 2) (by omega))
    | complementary _ _ _ =>
      have hev : Even (n : ℤ) := hn_mem
      exact absurd (hev.sub even_two) (hlt_not ((n : ℤ) - 2) (by omega))
  subst hF; exact ⟨e⟩

/-- Dual helper for `.discreteNeg n hn` (`w r = -n - 2 * r`, `n ≥ 1`). -/
lemma su11_realizes_discreteNeg_of_weights
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : SU11 →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) {n : ℕ} (hn : 1 ≤ n)
    (e_vec : ℕ → H) (he_ne : ∀ r, e_vec r ≠ 0)
    (he_dense : (Submodule.span ℂ (Set.range e_vec)).topologicalClosure = ⊤)
    (he_wt : ∀ r : ℕ, e_vec r ∈ su11WeightSpace U (-(n : ℤ) - 2 * (r : ℤ))) :
    Nonempty (SU11GKUnitaryEquiv (su11IrredToGKModule U hU hirr) (bargmannModel (.discreteNeg n hn))) := by
  obtain ⟨F, ⟨e⟩, _⟩ := (su11_unconditional_gk_classification U hU hirr).2
  have h0w : e_vec 0 ∈ su11WeightSpace U (-(n : ℤ)) := by have := he_wt 0; simpa using this
  have hn_mem : -(n : ℤ) ∈ bargmannWeights F := (su11_mem_bargmannWeights_iff U hU hirr e (-(n : ℤ))).mpr fun hbot =>
    he_ne 0 ((Submodule.mem_bot ℂ).mp (hbot ▸ h0w))
  have hgt_not (k : ℤ) (hk : -(n : ℤ) < k) : k ∉ bargmannWeights F := fun hmem =>
    ((su11_mem_bargmannWeights_iff U hU hirr e k).mp hmem) <| eq_bot_iff.mpr fun v hv => by
      have horth : ∀ x ∈ Submodule.span ℂ (Set.range e_vec), ⟪v, x⟫_ℂ = 0 := fun x hx =>
        Submodule.span_induction (by rintro _ ⟨r, rfl⟩; exact su11WeightSpace_orth (by omega : k ≠ -(n : ℤ) - 2 * (r : ℤ)) hv (he_wt r))
          (by simp) (fun _ _ _ _ ha hb => by simp [inner_add_right, ha, hb])
          (fun c _ _ ha => by simp [inner_smul_right, ha]) hx
      have hcl : ∀ x ∈ (Submodule.span ℂ (Set.range e_vec)).topologicalClosure, ⟪v, x⟫_ℂ = 0 :=
        (isClosed_eq (innerSL ℂ v).continuous continuous_const).closure_subset_iff.mpr horth
      exact inner_self_eq_zero (𝕜 := ℂ) |>.mp (hcl v (he_dense ▸ Submodule.mem_top))
  have hF : F = .discreteNeg n hn := by
    cases F with
    | trivial => simp [bargmannWeights] at hn_mem; omega
    | discretePos m hm => obtain ⟨r, hr⟩ := hn_mem; omega
    | discreteNeg m hm =>
      have h1 : m ≤ n := by obtain ⟨r, hr⟩ := hn_mem; omega
      have h2 : ¬ m < n := fun hlt => hgt_not (-(m : ℤ)) (by omega) ⟨0, by ring⟩
      have hmn : m = n := by omega
      subst hmn; rfl
    | principalEven _ _ =>
      have hev : Even (-(n : ℤ)) := hn_mem
      exact absurd (hev.add even_two) (hgt_not (-(n : ℤ) + 2) (by omega))
    | principalOdd _ _ =>
      have hod : Odd (-(n : ℤ)) := hn_mem
      exact absurd (hod.add_even even_two) (hgt_not (-(n : ℤ) + 2) (by omega))
    | complementary _ _ _ =>
      have hev : Even (-(n : ℤ)) := hn_mem
      exact absurd (hev.add even_two) (hgt_not (-(n : ℤ) + 2) (by omega))
  subst hF; exact ⟨e⟩

/-- Helper: density of a spanning family inside `S = (span (range f)).topologicalClosure`. -/
lemma span_range_topClosure_eq_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : ℕ → E) :
    let S : Submodule ℂ E := (Submodule.span ℂ (Set.range f)).topologicalClosure
    let e : ℕ → S := fun r => ⟨f r, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨r, rfl⟩)⟩
    (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤ := by
  intro S e
  refine eq_top_iff.mpr fun x _ => ?_
  have hsub : S ≤ ((Submodule.span ℂ (Set.range e)).map S.subtype).topologicalClosure := by
    dsimp only [S]
    refine Submodule.topologicalClosure_minimal (Submodule.span ℂ (Set.range f))
      (Submodule.span_le.mpr ?_) (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨r, rfl⟩
    exact Submodule.le_topologicalClosure _ ⟨e r, Submodule.subset_span ⟨r, rfl⟩, rfl⟩
  have hx : (x : E) ∈ closure (((Submodule.span ℂ (Set.range e)).map S.subtype : Submodule ℂ E) : Set E) := hsub x.2
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  rw [Metric.mem_closure_iff] at hx
  intro ε hε
  obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := hx ε hε
  exact ⟨y, hy, hlt⟩

/-- **Converse of Global Unitary Rigidity (`SU(1, 1)`):**
Any global unitary intertwiner between two strongly continuous topologically irreducible unitary
representations of `SU(1, 1)` restricts to a `(𝔰𝔲(1, 1), U(1))`-module unitary equivalence, hence
both representations belong to the exact same `BargmannFamily`. -/
theorem su11_same_family_of_unitary_equiv
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U₁ : SU11 →* (H₁ →ₗᵢ[ℂ] H₁)) (hU₁ : ∀ v : H₁, Continuous fun g : SU11 => U₁ g v)
    (hirr₁ : IsUnitaryIrreducible U₁)
    (U₂ : SU11 →* (H₂ →ₗᵢ[ℂ] H₂)) (hU₂ : ∀ v : H₂, Continuous fun g : SU11 => U₂ g v)
    (hirr₂ : IsUnitaryIrreducible U₂)
    {F₁ F₂ : BargmannFamily}
    (e₁ : SU11GKUnitaryEquiv (su11IrredToGKModule U₁ hU₁ hirr₁) (bargmannModel F₁))
    (e₂ : SU11GKUnitaryEquiv (su11IrredToGKModule U₂ hU₂ hirr₂) (bargmannModel F₂))
    (V : H₁ ≃ₗᵢ[ℂ] H₂) (hV : ∀ (g : SU11) (x : H₁), V (U₁ g x) = U₂ g (V x)) :
    F₁ = F₂ := by
  have hV_wt (k : ℤ) {x : H₁} (hx : x ∈ su11WeightSpace U₁ k) : V x ∈ su11WeightSpace U₂ k := fun θ => by
    rw [← hV (su11Rot θ) x, hx θ, map_smul]
  have hV_inv_wt (k : ℤ) {y : H₂} (hy : y ∈ su11WeightSpace U₂ k) : V.symm y ∈ su11WeightSpace U₁ k := fun θ => by
    apply V.injective; rw [hV (su11Rot θ), LinearIsometryEquiv.apply_symm_apply, hy θ, map_smul,
      LinearIsometryEquiv.apply_symm_apply]
  have hV_kfin {x : H₁} (hx : x ∈ SU11KFinite U₁) : V x ∈ SU11KFinite U₂ :=
    Submodule.span_induction (by rintro _ ⟨_, ⟨k, rfl⟩, h⟩; exact Submodule.subset_span ⟨_, ⟨k, rfl⟩, hV_wt k h⟩)
      (by rw [map_zero]; exact Submodule.zero_mem _) (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
  have hV_inv_kfin {y : H₂} (hy : y ∈ SU11KFinite U₂) : V.symm y ∈ SU11KFinite U₁ :=
    Submodule.span_induction (by rintro _ ⟨_, ⟨k, rfl⟩, h⟩; exact Submodule.subset_span ⟨_, ⟨k, rfl⟩, hV_inv_wt k h⟩)
      (by rw [map_zero]; exact Submodule.zero_mem _) (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hy
  let eK : SU11KFinite U₁ ≃ₗᵢ[ℂ] SU11KFinite U₂ :=
    { toFun := fun v => ⟨V v.1, hV_kfin v.2⟩
      invFun := fun w => ⟨V.symm w.1, hV_inv_kfin w.2⟩
      left_inv := fun v => Subtype.ext (V.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (V.apply_symm_apply w.1)
      map_add' := fun u v => Subtype.ext (V.map_add u.1 v.1)
      map_smul' := fun c v => Subtype.ext (V.map_smul c v.1)
      norm_map' := fun v => V.norm_map v.1 }
  have hV_deriv (γ : ℝ → SU11) (hγ0 : γ 0 = 1) (hγa : ∀ s t, γ (s + t) = γ s * γ t)
      (hγc : ContDiff ℝ (⊤ : ℕ∞) fun t => matOfSL2C (γ t).1) {X : Mat2}
      (hγd : HasDerivAt (fun t => matOfSL2C (γ t).1) X 0) (v : SU11KFinite U₁) :
      V (oneParamDeriv U₁ γ v.1) = oneParamDeriv U₂ γ (V v.1) := by
    have hd1 := su11GardingSmooth_hasDerivAt_zero U₁ hU₁ hγ0 hγa hγc hγd (su11KFinite_le_gardingSmooth U₁ hU₁ hirr₁ v.2)
    have hd2 := ((V.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt 0 hd1
    have hfun : (fun t => V (U₁ (γ t) v.1)) = (fun t => U₂ (γ t) (V v.1)) := funext fun t => hV (γ t) v.1
    change V (oneParamDeriv U₁ γ v.1) = deriv (fun t => U₂ (γ t) (V v.1)) 0
    rw [← hfun]; exact hd2.deriv.symm
  let eGK : SU11GKUnitaryEquiv (su11IrredToGKModule U₁ hU₁ hirr₁) (su11IrredToGKModule U₂ hU₂ hirr₂) :=
    { toEquiv := eK
      map_H := fun v => Subtype.ext <| by
        change V ((-I) • oneParamDeriv U₁ su11Rot v.1) = (-I) • oneParamDeriv U₂ su11Rot (V v.1)
        rw [map_smul, hV_deriv su11Rot su11Rot_zero su11Rot_add su11Rot_contDiff su11Rot_hasDerivAt v]
      map_Ep := fun v => Subtype.ext <| by
        change V ((1 / 2 : ℂ) • (oneParamDeriv U₁ su11Boost v.1 - I • oneParamDeriv U₁ su11BoostY v.1)) =
          (1 / 2 : ℂ) • (oneParamDeriv U₂ su11Boost (V v.1) - I • oneParamDeriv U₂ su11BoostY (V v.1))
        rw [map_smul, map_sub, map_smul,
          hV_deriv su11Boost su11Boost_zero su11Boost_add su11Boost_contDiff su11Boost_hasDerivAt v,
          hV_deriv su11BoostY su11BoostY_zero su11BoostY_add su11BoostY_contDiff su11BoostY_hasDerivAt v]
      map_Em := fun v => Subtype.ext <| by
        change V ((1 / 2 : ℂ) • (oneParamDeriv U₁ su11Boost v.1 + I • oneParamDeriv U₁ su11BoostY v.1)) =
          (1 / 2 : ℂ) • (oneParamDeriv U₂ su11Boost (V v.1) + I • oneParamDeriv U₂ su11BoostY (V v.1))
        rw [map_smul, map_add, map_smul,
          hV_deriv su11Boost su11Boost_zero su11Boost_add su11Boost_contDiff su11Boost_hasDerivAt v,
          hV_deriv su11BoostY su11BoostY_zero su11BoostY_add su11BoostY_contDiff su11BoostY_hasDerivAt v] }
  let e₁₂ : SU11GKUnitaryEquiv (su11IrredToGKModule U₁ hU₁ hirr₁) (bargmannModel F₂) :=
    { toEquiv := eGK.toEquiv.trans e₂.toEquiv
      map_H := fun v => by simp [eGK.map_H, e₂.map_H]
      map_Ep := fun v => by simp [eGK.map_Ep, e₂.map_Ep]
      map_Em := fun v => by simp [eGK.map_Em, e₂.map_Em] }
  obtain ⟨F, _, huniq⟩ := (su11_unconditional_gk_classification U₁ hU₁ hirr₁).2
  exact (huniq F₁ ⟨e₁⟩).trans (huniq F₂ ⟨e₁₂⟩).symm

/-- **Exact Unitary Equivalence Bijection Criterion (`SU(1, 1)`):**
Two strongly continuous topologically irreducible unitary Hilbert-space representations of
`SU(1, 1)` are globally unitarily equivalent if and only if they have the same `BargmannFamily`. -/
theorem su11_unitary_equiv_iff_same_family
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U₁ : SU11 →* (H₁ →ₗᵢ[ℂ] H₁)) (hU₁ : ∀ v : H₁, Continuous fun g : SU11 => U₁ g v)
    (hirr₁ : IsUnitaryIrreducible U₁)
    (U₂ : SU11 →* (H₂ →ₗᵢ[ℂ] H₂)) (hU₂ : ∀ v : H₂, Continuous fun g : SU11 => U₂ g v)
    (hirr₂ : IsUnitaryIrreducible U₂)
    {F₁ F₂ : BargmannFamily}
    (e₁ : SU11GKUnitaryEquiv (su11IrredToGKModule U₁ hU₁ hirr₁) (bargmannModel F₁))
    (e₂ : SU11GKUnitaryEquiv (su11IrredToGKModule U₂ hU₂ hirr₂) (bargmannModel F₂)) :
    (∃ V : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (g : SU11) (x : H₁), V (U₁ g x) = U₂ g (V x)) ↔ F₁ = F₂ :=
  ⟨fun ⟨V, hV⟩ => su11_same_family_of_unitary_equiv U₁ hU₁ hirr₁ U₂ hU₂ hirr₂ e₁ e₂ V hV,
   fun h => by subst h; exact su11_global_unitary_equiv_of_same_family U₁ hU₁ hirr₁ U₂ hU₂ hirr₂ e₁ e₂⟩

end SU11RealizationCore

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
