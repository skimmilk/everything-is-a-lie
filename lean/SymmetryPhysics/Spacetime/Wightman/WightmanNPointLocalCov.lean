/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BargmannHallWightman2Pt
import SymmetryPhysics.Spacetime.Wightman.RealKallenLehmann2Pt
import SymmetryPhysics.Spacetime.Wightman.DynamicalCPT4D

/-!
# Spinor-Aligned `n`-Point `SL(2, ℂ) × SL(2, ℂ)` Action and Local Complex Covariance

Shared algebraic and local complex-analytic foundation for `n`-point Bargmann–Hall–Wightman
analytic continuation on `WightmanTube.ForwardTube m` and `WightmanTube.ExtendedTube m`:

1. **Spinor-Aligned Complex Lorentz Action & Fibers:** Involutive automorphism
   `sl2cTransInv : SL2C →* SL2C` (`B ↦ (B⁻¹)ᵀ`) aligning `SpinorRep.holoRep` with
   `sl2cPairToComplexLorentz`, configuration action `sl2cPairActConfig`, forward-tube fibers
   `sl2cForwardFiber` / `sl2cTubeFiber`, fiber path-connectedness equivalence across both
   conventions, and group-action laws for `spinorProdAction`.
2. **Unconditional Local Complex Covariance (`hasLocalComplexCovariance_of_real_sl2c`):**
   Explicit rational `SL(2, ℂ)²` chart around `(1, 1)` mapping `ℝ⁶` into `realSL2CEmbed`, proving
   that any forward-tube holomorphic spinor function covariant under real `SL(2, ℂ)` with a
   holomorphic spinor representation `IsHolomorphicSpinorRep ρ` is locally covariant under complex
   `SL(2, ℂ) × SL(2, ℂ)` at every point of `ForwardTube m`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix

noncomputable section

/-! ### Section 1: Spinor-Aligned `SL(2, ℂ) × SL(2, ℂ)` Action, Fibers, and `spinorProdAction` -/

/-- Involutive automorphism `B ↦ (B⁻¹)ᵀ` of `SL(2, ℂ)` aligning `A Z B⁻¹` with `A Z Bᵀ`. -/
def sl2cTransInv : SL2C →* SL2C where
  toFun B := ⟨(B⁻¹).1ᵀ, by rw [Matrix.det_transpose, (B⁻¹).2]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' B₁ B₂ := Subtype.ext (by
    change ((B₁ * B₂)⁻¹).1ᵀ = (B₁⁻¹).1ᵀ * (B₂⁻¹).1ᵀ
    rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul])

lemma sl2cTransInv_val (B : SL2C) : (sl2cTransInv B).1 = (B⁻¹).1ᵀ := rfl

lemma sl2cTransInv_inv_val (B : SL2C) : (sl2cTransInv B)⁻¹.1 = B.1ᵀ := by
  have hmul : (sl2cTransInv B).1 * B.1ᵀ = 1 := by
    rw [sl2cTransInv_val, ← Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one]
  have h := congr_arg ((sl2cTransInv B)⁻¹.1 * ·) hmul
  rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one] at h
  exact h.symm

lemma sl2cTransInv_involutive (B : SL2C) : sl2cTransInv (sl2cTransInv B) = B :=
  Subtype.ext (by rw [sl2cTransInv_val, sl2cTransInv_inv_val, Matrix.transpose_transpose])

lemma sl2cTransInv_sl2cAdjInv (A : SL2C) : sl2cTransInv (sl2cAdjInv A) = sl2cConj A :=
  Subtype.ext (by
    rw [sl2cTransInv_val, sl2cAdjInv_inv]
    ext i j; exact rfl)

lemma sl2cTransInv_sl2cConj (A : SL2C) : sl2cTransInv (sl2cConj A) = sl2cAdjInv A := by
  rw [← sl2cTransInv_sl2cAdjInv, sl2cTransInv_involutive]

lemma sl2cTransInv_neg_one : sl2cTransInv (-1) = -1 :=
  Subtype.ext (by change ((-1 : SL2C)⁻¹).1ᵀ = (-1 : SL2C).1; simp)

lemma continuous_sl2cTransInv : Continuous sl2cTransInv := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  have hentry (B : SL2C) : (sl2cTransInv B).1 i j = (mat2OfVec (vecAdjugate (vecOfMat2 B.1))) j i := by
    have hinv : (B⁻¹).1 = mat2OfVec (vecAdjugate (vecOfMat2 B.1)) := by
      rw [vecAdjugate_eq_inv B, mat2OfVec_vecOfMat2]
    rw [sl2cTransInv_val, Matrix.transpose_apply, hinv]
  have hfun : (fun B : SL2C => (B⁻¹).1ᵀ i j) =
      fun B => (mat2OfVec (vecAdjugate (vecOfMat2 B.1))) j i := funext hentry
  change Continuous (fun B : SL2C => (B⁻¹).1ᵀ i j)
  rw [hfun]
  have hval : Continuous (fun B : SL2C => B.1) := continuous_subtype_val
  fin_cases i <;> fin_cases j
  · exact (continuous_apply_apply (1 : Fin 2) (1 : Fin 2)).comp hval
  · exact ((continuous_apply_apply (1 : Fin 2) (0 : Fin 2)).comp hval).neg
  · exact ((continuous_apply_apply (0 : Fin 2) (1 : Fin 2)).comp hval).neg
  · exact (continuous_apply_apply (0 : Fin 2) (0 : Fin 2)).comp hval

/-- `SL(2, ℂ) × SL(2, ℂ)` action on `(ℂ⁴)^m` matching `SpinorRep.holoRep`:
`(A, B) · z_k = complexLorentzAct A B (z_k)`. -/
def sl2cPairActConfig {m : ℕ} (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)) :
    Fin m → (Fin 4 → ℂ) :=
  complexLorentzActConfig (sl2cPairToComplexLorentz (g.1, sl2cTransInv g.2)) z

lemma sl2cPairActConfig_one {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) :
    sl2cPairActConfig (1 : SL2C × SL2C) z = z := by
  change complexLorentzActConfig (sl2cPairToComplexLorentz (1, sl2cTransInv 1)) z = z
  rw [map_one, show (1, 1) = (1 : SL2C × SL2C) from rfl, map_one, complexLorentzActConfig_one]

lemma sl2cPairActConfig_mul {m : ℕ} (g₁ g₂ : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)) :
    sl2cPairActConfig (g₁ * g₂) z = sl2cPairActConfig g₁ (sl2cPairActConfig g₂ z) := by
  simp only [sl2cPairActConfig, Prod.fst_mul, Prod.snd_mul, map_mul, ← Prod.mk_mul_mk,
    ← complexLorentzActConfig_mul]

lemma sl2cPairActConfig_real {m : ℕ} (A : SL2C) (z : Fin m → (Fin 4 → ℂ)) :
    sl2cPairActConfig (realSL2CEmbed A) z =
      complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z := by
  simp only [sl2cPairActConfig, realSL2CEmbed, MonoidHom.coe_mk, OneHom.coe_mk,
    sl2cTransInv_sl2cAdjInv, sl2cPairToComplexLorentz_real]

lemma sl2cPairActConfig_neg_one_one {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) :
    sl2cPairActConfig (-1, 1) z = -z := by
  simp only [sl2cPairActConfig, map_one, sl2cPairToComplexLorentz_neg_one_one,
    complexLorentzActConfig_ptComplex]

lemma sl2cPairActConfig_eq_complexLorentzAct {m : ℕ} (A B : SL2C) (z : Fin m → (Fin 4 → ℂ))
    (k : Fin m) : sl2cPairActConfig (A, B) z k = complexLorentzAct A B (z k) := by
  apply complexMat_injective
  change complexMat (Spacetime.WightmanTube.complexLorentzMat A (sl2cTransInv B) *ᵥ z k) = _
  rw [complexMat_complexLorentzMat_mulVec, sl2cTransInv_val, Matrix.transpose_transpose]
  exact (hermMatC_complexLorentzAct A B (z k)).symm

lemma forwardTube_real_sl2c_invariant_n {m : ℕ} (A : SL2C) {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    sl2cPairActConfig (realSL2CEmbed A) z ∈ Spacetime.WightmanTube.ForwardTube m := by
  intro k
  have him : imVec (sl2cPairActConfig (realSL2CEmbed A) z k) =
      (sl2cToLorentz A).val *ᵥ imVec (z k) := by
    rw [sl2cPairActConfig_real]
    ext μ; simp [imVec, complexLorentzActConfig, ofRealLorentz, sl2cToLorentz,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [him]
  exact forwardCone_restrictedLorentz_invariant (sl2cToLorentz A) (hz k)

lemma mem_extendedTube_iff_sl2cPairAct {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) :
    z ∈ Spacetime.WightmanTube.ExtendedTube m ↔
      ∃ g : SL2C × SL2C, sl2cPairActConfig g z ∈ Spacetime.WightmanTube.ForwardTube m := by
  constructor
  · rintro ⟨A, B, hAB⟩
    exact ⟨(A, sl2cTransInv B), by simpa [sl2cPairActConfig, sl2cTransInv_involutive] using hAB⟩
  · rintro ⟨⟨A, B⟩, hAB⟩
    exact ⟨A, sl2cTransInv B, hAB⟩

lemma extendedTube_sl2cPairAct_invariant {m : ℕ} (g : SL2C × SL2C) {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ExtendedTube m) :
    sl2cPairActConfig g z ∈ Spacetime.WightmanTube.ExtendedTube m :=
  extendedTube_sl2cPair_invariant g.1 (sl2cTransInv g.2) hz

lemma differentiable_sl2cPairActConfig {m : ℕ} (g : SL2C × SL2C) :
    Differentiable ℂ (sl2cPairActConfig (m := m) g) := by
  refine differentiable_pi.mpr fun k => differentiable_pi.mpr fun μ => ?_
  simp only [sl2cPairActConfig, complexLorentzActConfig, Matrix.mulVec, dotProduct]
  refine Differentiable.fun_sum fun ν _ => (differentiable_const _).mul ?_
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) ν).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => Fin 4 → ℂ) k)).differentiable

lemma continuous_sl2cPairActConfig_pair (m : ℕ) :
    Continuous (fun p : (SL2C × SL2C) × (Fin m → (Fin 4 → ℂ)) => sl2cPairActConfig p.1 p.2) := by
  refine continuous_pi fun k => continuous_pi fun μ => ?_
  change Continuous fun p : (SL2C × SL2C) × (Fin m → (Fin 4 → ℂ)) =>
    (Spacetime.WightmanTube.complexLorentzMat p.1.1 (sl2cTransInv p.1.2) *ᵥ p.2 k) μ
  simp only [Matrix.mulVec, dotProduct, Spacetime.WightmanTube.complexLorentzMat]
  refine continuous_finsetSum _ fun ν _ => Continuous.mul ?_
    ((continuous_apply ν).comp ((continuous_apply k).comp continuous_snd))
  have hmul : Continuous fun p : (SL2C × SL2C) × (Fin m → (Fin 4 → ℂ)) =>
      p.1.1.1 * pauliSigma ν * (sl2cTransInv p.1.2).1ᵀ :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul continuous_const).mul
      ((continuous_subtype_val.comp (continuous_sl2cTransInv.comp
        (continuous_snd.comp continuous_fst))).matrix_transpose)
  unfold uncomplexMat; fin_cases μ
  · exact (((continuous_apply_apply 0 0).comp hmul).add ((continuous_apply_apply 1 1).comp hmul)).div_const 2
  · exact (((continuous_apply_apply 0 1).comp hmul).add ((continuous_apply_apply 1 0).comp hmul)).div_const 2
  · exact (continuous_const.mul (((continuous_apply_apply 0 1).comp hmul).sub
      ((continuous_apply_apply 1 0).comp hmul))).div_const 2
  · exact (((continuous_apply_apply 0 0).comp hmul).sub ((continuous_apply_apply 1 1).comp hmul)).div_const 2

/-- Forward-tube fiber `{ g ∈ SL(2, ℂ)² | g · z ∈ ForwardTube m }` in the `SpinorRep`-aligned
and `sl2cPairToComplexLorentz` conventions. -/
def sl2cForwardFiber (m : ℕ) (z : Fin m → (Fin 4 → ℂ)) : Set (SL2C × SL2C) :=
  { g | sl2cPairActConfig g z ∈ Spacetime.WightmanTube.ForwardTube m }

def sl2cTubeFiber (m : ℕ) (z : Fin m → (Fin 4 → ℂ)) : Set (SL2C × SL2C) :=
  { g | complexLorentzActConfig (sl2cPairToComplexLorentz g) z ∈ Spacetime.WightmanTube.ForwardTube m }

lemma isOpen_sl2cForwardFiber (m : ℕ) (z : Fin m → (Fin 4 → ℂ)) :
    IsOpen (sl2cForwardFiber m z) :=
  (isOpen_forwardTube m).preimage ((continuous_sl2cPairActConfig_pair m).comp
    (continuous_id.prodMk continuous_const))

/-- Equivalence of fiber path-connectedness between the `SpinorRep` and `sl2cPairToComplexLorentz` conventions. -/
theorem isPathConnected_sl2cForwardFiber_iff {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) :
    IsPathConnected (sl2cForwardFiber m z) ↔ IsPathConnected (sl2cTubeFiber m z) := by
  let e : SL2C × SL2C ≃ₜ SL2C × SL2C :=
    { toFun := fun g => (g.1, sl2cTransInv g.2)
      invFun := fun g => (g.1, sl2cTransInv g.2)
      left_inv := fun g => Prod.ext rfl (sl2cTransInv_involutive g.2)
      right_inv := fun g => Prod.ext rfl (sl2cTransInv_involutive g.2)
      continuous_toFun := continuous_fst.prodMk (continuous_sl2cTransInv.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_sl2cTransInv.comp continuous_snd) }
  have himg : e '' sl2cForwardFiber m z = sl2cTubeFiber m z := by
    ext g; constructor
    · rintro ⟨g', hg', rfl⟩; exact hg'
    · intro hg
      change complexLorentzActConfig (sl2cPairToComplexLorentz g) z ∈
        Spacetime.WightmanTube.ForwardTube m at hg
      refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
      change complexLorentzActConfig (sl2cPairToComplexLorentz (g.1, sl2cTransInv (sl2cTransInv g.2))) z ∈
        Spacetime.WightmanTube.ForwardTube m
      rwa [sl2cTransInv_involutive]
  constructor
  · intro h; rw [← himg]; exact h.image e.continuous
  · intro h
    have hinv : e.symm '' sl2cTubeFiber m z = sl2cForwardFiber m z := by
      rw [← himg, Set.image_image]; simp
    rw [← hinv]; exact h.image e.symm.continuous

lemma spinorProdAction_one {d m : ℕ} (ρ : SpinorRep d)
    (W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ)
    (α : Fin (m + 1) → Fin d) (z : Fin m → (Fin 4 → ℂ)) :
    spinorProdAction ρ (1 : SL2C × SL2C) W α z = W α z := by
  simp only [spinorProdAction, map_one, Matrix.one_apply]
  have hprod (β : Fin (m + 1) → Fin d) :
      (∏ k : Fin (m + 1), if α k = β k then (1 : ℂ) else 0) = if β = α then 1 else 0 := by
    by_cases h : β = α
    · subst h; simp
    · rw [if_neg h]
      have hex : ∃ k, α k ≠ β k := by
        by_contra hall; push Not at hall; exact h (funext fun k => (hall k).symm)
      rcases hex with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  simp [hprod]

lemma spinorProdAction_mul {d m : ℕ} (ρ : SpinorRep d) (g₁ g₂ : SL2C × SL2C)
    (W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ)
    (α : Fin (m + 1) → Fin d) (z : Fin m → (Fin 4 → ℂ)) :
    spinorProdAction ρ g₁ (fun β w => spinorProdAction ρ g₂ W β w) α z =
      spinorProdAction ρ (g₁ * g₂) W α z := by
  simp only [spinorProdAction, map_mul, Matrix.mul_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hcoeff : (∑ β : Fin (m + 1) → Fin d,
      (∏ k : Fin (m + 1), ρ.holoRep g₁ (α k) (β k)) *
      (∏ k : Fin (m + 1), ρ.holoRep g₂ (β k) (γ k))) =
      ∏ k : Fin (m + 1), ∑ c : Fin d, ρ.holoRep g₁ (α k) c * ρ.holoRep g₂ c (γ k) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun k c => ρ.holoRep g₁ (α k) c * ρ.holoRep g₂ c (γ k)).symm
  rw [← hcoeff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun β _ => by ring

lemma spinorProdAction_congr {d m : ℕ} (ρ : SpinorRep d) (g : SL2C × SL2C)
    {W₁ W₂ : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ}
    {z₁ z₂ : Fin m → (Fin 4 → ℂ)} (h : ∀ β, W₁ β z₁ = W₂ β z₂)
    (α : Fin (m + 1) → Fin d) :
    spinorProdAction ρ g W₁ α z₁ = spinorProdAction ρ g W₂ α z₂ := by
  simp only [spinorProdAction]; exact Finset.sum_congr rfl fun β _ => by rw [h β]

lemma spinorProdAction_scalar {m : ℕ} (g : SL2C × SL2C)
    (W : (Fin (m + 1) → Fin 1) → (Fin m → (Fin 4 → ℂ)) → ℂ)
    (α : Fin (m + 1) → Fin 1) (z : Fin m → (Fin 4 → ℂ)) :
    spinorProdAction scalarSpinorRep g W α z = W α z := by
  have huniq : ∀ β : Fin (m + 1) → Fin 1, β = α := fun β => funext fun k => Subsingleton.elim _ _
  have hcard : (Finset.univ : Finset (Fin (m + 1) → Fin 1)) = {α} := by
    ext β; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact huniq β
  simp only [spinorProdAction, hcard, Finset.sum_singleton, scalarSpinorRep, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.one_apply, ↓reduceIte, Finset.prod_const_one, one_mul]

/-! ### Section 2: Local Complex Covariance on `ForwardTube m` -/

/-- Local complex `SL(2, ℂ) × SL(2, ℂ)` covariance of a forward-tube spinor function `W`. -/
def HasLocalComplexCovariance {d m : ℕ} (ρ : SpinorRep d)
    (W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ) : Prop :=
  ∀ z ∈ Spacetime.WightmanTube.ForwardTube m,
    ∃ U : Set (SL2C × SL2C), IsOpen U ∧ (1 : SL2C × SL2C) ∈ U ∧
      ∀ g ∈ U, sl2cPairActConfig g z ∈ Spacetime.WightmanTube.ForwardTube m ∧
        ∀ α, W α (sl2cPairActConfig g z) = spinorProdAction ρ g W α z

private def nChartAVec (v : Fin 6 → ℂ) : Fin 4 → ℂ :=
  ![1 + (v 0 + I * v 3), v 1 + I * v 4, v 2 + I * v 5,
    (1 + (v 1 + I * v 4) * (v 2 + I * v 5)) / (1 + (v 0 + I * v 3))]
private def nChartBVec (v : Fin 6 → ℂ) : Fin 4 → ℂ :=
  ![(1 + (v 1 - I * v 4) * (v 2 - I * v 5)) / (1 + (v 0 - I * v 3)),
    -(v 2 - I * v 5), -(v 1 - I * v 4), 1 + (v 0 - I * v 3)]

private lemma nChart_denom_ne0 {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ))
    (s : ℂ) (hs : ‖s‖ = 1) : 1 + (v 0 + s * v 3) ≠ 0 := by
  have h0 : ‖v 0‖ < 1 / 4 := lt_of_le_of_lt (norm_le_pi_norm v 0) (by simpa using Metric.mem_ball.mp hv)
  have h3 : ‖v 3‖ < 1 / 4 := lt_of_le_of_lt (norm_le_pi_norm v 3) (by simpa using Metric.mem_ball.mp hv)
  intro h; have h1 : ‖(1 : ℂ)‖ = ‖-(v 0 + s * v 3)‖ := congr_arg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_one, norm_neg] at h1
  linarith [show ‖v 0 + s * v 3‖ ≤ ‖v 0‖ + ‖v 3‖ by simpa [norm_mul, hs] using norm_add_le (v 0) (s * v 3)]
private lemma nChartA_ne0 {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : 1 + (v 0 + I * v 3) ≠ 0 :=
  nChart_denom_ne0 hv I Complex.norm_I
private lemma nChartB_ne0 {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : 1 + (v 0 - I * v 3) ≠ 0 := by
  simpa [sub_eq_add_neg, neg_mul] using nChart_denom_ne0 hv (-I) (by simp)
private def nChartA {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : SL2C :=
  ⟨mat2OfVec (nChartAVec v), by rw [mat2OfVec, Matrix.det_fin_two]; simp [nChartAVec]; have h := nChartA_ne0 hv; field_simp [h]; ring⟩
private def nChartB {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : SL2C :=
  ⟨mat2OfVec (nChartBVec v), by rw [mat2OfVec, Matrix.det_fin_two]; simp [nChartBVec]; have h := nChartB_ne0 hv; field_simp [h]; ring⟩
private lemma vec_nChartA {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : vecOfMat2 (nChartA hv).1 = nChartAVec v := by ext k; fin_cases k <;> rfl
private lemma vec_nChartB {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : vecOfMat2 (nChartB hv).1 = nChartBVec v := by ext k; fin_cases k <;> rfl
private lemma nChart_real_eq {r : Fin 6 → ℝ} (hv : (fun k => (r k : ℂ)) ∈ Metric.ball 0 (1 / 4 : ℝ)) :
    nChartB hv = sl2cAdjInv (nChartA hv) := by
  apply Subtype.ext; change mat2OfVec (nChartBVec _) = ((nChartA hv)⁻¹).1ᴴ
  rw [show ((nChartA hv)⁻¹).1 = mat2OfVec (vecAdjugate (nChartAVec (fun k => (r k : ℂ)))) by
    rw [← vec_nChartA hv, vecAdjugate_eq_inv, mat2OfVec_vecOfMat2]]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2OfVec, nChartBVec, nChartAVec, vecAdjugate, Matrix.conjTranspose_apply] <;> ring

private def nChartInv (P Q : SL2C) : Fin 6 → ℂ :=
  let a := P.1 0 0 - 1; let a' := Q.1 1 1 - 1
  ![(a + a') / 2, (P.1 0 1 - Q.1 1 0) / 2, (P.1 1 0 - Q.1 0 1) / 2,
    (a - a') / (2 * I), (P.1 0 1 + Q.1 1 0) / (2 * I), (P.1 1 0 + Q.1 0 1) / (2 * I)]

private lemma nChartInv_recover {P Q : SL2C} (hv : nChartInv P Q ∈ Metric.ball 0 (1 / 4 : ℝ)) :
    nChartA hv = P ∧ nChartB hv = Q := by
  have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have ha : nChartInv P Q 0 + I * nChartInv P Q 3 = P.1 0 0 - 1 := by simp [nChartInv]; field_simp [hI]; ring
  have ha' : nChartInv P Q 0 - I * nChartInv P Q 3 = Q.1 1 1 - 1 := by simp [nChartInv]; field_simp [hI]; ring
  have hb : nChartInv P Q 1 + I * nChartInv P Q 4 = P.1 0 1 := by simp [nChartInv]; field_simp [hI]; ring
  have hb' : nChartInv P Q 1 - I * nChartInv P Q 4 = -Q.1 1 0 := by simp [nChartInv]; field_simp [hI]; ring
  have hc : nChartInv P Q 2 + I * nChartInv P Q 5 = P.1 1 0 := by simp [nChartInv]; field_simp [hI]; ring
  have hc' : nChartInv P Q 2 - I * nChartInv P Q 5 = -Q.1 0 1 := by simp [nChartInv]; field_simp [hI]; ring
  have hP00 : P.1 0 0 ≠ 0 := by have := nChartA_ne0 hv; rw [ha] at this; simpa using this
  have hQ11 : Q.1 1 1 ≠ 0 := by have := nChartB_ne0 hv; rw [ha'] at this; simpa using this
  have hdetP : P.1 0 0 * P.1 1 1 - P.1 0 1 * P.1 1 0 = 1 := by have := P.2; rwa [Matrix.det_fin_two] at this
  have hdetQ : Q.1 0 0 * Q.1 1 1 - Q.1 0 1 * Q.1 1 0 = 1 := by have := Q.2; rwa [Matrix.det_fin_two] at this
  constructor <;> apply Subtype.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [nChartA, nChartB, mat2OfVec, nChartAVec, nChartBVec, ha, ha', hb, hb', hc, hc']
  · field_simp [hP00]; linear_combination -hdetP
  · field_simp [hQ11]; linear_combination -hdetQ

private lemma nChartInv_norm_le (P Q : SL2C) {η : ℝ} (hη : 0 < η)
    (hP : dist (vecOfMat2 P.1) (vecOfMat2 1) < η) (hQ : dist (vecOfMat2 Q.1) (vecOfMat2 1) < η) :
    nChartInv P Q ∈ Metric.ball 0 η := by
  have hp (k : Fin 4) : ‖vecOfMat2 P.1 k - vecOfMat2 1 k‖ < η := by
    simpa [dist_eq_norm] using lt_of_le_of_lt (dist_le_pi_dist (vecOfMat2 P.1) (vecOfMat2 1) k) hP
  have hq (k : Fin 4) : ‖vecOfMat2 Q.1 k - vecOfMat2 1 k‖ < η := by
    simpa [dist_eq_norm] using lt_of_le_of_lt (dist_le_pi_dist (vecOfMat2 Q.1) (vecOfMat2 1) k) hQ
  have h2I : ‖(2 * I : ℂ)‖ = 2 := by simp
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη]; intro k
  fin_cases k <;> (change ‖_ / _‖ < η; rw [norm_div]; first | rw [norm_ofNat] | rw [h2I])
  · linarith [norm_add_le (P.1 0 0 - 1) (Q.1 1 1 - 1), show ‖P.1 0 0 - 1‖ < η by simpa [vecOfMat2] using hp 0, show ‖Q.1 1 1 - 1‖ < η by simpa [vecOfMat2] using hq 3]
  · linarith [norm_sub_le (P.1 0 1) (Q.1 1 0), show ‖P.1 0 1‖ < η by simpa [vecOfMat2] using hp 1, show ‖Q.1 1 0‖ < η by simpa [vecOfMat2] using hq 2]
  · linarith [norm_sub_le (P.1 1 0) (Q.1 0 1), show ‖P.1 1 0‖ < η by simpa [vecOfMat2] using hp 2, show ‖Q.1 0 1‖ < η by simpa [vecOfMat2] using hq 1]
  · linarith [norm_sub_le (P.1 0 0 - 1) (Q.1 1 1 - 1), show ‖P.1 0 0 - 1‖ < η by simpa [vecOfMat2] using hp 0, show ‖Q.1 1 1 - 1‖ < η by simpa [vecOfMat2] using hq 3]
  · linarith [norm_add_le (P.1 0 1) (Q.1 1 0), show ‖P.1 0 1‖ < η by simpa [vecOfMat2] using hp 1, show ‖Q.1 1 0‖ < η by simpa [vecOfMat2] using hq 2]
  · linarith [norm_add_le (P.1 1 0) (Q.1 0 1), show ‖P.1 1 0‖ < η by simpa [vecOfMat2] using hp 2, show ‖Q.1 0 1‖ < η by simpa [vecOfMat2] using hq 1]

private lemma nChartAVec_diff : DifferentiableOn ℂ nChartAVec (Metric.ball 0 (1 / 4 : ℝ)) :=
  differentiableOn_pi.mpr fun k => by
    fin_cases k
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => 1 + (v 0 + I * v 3)) _; fun_prop
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => v 1 + I * v 4) _; fun_prop
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => v 2 + I * v 5) _; fun_prop
    · exact diffOn_div_c (by fun_prop) (by fun_prop) (fun _ hv => nChartA_ne0 hv)

private lemma nChartBVec_diff : DifferentiableOn ℂ nChartBVec (Metric.ball 0 (1 / 4 : ℝ)) :=
  differentiableOn_pi.mpr fun k => by
    fin_cases k
    · exact diffOn_div_c (by fun_prop) (by fun_prop) (fun _ hv => nChartB_ne0 hv)
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => -(v 2 - I * v 5)) _; fun_prop
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => -(v 1 - I * v 4)) _; fun_prop
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => 1 + (v 0 - I * v 3)) _; fun_prop

private def nActConfigChart {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) (v : Fin 6 → ℂ) : Fin m → (Fin 4 → ℂ) :=
  fun k => unhermC (mat2OfVec (nChartAVec v) * hermMatC (z k) * mat2OfVec (vecAdjugate (nChartBVec v)))

private lemma nActConfigChart_eq {m : ℕ} {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ))
    (z : Fin m → (Fin 4 → ℂ)) :
    nActConfigChart z v = sl2cPairActConfig (nChartA hv, nChartB hv) z := by
  ext k μ
  rw [sl2cPairActConfig_eq_complexLorentzAct]
  have hBinv : ((nChartB hv)⁻¹).1 = mat2OfVec (vecAdjugate (nChartBVec v)) := by
    rw [← vec_nChartB hv, vecAdjugate_eq_inv, mat2OfVec_vecOfMat2]
  simp only [nActConfigChart, complexLorentzAct, hBinv]; rfl

private lemma nActConfigChart_zero {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) : nActConfigChart z 0 = z := by
  have h0 : (0 : Fin 6 → ℂ) ∈ Metric.ball (0 : Fin 6 → ℂ) (1 / 4 : ℝ) := Metric.mem_ball_self (by norm_num)
  rw [nActConfigChart_eq h0]
  have hA : nChartA h0 = 1 := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [nChartA, mat2OfVec, nChartAVec])
  have hB : nChartB h0 = 1 := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [nChartB, mat2OfVec, nChartBVec])
  rw [hA, hB, show (1, 1) = (1 : SL2C × SL2C) from rfl, sl2cPairActConfig_one]

private lemma nActConfigChart_diffOn {m : ℕ} {η : ℝ} (hη4 : η ≤ 1 / 4) (z : Fin m → (Fin 4 → ℂ)) :
    DifferentiableOn ℂ (nActConfigChart z) (Metric.ball 0 η) := by
  have hmat {f : (Fin 6 → ℂ) → Fin 4 → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 η)) (i j : Fin 2) :
      DifferentiableOn ℂ (fun v => mat2OfVec (f v) i j) (Metric.ball 0 η) := by
    fin_cases i <;> fin_cases j
    exacts [(differentiable_apply (0 : Fin 4)).differentiableOn.comp hf (Set.mapsTo_univ _ _),
      (differentiable_apply (1 : Fin 4)).differentiableOn.comp hf (Set.mapsTo_univ _ _),
      (differentiable_apply (2 : Fin 4)).differentiableOn.comp hf (Set.mapsTo_univ _ _),
      (differentiable_apply (3 : Fin 4)).differentiableOn.comp hf (Set.mapsTo_univ _ _)]
  have hAe := hmat (nChartAVec_diff.mono (Metric.ball_subset_ball hη4))
  have hBe := hmat (differentiable_vecAdjugate.differentiableOn.comp
    (nChartBVec_diff.mono (Metric.ball_subset_ball hη4)) (Set.mapsTo_univ _ _))
  exact differentiableOn_pi.mpr fun k => diffOn_unhermC fun i j => by
    simp only [Matrix.mul_apply]; exact DifferentiableOn.fun_sum fun r _ =>
      (DifferentiableOn.fun_sum fun s _ => (hAe i s).fun_mul (differentiableOn_const _)).fun_mul (hBe r j)

private lemma real_vanish_ball6 {η : ℝ} (hη : 0 < η) {G : (Fin 6 → ℂ) → ℂ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 η))
    (hreal : ∀ r : Fin 6 → ℝ, (fun k => (r k : ℂ)) ∈ Metric.ball 0 η → G (fun k => (r k : ℂ)) = 0) :
    ∀ v ∈ Metric.ball 0 η, G v = 0 := by
  let proj6 : (Fin 2 → (Fin 4 → ℂ)) → (Fin 6 → ℂ) := fun u k => u ⟨k.1 / 3, by omega⟩ ⟨k.1 % 3, by omega⟩
  have hproj_diff : Differentiable ℂ proj6 := differentiable_pi.mpr fun k =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) ⟨k.1 % 3, by omega⟩).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 4 → ℂ) ⟨k.1 / 3, by omega⟩)).differentiable
  have hproj_ball : ∀ u ∈ Metric.ball (0 : Fin 2 → (Fin 4 → ℂ)) η, proj6 u ∈ Metric.ball 0 η := fun u hu => by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη]; have hu' := Metric.mem_ball.mp hu; rw [dist_zero_right] at hu'
    exact fun k => lt_of_le_of_lt ((norm_le_pi_norm (u _) _).trans (norm_le_pi_norm u _)) hu'
  have hreal_ball {ξ : Fin 2 → (Fin 4 → ℝ)} (hξ : ξ ∈ Metric.ball 0 η) : ofRealConfig ξ ∈ Metric.ball 0 η := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη]; intro k; rw [pi_norm_lt_iff hη]; intro μ
    have hξ' := Metric.mem_ball.mp hξ; rw [dist_zero_right] at hξ'
    simpa [ofRealConfig, ofRealVec] using lt_of_le_of_lt ((norm_le_pi_norm (ξ k) μ).trans (norm_le_pi_norm ξ k)) hξ'
  have h0 := eqOn_zero_of_differentiableOn_real_open (n := 2) Metric.isOpen_ball
    (convex_ball (0 : Fin 2 → (Fin 4 → ℂ)) η).isPreconnected (hG.comp hproj_diff.differentiableOn hproj_ball)
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self hη⟩ (fun _ ⟨ξ, hξ, hx⟩ => hx ▸ hreal_ball hξ)
    (fun ξ hξ => hreal (fun k => ξ ⟨k.1 / 3, by omega⟩ ⟨k.1 % 3, by omega⟩) (hproj_ball _ (hreal_ball hξ)))
  intro v hv
  let u₀ : Fin 2 → (Fin 4 → ℂ) := fun i j => if hj : j.1 < 3 then v ⟨3 * i.1 + j.1, by omega⟩ else 0
  have hu₀ : u₀ ∈ Metric.ball (0 : Fin 2 → (Fin 4 → ℂ)) η := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη]; intro k; rw [pi_norm_lt_iff hη]; intro μ
    have hv' := Metric.mem_ball.mp hv; rw [dist_zero_right] at hv'; dsimp only [u₀]; split_ifs
    · exact lt_of_le_of_lt (norm_le_pi_norm v _) hv'
    · simpa using hη
  have hp : proj6 u₀ = v := by
    ext k; dsimp only [proj6, u₀]; rw [dif_pos (Nat.mod_lt _ (by omega))]; congr 1; apply Fin.ext; dsimp only; omega
  simpa [hp] using h0 u₀ hu₀

private lemma diffOn_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Set E} (t : Finset ι) (f : ι → E → ℂ) (hf : ∀ i ∈ t, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | @insert a t' ha ih =>
    have hmul : (fun x => ∏ i ∈ insert a t', f i x) = fun x => f a x * ∏ i ∈ t', f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a t')).fun_mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Unconditional Local Complex Covariance on `ForwardTube m`:** Real `SL(2, ℂ)` covariance
and holomorphic spinor representation `IsHolomorphicSpinorRep ρ` imply local complex
`SL(2, ℂ) × SL(2, ℂ)` covariance around `(1, 1)` at every point of `ForwardTube m`. -/
theorem hasLocalComplexCovariance_of_real_sl2c {d m : ℕ} {ρ : SpinorRep d}
    (hρ : IsHolomorphicSpinorRep ρ)
    {W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hholo : ∀ α, DifferentiableOn ℂ (W α) (Spacetime.WightmanTube.ForwardTube m))
    (hreal : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)},
      z ∈ Spacetime.WightmanTube.ForwardTube m →
      W α (sl2cPairActConfig (realSL2CEmbed A) z) = spinorProdAction ρ (realSL2CEmbed A) W α z) :
    HasLocalComplexCovariance ρ W := by
  rcases hρ with ⟨Fρ, hFρ_diff, hFρ_eq⟩
  intro z hz
  have hcont0 : ContinuousAt (nActConfigChart z) 0 :=
    (nActConfigChart_diffOn le_rfl z).continuousOn.continuousAt (Metric.ball_mem_nhds 0 (by norm_num))
  obtain ⟨η₁, hη₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (hcont0.preimage_mem_nhds (by rw [nActConfigChart_zero]; exact (isOpen_forwardTube m).mem_nhds hz))
  let η : ℝ := min η₁ (1 / 4)
  have hη : 0 < η := lt_min hη₁ (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hsubq : Metric.ball (0 : Fin 6 → ℂ) η ⊆ Metric.ball 0 (1 / 4 : ℝ) := Metric.ball_subset_ball hη4
  have hmem : ∀ v ∈ Metric.ball (0 : Fin 6 → ℂ) η, nActConfigChart z v ∈ Spacetime.WightmanTube.ForwardTube m :=
    fun v hv => hball₁ (lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_left _ _))
  have hvec_cont : Continuous (fun A : SL2C => vecOfMat2 A.1) :=
    continuous_pi fun k => by fin_cases k <;> exact (continuous_apply_apply _ _).comp continuous_subtype_val
  let U : Set (SL2C × SL2C) :=
    { g | vecOfMat2 g.1.1 ∈ Metric.ball (vecOfMat2 1) η ∧ vecOfMat2 g.2.1 ∈ Metric.ball (vecOfMat2 1) η }
  refine ⟨U, (Metric.isOpen_ball.preimage (hvec_cont.comp continuous_fst)).inter
    (Metric.isOpen_ball.preimage (hvec_cont.comp continuous_snd)),
    ⟨Metric.mem_ball_self hη, Metric.mem_ball_self hη⟩, fun g hg => ?_⟩
  have hv_mem := nChartInv_norm_le g.1 g.2 hη (Metric.mem_ball.mp hg.1) (Metric.mem_ball.mp hg.2)
  have hv_q := hsubq hv_mem
  have hrec := nChartInv_recover hv_q
  have hact_g : sl2cPairActConfig g z = nActConfigChart z (nChartInv g.1 g.2) := by
    rw [nActConfigChart_eq hv_q, hrec.1, hrec.2]
  refine ⟨by rw [hact_g]; exact hmem _ hv_mem, fun α => ?_⟩
  let G : (Fin 6 → ℂ) → ℂ := fun v => W α (nActConfigChart z v) -
    ∑ β : Fin (m + 1) → Fin d, (∏ k : Fin (m + 1), Fρ (nChartAVec v) (nChartBVec v) (α k) (β k)) * W β z
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 η) :=
    ((hholo α).comp (nActConfigChart_diffOn hη4 z) hmem).sub (DifferentiableOn.fun_sum fun β _ =>
      (diffOn_finset_prod Finset.univ
        (fun k v => Fρ (nChartAVec v) (nChartBVec v) (α k) (β k))
        (fun k _ => (hFρ_diff (α k) (β k)).differentiableOn.comp
          ((nChartAVec_diff.mono hsubq).prodMk (nChartBVec_diff.mono hsubq))
          (Set.mapsTo_univ _ _))).mul_const _)
  have h0 := sub_eq_zero.mp (real_vanish_ball6 hη hG_diff (fun rv hrv_η => by
    have hrv := hsubq hrv_η; dsimp only [G]
    rw [nActConfigChart_eq hrv, ← vec_nChartA hrv, ← vec_nChartB hrv]
    simp_rw [← hFρ_eq, nChart_real_eq hrv]
    exact sub_eq_zero.mpr (hreal (nChartA hrv) α hz)) (nChartInv g.1 g.2) hv_mem)
  rw [← hact_g, ← vec_nChartA hv_q, ← vec_nChartB hv_q, hrec.1, hrec.2] at h0
  simpa [spinorProdAction, ← hFρ_eq] using h0

end
end SymmetryPhysics.Spacetime.Wightman
