/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeDiracFullCPT4D
import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.WedgeGeometry4D

/-!
# 4D Dirac Rindler Boosts, `π`-Rotation, Fermionic Klein Twist `Z`, and Wedge Conjugation `J = Z Θ piRotX1`

Constructs the geometric symmetry operators for the 4D free massive Dirac quantum field (`m > 0`)
on both `Lp ℂ 2 (diracModeMeasure m)` and `FermionicFockHilbert m`:

## Exact Lift, Boost, and Sign Conventions
- **Boost subgroup:** `boost01SL2C t = !![cosh(t/2), sinh(t/2); sinh(t/2), cosh(t/2)]`, acting as
  forward Rindler time evolution on `rightWedge` (`Δ^{it} = U(Λ₁(-2π t))`).
- **`x¹`-axis `π`-rotation lift:** `rotX1PiSL2C = !![0, i; i, 0] ∈ SL(2, ℂ)` (`rotX1PiSL2C² = -1`),
  lifting to `diracPiRotX1Fock hm` with `piRotX1² = (-1)^F`.
- **Canonical Dirac CPT (`u = i`):** `freeDiracCPT hm` with `Θ² = (-1)^F`, `Θ Ω = Ω`, and
  `Θ U(A, a) = U(A, -a) Θ`. Hence `(Θ ∘ piRotX1)² = 1` (`freeDiracCPT_piRotX1_sq`).
- **Vacuum-normalized fermionic Klein twist `Z`:**
  `diracKleinTwistPhase n = (1 + i (-1)^n) / (1 + i)` (`1` on even sectors including `Ω`, `-i` on
  odd sectors), fixing `Z Ω = Ω` and satisfying `Z² = (-1)^F`. (With the opposite `SL(2, ℂ)` lift
  `-rotX1PiSL2C`, the odd-sector phase flips to `+i`, i.e., `Z* = (1 - i (-1)^F) / (1 - i)`.)
- **Antiunitary wedge conjugation:** `J₁ = Z₁ ∘ Θ₁ ∘ piRotX1₁` and `J = Z ∘ Θ ∘ piRotX1`,
  satisfying `J₁² = 1`, `J² = 1`, `J Ω = Ω`, `[J, U(Λ₁(t))] = 0`, and
  `J_{n+1} (c†(ψ) f) = (-1)^n c†(J₁ ψ) (J_n f)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Matrix
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal Matrix

noncomputable section

/-! ### Section 1: Pure Lorentz Helpers & `(-1) ∈ SL(2, ℂ)` Parity Action -/

private lemma poincare_pure_mul_d (A B : SL2C) : (⟨A, 0⟩ : PoincareCover) * ⟨B, 0⟩ = ⟨A * B, 0⟩ := by
  cases A; cases B; refine PoincareCover.ext rfl ?_; change (0 : Momentum) + sl2Act _ 0 = 0; rw [sl2Act_zero, add_zero]
private lemma poincare_pure_one_d : (⟨(1 : SL2C), 0⟩ : PoincareCover) = 1 := rfl

private lemma fin1Dirac_symm_comp (m : ℝ) (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) 1)) :
    Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m)
      (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm f) = f := Lp.ext <| by
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm f) (mp_fin1DiracEquiv m),
    (mp_fin1DiracEquiv m).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f (mp_fin1DiracEquiv m).symm)] with x h1 h2
  change (Lp.compMeasurePreserving fin1DiracEquiv (mp_fin1DiracEquiv m)
    (Lp.compMeasurePreserving fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm f)) x = f x
  rw [h1, Function.comp_apply, h2, Function.comp_apply, fin1DiracEquiv.symm_apply_apply]

private lemma fin1Dirac_comp_symm (m : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm
      (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m) ψ) = ψ := Lp.ext <| by
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving fin1DiracEquiv (mp_fin1DiracEquiv m) ψ) (mp_fin1DiracEquiv m).symm,
    (mp_fin1DiracEquiv m).symm.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving ψ (mp_fin1DiracEquiv m))] with x h1 h2
  change (Lp.compMeasurePreserving fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm
    (Lp.compMeasurePreserving fin1DiracEquiv (mp_fin1DiracEquiv m) ψ)) x = ψ x
  rw [h1, Function.comp_apply, h2, Function.comp_apply, fin1DiracEquiv.apply_symm_apply]

lemma diracOneParticleUnitary_one {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracOneParticleUnitary hm 1 ψ = ψ := by
  change Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm
    (diracLpUnitary hm 1 1 (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m) ψ)) = ψ
  rw [diracLpUnitary_one, LinearIsometry.id_apply, fin1Dirac_comp_symm]

lemma diracOneParticleUnitary_mul {m : ℝ} (hm : 0 < m) (g₁ g₂ : PoincareCover) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracOneParticleUnitary hm (g₁ * g₂) ψ = diracOneParticleUnitary hm g₁ (diracOneParticleUnitary hm g₂ ψ) := by
  change Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm
      (diracLpUnitary hm 1 (g₁ * g₂) (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m) ψ)) =
    Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm
      (diracLpUnitary hm 1 g₁ (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m)
        (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm
          (diracLpUnitary hm 1 g₂ (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m) ψ)))))
  rw [diracLpUnitary_mul, fin1Dirac_symm_comp]; rfl

lemma diracWignerRot_neg_one_val {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (diracWignerRot hm (-1 : SL2C) q).1 = -1 := by
  have hinv : (-1 : SL2C)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
  have hboost : boostSpatial hm (-1 : SL2C)⁻¹ q = q := by rw [hinv, boostSpatial_neg_one hm]
  have hact : sl2ActMassShell (-1 : SL2C) (massShellChart hm q) = massShellChart hm q := Subtype.ext (sl2Act_neg_one _)
  have hdef : (diracWignerRot hm (-1 : SL2C) q).1 =
      (massiveBoost hm (sl2ActMassShell (-1 : SL2C) (massShellChart hm (boostSpatial hm (-1 : SL2C)⁻¹ q))))⁻¹ *
        (-1 : SL2C) * massiveBoost hm (massShellChart hm (boostSpatial hm (-1 : SL2C)⁻¹ q)) := rfl
  rw [hdef, hboost, hact]
  let L : SL2C := massiveBoost hm (massShellChart hm q)
  have hL : L⁻¹.1 * L.1 = 1 := congr_arg Subtype.val (inv_mul_cancel L)
  apply Subtype.ext; change L⁻¹.1 * (-1 : Matrix (Fin 2) (Fin 2) ℂ) * L.1 = -1
  rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hL]

lemma wignerSpinHalfMat_of_neg_one (b : Bool) {W : SU2} (hW : W.1 = -1) : wignerSpinHalfMat b W = -1 := by
  have hval : W.1.1 = -1 := congr_arg Subtype.val hW
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [wignerSpinHalfMat, hval]

lemma diracLpUnitary_neg_one {m : ℝ} (hm : 0 < m) (n : ℕ) (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) :
    diracLpUnitary hm n ⟨-1, 0⟩ f = ((-1 : ℂ) ^ n) • f := by
  apply Lp.ext
  filter_upwards [diracLpUnitary_coeFn hm n ⟨-1, 0⟩ f, Lp.coeFn_smul ((-1 : ℂ) ^ n) f] with x h1 h2
  rw [h1, h2, Pi.smul_apply, smul_eq_mul]; unfold diracLpUnitaryRaw
  have hph : diracFockPhase hm 0 x = 1 := by simp [diracFockPhase, minkDot_zero_left]
  have hinv : (-1 : SL2C)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
  rw [hph, one_mul]
  have hw (k : Fin n) : wignerSpinHalfMat (x k).1 (diracWignerRot hm (-1 : SL2C) (x k).2.2) = -1 :=
    wignerSpinHalfMat_of_neg_one _ (diracWignerRot_neg_one_val hm _)
  have hterm (s' : Fin n → Fin 2) :
      (∏ k : Fin n, wignerSpinHalfMat (x k).1 (diracWignerRot hm (-1 : SL2C) (x k).2.2) (x k).2.1 (s' k)) =
        if s' = fun k => (x k).2.1 then (-1 : ℂ) ^ n else 0 := by
    simp_rw [hw, Matrix.neg_apply, Matrix.one_apply]
    by_cases h : s' = fun k => (x k).2.1
    · subst h; simp
    · rw [if_neg h]; obtain ⟨k, hk⟩ : ∃ k, (x k).2.1 ≠ s' k := by
        by_contra hall; push Not at hall; exact h (funext fun k => (hall k).symm)
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  simp_rw [hterm]
  rw [Finset.sum_eq_single (fun k => (x k).2.1) (fun s' _ hne => by simp [hne]) (by simp)]
  simp only [↓reduceIte]; congr 2; funext k; exact Prod.ext rfl (Prod.ext rfl (by rw [hinv, boostSpatial_neg_one hm]))

lemma diracOneParticleUnitary_neg_one {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracOneParticleUnitary hm ⟨-1, 0⟩ ψ = -ψ := by
  change Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm
    (diracLpUnitary hm 1 ⟨-1, 0⟩ (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m) ψ)) = -ψ
  rw [diracLpUnitary_neg_one hm 1, pow_one, neg_one_smul, map_neg, fin1Dirac_comp_symm]

lemma fermionicFockPoincareRep_neg_one {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) :
    fermionicFockPoincareRep hm ⟨-1, 0⟩ Ψ = fermionParityOp m Ψ :=
  lp.ext (funext fun n => Subtype.ext (diracLpUnitary_neg_one hm n (Ψ n).1))
lemma fermionicFockPoincareRep_mul_apply {m : ℝ} (hm : 0 < m) (g₁ g₂ : PoincareCover) (Ψ : FermionicFockHilbert m) :
    fermionicFockPoincareRep hm g₁ (fermionicFockPoincareRep hm g₂ Ψ) = fermionicFockPoincareRep hm (g₁ * g₂) Ψ :=
  lp.ext (funext fun n => by simp only [fermionicFockPoincareRep_apply, map_mul]; rfl)
lemma fermionicFockPoincareRep_one_apply {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) :
    fermionicFockPoincareRep hm 1 Ψ = Ψ := lp.ext (funext fun n => by simp only [map_one]; rfl)
lemma fermionicFockPoincareRep_congr {m : ℝ} (hm : 0 < m) {g₁ g₂ : PoincareCover} (h : g₁ = g₂) (Ψ : FermionicFockHilbert m) :
    fermionicFockPoincareRep hm g₁ Ψ = fermionicFockPoincareRep hm g₂ Ψ := h ▸ rfl
lemma freeDiracCPT_poincare_pure {m : ℝ} (hm : 0 < m) (A : SL2C) (Ψ : FermionicFockHilbert m) :
    freeDiracCPT hm (fermionicFockPoincareRep hm ⟨A, 0⟩ Ψ) = fermionicFockPoincareRep hm ⟨A, 0⟩ (freeDiracCPT hm Ψ) := by
  have h := freeDiracCPT_poincare_covariant hm 0 A Ψ; rw [neg_zero] at h; exact h

/-! ### Section 2: 1-Particle and Fock Dirac Boosts, `piRotX1`, and 1-Particle CPT -/

/-- 1-particle Dirac `(0, 1)`-boost unitary `U₁(Λ₁(t))` on `Lp ℂ 2 (diracModeMeasure m)`. -/
def diracBoostOneParticle {m : ℝ} (hm : 0 < m) (t : ℝ) :
    Lp ℂ 2 (diracModeMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (diracModeMeasure m) where
  toLinearEquiv :=
    { toFun := diracOneParticleUnitary hm ⟨boost01SL2C t, 0⟩
      invFun := diracOneParticleUnitary hm ⟨boost01SL2C (-t), 0⟩
      map_add' := map_add _, map_smul' := map_smul _
      left_inv := fun ψ => by rw [← diracOneParticleUnitary_mul, poincare_pure_mul_d, ← boost01SL2C_add, neg_add_cancel, boost01SL2C_zero, poincare_pure_one_d, diracOneParticleUnitary_one]
      right_inv := fun ψ => by rw [← diracOneParticleUnitary_mul, poincare_pure_mul_d, ← boost01SL2C_add, add_neg_cancel, boost01SL2C_zero, poincare_pure_one_d, diracOneParticleUnitary_one] }
  norm_map' := (diracOneParticleUnitary hm ⟨boost01SL2C t, 0⟩).norm_map

lemma diracBoostOneParticle_zero {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracBoostOneParticle hm 0 ψ = ψ := by
  change diracOneParticleUnitary hm ⟨boost01SL2C 0, 0⟩ ψ = ψ; rw [boost01SL2C_zero, poincare_pure_one_d, diracOneParticleUnitary_one]
lemma diracBoostOneParticle_add {m : ℝ} (hm : 0 < m) (s t : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracBoostOneParticle hm (s + t) ψ = diracBoostOneParticle hm s (diracBoostOneParticle hm t ψ) := by
  change diracOneParticleUnitary hm ⟨boost01SL2C (s + t), 0⟩ ψ =
    diracOneParticleUnitary hm ⟨boost01SL2C s, 0⟩ (diracOneParticleUnitary hm ⟨boost01SL2C t, 0⟩ ψ)
  rw [boost01SL2C_add, ← poincare_pure_mul_d, diracOneParticleUnitary_mul]

/-- Full Fock-space Dirac `(0, 1)`-boost unitary `U(Λ₁(t))` on `FermionicFockHilbert m`. -/
def diracBoostFock {m : ℝ} (hm : 0 < m) (t : ℝ) :
    FermionicFockHilbert m ≃ₗᵢ[ℂ] FermionicFockHilbert m where
  toFun Ψ := fermionicFockPoincareRep hm ⟨boost01SL2C t, 0⟩ Ψ
  invFun Ψ := fermionicFockPoincareRep hm ⟨boost01SL2C (-t), 0⟩ Ψ
  map_add' _ _ := lp.ext (funext fun n => by simp [fermionicFockPoincareRep_apply])
  map_smul' _ _ := lp.ext (funext fun n => by simp [fermionicFockPoincareRep_apply])
  left_inv Ψ := (fermionicFockPoincareRep_mul_apply hm _ _ Ψ).trans
    ((fermionicFockPoincareRep_congr hm (by rw [poincare_pure_mul_d, ← boost01SL2C_add, neg_add_cancel, boost01SL2C_zero]; rfl) Ψ).trans (fermionicFockPoincareRep_one_apply hm Ψ))
  right_inv Ψ := (fermionicFockPoincareRep_mul_apply hm _ _ Ψ).trans
    ((fermionicFockPoincareRep_congr hm (by rw [poincare_pure_mul_d, ← boost01SL2C_add, add_neg_cancel, boost01SL2C_zero]; rfl) Ψ).trans (fermionicFockPoincareRep_one_apply hm Ψ))
  norm_map' Ψ := (fermionicFockPoincareRep hm ⟨boost01SL2C t, 0⟩).norm_map Ψ

@[simp] lemma diracBoostFock_coe {m : ℝ} (hm : 0 < m) (t : ℝ) (Ψ : FermionicFockHilbert m) :
    diracBoostFock hm t Ψ = fermionicFockPoincareRep hm ⟨boost01SL2C t, 0⟩ Ψ := rfl
lemma diracBoostFock_zero {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) : diracBoostFock hm 0 Ψ = Ψ :=
  (fermionicFockPoincareRep_congr hm (by rw [boost01SL2C_zero]; rfl) Ψ).trans (fermionicFockPoincareRep_one_apply hm Ψ)
lemma diracBoostFock_add {m : ℝ} (hm : 0 < m) (s t : ℝ) (Ψ : FermionicFockHilbert m) :
    diracBoostFock hm (s + t) Ψ = diracBoostFock hm s (diracBoostFock hm t Ψ) :=
  (fermionicFockPoincareRep_congr hm (by rw [boost01SL2C_add, ← poincare_pure_mul_d]) Ψ).trans (fermionicFockPoincareRep_mul_apply hm _ _ Ψ).symm
lemma diracBoostFock_vac {m : ℝ} (hm : 0 < m) (t : ℝ) :
    diracBoostFock hm t (fermionicFockVac m) = fermionicFockVac m := fermionicFockVac_inv hm ⟨boost01SL2C t, 0⟩
lemma diracBoostFock_mem_domain {m : ℝ} (hm : 0 < m) (t : ℝ) {Ψ : FermionicFockHilbert m}
    (hΨ : Ψ ∈ fermionicFockDomain m) : diracBoostFock hm t Ψ ∈ fermionicFockDomain m :=
  fermionicFockDomain_poincare_inv hm ⟨boost01SL2C t, 0⟩ hΨ

/-- 1-particle `x¹`-axis `π`-rotation unitary `U₁(rotX1PiSL2C)` satisfying `piRotX1² = -1`. -/
def diracPiRotX1OneParticle {m : ℝ} (hm : 0 < m) :
    Lp ℂ 2 (diracModeMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (diracModeMeasure m) where
  toLinearEquiv :=
    { toFun := diracOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩, invFun := diracOneParticleUnitary hm ⟨rotX1PiSL2C⁻¹, 0⟩
      map_add' := map_add _, map_smul' := map_smul _
      left_inv := fun ψ => by rw [← diracOneParticleUnitary_mul, poincare_pure_mul_d, inv_mul_cancel, poincare_pure_one_d, diracOneParticleUnitary_one]
      right_inv := fun ψ => by rw [← diracOneParticleUnitary_mul, poincare_pure_mul_d, mul_inv_cancel, poincare_pure_one_d, diracOneParticleUnitary_one] }
  norm_map' := (diracOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩).norm_map

theorem diracPiRotX1OneParticle_sq {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracPiRotX1OneParticle hm (diracPiRotX1OneParticle hm ψ) = -ψ := by
  change diracOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ (diracOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ ψ) = -ψ
  rw [← diracOneParticleUnitary_mul, poincare_pure_mul_d, rotX1PiSL2C_sq, diracOneParticleUnitary_neg_one hm]

lemma diracPiRotX1OneParticle_comm_boost {m : ℝ} (hm : 0 < m) (t : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracPiRotX1OneParticle hm (diracBoostOneParticle hm t ψ) = diracBoostOneParticle hm t (diracPiRotX1OneParticle hm ψ) := by
  change diracOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ (diracOneParticleUnitary hm ⟨boost01SL2C t, 0⟩ ψ) =
    diracOneParticleUnitary hm ⟨boost01SL2C t, 0⟩ (diracOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ ψ)
  rw [← diracOneParticleUnitary_mul, ← diracOneParticleUnitary_mul, poincare_pure_mul_d, poincare_pure_mul_d, rotX1PiSL2C_comm_boost01SL2C]

/-- Full Fock-space `x¹`-axis `π`-rotation unitary `U(rotX1PiSL2C)` satisfying `piRotX1² = (-1)^F`. -/
def diracPiRotX1Fock {m : ℝ} (hm : 0 < m) : FermionicFockHilbert m ≃ₗᵢ[ℂ] FermionicFockHilbert m where
  toFun Ψ := fermionicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ Ψ
  invFun Ψ := fermionicFockPoincareRep hm ⟨rotX1PiSL2C⁻¹, 0⟩ Ψ
  map_add' _ _ := lp.ext (funext fun n => by simp [fermionicFockPoincareRep_apply])
  map_smul' _ _ := lp.ext (funext fun n => by simp [fermionicFockPoincareRep_apply])
  left_inv Ψ := (fermionicFockPoincareRep_mul_apply hm _ _ Ψ).trans
    ((fermionicFockPoincareRep_congr hm (by rw [poincare_pure_mul_d, inv_mul_cancel]; rfl) Ψ).trans (fermionicFockPoincareRep_one_apply hm Ψ))
  right_inv Ψ := (fermionicFockPoincareRep_mul_apply hm _ _ Ψ).trans
    ((fermionicFockPoincareRep_congr hm (by rw [poincare_pure_mul_d, mul_inv_cancel]; rfl) Ψ).trans (fermionicFockPoincareRep_one_apply hm Ψ))
  norm_map' Ψ := (fermionicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩).norm_map Ψ

@[simp] lemma diracPiRotX1Fock_coe {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) :
    diracPiRotX1Fock hm Ψ = fermionicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ Ψ := rfl
theorem diracPiRotX1Fock_sq {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) :
    diracPiRotX1Fock hm (diracPiRotX1Fock hm Ψ) = fermionParityOp m Ψ :=
  (fermionicFockPoincareRep_mul_apply hm _ _ Ψ).trans
    ((fermionicFockPoincareRep_congr hm (by rw [poincare_pure_mul_d, rotX1PiSL2C_sq]) Ψ).trans (fermionicFockPoincareRep_neg_one hm Ψ))
lemma diracPiRotX1Fock_vac {m : ℝ} (hm : 0 < m) :
    diracPiRotX1Fock hm (fermionicFockVac m) = fermionicFockVac m := fermionicFockVac_inv hm ⟨rotX1PiSL2C, 0⟩
lemma diracPiRotX1Fock_mem_domain {m : ℝ} (hm : 0 < m) {Ψ : FermionicFockHilbert m}
    (hΨ : Ψ ∈ fermionicFockDomain m) : diracPiRotX1Fock hm Ψ ∈ fermionicFockDomain m :=
  fermionicFockDomain_poincare_inv hm ⟨rotX1PiSL2C, 0⟩ hΨ
lemma diracPiRotX1Fock_comm_boost {m : ℝ} (hm : 0 < m) (t : ℝ) (Ψ : FermionicFockHilbert m) :
    diracPiRotX1Fock hm (diracBoostFock hm t Ψ) = diracBoostFock hm t (diracPiRotX1Fock hm Ψ) :=
  (fermionicFockPoincareRep_mul_apply hm _ _ Ψ).trans
    ((fermionicFockPoincareRep_congr hm (by rw [poincare_pure_mul_d, poincare_pure_mul_d, rotX1PiSL2C_comm_boost01SL2C]) Ψ).trans
      (fermionicFockPoincareRep_mul_apply hm _ _ Ψ).symm)

/-- Untwisted composition `Θ ∘ piRotX1` already squares to `+1` on the entire Fock space (`(-1)^F · (-1)^F = 1`). -/
theorem freeDiracCPT_piRotX1_sq {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) :
    freeDiracCPT hm (diracPiRotX1Fock hm (freeDiracCPT hm (diracPiRotX1Fock hm Ψ))) = Ψ := by
  rw [diracPiRotX1Fock_coe, freeDiracCPT_poincare_pure hm rotX1PiSL2C, freeDiracCPT_sq_eq_fermionParity hm]
  have hpar : fermionicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ (fermionParityOp m (diracPiRotX1Fock hm Ψ)) =
      fermionParityOp m (diracPiRotX1Fock hm (diracPiRotX1Fock hm Ψ)) :=
    lp.ext (funext fun n => by simp [fermionicFockPoincareRep_apply, map_smul])
  rw [hpar, diracPiRotX1Fock_sq hm, fermionParityOp_involutive]

/-- Canonical 1-particle Dirac CPT antiunitary `Θ₁` satisfying `Θ₁² = -1`. -/
def diracOneParticleCPT (m : ℝ) : Lp ℂ 2 (diracModeMeasure m) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (diracModeMeasure m) :=
  diracOneParticleCPTFamily m I Complex.norm_I

theorem diracOneParticleCPT_sq (m : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracOneParticleCPT m (diracOneParticleCPT m ψ) = -ψ := by
  apply Lp.ext
  filter_upwards [diracOneParticleCPTFamily_coeFn m I Complex.norm_I (diracOneParticleCPT m ψ),
    (measurePreserving_diracModeFlip m).quasiMeasurePreserving.ae (diracOneParticleCPTFamily_coeFn m I Complex.norm_I ψ),
    Lp.coeFn_neg ψ] with x h1 h2 hneg
  change (diracOneParticleCPTFamily m I Complex.norm_I (diracOneParticleCPT m ψ)) x = (-ψ) x
  rw [h1, hneg, Pi.neg_apply]
  have h2' : diracOneParticleCPT m ψ (diracModeFlip x) =
      diracModeCPTPhase I (!x.1) * star (ψ (diracModeFlip (diracModeFlip x))) := h2
  rw [h2', diracModeFlip_involutive, star_mul', star_star, ← mul_assoc, diracModeCPTPhase_I_sq, neg_one_mul]

lemma diracOneParticleCPT_poincare_covariant {m : ℝ} (hm : 0 < m) (a : Momentum) (A : SL2C)
    (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracOneParticleCPT m (diracOneParticleUnitary hm ⟨A, a⟩ ψ) =
      diracOneParticleUnitary hm ⟨A, -a⟩ (diracOneParticleCPT m ψ) := by
  let ψ1 := Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m) ψ
  have hsec : ψ1 ∈ SectorLp (diracModeMeasure m) false 1 := fun σ => by
    have hσ : σ = 1 := Subsingleton.elim σ 1
    subst hσ; simp only [permSign, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, ite_self, one_smul]
    apply Lp.ext; filter_upwards [permComp_coeFn (diracModeMeasure m) 1 ψ1] with x hx; exact hx
  have hcov := congr_arg (fun x : FermionicFockHilbert m => (x 1).1)
    (freeDiracCPT_poincare_covariant hm a A (fermionicDomEmbed m (DFinsupp.single 1 ⟨ψ1, hsec⟩)))
  simp only [freeDiracCPT, freeDiracCPTFamily_apply, fermionicFockPoincareRep_apply,
    diracSectorCPTFamily_val, fermionicDomEmbed_apply, DFinsupp.single_eq_same] at hcov
  change Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm
      (diracLpCPTFamily m 1 I Complex.norm_I (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m)
        (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm (diracLpUnitary hm 1 ⟨A, a⟩ ψ1)))) =
    Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm
      (diracLpUnitary hm 1 ⟨A, -a⟩ (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m)
        (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm (diracLpCPTFamily m 1 I Complex.norm_I ψ1))))
  rw [fin1Dirac_symm_comp, fin1Dirac_symm_comp]; exact congr_arg _ hcov

lemma diracOneParticleCPT_comm_boost {m : ℝ} (hm : 0 < m) (t : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracOneParticleCPT m (diracBoostOneParticle hm t ψ) = diracBoostOneParticle hm t (diracOneParticleCPT m ψ) := by
  have h := diracOneParticleCPT_poincare_covariant hm 0 (boost01SL2C t) ψ; rw [neg_zero] at h; exact h
lemma diracOneParticleCPT_comm_piRotX1 {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracOneParticleCPT m (diracPiRotX1OneParticle hm ψ) = diracPiRotX1OneParticle hm (diracOneParticleCPT m ψ) := by
  have h := diracOneParticleCPT_poincare_covariant hm 0 rotX1PiSL2C ψ; rw [neg_zero] at h; exact h

/-! ### Section 3: Fermionic Klein Twist `Z` (`Z Ω = Ω`, `Z² = (-1)^F`) -/

/-- Sectorwise phase of the vacuum-normalized fermionic Klein twist `Z = (1 + i (-1)^F) / (1 + i)`:
`1` on even particle-number sectors and `-i` on odd particle-number sectors. -/
def diracKleinTwistPhase (n : ℕ) : ℂ := if Even n then 1 else -I

lemma diracKleinTwistPhase_zero : diracKleinTwistPhase 0 = 1 := by simp [diracKleinTwistPhase]
lemma diracKleinTwistPhase_one : diracKleinTwistPhase 1 = -I := by simp [diracKleinTwistPhase]
lemma diracKleinTwistPhase_norm (n : ℕ) : ‖diracKleinTwistPhase n‖ = 1 := by unfold diracKleinTwistPhase; split_ifs <;> simp
lemma diracKleinTwistPhase_star_mul (n : ℕ) : star (diracKleinTwistPhase n) * diracKleinTwistPhase n = 1 := by
  unfold diracKleinTwistPhase; split_ifs <;> simp
lemma diracKleinTwistPhase_sq (n : ℕ) : diracKleinTwistPhase n ^ 2 = (-1 : ℂ) ^ n := by
  unfold diracKleinTwistPhase; split_ifs with h
  · rw [one_pow, h.neg_one_pow]
  · rw [Nat.not_even_iff_odd] at h; rw [neg_sq, Complex.I_sq, h.neg_one_pow]
lemma diracKleinTwistPhase_succ (n : ℕ) :
    diracKleinTwistPhase (n + 1) = (-I) * (-1 : ℂ) ^ n * diracKleinTwistPhase n := by
  unfold diracKleinTwistPhase; rcases Nat.even_or_odd n with he | ho
  · rw [if_pos he, if_neg (Nat.not_even_iff_odd.mpr he.add_one), he.neg_one_pow]; ring
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho), if_pos ho.add_one, ho.neg_one_pow]; linear_combination Complex.I_sq

/-- Exact closed form `diracKleinTwistPhase n = (1 + i (-1)^n) / (1 + i)` and relation to
`(1 + i (-1)^n) / √2` up to the constant global phase `(1 - i) / √2`. -/
theorem diracKleinTwistPhase_eq_formula (n : ℕ) :
    diracKleinTwistPhase n = (1 + I * (-1 : ℂ) ^ n) / (1 + I) ∧
    diracKleinTwistPhase n = ((1 - I) / (Real.sqrt 2 : ℂ)) * ((1 + I * (-1 : ℂ) ^ n) / (Real.sqrt 2 : ℂ)) := by
  have h1i : (1 + I : ℂ) ≠ 0 := by intro h; have := congr_arg Complex.re h; norm_num at this
  have hs2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  unfold diracKleinTwistPhase; rcases Nat.even_or_odd n with he | ho
  · rw [if_pos he, he.neg_one_pow, mul_one]; constructor
    · exact (div_self h1i).symm
    · rw [div_mul_div_comm, hs2]; linear_combination (1 / 2 : ℂ) * Complex.I_sq
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho), ho.neg_one_pow, mul_neg, mul_one]; constructor
    · field_simp [h1i]; linear_combination -Complex.I_sq
    · rw [div_mul_div_comm, hs2]; linear_combination -(1 / 2 : ℂ) * Complex.I_sq

/-- 1-particle Klein twist unitary `Z₁ = (-i) · id` on `Lp ℂ 2 (diracModeMeasure m)`. -/
def diracKleinTwistOneParticle (m : ℝ) : Lp ℂ 2 (diracModeMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (diracModeMeasure m) where
  toLinearEquiv :=
    { toFun := fun ψ => (-I) • ψ, invFun := fun ψ => I • ψ
      map_add' := fun ψ χ => smul_add (-I) ψ χ, map_smul' := fun c ψ => smul_comm (-I) c ψ
      left_inv := fun ψ => by change I • ((-I) • ψ) = ψ; rw [smul_smul]; simp
      right_inv := fun ψ => by change (-I) • (I • ψ) = ψ; rw [smul_smul]; simp }
  norm_map' ψ := by change ‖(-I) • ψ‖ = ‖ψ‖; rw [norm_smul, norm_neg, Complex.norm_I, one_mul]

@[simp] lemma diracKleinTwistOneParticle_apply (m : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracKleinTwistOneParticle m ψ = (-I) • ψ := rfl
lemma diracKleinTwistOneParticle_sq (m : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracKleinTwistOneParticle m (diracKleinTwistOneParticle m ψ) = -ψ := by simp [smul_smul]

private def kleinTwistFockFun (m : ℝ) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ = 1) (Ψ : FermionicFockHilbert m) :
    FermionicFockHilbert m :=
  ⟨fun n => c n • Ψ n, memℓp_gen (by
    have hn (n : ℕ) : ‖c n • Ψ n‖ = ‖Ψ n‖ := by rw [norm_smul, hc n, one_mul]
    simpa only [hn] using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp Ψ.2)⟩

/-- Full Fock-space unitary fermionic Klein twist `Z = (1 + i (-1)^F) / (1 + i)` (`Z Ω = Ω`, `Z² = (-1)^F`). -/
def diracKleinTwistFock (m : ℝ) : FermionicFockHilbert m ≃ₗᵢ[ℂ] FermionicFockHilbert m where
  toFun := kleinTwistFockFun m diracKleinTwistPhase diracKleinTwistPhase_norm
  invFun := kleinTwistFockFun m (fun n => star (diracKleinTwistPhase n)) (fun n => by simp [diracKleinTwistPhase_norm])
  map_add' Ψ Φ := lp.ext (funext fun n => smul_add (diracKleinTwistPhase n) (Ψ n) (Φ n))
  map_smul' c Ψ := lp.ext (funext fun n => smul_comm (diracKleinTwistPhase n) c (Ψ n))
  left_inv Ψ := lp.ext (funext fun n => by
    change star (diracKleinTwistPhase n) • (diracKleinTwistPhase n • Ψ n) = Ψ n
    rw [smul_smul, diracKleinTwistPhase_star_mul, one_smul])
  right_inv Ψ := lp.ext (funext fun n => by
    change diracKleinTwistPhase n • (star (diracKleinTwistPhase n) • Ψ n) = Ψ n
    rw [smul_smul, mul_comm, diracKleinTwistPhase_star_mul, one_smul])
  norm_map' Ψ := by
    change ‖kleinTwistFockFun m diracKleinTwistPhase diracKleinTwistPhase_norm Ψ‖ = ‖Ψ‖
    have hsq : ‖kleinTwistFockFun m diracKleinTwistPhase diracKleinTwistPhase_norm Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      rw [fermionicFockHilbert_norm_sq_eq_tsum, fermionicFockHilbert_norm_sq_eq_tsum]
      exact tsum_congr fun n => by
        change ‖diracKleinTwistPhase n • Ψ n‖ ^ 2 = ‖Ψ n‖ ^ 2; rw [norm_smul, diracKleinTwistPhase_norm, one_mul]
    nlinarith [norm_nonneg (kleinTwistFockFun m diracKleinTwistPhase diracKleinTwistPhase_norm Ψ), norm_nonneg Ψ]

@[simp] lemma diracKleinTwistFock_apply (m : ℝ) (Ψ : FermionicFockHilbert m) (n : ℕ) :
    diracKleinTwistFock m Ψ n = diracKleinTwistPhase n • Ψ n := rfl
@[simp] lemma diracKleinTwistFock_symm_apply (m : ℝ) (Ψ : FermionicFockHilbert m) (n : ℕ) :
    (diracKleinTwistFock m).symm Ψ n = star (diracKleinTwistPhase n) • Ψ n := rfl

theorem diracKleinTwistFock_sq (m : ℝ) (Ψ : FermionicFockHilbert m) :
    diracKleinTwistFock m (diracKleinTwistFock m Ψ) = fermionParityOp m Ψ :=
  lp.ext (funext fun n => by
    change diracKleinTwistPhase n • (diracKleinTwistPhase n • Ψ n) = ((-1 : ℂ) ^ n) • Ψ n
    rw [smul_smul, ← sq, diracKleinTwistPhase_sq])

theorem diracKleinTwistFock_vac (m : ℝ) :
    diracKleinTwistFock m (fermionicFockVac m) = fermionicFockVac m :=
  lp.ext (funext fun n => by
    rw [diracKleinTwistFock_apply]; cases n with
    | zero => rw [diracKleinTwistPhase_zero, one_smul]
    | succ k =>
      have h0 : fermionicFockVac m (k + 1) = 0 := by
        change fermionicDomEmbed m (diracVac m) (k + 1) = 0
        rw [fermionicDomEmbed_apply]; exact DFinsupp.single_eq_of_ne (Nat.succ_ne_zero k)
      rw [h0, smul_zero])

lemma diracKleinTwistFock_mem_domain (m : ℝ) {Ψ : FermionicFockHilbert m}
    (hΨ : Ψ ∈ fermionicFockDomain m) : diracKleinTwistFock m Ψ ∈ fermionicFockDomain m := by
  rcases hΨ with ⟨Φ, rfl⟩
  refine ⟨DFinsupp.mapRange (fun n (f : SectorLp (diracModeMeasure m) false n) => diracKleinTwistPhase n • f)
    (fun _ => smul_zero _) Φ, lp.ext (funext fun n => by simp [fermionicDomEmbed_apply])⟩

lemma diracKleinTwistFock_comm_poincare {m : ℝ} (hm : 0 < m) (g : PoincareCover) (Ψ : FermionicFockHilbert m) :
    diracKleinTwistFock m (fermionicFockPoincareRep hm g Ψ) = fermionicFockPoincareRep hm g (diracKleinTwistFock m Ψ) :=
  lp.ext (funext fun n => by simp [fermionicFockPoincareRep_apply, map_smul])

lemma freeDiracCPT_diracKleinTwist {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) :
    freeDiracCPT hm (diracKleinTwistFock m Ψ) = (diracKleinTwistFock m).symm (freeDiracCPT hm Ψ) :=
  lp.ext (funext fun n => by simp [freeDiracCPT, freeDiracCPTFamily_apply, map_smulₛₗ])

/-! ### Section 4: Antiunitary Wedge Conjugation `J₁ = Z₁ Θ₁ piRotX1₁` and `J = Z Θ piRotX1` -/

/-- 1-particle antiunitary wedge conjugation `J₁ = Z₁ ∘ Θ₁ ∘ piRotX1₁` satisfying `J₁² = +1`. -/
def diracWedgeConjOneParticle {m : ℝ} (hm : 0 < m) :
    Lp ℂ 2 (diracModeMeasure m) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (diracModeMeasure m) :=
  (diracPiRotX1OneParticle hm).trans ((diracOneParticleCPT m).trans (diracKleinTwistOneParticle m))

theorem diracWedgeConjOneParticle_apply {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracWedgeConjOneParticle hm ψ = diracKleinTwistOneParticle m (diracOneParticleCPT m (diracPiRotX1OneParticle hm ψ)) := rfl

theorem diracWedgeConjOneParticle_involutive {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracWedgeConjOneParticle hm (diracWedgeConjOneParticle hm ψ) = ψ := by
  simp only [diracWedgeConjOneParticle_apply, diracKleinTwistOneParticle_apply]
  rw [map_smul, map_smulₛₗ, map_neg, Complex.conj_I, neg_neg, smul_smul, show (-I) * I = (1 : ℂ) by simp, one_smul,
    diracOneParticleCPT_comm_piRotX1 hm, diracOneParticleCPT_sq m, map_neg, diracPiRotX1OneParticle_sq hm, neg_neg]

theorem diracWedgeConjOneParticle_inner {m : ℝ} (hm : 0 < m) (ψ χ : Lp ℂ 2 (diracModeMeasure m)) :
    ⟪diracWedgeConjOneParticle hm ψ, diracWedgeConjOneParticle hm χ⟫_ℂ = ⟪χ, ψ⟫_ℂ :=
  antiunitary_inner (diracWedgeConjOneParticle hm) ψ χ

theorem diracWedgeConjOneParticle_comm_boost {m : ℝ} (hm : 0 < m) (t : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracWedgeConjOneParticle hm (diracBoostOneParticle hm t ψ) = diracBoostOneParticle hm t (diracWedgeConjOneParticle hm ψ) := by
  simp only [diracWedgeConjOneParticle_apply, diracKleinTwistOneParticle_apply]
  rw [diracPiRotX1OneParticle_comm_boost hm, diracOneParticleCPT_comm_boost hm, map_smul]

/-- Full Fock-space antiunitary wedge conjugation `J = Z ∘ Θ ∘ piRotX1` on `FermionicFockHilbert m`. -/
def diracWedgeConjFock {m : ℝ} (hm : 0 < m) : FermionicFockHilbert m ≃ₗᵢ⋆[ℂ] FermionicFockHilbert m :=
  (diracPiRotX1Fock hm).trans ((freeDiracCPT hm).trans (diracKleinTwistFock m))

theorem diracWedgeConjFock_apply {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) :
    diracWedgeConjFock hm Ψ = diracKleinTwistFock m (freeDiracCPT hm (diracPiRotX1Fock hm Ψ)) := rfl

theorem diracWedgeConjFock_involutive {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) :
    diracWedgeConjFock hm (diracWedgeConjFock hm Ψ) = Ψ := by
  simp only [diracWedgeConjFock_apply]
  have h1 : diracPiRotX1Fock hm (diracKleinTwistFock m (freeDiracCPT hm (diracPiRotX1Fock hm Ψ))) =
      diracKleinTwistFock m (diracPiRotX1Fock hm (freeDiracCPT hm (diracPiRotX1Fock hm Ψ))) :=
    (diracKleinTwistFock_comm_poincare hm ⟨rotX1PiSL2C, 0⟩ _).symm
  rw [h1, freeDiracCPT_diracKleinTwist hm, (diracKleinTwistFock m).apply_symm_apply, freeDiracCPT_piRotX1_sq hm]

theorem diracWedgeConjFock_inner {m : ℝ} (hm : 0 < m) (Ψ Φ : FermionicFockHilbert m) :
    ⟪diracWedgeConjFock hm Ψ, diracWedgeConjFock hm Φ⟫_ℂ = ⟪Φ, Ψ⟫_ℂ := antiunitary_inner (diracWedgeConjFock hm) Ψ Φ
theorem diracWedgeConjFock_vac {m : ℝ} (hm : 0 < m) :
    diracWedgeConjFock hm (fermionicFockVac m) = fermionicFockVac m := by
  rw [diracWedgeConjFock_apply, diracPiRotX1Fock_vac, freeDiracCPT_vac, diracKleinTwistFock_vac]
theorem diracWedgeConjFock_mem_domain {m : ℝ} (hm : 0 < m) {Ψ : FermionicFockHilbert m}
    (hΨ : Ψ ∈ fermionicFockDomain m) : diracWedgeConjFock hm Ψ ∈ fermionicFockDomain m :=
  diracKleinTwistFock_mem_domain m (freeDiracCPT_mem_domain hm (diracPiRotX1Fock_mem_domain hm hΨ))

theorem diracWedgeConjFock_comm_boost {m : ℝ} (hm : 0 < m) (t : ℝ) (Ψ : FermionicFockHilbert m) :
    diracWedgeConjFock hm (diracBoostFock hm t Ψ) = diracBoostFock hm t (diracWedgeConjFock hm Ψ) :=
  calc diracWedgeConjFock hm (diracBoostFock hm t Ψ)
      = diracKleinTwistFock m (freeDiracCPT hm (diracPiRotX1Fock hm (diracBoostFock hm t Ψ))) := rfl
    _ = diracKleinTwistFock m (freeDiracCPT hm (fermionicFockPoincareRep hm ⟨boost01SL2C t, 0⟩ (diracPiRotX1Fock hm Ψ))) :=
        congr_arg (fun v => diracKleinTwistFock m (freeDiracCPT hm v)) (diracPiRotX1Fock_comm_boost hm t Ψ)
    _ = diracKleinTwistFock m (fermionicFockPoincareRep hm ⟨boost01SL2C t, 0⟩ (freeDiracCPT hm (diracPiRotX1Fock hm Ψ))) :=
        congr_arg (diracKleinTwistFock m) (freeDiracCPT_poincare_pure hm (boost01SL2C t) (diracPiRotX1Fock hm Ψ))
    _ = fermionicFockPoincareRep hm ⟨boost01SL2C t, 0⟩ (diracKleinTwistFock m (freeDiracCPT hm (diracPiRotX1Fock hm Ψ))) :=
        diracKleinTwistFock_comm_poincare hm ⟨boost01SL2C t, 0⟩ _
    _ = diracBoostFock hm t (diracWedgeConjFock hm Ψ) := rfl

private lemma diracSectorWedgeConj_inv_aux {m : ℝ} (hm : 0 < m) (n : ℕ) (f : SectorLp (diracModeMeasure m) false n) :
    diracKleinTwistPhase n • diracSectorCPTFamily m n I Complex.norm_I
      (diracSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ (diracKleinTwistPhase n • diracSectorCPTFamily m n I Complex.norm_I
        (diracSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ f))) = f := by
  have h := congr_arg (fun x : FermionicFockHilbert m => x n)
    (diracWedgeConjFock_involutive hm (fermionicDomEmbed m (DFinsupp.single n f)))
  have hsingle : fermionicDomEmbed m (DFinsupp.single n f) n = f := DFinsupp.single_eq_same
  rw [diracWedgeConjFock_apply, diracWedgeConjFock_apply, diracKleinTwistFock_apply] at h
  change diracKleinTwistPhase n • diracSectorCPTFamily m n I Complex.norm_I
      (diracSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ (diracKleinTwistPhase n • diracSectorCPTFamily m n I Complex.norm_I
        (diracSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ (fermionicDomEmbed m (DFinsupp.single n f) n)))) =
    fermionicDomEmbed m (DFinsupp.single n f) n at h
  rwa [hsingle] at h

/-- Sectorwise antiunitary wedge conjugation `J_n` on `SectorLp (diracModeMeasure m) false n`. -/
def diracSectorWedgeConj {m : ℝ} (hm : 0 < m) (n : ℕ) :
    SectorLp (diracModeMeasure m) false n ≃ₗᵢ⋆[ℂ] SectorLp (diracModeMeasure m) false n where
  toFun f := diracKleinTwistPhase n • diracSectorCPTFamily m n I Complex.norm_I (diracSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ f)
  invFun f := diracKleinTwistPhase n • diracSectorCPTFamily m n I Complex.norm_I (diracSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ f)
  map_add' f g := by simp [map_add, smul_add]
  map_smul' c f := by
    change diracKleinTwistPhase n • diracSectorCPTFamily m n I Complex.norm_I (diracSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ (c • f)) =
      starRingEnd ℂ c • (diracKleinTwistPhase n • diracSectorCPTFamily m n I Complex.norm_I (diracSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ f))
    rw [map_smul, map_smulₛₗ, smul_comm]
  left_inv := diracSectorWedgeConj_inv_aux hm n
  right_inv := diracSectorWedgeConj_inv_aux hm n
  norm_map' f := by
    change ‖diracKleinTwistPhase n • (diracSectorCPTFamily m n I Complex.norm_I (diracSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ f))‖ = ‖f‖
    rw [norm_smul, diracKleinTwistPhase_norm, one_mul, (diracSectorCPTFamily m n I Complex.norm_I).norm_map, (diracSectorUnitary hm n _).norm_map]

lemma diracWedgeConjFock_apply_sector {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) (n : ℕ) :
    diracWedgeConjFock hm Ψ n = diracSectorWedgeConj hm n (Ψ n) := rfl

/-- Exact CAR creation intertwining: `J_{n+1} (c†(ψ) f) = (-1)^n c†(J₁ ψ) (J_n f)`. -/
theorem diracSectorWedgeConj_createSector {m : ℝ} (hm : 0 < m) {n : ℕ}
    (ψ : Lp ℂ 2 (diracModeMeasure m)) (f : SectorLp (diracModeMeasure m) false n) :
    diracSectorWedgeConj hm (n + 1) (createSector (diracModeMeasure m) false ψ f) =
      ((-1 : ℂ) ^ n) • createSector (diracModeMeasure m) false (diracWedgeConjOneParticle hm ψ) (diracSectorWedgeConj hm n f) := by
  change diracKleinTwistPhase (n + 1) • diracSectorCPTFamily m (n + 1) I Complex.norm_I
      (diracSectorUnitary hm (n + 1) ⟨rotX1PiSL2C, 0⟩ (createSector (diracModeMeasure m) false ψ f)) = _
  rw [diracSectorUnitary_createSector, diracSectorCPTFamily_createSector]
  have hcr_smul (c : ℂ) (φ : Lp ℂ 2 (diracModeMeasure m)) (g : SectorLp (diracModeMeasure m) false n) :
      createSector (diracModeMeasure m) false (c • φ) g = c • createSector (diracModeMeasure m) false φ g := by
    have h := congr_arg (fun Φ : FermionicFockDom m => Φ (n + 1)) (fermiCreate_smul m c φ (DFinsupp.single n g))
    simp [createOp_single] at h; exact h
  have hJ1 : diracWedgeConjOneParticle hm ψ =
      (-I) • diracOneParticleCPTFamily m I Complex.norm_I (diracOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ ψ) := rfl
  change _ = ((-1 : ℂ) ^ n) • createSector (diracModeMeasure m) false (diracWedgeConjOneParticle hm ψ)
      (diracKleinTwistPhase n • diracSectorCPTFamily m n I Complex.norm_I (diracSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ f))
  rw [hJ1, hcr_smul, map_smul, smul_smul, smul_smul, diracKleinTwistPhase_succ]; congr 1; ring

/-! ### Section 5: Real Spinor Matrix `diracWedgeMat` & Untwisted Field Covariance -/

lemma diracSpinorMat_rotX1PiSL2C : diracSpinorMat rotX1PiSL2C = block4 rotX1PiSL2C.1 0 0 rotX1PiSL2C.1 := by
  have hinv : (rotX1PiSL2C⁻¹).1 = -rotX1PiSL2C.1 := congr_arg Subtype.val rotX1PiSL2C_inv
  have hct : (rotX1PiSL2C⁻¹).1ᴴ = rotX1PiSL2C.1 := by
    rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [rotX1PiSL2C, conjTranspose_apply]
  unfold diracSpinorMat; rw [hct]

lemma diracSpinorMat_rotX1PiSL2C_inv : diracSpinorMat rotX1PiSL2C⁻¹ = -diracSpinorMat rotX1PiSL2C := by
  have hinv : (rotX1PiSL2C⁻¹).1 = -rotX1PiSL2C.1 := congr_arg Subtype.val rotX1PiSL2C_inv
  have hct : ((rotX1PiSL2C⁻¹)⁻¹).1ᴴ = -rotX1PiSL2C.1 := by
    rw [inv_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp [rotX1PiSL2C, conjTranspose_apply]
  rw [diracSpinorMat_rotX1PiSL2C]; unfold diracSpinorMat; rw [hinv, hct]
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4]

/-- Real, symmetric, involutive spinor matrix `M_W := i · S(rotX1Pi) · γ₅ = block4 σ₁ 0 0 (-σ₁)`. -/
def diracWedgeMat : Matrix (Fin 4) (Fin 4) ℂ := I • (diracSpinorMat rotX1PiSL2C * gamma5)

lemma diracWedgeMat_real_entry (α β : Fin 4) : star (diracWedgeMat α β) = diracWedgeMat α β := by
  unfold diracWedgeMat; rw [diracSpinorMat_rotX1PiSL2C]
  fin_cases α <;> fin_cases β <;> simp [rotX1PiSL2C, gamma5_eq_block4, block4]

lemma diracWedgeMat_sq : diracWedgeMat * diracWedgeMat = 1 := by
  unfold diracWedgeMat; rw [diracSpinorMat_rotX1PiSL2C]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotX1PiSL2C, gamma5_eq_block4, block4, Matrix.mul_apply, Fin.sum_univ_four]

private lemma freeDiracCPT_fin4_sum {m : ℝ} (hm : 0 < m) (v : Fin 4 → FermionicFockHilbert m) :
    freeDiracCPT hm (∑ β : Fin 4, v β) = ∑ β : Fin 4, freeDiracCPT hm (v β) := by
  simp only [Fin.sum_univ_four, freeDiracCPT_add]

private lemma freeDiracCPT_domainOp_eq {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) (ψ : fermionicFockDomain m) :
    freeDiracCPT hm (diracDomainOp hm α f ψ : FermionicFockHilbert m) =
      I • ∑ β : Fin 4, gamma5 α β • (diracAdjDomainOp hm β (cptTestFn f)
        ⟨freeDiracCPT hm ψ.1, freeDiracCPT_mem_domain hm ψ.2⟩ : FermionicFockHilbert m) :=
  freeDiracCPTFamily_domainOp hm I Complex.norm_I α f ψ

private lemma fin4_bilinear_rearrange {E : Type*} [AddCommGroup E] [Module ℂ E]
    (a : Fin 4 → ℂ) (b : Fin 4 → Fin 4 → ℂ) (v : Fin 4 → E) :
    ∑ β : Fin 4, a β • (I • ∑ γ : Fin 4, b β γ • v γ) =
      ∑ γ : Fin 4, (∑ β : Fin 4, a β * (I * b β γ)) • v γ := by
  have h1 (β : Fin 4) : a β • (I • ∑ γ : Fin 4, b β γ • v γ) = ∑ γ : Fin 4, (a β * (I * b β γ)) • v γ := by
    rw [smul_smul, Finset.smul_sum]; exact Finset.sum_congr rfl fun γ _ => by rw [smul_smul]; congr 1; ring
  simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun γ _ => Finset.sum_smul.symm

/-- Exact field covariance under untwisted `Θ ∘ piRotX1`: maps `ψ_α(f)` on `W_R` into
`∑ γ, (diracWedgeMat)_{α γ} ψ_γ†(wedgeReflectTestFn f)` on `W_L`. -/
theorem freeDiracCPT_piRotX1_field {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) (ψ : fermionicFockDomain m) :
    freeDiracCPT hm (diracPiRotX1Fock hm (diracDomainOp hm α f ψ : FermionicFockHilbert m)) =
      ∑ γ : Fin 4, diracWedgeMat α γ • (diracAdjDomainOp hm γ (wedgeReflectTestFn f)
        ⟨freeDiracCPT hm (diracPiRotX1Fock hm ψ.1),
          freeDiracCPT_mem_domain hm (diracPiRotX1Fock_mem_domain hm ψ.2)⟩ : FermionicFockHilbert m) := by
  let g : PoincareCover := ⟨rotX1PiSL2C, 0⟩
  let ψ' : fermionicFockDomain m := ⟨fermionicFockPoincareRep hm g ψ.1, fermionicFockDomain_poincare_inv hm g ψ.2⟩
  let ψ'' : fermionicFockDomain m := ⟨freeDiracCPT hm ψ'.1, freeDiracCPT_mem_domain hm ψ'.2⟩
  have hrot : fermionicFockPoincareRep hm g (diracDomainOp hm α f ψ : FermionicFockHilbert m) =
      ∑ β : Fin 4, (diracSpinorMat rotX1PiSL2C⁻¹ α β) • (diracDomainOp hm β (poincareTestAct g f) ψ' : FermionicFockHilbert m) :=
    diracDomainOp_poincare_covariant hm g α f ψ
  have hst_entry (β : Fin 4) : star (diracSpinorMat rotX1PiSL2C⁻¹ α β) = diracSpinorMat rotX1PiSL2C α β := by
    rw [diracSpinorMat_rotX1PiSL2C_inv, diracSpinorMat_rotX1PiSL2C]; fin_cases α <;> fin_cases β <;> simp [rotX1PiSL2C, block4]
  have hmat (γ : Fin 4) : ∑ β : Fin 4, star (diracSpinorMat rotX1PiSL2C⁻¹ α β) * (I * gamma5 β γ) = diracWedgeMat α γ := by
    simp_rw [hst_entry, diracWedgeMat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring
  let v : Fin 4 → FermionicFockHilbert m := fun γ => (diracAdjDomainOp hm γ (wedgeReflectTestFn f) ψ'' : FermionicFockHilbert m)
  have hterm (β : Fin 4) : freeDiracCPT hm ((diracSpinorMat rotX1PiSL2C⁻¹ α β) •
        (diracDomainOp hm β (poincareTestAct g f) ψ' : FermionicFockHilbert m)) =
      star (diracSpinorMat rotX1PiSL2C⁻¹ α β) • (I • ∑ γ : Fin 4, gamma5 β γ • v γ) :=
    (freeDiracCPT_smul hm _ _).trans (congr_arg (fun w : FermionicFockHilbert m => star (diracSpinorMat rotX1PiSL2C⁻¹ α β) • w)
      (freeDiracCPT_domainOp_eq hm β (poincareTestAct g f) ψ'))
  have hstep : ∑ β : Fin 4, freeDiracCPT hm ((diracSpinorMat rotX1PiSL2C⁻¹ α β) •
        (diracDomainOp hm β (poincareTestAct g f) ψ' : FermionicFockHilbert m)) =
      ∑ γ : Fin 4, diracWedgeMat α γ • v γ := by
    refine (Finset.sum_congr rfl fun β _ => hterm β).trans
      ((fin4_bilinear_rearrange (fun β => star (diracSpinorMat rotX1PiSL2C⁻¹ α β)) (fun β γ => gamma5 β γ) v).trans
        (Finset.sum_congr rfl fun γ _ => congr_arg (· • v γ) (hmat γ)))
  exact (congr_arg (freeDiracCPT hm) hrot).trans ((freeDiracCPT_fin4_sum hm _).trans hstep)

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
