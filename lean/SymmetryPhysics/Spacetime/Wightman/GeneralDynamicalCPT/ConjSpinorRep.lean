/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT.TemperedTubeLaplace

/-!
# Conjugate Holomorphic Spinor Representations & Global Conjugate-Transpose Identity

Constructs the conjugate holomorphic spinor representation `conjSpinorRep ρ` matching adjoint
fields (`F.fieldAdj`) and establishes the global conjugate-transpose identity on `SL(2, ℂ)²`:

1. **Conjugate & Per-Slot Holomorphic Spinor Representations (`conjSpinorRep`, `slotSpinorRep`,
   `slotHoloRep`):**
   Defines `(conjSpinorRep ρ).holoRep (A, B) := (ρ.holoRep (B⁻¹, A⁻¹))ᵀ`, proves it is a
   `SpinorRep d` obeying `IsHolomorphicSpinorRep` with real restriction `(ρ.toRealRep A).map star`
   matching `spinorOrConjEntry ρ true A`.
2. **Rational `SL(2, ℂ)²` Chart (`sl2cChartAVec`, `sl2cChartBVec`, `sl2cChartInv`):**
   Explicit holomorphic local coordinates around `(1, 1) ∈ SL(2, ℂ)²` sending `ℝ⁶` into
   `realSL2CEmbed`.
3. **Global Conjugate-Transpose Identity (`holoRep_conjTranspose`):**
   Derives `(ρ.holoRep (A, B))ᴴ = ρ.holoRep (Aᴴ, Bᴴ)` on all of `SL(2, ℂ) × SL(2, ℂ)` directly
   from `ρ.adj_compat` and `IsHolomorphicSpinorRep ρ`, yielding `(ρ.holoRep (-1, 1))ᴴ = ρ.holoRep (-1, 1)`
   and the exact CPT spinor pairing identity
   `(slotHoloRep ρ (!b) (-1, 1)).map star * slotHoloRep ρ b (-1, 1) = (-1)^ρ.parity • 1`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

/-! ### Section 1: Conjugate Holomorphic Spinor Representation & Slot Representations -/

/-- Conjugate holomorphic spinor representation `(A, B) ↦ (ρ.holoRep (B⁻¹, A⁻¹))ᵀ`, whose real
restriction is `A ↦ (ρ.toRealRep A).map star` (matching adjoint fields `F.fieldAdj`). -/
def conjSpinorRep {d : ℕ} (ρ : SpinorRep d) : SpinorRep d where
  holoRep :=
    { toFun := fun g => (ρ.holoRep (g.2⁻¹, g.1⁻¹))ᵀ
      map_one' := by
        change (ρ.holoRep ((1 : SL2C)⁻¹, (1 : SL2C)⁻¹))ᵀ = 1
        rw [inv_one, show ((1 : SL2C), (1 : SL2C)) = (1 : SL2C × SL2C) from rfl, map_one,
          Matrix.transpose_one]
      map_mul' := fun g₁ g₂ => by
        change (ρ.holoRep ((g₁.2 * g₂.2)⁻¹, (g₁.1 * g₂.1)⁻¹))ᵀ =
          (ρ.holoRep (g₁.2⁻¹, g₁.1⁻¹))ᵀ * (ρ.holoRep (g₂.2⁻¹, g₂.1⁻¹))ᵀ
        rw [_root_.mul_inv_rev, _root_.mul_inv_rev,
          show (g₂.2⁻¹ * g₁.2⁻¹, g₂.1⁻¹ * g₁.1⁻¹) = (g₂.2⁻¹, g₂.1⁻¹) * (g₁.2⁻¹, g₁.1⁻¹) from rfl,
          map_mul, Matrix.transpose_mul] }
  parity := ρ.parity
  adj_compat := fun A => by
    change ((ρ.holoRep ((sl2cAdjInv A)⁻¹, A⁻¹))ᵀ)ᴴ = (ρ.holoRep ((A⁻¹)⁻¹, ((sl2cAdjInv A)⁻¹)⁻¹))ᵀ
    rw [inv_inv, inv_inv, ← ρ.adj_compat A]
    ext i j
    simp [Matrix.conjTranspose_apply]
  map_neg_one := by
    change (ρ.holoRep ((-1 : SL2C)⁻¹, (-1 : SL2C)⁻¹))ᵀ = ((-1 : ℂ) ^ ρ.parity) • 1
    rw [inv_neg, inv_one, ρ.map_neg_one, Matrix.transpose_smul, Matrix.transpose_one]

lemma conjSpinorRep_toRealRep {d : ℕ} (ρ : SpinorRep d) (A : SL2C) :
    (conjSpinorRep ρ).toRealRep A = (ρ.toRealRep A).map star := by
  change (ρ.holoRep ((sl2cAdjInv A)⁻¹, A⁻¹))ᵀ = (ρ.holoRep (A, sl2cAdjInv A)).map star
  rw [← ρ.adj_compat A]
  ext i j
  simp [Matrix.conjTranspose_apply]

lemma isHolomorphicSpinorRep_conjSpinorRep {d : ℕ} {ρ : SpinorRep d}
    (hρ : IsHolomorphicSpinorRep ρ) : IsHolomorphicSpinorRep (conjSpinorRep ρ) := by
  rcases hρ with ⟨F, hF_diff, hF_eq⟩
  refine ⟨fun u v => (F (vecAdjugate v) (vecAdjugate u))ᵀ, fun i j => ?_, fun A B => ?_⟩
  · have hswap : Differentiable ℂ (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) =>
        (vecAdjugate p.2, vecAdjugate p.1)) :=
      (differentiable_vecAdjugate.comp differentiable_snd).prodMk
        (differentiable_vecAdjugate.comp differentiable_fst)
    exact (hF_diff j i).comp hswap
  · change (ρ.holoRep (B⁻¹, A⁻¹))ᵀ = (F (vecAdjugate (vecOfMat2 B.1)) (vecAdjugate (vecOfMat2 A.1)))ᵀ
    rw [vecAdjugate_eq_inv B, vecAdjugate_eq_inv A, hF_eq B⁻¹ A⁻¹]

/-- Per-slot spinor representation: `ρ` for a field (`false`) and `conjSpinorRep ρ` for an
adjoint field (`true`). -/
def slotSpinorRep {d : ℕ} (ρ : SpinorRep d) (b : Bool) : SpinorRep d :=
  if b then conjSpinorRep ρ else ρ

/-- Per-slot holomorphic `SL(2, ℂ) × SL(2, ℂ)` spinor matrix. -/
def slotHoloRep {d : ℕ} (ρ : SpinorRep d) (b : Bool) (g : SL2C × SL2C) : Matrix (Fin d) (Fin d) ℂ :=
  (slotSpinorRep ρ b).holoRep g

lemma slotHoloRep_one {d : ℕ} (ρ : SpinorRep d) (b : Bool) :
    slotHoloRep ρ b 1 = 1 := (slotSpinorRep ρ b).holoRep.map_one

lemma slotHoloRep_mul {d : ℕ} (ρ : SpinorRep d) (b : Bool) (g₁ g₂ : SL2C × SL2C) :
    slotHoloRep ρ b (g₁ * g₂) = slotHoloRep ρ b g₁ * slotHoloRep ρ b g₂ :=
  (slotSpinorRep ρ b).holoRep.map_mul g₁ g₂

lemma slotHoloRep_real_eq_spinorOrConjEntry {d : ℕ} (ρ : SpinorRep d) (b : Bool) (A : SL2C)
    (α β : Fin d) :
    slotHoloRep ρ b (realSL2CEmbed A) α β = spinorOrConjEntry ρ b A α β := by
  cases b
  · rfl
  · change (conjSpinorRep ρ).toRealRep A α β = star (ρ.toRealRep A α β)
    rw [conjSpinorRep_toRealRep]; rfl

lemma isHolomorphicSpinorRep_slotSpinorRep {d : ℕ} {ρ : SpinorRep d}
    (hρ : IsHolomorphicSpinorRep ρ) (b : Bool) :
    IsHolomorphicSpinorRep (slotSpinorRep ρ b) := by
  cases b
  · exact hρ
  · exact isHolomorphicSpinorRep_conjSpinorRep hρ

/-! ### Section 2: Rational `SL(2, ℂ)²` Chart Around `(1, 1)` -/

/-- Explicit rational `SL(2, ℂ)²` chart vectors around `(1, 1)` mapping `ℝ⁶` into `realSL2CEmbed`. -/
def sl2cChartAVec (v : Fin 6 → ℂ) : Fin 4 → ℂ :=
  ![1 + (v 0 + I * v 3), v 1 + I * v 4, v 2 + I * v 5,
    (1 + (v 1 + I * v 4) * (v 2 + I * v 5)) / (1 + (v 0 + I * v 3))]

def sl2cChartBVec (v : Fin 6 → ℂ) : Fin 4 → ℂ :=
  ![(1 + (v 1 - I * v 4) * (v 2 - I * v 5)) / (1 + (v 0 - I * v 3)),
    -(v 2 - I * v 5), -(v 1 - I * v 4), 1 + (v 0 - I * v 3)]

private lemma sl2cChart_denom_ne0 {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ))
    (s : ℂ) (hs : ‖s‖ = 1) : 1 + (v 0 + s * v 3) ≠ 0 := by
  have h0 : ‖v 0‖ < 1 / 4 := lt_of_le_of_lt (norm_le_pi_norm v 0) (by simpa using Metric.mem_ball.mp hv)
  have h3 : ‖v 3‖ < 1 / 4 := lt_of_le_of_lt (norm_le_pi_norm v 3) (by simpa using Metric.mem_ball.mp hv)
  intro h; have h1 : ‖(1 : ℂ)‖ = ‖-(v 0 + s * v 3)‖ := congr_arg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_one, norm_neg] at h1
  linarith [show ‖v 0 + s * v 3‖ ≤ ‖v 0‖ + ‖v 3‖ by simpa [norm_mul, hs] using norm_add_le (v 0) (s * v 3)]

lemma sl2cChartA_ne0 {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : 1 + (v 0 + I * v 3) ≠ 0 :=
  sl2cChart_denom_ne0 hv I Complex.norm_I

lemma sl2cChartB_ne0 {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : 1 + (v 0 - I * v 3) ≠ 0 := by
  simpa [sub_eq_add_neg, neg_mul] using sl2cChart_denom_ne0 hv (-I) (by simp)

def sl2cChartA {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : SL2C :=
  ⟨mat2OfVec (sl2cChartAVec v), by
    rw [mat2OfVec, Matrix.det_fin_two]; simp [sl2cChartAVec]; have h := sl2cChartA_ne0 hv; field_simp [h]; ring⟩

def sl2cChartB {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : SL2C :=
  ⟨mat2OfVec (sl2cChartBVec v), by
    rw [mat2OfVec, Matrix.det_fin_two]; simp [sl2cChartBVec]; have h := sl2cChartB_ne0 hv; field_simp [h]; ring⟩

lemma vec_sl2cChartA {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) :
    vecOfMat2 (sl2cChartA hv).1 = sl2cChartAVec v := by ext k; fin_cases k <;> rfl

lemma vec_sl2cChartB {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) :
    vecOfMat2 (sl2cChartB hv).1 = sl2cChartBVec v := by ext k; fin_cases k <;> rfl

lemma sl2cChart_real_eq {r : Fin 6 → ℝ} (hv : (fun k => (r k : ℂ)) ∈ Metric.ball 0 (1 / 4 : ℝ)) :
    sl2cChartB hv = sl2cAdjInv (sl2cChartA hv) := by
  apply Subtype.ext; change mat2OfVec (sl2cChartBVec _) = ((sl2cChartA hv)⁻¹).1ᴴ
  rw [show ((sl2cChartA hv)⁻¹).1 = mat2OfVec (vecAdjugate (sl2cChartAVec (fun k => (r k : ℂ)))) by
    rw [← vec_sl2cChartA hv, vecAdjugate_eq_inv, mat2OfVec_vecOfMat2]]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mat2OfVec, sl2cChartBVec, sl2cChartAVec, vecAdjugate, Matrix.conjTranspose_apply] <;> ring

def sl2cChartInv (P Q : SL2C) : Fin 6 → ℂ :=
  let a := P.1 0 0 - 1; let a' := Q.1 1 1 - 1
  ![(a + a') / 2, (P.1 0 1 - Q.1 1 0) / 2, (P.1 1 0 - Q.1 0 1) / 2,
    (a - a') / (2 * I), (P.1 0 1 + Q.1 1 0) / (2 * I), (P.1 1 0 + Q.1 0 1) / (2 * I)]

lemma sl2cChartInv_recover {P Q : SL2C} (hv : sl2cChartInv P Q ∈ Metric.ball 0 (1 / 4 : ℝ)) :
    sl2cChartA hv = P ∧ sl2cChartB hv = Q := by
  have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have ha : sl2cChartInv P Q 0 + I * sl2cChartInv P Q 3 = P.1 0 0 - 1 := by simp [sl2cChartInv]; field_simp [hI]; ring
  have ha' : sl2cChartInv P Q 0 - I * sl2cChartInv P Q 3 = Q.1 1 1 - 1 := by simp [sl2cChartInv]; field_simp [hI]; ring
  have hb : sl2cChartInv P Q 1 + I * sl2cChartInv P Q 4 = P.1 0 1 := by simp [sl2cChartInv]; field_simp [hI]; ring
  have hb' : sl2cChartInv P Q 1 - I * sl2cChartInv P Q 4 = -Q.1 1 0 := by simp [sl2cChartInv]; field_simp [hI]; ring
  have hc : sl2cChartInv P Q 2 + I * sl2cChartInv P Q 5 = P.1 1 0 := by simp [sl2cChartInv]; field_simp [hI]; ring
  have hc' : sl2cChartInv P Q 2 - I * sl2cChartInv P Q 5 = -Q.1 0 1 := by simp [sl2cChartInv]; field_simp [hI]; ring
  have hP00 : P.1 0 0 ≠ 0 := by have := sl2cChartA_ne0 hv; rw [ha] at this; simpa using this
  have hQ11 : Q.1 1 1 ≠ 0 := by have := sl2cChartB_ne0 hv; rw [ha'] at this; simpa using this
  have hdetP : P.1 0 0 * P.1 1 1 - P.1 0 1 * P.1 1 0 = 1 := by have := P.2; rwa [Matrix.det_fin_two] at this
  have hdetQ : Q.1 0 0 * Q.1 1 1 - Q.1 0 1 * Q.1 1 0 = 1 := by have := Q.2; rwa [Matrix.det_fin_two] at this
  constructor <;> apply Subtype.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sl2cChartA, sl2cChartB, mat2OfVec, sl2cChartAVec, sl2cChartBVec, ha, ha', hb, hb', hc, hc']
  · field_simp [hP00]; linear_combination -hdetP
  · field_simp [hQ11]; linear_combination -hdetQ

lemma sl2cChartInv_norm_le (P Q : SL2C) {η : ℝ} (hη : 0 < η)
    (hP : dist (vecOfMat2 P.1) (vecOfMat2 1) < η) (hQ : dist (vecOfMat2 Q.1) (vecOfMat2 1) < η) :
    sl2cChartInv P Q ∈ Metric.ball 0 η := by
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

lemma sl2cChartAVec_diff : DifferentiableOn ℂ sl2cChartAVec (Metric.ball 0 (1 / 4 : ℝ)) :=
  differentiableOn_pi.mpr fun k => by
    fin_cases k
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => 1 + (v 0 + I * v 3)) _; fun_prop
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => v 1 + I * v 4) _; fun_prop
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => v 2 + I * v 5) _; fun_prop
    · exact diffOn_div_c (by fun_prop) (by fun_prop) (fun _ hv => sl2cChartA_ne0 hv)

lemma sl2cChartBVec_diff : DifferentiableOn ℂ sl2cChartBVec (Metric.ball 0 (1 / 4 : ℝ)) :=
  differentiableOn_pi.mpr fun k => by
    fin_cases k
    · exact diffOn_div_c (by fun_prop) (by fun_prop) (fun _ hv => sl2cChartB_ne0 hv)
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => -(v 2 - I * v 5)) _; fun_prop
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => -(v 1 - I * v 4)) _; fun_prop
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => 1 + (v 0 - I * v 3)) _; fun_prop

lemma real_vanish_ball6_chart {η : ℝ} (hη : 0 < η) {G : (Fin 6 → ℂ) → ℂ}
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

/-! ### Section 3: Global Conjugate-Transpose Identity & CPT Spinor Pairing Identities -/

/-- Conjugate transpose `A ↦ Aᴴ` on `SL(2, ℂ)` (order-reversing involution). -/
def sl2cConjTranspose (A : SL2C) : SL2C :=
  ⟨A.1ᴴ, by rw [Matrix.det_conjTranspose, A.2]; simp⟩

lemma sl2cConjTranspose_one : sl2cConjTranspose 1 = 1 := Subtype.ext (by simp [sl2cConjTranspose])
lemma sl2cConjTranspose_neg_one : sl2cConjTranspose (-1) = -1 :=
  Subtype.ext (by simp [sl2cConjTranspose])
lemma sl2cConjTranspose_invol (A : SL2C) : sl2cConjTranspose (sl2cConjTranspose A) = A :=
  Subtype.ext (by simp [sl2cConjTranspose])
lemma sl2cConjTranspose_mul (A B : SL2C) :
    sl2cConjTranspose (A * B) = sl2cConjTranspose B * sl2cConjTranspose A :=
  Subtype.ext (by change (A.1 * B.1)ᴴ = B.1ᴴ * A.1ᴴ; exact Matrix.conjTranspose_mul A.1 B.1)
lemma sl2cConjTranspose_sl2cAdjInv (A : SL2C) : sl2cConjTranspose (sl2cAdjInv A) = A⁻¹ :=
  Subtype.ext (by change ((A⁻¹).1ᴴ)ᴴ = (A⁻¹).1; exact Matrix.conjTranspose_conjTranspose _)
lemma sl2cConjTranspose_eq_inv_sl2cAdjInv (A : SL2C) :
    sl2cConjTranspose A = (sl2cAdjInv A)⁻¹ :=
  Subtype.ext (sl2cAdjInv_inv A).symm

private def vecConjTrans (w : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![star (w 0), star (w 2), star (w 1), star (w 3)]

private lemma vecConjTrans_vecOfMat2 (A : SL2C) :
    vecConjTrans (vecOfMat2 A.1) = vecOfMat2 (sl2cConjTranspose A).1 := by
  ext k; fin_cases k <;> simp [vecConjTrans, vecOfMat2, sl2cConjTranspose, Matrix.conjTranspose_apply]

private lemma differentiable_star_comp_vecConjTrans {f : (Fin 4 → ℂ) × (Fin 4 → ℂ) → ℂ}
    (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) =>
      star (f (vecConjTrans p.1, vecConjTrans p.2))) := by
  let J : (Fin 4 → ℂ) × (Fin 4 → ℂ) → (Fin 4 → ℂ) × (Fin 4 → ℂ) :=
    fun p => (vecConjTrans p.1, vecConjTrans p.2)
  have hJ_add (p q : (Fin 4 → ℂ) × (Fin 4 → ℂ)) : J (p + q) = J p + J q := by
    ext k <;> fin_cases k <;> simp [J, vecConjTrans]
  have hJ_smul (c : ℂ) (p : (Fin 4 → ℂ) × (Fin 4 → ℂ)) : J (c • p) = star c • J p := by
    ext k <;> fin_cases k <;> simp [J, vecConjTrans]
  have hJ_norm (p : (Fin 4 → ℂ) × (Fin 4 → ℂ)) : ‖J p‖ = ‖p‖ := by
    have h4 (w : Fin 4 → ℂ) : ‖vecConjTrans w‖ = ‖w‖ := by
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun k => ?_
        fin_cases k <;> simp [vecConjTrans] <;> exact norm_le_pi_norm w _
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (vecConjTrans w))).mpr fun k => ?_
        fin_cases k
        · simpa [vecConjTrans] using norm_le_pi_norm (vecConjTrans w) 0
        · simpa [vecConjTrans] using norm_le_pi_norm (vecConjTrans w) 2
        · simpa [vecConjTrans] using norm_le_pi_norm (vecConjTrans w) 1
        · simpa [vecConjTrans] using norm_le_pi_norm (vecConjTrans w) 3
    exact congr_arg₂ max (h4 p.1) (h4 p.2)
  have hJ_cont : Continuous J :=
    (continuous_pi fun k => by
      fin_cases k <;> exact Complex.continuous_conj.comp ((continuous_apply _).comp continuous_fst)).prodMk
    (continuous_pi fun k => by
      fin_cases k <;> exact Complex.continuous_conj.comp ((continuous_apply _).comp continuous_snd))
  intro p₀
  let L : ((Fin 4 → ℂ) × (Fin 4 → ℂ)) →L[ℂ] ℂ := fderiv ℂ f (J p₀)
  let L' : ((Fin 4 → ℂ) × (Fin 4 → ℂ)) →L[ℂ] ℂ :=
    { toFun := fun v => star (L (J v))
      map_add' := fun v w => by rw [hJ_add, map_add, star_add]
      map_smul' := fun c v => by rw [hJ_smul, map_smul, smul_eq_mul, star_mul', star_star]; rfl
      cont := Complex.continuous_conj.comp (L.continuous.comp hJ_cont) }
  have hfd_f : HasFDerivAt f L (J p₀) := (hf (J p₀)).hasFDerivAt
  have hfd_g : HasFDerivAt (fun p => star (f (J p))) L' p₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hfd_f ⊢
    intro c hc
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp (hfd_f hc)
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun h hh => ?_⟩
    have hJh : dist (J h) 0 < δ := by rwa [dist_zero_right, hJ_norm, ← dist_zero_right]
    have hbd := hball hJh
    have heq : star (f (J (p₀ + h))) - star (f (J p₀)) - L' h =
        star (f (J p₀ + J h) - f (J p₀) - L (J h)) := by
      simp only [L', ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, hJ_add, star_sub]
    rw [heq, norm_star, ← hJ_norm h]; exact hbd
  exact hfd_g.differentiableAt

/-- **Global Conjugate-Transpose Identity for Holomorphic Spinor Representations:**
For every holomorphic `ρ : SpinorRep d`, `(ρ.holoRep (A, B))ᴴ = ρ.holoRep (Aᴴ, Bᴴ)` holds on all
of `SL(2, ℂ) × SL(2, ℂ)` (derived from `ρ.adj_compat`, holomorphy, and connectedness of `SL(2, ℂ)²`). -/
theorem holoRep_conjTranspose {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    (A B : SL2C) :
    (ρ.holoRep (A, B))ᴴ = ρ.holoRep (sl2cConjTranspose A, sl2cConjTranspose B) := by
  rcases hρ with ⟨F, hF_diff, hF_eq⟩
  let Ψ : SL2C × SL2C →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun g => (ρ.holoRep (sl2cConjTranspose g.1, sl2cConjTranspose g.2))ᴴ
      map_one' := by
        change (ρ.holoRep (sl2cConjTranspose 1, sl2cConjTranspose 1))ᴴ = 1
        rw [sl2cConjTranspose_one, show ((1 : SL2C), (1 : SL2C)) = (1 : SL2C × SL2C) from rfl,
          map_one, Matrix.conjTranspose_one]
      map_mul' := fun g₁ g₂ => by
        change (ρ.holoRep (sl2cConjTranspose (g₁.1 * g₂.1), sl2cConjTranspose (g₁.2 * g₂.2)))ᴴ = _
        rw [sl2cConjTranspose_mul, sl2cConjTranspose_mul,
          show (sl2cConjTranspose g₂.1 * sl2cConjTranspose g₁.1,
                sl2cConjTranspose g₂.2 * sl2cConjTranspose g₁.2) =
              (sl2cConjTranspose g₂.1, sl2cConjTranspose g₂.2) *
              (sl2cConjTranspose g₁.1, sl2cConjTranspose g₁.2) from rfl,
          map_mul, Matrix.conjTranspose_mul] }
  have hΨ_real (X : SL2C) : Ψ (realSL2CEmbed X) = ρ.holoRep (realSL2CEmbed X) := by
    change (ρ.holoRep (sl2cConjTranspose X, sl2cConjTranspose (sl2cAdjInv X)))ᴴ =
      ρ.holoRep (X, sl2cAdjInv X)
    rw [sl2cConjTranspose_eq_inv_sl2cAdjInv, sl2cConjTranspose_sl2cAdjInv, ← ρ.adj_compat X,
      Matrix.conjTranspose_conjTranspose]
  let F_star : (Fin 4 → ℂ) → (Fin 4 → ℂ) → Matrix (Fin d) (Fin d) ℂ :=
    fun u v => (F (vecConjTrans u) (vecConjTrans v))ᴴ
  have hF_star_diff (i j : Fin d) :
      Differentiable ℂ (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) => F_star p.1 p.2 i j) := by
    change Differentiable ℂ (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) =>
      star (F (vecConjTrans p.1) (vecConjTrans p.2) j i))
    exact differentiable_star_comp_vecConjTrans (hF_diff j i)
  have hΨ_eq (P Q : SL2C) : Ψ (P, Q) = F_star (vecOfMat2 P.1) (vecOfMat2 Q.1) := by
    change (ρ.holoRep (sl2cConjTranspose P, sl2cConjTranspose Q))ᴴ =
      (F (vecConjTrans (vecOfMat2 P.1)) (vecConjTrans (vecOfMat2 Q.1)))ᴴ
    rw [vecConjTrans_vecOfMat2, vecConjTrans_vecOfMat2, hF_eq]
  have hvec_cont : Continuous (fun X : SL2C => vecOfMat2 X.1) :=
    continuous_pi fun k => by fin_cases k <;> exact (continuous_apply_apply _ _).comp continuous_subtype_val
  let U : Set (SL2C × SL2C) :=
    { g | vecOfMat2 g.1.1 ∈ Metric.ball (vecOfMat2 1) (1 / 4 : ℝ) ∧
          vecOfMat2 g.2.1 ∈ Metric.ball (vecOfMat2 1) (1 / 4 : ℝ) }
  have hU_open : IsOpen U :=
    (Metric.isOpen_ball.preimage (hvec_cont.comp continuous_fst)).inter
      (Metric.isOpen_ball.preimage (hvec_cont.comp continuous_snd))
  have h1_U : (1 : SL2C × SL2C) ∈ U :=
    ⟨Metric.mem_ball_self (by norm_num), Metric.mem_ball_self (by norm_num)⟩
  have hU_eq : ∀ g ∈ U, Ψ g = ρ.holoRep g := by
    intro g hg
    have hv := sl2cChartInv_norm_le g.1 g.2 (by norm_num) (Metric.mem_ball.mp hg.1) (Metric.mem_ball.mp hg.2)
    have hrec := sl2cChartInv_recover hv
    ext i j
    let G : (Fin 6 → ℂ) → ℂ := fun v =>
      F_star (sl2cChartAVec v) (sl2cChartBVec v) i j - F (sl2cChartAVec v) (sl2cChartBVec v) i j
    have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 (1 / 4 : ℝ)) :=
      ((hF_star_diff i j).differentiableOn.comp (sl2cChartAVec_diff.prodMk sl2cChartBVec_diff)
        (Set.mapsTo_univ _ _)).sub
      ((hF_diff i j).differentiableOn.comp (sl2cChartAVec_diff.prodMk sl2cChartBVec_diff)
        (Set.mapsTo_univ _ _))
    have hG0 := sub_eq_zero.mp (real_vanish_ball6_chart (by norm_num) hG_diff (fun r hr => by
      dsimp only [G]
      rw [← vec_sl2cChartA hr, ← vec_sl2cChartB hr, ← hΨ_eq, ← hF_eq, sl2cChart_real_eq hr,
        show (sl2cChartA hr, sl2cAdjInv (sl2cChartA hr)) = realSL2CEmbed (sl2cChartA hr) from rfl,
        hΨ_real, sub_self]) (sl2cChartInv g.1 g.2) hv)
    rw [← vec_sl2cChartA hv, ← vec_sl2cChartB hv, hrec.1, hrec.2, ← hΨ_eq, ← hF_eq] at hG0
    exact hG0
  let K : Set (SL2C × SL2C) := { g | Ψ g = ρ.holoRep g }
  have hK_open : IsOpen K := isOpen_iff_mem_nhds.mpr fun g hg => by
    have hmul_cont : Continuous fun h : SL2C × SL2C => g⁻¹ * h :=
      (Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.comp continuous_fst)) _).prodMk
        (Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.comp continuous_snd)) _)
    refine Filter.mem_of_superset ((hU_open.preimage hmul_cont).mem_nhds (by simpa using h1_U)) fun h hh => ?_
    have hdecomp : h = g * (g⁻¹ * h) := by simp
    change Ψ h = ρ.holoRep h
    rw [hdecomp, map_mul Ψ g (g⁻¹ * h), map_mul ρ.holoRep g (g⁻¹ * h), hg, hU_eq (g⁻¹ * h) hh]
  have hK_closed : IsClosed K := by
    have hcont_holo : Continuous (fun g : SL2C × SL2C => ρ.holoRep g) :=
      continuous_matrix fun i j => by
        have heq : (fun g : SL2C × SL2C => ρ.holoRep g i j) =
            fun g => F (vecOfMat2 g.1.1) (vecOfMat2 g.2.1) i j := funext fun g => by rw [hF_eq]
        rw [heq]
        exact (hF_diff i j).continuous.comp
          ((hvec_cont.comp continuous_fst).prodMk (hvec_cont.comp continuous_snd))
    have hcont_Ψ : Continuous (fun g : SL2C × SL2C => Ψ g) :=
      continuous_matrix fun i j => by
        have heq : (fun g : SL2C × SL2C => Ψ g i j) =
            fun g => F_star (vecOfMat2 g.1.1) (vecOfMat2 g.2.1) i j := funext fun g => by rw [hΨ_eq]
        rw [heq]
        exact (hF_star_diff i j).continuous.comp
          ((hvec_cont.comp continuous_fst).prodMk (hvec_cont.comp continuous_snd))
    exact isClosed_eq hcont_Ψ hcont_holo
  have hK_all : ∀ g : SL2C × SL2C, g ∈ K := fun g => by
    by_contra hg
    obtain ⟨x, _, hxK, hxKc⟩ := isPathConnected_sl2c_prod.isConnected.isPreconnected K Kᶜ
      hK_open hK_closed.isOpen_compl (fun x _ => em (x ∈ K))
      ⟨1, trivial, by simp [K]⟩ ⟨g, trivial, hg⟩
    exact hxKc hxK
  have hmem := hK_all (sl2cConjTranspose A, sl2cConjTranspose B)
  simpa [K, Ψ, sl2cConjTranspose_invol] using hmem

lemma holoRep_neg_one_one_conjTranspose {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ) :
    (ρ.holoRep (-1, 1))ᴴ = ρ.holoRep (-1, 1) := by
  rw [holoRep_conjTranspose hρ (-1) 1, sl2cConjTranspose_neg_one, sl2cConjTranspose_one]

lemma holoRep_one_neg_one_conjTranspose {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ) :
    (ρ.holoRep (1, -1))ᴴ = ρ.holoRep (1, -1) := by
  rw [holoRep_conjTranspose hρ 1 (-1), sl2cConjTranspose_one, sl2cConjTranspose_neg_one]

lemma slotHoloRep_neg_one_one_sq {d : ℕ} (ρ : SpinorRep d) (b : Bool) :
    slotHoloRep ρ b (-1, 1) * slotHoloRep ρ b (-1, 1) = 1 := by
  rw [← slotHoloRep_mul]
  have h1 : ((-1 : SL2C), (1 : SL2C)) * (-1, 1) = (1 : SL2C × SL2C) := by ext <;> simp
  rw [h1, slotHoloRep_one]

lemma slotHoloRep_neg_one_one_conj_mul {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    (b : Bool) :
    (slotHoloRep ρ (!b) (-1, 1)).map star * slotHoloRep ρ b (-1, 1) =
      ((-1 : ℂ) ^ ρ.parity) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  cases b
  · change ((ρ.holoRep ((1 : SL2C)⁻¹, (-1 : SL2C)⁻¹))ᵀ).map star * ρ.holoRep (-1, 1) = _
    rw [inv_one, inv_neg, inv_one]
    have hmap : ((ρ.holoRep (1, -1))ᵀ).map star = (ρ.holoRep (1, -1))ᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [hmap, holoRep_one_neg_one_conjTranspose hρ, ← map_mul]
    have hprod : ((1 : SL2C), (-1 : SL2C)) * (-1, 1) = (-1, -1) := by ext <;> simp
    rw [hprod, ρ.map_neg_one]
  · change (ρ.holoRep (-1, 1)).map star * (ρ.holoRep ((1 : SL2C)⁻¹, (-1 : SL2C)⁻¹))ᵀ = _
    rw [inv_one, inv_neg, inv_one]
    have hmap : (ρ.holoRep (-1, 1)).map star = (ρ.holoRep (-1, 1))ᵀ := by
      have hH := holoRep_neg_one_one_conjTranspose hρ
      ext i j
      have hij := congr_fun (congr_fun hH j) i
      simpa [Matrix.conjTranspose_apply] using hij
    rw [hmap, ← Matrix.transpose_mul, ← map_mul]
    have hprod : ((1 : SL2C), (-1 : SL2C)) * (-1, 1) = (-1, -1) := by ext <;> simp
    rw [hprod, ρ.map_neg_one, Matrix.transpose_smul, Matrix.transpose_one]

lemma slotHoloRep_neg_one_one_star_eq {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    (b : Bool) :
    (slotHoloRep ρ (!b) (-1, 1)).map star =
      ((-1 : ℂ) ^ ρ.parity) • slotHoloRep ρ b (-1, 1) := by
  have h := congr_arg (· * slotHoloRep ρ b (-1, 1)) (slotHoloRep_neg_one_one_conj_mul hρ b)
  rw [Matrix.mul_assoc, slotHoloRep_neg_one_one_sq, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at h
  exact h

lemma slotHoloRep_neg_one_one_comm_real {d : ℕ} (ρ : SpinorRep d) (b : Bool) (A : SL2C) :
    slotHoloRep ρ b (-1, 1) * (slotSpinorRep ρ b).toRealRep A =
      (slotSpinorRep ρ b).toRealRep A * slotHoloRep ρ b (-1, 1) := by
  change slotHoloRep ρ b (-1, 1) * slotHoloRep ρ b (realSL2CEmbed A) =
    slotHoloRep ρ b (realSL2CEmbed A) * slotHoloRep ρ b (-1, 1)
  rw [← slotHoloRep_mul, ← slotHoloRep_mul]
  congr 1; ext <;> simp [realSL2CEmbed]

end
end SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
