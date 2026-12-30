/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.SmoothTorusConnections.SmoothBundleIntegerShift

/-!
# Group-Law and Commutation Identities for Embedded `SU(2) ↪ SU(N)` Clutching Maps

Helper identities for `clutchingMap4D N hN k` and `thooftTransition N n` used to construct global
`C²` connections on clutched twisted `PSU(N)` bundles over `T⁴`:

1. Integer exponent group law `clutchingMap4D N hN (a + b) x = clutchingMap4D N hN a x * clutchingMap4D N hN b x`
   and the right Maurer–Cartan cocycle identity `mcRight_add_clutchingMap4D`.
2. Skew-Hermiticity and tracelessness of `(∂_ν U_k) U_kᴴ` in `𝔰𝔲(N)`.
3. Exact commutation of `clutchingMap4D` and `(∂_ν U_k) U_kᴴ` with `thooftTransition`,
   `thooftTransitionInv`, `constTHooftConnection`, and `∂_ν (thooftTransition)` for `N ≥ 3`.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections

open Matrix Complex Real
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open SymmetryPhysics.Gauge.ChernSimonsWindingBase
open SymmetryPhysics.Gauge.ChernSimonsLevelQuantization
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise

noncomputable section

private lemma matZPow_eq_units_zpow {U : Mat2C} (hU : IsSU2 U) (a : ℤ) :
    matZPow U a = (((⟨U, Uᴴ, hU.mul_conjTranspose_self, hU.1⟩ : (Mat2C)ˣ) ^ a : (Mat2C)ˣ) : Mat2C) := by
  cases a with
  | ofNat m => simp [matZPow]
  | negSucc m => simp [matZPow]

private lemma matZPow_add_of_isSU2 {U : Mat2C} (hU : IsSU2 U) (a b : ℤ) :
    matZPow U (a + b) = matZPow U a * matZPow U b := by
  rw [matZPow_eq_units_zpow hU, matZPow_eq_units_zpow hU, matZPow_eq_units_zpow hU, _root_.zpow_add,
    Units.val_mul]

lemma clutchingMap4D_zero {N : ℕ} (hN : 2 ≤ N) (x : Fin 4 → ℝ) :
    clutchingMap4D N hN 0 x = 1 := by
  unfold clutchingMap4D periodicHedgehog compactHedgehog matZPow
  exact embedSU2InSUN_one hN

lemma clutchingMap4D_add {N : ℕ} (hN : 2 ≤ N) (a b : ℤ) (x : Fin 4 → ℝ) :
    clutchingMap4D N hN (a + b) x = clutchingMap4D N hN a x * clutchingMap4D N hN b x := by
  unfold clutchingMap4D periodicHedgehog compactHedgehog
  rw [matZPow_add_of_isSU2 (isSU2_compactHedgehogUnit _) a b, embedSU2InSUN_mul]

lemma clutchingMap4D_periodic' {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (τ : Fin 4) (x : Fin 4 → ℝ) :
    clutchingMap4D N hN k (shiftCoord x τ) = clutchingMap4D N hN k x := by
  unfold clutchingMap4D
  refine Fin.cases ?_ (fun i => ?_) τ
  · have htail : Fin.tail (shiftCoord x 0) = Fin.tail x := by ext a; simp [Fin.tail, shiftCoord]
    rw [htail]
  · have htail_sh : Fin.tail (shiftCoord x i.succ) =
        Function.update (Fin.tail x) i (Fin.tail x i + 1) := by
      ext a; by_cases h : a = i
      · subst h; simp [Fin.tail, shiftCoord]
      · have : a.succ ≠ i.succ := fun heq => h (Fin.succ_injective _ heq)
        simp [Fin.tail, shiftCoord, Function.update_of_ne this, Function.update_of_ne h]
    rw [htail_sh, periodicHedgehog_periodic]

lemma clutchingMap4D_unitary {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (x : Fin 4 → ℝ) :
    clutchingMap4D N hN k x * (clutchingMap4D N hN k x)ᴴ = 1 ∧
    (clutchingMap4D N hN k x)ᴴ * clutchingMap4D N hN k x = 1 := by
  have hR : clutchingMap4D N hN k x * (clutchingMap4D N hN k x)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp
      (clutchingMap4D_mem_SU hN k x)).1
  exact ⟨hR, mul_eq_one_comm.mp hR⟩

lemma mcRight_add_clutchingMap4D {N : ℕ} (hN : 2 ≤ N) (a b : ℤ) (ν : Fin 4)
    (x : Fin 4 → ℝ) :
    partialDeriv4 (clutchingMap4D N hN (a + b)) ν x * (clutchingMap4D N hN (a + b) x)ᴴ =
      partialDeriv4 (clutchingMap4D N hN a) ν x * (clutchingMap4D N hN a x)ᴴ +
      clutchingMap4D N hN a x *
        (partialDeriv4 (clutchingMap4D N hN b) ν x * (clutchingMap4D N hN b x)ᴴ) *
        (clutchingMap4D N hN a x)ᴴ := by
  have hfn : clutchingMap4D N hN (a + b) = fun y => clutchingMap4D N hN a y * clutchingMap4D N hN b y :=
    funext (clutchingMap4D_add hN a b)
  rw [hfn, partialDeriv4_mat_mul ((contDiff_clutchingMap4D hN a).differentiable (by norm_num) x)
    ((contDiff_clutchingMap4D hN b).differentiable (by norm_num) x) ν]
  dsimp only
  rw [Matrix.conjTranspose_mul, Matrix.add_mul]
  have hbR := (clutchingMap4D_unitary hN b x).1
  congr 1
  · calc partialDeriv4 (clutchingMap4D N hN a) ν x * clutchingMap4D N hN b x *
          ((clutchingMap4D N hN b x)ᴴ * (clutchingMap4D N hN a x)ᴴ)
        = partialDeriv4 (clutchingMap4D N hN a) ν x *
            (clutchingMap4D N hN b x * (clutchingMap4D N hN b x)ᴴ) *
            (clutchingMap4D N hN a x)ᴴ := by simp only [Matrix.mul_assoc]
      _ = partialDeriv4 (clutchingMap4D N hN a) ν x * (clutchingMap4D N hN a x)ᴴ := by
            rw [hbR, Matrix.mul_one]
  · simp only [Matrix.mul_assoc]

lemma mcRight_clutching_skewHerm {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (ν : Fin 4) (x : Fin 4 → ℝ) :
    (partialDeriv4 (clutchingMap4D N hN k) ν x * (clutchingMap4D N hN k x)ᴴ)ᴴ =
      -(partialDeriv4 (clutchingMap4D N hN k) ν x * (clutchingMap4D N hN k x)ᴴ) := by
  have hU_d := (contDiff_clutchingMap4D hN k).differentiable (by norm_num) x
  have hUadj_d : DifferentiableAt ℝ (fun y => (clutchingMap4D N hN k y)ᴴ) x :=
    ((matAdjCLM4 N).hasFDerivAt.comp x hU_d.hasFDerivAt).differentiableAt
  have hinv := fun y => (clutchingMap4D_unitary hN k y).1
  have h1 : partialDeriv4 (fun y => clutchingMap4D N hN k y * (clutchingMap4D N hN k y)ᴴ) ν x = 0 := by
    have hc : (fun y => clutchingMap4D N hN k y * (clutchingMap4D N hN k y)ᴴ) = fun _ => 1 :=
      funext hinv
    rw [hc, partialDeriv4_const]
  rw [partialDeriv4_mat_mul hU_d hUadj_d ν] at h1
  have hadj_pd : partialDeriv4 (fun y => (clutchingMap4D N hN k y)ᴴ) ν x =
      (partialDeriv4 (clutchingMap4D N hN k) ν x)ᴴ := by
    have hfd : HasFDerivAt (fun y => (clutchingMap4D N hN k y)ᴴ)
        ((matAdjCLM4 N).comp (fderiv ℝ (clutchingMap4D N hN k) x)) x :=
      (matAdjCLM4 N).hasFDerivAt.comp x hU_d.hasFDerivAt
    rw [partialDeriv4_of_hasFDerivAt hfd ν]; rfl
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← hadj_pd]
  exact eq_neg_of_add_eq_zero_right h1

lemma mcRight_clutching_trace {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (ν : Fin 4) (x : Fin 4 → ℝ) :
    Matrix.trace (partialDeriv4 (clutchingMap4D N hN k) ν x * (clutchingMap4D N hN k x)ᴴ) = 0 := by
  refine Fin.cases ?_ (fun j => ?_) ν
  · rw [partialDeriv4_clutchingMap4D_zero, Matrix.zero_mul, Matrix.trace_zero]
  · rw [partialDeriv4_clutchingMap4D_succ, show (clutchingMap4D N hN k x)ᴴ =
        embedSU2InSUN N hN (periodicHedgehog k (Fin.tail x))ᴴ
      from embedSU2InSUN_conjTranspose hN _, embedMat2Zero_mul_embedSU2, trace_embedMat2Zero]
    exact trace_mc_su2_eq_zero (isSU2_periodicHedgehog k)
      ((contDiff_periodicHedgehog k).differentiable (by norm_num) (Fin.tail x)) j

lemma thooftTransition_adj_eq_inv {N : ℕ} (hN : 1 ≤ N) (n : THooftFluxTensor)
    (μ : Fin 4) (x : Fin 4 → ℝ) :
    (thooftTransition N n μ x)ᴴ = thooftTransitionInv N n μ x := by
  have hR : thooftTransition N n μ x * (thooftTransition N n μ x)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp
      (thooftTransition_mem_SU hN n μ x)).1
  have hL : (thooftTransition N n μ x)ᴴ * thooftTransition N n μ x = 1 := mul_eq_one_comm.mp hR
  calc (thooftTransition N n μ x)ᴴ
      = (thooftTransition N n μ x)ᴴ *
          (thooftTransition N n μ x * thooftTransitionInv N n μ x) := by
          rw [thooftTransition_mul_inv, Matrix.mul_one]
    _ = ((thooftTransition N n μ x)ᴴ * thooftTransition N n μ x) *
          thooftTransitionInv N n μ x := by rw [Matrix.mul_assoc]
    _ = thooftTransitionInv N n μ x := by rw [hL, Matrix.one_mul]

lemma clutchingMap4D_comm_thooftInv {N : ℕ} (hN : 3 ≤ N) (n : THooftFluxTensor)
    (k : ℤ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    thooftTransitionInv N n μ x * clutchingMap4D N (by omega) k x =
      clutchingMap4D N (by omega) k x * thooftTransitionInv N n μ x := by
  have hmul := thooftTransition_mul_inv N n μ x
  have hL : thooftTransitionInv N n μ x * thooftTransition N n μ x = 1 := mul_eq_one_comm.mp hmul
  have hcomm : thooftTransition N n μ x * clutchingMap4D N (by omega) k x =
      clutchingMap4D N (by omega) k x * thooftTransition N n μ x :=
    embedSU2InSUN_comm_thooft hN n μ x (periodicHedgehog k (Fin.tail x))
  calc thooftTransitionInv N n μ x * clutchingMap4D N (by omega) k x
      = thooftTransitionInv N n μ x * (clutchingMap4D N (by omega) k x *
          (thooftTransition N n μ x * thooftTransitionInv N n μ x)) := by
          rw [hmul, Matrix.mul_one]
    _ = thooftTransitionInv N n μ x * ((clutchingMap4D N (by omega) k x *
          thooftTransition N n μ x) * thooftTransitionInv N n μ x) := by
          simp only [Matrix.mul_assoc]
    _ = (thooftTransitionInv N n μ x * thooftTransition N n μ x) *
          clutchingMap4D N (by omega) k x * thooftTransitionInv N n μ x := by
          rw [← hcomm]; simp only [Matrix.mul_assoc]
    _ = clutchingMap4D N (by omega) k x * thooftTransitionInv N n μ x := by
          rw [hL, Matrix.one_mul]

lemma clutchingMap4D_comm_constA {N : ℕ} (hN : 3 ≤ N) (n : THooftFluxTensor)
    (k : ℤ) (ν : Fin 4) (x : Fin 4 → ℝ) :
    (constTHooftConnection (by omega) n).A ν x * clutchingMap4D N (by omega) k x =
      clutchingMap4D N (by omega) k x * (constTHooftConnection (by omega) n).A ν x := by
  dsimp only [constTHooftConnection, thooftPotential, clutchingMap4D]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
  congr 2; ext i j
  simp only [fundCocharacter, Matrix.diagonal_mul, Matrix.mul_diagonal, embedSU2InSUN]
  by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
  · simp only [dif_pos hi, dif_pos hj, fundCocharacterDiag_eq_one_of_lt_two hN hi,
      fundCocharacterDiag_eq_one_of_lt_two hN hj]; ring
  · simp [hi, hj]
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hi, hij]
  · simp only [dif_neg hi, dif_neg hj]
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij]

lemma partialDeriv4_thooftTransition_eq {N : ℕ} (n : THooftFluxTensor)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv4 (thooftTransition N n μ) ν x =
      ((π * I / (N : ℂ) * (n.val μ ν : ℂ)) • fundCocharacter N) * thooftTransition N n μ x := by
  rw [partialDeriv4_eq_coordDeriv ((contDiff_thooftTransition N n μ).differentiable (by norm_num) x) ν]
  ext i j
  simp only [thooftTransition_eq_diagonal, Matrix.mul_diagonal, fundCocharacter,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, coordDeriv]
    have hdiag : (fun t : ℝ => thooftTransition N n μ (Function.update x ν (x ν + t)) i i) =
        fun t : ℝ => Complex.exp ((π * I / (N : ℂ) *
          ((∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ)) + (n.val μ ν : ℂ) * (t : ℂ))) *
          (fundCocharacterDiag N i : ℂ)) := by
      funext t; rw [thooftTransition_eq_diagonal, Matrix.diagonal_apply_eq]
      congr 2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ν),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ ν)]
      have hrest : ∑ ρ ∈ Finset.univ.erase ν, (n.val μ ρ : ℂ) *
          ((Function.update x ν (x ν + t) ρ : ℝ) : ℂ) =
          ∑ ρ ∈ Finset.univ.erase ν, (n.val μ ρ : ℂ) * (x ρ : ℂ) :=
        Finset.sum_congr rfl fun ρ hρ => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hρ)]
      rw [hrest, Function.update_self]; push_cast; ring
    rw [hdiag]
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ =>
        (π * I / (N : ℂ) * ((∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ)) +
          (n.val μ ν : ℂ) * (t : ℂ))) * (fundCocharacterDiag N i : ℂ))
        ((π * I / (N : ℂ) * (n.val μ ν : ℂ)) * (fundCocharacterDiag N i : ℂ)) 0 :=
      ((((hof.const_mul (n.val μ ν : ℂ)).const_add _).const_mul _).mul_const _).congr_deriv
        (by ring)
    rw [h1.cexp.deriv]; simp [mul_assoc, mul_left_comm, mul_comm]
  · simp only [Matrix.diagonal_apply_ne _ hij, coordDeriv]
    have hz : (fun t : ℝ => thooftTransition N n μ (Function.update x ν (x ν + t)) i j) =
        fun _ => 0 := by
      funext t; rw [thooftTransition_eq_diagonal, Matrix.diagonal_apply_ne _ hij]
    rw [hz, deriv_const]; simp

lemma clutchingMap4D_comm_dThooft {N : ℕ} (hN : 3 ≤ N) (n : THooftFluxTensor)
    (k : ℤ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv4 (thooftTransition N n μ) ν x * clutchingMap4D N (by omega) k x =
      clutchingMap4D N (by omega) k x * partialDeriv4 (thooftTransition N n μ) ν x := by
  have hcommΩ : thooftTransition N n μ x * clutchingMap4D N (by omega) k x =
      clutchingMap4D N (by omega) k x * thooftTransition N n μ x :=
    embedSU2InSUN_comm_thooft hN n μ x (periodicHedgehog k (Fin.tail x))
  have hfc : fundCocharacter N * clutchingMap4D N (by omega) k x =
      clutchingMap4D N (by omega) k x * fundCocharacter N := by
    ext i j
    simp only [fundCocharacter, Matrix.diagonal_mul, Matrix.mul_diagonal, clutchingMap4D,
      embedSU2InSUN]
    by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
    · simp only [dif_pos hi, dif_pos hj, fundCocharacterDiag_eq_one_of_lt_two hN hi,
        fundCocharacterDiag_eq_one_of_lt_two hN hj]; ring
    · simp [hi, hj]
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp [hi, hij]
    · simp only [dif_neg hi, dif_neg hj]
      by_cases hij : i = j
      · subst hij; simp [mul_comm]
      · simp [hij]
  rw [partialDeriv4_thooftTransition_eq, Matrix.mul_assoc, hcommΩ, ← Matrix.mul_assoc,
    Matrix.smul_mul, hfc, ← Matrix.mul_smul, Matrix.mul_assoc, Matrix.smul_mul]

lemma mcRight_clutching_comm_thooft {N : ℕ} (hN : 3 ≤ N) (n : THooftFluxTensor)
    (k : ℤ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    thooftTransition N n μ x *
      (partialDeriv4 (clutchingMap4D N (by omega) k) ν x * (clutchingMap4D N (by omega) k x)ᴴ) =
    (partialDeriv4 (clutchingMap4D N (by omega) k) ν x * (clutchingMap4D N (by omega) k x)ᴴ) *
      thooftTransition N n μ x := by
  refine Fin.cases ?_ (fun j => ?_) ν
  · rw [partialDeriv4_clutchingMap4D_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
  · rw [partialDeriv4_clutchingMap4D_succ, show (clutchingMap4D N (by omega) k x)ᴴ =
        embedSU2InSUN N (by omega) (periodicHedgehog k (Fin.tail x))ᴴ
      from embedSU2InSUN_conjTranspose (by omega) _, embedMat2Zero_mul_embedSU2,
      embedMat2Zero_comm_thooft hN n μ x]

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
