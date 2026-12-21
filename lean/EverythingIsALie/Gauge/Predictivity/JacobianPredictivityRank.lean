/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Normed.Module.FiniteDimension
import EverythingIsALie.Gauge.Predictivity.GrimusLavouraSeesawUV

/-!
# Unbiased Jacobian-Rank Predictivity via Mathlib `Matrix.rank`

Formalizes Jacobian-rank predictivity directly from Fréchet derivatives (`HasFDerivAt`)
and Mathlib's `Matrix.rank`:
1. **Unbiased Sector Prediction Count (`jacobianPredCount`):** `#obs - Matrix.rank J` over any field `K` (`ℚ`/`ℝ`),
   with zero-column invariance (`jacobianPredCount_append_zero_cols`), block-diagonal additivity
   (`jacobianPredCount_blockDiag_add`), zero-row upper bounds, and invertible-minor lower bounds.
2. **Chart & Generic Baseline:** `a1Chart_phase_fixing_det_eq_four` (`det = 4`), generic Majorana (`rank = 9`, `predCount = 0`).
3. **Algebraic Witness (`gjlObsMap_hasFDerivAt`, `gjlNuJacobian_rank_eq_five`):** `rank = 5`, neutrino prediction count `+4`.
4. **Exact Data-Compatible `massA1` Pre-Image & Open-Stratum Constant Rank:**
   Strictly `U(1)_L³`-invariant `invObsChart9` (`gjlInvObsMap`), constant `Matrix.rank = 5` (`+4`) across the
   open nondegenerate `A₁` stratum (`gjlNuJacobianAt_rank_eq_five`), and direct Fréchet derivative at the exact
   GJL pre-image `gjlMassA1Preimage` of NuFIT 6.0 IC24 / IC19 / NuFIT 5.3 + DESI `massA1`
   (`gjlObsMap_massA1_hasFDerivAt_and_rank_five`). Unobservable seesaw-scale scalar VEVs/quartics
   are excluded; **neutrino-only `+4`** is the sole headline.
-/

open scoped _root_.Topology
namespace EverythingIsALie.Gauge.Predictivity
open EverythingIsALie.Gauge.RG
open Matrix Filter EverythingIsALie.Data

/-! ### 1. Unbiased Sector Jacobian Predictivity API (`Matrix.rank` over any field `K`) -/

noncomputable def jacobianPredCount {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : Matrix ι κ K) : ℤ := (Fintype.card ι : ℤ) - (Matrix.rank J : ℤ)

theorem matrix_rank_reindex {K : Type*} [Field K] {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂]
    (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) (J : Matrix ι₁ κ₁ K) : Matrix.rank (Matrix.reindex e₁ e₂ J) = Matrix.rank J := by
  let P : Matrix ι₂ ι₁ K := Matrix.of fun i a => if a = e₁.symm i then 1 else 0; let Q : Matrix κ₁ κ₂ K := Matrix.of fun b j => if b = e₂.symm j then 1 else 0
  let P' : Matrix ι₁ ι₂ K := Matrix.of fun a i => if i = e₁ a then 1 else 0; let Q' : Matrix κ₂ κ₁ K := Matrix.of fun j b => if j = e₂ b then 1 else 0
  have h1 : Matrix.reindex e₁ e₂ J = P * J * Q := by ext i j; simp [P, Q, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have h2 : J = P' * Matrix.reindex e₁ e₂ J * Q' := by ext a b; simp [P', Q', Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact le_antisymm (by rw [h1]; exact le_trans (Matrix.rank_mul_le_left _ Q) (Matrix.rank_mul_le_right P J))
    (calc J.rank = (P' * Matrix.reindex e₁ e₂ J * Q').rank := by rw [← h2]
      _ ≤ (P' * Matrix.reindex e₁ e₂ J).rank := Matrix.rank_mul_le_left _ Q'
      _ ≤ (Matrix.reindex e₁ e₂ J).rank := Matrix.rank_mul_le_right P' _)

/-- Appending `k` zero columns leaves `Matrix.rank` and `jacobianPredCount` invariant. -/
theorem jacobianPredCount_append_zero_cols {K : Type*} [Field K] {ι : Type*} [Fintype ι] {n k : ℕ}
    (J : Matrix ι (Fin n) K) (J' : Matrix ι (Fin (n + k)) K)
    (hLeft : ∀ i (j : Fin n), J' i (Fin.castAdd k j) = J i j) (hZero : ∀ i (j : Fin k), J' i (Fin.natAdd n j) = 0) :
    Matrix.rank J' = Matrix.rank J ∧ jacobianPredCount J' = jacobianPredCount J := by
  let P : Matrix (Fin n) (Fin (n + k)) K := Matrix.of fun a b => if b = Fin.castAdd k a then 1 else 0; let Q : Matrix (Fin (n + k)) (Fin n) K := Matrix.of fun a b => if a = Fin.castAdd k b then 1 else 0
  have h1 : J' = J * P := by
    ext i b; simp only [P, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    by_cases hb : b.1 < n
    · rw [show b = Fin.castAdd k ⟨b.1, hb⟩ from Fin.ext rfl, hLeft, Finset.sum_eq_single ⟨b.1, hb⟩ (fun a _ hne => if_neg fun h => hne (Fin.castAdd_injective n k h).symm) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · rw [show b = Fin.natAdd n ⟨b.1 - n, by omega⟩ from Fin.ext (by dsimp; omega), hZero, Finset.sum_eq_zero]; exact fun a _ => if_neg fun h => by have := congrArg Fin.val h; dsimp at this; omega
  have h2 : J = J' * Q := by ext i b; simp [Q, Matrix.mul_apply, hLeft]
  have hRk : Matrix.rank J' = Matrix.rank J := le_antisymm (by rw [h1]; exact Matrix.rank_mul_le_left J P)
    (calc J.rank = (J' * Q).rank := by rw [← h2]
      _ ≤ J'.rank := Matrix.rank_mul_le_left J' Q)
  exact ⟨hRk, by unfold jacobianPredCount; rw [hRk]⟩

/-- Block-diagonal Jacobians `fromBlocks J₁ 0 0 J₂` preserve additivity of `Matrix.rank` and `jacobianPredCount`. -/
theorem jacobianPredCount_blockDiag_add {K : Type*} [Field K] {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] (J₁ : Matrix ι₁ κ₁ K) (J₂ : Matrix ι₂ κ₂ K) :
    Matrix.rank (Matrix.fromBlocks J₁ 0 0 J₂) = Matrix.rank J₁ + Matrix.rank J₂ ∧
    jacobianPredCount (Matrix.fromBlocks J₁ 0 0 J₂) = jacobianPredCount J₁ + jacobianPredCount J₂ := by
  let B := Matrix.fromBlocks J₁ 0 0 J₂
  have hApp : ∀ x : κ₁ ⊕ κ₂ → K, B *ᵥ x = Sum.elim (J₁ *ᵥ (x ∘ Sum.inl)) (J₂ *ᵥ (x ∘ Sum.inr)) := fun x => by
    ext (i | i) <;> simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  let eProd : LinearMap.range B.mulVecLin ≃ₗ[K] LinearMap.range J₁.mulVecLin × LinearMap.range J₂.mulVecLin :=
    { toFun := fun y =>
        (⟨y.1 ∘ Sum.inl, by obtain ⟨x, hx⟩ := y.2; exact ⟨x ∘ Sum.inl, funext fun i => by simpa [Matrix.mulVecLin_apply, hApp] using congrFun hx (Sum.inl i)⟩⟩,
         ⟨y.1 ∘ Sum.inr, by obtain ⟨x, hx⟩ := y.2; exact ⟨x ∘ Sum.inr, funext fun i => by simpa [Matrix.mulVecLin_apply, hApp] using congrFun hx (Sum.inr i)⟩⟩)
      map_add' := fun _ _ => by ext <;> rfl, map_smul' := fun _ _ => by ext <;> rfl,
      invFun := fun p => ⟨Sum.elim p.1.1 p.2.1, by
        obtain ⟨x₁, hx₁⟩ := p.1.2; obtain ⟨x₂, hx₂⟩ := p.2.2; refine ⟨Sum.elim x₁ x₂, ?_⟩
        ext (i | i) <;> [simpa [Matrix.mulVecLin_apply, hApp] using congrFun hx₁ i; simpa [Matrix.mulVecLin_apply, hApp] using congrFun hx₂ i]⟩,
      left_inv := fun y => by ext (i | i) <;> rfl, right_inv := fun p => by ext i <;> rfl }
  have hRk : Matrix.rank B = Matrix.rank J₁ + Matrix.rank J₂ := by unfold Matrix.rank; rw [eProd.finrank_eq, Module.finrank_prod]
  exact ⟨hRk, by unfold jacobianPredCount; rw [hRk, Fintype.card_sum]; omega⟩

theorem jacobianPredCount_ge_of_zero_rows {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (J : Matrix ι κ K) (S : Finset ι) (hZero : ∀ i ∈ S, ∀ j, J i j = 0) :
    Matrix.rank J ≤ Fintype.card ι - S.card ∧ (S.card : ℤ) ≤ jacobianPredCount J := by
  let A : Matrix ι {i : ι // i ∉ S} K := Matrix.of fun i a => if i = a.1 then 1 else 0; let B : Matrix {i : ι // i ∉ S} κ K := Matrix.of fun a j => J a.1 j
  have hFac : J = A * B := by
    ext i j; simp only [A, B, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    by_cases hi : i ∈ S
    · rw [hZero i hi j, Finset.sum_eq_zero]; exact fun a _ => if_neg fun (h : i = a.1) => a.2 (h ▸ hi)
    · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun a _ hne => if_neg fun h => hne (Subtype.ext h.symm)) (fun h => absurd (Finset.mem_univ _) h)]; simp
  have hRk : Matrix.rank J ≤ Fintype.card ι - S.card := by
    rw [hFac]; calc (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
      _ ≤ Fintype.card {i : ι // i ∉ S} := Matrix.rank_le_card_width A
      _ = Fintype.card ι - S.card := by rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hSle : S.card ≤ Fintype.card ι := S.card_le_univ; exact ⟨hRk, by unfold jacobianPredCount; omega⟩

theorem rank_ge_of_submatrix_det_ne_zero {K : Type*} [Field K] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {r : ℕ}
    (J : Matrix ι κ K) (rowIdx : Fin r → ι) (colIdx : Fin r → κ) (hDet : (J.submatrix rowIdx colIdx).det ≠ 0) : r ≤ Matrix.rank J := by
  let P : Matrix (Fin r) ι K := Matrix.of fun a i => if i = rowIdx a then 1 else 0; let Q : Matrix κ (Fin r) K := Matrix.of fun j b => if j = colIdx b then 1 else 0
  have hSub : J.submatrix rowIdx colIdx = P * J * Q := by ext a b; simp [P, Q, Matrix.mul_apply, Matrix.submatrix_apply]
  have h1 : (J.submatrix rowIdx colIdx * (J.submatrix rowIdx colIdx)⁻¹).rank = r := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDet), Matrix.rank_one]; simp
  calc r = (J.submatrix rowIdx colIdx * (J.submatrix rowIdx colIdx)⁻¹).rank := h1.symm
    _ ≤ (J.submatrix rowIdx colIdx).rank := Matrix.rank_mul_le_left _ _
    _ = (P * J * Q).rank := by rw [hSub]
    _ ≤ (P * J).rank := Matrix.rank_mul_le_left _ Q
    _ ≤ J.rank := Matrix.rank_mul_le_right P J

/-! ### 2. Continuous Linear Map Bridge & Phase-Fixed Local Chart `obsChart9` -/

noncomputable def matrixRealCLM {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := LinearMap.toContinuousLinearMap J.mulVecLin
noncomputable def matrixRatCLM {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℚ) : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := LinearMap.toContinuousLinearMap ((J.map ((↑) : ℚ → ℝ)).mulVecLin)
noncomputable def clmMatrix {m n : ℕ} (L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => L (Pi.single j 1) i
private lemma matrixRatCLM_apply {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℚ) (v : Fin n → ℝ) (i : Fin m) : matrixRatCLM J v i = ∑ j : Fin n, (J i j : ℝ) * v j := by simp [matrixRatCLM, Matrix.mulVec, dotProduct]
private lemma matrixRealCLM_clmMatrix {m n : ℕ} (L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) : matrixRealCLM (clmMatrix L) = L := by
  ext v i; have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  conv_rhs => rw [hv]
  simp [matrixRealCLM, clmMatrix, Matrix.mulVec, dotProduct, map_sum, map_smul, mul_comm]
private lemma clmMatrix_apply_eq_deriv {m n : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)} {L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)} {p : Fin n → ℝ}
    (hf : HasFDerivAt f L p) (i : Fin m) (j : Fin n) {c : ℝ} (hd : HasDerivAt (fun t : ℝ => f (p + t • (Pi.single j (1 : ℝ) : Fin n → ℝ)) i) c 0) : clmMatrix L i j = c := by
  let e : Fin n → ℝ := Pi.single j (1 : ℝ)
  have hLine : HasDerivAt (fun t : ℝ => p + t • e) e (0 : ℝ) := by simpa [e] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have hfi : HasFDerivAt (fun q => f q i) ((ContinuousLinearMap.proj (R := ℝ) i).comp L) (p + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]; simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp p hf
  have hComp : HasDerivAt (fun t : ℝ => f (p + t • e) i) (L e i) (0 : ℝ) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using hfi.comp_hasDerivAt (0 : ℝ) hLine
  exact hComp.unique hd
private lemma hasFDerivAt_matrixRatCLM {m n : ℕ} {F : (Fin n → ℝ) → (Fin m → ℝ)} {J : Matrix (Fin m) (Fin n) ℚ} {p₀ : Fin n → ℝ}
    (hCoord : ∀ i : Fin m, HasFDerivAt (fun p => F p i) (∑ j : Fin n, ((J i j : ℝ)) • ContinuousLinearMap.proj (R := ℝ) j) p₀) : HasFDerivAt F (matrixRatCLM J) p₀ := by
  rw [show matrixRatCLM J = ContinuousLinearMap.pi fun i : Fin m => ∑ j : Fin n, ((J i j : ℝ)) • ContinuousLinearMap.proj (R := ℝ) j from by ext v i; simp [matrixRatCLM_apply, smul_eq_mul]]
  exact hasFDerivAt_pi.mpr hCoord
private lemma hasFDerivAt_eq_deriv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {L₁ L₂ : (Fin n → ℝ) →L[ℝ] ℝ} {p₀ : Fin n → ℝ}
    (hf : HasFDerivAt f L₁ p₀) (hL : ∀ v, L₁ v = L₂ v) : HasFDerivAt f L₂ p₀ := by rwa [← ContinuousLinearMap.ext hL]
private lemma fderiv_div {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {f' g' : (Fin n → ℝ) →L[ℝ] ℝ} {p₀ : Fin n → ℝ} (hf : HasFDerivAt f f' p₀) (hg : HasFDerivAt g g' p₀) (hg0 : g p₀ ≠ 0) :
    HasFDerivAt (fun p => f p / g p) (f p₀ • (-(g p₀ ^ 2)⁻¹ • g') + (g p₀)⁻¹ • f') p₀ := by
  have hinv : HasFDerivAt (fun p => (g p)⁻¹) (-(g p₀ ^ 2)⁻¹ • g') p₀ := by simpa only [Function.comp_def] using (hasDerivAt_inv hg0).comp_hasFDerivAt p₀ hg
  exact (hf.mul hinv).congr_of_eventuallyEq (Eventually.of_forall fun p => div_eq_mul_inv (f p) (g p))
private lemma diff_div {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hg0 : g p ≠ 0) :
    DifferentiableAt ℝ (fun q => f q / g q) p := (fderiv_div hf.hasFDerivAt hg.hasFDerivAt hg0).differentiableAt
private lemma det_fin5_blockLower (M : Matrix (Fin 5) (Fin 5) ℝ) (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h04 : M 0 4 = 0)
    (h12 : M 1 2 = 0) (h13 : M 1 3 = 0) (h14 : M 1 4 = 0) (h23 : M 2 3 = 0) (h24 : M 2 4 = 0) :
    M.det = M 0 0 * M 1 1 * M 2 2 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) := by
  have hs24 : (2 : Fin 4).succ = (3 : Fin 5) := (by decide); have hs34 : (3 : Fin 4).succ = (4 : Fin 5) := (by decide); have hs23 : (2 : Fin 3).succ = (3 : Fin 4) := (by decide)
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]; simp only [h01, h02, h03, h04, zero_mul, mul_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]; simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove_zero, hs24, hs34, h12, h13, h14, zero_mul, mul_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_three]; simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove_zero, hs24, hs34, hs23, h23, h24, zero_mul, mul_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
  rw [Matrix.det_fin_two]; simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs24, hs34, hs23]; ring

def a1ChartPhaseMatrix : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 1; 0, 2, 0; 0, 0, 2]
theorem a1Chart_phase_fixing_det_eq_four :
    a1ChartPhaseMatrix.det = 4 ∧ a1ChartPhaseMatrix.det ≠ 0 ∧ (∀ φ : Fin 3 → ℚ, a1ChartPhaseMatrix *ᵥ φ = 0 → φ = 0) ∧ (massA1 0 2 ≠ 0 ∧ massA1 1 1 ≠ 0 ∧ massA1 2 2 ≠ 0) := by
  have hDet : a1ChartPhaseMatrix.det = 4 := by rw [Matrix.det_fin_three]; simp [a1ChartPhaseMatrix]; norm_num
  have hDetNe : a1ChartPhaseMatrix.det ≠ 0 := by rw [hDet]; norm_num
  have hKer : ∀ φ : Fin 3 → ℚ, a1ChartPhaseMatrix *ᵥ φ = 0 → φ = 0 := fun φ hM => by
    have hInv := Matrix.nonsing_inv_mul a1ChartPhaseMatrix (isUnit_iff_ne_zero.mpr hDetNe)
    calc φ = 1 *ᵥ φ := (Matrix.one_mulVec φ).symm
      _ = (a1ChartPhaseMatrix⁻¹ * a1ChartPhaseMatrix) *ᵥ φ := by rw [hInv]
      _ = a1ChartPhaseMatrix⁻¹ *ᵥ (a1ChartPhaseMatrix *ᵥ φ) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hM, Matrix.mulVec_zero]
  have hU := stdPMNS_explicit (c12A1 : ℝ) (s12A1 : ℝ) (c23A1 : ℝ) (s23A1 : ℝ) (c13A1 : ℝ) (s13A1 : ℝ) (cosDeltaA1 : ℝ) (sinDeltaA1 : ℝ)
  have hEnt : ∀ i j : Fin 3, massA1 i j = pmnsA1 i 0 * (r1A1 * (m3A1 : ℂ)) * pmnsA1 j 0 + pmnsA1 i 1 * (r2A1 * (m3A1 : ℂ)) * pmnsA1 j 1 + pmnsA1 i 2 * (m3A1 : ℂ) * pmnsA1 j 2 :=
    fun i j => by simp [massA1, diagA1, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨hDet, hDetNe, hKer, ?_, ?_, ?_⟩
  all_goals
    intro h; have hre := congrArg Complex.re h; rw [hEnt] at hre; unfold pmnsA1 at hre; rw [hU] at hre
    simp [r1A1, r2A1, r1A1Re, r1A1Im, r2A1Re, r2A1Im, m3A1, c12A1, s12A1, c23A1, s23A1, c13A1, s13A1, cosDeltaA1, sinDeltaA1] at hre; norm_num at hre

def obsChart9 (M : Matrix (Fin 3) (Fin 3) ℂ) : Fin 9 → ℝ
  | ⟨0, _⟩ => (M 0 0).re | ⟨1, _⟩ => (M 0 0).im | ⟨2, _⟩ => (M 0 1).re | ⟨3, _⟩ => (M 0 1).im
  | ⟨4, _⟩ => (M 0 2).re | ⟨5, _⟩ => (M 1 1).re | ⟨6, _⟩ => (M 1 2).re | ⟨7, _⟩ => (M 1 2).im | ⟨8, _⟩ => (M 2 2).re
noncomputable def genericMajoranaMatrix (p : Fin 9 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(p 0 : ℂ) + (p 1 : ℂ) * Complex.I, (p 2 : ℂ) + (p 3 : ℂ) * Complex.I, (p 4 : ℂ);
     (p 2 : ℂ) + (p 3 : ℂ) * Complex.I, (p 5 : ℂ), (p 6 : ℂ) + (p 7 : ℂ) * Complex.I; (p 4 : ℂ), (p 6 : ℂ) + (p 7 : ℂ) * Complex.I, (p 8 : ℂ)]
noncomputable def genericMajoranaObsMap (p : Fin 9 → ℝ) : Fin 9 → ℝ := obsChart9 (genericMajoranaMatrix p)

theorem genericMajorana_jacobian_rank_eq_nine :
    (∀ p, (genericMajoranaMatrix p).transpose = genericMajoranaMatrix p) ∧ (∀ p, genericMajoranaObsMap p = p) ∧
    (∀ p, HasFDerivAt genericMajoranaObsMap (matrixRatCLM (1 : Matrix (Fin 9) (Fin 9) ℚ)) p) ∧
    (∀ p, fderiv ℝ genericMajoranaObsMap p = matrixRatCLM (1 : Matrix (Fin 9) (Fin 9) ℚ)) ∧
    Matrix.rank (1 : Matrix (Fin 9) (Fin 9) ℚ) = 9 ∧ jacobianPredCount (1 : Matrix (Fin 9) (Fin 9) ℚ) = 0 := by
  have hId : ∀ p, genericMajoranaObsMap p = p := fun p => by ext i; fin_cases i <;> simp [genericMajoranaObsMap, obsChart9, genericMajoranaMatrix]
  have hFD : ∀ p, HasFDerivAt genericMajoranaObsMap (matrixRatCLM (1 : Matrix (Fin 9) (Fin 9) ℚ)) p := fun p => by
    rw [show genericMajoranaObsMap = id from funext hId, show matrixRatCLM (1 : Matrix (Fin 9) (Fin 9) ℚ) =
      ContinuousLinearMap.id ℝ (Fin 9 → ℝ) from by ext v i; simp [matrixRatCLM_apply, Matrix.one_apply, apply_ite]]
    exact hasFDerivAt_id p
  have hRk : Matrix.rank (1 : Matrix (Fin 9) (Fin 9) ℚ) = 9 := by rw [Matrix.rank_one]; simp
  exact ⟨fun p => by ext i j; fin_cases i <;> fin_cases j <;> simp [genericMajoranaMatrix], hId, hFD, fun p => (hFD p).fderiv, hRk, by unfold jacobianPredCount; rw [hRk]; norm_num⟩

/-! ### 3. `k = 1` Complex-Singlet GJL Seesaw Map & Algebraic Point Check (`gjlWitness`) -/

noncomputable def gjlDiracD (p : Fin 11 → ℝ) : Fin 3 → ℂ := ![(p 0 : ℂ), (p 1 : ℂ), (p 2 : ℂ)]
noncomputable def gjlMajoranaMR (p : Fin 11 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let z : ℂ := (p 4 : ℂ) * ((Real.cos (p 7) : ℂ) + (Real.sin (p 7) : ℂ) * Complex.I)
  !![(p 3 : ℂ), z, (p 5 : ℂ); z, (p 6 : ℂ), 0; (p 5 : ℂ), 0, 0]
noncomputable def gjlObsMap (p : Fin 11 → ℝ) : Fin 9 → ℝ := obsChart9 (gjlSeesawMass (gjlDiracD p) (gjlMajoranaMR p))
noncomputable def gjlObsFormula (p : Fin 11 → ℝ) : Fin 9 → ℝ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => -(p 0 * p 2 / p 5) | ⟨5, _⟩ => -(p 1 ^ 2 / p 6)
  | ⟨6, _⟩ => p 1 * p 2 * p 4 * Real.cos (p 7) / (p 5 * p 6) | ⟨7, _⟩ => p 1 * p 2 * p 4 * Real.sin (p 7) / (p 5 * p 6)
  | ⟨8, _⟩ => p 2 ^ 2 * (p 3 * p 6 - p 4 ^ 2 * (Real.cos (p 7) ^ 2 - Real.sin (p 7) ^ 2)) / (p 5 ^ 2 * p 6)
noncomputable def gjlWitness : Fin 11 → ℝ := ![1, 1, 1, 1, 1, 1, 1, Real.pi / 2, 3, 1, 2]
def gjlNu8Jacobian : Matrix (Fin 9) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, -1, 0, 0, 1, 0, 0; 0, -2, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, -1; 0, 1, 1, 0, 1, -1, -1, 0; 0, 0, 4, 1, 2, -4, -1, 0]
def gjlNuJacobian : Matrix (Fin 9) (Fin 11) ℚ := Matrix.of fun i j => if h : j.1 < 8 then gjlNu8Jacobian i ⟨j.1, h⟩ else 0

private lemma gjlSeesawMass_entries (p : Fin 11 → ℝ) (hd0 : p 0 ≠ 0) (hd1 : p 1 ≠ 0) (hd2 : p 2 ≠ 0) (h02 : p 5 ≠ 0) (h11 : p 6 ≠ 0) :
    let M := gjlSeesawMass (gjlDiracD p) (gjlMajoranaMR p)
    let e : ℂ := (Real.cos (p 7) : ℂ) + (Real.sin (p 7) : ℂ) * Complex.I
    M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = -((p 0 : ℂ) * (p 2 : ℂ) / (p 5 : ℂ)) ∧ M 1 1 = -((p 1 : ℂ) ^ 2 / (p 6 : ℂ)) ∧
    M 1 2 = (p 1 : ℂ) * (p 2 : ℂ) * ((p 4 : ℂ) * e) / ((p 5 : ℂ) * (p 6 : ℂ)) ∧
    M 2 2 = (p 2 : ℂ) ^ 2 * ((p 3 : ℂ) * (p 6 : ℂ) - ((p 4 : ℂ) * e) ^ 2) / ((p 5 : ℂ) ^ 2 * (p 6 : ℂ)) := by
  have hConv := gjl_seesaw_converse_A1 (gjlDiracD p) (fun i => by fin_cases i <;> simp [gjlDiracD, hd0, hd1, hd2]) (gjlMajoranaMR p)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [gjlMajoranaMR]) (by simp [gjlMajoranaMR]) (by simp [gjlMajoranaMR]) (by simp [gjlMajoranaMR, h02]) (by simp [gjlMajoranaMR, h11])
  have hDetF : (gjlMajoranaMR p).det = -((p 5 : ℂ) ^ 2) * (p 6 : ℂ) := by simpa [gjlMajoranaMR] using hConv.1
  have hInv : ∀ i j, (gjlMajoranaMR p)⁻¹ i j = (gjlMajoranaMR p).det⁻¹ * (gjlMajoranaMR p).adjugate i j := fun i j => by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  have h5c : (p 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h02; have h6c : (p 6 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h11
  refine ⟨hConv.2.2.2.2.1, hConv.2.2.2.2.2.1, by simpa [gjlDiracD, gjlMajoranaMR] using hConv.2.2.2.2.2.2.1, ?_, by simpa [gjlDiracD, gjlMajoranaMR] using hConv.2.2.2.2.2.2.2.2, ?_⟩
  · have hA : (gjlMajoranaMR p).adjugate 1 1 = -((p 5 : ℂ) ^ 2) := by rw [Matrix.adjugate_apply, Matrix.det_fin_three]; simp [Matrix.updateRow_apply, gjlMajoranaMR]; ring
    rw [show gjlSeesawMass (gjlDiracD p) (gjlMajoranaMR p) 1 1 = -(gjlDiracD p 1 * (gjlMajoranaMR p)⁻¹ 1 1 * gjlDiracD p 1) by simp [gjlSeesawMass, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal],
      hInv, hA, hDetF, show gjlDiracD p 1 = (p 1 : ℂ) by simp [gjlDiracD]]; field_simp [h5c, h6c]
  · have hA : (gjlMajoranaMR p).adjugate 2 2 = (p 3 : ℂ) * (p 6 : ℂ) - ((p 4 : ℂ) * ((Real.cos (p 7) : ℂ) + (Real.sin (p 7) : ℂ) * Complex.I)) ^ 2 := by rw [Matrix.adjugate_apply, Matrix.det_fin_three]; simp [Matrix.updateRow_apply, gjlMajoranaMR]; ring
    rw [show gjlSeesawMass (gjlDiracD p) (gjlMajoranaMR p) 2 2 = -(gjlDiracD p 2 * (gjlMajoranaMR p)⁻¹ 2 2 * gjlDiracD p 2) by simp [gjlSeesawMass, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal],
      hInv, hA, hDetF, show gjlDiracD p 2 = (p 2 : ℂ) by simp [gjlDiracD]]; field_simp [h5c, h6c]

theorem gjlObsMap_eq_formula (p : Fin 11 → ℝ) (hd0 : p 0 ≠ 0) (hd1 : p 1 ≠ 0) (hd2 : p 2 ≠ 0) (h02 : p 5 ≠ 0) (h11 : p 6 ≠ 0) : gjlObsMap p = gjlObsFormula p := by
  have ⟨h00, h01, hM02, hM11, hM12, hM22⟩ := gjlSeesawMass_entries p hd0 hd1 hd2 h02 h11
  set M := gjlSeesawMass (gjlDiracD p) (gjlMajoranaMR p)
  have hM12C : M 1 2 = (((p 1 * p 2 * p 4 * Real.cos (p 7) / (p 5 * p 6) : ℝ) : ℂ) + ((p 1 * p 2 * p 4 * Real.sin (p 7) / (p 5 * p 6) : ℝ) : ℂ) * Complex.I) := by rw [hM12]; simp only [Complex.ofReal_div, Complex.ofReal_mul]; ring
  ext i; fin_cases i
  all_goals try (simp [gjlObsMap, gjlObsFormula, obsChart9, M, h00, h01])
  · change (M 0 2).re = -(p 0 * p 2 / p 5); rw [hM02]; norm_cast
  · change (M 1 1).re = -(p 1 ^ 2 / p 6); rw [hM11]; norm_cast
  · change (M 1 2).re = p 1 * p 2 * p 4 * Real.cos (p 7) / (p 5 * p 6); rw [hM12C]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  · change (M 1 2).im = p 1 * p 2 * p 4 * Real.sin (p 7) / (p 5 * p 6); rw [hM12C]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  · change (M 2 2).re = p 2 ^ 2 * (p 3 * p 6 - p 4 ^ 2 * (Real.cos (p 7) ^ 2 - Real.sin (p 7) ^ 2)) / (p 5 ^ 2 * p 6)
    have hC : M 2 2 = (((p 2 ^ 2 * (p 3 * p 6 - p 4 ^ 2 * (Real.cos (p 7) ^ 2 - Real.sin (p 7) ^ 2)) / (p 5 ^ 2 * p 6) : ℝ) : ℂ) +
        ((-(p 2 ^ 2 * (p 4 ^ 2 * (2 * Real.cos (p 7) * Real.sin (p 7))) / (p 5 ^ 2 * p 6)) : ℝ) : ℂ) * Complex.I) := by
      rw [hM22]; simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
      linear_combination -(p 2 : ℂ) ^ 2 * (p 4 : ℂ) ^ 2 * (Real.sin (p 7) : ℂ) ^ 2 / ((p 5 : ℂ) ^ 2 * (p 6 : ℂ)) * Complex.I_sq
    rw [hC]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

theorem gjlObsMap_hasFDerivAt :
    HasFDerivAt gjlObsMap (matrixRatCLM gjlNuJacobian) gjlWitness ∧ fderiv ℝ gjlObsMap gjlWitness = matrixRatCLM gjlNuJacobian := by
  have hEv : gjlObsMap =ᶠ[𝓝 gjlWitness] gjlObsFormula := by
    have hOpen : ∀ j : Fin 11, gjlWitness j ≠ 0 → {p : Fin 11 → ℝ | p j ≠ 0} ∈ 𝓝 gjlWitness := fun j hj => (isOpen_ne.preimage (continuous_apply j)).mem_nhds hj
    filter_upwards [hOpen 0 (by simp [gjlWitness]), hOpen 1 (by simp [gjlWitness]), hOpen 2 (by simp [gjlWitness]), hOpen 5 (by simp [gjlWitness]), hOpen 6 (by simp [gjlWitness])] with p h0 h1 h2 h5 h6 using gjlObsMap_eq_formula p h0 h1 h2 h5 h6
  have hFDFormula : HasFDerivAt gjlObsFormula (matrixRatCLM gjlNuJacobian) gjlWitness := by
    apply hasFDerivAt_matrixRatCLM; intro i
    let hp (j : Fin 11) : HasFDerivAt (fun p : Fin 11 → ℝ => p j) (ContinuousLinearMap.proj (R := ℝ) j) gjlWitness := hasFDerivAt_apply j gjlWitness
    have hcos : HasFDerivAt (fun p : Fin 11 → ℝ => Real.cos (p 7)) ((-Real.sin (gjlWitness 7)) • ContinuousLinearMap.proj (R := ℝ) (7 : Fin 11)) gjlWitness := by simpa only [Function.comp_def] using (Real.hasDerivAt_cos (gjlWitness 7)).comp_hasFDerivAt gjlWitness (hp 7)
    have hsin : HasFDerivAt (fun p : Fin 11 → ℝ => Real.sin (p 7)) ((Real.cos (gjlWitness 7)) • ContinuousLinearMap.proj (R := ℝ) (7 : Fin 11)) gjlWitness := by simpa only [Function.comp_def] using (Real.hasDerivAt_sin (gjlWitness 7)).comp_hasFDerivAt gjlWitness (hp 7)
    fin_cases i
    all_goals try exact hasFDerivAt_eq_deriv (hasFDerivAt_const (0 : ℝ) gjlWitness) fun v => by simp [gjlNuJacobian, gjlNu8Jacobian, Fin.sum_univ_succ]
    · exact hasFDerivAt_eq_deriv (fderiv_div ((hp 0).mul (hp 2)) (hp 5) (by simp [gjlWitness])).neg fun v => by simp [gjlNuJacobian, gjlNu8Jacobian, gjlWitness, Fin.sum_univ_succ]; ring
    · exact hasFDerivAt_eq_deriv (fderiv_div ((hp 1).pow 2) (hp 6) (by simp [gjlWitness])).neg fun v => by simp [gjlNuJacobian, gjlNu8Jacobian, gjlWitness, Fin.sum_univ_succ]
    · exact hasFDerivAt_eq_deriv (fderiv_div ((((hp 1).mul (hp 2)).mul (hp 4)).mul hcos) ((hp 5).mul (hp 6)) (by simp [gjlWitness])) fun v => by simp [gjlNuJacobian, gjlNu8Jacobian, gjlWitness, Fin.sum_univ_succ, Real.cos_pi_div_two, Real.sin_pi_div_two]
    · exact hasFDerivAt_eq_deriv (fderiv_div ((((hp 1).mul (hp 2)).mul (hp 4)).mul hsin) ((hp 5).mul (hp 6)) (by simp [gjlWitness])) fun v => by simp [gjlNuJacobian, gjlNu8Jacobian, gjlWitness, Fin.sum_univ_succ, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    · exact hasFDerivAt_eq_deriv (fderiv_div (((hp 2).pow 2).mul (((hp 3).mul (hp 6)).sub (((hp 4).pow 2).mul ((hcos.pow 2).sub (hsin.pow 2))))) (((hp 5).pow 2).mul (hp 6)) (by simp [gjlWitness])) fun v => by simp [gjlNuJacobian, gjlNu8Jacobian, gjlWitness, Fin.sum_univ_succ, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hFD := hFDFormula.congr_of_eventuallyEq hEv; exact ⟨hFD, hFD.fderiv⟩

theorem gjlNuJacobian_rank_eq_five :
    Matrix.rank gjlNu8Jacobian = 5 ∧ Matrix.rank gjlNuJacobian = 5 ∧
    jacobianPredCount gjlNu8Jacobian = 4 ∧ jacobianPredCount gjlNuJacobian = 4 ∧ 0 < jacobianPredCount gjlNuJacobian := by
  have hApp := jacobianPredCount_append_zero_cols (k := 3) gjlNu8Jacobian gjlNuJacobian (fun i j => by simp [gjlNuJacobian, j.isLt]) (fun i j => by simp [gjlNuJacobian, Nat.not_lt.mpr (Nat.le_add_right 8 j.1)])
  have hUp : Matrix.rank gjlNu8Jacobian ≤ 5 := by
    simpa [show ({0, 1, 2, 3} : Finset (Fin 9)).card = 4 by decide] using (jacobianPredCount_ge_of_zero_rows gjlNu8Jacobian {0, 1, 2, 3} (fun i hi j => by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl | rfl | rfl <;> fin_cases j <;> decide)).1
  let rIdx : Fin 5 → Fin 9 := ![4, 5, 6, 7, 8]; let cIdx : Fin 5 → Fin 8 := ![0, 1, 7, 4, 3]
  let subM : Matrix (Fin 5) (Fin 5) ℚ := !![-1, 0, 0, 0, 0; 0, -2, 0, 0, 0; 0, 0, -1, 0, 0; 0, 1, 0, 1, 0; 0, 0, 0, 2, 1]
  have hDet : (gjlNu8Jacobian.submatrix rIdx cIdx).det = -2 := by
    rw [show gjlNu8Jacobian.submatrix rIdx cIdx = subM by ext i j; fin_cases i <;> fin_cases j <;> decide,
      Matrix.det_of_isLowerTriangular subM (fun i j hij => by have hlt : i < j := hij; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hlt (by decide))]; simp [subM, Fin.prod_univ_five]
  have hRk8 : Matrix.rank gjlNu8Jacobian = 5 := le_antisymm hUp (rank_ge_of_submatrix_det_ne_zero gjlNu8Jacobian rIdx cIdx (by rw [hDet]; norm_num))
  have hS8 : jacobianPredCount gjlNu8Jacobian = 4 := by unfold jacobianPredCount; rw [hRk8]; norm_num
  exact ⟨hRk8, hApp.1.trans hRk8, hS8, hApp.2.trans hS8, by rw [hApp.2, hS8]; norm_num⟩

/-! ### 4. Strictly `U(1)_L³`-Invariant Chart, Open-Stratum Constant Rank `5` & Exact `massA1` Pre-Image -/

def invObsChart9 (M : Matrix (Fin 3) (Fin 3) ℂ) : Fin 9 → ℝ
  | ⟨0, _⟩ => (M 0 0 * star (M 0 2) ^ 2 * M 2 2).re | ⟨1, _⟩ => (M 0 0 * star (M 0 2) ^ 2 * M 2 2).im
  | ⟨2, _⟩ => (M 0 1 * star (M 0 2) * star (M 1 2) * M 2 2).re | ⟨3, _⟩ => (M 0 1 * star (M 0 2) * star (M 1 2) * M 2 2).im
  | ⟨4, _⟩ => Complex.normSq (M 0 2) | ⟨5, _⟩ => Complex.normSq (M 1 1)
  | ⟨6, _⟩ => Complex.normSq (M 1 2) | ⟨7, _⟩ => Complex.normSq (M 2 2) | ⟨8, _⟩ => (M 1 1 * star (M 1 2) ^ 2 * M 2 2).im

private lemma rephase_cp_invariant (u : Fin 3 → ℂ) (hu : ∀ i, Complex.normSq (u i) = 1) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    let M' := Matrix.diagonal u * M * (Matrix.diagonal u).transpose; M' 1 1 * star (M' 1 2) ^ 2 * M' 2 2 = M 1 1 * star (M 1 2) ^ 2 * M 2 2 := by
  have hMul : ∀ i, u i * star (u i) = 1 := fun i => by rw [Complex.star_def, Complex.mul_conj, hu i]; norm_cast
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal, star_mul']
  calc _ = (u 1 * star (u 1)) ^ 2 * (u 2 * star (u 2)) ^ 2 * (M 1 1 * star (M 1 2) ^ 2 * M 2 2) := by ring
    _ = _ := by rw [hMul 1, hMul 2]; ring

theorem invObsChart9_rephase_invariant (u : Fin 3 → ℂ) (hu : ∀ i, Complex.normSq (u i) = 1) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    invObsChart9 (Matrix.diagonal u * M * (Matrix.diagonal u).transpose) = invObsChart9 M := by
  have hMul : ∀ i, u i * star (u i) = 1 := fun i => by rw [Complex.star_def, Complex.mul_conj, hu i]; norm_cast
  have hEnt : ∀ a b, (Matrix.diagonal u * M * (Matrix.diagonal u).transpose) a b = u a * M a b * u b := fun a b => by simp [Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hP00 : (u 0 * M 0 0 * u 0) * star (u 0 * M 0 2 * u 2) ^ 2 * (u 2 * M 2 2 * u 2) = M 0 0 * star (M 0 2) ^ 2 * M 2 2 := by
    simp only [star_mul']; calc _ = (u 0 * star (u 0)) ^ 2 * (u 2 * star (u 2)) ^ 2 * (M 0 0 * star (M 0 2) ^ 2 * M 2 2) := by ring
      _ = _ := by rw [hMul 0, hMul 2]; ring
  have hP01 : (u 0 * M 0 1 * u 1) * star (u 0 * M 0 2 * u 2) * star (u 1 * M 1 2 * u 2) * (u 2 * M 2 2 * u 2) = M 0 1 * star (M 0 2) * star (M 1 2) * M 2 2 := by
    simp only [star_mul']; calc _ = (u 0 * star (u 0)) * (u 1 * star (u 1)) * (u 2 * star (u 2)) ^ 2 * (M 0 1 * star (M 0 2) * star (M 1 2) * M 2 2) := by ring
      _ = _ := by rw [hMul 0, hMul 1, hMul 2]; ring
  have hP11 := rephase_cp_invariant u hu M
  ext i; fin_cases i; all_goals first | exact congrArg Complex.im hP11 | simp only [invObsChart9, hEnt, hP00, hP01, map_mul, hu, one_mul, mul_one]

noncomputable def gjlInvObsMap (p : Fin 11 → ℝ) : Fin 9 → ℝ := invObsChart9 (gjlSeesawMass (gjlDiracD p) (gjlMajoranaMR p))
noncomputable def gjlInvFormula (p : Fin 11 → ℝ) : Fin 9 → ℝ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => (p 0 * p 2 / p 5) ^ 2 | ⟨5, _⟩ => (p 1 ^ 2 / p 6) ^ 2 | ⟨6, _⟩ => (p 1 * p 2 * p 4 / (p 5 * p 6)) ^ 2
  | ⟨7, _⟩ => p 2 ^ 4 * (p 3 ^ 2 * p 6 ^ 2 - 2 * p 3 * p 6 * p 4 ^ 2 * Real.cos (2 * p 7) + p 4 ^ 4) / (p 5 ^ 4 * p 6 ^ 2)
  | ⟨8, _⟩ => p 1 ^ 4 * p 2 ^ 4 * p 4 ^ 2 * p 3 * Real.sin (2 * p 7) / (p 5 ^ 4 * p 6 ^ 3)
noncomputable def gjlNuJacobianAt (p : Fin 11 → ℝ) : Matrix (Fin 9) (Fin 11) ℝ := clmMatrix (fderiv ℝ gjlInvObsMap p)

private lemma gjlInvObsMap_eq_formula (p : Fin 11 → ℝ) (hd0 : p 0 ≠ 0) (hd1 : p 1 ≠ 0) (hd2 : p 2 ≠ 0) (h02 : p 5 ≠ 0) (h11 : p 6 ≠ 0) :
    gjlInvObsMap p = gjlInvFormula p ∧
    (gjlSeesawMass (gjlDiracD p) (gjlMajoranaMR p) 1 1 * star (gjlSeesawMass (gjlDiracD p) (gjlMajoranaMR p) 1 2) ^ 2 *
      gjlSeesawMass (gjlDiracD p) (gjlMajoranaMR p) 2 2).re = -(p 1 ^ 4 * p 2 ^ 4 * p 4 ^ 2 * (p 3 * p 6 * Real.cos (2 * p 7) - p 4 ^ 2) / (p 5 ^ 4 * p 6 ^ 4)) := by
  have ⟨h00, h01, hM02, hM11, hM12, hM22⟩ := gjlSeesawMass_entries p hd0 hd1 hd2 h02 h11
  set M := gjlSeesawMass (gjlDiracD p) (gjlMajoranaMR p); set e : ℂ := (Real.cos (p 7) : ℂ) + (Real.sin (p 7) : ℂ) * Complex.I
  have heNS : Complex.normSq e = 1 := by simp only [e, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; nlinarith [Real.cos_sq_add_sin_sq (p 7)]
  have heStar : e * star e = 1 := by rw [Complex.star_def, Complex.mul_conj, heNS]; norm_cast
  have h2c : (Real.cos (2 * p 7) : ℂ) = (Real.cos (p 7) : ℂ) ^ 2 - (Real.sin (p 7) : ℂ) ^ 2 := by rw [Real.cos_two_mul']; push_cast; rfl
  have h2s : (Real.sin (2 * p 7) : ℂ) = 2 * (Real.sin (p 7) : ℂ) * (Real.cos (p 7) : ℂ) := by rw [Real.sin_two_mul]; push_cast; ring
  have he2 : e ^ 2 = (Real.cos (2 * p 7) : ℂ) + (Real.sin (2 * p 7) : ℂ) * Complex.I := by rw [h2c, h2s]; dsimp only [e]; linear_combination (Real.sin (p 7) : ℂ) ^ 2 * Complex.I_sq
  have hse2 : star e ^ 2 = (Real.cos (2 * p 7) : ℂ) - (Real.sin (2 * p 7) : ℂ) * Complex.I := by rw [h2c, h2s]; simp only [e, map_add, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; linear_combination (Real.sin (p 7) : ℂ) ^ 2 * Complex.I_sq
  have h5c : (p 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h02; have h6c : (p 6 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h11
  have hCP : M 1 1 * star (M 1 2) ^ 2 * M 2 2 =
      (((-(p 1 ^ 4 * p 2 ^ 4 * p 4 ^ 2 * (p 3 * p 6 * Real.cos (2 * p 7) - p 4 ^ 2) / (p 5 ^ 4 * p 6 ^ 4)) : ℝ) : ℂ) +
       ((p 1 ^ 4 * p 2 ^ 4 * p 4 ^ 2 * p 3 * Real.sin (2 * p 7) / (p 5 ^ 4 * p 6 ^ 3) : ℝ) : ℂ) * Complex.I) := by
    rw [hM11, hM12, hM22]; simp only [star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hProd : ((starRingEnd ℂ) e) ^ 2 * ((p 3 : ℂ) * (p 6 : ℂ) - ((p 4 : ℂ) * e) ^ 2) = (p 3 : ℂ) * (p 6 : ℂ) * ((Real.cos (2 * p 7) : ℂ) - (Real.sin (2 * p 7) : ℂ) * Complex.I) - (p 4 : ℂ) ^ 2 := by
      have hse : (starRingEnd ℂ) e = star e := rfl; rw [hse]; calc _ = (p 3 : ℂ) * (p 6 : ℂ) * (star e) ^ 2 - (p 4 : ℂ) ^ 2 * (e * star e) ^ 2 := by ring
        _ = _ := by rw [heStar, hse2]; ring
    calc -((p 1 : ℂ) ^ 2 / (p 6 : ℂ)) * (((p 1 : ℂ) * (p 2 : ℂ) * ((p 4 : ℂ) * (starRingEnd ℂ) e) / ((p 5 : ℂ) * (p 6 : ℂ))) ^ 2) * ((p 2 : ℂ) ^ 2 * ((p 3 : ℂ) * (p 6 : ℂ) - ((p 4 : ℂ) * e) ^ 2) / ((p 5 : ℂ) ^ 2 * (p 6 : ℂ)))
        = -((p 1 : ℂ) ^ 4 * (p 2 : ℂ) ^ 4 * (p 4 : ℂ) ^ 2 / ((p 5 : ℂ) ^ 4 * (p 6 : ℂ) ^ 4)) * (((starRingEnd ℂ) e) ^ 2 * ((p 3 : ℂ) * (p 6 : ℂ) - ((p 4 : ℂ) * e) ^ 2)) := by field_simp [h5c, h6c]
      _ = _ := by rw [hProd]; push_cast; field_simp [h5c, h6c]; ring
  refine ⟨?_, by rw [hCP]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring⟩
  ext i; fin_cases i
  all_goals try (simp [gjlInvObsMap, gjlInvFormula, invObsChart9, M, h00, h01])
  · change Complex.normSq (M 0 2) = (p 0 * p 2 / p 5) ^ 2; rw [hM02]; simp [map_div₀, map_mul, Complex.normSq_ofReal]; ring
  · change Complex.normSq (M 1 1) = (p 1 ^ 2 / p 6) ^ 2; rw [hM11]; simp [map_div₀, map_pow, Complex.normSq_ofReal]; ring
  · change Complex.normSq (M 1 2) = (p 1 * p 2 * p 4 / (p 5 * p 6)) ^ 2; rw [hM12]; simp [map_div₀, map_mul, Complex.normSq_ofReal, heNS]; ring
  · change Complex.normSq (M 2 2) = p 2 ^ 4 * (p 3 ^ 2 * p 6 ^ 2 - 2 * p 3 * p 6 * p 4 ^ 2 * Real.cos (2 * p 7) + p 4 ^ 4) / (p 5 ^ 4 * p 6 ^ 2)
    have h22C : (p 3 : ℂ) * (p 6 : ℂ) - ((p 4 : ℂ) * e) ^ 2 = (((p 3 * p 6 - p 4 ^ 2 * Real.cos (2 * p 7) : ℝ) : ℂ) + ((-(p 4 ^ 2 * Real.sin (2 * p 7)) : ℝ) : ℂ) * Complex.I) := by
      calc _ = (p 3 : ℂ) * (p 6 : ℂ) - (p 4 : ℂ) ^ 2 * e ^ 2 := by ring
        _ = _ := by rw [he2]; push_cast; ring
    rw [hM22, h22C]; simp only [map_div₀, map_mul, map_pow, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [show p 4 ^ 4 = p 4 ^ 4 * (Real.cos (2 * p 7) ^ 2 + Real.sin (2 * p 7) ^ 2) by rw [Real.cos_sq_add_sin_sq, mul_one]]; field_simp [h02, h11]; ring
  · change (M 1 1 * star (M 1 2) ^ 2 * M 2 2).im = p 1 ^ 4 * p 2 ^ 4 * p 4 ^ 2 * p 3 * Real.sin (2 * p 7) / (p 5 ^ 4 * p 6 ^ 3)
    rw [hCP]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- **Open-Stratum Constant-Rank Theorem (`gjlNuJacobianAt_rank_eq_five`):** -/
theorem gjlNuJacobianAt_rank_eq_five (p : Fin 11 → ℝ) (h0 : p 0 ≠ 0) (h1 : p 1 ≠ 0) (h2 : p 2 ≠ 0) (h3 : p 3 ≠ 0) (h4 : p 4 ≠ 0) (h5 : p 5 ≠ 0) (h6 : p 6 ≠ 0)
    (hNonDeg : p 3 * p 6 * Real.cos (2 * p 7) - p 4 ^ 2 ≠ 0) :
    HasFDerivAt gjlInvObsMap (matrixRealCLM (gjlNuJacobianAt p)) p ∧ fderiv ℝ gjlInvObsMap p = matrixRealCLM (gjlNuJacobianAt p) ∧
    (∀ i (j : Fin 3), gjlNuJacobianAt p i (Fin.natAdd 8 j) = 0) ∧
    Matrix.rank (gjlNuJacobianAt p) = 5 ∧ jacobianPredCount (gjlNuJacobianAt p) = 4 ∧ 0 < jacobianPredCount (gjlNuJacobianAt p) := by
  have hEv : gjlInvObsMap =ᶠ[𝓝 p] gjlInvFormula := by
    have hOpen : ∀ j : Fin 11, p j ≠ 0 → {q : Fin 11 → ℝ | q j ≠ 0} ∈ 𝓝 p := fun j hj => (isOpen_ne.preimage (continuous_apply j)).mem_nhds hj
    filter_upwards [hOpen 0 h0, hOpen 1 h1, hOpen 2 h2, hOpen 5 h5, hOpen 6 h6] with q q0 q1 q2 q5 q6 using (gjlInvObsMap_eq_formula q q0 q1 q2 q5 q6).1
  have hDiffForm : DifferentiableAt ℝ gjlInvFormula p := by
    refine differentiableAt_pi.mpr fun i => ?_; have hd (j : Fin 11) : DifferentiableAt ℝ (fun q : Fin 11 → ℝ => q j) p := (hasFDerivAt_apply j p).differentiableAt
    fin_cases i; all_goals try exact differentiableAt_const 0
    · exact (diff_div ((hd 0).mul (hd 2)) (hd 5) h5).pow 2
    · exact (diff_div ((hd 1).pow 2) (hd 6) h6).pow 2
    · exact (diff_div (((hd 1).mul (hd 2)).mul (hd 4)) ((hd 5).mul (hd 6)) (mul_ne_zero h5 h6)).pow 2
    · exact diff_div (((hd 2).pow 4).mul (((((hd 3).pow 2).mul ((hd 6).pow 2)).sub ((((((hd 3).const_mul 2).mul (hd 6)).mul ((hd 4).pow 2)).mul ((hd 7).const_mul 2).cos))).add ((hd 4).pow 4))) (((hd 5).pow 4).mul ((hd 6).pow 2)) (mul_ne_zero (pow_ne_zero 4 h5) (pow_ne_zero 2 h6))
    · exact diff_div ((((((hd 1).pow 4).mul ((hd 2).pow 4)).mul ((hd 4).pow 2)).mul (hd 3)).mul ((hd 7).const_mul 2).sin) (((hd 5).pow 4).mul ((hd 6).pow 3)) (mul_ne_zero (pow_ne_zero 4 h5) (pow_ne_zero 3 h6))
  have hDiff : DifferentiableAt ℝ gjlInvObsMap p := hDiffForm.congr_of_eventuallyEq hEv
  have hFD : HasFDerivAt gjlInvObsMap (matrixRealCLM (gjlNuJacobianAt p)) p := by simpa only [gjlNuJacobianAt, matrixRealCLM_clmMatrix] using hDiff.hasFDerivAt
  have hEntry : ∀ (i : Fin 9) (j : Fin 11) {c : ℝ}, HasDerivAt (fun t : ℝ => gjlInvFormula (p + t • (Pi.single j (1 : ℝ) : Fin 11 → ℝ)) i) c 0 → gjlNuJacobianAt p i j = c :=
    fun i j _ hd => clmMatrix_apply_eq_deriv (hDiff.hasFDerivAt.congr_of_eventuallyEq hEv.symm) i j hd
  have hAt : ∀ (j k : Fin 11) (t : ℝ), (p + t • (Pi.single j (1 : ℝ) : Fin 11 → ℝ)) k = if k = j then p j + t else p k := fun j k t => by by_cases h : k = j <;> simp [h]
  have hConst : ∀ (i : Fin 9) (j : Fin 11), (∀ t : ℝ, gjlInvFormula (p + t • (Pi.single j (1 : ℝ) : Fin 11 → ℝ)) i = gjlInvFormula p i) → gjlNuJacobianAt p i j = 0 :=
    fun i j hc => hEntry i j ((hasDerivAt_const (0 : ℝ) (gjlInvFormula p i)).congr_of_eventuallyEq (Eventually.of_forall hc))
  have hZeroCol : ∀ i (j : Fin 3), gjlNuJacobianAt p i (Fin.natAdd 8 j) = 0 := fun i j => hConst i (Fin.natAdd 8 j) fun t => by
    have hk : ∀ k : Fin 11, k.1 < 8 → (p + t • (Pi.single (Fin.natAdd 8 j) (1 : ℝ) : Fin 11 → ℝ)) k = p k := fun k hk => by rw [hAt]; exact if_neg fun h => by have := congrArg Fin.val h; dsimp at this; omega
    fin_cases i <;> simp [gjlInvFormula, hk 0 (by decide), hk 1 (by decide), hk 2 (by decide), hk 3 (by decide), hk 4 (by decide), hk 5 (by decide), hk 6 (by decide), hk 7 (by decide)]
  have hUp : Matrix.rank (gjlNuJacobianAt p) ≤ 5 := by
    simpa [show ({0, 1, 2, 3} : Finset (Fin 9)).card = 4 by decide] using (jacobianPredCount_ge_of_zero_rows (gjlNuJacobianAt p) {0, 1, 2, 3} (fun i hi j => by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl | rfl | rfl <;> exact hEntry _ j (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).1
  let rIdx : Fin 5 → Fin 9 := ![4, 5, 6, 7, 8]; let cIdx : Fin 5 → Fin 11 := ![0, 1, 4, 3, 7]
  set subM : Matrix (Fin 5) (Fin 5) ℝ := (gjlNuJacobianAt p).submatrix rIdx cIdx
  have hLin (a : ℝ) : HasDerivAt (fun t : ℝ => a + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add a
  have h00 : subM 0 0 = 2 * p 0 * p 2 ^ 2 / p 5 ^ 2 := hEntry 4 0 <| ((((hLin (p 0)).mul_const (p 2)).div_const (p 5)).pow 2).congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [gjlInvFormula, hAt]) |>.congr_deriv (by simp; field_simp [h5])
  have h11 : subM 1 1 = 4 * p 1 ^ 3 / p 6 ^ 2 := hEntry 5 1 <| ((((hLin (p 1)).pow 2).div_const (p 6)).pow 2).congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [gjlInvFormula, hAt]) |>.congr_deriv (by simp; field_simp [h6]; ring)
  have h22 : subM 2 2 = 2 * p 1 ^ 2 * p 2 ^ 2 * p 4 / (p 5 ^ 2 * p 6 ^ 2) := hEntry 6 4 <| ((((hLin (p 4)).const_mul (p 1 * p 2)).div_const (p 5 * p 6)).pow 2).congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [gjlInvFormula, hAt]) |>.congr_deriv (by simp; field_simp [h5, h6])
  have h33 : subM 3 3 = 2 * p 2 ^ 4 * (p 3 * p 6 - p 4 ^ 2 * Real.cos (2 * p 7)) / (p 5 ^ 4 * p 6) := hEntry 7 3 <|
    ((((((hLin (p 3)).pow 2).mul_const (p 6 ^ 2)).sub (((hLin (p 3)).const_mul 2).mul_const (p 6 * p 4 ^ 2 * Real.cos (2 * p 7)))).add_const (p 4 ^ 4)).const_mul (p 2 ^ 4)).div_const (p 5 ^ 4 * p 6 ^ 2) |>.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [gjlInvFormula, hAt]; ring) |>.congr_deriv (by simp; field_simp [h5, h6])
  have h34 : subM 3 4 = 4 * p 2 ^ 4 * p 3 * p 4 ^ 2 * Real.sin (2 * p 7) / (p 5 ^ 4 * p 6) := hEntry 7 7 <| by
    have hcos2 : HasDerivAt (fun t : ℝ => Real.cos (2 * (p 7 + t))) (-Real.sin (2 * p 7) * 2) 0 := by simpa [Function.comp_def, mul_add] using (Real.hasDerivAt_cos (2 * (p 7 + 0))).comp 0 ((hLin (p 7)).const_mul 2)
    exact ((((hasDerivAt_const (0 : ℝ) (p 3 ^ 2 * p 6 ^ 2)).sub (hcos2.const_mul (2 * p 3 * p 6 * p 4 ^ 2))).add_const (p 4 ^ 4)).const_mul (p 2 ^ 4)).div_const (p 5 ^ 4 * p 6 ^ 2) |>.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [gjlInvFormula, hAt]) |>.congr_deriv (by field_simp [h5, h6]; ring)
  have h43 : subM 4 3 = p 1 ^ 4 * p 2 ^ 4 * p 4 ^ 2 * Real.sin (2 * p 7) / (p 5 ^ 4 * p 6 ^ 3) := hEntry 8 3 <|
    (((hLin (p 3)).const_mul (p 1 ^ 4 * p 2 ^ 4 * p 4 ^ 2)).mul_const (Real.sin (2 * p 7))).div_const (p 5 ^ 4 * p 6 ^ 3) |>.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [gjlInvFormula, hAt]) |>.congr_deriv (by simp)
  have h44 : subM 4 4 = 2 * p 1 ^ 4 * p 2 ^ 4 * p 4 ^ 2 * p 3 * Real.cos (2 * p 7) / (p 5 ^ 4 * p 6 ^ 3) := hEntry 8 7 <| by
    have hsin2 : HasDerivAt (fun t : ℝ => Real.sin (2 * (p 7 + t))) (Real.cos (2 * p 7) * 2) 0 := by simpa [Function.comp_def, mul_add] using (Real.hasDerivAt_sin (2 * (p 7 + 0))).comp 0 ((hLin (p 7)).const_mul 2)
    exact ((hsin2.const_mul (p 1 ^ 4 * p 2 ^ 4 * p 4 ^ 2 * p 3)).div_const (p 5 ^ 4 * p 6 ^ 3)).congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [gjlInvFormula, hAt]) |>.congr_deriv (by ring)
  have hDetNe : subM.det ≠ 0 := by
    rw [det_fin5_blockLower subM (hConst 4 1 fun t => by simp [gjlInvFormula, hAt]) (hConst 4 4 fun t => by simp [gjlInvFormula, hAt])
      (hConst 4 3 fun t => by simp [gjlInvFormula, hAt]) (hConst 4 7 fun t => by simp [gjlInvFormula, hAt]) (hConst 5 4 fun t => by simp [gjlInvFormula, hAt])
      (hConst 5 3 fun t => by simp [gjlInvFormula, hAt]) (hConst 5 7 fun t => by simp [gjlInvFormula, hAt]) (hConst 6 3 fun t => by simp [gjlInvFormula, hAt])
      (hConst 6 7 fun t => by simp [gjlInvFormula, hAt]), h00, h11, h22, h33, h34, h43, h44,
      show (2 * p 0 * p 2 ^ 2 / p 5 ^ 2) * (4 * p 1 ^ 3 / p 6 ^ 2) * (2 * p 1 ^ 2 * p 2 ^ 2 * p 4 / (p 5 ^ 2 * p 6 ^ 2)) *
        ((2 * p 2 ^ 4 * (p 3 * p 6 - p 4 ^ 2 * Real.cos (2 * p 7)) / (p 5 ^ 4 * p 6)) * (2 * p 1 ^ 4 * p 2 ^ 4 * p 4 ^ 2 * p 3 * Real.cos (2 * p 7) / (p 5 ^ 4 * p 6 ^ 3)) -
         (4 * p 2 ^ 4 * p 3 * p 4 ^ 2 * Real.sin (2 * p 7) / (p 5 ^ 4 * p 6)) * (p 1 ^ 4 * p 2 ^ 4 * p 4 ^ 2 * Real.sin (2 * p 7) / (p 5 ^ 4 * p 6 ^ 3))) =
        64 * p 0 * p 1 ^ 9 * p 2 ^ 12 * p 3 * p 4 ^ 3 * (p 3 * p 6 * Real.cos (2 * p 7) - p 4 ^ 2) / (p 5 ^ 12 * p 6 ^ 8) by
        rw [show p 3 * p 6 * Real.cos (2 * p 7) - p 4 ^ 2 = p 3 * p 6 * Real.cos (2 * p 7) - p 4 ^ 2 * (Real.cos (2 * p 7) ^ 2 + Real.sin (2 * p 7) ^ 2) by rw [Real.cos_sq_add_sin_sq, mul_one]]; field_simp [h5, h6]; ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h0) (pow_ne_zero 9 h1)) (pow_ne_zero 12 h2)) h3) (pow_ne_zero 3 h4)) hNonDeg) (mul_ne_zero (pow_ne_zero 12 h5) (pow_ne_zero 8 h6))
  have hRk : Matrix.rank (gjlNuJacobianAt p) = 5 := le_antisymm hUp (rank_ge_of_submatrix_det_ne_zero _ rIdx cIdx hDetNe)
  have hPred : jacobianPredCount (gjlNuJacobianAt p) = 4 := by unfold jacobianPredCount; rw [hRk]; norm_num
  exact ⟨hFD, hFD.fderiv, hZeroCol, hRk, hPred, by rw [hPred]; norm_num⟩

noncomputable def gjlMassA1MR : Matrix (Fin 3) (Fin 3) ℂ := gjlInverseMR (fun _ => (1 : ℂ)) massA1
noncomputable def gjlMassA1Phase : Fin 3 → ℝ := ![-Complex.arg (gjlMassA1MR 0 0) / 2, -Complex.arg (gjlMassA1MR 1 1) / 2, -Complex.arg (gjlMassA1MR 0 2) + Complex.arg (gjlMassA1MR 0 0) / 2]
noncomputable def gjlMassA1Unit (i : Fin 3) : ℂ := Complex.exp ((gjlMassA1Phase i : ℂ) * Complex.I)
/-- **Exact GJL `k = 1` Pre-Image of NuFIT 6.0 IC24 + DESI `massA1`:** -/
noncomputable def gjlMassA1Preimage : Fin 11 → ℝ := ![1, 1, 1, ‖gjlMassA1MR 0 0‖, ‖gjlMassA1MR 0 1‖, ‖gjlMassA1MR 0 2‖, ‖gjlMassA1MR 1 1‖, Complex.arg (gjlMassA1Unit 0 * gjlMassA1Unit 1 * gjlMassA1MR 0 1), 3, 1, 2]
noncomputable def pmnsA1Rephased : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun i => (gjlMassA1Unit i)⁻¹) * pmnsA1

private lemma massA1_cp_invariant_ne_zero :
    (massA1 1 1 * star (massA1 1 2) ^ 2 * massA1 2 2).re ≠ 0 ∧ (massA1 1 1 * star (massA1 1 2) ^ 2 * massA1 2 2).im ≠ 0 := by
  have hU := stdPMNS_explicit (c12A1 : ℝ) (s12A1 : ℝ) (c23A1 : ℝ) (s23A1 : ℝ) (c13A1 : ℝ) (s13A1 : ℝ) (cosDeltaA1 : ℝ) (sinDeltaA1 : ℝ)
  have hEnt : ∀ i j : Fin 3, massA1 i j = pmnsA1 i 0 * (r1A1 * (m3A1 : ℂ)) * pmnsA1 j 0 + pmnsA1 i 1 * (r2A1 * (m3A1 : ℂ)) * pmnsA1 j 1 + pmnsA1 i 2 * (m3A1 : ℂ) * pmnsA1 j 2 := fun i j => by simp [massA1, diagA1, Matrix.mul_apply, Fin.sum_univ_three]
  have h11 : massA1 1 1 = ((231730543 / 8526000000 : ℝ) : ℂ) + ((-352477829 / 247254000000 : ℝ) : ℂ) * Complex.I := by rw [hEnt]; unfold pmnsA1; rw [hU]; apply Complex.ext <;> simp [r1A1, r2A1, r1A1Re, r1A1Im, r2A1Re, r2A1Im, m3A1, c12A1, s12A1, c23A1, s23A1, c13A1, s13A1, cosDeltaA1, sinDeltaA1] <;> norm_num
  have h12 : massA1 1 2 = ((199685057 / 8952300000 : ℝ) : ℂ) + ((352477829 / 259616700000 : ℝ) : ℂ) * Complex.I := by rw [hEnt]; unfold pmnsA1; rw [hU]; apply Complex.ext <;> simp [r1A1, r2A1, r1A1Re, r1A1Im, r2A1Re, r2A1Im, m3A1, c12A1, s12A1, c23A1, s23A1, c13A1, s13A1, cosDeltaA1, sinDeltaA1] <;> norm_num
  have h22 : massA1 2 2 = ((12202830343 / 451195920000 : ℝ) : ℂ) + ((-352477829 / 272597535000 : ℝ) : ℂ) * Complex.I := by rw [hEnt]; unfold pmnsA1; rw [hU]; apply Complex.ext <;> simp [r1A1, r2A1, r1A1Re, r1A1Im, r2A1Re, r2A1Im, m3A1, c12A1, s12A1, c23A1, s23A1, c13A1, s13A1, cosDeltaA1, sinDeltaA1] <;> norm_num
  rw [h11, h12, h22]; constructor <;> (simp [sq]; norm_num)

private lemma matchesOscillationBox_rephase {M U : Matrix (Fin 3) (Fin 3) ℂ}
    {m1sq m2sq m3sq dm21Lo dm21Hi dm31Lo dm31Hi : ℚ} {s12Lo s12Hi s23Lo s23Hi s13Lo s13Hi sumHi : ℝ}
    (u : Fin 3 → ℂ) (hu : ∀ i, Complex.normSq (u i) = 1)
    (hBox : MatchesOscillationBox M U m1sq m2sq m3sq dm21Lo dm21Hi dm31Lo dm31Hi s12Lo s12Hi s23Lo s23Hi s13Lo s13Hi sumHi) :
    MatchesOscillationBox (Matrix.diagonal u * M * (Matrix.diagonal u).transpose) (Matrix.diagonal u * U)
      m1sq m2sq m3sq dm21Lo dm21Hi dm31Lo dm31Hi s12Lo s12Hi s23Lo s23Hi s13Lo s13Hi sumHi := by
  have hStar : ∀ i, star (u i) * u i = 1 ∧ u i * star (u i) = 1 := fun i =>
    let h1 : u i * star (u i) = 1 := (by rw [Complex.star_def, Complex.mul_conj, hu i]; norm_cast); ⟨by rw [mul_comm]; exact h1, h1⟩
  have hDU1 : (Matrix.diagonal u).conjTranspose * Matrix.diagonal u = 1 := by rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, show (fun i => star u i * u i) = fun _ => 1 from funext fun i => (hStar i).1, Matrix.diagonal_one]
  have hDU2 : Matrix.diagonal u * (Matrix.diagonal u).conjTranspose = 1 := by rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, show (fun i => u i * star u i) = fun _ => 1 from funext fun i => (hStar i).2, Matrix.diagonal_one]
  have hNS : ∀ a b, Complex.normSq ((Matrix.diagonal u * U) a b) = Complex.normSq (U a b) := fun a b => by simp [Matrix.diagonal_mul, hu a]
  rcases hBox with ⟨hSym, ⟨hUL, hUR⟩, hEig, hOrd, h21, h31, h12, h23, h13, hSum⟩
  refine ⟨by simp [Matrix.transpose_mul, Matrix.diagonal_transpose, hSym, Matrix.mul_assoc],
    ⟨by calc _ = U.conjTranspose * ((Matrix.diagonal u).conjTranspose * Matrix.diagonal u) * U := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hDU1, Matrix.mul_one, hUL],
     by calc _ = Matrix.diagonal u * (U * U.conjTranspose) * (Matrix.diagonal u).conjTranspose := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hUR, Matrix.mul_one, hDU2]⟩, ?_, hOrd, h21, h31, by rw [hNS, hNS]; exact h12, by rw [hNS, hNS]; exact h23, by rw [hNS]; exact h13, hSum⟩
  calc _ = U.conjTranspose * ((Matrix.diagonal u).conjTranspose * Matrix.diagonal u) * M * (Matrix.diagonal u * (Matrix.diagonal u).conjTranspose) * M.conjTranspose * ((Matrix.diagonal u).conjTranspose * Matrix.diagonal u) * U := by simp only [Matrix.conjTranspose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    _ = U.conjTranspose * (M * M.conjTranspose) * U := by rw [hDU1, hDU2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := hEig

/-- **Exact Data-Compatible `massA1` Jacobian Theorem (`gjlObsMap_massA1_hasFDerivAt_and_rank_five`):** -/
theorem gjlObsMap_massA1_hasFDerivAt_and_rank_five :
    let Mrec := gjlSeesawMass (gjlDiracD gjlMassA1Preimage) (gjlMajoranaMR gjlMassA1Preimage)
    Mrec = Matrix.diagonal (fun i => (gjlMassA1Unit i)⁻¹) * massA1 * (Matrix.diagonal (fun i => (gjlMassA1Unit i)⁻¹)).transpose ∧
    gjlInvObsMap gjlMassA1Preimage = invObsChart9 massA1 ∧
    MatchesNuFIT60IC24DESI Mrec pmnsA1Rephased m1sqA1 m2sqA1 m3sqA1 ∧ MatchesNuFIT60IC19DESI Mrec pmnsA1Rephased m1sqA1 m2sqA1 m3sqA1 ∧
    MatchesPDG2024NuFIT53DESI Mrec pmnsA1Rephased m1sqA1 m2sqA1 m3sqA1 ∧
    HasFDerivAt gjlInvObsMap (matrixRealCLM (gjlNuJacobianAt gjlMassA1Preimage)) gjlMassA1Preimage ∧
    fderiv ℝ gjlInvObsMap gjlMassA1Preimage = matrixRealCLM (gjlNuJacobianAt gjlMassA1Preimage) ∧
    (∀ i (j : Fin 3), gjlNuJacobianAt gjlMassA1Preimage i (Fin.natAdd 8 j) = 0) ∧
    Matrix.rank (gjlNuJacobianAt gjlMassA1Preimage) = 5 ∧ jacobianPredCount (gjlNuJacobianAt gjlMassA1Preimage) = 4 ∧ 0 < jacobianPredCount (gjlNuJacobianAt gjlMassA1Preimage) := by
  have hBr : gjlMassA1MR.transpose = gjlMassA1MR ∧ gjlMassA1MR.det ≠ 0 ∧ gjlMassA1MR 1 2 = 0 ∧ gjlMassA1MR 2 2 = 0 ∧ gjlSeesawMass (fun _ => (1 : ℂ)) gjlMassA1MR = massA1 :=
    ⟨gjl_data_compatible_massA1_seesaw_bridge.1, gjl_data_compatible_massA1_seesaw_bridge.2.1, gjl_data_compatible_massA1_seesaw_bridge.2.2.1, gjl_data_compatible_massA1_seesaw_bridge.2.2.2.1, gjl_data_compatible_massA1_seesaw_bridge.2.2.2.2.1⟩
  have hUnitN : ∀ i, ‖gjlMassA1Unit i‖ = 1 := fun i => Complex.norm_exp_ofReal_mul_I (gjlMassA1Phase i)
  have hInvNS : ∀ i, Complex.normSq (gjlMassA1Unit i)⁻¹ = 1 := fun i => by rw [map_inv₀, Complex.normSq_eq_norm_sq, hUnitN i]; norm_num
  have hMulExp : ∀ (a b : ℝ) (z : ℂ), a + b = -Complex.arg z → Complex.exp ((a : ℂ) * Complex.I) * z * Complex.exp ((b : ℂ) * Complex.I) = (‖z‖ : ℂ) := fun a b z hab => by
    calc Complex.exp ((a : ℂ) * Complex.I) * z * Complex.exp ((b : ℂ) * Complex.I)
        = Complex.exp ((-(Complex.arg z : ℂ)) * Complex.I) * ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by rw [mul_right_comm, ← Complex.exp_add, Complex.norm_mul_exp_arg_mul_I]; congr 2; rw [← add_mul, ← Complex.ofReal_add, hab]; push_cast; rfl
      _ = (‖z‖ : ℂ) * (Complex.exp (-(Complex.arg z : ℂ) * Complex.I) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
      _ = (‖z‖ : ℂ) := by rw [← Complex.exp_add]; simp
  have hMRRephase : gjlMajoranaMR gjlMassA1Preimage = Matrix.diagonal gjlMassA1Unit * gjlMassA1MR * (Matrix.diagonal gjlMassA1Unit).transpose := by
    have h00 : gjlMassA1Unit 0 * gjlMassA1MR 0 0 * gjlMassA1Unit 0 = (‖gjlMassA1MR 0 0‖ : ℂ) := hMulExp _ _ _ (by change -Complex.arg _ / 2 + -Complex.arg _ / 2 = _; ring)
    have h11 : gjlMassA1Unit 1 * gjlMassA1MR 1 1 * gjlMassA1Unit 1 = (‖gjlMassA1MR 1 1‖ : ℂ) := hMulExp _ _ _ (by change -Complex.arg _ / 2 + -Complex.arg _ / 2 = _; ring)
    have h02 : gjlMassA1Unit 0 * gjlMassA1MR 0 2 * gjlMassA1Unit 2 = (‖gjlMassA1MR 0 2‖ : ℂ) := hMulExp _ _ _ (by change -Complex.arg _ / 2 + (-Complex.arg _ + Complex.arg _ / 2) = _; ring)
    have h01 : (‖gjlMassA1MR 0 1‖ : ℂ) * ((Real.cos (Complex.arg (gjlMassA1Unit 0 * gjlMassA1Unit 1 * gjlMassA1MR 0 1)) : ℂ) +
        (Real.sin (Complex.arg (gjlMassA1Unit 0 * gjlMassA1Unit 1 * gjlMassA1MR 0 1)) : ℂ) * Complex.I) = gjlMassA1Unit 0 * gjlMassA1MR 0 1 * gjlMassA1Unit 1 := by
      set w : ℂ := gjlMassA1Unit 0 * gjlMassA1Unit 1 * gjlMassA1MR 0 1
      calc (‖gjlMassA1MR 0 1‖ : ℂ) * ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I)
          = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by rw [show ‖w‖ = ‖gjlMassA1MR 0 1‖ by simp [w, hUnitN], Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        _ = w := Complex.norm_mul_exp_arg_mul_I w
        _ = _ := by dsimp [w]; ring
    have hSym : ∀ a b : Fin 3, gjlMassA1MR b a = gjlMassA1MR a b := fun a b => by simpa [Matrix.transpose_apply] using congrFun (congrFun hBr.1 a) b
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
    · exact h00.symm
    · exact h01
    · exact h02.symm
    · exact (h01.trans (by rw [← hSym 0 1]; ring) : _ = gjlMassA1Unit 1 * gjlMassA1MR 1 0 * gjlMassA1Unit 0)
    · exact h11.symm
    · exact (by rw [hBr.2.2.1]; ring : (0 : ℂ) = gjlMassA1Unit 1 * gjlMassA1MR 1 2 * gjlMassA1Unit 2)
    · exact (h02.symm.trans (by rw [← hSym 0 2]; ring) : _ = gjlMassA1Unit 2 * gjlMassA1MR 2 0 * gjlMassA1Unit 0)
    · exact (by rw [hSym 1 2, hBr.2.2.1]; ring : (0 : ℂ) = gjlMassA1Unit 2 * gjlMassA1MR 2 1 * gjlMassA1Unit 1)
    · exact (by rw [hBr.2.2.2.1]; ring : (0 : ℂ) = gjlMassA1Unit 2 * gjlMassA1MR 2 2 * gjlMassA1Unit 2)
  have hRec : gjlSeesawMass (gjlDiracD gjlMassA1Preimage) (gjlMajoranaMR gjlMassA1Preimage) =
      Matrix.diagonal (fun i => (gjlMassA1Unit i)⁻¹) * massA1 * (Matrix.diagonal (fun i => (gjlMassA1Unit i)⁻¹)).transpose := by
    have hD1 : gjlDiracD gjlMassA1Preimage = fun _ => (1 : ℂ) := by ext i; fin_cases i <;> simp [gjlDiracD, gjlMassA1Preimage]
    have hDiagInv : (Matrix.diagonal gjlMassA1Unit)⁻¹ = Matrix.diagonal (fun i => (gjlMassA1Unit i)⁻¹) :=
      Matrix.inv_eq_right_inv (by rw [Matrix.diagonal_mul_diagonal, show (fun i => gjlMassA1Unit i * (gjlMassA1Unit i)⁻¹) = fun _ => 1 from funext fun i => mul_inv_cancel₀ (Complex.exp_ne_zero _), Matrix.diagonal_one])
    rw [hD1, hMRRephase, gjlSeesawMass, Matrix.diagonal_one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.diagonal_transpose,
      Matrix.mul_inv_rev (Matrix.diagonal gjlMassA1Unit * gjlMassA1MR) (Matrix.diagonal gjlMassA1Unit), Matrix.mul_inv_rev (Matrix.diagonal gjlMassA1Unit) gjlMassA1MR, hDiagInv]
    have hM : -gjlMassA1MR⁻¹ = massA1 := by simpa [gjlSeesawMass, Matrix.diagonal_one] using hBr.2.2.2.2
    calc -(Matrix.diagonal (fun i => (gjlMassA1Unit i)⁻¹) * (gjlMassA1MR⁻¹ * Matrix.diagonal (fun i => (gjlMassA1Unit i)⁻¹)))
        = Matrix.diagonal (fun i => (gjlMassA1Unit i)⁻¹) * (-gjlMassA1MR⁻¹) * Matrix.diagonal (fun i => (gjlMassA1Unit i)⁻¹) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hM, Matrix.diagonal_transpose]
  have hInvEq : gjlInvObsMap gjlMassA1Preimage = invObsChart9 massA1 := by unfold gjlInvObsMap; rw [hRec]; exact invObsChart9_rephase_invariant _ hInvNS massA1
  have hRef := data_compatible_A1_positive_predictivity_witness.1
  have hMat : (ConstrainedNeutrinoMechanism.twoZeroA1 twoZeroA1DataWitness).massMatrix = massA1 := twoZeroA1DataWitness_toMatrix_eq
  have hDetMR := (gjl_seesaw_A1_iff_MR_zeros (fun _ => (1 : ℂ)) (fun _ => one_ne_zero) gjlMassA1MR hBr.1 hBr.2.1).2.2 ⟨hBr.2.2.1, hBr.2.2.2.1⟩
  have h5ne : gjlMassA1Preimage 5 ≠ 0 := by change ‖gjlMassA1MR 0 2‖ ≠ 0; exact norm_ne_zero_iff.mpr hDetMR.2.1
  have h6ne : gjlMassA1Preimage 6 ≠ 0 := by change ‖gjlMassA1MR 1 1‖ ≠ 0; exact norm_ne_zero_iff.mpr hDetMR.2.2
  have hForm := gjlInvObsMap_eq_formula gjlMassA1Preimage (by simp [gjlMassA1Preimage]) (by simp [gjlMassA1Preimage]) (by simp [gjlMassA1Preimage]) h5ne h6ne
  have ⟨hCPReNe, hCPImNe⟩ := massA1_cp_invariant_ne_zero
  have hImEq : gjlInvFormula gjlMassA1Preimage 8 = (massA1 1 1 * star (massA1 1 2) ^ 2 * massA1 2 2).im := by have := congrFun (hForm.1.symm.trans hInvEq) 8; simpa [invObsChart9] using this
  have hNonDeg : gjlMassA1Preimage 3 * gjlMassA1Preimage 6 * Real.cos (2 * gjlMassA1Preimage 7) - gjlMassA1Preimage 4 ^ 2 ≠ 0 := fun h0 =>
    hCPReNe (by have hRe := congrArg Complex.re (rephase_cp_invariant _ hInvNS massA1); rw [← hRec] at hRe; rw [← hRe, hForm.2, h0]; ring)
  exact ⟨hRec, hInvEq, by rw [hRec]; exact matchesOscillationBox_rephase _ hInvNS (by simpa [MatchesNuFIT60IC24DESI, hMat] using hRef.2.2.2.2.2.2.2.2.1),
    by rw [hRec]; exact matchesOscillationBox_rephase _ hInvNS (by simpa [MatchesNuFIT60IC19DESI, hMat] using hRef.2.2.2.2.2.2.2.2.2.1),
    by rw [hRec]; exact matchesOscillationBox_rephase _ hInvNS (by simpa [MatchesPDG2024NuFIT53DESI, hMat] using hRef.2.2.2.2.2.2.2.2.2.2),
    gjlNuJacobianAt_rank_eq_five gjlMassA1Preimage (by simp [gjlMassA1Preimage]) (by simp [gjlMassA1Preimage]) (by simp [gjlMassA1Preimage])
      (fun h3 => hCPImNe (by rw [← hImEq]; simp [gjlInvFormula, h3])) (fun h4 => hCPImNe (by rw [← hImEq]; simp [gjlInvFormula, h4])) h5ne h6ne hNonDeg⟩

/-- **Neutrino-Sector Jacobian Rank Summary:**
Evaluates the neutrino-sector Jacobian (`Matrix.rank = 5`, 4 predictions) directly at the exact
data-compatible NuFIT 6.0 IC24 + DESI `massA1` pre-image (`gjlMassA1Preimage`) and at `gjlWitness`,
contrasting against the generic Majorana seesaw (`rank = 9`, 0 predictions) and scalar-potential-inclusive
UV accounting (`gjlUVNeutrinoMargin 1 = -2 < 0`).
Unobservable seesaw-scale scalar VEVs and quartics are excluded from the neutrino-sector map. -/
theorem unbiased_jacobian_gjl_A1_positive_predictivity :
    GJLComplexSingletRealizes (G := ℤ) ![1, -1, -3] ![2] ∧
    (Matrix.rank (1 : Matrix (Fin 9) (Fin 9) ℚ) = 9 ∧ jacobianPredCount (1 : Matrix (Fin 9) (Fin 9) ℚ) = 0) ∧
    (fderiv ℝ gjlObsMap gjlWitness = matrixRatCLM gjlNuJacobian ∧ Matrix.rank gjlNuJacobian = 5 ∧ jacobianPredCount gjlNuJacobian = 4 ∧ 0 < jacobianPredCount gjlNuJacobian) ∧
    (gjlInvObsMap gjlMassA1Preimage = invObsChart9 massA1 ∧
      MatchesNuFIT60IC24DESI (gjlSeesawMass (gjlDiracD gjlMassA1Preimage) (gjlMajoranaMR gjlMassA1Preimage)) pmnsA1Rephased m1sqA1 m2sqA1 m3sqA1 ∧
      fderiv ℝ gjlInvObsMap gjlMassA1Preimage = matrixRealCLM (gjlNuJacobianAt gjlMassA1Preimage) ∧
      Matrix.rank (gjlNuJacobianAt gjlMassA1Preimage) = 5 ∧ jacobianPredCount (gjlNuJacobianAt gjlMassA1Preimage) = 4 ∧ 0 < jacobianPredCount (gjlNuJacobianAt gjlMassA1Preimage)) ∧
    (gjlUVNeutrinoMargin 1 = -2 ∧ gjlUVNeutrinoMargin 1 < 0) := by
  have hA1 := gjlObsMap_massA1_hasFDerivAt_and_rank_five
  have hNeg : gjlUVNeutrinoMargin 1 = -2 := by
    unfold gjlUVNeutrinoMargin gjlUVTotalParams; rw [derivedMajoranaObsDim_three_exact.2.2.2.2.1, gjl_seesaw_yukawa_majorana_param_count.2.2.2.2.2.1, gjl_extraPotentialBeyondSM_ge_one.1]; norm_num
  exact ⟨gjl_MR_one_complex_singlet_witness.1, ⟨genericMajorana_jacobian_rank_eq_nine.2.2.2.2.1, genericMajorana_jacobian_rank_eq_nine.2.2.2.2.2⟩,
    ⟨gjlObsMap_hasFDerivAt.2, gjlNuJacobian_rank_eq_five.2.1, gjlNuJacobian_rank_eq_five.2.2.2.1, gjlNuJacobian_rank_eq_five.2.2.2.2⟩,
    ⟨hA1.2.1, hA1.2.2.1, hA1.2.2.2.2.2.2.1, hA1.2.2.2.2.2.2.2.2.1, hA1.2.2.2.2.2.2.2.2.2.1, hA1.2.2.2.2.2.2.2.2.2.2⟩, ⟨hNeg, by rw [hNeg]; norm_num⟩⟩

end EverythingIsALie.Gauge.Predictivity