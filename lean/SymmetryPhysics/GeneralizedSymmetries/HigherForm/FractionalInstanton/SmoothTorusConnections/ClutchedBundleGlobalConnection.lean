/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.SmoothTorusConnections.ClutchingCommutation

/-!
# Global `C²` Connections on Clutched Twisted `PSU(N)` Bundles over `T⁴`

This module upgrades the 3-face `SU(2) ↪ SU(N)` clutching construction from a single fundamental-cube
potential to a **global `C²` connection on the clutched principal bundle over `T⁴`**:

1. **`SmoothClutchedSUNConnection`:** Smooth (`C²`), skew-Hermitian, traceless `𝔰𝔲(N)` connections
   on `ℝ⁴` satisfying the exact global twisted boundary condition with the clutched `SU(N)`
   transition functions `clutchedTHooftTransition N _ n k μ` at every `x ∈ ℝ⁴` and `μ, ν ∈ Fin 4`.
2. **`clutchedGlobalConnection`:** Globally `C²` stitched connection continuing `clutchedTHooftPot`
   across all integer translates `m = ⌊x₀⌋ ∈ ℤ` via the integer powers `U_m = U_k^m`:
   `A_ν(x) = A₀_ν(x) - (∂_ν U_m) U_mᴴ - χ(x₀ - m) • U_m ((∂_ν U_k) U_kᴴ) U_mᴴ`.
   Proved to be globally `C²`, skew-Hermitian, traceless, to obey the exact global twisted boundary
   condition for `clutchedTHooftTransition` at every `x ∈ ℝ⁴`, and to agree with `clutchedTHooftPot`
   on `(0, 1)⁴` (hence having exact 4D Chern–Weil charge `Q₀ + k`).
3. **`smooth_clutched_psun_chernWeilIntegral4D_eq`:** By `chernWeil_integral_eq_of_same_twisted_bc`,
   **every** smooth `C²` connection `A : SmoothClutchedSUNConnection N _ n k` on the clutched bundle
   has exact 4D Chern–Weil charge `(psunFracInstanton N t4Form (fluxVecOfTensor n) : ℝ) + (k : ℝ)`
   while the `'t Hooft` flux cocycle `z_{μν}` is unchanged.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections

open Matrix Complex Real MeasureTheory Set
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open SymmetryPhysics.GeneralizedSymmetries.GKKSAnomaly4D
open SymmetryPhysics.Gauge.ChernSimonsWindingBase
open SymmetryPhysics.Gauge.ChernSimonsLevelQuantization
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise _root_.Topology

noncomputable section

/-! ### 1. Global `C²` Connection on the Clutched Bundle `clutchedTHooftTransition` -/

/-- A smooth (`C²`), skew-Hermitian, traceless `𝔰𝔲(N)` connection on `ℝ⁴` satisfying the exact
global twisted boundary condition for the clutched `SU(N)` transition functions
`clutchedTHooftTransition N hN n k μ` at every `x ∈ ℝ⁴` and every `μ, ν ∈ Fin 4`. -/
structure SmoothClutchedSUNConnection (N : ℕ) (hN : 2 ≤ N) (n : THooftFluxTensor) (k : ℤ) where
  A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ
  smooth : ∀ ν, ContDiff ℝ 2 (A ν)
  skewHerm : ∀ ν x, (A ν x)ᴴ = -A ν x
  traceless : ∀ ν x, Matrix.trace (A ν x) = 0
  twisted_bc : ∀ μ ν x,
    A ν (shiftCoord x μ) =
      gaugeTransform4D (clutchedTHooftTransition N hN n k μ)
        (fun y => (clutchedTHooftTransition N hN n k μ y)ᴴ) A ν x

/-- Globally `C²` stitched connection potential on the clutched bundle over `T⁴`, continuing
`clutchedTHooftPot` across all integer translates `m = ⌊x 0⌋ ∈ ℤ`. -/
def clutchedGlobalPot (N : ℕ) (hN : 2 ≤ N) (n : THooftFluxTensor) (k : ℤ) (ν : Fin 4)
    (x : Fin 4 → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  let m : ℤ := ⌊x 0⌋
  let Um := clutchingMap4D N hN (m * k)
  let U1 := clutchingMap4D N hN k
  (constTHooftConnection (by omega) n).A ν x -
    partialDeriv4 Um ν x * (Um x)ᴴ -
    ((clutchCutoff (x 0 - (m : ℝ)) : ℝ) : ℂ) •
      (Um x * (partialDeriv4 U1 ν x * (U1 x)ᴴ) * (Um x)ᴴ)

private lemma contDiff_clutchedGlobalPot_branch {N : ℕ} (hN : 2 ≤ N) (n : THooftFluxTensor)
    (k m : ℤ) (ν : Fin 4) :
    ContDiff ℝ 2 (fun x : Fin 4 → ℝ =>
      (constTHooftConnection (by omega) n).A ν x -
        partialDeriv4 (clutchingMap4D N hN (m * k)) ν x * (clutchingMap4D N hN (m * k) x)ᴴ -
        ((clutchCutoff (x 0 - (m : ℝ)) : ℝ) : ℂ) •
          (clutchingMap4D N hN (m * k) x *
            (partialDeriv4 (clutchingMap4D N hN k) ν x * (clutchingMap4D N hN k x)ᴴ) *
            (clutchingMap4D N hN (m * k) x)ᴴ)) := by
  have hUm3 : ContDiff ℝ 3 (clutchingMap4D N hN (m * k)) := contDiff_clutchingMap4D hN (m * k)
  have hU13 : ContDiff ℝ 3 (clutchingMap4D N hN k) := contDiff_clutchingMap4D hN k
  have hpdUm : ContDiff ℝ 2 (partialDeriv4 (clutchingMap4D N hN (m * k)) ν) :=
    (ContinuousLinearMap.apply ℝ (Matrix (Fin N) (Fin N) ℂ) (Pi.single ν 1)).contDiff.comp
      (hUm3.fderiv_right (by norm_num))
  have hpdU1 : ContDiff ℝ 2 (partialDeriv4 (clutchingMap4D N hN k) ν) :=
    (ContinuousLinearMap.apply ℝ (Matrix (Fin N) (Fin N) ℂ) (Pi.single ν 1)).contDiff.comp
      (hU13.fderiv_right (by norm_num))
  have hadjUm : ContDiff ℝ 2 (fun x => (clutchingMap4D N hN (m * k) x)ᴴ) :=
    (matAdjCLM4 N).contDiff.comp (hUm3.of_le (by norm_num))
  have hadjU1 : ContDiff ℝ 2 (fun x => (clutchingMap4D N hN k x)ᴴ) :=
    (matAdjCLM4 N).contDiff.comp (hU13.of_le (by norm_num))
  have hχ : ContDiff ℝ 2 (fun x : Fin 4 → ℝ => ((clutchCutoff (x 0 - (m : ℝ)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_clutchCutoff.comp ((contDiff_apply ℝ ℝ 0).sub contDiff_const))
  exact (((constTHooftConnection (by omega) n).smooth ν).sub
    (contDiff_mat_mul4 hpdUm hadjUm)).sub
    (hχ.smul (contDiff_mat_mul4
      (contDiff_mat_mul4 (hUm3.of_le (by norm_num)) (contDiff_mat_mul4 hpdU1 hadjU1)) hadjUm))

theorem contDiff_clutchedGlobalPot {N : ℕ} (hN : 2 ≤ N) (n : THooftFluxTensor) (k : ℤ) (ν : Fin 4) :
    ContDiff ℝ 2 (clutchedGlobalPot N hN n k ν) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hint : ∃ m : ℤ, x 0 = (m : ℝ)
  · rcases hint with ⟨m, hm⟩
    have hopen : IsOpen {z : Fin 4 → ℝ | |z 0 - (m : ℝ)| < 1 / 4} :=
      isOpen_lt (continuous_abs.comp ((continuous_apply 0).sub continuous_const)) continuous_const
    have hEv : clutchedGlobalPot N hN n k ν =ᶠ[𝓝 x]
        fun z => (constTHooftConnection (by omega) n).A ν z -
          partialDeriv4 (clutchingMap4D N hN (m * k)) ν z * (clutchingMap4D N hN (m * k) z)ᴴ := by
      filter_upwards [hopen.mem_nhds (by simp [hm])] with z (hz : |z 0 - (m : ℝ)| < 1 / 4)
      have hlt := abs_lt.mp hz
      by_cases hge : (m : ℝ) ≤ z 0
      · have hfl : ⌊z 0⌋ = m := Int.floor_eq_iff.mpr ⟨hge, by linarith⟩
        have hχ : clutchCutoff (z 0 - (m : ℝ)) = 0 := clutchCutoff_zero_of_le (by linarith)
        simp [clutchedGlobalPot, hfl, hχ]
      · have hfl : ⌊z 0⌋ = m - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hχ : clutchCutoff (z 0 - ((m - 1 : ℤ) : ℝ)) = 1 :=
          clutchCutoff_one_of_ge (by push_cast; linarith)
        have hm_eq : m * k = (m - 1) * k + k := by ring
        simp only [clutchedGlobalPot, hfl, hχ, Complex.ofReal_one, one_smul]
        rw [hm_eq, mcRight_add_clutchingMap4D hN ((m - 1) * k) k ν z]
        abel
    have hUm3 : ContDiff ℝ 3 (clutchingMap4D N hN (m * k)) := contDiff_clutchingMap4D hN (m * k)
    have hcd : ContDiff ℝ 2 (fun z => (constTHooftConnection (by omega) n).A ν z -
        partialDeriv4 (clutchingMap4D N hN (m * k)) ν z * (clutchingMap4D N hN (m * k) z)ᴴ) :=
      ((constTHooftConnection (by omega) n).smooth ν).sub
        (contDiff_mat_mul4
          ((ContinuousLinearMap.apply ℝ (Matrix (Fin N) (Fin N) ℂ) (Pi.single ν 1)).contDiff.comp
            (hUm3.fderiv_right (by norm_num)))
          ((matAdjCLM4 N).contDiff.comp (hUm3.of_le (by norm_num))))
    exact hcd.contDiffAt.congr_of_eventuallyEq hEv
  · push Not at hint
    let m : ℤ := ⌊x 0⌋
    have hgt : (m : ℝ) < x 0 := lt_of_le_of_ne (Int.floor_le (x 0)) (fun h => hint m h.symm)
    have hlt : x 0 < (m : ℝ) + 1 := Int.lt_floor_add_one (x 0)
    have hopen : IsOpen {z : Fin 4 → ℝ | (m : ℝ) < z 0 ∧ z 0 < (m : ℝ) + 1} :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const)
    have hEv : clutchedGlobalPot N hN n k ν =ᶠ[𝓝 x]
        fun z => (constTHooftConnection (by omega) n).A ν z -
          partialDeriv4 (clutchingMap4D N hN (m * k)) ν z * (clutchingMap4D N hN (m * k) z)ᴴ -
          ((clutchCutoff (z 0 - (m : ℝ)) : ℝ) : ℂ) •
            (clutchingMap4D N hN (m * k) z *
              (partialDeriv4 (clutchingMap4D N hN k) ν z * (clutchingMap4D N hN k z)ᴴ) *
              (clutchingMap4D N hN (m * k) z)ᴴ) := by
      filter_upwards [hopen.mem_nhds ⟨hgt, hlt⟩] with z ⟨hz1, hz2⟩
      have hfl : ⌊z 0⌋ = m := Int.floor_eq_iff.mpr ⟨hz1.le, hz2⟩
      simp only [clutchedGlobalPot, hfl]
    exact (contDiff_clutchedGlobalPot_branch hN n k m ν).contDiffAt.congr_of_eventuallyEq hEv

/-- **Global Twisted Boundary Condition on the Clutched Bundle (`N ≥ 3`):**
`clutchedGlobalPot` satisfies the exact twisted gauge boundary condition for
`clutchedTHooftTransition N _ n k μ` at EVERY `x ∈ ℝ⁴` and EVERY `μ, ν ∈ Fin 4`! -/
theorem clutchedGlobalPot_twisted_bc {N : ℕ} (hN : 3 ≤ N) (n : THooftFluxTensor) (k : ℤ)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    clutchedGlobalPot N (by omega) n k ν (shiftCoord x μ) =
      gaugeTransform4D
        (clutchedTHooftTransition N (by omega) n k μ)
        (fun y => (clutchedTHooftTransition N (by omega) n k μ y)ᴴ)
        (clutchedGlobalPot N (by omega) n k) ν x := by
  let m : ℤ := ⌊x 0⌋
  let Um := clutchingMap4D N (by omega) (m * k)
  let U1 := clutchingMap4D N (by omega) k
  let A₀ := (constTHooftConnection (N := N) (by omega) n).A
  have hconj_m : ∀ α : Fin 4, thooftTransition N n α x * (partialDeriv4 Um ν x * (Um x)ᴴ) *
      thooftTransitionInv N n α x = partialDeriv4 Um ν x * (Um x)ᴴ := fun α => by
    dsimp only [Um]
    rw [mcRight_clutching_comm_thooft hN n (m * k) α ν x, Matrix.mul_assoc,
      thooftTransition_mul_inv, Matrix.mul_one]
  have hconj_1 : ∀ α : Fin 4, thooftTransition N n α x *
      (Um x * (partialDeriv4 U1 ν x * (U1 x)ᴴ) * (Um x)ᴴ) *
      thooftTransitionInv N n α x =
      Um x * (partialDeriv4 U1 ν x * (U1 x)ᴴ) * (Um x)ᴴ := fun α => by
    have hUm_comm : thooftTransition N n α x * Um x = Um x * thooftTransition N n α x :=
      embedSU2InSUN_comm_thooft hN n α x (periodicHedgehog (m * k) (Fin.tail x))
    have hUmAdj_comm : thooftTransition N n α x * (Um x)ᴴ = (Um x)ᴴ * thooftTransition N n α x := by
      rw [show (Um x)ᴴ = embedSU2InSUN N (by omega) (periodicHedgehog (m * k) (Fin.tail x))ᴴ
        from embedSU2InSUN_conjTranspose (by omega) _]
      exact embedSU2InSUN_comm_thooft hN n α x _
    have hR1_comm : thooftTransition N n α x * (partialDeriv4 U1 ν x * (U1 x)ᴴ) =
        (partialDeriv4 U1 ν x * (U1 x)ᴴ) * thooftTransition N n α x :=
      mcRight_clutching_comm_thooft hN n k α ν x
    calc thooftTransition N n α x * (Um x * (partialDeriv4 U1 ν x * (U1 x)ᴴ) * (Um x)ᴴ) *
          thooftTransitionInv N n α x
        = (thooftTransition N n α x * Um x) * (partialDeriv4 U1 ν x * (U1 x)ᴴ) * (Um x)ᴴ *
            thooftTransitionInv N n α x := by simp only [Matrix.mul_assoc]
      _ = Um x * (thooftTransition N n α x * (partialDeriv4 U1 ν x * (U1 x)ᴴ)) * (Um x)ᴴ *
            thooftTransitionInv N n α x := by rw [hUm_comm]; simp only [Matrix.mul_assoc]
      _ = Um x * (partialDeriv4 U1 ν x * (U1 x)ᴴ) * (thooftTransition N n α x * (Um x)ᴴ) *
            thooftTransitionInv N n α x := by rw [hR1_comm]; simp only [Matrix.mul_assoc]
      _ = Um x * (partialDeriv4 U1 ν x * (U1 x)ᴴ) * (Um x)ᴴ *
            (thooftTransition N n α x * thooftTransitionInv N n α x) := by
            rw [hUmAdj_comm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [thooftTransition_mul_inv, Matrix.mul_one]
  refine Fin.cases ?_ (fun i => ?_) μ
  · -- μ = 0: shift x₀ ↦ x₀ + 1 advances m = ⌊x₀⌋ to m + 1 and applies Ω'_0 = U₁ · Ω₀
    have hbc0 := (constTHooftConnection (N := N) (by omega) n).twisted_bc 0 ν x
    have hΩ_adj := thooftTransition_adj_eq_inv (by omega : 1 ≤ N) n 0 x
    have hΩ_mul := thooftTransition_mul_inv N n 0 x
    have hfl1 : ⌊shiftCoord x 0 0⌋ = m + 1 := by
      simp only [shiftCoord, Function.update_self, m, Int.floor_add_one]
    have hfrac : shiftCoord x 0 0 - ((m + 1 : ℤ) : ℝ) = x 0 - (m : ℝ) := by
      simp only [shiftCoord, Function.update_self]; push_cast; ring
    have hU1_comm_Ω : thooftTransition N n 0 x * U1 x = U1 x * thooftTransition N n 0 x :=
      embedSU2InSUN_comm_thooft hN n 0 x (periodicHedgehog k (Fin.tail x))
    have hU1_comm_ΩInv : thooftTransitionInv N n 0 x * U1 x = U1 x * thooftTransitionInv N n 0 x :=
      clutchingMap4D_comm_thooftInv hN n k 0 x
    have hU1_comm_A0 : A₀ ν x * U1 x = U1 x * A₀ ν x :=
      clutchingMap4D_comm_constA hN n k ν x
    have hU1_comm_dΩ : partialDeriv4 (thooftTransition N n 0) ν x * U1 x =
        U1 x * partialDeriv4 (thooftTransition N n 0) ν x :=
      clutchingMap4D_comm_dThooft hN n k 0 ν x
    have hU1_inv : U1 x * (U1 x)ᴴ = 1 :=
      (clutchingMap4D_unitary (N := N) (by omega) k x).1
    have hpd_per : ∀ a : ℤ, partialDeriv4 (clutchingMap4D N (by omega) a) ν (shiftCoord x 0) =
        partialDeriv4 (clutchingMap4D N (by omega) a) ν x := fun a => by
      have hf : (fun y => clutchingMap4D N (by omega) a (shiftCoord y 0)) =
          clutchingMap4D N (by omega) a := funext (clutchingMap4D_periodic' (by omega) a 0)
      rw [← partialDeriv4_shiftCoord, hf]
    have htr0 : clutchedTHooftTransition N (by omega) n k 0 =
        fun y => U1 y * thooftTransition N n 0 y := by
      funext y; simp [clutchedTHooftTransition, U1]
    have hpd_tr0 : partialDeriv4 (clutchedTHooftTransition N (by omega) n k 0) ν x =
        partialDeriv4 U1 ν x * thooftTransition N n 0 x +
        U1 x * partialDeriv4 (thooftTransition N n 0) ν x := by
      rw [htr0]
      exact partialDeriv4_mat_mul ((contDiff_clutchingMap4D (by omega) k).differentiable (by norm_num) x)
        ((contDiff_thooftTransition N n 0).differentiable (by norm_num) x) ν
    unfold gaugeTransform4D at hbc0 ⊢
    rw [hpd_tr0, htr0]; dsimp only
    rw [Matrix.conjTranspose_mul, hΩ_adj]
    unfold clutchedGlobalPot; dsimp only
    rw [hfl1, hfrac, hbc0]
    simp only [clutchingMap4D_periodic', hpd_per]
    have hm1 : (m + 1) * k = k + m * k := by ring
    rw [hm1, mcRight_add_clutchingMap4D (by omega) k (m * k) ν x,
      clutchingMap4D_add (by omega) k (m * k) x, Matrix.conjTranspose_mul]
    have htermA : U1 x * thooftTransition N n 0 x * A₀ ν x *
        (thooftTransitionInv N n 0 x * (U1 x)ᴴ) =
        thooftTransition N n 0 x * A₀ ν x * thooftTransitionInv N n 0 x := by
      calc U1 x * thooftTransition N n 0 x * A₀ ν x * (thooftTransitionInv N n 0 x * (U1 x)ᴴ)
          = thooftTransition N n 0 x * (U1 x * A₀ ν x) * (thooftTransitionInv N n 0 x * (U1 x)ᴴ) := by
              rw [← hU1_comm_Ω]; simp only [Matrix.mul_assoc]
        _ = thooftTransition N n 0 x * A₀ ν x * (U1 x * thooftTransitionInv N n 0 x) * (U1 x)ᴴ := by
              rw [← hU1_comm_A0]; simp only [Matrix.mul_assoc]
        _ = thooftTransition N n 0 x * A₀ ν x * thooftTransitionInv N n 0 x * (U1 x * (U1 x)ᴴ) := by
              rw [← hU1_comm_ΩInv]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU1_inv, Matrix.mul_one]
    have htermD1 : partialDeriv4 U1 ν x * thooftTransition N n 0 x *
        (thooftTransitionInv N n 0 x * (U1 x)ᴴ) = partialDeriv4 U1 ν x * (U1 x)ᴴ := by
      calc partialDeriv4 U1 ν x * thooftTransition N n 0 x *
            (thooftTransitionInv N n 0 x * (U1 x)ᴴ)
          = partialDeriv4 U1 ν x * (thooftTransition N n 0 x * thooftTransitionInv N n 0 x) *
              (U1 x)ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hΩ_mul, Matrix.mul_one]
    have htermD2 : U1 x * partialDeriv4 (thooftTransition N n 0) ν x *
        (thooftTransitionInv N n 0 x * (U1 x)ᴴ) =
        partialDeriv4 (thooftTransition N n 0) ν x * thooftTransitionInv N n 0 x := by
      calc U1 x * partialDeriv4 (thooftTransition N n 0) ν x *
            (thooftTransitionInv N n 0 x * (U1 x)ᴴ)
          = partialDeriv4 (thooftTransition N n 0) ν x * (U1 x * thooftTransitionInv N n 0 x) *
              (U1 x)ᴴ := by rw [← hU1_comm_dΩ]; simp only [Matrix.mul_assoc]
        _ = partialDeriv4 (thooftTransition N n 0) ν x * thooftTransitionInv N n 0 x *
              (U1 x * (U1 x)ᴴ) := by rw [← hU1_comm_ΩInv]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU1_inv, Matrix.mul_one]
    have htermM : U1 x * thooftTransition N n 0 x * (partialDeriv4 Um ν x * (Um x)ᴴ) *
        (thooftTransitionInv N n 0 x * (U1 x)ᴴ) =
        U1 x * (partialDeriv4 Um ν x * (Um x)ᴴ) * (U1 x)ᴴ := by
      calc U1 x * thooftTransition N n 0 x * (partialDeriv4 Um ν x * (Um x)ᴴ) *
            (thooftTransitionInv N n 0 x * (U1 x)ᴴ)
          = U1 x * (thooftTransition N n 0 x * (partialDeriv4 Um ν x * (Um x)ᴴ) *
              thooftTransitionInv N n 0 x) * (U1 x)ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hconj_m 0]
    have htermC : U1 x * thooftTransition N n 0 x *
        (Um x * (partialDeriv4 U1 ν x * (U1 x)ᴴ) * (Um x)ᴴ) *
        (thooftTransitionInv N n 0 x * (U1 x)ᴴ) =
        U1 x * (Um x * (partialDeriv4 U1 ν x * (U1 x)ᴴ) * (Um x)ᴴ) * (U1 x)ᴴ := by
      calc U1 x * thooftTransition N n 0 x *
            (Um x * (partialDeriv4 U1 ν x * (U1 x)ᴴ) * (Um x)ᴴ) *
            (thooftTransitionInv N n 0 x * (U1 x)ᴴ)
          = U1 x * (thooftTransition N n 0 x *
              (Um x * (partialDeriv4 U1 ν x * (U1 x)ᴴ) * (Um x)ᴴ) *
              thooftTransitionInv N n 0 x) * (U1 x)ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hconj_1 0]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    dsimp only [A₀, Um, U1, m] at htermA htermD1 htermD2 htermM htermC
    rw [htermA, htermD1, htermD2, htermM, htermC]
    simp only [Matrix.mul_assoc, m]
    abel
  · -- μ = i.succ: spatial shift leaves x₀ unchanged and commutes with U_m, U_1
    have hbc0 := (constTHooftConnection (N := N) (by omega) n).twisted_bc i.succ ν x
    have hΩ_adj := thooftTransition_adj_eq_inv (by omega : 1 ≤ N) n i.succ x
    have hx0 : shiftCoord x i.succ 0 = x 0 := by
      simp [shiftCoord, Function.update_of_ne (Fin.succ_ne_zero i).symm]
    have hpd_per : ∀ a : ℤ, partialDeriv4 (clutchingMap4D N (by omega) a) ν (shiftCoord x i.succ) =
        partialDeriv4 (clutchingMap4D N (by omega) a) ν x := fun a => by
      have hf : (fun y => clutchingMap4D N (by omega) a (shiftCoord y i.succ)) =
          clutchingMap4D N (by omega) a := funext (clutchingMap4D_periodic' (by omega) a i.succ)
      rw [← partialDeriv4_shiftCoord, hf]
    have htr_i : clutchedTHooftTransition N (by omega) n k i.succ = thooftTransition N n i.succ := by
      funext y; simp [clutchedTHooftTransition, Fin.succ_ne_zero]
    unfold gaugeTransform4D at hbc0 ⊢
    rw [htr_i]; dsimp only; rw [hΩ_adj]
    unfold clutchedGlobalPot; dsimp only
    rw [hx0, hbc0]
    simp only [clutchingMap4D_periodic', hpd_per, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    have hcm := hconj_m i.succ
    have hc1 := hconj_1 i.succ
    dsimp only [Um, U1, m] at hcm hc1
    rw [hcm, hc1]
    abel

/-- Concrete global `C²` witness connection `clutchedGlobalConnection` on the clutched `SU(N)`
bundle with transitions `clutchedTHooftTransition N _ n k` (`N ≥ 3`, any `'t Hooft` flux `n`,
any clutching degree `k : ℤ`). -/
def clutchedGlobalConnection {N : ℕ} (hN : 3 ≤ N) (n : THooftFluxTensor) (k : ℤ) :
    SmoothClutchedSUNConnection N (by omega) n k where
  A := clutchedGlobalPot N (by omega) n k
  smooth := contDiff_clutchedGlobalPot (by omega) n k
  skewHerm ν x := by
    unfold clutchedGlobalPot; dsimp only
    set m : ℤ := ⌊x 0⌋
    have hA0 := (constTHooftConnection (N := N) (by omega) n).skewHerm ν x
    have hRm := mcRight_clutching_skewHerm (N := N) (by omega) (m * k) ν x
    have hR1 := mcRight_clutching_skewHerm (N := N) (by omega) k ν x
    have hC1 : (clutchingMap4D N (by omega) (m * k) x *
        (partialDeriv4 (clutchingMap4D N (by omega) k) ν x * (clutchingMap4D N (by omega) k x)ᴴ) *
        (clutchingMap4D N (by omega) (m * k) x)ᴴ)ᴴ =
        -(clutchingMap4D N (by omega) (m * k) x *
          (partialDeriv4 (clutchingMap4D N (by omega) k) ν x * (clutchingMap4D N (by omega) k x)ᴴ) *
          (clutchingMap4D N (by omega) (m * k) x)ᴴ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hR1, Matrix.neg_mul, Matrix.mul_neg]
      simp only [Matrix.mul_assoc]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hA0, hRm, hC1, smul_neg]
    abel
  traceless ν x := by
    unfold clutchedGlobalPot
    set m : ℤ := ⌊x 0⌋
    have hA0 := (constTHooftConnection (N := N) (by omega) n).traceless ν x
    have hTm := mcRight_clutching_trace (N := N) (by omega) (m * k) ν x
    have hT1 := mcRight_clutching_trace (N := N) (by omega) k ν x
    have hconjT : Matrix.trace (clutchingMap4D N (by omega) (m * k) x *
        (partialDeriv4 (clutchingMap4D N (by omega) k) ν x * (clutchingMap4D N (by omega) k x)ᴴ) *
        (clutchingMap4D N (by omega) (m * k) x)ᴴ) = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        (clutchingMap4D_unitary (N := N) (by omega) (m * k) x).2, Matrix.one_mul, hT1]
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, hA0, hTm, hconjT, smul_zero,
      sub_zero, sub_zero]
  twisted_bc := clutchedGlobalPot_twisted_bc hN n k

/-! ### 2. All Smooth `C²` Connections on the Clutched Bundle Have Exact Charge `Q₀ + k` -/

lemma chernWeilIntegral4D_clutchedGlobalPot {N : ℕ} (hN : 3 ≤ N) (n : THooftFluxTensor) (k : ℤ) :
    chernWeilIntegral4D (clutchedGlobalPot N (by omega) n k) =
      (psunFracInstanton N t4Form (fluxVecOfTensor n) : ℝ) + (k : ℝ) := by
  have heq_open : ∀ x ∈ Set.univ.pi (fun _ : Fin 4 => Ioo (0 : ℝ) 1),
      ∀ μ ν : Fin 4,
        ymCurvature (clutchedGlobalPot N (by omega) n k) μ ν x =
          ymCurvature (clutchedTHooftPot N (by omega) n k) μ ν x := by
    intro x hx μ ν
    have hopen : IsOpen (Set.univ.pi fun _ : Fin 4 => Ioo (0 : ℝ) 1) :=
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hEv : ∀ α : Fin 4,
        clutchedGlobalPot N (by omega) n k α =ᶠ[𝓝 x] clutchedTHooftPot N (by omega) n k α := fun α => by
      filter_upwards [hopen.mem_nhds hx] with z hz
      have hfl : ⌊z 0⌋ = 0 := Int.floor_eq_iff.mpr
        ⟨by simpa using (hz 0 trivial).1.le, by simpa using (hz 0 trivial).2⟩
      unfold clutchedGlobalPot clutchedTHooftPot
      simp only [hfl, zero_mul, Int.cast_zero, sub_zero]
      have h0 : clutchingMap4D N (by omega) 0 = fun _ => 1 := funext (clutchingMap4D_zero (by omega))
      rw [h0, partialDeriv4_const]
      simp
    have hpd : ∀ α β : Fin 4,
        partialDeriv4 (clutchedGlobalPot N (by omega) n k α) β x =
          partialDeriv4 (clutchedTHooftPot N (by omega) n k α) β x := fun α β => by
      unfold partialDeriv4
      exact congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ => L (Pi.single β 1))
        (Filter.EventuallyEq.fderiv_eq (hEv α))
    unfold ymCurvature
    rw [hpd ν μ, hpd μ ν, (hEv μ).self_of_nhds, (hEv ν).self_of_nhds]
  have hIcc_Ioo : (Set.univ.pi fun _ : Fin 4 => Ioo (0 : ℝ) 1) =ᵐ[volume] unitCube4 := by
    have hsub : (Set.univ.pi fun _ : Fin 4 => Ioo (0 : ℝ) 1) ⊆ unitCube4 :=
      Set.pi_mono fun _ _ => Ioo_subset_Icc_self
    have hdiff : volume (unitCube4 \ (Set.univ.pi fun _ : Fin 4 => Ioo (0 : ℝ) 1)) = 0 := by
      have hvol1 : volume unitCube4 = 1 := by
        unfold unitCube4; rw [MeasureTheory.volume_pi_pi]; simp [Real.volume_Icc]
      have hvol2 : volume (Set.univ.pi fun _ : Fin 4 => Ioo (0 : ℝ) 1) = 1 := by
        rw [MeasureTheory.volume_pi_pi]; simp [Real.volume_Ioo]
      rw [measure_sdiff hsub (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet
        (by rw [hvol2]; exact ENNReal.one_ne_top), hvol1, hvol2, tsub_self]
    exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hdiff⟩
  let f1 : (Fin 4 → ℝ) → ℝ := fun x =>
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℝ) *
        (Matrix.trace (ymCurvature (clutchedGlobalPot N (by omega) n k) μ ν x *
          ymCurvature (clutchedGlobalPot N (by omega) n k) ρ σ x)).re
  let f2 : (Fin 4 → ℝ) → ℝ := fun x =>
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℝ) *
        (Matrix.trace (ymCurvature (clutchedTHooftPot N (by omega) n k) μ ν x *
          ymCurvature (clutchedTHooftPot N (by omega) n k) ρ σ x)).re
  have hint_eq : chernWeilIntegral4D (clutchedGlobalPot N (by omega) n k) =
      chernWeilIntegral4D (clutchedTHooftPot N (by omega) n k) := by
    unfold chernWeilIntegral4D
    apply congrArg ((1 / (32 * π ^ 2)) * ·)
    have h1 : ∫ x in (Set.univ.pi fun _ : Fin 4 => Ioo (0 : ℝ) 1), f1 x = ∫ x in unitCube4, f1 x :=
      MeasureTheory.setIntegral_congr_set hIcc_Ioo
    have h2 : ∫ x in (Set.univ.pi fun _ : Fin 4 => Ioo (0 : ℝ) 1), f2 x = ∫ x in unitCube4, f2 x :=
      MeasureTheory.setIntegral_congr_set hIcc_Ioo
    have h12 : ∫ x in (Set.univ.pi fun _ : Fin 4 => Ioo (0 : ℝ) 1), f1 x =
        ∫ x in (Set.univ.pi fun _ : Fin 4 => Ioo (0 : ℝ) 1), f2 x := by
      refine MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
        fun x hx => ?_
      dsimp only [f1, f2]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [heq_open x hx μ ν, heq_open x hx ρ σ]
    exact h1.symm.trans (h12.trans h2)
  rw [hint_eq, chernWeilIntegral4D_clutchedTHooftPot hN n k]

/-- **All-Smooth-Connection Integer Clutching Theorem on `T⁴` (`N ≥ 3`, any `'t Hooft` flux `n`, any `k : ℤ`):**
For EVERY smooth `C²` connection `A : SmoothClutchedSUNConnection N _ n k` on the clutched bundle
whose `x₀`-face transition function differs from the `'t Hooft` transition by the proved degree-`k`
smooth periodic map `periodicHedgehog k : T³ → SU(2) ↪ SU(N)` (leaving the `'t Hooft` flux cocycle
`z_{μν}` unchanged), the exact 4D Chern–Weil charge shifts by exactly `k ∈ ℤ`:
`chernWeilIntegral4D A.A = (psunFracInstanton N t4Form (fluxVecOfTensor n) : ℝ) + (k : ℝ)`. -/
theorem smooth_clutched_psun_chernWeilIntegral4D_eq {N : ℕ} (hN : 3 ≤ N)
    (n : THooftFluxTensor) (k : ℤ) (A : SmoothClutchedSUNConnection N (by omega) n k) :
    chernWeilIntegral4D A.A =
      (psunFracInstanton N t4Form (fluxVecOfTensor n) : ℝ) + (k : ℝ) := by
  let A₀ := clutchedGlobalConnection hN n k
  have hΩ_inv : ∀ μ y, clutchedTHooftTransition N (by omega) n k μ y *
      (clutchedTHooftTransition N (by omega) n k μ y)ᴴ = 1 := fun μ y =>
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp
      ((clutchedTHooftTransition_cocycle hN n k).1 μ y)).1
  have hΩ_c2 : ∀ μ, ContDiff ℝ 2 (clutchedTHooftTransition N (by omega) n k μ) := fun μ => by
    refine Fin.cases ?_ (fun i => ?_) μ
    · have hfn : clutchedTHooftTransition N (by omega) n k 0 =
          fun y => clutchingMap4D N (by omega) k y * thooftTransition N n 0 y := by
        funext y; simp [clutchedTHooftTransition]
      rw [hfn]
      exact contDiff_mat_mul4 ((contDiff_clutchingMap4D (by omega) k).of_le (by norm_num))
        (contDiff_thooftTransition N n 0)
    · have hfn : clutchedTHooftTransition N (by omega) n k i.succ =
          thooftTransition N n i.succ := by
        funext y; simp [clutchedTHooftTransition, Fin.succ_ne_zero]
      rw [hfn]; exact contDiff_thooftTransition N n i.succ
  have hΩInv_c2 : ∀ μ, ContDiff ℝ 2 (fun y => (clutchedTHooftTransition N (by omega) n k μ y)ᴴ) :=
    fun μ => (matAdjCLM4 N).contDiff.comp (hΩ_c2 μ)
  have heqC := chernWeil_integral_eq_of_same_twisted_bc
    (Ω := clutchedTHooftTransition N (by omega) n k)
    (ΩInv := fun μ y => (clutchedTHooftTransition N (by omega) n k μ y)ᴴ)
    (A₀ := A₀.A) (A₁ := A.A) hΩ_inv hΩ_c2 hΩInv_c2 A₀.smooth A.smooth A₀.twisted_bc A.twisted_bc
  rw [chernWeilIntegral4D_eq_re_complex A.smooth,
    show chernWeilIntegral4DComplex A.A = chernWeilIntegral4DComplex A₀.A by
      unfold chernWeilIntegral4DComplex; rw [heqC],
    ← chernWeilIntegral4D_eq_re_complex A₀.smooth]
  exact chernWeilIntegral4D_clutchedGlobalPot hN n k

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
