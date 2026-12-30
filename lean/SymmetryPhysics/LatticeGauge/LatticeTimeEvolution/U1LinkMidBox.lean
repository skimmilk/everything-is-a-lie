/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.LinkMidAlgebra
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.U1BulkProperties

/-!
# Finite-Box Link-Midpoint Geometry & Reflection for 4D Compact `U(1)` Villain

Sets up the link-midpoint time-symmetric 4D free-boundary boxes
`u1LinkMidLo n = ![-(n+1), -(n+1), -(n+1), -n]`,
`u1LinkMidL n = ![2*(n+1)+1, 2*(n+1)+1, 2*(n+1)+1, 2*(n+1)]`
reflecting across `t = 1/2` (`t_box ↦ (2n + 1) - t_box`), proving:

1. **Exhaustion & Convergence (`isExhaustionU1_linkMidBox`, `tendsto_u1BoxState_u1LinkMidBox`):**
   `u1BoxState (u1LinkMidLo n) (u1LinkMidL n) β F → u1BulkState β F` for every `β > 0` and
   `F : U1LocalObs`.
2. **Exact Link-Midpoint Reflection & Plaquette Equivariance (`reflectU1LinkMidCell`,
   `reflectU1LinkMidConfig`, `boxPlaqAngle_reflectU1LinkMidConfig`, `evalU1ObsBox_linkMidReflect`).**
-/

namespace SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

open scoped Real ENNReal BigOperators
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. Link-Midpoint Symmetric Boxes & Convergence to `u1BulkState` -/

/-- Lower corner `(-(n+1), -(n+1), -(n+1), -n)` of the `U(1)` link-midpoint symmetric box. -/
def u1LinkMidLo (n : ℕ) (ρ : Fin 4) : ℤ := if ρ = 3 then -(n : ℤ) else -((n + 1 : ℕ) : ℤ)

/-- Dimensions `(2*(n+1)+1, 2*(n+1)+1, 2*(n+1)+1, 2*(n+1))` of the `U(1)` link-midpoint box. -/
def u1LinkMidL (n : ℕ) (ρ : Fin 4) : ℕ := if ρ = 3 then 2 * n + 2 else 2 * n + 3

@[simp] lemma u1LinkMidLo_three (n : ℕ) : u1LinkMidLo n 3 = -(n : ℤ) := rfl
@[simp] lemma u1LinkMidLo_ne_three (n : ℕ) {ρ : Fin 4} (h : ρ ≠ 3) :
    u1LinkMidLo n ρ = -((n + 1 : ℕ) : ℤ) := if_neg h
@[simp] lemma u1LinkMidL_three (n : ℕ) : u1LinkMidL n 3 = 2 * n + 2 := rfl
@[simp] lemma u1LinkMidL_ne_three (n : ℕ) {ρ : Fin 4} (h : ρ ≠ 3) :
    u1LinkMidL n ρ = 2 * n + 3 := if_neg h

lemma isExhaustionU1_linkMidBox : IsExhaustionU1 u1LinkMidLo u1LinkMidL := by
  intro lo₀ L₀
  let N : ℕ := (Finset.univ : Finset (Fin 4)).sup fun μ =>
    max (-lo₀ μ).toNat (lo₀ μ + (L₀ μ : ℤ)).toNat
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn μ => ?_⟩
  have hM : max (-lo₀ μ).toNat (lo₀ μ + (L₀ μ : ℤ)).toNat ≤ N :=
    Finset.le_sup (f := fun σ : Fin 4 => max (-lo₀ σ).toNat (lo₀ σ + (L₀ σ : ℤ)).toNat)
      (Finset.mem_univ μ)
  by_cases h : μ = 3
  · subst h; simp only [u1LinkMidLo_three, u1LinkMidL_three]; omega
  · simp only [u1LinkMidLo_ne_three n h, u1LinkMidL_ne_three n h]; omega

lemma tendsto_u1BoxState_u1LinkMidBox {β : ℝ} (hβ : 0 < β) (F : U1LocalObs) :
    Tendsto (fun n => u1BoxState (u1LinkMidLo n) (u1LinkMidL n) β F) atTop
      (nhds (u1BulkState β F)) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [u1BoxState_zero]
  | add a b iha ihb => simp_rw [u1BoxState_add _ _ hβ, map_add]; exact iha.add ihb
  | single J c =>
    have hS : u1BulkState β (AddMonoidAlgebra.single J c) = c * (u1BulkWilson β J : ℂ) := by
      have hEq : AddMonoidAlgebra.single J c = c • u1WilsonObs J := by
        rw [u1WilsonObs, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hEq, map_smul, u1BulkState_wilson, smul_eq_mul]
    rw [hS]
    obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_current J.1
    have hLim : Tendsto (fun n => c * (u1CurrentBoxExpect (u1LinkMidLo n) (u1LinkMidL n) J.1 β : ℂ))
        atTop (nhds (c * (u1BulkWilson β J : ℂ))) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_u1CurrentBoxExpect_arbitrary_exhaustion u1LinkMidLo u1LinkMidL
          isExhaustionU1_linkMidBox J hβ)).const_mul c
    refine hLim.congr' ?_
    filter_upwards [isExhaustionU1_linkMidBox lo₀ L₀] with n hLe
    have hIn : CurrentInBoxU1 (u1LinkMidLo n) (u1LinkMidL n) J.1 := currentInBoxU1_mono hLe hIn₀
    rw [u1BoxState_single, u1CurrentBoxExpect, if_pos hIn, ← boxVillainWilsonExpect_eq_ofReal]

/-! ### 2. Finite-Box Link-Midpoint Reflection & Plaquette Equivariance -/

section BoxLinkMidU1

variable (n : ℕ)

/-- Site reflection `k ↦ 2n + 1 - k` on `BoxVertex (u1LinkMidL n)`. -/
def reflectU1LinkMidVertex (x : BoxVertex (u1LinkMidL n)) : BoxVertex (u1LinkMidL n) :=
  Function.update x 3 ⟨2 * n + 1 - (x 3).val, by have h : (x 3).val < 2 * n + 2 := (x 3).isLt; show 2 * n + 1 - (x 3).val < 2 * n + 2; omega⟩

/-- Temporal-cell base reflection `k ↦ 2n - k` for `k + 1 < 2n + 2`. -/
def reflectU1LinkMidTimeVertex (x : BoxVertex (u1LinkMidL n)) (ht : (x 3).val + 1 < u1LinkMidL n 3) :
    BoxVertex (u1LinkMidL n) :=
  Function.update x 3 ⟨2 * n - (x 3).val, by have h : (x 3).val + 1 < 2 * n + 2 := ht; show 2 * n - (x 3).val < 2 * n + 2; omega⟩

@[simp] lemma reflectU1LinkMidVertex_three (x : BoxVertex (u1LinkMidL n)) :
    (reflectU1LinkMidVertex n x 3).val = 2 * n + 1 - (x 3).val := by
  unfold reflectU1LinkMidVertex; rw [Function.update_self]

@[simp] lemma reflectU1LinkMidVertex_ne (x : BoxVertex (u1LinkMidL n)) {ρ : Fin 4} (h : ρ ≠ 3) :
    reflectU1LinkMidVertex n x ρ = x ρ := Function.update_of_ne h _ x

@[simp] lemma reflectU1LinkMidTimeVertex_three (x : BoxVertex (u1LinkMidL n))
    (ht : (x 3).val + 1 < u1LinkMidL n 3) :
    (reflectU1LinkMidTimeVertex n x ht 3).val = 2 * n - (x 3).val := by
  unfold reflectU1LinkMidTimeVertex; rw [Function.update_self]

@[simp] lemma reflectU1LinkMidTimeVertex_ne (x : BoxVertex (u1LinkMidL n))
    (ht : (x 3).val + 1 < u1LinkMidL n 3) {ρ : Fin 4} (h : ρ ≠ 3) :
    reflectU1LinkMidTimeVertex n x ht ρ = x ρ := Function.update_of_ne h _ x

private lemma reflectU1LinkMidVertex_invol (x : BoxVertex (u1LinkMidL n)) :
    reflectU1LinkMidVertex n (reflectU1LinkMidVertex n x) = x := by
  funext ρ; by_cases h : ρ = 3
  · subst h; apply Fin.ext; simp only [reflectU1LinkMidVertex_three]
    have hlt : (x 3).val < 2 * n + 2 := (x 3).isLt; omega
  · simp [h]

private lemma reflectU1LinkMidTimeVertex_lt (x : BoxVertex (u1LinkMidL n))
    (ht : (x 3).val + 1 < u1LinkMidL n 3) :
    (reflectU1LinkMidTimeVertex n x ht 3).val + 1 < u1LinkMidL n 3 := by
  rw [reflectU1LinkMidTimeVertex_three]
  have hlt : (x 3).val + 1 < 2 * n + 2 := ht
  show 2 * n - (x 3).val + 1 < 2 * n + 2; omega

private lemma reflectU1LinkMidTimeVertex_invol (x : BoxVertex (u1LinkMidL n))
    (ht : (x 3).val + 1 < u1LinkMidL n 3) :
    reflectU1LinkMidTimeVertex n (reflectU1LinkMidTimeVertex n x ht)
      (reflectU1LinkMidTimeVertex_lt n x ht) = x := by
  funext ρ; by_cases h : ρ = 3
  · subst h; apply Fin.ext; simp only [reflectU1LinkMidTimeVertex_three]
    have hlt : (x 3).val + 1 < 2 * n + 2 := ht; omega
  · simp [h]

/-- Link-midpoint reflection on box `k`-cells (`k = 1, 2`). -/
def reflectU1LinkMidCell {k : ℕ} (c : BoxCell (u1LinkMidL n) k) : BoxCell (u1LinkMidL n) k :=
  if h3 : (3 : Fin 4) ∈ c.1.1.1 then
    ⟨(c.1.1, reflectU1LinkMidTimeVertex n c.1.2 (c.2 3 h3)), fun μ hμ => by
      by_cases hμ3 : μ = 3
      · subst hμ3; exact reflectU1LinkMidTimeVertex_lt n c.1.2 (c.2 3 h3)
      · dsimp only; rw [reflectU1LinkMidTimeVertex_ne n _ _ hμ3]; exact c.2 μ hμ⟩
  else
    ⟨(c.1.1, reflectU1LinkMidVertex n c.1.2), fun μ hμ => by
      have hμ3 : μ ≠ 3 := fun h => h3 (h ▸ hμ)
      dsimp only; rw [reflectU1LinkMidVertex_ne n _ hμ3]; exact c.2 μ hμ⟩

@[simp] lemma reflectU1LinkMidCell_dir {k : ℕ} (c : BoxCell (u1LinkMidL n) k) :
    (reflectU1LinkMidCell n c).1.1 = c.1.1 := by unfold reflectU1LinkMidCell; split_ifs <;> rfl

lemma reflectU1LinkMidCell_val_three_of_mem {k : ℕ} {c : BoxCell (u1LinkMidL n) k}
    (h3 : (3 : Fin 4) ∈ c.1.1.1) :
    ((reflectU1LinkMidCell n c).1.2 3).val = 2 * n - (c.1.2 3).val := by
  unfold reflectU1LinkMidCell; rw [dif_pos h3]; exact reflectU1LinkMidTimeVertex_three n c.1.2 (c.2 3 h3)

lemma reflectU1LinkMidCell_val_ne_of_mem {k : ℕ} {c : BoxCell (u1LinkMidL n) k}
    (h3 : (3 : Fin 4) ∈ c.1.1.1) {ρ : Fin 4} (hρ : ρ ≠ 3) :
    ((reflectU1LinkMidCell n c).1.2 ρ).val = (c.1.2 ρ).val := by
  unfold reflectU1LinkMidCell; rw [dif_pos h3]; simp [hρ]

lemma reflectU1LinkMidCell_val_three_of_notMem {k : ℕ} {c : BoxCell (u1LinkMidL n) k}
    (h3 : (3 : Fin 4) ∉ c.1.1.1) :
    ((reflectU1LinkMidCell n c).1.2 3).val = 2 * n + 1 - (c.1.2 3).val := by
  unfold reflectU1LinkMidCell; rw [dif_neg h3]; exact reflectU1LinkMidVertex_three n _

lemma reflectU1LinkMidCell_val_ne_of_notMem {k : ℕ} {c : BoxCell (u1LinkMidL n) k}
    (h3 : (3 : Fin 4) ∉ c.1.1.1) {ρ : Fin 4} (hρ : ρ ≠ 3) :
    ((reflectU1LinkMidCell n c).1.2 ρ).val = (c.1.2 ρ).val := by
  unfold reflectU1LinkMidCell; rw [dif_neg h3]; simp [hρ]

lemma reflectU1LinkMidCell_invol {k : ℕ} (c : BoxCell (u1LinkMidL n) k) :
    reflectU1LinkMidCell n (reflectU1LinkMidCell n c) = c := by
  by_cases h3 : (3 : Fin 4) ∈ c.1.1.1
  · refine boxCell_ext (by simp [reflectU1LinkMidCell_dir]) fun ρ => ?_
    unfold reflectU1LinkMidCell; simp only [dif_pos h3]
    exact congrArg Fin.val (congrFun (reflectU1LinkMidTimeVertex_invol n c.1.2 (c.2 3 h3)) ρ)
  · refine boxCell_ext (by simp [reflectU1LinkMidCell_dir]) fun ρ => ?_
    unfold reflectU1LinkMidCell; simp only [dif_neg h3]
    exact congrArg Fin.val (congrFun (reflectU1LinkMidVertex_invol n c.1.2) ρ)

lemma embedBoxCell1_reflectU1LinkMidCell (c : BoxCell (u1LinkMidL n) 1) :
    embedBoxCell1 (u1LinkMidLo n) (reflectU1LinkMidCell n c) =
      linkMidReflectLinkZ4 (embedBoxCell1 (u1LinkMidLo n) c) := by
  have hDirIff : (3 : Fin 4) ∈ c.1.1.1 ↔ dir1Equiv.symm c.1.1 = 3 := by
    have hEq : ({dir1Equiv.symm c.1.1} : Finset (Fin 4)) = c.1.1.1 :=
      congrArg Subtype.val (dir1Equiv.apply_symm_apply c.1.1)
    rw [← hEq, Finset.mem_singleton, eq_comm]
  unfold embedBoxCell1 linkMidReflectLinkZ4
  by_cases h3 : (3 : Fin 4) ∈ c.1.1.1
  · have h3' : dir1Equiv.symm c.1.1 = 3 := hDirIff.mp h3
    rw [reflectU1LinkMidCell_dir, h3', if_pos rfl]
    refine Prod.ext rfl (funext fun ρ => ?_)
    dsimp only
    by_cases hρ : ρ = 3
    · subst hρ
      have hlt1 : (c.1.2 3).val + 1 < 2 * n + 2 := c.2 3 h3
      rw [reflectU1LinkMidCell_val_three_of_mem n h3]
      simp only [Function.update_self, u1LinkMidLo_three]; omega
    · rw [reflectU1LinkMidCell_val_ne_of_mem n h3 hρ]; simp [hρ]
  · have h3' : dir1Equiv.symm c.1.1 ≠ 3 := mt hDirIff.mpr h3
    rw [reflectU1LinkMidCell_dir, if_neg h3']
    refine Prod.ext rfl (funext fun ρ => ?_)
    dsimp only
    by_cases hρ : ρ = 3
    · subst hρ
      have hlt : (c.1.2 3).val < 2 * n + 2 := (c.1.2 3).isLt
      rw [reflectU1LinkMidCell_val_three_of_notMem n h3]
      simp only [linkMidReflectSiteZ4_three, u1LinkMidLo_three]; omega
    · rw [reflectU1LinkMidCell_val_ne_of_notMem n h3 hρ]; simp [hρ]

/-- Link-midpoint reflection `θ_{1/2} A` on `BoxConfig4D (u1LinkMidL n)` (reversing temporal links). -/
def reflectU1LinkMidConfig (A : BoxConfig4D (u1LinkMidL n)) : BoxConfig4D (u1LinkMidL n) :=
  fun e => if (3 : Fin 4) ∈ e.1.1.1 then -A (reflectU1LinkMidCell n e) else A (reflectU1LinkMidCell n e)

lemma reflectU1LinkMidConfig_invol (A : BoxConfig4D (u1LinkMidL n)) :
    reflectU1LinkMidConfig n (reflectU1LinkMidConfig n A) = A := by
  funext e; unfold reflectU1LinkMidConfig
  by_cases h3 : (3 : Fin 4) ∈ e.1.1.1 <;> simp [h3, reflectU1LinkMidCell_dir, reflectU1LinkMidCell_invol]

lemma evalU1ObsBox_linkMidReflect (F : U1LocalObs) (A : BoxConfig4D (u1LinkMidL n)) :
    evalU1ObsBox (u1LinkMidLo n) (u1LinkMidL n) (u1ObsLinkMidReflect F) A =
      starRingEnd ℂ (evalU1ObsBox (u1LinkMidLo n) (u1LinkMidL n) F (reflectU1LinkMidConfig n A)) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [evalU1ObsBox_zero]
  | add a b iha ihb => rw [map_add, evalU1ObsBox_add, evalU1ObsBox_add, map_add, iha, ihb]
  | single J c =>
    rw [u1ObsLinkMidReflect, groupAlgAntiInvol_single, evalU1ObsBox_single, evalU1ObsBox_single, map_mul]
    congr 1; unfold boxWilsonLoop; rw [map_prod]
    let eqv : BoxCell (u1LinkMidL n) 1 ≃ BoxCell (u1LinkMidL n) 1 :=
      ⟨reflectU1LinkMidCell n, reflectU1LinkMidCell n, reflectU1LinkMidCell_invol n, reflectU1LinkMidCell_invol n⟩
    rw [← Equiv.prod_comp eqv (fun e => starRingEnd ℂ (u1Char (1 * restrictCurrentToBox (u1LinkMidLo n) (u1LinkMidL n) J.1 e)
      (reflectU1LinkMidConfig n A e)))]
    refine Finset.prod_congr rfl fun e _ => ?_
    change u1Char (1 * linkMidReflectCurrentRaw J.1 (embedBoxCell1 (u1LinkMidLo n) e)) (A e) =
      starRingEnd ℂ (u1Char (1 * J.1 (embedBoxCell1 (u1LinkMidLo n) (reflectU1LinkMidCell n e)))
        (reflectU1LinkMidConfig n A (reflectU1LinkMidCell n e)))
    rw [linkMidReflectCurrentRaw_apply, embedBoxCell1_reflectU1LinkMidCell, one_mul, one_mul]
    have hDirIff : (3 : Fin 4) ∈ e.1.1.1 ↔ (embedBoxCell1 (u1LinkMidLo n) e).1 = 3 := by
      have hEq : ({dir1Equiv.symm e.1.1} : Finset (Fin 4)) = e.1.1.1 :=
        congrArg Subtype.val (dir1Equiv.apply_symm_apply e.1.1)
      change (3 : Fin 4) ∈ e.1.1.1 ↔ dir1Equiv.symm e.1.1 = 3
      rw [← hEq, Finset.mem_singleton, eq_comm]
    unfold reflectU1LinkMidConfig sitePlaneReflectSign
    rw [reflectU1LinkMidCell_dir, reflectU1LinkMidCell_invol]
    by_cases h3 : (3 : Fin 4) ∈ e.1.1.1
    · rw [if_pos h3, if_pos (hDirIff.mp h3), one_mul, u1Char_neg, ← star_u1Char, Complex.star_def,
        Complex.conj_conj]
    · rw [if_neg h3, if_neg (mt hDirIff.mpr h3), neg_one_mul, ← star_u1Char, Complex.star_def]

lemma boxPlaqAngle_reflectU1LinkMidConfig (A : BoxConfig4D (u1LinkMidL n))
    (p : BoxCell (u1LinkMidL n) 2) :
    boxPlaqAngle (u1LinkMidL n) (reflectU1LinkMidConfig n A) p =
      if (3 : Fin 4) ∈ p.1.1.1 then -boxPlaqAngle (u1LinkMidL n) A (reflectU1LinkMidCell n p)
      else boxPlaqAngle (u1LinkMidL n) A (reflectU1LinkMidCell n p) := by
  by_cases h3p : (3 : Fin 4) ∈ p.1.1.1
  · rw [if_pos h3p]; unfold boxPlaqAngle; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hμ : μ ∈ p.1.1.1
    · have hμ' : μ ∈ (reflectU1LinkMidCell n p).1.1.1 := by simpa [reflectU1LinkMidCell_dir] using hμ
      rw [dif_pos hμ, dif_pos hμ', reflectU1LinkMidCell_dir]
      by_cases hμ3 : μ = 3
      · subst hμ3
        have h3notP : (3 : Fin 4) ∉ (boxFacePlus p 3 hμ).1.1.1 := by simp [boxFacePlus]
        have h3notM : (3 : Fin 4) ∉ (boxFaceMinus p 3 hμ).1.1.1 := by simp [boxFaceMinus]
        simp only [reflectU1LinkMidConfig, h3notP, h3notM, ↓reduceIte]
        have hFP : reflectU1LinkMidCell n (boxFacePlus p 3 hμ) = boxFaceMinus (reflectU1LinkMidCell n p) 3 hμ' := by
          refine boxCell_ext (by simp [reflectU1LinkMidCell_dir, boxFacePlus, boxFaceMinus]) fun ρ => ?_
          by_cases hρ : ρ = 3
          · subst hρ; rw [reflectU1LinkMidCell_val_three_of_notMem n h3notP]
            change 2 * n + 1 - (boxStep p.1.2 3 (p.2 3 hμ) 3).val = ((reflectU1LinkMidCell n p).1.2 3).val
            rw [boxStep_self, reflectU1LinkMidCell_val_three_of_mem n h3p]; omega
          · rw [reflectU1LinkMidCell_val_ne_of_notMem n h3notP hρ]
            change (boxStep p.1.2 3 (p.2 3 hμ) ρ).val = ((reflectU1LinkMidCell n p).1.2 ρ).val
            rw [boxStep_ne _ _ hρ, reflectU1LinkMidCell_val_ne_of_mem n h3p hρ]
        have hFM : reflectU1LinkMidCell n (boxFaceMinus p 3 hμ) = boxFacePlus (reflectU1LinkMidCell n p) 3 hμ' := by
          refine boxCell_ext (by simp [reflectU1LinkMidCell_dir, boxFacePlus, boxFaceMinus]) fun ρ => ?_
          by_cases hρ : ρ = 3
          · subst hρ; rw [reflectU1LinkMidCell_val_three_of_notMem n h3notM]
            change 2 * n + 1 - (p.1.2 3).val = (boxStep (reflectU1LinkMidCell n p).1.2 3 _ 3).val
            rw [boxStep_self, reflectU1LinkMidCell_val_three_of_mem n h3p]
            have hlt : (p.1.2 3).val + 1 < 2 * n + 2 := p.2 3 h3p; omega
          · rw [reflectU1LinkMidCell_val_ne_of_notMem n h3notM hρ]
            change (p.1.2 ρ).val = (boxStep (reflectU1LinkMidCell n p).1.2 3 _ ρ).val
            rw [boxStep_ne _ _ hρ, reflectU1LinkMidCell_val_ne_of_mem n h3p hρ]
        rw [hFP, hFM]; simp [sub_eq_add_neg, smul_add, add_comm]
      · have h3inP : (3 : Fin 4) ∈ (boxFacePlus p μ hμ).1.1.1 := Finset.mem_erase.mpr ⟨Ne.symm hμ3, h3p⟩
        have h3inM : (3 : Fin 4) ∈ (boxFaceMinus p μ hμ).1.1.1 := Finset.mem_erase.mpr ⟨Ne.symm hμ3, h3p⟩
        simp only [reflectU1LinkMidConfig, h3inP, h3inM, ↓reduceIte]
        have hFP : reflectU1LinkMidCell n (boxFacePlus p μ hμ) = boxFacePlus (reflectU1LinkMidCell n p) μ hμ' := by
          refine boxCell_ext (by simp [reflectU1LinkMidCell_dir, boxFacePlus]) fun ρ => ?_
          by_cases hρ3 : ρ = 3
          · subst hρ3; rw [reflectU1LinkMidCell_val_three_of_mem n h3inP]
            change 2 * n - (boxStep p.1.2 μ (p.2 μ hμ) 3).val = (boxStep (reflectU1LinkMidCell n p).1.2 μ _ 3).val
            rw [boxStep_ne _ _ (Ne.symm hμ3), boxStep_ne _ _ (Ne.symm hμ3), reflectU1LinkMidCell_val_three_of_mem n h3p]
          · rw [reflectU1LinkMidCell_val_ne_of_mem n h3inP hρ3]
            change (boxStep p.1.2 μ (p.2 μ hμ) ρ).val = (boxStep (reflectU1LinkMidCell n p).1.2 μ _ ρ).val
            by_cases hρμ : ρ = μ
            · subst hρμ; rw [boxStep_self, boxStep_self, reflectU1LinkMidCell_val_ne_of_mem n h3p hρ3]
            · rw [boxStep_ne _ _ hρμ, boxStep_ne _ _ hρμ, reflectU1LinkMidCell_val_ne_of_mem n h3p hρ3]
        have hFM : reflectU1LinkMidCell n (boxFaceMinus p μ hμ) = boxFaceMinus (reflectU1LinkMidCell n p) μ hμ' := by
          refine boxCell_ext (by simp [reflectU1LinkMidCell_dir, boxFaceMinus]) fun ρ => ?_
          by_cases hρ3 : ρ = 3
          · subst hρ3; rw [reflectU1LinkMidCell_val_three_of_mem n h3inM]
            change 2 * n - (p.1.2 3).val = ((reflectU1LinkMidCell n p).1.2 3).val
            rw [reflectU1LinkMidCell_val_three_of_mem n h3p]
          · rw [reflectU1LinkMidCell_val_ne_of_mem n h3inM hρ3]
            change (p.1.2 ρ).val = ((reflectU1LinkMidCell n p).1.2 ρ).val
            rw [reflectU1LinkMidCell_val_ne_of_mem n h3p hρ3]
        rw [hFP, hFM]; simp [sub_eq_add_neg, smul_add, add_comm]
    · have hμ' : μ ∉ (reflectU1LinkMidCell n p).1.1.1 := by simpa [reflectU1LinkMidCell_dir] using hμ
      rw [dif_neg hμ, dif_neg hμ', neg_zero]
  · rw [if_neg h3p]; unfold boxPlaqAngle
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hμ : μ ∈ p.1.1.1
    · have hμ' : μ ∈ (reflectU1LinkMidCell n p).1.1.1 := by simpa [reflectU1LinkMidCell_dir] using hμ
      have hμ3 : μ ≠ 3 := fun h => h3p (h ▸ hμ)
      have h3notP : (3 : Fin 4) ∉ (boxFacePlus p μ hμ).1.1.1 := fun h => h3p (Finset.mem_of_mem_erase h)
      have h3notM : (3 : Fin 4) ∉ (boxFaceMinus p μ hμ).1.1.1 := fun h => h3p (Finset.mem_of_mem_erase h)
      rw [dif_pos hμ, dif_pos hμ', reflectU1LinkMidCell_dir]
      simp only [reflectU1LinkMidConfig, h3notP, h3notM, ↓reduceIte]
      have hFP : reflectU1LinkMidCell n (boxFacePlus p μ hμ) = boxFacePlus (reflectU1LinkMidCell n p) μ hμ' := by
        refine boxCell_ext (by simp [reflectU1LinkMidCell_dir, boxFacePlus]) fun ρ => ?_
        by_cases hρ3 : ρ = 3
        · subst hρ3; rw [reflectU1LinkMidCell_val_three_of_notMem n h3notP]
          change 2 * n + 1 - (boxStep p.1.2 μ (p.2 μ hμ) 3).val = (boxStep (reflectU1LinkMidCell n p).1.2 μ _ 3).val
          rw [boxStep_ne _ _ (Ne.symm hμ3), boxStep_ne _ _ (Ne.symm hμ3), reflectU1LinkMidCell_val_three_of_notMem n h3p]
        · rw [reflectU1LinkMidCell_val_ne_of_notMem n h3notP hρ3]
          change (boxStep p.1.2 μ (p.2 μ hμ) ρ).val = (boxStep (reflectU1LinkMidCell n p).1.2 μ _ ρ).val
          by_cases hρμ : ρ = μ
          · subst hρμ; rw [boxStep_self, boxStep_self, reflectU1LinkMidCell_val_ne_of_notMem n h3p hρ3]
          · rw [boxStep_ne _ _ hρμ, boxStep_ne _ _ hρμ, reflectU1LinkMidCell_val_ne_of_notMem n h3p hρ3]
      have hFM : reflectU1LinkMidCell n (boxFaceMinus p μ hμ) = boxFaceMinus (reflectU1LinkMidCell n p) μ hμ' := by
        refine boxCell_ext (by simp [reflectU1LinkMidCell_dir, boxFaceMinus]) fun ρ => ?_
        by_cases hρ3 : ρ = 3
        · subst hρ3; rw [reflectU1LinkMidCell_val_three_of_notMem n h3notM]
          change 2 * n + 1 - (p.1.2 3).val = ((reflectU1LinkMidCell n p).1.2 3).val
          rw [reflectU1LinkMidCell_val_three_of_notMem n h3p]
        · rw [reflectU1LinkMidCell_val_ne_of_notMem n h3notM hρ3]
          change (p.1.2 ρ).val = ((reflectU1LinkMidCell n p).1.2 ρ).val
          rw [reflectU1LinkMidCell_val_ne_of_notMem n h3p hρ3]
      rw [hFP, hFM]
    · have hμ' : μ ∉ (reflectU1LinkMidCell n p).1.1.1 := by simpa [reflectU1LinkMidCell_dir] using hμ
      rw [dif_neg hμ, dif_neg hμ']

end BoxLinkMidU1

end
end SymmetryPhysics.LatticeGauge.LatticeTimeEvolution
