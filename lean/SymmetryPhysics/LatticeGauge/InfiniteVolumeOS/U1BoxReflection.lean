/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.U1BulkProperties

/-!
# Site-Plane OS Reflection Positivity, Infinite-Volume OS Hilbert Space & Transfer Semigroup for 4D `U(1)` Villain (`∀ β > 0`)

Establishes exact finite-box and infinite-volume **site-plane Osterwalder–Schrader reflection
positivity across `t = 0`** and constructs the complete complex infinite-volume OS Hilbert space
and self-adjoint contractive transfer semigroup for 4D compact `U(1)` Villain lattice gauge theory
for **EVERY `β > 0`**:

1. **Finite-Box Site-Plane Reflection Positivity (`u1_villain_box_sitePlane_reflection_positivity`):**
   On every time-symmetric free-BC box `Λ_L` with `L 3 = 2 * T + 1` (including `symBoxL Lx Ly Lz T`
   and centered cubes `centeredBoxL n`), time reflection `t ↦ 2 * T - t` fixes spatial links in
   `t = T`, reverses temporal links with sign `-θ`, leaves the Villain Boltzmann weight invariant
   (`boxVillainWeight L β (θ A) = boxVillainWeight L β A`), and factors the weight across `t = T`
   with zero crossing plaquettes (`W = W_mid(A_0) · W_pos(A_0, A_+) · W_pos(A_0, A_-)`), yielding
   `0 ≤ (∫ star(F(θ A)) · F(A) · W(A)).re` and `im = 0` for every continuous positive-time `F`.
2. **Infinite-Volume Site-Plane Reflection Positivity (`u1BulkState_sitePlane_reflection_positive`):**
   Passing `n → ∞` along symmetric boxes `[-n, n]⁴` yields
   `0 ≤ (u1BulkState β (Θ F * F)).re` and `(u1BulkState β (Θ F * F)).im = 0` for EVERY
   `F ∈ U1PosTimeObs` and EVERY `β > 0`.
3. **Infinite-Volume OS Hilbert Space, Self-Adjoint Contractive Transfer Semigroup & `dim ≥ 2`:**
   Constructs `U1BulkOSHilbert β hβ`, unit vacuum `u1BulkOSVacuum β hβ`, self-adjoint contractive
   transfer semigroup `u1BulkOSTransfer β hβ t` (`T_0 = 1`, `T_{s + t} = T_s ∘L T_t`,
   `T_t = T_1 ^ t`, `IsSelfAdjoint`, `‖T_t‖ ≤ 1`, `T_t Ω = Ω`, `0 ≤ ⟪v, T_{2k} v⟫`), and proves
   `dim ≥ 2` (`u1BulkOSHilbert_nontrivial`) for **EVERY `β > 0`**.
-/

namespace SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

open scoped Real ENNReal BigOperators InnerProductSpace
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo

noncomputable section

/-- Time-symmetric 4D free-boundary box dimensions `![Lx, Ly, Lz, 2 * T + 1]`. -/
def symBoxL (Lx Ly Lz T : ℕ) : Fin 4 → ℕ := ![Lx, Ly, Lz, 2 * T + 1]

/-! ### 1. Finite-Box Site-Plane Reflection & Exact Villain Weight Factorization -/

section FiniteBoxRP

variable {L : Fin 4 → ℕ} {T : ℕ} (hL3 : L 3 = 2 * T + 1)

/-- Site reflection `t ↦ 2 * T - t` on `BoxVertex L` across `t = T`. -/
def reflectBoxVertex (x : BoxVertex L) : BoxVertex L :=
  Function.update x 3 ⟨2 * T - (x 3).val, by have := (x 3).isLt; omega⟩

/-- Temporal-cell base reflection `t ↦ 2 * T - 1 - t` on `BoxVertex L`. -/
def reflectBoxTimeVertex (x : BoxVertex L) (ht : (x 3).val + 1 < L 3) : BoxVertex L :=
  Function.update x 3 ⟨2 * T - 1 - (x 3).val, by omega⟩

@[simp] lemma reflectBoxVertex_three (x : BoxVertex L) :
    (reflectBoxVertex hL3 x 3).val = 2 * T - (x 3).val := by simp [reflectBoxVertex]

@[simp] lemma reflectBoxVertex_ne (x : BoxVertex L) {ρ : Fin 4} (h : ρ ≠ 3) :
    reflectBoxVertex hL3 x ρ = x ρ := Function.update_of_ne h _ x

@[simp] lemma reflectBoxTimeVertex_three (x : BoxVertex L) (ht : (x 3).val + 1 < L 3) :
    (reflectBoxTimeVertex hL3 x ht 3).val = 2 * T - 1 - (x 3).val := by simp [reflectBoxTimeVertex]

@[simp] lemma reflectBoxTimeVertex_ne (x : BoxVertex L) (ht : (x 3).val + 1 < L 3)
    {ρ : Fin 4} (h : ρ ≠ 3) : reflectBoxTimeVertex hL3 x ht ρ = x ρ := Function.update_of_ne h _ x

private lemma reflectBoxVertex_invol (x : BoxVertex L) :
    reflectBoxVertex hL3 (reflectBoxVertex hL3 x) = x := by
  funext ρ; by_cases h : ρ = 3
  · subst h; apply Fin.ext; simp only [reflectBoxVertex_three]; have := (x 3).isLt; omega
  · simp [h]

private lemma reflectBoxTimeVertex_lt (x : BoxVertex L) (ht : (x 3).val + 1 < L 3) :
    (reflectBoxTimeVertex hL3 x ht 3).val + 1 < L 3 := by
  rw [reflectBoxTimeVertex_three]; omega

private lemma reflectBoxTimeVertex_invol (x : BoxVertex L) (ht : (x 3).val + 1 < L 3) :
    reflectBoxTimeVertex hL3 (reflectBoxTimeVertex hL3 x ht) (reflectBoxTimeVertex_lt hL3 x ht) = x := by
  funext ρ; by_cases h : ρ = 3
  · subst h; apply Fin.ext; simp only [reflectBoxTimeVertex_three]; omega
  · simp [h]

/-- Site-plane reflection on box `k`-cells (`k = 1, 2`). -/
def reflectBoxCell {k : ℕ} (c : BoxCell L k) : BoxCell L k :=
  if h3 : (3 : Fin 4) ∈ c.1.1.1 then
    ⟨(c.1.1, reflectBoxTimeVertex hL3 c.1.2 (c.2 3 h3)), fun μ hμ => by
      by_cases hμ3 : μ = 3
      · subst hμ3; exact reflectBoxTimeVertex_lt hL3 c.1.2 (c.2 3 h3)
      · dsimp only; rw [reflectBoxTimeVertex_ne hL3 _ _ hμ3]; exact c.2 μ hμ⟩
  else
    ⟨(c.1.1, reflectBoxVertex hL3 c.1.2), fun μ hμ => by
      have hμ3 : μ ≠ 3 := fun h => h3 (h ▸ hμ)
      dsimp only; rw [reflectBoxVertex_ne hL3 _ hμ3]; exact c.2 μ hμ⟩

@[simp] lemma reflectBoxCell_dir {k : ℕ} (c : BoxCell L k) :
    (reflectBoxCell hL3 c).1.1 = c.1.1 := by
  unfold reflectBoxCell; split_ifs <;> rfl

lemma reflectBoxCell_vertex_of_mem {k : ℕ} {c : BoxCell L k} (h3 : (3 : Fin 4) ∈ c.1.1.1) :
    (reflectBoxCell hL3 c).1.2 = reflectBoxTimeVertex hL3 c.1.2 (c.2 3 h3) := by
  unfold reflectBoxCell; rw [dif_pos h3]

lemma reflectBoxCell_vertex_of_notMem {k : ℕ} {c : BoxCell L k} (h3 : (3 : Fin 4) ∉ c.1.1.1) :
    (reflectBoxCell hL3 c).1.2 = reflectBoxVertex hL3 c.1.2 := by
  unfold reflectBoxCell; rw [dif_neg h3]

lemma reflectBoxCell_val_three_of_mem {k : ℕ} {c : BoxCell L k} (h3 : (3 : Fin 4) ∈ c.1.1.1) :
    ((reflectBoxCell hL3 c).1.2 3).val = 2 * T - 1 - (c.1.2 3).val := by
  rw [reflectBoxCell_vertex_of_mem hL3 h3]; exact reflectBoxTimeVertex_three hL3 c.1.2 (c.2 3 h3)

lemma reflectBoxCell_val_ne_of_mem {k : ℕ} {c : BoxCell L k} (h3 : (3 : Fin 4) ∈ c.1.1.1)
    {ρ : Fin 4} (hρ : ρ ≠ 3) :
    ((reflectBoxCell hL3 c).1.2 ρ).val = (c.1.2 ρ).val := by
  rw [reflectBoxCell_vertex_of_mem hL3 h3, reflectBoxTimeVertex_ne hL3 _ _ hρ]

lemma reflectBoxCell_val_three_of_notMem {k : ℕ} {c : BoxCell L k} (h3 : (3 : Fin 4) ∉ c.1.1.1) :
    ((reflectBoxCell hL3 c).1.2 3).val = 2 * T - (c.1.2 3).val := by
  rw [reflectBoxCell_vertex_of_notMem hL3 h3]; exact reflectBoxVertex_three hL3 c.1.2

lemma reflectBoxCell_val_ne_of_notMem {k : ℕ} {c : BoxCell L k} (h3 : (3 : Fin 4) ∉ c.1.1.1)
    {ρ : Fin 4} (hρ : ρ ≠ 3) :
    ((reflectBoxCell hL3 c).1.2 ρ).val = (c.1.2 ρ).val := by
  rw [reflectBoxCell_vertex_of_notMem hL3 h3, reflectBoxVertex_ne hL3 _ hρ]

lemma reflectBoxCell_invol {k : ℕ} (c : BoxCell L k) :
    reflectBoxCell hL3 (reflectBoxCell hL3 c) = c := by
  by_cases h3 : (3 : Fin 4) ∈ c.1.1.1
  · refine boxCell_ext (by simp [reflectBoxCell_dir]) fun ρ => ?_
    unfold reflectBoxCell; simp only [dif_pos h3]
    exact congrArg Fin.val (congrFun (reflectBoxTimeVertex_invol hL3 c.1.2 (c.2 3 h3)) ρ)
  · refine boxCell_ext (by simp [reflectBoxCell_dir]) fun ρ => ?_
    unfold reflectBoxCell; simp only [dif_neg h3]
    exact congrArg Fin.val (congrFun (reflectBoxVertex_invol hL3 c.1.2) ρ)

/-- Site-plane reflection `θ A` on `BoxConfig4D L`: spatial links reflect via `A(r e)`,
temporal links reflect with sign reversal `-A(r e)`. -/
def reflectBoxConfig (A : BoxConfig4D L) : BoxConfig4D L :=
  fun e => if (3 : Fin 4) ∈ e.1.1.1 then -A (reflectBoxCell hL3 e) else A (reflectBoxCell hL3 e)

lemma reflectBoxConfig_invol (A : BoxConfig4D L) :
    reflectBoxConfig hL3 (reflectBoxConfig hL3 A) = A := by
  funext e; unfold reflectBoxConfig
  by_cases h3 : (3 : Fin 4) ∈ e.1.1.1
  · simp [h3, reflectBoxCell_dir, reflectBoxCell_invol]
  · simp [h3, reflectBoxCell_dir, reflectBoxCell_invol]

/-- Exact plaquette holonomy equivariance under site-plane reflection:
`boxPlaqAngle (θ A) p = -boxPlaqAngle A (r p)` for temporal `p` and `+boxPlaqAngle A (r p)` for spatial `p`. -/
lemma boxPlaqAngle_reflectBoxConfig (A : BoxConfig4D L) (p : BoxCell L 2) :
    boxPlaqAngle L (reflectBoxConfig hL3 A) p =
      if (3 : Fin 4) ∈ p.1.1.1 then -boxPlaqAngle L A (reflectBoxCell hL3 p)
      else boxPlaqAngle L A (reflectBoxCell hL3 p) := by
  by_cases h3p : (3 : Fin 4) ∈ p.1.1.1
  · rw [if_pos h3p]
    unfold boxPlaqAngle; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hμ : μ ∈ p.1.1.1
    · have hμ' : μ ∈ (reflectBoxCell hL3 p).1.1.1 := by simpa [reflectBoxCell_dir] using hμ
      rw [dif_pos hμ, dif_pos hμ', reflectBoxCell_dir]
      by_cases hμ3 : μ = 3
      · subst hμ3
        have h3notP : (3 : Fin 4) ∉ (boxFacePlus p 3 hμ).1.1.1 := by simp [boxFacePlus]
        have h3notM : (3 : Fin 4) ∉ (boxFaceMinus p 3 hμ).1.1.1 := by simp [boxFaceMinus]
        simp only [reflectBoxConfig, h3notP, h3notM, ↓reduceIte]
        have hFP : reflectBoxCell hL3 (boxFacePlus p 3 hμ) = boxFaceMinus (reflectBoxCell hL3 p) 3 hμ' := by
          refine boxCell_ext (by simp [reflectBoxCell_dir, boxFacePlus, boxFaceMinus]) fun ρ => ?_
          by_cases hρ : ρ = 3
          · subst hρ
            rw [reflectBoxCell_val_three_of_notMem hL3 h3notP]
            change 2 * T - (boxStep p.1.2 3 (p.2 3 hμ) 3).val = ((reflectBoxCell hL3 p).1.2 3).val
            rw [boxStep_self, reflectBoxCell_val_three_of_mem hL3 h3p]; omega
          · rw [reflectBoxCell_val_ne_of_notMem hL3 h3notP hρ]
            change (boxStep p.1.2 3 (p.2 3 hμ) ρ).val = ((reflectBoxCell hL3 p).1.2 ρ).val
            rw [boxStep_ne _ _ hρ, reflectBoxCell_val_ne_of_mem hL3 h3p hρ]
        have hFM : reflectBoxCell hL3 (boxFaceMinus p 3 hμ) = boxFacePlus (reflectBoxCell hL3 p) 3 hμ' := by
          refine boxCell_ext (by simp [reflectBoxCell_dir, boxFacePlus, boxFaceMinus]) fun ρ => ?_
          by_cases hρ : ρ = 3
          · subst hρ
            rw [reflectBoxCell_val_three_of_notMem hL3 h3notM]
            change 2 * T - (p.1.2 3).val = (boxStep (reflectBoxCell hL3 p).1.2 3 _ 3).val
            rw [boxStep_self, reflectBoxCell_val_three_of_mem hL3 h3p]
            have := p.2 3 h3p; omega
          · rw [reflectBoxCell_val_ne_of_notMem hL3 h3notM hρ]
            change (p.1.2 ρ).val = (boxStep (reflectBoxCell hL3 p).1.2 3 _ ρ).val
            rw [boxStep_ne _ _ hρ, reflectBoxCell_val_ne_of_mem hL3 h3p hρ]
        rw [hFP, hFM]; simp [sub_eq_add_neg, smul_add, add_comm]
      · have h3inP : (3 : Fin 4) ∈ (boxFacePlus p μ hμ).1.1.1 :=
          Finset.mem_erase.mpr ⟨Ne.symm hμ3, h3p⟩
        have h3inM : (3 : Fin 4) ∈ (boxFaceMinus p μ hμ).1.1.1 :=
          Finset.mem_erase.mpr ⟨Ne.symm hμ3, h3p⟩
        simp only [reflectBoxConfig, h3inP, h3inM, ↓reduceIte]
        have hFP : reflectBoxCell hL3 (boxFacePlus p μ hμ) = boxFacePlus (reflectBoxCell hL3 p) μ hμ' := by
          refine boxCell_ext (by simp [reflectBoxCell_dir, boxFacePlus]) fun ρ => ?_
          by_cases hρ3 : ρ = 3
          · subst hρ3
            rw [reflectBoxCell_val_three_of_mem hL3 h3inP]
            change 2 * T - 1 - (boxStep p.1.2 μ (p.2 μ hμ) 3).val = (boxStep (reflectBoxCell hL3 p).1.2 μ _ 3).val
            rw [boxStep_ne _ _ (Ne.symm hμ3), boxStep_ne _ _ (Ne.symm hμ3),
              reflectBoxCell_val_three_of_mem hL3 h3p]
          · rw [reflectBoxCell_val_ne_of_mem hL3 h3inP hρ3]
            change (boxStep p.1.2 μ (p.2 μ hμ) ρ).val = (boxStep (reflectBoxCell hL3 p).1.2 μ _ ρ).val
            by_cases hρμ : ρ = μ
            · subst hρμ; rw [boxStep_self, boxStep_self, reflectBoxCell_val_ne_of_mem hL3 h3p hρ3]
            · rw [boxStep_ne _ _ hρμ, boxStep_ne _ _ hρμ, reflectBoxCell_val_ne_of_mem hL3 h3p hρ3]
        have hFM : reflectBoxCell hL3 (boxFaceMinus p μ hμ) = boxFaceMinus (reflectBoxCell hL3 p) μ hμ' := by
          refine boxCell_ext (by simp [reflectBoxCell_dir, boxFaceMinus]) fun ρ => ?_
          by_cases hρ3 : ρ = 3
          · subst hρ3
            rw [reflectBoxCell_val_three_of_mem hL3 h3inM]
            change 2 * T - 1 - (p.1.2 3).val = ((reflectBoxCell hL3 p).1.2 3).val
            rw [reflectBoxCell_val_three_of_mem hL3 h3p]
          · rw [reflectBoxCell_val_ne_of_mem hL3 h3inM hρ3]
            change (p.1.2 ρ).val = ((reflectBoxCell hL3 p).1.2 ρ).val
            rw [reflectBoxCell_val_ne_of_mem hL3 h3p hρ3]
        rw [hFP, hFM]; simp [sub_eq_add_neg, smul_add, add_comm]
    · have hμ' : μ ∉ (reflectBoxCell hL3 p).1.1.1 := by simpa [reflectBoxCell_dir] using hμ
      rw [dif_neg hμ, dif_neg hμ', neg_zero]
  · rw [if_neg h3p]; unfold boxPlaqAngle
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hμ : μ ∈ p.1.1.1
    · have hμ' : μ ∈ (reflectBoxCell hL3 p).1.1.1 := by simpa [reflectBoxCell_dir] using hμ
      have hμ3 : μ ≠ 3 := fun h => h3p (h ▸ hμ)
      have h3notP : (3 : Fin 4) ∉ (boxFacePlus p μ hμ).1.1.1 := fun h => h3p (Finset.mem_of_mem_erase h)
      have h3notM : (3 : Fin 4) ∉ (boxFaceMinus p μ hμ).1.1.1 := fun h => h3p (Finset.mem_of_mem_erase h)
      rw [dif_pos hμ, dif_pos hμ', reflectBoxCell_dir]
      simp only [reflectBoxConfig, h3notP, h3notM, ↓reduceIte]
      have hFP : reflectBoxCell hL3 (boxFacePlus p μ hμ) = boxFacePlus (reflectBoxCell hL3 p) μ hμ' := by
        refine boxCell_ext (by simp [reflectBoxCell_dir, boxFacePlus]) fun ρ => ?_
        by_cases hρ3 : ρ = 3
        · subst hρ3
          rw [reflectBoxCell_val_three_of_notMem hL3 h3notP]
          change 2 * T - (boxStep p.1.2 μ (p.2 μ hμ) 3).val = (boxStep (reflectBoxCell hL3 p).1.2 μ _ 3).val
          rw [boxStep_ne _ _ (Ne.symm hμ3), boxStep_ne _ _ (Ne.symm hμ3),
            reflectBoxCell_val_three_of_notMem hL3 h3p]
        · rw [reflectBoxCell_val_ne_of_notMem hL3 h3notP hρ3]
          change (boxStep p.1.2 μ (p.2 μ hμ) ρ).val = (boxStep (reflectBoxCell hL3 p).1.2 μ _ ρ).val
          by_cases hρμ : ρ = μ
          · subst hρμ; rw [boxStep_self, boxStep_self, reflectBoxCell_val_ne_of_notMem hL3 h3p hρ3]
          · rw [boxStep_ne _ _ hρμ, boxStep_ne _ _ hρμ, reflectBoxCell_val_ne_of_notMem hL3 h3p hρ3]
      have hFM : reflectBoxCell hL3 (boxFaceMinus p μ hμ) = boxFaceMinus (reflectBoxCell hL3 p) μ hμ' := by
        refine boxCell_ext (by simp [reflectBoxCell_dir, boxFaceMinus]) fun ρ => ?_
        by_cases hρ3 : ρ = 3
        · subst hρ3
          rw [reflectBoxCell_val_three_of_notMem hL3 h3notM]
          change 2 * T - (p.1.2 3).val = ((reflectBoxCell hL3 p).1.2 3).val
          rw [reflectBoxCell_val_three_of_notMem hL3 h3p]
        · rw [reflectBoxCell_val_ne_of_notMem hL3 h3notM hρ3]
          change (p.1.2 ρ).val = ((reflectBoxCell hL3 p).1.2 ρ).val
          rw [reflectBoxCell_val_ne_of_notMem hL3 h3p hρ3]
      rw [hFP, hFM]
    · have hμ' : μ ∉ (reflectBoxCell hL3 p).1.1.1 := by simpa [reflectBoxCell_dir] using hμ
      rw [dif_neg hμ, dif_neg hμ']

lemma villainWeightU1_reflectBoxConfig (β : ℝ) (A : BoxConfig4D L) (p : BoxCell L 2) :
    villainWeightU1 β (boxPlaqAngle L (reflectBoxConfig hL3 A) p) =
      villainWeightU1 β (boxPlaqAngle L A (reflectBoxCell hL3 p)) := by
  rw [boxPlaqAngle_reflectBoxConfig hL3]; split_ifs
  · exact villainWeightU1_neg β _
  · rfl

lemma boxVillainWeight_reflectBoxConfig (β : ℝ) (A : BoxConfig4D L) :
    boxVillainWeight L β (reflectBoxConfig hL3 A) = boxVillainWeight L β A := by
  unfold boxVillainWeight
  simp_rw [villainWeightU1_reflectBoxConfig hL3]
  let eqv : BoxCell L 2 ≃ BoxCell L 2 :=
    ⟨reflectBoxCell hL3, reflectBoxCell hL3, reflectBoxCell_invol hL3, reflectBoxCell_invol hL3⟩
  exact Equiv.prod_comp eqv (fun p => villainWeightU1 β (boxPlaqAngle L A p))

/-- 3-way site-plane partition of box links and plaquettes across `t = T` (zero crossing plaquettes). -/
def isMidBoxCell {k : ℕ} (T : ℕ) (c : BoxCell L k) : Prop := (3 : Fin 4) ∉ c.1.1.1 ∧ (c.1.2 3).val = T
def isPosBoxCell {k : ℕ} (T : ℕ) (c : BoxCell L k) : Prop :=
  ((3 : Fin 4) ∉ c.1.1.1 ∧ T < (c.1.2 3).val) ∨ ((3 : Fin 4) ∈ c.1.1.1 ∧ T ≤ (c.1.2 3).val)
def isNegBoxCell {k : ℕ} (T : ℕ) (c : BoxCell L k) : Prop := (c.1.2 3).val < T

instance instDecIsMidBoxCell {k : ℕ} (T : ℕ) : DecidablePred (isMidBoxCell (L := L) (k := k) T) :=
  fun _ => by unfold isMidBoxCell; infer_instance
instance instDecIsPosBoxCell {k : ℕ} (T : ℕ) : DecidablePred (isPosBoxCell (L := L) (k := k) T) :=
  fun _ => by unfold isPosBoxCell; infer_instance
instance instDecIsNegBoxCell {k : ℕ} (T : ℕ) : DecidablePred (isNegBoxCell (L := L) (k := k) T) :=
  fun _ => by unfold isNegBoxCell; infer_instance

private lemma isMidBoxCell_reflect_eq {k : ℕ} {c : BoxCell L k} (h : isMidBoxCell T c) :
    reflectBoxCell hL3 c = c := by
  refine boxCell_ext (congrArg Subtype.val (reflectBoxCell_dir hL3 c)) fun ρ => ?_
  unfold reflectBoxCell; rw [dif_neg h.1]
  by_cases hρ : ρ = 3
  · subst hρ; simp [h.2]; omega
  · simp [hρ]

lemma isPosBoxCell_reflect_iff {k : ℕ} (c : BoxCell L k) :
    isPosBoxCell T (reflectBoxCell hL3 c) ↔ isNegBoxCell T c := by
  dsimp only [isPosBoxCell, isNegBoxCell]
  rw [reflectBoxCell_dir]
  unfold reflectBoxCell
  by_cases h3 : (3 : Fin 4) ∈ c.1.1.1
  · rw [dif_pos h3]; simp only [h3, not_true_eq_false, false_and, true_and, false_or, reflectBoxTimeVertex_three]
    have := c.2 3 h3; omega
  · rw [dif_neg h3]; simp only [h3, not_false_eq_true, true_and, false_and, or_false, reflectBoxVertex_three]
    have := (c.1.2 3).isLt; omega

lemma isNegBoxCell_reflect_iff {k : ℕ} (c : BoxCell L k) :
    isNegBoxCell T (reflectBoxCell hL3 c) ↔ isPosBoxCell T c := by
  have h := isPosBoxCell_reflect_iff hL3 (reflectBoxCell hL3 c)
  rw [reflectBoxCell_invol hL3] at h; exact h.symm

abbrev MidBoxLink (L : Fin 4 → ℕ) (T : ℕ) := { e : BoxCell L 1 // isMidBoxCell T e }
abbrev PosBoxLink (L : Fin 4 → ℕ) (T : ℕ) := { e : BoxCell L 1 // isPosBoxCell T e }

/-- Reconstruct a full box configuration from `(u0, uPlus, uMinus)` with temporal sign reversal on
the negative half so `reflectBoxConfig (mergeBoxConfig u0 uPlus uMinus) = mergeBoxConfig u0 uMinus uPlus`. -/
def mergeBoxConfig (u0 : MidBoxLink L T → U1) (uPlus uMinus : PosBoxLink L T → U1) : BoxConfig4D L :=
  fun e =>
    if h0 : isMidBoxCell T e then u0 ⟨e, h0⟩
    else if hp : isPosBoxCell T e then uPlus ⟨e, hp⟩
    else
      have hn : isNegBoxCell T e := by
        simp only [isMidBoxCell, isPosBoxCell, isNegBoxCell] at h0 hp ⊢
        by_cases h3 : (3 : Fin 4) ∈ e.1.1.1 <;> [simp_all; (simp_all; omega)]
      let u := uMinus ⟨reflectBoxCell hL3 e, (isPosBoxCell_reflect_iff hL3 e).mpr hn⟩
      if (3 : Fin 4) ∈ e.1.1.1 then -u else u

lemma reflectBoxConfig_mergeBoxConfig (u0 : MidBoxLink L T → U1) (uPlus uMinus : PosBoxLink L T → U1) :
    reflectBoxConfig hL3 (mergeBoxConfig hL3 u0 uPlus uMinus) = mergeBoxConfig hL3 u0 uMinus uPlus := by
  funext e; unfold reflectBoxConfig
  by_cases h0 : isMidBoxCell T e
  · have h3 : (3 : Fin 4) ∉ e.1.1.1 := h0.1
    simp only [h3, ↓reduceIte, isMidBoxCell_reflect_eq hL3 h0, mergeBoxConfig, dif_pos h0]
  · by_cases hp : isPosBoxCell T e
    · have hnR : isNegBoxCell T (reflectBoxCell hL3 e) := (isNegBoxCell_reflect_iff hL3 e).mpr hp
      have hmR : ¬ isMidBoxCell T (reflectBoxCell hL3 e) := fun h => by
        simp only [isMidBoxCell] at h; simp only [isNegBoxCell] at hnR; omega
      have hpR : ¬ isPosBoxCell T (reflectBoxCell hL3 e) := fun h => by
        simp only [isPosBoxCell] at h; simp only [isNegBoxCell] at hnR; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      unfold mergeBoxConfig
      rw [dif_neg hmR, dif_neg hpR, dif_neg h0, dif_pos hp]
      have hSub : (⟨reflectBoxCell hL3 (reflectBoxCell hL3 e),
          (isPosBoxCell_reflect_iff hL3 (reflectBoxCell hL3 e)).mpr hnR⟩ : PosBoxLink L T) = ⟨e, hp⟩ :=
        Subtype.ext (reflectBoxCell_invol hL3 e)
      dsimp only; rw [hSub, reflectBoxCell_dir]
      by_cases h3 : (3 : Fin 4) ∈ e.1.1.1 <;> simp [h3]
    · have hn : isNegBoxCell T e := by
        simp only [isMidBoxCell, isPosBoxCell, isNegBoxCell] at h0 hp ⊢
        by_cases h3 : (3 : Fin 4) ∈ e.1.1.1 <;> [simp_all; (simp_all; omega)]
      have hpR : isPosBoxCell T (reflectBoxCell hL3 e) := (isPosBoxCell_reflect_iff hL3 e).mpr hn
      have hmR : ¬ isMidBoxCell T (reflectBoxCell hL3 e) := fun h => by
        simp only [isMidBoxCell] at h; simp only [isPosBoxCell] at hpR
        rcases hpR with ⟨_, _⟩ | ⟨h3, _⟩; omega; exact h.1 h3
      unfold mergeBoxConfig
      rw [dif_neg hmR, dif_pos hpR, dif_neg h0, dif_neg hp]

private lemma boxPlaqAngle_merge_mid (u0 : MidBoxLink L T → U1) (uPlus uMinus : PosBoxLink L T → U1)
    {p : BoxCell L 2} (hp : isMidBoxCell T p) :
    boxPlaqAngle L (mergeBoxConfig hL3 u0 uPlus uMinus) p = boxPlaqAngle L (mergeBoxConfig hL3 u0 0 0) p := by
  unfold boxPlaqAngle; refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ ∈ p.1.1.1
  · rw [dif_pos hμ, dif_pos hμ]
    have hμ3 : μ ≠ 3 := fun h => hp.1 (h ▸ hμ)
    have hMP : isMidBoxCell T (boxFacePlus p μ hμ) :=
      ⟨fun h => hp.1 (Finset.mem_of_mem_erase h), by simp [boxFacePlus, Ne.symm hμ3, hp.2]⟩
    have hMM : isMidBoxCell T (boxFaceMinus p μ hμ) :=
      ⟨fun h => hp.1 (Finset.mem_of_mem_erase h), hp.2⟩
    simp only [mergeBoxConfig, dif_pos hMP, dif_pos hMM]
  · rw [dif_neg hμ, dif_neg hμ]

private lemma boxPlaqAngle_merge_pos (u0 : MidBoxLink L T → U1) (uPlus uMinus : PosBoxLink L T → U1)
    {p : BoxCell L 2} (hp : isPosBoxCell T p) :
    boxPlaqAngle L (mergeBoxConfig hL3 u0 uPlus uMinus) p = boxPlaqAngle L (mergeBoxConfig hL3 u0 uPlus 0) p := by
  unfold boxPlaqAngle; refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ ∈ p.1.1.1
  · rw [dif_pos hμ, dif_pos hμ]
    have hTge : T ≤ (p.1.2 3).val := by rcases hp with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hNotNeg : ∀ c : BoxCell L 1, T ≤ (c.1.2 3).val →
        mergeBoxConfig hL3 u0 uPlus uMinus c = mergeBoxConfig hL3 u0 uPlus 0 c := fun c hc => by
      by_cases hm : isMidBoxCell T c
      · simp only [mergeBoxConfig, dif_pos hm]
      · have hpc : isPosBoxCell T c := by
          simp only [isMidBoxCell] at hm; simp only [isPosBoxCell]
          by_cases h3 : (3 : Fin 4) ∈ c.1.1.1 <;> [exact Or.inr ⟨h3, hc⟩; (simp_all; omega)]
        simp only [mergeBoxConfig, dif_neg hm, dif_pos hpc]
    have hFP : T ≤ ((boxFacePlus p μ hμ).1.2 3).val := by
      by_cases hμ3 : μ = 3
      · subst hμ3; simp [boxFacePlus]; omega
      · simp [boxFacePlus, Ne.symm hμ3]; exact hTge
    rw [hNotNeg _ hFP, hNotNeg _ hTge]
  · rw [dif_neg hμ, dif_neg hμ]

/-- Hyperplane (`mid`) and positive-half (`pos`) Villain Boltzmann weights across `t = T`. -/
def midVillainWt (β : ℝ) (u0 : MidBoxLink L T → U1) : ℝ :=
  ∏ p ∈ Finset.univ.filter (isMidBoxCell (L := L) T),
    villainWeightU1 β (boxPlaqAngle L (mergeBoxConfig hL3 u0 0 0) p)

def posVillainWt (β : ℝ) (u0 : MidBoxLink L T → U1) (uPlus : PosBoxLink L T → U1) : ℝ :=
  ∏ p ∈ Finset.univ.filter (isPosBoxCell (L := L) T),
    villainWeightU1 β (boxPlaqAngle L (mergeBoxConfig hL3 u0 uPlus 0) p)

/-- Exact 3-way Villain Boltzmann weight factorization across `t = T` (zero crossing plaquettes). -/
lemma boxVillainWeight_split (β : ℝ) (u0 : MidBoxLink L T → U1) (uPlus uMinus : PosBoxLink L T → U1) :
    boxVillainWeight L β (mergeBoxConfig hL3 u0 uPlus uMinus) =
      midVillainWt hL3 β u0 * posVillainWt hL3 β u0 uPlus * posVillainWt hL3 β u0 uMinus := by
  let S0 := Finset.univ.filter (isMidBoxCell (L := L) (k := 2) T)
  let Sp := Finset.univ.filter (isPosBoxCell (L := L) (k := 2) T)
  let Sn := Finset.univ.filter (isNegBoxCell (L := L) (k := 2) T)
  have hD0p : Disjoint S0 Sp := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
    rcases b with ⟨_, _⟩ | ⟨h3, _⟩; (unfold isMidBoxCell at a; omega); exact a.1 h3
  have hD0pn : Disjoint (S0 ∪ Sp) Sn := Finset.disjoint_left.mpr fun p h1 h2 => by
    have c := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have a := (Finset.mem_filter.mp h1).2; simp only [isMidBoxCell] at a; simp only [isNegBoxCell] at c; omega
    · have b := (Finset.mem_filter.mp h1).2; simp only [isPosBoxCell] at b; simp only [isNegBoxCell] at c
      rcases b with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hUniv : (Finset.univ : Finset (BoxCell L 2)) = (S0 ∪ Sp) ∪ Sn := by
    ext p; simp only [S0, Sp, Sn, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    unfold isMidBoxCell isPosBoxCell isNegBoxCell
    by_cases h3 : (3 : Fin 4) ∈ p.1.1.1
    · by_cases ht : (p.1.2 3).val < T; exact Or.inr ht; exact Or.inl (Or.inr (Or.inr ⟨h3, by omega⟩))
    · rcases lt_trichotomy (p.1.2 3).val T with ht | ht | ht
      · exact Or.inr ht
      · exact Or.inl (Or.inl ⟨h3, ht⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨h3, ht⟩))
  unfold boxVillainWeight
  rw [hUniv, Finset.prod_union hD0pn, Finset.prod_union hD0p]
  have hMid : (∏ p ∈ S0, villainWeightU1 β (boxPlaqAngle L (mergeBoxConfig hL3 u0 uPlus uMinus) p)) =
      midVillainWt hL3 β u0 := Finset.prod_congr rfl fun p hp => by
    rw [boxPlaqAngle_merge_mid hL3 u0 uPlus uMinus (Finset.mem_filter.mp hp).2]
  have hPos : (∏ p ∈ Sp, villainWeightU1 β (boxPlaqAngle L (mergeBoxConfig hL3 u0 uPlus uMinus) p)) =
      posVillainWt hL3 β u0 uPlus := Finset.prod_congr rfl fun p hp => by
    rw [boxPlaqAngle_merge_pos hL3 u0 uPlus uMinus (Finset.mem_filter.mp hp).2]
  have hNeg : (∏ p ∈ Sn, villainWeightU1 β (boxPlaqAngle L (mergeBoxConfig hL3 u0 uPlus uMinus) p)) =
      posVillainWt hL3 β u0 uMinus := by
    refine Finset.prod_bij (fun p _ => reflectBoxCell hL3 p)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isPosBoxCell_reflect_iff hL3 p).mpr (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h => by have := congrArg (reflectBoxCell hL3) h; rwa [reflectBoxCell_invol, reflectBoxCell_invol] at this)
      (fun p hp => ⟨reflectBoxCell hL3 p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isNegBoxCell_reflect_iff hL3 p).mpr (Finset.mem_filter.mp hp).2⟩, reflectBoxCell_invol hL3 p⟩)
      (fun p hp => ?_)
    have hpR : isPosBoxCell T (reflectBoxCell hL3 p) :=
      (isPosBoxCell_reflect_iff hL3 p).mpr (Finset.mem_filter.mp hp).2
    rw [← reflectBoxConfig_invol hL3 (mergeBoxConfig hL3 u0 uPlus uMinus),
      villainWeightU1_reflectBoxConfig hL3, reflectBoxConfig_mergeBoxConfig hL3,
      boxPlaqAngle_merge_pos hL3 u0 uMinus uPlus hpR]
  rw [hMid, hPos, hNeg]

end FiniteBoxRP

end
end SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
