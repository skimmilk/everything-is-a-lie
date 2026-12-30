/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.Box4DComplex

/-!
# Exact Discrete Integer Poincaré Homotopy, Maximal Spanning Tree & Bounds on `Λ_L`

Constructs the coordinate-by-coordinate discrete Poincaré chain homotopy on any free-boundary
4D cubical box `Λ_L = ∏_{μ=0}^3 {0, ..., L_μ - 1}` (`∀ μ, NeZero (L μ)`):

1. Single-coordinate projection `projCoord R L μ k` and homotopy `hCoord R L μ k` satisfying
   `d_k ∘ h_μ + h_μ ∘ d_{k+1} = id - proj_μ` (`bd_hCoord_add_hCoord_bd`) and
   `d_k ∘ proj_μ = proj_μ ∘ d_k` (`bd_projCoord`).
2. Composed 4-coordinate `R`-linear Poincaré homotopy `poincareH R L k` satisfying
   `d_k (H_k ω) + H_{k+1} (d_{k+1} ω) = ω` (`poincareH_homotopy`), giving exact acyclicity
   `H^k(Λ_L; R) = 0` for all `k ≥ 1` (`bd_poincareH_of_closed`), in particular
   `H²(Λ_L; ℤ) = H³(Λ_L; ℤ) = 0` (contrasting with periodic `T⁴(N)`).
3. Canonical lexicographic maximal spanning tree `isTreeEdge` on `Λ_L`:
   - `poincareH_one_eq_zero_on_tree`: `H_1(z)` vanishes on tree edges;
   - `poincareH_one_bd_eq_self`: `H_1(d₁ g) = g` for every tree-gauge-fixed 1-cochain `g`;
   - Exact bijection `box2DecompEquiv`:
     `{ρ ∈ R^{C³} // d₃ ρ = 0} × {g ∈ R^{C¹} // g|_T = 0} ≃ R^{C²}`, `(ρ, g) ↦ H₂(ρ) + d₁ g`.
4. Quantitative `L^∞` bound `abs_poincareH_le`: `|H_k(ω)(d)| ≤ 4 ∑_c |ω(c)|` and cast
   compatibility `poincareH_int_cast`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave

section CoordHomotopy

lemma boxCell_ext {L : Fin 4 → ℕ} {k : ℕ} {c₁ c₂ : BoxCell L k}
    (h1 : c₁.1.1.1 = c₂.1.1.1) (h2 : ∀ ρ : Fin 4, (c₁.1.2 ρ).val = (c₂.1.2 ρ).val) :
    c₁ = c₂ :=
  Subtype.ext (Prod.ext (Subtype.ext h1) (funext fun ρ => Fin.ext (h2 ρ)))

/-- Vertex obtained by setting coordinate `μ` to `0` in `BoxVertex L`. -/
def boxZeroAt {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] (x : BoxVertex L) (μ : Fin 4) : BoxVertex L :=
  Function.update x μ ⟨0, Nat.pos_of_ne_zero (NeZero.ne (L μ))⟩

/-- `k`-cell projected to the `x_μ = 0` hyperplane (when `μ ∉ c.dir`). -/
def boxCellZeroAt {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {k : ℕ}
    (c : BoxCell L k) (μ : Fin 4) (hμ : μ ∉ c.1.1.1) : BoxCell L k :=
  ⟨(c.1.1, boxZeroAt c.1.2 μ), fun ν hν => by
    have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
    simpa [boxZeroAt, hne] using c.2 ν hν⟩

/-- `(k+1)`-cell obtained by inserting direction `μ ∉ d.dir` at coordinate height `t < (d.x μ).val`. -/
def boxInsertAt {L : Fin 4 → ℕ} {k : ℕ} (d : BoxCell L k) (μ : Fin 4) (hμ : μ ∉ d.1.1.1)
    (t : Fin (d.1.2 μ).val) : BoxCell L (k + 1) :=
  ⟨(⟨insert μ d.1.1.1, card_insert_of_not_mem d.1.1.2 hμ⟩,
    Function.update d.1.2 μ ⟨t.val, Nat.lt_trans t.isLt (d.1.2 μ).isLt⟩),
    fun ν hν => by
      dsimp only at hν ⊢
      rcases Finset.mem_insert.mp hν with rfl | hν'
      · simp only [Function.update_self]; have := t.isLt; have := (d.1.2 ν).isLt; omega
      · have hne : ν ≠ μ := fun h => hμ (h ▸ hν')
        simp only [Function.update_of_ne hne]; exact d.2 ν hν'⟩

/-- Coordinate projection `proj_μ : BCochain R L k →ₗ[R] BCochain R L k` onto the `x_μ = 0` slice. -/
def projCoord (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (μ : Fin 4) (k : ℕ) :
    BCochain R L k →ₗ[R] BCochain R L k where
  toFun ω c := if h : μ ∉ c.1.1.1 then ω (boxCellZeroAt c μ h) else 0
  map_add' ω₁ ω₂ := by ext c; simp only [Pi.add_apply]; by_cases h : μ ∉ c.1.1.1 <;> simp [h]
  map_smul' r ω := by ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; by_cases h : μ ∉ c.1.1.1 <;> simp [h]

/-- Single-coordinate prism homotopy `h_μ : BCochain R L (k + 1) →ₗ[R] BCochain R L k`. -/
def hCoord (R : Type*) [CommRing R] (L : Fin 4 → ℕ) (μ : Fin 4) (k : ℕ) :
    BCochain R L (k + 1) →ₗ[R] BCochain R L k where
  toFun ω d :=
    if h : μ ∉ d.1.1.1 then
      (orientSign μ (insert μ d.1.1.1) : R) * ∑ t : Fin (d.1.2 μ).val, ω (boxInsertAt d μ h t)
    else 0
  map_add' ω₁ ω₂ := by
    ext d; simp only [Pi.add_apply]; by_cases h : μ ∉ d.1.1.1
    · rw [dif_pos h, dif_pos h, dif_pos h, Finset.sum_add_distrib, mul_add]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  map_smul' r ω := by
    ext d; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; by_cases h : μ ∉ d.1.1.1
    · rw [dif_pos h, dif_pos h, ← Finset.mul_sum]; ring
    · rw [dif_neg h, dif_neg h, mul_zero]

/-- `proj_μ` commutes with the coboundary `d_k`. -/
theorem bd_projCoord (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (k : ℕ) (ω : BCochain R L k) :
    bd R L k (projCoord R L μ k ω) = projCoord R L μ (k + 1) (bd R L k ω) := by
  ext c; simp only [bd, projCoord, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hμ : μ ∈ c.1.1.1
  · rw [dif_neg (not_not.mpr hμ)]; refine Finset.sum_eq_zero fun ν _ => ?_
    by_cases hν : ν ∈ c.1.1.1
    · rw [dif_pos hν]
      by_cases hEq : ν = μ
      · subst hEq
        have hNotP : ν ∉ (boxFacePlus c ν hν).1.1.1 := Finset.notMem_erase ν c.1.1.1
        have hNotM : ν ∉ (boxFaceMinus c ν hν).1.1.1 := Finset.notMem_erase ν c.1.1.1
        rw [dif_pos hNotP, dif_pos hNotM]
        have hSame : boxCellZeroAt (boxFacePlus c ν hν) ν hNotP = boxCellZeroAt (boxFaceMinus c ν hν) ν hNotM :=
          boxCell_ext rfl fun ρ => by by_cases hρ : ρ = ν <;> simp [boxCellZeroAt, boxZeroAt, boxFacePlus, boxFaceMinus, boxStep, hρ]
        rw [hSame, sub_self, mul_zero]
      · have hInP : μ ∈ (boxFacePlus c ν hν).1.1.1 := Finset.mem_erase.mpr ⟨Ne.symm hEq, hμ⟩
        have hInM : μ ∈ (boxFaceMinus c ν hν).1.1.1 := Finset.mem_erase.mpr ⟨Ne.symm hEq, hμ⟩
        rw [dif_neg (not_not.mpr hInP), dif_neg (not_not.mpr hInM), sub_self, mul_zero]
    · rw [dif_neg hν]
  · rw [dif_pos hμ]; refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases hν : ν ∈ c.1.1.1
    · have hν' : ν ∈ (boxCellZeroAt c μ hμ).1.1.1 := hν
      have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
      have hNotP : μ ∉ (boxFacePlus c ν hν).1.1.1 := fun h => hμ (Finset.mem_of_mem_erase h)
      have hNotM : μ ∉ (boxFaceMinus c ν hν).1.1.1 := fun h => hμ (Finset.mem_of_mem_erase h)
      rw [dif_pos hν, dif_pos hν', dif_pos hNotP, dif_pos hNotM]
      have hP : boxCellZeroAt (boxFacePlus c ν hν) μ hNotP = boxFacePlus (boxCellZeroAt c μ hμ) ν hν' :=
        boxCell_ext rfl fun ρ => by
          by_cases hρμ : ρ = μ
          · subst hρμ; simp [boxCellZeroAt, boxZeroAt, boxFacePlus, boxStep, hne.symm]
          · by_cases hρν : ρ = ν
            · subst hρν; simp [boxCellZeroAt, boxZeroAt, boxFacePlus, boxStep, hρμ]
            · simp [boxCellZeroAt, boxZeroAt, boxFacePlus, boxStep, hρμ, hρν]
      have hM : boxCellZeroAt (boxFaceMinus c ν hν) μ hNotM = boxFaceMinus (boxCellZeroAt c μ hμ) ν hν' :=
        boxCell_ext rfl fun _ => rfl
      rw [hP, hM]; rfl
    · have hν' : ν ∉ (boxCellZeroAt c μ hμ).1.1.1 := hν
      rw [dif_neg hν, dif_neg hν']

private lemma orientSign_coord_cancel {μ ν : Fin 4} {J : Finset (Fin 4)}
    (hμ : μ ∉ J) (hν : ν ∈ J) :
    orientSign ν J * orientSign μ (insert μ (J.erase ν)) +
      orientSign μ (insert μ J) * orientSign ν (insert μ J) = 0 := by
  have hne : μ ≠ ν := fun h => hμ (h ▸ hν)
  have h1 := orientSign_anticomm hne (Finset.mem_insert_self μ J) (Finset.mem_insert_of_mem hν)
  have hE2 : (insert μ J).erase ν = insert μ (J.erase ν) := by
    ext ρ; simp only [Finset.mem_erase, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ => h2.elim Or.inl fun h => Or.inr ⟨h1, h⟩,
      fun h => h.elim (fun h => ⟨h ▸ hne, Or.inl h⟩) fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
  rw [Finset.erase_insert hμ, hE2] at h1
  linear_combination (orientSign μ (insert μ J) * orientSign μ (insert μ (J.erase ν))) * h1
    - (orientSign ν J * orientSign μ (insert μ (J.erase ν))) * orientSign_sq μ (insert μ J)
    - (orientSign μ (insert μ J) * orientSign ν (insert μ J)) * orientSign_sq μ (insert μ (J.erase ν))

private lemma fin_sum_telescope {R : Type*} [CommRing R] {n : ℕ} (f : Fin (n + 1) → R) :
    ∑ t : Fin n, (f t.succ - f t.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h := ih (fun t => f t.succ)
    simp only [Fin.succ_castSucc] at h ⊢
    rw [h, Fin.succ_last, Fin.castSucc_zero]; ring

/-- Exact single-coordinate chain homotopy `d_k ∘ h_μ + h_μ ∘ d_{k+1} = id - proj_μ`. -/
theorem bd_hCoord_add_hCoord_bd (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (k : ℕ) (ω : BCochain R L (k + 1)) :
    bd R L k (hCoord R L μ k ω) + hCoord R L μ (k + 1) (bd R L (k + 1) ω) =
      ω - projCoord R L μ (k + 1) ω := by
  ext c; simp only [Pi.add_apply, Pi.sub_apply, bd, hCoord, projCoord, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hμ : μ ∈ c.1.1.1
  · rw [dif_neg (not_not.mpr hμ), dif_neg (not_not.mpr hμ), add_zero, sub_zero, Finset.sum_eq_single μ]
    · rw [dif_pos hμ]
      have hNotP : μ ∉ (boxFacePlus c μ hμ).1.1.1 := Finset.notMem_erase μ c.1.1.1
      have hNotM : μ ∉ (boxFaceMinus c μ hμ).1.1.1 := Finset.notMem_erase μ c.1.1.1
      rw [dif_pos hNotP, dif_pos hNotM,
        show insert μ (boxFacePlus c μ hμ).1.1.1 = c.1.1.1 from Finset.insert_erase hμ,
        show insert μ (boxFaceMinus c μ hμ).1.1.1 = c.1.1.1 from Finset.insert_erase hμ]
      set n : ℕ := (c.1.2 μ).val
      have hValP : ((boxFacePlus c μ hμ).1.2 μ).val = n + 1 := boxStep_self c.1.2 μ (c.2 μ hμ)
      have hSplit : (∑ t : Fin ((boxFacePlus c μ hμ).1.2 μ).val, ω (boxInsertAt (boxFacePlus c μ hμ) μ hNotP t)) -
          (∑ t : Fin ((boxFaceMinus c μ hμ).1.2 μ).val, ω (boxInsertAt (boxFaceMinus c μ hμ) μ hNotM t)) = ω c := by
        let g : Fin (n + 1) → R := fun t => ω (boxInsertAt (boxFacePlus c μ hμ) μ hNotP (Fin.cast hValP.symm t))
        have hPsum : (∑ t : Fin ((boxFacePlus c μ hμ).1.2 μ).val, ω (boxInsertAt (boxFacePlus c μ hμ) μ hNotP t)) =
            ∑ t : Fin (n + 1), g t := Fintype.sum_equiv (finCongr hValP) _ _ fun t => by simp [g]
        have hMsum : (∑ t : Fin ((boxFaceMinus c μ hμ).1.2 μ).val, ω (boxInsertAt (boxFaceMinus c μ hμ) μ hNotM t)) =
            ∑ t : Fin n, g t.castSucc :=
          Finset.sum_congr rfl fun t _ => congrArg ω (boxCell_ext rfl fun ρ => by
            by_cases hρ : ρ = μ
            · subst hρ; simp [boxInsertAt, boxFacePlus, boxFaceMinus, boxStep]
              rfl
            · simp [boxInsertAt, boxFacePlus, boxFaceMinus, boxStep, hρ])
        rw [hPsum, hMsum, Fin.sum_univ_castSucc, add_sub_cancel_left]
        exact congrArg ω (boxCell_ext (Finset.insert_erase hμ) fun ρ => by
          by_cases hρ : ρ = μ
          · subst hρ; simp [boxInsertAt, boxFacePlus, boxStep, n]; rfl
          · simp [boxInsertAt, boxFacePlus, boxStep, hρ])
      have hSignSq : (orientSign μ c.1.1.1 : R) * (orientSign μ c.1.1.1 : R) = 1 := by
        have h := congrArg (Int.cast (R := R)) (orientSign_sq μ c.1.1.1); push_cast at h; exact h
      rw [← mul_sub, hSplit]; linear_combination ω c * hSignSq
    · intro ν _ hne
      by_cases hν : ν ∈ c.1.1.1
      · have hInP : ¬ (μ ∉ (boxFacePlus c ν hν).1.1.1) := not_not.mpr (Finset.mem_erase.mpr ⟨hne.symm, hμ⟩)
        have hInM : ¬ (μ ∉ (boxFaceMinus c ν hν).1.1.1) := not_not.mpr (Finset.mem_erase.mpr ⟨hne.symm, hμ⟩)
        rw [dif_pos hν, dif_neg hInP, dif_neg hInM, sub_self, mul_zero]
      · rw [dif_neg hν]
    · intro h; exact absurd (Finset.mem_univ μ) h
  · rw [dif_pos hμ, dif_pos hμ]
    set n : ℕ := (c.1.2 μ).val
    have hμIn : ∀ t : Fin n, μ ∈ (boxInsertAt c μ hμ t).1.1.1 := fun _ => Finset.mem_insert_self μ c.1.1.1
    have hνIn : ∀ {ν : Fin 4} (hν : ν ∈ c.1.1.1) (t : Fin n), ν ∈ (boxInsertAt c μ hμ t).1.1.1 :=
      fun hν _ => Finset.mem_insert_of_mem hν
    let T_tel : R := (orientSign μ (insert μ c.1.1.1) : R) *
      ∑ t : Fin n, (orientSign μ (insert μ c.1.1.1) : R) *
        (ω (boxFacePlus (boxInsertAt c μ hμ t) μ (hμIn t)) - ω (boxFaceMinus (boxInsertAt c μ hμ t) μ (hμIn t)))
    let T_cross : Fin 4 → R := fun ν =>
      if hν : ν ∈ c.1.1.1 then
        (orientSign μ (insert μ c.1.1.1) : R) * (orientSign ν (insert μ c.1.1.1) : R) *
          ∑ t : Fin n, (ω (boxFacePlus (boxInsertAt c μ hμ t) ν (hνIn hν t)) -
            ω (boxFaceMinus (boxInsertAt c μ hμ t) ν (hνIn hν t)))
      else 0
    have hTelEq : T_tel = ω c - ω (boxCellZeroAt c μ hμ) := by
      dsimp only [T_tel]; rw [← Finset.mul_sum]
      have hSignSq : (orientSign μ (insert μ c.1.1.1) : R) * (orientSign μ (insert μ c.1.1.1) : R) = 1 := by
        have h := congrArg (Int.cast (R := R)) (orientSign_sq μ (insert μ c.1.1.1)); push_cast at h; exact h
      have hMul : (orientSign μ (insert μ c.1.1.1) : R) * ((orientSign μ (insert μ c.1.1.1) : R) *
          ∑ t : Fin n, (ω (boxFacePlus (boxInsertAt c μ hμ t) μ (hμIn t)) - ω (boxFaceMinus (boxInsertAt c μ hμ t) μ (hμIn t)))) =
          ∑ t : Fin n, (ω (boxFacePlus (boxInsertAt c μ hμ t) μ (hμIn t)) - ω (boxFaceMinus (boxInsertAt c μ hμ t) μ (hμIn t))) := by
        linear_combination (∑ t : Fin n, (ω (boxFacePlus (boxInsertAt c μ hμ t) μ (hμIn t)) -
          ω (boxFaceMinus (boxInsertAt c μ hμ t) μ (hμIn t)))) * hSignSq
      rw [hMul]
      let f : Fin (n + 1) → R := fun t =>
        ω ⟨(c.1.1, Function.update c.1.2 μ ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.succ_le_of_lt (c.1.2 μ).isLt)⟩),
          fun ν hν => by have hne : ν ≠ μ := fun h => hμ (h ▸ hν); simpa [hne] using c.2 ν hν⟩
      have hSumF : ∑ t : Fin n, (ω (boxFacePlus (boxInsertAt c μ hμ t) μ (hμIn t)) -
            ω (boxFaceMinus (boxInsertAt c μ hμ t) μ (hμIn t))) = ∑ t : Fin n, (f t.succ - f t.castSucc) :=
        Finset.sum_congr rfl fun t _ => by
          congr 1
          · exact congrArg ω (boxCell_ext (Finset.erase_insert hμ) fun ρ => by
              by_cases hρ : ρ = μ <;> simp [boxFacePlus, boxInsertAt, boxStep, hρ])
          · exact congrArg ω (boxCell_ext (Finset.erase_insert hμ) fun ρ => by
              by_cases hρ : ρ = μ <;> simp [boxFaceMinus, boxInsertAt, hρ])
      rw [hSumF, fin_sum_telescope]
      exact congrArg₂ (· - ·)
        (congrArg ω (boxCell_ext rfl fun ρ => by by_cases hρ : ρ = μ <;> simp [hρ, n]))
        (congrArg ω (boxCell_ext rfl fun ρ => by by_cases hρ : ρ = μ <;> simp [boxCellZeroAt, boxZeroAt, hρ]))
    have hRHS_split : (orientSign μ (insert μ c.1.1.1) : R) *
        ∑ t : Fin n, ∑ ν : Fin 4,
          (if h : ν ∈ (boxInsertAt c μ hμ t).1.1.1 then
            (orientSign ν (boxInsertAt c μ hμ t).1.1.1 : R) *
              (ω (boxFacePlus (boxInsertAt c μ hμ t) ν h) - ω (boxFaceMinus (boxInsertAt c μ hμ t) ν h)) else 0) =
        T_tel + ∑ ν : Fin 4, T_cross ν := by
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]
      have hμTerm : (orientSign μ (insert μ c.1.1.1) : R) * ∑ t : Fin n,
          (if h : μ ∈ (boxInsertAt c μ hμ t).1.1.1 then
            (orientSign μ (boxInsertAt c μ hμ t).1.1.1 : R) *
              (ω (boxFacePlus (boxInsertAt c μ hμ t) μ h) - ω (boxFaceMinus (boxInsertAt c μ hμ t) μ h)) else 0) = T_tel := by
        dsimp only [T_tel]; congr 1; refine Finset.sum_congr rfl fun t _ => by rw [dif_pos (hμIn t)]; rfl
      rw [hμTerm]; congr 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ), show T_cross μ = 0 by simp [T_cross, hμ], zero_add]
      refine Finset.sum_congr rfl fun ν hνE => ?_
      have hne : ν ≠ μ := Finset.ne_of_mem_erase hνE
      dsimp only [T_cross]; by_cases hν : ν ∈ c.1.1.1
      · rw [dif_pos hν, mul_assoc, Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by rw [dif_pos (hνIn hν t)]; dsimp only [boxInsertAt]
      · rw [dif_neg hν]
        have hNot : ∀ t : Fin n, ν ∉ (boxInsertAt c μ hμ t).1.1.1 := fun t h => (Finset.mem_insert.mp h).elim hne hν
        simp [hNot]
    rw [hRHS_split, ← add_assoc, add_comm _ T_tel, add_assoc, hTelEq]
    suffices hZero : (∑ ν : Fin 4, if hν : ν ∈ c.1.1.1 then
        (orientSign ν c.1.1.1 : R) *
          ((if h : μ ∉ (boxFacePlus c ν hν).1.1.1 then
              (orientSign μ (insert μ (boxFacePlus c ν hν).1.1.1) : R) *
                ∑ t : Fin ((boxFacePlus c ν hν).1.2 μ).val, ω (boxInsertAt (boxFacePlus c ν hν) μ h t) else 0) -
           (if h : μ ∉ (boxFaceMinus c ν hν).1.1.1 then
              (orientSign μ (insert μ (boxFaceMinus c ν hν).1.1.1) : R) *
                ∑ t : Fin ((boxFaceMinus c ν hν).1.2 μ).val, ω (boxInsertAt (boxFaceMinus c ν hν) μ h t) else 0))
        else 0) + ∑ ν : Fin 4, T_cross ν = 0 by rw [hZero, add_zero]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun ν _ => ?_; dsimp only [T_cross]
    by_cases hν : ν ∈ c.1.1.1
    · have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
      have hNotP : μ ∉ (boxFacePlus c ν hν).1.1.1 := fun h => hμ (Finset.mem_of_mem_erase h)
      have hNotM : μ ∉ (boxFaceMinus c ν hν).1.1.1 := fun h => hμ (Finset.mem_of_mem_erase h)
      rw [dif_pos hν, dif_pos hν, dif_pos hNotP, dif_pos hNotM]
      have hValP : ((boxFacePlus c ν hν).1.2 μ).val = n := by
        change (boxStep c.1.2 ν (c.2 ν hν) μ).val = n; rw [boxStep_ne _ _ hne.symm]
      have hDirSwap : insert μ (c.1.1.1.erase ν) = (insert μ c.1.1.1).erase ν := by
        ext ρ; simp only [Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun h => h.elim (fun h1 => ⟨h1 ▸ hne.symm, Or.inl h1⟩) fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩,
          fun ⟨h1, h2⟩ => h2.elim Or.inl fun h => Or.inr ⟨h1, h⟩⟩
      have hSumMatch : (∑ t : Fin ((boxFacePlus c ν hν).1.2 μ).val, ω (boxInsertAt (boxFacePlus c ν hν) μ hNotP t)) -
          (∑ t : Fin ((boxFaceMinus c ν hν).1.2 μ).val, ω (boxInsertAt (boxFaceMinus c ν hν) μ hNotM t)) =
          ∑ t : Fin n, (ω (boxFacePlus (boxInsertAt c μ hμ t) ν (hνIn hν t)) -
            ω (boxFaceMinus (boxInsertAt c μ hμ t) ν (hνIn hν t))) := by
        rw [Finset.sum_sub_distrib]; congr 1
        · exact Fintype.sum_equiv (finCongr hValP) _ _ fun t => congrArg ω (boxCell_ext hDirSwap fun ρ => by
            by_cases hρμ : ρ = μ
            · subst hρμ; simp [boxInsertAt, boxFacePlus, boxStep, hne.symm]; rfl
            · by_cases hρν : ρ = ν
              · subst hρν; simp [boxInsertAt, boxFacePlus, boxStep, hρμ]
              · simp [boxInsertAt, boxFacePlus, boxStep, hρμ, hρν])
        · exact Finset.sum_congr rfl fun t _ => congrArg ω (boxCell_ext hDirSwap fun _ => rfl)
      have hCancel : (orientSign ν c.1.1.1 : R) * (orientSign μ (insert μ (c.1.1.1.erase ν)) : R) +
          (orientSign μ (insert μ c.1.1.1) : R) * (orientSign ν (insert μ c.1.1.1) : R) = 0 := by
        have h := congrArg (Int.cast (R := R)) (orientSign_coord_cancel hμ hν); push_cast at h; exact h
      change (orientSign ν c.1.1.1 : R) * ((orientSign μ (insert μ (c.1.1.1.erase ν)) : R) * _ -
        (orientSign μ (insert μ (c.1.1.1.erase ν)) : R) * _) + _ = 0
      rw [← mul_sub, hSumMatch]
      linear_combination (∑ t : Fin n, (ω (boxFacePlus (boxInsertAt c μ hμ t) ν (hνIn hν t)) -
        ω (boxFaceMinus (boxInsertAt c μ hμ t) ν (hνIn hν t)))) * hCancel
    · rw [dif_neg hν, dif_neg hν, add_zero]

end CoordHomotopy

/-! ### 2. Full 4D Discrete Poincaré Homotopy, Maximal Spanning Tree & Exact Decomposition -/

section FullPoincare

/-- Full 4-coordinate discrete Poincaré homotopy `H_k : BCochain R L (k + 1) →ₗ[R] BCochain R L k`. -/
def poincareH (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (k : ℕ) :
    BCochain R L (k + 1) →ₗ[R] BCochain R L k :=
  hCoord R L 0 k +
  (hCoord R L 1 k).comp (projCoord R L 0 (k + 1)) +
  (hCoord R L 2 k).comp ((projCoord R L 1 (k + 1)).comp (projCoord R L 0 (k + 1))) +
  (hCoord R L 3 k).comp ((projCoord R L 2 (k + 1)).comp ((projCoord R L 1 (k + 1)).comp (projCoord R L 0 (k + 1))))

private lemma projCoord_all_eq_zero (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (k : ℕ) (ω : BCochain R L (k + 1)) :
    projCoord R L 3 (k + 1) (projCoord R L 2 (k + 1) (projCoord R L 1 (k + 1) (projCoord R L 0 (k + 1) ω))) = 0 := by
  ext c; obtain ⟨μ, hμ⟩ : c.1.1.1.Nonempty := Finset.card_pos.mp (by rw [c.1.1.2]; omega)
  simp only [projCoord, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  by_cases h3 : (3 : Fin 4) ∉ c.1.1.1 <;> by_cases h2 : (2 : Fin 4) ∉ c.1.1.1 <;>
    by_cases h1 : (1 : Fin 4) ∉ c.1.1.1 <;> by_cases h0 : (0 : Fin 4) ∉ c.1.1.1
  · fin_cases μ <;> contradiction
  all_goals simp [boxCellZeroAt, h3, h2, h1, h0]

/-- **Exact 4D Cubical Poincaré Chain Homotopy:** `d_k (H_k ω) + H_{k+1} (d_{k+1} ω) = ω`. -/
theorem poincareH_homotopy (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (k : ℕ) (ω : BCochain R L (k + 1)) :
    bd R L k (poincareH R L k ω) + poincareH R L (k + 1) (bd R L (k + 1) ω) = ω := by
  let p0 := projCoord R L 0 (k + 1) ω; let p1 := projCoord R L 1 (k + 1) p0
  let p2 := projCoord R L 2 (k + 1) p1; let p3 := projCoord R L 3 (k + 1) p2
  have h0 := bd_hCoord_add_hCoord_bd R L 0 k ω; have h1 := bd_hCoord_add_hCoord_bd R L 1 k p0
  have h2 := bd_hCoord_add_hCoord_bd R L 2 k p1; have h3 := bd_hCoord_add_hCoord_bd R L 3 k p2
  have hp3 : p3 = 0 := projCoord_all_eq_zero R L k ω
  have hd0 : bd R L (k + 1) p0 = projCoord R L 0 (k + 2) (bd R L (k + 1) ω) := bd_projCoord R L 0 (k + 1) ω
  have hd1 : bd R L (k + 1) p1 = projCoord R L 1 (k + 2) (projCoord R L 0 (k + 2) (bd R L (k + 1) ω)) := by
    rw [bd_projCoord R L 1 (k + 1) p0, hd0]
  have hd2 : bd R L (k + 1) p2 =
      projCoord R L 2 (k + 2) (projCoord R L 1 (k + 2) (projCoord R L 0 (k + 2) (bd R L (k + 1) ω))) := by
    rw [bd_projCoord R L 2 (k + 1) p1, hd1]
  rw [hd0] at h1; rw [hd1] at h2; rw [hd2] at h3
  ext c; have c0 := congrFun h0 c; have c1 := congrFun h1 c; have c2 := congrFun h2 c
  have c3 := congrFun h3 c; have cp3 : p3 c = 0 := congrFun hp3 c
  simp only [poincareH, LinearMap.add_apply, LinearMap.comp_apply, map_add, Pi.add_apply, Pi.sub_apply] at c0 c1 c2 c3 ⊢
  change _ = _ at cp3; linear_combination c0 + c1 + c2 + c3 - cp3

/-- **Exact Acyclicity of `Λ_L` (`H^{k+1}(Λ_L; R) = 0`):** every closed `(k+1)`-cochain is exact. -/
theorem bd_poincareH_of_closed (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {k : ℕ} {ω : BCochain R L (k + 1)} (hClosed : bd R L (k + 1) ω = 0) :
    bd R L k (poincareH R L k ω) = ω := by
  have h := poincareH_homotopy R L k ω; rw [hClosed, map_zero, add_zero] at h; exact h

/-- Canonical lexicographic maximal spanning tree of the 4D cubical box `Λ_L`. -/
def isTreeEdge {L : Fin 4 → ℕ} (e : BoxCell L 1) : Prop :=
  (0 : Fin 4) ∈ e.1.1.1 ∨
  ((1 : Fin 4) ∈ e.1.1.1 ∧ (e.1.2 0).val = 0) ∨
  ((2 : Fin 4) ∈ e.1.1.1 ∧ (e.1.2 0).val = 0 ∧ (e.1.2 1).val = 0) ∨
  ((3 : Fin 4) ∈ e.1.1.1 ∧ (e.1.2 0).val = 0 ∧ (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0)

instance instDecidableIsTreeEdge {L : Fin 4 → ℕ} (e : BoxCell L 1) : Decidable (isTreeEdge e) := by
  unfold isTreeEdge; infer_instance

/-- `H_1(z)` vanishes identically on every tree edge `e ∈ T`. -/
theorem poincareH_one_eq_zero_on_tree (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (z : BCochain R L 2) {e : BoxCell L 1} (he : isTreeEdge e) :
    poincareH R L 1 z e = 0 := by
  have hSumZero : ∀ {μ : Fin 4} {ω : BCochain R L 2}, (e.1.2 μ).val = 0 → hCoord R L μ 1 ω e = 0 := fun {μ _} h0 => by
    simp only [hCoord, LinearMap.coe_mk, AddHom.coe_mk]; by_cases h : μ ∉ e.1.1.1
    · rw [dif_pos h]; exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => by have := t.isLt; omega)
    · rw [dif_neg h]
  have hInZero : ∀ {μ : Fin 4} {ω : BCochain R L 2}, μ ∈ e.1.1.1 → hCoord R L μ 1 ω e = 0 := fun hm => by
    simp [hCoord, hm]
  have hKillH : ∀ {μ ν : Fin 4} {ω : BCochain R L 2}, ν ∈ e.1.1.1 →
      hCoord R L μ 1 (projCoord R L ν 2 ω) e = 0 := fun {μ ν ω} hν => by
    simp only [hCoord, LinearMap.coe_mk, AddHom.coe_mk]; by_cases hμ : μ ∉ e.1.1.1
    · rw [dif_pos hμ]
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => by simp [projCoord, boxInsertAt, Finset.mem_insert_of_mem hν])
    · rw [dif_neg hμ]
  have hKillH' : ∀ {μ ν ρ : Fin 4} {ω : BCochain R L 2}, ν ∈ e.1.1.1 →
      hCoord R L μ 1 (projCoord R L ρ 2 (projCoord R L ν 2 ω)) e = 0 := fun {μ ν ρ ω} hν => by
    simp only [hCoord, LinearMap.coe_mk, AddHom.coe_mk]; by_cases hμ : μ ∉ e.1.1.1
    · rw [dif_pos hμ]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => ?_)
      simp only [projCoord, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hρ : ρ ∉ (boxInsertAt e μ hμ t).1.1.1
      · rw [dif_pos hρ]; simp [boxCellZeroAt, boxInsertAt, Finset.mem_insert_of_mem hν]
      · rw [dif_neg hρ]
    · rw [dif_neg hμ]
  have hKill3 : ∀ (ω : BCochain R L 2),
      hCoord R L 3 1 (projCoord R L 2 2 (projCoord R L 1 2 (projCoord R L 0 2 ω))) e = 0 := fun ω => by
    obtain ⟨ν, hν⟩ : e.1.1.1.Nonempty := Finset.card_pos.mp (by rw [e.1.1.2]; omega)
    simp only [hCoord, LinearMap.coe_mk, AddHom.coe_mk]; by_cases h3 : (3 : Fin 4) ∉ e.1.1.1
    · rw [dif_pos h3]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => ?_)
      simp only [projCoord, LinearMap.coe_mk, AddHom.coe_mk]
      have hν' : ν ∈ (boxInsertAt e 3 h3 t).1.1.1 := Finset.mem_insert_of_mem hν
      by_cases ha : (2 : Fin 4) ∉ (boxInsertAt e 3 h3 t).1.1.1 <;>
        by_cases hb : (1 : Fin 4) ∉ (boxInsertAt e 3 h3 t).1.1.1 <;>
        by_cases hc : (0 : Fin 4) ∉ (boxInsertAt e 3 h3 t).1.1.1
      · fin_cases ν <;> contradiction
      all_goals simp [boxCellZeroAt, ha, hb, hc]
    · rw [dif_neg h3]
  simp only [poincareH, LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, hKill3, add_zero]
  rcases he with h0 | ⟨h1, hz0⟩ | ⟨h2, hz0, hz1⟩ | ⟨h3, hz0, hz1, hz2⟩
  · rw [hInZero h0, hKillH h0, hKillH' h0]; ring
  · rw [hSumZero hz0, hInZero h1, hKillH h1]; ring
  · rw [hSumZero hz0, hSumZero hz1, hInZero h2]; ring
  · rw [hSumZero hz0, hSumZero hz1, hSumZero hz2]; ring

/-- If a 1-cochain `g` vanishes on every tree edge, then `H_0(g) = 0`. -/
theorem poincareH_zero_eq_zero_of_tree_zero (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {g : BCochain R L 1} (hg : ∀ e : BoxCell L 1, isTreeEdge e → g e = 0) :
    poincareH R L 0 g = 0 := by
  ext v; have hvDir : v.1.1.1 = ∅ := Finset.card_eq_zero.mp v.1.1.2
  simp only [poincareH, LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, Pi.zero_apply]
  have h0 : hCoord R L 0 0 g v = 0 := by
    simp only [hCoord, LinearMap.coe_mk, AddHom.coe_mk, hvDir, Finset.notMem_empty, not_false_eq_true, ↓reduceDIte]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => hg _ (Or.inl (Finset.mem_insert_self 0 _)))
  have h1 : hCoord R L 1 0 (projCoord R L 0 1 g) v = 0 := by
    simp only [hCoord, projCoord, LinearMap.coe_mk, AddHom.coe_mk, hvDir, Finset.notMem_empty, not_false_eq_true, ↓reduceDIte]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => ?_)
    by_cases hnot : (0 : Fin 4) ∉ (boxInsertAt v 1 (by simp [hvDir]) t).1.1.1
    · rw [dif_pos hnot]; exact hg _ (Or.inr (Or.inl ⟨Finset.mem_insert_self 1 _, by simp [boxCellZeroAt, boxZeroAt]⟩))
    · rw [dif_neg hnot]
  have h2 : hCoord R L 2 0 (projCoord R L 1 1 (projCoord R L 0 1 g)) v = 0 := by
    simp only [hCoord, projCoord, LinearMap.coe_mk, AddHom.coe_mk, hvDir, Finset.notMem_empty, not_false_eq_true, ↓reduceDIte]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => ?_)
    by_cases h1n : (1 : Fin 4) ∉ (boxInsertAt v 2 (by simp [hvDir]) t).1.1.1
    · rw [dif_pos h1n]; by_cases h0n : (0 : Fin 4) ∉ (boxCellZeroAt (boxInsertAt v 2 (by simp [hvDir]) t) 1 h1n).1.1.1
      · rw [dif_pos h0n]; exact hg _ (Or.inr (Or.inr (Or.inl ⟨Finset.mem_insert_self 2 _,
          by simp [boxCellZeroAt, boxZeroAt], by simp [boxCellZeroAt, boxZeroAt]⟩)))
      · rw [dif_neg h0n]
    · rw [dif_neg h1n]
  have h3 : hCoord R L 3 0 (projCoord R L 2 1 (projCoord R L 1 1 (projCoord R L 0 1 g))) v = 0 := by
    simp only [hCoord, projCoord, LinearMap.coe_mk, AddHom.coe_mk, hvDir, Finset.notMem_empty, not_false_eq_true, ↓reduceDIte]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => ?_)
    by_cases h2n : (2 : Fin 4) ∉ (boxInsertAt v 3 (by simp [hvDir]) t).1.1.1
    · rw [dif_pos h2n]
      by_cases h1n : (1 : Fin 4) ∉ (boxCellZeroAt (boxInsertAt v 3 (by simp [hvDir]) t) 2 h2n).1.1.1
      · rw [dif_pos h1n]
        by_cases h0n : (0 : Fin 4) ∉ (boxCellZeroAt (boxCellZeroAt (boxInsertAt v 3 (by simp [hvDir]) t) 2 h2n) 1 h1n).1.1.1
        · rw [dif_pos h0n]; exact hg _ (Or.inr (Or.inr (Or.inr ⟨Finset.mem_insert_self 3 _,
            by simp [boxCellZeroAt, boxZeroAt], by simp [boxCellZeroAt, boxZeroAt], by simp [boxCellZeroAt, boxZeroAt]⟩)))
        · rw [dif_neg h0n]
      · rw [dif_neg h1n]
    · rw [dif_neg h2n]
  rw [h0, h1, h2, h3]; ring

/-- On tree-gauge-fixed 1-cochains (`g|_T = 0`), `H_1` is an exact left inverse of `d_1`. -/
theorem poincareH_one_bd_eq_self (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {g : BCochain R L 1} (hg : ∀ e : BoxCell L 1, isTreeEdge e → g e = 0) :
    poincareH R L 1 (bd R L 1 g) = g := by
  have h := poincareH_homotopy R L 0 g
  rw [poincareH_zero_eq_zero_of_tree_zero R L hg, map_zero] at h; simpa using h

/-- Exact bijection `(ρ, g) ↦ H₂(ρ) + d₁ g` between `{ρ : d₃ ρ = 0} × {g : g|_T = 0}` and `R^{C²}`. -/
def box2DecompEquiv (R : Type*) [CommRing R] (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] :
    ({ ρ : BCochain R L 3 // bd R L 3 ρ = 0 } × { g : BCochain R L 1 // ∀ e, isTreeEdge e → g e = 0 }) ≃
      BCochain R L 2 where
  toFun p := poincareH R L 2 p.1.1 + bd R L 1 p.2.1
  invFun n :=
    (⟨bd R L 2 n, bd_comp_bd R L 2 n⟩,
     ⟨poincareH R L 1 (n - poincareH R L 2 (bd R L 2 n)),
       fun _ he => poincareH_one_eq_zero_on_tree R L _ he⟩)
  left_inv := fun ⟨⟨ρ, hρ⟩, ⟨g, hg⟩⟩ => by
    apply Prod.ext
    · apply Subtype.ext; dsimp only; rw [map_add, bd_poincareH_of_closed R L hρ, bd_comp_bd, add_zero]
    · apply Subtype.ext; dsimp only; rw [map_add, bd_poincareH_of_closed R L hρ, bd_comp_bd, add_zero, add_sub_cancel_left]
      exact poincareH_one_bd_eq_self R L hg
  right_inv := fun n => by
    dsimp only
    have hClosed : bd R L 2 (n - poincareH R L 2 (bd R L 2 n)) = 0 := by
      rw [map_sub, bd_poincareH_of_closed R L (bd_comp_bd R L 2 n), sub_self]
    rw [bd_poincareH_of_closed R L hClosed, add_sub_cancel]

end FullPoincare

/-! ### 3. Quantitative `L^∞` Bound & Integer Cast Compatibility for `poincareH` -/

section QuantitativeBounds

private lemma abs_hCoord_le {L : Fin 4 → ℕ} (μ : Fin 4) (k : ℕ)
    (η : BCochain ℝ L (k + 1)) (d : BoxCell L k) :
    |hCoord ℝ L μ k η d| ≤ ∑ c : BoxCell L (k + 1), |η c| := by
  simp only [hCoord, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hμ : μ ∉ d.1.1.1
  · rw [dif_pos hμ, abs_mul]
    have hSign : |(orientSign μ (insert μ d.1.1.1) : ℝ)| = 1 := by
      have hSq : ((orientSign μ (insert μ d.1.1.1) : ℝ)) ^ 2 = 1 := by
        have h := congrArg (Int.cast (R := ℝ)) (orientSign_sq μ (insert μ d.1.1.1)); push_cast at h; rw [sq]; exact h
      nlinarith [sq_abs (orientSign μ (insert μ d.1.1.1) : ℝ), abs_nonneg (orientSign μ (insert μ d.1.1.1) : ℝ)]
    rw [hSign, one_mul]
    have hInj : Function.Injective (fun t : Fin (d.1.2 μ).val => boxInsertAt d μ hμ t) := fun t₁ t₂ hEq => by
      have hv := congrFun (congrArg (fun x : BoxCell L (k + 1) => x.1.2) hEq) μ
      simp only [boxInsertAt, Function.update_self, Fin.mk.injEq] at hv; exact Fin.ext hv
    calc |∑ t : Fin (d.1.2 μ).val, η (boxInsertAt d μ hμ t)|
        ≤ ∑ t : Fin (d.1.2 μ).val, |η (boxInsertAt d μ hμ t)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c ∈ Finset.univ.image (fun t : Fin (d.1.2 μ).val => boxInsertAt d μ hμ t), |η c| := by
          rw [Finset.sum_image (fun _ _ _ _ h => hInj h)]
      _ ≤ ∑ c : BoxCell L (k + 1), |η c| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
  · rw [dif_neg hμ, abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma abs_hCoord_proj_bound {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] (μ : Fin 4) (k : ℕ)
    (ω : BCochain ℝ L (k + 1)) (F : BoxCell L (k + 1) → Option (BoxCell L (k + 1)))
    (hInj : ∀ d (hμ : μ ∉ d.1.1.1) (t₁ t₂ : Fin (d.1.2 μ).val) c,
      F (boxInsertAt d μ hμ t₁) = some c → F (boxInsertAt d μ hμ t₂) = some c → t₁ = t₂)
    (η : BCochain ℝ L (k + 1))
    (hBound : ∀ c, |η c| ≤ match F c with | some c' => |ω c'| | none => 0)
    (d : BoxCell L k) :
    |hCoord ℝ L μ k η d| ≤ ∑ c : BoxCell L (k + 1), |ω c| := by
  simp only [hCoord, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hμ : μ ∉ d.1.1.1
  · rw [dif_pos hμ, abs_mul]
    have hSign : |(orientSign μ (insert μ d.1.1.1) : ℝ)| = 1 := by
      have hSq : ((orientSign μ (insert μ d.1.1.1) : ℝ)) ^ 2 = 1 := by
        have h := congrArg (Int.cast (R := ℝ)) (orientSign_sq μ (insert μ d.1.1.1)); push_cast at h; rw [sq]; exact h
      nlinarith [sq_abs (orientSign μ (insert μ d.1.1.1) : ℝ), abs_nonneg (orientSign μ (insert μ d.1.1.1) : ℝ)]
    rw [hSign, one_mul]
    let g := fun t : Fin (d.1.2 μ).val => F (boxInsertAt d μ hμ t)
    let S := (Finset.univ : Finset (Fin (d.1.2 μ).val)).filter (fun t => (g t).isSome)
    calc |∑ t : Fin (d.1.2 μ).val, η (boxInsertAt d μ hμ t)|
        ≤ ∑ t : Fin (d.1.2 μ).val, |η (boxInsertAt d μ hμ t)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : Fin (d.1.2 μ).val, match g t with | some c => |ω c| | none => 0 :=
          Finset.sum_le_sum fun t _ => hBound (boxInsertAt d μ hμ t)
      _ = ∑ t ∈ S, match g t with | some c => |ω c| | none => 0 := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ => by cases g t <;> simp
      _ = ∑ c ∈ S.biUnion (fun t => (g t).toFinset), |ω c| := by
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun t _ => by cases g t <;> simp
          · intro t₁ _ t₂ _ hne; exact Finset.disjoint_left.mpr fun c hc1 hc2 =>
              hne (hInj d hμ t₁ t₂ c (Option.mem_toFinset.mp hc1) (Option.mem_toFinset.mp hc2))
      _ ≤ ∑ c : BoxCell L (k + 1), |ω c| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
  · rw [dif_neg hμ, abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Uniform pointwise `L^∞` bound `|H_k(ω)(d)| ≤ 4 ∑_c |ω(c)|` on any 4D cubical box `Λ_L`. -/
theorem abs_poincareH_le {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] (k : ℕ)
    (ω : BCochain ℝ L (k + 1)) (d : BoxCell L k) :
    |poincareH ℝ L k ω d| ≤ 4 * ∑ c : BoxCell L (k + 1), |ω c| := by
  have h0 : |hCoord ℝ L 0 k ω d| ≤ ∑ c : BoxCell L (k + 1), |ω c| := abs_hCoord_le 0 k ω d
  let F1 : BoxCell L (k + 1) → Option (BoxCell L (k + 1)) := fun c => if h0 : (0 : Fin 4) ∉ c.1.1.1 then some (boxCellZeroAt c 0 h0) else none
  let F2 : BoxCell L (k + 1) → Option (BoxCell L (k + 1)) := fun c => if h1 : (1 : Fin 4) ∉ c.1.1.1 then F1 (boxCellZeroAt c 1 h1) else none
  let F3 : BoxCell L (k + 1) → Option (BoxCell L (k + 1)) := fun c => if h2 : (2 : Fin 4) ∉ c.1.1.1 then F2 (boxCellZeroAt c 2 h2) else none
  have hB1 : ∀ c, |projCoord ℝ L 0 (k + 1) ω c| ≤ match F1 c with | some c' => |ω c'| | none => 0 := fun c => by
    simp only [projCoord, LinearMap.coe_mk, AddHom.coe_mk, F1]; by_cases ha : (0 : Fin 4) ∉ c.1.1.1 <;> simp [ha]
  have hB2 : ∀ c, |projCoord ℝ L 1 (k + 1) (projCoord ℝ L 0 (k + 1) ω) c| ≤ match F2 c with | some c' => |ω c'| | none => 0 := fun c => by
    simp only [projCoord, LinearMap.coe_mk, AddHom.coe_mk, F2]; by_cases ha : (1 : Fin 4) ∉ c.1.1.1
    · rw [dif_pos ha, dif_pos ha]; exact hB1 (boxCellZeroAt c 1 ha)
    · rw [dif_neg ha, dif_neg ha, abs_zero]
  have hB3 : ∀ c, |projCoord ℝ L 2 (k + 1) (projCoord ℝ L 1 (k + 1) (projCoord ℝ L 0 (k + 1) ω)) c| ≤ match F3 c with | some c' => |ω c'| | none => 0 := fun c => by
    simp only [projCoord, LinearMap.coe_mk, AddHom.coe_mk, F3]; by_cases ha : (2 : Fin 4) ∉ c.1.1.1
    · rw [dif_pos ha, dif_pos ha]; exact hB2 (boxCellZeroAt c 2 ha)
    · rw [dif_neg ha, dif_neg ha, abs_zero]
  have hCoord1 : ∀ c c', F1 c = some c' → (c'.1.2 1).val = (c.1.2 1).val ∧ (c'.1.2 2).val = (c.1.2 2).val ∧ (c'.1.2 3).val = (c.1.2 3).val := fun c c' h => by
    dsimp only [F1] at h; split_ifs at h with ha; cases h; simp [boxCellZeroAt, boxZeroAt]
  have hCoord2 : ∀ c c', F2 c = some c' → (c'.1.2 2).val = (c.1.2 2).val ∧ (c'.1.2 3).val = (c.1.2 3).val := fun c c' h => by
    dsimp only [F2] at h; split_ifs at h with ha
    have h1 := hCoord1 _ _ h; simp only [boxCellZeroAt, boxZeroAt, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1), Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)] at h1; exact ⟨h1.2.1, h1.2.2⟩
  have hCoord3 : ∀ c c', F3 c = some c' → (c'.1.2 3).val = (c.1.2 3).val := fun c c' h => by
    dsimp only [F3] at h; split_ifs at h with ha
    have h2 := hCoord2 _ _ h; simp only [boxCellZeroAt, boxZeroAt, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)] at h2; exact h2.2
  have h1 := abs_hCoord_proj_bound 1 k ω F1 (fun d h1 t₁ t₂ c hc1 hc2 => by
    have e1 := (hCoord1 _ _ hc1).1; have e2 := (hCoord1 _ _ hc2).1; simp only [boxInsertAt, Function.update_self] at e1 e2; exact Fin.ext (e1.symm.trans e2)) _ hB1 d
  have h2 := abs_hCoord_proj_bound 2 k ω F2 (fun d h2 t₁ t₂ c hc1 hc2 => by
    have e1 := (hCoord2 _ _ hc1).1; have e2 := (hCoord2 _ _ hc2).1; simp only [boxInsertAt, Function.update_self] at e1 e2; exact Fin.ext (e1.symm.trans e2)) _ hB2 d
  have h3 := abs_hCoord_proj_bound 3 k ω F3 (fun d h3 t₁ t₂ c hc1 hc2 => by
    have e1 := hCoord3 _ _ hc1; have e2 := hCoord3 _ _ hc2; simp only [boxInsertAt, Function.update_self] at e1 e2; exact Fin.ext (e1.symm.trans e2)) _ hB3 d
  simp only [poincareH, LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply]
  have hTri1 := abs_add_le (hCoord ℝ L 0 k ω d + hCoord ℝ L 1 k (projCoord ℝ L 0 (k + 1) ω) d + hCoord ℝ L 2 k (projCoord ℝ L 1 (k + 1) (projCoord ℝ L 0 (k + 1) ω)) d) (hCoord ℝ L 3 k (projCoord ℝ L 2 (k + 1) (projCoord ℝ L 1 (k + 1) (projCoord ℝ L 0 (k + 1) ω))) d)
  have hTri2 := abs_add_le (hCoord ℝ L 0 k ω d + hCoord ℝ L 1 k (projCoord ℝ L 0 (k + 1) ω) d) (hCoord ℝ L 2 k (projCoord ℝ L 1 (k + 1) (projCoord ℝ L 0 (k + 1) ω)) d)
  have hTri3 := abs_add_le (hCoord ℝ L 0 k ω d) (hCoord ℝ L 1 k (projCoord ℝ L 0 (k + 1) ω) d)
  linarith

/-- Cast compatibility between integer and real Poincaré homotopy operators. -/
theorem poincareH_int_cast {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] (k : ℕ)
    (ω : BCochain ℤ L (k + 1)) (d : BoxCell L k) :
    (poincareH ℤ L k ω d : ℝ) = poincareH ℝ L k (fun c => (ω c : ℝ)) d := by
  have hProj : ∀ (μ : Fin 4) (η : BCochain ℤ L (k + 1)),
      (fun c => (projCoord ℤ L μ (k + 1) η c : ℝ)) = projCoord ℝ L μ (k + 1) (fun x => (η x : ℝ)) := fun μ η => by
    funext c; simp only [projCoord, LinearMap.coe_mk, AddHom.coe_mk]; by_cases h : μ ∉ c.1.1.1 <;> simp [h]
  have hHC : ∀ (μ : Fin 4) (η : BCochain ℤ L (k + 1)),
      (hCoord ℤ L μ k η d : ℝ) = hCoord ℝ L μ k (fun x => (η x : ℝ)) d := fun μ η => by
    simp only [hCoord, LinearMap.coe_mk, AddHom.coe_mk]; by_cases h : μ ∉ d.1.1.1
    · rw [dif_pos h, dif_pos h]; push_cast; rfl
    · rw [dif_neg h, dif_neg h, Int.cast_zero]
  simp only [poincareH, LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, Int.cast_add]
  rw [hHC 0, hHC 1, hHC 2, hHC 3, hProj 0, hProj 1, hProj 0, hProj 2, hProj 1, hProj 0]

end QuantitativeBounds

end SymmetryPhysics.LatticeGauge.U1Coulomb
