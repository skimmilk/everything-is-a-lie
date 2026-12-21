/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.TQFT.ToricCode.ToricCodeLattice

/-!
# Mixed `ℤ₂^(1) × ℤ₂^(1)` 1-Form 't Hooft Anomaly and Error Protection in the 2D Toric Code

Builds on `ToricCodeLattice.lean` to prove for arbitrary periodic tori `T²(L_x, L_y)`
(`L_x, L_y ≥ 2`):

1. **Concrete 1-form Wilson and 't Hooft loop operators:**
   - Electric Wilson loops `W_x = ∏_x Z_{(x,0),false}`, `W_y = ∏_y Z_{(0,y),true}` and
     magnetic 't Hooft dual loops `M_x = ∏_y X_{(0,y),false}`, `M_y = ∏_x X_{(x,0),true}`;
   - Exact commutation with every star `A_v`, every plaquette `B_p`, and `H_TC`, squares `= 1`,
     and exact action on the four homological ground-state basis vectors `gsVec (a, b)`.
2. **Mixed `ℤ₂^(1) × ℤ₂^(1)` 1-form 't Hooft anomaly and `4 ∣ dim` obstruction:**
   - Exact Weyl–Heisenberg anticommutation `W_x M_x = -M_x W_x`, `W_y M_y = -M_y W_y`, with all
     other loop pairs commuting;
   - Purely algebraic anomaly-matching theorem `four_dvd_finrank_of_mixed_anomaly`: every
     finite-dimensional complex representation of this algebra satisfies `4 ∣ Module.finrank ℂ W`;
   - Concrete consequence `four_dvd_finrank_toricEigenspace`: every eigenspace of `H_TC` has
     dimension divisible by `4` (and `≥ 4` whenever nonzero).
3. **Topological error protection (single-edge indistinguishability):**
   - For every edge `e` and all `ψ₁, ψ₂ ∈ groundSpace`,
     `⟨ψ₁, X_e ψ₂⟩ = ⟨ψ₁, Z_e ψ₂⟩ = ⟨ψ₁, X_e Z_e ψ₂⟩ = 0`.
4. **Master summary theorem** `toric_code_one_form_symmetry_master`.
-/

namespace EverythingIsALie.TQFT.ToricCode

/-! ### 1. Concrete 1-Form Wilson & 't Hooft Loop Operators -/

/-- Non-contractible electric Wilson loop along the `x`-cycle: `W_x = ∏_x Z_{(x, 0), false}`. -/
def wilsonX (Lx Ly : ℕ) [NeZero Lx] : Op Lx Ly where
  toFun ψ s := signZ2 (holX s) * ψ s; map_add' ψ φ := by funext s; simp [mul_add]
  map_smul' c ψ := by funext s; simp; ring
/-- Non-contractible electric Wilson loop along the `y`-cycle: `W_y = ∏_y Z_{(0, y), true}`. -/
def wilsonY (Lx Ly : ℕ) [NeZero Ly] : Op Lx Ly where
  toFun ψ s := signZ2 (holY s) * ψ s; map_add' ψ φ := by funext s; simp [mul_add]
  map_smul' c ψ := by funext s; simp; ring
/-- Non-contractible magnetic 't Hooft dual loop `M_x = ∏_y X_{(0, y), false}`. -/
def tHooftX (Lx Ly : ℕ) : Op Lx Ly where
  toFun ψ s := ψ (s + canonConfig 1 0); map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Non-contractible magnetic 't Hooft dual loop `M_y = ∏_x X_{(x, 0), true}`. -/
def tHooftY (Lx Ly : ℕ) : Op Lx Ly where
  toFun ψ s := ψ (s + canonConfig 0 1); map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma pauliZ_comp_comm {Lx Ly : ℕ} {ι : Type*} (f : ι → E Lx Ly) (S : Finset ι) :
    (S : Set ι).Pairwise (Function.onFun Commute fun i => pauliZ (f i)) :=
  fun _ _ _ _ _ => pauliZ_comm _ _

private lemma pauliX_comp_comm {Lx Ly : ℕ} {ι : Type*} (f : ι → E Lx Ly) (S : Finset ι) :
    (S : Set ι).Pairwise (Function.onFun Commute fun i => pauliX (f i)) :=
  fun _ _ _ _ _ => pauliX_comm _ _

private lemma noncommProd_pauliZ_apply {Lx Ly : ℕ} {ι : Type*} (f : ι → E Lx Ly) (S : Finset ι)
    (ψ : Hilb Lx Ly) (s : Config Lx Ly) :
    S.noncommProd (fun i => pauliZ (f i)) (pauliZ_comp_comm f S) ψ s =
      signZ2 (∑ i ∈ S, s (f i)) * ψ s := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty]; simp [signZ2_zero]
  | insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem S a _ _ ha, Module.End.mul_apply]
    change signZ2 (s (f a)) * _ = _
    rw [ih, Finset.sum_insert ha, signZ2_add, mul_assoc]

private lemma noncommProd_pauliX_apply {Lx Ly : ℕ} {ι : Type*} (f : ι → E Lx Ly) (S : Finset ι)
    (ψ : Hilb Lx Ly) (s : Config Lx Ly) :
    S.noncommProd (fun i => pauliX (f i)) (pauliX_comp_comm f S) ψ s =
      ψ (s + ∑ i ∈ S, basisFlip (f i)) := by
  classical
  induction S using Finset.induction_on generalizing s with
  | empty => rw [Finset.noncommProd_empty]; simp
  | insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem S a _ _ ha, Module.End.mul_apply]
    change (S.noncommProd (fun i => pauliX (f i)) (pauliX_comp_comm f S) ψ)
        (s + basisFlip (f a)) = _
    rw [ih, Finset.sum_insert ha, add_assoc]

theorem wilsonX_eq_prod (Lx Ly : ℕ) [NeZero Lx] :
    wilsonX Lx Ly = Finset.univ.noncommProd (fun x : ZMod Lx => pauliZ ((x, 0), false))
      (pauliZ_comp_comm _ Finset.univ) :=
  op_ext fun ψ s => (noncommProd_pauliZ_apply _ Finset.univ ψ s).symm

theorem wilsonY_eq_prod (Lx Ly : ℕ) [NeZero Ly] :
    wilsonY Lx Ly = Finset.univ.noncommProd (fun y : ZMod Ly => pauliZ ((0, y), true))
      (pauliZ_comp_comm _ Finset.univ) :=
  op_ext fun ψ s => (noncommProd_pauliZ_apply _ Finset.univ ψ s).symm

theorem tHooftX_eq_prod (Lx Ly : ℕ) [NeZero Ly] :
    tHooftX Lx Ly = Finset.univ.noncommProd (fun y : ZMod Ly => pauliX ((0, y), false))
      (pauliX_comp_comm _ Finset.univ) := by
  refine op_ext fun ψ s => ?_
  rw [noncommProd_pauliX_apply]; change ψ (s + canonConfig 1 0) = _; congr 2
  funext ⟨⟨x, y⟩, b⟩; cases b <;> simp only [Finset.sum_apply, basisFlip, canonConfig]
  · by_cases hx : x = 0
    · subst hx; rw [if_pos rfl, Finset.sum_eq_single y (fun y' _ hy' => by simp [hy'.symm]) (by simp)]
      simp
    · rw [if_neg hx]; exact (Finset.sum_eq_zero fun y' _ => by simp [hx]).symm
  · simp only [ite_self]; exact (Finset.sum_eq_zero fun _ _ => by simp).symm

theorem tHooftY_eq_prod (Lx Ly : ℕ) [NeZero Lx] :
    tHooftY Lx Ly = Finset.univ.noncommProd (fun x : ZMod Lx => pauliX ((x, 0), true))
      (pauliX_comp_comm _ Finset.univ) := by
  refine op_ext fun ψ s => ?_
  rw [noncommProd_pauliX_apply]; change ψ (s + canonConfig 0 1) = _; congr 2
  funext ⟨⟨x, y⟩, b⟩; cases b <;> simp only [Finset.sum_apply, basisFlip, canonConfig]
  · simp only [ite_self]; exact (Finset.sum_eq_zero fun _ _ => by simp).symm
  · by_cases hy : y = 0
    · subst hy; rw [if_pos rfl, Finset.sum_eq_single x (fun x' _ hx' => by simp [hx'.symm]) (by simp)]
      simp
    · rw [if_neg hy]; exact (Finset.sum_eq_zero fun x' _ => by simp [hy]).symm

theorem wilsonX_sq (Lx Ly : ℕ) [NeZero Lx] : wilsonX Lx Ly * wilsonX Lx Ly = 1 :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, wilsonX, ← mul_assoc, signZ2_mul_self]
theorem wilsonY_sq (Lx Ly : ℕ) [NeZero Ly] : wilsonY Lx Ly * wilsonY Lx Ly = 1 :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, wilsonY, ← mul_assoc, signZ2_mul_self]
theorem tHooftX_sq (Lx Ly : ℕ) : tHooftX Lx Ly * tHooftX Lx Ly = 1 :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, tHooftX, config_add_cancel_right]
theorem tHooftY_sq (Lx Ly : ℕ) : tHooftY Lx Ly * tHooftY Lx Ly = 1 :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, tHooftY, config_add_cancel_right]

theorem wilsonX_comm_starOp (Lx Ly : ℕ) [NeZero Lx] (v : V Lx Ly) :
    wilsonX Lx Ly * starOp Lx Ly v = starOp Lx Ly v * wilsonX Lx Ly :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, wilsonX, starOp_apply, holX_add, holX_starFlip]
theorem wilsonY_comm_starOp (Lx Ly : ℕ) [NeZero Ly] (v : V Lx Ly) :
    wilsonY Lx Ly * starOp Lx Ly v = starOp Lx Ly v * wilsonY Lx Ly :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, wilsonY, starOp_apply, holY_add, holY_starFlip]
theorem wilsonX_comm_plaqOp (Lx Ly : ℕ) [NeZero Lx] (p : P Lx Ly) :
    wilsonX Lx Ly * plaqOp Lx Ly p = plaqOp Lx Ly p * wilsonX Lx Ly :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, wilsonX, plaqOp_apply]; ring
theorem wilsonY_comm_plaqOp (Lx Ly : ℕ) [NeZero Ly] (p : P Lx Ly) :
    wilsonY Lx Ly * plaqOp Lx Ly p = plaqOp Lx Ly p * wilsonY Lx Ly :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, wilsonY, plaqOp_apply]; ring
theorem tHooftX_comm_starOp (Lx Ly : ℕ) (v : V Lx Ly) :
    tHooftX Lx Ly * starOp Lx Ly v = starOp Lx Ly v * tHooftX Lx Ly :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, tHooftX, starOp_apply, add_right_comm]
theorem tHooftY_comm_starOp (Lx Ly : ℕ) (v : V Lx Ly) :
    tHooftY Lx Ly * starOp Lx Ly v = starOp Lx Ly v * tHooftY Lx Ly :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, tHooftY, starOp_apply, add_right_comm]
theorem tHooftX_comm_plaqOp (Lx Ly : ℕ) (p : P Lx Ly) :
    tHooftX Lx Ly * plaqOp Lx Ly p = plaqOp Lx Ly p * tHooftX Lx Ly :=
  op_ext fun ψ s => by
    simp [Module.End.mul_apply, tHooftX, plaqOp_apply, plaqCurl_add, isFlat_canonConfig]
theorem tHooftY_comm_plaqOp (Lx Ly : ℕ) (p : P Lx Ly) :
    tHooftY Lx Ly * plaqOp Lx Ly p = plaqOp Lx Ly p * tHooftY Lx Ly :=
  op_ext fun ψ s => by
    simp [Module.End.mul_apply, tHooftY, plaqOp_apply, plaqCurl_add, isFlat_canonConfig]

theorem wilsonX_comm_H (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    wilsonX Lx Ly * toricHamiltonian Lx Ly = toricHamiltonian Lx Ly * wilsonX Lx Ly :=
  comm_toricHamiltonian _ (wilsonX_comm_starOp Lx Ly) (wilsonX_comm_plaqOp Lx Ly)
theorem wilsonY_comm_H (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    wilsonY Lx Ly * toricHamiltonian Lx Ly = toricHamiltonian Lx Ly * wilsonY Lx Ly :=
  comm_toricHamiltonian _ (wilsonY_comm_starOp Lx Ly) (wilsonY_comm_plaqOp Lx Ly)
theorem tHooftX_comm_H (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    tHooftX Lx Ly * toricHamiltonian Lx Ly = toricHamiltonian Lx Ly * tHooftX Lx Ly :=
  comm_toricHamiltonian _ (tHooftX_comm_starOp Lx Ly) (tHooftX_comm_plaqOp Lx Ly)
theorem tHooftY_comm_H (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    tHooftY Lx Ly * toricHamiltonian Lx Ly = toricHamiltonian Lx Ly * tHooftY Lx Ly :=
  comm_toricHamiltonian _ (tHooftY_comm_starOp Lx Ly) (tHooftY_comm_plaqOp Lx Ly)

/-! ### 2. Mixed `ℤ₂^(1) × ℤ₂^(1)` 't Hooft Anomaly and `4 ∣ dim` Obstruction -/

/-- Mixed 1-form 't Hooft anomaly on the `x`-cycle: `W_x M_x = -M_x W_x`. -/
theorem wilsonX_tHooftX_anticomm (Lx Ly : ℕ) [NeZero Lx] :
    wilsonX Lx Ly * tHooftX Lx Ly = -(tHooftX Lx Ly * wilsonX Lx Ly) :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, wilsonX, tHooftX,
      LinearMap.coe_mk, AddHom.coe_mk, holX_add, holX_canonConfig, signZ2_add, signZ2_one]; ring

/-- Mixed 1-form 't Hooft anomaly on the `y`-cycle: `W_y M_y = -M_y W_y`. -/
theorem wilsonY_tHooftY_anticomm (Lx Ly : ℕ) [NeZero Ly] :
    wilsonY Lx Ly * tHooftY Lx Ly = -(tHooftY Lx Ly * wilsonY Lx Ly) :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, wilsonY, tHooftY,
      LinearMap.coe_mk, AddHom.coe_mk, holY_add, holY_canonConfig, signZ2_add, signZ2_one]; ring

theorem wilsonX_wilsonY_comm (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    wilsonX Lx Ly * wilsonY Lx Ly = wilsonY Lx Ly * wilsonX Lx Ly :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, wilsonX, wilsonY]; ring
theorem tHooftX_tHooftY_comm (Lx Ly : ℕ) :
    tHooftX Lx Ly * tHooftY Lx Ly = tHooftY Lx Ly * tHooftX Lx Ly :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, tHooftX, tHooftY, add_right_comm]
theorem wilsonX_tHooftY_comm (Lx Ly : ℕ) [NeZero Lx] :
    wilsonX Lx Ly * tHooftY Lx Ly = tHooftY Lx Ly * wilsonX Lx Ly :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, wilsonX, tHooftY, holX_add, holX_canonConfig]
theorem wilsonY_tHooftX_comm (Lx Ly : ℕ) [NeZero Ly] :
    wilsonY Lx Ly * tHooftX Lx Ly = tHooftX Lx Ly * wilsonY Lx Ly :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, wilsonY, tHooftX, holY_add, holY_canonConfig]

/-- Explicit action of the 1-form loop operators on the 4 ground-state basis vectors. -/
theorem wilsonX_gsVec {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (a b : ZMod 2) :
    wilsonX Lx Ly (gsVec Lx Ly (a, b)) = signZ2 a • gsVec Lx Ly (a, b) := by
  funext s; simp only [wilsonX, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, gsVec]
  split_ifs with h; exacts [by rw [h.2.1], by simp]
theorem wilsonY_gsVec {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (a b : ZMod 2) :
    wilsonY Lx Ly (gsVec Lx Ly (a, b)) = signZ2 b • gsVec Lx Ly (a, b) := by
  funext s; simp only [wilsonY, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, gsVec]
  split_ifs with h; exacts [by rw [h.2.2], by simp]

theorem tHooftX_gsVec {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (a b : ZMod 2) :
    tHooftX Lx Ly (gsVec Lx Ly (a, b)) = gsVec Lx Ly (a + 1, b) := by
  funext s; simp only [tHooftX, LinearMap.coe_mk, AddHom.coe_mk, gsVec]
  have hfl : isFlat (s + canonConfig 1 0) ↔ isFlat s :=
    forall_congr' fun p => by rw [plaqCurl_add, isFlat_canonConfig, add_zero]
  have hx : holX (s + canonConfig 1 0) = a ↔ holX s = a + 1 := by
    rw [holX_add, holX_canonConfig]
    constructor <;> intro h
    · calc holX s = holX s + 1 + 1 := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = a + 1 := by rw [h]
    · rw [h, add_assoc, zmod2_add_self, add_zero]
  simp only [hfl, hx, holY_add, holY_canonConfig, add_zero]

theorem tHooftY_gsVec {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (a b : ZMod 2) :
    tHooftY Lx Ly (gsVec Lx Ly (a, b)) = gsVec Lx Ly (a, b + 1) := by
  funext s; simp only [tHooftY, LinearMap.coe_mk, AddHom.coe_mk, gsVec]
  have hfl : isFlat (s + canonConfig 0 1) ↔ isFlat s :=
    forall_congr' fun p => by rw [plaqCurl_add, isFlat_canonConfig, add_zero]
  have hy : holY (s + canonConfig 0 1) = b ↔ holY s = b + 1 := by
    rw [holY_add, holY_canonConfig]
    constructor <;> intro h
    · calc holY s = holY s + 1 + 1 := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = b + 1 := by rw [h]
    · rw [h, add_assoc, zmod2_add_self, add_zero]
  simp only [hfl, hy, holX_add, holX_canonConfig, add_zero]

/-- Abstract anomaly-matching theorem: any finite-dimensional complex representation of the
mixed `ℤ₂ × ℤ₂` Weyl–Heisenberg algebra has dimension divisible by `4`. -/
theorem four_dvd_finrank_of_mixed_anomaly
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (A₁ B₁ A₂ B₂ : Module.End ℂ W)
    (hA₁ : A₁ * A₁ = 1) (hB₁ : B₁ * B₁ = 1) (hA₂ : A₂ * A₂ = 1) (hB₂ : B₂ * B₂ = 1)
    (hAB₁ : A₁ * B₁ = -(B₁ * A₁)) (hAB₂ : A₂ * B₂ = -(B₂ * A₂))
    (hA₁A₂ : A₁ * A₂ = A₂ * A₁) (hB₁B₂ : B₁ * B₂ = B₂ * B₁)
    (hA₁B₂ : A₁ * B₂ = B₂ * A₁) (hA₂B₁ : A₂ * B₁ = B₁ * A₂) :
    4 ∣ Module.finrank ℂ W := by
  let E00 : Submodule ℂ W := {
    carrier := {w | A₁ w = w ∧ A₂ w = w}
    add_mem' := fun h1 h2 => ⟨by rw [map_add, h1.1, h2.1], by rw [map_add, h1.2, h2.2]⟩
    zero_mem' := ⟨by simp, by simp⟩
    smul_mem' := fun c _ h => ⟨by rw [map_smul, h.1], by rw [map_smul, h.2]⟩
  }
  let half : ℂ := (2 : ℂ)⁻¹
  let P (s₁ s₂ : ℂ) : Module.End ℂ W := (half • (1 + s₁ • A₁)) * (half • (1 + s₂ • A₂))
  have hA₁_app : ∀ w, A₁ (A₁ w) = w := fun w => by rw [← Module.End.mul_apply, hA₁]; rfl
  have hB₁_app : ∀ w, B₁ (B₁ w) = w := fun w => by rw [← Module.End.mul_apply, hB₁]; rfl
  have hA₂_app : ∀ w, A₂ (A₂ w) = w := fun w => by rw [← Module.End.mul_apply, hA₂]; rfl
  have hB₂_app : ∀ w, B₂ (B₂ w) = w := fun w => by rw [← Module.End.mul_apply, hB₂]; rfl
  have hA₁B₁ : ∀ w, A₁ (B₁ w) = -B₁ (A₁ w) := fun w => by
    simpa [Module.End.mul_apply] using LinearMap.congr_fun hAB₁ w
  have hA₂B₂ : ∀ w, A₂ (B₂ w) = -B₂ (A₂ w) := fun w => by
    simpa [Module.End.mul_apply] using LinearMap.congr_fun hAB₂ w
  have hA₁A₂' : ∀ w, A₁ (A₂ w) = A₂ (A₁ w) := fun w => by
    simpa [Module.End.mul_apply] using LinearMap.congr_fun hA₁A₂ w
  have hB₁B₂' : ∀ w, B₁ (B₂ w) = B₂ (B₁ w) := fun w => by
    simpa [Module.End.mul_apply] using LinearMap.congr_fun hB₁B₂ w
  have hA₁B₂' : ∀ w, A₁ (B₂ w) = B₂ (A₁ w) := fun w => by
    simpa [Module.End.mul_apply] using LinearMap.congr_fun hA₁B₂ w
  have hA₂B₁' : ∀ w, A₂ (B₁ w) = B₁ (A₂ w) := fun w => by
    simpa [Module.End.mul_apply] using LinearMap.congr_fun hA₂B₁ w
  have hP_eig1 : ∀ s₁ s₂ w, s₁ = 1 ∨ s₁ = -1 → A₁ (P s₁ s₂ w) = s₁ • P s₁ s₂ w := fun s₁ s₂ w hs₁ => by
    have h1 : A₁ * (half • (1 + s₁ • A₁)) = s₁ • (half • (1 + s₁ • A₁)) := by
      rcases hs₁ with rfl | rfl <;> ext x <;>
        simp [Module.End.mul_apply, Module.End.one_apply, map_smul, map_add, hA₁_app, add_comm]
    have h2 := LinearMap.congr_fun (by
      calc A₁ * P s₁ s₂ = (A₁ * (half • (1 + s₁ • A₁))) * (half • (1 + s₂ • A₂)) := by simp [P, mul_assoc]
        _ = s₁ • P s₁ s₂ := by rw [h1, smul_mul_assoc]) w
    simpa [Module.End.mul_apply] using h2
  have hP_eig2 : ∀ s₁ s₂ w, s₂ = 1 ∨ s₂ = -1 → A₂ (P s₁ s₂ w) = s₂ • P s₁ s₂ w := fun s₁ s₂ w hs₂ => by
    have hcomm : A₂ * (half • (1 + s₁ • A₁)) = (half • (1 + s₁ • A₁)) * A₂ := by
      ext x; simp [Module.End.mul_apply, Module.End.one_apply, map_smul, map_add, hA₁A₂']
    have h1 : A₂ * (half • (1 + s₂ • A₂)) = s₂ • (half • (1 + s₂ • A₂)) := by
      rcases hs₂ with rfl | rfl <;> ext x <;>
        simp [Module.End.mul_apply, Module.End.one_apply, map_smul, map_add, hA₂_app, add_comm]
    have h2 := LinearMap.congr_fun (by
      calc A₂ * P s₁ s₂ = (A₂ * (half • (1 + s₁ • A₁))) * (half • (1 + s₂ • A₂)) := by simp [P, mul_assoc]
        _ = (half • (1 + s₁ • A₁)) * (A₂ * (half • (1 + s₂ • A₂))) := by rw [hcomm, mul_assoc]
        _ = s₂ • P s₁ s₂ := by rw [h1, mul_smul_comm]) w
    simpa [Module.End.mul_apply] using h2
  have hhalf_sum : ∀ (U : Module.End ℂ W),
      (half • (1 + (1 : ℂ) • U)) + (half • (1 + (-1 : ℂ) • U)) = (1 : Module.End ℂ W) := fun U => by
    ext x
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, one_smul,
      neg_one_smul, LinearMap.neg_apply, half]
    rw [← smul_add]
    have h2x : x + U x + (x + -U x) = (2 : ℂ) • x := by rw [two_smul]; abel
    rw [h2x, smul_smul]; norm_num
  have hP_sum : ∀ w, P 1 1 w + P (-1) 1 w + P 1 (-1) w + P (-1) (-1) w = w := fun w => by
    have htot : P 1 1 + P (-1) 1 + P 1 (-1) + P (-1) (-1) = (1 : Module.End ℂ W) := by
      calc P 1 1 + P (-1) 1 + P 1 (-1) + P (-1) (-1)
          = (P 1 1 + P (-1) 1) + (P 1 (-1) + P (-1) (-1)) := by abel
        _ = ((half • (1 + (1 : ℂ) • A₁)) + (half • (1 + (-1 : ℂ) • A₁))) *
              (half • (1 + (1 : ℂ) • A₂)) +
            ((half • (1 + (1 : ℂ) • A₁)) + (half • (1 + (-1 : ℂ) • A₁))) *
              (half • (1 + (-1 : ℂ) • A₂)) := by simp only [P, add_mul]
        _ = (half • (1 + (1 : ℂ) • A₂)) + (half • (1 + (-1 : ℂ) • A₂)) := by
              rw [hhalf_sum A₁, one_mul, one_mul]
        _ = 1 := hhalf_sum A₂
    simpa [Module.End.one_apply] using LinearMap.congr_fun htot w
  have hP_eval : ∀ s₁ s₂ w a₁ a₂, A₁ w = a₁ • w → A₂ w = a₂ • w →
      P s₁ s₂ w = ((half * (1 + s₁ * a₁)) * (half * (1 + s₂ * a₂))) • w := fun s₁ s₂ w a₁ a₂ h1 h2 => by
    have hhalf_eig : ∀ (U : Module.End ℂ W) (s a : ℂ), U w = a • w →
        (half • (1 + s • U)) w = (half * (1 + s * a)) • w := fun U s a hU => by
      simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, hU, smul_smul]
      calc half • (w + (s * a) • w) = half • ((1 : ℂ) • w + (s * a) • w) := by rw [one_smul]
        _ = (half * (1 + s * a)) • w := by rw [← add_smul, smul_smul]
    simp only [P, Module.End.mul_apply, hhalf_eig A₂ s₂ a₂ h2, map_smul, hhalf_eig A₁ s₁ a₁ h1,
      smul_smul]; congr 1; ring
  let e : W ≃ₗ[ℂ] (E00 × E00) × (E00 × E00) := {
    toFun := fun w =>
      ((⟨P 1 1 w, by simpa using hP_eig1 1 1 w (Or.inl rfl),
          by simpa using hP_eig2 1 1 w (Or.inl rfl)⟩,
        ⟨B₁ (P (-1) 1 w), by rw [hA₁B₁, hP_eig1 (-1) 1 w (Or.inr rfl), neg_one_smul, map_neg, neg_neg],
          by rw [hA₂B₁', hP_eig2 (-1) 1 w (Or.inl rfl), one_smul]⟩),
       (⟨B₂ (P 1 (-1) w), by rw [hA₁B₂', hP_eig1 1 (-1) w (Or.inl rfl), one_smul],
          by rw [hA₂B₂, hP_eig2 1 (-1) w (Or.inr rfl), neg_one_smul, map_neg, neg_neg]⟩,
        ⟨B₁ (B₂ (P (-1) (-1) w)),
          by rw [hA₁B₁, hA₁B₂', hP_eig1 (-1) (-1) w (Or.inr rfl), neg_one_smul, map_neg, map_neg, neg_neg],
          by rw [hA₂B₁', hA₂B₂, hP_eig2 (-1) (-1) w (Or.inr rfl), neg_one_smul, map_neg, map_neg, map_neg, neg_neg]⟩))
    map_add' := fun _ _ => by ext <;> simp [map_add]
    map_smul' := fun _ _ => by ext <;> simp [map_smul]
    invFun := fun q => q.1.1.1 + B₁ q.1.2.1 + B₂ q.2.1.1 + B₁ (B₂ q.2.2.1)
    left_inv := fun w => by
      dsimp only
      rw [hB₁_app, hB₂_app, hB₁B₂' (B₁ _), hB₁_app, hB₂_app]; exact hP_sum w
    right_inv := fun ⟨⟨w00, w10⟩, ⟨w01, w11⟩⟩ => by
      have h00 : A₁ w00.1 = (1 : ℂ) • w00.1 ∧ A₂ w00.1 = (1 : ℂ) • w00.1 :=
        ⟨by rw [one_smul]; exact w00.2.1, by rw [one_smul]; exact w00.2.2⟩
      have h10 : A₁ (B₁ w10.1) = (-1 : ℂ) • B₁ w10.1 ∧ A₂ (B₁ w10.1) = (1 : ℂ) • B₁ w10.1 :=
        ⟨by rw [hA₁B₁, w10.2.1, neg_one_smul], by rw [hA₂B₁', w10.2.2, one_smul]⟩
      have h01 : A₁ (B₂ w01.1) = (1 : ℂ) • B₂ w01.1 ∧ A₂ (B₂ w01.1) = (-1 : ℂ) • B₂ w01.1 :=
        ⟨by rw [hA₁B₂', w01.2.1, one_smul], by rw [hA₂B₂, w01.2.2, neg_one_smul]⟩
      have h11 : A₁ (B₁ (B₂ w11.1)) = (-1 : ℂ) • B₁ (B₂ w11.1) ∧
          A₂ (B₁ (B₂ w11.1)) = (-1 : ℂ) • B₁ (B₂ w11.1) :=
        ⟨by rw [hA₁B₁, hA₁B₂', w11.2.1, neg_one_smul],
         by rw [hA₂B₁', hA₂B₂, w11.2.2, map_neg, neg_one_smul]⟩
      have hP_comb : ∀ s₁ s₂ : ℂ, P s₁ s₂ (w00.1 + B₁ w10.1 + B₂ w01.1 + B₁ (B₂ w11.1)) =
          ((half * (1 + s₁ * 1)) * (half * (1 + s₂ * 1))) • w00.1 +
          ((half * (1 + s₁ * (-1))) * (half * (1 + s₂ * 1))) • B₁ w10.1 +
          ((half * (1 + s₁ * 1)) * (half * (1 + s₂ * (-1)))) • B₂ w01.1 +
          ((half * (1 + s₁ * (-1))) * (half * (1 + s₂ * (-1)))) • B₁ (B₂ w11.1) := fun s₁ s₂ => by
        simp only [map_add, hP_eval s₁ s₂ _ _ _ h00.1 h00.2, hP_eval s₁ s₂ _ _ _ h10.1 h10.2,
          hP_eval s₁ s₂ _ _ _ h01.1 h01.2, hP_eval s₁ s₂ _ _ _ h11.1 h11.2]
      apply Prod.ext <;> apply Prod.ext <;> apply Subtype.ext <;> dsimp only
      · rw [hP_comb]; simp only [half]; norm_num
      · rw [hP_comb]; simp only [half]; norm_num; exact hB₁_app _
      · rw [hP_comb]; simp only [half]; norm_num; exact hB₂_app _
      · rw [hP_comb]; simp only [half]; norm_num; rw [hB₁B₂' (B₁ _), hB₁_app, hB₂_app]
  }
  have hdim : Module.finrank ℂ W = 4 * Module.finrank ℂ E00 := by
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_prod]; ring
  exact ⟨Module.finrank ℂ E00, hdim⟩

/-- Eigenspace of `H_TC` with eigenvalue `E : ℂ`. -/
def toricEigenspace (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (E : ℂ) : Submodule ℂ (Hilb Lx Ly) :=
  LinearMap.ker (toricHamiltonian Lx Ly - E • (1 : Op Lx Ly))

/-- Mixed 1-form anomaly obstruction: every eigenspace of `H_TC` has dimension divisible by `4`. -/
theorem four_dvd_finrank_toricEigenspace (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (E : ℂ) :
    4 ∣ Module.finrank ℂ (toricEigenspace Lx Ly E) := by
  have hpres : ∀ U : Op Lx Ly, U * toricHamiltonian Lx Ly = toricHamiltonian Lx Ly * U →
      ∀ ψ ∈ toricEigenspace Lx Ly E, U ψ ∈ toricEigenspace Lx Ly E := fun U hU ψ hψ => by
    unfold toricEigenspace at hψ ⊢
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at hψ ⊢
    have hEψ : toricHamiltonian Lx Ly ψ = E • ψ := sub_eq_zero.mp hψ
    rw [← Module.End.mul_apply, ← hU, Module.End.mul_apply, hEψ, map_smul, sub_self]
  let A₁ := (wilsonX Lx Ly).restrict (hpres _ (wilsonX_comm_H Lx Ly))
  let B₁ := (tHooftX Lx Ly).restrict (hpres _ (tHooftX_comm_H Lx Ly))
  let A₂ := (wilsonY Lx Ly).restrict (hpres _ (wilsonY_comm_H Lx Ly))
  let B₂ := (tHooftY Lx Ly).restrict (hpres _ (tHooftY_comm_H Lx Ly))
  refine four_dvd_finrank_of_mixed_anomaly A₁ B₁ A₂ B₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (ext ⟨ψ, hψ⟩; simp only [A₁, B₁, A₂, B₂, Module.End.mul_apply, LinearMap.restrict_apply,
      Module.End.one_apply, LinearMap.neg_apply, Submodule.coe_neg])
  · exact congrFun (LinearMap.congr_fun (wilsonX_sq Lx Ly) ψ) _
  · exact congrFun (LinearMap.congr_fun (tHooftX_sq Lx Ly) ψ) _
  · exact congrFun (LinearMap.congr_fun (wilsonY_sq Lx Ly) ψ) _
  · exact congrFun (LinearMap.congr_fun (tHooftY_sq Lx Ly) ψ) _
  · exact congrFun (LinearMap.congr_fun (wilsonX_tHooftX_anticomm Lx Ly) ψ) _
  · exact congrFun (LinearMap.congr_fun (wilsonY_tHooftY_anticomm Lx Ly) ψ) _
  · exact congrFun (LinearMap.congr_fun (wilsonX_wilsonY_comm Lx Ly) ψ) _
  · exact congrFun (LinearMap.congr_fun (tHooftX_tHooftY_comm Lx Ly) ψ) _
  · exact congrFun (LinearMap.congr_fun (wilsonX_tHooftY_comm Lx Ly) ψ) _
  · exact congrFun (LinearMap.congr_fun (wilsonY_tHooftX_comm Lx Ly) ψ) _

/-- Every nonzero eigenspace of `H_TC` has dimension at least `4`. -/
theorem four_le_finrank_toricEigenspace_of_ne_bot (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (E : ℂ)
    (hne : toricEigenspace Lx Ly E ≠ ⊥) :
    4 ≤ Module.finrank ℂ (toricEigenspace Lx Ly E) := by
  rcases four_dvd_finrank_toricEigenspace Lx Ly E with ⟨k, hk⟩
  have hnt : Nontrivial (toricEigenspace Lx Ly E) := by
    rw [Submodule.nontrivial_iff_ne_bot]; exact hne
  have hpos : 0 < Module.finrank ℂ (toricEigenspace Lx Ly E) := Module.finrank_pos_iff.mpr hnt
  omega

/-! ### 3. Topological Error Protection (Single-Edge Indistinguishability) -/

/-- Standard computational-basis Hermitian inner product on `Hilb Lx Ly`. -/
def innerProd {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (ψ φ : Hilb Lx Ly) : ℂ :=
  ∑ s : Config Lx Ly, star (ψ s) * φ s

private lemma innerProd_neg_right {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (ψ φ : Hilb Lx Ly) :
    innerProd ψ (-φ) = -innerProd ψ φ := by simp [innerProd, Finset.sum_neg_distrib]

lemma innerProd_plaqOp {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (p : P Lx Ly) (ψ φ : Hilb Lx Ly) :
    innerProd (plaqOp Lx Ly p ψ) φ = innerProd ψ (plaqOp Lx Ly p φ) :=
  Finset.sum_congr rfl fun s _ => by simp only [plaqOp_apply, star_mul', star_signZ2]; ring

lemma innerProd_starOp {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (v : V Lx Ly) (ψ φ : Hilb Lx Ly) :
    innerProd (starOp Lx Ly v ψ) φ = innerProd ψ (starOp Lx Ly v φ) := by
  unfold innerProd; simp_rw [starOp_apply]
  calc ∑ s : Config Lx Ly, star (ψ (s + starFlip v)) * φ s
      = ∑ s : Config Lx Ly, star (ψ (s + starFlip v + starFlip v)) * φ (s + starFlip v) :=
          (Fintype.sum_equiv (Equiv.addRight (starFlip v)) _ _ (fun _ => rfl)).symm
    _ = ∑ s : Config Lx Ly, star (ψ s) * φ (s + starFlip v) := by simp [config_add_cancel_right]

lemma plaqOp_pauliX_anticomm {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (e : E Lx Ly) :
    plaqOp Lx Ly e.1 * pauliX e = -(pauliX e * plaqOp Lx Ly e.1) := by
  refine op_ext fun ψ s => ?_
  have h1x : (1 : ZMod Lx) ≠ 0 := zmod_one_ne_zero hLx
  have h1y : (1 : ZMod Ly) ≠ 0 := zmod_one_ne_zero hLy
  have hcurl : plaqCurl (basisFlip e) e.1 = 1 := by
    rcases e with ⟨⟨x, y⟩, b⟩; cases b
    · have hne : y + 1 ≠ y := fun h => h1y (by simpa using congrArg (· - y) h)
      simp [plaqCurl, basisFlip, hne]
    · have hne : x + 1 ≠ x := fun h => h1x (by simpa using congrArg (· - x) h)
      simp [plaqCurl, basisFlip, hne]
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, plaqOp_apply, pauliX,
    LinearMap.coe_mk, AddHom.coe_mk, plaqCurl_add, hcurl, signZ2_add, signZ2_one]; ring

lemma starOp_pauliZ_anticomm {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (e : E Lx Ly) :
    starOp Lx Ly e.1 * pauliZ e = -(pauliZ e * starOp Lx Ly e.1) := by
  refine op_ext fun ψ s => ?_
  have h1x : (1 : ZMod Lx) ≠ 0 := zmod_one_ne_zero hLx
  have h1y : (1 : ZMod Ly) ≠ 0 := zmod_one_ne_zero hLy
  have hflip : starFlip e.1 e = 1 := by
    rcases e with ⟨⟨x, y⟩, b⟩; cases b
    · have hne : x ≠ x - 1 := fun h => h1x (by
        have := congrArg (· - x) h; simpa [sub_eq_add_neg] using this.symm)
      simp [starFlip, basisFlip, hne]
    · have hne : y ≠ y - 1 := fun h => h1y (by
        have := congrArg (· - y) h; simpa [sub_eq_add_neg] using this.symm)
      simp [starFlip, basisFlip, hne]
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, starOp_apply, pauliZ,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, hflip, signZ2_add, signZ2_one]; ring

/-- Single-edge indistinguishability for `X_e`: `⟨ψ₁, X_e ψ₂⟩ = 0` on `groundSpace`. -/
theorem groundSpace_single_edge_pauliX_zero {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (e : E Lx Ly)
    {ψ₁ ψ₂ : Hilb Lx Ly} (h₁ : ψ₁ ∈ groundSpace Lx Ly) (h₂ : ψ₂ ∈ groundSpace Lx Ly) :
    innerProd ψ₁ (pauliX e ψ₂) = 0 :=
  complex_eq_zero_of_eq_neg <| by
    calc innerProd ψ₁ (pauliX e ψ₂)
        = innerProd (plaqOp Lx Ly e.1 ψ₁) (pauliX e ψ₂) := by rw [h₁.2 e.1]
      _ = innerProd ψ₁ ((plaqOp Lx Ly e.1 * pauliX e) ψ₂) := innerProd_plaqOp e.1 ψ₁ _
      _ = innerProd ψ₁ ((-(pauliX e * plaqOp Lx Ly e.1)) ψ₂) := by rw [plaqOp_pauliX_anticomm hLx hLy e]
      _ = -innerProd ψ₁ (pauliX e (plaqOp Lx Ly e.1 ψ₂)) := by
            simp [LinearMap.neg_apply, innerProd_neg_right, Module.End.mul_apply]
      _ = -innerProd ψ₁ (pauliX e ψ₂) := by rw [h₂.2 e.1]

/-- Single-edge indistinguishability for `Z_e`: `⟨ψ₁, Z_e ψ₂⟩ = 0` on `groundSpace`. -/
theorem groundSpace_single_edge_pauliZ_zero {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (e : E Lx Ly)
    {ψ₁ ψ₂ : Hilb Lx Ly} (h₁ : ψ₁ ∈ groundSpace Lx Ly) (h₂ : ψ₂ ∈ groundSpace Lx Ly) :
    innerProd ψ₁ (pauliZ e ψ₂) = 0 :=
  complex_eq_zero_of_eq_neg <| by
    calc innerProd ψ₁ (pauliZ e ψ₂)
        = innerProd (starOp Lx Ly e.1 ψ₁) (pauliZ e ψ₂) := by rw [h₁.1 e.1]
      _ = innerProd ψ₁ ((starOp Lx Ly e.1 * pauliZ e) ψ₂) := innerProd_starOp e.1 ψ₁ _
      _ = innerProd ψ₁ ((-(pauliZ e * starOp Lx Ly e.1)) ψ₂) := by rw [starOp_pauliZ_anticomm hLx hLy e]
      _ = -innerProd ψ₁ (pauliZ e (starOp Lx Ly e.1 ψ₂)) := by
            simp [LinearMap.neg_apply, innerProd_neg_right, Module.End.mul_apply]
      _ = -innerProd ψ₁ (pauliZ e ψ₂) := by rw [h₂.1 e.1]

/-- Single-edge indistinguishability for `X_e Z_e` (proportional to `Y_e`) on `groundSpace`. -/
theorem groundSpace_single_edge_pauliXZ_zero {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (e : E Lx Ly)
    {ψ₁ ψ₂ : Hilb Lx Ly} (h₁ : ψ₁ ∈ groundSpace Lx Ly) (h₂ : ψ₂ ∈ groundSpace Lx Ly) :
    innerProd ψ₁ ((pauliX e * pauliZ e) ψ₂) = 0 :=
  complex_eq_zero_of_eq_neg <| by
    have hcommZ : plaqOp Lx Ly e.1 * pauliZ e = pauliZ e * plaqOp Lx Ly e.1 :=
      op_ext fun ψ s => by simp [Module.End.mul_apply, plaqOp_apply, pauliZ]; ring
    have hneg : ∀ A B : Op Lx Ly, (-A) * B = -(A * B) := fun A B =>
      op_ext fun φ s => by simp [Module.End.mul_apply]
    have hanti : plaqOp Lx Ly e.1 * (pauliX e * pauliZ e) =
        -((pauliX e * pauliZ e) * plaqOp Lx Ly e.1) := by
      calc plaqOp Lx Ly e.1 * (pauliX e * pauliZ e)
          = (plaqOp Lx Ly e.1 * pauliX e) * pauliZ e := (mul_assoc _ _ _).symm
        _ = (-(pauliX e * plaqOp Lx Ly e.1)) * pauliZ e := by rw [plaqOp_pauliX_anticomm hLx hLy e]
        _ = -((pauliX e * plaqOp Lx Ly e.1) * pauliZ e) := hneg _ _
        _ = -(pauliX e * (plaqOp Lx Ly e.1 * pauliZ e)) := by rw [mul_assoc]
        _ = -((pauliX e * pauliZ e) * plaqOp Lx Ly e.1) := by rw [hcommZ, mul_assoc]
    calc innerProd ψ₁ ((pauliX e * pauliZ e) ψ₂)
        = innerProd (plaqOp Lx Ly e.1 ψ₁) ((pauliX e * pauliZ e) ψ₂) := by rw [h₁.2 e.1]
      _ = innerProd ψ₁ ((plaqOp Lx Ly e.1 * (pauliX e * pauliZ e)) ψ₂) := innerProd_plaqOp e.1 ψ₁ _
      _ = innerProd ψ₁ ((-((pauliX e * pauliZ e) * plaqOp Lx Ly e.1)) ψ₂) := by rw [hanti]
      _ = -innerProd ψ₁ ((pauliX e * pauliZ e) (plaqOp Lx Ly e.1 ψ₂)) := by
            simp [LinearMap.neg_apply, innerProd_neg_right, Module.End.mul_apply]
      _ = -innerProd ψ₁ ((pauliX e * pauliZ e) ψ₂) := by rw [h₂.2 e.1]

/-- Gap tightness witness: for `L_x, L_y ≥ 2`, `Z_{(0,0),false} |gs_{0,0}⟩` is a nonzero excited
eigenstate with exact energy `E₀ + 4` (two electric `e`-anyons at `(0,0)` and `(1,0)`). -/
theorem exists_excited_state_gap_four {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (_hLy : 2 ≤ Ly) :
    ∃ ψ : Hilb Lx Ly, ψ ≠ 0 ∧ ψ ∉ groundSpace Lx Ly ∧
      toricHamiltonian Lx Ly ψ = ((groundEnergy Lx Ly + 4 : ℝ) : ℂ) • ψ := by
  let e₀ : E Lx Ly := ((0, 0), false); let ψ₀ := gsVec Lx Ly (0, 0); let ψ := pauliZ e₀ ψ₀
  have h1x : (1 : ZMod Lx) ≠ 0 := zmod_one_ne_zero hLx
  have hψ0 : ψ ≠ 0 := fun h => gsVec_ne_zero (Lx := Lx) (Ly := Ly) (0, 0) <| by
    have := congrArg (pauliZ e₀) h; rw [← Module.End.mul_apply, pauliZ_sq, map_zero] at this; exact this
  have hgs0 : ψ₀ ∈ groundSpace Lx Ly := gsVec_mem_groundSpace (0, 0)
  let α : V Lx Ly → ℂ := fun v => if v = (0, 0) ∨ v = (1, 0) then -1 else 1
  have hB : ∀ p, plaqOp Lx Ly p ψ = (1 : ℂ) • ψ := fun p => by
    have hcm : plaqOp Lx Ly p * pauliZ e₀ = pauliZ e₀ * plaqOp Lx Ly p :=
      op_ext fun φ s => by simp [Module.End.mul_apply, plaqOp_apply, pauliZ]; ring
    rw [one_smul]; show (plaqOp Lx Ly p * pauliZ e₀) ψ₀ = pauliZ e₀ ψ₀
    rw [hcm, Module.End.mul_apply, hgs0.2 p]
  have hA : ∀ v : V Lx Ly, starOp Lx Ly v ψ = α v • ψ := fun v => by
    have hflip : starFlip v e₀ = if v = (0, 0) ∨ v = (1, 0) then 1 else 0 := by
      rw [starFlip_eq_coboundary_single]; simp only [coboundary, e₀, Pi.single_apply, zero_add]
      by_cases h0 : ((0 : ZMod Lx), (0 : ZMod Ly)) = v
      · subst h0; simp [show ((1 : ZMod Lx), (0 : ZMod Ly)) ≠ (0, 0) from fun h => h1x (congrArg Prod.fst h)]
      · by_cases h1 : ((1 : ZMod Lx), (0 : ZMod Ly)) = v
        · subst h1; simp [h0]
        · simp [h0, h1, Ne.symm h0, Ne.symm h1]
    have hrel : starOp Lx Ly v * pauliZ e₀ = α v • (pauliZ e₀ * starOp Lx Ly v) :=
      op_ext fun φ s => by
        simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
          starOp_apply, pauliZ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, hflip, α]
        split_ifs <;> simp [signZ2_add, signZ2_one]
    show (starOp Lx Ly v * pauliZ e₀) ψ₀ = _; rw [hrel, LinearMap.smul_apply, Module.End.mul_apply, hgs0.1 v]
  have hnot : ψ ∉ groundSpace Lx Ly := fun hmem => by
    have h0 := hA (0, 0); simp only [α, true_or, ↓reduceIte, hmem.1 (0, 0), neg_one_smul] at h0
    exact hψ0 (funext fun s => complex_eq_zero_of_eq_neg (congrFun h0 s))
  have hcardA : (Finset.univ.filter (fun v => α v = -1)).card = 2 := by
    have heq : Finset.univ.filter (fun v => α v = -1) = {(0, 0), (1, 0)} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, α]
      by_cases hv : v = (0, 0) ∨ v = (1, 0) <;> simp [hv]; norm_num
    rw [heq, Finset.card_pair]; intro h; exact h1x (congrArg Prod.fst h).symm
  have hcardB : (Finset.univ.filter (fun _ : P Lx Ly => (1 : ℂ) = -1)).card = 0 := by
    simp [show (1 : ℂ) ≠ -1 by norm_num]
  refine ⟨ψ, hψ0, hnot, ?_⟩
  have hH := toricHamiltonian_simultaneous_eigenstate α (fun _ => 1)
    (fun v => by dsimp [α]; split_ifs <;> simp) (fun _ => Or.inl rfl) hA hB
  rw [hcardA, hcardB] at hH; convert hH using 2; push_cast; ring

/-! ### 4. Master Summary Theorem -/

/-- Master summary theorem for Kitaev's 2D toric code on arbitrary periodic tori `T²(L_x, L_y)`
(`L_x, L_y ≥ 2`): stabilizer algebra, global constraints, exact 4-fold topological degeneracy,
tight volume-uniform spectral gap `Δ = 4`, mixed `ℤ₂^(1) × ℤ₂^(1)` 1-form 't Hooft anomaly
forcing `4 ∣ dim` on every eigenspace, and single-edge topological indistinguishability. -/
theorem toric_code_one_form_symmetry_master (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    ((∀ v p, starOp Lx Ly v * plaqOp Lx Ly p = plaqOp Lx Ly p * starOp Lx Ly v) ∧
     Finset.univ.noncommProd (starOp Lx Ly) (starOp_pairwise_comm Lx Ly Finset.univ) = 1 ∧
     Finset.univ.noncommProd (plaqOp Lx Ly) (plaqOp_pairwise_comm Lx Ly Finset.univ) = 1) ∧
    (Module.finrank ℂ (groundSpace Lx Ly) = 4 ∧
     (∀ ψ ∈ groundSpace Lx Ly, toricHamiltonian Lx Ly ψ = (groundEnergy Lx Ly : ℂ) • ψ) ∧
     (∀ (ψ : Hilb Lx Ly) (E : ℝ), ψ ≠ 0 → ψ ∉ groundSpace Lx Ly →
       toricHamiltonian Lx Ly ψ = (E : ℂ) • ψ → groundEnergy Lx Ly + 4 ≤ E) ∧
     (∃ ψ : Hilb Lx Ly, ψ ≠ 0 ∧ ψ ∉ groundSpace Lx Ly ∧
       toricHamiltonian Lx Ly ψ = ((groundEnergy Lx Ly + 4 : ℝ) : ℂ) • ψ)) ∧
    (wilsonX Lx Ly * tHooftX Lx Ly = -(tHooftX Lx Ly * wilsonX Lx Ly) ∧
     wilsonY Lx Ly * tHooftY Lx Ly = -(tHooftY Lx Ly * wilsonY Lx Ly) ∧
     wilsonX Lx Ly * toricHamiltonian Lx Ly = toricHamiltonian Lx Ly * wilsonX Lx Ly ∧
     wilsonY Lx Ly * toricHamiltonian Lx Ly = toricHamiltonian Lx Ly * wilsonY Lx Ly ∧
     tHooftX Lx Ly * toricHamiltonian Lx Ly = toricHamiltonian Lx Ly * tHooftX Lx Ly ∧
     tHooftY Lx Ly * toricHamiltonian Lx Ly = toricHamiltonian Lx Ly * tHooftY Lx Ly ∧
     (∀ E : ℂ, 4 ∣ Module.finrank ℂ (toricEigenspace Lx Ly E))) ∧
    (∀ (e : E Lx Ly) (ψ₁ ψ₂ : Hilb Lx Ly),
      ψ₁ ∈ groundSpace Lx Ly → ψ₂ ∈ groundSpace Lx Ly →
      innerProd ψ₁ (pauliX e ψ₂) = 0 ∧ innerProd ψ₁ (pauliZ e ψ₂) = 0 ∧
      innerProd ψ₁ ((pauliX e * pauliZ e) ψ₂) = 0) :=
  ⟨⟨starOp_plaqOp_comm Lx Ly, prod_starOp_eq_one Lx Ly, prod_plaqOp_eq_one Lx Ly⟩,
   ⟨finrank_groundSpace Lx Ly, fun _ h => toricHamiltonian_groundSpace h,
    fun _ _ _ hnot hE => spectral_gap_unconditional hnot hE,
    exists_excited_state_gap_four hLx hLy⟩,
   ⟨wilsonX_tHooftX_anticomm Lx Ly, wilsonY_tHooftY_anticomm Lx Ly,
    wilsonX_comm_H Lx Ly, wilsonY_comm_H Lx Ly, tHooftX_comm_H Lx Ly, tHooftY_comm_H Lx Ly,
    four_dvd_finrank_toricEigenspace Lx Ly⟩,
   fun e _ _ h₁ h₂ => ⟨groundSpace_single_edge_pauliX_zero hLx hLy e h₁ h₂,
     groundSpace_single_edge_pauliZ_zero hLx hLy e h₁ h₂,
     groundSpace_single_edge_pauliXZ_zero hLx hLy e h₁ h₂⟩⟩

end EverythingIsALie.TQFT.ToricCode
