/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.TransferPositivityAndHamiltonian
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.U1SurvivingBound

/-!
# Infinite-Volume Time Evolution, `T₁ ≥ 0` & Volume-Uniform Surviving States for 4D Compact `U(1)` Villain (`∀ β > 0`)

Establishes the complete infinite-volume Euclidean time-evolution structure for 4D compact `U(1)`
Villain lattice gauge theory for **EVERY `β > 0`**:

1. **Link-Midpoint OS Hilbert Space `U1LinkMidOSHilbert β hβ` (`∀ β > 0`):**
   Constructed from strictly positive-time (`t ≥ 1`) observables with reflection `Θ_{1/2}` across
   `t = 1/2`, connected to the site-plane (`t = 0`) space `U1BulkOSHilbert β hβ` via the canonical
   contraction `u1LinkMidContraction β hβ` satisfying `‖ι v‖^2 = (⟪v, T_1 v⟫).re` and
   `ker ι = ker T_1`.
2. **Positive-Semidefinite Single-Step & All-Time Transfer (`∀ β > 0`, `∀ t : ℕ`):**
   Proves `0 ≤ (⟪v, u1BulkOSTransfer β hβ t v⟫_ℂ).re` and `.im = 0` on the existing site-plane
   space `U1BulkOSHilbert β hβ` (positive semidefinite; never claiming strict positivity).
3. **Volume-Uniform Surviving State (`u1_beta_pos_surviving_state`, `∀ β > 0`):**
   For every `β > 0`, the centered `t = 0` spatial plaquette fluctuation `v ⊥ Ω` satisfies
   `0 < (1/8) * Real.exp (-2 / β) * (1 - ω_β(W_{p₀})^2)^2 ≤ (⟪v, T_1 v⟫_ℂ).re`, giving
   `T_1 v ≠ 0`, `2 ≤ Module.rank ℂ (LinearMap.range T_1)`, `2 ≤ Module.rank ℂ (LinearMap.ker T_1)ᗮ`,
   `2 ≤ Module.rank ℂ (U1LinkMidOSHilbert β hβ)`, `v ∈ osHamiltonianDomain`, and
   `0 ≤ osStepEnergy v`.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

open scoped Real BigOperators InnerProductSpace
open Filter _root_.Topology
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. Link-Midpoint OS Hilbert Space, Contraction & `T_t ≥ 0` (`∀ β > 0`) -/

section U1LinkMidOS

/-- Exact link-midpoint reflection invariance of `u1BulkWilson β` (`∀ β > 0`). -/
theorem u1BulkWilson_linkMid_reflect {β : ℝ} (hβ : 0 < β) (J : ClosedCurrentZ4) :
    u1BulkWilson β (linkMidReflectCurrent J) = u1BulkWilson β J := by
  rw [linkMidReflectCurrent_eq_translate_sitePlane, u1BulkWilson_translate _ _ hβ,
    u1BulkWilson_sitePlane_reflect hβ]

private lemma u1BulkState_linkMidReflect_mul (β : ℝ) (F G : U1StrictPosTimeObs) :
    u1BulkState β (u1ObsLinkMidReflect (u1StrictPosToLocal F) * u1StrictPosToLocal G) =
      F.coeff.sum fun a x => G.coeff.sum fun b y =>
        starRingEnd ℂ x * y * (u1BulkWilson β (linkMidReflectCurrent a.1 + b.1) : ℂ) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, add_mul, map_add, ih₁, ih₂, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun _ _ => by simp [map_add, add_mul])]
  | single a x =>
    have hMapF : u1StrictPosToLocal (AddMonoidAlgebra.single a x) = AddMonoidAlgebra.single a.1 x := by
      simp [u1StrictPosToLocal]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ =>
      rw [map_add, mul_add, map_add, ih₁, ih₂, AddMonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
    | single b y =>
      have hMapG : u1StrictPosToLocal (AddMonoidAlgebra.single b y) = AddMonoidAlgebra.single b.1 y := by
        simp [u1StrictPosToLocal]
      rw [hMapF, hMapG, u1ObsLinkMidReflect, groupAlgAntiInvol_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp)]
      have hS : AddMonoidAlgebra.single (linkMidReflectCurrent a.1 + b.1) (starRingEnd ℂ x * y) =
          (starRingEnd ℂ x * y) • u1WilsonObs (linkMidReflectCurrent a.1 + b.1) := by
        rw [u1WilsonObs, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hS, map_smul, u1BulkState_wilson, smul_eq_mul]

/-- Link-midpoint (`t = 1/2`) OS kernel data for 4D compact `U(1)` Villain LGT (`∀ β > 0`). -/
def u1LinkMidOSKernelData (β : ℝ) (hβ : 0 < β) : OSKernelData StrictPosTimeClosedCurrentZ4 where
  K a b := u1BulkWilson β (linkMidReflectCurrent a.1 + b.1)
  zero := 0
  shift k a := strictPosTimeShiftCurrent k a
  symm a b := by
    rw [← u1BulkWilson_linkMid_reflect hβ (linkMidReflectCurrent a.1 + b.1),
      map_add, linkMidReflectCurrent_invol, add_comm]
  abs_le_one a b := by
    have hB := u1BulkWilson_bounds (linkMidReflectCurrent a.1 + b.1) hβ
    rw [abs_of_nonneg hB.1]; exact hB.2
  zero_zero := by
    have h0 : linkMidReflectCurrent (0 : StrictPosTimeClosedCurrentZ4).1 +
        (0 : StrictPosTimeClosedCurrentZ4).1 = 0 := by simp
    rw [h0]; exact u1BulkWilson_zero hβ
  shift_zero := strictPosTimeShiftCurrent_zero
  shift_add := strictPosTimeShiftCurrent_add
  shift_zero_elem t := map_zero (strictPosTimeShiftCurrent t)
  shift_symm t a b := by
    change u1BulkWilson β (linkMidReflectCurrent (translateCurrent (timeShiftVecZ4 (t : ℤ)) a.1) + b.1) =
      u1BulkWilson β (linkMidReflectCurrent a.1 + translateCurrent (timeShiftVecZ4 (t : ℤ)) b.1)
    rw [linkMidReflectCurrent_translate_time,
      ← u1BulkWilson_translate (timeShiftVecZ4 (t : ℤ)) _ hβ, map_add, ← translateCurrent_add]
    have hZ : timeShiftVecZ4 (t : ℤ) + timeShiftVecZ4 (-(t : ℤ)) = 0 := funext fun ρ => by
      by_cases hρ : ρ = 3 <;> simp [timeShiftVecZ4, hρ]
    rw [hZ, translateCurrent_zero]
  os_pos f := by
    let F : U1StrictPosTimeObs := f.sum fun a x => AddMonoidAlgebra.single a (x : ℂ)
    have hCoeffMap : ∀ g : StrictPosTimeClosedCurrentZ4 →₀ ℝ,
        (g.sum fun a x => AddMonoidAlgebra.single a (x : ℂ)).coeff = g.mapRange Complex.ofReal rfl := fun g => by
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp),
          AddMonoidAlgebra.coeff_add, ih₁, ih₂, Finsupp.mapRange_add (fun _ _ => by simp)]
      | single a x =>
        rw [Finsupp.sum_single_index (by simp), AddMonoidAlgebra.coeff_single, Finsupp.mapRange_single]
    have hFcoeff : F.coeff = f.mapRange Complex.ofReal rfl := hCoeffMap f
    have hRP := (u1BulkState_linkMid_reflection_positive hβ F).1
    rw [u1BulkState_linkMidReflect_mul, hFcoeff] at hRP
    have hEq : (f.mapRange Complex.ofReal rfl).sum (fun a x => (f.mapRange Complex.ofReal rfl).sum
        fun b y => starRingEnd ℂ x * y * (u1BulkWilson β (linkMidReflectCurrent a.1 + b.1) : ℂ)) =
        ((f.sum fun a x => f.sum fun b y => x * y * u1BulkWilson β (linkMidReflectCurrent a.1 + b.1) : ℝ) : ℂ) := by
      change (f.mapRange Complex.ofReal rfl).sum _ =
        ((∑ a ∈ f.support, ∑ b ∈ f.support,
          f a * f b * u1BulkWilson β (linkMidReflectCurrent a.1 + b.1) : ℝ) : ℂ)
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ => by simp),
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ => by simp),
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ => ?_; simp [Complex.conj_ofReal]
    rw [hEq, Complex.ofReal_re] at hRP; exact hRP

/-- **Link-Midpoint (`t = 1/2`) OS Hilbert Space `U1LinkMidOSHilbert β hβ`** for 4D compact `U(1)`
Villain LGT (`∀ β > 0`), distinct from the site-plane (`t = 0`) space `U1BulkOSHilbert β hβ`. -/
abbrev U1LinkMidOSHilbert (β : ℝ) (hβ : 0 < β) : Type := OSHilbertC (u1LinkMidOSKernelData β hβ)

/-- Canonical linear embedding `U1StrictPosTimeObs →ₗ[ℂ] U1LinkMidOSHilbert β hβ`. -/
def u1LinkMidOSEmbed (β : ℝ) (hβ : 0 < β) : U1StrictPosTimeObs →ₗ[ℂ] U1LinkMidOSHilbert β hβ where
  toFun F := osEmbed (u1LinkMidOSKernelData β hβ) F.coeff
  map_add' F₁ F₂ := by rw [AddMonoidAlgebra.coeff_add, map_add]
  map_smul' c F := by simp [AddMonoidAlgebra.coeff_smul]

@[simp] theorem u1LinkMidOSEmbed_inner {β : ℝ} (hβ : 0 < β) (F G : U1StrictPosTimeObs) :
    ⟪u1LinkMidOSEmbed β hβ F, u1LinkMidOSEmbed β hβ G⟫_ℂ =
      u1BulkState β (u1ObsLinkMidReflect (u1StrictPosToLocal F) * u1StrictPosToLocal G) := by
  change ⟪osEmbed (u1LinkMidOSKernelData β hβ) F.coeff, osEmbed (u1LinkMidOSKernelData β hβ) G.coeff⟫_ℂ = _
  rw [osEmbed_inner, u1BulkState_linkMidReflect_mul]; rfl

/-- Unit vacuum vector `Ω_{1/2}` in `U1LinkMidOSHilbert β hβ`. -/
def u1LinkMidOSVacuum (β : ℝ) (hβ : 0 < β) : U1LinkMidOSHilbert β hβ :=
  osVacuum (u1LinkMidOSKernelData β hβ)

theorem u1LinkMidOSVacuum_norm {β : ℝ} (hβ : 0 < β) : ‖u1LinkMidOSVacuum β hβ‖ = 1 :=
  osVacuum_norm (u1LinkMidOSKernelData β hβ)

/-- Self-adjoint contractive transfer semigroup on `U1LinkMidOSHilbert β hβ`. -/
def u1LinkMidOSTransfer (β : ℝ) (hβ : 0 < β) (t : ℕ) :
    U1LinkMidOSHilbert β hβ →L[ℂ] U1LinkMidOSHilbert β hβ :=
  osTransferOp (u1LinkMidOSKernelData β hβ) t

/-- Exact intertwining bridge from `U1BulkOSHilbert β hβ` (`t = 0`) to `U1LinkMidOSHilbert β hβ` (`t = 1/2`). -/
def u1LinkMidBridge (β : ℝ) (hβ : 0 < β) :
    OSLinkMidBridge (u1OSKernelData β hβ) (u1LinkMidOSKernelData β hβ) where
  step := u1PosToStrictPos
  step_zero := map_zero u1PosToStrictPos
  step_shift := u1PosToStrictPos_shift
  kernel_eq a b := by
    change u1BulkWilson β (linkMidReflectCurrent (translateCurrent (timeShiftVecZ4 1) a.1) +
      translateCurrent (timeShiftVecZ4 1) b.1) =
      u1BulkWilson β (sitePlaneReflectCurrent a.1 + translateCurrent (timeShiftVecZ4 1) b.1)
    rw [linkMidReflectCurrent_translate_one]

/-- Canonical contraction `ι : U1BulkOSHilbert β hβ →L[ℂ] U1LinkMidOSHilbert β hβ`. -/
def u1LinkMidContraction (β : ℝ) (hβ : 0 < β) :
    U1BulkOSHilbert β hβ →L[ℂ] U1LinkMidOSHilbert β hβ :=
  osLinkMidContraction (u1LinkMidBridge β hβ)

theorem u1LinkMidContraction_norm_sq {β : ℝ} (hβ : 0 < β) (v : U1BulkOSHilbert β hβ) :
    ‖u1LinkMidContraction β hβ v‖ ^ 2 = (⟪v, u1BulkOSTransfer β hβ 1 v⟫_ℂ).re :=
  osLinkMidContraction_norm_sq (u1LinkMidBridge β hβ) v

theorem u1LinkMidContraction_ker_eq {β : ℝ} (hβ : 0 < β) :
    LinearMap.ker (u1LinkMidContraction β hβ).toLinearMap =
      LinearMap.ker (u1BulkOSTransfer β hβ 1).toLinearMap :=
  osLinkMidContraction_ker_eq (u1LinkMidBridge β hβ)

/-- **Single-Step Transfer Positivity on `U1BulkOSHilbert β hβ` (`T_1 ≥ 0`, `∀ β > 0`):**
The existing site-plane transfer operator `u1BulkOSTransfer β hβ 1` is positive semidefinite
(not claiming strict positivity). -/
theorem u1BulkOSTransfer_one_pos {β : ℝ} (hβ : 0 < β) (v : U1BulkOSHilbert β hβ) :
    0 ≤ (⟪v, u1BulkOSTransfer β hβ 1 v⟫_ℂ).re ∧ (⟪v, u1BulkOSTransfer β hβ 1 v⟫_ℂ).im = 0 :=
  osTransferOp_one_pos (u1LinkMidBridge β hβ) v

/-- **All-Time Transfer Positivity on `U1BulkOSHilbert β hβ` (`T_t ≥ 0`, `∀ β > 0`, `∀ t : ℕ`).** -/
theorem u1BulkOSTransfer_all_pos {β : ℝ} (hβ : 0 < β) (t : ℕ) (v : U1BulkOSHilbert β hβ) :
    0 ≤ (⟪v, u1BulkOSTransfer β hβ t v⟫_ℂ).re ∧ (⟪v, u1BulkOSTransfer β hβ t v⟫_ℂ).im = 0 :=
  osTransferOp_all_pos (u1LinkMidBridge β hβ) t v

end U1LinkMidOS

/-! ### 2. Volume-Uniform Surviving State & `dim ≥ 2` (`∀ β > 0`) -/

section U1BetaPos

/-- **Volume-Uniform Surviving-State Theorem for 4D Compact `U(1)` Villain (`∀ β > 0`):**
For EVERY `β > 0`, the centered `t = 0` spatial plaquette fluctuation
`v = osFluctuation (u1OSKernelData β hβ) refSpatialPlaqCurrentZ4` (`v ⊥ Ω`) satisfies the
volume-uniform strictly positive one-step lower bound
`0 < (1/8) * Real.exp (-2 / β) * (1 - ω_β(W_{p₀})^2)^2 ≤ (⟪v, T_1 v⟫_ℂ).re`,
establishing `T_1 v ≠ 0`, `dim(ran T_1) ≥ 2`, `dim((ker T_1)⊥) ≥ 2`,
`dim(U1LinkMidOSHilbert β hβ) ≥ 2`, `v ∈ osHamiltonianDomain`, and `0 ≤ osStepEnergy v`. -/
theorem u1_beta_pos_surviving_state {β : ℝ} (hβ : 0 < β) :
    let D₀ := u1OSKernelData β hβ
    let Ω₀ := u1BulkOSVacuum β hβ
    let T₁ := u1BulkOSTransfer β hβ 1
    let v := osFluctuation D₀ refSpatialPlaqCurrentZ4
    let c := u1BulkWilson β refSpatialPlaqCurrentZ4.1
    let lb := (1 / 8 : ℝ) * Real.exp (-2 / β) * (1 - c ^ 2) ^ 2
    ⟪Ω₀, v⟫_ℂ = 0 ∧ 0 < lb ∧ lb ≤ (⟪v, T₁ v⟫_ℂ).re ∧
      T₁ v ≠ 0 ∧ 0 < ‖T₁ v‖ ∧ ⟪Ω₀, T₁ v⟫_ℂ = 0 ∧
      LinearIndependent ℂ ![Ω₀, T₁ v] ∧
      (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.range T₁.toLinearMap) ∧
      (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.ker T₁.toLinearMap)ᗮ ∧
      (2 : Cardinal) ≤ Module.rank ℂ (U1LinkMidOSHilbert β hβ) ∧
      v ∈ osHamiltonianDomain (D₀ := D₀) ∧
      0 ≤ osStepEnergy (D₀ := D₀) v := by
  intro D₀ Ω₀ T₁ v c lb
  have hOrth : ⟪Ω₀, v⟫_ℂ = 0 := (u1BulkOSHilbert_nontrivial hβ).1
  have hcB := u1BulkWilson_bounds refSpatialPlaqCurrentZ4.1 hβ
  have hcLt : c < 1 := u1BulkWilson_refPlaq_lt_one hβ
  have hLbPos : 0 < lb := by
    have h1mc : 0 < 1 - c ^ 2 := by nlinarith
    exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (pow_pos h1mc 2)
  let F₀ : U1PosTimeObs :=
    AddMonoidAlgebra.single refSpatialPlaqCurrentZ4 1 - (c : ℂ) • (1 : U1PosTimeObs)
  have hvEq : v = u1BulkOSEmbed β hβ F₀ := by
    have hK0 : D₀.K D₀.zero refSpatialPlaqCurrentZ4 = c := by
      change u1BulkWilson β (sitePlaneReflectCurrent 0 + refSpatialPlaqCurrentZ4.1) = c
      simp [c]
    change osEmbed D₀ (Finsupp.single refSpatialPlaqCurrentZ4 1 - (D₀.K D₀.zero refSpatialPlaqCurrentZ4 : ℂ) • Finsupp.single D₀.zero 1) =
      osEmbed D₀ F₀.coeff
    rw [hK0]; rfl
  have hInnerEq : ⟪v, T₁ v⟫_ℂ =
      u1BulkState β (u1ObsSitePlaneReflect (u1PosToLocal F₀) * u1PosToLocal (u1PosTimeShift 1 F₀)) := by
    rw [hvEq, u1BulkOSTransfer_embed, u1BulkOSEmbed_inner]
  have hLbLe : lb ≤ (⟪v, T₁ v⟫_ℂ).re := by
    rw [hInnerEq]; exact u1_linkMid_surviving_lower_bound hβ
  have hPos : 0 < (⟪v, T₁ v⟫_ℂ).re := lt_of_lt_of_le hLbPos hLbLe
  have hSurv := osTransfer_surviving_dim_ge_two (u1LinkMidBridge β hβ) hOrth hPos
  have hDom : v ∈ osHamiltonianDomain (D₀ := D₀) := hSurv.1
  have hE := (osStepEnergy_properties (u1LinkMidBridge β hβ) hDom).2.2.1
  exact ⟨hOrth, hLbPos, hLbLe, hSurv.1, hSurv.2.1, hSurv.2.2.1, hSurv.2.2.2.1,
    hSurv.2.2.2.2.1, hSurv.2.2.2.2.2.1, hSurv.2.2.2.2.2.2.2.2.2, hDom, hE⟩

end U1BetaPos

end
end SymmetryPhysics.LatticeGauge.LatticeTimeEvolution
