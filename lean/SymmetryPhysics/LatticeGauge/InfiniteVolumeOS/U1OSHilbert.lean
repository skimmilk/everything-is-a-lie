/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.U1ReflectionPositivity
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.U1PlaquetteBound
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.OSReconstruction

/-!
# Infinite-Volume OS Hilbert Space & Self-Adjoint Contractive Transfer Semigroup for 4D `U(1)` Villain (`∀ β > 0`)

Constructs the complete complex infinite-volume Osterwalder–Schrader (OS) Hilbert space
`U1BulkOSHilbert β hβ`, unit vacuum vector `u1BulkOSVacuum β hβ`, and self-adjoint contractive
Euclidean time-transfer semigroup `u1BulkOSTransfer β hβ t` for 4D compact `U(1)` Villain lattice
gauge theory under **site-plane reflection across `t = 0`** for **EVERY `β > 0`**:

1. **OS Inner-Product Identity (`u1BulkOSEmbed_inner`):**
   `⟪u1BulkOSEmbed β hβ F, u1BulkOSEmbed β hβ G⟫_ℂ = u1BulkState β (Θ F * G)` for all
   `F, G : U1PosTimeObs`.
2. **Self-Adjoint Contractive Transfer Semigroup (`u1BulkOSTransfer`):**
   `T_0 = 1`, `T_{s + t} = T_s ∘L T_t`, `T_t = T_1 ^ t`, `IsSelfAdjoint (T_t)`, `‖T_t‖ ≤ 1`,
   `T_t Ω = Ω`, `T_t (embed F) = embed (u1PosTimeShift t F)`, and `0 ≤ ⟪v, T_{2k} v⟫_ℂ`.
3. **Unconditional Non-Triviality (`u1BulkOSHilbert_nontrivial`, `dim ≥ 2` for `∀ β > 0`):**
   The centered `t = 0` spatial plaquette fluctuation `[W_{p₀} - ω_β(W_{p₀}) · 1]` is orthogonal
   to `Ω` with strictly positive squared norm `1 - ω_β(W_{p₀})² > 0`, giving
   `LinearIndependent ℂ ![Ω, v]` and `2 ≤ Module.rank ℂ (U1BulkOSHilbert β hβ)` for every `β > 0`.
-/

namespace SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

open scoped Real BigOperators InnerProductSpace

noncomputable section

private lemma u1BulkState_sitePlaneReflect_mul (β : ℝ) (F G : U1PosTimeObs) :
    u1BulkState β (u1ObsSitePlaneReflect (u1PosToLocal F) * u1PosToLocal G) =
      F.coeff.sum fun a x => G.coeff.sum fun b y =>
        starRingEnd ℂ x * y * (u1BulkWilson β (sitePlaneReflectCurrent a.1 + b.1) : ℂ) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, add_mul, map_add, ih₁, ih₂, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun _ _ => by simp [map_add, add_mul])]
  | single a x =>
    have hMapF : u1PosToLocal (AddMonoidAlgebra.single a x) = AddMonoidAlgebra.single a.1 x := by
      simp [u1PosToLocal]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ =>
      rw [map_add, mul_add, map_add, ih₁, ih₂, AddMonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
    | single b y =>
      have hMapG : u1PosToLocal (AddMonoidAlgebra.single b y) = AddMonoidAlgebra.single b.1 y := by
        simp [u1PosToLocal]
      rw [hMapF, hMapG, u1ObsSitePlaneReflect, groupAlgAntiInvol_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp)]
      have hS : AddMonoidAlgebra.single (sitePlaneReflectCurrent a.1 + b.1) (starRingEnd ℂ x * y) =
          (starRingEnd ℂ x * y) • u1WilsonObs (sitePlaneReflectCurrent a.1 + b.1) := by
        rw [u1WilsonObs, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hS, map_smul, u1BulkState_wilson, smul_eq_mul]

/-- Site-plane OS kernel data for 4D compact `U(1)` Villain LGT at coupling `β > 0`. -/
def u1OSKernelData (β : ℝ) (hβ : 0 < β) : OSKernelData PosTimeClosedCurrentZ4 where
  K a b := u1BulkWilson β (sitePlaneReflectCurrent a.1 + b.1)
  zero := 0
  shift k a := posTimeShiftCurrent k a
  symm a b := by
    rw [← u1BulkWilson_sitePlane_reflect hβ (sitePlaneReflectCurrent a.1 + b.1),
      map_add, sitePlaneReflectCurrent_invol, add_comm]
  abs_le_one a b := by
    have hB := u1BulkWilson_bounds (sitePlaneReflectCurrent a.1 + b.1) hβ
    rw [abs_of_nonneg hB.1]; exact hB.2
  zero_zero := by
    have h0 : sitePlaneReflectCurrent (0 : PosTimeClosedCurrentZ4).1 + (0 : PosTimeClosedCurrentZ4).1 = 0 := by
      simp
    rw [h0]; exact u1BulkWilson_zero hβ
  shift_zero := posTimeShiftCurrent_zero
  shift_add := posTimeShiftCurrent_add
  shift_zero_elem t := map_zero (posTimeShiftCurrent t)
  shift_symm t a b := by
    change u1BulkWilson β (sitePlaneReflectCurrent (translateCurrent (timeShiftVecZ4 (t : ℤ)) a.1) + b.1) =
      u1BulkWilson β (sitePlaneReflectCurrent a.1 + translateCurrent (timeShiftVecZ4 (t : ℤ)) b.1)
    rw [sitePlaneReflectCurrent_translate_time,
      ← u1BulkWilson_translate (timeShiftVecZ4 (t : ℤ)) _ hβ, map_add, ← translateCurrent_add]
    have hZ : timeShiftVecZ4 (t : ℤ) + timeShiftVecZ4 (-(t : ℤ)) = 0 := funext fun ρ => by
      by_cases hρ : ρ = 3 <;> simp [timeShiftVecZ4, hρ]
    rw [hZ, translateCurrent_zero]
  os_pos f := by
    let F : U1PosTimeObs := f.sum fun a x => AddMonoidAlgebra.single a (x : ℂ)
    have hCoeffMap : ∀ g : PosTimeClosedCurrentZ4 →₀ ℝ,
        (g.sum fun a x => AddMonoidAlgebra.single a (x : ℂ)).coeff = g.mapRange Complex.ofReal rfl := fun g => by
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp),
          AddMonoidAlgebra.coeff_add, ih₁, ih₂, Finsupp.mapRange_add (fun _ _ => by simp)]
      | single a x =>
        rw [Finsupp.sum_single_index (by simp), AddMonoidAlgebra.coeff_single, Finsupp.mapRange_single]
    have hFcoeff : F.coeff = f.mapRange Complex.ofReal rfl := hCoeffMap f
    have hRP := (u1BulkState_sitePlane_reflection_positive hβ F).1
    rw [u1BulkState_sitePlaneReflect_mul, hFcoeff] at hRP
    have hEq : (f.mapRange Complex.ofReal rfl).sum (fun a x => (f.mapRange Complex.ofReal rfl).sum
        fun b y => starRingEnd ℂ x * y * (u1BulkWilson β (sitePlaneReflectCurrent a.1 + b.1) : ℂ)) =
        ((f.sum fun a x => f.sum fun b y => x * y * u1BulkWilson β (sitePlaneReflectCurrent a.1 + b.1) : ℝ) : ℂ) := by
      change (f.mapRange Complex.ofReal rfl).sum _ =
        ((∑ a ∈ f.support, ∑ b ∈ f.support,
          f a * f b * u1BulkWilson β (sitePlaneReflectCurrent a.1 + b.1) : ℝ) : ℂ)
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ => by simp),
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ => by simp),
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Complex.conj_ofReal]
    rw [hEq, Complex.ofReal_re] at hRP
    exact hRP

/-- **Infinite-Volume Complete Complex OS Hilbert Space `U1BulkOSHilbert β hβ`** for 4D compact
`U(1)` Villain LGT under site-plane reflection across `t = 0` (`∀ β > 0`). -/
abbrev U1BulkOSHilbert (β : ℝ) (hβ : 0 < β) : Type := OSHilbertC (u1OSKernelData β hβ)

/-- Canonical complex linear embedding `U1PosTimeObs →ₗ[ℂ] U1BulkOSHilbert β hβ`. -/
def u1BulkOSEmbed (β : ℝ) (hβ : 0 < β) : U1PosTimeObs →ₗ[ℂ] U1BulkOSHilbert β hβ where
  toFun F := osEmbed (u1OSKernelData β hβ) F.coeff
  map_add' F₁ F₂ := by rw [AddMonoidAlgebra.coeff_add, map_add]
  map_smul' c F := by simp [AddMonoidAlgebra.coeff_smul]

/-- **Exact OS Inner-Product Reconstruction Identity (`∀ β > 0`):**
`⟪u1BulkOSEmbed β hβ F, u1BulkOSEmbed β hβ G⟫_ℂ = u1BulkState β (Θ F * G)`. -/
@[simp] theorem u1BulkOSEmbed_inner {β : ℝ} (hβ : 0 < β) (F G : U1PosTimeObs) :
    ⟪u1BulkOSEmbed β hβ F, u1BulkOSEmbed β hβ G⟫_ℂ =
      u1BulkState β (u1ObsSitePlaneReflect (u1PosToLocal F) * u1PosToLocal G) := by
  change ⟪osEmbed (u1OSKernelData β hβ) F.coeff, osEmbed (u1OSKernelData β hβ) G.coeff⟫_ℂ = _
  rw [osEmbed_inner, u1BulkState_sitePlaneReflect_mul]; rfl

/-- Unit vacuum vector `Ω_β = [1]` in `U1BulkOSHilbert β hβ`. -/
def u1BulkOSVacuum (β : ℝ) (hβ : 0 < β) : U1BulkOSHilbert β hβ := osVacuum (u1OSKernelData β hβ)

theorem u1BulkOSVacuum_eq_embed_one {β : ℝ} (hβ : 0 < β) :
    u1BulkOSVacuum β hβ = u1BulkOSEmbed β hβ 1 := rfl

theorem u1BulkOSVacuum_norm {β : ℝ} (hβ : 0 < β) : ‖u1BulkOSVacuum β hβ‖ = 1 :=
  osVacuum_norm (u1OSKernelData β hβ)

/-- **Infinite-Volume Self-Adjoint Contractive OS Transfer Semigroup (`∀ β > 0`, `t : ℕ`):**
`u1BulkOSTransfer β hβ t : U1BulkOSHilbert β hβ →L[ℂ] U1BulkOSHilbert β hβ`. -/
def u1BulkOSTransfer (β : ℝ) (hβ : 0 < β) (t : ℕ) :
    U1BulkOSHilbert β hβ →L[ℂ] U1BulkOSHilbert β hβ :=
  osTransferOp (u1OSKernelData β hβ) t

theorem u1BulkOSTransfer_zero {β : ℝ} (hβ : 0 < β) : u1BulkOSTransfer β hβ 0 = 1 :=
  osTransferOp_zero (u1OSKernelData β hβ)

theorem u1BulkOSTransfer_add {β : ℝ} (hβ : 0 < β) (s t : ℕ) :
    u1BulkOSTransfer β hβ (s + t) = (u1BulkOSTransfer β hβ s).comp (u1BulkOSTransfer β hβ t) :=
  osTransferOp_add (u1OSKernelData β hβ) s t

theorem u1BulkOSTransfer_eq_pow {β : ℝ} (hβ : 0 < β) (t : ℕ) :
    u1BulkOSTransfer β hβ t = (u1BulkOSTransfer β hβ 1) ^ t :=
  osTransferOp_eq_pow (u1OSKernelData β hβ) t

theorem u1BulkOSTransfer_isSelfAdjoint {β : ℝ} (hβ : 0 < β) (t : ℕ) :
    IsSelfAdjoint (u1BulkOSTransfer β hβ t) :=
  osTransferOp_isSelfAdjoint (u1OSKernelData β hβ) t

theorem u1BulkOSTransfer_adjoint {β : ℝ} (hβ : 0 < β) (t : ℕ) :
    ContinuousLinearMap.adjoint (u1BulkOSTransfer β hβ t) = u1BulkOSTransfer β hβ t :=
  osTransferOp_adjoint (u1OSKernelData β hβ) t

theorem u1BulkOSTransfer_norm_le_one {β : ℝ} (hβ : 0 < β) (t : ℕ) :
    ‖u1BulkOSTransfer β hβ t‖ ≤ 1 :=
  osTransferOp_norm_le_one (u1OSKernelData β hβ) t

theorem u1BulkOSTransfer_vacuum {β : ℝ} (hβ : 0 < β) (t : ℕ) :
    u1BulkOSTransfer β hβ t (u1BulkOSVacuum β hβ) = u1BulkOSVacuum β hβ :=
  osTransferOp_vacuum (u1OSKernelData β hβ) t

theorem u1BulkOSTransfer_even_pos {β : ℝ} (hβ : 0 < β) (k : ℕ) (v : U1BulkOSHilbert β hβ) :
    0 ≤ (⟪v, u1BulkOSTransfer β hβ (2 * k) v⟫_ℂ).re ∧
    (⟪v, u1BulkOSTransfer β hβ (2 * k) v⟫_ℂ).im = 0 :=
  osTransferOp_even_pos (u1OSKernelData β hβ) k v

theorem u1BulkOSTransfer_embed {β : ℝ} (hβ : 0 < β) (t : ℕ) (F : U1PosTimeObs) :
    u1BulkOSTransfer β hβ t (u1BulkOSEmbed β hβ F) = u1BulkOSEmbed β hβ (u1PosTimeShift t F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
  | single a c =>
    change osTransferOp (u1OSKernelData β hβ) t (osEmbed (u1OSKernelData β hβ) (AddMonoidAlgebra.single a c).coeff) =
      osEmbed (u1OSKernelData β hβ) (u1PosTimeShift t (AddMonoidAlgebra.single a c)).coeff
    have hSh : u1PosTimeShift t (AddMonoidAlgebra.single a c) =
        AddMonoidAlgebra.single (posTimeShiftCurrent t a) c := by simp [u1PosTimeShift]
    rw [hSh, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, osTransferOp_osEmbed,
      osTimeShiftLin_single]; rfl

/-- **Unconditional Non-Triviality (`dim ≥ 2`, `∀ β > 0`):**
For EVERY `β > 0`, the centered `t = 0` spatial plaquette fluctuation
`v = [W_{p₀} - ω_β(W_{p₀}) · 1]` in `U1BulkOSHilbert β hβ` is orthogonal to `Ω_β`, nonzero,
and linearly independent of `Ω_β` (hence `2 ≤ Module.rank ℂ (U1BulkOSHilbert β hβ)`).
Note: this `dim ≥ 2` bound uses a spatial loop lying in the `t = 0` reflection hyperplane and
does not establish that a non-vacuum vector survives one step of time evolution (`T_1`). -/
theorem u1BulkOSHilbert_nontrivial {β : ℝ} (hβ : 0 < β) :
    let v := osFluctuation (u1OSKernelData β hβ) refSpatialPlaqCurrentZ4
    ⟪u1BulkOSVacuum β hβ, v⟫_ℂ = 0 ∧ 0 < ‖v‖ ^ 2 ∧ v ≠ 0 ∧
      LinearIndependent ℂ ![u1BulkOSVacuum β hβ, v] ∧
      (2 : Cardinal) ≤ Module.rank ℂ (U1BulkOSHilbert β hβ) := by
  have hDiag : (u1OSKernelData β hβ).K refSpatialPlaqCurrentZ4 refSpatialPlaqCurrentZ4 = 1 := by
    change u1BulkWilson β (sitePlaneReflectCurrent refSpatialPlaqCurrentZ4.1 + refSpatialPlaqCurrentZ4.1) = 1
    rw [sitePlaneReflectCurrent_refSpatialPlaq, neg_add_cancel]
    exact u1BulkWilson_zero hβ
  have hOff : |(u1OSKernelData β hβ).K (u1OSKernelData β hβ).zero refSpatialPlaqCurrentZ4| < 1 := by
    change |u1BulkWilson β (sitePlaneReflectCurrent 0 + refSpatialPlaqCurrentZ4.1)| < 1
    rw [map_zero, zero_add, abs_of_nonneg (u1BulkWilson_bounds _ hβ).1]
    exact u1BulkWilson_refPlaq_lt_one hβ
  exact osHilbertC_dim_ge_two (u1OSKernelData β hβ) refSpatialPlaqCurrentZ4 hDiag hOff

end
end SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
