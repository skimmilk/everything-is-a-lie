/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.TransferPositivityAndHamiltonian
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.Z2SurvivingBound

/-!
# Infinite-Volume Time Evolution, `T₁ ≥ 0`, `β = 0` Kernel Collapse & `β > 0` Surviving States for 4D Pure `ℤ₂`

Establishes the complete infinite-volume Euclidean time-evolution structure for 4D pure `ℤ₂`
Wilson lattice gauge theory:

1. **Link-Midpoint OS Hilbert Space `Z2LinkMidOSHilbert β hβ` (`∀ β ≥ 0`):**
   Constructed from strictly positive-time (`t ≥ 1`) observables with reflection `Θ_{1/2}` across
   `t = 1/2`, connected to the site-plane (`t = 0`) space `Z2BulkOSHilbert β hβ` via the canonical
   contraction `z2LinkMidContraction β hβ` satisfying `‖ι v‖^2 = (⟪v, T_1 v⟫).re` and
   `ker ι = ker T_1`.
2. **Positive-Semidefinite Single-Step & All-Time Transfer (`∀ β ≥ 0`, `∀ t : ℕ`):**
   Proves `0 ≤ (⟪v, z2BulkOSTransfer β hβ t v⟫_ℂ).re` and `.im = 0` on the existing site-plane
   space `Z2BulkOSHilbert β hβ` (without claiming strict positivity).
3. **Exact `β = 0` Kernel Collapse (`z2_beta_zero_kernel_collapse`):**
   At `β = 0`, `T_1` on `Z2BulkOSHilbert 0 le_rfl` is the exact rank-1 orthogonal projection onto
   `ℂ · Ω` (`∀ v, T_1 v = ⟪Ω, v⟫_ℂ • Ω`), annihilates the `t = 0` spatial plaquette fluctuation,
   and `Module.rank ℂ (Z2LinkMidOSHilbert 0 le_rfl) = 1`.
4. **Volume-Uniform Surviving State (`z2_beta_pos_surviving_state`, `∀ β > 0`):**
   For every `β > 0`, the centered `t = 0` spatial plaquette fluctuation `v ⊥ Ω` satisfies
   `0 < (1/4) * (Real.tanh β)^4 * (1 - ω_β(W_{p₀})^2)^2 ≤ (⟪v, T_1 v⟫_ℂ).re`, giving `T_1 v ≠ 0`,
   `2 ≤ Module.rank ℂ (LinearMap.range T_1)`, `2 ≤ Module.rank ℂ (LinearMap.ker T_1)ᗮ`,
   `2 ≤ Module.rank ℂ (Z2LinkMidOSHilbert β hβ.le)`, `v ∈ osHamiltonianDomain`, and
   `0 ≤ osStepEnergy v`.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

open scoped Real BigOperators InnerProductSpace
open Filter _root_.Topology
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. Link-Midpoint OS Hilbert Space, Contraction & `T_t ≥ 0` (`∀ β ≥ 0`) -/

section Z2LinkMidOS

/-- Exact link-midpoint reflection invariance of `z2BulkWilson β` (`∀ β ≥ 0`). -/
theorem z2BulkWilson_linkMid_reflect {β : ℝ} (hβ : 0 ≤ β) (J : ClosedChainZ2) :
    z2BulkWilson β (linkMidReflectChainZ2 J) = z2BulkWilson β J := by
  rw [linkMidReflectChainZ2_eq_translate_sitePlane, z2BulkWilson_translate _ _ hβ,
    z2BulkWilson_sitePlane_reflect hβ]

private lemma z2BulkState_linkMidReflect_mul (β : ℝ) (F G : Z2StrictPosTimeObs) :
    z2BulkState β (z2ObsLinkMidReflect (z2StrictPosToLocal F) * z2StrictPosToLocal G) =
      F.coeff.sum fun a x => G.coeff.sum fun b y =>
        starRingEnd ℂ x * y * (z2BulkWilson β (linkMidReflectChainZ2 a.1 + b.1) : ℂ) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, add_mul, map_add, ih₁, ih₂, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun _ _ => by simp [map_add, add_mul])]
  | single a x =>
    have hMapF : z2StrictPosToLocal (AddMonoidAlgebra.single a x) = AddMonoidAlgebra.single a.1 x := by
      simp [z2StrictPosToLocal]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ =>
      rw [map_add, mul_add, map_add, ih₁, ih₂, AddMonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
    | single b y =>
      have hMapG : z2StrictPosToLocal (AddMonoidAlgebra.single b y) = AddMonoidAlgebra.single b.1 y := by
        simp [z2StrictPosToLocal]
      rw [hMapF, hMapG, z2ObsLinkMidReflect, groupAlgAntiInvol_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp)]
      have hS : AddMonoidAlgebra.single (linkMidReflectChainZ2 a.1 + b.1) (starRingEnd ℂ x * y) =
          (starRingEnd ℂ x * y) • z2WilsonObs (linkMidReflectChainZ2 a.1 + b.1) := by
        rw [z2WilsonObs, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hS, map_smul, z2BulkState_wilson, smul_eq_mul]

/-- Link-midpoint (`t = 1/2`) OS kernel data for 4D pure `ℤ₂` Wilson LGT (`∀ β ≥ 0`). -/
def z2LinkMidOSKernelData (β : ℝ) (hβ : 0 ≤ β) : OSKernelData StrictPosTimeClosedChainZ2 where
  K a b := z2BulkWilson β (linkMidReflectChainZ2 a.1 + b.1)
  zero := 0
  shift k a := strictPosTimeShiftChainZ2 k a
  symm a b := by
    rw [← z2BulkWilson_linkMid_reflect hβ (linkMidReflectChainZ2 a.1 + b.1),
      map_add, linkMidReflectChainZ2_invol, add_comm]
  abs_le_one a b := by
    have hB := z2BulkWilson_bounds (linkMidReflectChainZ2 a.1 + b.1) hβ
    rw [abs_of_nonneg hB.1]; exact hB.2
  zero_zero := by
    have h0 : linkMidReflectChainZ2 (0 : StrictPosTimeClosedChainZ2).1 +
        (0 : StrictPosTimeClosedChainZ2).1 = 0 := by simp
    rw [h0]; exact z2BulkWilson_zero hβ
  shift_zero := strictPosTimeShiftChainZ2_zero
  shift_add := strictPosTimeShiftChainZ2_add
  shift_zero_elem t := map_zero (strictPosTimeShiftChainZ2 t)
  shift_symm t a b := by
    change z2BulkWilson β (linkMidReflectChainZ2 (translateChainZ2 (timeShiftVecZ4 (t : ℤ)) a.1) + b.1) =
      z2BulkWilson β (linkMidReflectChainZ2 a.1 + translateChainZ2 (timeShiftVecZ4 (t : ℤ)) b.1)
    rw [linkMidReflectChainZ2_translate_time,
      ← z2BulkWilson_translate (timeShiftVecZ4 (t : ℤ)) _ hβ, map_add, ← translateChainZ2_add]
    have hZ : timeShiftVecZ4 (t : ℤ) + timeShiftVecZ4 (-(t : ℤ)) = 0 := funext fun ρ => by
      by_cases hρ : ρ = 3 <;> simp [timeShiftVecZ4, hρ]
    rw [hZ, translateChainZ2_zero]
  os_pos f := by
    let F : Z2StrictPosTimeObs := f.sum fun a x => AddMonoidAlgebra.single a (x : ℂ)
    have hCoeffMap : ∀ g : StrictPosTimeClosedChainZ2 →₀ ℝ,
        (g.sum fun a x => AddMonoidAlgebra.single a (x : ℂ)).coeff = g.mapRange Complex.ofReal rfl := fun g => by
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp),
          AddMonoidAlgebra.coeff_add, ih₁, ih₂, Finsupp.mapRange_add (fun _ _ => by simp)]
      | single a x =>
        rw [Finsupp.sum_single_index (by simp), AddMonoidAlgebra.coeff_single, Finsupp.mapRange_single]
    have hFcoeff : F.coeff = f.mapRange Complex.ofReal rfl := hCoeffMap f
    have hRP := (z2BulkState_linkMid_reflection_positive hβ F).1
    rw [z2BulkState_linkMidReflect_mul, hFcoeff] at hRP
    have hEq : (f.mapRange Complex.ofReal rfl).sum (fun a x => (f.mapRange Complex.ofReal rfl).sum
        fun b y => starRingEnd ℂ x * y * (z2BulkWilson β (linkMidReflectChainZ2 a.1 + b.1) : ℂ)) =
        ((f.sum fun a x => f.sum fun b y => x * y * z2BulkWilson β (linkMidReflectChainZ2 a.1 + b.1) : ℝ) : ℂ) := by
      change (f.mapRange Complex.ofReal rfl).sum _ =
        ((∑ a ∈ f.support, ∑ b ∈ f.support,
          f a * f b * z2BulkWilson β (linkMidReflectChainZ2 a.1 + b.1) : ℝ) : ℂ)
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ => by simp),
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ => by simp),
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ => ?_; simp [Complex.conj_ofReal]
    rw [hEq, Complex.ofReal_re] at hRP; exact hRP

/-- **Link-Midpoint (`t = 1/2`) OS Hilbert Space `Z2LinkMidOSHilbert β hβ`** for 4D pure `ℤ₂`
Wilson LGT (`∀ β ≥ 0`), distinct from the site-plane (`t = 0`) space `Z2BulkOSHilbert β hβ`. -/
abbrev Z2LinkMidOSHilbert (β : ℝ) (hβ : 0 ≤ β) : Type := OSHilbertC (z2LinkMidOSKernelData β hβ)

/-- Canonical linear embedding `Z2StrictPosTimeObs →ₗ[ℂ] Z2LinkMidOSHilbert β hβ`. -/
def z2LinkMidOSEmbed (β : ℝ) (hβ : 0 ≤ β) : Z2StrictPosTimeObs →ₗ[ℂ] Z2LinkMidOSHilbert β hβ where
  toFun F := osEmbed (z2LinkMidOSKernelData β hβ) F.coeff
  map_add' F₁ F₂ := by rw [AddMonoidAlgebra.coeff_add, map_add]
  map_smul' c F := by simp [AddMonoidAlgebra.coeff_smul]

@[simp] theorem z2LinkMidOSEmbed_inner {β : ℝ} (hβ : 0 ≤ β) (F G : Z2StrictPosTimeObs) :
    ⟪z2LinkMidOSEmbed β hβ F, z2LinkMidOSEmbed β hβ G⟫_ℂ =
      z2BulkState β (z2ObsLinkMidReflect (z2StrictPosToLocal F) * z2StrictPosToLocal G) := by
  change ⟪osEmbed (z2LinkMidOSKernelData β hβ) F.coeff, osEmbed (z2LinkMidOSKernelData β hβ) G.coeff⟫_ℂ = _
  rw [osEmbed_inner, z2BulkState_linkMidReflect_mul]; rfl

/-- Unit vacuum vector `Ω_{1/2}` in `Z2LinkMidOSHilbert β hβ`. -/
def z2LinkMidOSVacuum (β : ℝ) (hβ : 0 ≤ β) : Z2LinkMidOSHilbert β hβ :=
  osVacuum (z2LinkMidOSKernelData β hβ)

theorem z2LinkMidOSVacuum_norm {β : ℝ} (hβ : 0 ≤ β) : ‖z2LinkMidOSVacuum β hβ‖ = 1 :=
  osVacuum_norm (z2LinkMidOSKernelData β hβ)

/-- Self-adjoint contractive transfer semigroup on `Z2LinkMidOSHilbert β hβ`. -/
def z2LinkMidOSTransfer (β : ℝ) (hβ : 0 ≤ β) (t : ℕ) :
    Z2LinkMidOSHilbert β hβ →L[ℂ] Z2LinkMidOSHilbert β hβ :=
  osTransferOp (z2LinkMidOSKernelData β hβ) t

/-- Exact intertwining bridge from `Z2BulkOSHilbert β hβ` (`t = 0`) to `Z2LinkMidOSHilbert β hβ` (`t = 1/2`). -/
def z2LinkMidBridge (β : ℝ) (hβ : 0 ≤ β) :
    OSLinkMidBridge (z2OSKernelData β hβ) (z2LinkMidOSKernelData β hβ) where
  step := z2PosToStrictPos
  step_zero := map_zero z2PosToStrictPos
  step_shift := z2PosToStrictPos_shift
  kernel_eq a b := by
    change z2BulkWilson β (linkMidReflectChainZ2 (translateChainZ2 (timeShiftVecZ4 1) a.1) +
      translateChainZ2 (timeShiftVecZ4 1) b.1) =
      z2BulkWilson β (sitePlaneReflectChainZ2 a.1 + translateChainZ2 (timeShiftVecZ4 1) b.1)
    rw [linkMidReflectChainZ2_translate_one]

/-- Canonical contraction `ι : Z2BulkOSHilbert β hβ →L[ℂ] Z2LinkMidOSHilbert β hβ`. -/
def z2LinkMidContraction (β : ℝ) (hβ : 0 ≤ β) :
    Z2BulkOSHilbert β hβ →L[ℂ] Z2LinkMidOSHilbert β hβ :=
  osLinkMidContraction (z2LinkMidBridge β hβ)

theorem z2LinkMidContraction_norm_sq {β : ℝ} (hβ : 0 ≤ β) (v : Z2BulkOSHilbert β hβ) :
    ‖z2LinkMidContraction β hβ v‖ ^ 2 = (⟪v, z2BulkOSTransfer β hβ 1 v⟫_ℂ).re :=
  osLinkMidContraction_norm_sq (z2LinkMidBridge β hβ) v

theorem z2LinkMidContraction_ker_eq {β : ℝ} (hβ : 0 ≤ β) :
    LinearMap.ker (z2LinkMidContraction β hβ).toLinearMap =
      LinearMap.ker (z2BulkOSTransfer β hβ 1).toLinearMap :=
  osLinkMidContraction_ker_eq (z2LinkMidBridge β hβ)

/-- **Single-Step Transfer Positivity on `Z2BulkOSHilbert β hβ` (`T_1 ≥ 0`, `∀ β ≥ 0`):**
The existing site-plane transfer operator `z2BulkOSTransfer β hβ 1` is positive semidefinite
(never strictly positive in general; at `β = 0` it collapses to rank 1). -/
theorem z2BulkOSTransfer_one_pos {β : ℝ} (hβ : 0 ≤ β) (v : Z2BulkOSHilbert β hβ) :
    0 ≤ (⟪v, z2BulkOSTransfer β hβ 1 v⟫_ℂ).re ∧ (⟪v, z2BulkOSTransfer β hβ 1 v⟫_ℂ).im = 0 :=
  osTransferOp_one_pos (z2LinkMidBridge β hβ) v

/-- **All-Time Transfer Positivity on `Z2BulkOSHilbert β hβ` (`T_t ≥ 0`, `∀ β ≥ 0`, `∀ t : ℕ`).** -/
theorem z2BulkOSTransfer_all_pos {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) (v : Z2BulkOSHilbert β hβ) :
    0 ≤ (⟪v, z2BulkOSTransfer β hβ t v⟫_ℂ).re ∧ (⟪v, z2BulkOSTransfer β hβ t v⟫_ℂ).im = 0 :=
  osTransferOp_all_pos (z2LinkMidBridge β hβ) t v

end Z2LinkMidOS

/-! ### 2. Exact `β = 0` Kernel Collapse & 1-Dimensional Link-Midpoint Space -/

section Z2BetaZero

/-- At `β = 0`, every nontrivial closed mod-2 Wilson loop has zero expectation. -/
theorem z2BulkWilson_beta_zero (J : ClosedChainZ2) :
    z2BulkWilson 0 J = if J = 0 then 1 else 0 := by
  by_cases hJ : J = 0
  · subst hJ; rw [if_pos rfl]; exact z2BulkWilson_zero le_rfl
  · rw [if_neg hJ]
    obtain ⟨e₀, he₀⟩ : ∃ e₀ : LinkZ4, J.1 e₀ ≠ 0 := by
      by_contra hAll; push Not at hAll
      exact hJ (Subtype.ext (Finsupp.ext hAll))
    have he₀1 : J.1 e₀ = 1 := (z2_cases (J.1 e₀)).resolve_left he₀
    have hLim := tendsto_z2ChainBoxExpect_centeredBox J le_rfl
    obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_chain J.1
    refine tendsto_nhds_unique hLim (tendsto_const_nhds.congr' ?_)
    filter_upwards [isExhaustionZ4_centeredBox.eventually_boxLe lo₀ L₀] with n hBox
    have hIn : ChainInBoxZ2 (centeredBox n).lo (centeredBox n).L J.1 :=
      chainInBoxZ2_mono hBox hIn₀
    have he₀In : LinkInBoxZ2 (centeredBox n).lo (centeredBox n).L e₀ :=
      hIn e₀ (Finsupp.mem_support_iff.mpr he₀)
    let vBox : Site4D (centeredBox n).L := fun ρ =>
      ⟨(e₀.2 ρ - (centeredBox n).lo ρ).toNat, by have := he₀In ρ; split_ifs at this <;> omega⟩
    let eBox : Link4D (centeredBox n).L := ⟨e₀.1, ⟨vBox, by
      have := he₀In e₀.1; dsimp only [vBox]; simp only [↓reduceIte] at this; omega⟩⟩
    have hEmb : shiftedEmbedLink4D (centeredBox n).lo eBox = e₀ := by
      refine Prod.ext rfl (funext fun ρ => ?_)
      have := he₀In ρ
      simp only [shiftedEmbedLink4D_apply, eBox, vBox, shiftSiteZ4, embedSite4D]; omega
    have hNonempty : restrictChainZ2 (centeredBox n).lo (centeredBox n).L J.1 ≠ ∅ := by
      intro hEmp
      have hMem : eBox ∈ restrictChainZ2 (centeredBox n).lo (centeredBox n).L J.1 := by
        simp [restrictChainZ2, hEmb, he₀1]
      rw [hEmp] at hMem; exact Finset.notMem_empty _ hMem
    have hW0 : ∀ U : Z2Config4D (centeredBox n).L, boltzmannWeight4D 0 U = 1 := fun U => by
      simp [boltzmannWeight4D]
    symm; unfold z2ChainBoxExpect
    rw [if_pos hIn, gksExpect_const_eq_sum]
    simp_rw [hW0, mul_one]
    rw [sum_spinProd_eq, if_neg hNonempty, zero_div]

private lemma z2_beta_zero_linkMid_kernel (a b : StrictPosTimeClosedChainZ2) :
    (z2LinkMidOSKernelData 0 le_rfl).K a b = if a = 0 ∧ b = 0 then 1 else 0 := by
  change z2BulkWilson 0 (linkMidReflectChainZ2 a.1 + b.1) = _
  rw [z2BulkWilson_beta_zero]
  have hIff : linkMidReflectChainZ2 a.1 + b.1 = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro hSum
      have hEq : linkMidReflectChainZ2 a.1 = b.1 := by
        have := congrArg (fun x : ClosedChainZ2 => x + b.1) hSum
        simpa [add_assoc, closedChainZ2_add_self] using this
      have ha0 : a = 0 := by
        apply Subtype.ext; apply Subtype.ext; ext e
        by_contra hne
        have he1 : a.1.1 e = 1 := (z2_cases (a.1.1 e)).resolve_left hne
        have hGe1 : 1 ≤ e.2 3 := a.2 e (Finsupp.mem_support_iff.mpr hne)
        let f := linkMidReflectLinkZ4 e
        have hfLe0 : f.2 3 ≤ 0 := by
          dsimp only [f, linkMidReflectLinkZ4]
          split_ifs with h3
          · simp only [Function.update_self]; omega
          · simp only [linkMidReflectSiteZ4_three]; omega
        have hfVal : (linkMidReflectChainZ2 a.1).1 f = 1 := by
          change linkMidReflectChainZ2Raw a.1.1 (linkMidReflectLinkZ4 e) = 1
          rw [linkMidReflectChainZ2Raw_apply, linkMidReflectLinkZ4_invol]; exact he1
        rw [hEq] at hfVal
        have hfGe1 : 1 ≤ f.2 3 := b.2 f (Finsupp.mem_support_iff.mpr (by rw [hfVal]; decide))
        omega
      subst ha0
      have hb0 : b = 0 := Subtype.ext (by simpa using hSum)
      exact ⟨rfl, hb0⟩
    · rintro ⟨rfl, rfl⟩; simp
  by_cases h : a = 0 ∧ b = 0
  · rw [if_pos (hIff.mpr h), if_pos h]
  · rw [if_neg (mt hIff.mp h), if_neg h]

/-- **Exact `β = 0` `ℤ₂` Kernel Collapse Theorem:**
At `β = 0` in 4D pure `ℤ₂`:
- `T_1 = z2BulkOSTransfer 0 le_rfl 1` on `Z2BulkOSHilbert 0 le_rfl` is the exact rank-1 orthogonal
  projection onto `ℂ · Ω` (`∀ v, T_1 v = ⟪Ω, v⟫_ℂ • Ω`, so `ker T_1 = (ℂ · Ω)⊥`);
- `T_1` annihilates the `t = 0` spatial plaquette fluctuation `osFluctuation _ refSpatialPlaqChainZ2`;
- every vector in `Z2LinkMidOSHilbert 0 le_rfl` is a scalar multiple of `Ω_{1/2}`, so
  `Module.rank ℂ (Z2LinkMidOSHilbert 0 le_rfl) = 1`. -/
theorem z2_beta_zero_kernel_collapse :
    let Ω₀ := z2BulkOSVacuum 0 le_rfl
    let T₁ := z2BulkOSTransfer 0 le_rfl 1
    let Ω₁ := z2LinkMidOSVacuum 0 le_rfl
    (∀ v : Z2BulkOSHilbert 0 le_rfl, T₁ v = ⟪Ω₀, v⟫_ℂ • Ω₀) ∧
    (∀ v : Z2BulkOSHilbert 0 le_rfl, T₁ v = 0 ↔ ⟪Ω₀, v⟫_ℂ = 0) ∧
    T₁ (osFluctuation (z2OSKernelData 0 le_rfl) refSpatialPlaqChainZ2) = 0 ∧
    (∀ v : Z2LinkMidOSHilbert 0 le_rfl, v = ⟪Ω₁, v⟫_ℂ • Ω₁) ∧
    Module.rank ℂ (Z2LinkMidOSHilbert 0 le_rfl) = 1 := by
  intro Ω₀ T₁ Ω₁
  have hLinkSpan : ∀ v : Z2LinkMidOSHilbert 0 le_rfl, v = ⟪Ω₁, v⟫_ℂ • Ω₁ := fun v => by
    have hCont : Continuous (fun a : Z2LinkMidOSHilbert 0 le_rfl => ⟪Ω₁, a⟫_ℂ • Ω₁) := by fun_prop
    refine UniformSpace.Completion.induction_on v (isClosed_eq continuous_id hCont) fun x => ?_
    rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
    change osEmbed (z2LinkMidOSKernelData 0 le_rfl) f =
      ⟪Ω₁, osEmbed (z2LinkMidOSKernelData 0 le_rfl) f⟫_ℂ • Ω₁
    have hInnerZero : ∀ g : StrictPosTimeClosedChainZ2 →₀ ℂ,
        osInner (z2LinkMidOSKernelData 0 le_rfl) g (Finsupp.single 0 1) = starRingEnd ℂ (g 0) := fun g => by
      unfold osInner
      have h1 : ∀ a x, (Finsupp.single (0 : StrictPosTimeClosedChainZ2) (1 : ℂ)).sum
          (fun b y => starRingEnd ℂ x * y * ((z2LinkMidOSKernelData 0 le_rfl).K a b : ℂ)) =
          if a = 0 then starRingEnd ℂ x else 0 := fun a x => by
        rw [Finsupp.sum_single_index (by simp), mul_one, z2_beta_zero_linkMid_kernel]
        by_cases ha : a = 0 <;> simp [ha]
      simp_rw [h1]
      change ∑ a ∈ g.support, (if a = 0 then starRingEnd ℂ (g a) else 0) = _
      by_cases h0 : (0 : StrictPosTimeClosedChainZ2) ∈ g.support
      · rw [Finset.sum_ite_eq' g.support 0 (fun a => starRingEnd ℂ (g a)), if_pos h0]
      · rw [Finset.sum_ite_eq' g.support 0 (fun a => starRingEnd ℂ (g a)), if_neg h0,
          Finsupp.notMem_support_iff.mp h0, map_zero]
    have hInnerAll : ∀ g h : StrictPosTimeClosedChainZ2 →₀ ℂ,
        osInner (z2LinkMidOSKernelData 0 le_rfl) g h = starRingEnd ℂ (g 0) * h 0 := fun g h => by
      unfold osInner
      have h1 : ∀ a x, h.sum (fun b y => starRingEnd ℂ x * y * ((z2LinkMidOSKernelData 0 le_rfl).K a b : ℂ)) =
          if a = 0 then starRingEnd ℂ x * h 0 else 0 := fun a x => by
        by_cases ha : a = 0
        · subst ha; rw [if_pos rfl]
          change ∑ b ∈ h.support, starRingEnd ℂ x * h b * ((z2LinkMidOSKernelData 0 le_rfl).K 0 b : ℂ) = _
          simp_rw [z2_beta_zero_linkMid_kernel, true_and]
          by_cases h0 : (0 : StrictPosTimeClosedChainZ2) ∈ h.support
          · rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun hn => absurd h0 hn)]; simp
          · rw [Finset.sum_eq_zero (fun b hb => by
              have hne : b ≠ 0 := fun hEq => h0 (hEq ▸ hb); simp [hne]),
              Finsupp.notMem_support_iff.mp h0, mul_zero]
        · rw [if_neg ha]
          exact Finset.sum_eq_zero fun b _ => by simp [z2_beta_zero_linkMid_kernel, ha]
      simp_rw [h1]
      change ∑ a ∈ g.support, (if a = 0 then starRingEnd ℂ (g a) * h 0 else 0) = _
      by_cases h0 : (0 : StrictPosTimeClosedChainZ2) ∈ g.support
      · rw [Finset.sum_ite_eq' g.support 0 (fun a => starRingEnd ℂ (g a) * h 0), if_pos h0]
      · rw [Finset.sum_ite_eq' g.support 0 (fun a => starRingEnd ℂ (g a) * h 0), if_neg h0,
          Finsupp.notMem_support_iff.mp h0, map_zero, zero_mul]
    have hCoeff : ⟪Ω₁, osEmbed (z2LinkMidOSKernelData 0 le_rfl) f⟫_ℂ = f 0 := by
      change ⟪osEmbed (z2LinkMidOSKernelData 0 le_rfl) (Finsupp.single 0 1),
        osEmbed (z2LinkMidOSKernelData 0 le_rfl) f⟫_ℂ = f 0
      rw [osEmbed_inner, hInnerAll]; simp
    rw [hCoeff]
    have hDiff0 : osEmbed (z2LinkMidOSKernelData 0 le_rfl) (f - f 0 • Finsupp.single 0 1) = 0 := by
      have hSq : ‖osEmbed (z2LinkMidOSKernelData 0 le_rfl) (f - f 0 • Finsupp.single 0 1)‖ ^ 2 = 0 := by
        rw [osEmbed_norm_sq, hInnerAll]; simp
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hSq)
    rw [map_sub, map_smul] at hDiff0
    exact sub_eq_zero.mp hDiff0
  have hProj : ∀ v : Z2BulkOSHilbert 0 le_rfl, T₁ v = ⟪Ω₀, v⟫_ℂ • Ω₀ := fun v => by
    refine ext_inner_left ℂ fun u => ?_
    change ⟪u, osTransferOp (z2OSKernelData 0 le_rfl) 1 v⟫_ℂ = ⟪u, ⟪Ω₀, v⟫_ℂ • Ω₀⟫_ℂ
    rw [← osLinkMidContraction_inner (z2LinkMidBridge 0 le_rfl) u v]
    change ⟪z2LinkMidContraction 0 le_rfl u, z2LinkMidContraction 0 le_rfl v⟫_ℂ = _
    rw [hLinkSpan (z2LinkMidContraction 0 le_rfl v), inner_smul_right]
    dsimp only [Ω₁, z2LinkMidOSVacuum]
    rw [← osLinkMidContraction_vacuum (z2LinkMidBridge 0 le_rfl)]
    change ⟪osLinkMidContraction (z2LinkMidBridge 0 le_rfl) (osVacuum (z2OSKernelData 0 le_rfl)),
        osLinkMidContraction (z2LinkMidBridge 0 le_rfl) v⟫_ℂ *
      ⟪osLinkMidContraction (z2LinkMidBridge 0 le_rfl) u,
        osLinkMidContraction (z2LinkMidBridge 0 le_rfl) (osVacuum (z2OSKernelData 0 le_rfl))⟫_ℂ = _
    rw [osLinkMidContraction_inner, osLinkMidContraction_inner,
      osTransferOp_vacuum, ← osTransferOp_inner_left, osTransferOp_vacuum, inner_smul_right]; rfl
  have hKer : ∀ v : Z2BulkOSHilbert 0 le_rfl, T₁ v = 0 ↔ ⟪Ω₀, v⟫_ℂ = 0 := fun v => by
    rw [hProj v, smul_eq_zero]; dsimp only [Ω₀]; exact or_iff_left (osVacuum_ne_zero _)
  have hPlaq0 : T₁ (osFluctuation (z2OSKernelData 0 le_rfl) refSpatialPlaqChainZ2) = 0 :=
    (hKer _).mpr (z2BulkOSHilbert_nontrivial le_rfl).1
  have hRank1 : Module.rank ℂ (Z2LinkMidOSHilbert 0 le_rfl) = 1 := by
    let e : ℂ ≃ₗ[ℂ] Z2LinkMidOSHilbert 0 le_rfl :=
      { toFun := fun c => c • Ω₁
        invFun := fun v => ⟪Ω₁, v⟫_ℂ
        map_add' := fun c₁ c₂ => add_smul c₁ c₂ Ω₁
        map_smul' := fun c₁ c₂ => by simp [smul_smul]
        left_inv := fun c => by
          dsimp only; rw [inner_smul_right, inner_self_eq_norm_sq_to_K, z2LinkMidOSVacuum_norm]; simp
        right_inv := fun v => (hLinkSpan v).symm }
    rw [← e.rank_eq, Module.rank_self]
  exact ⟨hProj, hKer, hPlaq0, hLinkSpan, hRank1⟩

end Z2BetaZero

/-! ### 3. Volume-Uniform Surviving State & `dim ≥ 2` (`∀ β > 0`) -/

section Z2BetaPos

/-- **Volume-Uniform Surviving-State Theorem for 4D Pure `ℤ₂` (`∀ β > 0`):**
For EVERY `β > 0`, the centered `t = 0` spatial plaquette fluctuation
`v = osFluctuation (z2OSKernelData β hβ.le) refSpatialPlaqChainZ2` (`v ⊥ Ω`) satisfies the
volume-uniform strictly positive one-step lower bound
`0 < (1/4) * (Real.tanh β)^4 * (1 - ω_β(W_{p₀})^2)^2 ≤ (⟪v, T_1 v⟫_ℂ).re`,
establishing `T_1 v ≠ 0`, `dim(ran T_1) ≥ 2`, `dim((ker T_1)⊥) ≥ 2`,
`dim(Z2LinkMidOSHilbert β hβ.le) ≥ 2`, `v ∈ osHamiltonianDomain`, and `0 ≤ osStepEnergy v`. -/
theorem z2_beta_pos_surviving_state {β : ℝ} (hβ : 0 < β) :
    let D₀ := z2OSKernelData β hβ.le
    let Ω₀ := z2BulkOSVacuum β hβ.le
    let T₁ := z2BulkOSTransfer β hβ.le 1
    let v := osFluctuation D₀ refSpatialPlaqChainZ2
    let c := z2BulkWilson β refSpatialPlaqChainZ2.1
    let lb := (1 / 4 : ℝ) * (Real.tanh β) ^ 4 * (1 - c ^ 2) ^ 2
    ⟪Ω₀, v⟫_ℂ = 0 ∧ 0 < lb ∧ lb ≤ (⟪v, T₁ v⟫_ℂ).re ∧
      T₁ v ≠ 0 ∧ 0 < ‖T₁ v‖ ∧ ⟪Ω₀, T₁ v⟫_ℂ = 0 ∧
      LinearIndependent ℂ ![Ω₀, T₁ v] ∧
      (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.range T₁.toLinearMap) ∧
      (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.ker T₁.toLinearMap)ᗮ ∧
      (2 : Cardinal) ≤ Module.rank ℂ (Z2LinkMidOSHilbert β hβ.le) ∧
      v ∈ osHamiltonianDomain (D₀ := D₀) ∧
      0 ≤ osStepEnergy (D₀ := D₀) v := by
  intro D₀ Ω₀ T₁ v c lb
  have hOrth : ⟪Ω₀, v⟫_ℂ = 0 := (z2BulkOSHilbert_nontrivial hβ.le).1
  have hcB := z2BulkWilson_bounds refSpatialPlaqChainZ2.1 hβ.le
  have hcLt : c < 1 := z2BulkWilson_refPlaq_lt_one hβ.le
  have hTanhPos : 0 < Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    have hExp : Real.exp (-β) < Real.exp β := Real.exp_lt_exp.mpr (by linarith)
    exact div_pos (by linarith) (Real.cosh_pos β)
  have hLbPos : 0 < lb := by
    have h1mc : 0 < 1 - c ^ 2 := by nlinarith
    exact mul_pos (mul_pos (by norm_num) (pow_pos hTanhPos 4)) (pow_pos h1mc 2)
  let F₀ : Z2PosTimeObs :=
    AddMonoidAlgebra.single refSpatialPlaqChainZ2 1 - (c : ℂ) • (1 : Z2PosTimeObs)
  have hvEq : v = z2BulkOSEmbed β hβ.le F₀ := by
    have hK0 : D₀.K D₀.zero refSpatialPlaqChainZ2 = c := by
      change z2BulkWilson β (sitePlaneReflectChainZ2 0 + refSpatialPlaqChainZ2.1) = c
      simp [c]
    change osEmbed D₀ (Finsupp.single refSpatialPlaqChainZ2 1 - (D₀.K D₀.zero refSpatialPlaqChainZ2 : ℂ) • Finsupp.single D₀.zero 1) =
      osEmbed D₀ F₀.coeff
    rw [hK0]; rfl
  have hInnerEq : ⟪v, T₁ v⟫_ℂ =
      z2BulkState β (z2ObsSitePlaneReflect (z2PosToLocal F₀) * z2PosToLocal (z2PosTimeShift 1 F₀)) := by
    rw [hvEq, z2BulkOSTransfer_embed, z2BulkOSEmbed_inner]
  have hLbLe : lb ≤ (⟪v, T₁ v⟫_ℂ).re := by
    rw [hInnerEq]; exact z2_linkMid_surviving_lower_bound hβ
  have hPos : 0 < (⟪v, T₁ v⟫_ℂ).re := lt_of_lt_of_le hLbPos hLbLe
  have hSurv := osTransfer_surviving_dim_ge_two (z2LinkMidBridge β hβ.le) hOrth hPos
  have hDom : v ∈ osHamiltonianDomain (D₀ := D₀) := hSurv.1
  have hE := (osStepEnergy_properties (z2LinkMidBridge β hβ.le) hDom).2.2.1
  exact ⟨hOrth, hLbPos, hLbLe, hSurv.1, hSurv.2.1, hSurv.2.2.1, hSurv.2.2.2.1,
    hSurv.2.2.2.2.1, hSurv.2.2.2.2.2.1, hSurv.2.2.2.2.2.2.2.2.2, hDom, hE⟩

end Z2BetaPos

end
end SymmetryPhysics.LatticeGauge.LatticeTimeEvolution
