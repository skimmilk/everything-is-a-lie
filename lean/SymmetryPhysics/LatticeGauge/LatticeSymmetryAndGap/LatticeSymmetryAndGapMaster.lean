/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.Z2ConnectedDecayAndGap
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.U1VillainConnectedDecayAndGap

/-!
# Master Theorem: 3D Spatial Translation Unitaries & Small-`β` Spectral Mass Gap for 4D `ℤ₂` Wilson & `U(1)` Villain LGT

Packages the complete spatial-symmetry and strong-coupling spectral-gap theory on the existing
infinite-volume OS Hilbert spaces `Z2BulkOSHilbert`, `Z2LinkMidOSHilbert`, `U1BulkOSHilbert`, and
`U1LinkMidOSHilbert`:

1. **Part 1 — Commuting 3D Spatial Translation Unitary Group** (`∀ β ≥ 0` for `ℤ₂`, `∀ β > 0` for
   `U(1)` Villain): unitary operators `U_a` (`a : Fin 3 → ℤ`) on both site-plane (`t = 0`) and
   link-midpoint (`t = 1/2`) OS Hilbert spaces obeying the exact group law (`U_0 = 1`,
   `U_{a + b} = U_a ∘ U_b`, `(U_a)⁻¹ = U_{-a}`), vacuum invariance (`U_a Ω = Ω`), exact
   commutation with Euclidean time transfer (`U_a ∘ T_t = T_t ∘ U_a`), and exact intertwining with
   the link-midpoint contraction (`U_a^{1/2} ∘ ι = ι ∘ U_a`).
2. **Part 2 — Small-`β` Spectral Mass Gap, Double Vacuum Uniqueness & Cluster Decomposition on
   the WHOLE Closed-Loop OS Hilbert Spaces** (`Z2GapWindow β` for `ℤ₂`, `U1VillainGapWindow β` for
   `U(1)` Villain):
   - Arbitrary-closed-loop connected exponential decay (`ClosedChainZ2` / `ClosedCurrentZ4`) at
     uniform rate `m = 1 > 0` independent of loop shape and box volume;
   - Prefactor-free spectral mass gap `‖T_t v‖ ≤ e^{-t} ‖v‖` for EVERY `v ⊥ Ω` on both site-plane
     and link-midpoint OS spaces, plus `1 ≤ osStepEnergy v` for every `v ∈ osHamiltonianDomain`
     orthogonal to `Ω`;
   - Double vacuum uniqueness: `T_1 v = v ↔ v ∈ Submodule.span ℂ {Ω}` and
     `(∀ a : Fin 3 → ℤ, U_a v = v) ↔ v ∈ Submodule.span ℂ {Ω}` (uniqueness of invariant vectors in
     the free-BC OS Hilbert space, not uniqueness of the infinite-volume Gibbs state);
   - Complete eigenvalue dichotomy for `T_1`, prefactor-free exponential temporal clustering, and
     cocompact 3D spatial clustering.
3. **Non-Vacuous Concrete Witnesses (`z2_gap_nonvacuous_witness`, `u1_villain_gap_nonvacuous_witness`):**
   Explicit rational couplings `β_{Z2} = 1 / 2 ^ 34` and `β_{U1} = 1 / 100` inside each gap window,
   explicit non-planar 3D 6-link and 4D 8-link closed loops, and verification on spatial plaquette
   fluctuations showing BOTH `T_1 v ≠ 0` (strict survival) AND `‖T_t v‖ ≤ e^{-t} ‖v‖` AND
   `1 ≤ osStepEnergy v`.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap

open scoped Real BigOperators InnerProductSpace
open Filter _root_.Topology
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

noncomputable section

/-! ### 1. Explicit Non-Planar 3D (6-Link) & 4D (8-Link) Closed Loops in `t ≥ 0` -/

section NonPlanarLoops

private def plaq01Z4 : PlaqZ4 := (⟨(0, 1), by decide⟩, 0)
private def plaq12Z4 : PlaqZ4 := (⟨(1, 2), by decide⟩, 0)
private def plaq23Z4 : PlaqZ4 := (⟨(2, 3), by decide⟩, 0)

private lemma plaqChainZ2_posTime (p : PlaqZ4) (hp : 0 ≤ p.2 3) :
    ∀ e ∈ (plaqChainZ2 p).1.support, (0 : ℤ) ≤ e.2 3 := by
  intro e he
  have hne : plaqChainZ2Raw p e ≠ 0 := Finsupp.mem_support_iff.mp he
  rw [plaqChainZ2Raw_apply] at hne
  have hMem : e ∈ plaqEdgesZ4 p := by by_contra hNot; simp [hNot] at hne
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩
  simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at hMem
  rcases hMem with rfl | rfl | rfl | rfl
  · exact hp
  · dsimp only at hp ⊢
    by_cases h : (3 : Fin 4) = μ
    · subst h; simp [stepZ4]; omega
    · simp [stepZ4, h]; exact hp
  · dsimp only at hp ⊢
    by_cases h : (3 : Fin 4) = ν
    · subst h; simp [stepZ4]; omega
    · simp [stepZ4, h]; exact hp
  · exact hp

private lemma plaqCurrentZ4_posTime (p : PlaqZ4) (hp : 0 ≤ p.2 3) :
    ∀ e ∈ (plaqCurrentZ4 p).1.support, (0 : ℤ) ≤ e.2 3 := by
  intro e he
  have hne : plaqCurrentRaw p e ≠ 0 := Finsupp.mem_support_iff.mp he
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩
  unfold plaqCurrentRaw at hne
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply] at hne
  by_cases h1 : (μ, v) = e
  · rw [← h1]; exact hp
  · by_cases h2 : (ν, stepZ4 v μ) = e
    · rw [← h2]; dsimp only at hp ⊢
      by_cases h : (3 : Fin 4) = μ
      · subst h; simp [stepZ4]; omega
      · simp [stepZ4, h]; exact hp
    · by_cases h3 : (μ, stepZ4 v ν) = e
      · rw [← h3]; dsimp only at hp ⊢
        by_cases h : (3 : Fin 4) = ν
        · subst h; simp [stepZ4]; omega
        · simp [stepZ4, h]; exact hp
      · by_cases h4 : (ν, v) = e
        · rw [← h4]; exact hp
        · simp [h1, h2, h3, h4] at hne

/-- Explicit non-planar 3D closed mod-2 1-chain (`(0,1) + (1,2)` plaquettes at `0`, 6 links in `t = 0`). -/
def nonPlanar3DChainZ2 : PosTimeClosedChainZ2 :=
  ⟨plaqChainZ2 plaq01Z4, plaqChainZ2_posTime plaq01Z4 le_rfl⟩ +
    ⟨plaqChainZ2 plaq12Z4, plaqChainZ2_posTime plaq12Z4 le_rfl⟩

/-- Explicit non-planar 4D closed mod-2 1-chain (`(0,1) + (1,2) + (2,3)` plaquettes at `0`, 8 links in `t ≥ 0`). -/
def nonPlanar4DChainZ2 : PosTimeClosedChainZ2 :=
  nonPlanar3DChainZ2 + ⟨plaqChainZ2 plaq23Z4, plaqChainZ2_posTime plaq23Z4 le_rfl⟩

/-- Explicit non-planar 3D closed integer 1-current (`(0,1) + (1,2)` plaquettes at `0`, 6 links in `t = 0`). -/
def nonPlanar3DCurrentZ4 : PosTimeClosedCurrentZ4 :=
  ⟨plaqCurrentZ4 plaq01Z4, plaqCurrentZ4_posTime plaq01Z4 le_rfl⟩ +
    ⟨plaqCurrentZ4 plaq12Z4, plaqCurrentZ4_posTime plaq12Z4 le_rfl⟩

/-- Explicit non-planar 4D closed integer 1-current (`(0,1) + (1,2) + (2,3)` plaquettes at `0`, 8 links in `t ≥ 0`). -/
def nonPlanar4DCurrentZ4 : PosTimeClosedCurrentZ4 :=
  nonPlanar3DCurrentZ4 + ⟨plaqCurrentZ4 plaq23Z4, plaqCurrentZ4_posTime plaq23Z4 le_rfl⟩

lemma nonPlanar3DChainZ2_ne_zero : nonPlanar3DChainZ2 ≠ 0 := by
  intro h
  have h0 : nonPlanar3DChainZ2.1.1 (0, 0) = 0 := by rw [h]; rfl
  change plaqChainZ2Raw plaq01Z4 (0, 0) + plaqChainZ2Raw plaq12Z4 (0, 0) = 0 at h0
  rw [plaqChainZ2Raw_apply, plaqChainZ2Raw_apply] at h0
  have hIn : ((0 : Fin 4), (0 : SiteZ4)) ∈ plaqEdgesZ4 plaq01Z4 := Finset.mem_insert_self _ _
  have hOut : ((0 : Fin 4), (0 : SiteZ4)) ∉ plaqEdgesZ4 plaq12Z4 := by
    simp [plaqEdgesZ4, plaq12Z4]
  rw [if_pos hIn, if_neg hOut, add_zero] at h0
  exact absurd h0 (by decide)

lemma nonPlanar4DChainZ2_ne_zero : nonPlanar4DChainZ2 ≠ 0 := by
  intro h
  have h0 : nonPlanar4DChainZ2.1.1 (3, stepZ4 0 2) = 0 := by rw [h]; rfl
  change plaqChainZ2Raw plaq01Z4 (3, stepZ4 0 2) + plaqChainZ2Raw plaq12Z4 (3, stepZ4 0 2) +
    plaqChainZ2Raw plaq23Z4 (3, stepZ4 0 2) = 0 at h0
  rw [plaqChainZ2Raw_apply, plaqChainZ2Raw_apply, plaqChainZ2Raw_apply] at h0
  have hOut1 : ((3 : Fin 4), stepZ4 0 2) ∉ plaqEdgesZ4 plaq01Z4 := by simp [plaqEdgesZ4, plaq01Z4]
  have hOut2 : ((3 : Fin 4), stepZ4 0 2) ∉ plaqEdgesZ4 plaq12Z4 := by simp [plaqEdgesZ4, plaq12Z4]
  have hIn3 : ((3 : Fin 4), stepZ4 0 2) ∈ plaqEdgesZ4 plaq23Z4 := by simp [plaqEdgesZ4, plaq23Z4]
  rw [if_neg hOut1, if_neg hOut2, if_pos hIn3, zero_add, zero_add] at h0
  exact absurd h0 (by decide)

lemma nonPlanar3DCurrentZ4_ne_zero : nonPlanar3DCurrentZ4 ≠ 0 := by
  intro h
  have h0 : nonPlanar3DCurrentZ4.1.1 (0, 0) = 0 := by rw [h]; rfl
  change plaqCurrentRaw plaq01Z4 (0, 0) + plaqCurrentRaw plaq12Z4 (0, 0) = 0 at h0
  have h1 : plaqCurrentRaw plaq01Z4 (0, 0) = 1 := by
    unfold plaqCurrentRaw plaq01Z4
    simp [(stepZ4_ne_self (0 : SiteZ4) 1).symm]
  have h2 : plaqCurrentRaw plaq12Z4 (0, 0) = 0 := by
    unfold plaqCurrentRaw plaq12Z4; simp
  rw [h1, h2] at h0; omega

lemma nonPlanar4DCurrentZ4_ne_zero : nonPlanar4DCurrentZ4 ≠ 0 := by
  intro h
  have h0 : nonPlanar4DCurrentZ4.1.1 (3, stepZ4 0 2) = 0 := by rw [h]; rfl
  change plaqCurrentRaw plaq01Z4 (3, stepZ4 0 2) + plaqCurrentRaw plaq12Z4 (3, stepZ4 0 2) +
    plaqCurrentRaw plaq23Z4 (3, stepZ4 0 2) = 0 at h0
  have h1 : plaqCurrentRaw plaq01Z4 (3, stepZ4 0 2) = 0 := by
    unfold plaqCurrentRaw plaq01Z4; simp
  have h2 : plaqCurrentRaw plaq12Z4 (3, stepZ4 0 2) = 0 := by
    unfold plaqCurrentRaw plaq12Z4; simp
  have h3 : plaqCurrentRaw plaq23Z4 (3, stepZ4 0 2) = 1 := by
    unfold plaqCurrentRaw plaq23Z4
    simp [(stepZ4_ne_self (0 : SiteZ4) 2).symm]
  rw [h1, h2, h3] at h0; omega

private lemma osFluctuation_orth {ι : Type*} (D : OSKernelData ι) (a : ι) :
    ⟪osVacuum D, osFluctuation D a⟫_ℂ = 0 := by
  unfold osFluctuation
  rw [map_sub, map_smul, inner_sub_right, inner_smul_right,
    inner_osVacuum_osEmbed, inner_osVacuum_osEmbed]
  simp [Finsupp.sum_single_index, D.zero_zero]

end NonPlanarLoops

/-! ### 2. Concrete Non-Vacuous Witnesses (`β_{Z2} = 1 / 2 ^ 34`, `β_{U1} = 1 / 100`) -/

/-- **Non-Vacuous Strong-Coupling Mass-Gap Witness for 4D Pure `ℤ₂` at `β = 1 / 2 ^ 34`:**
Verifies `Z2GapWindow (1 / 2 ^ 34)`, shows the spatial plaquette fluctuation `v ⊥ Ω` BOTH
survives one time step (`T_1 v ≠ 0`) AND obeys the prefactor-free gap `‖T_t v‖ ≤ e^{-t} ‖v‖`
and `1 ≤ osStepEnergy v`, and exhibits the gap on explicit non-planar 3D (6-link) and 4D (8-link)
closed loops. -/
theorem z2_gap_nonvacuous_witness :
    let β : ℝ := 1 / (2 : ℝ) ^ 34
    have hW : Z2GapWindow β := z2GapWindow_witness
    let D₀ := z2OSKernelData β hW.1.le
    let Ω := z2BulkOSVacuum β hW.1.le
    let T := z2BulkOSTransfer β hW.1.le
    let vPlaq := osFluctuation D₀ refSpatialPlaqChainZ2
    let v3D := osFluctuation D₀ nonPlanar3DChainZ2
    let v4D := osFluctuation D₀ nonPlanar4DChainZ2
    Z2GapWindow β ∧
      ⟪Ω, vPlaq⟫_ℂ = 0 ∧ T 1 vPlaq ≠ 0 ∧
      (∀ t : ℕ, ‖T t vPlaq‖ ≤ Real.exp (-(t : ℝ)) * ‖vPlaq‖) ∧
      vPlaq ∈ osHamiltonianDomain (D₀ := D₀) ∧
      1 ≤ osStepEnergy (D₀ := D₀) vPlaq ∧
      nonPlanar3DChainZ2 ≠ 0 ∧ ⟪Ω, v3D⟫_ℂ = 0 ∧
      (∀ t : ℕ, ‖T t v3D‖ ≤ Real.exp (-(t : ℝ)) * ‖v3D‖) ∧
      nonPlanar4DChainZ2 ≠ 0 ∧ ⟪Ω, v4D⟫_ℂ = 0 ∧
      (∀ t : ℕ, ‖T t v4D‖ ≤ Real.exp (-(t : ℝ)) * ‖v4D‖) := by
  intro β hW D₀ Ω T vPlaq v3D v4D
  have hSurv := z2_beta_pos_surviving_state hW.1
  have hOrthPlaq : ⟪Ω, vPlaq⟫_ℂ = 0 := hSurv.1
  have hOrth3D : ⟪Ω, v3D⟫_ℂ = 0 := osFluctuation_orth D₀ nonPlanar3DChainZ2
  have hOrth4D : ⟪Ω, v4D⟫_ℂ = 0 := osFluctuation_orth D₀ nonPlanar4DChainZ2
  exact ⟨hW, hOrthPlaq, hSurv.2.2.2.1,
    fun t => z2BulkOSTransfer_gap_on_orth_vacuum hW hOrthPlaq t,
    hSurv.2.2.2.2.2.2.2.2.2.2.1,
    z2BulkOSStepEnergy_ge_one hW hOrthPlaq hSurv.2.2.2.2.2.2.2.2.2.2.1,
    nonPlanar3DChainZ2_ne_zero, hOrth3D,
    fun t => z2BulkOSTransfer_gap_on_orth_vacuum hW hOrth3D t,
    nonPlanar4DChainZ2_ne_zero, hOrth4D,
    fun t => z2BulkOSTransfer_gap_on_orth_vacuum hW hOrth4D t⟩

/-- **Non-Vacuous Strong-Coupling Mass-Gap Witness for 4D Compact `U(1)` Villain at `β = 1 / 100`:**
Verifies `U1VillainGapWindow (1 / 100)`, shows the spatial plaquette fluctuation `v ⊥ Ω` BOTH
survives one time step (`T_1 v ≠ 0`) AND obeys the prefactor-free gap `‖T_t v‖ ≤ e^{-t} ‖v‖`
and `1 ≤ osStepEnergy v`, and exhibits the gap on explicit non-planar 3D (6-link) and 4D (8-link)
closed loops. -/
theorem u1_villain_gap_nonvacuous_witness :
    let β : ℝ := 1 / 100
    have hW : U1VillainGapWindow β := u1VillainGapWindow_witness
    let D₀ := u1OSKernelData β hW.1
    let Ω := u1BulkOSVacuum β hW.1
    let T := u1BulkOSTransfer β hW.1
    let vPlaq := osFluctuation D₀ refSpatialPlaqCurrentZ4
    let v3D := osFluctuation D₀ nonPlanar3DCurrentZ4
    let v4D := osFluctuation D₀ nonPlanar4DCurrentZ4
    U1VillainGapWindow β ∧
      ⟪Ω, vPlaq⟫_ℂ = 0 ∧ T 1 vPlaq ≠ 0 ∧
      (∀ t : ℕ, ‖T t vPlaq‖ ≤ Real.exp (-(t : ℝ)) * ‖vPlaq‖) ∧
      vPlaq ∈ osHamiltonianDomain (D₀ := D₀) ∧
      1 ≤ osStepEnergy (D₀ := D₀) vPlaq ∧
      nonPlanar3DCurrentZ4 ≠ 0 ∧ ⟪Ω, v3D⟫_ℂ = 0 ∧
      (∀ t : ℕ, ‖T t v3D‖ ≤ Real.exp (-(t : ℝ)) * ‖v3D‖) ∧
      nonPlanar4DCurrentZ4 ≠ 0 ∧ ⟪Ω, v4D⟫_ℂ = 0 ∧
      (∀ t : ℕ, ‖T t v4D‖ ≤ Real.exp (-(t : ℝ)) * ‖v4D‖) := by
  intro β hW D₀ Ω T vPlaq v3D v4D
  have hSurv := u1_beta_pos_surviving_state hW.1
  have hOrthPlaq : ⟪Ω, vPlaq⟫_ℂ = 0 := hSurv.1
  have hOrth3D : ⟪Ω, v3D⟫_ℂ = 0 := osFluctuation_orth D₀ nonPlanar3DCurrentZ4
  have hOrth4D : ⟪Ω, v4D⟫_ℂ = 0 := osFluctuation_orth D₀ nonPlanar4DCurrentZ4
  exact ⟨hW, hOrthPlaq, hSurv.2.2.2.1,
    fun t => u1BulkOSTransfer_gap_on_orth_vacuum hW hOrthPlaq t,
    hSurv.2.2.2.2.2.2.2.2.2.2.1,
    u1BulkOSStepEnergy_ge_one hW hOrthPlaq hSurv.2.2.2.2.2.2.2.2.2.2.1,
    nonPlanar3DCurrentZ4_ne_zero, hOrth3D,
    fun t => u1BulkOSTransfer_gap_on_orth_vacuum hW hOrth3D t,
    nonPlanar4DCurrentZ4_ne_zero, hOrth4D,
    fun t => u1BulkOSTransfer_gap_on_orth_vacuum hW hOrth4D t⟩

/-! ### 3. Master Theorems for 4D Pure `ℤ₂` Wilson & 4D Compact `U(1)` Villain LGT -/

/-- **4D Pure `ℤ₂` Wilson LGT — 3D Spatial Translation Unitaries (`∀ β ≥ 0`) & Small-`β` Spectral
Mass Gap, Double Vacuum Uniqueness, and Cluster Decomposition (`Z2GapWindow β`).** -/
theorem z2_d4_symmetry_and_gap_master :
    (∀ (β : ℝ) (hβ : 0 ≤ β),
      (∀ v, z2BulkOSSpatialShift β hβ 0 v = v) ∧
      (∀ a b v, z2BulkOSSpatialShift β hβ (a + b) v =
        z2BulkOSSpatialShift β hβ a (z2BulkOSSpatialShift β hβ b v)) ∧
      (∀ a, z2BulkOSSpatialShift β hβ a (z2BulkOSVacuum β hβ) = z2BulkOSVacuum β hβ) ∧
      (∀ a t v, z2BulkOSSpatialShift β hβ a (z2BulkOSTransfer β hβ t v) =
        z2BulkOSTransfer β hβ t (z2BulkOSSpatialShift β hβ a v)) ∧
      (∀ a t v, z2LinkMidOSSpatialShift β hβ a (z2LinkMidOSTransfer β hβ t v) =
        z2LinkMidOSTransfer β hβ t (z2LinkMidOSSpatialShift β hβ a v)) ∧
      (∀ a v, z2LinkMidOSSpatialShift β hβ a (z2LinkMidContraction β hβ v) =
        z2LinkMidContraction β hβ (z2BulkOSSpatialShift β hβ a v))) ∧
    (∀ (β : ℝ) (hW : Z2GapWindow β),
      (∀ J₁ J₂ : ClosedChainZ2,
        |z2BulkWilson β (J₁ + J₂) - z2BulkWilson β J₁ * z2BulkWilson β J₂| ≤
          multiPlaqGapPrefactor J₁.1.support.card J₂.1.support.card *
            Real.exp (-(linkSetDistZ4 J₁.1.support J₂.1.support : ℝ))) ∧
      (∀ (v : Z2BulkOSHilbert β hW.1.le), ⟪z2BulkOSVacuum β hW.1.le, v⟫_ℂ = 0 →
        ∀ t : ℕ, ‖z2BulkOSTransfer β hW.1.le t v‖ ≤ Real.exp (-(t : ℝ)) * ‖v‖) ∧
      (∀ (v : Z2BulkOSHilbert β hW.1.le), ⟪z2BulkOSVacuum β hW.1.le, v⟫_ℂ = 0 →
        v ∈ osHamiltonianDomain (D₀ := z2OSKernelData β hW.1.le) →
        1 ≤ osStepEnergy (D₀ := z2OSKernelData β hW.1.le) v) ∧
      (∀ (v : Z2LinkMidOSHilbert β hW.1.le), ⟪z2LinkMidOSVacuum β hW.1.le, v⟫_ℂ = 0 →
        ∀ t : ℕ, ‖z2LinkMidOSTransfer β hW.1.le t v‖ ≤ Real.exp (-(t : ℝ)) * ‖v‖) ∧
      (∀ v : Z2BulkOSHilbert β hW.1.le,
        z2BulkOSTransfer β hW.1.le 1 v = v ↔ v ∈ Submodule.span ℂ {z2BulkOSVacuum β hW.1.le}) ∧
      (∀ v : Z2BulkOSHilbert β hW.1.le,
        (∀ a : Fin 3 → ℤ, z2BulkOSSpatialShift β hW.1.le a v = v) ↔
          v ∈ Submodule.span ℂ {z2BulkOSVacuum β hW.1.le}) ∧
      (∀ (u v : Z2BulkOSHilbert β hW.1.le) (t : ℕ),
        ‖⟪u, z2BulkOSTransfer β hW.1.le t v⟫_ℂ -
            ⟪u, z2BulkOSVacuum β hW.1.le⟫_ℂ * ⟪z2BulkOSVacuum β hW.1.le, v⟫_ℂ‖ ≤
          Real.exp (-(t : ℝ)) * ‖u‖ * ‖v‖) ∧
      (∀ u v : Z2BulkOSHilbert β hW.1.le,
        Tendsto (fun a : Fin 3 → ℤ => ⟪u, z2BulkOSSpatialShift β hW.1.le a v⟫_ℂ)
          (cocompact (Fin 3 → ℤ))
          (nhds (⟪u, z2BulkOSVacuum β hW.1.le⟫_ℂ * ⟪z2BulkOSVacuum β hW.1.le, v⟫_ℂ)))) := by
  refine ⟨fun β hβ => ⟨fun v => by rw [z2BulkOSSpatialShift_zero hβ]; rfl,
      z2BulkOSSpatialShift_add hβ,
      z2BulkOSSpatialShift_vacuum hβ, z2BulkOSSpatialShift_comm_transfer hβ,
      z2LinkMidOSSpatialShift_comm_transfer hβ, z2LinkMidContraction_comm_spatialShift hβ⟩,
    fun β hW => ⟨z2BulkWilson_conn_exp_decay hW,
      fun v hOrth t => z2BulkOSTransfer_gap_on_orth_vacuum hW hOrth t,
      fun v hOrth hDom => z2BulkOSStepEnergy_ge_one hW hOrth hDom,
      fun v hOrth t => z2LinkMidOSTransfer_gap_on_orth_vacuum hW hOrth t,
      z2BulkOSTransfer_fixed_iff_span_vacuum hW,
      z2BulkOSSpatialShift_fixed_iff_span_vacuum hW,
      z2BulkOSTransfer_temporal_cluster hW,
      z2BulkOSSpatialShift_tendsto_cluster hW⟩⟩

/-- **4D Compact `U(1)` Villain LGT — 3D Spatial Translation Unitaries (`∀ β > 0`) & Small-`β`
Spectral Mass Gap, Double Vacuum Uniqueness, and Cluster Decomposition (`U1VillainGapWindow β`).** -/
theorem u1_d4_villain_symmetry_and_gap_master :
    (∀ (β : ℝ) (hβ : 0 < β),
      (∀ v, u1BulkOSSpatialShift β hβ 0 v = v) ∧
      (∀ a b v, u1BulkOSSpatialShift β hβ (a + b) v =
        u1BulkOSSpatialShift β hβ a (u1BulkOSSpatialShift β hβ b v)) ∧
      (∀ a, u1BulkOSSpatialShift β hβ a (u1BulkOSVacuum β hβ) = u1BulkOSVacuum β hβ) ∧
      (∀ a t v, u1BulkOSSpatialShift β hβ a (u1BulkOSTransfer β hβ t v) =
        u1BulkOSTransfer β hβ t (u1BulkOSSpatialShift β hβ a v)) ∧
      (∀ a t v, u1LinkMidOSSpatialShift β hβ a (u1LinkMidOSTransfer β hβ t v) =
        u1LinkMidOSTransfer β hβ t (u1LinkMidOSSpatialShift β hβ a v)) ∧
      (∀ a v, u1LinkMidOSSpatialShift β hβ a (u1LinkMidContraction β hβ v) =
        u1LinkMidContraction β hβ (u1BulkOSSpatialShift β hβ a v))) ∧
    (∀ (β : ℝ) (hW : U1VillainGapWindow β),
      (∀ J₁ J₂ : ClosedCurrentZ4,
        |u1BulkWilson β (J₁ + J₂) - u1BulkWilson β J₁ * u1BulkWilson β J₂| ≤
          2 * multiPlaqGapPrefactor J₁.1.support.card J₂.1.support.card *
            Real.exp (-(linkSetDistZ4 J₁.1.support J₂.1.support : ℝ))) ∧
      (∀ (v : U1BulkOSHilbert β hW.1), ⟪u1BulkOSVacuum β hW.1, v⟫_ℂ = 0 →
        ∀ t : ℕ, ‖u1BulkOSTransfer β hW.1 t v‖ ≤ Real.exp (-(t : ℝ)) * ‖v‖) ∧
      (∀ (v : U1BulkOSHilbert β hW.1), ⟪u1BulkOSVacuum β hW.1, v⟫_ℂ = 0 →
        v ∈ osHamiltonianDomain (D₀ := u1OSKernelData β hW.1) →
        1 ≤ osStepEnergy (D₀ := u1OSKernelData β hW.1) v) ∧
      (∀ (v : U1LinkMidOSHilbert β hW.1), ⟪u1LinkMidOSVacuum β hW.1, v⟫_ℂ = 0 →
        ∀ t : ℕ, ‖u1LinkMidOSTransfer β hW.1 t v‖ ≤ Real.exp (-(t : ℝ)) * ‖v‖) ∧
      (∀ v : U1BulkOSHilbert β hW.1,
        u1BulkOSTransfer β hW.1 1 v = v ↔ v ∈ Submodule.span ℂ {u1BulkOSVacuum β hW.1}) ∧
      (∀ v : U1BulkOSHilbert β hW.1,
        (∀ a : Fin 3 → ℤ, u1BulkOSSpatialShift β hW.1 a v = v) ↔
          v ∈ Submodule.span ℂ {u1BulkOSVacuum β hW.1}) ∧
      (∀ (u v : U1BulkOSHilbert β hW.1) (t : ℕ),
        ‖⟪u, u1BulkOSTransfer β hW.1 t v⟫_ℂ -
            ⟪u, u1BulkOSVacuum β hW.1⟫_ℂ * ⟪u1BulkOSVacuum β hW.1, v⟫_ℂ‖ ≤
          Real.exp (-(t : ℝ)) * ‖u‖ * ‖v‖) ∧
      (∀ u v : U1BulkOSHilbert β hW.1,
        Tendsto (fun a : Fin 3 → ℤ => ⟪u, u1BulkOSSpatialShift β hW.1 a v⟫_ℂ)
          (cocompact (Fin 3 → ℤ))
          (nhds (⟪u, u1BulkOSVacuum β hW.1⟫_ℂ * ⟪u1BulkOSVacuum β hW.1, v⟫_ℂ)))) := by
  refine ⟨fun β hβ => ⟨fun v => by rw [u1BulkOSSpatialShift_zero hβ]; rfl,
      u1BulkOSSpatialShift_add hβ,
      u1BulkOSSpatialShift_vacuum hβ, u1BulkOSSpatialShift_comm_transfer hβ,
      u1LinkMidOSSpatialShift_comm_transfer hβ, u1LinkMidContraction_comm_spatialShift hβ⟩,
    fun β hW => ⟨u1BulkWilson_conn_exp_decay hW,
      fun v hOrth t => u1BulkOSTransfer_gap_on_orth_vacuum hW hOrth t,
      fun v hOrth hDom => u1BulkOSStepEnergy_ge_one hW hOrth hDom,
      fun v hOrth t => u1LinkMidOSTransfer_gap_on_orth_vacuum hW hOrth t,
      u1BulkOSTransfer_fixed_iff_span_vacuum hW,
      u1BulkOSSpatialShift_fixed_iff_span_vacuum hW,
      u1BulkOSTransfer_temporal_cluster hW,
      u1BulkOSSpatialShift_tendsto_cluster hW⟩⟩

/-- **Combined Summary Theorem (4D Pure `ℤ₂` Wilson & 4D Compact `U(1)` Villain LGT):**
Bundles the explicit concrete witnesses (`β_{Z2} = 1 / 2 ^ 34`, `β_{U1} = 1 / 100`) together with
commuting 3D spatial unitaries, prefactor-free `m = 1` spectral mass gap on ALL of `Ω⊥`,
double vacuum uniqueness, and surviving non-vacuum excited states with `1 ≤ osStepEnergy v`. -/
theorem lattice_symmetry_and_gap_u1_and_z2_master :
    (∃ β : ℝ, Z2GapWindow β) ∧ (∃ β : ℝ, U1VillainGapWindow β) ∧
    (∀ (β : ℝ) (hW : Z2GapWindow β) (v : Z2BulkOSHilbert β hW.1.le),
      ⟪z2BulkOSVacuum β hW.1.le, v⟫_ℂ = 0 →
      ∀ t : ℕ, ‖z2BulkOSTransfer β hW.1.le t v‖ ≤ Real.exp (-(t : ℝ)) * ‖v‖) ∧
    (∀ (β : ℝ) (hW : U1VillainGapWindow β) (v : U1BulkOSHilbert β hW.1),
      ⟪u1BulkOSVacuum β hW.1, v⟫_ℂ = 0 →
      ∀ t : ℕ, ‖u1BulkOSTransfer β hW.1 t v‖ ≤ Real.exp (-(t : ℝ)) * ‖v‖) ∧
    (∀ (β : ℝ) (hW : Z2GapWindow β) (v : Z2BulkOSHilbert β hW.1.le),
      (z2BulkOSTransfer β hW.1.le 1 v = v ↔ v ∈ Submodule.span ℂ {z2BulkOSVacuum β hW.1.le}) ∧
      ((∀ a : Fin 3 → ℤ, z2BulkOSSpatialShift β hW.1.le a v = v) ↔
        v ∈ Submodule.span ℂ {z2BulkOSVacuum β hW.1.le})) ∧
    (∀ (β : ℝ) (hW : U1VillainGapWindow β) (v : U1BulkOSHilbert β hW.1),
      (u1BulkOSTransfer β hW.1 1 v = v ↔ v ∈ Submodule.span ℂ {u1BulkOSVacuum β hW.1}) ∧
      ((∀ a : Fin 3 → ℤ, u1BulkOSSpatialShift β hW.1 a v = v) ↔
        v ∈ Submodule.span ℂ {u1BulkOSVacuum β hW.1})) :=
  ⟨⟨1 / (2 : ℝ) ^ 34, z2GapWindow_witness⟩, ⟨1 / 100, u1VillainGapWindow_witness⟩,
    fun _ hW _ hOrth t => z2BulkOSTransfer_gap_on_orth_vacuum hW hOrth t,
    fun _ hW _ hOrth t => u1BulkOSTransfer_gap_on_orth_vacuum hW hOrth t,
    fun _ hW v => ⟨z2BulkOSTransfer_fixed_iff_span_vacuum hW v,
      z2BulkOSSpatialShift_fixed_iff_span_vacuum hW v⟩,
    fun _ hW v => ⟨u1BulkOSTransfer_fixed_iff_span_vacuum hW v,
      u1BulkOSSpatialShift_fixed_iff_span_vacuum hW v⟩⟩

end
end SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
