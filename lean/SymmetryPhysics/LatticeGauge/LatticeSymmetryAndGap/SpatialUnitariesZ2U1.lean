/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.OSSpatialUnitaries
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.Z2TimeEvolution
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.U1TimeEvolution

/-!
# Commuting 3D Spatial Translation Unitary Groups for 4D Pure `ℤ₂` (`∀ β ≥ 0`) & `U(1)` Villain (`∀ β > 0`)

Constructs the exact commuting 3D spatial translation unitary groups `U_a` (`a : Fin 3 → ℤ`) on
all four existing infinite-volume Osterwalder–Schrader Hilbert spaces:

- `z2BulkOSSpatialShift β hβ a : Z2BulkOSHilbert β hβ ≃ₗᵢ[ℂ] Z2BulkOSHilbert β hβ` (`∀ β ≥ 0`),
- `z2LinkMidOSSpatialShift β hβ a : Z2LinkMidOSHilbert β hβ ≃ₗᵢ[ℂ] Z2LinkMidOSHilbert β hβ` (`∀ β ≥ 0`),
- `u1BulkOSSpatialShift β hβ a : U1BulkOSHilbert β hβ ≃ₗᵢ[ℂ] U1BulkOSHilbert β hβ` (`∀ β > 0`),
- `u1LinkMidOSSpatialShift β hβ a : U1LinkMidOSHilbert β hβ ≃ₗᵢ[ℂ] U1LinkMidOSHilbert β hβ` (`∀ β > 0`).

Proves for all four spaces:
- Exact abelian unitary group law (`U_0 = 1`, `U_{a + b} = U_a ∘ U_b`, `(U_a)⁻¹ = U_{-a}`, surjective),
- Vacuum invariance (`U_a Ω = Ω`),
- Exact commutation with the Euclidean time-transfer semigroup (`U_a ∘ T_t = T_t ∘ U_a`),
- Exact intertwining with the canonical link-midpoint contraction (`U_a^{1/2} ∘ ι = ι ∘ U_a`).
-/

namespace SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap

open scoped Real BigOperators InnerProductSpace
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

noncomputable section

/-! ### 1. 3D Spatial Shift Vectors & Reflection Equivariance on `ℤ⁴` -/

/-- Pure 3D spatial translation vector `(a 0, a 1, a 2, 0) : SiteZ4`. -/
def spatialShiftVecZ4 (a : Fin 3 → ℤ) : SiteZ4 :=
  fun μ => if h : μ.1 < 3 then a ⟨μ.1, h⟩ else 0

@[simp] lemma spatialShiftVecZ4_three (a : Fin 3 → ℤ) : spatialShiftVecZ4 a 3 = 0 := rfl

lemma spatialShiftVecZ4_zero : spatialShiftVecZ4 0 = 0 :=
  funext fun μ => by unfold spatialShiftVecZ4; split_ifs <;> rfl

lemma spatialShiftVecZ4_add (a b : Fin 3 → ℤ) :
    spatialShiftVecZ4 (a + b) = spatialShiftVecZ4 a + spatialShiftVecZ4 b :=
  funext fun μ => by by_cases h : μ.1 < 3 <;> simp [spatialShiftVecZ4, h]

lemma spatialShiftVecZ4_neg (a : Fin 3 → ℤ) :
    spatialShiftVecZ4 (-a) = -spatialShiftVecZ4 a :=
  funext fun μ => by by_cases h : μ.1 < 3 <;> simp [spatialShiftVecZ4, h]

lemma sitePlaneReflectLinkZ4_trans_spatial (a : Fin 3 → ℤ) (e : LinkZ4) :
    sitePlaneReflectLinkZ4 (transLinkZ4Equiv (spatialShiftVecZ4 a) e) =
      transLinkZ4Equiv (spatialShiftVecZ4 a) (sitePlaneReflectLinkZ4 e) := by
  rcases e with ⟨μ, v⟩
  by_cases h : μ = 3
  · subst h
    simp only [transLinkZ4Equiv_apply, sitePlaneReflectLinkZ4, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ; simp [transSiteZ4]
    · simp [transSiteZ4, hρ]
  · simp only [transLinkZ4Equiv_apply, sitePlaneReflectLinkZ4, h, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ; simp [transSiteZ4]
    · simp [transSiteZ4, hρ]

lemma linkMidReflectLinkZ4_trans_spatial (a : Fin 3 → ℤ) (e : LinkZ4) :
    linkMidReflectLinkZ4 (transLinkZ4Equiv (spatialShiftVecZ4 a) e) =
      transLinkZ4Equiv (spatialShiftVecZ4 a) (linkMidReflectLinkZ4 e) := by
  rcases e with ⟨μ, v⟩
  by_cases h : μ = 3
  · subst h
    simp only [transLinkZ4Equiv_apply, linkMidReflectLinkZ4, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ; simp [transSiteZ4]
    · simp [transSiteZ4, hρ]
  · simp only [transLinkZ4Equiv_apply, linkMidReflectLinkZ4, h, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ; simp [transSiteZ4]
    · simp [transSiteZ4, hρ]

lemma sitePlaneReflectChainZ2_translate_spatial (a : Fin 3 → ℤ) (J : ClosedChainZ2) :
    sitePlaneReflectChainZ2 (translateChainZ2 (spatialShiftVecZ4 a) J) =
      translateChainZ2 (spatialShiftVecZ4 a) (sitePlaneReflectChainZ2 J) := by
  apply Subtype.ext; ext e
  simp only [sitePlaneReflectChainZ2, translateChainZ2, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    sitePlaneReflectChainZ2Raw_apply, transChainZ2Raw_apply]
  have h1 : (transLinkZ4Equiv (spatialShiftVecZ4 a)).symm (sitePlaneReflectLinkZ4 e) =
      transLinkZ4Equiv (spatialShiftVecZ4 (-a)) (sitePlaneReflectLinkZ4 e) := by
    simp [transLinkZ4Equiv, spatialShiftVecZ4_neg]
  have h2 : (transLinkZ4Equiv (spatialShiftVecZ4 a)).symm e =
      transLinkZ4Equiv (spatialShiftVecZ4 (-a)) e := by
    simp [transLinkZ4Equiv, spatialShiftVecZ4_neg]
  rw [h1, h2, sitePlaneReflectLinkZ4_trans_spatial]

lemma linkMidReflectChainZ2_translate_spatial (a : Fin 3 → ℤ) (J : ClosedChainZ2) :
    linkMidReflectChainZ2 (translateChainZ2 (spatialShiftVecZ4 a) J) =
      translateChainZ2 (spatialShiftVecZ4 a) (linkMidReflectChainZ2 J) := by
  apply Subtype.ext; ext e
  simp only [linkMidReflectChainZ2, translateChainZ2, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    linkMidReflectChainZ2Raw_apply, transChainZ2Raw_apply]
  have h1 : (transLinkZ4Equiv (spatialShiftVecZ4 a)).symm (linkMidReflectLinkZ4 e) =
      transLinkZ4Equiv (spatialShiftVecZ4 (-a)) (linkMidReflectLinkZ4 e) := by
    simp [transLinkZ4Equiv, spatialShiftVecZ4_neg]
  have h2 : (transLinkZ4Equiv (spatialShiftVecZ4 a)).symm e =
      transLinkZ4Equiv (spatialShiftVecZ4 (-a)) e := by
    simp [transLinkZ4Equiv, spatialShiftVecZ4_neg]
  rw [h1, h2, linkMidReflectLinkZ4_trans_spatial]

lemma sitePlaneReflectCurrent_translate_spatial (a : Fin 3 → ℤ) (J : ClosedCurrentZ4) :
    sitePlaneReflectCurrent (translateCurrent (spatialShiftVecZ4 a) J) =
      translateCurrent (spatialShiftVecZ4 a) (sitePlaneReflectCurrent J) := by
  apply Subtype.ext; ext e
  simp only [sitePlaneReflectCurrent, translateCurrent, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    sitePlaneReflectCurrentRaw_apply, transCurrentRaw_apply]
  have hSign : sitePlaneReflectSign ((transLinkZ4Equiv (spatialShiftVecZ4 a)).symm e) =
      sitePlaneReflectSign e := rfl
  have h1 : (transLinkZ4Equiv (spatialShiftVecZ4 a)).symm (sitePlaneReflectLinkZ4 e) =
      transLinkZ4Equiv (spatialShiftVecZ4 (-a)) (sitePlaneReflectLinkZ4 e) := by
    simp [transLinkZ4Equiv, spatialShiftVecZ4_neg]
  have h2 : (transLinkZ4Equiv (spatialShiftVecZ4 a)).symm e =
      transLinkZ4Equiv (spatialShiftVecZ4 (-a)) e := by
    simp [transLinkZ4Equiv, spatialShiftVecZ4_neg]
  rw [hSign, h1, h2, sitePlaneReflectLinkZ4_trans_spatial]

lemma linkMidReflectCurrent_translate_spatial (a : Fin 3 → ℤ) (J : ClosedCurrentZ4) :
    linkMidReflectCurrent (translateCurrent (spatialShiftVecZ4 a) J) =
      translateCurrent (spatialShiftVecZ4 a) (linkMidReflectCurrent J) := by
  apply Subtype.ext; ext e
  simp only [linkMidReflectCurrent, translateCurrent, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    linkMidReflectCurrentRaw_apply, transCurrentRaw_apply]
  have hSign : sitePlaneReflectSign ((transLinkZ4Equiv (spatialShiftVecZ4 a)).symm e) =
      sitePlaneReflectSign e := rfl
  have h1 : (transLinkZ4Equiv (spatialShiftVecZ4 a)).symm (linkMidReflectLinkZ4 e) =
      transLinkZ4Equiv (spatialShiftVecZ4 (-a)) (linkMidReflectLinkZ4 e) := by
    simp [transLinkZ4Equiv, spatialShiftVecZ4_neg]
  have h2 : (transLinkZ4Equiv (spatialShiftVecZ4 a)).symm e =
      transLinkZ4Equiv (spatialShiftVecZ4 (-a)) e := by
    simp [transLinkZ4Equiv, spatialShiftVecZ4_neg]
  rw [hSign, h1, h2, linkMidReflectLinkZ4_trans_spatial]

/-! ### 2. 4D Pure `ℤ₂` Spatial Translation Unitaries (`∀ β ≥ 0`) -/

section Z2SpatialUnitaries

/-- 3D spatial translation on positive-time (`t ≥ 0`) closed mod-2 1-chains. -/
def posSpatialShiftChainZ2 (a : Fin 3 → ℤ) : PosTimeClosedChainZ2 →+ PosTimeClosedChainZ2 where
  toFun J := ⟨translateChainZ2 (spatialShiftVecZ4 a) J.1, fun e he => by
    have hne : (translateChainZ2 (spatialShiftVecZ4 a) J.1).1 e ≠ 0 := Finsupp.mem_support_iff.mp he
    simp only [translateChainZ2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, transChainZ2Raw_apply] at hne
    have hPos := J.2 _ (Finsupp.mem_support_iff.mpr hne)
    simpa [transLinkZ4Equiv, transSiteZ4] using hPos⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' J₁ J₂ := Subtype.ext (map_add _ J₁.1 J₂.1)

/-- 3D spatial translation on strictly positive-time (`t ≥ 1`) closed mod-2 1-chains. -/
def strictPosSpatialShiftChainZ2 (a : Fin 3 → ℤ) :
    StrictPosTimeClosedChainZ2 →+ StrictPosTimeClosedChainZ2 where
  toFun J := ⟨translateChainZ2 (spatialShiftVecZ4 a) J.1, fun e he => by
    have hne : (translateChainZ2 (spatialShiftVecZ4 a) J.1).1 e ≠ 0 := Finsupp.mem_support_iff.mp he
    simp only [translateChainZ2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, transChainZ2Raw_apply] at hne
    have hPos := J.2 _ (Finsupp.mem_support_iff.mpr hne)
    simpa [transLinkZ4Equiv, transSiteZ4] using hPos⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' J₁ J₂ := Subtype.ext (map_add _ J₁.1 J₂.1)

/-- Spatial translation algebra automorphism on `Z2PosTimeObs`. -/
def z2PosSpatialShift (a : Fin 3 → ℤ) : Z2PosTimeObs →ₐ[ℂ] Z2PosTimeObs :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (posSpatialShiftChainZ2 a)

/-- Spatial translation symmetry data for `Z2BulkOSHilbert β hβ` (`∀ β ≥ 0`). -/
def z2BulkOSSpatialSymmetry (β : ℝ) (hβ : 0 ≤ β) : OSSpatialSymmetry (z2OSKernelData β hβ) where
  spatialShift a J := posSpatialShiftChainZ2 a J
  spatial_zero J := Subtype.ext (by
    change translateChainZ2 (spatialShiftVecZ4 0) J.1 = J.1
    rw [spatialShiftVecZ4_zero, translateChainZ2_zero])
  spatial_add a b J := Subtype.ext (by
    change translateChainZ2 (spatialShiftVecZ4 (a + b)) J.1 =
      translateChainZ2 (spatialShiftVecZ4 a) (translateChainZ2 (spatialShiftVecZ4 b) J.1)
    rw [spatialShiftVecZ4_add, translateChainZ2_add])
  spatial_zero_elem a := map_zero (posSpatialShiftChainZ2 a)
  spatial_comm_time a k J := Subtype.ext (by
    change translateChainZ2 (spatialShiftVecZ4 a) (translateChainZ2 (timeShiftVecZ4 (k : ℤ)) J.1) =
      translateChainZ2 (timeShiftVecZ4 (k : ℤ)) (translateChainZ2 (spatialShiftVecZ4 a) J.1)
    rw [← translateChainZ2_add, ← translateChainZ2_add, add_comm])
  spatial_isom a J₁ J₂ := by
    change z2BulkWilson β (sitePlaneReflectChainZ2 (translateChainZ2 (spatialShiftVecZ4 a) J₁.1) +
        translateChainZ2 (spatialShiftVecZ4 a) J₂.1) =
      z2BulkWilson β (sitePlaneReflectChainZ2 J₁.1 + J₂.1)
    rw [sitePlaneReflectChainZ2_translate_spatial, ← map_add, z2BulkWilson_translate _ _ hβ]

/-- Spatial translation symmetry data for `Z2LinkMidOSHilbert β hβ` (`∀ β ≥ 0`). -/
def z2LinkMidOSSpatialSymmetry (β : ℝ) (hβ : 0 ≤ β) :
    OSSpatialSymmetry (z2LinkMidOSKernelData β hβ) where
  spatialShift a J := strictPosSpatialShiftChainZ2 a J
  spatial_zero J := Subtype.ext (by
    change translateChainZ2 (spatialShiftVecZ4 0) J.1 = J.1
    rw [spatialShiftVecZ4_zero, translateChainZ2_zero])
  spatial_add a b J := Subtype.ext (by
    change translateChainZ2 (spatialShiftVecZ4 (a + b)) J.1 =
      translateChainZ2 (spatialShiftVecZ4 a) (translateChainZ2 (spatialShiftVecZ4 b) J.1)
    rw [spatialShiftVecZ4_add, translateChainZ2_add])
  spatial_zero_elem a := map_zero (strictPosSpatialShiftChainZ2 a)
  spatial_comm_time a k J := Subtype.ext (by
    change translateChainZ2 (spatialShiftVecZ4 a) (translateChainZ2 (timeShiftVecZ4 (k : ℤ)) J.1) =
      translateChainZ2 (timeShiftVecZ4 (k : ℤ)) (translateChainZ2 (spatialShiftVecZ4 a) J.1)
    rw [← translateChainZ2_add, ← translateChainZ2_add, add_comm])
  spatial_isom a J₁ J₂ := by
    change z2BulkWilson β (linkMidReflectChainZ2 (translateChainZ2 (spatialShiftVecZ4 a) J₁.1) +
        translateChainZ2 (spatialShiftVecZ4 a) J₂.1) =
      z2BulkWilson β (linkMidReflectChainZ2 J₁.1 + J₂.1)
    rw [linkMidReflectChainZ2_translate_spatial, ← map_add, z2BulkWilson_translate _ _ hβ]

/-- **3D Spatial Translation Unitary Group on `Z2BulkOSHilbert β hβ` (`∀ β ≥ 0`).** -/
def z2BulkOSSpatialShift (β : ℝ) (hβ : 0 ≤ β) (a : Fin 3 → ℤ) :
    Z2BulkOSHilbert β hβ ≃ₗᵢ[ℂ] Z2BulkOSHilbert β hβ :=
  osSpatialShift (z2BulkOSSpatialSymmetry β hβ) a

/-- **3D Spatial Translation Unitary Group on `Z2LinkMidOSHilbert β hβ` (`∀ β ≥ 0`).** -/
def z2LinkMidOSSpatialShift (β : ℝ) (hβ : 0 ≤ β) (a : Fin 3 → ℤ) :
    Z2LinkMidOSHilbert β hβ ≃ₗᵢ[ℂ] Z2LinkMidOSHilbert β hβ :=
  osSpatialShift (z2LinkMidOSSpatialSymmetry β hβ) a

theorem z2BulkOSSpatialShift_zero {β : ℝ} (hβ : 0 ≤ β) :
    z2BulkOSSpatialShift β hβ 0 = LinearIsometryEquiv.refl ℂ (Z2BulkOSHilbert β hβ) :=
  osSpatialShift_zero (z2BulkOSSpatialSymmetry β hβ)

theorem z2BulkOSSpatialShift_add {β : ℝ} (hβ : 0 ≤ β) (a b : Fin 3 → ℤ) (v : Z2BulkOSHilbert β hβ) :
    z2BulkOSSpatialShift β hβ (a + b) v =
      z2BulkOSSpatialShift β hβ a (z2BulkOSSpatialShift β hβ b v) :=
  osSpatialShift_add (z2BulkOSSpatialSymmetry β hβ) a b v

theorem z2BulkOSSpatialShift_symm {β : ℝ} (hβ : 0 ≤ β) (a : Fin 3 → ℤ) :
    (z2BulkOSSpatialShift β hβ a).symm = z2BulkOSSpatialShift β hβ (-a) :=
  osSpatialShift_symm (z2BulkOSSpatialSymmetry β hβ) a

@[simp] theorem z2BulkOSSpatialShift_vacuum {β : ℝ} (hβ : 0 ≤ β) (a : Fin 3 → ℤ) :
    z2BulkOSSpatialShift β hβ a (z2BulkOSVacuum β hβ) = z2BulkOSVacuum β hβ :=
  osSpatialShift_vacuum (z2BulkOSSpatialSymmetry β hβ) a

theorem z2BulkOSSpatialShift_comm_transfer {β : ℝ} (hβ : 0 ≤ β) (a : Fin 3 → ℤ) (t : ℕ)
    (v : Z2BulkOSHilbert β hβ) :
    z2BulkOSSpatialShift β hβ a (z2BulkOSTransfer β hβ t v) =
      z2BulkOSTransfer β hβ t (z2BulkOSSpatialShift β hβ a v) :=
  osSpatialShift_comm_transferOp (z2BulkOSSpatialSymmetry β hβ) a t v

theorem z2BulkOSSpatialShift_embed {β : ℝ} (hβ : 0 ≤ β) (a : Fin 3 → ℤ) (F : Z2PosTimeObs) :
    z2BulkOSSpatialShift β hβ a (z2BulkOSEmbed β hβ F) =
      z2BulkOSEmbed β hβ (z2PosSpatialShift a F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, ihx, ihy]
  | single J c =>
    have hSh : z2PosSpatialShift a (AddMonoidAlgebra.single J c) =
        AddMonoidAlgebra.single (posSpatialShiftChainZ2 a J) c := by simp [z2PosSpatialShift]
    change osSpatialShift (z2BulkOSSpatialSymmetry β hβ) a
        (osEmbed (z2OSKernelData β hβ) (AddMonoidAlgebra.single J c).coeff) =
      osEmbed (z2OSKernelData β hβ) (z2PosSpatialShift a (AddMonoidAlgebra.single J c)).coeff
    rw [hSh, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      osSpatialShift_osEmbed, osSpatialShiftLin_single]; rfl

theorem z2LinkMidOSSpatialShift_zero {β : ℝ} (hβ : 0 ≤ β) :
    z2LinkMidOSSpatialShift β hβ 0 = LinearIsometryEquiv.refl ℂ (Z2LinkMidOSHilbert β hβ) :=
  osSpatialShift_zero (z2LinkMidOSSpatialSymmetry β hβ)

theorem z2LinkMidOSSpatialShift_add {β : ℝ} (hβ : 0 ≤ β) (a b : Fin 3 → ℤ)
    (v : Z2LinkMidOSHilbert β hβ) :
    z2LinkMidOSSpatialShift β hβ (a + b) v =
      z2LinkMidOSSpatialShift β hβ a (z2LinkMidOSSpatialShift β hβ b v) :=
  osSpatialShift_add (z2LinkMidOSSpatialSymmetry β hβ) a b v

theorem z2LinkMidOSSpatialShift_symm {β : ℝ} (hβ : 0 ≤ β) (a : Fin 3 → ℤ) :
    (z2LinkMidOSSpatialShift β hβ a).symm = z2LinkMidOSSpatialShift β hβ (-a) :=
  osSpatialShift_symm (z2LinkMidOSSpatialSymmetry β hβ) a

@[simp] theorem z2LinkMidOSSpatialShift_vacuum {β : ℝ} (hβ : 0 ≤ β) (a : Fin 3 → ℤ) :
    z2LinkMidOSSpatialShift β hβ a (z2LinkMidOSVacuum β hβ) = z2LinkMidOSVacuum β hβ :=
  osSpatialShift_vacuum (z2LinkMidOSSpatialSymmetry β hβ) a

theorem z2LinkMidOSSpatialShift_comm_transfer {β : ℝ} (hβ : 0 ≤ β) (a : Fin 3 → ℤ) (t : ℕ)
    (v : Z2LinkMidOSHilbert β hβ) :
    z2LinkMidOSSpatialShift β hβ a (z2LinkMidOSTransfer β hβ t v) =
      z2LinkMidOSTransfer β hβ t (z2LinkMidOSSpatialShift β hβ a v) :=
  osSpatialShift_comm_transferOp (z2LinkMidOSSpatialSymmetry β hβ) a t v

theorem z2LinkMidContraction_comm_spatialShift {β : ℝ} (hβ : 0 ≤ β) (a : Fin 3 → ℤ)
    (v : Z2BulkOSHilbert β hβ) :
    z2LinkMidOSSpatialShift β hβ a (z2LinkMidContraction β hβ v) =
      z2LinkMidContraction β hβ (z2BulkOSSpatialShift β hβ a v) :=
  osLinkMidContraction_comm_spatialShift (z2BulkOSSpatialSymmetry β hβ) (z2LinkMidBridge β hβ)
    (z2LinkMidOSSpatialSymmetry β hβ) (fun s J => Subtype.ext (by
      change translateChainZ2 (timeShiftVecZ4 1) (translateChainZ2 (spatialShiftVecZ4 s) J.1) =
        translateChainZ2 (spatialShiftVecZ4 s) (translateChainZ2 (timeShiftVecZ4 1) J.1)
      rw [← translateChainZ2_add, ← translateChainZ2_add, add_comm])) a v

end Z2SpatialUnitaries

/-! ### 3. 4D Compact `U(1)` Villain Spatial Translation Unitaries (`∀ β > 0`) -/

section U1SpatialUnitaries

/-- 3D spatial translation on positive-time (`t ≥ 0`) closed integer 1-currents. -/
def posSpatialShiftCurrent (a : Fin 3 → ℤ) :
    PosTimeClosedCurrentZ4 →+ PosTimeClosedCurrentZ4 where
  toFun J := ⟨translateCurrent (spatialShiftVecZ4 a) J.1, fun e he => by
    have hne : (translateCurrent (spatialShiftVecZ4 a) J.1).1 e ≠ 0 := Finsupp.mem_support_iff.mp he
    simp only [translateCurrent, AddMonoidHom.coe_mk, ZeroHom.coe_mk, transCurrentRaw_apply] at hne
    have hPos := J.2 _ (Finsupp.mem_support_iff.mpr hne)
    simpa [transLinkZ4Equiv, transSiteZ4] using hPos⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' J₁ J₂ := Subtype.ext (map_add _ J₁.1 J₂.1)

/-- 3D spatial translation on strictly positive-time (`t ≥ 1`) closed integer 1-currents. -/
def strictPosSpatialShiftCurrent (a : Fin 3 → ℤ) :
    StrictPosTimeClosedCurrentZ4 →+ StrictPosTimeClosedCurrentZ4 where
  toFun J := ⟨translateCurrent (spatialShiftVecZ4 a) J.1, fun e he => by
    have hne : (translateCurrent (spatialShiftVecZ4 a) J.1).1 e ≠ 0 := Finsupp.mem_support_iff.mp he
    simp only [translateCurrent, AddMonoidHom.coe_mk, ZeroHom.coe_mk, transCurrentRaw_apply] at hne
    have hPos := J.2 _ (Finsupp.mem_support_iff.mpr hne)
    simpa [transLinkZ4Equiv, transSiteZ4] using hPos⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' J₁ J₂ := Subtype.ext (map_add _ J₁.1 J₂.1)

/-- Spatial translation algebra automorphism on `U1PosTimeObs`. -/
def u1PosSpatialShift (a : Fin 3 → ℤ) : U1PosTimeObs →ₐ[ℂ] U1PosTimeObs :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (posSpatialShiftCurrent a)

/-- Spatial translation symmetry data for `U1BulkOSHilbert β hβ` (`∀ β > 0`). -/
def u1BulkOSSpatialSymmetry (β : ℝ) (hβ : 0 < β) : OSSpatialSymmetry (u1OSKernelData β hβ) where
  spatialShift a J := posSpatialShiftCurrent a J
  spatial_zero J := Subtype.ext (by
    change translateCurrent (spatialShiftVecZ4 0) J.1 = J.1
    rw [spatialShiftVecZ4_zero, translateCurrent_zero])
  spatial_add a b J := Subtype.ext (by
    change translateCurrent (spatialShiftVecZ4 (a + b)) J.1 =
      translateCurrent (spatialShiftVecZ4 a) (translateCurrent (spatialShiftVecZ4 b) J.1)
    rw [spatialShiftVecZ4_add, translateCurrent_add])
  spatial_zero_elem a := map_zero (posSpatialShiftCurrent a)
  spatial_comm_time a k J := Subtype.ext (by
    change translateCurrent (spatialShiftVecZ4 a) (translateCurrent (timeShiftVecZ4 (k : ℤ)) J.1) =
      translateCurrent (timeShiftVecZ4 (k : ℤ)) (translateCurrent (spatialShiftVecZ4 a) J.1)
    rw [← translateCurrent_add, ← translateCurrent_add, add_comm])
  spatial_isom a J₁ J₂ := by
    change u1BulkWilson β (sitePlaneReflectCurrent (translateCurrent (spatialShiftVecZ4 a) J₁.1) +
        translateCurrent (spatialShiftVecZ4 a) J₂.1) =
      u1BulkWilson β (sitePlaneReflectCurrent J₁.1 + J₂.1)
    rw [sitePlaneReflectCurrent_translate_spatial, ← map_add, u1BulkWilson_translate _ _ hβ]

/-- Spatial translation symmetry data for `U1LinkMidOSHilbert β hβ` (`∀ β > 0`). -/
def u1LinkMidOSSpatialSymmetry (β : ℝ) (hβ : 0 < β) :
    OSSpatialSymmetry (u1LinkMidOSKernelData β hβ) where
  spatialShift a J := strictPosSpatialShiftCurrent a J
  spatial_zero J := Subtype.ext (by
    change translateCurrent (spatialShiftVecZ4 0) J.1 = J.1
    rw [spatialShiftVecZ4_zero, translateCurrent_zero])
  spatial_add a b J := Subtype.ext (by
    change translateCurrent (spatialShiftVecZ4 (a + b)) J.1 =
      translateCurrent (spatialShiftVecZ4 a) (translateCurrent (spatialShiftVecZ4 b) J.1)
    rw [spatialShiftVecZ4_add, translateCurrent_add])
  spatial_zero_elem a := map_zero (strictPosSpatialShiftCurrent a)
  spatial_comm_time a k J := Subtype.ext (by
    change translateCurrent (spatialShiftVecZ4 a) (translateCurrent (timeShiftVecZ4 (k : ℤ)) J.1) =
      translateCurrent (timeShiftVecZ4 (k : ℤ)) (translateCurrent (spatialShiftVecZ4 a) J.1)
    rw [← translateCurrent_add, ← translateCurrent_add, add_comm])
  spatial_isom a J₁ J₂ := by
    change u1BulkWilson β (linkMidReflectCurrent (translateCurrent (spatialShiftVecZ4 a) J₁.1) +
        translateCurrent (spatialShiftVecZ4 a) J₂.1) =
      u1BulkWilson β (linkMidReflectCurrent J₁.1 + J₂.1)
    rw [linkMidReflectCurrent_translate_spatial, ← map_add, u1BulkWilson_translate _ _ hβ]

/-- **3D Spatial Translation Unitary Group on `U1BulkOSHilbert β hβ` (`∀ β > 0`).** -/
def u1BulkOSSpatialShift (β : ℝ) (hβ : 0 < β) (a : Fin 3 → ℤ) :
    U1BulkOSHilbert β hβ ≃ₗᵢ[ℂ] U1BulkOSHilbert β hβ :=
  osSpatialShift (u1BulkOSSpatialSymmetry β hβ) a

/-- **3D Spatial Translation Unitary Group on `U1LinkMidOSHilbert β hβ` (`∀ β > 0`).** -/
def u1LinkMidOSSpatialShift (β : ℝ) (hβ : 0 < β) (a : Fin 3 → ℤ) :
    U1LinkMidOSHilbert β hβ ≃ₗᵢ[ℂ] U1LinkMidOSHilbert β hβ :=
  osSpatialShift (u1LinkMidOSSpatialSymmetry β hβ) a

theorem u1BulkOSSpatialShift_zero {β : ℝ} (hβ : 0 < β) :
    u1BulkOSSpatialShift β hβ 0 = LinearIsometryEquiv.refl ℂ (U1BulkOSHilbert β hβ) :=
  osSpatialShift_zero (u1BulkOSSpatialSymmetry β hβ)

theorem u1BulkOSSpatialShift_add {β : ℝ} (hβ : 0 < β) (a b : Fin 3 → ℤ) (v : U1BulkOSHilbert β hβ) :
    u1BulkOSSpatialShift β hβ (a + b) v =
      u1BulkOSSpatialShift β hβ a (u1BulkOSSpatialShift β hβ b v) :=
  osSpatialShift_add (u1BulkOSSpatialSymmetry β hβ) a b v

theorem u1BulkOSSpatialShift_symm {β : ℝ} (hβ : 0 < β) (a : Fin 3 → ℤ) :
    (u1BulkOSSpatialShift β hβ a).symm = u1BulkOSSpatialShift β hβ (-a) :=
  osSpatialShift_symm (u1BulkOSSpatialSymmetry β hβ) a

@[simp] theorem u1BulkOSSpatialShift_vacuum {β : ℝ} (hβ : 0 < β) (a : Fin 3 → ℤ) :
    u1BulkOSSpatialShift β hβ a (u1BulkOSVacuum β hβ) = u1BulkOSVacuum β hβ :=
  osSpatialShift_vacuum (u1BulkOSSpatialSymmetry β hβ) a

theorem u1BulkOSSpatialShift_comm_transfer {β : ℝ} (hβ : 0 < β) (a : Fin 3 → ℤ) (t : ℕ)
    (v : U1BulkOSHilbert β hβ) :
    u1BulkOSSpatialShift β hβ a (u1BulkOSTransfer β hβ t v) =
      u1BulkOSTransfer β hβ t (u1BulkOSSpatialShift β hβ a v) :=
  osSpatialShift_comm_transferOp (u1BulkOSSpatialSymmetry β hβ) a t v

theorem u1BulkOSSpatialShift_embed {β : ℝ} (hβ : 0 < β) (a : Fin 3 → ℤ) (F : U1PosTimeObs) :
    u1BulkOSSpatialShift β hβ a (u1BulkOSEmbed β hβ F) =
      u1BulkOSEmbed β hβ (u1PosSpatialShift a F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, ihx, ihy]
  | single J c =>
    have hSh : u1PosSpatialShift a (AddMonoidAlgebra.single J c) =
        AddMonoidAlgebra.single (posSpatialShiftCurrent a J) c := by simp [u1PosSpatialShift]
    change osSpatialShift (u1BulkOSSpatialSymmetry β hβ) a
        (osEmbed (u1OSKernelData β hβ) (AddMonoidAlgebra.single J c).coeff) =
      osEmbed (u1OSKernelData β hβ) (u1PosSpatialShift a (AddMonoidAlgebra.single J c)).coeff
    rw [hSh, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      osSpatialShift_osEmbed, osSpatialShiftLin_single]; rfl

theorem u1LinkMidOSSpatialShift_zero {β : ℝ} (hβ : 0 < β) :
    u1LinkMidOSSpatialShift β hβ 0 = LinearIsometryEquiv.refl ℂ (U1LinkMidOSHilbert β hβ) :=
  osSpatialShift_zero (u1LinkMidOSSpatialSymmetry β hβ)

theorem u1LinkMidOSSpatialShift_add {β : ℝ} (hβ : 0 < β) (a b : Fin 3 → ℤ)
    (v : U1LinkMidOSHilbert β hβ) :
    u1LinkMidOSSpatialShift β hβ (a + b) v =
      u1LinkMidOSSpatialShift β hβ a (u1LinkMidOSSpatialShift β hβ b v) :=
  osSpatialShift_add (u1LinkMidOSSpatialSymmetry β hβ) a b v

theorem u1LinkMidOSSpatialShift_symm {β : ℝ} (hβ : 0 < β) (a : Fin 3 → ℤ) :
    (u1LinkMidOSSpatialShift β hβ a).symm = u1LinkMidOSSpatialShift β hβ (-a) :=
  osSpatialShift_symm (u1LinkMidOSSpatialSymmetry β hβ) a

@[simp] theorem u1LinkMidOSSpatialShift_vacuum {β : ℝ} (hβ : 0 < β) (a : Fin 3 → ℤ) :
    u1LinkMidOSSpatialShift β hβ a (u1LinkMidOSVacuum β hβ) = u1LinkMidOSVacuum β hβ :=
  osSpatialShift_vacuum (u1LinkMidOSSpatialSymmetry β hβ) a

theorem u1LinkMidOSSpatialShift_comm_transfer {β : ℝ} (hβ : 0 < β) (a : Fin 3 → ℤ) (t : ℕ)
    (v : U1LinkMidOSHilbert β hβ) :
    u1LinkMidOSSpatialShift β hβ a (u1LinkMidOSTransfer β hβ t v) =
      u1LinkMidOSTransfer β hβ t (u1LinkMidOSSpatialShift β hβ a v) :=
  osSpatialShift_comm_transferOp (u1LinkMidOSSpatialSymmetry β hβ) a t v

theorem u1LinkMidContraction_comm_spatialShift {β : ℝ} (hβ : 0 < β) (a : Fin 3 → ℤ)
    (v : U1BulkOSHilbert β hβ) :
    u1LinkMidOSSpatialShift β hβ a (u1LinkMidContraction β hβ v) =
      u1LinkMidContraction β hβ (u1BulkOSSpatialShift β hβ a v) :=
  osLinkMidContraction_comm_spatialShift (u1BulkOSSpatialSymmetry β hβ) (u1LinkMidBridge β hβ)
    (u1LinkMidOSSpatialSymmetry β hβ) (fun s J => Subtype.ext (by
      change translateCurrent (timeShiftVecZ4 1) (translateCurrent (spatialShiftVecZ4 s) J.1) =
        translateCurrent (spatialShiftVecZ4 s) (translateCurrent (timeShiftVecZ4 1) J.1)
      rw [← translateCurrent_add, ← translateCurrent_add, add_comm])) a v

end U1SpatialUnitaries

end
end SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
