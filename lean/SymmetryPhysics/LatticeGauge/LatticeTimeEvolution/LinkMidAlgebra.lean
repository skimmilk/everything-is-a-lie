/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.Z2LocalAlgebra

/-!
# Link-Midpoint Reflection Across `t = 1/2` & Strictly Positive-Time Local Algebras on `ℤ⁴`

Defines Euclidean link-midpoint time reflection `Θ_{1/2}` across the hyperplane `t = 1/2`
(`t ↦ 1 - t` on vertices; temporal links at `t = 0` map to themselves with reversed orientation)
and the strictly positive-time (`t ≥ 1`) local gauge-invariant observable algebras for both
4D pure `ℤ₂` Wilson and 4D compact `U(1)` Villain lattice gauge theories:

1. **Ambient `ℤ⁴` Link-Midpoint Geometry (`linkMidReflectSiteZ4`, `linkMidReflectLinkZ4`):**
   Satisfies exact involutivity, time-translation intertwining `r_{1/2}(τ_k e) = τ_{-k}(r_{1/2} e)`,
   and the exact shift relation `r_{1/2}(e) = τ_1(r_0(e))` linking link-midpoint reflection across
   `t = 1/2` to site-plane reflection across `t = 0`.
2. **Exact Geometric Intertwining `Θ_{1/2}(τ_1 F) = Θ_0(F)`:**
   Proved on both `Z2LocalObs` (`z2ObsLinkMidReflect_translate_one`) and `U1LocalObs`
   (`u1ObsLinkMidReflect_translate_one`), as well as on the positive-time to strictly-positive-time
   shift embeddings `z2PosObsToStrictPos` and `u1PosObsToStrictPos`.
3. **Strictly Positive-Time (`t ≥ 1`) Subalgebras (`Z2StrictPosTimeObs`, `U1StrictPosTimeObs`):**
   Closed mod-2 1-chains and closed integer 1-currents supported on links with `t ≥ 1`, equipped
   with forward Euclidean time shifts `t ↦ t + k` and canonical shift maps from `t ≥ 0` observables.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

open scoped BigOperators
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. Ambient `ℤ⁴` Link-Midpoint Reflection Across `t = 1/2` -/

/-- Link-midpoint reflection `t ↦ 1 - t` on `ℤ⁴` vertices across the hyperplane `t = 1/2`. -/
def linkMidReflectSiteZ4 (v : SiteZ4) : SiteZ4 := Function.update v 3 (1 - v 3)

@[simp] lemma linkMidReflectSiteZ4_three (v : SiteZ4) :
    linkMidReflectSiteZ4 v 3 = 1 - v 3 := Function.update_self 3 _ v

@[simp] lemma linkMidReflectSiteZ4_ne (v : SiteZ4) {ρ : Fin 4} (h : ρ ≠ 3) :
    linkMidReflectSiteZ4 v ρ = v ρ := Function.update_of_ne h _ v

@[simp] lemma linkMidReflectSiteZ4_invol (v : SiteZ4) :
    linkMidReflectSiteZ4 (linkMidReflectSiteZ4 v) = v := by
  funext ρ; by_cases h : ρ = 3
  · subst h; simp
  · simp [h]

/-- Link-midpoint reflection across `t = 1/2` on oriented `ℤ⁴` links:
spatial links (`μ ≠ 3`) reflect via `t ↦ 1 - t`;
temporal links (`μ = 3`) reflect via `t ↦ -t` (fixing `t = 0` temporal links as unoriented edges). -/
def linkMidReflectLinkZ4 (e : LinkZ4) : LinkZ4 :=
  if e.1 = 3 then (3, Function.update e.2 3 (-e.2 3))
  else (e.1, linkMidReflectSiteZ4 e.2)

@[simp] lemma linkMidReflectLinkZ4_fst (e : LinkZ4) :
    (linkMidReflectLinkZ4 e).1 = e.1 := by
  unfold linkMidReflectLinkZ4; split_ifs with h <;> simp [h]

@[simp] lemma linkMidReflectLinkZ4_invol (e : LinkZ4) :
    linkMidReflectLinkZ4 (linkMidReflectLinkZ4 e) = e := by
  rcases e with ⟨μ, v⟩
  by_cases h : μ = 3
  · subst h; unfold linkMidReflectLinkZ4; simp only [↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ; simp
    · simp [hρ]
  · unfold linkMidReflectLinkZ4; simp [h]

/-- Link-midpoint reflection as an involutive bijection `LinkZ4 ≃ LinkZ4`. -/
def linkMidReflectLinkZ4Equiv : LinkZ4 ≃ LinkZ4 where
  toFun := linkMidReflectLinkZ4
  invFun := linkMidReflectLinkZ4
  left_inv := linkMidReflectLinkZ4_invol
  right_inv := linkMidReflectLinkZ4_invol

lemma linkMidReflectLinkZ4_eq_trans_sitePlane (e : LinkZ4) :
    linkMidReflectLinkZ4 e = transLinkZ4Equiv (timeShiftVecZ4 1) (sitePlaneReflectLinkZ4 e) := by
  rcases e with ⟨μ, v⟩
  by_cases h : μ = 3
  · subst h
    simp only [linkMidReflectLinkZ4, sitePlaneReflectLinkZ4, transLinkZ4Equiv_apply, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ; simp [transSiteZ4, timeShiftVecZ4]
    · simp [transSiteZ4, timeShiftVecZ4, hρ]
  · simp only [linkMidReflectLinkZ4, sitePlaneReflectLinkZ4, transLinkZ4Equiv_apply, h, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ; simp [transSiteZ4, timeShiftVecZ4]; ring
    · simp [transSiteZ4, timeShiftVecZ4, hρ]

lemma trans_neg_one_linkMidReflectLinkZ4 (e : LinkZ4) :
    (transLinkZ4Equiv (timeShiftVecZ4 1)).symm (linkMidReflectLinkZ4 e) =
      sitePlaneReflectLinkZ4 e := by
  rw [linkMidReflectLinkZ4_eq_trans_sitePlane, Equiv.symm_apply_apply]

lemma linkMidReflectLinkZ4_trans_time (k : ℤ) (e : LinkZ4) :
    linkMidReflectLinkZ4 (transLinkZ4Equiv (timeShiftVecZ4 k) e) =
      transLinkZ4Equiv (timeShiftVecZ4 (-k)) (linkMidReflectLinkZ4 e) := by
  rcases e with ⟨μ, v⟩
  by_cases h : μ = 3
  · subst h
    simp only [transLinkZ4Equiv_apply, linkMidReflectLinkZ4, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ; simp [transSiteZ4, timeShiftVecZ4]; ring
    · simp [transSiteZ4, timeShiftVecZ4, hρ]
  · simp only [transLinkZ4Equiv_apply, linkMidReflectLinkZ4, h, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ; simp [transSiteZ4, timeShiftVecZ4]; ring
    · simp [transSiteZ4, timeShiftVecZ4, hρ]

@[simp] lemma sitePlaneReflectSign_linkMidReflect (e : LinkZ4) :
    sitePlaneReflectSign (linkMidReflectLinkZ4 e) = sitePlaneReflectSign e := by
  simp [sitePlaneReflectSign]

/-! ### 2. `ℤ₂` Link-Midpoint Reflection & Strictly Positive-Time (`t ≥ 1`) Algebra -/

/-- Raw link-midpoint reflection across `t = 1/2` on `ChainZ2Z4`. -/
def linkMidReflectChainZ2Raw : ChainZ2Z4 →+ ChainZ2Z4 :=
  Finsupp.mapDomain.addMonoidHom linkMidReflectLinkZ4Equiv

@[simp] lemma linkMidReflectChainZ2Raw_apply (J : ChainZ2Z4) (e : LinkZ4) :
    linkMidReflectChainZ2Raw J e = J (linkMidReflectLinkZ4 e) := by
  unfold linkMidReflectChainZ2Raw
  change Finsupp.mapDomain linkMidReflectLinkZ4Equiv J e = _
  rw [show e = linkMidReflectLinkZ4Equiv (linkMidReflectLinkZ4 e) from
    (linkMidReflectLinkZ4_invol e).symm,
    Finsupp.mapDomain_apply linkMidReflectLinkZ4Equiv.injective]
  simp [linkMidReflectLinkZ4Equiv]

lemma linkMidReflectChainZ2Raw_eq_trans_sitePlane (J : ChainZ2Z4) :
    linkMidReflectChainZ2Raw J = transChainZ2Raw (timeShiftVecZ4 1) (sitePlaneReflectChainZ2Raw J) := by
  ext e
  simp only [linkMidReflectChainZ2Raw_apply, transChainZ2Raw_apply, sitePlaneReflectChainZ2Raw_apply]
  have hInv : (transLinkZ4Equiv (timeShiftVecZ4 1)).symm e =
      transLinkZ4Equiv (timeShiftVecZ4 (-1)) e := by
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3 <;> simp [transLinkZ4Equiv, transSiteZ4, timeShiftVecZ4, hρ]
  rw [hInv, sitePlaneReflectLinkZ4_trans_time, neg_neg, ← linkMidReflectLinkZ4_eq_trans_sitePlane]

/-- Link-midpoint time reflection across `t = 1/2` on `ClosedChainZ2`. -/
def linkMidReflectChainZ2 : ClosedChainZ2 →+ ClosedChainZ2 where
  toFun J := ⟨linkMidReflectChainZ2Raw J.1, fun v => by
    rw [linkMidReflectChainZ2Raw_eq_trans_sitePlane, divChainZ2_transChainZ2Raw,
      divChainZ2_sitePlaneReflectChainZ2Raw, J.2]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' J₁ J₂ := Subtype.ext (map_add _ J₁.1 J₂.1)

@[simp] lemma linkMidReflectChainZ2_invol (J : ClosedChainZ2) :
    linkMidReflectChainZ2 (linkMidReflectChainZ2 J) = J := by
  apply Subtype.ext; ext e; simp [linkMidReflectChainZ2]

lemma linkMidReflectChainZ2_eq_translate_sitePlane (J : ClosedChainZ2) :
    linkMidReflectChainZ2 J = translateChainZ2 (timeShiftVecZ4 1) (sitePlaneReflectChainZ2 J) :=
  Subtype.ext (linkMidReflectChainZ2Raw_eq_trans_sitePlane J.1)

/-- Exact geometric identity `Θ_{1/2}(τ_1 J) = Θ_0(J)` on `ClosedChainZ2`. -/
theorem linkMidReflectChainZ2_translate_one (J : ClosedChainZ2) :
    linkMidReflectChainZ2 (translateChainZ2 (timeShiftVecZ4 1) J) = sitePlaneReflectChainZ2 J := by
  apply Subtype.ext; ext e
  simp only [linkMidReflectChainZ2, translateChainZ2, sitePlaneReflectChainZ2,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, linkMidReflectChainZ2Raw_apply, transChainZ2Raw_apply,
    sitePlaneReflectChainZ2Raw_apply, trans_neg_one_linkMidReflectLinkZ4]

lemma linkMidReflectChainZ2_translate_time (k : ℤ) (J : ClosedChainZ2) :
    linkMidReflectChainZ2 (translateChainZ2 (timeShiftVecZ4 k) J) =
      translateChainZ2 (timeShiftVecZ4 (-k)) (linkMidReflectChainZ2 J) := by
  apply Subtype.ext; ext e
  simp only [linkMidReflectChainZ2, translateChainZ2, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    linkMidReflectChainZ2Raw_apply, transChainZ2Raw_apply]
  have hNeg : -timeShiftVecZ4 k = timeShiftVecZ4 (-k) := funext fun ρ => by
    by_cases hρ : ρ = 3 <;> simp [timeShiftVecZ4, hρ]
  have hNeg' : -timeShiftVecZ4 (-k) = timeShiftVecZ4 k := funext fun ρ => by
    by_cases hρ : ρ = 3 <;> simp [timeShiftVecZ4, hρ]
  have h1 : (transLinkZ4Equiv (timeShiftVecZ4 k)).symm (linkMidReflectLinkZ4 e) =
      transLinkZ4Equiv (timeShiftVecZ4 (-k)) (linkMidReflectLinkZ4 e) := by
    simp [transLinkZ4Equiv, hNeg]
  have h2 : (transLinkZ4Equiv (timeShiftVecZ4 (-k))).symm e =
      transLinkZ4Equiv (timeShiftVecZ4 k) e := by
    simp [transLinkZ4Equiv, hNeg']
  rw [h1, h2, linkMidReflectLinkZ4_trans_time]

/-- Antilinear **link-midpoint Euclidean time reflection across `t = 1/2`** on `Z2LocalObs`. -/
def z2ObsLinkMidReflect : Z2LocalObs →ₗ⋆[ℂ] Z2LocalObs :=
  groupAlgAntiInvol linkMidReflectChainZ2

@[simp] lemma z2ObsLinkMidReflect_wilson (J : ClosedChainZ2) :
    z2ObsLinkMidReflect (z2WilsonObs J) = z2WilsonObs (linkMidReflectChainZ2 J) := by
  simp [z2ObsLinkMidReflect, z2WilsonObs]

lemma z2ObsLinkMidReflect_invol (F : Z2LocalObs) :
    z2ObsLinkMidReflect (z2ObsLinkMidReflect F) = F :=
  groupAlgAntiInvol_invol _ linkMidReflectChainZ2_invol F

lemma z2ObsLinkMidReflect_mul (F G : Z2LocalObs) :
    z2ObsLinkMidReflect (F * G) = z2ObsLinkMidReflect F * z2ObsLinkMidReflect G :=
  groupAlgAntiInvol_mul _ F G

/-- **Exact geometric identity `Θ_{1/2}(τ_1 F) = Θ_0(F)` on `Z2LocalObs`.** -/
theorem z2ObsLinkMidReflect_translate_one (F : Z2LocalObs) :
    z2ObsLinkMidReflect (z2ObsTranslate (timeShiftVecZ4 1) F) = z2ObsSitePlaneReflect F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
  | single J c =>
    have hT : z2ObsTranslate (timeShiftVecZ4 1) (AddMonoidAlgebra.single J c) =
        AddMonoidAlgebra.single (translateChainZ2 (timeShiftVecZ4 1) J) c := by
      simp [z2ObsTranslate]
    rw [hT, z2ObsLinkMidReflect, z2ObsSitePlaneReflect, groupAlgAntiInvol_single,
      groupAlgAntiInvol_single, linkMidReflectChainZ2_translate_one]

/-- Strictly positive-time closed mod-2 1-chains (all link endpoints at `t ≥ 1`). -/
def StrictPosTimeClosedChainZ2 : AddSubgroup ClosedChainZ2 where
  carrier := { J | ∀ e ∈ J.1.support, 1 ≤ e.2 3 }
  zero_mem' := by intro e he; simp at he
  add_mem' := fun h₁ h₂ e he => by
    rcases Finset.mem_union.mp (Finsupp.support_add he) with h | h
    · exact h₁ e h
    · exact h₂ e h
  neg_mem' := fun h e he => h e (by simpa using he)

/-- Forward Euclidean time shift `t ↦ t + k` (`k : ℕ`) on strictly positive-time mod-2 chains. -/
def strictPosTimeShiftChainZ2 (k : ℕ) :
    StrictPosTimeClosedChainZ2 →+ StrictPosTimeClosedChainZ2 where
  toFun J := ⟨translateChainZ2 (timeShiftVecZ4 (k : ℤ)) J.1, fun e he => by
    have hne : (translateChainZ2 (timeShiftVecZ4 (k : ℤ)) J.1).1 e ≠ 0 :=
      Finsupp.mem_support_iff.mp he
    simp only [translateChainZ2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, transChainZ2Raw_apply] at hne
    have hPos := J.2 _ (Finsupp.mem_support_iff.mpr hne)
    simp only [transLinkZ4Equiv, Equiv.coe_fn_symm_mk, transSiteZ4, Pi.neg_apply,
      timeShiftVecZ4, ↓reduceIte] at hPos
    omega⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' J₁ J₂ := Subtype.ext (map_add _ J₁.1 J₂.1)

lemma strictPosTimeShiftChainZ2_zero (J : StrictPosTimeClosedChainZ2) :
    strictPosTimeShiftChainZ2 0 J = J := by
  apply Subtype.ext; change translateChainZ2 (timeShiftVecZ4 0) J.1 = J.1
  rw [timeShiftVecZ4_zero, translateChainZ2_zero]

lemma strictPosTimeShiftChainZ2_add (s t : ℕ) (J : StrictPosTimeClosedChainZ2) :
    strictPosTimeShiftChainZ2 (s + t) J =
      strictPosTimeShiftChainZ2 s (strictPosTimeShiftChainZ2 t J) := by
  apply Subtype.ext
  change translateChainZ2 (timeShiftVecZ4 ((s + t : ℕ) : ℤ)) J.1 =
    translateChainZ2 (timeShiftVecZ4 (s : ℤ)) (translateChainZ2 (timeShiftVecZ4 (t : ℤ)) J.1)
  rw [← translateChainZ2_add]
  have hVec : timeShiftVecZ4 ((s + t : ℕ) : ℤ) =
      timeShiftVecZ4 (s : ℤ) + timeShiftVecZ4 (t : ℤ) :=
    funext fun ρ => by by_cases hρ : ρ = 3 <;> simp [timeShiftVecZ4, hρ]
  rw [hVec]

/-- One-step shift `τ_1 : PosTimeClosedChainZ2 →+ StrictPosTimeClosedChainZ2`. -/
def z2PosToStrictPos : PosTimeClosedChainZ2 →+ StrictPosTimeClosedChainZ2 where
  toFun J := ⟨translateChainZ2 (timeShiftVecZ4 1) J.1, fun e he => by
    have hne : (translateChainZ2 (timeShiftVecZ4 1) J.1).1 e ≠ 0 :=
      Finsupp.mem_support_iff.mp he
    simp only [translateChainZ2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, transChainZ2Raw_apply] at hne
    have hPos := J.2 _ (Finsupp.mem_support_iff.mpr hne)
    simp only [transLinkZ4Equiv, Equiv.coe_fn_symm_mk, transSiteZ4, Pi.neg_apply,
      timeShiftVecZ4, ↓reduceIte] at hPos
    omega⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' J₁ J₂ := Subtype.ext (map_add _ J₁.1 J₂.1)

lemma z2PosToStrictPos_shift (k : ℕ) (J : PosTimeClosedChainZ2) :
    z2PosToStrictPos (posTimeShiftChainZ2 k J) =
      strictPosTimeShiftChainZ2 k (z2PosToStrictPos J) := by
  apply Subtype.ext
  change translateChainZ2 (timeShiftVecZ4 1) (translateChainZ2 (timeShiftVecZ4 (k : ℤ)) J.1) =
    translateChainZ2 (timeShiftVecZ4 (k : ℤ)) (translateChainZ2 (timeShiftVecZ4 1) J.1)
  rw [← translateChainZ2_add, ← translateChainZ2_add, add_comm]

/-- Strictly positive-time (`t ≥ 1`) local gauge-invariant observable algebra for 4D pure `ℤ₂`. -/
abbrev Z2StrictPosTimeObs := AddMonoidAlgebra ℂ StrictPosTimeClosedChainZ2

/-- Canonical injective algebra homomorphism `Z2StrictPosTimeObs →ₐ[ℂ] Z2LocalObs`. -/
def z2StrictPosToLocal : Z2StrictPosTimeObs →ₐ[ℂ] Z2LocalObs :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ StrictPosTimeClosedChainZ2.subtype

/-- Forward Euclidean time shift `t ↦ t + k` on `Z2StrictPosTimeObs`. -/
def z2StrictPosTimeShift (k : ℕ) : Z2StrictPosTimeObs →ₐ[ℂ] Z2StrictPosTimeObs :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (strictPosTimeShiftChainZ2 k)

/-- One-step time-shift homomorphism `τ_1 : Z2PosTimeObs →ₐ[ℂ] Z2StrictPosTimeObs`. -/
def z2PosObsToStrictPos : Z2PosTimeObs →ₐ[ℂ] Z2StrictPosTimeObs :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ z2PosToStrictPos

lemma z2StrictPosToLocal_posToStrict (F : Z2PosTimeObs) :
    z2StrictPosToLocal (z2PosObsToStrictPos F) = z2PosToLocal (z2PosTimeShift 1 F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
  | single J c =>
    simp only [z2PosObsToStrictPos, z2StrictPosToLocal, z2PosToLocal, z2PosTimeShift,
      AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl

lemma z2PosToLocal_timeShift_one (F : Z2PosTimeObs) :
    z2PosToLocal (z2PosTimeShift 1 F) = z2ObsTranslate (timeShiftVecZ4 1) (z2PosToLocal F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
  | single J c =>
    simp only [z2PosToLocal, z2PosTimeShift, z2ObsTranslate,
      AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl

/-- Exact geometric identity `Θ_{1/2}(τ_1 F) = Θ_0(F)` for every `t ≥ 0` observable `F : Z2PosTimeObs`. -/
theorem z2ObsLinkMidReflect_posTimeShift_one (F : Z2PosTimeObs) :
    z2ObsLinkMidReflect (z2StrictPosToLocal (z2PosObsToStrictPos F)) =
      z2ObsSitePlaneReflect (z2PosToLocal F) := by
  rw [z2StrictPosToLocal_posToStrict, z2PosToLocal_timeShift_one, z2ObsLinkMidReflect_translate_one]

/-! ### 3. `U(1)` Link-Midpoint Reflection & Strictly Positive-Time (`t ≥ 1`) Algebra -/

/-- Raw link-midpoint reflection across `t = 1/2` on `CurrentZ4`:
`(Θ_{1/2} J)(e) = sitePlaneReflectSign e * J(r_{1/2}(e))`. -/
def linkMidReflectCurrentRaw (J : CurrentZ4) : CurrentZ4 :=
  let K : CurrentZ4 := Finsupp.equivMapDomain linkMidReflectLinkZ4Equiv J
  Finsupp.onFinset K.support (fun e => sitePlaneReflectSign e * K e) fun e he => by
    by_contra hNot
    exact he (by simp [Finsupp.notMem_support_iff.mp hNot])

@[simp] lemma linkMidReflectCurrentRaw_apply (J : CurrentZ4) (e : LinkZ4) :
    linkMidReflectCurrentRaw J e = sitePlaneReflectSign e * J (linkMidReflectLinkZ4 e) := by
  unfold linkMidReflectCurrentRaw
  simp only [Finsupp.onFinset_apply, Finsupp.equivMapDomain_apply]
  rfl

lemma linkMidReflectCurrentRaw_zero : linkMidReflectCurrentRaw 0 = 0 := by ext e; simp

lemma linkMidReflectCurrentRaw_add (J₁ J₂ : CurrentZ4) :
    linkMidReflectCurrentRaw (J₁ + J₂) =
      linkMidReflectCurrentRaw J₁ + linkMidReflectCurrentRaw J₂ := by ext e; simp [mul_add]

lemma linkMidReflectCurrentRaw_invol (J : CurrentZ4) :
    linkMidReflectCurrentRaw (linkMidReflectCurrentRaw J) = J := by
  ext e
  simp only [linkMidReflectCurrentRaw_apply, sitePlaneReflectSign_linkMidReflect,
    linkMidReflectLinkZ4_invol, ← mul_assoc, sitePlaneReflectSign_mul_self, one_mul]

lemma linkMidReflectCurrentRaw_eq_trans_sitePlane (J : CurrentZ4) :
    linkMidReflectCurrentRaw J = transCurrentRaw (timeShiftVecZ4 1) (sitePlaneReflectCurrentRaw J) := by
  ext e
  simp only [linkMidReflectCurrentRaw_apply, transCurrentRaw_apply, sitePlaneReflectCurrentRaw_apply]
  have hSign : sitePlaneReflectSign ((transLinkZ4Equiv (timeShiftVecZ4 1)).symm e) =
      sitePlaneReflectSign e := rfl
  have hInv : (transLinkZ4Equiv (timeShiftVecZ4 1)).symm e =
      transLinkZ4Equiv (timeShiftVecZ4 (-1)) e := by
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3 <;> simp [transLinkZ4Equiv, transSiteZ4, timeShiftVecZ4, hρ]
  rw [hSign, hInv, sitePlaneReflectLinkZ4_trans_time, neg_neg,
    ← linkMidReflectLinkZ4_eq_trans_sitePlane]

/-- Link-midpoint time reflection across `t = 1/2` on `ClosedCurrentZ4`. -/
def linkMidReflectCurrent : ClosedCurrentZ4 →+ ClosedCurrentZ4 where
  toFun J := ⟨linkMidReflectCurrentRaw J.1, fun v => by
    rw [linkMidReflectCurrentRaw_eq_trans_sitePlane, divCurrentZ4_transCurrentRaw,
      divCurrentZ4_sitePlaneReflectCurrentRaw, J.2, neg_zero]⟩
  map_zero' := Subtype.ext linkMidReflectCurrentRaw_zero
  map_add' J₁ J₂ := Subtype.ext (linkMidReflectCurrentRaw_add J₁.1 J₂.1)

@[simp] lemma linkMidReflectCurrent_invol (J : ClosedCurrentZ4) :
    linkMidReflectCurrent (linkMidReflectCurrent J) = J :=
  Subtype.ext (linkMidReflectCurrentRaw_invol J.1)

lemma linkMidReflectCurrent_eq_translate_sitePlane (J : ClosedCurrentZ4) :
    linkMidReflectCurrent J = translateCurrent (timeShiftVecZ4 1) (sitePlaneReflectCurrent J) :=
  Subtype.ext (linkMidReflectCurrentRaw_eq_trans_sitePlane J.1)

/-- Exact geometric identity `Θ_{1/2}(τ_1 J) = Θ_0(J)` on `ClosedCurrentZ4`. -/
theorem linkMidReflectCurrent_translate_one (J : ClosedCurrentZ4) :
    linkMidReflectCurrent (translateCurrent (timeShiftVecZ4 1) J) = sitePlaneReflectCurrent J := by
  apply Subtype.ext; ext e
  simp only [linkMidReflectCurrent, translateCurrent, sitePlaneReflectCurrent,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, linkMidReflectCurrentRaw_apply, transCurrentRaw_apply,
    sitePlaneReflectCurrentRaw_apply, trans_neg_one_linkMidReflectLinkZ4]

lemma linkMidReflectCurrent_translate_time (k : ℤ) (J : ClosedCurrentZ4) :
    linkMidReflectCurrent (translateCurrent (timeShiftVecZ4 k) J) =
      translateCurrent (timeShiftVecZ4 (-k)) (linkMidReflectCurrent J) := by
  apply Subtype.ext; ext e
  simp only [linkMidReflectCurrent, translateCurrent, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    linkMidReflectCurrentRaw_apply, transCurrentRaw_apply]
  have hSign : sitePlaneReflectSign ((transLinkZ4Equiv (timeShiftVecZ4 (-k))).symm e) =
      sitePlaneReflectSign e := rfl
  have hNeg : -timeShiftVecZ4 k = timeShiftVecZ4 (-k) := funext fun ρ => by
    by_cases hρ : ρ = 3 <;> simp [timeShiftVecZ4, hρ]
  have hNeg' : -timeShiftVecZ4 (-k) = timeShiftVecZ4 k := funext fun ρ => by
    by_cases hρ : ρ = 3 <;> simp [timeShiftVecZ4, hρ]
  have h1 : (transLinkZ4Equiv (timeShiftVecZ4 k)).symm (linkMidReflectLinkZ4 e) =
      transLinkZ4Equiv (timeShiftVecZ4 (-k)) (linkMidReflectLinkZ4 e) := by
    simp [transLinkZ4Equiv, hNeg]
  have h2 : (transLinkZ4Equiv (timeShiftVecZ4 (-k))).symm e =
      transLinkZ4Equiv (timeShiftVecZ4 k) e := by
    simp [transLinkZ4Equiv, hNeg']
  rw [hSign, h1, h2, linkMidReflectLinkZ4_trans_time]

/-- Antilinear **link-midpoint Euclidean time reflection across `t = 1/2`** on `U1LocalObs`. -/
def u1ObsLinkMidReflect : U1LocalObs →ₗ⋆[ℂ] U1LocalObs :=
  groupAlgAntiInvol linkMidReflectCurrent

@[simp] lemma u1ObsLinkMidReflect_wilson (J : ClosedCurrentZ4) :
    u1ObsLinkMidReflect (u1WilsonObs J) = u1WilsonObs (linkMidReflectCurrent J) := by
  simp [u1ObsLinkMidReflect, u1WilsonObs]

lemma u1ObsLinkMidReflect_invol (F : U1LocalObs) :
    u1ObsLinkMidReflect (u1ObsLinkMidReflect F) = F :=
  groupAlgAntiInvol_invol _ linkMidReflectCurrent_invol F

lemma u1ObsLinkMidReflect_mul (F G : U1LocalObs) :
    u1ObsLinkMidReflect (F * G) = u1ObsLinkMidReflect F * u1ObsLinkMidReflect G :=
  groupAlgAntiInvol_mul _ F G

/-- **Exact geometric identity `Θ_{1/2}(τ_1 F) = Θ_0(F)` on `U1LocalObs`.** -/
theorem u1ObsLinkMidReflect_translate_one (F : U1LocalObs) :
    u1ObsLinkMidReflect (u1ObsTranslate (timeShiftVecZ4 1) F) = u1ObsSitePlaneReflect F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
  | single J c =>
    have hT : u1ObsTranslate (timeShiftVecZ4 1) (AddMonoidAlgebra.single J c) =
        AddMonoidAlgebra.single (translateCurrent (timeShiftVecZ4 1) J) c := by
      simp [u1ObsTranslate]
    rw [hT, u1ObsLinkMidReflect, u1ObsSitePlaneReflect, groupAlgAntiInvol_single,
      groupAlgAntiInvol_single, linkMidReflectCurrent_translate_one]

/-- Strictly positive-time closed integer 1-currents (all link endpoints at `t ≥ 1`). -/
def StrictPosTimeClosedCurrentZ4 : AddSubgroup ClosedCurrentZ4 where
  carrier := { J | ∀ e ∈ J.1.support, 1 ≤ e.2 3 }
  zero_mem' := by intro e he; simp at he
  add_mem' := fun h₁ h₂ e he => by
    rcases Finset.mem_union.mp (Finsupp.support_add he) with h | h
    · exact h₁ e h
    · exact h₂ e h
  neg_mem' := fun h e he => h e (by simpa using he)

/-- Forward Euclidean time shift `t ↦ t + k` (`k : ℕ`) on strictly positive-time closed currents. -/
def strictPosTimeShiftCurrent (k : ℕ) :
    StrictPosTimeClosedCurrentZ4 →+ StrictPosTimeClosedCurrentZ4 where
  toFun J := ⟨translateCurrent (timeShiftVecZ4 (k : ℤ)) J.1, fun e he => by
    have hne : (translateCurrent (timeShiftVecZ4 (k : ℤ)) J.1).1 e ≠ 0 :=
      Finsupp.mem_support_iff.mp he
    simp only [translateCurrent, AddMonoidHom.coe_mk, ZeroHom.coe_mk, transCurrentRaw_apply] at hne
    have hPos := J.2 _ (Finsupp.mem_support_iff.mpr hne)
    simp only [transLinkZ4Equiv, Equiv.coe_fn_symm_mk, transSiteZ4, Pi.neg_apply,
      timeShiftVecZ4, ↓reduceIte] at hPos
    omega⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' J₁ J₂ := Subtype.ext (map_add _ J₁.1 J₂.1)

lemma strictPosTimeShiftCurrent_zero (J : StrictPosTimeClosedCurrentZ4) :
    strictPosTimeShiftCurrent 0 J = J := by
  apply Subtype.ext; change translateCurrent (timeShiftVecZ4 0) J.1 = J.1
  rw [timeShiftVecZ4_zero, translateCurrent_zero]

lemma strictPosTimeShiftCurrent_add (s t : ℕ) (J : StrictPosTimeClosedCurrentZ4) :
    strictPosTimeShiftCurrent (s + t) J =
      strictPosTimeShiftCurrent s (strictPosTimeShiftCurrent t J) := by
  apply Subtype.ext
  change translateCurrent (timeShiftVecZ4 ((s + t : ℕ) : ℤ)) J.1 =
    translateCurrent (timeShiftVecZ4 (s : ℤ)) (translateCurrent (timeShiftVecZ4 (t : ℤ)) J.1)
  rw [← translateCurrent_add]
  have hVec : timeShiftVecZ4 ((s + t : ℕ) : ℤ) =
      timeShiftVecZ4 (s : ℤ) + timeShiftVecZ4 (t : ℤ) :=
    funext fun ρ => by by_cases hρ : ρ = 3 <;> simp [timeShiftVecZ4, hρ]
  rw [hVec]

/-- One-step shift `τ_1 : PosTimeClosedCurrentZ4 →+ StrictPosTimeClosedCurrentZ4`. -/
def u1PosToStrictPos : PosTimeClosedCurrentZ4 →+ StrictPosTimeClosedCurrentZ4 where
  toFun J := ⟨translateCurrent (timeShiftVecZ4 1) J.1, fun e he => by
    have hne : (translateCurrent (timeShiftVecZ4 1) J.1).1 e ≠ 0 :=
      Finsupp.mem_support_iff.mp he
    simp only [translateCurrent, AddMonoidHom.coe_mk, ZeroHom.coe_mk, transCurrentRaw_apply] at hne
    have hPos := J.2 _ (Finsupp.mem_support_iff.mpr hne)
    simp only [transLinkZ4Equiv, Equiv.coe_fn_symm_mk, transSiteZ4, Pi.neg_apply,
      timeShiftVecZ4, ↓reduceIte] at hPos
    omega⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' J₁ J₂ := Subtype.ext (map_add _ J₁.1 J₂.1)

lemma u1PosToStrictPos_shift (k : ℕ) (J : PosTimeClosedCurrentZ4) :
    u1PosToStrictPos (posTimeShiftCurrent k J) =
      strictPosTimeShiftCurrent k (u1PosToStrictPos J) := by
  apply Subtype.ext
  change translateCurrent (timeShiftVecZ4 1) (translateCurrent (timeShiftVecZ4 (k : ℤ)) J.1) =
    translateCurrent (timeShiftVecZ4 (k : ℤ)) (translateCurrent (timeShiftVecZ4 1) J.1)
  rw [← translateCurrent_add, ← translateCurrent_add, add_comm]

/-- Strictly positive-time (`t ≥ 1`) local gauge-invariant observable algebra for 4D compact `U(1)`. -/
abbrev U1StrictPosTimeObs := AddMonoidAlgebra ℂ StrictPosTimeClosedCurrentZ4

/-- Canonical injective algebra homomorphism `U1StrictPosTimeObs →ₐ[ℂ] U1LocalObs`. -/
def u1StrictPosToLocal : U1StrictPosTimeObs →ₐ[ℂ] U1LocalObs :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ StrictPosTimeClosedCurrentZ4.subtype

/-- Forward Euclidean time shift `t ↦ t + k` on `U1StrictPosTimeObs`. -/
def u1StrictPosTimeShift (k : ℕ) : U1StrictPosTimeObs →ₐ[ℂ] U1StrictPosTimeObs :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (strictPosTimeShiftCurrent k)

/-- One-step time-shift homomorphism `τ_1 : U1PosTimeObs →ₐ[ℂ] U1StrictPosTimeObs`. -/
def u1PosObsToStrictPos : U1PosTimeObs →ₐ[ℂ] U1StrictPosTimeObs :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ u1PosToStrictPos

lemma u1StrictPosToLocal_posToStrict (F : U1PosTimeObs) :
    u1StrictPosToLocal (u1PosObsToStrictPos F) = u1PosToLocal (u1PosTimeShift 1 F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
  | single J c =>
    simp only [u1PosObsToStrictPos, u1StrictPosToLocal, u1PosToLocal, u1PosTimeShift,
      AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl

lemma u1PosToLocal_timeShift_one (F : U1PosTimeObs) :
    u1PosToLocal (u1PosTimeShift 1 F) = u1ObsTranslate (timeShiftVecZ4 1) (u1PosToLocal F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
  | single J c =>
    simp only [u1PosToLocal, u1PosTimeShift, u1ObsTranslate,
      AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl

/-- Exact geometric identity `Θ_{1/2}(τ_1 F) = Θ_0(F)` for every `t ≥ 0` observable `F : U1PosTimeObs`. -/
theorem u1ObsLinkMidReflect_posTimeShift_one (F : U1PosTimeObs) :
    u1ObsLinkMidReflect (u1StrictPosToLocal (u1PosObsToStrictPos F)) =
      u1ObsSitePlaneReflect (u1PosToLocal F) := by
  rw [u1StrictPosToLocal_posToStrict, u1PosToLocal_timeShift_one, u1ObsLinkMidReflect_translate_one]

end
end SymmetryPhysics.LatticeGauge.LatticeTimeEvolution
