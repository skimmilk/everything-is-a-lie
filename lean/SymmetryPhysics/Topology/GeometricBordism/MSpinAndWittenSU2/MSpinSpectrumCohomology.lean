/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SpectrumCohEval
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinSpectrum
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinCohomology
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.HalfSmashKunneth

/-!
# Spectrum Mod-2 Cohomology of `MSpin` Below Degree `8`

Establishes stability of the sequential transition maps of `mspinSpectrum` in degrees `< 8`
and computes `H^t(mspinSpectrum; 𝔽₂) ≃_𝒜 (𝒜 ⊗_{𝒜(1)} 𝔽₂)_t` for all `t < 8`
(`mspinSpectrumInduceHom`, `mspinSpectrumInduceHom_bijective_below_eight`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Metric Set Function Matrix
open scoped BigOperators TensorProduct Classical

namespace SymmetryPhysics.Topology.GeometricBordism.HPnMSpinCoh

open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.ConeSuspCohomology
open SymmetryPhysics.Topology.GeometricBordism.HalfSmashKunneth
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.MSpinCohomology
open SymmetryPhysics.Topology.GeometricBordism.MSpinSetup
open SymmetryPhysics.Topology.GeometricBordism.MSpinSpec
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ReducedSSetCohomology
open SymmetryPhysics.Topology.GeometricBordism.RelativeSteenrod
open SymmetryPhysics.Topology.GeometricBordism.SingSpectrum
open SymmetryPhysics.Topology.GeometricBordism.SpectrumCohomology
open SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.SteenrodA1Algebra

instance instCompactSpaceSpinB (k N m : ℕ) : CompactSpace (spinStructure k N m).B :=
  instCompactSpacePrincipalClassifyingSpace

instance instCompactSpaceMSpinThetaB (k : ℕ) : CompactSpace (mspinSpectrumData.theta k).B :=
  instCompactSpacePrincipalClassifyingSpace

instance instCompactSpaceStabB {k N : ℕ} (θ : TangentialStructure k N) [CompactSpace θ.B] :
    CompactSpace θ.stabilize.B := inferInstanceAs (CompactSpace θ.B)

instance instCompactSpacePadB {k N M : ℕ} (θ : TangentialStructure k N) [CompactSpace θ.B]
    (hNM : N ≤ M) : CompactSpace (padStructure θ hNM).B := inferInstanceAs (CompactSpace θ.B)

lemma relCohomologyCast_trans {S : SSet.{0}} {A : S.Subcomplex} {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (z : RelCohomology S A a) :
    relCohomologyCast S A h2 (relCohomologyCast S A h1 z) =
      relCohomologyCast S A (h1.trans h2) z := by subst h1; subst h2; rfl

lemma induceSingleVec_eq_actA_unit (A : GradedA1Module) (r q : ℕ)
    (v : a1Compl r) (p : A.carrier q) :
    induceSingleVec A r (Nat.le_add_left r q)
      (v ⊗ₜ[ZMod 2] A.castDeg (Nat.add_sub_cancel q r).symm p) =
      (induceA1ToA A).actA r q v.1 ((induceUnit A).toFun q p) := by
  have hsymm : (steenrodFreeOverA1Equiv (r + 0)).symm
      ⟨v.1.1 * 1, mul_mem_steenrodDeg v.1.2 one_mem_steenrodDeg⟩ =
      fun i => if h : i.1 = 0 then (show r = r + 0 - basisDeg i.1 by rw [h]; simp [basisDeg]) ▸ v else 0 := by
    apply (steenrodFreeOverA1Equiv (r + 0)).injective; rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext
    simp only [steenrodFreeOverA1Equiv, LinearEquiv.ofBijective_apply, a1RightMulMap,
      LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_eq_single (⟨0, by simp [basisDeg]⟩ : { i : Fin 8 // basisDeg i ≤ r + 0 })]
    · simp [a1BasisImg]
    · intro i _ hne; simp [show i.1 ≠ 0 from fun h => hne (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  change _ = induceActA A r q v.1 (induceSingleVec A 0 (Nat.zero_le q) _)
  rw [induceActA_singleVec]; simp only [induceActBlock, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul, hsymm]
  rw [Finset.sum_eq_single (⟨0, by simp [basisDeg]⟩ : { i : Fin 8 // basisDeg i ≤ r + 0 })]
  · simp [basisDeg, GradedA1Module.actBasis, GradedA1Module.castDeg]; rfl
  · intro i _ hne; rw [dif_neg (fun h => hne (Subtype.ext h)), TensorProduct.zero_tmul, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 1. Thom Class Compatibility and `H^*(MSpin; 𝔽₂)` Below Degree `8` -/

private lemma padThomMap_pullback_thomSpaceClass {k N M : ℕ} (θ : TangentialStructure k N)
    [CompactSpace θ.B] (hNM : N ≤ M) :
    topRelCohomologyMap (A := {mthetaBase θ}) (B := {mthetaBase (padStructure θ hNM)})
      (padThomMap θ hNM) (fun _ h => by rw [Set.mem_singleton_iff.mp h]; rfl) (0 + k)
      (mthetaThomClass (padStructure θ hNM)) = mthetaThomClass θ := by
  let lift : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) θ.tautBundle,
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (padStructure θ hNM).tautBundle) :=
    ⟨fun p => Bundle.TotalSpace.mk p.1 ⟨padEuclid hNM p.2.1, padGr_mulVec_padEuclid hNM (θ.map p.1) p.2.1 p.2.2⟩, by
      rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k)) (TautFiber k M)
        (padStructure θ hNM).map).continuous_iff]
      refine (Pullback.continuous_proj _ _ θ.map).prodMk ?_
      rw [(isInducing_tautEmbed k M).continuous_iff]
      have hvec : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) θ.tautBundle => p.2.1) :=
        continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp (Pullback.continuous_lift _ _ θ.map))
      exact ((padStructure θ hNM).map.continuous.comp (Pullback.continuous_proj _ _ θ.map)).prodMk
        ((EuclideanSpace.equiv (Fin M) ℝ).symm.continuous.comp (continuous_pi fun i => by
          by_cases hi : i.1 < N
          · exact ((EuclideanSpace.proj ⟨i.1, hi⟩).continuous.comp hvec).congr fun p => by simp [hi]
          · exact (continuous_const (y := (0 : ℝ))).congr fun p => by simp [hi]))⟩
  refine thomSpaceClass_pullback_of_iso θ.tautBundle θ.continuous_norm
    (padStructure θ hNM).tautBundle (padStructure θ hNM).continuous_norm
    (⟨id, continuous_id⟩ : C(θ.B, (padStructure θ hNM).B)) lift
    (fun p => norm_padEuclid hNM p.2.1) (fun b => ?_)
  let fwd : θ.tautBundle b → (padStructure θ hNM).tautBundle b :=
    fun v => ⟨padEuclid hNM v.1, padGr_mulVec_padEuclid hNM (θ.map b) v.1 v.2⟩
  let inv : (padStructure θ hNM).tautBundle b → θ.tautBundle b := fun w =>
    ⟨(EuclideanSpace.equiv (Fin N) ℝ).symm fun i => w.1 ⟨i.1, lt_of_lt_of_le i.2 hNM⟩, by
      funext i; have hi := congrFun w.2 ⟨i.1, lt_of_lt_of_le i.2 hNM⟩; rw [Matrix.mulVec, dotProduct] at hi ⊢
      have hsum : ∑ j : Fin M, (padGr hNM (θ.map b)).1 ⟨i.1, lt_of_lt_of_le i.2 hNM⟩ j * w.1 j =
          ∑ j : Fin N, (θ.map b).1 i j * w.1 ⟨j.1, lt_of_lt_of_le j.2 hNM⟩ := by
        let e : Fin (N + (M - N)) ≃ Fin M := finCongr (Nat.add_sub_of_le hNM)
        rw [← e.sum_comp, Fin.sum_univ_add]
        have h2 : ∑ j : Fin (M - N), (padGr hNM (θ.map b)).1 ⟨i.1, lt_of_lt_of_le i.2 hNM⟩
            (e (Fin.natAdd N j)) * w.1 (e (Fin.natAdd N j)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [padGr_apply, e]
        rw [h2, add_zero]
        exact Finset.sum_congr rfl fun j _ => by
          have hej : e (Fin.castAdd (M - N) j) = ⟨j.1, lt_of_lt_of_le j.2 hNM⟩ := Fin.ext rfl
          rw [hej]; simp [padGr_apply, i.2, j.2]
      change ∑ i_1, (padGr hNM (θ.map b)).1 ⟨i.1, lt_of_lt_of_le i.2 hNM⟩ i_1 * w.1 i_1 =
        w.1 ⟨i.1, lt_of_lt_of_le i.2 hNM⟩ at hi
      rw [hsum] at hi; exact hi⟩
  refine ⟨{ toFun := fwd, invFun := inv
            left_inv := fun v => Subtype.ext (PiLp.ext fun i => by simp [fwd, inv])
            right_inv := fun w => Subtype.ext (PiLp.ext fun i => by
              change (if h : i.1 < N then w.1 ⟨i.1, lt_of_lt_of_le h hNM⟩ else 0) = w.1 i
              by_cases hi : i.1 < N
              · rw [dif_pos hi]
              · rw [dif_neg hi]; have hwi := congrFun w.2 i; rw [Matrix.mulVec, dotProduct] at hwi
                have hz : ∑ j : Fin M, (padGr hNM (θ.map b)).1 i j * w.1 j = 0 :=
                  Finset.sum_eq_zero fun j _ => by simp [padGr_apply, hi]
                change ∑ j : Fin M, (padGr hNM (θ.map b)).1 i j * w.1 j = w.1 i at hwi
                rw [hz] at hwi; exact hwi)
            continuous_toFun := IsInducing.subtypeVal.continuous_iff.mpr <|
              (EuclideanSpace.equiv (Fin M) ℝ).symm.continuous.comp (continuous_pi fun i => by
                by_cases hi : i.1 < N
                · exact ((EuclideanSpace.proj (⟨i.1, hi⟩ : Fin N)).continuous.comp continuous_subtype_val).congr fun v => by simp [hi]
                · exact (continuous_const (y := (0 : ℝ))).congr fun v => by simp [hi])
            continuous_invFun := IsInducing.subtypeVal.continuous_iff.mpr <|
              (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i =>
                (EuclideanSpace.proj (⟨i.1, lt_of_lt_of_le i.2 hNM⟩ : Fin M)).continuous.comp continuous_subtype_val) },
    fun _ => rfl, fun v => ⟨fun hv h0 => hv (Subtype.ext (PiLp.ext fun i => by
      have h1 := congrArg (fun u : (padStructure θ hNM).tautBundle b => u.1 ⟨i.1, lt_of_lt_of_le i.2 hNM⟩) h0
      change padEuclid hNM v.1 ⟨i.1, lt_of_lt_of_le i.2 hNM⟩ = (0 : EuclideanSpace ℝ (Fin M)) ⟨i.1, lt_of_lt_of_le i.2 hNM⟩ at h1
      change v.1 i = (0 : EuclideanSpace ℝ (Fin N)) i
      simpa [padEuclid_apply, i.2] using h1)), fun hv h0 => hv (by
      rw [h0]; exact Subtype.ext (PiLp.ext fun i => by
        change padEuclid hNM (0 : EuclideanSpace ℝ (Fin N)) i = 0; simp [padEuclid_apply]))⟩⟩

private lemma mthetaThomClass_ne_zero {k N : ℕ} (θ : TangentialStructure k N) [CompactSpace θ.B] [Nonempty θ.B] :
    mthetaThomClass θ ≠ 0 := fun h0 => by
  have h1' : thomSpaceRelCohomologyEquiv θ.tautBundle θ.continuous_norm (0 + k) (mthetaThomClass θ) = 0 :=
    (congrArg (thomSpaceRelCohomologyEquiv θ.tautBundle θ.continuous_norm (0 + k)) h0).trans
      (map_zero (thomSpaceRelCohomologyEquiv θ.tautBundle θ.continuous_norm (0 + k)))
  rw [thomSpaceRel_thomSpaceClass] at h1'
  have hU0 : thomClass k θ.tautBundle = 0 :=
    (relCohomologyCast _ _ (Nat.zero_add k).symm).injective (h1'.trans (map_zero _).symm)
  exact thomClassGen_fiber_ne_zero (E := θ.tautBundle) (eucEquivFin k) (eucEquivFin_nonzero k)
    (Classical.arbitrary θ.B) (by change fiberRestrict _ _ (thomClass k θ.tautBundle) = 0; rw [hU0, map_zero])

private def castFiberHomeo {k N : ℕ} {P Q : Grassmannian k N} (h : P = Q) :
    TautFiber k N P ≃ₜ TautFiber k N Q := by subst h; exact Homeomorph.refl _

private lemma mspin_step_thomClass (k : ℕ) (hk : 8 ≤ k) :
    (seqLoopCohStepAHom mspinSpectrum k).toFun 0 (mthetaThomClass (mspinSpectrumData.theta (k + 1))) =
      mthetaThomClass (mspinSpectrumData.theta k) := by
  let θk := mspinSpectrumData.theta k
  let θk1 := mspinSpectrumData.theta (k + 1)
  have h1 : topRelCohomologyMap (A := {mthetaBase (padStructure θk.stabilize (mspinSpectrumData.ambientDim_step k))})
      (B := {mthetaBase θk1}) (mspinSpectrumData.stabHom k).thomMap
      (fun _ h => by rw [Set.mem_singleton_iff.mp h]; rfl) (0 + (k + 1)) (mthetaThomClass θk1) =
      mthetaThomClass (padStructure θk.stabilize (mspinSpectrumData.ambientDim_step k)) :=
    thomSpaceClass_pullback_of_iso (padStructure θk.stabilize (mspinSpectrumData.ambientDim_step k)).tautBundle
      (padStructure θk.stabilize (mspinSpectrumData.ambientDim_step k)).continuous_norm
      θk1.tautBundle θk1.continuous_norm (mspinSpectrumData.stabHom k).toFun
      ⟨(mspinSpectrumData.stabHom k).liftTotal, (mspinSpectrumData.stabHom k).continuous_liftTotal⟩
      (mspinSpectrumData.stabHom k).norm_liftTotal
      (fun b => ⟨castFiberHomeo ((mspinSpectrumData.stabHom k).map_comp b).symm,
        fun v => Bundle.TotalSpace.ext rfl (by
          have hheq : ∀ {P Q : Grassmannian (k + 1) (mspinAmbientDim (k + 1))} (h : P = Q)
              (w : TautFiber (k + 1) (mspinAmbientDim (k + 1)) P),
              HEq (cast (congrArg (TautFiber (k + 1) (mspinAmbientDim (k + 1))) h) w) (castFiberHomeo h w) := by
            rintro _ _ rfl _; rfl
          exact hheq ((mspinSpectrumData.stabHom k).map_comp b).symm v),
        fun v => by
          have h0 : ∀ {P Q : Grassmannian (k + 1) (mspinAmbientDim (k + 1))} (h : P = Q)
              (w : TautFiber (k + 1) (mspinAmbientDim (k + 1)) P), w ≠ 0 ↔ castFiberHomeo h w ≠ 0 := by
            rintro _ _ rfl _; exact Iff.rfl
          exact h0 ((mspinSpectrumData.stabHom k).map_comp b).symm v⟩)
  have h2 := padThomMap_pullback_thomSpaceClass θk.stabilize (mspinSpectrumData.ambientDim_step k)
  have hne_stab : mthetaThomClass θk.stabilize ≠ 0 := by
    have : Nonempty θk.stabilize.B := ⟨Quotient.mk _ (PrincipalTotal.mk (Classical.choice (by
      have hle : k ≤ mspinAmbientDim k := by dsimp [mspinAmbientDim]; omega
      let A : Matrix (Fin (mspinAmbientDim k)) (Fin k) ℝ := fun i a => if i.1 = a.1 then 1 else 0
      exact ⟨⟨A, by
        ext a b; rw [Matrix.mul_apply, Matrix.one_apply]; simp_rw [Matrix.transpose_apply]
        by_cases hab : a = b
        · subst hab; rw [if_pos rfl, Finset.sum_eq_single (⟨a.1, lt_of_lt_of_le a.2 hle⟩ : Fin (mspinAmbientDim k))]
          · simp [A]
          · intro r _ hne; have : r.1 ≠ a.1 := fun h => hne (Fin.ext h); simp [A, this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hab]; exact Finset.sum_eq_zero fun r _ => by
            have hab' : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
            by_cases h1' : r.1 = a.1 <;> by_cases h2' : r.1 = b.1
            · exact absurd (Fin.ext (h1'.symm.trans h2')) hab
            · simp [A, h1', hab']
            · simp [A, h2', Ne.symm hab']
            · simp [A, h1', h2']⟩⟩)) (Classical.arbitrary _))⟩
    exact mthetaThomClass_ne_zero θk.stabilize
  have hpull_ne : topRelCohomologyMap (A := {suspBasepoint (mspinSpectrum.base k)}) (B := {mspinSpectrum.base (k + 1)})
      (mspinSpectrum.structMap k) (fun _ h => by rw [Set.mem_singleton_iff.mp h]; exact mspinSpectrum.structMap_base k)
      (0 + (k + 1)) (mthetaThomClass θk1) ≠ 0 := by
    have hstab_base : θk.mthetaStabilizeHomeomorph.symm (suspBasepoint (mthetaBase θk)) = mthetaBase θk.stabilize :=
      θk.mthetaStabilizeHomeomorph.symm_apply_eq.mpr rfl
    let gPad : C(ReducedSuspension (mspinSpectrum.space k) (mspinSpectrum.base k),
        Mθ (padStructure θk.stabilize (mspinSpectrumData.ambientDim_step k))) :=
      (padThomMap θk.stabilize (mspinSpectrumData.ambientDim_step k)).comp
        ⟨θk.mthetaStabilizeHomeomorph.symm, θk.mthetaStabilizeHomeomorph.symm.continuous⟩
    have hgPad_base : gPad (suspBasepoint (mspinSpectrum.base k)) =
        mthetaBase (padStructure θk.stabilize (mspinSpectrumData.ambientDim_step k)) := by
      change padThomMap θk.stabilize (mspinSpectrumData.ambientDim_step k)
        (θk.mthetaStabilizeHomeomorph.symm (suspBasepoint (mthetaBase θk))) = _
      rw [hstab_base]; rfl
    have hcomp : topRelCohomologyMap (A := {suspBasepoint (mspinSpectrum.base k)}) (B := {mspinSpectrum.base (k + 1)})
        (mspinSpectrum.structMap k) (fun _ h => by rw [Set.mem_singleton_iff.mp h]; exact mspinSpectrum.structMap_base k)
        (0 + (k + 1)) (mthetaThomClass θk1) =
        topPairHomeomorphEquiv (X := ReducedSuspension (mspinSpectrum.space k) (mspinSpectrum.base k))
          θk.mthetaStabilizeHomeomorph.symm
          (fun x => ⟨fun hx => by rw [Set.mem_singleton_iff.mp hx]; exact hstab_base,
            fun hx => by rw [Set.mem_singleton_iff] at hx ⊢; exact θk.mthetaStabilizeHomeomorph.symm.injective (hx.trans hstab_base.symm)⟩)
          (0 + (k + 1)) (mthetaThomClass θk.stabilize) := by
      have hf1 := topRelCohomologyMap_comp_eq_t (A := {suspBasepoint (mspinSpectrum.base k)})
        (B := {mthetaBase (padStructure θk.stabilize (mspinSpectrumData.ambientDim_step k))}) (C := {mspinSpectrum.base (k + 1)})
        (f := gPad) (g := (mspinSpectrumData.stabHom k).thomMap) (h := mspinSpectrum.structMap k)
        (hf := fun _ h => by rw [Set.mem_singleton_iff.mp h]; exact hgPad_base)
        (hg := fun _ h => by rw [Set.mem_singleton_iff.mp h]; rfl)
        (hh := fun _ h => by rw [Set.mem_singleton_iff.mp h]; exact mspinSpectrum.structMap_base k)
        (fun _ => rfl) (0 + (k + 1)) (mthetaThomClass θk1)
      have hf2 := topRelCohomologyMap_comp_eq_t (A := {suspBasepoint (mspinSpectrum.base k)})
        (B := {mthetaBase θk.stabilize}) (C := {mthetaBase (padStructure θk.stabilize (mspinSpectrumData.ambientDim_step k))})
        (f := (⟨θk.mthetaStabilizeHomeomorph.symm, θk.mthetaStabilizeHomeomorph.symm.continuous⟩ :
          C(ReducedSuspension (mspinSpectrum.space k) (mspinSpectrum.base k), Mθ θk.stabilize)))
        (g := padThomMap θk.stabilize (mspinSpectrumData.ambientDim_step k)) (h := gPad)
        (hf := fun _ h => by rw [Set.mem_singleton_iff.mp h]; exact hstab_base)
        (hg := fun _ h => by rw [Set.mem_singleton_iff.mp h]; rfl)
        (hh := fun _ h => by rw [Set.mem_singleton_iff.mp h]; exact hgPad_base)
        (fun _ => rfl) (0 + (k + 1)) (mthetaThomClass (padStructure θk.stabilize (mspinSpectrumData.ambientDim_step k)))
      exact (hf1.symm.trans (congrArg _ h1)).trans (hf2.symm.trans (congrArg _ h2))
    rw [hcomp]; intro h0; exact hne_stab ((topPairHomeomorphEquiv _ _ (0 + (k + 1))).injective (h0.trans (map_zero _).symm))
  have : T2Space (Mθ θk) := (mtheta_compact_t2 θk).2
  have hcone := coneSuspCohMap_bijective (thomPointedCollar θk.tautBundle θk.continuous_norm) (0 + k)
  have hstep_ne : (seqLoopCohStepAHom mspinSpectrum k).toFun 0 (mthetaThomClass θk1) ≠ 0 := by
    intro h0
    have h1' : seqLoopCohStep (singSpectrum mspinSpectrum).space (singSpectrum mspinSpectrum).base
        (singSpectrum mspinSpectrum).structMap (singSpectrum mspinSpectrum).structMap_base 0 k
        ((reducedCohomologyEquivTopRel (mspinSpectrum.space (k + 1)) (mspinSpectrum.base (k + 1)) (0 + (k + 1))).symm (mthetaThomClass θk1)) = 0 :=
      (reducedCohomologyEquivTopRel (mspinSpectrum.space k) (mspinSpectrum.base k) (0 + k)).injective (h0.trans (map_zero _).symm)
    rw [seqLoopCohStep_singSpectrum_eq] at h1'
    have h2' := hcone.1 (h1'.trans (map_zero _).symm)
    have h3' : reducedCohomologyEquivTopRel (ReducedSuspension (mspinSpectrum.space k) (mspinSpectrum.base k))
        (suspBasepoint (mspinSpectrum.base k)) (0 + k + 1)
        (reducedCohomologyMap (topSSetMap (mspinSpectrum.structMap k))
          (topSSetMap_topPt _ (mspinSpectrum.structMap_base k)) (0 + k + 1)
          (gradCast (by omega) ((reducedCohomologyEquivTopRel (mspinSpectrum.space (k + 1)) (mspinSpectrum.base (k + 1)) (0 + (k + 1))).symm (mthetaThomClass θk1)))) = 0 :=
      (congrArg (reducedCohomologyEquivTopRel (ReducedSuspension (mspinSpectrum.space k) (mspinSpectrum.base k))
        (suspBasepoint (mspinSpectrum.base k)) (0 + k + 1)) h2').trans
        (map_zero (reducedCohomologyEquivTopRel (ReducedSuspension (mspinSpectrum.space k) (mspinSpectrum.base k))
          (suspBasepoint (mspinSpectrum.base k)) (0 + k + 1)))
    rw [reducedCohomologyEquivTopRel_natural (mspinSpectrum.structMap k) (mspinSpectrum.structMap_base k),
      reducedCohomologyEquivTopRel_cast] at h3'
    have hinv := (reducedCohomologyEquivTopRel (mspinSpectrum.space (k + 1)) (mspinSpectrum.base (k + 1))
      (0 + (k + 1))).apply_symm_apply (mthetaThomClass θk1)
    rw [hinv] at h3'
    exact hpull_ne ((relCohomologyCast _ _ (by omega : 0 + (k + 1) = 0 + k + 1)).injective
      ((topRelCohomologyMap_cast_eq _ _ (by omega : 0 + (k + 1) = 0 + k + 1) (mthetaThomClass θk1)).symm.trans (h3'.trans (map_zero _).symm)))
  have hbij0 := (mspin_cohomology_iso_induceA1_below_eight k (mspinAmbientDim k) (mspinSpinorMult k)
    hk (by dsimp [mspinAmbientDim]; omega) (by dsimp [mspinSpinorMult]; omega)).1 0 (by decide)
  have hUk_ne : mthetaThomClass θk ≠ 0 := by
    have hUk_eq : mthetaThomClass θk = mspinA1InduceMap k (mspinAmbientDim k) (mspinSpinorMult k) 0 induceTrivialOne :=
      (mspinA1InduceMap_one (k := k) (N := mspinAmbientDim k) (m := mspinSpinorMult k)
        (by omega) (by dsimp [mspinAmbientDim]; omega)).symm
    rw [hUk_eq]
    intro h0; exact mspinInduceSetup_sanity.2.2.2 (by rw [hbij0.1 (h0.trans (map_zero _).symm), map_zero])
  have hdim : Module.finrank (ZMod 2) (topRelCohomology (Mθ θk) {mthetaBase θk} (0 + k)) = 1 :=
    (mspin_cohomology_finrank_below_eight (k := k) (N := mspinAmbientDim k) (m := mspinSpinorMult k)
      hk (by dsimp [mspinAmbientDim]; omega) (by dsimp [mspinSpinorMult]; omega)).1
  have : Module.Finite (ZMod 2) (steenrodDeg 0) := Module.Finite.of_basis (admissibleBasis 0)
  have : Module.Finite (ZMod 2) ((induceA1ToA trivialA1Module).carrier 0) :=
    Module.Finite.equiv (induceTrivialEquivA1Compl 0).symm
  have : Module.Finite (ZMod 2) (topRelCohomology (Mθ θk) {mthetaBase θk} (0 + k)) :=
    Module.Finite.equiv (LinearEquiv.ofBijective _ hbij0)
  have e1 : topRelCohomology (Mθ θk) {mthetaBase θk} (0 + k) ≃ₗ[ZMod 2] ZMod 2 :=
    LinearEquiv.ofFinrankEq _ _ (hdim.trans (Module.finrank_self (ZMod 2)).symm)
  have hz2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  exact e1.injective ((hz2 _ fun h => hstep_ne (e1.injective (h.trans (map_zero _).symm))).trans
    (hz2 _ fun h => hUk_ne (e1.injective (h.trans (map_zero _).symm))).symm)

private lemma ahom_induceTrivial_eq_of_one {N : GradedAModule} {Φ Ψ : AHom (induceA1ToA trivialA1Module) N}
    (h1 : Φ.toFun 0 induceTrivialOne = Ψ.toFun 0 induceTrivialOne) : Φ = Ψ := by
  apply (changeOfRingsHomEquiv trivialA1Module N).injective
  ext d x; cases d with
  | zero =>
    let x0 : PLift (0 = 0) → ZMod 2 := x
    let c : ZMod 2 := x0 ⟨rfl⟩
    let one0 : trivialA1Module.carrier 0 := fun _ => 1
    have hx : x = c • one0 := funext fun ⟨_⟩ => by change x0 ⟨rfl⟩ = c * 1; simp [c]
    rw [hx, map_smul, map_smul]; exact congrArg (c • ·) h1
  | succ d =>
    have : Subsingleton (trivialA1Module.carrier (d + 1)) := ⟨fun _ _ => funext fun ⟨h⟩ => False.elim (Nat.succ_ne_zero d h)⟩
    rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- The sequential transition maps of `mspinSpectrum` are bijective for all `k ≥ 8` and `t < 8`. -/
theorem mspin_seqLoopCohStep_bijective (k : ℕ) (hk : 8 ≤ k) (t : ℕ) (ht : t < 8) :
    Function.Bijective (seqLoopCohStep (singSpectrum mspinSpectrum).space (singSpectrum mspinSpectrum).base
      (singSpectrum mspinSpectrum).structMap (singSpectrum mspinSpectrum).structMap_base t k) := by
  have hk2 : 2 ≤ k := by omega
  have hN4 : k + 4 ≤ mspinAmbientDim k := by simp [mspinAmbientDim]; omega
  have hN4' : (k + 1) + 4 ≤ mspinAmbientDim (k + 1) := by simp [mspinAmbientDim]; omega
  let Φk := mspinA1InduceHom k (mspinAmbientDim k) (mspinSpinorMult k)
    (BSpinCohomology.bSpin_w1_eq_zero (by omega) (by omega)) (BSpinCohomology.bSpin_w2_eq_zero hk2 hN4)
  let Φk1 := mspinA1InduceHom (k + 1) (mspinAmbientDim (k + 1)) (mspinSpinorMult (k + 1))
    (BSpinCohomology.bSpin_w1_eq_zero (by omega) (by omega)) (BSpinCohomology.bSpin_w2_eq_zero (by omega) hN4')
  have hcomp : (seqLoopCohStepAHom mspinSpectrum k).comp Φk1 = Φk :=
    ahom_induceTrivial_eq_of_one <| by
      change (seqLoopCohStepAHom mspinSpectrum k).toFun 0 (Φk1.toFun 0 induceTrivialOne) = Φk.toFun 0 induceTrivialOne
      have h1 : Φk1.toFun 0 induceTrivialOne = mthetaThomClass (mspinSpectrumData.theta (k + 1)) :=
        (congrFun (congrArg DFunLike.coe (mspinA1InduceMap_eq_hom (k := k + 1) (N := mspinAmbientDim (k + 1))
          (m := mspinSpinorMult (k + 1)) (by omega) hN4' 0)).symm induceTrivialOne).trans
          (mspinA1InduceMap_one (k := k + 1) (N := mspinAmbientDim (k + 1)) (m := mspinSpinorMult (k + 1)) (by omega) hN4')
      have h0 : Φk.toFun 0 induceTrivialOne = mthetaThomClass (mspinSpectrumData.theta k) :=
        (congrFun (congrArg DFunLike.coe (mspinA1InduceMap_eq_hom (k := k) (N := mspinAmbientDim k)
          (m := mspinSpinorMult k) hk2 hN4 0)).symm induceTrivialOne).trans
          (mspinA1InduceMap_one (k := k) (N := mspinAmbientDim k) (m := mspinSpinorMult k) hk2 hN4)
      rw [h1, h0]; exact mspin_step_thomClass k hk
  have hbij_k := (mspin_cohomology_iso_induceA1_below_eight k (mspinAmbientDim k) (mspinSpinorMult k)
    hk (by dsimp [mspinAmbientDim]; omega) (by dsimp [mspinSpinorMult]; omega)).1 t ht
  have hbij_k1 := (mspin_cohomology_iso_induceA1_below_eight (k + 1) (mspinAmbientDim (k + 1)) (mspinSpinorMult (k + 1))
    (by omega) (by dsimp [mspinAmbientDim]; omega) (by dsimp [mspinSpinorMult]; omega)).1 t ht
  rw [mspinA1InduceMap_eq_hom hk2 hN4] at hbij_k; rw [mspinA1InduceMap_eq_hom (by omega) hN4'] at hbij_k1
  let e1 := LinearEquiv.ofBijective (Φk1.toFun t) hbij_k1
  have hfun : ((seqLoopCohStepAHom mspinSpectrum k).toFun t : _ → _) = Φk.toFun t ∘ e1.symm := funext fun y => by
    let y' : (shiftedRelAModule (Mθ (spinStructure (k + 1) (mspinAmbientDim (k + 1)) (mspinSpinorMult (k + 1))))
        {mthetaBase (spinStructure (k + 1) (mspinAmbientDim (k + 1)) (mspinSpinorMult (k + 1)))} (k + 1)).carrier t := y
    have h := congrArg (fun Ψ : AHom _ _ => Ψ.toFun t (e1.symm y')) hcomp
    change (seqLoopCohStepAHom mspinSpectrum k).toFun t (e1 (e1.symm y')) = Φk.toFun t (e1.symm y') at h
    rwa [e1.apply_symm_apply y'] at h
  have hbij_ahom : Function.Bijective ((seqLoopCohStepAHom mspinSpectrum k).toFun t) := by
    rw [hfun]; exact hbij_k.comp e1.symm.bijective
  have hstep_eq : (seqLoopCohStep (singSpectrum mspinSpectrum).space (singSpectrum mspinSpectrum).base
      (singSpectrum mspinSpectrum).structMap (singSpectrum mspinSpectrum).structMap_base t k : _ → _) =
      (reducedCohomologyEquivTopRel (mspinSpectrum.space k) (mspinSpectrum.base k) (t + k)).symm ∘
        (seqLoopCohStepAHom mspinSpectrum k).toFun t ∘
        reducedCohomologyEquivTopRel (mspinSpectrum.space (k + 1)) (mspinSpectrum.base (k + 1)) (t + (k + 1)) := funext fun x =>
    ((reducedCohomologyEquivTopRel (mspinSpectrum.space k) (mspinSpectrum.base k) (t + k)).symm_apply_apply _).symm.trans <|
      congrArg (reducedCohomologyEquivTopRel (mspinSpectrum.space k) (mspinSpectrum.base k) (t + k)).symm <|
      congrArg (reducedCohomologyEquivTopRel (mspinSpectrum.space k) (mspinSpectrum.base k) (t + k)) <|
      congrArg (seqLoopCohStep (singSpectrum mspinSpectrum).space (singSpectrum mspinSpectrum).base
        (singSpectrum mspinSpectrum).structMap (singSpectrum mspinSpectrum).structMap_base t k) <|
        ((reducedCohomologyEquivTopRel (mspinSpectrum.space (k + 1)) (mspinSpectrum.base (k + 1)) (t + (k + 1))).symm_apply_apply x).symm
  rw [hstep_eq]
  exact (reducedCohomologyEquivTopRel (mspinSpectrum.space k) (mspinSpectrum.base k) (t + k)).symm.bijective.comp
    (hbij_ahom.comp (reducedCohomologyEquivTopRel (mspinSpectrum.space (k + 1)) (mspinSpectrum.base (k + 1)) (t + (k + 1))).bijective)

private lemma mspin_eval8_bijective (t : ℕ) (ht : t < 8) :
    Function.Bijective ((spectrumEvalAHom mspinSpectrum 8).toFun t) :=
  (reducedCohomologyEquivTopRel _ _ (t + 8)).bijective.comp
    (seqLoopCoh_eval_bijective_of_eventually_bijective t 8 fun k hk => mspin_seqLoopCohStep_bijective k hk t ht)

/-- Rank-8 spin tangential structure used as the level-8 model of `mspinSpectrum`. -/
abbrev spinTheta8 : TangentialStructure 8 (mspinAmbientDim 8) := mspinSpectrumData.theta 8

/-- `Sq¹` and `Sq²` vanish on the level-8 Thom class of `mspinSpectrum`. -/
lemma mspin_u8_sq_zero (r : ℕ) (hr : r = 1 ∨ r = 2) :
    topRelSteenrodAct (Mθ spinTheta8) {mthetaBase spinTheta8} r (0 + 8) ⟨sqGen r, sqGen_mem_steenrodDeg r⟩
      (mthetaThomClass spinTheta8) = 0 := by
  have h1 := mspinA1InduceMap_actA (k := 8) (N := mspinAmbientDim 8) (m := mspinSpinorMult 8)
    (by decide) (by decide) r 0 ⟨sqGen r, sqGen_mem_steenrodDeg r⟩ induceTrivialOne
  rw [mspinA1InduceMap_one (by decide) (by decide)] at h1
  have hsub : Subsingleton ((induceA1ToA trivialA1Module).carrier (0 + r)) := by
    have hfr : Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier r) = 0 := by
      rcases hr with rfl | rfl; exact finrank_induceTrivial_below_eight.2.1; exact finrank_induceTrivial_below_eight.2.2.1
    have : Module.Finite (ZMod 2) (steenrodDeg r) := Module.Finite.of_basis (admissibleBasis r)
    have : Module.Finite (ZMod 2) ((induceA1ToA trivialA1Module).carrier r) := Module.Finite.equiv (induceTrivialEquivA1Compl r).symm
    have h0 := Module.finrank_zero_iff.mp hfr; simpa [Nat.zero_add] using h0
  rw [Subsingleton.elim ((induceA1ToA trivialA1Module).actA r 0 _ _) 0, map_zero] at h1
  exact (relCohomologyCast _ _ _).injective (h1.symm.trans (map_zero _).symm)

/-- Action of `a ∈ a1Compl d` on the level-8 Thom class equals `mspinA1InduceMap` up to degree cast. -/
lemma mspinA1InduceMap_eq_actA_u8 (d : ℕ) (v : a1Compl d) :
    topRelSteenrodAct (Mθ spinTheta8) {mthetaBase spinTheta8} d (0 + 8) v.1 (mthetaThomClass spinTheta8) =
      relCohomologyCast _ _ (by omega : d + 8 = 0 + 8 + d)
        (mspinA1InduceMap 8 (mspinAmbientDim 8) (mspinSpinorMult 8) d ((induceTrivialEquivA1Compl d).symm v)) := by
  have hv_act : (induceA1ToA trivialA1Module).castDeg (Nat.zero_add d).symm ((induceTrivialEquivA1Compl d).symm v) =
      (induceA1ToA trivialA1Module).actA d 0 v.1 induceTrivialOne := by
    have h0 := induceSingleVec_eq_actA_unit trivialA1Module d 0 v (fun _ => 1)
    have hcast : ∀ {a b : ℕ} (h : a = b) (hd : d ≤ a)
        (pa : trivialA1Module.carrier (a - d)) (pb : trivialA1Module.carrier (b - d)),
        (∀ x y, pa x = pb y) →
        (induceA1ToA trivialA1Module).castDeg h (induceSingleVec trivialA1Module d hd (v ⊗ₜ[ZMod 2] pa)) =
          induceSingleVec trivialA1Module d (h ▸ hd) (v ⊗ₜ[ZMod 2] pb) := by
      rintro _ _ rfl _ pa pb hpq
      exact congrArg (induceSingleVec trivialA1Module d _) (congrArg (v ⊗ₜ[ZMod 2] ·) (funext fun x => hpq x x))
    change _ = (induceA1ToA trivialA1Module).actA d 0 v.1 ((induceUnit trivialA1Module).toFun 0 (fun _ => 1))
    rw [← h0]
    exact hcast (Nat.zero_add d).symm le_rfl (fun _ => 1) (trivialA1Module.castDeg (Nat.add_sub_cancel 0 d).symm (fun _ => 1))
      fun _ y => by
        have h1 : ∀ {a b : ℕ} (hab : a = b) (z : PLift (b = 0)),
            (trivialA1Module.castDeg hab (fun _ => (1 : ZMod 2))) z = 1 := by rintro _ _ rfl _; rfl
        exact (h1 (Nat.add_sub_cancel 0 d).symm y).symm
  have h1 := mspinA1InduceMap_actA (k := 8) (N := mspinAmbientDim 8) (m := mspinSpinorMult 8)
    (by decide) (by decide) d 0 v.1 induceTrivialOne
  rw [mspinA1InduceMap_one (by decide) (by decide), ← hv_act] at h1
  have hcast_m : mspinA1InduceMap 8 (mspinAmbientDim 8) (mspinSpinorMult 8) (0 + d)
        ((induceA1ToA trivialA1Module).castDeg (Nat.zero_add d).symm ((induceTrivialEquivA1Compl d).symm v)) =
      relCohomologyCast _ _ (by omega : d + 8 = (0 + d) + 8)
        (mspinA1InduceMap 8 (mspinAmbientDim 8) (mspinSpinorMult 8) d ((induceTrivialEquivA1Compl d).symm v)) := by
    have : ∀ {a b : ℕ} (h : a = b) (x : (induceA1ToA trivialA1Module).carrier a),
        mspinA1InduceMap 8 (mspinAmbientDim 8) (mspinSpinorMult 8) b ((induceA1ToA trivialA1Module).castDeg h x) =
          relCohomologyCast _ _ (congrArg (· + 8) h) (mspinA1InduceMap 8 (mspinAmbientDim 8) (mspinSpinorMult 8) a x) := by
      rintro _ _ rfl _; rfl
    exact this (Nat.zero_add d).symm _
  rw [hcast_m] at h1
  have h2 := congrArg (relCohomologyCast _ _ (by omega : 0 + d + 8 = 0 + 8 + d)) h1
  rw [relCohomologyCast_trans, relCohomologyCast_trans] at h2; exact h2.symm

/-- Canonical global `𝒜`-module homomorphism `𝒜 ⊗_{𝒜(1)} 𝔽₂ → H^*(MSpin; 𝔽₂)` sending `1 ⊗ 1`
to the spectrum Thom class of `mspinSpectrum`. -/
def mspinSpectrumInduceHom : AHom (induceA1ToA trivialA1Module) (spectrumMod2Cohomology mspinSpectrum) := by
  let e0 := LinearEquiv.ofBijective ((spectrumEvalAHom mspinSpectrum 8).toFun 0) (mspin_eval8_bijective 0 (by decide))
  let U8 : (shiftedRelAModule (mspinSpectrum.space 8) {mspinSpectrum.base 8} 8).carrier 0 := mthetaThomClass spinTheta8
  let uM : (spectrumMod2Cohomology mspinSpectrum).carrier 0 := e0.symm U8
  have huM_ev : (spectrumEvalAHom mspinSpectrum 8).toFun 0 uM = U8 := e0.apply_symm_apply U8
  have hsq : ∀ r : ℕ, r = 1 ∨ r = 2 → (spectrumMod2Cohomology mspinSpectrum).actSq r 0 uM = 0 := fun r hr => by
    apply (mspin_eval8_bijective (0 + r) (by omega)).1
    rw [map_zero]; change (spectrumEvalAHom mspinSpectrum 8).toFun (0 + r)
      ((spectrumMod2Cohomology mspinSpectrum).actA r 0 ⟨sqGen r, sqGen_mem_steenrodDeg r⟩ uM) = 0
    rw [(spectrumEvalAHom mspinSpectrum 8).map_actA r 0 ⟨sqGen r, sqGen_mem_steenrodDeg r⟩ uM, huM_ev]
    change relCohomologyCast _ _ _ (topRelSteenrodAct (Mθ spinTheta8) {mthetaBase spinTheta8} r (0 + 8)
      ⟨sqGen r, sqGen_mem_steenrodDeg r⟩ (mthetaThomClass spinTheta8)) = 0
    rw [mspin_u8_sq_zero r hr, map_zero]
  let N := spectrumMod2Cohomology mspinSpectrum
  let ψFun : ∀ t, trivialA1Module.carrier t →ₗ[ZMod 2] (restrictAToA1 N).carrier t := fun t =>
    match t with
    | 0 =>
      { toFun := fun f => f ⟨rfl⟩ • uM
        map_add' := fun f g => add_smul (f ⟨rfl⟩) (g ⟨rfl⟩) uM
        map_smul' := fun c f => mul_smul c (f ⟨rfl⟩) uM }
    | _ + 1 => 0
  exact (changeOfRingsHomEquiv trivialA1Module N).symm
    { toFun := ψFun
      map_sq1 := fun t f => by
        cases t with
        | zero => change 0 = N.actSq 1 0 (f ⟨rfl⟩ • uM); rw [map_smul, hsq 1 (Or.inl rfl), smul_zero]
        | succ _ => exact (map_zero _).symm
      map_sq2 := fun t f => by
        cases t with
        | zero => change 0 = N.actSq 2 0 (f ⟨rfl⟩ • uM); rw [map_smul, hsq 2 (Or.inr rfl), smul_zero]
        | succ _ => exact (map_zero _).symm }

/-- **Main `MSpin` Spectrum Cohomology Theorem:** `H^t(mspinSpectrum; 𝔽₂) ≃_𝒜 (𝒜 ⊗_{𝒜(1)} 𝔽₂)_t`
for all `t < 8`. -/
theorem mspinSpectrumInduceHom_bijective_below_eight (t : ℕ) (ht : t < 8) :
    Function.Bijective (mspinSpectrumInduceHom.toFun t) := by
  let Φ8 := mspinA1InduceHom 8 (mspinAmbientDim 8) (mspinSpinorMult 8)
    (BSpinCohomology.bSpin_w1_eq_zero (by decide) (by decide))
    (BSpinCohomology.bSpin_w2_eq_zero (by decide) (by decide))
  have hcomp : (spectrumEvalAHom mspinSpectrum 8).comp mspinSpectrumInduceHom = Φ8 :=
    ahom_induceTrivial_eq_of_one <| by
      change (spectrumEvalAHom mspinSpectrum 8).toFun 0 (mspinSpectrumInduceHom.toFun 0 induceTrivialOne) =
        Φ8.toFun 0 induceTrivialOne
      have h1 : mspinSpectrumInduceHom.toFun 0 induceTrivialOne =
          (changeOfRingsHomEquiv trivialA1Module _ mspinSpectrumInduceHom).toFun 0 (fun _ => 1) := rfl
      rw [h1, mspinSpectrumInduceHom, LinearEquiv.apply_symm_apply]
      let e0 := LinearEquiv.ofBijective ((spectrumEvalAHom mspinSpectrum 8).toFun 0) (mspin_eval8_bijective 0 (by decide))
      let U8 : (shiftedRelAModule (mspinSpectrum.space 8) {mspinSpectrum.base 8} 8).carrier 0 := mthetaThomClass spinTheta8
      change e0 ((1 : ZMod 2) • e0.symm U8) = Φ8.toFun 0 induceTrivialOne
      rw [one_smul, e0.apply_symm_apply]
      change mthetaThomClass spinTheta8 = mspinA1InduceMap 8 (mspinAmbientDim 8) (mspinSpinorMult 8) 0 induceTrivialOne
      exact (mspinA1InduceMap_one (k := 8) (N := mspinAmbientDim 8) (m := mspinSpinorMult 8) (by decide) (by decide)).symm
  have hbij8 := (mspin_cohomology_iso_induceA1_below_eight 8 (mspinAmbientDim 8) (mspinSpinorMult 8)
    (by decide) (by decide) (by decide)).1 t ht
  rw [mspinA1InduceMap_eq_hom (by decide) (by decide)] at hbij8
  let et := LinearEquiv.ofBijective ((spectrumEvalAHom mspinSpectrum 8).toFun t) (mspin_eval8_bijective t ht)
  have hfun : (mspinSpectrumInduceHom.toFun t : _ → _) = et.symm ∘ Φ8.toFun t := funext fun x =>
    (mspin_eval8_bijective t ht).1 <|
      (congrArg (fun Ψ : AHom _ _ => Ψ.toFun t x) hcomp).trans (et.apply_symm_apply (Φ8.toFun t x)).symm
  rw [hfun]; exact et.symm.bijective.comp hbij8

end SymmetryPhysics.Topology.GeometricBordism.HPnMSpinCoh
