/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.HPnMSpinStepIso

/-!
# Spectrum Mod-2 Cohomology of `(ℍℙ^n)_+ ∧ MSpin` Below Degree `8`

Computes `spectrumMod2Cohomology (hpSmashMSpinSpectrum n)` (`1 ≤ n`, in particular `2 ≤ n`)
as a graded `𝒜`-module in all degrees `t < 8`:

1. `hpMSpinSpectrumInduceHom`: canonical global `𝒜`-module map
   `𝒜 ⊗_{𝒜(1)} (𝔽₂ ⊕ Σ⁴ 𝔽₂) → H^*((ℍℙ^n)_+ ∧ MSpin; 𝔽₂)` sending the degree-`0` and degree-`4`
   generators to `1 × U_MSpin` and `h_n × U_MSpin`.
2. `hpMSpinSpectrumInduceHom_bijective_below_eight`: bijective in every degree `t < 8` (`1 ≤ n`),
   with concrete sanity check `hpMSpinCohomology_sanity`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators TensorProduct Classical

namespace SymmetryPhysics.Topology.GeometricBordism.HPnMSpinCoh

open SymmetryPhysics.Topology.GeometricBordism SymmetryPhysics.Topology.SteenrodA1Algebra
  SymmetryPhysics.Topology.AdamsExtGaugeGroups SymmetryPhysics.Topology.GeometricBordism.ConeSuspCohomology
  SymmetryPhysics.Topology.GeometricBordism.HalfSmashKunneth SymmetryPhysics.Topology.GeometricBordism.KanLoop
  SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct SymmetryPhysics.Topology.GeometricBordism.MSpinCohomology
  SymmetryPhysics.Topology.GeometricBordism.MSpinSetup SymmetryPhysics.Topology.GeometricBordism.MSpinSpec
  SymmetryPhysics.Topology.GeometricBordism.PoincareDuality SymmetryPhysics.Topology.GeometricBordism.QuatProj
  SymmetryPhysics.Topology.GeometricBordism.ReducedSSetCohomology SymmetryPhysics.Topology.GeometricBordism.RelativeSteenrod
  SymmetryPhysics.Topology.GeometricBordism.SingSpectrum SymmetryPhysics.Topology.GeometricBordism.SpectrumCohomology
  SymmetryPhysics.Topology.GeometricBordism.StableHomotopy SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
  SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares SymmetryPhysics.Topology.GeometricBordism.Tangential
  SymmetryPhysics.Topology.GeometricBordism.Theta SymmetryPhysics.Topology.GeometricBordism.Thom
  SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Global `𝒜`-Module Homomorphism `𝒜 ⊗_{𝒜(1)} (𝔽₂ ⊕ Σ⁴ 𝔽₂) → H^*((ℍℙ^n)_+ ∧ MSpin; 𝔽₂)` -/

private def hpMSpinCollar8 : PointedCollar (Mθ spinTheta8) (mthetaBase spinTheta8) :=
  thomPointedCollar spinTheta8.tautBundle spinTheta8.continuous_norm

private def hpMSpinU8Red : ReducedCohomology (topSSet (Mθ spinTheta8)) (topPt (mthetaBase spinTheta8)) 8 :=
  (reducedCohomologyEquivTopRel (Mθ spinTheta8) (mthetaBase spinTheta8) 8).symm (mthetaThomClass spinTheta8)

private lemma hpMSpin_u_sq_zero (n : ℕ) {p : ℕ} (hp : p = 0 ∨ p = 4) (aM : topCohomology (QuatProjManifold n) p)
    (hsqM : ∀ j, 0 < j → j ≤ 3 → ssetSq (topSSet (QuatProjManifold n)) p j aM = 0)
    (r : ℕ) (hr : r = 1 ∨ r = 2) :
    (spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).actSq r p
      ((LinearEquiv.ofBijective ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun p)
          (hpSmashMSpin_eval8_bijective n p (by omega))).symm
        ((halfSmashRelCohEquiv (QuatProjManifold n) hpMSpinCollar8 (p + 8)).symm
          (relCrossProd (mthetaBase spinTheta8) aM hpMSpinU8Red))) = 0 := by
  let M := QuatProjManifold n
  let ep := LinearEquiv.ofBijective ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun p)
    (hpSmashMSpin_eval8_bijective n p (by omega))
  let x8 : (shiftedRelAModule ((hpSmashMSpinSpectrum n).space 8)
      {(hpSmashMSpinSpectrum n).base 8} 8).carrier p :=
    (halfSmashRelCohEquiv M hpMSpinCollar8 (p + 8)).symm
      (relCrossProd (mthetaBase spinTheta8) aM hpMSpinU8Red)
  apply (hpSmashMSpin_eval8_bijective n (p + r) (by omega)).1
  rw [map_zero]
  change (spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun (p + r)
    ((spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).actA r p ⟨sqGen r, sqGen_mem_steenrodDeg r⟩ (ep.symm x8)) = 0
  rw [(spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).map_actA r p ⟨sqGen r, sqGen_mem_steenrodDeg r⟩ (ep.symm x8)]
  have hev : (spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun p (ep.symm x8) = x8 := ep.apply_symm_apply x8
  rw [hev]
  change relCohomologyCast (topSSet (HalfSmash M (Mθ spinTheta8) (mthetaBase spinTheta8)))
    (subspaceSubcomplex (HalfSmash M (Mθ spinTheta8) (mthetaBase spinTheta8))
      {halfSmashBasepoint M (Mθ spinTheta8) (mthetaBase spinTheta8)}) (by omega : p + 8 + r = p + r + 8)
    (relSteenrodAct (topSSet (HalfSmash M (Mθ spinTheta8) (mthetaBase spinTheta8)))
      (subspaceSubcomplex (HalfSmash M (Mθ spinTheta8) (mthetaBase spinTheta8))
        {halfSmashBasepoint M (Mθ spinTheta8) (mthetaBase spinTheta8)}) r (p + 8)
      ⟨sqGen r, sqGen_mem_steenrodDeg r⟩ x8) = 0
  apply (halfSmashRelCohEquiv M hpMSpinCollar8 (p + r + 8)).injective
  rw [map_zero]
  refine (halfSmashRelCohEquiv_apply_eq hpMSpinCollar8 (p + r + 8) _).trans ?_
  refine (topRelCohomologyMap_cast_eq _ _ (by omega : p + 8 + r = p + r + 8) _).trans ?_
  refine (congrArg (relCohomologyCast _ _ (by omega : p + 8 + r = p + r + 8))
    (topRelCohomologyMap_relSteenrodAct _ _ r (p + 8) ⟨sqGen r, sqGen_mem_steenrodDeg r⟩ x8)).trans ?_
  have hq : topRelCohomologyMap (A := (Set.univ : Set M) ×ˢ ({mthetaBase spinTheta8} : Set (Mθ spinTheta8)))
      (B := {halfSmashBasepoint M (Mθ spinTheta8) (mthetaBase spinTheta8)})
      ⟨fun q => halfSmashMk q.1 q.2, continuous_halfSmashMk⟩ _ (p + 8) x8 =
      relCrossProd (mthetaBase spinTheta8) aM hpMSpinU8Red :=
    (halfSmashRelCohEquiv_apply_eq hpMSpinCollar8 (p + 8) x8).symm.trans
      ((halfSmashRelCohEquiv M hpMSpinCollar8 (p + 8)).apply_symm_apply _)
  refine (congrArg (relCohomologyCast _ _ (by omega : p + 8 + r = p + r + 8))
    (congrArg (topRelSteenrodAct (M × Mθ spinTheta8) (Set.univ ×ˢ {mthetaBase spinTheta8}) r (p + 8)
      ⟨sqGen r, sqGen_mem_steenrodDeg r⟩) hq)).trans ?_
  have hu_eq : (reducedCohomologyEquivTopRel (Mθ spinTheta8) (mthetaBase spinTheta8) 8) hpMSpinU8Red =
      mthetaThomClass spinTheta8 :=
    (reducedCohomologyEquivTopRel (Mθ spinTheta8) (mthetaBase spinTheta8) 8).apply_symm_apply _
  refine (congrArg (relCohomologyCast _ _ (by omega : p + 8 + r = p + r + 8))
    (relCrossProd_actA_of_sq_zero (mthetaBase spinTheta8) (P := 3) aM hsqM hpMSpinU8Red r (by omega)
      ⟨sqGen r, sqGen_mem_steenrodDeg r⟩)).trans ?_
  rw [hu_eq, mspin_u8_sq_zero r hr, map_zero, map_zero, map_zero, map_zero]

private def hpMSpinU0 (n : ℕ) : (spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).carrier 0 :=
  (LinearEquiv.ofBijective ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun 0)
    (hpSmashMSpin_eval8_bijective n 0 (by decide))).symm
    ((halfSmashRelCohEquiv (QuatProjManifold n) hpMSpinCollar8 (0 + 8)).symm
      (relCrossProd (mthetaBase spinTheta8) (cohomologyOne (topSSet (QuatProjManifold n))) hpMSpinU8Red))

private def hpMSpinU4 (n : ℕ) : (spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).carrier 4 :=
  (LinearEquiv.ofBijective ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun 4)
    (hpSmashMSpin_eval8_bijective n 4 (by decide))).symm
    ((halfSmashRelCohEquiv (QuatProjManifold n) hpMSpinCollar8 (4 + 8)).symm
      (relCrossProd (mthetaBase spinTheta8) (hpGen n) hpMSpinU8Red))

private lemma hpMSpinU0_sq (n : ℕ) (r : ℕ) (hr : r = 1 ∨ r = 2) :
    (spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).actSq r 0 (hpMSpinU0 n) = 0 :=
  hpMSpin_u_sq_zero n (Or.inl rfl) (cohomologyOne (topSSet (QuatProjManifold n)))
    (fun _ hj _ => ssetSq_of_gt (topSSet (QuatProjManifold n)) hj _) r hr

private lemma hpMSpinU4_sq (n : ℕ) (r : ℕ) (hr : r = 1 ∨ r = 2) :
    (spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).actSq r 4 (hpMSpinU4 n) = 0 :=
  hpMSpin_u_sq_zero n (Or.inr rfl) (hpGen n)
    (fun j hj hle => by interval_cases j; exact hpGen_sq1 n; exact hpGen_sq2 n; exact hpGen_sq3 n) r hr

private def hpMSpinA1Hom (n : ℕ) :
    A1Hom (directSumA1 trivialA1Module (suspend 4 trivialA1Module))
      (restrictAToA1 (spectrumMod2Cohomology (hpSmashMSpinSpectrum n))) where
  toFun t := match t with
    | 0 =>
      { toFun := fun p => p.1 ⟨rfl⟩ • hpMSpinU0 n
        map_add' := fun p q => add_smul (p.1 ⟨rfl⟩) (q.1 ⟨rfl⟩) (hpMSpinU0 n)
        map_smul' := fun c p => mul_smul c (p.1 ⟨rfl⟩) (hpMSpinU0 n) }
    | 4 =>
      { toFun := fun p => p.2 ⟨le_rfl⟩ ⟨rfl⟩ • hpMSpinU4 n
        map_add' := fun p q => add_smul (p.2 ⟨le_rfl⟩ ⟨rfl⟩) (q.2 ⟨le_rfl⟩ ⟨rfl⟩) (hpMSpinU4 n)
        map_smul' := fun c p => mul_smul c (p.2 ⟨le_rfl⟩ ⟨rfl⟩) (hpMSpinU4 n) }
    | _ => 0
  map_sq1 t p := by
    let N := spectrumMod2Cohomology (hpSmashMSpinSpectrum n)
    match t with
    | 0 => change 0 = N.actSq 1 0 (p.1 ⟨rfl⟩ • hpMSpinU0 n); rw [map_smul, hpMSpinU0_sq n 1 (Or.inl rfl), smul_zero]
    | 1 => exact (map_zero _).symm
    | 2 => exact (map_zero _).symm
    | 3 =>
      change ((suspend 4 trivialA1Module).actSq1 3 p.2) ⟨le_rfl⟩ ⟨rfl⟩ • hpMSpinU4 n = N.actSq 1 3 0
      have hz : ((suspend 4 trivialA1Module).actSq1 3 p.2) ⟨le_rfl⟩ ⟨rfl⟩ = 0 := rfl
      rw [hz, zero_smul, map_zero]
    | 4 => change 0 = N.actSq 1 4 (p.2 ⟨le_rfl⟩ ⟨rfl⟩ • hpMSpinU4 n); rw [map_smul, hpMSpinU4_sq n 1 (Or.inl rfl), smul_zero]
    | _ + 5 => exact (map_zero _).symm
  map_sq2 t p := by
    let N := spectrumMod2Cohomology (hpSmashMSpinSpectrum n)
    match t with
    | 0 => change 0 = N.actSq 2 0 (p.1 ⟨rfl⟩ • hpMSpinU0 n); rw [map_smul, hpMSpinU0_sq n 2 (Or.inr rfl), smul_zero]
    | 1 => exact (map_zero _).symm
    | 2 =>
      change ((suspend 4 trivialA1Module).actSq2 2 p.2) ⟨le_rfl⟩ ⟨rfl⟩ • hpMSpinU4 n = N.actSq 2 2 0
      have hz : ((suspend 4 trivialA1Module).actSq2 2 p.2) ⟨le_rfl⟩ ⟨rfl⟩ = 0 := rfl
      rw [hz, zero_smul, map_zero]
    | 3 => exact (map_zero _).symm
    | 4 => change 0 = N.actSq 2 4 (p.2 ⟨le_rfl⟩ ⟨rfl⟩ • hpMSpinU4 n); rw [map_smul, hpMSpinU4_sq n 2 (Or.inr rfl), smul_zero]
    | _ + 5 => exact (map_zero _).symm

/-- **Canonical global `𝒜`-module map `𝒜 ⊗_{𝒜(1)} (𝔽₂ ⊕ Σ⁴ 𝔽₂) → H^*((ℍℙ^n)_+ ∧ MSpin; 𝔽₂)`**
sending the degree-`0` and degree-`4` generators to `1 × U_MSpin` and `h_n × U_MSpin`. -/
def hpMSpinSpectrumInduceHom (n : ℕ) :
    AHom (induceA1ToA (directSumA1 trivialA1Module (suspend 4 trivialA1Module)))
      (spectrumMod2Cohomology (hpSmashMSpinSpectrum n)) :=
  (changeOfRingsHomEquiv (directSumA1 trivialA1Module (suspend 4 trivialA1Module))
    (spectrumMod2Cohomology (hpSmashMSpinSpectrum n))).symm (hpMSpinA1Hom n)

private lemma mspinA1InduceMap_eq_actA_u8_cast (r : ℕ) (v : a1Compl r) :
    relCohomologyCast (topSSet (Mθ spinTheta8)) (subspaceSubcomplex (Mθ spinTheta8) {mthetaBase spinTheta8})
      (by omega : 8 + r = r + 8)
      (topRelSteenrodAct (Mθ spinTheta8) {mthetaBase spinTheta8} r 8 v.1 (mthetaThomClass spinTheta8)) =
      mspinA1InduceMap 8 (mspinAmbientDim 8) (mspinSpinorMult 8) r ((induceTrivialEquivA1Compl r).symm v) := by
  have h1 : topRelSteenrodAct (Mθ spinTheta8) {mthetaBase spinTheta8} r 8 v.1 (mthetaThomClass spinTheta8) =
      relCohomologyCast (topSSet (Mθ spinTheta8)) (subspaceSubcomplex (Mθ spinTheta8) {mthetaBase spinTheta8})
        (by omega : r + 8 = 8 + r)
        (mspinA1InduceMap 8 (mspinAmbientDim 8) (mspinSpinorMult 8) r ((induceTrivialEquivA1Compl r).symm v)) :=
    mspinA1InduceMap_eq_actA_u8 r v
  exact (congrArg _ h1).trans (relCohomologyCast_trans _ _ _)

private lemma hpSmashMSpin_eval_on_gen (n p P r : ℕ) (hp : p < 8) (hrP : r ≤ P)
    (aM : topCohomology (QuatProjManifold n) p)
    (hsqM : ∀ j, 0 < j → j ≤ P → ssetSq (topSSet (QuatProjManifold n)) p j aM = 0)
    (v : a1Compl r) :
    let u : (spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).carrier p :=
      (LinearEquiv.ofBijective ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun p)
        (hpSmashMSpin_eval8_bijective n p hp)).symm
        ((halfSmashRelCohEquiv (QuatProjManifold n) hpMSpinCollar8 (p + 8)).symm
          (relCrossProd (mthetaBase spinTheta8) aM hpMSpinU8Red))
    topRelSteenrodAct (QuatProjManifold n × Mθ spinTheta8) (Set.univ ×ˢ {mthetaBase spinTheta8}) r (p + 8) v.1
      (topRelCohomologyMap (A := (Set.univ : Set (QuatProjManifold n)) ×ˢ ({mthetaBase spinTheta8} : Set (Mθ spinTheta8)))
        (B := {halfSmashBasepoint (QuatProjManifold n) (Mθ spinTheta8) (mthetaBase spinTheta8)})
        ⟨fun q => halfSmashMk q.1 q.2, continuous_halfSmashMk⟩
        (fun _ h => by change halfSmashMk _ _ = _; rw [Set.mem_singleton_iff.mp (Set.mem_prod.mp h).2, halfSmashMk_base]) (p + 8)
        ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun p u)) =
      relCohomologyCast _ _ (by omega : p + (r + 8) = p + 8 + r)
        (relCrossProd (mthetaBase spinTheta8) aM
          ((reducedCohomologyEquivTopRel (Mθ spinTheta8) (mthetaBase spinTheta8) (r + 8)).symm
            (mspinA1InduceMap 8 (mspinAmbientDim 8) (mspinSpinorMult 8) r ((induceTrivialEquivA1Compl r).symm v)))) := by
  intro u
  let M := QuatProjManifold n
  let eEv := LinearEquiv.ofBijective ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun p)
    (hpSmashMSpin_eval8_bijective n p hp)
  have he : topRelCohomologyMap (A := (Set.univ : Set M) ×ˢ ({mthetaBase spinTheta8} : Set (Mθ spinTheta8)))
      (B := {halfSmashBasepoint M (Mθ spinTheta8) (mthetaBase spinTheta8)})
      ⟨fun q => halfSmashMk q.1 q.2, continuous_halfSmashMk⟩ _ (p + 8)
      ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun p u) =
      relCrossProd (mthetaBase spinTheta8) aM hpMSpinU8Red :=
    (halfSmashRelCohEquiv_apply_eq hpMSpinCollar8 (p + 8) _).symm.trans <|
      (congrArg (halfSmashRelCohEquiv M hpMSpinCollar8 (p + 8)) (eEv.apply_symm_apply _)).trans
        ((halfSmashRelCohEquiv M hpMSpinCollar8 (p + 8)).apply_symm_apply _)
  have hcast_r : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (h1 : p + a₁ = p + 8 + r) (h2 : p + a₂ = p + 8 + r)
      (z : topRelCohomology (Mθ spinTheta8) {mthetaBase spinTheta8} a₁),
      relCohomologyCast _ _ h1 (relCrossProd (mthetaBase spinTheta8) aM
        ((reducedCohomologyEquivTopRel (Mθ spinTheta8) (mthetaBase spinTheta8) a₁).symm z)) =
      relCohomologyCast _ _ h2 (relCrossProd (mthetaBase spinTheta8) aM
        ((reducedCohomologyEquivTopRel (Mθ spinTheta8) (mthetaBase spinTheta8) a₂).symm (relCohomologyCast _ _ h z))) := by
    rintro _ _ rfl _ _ _; rfl
  have hu_eq : (reducedCohomologyEquivTopRel (Mθ spinTheta8) (mthetaBase spinTheta8) 8) hpMSpinU8Red =
      mthetaThomClass spinTheta8 :=
    (reducedCohomologyEquivTopRel (Mθ spinTheta8) (mthetaBase spinTheta8) 8).apply_symm_apply _
  refine (congrArg (topRelSteenrodAct (M × Mθ spinTheta8) (Set.univ ×ˢ {mthetaBase spinTheta8}) r (p + 8) v.1) he).trans ?_
  refine (relCrossProd_actA_of_sq_zero (mthetaBase spinTheta8) (P := P) aM hsqM hpMSpinU8Red r hrP v.1).trans ?_
  rw [hu_eq, hcast_r (by omega : 8 + r = r + 8) (by omega) (by omega), mspinA1InduceMap_eq_actA_u8_cast r v]

private lemma hpMSpinInduceHom_single (n t : ℕ) (r : Fin (t + 1)) (v : a1Compl r.1)
    (p : hpA1Mod.carrier (t - r.1)) :
    (hpMSpinSpectrumInduceHom n).toFun t
      (induceSingleVec hpA1Mod r.1 (Nat.le_of_lt_succ r.2) (v ⊗ₜ[ZMod 2] p)) =
      (spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).castDeg (Nat.sub_add_cancel (Nat.le_of_lt_succ r.2))
        ((spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).actA r.1 (t - r.1) v.1 ((hpMSpinA1Hom n).toFun (t - r.1) p)) := by
  have haux : ∀ (r' q t' : ℕ) (hr' : r' ≤ t') (hq : q + r' = t') (v' : a1Compl r') (p' : hpA1Mod.carrier q),
      (hpMSpinSpectrumInduceHom n).toFun t'
        (induceSingleVec hpA1Mod r' hr' (v' ⊗ₜ[ZMod 2] hpA1Mod.castDeg (by omega : q = t' - r') p')) =
        (spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).castDeg hq
          ((spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).actA r' q v'.1 ((hpMSpinA1Hom n).toFun q p')) := by
    rintro r' q _ _ rfl v' p'
    have h0 := induceSingleVec_eq_actA_unit hpA1Mod r' q v' p'
    have h1 := congrArg ((hpMSpinSpectrumInduceHom n).toFun (q + r')) h0
    have h2 : (hpMSpinSpectrumInduceHom n).toFun q ((induceUnit hpA1Mod).toFun q p') = (hpMSpinA1Hom n).toFun q p' := by
      change ((changeOfRingsHomEquiv hpA1Mod _) (hpMSpinSpectrumInduceHom n)).toFun q p' = _
      dsimp only [hpMSpinSpectrumInduceHom]; rw [LinearEquiv.apply_symm_apply]
    exact h1.trans (((hpMSpinSpectrumInduceHom n).map_actA r' q v'.1 ((induceUnit hpA1Mod).toFun q p')).trans
      (congrArg ((spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).actA r' q v'.1) h2))
  exact haux r.1 (t - r.1) t (Nat.le_of_lt_succ r.2) (Nat.sub_add_cancel (Nat.le_of_lt_succ r.2)) v p

private lemma hpSmashMSpin_eval_single_step (n t : ℕ) (r : Fin (t + 1)) (v : a1Compl r.1)
    (p : hpA1Mod.carrier (t - r.1)) :
    halfSmashRelCohEquiv (QuatProjManifold n) hpMSpinCollar8 (t + 8)
      ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun t
        ((hpMSpinSpectrumInduceHom n).toFun t
          (induceSingleVec hpA1Mod r.1 (Nat.le_of_lt_succ r.2) (v ⊗ₜ[ZMod 2] p)))) =
      relCohomologyCast (topSSet (QuatProjManifold n × Mθ spinTheta8))
        (subspaceSubcomplex (QuatProjManifold n × Mθ spinTheta8) (Set.univ ×ˢ {mthetaBase spinTheta8}))
        (by omega : t - r.1 + 8 + r.1 = t + 8)
        (topRelSteenrodAct (QuatProjManifold n × Mθ spinTheta8) (Set.univ ×ˢ {mthetaBase spinTheta8}) r.1 (t - r.1 + 8) v.1
          (topRelCohomologyMap (A := (Set.univ : Set (QuatProjManifold n)) ×ˢ ({mthetaBase spinTheta8} : Set (Mθ spinTheta8)))
            (B := {halfSmashBasepoint (QuatProjManifold n) (Mθ spinTheta8) (mthetaBase spinTheta8)})
            ⟨fun q => halfSmashMk q.1 q.2, continuous_halfSmashMk⟩
            (fun _ h => by change halfSmashMk _ _ = _; rw [Set.mem_singleton_iff.mp (Set.mem_prod.mp h).2, halfSmashMk_base])
            (t - r.1 + 8) ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun (t - r.1) ((hpMSpinA1Hom n).toFun (t - r.1) p)))) := by
  let M := QuatProjManifold n
  let y : (spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).carrier (t - r.1) := (hpMSpinA1Hom n).toFun (t - r.1) p
  rw [hpMSpinInduceHom_single n t r v p]
  have hev_cast : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (z : (spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).carrier a₁),
      halfSmashRelCohEquiv M hpMSpinCollar8 (a₂ + 8)
        ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun a₂
          ((spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).castDeg h z)) =
        relCohomologyCast _ _ (congrArg (· + 8) h)
          (halfSmashRelCohEquiv M hpMSpinCollar8 (a₁ + 8) ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun a₁ z)) := by
    rintro _ _ rfl _; rfl
  rw [hev_cast]
  refine (congrArg (relCohomologyCast _ _ _) (congrArg (halfSmashRelCohEquiv M hpMSpinCollar8 ((t - r.1) + r.1 + 8))
    ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).map_actA r.1 (t - r.1) v.1 y))).trans ?_
  change relCohomologyCast _ _ _ (halfSmashRelCohEquiv M hpMSpinCollar8 ((t - r.1) + r.1 + 8)
    (relCohomologyCast _ _ (by omega) (topRelSteenrodAct _ _ r.1 (t - r.1 + 8) v.1 _))) = _
  rw [show ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (z : topRelCohomology (HalfSmash M (Mθ spinTheta8) (mthetaBase spinTheta8))
        {halfSmashBasepoint M (Mθ spinTheta8) (mthetaBase spinTheta8)} m₁),
      halfSmashRelCohEquiv M hpMSpinCollar8 m₂ (relCohomologyCast _ _ h z) =
        relCohomologyCast _ _ h (halfSmashRelCohEquiv M hpMSpinCollar8 m₁ z) from
        fun _ _ h z => by subst h; rfl,
    relCohomologyCast_trans]
  refine (congrArg (relCohomologyCast _ _ _) (halfSmashRelCohEquiv_apply_eq hpMSpinCollar8 _ _)).trans ?_
  exact congrArg (relCohomologyCast _ _ _) (topRelCohomologyMap_relSteenrodAct _ _ r.1 (t - r.1 + 8) v.1 _)

private lemma dite_dite_else {α : Type*} {p q : Prop} [Decidable p] [Decidable q]
    (hp : ¬ p) (hq : ¬ q) (a : p → α) (b : q → α) (c : α) :
    (if h1 : p then a h1 else if h2 : q then b h2 else c) = c := by
  rw [dif_neg hp, dif_neg hq]

private lemma hpSmashMSpin_eval_single (n t : ℕ) (ht : t < 8)
    (r : Fin (t + 1)) (v : a1Compl r.1) (p : hpA1Mod.carrier (t - r.1)) :
    halfSmashRelCohEquiv (QuatProjManifold n) hpMSpinCollar8 (t + 8)
      ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun t
        ((hpMSpinSpectrumInduceHom n).toFun t
          (induceSingleVec hpA1Mod r.1 (Nat.le_of_lt_succ r.2) (v ⊗ₜ[ZMod 2] p)))) =
      if h0 : t - r.1 = 0 then
        p.1 ⟨h0⟩ • relCohomologyCast _ _ (by omega : 0 + (r.1 + 8) = t + 8)
          (relCrossProd (mthetaBase spinTheta8) (cohomologyOne (topSSet (QuatProjManifold n)))
            ((reducedCohomologyEquivTopRel (Mθ spinTheta8) (mthetaBase spinTheta8) (r.1 + 8)).symm
              (mspinA1InduceMap 8 (mspinAmbientDim 8) (mspinSpinorMult 8) r.1 ((induceTrivialEquivA1Compl r.1).symm v))))
      else if h4 : t - r.1 = 4 then
        p.2 ⟨by omega⟩ ⟨by omega⟩ • relCohomologyCast _ _ (by omega : 4 + (r.1 + 8) = t + 8)
          (relCrossProd (mthetaBase spinTheta8) (hpGen n)
            ((reducedCohomologyEquivTopRel (Mθ spinTheta8) (mthetaBase spinTheta8) (r.1 + 8)).symm
              (mspinA1InduceMap 8 (mspinAmbientDim 8) (mspinSpinorMult 8) r.1 ((induceTrivialEquivA1Compl r.1).symm v))))
      else 0 := by
  let qMap : C(QuatProjManifold n × Mθ spinTheta8, HalfSmash (QuatProjManifold n) (Mθ spinTheta8) (mthetaBase spinTheta8)) :=
    ⟨fun q => halfSmashMk q.1 q.2, continuous_halfSmashMk⟩
  have hqMap : ∀ x ∈ (Set.univ : Set (QuatProjManifold n)) ×ˢ ({mthetaBase spinTheta8} : Set (Mθ spinTheta8)),
      qMap x ∈ ({halfSmashBasepoint (QuatProjManifold n) (Mθ spinTheta8) (mthetaBase spinTheta8)} : Set _) := fun _ h => by
    change halfSmashMk _ _ = _; rw [Set.mem_singleton_iff.mp (Set.mem_prod.mp h).2, halfSmashMk_base]
  rw [hpSmashMSpin_eval_single_step n t r v p]
  have haux : ∀ (q : ℕ) (hq : q + r.1 = t) (p' : hpA1Mod.carrier q),
      relCohomologyCast (topSSet (QuatProjManifold n × Mθ spinTheta8))
        (subspaceSubcomplex (QuatProjManifold n × Mθ spinTheta8) (Set.univ ×ˢ {mthetaBase spinTheta8}))
        (by omega : q + 8 + r.1 = t + 8)
        (topRelSteenrodAct (QuatProjManifold n × Mθ spinTheta8) (Set.univ ×ˢ {mthetaBase spinTheta8}) r.1 (q + 8) v.1
          (topRelCohomologyMap qMap hqMap (q + 8)
            ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun q ((hpMSpinA1Hom n).toFun q p')))) =
      if h0 : q = 0 then
        p'.1 ⟨h0⟩ • relCohomologyCast _ _ (by omega : 0 + (r.1 + 8) = t + 8)
          (relCrossProd (mthetaBase spinTheta8) (cohomologyOne (topSSet (QuatProjManifold n)))
            ((reducedCohomologyEquivTopRel (Mθ spinTheta8) (mthetaBase spinTheta8) (r.1 + 8)).symm
              (mspinA1InduceMap 8 (mspinAmbientDim 8) (mspinSpinorMult 8) r.1 ((induceTrivialEquivA1Compl r.1).symm v))))
      else if h4 : q = 4 then
        p'.2 ⟨by omega⟩ ⟨by omega⟩ • relCohomologyCast _ _ (by omega : 4 + (r.1 + 8) = t + 8)
          (relCrossProd (mthetaBase spinTheta8) (hpGen n)
            ((reducedCohomologyEquivTopRel (Mθ spinTheta8) (mthetaBase spinTheta8) (r.1 + 8)).symm
              (mspinA1InduceMap 8 (mspinAmbientDim 8) (mspinSpinorMult 8) r.1 ((induceTrivialEquivA1Compl r.1).symm v))))
      else 0 := fun q hq p' => by
    let L (q' : ℕ) (hq' : q' + r.1 = t) : (spectrumMod2Cohomology (hpSmashMSpinSpectrum n)).carrier q' →ₗ[ZMod 2]
        topRelCohomology (QuatProjManifold n × Mθ spinTheta8) (Set.univ ×ˢ {mthetaBase spinTheta8}) (t + 8) :=
      (relCohomologyCast _ _ (by omega : q' + 8 + r.1 = t + 8)).toLinearMap.comp
        ((topRelSteenrodAct (QuatProjManifold n × Mθ spinTheta8) (Set.univ ×ˢ {mthetaBase spinTheta8}) r.1 (q' + 8) v.1).comp
          ((topRelCohomologyMap qMap hqMap (q' + 8)).comp ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun q')))
    match q with
    | 0 =>
      rw [dif_pos rfl]
      exact ((L 0 hq).map_smul (p'.1 ⟨rfl⟩) (hpMSpinU0 n)).trans <| congrArg (p'.1 ⟨rfl⟩ • ·) <|
        (congrArg (relCohomologyCast _ _ _) (hpSmashMSpin_eval_on_gen n 0 r.1 r.1 (by decide) le_rfl
          (cohomologyOne (topSSet (QuatProjManifold n))) (fun _ hj _ => ssetSq_of_gt (topSSet (QuatProjManifold n)) hj _) v)).trans
          (relCohomologyCast_trans _ _ _)
    | 4 =>
      rw [dif_neg (by decide), dif_pos rfl]
      exact ((L 4 hq).map_smul (p'.2 ⟨le_rfl⟩ ⟨rfl⟩) (hpMSpinU4 n)).trans <| congrArg (p'.2 ⟨le_rfl⟩ ⟨rfl⟩ • ·) <|
        (congrArg (relCohomologyCast _ _ _) (hpSmashMSpin_eval_on_gen n 4 3 r.1 (by decide) (by omega)
          (hpGen n) (fun j hj hle => by interval_cases j; exact hpGen_sq1 n; exact hpGen_sq2 n; exact hpGen_sq3 n) v)).trans
          (relCohomologyCast_trans _ _ _)
    | 1 =>
      exact ((congrArg (L 1 hq) (show (hpMSpinA1Hom n).toFun 1 p' = 0 from rfl)).trans (L 1 hq).map_zero).trans
        (dite_dite_else (show (1 : ℕ) ≠ 0 by decide) (show (1 : ℕ) ≠ 4 by decide) _ _ _).symm
    | 2 =>
      exact ((congrArg (L 2 hq) (show (hpMSpinA1Hom n).toFun 2 p' = 0 from rfl)).trans (L 2 hq).map_zero).trans
        (dite_dite_else (show (2 : ℕ) ≠ 0 by decide) (show (2 : ℕ) ≠ 4 by decide) _ _ _).symm
    | 3 =>
      exact ((congrArg (L 3 hq) (show (hpMSpinA1Hom n).toFun 3 p' = 0 from rfl)).trans (L 3 hq).map_zero).trans
        (dite_dite_else (show (3 : ℕ) ≠ 0 by decide) (show (3 : ℕ) ≠ 4 by decide) _ _ _).symm
    | q' + 5 =>
      exact ((congrArg (L (q' + 5) hq) (show (hpMSpinA1Hom n).toFun (q' + 5) p' = 0 from rfl)).trans (L (q' + 5) hq).map_zero).trans
        (dite_dite_else (show q' + 5 ≠ 0 by omega) (show q' + 5 ≠ 4 by omega) _ _ _).symm
  exact haux (t - r.1) (Nat.sub_add_cancel (Nat.le_of_lt_succ r.2)) p

/-! ### 2. Bijectivity Below Degree `8` via Relative Mod-2 Künneth -/

private lemma hpSmash_kunneth_eq_rhs {Y : Type} [TopologicalSpace Y] (y₀ : Y) (n t : ℕ)
    (e0 : (a1Compl t ⊗[ZMod 2] hpA1Mod.carrier (t - t)) ≃ₗ[ZMod 2]
      topCohomology (QuatProjManifold n) 0 ⊗[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) (t + 8 - 0))
    (e4 : ∀ (_ : 4 ≤ t), (a1Compl (t - 4) ⊗[ZMod 2] hpA1Mod.carrier (t - (t - 4))) ≃ₗ[ZMod 2]
      topCohomology (QuatProjManifold n) 4 ⊗[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) (t + 8 - 4))
    (F : (induceA1ToA hpA1Mod).carrier t →ₗ[ZMod 2]
      topRelCohomology (QuatProjManifold n × Y) (Set.univ ×ˢ ({y₀} : Set Y)) (t + 8))
    (hF0 : ∀ z, F (induceSingleVec hpA1Mod t le_rfl z) =
      relCohomologyCast _ _ (by omega : 0 + (t + 8 - 0) = t + 8) (TensorProduct.lift (relCrossProd y₀) (e0 z)))
    (hF4 : ∀ (h4t : 4 ≤ t) z, F (induceSingleVec hpA1Mod (t - 4) (Nat.sub_le t 4) z) =
      relCohomologyCast _ _ (by omega : 4 + (t + 8 - 4) = t + 8) (TensorProduct.lift (relCrossProd y₀) (e4 h4t z))) :
    ∀ x : InduceCarrier hpA1Mod t, F x = relKunnethMap (QuatProjManifold n) Y y₀ (t + 8) (fun i : Fin (t + 8 + 1) =>
      (if hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ then hi0 ▸ e0 (x ⟨t, Nat.lt_succ_self t⟩)
       else if hi4 : i = ⟨4, by omega⟩ ∧ 4 ≤ t then hi4.1 ▸ e4 hi4.2 (x ⟨t - 4, Nat.lt_succ_of_le (Nat.sub_le t 4)⟩)
       else 0)) := fun x => by
  let M := QuatProjManifold n
  let i0 : Fin (t + 8 + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let i4 : Fin (t + 8 + 1) := ⟨4, by omega⟩
  have hi04 : i0 ≠ i4 := fun h => by have : (0 : ℕ) = 4 := congrArg Fin.val h; omega
  let rhs : ∀ i : Fin (t + 8 + 1), topCohomology M i.1 ⊗[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) (t + 8 - i.1) :=
    fun i =>
      if hi0 : i = i0 then hi0 ▸ e0 (x ⟨t, Nat.lt_succ_self t⟩)
      else if hi4 : i = i4 ∧ 4 ≤ t then hi4.1 ▸ e4 hi4.2 (x ⟨t - 4, Nat.lt_succ_of_le (Nat.sub_le t 4)⟩)
      else 0
  have hkun : relKunnethMap M Y y₀ (t + 8) rhs =
      relCohomologyCast _ _ (by omega : 0 + (t + 8 - 0) = t + 8) (TensorProduct.lift (relCrossProd y₀) (e0 (x ⟨t, Nat.lt_succ_self t⟩))) +
      (if h4t : 4 ≤ t then relCohomologyCast _ _ (by omega : 4 + (t + 8 - 4) = t + 8)
        (TensorProduct.lift (relCrossProd y₀) (e4 h4t (x ⟨t - 4, Nat.lt_succ_of_le (Nat.sub_le t 4)⟩))) else 0) := by
    simp only [relKunnethMap, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]
    have hsplit : ∀ g : Fin (t + 8 + 1) → topRelCohomology (M × Y) (Set.univ ×ˢ ({y₀} : Set Y)) (t + 8),
        (∀ i : Fin (t + 8 + 1), i ≠ i0 → i ≠ i4 → g i = 0) → ∑ i : Fin (t + 8 + 1), g i = g i0 + g i4 := fun g hg => by
      rw [← Finset.sum_subset (s₁ := {i0, i4}) (Finset.subset_univ _)
        (fun i _ hi => hg i (fun h0 => hi (by simp [h0])) (fun h4 => hi (by simp [h4]))), Finset.sum_pair hi04]
    rw [hsplit _ fun i hi0 hi4 => by
      have hz : rhs i = 0 := by dsimp only [rhs]; rw [dif_neg hi0, dif_neg (fun h => hi4 h.1)]
      rw [hz, map_zero, map_zero]]
    refine congrArg₂ (· + ·) (by dsimp only [rhs]; rw [dif_pos rfl]) ?_
    dsimp only [rhs]; rw [dif_neg hi04.symm]
    by_cases h4t : 4 ≤ t
    · rw [dif_pos ⟨rfl, h4t⟩, dif_pos h4t]
    · rw [dif_neg (fun h => h4t h.2), dif_neg h4t, map_zero, map_zero]
  have hx_zero : ∀ (r : Fin (t + 1)), r.1 ≠ t → ¬ (4 ≤ t ∧ r.1 = t - 4) →
      x r = (0 : a1Compl r.1 ⊗[ZMod 2] hpA1Mod.carrier (t - r.1)) := fun r hrt hr4 =>
    @Subsingleton.elim _ (tensor_subsingleton_of_left_or_right (Or.inr ⟨fun _ _ => Prod.ext
      (funext fun ⟨h0⟩ => False.elim (hrt (by have := r.isLt; omega)))
      (funext fun ⟨hge⟩ => funext fun ⟨h4⟩ => False.elim (hr4 ⟨by omega, by omega⟩))⟩)) (x r)
      (0 : a1Compl r.1 ⊗[ZMod 2] hpA1Mod.carrier (t - r.1))
  rw [hkun]
  by_cases h4t : 4 ≤ t
  · rw [dif_pos h4t]
    have hx_eq : x = induceSingleVec hpA1Mod t le_rfl (x ⟨t, Nat.lt_succ_self t⟩) +
        induceSingleVec hpA1Mod (t - 4) (Nat.sub_le t 4) (x ⟨t - 4, Nat.lt_succ_of_le (Nat.sub_le t 4)⟩) := funext fun r => by
      change x r = induceSingleVec hpA1Mod t le_rfl (x ⟨t, Nat.lt_succ_self t⟩) r +
        induceSingleVec hpA1Mod (t - 4) (Nat.sub_le t 4) (x ⟨t - 4, Nat.lt_succ_of_le (Nat.sub_le t 4)⟩) r
      by_cases hrt : r.1 = t
      · obtain rfl : r = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hrt
        rw [induceSingleVec_apply_same, induceSingleVec_apply_ne hpA1Mod _ _ _ (show t ≠ t - 4 by omega), add_zero]
      · by_cases hr4 : r.1 = t - 4
        · obtain rfl : r = ⟨t - 4, Nat.lt_succ_of_le (Nat.sub_le t 4)⟩ := Fin.ext hr4
          rw [induceSingleVec_apply_ne hpA1Mod _ _ _ (show t - 4 ≠ t by omega), induceSingleVec_apply_same, zero_add]
        · rw [induceSingleVec_apply_ne hpA1Mod _ _ _ hrt, induceSingleVec_apply_ne hpA1Mod _ _ _ hr4,
            add_zero, hx_zero r hrt (fun h => hr4 h.2)]
    conv_lhs => rw [hx_eq]
    exact (F.map_add _ _).trans (congrArg₂ (· + ·) (hF0 _) (hF4 h4t _))
  · rw [dif_neg h4t]
    have hx_eq : x = induceSingleVec hpA1Mod t le_rfl (x ⟨t, Nat.lt_succ_self t⟩) := funext fun r => by
      by_cases hrt : r.1 = t
      · obtain rfl : r = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hrt; rw [induceSingleVec_apply_same]
      · rw [induceSingleVec_apply_ne hpA1Mod _ _ _ hrt, hx_zero r hrt (fun h => h4t h.1)]
    conv_lhs => rw [hx_eq]
    exact (hF0 _).trans (add_zero _).symm

private lemma hpSmash_kunneth_bijective_of_eval {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (y₀ : Y) (n t : ℕ) (hn : 1 ≤ n) (ht : t < 8)
    (hY_lt : ∀ j < 8, Subsingleton (ReducedCohomology (topSSet Y) (topPt y₀) j))
    (mspinIso : ∀ d < 8, (induceA1ToA trivialA1Module).carrier d ≃ₗ[ZMod 2] topRelCohomology Y {y₀} (d + 8))
    (F : (induceA1ToA hpA1Mod).carrier t →ₗ[ZMod 2]
      topRelCohomology (QuatProjManifold n × Y) (Set.univ ×ˢ ({y₀} : Set Y)) (t + 8))
    (hF : ∀ (r : Fin (t + 1)) (v : a1Compl r.1) (p : hpA1Mod.carrier (t - r.1)),
      F (induceSingleVec hpA1Mod r.1 (Nat.le_of_lt_succ r.2) (v ⊗ₜ[ZMod 2] p)) =
        if h0 : t - r.1 = 0 then
          p.1 ⟨h0⟩ • relCohomologyCast _ _ (by omega : 0 + (r.1 + 8) = t + 8)
            (relCrossProd y₀ (cohomologyOne (topSSet (QuatProjManifold n)))
              ((reducedCohomologyEquivTopRel Y y₀ (r.1 + 8)).symm
                (mspinIso r.1 (by omega) ((induceTrivialEquivA1Compl r.1).symm v))))
        else if h4 : t - r.1 = 4 then
          p.2 ⟨by omega⟩ ⟨by omega⟩ • relCohomologyCast _ _ (by omega : 4 + (r.1 + 8) = t + 8)
            (relCrossProd y₀ (hpGen n)
              ((reducedCohomologyEquivTopRel Y y₀ (r.1 + 8)).symm
                (mspinIso r.1 (by omega) ((induceTrivialEquivA1Compl r.1).symm v))))
        else 0) :
    Function.Bijective F := by
  let eA0 : hpA1Mod.carrier (t - t) ≃ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun p => p.1 ⟨Nat.sub_self t⟩, invFun := fun c => (fun _ => c, fun ⟨h⟩ => False.elim (by omega))
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun _ => Prod.ext (funext fun ⟨_⟩ => rfl) (funext fun ⟨h⟩ => False.elim (by omega)), right_inv := fun _ => rfl }
  let eDom0 : (a1Compl t ⊗[ZMod 2] hpA1Mod.carrier (t - t)) ≃ₗ[ZMod 2] a1Compl t :=
    (TensorProduct.congr (LinearEquiv.refl _ _) eA0).trans (TensorProduct.rid (ZMod 2) (a1Compl t))
  let Φ0 : a1Compl t ≃ₗ[ZMod 2] topCohomology (QuatProjManifold n) 0 ⊗[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) (t + 8 - 0) :=
    (TensorProduct.lid (ZMod 2) (a1Compl t)).symm.trans (TensorProduct.congr (hpCohomologyEquivZMod2 n 0 (Nat.zero_le n)).symm
      ((induceTrivialEquivA1Compl t).symm.trans ((mspinIso t ht).trans
        ((relCohomologyCast _ _ (by omega : t + 8 = t + 8 - 0)).trans (reducedCohomologyEquivTopRel Y y₀ (t + 8 - 0)).symm))))
  have hΦ0_apply : ∀ v : a1Compl t, Φ0 v = cohomologyOne (topSSet (QuatProjManifold n)) ⊗ₜ[ZMod 2]
      ((reducedCohomologyEquivTopRel Y y₀ (t + 8 - 0)).symm
        (relCohomologyCast _ _ (by omega : t + 8 = t + 8 - 0) (mspinIso t ht ((induceTrivialEquivA1Compl t).symm v)))) := fun v =>
    congrArg (· ⊗ₜ[ZMod 2] _) <| (hpCohomologyEquivZMod2 n 0 (Nat.zero_le n)).injective <| by
      change (hpCohomologyEquivZMod2 n 0 (Nat.zero_le n)) ((hpCohomologyEquivZMod2 n 0 (Nat.zero_le n)).symm 1) = _
      rw [LinearEquiv.apply_symm_apply]; exact (hpCohomologyEquivZMod2_genPow n 0 (Nat.zero_le n)).symm
  let Φ4 (h4t : 4 ≤ t) : a1Compl (t - 4) ≃ₗ[ZMod 2]
      topCohomology (QuatProjManifold n) 4 ⊗[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) (t + 8 - 4) :=
    (TensorProduct.lid (ZMod 2) (a1Compl (t - 4))).symm.trans (TensorProduct.congr (hpCohomologyEquivZMod2 n 1 hn).symm
      ((induceTrivialEquivA1Compl (t - 4)).symm.trans ((mspinIso (t - 4) (by omega)).trans
        ((relCohomologyCast _ _ (by omega : (t - 4) + 8 = t + 8 - 4)).trans (reducedCohomologyEquivTopRel Y y₀ (t + 8 - 4)).symm))))
  have hΦ4_apply : ∀ (h4t : 4 ≤ t) (v : a1Compl (t - 4)), Φ4 h4t v = hpGen n ⊗ₜ[ZMod 2]
      ((reducedCohomologyEquivTopRel Y y₀ (t + 8 - 4)).symm
        (relCohomologyCast _ _ (by omega : (t - 4) + 8 = t + 8 - 4)
          (mspinIso (t - 4) (by omega) ((induceTrivialEquivA1Compl (t - 4)).symm v)))) := fun h4t v =>
    congrArg (· ⊗ₜ[ZMod 2] _) <| (hpCohomologyEquivZMod2 n 1 hn).injective <| by
      change (hpCohomologyEquivZMod2 n 1 hn) ((hpCohomologyEquivZMod2 n 1 hn).symm 1) = _
      rw [LinearEquiv.apply_symm_apply]; simpa [hpGenPow_one] using (hpCohomologyEquivZMod2_genPow n 1 hn).symm
  let eDom4 (h4t : 4 ≤ t) : (a1Compl (t - 4) ⊗[ZMod 2] hpA1Mod.carrier (t - (t - 4))) ≃ₗ[ZMod 2] a1Compl (t - 4) :=
    (TensorProduct.congr (LinearEquiv.refl _ _)
      { toFun := fun p : hpA1Mod.carrier (t - (t - 4)) => p.2 ⟨by omega⟩ ⟨by omega⟩
        invFun := fun c => (fun ⟨h0⟩ => False.elim (by omega), fun _ _ => c)
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun _ => Prod.ext (funext fun ⟨h0⟩ => False.elim (by omega)) (funext fun _ => funext fun _ => rfl)
        right_inv := fun _ => rfl }).trans (TensorProduct.rid (ZMod 2) (a1Compl (t - 4)))
  have hF0 : ∀ z, F (induceSingleVec hpA1Mod t le_rfl z) =
      relCohomologyCast _ _ (by omega : 0 + (t + 8 - 0) = t + 8) (TensorProduct.lift (relCrossProd y₀) ((eDom0.trans Φ0) z)) :=
    LinearMap.congr_fun <| TensorProduct.ext' (g := F.comp (induceSingleVec hpA1Mod t le_rfl))
      (h := (relCohomologyCast _ _ (by omega : 0 + (t + 8 - 0) = t + 8)).toLinearMap.comp
        ((TensorProduct.lift (relCrossProd y₀)).comp (eDom0.trans Φ0).toLinearMap)) fun v p => by
      change F (induceSingleVec hpA1Mod t le_rfl (v ⊗ₜ[ZMod 2] p)) = _
      rw [hF ⟨t, Nat.lt_succ_self t⟩ v p, dif_pos (Nat.sub_self t)]
      change _ = relCohomologyCast _ _ _ (TensorProduct.lift (relCrossProd y₀) (Φ0 (p.1 ⟨Nat.sub_self t⟩ • v)))
      have hcast_r0 : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (h1 : 0 + a₁ = t + 8) (h2 : 0 + a₂ = t + 8) (w : topRelCohomology Y {y₀} a₁),
          relCohomologyCast _ _ h1 (relCrossProd y₀ (cohomologyOne (topSSet (QuatProjManifold n))) ((reducedCohomologyEquivTopRel Y y₀ a₁).symm w)) =
          relCohomologyCast _ _ h2 (relCrossProd y₀ (cohomologyOne (topSSet (QuatProjManifold n))) ((reducedCohomologyEquivTopRel Y y₀ a₂).symm (relCohomologyCast _ _ h w))) := by
        rintro _ _ rfl _ _ _; rfl
      have hbody : relCohomologyCast (topSSet (QuatProjManifold n × Y)) (subspaceSubcomplex (QuatProjManifold n × Y) (Set.univ ×ˢ {y₀}))
          (by omega : 0 + (t + 8) = t + 8) (relCrossProd y₀ (cohomologyOne (topSSet (QuatProjManifold n)))
            ((reducedCohomologyEquivTopRel Y y₀ (t + 8)).symm (mspinIso t ht ((induceTrivialEquivA1Compl t).symm v)))) =
          relCohomologyCast (topSSet (QuatProjManifold n × Y)) (subspaceSubcomplex (QuatProjManifold n × Y) (Set.univ ×ˢ {y₀}))
          (by omega : 0 + (t + 8 - 0) = t + 8) (TensorProduct.lift (relCrossProd y₀) (Φ0 v)) := by
        rw [hΦ0_apply v, TensorProduct.lift.tmul]; exact hcast_r0 (by omega : t + 8 = t + 8 - 0) _ _ _
      exact (congrArg (p.1 ⟨Nat.sub_self t⟩ • ·) hbody).trans <|
        ((relCohomologyCast _ _ _).map_smul (p.1 ⟨Nat.sub_self t⟩) _).symm.trans <|
          congrArg (relCohomologyCast _ _ _) <| ((TensorProduct.lift (relCrossProd y₀)).map_smul (p.1 ⟨Nat.sub_self t⟩) _).symm.trans <|
            congrArg (TensorProduct.lift (relCrossProd y₀)) (Φ0.map_smul (p.1 ⟨Nat.sub_self t⟩) v).symm
  have hF4 : ∀ (h4t : 4 ≤ t) z, F (induceSingleVec hpA1Mod (t - 4) (Nat.sub_le t 4) z) =
      relCohomologyCast _ _ (by omega : 4 + (t + 8 - 4) = t + 8) (TensorProduct.lift (relCrossProd y₀) (((eDom4 h4t).trans (Φ4 h4t)) z)) := fun h4t =>
    LinearMap.congr_fun <| TensorProduct.ext' (g := F.comp (induceSingleVec hpA1Mod (t - 4) (Nat.sub_le t 4)))
      (h := (relCohomologyCast _ _ (by omega : 4 + (t + 8 - 4) = t + 8)).toLinearMap.comp
        ((TensorProduct.lift (relCrossProd y₀)).comp ((eDom4 h4t).trans (Φ4 h4t)).toLinearMap)) fun v p => by
      change F (induceSingleVec hpA1Mod (t - 4) (Nat.sub_le t 4) (v ⊗ₜ[ZMod 2] p)) = _
      rw [hF ⟨t - 4, Nat.lt_succ_of_le (Nat.sub_le t 4)⟩ v p, dif_neg (show t - (t - 4) ≠ 0 by omega), dif_pos (show t - (t - 4) = 4 by omega)]
      change _ = relCohomologyCast _ _ _ (TensorProduct.lift (relCrossProd y₀) (Φ4 h4t (p.2 ⟨by omega⟩ ⟨by omega⟩ • v)))
      have hcast_r : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (h1 : 4 + a₁ = t + 8) (h2 : 4 + a₂ = t + 8) (w : topRelCohomology Y {y₀} a₁),
          relCohomologyCast _ _ h1 (relCrossProd y₀ (hpGen n) ((reducedCohomologyEquivTopRel Y y₀ a₁).symm w)) =
          relCohomologyCast _ _ h2 (relCrossProd y₀ (hpGen n) ((reducedCohomologyEquivTopRel Y y₀ a₂).symm (relCohomologyCast _ _ h w))) := by
        rintro _ _ rfl _ _ _; rfl
      have hbody : relCohomologyCast (topSSet (QuatProjManifold n × Y)) (subspaceSubcomplex (QuatProjManifold n × Y) (Set.univ ×ˢ {y₀}))
          (by omega : 4 + (t - 4 + 8) = t + 8) (relCrossProd y₀ (hpGen n)
            ((reducedCohomologyEquivTopRel Y y₀ (t - 4 + 8)).symm (mspinIso (t - 4) (by omega) ((induceTrivialEquivA1Compl (t - 4)).symm v)))) =
          relCohomologyCast (topSSet (QuatProjManifold n × Y)) (subspaceSubcomplex (QuatProjManifold n × Y) (Set.univ ×ˢ {y₀}))
          (by omega : 4 + (t + 8 - 4) = t + 8) (TensorProduct.lift (relCrossProd y₀) (Φ4 h4t v)) := by
        rw [hΦ4_apply h4t v, TensorProduct.lift.tmul]; exact hcast_r (by omega : (t - 4) + 8 = t + 8 - 4) _ _ _
      exact (congrArg (p.2 ⟨by omega⟩ ⟨by omega⟩ • ·) hbody).trans <|
        ((relCohomologyCast _ _ _).map_smul (p.2 ⟨by omega⟩ ⟨by omega⟩) _).symm.trans <|
          congrArg (relCohomologyCast _ _ _) <| ((TensorProduct.lift (relCrossProd y₀)).map_smul (p.2 ⟨by omega⟩ ⟨by omega⟩) _).symm.trans <|
            congrArg (TensorProduct.lift (relCrossProd y₀)) ((Φ4 h4t).map_smul (p.2 ⟨by omega⟩ ⟨by omega⟩) v).symm
  have hfun : (F : _ → _) = relKunnethMap (QuatProjManifold n) Y y₀ (t + 8) ∘ (fun (y : InduceCarrier hpA1Mod t) (i : Fin (t + 8 + 1)) =>
      (if hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ then hi0 ▸ (eDom0.trans Φ0) (y ⟨t, Nat.lt_succ_self t⟩)
       else if hi4 : i = ⟨4, by omega⟩ ∧ 4 ≤ t then hi4.1 ▸ ((eDom4 hi4.2).trans (Φ4 hi4.2)) (y ⟨t - 4, Nat.lt_succ_of_le (Nat.sub_le t 4)⟩)
       else 0)) := funext (hpSmash_kunneth_eq_rhs y₀ n t (eDom0.trans Φ0) (fun h4t => (eDom4 h4t).trans (Φ4 h4t)) F hF0 hF4)
  rw [hfun]
  exact (relKunnethMap_bijective (4 * n) (QuatProjManifold n) Y y₀ (t + 8)).comp <| hpSmash_rhs_bijective y₀ n t
    (fun i hi0 hi4 =>
      if hit : t < i.1 then tensor_subsingleton_of_left_or_right (Or.inr (hY_lt (t + 8 - i.1) (by omega)))
      else tensor_subsingleton_of_left_or_right (Or.inl (hpCohomology_subsingleton_of_not_mod4_or_gt n i.1 (Or.inl (by
        have h0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
        have h4 : i.1 ≠ 4 ∨ ¬ 4 ≤ t := by
          by_cases h : i.1 = 4
          · exact Or.inr fun ht4 => hi4 ⟨Fin.ext h, ht4⟩
          · exact Or.inl h
        omega)))))
    (eDom0.trans Φ0) (fun h4t => (eDom4 h4t).trans (Φ4 h4t))

/-- **Main `(ℍℙ^n)_+ ∧ MSpin` Spectrum Cohomology Theorem:** for every `1 ≤ n` (in particular
`2 ≤ n`), `hpMSpinSpectrumInduceHom n` is bijective in every degree `t < 8`. -/
theorem hpMSpinSpectrumInduceHom_bijective_below_eight (n : ℕ) (hn : 1 ≤ n) (t : ℕ) (ht : t < 8) :
    Function.Bijective ((hpMSpinSpectrumInduceHom n).toFun t) := by
  have : CompactSpace (Mθ spinTheta8) := (mtheta_compact_t2 spinTheta8).1
  have : T2Space (Mθ spinTheta8) := (mtheta_compact_t2 spinTheta8).2
  let eEval := LinearEquiv.ofBijective ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun t)
    (hpSmashMSpin_eval8_bijective n t ht)
  let eRel := halfSmashRelCohEquiv (QuatProjManifold n) hpMSpinCollar8 (t + 8)
  let F := eRel.toLinearMap.comp (eEval.toLinearMap.comp ((hpMSpinSpectrumInduceHom n).toFun t))
  have hF_bij : Function.Bijective F :=
    hpSmash_kunneth_bijective_of_eval (mthetaBase spinTheta8) n t hn ht
      (fun j hj => mtheta_reducedCoh_lt_subsingleton spinTheta8 hj)
      (fun d hd => LinearEquiv.ofBijective (mspinA1InduceMap 8 (mspinAmbientDim 8) (mspinSpinorMult 8) d)
        ((mspin_cohomology_iso_induceA1_below_eight 8 (mspinAmbientDim 8) (mspinSpinorMult 8)
          (by decide) (by decide) (by decide)).1 d hd))
      F (fun r v p => hpSmashMSpin_eval_single n t ht r v p)
  exact (eEval.bijective.of_comp_iff' _).mp ((eRel.bijective.of_comp_iff' _).mp hF_bij)

/-- Concrete non-vacuous sanity check: `H^*(MSpin; 𝔽₂)` and `H^*((ℍℙ²)_+ ∧ MSpin; 𝔽₂)` match
`𝒜 ⊗_{𝒜(1)} 𝔽₂` and `𝒜 ⊗_{𝒜(1)} (𝔽₂ ⊕ Σ⁴ 𝔽₂)` in degrees `0, 4, 5, 7`, with nonzero Thom class. -/
theorem hpMSpinCohomology_sanity :
    Function.Bijective (mspinSpectrumInduceHom.toFun 4) ∧
    Function.Bijective ((hpMSpinSpectrumInduceHom 2).toFun 4) ∧
    Function.Bijective ((hpMSpinSpectrumInduceHom 2).toFun 5) ∧
    Function.Bijective ((hpMSpinSpectrumInduceHom 2).toFun 7) ∧
    mspinSpectrumInduceHom.toFun 0 induceTrivialOne ≠ 0 := by
  refine ⟨mspinSpectrumInduceHom_bijective_below_eight 4 (by decide),
    hpMSpinSpectrumInduceHom_bijective_below_eight 2 (by decide) 4 (by decide),
    hpMSpinSpectrumInduceHom_bijective_below_eight 2 (by decide) 5 (by decide),
    hpMSpinSpectrumInduceHom_bijective_below_eight 2 (by decide) 7 (by decide), fun h0 => ?_⟩
  have htriv : induceTrivialOne = 0 :=
    (mspinSpectrumInduceHom_bijective_below_eight 0 (by decide)).1 (h0.trans (map_zero _).symm)
  exact mspinInduceSetup_sanity.2.2.2 (by rw [htriv, map_zero])

end SymmetryPhysics.Topology.GeometricBordism.HPnMSpinCoh
