/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.WittenStepHomotopy

/-!
# Stable Witten `SU(2)` Anomaly Homomorphism `π₅ˢ((ℍℙ^n)_+ ∧ MSpin) →+ ZMod 2`

Constructs the pointed homotopy `stepMidHomotopy` comparing Whitney-smash and spectrum
stabilization on `Σ ((ℍℙ^n)_+ ∧ MSpin_k)`, proves spectrum-step compatibility
`wittenSpecLevelHom_comp_step`, and descends to the stable homotopy group:

1. **`stepMidHomotopy`:** pointed homotopy on `Σ ((ℍℙ^{k0+1})_+ ∧ MSpin(k, N, m))` interpolating
   `soActThom (rowShiftRot N k0) ∘ thetaClampStructMap fL ∘ suspMap (mspinWhitneySmashAux k N m k0)`
   with `mspinWhitneySmashAux (k + 1) (N + 2) m' k0 ∘ halfSmashMap id (thetaClampStructMap fK) ∘ suspHalfSmashToHalfSmashSusp`.
2. **`wittenSpecLevelHom_comp_step`:** compatibility with `spectrumStepHom (hpSmashMSpinSpectrum n) 5 r`.
3. **`wittenStableHom`:** `stableHomotopyGroup (hpSmashMSpinSpectrum n) 5 →+ ZMod 2` (`1 ≤ n`),
   with `wittenStableHom_of`, `wittenStableHom_surjective`, and concrete witness `wittenStableHom_two_ne_zero`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped BigOperators Classical Quaternion RealInnerProductSpace unitInterval Topology
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Thom
  SymmetryPhysics.Topology.GeometricBordism.Tangential SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
  SymmetryPhysics.Topology.GeometricBordism.StableHomotopy SymmetryPhysics.Topology.GeometricBordism.Theta
  SymmetryPhysics.Topology.GeometricBordism.QuatProj SymmetryPhysics.Topology.GeometricBordism.MSpinSpec

namespace SymmetryPhysics.Topology.GeometricBordism.WittenSU2

/-! ### 1. Pointed Homotopy `stepMidHomotopy` and Endpoints -/

/-- Pointed homotopy on `Σ ((ℍℙ^{k0+1})_+ ∧ MSpin(k, N, m))` comparing Whitney-smash and stabilization. -/
def stepMidHomotopy (k N m m' k0 : ℕ) (hmm' : m ≤ m') :
    C(I × ReducedSuspension (HalfSmash (QuatProjManifold (k0 + 1)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m)))
        (halfSmashBasepoint (QuatProjManifold (k0 + 1)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m))),
      Mθ (spinStructure (k + 5) (N + 2 + 4 * (k0 + 1)) m')) := by
  let θk := spinStructure k N m; let θR := spinStructure (k + 5) (N + 2 + 4 * (k0 + 1)) m'
  let D₁ := DiskBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0)
  let D₂ := DiskBundle (EuclideanSpace ℝ (Fin k)) θk.tautBundle
  haveI : CompactSpace D₂ := (compactT2_diskBundle_spin' k N m).1
  haveI : T2Space D₂ := (compactT2_diskBundle_spin' k N m).2
  haveI : CompactSpace (ThomSpace (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0)) :=
    (thomTautQuatLineHomeomorphQuatProj k0).symm.compactSpace
  haveI : T2Space (ThomSpace (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0)) :=
    (thomTautQuatLineHomeomorphQuatProj k0).isEmbedding.t2Space
  let u0Fun : D₁ × D₂ × I → EuclideanSpace ℝ (Fin (N + 2 + 4 * (k0 + 1))) := fun ⟨d₁, d₂, s⟩ =>
    let w₂ := mspinWhitneyScale (d₂.1.2.1, quatToRealEquiv (k0 + 1) d₁.1.2.1)
    soActVec (rowShiftRot N k0) (radialScale 1 ‖w₂‖ |2 * s.1 - 1| •
      snocPad (by omega : N + 4 * (k0 + 1) + 1 ≤ N + 2 + 4 * (k0 + 1)) w₂ (2 * s.1 - 1))
  let u1Fun : D₁ × D₂ × I → EuclideanSpace ℝ (Fin (N + 2 + 4 * (k0 + 1))) := fun ⟨d₁, d₂, s⟩ =>
    let w₂' := radialScale 1 ‖d₂.1.2.1‖ |2 * s.1 - 1| • snocPad (by omega : N + 1 ≤ N + 2) d₂.1.2.1 (2 * s.1 - 1)
    mspinWhitneyScale (w₂', quatToRealEquiv (k0 + 1) d₁.1.2.1)
  have hv₁_c : Continuous (fun p : D₁ × D₂ × I => quatToRealEquiv (k0 + 1) p.1.1.2.1) :=
    (quatToRealEquiv (k0 + 1)).continuous.comp (continuous_snd.comp ((isInducing_hpTautEmbed k0).continuous.comp (continuous_subtype_val.comp continuous_fst)))
  have hv₂_c : Continuous (fun p : D₁ × D₂ × I => p.2.1.1.2.1) :=
    continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp ((Pullback.continuous_lift _ _ θk.map).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))
  have ht_c : Continuous (fun p : D₁ × D₂ × I => (2 : ℝ) * p.2.2.1 - 1) :=
    (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).sub continuous_const
  have hu0_c : Continuous u0Fun :=
    (continuous_soActVec' (rowShiftRot N k0)).comp
      (continuous_radialScale1_snocPad (by omega) (continuous_mspinWhitneyScale.comp (hv₂_c.prodMk hv₁_c)) ht_c)
  have hu1_c : Continuous u1Fun :=
    continuous_mspinWhitneyScale.comp ((continuous_radialScale1_snocPad (by omega) hv₂_c ht_c).prodMk hv₁_c)
  let rawD : I × D₁ × D₂ × I → Mθ θR := fun ⟨τ, d₁, d₂, s⟩ =>
    thomMk (F := EuclideanSpace ℝ (Fin (k + 5))) (E := θR.tautBundle)
      ⟨Bundle.TotalSpace.mk (stepMidBase k N m m' k0 hmm' (τ, d₁.1.1, d₂.1.1))
        ⟨stepMidBlend τ (u0Fun (d₁, d₂, s)) (u1Fun (d₁, d₂, s)), stepMid_vec_mem_taut k N m m' k0 hmm' τ d₁ d₂ s⟩,
        by change ‖stepMidBlend τ _ _‖ ≤ 1
           rw [norm_stepMidBlend _ _ _ (stepMid_inner_nonneg _ _ _)]
           have hle := (stepMid_norm_u0_u1_le d₂.1.2.1 d₂.2 (quatToRealEquiv (k0 + 1) d₁.1.2.1)
             (by rw [(quatToRealEquiv (k0 + 1)).norm_map]; exact d₁.2) s).1
           nlinarith [hle.1, hle.2, τ.2.1, τ.2.2]⟩
  have hrawD : Continuous rawD := by
    refine continuous_thomMk.comp (Continuous.subtype_mk ?_ _)
    rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin (k + 5))) (TautFiber (k + 5) (N + 2 + 4 * (k0 + 1))) θR.map).continuous_iff]
    have hB₁ : Continuous (fun p : I × D₁ × D₂ × I => p.2.1.1.1) :=
      continuous_fst.comp ((isInducing_hpTautEmbed k0).continuous.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
    have hB₂ : Continuous (fun p : I × D₁ × D₂ × I => p.2.2.1.1.1) :=
      (Pullback.continuous_proj _ _ θk.map).comp (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    have hbase := (stepMidBase k N m m' k0 hmm').continuous.comp (continuous_fst.prodMk (hB₁.prodMk hB₂))
    exact hbase.prodMk <| (isInducing_tautEmbed (k + 5) (N + 2 + 4 * (k0 + 1))).continuous_iff.mpr <|
      (θR.map.continuous.comp hbase).prodMk <|
      continuous_stepMidBlend Prod.fst (fun p => u0Fun p.2) (fun p => u1Fun p.2)
        continuous_fst (hu0_c.comp continuous_snd) (hu1_c.comp continuous_snd) fun p => stepMid_inner_nonneg _ _ _
  have hrawD_bd : ∀ τ d₁ d₂ s, (‖d₁.1.2.1‖ = 1 ∨ ‖d₂.1.2.1‖ = 1 ∨ s = 0 ∨ s = 1) → rawD (τ, d₁, d₂, s) = mthetaBase θR := fun τ d₁ d₂ s hbd => by
    apply thomMk_eq_basepoint_of_norm_eq_one
    change ‖stepMidBlend τ _ _‖ = 1
    rw [norm_stepMidBlend _ _ _ (stepMid_inner_nonneg _ _ _)]
    have h1 := (stepMid_norm_u0_u1_le d₂.1.2.1 d₂.2 (quatToRealEquiv (k0 + 1) d₁.1.2.1)
      (by rw [(quatToRealEquiv (k0 + 1)).norm_map]; exact d₁.2) s).2
      (hbd.imp (fun h => by rw [(quatToRealEquiv (k0 + 1)).norm_map]; exact h) id)
    rw [h1.1, h1.2]; ring
  let onSum : I × (D₁ ⊕ PUnit.{1}) × (D₂ ⊕ PUnit.{1}) × I → Mθ θR := fun ⟨τ, o₁, o₂, s⟩ =>
    match o₁, o₂ with
    | Sum.inl d₁, Sum.inl d₂ => rawD (τ, d₁, d₂, s)
    | _, _ => mthetaBase θR
  have honSum : Continuous onSum := by
    let e₁ : (D₁ ⊕ PUnit.{1}) × (D₂ ⊕ PUnit.{1}) × I ≃ₜ (D₁ × (D₂ ⊕ PUnit.{1}) × I) ⊕ (PUnit.{1} × (D₂ ⊕ PUnit.{1}) × I) :=
      Homeomorph.sumProdDistrib
    let e₂ : D₁ × (D₂ ⊕ PUnit.{1}) × I ≃ₜ (D₁ × D₂ × I) ⊕ (D₁ × PUnit.{1} × I) :=
      (Homeomorph.prodCongr (Homeomorph.refl D₁) Homeomorph.sumProdDistrib).trans Homeomorph.prodSumDistrib
    let e : I × (D₁ ⊕ PUnit.{1}) × (D₂ ⊕ PUnit.{1}) × I ≃ₜ
        ((I × D₁ × D₂ × I) ⊕ (I × D₁ × PUnit.{1} × I)) ⊕ (I × PUnit.{1} × (D₂ ⊕ PUnit.{1}) × I) :=
      (Homeomorph.prodCongr (Homeomorph.refl I) e₁).trans
        (Homeomorph.prodSumDistrib.trans
          (Homeomorph.sumCongr ((Homeomorph.prodCongr (Homeomorph.refl I) e₂).trans Homeomorph.prodSumDistrib) (Homeomorph.refl _)))
    have hcomp : onSum = (Sum.elim (Sum.elim rawD (fun _ => mthetaBase θR)) (fun _ => mthetaBase θR)) ∘ e := by
      funext ⟨τ, o₁, o₂, s⟩; cases o₁ <;> cases o₂ <;> rfl
    rw [hcomp]
    exact (Continuous.sumElim (Continuous.sumElim hrawD continuous_const) continuous_const).comp e.continuous
  let onT₁ : I × ThomSpace (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0) × (D₂ ⊕ PUnit.{1}) × I → Mθ θR :=
    fun ⟨τ, x₁, o₂, s⟩ => Quotient.liftOn x₁ (fun o₁ => onSum (τ, o₁, o₂, s)) fun a b h => by
      rcases h with rfl | ⟨ha, hb⟩; · rfl
      cases o₂ with
      | inr _ => cases a <;> cases b <;> rfl
      | inl d₂ =>
        have hbd : ∀ o, isThomBoundary o → onSum (τ, o, Sum.inl d₂, s) = mthetaBase θR := fun o ho => by
          cases o with | inr _ => rfl | inl d₁ => exact hrawD_bd τ d₁ d₂ s (Or.inl ho)
        rw [hbd a ha, hbd b hb]
  have honT₁ : Continuous onT₁ :=
    (isQuotientMap_prodMap_compact_left (K := I) (isQuotientMap_prodMap_compact_right (K := (D₂ ⊕ PUnit.{1}) × I)
      (isQuotientMap_quotient_mk' (s := thomSetoid (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0))))).continuous_iff.mpr honSum
  let onT₂ : I × ThomSpace (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0) × Mθ θk × I → Mθ θR :=
    fun ⟨τ, x₁, y, s⟩ => Quotient.liftOn y (fun o₂ => onT₁ (τ, x₁, o₂, s)) fun a b h => by
      rcases h with rfl | ⟨ha, hb⟩; · rfl
      refine Quotient.inductionOn x₁ fun o₁ => ?_
      cases o₁ with
      | inr _ => cases a <;> cases b <;> rfl
      | inl d₁ =>
        have hbd : ∀ o, isThomBoundary o → onSum (τ, Sum.inl d₁, o, s) = mthetaBase θR := fun o ho => by
          cases o with | inr _ => rfl | inl d₂ => exact hrawD_bd τ d₁ d₂ s (Or.inr (Or.inl ho))
        change onSum (τ, Sum.inl d₁, a, s) = onSum (τ, Sum.inl d₁, b, s)
        rw [hbd a ha, hbd b hb]
  have honT₂ : Continuous onT₂ :=
    (isQuotientMap_prodMap_compact_left (K := I) (isQuotientMap_prodMap_compact_left (K := ThomSpace _ _)
      (isQuotientMap_prodMap_compact_right (K := I) (isQuotientMap_quotient_mk' (s := thomSetoid _ θk.tautBundle))))).continuous_iff.mpr honT₁
  let onProdSum : I × ((QuatProjManifold (k0 + 1) × Mθ θk) ⊕ PUnit.{1}) × I → Mθ θR :=
    fun ⟨τ, o, s⟩ => match o with
      | Sum.inl ⟨x, y⟩ => onT₂ (τ, (thomTautQuatLineHomeomorphQuatProj k0).symm x, y, s)
      | Sum.inr _ => mthetaBase θR
  have honProdSum : Continuous onProdSum := by
    let eH : I × ((QuatProjManifold (k0 + 1) × Mθ θk) ⊕ PUnit.{1}) × I ≃ₜ
        (I × (QuatProjManifold (k0 + 1) × Mθ θk) × I) ⊕ (I × PUnit.{1} × I) :=
      (Homeomorph.prodCongr (Homeomorph.refl I) Homeomorph.sumProdDistrib).trans Homeomorph.prodSumDistrib
    have hcomp : onProdSum = Sum.elim (fun p : I × (QuatProjManifold (k0 + 1) × Mθ θk) × I =>
        onT₂ (p.1, (thomTautQuatLineHomeomorphQuatProj k0).symm p.2.1.1, p.2.1.2, p.2.2)) (fun _ => mthetaBase θR) ∘ eH := by
      funext ⟨τ, o, s⟩; cases o <;> rfl
    rw [hcomp]
    exact (Continuous.sumElim (honT₂.comp (continuous_fst.prodMk
      (((thomTautQuatLineHomeomorphQuatProj k0).symm.continuous.comp (continuous_fst.comp (continuous_fst.comp continuous_snd))).prodMk
        ((continuous_snd.comp (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)))))
      continuous_const).comp eH.continuous
  let onHS : I × HalfSmash (QuatProjManifold (k0 + 1)) (Mθ θk) (mthetaBase θk) × I → Mθ θR :=
    fun ⟨τ, z, s⟩ => Quotient.liftOn z (fun o => onProdSum (τ, o, s)) fun a b h => by
      rcases h with rfl | ⟨ha, hb⟩; · rfl
      have hbd : ∀ o, isHalfSmashBase (mthetaBase θk) o → onProdSum (τ, o, s) = mthetaBase θR := fun o ho => by
        cases o with
        | inr _ => rfl
        | inl p =>
          change onT₂ (τ, (thomTautQuatLineHomeomorphQuatProj k0).symm p.1, p.2, s) = mthetaBase θR
          have hp2 : p.2 = mthetaBase θk := ho; rw [hp2]
          generalize (thomTautQuatLineHomeomorphQuatProj k0).symm p.1 = t₁
          exact Quotient.inductionOn t₁ fun o₁ => by cases o₁ <;> rfl
      rw [hbd a ha, hbd b hb]
  have honHS : Continuous onHS :=
    (isQuotientMap_prodMap_compact_left (K := I) (isQuotientMap_prodMap_compact_right (K := I)
      (isQuotientMap_quotient_mk' (s := halfSmashSetoid (QuatProjManifold (k0 + 1)) (Mθ θk) (mthetaBase θk))))).continuous_iff.mpr honProdSum
  refine ⟨fun ⟨τ, w⟩ => Quotient.liftOn w (fun p => onHS (τ, p.1, p.2)) fun p q h => ?_,
    (isQuotientMap_prodMap_compact_left (K := I) (isQuotientMap_quotient_mk' (s := suspSetoid _ _))).continuous_iff.mpr honHS⟩
  rcases h with rfl | ⟨hp, hq⟩; · rfl
  have hbd : ∀ r : HalfSmash (QuatProjManifold (k0 + 1)) (Mθ θk) (mthetaBase θk) × I,
      isSuspBoundary (halfSmashBasepoint (QuatProjManifold (k0 + 1)) (Mθ θk) (mthetaBase θk)) r →
        onHS (τ, r.1, r.2) = mthetaBase θR := fun ⟨z, s⟩ hr => by
    rcases hr with hz | hs
    · rw [hz]; rfl
    · refine Quotient.inductionOn z fun o => ?_
      cases o with
      | inr _ => rfl
      | inl p =>
        change onT₂ (τ, (thomTautQuatLineHomeomorphQuatProj k0).symm p.1, p.2, s) = mthetaBase θR
        generalize (thomTautQuatLineHomeomorphQuatProj k0).symm p.1 = t₁
        refine Quotient.inductionOn t₁ fun o₁ => Quotient.inductionOn p.2 fun o₂ => ?_
        cases o₁ with | inr _ => rfl | inl d₁ => cases o₂ with | inr _ => rfl | inl d₂ => exact hrawD_bd τ d₁ d₂ s (Or.inr (Or.inr hs))
  rw [hbd p hp, hbd q hq]

lemma stepMidHomotopy_base (k N m m' k0 : ℕ) (hmm' : m ≤ m') (τ : I) :
    stepMidHomotopy k N m m' k0 hmm' (τ, suspBasepoint _) = mthetaBase _ := rfl

lemma stepMidHomotopy_zero (k N m m' k0 : ℕ) (hmm' : m ≤ m')
    (w : ReducedSuspension (HalfSmash (QuatProjManifold (k0 + 1)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m)))
      (halfSmashBasepoint (QuatProjManifold (k0 + 1)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m)))) :
    stepMidHomotopy k N m m' k0 hmm' (0, w) =
      soActThom (θ := spinStructure (k + 5) (N + 2 + 4 * (k0 + 1)) m') (rowShiftRot N k0)
        (thetaClampStructMap (spinStabHom (k + 4) (N + 4 * (k0 + 1)) (N + 2 + 4 * (k0 + 1)) m m' (by omega) hmm')
          (suspMap (mspinWhitneySmashAux k N m k0) (mspinWhitneySmashAux_base k N m k0) w)) := by
  let θR := spinStructure (k + 5) (N + 2 + 4 * (k0 + 1)) m'
  let fL := spinStabHom (k + 4) (N + 4 * (k0 + 1)) (N + 2 + 4 * (k0 + 1)) m m' (by omega) hmm'
  refine Quotient.inductionOn w fun ⟨z, s⟩ => Quotient.inductionOn z fun o => ?_
  cases o with
  | inr _ =>
    change mthetaBase θR = soActThom (θ := θR) (rowShiftRot N k0)
      (thetaClampStructMap fL (suspMk _ (mspinWhitneySmashAux k N m k0 (halfSmashBasepoint _ _ _)) s))
    rw [mspinWhitneySmashAux_base, suspMk_eq_basepoint (Or.inl rfl), thetaClampStructMap_base, soActThom_base]
  | inl p =>
    obtain ⟨x, y⟩ := p
    obtain ⟨t₁, rfl⟩ : ∃ t₁, thomTautQuatLineHomeomorphQuatProj k0 t₁ = x := (thomTautQuatLineHomeomorphQuatProj k0).surjective x
    refine Quotient.inductionOn t₁ fun o₁ => Quotient.inductionOn y fun o₂ => ?_
    cases o₁ with
    | inr _ =>
      change Quotient.liftOn ((thomTautQuatLineHomeomorphQuatProj k0).symm (thomTautQuatLineHomeomorphQuatProj k0 (thomBasepoint _ _))) _ _ = _
      rw [Homeomorph.symm_apply_apply]
      change mthetaBase θR = soActThom (θ := θR) (rowShiftRot N k0)
        (thetaClampStructMap fL (suspMk _ (mspinWhitneySmashAux k N m k0 (halfSmashMk _ _)) s))
      have h1 : mspinWhitneySmashAux k N m k0 (halfSmashMk (thomTautQuatLineHomeomorphQuatProj k0 (thomBasepoint _ _)) (Quotient.mk _ o₂)) = mthetaBase _ := by
        cases o₂ with
        | inr _ => change mspinWhitneySmashAux k N m k0 (halfSmashMk _ (mthetaBase _)) = mthetaBase _; rw [halfSmashMk_base, mspinWhitneySmashAux_base]
        | inl d₂ =>
          change mspinWhitneySmashAux k N m k0 (halfSmashMk (thomTautQuatLineHomeomorphQuatProj k0 (thomBasepoint _ _)) (thomMk d₂)) = mthetaBase _
          dsimp only [mspinWhitneySmashAux, ContinuousMap.coe_mk]; rw [halfSmashLift_mk]
          change Quotient.liftOn (thomMk d₂) _ _ = _; rw [show thomMk d₂ = Quotient.mk _ (Sum.inl d₂) from rfl, Quotient.liftOn_mk]
          change Quotient.liftOn ((thomTautQuatLineHomeomorphQuatProj k0).symm (thomTautQuatLineHomeomorphQuatProj k0 (thomBasepoint _ _))) _ _ = _
          rw [Homeomorph.symm_apply_apply]; rfl
      change mthetaBase θR = soActThom (θ := θR) (rowShiftRot N k0)
        (thetaClampStructMap fL (suspMk _ (mspinWhitneySmashAux k N m k0
          (halfSmashMk (thomTautQuatLineHomeomorphQuatProj k0 (thomBasepoint _ _)) (Quotient.mk _ o₂))) s))
      rw [h1, suspMk_eq_basepoint (Or.inl rfl), thetaClampStructMap_base, soActThom_base]
    | inl d₁ =>
      cases o₂ with
      | inr _ =>
        change Quotient.liftOn ((thomTautQuatLineHomeomorphQuatProj k0).symm (thomTautQuatLineHomeomorphQuatProj k0 (thomMk d₁))) _ _ = _
        rw [Homeomorph.symm_apply_apply]
        change mthetaBase θR = soActThom (θ := θR) (rowShiftRot N k0)
          (thetaClampStructMap fL (suspMk _ (mspinWhitneySmashAux k N m k0 (halfSmashMk _ (mthetaBase _))) s))
        rw [halfSmashMk_base, mspinWhitneySmashAux_base, suspMk_eq_basepoint (Or.inl rfl), thetaClampStructMap_base, soActThom_base]
      | inl d₂ =>
        change Quotient.liftOn ((thomTautQuatLineHomeomorphQuatProj k0).symm (thomTautQuatLineHomeomorphQuatProj k0 (thomMk d₁))) _ _ = _
        rw [Homeomorph.symm_apply_apply]
        change thomMk _ = soActThom (θ := θR) (rowShiftRot N k0)
          (thetaClampStructMap fL (suspMk _ (mspinWhitneySmashAux k N m k0 (halfSmashMk (thomTautQuatLineHomeomorphQuatProj k0 (thomMk d₁)) (thomMk d₂))) s))
        rw [mspinWhitneySmashAux_mk]
        refine congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext (stepMidBase_zero k N m m' k0 hmm' d₁.1.1 d₂.1.1) ?_))
        exact (show ∀ {b₁ b₂ : θR.B} (h : b₁ = b₂) (v₁ : θR.tautBundle b₁) (v₂ : θR.tautBundle b₂), v₁.1 = v₂.1 → HEq v₁ v₂ from
          by rintro b₁ _ rfl v₁ v₂ hv; exact heq_of_eq (Subtype.ext hv)) (stepMidBase_zero k N m m' k0 hmm' d₁.1.1 d₂.1.1) _ _ (stepMidBlend_zero _ _)

lemma stepMidHomotopy_one (k N m m' k0 : ℕ) (hmm' : m ≤ m')
    (w : ReducedSuspension (HalfSmash (QuatProjManifold (k0 + 1)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m)))
      (halfSmashBasepoint (QuatProjManifold (k0 + 1)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m)))) :
    stepMidHomotopy k N m m' k0 hmm' (1, w) =
      mspinWhitneySmashAux (k + 1) (N + 2) m' k0
        (halfSmashMap (ContinuousMap.id _) (thetaClampStructMap (spinStabHom k N (N + 2) m m' (by omega) hmm'))
          (thetaClampStructMap_base _)
          (suspHalfSmashToHalfSmashSusp (QuatProjManifold (k0 + 1)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m)) w)) := by
  let θR := spinStructure (k + 5) (N + 2 + 4 * (k0 + 1)) m'
  let fK := spinStabHom k N (N + 2) m m' (by omega) hmm'
  refine Quotient.inductionOn w fun ⟨z, s⟩ => Quotient.inductionOn z fun o => ?_
  cases o with
  | inr _ =>
    change mthetaBase θR = mspinWhitneySmashAux (k + 1) (N + 2) m' k0
      (halfSmashMap (ContinuousMap.id (QuatProjManifold (k0 + 1))) (thetaClampStructMap fK) (thetaClampStructMap_base fK)
        (halfSmashBasepoint _ _ _))
    rw [halfSmashMap_basepoint, mspinWhitneySmashAux_base]
  | inl p =>
    obtain ⟨x, y⟩ := p
    obtain ⟨t₁, rfl⟩ : ∃ t₁, thomTautQuatLineHomeomorphQuatProj k0 t₁ = x := (thomTautQuatLineHomeomorphQuatProj k0).surjective x
    refine Quotient.inductionOn t₁ fun o₁ => Quotient.inductionOn y fun o₂ => ?_
    cases o₁ with
    | inr _ =>
      change Quotient.liftOn ((thomTautQuatLineHomeomorphQuatProj k0).symm (thomTautQuatLineHomeomorphQuatProj k0 (thomBasepoint _ _))) _ _ = _
      rw [Homeomorph.symm_apply_apply]
      change mthetaBase θR = mspinWhitneySmashAux (k + 1) (N + 2) m' k0 (halfSmashMk (thomTautQuatLineHomeomorphQuatProj k0 (thomBasepoint _ _)) _)
      cases o₂ with
      | inr _ =>
        change mthetaBase θR = mspinWhitneySmashAux (k + 1) (N + 2) m' k0 (halfSmashMk _ (thetaClampStructMap fK (suspMk _ (mthetaBase _) s)))
        rw [suspMk_eq_basepoint (Or.inl rfl), thetaClampStructMap_base, halfSmashMk_base, mspinWhitneySmashAux_base]
      | inl d₂ =>
        dsimp only [mspinWhitneySmashAux, ContinuousMap.coe_mk]; rw [halfSmashLift_mk]
        change _ = Quotient.liftOn (thomMk _) _ _; rw [show thomMk _ = Quotient.mk _ (Sum.inl _) from rfl, Quotient.liftOn_mk]
        change _ = Quotient.liftOn ((thomTautQuatLineHomeomorphQuatProj k0).symm (thomTautQuatLineHomeomorphQuatProj k0 (thomBasepoint _ _))) _ _
        rw [Homeomorph.symm_apply_apply]; rfl
    | inl d₁ =>
      cases o₂ with
      | inr _ =>
        change Quotient.liftOn ((thomTautQuatLineHomeomorphQuatProj k0).symm (thomTautQuatLineHomeomorphQuatProj k0 (thomMk d₁))) _ _ = _
        rw [Homeomorph.symm_apply_apply]
        change mthetaBase θR = mspinWhitneySmashAux (k + 1) (N + 2) m' k0 (halfSmashMk _ (thetaClampStructMap fK (suspMk _ (mthetaBase _) s)))
        rw [suspMk_eq_basepoint (Or.inl rfl), thetaClampStructMap_base, halfSmashMk_base, mspinWhitneySmashAux_base]
      | inl d₂ =>
        change Quotient.liftOn ((thomTautQuatLineHomeomorphQuatProj k0).symm (thomTautQuatLineHomeomorphQuatProj k0 (thomMk d₁))) _ _ = _
        rw [Homeomorph.symm_apply_apply]
        change thomMk _ = mspinWhitneySmashAux (k + 1) (N + 2) m' k0 (halfSmashMk (thomTautQuatLineHomeomorphQuatProj k0 (thomMk d₁)) (thomMk _))
        rw [mspinWhitneySmashAux_mk]
        refine congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext (stepMidBase_one k N m m' k0 hmm' d₁.1.1 d₂.1.1) ?_))
        exact (show ∀ {b₁ b₂ : θR.B} (h : b₁ = b₂) (v₁ : θR.tautBundle b₁) (v₂ : θR.tautBundle b₂), v₁.1 = v₂.1 → HEq v₁ v₂ from
          by rintro b₁ _ rfl v₁ v₂ hv; exact heq_of_eq (Subtype.ext hv)) (stepMidBase_one k N m m' k0 hmm' d₁.1.1 d₂.1.1) _ _ (stepMidBlend_one _ _)

/-! ### 2. Spectrum-Step Compatibility and Stable Witten Homomorphism -/

private lemma halfSmashMap_congr_right {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {y₀ : Y} {z₀ : Z} (f₁ f₂ : C(Y, Z)) (hf₁ : f₁ y₀ = z₀) (hf₂ : f₂ y₀ = z₀) (h : ∀ y, f₁ y = f₂ y)
    (w : HalfSmash X Y y₀) :
    halfSmashMap (ContinuousMap.id X) f₁ hf₁ w = halfSmashMap (ContinuousMap.id X) f₂ hf₂ w :=
  Quotient.inductionOn w fun o => by cases o with | inr _ => rfl | inl p => exact congrArg (halfSmashMk p.1) (h p.2)

private lemma thetaRadialHomotopy_homotopicRel {k N N' : ℕ} {hNN' : N + 1 ≤ N'}
    {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    ContinuousMap.HomotopicRel (thetaStructMap f) (thetaClampStructMap f) {suspBasepoint (mthetaBase θ)} :=
  ⟨{ toContinuousMap := thetaRadialHomotopy f
     map_zero_left := thetaRadialHomotopy_zero f
     map_one_left := fun _ => rfl
     prop' := fun _ _ hz => by rw [Set.mem_singleton_iff.mp hz]; rfl }⟩

private lemma halfSmash_homotopicRel_right {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {y₀ : Y} {z₀ : Z} {f₀ f₁ : C(Y, Z)} (hf₀ : f₀ y₀ = z₀) (hf₁ : f₁ y₀ = z₀)
    (h : ContinuousMap.HomotopicRel f₀ f₁ {y₀}) :
    ContinuousMap.HomotopicRel (halfSmashMap (ContinuousMap.id X) f₀ hf₀)
      (halfSmashMap (ContinuousMap.id X) f₁ hf₁) {halfSmashBasepoint X Y y₀} := by
  obtain ⟨H⟩ := h
  let radMap : I → C(Y, Z) := fun τ =>
    ⟨fun y => H (τ, y), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hrad_base : ∀ τ, radMap τ y₀ = z₀ := fun τ => (H.prop' τ y₀ (Set.mem_singleton y₀)).trans hf₀
  let onP : I × ((X × Y) ⊕ PUnit.{1}) → HalfSmash X Z z₀ := fun ⟨τ, o⟩ =>
    match o with | Sum.inl ⟨x, y⟩ => halfSmashMk x (H (τ, y)) | Sum.inr _ => halfSmashBasepoint _ _ _
  have honP : Continuous onP := by
    let e : I × ((X × Y) ⊕ PUnit.{1}) ≃ₜ (I × X × Y) ⊕ (I × PUnit.{1}) := Homeomorph.prodSumDistrib
    have hc : onP = Sum.elim (fun p : I × X × Y => halfSmashMk p.2.1 (H (p.1, p.2.2)))
        (fun _ => halfSmashBasepoint _ _ _) ∘ e := by funext ⟨τ, o⟩; cases o <;> rfl
    rw [hc]
    exact (Continuous.sumElim (continuous_quotient_mk'.comp <| continuous_inl.comp <|
      (continuous_fst.comp continuous_snd).prodMk (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
      continuous_const).comp e.continuous
  have hlift : Continuous (fun p : I × HalfSmash X Y y₀ =>
      halfSmashMap (y₂ := z₀) (ContinuousMap.id X) (radMap p.1) (hrad_base p.1) p.2) :=
    (isQuotientMap_prodMap_compact_left (K := I) (isQuotientMap_quotient_mk' (s := halfSmashSetoid X Y y₀))).continuous_iff.mpr <|
      honP.congr fun ⟨τ, o⟩ => by cases o <;> rfl
  exact ⟨{
    toContinuousMap := ⟨fun p => halfSmashMap (y₂ := z₀) (ContinuousMap.id X) (radMap p.1) (hrad_base p.1) p.2, hlift⟩
    map_zero_left := fun w => halfSmashMap_congr_right (radMap 0) f₀ (hrad_base 0) hf₀ H.map_zero_left w
    map_one_left := fun w => halfSmashMap_congr_right (radMap 1) f₁ (hrad_base 1) hf₁ H.map_one_left w
    prop' := fun τ _ hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact (halfSmashMap_basepoint (ContinuousMap.id X) (radMap τ) (hrad_base τ)).trans
        (halfSmashMap_basepoint (ContinuousMap.id X) f₀ hf₀).symm }⟩

private lemma halfSmash_thetaRadialHomotopy {k N N' : ℕ} {hNN' : N + 1 ≤ N'}
    {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') (X : Type) [TopologicalSpace X] :
    ContinuousMap.HomotopicRel
      ((halfSmashMap (ContinuousMap.id X) (thetaStructMap f) (thetaStructMap_base f)).comp
        (suspHalfSmashToHalfSmashSusp X (Mθ θ) (mthetaBase θ)))
      ((halfSmashMap (ContinuousMap.id X) (thetaClampStructMap f) (thetaClampStructMap_base f)).comp
        (suspHalfSmashToHalfSmashSusp X (Mθ θ) (mthetaBase θ)))
      {suspBasepoint (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))} := by
  obtain ⟨H⟩ := halfSmash_homotopicRel_right (X := X) (thetaStructMap_base f) (thetaClampStructMap_base f)
    (thetaRadialHomotopy_homotopicRel f)
  let q := suspHalfSmashToHalfSmashSusp X (Mθ θ) (mthetaBase θ)
  have hq : q (suspBasepoint (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))) =
      halfSmashBasepoint X (ReducedSuspension (Mθ θ) (mthetaBase θ)) (suspBasepoint (mthetaBase θ)) := rfl
  exact ⟨{
    toContinuousMap := ⟨fun p => H (p.1, q p.2), H.continuous.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))⟩
    map_zero_left := fun w => H.map_zero_left (q w)
    map_one_left := fun w => H.map_one_left (q w)
    prop' := fun τ _ hz => by rw [Set.mem_singleton_iff.mp hz]; exact H.prop' τ (q _) (by rw [hq]; rfl) }⟩

private lemma piDegCast_inducedAddHom_susp {a b : ℕ} (hab : a = b)
    [Nontrivial (Fin a)] [Nontrivial (Fin (a + 1))]
    [Nontrivial (Fin b)] [Nontrivial (Fin (b + 1))]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (g : C(ReducedSuspension X x₀, Y)) (hg : g (suspBasepoint x₀) = y₀)
    (z : PointedHomotopyGroup a X x₀) :
    piDegCast (congrArg (· + 1) hab) (inducedAddHom (a + 1) g hg (suspHomotopyHom a x₀ z)) =
      inducedAddHom (b + 1) g hg (suspHomotopyHom b x₀ (piDegCast hab z)) := by
  subst hab; rfl

private lemma halfSmash_mthetaSpectrum_structMap_eq (X : Type) [TopologicalSpace X]
    (D : TangentialSpectrumData) (k : ℕ) :
    (halfSmashSpectrum X (mthetaSpectrum D)).structMap k = halfSmashStructMap X (D.stabHom k) := rfl

private lemma inducedAddHom_eq_of_eq {n : ℕ} [Nontrivial (Fin n)] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} {f₁ f₂ : C(X, Y)} (h : f₁ = f₂) (hf₁ : f₁ x₀ = y₀) (hf₂ : f₂ x₀ = y₀) :
    inducedAddHom n f₁ hf₁ = inducedAddHom n f₂ hf₂ := by subst h; rfl

private lemma inducedAddHom_comp_apply {n : ℕ} [Nontrivial (Fin n)] {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {x₀ : X} {y₀ : Y} {z₀ : Z}
    (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y)) (hf : f x₀ = y₀) (z : PointedHomotopyGroup n X x₀) :
    inducedAddHom n (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) z =
      inducedAddHom n g hg (inducedAddHom n f hf z) :=
  DFunLike.congr_fun (inducedAddHom_comp n g hg f hf) z

private lemma halfSmashClamp_base (X : Type*) [TopologicalSpace X] {k N N' : ℕ} {hNN' : N + 1 ≤ N'}
    {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    ((halfSmashMap (ContinuousMap.id X) (thetaClampStructMap f) (thetaClampStructMap_base f)).comp
      (suspHalfSmashToHalfSmashSusp X (Mθ θ) (mthetaBase θ)))
      (suspBasepoint (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))) =
      halfSmashBasepoint X (Mθ θ') (mthetaBase θ') :=
  halfSmashMap_basepoint (ContinuousMap.id X) (thetaClampStructMap f) (thetaClampStructMap_base f)

private lemma wittenLevelHom_step_gen (k N N' m m' k0 : ℕ) (hN' : N' = N + 2)
    (hNN' : N + 1 ≤ N') (hmm' : m ≤ m') (hN : (k + 4) + 3 ≤ N + 4 * (k0 + 1)) (hm : 2 ≤ m)
    [Nontrivial (Fin (5 + k))] [Nontrivial (Fin (5 + (k + 1)))]
    (fK : TangentialHom (padStructure (spinStructure k N m).stabilize hNN') (spinStructure (k + 1) N' m'))
    (hfK : fK = spinStabHom k N N' m m' hNN' hmm')
    (y : PointedHomotopyGroup (5 + k)
      (HalfSmash (QuatProjManifold (k0 + 1)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m)))
      (halfSmashBasepoint (QuatProjManifold (k0 + 1)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m)))) :
    wittenLevelHom (k + 1) N' m' (k0 + 1) (Nat.succ_pos k0) (by omega) (by omega) (hm.trans hmm')
      (inducedAddHom (5 + (k + 1)) (halfSmashStructMap (QuatProjManifold (k0 + 1)) fK)
        (halfSmashStructMap_base (QuatProjManifold (k0 + 1)) fK) (suspHomotopyHom (5 + k) _ y)) =
    wittenLevelHom k N m (k0 + 1) (Nat.succ_pos k0) (by omega) hN hm y := by
  subst hN'; subst hfK
  let _ : Nontrivial (Fin (1 + (k + 4))) := fin_nontrivial_of_two_le (by omega)
  let _ : Nontrivial (Fin (1 + (k + 1 + 4))) := fin_nontrivial_of_two_le (by omega)
  let fL := spinStabHom (k + 4) (N + 4 * (k0 + 1)) (N + 2 + 4 * (k0 + 1)) m m' (by omega) hmm'
  have hclampK := halfSmash_thetaRadialHomotopy (spinStabHom k N (N + 2) m m' hNN' hmm') (QuatProjManifold (k0 + 1))
  have hmid : ContinuousMap.HomotopicRel
      ((mspinWhitneySmashAux (k + 1) (N + 2) m' k0).comp
        ((halfSmashMap (ContinuousMap.id _) (thetaClampStructMap (spinStabHom k N (N + 2) m m' hNN' hmm'))
            (thetaClampStructMap_base _)).comp
          (suspHalfSmashToHalfSmashSusp (QuatProjManifold (k0 + 1)) (Mθ (spinStructure k N m)) (mthetaBase _))))
      ((soActThom (θ := spinStructure (k + 5) (N + 2 + 4 * (k0 + 1)) m') (rowShiftRot N k0)).comp
        ((thetaClampStructMap fL).comp (suspMap (mspinWhitneySmashAux k N m k0) (mspinWhitneySmashAux_base k N m k0))))
      {suspBasepoint _} :=
    ContinuousMap.HomotopicRel.symm ⟨{
      toContinuousMap := stepMidHomotopy k N m m' k0 hmm'
      map_zero_left := stepMidHomotopy_zero k N m m' k0 hmm'
      map_one_left := stepMidHomotopy_one k N m m' k0 hmm'
      prop' := fun τ _ hz => by rw [Set.mem_singleton_iff.mp hz]; exact stepMidHomotopy_base k N m m' k0 hmm' τ }⟩
  have hwhit_eq : inducedAddHom (5 + (k + 1)) (mspinWhitneySmashAux (k + 1) (N + 2) m' k0) (mspinWhitneySmashAux_base _ _ _ _)
        (inducedAddHom (5 + (k + 1)) (halfSmashStructMap (QuatProjManifold (k0 + 1)) (spinStabHom k N (N + 2) m m' hNN' hmm'))
          (halfSmashStructMap_base _ _) (suspHomotopyHom (5 + k) _ y)) =
      inducedAddHom (5 + (k + 1)) (thetaStructMap fL) (thetaStructMap_base fL)
        (suspHomotopyHom (5 + k) _ (inducedAddHom (5 + k) (mspinWhitneySmashAux k N m k0) (mspinWhitneySmashAux_base _ _ _ _) y)) := by
    rw [DFunLike.congr_fun (inducedAddHom_eq_of_homotopicRel (5 + (k + 1)) (halfSmashStructMap_base _ _)
          (halfSmashClamp_base _ _) hclampK) _,
      ← inducedAddHom_comp_apply (mspinWhitneySmashAux (k + 1) (N + 2) m' k0) (mspinWhitneySmashAux_base _ _ _ _),
      DFunLike.congr_fun (inducedAddHom_eq_of_homotopicRel (5 + (k + 1)) _
        (by rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, suspMap_base, thetaClampStructMap_base, soActThom_base]) hmid) _,
      inducedAddHom_comp_apply (soActThom (θ := spinStructure (k + 5) (N + 2 + 4 * (k0 + 1)) m') (rowShiftRot N k0))
        (soActThom_base _) ((thetaClampStructMap fL).comp (suspMap (mspinWhitneySmashAux k N m k0) (mspinWhitneySmashAux_base _ _ _ _)))
        (by rw [ContinuousMap.comp_apply, suspMap_base, thetaClampStructMap_base])]
    change inducedAddHom (5 + (k + 1)) (soActThom (θ := spinStructure (k + 5) (N + 2 + 4 * (k0 + 1)) m') ((rowShiftRotPath N k0) 1))
        (soActThom_base _) _ = _
    rw [DFunLike.congr_fun (inducedAddHom_soActThom_eq_id (5 + (k + 1))
        (θ := spinStructure (k + 5) (N + 2 + 4 * (k0 + 1)) m') (rowShiftRotPath N k0) (rowShiftRotPath_zero N k0)) _,
      AddMonoidHom.id_apply,
      inducedAddHom_comp_apply (thetaClampStructMap fL) (thetaClampStructMap_base fL)
        (suspMap (mspinWhitneySmashAux k N m k0) (mspinWhitneySmashAux_base _ _ _ _)) (suspMap_base _ _),
      ← inducedAddHom_eq_of_homotopicRel (5 + (k + 1)) (thetaStructMap_base fL) (thetaClampStructMap_base fL)
        (thetaRadialHomotopy_homotopicRel fL)]
    congr 1
    refine Additive.rec (fun a => Quotient.inductionOn a fun p => ?_) y
    exact congrArg Additive.ofMul (congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun _ => rfl)))
  dsimp only [wittenLevelHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  change piSpin1EquivZMod2 (k + 5) (N + 2 + 4 * (k0 + 1)) m' _ _ _
      (piDegCast (by omega : 5 + (k + 1) = 1 + (k + 4) + 1)
        (inducedAddHom (5 + (k + 1)) (mspinWhitneySmashAux (k + 1) (N + 2) m' k0) (mspinWhitneySmashAux_base _ _ _ _) _)) =
    piSpin1EquivZMod2 (k + 4) (N + 4 * (k0 + 1)) m _ _ _
      (piDegCast (by omega : 5 + k = 1 + (k + 4))
        (inducedAddHom (5 + k) (mspinWhitneySmashAux k N m k0) (mspinWhitneySmashAux_base _ _ _ _) y))
  have hcastL := piDegCast_inducedAddHom_susp (by omega : 5 + k = 1 + (k + 4))
    (thetaStructMap fL) (thetaStructMap_base fL)
    (inducedAddHom (5 + k) (mspinWhitneySmashAux k N m k0) (mspinWhitneySmashAux_base _ _ _ _) y)
  rw [hwhit_eq]
  exact (congrArg (piSpin1EquivZMod2 (k + 5) (N + 2 + 4 * (k0 + 1)) m' _ _ _) hcastL).trans
    (piSpin1EquivZMod2_comp_mspinStep (k + 4) (N + 4 * (k0 + 1)) (N + 2 + 4 * (k0 + 1)) m m'
      (by omega) hN (by omega) hm hmm' _)

private lemma hpMSpin5_deg : stableDeg (5 : ℤ) = 5 := by decide
private lemma hpMSpin5_deg_eq (r : ℕ) : stableDeg 5 + r = 5 + (stableShift 5 + r) := by
  rw [show stableShift (5 : ℤ) = 0 by decide, hpMSpin5_deg]; omega
private lemma mspinAmbientDim_step_bound (k n : ℕ) (hn : 1 ≤ n) : (k + 4) + 3 ≤ mspinAmbientDim k + 4 * n := by simp [mspinAmbientDim]; omega
private lemma mspinSpinorMult_ge_two (k : ℕ) : 2 ≤ mspinSpinorMult k := by simp [mspinSpinorMult]

private def hpMSpinLevelCast (n r : ℕ) :
    letI : Nontrivial (Fin (5 + (stableShift 5 + r))) := fin_nontrivial_of_two_le (by omega)
    spectrumLevelGroup (hpSmashMSpinSpectrum n) 5 r ≃+
      PointedHomotopyGroup (5 + (stableShift 5 + r))
        (HalfSmash (QuatProjManifold n)
          (Mθ (spinStructure (stableShift 5 + r) (mspinAmbientDim (stableShift 5 + r)) (mspinSpinorMult (stableShift 5 + r))))
          (mthetaBase (spinStructure (stableShift 5 + r) (mspinAmbientDim (stableShift 5 + r)) (mspinSpinorMult (stableShift 5 + r)))))
        (halfSmashBasepoint (QuatProjManifold n)
          (Mθ (spinStructure (stableShift 5 + r) (mspinAmbientDim (stableShift 5 + r)) (mspinSpinorMult (stableShift 5 + r))))
          (mthetaBase (spinStructure (stableShift 5 + r) (mspinAmbientDim (stableShift 5 + r)) (mspinSpinorMult (stableShift 5 + r))))) :=
  letI : Nontrivial (Fin (stableDeg 5 + r)) := fin_nontrivial_of_two_le (by rw [hpMSpin5_deg]; omega)
  letI : Nontrivial (Fin (5 + (stableShift 5 + r))) := fin_nontrivial_of_two_le (by omega)
  piDegCast (hpMSpin5_deg_eq r)

/-- Level-`r` Witten `SU(2)` anomaly homomorphism on `spectrumLevelGroup (hpSmashMSpinSpectrum n) 5 r`. -/
def wittenSpecLevelHom (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    spectrumLevelGroup (hpSmashMSpinSpectrum n) 5 r →+ ZMod 2 :=
  letI : Nontrivial (Fin (5 + (stableShift 5 + r))) := fin_nontrivial_of_two_le (by omega)
  (wittenLevelHom (stableShift 5 + r) (mspinAmbientDim (stableShift 5 + r))
      (mspinSpinorMult (stableShift 5 + r)) n hn
      (by omega) (mspinAmbientDim_step_bound _ n hn) (mspinSpinorMult_ge_two _)).comp
    (hpMSpinLevelCast n r).toAddMonoidHom

private lemma hpSmashMSpin_step_cast (k0 r : ℕ)
    [Nontrivial (Fin (5 + (stableShift 5 + r)))] [Nontrivial (Fin (5 + (stableShift 5 + r + 1)))]
    (x : spectrumLevelGroup (hpSmashMSpinSpectrum (k0 + 1)) 5 r) :
    let f : TangentialHom
        (padStructure (spinStructure (stableShift 5 + r) (mspinAmbientDim (stableShift 5 + r))
          (mspinSpinorMult (stableShift 5 + r))).stabilize (mspinSpectrumData.ambientDim_step (stableShift 5 + r)))
        (spinStructure (stableShift 5 + r + 1) (mspinAmbientDim (stableShift 5 + r + 1))
          (mspinSpinorMult (stableShift 5 + r + 1))) := mspinSpectrumData.stabHom (stableShift 5 + r)
    hpMSpinLevelCast (k0 + 1) (r + 1) (spectrumStepHom (hpSmashMSpinSpectrum (k0 + 1)) 5 r x) =
      inducedAddHom (5 + (stableShift 5 + r + 1))
        (halfSmashStructMap (QuatProjManifold (k0 + 1)) f) (halfSmashStructMap_base (QuatProjManifold (k0 + 1)) f)
        (suspHomotopyHom (5 + (stableShift 5 + r))
          (halfSmashBasepoint (QuatProjManifold (k0 + 1))
            (Mθ (spinStructure (stableShift 5 + r) (mspinAmbientDim (stableShift 5 + r)) (mspinSpinorMult (stableShift 5 + r))))
            (mthetaBase (spinStructure (stableShift 5 + r) (mspinAmbientDim (stableShift 5 + r)) (mspinSpinorMult (stableShift 5 + r)))))
          (hpMSpinLevelCast (k0 + 1) r x)) := by
  let _ : Nontrivial (Fin (stableDeg 5 + r)) := fin_nontrivial_of_two_le (by rw [hpMSpin5_deg]; omega)
  let _ : Nontrivial (Fin (stableDeg 5 + (r + 1))) := fin_nontrivial_of_two_le (by rw [hpMSpin5_deg]; omega)
  exact (piDegCast_inducedAddHom_susp (hpMSpin5_deg_eq r)
    ((hpSmashMSpinSpectrum (k0 + 1)).structMap (stableShift 5 + r))
    ((hpSmashMSpinSpectrum (k0 + 1)).structMap_base (stableShift 5 + r)) x).trans
    (DFunLike.congr_fun (inducedAddHom_eq_of_eq
      (halfSmash_mthetaSpectrum_structMap_eq (QuatProjManifold (k0 + 1)) mspinSpectrumData (stableShift 5 + r))
      ((hpSmashMSpinSpectrum (k0 + 1)).structMap_base (stableShift 5 + r))
      (halfSmashStructMap_base (QuatProjManifold (k0 + 1)) (mspinSpectrumData.stabHom (stableShift 5 + r)))) _)

private lemma wittenLevelHom_congr {k N m n : ℕ} {hn₁ hn₂ : 1 ≤ n} {hk₁ hk₂ : 2 < k + 4}
    {hN₁ hN₂ : (k + 4) + 3 ≤ N + 4 * n} {hm₁ hm₂ : 2 ≤ m} [Nontrivial (Fin (5 + k))]
    {y₁ y₂ : PointedHomotopyGroup (5 + k) (HalfSmash (QuatProjManifold n) (Mθ (spinStructure k N m)) (mthetaBase _))
      (halfSmashBasepoint _ _ _)} (hy : y₁ = y₂) :
    wittenLevelHom k N m n hn₁ hk₁ hN₁ hm₁ y₁ = wittenLevelHom k N m n hn₂ hk₂ hN₂ hm₂ y₂ := by subst hy; rfl

/-- **Spectrum-step compatibility:** `wittenSpecLevelHom` commutes with `spectrumStepHom`
for `hpSmashMSpinSpectrum n` (`1 ≤ n`) at every level `r : ℕ`. -/
theorem wittenSpecLevelHom_comp_step (n : ℕ) (hn : 1 ≤ n) (r : ℕ)
    (x : spectrumLevelGroup (hpSmashMSpinSpectrum n) 5 r) :
    wittenSpecLevelHom n hn (r + 1) (spectrumStepHom (hpSmashMSpinSpectrum n) 5 r x) =
      wittenSpecLevelHom n hn r x := by
  obtain ⟨k0, rfl⟩ : ∃ k0, k0 + 1 = n := ⟨n - 1, Nat.sub_add_cancel hn⟩
  let _ : Nontrivial (Fin (5 + (stableShift 5 + r))) := fin_nontrivial_of_two_le (by omega)
  let _ : Nontrivial (Fin (5 + (stableShift 5 + r + 1))) := fin_nontrivial_of_two_le (by omega)
  exact (wittenLevelHom_congr (hk₁ := by omega) (hk₂ := by omega) (hpSmashMSpin_step_cast k0 r x)).trans
    (wittenLevelHom_step_gen (stableShift 5 + r) (mspinAmbientDim (stableShift 5 + r))
      (mspinAmbientDim (stableShift 5 + r + 1)) (mspinSpinorMult (stableShift 5 + r))
      (mspinSpinorMult (stableShift 5 + r + 1)) k0 (by simp [mspinAmbientDim]; omega)
      (mspinSpectrumData.ambientDim_step _) (by simp [mspinSpinorMult])
      (mspinAmbientDim_step_bound _ (k0 + 1) (Nat.succ_pos k0)) (mspinSpinorMult_ge_two _)
      (mspinSpectrumData.stabHom _) rfl (hpMSpinLevelCast (k0 + 1) r x))

/-- **Stable Witten `SU(2)` anomaly homomorphism** `π₅ˢ((ℍℙ^n)_+ ∧ MSpin) →+ ZMod 2` (`1 ≤ n`). -/
def wittenStableHom (n : ℕ) (hn : 1 ≤ n) :
    stableHomotopyGroup (hpSmashMSpinSpectrum n) 5 →+ ZMod 2 :=
  SeqColimit.lift (spectrumStepHom (hpSmashMSpinSpectrum n) 5)
    (wittenSpecLevelHom n hn) (wittenSpecLevelHom_comp_step n hn)

@[simp] theorem wittenStableHom_of (n : ℕ) (hn : 1 ≤ n) (r : ℕ)
    (x : spectrumLevelGroup (hpSmashMSpinSpectrum n) 5 r) :
    wittenStableHom n hn (stableHomotopyGroupOf (hpSmashMSpinSpectrum n) 5 r x) =
      wittenSpecLevelHom n hn r x :=
  SeqColimit.lift_of _ _ _ r x

private lemma wittenLevelHom_surj_witness (k N m n : ℕ) (hn : 1 ≤ n)
    (hk : 3 ≤ k) (hN : k + 3 ≤ N) (hN4 : (k + 4) + 3 ≤ N + 4 * n) (hm : 2 ≤ m)
    [Nontrivial (Fin (5 + k))] :
    ∃ y, wittenLevelHom k N m n hn (by omega) hN4 hm y = 1 := by
  let _ : Nontrivial (Fin (1 + k)) := fin_nontrivial_of_two_le (by omega)
  let x₁ := (piSpin1EquivZMod2 k N m hk hN hm).symm 1
  refine ⟨inducedAddHom (5 + k) (halfSmashMap (y₁ := mthetaBase (spinStructure k N m))
        (y₂ := mthetaBase (spinStructure k N m)) (hpOneIncl n hn) (ContinuousMap.id _) (ContinuousMap.id_apply _))
      (halfSmashMap_basepoint _ _ _) (hpOneSusp4Hom k (by omega) (mthetaBase (spinStructure k N m)) x₁), ?_⟩
  exact (wittenLevelHom_hpOneSusp4_eq k N m n hn hk hN hm x₁).trans
    ((piSpin1EquivZMod2 k N m hk hN hm).apply_symm_apply 1)

/-- `wittenStableHom n hn` is surjective onto `ZMod 2` for every `n ≥ 1`. -/
theorem wittenStableHom_surjective (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective (wittenStableHom n hn) := by
  let _ : Nontrivial (Fin (5 + (stableShift 5 + 3))) := fin_nontrivial_of_two_le (by omega)
  obtain ⟨y₀, hy₀⟩ := wittenLevelHom_surj_witness (stableShift 5 + 3)
    (mspinAmbientDim (stableShift 5 + 3)) (mspinSpinorMult (stableShift 5 + 3)) n hn
    (by omega) (by simp [mspinAmbientDim]; omega) (mspinAmbientDim_step_bound _ n hn) (mspinSpinorMult_ge_two _)
  intro a; fin_cases a
  · exact ⟨0, map_zero _⟩
  · refine ⟨stableHomotopyGroupOf (hpSmashMSpinSpectrum n) 5 3 ((hpMSpinLevelCast n 3).symm y₀), ?_⟩
    rw [wittenStableHom_of]; dsimp only [wittenSpecLevelHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rwa [(hpMSpinLevelCast n 3).apply_symm_apply y₀]

/-- Concrete non-vacuous witness: there exists a nonzero stable class in `π₅ˢ((ℍℙ²)_+ ∧ MSpin)`
mapped to `1 ∈ ZMod 2` by `wittenStableHom`. -/
theorem wittenStableHom_two_ne_zero :
    ∃ z : stableHomotopyGroup (hpSmashMSpinSpectrum 2) 5,
      wittenStableHom 2 (by omega) z = 1 ∧ z ≠ 0 := by
  obtain ⟨z, hz⟩ := wittenStableHom_surjective 2 (by omega) 1
  exact ⟨z, hz, fun h0 => one_ne_zero (α := ZMod 2) (by rw [← hz, h0, map_zero])⟩

end SymmetryPhysics.Topology.GeometricBordism.WittenSU2
