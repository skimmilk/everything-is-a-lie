/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.HPOneSusp4Map
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.QuatAlignRot
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinPi1Stable

/-!
# Level-wise Witten `SU(2)` Anomaly Homomorphism and Nontriviality on `ℍℙ¹`

Constructs the level-wise Witten `SU(2)` anomaly homomorphism
`wittenLevelHom : π_{5+k}((ℍℙ^n)_+ ∧ MSpin(k, N, m)) →+ ZMod 2` via `mspinWhitneySmash` and
`piSpin1EquivZMod2`, builds the 2-parameter homotopy `wittenMidMap` interpolating the aligned
Whitney-smash map with 4-fold clamped stabilization, and proves `wittenLevelHom_hpOneSusp4_eq`:

  `wittenLevelHom (hpOneIncl_* (hpOneSusp4Hom x)) = piSpin1EquivZMod2 x`,

yielding a concrete witness mapping to `1 ≠ 0 ∈ ZMod 2` on `ℍℙ²`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped BigOperators Classical Quaternion RealInnerProductSpace unitInterval Topology Topology.Homotopy
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Thom
  SymmetryPhysics.Topology.GeometricBordism.Tangential SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
  SymmetryPhysics.Topology.GeometricBordism.StableHomotopy SymmetryPhysics.Topology.GeometricBordism.Theta
  SymmetryPhysics.Topology.GeometricBordism.QuatProj SymmetryPhysics.Topology.GeometricBordism.MSpinSpec

namespace SymmetryPhysics.Topology.GeometricBordism.WittenSU2

/-- Level-wise Witten `SU(2)` anomaly homomorphism `π_{5+k}((ℍℙ^n)_+ ∧ MSpin(k, N, m)) →+ ZMod 2`. -/
def wittenLevelHom (k N m n : ℕ) (hn : 1 ≤ n) (hk : 2 < k + 4) (hN : (k + 4) + 3 ≤ N + 4 * n)
    (hm : 2 ≤ m) :
    letI : Nontrivial (Fin (5 + k)) := fin_nontrivial_of_two_le (by omega)
    PointedHomotopyGroup (5 + k)
        (HalfSmash (QuatProjManifold n) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m)))
        (halfSmashBasepoint (QuatProjManifold n) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m))) →+
      ZMod 2 :=
  letI : Nontrivial (Fin (5 + k)) := fin_nontrivial_of_two_le (by omega)
  letI : Nontrivial (Fin (1 + (k + 4))) := fin_nontrivial_of_two_le (by omega)
  ((piSpin1EquivZMod2 (k + 4) (N + 4 * n) m hk hN hm).toAddMonoidHom.comp
    (piDegCast (by omega : 5 + k = 1 + (k + 4))).toAddMonoidHom).comp
    (inducedAddHom (5 + k) (mspinWhitneySmash k N m n hn) (mspinWhitneySmash_base k N m n hn))

private lemma tautBundle_heq {k N m : ℕ} {b₁ b₂ : (spinStructure k N m).B} (h : b₁ = b₂)
    (v₁ : (spinStructure k N m).tautBundle b₁) (v₂ : (spinStructure k N m).tautBundle b₂) (hv : v₁.1 = v₂.1) :
    HEq v₁ v₂ := by cases h; exact heq_of_eq (Subtype.ext hv)

private lemma norm_radialScale_mul_eq {N k0 : ℕ} (τr : I) (v : EuclideanSpace ℝ (Fin N)) (c : ℍ) :
    ‖radialScale τr ‖v‖ ‖c‖ • soActVec (quatAlignRot N k0) (wittenMidRawVec (k0 := k0) v c)‖ =
      min 1 ((1 - τr.1) * max ‖v‖ ‖c‖ + τr.1 * Real.sqrt (‖v‖ ^ 2 + ‖c‖ ^ 2)) := by
  rw [norm_smul, norm_soActVec, norm_wittenMidRawVec]
  by_cases hD0 : Real.sqrt (‖v‖ ^ 2 + ‖c‖ ^ 2) = 0
  · have hsq : ‖v‖ ^ 2 + ‖c‖ ^ 2 = 0 := by have := congrArg (· ^ 2) hD0; rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
    simp [radialScale, show ‖v‖ = 0 by nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖c‖, norm_nonneg v],
      show ‖c‖ = 0 by nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖c‖, norm_nonneg c]]
  · have hDpos : 0 < Real.sqrt (‖v‖ ^ 2 + ‖c‖ ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hD0)
    have hnn : 0 ≤ (1 - τr.1) * max ‖v‖ ‖c‖ + τr.1 * Real.sqrt (‖v‖ ^ 2 + ‖c‖ ^ 2) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr τr.2.2) (le_trans (norm_nonneg _) (le_max_left _ _))) (mul_nonneg τr.2.1 hDpos.le)
    simp only [radialScale, if_neg hD0, Real.norm_eq_abs]; rw [abs_of_nonneg (div_nonneg (le_min zero_le_one hnn) hDpos.le), div_mul_cancel₀ _ hD0]

private def wittenMidDisk (k N m k0 : ℕ)
    (p : DiskBundle (EuclideanSpace ℝ (Fin k)) (spinStructure k N m).tautBundle × (I × I × Metric.closedBall (0 : ℍ) 1)) :
    DiskBundle (EuclideanSpace ℝ (Fin (k + 4))) (spinStructure (k + 4) (N + 4 * (k0 + 1)) m).tautBundle :=
  let θSum := spinStructure (k + 4) (N + 4 * (k0 + 1)) m
  let d := p.1; let τs := p.2.1; let τr := p.2.2.1; let c := p.2.2.2
  let v_raw := wittenMidRawVec (k0 := k0) d.1.2.1 c.1; let sc := radialScale τr ‖d.1.2.1‖ ‖c.1‖
  ⟨Bundle.TotalSpace.mk (wittenMidBase k N m k0 (τs, d.1.1))
    ⟨sc • soActVec (quatAlignRot N k0) v_raw, by
      have hmem_v : (θSum.map (wittenMidBase k N m k0 (τs, d.1.1))).1 *ᵥ soActVec (quatAlignRot N k0) v_raw =
          (soActVec (quatAlignRot N k0) v_raw : Fin (N + 4 * (k0 + 1)) → ℝ) := by
        obtain ⟨pq, hpq⟩ : ∃ pq, Quotient.mk _ pq = d.1.1 := Quotient.mk_surjective d.1.1
        set v : EuclideanSpace ℝ (Fin N) := d.1.2.1
        have hd2 : (stiefelToGr pq.frame).1 *ᵥ v.ofLp = v.ofLp := by
          have h : ((spinStructure k N m).map d.1.1).1 *ᵥ v.ofLp = v.ofLp := d.1.2.2; rwa [← hpq] at h
        have hgr : θSum.map (wittenMidBase k N m k0 (τs, d.1.1)) =
            quatAlignRot N k0 • stiefelToGr (blockStiefel pq.frame (quatFrame k0 (quatSphereBasepoint k0))) := by
          rw [← hpq]; exact stiefelToGr_leftMul (quatAlignRot N k0) (blockStiefel pq.frame (quatFrame k0 (quatSphereBasepoint k0)))
        let B := blockStiefel pq.frame (quatFrame k0 (quatSphereBasepoint k0))
        rw [hgr]; refine soActVec_mem_taut (θ := unorientedStructure (k + 4) (N + 4 * (k0 + 1))) (quatAlignRot N k0) _ v_raw ?_
        funext r; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]; refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r
        · change (∑ s : Fin N, (B.1 * B.1ᵀ) (Fin.castAdd (4 * (k0 + 1)) r₁) (Fin.castAdd (4 * (k0 + 1)) s) * v_raw (Fin.castAdd (4 * (k0 + 1)) s)) +
            (∑ j : Fin (4 * (k0 + 1)), (B.1 * B.1ᵀ) (Fin.castAdd (4 * (k0 + 1)) r₁) (Fin.natAdd N j) * v_raw (Fin.natAdd N j)) = _
          have h2 : ∑ j : Fin (4 * (k0 + 1)), (B.1 * B.1ᵀ) (Fin.castAdd (4 * (k0 + 1)) r₁) (Fin.natAdd N j) * v_raw (Fin.natAdd N j) = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [Matrix.mul_apply, Fin.sum_univ_add]; simp [B, blockStiefel]
          have hsum : ∑ s : Fin N, (B.1 * B.1ᵀ) (Fin.castAdd (4 * (k0 + 1)) r₁) (Fin.castAdd (4 * (k0 + 1)) s) * v_raw (Fin.castAdd (4 * (k0 + 1)) s) =
              ((stiefelToGr pq.frame).1 *ᵥ v) r₁ := by
            rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun s _ => ?_
            rw [wittenMidRawVec_left]; congr 1; change (B.1 * B.1ᵀ) _ _ = (pq.frame.1 * pq.frame.1ᵀ) _ _
            rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]; simp [B, blockStiefel]
          rw [h2, add_zero, hsum, wittenMidRawVec_left]; exact congrFun hd2 r₁
        · change (∑ s : Fin N, (B.1 * B.1ᵀ) (Fin.natAdd N r₂) (Fin.castAdd (4 * (k0 + 1)) s) * v_raw (Fin.castAdd (4 * (k0 + 1)) s)) +
            (∑ j : Fin (4 * (k0 + 1)), (B.1 * B.1ᵀ) (Fin.natAdd N r₂) (Fin.natAdd N j) * v_raw (Fin.natAdd N j)) = _
          have h1' : ∑ s : Fin N, (B.1 * B.1ᵀ) (Fin.natAdd N r₂) (Fin.castAdd (4 * (k0 + 1)) s) * v_raw (Fin.castAdd (4 * (k0 + 1)) s) = 0 :=
            Finset.sum_eq_zero fun s _ => by rw [Matrix.mul_apply, Fin.sum_univ_add]; simp [B, blockStiefel]
          let w := quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0).1 c.1)
          have hsum : ∑ j : Fin (4 * (k0 + 1)), (B.1 * B.1ᵀ) (Fin.natAdd N r₂) (Fin.natAdd N j) * v_raw (Fin.natAdd N j) =
              (((quatFrame k0 (quatSphereBasepoint k0)).1 * (quatFrame k0 (quatSphereBasepoint k0)).1ᵀ) *ᵥ w) r₂ := by
            rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [wittenMidRawVec_right]; congr 1; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]; simp [B, blockStiefel]
          rw [h1', zero_add, hsum, wittenMidRawVec_right]
          exact congrFun (quatFrame_taut_mem k0 (quatSphereBasepoint k0) ⟨quatRightMul (quatSphereBasepoint k0).1 c.1, rightMul_mem_tautQuatSubmodule k0 _ c.1⟩) r₂
      change (θSum.map (wittenMidBase k N m k0 (τs, d.1.1))).1 *ᵥ (sc • (soActVec (quatAlignRot N k0) v_raw : Fin _ → ℝ)) = _
      rw [Matrix.mulVec_smul, hmem_v]; rfl⟩,
    by change ‖sc • soActVec (quatAlignRot N k0) v_raw‖ ≤ 1; rw [norm_radialScale_mul_eq]; exact min_le_left _ _⟩

private lemma continuous_wittenMidDisk (k N m k0 : ℕ) :
    Continuous (fun p : DiskBundle (EuclideanSpace ℝ (Fin k)) (spinStructure k N m).tautBundle ×
      (I × I × Metric.closedBall (0 : ℍ) 1) => thomMk (wittenMidDisk k N m k0 p)) := by
  let θk := spinStructure k N m; let θSum := spinStructure (k + 4) (N + 4 * (k0 + 1)) m
  let Z := I × I × Metric.closedBall (0 : ℍ) 1
  refine continuous_thomMk.comp (Continuous.subtype_mk ?_ _)
  rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin (k + 4))) (TautFiber (k + 4) (N + 4 * (k0 + 1))) θSum.map).continuous_iff]
  have hB : Continuous (fun p : DiskBundle (EuclideanSpace ℝ (Fin k)) θk.tautBundle × Z => p.1.1.1) :=
    (Pullback.continuous_proj _ _ θk.map).comp (continuous_subtype_val.comp continuous_fst)
  have hv : Continuous (fun p : DiskBundle (EuclideanSpace ℝ (Fin k)) θk.tautBundle × Z => p.1.1.2.1) :=
    continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp ((Pullback.continuous_lift _ _ θk.map).comp (continuous_subtype_val.comp continuous_fst)))
  have hc : Continuous (fun p : DiskBundle (EuclideanSpace ℝ (Fin k)) θk.tautBundle × Z => p.2.2.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hbase : Continuous (fun p : DiskBundle (EuclideanSpace ℝ (Fin k)) θk.tautBundle × Z => wittenMidBase k N m k0 (p.2.1, p.1.1.1)) :=
    (wittenMidBase k N m k0).continuous.comp ((continuous_fst.comp continuous_snd).prodMk hB)
  have hraw_vec : Continuous (fun p : DiskBundle (EuclideanSpace ℝ (Fin k)) θk.tautBundle × Z =>
      soActVec (quatAlignRot N k0) (wittenMidRawVec (k0 := k0) p.1.1.2.1 p.2.2.2.1)) :=
    (EuclideanSpace.equiv _ ℝ).symm.continuous.comp <| continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul <| Fin.addCases
        (fun j₁ => ((EuclideanSpace.proj j₁).continuous.comp hv).congr fun p => (wittenMidRawVec_left p.1.1.2.1 p.2.2.2.1 j₁).symm)
        (fun j₂ => ((EuclideanSpace.proj j₂).continuous.comp ((quatToRealEquiv (k0 + 1)).continuous.comp
          (continuous_quatRightMul continuous_const hc))).congr fun p => (wittenMidRawVec_right p.1.1.2.1 p.2.2.2.1 j₂).symm) j
  refine hbase.prodMk ?_; rw [(isInducing_tautEmbed (k + 4) (N + 4 * (k0 + 1))).continuous_iff]
  refine (θSum.map.continuous.comp hbase).prodMk ?_; rw [continuous_iff_continuousAt]; intro p₀
  set D : DiskBundle (EuclideanSpace ℝ (Fin k)) θk.tautBundle × Z → ℝ := fun p => Real.sqrt (‖p.1.1.2.1‖ ^ 2 + ‖p.2.2.2.1‖ ^ 2)
  have hD_cont : Continuous D := Real.continuous_sqrt.comp (((hv.norm).pow 2).add ((hc.norm).pow 2))
  by_cases hD0 : D p₀ = 0
  · have h0 : radialScale p₀.2.2.1 ‖p₀.1.1.2.1‖ ‖p₀.2.2.2.1‖ • soActVec (quatAlignRot N k0) (wittenMidRawVec (k0 := k0) p₀.1.1.2.1 p₀.2.2.2.1) = 0 := by
      simp [radialScale, show Real.sqrt (‖p₀.1.1.2.1‖ ^ 2 + ‖p₀.2.2.2.1‖ ^ 2) = 0 from hD0]
    change ContinuousAt (fun p => (wittenMidDisk k N m k0 p).1.2.1) p₀
    rw [ContinuousAt, show (wittenMidDisk k N m k0 p₀).1.2.1 = 0 from h0]
    refine squeeze_zero_norm (a := D) (fun p => ?_) (by rw [← hD0]; exact hD_cont.continuousAt)
    change ‖radialScale _ _ _ • _‖ ≤ D p; rw [norm_radialScale_mul_eq]
    have hmd : max ‖p.1.1.2.1‖ ‖p.2.2.2.1‖ ≤ D p := max_le
      ((Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith)))
      ((Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith)))
    exact (min_le_right _ _).trans (by nlinarith [sub_nonneg.mpr p.2.2.1.2.2, hmd])
  · have hsc : ContinuousAt (fun p : DiskBundle (EuclideanSpace ℝ (Fin k)) θk.tautBundle × Z => radialScale p.2.2.1 ‖p.1.1.2.1‖ ‖p.2.2.2.1‖) p₀ := by
      have hτr : Continuous (fun p : DiskBundle (EuclideanSpace ℝ (Fin k)) θk.tautBundle × Z => p.2.2.1.1) :=
        continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
      have hnum : Continuous (fun p => min 1 ((1 - p.2.2.1.1) * max ‖p.1.1.2.1‖ ‖p.2.2.2.1‖ + p.2.2.1.1 * D p)) :=
        continuous_const.min (((continuous_const.sub hτr).mul (hv.norm.max hc.norm)).add (hτr.mul hD_cont))
      refine (hnum.continuousAt.div hD_cont.continuousAt hD0).congr ?_
      filter_upwards [(isOpen_ne.preimage hD_cont).mem_nhds hD0] with p hp
      change min 1 _ / D p = radialScale p.2.2.1 ‖p.1.1.2.1‖ ‖p.2.2.2.1‖
      simp [radialScale, show Real.sqrt (‖p.1.1.2.1‖ ^ 2 + ‖p.2.2.2.1‖ ^ 2) = D p from rfl, if_neg (show D p ≠ 0 from hp)]
    exact hsc.smul hraw_vec.continuousAt

private def wittenMidRaw (k N m k0 : ℕ)
    (p : (DiskBundle (EuclideanSpace ℝ (Fin k)) (spinStructure k N m).tautBundle ⊕ PUnit.{1}) × (I × I × Metric.closedBall (0 : ℍ) 1)) :
    Mθ (spinStructure (k + 4) (N + 4 * (k0 + 1)) m) :=
  match p.1 with | Sum.inl d => thomMk (wittenMidDisk k N m k0 (d, p.2)) | Sum.inr _ => mthetaBase _

private lemma wittenMidRaw_resp (k N m k0 : ℕ) (z : I × I × Metric.closedBall (0 : ℍ) 1) (o₁ o₂)
    (h : (thomSetoid (EuclideanSpace ℝ (Fin k)) (spinStructure k N m).tautBundle).r o₁ o₂) :
    wittenMidRaw k N m k0 (o₁, z) = wittenMidRaw k N m k0 (o₂, z) := by
  rcases h with rfl | ⟨h₁, h₂⟩; · rfl
  · have hbd : ∀ o, isThomBoundary o → wittenMidRaw k N m k0 (o, z) = mthetaBase _ := fun o ho => by
      cases o with | inr _ => rfl | inl d =>
        apply thomMk_eq_basepoint_of_norm_eq_one; change ‖(wittenMidDisk k N m k0 (d, z)).1.2.1‖ = 1
        dsimp only [wittenMidDisk]; rw [norm_radialScale_mul_eq]
        have hd1 : ‖d.1.2.1‖ = 1 := ho; have hmd : 1 ≤ max ‖d.1.2.1‖ ‖z.2.2.1‖ := le_trans (le_of_eq hd1.symm) (le_max_left _ _)
        have hD : 1 ≤ Real.sqrt (‖d.1.2.1‖ ^ 2 + ‖z.2.2.1‖ ^ 2) :=
          le_trans (show (1 : ℝ) ≤ Real.sqrt 1 by norm_num) (Real.sqrt_le_sqrt (by rw [hd1]; nlinarith [sq_nonneg ‖z.2.2.1‖]))
        exact min_eq_left (by nlinarith [z.2.1.2.1, z.2.1.2.2])
    rw [hbd o₁ h₁, hbd o₂ h₂]

private def wittenMidMap (k N m k0 : ℕ) :
    C(Mθ (spinStructure k N m) × (I × I × Metric.closedBall (0 : ℍ) 1), Mθ (spinStructure (k + 4) (N + 4 * (k0 + 1)) m)) where
  toFun p := Quotient.liftOn p.1 (fun o => wittenMidRaw k N m k0 (o, p.2)) (wittenMidRaw_resp k N m k0 p.2)
  continuous_toFun := by
    have : CompactSpace (Metric.closedBall (0 : ℍ) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    have : LocallyCompactSpace (I × I × Metric.closedBall (0 : ℍ) 1) := inferInstance
    let e : (DiskBundle (EuclideanSpace ℝ (Fin k)) (spinStructure k N m).tautBundle ⊕ PUnit.{1}) × (I × I × Metric.closedBall (0 : ℍ) 1) ≃ₜ
        (DiskBundle (EuclideanSpace ℝ (Fin k)) (spinStructure k N m).tautBundle × (I × I × Metric.closedBall (0 : ℍ) 1)) ⊕
        (PUnit.{1} × (I × I × Metric.closedBall (0 : ℍ) 1)) := Homeomorph.sumProdDistrib
    have hraw : Continuous (wittenMidRaw k N m k0) := by
      have hcomp : Continuous (wittenMidRaw k N m k0 ∘ e.symm) :=
        ((continuous_wittenMidDisk k N m k0).sumElim continuous_const).congr fun x => by cases x <;> rfl
      simpa [Function.comp_def] using hcomp.comp e.continuous
    exact isQuotientMap_quotient_mk'.continuous_lift_prod_left hraw

private lemma wittenMidMap_base (k N m k0 : ℕ) (z : I × I × Metric.closedBall (0 : ℍ) 1) :
    wittenMidMap k N m k0 (mthetaBase (spinStructure k N m), z) = mthetaBase (spinStructure (k + 4) (N + 4 * (k0 + 1)) m) := rfl

private lemma wittenMidMap_norm_one (k N m k0 : ℕ) (y : Mθ (spinStructure k N m)) (τs τr : I) (c : Metric.closedBall (0 : ℍ) 1) (hc1 : ‖c.1‖ = 1) :
    wittenMidMap k N m k0 (y, τs, τr, c) = mthetaBase (spinStructure (k + 4) (N + 4 * (k0 + 1)) m) := by
  induction y using Quotient.inductionOn with | h o => cases o with | inr _ => rfl | inl d =>
    apply thomMk_eq_basepoint_of_norm_eq_one; change ‖(wittenMidDisk k N m k0 (d, τs, τr, c)).1.2.1‖ = 1
    dsimp only [wittenMidDisk]; rw [norm_radialScale_mul_eq]
    have hmd : 1 ≤ max ‖d.1.2.1‖ ‖c.1‖ := le_trans (le_of_eq hc1.symm) (le_max_right _ _)
    have hD : 1 ≤ Real.sqrt (‖d.1.2.1‖ ^ 2 + ‖c.1‖ ^ 2) :=
      le_trans (show (1 : ℝ) ≤ Real.sqrt 1 by norm_num) (Real.sqrt_le_sqrt (by rw [hc1]; nlinarith [sq_nonneg ‖d.1.2.1‖]))
    exact min_eq_left (by nlinarith [τr.2.1, τr.2.2])

private lemma wittenMidMap_one_zero (k N m k0 : ℕ) (y : Mθ (spinStructure k N m)) (c : Metric.closedBall (0 : ℍ) 1) :
    wittenMidMap k N m k0 (y, 1, 0, c) = soActThom (quatAlignRot N k0) (mspinWhitneySmashAux k N m k0
        (halfSmashMk (thomTautQuatLineHomeomorphQuatProj k0 (thomMk (hpDiskPt k0 c.1 (by have h := c.2; rwa [Metric.mem_closedBall, dist_zero_right] at h)))) y)) := by
  induction y using Quotient.inductionOn with | h o => cases o with
  | inr _ => change wittenMidMap k N m k0 (mthetaBase _, _) = soActThom _ (mspinWhitneySmashAux _ _ _ _ (halfSmashMk _ (mthetaBase _))); rw [halfSmashMk_base]; rfl
  | inl d =>
    change thomMk (wittenMidDisk k N m k0 (d, 1, 0, c)) = soActThom _ (mspinWhitneySmashAux _ _ _ _ (halfSmashMk _ (thomMk d)))
    rw [mspinWhitneySmashAux_mk]
    have hb : wittenMidBase k N m k0 (1, d.1.1) = SOEquivariantStructure.act (quatAlignRot N k0) (mspinWhitneyBase k N m k0 (hpBasepoint k0, d.1.1)) := by
      induction d.1.1 using Quotient.inductionOn with | h pq =>
      refine congrArg (Quotient.mk (MulAction.orbitRel (SpinGroup (k + 4)) (SpinPrincipal (k + 4) (N + 4 * (k0 + 1)) m)))
        (principalTotalEquivProd.injective (Prod.ext rfl (Subtype.ext (PiLp.ext fun ⟨j, S⟩ => by simp [spinorTensorPlus, spinorTensorUnit, wittenSpinor4Path_one]; rfl))))
    refine congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext hb (tautBundle_heq hb _ _ ?_)))
    change radialScale 0 ‖d.1.2.1‖ ‖c.1‖ • soActVec (quatAlignRot N k0) (wittenMidRawVec (k0 := k0) d.1.2.1 c.1) =
      soActVec (quatAlignRot N k0) (mspinWhitneyScale (d.1.2.1, quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0).1 c.1)))
    have hw : ‖quatToRealEquiv (k0 + 1) (quatRightMul (quatSphereBasepoint k0).1 c.1)‖ = ‖c.1‖ := by
      rw [(quatToRealEquiv (k0 + 1)).norm_map, norm_quatRightMul, norm_eq_of_mem_sphere (quatSphereBasepoint k0), one_mul]
    have hcle : ‖c.1‖ ≤ 1 := by have h := c.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hd2 : ‖d.1.2.1‖ ≤ 1 := d.2
    unfold mspinWhitneyScale; rw [hw]
    by_cases hD0 : Real.sqrt (‖d.1.2.1‖ ^ 2 + ‖c.1‖ ^ 2) = 0
    · simp only [radialScale, hD0, ↓reduceIte, zero_smul]; ext r; simp [soActVec]
    · simp only [radialScale, if_neg hD0, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [min_eq_right (max_le hd2 hcle)]; ext r
      change ((max ‖d.1.2.1‖ ‖c.1‖ / Real.sqrt (‖d.1.2.1‖ ^ 2 + ‖c.1‖ ^ 2)) •
        ((quatAlignRot N k0).1 *ᵥ (wittenMidRawVec (k0 := k0) d.1.2.1 c.1 : Fin _ → ℝ))) r =
        ((quatAlignRot N k0).1 *ᵥ ((max ‖d.1.2.1‖ ‖c.1‖ / Real.sqrt (‖d.1.2.1‖ ^ 2 + ‖c.1‖ ^ 2)) •
          (wittenMidRawVec (k0 := k0) d.1.2.1 c.1 : Fin _ → ℝ))) r
      exact congrFun (Matrix.mulVec_smul _ _ _).symm r

private lemma wittenMidMap_zero_one_lt (k N m k0 : ℕ)
    (d : DiskBundle (EuclideanSpace ℝ (Fin k)) (spinStructure k N m).tautBundle) (u : Fin 4 → I)
    (hlt : ‖d.1.2.1‖ ^ 2 + ‖cube4ToQuat 1 u‖ ^ 2 < 1) :
    let f1 := spinStabHom k N (N + 1) m m le_rfl le_rfl; let f2 := spinStabHom (k + 1) (N + 1) (N + 2) m m le_rfl le_rfl
    let f3 := spinStabHom (k + 2) (N + 2) (N + 3) m m le_rfl le_rfl; let f4 := spinStabHom (k + 3) (N + 3) (N + 4 * (k0 + 1)) m m (by omega) le_rfl
    wittenMidMap k N m k0 (thomMk d, 0, 1, ⟨clampQuat (cube4ToQuat 1 u), by rw [Metric.mem_closedBall, dist_zero_right]; exact norm_clampQuat_le _⟩) =
      thetaClampStructMap f4 (suspMk _ (thetaClampStructMap f3 (suspMk _ (thetaClampStructMap f2 (suspMk _ (thetaClampStructMap f1 (suspMk _ (thomMk d) (u 0))) (u 1))) (u 2))) (u 3)) := by
  intro f1 f2 f3 f4; let r0 : ℝ := 2 * (u 0).1 - 1; let r1 : ℝ := 2 * (u 1).1 - 1; let r2 : ℝ := 2 * (u 2).1 - 1; let r3 : ℝ := 2 * (u 3).1 - 1
  have hq_sq : ‖cube4ToQuat 1 u‖ ^ 2 = r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := cube4ToQuat_one_norm_sq u
  have hcl : clampQuat (cube4ToQuat 1 u) = cube4ToQuat 1 u := clampQuat_eq_self_of_le (by nlinarith [sq_nonneg ‖d.1.2.1‖, norm_nonneg (cube4ToQuat 1 u)])
  rw [thetaClampStructMap_mk_lt f1 d (u 0) (by nlinarith [hq_sq, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]),
    thetaClampStructMap_mk_lt f2 _ (u 1) (by change ‖snocPad le_rfl d.1.2.1 r0‖ ^ 2 + r1 ^ 2 < 1; rw [snocPad_norm_sq]; nlinarith [hq_sq, sq_nonneg r2, sq_nonneg r3]),
    thetaClampStructMap_mk_lt f3 _ (u 2) (by change ‖snocPad le_rfl (snocPad le_rfl d.1.2.1 r0) r1‖ ^ 2 + r2 ^ 2 < 1; rw [snocPad_norm_sq, snocPad_norm_sq]; nlinarith [hq_sq, sq_nonneg r3]),
    thetaClampStructMap_mk_lt f4 _ (u 3) (by change ‖snocPad le_rfl (snocPad le_rfl (snocPad le_rfl d.1.2.1 r0) r1) r2‖ ^ 2 + r3 ^ 2 < 1; rw [snocPad_norm_sq, snocPad_norm_sq, snocPad_norm_sq]; linarith [hq_sq])]
  have hb : wittenMidBase k N m k0 (0, d.1.1) = f4.toFun (f3.toFun (f2.toFun (f1.toFun d.1.1))) := by
    induction d.1.1 using Quotient.inductionOn with | h pq =>
    refine congrArg (Quotient.mk (MulAction.orbitRel (SpinGroup (k + 4)) (SpinPrincipal (k + 4) (N + 4 * (k0 + 1)) m)))
      (principalTotalEquivProd.injective (Prod.ext (quatAlignRot_blockStiefel k N k0 pq.frame) ?_))
    have hw0 : wittenSpinor4Path 0 = vacSpinor 4 := wittenSpinor4Path_zero
    calc spinorTensorUnit k m (wittenSpinor4Path 0) (norm_wittenSpinor4Path 0) pq.fiber
        = spinorTensorUnit k m (vacSpinor 4) (by rw [← hw0]; exact norm_wittenSpinor4Path 0) pq.fiber := Subtype.ext (PiLp.ext fun ⟨j, S⟩ => by simp [spinorTensorUnit, hw0])
      _ = _ := spinorTensorUnit_vac4_eq_four_step k m pq.fiber
  refine congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext hb (tautBundle_heq hb _ _ ?_)))
  change radialScale 1 ‖d.1.2.1‖ ‖clampQuat (cube4ToQuat 1 u)‖ • soActVec (quatAlignRot N k0) (wittenMidRawVec (k0 := k0) d.1.2.1 (clampQuat (cube4ToQuat 1 u))) =
    snocPad (by omega : N + 3 + 1 ≤ N + 4 * (k0 + 1)) (snocPad le_rfl (snocPad le_rfl (snocPad le_rfl d.1.2.1 r0) r1) r2) r3
  rw [hcl]; unfold wittenMidRawVec; rw [quatAlignRot_mulVec_add, cube4ToQuat_one_coords u 0, cube4ToQuat_one_coords u 1, cube4ToQuat_one_coords u 2, cube4ToQuat_one_coords u 3]
  by_cases hD0 : Real.sqrt (‖d.1.2.1‖ ^ 2 + ‖cube4ToQuat 1 u‖ ^ 2) = 0
  · have hsq0 : ‖d.1.2.1‖ ^ 2 + ‖cube4ToQuat 1 u‖ ^ 2 = 0 := by have := congrArg (· ^ 2) hD0; rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
    have hv0 : d.1.2.1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖d.1.2.1‖, sq_nonneg ‖cube4ToQuat 1 u‖, norm_nonneg d.1.2.1])
    have hr0 : r0 = 0 := by nlinarith [hq_sq, sq_nonneg ‖d.1.2.1‖, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
    have hr1 : r1 = 0 := by nlinarith [hq_sq, sq_nonneg ‖d.1.2.1‖, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
    have hr2 : r2 = 0 := by nlinarith [hq_sq, sq_nonneg ‖d.1.2.1‖, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
    have hr3 : r3 = 0 := by nlinarith [hq_sq, sq_nonneg ‖d.1.2.1‖, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
    simp only [radialScale, hD0, ↓reduceIte, zero_smul]; ext i; rw [snocPad4_apply, hv0, hr0, hr1, hr2, hr3]; simp
  · have hDlt : Real.sqrt (‖d.1.2.1‖ ^ 2 + ‖cube4ToQuat 1 u‖ ^ 2) ≤ 1 := (Real.sqrt_le_sqrt hlt.le).trans Real.sqrt_one.le
    simp only [radialScale, if_neg hD0, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, min_eq_right hDlt, div_self hD0, one_smul]; rfl

private lemma wittenMidMap_zero_one_ge (k N m k0 : ℕ)
    (d : DiskBundle (EuclideanSpace ℝ (Fin k)) (spinStructure k N m).tautBundle) (u : Fin 4 → I)
    (hge : 1 ≤ ‖d.1.2.1‖ ^ 2 + ‖cube4ToQuat 1 u‖ ^ 2) :
    let f1 := spinStabHom k N (N + 1) m m le_rfl le_rfl; let f2 := spinStabHom (k + 1) (N + 1) (N + 2) m m le_rfl le_rfl
    let f3 := spinStabHom (k + 2) (N + 2) (N + 3) m m le_rfl le_rfl; let f4 := spinStabHom (k + 3) (N + 3) (N + 4 * (k0 + 1)) m m (by omega) le_rfl
    wittenMidMap k N m k0 (thomMk d, 0, 1, ⟨clampQuat (cube4ToQuat 1 u), by rw [Metric.mem_closedBall, dist_zero_right]; exact norm_clampQuat_le _⟩) =
      thetaClampStructMap f4 (suspMk _ (thetaClampStructMap f3 (suspMk _ (thetaClampStructMap f2 (suspMk _ (thetaClampStructMap f1 (suspMk _ (thomMk d) (u 0))) (u 1))) (u 2))) (u 3)) := by
  intro f1 f2 f3 f4; have hcb : clampQuat (cube4ToQuat 1 u) ∈ Metric.closedBall (0 : ℍ) 1 := by rw [Metric.mem_closedBall, dist_zero_right]; exact norm_clampQuat_le _
  let r0 : ℝ := 2 * (u 0).1 - 1; let r1 : ℝ := 2 * (u 1).1 - 1; let r2 : ℝ := 2 * (u 2).1 - 1; let r3 : ℝ := 2 * (u 3).1 - 1
  have hq_sq : ‖cube4ToQuat 1 u‖ ^ 2 = r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := cube4ToQuat_one_norm_sq u
  have hLHS : wittenMidMap k N m k0 (thomMk d, 0, 1, ⟨clampQuat (cube4ToQuat 1 u), hcb⟩) = mthetaBase (spinStructure (k + 4) (N + 4 * (k0 + 1)) m) := by
    apply thomMk_eq_basepoint_of_norm_eq_one; change ‖(wittenMidDisk k N m k0 (d, 0, 1, ⟨clampQuat (cube4ToQuat 1 u), hcb⟩)).1.2.1‖ = 1
    dsimp only [wittenMidDisk]; rw [norm_radialScale_mul_eq]; simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
    by_cases hq1 : 1 ≤ ‖cube4ToQuat 1 u‖
    · rw [norm_clampQuat_eq_one_of_ge hq1]; exact min_eq_left (le_trans (show (1 : ℝ) ≤ Real.sqrt 1 by norm_num) (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖d.1.2.1‖])))
    · rw [clampQuat_eq_self_of_le (le_of_not_ge hq1)]; exact min_eq_left (le_trans (show (1 : ℝ) ≤ Real.sqrt 1 by norm_num) (Real.sqrt_le_sqrt hge))
  have hst : ∀ {k' N' N'' : ℕ} {hNN : N' + 1 ≤ N''} (f : TangentialHom (padStructure (spinStructure k' N' m).stabilize hNN) (spinStructure (k' + 1) N'' m))
      (s : I), thetaClampStructMap f (suspMk _ (mthetaBase _) s) = mthetaBase _ := fun f s => by rw [suspMk_eq_basepoint (Or.inl rfl), thetaClampStructMap_base]
  rw [hLHS]; symm
  by_cases h0 : ‖d.1.2.1‖ ^ 2 + r0 ^ 2 < 1
  · rw [thetaClampStructMap_mk_lt f1 d (u 0) h0]
    by_cases h1 : ‖snocPad le_rfl d.1.2.1 r0‖ ^ 2 + r1 ^ 2 < 1
    · rw [thetaClampStructMap_mk_lt f2 _ (u 1) (by change ‖snocPad le_rfl d.1.2.1 r0‖ ^ 2 + r1 ^ 2 < 1; exact h1)]
      by_cases h2 : ‖snocPad le_rfl (snocPad le_rfl d.1.2.1 r0) r1‖ ^ 2 + r2 ^ 2 < 1
      · rw [thetaClampStructMap_mk_lt f3 _ (u 2) (by change ‖snocPad le_rfl (snocPad le_rfl d.1.2.1 r0) r1‖ ^ 2 + r2 ^ 2 < 1; exact h2),
          thetaClampStructMap_mk_ge f4 _ (u 3) (by change 1 ≤ ‖snocPad le_rfl (snocPad le_rfl (snocPad le_rfl d.1.2.1 r0) r1) r2‖ ^ 2 + r3 ^ 2; rw [snocPad_norm_sq, snocPad_norm_sq, snocPad_norm_sq]; linarith [hq_sq])]
      · rw [thetaClampStructMap_mk_ge f3 _ (u 2) (by change 1 ≤ ‖snocPad le_rfl (snocPad le_rfl d.1.2.1 r0) r1‖ ^ 2 + r2 ^ 2; exact not_lt.mp h2), hst f4]
    · rw [thetaClampStructMap_mk_ge f2 _ (u 1) (by change 1 ≤ ‖snocPad le_rfl d.1.2.1 r0‖ ^ 2 + r1 ^ 2; exact not_lt.mp h1), hst f3, hst f4]
  · rw [thetaClampStructMap_mk_ge f1 d (u 0) (not_lt.mp h0), hst f2, hst f3, hst f4]

private lemma wittenMidMap_zero_one (k N m k0 : ℕ) (y : Mθ (spinStructure k N m)) (u : Fin 4 → I) :
    let f1 := spinStabHom k N (N + 1) m m le_rfl le_rfl; let f2 := spinStabHom (k + 1) (N + 1) (N + 2) m m le_rfl le_rfl
    let f3 := spinStabHom (k + 2) (N + 2) (N + 3) m m le_rfl le_rfl; let f4 := spinStabHom (k + 3) (N + 3) (N + 4 * (k0 + 1)) m m (by omega) le_rfl
    wittenMidMap k N m k0 (y, 0, 1, ⟨clampQuat (cube4ToQuat 1 u), by rw [Metric.mem_closedBall, dist_zero_right]; exact norm_clampQuat_le _⟩) =
      thetaClampStructMap f4 (suspMk _ (thetaClampStructMap f3 (suspMk _ (thetaClampStructMap f2 (suspMk _ (thetaClampStructMap f1 (suspMk _ y (u 0))) (u 1))) (u 2))) (u 3)) := by
  intro f1 f2 f3 f4; induction y using Quotient.inductionOn with | h o => cases o with
  | inr _ =>
    change mthetaBase _ = thetaClampStructMap f4 (suspMk _ (thetaClampStructMap f3 (suspMk _ (thetaClampStructMap f2 (suspMk _ (thetaClampStructMap f1 (suspMk _ (mthetaBase _) (u 0))) (u 1))) (u 2))) (u 3))
    rw [suspMk_eq_basepoint (Or.inl rfl), thetaClampStructMap_base, suspMk_eq_basepoint (Or.inl rfl), thetaClampStructMap_base,
      suspMk_eq_basepoint (Or.inl rfl), thetaClampStructMap_base, suspMk_eq_basepoint (Or.inl rfl), thetaClampStructMap_base]
  | inl d => by_cases hlt : ‖d.1.2.1‖ ^ 2 + ‖cube4ToQuat 1 u‖ ^ 2 < 1 <;>
      [exact wittenMidMap_zero_one_lt k N m k0 d u hlt; exact wittenMidMap_zero_one_ge k N m k0 d u (not_lt.mp hlt)]

private lemma piDegCast_mk {m₁ m₂ : ℕ} (h : m₁ = m₂) [Nontrivial (Fin m₁)] [Nontrivial (Fin m₂)]
    {X : Type*} [TopologicalSpace X] {x₀ : X} (p : Ω^ (Fin m₁) X x₀) :
    piDegCast h (Additive.ofMul (Quotient.mk _ p) : PointedHomotopyGroup m₁ X x₀) =
      (Additive.ofMul (Quotient.mk _ ⟨⟨fun t => p (t ∘ finCongr h),
        p.1.continuous.comp (continuous_pi fun i => continuous_apply (finCongr h i))⟩,
        fun t ⟨j, hj⟩ => p.2 _ ⟨(finCongr h).symm j, by simpa using hj⟩⟩) : PointedHomotopyGroup m₂ X x₀) := by
  subst h; simp only [piDegCast, AddEquiv.refl_apply]
  exact congrArg Additive.ofMul (congrArg Quotient.mk' (Subtype.ext (ContinuousMap.ext fun _ => rfl)))

private lemma clampStep_mk {k N N' m : ℕ} (hNN' : N + 1 ≤ N') (hk : 1 ≤ k)
    (q : Ω^ (Fin (1 + k)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m))) :
    letI : Nontrivial (Fin (1 + k)) := fin_nontrivial_of_two_le (by omega); letI : Nontrivial (Fin (1 + (k + 1))) := fin_nontrivial_of_two_le (by omega)
    let f := spinStabHom k N N' m m hNN' le_rfl
    inducedAddHom (1 + k + 1) (thetaClampStructMap f) (thetaClampStructMap_base f)
      (suspHomotopyHom (1 + k) _ (Additive.ofMul (Quotient.mk _ q) : PointedHomotopyGroup (1 + k) _ _)) =
      (Additive.ofMul (Quotient.mk _ ⟨(thetaClampStructMap f).comp (suspGenLoop q).1, fun t ht => by
        change thetaClampStructMap f ((suspGenLoop q).1 t) = _; rw [(suspGenLoop q).2 t ht, thetaClampStructMap_base]⟩) :
        PointedHomotopyGroup (1 + (k + 1)) _ _) := rfl

private lemma wittenMidMap_bdry (k N m k0 : ℕ)
    (p : Ω^ (Fin (1 + k)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m)))
    (τp τs τr : I) (t : Fin (1 + (k + 4)) → I) (ht : t ∈ Cube.boundary (Fin (1 + (k + 4)))) :
    wittenMidMap k N m k0 (p.1 (wittenTPre k (τp, t)), τs, τr, wittenCBall k (τp, t)) = mthetaBase _ := by
  rcases ht with ⟨j, hj⟩
  by_cases hj0 : j.1 = 0
  · have ht0 : t (0 : Fin (1 + (k + 4))) = 0 ∨ t (0 : Fin (1 + (k + 4))) = 1 := by
      have : j = (0 : Fin (1 + (k + 4))) := Fin.ext hj0; rwa [← this]
    have hbd : wittenTPre k (τp, t) ∈ Cube.boundary (Fin (1 + k)) := ⟨(0 : Fin (1 + k)), by
      rcases ht0 with h | h
      · left; simp only [wittenTPre, Fin.val_zero, ↓reduceIte, h, Set.Icc.coe_zero, mul_zero]; exact Set.projIcc_left (a := (0 : ℝ)) (b := 1) zero_le_one
      · right; simp only [wittenTPre, Fin.val_zero, ↓reduceIte, h, Set.Icc.coe_one, mul_one]
        exact Set.projIcc_of_right_le zero_le_one (by linarith [τp.2.2])⟩
    rw [p.2 _ hbd, wittenMidMap_base]
  · by_cases hjk : j.1 < 1 + k
    · have hbd : wittenTPre k (τp, t) ∈ Cube.boundary (Fin (1 + k)) := ⟨⟨j.1, hjk⟩, by simpa [wittenTPre, hj0] using hj⟩
      rw [p.2 _ hbd, wittenMidMap_base]
    · have hu : wittenTSuf k t ∈ Cube.boundary (Fin 4) := ⟨⟨j.1 - (1 + k), by omega⟩, by
        have heq : (⟨1 + k + (j.1 - (1 + k)), by omega⟩ : Fin (1 + (k + 4))) = j := Fin.ext (by dsimp; omega)
        simpa [wittenTSuf, heq] using hj⟩
      refine wittenMidMap_norm_one k N m k0 _ _ _ _ (norm_clampQuat_eq_one_of_ge ?_)
      have hge := norm_cube4ToQuat_ge (2 - τp.1) (wittenTSuf k t); rw [cube4Radius_eq_one_of_bdry hu, mul_one] at hge
      exact (by linarith [τp.2.2] : (1 : ℝ) ≤ 2 - τp.1).trans hge

private def wittenGStart (k N m k0 : ℕ)
    (p : Ω^ (Fin (1 + k)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m))) :
    Ω^ (Fin (1 + (k + 4))) (Mθ (spinStructure (k + 4) (N + 4 * (k0 + 1)) m)) (mthetaBase _) :=
  let eFin : Fin (1 + (k + 4)) ≃ Fin (5 + k) := finCongr (by omega)
  ⟨⟨fun t => soActThom (quatAlignRot N k0) (mspinWhitneySmashAux k N m k0
      (halfSmashMap (y₁ := mthetaBase (spinStructure k N m)) (y₂ := mthetaBase (spinStructure k N m))
        (hpOneIncl (k0 + 1) (Nat.succ_pos k0)) (ContinuousMap.id _) (ContinuousMap.id_apply _) (hpOneSusp4GenLoop p (t ∘ eFin.symm)))),
    (soActThom (quatAlignRot N k0)).continuous.comp ((mspinWhitneySmashAux k N m k0).continuous.comp
      ((halfSmashMap _ _ _).continuous.comp ((hpOneSusp4GenLoop p).1.continuous.comp
        (continuous_pi fun i => continuous_apply (eFin.symm i)))))⟩,
    fun t ⟨j, hj⟩ => by
      change soActThom _ (mspinWhitneySmashAux _ _ _ _ (halfSmashMap _ _ _ ((hpOneSusp4GenLoop p).1 (t ∘ eFin.symm)))) = _
      rw [(hpOneSusp4GenLoop p).2 _ ⟨eFin j, by simpa using hj⟩, halfSmashMap_basepoint]; rfl⟩

private def wittenGMid (k N m k0 : ℕ)
    (p : Ω^ (Fin (1 + k)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m))) :
    Ω^ (Fin (1 + (k + 4))) (Mθ (spinStructure (k + 4) (N + 4 * (k0 + 1)) m)) (mthetaBase _) :=
  ⟨⟨fun t => wittenMidMap k N m k0 (p.1 (wittenTPre k (1, t)), 1, 0, wittenCBall k (1, t)),
    (wittenMidMap k N m k0).continuous.comp
      ((p.1.continuous.comp ((continuous_wittenTPre k).comp (continuous_const.prodMk continuous_id))).prodMk
        (continuous_const.prodMk (continuous_const.prodMk ((continuous_wittenCBall k).comp (continuous_const.prodMk continuous_id)))))⟩,
    fun t ht => wittenMidMap_bdry k N m k0 p 1 1 0 t ht⟩

private def wittenGEnd (k N m k0 : ℕ)
    (p : Ω^ (Fin (1 + k)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m))) :
    Ω^ (Fin (1 + (k + 4))) (Mθ (spinStructure (k + 4) (N + 4 * (k0 + 1)) m)) (mthetaBase _) :=
  let f1 := spinStabHom k N (N + 1) m m le_rfl le_rfl; let f2 := spinStabHom (k + 1) (N + 1) (N + 2) m m le_rfl le_rfl
  let f3 := spinStabHom (k + 2) (N + 2) (N + 3) m m le_rfl le_rfl; let f4 := spinStabHom (k + 3) (N + 3) (N + 4 * (k0 + 1)) m m (by omega) le_rfl
  ⟨⟨fun t => thetaClampStructMap f4 (suspMk _ (thetaClampStructMap f3 (suspMk _ (thetaClampStructMap f2 (suspMk _
      (thetaClampStructMap f1 (suspMk _ (p.1 (fun i : Fin (1 + k) => t ⟨i.1, by omega⟩)) (t ⟨1 + k, by omega⟩)))
      (t ⟨1 + k + 1, by omega⟩))) (t ⟨1 + k + 2, by omega⟩))) (t ⟨1 + k + 3, by omega⟩)),
    by
      have h0 : Continuous (fun t : Fin (1 + (k + 4)) → I => p.1 (fun i : Fin (1 + k) => t ⟨i.1, by omega⟩)) :=
        p.1.continuous.comp (continuous_pi fun i => continuous_apply (⟨i.1, by omega⟩ : Fin (1 + (k + 4))))
      have h1 := (thetaClampStructMap f1).continuous.comp (continuous_quotient_mk'.comp (h0.prodMk (continuous_apply (⟨1 + k, by omega⟩ : Fin (1 + (k + 4))))))
      have h2 := (thetaClampStructMap f2).continuous.comp (continuous_quotient_mk'.comp (h1.prodMk (continuous_apply (⟨1 + k + 1, by omega⟩ : Fin (1 + (k + 4))))))
      have h3 := (thetaClampStructMap f3).continuous.comp (continuous_quotient_mk'.comp (h2.prodMk (continuous_apply (⟨1 + k + 2, by omega⟩ : Fin (1 + (k + 4))))))
      exact (thetaClampStructMap f4).continuous.comp (continuous_quotient_mk'.comp (h3.prodMk (continuous_apply (⟨1 + k + 3, by omega⟩ : Fin (1 + (k + 4))))))⟩,
    fun t ht => by
      have hpre1 : wittenTPre k (1, t) = fun i : Fin (1 + k) => t ⟨i.1, by omega⟩ := funext fun i => by
        by_cases hi : i.1 = 0
        · simp only [wittenTPre, hi, ↓reduceIte, Set.Icc.coe_one, show (2 - 1 : ℝ) = 1 by norm_num, one_mul, Set.projIcc_val]
          exact congrArg t (Fin.ext (by simp))
        · simp only [wittenTPre, hi, ↓reduceIte]
      have h21 : (2 - (1 : I).1 : ℝ) = 1 := by norm_num
      have h01 := wittenMidMap_zero_one k N m k0 (p.1 (fun i : Fin (1 + k) => t ⟨i.1, by omega⟩)) (wittenTSuf k t)
      have hbd := wittenMidMap_bdry k N m k0 p 1 0 1 t ht
      rw [hpre1] at hbd; simp only [wittenCBall, h21] at hbd; exact h01.symm.trans hbd⟩

private lemma witten_stage1_homotopic (k N m k0 : ℕ)
    (p : Ω^ (Fin (1 + k)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m))) :
    GenLoop.Homotopic (wittenGStart k N m k0 p) (wittenGMid k N m k0 p) := by
  let eFin : Fin (1 + (k + 4)) ≃ Fin (5 + k) := finCongr (by omega)
  refine ⟨{ toContinuousMap := (wittenMidMap k N m k0).comp ⟨fun st => (p.1 (wittenTPre k st), (1, 0, wittenCBall k st)),
              (p.1.continuous.comp (continuous_wittenTPre k)).prodMk (continuous_const.prodMk (continuous_const.prodMk (continuous_wittenCBall k)))⟩,
            map_zero_left := fun t => ?_, map_one_left := fun _ => rfl,
            prop' := fun τ t ht => (wittenMidMap_bdry k N m k0 p τ 1 0 t ht).trans ((wittenGStart k N m k0 p).2 t ht).symm }⟩
  have hloop : (hpOneSusp4GenLoop p).1 (t ∘ eFin.symm) =
      if ((t ∘ eFin.symm) 0).1 ≤ 1 / 2 then halfSmashMk (hpCubeMap 0 2 (splitSuffix (t ∘ eFin.symm))) (p.1 (susp4FoldPrefix (t ∘ eFin.symm)))
      else halfSmashMk (hpBasepoint 1) (p.1 (susp4FoldPrefix (t ∘ eFin.symm))) := rfl
  change wittenMidMap k N m k0 (p.1 (wittenTPre k (0, t)), 1, 0, wittenCBall k (0, t)) =
    soActThom (quatAlignRot N k0) (mspinWhitneySmashAux k N m k0
      (halfSmashMap (y₁ := mthetaBase (spinStructure k N m)) (y₂ := mthetaBase (spinStructure k N m))
        (hpOneIncl (k0 + 1) (Nat.succ_pos k0)) (ContinuousMap.id _) (ContinuousMap.id_apply _) ((hpOneSusp4GenLoop p).1 (t ∘ eFin.symm))))
  have ht0 : (t ∘ eFin.symm) (0 : Fin (5 + k)) = t (0 : Fin (1 + (k + 4))) := congrArg t (Fin.ext (by simp [eFin]))
  rw [hloop, ht0]
  have hts : wittenTSuf k t = splitSuffix (t ∘ eFin.symm) := funext fun j => congrArg t (Fin.ext (by simp [eFin]))
  have hbp : ∀ y, mthetaBase (spinStructure (k + 4) (N + 4 * (k0 + 1)) m) =
      soActThom (quatAlignRot N k0) (mspinWhitneySmashAux k N m k0 (halfSmashMk (hpBasepoint (k0 + 1)) y)) := fun y => by
    have h1 : (1 : ℍ) ∈ Metric.closedBall (0 : ℍ) 1 := by simp [Metric.mem_closedBall]
    have h := (wittenMidMap_norm_one k N m k0 y 1 0 ⟨1, h1⟩ (by simp)).symm.trans (wittenMidMap_one_zero k N m k0 y ⟨1, h1⟩)
    have hth : thomTautQuatLineHomeomorphQuatProj k0 (thomMk (hpDiskPt k0 1 (by simp))) = hpBasepoint (k0 + 1) := by
      rw [(thomMk_eq_basepoint_iff (F := EuclideanSpace ℝ (Fin 4)) (E := TautQuatLineFiber k0) (hpDiskPt k0 1 (by simp))).mpr
          (by change ‖quatRightMul (quatSphereBasepoint k0).1 1‖ = 1; simp [norm_quatRightMul, norm_eq_of_mem_sphere]),
        thomTautQuatLineHomeomorphQuatProj_base]
    rwa [hth] at h
  by_cases hs : (t (0 : Fin (1 + (k + 4)))).1 ≤ 1 / 2
  · rw [if_pos hs, halfSmashMap_mk]
    by_cases hr : cube4Radius (wittenTSuf k t) ≤ 1 / 2
    · rw [wittenMidMap_one_zero]
      have hpre : wittenTPre k (0, t) = susp4FoldPrefix (t ∘ eFin.symm) := funext fun i => by
        by_cases hi : i.1 = 0
        · simp only [wittenTPre, susp4FoldPrefix, hi, ↓reduceIte, ht0, ← hts, susp4FoldS, Set.Icc.coe_zero, sub_zero,
            min_eq_left (by linarith : (1 : ℝ) ≤ 2 - 2 * cube4Radius (wittenTSuf k t)), one_mul, if_pos hs]
        · simp only [wittenTPre, susp4FoldPrefix, hi, ↓reduceIte]; exact congrArg t (Fin.ext (by simp [eFin]))
      rw [hpre]; congr 2; change halfSmashMk (hpCubeMap k0 (2 - (0 : I).1) (wittenTSuf k t)) _ = _
      rw [show (2 - (0 : I).1 : ℝ) = 2 by norm_num, ← hpOneIncl_hpCubeMap, hts]; rfl
    · have hgt : 1 ≤ (2 - (0 : I).1) * cube4Radius (wittenTSuf k t) := by simp; linarith [not_le.mp hr]
      rw [wittenMidMap_norm_one k N m k0 _ _ _ _ (norm_clampQuat_eq_one_of_ge (hgt.trans (norm_cube4ToQuat_ge _ _))),
        ← hts, hpCubeMap_of_ge_one (by linarith [not_le.mp hr]), hpOneIncl_hpBasepoint]; exact hbp _
  · rw [if_neg hs, halfSmashMap_mk, hpOneIncl_hpBasepoint]
    have hbd : wittenTPre k (0, t) ∈ Cube.boundary (Fin (1 + k)) := ⟨(0 : Fin (1 + k)), Or.inr (by
      simp only [wittenTPre, Fin.val_zero, ↓reduceIte, Set.Icc.coe_zero, sub_zero]
      exact Set.projIcc_of_right_le zero_le_one (by linarith [not_le.mp hs]))⟩
    rw [p.2 _ hbd, wittenMidMap_base]; exact hbp _

private lemma witten_stage2_homotopic (k N m k0 : ℕ)
    (p : Ω^ (Fin (1 + k)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m))) :
    GenLoop.Homotopic (wittenGMid k N m k0 p) (wittenGEnd k N m k0 p) := by
  refine ⟨{ toContinuousMap := (wittenMidMap k N m k0).comp
              ⟨fun st => (p.1 (wittenTPre k (1, st.2)), (unitInterval.symm st.1, st.1, wittenCBall k (1, st.2))),
                (p.1.continuous.comp ((continuous_wittenTPre k).comp (continuous_const.prodMk continuous_snd))).prodMk
                  ((unitInterval.continuous_symm.comp continuous_fst).prodMk (continuous_fst.prodMk
                    ((continuous_wittenCBall k).comp (continuous_const.prodMk continuous_snd))))⟩,
            map_zero_left := fun t => by simp [wittenGMid], map_one_left := fun t => ?_,
            prop' := fun τ t ht => (wittenMidMap_bdry k N m k0 p 1 (unitInterval.symm τ) τ t ht).trans
              (wittenMidMap_bdry k N m k0 p 1 1 0 t ht).symm }⟩
  have hpre1 : wittenTPre k (1, t) = fun i : Fin (1 + k) => t ⟨i.1, by omega⟩ := funext fun i => by
    by_cases hi : i.1 = 0
    · simp only [wittenTPre, hi, ↓reduceIte, Set.Icc.coe_one, show (2 - 1 : ℝ) = 1 by norm_num, one_mul, Set.projIcc_val]
      exact congrArg t (Fin.ext (by simp))
    · simp only [wittenTPre, hi, ↓reduceIte]
  have h21 : (2 - (1 : I).1 : ℝ) = 1 := by norm_num
  change wittenMidMap k N m k0 (p.1 (wittenTPre k (1, t)), unitInterval.symm 1, 1, wittenCBall k (1, t)) = _
  rw [unitInterval.symm_one]; simp only [wittenCBall, h21, hpre1]; exact wittenMidMap_zero_one k N m k0 _ (wittenTSuf k t)

private lemma witten_lhs_eq_mk_gStart (k N m k0 : ℕ) (hk : 1 ≤ k)
    (p : Ω^ (Fin (1 + k)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m))) :
    letI : Nontrivial (Fin (1 + k)) := fin_nontrivial_of_two_le (by omega); letI : Nontrivial (Fin (5 + k)) := fin_nontrivial_of_two_le (by omega)
    letI : Nontrivial (Fin (1 + (k + 4))) := fin_nontrivial_of_two_le (by omega)
    inducedAddHom (1 + (k + 4)) (soActThom (θ := spinStructure (k + 4) (N + 4 * (k0 + 1)) m) (quatAlignRot N k0)) (soActThom_base _)
      (piDegCast (by omega : 5 + k = 1 + (k + 4))
        (inducedAddHom (5 + k) (mspinWhitneySmash k N m (k0 + 1) (Nat.succ_pos k0)) (mspinWhitneySmash_base k N m (k0 + 1) (Nat.succ_pos k0))
          (inducedAddHom (5 + k) (halfSmashMap (y₁ := mthetaBase (spinStructure k N m)) (y₂ := mthetaBase (spinStructure k N m))
              (hpOneIncl (k0 + 1) (Nat.succ_pos k0)) (ContinuousMap.id _) (ContinuousMap.id_apply _))
            (halfSmashMap_basepoint _ _ _) (hpOneSusp4Hom k hk (mthetaBase (spinStructure k N m)) (Additive.ofMul (Quotient.mk _ p) : PointedHomotopyGroup (1 + k) _ _))))) =
      (Additive.ofMul (Quotient.mk _ (wittenGStart k N m k0 p)) : PointedHomotopyGroup (1 + (k + 4)) _ _) := by
  let _ : Nontrivial (Fin (1 + k)) := fin_nontrivial_of_two_le (by omega); let _ : Nontrivial (Fin (5 + k)) := fin_nontrivial_of_two_le (by omega)
  let _ : Nontrivial (Fin (1 + (k + 4))) := fin_nontrivial_of_two_le (by omega)
  have hws : mspinWhitneySmash k N m (k0 + 1) (Nat.succ_pos k0) = mspinWhitneySmashAux k N m k0 := rfl
  have hp4 : hpOneSusp4Hom k hk (mthetaBase (spinStructure k N m)) (Additive.ofMul (Quotient.mk _ p) : PointedHomotopyGroup (1 + k) _ _) =
      (Additive.ofMul (Quotient.mk _ (hpOneSusp4GenLoop p)) : PointedHomotopyGroup (5 + k) _ _) := rfl
  rw [hp4, inducedAddHom_mk, inducedAddHom_mk, piDegCast_mk, inducedAddHom_mk]
  refine congrArg Additive.ofMul (congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => ?_)))
  change soActThom (quatAlignRot N k0) (mspinWhitneySmash k N m (k0 + 1) (Nat.succ_pos k0)
    (halfSmashMap (y₁ := mthetaBase (spinStructure k N m)) (y₂ := mthetaBase (spinStructure k N m))
      (hpOneIncl (k0 + 1) (Nat.succ_pos k0)) (ContinuousMap.id _) (ContinuousMap.id_apply _) ((hpOneSusp4GenLoop p).1 (t ∘ finCongr (by omega : 5 + k = 1 + (k + 4)))))) =
    soActThom (quatAlignRot N k0) (mspinWhitneySmashAux k N m k0
      (halfSmashMap (y₁ := mthetaBase (spinStructure k N m)) (y₂ := mthetaBase (spinStructure k N m))
        (hpOneIncl (k0 + 1) (Nat.succ_pos k0)) (ContinuousMap.id _) (ContinuousMap.id_apply _) ((hpOneSusp4GenLoop p).1 (t ∘ (finCongr (by omega : 1 + (k + 4) = 5 + k)).symm))))
  rw [hws]; congr 4

private lemma witten_rhs_eq_mk_gEnd (k N m k0 : ℕ) (hk : 1 ≤ k)
    (p : Ω^ (Fin (1 + k)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m))) :
    letI : Nontrivial (Fin (1 + k)) := fin_nontrivial_of_two_le (by omega); letI : Nontrivial (Fin (1 + (k + 4))) := fin_nontrivial_of_two_le (by omega)
    letI : Nontrivial (Fin (1 + (k + 1))) := fin_nontrivial_of_two_le (by omega); letI : Nontrivial (Fin (1 + (k + 2))) := fin_nontrivial_of_two_le (by omega)
    letI : Nontrivial (Fin (1 + (k + 3))) := fin_nontrivial_of_two_le (by omega)
    let f1 := spinStabHom k N (N + 1) m m le_rfl le_rfl; let f2 := spinStabHom (k + 1) (N + 1) (N + 2) m m le_rfl le_rfl
    let f3 := spinStabHom (k + 2) (N + 2) (N + 3) m m le_rfl le_rfl; let f4 := spinStabHom (k + 3) (N + 3) (N + 4 * (k0 + 1)) m m (by omega) le_rfl
    inducedAddHom (1 + (k + 3) + 1) (thetaClampStructMap f4) (thetaClampStructMap_base f4)
      (suspHomotopyHom (1 + (k + 3)) _ (inducedAddHom (1 + (k + 2) + 1) (thetaClampStructMap f3) (thetaClampStructMap_base f3)
        (suspHomotopyHom (1 + (k + 2)) _ (inducedAddHom (1 + (k + 1) + 1) (thetaClampStructMap f2) (thetaClampStructMap_base f2)
          (suspHomotopyHom (1 + (k + 1)) _ (inducedAddHom (1 + k + 1) (thetaClampStructMap f1) (thetaClampStructMap_base f1)
            (suspHomotopyHom (1 + k) _ (Additive.ofMul (Quotient.mk _ p) : PointedHomotopyGroup (1 + k) _ _)))))))) =
      (Additive.ofMul (Quotient.mk _ (wittenGEnd k N m k0 p)) : PointedHomotopyGroup (1 + (k + 4)) _ _) := by
  let _ : Nontrivial (Fin (1 + k)) := fin_nontrivial_of_two_le (by omega); let _ : Nontrivial (Fin (1 + (k + 4))) := fin_nontrivial_of_two_le (by omega)
  let _ : Nontrivial (Fin (1 + (k + 1))) := fin_nontrivial_of_two_le (by omega); let _ : Nontrivial (Fin (1 + (k + 2))) := fin_nontrivial_of_two_le (by omega)
  let _ : Nontrivial (Fin (1 + (k + 3))) := fin_nontrivial_of_two_le (by omega); intro f1 f2 f3 f4
  rw [clampStep_mk le_rfl hk, clampStep_mk le_rfl (by omega), clampStep_mk le_rfl (by omega), clampStep_mk (by omega) (by omega)]
  refine congrArg Additive.ofMul (congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => ?_)))
  change thetaClampStructMap f4 (suspMk _ (thetaClampStructMap f3 (suspMk _ (thetaClampStructMap f2 (suspMk _ (thetaClampStructMap f1
    (suspMk _ (p.1 (fun i => t i.castSucc.castSucc.castSucc.castSucc)) (t (Fin.last (1 + k)).castSucc.castSucc.castSucc)))
    (t (Fin.last (1 + (k + 1))).castSucc.castSucc))) (t (Fin.last (1 + (k + 2))).castSucc))) (t (Fin.last (1 + (k + 3))))) =
    thetaClampStructMap f4 (suspMk _ (thetaClampStructMap f3 (suspMk _ (thetaClampStructMap f2 (suspMk _ (thetaClampStructMap f1
      (suspMk _ (p.1 (fun i => t ⟨i.1, by omega⟩)) (t ⟨1 + k, by omega⟩))) (t ⟨1 + k + 1, by omega⟩))) (t ⟨1 + k + 2, by omega⟩))) (t ⟨1 + k + 3, by omega⟩))
  congr 1

/-- **Main level-wise theorem:** `wittenLevelHom` evaluates `hpOneIncl_* (hpOneSusp4Hom x)` to
`piSpin1EquivZMod2 x` for every `n ≥ 1` and `(k, N, m)` in the stable range `2 < k`, `k + 3 ≤ N`, `2 ≤ m`. -/
theorem wittenLevelHom_hpOneSusp4_eq (k N m n : ℕ) (hn : 1 ≤ n) (hk : 2 < k) (hN : k + 3 ≤ N) (hm : 2 ≤ m) :
    letI : Nontrivial (Fin (1 + k)) := fin_nontrivial_of_two_le (by omega); letI : Nontrivial (Fin (5 + k)) := fin_nontrivial_of_two_le (by omega)
    ∀ x : PointedHomotopyGroup (1 + k) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m)),
      wittenLevelHom k N m n hn (by omega) (by omega) hm
        (inducedAddHom (5 + k) (halfSmashMap (y₁ := mthetaBase (spinStructure k N m)) (y₂ := mthetaBase (spinStructure k N m))
            (hpOneIncl n hn) (ContinuousMap.id _) (ContinuousMap.id_apply _)) (halfSmashMap_basepoint _ _ _) (hpOneSusp4Hom k (by omega) (mthetaBase (spinStructure k N m)) x)) =
      piSpin1EquivZMod2 k N m hk hN hm x := by
  let _ : Nontrivial (Fin (1 + k)) := fin_nontrivial_of_two_le (by omega); let _ : Nontrivial (Fin (5 + k)) := fin_nontrivial_of_two_le (by omega)
  let _ : Nontrivial (Fin (1 + (k + 4))) := fin_nontrivial_of_two_le (by omega); let _ : Nontrivial (Fin (1 + (k + 1))) := fin_nontrivial_of_two_le (by omega)
  let _ : Nontrivial (Fin (1 + (k + 2))) := fin_nontrivial_of_two_le (by omega); let _ : Nontrivial (Fin (1 + (k + 3))) := fin_nontrivial_of_two_le (by omega)
  obtain ⟨k0, rfl⟩ : ∃ k0, k0 + 1 = n := ⟨n - 1, Nat.sub_add_cancel hn⟩; intro x
  have hclamp : ∀ {k' N' N'' : ℕ} (hNN : N' + 1 ≤ N'') (hk' : 2 < k') (hN' : k' + 3 ≤ N'),
      letI : Nontrivial (Fin (1 + k')) := fin_nontrivial_of_two_le (by omega); letI : Nontrivial (Fin (1 + (k' + 1))) := fin_nontrivial_of_two_le (by omega)
      ∀ y : PointedHomotopyGroup (1 + k') (Mθ (spinStructure k' N' m)) (mthetaBase (spinStructure k' N' m)),
        piSpin1EquivZMod2 (k' + 1) N'' m (by omega) (by omega) hm
          (inducedAddHom (1 + k' + 1) (thetaClampStructMap (spinStabHom k' N' N'' m m hNN le_rfl))
            (thetaClampStructMap_base _) (suspHomotopyHom (1 + k') _ y)) = piSpin1EquivZMod2 k' N' m hk' hN' hm y := fun {k' N' N''} hNN hk' hN' y => by
    let _ : Nontrivial (Fin (1 + k')) := fin_nontrivial_of_two_le (by omega); let _ : Nontrivial (Fin (1 + (k' + 1))) := fin_nontrivial_of_two_le (by omega)
    have hrad : inducedAddHom (1 + k' + 1) (thetaStructMap (spinStabHom k' N' N'' m m hNN le_rfl)) (thetaStructMap_base _) =
        inducedAddHom (1 + k' + 1) (thetaClampStructMap (spinStabHom k' N' N'' m m hNN le_rfl)) (thetaClampStructMap_base _) :=
      inducedAddHom_eq_of_homotopicRel (1 + k' + 1) (thetaStructMap_base _) (thetaClampStructMap_base _)
        ⟨{ toContinuousMap := thetaRadialHomotopy (spinStabHom k' N' N'' m m hNN le_rfl), map_zero_left := thetaRadialHomotopy_zero _,
           map_one_left := fun _ => rfl, prop' := fun _ _ hz => by rw [Set.mem_singleton_iff.mp hz]; rfl }⟩
    rw [← hrad]; exact piSpin1EquivZMod2_comp_mspinStep k' N' N'' m m hk' hN' hNN hm le_rfl y
  have hrot : ∀ a, inducedAddHom (1 + (k + 4)) (soActThom (θ := spinStructure (k + 4) (N + 4 * (k0 + 1)) m) (quatAlignRot N k0))
      (soActThom_base _) a = a := fun a =>
    congrFun (congrArg DFunLike.coe (inducedAddHom_soActThom_eq_id (1 + (k + 4))
      (θ := spinStructure (k + 4) (N + 4 * (k0 + 1)) m) (quatAlignRotPath N k0) (quatAlignRotPath_zero N k0))) a
  have hhom : piDegCast (by omega : 5 + k = 1 + (k + 4))
        (inducedAddHom (5 + k) (mspinWhitneySmash k N m (k0 + 1) (Nat.succ_pos k0)) (mspinWhitneySmash_base k N m (k0 + 1) (Nat.succ_pos k0))
          (inducedAddHom (5 + k) (halfSmashMap (y₁ := mthetaBase (spinStructure k N m)) (y₂ := mthetaBase (spinStructure k N m))
              (hpOneIncl (k0 + 1) (Nat.succ_pos k0)) (ContinuousMap.id _) (ContinuousMap.id_apply _))
            (halfSmashMap_basepoint _ _ _) (hpOneSusp4Hom k (by omega) (mthetaBase (spinStructure k N m)) x))) =
      inducedAddHom (1 + (k + 3) + 1) (thetaClampStructMap (spinStabHom (k + 3) (N + 3) (N + 4 * (k0 + 1)) m m (by omega) le_rfl))
        (thetaClampStructMap_base _) (suspHomotopyHom (1 + (k + 3)) _
          (inducedAddHom (1 + (k + 2) + 1) (thetaClampStructMap (spinStabHom (k + 2) (N + 2) (N + 3) m m le_rfl le_rfl)) (thetaClampStructMap_base _)
            (suspHomotopyHom (1 + (k + 2)) _ (inducedAddHom (1 + (k + 1) + 1) (thetaClampStructMap (spinStabHom (k + 1) (N + 1) (N + 2) m m le_rfl le_rfl))
              (thetaClampStructMap_base _) (suspHomotopyHom (1 + (k + 1)) _ (inducedAddHom (1 + k + 1) (thetaClampStructMap (spinStabHom k N (N + 1) m m le_rfl le_rfl))
                (thetaClampStructMap_base _) (suspHomotopyHom (1 + k) _ x))))))) := by
    rw [← hrot (piDegCast (by omega : 5 + k = 1 + (k + 4)) (inducedAddHom (5 + k) (mspinWhitneySmash k N m (k0 + 1) (Nat.succ_pos k0))
      (mspinWhitneySmash_base k N m (k0 + 1) (Nat.succ_pos k0)) (inducedAddHom (5 + k) (halfSmashMap (y₁ := mthetaBase (spinStructure k N m))
        (y₂ := mthetaBase (spinStructure k N m)) (hpOneIncl (k0 + 1) (Nat.succ_pos k0)) (ContinuousMap.id _) (ContinuousMap.id_apply _))
        (halfSmashMap_basepoint _ _ _) (hpOneSusp4Hom k (by omega) (mthetaBase (spinStructure k N m)) x))))]
    refine Additive.rec (fun x => Quotient.inductionOn x fun p => ?_) x
    exact (witten_lhs_eq_mk_gStart k N m k0 (by omega) p).trans
      ((congrArg Additive.ofMul (Quotient.sound ((witten_stage1_homotopic k N m k0 p).trans
        (witten_stage2_homotopic k N m k0 p)))).trans (witten_rhs_eq_mk_gEnd k N m k0 (by omega) p).symm)
  dsimp only [wittenLevelHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  calc piSpin1EquivZMod2 (k + 4) (N + 4 * (k0 + 1)) m (by omega) (by omega) hm _
      = piSpin1EquivZMod2 (k + 4) (N + 4 * (k0 + 1)) m (by omega) (by omega) hm _ := congrArg _ hhom
    _ = piSpin1EquivZMod2 (k + 3) (N + 3) m (by omega) (by omega) hm _ := hclamp (k' := k + 3) (N' := N + 3) (N'' := N + 4 * (k0 + 1)) (by omega) (by omega) (by omega) _
    _ = piSpin1EquivZMod2 (k + 2) (N + 2) m (by omega) (by omega) hm _ := hclamp (k' := k + 2) (N' := N + 2) (N'' := N + 3) le_rfl (by omega) (by omega) _
    _ = piSpin1EquivZMod2 (k + 1) (N + 1) m (by omega) (by omega) hm _ := hclamp (k' := k + 1) (N' := N + 1) (N'' := N + 2) le_rfl (by omega) (by omega) _
    _ = piSpin1EquivZMod2 k N m hk hN hm x := hclamp (k' := k) (N' := N) (N'' := N + 1) le_rfl hk hN x

/-- Concrete non-vacuous witness: `wittenLevelHom` evaluates to `1 ≠ 0 ∈ ZMod 2` on `ℍℙ²`
at `(k, N, m) = (3, 6, 2)`. -/
theorem wittenLevelHom_ne_zero_witness :
    letI : Nontrivial (Fin (5 + 3)) := fin_nontrivial_of_two_le (by omega)
    ∃ y : PointedHomotopyGroup (5 + 3)
        (HalfSmash (QuatProjManifold 2) (Mθ (spinStructure 3 6 2)) (mthetaBase (spinStructure 3 6 2)))
        (halfSmashBasepoint (QuatProjManifold 2) (Mθ (spinStructure 3 6 2)) (mthetaBase (spinStructure 3 6 2))),
      wittenLevelHom 3 6 2 2 (by omega) (by omega) (by omega) (by omega) y = 1 ∧ y ≠ 0 := by
  let _ : Nontrivial (Fin (1 + 3)) := fin_nontrivial_of_two_le (by omega); let _ : Nontrivial (Fin (5 + 3)) := fin_nontrivial_of_two_le (by omega)
  have hex : ∃ y, wittenLevelHom 3 6 2 2 (by omega) (by omega) (by omega) (by omega) y = 1 := by
    let x₁ := (piSpin1EquivZMod2 3 6 2 (by omega) (by omega) (by omega)).symm 1
    exact ⟨inducedAddHom (5 + 3) (halfSmashMap (y₁ := mthetaBase (spinStructure 3 6 2)) (y₂ := mthetaBase (spinStructure 3 6 2))
          (hpOneIncl 2 (by omega)) (ContinuousMap.id _) (ContinuousMap.id_apply _)) (halfSmashMap_basepoint _ _ _) (hpOneSusp4Hom 3 (by omega) (mthetaBase (spinStructure 3 6 2)) x₁),
      (wittenLevelHom_hpOneSusp4_eq 3 6 2 2 (by omega) (by omega) (by omega) (by omega) x₁).trans
        ((piSpin1EquivZMod2 3 6 2 (by omega) (by omega) (by omega)).apply_symm_apply 1)⟩
  obtain ⟨y, hy1⟩ := hex
  exact ⟨y, hy1, fun h0 => one_ne_zero (α := ZMod 2) (by rw [← hy1, h0, map_zero])⟩

end SymmetryPhysics.Topology.GeometricBordism.WittenSU2
