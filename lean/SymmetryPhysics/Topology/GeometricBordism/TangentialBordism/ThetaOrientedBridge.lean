/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismOrientation
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralCollaredBoundary

/-!
# Oriented `ThetaBordism.Slab` Boundary Theorem

Connects collared `SO`-bordisms `B : ThetaBordism hN1 s t` (`θ = orientedStructure k N`) to
integral collared boundary fundamental classes (`IntegralCollaredBoundary`):

1. `thetaBordism_oriented_collar`: pulling back the induced collared boundary orientation on
   `∂(B.Slab)` along `bordismBdyHomeo B : s.M ⊕ t.M ≃ₜ ∂(B.Slab)` yields `O_s ⊕ O_t.reverse`.
2. `thetaBordism_boundary_pushforward_eq`: `i_L_* [s.M]_ℤ = i_R_* [t.M]_ℤ` in `H_d(B.Slab; ℤ)`.
3. `thetaBordism_boundary_signature_eq`: for `d = 4 * m`,
   `σ(∂B.Slab, O_∂) = σ(s.M, O_s) - σ(t.M, O_t)`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix CategoryTheory Opposite
open scoped Classical ContDiff RealInnerProductSpace BigOperators
namespace SymmetryPhysics.Topology.GeometricBordism
open PoincareDuality Mod2CapProduct LocalEuclideanHomology IntegralCohomology Tubular PontryaginThom Tangential Theta

section BordismBridge

variable {d k N : ℕ} {hN : d + k ≤ N} {hN1 : d + k + 1 ≤ N} {X : Type*} [TopologicalSpace X]
  {s t : ThetaSingularManifold d k N hN (orientedStructure k N) X}

/-- Canonical topological boundary collar on `B.Slab` induced by `B.toSmoothBordism`. -/
abbrev bordismCollar (B : ThetaBordism hN1 s t) :
    TopologicalBoundaryCollar B.Slab (((𝓡 d).prod (𝓡∂ 1)).boundary B.Slab) :=
  topologicalBoundaryCollarOfSmoothBordism B.toSmoothBordism

private abbrev cylTopU (d : ℕ) : Set (ModelCyl d) := {p | 0 < p.1.2}
private abbrev cylEuclU (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {v | euclidInit v ∈ Metric.ball 0 1 ∧ v (Fin.last d) ∈ Set.Ioo (0 : ℝ) 1}
private def cylPtE (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) := euclidSnoc 0 (3 / 8)
private def cylTopHomeo (d : ℕ) : ↥(cylTopU d) ≃ₜ ↥(cylEuclU d) where
  toFun p := ⟨euclidSnoc p.1.1.1 p.1.1.2, ⟨by rw [euclidInit_euclidSnoc]; exact p.1.2.1,
    by rw [euclidSnoc_last]; exact p.2, by rw [euclidSnoc_last]; exact p.1.2.2.2⟩⟩
  invFun v := ⟨⟨(euclidInit v.1, v.1 (Fin.last d)), v.2.1, v.2.2.1.le, v.2.2.2⟩, v.2.2.1⟩
  left_inv _ := by ext <;> simp
  right_inv _ := Subtype.ext (euclidSnoc_euclidInit_last _)
  continuous_toFun := (continuous_euclidSnoc.comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))).subtype_mk _
  continuous_invFun := ((continuous_euclidInit.comp continuous_subtype_val).prodMk (continuous_euclidLast.comp continuous_subtype_val) |>.subtype_mk _).subtype_mk _
private lemma cylTopHomeo_pt (d : ℕ) (p : ↥(cylTopU d)) :
    p ∈ Subtype.val ⁻¹' ({modelCylPt d}ᶜ : Set (ModelCyl d)) ↔ cylTopHomeo d p ∈ Subtype.val ⁻¹' ({cylPtE d}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
  not_congr ⟨fun h => by change euclidSnoc p.1.1.1 p.1.1.2 = euclidSnoc 0 (3 / 8); rw [show p.1 = modelCylPt d from h]; rfl,
    fun h => by
      have h' : euclidSnoc p.1.1.1 p.1.1.2 = euclidSnoc 0 (3 / 8) := h
      exact Subtype.ext (Prod.ext (by have := congrArg euclidInit h'; rwa [euclidInit_euclidSnoc, euclidInit_euclidSnoc] at this)
        (by have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v (Fin.last d)) h'; rwa [euclidSnoc_last, euclidSnoc_last] at this))⟩

/-- Shared collar-side local generator computation for both `s.M` (`σ = +B.δ`) and `t.M` (`σ = -B.δ`). -/
private lemma collar_side_boundary_localGen (B : ThetaBordism hN1 s t)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (eM : M → EuclideanSpace ℝ (Fin (d + k))) (heM : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ eM)
    (himmM : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) eM x))
    (SM : NormalThetaStructure (orientedStructure k N) ⟨normalGaussMap d eM himmM hN, continuous_normalGaussMap heM himmM hN⟩)
    {I : Opens ℝ} {Ocol : Opens B.U} (col : Diffeomorph ((𝓡 d).prod 𝓘(ℝ, ℝ)) (𝓡 (d + 1)) (M × I) Ocol ∞)
    (hcol_E : ∀ (x : M) (r : I), B.E (col (x, r)).1 = snocVec (d + k) (eM x, r.1))
    (hcol_lift : ∀ (x : M) (r : I), B.lift.lift (col (x, r)).1 = SM.lift x)
    (τ₀ σ : ℝ) (hσ : σ ≠ 0) (hγI : ∀ r : Set.Ico (0 : ℝ) 1, τ₀ + σ * r.1 ∈ I)
    (hγInt : ∀ r : ℝ, 0 < r → r < 1 → 0 < τ₀ + σ * r ∧ τ₀ + σ * r < B.L)
    (ιBdy : C(M, ↥(((𝓡 d).prod (𝓡∂ 1)).boundary B.Slab)))
    (eSide : OpenPartialHomeomorph ↥(((𝓡 d).prod (𝓡∂ 1)).boundary B.Slab) (EuclideanSpace ℝ (Fin d)))
    (x : M) (cx : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    (hcx : cx ∈ atlas (EuclideanSpace ℝ (Fin d)) M) (hx : x ∈ cx.source)
    (hxBdy : ιBdy x ∈ eSide.source) (hTarget : eSide.target = cx.target)
    (hSide_eq : ∀ y ∈ cx.source, eSide (ιBdy y) = cx y)
    (hSide_symm : ∀ v ∈ cx.target, eSide.symm v = ιBdy (cx.symm v))
    (hCol_match : ∀ (y : M) (r : Set.Ico (0 : ℝ) 1),
      ((boundaryIndexedCollar (bordismCollar B) (ιBdy y, r)).1 : B.Slab).1 =
        (col (y, ⟨τ₀ + σ * r.1, hγI r⟩)).1) :
    let ε_σ : ℤˣ := if 0 < σ then 1 else -1
    intChartLocalHomologyEquiv eSide hxBdy d
      ((intCollaredBoundaryOrientation (bordismCollar B) (bordismIntOrientation B)).localGen (ιBdy x)) =
      (ε_σ * normalSODetSign hN SM cx x : ℤ) • (intEuclidLocalHomologyEquivInt d).symm 1 := by
  intro ε_σ
  let C := bordismCollar B
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary B.Slab
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp cx.open_target (cx x) (cx.map_source hx)
  have hr_sub' : Metric.ball (eSide (ιBdy x)) r ⊆ eSide.target := by rw [hSide_eq x hx, hTarget]; exact hr_sub
  change intChartLocalHomologyEquiv eSide hxBdy d (intLocalHomologyMap ↥bdy (ιBdy x) d (intCollaredBoundaryFundClass C (bordismIntOrientation B))) = _
  rw [intCollaredBoundaryFundClass_localGen_eq C (bordismIntOrientation B) eSide hxBdy hr hr_sub', LinearEquiv.apply_symm_apply]
  let pInt := collarInteriorPt C (ιBdy x)
  let t38 : Set.Ico (0 : ℝ) 1 := ⟨3 / 8, by norm_num, by norm_num⟩
  let u₀ : B.U := (bordismInteriorHomeo B pInt).1
  have hu₀_eq : u₀ = (col (x, ⟨τ₀ + σ * (3 / 8), hγI t38⟩)).1 := hCol_match x t38
  let cCol := collarChart B col cx u₀
  have hu₀_src : u₀ ∈ cCol.source := by
    refine ⟨hu₀_eq ▸ (col _).2, ?_⟩
    have heq : (⟨u₀, hu₀_eq ▸ (col _).2⟩ : Ocol) = col (x, ⟨τ₀ + σ * (3 / 8), hγI t38⟩) := Subtype.ext hu₀_eq
    rw [heq, col.symm_apply_apply]; exact hx
  have hO_u₀ : (bordismAmbientOrientation B).localGen u₀ =
      (((-1 : ℤˣ) ^ k * normalSODetSign hN SM cx x : ℤˣ) : ℤ) • intLocalChartGen cCol hu₀_src :=
    bordismAmbientOrientation_collarChart_localGen B eM heM himmM SM col hcol_E hcol_lift hcx hx ⟨τ₀ + σ * (3 / 8), hγI t38⟩ u₀ hu₀_eq
  have hCyl_push : (collarLocalTopEquiv C eSide hxBdy hr hr_sub').symm ((bordismIntOrientation B).localGen pInt) =
      (ε_σ * boundaryStdSign d * normalSODetSign hN SM cx x : ℤ) • modelCylStdGen d := by
    apply (collarLocalTopEquiv C eSide hxBdy hr hr_sub').injective
    rw [LinearEquiv.apply_symm_apply, map_zsmul]
    have hU_exc : (bordismInteriorSet B)ᶜ ⊆ interior ({u₀}ᶜ : Set B.U) := by
      rw [isOpen_compl_singleton.interior_eq]; intro w hw hEq; exact hw (Set.mem_singleton_iff.mp hEq ▸ (bordismInteriorHomeo B pInt).2)
    have hU_sub : (Subtype.val ⁻¹' ({u₀}ᶜ : Set B.U) : Set ↥(bordismInteriorSet B)) = ({bordismInteriorHomeo B pInt}ᶜ : Set _) := by
      ext w; simp [u₀, Subtype.ext_iff]
    have hH_pt : ∀ w : ↥(bdyᶜ : Set B.Slab), w ∈ ({pInt}ᶜ : Set _) ↔ bordismInteriorHomeo B w ∈ ({bordismInteriorHomeo B pInt}ᶜ : Set _) :=
      fun w => not_congr ⟨fun h => congrArg (bordismInteriorHomeo B) h, fun h => (bordismInteriorHomeo B).injective h⟩
    let eToU : IntTopRelHomology ↥(bdyᶜ : Set B.Slab) ({pInt}ᶜ : Set _) (d + 1) ≃ₗ[ℤ] IntTopRelHomology B.U ({u₀}ᶜ : Set B.U) (d + 1) :=
      (intTopRelHomologyEquivOfPairHomeomorph (bordismInteriorHomeo B) hH_pt (d + 1)).trans
        ((intTopRelHomologyEquivOfEq hU_sub.symm (d + 1)).trans
          (intTopRelHomology_excision_open (isOpen_bordismInteriorSet B) hU_exc (d + 1)))
    apply eToU.injective; rw [map_zsmul]
    have hLHS : eToU ((bordismIntOrientation B).localGen pInt) =
        ((boundaryStdSign d * normalSODetSign hN SM cx x : ℤˣ) : ℤ) • intLocalChartGen cCol hu₀_src := by
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) ↥(bordismInteriorSet B) :=
        intOpenChartedSpace (isOpen_bordismInteriorSet B)
      change eToU (((((bordismAmbientOrientation B).restrictOpen (isOpen_bordismInteriorSet B)).comapHomeo
        (bordismInteriorHomeo B)).smulUnit (((-1 : ℤˣ) ^ k) * boundaryStdSign d)).localGen pInt) = _
      rw [IntManifoldOrientation.smulUnit_localGen, map_zsmul]
      have h1 : eToU ((((bordismAmbientOrientation B).restrictOpen (isOpen_bordismInteriorSet B)).comapHomeo
          (bordismInteriorHomeo B)).localGen pInt) = (bordismAmbientOrientation B).localGen u₀ := by
        dsimp only [eToU, LinearEquiv.trans_apply]
        change intTopRelHomology_excision_open (isOpen_bordismInteriorSet B) hU_exc (d + 1)
          (intTopRelHomologyEquivOfEq hU_sub.symm (d + 1) ((intTopRelHomologyEquivOfPairHomeomorph (bordismInteriorHomeo B) hH_pt (d + 1))
            ((intTopRelHomologyEquivOfPairHomeomorph (bordismInteriorHomeo B) hH_pt (d + 1)).symm _))) = _
        rw [LinearEquiv.apply_symm_apply]
        exact ((intTopRelHomologyEquivOfEq hU_sub.symm (d + 1)).trans
          (intTopRelHomology_excision_open (isOpen_bordismInteriorSet B) hU_exc (d + 1))).apply_symm_apply _
      rw [h1, hO_u₀, smul_smul]; congr 1; simp only [Units.val_mul]
      have hsq : (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) * (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) = 1 := by
        rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ k) with h | h <;> simp [h]
      calc (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) * (boundaryStdSign d : ℤ) * ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) * (normalSODetSign hN SM cx x : ℤ))
          = ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) * (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ)) * ((boundaryStdSign d : ℤ) * (normalSODetSign hN SM cx x : ℤ)) := by ring
        _ = (boundaryStdSign d : ℤ) * (normalSODetSign hN SM cx x : ℤ) := by rw [hsq, one_mul]
    have hRHS : eToU (collarLocalTopEquiv C eSide hxBdy hr hr_sub' (modelCylStdGen d)) = (ε_σ : ℤ) • intLocalChartGen cCol hu₀_src := by
      apply (intChartLocalHomologyEquiv cCol hu₀_src (d + 1)).injective
      rw [map_zsmul, intLocalChartGen, LinearEquiv.apply_symm_apply]
      let A : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
        { toLinearEquiv :=
            { toFun := fun v => snocVec d (r • ((snocVec d).symm v).1, σ * ((snocVec d).symm v).2)
              invFun := fun v => snocVec d (r⁻¹ • ((snocVec d).symm v).1, σ⁻¹ * ((snocVec d).symm v).2)
              map_add' := fun u v => by rw [← map_add]; congr 1; exact Prod.ext (by simp [smul_add]) (by simp [mul_add])
              map_smul' := fun c v => by
                rw [RingHom.id_apply, ← map_smul]; congr 1
                exact Prod.ext (by rw [map_smul, Prod.smul_fst, smul_comm]; rfl)
                  (by rw [map_smul, Prod.smul_snd]; change σ * (c * _) = c * (σ * _); ring)
              left_inv := fun v => by simp [inv_smul_smul₀ hr.ne', inv_mul_cancel_left₀ hσ]
              right_inv := fun v => by simp [smul_inv_smul₀ hr.ne', mul_inv_cancel_left₀ hσ] }
          continuous_toFun := (snocVec d).continuous.comp (((continuous_const_smul r).comp (continuous_fst.comp (snocVec d).symm.continuous)).prodMk
            (continuous_const.mul (continuous_snd.comp (snocVec d).symm.continuous)))
          continuous_invFun := (snocVec d).continuous.comp (((continuous_const_smul r⁻¹).comp (continuous_fst.comp (snocVec d).symm.continuous)).prodMk
            (continuous_const.mul (continuous_snd.comp (snocVec d).symm.continuous))) }
      have hA_act : intTopRelHomologyMap (A := puncturedEuclid (d + 1)) (B := puncturedEuclid (d + 1)) ⟨A, A.continuous⟩
          (fun _ h h0 => h (A.injective (h0.trans (map_zero A).symm))) (d + 1) ((intEuclidLocalHomologyEquivInt (d + 1)).symm 1) =
          (ε_σ : ℤ) • (intEuclidLocalHomologyEquivInt (d + 1)).symm 1 := by
        let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal (Fin.snoc (fun _ : Fin d => r) σ)
        have hMdet : M.det = r ^ d * σ := by rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
        have hMne : M.det ≠ 0 := by rw [hMdet]; exact mul_ne_zero (pow_ne_zero d hr.ne') hσ
        have hsignM : intMatSign M = (ε_σ : ℤ) := by
          unfold intMatSign; rw [hMdet]; dsimp only [ε_σ]
          by_cases hσp : 0 < σ
          · rw [if_pos (mul_pos (pow_pos hr d) hσp), if_pos hσp]; rfl
          · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg (pow_pos hr d) (lt_of_le_of_ne (not_lt.mp hσp) hσ)).le), if_neg hσp]; rfl
        have hconj : ∀ v : Fin (d + 1) → ℝ, A (finEuclidPairHomeo (d + 1) v) = finEuclidPairHomeo (d + 1) (matMulVecCont M v) := fun v => by
          have hsym : (snocVec d).symm (finEuclidPairHomeo (d + 1) v) = (WithLp.toLp 2 (fun a : Fin d => v a.castSucc), v (Fin.last d)) := by
            apply (snocVec d).injective; rw [(snocVec d).apply_symm_apply]; ext j
            exact Fin.lastCases (by change v (Fin.last d) = _; rw [snocVec_last]) (fun a => by change v a.castSucc = _; rw [snocVec_castSucc]) j
          ext j; change snocVec d (r • ((snocVec d).symm (finEuclidPairHomeo (d + 1) v)).1, σ * ((snocVec d).symm (finEuclidPairHomeo (d + 1) v)).2) j = (M.mulVec v) j
          rw [hsym]; refine Fin.lastCases ?_ (fun a => ?_) j
          · rw [snocVec_last, Matrix.mulVec_diagonal, Fin.snoc_last]
          · rw [snocVec_castSucc, Matrix.mulVec_diagonal, Fin.snoc_castSucc]; rfl
        apply (intEuclidLocalHomologyEquivInt (d + 1)).injective
        rw [map_zsmul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, ← hsignM]
        have heq1 : ((intEuclidLocalHomologyEquivInt (d + 1)).symm 1) =
            intTopRelHomologyEquivOfPairHomeomorph (finEuclidPairHomeo (d + 1)) (finEuclidPairHomeo_nz (d + 1)) (d + 1) (intEuclidLocalGen (d + 1)) := by
          apply (intEuclidLocalHomologyEquivInt (d + 1)).injective; rw [LinearEquiv.apply_symm_apply]; symm
          change intFinLocalHomologyEquivInt (d + 1) ((intTopRelHomologyEquivOfPairHomeomorph (finEuclidPairHomeo (d + 1)) (finEuclidPairHomeo_nz (d + 1)) (d + 1)).symm
            (intTopRelHomologyEquivOfPairHomeomorph (finEuclidPairHomeo (d + 1)) (finEuclidPairHomeo_nz (d + 1)) (d + 1) (intEuclidLocalGen (d + 1)))) = 1
          rw [LinearEquiv.symm_apply_apply]; exact intRelKronecker_intStdThomClass_localGen (d + 1)
        have h1 : (intTopRelHomologyEquivOfPairHomeomorph (finEuclidPairHomeo (d + 1)) (finEuclidPairHomeo_nz (d + 1)) (d + 1)).symm
            (intTopRelHomologyMap (A := puncturedEuclid (d + 1)) (B := puncturedEuclid (d + 1)) ⟨A, A.continuous⟩
              (fun _ h h0 => h (A.injective (h0.trans (map_zero A).symm))) (d + 1) ((intEuclidLocalHomologyEquivInt (d + 1)).symm 1)) =
            intTopRelHomologyMap (matMulVecCont M) (matMulVec_mapsTo_finNonzero hMne) (d + 1) (intEuclidLocalGen (d + 1)) := by
          apply (intTopRelHomologyEquivOfPairHomeomorph (finEuclidPairHomeo (d + 1)) (finEuclidPairHomeo_nz (d + 1)) (d + 1)).injective
          rw [LinearEquiv.apply_symm_apply, heq1]
          let φE : C(Fin (d + 1) → ℝ, EuclideanSpace ℝ (Fin (d + 1))) := ⟨finEuclidPairHomeo (d + 1), (finEuclidPairHomeo (d + 1)).continuous⟩
          exact (intTopRelHomologyMap_comp_apply (hf := fun v hv => (finEuclidPairHomeo_nz (d + 1) v).mp hv)
              (h := φE.comp (matMulVecCont M))
              (hh := fun v hv => (finEuclidPairHomeo_nz (d + 1) _).mp (matMulVec_mapsTo_finNonzero hMne hv)) hconj (d + 1) _).trans
            (intTopRelHomologyMap_comp_apply (hg := fun v hv => (finEuclidPairHomeo_nz (d + 1) v).mp hv)
              (h := φE.comp (matMulVecCont M))
              (hh := fun v hv => (finEuclidPairHomeo_nz (d + 1) _).mp (matMulVec_mapsTo_finNonzero hMne hv)) (fun _ => rfl) (d + 1) _).symm
        change intRelKronecker (topSSet (Fin (d + 1) → ℝ)) _ (d + 1) (intStdThomClass (d + 1))
          ((intTopRelHomologyEquivOfPairHomeomorph (finEuclidPairHomeo (d + 1)) (finEuclidPairHomeo_nz (d + 1)) (d + 1)).symm _) = _
        rw [h1]
        have hnat : intRelKronecker (topSSet (Fin (d + 1) → ℝ)) _ (d + 1) (intStdThomClass (d + 1))
            (intTopRelHomologyMap (matMulVecCont M) (matMulVec_mapsTo_finNonzero hMne) (d + 1) (intEuclidLocalGen (d + 1))) =
            intRelKronecker (topSSet (Fin (d + 1) → ℝ)) _ (d + 1)
              (intTopRelCohomologyMap (matMulVecCont M) (matMulVec_mapsTo_finNonzero hMne) (d + 1) (intStdThomClass (d + 1)))
              (intEuclidLocalGen (d + 1)) :=
          Quotient.inductionOn₂' (intStdThomClass (d + 1)) (intEuclidLocalGen (d + 1)) fun α c => intKronecker_chainMap _ _ _ _
        rw [hnat, gl_action_intStdThomClass M hMne, map_zsmul, LinearMap.smul_apply, intRelKronecker_intStdThomClass_localGen (d + 1), smul_eq_mul, mul_one]
      rw [← hA_act]
      have hUeucl : IsOpen (cylEuclU d) := (Metric.isOpen_ball.preimage continuous_euclidInit).inter (isOpen_Ioo.preimage continuous_euclidLast)
      have hExcE : (cylEuclU d)ᶜ ⊆ interior ({cylPtE d}ᶜ : Set _) := by
        rw [isOpen_compl_singleton.interior_eq]; intro v hv hEq; apply hv; rw [Set.mem_singleton_iff.mp hEq]
        exact ⟨by rw [cylPtE, euclidInit_euclidSnoc]; exact Metric.mem_ball_self zero_lt_one,
          by rw [cylPtE, euclidSnoc_last]; norm_num, by rw [cylPtE, euclidSnoc_last]; norm_num⟩
      let tr : EuclideanSpace ℝ (Fin (d + 1)) ≃ₜ EuclideanSpace ℝ (Fin (d + 1)) := Homeomorph.addRight (cylPtE d)
      have htr : ∀ v, v ∈ puncturedEuclid (d + 1) ↔ tr v ∈ ({cylPtE d}ᶜ : Set _) := fun v => by simp [puncturedEuclid, tr]
      let gEucl : IntTopRelHomology ↥(cylEuclU d) (Subtype.val ⁻¹' ({cylPtE d}ᶜ : Set _)) (d + 1) :=
        (intTopRelHomology_excision_open hUeucl hExcE (d + 1)).symm
          (intTopRelHomologyEquivOfPairHomeomorph tr htr (d + 1) ((intEuclidLocalHomologyEquivInt (d + 1)).symm 1))
      have hgEucl_exc : intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(cylEuclU d), EuclideanSpace ℝ (Fin (d + 1))))
          (A := Subtype.val ⁻¹' ({cylPtE d}ᶜ : Set _)) (B := ({cylPtE d}ᶜ : Set _)) (fun _ h => h) (d + 1) gEucl =
          intTopRelHomologyEquivOfPairHomeomorph tr htr (d + 1) ((intEuclidLocalHomologyEquivInt (d + 1)).symm 1) :=
        (intTopRelHomology_excision_open hUeucl hExcE (d + 1)).apply_symm_apply _
      have hball : ∀ v : EuclideanSpace ℝ (Fin d), v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 →
          cx x + r • v ∈ Metric.ball (cx x) r := fun v hv => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
        have hv' : ‖v‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hv
        nlinarith
      have hball' : ∀ v : EuclideanSpace ℝ (Fin d), v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 →
          eSide (ιBdy x) + r • v ∈ eSide.target := fun v hv => by rw [hSide_eq x hx, hTarget]; exact hr_sub (hball v hv)
      let fΦ : C(ModelCyl d, B.Slab) :=
        ⟨fun v => (boundaryIndexedCollar C (eSide.symm (eSide (ιBdy x) + r • v.1.1), ⟨v.1.2, v.2.2⟩) : B.Slab),
          continuous_subtype_val.comp ((boundaryIndexedCollar C).continuous.comp
            ((eSide.continuousOn_symm.comp_continuous (continuous_const.add ((continuous_const_smul r).comp
              (continuous_fst.comp continuous_subtype_val))) fun v => hball' v.1.1 v.2.1).prodMk
              ((continuous_snd.comp continuous_subtype_val).subtype_mk fun v => v.2.2)))⟩
      have hfΦ_inj : Injective fΦ := fun v₁ v₂ h => by
        have h1 := (boundaryIndexedCollar C).injective (Subtype.ext h)
        have h3 := congrArg eSide (congrArg Prod.fst h1)
        rw [eSide.right_inv (hball' v₁.1.1 v₁.2.1), eSide.right_inv (hball' v₂.1.1 v₂.2.1)] at h3
        exact Subtype.ext (Prod.ext (smul_right_injective _ hr.ne' (add_left_cancel h3)) (congrArg (fun q => q.2.1) h1))
      have hΦ_val : ∀ (p : ↥(cylTopU d)), (fΦ p.1).1 =
          (col (cx.symm (cx x + r • p.1.1.1), ⟨τ₀ + σ * p.1.1.2, hγI ⟨p.1.1.2, p.1.2.2⟩⟩)).1 := fun p => by
        change ((boundaryIndexedCollar C (eSide.symm (eSide (ιBdy x) + r • p.1.1.1), ⟨p.1.1.2, p.1.2.2⟩)).1 : B.Slab).1 = _
        rw [hSide_eq x hx, hSide_symm _ (hr_sub (hball p.1.1.1 p.1.2.1))]; exact hCol_match _ _
      have hΦ_int : ∀ (p : ↥(cylTopU d)), fΦ p.1 ∈ (bdyᶜ : Set B.Slab) := fun p => by
        have hmemI : (fΦ p.1).1 ∈ bordismInteriorSet B := by
          change 0 < B.E (fΦ p.1).1 (Fin.last (d + k)) ∧ B.E (fΦ p.1).1 (Fin.last (d + k)) < B.L
          rw [hΦ_val p, hcol_E, snocVec_last]; exact hγInt p.1.1.2 p.2 p.1.2.2.2
        exact ((bordismInteriorHomeo B).symm ⟨(fΦ p.1).1, hmemI⟩).2
      have hΦ_src : ∀ (p : ↥(cylTopU d)), (fΦ p.1).1 ∈ cCol.source := fun p => by
        rw [hΦ_val p]; refine ⟨(col _).2, ?_⟩
        have heq : (⟨(col (cx.symm (cx x + r • p.1.1.1), ⟨τ₀ + σ * p.1.1.2, hγI ⟨p.1.1.2, p.1.2.2⟩⟩)).1, (col _).2⟩ : Ocol) =
            col (cx.symm (cx x + r • p.1.1.1), ⟨τ₀ + σ * p.1.1.2, hγI ⟨p.1.1.2, p.1.2.2⟩⟩) := Subtype.ext rfl
        rw [heq, col.symm_apply_apply]; exact cx.map_target (hr_sub (hball p.1.1.1 p.1.2.1))
      let liftCol : C(↥(cylEuclU d), ↥cCol.source) :=
        ⟨fun v => ⟨(fΦ ((cylTopHomeo d).symm v).1).1, hΦ_src ((cylTopHomeo d).symm v)⟩,
          (continuous_subtype_val.comp (fΦ.continuous.comp (continuous_subtype_val.comp (cylTopHomeo d).symm.continuous))).subtype_mk _⟩
      have hLift_nz : Set.MapsTo liftCol (Subtype.val ⁻¹' ({cylPtE d}ᶜ : Set _)) (Subtype.val ⁻¹' ({u₀}ᶜ : Set B.U)) := fun v hv hEq => by
        apply hv; have hSlab : fΦ ((cylTopHomeo d).symm v).1 = pInt.1 := Subtype.ext (Set.mem_singleton_iff.mp hEq)
        have hPt : ((cylTopHomeo d).symm v).1 = modelCylPt d := hfΦ_inj (hSlab.trans (by
          change (boundaryIndexedCollar C (ιBdy x, t38) : B.Slab) = (boundaryIndexedCollar C (eSide.symm (eSide (ιBdy x) + r • 0), t38) : B.Slab)
          rw [smul_zero, add_zero, eSide.left_inv hxBdy]))
        have hV := congrArg (cylTopHomeo d) (show (cylTopHomeo d).symm v = ⟨modelCylPt d, by change (0 : ℝ) < 3 / 8; norm_num⟩ from Subtype.ext hPt)
        rw [Homeomorph.apply_symm_apply] at hV; exact Set.mem_singleton_iff.mpr (congrArg Subtype.val hV)
      have hPush_eq : eToU (collarLocalTopEquiv C eSide hxBdy hr hr_sub' (modelCylStdGen d)) =
          intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥cCol.source, B.U))
            (A := Subtype.val ⁻¹' ({u₀}ᶜ : Set B.U)) (B := ({u₀}ᶜ : Set B.U)) (fun _ h => h) (d + 1)
            (intTopRelHomologyMap liftCol hLift_nz (d + 1) gEucl) := by
        let fSlab : C(↥(cylTopU d), ↥(bdyᶜ : Set B.Slab)) :=
          ⟨fun p => ⟨fΦ p.1, hΦ_int p⟩, (fΦ.continuous.comp continuous_subtype_val).subtype_mk _⟩
        have hfSlab_nz : Set.MapsTo fSlab (Subtype.val ⁻¹' ({modelCylPt d}ᶜ : Set (ModelCyl d))) ({pInt}ᶜ : Set _) := fun p hp hEq =>
          hp (Set.mem_singleton_iff.mpr (hfΦ_inj ((congrArg Subtype.val (Set.mem_singleton_iff.mp hEq)).trans (by
            change (boundaryIndexedCollar C (ιBdy x, t38) : B.Slab) = (boundaryIndexedCollar C (eSide.symm (eSide (ιBdy x) + r • 0), t38) : B.Slab)
            rw [smul_zero, add_zero, eSide.left_inv hxBdy]))))
        have hstep1 : collarLocalTopEquiv C eSide hxBdy hr hr_sub' (modelCylStdGen d) =
            intTopRelHomologyMap fSlab hfSlab_nz (d + 1) ((intTopRelHomologyEquivOfPairHomeomorph (cylTopHomeo d) (cylTopHomeo_pt d) (d + 1)).symm gEucl) := by
          dsimp only [collarLocalTopEquiv, modelCylStdGen, LinearEquiv.trans_apply]
          have hExcInt : (bdyᶜ : Set B.Slab)ᶜ ⊆ interior ({pInt.1}ᶜ : Set B.Slab) := by
            rw [compl_compl, isOpen_compl_singleton.interior_eq]; intro w hw hEq; exact pInt.2 (Set.mem_singleton_iff.mp hEq ▸ hw)
          have hsubInt : (Subtype.val ⁻¹' ({pInt.1}ᶜ : Set B.Slab) : Set ↥(bdyᶜ : Set B.Slab)) = ({pInt}ᶜ : Set _) := by ext u; simp [Subtype.ext_iff]
          apply ((intTopRelHomologyEquivOfEq hsubInt.symm (d + 1)).trans (intTopRelHomology_excision_open C.isOpen_bdyCompl hExcInt (d + 1))).injective
          dsimp only [LinearEquiv.trans_apply]; rw [intTopRelHomologyEquivOfEq_symm_self, LinearEquiv.apply_symm_apply]
          let z := (intTopRelHomologyEquivOfPairHomeomorph (cylTopHomeo d) (cylTopHomeo_pt d) (d + 1)).symm gEucl
          have hfΦ_nz : Set.MapsTo fΦ ({modelCylPt d}ᶜ : Set (ModelCyl d)) ({pInt.1}ᶜ : Set B.Slab) := fun p hp hEq =>
            hp (Set.mem_singleton_iff.mpr (hfΦ_inj ((Set.mem_singleton_iff.mp hEq).trans (by
              change (boundaryIndexedCollar C (ιBdy x, t38) : B.Slab) = (boundaryIndexedCollar C (eSide.symm (eSide (ιBdy x) + r • 0), t38) : B.Slab)
              rw [smul_zero, add_zero, eSide.left_inv hxBdy]))))
          have haux : ∀ {V : Set B.Slab} (g : C(ModelCyl d, ↥V))
              (hg : Set.MapsTo g ({modelCylPt d}ᶜ : Set (ModelCyl d)) (Subtype.val ⁻¹' ({pInt.1}ᶜ : Set B.Slab)))
              (hV : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, B.Slab)) (Subtype.val ⁻¹' ({pInt.1}ᶜ : Set B.Slab)) ({pInt.1}ᶜ : Set B.Slab))
              (hU : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(cylTopU d), ModelCyl d)) (Subtype.val ⁻¹' ({modelCylPt d}ᶜ : Set (ModelCyl d))) ({modelCylPt d}ᶜ : Set (ModelCyl d)))
              (S : Set ↥(bdyᶜ : Set B.Slab)) (hS : S = ({pInt}ᶜ : Set _)) (hM1 : Set.MapsTo fSlab (Subtype.val ⁻¹' ({modelCylPt d}ᶜ : Set (ModelCyl d))) S)
              (hM2 : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(bdyᶜ : Set B.Slab), B.Slab)) S ({pInt.1}ᶜ : Set B.Slab))
              (z₁ : IntTopRelHomology ↥(cylTopU d) (Subtype.val ⁻¹' ({modelCylPt d}ᶜ : Set (ModelCyl d))) (d + 1)) (_ : z₁ = z) (_ : ∀ p, (g p).1 = fΦ p),
              intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, B.Slab)) hV (d + 1)
                (intTopRelHomologyMap g hg (d + 1) (intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(cylTopU d), ModelCyl d)) hU (d + 1) z₁)) =
              intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hM2 (d + 1)
                (intTopRelHomologyEquivOfEq hS.symm (d + 1) (intTopRelHomologyMap fSlab (fun p hp => hS ▸ hM1 hp) (d + 1) z)) := by
            rintro V g hg hV hU _ rfl hM1 hM2 _ rfl hg_val; simp only [intTopRelHomologyEquivOfEq, LinearEquiv.refl_apply]
            let jW : C(↥(cylTopU d), B.Slab) := fΦ.comp ⟨Subtype.val, continuous_subtype_val⟩
            have hjW : Set.MapsTo jW (Subtype.val ⁻¹' ({modelCylPt d}ᶜ : Set (ModelCyl d))) ({pInt.1}ᶜ : Set B.Slab) := fun p hp => hM2 (hM1 hp)
            rw [intTopRelHomologyMap_comp_apply (h := fΦ) (hh := hfΦ_nz) hg_val (d + 1)]
            exact (intTopRelHomologyMap_comp_apply (h := jW) (hh := hjW) (fun _ => rfl) (d + 1) z).trans (intTopRelHomologyMap_comp_apply (h := jW) (hh := hjW) (fun _ => rfl) (d + 1) z).symm
          exact haux _ (fun p hp => hfΦ_nz hp) (fun _ h => h) (fun _ h => h) (Subtype.val ⁻¹' ({pInt.1}ᶜ : Set B.Slab))
            hsubInt (fun p hp => hsubInt.symm ▸ hfSlab_nz hp) (fun _ h => h) _ rfl (fun _ => rfl)
        rw [hstep1]
        have haux2 : ∀ (S : Set ↥(bordismInteriorSet B)) (hS : S = ({bordismInteriorHomeo B pInt}ᶜ : Set _))
            (hM : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(bordismInteriorSet B), B.U)) S ({u₀}ᶜ : Set B.U)),
            intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hM (d + 1) (intTopRelHomologyEquivOfEq hS.symm (d + 1)
              (intTopRelHomologyEquivOfPairHomeomorph (bordismInteriorHomeo B) hH_pt (d + 1)
                (intTopRelHomologyMap fSlab hfSlab_nz (d + 1) ((intTopRelHomologyEquivOfPairHomeomorph (cylTopHomeo d) (cylTopHomeo_pt d) (d + 1)).symm gEucl)))) =
            intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥cCol.source, B.U)) (fun _ h => h) (d + 1) (intTopRelHomologyMap liftCol hLift_nz (d + 1) gEucl) := by
          rintro _ rfl hM; simp only [intTopRelHomologyEquivOfEq, LinearEquiv.refl_apply]
          let jU : C(↥(cylEuclU d), B.U) := ⟨fun v => (liftCol v).1, continuous_subtype_val.comp liftCol.continuous⟩
          have hjU : Set.MapsTo jU (Subtype.val ⁻¹' ({cylPtE d}ᶜ : Set _)) ({u₀}ᶜ : Set B.U) := fun v hv => hLift_nz hv
          have h1 := intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' ({modelCylPt d}ᶜ : Set (ModelCyl d))) (B := ({pInt}ᶜ : Set _))
            (C := ({bordismInteriorHomeo B pInt}ᶜ : Set _)) (f := fSlab) (g := ⟨bordismInteriorHomeo B, (bordismInteriorHomeo B).continuous⟩)
            (h := (⟨bordismInteriorHomeo B, (bordismInteriorHomeo B).continuous⟩ : C(_, _)).comp fSlab)
            (hf := hfSlab_nz) (hg := fun p hp => (hH_pt p).mp hp) (hh := fun p hp => (hH_pt (fSlab p)).mp (hfSlab_nz hp)) (fun _ => rfl) (d + 1)
            ((intTopRelHomologyEquivOfPairHomeomorph (cylTopHomeo d) (cylTopHomeo_pt d) (d + 1)).symm gEucl)
          have h2 := intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' ({modelCylPt d}ᶜ : Set (ModelCyl d)))
            (B := ({bordismInteriorHomeo B pInt}ᶜ : Set _)) (C := ({u₀}ᶜ : Set B.U))
            (f := (⟨bordismInteriorHomeo B, (bordismInteriorHomeo B).continuous⟩ : C(_, _)).comp fSlab) (g := ⟨Subtype.val, continuous_subtype_val⟩)
            (h := ⟨fun p : ↥(cylTopU d) => (fΦ p.1).1, continuous_subtype_val.comp (fΦ.continuous.comp continuous_subtype_val)⟩)
            (hf := fun p hp => (hH_pt (fSlab p)).mp (hfSlab_nz hp)) (hg := hM) (hh := fun p hp => hM ((hH_pt (fSlab p)).mp (hfSlab_nz hp))) (fun _ => rfl) (d + 1)
            ((intTopRelHomologyEquivOfPairHomeomorph (cylTopHomeo d) (cylTopHomeo_pt d) (d + 1)).symm gEucl)
          change intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hM (d + 1)
            (intTopRelHomologyMap ⟨bordismInteriorHomeo B, (bordismInteriorHomeo B).continuous⟩ (fun p hp => (hH_pt p).mp hp) (d + 1)
              (intTopRelHomologyMap fSlab hfSlab_nz (d + 1) ((intTopRelHomologyEquivOfPairHomeomorph (cylTopHomeo d) (cylTopHomeo_pt d) (d + 1)).symm gEucl))) = _
          rw [h1, h2]
          exact (intTopRelHomologyMap_comp_apply (hf := fun v hv => (cylTopHomeo_pt d _).mpr (by simpa using hv)) (h := jU) (hh := hjU) (fun _ => rfl) (d + 1) gEucl).trans
            (intTopRelHomologyMap_comp_apply (h := jU) (hh := hjU) (fun _ => rfl) (d + 1) gEucl).symm
        exact haux2 (Subtype.val ⁻¹' ({u₀}ᶜ : Set B.U)) hU_sub (fun _ h => h)
      rw [hPush_eq, intChartLocalHomologyEquiv_excision]
      let fA : C(EuclideanSpace ℝ (Fin (d + 1)), EuclideanSpace ℝ (Fin (d + 1))) :=
        ⟨fun v => A (v - cylPtE d), A.continuous.comp (continuous_id.sub continuous_const)⟩
      have hfA : Set.MapsTo fA ({cylPtE d}ᶜ : Set _) (puncturedEuclid (d + 1)) := fun v hv h0 =>
        hv (Set.mem_singleton_iff.mpr (sub_eq_zero.mp (A.injective (h0.trans (map_zero A).symm))))
      have hfn_eq : ∀ v : ↥(cylEuclU d), cCol (liftCol v).1 - cCol u₀ = fA v.1 := fun v => by
        let p := (cylTopHomeo d).symm v
        have hv_eq : v.1 = snocVec d (p.1.1.1, p.1.1.2) := (congrArg Subtype.val ((cylTopHomeo d).apply_symm_apply v)).symm
        have hcol_v : cCol (liftCol v).1 = snocVec d (cx x + r • p.1.1.1, τ₀ + σ * p.1.1.2) := by
          change (if hu : (liftCol v).1 ∈ Ocol then _ else _) = _; rw [dif_pos (liftCol v).2.1]
          have heq : (⟨(liftCol v).1, (liftCol v).2.1⟩ : Ocol) = col (cx.symm (cx x + r • p.1.1.1), ⟨τ₀ + σ * p.1.1.2, hγI ⟨p.1.1.2, p.1.2.2⟩⟩) :=
            Subtype.ext (hΦ_val p)
          rw [heq, col.symm_apply_apply, cx.right_inv (hr_sub (hball p.1.1.1 p.1.2.1))]
        have hcol_u₀ : cCol u₀ = snocVec d (cx x, τ₀ + σ * (3 / 8)) := by
          have heq : (⟨u₀, hu₀_src.1⟩ : Ocol) = col (x, ⟨τ₀ + σ * (3 / 8), hγI t38⟩) := Subtype.ext hu₀_eq
          change (if hu : u₀ ∈ Ocol then _ else _) = _; rw [dif_pos hu₀_src.1, heq, col.symm_apply_apply]
        have hpt_eq : cylPtE d = snocVec d (0, 3 / 8) := rfl
        rw [hcol_v, hcol_u₀, hv_eq, ← map_sub]
        change snocVec d _ = snocVec d (r • ((snocVec d).symm (snocVec d (p.1.1.1, p.1.1.2) - snocVec d (0, 3 / 8))).1,
          σ * ((snocVec d).symm (snocVec d (p.1.1.1, p.1.1.2) - snocVec d (0, 3 / 8))).2)
        rw [← map_sub, (snocVec d).symm_apply_apply]; congr 1; refine Prod.ext (by simp) (by simp; ring)
      have hcomp1 := intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' ({cylPtE d}ᶜ : Set _))
        (B := Subtype.val ⁻¹' ({u₀}ᶜ : Set B.U)) (C := puncturedEuclid (d + 1)) (f := liftCol)
        (g := ⟨fun u : ↥cCol.source => cCol u.1 - cCol u₀, (cCol.continuousOn.comp_continuous continuous_subtype_val fun u => u.2).sub continuous_const⟩)
        (h := fA.comp ⟨Subtype.val, continuous_subtype_val⟩) (hf := hLift_nz)
        (hg := fun u hu h0 => hu (Set.mem_singleton_iff.mpr (cCol.injOn u.2 hu₀_src (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0)))))
        (hh := fun v hv => hfA hv) hfn_eq (d + 1) gEucl
      have hcomp2 := intTopRelHomologyMap_comp_apply (f := ⟨Subtype.val, continuous_subtype_val⟩) (g := fA)
        (h := fA.comp ⟨Subtype.val, continuous_subtype_val⟩) (hf := fun _ h => h) (hg := hfA) (hh := fun v hv => hfA hv) (fun _ => rfl) (d + 1) gEucl
      rw [hcomp1, ← hcomp2, hgEucl_exc]
      exact intTopRelHomologyMap_comp_apply (f := ⟨tr, tr.continuous⟩) (g := fA) (h := ⟨A, A.continuous⟩)
        (hf := fun v hv => (htr v).mp hv) (hg := hfA) (hh := fun _ h h0 => h (A.injective (h0.trans (map_zero A).symm)))
        (fun v => by change A (v + cylPtE d - cylPtE d) = A v; rw [add_sub_cancel_right]) (d + 1) _
    rw [hLHS, hRHS, smul_smul]; congr 1
    have hsq : (ε_σ : ℤ) * (ε_σ : ℤ) = 1 := by rcases Int.units_eq_one_or ε_σ with h | h <;> simp [h]
    simp only [Units.val_mul]
    calc (boundaryStdSign d : ℤ) * (normalSODetSign hN SM cx x : ℤ)
        = ((ε_σ : ℤ) * (ε_σ : ℤ)) * ((boundaryStdSign d : ℤ) * (normalSODetSign hN SM cx x : ℤ)) := by rw [hsq, one_mul]
      _ = (ε_σ : ℤ) * (boundaryStdSign d : ℤ) * (normalSODetSign hN SM cx x : ℤ) * (ε_σ : ℤ) := by ring
  rw [hCyl_push, map_zsmul, modelCylBoundaryEquiv_stdGen, smul_smul]; congr 1
  have hsq : (boundaryStdSign d : ℤ) * (boundaryStdSign d : ℤ) = 1 := by
    rcases Int.units_eq_one_or (boundaryStdSign d) with h | h <;> simp [h]
  calc (ε_σ : ℤ) * (boundaryStdSign d : ℤ) * (normalSODetSign hN SM cx x : ℤ) * (boundaryStdSign d : ℤ)
      = ((boundaryStdSign d : ℤ) * (boundaryStdSign d : ℤ)) * ((ε_σ : ℤ) * (normalSODetSign hN SM cx x : ℤ)) := by ring
    _ = (ε_σ : ℤ) * (normalSODetSign hN SM cx x : ℤ) := by rw [hsq, one_mul]

private lemma intChartLocalHomologyEquiv_emb {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁]
    [TopologicalSpace M₂] [T2Space M₂] (ι : C(M₁, M₂)) (hι : Injective ι)
    {x : M₁} (cx : OpenPartialHomeomorph M₁ (EuclideanSpace ℝ (Fin d)))
    (e₁ : OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin d)))
    (hx : x ∈ cx.source) (hz₁ : ι x ∈ e₁.source)
    (hsrc : ∀ u ∈ cx.source, ι u ∈ e₁.source) (heq : ∀ u ∈ cx.source, e₁ (ι u) = cx u)
    (g : IntTopRelHomology M₁ ({x}ᶜ : Set M₁) d) :
    intChartLocalHomologyEquiv e₁ hz₁ d
      (intTopRelHomologyMap (A := ({x}ᶜ : Set M₁)) (B := ({ι x}ᶜ : Set M₂)) ι
        (fun _ h hEq => h (Set.mem_singleton_iff.mpr (hι (Set.mem_singleton_iff.mp hEq)))) d g) =
      intChartLocalHomologyEquiv cx hx d g := by
  have hExc : (cx.source)ᶜ ⊆ interior ({x}ᶜ : Set M₁) := by
    rw [isOpen_compl_singleton.interior_eq]; intro w hw hEq; exact hw (Set.mem_singleton_iff.mp hEq ▸ hx)
  let w := (intTopRelHomology_excision_open cx.open_source hExc d).symm g
  have hw : intTopRelHomologyMap (A := Subtype.val ⁻¹' ({x}ᶜ : Set M₁)) (B := ({x}ᶜ : Set M₁))
      ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) d w = g :=
    (intTopRelHomology_excision_open cx.open_source hExc d).apply_symm_apply g
  let ιS : C(↥cx.source, ↥e₁.source) := ⟨fun u => ⟨ι u.1, hsrc u.1 u.2⟩, (ι.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hιS : Set.MapsTo ιS (Subtype.val ⁻¹' ({x}ᶜ : Set M₁)) (Subtype.val ⁻¹' ({ι x}ᶜ : Set M₂)) :=
    fun _ hu hEq => hu (Set.mem_singleton_iff.mpr (hι (Set.mem_singleton_iff.mp hEq)))
  have hfac : intTopRelHomologyMap (A := ({x}ᶜ : Set M₁)) (B := ({ι x}ᶜ : Set M₂)) ι
      (fun _ hu hEq => hu (Set.mem_singleton_iff.mpr (hι (Set.mem_singleton_iff.mp hEq)))) d g =
      intTopRelHomologyMap (A := Subtype.val ⁻¹' ({ι x}ᶜ : Set M₂)) (B := ({ι x}ᶜ : Set M₂))
        ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) d (intTopRelHomologyMap ιS hιS d w) := by
    rw [← hw]
    exact (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' ({x}ᶜ : Set M₁)) (B := ({x}ᶜ : Set M₁)) (C := ({ι x}ᶜ : Set M₂))
        (f := ⟨Subtype.val, continuous_subtype_val⟩) (g := ι) (h := ι.comp ⟨Subtype.val, continuous_subtype_val⟩)
        (hf := fun _ h => h) (hg := fun _ hu hEq => hu (Set.mem_singleton_iff.mpr (hι (Set.mem_singleton_iff.mp hEq))))
        (hh := fun _ hu => hιS hu) (fun _ => rfl) d w).trans
      (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' ({x}ᶜ : Set M₁)) (B := Subtype.val ⁻¹' ({ι x}ᶜ : Set M₂)) (C := ({ι x}ᶜ : Set M₂))
        (f := ιS) (g := ⟨Subtype.val, continuous_subtype_val⟩) (h := ι.comp ⟨Subtype.val, continuous_subtype_val⟩)
        (hf := hιS) (hg := fun _ h => h) (hh := fun _ hu => hιS hu) (fun _ => rfl) d w).symm
  rw [hfac, ← hw, intChartLocalHomologyEquiv_excision, intChartLocalHomologyEquiv_excision]
  exact intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' ({x}ᶜ : Set M₁))
    (B := Subtype.val ⁻¹' ({ι x}ᶜ : Set M₂)) (C := puncturedEuclid d) (f := ιS)
    (g := ⟨fun u : ↥e₁.source => e₁ u.1 - e₁ (ι x), (e₁.continuousOn.comp_continuous continuous_subtype_val fun u => u.2).sub continuous_const⟩)
    (h := ⟨fun u : ↥cx.source => cx u.1 - cx x, (cx.continuousOn.comp_continuous continuous_subtype_val fun u => u.2).sub continuous_const⟩)
    (hf := hιS) (hg := fun u hu h0 => hu (Set.mem_singleton_iff.mpr (e₁.injOn u.2 hz₁ (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0)))))
    (hh := fun u hu h0 => hu (Set.mem_singleton_iff.mpr (cx.injOn u.2 hx (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0)))))
    (fun u => by change e₁ (ι u.1) - e₁ (ι x) = cx u.1 - cx x; rw [heq u.1 u.2, heq x hx]) d w

private lemma intChartLocalHomologyEquiv_comapHomeo {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁]
    [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂] (φ : M₁ ≃ₜ M₂) (O : IntManifoldOrientation d M₂) (z : M₁) :
    let e₁ := chartAt (EuclideanSpace ℝ (Fin d)) z; let e₂ := φ.symm.toOpenPartialHomeomorph.trans e₁
    have hz₁ : z ∈ e₁.source := mem_chart_source _ z
    have hz₂ : φ z ∈ e₂.source := ⟨Set.mem_univ _, by simpa using hz₁⟩
    intChartLocalHomologyEquiv e₁ hz₁ d ((O.comapHomeo φ).localGen z) = intChartLocalHomologyEquiv e₂ hz₂ d (O.localGen (φ z)) := by
  intro e₁ e₂ hz₁ hz₂
  have h := (intChartLocalHomologyEquiv_emb ⟨φ, φ.continuous⟩ φ.injective e₁ e₂ hz₁ hz₂
    (fun u hu => ⟨Set.mem_univ _, by simp [hu]⟩) (fun u _ => by simp [e₂]) ((O.comapHomeo φ).localGen z)).symm
  refine h.trans (congrArg (intChartLocalHomologyEquiv e₂ hz₂ d) ?_)
  exact (intTopRelHomologyEquivOfPairHomeomorph φ (A := ({z}ᶜ : Set M₁)) (B := ({φ z}ᶜ : Set M₂))
    (fun w => not_congr ⟨fun h => congrArg φ h, fun h => φ.injective h⟩) d).apply_symm_apply _

/-- **Oriented `ThetaBordism.Slab` Boundary Theorem:** pulling back the induced collared boundary
orientation on `∂(B.Slab)` along `bordismBdyHomeo B : s.M ⊕ t.M ≃ₜ ∂(B.Slab)` yields
`O_s ⊕ O_t.reverse`. -/
theorem thetaBordism_oriented_collar (B : ThetaBordism hN1 s t) :
    (intCollaredBoundaryOrientation (bordismCollar B) (bordismIntOrientation B)).comapHomeo (bordismBdyHomeo B) =
      (thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse := by
  let C := bordismCollar B
  let φ := bordismBdyHomeo B
  have hgen : ((intCollaredBoundaryOrientation C (bordismIntOrientation B)).comapHomeo φ).localGen =
      ((thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse).localGen := by
    funext z; cases z with
    | inl x =>
      let cx := chartAt (EuclideanSpace ℝ (Fin d)) x; let e₁ := chartAt (EuclideanSpace ℝ (Fin d)) (Sum.inl x : s.M ⊕ t.M)
      have hc : e₁ = cx.lift_openEmbedding Topology.IsOpenEmbedding.inl := by
        change (ChartedSpace.sum (H := EuclideanSpace ℝ (Fin d)) (M := s.M) (M' := t.M)).chartAt (Sum.inl x) = _
        unfold ChartedSpace.sum; rw [dif_pos (⟨0⟩ : Nonempty (EuclideanSpace ℝ (Fin d)))]; rfl
      have he₁_inl : ∀ y : s.M, e₁ (Sum.inl y) = cx y := fun y => by simp [hc]; exact Sum.inl_injective.extend_apply _ _ y
      let eL := φ.symm.toOpenPartialHomeomorph.trans e₁
      have hx : x ∈ cx.source := mem_chart_source _ x; have hz₁ : (Sum.inl x : s.M ⊕ t.M) ∈ e₁.source := mem_chart_source _ _
      have hxL : φ (.inl x) ∈ eL.source := ⟨Set.mem_univ _, by simpa using hz₁⟩
      apply (intChartLocalHomologyEquiv e₁ hz₁ d).injective; rw [intChartLocalHomologyEquiv_comapHomeo φ _ (.inl x)]
      have hColL : ∀ (y : s.M) (r : Set.Ico (0 : ℝ) 1), ((boundaryIndexedCollar C (φ (.inl y), r)).1 : B.Slab).1 =
          (B.leftCollar (y, ⟨0 + B.δ * r.1, by nlinarith [B.δ_pos, r.2.1, r.2.2], by nlinarith [B.δ_pos, r.2.1, r.2.2]⟩)).1 := fun y r => by
        have hsym : C.collarHomeo.symm ⟨(φ (.inl y)).1, C.bdy_subset_collar (φ (.inl y)).2⟩ = (Sum.inl y, ⟨0, le_rfl, zero_lt_one⟩) := by
          rw [show (⟨(φ (.inl y)).1, C.bdy_subset_collar (φ (.inl y)).2⟩ : C.collarSet) = C.collarHomeo (Sum.inl y, ⟨0, le_rfl, zero_lt_one⟩) from Subtype.ext rfl, C.collarHomeo.symm_apply_apply]; rfl
        have hcol_eq : (boundaryIndexedCollar C (φ (.inl y), r) : B.Slab) = (C.collarHomeo (Sum.inl y, r) : B.Slab) := by
          change (C.collarHomeo ((C.collarHomeo.symm ⟨(φ (.inl y)).1, _⟩).1, r) : B.Slab) = _; rw [hsym]; rfl
        rw [hcol_eq]; exact congrArg (fun p : s.M × (⟨Set.Ioo (-B.δ) B.δ, isOpen_Ioo⟩ : Opens ℝ) => (B.leftCollar p).1)
          (Prod.ext rfl (Subtype.ext (by change B.δ * r.1 = 0 + B.δ * r.1; ring)))
      have hLHS := collar_side_boundary_localGen B s.e s.e_smooth s.e_imm s.lift B.leftCollar B.leftCollar_E B.leftCollar_lift
        0 B.δ B.δ_pos.ne' (fun r => ⟨by nlinarith [B.δ_pos, r.2.1, r.2.2], by nlinarith [B.δ_pos, r.2.1, r.2.2]⟩)
        (fun r h0 h1 => ⟨by nlinarith [B.δ_pos], by nlinarith [B.δ_pos, B.δ_lt]⟩)
        ⟨fun y => φ (.inl y), φ.continuous.comp continuous_inl⟩ eL x cx (chart_mem_atlas _ x) hx hxL
        (by simpa [eL] using (show e₁.target = cx.target by rw [hc]; rfl)) (fun y _ => by simpa [eL] using he₁_inl y)
        (fun v _ => by change φ (e₁.symm v) = φ (.inl (cx.symm v)); rw [show e₁.symm v = Sum.inl (cx.symm v) by rw [hc]; rfl]) hColL
      simp only [B.δ_pos, ↓reduceIte, ContinuousMap.coe_mk] at hLHS
      change intChartLocalHomologyEquiv eL hxL d ((intCollaredBoundaryOrientation (bordismCollar B) (bordismIntOrientation B)).localGen (φ (.inl x))) = _
      rw [hLHS]; simp only [Units.val_one, one_mul]
      have hsum : intChartLocalHomologyEquiv cx hx d ((thetaManifoldIntOrientation s).localGen x) =
          (normalSODetSign hN s.lift cx x : ℤ) • (intEuclidLocalHomologyEquivInt d).symm 1 := by
        have h := congrArg (intChartLocalHomologyEquiv cx hx d)
          (normalSOToIntManifoldOrientation_localGen_eq_chart hN s.e s.e_smooth s.e_imm s.lift (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x)) hx)
        rwa [map_zsmul, intLocalChartGen, LinearEquiv.apply_symm_apply] at h
      exact hsum.symm.trans (intChartLocalHomologyEquiv_emb ⟨Sum.inl, continuous_inl⟩ Sum.inl_injective cx e₁ hx hz₁
        (fun u hu => by rw [hc]; exact ⟨u, hu, rfl⟩) (fun u _ => he₁_inl u) _).symm
    | inr y =>
      let cy := chartAt (EuclideanSpace ℝ (Fin d)) y; let e₁ := chartAt (EuclideanSpace ℝ (Fin d)) (Sum.inr y : s.M ⊕ t.M)
      have hc : e₁ = cy.lift_openEmbedding Topology.IsOpenEmbedding.inr := by
        change (ChartedSpace.sum (H := EuclideanSpace ℝ (Fin d)) (M := s.M) (M' := t.M)).chartAt (Sum.inr y) = _
        unfold ChartedSpace.sum; rw [dif_pos (⟨0⟩ : Nonempty (EuclideanSpace ℝ (Fin d)))]; rfl
      have he₁_inr : ∀ z : t.M, e₁ (Sum.inr z) = cy z := fun z => by simp [hc]; exact Sum.inr_injective.extend_apply _ _ z
      let eR := φ.symm.toOpenPartialHomeomorph.trans e₁
      have hy : y ∈ cy.source := mem_chart_source _ y; have hz₁ : (Sum.inr y : s.M ⊕ t.M) ∈ e₁.source := mem_chart_source _ _
      have hyR : φ (.inr y) ∈ eR.source := ⟨Set.mem_univ _, by simpa using hz₁⟩
      apply (intChartLocalHomologyEquiv e₁ hz₁ d).injective; rw [intChartLocalHomologyEquiv_comapHomeo φ _ (.inr y)]
      have hColR : ∀ (z : t.M) (r : Set.Ico (0 : ℝ) 1), ((boundaryIndexedCollar C (φ (.inr z), r)).1 : B.Slab).1 =
          (B.rightCollar (z, ⟨B.L + (-B.δ) * r.1, by nlinarith [B.δ_pos, r.2.1, r.2.2], by nlinarith [B.δ_pos, r.2.1, r.2.2]⟩)).1 := fun z r => by
        have hsym : C.collarHomeo.symm ⟨(φ (.inr z)).1, C.bdy_subset_collar (φ (.inr z)).2⟩ = (Sum.inr z, ⟨0, le_rfl, zero_lt_one⟩) := by
          rw [show (⟨(φ (.inr z)).1, C.bdy_subset_collar (φ (.inr z)).2⟩ : C.collarSet) = C.collarHomeo (Sum.inr z, ⟨0, le_rfl, zero_lt_one⟩) from Subtype.ext rfl, C.collarHomeo.symm_apply_apply]; rfl
        have hcol_eq : (boundaryIndexedCollar C (φ (.inr z), r) : B.Slab) = (C.collarHomeo (Sum.inr z, r) : B.Slab) := by
          change (C.collarHomeo ((C.collarHomeo.symm ⟨(φ (.inr z)).1, _⟩).1, r) : B.Slab) = _; rw [hsym]; rfl
        rw [hcol_eq]; exact congrArg (fun p : t.M × (⟨Set.Ioo (B.L - B.δ) (B.L + B.δ), isOpen_Ioo⟩ : Opens ℝ) => (B.rightCollar p).1)
          (Prod.ext rfl (Subtype.ext (by change B.L - B.δ * r.1 = B.L + (-B.δ) * r.1; ring)))
      have hLHS := collar_side_boundary_localGen B t.e t.e_smooth t.e_imm t.lift B.rightCollar B.rightCollar_E B.rightCollar_lift
        B.L (-B.δ) (neg_ne_zero.mpr B.δ_pos.ne')
        (fun r => ⟨by nlinarith [B.δ_pos, r.2.1, r.2.2], by nlinarith [B.δ_pos, r.2.1, r.2.2]⟩)
        (fun r h0 h1 => ⟨by nlinarith [B.δ_pos, B.δ_lt], by nlinarith [B.δ_pos]⟩)
        ⟨fun z => φ (.inr z), φ.continuous.comp continuous_inr⟩ eR y cy (chart_mem_atlas _ y) hy hyR
        (by simpa [eR] using (show e₁.target = cy.target by rw [hc]; rfl)) (fun z _ => by simpa [eR] using he₁_inr z)
        (fun v _ => by change φ (e₁.symm v) = φ (.inr (cy.symm v)); rw [show e₁.symm v = Sum.inr (cy.symm v) by rw [hc]; rfl]) hColR
      have hneg : ¬ (0 < -B.δ) := not_lt.mpr (neg_nonpos.mpr B.δ_pos.le)
      simp only [hneg, ↓reduceIte, Units.val_neg, Units.val_one, neg_mul, one_mul, ContinuousMap.coe_mk] at hLHS
      change intChartLocalHomologyEquiv eR hyR d ((intCollaredBoundaryOrientation (bordismCollar B) (bordismIntOrientation B)).localGen (φ (.inr y))) = _
      rw [hLHS]
      have hsum : intChartLocalHomologyEquiv cy hy d (-((thetaManifoldIntOrientation t).localGen y)) =
          (-(normalSODetSign hN t.lift cy y : ℤ)) • (intEuclidLocalHomologyEquivInt d).symm 1 := by
        have h := congrArg (intChartLocalHomologyEquiv cy hy d)
          (normalSOToIntManifoldOrientation_localGen_eq_chart hN t.e t.e_smooth t.e_imm t.lift (IsManifold.subset_maximalAtlas (chart_mem_atlas _ y)) hy)
        rw [map_zsmul, intLocalChartGen, LinearEquiv.apply_symm_apply] at h
        change intChartLocalHomologyEquiv cy hy d (-((normalSOToIntManifoldOrientation hN t.e t.e_smooth t.e_imm t.lift).localGen y)) = _
        rw [map_neg, h, neg_smul]; rfl
      exact hsum.symm.trans (intChartLocalHomologyEquiv_emb ⟨Sum.inr, continuous_inr⟩ Sum.inr_injective cy e₁ hy hz₁
        (fun u hu => by rw [hc]; exact ⟨u, hu, rfl⟩) (fun u _ => he₁_inr u) _).symm
  cases h1 : (intCollaredBoundaryOrientation C (bordismIntOrientation B)).comapHomeo φ
  cases h2 : (thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse
  rw [h1, h2] at hgen; simp only at hgen; subst hgen; rfl

/-- **Boundary Fundamental-Class Pushforward Equality:** for every oriented `ThetaBordism B`
between `s` and `t`, the pushforwards of `[s.M]_ℤ` and `[t.M]_ℤ` into `H_d(B.Slab; ℤ)` coincide. -/
theorem thetaBordism_boundary_pushforward_eq (B : ThetaBordism hN1 s t) :
    intTopHomologyMap ⟨(ThetaBordism.Slab.slabLeftCollar B).bdy, (ThetaBordism.Slab.slabLeftCollar B).continuous_bdy⟩ d
        (intManifoldFundamentalClass d s.M (thetaManifoldIntOrientation s)) =
      intTopHomologyMap ⟨(ThetaBordism.Slab.slabRightCollar B).bdy, (ThetaBordism.Slab.slabRightCollar B).continuous_bdy⟩ d
        (intManifoldFundamentalClass d t.M (thetaManifoldIntOrientation t)) := by
  let C := bordismCollar B
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary B.Slab
  let φ := bordismBdyHomeo B
  let O_bdy := intCollaredBoundaryOrientation C (bordismIntOrientation B)
  have hfund_sum : intManifoldFundamentalClass d (s.M ⊕ t.M)
      ((thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse) =
      intTopHomologyMap ⟨Sum.inl, continuous_inl⟩ d (intManifoldFundamentalClass d s.M (thetaManifoldIntOrientation s)) -
      intTopHomologyMap ⟨Sum.inr, continuous_inr⟩ d (intManifoldFundamentalClass d t.M (thetaManifoldIntOrientation t)) := by
    have h := congrArg (intTopHomologySumEquiv s.M t.M d).symm
      (intManifoldFundamentalClass_sum (thetaManifoldIntOrientation s) (thetaManifoldIntOrientation t).reverse)
    rw [LinearEquiv.symm_apply_apply, intManifoldFundamentalClass_reverse] at h
    change _ = intTopHomologyMap ⟨Sum.inl, continuous_inl⟩ d _ + intTopHomologyMap ⟨Sum.inr, continuous_inr⟩ d (-_) at h
    rw [map_neg, ← sub_eq_add_neg] at h; exact h
  have hpush_bdy : intTopHomologyMap ⟨φ, φ.continuous⟩ d
      (intManifoldFundamentalClass d (s.M ⊕ t.M) (O_bdy.comapHomeo φ)) =
      intCollaredBoundaryFundClass C (bordismIntOrientation B) := by
    rw [intCollaredBoundaryFundClass_eq C (bordismIntOrientation B)]
    exact intManifoldFundamentalClass_comapHomeo O_bdy φ
  rw [thetaBordism_oriented_collar B, hfund_sum, map_sub] at hpush_bdy
  have hzero : intTopHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ d
      (intCollaredBoundaryFundClass C (bordismIntOrientation B)) = 0 := by
    have hcomp : ∀ z, intHomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) d
        (intHomologyMap (subspaceSSetIso B.Slab bdy).inv d z) =
        intHomIncl (topSSet B.Slab) (subspaceSubcomplex B.Slab bdy) d z := fun z =>
      Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ d) (Subtype.ext (by
        change intChainMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) d
          (intChainMap (subspaceSSetIso B.Slab bdy).inv d c.1) = intChainMap (subspaceSubcomplex B.Slab bdy).ι d c.1
        exact Finsupp.induction_linear c.1 (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun _ _ => by
          rw [intChainMap_single, intChainMap_single, intChainMap_single]; rfl))
    change intHomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) d
      (intHomologyMap (subspaceSSetIso B.Slab bdy).inv d _) = 0
    rw [hcomp]
    exact LinearMap.mem_ker.mp ((intHomPairLES_exact_sub (topSSet B.Slab) (subspaceSubcomplex B.Slab bdy) d).symm ▸
      ⟨intCollaredFundRel C (bordismIntOrientation B), rfl⟩)
  rw [← hpush_bdy, map_sub] at hzero
  have hcomp3 : ∀ {Y₁ Y₂ Y₃ Y₄ : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Y₃] [TopologicalSpace Y₄]
      (f₁ : C(Y₁, Y₂)) (f₂ : C(Y₂, Y₃)) (f₃ : C(Y₃, Y₄)) (g : C(Y₁, Y₄)), (∀ u, f₃ (f₂ (f₁ u)) = g u) →
      ∀ z, intTopHomologyMap f₃ d (intTopHomologyMap f₂ d (intTopHomologyMap f₁ d z)) = intTopHomologyMap g d z := fun f₁ f₂ f₃ g hfg z =>
    Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ d) (Subtype.ext (by
      change intChainMap (topSSetMap f₃) d (intChainMap (topSSetMap f₂) d (intChainMap (topSSetMap f₁) d c.1)) = intChainMap (topSSetMap g) d c.1
      exact Finsupp.induction_linear c.1 (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun _ _ => by
        simp only [intChainMap_single]; congr 1; exact ((TopCat.of _).toSSetObjEquiv _).injective (by ext _; exact hfg _)))
  rw [hcomp3 ⟨Sum.inl, continuous_inl⟩ ⟨φ, φ.continuous⟩ ⟨Subtype.val, continuous_subtype_val⟩
        ⟨(ThetaBordism.Slab.slabLeftCollar B).bdy, (ThetaBordism.Slab.slabLeftCollar B).continuous_bdy⟩ (fun _ => rfl),
      hcomp3 ⟨Sum.inr, continuous_inr⟩ ⟨φ, φ.continuous⟩ ⟨Subtype.val, continuous_subtype_val⟩
        ⟨(ThetaBordism.Slab.slabRightCollar B).bdy, (ThetaBordism.Slab.slabRightCollar B).continuous_bdy⟩ (fun _ => rfl)] at hzero
  exact sub_eq_zero.mp hzero

/-- **Boundary Signature Splitting:** for an oriented `ThetaBordism B` between `4m`-manifolds `s`
and `t`, `σ(∂B.Slab, O_∂) = σ(s.M, O_s) - σ(t.M, O_t)`. -/
theorem thetaBordism_boundary_signature_eq {m : ℕ}
    {hN4 : 4 * m + k ≤ N} {hN41 : 4 * m + k + 1 ≤ N}
    {s₄ t₄ : ThetaSingularManifold (4 * m) k N hN4 (orientedStructure k N) X}
    (B : ThetaBordism hN41 s₄ t₄) :
    manifoldSignature m ↥(((𝓡 (4 * m)).prod (𝓡∂ 1)).boundary B.Slab)
      (intCollaredBoundaryOrientation (bordismCollar B) (bordismIntOrientation B)) =
      manifoldSignature m s₄.M (thetaManifoldIntOrientation s₄) -
      manifoldSignature m t₄.M (thetaManifoldIntOrientation t₄) := by
  let O_bdy := intCollaredBoundaryOrientation (bordismCollar B) (bordismIntOrientation B)
  rw [← manifoldSignature_comapHomeo O_bdy (bordismBdyHomeo B), thetaBordism_oriented_collar B,
    manifoldSignature_sum, manifoldSignature_reverse, sub_eq_add_neg]

end BordismBridge

end SymmetryPhysics.Topology.GeometricBordism
