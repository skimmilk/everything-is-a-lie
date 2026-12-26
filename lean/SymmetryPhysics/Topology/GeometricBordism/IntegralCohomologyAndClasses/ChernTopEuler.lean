/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.ChernAxioms

/-!
# Top Integral Chern Class Equals Complex Euler Class

Proves `chernClassGen_top : chernClassGen E eF r = complexEulerClassGen E eF` (and its
`EuclideanSpace` specialization `chernClass_top`) for every rank-`r` complex vector bundle
`E → B` over a compact base `B`, by lifting the Grothendieck polynomial `Q_E(t')` on `ℙ(E ⊕ ℂ)`
to a relative class modulo `V_∞ ≃ ℙ(E)`, identifying its restriction to `E ↪ ℙ(E ⊕ ℂ)` with the
integral Thom class `intThomClassGen (complexBundleOrientation E eF)` via `cpTopRelClass`, and
pulling back along the zero section `b ↦ [0, 1]`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-- Injectivity of `intRelToAbs : H^{2(n+1)}(ℂℙ^{n+1}, V_0; ℤ) → H^{2(n+1)}(ℂℙ^{n+1}; ℤ)`. -/
lemma intRelToAbs_cpOpenV0_inj (n : ℕ) :
    Function.Injective (intRelToAbs (topSSet (ComplexProjSpace (n + 2)))
      (subspaceSubcomplex (ComplexProjSpace (n + 2)) (cpOpenV0 n)) (2 * (n + 1))) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hmem : u ∈ LinearMap.ker (intRelToAbs (topSSet (ComplexProjSpace (n + 2)))
      (subspaceSubcomplex (ComplexProjSpace (n + 2)) (cpOpenV0 n)) (2 * n + 1 + 1)) := hu
  rw [intPairLES_exact_rel] at hmem
  rcases hmem with ⟨y, hy⟩
  have hsub_dom : Subsingleton (LerayHirschDom PUnit.{1} (n + 1) (2 * n + 1)) :=
    ⟨fun a b => funext fun i => by
      have := intPUnitCohomology_pos_subsingleton (2 * n + 1 - 2 * i.1.1) (by omega)
      exact Subsingleton.elim _ _⟩
  have hsub_prod : Subsingleton (IntTopCohomology (PUnit.{1} × ComplexProjSpace (n + 1)) (2 * n + 1)) :=
    (Equiv.ofBijective _ (lerayHirschProd_bijective PUnit.{1} n (2 * n + 1))).subsingleton_congr.mp hsub_dom
  have hsub_V0p : Subsingleton (IntTopCohomology (PUnit.{1} × ↥(cpOpenV0 n)) (2 * n + 1)) :=
    (Equiv.ofBijective _ (cpProdV0Incl_bijective PUnit.{1} n (2 * n + 1))).symm.subsingleton_congr.mp hsub_prod
  let f1 : C(↥(cpOpenV0 n), PUnit.{1} × ↥(cpOpenV0 n)) := ⟨fun x => (PUnit.unit, x), continuous_const.prodMk continuous_id⟩
  let f2 : C(PUnit.{1} × ↥(cpOpenV0 n), ↥(cpOpenV0 n)) := ⟨Prod.snd, continuous_snd⟩
  have hsub_V0 : Subsingleton (IntTopCohomology ↥(cpOpenV0 n) (2 * n + 1)) :=
    ⟨fun a b => by
      have ha : intTopCohomologyMap f2 (2 * n + 1) a = intTopCohomologyMap f2 (2 * n + 1) b := Subsingleton.elim _ _
      have h1 := congrArg (intTopCohomologyMap f1 (2 * n + 1)) ha
      rw [intTopCohomologyMap_comp_eq_ca (f := f1) (g := f2) (h := ContinuousMap.id _) (fun _ => rfl),
        intTopCohomologyMap_comp_eq_ca (f := f1) (g := f2) (h := ContinuousMap.id _) (fun _ => rfl)] at h1
      have hid : ∀ z : IntTopCohomology ↥(cpOpenV0 n) (2 * n + 1), intTopCohomologyMap (ContinuousMap.id _) (2 * n + 1) z = z :=
        fun z => Quotient.inductionOn' z fun _ => rfl
      rw [hid, hid] at h1; exact h1⟩
  have hy0 : y = 0 := by
    have h1 : intCohomologyMap (caSubspaceTopIso (ComplexProjSpace (n + 2)) (cpOpenV0 n)).inv (2 * n + 1) y = 0 :=
      Subsingleton.elim _ 0
    have h2 := congrArg (intCohomologyMap (caSubspaceTopIso (ComplexProjSpace (n + 2)) (cpOpenV0 n)).hom (2 * n + 1)) h1
    rw [map_zero] at h2
    have hcancel : intCohomologyMap (caSubspaceTopIso (ComplexProjSpace (n + 2)) (cpOpenV0 n)).hom (2 * n + 1)
        (intCohomologyMap (caSubspaceTopIso (ComplexProjSpace (n + 2)) (cpOpenV0 n)).inv (2 * n + 1) y) = y :=
      Quotient.inductionOn' y fun α => congrArg (intCohomologyMk _ _) (Subtype.ext (funext fun σ =>
        congrArg α.1 (congrFun (congrArg (fun φ => φ.hom)
          (congrArg (fun f => f.app _) (caSubspaceTopIso (ComplexProjSpace (n + 2)) (cpOpenV0 n)).hom_inv_id)) σ)))
    exact hcancel.symm.trans h2
  rw [← hy, hy0, map_zero]

/-- **Top Chern Class = Complex Euler Class:** `c_r(E) = complexEulerClassGen E eF`. -/
theorem chernClassGen_top {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) :
    chernClassGen E eF r = complexEulerClassGen E eF := by
  cases r with
  | zero =>
    rw [chernClassGen_zero, ← sub_eq_zero]
    refine intTopCohomology_zero_eq_zero_of_pointwise _ fun b => ?_
    rw [map_sub, intTopCohomologyMap_one]; apply sub_eq_zero.mpr; symm
    let pb : C(PUnit.{1}, B) := ⟨fun _ => b, continuous_const⟩
    let zb : C(PUnit.{1}, E b) := ⟨fun _ => 0, continuous_const⟩
    have h1 : intTopCohomologyMap pb 0 (complexEulerClassGen E eF) =
        intTopCohomologyMap zb 0 (intRelToAbs (topSSet (E b)) (subspaceSubcomplex (E b) {v | v ≠ 0}) 0
          ((complexBundleOrientation E eF).ori b)) := by
      unfold complexEulerClassGen eulerClassGen
      rw [intTopCohomologyMap_comp_eq_ca (f := pb) (g := zeroSectionMap F E) (h := (fiberIncl F E b).comp zb) (fun _ => rfl),
        ← intTopCohomologyMap_comp_eq_ca (f := zb) (g := fiberIncl F E b) (h := (fiberIncl F E b).comp zb) (fun _ => rfl),
        intRelToAbs_natural_top_ca (A := {v | v ≠ 0}) (B := nonzeroSet F E) (fiberIncl F E b) (fun _ h => h)]
      change intTopCohomologyMap zb 0 (intRelToAbs _ _ 0 (intFiberRestrict E b (intThomClassGen (complexBundleOrientation E eF)))) = _
      rw [intThomClassGen_fiber]
    rw [h1, complexBundleOrientation_ori_eq_of_triv eF (trivializationAt F E b) b (mem_baseSet_trivializationAt F E b)]
    let f0 : C(E b, Fin 0 → ℂ) := ⟨fun v => eF ((trivializationAt F E b) (Bundle.TotalSpace.mk' F b v)).2,
      eF.continuous.comp ((continuous_snd.comp_continuousOn (trivializationAt F E b).continuousOn_toFun).comp_continuous
        (FiberBundle.continuous_totalSpaceMk F E b) (fun _ => by rw [(trivializationAt F E b).mem_source]; exact mem_baseSet_trivializationAt F E b))⟩
    have hf0 : Set.MapsTo f0 {v | v ≠ 0} (complexNonzero 0) := fun v hv => by
      change eF ((trivializationAt F E b) (Bundle.TotalSpace.mk' F b v)).2 ≠ 0
      rw [← (trivializationAt F E b).linearEquivAt_apply (R := ℂ) b (mem_baseSet_trivializationAt F E b) v]
      exact eF.map_ne_zero_iff.mpr (((trivializationAt F E b).linearEquivAt ℂ b (mem_baseSet_trivializationAt F E b)).map_ne_zero_iff.mpr hv)
    change intTopCohomologyMap zb 0 (intRelToAbs (topSSet (E b)) (subspaceSubcomplex (E b) {v | v ≠ 0}) 0
      (intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := complexNonzero 0) f0 hf0 0 (intComplexStdThomClass 0))) = _
    rw [← intRelToAbs_natural_top_ca (A := {v | v ≠ 0}) (B := complexNonzero 0) f0 hf0 0,
      intTopCohomologyMap_comp_eq_ca (f := zb) (g := f0) (h := ⟨fun _ => (0 : Fin 0 → ℂ), continuous_const⟩) (fun _ => by
        change eF ((trivializationAt F E b) (Bundle.TotalSpace.mk' F b 0)).2 = 0
        rw [← (trivializationAt F E b).linearEquivAt_apply (R := ℂ) b (mem_baseSet_trivializationAt F E b) 0, map_zero, map_zero])]
    apply intPUnitCohomologyZeroEquiv.injective
    have hev : intPUnitCohomologyZeroEquiv (intTopCohomologyMap (⟨fun _ => (0 : Fin 0 → ℂ), continuous_const⟩ : C(PUnit.{1}, Fin 0 → ℂ)) 0
        (intRelToAbs (topSSet (Fin 0 → ℂ)) (subspaceSubcomplex _ (complexNonzero 0)) 0 (intComplexStdThomClass 0))) = 1 := by
      change intPUnitCohomologyZeroEquiv (intTopCohomologyMap (⟨fun _ => (0 : Fin 0 → ℝ), continuous_const⟩ : C(PUnit.{1}, Fin 0 → ℝ)) 0
        (intRelToAbs (topSSet (Fin 0 → ℝ)) (subspaceSubcomplex _ (finNonzero 0)) 0 (intStdThomClass 0))) = 1
      rfl
    exact hev
  | succ n =>
    let E' := E ×ᵇ Bundle.Trivial B ℂ
    let eF' : (F × ℂ) ≃L[ℂ] (Fin (n + 2) → ℂ) :=
      { toFun := fun p => Fin.cons p.2 (eF p.1)
        invFun := fun w => (eF.symm (Fin.tail w), w 0)
        left_inv := fun ⟨v, z⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun w => by ext i; refine Fin.cases (by simp) (fun j => by simp; rfl) i
        map_add' := fun _ _ => by ext i; refine Fin.cases (by simp) (fun j => by simp) i
        map_smul' := fun _ _ => by ext i; refine Fin.cases (by simp) (fun j => by simp) i
        continuous_toFun := continuous_pi fun i => Fin.cases continuous_snd (fun j => (continuous_apply j).comp (eF.continuous.comp continuous_fst)) i
        continuous_invFun := (eF.symm.continuous.comp (continuous_pi fun j => continuous_apply j.succ)).prodMk (continuous_apply 0) }
    let P := ComplexProjBundle (F × ℂ) E'; let π' := projBundleProj (F × ℂ) E'; let t' := projBundleClass (F := F × ℂ) E' eF'
    let Vinf : Set P := projBundleProdOpen1 F ℂ E (Bundle.Trivial B ℂ)
    let QE := chernPolyEval π' t' (n + 1) (chernClassGen E eF)
    have hid_B : ∀ {m : ℕ} (z : IntTopCohomology B m), intTopCohomologyMap (ContinuousMap.id B) m z = z :=
      fun z => Quotient.inductionOn' z fun _ => rfl
    have hQE_lift : ∃ u : IntTopRelCohomology P Vinf (2 * (n + 1)),
        intRelToAbs (topSSet P) (subspaceSubcomplex P Vinf) (2 * (n + 1)) u = QE := by
      refine projBundleProd_lift_of_inl_zero (F₁ := F) (F₂ := ℂ) E (Bundle.Trivial B ℂ) QE ?_
      let ι := projBundleMapInj (ContinuousMap.id B) (prodInl (F₁ := F) (F₂ := ℂ) E (Bundle.Trivial B ℂ))
        (fun b => LinearMap.inl ℂ (E b) ℂ) (fun _ _ _ h => congrArg Prod.fst h) (fun _ _ => rfl)
      rw [chernPolyEval_pullback π' (projBundleProj F E) (ContinuousMap.id B) ι
        (fun ℓ => Quotient.inductionOn' ℓ fun _ => rfl) t' (projBundleClass E eF)
        (projBundleClass_pullback_inj eF' eF (ContinuousMap.id B) (prodInl (F₁ := F) (F₂ := ℂ) E (Bundle.Trivial B ℂ)) _ _ (fun _ _ => rfl)) (n + 1)]
      have hid : (fun j => intTopCohomologyMap (ContinuousMap.id B) (2 * j) (chernClassGen E eF j)) = chernClassGen E eF :=
        funext fun _ => hid_B _
      rw [hid, chernClassGen_relation E eF]
    rcases hQE_lift with ⟨u, hu⟩
    let mkOne_fn : Bundle.TotalSpace F E → Bundle.TotalSpace (F × ℂ) E' :=
      fun p => Bundle.TotalSpace.mk' (F × ℂ) p.1 (p.2, (1 : ℂ))
    have hmkOne_cont : Continuous mkOne_fn :=
      continuous_to_totalSpace_vb (g := mkOne_fn) (FiberBundle.continuous_proj F E) fun p₀ => by
        let t := trivializationAt F E p₀.1
        refine ⟨t.source, t.open_source, by rw [t.mem_source]; exact mem_baseSet_trivializationAt F E p₀.1,
          fun p hp => ⟨t.mem_source.mp hp, trivial⟩,
          ((continuous_snd.comp_continuousOn t.continuousOn_toFun).prodMk (continuousOn_const (c := (1 : ℂ)))).congr fun _ _ => rfl⟩
    let mkOne : C(Bundle.TotalSpace F E, Bundle.TotalSpace (F × ℂ) E') := ⟨mkOne_fn, hmkOne_cont⟩
    let ιE : C(Bundle.TotalSpace F E, P) :=
      ⟨fun p => Quotient.mk (complexProjBundleSetoid (F × ℂ) E') ⟨mkOne p, fun h0 => one_ne_zero (congrArg Prod.snd h0)⟩,
        continuous_quotient_mk'.comp (mkOne.continuous.subtype_mk _)⟩
    have hιE_nz : Set.MapsTo ιE (nonzeroSet F E) Vinf := by
      rintro ⟨b, v⟩ hv ⟨⟨b', w₁, w₂⟩, _⟩ hq h0
      rcases Quotient.exact hq with ⟨c, hc⟩
      have hb : b' = b := (Bundle.TotalSpace.ext_iff.mp hc).1
      dsimp only at h0; subst b'
      have h1 : (c : ℂ) • w₁ = v := congrArg Prod.fst (eq_of_heq (Bundle.TotalSpace.ext_iff.mp hc).2)
      rw [h0, smul_zero] at h1; exact hv h1.symm
    let uE : IntTopRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) (2 * (n + 1)) :=
      intTopRelCohomologyMap (A := nonzeroSet F E) (B := Vinf) ιE hιE_nz (2 * (n + 1)) u
    have huE_thom : uE = intThomClassGen (complexBundleOrientation E eF) := by
      refine intThomClassGen_unique (complexBundleOrientation E eF) uE fun b => ?_
      let tb := trivializationAt F E b; have hb := mem_baseSet_trivializationAt F E b
      let ψb : (Fin (n + 2) → ℂ) ≃ₗ[ℂ] E' b :=
        { toFun := fun w => ((tb.linearEquivAt ℂ b hb).symm (eF.symm (Fin.tail w)), w 0)
          invFun := fun p => Fin.cons p.2 (eF (tb.linearEquivAt ℂ b hb p.1))
          left_inv := fun w => by
            ext i; refine Fin.cases (by simp) (fun j => ?_) i
            simp only [Fin.cons_succ]
            rw [LinearEquiv.apply_symm_apply, eF.apply_symm_apply]; rfl
          right_inv := fun ⟨v, z⟩ => Prod.ext (by
            change (tb.linearEquivAt ℂ b hb).symm (eF.symm (Fin.tail (Fin.cons z (eF (tb.linearEquivAt ℂ b hb v)) : Fin (n + 2) → ℂ))) = v
            rw [Fin.tail_cons, eF.symm_apply_apply, LinearEquiv.symm_apply_apply]) rfl
          map_add' := fun w₁ w₂ => Prod.ext (by
            change (tb.linearEquivAt ℂ b hb).symm (eF.symm (Fin.tail (w₁ + w₂))) =
              (tb.linearEquivAt ℂ b hb).symm (eF.symm (Fin.tail w₁)) + (tb.linearEquivAt ℂ b hb).symm (eF.symm (Fin.tail w₂))
            have htail : Fin.tail (w₁ + w₂) = Fin.tail w₁ + Fin.tail w₂ := rfl
            rw [htail, map_add, map_add]) rfl
          map_smul' := fun c w => Prod.ext (by
            change (tb.linearEquivAt ℂ b hb).symm (eF.symm (Fin.tail (c • w))) =
              c • (tb.linearEquivAt ℂ b hb).symm (eF.symm (Fin.tail w))
            have htail : Fin.tail (c • w) = c • Fin.tail w := rfl
            rw [htail, map_smul, map_smul]) rfl }
      let φb : C(Bundle.TotalSpace (Fin (n + 2) → ℂ) (cpTrivBundle (n + 2)), Bundle.TotalSpace (F × ℂ) E') :=
        ⟨fun x => Bundle.TotalSpace.mk' (F × ℂ) b (ψb x.2),
          (FiberBundle.continuous_totalSpaceMk (F × ℂ) E' b).comp
            (((tb.continuousLinearEquivAt ℂ b hb).symm.continuous.comp (eF.symm.continuous.comp
              (continuous_pi fun j => continuous_apply j.succ))).prodMk (continuous_apply 0) |>.comp
              (continuous_snd.comp_continuousOn (Bundle.Trivial.trivialization PUnit.{1} (Fin (n + 2) → ℂ)).continuousOn_toFun
                |>.comp_continuous continuous_id (fun _ => trivial)))⟩
      let jbB := projBundleMap ⟨fun _ => b, continuous_const⟩ φb (fun _ => ψb) (fun _ _ => rfl)
      let jb : C(ComplexProjSpace (n + 2), P) := jbB.comp ⟨cpSpaceHomeoBundle (n + 2), (cpSpaceHomeoBundle (n + 2)).continuous⟩
      have hjb_V0 : Set.MapsTo jb (cpOpenV0 n) Vinf := fun ℓ hℓ q hq h0 => by
        refine Quotient.inductionOn' ℓ (fun v hv hq => ?_) hℓ hq
        rcases q with ⟨⟨b', w₁, w₂⟩, _⟩
        rcases Quotient.exact hq with ⟨c, hc⟩
        have hbp : b' = b := (Bundle.TotalSpace.ext_iff.mp hc).1
        dsimp only at h0; subst b'
        have h1 : (c : ℂ) • w₁ = (tb.linearEquivAt ℂ b hb).symm (eF.symm (Fin.tail v.1)) :=
          congrArg Prod.fst (eq_of_heq (Bundle.TotalSpace.ext_iff.mp hc).2)
        rw [h0, smul_zero] at h1
        have htail0 : Fin.tail v.1 = 0 := eF.symm.injective ((tb.linearEquivAt ℂ b hb).symm.injective
          (h1.symm.trans (by rw [map_zero, map_zero])))
        rcases Set.mem_iUnion.mp hv with ⟨j, hj⟩
        exact hj v rfl (congrFun htail0 j)
      have hjb_t : intTopCohomologyMap jb 2 t' = cpHyperplaneClass (n + 1) := by
        rw [← intTopCohomologyMap_comp_eq_ca (f := ⟨cpSpaceHomeoBundle (n + 2), (cpSpaceHomeoBundle (n + 2)).continuous⟩) (g := jbB) (h := jb) (fun _ => rfl),
          projBundleClass_pullback eF' (ContinuousLinearEquiv.refl ℂ (Fin (n + 2) → ℂ)) ⟨fun _ => b, continuous_const⟩ φb _ (fun _ _ => rfl)]; rfl
      have hjb_u : intTopRelCohomologyMap (A := cpOpenV0 n) (B := Vinf) jb hjb_V0 (2 * (n + 1)) u = cpTopRelClass n := by
        apply intRelToAbs_cpOpenV0_inj n
        rw [← intRelToAbs_natural_top_ca (A := cpOpenV0 n) (B := Vinf) jb hjb_V0, hu, intRelToAbs_cpTopRelClass n]
        rw [chernPolyEval_pullback π' ⟨fun _ => PUnit.unit, continuous_const⟩ ⟨fun _ => b, continuous_const⟩ jb
          (fun ℓ => Quotient.inductionOn' ℓ fun _ => rfl) t' (cpHyperplaneClass (n + 1)) hjb_t (n + 1)]
        rw [chernPolyEval, Fin.sum_univ_castSucc]
        have hrest : (∑ i : Fin (n + 1), intCohomologyCast (topSSet (ComplexProjSpace (n + 2)))
            (by omega : 2 * (n + 1 - i.castSucc.1) + 2 * i.castSucc.1 = 2 * (n + 1))
            (intCup (topSSet (ComplexProjSpace (n + 2)))
              (intTopCohomologyMap ⟨fun _ => PUnit.unit, continuous_const⟩ _
                (intTopCohomologyMap ⟨fun _ => b, continuous_const⟩ (2 * (n + 1 - i.castSucc.1)) (chernClassGen E eF (n + 1 - i.castSucc.1))))
              (intCupPow2 (cpHyperplaneClass (n + 1)) i.castSucc.1))) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have := intPUnitCohomology_pos_subsingleton (2 * (n + 1 - i.castSucc.1)) (by simp only [Fin.val_castSucc]; omega)
            rw [Subsingleton.elim (intTopCohomologyMap ⟨fun _ => b, continuous_const⟩ _ _) 0, map_zero, map_zero, LinearMap.zero_apply, map_zero]
        rw [hrest, zero_add]
        have h0 : ∀ {a : ℕ} (ha : a = 0), intCohomologyCast (topSSet (ComplexProjSpace (n + 2))) (by omega : 2 * a + 2 * (n + 1) = 2 * (n + 1))
            (intCup (topSSet (ComplexProjSpace (n + 2)))
              (intTopCohomologyMap ⟨fun _ => PUnit.unit, continuous_const⟩ (2 * a) (intTopCohomologyMap ⟨fun _ => b, continuous_const⟩ (2 * a) (chernClassGen E eF a)))
              (intCupPow2 (cpHyperplaneClass (n + 1)) (n + 1))) = intCupPow2 (cpHyperplaneClass (n + 1)) (n + 1) := by
          rintro _ rfl; rw [chernClassGen_zero, intTopCohomologyMap_one, intTopCohomologyMap_one, intCup_one_left]
        exact h0 (Nat.sub_self (n + 1))
      rw [complexBundleOrientation_ori_eq_of_triv eF tb b hb]
      let g_b : C(E b, Fin (n + 1) → ℂ) := ⟨fun v => eF (tb (Bundle.TotalSpace.mk' F b v)).2,
        eF.continuous.comp ((continuous_snd.comp_continuousOn tb.continuousOn_toFun).comp_continuous
          (FiberBundle.continuous_totalSpaceMk F E b) (fun _ => by rw [tb.mem_source]; exact hb))⟩
      have hgb : Set.MapsTo g_b {v | v ≠ 0} (complexNonzero (n + 1)) := fun v hv => by
        change eF (tb (Bundle.TotalSpace.mk' F b v)).2 ≠ 0
        rw [← tb.linearEquivAt_apply (R := ℂ) b hb v]; exact eF.map_ne_zero_iff.mpr ((tb.linearEquivAt ℂ b hb).map_ne_zero_iff.mpr hv)
      have hchart_nz : Set.MapsTo (cpAffineChart n) (complexNonzero (n + 1)) (cpOpenV0 n) := fun w hw => by
        have hex : ∃ j : Fin (n + 1), w j ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
        rcases hex with ⟨j, hj⟩; refine Set.mem_iUnion.mpr ⟨j, fun v hv => ?_⟩
        rcases Quotient.exact hv with ⟨c, hc⟩; intro h0
        have h := congrFun hc j.succ; simp [h0] at h; exact hj h.symm
      rw [← cpAffineChart_cpTopRelClass n, ← hjb_u]
      refine (intTopRelCohomologyMap_comp_eq_ca (h := ιE.comp (fiberIncl F E b)) (hh := fun _ hv => hιE_nz hv) (fun _ => rfl) (2 * (n + 1)) u).trans ?_
      refine (intTopRelCohomologyMap_comp_eq_ca (f := g_b) (g := jb.comp (cpAffineChart n)) (h := ιE.comp (fiberIncl F E b))
        (hf := hgb) (hg := fun _ hw => hjb_V0 (hchart_nz hw)) (hh := fun _ hv => hιE_nz hv) (fun v => by
          refine Quotient.sound ⟨1, Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext ?_ (by
            change (1 : ℂ) • (Fin.cons (1 : ℂ) (g_b v) : Fin (n + 2) → ℂ) 0 = 1; simp)))⟩
          change (1 : ℂ) • (tb.linearEquivAt ℂ b hb).symm (eF.symm (Fin.tail (Fin.cons (1 : ℂ) (g_b v) : Fin (n + 2) → ℂ))) = v
          rw [one_smul, Fin.tail_cons]
          change (tb.linearEquivAt ℂ b hb).symm (eF.symm (eF (tb (Bundle.TotalSpace.mk' F b v)).2)) = v
          rw [eF.symm_apply_apply, ← tb.linearEquivAt_apply (R := ℂ) b hb v, LinearEquiv.symm_apply_apply]) (2 * (n + 1)) u).symm.trans ?_
      exact congrArg (intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := complexNonzero (n + 1)) g_b hgb (2 * (n + 1)))
        (intTopRelCohomologyMap_comp_eq_ca (f := cpAffineChart n) (g := jb) (h := jb.comp (cpAffineChart n))
          (hf := hchart_nz) (hg := hjb_V0) (hh := fun _ hw => hjb_V0 (hchart_nz hw)) (fun _ => rfl) (2 * (n + 1)) u).symm
    let zP : C(B, P) := ιE.comp (zeroSectionMap F E)
    have hzP_t : intTopCohomologyMap zP 2 t' = 0 := by
      let _ := compactSpace_complexProjBundle (E := E') eF'
      let _ := instFiberBundleTautLine E' eF'
      let _ := instVectorBundleComplexTautLine E' eF'
      let _ := instVectorBundleRealTautLine E' eF'
      have hmem_z : ∀ (b : B) (w : ℂ), (((0 : E b), w) : E' (π' (zP b))) ∈ tautLineSubmodule (F × ℂ) E' (zP b) := fun b w =>
        ⟨⟨mkOne (zeroSectionMap F E b), fun h0 => one_ne_zero (congrArg Prod.snd h0)⟩, w, rfl,
          Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext (smul_zero w) (mul_one w)))⟩
      let ψz : ∀ b : B, Bundle.Trivial B ℂ b ≃ₗ[ℂ] TautLineBundle (F × ℂ) E' (zP b) := fun b =>
        { toFun := fun w => ⟨(0, w), hmem_z b w⟩
          invFun := fun v => v.1.2
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨v₁, v₂⟩, ⟨q, c, hq, hqc⟩⟩ => Subtype.ext (Prod.ext (by
            rcases q with ⟨⟨b', q₁, q₂⟩, _⟩
            rcases Quotient.exact hq with ⟨u, hu⟩
            have hqb : b' = b := (Bundle.TotalSpace.ext_iff.mp hu).1
            subst hqb
            have h1 : (u : ℂ) • q₁ = 0 := congrArg Prod.fst (eq_of_heq (Bundle.TotalSpace.ext_iff.mp hu).2)
            have hq1 : q₁ = 0 := (smul_eq_zero.mp h1).resolve_left u.ne_zero
            have h2 : c • q₁ = v₁ := congrArg Prod.fst (eq_of_heq (Bundle.TotalSpace.ext_iff.mp hqc).2)
            rw [hq1, smul_zero] at h2; exact h2) rfl)
          map_add' := fun _ _ => Subtype.ext (Prod.ext (add_zero 0).symm rfl)
          map_smul' := fun _ _ => Subtype.ext (Prod.ext (smul_zero _).symm rfl) }
      let φz_snd : Bundle.TotalSpace ℂ (Bundle.Trivial B ℂ) → Bundle.TotalSpace (F × ℂ) E' :=
        fun x => Bundle.TotalSpace.mk' (F × ℂ) x.1 (0, x.2)
      have hφz_snd : Continuous φz_snd :=
        continuous_to_totalSpace_vb (g := φz_snd) (FiberBundle.continuous_proj ℂ (Bundle.Trivial B ℂ)) fun x₀ => by
          let t := trivializationAt F E x₀.1
          refine ⟨Bundle.TotalSpace.proj ⁻¹' t.baseSet, t.open_baseSet.preimage (FiberBundle.continuous_proj ℂ _),
            mem_baseSet_trivializationAt F E x₀.1, fun x hx => ⟨hx, trivial⟩,
            ((continuousOn_const (c := (0 : F))).prodMk (continuous_snd.comp_continuousOn
              (Bundle.Trivial.trivialization B ℂ).continuousOn_toFun |>.mono (fun _ _ => trivial))).congr fun x hx =>
              Prod.ext (by change (t (Bundle.TotalSpace.mk' F x.1 0)).2 = 0; rw [← t.linearEquivAt_apply (R := ℂ) x.1 hx 0, map_zero]) rfl⟩
      let φz : C(Bundle.TotalSpace ℂ (Bundle.Trivial B ℂ), Bundle.TotalSpace ℂ (TautLineBundle (F × ℂ) E')) :=
        ⟨fun x => Bundle.TotalSpace.mk' ℂ (zP x.1) (ψz x.1 x.2),
          continuous_induced_rng.mpr ((zP.continuous.comp (FiberBundle.continuous_proj ℂ (Bundle.Trivial B ℂ))).prodMk hφz_snd)⟩
      have heul := complexEulerClassGen_pullback (E := TautLineBundle (F × ℂ) E') (E' := Bundle.Trivial B ℂ)
        (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
        zP φz ψz (fun _ _ => rfl)
      have htriv0 : complexEulerClassGen (Bundle.Trivial B ℂ) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm = 0 :=
        eulerClassGen_eq_zero_of_section _ ⟨fun b => Bundle.TotalSpace.mk' ℂ b (1 : ℂ),
          (Bundle.Trivial.trivialization B ℂ).continuousOn_invFun.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => by simp)⟩
          (fun _ => rfl) (fun _ => one_ne_zero)
      change intTopCohomologyMap zP 2 (-complexEulerClassGen (TautLineBundle (F × ℂ) E') (r := 1) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm) = 0
      rw [map_neg, heul, htriv0, neg_zero]
    have hLHS : intTopCohomologyMap zP (2 * (n + 1)) QE = chernClassGen E eF (n + 1) := by
      rw [chernPolyEval_pullback π' (ContinuousMap.id B) (ContinuousMap.id B) zP (fun _ => rfl) t' 0 hzP_t (n + 1)]
      rw [chernPolyEval, Fin.sum_univ_succ]
      have hrest : (∑ i : Fin (n + 1), intCohomologyCast (topSSet B) (by omega : 2 * (n + 1 - i.succ.1) + 2 * i.succ.1 = 2 * (n + 1))
          (intCup (topSSet B) (intTopCohomologyMap (ContinuousMap.id B) _ (intTopCohomologyMap (ContinuousMap.id B) _ (chernClassGen E eF (n + 1 - i.succ.1))))
            (intCupPow2 (0 : IntTopCohomology B 2) i.succ.1))) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hz : intCupPow2 (0 : IntTopCohomology B 2) i.succ.1 = 0 := by
            change intCohomologyCast (topSSet B) _ (intCup (topSSet B) (intCupPow2 (0 : IntTopCohomology B 2) i.1) 0) = 0
            rw [map_zero, map_zero]
          rw [hz, map_zero, map_zero]
      rw [hrest, add_zero]
      change intCohomologyCast (topSSet B) rfl (intCup (topSSet B) (intTopCohomologyMap (ContinuousMap.id B) _
        (intTopCohomologyMap (ContinuousMap.id B) _ (chernClassGen E eF (n + 1)))) (intCohomologyOne (topSSet B))) = _
      rw [hid_B, hid_B, intCup_one_right]; rfl
    have hRHS : intTopCohomologyMap zP (2 * (n + 1)) QE = complexEulerClassGen E eF := by
      rw [← hu, intRelToAbs_natural_top_ca (A := ∅) (B := Vinf) zP (fun _ h => h.elim)]
      have hstep : intTopRelCohomologyMap (A := ∅) (B := Vinf) zP (fun _ h => h.elim) (2 * (n + 1)) u =
          intTopRelCohomologyMap (A := ∅) (B := nonzeroSet F E) (zeroSectionMap F E) (fun _ h => h.elim) (2 * (n + 1)) uE :=
        (intTopRelCohomologyMap_comp_eq_ca (f := zeroSectionMap F E) (g := ιE) (h := zP)
          (hf := fun _ h => h.elim) (hg := hιE_nz) (hh := fun _ h => h.elim) (fun _ => rfl) (2 * (n + 1)) u).symm
      rw [hstep, ← intRelToAbs_natural_top_ca (A := ∅) (B := nonzeroSet F E) (zeroSectionMap F E) (fun _ h => h.elim), huE_thom]; rfl
    exact hLHS.symm.trans hRHS

/-- Top Chern class equals complex Euler class for `EuclideanSpace ℂ (Fin r)` bundles. -/
theorem chernClass_top {B : Type} [TopologicalSpace B] [CompactSpace B] {r : ℕ}
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℝ (EuclideanSpace ℂ (Fin r)) E] :
    chernClass (r := r) E r = complexEulerClass (r := r) E :=
  chernClassGen_top (F := EuclideanSpace ℂ (Fin r)) (r := r) E (EuclideanSpace.equiv (Fin r) ℂ).toContinuousLinearEquiv

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
