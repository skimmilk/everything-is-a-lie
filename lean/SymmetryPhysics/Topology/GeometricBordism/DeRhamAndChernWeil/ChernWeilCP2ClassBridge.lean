/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ChernWeilTautBundleBridge
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.FundamentalClassIntegration

/-!
# Chern–Weil ↔ Topological Characteristic Class Identifications on `ℂℙ¹` and `ℂℙ²`

Identifies the de Rham cohomology classes of the Chern–Weil forms on `ℂℙ¹` and `ℂℙ²` with
their topological integral characteristic classes under `deRhamEquivIntTensorReal`:

* `deRhamEquivIntTensorReal_cp1_fubiniStudy_c1`:
  `[firstChernFormSO2 (fubiniStudyConnection 1)]` matches `1 ⊗ c₁(TautLineBundle 1)` in
  `H²(ℂℙ¹; ℝ)`.
* `deRhamEquivIntTensorReal_cp2_firstPontryagin`:
  `[firstPontryaginCurvatureForm conn]` matches `1 ⊗ p₁(Tℂℙ²)` in `H⁴(ℂℙ²; ℝ)` for every
  `conn : SmoothOrthogonalConnection 4 (ComplexProjManifold 2)`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold FiberBundle
open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.ComplexProj
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open scoped BigOperators Classical TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism

private lemma cp_pathConnected (n : ℕ) : PathConnectedSpace (ComplexProjManifold n) := by
  have hchart_join : ∀ (i : Fin (n + 1)) {p q : ComplexProjManifold n},
      p ∈ (ComplexProj.cpAffineChart n i).source → q ∈ (ComplexProj.cpAffineChart n i).source → Joined p q := fun i p q hp hq ↦ by
    let e := ComplexProj.cpAffineChart n i
    have hcont : Continuous e.symm := continuousOn_univ.mp e.continuousOn_symm
    let γ : Path (e p) (e q) :=
      { toFun := fun t ↦ (1 - (t : ℝ)) • e p + (t : ℝ) • e q
        continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
        source' := by simp
        target' := by simp }
    exact ⟨{ toFun := fun t ↦ e.symm (γ t)
             continuous_toFun := hcont.comp γ.continuous
             source' := by simpa [γ.source] using e.left_inv hp
             target' := by simpa [γ.target] using e.left_inv hq }⟩
  refine ⟨⟨cpBasepoint n⟩, fun p q ↦ ?_⟩
  obtain ⟨i, hi⟩ := cpAffineChart_exists_mem n p
  obtain ⟨j, hj⟩ := cpAffineChart_exists_mem n q
  by_cases hij : i = j
  · subst hij; exact hchart_join i hi hj
  · let w : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 fun k ↦ if k = i ∨ k = j then (1 : ℂ) else 0
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have hi0 := congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) ↦ v i) h0; simp [w] at hi0
    let z : ComplexSphere n := ⟨(‖w‖⁻¹ : ℝ) • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]⟩
    have hzi : cpProj n z ∈ (ComplexProj.cpAffineChart n i).source := by
      change ((‖w‖⁻¹ : ℝ) : ℂ) * w i ≠ 0
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hw_ne))) (by simp [w])
    have hzj : cpProj n z ∈ (ComplexProj.cpAffineChart n j).source := by
      change ((‖w‖⁻¹ : ℝ) : ℂ) * w j ≠ 0
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hw_ne))) (by simp [w])
    exact (hchart_join i hi hzi).trans (hchart_join j hzj hj)

/-- Right-unit law for the integral cap product with `1 ∈ H⁰(S; ℤ)`. -/
lemma intCap_one_right (S : SSet.{0}) {p : ℕ} (z : IntHomology S (p + 0)) :
    intCap S z (intCohomologyOne S) = z :=
  Quotient.inductionOn' z fun z ↦ by
    change intHomologyMk S p ⟨intChainCap S z.1 (intCochainOne S), _⟩ = intHomologyMk S p z
    apply congrArg (intHomologyMk S p); apply Subtype.ext
    change intChainCap S z.1 (intCochainOne S) = z.1
    refine Finsupp.induction_linear z.1 (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2]) fun σ r ↦ ?_
    simp only [intChainCap_single, intCochainOne, one_mul]
    have hff : frontFace p 0 = 𝟙 ⦋p⦌ := by ext i; rfl
    simp [hff]

private lemma toTop_δ_zero_one :
    (SimplexCategory.toTop.{0}.map (SimplexCategory.δ (0 : Fin 2)) (ULift.up (stdSimplexZeroVertex 0))).down.1 1 = 1 := by
  change FunOnFinite.linearMap ℝ ℝ (SimplexCategory.δ (0 : Fin 2)).toOrderHom (stdSimplexZeroVertex 0).1 1 = 1
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_one]
  have h0 : (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 = 1 := rfl
  simp [h0, stdSimplexZeroVertex]

private lemma toTop_δ_one_one :
    (SimplexCategory.toTop.{0}.map (SimplexCategory.δ (1 : Fin 2)) (ULift.up (stdSimplexZeroVertex 0))).down.1 1 = 0 := by
  change FunOnFinite.linearMap ℝ ℝ (SimplexCategory.δ (1 : Fin 2)).toOrderHom (stdSimplexZeroVertex 0).1 1 = 0
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_one]
  have h0 : (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 ≠ 1 := by decide
  simp [h0]

private lemma realSingular_top_eq_of_kronecker_pathConnected
    {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [PathConnectedSpace M]
    (O : IntManifoldOrientation d M) {x y : RealSingularCohomology M d}
    (h : realKronecker (topSSet M) d x (intManifoldFundamentalClass d M O) =
         realKronecker (topSSet M) d y (intManifoldFundamentalClass d M O)) : x = y := by
  apply (realKronecker_bijective (topSSet M) d).1; apply LinearMap.ext; intro z
  obtain ⟨u, hu⟩ := (intPoincareDualityEquiv d M O 0 (Nat.zero_le d)).surjective
    (intHomologyCast (topSSet M) (Nat.sub_zero d).symm z)
  have hu_const : ∃ c : ℤ, u = c • intCohomologyOne (topSSet M) := by
    refine Quotient.inductionOn' u fun α ↦ ?_
    let x₀ : M := Classical.choice PathConnectedSpace.nonempty
    let σ₀ : (topSSet M) _⦋0⦌ := ((TopCat.of M).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ x₀)
    refine ⟨α.1 σ₀, congrArg (intCohomologyMk _ 0) (Subtype.ext (funext fun σ ↦ ?_))⟩
    let p : M := ((TopCat.of M).toSSetObjEquiv (op ⦋0⦌) σ) (stdSimplexZeroVertex 0)
    obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ p
    let τ : (topSSet M) _⦋1⦌ := ((TopCat.of M).toSSetObjEquiv (op ⦋1⦌)).symm
      ⟨fun t ↦ γ ⟨t.1 1, t.2.1 1, by have h1 := t.2.2; rw [Fin.sum_univ_two] at h1; linarith [t.2.1 0]⟩,
        γ.continuous.comp (((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).subtype_mk _)⟩
    have hδ2 : α.1 ((topSSet M).δ 0 τ) - α.1 ((topSSet M).δ 1 τ) = 0 := by
      have h0 : ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) * α.1 ((topSSet M).δ i τ) = 0 := congrFun α.2 τ
      rw [Fin.sum_univ_two] at h0
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul] at h0; linarith
    have h0v : ∀ t : ↥(stdSimplex ℝ (Fin 1)), t = stdSimplexZeroVertex 0 := fun t ↦
      Subtype.ext (funext fun i ↦ by fin_cases i; exact (Fin.sum_univ_one _).symm.trans t.2.2)
    have hd0 : (topSSet M).δ 0 τ = σ := ((TopCat.of M).toSSetObjEquiv (op ⦋0⦌)).injective (ContinuousMap.ext fun t ↦ by
      rw [h0v t]
      change γ ⟨(SimplexCategory.toTop.{0}.map (SimplexCategory.δ (0 : Fin 2)) (ULift.up (stdSimplexZeroVertex 0))).down.1 1, _⟩ = p
      exact (congrArg γ (Subtype.ext toTop_δ_zero_one)).trans γ.target)
    have hd1 : (topSSet M).δ 1 τ = σ₀ := ((TopCat.of M).toSSetObjEquiv (op ⦋0⦌)).injective (ContinuousMap.ext fun t ↦ by
      rw [h0v t]
      change γ ⟨(SimplexCategory.toTop.{0}.map (SimplexCategory.δ (1 : Fin 2)) (ULift.up (stdSimplexZeroVertex 0))).down.1 1, _⟩ = x₀
      exact (congrArg γ (Subtype.ext toTop_δ_one_one)).trans γ.source)
    rw [hd0, hd1] at hδ2
    change α.1 σ = α.1 σ₀ * 1; linarith
  obtain ⟨c, rfl⟩ := hu_const
  have hz_eq : z = c • intManifoldFundamentalClass d M O := by
    have h1 : intPoincareDualityEquiv d M O 0 (Nat.zero_le d) (c • intCohomologyOne (topSSet M)) =
        c • intHomologyCast (topSSet M) (Nat.sub_zero d).symm (intManifoldFundamentalClass d M O) := by
      rw [map_zsmul]; congr 1
      change intCap (topSSet M) (p := d) (q := 0) (intManifoldFundamentalClass d M O) (intCohomologyOne (topSSet M)) =
        intManifoldFundamentalClass d M O
      exact intCap_one_right (topSSet M) (intManifoldFundamentalClass d M O)
    have h2 : intHomologyCast (topSSet M) (Nat.sub_zero d).symm z =
        intHomologyCast (topSSet M) (Nat.sub_zero d).symm (c • intManifoldFundamentalClass d M O) := by
      rw [map_zsmul]; exact hu.symm.trans h1
    exact (intHomologyCast (topSSet M) (Nat.sub_zero d).symm).injective h2
  rw [hz_eq, map_zsmul, map_zsmul, h]

private lemma cp1_hyperplane_eval :
    intHomologyKronecker (topSSet (ComplexProjManifold 1)) 2
      (intTopCohomologyMap ⟨(complexProjSpaceHomeomorphManifold 1).symm, (complexProjSpaceHomeomorphManifold 1).symm.continuous⟩ 2 (cpHyperplaneClass 1))
      (intManifoldFundamentalClass 2 (ComplexProjManifold 1) (complexProjIntOrientation 1)) = 1 := by
  let φ := complexProjSpaceHomeomorphManifold 1
  let φInv : C(ComplexProjManifold 1, ComplexProjSpace 2) := ⟨φ.symm, φ.symm.continuous⟩
  let p₀ := cpBasepoint 1
  have hp₀ : p₀ ∈ (ComplexProj.cpAffineChart 1 0).source := by
    change (complexSphereBasepoint 1).1 0 ≠ 0; simp [complexSphereBasepoint]
  have he₀_p₀ : ComplexProj.cpAffineChart 1 0 p₀ = 0 := by
    apply (complexToRealEquiv 1).symm.injective; rw [map_zero]
    change (complexToRealEquiv 1).symm (complexToRealEquiv 1 _) = 0; rw [LinearIsometryEquiv.symm_apply_apply]
    apply PiLp.ext; intro j; fin_cases j; simp [complexSphereBasepoint]
  have hmapV0 : Set.MapsTo φInv ({p₀}ᶜ : Set (ComplexProjManifold 1)) (cpOpenV0 0) := fun x hx ↦ by
    obtain ⟨z, rfl⟩ : ∃ z, cpProj 1 z = x := Quotient.mk_surjective x
    have hz1 : z.1 1 ≠ 0 := fun h0 ↦ hx <| by
      have hz0 : ‖z.1 0‖ = 1 := by
        have hsq : ‖z.1 0‖ ^ 2 = 1 := by
          have h2 : ‖z.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere z, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, norm_zero, zero_pow two_ne_zero, add_zero] at h2; exact h2
        nlinarith [norm_nonneg (z.1 0)]
      refine cpProj_eq_iff.mpr ⟨mkCircle (z.1 0)⁻¹ (by rw [norm_inv, hz0, inv_one]), PiLp.ext fun k ↦ ?_⟩
      fin_cases k
      · change (z.1 0)⁻¹ * z.1 0 = 1; exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hz0]; exact one_ne_zero))
      · change (z.1 0)⁻¹ * z.1 1 = 0; rw [h0, mul_zero]
    refine Set.mem_iUnion.mpr ⟨(0 : Fin 1), fun v hv ↦ ?_⟩
    rcases Quotient.exact hv with ⟨c, hc⟩; intro hv0
    have h1 : (c : ℂ) * v.1 1 = z.1 1 := congrFun hc 1
    have hv1 : v.1 1 = 0 := hv0
    rw [hv1, mul_zero] at h1; exact hz1 h1.symm
  let u : IntTopRelCohomology (ComplexProjManifold 1) ({p₀}ᶜ : Set (ComplexProjManifold 1)) 2 :=
    intTopRelCohomologyMap φInv hmapV0 2 (cpTopRelClass 0)
  have hrel : intTopCohomologyMap φInv 2 (cpHyperplaneClass 1) =
      intRelToAbs (topSSet (ComplexProjManifold 1)) (subspaceSubcomplex _ ({p₀}ᶜ : Set _)) 2 u := by
    have h1 : cpHyperplaneClass 1 = intRelToAbs (topSSet (ComplexProjSpace 2)) (subspaceSubcomplex _ (cpOpenV0 0)) 2 (cpTopRelClass 0) := by
      have hr := intRelToAbs_cpTopRelClass 0
      have hp1 : intCupPow2 (cpHyperplaneClass 1) 1 = cpHyperplaneClass 1 :=
        intCup_one_left (topSSet (ComplexProjSpace 2)) (cpHyperplaneClass 1)
      exact hp1.symm.trans hr.symm
    rw [h1]; dsimp only [u]; generalize cpTopRelClass 0 = w; exact Quotient.inductionOn' w fun _ ↦ rfl
  rw [hrel]
  have hkr : intHomologyKronecker (topSSet (ComplexProjManifold 1)) 2 (intRelToAbs _ _ 2 u)
      (intManifoldFundamentalClass 2 (ComplexProjManifold 1) (complexProjIntOrientation 1)) =
      intRelKronecker (topSSet (ComplexProjManifold 1)) (subspaceSubcomplex _ ({p₀}ᶜ : Set _)) 2 u
        (intLocalHomologyMap (ComplexProjManifold 1) p₀ 2 (intManifoldFundamentalClass 2 (ComplexProjManifold 1) (complexProjIntOrientation 1))) :=
    Quotient.inductionOn₂' u (intManifoldFundamentalClass 2 (ComplexProjManifold 1) (complexProjIntOrientation 1)) fun _ _ ↦ rfl
  rw [hkr, intLocalHomologyMap_fundamentalClass, complexProjIntOrientation_localGen 1 0 hp₀]
  have he₀_symm_cont : Continuous (ComplexProj.cpAffineChart 1 0).symm := continuousOn_univ.mp (ComplexProj.cpAffineChart 1 0).continuousOn_symm
  let e₀Symm : C(EuclideanSpace ℝ (Fin 2), ComplexProjManifold 1) := ⟨(ComplexProj.cpAffineChart 1 0).symm, he₀_symm_cont⟩
  have he₀_maps : Set.MapsTo e₀Symm (puncturedEuclid 2) ({p₀}ᶜ : Set (ComplexProjManifold 1)) := fun y hy hp ↦ hy <| by
    have h1 := congrArg (ComplexProj.cpAffineChart 1 0) hp
    change ComplexProj.cpAffineChart 1 0 ((ComplexProj.cpAffineChart 1 0).symm y) = ComplexProj.cpAffineChart 1 0 p₀ at h1
    rw [(ComplexProj.cpAffineChart 1 0).right_inv (mem_univ y), he₀_p₀] at h1; exact h1
  have hgen_eq : (intChartLocalHomologyEquiv (ComplexProj.cpAffineChart 1 0) hp₀ 2).symm (intEuclidStdGen 2) =
      intTopRelHomologyMap e₀Symm he₀_maps 2 (intEuclidStdGen 2) := by
    apply (intChartLocalHomologyEquiv (ComplexProj.cpAffineChart 1 0) hp₀ 2).injective; rw [LinearEquiv.apply_symm_apply]
    let e₀ := ComplexProj.cpAffineChart 1 0
    let jS : C(↥e₀.source, ComplexProjManifold 1) := ⟨Subtype.val, continuous_subtype_val⟩
    let liftS : C(EuclideanSpace ℝ (Fin 2), ↥e₀.source) :=
      ⟨fun y ↦ ⟨e₀.symm y, e₀.map_target (mem_univ y)⟩, he₀_symm_cont.subtype_mk _⟩
    have hExc : e₀.sourceᶜ ⊆ interior ({p₀}ᶜ : Set (ComplexProjManifold 1)) := by
      rw [isOpen_compl_singleton.interior_eq]; intro y hy hEq; exact hy (Set.mem_singleton_iff.mp hEq ▸ hp₀)
    have hfac : intTopRelHomologyMap e₀Symm he₀_maps 2 (intEuclidStdGen 2) =
        intTopRelHomologyMap jS (fun _ h ↦ h) 2 (intTopRelHomologyMap liftS (fun _ hy ↦ he₀_maps hy) 2 (intEuclidStdGen 2)) :=
      (intTopRelHomologyMap_comp_apply (h := e₀Symm) (hh := he₀_maps) (fun _ ↦ rfl) 2 _).symm
    rw [hfac]
    have hexc_eq : ∀ w : IntTopRelHomology ↥e₀.source (Subtype.val ⁻¹' ({p₀}ᶜ : Set (ComplexProjManifold 1))) 2,
        intChartLocalHomologyEquiv e₀ hp₀ 2 (intTopRelHomologyMap jS (fun _ h ↦ h) 2 w) =
          intTopRelHomologyMap (A := Subtype.val ⁻¹' ({p₀}ᶜ : Set (ComplexProjManifold 1))) (B := puncturedEuclid 2)
            ⟨fun u ↦ e₀ u.1 - e₀ p₀, (e₀.continuousOn.comp_continuous continuous_subtype_val fun u ↦ u.2).sub continuous_const⟩
            (fun u hu h0 ↦ hu (Set.mem_singleton_iff.mpr (e₀.injOn u.2 hp₀ (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0))))) 2 w := fun w ↦ by
      unfold intChartLocalHomologyEquiv; dsimp only [LinearEquiv.trans_apply]
      let eExcM := intTopRelHomology_excision_open e₀.open_source hExc 2
      have h1 : eExcM.symm (intTopRelHomologyMap jS (fun _ h ↦ h) 2 w) = w := eExcM.symm_apply_apply w
      rw [h1]
      exact Quotient.inductionOn' w fun c ↦ congrArg (intRelHomologyMk _ _ 2) (Subtype.ext (by
        change intChainMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) 2 (intChainMap (topSSetMap _) 2 c.1) =
          intChainMap (topSSetMap _) 2 c.1
        exact Finsupp.induction_linear c.1 (by rw [map_zero, map_zero, map_zero])
          (fun _ _ ha hb ↦ by rw [map_add, map_add, map_add, ha, hb])
          fun _ _ ↦ by rw [intChainMap_single, intChainMap_single, intChainMap_single]; rfl))
    rw [hexc_eq]; symm
    refine (intTopRelHomologyMap_comp_apply (h := ContinuousMap.id _) (hh := fun _ h ↦ h) (fun y ↦ ?_) 2 _).trans ?_
    · change e₀ (e₀.symm y) - e₀ p₀ = y; rw [e₀.right_inv (mem_univ y), he₀_p₀, sub_zero]
    · exact Quotient.inductionOn' (intEuclidStdGen 2) fun c ↦ congrArg (intRelHomologyMk _ _ 2) (Subtype.ext (by
        change intChainMap (topSSetMap (ContinuousMap.id _)) 2 c.1 = c.1
        exact Finsupp.induction_linear c.1 (by simp) (fun _ _ h1 h2 ↦ by rw [map_add, h1, h2]) fun _ _ ↦ by rw [intChainMap_single]; rfl))
  rw [show (1 * (1 - 1) / 2 : ℕ) = 0 by norm_num, pow_zero, one_zsmul, hgen_eq]
  let finEC : C(Fin 2 → ℝ, EuclideanSpace ℝ (Fin 2)) := ⟨finEuclidPairHomeo 2, (finEuclidPairHomeo 2).continuous⟩
  have hfinE : Set.MapsTo finEC (finNonzero 2) (puncturedEuclid 2) := fun v hv ↦ (finEuclidPairHomeo_nz 2 v).mp hv
  let g : C(Fin 2 → ℝ, ComplexProjSpace 2) := φInv.comp (e₀Symm.comp finEC)
  have hg_maps : Set.MapsTo g (finNonzero 2) (cpOpenV0 0) := fun v hv ↦ hmapV0 (he₀_maps (hfinE hv))
  have hkr2 : intRelKronecker (topSSet (ComplexProjManifold 1)) (subspaceSubcomplex _ ({p₀}ᶜ : Set _)) 2 u
      (intTopRelHomologyMap e₀Symm he₀_maps 2 (intTopRelHomologyMap finEC hfinE 2 (intEuclidLocalGen 2))) =
      intRelKronecker (topSSet (Fin 2 → ℝ)) (subspaceSubcomplex _ (finNonzero 2)) 2
        (intTopRelCohomologyMap g hg_maps 2 (cpTopRelClass 0)) (intEuclidLocalGen 2) := by
    dsimp only [u]
    exact Quotient.inductionOn₂' (cpTopRelClass 0) (intEuclidLocalGen 2) fun α c ↦ by
      change intKronecker (topSSet _) 2 (intCochainMap (topSSetMap φInv) 2 α.1)
          (intChainMap (topSSetMap e₀Symm) 2 (intChainMap (topSSetMap finEC) 2 c.1)) =
        intKronecker (topSSet _) 2 (intCochainMap (topSSetMap g) 2 α.1) c.1
      rw [intKronecker_chainMap, intKronecker_chainMap]; rfl
  change intRelKronecker (topSSet (ComplexProjManifold 1)) (subspaceSubcomplex _ ({p₀}ᶜ : Set _)) 2 u
      (intTopRelHomologyMap e₀Symm he₀_maps 2 (intTopRelHomologyMap finEC hfinE 2 (intEuclidLocalGen 2))) = 1
  rw [hkr2]
  have hg_eq : ∀ v : Fin 2 → ℝ, g v = IntegralCohomology.cpAffineChart 0 ((complexHomeoReal2 1).symm v) := fun v ↦ by
    let w : Fin 1 → ℂ := (complexHomeoReal2 1).symm v
    have hcoord : (complexToRealEquiv 1).symm (finEuclidPairHomeo 2 v) = WithLp.toLp 2 w := by
      apply PiLp.ext; intro j; fin_cases j; apply Complex.ext <;> rfl
    change φ.symm (cpProj 1 (cpNormLift 1 0 ((complexToRealEquiv 1).symm (finEuclidPairHomeo 2 v)))) = _
    rw [hcoord]
    have hpos : 0 < ‖cpLiftVec 1 0 (WithLp.toLp 2 w)‖ := norm_pos_iff.mpr (cpLiftVec_ne_zero 1 0 _)
    refine Quotient.sound ⟨Units.mk0 (‖cpLiftVec 1 0 (WithLp.toLp 2 w)‖ : ℂ) (Complex.ofReal_ne_zero.mpr hpos.ne'), funext fun k ↦ ?_⟩
    change (‖cpLiftVec 1 0 _‖ : ℂ) * (((‖cpLiftVec 1 0 _‖⁻¹ : ℝ) : ℂ) * (cpLiftVec 1 0 _).ofLp k) = Fin.cons (α := fun _ ↦ ℂ) (1 : ℂ) w k
    rw [← mul_assoc, show (‖cpLiftVec 1 0 (WithLp.toLp 2 w)‖ : ℂ) * ((‖cpLiftVec 1 0 (WithLp.toLp 2 w)‖⁻¹ : ℝ) : ℂ) = 1 by
      norm_cast; exact mul_inv_cancel₀ hpos.ne', one_mul]
    refine Fin.cases (cpLiftVec_apply_self 1 0 _) (fun j ↦ cpLiftVec_apply_succAbove 1 0 _ j) k
  have hpull : intTopRelCohomologyMap g hg_maps 2 (cpTopRelClass 0) = intStdThomClass 2 := by
    let ψ : C(Fin 2 → ℝ, Fin 1 → ℂ) := ⟨(complexHomeoReal2 1).symm, (complexHomeoReal2 1).symm.continuous⟩
    have hψ : Set.MapsTo ψ (finNonzero 2) (complexNonzero 1) := fun v hv ↦ (complexHomeoReal2_nz 1 _).mpr (by simpa [ψ] using hv)
    have haff : Set.MapsTo (IntegralCohomology.cpAffineChart 0) (complexNonzero 1) (cpOpenV0 0) := fun w hw ↦ by
      have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (funext fun i ↦ by fin_cases i; exact h0)
      refine Set.mem_iUnion.mpr ⟨(0 : Fin 1), fun v hv ↦ ?_⟩
      rcases Quotient.exact hv with ⟨c, hc⟩; intro h0
      have h1 : (c : ℂ) * v.1 1 = w 0 := congrFun hc 1
      have hv1 : v.1 1 = 0 := h0
      rw [hv1, mul_zero] at h1; exact hw0 h1.symm
    have hcomp1 : intTopRelCohomologyMap g hg_maps 2 (cpTopRelClass 0) =
        intTopRelCohomologyMap ψ hψ 2 (intTopRelCohomologyMap (IntegralCohomology.cpAffineChart 0) haff 2 (cpTopRelClass 0)) :=
      Quotient.inductionOn' (cpTopRelClass 0) fun α ↦ congrArg (intRelCohomologyMk _ _ 2) (Subtype.ext (funext fun σ ↦
        congrArg α.1 (((TopCat.of (ComplexProjSpace 2)).toSSetObjEquiv _).injective (ContinuousMap.ext fun t ↦ hg_eq _))))
    rw [hcomp1, cpAffineChart_cpTopRelClass 0]
    unfold intComplexStdThomClass
    exact Quotient.inductionOn' (intStdThomClass 2) fun α ↦ congrArg (intRelCohomologyMk _ _ 2) (Subtype.ext (funext fun σ ↦
      congrArg α.1 (((TopCat.of (Fin 2 → ℝ)).toSSetObjEquiv _).injective (ContinuousMap.ext fun t ↦ (complexHomeoReal2 1).apply_symm_apply _))))
  rw [hpull]; exact (intFinLocalHomologyEquivInt 2).apply_symm_apply 1

/-- **Chern–Weil ↔ Topological `c₁` Identification on `ℂℙ¹`:**
under `deRhamEquivIntTensorReal`, `[firstChernFormSO2 (fubiniStudyConnection 1)]` agrees with
`1 ⊗ c₁(TautLineBundle 1)` pulled back along `cpToProjBundle 1`. -/
theorem deRhamEquivIntTensorReal_cp1_fubiniStudy_c1 :
    let _ : CompactSpace (ComplexProjBundle (Fin 2 → ℂ) (cpTrivBundle 2)) :=
      compactSpace_complexProjBundle (E := cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
    let _ : FiberBundle ℂ (cpTautLine 1) :=
      instFiberBundleTautLine (cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
    let _ : VectorBundle ℂ ℂ (cpTautLine 1) :=
      instVectorBundleComplexTautLine (cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
    let _ : VectorBundle ℝ ℂ (cpTautLine 1) :=
      instVectorBundleRealTautLine (cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
    deRhamEquivIntTensorReal 2 (ComplexProjManifold 1) 2
        (deRhamMk (𝓡 2) (ComplexProjManifold 1)
          (firstChernFormSO2 (fubiniStudyConnection 1) (fubiniStudyAtlas_isSO2 1))
          (extDeriv_firstChernFormSO2 (fubiniStudyConnection 1) (fubiniStudyAtlas_isSO2 1))) =
      (1 : ℝ) ⊗ₜ[ℤ] intTopCohomologyMap ⟨cpToProjBundle 1, (cpToProjBundle 1).continuous⟩ 2
        (chernClassGen (cpTautLine 1) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 1) := by
  let _ : CompactSpace (ComplexProjBundle (Fin 2 → ℂ) (cpTrivBundle 2)) :=
    compactSpace_complexProjBundle (E := cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
  let _ : FiberBundle ℂ (cpTautLine 1) :=
    instFiberBundleTautLine (cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
  let _ : VectorBundle ℂ ℂ (cpTautLine 1) :=
    instVectorBundleComplexTautLine (cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
  let _ : VectorBundle ℝ ℂ (cpTautLine 1) :=
    instVectorBundleRealTautLine (cpTrivBundle 2) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
  have _ : PathConnectedSpace (ComplexProjManifold 1) := cp_pathConnected 1
  apply (intTensorRealEquivRealSingular 2 (ComplexProjManifold 1) 2).injective
  dsimp only [deRhamEquivIntTensorReal, LinearEquiv.trans_apply]; rw [LinearEquiv.apply_symm_apply]
  have hO1 : orientedAtlasToIntManifoldOrientation cpOrientedAtlas1 = complexProjIntOrientation 1 := by
    have hgen : (orientedAtlasToIntManifoldOrientation cpOrientedAtlas1).localGen = (complexProjIntOrientation 1).localGen := by
      funext p; obtain ⟨i, hi⟩ := cpAffineChart_exists_mem 1 p
      rw [orientedAtlasToIntManifoldOrientation_localGen_eq_chart cpOrientedAtlas1 i hi, complexProjIntOrientation_localGen 1 i hi]
      change (1 : ℤ) • intLocalChartGen (ComplexProj.cpAffineChart 1 i) hi = _
      rw [one_zsmul, show (1 * (1 - 1) / 2 : ℕ) = 0 by norm_num, pow_zero, one_zsmul]; rfl
    cases ha : orientedAtlasToIntManifoldOrientation cpOrientedAtlas1; cases hb : complexProjIntOrientation 1
    rw [ha, hb] at hgen; simp only at hgen; subst hgen; rfl
  refine realSingular_top_eq_of_kronecker_pathConnected (complexProjIntOrientation 1) ?_
  have hLHS : realKronecker (topSSet (ComplexProjManifold 1)) 2
      (deRhamIntegrationHom 2 (ComplexProjManifold 1) 2
        (deRhamMk (𝓡 2) (ComplexProjManifold 1)
          (firstChernFormSO2 (fubiniStudyConnection 1) (fubiniStudyAtlas_isSO2 1))
          (extDeriv_firstChernFormSO2 _ _)))
      (intManifoldFundamentalClass 2 (ComplexProjManifold 1) (complexProjIntOrientation 1)) = -1 := by
    rw [← hO1, ← integralForm_eq_realKronecker_fundamentalClass 2 (ComplexProjManifold 1) cpOrientedAtlas1]
    exact integralForm_cp1_fubiniStudy_c1
  have hc1_pull : intTopCohomologyMap ⟨cpToProjBundle 1, (cpToProjBundle 1).continuous⟩ 2
      (chernClassGen (cpTautLine 1) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 1) =
      -intTopCohomologyMap ⟨(complexProjSpaceHomeomorphManifold 1).symm, (complexProjSpaceHomeomorphManifold 1).symm.continuous⟩ 2
        (cpHyperplaneClass 1) := by
    rw [chernClassGen_top (cpTautLine 1) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm]
    have hcomp : ∀ z, intTopCohomologyMap ⟨cpToProjBundle 1, (cpToProjBundle 1).continuous⟩ 2 z =
        intTopCohomologyMap ⟨(complexProjSpaceHomeomorphManifold 1).symm, (complexProjSpaceHomeomorphManifold 1).symm.continuous⟩ 2
          (intTopCohomologyMap ⟨cpSpaceHomeoBundle 2, (cpSpaceHomeoBundle 2).continuous⟩ 2 z) :=
      fun z ↦ Quotient.inductionOn' z fun _ ↦ rfl
    have hneg : intTopCohomologyMap ⟨cpSpaceHomeoBundle 2, (cpSpaceHomeoBundle 2).continuous⟩ 2
        (complexEulerClassGen (cpTautLine 1) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm) = -cpHyperplaneClass 1 := by
      change _ = -intTopCohomologyMap ⟨cpSpaceHomeoBundle 2, (cpSpaceHomeoBundle 2).continuous⟩ 2
        (-complexEulerClassGen (cpTautLine 1) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm)
      rw [map_neg, neg_neg]
    rw [hcomp, hneg, map_neg]
  change realKronecker (topSSet (ComplexProjManifold 1)) 2
      (deRhamIntegrationHom 2 (ComplexProjManifold 1) 2 _) _ =
    realKronecker (topSSet (ComplexProjManifold 1)) 2 (intTensorRealToRealSingular (ComplexProjManifold 1) 2 _) _
  rw [hLHS, realKronecker_intTensorRealToRealSingular, one_mul, hc1_pull, map_neg, LinearMap.neg_apply, cp1_hyperplane_eval]; norm_num

/-- **Chern–Weil ↔ Topological `p₁` Identification on `ℂℙ²`:**
for every `conn : SmoothOrthogonalConnection 4 (ComplexProjManifold 2)`,
`[firstPontryaginCurvatureForm conn]` agrees with `p₁(Tℂℙ²)` in `H⁴(ℂℙ²; ℝ)`. -/
theorem deRhamEquivIntTensorReal_cp2_firstPontryagin
    (conn : SmoothOrthogonalConnection 4 (ComplexProjManifold 2)) :
    deRhamEquivIntTensorReal 4 (ComplexProjManifold 2) 4 (firstPontryaginClass conn.toBundleConnection) =
      (1 : ℝ) ⊗ₜ[ℤ] pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := ComplexProjManifold 2)) 1 := by
  have _ : PathConnectedSpace (ComplexProjManifold 2) := cp_pathConnected 2
  apply (intTensorRealEquivRealSingular 4 (ComplexProjManifold 2) 4).injective
  dsimp only [deRhamEquivIntTensorReal, LinearEquiv.trans_apply]; rw [LinearEquiv.apply_symm_apply]
  have hO2 : orientedAtlasToIntManifoldOrientation cpOrientedAtlas2 = complexProjIntOrientation 2 := by
    have hgen : (orientedAtlasToIntManifoldOrientation cpOrientedAtlas2).localGen = (complexProjIntOrientation 2).localGen := by
      funext p; obtain ⟨i, hi⟩ := cpAffineChart_exists_mem 2 p
      rw [orientedAtlasToIntManifoldOrientation_localGen_eq_chart cpOrientedAtlas2 i hi, complexProjIntOrientation_localGen 2 i hi]; rfl
    cases ha : orientedAtlasToIntManifoldOrientation cpOrientedAtlas2; cases hb : complexProjIntOrientation 2
    rw [ha, hb] at hgen; simp only at hgen; subst hgen; rfl
  refine realSingular_top_eq_of_kronecker_pathConnected (complexProjIntOrientation 2) ?_
  have hLHS : realKronecker (topSSet (ComplexProjManifold 2)) 4
      (deRhamIntegrationHom 4 (ComplexProjManifold 2) 4 (firstPontryaginClass conn.toBundleConnection))
      (intManifoldFundamentalClass 4 (ComplexProjManifold 2) (complexProjIntOrientation 2)) = 3 := by
    rw [← hO2]
    change realKronecker (topSSet (ComplexProjManifold 2)) 4
      (deRhamIntegrationHom 4 (ComplexProjManifold 2) 4
        (deRhamMk (𝓡 4) (ComplexProjManifold 2) (firstPontryaginCurvatureForm conn) (extDeriv_firstPontryaginForm conn.toBundleConnection)))
      (intManifoldFundamentalClass 4 (ComplexProjManifold 2) (orientedAtlasToIntManifoldOrientation cpOrientedAtlas2)) = 3
    rw [← integralForm_eq_realKronecker_fundamentalClass 4 (ComplexProjManifold 2) cpOrientedAtlas2]
    exact integralForm_cp2_firstPontryaginCurvatureForm conn
  change realKronecker (topSSet (ComplexProjManifold 2)) 4
      (deRhamIntegrationHom 4 (ComplexProjManifold 2) 4 (firstPontryaginClass conn.toBundleConnection)) _ =
    realKronecker (topSSet (ComplexProjManifold 2)) 4 (intTensorRealToRealSingular (ComplexProjManifold 2) 4 _) _
  rw [hLHS, realKronecker_intTensorRealToRealSingular, one_mul]
  change (3 : ℝ) = (intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := ComplexProjManifold 2)) 1)
    (intManifoldFundamentalClass 4 (ComplexProjManifold 2) (complexProjIntOrientation 2)) : ℝ)
  rw [cp2_firstPontryagin_eval]; norm_num

/-- Non-vacuous existence witness for `deRhamEquivIntTensorReal_cp2_firstPontryagin`. -/
example : ∃ conn : SmoothOrthogonalConnection 4 (ComplexProjManifold 2),
    deRhamEquivIntTensorReal 4 (ComplexProjManifold 2) 4 (firstPontryaginClass conn.toBundleConnection) =
      (1 : ℝ) ⊗ₜ[ℤ] pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := ComplexProjManifold 2)) 1 :=
  let ⟨conn⟩ := exists_smoothOrthogonalConnection 4 (ComplexProjManifold 2)
  ⟨conn, deRhamEquivIntTensorReal_cp2_firstPontryagin conn⟩

end SymmetryPhysics.Topology.GeometricBordism
