/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.ManifoldSignature
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.CPTopRelClass

/-!
# Exact Positive Sign of the Signature of `ℂℙ²`

Proves the exact sign of the topological signature of `ℂℙ²` with its canonical complex orientation
`complexProjIntOrientation 2`:

1. **Hyperplane self-intersection (`cp2_hyperplane_self_intersection`):** pulling back the
   hyperplane class `cpHyperplaneClass 2 ∈ H²(ℂℙ²; ℤ)` to `ComplexProjManifold 2` yields a class
   `h` satisfying `intIntersectionPairing 1 (ComplexProjManifold 2) (complexProjIntOrientation 2) h h = 1`.
2. **Exact signatures (`manifoldSignature_cp2_eq_one`, `manifoldSignature_cp2_reverse_eq_neg_one`):**
   `σ(ℂℙ², complexProjIntOrientation 2) = +1` and
   `σ(ℂℙ², (complexProjIntOrientation 2).reverse) = -1`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Topology
open scoped BigOperators Classical TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.ComplexProj

private lemma intTopRelCohomologyMap_comp_eq_sig {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z}
    {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)}
    {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C}
    (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopRelCohomology Z C k) :
    intTopRelCohomologyMap f hf k (intTopRelCohomologyMap g hg k x) = intTopRelCohomologyMap h hh k x :=
  Quotient.inductionOn' x fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

private lemma intCup_one_left_sig {S : SSet.{0}} {q : ℕ} (x : IntCohomology S q) :
    intCohomologyCast S (zero_add q) (intCup S (intCohomologyOne S) x) = x :=
  Quotient.inductionOn' x fun α => by
    change intCohomologyCast S (zero_add q) (intCup S (intCohomologyOne S) (intCohomologyMk S q α)) = intCohomologyMk S q α
    rw [intCohomologyOne, intCup_mk]
    have hcast : ∀ {m n : ℕ} (h : m = n) (c : intCocycles S m),
        intCohomologyCast S h (intCohomologyMk S m c) =
          intCohomologyMk S n ⟨fun σ => c.1 (S.map (simplexCast h).op σ), by
            subst h; simp [simplexCast_refl, c.2]⟩ := by
      rintro _ _ rfl c; exact congrArg (intCohomologyMk S _) (Subtype.ext (funext fun σ => by
        change c.1 σ = c.1 (S.map (simplexCast rfl).op σ); rw [simplexCast_refl, op_id, S.map_id]; rfl))
    rw [hcast]; refine congrArg (intCohomologyMk S q) (Subtype.ext (funext fun σ => ?_))
    change (1 : ℤ) * α.1 (S.map (backFace 0 q).op (S.map (simplexCast (zero_add q)).op σ)) = α.1 σ
    rw [one_mul]; refine congrArg α.1 ?_
    change (S.map (simplexCast (zero_add q)).op ≫ S.map (backFace 0 q).op) σ = σ
    rw [← S.map_comp, ← op_comp, show backFace 0 q ≫ simplexCast (zero_add q) = 𝟙 ⦋q⦌ by
      apply SimplexCategory.Hom.ext; ext i; change 0 + i.val = i.val; exact zero_add i.val, op_id, S.map_id]; rfl

private lemma intChartLocalHomologyEquiv_excision_sig {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {x : M} (hx : x ∈ e.source) (k : ℕ)
    (w : IntTopRelHomology ↥e.source (Subtype.val ⁻¹' ({x}ᶜ : Set M)) k) :
    intChartLocalHomologyEquiv e hx k (intTopRelHomologyMap (A := Subtype.val ⁻¹' ({x}ᶜ : Set M))
      (B := ({x}ᶜ : Set M)) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) k w) =
      intTopRelHomologyMap (A := Subtype.val ⁻¹' ({x}ᶜ : Set M)) (B := puncturedEuclid d)
        ⟨fun u => e u.1 - e x, (e.continuousOn.comp_continuous continuous_subtype_val fun u => u.2).sub continuous_const⟩
        (fun u hu h0 => hu (Set.mem_singleton_iff.mpr (e.injOn u.2 hx (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0))))) k w := by
  have hExcM : (e.source)ᶜ ⊆ interior ({x}ᶜ : Set M) := by
    rw [isOpen_compl_singleton.interior_eq]; intro y hy hEq; exact hy (Set.mem_singleton_iff.mp hEq ▸ hx)
  unfold intChartLocalHomologyEquiv; dsimp only [LinearEquiv.trans_apply]
  let eExcM := intTopRelHomology_excision_open e.open_source hExcM k
  have h1 : eExcM.symm (intTopRelHomologyMap (A := Subtype.val ⁻¹' ({x}ᶜ : Set M)) (B := ({x}ᶜ : Set M))
      ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) k w) = w := eExcM.symm_apply_apply w
  rw [h1]
  exact Quotient.inductionOn' w fun c => congrArg (intRelHomologyMk (topSSet (EuclideanSpace ℝ (Fin d)))
    (subspaceSubcomplex _ (puncturedEuclid d)) k) (Subtype.ext (by
      change intChainMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) k
        (intChainMap (topSSetMap _) k c.1) = intChainMap (topSSetMap _) k c.1
      exact Finsupp.induction_linear c.1 (by rw [map_zero, map_zero, map_zero])
        (fun _ _ ha hb => by rw [map_add, map_add, map_add, ha, hb])
        fun _ _ => by rw [intChainMap_single, intChainMap_single, intChainMap_single]; rfl))

private lemma intHomologyKronecker_intRelToAbs {S : SSet.{0}} (A : S.Subcomplex) (k : ℕ)
    (u : IntRelCohomology S A k) (z : IntHomology S k) :
    intHomologyKronecker S k (intRelToAbs S A k u) z =
      intRelKronecker S A k u (intHomQuot S A k z) :=
  Quotient.inductionOn₂' u z fun _ _ => rfl

private lemma intRelKronecker_topMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (k : ℕ)
    (u : IntTopRelCohomology Y B k) (z : IntTopRelHomology X A k) :
    intRelKronecker (topSSet Y) (subspaceSubcomplex Y B) k u (intTopRelHomologyMap f hf k z) =
      intRelKronecker (topSSet X) (subspaceSubcomplex X A) k (intTopRelCohomologyMap f hf k u) z :=
  Quotient.inductionOn₂' u z fun α c => intKronecker_chainMap (topSSetMap f) k α.1 c.1

/-- Swap matrix on `ℝ⁴` exchanging coordinates `1` and `2`, intertwining `complexToRealEquiv 2`
and `complexEquivReal2 2`. -/
private def swap12Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]

private lemma swap12Mat_det : swap12Mat.det = -1 := by
  have h : swap12Mat = Matrix.of fun i j : Fin 4 =>
      if Equiv.swap (1 : Fin 4) 2 i = j then (1 : ℝ) else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swap12Mat, Equiv.swap_apply_def]
  rw [h, show (Matrix.of fun i j : Fin 4 => if Equiv.swap (1 : Fin 4) 2 i = j then (1 : ℝ) else 0) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix (Equiv.swap (1 : Fin 4) 2) id by
    ext i j; simp [Matrix.one_apply], Matrix.det_permute, Matrix.det_one,
    Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]; norm_num

private lemma swap12Mat_mulVec (v : Fin 4 → ℝ) :
    swap12Mat.mulVec v = ![v 0, v 2, v 1, v 3] := by
  ext i; fin_cases i <;> simp [swap12Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Canonical hyperplane class pulled back to `ComplexProjManifold 2`. -/
def cp2ManifoldHyperplaneClass : IntTopCohomology (ComplexProjManifold 2) 2 :=
  intTopCohomologyMap ⟨(complexProjSpaceHomeomorphManifold 2).symm,
    (complexProjSpaceHomeomorphManifold 2).symm.continuous⟩ 2 (cpHyperplaneClass 2)

/-- **Self-Intersection of the Hyperplane Class on `ℂℙ²`:**
with the canonical complex orientation `complexProjIntOrientation 2`, `⟨h ⌣ h, [ℂℙ²]_ℤ⟩ = +1`. -/
theorem cp2_hyperplane_self_intersection :
    intIntersectionPairing 1 (ComplexProjManifold 2) (complexProjIntOrientation 2)
      cp2ManifoldHyperplaneClass cp2ManifoldHyperplaneClass = 1 := by
  let φ := complexProjSpaceHomeomorphManifold 2
  let φInv : C(ComplexProjManifold 2, ComplexProjSpace 3) := ⟨φ.symm, φ.symm.continuous⟩
  let p₀ : ComplexProjManifold 2 := cpBasepoint 2
  let e₀ := ComplexProj.cpAffineChart 2 0
  have hp₀ : p₀ ∈ e₀.source := by
    show (complexSphereBasepoint 2).1 0 ≠ 0; simp [complexSphereBasepoint]
  have he₀_p₀ : e₀ p₀ = 0 := by
    apply (complexToRealEquiv 2).symm.injective; rw [map_zero]
    change (complexToRealEquiv 2).symm (complexToRealEquiv 2 _) = 0
    rw [LinearIsometryEquiv.symm_apply_apply]; apply PiLp.ext; intro j
    change (complexSphereBasepoint 2).1 j.succ / (complexSphereBasepoint 2).1 0 = 0
    simp [complexSphereBasepoint]
  have hmapV0 : Set.MapsTo φInv ({p₀}ᶜ : Set (ComplexProjManifold 2)) (cpOpenV0 1) := by
    intro x hx; obtain ⟨z, rfl⟩ : ∃ z, cpProj 2 z = x := Quotient.mk_surjective x
    have hex : ∃ j : Fin 2, z.1 j.succ ≠ 0 := by
      by_contra hall; push Not at hall; apply hx; change cpProj 2 z = cpProj 2 (complexSphereBasepoint 2)
      have hz0_norm : ‖z.1 0‖ = 1 := by
        have hsq : ‖z.1 0‖ ^ 2 = 1 := by
          have h := norm_eq_of_mem_sphere z
          have h2 : ‖z.1‖ ^ 2 = 1 := by rw [h, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at h2
          simp only [hall, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero] at h2; exact h2
        nlinarith [norm_nonneg (z.1 0)]
      refine cpProj_eq_iff.mpr ⟨mkCircle (z.1 0)⁻¹ (by rw [norm_inv, hz0_norm, inv_one]), PiLp.ext fun k => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) k
      · change (z.1 0)⁻¹ * z.1 0 = (complexSphereBasepoint 2).1 0
        rw [inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hz0_norm]; exact one_ne_zero))]
        simp [complexSphereBasepoint]
      · change (z.1 0)⁻¹ * z.1 j.succ = (complexSphereBasepoint 2).1 j.succ
        rw [hall j, mul_zero]; simp [complexSphereBasepoint]
    rcases hex with ⟨j, hj⟩
    refine Set.mem_iUnion.mpr ⟨j, fun v hv => ?_⟩
    change Quotient.mk (complexProjSetoid 3) v = Quotient.mk (complexProjSetoid 3) ⟨_, _⟩ at hv
    rcases Quotient.exact hv with ⟨c, hc⟩; intro hv0
    have h1 := congrFun hc j.succ; simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, hv0, mul_zero] at h1
    exact hj h1.symm
  let u : IntTopRelCohomology (ComplexProjManifold 2) ({p₀}ᶜ : Set (ComplexProjManifold 2)) 4 :=
    intTopRelCohomologyMap φInv hmapV0 4 (cpTopRelClass 1)
  have hcup_rel : intCup (topSSet (ComplexProjManifold 2)) cp2ManifoldHyperplaneClass cp2ManifoldHyperplaneClass =
      intRelToAbs (topSSet (ComplexProjManifold 2)) (subspaceSubcomplex _ ({p₀}ᶜ : Set _)) 4 u := by
    have hpow2 : intCup (topSSet (ComplexProjSpace 3)) (cpHyperplaneClass 2) (cpHyperplaneClass 2) =
        intCupPow2 (cpHyperplaneClass 2) 2 := by
      have h1 : intCupPow2 (cpHyperplaneClass 2) 1 = cpHyperplaneClass 2 := intCup_one_left_sig _
      change _ = intCohomologyCast (topSSet (ComplexProjSpace 3)) rfl
        (intCup (topSSet (ComplexProjSpace 3)) (intCupPow2 (cpHyperplaneClass 2) 1) (cpHyperplaneClass 2))
      rw [h1]; rfl
    rw [cp2ManifoldHyperplaneClass, ← intTopCohomologyMap_intCup φInv, hpow2, ← intRelToAbs_cpTopRelClass 1]
    dsimp only [u]; generalize cpTopRelClass 1 = w
    exact Quotient.inductionOn' w fun _ => rfl
  rw [intIntersectionPairing_apply, hcup_rel,
    show intHomologyCast (topSSet (ComplexProjManifold 2)) (by omega : 4 * 1 = 2 * 1 + 2 * 1)
      (intManifoldFundamentalClass 4 (ComplexProjManifold 2) (complexProjIntOrientation 2)) =
      intManifoldFundamentalClass 4 (ComplexProjManifold 2) (complexProjIntOrientation 2) from rfl,
    intHomologyKronecker_intRelToAbs]
  change intRelKronecker (topSSet (ComplexProjManifold 2)) (subspaceSubcomplex _ ({p₀}ᶜ : Set _)) 4 u
    (intLocalHomologyMap (ComplexProjManifold 2) p₀ 4 (intManifoldFundamentalClass 4 (ComplexProjManifold 2) (complexProjIntOrientation 2))) = 1
  rw [intLocalHomologyMap_fundamentalClass, complexProjIntOrientation_localGen 2 0 hp₀]
  have he₀_symm_cont : Continuous e₀.symm := continuousOn_univ.mp e₀.continuousOn_symm
  let e₀Symm : C(EuclideanSpace ℝ (Fin 4), ComplexProjManifold 2) := ⟨e₀.symm, he₀_symm_cont⟩
  have he₀_symm_maps : Set.MapsTo e₀Symm (puncturedEuclid 4) ({p₀}ᶜ : Set (ComplexProjManifold 2)) :=
    fun y hy hp => hy (by
      have h1 := congrArg e₀ hp; change e₀ (e₀.symm y) = e₀ p₀ at h1
      rw [e₀.right_inv (Set.mem_univ y), he₀_p₀] at h1; exact Set.mem_singleton_iff.mpr h1)
  have hgen_eq : (intChartLocalHomologyEquiv e₀ hp₀ 4).symm (intEuclidStdGen 4) =
      intTopRelHomologyMap e₀Symm he₀_symm_maps 4 (intEuclidStdGen 4) := by
    apply (intChartLocalHomologyEquiv e₀ hp₀ 4).injective
    rw [LinearEquiv.apply_symm_apply]
    let jS : C(↥e₀.source, ComplexProjManifold 2) := ⟨Subtype.val, continuous_subtype_val⟩
    let liftS : C(EuclideanSpace ℝ (Fin 4), ↥e₀.source) :=
      ⟨fun y => ⟨e₀.symm y, e₀.map_target (Set.mem_univ y)⟩, he₀_symm_cont.subtype_mk _⟩
    have hfac : intTopRelHomologyMap e₀Symm he₀_symm_maps 4 (intEuclidStdGen 4) =
        intTopRelHomologyMap jS (fun _ h => h) 4
          (intTopRelHomologyMap liftS (fun _ hy => he₀_symm_maps hy) 4 (intEuclidStdGen 4)) :=
      (intTopRelHomologyMap_comp_apply (h := e₀Symm) (hh := he₀_symm_maps) (fun _ => rfl) 4 _).symm
    rw [hfac, intChartLocalHomologyEquiv_excision_sig]; symm
    refine (intTopRelHomologyMap_comp_apply (X := EuclideanSpace ℝ (Fin 4)) (Y := ↥e₀.source)
      (Z := EuclideanSpace ℝ (Fin 4)) (A := puncturedEuclid 4) (B := Subtype.val ⁻¹' ({p₀}ᶜ : Set (ComplexProjManifold 2)))
      (C := puncturedEuclid 4) (h := ContinuousMap.id (EuclideanSpace ℝ (Fin 4))) (hh := fun _ h => h) (fun y => ?_) 4 _).trans ?_
    · change e₀ (e₀.symm y) - e₀ p₀ = y; rw [e₀.right_inv (Set.mem_univ y), he₀_p₀, sub_zero]
    · exact Quotient.inductionOn' (intEuclidStdGen 4) fun c =>
        congrArg (intRelHomologyMk (topSSet (EuclideanSpace ℝ (Fin 4))) (subspaceSubcomplex _ (puncturedEuclid 4)) 4)
          (Subtype.ext (by
            change intChainMap (topSSetMap (ContinuousMap.id (EuclideanSpace ℝ (Fin 4)))) 4 c.1 = c.1
            exact Finsupp.induction_linear c.1 (by simp) (fun _ _ h1 h2 => by rw [map_add, h1, h2])
              fun _ _ => by rw [intChainMap_single]; rfl))
  rw [map_zsmul, hgen_eq, intEuclidStdGen, intRelKronecker_topMap]
  let finEC : C(Fin 4 → ℝ, EuclideanSpace ℝ (Fin 4)) := ⟨finEuclidPairHomeo 4, (finEuclidPairHomeo 4).continuous⟩
  have hfinE : Set.MapsTo finEC (finNonzero 4) (puncturedEuclid 4) := fun v hv => (finEuclidPairHomeo_nz 4 v).mp hv
  change ((-1 : ℤ) ^ (2 * (2 - 1) / 2)) •
    intRelKronecker (topSSet (EuclideanSpace ℝ (Fin 4))) (subspaceSubcomplex _ (puncturedEuclid 4)) 4
      (intTopRelCohomologyMap e₀Symm he₀_symm_maps 4 u)
      (intTopRelHomologyMap finEC hfinE 4 (intEuclidLocalGen 4)) = 1
  rw [intRelKronecker_topMap]
  let g : C(Fin 4 → ℝ, ComplexProjSpace 3) := φInv.comp (e₀Symm.comp ⟨finEuclidPairHomeo 4, (finEuclidPairHomeo 4).continuous⟩)
  have hg_maps : Set.MapsTo g (finNonzero 4) (cpOpenV0 1) :=
    fun v hv => hmapV0 (he₀_symm_maps ((finEuclidPairHomeo_nz 4 v).mp hv))
  have hcomp_g : intTopRelCohomologyMap ⟨finEuclidPairHomeo 4, (finEuclidPairHomeo 4).continuous⟩
      (fun v hv => (finEuclidPairHomeo_nz 4 v).mp hv) 4 (intTopRelCohomologyMap e₀Symm he₀_symm_maps 4 u) =
      intTopRelCohomologyMap g hg_maps 4 (cpTopRelClass 1) := by
    dsimp only [u]
    rw [intTopRelCohomologyMap_comp_eq_sig (h := φInv.comp e₀Symm) (hh := fun _ h => hmapV0 (he₀_symm_maps h)) (fun _ => rfl)]
    exact intTopRelCohomologyMap_comp_eq_sig (h := g) (hh := hg_maps) (fun _ => rfl) 4 _
  rw [hcomp_g]
  have hg_eq : ∀ v : Fin 4 → ℝ, g v =
      IntegralCohomology.cpAffineChart 1 ((complexHomeoReal2 2).symm (matMulVecCont swap12Mat v)) := fun v => by
    let w : Fin 2 → ℂ := (complexHomeoReal2 2).symm (matMulVecCont swap12Mat v)
    have hcoord : (complexToRealEquiv 2).symm (finEuclidPairHomeo 4 v) = WithLp.toLp 2 w := by
      apply PiLp.ext; intro j
      have hmv := swap12Mat_mulVec v
      fin_cases j
      · apply Complex.ext
        · change v (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) = (swap12Mat.mulVec v) 0; rw [hmv]; rfl
        · change v (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) = (swap12Mat.mulVec v) 1; rw [hmv]; rfl
      · apply Complex.ext
        · change v (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) = (swap12Mat.mulVec v) 2; rw [hmv]; rfl
        · change v (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))) = (swap12Mat.mulVec v) 3; rw [hmv]; rfl
    have he0 : e₀Symm (finEuclidPairHomeo 4 v) = cpProj 2 (cpNormLift 2 0 (WithLp.toLp 2 w)) := by
      change cpProj 2 (cpNormLift 2 0 ((complexToRealEquiv 2).symm (finEuclidPairHomeo 4 v))) = _; rw [hcoord]
    change φ.symm (e₀Symm (finEuclidPairHomeo 4 v)) = IntegralCohomology.cpAffineChart 1 w
    rw [he0]
    have hnorm_pos : 0 < ‖cpLiftVec 2 0 (WithLp.toLp 2 w)‖ := norm_pos_iff.mpr (cpLiftVec_ne_zero 2 0 _)
    refine Quotient.sound ⟨Units.mk0 (‖cpLiftVec 2 0 (WithLp.toLp 2 w)‖ : ℂ)
      (Complex.ofReal_ne_zero.mpr hnorm_pos.ne'), funext fun k => ?_⟩
    change (‖cpLiftVec 2 0 (WithLp.toLp 2 w)‖ : ℂ) * (((‖cpLiftVec 2 0 (WithLp.toLp 2 w)‖⁻¹ : ℝ) : ℂ) *
      (cpLiftVec 2 0 (WithLp.toLp 2 w)).ofLp k) = Fin.cons (α := fun _ => ℂ) (1 : ℂ) w k
    rw [← mul_assoc, show (‖cpLiftVec 2 0 (WithLp.toLp 2 w)‖ : ℂ) * ((‖cpLiftVec 2 0 (WithLp.toLp 2 w)‖⁻¹ : ℝ) : ℂ) = 1 by
      norm_cast; exact mul_inv_cancel₀ hnorm_pos.ne', one_mul]
    refine Fin.cases ?_ (fun j => ?_) k
    · exact cpLiftVec_apply_self 2 0 _
    · exact cpLiftVec_apply_succAbove 2 0 _ j
  have hdet_ne : swap12Mat.det ≠ 0 := by rw [swap12Mat_det]; norm_num
  have hpull : intTopRelCohomologyMap g hg_maps 4 (cpTopRelClass 1) =
      (-1 : ℤ) • intStdThomClass 4 := by
    let ψ : C(Fin 4 → ℝ, Fin 2 → ℂ) :=
      ⟨fun v => (complexHomeoReal2 2).symm (matMulVecCont swap12Mat v),
        (complexHomeoReal2 2).symm.continuous.comp (matMulVecCont swap12Mat).continuous⟩
    have hψ_maps : Set.MapsTo ψ (finNonzero 4) (complexNonzero 2) := fun v hv =>
      (complexHomeoReal2_nz 2 _).mpr (by simpa [ψ] using matMulVec_mapsTo_finNonzero hdet_ne hv)
    have haff_maps : Set.MapsTo (IntegralCohomology.cpAffineChart 1) (complexNonzero 2) (cpOpenV0 1) :=
      fun w hw => by
        have hex : ∃ j : Fin 2, w j ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
        rcases hex with ⟨j, hj⟩; refine Set.mem_iUnion.mpr ⟨j, fun v hv => ?_⟩
        change Quotient.mk (complexProjSetoid 3) v = Quotient.mk (complexProjSetoid 3) ⟨Fin.cons (1 : ℂ) w, _⟩ at hv
        rcases Quotient.exact hv with ⟨c, hc⟩; intro h0
        have h1 := congrFun hc j.succ; simp [h0] at h1; exact hj h1.symm
    rw [← intTopRelCohomologyMap_comp_eq_sig (f := ψ) (g := IntegralCohomology.cpAffineChart 1) (h := g)
      (hf := hψ_maps) (hg := haff_maps) (hh := hg_maps) (fun v => (hg_eq v).symm) 4 (cpTopRelClass 1),
      cpAffineChart_cpTopRelClass 1]
    let c2r : C(Fin 2 → ℂ, Fin 4 → ℝ) := ⟨complexHomeoReal2 2, (complexHomeoReal2 2).continuous⟩
    have hc2r : Set.MapsTo c2r (complexNonzero 2) (finNonzero 4) := fun z hz => (complexHomeoReal2_nz 2 z).mp hz
    change intTopRelCohomologyMap ψ hψ_maps 4 (intTopRelCohomologyMap c2r hc2r 4 (intStdThomClass 4)) = _
    rw [intTopRelCohomologyMap_comp_eq_sig (h := matMulVecCont swap12Mat)
      (hh := matMulVec_mapsTo_finNonzero hdet_ne) (fun v => (complexHomeoReal2 2).apply_symm_apply _) 4 (intStdThomClass 4),
      gl_action_intStdThomClass swap12Mat hdet_ne]
    have hsign : intMatSign swap12Mat = -1 := by simp [intMatSign, swap12Mat_det]
    rw [hsign]
  rw [hpull, map_zsmul, LinearMap.smul_apply]
  have heval : intRelKronecker (topSSet (Fin 4 → ℝ)) (subspaceSubcomplex _ (finNonzero 4)) 4
      (intStdThomClass 4) (intEuclidLocalGen 4) = 1 :=
    (intFinLocalHomologyEquivInt 4).apply_symm_apply 1
  rw [heval]; norm_num

/-- **Exact Positive Signature of `ℂℙ²`:** with its canonical complex orientation
`complexProjIntOrientation 2`, `σ(ℂℙ²) = +1`. -/
theorem manifoldSignature_cp2_eq_one :
    manifoldSignature 1 (ComplexProjManifold 2) (complexProjIntOrientation 2) = 1 := by
  have : Module.Finite ℝ (RealCohomology (ComplexProjManifold 2) 2) :=
    realCohomology_finite 4 (ComplexProjManifold 2) (complexProjIntOrientation 2) 2
  have habs := manifoldSignature_cp2_abs_eq_one (complexProjIntOrientation 2)
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with hpos | hneg
  · exact hpos
  · exfalso
    obtain ⟨P, N, hPN⟩ := exists_isPosNegSplitting
      (realIntersectionForm 1 (ComplexProjManifold 2) (complexProjIntOrientation 2))
      (realIntersectionForm_symm_nondegenerate 1 (ComplexProjManifold 2) (complexProjIntOrientation 2)).1
      (realIntersectionForm_symm_nondegenerate 1 (ComplexProjManifold 2) (complexProjIntOrientation 2)).2
    have hsig : (Module.finrank ℝ P : ℤ) - (Module.finrank ℝ N : ℤ) = -1 := by
      rw [← bilinSignature_eq_of_splitting _ _ hPN]; exact hneg
    obtain ⟨eZ⟩ := cp2_intCohomology_two_equiv_int
    have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq P N
    rw [hPN.1.sup_eq_top, hPN.1.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hdim_sum
    have hfinP : Module.finrank ℝ P = 0 := by
      have hdim1 : Module.finrank ℝ (RealCohomology (ComplexProjManifold 2) (2 * 1)) = 1 := by
        let fwd : RealCohomology (ComplexProjManifold 2) 2 →ₗ[ℝ] ℝ := liftRealTensor
          { toFun := fun r =>
              { toFun := fun a => r * (eZ a : ℝ),
                map_add' := fun _ _ => by simp [map_add, mul_add],
                map_smul' := fun _ _ => by simp [zsmul_eq_mul]; ring },
            map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_mul],
            map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [zsmul_eq_mul]; ring }
          (fun _ _ _ => by simp [mul_assoc])
        let bwd : ℝ →ₗ[ℝ] RealCohomology (ComplexProjManifold 2) 2 :=
          { toFun := fun r => r ⊗ₜ[ℤ] eZ.symm 1, map_add' := fun _ _ => TensorProduct.add_tmul _ _ _, map_smul' := fun _ _ => rfl }
        let eR : RealCohomology (ComplexProjManifold 2) 2 ≃ₗ[ℝ] ℝ := LinearEquiv.ofLinearMap fwd bwd
          (LinearMap.ext fun r => by change r * (eZ (eZ.symm 1) : ℝ) = r; rw [eZ.apply_symm_apply]; simp)
          (LinearMap.ext fun x => TensorProduct.induction_on x (by simp) (fun r a => by
            change (r * (eZ a : ℝ)) ⊗ₜ[ℤ] eZ.symm 1 = r ⊗ₜ[ℤ] a
            rw [show r * (eZ a : ℝ) = (eZ a) • r by rw [zsmul_eq_mul, mul_comm]]
            refine (tmul_zsmul_eq (eZ a) r (eZ.symm 1)).trans ?_
            congr 1; apply eZ.injective; rw [map_zsmul, eZ.apply_symm_apply]; simp) (fun _ _ h1 h2 => by simp [map_add, h1, h2]))
        exact eR.finrank_eq.trans (Module.finrank_self ℝ)
      omega
    have hPbot : P = ⊥ := Submodule.finrank_eq_zero.mp hfinP
    have hNtop : N = ⊤ := by have := hPN.1.sup_eq_top; rwa [hPbot, bot_sup_eq] at this
    let x : RealCohomology (ComplexProjManifold 2) 2 := (1 : ℝ) ⊗ₜ[ℤ] cp2ManifoldHyperplaneClass
    have hxx : realIntersectionForm 1 (ComplexProjManifold 2) (complexProjIntOrientation 2) x x = 1 := by
      rw [realIntersectionForm_tmul, cp2_hyperplane_self_intersection]; norm_num
    have hx_ne : x ≠ 0 := fun h0 => by rw [h0, map_zero] at hxx; norm_num at hxx
    linarith [hPN.2.2 x (hNtop ▸ Submodule.mem_top) hx_ne]

/-- **Reversed Orientation Witness:** `σ(ℂℙ², (complexProjIntOrientation 2).reverse) = -1`. -/
theorem manifoldSignature_cp2_reverse_eq_neg_one :
    manifoldSignature 1 (ComplexProjManifold 2) (complexProjIntOrientation 2).reverse = -1 := by
  rw [manifoldSignature_reverse, manifoldSignature_cp2_eq_one]

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
