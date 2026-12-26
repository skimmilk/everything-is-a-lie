/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralSphereHomology
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralEuclideanThom

/-!
# Local Euclidean Integral Homology and Convex Radial Deformation Retraction

Builds on `IntegralSphereHomology` and `IntegralEuclideanThom` to prove:
1. `intEuclidLocalHomology_subsingleton_of_ne`: `H_k(ℝ^d, ℝ^d \ {0}; ℤ) = 0` for all `k ≠ d`.
2. `intFinLocalHomologyEquivInt` and `intEuclidLocalGen d`: `H_d(ℝ^d, ℝ^d \ {0}; ℤ) ≃ₗ[ℤ] ℤ`,
   with the normalized generator `intEuclidLocalGen d` satisfying
   `⟨intStdThomClass d, intEuclidLocalGen d⟩ = 1`.
3. `intTopRelHomologyEquivOfPairHomeomorph` and `intRelHomology_convex_iso_point`: pair
   homeomorphism invariance and radial deformation retraction for compact convex `K ⊆ ℝ^d`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open scoped BigOperators

/-! ### 1. Pair Homeomorphisms and Punctured Euclidean Retraction -/

/-- Pair homeomorphism `(Fin d → ℝ, finNonzero d) ≃ₜ (ℝ^d, puncturedEuclid d)`. -/
def finEuclidPairHomeo (d : ℕ) : (Fin d → ℝ) ≃ₜ EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph

lemma finEuclidPairHomeo_nz (d : ℕ) (v : Fin d → ℝ) :
    v ∈ finNonzero d ↔ finEuclidPairHomeo d v ∈ puncturedEuclid d := by
  simp [finNonzero, puncturedEuclid, finEuclidPairHomeo]

/-- Pair homeomorphism induces a `ℤ`-linear equivalence on `IntTopRelHomology`. -/
def intTopRelHomologyEquivOfPairHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (hAB : ∀ x, x ∈ A ↔ e x ∈ B) (k : ℕ) :
    IntTopRelHomology X A k ≃ₗ[ℤ] IntTopRelHomology Y B k where
  toFun := intTopRelHomologyMap ⟨e, e.continuous⟩ (fun x hx => (hAB x).mp hx) k
  invFun := intTopRelHomologyMap ⟨e.symm, e.symm.continuous⟩ (fun y hy => (hAB (e.symm y)).mpr (by simpa using hy)) k
  map_add' := map_add _; map_smul' := map_smul _
  left_inv z := Quotient.inductionOn' z fun c => congrArg (intRelHomologyMk _ _ k) (Subtype.ext (by
    change intChainMap _ k (intChainMap _ k c.1) = c.1; rw [← intChainMap_comp]
    have h1 : topSSetMap ⟨e, e.continuous⟩ ≫ topSSetMap ⟨e.symm, e.symm.continuous⟩ = 𝟙 (topSSet X) := by
      ext m σ; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; exact e.symm_apply_apply _
    rw [h1, intChainMap_id]))
  right_inv z := Quotient.inductionOn' z fun c => congrArg (intRelHomologyMk _ _ k) (Subtype.ext (by
    change intChainMap _ k (intChainMap _ k c.1) = c.1; rw [← intChainMap_comp]
    have h1 : topSSetMap ⟨e.symm, e.symm.continuous⟩ ≫ topSSetMap ⟨e, e.continuous⟩ = 𝟙 (topSSet Y) := by
      ext m σ; apply ((TopCat.of Y).toSSetObjEquiv m).injective; ext t; exact e.apply_symm_apply _
    rw [h1, intChainMap_id]))

private def subspaceSubcomplexHomologyEquiv (X : Type) [TopologicalSpace X] (A : Set X) (m : ℕ) :
    IntHomology (subspaceSubcomplex X A : SSet.{0}) m ≃ₗ[ℤ] IntTopHomology ↥A m :=
  let toA (j : SimplexCategoryᵒᵖ) (σ : (subspaceSubcomplex X A : SSet.{0}).obj j) : (topSSet ↥A).obj j :=
    ((TopCat.of ↥A).toSSetObjEquiv j).symm
      ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv j σ.1) t, σ.2 ⟨t, rfl⟩⟩,
        ((TopCat.of X).toSSetObjEquiv j σ.1).continuous.subtype_mk _⟩
  let fromA (j : SimplexCategoryᵒᵖ) (τ : (topSSet ↥A).obj j) : (subspaceSubcomplex X A : SSet.{0}).obj j :=
    ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app j τ,
      by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥A).toSSetObjEquiv j τ) t).2⟩
  let iso : ((subspaceSubcomplex X A : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet ↥A :=
    { hom := { app := fun j => TypeCat.ofHom (toA j)
               naturality := fun _ _ _ => by ext σ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext _; rfl }
      inv := { app := fun j => TypeCat.ofHom (fromA j)
               naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext _; rfl }
      hom_inv_id := by ext _ σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext _; rfl
      inv_hom_id := by ext _ τ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext _; rfl }
  LinearEquiv.ofBijective (intHomologyMap iso.hom m) (intHomologyMap_bijective_of_iso iso m)

private def puncturedEuclidHomologyEquivSphere (n m : ℕ) :
    IntTopHomology ↥(puncturedEuclid (n + 1)) m ≃ₗ[ℤ] IntTopHomology (Sphere n) m := by
  let A := puncturedEuclid (n + 1)
  let rS : C(↥A, Sphere n) := ⟨fun x => ⟨‖x.1‖⁻¹ • x.1, by simp [unitSphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩,
    continuous_induced_rng.mpr (((continuous_norm.comp continuous_subtype_val).inv₀ (fun x => norm_ne_zero_iff.mpr x.2)).smul continuous_subtype_val)⟩
  let iS : C(Sphere n, ↥A) := ⟨fun y => ⟨y.1, fun h0 => by
      have h : ‖y.1‖ = 1 := by simpa [unitSphere] using y.2
      rw [h0, norm_zero] at h; norm_num at h⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hri : rS.comp iS = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (by
    have hy : ‖y.1‖ = 1 := by simpa [unitSphere] using y.2
    change ‖y.1‖⁻¹ • y.1 = y.1; rw [hy, inv_one, one_smul])
  have hir : ContinuousMap.Homotopy (iS.comp rS) (ContinuousMap.id _) := ContinuousMap.Homotopy.symm
    { toFun := fun p => ⟨((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1‖⁻¹) • p.2.1, smul_ne_zero (by
        have hpos : 0 < ‖p.2.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr p.2.2)
        have h0 : 0 ≤ (p.1 : ℝ) := p.1.2.1; have h1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
        by_cases ht : (p.1 : ℝ) = 0
        · rw [ht]; norm_num
        · linarith [mul_pos (lt_of_le_of_ne h0 (Ne.symm ht)) hpos]) p.2.2⟩
      continuous_toFun := (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul ((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).inv₀
          (fun p => norm_ne_zero_iff.mpr p.2.2)))).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (by simp)
      map_one_left := fun x => Subtype.ext (by simp [rS, iS]) }
  exact LinearEquiv.ofBijective (intTopHomologyMap rS m)
    (intTopHomologyMap_bijective_of_homotopyEquiv rS iS hir (by rw [hri]; exact ContinuousMap.Homotopy.refl _) m)

private lemma puncturedEuclid_incl_zero_surjective (n : ℕ) :
    Function.Surjective (intHomIncl (topSSet (EuclideanSpace ℝ (Fin (n + 1))))
      (subspaceSubcomplex (EuclideanSpace ℝ (Fin (n + 1))) (puncturedEuclid (n + 1))) 0) := by
  let X := EuclideanSpace ℝ (Fin (n + 1)); let A := puncturedEuclid (n + 1)
  let eX0 := intTopHomology_contractible_zero_equiv X
  intro y
  let a₀ : X := EuclideanSpace.single 0 1
  have ha₀ : a₀ ∈ A := fun h => by have := congrArg (fun v : X => v 0) h; simp [a₀] at this
  let σA : (subspaceSubcomplex X A : SSet.{0}) _⦋0⦌ :=
    ⟨((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => a₀, continuous_const⟩, by rintro _ ⟨_, rfl⟩; exact ha₀⟩
  refine ⟨eX0 y • intHomologyMk _ 0 ⟨intSimplexChain _ σA, trivial⟩, eX0.injective ?_⟩
  have h1 : ∀ z, eX0 z = intHomologyKronecker (topSSet X) 0 (intCohomologyOne _) z := fun z =>
    Quotient.inductionOn' z fun w => by change intKronecker _ 0 (intCochainOne _) (intChainMap _ 0 w.1) = _; rw [intKronecker_chainMap]; rfl
  rw [h1, map_zsmul, map_zsmul]
  change eX0 y * intKronecker _ 0 (intCochainOne _) (intChainMap _ 0 (Finsupp.single σA 1)) = eX0 y
  rw [intChainMap_single, intKronecker_single]; simp [intCochainOne]

/-! ### 2. Unconditional Local Euclidean Integral Homology -/

/-- **Unconditional Local Euclidean Integral Homology (degrees `k ≠ d`):**
`H_k(ℝ^d, ℝ^d \ {0}; ℤ) = 0` for all `k ≠ d`. -/
theorem intEuclidLocalHomology_subsingleton_of_ne (d : ℕ) {k : ℕ} (hk : k ≠ d) :
    Subsingleton (IntTopRelHomology (EuclideanSpace ℝ (Fin d)) (puncturedEuclid d) k) := by
  cases d with
  | zero =>
    have hemp : puncturedEuclid 0 = (∅ : Set (EuclideanSpace ℝ (Fin 0))) := by ext x; simp [puncturedEuclid, Subsingleton.elim x 0]
    rw [hemp]
    exact (intTopRelHomologyEmptyEquiv _ k).toEquiv.subsingleton_congr.mpr
      (intTopHomology_contractible_pos_subsingleton _ k (Nat.pos_of_ne_zero hk))
  | succ n =>
    let X := EuclideanSpace ℝ (Fin (n + 1)); let A := puncturedEuclid (n + 1)
    have hX_pos : ∀ m > 0, Subsingleton (IntTopHomology X m) := fun m hm => intTopHomology_contractible_pos_subsingleton X m hm
    cases k with
    | zero =>
      refine ⟨fun x y => ?_⟩
      obtain ⟨x', rfl⟩ := intHomQuot_zero_surjective (topSSet X) (subspaceSubcomplex X A) x
      obtain ⟨y', rfl⟩ := intHomQuot_zero_surjective (topSSet X) (subspaceSubcomplex X A) y
      obtain ⟨a, ha⟩ := puncturedEuclid_incl_zero_surjective n x'
      obtain ⟨b, hb⟩ := puncturedEuclid_incl_zero_surjective n y'
      rw [← ha, ← hb, LinearMap.mem_ker.mp ((intHomPairLES_exact_abs _ _ 0) ▸ ⟨a, rfl⟩),
        LinearMap.mem_ker.mp ((intHomPairLES_exact_abs _ _ 0) ▸ ⟨b, rfl⟩)]
    | succ k' =>
      cases k' with
      | zero =>
        have hn1 : 1 ≤ n := by omega
        rcases (intTopHomology_sphere n).2 hn1 with ⟨⟨eS0⟩, _, _⟩
        have := hX_pos 1 zero_lt_one
        have hinj_conn : Function.Injective (intHomBoundaryConnect (topSSet X) (subspaceSubcomplex X A) 0) := LinearMap.ker_eq_bot.mp (by
          rw [intHomPairLES_exact_rel _ _ 0, eq_bot_iff]; rintro _ ⟨y, rfl⟩; rw [Subsingleton.elim y 0, map_zero]; rfl)
        let eA := (subspaceSubcomplexHomologyEquiv X A 0).trans ((puncturedEuclidHomologyEquivSphere n 0).trans eS0)
        let eX0 := intTopHomology_contractible_zero_equiv X
        let g : ℤ →ₗ[ℤ] ℤ := eX0.toLinearMap.comp ((intHomIncl (topSSet X) (subspaceSubcomplex X A) 0).comp eA.symm.toLinearMap)
        have hg_surj : Function.Surjective g := eX0.surjective.comp ((puncturedEuclid_incl_zero_surjective n).comp eA.symm.surjective)
        obtain ⟨u, hu⟩ := hg_surj 1
        have hg1 : g 1 ≠ 0 := by
          intro h0
          have hgu : g u = u * g 1 := by rw [← smul_eq_mul, ← map_zsmul]; simp
          rw [h0, mul_zero] at hgu; exact one_ne_zero (hu.symm.trans hgu)
        have hinj_incl : Function.Injective (intHomIncl (topSSet X) (subspaceSubcomplex X A) 0) := fun a b hab => by
          have h0 : g (eA (a - b)) = 0 := by simp [g, map_sub, hab]
          have h1 : g (eA (a - b)) = eA (a - b) * g 1 := by rw [← smul_eq_mul, ← map_zsmul]; simp
          exact sub_eq_zero.mp (eA.injective (by rw [map_zero]; exact (mul_eq_zero.mp (h1.symm.trans h0)).resolve_right hg1))
        refine ⟨fun x y => hinj_conn (hinj_incl ?_)⟩
        rw [LinearMap.mem_ker.mp ((intHomPairLES_exact_sub _ _ 0) ▸ ⟨x, rfl⟩),
          LinearMap.mem_ker.mp ((intHomPairLES_exact_sub _ _ 0) ▸ ⟨y, rfl⟩)]
      | succ k'' =>
        have := hX_pos (k'' + 2) (Nat.succ_pos _)
        have : Subsingleton (IntTopHomology (Sphere n) (k'' + 1)) := by
          cases n with
          | zero => exact ((intTopHomology_sphere 0).1 rfl).2 (k'' + 1) (Nat.succ_pos k'')
          | succ n' => exact ((intTopHomology_sphere (n' + 1)).2 (Nat.succ_pos n')).2.2 (k'' + 1) (Nat.succ_ne_zero k'') (by omega)
        have : Subsingleton (IntHomology (subspaceSubcomplex X A : SSet.{0}) (k'' + 1)) :=
          ((subspaceSubcomplexHomologyEquiv X A (k'' + 1)).trans (puncturedEuclidHomologyEquivSphere n (k'' + 1))).toEquiv.subsingleton_congr.mpr inferInstance
        refine ⟨fun x y => ?_⟩
        have h0 : intHomBoundaryConnect (topSSet X) (subspaceSubcomplex X A) (k'' + 1) (x - y) = 0 := Subsingleton.elim _ _
        rcases (intHomPairLES_exact_rel _ _ (k'' + 1)) ▸ LinearMap.mem_ker.mpr h0 with ⟨w, hw⟩
        rw [Subsingleton.elim w 0, map_zero] at hw; exact sub_eq_zero.mp hw.symm

private lemma intFinLocalHomology_ev_bijective (d : ℕ) :
    Function.Bijective (intRelKronecker (topSSet (Fin d → ℝ)) (subspaceSubcomplex (Fin d → ℝ) (finNonzero d)) d (intStdThomClass d)) := by
  have hprev : d = 0 ∨ Module.Free ℤ (IntTopRelHomology (Fin d → ℝ) (finNonzero d) (d - 1)) := by
    cases d with
    | zero => exact Or.inl rfl
    | succ n =>
      right
      change Module.Free ℤ (IntTopRelHomology (Fin (n + 1) → ℝ) (finNonzero (n + 1)) n)
      have : Subsingleton (IntTopRelHomology (Fin (n + 1) → ℝ) (finNonzero (n + 1)) n) :=
        (intTopRelHomologyEquivOfPairHomeomorph (finEuclidPairHomeo (n + 1)) (finEuclidPairHomeo_nz (n + 1)) n).toEquiv.subsingleton_congr.mpr
          (intEuclidLocalHomology_subsingleton_of_ne (n + 1) (Nat.ne_of_lt (Nat.lt_succ_self n)))
      exact Module.Free.of_subsingleton ℤ _
  let eK : IntTopRelCohomology (Fin d → ℝ) (finNonzero d) d ≃ₗ[ℤ] (IntTopRelHomology (Fin d → ℝ) (finNonzero d) d →ₗ[ℤ] ℤ) :=
    LinearEquiv.ofBijective _ (intRelKronecker_bijective_of_prev_free _ _ d hprev)
  let ev : IntTopRelHomology (Fin d → ℝ) (finNonzero d) d →ₗ[ℤ] ℤ := intRelKronecker _ _ d (intStdThomClass d)
  have hsurj : Function.Surjective ev := by
    by_cases h1 : (1 : ℤ) ∈ LinearMap.range ev
    · rcases h1 with ⟨g, hg⟩; intro c; exact ⟨c • g, by rw [map_zsmul, hg, smul_eq_mul, mul_one]⟩
    · exfalso
      let m := Submodule.IsPrincipal.generator (LinearMap.range ev)
      have hspan : LinearMap.range ev = Ideal.span {m} := (Submodule.IsPrincipal.span_singleton_generator _).symm
      have hm_dvd : ∀ z, m ∣ ev z := fun z => Ideal.mem_span_singleton.mp (hspan ▸ ⟨z, rfl⟩)
      have hm_ne : m ≠ 0 := fun hm0 => one_ne_zero <| by
        have hev0 : ev = 0 := LinearMap.ext fun z => by rcases hm_dvd z with ⟨q, hq⟩; rw [hq, hm0, zero_mul]; rfl
        have hu0 : intStdThomClass d = 0 := eK.injective (by rw [map_zero]; exact hev0)
        rw [← intStdThomEquivInt_apply_std d, hu0, map_zero]
      let ψ : IntTopRelHomology (Fin d → ℝ) (finNonzero d) d →ₗ[ℤ] ℤ :=
        { toFun := fun z => Classical.choose (hm_dvd z)
          map_add' := fun a b => mul_left_cancel₀ hm_ne (by rw [mul_add, ← Classical.choose_spec (hm_dvd a), ← Classical.choose_spec (hm_dvd b), ← Classical.choose_spec (hm_dvd (a + b)), map_add])
          map_smul' := fun r a => mul_left_cancel₀ hm_ne (by simp only [RingHom.id_apply, smul_eq_mul]; rw [← mul_assoc, mul_comm m r, mul_assoc, ← Classical.choose_spec (hm_dvd a), ← Classical.choose_spec (hm_dvd (r • a)), map_zsmul, smul_eq_mul]) }
      have hmψ : m • ψ = ev := LinearMap.ext fun z => (Classical.choose_spec (hm_dvd z)).symm
      let c : ℤ := intStdThomEquivInt d (eK.symm ψ)
      have hψ_eq : eK.symm ψ = c • intStdThomClass d := (intStdThomEquivInt d).injective (by simp [c, intStdThomEquivInt_apply_std])
      have h1_eq : (1 : ℤ) = m * c := by
        have h2 : eK (intStdThomClass d) = eK ((m * c) • intStdThomClass d) := by
          rw [map_zsmul, mul_smul, ← map_zsmul, ← hψ_eq, eK.apply_symm_apply, hmψ]; rfl
        simpa [intStdThomEquivInt_apply_std] using congrArg (intStdThomEquivInt d) (eK.injective h2)
      exact h1 (hspan ▸ Ideal.mem_span_singleton.mpr ⟨c, h1_eq⟩)
  have hH_iso : Nonempty (IntTopRelHomology (Fin d → ℝ) (finNonzero d) d ≃ₗ[ℤ] ℤ) := by
    cases d with
    | zero =>
      have hemp : finNonzero 0 = ∅ := by ext v; simp [finNonzero, Subsingleton.elim v 0]
      rw [hemp]
      exact ⟨(intTopRelHomologyEmptyEquiv _ 0).trans (intTopHomology_contractible_zero_equiv _)⟩
    | succ n =>
      let X := EuclideanSpace ℝ (Fin (n + 1)); let A := puncturedEuclid (n + 1)
      suffices hE : Nonempty (IntTopRelHomology X A (n + 1) ≃ₗ[ℤ] ℤ) by
        rcases hE with ⟨eE⟩
        exact ⟨(intTopRelHomologyEquivOfPairHomeomorph (finEuclidPairHomeo (n + 1)) (finEuclidPairHomeo_nz (n + 1)) (n + 1)).trans eE⟩
      have := intTopHomology_contractible_pos_subsingleton X (n + 1) (Nat.succ_pos n)
      have hinj : Function.Injective (intHomBoundaryConnect (topSSet X) (subspaceSubcomplex X A) n) := LinearMap.ker_eq_bot.mp (by
        rw [intHomPairLES_exact_rel _ _ n, eq_bot_iff]; rintro _ ⟨w, rfl⟩; rw [Subsingleton.elim w 0, map_zero]; rfl)
      cases n with
      | zero =>
        let eX0 := intTopHomology_contractible_zero_equiv X
        rcases (intTopHomology_sphere 0).1 rfl with ⟨⟨eS0⟩, _⟩
        let eInter := (subspaceSubcomplexHomologyEquiv X A 0).trans ((puncturedEuclidHomologyEquivSphere 0 0).trans eS0)
        let g : ℤ × ℤ →ₗ[ℤ] ℤ := eX0.toLinearMap.comp ((intHomIncl (topSSet X) (subspaceSubcomplex X A) 0).comp eInter.symm.toLinearMap)
        exact ⟨(LinearEquiv.ofBijective ((eInter.toLinearMap.comp (intHomBoundaryConnect (topSSet X) (subspaceSubcomplex X A) 0)).codRestrict (LinearMap.ker g) fun x => by
            change eX0 (intHomIncl _ _ 0 (eInter.symm (eInter _))) = 0; rw [eInter.symm_apply_apply]
            rw [LinearMap.mem_ker.mp ((intHomPairLES_exact_sub _ _ 0) ▸ ⟨x, rfl⟩), map_zero])
          ⟨fun _ _ h => hinj (eInter.injective (congrArg Subtype.val h)),
           fun ⟨y, hy⟩ => by
            have h0 : intHomIncl (topSSet X) (subspaceSubcomplex X A) 0 (eInter.symm y) = 0 := eX0.injective (by simpa [g] using hy)
            rcases (intHomPairLES_exact_sub _ _ 0) ▸ LinearMap.mem_ker.mpr h0 with ⟨x, hx⟩
            exact ⟨x, Subtype.ext (by change eInter _ = y; rw [hx, eInter.apply_symm_apply])⟩⟩).trans
          (kerSurjIntProdEquivInt g (eX0.surjective.comp ((puncturedEuclid_incl_zero_surjective 0).comp eInter.symm.surjective)))⟩
      | succ m' =>
        have := intTopHomology_contractible_pos_subsingleton X (m' + 1) (Nat.succ_pos m')
        rcases (intTopHomology_sphere (m' + 1)).2 (Nat.succ_pos m') with ⟨_, ⟨eTop⟩, _⟩
        have hsurj_conn : Function.Surjective (intHomBoundaryConnect (topSSet X) (subspaceSubcomplex X A) (m' + 1)) := fun a => by
          have ha : a ∈ LinearMap.ker (intHomIncl (topSSet X) (subspaceSubcomplex X A) (m' + 1)) := Subsingleton.elim _ _
          rw [intHomPairLES_exact_sub _ _ (m' + 1)] at ha; exact ha
        exact ⟨(LinearEquiv.ofBijective (intHomBoundaryConnect (topSSet X) (subspaceSubcomplex X A) (m' + 1)) ⟨hinj, hsurj_conn⟩).trans
          ((subspaceSubcomplexHomologyEquiv X A (m' + 1)).trans ((puncturedEuclidHomologyEquivSphere (m' + 1) (m' + 1)).trans eTop))⟩
  rcases hH_iso with ⟨eH⟩
  refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun z hz => ?_), hsurj⟩
  let g : ℤ →ₗ[ℤ] ℤ := ev.comp eH.symm.toLinearMap
  obtain ⟨u, hu⟩ := (hsurj.comp eH.symm.surjective) 1
  have hg1 : g 1 ≠ 0 := by
    intro h0
    have hgu : g u = u * g 1 := by rw [← smul_eq_mul, ← map_zsmul]; simp
    rw [h0, mul_zero] at hgu; exact one_ne_zero (hu.symm.trans hgu)
  have h1 : g (eH z) = eH z * g 1 := by rw [← smul_eq_mul, ← map_zsmul]; simp
  have h0 : g (eH z) = 0 := by
    change ev (eH.symm (eH z)) = 0; rw [eH.symm_apply_apply]; exact hz
  exact eH.injective (by rw [map_zero]; exact (mul_eq_zero.mp (h1.symm.trans h0)).resolve_right hg1)

/-- **Unconditional Local Euclidean Integral Homology (degree `d`):**
`H_d(Fin d → ℝ, finNonzero d; ℤ) ≃ₗ[ℤ] ℤ` via Kronecker pairing with `intStdThomClass d`. -/
def intFinLocalHomologyEquivInt (d : ℕ) :
    IntTopRelHomology (Fin d → ℝ) (finNonzero d) d ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofBijective _ (intFinLocalHomology_ev_bijective d)

/-- Normalized local Euclidean homology generator `e_d ∈ H_d(Fin d → ℝ, finNonzero d; ℤ)` satisfying
`⟨intStdThomClass d, e_d⟩ = 1`. -/
def intEuclidLocalGen (d : ℕ) : IntTopRelHomology (Fin d → ℝ) (finNonzero d) d :=
  (intFinLocalHomologyEquivInt d).symm 1

lemma intRelKronecker_intStdThomClass_localGen (d : ℕ) :
    intRelKronecker (topSSet (Fin d → ℝ)) (subspaceSubcomplex (Fin d → ℝ) (finNonzero d)) d
      (intStdThomClass d) (intEuclidLocalGen d) = 1 :=
  (intFinLocalHomologyEquivInt d).apply_symm_apply 1

lemma intEuclidLocalGen_generates (d : ℕ) :
    Function.Bijective (LinearMap.toSpanSingleton ℤ (IntTopRelHomology (Fin d → ℝ) (finNonzero d) d) (intEuclidLocalGen d)) := by
  have hfac : LinearMap.toSpanSingleton ℤ _ (intEuclidLocalGen d) = (intFinLocalHomologyEquivInt d).symm.toLinearMap :=
    LinearMap.ext fun c => by
      change c • (intFinLocalHomologyEquivInt d).symm 1 = (intFinLocalHomologyEquivInt d).symm c
      rw [← map_zsmul, smul_eq_mul, mul_one]
  rw [hfac]; exact (intFinLocalHomologyEquivInt d).symm.bijective

/-- Local Euclidean homology equivalence `H_d(ℝ^d, ℝ^d \ {0}; ℤ) ≃ₗ[ℤ] ℤ`. -/
def intEuclidLocalHomologyEquivInt (d : ℕ) :
    IntTopRelHomology (EuclideanSpace ℝ (Fin d)) (puncturedEuclid d) d ≃ₗ[ℤ] ℤ :=
  (intTopRelHomologyEquivOfPairHomeomorph (finEuclidPairHomeo d) (finEuclidPairHomeo_nz d) d).symm.trans (intFinLocalHomologyEquivInt d)

/-! ### 3. Radial Deformation Retraction for Compact Convex Subsets of `ℝ^d` -/

/-- For any compact convex `K ⊆ ℝ^d` with `y₀ ∈ K`, the inclusion `(ℝ^d, ℝ^d \ K) ↪ (ℝ^d, ℝ^d \ {y₀})`
induces bijections on `IntTopRelHomology` in every degree. -/
theorem intRelHomology_convex_iso_point {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKconv : Convex ℝ K) {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ K) (k : ℕ) :
    Function.Bijective (intTopRelHomologyMap (ContinuousMap.id (EuclideanSpace ℝ (Fin d)))
      (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hy₀)) k) := by
  obtain ⟨R, hKR⟩ := hKc.isBounded.subset_ball y₀
  let R' := max R 1
  have hR'pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hKR' : K ⊆ Metric.ball y₀ R' := hKR.trans (Metric.ball_subset_ball (le_max_left R 1))
  let B := Metric.ball y₀ R'
  have hBK : (Bᶜ : Set _) ⊆ Kᶜ := Set.compl_subset_compl.mpr hKR'
  have hKpt : (Kᶜ : Set _) ⊆ ({y₀}ᶜ : Set _) := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hy₀)
  let ρ₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z => y₀ + max 1 (R' / ‖z - y₀‖) • (z - y₀)
  have hρ₀_mem : ∀ z, z ≠ y₀ → ρ₀ z ∈ Bᶜ := fun z hz => by
    have hpos : 0 < ‖z - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    change ¬ dist (ρ₀ z) y₀ < R'
    rw [not_lt, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _)),
      max_mul_of_nonneg _ _ hpos.le, one_mul, div_mul_cancel₀ _ hpos.ne']
    exact le_max_right _ _
  have hρ₀_eq : ∀ z ∈ Bᶜ, ρ₀ z = z := fun z hz => by
    have hge : R' ≤ ‖z - y₀‖ := by simpa [B, Metric.mem_ball, dist_eq_norm] using hz
    have hle : R' / ‖z - y₀‖ ≤ 1 := (div_le_one (lt_of_lt_of_le hR'pos hge)).mpr hge
    simp [ρ₀, max_eq_left hle]
  have hray : ∀ {S : Set (EuclideanSpace ℝ (Fin d))}, Convex ℝ S → y₀ ∈ S →
      ∀ (t : unitInterval) (z : EuclideanSpace ℝ (Fin d)), z ∉ S → (1 - (t : ℝ)) • z + (t : ℝ) • ρ₀ z ∉ S := by
    intro S hSconv hyS t z hz hmem
    let c := max 1 (R' / ‖z - y₀‖); let lam := (1 - (t : ℝ)) + (t : ℝ) * c
    have hc : 1 ≤ c := le_max_left _ _
    have hlam : 1 ≤ lam := by have ht0 : 0 ≤ (t : ℝ) := t.2.1; nlinarith
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
    have hH : (1 - (t : ℝ)) • z + (t : ℝ) • ρ₀ z = y₀ + lam • (z - y₀) :=
      PiLp.ext fun i => by
        change (1 - (t : ℝ)) * z i + (t : ℝ) * (y₀ i + c * (z i - y₀ i)) = y₀ i + lam * (z i - y₀ i)
        dsimp only [lam]; ring
    have hz_eq : z = (1 - lam⁻¹) • y₀ + lam⁻¹ • ((1 - (t : ℝ)) • z + (t : ℝ) • ρ₀ z) :=
      PiLp.ext fun i => by
        rw [hH]; change z i = (1 - lam⁻¹) * y₀ i + lam⁻¹ * (y₀ i + lam * (z i - y₀ i))
        field_simp [hlam_pos.ne']; ring
    exact hz (hz_eq ▸ hSconv hyS hmem (sub_nonneg.mpr (inv_le_one_of_one_le₀ hlam)) (inv_nonneg.mpr hlam_pos.le) (sub_add_cancel 1 lam⁻¹))
  have hretract_iso : ∀ {S : Set (EuclideanSpace ℝ (Fin d))} (hSconv : Convex ℝ S) (hyS : y₀ ∈ S) (hBS : (Bᶜ : Set _) ⊆ Sᶜ) (m : ℕ),
      Function.Bijective (intTopHomologyMap (⟨fun a => ⟨a.1, hBS a.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥(Bᶜ : Set _), ↥(Sᶜ : Set _))) m) := by
    intro S hSconv hyS hBS m
    have hne : ∀ z : ↥(Sᶜ : Set _), z.1 ≠ y₀ := fun z h => z.2 (h ▸ hyS)
    have hcontρ : Continuous (fun z : ↥(Sᶜ : Set _) => ρ₀ z.1) :=
      continuous_const.add ((continuous_const.max (continuous_const.div (continuous_subtype_val.sub continuous_const).norm
        (fun z => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne z))))).smul (continuous_subtype_val.sub continuous_const))
    let r : C(↥(Sᶜ : Set _), ↥(Bᶜ : Set _)) := ⟨fun z => ⟨ρ₀ z.1, hρ₀_mem z.1 (hne z)⟩, hcontρ.subtype_mk _⟩
    let i : C(↥(Bᶜ : Set _), ↥(Sᶜ : Set _)) := ⟨fun a => ⟨a.1, hBS a.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hri : r.comp i = ContinuousMap.id _ := ContinuousMap.ext fun z => Subtype.ext (hρ₀_eq z.1 z.2)
    have hir : ContinuousMap.Homotopy (ContinuousMap.id _) (i.comp r) :=
      { toFun := fun p => ⟨(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • ρ₀ p.2.1, hray hSconv hyS p.1 p.2.1 p.2.2⟩
        continuous_toFun := (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (continuous_subtype_val.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul (hcontρ.comp continuous_snd))).subtype_mk _
        map_zero_left := fun z => Subtype.ext (by simp)
        map_one_left := fun z => Subtype.ext (by simp [i, r]) }
    exact intTopHomologyMap_bijective_of_homotopyEquiv i r (by rw [hri]; exact ContinuousMap.Homotopy.refl _) hir.symm m
  refine intTopRelHomologyMap_bijective_of_subspace_iso hKpt (fun m => ?_) k
  have h1 := hretract_iso hKconv hy₀ hBK m
  have h2 := hretract_iso (convex_singleton y₀) (Set.mem_singleton y₀) (hBK.trans hKpt) m
  let iK : C(↥(Kᶜ : Set _), ↥({y₀}ᶜ : Set _)) := ⟨fun a => ⟨a.1, hKpt a.2⟩, continuous_subtype_val.subtype_mk _⟩
  let iB : C(↥(Bᶜ : Set _), ↥(Kᶜ : Set _)) := ⟨fun a => ⟨a.1, hBK a.2⟩, continuous_subtype_val.subtype_mk _⟩
  let iB0 : C(↥(Bᶜ : Set _), ↥({y₀}ᶜ : Set _)) := ⟨fun a => ⟨a.1, (hBK.trans hKpt) a.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hcomp : (intTopHomologyMap iK m : _ → _) ∘ (intTopHomologyMap iB m : _ → _) = intTopHomologyMap iB0 m :=
    funext fun x => Quotient.inductionOn' x fun z => congrArg (intHomologyMk _ m) (Subtype.ext (by
      change intChainMap (topSSetMap iK) m (intChainMap (topSSetMap iB) m z.1) = intChainMap (topSSetMap iB0) m z.1
      rw [← intChainMap_comp]; rfl))
  rw [← hcomp] at h2
  exact (Function.Bijective.of_comp_iff (intTopHomologyMap iK m) h1).mp h2

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
