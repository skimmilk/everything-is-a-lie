/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.ProjectiveBundleLerayHirsch

/-!
# Local Restriction of the Projective Bundle Hyperplane Class over `ℤ`

Proves `intTopCohomology_zero_eq_zero_of_pointwise`, `intRelCohomology_eq_zero_of_finite_triv_cover`,
and `projBundleClass_restrict_triv`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
private lemma intTopCohomologyMap_comp_eq_pbr {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopCohomology Z k) :
    intTopCohomologyMap f k (intTopCohomologyMap g k x) = intTopCohomologyMap h k x :=
  Quotient.inductionOn' x fun α => congrArg (intCohomologyMk _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

private lemma intTopRelCohomologyMap_comp_eq_pbr {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)}
    {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C}
    (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopRelCohomology Z C k) :
    intTopRelCohomologyMap f hf k (intTopRelCohomologyMap g hg k x) = intTopRelCohomologyMap h hh k x :=
  Quotient.inductionOn' x fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

private lemma intTopRelCohomologyMap_intCupRelRight_pbr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) {p q : ℕ}
    (x : IntTopCohomology Y p) (u : IntTopRelCohomology Y B q) :
    intTopRelCohomologyMap f hf (p + q) (intCupRelRight (topSSet Y) (subspaceSubcomplex Y B) x u) =
      intCupRelRight (topSSet X) (subspaceSubcomplex X A) (intTopCohomologyMap f p x) (intTopRelCohomologyMap f hf q u) :=
  intRelCohomologyMap_intCupRelRight (topSSetMap f)
    (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hf (hσ ⟨t, rfl⟩)) x u

/-! ### 1. Pointwise `H^0` Vanishing and Finite-Cover Fiberwise Vanishing -/
/-- A degree-0 integral cohomology class that vanishes at every point is zero. -/
theorem intTopCohomology_zero_eq_zero_of_pointwise {X : Type} [TopologicalSpace X]
    (x : IntTopCohomology X 0)
    (hpt : ∀ p : X, intTopCohomologyMap (⟨fun _ : PUnit => p, continuous_const⟩ : C(PUnit, X)) 0 x = 0) :
    x = 0 := by
  refine Quotient.inductionOn' x (fun α => ?_) hpt
  intro hα
  have hα0 : α = 0 := by
    apply Subtype.ext; funext σ
    let fσ := (TopCat.of X).toSSetObjEquiv (op ⦋0⦌) σ
    let p : X := fσ (stdSimplexVertex 0)
    have hp0 : (intCoboundaries (topSSet PUnit) 0).mkQ
        (((intCochainMap (topSSetMap (⟨fun _ : PUnit => p, continuous_const⟩ : C(PUnit, X))) 0).restrict _) α) = 0 := hα p
    have hmem : (((intCochainMap (topSSetMap (⟨fun _ : PUnit => p, continuous_const⟩ : C(PUnit, X))) 0).restrict _) α) ∈
        intCoboundaries (topSSet PUnit) 0 := (Submodule.Quotient.mk_eq_zero _).mp hp0
    have hzero : (((intCochainMap (topSSetMap (⟨fun _ : PUnit => p, continuous_const⟩ : C(PUnit, X))) 0).restrict _) α) = 0 := hmem
    have hval := congrFun (congrArg Subtype.val hzero)
      (((TopCat.of PUnit).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ PUnit.unit))
    have hσ_eq : (topSSetMap (⟨fun _ : PUnit => p, continuous_const⟩ : C(PUnit, X))).app (op ⦋0⦌)
        (((TopCat.of PUnit).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ PUnit.unit)) = σ := by
      apply ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).injective; ext t
      have ht : t = stdSimplexVertex 0 := Subsingleton.elim t _
      subst ht; rfl
    simpa [intCochainMap, hσ_eq] using hval
  change intCohomologyMk (topSSet X) 0 α = 0
  rw [hα0, map_zero]

/-- If a relative cohomology class `δ ∈ H^d(EP, A; ℤ)` over a bundle `π : EP → P` with a finite
open trivializing cover vanishes on every fiber `p : P`, then `δ = 0`. -/
theorem intRelCohomology_eq_zero_of_finite_triv_cover {P EP : Type} [TopologicalSpace P] [TopologicalSpace EP]
    (π : C(EP, P)) (A : Set EP) {d m : ℕ}
    (V : Fin m → Set P) (hV_open : ∀ j, IsOpen (V j)) (hV_cov : (⋃ j, V j) = Set.univ)
    (eV : ∀ j, ↥(π ⁻¹' V j) ≃ₜ ↥(V j) × (Fin d → ℝ))
    (heV_proj : ∀ j (x : ↥(π ⁻¹' V j)), ((eV j x).1 : P) = π x.1)
    (heV_nz : ∀ j (x : ↥(π ⁻¹' V j)), x.1 ∈ A ↔ (eV j x).2 ∈ finNonzero d)
    (δ : IntTopRelCohomology EP A d)
    (hfiber : ∀ (j : Fin m) (p : ↥(V j)),
      intTopRelCohomologyMap (A := finNonzero d) (B := A)
        ⟨fun v => ((eV j).symm (p, v)).1, continuous_subtype_val.comp ((eV j).symm.continuous.comp (continuous_const.prodMk continuous_id))⟩
        (fun v hv => (heV_nz j ((eV j).symm (p, v))).mpr (by rw [(eV j).apply_symm_apply]; exact hv)) d δ = 0) :
    δ = 0 := by
  have htriv_sub : ∀ (j : Fin m) (W : Set P) (hWV : W ⊆ V j),
      (∀ k < d, Subsingleton (IntTopRelCohomology ↥(π ⁻¹' W) (Subtype.val ⁻¹' A) k)) ∧
      (∀ (u : IntTopRelCohomology ↥(π ⁻¹' W) (Subtype.val ⁻¹' A) d),
        (∀ p : ↥W, intTopRelCohomologyMap (A := finNonzero d) (B := Subtype.val ⁻¹' A)
          (⟨fun v => ⟨((eV j).symm (⟨p.1, hWV p.2⟩, v)).1, by
            change π (((eV j).symm (⟨p.1, hWV p.2⟩, v)).1) ∈ W
            rw [← heV_proj j, (eV j).apply_symm_apply]; exact p.2⟩,
            (continuous_subtype_val.comp ((eV j).symm.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk
              (fun v => by change π (((eV j).symm (⟨p.1, hWV p.2⟩, v)).1) ∈ W; rw [← heV_proj j, (eV j).apply_symm_apply]; exact p.2)⟩ :
            C(Fin d → ℝ, ↥(π ⁻¹' W)))
          (fun v hv => (heV_nz j ((eV j).symm (⟨p.1, hWV p.2⟩, v))).mpr (by rw [(eV j).apply_symm_apply]; exact hv)) d u = 0) →
        u = 0) := by
    intro j W hWV
    let eW : ↥(π ⁻¹' W) ≃ₜ ↥W × (Fin d → ℝ) :=
      { toFun := fun x => (⟨π x.1, x.2⟩, (eV j ⟨x.1, hWV x.2⟩).2)
        invFun := fun ⟨p, v⟩ => ⟨((eV j).symm (⟨p.1, hWV p.2⟩, v)).1, by
          change π (((eV j).symm (⟨p.1, hWV p.2⟩, v)).1) ∈ W
          rw [← heV_proj j, (eV j).apply_symm_apply]; exact p.2⟩
        left_inv := fun x => Subtype.ext (by
          have hp : (⟨π x.1, hWV x.2⟩ : ↥(V j)) = (eV j ⟨x.1, hWV x.2⟩).1 := Subtype.ext (heV_proj j ⟨x.1, hWV x.2⟩).symm
          have hpair : (⟨π x.1, hWV x.2⟩, (eV j ⟨x.1, hWV x.2⟩).2) = eV j ⟨x.1, hWV x.2⟩ := Prod.ext hp rfl
          change ((eV j).symm (⟨π x.1, hWV x.2⟩, (eV j ⟨x.1, hWV x.2⟩).2)).1 = x.1
          rw [hpair, (eV j).symm_apply_apply])
        right_inv := fun ⟨p, v⟩ => Prod.ext (Subtype.ext (by
          change π (((eV j).symm (⟨p.1, hWV p.2⟩, v)).1) = p.1
          rw [← heV_proj j, (eV j).apply_symm_apply])) (by
          change (eV j ((eV j).symm (⟨p.1, hWV p.2⟩, v))).2 = v
          rw [(eV j).apply_symm_apply])
        continuous_toFun := ((π.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp ((eV j).continuous.comp (continuous_subtype_val.subtype_mk _)))
        continuous_invFun := (continuous_subtype_val.comp ((eV j).symm.continuous.comp
          (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd))).subtype_mk _ }
    have heW_nz : ∀ x : ↥(π ⁻¹' W), x ∈ (Subtype.val ⁻¹' A : Set ↥(π ⁻¹' W)) ↔ eW x ∈ (Set.univ ×ˢ finNonzero d : Set (↥W × (Fin d → ℝ))) :=
      fun x => by simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]; exact heV_nz j ⟨x.1, hWV x.2⟩
    let eIso (k : ℕ) := intTopPairHomeomorphEquiv eW heW_nz k
    refine ⟨fun k hk => (eIso k).toEquiv.subsingleton_congr.mp (intTrivialBundle_relCohomology_lt_subsingleton ↥W d k hk), fun u hu => ?_⟩
    obtain ⟨x, hx⟩ := (intTrivialBundleThomIso ↥W d 0).surjective
      (intRelCohomologyCast (topSSet _) (subspaceSubcomplex _ (Set.univ ×ˢ finNonzero d)) (Nat.zero_add d).symm ((eIso d).symm u))
    have hx0 : x = 0 := by
      apply intTopCohomology_zero_eq_zero_of_pointwise
      intro p
      have hfib_p : intTrivialBundleThomIso PUnit d 0 (intTopCohomologyMap ⟨fun _ : PUnit => p, continuous_const⟩ 0 x) = 0 := by
        let iP : C(PUnit × (Fin d → ℝ), ↥W × (Fin d → ℝ)) := ⟨fun q => (p, q.2), continuous_const.prodMk continuous_snd⟩
        have hcup : intTrivialBundleThomIso PUnit d 0 (intTopCohomologyMap ⟨fun _ : PUnit => p, continuous_const⟩ 0 x) =
            intTopRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := Set.univ ×ˢ finNonzero d) iP
              (fun _ h => ⟨trivial, h.2⟩) (0 + d) (intTrivialBundleThomIso ↥W d 0 x) := by
          change intCupRelRight (topSSet (PUnit × (Fin d → ℝ))) (subspaceSubcomplex _ (Set.univ ×ˢ finNonzero d))
              (intTopCohomologyMap (⟨Prod.fst, continuous_fst⟩ : C(PUnit × (Fin d → ℝ), PUnit)) 0
                (intTopCohomologyMap (⟨fun _ : PUnit => p, continuous_const⟩ : C(PUnit, ↥W)) 0 x))
              (intTopRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := finNonzero d)
                (⟨Prod.snd, continuous_snd⟩ : C(PUnit × (Fin d → ℝ), Fin d → ℝ)) (fun _ h => h.2) d (intStdThomClass d)) = _
          refine Eq.trans ?_ (intTopRelCohomologyMap_intCupRelRight_pbr (A := Set.univ ×ˢ finNonzero d) (B := Set.univ ×ˢ finNonzero d)
            iP (fun _ h => ⟨trivial, h.2⟩)
            (intTopCohomologyMap (⟨Prod.fst, continuous_fst⟩ : C(↥W × (Fin d → ℝ), ↥W)) 0 x)
            (intTopRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := finNonzero d)
              (⟨Prod.snd, continuous_snd⟩ : C(↥W × (Fin d → ℝ), Fin d → ℝ)) (fun _ h => h.2) d (intStdThomClass d))).symm
          have h1 : intTopCohomologyMap (⟨Prod.fst, continuous_fst⟩ : C(PUnit × (Fin d → ℝ), PUnit)) 0
              (intTopCohomologyMap (⟨fun _ : PUnit => p, continuous_const⟩ : C(PUnit, ↥W)) 0 x) =
              intTopCohomologyMap iP 0 (intTopCohomologyMap (⟨Prod.fst, continuous_fst⟩ : C(↥W × (Fin d → ℝ), ↥W)) 0 x) :=
            (intTopCohomologyMap_comp_eq_pbr (f := (⟨Prod.fst, continuous_fst⟩ : C(PUnit × (Fin d → ℝ), PUnit)))
              (g := (⟨fun _ : PUnit => p, continuous_const⟩ : C(PUnit, ↥W)))
              (h := (⟨fun _ : PUnit × (Fin d → ℝ) => p, continuous_const⟩ : C(PUnit × (Fin d → ℝ), ↥W))) (fun _ => rfl) 0 x).trans
              (intTopCohomologyMap_comp_eq_pbr (f := iP) (g := (⟨Prod.fst, continuous_fst⟩ : C(↥W × (Fin d → ℝ), ↥W)))
                (h := (⟨fun _ : PUnit × (Fin d → ℝ) => p, continuous_const⟩ : C(PUnit × (Fin d → ℝ), ↥W))) (fun _ => rfl) 0 x).symm
          have h2 : intTopRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := finNonzero d)
              (⟨Prod.snd, continuous_snd⟩ : C(PUnit × (Fin d → ℝ), Fin d → ℝ)) (fun _ h => h.2) d (intStdThomClass d) =
              intTopRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := Set.univ ×ˢ finNonzero d) iP (fun _ h => ⟨trivial, h.2⟩) d
                (intTopRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := finNonzero d)
                  (⟨Prod.snd, continuous_snd⟩ : C(↥W × (Fin d → ℝ), Fin d → ℝ)) (fun _ h => h.2) d (intStdThomClass d)) :=
            (intTopRelCohomologyMap_comp_eq_pbr (A := Set.univ ×ˢ finNonzero d) (B := Set.univ ×ˢ finNonzero d) (C := finNonzero d)
              (f := iP) (g := (⟨Prod.snd, continuous_snd⟩ : C(↥W × (Fin d → ℝ), Fin d → ℝ)))
              (h := (⟨Prod.snd, continuous_snd⟩ : C(PUnit × (Fin d → ℝ), Fin d → ℝ)))
              (hf := fun _ h => ⟨trivial, h.2⟩) (hg := fun _ h => h.2)
              (hh := fun _ h => h.2) (fun _ => rfl) d (intStdThomClass d)).symm
          rw [h1, h2]
        rw [hcup, hx]
        let eP : C(PUnit × (Fin d → ℝ), Fin d → ℝ) := ⟨Prod.snd, continuous_snd⟩
        let jP : C(Fin d → ℝ, ↥(π ⁻¹' W)) :=
          ⟨fun v => eW.symm (p, v), eW.symm.continuous.comp (continuous_const.prodMk continuous_id)⟩
        have hcast : ∀ {a b : ℕ} (h : a = b) (z : IntTopRelCohomology (↥W × (Fin d → ℝ)) (Set.univ ×ˢ finNonzero d) a),
            intTopRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := Set.univ ×ˢ finNonzero d) iP (fun _ h => ⟨trivial, h.2⟩) b
              (intRelCohomologyCast (topSSet _) (subspaceSubcomplex _ (Set.univ ×ˢ finNonzero d)) h z) =
            intRelCohomologyCast (topSSet _) (subspaceSubcomplex _ (Set.univ ×ˢ finNonzero d)) h
              (intTopRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := Set.univ ×ˢ finNonzero d) iP (fun _ h => ⟨trivial, h.2⟩) a z) := by
          rintro _ _ rfl _; rfl
        rw [hcast]
        have hcomp0 : intTopRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := Set.univ ×ˢ finNonzero d) iP
            (fun _ h => ⟨trivial, h.2⟩) d ((eIso d).symm u) =
            intTopRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := finNonzero d) eP (fun _ h => h.2) d
              (intTopRelCohomologyMap (A := finNonzero d) (B := Subtype.val ⁻¹' A) jP
                (fun v hv => (heW_nz (eW.symm (p, v))).mpr (by rw [eW.apply_symm_apply]; exact ⟨trivial, hv⟩)) d u) := by
          have hsymm : (eIso d).symm u = intTopRelCohomologyMap ⟨eW.symm, eW.symm.continuous⟩
              (fun q hq => (heW_nz (eW.symm q)).mpr (by rw [eW.apply_symm_apply]; exact hq)) d u :=
            Quotient.inductionOn' u fun _ => rfl
          rw [hsymm]
          exact (intTopRelCohomologyMap_comp_eq_pbr (h := jP.comp eP) (hh := fun q hq => (heW_nz (eW.symm (p, q.2))).mpr (by rw [eW.apply_symm_apply]; exact ⟨trivial, hq.2⟩)) (fun _ => rfl) d u).trans
            (intTopRelCohomologyMap_comp_eq_pbr (h := jP.comp eP) (hh := fun q hq => (heW_nz (eW.symm (p, q.2))).mpr (by rw [eW.apply_symm_apply]; exact ⟨trivial, hq.2⟩)) (fun _ => rfl) d u).symm
        rw [hcomp0]
        have hjp0 : intTopRelCohomologyMap (A := finNonzero d) (B := Subtype.val ⁻¹' A) jP
            (fun v hv => (heW_nz (eW.symm (p, v))).mpr (by rw [eW.apply_symm_apply]; exact ⟨trivial, hv⟩)) d u = 0 := hu p
        exact (congrArg (intRelCohomologyCast (topSSet _) (subspaceSubcomplex _ (Set.univ ×ˢ finNonzero d)) (Nat.zero_add d).symm)
          ((congrArg (intTopRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := finNonzero d) eP (fun _ h => h.2) d) hjp0).trans
            (map_zero _))).trans (map_zero _)
      exact (intTrivialBundleThomIso PUnit d 0).injective (hfib_p.trans (map_zero _).symm)
    rw [hx0, map_zero] at hx
    have hsym0 : (eIso d).symm u = 0 := (intRelCohomologyCast _ _ (Nat.zero_add d).symm).injective (hx.symm.trans (map_zero _).symm)
    exact (eIso d).symm.injective (hsym0.trans (map_zero _).symm)
  -- Induction on `k ≤ m` for `S k := ⋃ j < k, V j`
  let S (k : ℕ) : Set P := ⋃ (j : Fin m) (_ : j.1 < k), V j
  have hS_open : ∀ k, IsOpen (S k) := fun k => isOpen_iUnion fun j => isOpen_iUnion fun _ => hV_open j
  have hS_van : ∀ k ≤ m,
      intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (B := A)
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(π ⁻¹' S k), EP)) (fun _ h => h) d δ = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hempty : IsEmpty ↥(π ⁻¹' S 0) := ⟨fun x => by simp [S] at x; exact x.2⟩
      have : Subsingleton (IntTopRelCohomology ↥(π ⁻¹' S 0) (Subtype.val ⁻¹' A) d) :=
        ⟨fun a b => Quotient.inductionOn₂' a b fun α β => congrArg (intRelCohomologyMk _ _ d)
          (Subtype.ext (funext fun σ => False.elim (hempty.false (((TopCat.of ↥(π ⁻¹' S 0)).toSSetObjEquiv (op ⦋d⦌) σ) (stdSimplexVertex 0)))))⟩
      exact Subsingleton.elim _ 0
    | succ k ih =>
      intro hk
      let j : Fin m := ⟨k, hk⟩
      have hSk1 : S (k + 1) = S k ∪ V j := by
        ext p; simp only [S, Set.mem_iUnion, Set.mem_union]
        exact ⟨fun ⟨i, hi, hmem⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (fun h => Or.inl ⟨i, h, hmem⟩)
          (fun h => Or.inr (by have hij : i = j := Fin.ext h; rw [hij] at hmem; exact hmem)),
          fun h => h.elim (fun ⟨i, hi, hmem⟩ => ⟨i, Nat.lt_succ_of_lt hi, hmem⟩) (fun hmem => ⟨j, Nat.lt_succ_self k, hmem⟩)⟩
      let Y := ↥(π ⁻¹' S (k + 1))
      let PE : Set Y := {x | π x.1 ∈ S k}
      let QE : Set Y := {x | π x.1 ∈ V j}
      have hPE : IsOpen PE := (hS_open k).preimage (π.continuous.comp continuous_subtype_val)
      have hQE : IsOpen QE := (hV_open j).preimage (π.continuous.comp continuous_subtype_val)
      have hPQE : PE ∪ QE = Set.univ := by
        ext x; simp only [PE, QE, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (Set.ext_iff.mp hSk1 (π x.1)).mp x.2
      have hRestr_inj : Function.Injective (intMvRestr (P := PE) (Q := QE) (Subtype.val ⁻¹' A) d) := by
        cases d with
        | zero => exact intMvRestr_zero_inj hPE hQE hPQE _
        | succ d' =>
          let eInt : ↥(PE ∩ QE) ≃ₜ ↥(π ⁻¹' (S k ∩ V j)) :=
            { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, hSk1 ▸ Or.inl x.2.1⟩, x.2⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl,
              continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _,
              continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
          have heInt_nz : ∀ x : ↥(PE ∩ QE), x ∈ (Subtype.val ⁻¹' (Subtype.val ⁻¹' A) : Set ↥(PE ∩ QE)) ↔
              eInt x ∈ (Subtype.val ⁻¹' A : Set ↥(π ⁻¹' (S k ∩ V j))) := fun _ => Iff.rfl
          have : Subsingleton (IntTopRelCohomology ↥(PE ∩ QE) (Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) d') :=
            (intTopPairHomeomorphEquiv eInt heInt_nz d').toEquiv.subsingleton_congr.mp
              ((htriv_sub j (S k ∩ V j) Set.inter_subset_right).1 d' (Nat.lt_succ_self d'))
          intro a b hab
          have hker : a - b ∈ LinearMap.ker (intMvRestr (P := PE) (Q := QE) (Subtype.val ⁻¹' A) (d' + 1)) := by
            rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hab
          rw [intMv_exact_at_union hPE hQE hPQE _ d'] at hker
          rcases hker with ⟨z, hz⟩; rw [Subsingleton.elim z 0, map_zero] at hz; exact sub_eq_zero.mp hz.symm
      apply hRestr_inj; rw [map_zero]; refine Prod.ext ?_ ?_
      · let fP : C(↥PE, ↥(π ⁻¹' S k)) := ⟨fun x => ⟨x.1.1, x.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
        let gP : C(↥PE, EP) := ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩
        have hcomp : intTopRelCohomologyMap (A := Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) (B := Subtype.val ⁻¹' A)
            (intMvInclP (P := PE)) (fun _ h => h) d
            (intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (B := A) (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, EP)) (fun _ h => h) d δ) =
            intTopRelCohomologyMap (A := Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) (B := Subtype.val ⁻¹' A) fP (fun _ h => h) d
              (intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (B := A) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(π ⁻¹' S k), EP)) (fun _ h => h) d δ) :=
          (intTopRelCohomologyMap_comp_eq_pbr (h := gP) (hh := fun _ h => h) (fun _ => rfl) d δ).trans
            (intTopRelCohomologyMap_comp_eq_pbr (h := gP) (hh := fun _ h => h) (fun _ => rfl) d δ).symm
        exact hcomp.trans (by rw [ih (Nat.le_of_succ_le hk), map_zero]; rfl)
      · let fQ : C(↥QE, ↥(π ⁻¹' V j)) := ⟨fun x => ⟨x.1.1, x.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
        let gQ : C(↥QE, EP) := ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩
        have hcomp : intTopRelCohomologyMap (A := Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) (B := Subtype.val ⁻¹' A)
            (intMvInclQ (Q := QE)) (fun _ h => h) d
            (intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (B := A) (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, EP)) (fun _ h => h) d δ) =
            intTopRelCohomologyMap (A := Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) (B := Subtype.val ⁻¹' A) fQ (fun _ h => h) d
              (intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (B := A) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(π ⁻¹' V j), EP)) (fun _ h => h) d δ) :=
          (intTopRelCohomologyMap_comp_eq_pbr (h := gQ) (hh := fun _ h => h) (fun _ => rfl) d δ).trans
            (intTopRelCohomologyMap_comp_eq_pbr (h := gQ) (hh := fun _ h => h) (fun _ => rfl) d δ).symm
        have hQj0 : intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) (B := A)
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(π ⁻¹' V j), EP)) (fun _ h => h) d δ = 0 :=
          (htriv_sub j (V j) subset_rfl).2 _ fun p =>
            (intTopRelCohomologyMap_comp_eq_pbr (fun _ => rfl) d δ).trans (hfiber j p)
        exact hcomp.trans (by rw [hQj0, map_zero]; rfl)
  have hSm : S m = Set.univ := by
    rw [← hV_cov]; ext p; simp only [S, Set.mem_iUnion]; exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, j.2, h⟩⟩
  let eU : EP ≃ₜ ↥(π ⁻¹' S m) :=
    { toFun := fun x => ⟨x, hSm ▸ Set.mem_univ _⟩, invFun := Subtype.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := continuous_id.subtype_mk _, continuous_invFun := continuous_subtype_val }
  have hfin : intTopRelCohomologyMap ⟨eU, eU.continuous⟩ (fun _ h => h) d
      (intTopRelCohomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(π ⁻¹' S m), EP)) (fun _ h => h) d δ) = δ :=
    (intTopRelCohomologyMap_comp_eq_pbr (h := ContinuousMap.id EP) (hh := fun _ h => h) (fun _ => rfl) d δ).trans
      (Quotient.inductionOn' δ fun _ => rfl)
  rw [← hfin, hS_van m (le_refl _), map_zero]

/-! ### 2. Local Restriction of `projBundleClass` over Any Trivialization -/

/-- Over any open subset `U ⊆ t.baseSet` of a complex trivialization `t`, the hyperplane class
`projBundleClass E eF ∈ H^2(ℙ(E); ℤ)` restricts along `projBundleLocalHomeo eF t` to
`(pr₂ ∘ projBundleLocalHomeo eF t)^* (cpHyperplaneClass n)`. -/
theorem projBundleClass_restrict_triv {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {n : ℕ} (eF : F ≃L[ℂ] (Fin (n + 1) → ℂ))
    (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)) [t.IsLinear ℂ]
    (U : Set B) (hU_sub : U ⊆ t.baseSet) :
    intTopCohomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(projBundleProj F E ⁻¹' U), ComplexProjBundle F E)) 2
      (projBundleClass E eF) =
    intTopCohomologyMap ⟨fun p : ↥(projBundleProj F E ⁻¹' U) => (projBundleLocalHomeo eF t ⟨p.1, hU_sub p.2⟩).2,
      continuous_snd.comp ((projBundleLocalHomeo eF t).continuous.comp (continuous_subtype_val.subtype_mk _))⟩ 2
      (cpHyperplaneClass n) := by
  have := compactSpace_complexProjBundle (E := E) eF; let _ := instFiberBundleTautLine E eF
  have := instVectorBundleComplexTautLine E eF; have := instVectorBundleRealTautLine E eF
  let _ := instFiberBundleTautLine (cpTrivBundle (n + 1)) (ContinuousLinearEquiv.refl ℂ (Fin (n + 1) → ℂ))
  have := instVectorBundleComplexTautLine (cpTrivBundle (n + 1)) (ContinuousLinearEquiv.refl ℂ (Fin (n + 1) → ℂ))
  have := instVectorBundleRealTautLine (cpTrivBundle (n + 1)) (ContinuousLinearEquiv.refl ℂ (Fin (n + 1) → ℂ))
  have := compactSpace_complexProjBundle (E := cpTrivBundle (n + 1)) (ContinuousLinearEquiv.refl ℂ (Fin (n + 1) → ℂ))
  let P := ↥(projBundleProj F E ⁻¹' U)
  let πL : C(Bundle.TotalSpace ℂ (TautLineBundle F E), ComplexProjBundle F E) := ⟨Bundle.TotalSpace.proj, continuous_proj ℂ (TautLineBundle F E)⟩
  let EP := ↥(πL ⁻¹' (projBundleProj F E ⁻¹' U))
  let πEP : C(EP, P) := ⟨fun x => ⟨x.1.1, x.2⟩, (πL.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let A_E : Set (Bundle.TotalSpace ℂ (TautLineBundle F E)) := nonzeroSet ℂ (TautLineBundle F E); let A_EP : Set EP := Subtype.val ⁻¹' A_E
  let f2 : C(P, ComplexProjSpace (n + 1)) :=
    ⟨fun p => (projBundleLocalHomeo eF t ⟨p.1, hU_sub p.2⟩).2,
      continuous_snd.comp ((projBundleLocalHomeo eF t).continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  let fB : C(P, ComplexProjBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))) :=
    (⟨cpSpaceHomeoBundle (n + 1), (cpSpaceHomeoBundle (n + 1)).continuous⟩ : C(_, _)).comp f2
  have hloc_snd : ∀ (q : {q : Bundle.TotalSpace F E // q.2 ≠ 0}) (hq : q.1.1 ∈ t.baseSet) (hqt : eF (t q.1).2 ≠ 0),
      (projBundleLocalHomeo eF t ⟨Quotient.mk (complexProjBundleSetoid F E) q, hq⟩).2 =
        Quotient.mk (complexProjSetoid (n + 1)) ⟨eF (t q.1).2, hqt⟩ := fun q hq hqt => by
    let ℓ : ComplexProjBundle F E := Quotient.mk (complexProjBundleSetoid F E) q
    rcases Quotient.exact (Quotient.out_eq ℓ) with ⟨u, hu⟩
    have hb_eq : ℓ.out.1.1 = q.1.1 := (Bundle.TotalSpace.ext_iff.mp hu).1
    have huv : (u : ℂ) • (t ℓ.out.1).2 = (t q.1).2 := by
      generalize h_out : ℓ.out = p' at hb_eq hu ⊢
      rcases p' with ⟨⟨b', v'⟩, _⟩; rcases q with ⟨⟨b, v⟩, _⟩
      dsimp only at hb_eq; subst hb_eq
      have h1 : u • v' = v := eq_of_heq (Bundle.TotalSpace.ext_iff.mp hu).2
      rw [Units.smul_def] at h1
      change (u : ℂ) • t.linearEquivAt ℂ b' hq v' = t.linearEquivAt ℂ b' hq v; rw [← map_smul, h1]
    exact Quotient.sound ⟨u, by change (u : ℂ) • eF (t ℓ.out.1).2 = eF (t q.1).2; rw [← map_smul, huv]⟩
  have hΦ_mem : ∀ x : EP, eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E x.1.1) x.1.2.1)).2 ∈
      tautLineSubmodule (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)) (fB (πEP x)) := fun x => by
    rcases x with ⟨⟨ℓ, ⟨w, hw⟩⟩, hℓU⟩
    rcases hw with ⟨⟨⟨b, v⟩, hv⟩, c, hp, hcw⟩
    have hb_eq : b = projBundleProj F E ℓ := congrArg Bundle.TotalSpace.proj hcw
    subst hb_eq
    have hb : projBundleProj F E ℓ ∈ t.baseSet := hU_sub hℓU
    have hcw' : c • v = w := eq_of_heq (Bundle.TotalSpace.ext_iff.mp hcw).2
    have hvt : eF (t ⟨projBundleProj F E ℓ, v⟩).2 ≠ 0 := fun h0 => hv ((t.linearEquivAt ℂ (projBundleProj F E ℓ) hb).injective
      ((eF.injective (h0.trans (map_zero eF).symm)).trans (map_zero _).symm))
    refine ⟨⟨Bundle.TotalSpace.mk' (Fin (n + 1) → ℂ) PUnit.unit (eF (t ⟨projBundleProj F E ℓ, v⟩).2), hvt⟩, c, ?_, ?_⟩
    · change Quotient.mk _ _ = cpSpaceHomeoBundle (n + 1) (projBundleLocalHomeo eF t ⟨ℓ, hU_sub hℓU⟩).2
      have hℓp : (⟨ℓ, hU_sub hℓU⟩ : ↥(projBundleProj F E ⁻¹' t.baseSet)) =
          ⟨Quotient.mk (complexProjBundleSetoid F E) ⟨⟨projBundleProj F E ℓ, v⟩, hv⟩, hb⟩ := Subtype.ext hp.symm
      rw [hℓp, hloc_snd ⟨⟨projBundleProj F E ℓ, v⟩, hv⟩ hb hvt]; rfl
    · refine Bundle.TotalSpace.ext (Subsingleton.elim _ _) (heq_of_eq ?_)
      change c • eF (t ⟨projBundleProj F E ℓ, v⟩).2 = eF (t ⟨projBundleProj F E ℓ, w⟩).2
      have hlin : c • (t ⟨projBundleProj F E ℓ, v⟩).2 = (t ⟨projBundleProj F E ℓ, w⟩).2 := by
        change c • t.linearEquivAt ℂ (projBundleProj F E ℓ) hb v = t.linearEquivAt ℂ (projBundleProj F E ℓ) hb w
        rw [← map_smul, hcw']
      rw [← map_smul, hlin]
  let Φ : C(EP, Bundle.TotalSpace ℂ (TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)))) :=
    ⟨fun x => Bundle.TotalSpace.mk' ℂ (fB (πEP x)) ⟨eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E x.1.1) x.1.2.1)).2, hΦ_mem x⟩, by
      have hemb : IsInducing (tautLineEmbed (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))) := ⟨rfl⟩
      rw [hemb.continuous_iff]
      refine (fB.continuous.comp πEP.continuous).prodMk ?_
      have hsrc : ∀ x : EP, Bundle.TotalSpace.mk' F (projBundleProj F E x.1.1) x.1.2.1 ∈ t.source := fun x => t.mem_source.mpr (hU_sub x.2)
      have hembE : IsInducing (tautLineEmbed F E) := ⟨rfl⟩
      have hcont_val : Continuous fun x : EP => eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E x.1.1) x.1.2.1)).2 :=
        eF.continuous.comp (continuous_snd.comp (t.continuousOn.comp_continuous (continuous_snd.comp (hembE.continuous.comp continuous_subtype_val)) hsrc))
      exact continuous_to_totalSpace_c (F := Fin (n + 1) → ℂ) (E := cpTrivBundle (n + 1)) continuous_const
        (fun x => ⟨Set.univ, isOpen_univ, Set.mem_univ x, by simpa [trivializationAt] using hcont_val⟩)⟩
  have hΦ_nz : Set.MapsTo Φ A_EP (nonzeroSet ℂ (TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)))) := by
    intro x hx h0; apply hx; apply Subtype.ext
    have h1 : eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E x.1.1) x.1.2.1)).2 = 0 := congrArg Subtype.val h0
    have h2 : (t (Bundle.TotalSpace.mk' F (projBundleProj F E x.1.1) x.1.2.1)).2 = 0 := eF.injective (h1.trans (map_zero eF).symm)
    exact (t.linearEquivAt ℂ (projBundleProj F E x.1.1) (hU_sub x.2)).injective (h2.trans (map_zero _).symm)
  let e1 : ℂ ≃L[ℂ] (Fin 1 → ℂ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  let U_E := intThomClassGen (complexBundleOrientation (TautLineBundle F E) e1)
  let U_0 := intThomClassGen (complexBundleOrientation (TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))) e1)
  let δ : IntTopRelCohomology EP A_EP 2 :=
    intTopRelCohomologyMap (A := A_EP) (B := A_E) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) 2 U_E -
    intTopRelCohomologyMap (A := A_EP) (B := nonzeroSet ℂ (TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)))) Φ hΦ_nz 2 U_0
  let V (j : Fin (n + 1)) : Set P := {p | p.1 ∈ tautLinePatch eF t j}
  have hV_open : ∀ j, IsOpen (V j) := fun j => (isOpen_tautLinePatch eF t j).preimage continuous_subtype_val
  have hV_cov : (⋃ j, V j) = Set.univ := by
    ext ⟨ℓ, hℓ⟩; simp only [V, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Quotient.inductionOn' ℓ (fun ⟨⟨b, v⟩, hv⟩ hℓ => by
      have hv_t : eF (t ⟨b, v⟩).2 ≠ 0 := fun h0 => hv ((t.linearEquivAt ℂ b (hU_sub hℓ)).injective
        ((eF.injective (h0.trans (map_zero eF).symm)).trans (map_zero _).symm))
      have hex : ∃ j : Fin (n + 1), eF (t ⟨b, v⟩).2 j ≠ 0 := by by_contra h; push Not at h; exact hv_t (funext h)
      rcases hex with ⟨j, hj⟩
      refine ⟨j, hU_sub hℓ, fun p hp h0 => hj ?_⟩
      rcases Quotient.exact hp with ⟨c, hc⟩
      have hlin2 : (c : ℂ) • (t p.1).2 = (t ⟨b, v⟩).2 := by
        rcases p with ⟨⟨b', w⟩, hw⟩
        have hbb : b' = b := congrArg Bundle.TotalSpace.proj hc
        subst hbb
        have hcw : (c : ℂ) • w = v := eq_of_heq (by simpa [Units.smul_def] using (Bundle.TotalSpace.ext_iff.mp hc).2)
        change (c : ℂ) • t.linearEquivAt ℂ b' (hU_sub hℓ) w = t.linearEquivAt ℂ b' (hU_sub hℓ) v
        rw [← map_smul, hcw]
      have := congrFun (congrArg eF hlin2) j; rw [map_smul, Pi.smul_apply, h0, smul_zero] at this
      exact this.symm) hℓ
  let cToR : ℂ ≃ₜ (Fin 2 → ℝ) := (Homeomorph.funUnique (Fin 1) ℂ).symm.trans (complexHomeoReal2 1)
  have hcToR_nz : ∀ z : ℂ, z ≠ 0 ↔ cToR z ∈ finNonzero 2 := fun z => by
    have h1 : (fun _ : Fin 1 => z) ∈ complexNonzero 1 ↔ cToR z ∈ finNonzero 2 := complexHomeoReal2_nz 1 _
    rw [← h1]; exact ⟨fun hz h0 => hz (congrFun h0 0), fun hz h0 => hz (funext fun _ => h0)⟩
  let eV (j : Fin (n + 1)) : ↥(πEP ⁻¹' V j) ≃ₜ ↥(V j) × (Fin 2 → ℝ) :=
    let tj := tautLineTriv eF t j
    { toFun := fun x => (⟨πEP x.1, x.2⟩, cToR (tj x.1.1).2)
      invFun := fun ⟨p, v⟩ => ⟨⟨Bundle.TotalSpace.mk' ℂ p.1.1 (tj.symm p.1.1 (cToR.symm v)), p.1.2⟩, p.2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by
        have hx_b : x.1.1.1 ∈ tj.baseSet := x.2
        change tj.symm x.1.1.1 (cToR.symm (cToR (tj x.1.1).2)) = x.1.1.2
        rw [cToR.symm_apply_apply]; exact tj.symm_apply_apply_mk hx_b x.1.1.2))))
      right_inv := fun ⟨p, v⟩ => Prod.ext rfl (by
        have hp : p.1.1 ∈ tj.baseSet := p.2
        change cToR (tj (Bundle.TotalSpace.mk' ℂ p.1.1 (tj.symm p.1.1 (cToR.symm v)))).2 = v
        rw [tj.apply_mk_symm hp, cToR.apply_symm_apply])
      continuous_toFun := ((πEP.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
        (cToR.continuous.comp (continuous_snd.comp (tj.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) fun x => x.2)))
      continuous_invFun := ((tj.continuousOn_symm.comp_continuous
        ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          (cToR.symm.continuous.comp continuous_snd)) fun q => ⟨q.1.2, trivial⟩).subtype_mk _).subtype_mk _ }
  have hδ0 : δ = 0 := by
    refine intRelCohomology_eq_zero_of_finite_triv_cover πEP A_EP V hV_open hV_cov eV (fun _ _ => rfl)
      (fun j x => by
        change x.1.1.2 ≠ 0 ↔ cToR (tautLineTriv eF t j x.1.1).2 ∈ finNonzero 2
        rw [← hcToR_nz]
        have := tautLineTriv_isLinear eF t j
        have hx : x.1.1.1 ∈ (tautLineTriv eF t j).baseSet := x.2
        let hlin := (tautLineTriv eF t j).linearEquivAt ℂ x.1.1.1 hx
        have hval : (tautLineTriv eF t j x.1.1).2 = hlin x.1.1.2 :=
          ((tautLineTriv eF t j).linearEquivAt_apply (R := ℂ) x.1.1.1 hx x.1.1.2).symm
        rw [hval]
        exact ⟨fun h h0 => h (hlin.injective (h0.trans (map_zero hlin).symm)),
          fun h h0 => h (by rw [h0, map_zero])⟩) δ ?_
    intro j p
    rw [map_sub, sub_eq_zero]
    let tj := tautLineTriv eF t j
    have := tautLineTriv_isLinear eF t j
    have hp_b : p.1.1 ∈ tj.baseSet := p.2
    let ψ : (Fin 1 → ℂ) ≃ₗ[ℂ] TautLineBundle F E p.1.1 :=
      (LinearEquiv.funUnique (Fin 1) ℂ ℂ).trans (tj.linearEquivAt ℂ p.1.1 hp_b).symm
    let ψΦ : (Fin 1 → ℂ) ≃ₗ[ℂ] TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)) (fB p.1) :=
      ψ.trans
        { toFun := fun w => ⟨eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E p.1.1) w.1)).2, hΦ_mem ⟨⟨p.1.1, w⟩, p.1.2⟩⟩
          map_add' := fun w₁ w₂ => Subtype.ext (by
            change eF (t.linearEquivAt ℂ (projBundleProj F E p.1.1) (hU_sub p.1.2) (w₁.1 + w₂.1)) =
              eF (t.linearEquivAt ℂ (projBundleProj F E p.1.1) (hU_sub p.1.2) w₁.1) +
                eF (t.linearEquivAt ℂ (projBundleProj F E p.1.1) (hU_sub p.1.2) w₂.1)
            rw [map_add, map_add])
          map_smul' := fun c w => Subtype.ext (by
            change eF (t.linearEquivAt ℂ (projBundleProj F E p.1.1) (hU_sub p.1.2) (c • w.1)) =
              c • eF (t.linearEquivAt ℂ (projBundleProj F E p.1.1) (hU_sub p.1.2) w.1)
            rw [map_smul, map_smul])
          invFun := fun y => tj.symm p.1.1 (y.1 j)
          left_inv := fun w => tj.symm_apply_apply_mk hp_b w
          right_inv := fun y => Subtype.ext (by
            have h1 : (tj (Bundle.TotalSpace.mk' ℂ p.1.1 (tj.symm p.1.1 (y.1 j)))).2 = y.1 j :=
              congrArg Prod.snd (tj.apply_mk_symm hp_b (y.1 j))
            rcases y.2 with ⟨q, a, hq_eq, ha⟩
            rcases hΦ_mem ⟨⟨p.1.1, tj.symm p.1.1 (y.1 j)⟩, p.1.2⟩ with ⟨q', b, hq'_eq, hb⟩
            rcases Quotient.exact (hq_eq.trans hq'_eq.symm) with ⟨u, hu⟩
            have ha' : a • q.1.2 = y.1 := eq_of_heq (Bundle.TotalSpace.ext_iff.mp ha).2
            have hb' : b • q'.1.2 = eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E p.1.1) (tj.symm p.1.1 (y.1 j)).1)).2 :=
              eq_of_heq (Bundle.TotalSpace.ext_iff.mp hb).2
            have hu' : (u : ℂ) • q.1.2 = q'.1.2 := eq_of_heq (by simpa [Units.smul_def] using (Bundle.TotalSpace.ext_iff.mp hu).2)
            have hq'j : q'.1.2 j ≠ 0 := fun h0 => by
              have hout_p := Quotient.out_eq p.1.1
              have hpj : eF (t p.1.1.out.1).2 j ≠ 0 := p.2.2 p.1.1.out hout_p
              have hq'c : Quotient.mk (complexProjSetoid (n + 1)) ⟨q'.1.2, q'.2⟩ =
                  Quotient.mk (complexProjSetoid (n + 1)) ⟨eF (t p.1.1.out.1).2, fun h0' => p.1.1.out.2 (by
                    have hbp : p.1.1.out.1.1 = projBundleProj F E p.1.1 := congrArg (projBundleProj F E) hout_p
                    have := (t.linearEquivAt ℂ p.1.1.out.1.1 (hbp ▸ hU_sub p.1.2)).injective
                      ((eF.injective (h0'.trans (map_zero eF).symm)).trans (map_zero _).symm)
                    exact this)⟩ := by
                have h := congrArg (cpSpaceHomeoBundle (n + 1)).symm hq'_eq
                change (cpSpaceHomeoBundle (n + 1)).symm (Quotient.mk _ q') =
                  (cpSpaceHomeoBundle (n + 1)).symm (cpSpaceHomeoBundle (n + 1) (f2 p.1)) at h
                rw [(cpSpaceHomeoBundle (n + 1)).symm_apply_apply] at h
                have hbp : p.1.1.out.1.1 ∈ t.baseSet := by
                  have h1 : p.1.1.out.1.1 = projBundleProj F E p.1.1 := congrArg (projBundleProj F E) hout_p
                  rw [h1]; exact hU_sub p.1.2
                have h1p : (⟨p.1.1, hU_sub p.1.2⟩ : ↥(projBundleProj F E ⁻¹' t.baseSet)) =
                    ⟨Quotient.mk (complexProjBundleSetoid F E) p.1.1.out, hbp⟩ := Subtype.ext hout_p.symm
                refine h.trans ?_
                change (projBundleLocalHomeo eF t ⟨p.1.1, hU_sub p.1.2⟩).2 = _
                rw [h1p]; exact hloc_snd p.1.1.out hbp _
              rcases Quotient.exact hq'c with ⟨v, hv⟩
              have := congrFun hv j; simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, h0, mul_zero] at this
              exact hpj this.symm
            have hqj : q.1.2 j ≠ 0 := fun h0 => hq'j (by rw [← hu', Pi.smul_apply, h0, smul_zero])
            have hab : b * (u : ℂ) = a := by
              have h1' : (eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E p.1.1) (tj.symm p.1.1 (y.1 j)).1)).2) j = y.1 j := h1
              rw [← hb', ← hu', smul_smul, ← ha'] at h1'; simp only [Pi.smul_apply, smul_eq_mul] at h1'
              exact mul_right_cancel₀ hqj h1'
            exact hb'.symm.trans ((congrArg (b • ·) hu'.symm).trans
              ((smul_smul b (u : ℂ) q.1.2).trans ((congrArg (· • q.1.2) hab).trans ha')))) }
    have hψ_cont : Continuous ψ :=
      (tj.continuousLinearEquivAt ℂ p.1.1 hp_b).symm.continuous.comp (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).continuous
    have hψΦ_cont : Continuous ψΦ :=
      (eF.continuous.comp ((t.continuousLinearEquivAt ℂ (projBundleProj F E p.1.1) (hU_sub p.1.2)).continuous.comp
        (continuous_subtype_val.comp hψ_cont))).subtype_mk _
    let fibP : C(Fin 2 → ℝ, EP) := ⟨fun v => ((eV j).symm (p, v)).1,
      continuous_subtype_val.comp ((eV j).symm.continuous.comp (continuous_const.prodMk continuous_id))⟩
    have hfibP_nz : Set.MapsTo fibP (finNonzero 2) A_EP := fun v hv h0 =>
      ((hcToR_nz _).mpr (by rw [cToR.apply_symm_apply]; exact hv))
        ((congrArg Prod.snd (tj.apply_mk_symm hp_b (cToR.symm v))).symm.trans (by
          rw [show tj.symm p.1.1 (cToR.symm v) = 0 from h0]
          exact (tj.linearEquivAt_apply (R := ℂ) p.1.1 hp_b 0).symm.trans (map_zero (tj.linearEquivAt ℂ p.1.1 hp_b))))
    have hψ_eq : ∀ v : Fin 2 → ℝ, ψ ((complexHomeoReal2 1).symm v) = tj.symm p.1.1 (cToR.symm v) := fun v =>
      (tj.linearEquivAt ℂ p.1.1 hp_b).injective (by
        change (tj.linearEquivAt ℂ p.1.1 hp_b) ((tj.linearEquivAt ℂ p.1.1 hp_b).symm (cToR.symm v)) = _
        rw [LinearEquiv.apply_symm_apply, tj.linearEquivAt_apply (R := ℂ) p.1.1 hp_b]
        exact (congrArg Prod.snd (tj.apply_mk_symm hp_b (cToR.symm v))).symm)
    have hL : intTopRelCohomologyMap (A := finNonzero 2) (B := A_EP) fibP hfibP_nz 2
        (intTopRelCohomologyMap (A := A_EP) (B := A_E) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) 2 U_E) =
        intTopRelCohomologyMap (A := finNonzero 2) (B := {w | w ≠ 0})
          ⟨fun v => ψ ((complexHomeoReal2 1).symm v), hψ_cont.comp (complexHomeoReal2 1).symm.continuous⟩
          (fun v hv => fun h0 => (complexHomeoReal2_nz 1 _).mpr (by rw [(complexHomeoReal2 1).apply_symm_apply]; exact hv)
            (ψ.injective (h0.trans (map_zero ψ).symm))) 2
          ((complexBundleOrientation (TautLineBundle F E) e1).ori p.1.1) := by
      rw [← intThomClassGen_fiber (complexBundleOrientation (TautLineBundle F E) e1) p.1.1]
      exact (intTopRelCohomologyMap_comp_eq_pbr (h := (⟨Subtype.val, continuous_subtype_val⟩ : C(EP, _)).comp fibP)
        (hh := fun _ hv => hfibP_nz hv) (fun _ => rfl) 2 U_E).trans
        (intTopRelCohomologyMap_comp_eq_pbr (h := (⟨Subtype.val, continuous_subtype_val⟩ : C(EP, _)).comp fibP)
          (hh := fun _ hv => hfibP_nz hv) (fun v => Bundle.TotalSpace.ext rfl (heq_of_eq (hψ_eq v))) 2 U_E).symm
    have hR : intTopRelCohomologyMap (A := finNonzero 2) (B := A_EP) fibP hfibP_nz 2
        (intTopRelCohomologyMap (A := A_EP) (B := nonzeroSet ℂ (TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)))) Φ hΦ_nz 2 U_0) =
        intTopRelCohomologyMap (A := finNonzero 2) (B := {w | w ≠ 0})
          ⟨fun v => ψΦ ((complexHomeoReal2 1).symm v), hψΦ_cont.comp (complexHomeoReal2 1).symm.continuous⟩
          (fun v hv => fun h0 => (complexHomeoReal2_nz 1 _).mpr (by rw [(complexHomeoReal2 1).apply_symm_apply]; exact hv)
            (ψΦ.injective (h0.trans (map_zero ψΦ).symm))) 2
          ((complexBundleOrientation (TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))) e1).ori (fB p.1)) := by
      rw [← intThomClassGen_fiber (complexBundleOrientation (TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))) e1) (fB p.1)]
      exact (intTopRelCohomologyMap_comp_eq_pbr (h := Φ.comp fibP) (hh := fun _ hv => hΦ_nz (hfibP_nz hv)) (fun _ => rfl) 2 U_0).trans
        (intTopRelCohomologyMap_comp_eq_pbr (h := Φ.comp fibP) (hh := fun _ hv => hΦ_nz (hfibP_nz hv))
          (fun v => Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext (congrArg (fun w : TautLineBundle F E p.1.1 =>
            eF (t (Bundle.TotalSpace.mk' F (projBundleProj F E p.1.1) w.1)).2) (hψ_eq v))))) 2 U_0).symm
    refine (hL.trans ?_).trans hR.symm
    have hact_both : ∀ (X : Type) [TopologicalSpace X] (L : X → Type) [∀ b, TopologicalSpace (L b)]
        [∀ b, AddCommGroup (L b)] [∀ b, Module ℂ (L b)] [∀ b, Module ℝ (L b)] [∀ b, IsScalarTower ℝ ℂ (L b)]
        [TopologicalSpace (Bundle.TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L]
        (b : X) (φ : (Fin 1 → ℂ) ≃ₗ[ℂ] L b) (hφ : Continuous φ),
        intTopRelCohomologyMap (A := finNonzero 2) (B := {w | w ≠ 0})
          ⟨fun v => φ ((complexHomeoReal2 1).symm v), hφ.comp (complexHomeoReal2 1).symm.continuous⟩
          (fun v hv => fun h0 => (complexHomeoReal2_nz 1 _).mpr (by rw [(complexHomeoReal2 1).apply_symm_apply]; exact hv)
            (φ.injective (h0.trans (map_zero φ).symm))) 2
          ((complexBundleOrientation L e1).ori b) = intStdThomClass 2 := by
      intro X _ L _ _ _ _ _ _ _ _ _ b φ hφ
      let tL := trivializationAt ℂ L b
      have htb : b ∈ tL.baseSet := mem_baseSet_trivializationAt ℂ L b
      rw [complexBundleOrientation_ori_eq_of_triv (E := L) e1 tL b htb]
      let gC : (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ) := φ.trans ((tL.linearEquivAt ℂ b htb).trans e1.toLinearEquiv)
      let f_tot : C(Fin 2 → ℝ, Fin 1 → ℂ) := ⟨fun v => gC ((complexHomeoReal2 1).symm v),
        (LinearMap.continuous_of_finiteDimensional gC.toLinearMap).comp (complexHomeoReal2 1).symm.continuous⟩
      refine (((intTopRelCohomologyMap_comp_eq_pbr (A := finNonzero 2) (B := ({w | w ≠ 0} : Set (L b))) (C := complexNonzero 1) (h := f_tot)
          (hh := fun v hv h0 => (complexHomeoReal2_nz 1 _).mpr (by rw [(complexHomeoReal2 1).apply_symm_apply]; exact hv)
            (gC.injective (h0.trans (map_zero gC).symm)))
          (fun v => by change e1 (tL ⟨b, φ ((complexHomeoReal2 1).symm v)⟩).2 = e1 (tL.linearEquivAt ℂ b htb (φ ((complexHomeoReal2 1).symm v))); rw [tL.linearEquivAt_apply (R := ℂ) b htb])
          2 (intComplexStdThomClass 1)).trans
          (intTopRelCohomologyMap_comp_eq_pbr (A := finNonzero 2) (B := complexNonzero 1) (C := complexNonzero 1)
            (f := ⟨fun v => (complexHomeoReal2 1).symm v, (complexHomeoReal2 1).symm.continuous⟩)
            (g := ⟨gC, LinearMap.continuous_of_finiteDimensional gC.toLinearMap⟩) (h := f_tot)
            (hf := fun v hv => (complexHomeoReal2_nz 1 _).mpr (by change (complexHomeoReal2 1) ((complexHomeoReal2 1).symm v) ∈ finNonzero 2; rw [(complexHomeoReal2 1).apply_symm_apply]; exact hv))
            (hg := fun w hw h0 => hw (gC.injective (h0.trans (map_zero gC).symm)))
            (hh := fun v hv h0 => (complexHomeoReal2_nz 1 _).mpr (by rw [(complexHomeoReal2 1).apply_symm_apply]; exact hv)
              (gC.injective (h0.trans (map_zero gC).symm))) (fun _ => rfl) 2 (intComplexStdThomClass 1)).symm).trans
          (congrArg _ (complexLinearEquiv_action_intComplexStdThomClass gC))).trans ?_
      have hc2 : intComplexStdThomClass 1 = intTopRelCohomologyMap (A := complexNonzero 1) (B := finNonzero 2)
          ⟨complexHomeoReal2 1, (complexHomeoReal2 1).continuous⟩ (fun v hv => (complexHomeoReal2_nz 1 v).mp hv) 2 (intStdThomClass 2) := by
        unfold intComplexStdThomClass; generalize intStdThomClass 2 = u; exact Quotient.inductionOn' u fun _ => rfl
      rw [hc2]
      exact (intTopRelCohomologyMap_comp_eq_pbr (A := finNonzero 2) (B := complexNonzero 1) (C := finNonzero 2)
        (h := ContinuousMap.id _) (hh := fun _ h => h)
        (fun v => (complexHomeoReal2 1).apply_symm_apply v) 2 (intStdThomClass 2)).trans
        (Quotient.inductionOn' (intStdThomClass 2) fun _ => rfl)
    exact (hact_both _ (TautLineBundle F E) p.1.1 ψ hψ_cont).trans
      (hact_both _ (TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))) (fB p.1) ψΦ hψΦ_cont).symm
  have hU_eq : intTopRelCohomologyMap (A := A_EP) (B := A_E) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) 2 U_E =
      intTopRelCohomologyMap (A := A_EP) (B := nonzeroSet ℂ (TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1)))) Φ hΦ_nz 2 U_0 := sub_eq_zero.mp hδ0
  let zP : C(P, EP) := ⟨fun p => ⟨zeroSectionMap ℂ (TautLineBundle F E) p.1, p.2⟩,
    ((zeroSectionMap ℂ (TautLineBundle F E)).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hrel_nat : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
      (f : C(X, Y)) (hf : Set.MapsTo f A B) (u : IntTopRelCohomology Y B 2),
      intRelToAbs (topSSet X) (subspaceSubcomplex X A) 2 (intTopRelCohomologyMap f hf 2 u) =
        intTopCohomologyMap f 2 (intRelToAbs (topSSet Y) (subspaceSubcomplex Y B) 2 u) :=
    fun _ _ u => Quotient.inductionOn' u fun _ => rfl
  have hz_eq := congrArg (fun u => -(intTopCohomologyMap zP 2 (intRelToAbs (topSSet EP) (subspaceSubcomplex EP A_EP) 2 u))) hU_eq
  have hz_eq' : -(intTopCohomologyMap zP 2 (intTopCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ 2 (intRelToAbs (topSSet _) (subspaceSubcomplex _ A_E) 2 U_E))) =
      -(intTopCohomologyMap zP 2 (intTopCohomologyMap Φ 2 (intRelToAbs (topSSet _) (subspaceSubcomplex _ (nonzeroSet ℂ (TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))))) 2 U_0))) :=
    (congrArg (fun z => -(intTopCohomologyMap zP 2 z)) (hrel_nat (A := A_EP) (B := A_E) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) U_E)).symm.trans
      (hz_eq.trans (congrArg (fun z => -(intTopCohomologyMap zP 2 z)) (hrel_nat (A := A_EP) (B := nonzeroSet ℂ _) Φ hΦ_nz U_0)))
  have hLHS : -(intTopCohomologyMap zP 2 (intTopCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ 2 (intRelToAbs (topSSet _) (subspaceSubcomplex _ A_E) 2 U_E))) =
      intTopCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ 2 (projBundleClass E eF) := by
    rw [intTopCohomologyMap_comp_eq_pbr (h := (zeroSectionMap ℂ (TautLineBundle F E)).comp ⟨Subtype.val, continuous_subtype_val⟩) (fun _ => rfl),
      ← intTopCohomologyMap_comp_eq_pbr (f := ⟨Subtype.val, continuous_subtype_val⟩) (g := zeroSectionMap ℂ (TautLineBundle F E)) (fun _ => rfl), ← map_neg]; rfl
  have hRHS : -(intTopCohomologyMap zP 2 (intTopCohomologyMap Φ 2 (intRelToAbs (topSSet _) (subspaceSubcomplex _ (nonzeroSet ℂ (TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))))) 2 U_0))) =
      intTopCohomologyMap f2 2 (cpHyperplaneClass n) := by
    have hcomp_z : ∀ p : P, Φ (zP p) = zeroSectionMap ℂ (TautLineBundle (Fin (n + 1) → ℂ) (cpTrivBundle (n + 1))) (fB p) := fun p =>
      Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext (by change eF (t.linearEquivAt ℂ (projBundleProj F E p.1) (hU_sub p.2) 0) = 0; rw [map_zero, map_zero])))
    rw [intTopCohomologyMap_comp_eq_pbr (h := (zeroSectionMap ℂ _).comp fB) hcomp_z,
      ← intTopCohomologyMap_comp_eq_pbr (f := fB) (g := zeroSectionMap ℂ _) (fun _ => rfl), ← map_neg]
    exact (intTopCohomologyMap_comp_eq_pbr (f := f2) (g := ⟨cpSpaceHomeoBundle (n + 1), (cpSpaceHomeoBundle (n + 1)).continuous⟩) (h := fB) (fun _ => rfl) 2 _).symm
  exact hLHS.symm.trans (hz_eq'.trans hRHS)

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
