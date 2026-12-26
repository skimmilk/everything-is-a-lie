/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.ComplexProjectiveCohomology

/-!
# Top Relative Class on Complex Projective Space over `ℤ`

This module constructs the top relative cohomology class
`cpTopRelClass n ∈ H^{2(n+1)}(ℂℙ^{n+1}, V_0; ℤ)` as the `(n + 1)`-fold open relative cup
product of the hyperplane relative classes `cpRelHyperplane n j`, and proves:
- `intComplexStdThomClass_succ_prod`: multiplicative compatibility of `intComplexStdThomClass`;
- `intRelToAbs_cpTopRelClass`: its absolute image is `(cpHyperplaneClass (n + 1))^{n + 1}`;
- `cpAffineChart_cpTopRelClass`: its pullback along `cpAffineChart n` is `intComplexStdThomClass (n + 1)`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

private lemma intTopRelCohomologyMap_comp_eq_cp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)}
    {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C}
    (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopRelCohomology Z C k) :
    intTopRelCohomologyMap f hf k (intTopRelCohomologyMap g hg k x) = intTopRelCohomologyMap h hh k x :=
  Quotient.inductionOn' x fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

private lemma isOpen_finCoord_ne_zero (m : ℕ) (j : Fin m) :
    IsOpen ({v | v j ≠ 0} : Set (Fin m → ℂ)) :=
  (isOpen_ne (x := (0 : ℂ))).preimage (continuous_apply j : Continuous fun v : Fin m → ℂ => v j)

private lemma isOpen_cpInitNonzero (k : ℕ) :
    IsOpen ({v | (fun i : Fin k => v i.castSucc) ∈ complexNonzero k} : Set (Fin (k + 1) → ℂ)) :=
  (isOpen_complexNonzero k).preimage (continuous_pi fun i : Fin k => continuous_apply i.castSucc)

private lemma intStdThomClass_finCast {a b : ℕ} (h : a = b) :
    intRelCohomologyCast (topSSet (Fin b → ℝ)) (subspaceSubcomplex (Fin b → ℝ) (finNonzero b)) h
      (intTopRelCohomologyMap (A := finNonzero b) (B := finNonzero a)
        ⟨fun x i => x (Fin.cast h i), continuous_pi fun _ => continuous_apply _⟩
        (fun x hx h0 => hx (funext fun i => by have := congrFun h0 (Fin.cast h.symm i); simpa using this))
        a (intStdThomClass a)) = intStdThomClass b := by
  subst h; exact Quotient.inductionOn' (intStdThomClass a) fun _ => rfl

private lemma intTopRelCohomologyCast_nat {a b : ℕ} (h : a = b)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (f : C(X, Y)) (hf : Set.MapsTo f A B) (u : IntTopRelCohomology Y B a) :
    intRelCohomologyCast (topSSet X) (subspaceSubcomplex X A) h (intTopRelCohomologyMap f hf a u) =
      intTopRelCohomologyMap f hf b (intRelCohomologyCast (topSSet Y) (subspaceSubcomplex Y B) h u) := by
  subst h; rfl

private lemma intComplexStdThomClass_eq_map (r : ℕ) :
    intComplexStdThomClass r = intTopRelCohomologyMap (A := complexNonzero r) (B := finNonzero (2 * r))
      ⟨complexHomeoReal2 r, (complexHomeoReal2 r).continuous⟩
      (fun v hv => (complexHomeoReal2_nz r v).mp hv) (2 * r) (intStdThomClass (2 * r)) := by
  unfold intComplexStdThomClass
  generalize intStdThomClass (2 * r) = u
  exact Quotient.inductionOn' u fun _ => rfl

/-- External open relative cup product of `intComplexStdThomClass k` and `intComplexStdThomClass 1`
pulls back along `v ↦ (v ∘ castSucc, fun _ => v (last k))` to `intComplexStdThomClass (k + 1)`. -/
lemma intComplexStdThomClass_succ_prod (k : ℕ) :
    intRelCohomologyCast (topSSet (Fin (k + 1) → ℂ)) (subspaceSubcomplex (Fin (k + 1) → ℂ) (complexNonzero (k + 1)))
      (by omega : 2 * k + 2 = 2 * (k + 1))
      (intTopRelCohomologyMap (A := complexNonzero (k + 1))
        (B := ({v | (fun i : Fin k => v i.castSucc) ∈ complexNonzero k} : Set (Fin (k + 1) → ℂ)) ∪
          ({v | v (Fin.last k) ≠ 0} : Set (Fin (k + 1) → ℂ)))
        (ContinuousMap.id _)
        (fun v hv => by
          by_cases h : v (Fin.last k) = 0
          · left; intro h0; apply hv; ext i
            exact Fin.lastCases h (fun j => congrFun h0 j) i
          · exact Or.inr h) (2 * k + 2)
        (intOpenRelCup (isOpen_cpInitNonzero k) (isOpen_finCoord_ne_zero (k + 1) (Fin.last k))
          (intTopRelCohomologyMap (A := ({v | (fun i : Fin k => v i.castSucc) ∈ complexNonzero k} : Set (Fin (k + 1) → ℂ)))
            (B := complexNonzero k)
            (⟨fun (v : Fin (k + 1) → ℂ) i => v i.castSucc, continuous_pi fun i => continuous_apply i.castSucc⟩ :
              C(Fin (k + 1) → ℂ, Fin k → ℂ))
            (fun _ h => h) (2 * k) (intComplexStdThomClass k))
          (intTopRelCohomologyMap (A := ({v | v (Fin.last k) ≠ 0} : Set (Fin (k + 1) → ℂ)))
            (B := complexNonzero 1)
            (⟨fun (v : Fin (k + 1) → ℂ) _ => v (Fin.last k), continuous_pi fun _ => continuous_apply (Fin.last k)⟩ :
              C(Fin (k + 1) → ℂ, Fin 1 → ℂ))
            (fun _ h h0 => h (congrFun h0 0)) 2 (intComplexStdThomClass 1)))) =
      intComplexStdThomClass (k + 1) := by
  let P1 : Set (Fin (k + 1) → ℂ) := {v | (fun i : Fin k => v i.castSucc) ∈ complexNonzero k}
  let Q1 : Set (Fin (k + 1) → ℂ) := {v | v (Fin.last k) ≠ 0}
  have hP1 : IsOpen P1 := isOpen_cpInitNonzero k
  have hQ1 : IsOpen Q1 := isOpen_finCoord_ne_zero (k + 1) (Fin.last k)
  let φ : C(Fin (k + 1) → ℂ, (Fin (2 * k) → ℝ) × (Fin 2 → ℝ)) :=
    ⟨fun v => (complexHomeoReal2 k (fun i => v i.castSucc), complexHomeoReal2 1 (fun _ => v (Fin.last k))),
      ((complexHomeoReal2 k).continuous.comp (continuous_pi fun _ => continuous_apply _)).prodMk
        ((complexHomeoReal2 1).continuous.comp (continuous_pi fun _ => continuous_apply _))⟩
  have hφP : Set.MapsTo φ P1 (finNonzero (2 * k) ×ˢ Set.univ) := fun v hv => ⟨(complexHomeoReal2_nz k _).mp hv, trivial⟩
  have hφQ : Set.MapsTo φ Q1 (Set.univ ×ˢ finNonzero 2) := fun v hv => ⟨trivial, (complexHomeoReal2_nz 1 _).mp (fun h0 => hv (congrFun h0 0))⟩
  have hnat := intOpenRelCup_natural hP1 hQ1 ((isOpen_finNonzero (2 * k)).prod isOpen_univ)
    (isOpen_univ.prod (isOpen_finNonzero 2)) φ hφP hφQ
    (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) (2 * k) (intStdThomClass (2 * k)))
    (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 2 (intStdThomClass 2))
  let hL_map : C(Fin (k + 1) → ℂ, Fin (2 * k) → ℝ) :=
    ⟨fun v => complexHomeoReal2 k (fun i => v i.castSucc),
      (complexHomeoReal2 k).continuous.comp (continuous_pi fun i : Fin k => continuous_apply i.castSucc)⟩
  have hL : intTopRelCohomologyMap (A := P1) (B := complexNonzero k)
      (⟨fun (v : Fin (k + 1) → ℂ) i => v i.castSucc, continuous_pi fun i => continuous_apply i.castSucc⟩ : C(Fin (k + 1) → ℂ, Fin k → ℂ))
      (fun _ h => h) (2 * k) (intComplexStdThomClass k) =
      intTopRelCohomologyMap φ hφP (2 * k)
        (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) (2 * k) (intStdThomClass (2 * k))) := by
    rw [intComplexStdThomClass_eq_map k]
    exact (intTopRelCohomologyMap_comp_eq_cp (h := hL_map)
      (hh := fun _ hv => (complexHomeoReal2_nz k _).mp hv) (fun _ => rfl) (2 * k) (intStdThomClass (2 * k))).trans
      (intTopRelCohomologyMap_comp_eq_cp (h := hL_map)
        (hh := fun _ hv => (complexHomeoReal2_nz k _).mp hv) (fun _ => rfl) (2 * k) (intStdThomClass (2 * k))).symm
  let hR_map : C(Fin (k + 1) → ℂ, Fin 2 → ℝ) :=
    ⟨fun v => complexHomeoReal2 1 (fun _ => v (Fin.last k)),
      (complexHomeoReal2 1).continuous.comp (continuous_pi fun _ => continuous_apply (Fin.last k))⟩
  have hR : intTopRelCohomologyMap (A := Q1) (B := complexNonzero 1)
      (⟨fun (v : Fin (k + 1) → ℂ) _ => v (Fin.last k), continuous_pi fun _ => continuous_apply (Fin.last k)⟩ : C(Fin (k + 1) → ℂ, Fin 1 → ℂ))
      (fun _ h h0 => h (congrFun h0 0)) 2 (intComplexStdThomClass 1) =
      intTopRelCohomologyMap φ hφQ 2
        (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 2 (intStdThomClass 2)) := by
    rw [intComplexStdThomClass_eq_map 1]
    exact (intTopRelCohomologyMap_comp_eq_cp (A := Q1) (h := hR_map)
      (hh := fun _ hv => (complexHomeoReal2_nz 1 _).mp (fun h0 => hv (congrFun h0 0))) (fun _ => rfl) 2 (intStdThomClass 2)).trans
      (intTopRelCohomologyMap_comp_eq_cp (A := Q1) (h := hR_map)
        (hh := fun _ hv => (complexHomeoReal2_nz 1 _).mp (fun h0 => hv (congrFun h0 0))) (fun _ => rfl) 2 (intStdThomClass 2)).symm
  have hcup_eq : intOpenRelCup hP1 hQ1
      (intTopRelCohomologyMap (A := P1) (B := complexNonzero k)
        (⟨fun (v : Fin (k + 1) → ℂ) i => v i.castSucc, continuous_pi fun i => continuous_apply i.castSucc⟩ : C(Fin (k + 1) → ℂ, Fin k → ℂ))
        (fun _ h => h) (2 * k) (intComplexStdThomClass k))
      (intTopRelCohomologyMap (A := Q1) (B := complexNonzero 1)
        (⟨fun (v : Fin (k + 1) → ℂ) _ => v (Fin.last k), continuous_pi fun _ => continuous_apply (Fin.last k)⟩ : C(Fin (k + 1) → ℂ, Fin 1 → ℂ))
        (fun _ h h0 => h (congrFun h0 0)) 2 (intComplexStdThomClass 1)) =
      intTopRelCohomologyMap φ (fun _ hw => hw.elim (fun h1 => Or.inl (hφP h1)) (fun h2 => Or.inr (hφQ h2))) (2 * k + 2)
        (intOpenRelCup ((isOpen_finNonzero (2 * k)).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero 2))
          (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) (2 * k) (intStdThomClass (2 * k)))
          (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 2 (intStdThomClass 2))) := by
    rw [hL, hR]; exact hnat.symm
  have hsub : Set.MapsTo (ContinuousMap.id (Fin (k + 1) → ℂ)) (complexNonzero (k + 1)) (P1 ∪ Q1) := fun v hv => by
    by_cases h : v (Fin.last k) = 0
    · left; intro h0; apply hv; ext i; exact Fin.lastCases h (fun j => congrFun h0 j) i
    · exact Or.inr h
  have hfin : ∀ v : Fin (k + 1) → ℂ,
      finAddHomeo (2 * k) 2 (fun i => complexHomeoReal2 (k + 1) v (Fin.cast (by omega) i)) = φ v := fun v => by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · change complexEquivReal2 (k + 1) v ⟨i.1, by omega⟩ = complexEquivReal2 k (fun a => v a.castSucc) i
      dsimp only [complexEquivReal2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs <;> rfl
    · change complexEquivReal2 (k + 1) v ⟨2 * k + j.1, by omega⟩ = complexEquivReal2 1 (fun _ => v (Fin.last k)) j
      dsimp only [complexEquivReal2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      fin_cases j
      · simp only [show (2 * k + 0) % 2 = 0 by omega, ↓reduceIte, Nat.zero_mod]
        exact congrArg (fun idx : Fin (k + 1) => (v idx).re) (Fin.ext (show (2 * k + 0) / 2 = (Fin.last k).1 by simp))
      · simp only [show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte, Nat.one_mod, one_ne_zero]
        exact congrArg (fun idx : Fin (k + 1) => (v idx).im) (Fin.ext (show (2 * k + 1) / 2 = (Fin.last k).1 by simp; omega))
  let gcast : C(Fin (k + 1) → ℂ, Fin (2 * k + 2) → ℝ) :=
    ⟨fun v i => complexHomeoReal2 (k + 1) v (Fin.cast (by omega) i),
      continuous_pi fun _ => (continuous_apply _).comp (complexHomeoReal2 (k + 1)).continuous⟩
  have hgcast_nz : Set.MapsTo gcast (complexNonzero (k + 1)) (finNonzero (2 * k + 2)) :=
    fun v hv h0 => (complexHomeoReal2_nz (k + 1) v).mp hv (funext fun i => by
      have := congrFun h0 (Fin.cast (by omega) i); simpa [gcast] using this)
  have hcomp_prod : intTopRelCohomologyMap (A := complexNonzero (k + 1)) (B := P1 ∪ Q1) (ContinuousMap.id _) hsub (2 * k + 2)
      (intOpenRelCup hP1 hQ1
        (intTopRelCohomologyMap (A := P1) (B := complexNonzero k)
          ⟨fun v i => v i.castSucc, continuous_pi fun i => continuous_apply i.castSucc⟩
          (fun _ h => h) (2 * k) (intComplexStdThomClass k))
        (intTopRelCohomologyMap (A := Q1) (B := complexNonzero 1)
          ⟨fun v _ => v (Fin.last k), continuous_pi fun _ => continuous_apply (Fin.last k)⟩
          (fun _ h h0 => h (congrFun h0 0)) 2 (intComplexStdThomClass 1))) =
      intTopRelCohomologyMap gcast hgcast_nz (2 * k + 2) (intStdThomClass (2 * k + 2)) := by
    rw [hcup_eq, ← intStdThomClass_prod (2 * k) 2]
    refine (intTopRelCohomologyMap_comp_eq_cp (h := φ)
      (hh := fun v hv => (hsub hv).elim (fun h1 => Or.inl (hφP h1)) (fun h2 => Or.inr (hφQ h2)))
      (fun _ => rfl) (2 * k + 2) _).trans ?_
    exact (intTopRelCohomologyMap_comp_eq_cp (h := φ)
      (hh := fun v hv => (hsub hv).elim (fun h1 => Or.inl (hφP h1)) (fun h2 => Or.inr (hφQ h2)))
      hfin (2 * k + 2) _).symm
  have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
  refine (congrArg (intRelCohomologyCast (topSSet (Fin (k + 1) → ℂ)) (subspaceSubcomplex _ (complexNonzero (k + 1))) h2) hcomp_prod).trans ?_
  have hfactor : intTopRelCohomologyMap gcast hgcast_nz (2 * k + 2) (intStdThomClass (2 * k + 2)) =
      intTopRelCohomologyMap (A := complexNonzero (k + 1)) (B := finNonzero (2 * (k + 1)))
        ⟨complexHomeoReal2 (k + 1), (complexHomeoReal2 (k + 1)).continuous⟩
        (fun v hv => (complexHomeoReal2_nz (k + 1) v).mp hv) (2 * k + 2)
        (intTopRelCohomologyMap (A := finNonzero (2 * (k + 1))) (B := finNonzero (2 * k + 2))
          ⟨fun x i => x (Fin.cast h2 i), continuous_pi fun _ => continuous_apply _⟩
          (fun x hx h0 => hx (funext fun i => by have := congrFun h0 (Fin.cast h2.symm i); simpa using this))
          (2 * k + 2) (intStdThomClass (2 * k + 2))) :=
    (intTopRelCohomologyMap_comp_eq_cp (h := gcast) (hh := hgcast_nz) (fun _ => rfl) (2 * k + 2) (intStdThomClass (2 * k + 2))).symm
  exact (congrArg _ hfactor).trans
    ((intTopRelCohomologyCast_nat h2
      ⟨complexHomeoReal2 (k + 1), (complexHomeoReal2 (k + 1)).continuous⟩
      (fun v hv => (complexHomeoReal2_nz (k + 1) v).mp hv) _).trans
      ((congrArg _ (intStdThomClass_finCast h2)).trans (intComplexStdThomClass_eq_map (k + 1)).symm))

/-- Partial open union `⋃_{j < k} W_j ⊆ ℂℙ^{n+1}`. -/
def cpOpenUnion (n k : ℕ) : Set (ComplexProjSpace (n + 2)) :=
  ⋃ (j : Fin (n + 1)) (_ : j.1 < k), cpOpenW n j

lemma isOpen_cpOpenUnion (n k : ℕ) : IsOpen (cpOpenUnion n k) :=
  isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_cpOpenW n j

lemma cpOpenUnion_succ (n k : ℕ) (hk : k < n + 1) :
    cpOpenUnion n (k + 1) = cpOpenUnion n k ∪ cpOpenW n ⟨k, hk⟩ := by
  ext ℓ; simp only [cpOpenUnion, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨j, hj, hmem⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact Or.inl ⟨j, hlt, hmem⟩
    · have hjk : j = ⟨k, hk⟩ := Fin.ext heq
      rw [hjk] at hmem; exact Or.inr hmem
  · rintro (⟨j, hj, hmem⟩ | hmem)
    · exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hmem⟩

/-- Inductive `k`-fold open relative cup product of `cpRelHyperplane n 0, ..., cpRelHyperplane n (k - 1)`
in `H^{2k}(ℂℙ^{n+1}, ⋃_{j < k} W_j; ℤ)`. -/
def cpPartialTopClass (n : ℕ) : (k : ℕ) → (k ≤ n + 1) →
    IntTopRelCohomology (ComplexProjSpace (n + 2)) (cpOpenUnion n k) (2 * k) := fun k =>
  match k with
  | 0 => fun _ =>
    have h0 : cpOpenUnion n 0 = ∅ := by ext ℓ; simp [cpOpenUnion]
    intTopRelCohomologyMap (A := cpOpenUnion n 0) (B := ∅) (ContinuousMap.id _) (fun _ h => h0 ▸ h) 0
      ((intTopRelCohomologyEmptyEquiv (ComplexProjSpace (n + 2)) 0).symm (intCohomologyOne (topSSet _)))
  | k + 1 => fun hk =>
    intRelCohomologyCast (topSSet _) (subspaceSubcomplex _ (cpOpenUnion n (k + 1))) (by omega : 2 * k + 2 = 2 * (k + 1))
      (intTopRelCohomologyMap (A := cpOpenUnion n (k + 1)) (B := cpOpenUnion n k ∪ cpOpenW n ⟨k, hk⟩)
        (ContinuousMap.id _) (fun _ h => (cpOpenUnion_succ n k hk) ▸ h) (2 * k + 2)
        (intOpenRelCup (isOpen_cpOpenUnion n k) (isOpen_cpOpenW n ⟨k, hk⟩)
          (cpPartialTopClass n k (Nat.le_of_succ_le hk)) (cpRelHyperplane n ⟨k, hk⟩)))

lemma intRelToAbs_cpPartialTopClass (n : ℕ) (k : ℕ) (hk : k ≤ n + 1) :
    intRelToAbs (topSSet (ComplexProjSpace (n + 2))) (subspaceSubcomplex _ (cpOpenUnion n k)) (2 * k)
      (cpPartialTopClass n k hk) = intCupPow2 (cpHyperplaneClass (n + 1)) k := by
  induction k with
  | zero =>
    change intRelToAbs _ _ 0 (intTopRelCohomologyMap (ContinuousMap.id _) _ 0
      ((intTopRelCohomologyEmptyEquiv _ 0).symm (intCohomologyOne (topSSet _)))) = intCohomologyOne (topSSet _)
    have h1 : ∀ u : IntTopRelCohomology (ComplexProjSpace (n + 2)) ∅ 0,
        intRelToAbs (topSSet _) (subspaceSubcomplex _ (cpOpenUnion n 0)) 0
          (intTopRelCohomologyMap (ContinuousMap.id _) (fun _ h => by simp [cpOpenUnion] at h) 0 u) =
        intTopRelCohomologyEmptyEquiv (ComplexProjSpace (n + 2)) 0 u := fun u =>
      Quotient.inductionOn' u fun α => by
        change intCohomologyMk _ 0 _ = intTopRelCohomologyEmptyEquiv _ 0 (intRelCohomologyMk _ _ 0 α)
        simp only [intTopRelCohomologyEmptyEquiv, LinearEquiv.trans_apply, intRelCohomologySubCast_mk]; rfl
    rw [h1]; exact (intTopRelCohomologyEmptyEquiv _ 0).apply_symm_apply _
  | succ k ih =>
    have hcast : ∀ {a b : ℕ} (h : a = b) (A : Set (ComplexProjSpace (n + 2))) (u : IntTopRelCohomology _ A a),
        intRelToAbs (topSSet _) (subspaceSubcomplex _ A) b (intRelCohomologyCast (topSSet _) (subspaceSubcomplex _ A) h u) =
          intCohomologyCast (topSSet _) h (intRelToAbs (topSSet _) (subspaceSubcomplex _ A) a u) := fun h _ _ => by subst h; rfl
    change intRelToAbs _ _ (2 * (k + 1)) (intRelCohomologyCast _ _ _ (intTopRelCohomologyMap (ContinuousMap.id _) _ _
      (intOpenRelCup (isOpen_cpOpenUnion n k) (isOpen_cpOpenW n ⟨k, hk⟩) _ _))) = _
    rw [hcast]
    have hnat : ∀ (u : IntTopRelCohomology (ComplexProjSpace (n + 2)) (cpOpenUnion n k ∪ cpOpenW n ⟨k, hk⟩) (2 * k + 2)),
        intRelToAbs (topSSet _) (subspaceSubcomplex _ (cpOpenUnion n (k + 1))) (2 * k + 2)
          (intTopRelCohomologyMap (ContinuousMap.id _) (fun _ h => (cpOpenUnion_succ n k hk) ▸ h) (2 * k + 2) u) =
          intRelToAbs (topSSet _) (subspaceSubcomplex _ (cpOpenUnion n k ∪ cpOpenW n ⟨k, hk⟩)) (2 * k + 2) u :=
      fun u => Quotient.inductionOn' u fun _ => rfl
    rw [hnat, intRelToAbs_intOpenRelCup, ih (Nat.le_of_succ_le hk), intRelToAbs_cpRelHyperplane]; rfl

lemma cpAffineChart_cpPartialTopClass (n : ℕ) (k : ℕ) (hk : k ≤ n + 1) :
    intTopRelCohomologyMap (A := ({w | (fun i : Fin k => w ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ∈ complexNonzero k} : Set (Fin (n + 1) → ℂ)))
      (B := cpOpenUnion n k) (cpAffineChart n)
      (fun w hw => by
        have hex : ∃ i : Fin k, w ⟨i.1, lt_of_lt_of_le i.2 hk⟩ ≠ 0 := by
          by_contra hall; push Not at hall; exact hw (funext hall)
        rcases hex with ⟨i, hi⟩
        refine Set.mem_iUnion.mpr ⟨⟨i.1, lt_of_lt_of_le i.2 hk⟩, Set.mem_iUnion.mpr ⟨i.2, fun v hv => ?_⟩⟩
        change Quotient.mk (complexProjSetoid (n + 2)) v = Quotient.mk (complexProjSetoid (n + 2)) ⟨Fin.cons (1 : ℂ) w, _⟩ at hv
        rcases Quotient.exact hv with ⟨c, hc⟩; intro h0
        have h := congrFun hc (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin (n + 1)).succ
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_succ, h0, mul_zero] at h
        exact hi h.symm)
      (2 * k) (cpPartialTopClass n k hk) =
    intTopRelCohomologyMap (A := ({w | (fun i : Fin k => w ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ∈ complexNonzero k} : Set (Fin (n + 1) → ℂ)))
      (B := complexNonzero k)
      ⟨fun w i => w ⟨i.1, lt_of_lt_of_le i.2 hk⟩, continuous_pi fun _ => continuous_apply _⟩
      (fun _ h => h) (2 * k) (intComplexStdThomClass k) := by
  induction k with
  | zero =>
    let A0 : Set (Fin (n + 1) → ℂ) := {w | (fun i : Fin 0 => w ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ∈ complexNonzero 0}
    have hE : (intTopRelCohomologyEmptyEquiv (ComplexProjSpace (n + 2)) 0).symm (intCohomologyOne (topSSet _)) =
        intRelCohomologyMk (topSSet (ComplexProjSpace (n + 2))) (subspaceSubcomplex _ ∅) 0
          ⟨intCochainOne _, (intRelCochains_mem_iff _ _ _).mpr fun _ hσ => False.elim (hσ ⟨stdSimplexVertex 0, rfl⟩),
            intCoboundary_intCochainOne _⟩ :=
      (intTopRelCohomologyEmptyEquiv _ 0).injective (by
        rw [LinearEquiv.apply_symm_apply]
        simp only [intTopRelCohomologyEmptyEquiv, LinearEquiv.trans_apply, intRelCohomologySubCast_mk]; rfl)
    have hL : intTopRelCohomologyMap (A := A0) (B := cpOpenUnion n 0) (cpAffineChart n)
        (fun _ hw => False.elim (hw (Subsingleton.elim _ _))) 0 (cpPartialTopClass n 0 hk) =
        intRelCohomologyMk (topSSet (Fin (n + 1) → ℂ)) (subspaceSubcomplex (Fin (n + 1) → ℂ) A0) 0
          ⟨intCochainOne _, (intRelCochains_mem_iff _ _ _).mpr fun _ hσ => False.elim (hσ ⟨stdSimplexVertex 0, rfl⟩ (Subsingleton.elim _ _)),
            intCoboundary_intCochainOne _⟩ := by
      change intTopRelCohomologyMap (cpAffineChart n) _ 0 (intTopRelCohomologyMap (ContinuousMap.id _) _ 0
        ((intTopRelCohomologyEmptyEquiv _ 0).symm (intCohomologyOne _))) = _
      rw [hE]; apply congrArg (intRelCohomologyMk _ _ 0); ext σ; rfl
    have hR : intTopRelCohomologyMap (A := A0) (B := complexNonzero 0)
        ⟨fun w i => w ⟨i.1, lt_of_lt_of_le i.2 hk⟩, continuous_pi fun _ => continuous_apply _⟩
        (fun _ h => h) 0 (intComplexStdThomClass 0) =
        intRelCohomologyMk (topSSet (Fin (n + 1) → ℂ)) (subspaceSubcomplex (Fin (n + 1) → ℂ) A0) 0
          ⟨intCochainOne _, (intRelCochains_mem_iff _ _ _).mpr fun _ hσ => False.elim (hσ ⟨stdSimplexVertex 0, rfl⟩ (Subsingleton.elim _ _)),
            intCoboundary_intCochainOne _⟩ := by
      apply congrArg (intRelCohomologyMk _ _ 0)
      ext σ; rfl
    exact hL.trans hR.symm
  | succ k ih =>
    let A_k : Set (Fin (n + 1) → ℂ) := {w | (fun i : Fin k => w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) ∈ complexNonzero k}
    let A_j : Set (Fin (n + 1) → ℂ) := {w | w ⟨k, hk⟩ ≠ 0}
    let A_s : Set (Fin (n + 1) → ℂ) := {w | (fun i : Fin (k + 1) => w ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ∈ complexNonzero (k + 1)}
    have hAk_open : IsOpen A_k := (isOpen_complexNonzero k).preimage (continuous_pi fun _ => continuous_apply _)
    have hAj_open : IsOpen A_j := isOpen_finCoord_ne_zero (n + 1) ⟨k, hk⟩
    have hcast_nat : ∀ {a b : ℕ} (h : a = b) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
        (f : C(X, Y)) (hf : Set.MapsTo f A B) (u : IntTopRelCohomology Y B a),
        intTopRelCohomologyMap f hf b (intRelCohomologyCast (topSSet Y) (subspaceSubcomplex Y B) h u) =
          intRelCohomologyCast (topSSet X) (subspaceSubcomplex X A) h (intTopRelCohomologyMap f hf a u) := by
      rintro _ _ rfl _ _ _ _ _ _ _ _ _; rfl
    refine (hcast_nat (by omega : 2 * k + 2 = 2 * (k + 1)) (cpAffineChart n) _ _).trans ?_
    have hmap_k : Set.MapsTo (cpAffineChart n) A_k (cpOpenUnion n k) := fun w hw => by
      have hex : ∃ i : Fin k, w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩ ≠ 0 := by
        by_contra hall; push Not at hall; exact hw (funext hall)
      rcases hex with ⟨i, hi⟩
      refine Set.mem_iUnion.mpr ⟨⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩, Set.mem_iUnion.mpr ⟨i.2, fun v hv => ?_⟩⟩
      change Quotient.mk (complexProjSetoid (n + 2)) v = Quotient.mk (complexProjSetoid (n + 2)) ⟨Fin.cons (1 : ℂ) w, _⟩ at hv
      rcases Quotient.exact hv with ⟨c, hc⟩; intro h0
      have h := congrFun hc (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩ : Fin (n + 1)).succ
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_succ, h0, mul_zero] at h; exact hi h.symm
    have hmap_j : Set.MapsTo (cpAffineChart n) A_j (cpOpenW n ⟨k, hk⟩) := fun w hw v hv => by
      change Quotient.mk (complexProjSetoid (n + 2)) v = Quotient.mk (complexProjSetoid (n + 2)) ⟨Fin.cons (1 : ℂ) w, _⟩ at hv
      rcases Quotient.exact hv with ⟨c, hc⟩; intro h0
      have h := congrFun hc (⟨k, hk⟩ : Fin (n + 1)).succ
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_succ, h0, mul_zero] at h; exact hw h.symm
    have hAs_sub : A_s ⊆ A_k ∪ A_j := fun w hw => by
      by_cases h : w ⟨k, hk⟩ = 0
      · left; intro h0; apply hw; ext i
        by_cases hi : i.1 < k
        · exact congrFun h0 ⟨i.1, hi⟩
        · have heq : i.1 = k := by omega
          simpa [heq] using h
      · exact Or.inr h
    have hnat_cup := intOpenRelCup_natural hAk_open hAj_open (isOpen_cpOpenUnion n k) (isOpen_cpOpenW n ⟨k, hk⟩)
      (cpAffineChart n) hmap_k hmap_j (cpPartialTopClass n k (Nat.le_of_succ_le hk)) (cpRelHyperplane n ⟨k, hk⟩)
    have hmap_s : Set.MapsTo (cpAffineChart n) A_s (cpOpenUnion n (k + 1)) := fun _ hw => by
      rw [cpOpenUnion_succ n k hk]
      exact (hAs_sub hw).elim (fun h1 => Or.inl (hmap_k h1)) (fun h2 => Or.inr (hmap_j h2))
    have hstep1 : intTopRelCohomologyMap (A := A_s) (B := cpOpenUnion n (k + 1)) (cpAffineChart n) hmap_s (2 * k + 2)
        (intTopRelCohomologyMap (ContinuousMap.id _) (fun _ h => (cpOpenUnion_succ n k hk) ▸ h) (2 * k + 2)
          (intOpenRelCup (isOpen_cpOpenUnion n k) (isOpen_cpOpenW n ⟨k, hk⟩)
            (cpPartialTopClass n k (Nat.le_of_succ_le hk)) (cpRelHyperplane n ⟨k, hk⟩))) =
        intTopRelCohomologyMap (A := A_s) (B := A_k ∪ A_j) (ContinuousMap.id _) hAs_sub (2 * k + 2)
          (intOpenRelCup hAk_open hAj_open
            (intTopRelCohomologyMap (cpAffineChart n) hmap_k (2 * k) (cpPartialTopClass n k (Nat.le_of_succ_le hk)))
            (intTopRelCohomologyMap (cpAffineChart n) hmap_j 2 (cpRelHyperplane n ⟨k, hk⟩))) :=
      (intTopRelCohomologyMap_comp_eq_cp (A := A_s) (B := cpOpenUnion n (k + 1))
        (C := cpOpenUnion n k ∪ cpOpenW n ⟨k, hk⟩) (h := cpAffineChart n)
        (hf := hmap_s) (hg := fun _ h => (cpOpenUnion_succ n k hk) ▸ h)
        (hh := fun _ hw => (hAs_sub hw).elim (fun h1 => Or.inl (hmap_k h1)) (fun h2 => Or.inr (hmap_j h2)))
        (fun _ => rfl) (2 * k + 2) _).trans
        ((intTopRelCohomologyMap_comp_eq_cp (A := A_s) (B := A_k ∪ A_j)
          (C := cpOpenUnion n k ∪ cpOpenW n ⟨k, hk⟩) (f := ContinuousMap.id _) (g := cpAffineChart n) (h := cpAffineChart n)
          (hf := hAs_sub) (hg := fun _ hw => hw.elim (fun h1 => Or.inl (hmap_k h1)) (fun h2 => Or.inr (hmap_j h2)))
          (hh := fun _ hw => (hAs_sub hw).elim (fun h1 => Or.inl (hmap_k h1)) (fun h2 => Or.inr (hmap_j h2)))
          (fun _ => rfl) (2 * k + 2) _).symm.trans (congrArg _ hnat_cup))
    rw [hstep1, ih (Nat.le_of_succ_le hk), cpAffineChart_cpRelHyperplane n ⟨k, hk⟩]
    let prS : C(Fin (n + 1) → ℂ, Fin (k + 1) → ℂ) :=
      ⟨fun w i => w ⟨i.1, lt_of_lt_of_le i.2 hk⟩, continuous_pi fun _ => continuous_apply _⟩
    have hnat2 := intOpenRelCup_natural hAk_open hAj_open (isOpen_cpInitNonzero k)
      (isOpen_finCoord_ne_zero (k + 1) (Fin.last k)) prS
      (fun _ h => h) (fun _ h => h)
      (intTopRelCohomologyMap (A := ({v | (fun i : Fin k => v i.castSucc) ∈ complexNonzero k} : Set (Fin (k + 1) → ℂ)))
        (B := complexNonzero k)
        (⟨fun (v : Fin (k + 1) → ℂ) i => v i.castSucc, continuous_pi fun i => continuous_apply i.castSucc⟩ :
          C(Fin (k + 1) → ℂ, Fin k → ℂ))
        (fun _ h => h) (2 * k) (intComplexStdThomClass k))
      (intTopRelCohomologyMap (A := ({v | v (Fin.last k) ≠ 0} : Set (Fin (k + 1) → ℂ)))
        (B := complexNonzero 1)
        (⟨fun (v : Fin (k + 1) → ℂ) _ => v (Fin.last k), continuous_pi fun _ => continuous_apply (Fin.last k)⟩ :
          C(Fin (k + 1) → ℂ, Fin 1 → ℂ))
        (fun _ h h0 => h (congrFun h0 0)) 2 (intComplexStdThomClass 1))
    rw [← intComplexStdThomClass_succ_prod k]
    refine Eq.trans ?_ (hcast_nat (by omega : 2 * k + 2 = 2 * (k + 1)) prS (fun _ h => h) _).symm
    congr 1
    have hL2 : intTopRelCohomologyMap prS (A := A_k)
        (B := ({v | (fun i : Fin k => v i.castSucc) ∈ complexNonzero k} : Set (Fin (k + 1) → ℂ))) (fun _ h => h) (2 * k)
        (intTopRelCohomologyMap (A := ({v | (fun i : Fin k => v i.castSucc) ∈ complexNonzero k} : Set (Fin (k + 1) → ℂ)))
          (B := complexNonzero k)
          (⟨fun (v : Fin (k + 1) → ℂ) i => v i.castSucc, continuous_pi fun i => continuous_apply i.castSucc⟩ : C(Fin (k + 1) → ℂ, Fin k → ℂ))
          (fun _ h => h) (2 * k) (intComplexStdThomClass k)) =
        intTopRelCohomologyMap (A := A_k) (B := complexNonzero k)
          ⟨fun w i => w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩, continuous_pi fun _ => continuous_apply _⟩
          (fun _ h => h) (2 * k) (intComplexStdThomClass k) :=
      intTopRelCohomologyMap_comp_eq_cp (fun _ => rfl) (2 * k) (intComplexStdThomClass k)
    have hR2 : intTopRelCohomologyMap prS (A := A_j)
        (B := ({v | v (Fin.last k) ≠ 0} : Set (Fin (k + 1) → ℂ))) (fun _ h => h) 2
        (intTopRelCohomologyMap (A := ({v | v (Fin.last k) ≠ 0} : Set (Fin (k + 1) → ℂ))) (B := complexNonzero 1)
          (⟨fun (v : Fin (k + 1) → ℂ) _ => v (Fin.last k), continuous_pi fun _ => continuous_apply (Fin.last k)⟩ : C(Fin (k + 1) → ℂ, Fin 1 → ℂ))
          (fun _ h h0 => h (congrFun h0 0)) 2 (intComplexStdThomClass 1)) =
        intTopRelCohomologyMap (A := A_j) (B := complexNonzero 1)
          ⟨fun w _ => w ⟨k, hk⟩, continuous_pi fun _ => continuous_apply _⟩
          (fun _ h h0 => h (congrFun h0 0)) 2 (intComplexStdThomClass 1) :=
      intTopRelCohomologyMap_comp_eq_cp (fun _ => rfl) 2 (intComplexStdThomClass 1)
    rw [hL2, hR2] at hnat2
    rw [← hnat2]
    refine (intTopRelCohomologyMap_comp_eq_cp (h := prS) (hh := fun _ hw => (hAs_sub hw).elim Or.inl Or.inr) (fun _ => rfl) (2 * k + 2) _).trans ?_
    exact (intTopRelCohomologyMap_comp_eq_cp (h := prS) (hh := fun _ hw => (hAs_sub hw).elim Or.inl Or.inr) (fun _ => rfl) (2 * k + 2) _).symm

/-- Top relative class `cpTopRelClass n ∈ H^{2(n+1)}(ℂℙ^{n+1}, V_0; ℤ)`. -/
def cpTopRelClass (n : ℕ) : IntTopRelCohomology (ComplexProjSpace (n + 2)) (cpOpenV0 n) (2 * (n + 1)) :=
  intTopRelCohomologyMap (A := cpOpenV0 n) (B := cpOpenUnion n (n + 1)) (ContinuousMap.id _)
    (fun _ h => by rcases Set.mem_iUnion.mp h with ⟨j, hj⟩; exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨j.2, hj⟩⟩)
    (2 * (n + 1)) (cpPartialTopClass n (n + 1) (le_refl _))

theorem intRelToAbs_cpTopRelClass (n : ℕ) :
    intRelToAbs (topSSet (ComplexProjSpace (n + 2))) (subspaceSubcomplex _ (cpOpenV0 n)) (2 * (n + 1))
      (cpTopRelClass n) = intCupPow2 (cpHyperplaneClass (n + 1)) (n + 1) := by
  have hnat : ∀ u : IntTopRelCohomology (ComplexProjSpace (n + 2)) (cpOpenUnion n (n + 1)) (2 * (n + 1)),
      intRelToAbs (topSSet (ComplexProjSpace (n + 2))) (subspaceSubcomplex _ (cpOpenV0 n)) (2 * (n + 1))
        (intTopRelCohomologyMap (A := cpOpenV0 n) (B := cpOpenUnion n (n + 1)) (ContinuousMap.id _)
          (fun _ h => by rcases Set.mem_iUnion.mp h with ⟨j, hj⟩; exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨j.2, hj⟩⟩)
          (2 * (n + 1)) u) =
      intRelToAbs (topSSet (ComplexProjSpace (n + 2))) (subspaceSubcomplex _ (cpOpenUnion n (n + 1))) (2 * (n + 1)) u :=
    fun u => Quotient.inductionOn' u fun _ => rfl
  exact (hnat _).trans (intRelToAbs_cpPartialTopClass n (n + 1) (le_refl _))

theorem cpAffineChart_cpTopRelClass (n : ℕ) :
    intTopRelCohomologyMap (A := complexNonzero (n + 1)) (B := cpOpenV0 n) (cpAffineChart n)
      (fun w hw => by
        have hex : ∃ j : Fin (n + 1), w j ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
        rcases hex with ⟨j, hj⟩
        refine Set.mem_iUnion.mpr ⟨j, fun v hv => ?_⟩
        change Quotient.mk (complexProjSetoid (n + 2)) v = Quotient.mk (complexProjSetoid (n + 2)) ⟨Fin.cons (1 : ℂ) w, _⟩ at hv
        rcases Quotient.exact hv with ⟨c, hc⟩; intro h0
        have h := congrFun hc j.succ
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_succ, h0, mul_zero] at h
        exact hj h.symm)
      (2 * (n + 1)) (cpTopRelClass n) = intComplexStdThomClass (n + 1) := by
  have h1 := cpAffineChart_cpPartialTopClass n (n + 1) (le_refl _)
  have hid : intTopRelCohomologyMap (A := complexNonzero (n + 1)) (B := complexNonzero (n + 1))
      ⟨fun w i => w ⟨i.1, lt_of_lt_of_le i.2 (le_refl _)⟩, continuous_pi fun _ => continuous_apply _⟩
      (fun _ h => h) (2 * (n + 1)) (intComplexStdThomClass (n + 1)) = intComplexStdThomClass (n + 1) :=
    Quotient.inductionOn' (intComplexStdThomClass (n + 1)) fun _ => rfl
  have hcomp := intTopRelCohomologyMap_comp_eq_cp
    (A := complexNonzero (n + 1)) (B := cpOpenV0 n) (C := cpOpenUnion n (n + 1))
    (f := cpAffineChart n) (g := ContinuousMap.id _) (h := cpAffineChart n)
    (hf := fun w hw => by
      have hex : ∃ j : Fin (n + 1), w j ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
      rcases hex with ⟨j, hj⟩
      refine Set.mem_iUnion.mpr ⟨j, fun v hv => ?_⟩
      change Quotient.mk (complexProjSetoid (n + 2)) v = Quotient.mk (complexProjSetoid (n + 2)) ⟨Fin.cons (1 : ℂ) w, _⟩ at hv
      rcases Quotient.exact hv with ⟨c, hc⟩; intro h0
      have h := congrFun hc j.succ
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_succ, h0, mul_zero] at h
      exact hj h.symm)
    (hg := fun _ h => by rcases Set.mem_iUnion.mp h with ⟨j, hj⟩; exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨j.2, hj⟩⟩)
    (hh := fun w hw => by
      have hex : ∃ j : Fin (n + 1), w j ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
      rcases hex with ⟨j, hj⟩
      refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨j.2, fun v hv => ?_⟩⟩
      change Quotient.mk (complexProjSetoid (n + 2)) v = Quotient.mk (complexProjSetoid (n + 2)) ⟨Fin.cons (1 : ℂ) w, _⟩ at hv
      rcases Quotient.exact hv with ⟨c, hc⟩; intro h0
      have h := congrFun hc j.succ
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_succ, h0, mul_zero] at h
      exact hj h.symm)
    (fun _ => rfl) (2 * (n + 1)) (cpPartialTopClass n (n + 1) (le_refl _))
  exact hcomp.trans (h1.trans hid)

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
