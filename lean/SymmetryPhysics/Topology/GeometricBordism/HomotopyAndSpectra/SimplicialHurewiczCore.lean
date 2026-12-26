/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanHomotopyGroups
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEilenbergMacLane
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Simplicial Hurewicz Core: `SimplicialEM` Bridge, Eilenberg Subcomplex, and Cylinder Filling

This module lays the foundations for the Simplicial Hurewicz Theorem and Eilenberg subcomplex
deformation retraction:

1. **`SimplicialEM` homotopy-group bridge (`kanPi_simplicialEM_mul_eq_add`,
   `kanPi_simplicialEM_self_succ`, `kanPi_simplicialEM_ne`, `kanPi_kzmod2_witness`):**
   Kan horn multiplication on `K(G, m)` coincides with cocycle addition.
2. **Cohomology functoriality and homotopy invariance (`cohomologyMap`,
   `cohomologyMap_eq_of_homotopy`):** simplicially homotopic maps induce identical maps on
   `SimpCohomology G _ n`.
3. **Eilenberg subcomplex (`eilenbergSub`, `eilenbergSub_kanComplex`):** for any Kan complex
   `(X, x₀)`, the subcomplex of simplices with `< m`-faces constant at `x₀` is a Kan complex.
4. **Anodyne cylinder filling and composition (`anodyne_extend`, `exists_cylinder_fill`,
   `exists_cylinder_comp`):** lifting relative cylinders and composing them rel `∂Δ[d]`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz

open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM

/-! ### 1. Agreement of `kanPi` with `SimplicialEM` -/

section SimplicialEMBridge

variable (G : Type) [AddCommGroup G]

/-- Kan horn multiplication on `simplicialEM G m` coincides with pointwise cocycle addition. -/
theorem kanPi_simplicialEM_mul_eq_add (m n : ℕ)
    (a b : kanPi (simplicialEM G m) (simplicialEMBase G m) (n + 1)) :
    a * b = @Add.add (SimplicialHomotopyGroup G (n + 1) m) _ a b := by
  refine Quot.inductionOn a fun f => Quot.inductionOn b fun g => ?_
  let α := simplicialEMHomEquivCocycles G Δ[n + 1] m f.map
  let β := simplicialEMHomEquivCocycles G Δ[n + 1] m g.map
  let fgMap : Δ[n + 1] ⟶ simplicialEM G m := (simplicialEMHomEquivCocycles G Δ[n + 1] m).symm (α + β)
  let fg : (simplicialEM G m).PtSimplex (n + 1) (simplicialEMBase G m) :=
    { map := fgMap
      comm := (simplicialEMHomEquivCocycles_comp_eq_zero_iff G ∂Δ[n + 1] m fgMap).mpr (by
        have h1 := (simplicialEMHomEquivCocycles_comp_eq_zero_iff G ∂Δ[n + 1] m f.map).mp f.comm
        have h2 := (simplicialEMHomEquivCocycles_comp_eq_zero_iff G ∂Δ[n + 1] m g.map).mp g.comm
        simpa [fgMap, α, β] using add_mem h1 h2) }
  let m1 := PtSimplex.MulStruct.mulOne f (Fin.last n)
  let m2 := PtSimplex.MulStruct.oneMul g (Fin.last n)
  let H : Δ[n + 2] ⟶ simplicialEM G m := (simplicialEMHomEquivCocycles G Δ[n + 2] m).symm
    (simplicialEMHomEquivCocycles G Δ[n + 2] m m1.map + simplicialEMHomEquivCocycles G Δ[n + 2] m m2.map)
  have hpull : ∀ (j : Fin (n + 3)),
      simplicialEMHomEquivCocycles G Δ[n + 1] m (stdSimplex.δ j ≫ H) =
        simplicialEMHomEquivCocycles G Δ[n + 1] m (stdSimplex.δ j ≫ m1.map) +
        simplicialEMHomEquivCocycles G Δ[n + 1] m (stdSimplex.δ j ≫ m2.map) := fun j => by
    apply Subtype.ext; funext σ
    change cochainMap G (stdSimplex.δ j) m (simplicialEMHomEquivCocycles G Δ[n + 2] m H).1 σ = _
    simp [H, cochainMap_apply, simplicialEMHomEquivCocycles_natural]
  have h0 : simplicialEMHomEquivCocycles G Δ[n + 1] m (SSet.const (simplicialEMBase G m)) = 0 :=
    Subtype.ext (funext fun _ => rfl)
  have h0' : simplicialEMHomEquivCocycles G Δ[n + 1] m
      (RelativeMorphism.const : (simplicialEM G m).PtSimplex (n + 1) (simplicialEMBase G m)).map = 0 := h0
  let M : PtSimplex.MulStruct f g fg (Fin.last n) :=
    ⟨H,
     (simplicialEMHomEquivCocycles G Δ[n + 1] m).injective (by rw [hpull, m1.δ_castSucc_castSucc_map, m2.δ_castSucc_castSucc_map, h0', zero_add]),
     (simplicialEMHomEquivCocycles G Δ[n + 1] m).injective (by rw [hpull, m1.δ_succ_castSucc_map, m2.δ_succ_castSucc_map]; simp [fg, fgMap, α, β]),
     (simplicialEMHomEquivCocycles G Δ[n + 1] m).injective (by rw [hpull, m1.δ_succ_succ_map, m2.δ_succ_succ_map, h0', add_zero]),
     fun j hj => (simplicialEMHomEquivCocycles G Δ[n + 1] m).injective (by rw [hpull, m1.δ_map_of_lt j hj, m2.δ_map_of_lt j hj, h0, add_zero]),
     fun j hj => (simplicialEMHomEquivCocycles G Δ[n + 1] m).injective (by rw [hpull, m1.δ_map_of_gt j hj, m2.δ_map_of_gt j hj, h0, add_zero])⟩
  change kanPiMk f * kanPiMk g = _
  rw [kanPi_mul_eq_of_mulStruct M]
  apply (simplicialEM_relRepresentability G Δ[n + 1] ∂Δ[n + 1] m).injective
  change (simplicialEM_relRepresentability G Δ[n + 1] ∂Δ[n + 1] m) (kanPiMk fg) =
    (simplicialEM_relRepresentability G Δ[n + 1] ∂Δ[n + 1] m)
      ((simplicialEM_relRepresentability G Δ[n + 1] ∂Δ[n + 1] m).symm
        (simplicialEM_relRepresentability G Δ[n + 1] ∂Δ[n + 1] m (kanPiMk f) +
         simplicialEM_relRepresentability G Δ[n + 1] ∂Δ[n + 1] m (kanPiMk g)))
  rw [Equiv.apply_symm_apply]
  change relSimpCohomologyMk G Δ[n + 1] ∂Δ[n + 1] m _ =
    relSimpCohomologyMk G Δ[n + 1] ∂Δ[n + 1] m _ + relSimpCohomologyMk G Δ[n + 1] ∂Δ[n + 1] m _
  rw [← map_add]; congr 1; apply Subtype.ext; simp [fg, fgMap, α, β]

/-- Additive equivalence `Additive (kanPi (simplicialEM G (n + 1)) 0 (n + 1)) ≃+ G`. -/
def kanPi_simplicialEM_self_succ (n : ℕ) :
    Additive (kanPi (simplicialEM G (n + 1)) (simplicialEMBase G (n + 1)) (n + 1)) ≃+ G where
  toFun x := simplicialHomotopyGroup_simplicialEM_self G (n + 1) (Additive.toMul x)
  invFun g := Additive.ofMul ((simplicialHomotopyGroup_simplicialEM_self G (n + 1)).symm g)
  left_inv x := congrArg Additive.ofMul ((simplicialHomotopyGroup_simplicialEM_self G (n + 1)).symm_apply_apply (Additive.toMul x))
  right_inv g := (simplicialHomotopyGroup_simplicialEM_self G (n + 1)).apply_symm_apply g
  map_add' x y := by
    change simplicialHomotopyGroup_simplicialEM_self G (n + 1) (Additive.toMul x * Additive.toMul y) = _
    rw [kanPi_simplicialEM_mul_eq_add G (n + 1) n]
    exact (simplicialHomotopyGroup_simplicialEM_self G (n + 1)).map_add _ _

/-- Equivalence `kanPi (simplicialEM G 0) 0 0 ≃ G`. -/
def kanPi_simplicialEM_self_zero : kanPi (simplicialEM G 0) (simplicialEMBase G 0) 0 ≃ G := (simplicialHomotopyGroup_simplicialEM_self G 0).toEquiv

/-- Vanishing of `kanPi (simplicialEM G m) 0 k` for `k ≠ m`. -/
theorem kanPi_simplicialEM_ne {k m : ℕ} (h : k ≠ m) : Subsingleton (kanPi (simplicialEM G m) (simplicialEMBase G m) k) :=
  simplicialHomotopyGroup_simplicialEM_ne G k m h

/-- Concrete non-vacuous witnesses on `K(ℤ/2, 1)` and `K(ℤ/2, 2)`. -/
theorem kanPi_kzmod2_witness :
    Nontrivial (kanPi (simplicialEM (ZMod 2) 1) (simplicialEMBase (ZMod 2) 1) 1) ∧
    Nontrivial (kanPi (simplicialEM (ZMod 2) 2) (simplicialEMBase (ZMod 2) 2) 2) ∧
    Subsingleton (kanPi (simplicialEM (ZMod 2) 2) (simplicialEMBase (ZMod 2) 2) 1) :=
  ⟨⟨Additive.toMul ((kanPi_simplicialEM_self_succ (ZMod 2) 0).symm 0),
    Additive.toMul ((kanPi_simplicialEM_self_succ (ZMod 2) 0).symm 1),
    fun h => zero_ne_one ((kanPi_simplicialEM_self_succ (ZMod 2) 0).symm.injective (Additive.toMul.injective h))⟩,
   ⟨Additive.toMul ((kanPi_simplicialEM_self_succ (ZMod 2) 1).symm 0),
    Additive.toMul ((kanPi_simplicialEM_self_succ (ZMod 2) 1).symm 1),
    fun h => zero_ne_one ((kanPi_simplicialEM_self_succ (ZMod 2) 1).symm.injective (Additive.toMul.injective h))⟩,
   kanPi_simplicialEM_ne (ZMod 2) (by omega)⟩

end SimplicialEMBridge

/-! ### 2. Cohomology Functoriality and Homotopy Invariance -/

section CohomologyInvariance

/-- Induced homomorphism on simplicial cohomology `f^* : SimpCohomology G Y n →+ SimpCohomology G X n`. -/
def cohomologyMap (G : Type) [AddCommGroup G] {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) :
    SimpCohomology G Y n →+ SimpCohomology G X n :=
  QuotientAddGroup.lift (Coboundaries G Y n)
    ((simpCohomologyMk G X n).comp
      { toFun := fun α => ⟨cochainMap G f n α.1, by
          change coboundary G X n _ = 0; rw [← cochainMap_coboundary, show coboundary G Y n α.1 = 0 from α.2, map_zero]⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) })
    (by
      obtain _ | n := n
      · intro α hα
        rw [Coboundaries, AddSubgroup.mem_bot] at hα
        subst hα; simp
      · rintro α ⟨β, hβ⟩
        rw [AddMonoidHom.mem_ker]; change simpCohomologyMk G X (n + 1) _ = 0
        rw [simpCohomologyMk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        refine ⟨cochainMap G f n β, Subtype.ext ?_⟩
        change coboundary G X n (cochainMap G f n β) = cochainMap G f (n + 1) α.1
        rw [← cochainMap_coboundary]; exact congrArg (cochainMap G f (n + 1)) (congrArg Subtype.val hβ))

@[simp] lemma cohomologyMap_mk (G : Type) [AddCommGroup G] {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ)
    (α : Cocycles G Y n) :
    cohomologyMap G f n (simpCohomologyMk G Y n α) =
      simpCohomologyMk G X n ⟨cochainMap G f n α.1, by
        change coboundary G X n _ = 0; rw [← cochainMap_coboundary, show coboundary G Y n α.1 = 0 from α.2, map_zero]⟩ := rfl

lemma cohomologyMap_id (G : Type) [AddCommGroup G] (X : SSet.{0}) (n : ℕ) : cohomologyMap G (𝟙 X) n = AddMonoidHom.id _ := by ext α; rfl

lemma cohomologyMap_comp (G : Type) [AddCommGroup G] {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    cohomologyMap G (f ≫ g) n = (cohomologyMap G f n).comp (cohomologyMap G g n) := by ext α; rfl

/-- Simplicially homotopic maps induce the same map on `SimpCohomology G _ n`. -/
theorem cohomologyMap_eq_of_homotopy (G : Type) [AddCommGroup G] {X Y : SSet.{0}}
    {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y) (h0 : ι₀ ≫ H = f) (h1 : ι₁ ≫ H = g) (n : ℕ) :
    cohomologyMap G f n = cohomologyMap G g n := by
  ext α
  change cohomologyMap G f n (simpCohomologyMk G Y n α) = cohomologyMap G g n (simpCohomologyMk G Y n α)
  rw [cohomologyMap_mk, cohomologyMap_mk, ← sub_eq_zero, ← map_sub,
    simpCohomologyMk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  obtain _ | n := n
  · rw [Coboundaries, AddSubgroup.mem_bot]
    apply Subtype.ext; funext x
    have hη : coboundary G (X ⊗ Δ[1]) 0 (cochainMap G H 0 α.1) = 0 := by
      rw [← cochainMap_coboundary, show coboundary G Y 0 α.1 = 0 from α.2, map_zero]
    have h1x := congrFun hη (X.map (⦋1⦌.const ⦋0⦌ 0).op x, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    change (∑ i : Fin 2, (-1 : ℤ) ^ i.1 • α.1 (H.app (op ⦋0⦌) ((X ⊗ Δ[1]).δ i (X.map (⦋1⦌.const ⦋0⦌ 0).op x, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) = 0 at h1x
    rw [Fin.sum_univ_two] at h1x
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul] at h1x
    have hface : ∀ (j : Fin 2), X.map (SimplexCategory.δ j).op (X.map (⦋1⦌.const ⦋0⦌ 0).op x) = x := fun j => by
      rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp,
        show SimplexCategory.δ j ≫ ⦋1⦌.const ⦋0⦌ 0 = 𝟙 ⦋0⦌ from by
          ext i; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((SimplexCategory.δ j ≫ ⦋1⦌.const ⦋0⦌ 0).toOrderHom i).2)).trans
            (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((𝟙 ⦋0⦌ : ⦋0⦌ ⟶ ⦋0⦌).toOrderHom i).2)).symm, op_id, X.map_id]; rfl
    have hg' : H.app (op ⦋0⦌) ((X ⊗ Δ[1]).δ 0 (X.map (⦋1⦌.const ⦋0⦌ 0).op x, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        g.app (op ⦋0⦌) x := by
      rw [← h1]; change H.app (op ⦋0⦌) _ = H.app (op ⦋0⦌) (ι₁.app (op ⦋0⦌) x)
      congr 1; apply Prod.ext (hface 0); apply stdSimplex.objEquiv.injective; ext a; fin_cases a; rfl
    have hf' : H.app (op ⦋0⦌) ((X ⊗ Δ[1]).δ 1 (X.map (⦋1⦌.const ⦋0⦌ 0).op x, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        f.app (op ⦋0⦌) x := by
      rw [← h0]; change H.app (op ⦋0⦌) _ = H.app (op ⦋0⦌) (ι₀.app (op ⦋0⦌) x)
      congr 1; apply Prod.ext (hface 1); apply stdSimplex.objEquiv.injective; ext a; fin_cases a; rfl
    rw [hg', hf'] at h1x
    change α.1 (f.app (op ⦋0⦌) x) - α.1 (g.app (op ⦋0⦌) x) = 0
    have := eq_neg_of_add_eq_zero_left h1x; rw [neg_neg] at this; exact sub_eq_zero.mpr this.symm
  · refine ⟨-prismHomotopy G X n (cochainMap G H (n + 1) α.1), Subtype.ext ?_⟩
    have hid := prismHomotopy_identity G X n (cochainMap G H (n + 1) α.1)
    have hη : coboundary G (X ⊗ Δ[1]) (n + 1) (cochainMap G H (n + 1) α.1) = 0 := by
      rw [← cochainMap_coboundary, show coboundary G Y (n + 1) α.1 = 0 from α.2, map_zero]
    rw [hη, map_zero, add_zero, ← cochainMap_comp, ← cochainMap_comp, h0, h1] at hid
    change coboundary G X n (-prismHomotopy G X n (cochainMap G H (n + 1) α.1)) =
      cochainMap G f (n + 1) α.1 - cochainMap G g (n + 1) α.1
    rw [map_neg, hid, neg_sub]

end CohomologyInvariance

/-! ### 3. Eilenberg Subcomplex and Cylinder Filling -/

section EilenbergCore

/-- The `m`-th Eilenberg subcomplex of `(X, x₀)`: simplices whose `< m`-faces are constant at `x₀`. -/
def eilenbergSub (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ) : X.Subcomplex where
  obj q := fun σ => ∀ (k : ℕ), k < m → ∀ (φ : ⦋k⦌ ⟶ q.unop), X.map φ.op σ = constSimplex x₀ k
  map {p q} ψ σ hσ k hk φ := by
    rw [← ConcreteCategory.comp_apply, ← X.map_comp]; exact hσ k hk (φ ≫ ψ.unop)

/-- Canonical basepoint of `eilenbergSub X x₀ m`. -/
def eilenbergSubBase (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ) : (eilenbergSub X x₀ m : SSet.{0}) _⦋0⦌ :=
  ⟨x₀, fun k _ φ => by
    have hφ : φ = ⦋k⦌.const ⦋0⦌ 0 := by ext i; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φ.toOrderHom i).2)
    rw [hφ]⟩

lemma eilenbergSub_const_mem (X : SSet.{0}) (x₀ : X _⦋0⦌) (m d : ℕ) :
    constSimplex x₀ d ∈ (eilenbergSub X x₀ m).obj (op ⦋d⦌) := by
  intro k _ φ
  change X.map φ.op (X.map (⦋d⦌.const ⦋0⦌ 0).op x₀) = _
  rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp]
  have h : φ ≫ ⦋d⦌.const ⦋0⦌ 0 = ⦋k⦌.const ⦋0⦌ 0 := by
    ext i; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((φ ≫ ⦋d⦌.const ⦋0⦌ 0).toOrderHom i).2)
  rw [h]

lemma eilenbergSub_eq_const_of_lt {X : SSet.{0}} {x₀ : X _⦋0⦌} {m d : ℕ} (hd : d < m)
    {σ : X _⦋d⦌} (hσ : σ ∈ (eilenbergSub X x₀ m).obj (op ⦋d⦌)) : σ = constSimplex x₀ d := by
  have h := hσ d hd (𝟙 ⦋d⦌); simpa [op_id] using h

/-- Any order-preserving map `φ : ⦋k⦌ ⟶ ⦋q + 1⦌` with `k + 1 ≤ q` misses some `j ≠ i`,
hence factors through `SimplexCategory.δ j`. -/
lemma simplexHom_factors_through_δ_ne {k q : ℕ} (hkq : k + 1 ≤ q) (i : Fin (q + 2))
    (φ : ⦋k⦌ ⟶ ⦋q + 1⦌) : ∃ (j : Fin (q + 2)) (_ : j ≠ i) (ψ : ⦋k⦌ ⟶ ⦋q⦌), φ = ψ ≫ SimplexCategory.δ j := by
  have hcard : (Finset.image (fun a : Fin (k + 1) => φ.toOrderHom a) Finset.univ ∪ {i}).card <
      (Finset.univ : Finset (Fin (q + 2))).card := by
    calc (Finset.image _ Finset.univ ∪ {i}).card
        ≤ (Finset.image _ Finset.univ).card + ({i} : Finset (Fin (q + 2))).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin (k + 1))).card + 1 := Nat.add_le_add Finset.card_image_le (by simp)
      _ = k + 2 := by simp
      _ < q + 2 := by omega
      _ = (Finset.univ : Finset (Fin (q + 2))).card := by simp
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hji : j ≠ i := fun h => hj (Finset.mem_union_right _ (by simp [h]))
  have hjim : ∀ a : Fin (k + 1), φ.toOrderHom a ≠ j := fun a ha =>
    hj (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩))
  let ψ : ⦋k⦌ ⟶ ⦋q⦌ := SimplexCategory.Hom.mk
    ⟨fun a => if h : (φ.toOrderHom a).1 < j.1 then ⟨(φ.toOrderHom a).1, by have : j.1 < q + 2 := j.2; change _ < q + 1; omega⟩
              else ⟨(φ.toOrderHom a).1 - 1, by have : (φ.toOrderHom a).1 < q + 2 := (φ.toOrderHom a).2; change _ < q + 1; omega⟩,
     fun a b hab => by
       have hmono : (φ.toOrderHom a).1 ≤ (φ.toOrderHom b).1 := φ.toOrderHom.monotone hab
       have hne_a : (φ.toOrderHom a).1 ≠ j.1 := fun h => hjim a (Fin.ext h)
       have hne_b : (φ.toOrderHom b).1 ≠ j.1 := fun h => hjim b (Fin.ext h)
       change (if h : _ then _ else _ : Fin (q + 1)).1 ≤ (if h : _ then _ else _ : Fin (q + 1)).1
       split_ifs <;> dsimp only <;> omega⟩
  refine ⟨j, hji, ψ, ?_⟩
  ext a
  have hne : (φ.toOrderHom a).1 ≠ j.1 := fun h => hjim a (Fin.ext h)
  change (φ.toOrderHom a).1 = (j.succAbove (ψ.toOrderHom a)).1
  by_cases hlt : (φ.toOrderHom a).1 < j.1
  · have hval : (ψ.toOrderHom a).1 = (φ.toOrderHom a).1 := by
      change (if h : (φ.toOrderHom a).1 < j.1 then _ else _ : Fin (q + 1)).1 = _; rw [dif_pos hlt]
    have hcast : (ψ.toOrderHom a).castSucc < j := by change (ψ.toOrderHom a).1 < j.1; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hcast]; exact hval.symm
  · have hval : (ψ.toOrderHom a).1 = (φ.toOrderHom a).1 - 1 := by
      change (if h : (φ.toOrderHom a).1 < j.1 then _ else _ : Fin (q + 1)).1 = _; rw [dif_neg hlt]
    have hge : j ≤ (ψ.toOrderHom a).castSucc := by change j.1 ≤ (ψ.toOrderHom a).1; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.val_succ]; omega

/-- Every Eilenberg subcomplex `eilenbergSub X x₀ m` of a Kan complex `X` is a Kan complex. -/
instance eilenbergSub_kanComplex (X : SSet.{0}) [KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ) :
    KanComplex (eilenbergSub X x₀ m) := by
  rw [KanComplex.iff]; intro q i f hf
  by_cases hqm : q < m
  · let c : Δ[q + 1] ⟶ eilenbergSub X x₀ m := SSet.const (eilenbergSubBase X x₀ m)
    refine ⟨c, fun j hj => ?_⟩
    rw [← cancel_mono (eilenbergSub X x₀ m).ι, Category.assoc]
    apply SSet.yonedaEquiv.injective
    exact (eilenbergSub_eq_const_of_lt hqm (SSet.yonedaEquiv (f j hj)).2).symm
  · have hcomp : horn.IsCompatible (fun j hj => f j hj ≫ (eilenbergSub X x₀ m).ι) := by
      obtain _ | q := q; · simp
      rw [horn.isCompatible_iff]; intro j l hj hl hjl; rw [← Category.assoc, ← Category.assoc, hf j l hj hl hjl]
    let φ : Δ[q + 1] ⟶ X := hcomp.liftOfKanComplex
    have hφ_mem : SSet.yonedaEquiv φ ∈ (eilenbergSub X x₀ m).obj (op ⦋q + 1⦌) := by
      intro k hk ψ
      obtain ⟨j, hji, ψ', rfl⟩ := simplexHom_factors_through_δ_ne (by omega) i ψ
      have h1 : X.map (ψ' ≫ SimplexCategory.δ j).op (SSet.yonedaEquiv φ) =
          X.map ψ'.op (SSet.yonedaEquiv (stdSimplex.δ j ≫ φ)) := by
        rw [op_comp, X.map_comp, ConcreteCategory.comp_apply]; congr 1
        have hnat := ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ j).op) (stdSimplex.objEquiv.symm (𝟙 ⦋q + 1⦌))
        simp only [ConcreteCategory.comp_apply] at hnat
        exact hnat.symm.trans (congrArg (φ.app (op ⦋q⦌)) (stdSimplex.objEquiv.injective (by
          change SimplexCategory.δ j ≫ 𝟙 ⦋q + 1⦌ = 𝟙 ⦋q⦌ ≫ SimplexCategory.δ j
          rw [Category.comp_id, Category.id_comp])))
      rw [h1, hcomp.δ_liftOfKanComplex j hji]
      exact (SSet.yonedaEquiv (f j hji)).2 k hk ψ'
    refine ⟨Subcomplex.lift φ (by
      rintro ⟨⟨d⟩⟩ _ ⟨σ, rfl⟩
      have hnat := ConcreteCategory.congr_hom (φ.naturality (stdSimplex.objEquiv σ).op) (stdSimplex.objEquiv.symm (𝟙 ⦋q + 1⦌))
      simp only [ConcreteCategory.comp_apply] at hnat
      have hσeq : (Δ[q + 1]).map (stdSimplex.objEquiv σ).op (stdSimplex.objEquiv.symm (𝟙 ⦋q + 1⦌)) = σ :=
        stdSimplex.objEquiv.injective (by
          change stdSimplex.objEquiv σ ≫ 𝟙 ⦋q + 1⦌ = stdSimplex.objEquiv σ
          exact Category.comp_id _)
      rw [hσeq] at hnat
      rw [hnat]; exact (eilenbergSub X x₀ m).map (stdSimplex.objEquiv σ).op hφ_mem), fun j hj => ?_⟩
    rw [← cancel_mono (eilenbergSub X x₀ m).ι, Category.assoc]; exact hcomp.δ_liftOfKanComplex j hj

/-- Every Kan complex `X` is fibrant: `terminal.from X` is a Kan fibration. -/
lemma fibration_terminal_from (X : SSet.{0}) [KanComplex X] : HomotopicalAlgebra.Fibration (terminal.from X) := by
  rw [modelCategoryQuillen.fibration_iff]; rintro _ _ _ h
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h; obtain ⟨k, ⟨i⟩⟩ := h
  refine ⟨fun {f g} _ => ?_⟩; obtain ⟨σ, hσ⟩ := KanComplex.hornFilling f
  exact ⟨⟨⟨σ, hσ.symm, terminal.hom_ext _ _⟩⟩⟩

/-- Any map out of the domain of an anodyne extension into a Kan complex extends across it. -/
lemma anodyne_extend {A B F : SSet.{0}} [KanComplex F] {i : A ⟶ B} (hi : anodyneExtensions i) (f : A ⟶ F) :
    ∃ g : B ⟶ F, i ≫ g = f := by
  have : HomotopicalAlgebra.Fibration (terminal.from F) := fibration_terminal_from F
  have : HasLiftingProperty i (terminal.from F) := hi _ ((modelCategoryQuillen.fibration_iff _).mp inferInstance)
  have sq : CommSq f i (terminal.from F) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

private lemma mem_unionProd {X Y : SSet.{0}} {A : X.Subcomplex} {B : Y.Subcomplex} {q : ℕ}
    {x : X _⦋q⦌} {y : Y _⦋q⦌} :
    ((x, y) : (X ⊗ Y) _⦋q⦌) ∈ (A.unionProd B).obj (op ⦋q⦌) ↔ y ∈ B.obj (op ⦋q⦌) ∨ x ∈ A.obj (op ⦋q⦌) :=
  Subcomplex.mem_unionProd_iff (S := A) (T := B) (x := (x, y))

private lemma ι₀_app_eq {X : SSet.{0}} {q : ℕ} (σ : X _⦋q⦌) :
    (ι₀ : X ⟶ X ⊗ Δ[1]).app (op ⦋q⦌) σ =
      (σ, (stdSimplex.δ (1 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0))) := by
  apply Prod.ext rfl; apply stdSimplex.objEquiv.injective; ext a
  change (0 : ℕ) = ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0).1; simp [SimplexCategory.δ, Fin.succAbove]

private lemma ι₁_app_eq {X : SSet.{0}} {q : ℕ} (σ : X _⦋q⦌) :
    (ι₁ : X ⟶ X ⊗ Δ[1]).app (op ⦋q⦌) σ =
      (σ, (stdSimplex.δ (0 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0))) := by
  apply Prod.ext rfl; apply stdSimplex.objEquiv.injective; ext a
  change (1 : ℕ) = ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0).1; simp [SimplexCategory.δ, Fin.succAbove]

/-- Extend `(u : Δ[d] ⟶ F)` at `t = 0` and `(h : ∂Δ[d] ⊗ Δ[1] ⟶ F)` agreeing on `∂Δ[d] ⊗ {0}`
to a cylinder `Δ[d] ⊗ Δ[1] ⟶ F`. -/
lemma exists_cylinder_fill {F : SSet.{0}} [KanComplex F] {d : ℕ}
    (u : Δ[d] ⟶ F) (h : (∂Δ[d] : SSet.{0}) ⊗ Δ[1] ⟶ F) (hcomm : ∂Δ[d].ι ≫ u = ι₀ ≫ h) :
    ∃ K : Δ[d] ⊗ Δ[1] ⟶ F, ι₀ ≫ K = u ∧ (∂Δ[d].ι ▷ Δ[1]) ≫ K = h := by
  let U : (Δ[d] ⊗ Δ[1]).Subcomplex := ∂Δ[d].unionProd Λ[1, 0]
  have hU : anodyneExtensions U.ι := anodyneExtensions_unionProd_ι ∂Δ[d] Λ[1, 0] (anodyneExtensions.horn_ι 0)
  have hhorn0 : ∀ {q : ℕ} (τ : Δ[1] _⦋q⦌), τ ∈ Λ[1, 0].obj (op ⦋q⦌) →
      τ = (stdSimplex.δ (1 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0)) := by
    intro q τ hτ; apply stdSimplex.objEquiv.injective; ext a
    have hmem : ((stdSimplex.objEquiv τ).toOrderHom a).1 = 0 := by
      by_contra ha
      have h1 : (stdSimplex.objEquiv τ).toOrderHom a = 1 :=
        Fin.ext (by have : ((stdSimplex.objEquiv τ).toOrderHom a).1 < 2 := ((stdSimplex.objEquiv τ).toOrderHom a).2; change _ = 1; omega)
      exact hτ (by
        ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        fin_cases x
        · exact Or.inr rfl
        · exact Or.inl ⟨a, h1⟩)
    change ((stdSimplex.objEquiv τ).toOrderHom a).1 = ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0).1
    rw [hmem]; simp [SimplexCategory.δ, Fin.succAbove]
  let g : (U : SSet.{0}) ⟶ F :=
    { app := fun q => TypeCat.ofHom fun x =>
        if hx : x.1.1 ∈ ∂Δ[d].obj q then h.app q (⟨x.1.1, hx⟩, x.1.2) else u.app q x.1.1
      naturality := fun ⟨⟨p⟩⟩ ⟨⟨q⟩⟩ ψ => by
        ext ⟨⟨σ, τ⟩, hστ⟩
        change (if hx : (Δ[d]).map ψ σ ∈ ∂Δ[d].obj (op ⦋q⦌) then _ else _) =
          F.map ψ (if hx : σ ∈ ∂Δ[d].obj (op ⦋p⦌) then _ else _)
        by_cases hσ : σ ∈ ∂Δ[d].obj (op ⦋p⦌)
        · have hσ' : (Δ[d]).map ψ σ ∈ ∂Δ[d].obj (op ⦋q⦌) := ∂Δ[d].map ψ hσ
          rw [dif_pos hσ, dif_pos hσ']
          exact ConcreteCategory.congr_hom (h.naturality ψ) ((⟨σ, hσ⟩, τ) : (∂Δ[d].toSSet ⊗ Δ[1]) _⦋p⦌)
        · have hτ : τ ∈ Λ[1, 0].obj (op ⦋p⦌) := (mem_unionProd.mp hστ).resolve_right hσ
          have hτ' : (Δ[1]).map ψ τ ∈ Λ[1, 0].obj (op ⦋q⦌) := Λ[1, 0].map ψ hτ
          rw [dif_neg hσ]
          by_cases hσ' : (Δ[d]).map ψ σ ∈ ∂Δ[d].obj (op ⦋q⦌)
          · rw [dif_pos hσ']
            have happ := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋q⦌)) ⟨(Δ[d]).map ψ σ, hσ'⟩
            change u.app (op ⦋q⦌) ((Δ[d]).map ψ σ) = h.app (op ⦋q⦌) (ι₀.app (op ⦋q⦌) ⟨(Δ[d]).map ψ σ, hσ'⟩) at happ
            have hu := ConcreteCategory.congr_hom (u.naturality ψ) σ
            change u.app (op ⦋q⦌) ((Δ[d]).map ψ σ) = F.map ψ (u.app (op ⦋p⦌) σ) at hu
            rw [← hu, happ, ι₀_app_eq (X := (∂Δ[d] : SSet.{0})) ⟨(Δ[d]).map ψ σ, hσ'⟩]
            exact congrArg (h.app (op ⦋q⦌)) (Prod.ext rfl (hhorn0 ((Δ[1]).map ψ τ) hτ'))
          · rw [dif_neg hσ']; exact ConcreteCategory.congr_hom (u.naturality ψ) σ }
  obtain ⟨K, hK⟩ := anodyne_extend hU g
  refine ⟨K, ?_, ?_⟩
  · ext ⟨⟨q⟩⟩ σ
    have hmem : ((σ, (stdSimplex.δ (1 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0))) : (Δ[d] ⊗ Δ[1]) _⦋q⦌) ∈ U.obj (op ⦋q⦌) :=
      mem_unionProd.mpr (Or.inl (fun hall => by
        rcases (hall ▸ Set.mem_univ (1 : Fin 2) : (1 : Fin 2) ∈ Set.range _ ∪ {0}) with ⟨a, ha⟩ | h0
        · have : (0 : ℕ) = 1 := congrArg Fin.val ha; omega
        · simp at h0))
    have hK' : K.app (op ⦋q⦌) (σ, (stdSimplex.δ (1 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0))) =
        g.app (op ⦋q⦌) ⟨_, hmem⟩ := ConcreteCategory.congr_hom (NatTrans.congr_app hK (op ⦋q⦌)) ⟨_, hmem⟩
    change K.app (op ⦋q⦌) (ι₀.app (op ⦋q⦌) σ) = u.app (op ⦋q⦌) σ
    rw [ι₀_app_eq, hK']; change (if hx : σ ∈ ∂Δ[d].obj (op ⦋q⦌) then _ else _) = _; split_ifs with hσ
    · have happ := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋q⦌)) ⟨σ, hσ⟩
      change u.app (op ⦋q⦌) σ = h.app (op ⦋q⦌) (ι₀.app (op ⦋q⦌) ⟨σ, hσ⟩) at happ
      rw [happ, ι₀_app_eq (X := (∂Δ[d] : SSet.{0})) ⟨σ, hσ⟩]
    · rfl
  · ext ⟨⟨q⟩⟩ ⟨⟨σ, hσ⟩, τ⟩
    have hmem : ((σ, τ) : (Δ[d] ⊗ Δ[1]) _⦋q⦌) ∈ U.obj (op ⦋q⦌) := mem_unionProd.mpr (Or.inr hσ)
    have hK' : K.app (op ⦋q⦌) (σ, τ) = g.app (op ⦋q⦌) ⟨(σ, τ), hmem⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hK (op ⦋q⦌)) ⟨(σ, τ), hmem⟩
    change K.app (op ⦋q⦌) (σ, τ) = h.app (op ⦋q⦌) (⟨σ, hσ⟩, τ)
    rw [hK']; change (if hx : σ ∈ ∂Δ[d].obj (op ⦋q⦌) then _ else _) = _; rw [dif_pos hσ]

/-- Compose cylinders `K, L : Δ[d] ⊗ Δ[1] ⟶ F` with `ι₁ ≫ K = ι₀ ≫ L` where `L` is constant
on `∂Δ[d] ⊗ Δ[1]`, producing `H : Δ[d] ⊗ Δ[1] ⟶ F` with `ι₀ ≫ H = ι₀ ≫ K`, `ι₁ ≫ H = ι₁ ≫ L`,
and `(∂Δ[d].ι ▷ Δ[1]) ≫ H = (∂Δ[d].ι ▷ Δ[1]) ≫ K`. -/
lemma exists_cylinder_comp {F : SSet.{0}} [KanComplex F] {d : ℕ}
    (K L : Δ[d] ⊗ Δ[1] ⟶ F) (hKL : ι₁ ≫ K = ι₀ ≫ L)
    (hLb : (∂Δ[d].ι ▷ Δ[1]) ≫ L = fst _ _ ≫ ∂Δ[d].ι ≫ ι₁ ≫ K) :
    ∃ H : Δ[d] ⊗ Δ[1] ⟶ F, ι₀ ≫ H = ι₀ ≫ K ∧ ι₁ ≫ H = ι₁ ≫ L ∧
      (∂Δ[d].ι ▷ Δ[1]) ≫ H = (∂Δ[d].ι ▷ Δ[1]) ≫ K := by
  let U : (Δ[d] ⊗ Δ[2]).Subcomplex := ∂Δ[d].unionProd Λ[2, 1]
  have hU : anodyneExtensions U.ι := anodyneExtensions_unionProd_ι ∂Δ[d] Λ[2, 1] (anodyneExtensions.horn_ι 1)
  let σ1 : Δ[2] ⟶ Δ[1] := stdSimplex.σ 1
  have hδ2_σ1 : stdSimplex.δ (2 : Fin 3) ≫ σ1 = 𝟙 Δ[1] := by
    change stdSimplex.{0}.map _ ≫ stdSimplex.{0}.map _ = _
    rw [← Functor.map_comp stdSimplex.{0}, show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ from by ext a; fin_cases a <;> rfl]
    exact stdSimplex.{0}.map_id ⦋1⦌
  have hδ1_σ1 : stdSimplex.δ (1 : Fin 3) ≫ σ1 = 𝟙 Δ[1] := by
    change stdSimplex.{0}.map _ ≫ stdSimplex.{0}.map _ = _
    rw [← Functor.map_comp stdSimplex.{0}, show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ from by ext a; fin_cases a <;> rfl]
    exact stdSimplex.{0}.map_id ⦋1⦌
  have hδ0_σ1 : ∀ {q : ℕ} (τ : Δ[1] _⦋q⦌),
      σ1.app (op ⦋q⦌) ((stdSimplex.δ (0 : Fin 3)).app (op ⦋q⦌) τ) =
        (stdSimplex.δ (0 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0)) := by
    intro q τ; apply stdSimplex.objEquiv.injective; ext a
    change ((SimplexCategory.σ (1 : Fin 2)).toOrderHom ((SimplexCategory.δ (0 : Fin 3)).toOrderHom ((stdSimplex.objEquiv τ).toOrderHom a))).1 =
      ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0).1
    generalize (stdSimplex.objEquiv τ).toOrderHom a = v; fin_cases v <;> rfl
  let toFace2 : ∀ {q : ℕ} (τ : Δ[2] _⦋q⦌), (∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 2) → Δ[1] _⦋q⦌ :=
    fun τ hτ => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun a => ⟨((stdSimplex.objEquiv τ).toOrderHom a).1, by
          have : ((stdSimplex.objEquiv τ).toOrderHom a).1 < 3 := ((stdSimplex.objEquiv τ).toOrderHom a).2
          have : ((stdSimplex.objEquiv τ).toOrderHom a).1 ≠ 2 := fun h => hτ a (Fin.ext h); change _ < 2; omega⟩,
       fun a b hab => (stdSimplex.objEquiv τ).toOrderHom.monotone hab⟩)
  let toFace0 : ∀ {q : ℕ} (τ : Δ[2] _⦋q⦌), (∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0) → Δ[1] _⦋q⦌ :=
    fun τ hτ => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun a => ⟨((stdSimplex.objEquiv τ).toOrderHom a).1 - 1, by
          have : ((stdSimplex.objEquiv τ).toOrderHom a).1 < 3 := ((stdSimplex.objEquiv τ).toOrderHom a).2
          change _ < 2; omega⟩,
       fun a b hab => Nat.sub_le_sub_right ((stdSimplex.objEquiv τ).toOrderHom.monotone hab) 1⟩)
  have hface2_eq : ∀ {q : ℕ} (τ : Δ[2] _⦋q⦌) (hτ : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 2),
      (stdSimplex.δ (2 : Fin 3)).app (op ⦋q⦌) (toFace2 τ hτ) = τ := by
    intro q τ hτ; apply stdSimplex.objEquiv.injective; ext a
    have hlt : ((stdSimplex.objEquiv τ).toOrderHom a).1 < 2 := by
      have : ((stdSimplex.objEquiv τ).toOrderHom a).1 < 3 := ((stdSimplex.objEquiv τ).toOrderHom a).2
      have : ((stdSimplex.objEquiv τ).toOrderHom a).1 ≠ 2 := fun h => hτ a (Fin.ext h); omega
    change ((2 : Fin 3).succAbove ((stdSimplex.objEquiv (toFace2 τ hτ)).toOrderHom a)).1 = _
    rw [Fin.succAbove_of_castSucc_lt _ _ (by change ((stdSimplex.objEquiv τ).toOrderHom a).1 < 2; exact hlt)]; rfl
  have hface0_eq : ∀ {q : ℕ} (τ : Δ[2] _⦋q⦌) (hτ : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0),
      (stdSimplex.δ (0 : Fin 3)).app (op ⦋q⦌) (toFace0 τ hτ) = τ := by
    intro q τ hτ; apply stdSimplex.objEquiv.injective; ext a
    have hpos : 0 < ((stdSimplex.objEquiv τ).toOrderHom a).1 := Nat.pos_of_ne_zero (fun h => hτ a (Fin.ext h))
    change ((0 : Fin 3).succAbove ((stdSimplex.objEquiv (toFace0 τ hτ)).toOrderHom a)).1 = _
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.zero_le _), Fin.val_succ]
    change ((stdSimplex.objEquiv τ).toOrderHom a).1 - 1 + 1 = _; omega
  have hhorn21 : ∀ {q : ℕ} (τ : Δ[2] _⦋q⦌), τ ∈ Λ[2, 1].obj (op ⦋q⦌) →
      (∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 2) ∨ (∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0) := by
    intro q τ hτ; by_contra h; push Not at h; obtain ⟨⟨a2, ha2⟩, ⟨a0, ha0⟩⟩ := h
    exact hτ (by
      ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      fin_cases x
      · exact Or.inl ⟨a0, ha0⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨a2, ha2⟩)
  have hboth : ∀ {q : ℕ} (σ : Δ[d] _⦋q⦌) (τ : Δ[2] _⦋q⦌)
      (h2 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 2) (h0 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0),
      K.app (op ⦋q⦌) (σ, toFace2 τ h2) = L.app (op ⦋q⦌) (σ, toFace0 τ h0) := by
    intro q σ τ h2 h0
    have h1 : ∀ a, ((stdSimplex.objEquiv τ).toOrderHom a).1 = 1 := fun a => by
      have : ((stdSimplex.objEquiv τ).toOrderHom a).1 < 3 := ((stdSimplex.objEquiv τ).toOrderHom a).2
      have : ((stdSimplex.objEquiv τ).toOrderHom a).1 ≠ 2 := fun h => h2 a (Fin.ext h)
      have : ((stdSimplex.objEquiv τ).toOrderHom a).1 ≠ 0 := fun h => h0 a (Fin.ext h); omega
    have hf2 : toFace2 τ h2 = (stdSimplex.δ (0 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0)) := by
      apply stdSimplex.objEquiv.injective; ext a; change ((stdSimplex.objEquiv τ).toOrderHom a).1 = 1; exact h1 a
    have hf0 : toFace0 τ h0 = (stdSimplex.δ (1 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0)) := by
      apply stdSimplex.objEquiv.injective; ext a; change ((stdSimplex.objEquiv τ).toOrderHom a).1 - 1 = 0; rw [h1 a]
    rw [hf2, hf0]
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hKL (op ⦋q⦌)) σ
    change K.app (op ⦋q⦌) (ι₁.app (op ⦋q⦌) σ) = L.app (op ⦋q⦌) (ι₀.app (op ⦋q⦌) σ) at this
    rwa [ι₁_app_eq, ι₀_app_eq] at this
  have hb2 : ∀ {q : ℕ} (σ : Δ[d] _⦋q⦌) (τ : Δ[2] _⦋q⦌) (h2 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 2),
      K.app (op ⦋q⦌) (σ, σ1.app (op ⦋q⦌) τ) = K.app (op ⦋q⦌) (σ, toFace2 τ h2) := by
    intro q σ τ h2
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hδ2_σ1 (op ⦋q⦌)) (toFace2 τ h2)
    change σ1.app (op ⦋q⦌) ((stdSimplex.δ (2 : Fin 3)).app (op ⦋q⦌) (toFace2 τ h2)) = toFace2 τ h2 at h
    rw [hface2_eq τ h2] at h; rw [h]
  have hb0 : ∀ {q : ℕ} (σ : Δ[d] _⦋q⦌) (hσ : σ ∈ ∂Δ[d].obj (op ⦋q⦌)) (τ : Δ[2] _⦋q⦌)
      (h0 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0),
      K.app (op ⦋q⦌) (σ, σ1.app (op ⦋q⦌) τ) = L.app (op ⦋q⦌) (σ, toFace0 τ h0) := by
    intro q σ hσ τ h0
    have h := hδ0_σ1 (toFace0 τ h0); rw [hface0_eq τ h0] at h; rw [h]
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hLb (op ⦋q⦌)) ((⟨σ, hσ⟩, toFace0 τ h0) : (∂Δ[d].toSSet ⊗ Δ[1]) _⦋q⦌)
    change L.app (op ⦋q⦌) (σ, toFace0 τ h0) = K.app (op ⦋q⦌) (ι₁.app (op ⦋q⦌) σ) at this
    rw [ι₁_app_eq] at this; exact this.symm
  let g : (U : SSet.{0}) ⟶ F :=
    { app := fun ⟨⟨q⟩⟩ => TypeCat.ofHom fun x =>
        if hσ : x.1.1 ∈ ∂Δ[d].obj (op ⦋q⦌) then K.app (op ⦋q⦌) (x.1.1, σ1.app (op ⦋q⦌) x.1.2)
        else if h2 : ∀ a, (stdSimplex.objEquiv x.1.2).toOrderHom a ≠ 2 then K.app (op ⦋q⦌) (x.1.1, toFace2 x.1.2 h2)
        else L.app (op ⦋q⦌) (x.1.1, toFace0 x.1.2 ((hhorn21 x.1.2 ((mem_unionProd.mp x.2).resolve_right hσ)).resolve_left h2))
      naturality := fun ⟨⟨p⟩⟩ ⟨⟨q⟩⟩ ψ => by
        ext ⟨⟨σ, τ⟩, hστ⟩
        change (if hσ : (Δ[d]).map ψ σ ∈ ∂Δ[d].obj (op ⦋q⦌) then _ else _) =
          F.map ψ (if hσ : σ ∈ ∂Δ[d].obj (op ⦋p⦌) then _ else _)
        by_cases hσ : σ ∈ ∂Δ[d].obj (op ⦋p⦌)
        · have hσ' : (Δ[d]).map ψ σ ∈ ∂Δ[d].obj (op ⦋q⦌) := ∂Δ[d].map ψ hσ
          rw [dif_pos hσ, dif_pos hσ']
          have hσ1 := ConcreteCategory.congr_hom (σ1.naturality ψ) τ
          have hK := ConcreteCategory.congr_hom (K.naturality ψ) ((σ, σ1.app (op ⦋p⦌) τ) : (Δ[d] ⊗ Δ[1]) _⦋p⦌)
          change σ1.app (op ⦋q⦌) ((Δ[2]).map ψ τ) = (Δ[1]).map ψ (σ1.app (op ⦋p⦌) τ) at hσ1
          change K.app (op ⦋q⦌) ((Δ[d]).map ψ σ, (Δ[1]).map ψ (σ1.app (op ⦋p⦌) τ)) = F.map ψ (K.app (op ⦋p⦌) (σ, σ1.app (op ⦋p⦌) τ)) at hK
          change K.app (op ⦋q⦌) ((Δ[d]).map ψ σ, σ1.app (op ⦋q⦌) ((Δ[2]).map ψ τ)) = _
          rw [← hK, hσ1]
        · rw [dif_neg hσ]
          by_cases h2 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 2
          · have h2' : ∀ a, (stdSimplex.objEquiv ((Δ[2]).map ψ τ)).toOrderHom a ≠ 2 := fun a => h2 (ψ.unop.toOrderHom a)
            rw [dif_pos h2]
            have hK := ConcreteCategory.congr_hom (K.naturality ψ) ((σ, toFace2 τ h2) : (Δ[d] ⊗ Δ[1]) _⦋p⦌)
            change K.app (op ⦋q⦌) ((Δ[d]).map ψ σ, (Δ[1]).map ψ (toFace2 τ h2)) = F.map ψ (K.app (op ⦋p⦌) (σ, toFace2 τ h2)) at hK
            rw [show (Δ[1]).map ψ (toFace2 τ h2) = toFace2 ((Δ[2]).map ψ τ) h2' from by apply stdSimplex.objEquiv.injective; ext a; rfl] at hK
            by_cases hσ' : (Δ[d]).map ψ σ ∈ ∂Δ[d].obj (op ⦋q⦌)
            · rw [dif_pos hσ']; change K.app (op ⦋q⦌) ((Δ[d]).map ψ σ, σ1.app (op ⦋q⦌) ((Δ[2]).map ψ τ)) = _; rw [hb2 _ _ h2']; exact hK
            · rw [dif_neg hσ']; change (if h2'' : _ then K.app (op ⦋q⦌) ((Δ[d]).map ψ σ, toFace2 ((Δ[2]).map ψ τ) h2'') else _) = _
              rw [dif_pos h2']; exact hK
          · have h0 : ∀ a, (stdSimplex.objEquiv τ).toOrderHom a ≠ 0 :=
              (hhorn21 τ ((mem_unionProd.mp hστ).resolve_right hσ)).resolve_left h2
            have h0' : ∀ a, (stdSimplex.objEquiv ((Δ[2]).map ψ τ)).toOrderHom a ≠ 0 := fun a => h0 (ψ.unop.toOrderHom a)
            rw [dif_neg h2]
            have hL := ConcreteCategory.congr_hom (L.naturality ψ) ((σ, toFace0 τ h0) : (Δ[d] ⊗ Δ[1]) _⦋p⦌)
            change L.app (op ⦋q⦌) ((Δ[d]).map ψ σ, (Δ[1]).map ψ (toFace0 τ h0)) = F.map ψ (L.app (op ⦋p⦌) (σ, toFace0 τ h0)) at hL
            rw [show (Δ[1]).map ψ (toFace0 τ h0) = toFace0 ((Δ[2]).map ψ τ) h0' from by apply stdSimplex.objEquiv.injective; ext a; rfl] at hL
            by_cases hσ' : (Δ[d]).map ψ σ ∈ ∂Δ[d].obj (op ⦋q⦌)
            · rw [dif_pos hσ']; change K.app (op ⦋q⦌) ((Δ[d]).map ψ σ, σ1.app (op ⦋q⦌) ((Δ[2]).map ψ τ)) = _; rw [hb0 _ hσ' _ h0']; exact hL
            · rw [dif_neg hσ']; split_ifs with h2'
              · change K.app (op ⦋q⦌) ((Δ[d]).map ψ σ, toFace2 _ h2') = _; rw [hboth _ _ h2' h0']; exact hL
              · exact hL }
  obtain ⟨W, hW⟩ := anodyne_extend hU g
  refine ⟨(Δ[d] ◁ stdSimplex.δ (1 : Fin 3)) ≫ W, ?_, ?_, ?_⟩
  · ext ⟨⟨q⟩⟩ σ
    let t0 : Δ[1] _⦋q⦌ := (stdSimplex.δ (1 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0))
    have h2 : ∀ a : Fin (q + 1), (stdSimplex.objEquiv ((stdSimplex.δ (1 : Fin 3)).app (op ⦋q⦌) t0)).toOrderHom a ≠ 2 := by
      intro a h; have : (0 : ℕ) = 2 := congrArg Fin.val h; omega
    have hmem : ((σ, (stdSimplex.δ (1 : Fin 3)).app (op ⦋q⦌) t0) : (Δ[d] ⊗ Δ[2]) _⦋q⦌) ∈ U.obj (op ⦋q⦌) :=
      mem_unionProd.mpr (Or.inl (fun hall => by
        rcases (hall ▸ Set.mem_univ (2 : Fin 3) : (2 : Fin 3) ∈ Set.range _ ∪ {1}) with ⟨a, ha⟩ | h1
        · exact h2 a ha
        · simp at h1))
    have hW' : W.app (op ⦋q⦌) (σ, (stdSimplex.δ (1 : Fin 3)).app (op ⦋q⦌) t0) = g.app (op ⦋q⦌) ⟨_, hmem⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hW (op ⦋q⦌)) ⟨_, hmem⟩
    have harg : (Δ[d] ◁ stdSimplex.δ (1 : Fin 3)).app (op ⦋q⦌) (ι₀.app (op ⦋q⦌) σ) =
        (σ, (stdSimplex.δ (1 : Fin 3)).app (op ⦋q⦌) t0) := by rw [ι₀_app_eq]; rfl
    change W.app (op ⦋q⦌) ((Δ[d] ◁ stdSimplex.δ (1 : Fin 3)).app (op ⦋q⦌) (ι₀.app (op ⦋q⦌) σ)) = K.app (op ⦋q⦌) (ι₀.app (op ⦋q⦌) σ)
    rw [harg, hW', ι₀_app_eq]; change (if hσ : σ ∈ ∂Δ[d].obj (op ⦋q⦌) then _ else _) = K.app (op ⦋q⦌) (σ, t0)
    have htf : toFace2 _ h2 = t0 := by apply stdSimplex.objEquiv.injective; ext a; rfl
    split_ifs with hσ
    · change K.app (op ⦋q⦌) (σ, σ1.app (op ⦋q⦌) _) = _; rw [hb2 _ _ h2, htf]
    · exact congrArg (fun t => K.app (op ⦋q⦌) (σ, t)) htf
  · ext ⟨⟨q⟩⟩ σ
    let t1 : Δ[1] _⦋q⦌ := (stdSimplex.δ (0 : Fin 2)).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (⦋q⦌.const ⦋0⦌ 0))
    have h0 : ∀ a : Fin (q + 1), (stdSimplex.objEquiv ((stdSimplex.δ (1 : Fin 3)).app (op ⦋q⦌) t1)).toOrderHom a ≠ 0 := by
      intro a h; have : (2 : ℕ) = 0 := congrArg Fin.val h; omega
    have hmem : ((σ, (stdSimplex.δ (1 : Fin 3)).app (op ⦋q⦌) t1) : (Δ[d] ⊗ Δ[2]) _⦋q⦌) ∈ U.obj (op ⦋q⦌) :=
      mem_unionProd.mpr (Or.inl (fun hall => by
        rcases (hall ▸ Set.mem_univ (0 : Fin 3) : (0 : Fin 3) ∈ Set.range _ ∪ {1}) with ⟨a, ha⟩ | h1
        · exact h0 a ha
        · simp at h1))
    have hW' : W.app (op ⦋q⦌) (σ, (stdSimplex.δ (1 : Fin 3)).app (op ⦋q⦌) t1) = g.app (op ⦋q⦌) ⟨_, hmem⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hW (op ⦋q⦌)) ⟨_, hmem⟩
    have harg : (Δ[d] ◁ stdSimplex.δ (1 : Fin 3)).app (op ⦋q⦌) (ι₁.app (op ⦋q⦌) σ) =
        (σ, (stdSimplex.δ (1 : Fin 3)).app (op ⦋q⦌) t1) := by rw [ι₁_app_eq]; rfl
    change W.app (op ⦋q⦌) ((Δ[d] ◁ stdSimplex.δ (1 : Fin 3)).app (op ⦋q⦌) (ι₁.app (op ⦋q⦌) σ)) = L.app (op ⦋q⦌) (ι₁.app (op ⦋q⦌) σ)
    rw [harg, hW', ι₁_app_eq]; change (if hσ : σ ∈ ∂Δ[d].obj (op ⦋q⦌) then _ else _) = L.app (op ⦋q⦌) (σ, t1)
    have htf : toFace0 _ h0 = t1 := by apply stdSimplex.objEquiv.injective; ext a; rfl
    split_ifs with hσ h2
    · change K.app (op ⦋q⦌) (σ, σ1.app (op ⦋q⦌) _) = _; rw [hb0 _ hσ _ h0, htf]
    · change K.app (op ⦋q⦌) (σ, toFace2 _ h2) = _; rw [hboth _ _ h2 h0, htf]
    · change L.app (op ⦋q⦌) (σ, toFace0 _ h0) = _; rw [htf]
  · ext ⟨⟨q⟩⟩ ⟨⟨σ, hσ⟩, τ⟩
    have hmem : ((σ, (stdSimplex.δ (1 : Fin 3)).app (op ⦋q⦌) τ) : (Δ[d] ⊗ Δ[2]) _⦋q⦌) ∈ U.obj (op ⦋q⦌) :=
      mem_unionProd.mpr (Or.inr hσ)
    have hW' : W.app (op ⦋q⦌) (σ, (stdSimplex.δ (1 : Fin 3)).app (op ⦋q⦌) τ) = g.app (op ⦋q⦌) ⟨_, hmem⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hW (op ⦋q⦌)) ⟨_, hmem⟩
    change W.app (op ⦋q⦌) (σ, (stdSimplex.δ (1 : Fin 3)).app (op ⦋q⦌) τ) = K.app (op ⦋q⦌) (σ, τ)
    rw [hW']; change (if hσ' : σ ∈ ∂Δ[d].obj (op ⦋q⦌) then _ else _) = _; rw [dif_pos hσ]
    congr 2; exact ConcreteCategory.congr_hom (NatTrans.congr_app hδ1_σ1 (op ⦋q⦌)) τ

end EilenbergCore

end SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
