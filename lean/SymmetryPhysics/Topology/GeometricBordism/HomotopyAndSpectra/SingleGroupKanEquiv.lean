/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SingleGroupKanSkeletal

/-!
# Single-Group Kan Complex Equivalence

This module proves that any pointed Kan complex `(F, f₀)` with `π_k(F, f₀) = 0` for all
`k ≠ n + 1` and an additive equivalence `φ_F : Additive (kanPi F f₀ (n + 1)) ≃+ G` to an
abelian group `G` admits a pointed weak equivalence `f : F ⟶ K(G, n + 1)` with a pointed
homotopy inverse `g : K(G, n + 1) ⟶ F`, inducing bijections on all simplicial homotopy groups
`kanPi` and additive isomorphisms on all cohomology groups `SimpCohomology R _ k` and
`Mod2CapProduct.Cohomology _ k`.

## Main Results
- `singleGroupKanEquiv_of_addEquiv`: parameterized weak equivalence and cohomology inverse for any
  `φ_F : Additive (kanPi F f₀ (n + 1)) ≃+ G`.
- `singleGroupKanEquiv_exists`: specialization to `G = Additive (kanPi F f₀ (n + 1))` under
  commutativity of `kanPi F f₀ (n + 1)`.
- `singleGroupKanEquiv_cohomology_of_addEquiv`, `singleGroupKanEquiv_cohomology`: additive
  isomorphisms on `SimpCohomology R _ k`.
- `singleGroupKanEquiv_mod2_of_addEquiv`, `singleGroupKanEquiv_mod2`,
  `singleGroupKanEquivSucc_mod2`: additive isomorphisms on `Mod2CapProduct.Cohomology _ k`.
- `singleGroupKanEquiv_kzmod2_witness`: concrete non-vacuous witness on `K(ℤ/2, 2)`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet
open SSet.KanComplex
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM

namespace SymmetryPhysics.Topology.GeometricBordism.SingleGroupKan

private lemma kanPiMap_comp_eq {X Y Z : SSet.{0}} [KanComplex X] [KanComplex Y] [KanComplex Z]
    {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} {z₀ : Z _⦋0⦌}
    (i : X ⟶ Y) (hi : i.app (op ⦋0⦌) x₀ = y₀)
    (f : Y ⟶ Z) (hf : f.app (op ⦋0⦌) y₀ = z₀)
    (g : X ⟶ Z) (hg : g.app (op ⦋0⦌) x₀ = z₀) (hcomp : i ≫ f = g) (k : ℕ) (x : kanPi X x₀ k) :
    kanPiMap f hf k (kanPiMap i hi k x) = kanPiMap g hg k x := by
  rw [← kanPiMap_comp i hi f hf k x]
  refine Quot.inductionOn x fun s => congrArg kanPiMk (RelativeMorphism.ext ?_)
  change s.map ≫ i ≫ f = s.map ≫ g; rw [hcomp]

private lemma bijective_kanPiMap_of_retract {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌)
    (m k : ℕ) (r : X ⟶ (eilenbergSub X x₀ m : SSet.{0})) (H : X ⊗ Δ[1] ⟶ X)
    (hEr : (eilenbergSub X x₀ m).ι ≫ r = 𝟙 _)
    (hH0 : ι₀ ≫ H = 𝟙 X) (hH1 : ι₁ ≫ H = r ≫ (eilenbergSub X x₀ m).ι)
    (hHE : ((eilenbergSub X x₀ m).ι ▷ Δ[1]) ≫ H = fst _ _ ≫ (eilenbergSub X x₀ m).ι) :
    Function.Bijective (kanPiMap (eilenbergSub X x₀ m).ι
      (rfl : (eilenbergSub X x₀ m).ι.app (op ⦋0⦌) (eilenbergSubBase X x₀ m) = x₀) k) := by
  let E := eilenbergSub X x₀ m
  let e₀ := eilenbergSubBase X x₀ m
  have hE₀ : E.ι.app (op ⦋0⦌) e₀ = x₀ := rfl
  have hr₀ : r.app (op ⦋0⦌) x₀ = e₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hEr (op ⦋0⦌)) e₀
  refine Function.bijective_iff_has_inverse.mpr ⟨kanPiMap r hr₀ k, ?_, ?_⟩
  · intro a
    change kanPiMap r hr₀ k (kanPiMap E.ι hE₀ k a) = a
    rw [← kanPiMap_comp E.ι hE₀ r hr₀ k a]
    exact Quot.inductionOn a fun s => congrArg kanPiMk
      (RelativeMorphism.ext (by change s.map ≫ E.ι ≫ r = s.map; rw [hEr, Category.comp_id]))
  · intro a
    change kanPiMap E.ι hE₀ k (kanPiMap r hr₀ k a) = a
    rw [← kanPiMap_comp r hr₀ E.ι hE₀ k a]
    have hrE₀ : (r ≫ E.ι).app (op ⦋0⦌) x₀ = x₀ := by change E.ι.app (op ⦋0⦌) (r.app (op ⦋0⦌) x₀) = x₀; rw [hr₀]; rfl
    have hrel : RelativeMorphism.Homotopy (RelativeMorphism.ofSimplex₀ (𝟙 X) x₀ x₀ rfl)
        (RelativeMorphism.ofSimplex₀ (r ≫ E.ι) x₀ x₀ hrE₀) :=
      { h := H, h₀ := hH0, h₁ := hH1
        rel := by
          ext ⟨⟨q⟩⟩ ⟨⟨σ, hσ⟩, τ⟩
          have hσ0 : σ = constSimplex x₀ q := by
            obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).mp hσ
            rw [← hφ, show φ = ⦋q⦌.const ⦋0⦌ 0 from by
              ext i; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φ.toOrderHom i).2)]
          have h1 : H.app (op ⦋q⦌) (σ, τ) = σ :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hHE (op ⦋q⦌))
              ((⟨σ, hσ0 ▸ eilenbergSub_const_mem X x₀ m q⟩, τ) : ((E : SSet.{0}) ⊗ Δ[1]).obj (op ⦋q⦌))
          change H.app (op ⦋q⦌) (σ, τ) = constSimplex x₀ q
          rw [h1, hσ0] }
    exact (congrFun (kanPiMap_eq_of_relHomotopy rfl hrE₀ hrel k) a).symm.trans (kanPiMap_id x₀ k a)

private lemma eilenbergSub_simplicialEM_ext {G : Type} [AddCommGroup G] {n : ℕ}
    {σ τ : (eilenbergSub (simplicialEM G (n + 1)) (simplicialEMBase G (n + 1)) (n + 1) : SSet.{0}) _⦋n + 1⦌}
    (h : σ.1.1 (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) = τ.1.1 (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))) :
    σ = τ := by
  apply Subtype.ext; apply Subtype.ext; funext φ
  by_cases hφ : stdSimplex.objEquiv φ = 𝟙 ⦋n + 1⦌
  · have hφ' : φ = stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌) :=
      stdSimplex.objEquiv.eq_symm_apply.mpr hφ
    rw [hφ']; exact h
  · let g : Fin (n + 2) → Fin (n + 2) := (stdSimplex.objEquiv φ).toOrderHom
    have hns : ¬ Function.Surjective g := fun hsurj => by
      have hbij : Function.Bijective g := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      have hstrict : StrictMono g := (stdSimplex.objEquiv φ).toOrderHom.monotone.strictMono_of_injective hbij.1
      have hle : ∀ i : Fin (n + 2), g i ≤ i := by
        intro i
        obtain ⟨d, hd⟩ : ∃ d, i.1 + d = n + 1 := ⟨n + 1 - i.1, by omega⟩
        induction d generalizing i with
        | zero => exact Fin.le_def.mpr (by have := (g i).2; omega)
        | succ d ih =>
          have hi1 : i.1 + 1 < n + 2 := by omega
          have hstep : (g ⟨i.1 + 1, hi1⟩).1 ≤ i.1 + 1 := Fin.le_def.mp (ih ⟨i.1 + 1, hi1⟩ (by simp; omega))
          have hlt : (g i).1 < (g ⟨i.1 + 1, hi1⟩).1 :=
            Fin.lt_def.mp (hstrict (Fin.lt_def.mpr (by simp)))
          exact Fin.le_def.mpr (by omega)
      have hid : ∀ i : Fin (n + 2), g i = i := fun i => le_antisymm (hle i) (hstrict.id_le i)
      exact hφ (by ext i; exact congrArg Fin.val (hid i))
    unfold Function.Surjective at hns; push Not at hns
    obtain ⟨j, hj⟩ := hns
    obtain ⟨σ', hσ'⟩ := factor_through_δ_of_miss φ j hj
    have hval : ∀ u : (eilenbergSub (simplicialEM G (n + 1)) (simplicialEMBase G (n + 1)) (n + 1) : SSet.{0}) _⦋n + 1⦌,
        u.1.1 φ = 0 := fun u => by
      have hu := congrFun (congrArg Subtype.val (u.2 n (Nat.lt_succ_self n) (SimplexCategory.δ j))) σ'
      have harg : (stdSimplex.δ j).app (op ⦋n + 1⦌) σ' = φ := hσ'
      change u.1.1 ((stdSimplex.δ j).app (op ⦋n + 1⦌) σ') = 0 at hu
      rw [← harg]; exact hu
    rw [hval σ, hval τ]

/-- **Single-Group Kan Complex Equivalence (parameterized by an abelian group `G`):** any pointed
Kan complex `(F, f₀)` whose homotopy groups vanish outside degree `n + 1` and whose
`Additive (kanPi F f₀ (n + 1))` is additively equivalent to an abelian group `G` admits a pointed
classifying map `f : F ⟶ K(G, n + 1)` and a pointed inverse `g : K(G, n + 1) ⟶ F` inducing
bijections on all `kanPi` and additive isomorphisms on all cohomology groups `SimpCohomology R _ k`. -/
theorem singleGroupKanEquiv_of_addEquiv (G : Type) [AddCommGroup G]
    {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌) (n : ℕ)
    (hsingle : ∀ k ≠ n + 1, Subsingleton (kanPi F f₀ k))
    (φ_F : Additive (kanPi F f₀ (n + 1)) ≃+ G) :
    ∃ (f : F ⟶ simplicialEM G (n + 1)) (g : simplicialEM G (n + 1) ⟶ F)
      (hf0 : f.app (op ⦋0⦌) f₀ = simplicialEMBase G (n + 1)),
      g.app (op ⦋0⦌) (simplicialEMBase G (n + 1)) = f₀ ∧
      (∀ k : ℕ, Function.Bijective (kanPiMap f hf0 k)) ∧
      (∀ (R : Type) [AddCommGroup R] (k : ℕ),
        (cohomologyMap R g k).comp (cohomologyMap R f k) = AddMonoidHom.id _ ∧
        (cohomologyMap R f k).comp (cohomologyMap R g k) = AddMonoidHom.id _) := by
  let K := simplicialEM G (n + 1)
  let k₀ := simplicialEMBase G (n + 1)
  have hconnF : ∀ k < n + 1, Subsingleton (kanPi F f₀ k) := fun k hk => hsingle k (Nat.ne_of_lt hk)
  have hconnK : ∀ k < n + 1, Subsingleton (kanPi K k₀ k) := fun k hk => kanPi_simplicialEM_ne G (Nat.ne_of_lt hk)
  let E := eilenbergSub F f₀ (n + 1)
  let e₀ := eilenbergSubBase F f₀ (n + 1)
  let E_K := eilenbergSub K k₀ (n + 1)
  let e_K := eilenbergSubBase K k₀ (n + 1)
  have hredE : ∀ k < n + 1, ∀ σ : (E : SSet.{0}) _⦋k⦌, σ = constSimplex e₀ k :=
    fun _ hk σ => Subtype.ext (eilenbergSub_eq_const_of_lt hk σ.2)
  have hhighE : ∀ k > n + 1, Subsingleton (kanPi E e₀ k) := fun k hk =>
    (eilenbergSub_kanPiEquiv f₀ (n + 1) k hconnF).subsingleton_congr.mpr (hsingle k (Nat.ne_of_gt hk))
  obtain ⟨rF, HF, hErF, hHF0, hHF1, hHFE⟩ := eilenbergRetract f₀ (n + 1) hconnF
  obtain ⟨rK, HK, hE_KrK, hHK0, hHK1, hHKE⟩ := eilenbergRetract k₀ (n + 1) hconnK
  let φ : Additive (kanPi E e₀ (n + 1)) ≃+ G :=
    (MulEquiv.toAdditive (eilenbergSub_kanPiMulEquiv f₀ (n + 1) n hconnF)).trans φ_F
  let αE : Cocycles G E (n + 1) := hurewiczCocycleOfHom hredE φ.toAddMonoidHom
  let fE : (E : SSet.{0}) ⟶ K := (simplicialEMHomEquivCocycles G E (n + 1)).symm αE
  have hconst_map : ∀ (k : ℕ) (τ : (Δ[k] : SSet.{0}) _⦋n + 1⦌),
      (E : SSet.{0}).map (stdSimplex.objEquiv τ).op (constSimplex e₀ k) = constSimplex e₀ (n + 1) := by
    intro k τ
    change (E : SSet.{0}).map (stdSimplex.objEquiv τ).op ((E : SSet.{0}).map (⦋k⦌.const ⦋0⦌ 0).op e₀) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    have hcomp : stdSimplex.objEquiv τ ≫ ⦋k⦌.const ⦋0⦌ 0 = ⦋n + 1⦌.const ⦋0⦌ 0 := by
      ext i; exact congrArg Fin.val (Fin.eq_zero _).symm
    rw [hcomp]
  have hfE_const : ∀ k, fE.app (op ⦋k⦌) (constSimplex e₀ k) = constSimplex k₀ k := by
    intro k; apply Subtype.ext; funext τ
    change αE.1 ((E : SSet.{0}).map (stdSimplex.objEquiv τ).op (constSimplex e₀ k)) = 0
    rw [hconst_map k τ]; exact hurewiczCocycleOfHom_const hredE φ.toAddMonoidHom
  have hfE_mem : ∀ q (σ : (E : SSet.{0}) _⦋q⦌), fE.app (op ⦋q⦌) σ ∈ E_K.obj (op ⦋q⦌) := by
    intro q σ k hk θ
    apply Subtype.ext; funext τ
    have hstep : (K.map θ.op (fE.app (op ⦋q⦌) σ)).1 τ =
        αE.1 ((E : SSet.{0}).map (stdSimplex.objEquiv τ).op ((E : SSet.{0}).map θ.op σ)) := by
      change αE.1 ((E : SSet.{0}).map (stdSimplex.objEquiv τ ≫ θ).op σ) = _
      rw [op_comp, Functor.map_comp_apply]
    change (K.map θ.op (fE.app (op ⦋q⦌) σ)).1 τ = 0
    rw [hstep, hredE k hk ((E : SSet.{0}).map θ.op σ), hconst_map k τ]
    exact hurewiczCocycleOfHom_const hredE φ.toAddMonoidHom
  let Φ : (E : SSet.{0}) ⟶ E_K := Subcomplex.lift fE (by rintro ⟨⟨q⟩⟩ _ ⟨σ, rfl⟩; exact hfE_mem q σ)
  have hΦι : Φ ≫ E_K.ι = fE := rfl
  obtain ⟨ψ, hψ0, hψn⟩ := singleGroup_skeletalInverse G e₀ n hredE hhighE φ
  let f : F ⟶ K := rF ≫ Φ ≫ E_K.ι
  let g : K ⟶ F := rK ≫ ψ ≫ E.ι
  have hrF0 : rF.app (op ⦋0⦌) f₀ = e₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hErF (op ⦋0⦌)) e₀
  have hrK0 : rK.app (op ⦋0⦌) k₀ = e_K := ConcreteCategory.congr_hom (NatTrans.congr_app hE_KrK (op ⦋0⦌)) e_K
  have hfE0 : fE.app (op ⦋0⦌) e₀ = k₀ := by
    have hconst0 : ⦋0⦌.const ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; exact congrArg Fin.val (Fin.eq_zero i).symm
    have h0 : constSimplex e₀ 0 = e₀ := by
      change (E : SSet.{0}).map (⦋0⦌.const ⦋0⦌ 0).op e₀ = e₀; rw [hconst0, op_id, Functor.map_id_apply]
    have hk0 : constSimplex k₀ 0 = k₀ := by
      change K.map (⦋0⦌.const ⦋0⦌ 0).op k₀ = k₀; rw [hconst0, op_id, Functor.map_id_apply]
    rw [← h0, ← hk0]; exact hfE_const 0
  have hf0 : f.app (op ⦋0⦌) f₀ = k₀ := by
    change (Φ ≫ E_K.ι).app (op ⦋0⦌) (rF.app (op ⦋0⦌) f₀) = k₀
    rw [hrF0, hΦι]; exact hfE0
  have hg0 : g.app (op ⦋0⦌) k₀ = f₀ := by
    change E.ι.app (op ⦋0⦌) (ψ.app (op ⦋0⦌) (rK.app (op ⦋0⦌) k₀)) = f₀
    rw [hrK0, hψ0]; rfl
  have hΦ0 : Φ.app (op ⦋0⦌) e₀ = e_K := Subtype.ext hfE0
  have hΦψ_id : ∀ σ : (E : SSet.{0}) _⦋n + 1⦌,
      kanPiMk (reducedPtSimplex hredE ((Φ ≫ ψ).app (op ⦋n + 1⦌) σ)) =
        kanPiMk (reducedPtSimplex hredE σ) := fun σ => by
    have h1 := hψn (Φ.app (op ⦋n + 1⦌) σ)
    have h2 : (Φ.app (op ⦋n + 1⦌) σ).1.1 (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) =
        φ (Additive.ofMul (kanPiMk (reducedPtSimplex hredE σ))) := by
      change αE.1 ((E : SSet.{0}).map (𝟙 ⦋n + 1⦌).op σ) = _
      rw [op_id, Functor.map_id_apply]; rfl
    exact Additive.ofMul.injective (φ.injective (h1.trans h2))
  obtain ⟨HE, hHE0, hHE1⟩ := singleGroup_skeletalHomotopy e₀ n hredE hhighE (Φ ≫ ψ)
    (by change ψ.app (op ⦋0⦌) (Φ.app (op ⦋0⦌) e₀) = e₀; rw [hΦ0, hψ0]) hΦψ_id
  have hgf_homotopy : Nonempty (SSet.Homotopy (𝟙 K) (g ≫ f)) := by
    rw [simplicialHomotopic_simplicialEM_iff]
    have hcoh_eq : simpCohomologyMk G K (n + 1) (simplicialEMHomEquivCocycles G K (n + 1) (g ≫ f)) =
        simpCohomologyMk G K (n + 1) (simplicialEMHomEquivCocycles G K (n + 1) (𝟙 K)) := by
      apply (eilenbergSub_cohomologyEquiv G k₀ (n + 1) (n + 1) hconnK).injective
      change cohomologyMap G E_K.ι (n + 1) (simpCohomologyMk G K (n + 1) _) =
        cohomologyMap G E_K.ι (n + 1) (simpCohomologyMk G K (n + 1) _)
      rw [cohomologyMap_mk, cohomologyMap_mk]
      congr 1; apply Subtype.ext; funext σ
      have hL : E_K.ι ≫ g ≫ f = ψ ≫ fE := by
        simp only [f, g, Category.assoc]
        rw [← Category.assoc E_K.ι rK, hE_KrK, Category.id_comp]
        exact congrArg (ψ ≫ ·) (by rw [← Category.assoc, hErF, Category.id_comp, hΦι])
      change (simplicialEMHomEquivCocycles G E_K (n + 1) (E_K.ι ≫ g ≫ f)).1 σ =
        (simplicialEMHomEquivCocycles G E_K (n + 1) (E_K.ι ≫ 𝟙 K)).1 σ
      rw [hL, Category.comp_id]
      have h3 : (simplicialEMHomEquivCocycles G E_K (n + 1) (ψ ≫ fE)).1 σ =
          αE.1 (ψ.app (op ⦋n + 1⦌) σ) := by
        rw [simplicialEMHomEquivCocycles_natural]
        change (simplicialEMHomEquivCocycles G E (n + 1) fE).1 (ψ.app (op ⦋n + 1⦌) σ) = _
        rw [AddEquiv.apply_symm_apply]
      rw [h3]
      exact hψn σ
    rw [← sub_eq_zero, ← map_sub] at hcoh_eq
    change QuotientAddGroup.mk (simplicialEMHomEquivCocycles G K (n + 1) (g ≫ f) -
        simplicialEMHomEquivCocycles G K (n + 1) (𝟙 K)) = 0 at hcoh_eq
    exact (QuotientAddGroup.eq_zero_iff _).mp hcoh_eq
  obtain ⟨Hgf⟩ := hgf_homotopy
  refine ⟨f, g, hf0, hg0, ?_, ?_⟩
  · intro k
    by_cases hk : k = n + 1
    · subst hk
      have hΦ_bij : Function.Bijective (kanPiMap Φ hΦ0 (n + 1)) := by
        refine Function.bijective_iff_has_inverse.mpr ⟨kanPiMap ψ hψ0 (n + 1), ?_, ?_⟩
        · intro b
          refine Quot.inductionOn b fun s => ?_
          change kanPiMap ψ hψ0 (n + 1) (kanPiMap Φ hΦ0 (n + 1) (kanPiMk s)) = kanPiMk s
          rw [← kanPiMap_comp Φ hΦ0 ψ hψ0 (n + 1) (kanPiMk s)]
          have hred_s : reducedPtSimplex hredE (SSet.yonedaEquiv s.map) = s :=
            RelativeMorphism.ext (SSet.yonedaEquiv.symm_apply_apply _)
          have hred_c : reducedPtSimplex hredE ((Φ ≫ ψ).app (op ⦋n + 1⦌) (SSet.yonedaEquiv s.map)) =
              ptSimplexMap (Φ ≫ ψ) (by change ψ.app (op ⦋0⦌) (Φ.app (op ⦋0⦌) e₀) = e₀; rw [hΦ0, hψ0]) s :=
            RelativeMorphism.ext (SSet.yonedaEquiv.injective (by
              change SSet.yonedaEquiv (SSet.yonedaEquiv.symm _) = SSet.yonedaEquiv (s.map ≫ Φ ≫ ψ)
              rw [SSet.yonedaEquiv.apply_symm_apply]; exact (SSet.yonedaEquiv_comp s.map (Φ ≫ ψ)).symm))
          have hstep := hΦψ_id (SSet.yonedaEquiv s.map)
          rw [hred_s, hred_c] at hstep; exact hstep
        · intro c
          refine Quot.inductionOn c fun t => ?_
          change kanPiMap Φ hΦ0 (n + 1) (kanPiMap ψ hψ0 (n + 1) (kanPiMk t)) = kanPiMk t
          rw [← kanPiMap_comp ψ hψ0 Φ hΦ0 (n + 1) (kanPiMk t)]
          refine congrArg kanPiMk (RelativeMorphism.ext (SSet.yonedaEquiv.injective ?_))
          change Φ.app (op ⦋n + 1⦌) (ψ.app (op ⦋n + 1⦌) (SSet.yonedaEquiv t.map)) = SSet.yonedaEquiv t.map
          apply eilenbergSub_simplicialEM_ext
          have hval : (Φ.app (op ⦋n + 1⦌) (ψ.app (op ⦋n + 1⦌) (SSet.yonedaEquiv t.map))).1.1
              (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) = αE.1 (ψ.app (op ⦋n + 1⦌) (SSet.yonedaEquiv t.map)) := by
            change αE.1 ((E : SSet.{0}).map (𝟙 ⦋n + 1⦌).op (ψ.app (op ⦋n + 1⦌) (SSet.yonedaEquiv t.map))) = _
            rw [op_id, Functor.map_id_apply]
          rw [hval]; exact hψn (SSet.yonedaEquiv t.map)
      have hEι0 : E.ι.app (op ⦋0⦌) e₀ = f₀ := rfl
      have hEKι0 : E_K.ι.app (op ⦋0⦌) e_K = k₀ := rfl
      have hEf : E.ι ≫ f = Φ ≫ E_K.ι := by dsimp only [f]; rw [← Category.assoc, hErF, Category.id_comp]
      have hE_bij : Function.Bijective (kanPiMap E.ι hEι0 (n + 1)) :=
        bijective_kanPiMap_of_retract f₀ (n + 1) (n + 1) rF HF hErF hHF0 hHF1 hHFE
      have hEK_bij : Function.Bijective (kanPiMap E_K.ι hEKι0 (n + 1)) :=
        bijective_kanPiMap_of_retract k₀ (n + 1) (n + 1) rK HK hE_KrK hHK0 hHK1 hHKE
      have hΦι0 : (Φ ≫ E_K.ι).app (op ⦋0⦌) e₀ = k₀ := by
        change E_K.ι.app (op ⦋0⦌) (Φ.app (op ⦋0⦌) e₀) = k₀; rw [hΦ0]; rfl
      have hsq : kanPiMap f hf0 (n + 1) ∘ kanPiMap E.ι hEι0 (n + 1) =
          kanPiMap E_K.ι hEKι0 (n + 1) ∘ kanPiMap Φ hΦ0 (n + 1) := by
        funext b
        exact (kanPiMap_comp_eq E.ι hEι0 f hf0 (Φ ≫ E_K.ι) hΦι0 hEf (n + 1) b).trans
          (kanPiMap_comp Φ hΦ0 E_K.ι hEKι0 (n + 1) b)
      have hcomp_bij : Function.Bijective (kanPiMap f hf0 (n + 1) ∘ kanPiMap E.ι hEι0 (n + 1)) := by
        rw [hsq]; exact hEK_bij.comp hΦ_bij
      exact ⟨fun a b hab => by
          obtain ⟨a', rfl⟩ := hE_bij.2 a; obtain ⟨b', rfl⟩ := hE_bij.2 b
          exact congrArg _ (hcomp_bij.1 hab),
        fun y => let ⟨x, hx⟩ := hcomp_bij.2 y; ⟨kanPiMap E.ι hEι0 (n + 1) x, hx⟩⟩
    · have hF : Subsingleton (kanPi F f₀ k) := hsingle k hk
      have hK : Subsingleton (kanPi K k₀ k) := kanPi_simplicialEM_ne G hk
      exact ⟨fun a b _ => hF.elim a b, fun y => ⟨kanPiMk RelativeMorphism.const, hK.elim _ y⟩⟩
  · intro R _ k
    constructor
    · ext c
      change (cohomologyMap R g k) ((cohomologyMap R f k) c) = c
      rw [← AddMonoidHom.comp_apply, ← cohomologyMap_comp,
          ← cohomologyMap_eq_of_homotopy R Hgf.h Hgf.h₀ Hgf.h₁ k, cohomologyMap_id]; rfl
    · ext c
      have hfg : f ≫ g = rF ≫ (Φ ≫ ψ) ≫ E.ι := by
        dsimp only [f, g]
        rw [Category.assoc, Category.assoc, ← Category.assoc E_K.ι rK, hE_KrK, Category.id_comp, Category.assoc Φ]
      change (cohomologyMap R f k) ((cohomologyMap R g k) c) = c
      rw [← AddMonoidHom.comp_apply, ← cohomologyMap_comp, hfg,
          cohomologyMap_comp, cohomologyMap_comp,
          ← cohomologyMap_eq_of_homotopy R HE hHE0 hHE1 k,
          cohomologyMap_id, AddMonoidHom.id_comp, ← cohomologyMap_comp,
          ← cohomologyMap_eq_of_homotopy R HF hHF0 hHF1 k, cohomologyMap_id]; rfl

/-- **Single-Group Kan Complex Equivalence:** specialization of `singleGroupKanEquiv_of_addEquiv`
to `G = Additive (kanPi F f₀ (n + 1))` when `kanPi F f₀ (n + 1)` is abelian (automatic for
`n ≥ 1`). -/
theorem singleGroupKanEquiv_exists {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌) (n : ℕ)
    (hcomm : ∀ a b : kanPi F f₀ (n + 1), a * b = b * a)
    (hsingle : ∀ k ≠ n + 1, Subsingleton (kanPi F f₀ k)) :
    letI : CommGroup (kanPi F f₀ (n + 1)) := commGroupOfMulComm hcomm
    let G := Additive (kanPi F f₀ (n + 1))
    ∃ (f : F ⟶ simplicialEM G (n + 1)) (g : simplicialEM G (n + 1) ⟶ F)
      (hf0 : f.app (op ⦋0⦌) f₀ = simplicialEMBase G (n + 1)),
      g.app (op ⦋0⦌) (simplicialEMBase G (n + 1)) = f₀ ∧
      (∀ k : ℕ, Function.Bijective (kanPiMap f hf0 k)) ∧
      (∀ (R : Type) [AddCommGroup R] (k : ℕ),
        (cohomologyMap R g k).comp (cohomologyMap R f k) = AddMonoidHom.id _ ∧
        (cohomologyMap R f k).comp (cohomologyMap R g k) = AddMonoidHom.id _) := by
  let _ : CommGroup (kanPi F f₀ (n + 1)) := commGroupOfMulComm hcomm
  exact singleGroupKanEquiv_of_addEquiv (Additive (kanPi F f₀ (n + 1))) f₀ n hsingle (AddEquiv.refl _)

/-- Additive cohomology isomorphism `SimpCohomology R (K(G, n + 1)) k ≃+ SimpCohomology R F k`
from `singleGroupKanEquiv_of_addEquiv`. -/
def singleGroupKanEquiv_cohomology_of_addEquiv (R G : Type) [AddCommGroup R] [AddCommGroup G]
    {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌) (n : ℕ)
    (hsingle : ∀ k ≠ n + 1, Subsingleton (kanPi F f₀ k))
    (φ_F : Additive (kanPi F f₀ (n + 1)) ≃+ G) (k : ℕ) :
    SimpCohomology R (simplicialEM G (n + 1)) k ≃+ SimpCohomology R F k :=
  let hex := singleGroupKanEquiv_of_addEquiv G f₀ n hsingle φ_F
  let f := hex.choose
  let g := hex.choose_spec.choose
  have hcoh := hex.choose_spec.choose_spec.choose_spec.2.2 R k
  { toFun := cohomologyMap R f k
    invFun := cohomologyMap R g k
    left_inv := fun c => DFunLike.congr_fun hcoh.1 c
    right_inv := fun c => DFunLike.congr_fun hcoh.2 c
    map_add' := (cohomologyMap R f k).map_add }

/-- Additive cohomology isomorphism `SimpCohomology R (K(π_{n+1}(F), n + 1)) k ≃+ SimpCohomology R F k`
for any single-group Kan complex `F` in degree `n + 1` with commutative `π_{n+1}(F)`. -/
def singleGroupKanEquiv_cohomology (R : Type) [AddCommGroup R] {F : SSet.{0}} [KanComplex F]
    (f₀ : F _⦋0⦌) (n : ℕ) (hcomm : ∀ a b : kanPi F f₀ (n + 1), a * b = b * a)
    (hsingle : ∀ k ≠ n + 1, Subsingleton (kanPi F f₀ k)) (k : ℕ) :
    letI : CommGroup (kanPi F f₀ (n + 1)) := commGroupOfMulComm hcomm
    SimpCohomology R (simplicialEM (Additive (kanPi F f₀ (n + 1))) (n + 1)) k ≃+ SimpCohomology R F k :=
  letI : CommGroup (kanPi F f₀ (n + 1)) := commGroupOfMulComm hcomm
  singleGroupKanEquiv_cohomology_of_addEquiv R (Additive (kanPi F f₀ (n + 1))) f₀ n hsingle
    (AddEquiv.refl _) k

/-- Mod-2 cohomology isomorphism for any single-group Kan complex `F` in degree `n + 1` with
`Additive (kanPi F f₀ (n + 1)) ≃+ G`. -/
def singleGroupKanEquiv_mod2_of_addEquiv (G : Type) [AddCommGroup G] {F : SSet.{0}} [KanComplex F]
    (f₀ : F _⦋0⦌) (n : ℕ) (hsingle : ∀ k ≠ n + 1, Subsingleton (kanPi F f₀ k))
    (φ_F : Additive (kanPi F f₀ (n + 1)) ≃+ G) (k : ℕ) :
    Mod2CapProduct.Cohomology (simplicialEM G (n + 1)) k ≃+ Mod2CapProduct.Cohomology F k :=
  ((simpCohomologyZMod2Equiv _ k).symm.trans
    (singleGroupKanEquiv_cohomology_of_addEquiv (ZMod 2) G f₀ n hsingle φ_F k)).trans
    (simpCohomologyZMod2Equiv F k)

/-- Mod-2 cohomology isomorphism for any single-group Kan complex `F` in degree `n + 1` with
commutative `π_{n+1}(F)`. -/
def singleGroupKanEquiv_mod2 {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌) (n : ℕ)
    (hcomm : ∀ a b : kanPi F f₀ (n + 1), a * b = b * a)
    (hsingle : ∀ k ≠ n + 1, Subsingleton (kanPi F f₀ k)) (k : ℕ) :
    letI : CommGroup (kanPi F f₀ (n + 1)) := commGroupOfMulComm hcomm
    Mod2CapProduct.Cohomology (simplicialEM (Additive (kanPi F f₀ (n + 1))) (n + 1)) k ≃+
      Mod2CapProduct.Cohomology F k :=
  letI : CommGroup (kanPi F f₀ (n + 1)) := commGroupOfMulComm hcomm
  singleGroupKanEquiv_mod2_of_addEquiv (Additive (kanPi F f₀ (n + 1))) f₀ n hsingle
    (AddEquiv.refl _) k

/-- Unconditional mod-2 cohomology equivalence for any single-group Kan complex in degree `n + 2`
(commutativity of `π_{n+2}(F)` is supplied automatically by `instCommGroupKanPi`). -/
def singleGroupKanEquivSucc_mod2 {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌) (n : ℕ)
    (hsingle : ∀ k ≠ n + 2, Subsingleton (kanPi F f₀ k)) (k : ℕ) :
    Mod2CapProduct.Cohomology (simplicialEM (Additive (kanPi F f₀ (n + 2))) (n + 2)) k ≃+
      Mod2CapProduct.Cohomology F k :=
  singleGroupKanEquiv_mod2 f₀ (n + 1) (fun a b => mul_comm a b) hsingle k

/-- Concrete non-vacuous witness: applying `singleGroupKanEquivSucc_mod2` to `K(ℤ/2, 2)` yields a
nontrivial mod-2 `H^2` isomorphism. -/
theorem singleGroupKanEquiv_kzmod2_witness :
    Nontrivial (Mod2CapProduct.Cohomology
      (simplicialEM (Additive (kanPi (simplicialEM (ZMod 2) 2) (simplicialEMBase (ZMod 2) 2) 2)) 2) 2) :=
  (singleGroupKanEquivSucc_mod2 (simplicialEMBase (ZMod 2) 2) 0
    (fun _ hk => kanPi_simplicialEM_ne (ZMod 2) hk) 2).toEquiv.nontrivial_congr.mpr
    hurewicz_kzmod2_witness.2

end SymmetryPhysics.Topology.GeometricBordism.SingleGroupKan
