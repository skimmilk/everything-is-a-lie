/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.GroupTheory.FiniteAbelian.Basic
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.IntegralHurewicz
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.KZ1IntegralHomology
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialPostnikov
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumHofib

/-!
# Serre's Integral Finite-Generation Theorem for Simplicial Homotopy Groups

Proves that every simply connected Kan complex with finitely generated integral homology through
degree `d` has finitely generated homotopy groups `π_q` for all `2 ≤ q ≤ d`:

1. **Finite-type integral homology of `K(G, m)` (`em_intHomology_fg`):** for every finitely
   generated abelian group `G` and every `m ≥ 1`, `H_q(K(G, m); ℤ)` is finitely generated in
   every degree `q`.
2. **Single-group Kan complex integral homology equivalence (`singleGroupKanEquiv_intHomology_equiv`):**
   any pointed Kan complex `(F, f₀)` with homotopy groups concentrated in degree `n + 1` and
   `Additive (kanPi F f₀ (n + 1)) ≃+ G` has `IntHomology F k ≃ₗ[ℤ] IntHomology (K(G, n + 1)) k`.
3. **Serre's theorem (`serre_fg_kanPi_of_fg_intHomology`):** induction on `q = 2, ..., d` via
   the Whitehead tower `Y_{n+1} = kanHofibR (postnikovProj Y_n n)` combining
   `simplicial_intHurewicz_equiv`, `em_intHomology_fg`, and `serre_intHomology_fg_total`.
4. **Non-vacuous sanity check (`serreFiniteGenPi_sanity`):** verifies the theorem on `K(ℤ, 2)`
   (`π_2(K(ℤ, 2))` is finitely generated and nontrivial).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism.HomologySerre
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.KanLoop
open SymmetryPhysics.Topology.GeometricBordism.KanLoopPi
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
open SymmetryPhysics.Topology.GeometricBordism.SingleGroupKan
open SymmetryPhysics.Topology.GeometricBordism.SimplicialPostnikov
open SymmetryPhysics.Topology.GeometricBordism.KanSpectrumHofib
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre
open SymmetryPhysics.Topology.GeometricBordism.IntegralHurewicz
open SymmetryPhysics.Topology.GeometricBordism.KZ1IntegralHomology

namespace SymmetryPhysics.Topology.GeometricBordism.SerreFiniteGenPi

/-! ### 1. Finite-Type Integral Homology of `K(G, m)` -/

section EMIntegralHomology

private lemma stdSimplex_finite (q n : ℕ) : Finite ((Δ[q] : SSet.{0}) _⦋n⦌) :=
  Finite.of_injective (fun φ : (Δ[q] : SSet.{0}) _⦋n⦌ => (fun a : Fin (n + 1) => φ a))
    (fun _ _ h => SSet.stdSimplex.ext _ _ (congrFun h))

/-- For every finite abelian group `G` and all `m, q : ℕ`, `H_q(K(G, m); ℤ)` is finitely generated. -/
theorem em_intHomology_fg_of_finite (G : Type) [AddCommGroup G] [Finite G] (m q : ℕ) :
    Module.Finite ℤ (IntHomology (simplicialEM G m) q) := by
  have : Finite ((Δ[q] : SSet.{0}) _⦋m⦌) := stdSimplex_finite q m
  have : Finite ((simplicialEM G m) _⦋q⦌) := Subtype.finite
  let _ : Fintype ((simplicialEM G m) _⦋q⦌) := Fintype.ofFinite _
  have : Module.Finite ℤ (IntChain (simplicialEM G m) q) :=
    Module.Finite.equiv (Finsupp.linearEquivFunOnFinite ℤ ℤ _).symm
  have : Module.Finite ℤ (intCycles (simplicialEM G m) q) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  exact Module.Finite.of_surjective ((intBoundaries (simplicialEM G m) q).mkQ) (Submodule.mkQ_surjective _)

private def isoIntHomologyEquiv {X Y : SSet.{0}} (e : X ≅ Y) (q : ℕ) :
    IntHomology X q ≃ₗ[ℤ] IntHomology Y q :=
  LinearEquiv.ofLinearMap (intHomologyMap e.hom q) (intHomologyMap e.inv q)
    (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk Y q)
      (Subtype.ext <| (intChainMap_comp e.inv e.hom q _).symm.trans (by rw [e.inv_hom_id]; exact intChainMap_id Y q _)))
    (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk X q)
      (Subtype.ext <| (intChainMap_comp e.hom e.inv q _).symm.trans (by rw [e.hom_inv_id]; exact intChainMap_id X q _)))

private def emPathKanFiberIso (G : Type) [AddCommGroup G] (n : ℕ) :
    (kanFiber (emPathFibration G n) (simplicialEMBase G (n + 1)) : SSet.{0}) ≅ simplicialEM G n where
  hom :=
    { app := fun ⟨⟨q⟩⟩ => TypeCat.ofHom fun x => ⟨x.1, by
        have hx := (kanFiber_mem_iff (emPathFibration G n) (simplicialEMBase G (n + 1)) x.1).mp x.2
        exact congrArg Subtype.val hx⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun ⟨⟨q⟩⟩ => TypeCat.ofHom fun α => ⟨α.1, (kanFiber_mem_iff _ _ _).mpr (Subtype.ext α.2)⟩
      naturality := fun _ _ _ => rfl }

private lemma emPath_intHomology_fg (G : Type) [AddCommGroup G] (n q : ℕ) :
    Module.Finite ℤ (IntHomology (simplicialEMPath G n) q) := by
  let W := simplicialEMPath G n
  let i : (Δ[0] : SSet.{0}) ⟶ W := SSet.const (simplicialEMPathBase G n)
  let r : W ⟶ (Δ[0] : SSet.{0}) := SSet.const (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  have hir : i ≫ r = 𝟙 Δ[0] := by ext
  have hri : r ≫ i = SSet.const (simplicialEMPathBase G n) := by ext; rfl
  let H := simplicialEMPath_contractible G n
  have hfg0 : Module.Finite ℤ (IntHomology (Δ[0] : SSet.{0}) q) := by
    have : Finite ((Δ[0] : SSet.{0}) _⦋q⦌) := stdSimplex_finite 0 q
    let _ : Fintype ((Δ[0] : SSet.{0}) _⦋q⦌) := Fintype.ofFinite _
    have : Module.Finite ℤ (IntChain (Δ[0] : SSet.{0}) q) := Module.Finite.equiv (Finsupp.linearEquivFunOnFinite ℤ ℤ _).symm
    have : Module.Finite ℤ (intCycles (Δ[0] : SSet.{0}) q) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    exact Module.Finite.of_surjective ((intBoundaries (Δ[0] : SSet.{0}) q).mkQ) (Submodule.mkQ_surjective _)
  exact Module.Finite.equiv (intHomologyEquivOfRetract i r H.h hir H.h₀ (H.h₁.trans hri.symm) q)

/-- For every `n ≥ 1` and `q : ℕ`, `H_q(K(ℤ, n); ℤ)` is finitely generated. -/
theorem em_Z_intHomology_fg (n : ℕ) (hn : 1 ≤ n) :
    ∀ q, Module.Finite ℤ (IntHomology (simplicialEM ℤ n) q) := by
  induction n, hn using Nat.le_induction with
  | base => exact em_Z_one_intHomology_fg
  | succ n hn ih =>
    intro q
    let p := emPathFibration ℤ n
    let b₀ := simplicialEMBase ℤ (n + 1)
    let isoF := emPathKanFiberIso ℤ n
    let f₀ : (kanFiber p b₀ : SSet.{0}) _⦋0⦌ := isoF.inv.app (op ⦋0⦌) (simplicialEMBase ℤ n)
    have hF0 : Subsingleton (kanPi (kanFiber p b₀ : SSet.{0}) f₀ 0) := by
      have h0 : Subsingleton (kanPi (simplicialEM ℤ n) (simplicialEMBase ℤ n) 0) := kanPi_simplicialEM_ne ℤ (by omega)
      have hbij : Function.Bijective (kanPiMap isoF.hom (rfl : isoF.hom.app (op ⦋0⦌) f₀ = simplicialEMBase ℤ n) 0) :=
        Function.bijective_iff_has_inverse.mpr ⟨kanPiMap isoF.inv rfl 0,
          fun a => (kanPiMap_comp isoF.hom rfl isoF.inv rfl 0 a).symm.trans (by
            refine Quot.inductionOn a fun s => congrArg kanPiMk (RelativeMorphism.ext ?_)
            change s.map ≫ isoF.hom ≫ isoF.inv = s.map; rw [isoF.hom_inv_id, Category.comp_id]),
          fun b => (kanPiMap_comp isoF.inv rfl isoF.hom rfl 0 b).symm.trans (by
            refine Quot.inductionOn b fun s => congrArg kanPiMk (RelativeMorphism.ext ?_)
            change s.map ≫ isoF.inv ≫ isoF.hom = s.map; rw [isoF.inv_hom_id, Category.comp_id])⟩
      exact ⟨fun a b => hbij.1 (h0.elim _ _)⟩
    exact serre_intHomology_fg_base p b₀ (kanPi_simplicialEM_ne ℤ (by omega)) (kanPi_simplicialEM_ne ℤ (by omega))
      f₀ hF0 q (fun k _ => emPath_intHomology_fg ℤ n k)
      (fun k _ => by have := ih k; exact Module.Finite.equiv (isoIntHomologyEquiv isoF k).symm) q le_rfl

private def emEquivIso {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂] (e : G₁ ≃+ G₂) (n : ℕ) :
    simplicialEM G₁ n ≅ simplicialEM G₂ n where
  hom :=
    { app := fun _ => TypeCat.ofHom fun α => ⟨fun φ => e (α.1 φ), funext fun σ => by
        simp only [SimplicialEM.coboundary_apply, Pi.zero_apply]
        have h := congrFun α.2 σ; simp only [SimplicialEM.coboundary_apply, Pi.zero_apply] at h
        rw [← map_zero e, ← h, map_sum]; exact Finset.sum_congr rfl fun _ _ => (map_zsmul e _ _).symm⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => TypeCat.ofHom fun α => ⟨fun φ => e.symm (α.1 φ), funext fun σ => by
        simp only [SimplicialEM.coboundary_apply, Pi.zero_apply]
        have h := congrFun α.2 σ; simp only [SimplicialEM.coboundary_apply, Pi.zero_apply] at h
        rw [← map_zero e.symm, ← h, map_sum]; exact Finset.sum_congr rfl fun _ _ => (map_zsmul e.symm _ _).symm⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := by ext q α; apply Subtype.ext; funext φ; exact e.symm_apply_apply _
  inv_hom_id := by ext q α; apply Subtype.ext; funext φ; exact e.apply_symm_apply _

private def emProdIso (G₁ G₂ : Type) [AddCommGroup G₁] [AddCommGroup G₂] (n : ℕ) :
    simplicialEM (G₁ × G₂) n ≅ simplicialEM G₁ n ⊗ simplicialEM G₂ n where
  hom :=
    { app := fun _ => TypeCat.ofHom fun α =>
        (⟨fun φ => (α.1 φ).1, funext fun σ => by
            have h := congrArg Prod.fst (congrFun α.2 σ)
            simp only [SimplicialEM.coboundary_apply, Pi.zero_apply, Prod.fst_sum] at h ⊢; exact h⟩,
         ⟨fun φ => (α.1 φ).2, funext fun σ => by
            have h := congrArg Prod.snd (congrFun α.2 σ)
            simp only [SimplicialEM.coboundary_apply, Pi.zero_apply, Prod.snd_sum] at h ⊢; exact h⟩)
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => TypeCat.ofHom fun p =>
        ⟨fun φ => (p.1.1 φ, p.2.1 φ), funext fun σ => Prod.ext
          (by have h := congrFun p.1.2 σ; simp only [SimplicialEM.coboundary_apply, Pi.zero_apply, Prod.fst_sum] at h ⊢; exact h)
          (by have h := congrFun p.2.2 σ; simp only [SimplicialEM.coboundary_apply, Pi.zero_apply, Prod.snd_sum] at h ⊢; exact h)⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (funext fun _ => Prod.eta _))
  inv_hom_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ => rfl)

private lemma em_fin_Z_intHomology_fg (r n : ℕ) (hn : 1 ≤ n) :
    ∀ q, Module.Finite ℤ (IntHomology (simplicialEM (Fin r → ℤ) n) q) := by
  induction r with
  | zero => exact em_intHomology_fg_of_finite (Fin 0 → ℤ) n
  | succ r ih =>
    let e : (Fin (r + 1) → ℤ) ≃+ ℤ × (Fin r → ℤ) :=
      { toFun := fun f => (f 0, fun j => f j.succ), invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
    intro q
    have : Module.Finite ℤ (IntHomology (simplicialEM ℤ n ⊗ simplicialEM (Fin r → ℤ) n) q) :=
      prod_intHomology_fg (simplicialEM ℤ n) (simplicialEM (Fin r → ℤ) n) q
        (fun k _ => em_Z_intHomology_fg n hn k) (fun k _ => ih k) q le_rfl
    exact Module.Finite.equiv (isoIntHomologyEquiv ((emEquivIso e n).trans (emProdIso ℤ (Fin r → ℤ) n)) q).symm

/-- **Finite-Type Integral Homology of `K(G, m)`:** for every finitely generated abelian group `G`
and every `m ≥ 1`, `H_q(K(G, m); ℤ)` is finitely generated as a `ℤ`-module in every degree `q`. -/
theorem em_intHomology_fg (G : Type) [AddCommGroup G] [Module.Finite ℤ G]
    (m : ℕ) (hm : 1 ≤ m) (q : ℕ) :
    Module.Finite ℤ (IntHomology (simplicialEM G m) q) := by
  have : AddGroup.FG G := addGroup_fg_of_module_finite_int
  obtain ⟨r, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let T := DirectSum ι (fun i => ZMod (p i ^ e i))
  have : ∀ i : ι, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have : Finite T := Finite.of_equiv (∀ i : ι, ZMod (p i ^ e i))
    (DFinsupp.equivFunOnFintype (β := fun i : ι => ZMod (p i ^ e i))).symm
  let f' : G ≃+ (Fin r → ℤ) × T :=
    f.trans (AddEquiv.prodCongr (Finsupp.addEquivFunOnFinite : (Fin r →₀ ℤ) ≃+ (Fin r → ℤ)) (AddEquiv.refl T))
  have : Module.Finite ℤ (IntHomology (simplicialEM (Fin r → ℤ) m ⊗ simplicialEM T m) q) :=
    prod_intHomology_fg (simplicialEM (Fin r → ℤ) m) (simplicialEM T m) q
      (fun k _ => em_fin_Z_intHomology_fg r m hm k) (fun k _ => em_intHomology_fg_of_finite T m k) q le_rfl
  exact Module.Finite.equiv (isoIntHomologyEquiv ((emEquivIso f' m).trans (emProdIso (Fin r → ℤ) T m)) q).symm

end EMIntegralHomology

/-! ### 2. Single-Group Kan Complex Integral Homology Equivalence -/

section SingleGroupIntHomology

private lemma intHomologyMap_comp {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (q : ℕ) :
    (intHomologyMap g q).comp (intHomologyMap f q) = intHomologyMap (f ≫ g) q :=
  LinearMap.ext fun x => Quotient.inductionOn' x fun _ =>
    congrArg (intHomologyMk Z q) (Subtype.ext (intChainMap_comp f g q _).symm)

private lemma intHomologyMap_id (X : SSet.{0}) (q : ℕ) : intHomologyMap (𝟙 X) q = LinearMap.id :=
  LinearMap.ext fun x => Quotient.inductionOn' x fun _ =>
    congrArg (intHomologyMk X q) (Subtype.ext (intChainMap_id X q _))

/-- Any single-group Kan complex `(F, f₀)` concentrated in degree `n + 1` with
`Additive (kanPi F f₀ (n + 1)) ≃+ G` has `IntHomology F k ≃ₗ[ℤ] IntHomology (K(G, n + 1)) k`. -/
def singleGroupKanEquiv_intHomology_equiv (G : Type) [AddCommGroup G]
    {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌) (n : ℕ)
    (hsingle : ∀ k ≠ n + 1, Subsingleton (kanPi F f₀ k))
    (φ_F : Additive (kanPi F f₀ (n + 1)) ≃+ G) (k : ℕ) :
    IntHomology F k ≃ₗ[ℤ] IntHomology (simplicialEM G (n + 1)) k := by
  let K := simplicialEM G (n + 1)
  let k₀ := simplicialEMBase G (n + 1)
  have hconnF : ∀ j < n + 1, Subsingleton (kanPi F f₀ j) := fun j hj => hsingle j (Nat.ne_of_lt hj)
  have hconnK : ∀ j < n + 1, Subsingleton (kanPi K k₀ j) := fun j hj => kanPi_simplicialEM_ne G (Nat.ne_of_lt hj)
  let E := eilenbergSub F f₀ (n + 1)
  let e₀ := eilenbergSubBase F f₀ (n + 1)
  let E_K := eilenbergSub K k₀ (n + 1)
  let e_K := eilenbergSubBase K k₀ (n + 1)
  have hredE : ∀ j < n + 1, ∀ σ : (E : SSet.{0}) _⦋j⦌, σ = constSimplex e₀ j :=
    fun _ hj σ => Subtype.ext (eilenbergSub_eq_const_of_lt hj σ.2)
  have hhighE : ∀ j > n + 1, Subsingleton (kanPi E e₀ j) := fun j hj =>
    (eilenbergSub_kanPiEquiv f₀ (n + 1) j hconnF).subsingleton_congr.mpr (hsingle j (Nat.ne_of_gt hj))
  let hRF := eilenbergRetract f₀ (n + 1) hconnF
  let rF := hRF.choose; let HF := hRF.choose_spec.choose
  have hErF := hRF.choose_spec.choose_spec.1
  have hHF0 := hRF.choose_spec.choose_spec.2.1
  have hHF1 := hRF.choose_spec.choose_spec.2.2.1
  let hRK := eilenbergRetract k₀ (n + 1) hconnK
  let rK := hRK.choose
  have hE_KrK := hRK.choose_spec.choose_spec.1
  let φ : Additive (kanPi E e₀ (n + 1)) ≃+ G :=
    (MulEquiv.toAdditive (eilenbergSub_kanPiMulEquiv f₀ (n + 1) n hconnF)).trans φ_F
  let αE : Cocycles G E (n + 1) := hurewiczCocycleOfHom hredE φ.toAddMonoidHom
  let fE : (E : SSet.{0}) ⟶ K := (simplicialEMHomEquivCocycles G E (n + 1)).symm αE
  have hconst_map : ∀ (j : ℕ) (τ : (Δ[j] : SSet.{0}) _⦋n + 1⦌),
      (E : SSet.{0}).map (stdSimplex.objEquiv τ).op (constSimplex e₀ j) = constSimplex e₀ (n + 1) := fun j τ => by
    change (E : SSet.{0}).map (stdSimplex.objEquiv τ).op ((E : SSet.{0}).map (⦋j⦌.const ⦋0⦌ 0).op e₀) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    have hc : stdSimplex.objEquiv τ ≫ ⦋j⦌.const ⦋0⦌ 0 = ⦋n + 1⦌.const ⦋0⦌ 0 := by
      ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    rw [hc]
  have hfE_mem : ∀ q (σ : (E : SSet.{0}) _⦋q⦌), fE.app (op ⦋q⦌) σ ∈ E_K.obj (op ⦋q⦌) := fun q σ j hj θ => by
    apply Subtype.ext; funext τ
    have hstep : (K.map θ.op (fE.app (op ⦋q⦌) σ)).1 τ =
        αE.1 ((E : SSet.{0}).map (stdSimplex.objEquiv τ).op ((E : SSet.{0}).map θ.op σ)) := by
      change αE.1 ((E : SSet.{0}).map (stdSimplex.objEquiv τ ≫ θ).op σ) = _; rw [op_comp, Functor.map_comp_apply]
    change (K.map θ.op (fE.app (op ⦋q⦌) σ)).1 τ = 0
    rw [hstep, hredE j hj ((E : SSet.{0}).map θ.op σ), hconst_map j τ]
    exact hurewiczCocycleOfHom_const hredE φ.toAddMonoidHom
  let Φ : (E : SSet.{0}) ⟶ E_K := Subcomplex.lift fE (by rintro ⟨⟨q⟩⟩ _ ⟨σ, rfl⟩; exact hfE_mem q σ)
  have hΦι : Φ ≫ E_K.ι = fE := rfl
  let hψ := singleGroup_skeletalInverse G e₀ n hredE hhighE φ
  let ψ := hψ.choose; have hψ0 := hψ.choose_spec.1; have hψn := hψ.choose_spec.2
  let f : F ⟶ K := rF ≫ Φ ≫ E_K.ι
  let g : K ⟶ F := rK ≫ ψ ≫ E.ι
  have hΦ0 : Φ.app (op ⦋0⦌) e₀ = e_K := Subtype.ext (by
    apply Subtype.ext; funext τ
    have hc0 : constSimplex e₀ 0 = e₀ := by
      change (E : SSet.{0}).map (⦋0⦌.const ⦋0⦌ 0).op e₀ = e₀
      rw [show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 ⦋0⦌ from by ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _),
        op_id, Functor.map_id_apply]
    change αE.1 ((E : SSet.{0}).map (stdSimplex.objEquiv τ).op e₀) = 0
    rw [← hc0, hconst_map 0 τ]; exact hurewiczCocycleOfHom_const hredE φ.toAddMonoidHom)
  have hΦψ_id : ∀ σ : (E : SSet.{0}) _⦋n + 1⦌,
      kanPiMk (reducedPtSimplex hredE ((Φ ≫ ψ).app (op ⦋n + 1⦌) σ)) = kanPiMk (reducedPtSimplex hredE σ) := fun σ => by
    have h1 := hψn (Φ.app (op ⦋n + 1⦌) σ)
    have h2 : (Φ.app (op ⦋n + 1⦌) σ).1.1 (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) =
        φ (Additive.ofMul (kanPiMk (reducedPtSimplex hredE σ))) := by
      change αE.1 ((E : SSet.{0}).map (𝟙 ⦋n + 1⦌).op σ) = _; rw [op_id, Functor.map_id_apply]; rfl
    exact Additive.ofMul.injective (φ.injective (h1.trans h2))
  have hHE_ex := singleGroup_skeletalHomotopy e₀ n hredE hhighE (Φ ≫ ψ)
    (by change ψ.app (op ⦋0⦌) (Φ.app (op ⦋0⦌) e₀) = e₀; rw [hΦ0, hψ0]) hΦψ_id
  have hgf_hom : Nonempty (SSet.Homotopy (𝟙 K) (g ≫ f)) := by
    rw [simplicialHomotopic_simplicialEM_iff]
    have hcoh : simpCohomologyMk G K (n + 1) (simplicialEMHomEquivCocycles G K (n + 1) (g ≫ f)) =
        simpCohomologyMk G K (n + 1) (simplicialEMHomEquivCocycles G K (n + 1) (𝟙 K)) := by
      apply (eilenbergSub_cohomologyEquiv G k₀ (n + 1) (n + 1) hconnK).injective
      change cohomologyMap G (eilenbergSub K k₀ (n + 1)).ι (n + 1)
          (simpCohomologyMk G K (n + 1) (simplicialEMHomEquivCocycles G K (n + 1) (g ≫ f))) =
        cohomologyMap G (eilenbergSub K k₀ (n + 1)).ι (n + 1)
          (simpCohomologyMk G K (n + 1) (simplicialEMHomEquivCocycles G K (n + 1) (𝟙 K)))
      rw [cohomologyMap_mk, cohomologyMap_mk]; congr 1; apply Subtype.ext; funext σ
      have hL : E_K.ι ≫ g ≫ f = ψ ≫ fE := by
        simp only [f, g, Category.assoc]
        rw [← Category.assoc E_K.ι rK, hE_KrK, Category.id_comp]
        exact congrArg (ψ ≫ ·) (by rw [← Category.assoc, hErF, Category.id_comp, hΦι])
      change (simplicialEMHomEquivCocycles G E_K (n + 1) (E_K.ι ≫ g ≫ f)).1 σ =
        (simplicialEMHomEquivCocycles G E_K (n + 1) (E_K.ι ≫ 𝟙 K)).1 σ
      rw [hL, Category.comp_id, simplicialEMHomEquivCocycles_natural]
      change (simplicialEMHomEquivCocycles G E (n + 1) fE).1 (ψ.app (op ⦋n + 1⦌) σ) = _
      rw [AddEquiv.apply_symm_apply]; exact hψn σ
    rw [← sub_eq_zero, ← map_sub] at hcoh
    exact (QuotientAddGroup.eq_zero_iff _).mp hcoh
  have hgf : (intHomologyMap f k).comp (intHomologyMap g k) = LinearMap.id := by
    obtain ⟨Hgf⟩ := hgf_hom
    rw [intHomologyMap_comp, ← intHomologyMap_eq_of_ssetHomotopy Hgf k, intHomologyMap_id]
  have hfg : (intHomologyMap g k).comp (intHomologyMap f k) = LinearMap.id := by
    obtain ⟨HE, hHE0, hHE1⟩ := hHE_ex
    have hcomp : f ≫ g = rF ≫ (Φ ≫ ψ) ≫ E.ι := by
      dsimp only [f, g]
      rw [Category.assoc, Category.assoc, ← Category.assoc E_K.ι rK, hE_KrK, Category.id_comp, Category.assoc Φ]
    have hE_hom : SSet.Homotopy (𝟙 (E : SSet.{0})) (Φ ≫ ψ) :=
      { h := HE, h₀ := hHE0, h₁ := hHE1, rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim }
    have hF_hom : SSet.Homotopy (𝟙 F) (rF ≫ E.ι) :=
      { h := HF, h₀ := hHF0, h₁ := hHF1, rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim }
    rw [intHomologyMap_comp, hcomp, ← intHomologyMap_comp, ← intHomologyMap_comp,
      ← intHomologyMap_eq_of_ssetHomotopy hE_hom k, intHomologyMap_id, LinearMap.comp_id,
      intHomologyMap_comp, ← intHomologyMap_eq_of_ssetHomotopy hF_hom k, intHomologyMap_id]
  exact LinearEquiv.ofLinearMap (intHomologyMap f k) (intHomologyMap g k) hgf hfg

end SingleGroupIntHomology

/-! ### 3. Whitehead Tower and Serre's Integral Finite-Generation Theorem -/

section SerreTheorem

private lemma kanLoopSpaceR_pi0_subsingleton {Z : SSet.{0}} [KanComplex Z] (z₀ : Z _⦋0⦌)
    (hZ1 : Subsingleton (kanPi Z z₀ 1)) :
    Subsingleton (kanPi (kanLoopSpaceR Z z₀) (kanLoopRBase Z z₀) 0) := by
  let p := kanPathProjR Z z₀
  let e₀ := kanPathRBase Z z₀
  have hp0 : p.app (op ⦋0⦌) e₀ = z₀ := by
    change faceLast (KanLoop.constSimplex Z z₀ ⦋1⦌) = z₀; rw [faceLast, constSimplex_map, constSimplex_zero]
  have hZ1' : Subsingleton (kanPi Z (p.app (op ⦋0⦌) e₀) 1) := by rw [hp0]; exact hZ1
  let F' := kanFiber p (p.app (op ⦋0⦌) e₀)
  let f₀' := kanFiberBase p e₀
  have hF' : Subsingleton (kanPi F' f₀' 0) := by
    have hconst : ∀ y : kanPi F' f₀' 0, y = kanPiMk RelativeMorphism.const := fun y => by
      have hpy : kanPiMap F'.ι (rfl : F'.ι.app (op ⦋0⦌) f₀' = e₀) 0 y = kanPiMk RelativeMorphism.const :=
        (kanPathSpaceR_pi_subsingleton Z z₀ 0).elim _ _
      obtain ⟨z, hz⟩ := (kanPi_exact_at_fiber p e₀ 0 y).mp hpy
      rw [← hz, hZ1'.elim z (kanPiMk RelativeMorphism.const)]
      exact (kanPi_exact_at_base p e₀ 0 (kanPiMk RelativeMorphism.const)).mpr
        ⟨kanPiMk RelativeMorphism.const, hZ1'.elim _ _⟩
    exact ⟨fun a b => (hconst a).trans (hconst b).symm⟩
  let iso : kanLoopSpaceR Z z₀ ≅ (F' : SSet.{0}) :=
    { hom := { app := fun _ => TypeCat.ofHom fun x => ⟨x.1, (kanFiber_mem_iff _ _ _).mpr (((kanFiber_mem_iff _ _ _).mp x.2).trans (congrArg (fun v => KanHomotopy.constSimplex v _) hp0.symm))⟩, naturality := fun _ _ _ => rfl }
      inv := { app := fun _ => TypeCat.ofHom fun x => ⟨x.1, (kanFiber_mem_iff _ _ _).mpr (((kanFiber_mem_iff _ _ _).mp x.2).trans (congrArg (fun v => KanHomotopy.constSimplex v _) hp0))⟩, naturality := fun _ _ _ => rfl } }
  have hhi : iso.hom.app (op ⦋0⦌) (kanLoopRBase Z z₀) = f₀' := Subtype.ext rfl
  have hbij : Function.Bijective (kanPiMap iso.hom hhi 0) :=
    Function.bijective_iff_has_inverse.mpr ⟨kanPiMap iso.inv (Subtype.ext rfl) 0,
      fun a => (kanPiMap_comp iso.hom hhi iso.inv _ 0 a).symm.trans (by
        refine Quot.inductionOn a fun s => congrArg kanPiMk (RelativeMorphism.ext ?_)
        change s.map ≫ iso.hom ≫ iso.inv = s.map; rw [iso.hom_inv_id, Category.comp_id]),
      fun b => (kanPiMap_comp iso.inv _ iso.hom hhi 0 b).symm.trans (by
        refine Quot.inductionOn b fun s => congrArg kanPiMk (RelativeMorphism.ext ?_)
        change s.map ≫ iso.inv ≫ iso.hom = s.map; rw [iso.inv_hom_id, Category.comp_id])⟩
  exact ⟨fun a b => hbij.1 (hF'.elim _ _)⟩

private lemma kanPi_fg_cast {X : SSet.{0}} [KanComplex X] {x₀ : X _⦋0⦌} {a b : ℕ} (h : a = b)
    (ha : Module.Finite ℤ (Additive (kanPi X x₀ (a + 2)))) :
    Module.Finite ℤ (Additive (kanPi X x₀ (b + 2))) := by
  subst h; exact ha

private lemma serre_fg_kanPi_step (d : ℕ) :
    ∀ (m n : ℕ) {Y : SSet.{0}} [KanComplex Y] (y₀ : Y _⦋0⦌),
      (∀ k < n + 2, Subsingleton (kanPi Y y₀ k)) →
      (∀ q ≤ d, Module.Finite ℤ (IntHomology Y q)) →
      (n + m) + 2 ≤ d →
      Module.Finite ℤ (Additive (kanPi Y y₀ ((n + m) + 2))) := by
  intro m; induction m with
  | zero =>
    intro n Y _ y₀ hconn hY hle
    have : Module.Finite ℤ (IntHomology Y (n + 2)) := hY (n + 2) hle
    exact Module.Finite.equiv (simplicial_intHurewicz_equiv y₀ n hconn).toIntLinearEquiv
  | succ m ih =>
    intro n Y _ y₀ hconn hY hle
    have hPi_fg : Module.Finite ℤ (Additive (kanPi Y y₀ (n + 2))) := by
      have : Module.Finite ℤ (IntHomology Y (n + 2)) := hY (n + 2) (by omega)
      exact Module.Finite.equiv (simplicial_intHurewicz_equiv y₀ n hconn).toIntLinearEquiv
    let P := postnikovStage Y (n + 2)
    let p := postnikovProj Y (n + 2)
    let b₀ := postnikovBase Y (n + 2) y₀
    have hp0 : p.app (op ⦋0⦌) y₀ = b₀ := rfl
    let Y' := kanHofibR p b₀
    let y₀' : Y' _⦋0⦌ := kanHofibRBase p (y₀ := b₀) hp0
    let proj := kanHofibRProj p b₀
    let ΩP := kanLoopSpaceR P b₀
    let ω₀ := kanLoopRBase P b₀
    have hP1 : Subsingleton (kanPi P b₀ 1) := by
      have hbij := postnikovProj_kanPi_bijective y₀ (n := n + 2) (k := 1) (by omega)
      have hY1 := hconn 1 (by omega)
      exact ⟨fun a b => by obtain ⟨a', rfl⟩ := hbij.2 a; obtain ⟨b', rfl⟩ := hbij.2 b; rw [hY1.elim a' b']⟩
    have hΩP_single : ∀ k ≠ n + 1, Subsingleton (kanPi ΩP ω₀ k) := fun k hk => by
      cases k with
      | zero => exact kanLoopSpaceR_pi0_subsingleton b₀ hP1
      | succ k' =>
        have e := kanLoopRPiMulEquiv P b₀ k'
        suffices hsub : Subsingleton (kanPi P b₀ (k' + 2)) by exact ⟨fun a b => e.injective (hsub.elim _ _)⟩
        by_cases hlt : k' + 2 < n + 2
        · have hbij := postnikovProj_kanPi_bijective y₀ (n := n + 2) (k := k' + 2) (by omega)
          have hYk := hconn (k' + 2) hlt
          exact ⟨fun a b => by obtain ⟨a', rfl⟩ := hbij.2 a; obtain ⟨b', rfl⟩ := hbij.2 b; rw [hYk.elim a' b']⟩
        · exact postnikovStage_kanPi_subsingleton y₀ (by omega)
    let eΩ : Additive (kanPi ΩP ω₀ (n + 1)) ≃+ Additive (kanPi Y y₀ (n + 2)) :=
      MulEquiv.toAdditive ((kanLoopRPiMulEquiv P b₀ n).trans (postnikovProj_kanPiMulEquiv y₀ (n := n + 2) (k := n + 1) le_rfl).symm)
    have hFib_fg : ∀ q ≤ d, Module.Finite ℤ (IntHomology (kanFiber proj y₀ : SSet.{0}) q) := fun q _ => by
      have hEM : Module.Finite ℤ (IntHomology (simplicialEM (Additive (kanPi Y y₀ (n + 2))) (n + 1)) q) :=
        em_intHomology_fg (Additive (kanPi Y y₀ (n + 2))) (n + 1) (by omega) q
      have hΩ : Module.Finite ℤ (IntHomology ΩP q) :=
        Module.Finite.equiv (singleGroupKanEquiv_intHomology_equiv _ ω₀ n hΩP_single eΩ q).symm
      exact Module.Finite.equiv (isoIntHomologyEquiv (kanLoopRIsoHofibRFiber p (y₀ := b₀) hp0) q)
    have hY'_fg : ∀ q ≤ d, Module.Finite ℤ (IntHomology Y' q) :=
      serre_intHomology_fg_total proj y₀ (hconn 0 (by omega)) (hconn 1 (by omega)) d hY hFib_fg
    have hY'_conn : ∀ k < (n + 1) + 2, Subsingleton (kanPi Y' y₀' k) := fun k hk => by
      cases k with
      | zero =>
        have hF0 : Subsingleton (kanPi (kanFiber proj y₀ : SSet.{0}) (kanFiberBase proj y₀') 0) := by
          let iso := kanLoopRIsoHofibRFiber p (y₀ := b₀) hp0
          have h0 : Subsingleton (kanPi ΩP ω₀ 0) := kanLoopSpaceR_pi0_subsingleton b₀ hP1
          have hhi : iso.hom.app (op ⦋0⦌) ω₀ = kanFiberBase proj y₀' := by
            apply Subtype.ext; apply Subtype.ext; exact Prod.ext (KanLoop.constSimplex_zero Y y₀) rfl
          have hbij : Function.Bijective (kanPiMap iso.hom hhi 0) :=
            Function.bijective_iff_has_inverse.mpr ⟨kanPiMap iso.inv (by apply Subtype.ext; rfl) 0,
              fun a => (kanPiMap_comp iso.hom hhi iso.inv _ 0 a).symm.trans (by
                refine Quot.inductionOn a fun s => congrArg kanPiMk (RelativeMorphism.ext ?_)
                change s.map ≫ iso.hom ≫ iso.inv = s.map; rw [iso.hom_inv_id, Category.comp_id]),
              fun b => (kanPiMap_comp iso.inv _ iso.hom hhi 0 b).symm.trans (by
                refine Quot.inductionOn b fun s => congrArg kanPiMk (RelativeMorphism.ext ?_)
                change s.map ≫ iso.inv ≫ iso.hom = s.map; rw [iso.inv_hom_id, Category.comp_id])⟩
          exact ⟨fun a b => by obtain ⟨a', rfl⟩ := hbij.2 a; obtain ⟨b', rfl⟩ := hbij.2 b; rw [h0.elim a' b']⟩
        have hconst : ∀ x : kanPi Y' y₀' 0, x = kanPiMk RelativeMorphism.const := fun x => by
          have hpx : kanPiMap proj rfl 0 x = kanPiMk RelativeMorphism.const := (hconn 0 (by omega)).elim _ _
          obtain ⟨u, hu⟩ := (kanPi_exact_at_total proj y₀' 0 x).mp hpx
          rw [← hu, hF0.elim u (kanPiMk RelativeMorphism.const)]; rfl
        exact ⟨fun a b => (hconst a).trans (hconst b).symm⟩
      | succ k' =>
        have hone : ∀ x : kanPi Y' y₀' (k' + 1), x = 1 := fun x => by
          have hp_inj : Function.Injective (kanPiMonoidHom p hp0 k') :=
            (postnikovProj_kanPi_bijective y₀ (n := n + 2) (k := k' + 1) (by omega)).1
          have hpx : kanPiMonoidHom proj (x₀ := y₀') (y₀ := y₀) rfl k' x = 1 :=
            hp_inj (by rw [map_one]; exact (kanHofibR_exact_at_source p (y₀ := b₀) hp0 k' _).mpr ⟨x, rfl⟩)
          obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib p (y₀ := b₀) hp0 k' x).mp hpx
          by_cases hlt : k' + 2 ≤ n + 2
          · exact (kanHofibR_exact_at_target p (y₀ := b₀) hp0 k' y).mpr
              ((postnikovProj_kanPi_bijective y₀ (n := n + 2) (k := k' + 2) hlt).2 y)
          · have hsub : Subsingleton (kanPi P b₀ (k' + 2)) := postnikovStage_kanPi_subsingleton y₀ (by omega)
            rw [hsub.elim y 1, map_one]
        exact ⟨fun a b => (hone a).trans (hone b).symm⟩
    have hY'_pi_fg : Module.Finite ℤ (Additive (kanPi Y' y₀' ((n + (m + 1)) + 2))) :=
      kanPi_fg_cast (by omega) (ih (n + 1) y₀' hY'_conn hY'_fg (by omega))
    have hproj_bij : Function.Bijective (kanPiMonoidHom proj (x₀ := y₀') (y₀ := y₀) rfl ((n + (m + 1)) + 1)) := by
      refine ⟨(injective_iff_map_eq_one _).mpr fun x hx => ?_, fun y => ?_⟩
      · obtain ⟨z, rfl⟩ := (kanHofibR_exact_at_hofib p (y₀ := b₀) hp0 _ x).mp hx
        have hsub : Subsingleton (kanPi P b₀ ((n + (m + 1)) + 1 + 2)) := postnikovStage_kanPi_subsingleton y₀ (by omega)
        rw [hsub.elim z 1, map_one]
      · have hsub : Subsingleton (kanPi P b₀ ((n + (m + 1)) + 1 + 1)) := postnikovStage_kanPi_subsingleton y₀ (by omega)
        exact (kanHofibR_exact_at_source p (y₀ := b₀) hp0 _ y).mp (hsub.elim _ 1)
    let ePi : Additive (kanPi Y' y₀' ((n + (m + 1)) + 2)) ≃+ Additive (kanPi Y y₀ ((n + (m + 1)) + 2)) :=
      MulEquiv.toAdditive (MulEquiv.ofBijective (kanPiMonoidHom proj (x₀ := y₀') (y₀ := y₀) rfl ((n + (m + 1)) + 1)) hproj_bij)
    exact Module.Finite.equiv ePi.toIntLinearEquiv

/-- **Serre's Integral Finite-Generation Theorem:** for any simply connected Kan complex `(X, x₀)`
whose integral simplicial homology `H_q(X; ℤ)` is finitely generated for all `q ≤ d`, every
homotopy group `π_{q + 2}(X, x₀)` (`q + 2 ≤ d`) is finitely generated as a `ℤ`-module. -/
theorem serre_fg_kanPi_of_fg_intHomology {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌)
    (hX0 : Subsingleton (kanPi X x₀ 0)) (hX1 : Subsingleton (kanPi X x₀ 1)) (d : ℕ)
    (hH : ∀ q ≤ d, Module.Finite ℤ (IntHomology X q)) :
    ∀ q, q + 2 ≤ d → Module.Finite ℤ (Additive (kanPi X x₀ (q + 2))) := by
  intro q hqd
  have hconn : ∀ k < 0 + 2, Subsingleton (kanPi X x₀ k) := fun k hk => by
    match k with
    | 0 => exact hX0
    | 1 => exact hX1
    | k + 2 => omega
  exact kanPi_fg_cast (by omega) (serre_fg_kanPi_step d q 0 x₀ hconn hH (by omega))

end SerreTheorem

/-! ### 4. Concrete Non-Vacuous Sanity Check -/

/-- Sanity check: `K(ℤ, 2)` is simply connected with finitely generated integral homology, so
`serre_fg_kanPi_of_fg_intHomology` yields finite generation of its nontrivial `π_2`. -/
theorem serreFiniteGenPi_sanity :
    Module.Finite ℤ (Additive (kanPi (simplicialEM ℤ 2) (simplicialEMBase ℤ 2) 2)) ∧
    Nontrivial (Additive (kanPi (simplicialEM ℤ 2) (simplicialEMBase ℤ 2) 2)) :=
  ⟨serre_fg_kanPi_of_fg_intHomology (simplicialEMBase ℤ 2)
      (kanPi_simplicialEM_ne ℤ (by omega)) (kanPi_simplicialEM_ne ℤ (by omega)) 2
      (fun q _ => em_intHomology_fg ℤ 2 (by omega) q) 0 le_rfl,
   ⟨0, (kanPi_simplicialEM_self_succ ℤ 1).symm 1, fun h => by
      have h1 := congrArg (kanPi_simplicialEM_self_succ ℤ 1) h
      simp at h1⟩⟩

end SymmetryPhysics.Topology.GeometricBordism.SerreFiniteGenPi
