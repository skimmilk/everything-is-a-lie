/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialPostnikovCore
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SingleGroupKanEquiv

/-!
# Simplicial Moore–Postnikov Towers: Homotopy Groups and Eilenberg–MacLane Fibers

Building on `SimplicialPostnikovCore` and `SingleGroupKanEquiv`, this module proves the full
homotopy-theoretic characterization of the simplicial Moore–Postnikov tower `P_n X` of any
Kan complex `X`:

1. **Homotopy groups of `postnikovStage X n` (`postnikovStage_kanPi_subsingleton`,
   `postnikovProj_kanPi_bijective`, `postnikovProj_kanPiMulEquiv`):** `postnikovProj X n`
   induces bijections (and group isomorphisms for `k ≥ 1`) on `kanPi _ _ k` for `k ≤ n`, while
   `kanPi (postnikovStage X n) _ k` vanishes for all `k > n`.
2. **Postnikov fiber identification (`postnikovFiber_kanPi_subsingleton`,
   `postnikovFiber_kanPiMulEquiv`, `postnikovFiber_equiv_em`, `postnikovFiber_mod2_equiv`,
   `postnikovFiberSucc_mod2_equiv`):** the fiber `F` of the Kan fibration
   `postnikovStep X n : P_{n + 1} X ⟶ P_n X` has `π_{n + 1}(F) ≃* π_{n + 1}(X)` and
   `π_k(F) = 0` for `k ≠ n + 1`, and is weakly and cohomologically equivalent to
   `K(π_{n + 1}(X), n + 1)` (unconditionally for `n ≥ 1`, and for `n = 0` under commutativity
   of `π₁(X)`).
3. **Concrete non-vacuous witnesses (`postnikov_kzmod2_witness`):** `P_2 K(ℤ/2, 2)` preserves
   `π_2`, `P_1 K(ℤ/2, 2)` kills `π_2`, `P_0 K(ℤ/2, 1)` kills `π_1`, and the fiber of
   `P_2 K(ℤ/2, 2) ⟶ P_1 K(ℤ/2, 2)` has nontrivial mod-2 `H^2`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open SSet
open SSet.KanComplex
open scoped SSet.modelCategoryQuillen
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SingleGroupKan

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialPostnikov

/-! ### 1. Homotopy Groups of `postnikovStage X n` -/

section StageHomotopyGroups

/-- All homotopy groups `π_k(P_n X)` vanish for `k > n`. -/
theorem postnikovStage_kanPi_subsingleton {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌)
    {n k : ℕ} (hk : n < k) :
    Subsingleton (kanPi (postnikovStage X n) (postnikovBase X n x₀) k) := by
  refine ⟨fun a b => ?_⟩
  have hconst : ∀ c : kanPi (postnikovStage X n) (postnikovBase X n x₀) k,
      c = kanPiMk RelativeMorphism.const := fun c => Quot.inductionOn c fun s => by
    refine congrArg kanPiMk (RelativeMorphism.ext (SSet.yonedaEquiv.injective ?_))
    obtain ⟨σ, hσ⟩ := Quotient.exists_rep (SSet.yonedaEquiv s.map)
    have hσ' : postnikovMk (n := n) σ = SSet.yonedaEquiv s.map := hσ
    rw [← hσ']
    change postnikovMk (n := n) σ = postnikovMk (n := n) (constSimplex x₀ k)
    rw [postnikovMk_eq_iff]
    intro r hr φ
    rw [← postnikovMk_eq_iff_of_le (n := n) hr]
    obtain ⟨j, hjmiss⟩ : ∃ j : Fin (k + 1), ∀ a : Fin (r + 1), φ.toOrderHom a ≠ j := by
      by_contra h; push Not at h
      have hsub : Finset.univ ⊆ Finset.univ.image φ.toOrderHom := fun j _ => by
        obtain ⟨a, ha⟩ := h j; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
      have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin] at hcard; omega
    have hmem : stdSimplex.objEquiv.symm φ ∈ (∂Δ[k] : Δ[k].Subcomplex).obj (op ⦋r⦌) := by
      rw [boundary_eq_iSup, Subfunctor.iSup_obj]
      exact Set.mem_iUnion.mpr ⟨j, by
        rw [stdSimplex.mem_face_iff]; intro a; exact Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (hjmiss a))⟩
    have hL : s.map.app (op ⦋r⦌) (stdSimplex.objEquiv.symm φ) = postnikovMk (n := n) (X.map φ.op σ) := by
      have hn : s.map.app (op ⦋r⦌) ((Δ[k]).map φ.op (stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))) =
          (postnikovStage X n).map φ.op (s.map.app (op ⦋k⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))) :=
        ConcreteCategory.congr_hom (s.map.naturality φ.op) (stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))
      have harg : (Δ[k]).map φ.op (stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)) = stdSimplex.objEquiv.symm φ := by
        apply stdSimplex.objEquiv.injective; ext a; rfl
      rw [harg] at hn
      exact hn.trans (by change (postnikovStage X n).map φ.op (SSet.yonedaEquiv s.map) = _; rw [← hσ']; rfl)
    have hR : s.map.app (op ⦋r⦌) (stdSimplex.objEquiv.symm φ) = constSimplex (postnikovBase X n x₀) r :=
      ConcreteCategory.congr_hom (NatTrans.congr_app s.comm (op ⦋r⦌)) ⟨stdSimplex.objEquiv.symm φ, hmem⟩
    have hc_eq : X.map φ.op (constSimplex x₀ k) = constSimplex x₀ r := by
      change X.map φ.op (X.map (⦋k⦌.const ⦋0⦌ 0).op x₀) = X.map (⦋r⦌.const ⦋0⦌ 0).op x₀
      rw [← Functor.map_comp_apply, ← op_comp]
      have hconst_comp : φ ≫ ⦋k⦌.const ⦋0⦌ 0 = ⦋r⦌.const ⦋0⦌ 0 := by
        ext a; exact congrArg Fin.val (Fin.eq_zero _).symm
      rw [hconst_comp]
    rw [hc_eq, ← hL]; exact hR
  exact (hconst a).trans (hconst b).symm

/-- For `k ≤ n`, `postnikovProj X n : X ⟶ P_n X` induces a bijection on `kanPi _ _ k`. -/
theorem postnikovProj_kanPi_bijective {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌)
    {n k : ℕ} (hk : k ≤ n) :
    Function.Bijective (kanPiMap (postnikovProj X n)
      (rfl : (postnikovProj X n).app (op ⦋0⦌) x₀ = postnikovBase X n x₀) k) := by
  have hp0 : (postnikovProj X n).app (op ⦋0⦌) x₀ = postnikovBase X n x₀ := rfl
  constructor
  · intro a b
    refine Quot.inductionOn a fun s => Quot.inductionOn b fun t => fun hab => ?_
    change kanPiMk (ptSimplexMap (postnikovProj X n) hp0 s) =
      kanPiMk (ptSimplexMap (postnikovProj X n) hp0 t) at hab
    obtain ⟨R⟩ := kanPiMk_eq_iff.mp hab
    obtain ⟨ρ, hρ⟩ := Quotient.exists_rep (SSet.yonedaEquiv R.map)
    have hρ' : postnikovMk (n := n) ρ = SSet.yonedaEquiv R.map := hρ
    have hface_lift : ∀ (j : Fin (k + 2)) (u : Δ[k] ⟶ X),
        stdSimplex.δ j ≫ R.map = u ≫ postnikovProj X n →
        stdSimplex.δ j ≫ SSet.yonedaEquiv.symm ρ = u := fun j u hu => by
      apply SSet.yonedaEquiv.injective
      rw [← postnikovMk_eq_iff_of_le (n := n) hk]
      have h1 : postnikovMk (n := n) (SSet.yonedaEquiv (stdSimplex.δ j ≫ SSet.yonedaEquiv.symm ρ)) =
          SSet.yonedaEquiv (stdSimplex.δ j ≫ R.map) := by
        rw [yonedaEquiv_δ_comp, SSet.yonedaEquiv.apply_symm_apply]
        change (postnikovStage X n).δ j (postnikovMk (n := n) ρ) = _
        rw [hρ', yonedaEquiv_δ_comp]
      rw [h1, hu]; rfl
    exact kanPiMk_eq_of_relStruct_last
      { map := SSet.yonedaEquiv.symm ρ
        δ_castSucc_map := hface_lift _ s.map R.δ_castSucc_map
        δ_succ_map := hface_lift _ t.map R.δ_succ_map
        δ_map_of_lt := fun j hj => hface_lift j (SSet.const x₀) (R.δ_map_of_lt j hj)
        δ_map_of_gt := fun j hj => hface_lift j (SSet.const x₀) (R.δ_map_of_gt j hj) }
  · intro y
    refine Quot.inductionOn y fun s => ?_
    obtain ⟨σ, hσ⟩ := Quotient.exists_rep (SSet.yonedaEquiv s.map)
    have hσ' : postnikovMk (n := n) σ = SSet.yonedaEquiv s.map := hσ
    let s' : X.PtSimplex k x₀ :=
      { map := SSet.yonedaEquiv.symm σ
        comm := by
          obtain _ | k' := k
          · exact boundary.hom_ext₀
          · refine boundary.hom_ext fun j => ?_
            rw [boundary.ι_ι_assoc]
            apply SSet.yonedaEquiv.injective
            rw [← postnikovMk_eq_iff_of_le (n := n) (by omega)]
            have h1 : postnikovMk (n := n) (SSet.yonedaEquiv (stdSimplex.δ j ≫ SSet.yonedaEquiv.symm σ)) =
                SSet.yonedaEquiv (stdSimplex.δ j ≫ s.map) := by
              rw [yonedaEquiv_δ_comp, SSet.yonedaEquiv.apply_symm_apply]
              change (postnikovStage X n).δ j (postnikovMk (n := n) σ) = _
              rw [hσ', yonedaEquiv_δ_comp]
            rw [h1, PtSimplex.δ_map s j]; rfl }
    refine ⟨kanPiMk s', congrArg kanPiMk (RelativeMorphism.ext (SSet.yonedaEquiv.injective ?_))⟩
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ ≫ postnikovProj X n) = SSet.yonedaEquiv s.map
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]; exact hσ'

/-- For `k + 1 ≤ n`, `postnikovProj X n` induces a group isomorphism on `kanPi _ _ (k + 1)`. -/
def postnikovProj_kanPiMulEquiv {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌)
    {n k : ℕ} (hk : k + 1 ≤ n) :
    kanPi X x₀ (k + 1) ≃* kanPi (postnikovStage X n) (postnikovBase X n x₀) (k + 1) :=
  MulEquiv.ofBijective (kanPiMonoidHom (postnikovProj X n)
    (rfl : (postnikovProj X n).app (op ⦋0⦌) x₀ = postnikovBase X n x₀) k)
    (postnikovProj_kanPi_bijective x₀ hk)

end StageHomotopyGroups

/-! ### 2. Postnikov Fiber and Equivalence with `K(π_{n+1}(X), n + 1)` -/

section PostnikovFiber

/-- The fiber of the `n`-th Postnikov step `postnikovStep X n : P_{n + 1} X ⟶ P_n X`. -/
abbrev postnikovFiber (X : SSet.{0}) (n : ℕ) (x₀ : X _⦋0⦌) : (postnikovStage X (n + 1)).Subcomplex :=
  kanFiber (postnikovStep X n) (postnikovBase X n x₀)

/-- Canonical basepoint of `postnikovFiber X n x₀`. -/
abbrev postnikovFiberBase (X : SSet.{0}) (n : ℕ) (x₀ : X _⦋0⦌) :
    (postnikovFiber X n x₀ : SSet.{0}) _⦋0⦌ :=
  kanFiberBase (postnikovStep X n) (postnikovBase X (n + 1) x₀)

/-- The `n`-th Postnikov fiber has trivial homotopy groups in every degree `k ≠ n + 1`. -/
theorem postnikovFiber_kanPi_subsingleton {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌)
    (n k : ℕ) (hk : k ≠ n + 1) :
    Subsingleton (kanPi (postnikovFiber X n x₀) (postnikovFiberBase X n x₀) k) := by
  let p := postnikovStep X n
  let e₀ := postnikovBase X (n + 1) x₀
  let b₀ := postnikovBase X n x₀
  let f₀ := postnikovFiberBase X n x₀
  have hp0 : p.app (op ⦋0⦌) e₀ = b₀ := rfl
  have hproj1 : (postnikovProj X (n + 1)).app (op ⦋0⦌) x₀ = e₀ := rfl
  have hproj0 : (postnikovProj X n).app (op ⦋0⦌) x₀ = b₀ := rfl
  have hi0 : (postnikovFiber X n x₀).ι.app (op ⦋0⦌) f₀ = e₀ := rfl
  have hp_bij : ∀ m ≤ n, Function.Bijective (kanPiMap p hp0 m) := by
    intro m hm
    have h1 : Function.Bijective (kanPiMap (postnikovProj X (n + 1)) hproj1 m) :=
      postnikovProj_kanPi_bijective x₀ (n := n + 1) (Nat.le_succ_of_le hm)
    have h2 : Function.Bijective (kanPiMap (postnikovProj X n) hproj0 m) :=
      postnikovProj_kanPi_bijective x₀ (n := n) hm
    have hcomp : kanPiMap p hp0 m ∘ kanPiMap (postnikovProj X (n + 1)) hproj1 m =
        kanPiMap (postnikovProj X n) hproj0 m := by
      funext x; exact (kanPiMap_comp (postnikovProj X (n + 1)) hproj1 p hp0 m x).symm
    exact ⟨fun a b hab => by
        obtain ⟨a', rfl⟩ := h1.2 a; obtain ⟨b', rfl⟩ := h1.2 b
        exact congrArg _ (h2.1 (by
          change (kanPiMap p hp0 m ∘ _) a' = (kanPiMap p hp0 m ∘ _) b' at hab
          rw [hcomp] at hab; exact hab)),
      fun y => let ⟨x, hx⟩ := h2.2 y; ⟨kanPiMap (postnikovProj X (n + 1)) hproj1 m x, by
        change (kanPiMap p hp0 m ∘ _) x = y; rw [hcomp]; exact hx⟩⟩
  have hconst : ∀ y : kanPi (postnikovFiber X n x₀) f₀ k,
      y = kanPiMk RelativeMorphism.const := fun y => by
    have hbound1 : kanFibrationBoundary p e₀ k (kanPiMk RelativeMorphism.const) =
        kanPiMk RelativeMorphism.const :=
      (kanPi_exact_at_base p e₀ k (kanPiMk RelativeMorphism.const)).mpr
        ⟨kanPiMk RelativeMorphism.const, rfl⟩
    by_cases hgt : n + 1 < k
    · have hsub1 : Subsingleton (kanPi (postnikovStage X (n + 1)) e₀ k) :=
        postnikovStage_kanPi_subsingleton x₀ hgt
      have hsub2 : Subsingleton (kanPi (postnikovStage X n) b₀ (k + 1)) :=
        postnikovStage_kanPi_subsingleton x₀ (by omega)
      obtain ⟨z, hz⟩ := (kanPi_exact_at_fiber p e₀ k y).mp (hsub1.elim _ _)
      rw [← hz, hsub2.elim z (kanPiMk RelativeMorphism.const)]
      exact hbound1
    · have hle : k ≤ n := by omega
      have hpy : kanPiMap p hp0 k (kanPiMap (postnikovFiber X n x₀).ι hi0 k y) =
          kanPiMk RelativeMorphism.const :=
        (kanPi_exact_at_total p e₀ k _).mpr ⟨y, rfl⟩
      have hiy : kanPiMap (postnikovFiber X n x₀).ι hi0 k y = kanPiMk RelativeMorphism.const :=
        (hp_bij k hle).1 (hpy.trans rfl)
      obtain ⟨z, hz⟩ := (kanPi_exact_at_fiber p e₀ k y).mp hiy
      rw [← hz]
      by_cases hkn : k = n
      · subst hkn
        have hsub : Subsingleton (kanPi (postnikovStage X k) b₀ (k + 1)) :=
          postnikovStage_kanPi_subsingleton x₀ (Nat.lt_succ_self k)
        rw [hsub.elim z (kanPiMk RelativeMorphism.const)]
        exact hbound1
      · obtain ⟨x, hx⟩ := (hp_bij (k + 1) (by omega)).2 z
        exact (kanPi_exact_at_base p e₀ k z).mpr ⟨x, hx⟩
  exact ⟨fun a b => (hconst a).trans (hconst b).symm⟩

/-- Group isomorphism `π_{n + 1}(postnikovFiber X n x₀) ≃* π_{n + 1}(X, x₀)`. -/
def postnikovFiber_kanPiMulEquiv {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌) (n : ℕ) :
    kanPi (postnikovFiber X n x₀) (postnikovFiberBase X n x₀) (n + 1) ≃* kanPi X x₀ (n + 1) := by
  let p := postnikovStep X n
  let e₀ := postnikovBase X (n + 1) x₀
  let f₀ := postnikovFiberBase X n x₀
  have hi0 : (postnikovFiber X n x₀).ι.app (op ⦋0⦌) f₀ = e₀ := rfl
  have hi_bij : Function.Bijective (kanPiMonoidHom (postnikovFiber X n x₀).ι hi0 n) := by
    refine ⟨(MonoidHom.ker_eq_bot_iff _).mp ((Subgroup.eq_bot_iff_forall _).mpr fun y hy => ?_), fun x => ?_⟩
    · have hsub : Subsingleton (kanPi (postnikovStage X n) (postnikovBase X n x₀) (n + 2)) :=
        postnikovStage_kanPi_subsingleton x₀ (by omega)
      have hbound1 : kanFibrationBoundary p e₀ (n + 1) (kanPiMk RelativeMorphism.const) =
          kanPiMk RelativeMorphism.const :=
        (kanPi_exact_at_base p e₀ (n + 1) (kanPiMk RelativeMorphism.const)).mpr
          ⟨kanPiMk RelativeMorphism.const, rfl⟩
      obtain ⟨z, hz⟩ := (kanPi_exact_at_fiber p e₀ (n + 1) y).mp hy
      rw [← hz, hsub.elim z (kanPiMk RelativeMorphism.const)]
      exact hbound1
    · have hsub : Subsingleton (kanPi (postnikovStage X n) (postnikovBase X n x₀) (n + 1)) :=
        postnikovStage_kanPi_subsingleton x₀ (Nat.lt_succ_self n)
      exact (kanPi_exact_at_total p e₀ (n + 1) x).mp (hsub.elim _ _)
  exact (MulEquiv.ofBijective (kanPiMonoidHom (postnikovFiber X n x₀).ι hi0 n) hi_bij).trans
    (postnikovProj_kanPiMulEquiv x₀ (le_refl (n + 1))).symm

/-- **Postnikov fiber Eilenberg–MacLane equivalence:** for any Kan complex `X` and `n : ℕ`
with abelian `π_{n + 1}(X, x₀)` (automatic for `n ≥ 1`), the `n`-th Postnikov fiber admits a
pointed weak equivalence and cohomology inverse to `K(π_{n + 1}(X, x₀), n + 1)`. -/
theorem postnikovFiber_equiv_em {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌) (n : ℕ)
    (hcomm : ∀ a b : kanPi X x₀ (n + 1), a * b = b * a) :
    letI : CommGroup (kanPi X x₀ (n + 1)) := commGroupOfMulComm hcomm
    let G := Additive (kanPi X x₀ (n + 1))
    let F := postnikovFiber X n x₀
    let f₀ := postnikovFiberBase X n x₀
    ∃ (f : (F : SSet.{0}) ⟶ simplicialEM G (n + 1)) (g : simplicialEM G (n + 1) ⟶ F)
      (hf0 : f.app (op ⦋0⦌) f₀ = simplicialEMBase G (n + 1)),
      g.app (op ⦋0⦌) (simplicialEMBase G (n + 1)) = f₀ ∧
      (∀ k : ℕ, Function.Bijective (kanPiMap f hf0 k)) ∧
      (∀ (R : Type) [AddCommGroup R] (k : ℕ),
        (cohomologyMap R g k).comp (cohomologyMap R f k) = AddMonoidHom.id _ ∧
        (cohomologyMap R f k).comp (cohomologyMap R g k) = AddMonoidHom.id _) := by
  let _ : CommGroup (kanPi X x₀ (n + 1)) := commGroupOfMulComm hcomm
  exact singleGroupKanEquiv_of_addEquiv (Additive (kanPi X x₀ (n + 1))) (postnikovFiberBase X n x₀) n
    (fun k hk => postnikovFiber_kanPi_subsingleton x₀ n k hk)
    (MulEquiv.toAdditive (postnikovFiber_kanPiMulEquiv x₀ n))

/-- Mod-2 cohomology equivalence between the `n`-th Postnikov fiber and `K(π_{n + 1}(X, x₀), n + 1)`
under commutativity of `π_{n + 1}(X, x₀)`. -/
def postnikovFiber_mod2_equiv {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌) (n : ℕ)
    (hcomm : ∀ a b : kanPi X x₀ (n + 1), a * b = b * a) (k : ℕ) :
    letI : CommGroup (kanPi X x₀ (n + 1)) := commGroupOfMulComm hcomm
    Mod2CapProduct.Cohomology (simplicialEM (Additive (kanPi X x₀ (n + 1))) (n + 1)) k ≃+
      Mod2CapProduct.Cohomology (postnikovFiber X n x₀) k :=
  letI : CommGroup (kanPi X x₀ (n + 1)) := commGroupOfMulComm hcomm
  singleGroupKanEquiv_mod2_of_addEquiv (Additive (kanPi X x₀ (n + 1))) (postnikovFiberBase X n x₀) n
    (fun m hm => postnikovFiber_kanPi_subsingleton x₀ n m hm)
    (MulEquiv.toAdditive (postnikovFiber_kanPiMulEquiv x₀ n)) k

/-- Unconditional mod-2 cohomology equivalence between the `(n + 1)`-st Postnikov fiber and
`K(π_{n + 2}(X, x₀), n + 2)` (commutativity is supplied by `instCommGroupKanPi`). -/
def postnikovFiberSucc_mod2_equiv {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌) (n k : ℕ) :
    Mod2CapProduct.Cohomology (simplicialEM (Additive (kanPi X x₀ (n + 2))) (n + 2)) k ≃+
      Mod2CapProduct.Cohomology (postnikovFiber X (n + 1) x₀) k :=
  singleGroupKanEquiv_mod2_of_addEquiv (Additive (kanPi X x₀ (n + 2))) (postnikovFiberBase X (n + 1) x₀) (n + 1)
    (fun m hm => postnikovFiber_kanPi_subsingleton x₀ (n + 1) m hm)
    (MulEquiv.toAdditive (postnikovFiber_kanPiMulEquiv x₀ (n + 1))) k

end PostnikovFiber

/-! ### 3. Concrete Non-Vacuous Witnesses -/

section Witnesses

/-- Concrete witness: `P_2 K(ℤ/2, 2)` preserves `π_2`, while `P_1 K(ℤ/2, 2)` kills `π_2`,
`P_0 K(ℤ/2, 1)` kills `π_1`, and the fiber of `P_2 K(ℤ/2, 2) ⟶ P_1 K(ℤ/2, 2)` has
nontrivial mod-2 `H^2`. -/
theorem postnikov_kzmod2_witness :
    Nontrivial (kanPi (postnikovStage (simplicialEM (ZMod 2) 2) 2)
      (postnikovBase (simplicialEM (ZMod 2) 2) 2 (simplicialEMBase (ZMod 2) 2)) 2) ∧
    Subsingleton (kanPi (postnikovStage (simplicialEM (ZMod 2) 2) 1)
      (postnikovBase (simplicialEM (ZMod 2) 2) 1 (simplicialEMBase (ZMod 2) 2)) 2) ∧
    Subsingleton (kanPi (postnikovStage (simplicialEM (ZMod 2) 1) 0)
      (postnikovBase (simplicialEM (ZMod 2) 1) 0 (simplicialEMBase (ZMod 2) 1)) 1) ∧
    Nontrivial (Mod2CapProduct.Cohomology
      (postnikovFiber (simplicialEM (ZMod 2) 2) 1 (simplicialEMBase (ZMod 2) 2)) 2) := by
  refine ⟨?_, postnikovStage_kanPi_subsingleton _ (by omega),
    postnikovStage_kanPi_subsingleton _ (by omega), ?_⟩
  · exact (postnikovProj_kanPiMulEquiv (simplicialEMBase (ZMod 2) 2) (n := 2) (k := 1)
      (le_refl 2)).toEquiv.nontrivial_congr.mp kanPi_kzmod2_witness.2.1
  · exact (postnikovFiberSucc_mod2_equiv (simplicialEMBase (ZMod 2) 2) 0 2).toEquiv.nontrivial_congr.mp
      singleGroupKanEquiv_kzmod2_witness

end Witnesses

end SymmetryPhysics.Topology.GeometricBordism.SimplicialPostnikov
