/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.AdamsTowerSpectrum
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.AdamsPostnikovDivisibility

/-!
# Whitehead-Cover 2-Divisibility and the Adams Vanishing Line

Establishes the space-level 2-divisibility engine and vanishing line for `buildAdamsTower`:

1. **Whitehead-cover 2-divisibility (`kanPi_two_dvd_of_coh_zero`):** for pointed maps
   `Z --g--> Y --f--> X` of `(m - 1)`-connected Kan complexes with `(postnikovMap f k)^* = 0` on
   `H^{k+2}` and `g^* = 0` on `H^{k+1}`, every element of `im((g ≫ f)_*)` is divisible by `2`
   in `π_{k+1}(X)`.
2. **Adams-stage level-to-stable bridge (`adamsStageLevelEquiv`, `adamsStage_eval_bijective`,
   `adamsStage_proj_space_coh_zero`):** identifies space-level homotopy and mod-2 cohomology of
   every `IsAdamsStage` spectrum with its stable invariants in the stable range.
3. **Adams vanishing line (`buildAdamsTower_vanishing`, `buildAdamsTower_space_conn`):**
   minimal free `𝒜`-covers force `π_k^s(stage s) = 0` for all `k < s`, yielding uniform
   connectivity across every stage of the tower.
-/

noncomputable section

open CategoryTheory Opposite Simplicial HomotopicalAlgebra SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism
open StableHomotopy SingSpectrum KanHomotopy SimplicialHurewicz SimplicialEM SimplicialEMLoop
  KanLoop KanLoopPi Mod2CapProduct SingleGroupKan SimplicialPostnikov KanSpectrumHofib KanSpectra
  KanSpectrumEM KanSpectrumGenEM ReducedSSetCohomology SpectrumCohomology GenEMCohomology
  KanSpectrumPairing ExactCouple TowerConvergence AdamsTwoTorsion SerreExact
  KanSpectrumCohomologyLES PostnikovFiniteCohomology AdamsTowerCore AdamsTowerSpectrum
  AdamsPostnikovDivisibility Mod2Whitehead

namespace SymmetryPhysics.Topology.GeometricBordism.AdamsVanishingLine

/-! ### 1. Hurewicz–Kronecker Agreement and Whitehead-Cover 2-Divisibility -/

section WhiteheadTwoDvd

private lemma kanPiMod2Pairing_eq_hurewicz {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌) (m : ℕ)
    (hconn : ∀ j < m + 2, Subsingleton (kanPi F f₀ j))
    (u : ReducedCohomology F f₀ (m + 2)) (x : kanPiAddGroup F f₀ m) :
    hurewicz_mod2_equiv f₀ (m + 1) hconn (reducedToMod2 F f₀ (m + 2) u) x =
      kanPiMod2Pairing F f₀ m u x := by
  let E := eilenbergSub F f₀ (m + 2); let isoE := eilenbergSub_kanPiMulEquiv f₀ (m + 2) (m + 1) hconn
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective x; obtain ⟨b, rfl⟩ := isoE.surjective a
  refine Submodule.Quotient.induction_on _ u fun α => Quot.inductionOn b fun s => ?_
  have hsymm : (eilenbergSub_kanPiMulEquiv f₀ (m + 1 + 1) (m + 1) hconn).symm (isoE (kanPiMk s)) = kanPiMk s := isoE.symm_apply_apply _
  have h1 : (simpCohomologyZMod2Equiv F (m + 2)).symm (reducedToMod2 F f₀ (m + 2) (reducedCohomologyMk F f₀ (m + 2) α)) =
      simpCohomologyMk (ZMod 2) F (m + 2) ⟨α.1, funext fun τ => by
        change ∑ i : Fin (m + 4), (-1 : ℤ) ^ i.val • α.1 (F.δ i τ) = 0
        have hneg : ∀ i : Fin (m + 4), (-1 : ℤ) ^ i.val • α.1 (F.δ i τ) = α.1 (F.δ i τ) := fun i => by
          rcases Nat.even_or_odd i.val with he | ho
          · rw [he.neg_one_pow, one_zsmul]
          · rw [ho.neg_one_pow, neg_one_zsmul]; exact CharTwo.neg_eq _
        simp_rw [hneg]; exact congrFun α.2.2 τ⟩ := rfl
  change (hurewicz_cohomology_equiv (ZMod 2) f₀ (m + 1) hconn)
    ((simpCohomologyZMod2Equiv F (m + 2)).symm (reducedToMod2 F f₀ (m + 2) (reducedCohomologyMk F f₀ (m + 2) α)))
    (Additive.ofMul (isoE (kanPiMk s))) = α.1 (SSet.yonedaEquiv (ptSimplexMap E.ι rfl s).map)
  rw [h1]; dsimp only [hurewicz_cohomology_equiv, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk, AddMonoidHom.comp_apply]
  erw [hsymm]
  change α.1 (E.ι.app (op ⦋m + 2⦌) (SSet.yonedaEquiv s.map)) - α.1 (KanLoop.constSimplex F f₀ ⦋m + 2⦌) = _
  rw [α.2.1, sub_zero, (SSet.yonedaEquiv_comp s.map E.ι).symm]; rfl

private def kanLoopMapR {A B : SSet.{0}} (a : A ⟶ B) {a₀ : A _⦋0⦌} {b₀ : B _⦋0⦌}
    (ha : a.app (op ⦋0⦌) a₀ = b₀) : kanLoopSpaceR A a₀ ⟶ kanLoopSpaceR B b₀ where
  app q := TypeCat.ofHom fun σ =>
    ⟨⟨a.app (op (shiftObj q.unop)) σ.1.1,
      (ConcreteCategory.congr_hom (a.naturality (fromLast q.unop).op) σ.1.1).symm.trans
        ((congrArg (a.app (op ⦋0⦌)) σ.1.2).trans ha)⟩,
     (kanFiber_mem_iff (kanPathProjR B b₀) b₀ _).mpr
      ((ConcreteCategory.congr_hom (a.naturality (SimplexCategory.δ (Fin.last (q.unop.len + 1))).op) σ.1.1).symm.trans
        ((congrArg (a.app q) ((kanFiber_mem_iff (kanPathProjR A a₀) a₀ _).mp σ.2)).trans
          ((ConcreteCategory.congr_hom (a.naturality (toZero q.unop).op) a₀).trans
            (congrArg (B.map (toZero q.unop).op) ha))))⟩
  naturality _ _ φ := by
    ext σ; apply Subtype.ext; apply Subtype.ext
    exact ConcreteCategory.congr_hom (a.naturality (shiftMapR φ.unop).op) σ.1.1

private lemma kanLoopMapR_base {A B : SSet.{0}} (a : A ⟶ B) {a₀ : A _⦋0⦌} {b₀ : B _⦋0⦌}
    (ha : a.app (op ⦋0⦌) a₀ = b₀) :
    (kanLoopMapR a ha).app (op ⦋0⦌) (kanLoopRBase A a₀) = kanLoopRBase B b₀ :=
  Subtype.ext (Subtype.ext (by
    change a.app (op ⦋1⦌) (A.map (toZero ⦋1⦌).op a₀) = B.map (toZero ⦋1⦌).op b₀
    exact (ConcreteCategory.congr_hom (a.naturality (toZero ⦋1⦌).op) a₀).trans
      (congrArg (B.map (toZero ⦋1⦌).op) ha)))

private lemma loopCohomologyMapR_natural {A B : SSet.{0}} (a : A ⟶ B) {a₀ : A _⦋0⦌} {b₀ : B _⦋0⦌}
    (ha : a.app (op ⦋0⦌) a₀ = b₀) (m : ℕ) (x : ReducedCohomology B b₀ (m + 1)) :
    reducedCohomologyMap (kanLoopMapR a ha) (kanLoopMapR_base a ha) m (loopCohomologyMapR B b₀ m x) =
      loopCohomologyMapR A a₀ m (reducedCohomologyMap a ha (m + 1) x) :=
  Submodule.Quotient.induction_on _ x fun _ => rfl

private def postnikovCoverMap {A B : SSet.{0}} (a : A ⟶ B) {a₀ : A _⦋0⦌} {b₀ : B _⦋0⦌}
    (ha : a.app (op ⦋0⦌) a₀ = b₀) (k : ℕ) :
    kanHofibR (postnikovProj A k) (postnikovBase A k a₀) ⟶
      kanHofibR (postnikovProj B k) (postnikovBase B k b₀) where
  app q := TypeCat.ofHom fun z =>
    ⟨(a.app q z.1.1,
      ⟨(postnikovMap a k).app (op (shiftObj q.unop)) z.1.2.1,
        (ConcreteCategory.congr_hom ((postnikovMap a k).naturality (fromLast q.unop).op) z.1.2.1).symm.trans
          ((congrArg ((postnikovMap a k).app (op ⦋0⦌)) z.1.2.2).trans (congrArg postnikovMk ha))⟩),
     by
      have hnat := ConcreteCategory.congr_hom ((postnikovMap a k).naturality (SimplexCategory.δ (Fin.last (q.unop.len + 1))).op) z.1.2.1
      change (postnikovProj B k).app q (a.app q z.1.1) =
        ((postnikovMap a k).app (op ⦋q.unop.len + 1⦌) ≫
          (postnikovStage B k).map (SimplexCategory.δ (Fin.last (q.unop.len + 1))).op) z.1.2.1
      rw [← hnat]; exact congrArg ((postnikovMap a k).app q) z.2⟩
  naturality _ _ φ := by
    ext z; apply Subtype.ext
    refine Prod.ext (by change a.app _ (A.map φ z.1.1) = B.map φ (a.app _ z.1.1); exact ConcreteCategory.congr_hom (a.naturality φ) z.1.1)
      (Subtype.ext (by
        change (postnikovMap a k).app _ ((postnikovStage A k).map (shiftMapR φ.unop).op z.1.2.1) =
          (postnikovStage B k).map (shiftMapR φ.unop).op ((postnikovMap a k).app _ z.1.2.1)
        exact ConcreteCategory.congr_hom ((postnikovMap a k).naturality (shiftMapR φ.unop).op) z.1.2.1))

private lemma postnikovCoverMap_base {A B : SSet.{0}} (a : A ⟶ B) {a₀ : A _⦋0⦌} {b₀ : B _⦋0⦌}
    (ha : a.app (op ⦋0⦌) a₀ = b₀) (k : ℕ) :
    (postnikovCoverMap a ha k).app (op ⦋0⦌)
      (kanHofibRBase (postnikovProj A k) (x₀ := a₀) (y₀ := postnikovBase A k a₀) rfl) =
      kanHofibRBase (postnikovProj B k) (x₀ := b₀) (y₀ := postnikovBase B k b₀) rfl :=
  Subtype.ext (Prod.ext ha (Subtype.ext (by
    change (postnikovMap a k).app (op ⦋1⦌) ((postnikovStage A k).map (toZero ⦋1⦌).op (postnikovBase A k a₀)) =
      (postnikovStage B k).map (toZero ⦋1⦌).op (postnikovBase B k b₀)
    exact (ConcreteCategory.congr_hom ((postnikovMap a k).naturality (toZero ⦋1⦌).op) (postnikovBase A k a₀)).trans
      (congrArg ((postnikovStage B k).map (toZero ⦋1⦌).op)
        (show (postnikovMap a k).app (op ⦋0⦌) (postnikovBase A k a₀) = postnikovBase B k b₀ from congrArg postnikovMk ha)))))

private lemma postnikovCover_pi_props {X : SSet.{0}} [KanComplex X] (x₀ : X _⦋0⦌) (k : ℕ)
    (hX0 : Subsingleton (kanPi X x₀ 0)) (hX1 : Subsingleton (kanPi X x₀ 1)) :
    (∀ j < k + 1, Subsingleton (kanPi (kanHofibR (postnikovProj X k) (postnikovBase X k x₀))
      (kanHofibRBase (postnikovProj X k) (x₀ := x₀) (y₀ := postnikovBase X k x₀) rfl) j)) ∧
    Function.Bijective (kanPiMap (kanHofibRProj (postnikovProj X k) (postnikovBase X k x₀))
      (x₀ := kanHofibRBase (postnikovProj X k) (x₀ := x₀) (y₀ := postnikovBase X k x₀) rfl) (y₀ := x₀) rfl (k + 1)) := by
  let p := postnikovProj X k; let b₀ := postnikovBase X k x₀
  have hp0 : p.app (op ⦋0⦌) x₀ = b₀ := rfl
  have hpi_lt : ∀ j < k + 1, Function.Bijective (kanPiMap p hp0 j) := fun j hj =>
    postnikovProj_kanPi_bijective x₀ (by omega)
  constructor
  · intro j hj; cases j with
    | zero =>
      have hP1 : Subsingleton (kanPi (postnikovStage X k) b₀ 1) := by
        cases k with
        | zero => exact postnikovStage_kanPi_subsingleton x₀ (by omega)
        | succ k' => exact (Equiv.ofBijective _ (hpi_lt 1 (by omega))).subsingleton_congr.mp hX1
      exact kanHofibR_connected p hp0 hX0 (kanLoopSpaceR_connected b₀ hP1)
    | succ j' =>
      have hconst : ∀ u : kanPi (kanHofibR p b₀) (kanHofibRBase p hp0) (j' + 1), u = 1 := fun u => by
        have hp : kanPiMonoidHom (kanHofibRProj p b₀) (x₀ := kanHofibRBase p hp0) (y₀ := x₀) rfl j' u = 1 := by
          have h0 := (kanHofibR_exact_at_source p hp0 j' _).mpr ⟨u, rfl⟩
          exact (hpi_lt (j' + 1) hj).1 (h0.trans (map_one (kanPiMonoidHom p hp0 j')).symm)
        obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib p hp0 j' u).mp hp
        by_cases hj2 : j' + 2 < k + 1
        · obtain ⟨z, hz⟩ := (hpi_lt (j' + 2) hj2).2 y
          exact (kanHofibR_exact_at_target p hp0 j' y).mpr ⟨z, hz⟩
        · have hy0 : y = 1 := (postnikovStage_kanPi_subsingleton x₀ (by omega)).elim y 1
          rw [hy0, map_one]
      exact ⟨fun a b => (hconst a).trans (hconst b).symm⟩
  · constructor
    · intro a b hab
      have h1 : kanPiMonoidHom (kanHofibRProj p b₀) (x₀ := kanHofibRBase p hp0) (y₀ := x₀) rfl k (a * b⁻¹) = 1 := by
        rw [map_mul, map_inv]
        change kanPiMap (kanHofibRProj p b₀) (x₀ := kanHofibRBase p hp0) (y₀ := x₀) rfl (k + 1) a *
          (kanPiMap (kanHofibRProj p b₀) (x₀ := kanHofibRBase p hp0) (y₀ := x₀) rfl (k + 1) b)⁻¹ = 1
        have hab' : kanPiMap (kanHofibRProj p b₀) (x₀ := kanHofibRBase p hp0) (y₀ := x₀) rfl (k + 1) a =
            kanPiMap (kanHofibRProj p b₀) (x₀ := kanHofibRBase p hp0) (y₀ := x₀) rfl (k + 1) b := hab
        rw [hab', mul_inv_cancel]
      obtain ⟨y, hy⟩ := (kanHofibR_exact_at_hofib p hp0 k (a * b⁻¹)).mp h1
      have hy1 : y = 1 := (postnikovStage_kanPi_subsingleton x₀ (by omega)).elim y 1
      rw [hy1, map_one] at hy; exact eq_of_mul_inv_eq_one hy.symm
    · intro y
      have hy0 : kanPiMonoidHom p hp0 k y = 1 := (postnikovStage_kanPi_subsingleton x₀ (by omega)).elim _ 1
      exact (kanHofibR_exact_at_source p hp0 k y).mp hy0

/-- **Whitehead-cover 2-divisibility:** for pointed maps `Z --g--> Y --f--> X` of `(m - 1)`-connected
Kan complexes (`2 ≤ m`), `m ≤ k + 1`, `k + 2 < 2 * m - 1`, if `(postnikovMap f k)^* = 0` on
`H^{k+2}` and `g^* = 0` on `H^{k+1}`, then `im((g ≫ f)_*) ⊆ 2 • π_{k+1}(X)`. -/
theorem kanPi_two_dvd_of_coh_zero
    {Z Y X : SSet.{0}} [KanComplex Z] [KanComplex Y] [KanComplex X]
    (g : Z ⟶ Y) (f : Y ⟶ X) {z₀ : Z _⦋0⦌} {y₀ : Y _⦋0⦌} {x₀ : X _⦋0⦌}
    (hg : g.app (op ⦋0⦌) z₀ = y₀) (hf : f.app (op ⦋0⦌) y₀ = x₀)
    {m k : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k + 1) (hk2 : k + 2 < 2 * m - 1)
    (hZ : ∀ j < m, Subsingleton (kanPi Z z₀ j)) (hY : ∀ j < m, Subsingleton (kanPi Y y₀ j))
    (hX : ∀ j < m, Subsingleton (kanPi X x₀ j))
    (hfP : Mod2CapProduct.cohomologyMap (postnikovMap f k) (k + 2) = 0)
    (hg0 : Mod2CapProduct.cohomologyMap g (k + 1) = 0) :
    ∀ u : Additive (kanPi Z z₀ (k + 1)), ∃ w : Additive (kanPi X x₀ (k + 1)),
      (2 : ℤ) • w = (kanPiMonoidHom (g ≫ f) (by change f.app _ (g.app _ z₀) = _; rw [hg, hf]) k).toAdditive u := by
  cases k with
  | zero => omega
  | succ k' =>
    intro u; have hgf0 : (g ≫ f).app (op ⦋0⦌) z₀ = x₀ := by change f.app _ (g.app _ z₀) = _; rw [hg, hf]
    apply exists_two_smul_of_hom_zmod2_zero; intro φ
    let CZ := kanHofibR (postnikovProj Z (k' + 1)) (postnikovBase Z (k' + 1) z₀)
    let CY := kanHofibR (postnikovProj Y (k' + 1)) (postnikovBase Y (k' + 1) y₀)
    let CX := kanHofibR (postnikovProj X (k' + 1)) (postnikovBase X (k' + 1) x₀)
    let cz₀ : CZ _⦋0⦌ := kanHofibRBase (postnikovProj Z (k' + 1)) (x₀ := z₀) (y₀ := postnikovBase Z (k' + 1) z₀) rfl
    let cy₀ : CY _⦋0⦌ := kanHofibRBase (postnikovProj Y (k' + 1)) (x₀ := y₀) (y₀ := postnikovBase Y (k' + 1) y₀) rfl
    let cx₀ : CX _⦋0⦌ := kanHofibRBase (postnikovProj X (k' + 1)) (x₀ := x₀) (y₀ := postnikovBase X (k' + 1) x₀) rfl
    let pZ : CZ ⟶ Z := kanHofibRProj (postnikovProj Z (k' + 1)) (postnikovBase Z (k' + 1) z₀)
    let pY : CY ⟶ Y := kanHofibRProj (postnikovProj Y (k' + 1)) (postnikovBase Y (k' + 1) y₀)
    let pX : CX ⟶ X := kanHofibRProj (postnikovProj X (k' + 1)) (postnikovBase X (k' + 1) x₀)
    let cg : CZ ⟶ CY := postnikovCoverMap g hg (k' + 1); let cf : CY ⟶ CX := postnikovCoverMap f hf (k' + 1)
    have hcg0 : cg.app (op ⦋0⦌) cz₀ = cy₀ := postnikovCoverMap_base g hg (k' + 1)
    have hcf0 : cf.app (op ⦋0⦌) cy₀ = cx₀ := postnikovCoverMap_base f hf (k' + 1)
    have hZcov := postnikovCover_pi_props z₀ (k' + 1) (hZ 0 (by omega)) (hZ 1 (by omega))
    have hXcov := postnikovCover_pi_props x₀ (k' + 1) (hX 0 (by omega)) (hX 1 (by omega))
    let eZ : kanPiAddGroup CZ cz₀ k' ≃+ kanPiAddGroup Z z₀ k' := AddEquiv.ofBijective (kanPiMonoidHom pZ (x₀ := cz₀) (y₀ := z₀) rfl (k' + 1)).toAdditive hZcov.2
    let eX : kanPiAddGroup CX cx₀ k' ≃+ kanPiAddGroup X x₀ k' := AddEquiv.ofBijective (kanPiMonoidHom pX (x₀ := cx₀) (y₀ := x₀) rfl (k' + 1)).toAdditive hXcov.2
    obtain ⟨v0, hv0⟩ := (hurewicz_mod2_equiv cx₀ (k' + 1) hXcov.1).surjective (φ.comp eX.toAddMonoidHom)
    obtain ⟨v, hv⟩ := (reducedToMod2_bijective_of_pos CX cx₀ (by omega : 1 ≤ k' + 2)).2 v0
    have hφ_eq : ∀ a : kanPiAddGroup CX cx₀ k', φ (eX a) = kanPiMod2Pairing CX cx₀ k' v a := fun a => by
      rw [← kanPiMod2Pairing_eq_hurewicz cx₀ k' hXcov.1 v a, hv, hv0]; rfl
    have hcomm_proj : (cg ≫ cf) ≫ pX = pZ ≫ (g ≫ f) := by ext q z; rfl
    have hcgf0 : (cg ≫ cf).app (op ⦋0⦌) cz₀ = cx₀ := by
      change cf.app (op ⦋0⦌) (cg.app (op ⦋0⦌) cz₀) = cx₀; rw [hcg0, hcf0]
    have hval : φ ((kanPiMonoidHom (g ≫ f) hgf0 (k' + 1)).toAdditive u) =
        kanPiMod2Pairing CZ cz₀ k' (reducedCohomologyMap (cg ≫ cf) hcgf0 (k' + 2) v) (eZ.symm u) := by
      have hcomm_pi : eX ((kanPiMonoidHom (cg ≫ cf) hcgf0 (k' + 1)).toAdditive (eZ.symm u)) =
          (kanPiMonoidHom (g ≫ f) hgf0 (k' + 1)).toAdditive u := by
        have h1 : (kanPiMonoidHom pX (x₀ := cx₀) (y₀ := x₀) rfl (k' + 1)).toAdditive
            ((kanPiMonoidHom (cg ≫ cf) hcgf0 (k' + 1)).toAdditive (eZ.symm u)) =
            (kanPiMonoidHom (g ≫ f) hgf0 (k' + 1)).toAdditive (eZ (eZ.symm u)) := by
          apply Additive.toMul.injective
          have hpX0 : pX.app (op ⦋0⦌) cx₀ = x₀ := rfl
          have hpZ0 : pZ.app (op ⦋0⦌) cz₀ = z₀ := rfl
          change kanPiMap pX hpX0 (k' + 2) (kanPiMap (cg ≫ cf) hcgf0 (k' + 2) _) =
            kanPiMap (g ≫ f) hgf0 (k' + 2) (kanPiMap pZ hpZ0 (k' + 2) _)
          rw [← kanPiMap_comp (cg ≫ cf) hcgf0 pX hpX0, ← kanPiMap_comp pZ hpZ0 (g ≫ f) hgf0]; congr 1
        rwa [eZ.apply_symm_apply] at h1
      rw [← hcomm_pi, hφ_eq, kanPiMod2Pairing_natural]
    rw [hval]
    have hcoh_zero : Mod2CapProduct.cohomologyMap (cg ≫ cf) (k' + 2) v0 = 0 := by
      have hPYconn : ∀ j < m, Subsingleton (kanPi (postnikovStage Y (k' + 1)) (postnikovBase Y (k' + 1) y₀) j) :=
        fun j hj => (Equiv.ofBijective _ (postnikovProj_kanPi_bijective y₀ (by omega))).subsingleton_congr.mp (hY j hj)
      have hPXconn : ∀ j < m, Subsingleton (kanPi (postnikovStage X (k' + 1)) (postnikovBase X (k' + 1) x₀) j) :=
        fun j hj => (Equiv.ofBijective _ (postnikovProj_kanPi_bijective x₀ (by omega))).subsingleton_congr.mp (hX j hj)
      have hLpiY : ∀ j < m - 1, Subsingleton (kanPi (kanLoopSpaceR (postnikovStage Y (k' + 1)) (postnikovBase Y (k' + 1) y₀))
          (kanLoopRBase _ _) j) := fun j hj => by
        cases j with
        | zero => exact kanLoopSpaceR_connected _ (hPYconn 1 (by omega))
        | succ j' => exact (kanLoopRPiMulEquiv _ _ j').toEquiv.subsingleton_congr.mpr (hPYconn (j' + 2) (by omega))
      have hLcohY : ∀ q, 0 < q → q < m - 1 → Subsingleton (Mod2CapProduct.Cohomology
          (kanLoopSpaceR (postnikovStage Y (k' + 1)) (postnikovBase Y (k' + 1) y₀)) q) := fun q hq0 hqm =>
        (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
          (hurewicz_cohomology_vanish (ZMod 2) (kanLoopRBase _ _) hq0 hqm hLpiY)
      obtain ⟨_, hserre_tot, _, _⟩ := kanHofibR_serre_exact (postnikovProj Y (k' + 1)) (x₀ := y₀) (y₀ := postnikovBase Y (k' + 1) y₀) rfl
        hm hY (hLpiY 0 (by omega)) hLcohY (k := k' + 2) (by omega) (by omega)
      have hcomp_coh : ∀ {A B C : SSet.{0}} (a : A ⟶ B) (b : B ⟶ C) (z : Mod2CapProduct.Cohomology C (k' + 2)),
          Mod2CapProduct.cohomologyMap (a ≫ b) (k' + 2) z =
            Mod2CapProduct.cohomologyMap a (k' + 2) (Mod2CapProduct.cohomologyMap b (k' + 2) z) :=
        fun {A B C} a b z => Submodule.Quotient.induction_on _ z fun _ => rfl
      have hpm_f0 : (postnikovMap f (k' + 1)).app (op ⦋0⦌) (postnikovBase Y (k' + 1) y₀) = postnikovBase X (k' + 1) x₀ :=
        congrArg postnikovMk hf
      have hfib_sq : kanHofibRFiberIncl (postnikovProj Y (k' + 1)) (x₀ := y₀) (y₀ := postnikovBase Y (k' + 1) y₀) rfl ≫ cf =
          kanLoopMapR (postnikovMap f (k' + 1)) hpm_f0 ≫
            kanHofibRFiberIncl (postnikovProj X (k' + 1)) (x₀ := x₀) (y₀ := postnikovBase X (k' + 1) x₀) rfl := by
        ext q σ; apply Subtype.ext; refine Prod.ext ?_ (Subtype.ext rfl)
        exact (ConcreteCategory.congr_hom (f.naturality (toZero q.unop).op) y₀).trans
          (congrArg (X.map (toZero q.unop).op) hf)
      have hloop_zero : Mod2CapProduct.cohomologyMap (kanLoopMapR (postnikovMap f (k' + 1)) hpm_f0) (k' + 2) = 0 := by
        apply LinearMap.ext; intro z
        obtain ⟨z', rfl⟩ := (reducedToMod2_bijective_of_pos
          (kanLoopSpaceR (postnikovStage X (k' + 1)) (postnikovBase X (k' + 1) x₀))
          (kanLoopRBase (postnikovStage X (k' + 1)) (postnikovBase X (k' + 1) x₀)) (by omega : 1 ≤ k' + 2)).2 z
        obtain ⟨w', hw'⟩ := (loopCohomologyMapR_bijective (postnikovBase X (k' + 1) x₀) hm hPXconn
          (m := k' + 2) (by omega) (by omega)).2 z'
        rw [← hw', ← reducedToMod2_natural (hf := kanLoopMapR_base (postnikovMap f (k' + 1)) hpm_f0), loopCohomologyMapR_natural]
        have h0 : reducedCohomologyMap (postnikovMap f (k' + 1)) hpm_f0 (k' + 3) w' = 0 :=
          reducedToMod2_injective _ _ _ (by rw [reducedToMod2_natural, hfP, LinearMap.zero_apply, map_zero])
        rw [h0, map_zero, map_zero]; rfl
      have hcf_ker : Mod2CapProduct.cohomologyMap cf (k' + 2) v0 ∈
          LinearMap.ker (Mod2CapProduct.cohomologyMap (kanHofibRFiberIncl (postnikovProj Y (k' + 1)) (x₀ := y₀) (y₀ := postnikovBase Y (k' + 1) y₀) rfl) (k' + 2)) := by
        rw [LinearMap.mem_ker, ← hcomp_coh, hfib_sq, hcomp_coh, hloop_zero, LinearMap.zero_apply]
      rw [← hserre_tot] at hcf_ker; rcases hcf_ker with ⟨y, hy⟩
      have hcg_proj : cg ≫ pY = pZ ≫ g := by ext q z; rfl
      rw [hcomp_coh, ← hy, ← hcomp_coh, hcg_proj, hcomp_coh, hg0, LinearMap.zero_apply, map_zero]
    have hv_zero : reducedCohomologyMap (cg ≫ cf) hcgf0 (k' + 2) v = 0 :=
      reducedToMod2_injective CZ cz₀ (k' + 2) (by rw [reducedToMod2_natural, hv, hcoh_zero, map_zero])
    rw [hv_zero, kanPiMod2Pairing_zero_left]

end WhiteheadTwoDvd

/-! ### 2. `IsAdamsStage` Level-to-Stable Bridge and Adams Vanishing Line -/

section VanishingLine

private lemma kanSeqColimit_of_bijective_of_ge {A : ℕ → Type} [∀ n, AddCommGroup (A n)]
    (s : ∀ n, A n →+ A (n + 1)) (n₀ : ℕ) (hb : ∀ n ≥ n₀, Function.Bijective (s n)) :
    Function.Bijective (KanSeqColimit.of s n₀) := by
  have hiter_bij : ∀ {a b : ℕ} (h : a ≤ b), n₀ ≤ a → Function.Bijective (iterStepTo s h) := by
    intro a b h ha
    refine Nat.le_induction (by
      have hid : (⇑(iterStepTo s (le_refl a))) = id := funext fun x => iterStepTo_refl s a x
      rw [hid]; exact Function.bijective_id) (fun k hk ih => ?_) b h
    have hcomp : (⇑(iterStepTo s (Nat.le_succ_of_le hk))) = s k ∘ iterStepTo s hk :=
      funext fun x => iterStepTo_succ s hk x
    rw [hcomp]; exact (hb k (le_trans ha hk)).comp ih
  refine ⟨fun x y hxy => ?_, fun z => Quotient.inductionOn z fun ⟨k, a⟩ => ?_⟩
  · obtain ⟨k, hk, heq⟩ := (KanSeqColimit.of_eq_zero_iff s n₀ (x - y)).mp (by rw [map_sub, hxy, sub_self])
    exact sub_eq_zero.mp ((hiter_bij hk le_rfl).1 (heq.trans (map_zero _).symm))
  · by_cases hkn : k ≤ n₀
    · exact ⟨iterStepTo s hkn a, KanSeqColimit.of_iterStepTo s hkn a⟩
    · have hnk : n₀ ≤ k := by omega
      obtain ⟨x, hx⟩ := (hiter_bij hnk le_rfl).2 a
      exact ⟨x, (KanSeqColimit.of_iterStepTo s hnk x).symm.trans (congrArg (KanSeqColimit.of s k) hx)⟩

/-- For any `IsAdamsStage X`, space-level homotopy at level `r ≥ max(2, kanStableShift k)`
agrees with `kanStableHomotopyGroup X k`. -/
def adamsStageLevelEquiv {X : KanSpectrum} (hX : IsAdamsStage X) (k : ℤ) (r : ℕ)
    (hr : 2 ≤ r) (hkr : kanStableShift k ≤ r) :
    kanPiAddGroup (X.space r) (X.base r) (kanStableDeg k - 2 + (r - kanStableShift k)) ≃+
      kanStableHomotopyGroup X k :=
  (kanPiAddGroupCongr X (Nat.add_sub_of_le hkr).symm rfl).trans
    (AddEquiv.ofBijective (KanSeqColimit.of (kanStepHom X k) (r - kanStableShift k))
      (kanSeqColimit_of_bijective_of_ge (kanStepHom X k) (r - kanStableShift k) fun n hn => by
        have heq : kanStableShift k + n = (kanStableShift k + n - 2) + 2 := by omega
        change Function.Bijective (kanSpectrumLevelStep X (kanStableShift k + n) (kanStableDeg k - 2 + n))
        rw [heq]; exact hX.omega (kanStableShift k + n - 2) (kanStableDeg k - 2 + n)))

private lemma adamsStage_seqLoopCohStep_bijective {X : KanSpectrum} (hX : IsAdamsStage X)
    (d r : ℕ) (hr : d + 5 ≤ r) :
    Function.Bijective (seqLoopCohStep X.space X.base X.structMap X.structMap_base d r) := by
  have hloop : Function.Bijective (loopCohomologyMap (X.space (r + 1)) (X.base (r + 1)) (d + r)) :=
    loopCohomologyMap_bijective (X.base (r + 1)) (k := r + 1) (by omega)
      (fun j hj => hX.conn (r + 1) j (by omega)) (by omega) (by omega)
  have hLconn : ∀ j < r, Subsingleton (kanPi (kanLoopSpace (X.space (r + 1)) (X.base (r + 1)))
      (kanLoopBase (X.space (r + 1)) (X.base (r + 1))) j) := fun j hj =>
    (kanLoopPiEquiv (X.space (r + 1)) (X.base (r + 1)) j).subsingleton_congr.mpr (hX.conn (r + 1) (j + 1) (by omega))
  have hpi : ∀ j, Function.Bijective (kanPiMap (X.structMap r) (X.structMap_base r) j) := fun j => by
    by_cases hj : j < 2
    · exact ⟨fun _ _ _ => (hX.conn r j (by omega)).elim _ _, fun _ => ⟨kanPiMk RelativeMorphism.const, (hLconn j (by omega)).elim _ _⟩⟩
    · have hst : Function.Bijective (kanSpectrumLevelStep X r (j - 2)) := by
        rw [show r = (r - 2) + 2 by omega]; exact hX.omega (r - 2) (j - 2)
      have h1 : Function.Bijective (kanPiMonoidHom (X.structMap r) (X.structMap_base r) (j - 2 + 1)) :=
        (Function.Bijective.of_comp_iff' (kanLoopPiMulEquiv (X.space (r + 1)) (X.base (r + 1)) (j - 2 + 1)).bijective _).mp hst
      rw [show j = (j - 2 + 1) + 1 by omega]; exact h1
  have hmod2 : Function.Bijective (Mod2CapProduct.cohomologyMap (X.structMap r) (d + r)) :=
    cohomology_bijective_of_kanPi_bijective (X.structMap r) (X.structMap_base r) (m := r) (by omega)
      (fun j hj => hX.conn r j (by omega)) hLconn hpi (by omega) (by omega)
  have hred : Function.Bijective (reducedCohomologyMap (X.structMap r) (X.structMap_base r) (d + r)) := by
    refine (Function.Bijective.of_comp_iff' (reducedToMod2_bijective_of_pos (X.space r) (X.base r) (by omega : 1 ≤ d + r)) _).mp ?_
    rw [show (reducedToMod2 (X.space r) (X.base r) (d + r) ∘ reducedCohomologyMap (X.structMap r) (X.structMap_base r) (d + r)) =
      Mod2CapProduct.cohomologyMap (X.structMap r) (d + r) ∘ reducedToMod2 _ _ (d + r) from
      funext (reducedToMod2_natural (X.structMap r) (X.structMap_base r) (d + r))]
    exact hmod2.comp (reducedToMod2_bijective_of_pos _ _ (by omega : 1 ≤ d + r))
  exact hred.comp hloop

private def redCohCast {X : KanSpectrum} {d a b : ℕ} (h : a = b)
    (x : ReducedCohomology (X.space a) (X.base a) (d + a)) :
    ReducedCohomology (X.space b) (X.base b) (d + b) := by subst h; exact x

/-- In the stable range `d + 5 ≤ r`, evaluating `u ∈ H^d(X; 𝔽₂)` at space level `r` is bijective. -/
theorem adamsStage_eval_bijective {X : KanSpectrum} (hX : IsAdamsStage X)
    (d r : ℕ) (hr : d + 5 ≤ r) :
    Function.Bijective (fun u : (kanSpectrumMod2Cohomology X).carrier d => u.1 r) := by
  let step := seqLoopCohStep X.space X.base X.structMap X.structMap_base d
  constructor
  · intro u v huv; apply Subtype.ext; funext j
    by_cases hj : j ≤ r
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
      induction k generalizing j with
      | zero => rw [show j = r by omega]; exact huv
      | succ k ih => rw [← u.2 j, ← v.2 j]; exact congrArg (step j) (ih (j + 1) (by omega) (by omega))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ j by omega)
      clear hj; induction k with
      | zero => exact huv
      | succ k ih =>
        apply (adamsStage_seqLoopCohStep_bijective hX d (r + k) (by omega)).1
        exact (u.2 (r + k)).trans (ih.trans (v.2 (r + k)).symm)
  · intro y
    let invStep : ∀ k, ReducedCohomology (X.space (r + k)) (X.base (r + k)) (d + (r + k)) →
        ReducedCohomology (X.space (r + k + 1)) (X.base (r + k + 1)) (d + (r + k + 1)) :=
      fun k => (Equiv.ofBijective _ (adamsStage_seqLoopCohStep_bijective hX d (r + k) (by omega))).symm
    let up : ∀ k, ReducedCohomology (X.space (r + k)) (X.base (r + k)) (d + (r + k)) := Nat.rec y fun k prev => invStep k prev
    let down : ∀ k, k ≤ r → ReducedCohomology (X.space (r - k)) (X.base (r - k)) (d + (r - k)) :=
      Nat.rec (fun _ => y) fun k prev hkr =>
        step (r - (k + 1)) (redCohCast (by omega : r - k = r - (k + 1) + 1) (prev (by omega)))
    let seq : ∀ j, ReducedCohomology (X.space j) (X.base j) (d + j) := fun j =>
      if hj : j ≤ r then redCohCast (by omega : r - (r - j) = j) (down (r - j) (by omega))
      else redCohCast (by omega : r + (j - r) = j) (up (j - r))
    refine ⟨⟨seq, fun j => ?_⟩, ?_⟩
    · by_cases hj : j + 1 ≤ r
      · have hj' : j ≤ r := by omega
        have hstep : ∀ k (hk : k + 1 ≤ r) (a : ℕ) (ha : r - (k + 1) = a) (ha1 : r - k = a + 1),
            step a (redCohCast ha1 (down k (by omega))) = redCohCast ha (down (k + 1) hk) := by
          rintro k hk _ rfl _; rfl
        have hsub : r - j = r - (j + 1) + 1 := by omega
        simp only [seq, dif_pos hj, dif_pos hj']
        have h1 : ∀ {k₁ k₂ : ℕ} (h : k₁ = k₂) (hk₁ : k₁ ≤ r) (hk₂ : k₂ ≤ r) (ha₁ : r - k₁ = j) (ha₂ : r - k₂ = j),
            redCohCast ha₁ (down k₁ hk₁) = redCohCast ha₂ (down k₂ hk₂) := by rintro _ _ rfl _ _ _ _; rfl
        exact (hstep (r - (j + 1)) (by omega) j (by omega) (by omega)).trans (h1 hsub.symm (by omega) (by omega) (by omega) (by omega))
      · by_cases hjeq : j = r
        · subst hjeq; simp only [seq, dif_pos le_rfl, dif_neg (by omega : ¬ j + 1 ≤ j)]
          have hup1 : ∀ {k : ℕ} (hk : k = 1) (ha : j + k = j + 1),
              redCohCast ha (up k) = invStep 0 y := by rintro _ rfl _; rfl
          have hdn0 : ∀ {k : ℕ} (hk : k = 0) (hle : k ≤ j) (ha : j - k = j),
              redCohCast ha (down k hle) = y := by rintro _ rfl _ _; rfl
          rw [hup1 (by omega) _, hdn0 (Nat.sub_self j) _ _]
          exact (Equiv.ofBijective _ (adamsStage_seqLoopCohStep_bijective hX d j hr)).apply_symm_apply y
        · have hj' : ¬ j ≤ r := by omega
          simp only [seq, dif_neg hj, dif_neg hj']
          have h2 : ∀ k (a : ℕ) (ha : r + k = a) (ha1 : r + (k + 1) = a + 1),
              step a (redCohCast ha1 (up (k + 1))) = redCohCast ha (up k) := by
            rintro k _ rfl _
            exact (Equiv.ofBijective _ (adamsStage_seqLoopCohStep_bijective hX d (r + k) (by omega))).apply_symm_apply (up k)
          have h3 : ∀ {k₁ k₂ : ℕ} (h : k₁ = k₂) (ha₁ : r + k₁ = j + 1) (ha₂ : r + k₂ = j + 1),
              redCohCast ha₁ (up k₁) = redCohCast ha₂ (up k₂) := by rintro _ _ rfl _ _; rfl
          rw [h3 (show j + 1 - r = (j - r) + 1 by omega) _ (by omega)]
          exact h2 (j - r) j (by omega) (by omega)
    · have hdn0 : ∀ {k : ℕ} (hk : k = 0) (hle : k ≤ r) (ha : r - k = r),
          redCohCast ha (down k hle) = y := by rintro _ rfl _ _; rfl
      simp only [seq, dif_pos le_rfl]; exact hdn0 (Nat.sub_self r) _ _

/-- Every Adams tower fiber projection induces `0` on space-level mod-2 cohomology in the stable range. -/
theorem adamsStage_proj_space_coh_zero (E : Spectrum) (hConn : IsConnectiveSpectrum E)
    (hFin : IsFiniteTypeSpectrum E) (s d r : ℕ) (hr : d + 5 ≤ r) :
    Mod2CapProduct.cohomologyMap ((kanSpectrumHofibProj ((buildAdamsTower E hConn hFin).map s)).level r) (d + r) = 0 := by
  let T := buildAdamsTower E hConn hFin
  apply LinearMap.ext; intro z
  obtain ⟨y, rfl⟩ := (reducedToMod2_bijective_of_pos ((T.stage s).space r) ((T.stage s).base r) (by omega : 1 ≤ d + r)).2 z
  obtain ⟨u, rfl⟩ := (adamsStage_eval_bijective (buildAdamsTower_isAdamsStage E hConn hFin s) d r hr).2 y
  rw [← reducedToMod2_natural (hf := (kanSpectrumHofibProj (T.map s)).level_base r)]
  have h0 : reducedCohomologyMap ((kanSpectrumHofibProj (T.map s)).level r)
      ((kanSpectrumHofibProj (T.map s)).level_base r) (d + r) (u.1 r) = 0 :=
    congrFun (congrArg Subtype.val (buildAdamsTower_proj_coh_zero E hConn hFin s d u)) r
  rw [h0, map_zero]; rfl

private lemma adamsStage_coh_eq_zero_of_pairing_zero {X : KanSpectrum} (hX : IsAdamsStage X) (s : ℕ)
    (hconn : ∀ j < (s + 5) + s, Subsingleton (kanPi (X.space (s + 5)) (X.base (s + 5)) j))
    (u : (kanSpectrumMod2Cohomology X).carrier s)
    (hpair : ∀ x : kanStableHomotopyGroup X (s : ℤ), kanSpectrumPairing X s u x = 0) :
    u = 0 := by
  let r := s + 5; let m := s + r - 2
  have hm2 : m + 2 = s + r := by dsimp only [m, r]; omega
  have hconn_m : ∀ j < m + 2, Subsingleton (kanPi (X.space r) (X.base r) j) := by
    intro j hj; exact hconn j (by dsimp only [m, r] at hj; omega)
  apply (adamsStage_eval_bijective hX s r le_rfl).1
  apply (gradCast (M := ReducedCohomology (X.space r) (X.base r)) hm2.symm).injective
  change gradCast (M := ReducedCohomology (X.space r) (X.base r)) hm2.symm (u.1 r) =
    gradCast (M := ReducedCohomology (X.space r) (X.base r)) hm2.symm 0
  rw [map_zero]; apply reducedToMod2_injective
  apply (hurewicz_mod2_equiv (X.base r) (m + 1) hconn_m).injective
  rw [map_zero, map_zero]; apply AddMonoidHom.ext; intro a
  rw [kanPiMod2Pairing_eq_hurewicz (X.base r) m hconn_m]
  let n0 := kanStableShift (s : ℤ) + (r - kanStableShift (s : ℤ))
  let d0 := kanStableDeg (s : ℤ) - 2 + (r - kanStableShift (s : ℤ))
  have hn0 : n0 = r := by dsimp only [n0, r, kanStableShift]; omega
  have hd0 : d0 = m := by dsimp only [d0, m, r, kanStableDeg, kanStableShift]; omega
  have haux : ∀ {n' d' : ℕ} (hn : n' = r) (hd : d' = m) (hdeg : s + n' = d' + 2)
      (a' : kanPiAddGroup (X.space n') (X.base n') d'),
      kanPiMod2Pairing (X.space n') (X.base n') d'
        (gradCast (M := ReducedCohomology (X.space n') (X.base n')) hdeg (u.1 n')) a' =
      kanPiMod2Pairing (X.space r) (X.base r) m
        (gradCast (M := ReducedCohomology (X.space r) (X.base r)) hm2.symm (u.1 r))
        (kanPiAddGroupCongr X hn hd a') := by rintro _ _ rfl rfl _ _; rfl
  have hinv : ∀ {n₁ n₂ d₁ d₂ : ℕ} (hn : n₁ = n₂) (hd : d₁ = d₂) (x : kanPiAddGroup (X.space n₂) (X.base n₂) d₂),
      kanPiAddGroupCongr X hn hd (kanPiAddGroupCongr X hn.symm hd.symm x) = x := by rintro _ _ _ _ rfl rfl _; rfl
  have hcomp : ∀ {n₁ n₂ d₁ d₂ : ℕ} (hn : n₁ = n₂) (hd : d₁ = d₂) (x : kanPiAddGroup (X.space n₂) (X.base n₂) d₂),
      kanPiAddGroupCongr X hn.symm rfl (kanPiAddGroupCongr X rfl hd.symm x) = kanPiAddGroupCongr X hn.symm hd.symm x := by
    rintro _ _ _ _ rfl rfl _; rfl
  have hval := hpair (adamsStageLevelEquiv hX (s : ℤ) r (by omega) (by dsimp only [r, kanStableShift]; omega)
    (kanPiAddGroupCongr X rfl hd0.symm a))
  change kanPiMod2Pairing (X.space n0) (X.base n0) d0 (gradCast _ (u.1 n0))
    (kanPiAddGroupCongr X hn0.symm rfl (kanPiAddGroupCongr X rfl hd0.symm a)) = 0 at hval
  rw [hcomp hn0 hd0 a] at hval
  have heq := haux hn0 hd0 (by dsimp only [n0, d0, kanStableDeg, kanStableShift]; omega)
    (kanPiAddGroupCongr X hn0.symm hd0.symm a)
  rw [hinv hn0 hd0 a] at heq
  exact heq.symm.trans hval

/-- **Adams Vanishing Line:** minimal free `𝒜`-covers force `π_k^s(stage s) = 0` for all `k < s`. -/
theorem buildAdamsTower_vanishing (E : Spectrum) (hConn : IsConnectiveSpectrum E)
    (hFin : IsFiniteTypeSpectrum E) :
    ∀ (s : ℕ) (k : ℤ), k < (s : ℤ) →
      Subsingleton (kanStableHomotopyGroup ((buildAdamsTower E hConn hFin).stage s) k) := by
  let T := buildAdamsTower E hConn hFin
  intro s; induction s with
  | zero => intro k hk; exact (adamsAbutmentEquiv T k).toEquiv.subsingleton_congr.mpr (hConn k hk)
  | succ s ih =>
    have hX := buildAdamsTower_isAdamsStage E hConn hFin s
    have hspace_conn : ∀ r ≥ 2, ∀ j < r + s,
        Subsingleton (kanPi ((T.stage s).space r) ((T.stage s).base r) j) := fun r hr j hj => by
      by_cases hj2 : j < 2
      · exact hX.conn r j (by omega)
      · have hj_eq : j = (j - 2) + 2 := by omega
        rw [hj_eq]
        let k : ℤ := (j : ℤ) - (r : ℤ)
        let e : kanPiAddGroup ((T.stage s).space r) ((T.stage s).base r) (j - 2) ≃+ kanStableHomotopyGroup (T.stage s) k :=
          (kanPiAddGroupCongr (T.stage s) rfl (by unfold k kanStableDeg kanStableShift; omega)).trans
            (adamsStageLevelEquiv hX k r hr (by unfold k kanStableShift; omega))
        exact (Equiv.subsingleton_congr Additive.ofMul).mpr (e.toEquiv.subsingleton_congr.mpr (ih k (by omega)))
    have hcoh_lt : ∀ d < s, Subsingleton ((kanSpectrumMod2Cohomology (T.stage s)).carrier d) := fun d hd => by
      let r := d + 5
      exact (Equiv.ofBijective _ (adamsStage_eval_bijective hX d r le_rfl)).subsingleton_congr.mpr
        ((Equiv.ofBijective _ (reducedToMod2_bijective_of_pos _ _ (by omega : 1 ≤ d + r))).subsingleton_congr.mpr
          ((simpCohomologyZMod2Equiv _ (d + r)).toEquiv.subsingleton_congr.mp
            (hurewicz_cohomology_vanish (ZMod 2) ((T.stage s).base r) (by omega) (by omega) (hspace_conn r (by omega)))))
    obtain ⟨hmult_lt, hmap_inj⟩ := buildAdamsTower_map_coh_inj_of_lt_subsingleton E hConn hFin s s hcoh_lt
    have hmap_surj_s : Function.Surjective ((T.map s).inducedHom (s : ℤ)) := by
      let eK := genEMKanSpectrum_pi_nonneg (T.mult s) s
      let I : Submodule (ZMod 2) (Fin (T.mult s s) → ZMod 2) :=
        { carrier := Set.range (fun x => eK ((T.map s).inducedHom (s : ℤ) x))
          add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, by dsimp only; rw [map_add, map_add]⟩
          zero_mem' := ⟨0, by dsimp only; rw [map_zero, map_zero]⟩
          smul_mem' := by
            rintro c _ ⟨x, rfl⟩
            rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl
            · exact ⟨0, by dsimp only; rw [map_zero, map_zero, zero_smul]⟩
            · exact ⟨x, by dsimp only; rw [one_smul]⟩ }
      intro y; by_contra hy
      have hqy : (Submodule.Quotient.mk (eK y) : (Fin (T.mult s s) → ZMod 2) ⧸ I) ≠ 0 :=
        mt (Submodule.Quotient.mk_eq_zero I).mp fun ⟨x, hx⟩ => hy ⟨x, eK.injective hx⟩
      let b := Module.Basis.ofVectorSpace (ZMod 2) ((Fin (T.mult s s) → ZMod 2) ⧸ I)
      obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp fun h0 => hqy (b.repr.injective (h0.trans (map_zero _).symm))
      let ψ : (Fin (T.mult s s) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        ((Finsupp.lapply idx).comp b.repr.toLinearMap).comp (Submodule.mkQ I)
      let v : (kanSpectrumMod2Cohomology (genEMKanSpectrum (T.mult s))).carrier s :=
        ∑ i : Fin (T.mult s s), ψ (Pi.single i 1) • genEMFundClass (T.mult s) s i
      have hpair_v : ∀ z : kanStableHomotopyGroup (genEMKanSpectrum (T.mult s)) (s : ℤ),
          kanSpectrumPairing (genEMKanSpectrum (T.mult s)) s v z = ψ (eK z) := fun z => by
        have hsum : ∀ (S : Finset (Fin (T.mult s s))),
            kanSpectrumPairing (genEMKanSpectrum (T.mult s)) s
              (∑ i ∈ S, ψ (Pi.single i 1) • genEMFundClass (T.mult s) s i) z =
            ∑ i ∈ S, ψ (Pi.single i 1) * (eK z i) := fun S => by
          induction S using Finset.induction_on with
          | empty => simp [kanSpectrumPairing_zero_left]
          | insert a S ha ihS =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, kanSpectrumPairing_add_left,
              kanSpectrumPairing_smul_left, kanSpectrumPairing_genEMFundClass, ihS]
        rw [hsum Finset.univ]
        have hdecomp : eK z = ∑ i : Fin (T.mult s s), (eK z i) • Pi.single i (1 : ZMod 2) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hdecomp, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      have hv_ne : v ≠ 0 := fun hv0 =>
        hidx (show ψ (eK y) = 0 by rw [← hpair_v y, hv0, kanSpectrumPairing_zero_left])
      have huv0 : (kanSpectrumMod2CohomologyMap (T.map s)).toFun s v = 0 :=
        adamsStage_coh_eq_zero_of_pairing_zero hX s (hspace_conn (s + 5) (by omega)) _ fun x => by
          rw [kanSpectrumPairing_natural, hpair_v]
          change ((Finsupp.lapply idx).comp b.repr.toLinearMap) (Submodule.Quotient.mk (eK ((T.map s).inducedHom (s : ℤ) x))) = 0
          rw [(Submodule.Quotient.mk_eq_zero I).mpr ⟨x, rfl⟩, map_zero]
      exact hv_ne (hmap_inj (huv0.trans (map_zero _).symm))
    intro k hk
    let eShift : kanStableHomotopyGroup (T.stage (s + 1)) k ≃+ kanStableHomotopyGroup (kanSpectrumHofib (T.map s)) (k - 1) :=
      (kanStableCast (T.stage_succ s) (sub_add_cancel k 1).symm).trans (shiftSpectrumPiEquiv (kanSpectrumHofib (T.map s)) (k - 1))
    refine eShift.toEquiv.subsingleton_congr.mpr ⟨fun a b => ?_⟩
    have hconst : ∀ u : kanStableHomotopyGroup (kanSpectrumHofib (T.map s)) (k - 1), u = 0 := fun u => by
      obtain ⟨y, rfl⟩ := (kanStable_exact_at_hofib (T.map s) (k - 1) u).mp ((ih (k - 1) (by omega)).elim _ 0)
      by_cases hks : k < (s : ℤ)
      · have hy0 : y = 0 := by
          by_cases hk0 : k < 0
          · exact (genEMKanSpectrum_pi_neg (T.mult s) (k - 1 + 1) (by omega)).elim y 0
          · have hsub : Subsingleton (kanStableHomotopyGroup (genEMKanSpectrum (T.mult s)) (k - 1 + 1)) := by
              rw [show k - 1 + 1 = (k.toNat : ℤ) by omega]
              refine (genEMKanSpectrum_pi_nonneg (T.mult s) k.toNat).toEquiv.subsingleton_congr.mpr ?_
              rw [hmult_lt k.toNat (by omega)]; exact inferInstance
            exact hsub.elim y 0
        rw [hy0, map_zero]
      · have hkeq : k - 1 + 1 = (s : ℤ) := by omega
        obtain ⟨x, hx⟩ := hmap_surj_s (kanStableCast rfl hkeq y)
        refine (kanStable_exact_at_target (T.map s) (k - 1) y).mpr ⟨kanStableCast rfl hkeq.symm x,
          (kanStableCast rfl hkeq).injective ?_⟩
        have hnat : ∀ {a b : ℤ} (h : a = b) (z : kanStableHomotopyGroup (T.stage s) b),
            kanStableCast rfl h ((T.map s).inducedHom a (kanStableCast rfl h.symm z)) = (T.map s).inducedHom b z := by
          rintro _ _ rfl _; rfl
        exact (hnat hkeq x).trans hx
    exact (hconst a).trans (hconst b).symm

/-- Uniform space-level connectivity across every stage of `buildAdamsTower`:
`π_j((stage s).space r) = 0` for all `r ≥ 2` and `j < r + s`. -/
theorem buildAdamsTower_space_conn (E : Spectrum) (hConn : IsConnectiveSpectrum E)
    (hFin : IsFiniteTypeSpectrum E) (s r : ℕ) (hr : 2 ≤ r) :
    ∀ j < r + s, Subsingleton (kanPi (((buildAdamsTower E hConn hFin).stage s).space r)
      (((buildAdamsTower E hConn hFin).stage s).base r) j) := fun j hj => by
  let T := buildAdamsTower E hConn hFin; have hX := buildAdamsTower_isAdamsStage E hConn hFin s
  by_cases hj2 : j < 2
  · exact hX.conn r j (by omega)
  · rw [show j = (j - 2) + 2 by omega]
    let k : ℤ := (j : ℤ) - (r : ℤ)
    let e : kanPiAddGroup ((T.stage s).space r) ((T.stage s).base r) (j - 2) ≃+ kanStableHomotopyGroup (T.stage s) k :=
      (kanPiAddGroupCongr (T.stage s) rfl (by unfold k kanStableDeg kanStableShift; omega)).trans
        (adamsStageLevelEquiv hX k r hr (by unfold k kanStableShift; omega))
    exact (Equiv.subsingleton_congr Additive.ofMul).mpr
      (e.toEquiv.subsingleton_congr.mpr (buildAdamsTower_vanishing E hConn hFin s k (by omega)))

/-- Concrete sanity check: on `hF2KanSpectrum`, `adamsStage_eval_bijective` gives a bijection
between `H^0(H𝔽₂; 𝔽₂)` and `H̃^5(K(𝔽₂, 5); 𝔽₂)`. -/
theorem adamsVanishingLine_sanity :
    Function.Bijective (fun u : (kanSpectrumMod2Cohomology hF2KanSpectrum).carrier 0 => u.1 5) :=
  adamsStage_eval_bijective (genEM_isAdamsStage _) 0 5 le_rfl

end VanishingLine

end SymmetryPhysics.Topology.GeometricBordism.AdamsVanishingLine
