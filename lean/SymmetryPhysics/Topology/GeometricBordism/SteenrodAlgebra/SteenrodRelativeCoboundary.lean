/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodCupI
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodSquares
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2CapProduct

/-!
# Relative Steenrod Squares and Commutativity with the Pair Connecting Homomorphism

This module bridges simplicial sets `S : SSet.{u}` to `SimplicialFaceComplex.{u}`, induces
Steenrod squares `ssetSq` on `Mod2CapProduct.Cohomology S n` and `relSq` on relative mod-2
cohomology `Mod2CapProduct.RelCohomology S A n` for any subcomplex `A : S.Subcomplex`, and proves
that Steenrod squares commute with the pair connecting homomorphism
`coboundaryConnect : H^n(A; ZMod 2) → H^{n+1}(S, A; ZMod 2)`:
`relSq S A (n + 1) k (coboundaryConnect S A n x) = relCohomologyCast ... (coboundaryConnect S A (n + k) (ssetSq A n k x))`.
A concrete non-vacuous sanity check is given on `(Δ[2], ∂Δ[2])`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct

universe u

/-! ## Bridge Between `SSet` and `SimplicialFaceComplex` -/

/-- View any simplicial set `S : SSet.{u}` as a `SimplicialFaceComplex.{u}` via its face maps. -/
abbrev ssetToFaceComplex (S : SSet.{u}) : SimplicialFaceComplex.{u} where
  simplex n := S _⦋n⦌
  face i σ := S.δ i σ
  face_face i j σ hij := by
    have hδ := congrArg (fun f : ⦋_⦌ ⟶ ⦋_ + 2⦌ => S.map f.op σ) (SimplexCategory.δ_comp_δ hij)
    simpa only [SimplicialObject.δ, op_comp, S.map_comp, types_comp_apply] using hδ

/-- Morphisms of simplicial sets induce morphisms of the underlying `SimplicialFaceComplex`. -/
def ssetHomToSimplicialMap {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) :
    SimplicialMap (ssetToFaceComplex S₁) (ssetToFaceComplex S₂) where
  toFun σ := f.app (op ⦋_⦌) σ
  map_face i σ := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op) σ

lemma coboundary_sset_eq (S : SSet.{u}) (n : ℕ) :
    SimplicialOrderFaces.coboundary (ssetToFaceComplex S) n = Mod2CapProduct.coboundary S n := by
  ext a σ; rfl

lemma cocycles_sset_eq (S : SSet.{u}) (n : ℕ) :
    cocycles S n = Cocycle (ssetToFaceComplex S) n := by
  ext a; simp only [cocycles, Cocycle, LinearMap.mem_ker, coboundary_sset_eq]

lemma ssetToFaceComplex_restrictFace (S : SSet.{u}) {p m : ℕ}
    (f : Fin (p + 1) ↪o Fin (m + 1)) (σ : S _⦋m⦌) :
    (ssetToFaceComplex S).restrictFace f σ = S.map (SimplexCategory.mkHom f.toOrderHom).op σ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_orderEmb f)
  induction d with
  | zero =>
    have hf : f = RelEmbedding.refl (· ≤ ·) := orderEmb_fin_self_eq_refl f
    subst hf; rw [(ssetToFaceComplex S).restrictFace_refl]
    have hid : SimplexCategory.mkHom
        (OrderEmbedding.toOrderHom (RelEmbedding.refl (· ≤ ·) : Fin (p + 1) ↪o Fin (p + 1))) = 𝟙 ⦋p⦌ := by
      ext i; rfl
    rw [hid, op_id]; change σ = S.map (𝟙 (op ⦋p⦌)) σ; rw [S.map_id]; rfl
  | succ d ih =>
    let k := maxMissing f
    let f' := factorThroughSuccAbove f k (maxMissing_not_mem f)
    have hf : f'.trans k.succAboveOrderEmb = f := factorThroughSuccAbove_trans f k (maxMissing_not_mem f)
    rw [← hf, (ssetToFaceComplex S).restrictFace_factor, ih f']
    have hcomp : SimplexCategory.mkHom f'.toOrderHom ≫ SimplexCategory.δ k =
        SimplexCategory.mkHom (OrderEmbedding.toOrderHom (f'.trans k.succAboveOrderEmb)) := by ext i; rfl
    rw [← hcomp, op_comp, S.map_comp]; rfl

lemma cupIAt_zero_eq_cochainCup (S : SSet.{u}) {p q : ℕ} (a : Mod2Cochain S p) (b : Mod2Cochain S q) :
    cupIAt (ssetToFaceComplex S) p q 0 (p + q) a b = cochainCup S a b := by
  have h : cupIAt (ssetToFaceComplex S) p q 0 (p + q) a b = awCup (ssetToFaceComplex S) a b :=
    cupI_zero_eq_awCup (ssetToFaceComplex S) a b
  rw [h]; funext σ; simp only [awCup, cochainCup_apply, ssetToFaceComplex_restrictFace]; rfl

lemma cochainMap_cupIAt {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) (p q i m : ℕ)
    (a : Mod2Cochain S₂ p) (b : Mod2Cochain S₂ q) :
    cochainMap f m (cupIAt (ssetToFaceComplex S₂) p q i m a b) =
      cupIAt (ssetToFaceComplex S₁) p q i m (cochainMap f p a) (cochainMap f q b) :=
  pullback_cupIAt (ssetHomToSimplicialMap f) p q i m a b

lemma cupIAt_mem_relCochains_left (S : SSet.{u}) (A : S.Subcomplex) (p q i m : ℕ)
    {a : Mod2Cochain S p} (ha : a ∈ relCochains S A p) (b : Mod2Cochain S q) :
    cupIAt (ssetToFaceComplex S) p q i m a b ∈ relCochains S A m := by
  change cochainMap A.ι m (cupIAt (ssetToFaceComplex S) p q i m a b) = 0
  rw [cochainMap_cupIAt, show cochainMap A.ι p a = 0 from ha, cupIAt_zero_left]

lemma cupIAt_mem_relCochains_right (S : SSet.{u}) (A : S.Subcomplex) (p q i m : ℕ)
    (a : Mod2Cochain S p) {b : Mod2Cochain S q} (hb : b ∈ relCochains S A q) :
    cupIAt (ssetToFaceComplex S) p q i m a b ∈ relCochains S A m := by
  change cochainMap A.ι m (cupIAt (ssetToFaceComplex S) p q i m a b) = 0
  rw [cochainMap_cupIAt, show cochainMap A.ι q b = 0 from hb, cupIAt_zero_right]

lemma cochainCast_cupIAt (S : SSet.{u}) (p q i : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (a : Mod2Cochain S p) (b : Mod2Cochain S q) :
    cochainCast S h (cupIAt (ssetToFaceComplex S) p q i m₁ a b) =
      cupIAt (ssetToFaceComplex S) p q i m₂ a b := by
  subst h; exact cochainCast_refl S m₁ _

/-! ## Absolute Steenrod Squares on `Mod2CapProduct.Cohomology` -/

/-- Canonical linear equivalence between `Mod2CapProduct.Cohomology S n` and
`SimplicialOrderFaces.Cohomology (ssetToFaceComplex S) n`. -/
def ssetCohomologyEquiv (S : SSet.{u}) (n : ℕ) :
    Mod2CapProduct.Cohomology S n ≃ₗ[ZMod 2]
      SimplicialOrderFaces.Cohomology (ssetToFaceComplex S) n :=
  Submodule.Quotient.equiv _ _
    { toFun := fun α => ⟨α.1, by change SimplicialOrderFaces.coboundary (ssetToFaceComplex S) n α.1 = 0
                                 rw [coboundary_sset_eq]; exact α.2⟩
      invFun := fun α => ⟨α.1, by change Mod2CapProduct.coboundary S n α.1 = 0
                                  rw [← coboundary_sset_eq]; exact α.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (by
      ext ⟨a, ha⟩
      simp only [Submodule.mem_map, LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff]
      cases n with
      | zero =>
        simp only [coboundaries, CoboundaryInCocycle, Coboundary, Submodule.mem_bot,
          Submodule.mem_comap, Submodule.coe_subtype, Subtype.ext_iff, ZeroMemClass.coe_zero]
        exact ⟨fun ⟨⟨_, _⟩, hb, hba⟩ => hba ▸ hb,
          fun ha0 => ⟨⟨a, by change Mod2CapProduct.coboundary S 0 a = 0
                             rw [← coboundary_sset_eq]; exact ha⟩, ha0, rfl⟩⟩
      | succ k =>
        simp only [coboundaries, CoboundaryInCocycle, Coboundary, LinearMap.mem_range,
          Submodule.mem_comap, Submodule.coe_subtype, Subtype.ext_iff, coboundary_sset_eq]
        exact ⟨fun ⟨⟨_, _⟩, ⟨c, hc⟩, hba⟩ => ⟨c, hc.trans hba⟩,
          fun ⟨c, hc⟩ => ⟨⟨a, by change Mod2CapProduct.coboundary S (k + 1) a = 0
                                 rw [← coboundary_sset_eq]; exact ha⟩, ⟨c, hc⟩, rfl⟩⟩)

@[simp] lemma ssetCohomologyEquiv_mk (S : SSet.{u}) (n : ℕ) (α : cocycles S n) :
    ssetCohomologyEquiv S n (cohomologyMk S n α) =
      cohomologyClass α.1 (by rw [coboundary_sset_eq]; exact α.2) := rfl

@[simp] lemma ssetCohomologyEquiv_symm_class (S : SSet.{u}) (n : ℕ)
    (a : Mod2Cochain S n) (ha : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) n a = 0) :
    (ssetCohomologyEquiv S n).symm (cohomologyClass a ha) =
      cohomologyMk S n ⟨a, by change Mod2CapProduct.coboundary S n a = 0
                              rw [← coboundary_sset_eq]; exact ha⟩ := rfl

/-- Steenrod square `Sq^k : H^n(S; ZMod 2) →ₗ[ZMod 2] H^{n+k}(S; ZMod 2)` on
`Mod2CapProduct.Cohomology`. -/
def ssetSq (S : SSet.{u}) (n k : ℕ) :
    Mod2CapProduct.Cohomology S n →ₗ[ZMod 2] Mod2CapProduct.Cohomology S (n + k) :=
  ((ssetCohomologyEquiv S (n + k)).symm.toLinearMap.comp
    (sq (ssetToFaceComplex S) n k)).comp (ssetCohomologyEquiv S n).toLinearMap

lemma ssetSq_mk_of_le (S : SSet.{u}) {n k : ℕ} (hkn : k ≤ n) (α : cocycles S n) :
    ssetSq S n k (cohomologyMk S n α) =
      cohomologyMk S (n + k)
        ⟨cupIAt (ssetToFaceComplex S) n n (n - k) (n + k) α.1 α.1, by
          change Mod2CapProduct.coboundary S (n + k) _ = 0; rw [← coboundary_sset_eq]
          exact cupIAt_self_cocycle (ssetToFaceComplex S) n (n - k) (n + k) α.1
            (by rw [coboundary_sset_eq]; exact α.2)⟩ := by
  simp only [ssetSq, LinearMap.comp_apply, LinearEquiv.coe_coe, ssetCohomologyEquiv_mk,
    sq_class_of_le (ssetToFaceComplex S) hkn α.1 (by rw [coboundary_sset_eq]; exact α.2),
    ssetCohomologyEquiv_symm_class]

theorem ssetSq_of_gt (S : SSet.{u}) {n k : ℕ} (h : n < k) (x : Mod2CapProduct.Cohomology S n) :
    ssetSq S n k x = 0 := by
  simp only [ssetSq, LinearMap.comp_apply, LinearEquiv.coe_coe, sq_of_gt (ssetToFaceComplex S) h, map_zero]

theorem ssetSq_zero (S : SSet.{u}) (n : ℕ) (x : Mod2CapProduct.Cohomology S n) :
    ssetSq S n 0 x = x := by
  change (ssetCohomologyEquiv S n).symm (sq (ssetToFaceComplex S) n 0 (ssetCohomologyEquiv S n x)) = x
  rw [sq_zero, LinearEquiv.symm_apply_apply]

theorem ssetSq_self_eq_cup (S : SSet.{u}) (n : ℕ) (x : Mod2CapProduct.Cohomology S n) :
    ssetSq S n n x = cup S x x := by
  refine Quotient.inductionOn' x fun α => ?_
  change ssetSq S n n (cohomologyMk S n α) = cup S (cohomologyMk S n α) (cohomologyMk S n α)
  rw [ssetSq_mk_of_le S (le_refl n) α, cup_mk]; congr 1; apply Subtype.ext
  simpa only [Nat.sub_self] using cupIAt_zero_eq_cochainCup S α.1 α.1

theorem cohomologyMap_ssetSq {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) (n k : ℕ)
    (x : Mod2CapProduct.Cohomology S₂ n) :
    Mod2CapProduct.cohomologyMap f (n + k) (ssetSq S₂ n k x) =
      ssetSq S₁ n k (Mod2CapProduct.cohomologyMap f n x) := by
  by_cases hkn : k ≤ n
  · refine Quotient.inductionOn' x fun α => ?_
    change Mod2CapProduct.cohomologyMap f (n + k) (ssetSq S₂ n k (cohomologyMk S₂ n α)) =
      ssetSq S₁ n k (Mod2CapProduct.cohomologyMap f n (cohomologyMk S₂ n α))
    rw [ssetSq_mk_of_le S₂ hkn, Mod2CapProduct.cohomologyMap_mk, Mod2CapProduct.cohomologyMap_mk,
      ssetSq_mk_of_le S₁ hkn]
    congr 1; exact Subtype.ext (cochainMap_cupIAt f n n (n - k) (n + k) α.1 α.1)
  · rw [ssetSq_of_gt S₂ (lt_of_not_ge hkn), ssetSq_of_gt S₁ (lt_of_not_ge hkn), map_zero]

/-! ## Relative Steenrod Squares on `Mod2CapProduct.RelCohomology` -/

/-- Degree-cast linear equivalence on relative mod-2 cohomology induced by `m = n`. -/
def relCohomologyCast (S : SSet.{u}) (A : S.Subcomplex) {m n : ℕ} (h : m = n) :
    RelCohomology S A m ≃ₗ[ZMod 2] RelCohomology S A n := by
  subst h; exact LinearEquiv.refl (ZMod 2) _

@[simp] lemma relCohomologyCast_rfl (S : SSet.{u}) (A : S.Subcomplex) {n : ℕ} (x : RelCohomology S A n) :
    relCohomologyCast S A rfl x = x := rfl

lemma relCohomologyCast_mk (S : SSet.{u}) (A : S.Subcomplex) {m n : ℕ} (h : m = n) (α : relCocycles S A m) :
    relCohomologyCast S A h (relCohomologyMk S A m α) =
      relCohomologyMk S A n ⟨cochainCast S h α.1, by subst h; simp [α.2]⟩ := by
  subst h; simp [relCohomologyCast]

private lemma relCohomologyMk_eq_iff (S : SSet.{u}) (A : S.Subcomplex) {n : ℕ}
    (α β : relCocycles S A n) :
    relCohomologyMk S A n α = relCohomologyMk S A n β ↔
      (⟨α.1 + β.1, Submodule.add_mem _ α.2 β.2⟩ : relCocycles S A n) ∈ relCoboundaries S A n := by
  rw [relCohomologyMk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  rw [show α - β = ⟨α.1 + β.1, Submodule.add_mem _ α.2 β.2⟩ from
    Subtype.ext (funext fun σ => Mod2CapProduct.zmod2_sub_eq_add (α.1 σ) (β.1 σ))]

private lemma cupIAt_symm_mem_relCocycles (S : SSet.{u}) (A : S.Subcomplex) (n i m : ℕ)
    (a b : relCocycles S A n) :
    cupIAt (ssetToFaceComplex S) n n i m a.1 b.1 +
      cupIAt (ssetToFaceComplex S) n n i m b.1 a.1 ∈ relCocycles S A m := by
  refine ⟨Submodule.add_mem _ (cupIAt_mem_relCochains_left S A n n i m a.2.1 b.1)
      (cupIAt_mem_relCochains_left S A n n i m b.2.1 a.1), ?_⟩
  change Mod2CapProduct.coboundary S m _ = 0; rw [← coboundary_sset_eq, map_add]
  change SimplicialOrderFaces.coboundary (ssetToFaceComplex S) m (cupIAt (ssetToFaceComplex S) n n i m a.1 b.1) +
      SimplicialOrderFaces.coboundary (ssetToFaceComplex S) m (cupIAt (ssetToFaceComplex S) n n i m b.1 a.1) = 0
  have ha0 : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) n a.1 = 0 := by rw [coboundary_sset_eq]; exact a.2.2
  have hb0 : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) n b.1 = 0 := by rw [coboundary_sset_eq]; exact b.2.2
  cases i with
  | zero =>
    rw [coboundary_cupIAt_zero, coboundary_cupIAt_zero, ha0, hb0,
      cupIAt_zero_left, cupIAt_zero_right, cupIAt_zero_left, cupIAt_zero_right, add_zero, add_zero]
  | succ i' =>
    rw [coboundary_cupIAt_succ, coboundary_cupIAt_succ, ha0, hb0,
      cupIAt_zero_left, cupIAt_zero_right, cupIAt_zero_left, cupIAt_zero_right, zero_add, zero_add, zero_add]
    funext σ; simp only [Pi.add_apply, Pi.zero_apply]
    rw [add_comm (cupIAt (ssetToFaceComplex S) n n i' (m + 1) b.1 a.1 σ)]; exact Mod2CapProduct.zmod2_add_self _

private lemma cupIAt_symm_mem_relCoboundaries (S : SSet.{u}) (A : S.Subcomplex) (n i k : ℕ)
    (a b : relCocycles S A n) :
    (⟨cupIAt (ssetToFaceComplex S) n n i (n + k) a.1 b.1 +
        cupIAt (ssetToFaceComplex S) n n i (n + k) b.1 a.1,
      cupIAt_symm_mem_relCocycles S A n i (n + k) a b⟩ : relCocycles S A (n + k)) ∈
      relCoboundaries S A (n + k) := by
  have ha0 : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) n a.1 = 0 := by rw [coboundary_sset_eq]; exact a.2.2
  have hb0 : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) n b.1 = 0 := by rw [coboundary_sset_eq]; exact b.2.2
  have hgen : ∀ (d : ℕ) (_ : n + k = d) (hd0 : d = 0 → n = 0),
      (⟨cupIAt (ssetToFaceComplex S) n n i d a.1 b.1 + cupIAt (ssetToFaceComplex S) n n i d b.1 a.1,
        cupIAt_symm_mem_relCocycles S A n i d a b⟩ : relCocycles S A d) ∈ relCoboundaries S A d := by
    intro d _ hd0
    cases d with
    | zero =>
      have hn : n = 0 := hd0 rfl; subst hn
      rw [relCoboundaries, Submodule.mem_bot]; apply Subtype.ext; funext σ
      simp only [Pi.add_apply, ZeroMemClass.coe_zero, Pi.zero_apply, cupIAt]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun U hU => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
      have hle : U.card ≤ 1 := by simpa using Finset.card_le_univ U
      have hUe : U = Finset.univ := Finset.eq_univ_of_card U (by simp; omega)
      subst hUe; rw [cupASet_univ, cupBSet_univ, mul_comm (evalFace (ssetToFaceComplex S) b.1 _ σ), Mod2CapProduct.zmod2_add_self]
    | succ m =>
      refine ⟨⟨cupIAt (ssetToFaceComplex S) n n (i + 1) m a.1 b.1,
        cupIAt_mem_relCochains_left S A n n (i + 1) m a.2.1 b.1⟩, Subtype.ext ?_⟩
      change Mod2CapProduct.coboundary S m (cupIAt (ssetToFaceComplex S) n n (i + 1) m a.1 b.1) = _
      rw [← coboundary_sset_eq, coboundary_cupIAt_succ, ha0, hb0, cupIAt_zero_left, cupIAt_zero_right, zero_add, zero_add]
  exact hgen (n + k) rfl (fun h => by omega)

private lemma cupIAt_relCoboundary_self_mem (S : SSet.{u}) (A : S.Subcomplex) (n' i k : ℕ)
    (c : relCochains S A n')
    (hmem : cupIAt (ssetToFaceComplex S) (n' + 1) (n' + 1) i (n' + 1 + k)
      (Mod2CapProduct.coboundary S n' c.1) (Mod2CapProduct.coboundary S n' c.1) ∈
        relCocycles S A (n' + 1 + k)) :
    (⟨_, hmem⟩ : relCocycles S A (n' + 1 + k)) ∈ relCoboundaries S A (n' + 1 + k) := by
  have hdd : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) (n' + 1) (Mod2CapProduct.coboundary S n' c.1) = 0 := by
    rw [coboundary_sset_eq]; exact Mod2CapProduct.coboundary_coboundary S n' c.1
  have hstep : ∀ (m : ℕ) (hrc : cupIAt (ssetToFaceComplex S) (n' + 1) (n' + 1) i (m + 1)
      (Mod2CapProduct.coboundary S n' c.1) (Mod2CapProduct.coboundary S n' c.1) ∈ relCocycles S A (m + 1)),
      (⟨_, hrc⟩ : relCocycles S A (m + 1)) ∈ relCoboundaries S A (m + 1) := by
    intro m hrc
    cases i with
    | zero =>
      refine ⟨⟨cupIAt (ssetToFaceComplex S) n' (n' + 1) 0 m c.1 (Mod2CapProduct.coboundary S n' c.1),
        cupIAt_mem_relCochains_left S A n' (n' + 1) 0 m c.2 _⟩, Subtype.ext ?_⟩
      change Mod2CapProduct.coboundary S m
        (cupIAt (ssetToFaceComplex S) n' (n' + 1) 0 m c.1 (Mod2CapProduct.coboundary S n' c.1)) = _
      rw [← coboundary_sset_eq, coboundary_cupIAt_zero, hdd, cupIAt_zero_right, add_zero, coboundary_sset_eq]
    | succ i' =>
      let w : Mod2Cochain S m :=
        cupIAt (ssetToFaceComplex S) n' (n' + 1) (i' + 1) m c.1 (Mod2CapProduct.coboundary S n' c.1) +
        cupIAt (ssetToFaceComplex S) n' n' i' m c.1 c.1
      have hw : w ∈ relCochains S A m := Submodule.add_mem _
        (cupIAt_mem_relCochains_left S A n' (n' + 1) (i' + 1) m c.2 _)
        (cupIAt_mem_relCochains_left S A n' n' i' m c.2 c.1)
      refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
      change Mod2CapProduct.coboundary S m w = _
      rw [← coboundary_sset_eq, map_add, coboundary_cupIAt_succ, hdd, cupIAt_zero_right, add_zero, coboundary_sset_eq]
      have hcc : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) m (cupIAt (ssetToFaceComplex S) n' n' i' m c.1 c.1) =
          cupIAt (ssetToFaceComplex S) (n' + 1) n' i' (m + 1) (Mod2CapProduct.coboundary S n' c.1) c.1 +
          cupIAt (ssetToFaceComplex S) n' (n' + 1) i' (m + 1) c.1 (Mod2CapProduct.coboundary S n' c.1) := by
        cases i' with
        | zero => rw [coboundary_cupIAt_zero, coboundary_sset_eq]
        | succ i'' =>
          rw [coboundary_cupIAt_succ, coboundary_sset_eq]; funext σ; simp only [Pi.add_apply]
          rw [add_assoc, Mod2CapProduct.zmod2_add_self, add_zero]
      rw [hcc]; funext σ; exact zmod2_cancel_triple _ _ _
  have hcast : ∀ (d : ℕ) (_ : (n' + k) + 1 = d) (hrc : cupIAt (ssetToFaceComplex S) (n' + 1) (n' + 1) i d
        (Mod2CapProduct.coboundary S n' c.1) (Mod2CapProduct.coboundary S n' c.1) ∈ relCocycles S A d),
      (⟨_, hrc⟩ : relCocycles S A d) ∈ relCoboundaries S A d := by rintro _ rfl; exact hstep (n' + k)
  exact hcast (n' + 1 + k) (by omega) hmem

private lemma cupIAt_self_mem_relCocycles (S : SSet.{u}) (A : S.Subcomplex) (n i m : ℕ)
    (a : relCocycles S A n) :
    cupIAt (ssetToFaceComplex S) n n i m a.1 a.1 ∈ relCocycles S A m :=
  ⟨cupIAt_mem_relCochains_left S A n n i m a.2.1 a.1, by
    change Mod2CapProduct.coboundary S m _ = 0; rw [← coboundary_sset_eq]
    exact cupIAt_self_cocycle (ssetToFaceComplex S) n i m a.1 (by rw [coboundary_sset_eq]; exact a.2.2)⟩

/-- Relative Steenrod square `Sq^k : H^n(S, A; ZMod 2) →ₗ[ZMod 2] H^{n+k}(S, A; ZMod 2)`. -/
def relSq (S : SSet.{u}) (A : S.Subcomplex) (n k : ℕ) :
    RelCohomology S A n →ₗ[ZMod 2] RelCohomology S A (n + k) :=
  if k ≤ n then
    Submodule.liftQ (relCoboundaries S A n)
      { toFun := fun a => relCohomologyMk S A (n + k)
            ⟨cupIAt (ssetToFaceComplex S) n n (n - k) (n + k) a.1 a.1,
              cupIAt_self_mem_relCocycles S A n (n - k) (n + k) a⟩
        map_add' := fun a b => by
          rw [← map_add, relCohomologyMk_eq_iff]
          have hexp : cupIAt (ssetToFaceComplex S) n n (n - k) (n + k) (a.1 + b.1) (a.1 + b.1) +
                (cupIAt (ssetToFaceComplex S) n n (n - k) (n + k) a.1 a.1 +
                  cupIAt (ssetToFaceComplex S) n n (n - k) (n + k) b.1 b.1) =
              cupIAt (ssetToFaceComplex S) n n (n - k) (n + k) a.1 b.1 +
                cupIAt (ssetToFaceComplex S) n n (n - k) (n + k) b.1 a.1 := by
            rw [cupIAt_add_left, cupIAt_add_right, cupIAt_add_right]; funext σ; exact zmod2_cancel_quad _ _ _ _
          convert cupIAt_symm_mem_relCoboundaries S A n (n - k) k a b using 1
          exact Subtype.ext hexp
        map_smul' := fun r a => by
          rw [← map_smul]; congr 1; apply Subtype.ext
          change cupIAt (ssetToFaceComplex S) n n (n - k) (n + k) (r • a.1) (r • a.1) =
            r • cupIAt (ssetToFaceComplex S) n n (n - k) (n + k) a.1 a.1
          rw [cupIAt_smul_left, cupIAt_smul_right, smul_smul, SimplicialOrderFaces.zmod2_mul_self] }
      (by
        intro a ha; rw [LinearMap.mem_ker]; change relCohomologyMk S A (n + k) _ = 0
        rw [relCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        cases n with
        | zero =>
          rw [relCoboundaries, Submodule.mem_bot] at ha
          have ha0 : a.1 = 0 := congrArg Subtype.val ha
          have hzero : (⟨cupIAt (ssetToFaceComplex S) 0 0 (0 - k) (0 + k) a.1 a.1,
              cupIAt_self_mem_relCocycles S A 0 (0 - k) (0 + k) a⟩ : relCocycles S A (0 + k)) = 0 :=
            Subtype.ext (by dsimp only; rw [ha0, cupIAt_zero_left]; rfl)
          rw [hzero]; exact Submodule.zero_mem _
        | succ n' =>
          rcases ha with ⟨c, hc⟩
          have hc' : Mod2CapProduct.coboundary S n' c.1 = a.1 := congrArg Subtype.val hc
          have hrc : cupIAt (ssetToFaceComplex S) (n' + 1) (n' + 1) (n' + 1 - k) (n' + 1 + k)
              (Mod2CapProduct.coboundary S n' c.1) (Mod2CapProduct.coboundary S n' c.1) ∈
              relCocycles S A (n' + 1 + k) := by
            rw [hc']; exact cupIAt_self_mem_relCocycles S A (n' + 1) (n' + 1 - k) (n' + 1 + k) a
          have heq : (⟨cupIAt (ssetToFaceComplex S) (n' + 1) (n' + 1) (n' + 1 - k) (n' + 1 + k) a.1 a.1,
              cupIAt_self_mem_relCocycles S A (n' + 1) (n' + 1 - k) (n' + 1 + k) a⟩ : relCocycles S A (n' + 1 + k)) =
              ⟨cupIAt (ssetToFaceComplex S) (n' + 1) (n' + 1) (n' + 1 - k) (n' + 1 + k)
                (Mod2CapProduct.coboundary S n' c.1) (Mod2CapProduct.coboundary S n' c.1), hrc⟩ :=
            Subtype.ext (by dsimp only; rw [hc'])
          rw [heq]; exact cupIAt_relCoboundary_self_mem S A n' (n' + 1 - k) k c hrc)
  else 0

lemma relSq_mk_of_le (S : SSet.{u}) (A : S.Subcomplex) {n k : ℕ} (hkn : k ≤ n) (a : relCocycles S A n) :
    relSq S A n k (relCohomologyMk S A n a) =
      relCohomologyMk S A (n + k)
        ⟨cupIAt (ssetToFaceComplex S) n n (n - k) (n + k) a.1 a.1,
          cupIAt_self_mem_relCocycles S A n (n - k) (n + k) a⟩ := by
  simp only [relSq, if_pos hkn, relCohomologyMk]; rfl

theorem relSq_of_gt (S : SSet.{u}) (A : S.Subcomplex) {n k : ℕ} (h : n < k) (x : RelCohomology S A n) :
    relSq S A n k x = 0 := by unfold relSq; rw [if_neg (not_le.mpr h), LinearMap.zero_apply]

theorem relSq_zero (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) (x : RelCohomology S A n) :
    relSq S A n 0 x = x := by
  refine Quotient.inductionOn' x fun a => ?_
  change relSq S A n 0 (relCohomologyMk S A n a) = relCohomologyMk S A n a
  rw [relSq_mk_of_le S A (Nat.zero_le n) a]; congr 1; exact Subtype.ext (cupIAt_diag_self (ssetToFaceComplex S) n a.1)

/-! ## Commutativity of Steenrod Squares with the Pair Connecting Homomorphism -/

private lemma zmod2_cancel_uv (X U V W : ZMod 2) : X + U + V + (W + (V + U)) = X + W := by
  revert X U V W; decide

private lemma relCohomologyMk_eq_cast_of_coboundary (S : SSet.{u}) (A : S.Subcomplex)
    {m d : ℕ} (h : m + 1 = d) (α : relCocycles S A d) (β : relCocycles S A (m + 1))
    (c : relCochains S A m) (hc : cochainCast S h (Mod2CapProduct.coboundary S m c.1) =
      α.1 + cochainCast S h β.1) :
    relCohomologyMk S A d α = relCohomologyCast S A h (relCohomologyMk S A (m + 1) β) := by
  subst h; rw [cochainCast_refl, cochainCast_refl] at hc
  rw [relCohomologyCast_rfl, relCohomologyMk_eq_iff]; exact ⟨c, Subtype.ext hc⟩

/-- Steenrod squares commute with the pair connecting homomorphism
`δ^* : H^n(A; ZMod 2) → H^{n+1}(S, A; ZMod 2)`:
`relSq (δ^* x) = δ^* (Sq^k x)`. -/
theorem relSq_coboundaryConnect (S : SSet.{u}) (A : S.Subcomplex) (n k : ℕ)
    (x : Mod2CapProduct.Cohomology (A : SSet.{u}) n) :
    relSq S A (n + 1) k (coboundaryConnect S A n x) =
      relCohomologyCast S A (Nat.add_right_comm n k 1)
        (coboundaryConnect S A (n + k) (ssetSq (A : SSet.{u}) n k x)) := by
  by_cases hgt : n + 1 < k
  · rw [relSq_of_gt S A hgt, ssetSq_of_gt (A : SSet.{u}) (by omega), map_zero, map_zero]
  · by_cases hkn : k ≤ n
    · refine Quotient.inductionOn' x fun y => ?_
      change relSq S A (n + 1) k (coboundaryConnect S A n (cohomologyMk (A : SSet.{u}) n y)) =
        relCohomologyCast S A (Nat.add_right_comm n k 1)
          (coboundaryConnect S A (n + k) (ssetSq (A : SSet.{u}) n k (cohomologyMk (A : SSet.{u}) n y)))
      rw [ssetSq_mk_of_le (A : SSet.{u}) hkn y]
      let a : Mod2Cochain S n := extendZero S A n y.1
      let da : Mod2Cochain S (n + 1) := Mod2CapProduct.coboundary S n a
      have hda_rel : da ∈ relCochains S A (n + 1) := by
        change cochainMap A.ι (n + 1) (Mod2CapProduct.coboundary S n a) = 0
        rw [cochainMap_coboundary, cochainMap_extendZero]; exact y.2
      have hdda : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) (n + 1) da = 0 := by
        rw [coboundary_sset_eq]; exact Mod2CapProduct.coboundary_coboundary S n a
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      let i := n - k; let m := n + k
      let c₁ : Mod2Cochain S m := cupIAt (ssetToFaceComplex S) n (n + 1) (i + 1) m a da
      let c₂ : Mod2Cochain S m :=
        extendZero S A m (cupIAt (ssetToFaceComplex (A : SSet.{u})) n n i m y.1 y.1) +
        cupIAt (ssetToFaceComplex S) n n i m a a
      have hc₁ : c₁ ∈ relCochains S A m := cupIAt_mem_relCochains_right S A n (n + 1) (i + 1) m a hda_rel
      have hc₂ : c₂ ∈ relCochains S A m := by
        change cochainMap A.ι m c₂ = 0
        rw [map_add, cochainMap_extendZero, cochainMap_cupIAt, cochainMap_extendZero]
        funext σ; exact Mod2CapProduct.zmod2_add_self _
      have hδc : Mod2CapProduct.coboundary S m (c₁ + c₂) =
          cupIAt (ssetToFaceComplex S) (n + 1) (n + 1) (i + 1) (m + 1) da da +
          Mod2CapProduct.coboundary S m
            (extendZero S A m (cupIAt (ssetToFaceComplex (A : SSet.{u})) n n i m y.1 y.1)) := by
        have hδ1 : Mod2CapProduct.coboundary S m c₁ =
            cupIAt (ssetToFaceComplex S) (n + 1) (n + 1) (i + 1) (m + 1) da da +
            cupIAt (ssetToFaceComplex S) n (n + 1) i (m + 1) a da +
            cupIAt (ssetToFaceComplex S) (n + 1) n i (m + 1) da a := by
          rw [← coboundary_sset_eq, coboundary_cupIAt_succ, hdda, cupIAt_zero_right, add_zero, coboundary_sset_eq]
        have hδaa : Mod2CapProduct.coboundary S m (cupIAt (ssetToFaceComplex S) n n i m a a) =
            cupIAt (ssetToFaceComplex S) (n + 1) n i (m + 1) da a +
            cupIAt (ssetToFaceComplex S) n (n + 1) i (m + 1) a da := by
          rw [← coboundary_sset_eq]
          cases i with
          | zero => rw [coboundary_cupIAt_zero, coboundary_sset_eq]
          | succ i' =>
            rw [coboundary_cupIAt_succ, coboundary_sset_eq]; funext σ; simp only [Pi.add_apply]
            rw [add_assoc, Mod2CapProduct.zmod2_add_self, add_zero]
        rw [map_add, map_add, hδ1, hδaa]; funext σ; exact zmod2_cancel_uv _ _ _ _
      have hcbA : coboundaryConnect S A n (cohomologyMk (A : SSet.{u}) n y) =
          relCohomologyMk S A (n + 1) ⟨da, ⟨hda_rel, Mod2CapProduct.coboundary_coboundary S n a⟩⟩ := rfl
      rw [hcbA, relSq_mk_of_le S A (by omega : k ≤ n + 1)]
      refine relCohomologyMk_eq_cast_of_coboundary S A (Nat.add_right_comm n k 1) _ _
        ⟨c₁ + c₂, Submodule.add_mem _ hc₁ hc₂⟩ ?_
      rw [hδc, map_add, cochainCast_cupIAt S (n + 1) (n + 1) (i + 1) (Nat.add_right_comm n k 1) da da, hsub]
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      rw [ssetSq_of_gt (A : SSet.{u}) (Nat.lt_succ_self n), map_zero, map_zero]
      refine Quotient.inductionOn' x fun y => ?_
      let a : Mod2Cochain S n := extendZero S A n y.1
      let da : Mod2Cochain S (n + 1) := Mod2CapProduct.coboundary S n a
      have hda_rel : da ∈ relCochains S A (n + 1) := by
        change cochainMap A.ι (n + 1) (Mod2CapProduct.coboundary S n a) = 0
        rw [cochainMap_coboundary, cochainMap_extendZero]; exact y.2
      have hdda : SimplicialOrderFaces.coboundary (ssetToFaceComplex S) (n + 1) da = 0 := by
        rw [coboundary_sset_eq]; exact Mod2CapProduct.coboundary_coboundary S n a
      let daCoc : relCocycles S A (n + 1) := ⟨da, ⟨hda_rel, Mod2CapProduct.coboundary_coboundary S n a⟩⟩
      have hcbA : coboundaryConnect S A n (cohomologyMk (A : SSet.{u}) n y) =
          relCohomologyMk S A (n + 1) daCoc := rfl
      change relSq S A (n + 1) (n + 1) (coboundaryConnect S A n (cohomologyMk (A : SSet.{u}) n y)) = 0
      rw [hcbA, relSq_mk_of_le S A (le_refl (n + 1))]
      have hmem : (⟨cupIAt (ssetToFaceComplex S) (n + 1) (n + 1) 0 ((n + 1) + (n + 1)) da da,
          cupIAt_self_mem_relCocycles S A (n + 1) 0 ((n + 1) + (n + 1)) daCoc⟩ :
          relCocycles S A ((n + 1) + (n + 1))) ∈ relCoboundaries S A ((n + 1) + (n + 1)) := by
        refine ⟨⟨cupIAt (ssetToFaceComplex S) n (n + 1) 0 (n + 1 + n) a da,
          cupIAt_mem_relCochains_right S A n (n + 1) 0 (n + 1 + n) a hda_rel⟩, Subtype.ext ?_⟩
        change Mod2CapProduct.coboundary S (n + 1 + n)
          (cupIAt (ssetToFaceComplex S) n (n + 1) 0 (n + 1 + n) a da) = _
        rw [← coboundary_sset_eq, coboundary_cupIAt_zero, hdda, cupIAt_zero_right, add_zero, coboundary_sset_eq]; rfl
      have heq : (⟨cupIAt (ssetToFaceComplex S) (n + 1) (n + 1) (n + 1 - (n + 1)) ((n + 1) + (n + 1)) da da,
            cupIAt_self_mem_relCocycles S A (n + 1) (n + 1 - (n + 1)) ((n + 1) + (n + 1)) daCoc⟩ :
          relCocycles S A ((n + 1) + (n + 1))) =
          ⟨cupIAt (ssetToFaceComplex S) (n + 1) (n + 1) 0 ((n + 1) + (n + 1)) da da,
            cupIAt_self_mem_relCocycles S A (n + 1) 0 ((n + 1) + (n + 1)) daCoc⟩ :=
        Subtype.ext (by simp only [Nat.sub_self])
      rw [heq]; exact (Submodule.Quotient.mk_eq_zero _).mpr hmem

/-! ## Concrete Non-Vacuous Sanity Check on `(Δ[2], ∂Δ[2])` -/

/-- The front edge `(0, 1)` of `Δ[2]`. -/
def stdSimplexTwoEdge01 : (Δ[2] : SSet.{0}) _⦋1⦌ := (Δ[2] : SSet.{0}).δ 2 stdSimplexTwoTop

open Classical in
/-- Indicator 1-cochain on `∂Δ[2]` supported on the edge `(0, 1)`. -/
noncomputable def boundaryTwoEdge01Cochain : Mod2Cochain (∂Δ[2] : SSet.{0}) 1 :=
  fun τ => if τ.1 = stdSimplexTwoEdge01 then 1 else 0

private lemma boundaryTwoEdge01_extendZero_coboundary :
    Mod2CapProduct.coboundary (Δ[2] : SSet.{0}) 1
      (extendZero (Δ[2] : SSet.{0}) ∂Δ[2] 1 boundaryTwoEdge01Cochain) = stdSimplexTwoTopCochain := by
  classical
  funext τ
  change ∑ i : Fin 3, (if h : (Δ[2] : SSet.{0}).δ i τ ∈ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋1⦌)
      then (if (Δ[2] : SSet.{0}).δ i τ = stdSimplexTwoEdge01 then (1 : ZMod 2) else 0) else 0) =
    if τ = stdSimplexTwoTop then 1 else 0
  have hmem1 : ∀ σ : (Δ[2] : SSet.{0}) _⦋1⦌,
      σ ∈ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) := fun σ => by
    rw [SSet.boundary_obj_eq_univ 1 2 (by omega)]; trivial
  simp only [hmem1, ↓reduceDIte]
  let f : Fin 3 →o Fin 3 := SSet.stdSimplex.asOrderHom τ
  have hedge : ∀ i : Fin 3, (Δ[2] : SSet.{0}).δ i τ = stdSimplexTwoEdge01 ↔
      (f (i.succAbove 0) = 0 ∧ f (i.succAbove 1) = 1) := fun i =>
    ⟨fun h => let hord := congrArg SSet.stdSimplex.asOrderHom h
      ⟨congrArg (fun g : Fin 2 →o Fin 3 => g 0) hord, congrArg (fun g : Fin 2 →o Fin 3 => g 1) hord⟩,
     fun ⟨h0, h1⟩ => SSet.stdSimplex.objEquiv.injective <| by
       ext x; fin_cases x <;> [exact congrArg Fin.val h0; exact congrArg Fin.val h1]⟩
  have htop : τ = stdSimplexTwoTop ↔ (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2) :=
    ⟨fun h => let hord := congrArg SSet.stdSimplex.asOrderHom h
      ⟨congrArg (fun g : Fin 3 →o Fin 3 => g 0) hord, congrArg (fun g : Fin 3 →o Fin 3 => g 1) hord,
       congrArg (fun g : Fin 3 →o Fin 3 => g 2) hord⟩,
     fun ⟨h0, h1, h2⟩ => SSet.stdSimplex.objEquiv.injective <| by
       ext x; fin_cases x <;> [exact congrArg Fin.val h0; exact congrArg Fin.val h1; exact congrArg Fin.val h2]⟩
  have hdec : ∀ (a b c : Fin 3), a ≤ b → b ≤ c →
      (∑ i : Fin 3, if (![a, b, c] (i.succAbove 0) = 0 ∧ ![a, b, c] (i.succAbove 1) = 1)
        then (1 : ZMod 2) else 0) = if (a = 0 ∧ b = 1 ∧ c = 2) then 1 else 0 := by decide
  have hv : ∀ j : Fin 3, f j = ![f 0, f 1, f 2] j := fun j => by fin_cases j <;> rfl
  calc ∑ i : Fin 3, (if (Δ[2] : SSet.{0}).δ i τ = stdSimplexTwoEdge01 then (1 : ZMod 2) else 0)
      = ∑ i : Fin 3, (if (![f 0, f 1, f 2] (i.succAbove 0) = 0 ∧ ![f 0, f 1, f 2] (i.succAbove 1) = 1)
          then (1 : ZMod 2) else 0) :=
        Finset.sum_congr rfl fun i _ => by simp only [hedge i, ← hv]
    _ = if (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2) then 1 else 0 :=
        hdec (f 0) (f 1) (f 2) (f.monotone (by decide)) (f.monotone (by decide))
    _ = if τ = stdSimplexTwoTop then 1 else 0 := by simp only [htop]

private lemma boundaryTwoEdge01_mem_cocycles :
    boundaryTwoEdge01Cochain ∈ cocycles (∂Δ[2] : SSet.{0}) 1 := by
  change Mod2CapProduct.coboundary (∂Δ[2] : SSet.{0}) 1 boundaryTwoEdge01Cochain = 0
  rw [← cochainMap_extendZero (Δ[2] : SSet.{0}) ∂Δ[2] 1 boundaryTwoEdge01Cochain,
    ← cochainMap_coboundary, boundaryTwoEdge01_extendZero_coboundary]
  funext ⟨τ, hτ⟩
  change (if τ = stdSimplexTwoTop then (1 : ZMod 2) else 0) = 0
  exact if_neg fun heq => by subst heq; exact SSet.stdSimplex.notMem_boundary 2 hτ

/-- Generator 1-cohomology class `[ω₁] ∈ H^1(∂Δ[2]; ZMod 2)` mapping under `δ^*` to `u₂`. -/
noncomputable def boundaryTwoEdge01Class : Mod2CapProduct.Cohomology (∂Δ[2] : SSet.{0}) 1 :=
  cohomologyMk (∂Δ[2] : SSet.{0}) 1 ⟨boundaryTwoEdge01Cochain, boundaryTwoEdge01_mem_cocycles⟩

/-- Concrete non-vacuous sanity check on `(Δ[2], ∂Δ[2])`:
`δ^* [ω₁] = u₂`, `⟨Sq^0 (δ^* [ω₁]), μ₂⟩ = 1`, `Sq^0 (δ^* [ω₁]) ≠ 0`, and `Sq^2 (δ^* [ω₁]) = 0`. -/
theorem stdSimplexTwo_relSq_coboundaryConnect_sanity :
    coboundaryConnect (Δ[2] : SSet.{0}) ∂Δ[2] 1 boundaryTwoEdge01Class = stdSimplexTwoTopClass ∧
      relKronecker (Δ[2] : SSet.{0}) ∂Δ[2] 2
        (relSq (Δ[2] : SSet.{0}) ∂Δ[2] 2 0
          (coboundaryConnect (Δ[2] : SSet.{0}) ∂Δ[2] 1 boundaryTwoEdge01Class))
        stdSimplexTwoFundClass = 1 ∧
      relSq (Δ[2] : SSet.{0}) ∂Δ[2] 2 0
        (coboundaryConnect (Δ[2] : SSet.{0}) ∂Δ[2] 1 boundaryTwoEdge01Class) ≠ 0 ∧
      relSq (Δ[2] : SSet.{0}) ∂Δ[2] 2 2
        (coboundaryConnect (Δ[2] : SSet.{0}) ∂Δ[2] 1 boundaryTwoEdge01Class) = 0 := by
  have hcb : coboundaryConnect (Δ[2] : SSet.{0}) ∂Δ[2] 1 boundaryTwoEdge01Class = stdSimplexTwoTopClass := by
    change relCohomologyMk (Δ[2] : SSet.{0}) ∂Δ[2] 2 _ = relCohomologyMk (Δ[2] : SSet.{0}) ∂Δ[2] 2 _
    congr 1; exact Subtype.ext boundaryTwoEdge01_extendZero_coboundary
  have hpair : relKronecker (Δ[2] : SSet.{0}) ∂Δ[2] 2
      (relSq (Δ[2] : SSet.{0}) ∂Δ[2] 2 0
        (coboundaryConnect (Δ[2] : SSet.{0}) ∂Δ[2] 1 boundaryTwoEdge01Class))
      stdSimplexTwoFundClass = 1 := by
    rw [relSq_zero, hcb]; exact stdSimplexTwo_relCap_sanity.1
  refine ⟨hcb, hpair, fun hzero => ?_, ?_⟩
  · rw [hzero, map_zero, LinearMap.zero_apply] at hpair; exact absurd hpair (by decide)
  · rw [relSq_coboundaryConnect, ssetSq_of_gt (∂Δ[2] : SSet.{0}) (by omega), map_zero, map_zero]

end SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
