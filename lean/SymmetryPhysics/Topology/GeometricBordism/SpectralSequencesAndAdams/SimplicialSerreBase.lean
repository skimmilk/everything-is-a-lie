/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.FilteredDGASpectralSequence
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SimplicialNormalizedCochains

/-!
# Simplicial Serre Filtration and Simplex-Trivial Fibrations

Base-skeleton filtration and simplex-pullback infrastructure for the multiplicative mod-2
Serre spectral sequence of a morphism `p : E ⟶ B` in `SSet.{0}`:

1. **Base-skeleton filtration (`serreDGA p`):** `baseFilt p r n` consists of normalized
   `n`-cochains on `E` vanishing on simplices whose base image factors through `⦋m⦌` with `m < r`.
   Alexander–Whitney cup product strictly preserves `baseFilt`, plugging directly into
   `FilteredDGASS.FilteredMod2DGA` together with naturality `serreDGAMorph`.
2. **Simplex-trivial fibrations (`SimplexTrivialFibration`):** concrete pullback
   `simplexPullback p b` over any simplex `b : B _⦋n⦌`, trivialization
   `simplexPullback p b ≅ Δ[n] ⊗ F` over `Δ[n]`, and automatic triviality of
   `ZMod 2`-automorphisms in dimension `≤ 1` (`unique_aut_of_finrank_le_one`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre

/-! ### 1. Base-Skeleton Filtration and `serreDGA` -/

/-- A base `n`-simplex `β : B _⦋n⦌` has dimension `< r` if it factors through `⦋m⦌` with `m < r`. -/
def BaseDegLT (B : SSet.{0}) (r n : ℕ) (β : B _⦋n⦌) : Prop :=
  ∃ (m : ℕ) (_ : m < r) (φ : ⦋n⦌ ⟶ ⦋m⦌) (τ : B _⦋m⦌), β = B.map φ.op τ

lemma BaseDegLT.mono {B : SSet.{0}} {r₁ r₂ n : ℕ} (h : r₁ ≤ r₂) {β : B _⦋n⦌}
    (hβ : BaseDegLT B r₁ n β) : BaseDegLT B r₂ n β := by
  rcases hβ with ⟨m, hm, φ, τ, rfl⟩; exact ⟨m, lt_of_lt_of_le hm h, φ, τ, rfl⟩

lemma BaseDegLT.map {B : SSet.{0}} {r m n : ℕ} (ψ : ⦋m⦌ ⟶ ⦋n⦌) {β : B _⦋n⦌}
    (hβ : BaseDegLT B r n β) : BaseDegLT B r m (B.map ψ.op β) := by
  rcases hβ with ⟨k, hk, φ, τ, rfl⟩; exact ⟨k, hk, ψ ≫ φ, τ, by rw [op_comp, B.map_comp]; rfl⟩

/-- Base-skeleton filtration `F^r N^n(E)` for `p : E ⟶ B`. -/
def baseFilt {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) : Submodule (ZMod 2) (NormCochain E n) where
  carrier := { α | ∀ σ : E _⦋n⦌, BaseDegLT B r n (p.app (op ⦋n⦌) σ) → α.1 σ = 0 }
  zero_mem' _ _ := rfl
  add_mem' hα hβ σ hσ := by simp [hα σ hσ, hβ σ hσ]
  smul_mem' _ _ hα σ hσ := by simp [hα σ hσ]

lemma baseFilt_zero {E B : SSet.{0}} (p : E ⟶ B) (n : ℕ) : baseFilt p 0 n = ⊤ :=
  eq_top_iff.mpr fun _ _ _ ⟨_, hm, _⟩ => (Nat.not_lt_zero _ hm).elim

lemma baseFilt_antitone {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) :
    baseFilt p (r + 1) n ≤ baseFilt p r n :=
  fun _ hα σ hσ => hα σ (hσ.mono (Nat.le_succ r))

lemma baseFilt_d {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) (α : NormCochain E n)
    (hα : α ∈ baseFilt p r n) : normCoboundary E n α ∈ baseFilt p r (n + 1) := fun σ hσ => by
  change ∑ i : Fin (n + 2), α.1 (E.δ i σ) = 0
  refine Finset.sum_eq_zero fun i _ => hα (E.δ i σ) ?_
  have hnat : p.app (op ⦋n⦌) (E.δ i σ) = B.δ i (p.app (op ⦋n + 1⦌) σ) :=
    ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ i).op) σ
  rw [hnat]; exact hσ.map (SimplexCategory.δ i)

private lemma baseDegLT_of_factor {E B : SSet.{0}} (p : E ⟶ B) {n k m v r : ℕ}
    (f : ⦋k⦌ ⟶ ⦋n⦌) (φ : ⦋n⦌ ⟶ ⦋m⦌) (ψ : ⦋k⦌ ⟶ ⦋v⦌) (ι : ⦋v⦌ ⟶ ⦋m⦌)
    (hv : v < r) (hfac : f ≫ φ = ψ ≫ ι) {σ : E _⦋n⦌} {τ : B _⦋m⦌}
    (hτ : p.app (op ⦋n⦌) σ = B.map φ.op τ) :
    BaseDegLT B r k (p.app (op ⦋k⦌) (E.map f.op σ)) := by
  have h1 : p.app (op ⦋k⦌) (E.map f.op σ) = B.map f.op (p.app (op ⦋n⦌) σ) :=
    ConcreteCategory.congr_hom (p.naturality f.op) σ
  refine ⟨v, hv, ψ, B.map ι.op τ, ?_⟩
  rw [h1, hτ, ← types_comp_apply (B.map φ.op) (B.map f.op), ← B.map_comp, ← op_comp, hfac, op_comp, B.map_comp]; rfl

lemma baseFilt_mul {E B : SSet.{0}} (p : E ⟶ B) (p₁ p₂ : ℕ) {n₁ n₂ : ℕ}
    (α : NormCochain E n₁) (β : NormCochain E n₂)
    (hα : α ∈ baseFilt p p₁ n₁) (hβ : β ∈ baseFilt p p₂ n₂) :
    normCup E α β ∈ baseFilt p (p₁ + p₂) (n₁ + n₂) := by
  intro σ ⟨m, hm, φ, τ, hτ⟩
  change α.1 (E.map (frontFace n₁ n₂).op σ) * β.1 (E.map (backFace n₁ n₂).op σ) = 0
  let n₁F : Fin (⦋n₁ + n₂⦌.len + 1) := ⟨n₁, by show n₁ < n₁ + n₂ + 1; omega⟩
  let v : ℕ := (φ.toOrderHom n₁F : ℕ)
  have hv : v ≤ m := Nat.le_of_lt_succ (φ.toOrderHom n₁F).2
  by_cases hvp : v < p₁
  · let ι : ⦋v⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom ⟨fun i => ⟨i.1, by show i.1 < m + 1; omega⟩, fun _ _ h => h⟩
    let ψ : ⦋n₁⦌ ⟶ ⦋v⦌ := SimplexCategory.mkHom
      ⟨fun i => ⟨(φ.toOrderHom ⟨i.1, by show i.1 < n₁ + n₂ + 1; omega⟩).1,
        Nat.lt_succ_of_le (φ.toOrderHom.monotone (by change i.1 ≤ n₁; omega))⟩, fun _ _ h => φ.toOrderHom.monotone h⟩
    rw [hα _ (baseDegLT_of_factor p (frontFace n₁ n₂) φ ψ ι hvp (by ext i; rfl) hτ), zero_mul]
  · have hmv : m - v < p₂ := by omega
    let ι : ⦋m - v⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom
      ⟨fun j => ⟨v + j.1, by show v + j.1 < m + 1; have hj : j.1 < m - v + 1 := j.2; omega⟩,
        fun _ _ h => Nat.add_le_add_left h v⟩
    let ψ : ⦋n₂⦌ ⟶ ⦋m - v⦌ := SimplexCategory.mkHom
      ⟨fun j => ⟨(φ.toOrderHom ⟨n₁ + j.1, by show n₁ + j.1 < n₁ + n₂ + 1; have hj : j.1 < n₂ + 1 := j.2; omega⟩).1 - v,
        by show _ < m - v + 1
           have h1 : (φ.toOrderHom ⟨n₁ + j.1, by show n₁ + j.1 < n₁ + n₂ + 1; have hj : j.1 < n₂ + 1 := j.2; omega⟩).1 < m + 1 :=
             (φ.toOrderHom _).2; omega⟩,
      fun _ _ h => Nat.sub_le_sub_right (φ.toOrderHom.monotone (Nat.add_le_add_left h n₁)) v⟩
    have hfac : backFace n₁ n₂ ≫ φ = ψ ≫ ι := by
      ext j; have hj : j.1 < n₂ + 1 := j.2
      have hge : v ≤ (φ.toOrderHom ⟨n₁ + j.1, by show n₁ + j.1 < n₁ + n₂ + 1; omega⟩).1 :=
        φ.toOrderHom.monotone (by change n₁ ≤ n₁ + j.1; omega)
      change (φ.toOrderHom ⟨n₁ + j.1, _⟩).1 = v + ((φ.toOrderHom ⟨n₁ + j.1, _⟩).1 - v); omega
    rw [hβ _ (baseDegLT_of_factor p (backFace n₁ n₂) φ ψ ι hmv hfac hτ), mul_zero]

lemma baseFilt_finite {E B : SSet.{0}} (p : E ⟶ B) (n : ℕ) : baseFilt p (n + 1) n = ⊥ :=
  eq_bot_iff.mpr fun _ hα => Subtype.ext <| funext fun σ =>
    hα σ ⟨n, Nat.lt_succ_self n, 𝟙 ⦋n⦌, p.app (op ⦋n⦌) σ, by rw [op_id, B.map_id]; rfl⟩

/-- The filtered mod-2 normalized cochain DGA of any simplicial morphism `p : E ⟶ B`. -/
def serreDGA {E B : SSet.{0}} (p : E ⟶ B) : FilteredMod2DGA.{0} where
  A n := NormCochain E n
  d := normCoboundary E; d_d := normCoboundary_normCoboundary E
  mul := normCup E; F := baseFilt p
  F_zero := baseFilt_zero p; F_antitone := baseFilt_antitone p
  F_d := baseFilt_d p; F_mul := baseFilt_mul p; F_finite := baseFilt_finite p
  leibniz {m n} x y := Subtype.ext <| by
    have hcast : ∀ {a b : ℕ} (h : a = b) (z : NormCochain E a),
        (degCast (A := fun k => (NormCochain E k : Type)) h z).1 = cochainCast E h z.1 := by
      intro _ _ h _; subst h; exact (cochainCast_refl E _ _).symm
    change Mod2CapProduct.coboundary E (m + n) (cochainCup E x.1 y.1) =
      (degCast (A := fun k => (NormCochain E k : Type)) (Nat.add_right_comm m 1 n) (normCup E (normCoboundary E m x) y)).1 +
        cochainCup E x.1 (Mod2CapProduct.coboundary E n y.1)
    rw [hcast, coboundary_cochainCup]; rfl

/-- Total cohomology of `serreDGA p` is canonically `Mod2CapProduct.Cohomology E n`. -/
def serreDGACohomologyEquiv {E B : SSet.{0}} (p : E ⟶ B) (n : ℕ) :
    (serreDGA p).Cohomology n ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology E n := normCohomologyEquiv E n

/-- Any commuting square `(fE, fB)` induces a filtration-preserving DGA morphism `serreDGA p₂ → serreDGA p₁`. -/
def serreDGAMorph {E₁ B₁ E₂ B₂ : SSet.{0}} {p₁ : E₁ ⟶ B₁} {p₂ : E₂ ⟶ B₂}
    (fE : E₁ ⟶ E₂) (fB : B₁ ⟶ B₂) (hcomm : fE ≫ p₂ = p₁ ≫ fB) :
    FilteredDGAMorph (serreDGA p₂) (serreDGA p₁) where
  toFun := normCochainMap fE; map_d := normCochainMap_coboundary fE; map_mul := normCochainMap_cup fE
  map_F := fun r n α hα σ ⟨m, hm, φ, τ, hτ⟩ => by
    have hsq : p₂.app (op ⦋n⦌) (fE.app (op ⦋n⦌) σ) = fB.app (op ⦋n⦌) (p₁.app (op ⦋n⦌) σ) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋n⦌)) σ
    have hnat : fB.app (op ⦋n⦌) (B₁.map φ.op τ) = B₂.map φ.op (fB.app (op ⦋m⦌) τ) :=
      ConcreteCategory.congr_hom (fB.naturality φ.op) τ
    exact hα (fE.app (op ⦋n⦌) σ) ⟨m, hm, φ, fB.app (op ⦋m⦌) τ, by rw [hsq, hτ, hnat]⟩

/-! ### 2. Simplex Pullbacks and Simplex-Trivial Fibrations -/

/-- Concrete pullback of `p : E ⟶ B` along a simplex `b : B _⦋n⦌`. -/
def simplexPullback {E B : SSet.{0}} (p : E ⟶ B) {n : ℕ} (b : B _⦋n⦌) : SSet.{0} where
  obj q := { x : (E.obj q) × (Δ[n].obj q) // p.app q x.1 = B.map (SSet.stdSimplex.objEquiv x.2).op b }
  map {q₁ q₂} f := TypeCat.ofHom fun x => ⟨(E.map f x.1.1, Δ[n].map f x.1.2), by
    have h1 : p.app q₂ (E.map f x.1.1) = B.map f (p.app q₁ x.1.1) := ConcreteCategory.congr_hom (p.naturality f) x.1.1
    have h2 : (SSet.stdSimplex.objEquiv x.1.2).op ≫ f = (SSet.stdSimplex.objEquiv (Δ[n].map f x.1.2)).op :=
      Quiver.Hom.unop_inj rfl
    rw [h1, x.2, ← types_comp_apply (B.map _) (B.map f), ← B.map_comp, h2]⟩
  map_id q := by ext ⟨⟨_, _⟩, _⟩ <;> simp
  map_comp f g := by ext ⟨⟨_, _⟩, _⟩ <;> simp

def simplexPullbackProj {E B : SSet.{0}} (p : E ⟶ B) {n : ℕ} (b : B _⦋n⦌) : simplexPullback p b ⟶ Δ[n] where
  app _ := TypeCat.ofHom fun x => x.1.2; naturality _ _ _ := rfl

def simplexPullbackMap {E B : SSet.{0}} (p : E ⟶ B) {n : ℕ} (b : B _⦋n⦌) : simplexPullback p b ⟶ E where
  app _ := TypeCat.ofHom fun x => x.1.1; naturality _ _ _ := rfl

/-- A simplicial morphism `p : E ⟶ B` is simplex-trivial with fiber `F` if every simplex
pullback `simplexPullback p b` is isomorphic over `Δ[n]` to `Δ[n] ⊗ F`. -/
structure SimplexTrivialFibration {E B : SSet.{0}} (p : E ⟶ B) (F : SSet.{0}) where
  triv : ∀ {n : ℕ} (b : B _⦋n⦌), simplexPullback p b ≅ Δ[n] ⊗ F
  triv_fst : ∀ {n : ℕ} (b : B _⦋n⦌), (triv b).hom ≫ fst Δ[n] F = simplexPullbackProj p b

/-- Over `ZMod 2`, any finite-dimensional vector space of `finrank ≤ 1` has trivial automorphism group. -/
lemma unique_aut_of_finrank_le_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (hV : Module.finrank (ZMod 2) V ≤ 1)
    (e : V ≃ₗ[ZMod 2] V) (v : V) : e v = v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases finrank_le_one_iff.mp hV with ⟨w, hw⟩
  rcases hw v with ⟨c, rfl⟩
  by_cases hw0 : w = 0
  · rw [hw0, smul_zero, map_zero]
  · rcases hw (e w) with ⟨d, hd⟩
    have hd1 : d = 1 := by
      have hd0 : d ≠ 0 := fun h => hw0 (e.injective (by rw [← hd, h, zero_smul, map_zero]))
      fin_cases d; exact absurd rfl hd0; rfl
    rw [map_smul, ← hd, hd1, one_smul]

/-! ### 3. Boundary Factoring and Face Pullback Isomorphisms -/

/-- Boundary subcomplex `p⁻¹(∂Δ[r])` inside `simplexPullback p b`. -/
def pullbackBoundary {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r⦌) :
    (simplexPullback p b).Subcomplex where
  obj q := { x | x.1.2 ∈ (SSet.boundary r).obj q }
  map f _ hx := (SSet.boundary r).map f hx

/-- Preimage of a simplex in `Δ[r+1]` avoiding vertex `j`, valued in `Δ[r]`. -/
def simplexPredMap {r n : ℕ} (s : (Δ[r + 1] : SSet.{0}) _⦋n⦌) (j : Fin (r + 2))
    (hj : ∀ k, s k ≠ j) : (Δ[r] : SSet.{0}) _⦋n⦌ :=
  SSet.stdSimplex.objEquiv.{0}.symm <| SimplexCategory.mkHom
    ⟨fun k => ⟨if (s k).1 < j.1 then (s k).1 else (s k).1 - 1, by
      have := (s k).2; have := j.2; have : (s k).1 ≠ j.1 := fun h => hj k (Fin.ext h); split_ifs <;> omega⟩,
     fun a b hab => by
      have hmon : (s a).1 ≤ (s b).1 := SSet.stdSimplex.monotone_apply s hab
      have : (s a).1 ≠ j.1 := fun h => hj a (Fin.ext h); have : (s b).1 ≠ j.1 := fun h => hj b (Fin.ext h)
      change (if (s a).1 < j.1 then (s a).1 else (s a).1 - 1) ≤ (if (s b).1 < j.1 then (s b).1 else (s b).1 - 1)
      split_ifs <;> omega⟩

lemma simplexPredMap_δ {r n : ℕ} (s : (Δ[r + 1] : SSet.{0}) _⦋n⦌) (j : Fin (r + 2)) (hj : ∀ k, s k ≠ j) :
    (SSet.stdSimplex.map (SimplexCategory.δ j)).app (op ⦋n⦌) (simplexPredMap s j hj) = s := by
  refine SSet.stdSimplex.ext _ _ fun k => Fin.ext ?_
  have hne : (s k).1 ≠ j.1 := fun h => hj k (Fin.ext h)
  let a : Fin (r + 1) := (simplexPredMap s j hj) k; change (j.succAbove a).1 = (s k).1
  by_cases hlt : (s k).1 < j.1
  · have ha : a.1 = (s k).1 := if_pos hlt
    rw [Fin.succAbove_of_castSucc_lt j a (by change a.1 < j.1; omega)]; exact ha
  · have ha : a.1 = (s k).1 - 1 := if_neg hlt
    rw [Fin.succAbove_of_le_castSucc j a (by change j.1 ≤ a.1; omega)]; change a.1 + 1 = (s k).1; omega

lemma boundary_factors_lt {r n : ℕ} {s : (Δ[r] : SSet.{0}) _⦋n⦌}
    (hs : s ∈ (SSet.boundary r).obj (op ⦋n⦌)) :
    ∃ (m : ℕ) (_ : m < r) (φ : ⦋n⦌ ⟶ ⦋m⦌) (ι : ⦋m⦌ ⟶ ⦋r⦌), φ ≫ ι = SSet.stdSimplex.objEquiv.{0} s := by
  rw [SSet.mem_boundary_iff_notMem_range] at hs; rcases hs with ⟨j, hj⟩
  cases r with
  | zero => exact (hj ⟨0, Fin.ext (by omega)⟩).elim
  | succ r' =>
    have hne : ∀ k, s k ≠ j := fun k hk => hj ⟨k, hk⟩
    refine ⟨r', Nat.lt_succ_self r', SSet.stdSimplex.objEquiv.{0} (simplexPredMap s j hne), SimplexCategory.δ j, ?_⟩
    ext k; exact congrArg Fin.val (congrArg (fun w => w k) (simplexPredMap_δ s j hne))

lemma triv_hom_fst {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) {r : ℕ}
    (b : B _⦋r⦌) (q' : SimplexCategoryᵒᵖ) (x : (simplexPullback p b).obj q') :
    ((T.triv b).hom.app q' x).1 = x.1.2 := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (T.triv_fst b) q') x; exact h

lemma triv_inv_fst {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) {r : ℕ}
    (b : B _⦋r⦌) (q' : SimplexCategoryᵒᵖ) (y : (Δ[r] ⊗ F).obj q') :
    ((T.triv b).inv.app q' y).1.2 = y.1 := by
  have h1 := triv_hom_fst T b q' ((T.triv b).inv.app q' y)
  have hid := ConcreteCategory.congr_hom (NatTrans.congr_app (T.triv b).inv_hom_id q') y
  change (T.triv b).hom.app q' ((T.triv b).inv.app q' y) = y at hid; rw [hid] at h1; exact h1.symm

/-- Face inclusion `δ_i × id : Δ[r] ⊗ F ⟶ Δ[r + 1] ⊗ F`. -/
def faceProd (r : ℕ) (i : Fin (r + 2)) (F : SSet.{0}) : Δ[r] ⊗ F ⟶ Δ[r + 1] ⊗ F where
  app q := TypeCat.ofHom fun x => ((SSet.stdSimplex.map (SimplexCategory.δ i)).app q x.1, x.2)
  naturality _ _ _ := rfl

lemma faceProd_inj (r : ℕ) (i : Fin (r + 2)) (F : SSet.{0}) (n : ℕ) :
    Function.Injective ((faceProd r i F).app (op ⦋n⦌)) := fun _ _ h =>
  Prod.ext (SSet.stdSimplex.ext _ _ fun k => Fin.succAbove_right_injective (congrArg (fun z => z.1 k) h))
    (congrArg (fun z => z.2) h)

/-- Canonical inclusion of the pullback over a face `B.δ i b` into the pullback over `b`. -/
def facePullbackIncl {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r + 1⦌) (i : Fin (r + 2)) :
    simplexPullback p (B.δ i b) ⟶ simplexPullback p b where
  app q' := TypeCat.ofHom fun w => ⟨(w.1.1, (SSet.stdSimplex.map (SimplexCategory.δ i)).app q' w.1.2), by
    rw [w.2]; change B.map (SSet.stdSimplex.objEquiv.{0} w.1.2).op (B.map (SimplexCategory.δ i).op b) = _
    rw [← types_comp_apply (B.map (SimplexCategory.δ i).op), ← B.map_comp, ← op_comp]; rfl⟩
  naturality _ _ _ := rfl

/-- Restricted trivialization `Δ[r] ⊗ F ≅ simplexPullback p (B.δ i b)` obtained from `T.triv b`. -/
def facePullbackIso {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    {r : ℕ} (b : B _⦋r + 1⦌) (i : Fin (r + 2)) : Δ[r] ⊗ F ≅ simplexPullback p (B.δ i b) where
  hom :=
    { app := fun q' => TypeCat.ofHom fun z =>
        ⟨(((T.triv b).inv.app q' ((faceProd r i F).app q' z)).1.1, z.1), by
          rw [((T.triv b).inv.app q' ((faceProd r i F).app q' z)).2, triv_inv_fst T b q' ((faceProd r i F).app q' z)]
          change B.map (SSet.stdSimplex.objEquiv.{0} z.1 ≫ SimplexCategory.δ i).op b = _; rw [op_comp, B.map_comp]; rfl⟩
      naturality := fun q₁ q₂ f => by
        ext z; refine Subtype.ext <| Prod.ext ?_ rfl
        exact congrArg (fun u => u.1.1) (ConcreteCategory.congr_hom ((T.triv b).inv.naturality f) ((faceProd r i F).app q₁ z)) }
  inv :=
    { app := fun q' => TypeCat.ofHom fun w => (w.1.2, ((T.triv b).hom.app q' ((facePullbackIncl p b i).app q' w)).2)
      naturality := fun q₁ q₂ f => by
        ext w; refine Prod.ext rfl ?_
        change ((T.triv b).hom.app q₂ ((facePullbackIncl p b i).app q₂ ((simplexPullback p (B.δ i b)).map f w))).2 =
          ((Δ[r + 1] ⊗ F).map f ((T.triv b).hom.app q₁ ((facePullbackIncl p b i).app q₁ w))).2
        exact congrArg Prod.snd (ConcreteCategory.congr_hom ((T.triv b).hom.naturality f) ((facePullbackIncl p b i).app q₁ w)) }
  hom_inv_id := by
    apply NatTrans.ext; funext q'; ext z; refine Prod.ext rfl ?_
    have hid := ConcreteCategory.congr_hom (NatTrans.congr_app (T.triv b).inv_hom_id q') ((faceProd r i F).app q' z)
    change (T.triv b).hom.app q' ((T.triv b).inv.app q' ((faceProd r i F).app q' z)) = (faceProd r i F).app q' z at hid
    have harg : (facePullbackIncl p b i).app q'
        ⟨(((T.triv b).inv.app q' ((faceProd r i F).app q' z)).1.1, z.1), by
          rw [((T.triv b).inv.app q' ((faceProd r i F).app q' z)).2, triv_inv_fst T b q' ((faceProd r i F).app q' z)]
          change B.map (SSet.stdSimplex.objEquiv.{0} z.1 ≫ SimplexCategory.δ i).op b = _; rw [op_comp, B.map_comp]; rfl⟩ =
        (T.triv b).inv.app q' ((faceProd r i F).app q' z) :=
      Subtype.ext (Prod.ext rfl (triv_inv_fst T b q' ((faceProd r i F).app q' z)).symm)
    exact (congrArg (fun u => ((T.triv b).hom.app q' u).2) harg).trans (congrArg Prod.snd hid)
  inv_hom_id := by
    apply NatTrans.ext; funext q'; ext w; refine Subtype.ext <| Prod.ext ?_ rfl
    have heq : (faceProd r i F).app q' (w.1.2, ((T.triv b).hom.app q' ((facePullbackIncl p b i).app q' w)).2) =
        (T.triv b).hom.app q' ((facePullbackIncl p b i).app q' w) :=
      Prod.ext (triv_hom_fst T b q' ((facePullbackIncl p b i).app q' w)).symm rfl
    exact (congrArg (fun u => ((T.triv b).inv.app q' u).1.1) heq).trans
      (congrArg (fun z => z.1.1) (ConcreteCategory.congr_hom (NatTrans.congr_app (T.triv b).hom_inv_id q') _))

/-- Simplicial map `ι × id : Δ[r] ⊗ F ⟶ Δ[m] ⊗ F` induced by `ι : ⦋r⦌ ⟶ ⦋m⦌`. -/
def mapProd {r m : ℕ} (ι : ⦋r⦌ ⟶ ⦋m⦌) (F : SSet.{0}) : Δ[r] ⊗ F ⟶ Δ[m] ⊗ F where
  app q := TypeCat.ofHom fun x => ((SSet.stdSimplex.map ι).app q x.1, x.2)
  naturality _ _ _ := rfl

/-- Canonical inclusion `simplexPullback p (B.map ι.op b) ⟶ simplexPullback p b`. -/
def mapPullbackIncl {E B : SSet.{0}} (p : E ⟶ B) {r m : ℕ} (b : B _⦋m⦌) (ι : ⦋r⦌ ⟶ ⦋m⦌) :
    simplexPullback p (B.map ι.op b) ⟶ simplexPullback p b where
  app q' := TypeCat.ofHom fun w => ⟨(w.1.1, (SSet.stdSimplex.map ι).app q' w.1.2), by
    rw [w.2]; change B.map (SSet.stdSimplex.objEquiv.{0} w.1.2).op (B.map ι.op b) = _
    rw [← types_comp_apply (B.map ι.op), ← B.map_comp, ← op_comp]; rfl⟩
  naturality _ _ _ := rfl

/-- Restricted trivialization `Δ[r] ⊗ F ≅ simplexPullback p (B.map ι.op b)` obtained from `T.triv b`. -/
def mapPullbackIso {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    {r m : ℕ} (b : B _⦋m⦌) (ι : ⦋r⦌ ⟶ ⦋m⦌) : Δ[r] ⊗ F ≅ simplexPullback p (B.map ι.op b) where
  hom :=
    { app := fun q' => TypeCat.ofHom fun z => ⟨(((T.triv b).inv.app q' ((mapProd ι F).app q' z)).1.1, z.1), by
        rw [((T.triv b).inv.app q' ((mapProd ι F).app q' z)).2, triv_inv_fst T b q' ((mapProd ι F).app q' z)]
        change B.map (SSet.stdSimplex.objEquiv.{0} z.1 ≫ ι).op b = _; rw [op_comp, B.map_comp]; rfl⟩
      naturality := fun q₁ q₂ f => by
        ext z; exact Subtype.ext <| Prod.ext (congrArg (fun u => u.1.1) (ConcreteCategory.congr_hom ((T.triv b).inv.naturality f) ((mapProd ι F).app q₁ z))) rfl }
  inv :=
    { app := fun q' => TypeCat.ofHom fun w => (w.1.2, ((T.triv b).hom.app q' ((mapPullbackIncl p b ι).app q' w)).2)
      naturality := fun q₁ q₂ f => by
        ext w; refine Prod.ext rfl ?_
        change ((T.triv b).hom.app q₂ ((mapPullbackIncl p b ι).app q₂ ((simplexPullback p (B.map ι.op b)).map f w))).2 =
          ((Δ[m] ⊗ F).map f ((T.triv b).hom.app q₁ ((mapPullbackIncl p b ι).app q₁ w))).2
        exact congrArg Prod.snd (ConcreteCategory.congr_hom ((T.triv b).hom.naturality f) ((mapPullbackIncl p b ι).app q₁ w)) }
  hom_inv_id := by
    apply NatTrans.ext; funext q'; ext z; refine Prod.ext rfl ?_
    have hid := ConcreteCategory.congr_hom (NatTrans.congr_app (T.triv b).inv_hom_id q') ((mapProd ι F).app q' z)
    change (T.triv b).hom.app q' ((T.triv b).inv.app q' ((mapProd ι F).app q' z)) = (mapProd ι F).app q' z at hid
    have harg : (mapPullbackIncl p b ι).app q' ⟨(((T.triv b).inv.app q' ((mapProd ι F).app q' z)).1.1, z.1), by
        rw [((T.triv b).inv.app q' ((mapProd ι F).app q' z)).2, triv_inv_fst T b q' ((mapProd ι F).app q' z)]
        change B.map (SSet.stdSimplex.objEquiv.{0} z.1 ≫ ι).op b = _; rw [op_comp, B.map_comp]; rfl⟩ =
      (T.triv b).inv.app q' ((mapProd ι F).app q' z) := Subtype.ext (Prod.ext rfl (triv_inv_fst T b q' ((mapProd ι F).app q' z)).symm)
    exact (congrArg (fun u => ((T.triv b).hom.app q' u).2) harg).trans (congrArg Prod.snd hid)
  inv_hom_id := by
    apply NatTrans.ext; funext q'; ext w; refine Subtype.ext <| Prod.ext ?_ rfl
    have heq : (mapProd ι F).app q' (w.1.2, ((T.triv b).hom.app q' ((mapPullbackIncl p b ι).app q' w)).2) =
        (T.triv b).hom.app q' ((mapPullbackIncl p b ι).app q' w) := Prod.ext (triv_hom_fst T b q' ((mapPullbackIncl p b ι).app q' w)).symm rfl
    exact (congrArg (fun u => ((T.triv b).inv.app q' u).1.1) heq).trans
      (congrArg (fun z => z.1.1) (ConcreteCategory.congr_hom (NatTrans.congr_app (T.triv b).hom_inv_id q') _))

/-! ### 4. Normalized Cohomology Cup Product and Cochain-Cast Helpers -/

/-- Cup product on normalized cohomology induced by `Mod2CapProduct.cup` via `normCohomologyEquiv`. -/
def normCohomologyCup (S : SSet.{0}) {p q : ℕ} :
    NormCohomology S p →ₗ[ZMod 2] NormCohomology S q →ₗ[ZMod 2] NormCohomology S (p + q) where
  toFun x :=
    { toFun := fun y => (normCohomologyEquiv S (p + q)).symm (cup S (normCohomologyEquiv S p x) (normCohomologyEquiv S q y))
      map_add' := fun _ _ => by simp [map_add]
      map_smul' := fun _ _ => by simp [map_smul] }
  map_add' _ _ := LinearMap.ext fun _ => by simp [map_add]
  map_smul' _ _ := LinearMap.ext fun _ => by simp [map_smul]

lemma normCohomologyCup_mk (S : SSet.{0}) {p q : ℕ} (c₁ : normCocycles S p) (c₂ : normCocycles S q) :
    normCohomologyCup S (normCohomologyMk S p c₁) (normCohomologyMk S q c₂) =
      normCohomologyMk S (p + q) ⟨normCup S c₁.1 c₂.1, Subtype.ext <| by
        change Mod2CapProduct.coboundary S (p + q) (cochainCup S c₁.1.1 c₂.1.1) = 0
        rw [coboundary_cochainCup, show Mod2CapProduct.coboundary S p c₁.1.1 = 0 from congrArg Subtype.val c₁.2,
          show Mod2CapProduct.coboundary S q c₂.1.1 = 0 from congrArg Subtype.val c₂.2]; funext σ; simp⟩ := by
  change (normCohomologyEquiv S (p + q)).symm (cup S (normCohomologyEquiv S p (normCohomologyMk S p c₁))
    (normCohomologyEquiv S q (normCohomologyMk S q c₂))) = _
  rw [normCohomologyEquiv_cup]; exact (normCohomologyEquiv S (p + q)).symm_apply_apply _

lemma cochainCast_mem_norm (S : SSet.{0}) {m n : ℕ} (h : m = n) {α : Mod2Cochain S m}
    (hα : α ∈ NormCochain S m) : cochainCast S h α ∈ NormCochain S n := by subst h; rwa [cochainCast_refl]

lemma cochainCast_coboundary (S : SSet.{0}) {m n : ℕ} (h : m = n) (α : Mod2Cochain S m) :
    Mod2CapProduct.coboundary S n (cochainCast S h α) =
      cochainCast S (congrArg Nat.succ h) (Mod2CapProduct.coboundary S m α) := by subst h; simp only [cochainCast_refl]

lemma cochainCast_cup (S : SSet.{0}) {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (α : Mod2Cochain S p₁) (β : Mod2Cochain S q₁) :
    cochainCup S (cochainCast S hp α) (cochainCast S hq β) =
      cochainCast S (congrArg₂ (· + ·) hp hq) (cochainCup S α β) := by subst hp; subst hq; simp only [cochainCast_refl]

lemma cochainCast_cochainMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {m n : ℕ} (h : m = n) (α : Mod2Cochain S₂ m) :
    Mod2CapProduct.cochainMap f n (cochainCast S₂ h α) = cochainCast S₁ h (Mod2CapProduct.cochainMap f m α) := by
  subst h; simp only [cochainCast_refl]

lemma cochainCup_zero_l (S : SSet.{0}) {p q : ℕ} (β : Mod2Cochain S q) : cochainCup S (0 : Mod2Cochain S p) β = 0 := by
  funext σ; simp

lemma cochainCup_zero_r (S : SSet.{0}) {p q : ℕ} (α : Mod2Cochain S p) : cochainCup S α (0 : Mod2Cochain S q) = 0 := by
  funext σ; simp [cochainCup_apply]

lemma cochainCup4_reassoc (S : SSet.{0}) {a b c d N : ℕ} (h1 : (a + b) + (c + d) = N) (h2 : (a + (b + c)) + d = N)
    (α : Mod2Cochain S a) (β : Mod2Cochain S b) (γ : Mod2Cochain S c) (δ : Mod2Cochain S d) :
    cochainCast S h1 (cochainCup S (cochainCup S α β) (cochainCup S γ δ)) =
      cochainCast S h2 (cochainCup S (cochainCup S α (cochainCup S β γ)) δ) := by
  funext σ
  simp only [cochainCast_apply, cochainCup_apply, ← types_comp_apply (S.map _) (S.map _), ← S.map_comp, ← op_comp, mul_assoc]
  have hf1 : frontFace a b ≫ frontFace (a + b) (c + d) ≫ simplexCast h1 =
      frontFace a (b + c) ≫ frontFace (a + (b + c)) d ≫ simplexCast h2 := by ext k; rfl
  have hf2 : backFace a b ≫ frontFace (a + b) (c + d) ≫ simplexCast h1 =
      frontFace b c ≫ backFace a (b + c) ≫ frontFace (a + (b + c)) d ≫ simplexCast h2 := by ext k; rfl
  have hf3 : frontFace c d ≫ backFace (a + b) (c + d) ≫ simplexCast h1 =
      backFace b c ≫ backFace a (b + c) ≫ frontFace (a + (b + c)) d ≫ simplexCast h2 := by
    ext k; change a + b + k.1 = a + (b + k.1); omega
  have hf4 : backFace c d ≫ backFace (a + b) (c + d) ≫ simplexCast h1 =
      backFace (a + (b + c)) d ≫ simplexCast h2 := by
    ext k; change a + b + (c + k.1) = a + (b + c) + k.1; omega
  rw [hf1, hf2, hf3, hf4]

/-! ### 5. Unit Classes, Fiber Inclusions, and Fibration Morphisms -/

lemma mem_nonDegenerate_zero (B : SSet.{0}) (b : B _⦋0⦌) : b ∈ B.nonDegenerate 0 := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate]; rintro ⟨k, hk, _⟩; exact Nat.not_lt_zero k hk

lemma pageCast_diff_eq {C : FilteredMod2DGA.{0}} {r p₁ p₂ n₁ n₂ : ℕ}
    (hp : p₁ = p₂) (hn : n₁ = n₂) (x : C.Page r p₁ n₁) :
    C.diff r p₂ n₂ (C.pageCast r hp hn x) =
      C.pageCast r (congrArg (· + r) hp) (congrArg (· + 1) hn) (C.diff r p₁ n₁ x) := by subst hp; subst hn; rfl

lemma pageCast_trans_eq {C : FilteredMod2DGA.{0}} {r p₁ p₂ p₃ n₁ n₂ n₃ : ℕ}
    (hp₁ : p₁ = p₂) (hp₂ : p₂ = p₃) (hn₁ : n₁ = n₂) (hn₂ : n₂ = n₃) (x : C.Page r p₁ n₁) :
    C.pageCast r hp₂ hn₂ (C.pageCast r hp₁ hn₁ x) = C.pageCast r (hp₁.trans hp₂) (hn₁.trans hn₂) x := by
  subst hp₁; subst hp₂; subst hn₁; subst hn₂; rfl

lemma pageMul_pageCast_left {C : FilteredMod2DGA.{0}} {r p₁ p₁' n₁ n₁' p₂ n₂ : ℕ}
    (hp : p₁ = p₁') (hn : n₁ = n₁') (x : C.Page r p₁ n₁) (y : C.Page r p₂ n₂) :
    C.pageMul r (C.pageCast r hp hn x) y =
      C.pageCast r (congrArg (· + p₂) hp) (congrArg (· + n₂) hn) (C.pageMul r x y) := by subst hp; subst hn; rfl

lemma pageMul_pageCast_right {C : FilteredMod2DGA.{0}} {r p₁ n₁ p₂ p₂' n₂ n₂' : ℕ}
    (hp : p₂ = p₂') (hn : n₂ = n₂') (x : C.Page r p₁ n₁) (y : C.Page r p₂ n₂) :
    C.pageMul r x (C.pageCast r hp hn y) =
      C.pageCast r (congrArg (p₁ + ·) hp) (congrArg (n₁ + ·) hn) (C.pageMul r x y) := by subst hp; subst hn; rfl

/-- Constant `1` normalized `0`-cochain on a simplicial set `S`. -/
def normCochainOne (S : SSet.{0}) : NormCochain S 0 :=
  ⟨fun _ => 1, fun σ hdeg => absurd (mem_nonDegenerate_zero S σ) (by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not])⟩

/-- Unit class `1 ∈ NormCohomology S 0`. -/
def normUnitClass (S : SSet.{0}) : NormCohomology S 0 :=
  normCohomologyMk S 0 ⟨normCochainOne S, Subtype.ext <| funext fun σ => by
    change Mod2CapProduct.coboundary S 0 (fun _ => 1) σ = 0
    rw [Mod2CapProduct.coboundary_apply, Fin.sum_univ_two]; exact Mod2CapProduct.zmod2_add_self 1⟩

/-- Unit class `1 ∈ Mod2CapProduct.Cohomology S 0`. -/
def cohomologyOne (S : SSet.{0}) : Mod2CapProduct.Cohomology S 0 := normCohomologyEquiv S 0 (normUnitClass S)

/-- Canonical isomorphism `Δ[0] ⊗ F ≅ F`. -/
def prodZeroIso (F : SSet.{0}) : Δ[0] ⊗ F ≅ F where
  hom := snd Δ[0] F
  inv :=
    { app := fun q => TypeCat.ofHom fun f => (SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const q.unop ⦋0⦌ 0), f)
      naturality := fun _ _ _ => by ext f; exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)) rfl }
  hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ (by ext) rfl
  inv_hom_id := rfl

/-- Inclusion of the fiber `F ⟶ E` over a `0`-simplex `b₀ : B _⦋0⦌`. -/
def fiberIncl {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (b₀ : B _⦋0⦌) : F ⟶ E :=
  (prodZeroIso F).inv ≫ (T.triv b₀).inv ≫ simplexPullbackMap p b₀

/-- Evaluation of `H^0(B; 𝔽₂)` at a basepoint `b₀ : B _⦋0⦌`. -/
def evalAtBasepoint {B : SSet.{0}} (b₀ : B _⦋0⦌) : Mod2CapProduct.Cohomology B 0 →ₗ[ZMod 2] ZMod 2 :=
  Submodule.liftQ (Mod2CapProduct.coboundaries B 0)
    { toFun := fun α => α.1 b₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (by intro α hα; rw [Mod2CapProduct.coboundaries, Submodule.mem_bot] at hα; rw [hα]; rfl)

/-- Pullback of a normalized `n`-cocycle on `B` lies in `(serreDGA p).Z r n n` for every `r`. -/
lemma pullback_mem_Z {E B : SSet.{0}} {p : E ⟶ B} {r n : ℕ} (α : normCocycles B n) :
    normCochainMap p n α.1 ∈ (serreDGA p).Z r n n := by
  refine ⟨fun σ ⟨k, hk, φ, τ, hτ⟩ => ?_, ?_⟩
  · change α.1.1 (p.app (op ⦋n⦌) σ) = 0; rw [hτ]; exact α.1.2 _ ⟨k, hk, φ, τ, rfl⟩
  · change normCoboundary E n (normCochainMap p n α.1) ∈ (serreDGA p).F (n + r) (n + 1)
    rw [← normCochainMap_coboundary, show normCoboundary B n α.1 = 0 from α.2, map_zero]; exact ((serreDGA p).F _ _).zero_mem

/-- Canonical base-line map `H^n(B; 𝔽₂) →ₗ (serreDGA p).Page r n n` for `r ≥ 2`. -/
def baseClassEr {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) (hr : 2 ≤ r) :
    Mod2CapProduct.Cohomology B n →ₗ[ZMod 2] (serreDGA p).Page r n n :=
  (Submodule.liftQ (normCoboundaries B n)
    { toFun := fun α => (serreDGA p).pageMk r n n ⟨normCochainMap p n α.1, pullback_mem_Z α⟩
      map_add' := fun _ _ => by rw [← map_add]; rfl
      map_smul' := fun c _ => by change _ = c • _; rw [← map_smul]; rfl }
    (fun α hα => by
      change (serreDGA p).pageMk r n n _ = 0; rw [FilteredMod2DGA.pageMk_eq_zero_iff]
      cases r with
      | zero => omega
      | succ r' =>
        cases n with
        | zero =>
          rw [normCoboundaries, Submodule.mem_bot] at hα
          change normCochainMap p 0 α.1 ∈ _; rw [hα, ZeroMemClass.coe_zero, map_zero]; exact ((serreDGA p).denom _ _ _).zero_mem
        | succ m =>
          rcases hα with ⟨β, hβ⟩
          refine Submodule.mem_sup_right ⟨(pullback_mem_Z (r := r' + 1) α).1, normCochainMap p m β, ?_, ?_⟩
          · refine fun σ ⟨k, hk, φ, τ, hτ⟩ => ?_
            have hklt : k < m := by omega
            change β.1 (p.app (op ⦋m⦌) σ) = 0; rw [hτ]; exact β.2 _ ⟨k, hklt, φ, τ, rfl⟩
          · change normCoboundary E m (normCochainMap p m β) = normCochainMap p (m + 1) α.1
            rw [← normCochainMap_coboundary]; exact congrArg (normCochainMap p (m + 1)) (congrArg Subtype.val hβ))) |>.comp (normCohomologyEquiv B n).symm.toLinearMap

/-- A morphism of simplex-trivial fibrations `(p₁ : E₁ ⟶ B₁) ⟶ (p₂ : E₂ ⟶ B₂)`. -/
structure SimplexTrivialFibrationMorph {E₁ B₁ F₁ E₂ B₂ F₂ : SSet.{0}} {p₁ : E₁ ⟶ B₁} {p₂ : E₂ ⟶ B₂}
    (T₁ : SimplexTrivialFibration p₁ F₁) (T₂ : SimplexTrivialFibration p₂ F₂) where
  fE : E₁ ⟶ E₂
  fB : B₁ ⟶ B₂
  hcomm : fE ≫ p₂ = p₁ ≫ fB

namespace SimplexTrivialFibrationMorph

variable {E₁ B₁ F₁ E₂ B₂ F₂ : SSet.{0}} {p₁ : E₁ ⟶ B₁} {p₂ : E₂ ⟶ B₂}
  {T₁ : SimplexTrivialFibration p₁ F₁} {T₂ : SimplexTrivialFibration p₂ F₂}

/-- Induced filtered DGA morphism `(serreDGA p₂) ⟶ (serreDGA p₁)` (contravariant in cohomology). -/
def toDGAMorph (M : SimplexTrivialFibrationMorph T₁ T₂) : FilteredDGAMorph (serreDGA p₂) (serreDGA p₁) :=
  serreDGAMorph M.fE M.fB M.hcomm

/-- Induced morphism on fibers `F₁ ⟶ F₂` over a basepoint `b₀ : B₁ _⦋0⦌`. -/
def fiberMap (M : SimplexTrivialFibrationMorph T₁ T₂) (b₀ : B₁ _⦋0⦌) : F₁ ⟶ F₂ :=
  let lift0 : simplexPullback p₁ b₀ ⟶ simplexPullback p₂ (M.fB.app (op ⦋0⦌) b₀) :=
    { app := fun q => TypeCat.ofHom fun x => ⟨(M.fE.app q x.1.1, x.1.2), by
        have hc : p₂.app q (M.fE.app q x.1.1) = M.fB.app q (p₁.app q x.1.1) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app M.hcomm q) x.1.1
        have hn : M.fB.app q (B₁.map (SSet.stdSimplex.objEquiv.{0} x.1.2).op b₀) =
            B₂.map (SSet.stdSimplex.objEquiv.{0} x.1.2).op (M.fB.app (op ⦋0⦌) b₀) :=
          ConcreteCategory.congr_hom (M.fB.naturality (SSet.stdSimplex.objEquiv.{0} x.1.2).op) b₀
        exact hc.trans ((congrArg (M.fB.app q) x.2).trans hn)⟩
      naturality := fun _ _ f => by
        ext x; apply Subtype.ext; apply Prod.ext
        · exact ConcreteCategory.congr_hom (M.fE.naturality f) x.1.1
        · rfl }
  (prodZeroIso F₁).inv ≫ (T₁.triv b₀).inv ≫ lift0 ≫ (T₂.triv (M.fB.app (op ⦋0⦌) b₀)).hom ≫ snd Δ[0] F₂

lemma fiberMap_comp_fiberIncl (M : SimplexTrivialFibrationMorph T₁ T₂) (b₀ : B₁ _⦋0⦌) :
    M.fiberMap b₀ ≫ fiberIncl T₂ (M.fB.app (op ⦋0⦌) b₀) = fiberIncl T₁ b₀ ≫ M.fE := by
  ext q f; let b₂ := M.fB.app (op ⦋0⦌) b₀
  let y := (T₁.triv b₀).inv.app q ((prodZeroIso F₁).inv.app q f)
  let z : (simplexPullback p₂ b₂).obj q := ⟨(M.fE.app q y.1.1, y.1.2), by
    have hc : p₂.app q (M.fE.app q y.1.1) = M.fB.app q (p₁.app q y.1.1) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app M.hcomm q) y.1.1
    have hn : M.fB.app q (B₁.map (SSet.stdSimplex.objEquiv.{0} y.1.2).op b₀) =
        B₂.map (SSet.stdSimplex.objEquiv.{0} y.1.2).op b₂ :=
      ConcreteCategory.congr_hom (M.fB.naturality (SSet.stdSimplex.objEquiv.{0} y.1.2).op) b₀
    exact hc.trans ((congrArg (M.fB.app q) y.2).trans hn)⟩
  have h1 : (prodZeroIso F₂).inv.app q ((T₂.triv b₂).hom.app q z).2 = (T₂.triv b₂).hom.app q z :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)) rfl
  change (((T₂.triv b₂).inv.app q ((prodZeroIso F₂).inv.app q ((T₂.triv b₂).hom.app q z).2))).1.1 = M.fE.app q y.1.1
  rw [h1]; exact congrArg (fun u => u.1.1) (ConcreteCategory.congr_hom (NatTrans.congr_app (T₂.triv b₂).hom_inv_id q) z)

lemma mapPage_baseClassEr (M : SimplexTrivialFibrationMorph T₁ T₂) (r n : ℕ) (hr : 2 ≤ r)
    (x : Mod2CapProduct.Cohomology B₂ n) :
    M.toDGAMorph.mapPage r n n (baseClassEr p₂ r n hr x) =
      baseClassEr p₁ r n hr (Mod2CapProduct.cohomologyMap M.fB n x) := by
  obtain ⟨y, rfl⟩ := (normCohomologyEquiv B₂ n).surjective x
  refine Quotient.inductionOn' y fun α => ?_
  change M.toDGAMorph.mapPage r n n (baseClassEr p₂ r n hr (normCohomologyEquiv B₂ n (normCohomologyMk B₂ n α))) =
    baseClassEr p₁ r n hr (Mod2CapProduct.cohomologyMap M.fB n (normCohomologyEquiv B₂ n (normCohomologyMk B₂ n α)))
  rw [normCohomologyEquiv_map]; simp only [baseClassEr, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  change M.toDGAMorph.mapPage r n n ((serreDGA p₂).pageMk r n n _) = (serreDGA p₁).pageMk r n n _
  rw [FilteredDGAMorph.mapPage_mk]; congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
  change α.1.1 ((M.fE ≫ p₂).app (op ⦋n⦌) σ) = α.1.1 ((p₁ ≫ M.fB).app (op ⦋n⦌) σ); rw [M.hcomm]

end SimplexTrivialFibrationMorph

/-- Product projection `fst B F : B ⊗ F ⟶ B` is canonically a `SimplexTrivialFibration`. -/
def prodTrivialFibration (B F : SSet.{0}) : SimplexTrivialFibration (fst B F) F where
  triv {n} b :=
    { hom := { app := fun _ => TypeCat.ofHom fun x => (x.1.2, x.1.1.2), naturality := fun _ _ _ => rfl }
      inv := { app := fun _ => TypeCat.ofHom fun y => ⟨((B.map (SSet.stdSimplex.objEquiv.{0} y.1).op b, y.2), y.1), rfl⟩
               naturality := fun _ _ f => by
                 ext y; apply Subtype.ext; apply Prod.ext
                 · exact Prod.ext (by
                     change B.map (SSet.stdSimplex.objEquiv.{0} (Δ[n].map f y.1)).op b =
                       B.map f (B.map (SSet.stdSimplex.objEquiv.{0} y.1).op b)
                     rw [← B.map_comp_apply]; exact congrArg (fun g => B.map g b) (by apply Quiver.Hom.unop_inj; ext k; rfl)) rfl
                 · rfl }
      hom_inv_id := by ext _ x; apply Subtype.ext; exact Prod.ext (Prod.ext x.2.symm rfl) rfl
      inv_hom_id := rfl }
  triv_fst _ := rfl

end SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
