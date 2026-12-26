/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.Algebra.Module.Pi
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalCohomology
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalFilteredDGA
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SimplicialSerreBase

/-!
# Normalized Rational Simplicial Cochains and Rational Serre `E_0`/`E_1` Decomposition

Constructs normalized rational simplicial cochains and the `E_0`/`E_1` pages of the rational
simplicial Serre spectral sequence for any morphism `p : E ⟶ B` in `SSet.{0}`:

1. **Normalized rational cochain DGA:** `RatNormCochain`, `ratNormCoboundary`, `ratNormCup`,
   `ratNormCochainMap`, and `RatNormCohomology`.
2. **Dold–Kan retraction and quasi-isomorphism:** `ratNormRetract` via `PInfty` on `ModuleCat.of ℚ ℚ`
   and `ratNormCohomologyEquiv : RatNormCohomology S n ≃ₗ[ℚ] RatCohomology S n`.
3. **Relative normalized rational cohomology:** `RatNormRelCochain`, `RatNormRelCohomology`,
   `ratNormRelCohomologyMap`.
4. **Rational Serre DGA and `E_0`/`E_1` decompositions:** `ratBaseFilt`, `ratSerreDGA`,
   `ratE0Equiv`, and `ratE1PullbackEquiv`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology.DoldKan
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.RationalTopology
open SymmetryPhysics.Topology.GeometricBordism.RationalFilteredDGA
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.RationalSerre

/-! ### 1. Normalized Rational Simplicial Cochains -/

/-- Rational normalized `n`-cochains on `S : SSet.{0}`: cochains vanishing on `S.degenerate n`. -/
def RatNormCochain (S : SSet.{0}) (n : ℕ) : Submodule ℚ (RatCochain S n) where
  carrier := { α | ∀ σ ∈ S.degenerate n, α σ = 0 }
  zero_mem' _ _ := rfl
  add_mem' hα hβ σ hσ := by simp [hα σ hσ, hβ σ hσ]
  smul_mem' _ _ hα σ hσ := by simp [hα σ hσ]

lemma ratNormCochain_apply_σ {S : SSet.{0}} {n : ℕ} {α : RatCochain S (n + 1)}
    (hα : α ∈ RatNormCochain S (n + 1)) (k : Fin (n + 1)) (τ : S _⦋n⦌) : α (S.σ k τ) = 0 :=
  hα (S.σ k τ) (S.σ_mem_degenerate k τ)

lemma ratCoboundary_mem_norm (S : SSet.{0}) (n : ℕ) {α : RatCochain S n}
    (hα : α ∈ RatNormCochain S n) : ratCoboundary S n α ∈ RatNormCochain S (n + 1) := by
  intro σ hσ; rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hσ; rcases hσ with ⟨k, τ, rfl⟩
  change ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val * α (S.δ i (S.σ k τ)) = 0
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
  have h1 : S.δ k.castSucc (S.σ k τ) = τ := ConcreteCategory.congr_hom (S.δ_comp_σ_self (i := k)) τ
  have h2 : S.δ k.succ (S.σ k τ) = τ := ConcreteCategory.congr_hom (S.δ_comp_σ_succ (i := k)) τ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k.succ⟩), h1, h2]
  have hrest : ∑ i ∈ (Finset.univ.erase k.castSucc).erase k.succ, (-1 : ℚ) ^ i.val * α (S.δ i (S.σ k τ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    cases n with
    | zero => fin_cases k; fin_cases i; exact (hi.2 rfl).elim; exact (hi.1 rfl).elim
    | succ m =>
      by_cases hlt : i.1 < k.1
      · let i' : Fin (m + 2) := ⟨i.1, by omega⟩; let k' : Fin (m + 1) := ⟨k.1 - 1, by omega⟩
        have heq : S.δ i (S.σ k τ) = S.σ k' (S.δ i' τ) := by
          rw [show i = i'.castSucc from Fin.ext rfl, show k = k'.succ from Fin.ext (by change k.1 = k.1 - 1 + 1; omega)]
          exact ConcreteCategory.congr_hom (S.δ_comp_σ_of_le (i := i') (j := k') (by change i.1 ≤ k.1 - 1; omega)) τ
        rw [heq, ratNormCochain_apply_σ hα k' (S.δ i' τ), mul_zero]
      · have hgt : k.1 + 1 < i.1 := by
          have h1 : i.1 ≠ k.1 := fun h => hi.2 (Fin.ext h)
          have h2 : i.1 ≠ k.1 + 1 := fun h => hi.1 (Fin.ext h); omega
        let i' : Fin (m + 2) := ⟨i.1 - 1, by omega⟩; let k' : Fin (m + 1) := ⟨k.1, by omega⟩
        have heq : S.δ i (S.σ k τ) = S.σ k' (S.δ i' τ) := by
          rw [show i = i'.succ from Fin.ext (by change i.1 = i.1 - 1 + 1; omega), show k = k'.castSucc from Fin.ext rfl]
          exact ConcreteCategory.congr_hom (S.δ_comp_σ_of_gt (i := i') (j := k') (by change k.1 < i.1 - 1; omega)) τ
        rw [heq, ratNormCochain_apply_σ hα k' (S.δ i' τ), mul_zero]
  rw [hrest, add_zero, Fin.val_castSucc, Fin.val_succ, pow_succ]; ring

private lemma simplex_front_or_back_lt {p q m p₁ p₂ : ℕ} (hm : m < p₁ + p₂) (φ : ⦋p + q⦌ ⟶ ⦋m⦌) :
    (∃ (v : ℕ) (_ : v < p₁) (ψ : ⦋p⦌ ⟶ ⦋v⦌) (ι : ⦋v⦌ ⟶ ⦋m⦌), frontFace p q ≫ φ = ψ ≫ ι) ∨
    (∃ (w : ℕ) (_ : w < p₂) (ψ : ⦋q⦌ ⟶ ⦋w⦌) (ι : ⦋w⦌ ⟶ ⦋m⦌), backFace p q ≫ φ = ψ ≫ ι) := by
  let pFin : Fin (⦋p + q⦌.len + 1) := ⟨p, by show p < p + q + 1; omega⟩
  let v : ℕ := (φ.toOrderHom pFin : ℕ)
  have hv : v ≤ m := Nat.le_of_lt_succ (φ.toOrderHom pFin).2
  by_cases hvp : v < p₁
  · left; exact ⟨v, hvp, SimplexCategory.mkHom ⟨fun i => ⟨(φ.toOrderHom ⟨i.1, by show i.1 < p + q + 1; omega⟩).1,
        Nat.lt_succ_of_le (φ.toOrderHom.monotone (by change i.1 ≤ p; omega))⟩, fun _ _ h => φ.toOrderHom.monotone h⟩,
      SimplexCategory.mkHom ⟨fun i => ⟨i.1, by show i.1 < m + 1; omega⟩, fun _ _ h => h⟩, by ext i; rfl⟩
  · right; refine ⟨m - v, by omega, SimplexCategory.mkHom ⟨fun j => ⟨(φ.toOrderHom ⟨p + j.1, by show p + j.1 < p + q + 1; have hj : j.1 < q + 1 := j.2; omega⟩).1 - v,
        by show _ < m - v + 1; have h1 : (φ.toOrderHom ⟨p + j.1, by show p + j.1 < p + q + 1; have hj : j.1 < q + 1 := j.2; omega⟩).1 < m + 1 := (φ.toOrderHom _).2; omega⟩,
        fun _ _ h => Nat.sub_le_sub_right (φ.toOrderHom.monotone (Nat.add_le_add_left h p)) v⟩,
      SimplexCategory.mkHom ⟨fun j => ⟨v + j.1, by show v + j.1 < m + 1; have hj : j.1 < m - v + 1 := j.2; omega⟩, fun _ _ h => Nat.add_le_add_left h v⟩, ?_⟩
    ext j; have hj : j.1 < q + 1 := j.2
    have hge : v ≤ (φ.toOrderHom ⟨p + j.1, by show p + j.1 < p + q + 1; omega⟩).1 := φ.toOrderHom.monotone (by change p ≤ p + j.1; omega)
    change (φ.toOrderHom ⟨p + j.1, _⟩).1 = v + ((φ.toOrderHom ⟨p + j.1, _⟩).1 - v); omega

lemma ratCochainCup_mem_norm (S : SSet.{0}) {p q : ℕ} {α : RatCochain S p} {β : RatCochain S q}
    (hα : α ∈ RatNormCochain S p) (hβ : β ∈ RatNormCochain S q) : ratCochainCup S α β ∈ RatNormCochain S (p + q) := by
  intro σ hσ; rw [SSet.mem_degenerate_iff] at hσ; rcases hσ with ⟨m, hm, φ, _, τ, rfl⟩
  change α (S.map (frontFace p q).op (S.map φ.op τ)) * β (S.map (backFace p q).op (S.map φ.op τ)) = 0
  have hcomp : ∀ {k : ℕ} (ψ : ⦋k⦌ ⟶ ⦋p + q⦌), S.map ψ.op (S.map φ.op τ) = S.map (ψ ≫ φ).op τ := fun ψ => by rw [op_comp, S.map_comp]; rfl
  rw [hcomp, hcomp]
  rcases simplex_front_or_back_lt hm φ with ⟨v, hv, ψ, ι, hfac⟩ | ⟨w, hw, ψ, ι, hfac⟩
  · have h0 : α (S.map (frontFace p q ≫ φ).op τ) = 0 := by rw [hfac, op_comp, S.map_comp, types_comp_apply]; exact hα _ ⟨v, hv, ψ, S.map ι.op τ, rfl⟩
    rw [h0, zero_mul]
  · have h0 : β (S.map (backFace p q ≫ φ).op τ) = 0 := by rw [hfac, op_comp, S.map_comp, types_comp_apply]; exact hβ _ ⟨w, hw, ψ, S.map ι.op τ, rfl⟩
    rw [h0, mul_zero]

lemma ratCochainMap_mem_norm {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ)
    {α : RatCochain S₂ n} (hα : α ∈ RatNormCochain S₂ n) : ratCochainMap f n α ∈ RatNormCochain S₁ n := by
  intro σ ⟨m, hm, φ, τ, hτ⟩; change α (f.app (op ⦋n⦌) σ) = 0
  have hnat : f.app (op ⦋n⦌) (S₁.map φ.op τ) = S₂.map φ.op (f.app (op ⦋m⦌) τ) := ConcreteCategory.congr_hom (f.naturality φ.op) τ
  rw [← hτ, hnat]; exact hα _ ⟨m, hm, φ, f.app (op ⦋m⦌) τ, rfl⟩

lemma ratCochainCast_refl (S : SSet.{0}) (n : ℕ) (α : RatCochain S n) : ratCochainCast S rfl α = α :=
  funext fun σ => by change α (S.map (simplexCast rfl).op σ) = α σ; rw [simplexCast_refl, op_id, S.map_id]; rfl

lemma ratCochainCast_mem_norm (S : SSet.{0}) {m n : ℕ} (h : m = n) {α : RatCochain S m}
    (hα : α ∈ RatNormCochain S m) : ratCochainCast S h α ∈ RatNormCochain S n := by
  subst h; rw [ratCochainCast_refl]; exact hα

def ratNormCoboundary (S : SSet.{0}) (n : ℕ) : RatNormCochain S n →ₗ[ℚ] RatNormCochain S (n + 1) :=
  (ratCoboundary S n).restrict fun _ h => ratCoboundary_mem_norm S n h
lemma ratNormCoboundary_sq (S : SSet.{0}) (n : ℕ) (α : RatNormCochain S n) :
    ratNormCoboundary S (n + 1) (ratNormCoboundary S n α) = 0 := Subtype.ext (ratCoboundary_ratCoboundary S n α.1)

def ratNormCup (S : SSet.{0}) {p q : ℕ} : RatNormCochain S p →ₗ[ℚ] RatNormCochain S q →ₗ[ℚ] RatNormCochain S (p + q) where
  toFun α :=
    { toFun := fun β => ⟨ratCochainCup S α.1 β.1, ratCochainCup_mem_norm S α.2 β.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _), map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (by simp)
  map_smul' _ _ := LinearMap.ext fun _ => Subtype.ext (by simp)

def ratNormCochainMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) : RatNormCochain S₂ n →ₗ[ℚ] RatNormCochain S₁ n :=
  (ratCochainMap f n).restrict fun _ h => ratCochainMap_mem_norm f n h
lemma ratNormCochainMap_coboundary {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (α : RatNormCochain S₂ n) :
    ratNormCochainMap f (n + 1) (ratNormCoboundary S₂ n α) = ratNormCoboundary S₁ n (ratNormCochainMap f n α) :=
  Subtype.ext (ratCochainMap_coboundary f n α.1)
lemma ratNormCochainMap_cup {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {p q : ℕ} (α : RatNormCochain S₂ p) (β : RatNormCochain S₂ q) :
    ratNormCochainMap f (p + q) (ratNormCup S₂ α β) = ratNormCup S₁ (ratNormCochainMap f p α) (ratNormCochainMap f q β) := by
  apply Subtype.ext; funext σ
  have h1 : f.app (op ⦋p⦌) (S₁.map (frontFace p q).op σ) = S₂.map (frontFace p q).op (f.app (op ⦋p + q⦌) σ) :=
    ConcreteCategory.congr_hom (f.naturality (frontFace p q).op) σ
  have h2 : f.app (op ⦋q⦌) (S₁.map (backFace p q).op σ) = S₂.map (backFace p q).op (f.app (op ⦋p + q⦌) σ) :=
    ConcreteCategory.congr_hom (f.naturality (backFace p q).op) σ
  change α.1 (S₂.map (frontFace p q).op (f.app (op ⦋p + q⦌) σ)) * β.1 (S₂.map (backFace p q).op (f.app (op ⦋p + q⦌) σ)) =
    α.1 (f.app (op ⦋p⦌) (S₁.map (frontFace p q).op σ)) * β.1 (f.app (op ⦋q⦌) (S₁.map (backFace p q).op σ))
  rw [h1, h2]

instance (S : SSet.{0}) (n : ℕ) : AddCommGroup (RatNormCochain S n) := Submodule.addCommGroup _
instance (S : SSet.{0}) (n : ℕ) : Module ℚ (RatNormCochain S n) := Submodule.module _
def ratNormCocycles (S : SSet.{0}) (n : ℕ) : Submodule ℚ (RatNormCochain S n) := LinearMap.ker (ratNormCoboundary S n)
instance (S : SSet.{0}) (n : ℕ) : AddCommGroup (ratNormCocycles S n) := Submodule.addCommGroup _
instance (S : SSet.{0}) (n : ℕ) : Module ℚ (ratNormCocycles S n) := Submodule.module _
def ratNormCoboundaries (S : SSet.{0}) (n : ℕ) : Submodule ℚ (ratNormCocycles S n) :=
  match n with
  | 0 => ⊥
  | m + 1 => LinearMap.range ((ratNormCoboundary S m).codRestrict (ratNormCocycles S (m + 1)) (ratNormCoboundary_sq S m))
abbrev RatNormCohomology (S : SSet.{0}) (n : ℕ) : Type := ratNormCocycles S n ⧸ ratNormCoboundaries S n
def ratNormCohomologyMk (S : SSet.{0}) (n : ℕ) : ratNormCocycles S n →ₗ[ℚ] RatNormCohomology S n := (ratNormCoboundaries S n).mkQ
def ratNormToCohomology (S : SSet.{0}) (n : ℕ) : RatNormCohomology S n →ₗ[ℚ] RatCohomology S n :=
  Submodule.mapQ (ratNormCoboundaries S n) (ratCoboundaries S n)
    { toFun := fun α => ⟨α.1.1, congrArg Subtype.val α.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (by cases n with | zero => simp [ratNormCoboundaries, ratCoboundaries] | succ m => rintro _ ⟨β, rfl⟩; exact ⟨β.1, rfl⟩)
@[simp] lemma ratNormToCohomology_mk (S : SSet.{0}) (n : ℕ) (α : ratNormCocycles S n) :
    ratNormToCohomology S n (ratNormCohomologyMk S n α) = ratCohomologyMk S n ⟨α.1.1, congrArg Subtype.val α.2⟩ := rfl
def ratNormCohomologyMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) : RatNormCohomology S₂ n →ₗ[ℚ] RatNormCohomology S₁ n :=
  Submodule.mapQ (ratNormCoboundaries S₂ n) (ratNormCoboundaries S₁ n)
    ((ratNormCochainMap f n).restrict fun α hα => by
      change ratNormCoboundary S₁ n (ratNormCochainMap f n α) = 0
      rw [← ratNormCochainMap_coboundary, show ratNormCoboundary S₂ n α = 0 from hα, map_zero])
    (by cases n with | zero => simp [ratNormCoboundaries] | succ m => rintro _ ⟨β, rfl⟩; exact ⟨ratNormCochainMap f m β, Subtype.ext (ratNormCochainMap_coboundary f m β).symm⟩)

/-! ### 2. Dold–Kan Retraction via `PInfty` and Quasi-Isomorphism -/

private abbrev ratCoeffMod : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
private abbrev ratPInftyEnd (S : SSet.{0}) (n : ℕ) : (S.chainComplex ratCoeffMod).X n ⟶ (S.chainComplex ratCoeffMod).X n :=
  (S.toNormalizedChainComplex ratCoeffMod).f n ≫ (S.fromNormalizedChainComplex ratCoeffMod).f n
private def toRatChainDual (S : SSet.{0}) (n : ℕ) (α : RatCochain S n) : (S.chainComplex ratCoeffMod).X n ⟶ ratCoeffMod :=
  (S.isColimitChainComplexXCofan ratCoeffMod n).desc (Cofan.mk ratCoeffMod fun σ => α σ • 𝟙 ratCoeffMod)
private def ofRatChainDual (S : SSet.{0}) (n : ℕ) (φ : (S.chainComplex ratCoeffMod).X n ⟶ ratCoeffMod) : RatCochain S n :=
  fun σ => (S.ιChainComplex (R := ratCoeffMod) σ ≫ φ).hom (1 : ℚ)
private lemma ratChainComplex_hom_ext (S : SSet.{0}) (n : ℕ) {f g : (S.chainComplex ratCoeffMod).X n ⟶ ratCoeffMod}
    (h : ∀ σ : S _⦋n⦌, S.ιChainComplex (R := ratCoeffMod) σ ≫ f = S.ιChainComplex (R := ratCoeffMod) σ ≫ g) : f = g :=
  (S.isColimitChainComplexXCofan ratCoeffMod n).hom_ext fun ⟨σ⟩ => h σ
private lemma ιChainComplex_toRatChainDual (S : SSet.{0}) (n : ℕ) (α : RatCochain S n) (σ : S _⦋n⦌) :
    S.ιChainComplex (R := ratCoeffMod) σ ≫ toRatChainDual S n α = α σ • 𝟙 ratCoeffMod :=
  (S.isColimitChainComplexXCofan ratCoeffMod n).fac (Cofan.mk ratCoeffMod fun τ => α τ • 𝟙 ratCoeffMod) ⟨σ⟩
private lemma ofRatChainDual_toRatChainDual (S : SSet.{0}) (n : ℕ) (α : RatCochain S n) :
    ofRatChainDual S n (toRatChainDual S n α) = α := by funext σ; simp [ofRatChainDual, ιChainComplex_toRatChainDual]
private lemma toRatChainDual_add (S : SSet.{0}) (n : ℕ) (α β : RatCochain S n) :
    toRatChainDual S n (α + β) = toRatChainDual S n α + toRatChainDual S n β :=
  ratChainComplex_hom_ext S n fun σ => by
    rw [Preadditive.comp_add, ιChainComplex_toRatChainDual, ιChainComplex_toRatChainDual, ιChainComplex_toRatChainDual, Pi.add_apply, add_smul]
private lemma toRatChainDual_smul (S : SSet.{0}) (n : ℕ) (c : ℚ) (α : RatCochain S n) :
    toRatChainDual S n (c • α) = c • toRatChainDual S n α :=
  ratChainComplex_hom_ext S n fun σ => by
    rw [Linear.comp_smul, ιChainComplex_toRatChainDual, ιChainComplex_toRatChainDual, Pi.smul_apply, smul_eq_mul, mul_smul]

private lemma ofRatChainDual_d (S : SSet.{0}) (n : ℕ) (φ : (S.chainComplex ratCoeffMod).X n ⟶ ratCoeffMod) :
    ofRatChainDual S (n + 1) ((S.chainComplex ratCoeffMod).d (n + 1) n ≫ φ) = ratCoboundary S n (ofRatChainDual S n φ) := by
  funext σ
  simp only [ofRatChainDual, ratCoboundary_apply, SSet.ιChainComplex_d_assoc,
    Preadditive.sum_comp, Preadditive.zsmul_comp, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (((-1 : ℤ) ^ i.val) • (S.ιChainComplex (R := ratCoeffMod) (S.δ i σ) ≫ φ).hom 1) = _
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

private lemma ratCoeffMod_hom_eq_of_one {f g : ratCoeffMod ⟶ ratCoeffMod} (h : f.hom 1 = g.hom 1) : f = g := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rw [show x = x • (1 : ℚ) by simp, map_smul, map_smul, h]

/-- Natural cochain retraction `RatCochain S n →ₗ[ℚ] RatNormCochain S n` dual to `PInfty`. -/
def ratNormRetract (S : SSet.{0}) (n : ℕ) : RatCochain S n →ₗ[ℚ] RatNormCochain S n where
  toFun α :=
    ⟨ofRatChainDual S n (ratPInftyEnd S n ≫ toRatChainDual S n α), fun σ hσ => by
      change (S.ιChainComplex (R := ratCoeffMod) σ ≫ (ratPInftyEnd S n ≫ toRatChainDual S n α)).hom 1 = 0
      rw [ratPInftyEnd, ← Category.assoc, ← Category.assoc, SSet.ιChainComplex_toNormalizedChainComplex_f,
        S.ιNormalizedChainComplex_eq_zero σ hσ, zero_comp, zero_comp]; rfl⟩
  map_add' α β := Subtype.ext <| funext fun σ => by simp [ofRatChainDual, toRatChainDual_add, Preadditive.comp_add]
  map_smul' c α := Subtype.ext <| funext fun σ => by simp [ofRatChainDual, toRatChainDual_smul]

lemma ratNormRetract_of_norm (S : SSet.{0}) (n : ℕ) (α : RatNormCochain S n) : ratNormRetract S n α.1 = α := by
  apply Subtype.ext
  let ψ : (S.normalizedChainComplex ratCoeffMod).X n ⟶ ratCoeffMod :=
    (S.isColimitCofanNormalizedChainComplex ratCoeffMod n).desc (Cofan.mk ratCoeffMod fun x => α.1 x.1 • 𝟙 ratCoeffMod)
  have hfac : (S.toNormalizedChainComplex ratCoeffMod).f n ≫ ψ = toRatChainDual S n α.1 :=
    ratChainComplex_hom_ext S n fun σ => by
      rw [← Category.assoc, SSet.ιChainComplex_toNormalizedChainComplex_f, ιChainComplex_toRatChainDual]
      by_cases hσ : σ ∈ S.nonDegenerate n
      · exact (S.isColimitCofanNormalizedChainComplex ratCoeffMod n).fac _ ⟨σ, hσ⟩
      · have hd : σ ∈ S.degenerate n := by rwa [S.mem_degenerate_iff_notMem_nonDegenerate]
        rw [S.ιNormalizedChainComplex_eq_zero σ hd, zero_comp, α.2 σ hd, zero_smul]
  have hP : ratPInftyEnd S n ≫ toRatChainDual S n α.1 = toRatChainDual S n α.1 := by
    rw [← hfac, ratPInftyEnd, Category.assoc, ← Category.assoc ((S.fromNormalizedChainComplex ratCoeffMod).f n),
      S.fromNormalizedChainComplex_f_toNormalizedChainComplex_f, Category.id_comp]
  change ofRatChainDual S n (ratPInftyEnd S n ≫ toRatChainDual S n α.1) = α.1
  rw [hP, ofRatChainDual_toRatChainDual]

lemma ratNormRetract_coboundary (S : SSet.{0}) (n : ℕ) (α : RatCochain S n) :
    ratNormRetract S (n + 1) (ratCoboundary S n α) = ratNormCoboundary S n (ratNormRetract S n α) := by
  apply Subtype.ext
  change ofRatChainDual S (n + 1) (ratPInftyEnd S (n + 1) ≫ toRatChainDual S (n + 1) (ratCoboundary S n α)) =
    ratCoboundary S n (ofRatChainDual S n (ratPInftyEnd S n ≫ toRatChainDual S n α))
  have hd : toRatChainDual S (n + 1) (ratCoboundary S n α) =
      (S.chainComplex ratCoeffMod).d (n + 1) n ≫ toRatChainDual S n α :=
    ratChainComplex_hom_ext S (n + 1) fun σ => by
      have h1 := congrFun (ofRatChainDual_d S n (toRatChainDual S n α)) σ
      rw [ofRatChainDual_toRatChainDual] at h1; rw [ιChainComplex_toRatChainDual, ← Category.assoc]
      exact ratCoeffMod_hom_eq_of_one (by simpa [ofRatChainDual] using h1.symm)
  have hcomm : ratPInftyEnd S (n + 1) ≫ (S.chainComplex ratCoeffMod).d (n + 1) n =
      (S.chainComplex ratCoeffMod).d (n + 1) n ≫ ratPInftyEnd S n :=
    (S.toNormalizedChainComplex ratCoeffMod ≫ S.fromNormalizedChainComplex ratCoeffMod).comm (n + 1) n
  rw [hd, ← Category.assoc, hcomm, Category.assoc, ofRatChainDual_d]

lemma ratNormRetract_natural {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (α : RatCochain S₂ n) :
    ratNormCochainMap f n (ratNormRetract S₂ n α) = ratNormRetract S₁ n (ratCochainMap f n α) := by
  apply Subtype.ext
  change ratCochainMap f n (ofRatChainDual S₂ n (ratPInftyEnd S₂ n ≫ toRatChainDual S₂ n α)) =
    ofRatChainDual S₁ n (ratPInftyEnd S₁ n ≫ toRatChainDual S₁ n (ratCochainMap f n α))
  have hmap : toRatChainDual S₁ n (ratCochainMap f n α) =
      (SSet.chainComplexMap f ratCoeffMod).f n ≫ toRatChainDual S₂ n α :=
    ratChainComplex_hom_ext S₁ n fun σ => by
      rw [ιChainComplex_toRatChainDual, SSet.ι_chainComplexMap_f_assoc, ιChainComplex_toRatChainDual]; rfl
  have hof : ∀ φ : (S₂.chainComplex ratCoeffMod).X n ⟶ ratCoeffMod,
      ofRatChainDual S₁ n ((SSet.chainComplexMap f ratCoeffMod).f n ≫ φ) = ratCochainMap f n (ofRatChainDual S₂ n φ) :=
    fun φ => funext fun σ => by simp only [ofRatChainDual, SSet.ι_chainComplexMap_f_assoc]; rfl
  rw [hmap, ← Category.assoc, ← hof, ← Category.assoc]
  have hnat := HomologicalComplex.congr_hom (SSet.chainComplexMap_PInfty f ratCoeffMod) n
  dsimp at hnat
  rw [← S₁.toNormalizedChainComplex_f_fromNormalizedChainComplex_f ratCoeffMod n,
      ← S₂.toNormalizedChainComplex_f_fromNormalizedChainComplex_f ratCoeffMod n] at hnat
  rw [ratPInftyEnd, ratPInftyEnd, hnat]

private lemma ratNormRetract_sub_self_of_cocycle (S : SSet.{0}) (n : ℕ) (α : ratCocycles S n) :
    ⟨(ratNormRetract S n α.1).1, by
        change ratCoboundary S n (ratNormRetract S n α.1).1 = 0
        have := congrArg Subtype.val (ratNormRetract_coboundary S n α.1)
        rw [show ratCoboundary S n α.1 = 0 from α.2, map_zero] at this; exact this.symm⟩ - α ∈ ratCoboundaries S n := by
  let h := (S.homotopyEquivNormalizedChainComplex ratCoeffMod).homotopyHomInvId
  have hcomm : ratPInftyEnd S n = dNext n h.hom + prevD n h.hom + 𝟙 ((S.chainComplex ratCoeffMod).X n) := h.comm n
  have hzero : (S.chainComplex ratCoeffMod).d (n + 1) n ≫ toRatChainDual S n α.1 = 0 :=
    ratChainComplex_hom_ext S (n + 1) fun σ => by
      have h1 := congrFun (ofRatChainDual_d S n (toRatChainDual S n α.1)) σ
      rw [ofRatChainDual_toRatChainDual, show ratCoboundary S n α.1 = 0 from α.2, Pi.zero_apply] at h1
      rw [comp_zero, ← Category.assoc]; exact ratCoeffMod_hom_eq_of_one (by simpa [ofRatChainDual] using h1)
  have hprev : prevD n h.hom ≫ toRatChainDual S n α.1 = 0 := by
    rw [prevD_eq h.hom (show (ComplexShape.down ℕ).Rel (n + 1) n by simp), Category.assoc, hzero, comp_zero]
  cases n with
  | zero =>
    rw [dNext_eq_zero h.hom 0 (by simp), zero_add] at hcomm
    have hEq : ratPInftyEnd S 0 ≫ toRatChainDual S 0 α.1 = toRatChainDual S 0 α.1 := by
      rw [hcomm, Preadditive.add_comp, hprev, zero_add, Category.id_comp]
    apply Subtype.ext; change (ratNormRetract S 0 α.1).1 - α.1 = 0
    rw [sub_eq_zero]; change ofRatChainDual S 0 (ratPInftyEnd S 0 ≫ toRatChainDual S 0 α.1) = α.1
    rw [hEq, ofRatChainDual_toRatChainDual]
  | succ m =>
    refine ⟨ofRatChainDual S m (h.hom m (m + 1) ≫ toRatChainDual S (m + 1) α.1), Subtype.ext ?_⟩
    change ratCoboundary S m (ofRatChainDual S m (h.hom m (m + 1) ≫ toRatChainDual S (m + 1) α.1)) = (ratNormRetract S (m + 1) α.1).1 - α.1
    rw [← ofRatChainDual_d, ← Category.assoc]
    have hEq : ((S.chainComplex ratCoeffMod).d (m + 1) m ≫ h.hom m (m + 1)) ≫ toRatChainDual S (m + 1) α.1 =
        ratPInftyEnd S (m + 1) ≫ toRatChainDual S (m + 1) α.1 - toRatChainDual S (m + 1) α.1 := by
      rw [hcomm, dNext_eq h.hom (show (ComplexShape.down ℕ).Rel (m + 1) m by simp),
        Preadditive.add_comp, Preadditive.add_comp, hprev, add_zero, Category.id_comp, add_sub_cancel_right]
    rw [hEq]; funext σ
    have hα : (S.ιChainComplex (R := ratCoeffMod) σ ≫ toRatChainDual S (m + 1) α.1).hom 1 = α.1 σ :=
      congrFun (ofRatChainDual_toRatChainDual S (m + 1) α.1) σ
    simp only [ofRatChainDual, Preadditive.comp_sub, ModuleCat.hom_sub, LinearMap.sub_apply, Pi.sub_apply, hα]; rfl

/-- Canonical quasi-isomorphism `RatNormCohomology S n ≃ₗ[ℚ] RatCohomology S n`. -/
def ratNormCohomologyEquiv (S : SSet.{0}) (n : ℕ) : RatNormCohomology S n ≃ₗ[ℚ] RatCohomology S n := by
  let invMap : RatCohomology S n →ₗ[ℚ] RatNormCohomology S n :=
    Submodule.mapQ (ratCoboundaries S n) (ratNormCoboundaries S n)
      { toFun := fun α => ⟨ratNormRetract S n α.1, by
          change ratNormCoboundary S n (ratNormRetract S n α.1) = 0
          rw [← ratNormRetract_coboundary, show ratCoboundary S n α.1 = 0 from α.2, map_zero]⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      (by cases n with
        | zero => simp [ratCoboundaries, ratNormCoboundaries]
        | succ m => rintro _ ⟨β, rfl⟩; exact ⟨ratNormRetract S m β, Subtype.ext (ratNormRetract_coboundary S m β).symm⟩)
  exact LinearEquiv.ofLinearMap (ratNormToCohomology S n) invMap
    (LinearMap.ext fun x => Quotient.inductionOn' x fun α => (Submodule.Quotient.eq _).mpr (ratNormRetract_sub_self_of_cocycle S n α))
    (LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg (ratNormCohomologyMk S n) (Subtype.ext (ratNormRetract_of_norm S n α.1)))

lemma ratNormCohomologyEquiv_natural {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (x : RatNormCohomology S₂ n) :
    ratCohomologyMap f n (ratNormCohomologyEquiv S₂ n x) = ratNormCohomologyEquiv S₁ n (ratNormCohomologyMap f n x) :=
  Quotient.inductionOn' x fun _ => rfl

/-! ### 3. Relative Normalized Rational Cohomology -/

def RatNormRelCochain (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule ℚ (RatNormCochain S n) where
  carrier := { α | ∀ σ ∈ A.obj (op ⦋n⦌), α.1 σ = 0 }
  zero_mem' _ _ := rfl
  add_mem' hα hβ σ hσ := by simp [hα σ hσ, hβ σ hσ]
  smul_mem' _ _ hα σ hσ := by simp [hα σ hσ]
lemma ratNormCoboundary_mem_rel (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) {α : RatNormCochain S n}
    (hα : α ∈ RatNormRelCochain S A n) : ratNormCoboundary S n α ∈ RatNormRelCochain S A (n + 1) := fun σ hσ => by
  change ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val * α.1 (S.δ i σ) = 0
  exact Finset.sum_eq_zero fun i _ => by rw [hα (S.δ i σ) (A.map (SimplexCategory.δ i).op hσ), mul_zero]
instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : AddCommGroup (RatNormRelCochain S A n) := Submodule.addCommGroup _
instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Module ℚ (RatNormRelCochain S A n) := Submodule.module _
def ratNormRelCoboundary (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : RatNormRelCochain S A n →ₗ[ℚ] RatNormRelCochain S A (n + 1) :=
  (ratNormCoboundary S n).restrict fun _ h => ratNormCoboundary_mem_rel S A n h
def ratNormRelCocycles (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule ℚ (RatNormRelCochain S A n) := LinearMap.ker (ratNormRelCoboundary S A n)
instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : AddCommGroup (ratNormRelCocycles S A n) := Submodule.addCommGroup _
instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Module ℚ (ratNormRelCocycles S A n) := Submodule.module _
def ratNormRelCoboundaries (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule ℚ (ratNormRelCocycles S A n) :=
  match n with
  | 0 => ⊥
  | m + 1 => LinearMap.range ((ratNormRelCoboundary S A m).codRestrict (ratNormRelCocycles S A (m + 1)) fun α => Subtype.ext (ratNormCoboundary_sq S m α.1))
abbrev RatNormRelCohomology (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Type := ratNormRelCocycles S A n ⧸ ratNormRelCoboundaries S A n
def ratNormRelCohomologyMk (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : ratNormRelCocycles S A n →ₗ[ℚ] RatNormRelCohomology S A n := (ratNormRelCoboundaries S A n).mkQ
def ratNormRelCochainMap {S₁ S₂ : SSet.{0}} {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (f : S₁ ⟶ S₂) (hf : ∀ n (σ : S₁ _⦋n⦌), σ ∈ A₁.obj (op ⦋n⦌) → f.app (op ⦋n⦌) σ ∈ A₂.obj (op ⦋n⦌)) (n : ℕ) :
    RatNormRelCochain S₂ A₂ n →ₗ[ℚ] RatNormRelCochain S₁ A₁ n := (ratNormCochainMap f n).restrict fun _ hα σ hσ => hα _ (hf n σ hσ)
def ratNormRelCohomologyMap {S₁ S₂ : SSet.{0}} {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (f : S₁ ⟶ S₂) (hf : ∀ n (σ : S₁ _⦋n⦌), σ ∈ A₁.obj (op ⦋n⦌) → f.app (op ⦋n⦌) σ ∈ A₂.obj (op ⦋n⦌)) (n : ℕ) :
    RatNormRelCohomology S₂ A₂ n →ₗ[ℚ] RatNormRelCohomology S₁ A₁ n :=
  Submodule.mapQ (ratNormRelCoboundaries S₂ A₂ n) (ratNormRelCoboundaries S₁ A₁ n)
    ((ratNormRelCochainMap f hf n).restrict fun α hα => Subtype.ext <| by
      change ratNormCoboundary S₁ n (ratNormCochainMap f n α.1) = 0
      rw [← ratNormCochainMap_coboundary, show ratNormCoboundary S₂ n α.1 = 0 from congrArg Subtype.val hα, map_zero])
    (by cases n with | zero => simp [ratNormRelCoboundaries] | succ m => rintro _ ⟨β, rfl⟩; exact ⟨ratNormRelCochainMap f hf m β, Subtype.ext (Subtype.ext (ratNormCochainMap_coboundary f m β.1).symm)⟩)

/-! ### 4. Base-Skeleton Filtration, `ratSerreDGA`, and `E_0`/`E_1` Decompositions -/

def ratBaseFilt {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) : Submodule ℚ (RatNormCochain E n) where
  carrier := { α | ∀ σ : E _⦋n⦌, BaseDegLT B r n (p.app (op ⦋n⦌) σ) → α.1 σ = 0 }
  zero_mem' _ _ := rfl
  add_mem' hα hβ σ hσ := by simp [hα σ hσ, hβ σ hσ]
  smul_mem' _ _ hα σ hσ := by simp [hα σ hσ]
lemma ratBaseFilt_zero {E B : SSet.{0}} (p : E ⟶ B) (n : ℕ) : ratBaseFilt p 0 n = ⊤ :=
  eq_top_iff.mpr fun _ _ _ ⟨_, hm, _⟩ => (Nat.not_lt_zero _ hm).elim
lemma ratBaseFilt_antitone {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) : ratBaseFilt p (r + 1) n ≤ ratBaseFilt p r n :=
  fun _ hα σ hσ => hα σ (hσ.mono (Nat.le_succ r))
lemma ratBaseFilt_d {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) (α : RatNormCochain E n) (hα : α ∈ ratBaseFilt p r n) :
    ratNormCoboundary E n α ∈ ratBaseFilt p r (n + 1) := fun σ hσ => by
  change ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val * α.1 (E.δ i σ) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  have hnat : p.app (op ⦋n⦌) (E.δ i σ) = B.δ i (p.app (op ⦋n + 1⦌) σ) := ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ i).op) σ
  rw [hα (E.δ i σ) (hnat ▸ hσ.map (SimplexCategory.δ i)), mul_zero]
private lemma ratBaseDegLT_of_factor {E B : SSet.{0}} (p : E ⟶ B) {n k m v r : ℕ}
    (f : ⦋k⦌ ⟶ ⦋n⦌) (φ : ⦋n⦌ ⟶ ⦋m⦌) (ψ : ⦋k⦌ ⟶ ⦋v⦌) (ι : ⦋v⦌ ⟶ ⦋m⦌) (hv : v < r) (hfac : f ≫ φ = ψ ≫ ι)
    {σ : E _⦋n⦌} {τ : B _⦋m⦌} (hτ : p.app (op ⦋n⦌) σ = B.map φ.op τ) : BaseDegLT B r k (p.app (op ⦋k⦌) (E.map f.op σ)) := by
  have h1 : p.app (op ⦋k⦌) (E.map f.op σ) = B.map f.op (p.app (op ⦋n⦌) σ) := ConcreteCategory.congr_hom (p.naturality f.op) σ
  exact ⟨v, hv, ψ, B.map ι.op τ, by rw [h1, hτ, ← types_comp_apply (B.map φ.op) (B.map f.op), ← B.map_comp, ← op_comp, hfac, op_comp, B.map_comp]; rfl⟩
lemma ratBaseFilt_mul {E B : SSet.{0}} (p : E ⟶ B) (p₁ p₂ : ℕ) {n₁ n₂ : ℕ} (α : RatNormCochain E n₁) (β : RatNormCochain E n₂)
    (hα : α ∈ ratBaseFilt p p₁ n₁) (hβ : β ∈ ratBaseFilt p p₂ n₂) : ratNormCup E α β ∈ ratBaseFilt p (p₁ + p₂) (n₁ + n₂) := by
  intro σ ⟨m, hm, φ, τ, hτ⟩; change α.1 (E.map (frontFace n₁ n₂).op σ) * β.1 (E.map (backFace n₁ n₂).op σ) = 0
  rcases simplex_front_or_back_lt hm φ with ⟨v, hv, ψ, ι, hfac⟩ | ⟨w, hw, ψ, ι, hfac⟩
  · rw [hα _ (ratBaseDegLT_of_factor p (frontFace n₁ n₂) φ ψ ι hv hfac hτ), zero_mul]
  · rw [hβ _ (ratBaseDegLT_of_factor p (backFace n₁ n₂) φ ψ ι hw hfac hτ), mul_zero]
lemma ratBaseFilt_finite {E B : SSet.{0}} (p : E ⟶ B) (n : ℕ) : ratBaseFilt p (n + 1) n = ⊥ :=
  eq_bot_iff.mpr fun _ hα => Subtype.ext <| funext fun σ =>
    hα σ ⟨n, Nat.lt_succ_self n, 𝟙 ⦋n⦌, p.app (op ⦋n⦌) σ, by rw [op_id, B.map_id]; rfl⟩

/-- The filtered rational normalized cochain DGA of any simplicial morphism `p : E ⟶ B`. -/
def ratSerreDGA {E B : SSet.{0}} (p : E ⟶ B) : FilteredRatDGA.{0} where
  A n := RatNormCochain E n
  d := ratNormCoboundary E; d_d := ratNormCoboundary_sq E
  mul := ratNormCup E; F := ratBaseFilt p
  F_zero := ratBaseFilt_zero p; F_antitone := ratBaseFilt_antitone p
  F_d := ratBaseFilt_d p; F_mul := ratBaseFilt_mul p; F_finite := ratBaseFilt_finite p
  leibniz {m n} x y := Subtype.ext <| by
    have hcast : ∀ {a b : ℕ} (h : a = b) (z : RatNormCochain E a),
        (ratDegCast (A := fun k => (RatNormCochain E k : Type)) h z).1 = ratCochainCast E h z.1 := by
      intro _ _ h z; subst h; exact (ratCochainCast_refl E _ z.1).symm
    change ratCoboundary E (m + n) (ratCochainCup E x.1 y.1) =
      (ratDegCast (A := fun k => (RatNormCochain E k : Type)) (Nat.add_right_comm m 1 n) (ratNormCup E (ratNormCoboundary E m x) y)).1 +
        (-1 : ℚ) ^ m • ratCochainCup E x.1 (ratCoboundary E n y.1)
    rw [hcast, ratCoboundary_ratCochainCup]; rfl

def ratSerreDGACohomologyEquiv {E B : SSet.{0}} (p : E ⟶ B) (n : ℕ) :
    (ratSerreDGA p).Cohomology n ≃ₗ[ℚ] RatCohomology E n := ratNormCohomologyEquiv E n

lemma ratPullback_mem_rel {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (b : B _⦋r⦌)
    {α : RatNormCochain E n} (hα : α ∈ ratBaseFilt p r n) :
    ratNormCochainMap (simplexPullbackMap p b) n α ∈ RatNormRelCochain (simplexPullback p b) (pullbackBoundary p b) n := by
  intro x hx; rcases boundary_factors_lt hx with ⟨m, hm, φ, ι, hfac⟩
  exact hα x.1.1 ⟨m, hm, φ, B.map ι.op b, by rw [x.2, ← hfac, op_comp, B.map_comp]; rfl⟩

private lemma mem_ratBaseFilt_succ_of_pullbacks {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ}
    {α : RatNormCochain E n} (hα : α ∈ ratBaseFilt p r n)
    (hpb : ∀ b : B.nonDegenerate r, ratNormCochainMap (simplexPullbackMap p b.1) n α = 0) :
    α ∈ ratBaseFilt p (r + 1) n := by
  intro σ ⟨m, hm, φ, τ, hτ⟩
  by_cases hmr : m < r
  · exact hα σ ⟨m, hmr, φ, τ, hτ⟩
  · obtain rfl : m = r := by omega
    obtain ⟨k, ψ, _, b, rfl⟩ := B.exists_nonDegenerate τ
    have hkle : k ≤ m := SimplexCategory.len_le_of_epi ψ
    by_cases hkr : k < m
    · exact hα σ ⟨k, hkr, φ ≫ ψ, b.1, by rw [hτ, op_comp, B.map_comp]; rfl⟩
    · obtain rfl : k = m := by omega
      exact congrFun (congrArg Subtype.val (hpb b))
        ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm (φ ≫ ψ)), by rw [Equiv.apply_symm_apply, hτ, op_comp, B.map_comp]; rfl⟩

private def ratE0LiftVal {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ)
    (f : ∀ b : B.nonDegenerate r, RatNormRelCochain (simplexPullback p b.1) (pullbackBoundary p b.1) n) : RatCochain E n := fun σ =>
  if h : ∃ (ψ : ⦋n⦌ ⟶ ⦋r⦌) (_ : Epi ψ) (b : B.nonDegenerate r), p.app (op ⦋n⦌) σ = B.map ψ.op b.1 then
    (f h.choose_spec.choose_spec.choose).1.1 ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm h.choose), h.choose_spec.choose_spec.choose_spec⟩
  else 0

private lemma ratE0LiftVal_eq {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ)
    (f : ∀ b : B.nonDegenerate r, RatNormRelCochain (simplexPullback p b.1) (pullbackBoundary p b.1) n)
    (σ : E _⦋n⦌) (ψ : ⦋n⦌ ⟶ ⦋r⦌) [Epi ψ] (b : B.nonDegenerate r) (hb : p.app (op ⦋n⦌) σ = B.map ψ.op b.1) :
    ratE0LiftVal p r n f σ = (f b).1.1 ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm ψ), hb⟩ := by
  have hex : ∃ (ψ' : ⦋n⦌ ⟶ ⦋r⦌) (_ : Epi ψ') (b' : B.nonDegenerate r), p.app (op ⦋n⦌) σ = B.map ψ'.op b'.1 := ⟨ψ, ‹_›, b, hb⟩
  dsimp only [ratE0LiftVal]; rw [dif_pos hex]
  set ψ0 := hex.choose; have : Epi ψ0 := hex.choose_spec.choose
  set b0 := hex.choose_spec.choose_spec.choose; have hb0 := hex.choose_spec.choose_spec.choose_spec
  have hbeq : b0 = b := B.unique_nonDegenerate_simplex _ ψ0 b0 hb0 ψ b hb
  have hψeq : ψ0 = ψ := B.unique_nonDegenerate_map _ ψ0 b0 hb0 ψ b hb
  subst hbeq; subst hψeq; rfl

private lemma ratE0LiftVal_lt {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ)
    (f : ∀ b : B.nonDegenerate r, RatNormRelCochain (simplexPullback p b.1) (pullbackBoundary p b.1) n)
    (σ : E _⦋n⦌) (hσ : BaseDegLT B r n (p.app (op ⦋n⦌) σ)) : ratE0LiftVal p r n f σ = 0 := by
  dsimp only [ratE0LiftVal]; refine dif_neg fun ⟨ψ, hψ, b, hb⟩ => ?_; have : Epi ψ := hψ
  rcases hσ with ⟨m, hm, φ, τ, hτ⟩; obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi ψ
  exact b.2 ⟨m, hm, s.section_ ≫ φ, τ, by
    have h1 := congrArg (B.map s.section_.op) (hb.symm.trans hτ)
    have hL : B.map s.section_.op (B.map ψ.op b.1) = b.1 := by
      rw [← types_comp_apply (B.map ψ.op), ← B.map_comp, ← op_comp, s.id, op_id, B.map_id]; rfl
    rw [hL] at h1; rw [op_comp, B.map_comp]; exact h1.symm⟩

/-- Exact `E_0` simplex decomposition isomorphism over `ℚ`. -/
def ratE0Equiv {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) :
    (ratSerreDGA p).Page 0 r n ≃ₗ[ℚ]
      ∀ b : B.nonDegenerate r, RatNormRelCochain (simplexPullback p b.1) (pullbackBoundary p b.1) n := by
  let φ : (ratSerreDGA p).Page 0 r n →ₗ[ℚ]
      ∀ b : B.nonDegenerate r, RatNormRelCochain (simplexPullback p b.1) (pullbackBoundary p b.1) n :=
    Submodule.liftQ ((ratSerreDGA p).denomInZ 0 r n)
      { toFun := fun α (b : B.nonDegenerate r) => ⟨ratNormCochainMap (simplexPullbackMap p b.1) n α.1, ratPullback_mem_rel p b.1 α.2.1⟩
        map_add' := fun _ _ => funext fun (_ : B.nonDegenerate r) => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => funext fun (_ : B.nonDegenerate r) => Subtype.ext (map_smul _ _ _) }
      (fun _ hα => funext fun (b : B.nonDegenerate r) => Subtype.ext <| Subtype.ext <| funext fun x =>
        hα x.1.1 ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} x.1.2, b.1, x.2⟩)
  refine LinearEquiv.ofBijective φ ⟨fun x₁ x₂ hx => ?_, fun f => ?_⟩
  · rw [← sub_eq_zero] at hx ⊢; rw [← map_sub φ] at hx
    refine Quotient.inductionOn' (x₁ - x₂) (fun α hα => ?_) hx
    exact ((ratSerreDGA p).pageMk_eq_zero_iff α).mpr (mem_ratBaseFilt_succ_of_pullbacks p α.2.1 fun b => congrArg Subtype.val (congrFun hα b))
  · have hnorm : ratE0LiftVal p r n f ∈ RatNormCochain E n := fun σ hσ => by
      rw [SSet.mem_degenerate_iff] at hσ; rcases hσ with ⟨m, hm, θ, hθ, σ', rfl⟩; have : Epi θ := hθ
      obtain ⟨k', ψ', hψ', b', hb'⟩ := B.exists_nonDegenerate (p.app (op ⦋m⦌) σ'); have : Epi ψ' := hψ'; have : Epi (θ ≫ ψ') := epi_comp θ ψ'
      have hcomp : p.app (op ⦋n⦌) (E.map θ.op σ') = B.map (θ ≫ ψ').op b'.1 := by
        have hnat := ConcreteCategory.congr_hom (p.naturality θ.op) σ'
        change p.app (op ⦋n⦌) (E.map θ.op σ') = B.map θ.op (p.app (op ⦋m⦌) σ') at hnat; rw [hnat, hb', op_comp, B.map_comp]; rfl
      by_cases hk : k' = r
      · subst k'; rw [ratE0LiftVal_eq p r n f (E.map θ.op σ') (θ ≫ ψ') b' hcomp]
        exact (f b').1.2 _ ⟨m, hm, θ, ⟨(σ', SSet.stdSimplex.objEquiv.{0}.symm ψ'), hb'⟩, Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl))⟩
      · dsimp only [ratE0LiftVal]; refine dif_neg fun ⟨ψ, hψ, b, hb⟩ => ?_; have : Epi ψ := hψ
        exact hk (B.unique_nonDegenerate_dim _ (θ ≫ ψ') b' hcomp ψ b hb)
    refine ⟨(ratSerreDGA p).pageMk 0 r n ⟨⟨ratE0LiftVal p r n f, hnorm⟩, ((ratSerreDGA p).Z_zero r n).symm ▸ ratE0LiftVal_lt p r n f⟩, funext fun b => ?_⟩
    refine Subtype.ext <| Subtype.ext <| funext fun x => ?_
    by_cases hbd : x.1.2 ∈ (SSet.boundary r).obj (op ⦋n⦌)
    · rw [(f b).2 x hbd]; rcases boundary_factors_lt hbd with ⟨m, hm, φ, ι, hfac⟩
      exact ratE0LiftVal_lt p r n f x.1.1 ⟨m, hm, φ, B.map ι.op b.1, by rw [x.2, ← hfac, op_comp, B.map_comp]; rfl⟩
    · have : Epi (SSet.stdSimplex.objEquiv.{0} x.1.2) := SimplexCategory.epi_iff_surjective.mpr fun j => by
        by_contra hnj; exact hbd ((SSet.mem_boundary_iff_notMem_range x.1.2).mpr ⟨j, fun ⟨i, hi⟩ => hnj ⟨i, hi⟩⟩)
      change ratE0LiftVal p r n f x.1.1 = (f b).1.1 x; rw [ratE0LiftVal_eq p r n f x.1.1 (SSet.stdSimplex.objEquiv.{0} x.1.2) b x.2]
      exact congrArg (f b).1.1 (Subtype.ext (Prod.ext rfl (Equiv.symm_apply_apply _ _)))

lemma ratE1Pullback_cocycle {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (b : B.nonDegenerate r) (α : (ratSerreDGA p).Z 1 r n) :
    ratNormRelCoboundary (simplexPullback p b.1) (pullbackBoundary p b.1) n
      ⟨ratNormCochainMap (simplexPullbackMap p b.1) n α.1, ratPullback_mem_rel p b.1 α.2.1⟩ = 0 := Subtype.ext <| by
  let α' : RatNormCochain E n := α.1; change ratNormCoboundary _ n (ratNormCochainMap (simplexPullbackMap p b.1) n α') = 0
  rw [← ratNormCochainMap_coboundary]
  exact Subtype.ext <| funext fun x => α.2.2 x.1.1 ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} x.1.2, b.1, x.2⟩

private lemma ratE1Pullback_ker {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (b : B.nonDegenerate r)
    (α : (ratSerreDGA p).Z 1 r n) (hα : α.1 ∈ (ratSerreDGA p).denom 1 r n) :
    ratNormRelCohomologyMk (simplexPullback p b.1) (pullbackBoundary p b.1) n
      ⟨⟨ratNormCochainMap (simplexPullbackMap p b.1) n α.1, ratPullback_mem_rel p b.1 α.2.1⟩, ratE1Pullback_cocycle p b α⟩ = 0 := by
  rcases Submodule.mem_sup.mp hα with ⟨z, hz, u, hu, hzu⟩
  have hpart : α.1 = z + u := hzu.symm; apply (Submodule.Quotient.mk_eq_zero _).mpr
  cases n with
  | zero =>
    rw [FilteredRatDGA.B, Submodule.mem_bot] at hu; rw [hu, add_zero] at hpart
    refine Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun x => ?_
    change α.1.1 x.1.1 = 0; rw [hpart]; exact hz.1 x.1.1 ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} x.1.2, b.1, x.2⟩
  | succ m =>
    rcases hu with ⟨_, β, hβ, rfl⟩; let β' : RatNormCochain E m := β
    refine ⟨⟨ratNormCochainMap (simplexPullbackMap p b.1) m β', ratPullback_mem_rel p b.1 hβ⟩,
      Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun x => ?_⟩
    change (ratNormCoboundary _ m (ratNormCochainMap (simplexPullbackMap p b.1) m β')).1 x = α.1.1 x.1.1
    rw [← ratNormCochainMap_coboundary, hpart]
    have hz0 : z.1 x.1.1 = 0 := hz.1 x.1.1 ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} x.1.2, b.1, x.2⟩
    change (ratNormCoboundary E m β').1 x.1.1 = z.1 x.1.1 + (ratNormCoboundary E m β').1 x.1.1; rw [hz0, zero_add]

/-- Exact `E_1` simplex decomposition isomorphism over `ℚ`. -/
def ratE1PullbackEquiv {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) :
    (ratSerreDGA p).Page 1 r n ≃ₗ[ℚ]
      ∀ b : B.nonDegenerate r, RatNormRelCohomology (simplexPullback p b.1) (pullbackBoundary p b.1) n := by
  let φ : (ratSerreDGA p).Page 1 r n →ₗ[ℚ]
      ∀ b : B.nonDegenerate r, RatNormRelCohomology (simplexPullback p b.1) (pullbackBoundary p b.1) n :=
    Submodule.liftQ ((ratSerreDGA p).denomInZ 1 r n)
      { toFun := fun α (b : B.nonDegenerate r) => ratNormRelCohomologyMk _ _ n
          ⟨⟨ratNormCochainMap (simplexPullbackMap p b.1) n α.1, ratPullback_mem_rel p b.1 α.2.1⟩, ratE1Pullback_cocycle p b α⟩
        map_add' := fun α₁ α₂ => funext fun (b : B.nonDegenerate r) => by
          change ratNormRelCohomologyMk _ _ n _ = ratNormRelCohomologyMk _ _ n _ + ratNormRelCohomologyMk _ _ n _
          rw [← map_add (ratNormRelCohomologyMk _ _ n)]; exact congrArg (ratNormRelCohomologyMk _ _ n) <|
            Subtype.ext <| Subtype.ext <| map_add (ratNormCochainMap (simplexPullbackMap p b.1) n) (α₁.1 : RatNormCochain E n) α₂.1
        map_smul' := fun c α => funext fun (b : B.nonDegenerate r) => by
          change ratNormRelCohomologyMk _ _ n _ = c • ratNormRelCohomologyMk _ _ n _
          rw [← map_smul (ratNormRelCohomologyMk _ _ n)]; exact congrArg (ratNormRelCohomologyMk _ _ n) <|
            Subtype.ext <| Subtype.ext <| map_smul (ratNormCochainMap (simplexPullbackMap p b.1) n) c (α.1 : RatNormCochain E n) }
      (fun α hα => funext fun (b : B.nonDegenerate r) => ratE1Pullback_ker p b α hα)
  refine LinearEquiv.ofBijective φ ⟨fun x₁ x₂ hx => ?_, fun f => ?_⟩
  · rw [← sub_eq_zero] at hx ⊢; rw [← map_sub φ] at hx
    refine Quotient.inductionOn' (x₁ - x₂) (fun α hα => ?_) hx
    apply ((ratSerreDGA p).pageMk_eq_zero_iff α).mpr
    cases n with
    | zero =>
      have hsucc : (α.1 : RatNormCochain E 0) ∈ ratBaseFilt p (r + 1) 0 := mem_ratBaseFilt_succ_of_pullbacks p α.2.1 fun b => by
        have h0 := (Submodule.Quotient.mk_eq_zero _).mp (congrFun hα b)
        rw [ratNormRelCoboundaries, Submodule.mem_bot] at h0; exact congrArg (fun z => z.1.1) h0
      exact Submodule.mem_sup_left ⟨hsucc, ratBaseFilt_d p (r + 1) 0 α.1 hsucc⟩
    | succ m =>
      have hbd : ∀ b : B.nonDegenerate r, ∃ β : RatNormRelCochain (simplexPullback p b.1) (pullbackBoundary p b.1) m,
          ratNormRelCoboundary _ _ m β = ⟨ratNormCochainMap (simplexPullbackMap p b.1) (m + 1) α.1, ratPullback_mem_rel p b.1 α.2.1⟩ := fun b => by
        rcases (Submodule.Quotient.mk_eq_zero _).mp (congrFun hα b) with ⟨β, hβ⟩; exact ⟨β, congrArg Subtype.val hβ⟩
      choose βf hβf using hbd; obtain ⟨y, hy⟩ := (ratE0Equiv p r m).surjective βf
      refine Quotient.inductionOn' y (fun β hβ => ?_) hy
      let α' : RatNormCochain E (m + 1) := α.1; let β' : RatNormCochain E m := β.1
      have hdiff : α' - ratNormCoboundary E m β' ∈ ratBaseFilt p (r + 1) (m + 1) :=
        mem_ratBaseFilt_succ_of_pullbacks p (Submodule.sub_mem _ α.2.1 (ratBaseFilt_d p r m β' β.2.1)) fun b => by
          have h1 : ratNormCochainMap (simplexPullbackMap p b.1) (m + 1) (ratNormCoboundary E m β') =
              ratNormCochainMap (simplexPullbackMap p b.1) (m + 1) α' := by
            rw [ratNormCochainMap_coboundary]; have h2 := congrArg Subtype.val (hβf b); rw [← congrFun hβ b] at h2; exact h2
          rw [map_sub, h1, sub_self]
      rw [show α.1 = (α' - ratNormCoboundary E m β') + ratNormCoboundary E m β' from (sub_add_cancel α' _).symm]
      exact Submodule.add_mem_sup ⟨hdiff, ratBaseFilt_d p (r + 1) (m + 1) _ hdiff⟩
        ⟨ratBaseFilt_d p r m β' β.2.1, β', by simpa [ratSerreDGA] using β.2.1, rfl⟩
  · choose cf hcf using fun b => Quotient.exists_rep (f b)
    obtain ⟨y, hy⟩ := (ratE0Equiv p r n).surjective (fun b => (cf b).1)
    refine Quotient.inductionOn' y (fun α hα => ?_) hy; let α' : RatNormCochain E n := α.1
    have hdα : ratNormCoboundary E n α' ∈ ratBaseFilt p (r + 1) (n + 1) :=
      mem_ratBaseFilt_succ_of_pullbacks p (ratBaseFilt_d p r n α' α.2.1) fun b => by
        rw [ratNormCochainMap_coboundary]
        have h1 : (⟨ratNormCochainMap (simplexPullbackMap p b.1) n α', ratPullback_mem_rel p b.1 α.2.1⟩ : RatNormRelCochain _ _ n) = (cf b).1 := congrFun hα b
        exact congrArg Subtype.val (h1.symm ▸ (cf b).2 : ratNormRelCoboundary _ _ n _ = 0)
    refine ⟨(ratSerreDGA p).pageMk 1 r n ⟨α', α.2.1, hdα⟩, funext fun b => ?_⟩
    rw [← hcf b]; exact congrArg (ratNormRelCohomologyMk _ _ n) (Subtype.ext (congrFun hα b))

lemma ratE1PullbackEquiv_mk {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) (α : (ratSerreDGA p).Z 1 r n) (b : B.nonDegenerate r) :
    ratE1PullbackEquiv p r n ((ratSerreDGA p).pageMk 1 r n α) b =
      ratNormRelCohomologyMk _ _ n ⟨⟨ratNormCochainMap (simplexPullbackMap p b.1) n α.1, ratPullback_mem_rel p b.1 α.2.1⟩,
        ratE1Pullback_cocycle p b α⟩ := rfl

/-- Non-vacuous sanity check: `ratNormCohomologyEquiv` identifies `H_N^0(Δ[0]; ℚ)` with `H^0(Δ[0]; ℚ)` and preserves the unit `1`. -/
theorem rationalSerreCore_sanity :
    ratNormCohomologyEquiv Δ[0] 0 (ratNormCohomologyMk Δ[0] 0 ⟨⟨ratCochainOne Δ[0], fun _ h => by simp at h⟩,
      Subtype.ext (ratCoboundary_one Δ[0])⟩) = ratCohomologyOne Δ[0] := rfl

end SymmetryPhysics.Topology.GeometricBordism.RationalSerre
