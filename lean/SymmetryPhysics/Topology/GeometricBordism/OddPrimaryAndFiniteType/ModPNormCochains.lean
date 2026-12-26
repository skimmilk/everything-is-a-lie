/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPCohomology

/-!
# Normalized Mod-`p` Simplicial Cochains and Dold–Kan Quasi-Isomorphism

Develops normalized mod-`p` simplicial cochains on any `S : SSet.{0}`:

1. **Normalized cochain DGA (`ModPNormCochain p S n`):** cochains vanishing on `S.degenerate n`,
   together with signed coboundary `modPNormCoboundary`, Alexander–Whitney cup product
   `modPNormCup`, functorial pullback `modPNormCochainMap`, and normalized cohomology
   `ModPNormCohomology p S n`.
2. **Dold–Kan retraction (`modPNormRetract`):** natural cochain retraction dual to `PInfty`
   over `ZMod p`, inducing the quasi-isomorphism
   `modPNormCohomologyEquiv p S n : ModPNormCohomology p S n ≃ₗ[ZMod p] ModPCohomology p S n`,
   compatible with simplicial pullbacks and cup products.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology.DoldKan
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.ModPTopology
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.ModPSerre

variable (p : ℕ)

/-! ### 1. Normalized Mod-`p` Simplicial Cochains -/

/-- Mod-`p` normalized `n`-cochains on `S : SSet.{0}`: cochains vanishing on `S.degenerate n`. -/
def ModPNormCochain (S : SSet.{0}) (n : ℕ) : Submodule (ZMod p) (ModPCochain p S n) where
  carrier := { α | ∀ σ ∈ S.degenerate n, α σ = 0 }
  zero_mem' _ _ := rfl
  add_mem' hα hβ σ hσ := by simp [hα σ hσ, hβ σ hσ]
  smul_mem' _ _ hα σ hσ := by simp [hα σ hσ]

lemma modPNormCochain_apply_σ {S : SSet.{0}} {n : ℕ} {α : ModPCochain p S (n + 1)}
    (hα : α ∈ ModPNormCochain p S (n + 1)) (k : Fin (n + 1)) (τ : S _⦋n⦌) : α (S.σ k τ) = 0 :=
  hα (S.σ k τ) (S.σ_mem_degenerate k τ)

lemma modPCoboundary_mem_norm (S : SSet.{0}) (n : ℕ) {α : ModPCochain p S n}
    (hα : α ∈ ModPNormCochain p S n) : modPCoboundary p S n α ∈ ModPNormCochain p S (n + 1) := by
  intro σ hσ; rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hσ; rcases hσ with ⟨k, τ, rfl⟩
  change ∑ i : Fin (n + 2), (-1 : ZMod p) ^ i.val * α (S.δ i (S.σ k τ)) = 0
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
  have h1 : S.δ k.castSucc (S.σ k τ) = τ := ConcreteCategory.congr_hom (S.δ_comp_σ_self (i := k)) τ
  have h2 : S.δ k.succ (S.σ k τ) = τ := ConcreteCategory.congr_hom (S.δ_comp_σ_succ (i := k)) τ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k.succ⟩), h1, h2]
  have hrest : ∑ i ∈ (Finset.univ.erase k.castSucc).erase k.succ, (-1 : ZMod p) ^ i.val * α (S.δ i (S.σ k τ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    cases n with
    | zero =>
      have hk0 : k = 0 := Fin.ext (by omega); subst hk0
      have hi0 : i.1 ≠ 0 := fun h => hi.2 (Fin.ext h)
      have hi1 : i.1 ≠ 1 := fun h => hi.1 (Fin.ext h); omega
    | succ m =>
      by_cases hlt : i.1 < k.1
      · let i' : Fin (m + 2) := ⟨i.1, by omega⟩; let k' : Fin (m + 1) := ⟨k.1 - 1, by omega⟩
        have heq : S.δ i (S.σ k τ) = S.σ k' (S.δ i' τ) := by
          rw [show i = i'.castSucc from Fin.ext rfl, show k = k'.succ from Fin.ext (by change k.1 = k.1 - 1 + 1; omega)]
          exact ConcreteCategory.congr_hom (S.δ_comp_σ_of_le (i := i') (j := k') (by change i.1 ≤ k.1 - 1; omega)) τ
        rw [heq, modPNormCochain_apply_σ p hα k' (S.δ i' τ), mul_zero]
      · have hgt : k.1 + 1 < i.1 := by
          have h1 : i.1 ≠ k.1 := fun h => hi.2 (Fin.ext h)
          have h2 : i.1 ≠ k.1 + 1 := fun h => hi.1 (Fin.ext h); omega
        let i' : Fin (m + 2) := ⟨i.1 - 1, by omega⟩; let k' : Fin (m + 1) := ⟨k.1, by omega⟩
        have heq : S.δ i (S.σ k τ) = S.σ k' (S.δ i' τ) := by
          rw [show i = i'.succ from Fin.ext (by change i.1 = i.1 - 1 + 1; omega), show k = k'.castSucc from Fin.ext rfl]
          exact ConcreteCategory.congr_hom (S.δ_comp_σ_of_gt (i := i') (j := k') (by change k.1 < i.1 - 1; omega)) τ
        rw [heq, modPNormCochain_apply_σ p hα k' (S.δ i' τ), mul_zero]
  rw [hrest, add_zero, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, add_neg_cancel]

lemma modPCochainCup_mem_norm (S : SSet.{0}) {m n : ℕ}
    {α : ModPCochain p S m} {β : ModPCochain p S n}
    (hα : α ∈ ModPNormCochain p S m) (hβ : β ∈ ModPNormCochain p S n) :
    modPCochainCup p S α β ∈ ModPNormCochain p S (m + n) := by
  intro σ hσ; rw [SSet.mem_degenerate_iff] at hσ; rcases hσ with ⟨k, hk, φ, _, τ, rfl⟩
  change α (S.map (frontFace m n).op (S.map φ.op τ)) * β (S.map (backFace m n).op (S.map φ.op τ)) = 0
  have hcomp : ∀ {d : ℕ} (ψ : ⦋d⦌ ⟶ ⦋m + n⦌),
      S.map ψ.op (S.map φ.op τ) = S.map (ψ ≫ φ).op τ := fun ψ => by rw [op_comp, S.map_comp]; rfl
  rw [hcomp, hcomp]
  let mFin : Fin (m + n + 1) := ⟨m, by omega⟩; let v : ℕ := (φ.toOrderHom mFin : ℕ)
  have hv : v ≤ k := Nat.le_of_lt_succ (φ.toOrderHom mFin).2
  by_cases hvm : v < m
  · let ι : ⦋v⦌ ⟶ ⦋k⦌ := SimplexCategory.mkHom ⟨fun i => ⟨i.1, by show i.1 < k + 1; omega⟩, fun _ _ h => h⟩
    let ψ : ⦋m⦌ ⟶ ⦋v⦌ := SimplexCategory.mkHom
      ⟨fun i => ⟨(φ.toOrderHom ⟨i.1, by show i.1 < m + n + 1; omega⟩).1,
        Nat.lt_succ_of_le (φ.toOrderHom.monotone (by change i.1 ≤ m; omega))⟩, fun _ _ h => φ.toOrderHom.monotone h⟩
    have hfac : frontFace m n ≫ φ = ψ ≫ ι := by ext i; rfl
    rw [hfac, op_comp, S.map_comp, types_comp_apply, hα _ ⟨v, hvm, ψ, S.map ι.op τ, rfl⟩, zero_mul]
  · have hkv : k - v < n := by omega
    let ι : ⦋k - v⦌ ⟶ ⦋k⦌ := SimplexCategory.mkHom
      ⟨fun j => ⟨v + j.1, by show v + j.1 < k + 1; have hj : j.1 < k - v + 1 := j.2; omega⟩, fun _ _ h => Nat.add_le_add_left h v⟩
    let ψ : ⦋n⦌ ⟶ ⦋k - v⦌ := SimplexCategory.mkHom
      ⟨fun j => ⟨(φ.toOrderHom ⟨m + j.1, by show m + j.1 < m + n + 1; have hj : j.1 < n + 1 := j.2; omega⟩).1 - v,
        by show _ < k - v + 1
           have h1 : (φ.toOrderHom ⟨m + j.1, by show m + j.1 < m + n + 1; have hj : j.1 < n + 1 := j.2; omega⟩).1 < k + 1 :=
             (φ.toOrderHom _).2; omega⟩,
      fun _ _ h => Nat.sub_le_sub_right (φ.toOrderHom.monotone (Nat.add_le_add_left h m)) v⟩
    have hfac : backFace m n ≫ φ = ψ ≫ ι := by
      ext j; have hj : j.1 < n + 1 := j.2
      have hge : v ≤ (φ.toOrderHom ⟨m + j.1, by show m + j.1 < m + n + 1; omega⟩).1 :=
        φ.toOrderHom.monotone (by change m ≤ m + j.1; omega)
      change (φ.toOrderHom ⟨m + j.1, _⟩).1 = v + ((φ.toOrderHom ⟨m + j.1, _⟩).1 - v); omega
    have hβ0 : β (S.map (backFace m n ≫ φ).op τ) = 0 := by
      rw [hfac, op_comp, S.map_comp, types_comp_apply]; exact hβ _ ⟨k - v, hkv, ψ, S.map ι.op τ, rfl⟩
    rw [hβ0, mul_zero]

lemma modPCochainMap_mem_norm {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ)
    {α : ModPCochain p S₂ n} (hα : α ∈ ModPNormCochain p S₂ n) :
    modPCochainMap p f n α ∈ ModPNormCochain p S₁ n := fun σ ⟨m, hm, φ, τ, hτ⟩ => by
  change α (f.app (op ⦋n⦌) σ) = 0
  have hnat : f.app (op ⦋n⦌) (S₁.map φ.op τ) = S₂.map φ.op (f.app (op ⦋m⦌) τ) :=
    ConcreteCategory.congr_hom (f.naturality φ.op) τ
  rw [← hτ, hnat]; exact hα _ ⟨m, hm, φ, f.app (op ⦋m⦌) τ, rfl⟩

lemma modPCochainCast_mem_norm (S : SSet.{0}) {m n : ℕ} (h : m = n) {α : ModPCochain p S m}
    (hα : α ∈ ModPNormCochain p S m) : modPCochainCast p S h α ∈ ModPNormCochain p S n := by
  subst h; simpa [modPCochainCast_refl] using hα

/-- Coboundary, cup product, and pullback on normalized mod-`p` cochains. -/
def modPNormCoboundary (S : SSet.{0}) (n : ℕ) : ModPNormCochain p S n →ₗ[ZMod p] ModPNormCochain p S (n + 1) :=
  (modPCoboundary p S n).restrict fun _ h => modPCoboundary_mem_norm p S n h

lemma modPNormCoboundary_comp (S : SSet.{0}) (n : ℕ) (α : ModPNormCochain p S n) :
    modPNormCoboundary p S (n + 1) (modPNormCoboundary p S n α) = 0 :=
  Subtype.ext (modPCoboundary_modPCoboundary p S n α.1)

def modPNormCup (S : SSet.{0}) {m n : ℕ} :
    ModPNormCochain p S m →ₗ[ZMod p] ModPNormCochain p S n →ₗ[ZMod p] ModPNormCochain p S (m + n) where
  toFun α :=
    { toFun := fun β => ⟨modPCochainCup p S α.1 β.1, modPCochainCup_mem_norm p S α.2 β.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (by simp)
  map_smul' _ _ := LinearMap.ext fun _ => Subtype.ext (by simp)

def modPNormCochainMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) :
    ModPNormCochain p S₂ n →ₗ[ZMod p] ModPNormCochain p S₁ n :=
  (modPCochainMap p f n).restrict fun _ h => modPCochainMap_mem_norm p f n h

lemma modPNormCochainMap_coboundary {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (α : ModPNormCochain p S₂ n) :
    modPNormCochainMap p f (n + 1) (modPNormCoboundary p S₂ n α) = modPNormCoboundary p S₁ n (modPNormCochainMap p f n α) :=
  Subtype.ext (modPCochainMap_coboundary p f n α.1)

lemma modPNormCochainMap_cup {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {m n : ℕ}
    (α : ModPNormCochain p S₂ m) (β : ModPNormCochain p S₂ n) :
    modPNormCochainMap p f (m + n) (modPNormCup p S₂ α β) =
      modPNormCup p S₁ (modPNormCochainMap p f m α) (modPNormCochainMap p f n β) :=
  Subtype.ext <| funext fun σ => by
    change α.1 (S₂.map (frontFace m n).op (f.app (op ⦋m + n⦌) σ)) *
        β.1 (S₂.map (backFace m n).op (f.app (op ⦋m + n⦌) σ)) =
      α.1 (f.app (op ⦋m⦌) (S₁.map (frontFace m n).op σ)) *
        β.1 (f.app (op ⦋n⦌) (S₁.map (backFace m n).op σ))
    have hf : f.app (op ⦋m⦌) (S₁.map (frontFace m n).op σ) = S₂.map (frontFace m n).op (f.app (op ⦋m + n⦌) σ) :=
      ConcreteCategory.congr_hom (f.naturality (frontFace m n).op) σ
    have hb : f.app (op ⦋n⦌) (S₁.map (backFace m n).op σ) = S₂.map (backFace m n).op (f.app (op ⦋m + n⦌) σ) :=
      ConcreteCategory.congr_hom (f.naturality (backFace m n).op) σ
    rw [hf, hb]

def modPNormCocycles (S : SSet.{0}) (n : ℕ) : Submodule (ZMod p) (ModPNormCochain p S n) :=
  LinearMap.ker (modPNormCoboundary p S n)

def modPNormCoboundaries (S : SSet.{0}) (n : ℕ) : Submodule (ZMod p) (modPNormCocycles p S n) :=
  match n with
  | 0 => ⊥
  | m + 1 => LinearMap.range ((modPNormCoboundary p S m).codRestrict (modPNormCocycles p S (m + 1))
      (modPNormCoboundary_comp p S m))

abbrev ModPNormCohomology (S : SSet.{0}) (n : ℕ) : Type :=
  modPNormCocycles p S n ⧸ modPNormCoboundaries p S n

def modPNormCohomologyMk (S : SSet.{0}) (n : ℕ) : modPNormCocycles p S n →ₗ[ZMod p] ModPNormCohomology p S n :=
  (modPNormCoboundaries p S n).mkQ

def modPNormCohomologyMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) :
    ModPNormCohomology p S₂ n →ₗ[ZMod p] ModPNormCohomology p S₁ n :=
  Submodule.mapQ (modPNormCoboundaries p S₂ n) (modPNormCoboundaries p S₁ n)
    ((modPNormCochainMap p f n).restrict fun α hα => by
      change modPNormCoboundary p S₁ n (modPNormCochainMap p f n α) = 0
      rw [← modPNormCochainMap_coboundary, show modPNormCoboundary p S₂ n α = 0 from hα, map_zero])
    (by cases n with
      | zero => simp [modPNormCoboundaries]
      | succ m => rintro _ ⟨β, rfl⟩; exact ⟨modPNormCochainMap p f m β, Subtype.ext (modPNormCochainMap_coboundary p f m β).symm⟩)

def modPNormToCohomology (S : SSet.{0}) (n : ℕ) : ModPNormCohomology p S n →ₗ[ZMod p] ModPCohomology p S n :=
  Submodule.mapQ (modPNormCoboundaries p S n) (modPCoboundaries p S n)
    { toFun := fun α => ⟨α.1.1, congrArg Subtype.val α.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (by cases n with
      | zero => simp [modPNormCoboundaries, modPCoboundaries]
      | succ m => rintro _ ⟨β, rfl⟩; exact ⟨β.1, rfl⟩)

@[simp] lemma modPNormToCohomology_mk (S : SSet.{0}) (n : ℕ) (α : modPNormCocycles p S n) :
    modPNormToCohomology p S n (modPNormCohomologyMk p S n α) = modPCohomologyMk p S n ⟨α.1.1, congrArg Subtype.val α.2⟩ := rfl

/-! ### 2. Natural Cochain Retraction via `PInfty` and Quasi-Isomorphism -/

private abbrev pCoeffMod (p : ℕ) : ModuleCat.{0} (ZMod p) := ModuleCat.of (ZMod p) (ZMod p)
private abbrev pInftyEnd (p : ℕ) (S : SSet.{0}) (n : ℕ) :
    (S.chainComplex (pCoeffMod p)).X n ⟶ (S.chainComplex (pCoeffMod p)).X n :=
  (S.toNormalizedChainComplex (pCoeffMod p)).f n ≫ (S.fromNormalizedChainComplex (pCoeffMod p)).f n

private def pToChainDual (p : ℕ) (S : SSet.{0}) (n : ℕ) (α : ModPCochain p S n) :
    (S.chainComplex (pCoeffMod p)).X n ⟶ pCoeffMod p :=
  (S.isColimitChainComplexXCofan (pCoeffMod p) n).desc (Cofan.mk (pCoeffMod p) fun σ => α σ • 𝟙 (pCoeffMod p))
private def pOfChainDual (p : ℕ) (S : SSet.{0}) (n : ℕ) (φ : (S.chainComplex (pCoeffMod p)).X n ⟶ pCoeffMod p) :
    ModPCochain p S n :=
  fun σ => (S.ιChainComplex (R := pCoeffMod p) σ ≫ φ).hom (1 : ZMod p)
private lemma pChainComplex_hom_ext (p : ℕ) (S : SSet.{0}) (n : ℕ)
    {f g : (S.chainComplex (pCoeffMod p)).X n ⟶ pCoeffMod p}
    (h : ∀ σ : S _⦋n⦌, S.ιChainComplex (R := pCoeffMod p) σ ≫ f = S.ιChainComplex (R := pCoeffMod p) σ ≫ g) : f = g :=
  (S.isColimitChainComplexXCofan (pCoeffMod p) n).hom_ext fun ⟨σ⟩ => h σ
private lemma pιChainComplex_toChainDual (p : ℕ) (S : SSet.{0}) (n : ℕ) (α : ModPCochain p S n) (σ : S _⦋n⦌) :
    S.ιChainComplex (R := pCoeffMod p) σ ≫ pToChainDual p S n α = α σ • 𝟙 (pCoeffMod p) :=
  (S.isColimitChainComplexXCofan (pCoeffMod p) n).fac (Cofan.mk (pCoeffMod p) fun τ => α τ • 𝟙 (pCoeffMod p)) ⟨σ⟩
private lemma pOfChainDual_toChainDual (p : ℕ) (S : SSet.{0}) (n : ℕ) (α : ModPCochain p S n) :
    pOfChainDual p S n (pToChainDual p S n α) = α := by funext σ; simp [pOfChainDual, pιChainComplex_toChainDual]
private lemma pToChainDual_add (p : ℕ) (S : SSet.{0}) (n : ℕ) (α β : ModPCochain p S n) :
    pToChainDual p S n (α + β) = pToChainDual p S n α + pToChainDual p S n β :=
  pChainComplex_hom_ext p S n fun σ => by
    rw [Preadditive.comp_add, pιChainComplex_toChainDual, pιChainComplex_toChainDual, pιChainComplex_toChainDual, Pi.add_apply, add_smul]
private lemma pToChainDual_smul (p : ℕ) (S : SSet.{0}) (n : ℕ) (c : ZMod p) (α : ModPCochain p S n) :
    pToChainDual p S n (c • α) = c • pToChainDual p S n α :=
  pChainComplex_hom_ext p S n fun σ => by
    rw [Linear.comp_smul, pιChainComplex_toChainDual, pιChainComplex_toChainDual, Pi.smul_apply, smul_eq_mul, mul_smul]
private lemma pCoeffMod_hom_eq_of_one (p : ℕ) {f g : pCoeffMod p ⟶ pCoeffMod p} (h : f.hom 1 = g.hom 1) : f = g := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  rw [show x = x • (1 : ZMod p) by simp, map_smul, map_smul, h]

private lemma pOfChainDual_d (p : ℕ) (S : SSet.{0}) (n : ℕ) (φ : (S.chainComplex (pCoeffMod p)).X n ⟶ pCoeffMod p) :
    pOfChainDual p S (n + 1) ((S.chainComplex (pCoeffMod p)).d (n + 1) n ≫ φ) = modPCoboundary p S n (pOfChainDual p S n φ) := by
  funext σ
  simp only [pOfChainDual, modPCoboundary_apply, SSet.ιChainComplex_d_assoc,
    Preadditive.sum_comp, Preadditive.zsmul_comp, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => by rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Natural cochain retraction `ModPCochain p S n →ₗ[ZMod p] ModPNormCochain p S n` dual to `PInfty`. -/
def modPNormRetract (S : SSet.{0}) (n : ℕ) : ModPCochain p S n →ₗ[ZMod p] ModPNormCochain p S n where
  toFun α :=
    ⟨pOfChainDual p S n (pInftyEnd p S n ≫ pToChainDual p S n α), fun σ hσ => by
      change (S.ιChainComplex (R := pCoeffMod p) σ ≫ (pInftyEnd p S n ≫ pToChainDual p S n α)).hom 1 = 0
      rw [pInftyEnd, ← Category.assoc, ← Category.assoc, SSet.ιChainComplex_toNormalizedChainComplex_f,
        S.ιNormalizedChainComplex_eq_zero σ hσ, zero_comp, zero_comp]; rfl⟩
  map_add' α β := Subtype.ext <| funext fun σ => by simp [pOfChainDual, pToChainDual_add, Preadditive.comp_add]
  map_smul' c α := Subtype.ext <| funext fun σ => by simp [pOfChainDual, pToChainDual_smul]

lemma modPNormRetract_of_norm (S : SSet.{0}) (n : ℕ) (α : ModPNormCochain p S n) :
    modPNormRetract p S n α.1 = α := by
  apply Subtype.ext
  let ψ : (S.normalizedChainComplex (pCoeffMod p)).X n ⟶ pCoeffMod p :=
    (S.isColimitCofanNormalizedChainComplex (pCoeffMod p) n).desc (Cofan.mk (pCoeffMod p) fun x => α.1 x.1 • 𝟙 (pCoeffMod p))
  have hfac : (S.toNormalizedChainComplex (pCoeffMod p)).f n ≫ ψ = pToChainDual p S n α.1 :=
    pChainComplex_hom_ext p S n fun σ => by
      rw [← Category.assoc, SSet.ιChainComplex_toNormalizedChainComplex_f, pιChainComplex_toChainDual]
      by_cases hσ : σ ∈ S.nonDegenerate n
      · exact (S.isColimitCofanNormalizedChainComplex (pCoeffMod p) n).fac _ ⟨σ, hσ⟩
      · have hd : σ ∈ S.degenerate n := by rwa [S.mem_degenerate_iff_notMem_nonDegenerate]
        rw [S.ιNormalizedChainComplex_eq_zero σ hd, zero_comp, α.2 σ hd, zero_smul]
  have hP : pInftyEnd p S n ≫ pToChainDual p S n α.1 = pToChainDual p S n α.1 := by
    rw [← hfac, pInftyEnd, Category.assoc, ← Category.assoc ((S.fromNormalizedChainComplex (pCoeffMod p)).f n),
      S.fromNormalizedChainComplex_f_toNormalizedChainComplex_f, Category.id_comp]
  change pOfChainDual p S n (pInftyEnd p S n ≫ pToChainDual p S n α.1) = α.1
  rw [hP, pOfChainDual_toChainDual]

lemma modPNormRetract_coboundary (S : SSet.{0}) (n : ℕ) (α : ModPCochain p S n) :
    modPNormRetract p S (n + 1) (modPCoboundary p S n α) = modPNormCoboundary p S n (modPNormRetract p S n α) := by
  apply Subtype.ext
  have hd : pToChainDual p S (n + 1) (modPCoboundary p S n α) =
      (S.chainComplex (pCoeffMod p)).d (n + 1) n ≫ pToChainDual p S n α :=
    pChainComplex_hom_ext p S (n + 1) fun σ => by
      have h1 := congrFun (pOfChainDual_d p S n (pToChainDual p S n α)) σ
      rw [pOfChainDual_toChainDual] at h1; rw [pιChainComplex_toChainDual, ← Category.assoc]
      exact pCoeffMod_hom_eq_of_one p (by simpa [pOfChainDual] using h1.symm)
  have hcomm : pInftyEnd p S (n + 1) ≫ (S.chainComplex (pCoeffMod p)).d (n + 1) n =
      (S.chainComplex (pCoeffMod p)).d (n + 1) n ≫ pInftyEnd p S n :=
    (S.toNormalizedChainComplex (pCoeffMod p) ≫ S.fromNormalizedChainComplex (pCoeffMod p)).comm (n + 1) n
  change pOfChainDual p S (n + 1) (pInftyEnd p S (n + 1) ≫ pToChainDual p S (n + 1) (modPCoboundary p S n α)) =
    modPCoboundary p S n (pOfChainDual p S n (pInftyEnd p S n ≫ pToChainDual p S n α))
  rw [hd, ← Category.assoc, hcomm, Category.assoc, pOfChainDual_d]

lemma modPNormRetract_natural {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (α : ModPCochain p S₂ n) :
    modPNormCochainMap p f n (modPNormRetract p S₂ n α) = modPNormRetract p S₁ n (modPCochainMap p f n α) := by
  apply Subtype.ext
  have hmap : pToChainDual p S₁ n (modPCochainMap p f n α) =
      (SSet.chainComplexMap f (pCoeffMod p)).f n ≫ pToChainDual p S₂ n α :=
    pChainComplex_hom_ext p S₁ n fun σ => by
      rw [pιChainComplex_toChainDual, SSet.ι_chainComplexMap_f_assoc, pιChainComplex_toChainDual]; rfl
  have hof : ∀ φ : (S₂.chainComplex (pCoeffMod p)).X n ⟶ pCoeffMod p,
      pOfChainDual p S₁ n ((SSet.chainComplexMap f (pCoeffMod p)).f n ≫ φ) = modPCochainMap p f n (pOfChainDual p S₂ n φ) :=
    fun φ => funext fun σ => by simp [pOfChainDual, SSet.ι_chainComplexMap_f_assoc]; rfl
  change modPCochainMap p f n (pOfChainDual p S₂ n (pInftyEnd p S₂ n ≫ pToChainDual p S₂ n α)) =
    pOfChainDual p S₁ n (pInftyEnd p S₁ n ≫ pToChainDual p S₁ n (modPCochainMap p f n α))
  rw [hmap, ← Category.assoc, ← hof, ← Category.assoc]
  have hnat := HomologicalComplex.congr_hom (SSet.chainComplexMap_PInfty f (pCoeffMod p)) n
  dsimp at hnat
  rw [← S₁.toNormalizedChainComplex_f_fromNormalizedChainComplex_f (pCoeffMod p) n,
      ← S₂.toNormalizedChainComplex_f_fromNormalizedChainComplex_f (pCoeffMod p) n] at hnat
  rw [pInftyEnd, pInftyEnd, hnat]

private lemma modPNormRetract_sub_self_of_cocycle (p : ℕ) (S : SSet.{0}) (n : ℕ) (α : modPCocycles p S n) :
    ⟨(modPNormRetract p S n α.1).1, by
        change modPCoboundary p S n (modPNormRetract p S n α.1).1 = 0
        have := congrArg Subtype.val (modPNormRetract_coboundary p S n α.1)
        rw [show modPCoboundary p S n α.1 = 0 from α.2, map_zero] at this; exact this.symm⟩ - α ∈
      modPCoboundaries p S n := by
  let h := (S.homotopyEquivNormalizedChainComplex (pCoeffMod p)).homotopyHomInvId
  have hcomm : pInftyEnd p S n = dNext n h.hom + prevD n h.hom + 𝟙 ((S.chainComplex (pCoeffMod p)).X n) := h.comm n
  have hzero : (S.chainComplex (pCoeffMod p)).d (n + 1) n ≫ pToChainDual p S n α.1 = 0 :=
    pChainComplex_hom_ext p S (n + 1) fun σ => by
      have h1 := congrFun (pOfChainDual_d p S n (pToChainDual p S n α.1)) σ
      rw [pOfChainDual_toChainDual, show modPCoboundary p S n α.1 = 0 from α.2, Pi.zero_apply] at h1
      rw [comp_zero, ← Category.assoc]; exact pCoeffMod_hom_eq_of_one p (by simpa [pOfChainDual] using h1)
  have hprev : prevD n h.hom ≫ pToChainDual p S n α.1 = 0 := by
    rw [prevD_eq h.hom (show (ComplexShape.down ℕ).Rel (n + 1) n by simp), Category.assoc, hzero, comp_zero]
  cases n with
  | zero =>
    rw [dNext_eq_zero h.hom 0 (by simp), zero_add] at hcomm
    have hEq : pInftyEnd p S 0 ≫ pToChainDual p S 0 α.1 = pToChainDual p S 0 α.1 := by
      rw [hcomm, Preadditive.add_comp, hprev, zero_add, Category.id_comp]
    apply Subtype.ext; change (modPNormRetract p S 0 α.1).1 - α.1 = 0; rw [sub_eq_zero]
    change pOfChainDual p S 0 (pInftyEnd p S 0 ≫ pToChainDual p S 0 α.1) = α.1
    rw [hEq, pOfChainDual_toChainDual]
  | succ m =>
    refine ⟨pOfChainDual p S m (h.hom m (m + 1) ≫ pToChainDual p S (m + 1) α.1), Subtype.ext ?_⟩
    change modPCoboundary p S m (pOfChainDual p S m (h.hom m (m + 1) ≫ pToChainDual p S (m + 1) α.1)) =
      (modPNormRetract p S (m + 1) α.1).1 - α.1
    rw [← pOfChainDual_d, ← Category.assoc]
    have hEq : ((S.chainComplex (pCoeffMod p)).d (m + 1) m ≫ h.hom m (m + 1)) ≫ pToChainDual p S (m + 1) α.1 =
        pInftyEnd p S (m + 1) ≫ pToChainDual p S (m + 1) α.1 - pToChainDual p S (m + 1) α.1 := by
      rw [hcomm, dNext_eq h.hom (show (ComplexShape.down ℕ).Rel (m + 1) m by simp),
        Preadditive.add_comp, Preadditive.add_comp, hprev, add_zero, Category.id_comp, add_sub_cancel_right]
    rw [hEq]; funext σ
    have hα : (S.ιChainComplex (R := pCoeffMod p) σ ≫ pToChainDual p S (m + 1) α.1).hom 1 = α.1 σ :=
      congrFun (pOfChainDual_toChainDual p S (m + 1) α.1) σ
    change (S.ιChainComplex (R := pCoeffMod p) σ ≫ (pInftyEnd p S (m + 1) ≫ pToChainDual p S (m + 1) α.1 -
      pToChainDual p S (m + 1) α.1)).hom 1 = _
    rw [Preadditive.comp_sub, ModuleCat.hom_sub, LinearMap.sub_apply, hα]; rfl

/-- Canonical isomorphism `ModPNormCohomology p S n ≃ₗ[ZMod p] ModPCohomology p S n`. -/
def modPNormCohomologyEquiv (S : SSet.{0}) (n : ℕ) : ModPNormCohomology p S n ≃ₗ[ZMod p] ModPCohomology p S n :=
  LinearEquiv.ofLinearMap (modPNormToCohomology p S n)
    (Submodule.mapQ (modPCoboundaries p S n) (modPNormCoboundaries p S n)
      { toFun := fun α => ⟨modPNormRetract p S n α.1, by
          change modPNormCoboundary p S n (modPNormRetract p S n α.1) = 0
          rw [← modPNormRetract_coboundary, show modPCoboundary p S n α.1 = 0 from α.2, map_zero]⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      (by cases n with
        | zero => simp [modPCoboundaries, modPNormCoboundaries]
        | succ m => rintro _ ⟨β, rfl⟩; exact ⟨modPNormRetract p S m β, Subtype.ext (modPNormRetract_coboundary p S m β).symm⟩))
    (LinearMap.ext fun x => Quotient.inductionOn' x fun α => (Submodule.Quotient.eq _).mpr (modPNormRetract_sub_self_of_cocycle p S n α))
    (LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg (modPNormCohomologyMk p S n) (Subtype.ext (modPNormRetract_of_norm p S n α.1)))

lemma modPNormCohomologyEquiv_natural {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (x : ModPNormCohomology p S₂ n) :
    modPNormCohomologyEquiv p S₁ n (modPNormCohomologyMap p f n x) = modPCohomologyMap p f n (modPNormCohomologyEquiv p S₂ n x) :=
  Quotient.inductionOn' x fun _ => rfl

/-- Cup product on normalized mod-`p` cohomology, transported from `modPCup`. -/
def modPNormCohomologyCup (S : SSet.{0}) {m n : ℕ} :
    ModPNormCohomology p S m →ₗ[ZMod p] ModPNormCohomology p S n →ₗ[ZMod p] ModPNormCohomology p S (m + n) :=
  LinearMap.mk₂ (ZMod p)
    (fun x y => (modPNormCohomologyEquiv p S (m + n)).symm (modPCup p S (modPNormCohomologyEquiv p S m x) (modPNormCohomologyEquiv p S n y)))
    (fun _ _ _ => by simp [map_add]) (fun _ _ _ => by simp [map_smul])
    (fun _ _ _ => by simp [map_add]) (fun _ _ _ => by simp [map_smul])

lemma modPNormCohomologyCup_mk (S : SSet.{0}) {m n : ℕ} (α : modPNormCocycles p S m) (β : modPNormCocycles p S n) :
    modPNormCohomologyCup p S (modPNormCohomologyMk p S m α) (modPNormCohomologyMk p S n β) =
      modPNormCohomologyMk p S (m + n) ⟨modPNormCup p S α.1 β.1, Subtype.ext <| by
        change modPCoboundary p S (m + n) (modPCochainCup p S α.1.1 β.1.1) = 0
        rw [modPCoboundary_modPCochainCup, show modPCoboundary p S m α.1.1 = 0 from congrArg Subtype.val α.2,
          show modPCoboundary p S n β.1.1 = 0 from congrArg Subtype.val β.2]; simp⟩ := by
  apply (modPNormCohomologyEquiv p S (m + n)).injective
  change (modPNormCohomologyEquiv p S (m + n)) ((modPNormCohomologyEquiv p S (m + n)).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  change modPCup p S (modPCohomologyMk p S m ⟨α.1.1, congrArg Subtype.val α.2⟩)
      (modPCohomologyMk p S n ⟨β.1.1, congrArg Subtype.val β.2⟩) =
    modPCohomologyMk p S (m + n) ⟨modPCochainCup p S α.1.1 β.1.1, _⟩
  exact modPCup_mk p S ⟨α.1.1, congrArg Subtype.val α.2⟩ ⟨β.1.1, congrArg Subtype.val β.2⟩

/-- Non-vacuous sanity check: `modPNormCohomologyEquiv` at degree `0` on `Δ[0]`. -/
def modPNormCochains_sanity : ModPNormCohomology 3 Δ[0] 0 ≃ₗ[ZMod 3] ModPCohomology 3 Δ[0] 0 :=
  modPNormCohomologyEquiv 3 Δ[0] 0

end SymmetryPhysics.Topology.GeometricBordism.ModPSerre
