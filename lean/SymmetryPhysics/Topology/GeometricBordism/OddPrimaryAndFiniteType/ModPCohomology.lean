/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Field.ZMod
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2CapProductAbsolute
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEilenbergMacLane

/-!
# Mod-`p` Simplicial Cohomology, Signed Cup Product, and Pair Long Exact Sequence

Develops mod-`p` simplicial and relative cohomology `ModPCohomology p S n` and
`ModPRelCohomology p S A n` as `ZMod p`-vector spaces for any prime `p` (`[Fact (Nat.Prime p)]`):

1. **Absolute mod-`p` cohomology and homotopy invariance:** `ModPCochain`, `modPCoboundary`,
   `ModPCohomology`, `modPCohomologyEquivSimp`, and `modPCohomologyMap_eq_of_homotopy`.
2. **Signed Alexander–Whitney cup product:** `modPCup`, `modPCohomologyOne`, signed Leibniz rule,
   unit laws, and naturality.
3. **Relative mod-`p` cohomology and pair long exact sequence:** `ModPRelCohomology`,
   `modPRelToAbs`, `modPCoboundaryConnect`, `modPPairLES_exact_*`, and `modPRelCohomologyBotEquiv`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.ModPTopology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM

/-! ### 1. Absolute Mod-`p` Simplicial Cohomology and Homotopy Invariance -/

/-- Mod-`p` simplicial `n`-cochains on `S : SSet.{0}`. -/
abbrev ModPCochain (p : ℕ) (S : SSet.{0}) (n : ℕ) : Type := (S _⦋n⦌) → ZMod p

/-- Degree cast on mod-`p` cochains. -/
def modPCochainCast (p : ℕ) (S : SSet.{0}) {m n : ℕ} (h : m = n) :
    ModPCochain p S m ≃ₗ[ZMod p] ModPCochain p S n where
  toFun α σ := α (S.map (simplexCast h).op σ)
  invFun α σ := α (S.map (simplexCast h.symm).op σ)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv α := funext fun σ => by
    change α ((S.map (simplexCast h.symm).op ≫ S.map (simplexCast h).op) σ) = α σ
    rw [← S.map_comp, ← op_comp, simplexCast_comp, simplexCast_refl, op_id, S.map_id]; rfl
  right_inv α := funext fun σ => by
    change α ((S.map (simplexCast h).op ≫ S.map (simplexCast h.symm).op) σ) = α σ
    rw [← S.map_comp, ← op_comp, simplexCast_comp, simplexCast_refl, op_id, S.map_id]; rfl

@[simp] lemma modPCochainCast_refl (p : ℕ) (S : SSet.{0}) (n : ℕ) (α : ModPCochain p S n) :
    modPCochainCast p S (rfl : n = n) α = α :=
  funext fun σ => congrArg α (by rw [simplexCast_refl, op_id, S.map_id]; rfl)

lemma modPCochainCast_trans (p : ℕ) (S : SSet.{0}) {k m n : ℕ} (h₁ : k = m) (h₂ : m = n) (α : ModPCochain p S k) :
    modPCochainCast p S h₂ (modPCochainCast p S h₁ α) = modPCochainCast p S (h₁.trans h₂) α :=
  funext fun σ => congrArg α (by
    change (S.map (simplexCast h₂).op ≫ S.map (simplexCast h₁).op) σ = _
    rw [← S.map_comp, ← op_comp, simplexCast_comp])

/-- Signed mod-`p` simplicial coboundary `δ α (σ) = ∑ i, (-1)^i * α (δ_i σ)`. -/
def modPCoboundary (p : ℕ) (S : SSet.{0}) (n : ℕ) : ModPCochain p S n →ₗ[ZMod p] ModPCochain p S (n + 1) where
  toFun α σ := ∑ i : Fin (n + 2), (-1 : ZMod p) ^ i.val * α (S.δ i σ)
  map_add' _ _ := funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r α := funext fun σ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

@[simp] lemma modPCoboundary_apply (p : ℕ) (S : SSet.{0}) (n : ℕ) (α : ModPCochain p S n) (σ : S _⦋n + 1⦌) :
    modPCoboundary p S n α σ = ∑ i : Fin (n + 2), (-1 : ZMod p) ^ i.val * α (S.δ i σ) := rfl

lemma modPCoboundary_eq_simp (p : ℕ) (S : SSet.{0}) (n : ℕ) (α : ModPCochain p S n) :
    modPCoboundary p S n α = SimplicialEM.coboundary (ZMod p) S n α := by
  funext σ; simp only [modPCoboundary_apply, SimplicialEM.coboundary_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem modPCoboundary_modPCoboundary (p : ℕ) (S : SSet.{0}) (n : ℕ) (α : ModPCochain p S n) :
    modPCoboundary p S (n + 1) (modPCoboundary p S n α) = 0 := by
  rw [modPCoboundary_eq_simp, modPCoboundary_eq_simp]; exact SimplicialEM.coboundary_coboundary (ZMod p) S n α

def modPCochainMap (p : ℕ) {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) :
    ModPCochain p S₂ n →ₗ[ZMod p] ModPCochain p S₁ n where
  toFun α σ := α (f.app (op ⦋n⦌) σ)
  map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma modPCochainMap_coboundary (p : ℕ) {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (α : ModPCochain p S₂ n) :
    modPCochainMap p f (n + 1) (modPCoboundary p S₂ n α) = modPCoboundary p S₁ n (modPCochainMap p f n α) := by
  rw [modPCoboundary_eq_simp, modPCoboundary_eq_simp]
  exact SimplicialEM.cochainMap_coboundary (ZMod p) f n α

def modPCocycles (p : ℕ) (S : SSet.{0}) (n : ℕ) : Submodule (ZMod p) (ModPCochain p S n) :=
  LinearMap.ker (modPCoboundary p S n)

def modPCoboundaries (p : ℕ) (S : SSet.{0}) (n : ℕ) : Submodule (ZMod p) (modPCocycles p S n) :=
  match n with
  | 0 => ⊥
  | k + 1 => LinearMap.range ((modPCoboundary p S k).codRestrict (modPCocycles p S (k + 1)) (modPCoboundary_modPCoboundary p S k))

/-- Mod-`p` simplicial cohomology `H^n(S; 𝔽_p)` as a `ZMod p`-module. -/
def ModPCohomology (p : ℕ) (S : SSet.{0}) (n : ℕ) : Type := modPCocycles p S n ⧸ modPCoboundaries p S n
instance (p : ℕ) (S : SSet.{0}) (n : ℕ) : AddCommGroup (ModPCohomology p S n) := Submodule.Quotient.addCommGroup _
instance (p : ℕ) (S : SSet.{0}) (n : ℕ) : Module (ZMod p) (ModPCohomology p S n) := Submodule.Quotient.module _

def modPCohomologyMk (p : ℕ) (S : SSet.{0}) (n : ℕ) : modPCocycles p S n →ₗ[ZMod p] ModPCohomology p S n :=
  (modPCoboundaries p S n).mkQ

def modPCohomologyCast (p : ℕ) (S : SSet.{0}) {m n : ℕ} (h : m = n) :
    ModPCohomology p S m ≃ₗ[ZMod p] ModPCohomology p S n := by subst h; exact LinearEquiv.refl (ZMod p) _

def modPCohomologyMap (p : ℕ) {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) :
    ModPCohomology p S₂ n →ₗ[ZMod p] ModPCohomology p S₁ n :=
  Submodule.mapQ _ _ ((modPCochainMap p f n).restrict fun α hα => by
      change modPCoboundary p S₁ n (modPCochainMap p f n α) = 0
      rw [← modPCochainMap_coboundary, show modPCoboundary p S₂ n α = 0 from hα, map_zero])
    (by cases n with
      | zero => simp [modPCoboundaries]
      | succ k => rintro _ ⟨β, rfl⟩; exact ⟨modPCochainMap p f k β, Subtype.ext (modPCochainMap_coboundary p f k β).symm⟩)

lemma modPCohomologyMap_id (p : ℕ) (S : SSet.{0}) (n : ℕ) : modPCohomologyMap p (𝟙 S) n = LinearMap.id :=
  LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl

lemma modPCohomologyMap_comp (p : ℕ) {S₁ S₂ S₃ : SSet.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (n : ℕ) :
    modPCohomologyMap p (f ≫ g) n = (modPCohomologyMap p f n).comp (modPCohomologyMap p g n) :=
  LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl

def modPCohomologyEquivOfIso (p : ℕ) {S₁ S₂ : SSet.{0}} (e : S₁ ≅ S₂) (n : ℕ) :
    ModPCohomology p S₂ n ≃ₗ[ZMod p] ModPCohomology p S₁ n :=
  LinearEquiv.ofLinearMap (modPCohomologyMap p e.hom n) (modPCohomologyMap p e.inv n)
    (by rw [← modPCohomologyMap_comp, e.hom_inv_id, modPCohomologyMap_id])
    (by rw [← modPCohomologyMap_comp, e.inv_hom_id, modPCohomologyMap_id])

/-- Additive equivalence `ModPCohomology p S n ≃+ SimpCohomology (ZMod p) S n`. -/
def modPCohomologyEquivSimp (p : ℕ) (S : SSet.{0}) (n : ℕ) :
    ModPCohomology p S n ≃+ SimpCohomology (ZMod p) S n := by
  let toSimp : modPCocycles p S n →+ Cocycles (ZMod p) S n :=
    { toFun := fun α => ⟨α.1, by change SimplicialEM.coboundary (ZMod p) S n α.1 = 0; rw [← modPCoboundary_eq_simp]; exact α.2⟩
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let fromSimp : Cocycles (ZMod p) S n →+ modPCocycles p S n :=
    { toFun := fun α => ⟨α.1, by change modPCoboundary p S n α.1 = 0; rw [modPCoboundary_eq_simp]; exact α.2⟩
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let fwd : ModPCohomology p S n →+ SimpCohomology (ZMod p) S n :=
    QuotientAddGroup.lift (modPCoboundaries p S n).toAddSubgroup ((simpCohomologyMk (ZMod p) S n).comp toSimp) (by
      intro α hα; change simpCohomologyMk (ZMod p) S n (toSimp α) = 0
      cases n with
      | zero => have h0 : α = 0 := hα; rw [h0, map_zero, map_zero]
      | succ k =>
        rcases hα with ⟨β, hβ⟩
        exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨β, Subtype.ext (by
          change SimplicialEM.coboundary (ZMod p) S k β = α.1; rw [← modPCoboundary_eq_simp]; exact congrArg Subtype.val hβ)⟩)
  let bwd : SimpCohomology (ZMod p) S n →+ ModPCohomology p S n :=
    QuotientAddGroup.lift (Coboundaries (ZMod p) S n) ((modPCohomologyMk p S n).toAddMonoidHom.comp fromSimp) (by
      intro α hα; change modPCohomologyMk p S n (fromSimp α) = 0
      cases n with
      | zero => have h0 : α = 0 := hα; rw [h0, map_zero, map_zero]
      | succ k =>
        rcases hα with ⟨β, hβ⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨β, Subtype.ext (by
          change modPCoboundary p S k β = α.1; rw [modPCoboundary_eq_simp]; exact congrArg Subtype.val hβ)⟩)
  exact { toFun := fwd, invFun := bwd, map_add' := fwd.map_add
          left_inv := fun x => Quotient.inductionOn' x fun _ => rfl
          right_inv := fun x => Quotient.inductionOn' x fun _ => rfl }

/-- Homotopy invariance of mod-`p` simplicial cohomology. -/
theorem modPCohomologyMap_eq_of_homotopy (p : ℕ) {S T : SSet.{0}} {f g : S ⟶ T}
    (H : SSet.Homotopy f g) (n : ℕ) :
    modPCohomologyMap p f n = modPCohomologyMap p g n := by
  refine LinearMap.ext fun x => Quotient.inductionOn' x fun c => ?_
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _; rw [Submodule.Quotient.eq]
  cases n with
  | zero =>
    rw [modPCoboundaries, Submodule.mem_bot]; apply Subtype.ext; funext σ
    change c.1 (f.app (op ⦋0⦌) σ) - c.1 (g.app (op ⦋0⦌) σ) = 0
    let τ : (S ⊗ Δ[1]) _⦋1⦌ := (S.σ 0 σ, SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌))
    have hd := congrFun (by rw [← modPCochainMap_coboundary, show modPCoboundary p T 0 c.1 = 0 from c.2, map_zero] :
      modPCoboundary p (S ⊗ Δ[1]) 0 (modPCochainMap p H.h 0 c.1) = 0) τ
    rw [modPCoboundary_apply, Fin.sum_univ_two] at hd
    have hδ0 : (S ⊗ Δ[1]).δ 0 τ = (SSet.ι₁ (X := S)).app (op ⦋0⦌) σ := by
      refine Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
      exact ConcreteCategory.congr_hom (S.δ_comp_σ_self (i := (0 : Fin 1))) σ
    have hδ1 : (S ⊗ Δ[1]).δ 1 τ = (SSet.ι₀ (X := S)).app (op ⦋0⦌) σ := by
      refine Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
      exact ConcreteCategory.congr_hom (S.δ_comp_σ_succ (i := (0 : Fin 1))) σ
    have hf0 : H.h.app (op ⦋0⦌) ((SSet.ι₀ (X := S)).app (op ⦋0⦌) σ) = f.app (op ⦋0⦌) σ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ (op ⦋0⦌)) σ
    have hg0 : H.h.app (op ⦋0⦌) ((SSet.ι₁ (X := S)).app (op ⦋0⦌) σ) = g.app (op ⦋0⦌) σ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ (op ⦋0⦌)) σ
    simp only [modPCochainMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, pow_zero, one_mul,
      Fin.val_one, pow_one, neg_one_mul, hδ0, hδ1, hf0, hg0, Pi.zero_apply] at hd
    linear_combination -hd
  | succ m =>
    let η : ModPCochain p (S ⊗ Δ[1]) (m + 1) := modPCochainMap p H.h (m + 1) c.1
    refine ⟨-(prismHomotopy (ZMod p) S m η), Subtype.ext ?_⟩
    have hid := prismHomotopy_identity (ZMod p) S m η
    rw [← modPCoboundary_eq_simp, ← modPCoboundary_eq_simp] at hid
    have hdη : modPCoboundary p (S ⊗ Δ[1]) (m + 1) η = 0 := by
      rw [← modPCochainMap_coboundary, show modPCoboundary p T (m + 1) c.1 = 0 from c.2, map_zero]
    rw [hdη, map_zero, add_zero] at hid
    have h1 : SimplicialEM.cochainMap (ZMod p) SSet.ι₁ (m + 1) η = modPCochainMap p g (m + 1) c.1 := by rw [← H.h₁]; rfl
    have h0 : SimplicialEM.cochainMap (ZMod p) SSet.ι₀ (m + 1) η = modPCochainMap p f (m + 1) c.1 := by rw [← H.h₀]; rfl
    rw [h1, h0] at hid
    change modPCoboundary p S m (-(prismHomotopy (ZMod p) S m η)) = modPCochainMap p f (m + 1) c.1 - modPCochainMap p g (m + 1) c.1
    rw [map_neg, hid, neg_sub]

/-! ### 2. Signed Alexander–Whitney Cup Product -/

def modPCochainOne (p : ℕ) (S : SSet.{0}) : ModPCochain p S 0 := fun _ => 1

lemma modPCoboundary_one (p : ℕ) (S : SSet.{0}) : modPCoboundary p S 0 (modPCochainOne p S) = 0 := by
  funext σ; simp [modPCoboundary_apply, modPCochainOne, Fin.sum_univ_two]

def modPCohomologyOne (p : ℕ) (S : SSet.{0}) : ModPCohomology p S 0 :=
  modPCohomologyMk p S 0 ⟨modPCochainOne p S, modPCoboundary_one p S⟩

/-- Evaluation of a `0`-cohomology class at a basepoint vertex `s₀ : S _⦋0⦌`. -/
def modPEvalAtBasepoint (p : ℕ) {S : SSet.{0}} (s₀ : S _⦋0⦌) : ModPCohomology p S 0 →ₗ[ZMod p] ZMod p :=
  Submodule.liftQ (modPCoboundaries p S 0)
    { toFun := fun α => α.1 s₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (by simp [modPCoboundaries])

/-- Signed Alexander–Whitney cup product on mod-`p` cochains. -/
def modPCochainCup (p : ℕ) (S : SSet.{0}) {m n : ℕ} :
    ModPCochain p S m →ₗ[ZMod p] ModPCochain p S n →ₗ[ZMod p] ModPCochain p S (m + n) :=
  LinearMap.mk₂ (ZMod p) (fun α β σ => α (S.map (frontFace m n).op σ) * β (S.map (backFace m n).op σ))
    (fun _ _ _ => funext fun _ => add_mul _ _ _) (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => funext fun _ => mul_add _ _ _) (fun _ _ _ => funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma modPCoboundary_modPCochainCup (p : ℕ) (S : SSet.{0}) {m n : ℕ} (α : ModPCochain p S m) (β : ModPCochain p S n) :
    modPCoboundary p S (m + n) (modPCochainCup p S α β) =
      modPCochainCast p S (Nat.add_right_comm m 1 n) (modPCochainCup p S (modPCoboundary p S m α) β) +
      (-1 : ZMod p) ^ m • modPCochainCup p S α (modPCoboundary p S n β) := by
  funext σ
  have hmap : ∀ {k l r : ℕ} (u : ⦋k⦌ ⟶ ⦋l⦌) (v : ⦋l⦌ ⟶ ⦋r⦌) (τ : S _⦋r⦌),
      S.map u.op (S.map v.op τ) = S.map (u ≫ v).op τ := fun u v τ => by rw [op_comp, Functor.map_comp]; rfl
  have hδ : ∀ {l : ℕ} (i : Fin (l + 2)) (τ : S _⦋l + 1⦌), S.δ i τ = S.map (SimplexCategory.δ i).op τ := fun _ _ => rfl
  change (∑ i : Fin (m + n + 2), (-1 : ZMod p) ^ i.val *
      (α (S.map (frontFace m n).op (S.δ i σ)) * β (S.map (backFace m n).op (S.δ i σ)))) =
    (∑ i : Fin (m + 2), (-1 : ZMod p) ^ i.val *
      α (S.δ i (S.map (frontFace (m + 1) n).op (S.map (simplexCast (Nat.add_right_comm m 1 n)).op σ)))) *
      β (S.map (backFace (m + 1) n).op (S.map (simplexCast (Nat.add_right_comm m 1 n)).op σ)) +
    (-1 : ZMod p) ^ m * (α (S.map (frontFace m (n + 1)).op σ) *
      ∑ j : Fin (n + 2), (-1 : ZMod p) ^ j.val * β (S.δ j (S.map (backFace m (n + 1)).op σ)))
  simp only [Finset.sum_mul, Finset.mul_sum]
  let e : Fin ((m + 1) + (n + 1)) ≃ Fin (m + n + 2) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  conv_rhs => lhs; rw [Fin.sum_univ_castSucc]
  conv_rhs => rhs; rw [Fin.sum_univ_succ]
  have hS1 : (∑ i : Fin (m + 1), (-1 : ZMod p) ^ ((e (Fin.castAdd (n + 1) i) : Fin (m + n + 2)) : ℕ) *
      (α (S.map (frontFace m n).op (S.δ (e (Fin.castAdd (n + 1) i)) σ)) *
       β (S.map (backFace m n).op (S.δ (e (Fin.castAdd (n + 1) i)) σ)))) =
      ∑ i : Fin (m + 1), (-1 : ZMod p) ^ (i.castSucc : ℕ) *
        α (S.δ i.castSucc (S.map (frontFace (m + 1) n).op (S.map (simplexCast (Nat.add_right_comm m 1 n)).op σ))) *
        β (S.map (backFace (m + 1) n).op (S.map (simplexCast (Nat.add_right_comm m 1 n)).op σ)) :=
    Finset.sum_congr rfl fun i _ => by
      have he : e (Fin.castAdd (n + 1) i) = ⟨i.1, by omega⟩ := Fin.ext rfl
      rw [he, hδ, hδ, hmap, hmap, hmap, hmap, hmap, Category.assoc, frontFace_comp_δ_le m n i,
        backFace_comp_δ_le m n i, Fin.val_castSucc, mul_assoc]
  have hS2 : (∑ j : Fin (n + 1), (-1 : ZMod p) ^ ((e (Fin.natAdd (m + 1) j) : Fin (m + n + 2)) : ℕ) *
      (α (S.map (frontFace m n).op (S.δ (e (Fin.natAdd (m + 1) j)) σ)) *
       β (S.map (backFace m n).op (S.δ (e (Fin.natAdd (m + 1) j)) σ)))) =
      ∑ j : Fin (n + 1), (-1 : ZMod p) ^ m *
        (α (S.map (frontFace m (n + 1)).op σ) *
          ((-1 : ZMod p) ^ (j.succ : ℕ) * β (S.δ j.succ (S.map (backFace m (n + 1)).op σ)))) :=
    Finset.sum_congr rfl fun j _ => by
      have he : e (Fin.natAdd (m + 1) j) = ⟨m + 1 + j.1, by omega⟩ := Fin.ext rfl
      rw [he, hδ, hδ, hmap, hmap, hmap, frontFace_comp_δ_gt m n j, backFace_comp_δ_gt m n j]
      simp only [Fin.val_succ]; rw [show m + 1 + j.1 = m + (j.1 + 1) by omega, pow_add]; ring
  have hmidF : S.δ (Fin.last (m + 1)) (S.map (frontFace (m + 1) n).op (S.map (simplexCast (Nat.add_right_comm m 1 n)).op σ)) =
      S.map (frontFace m (n + 1)).op σ := by rw [hδ, hmap, hmap, Category.assoc, δ_last_comp_frontFace]
  have hmidB : S.map (backFace (m + 1) n).op (S.map (simplexCast (Nat.add_right_comm m 1 n)).op σ) =
      S.δ (0 : Fin (n + 2)) (S.map (backFace m (n + 1)).op σ) := by rw [hδ, hmap, hmap, backFace_eq_δ_zero_comp_backFace]
  rw [hS1, hS2, hmidF, hmidB, Fin.val_last, Fin.val_zero, pow_zero, one_mul, pow_succ]; ring

private lemma modPCup_cocycles_mem (p : ℕ) (S : SSet.{0}) {m n : ℕ} (α : modPCocycles p S m) (β : modPCocycles p S n) :
    modPCochainCup p S α.1 β.1 ∈ modPCocycles p S (m + n) := by
  change modPCoboundary p S (m + n) (modPCochainCup p S α.1 β.1) = 0
  rw [modPCoboundary_modPCochainCup, show modPCoboundary p S m α.1 = 0 from α.2, show modPCoboundary p S n β.1 = 0 from β.2]
  funext σ; simp [modPCochainCup, modPCochainCast]

private def modPCupRight (p : ℕ) (S : SSet.{0}) {m n : ℕ} (α : modPCocycles p S m) :
    ModPCohomology p S n →ₗ[ZMod p] ModPCohomology p S (m + n) :=
  Submodule.liftQ (modPCoboundaries p S n)
    { toFun := fun β => modPCohomologyMk p S (m + n) ⟨modPCochainCup p S α.1 β.1, modPCup_cocycles_mem p S α β⟩
      map_add' := fun _ _ => congrArg (modPCohomologyMk p S (m + n)) (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ => congrArg (modPCohomologyMk p S (m + n)) (Subtype.ext (map_smul _ _ _)) }
    (by cases n with
      | zero => simp [modPCoboundaries]
      | succ n' =>
        rintro _ ⟨η, rfl⟩; refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(-1 : ZMod p) ^ m • modPCochainCup p S α.1 η, Subtype.ext ?_⟩
        change modPCoboundary p S (m + n') ((-1 : ZMod p) ^ m • modPCochainCup p S α.1 η) = modPCochainCup p S α.1 (modPCoboundary p S n' η)
        rw [map_smul, modPCoboundary_modPCochainCup, show modPCoboundary p S m α.1 = 0 from α.2]
        funext σ; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, modPCochainCup, modPCochainCast,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply, Pi.zero_apply, zero_mul, zero_add]
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num)

/-- Mod-`p` cohomology cup product `H^m(S; 𝔽_p) →ₗ H^n(S; 𝔽_p) →ₗ H^{m+n}(S; 𝔽_p)`. -/
def modPCup (p : ℕ) (S : SSet.{0}) {m n : ℕ} :
    ModPCohomology p S m →ₗ[ZMod p] ModPCohomology p S n →ₗ[ZMod p] ModPCohomology p S (m + n) :=
  Submodule.liftQ (modPCoboundaries p S m)
    { toFun := modPCupRight p S
      map_add' := fun _ _ => LinearMap.ext fun y => Quotient.inductionOn' y fun _ =>
        congrArg (modPCohomologyMk p S (m + n)) (Subtype.ext (by simp [map_add]))
      map_smul' := fun _ _ => LinearMap.ext fun y => Quotient.inductionOn' y fun _ =>
        congrArg (modPCohomologyMk p S (m + n)) (Subtype.ext (by simp [map_smul])) }
    (by cases m with
      | zero => simp [modPCoboundaries]
      | succ m' =>
        rintro _ ⟨ξ, rfl⟩; rw [LinearMap.mem_ker]; refine LinearMap.ext fun y => Quotient.inductionOn' y fun β => ?_
        have hEq : (m' + 1) + n = (m' + n) + 1 := Nat.add_right_comm m' 1 n
        apply (modPCohomologyCast p S hEq).injective
        change modPCohomologyCast p S hEq (modPCohomologyMk p S (m' + 1 + n) ⟨modPCochainCup p S (modPCoboundary p S m' ξ) β.1, _⟩) =
          modPCohomologyCast p S hEq 0
        rw [map_zero]
        have hmk : ∀ {a b : ℕ} (h : a = b) (u : modPCocycles p S a) (v : modPCocycles p S b),
            modPCochainCast p S h u.1 = v.1 → modPCohomologyCast p S h (modPCohomologyMk p S a u) = modPCohomologyMk p S b v := by
          rintro _ _ rfl _ _ huv; exact congrArg (modPCohomologyMk p S _) (Subtype.ext (by
            simpa [modPCochainCast, simplexCast_refl, op_id, S.map_id] using huv))
        have hleib := modPCoboundary_modPCochainCup p S ξ β.1
        rw [show modPCoboundary p S n β.1 = 0 from β.2, map_zero, smul_zero, add_zero] at hleib
        rw [hmk hEq _ ⟨modPCoboundary p S (m' + n) (modPCochainCup p S ξ β.1), modPCoboundary_modPCoboundary p S _ _⟩ hleib.symm]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨modPCochainCup p S ξ β.1, rfl⟩)

lemma modPCup_mk (p : ℕ) (S : SSet.{0}) {m n : ℕ} (α : modPCocycles p S m) (β : modPCocycles p S n) :
    modPCup p S (modPCohomologyMk p S m α) (modPCohomologyMk p S n β) =
      modPCohomologyMk p S (m + n) ⟨modPCochainCup p S α.1 β.1, modPCup_cocycles_mem p S α β⟩ := rfl

lemma modPCohomologyMap_cup (p : ℕ) {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {m n : ℕ}
    (x : ModPCohomology p S₂ m) (y : ModPCohomology p S₂ n) :
    modPCohomologyMap p f (m + n) (modPCup p S₂ x y) = modPCup p S₁ (modPCohomologyMap p f m x) (modPCohomologyMap p f n y) :=
  Quotient.inductionOn₂' x y fun α β => congrArg (modPCohomologyMk p S₁ (m + n)) (Subtype.ext (funext fun σ =>
    congrArg₂ (· * ·) (congrArg α.1 (ConcreteCategory.congr_hom (f.naturality (frontFace m n).op) σ).symm)
      (congrArg β.1 (ConcreteCategory.congr_hom (f.naturality (backFace m n).op) σ).symm)))

lemma modPCup_one_left (p : ℕ) (S : SSet.{0}) {n : ℕ} (x : ModPCohomology p S n) :
    modPCohomologyCast p S (Nat.zero_add n) (modPCup p S (modPCohomologyOne p S) x) = x :=
  Quotient.inductionOn' x fun α => by
    change modPCohomologyCast p S (Nat.zero_add n) (modPCohomologyMk p S (0 + n) _) = modPCohomologyMk p S n α
    have hback : backFace 0 n = simplexCast (Nat.zero_add n).symm := by ext i; exact Nat.zero_add i.1
    have hmk : ∀ {a b : ℕ} (h : a = b) (u : modPCocycles p S a) (v : modPCocycles p S b),
        modPCochainCast p S h u.1 = v.1 → modPCohomologyCast p S h (modPCohomologyMk p S a u) = modPCohomologyMk p S b v := by
      rintro _ _ rfl _ _ huv; exact congrArg (modPCohomologyMk p S _) (Subtype.ext (by simpa using huv))
    refine hmk (Nat.zero_add n) _ α (funext fun σ => ?_)
    change (1 : ZMod p) * α.1 (S.map (backFace 0 n).op (S.map (simplexCast (Nat.zero_add n)).op σ)) = α.1 σ
    rw [one_mul, hback, ← types_comp_apply (S.map _), ← S.map_comp, ← op_comp, simplexCast_comp, simplexCast_refl, op_id, S.map_id]; rfl

lemma modPCup_one_right (p : ℕ) (S : SSet.{0}) {n : ℕ} (x : ModPCohomology p S n) :
    modPCup p S x (modPCohomologyOne p S) = x :=
  Quotient.inductionOn' x fun α => congrArg (modPCohomologyMk p S n) (Subtype.ext (funext fun σ => by
    change α.1 (S.map (frontFace n 0).op σ) * 1 = α.1 σ
    rw [mul_one, show frontFace n 0 = 𝟙 ⦋n⦌ from by ext i; rfl, op_id, S.map_id (op ⦋n⦌)]; rfl))

/-! ### 3. Relative Mod-`p` Cohomology and Pair Long Exact Sequence -/

def modPRelCochains (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule (ZMod p) (ModPCochain p S n) :=
  LinearMap.ker (modPCochainMap p A.ι n)

lemma modPRelCochains_mem_iff (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) {n : ℕ} (α : ModPCochain p S n) :
    α ∈ modPRelCochains p S A n ↔ ∀ (σ : S _⦋n⦌), σ ∈ A.obj (op ⦋n⦌) → α σ = 0 :=
  ⟨fun h σ hσ => congrFun h ⟨σ, hσ⟩, fun h => funext fun ⟨σ, hσ⟩ => h σ hσ⟩

lemma modPCoboundary_mem_relCochains (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) {n : ℕ} {α : ModPCochain p S n}
    (hα : α ∈ modPRelCochains p S A n) : modPCoboundary p S n α ∈ modPRelCochains p S A (n + 1) := by
  change modPCochainMap p A.ι (n + 1) (modPCoboundary p S n α) = 0
  rw [modPCochainMap_coboundary, show modPCochainMap p A.ι n α = 0 from hα, map_zero]

def modPRelCocycles (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule (ZMod p) (ModPCochain p S n) :=
  modPRelCochains p S A n ⊓ modPCocycles p S n

def modPRelCoboundaries (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule (ZMod p) (modPRelCocycles p S A n) :=
  match n with
  | 0 => ⊥
  | k + 1 => LinearMap.range (((modPCoboundary p S k).comp (modPRelCochains p S A k).subtype).codRestrict
      (modPRelCocycles p S A (k + 1)) fun β => ⟨modPCoboundary_mem_relCochains p S A β.2, modPCoboundary_modPCoboundary p S k β.1⟩)

def ModPRelCohomology (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Type :=
  modPRelCocycles p S A n ⧸ modPRelCoboundaries p S A n
instance (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : AddCommGroup (ModPRelCohomology p S A n) := Submodule.Quotient.addCommGroup _
instance (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Module (ZMod p) (ModPRelCohomology p S A n) := Submodule.Quotient.module _

def modPRelCohomologyMk (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    modPRelCocycles p S A n →ₗ[ZMod p] ModPRelCohomology p S A n := (modPRelCoboundaries p S A n).mkQ

def modPRelCohomologyMap (p : ℕ) {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ) :
    ModPRelCohomology p S₂ A₂ n →ₗ[ZMod p] ModPRelCohomology p S₁ A₁ n :=
  Submodule.mapQ _ _ ((modPCochainMap p f n).restrict fun α hα =>
      ⟨(modPRelCochains_mem_iff p S₁ A₁ _).mpr fun σ hσ => (modPRelCochains_mem_iff p S₂ A₂ α).mp hα.1 _ (hf _ σ hσ),
        by change modPCoboundary p S₁ n (modPCochainMap p f n α) = 0
           rw [← modPCochainMap_coboundary, show modPCoboundary p S₂ n α = 0 from hα.2, map_zero]⟩)
    (by cases n with
      | zero => simp [modPRelCoboundaries]
      | succ k =>
        rintro _ ⟨β, rfl⟩
        exact ⟨⟨modPCochainMap p f k β.1, (modPRelCochains_mem_iff p S₁ A₁ _).mpr fun σ hσ =>
          (modPRelCochains_mem_iff p S₂ A₂ β.1).mp β.2 _ (hf _ σ hσ)⟩, Subtype.ext (modPCochainMap_coboundary p f k β.1).symm⟩)

/-- Canonical map `H^n(S, A; 𝔽_p) →ₗ H^n(S; 𝔽_p)`. -/
def modPRelToAbs (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    ModPRelCohomology p S A n →ₗ[ZMod p] ModPCohomology p S n :=
  Submodule.mapQ _ _ { toFun := fun α => ⟨α.1, α.2.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (by cases n with
      | zero => simp [modPRelCoboundaries, modPCoboundaries]
      | succ k => rintro _ ⟨β, rfl⟩; exact ⟨β.1, rfl⟩)

/-- Equivalence `ModPRelCohomology p S ⊥ n ≃ₗ[ZMod p] ModPCohomology p S n`. -/
def modPRelCohomologyBotEquiv (p : ℕ) (S : SSet.{0}) (n : ℕ) :
    ModPRelCohomology p S ⊥ n ≃ₗ[ZMod p] ModPCohomology p S n := by
  let eZ : modPRelCocycles p S ⊥ n ≃ₗ[ZMod p] modPCocycles p S n :=
    { toFun := fun α => ⟨α.1, α.2.2⟩
      invFun := fun α => ⟨α.1, (modPRelCochains_mem_iff p S ⊥ _).mpr fun _ h => False.elim h, α.2⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine Submodule.Quotient.equiv _ _ eZ ?_
  ext ⟨α, hα⟩; cases n with
  | zero => simp [modPRelCoboundaries, modPCoboundaries]
  | succ k =>
    simp only [Submodule.mem_map, modPRelCoboundaries, modPCoboundaries, LinearMap.mem_range]
    exact ⟨fun ⟨_, ⟨β, rfl⟩, h⟩ => ⟨β.1, Subtype.ext (congrArg Subtype.val h)⟩,
      fun ⟨β, hβ⟩ => ⟨_, ⟨⟨β, (modPRelCochains_mem_iff p S ⊥ _).mpr fun _ h => False.elim h⟩, rfl⟩, Subtype.ext (congrArg Subtype.val hβ)⟩⟩

private def modPExtendZero (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    ModPCochain p (A : SSet.{0}) n →ₗ[ZMod p] ModPCochain p S n where
  toFun α σ := if h : σ ∈ A.obj (op ⦋n⦌) then α ⟨σ, h⟩ else 0
  map_add' _ _ := funext fun σ => by by_cases h : σ ∈ A.obj (op ⦋n⦌) <;> simp [h]; rfl
  map_smul' _ _ := funext fun σ => by by_cases h : σ ∈ A.obj (op ⦋n⦌) <;> simp [h]; rfl

private lemma modPCochainMap_extendZero (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ)
    (α : ModPCochain p (A : SSet.{0}) n) :
    modPCochainMap p A.ι n (modPExtendZero p S A n α) = α :=
  funext fun ⟨_, hσ⟩ => dif_pos hσ

/-- Connecting homomorphism `δ : H^n(A; 𝔽_p) →ₗ H^{n+1}(S, A; 𝔽_p)`. -/
def modPCoboundaryConnect (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    ModPCohomology p (A : SSet.{0}) n →ₗ[ZMod p] ModPRelCohomology p S A (n + 1) :=
  Submodule.liftQ _
    { toFun := fun α => modPRelCohomologyMk p S A (n + 1) ⟨modPCoboundary p S n (modPExtendZero p S A n α.1),
        by change modPCochainMap p A.ι (n + 1) _ = 0
           rw [modPCochainMap_coboundary, modPCochainMap_extendZero]; exact α.2,
        modPCoboundary_modPCoboundary p S n _⟩
      map_add' := fun _ _ => congrArg (modPRelCohomologyMk p S A (n + 1)) (Subtype.ext (by simp [map_add]))
      map_smul' := fun _ _ => congrArg (modPRelCohomologyMk p S A (n + 1)) (Subtype.ext (by simp [map_smul])) }
    (by cases n with
      | zero => simp [modPCoboundaries]
      | succ k =>
        rintro _ ⟨β, rfl⟩
        have hrel : modPExtendZero p S A (k + 1) (modPCoboundary p (A : SSet.{0}) k β) -
            modPCoboundary p S k (modPExtendZero p S A k β) ∈ modPRelCochains p S A (k + 1) := by
          change modPCochainMap p A.ι (k + 1) (_ - _) = 0
          rw [map_sub, modPCochainMap_extendZero, modPCochainMap_coboundary, modPCochainMap_extendZero, sub_self]
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hrel⟩, Subtype.ext ?_⟩
        change modPCoboundary p S (k + 1) (_ - _) = _; rw [map_sub, modPCoboundary_modPCoboundary, sub_zero]; rfl)

theorem modPPairLES_exact_abs (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (modPCohomologyMap p A.ι n) = LinearMap.range (modPRelToAbs p S A n) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; refine Quotient.inductionOn' x fun α => ?_; constructor
  · intro h0; cases n with
    | zero =>
      have hrel : α.1 ∈ modPRelCochains p S A 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp h0)
      exact ⟨modPRelCohomologyMk p S A 0 ⟨α.1, hrel, α.2⟩, rfl⟩
    | succ k =>
      rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨β, hβ⟩
      have hβ' : modPCoboundary p (A : SSet.{0}) k β = modPCochainMap p A.ι (k + 1) α.1 := congrArg Subtype.val hβ
      let η := α.1 - modPCoboundary p S k (modPExtendZero p S A k β)
      have hη_rel : η ∈ modPRelCochains p S A (k + 1) := by
        change modPCochainMap p A.ι (k + 1) (α.1 - _) = 0
        rw [map_sub, modPCochainMap_coboundary, modPCochainMap_extendZero, hβ', sub_self]
      have hη_coc : modPCoboundary p S (k + 1) η = 0 := by
        rw [map_sub, show modPCoboundary p S (k + 1) α.1 = 0 from α.2, modPCoboundary_modPCoboundary, sub_zero]
      refine ⟨modPRelCohomologyMk p S A (k + 1) ⟨η, hη_rel, hη_coc⟩, ?_⟩
      change modPCohomologyMk p S (k + 1) ⟨η, hη_coc⟩ = modPCohomologyMk p S (k + 1) α
      rw [← sub_eq_zero, ← map_sub]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨-(modPExtendZero p S A k β), Subtype.ext (by
        change modPCoboundary p S k (-(modPExtendZero p S A k β)) = η - α.1; simp [η])⟩
  · rintro ⟨u, hu⟩; refine Quotient.inductionOn' u (fun β hβ => ?_) hu
    rw [← hβ]; change modPCohomologyMk p (A : SSet.{0}) n _ = 0
    exact (congrArg (modPCohomologyMk p (A : SSet.{0}) n) (Subtype.ext (show modPCochainMap p A.ι n β.1 = 0 from β.2.1))).trans (map_zero _)

theorem modPPairLES_exact_sub (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (modPCoboundaryConnect p S A n) = LinearMap.range (modPCohomologyMap p A.ι n) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; refine Quotient.inductionOn' x fun α => ?_; constructor
  · intro h0; rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨β, hβ⟩
    have hβ' : modPCoboundary p S n β.1 = modPCoboundary p S n (modPExtendZero p S A n α.1) := congrArg Subtype.val hβ
    let γ := modPExtendZero p S A n α.1 - β.1
    have hγ : modPCoboundary p S n γ = 0 := by rw [map_sub, hβ', sub_self]
    refine ⟨modPCohomologyMk p S n ⟨γ, hγ⟩, congrArg (modPCohomologyMk p (A : SSet.{0}) n) (Subtype.ext ?_)⟩
    change modPCochainMap p A.ι n (modPExtendZero p S A n α.1 - β.1) = α.1
    rw [map_sub, modPCochainMap_extendZero, show modPCochainMap p A.ι n β.1 = 0 from β.2, sub_zero]
  · rintro ⟨u, hu⟩; refine Quotient.inductionOn' u (fun γ hγ => ?_) hu
    rw [← hγ]; change modPRelCohomologyMk p S A (n + 1) _ = 0
    have hrel : modPExtendZero p S A n (modPCochainMap p A.ι n γ.1) - γ.1 ∈ modPRelCochains p S A n := by
      change modPCochainMap p A.ι n (_ - _) = 0; rw [map_sub, modPCochainMap_extendZero, sub_self]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hrel⟩, Subtype.ext (by
      change modPCoboundary p S n (_ - γ.1) = _; rw [map_sub, show modPCoboundary p S n γ.1 = 0 from γ.2, sub_zero]; rfl)⟩

theorem modPPairLES_exact_rel (p : ℕ) (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (modPRelToAbs p S A (n + 1)) = LinearMap.range (modPCoboundaryConnect p S A n) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; refine Quotient.inductionOn' x fun α => ?_; constructor
  · intro h0; rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨β, hβ⟩
    have hβ' : modPCoboundary p S n β = α.1 := congrArg Subtype.val hβ
    have hβA : modPCoboundary p (A : SSet.{0}) n (modPCochainMap p A.ι n β) = 0 := by
      rw [← modPCochainMap_coboundary, hβ']; exact α.2.1
    refine ⟨modPCohomologyMk p (A : SSet.{0}) n ⟨modPCochainMap p A.ι n β, hβA⟩, ?_⟩
    change modPRelCohomologyMk p S A (n + 1) _ = modPRelCohomologyMk p S A (n + 1) α
    rw [← sub_eq_zero, ← map_sub]
    have hrel : modPExtendZero p S A n (modPCochainMap p A.ι n β) - β ∈ modPRelCochains p S A n := by
      change modPCochainMap p A.ι n (_ - _) = 0; rw [map_sub, modPCochainMap_extendZero, sub_self]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hrel⟩, Subtype.ext (by
      change modPCoboundary p S n (_ - β) = modPCoboundary p S n (modPExtendZero p S A n (modPCochainMap p A.ι n β)) - α.1
      rw [map_sub, hβ'])⟩
  · rintro ⟨u, hu⟩; refine Quotient.inductionOn' u (fun β hβ => ?_) hu
    rw [← hβ]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨modPExtendZero p S A n β.1, rfl⟩

/-- Concrete non-vacuous sanity check: for every prime `p`, `H^0(Δ[0]; 𝔽_p)` has a nonzero unit
`1` and `H^1(Δ[0]; 𝔽_p) = 0`. -/
theorem modPCohomology_sanity (p : ℕ) [Fact (Nat.Prime p)] :
    modPCohomologyOne p (Δ[0] : SSet.{0}) ≠ 0 ∧ Subsingleton (ModPCohomology p (Δ[0] : SSet.{0}) 1) := by
  refine ⟨fun h0 => ?_, ⟨fun a b => ?_⟩⟩
  · have hc : modPCochainOne p (Δ[0] : SSet.{0}) = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp h0)
    exact one_ne_zero (congrFun hc (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
  · have hz : ∀ w : ModPCohomology p (Δ[0] : SSet.{0}) 1, w = 0 := fun w =>
      Quotient.inductionOn' w fun α => (Submodule.Quotient.mk_eq_zero _).mpr
        ⟨hornCone (ZMod p) 0 0 0 α.1, Subtype.ext <| by
          have hh := hornCone_homotopy (ZMod p) 0 0 0 α.1
          rw [← modPCoboundary_eq_simp, ← modPCoboundary_eq_simp, show modPCoboundary p Δ[0] 1 α.1 = 0 from α.2,
            map_zero, add_zero] at hh; exact hh⟩
    rw [hz a, hz b]

end SymmetryPhysics.Topology.GeometricBordism.ModPTopology
