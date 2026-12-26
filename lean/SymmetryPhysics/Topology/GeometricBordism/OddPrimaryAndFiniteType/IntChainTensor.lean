/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Integral Chain Complexes and Tensor Finite-Generation Transfer

Develops `ℕ`-graded chain complexes of `ℤ`-modules (`IntChainComplex`), homology, products,
tensoring with abelian groups, and the Noetherian finite-generation transfer lemma:

1. `module_finite_of_exact_int`, `addGroup_fg_of_module_finite_int`,
   `module_finite_int_of_addGroup_fg`.
2. `IntChainComplex`, `IntChainComplex.Homology`, `IntChainComplex.tensor`,
   `finsuppTensorEquiv : (α →₀ ℤ) ⊗[ℤ] M ≃ₗ[ℤ] (α →₀ M)`.
3. `fg_homology_tensor_of_fg`: for any chain complex `K` of torsion-free abelian groups and any
   finitely generated abelian group `M`, finite generation of `H_r(K)` and `H_{r-1}(K)` implies
   finite generation of `H_r(K ⊗_ℤ M)`.
-/

noncomputable section

open scoped BigOperators TensorProduct

universe u

namespace SymmetryPhysics.Topology.GeometricBordism.HomologySerre

/-! ### 1. Noetherian Exact-Sequence and `AddGroup.FG` Helpers -/

/-- If `A →[f] B →[g] C` is exact at `B` and `A`, `C` are finitely generated over `ℤ`, then `B` is. -/
lemma module_finite_of_exact_int {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (hex : LinearMap.ker g = LinearMap.range f)
    [Module.Finite ℤ A] [Module.Finite ℤ C] : Module.Finite ℤ B := by
  have : Module.Finite ℤ (LinearMap.ker g) := by rw [hex]; exact Module.Finite.range f
  have : IsNoetherian ℤ C := isNoetherian_of_isNoetherianRing_of_finite ℤ C
  have : Module.Finite ℤ (LinearMap.range g) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range g))
  have : Module.Finite ℤ (B ⧸ LinearMap.ker g) := Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

/-- Convert `Module.Finite ℤ G` to `AddGroup.FG G`. -/
lemma addGroup_fg_of_module_finite_int {G : Type*} [AddCommGroup G] [Module.Finite ℤ G] :
    AddGroup.FG G := by
  rw [AddGroup.fg_iff]; obtain ⟨S, hS⟩ := Module.finite_def.mp (inferInstance : Module.Finite ℤ G)
  refine ⟨(S : Set G), eq_top_iff.mpr fun x _ => ?_, S.finite_toSet⟩
  exact (Submodule.span_le (p := (AddSubgroup.closure (S : Set G)).toIntSubmodule)).mpr
    AddSubgroup.subset_closure (hS.symm ▸ Submodule.mem_top)

/-- Convert `AddGroup.FG G` to `Module.Finite ℤ G`. -/
lemma module_finite_int_of_addGroup_fg {G : Type*} [AddCommGroup G] [AddGroup.FG G] :
    Module.Finite ℤ G := by
  rw [Module.finite_def]; obtain ⟨S, hS, hSfin⟩ := AddGroup.fg_iff.mp (inferInstance : AddGroup.FG G)
  refine ⟨hSfin.toFinset, eq_top_iff.mpr fun x _ => ?_⟩
  exact (AddSubgroup.closure_le (K := (Submodule.span ℤ (hSfin.toFinset : Set G)).toAddSubgroup)).mpr
    Submodule.subset_span (by rw [Set.Finite.coe_toFinset, hS]; exact AddSubgroup.mem_top x)

/-- Canonical `ℤ`-linear equivalence `(α →₀ ℤ) ⊗[ℤ] M ≃ₗ[ℤ] (α →₀ M)` (using `AddCommGroup.toIntModule`). -/
def finsuppTensorEquiv (α : Type*) (M : Type*) [AddCommGroup M] :
    ((α →₀ ℤ) ⊗[ℤ] M) ≃ₗ[ℤ] (α →₀ M) :=
  let bilin : (α →₀ ℤ) →ₗ[ℤ] M →ₗ[ℤ] (α →₀ M) :=
    Finsupp.lsum ℤ fun a =>
      ({ toFun := fun c : ℤ =>
          ({ toFun := fun m : M => Finsupp.single a (c • m)
             map_add' := fun _ _ => by rw [smul_add, Finsupp.single_add]
             map_smul' := fun r m => by
               change Finsupp.single a (c • (r • m)) = r • Finsupp.single a (c • m)
               rw [Finsupp.smul_single, smul_comm] } : M →ₗ[ℤ] (α →₀ M))
         map_add' := fun _ _ => LinearMap.ext fun m => by
           change Finsupp.single a ((_ + _) • m) = Finsupp.single a (_ • m) + Finsupp.single a (_ • m)
           rw [add_smul, Finsupp.single_add]
         map_smul' := fun r c => LinearMap.ext fun m => by
           change Finsupp.single a ((r • c) • m) = r • Finsupp.single a (c • m)
           rw [Finsupp.smul_single, smul_eq_mul, mul_smul] } : ℤ →ₗ[ℤ] M →ₗ[ℤ] (α →₀ M))
  let fwd0 : ((α →₀ ℤ) ⊗[ℤ] M) →ₗ[ℤ] (α →₀ M) :=
    (TensorProduct.lift bilin).toAddMonoidHom.toIntLinearMap
  let bwdRaw : (α →₀ M) →ₗ[ℤ] ((α →₀ ℤ) ⊗[ℤ] M) :=
    Finsupp.lsum ℤ fun a =>
      ({ toFun := fun m : M => (Finsupp.single a (1 : ℤ)) ⊗ₜ[ℤ] m
         map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
         map_smul' := fun r m => by
           change (Finsupp.single a (1 : ℤ)) ⊗ₜ[ℤ] (r • m) = r • ((Finsupp.single a (1 : ℤ)) ⊗ₜ[ℤ] m)
           exact TensorProduct.tmul_smul r _ m } : M →ₗ[ℤ] ((α →₀ ℤ) ⊗[ℤ] M))
  let bwd0 : (α →₀ M) →ₗ[ℤ] ((α →₀ ℤ) ⊗[ℤ] M) := bwdRaw.toAddMonoidHom.toIntLinearMap
  have hfwd_single : ∀ a c m, fwd0 (Finsupp.single a c ⊗ₜ[ℤ] m) = Finsupp.single a (c • m) := fun a c m => by
    change TensorProduct.lift bilin (Finsupp.single a c ⊗ₜ[ℤ] m) = Finsupp.single a (c • m)
    rw [TensorProduct.lift.tmul]; simp [bilin]
  have hbwd_single : ∀ a m, bwd0 (Finsupp.single a m) = Finsupp.single a (1 : ℤ) ⊗ₜ[ℤ] m := fun a m => by
    change bwdRaw (Finsupp.single a m) = _; simp [bwdRaw]
  LinearEquiv.ofLinearMap fwd0 bwd0
    (LinearMap.ext fun g => Finsupp.induction_linear g (by simp)
      (fun _ _ ha hb => by rw [map_add, map_add, ha, hb])
      (fun a m => by change fwd0 (bwd0 (Finsupp.single a m)) = _; rw [hbwd_single, hfwd_single, one_smul]; rfl))
    (LinearMap.ext fun x => TensorProduct.induction_on x (by simp)
      (fun f m => Finsupp.induction_linear f (by simp)
        (fun _ _ ha hb => by rw [TensorProduct.add_tmul, map_add, map_add, ha, hb])
        (fun a c => by
          change bwd0 (fwd0 (Finsupp.single a c ⊗ₜ[ℤ] m)) = _
          rw [hfwd_single, hbwd_single, ← TensorProduct.smul_tmul, Finsupp.smul_single, smul_eq_mul, mul_one]; rfl))
      (fun _ _ ha hb => by rw [map_add, map_add, ha, hb]))

@[simp] lemma finsuppTensorEquiv_tmul_single {α : Type*} {M : Type*} [AddCommGroup M]
    (a : α) (c : ℤ) (m : M) :
    finsuppTensorEquiv α M (Finsupp.single a c ⊗ₜ[ℤ] m) = Finsupp.single a (c • m) := by
  change TensorProduct.lift _ (Finsupp.single a c ⊗ₜ[ℤ] m) = _
  rw [TensorProduct.lift.tmul]; simp

@[simp] lemma finsuppTensorEquiv_symm_single {α : Type*} {M : Type*} [AddCommGroup M]
    (a : α) (m : M) :
    (finsuppTensorEquiv α M).symm (Finsupp.single a m) = Finsupp.single a (1 : ℤ) ⊗ₜ[ℤ] m := by
  change (Finsupp.lsum ℤ _ (Finsupp.single a m)) = _; simp

/-! ### 2. Integral Chain Complexes, Tensoring, and FG Transfer -/

/-- An `ℕ`-graded chain complex of abelian groups. -/
structure IntChainComplex where
  C : ℕ → Type u
  [instAdd : ∀ n, AddCommGroup (C n)]
  d : ∀ n, C (n + 1) →ₗ[ℤ] C n
  d_d : ∀ n (x : C (n + 2)), d n (d (n + 1) x) = 0

attribute [instance] IntChainComplex.instAdd

namespace IntChainComplex

variable (K : IntChainComplex.{u})

def cycles (n : ℕ) : Submodule ℤ (K.C n) := match n with | 0 => ⊤ | m + 1 => LinearMap.ker (K.d m)

def boundaries (n : ℕ) : Submodule ℤ (K.cycles n) :=
  LinearMap.range ((K.d n).codRestrict (K.cycles n) fun x => by
    cases n with | zero => trivial | succ m => exact K.d_d m x)

abbrev Homology (n : ℕ) : Type u := K.cycles n ⧸ K.boundaries n
def homologyMk (n : ℕ) : K.cycles n →ₗ[ℤ] K.Homology n := (K.boundaries n).mkQ

structure Hom (K₁ K₂ : IntChainComplex.{u}) where
  f : ∀ n, K₁.C n →ₗ[ℤ] K₂.C n
  comm : ∀ n (x : K₁.C (n + 1)), f n (K₁.d n x) = K₂.d n (f (n + 1) x)

def mapHomology {K₁ K₂ : IntChainComplex.{u}} (φ : Hom K₁ K₂) (n : ℕ) :
    K₁.Homology n →ₗ[ℤ] K₂.Homology n :=
  Submodule.mapQ (K₁.boundaries n) (K₂.boundaries n)
    ((φ.f n).restrict fun x hx => by
      cases n with
      | zero => trivial
      | succ m => change K₂.d m (φ.f (m + 1) x) = 0; rw [← φ.comm m x, show K₁.d m x = 0 from hx, map_zero])
    (by rintro _ ⟨w, rfl⟩; exact ⟨φ.f (n + 1) w, Subtype.ext (φ.comm n w).symm⟩)

def homologyEquivOfLevelEquiv {K₁ K₂ : IntChainComplex.{u}}
    (e : ∀ n, K₁.C n ≃ₗ[ℤ] K₂.C n) (hcomm : ∀ n x, e n (K₁.d n x) = K₂.d n (e (n + 1) x)) (n : ℕ) :
    K₁.Homology n ≃ₗ[ℤ] K₂.Homology n :=
  let fwd : Hom K₁ K₂ := ⟨fun k => (e k).toLinearMap, hcomm⟩
  let bwd : Hom K₂ K₁ := ⟨fun k => (e k).symm.toLinearMap, fun k y =>
    (e k).injective (by simp [hcomm k ((e (k + 1)).symm y)])⟩
  LinearEquiv.ofLinearMap (mapHomology fwd n) (mapHomology bwd n)
    (LinearMap.ext fun z => Quotient.inductionOn' z fun c => congrArg (K₂.homologyMk n) (Subtype.ext ((e n).apply_symm_apply c.1)))
    (LinearMap.ext fun z => Quotient.inductionOn' z fun c => congrArg (K₁.homologyMk n) (Subtype.ext ((e n).symm_apply_apply c.1)))

/-- Tensor product of an integral chain complex with an abelian group `M`. -/
abbrev tensor (K : IntChainComplex.{0}) (M : Type) [AddCommGroup M] : IntChainComplex.{0} where
  C n := K.C n ⊗[ℤ] M
  d n := (TensorProduct.map (K.d n) (LinearMap.id : M →ₗ[ℤ] M)).toAddMonoidHom.toIntLinearMap
  d_d n x := TensorProduct.induction_on x (by simp)
    (fun a m => by
      change (K.d n (K.d (n + 1) a)) ⊗ₜ[ℤ] m = 0
      rw [K.d_d n a, TensorProduct.zero_tmul])
    (fun _ _ ha hb => by rw [map_add, map_add, ha, hb, add_zero])

/-- Direct product of two chain complexes. -/
abbrev prod (K₁ K₂ : IntChainComplex.{0}) : IntChainComplex.{0} where
  C n := K₁.C n × K₂.C n
  d n := LinearMap.prodMap (K₁.d n) (K₂.d n)
  d_d n x := Prod.ext (K₁.d_d n x.1) (K₂.d_d n x.2)

/-- Homology commutes with binary products of chain complexes. -/
def homologyProdEquiv (K₁ K₂ : IntChainComplex.{0}) (n : ℕ) :
    (prod K₁ K₂).Homology n ≃ₗ[ℤ] K₁.Homology n × K₂.Homology n :=
  let p1 : Hom (prod K₁ K₂) K₁ := ⟨fun _ => LinearMap.fst ℤ _ _, fun _ _ => rfl⟩
  let p2 : Hom (prod K₁ K₂) K₂ := ⟨fun _ => LinearMap.snd ℤ _ _, fun _ _ => rfl⟩
  let i1 : Hom K₁ (prod K₁ K₂) := ⟨fun _ => LinearMap.inl ℤ _ _, fun k _ => Prod.ext rfl (map_zero (K₂.d k)).symm⟩
  let i2 : Hom K₂ (prod K₁ K₂) := ⟨fun _ => LinearMap.inr ℤ _ _, fun k _ => Prod.ext (map_zero (K₁.d k)).symm rfl⟩
  LinearEquiv.ofLinearMap (LinearMap.prod (mapHomology p1 n) (mapHomology p2 n))
    ((mapHomology i1 n).comp (LinearMap.fst ℤ _ _) + (mapHomology i2 n).comp (LinearMap.snd ℤ _ _))
    (LinearMap.ext fun ⟨z₁, z₂⟩ => Quotient.inductionOn' z₁ fun c₁ => Quotient.inductionOn' z₂ fun c₂ =>
      Prod.ext
        (by change mapHomology p1 n (mapHomology i1 n (K₁.homologyMk n c₁) + mapHomology i2 n (K₂.homologyMk n c₂)) = K₁.homologyMk n c₁
            rw [map_add]; exact (congrArg₂ (· + ·) rfl (map_zero (K₁.homologyMk n))).trans (add_zero _))
        (by change mapHomology p2 n (mapHomology i1 n (K₁.homologyMk n c₁) + mapHomology i2 n (K₂.homologyMk n c₂)) = K₂.homologyMk n c₂
            rw [map_add]; exact (congrArg₂ (· + ·) (map_zero (K₂.homologyMk n)) rfl).trans (zero_add _)))
    (LinearMap.ext fun z => Quotient.inductionOn' z fun c => by
      change (prod K₁ K₂).homologyMk n ⟨(c.1.1, 0), _⟩ + (prod K₁ K₂).homologyMk n ⟨(0, c.1.2), _⟩ = (prod K₁ K₂).homologyMk n c
      rw [← map_add]; exact congrArg ((prod K₁ K₂).homologyMk n) (Subtype.ext (Prod.ext (add_zero _) (zero_add _))))

private def tensorProdEquiv (A M₁ M₂ : Type) [AddCommGroup A] [AddCommGroup M₁] [AddCommGroup M₂] :
    (A ⊗[ℤ] (M₁ × M₂)) ≃ₗ[ℤ] (A ⊗[ℤ] M₁) × (A ⊗[ℤ] M₂) :=
  let f1 := (TensorProduct.map (LinearMap.id : A →ₗ[ℤ] A) (LinearMap.fst ℤ M₁ M₂)).toAddMonoidHom.toIntLinearMap
  let f2 := (TensorProduct.map (LinearMap.id : A →ₗ[ℤ] A) (LinearMap.snd ℤ M₁ M₂)).toAddMonoidHom.toIntLinearMap
  let g1 := (TensorProduct.map (LinearMap.id : A →ₗ[ℤ] A) (LinearMap.inl ℤ M₁ M₂)).toAddMonoidHom.toIntLinearMap
  let g2 := (TensorProduct.map (LinearMap.id : A →ₗ[ℤ] A) (LinearMap.inr ℤ M₁ M₂)).toAddMonoidHom.toIntLinearMap
  LinearEquiv.ofLinearMap (LinearMap.prod f1 f2)
    (g1.comp (LinearMap.fst ℤ _ _) + g2.comp (LinearMap.snd ℤ _ _))
    (LinearMap.ext fun ⟨x, y⟩ => by
      have hl : ∀ u : A ⊗[ℤ] M₁, f1 (g1 u) = u ∧ f2 (g1 u) = 0 := fun u =>
        TensorProduct.induction_on u ⟨by simp, by simp⟩
          (fun a m => ⟨rfl, by change a ⊗ₜ[ℤ] (0 : M₂) = 0; exact TensorProduct.tmul_zero _ _⟩)
          (fun _ _ h1 h2 => ⟨by rw [map_add, map_add, h1.1, h2.1], by rw [map_add, map_add, h1.2, h2.2, add_zero]⟩)
      have hr : ∀ v : A ⊗[ℤ] M₂, f1 (g2 v) = 0 ∧ f2 (g2 v) = v := fun v =>
        TensorProduct.induction_on v ⟨by simp, by simp⟩
          (fun a m => ⟨by change a ⊗ₜ[ℤ] (0 : M₁) = 0; exact TensorProduct.tmul_zero _ _, rfl⟩)
          (fun _ _ h1 h2 => ⟨by rw [map_add, map_add, h1.1, h2.1, add_zero], by rw [map_add, map_add, h1.2, h2.2]⟩)
      exact Prod.ext (by change f1 (g1 x + g2 y) = x; rw [map_add, (hl x).1, (hr y).1, add_zero])
        (by change f2 (g1 x + g2 y) = y; rw [map_add, (hl x).2, (hr y).2, zero_add]))
    (LinearMap.ext fun z => TensorProduct.induction_on z (by simp)
      (fun a p => by
        change a ⊗ₜ[ℤ] (p.1, (0 : M₂)) + a ⊗ₜ[ℤ] ((0 : M₁), p.2) = a ⊗ₜ[ℤ] p
        rw [← TensorProduct.tmul_add]; congr 1; exact Prod.ext (add_zero _) (zero_add _))
      (fun _ _ ha hb => by rw [map_add, map_add, ha, hb]))

private abbrev modComplex (K : IntChainComplex.{0}) (m : ℕ) : IntChainComplex.{0} where
  C n := K.C n ⧸ (LinearMap.range ((m : ℤ) • (LinearMap.id : K.C n →ₗ[ℤ] K.C n)))
  d n := Submodule.mapQ _ _ (K.d n) (by rintro _ ⟨x, rfl⟩; exact ⟨K.d n x, by simp⟩)
  d_d n x := Quotient.inductionOn' x fun a =>
    (Submodule.Quotient.mk_eq_zero _).mpr (by rw [K.d_d n a]; exact Submodule.zero_mem _)

private def quotZModEquiv (A : Type) [AddCommGroup A] (m : ℕ) (hm : m ≠ 0) :
    (A ⧸ LinearMap.range ((m : ℤ) • (LinearMap.id : A →ₗ[ℤ] A))) ≃ₗ[ℤ] A ⊗[ℤ] ZMod m := by
  haveI : NeZero m := ⟨hm⟩
  let q := LinearMap.range ((m : ℤ) • (LinearMap.id : A →ₗ[ℤ] A))
  have hdivSub : ∀ (a : A) (c₁ c₂ : ℤ), (m : ℤ) ∣ c₁ - c₂ → q.mkQ (c₁ • a) = q.mkQ (c₂ • a) := fun a c₁ c₂ ⟨t, ht⟩ =>
    (Submodule.Quotient.eq q).mpr ⟨t • a, by change (m : ℤ) • (t • a) = c₁ • a - c₂ • a; rw [← mul_smul, ← ht, sub_smul]⟩
  let fwdRaw : A →ₗ[ℤ] A ⊗[ℤ] ZMod m :=
    { toFun := fun a => a ⊗ₜ[ℤ] (1 : ZMod m)
      map_add' := fun a b => TensorProduct.add_tmul a b 1
      map_smul' := fun r a => by
        change (r • a) ⊗ₜ[ℤ] (1 : ZMod m) = r • (a ⊗ₜ[ℤ] (1 : ZMod m))
        exact TensorProduct.smul_tmul' r a 1 }
  let fwd : (A ⧸ q) →ₗ[ℤ] A ⊗[ℤ] ZMod m :=
    (Submodule.liftQ q fwdRaw
      (by rintro _ ⟨a, rfl⟩; rw [LinearMap.mem_ker]
          change ((m : ℤ) • a) ⊗ₜ[ℤ] (1 : ZMod m) = 0
          rw [TensorProduct.smul_tmul, zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self, TensorProduct.tmul_zero])).toAddMonoidHom.toIntLinearMap
  let bwdRaw : A →ₗ[ℤ] ZMod m →ₗ[ℤ] (A ⧸ q) :=
    { toFun := fun a =>
        ({ toFun := fun z => q.mkQ ((z.val : ℤ) • a)
           map_add' := fun z₁ z₂ => by
             rw [← map_add, ← add_smul]
             exact hdivSub a _ _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by push_cast; simp))
           map_smul' := fun r z => by
             change q.mkQ (((r • z).val : ℤ) • a) = r • q.mkQ ((z.val : ℤ) • a)
             rw [← map_smul, ← mul_smul]
             exact hdivSub a _ _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by push_cast; simp)) } : ZMod m →ₗ[ℤ] (A ⧸ q))
      map_add' := fun a b => LinearMap.ext fun z => by
        change q.mkQ ((z.val : ℤ) • (a + b)) = q.mkQ ((z.val : ℤ) • a) + q.mkQ ((z.val : ℤ) • b)
        rw [smul_add, map_add]
      map_smul' := fun r a => LinearMap.ext fun z => by
        change q.mkQ ((z.val : ℤ) • (r • a)) = r • q.mkQ ((z.val : ℤ) • a)
        rw [← map_smul, smul_comm] }
  let bwd : A ⊗[ℤ] ZMod m →ₗ[ℤ] (A ⧸ q) :=
    (TensorProduct.lift bwdRaw).toAddMonoidHom.toIntLinearMap
  refine LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun x => TensorProduct.induction_on x (by simp)
      (fun a z => by
        change ((z.val : ℤ) • a) ⊗ₜ[ℤ] (1 : ZMod m) = a ⊗ₜ[ℤ] z
        rw [TensorProduct.smul_tmul, zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val])
      (fun _ _ ha hb => by rw [map_add, map_add, ha, hb]))
    (LinearMap.ext fun x => Quotient.inductionOn' x fun a => by
      change q.mkQ (((1 : ZMod m).val : ℤ) • a) = q.mkQ a
      simpa [one_smul] using hdivSub a ((1 : ZMod m).val : ℤ) 1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by push_cast; simp)))

private lemma fg_homology_tensor_zmod (K : IntChainComplex.{0})
    (htf : ∀ n, NoZeroSMulDivisors ℤ (K.C n)) (m : ℕ) (hm : m ≠ 0) (r : ℕ)
    (hr : Module.Finite ℤ (K.Homology r))
    (hr1 : ∀ k, r = k + 1 → Module.Finite ℤ (K.Homology k)) :
    Module.Finite ℤ ((K.tensor (ZMod m)).Homology r) := by
  have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
  have heq := homologyEquivOfLevelEquiv (K₁ := modComplex K m) (K₂ := K.tensor (ZMod m))
    (fun n => quotZModEquiv (K.C n) m hm) (fun n x => Quotient.inductionOn' x fun _ => rfl) r
  suffices Module.Finite ℤ ((modComplex K m).Homology r) from Module.Finite.equiv heq
  let proj : Hom K (modComplex K m) := ⟨fun n => (LinearMap.range ((m : ℤ) • (LinearMap.id : K.C n →ₗ[ℤ] K.C n))).mkQ,
    fun _ _ => rfl⟩
  cases r with
  | zero =>
    refine Module.Finite.of_surjective (mapHomology proj 0) fun z => Quotient.inductionOn' z fun c => ?_
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ c.1
    exact ⟨K.homologyMk 0 ⟨a, trivial⟩, congrArg ((modComplex K m).homologyMk 0) (Subtype.ext ha)⟩
  | succ k =>
    have : Module.Finite ℤ (K.Homology k) := hr1 k rfl
    have hmul_inj : ∀ n {x y : K.C n}, (m : ℤ) • x = (m : ℤ) • y → x = y := fun n {x y} h => by
      have := htf n; exact smul_right_injective (K.C n) hmZ h
    have hcyc_of_mul : ∀ (a : K.C (k + 1)) (y : K.C k), (m : ℤ) • y = K.d k a → y ∈ K.cycles k := fun a y hy => by
      cases k with
      | zero => trivial
      | succ j => exact hmul_inj j (by rw [smul_zero, ← map_zsmul, hy, K.d_d j a])
    have hex_lift : ∀ c : (modComplex K m).cycles (k + 1),
        ∃ a : K.C (k + 1), ∃ y : K.cycles k, (Submodule.Quotient.mk a : (modComplex K m).C (k + 1)) = c.1 ∧ (m : ℤ) • y.1 = K.d k a := fun c => by
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ c.1
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp (by change (modComplex K m).d k (Submodule.Quotient.mk a) = 0; rw [ha]; exact c.2)
      exact ⟨a, ⟨y, hcyc_of_mul a y hy⟩, ha, hy⟩
    let liftK (c : (modComplex K m).cycles (k + 1)) : K.cycles k := (hex_lift c).choose_spec.choose
    have hlift_spec : ∀ (c : (modComplex K m).cycles (k + 1)) (a : K.C (k + 1)) (y : K.cycles k),
        (Submodule.Quotient.mk a : (modComplex K m).C (k + 1)) = c.1 → (m : ℤ) • y.1 = K.d k a →
        K.homologyMk k (liftK c) = K.homologyMk k y := fun c a y ha hy => by
      let a₀ := (hex_lift c).choose
      have ha₀ := (hex_lift c).choose_spec.choose_spec.1
      have hy₀ := (hex_lift c).choose_spec.choose_spec.2
      obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).mp (ha₀.trans ha.symm)
      have hdiff : (liftK c).1 - y.1 = K.d k w := hmul_inj k (by
        rw [smul_sub, hy₀, hy, ← map_sub, ← show (m : ℤ) • w = a₀ - a from hw, map_zsmul])
      exact (Submodule.Quotient.eq _).mpr ⟨w, Subtype.ext hdiff.symm⟩
    let δ : (modComplex K m).Homology (k + 1) →ₗ[ℤ] K.Homology k := Submodule.liftQ _
      ⟨⟨fun c => K.homologyMk k (liftK c), fun c₁ c₂ => by
          obtain ⟨a₁, y₁, ha₁, hy₁⟩ := hex_lift c₁; obtain ⟨a₂, y₂, ha₂, hy₂⟩ := hex_lift c₂
          rw [hlift_spec c₁ a₁ y₁ ha₁ hy₁, hlift_spec c₂ a₂ y₂ ha₂ hy₂, ← map_add]
          exact hlift_spec (c₁ + c₂) (a₁ + a₂) (y₁ + y₂)
            (by change Submodule.Quotient.mk a₁ + Submodule.Quotient.mk a₂ = c₁.1 + c₂.1; rw [ha₁, ha₂])
            (by change (m : ℤ) • (y₁.1 + y₂.1) = K.d k (a₁ + a₂); rw [smul_add, map_add, hy₁, hy₂])⟩,
        fun r c => by
          change K.homologyMk k (liftK (r • c)) = r • K.homologyMk k (liftK c)
          obtain ⟨a, y, ha, hy⟩ := hex_lift c
          rw [hlift_spec c a y ha hy, ← map_zsmul]
          exact hlift_spec (r • c) (r • a) (r • y) (by change r • Submodule.Quotient.mk a = r • c.1; rw [ha])
            (by change (m : ℤ) • (r • y.1) = K.d k (r • a); rw [smul_comm, map_zsmul, hy])⟩
      (by rintro _ ⟨w, rfl⟩; rw [LinearMap.mem_ker]
          obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ w
          exact (hlift_spec _ (K.d (k + 1) b) 0
            (by change (modComplex K m).d (k + 1) (Submodule.Quotient.mk b) = _; rw [hb]; rfl)
            (by rw [show (0 : K.cycles k).1 = 0 from rfl, smul_zero, K.d_d k b])).trans (map_zero _))
    refine module_finite_of_exact_int (mapHomology proj (k + 1)) δ ?_
    ext z; refine Quotient.inductionOn' z fun c => ?_
    simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
    · intro hδ; obtain ⟨a, y, ha, hy⟩ := hex_lift c
      obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp ((hlift_spec c a y ha hy).symm.trans hδ)
      have hcyc : K.d k (a - (m : ℤ) • b) = 0 := by
        rw [map_sub, map_zsmul, show K.d k b = y.1 from congrArg Subtype.val hb, hy, sub_self]
      refine ⟨K.homologyMk (k + 1) ⟨a - (m : ℤ) • b, hcyc⟩, congrArg ((modComplex K m).homologyMk (k + 1)) (Subtype.ext ?_)⟩
      change Submodule.Quotient.mk (a - (m : ℤ) • b) = c.1
      rw [← ha, Submodule.Quotient.eq]; exact ⟨-b, by change (m : ℤ) • (-b) = _; rw [smul_neg]; abel⟩
    · rintro ⟨x, hx⟩; rw [← hx]; refine Quotient.inductionOn' x fun a => ?_
      exact (hlift_spec _ a.1 0 rfl (by rw [show (0 : K.cycles k).1 = 0 from rfl, smul_zero, show K.d k a.1 = 0 from a.2])).trans (map_zero _)

/-- **FG Homology Tensor Transfer:** for any chain complex `K` of torsion-free abelian groups and
any finitely generated abelian group `M`, finite generation of `H_r(K)` and `H_{r-1}(K)` implies
finite generation of `H_r(K ⊗_ℤ M)`. -/
theorem fg_homology_tensor_of_fg (K : IntChainComplex.{0})
    (htf : ∀ n, NoZeroSMulDivisors ℤ (K.C n))
    (M : Type) [AddCommGroup M] [Module.Finite ℤ M] (r : ℕ)
    (hr : Module.Finite ℤ (K.Homology r))
    (hr1 : ∀ k, r = k + 1 → Module.Finite ℤ (K.Homology k)) :
    Module.Finite ℤ ((K.tensor M).Homology r) := by
  have : AddGroup.FG M := addGroup_fg_of_module_finite_int
  have hEqv : ∀ {M₁ M₂ : Type} [AddCommGroup M₁] [AddCommGroup M₂], (M₁ ≃+ M₂) →
      Module.Finite ℤ ((K.tensor M₁).Homology r) → Module.Finite ℤ ((K.tensor M₂).Homology r) :=
    fun {M₁ M₂} _ _ e _ =>
      let eqv (n : ℕ) : (K.tensor M₁).C n ≃ₗ[ℤ] (K.tensor M₂).C n :=
        (TensorProduct.congr (LinearEquiv.refl ℤ (K.C n)) e.toIntLinearEquiv).toAddEquiv.toIntLinearEquiv
      Module.Finite.equiv (homologyEquivOfLevelEquiv (K₁ := K.tensor M₁) (K₂ := K.tensor M₂) eqv
        (fun n x => by
          dsimp only [tensor] at x ⊢
          refine TensorProduct.induction_on x (by rw [map_zero, map_zero, map_zero, map_zero])
            (fun _ _ => rfl) (fun _ _ ha hb => by rw [map_add, map_add, map_add, map_add, ha, hb])) r)
  have hProd : ∀ {M₁ M₂ : Type} [AddCommGroup M₁] [AddCommGroup M₂],
      Module.Finite ℤ ((K.tensor M₁).Homology r) → Module.Finite ℤ ((K.tensor M₂).Homology r) →
      Module.Finite ℤ ((K.tensor (M₁ × M₂)).Homology r) := fun {M₁ M₂} _ _ _ _ =>
    Module.Finite.equiv ((homologyEquivOfLevelEquiv
      (K₁ := K.tensor (M₁ × M₂)) (K₂ := prod (K.tensor M₁) (K.tensor M₂))
      (fun n => tensorProdEquiv (K.C n) M₁ M₂)
      (fun n x => by
        dsimp only [tensor, prod] at x ⊢
        refine TensorProduct.induction_on x (by rw [map_zero, map_zero, map_zero, map_zero])
          (fun _ _ => rfl) (fun _ _ ha hb => by rw [map_add, map_add, map_add, map_add, ha, hb])) r).trans
      (homologyProdEquiv (K.tensor M₁) (K.tensor M₂) r)).symm
  have hZ : Module.Finite ℤ ((K.tensor ℤ).Homology r) :=
    Module.Finite.equiv (homologyEquivOfLevelEquiv (K₁ := K.tensor ℤ) (K₂ := K)
      (fun n => (TensorProduct.rid ℤ (K.C n)).toAddEquiv.toIntLinearEquiv)
      (fun n x => by
        dsimp only [tensor] at x ⊢
        refine TensorProduct.induction_on x (by rw [map_zero, map_zero, map_zero, map_zero])
          (fun a c => by change c • K.d n a = K.d n (c • a); exact (map_zsmul (K.d n) c a).symm)
          (fun _ _ ha hb => by rw [map_add, map_add, map_add, map_add, ha, hb])) r).symm
  have hZero : Module.Finite ℤ ((K.tensor PUnit.{1}).Homology r) := by
    have : Subsingleton ((K.tensor PUnit.{1}).Homology r) := ⟨fun x y => Quotient.inductionOn₂' x y fun a b =>
      congrArg ((K.tensor PUnit.{1}).homologyMk r) (Subtype.ext (by
        have h0 : ∀ w : K.C r ⊗[ℤ] PUnit.{1}, w = 0 := fun w => TensorProduct.induction_on w rfl
          (fun _ u => by rw [Subsingleton.elim u 0, TensorProduct.tmul_zero]) (fun _ _ ha hb => by rw [ha, hb, add_zero])
        rw [h0 a.1, h0 b.1]))⟩
    exact Module.Finite.of_fg_top ⟨∅, eq_top_iff.mpr fun z _ => by rw [Subsingleton.elim z 0]; exact Submodule.zero_mem _⟩
  have hFree : ∀ k : ℕ, Module.Finite ℤ ((K.tensor (Fin k → ℤ)).Homology r) := fun k => by
    induction k with
    | zero => exact hEqv ⟨Equiv.ofUnique PUnit.{1} (Fin 0 → ℤ), fun _ _ => Subsingleton.elim _ _⟩ hZero
    | succ k ih =>
      let eCons : (ℤ × (Fin k → ℤ)) ≃+ (Fin (k + 1) → ℤ) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun j => f j.succ)
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
          map_add' := fun _ _ => funext fun i => Fin.cases rfl (fun _ => rfl) i }
      exact hEqv eCons (hProd hZ ih)
  have hFinPi : ∀ (n : ℕ) (m : Fin n → ℕ), (∀ i, m i ≠ 0) →
      Module.Finite ℤ ((K.tensor (∀ i : Fin n, ZMod (m i))).Homology r) := fun n => by
    induction n with
    | zero => intro m _; exact hEqv ⟨Equiv.ofUnique PUnit.{1} _, fun _ _ => Subsingleton.elim _ _⟩ hZero
    | succ n ih =>
      intro m hm
      let eCons : (ZMod (m 0) × (∀ j : Fin n, ZMod (m j.succ))) ≃+ (∀ i : Fin (n + 1), ZMod (m i)) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun j => f j.succ)
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
          map_add' := fun _ _ => funext fun i => Fin.cases rfl (fun _ => rfl) i }
      exact hEqv eCons
        (hProd (fg_homology_tensor_zmod K htf (m 0) (hm 0) r hr hr1) (ih (fun j => m j.succ) (fun j => hm j.succ)))
  obtain ⟨k, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod M
  let eqIdx := Fintype.equivFin ι
  let eT : (∀ j : Fin (Fintype.card ι), ZMod (p (eqIdx.symm j) ^ e (eqIdx.symm j))) ≃+
      DirectSum ι (fun i => ZMod (p i ^ e i)) :=
    { toFun := fun g => (DFinsupp.equivFunOnFintype (β := fun i => ZMod (p i ^ e i))).symm
        (fun i => eqIdx.symm_apply_apply i ▸ g (eqIdx i))
      invFun := fun d j => d (eqIdx.symm j)
      left_inv := fun g => funext fun j => by
        have heval : ∀ (h : ∀ i, ZMod (p i ^ e i)) (i : ι),
            (DFinsupp.equivFunOnFintype (β := fun i => ZMod (p i ^ e i))).symm h i = h i :=
          fun h i => congrFun (Equiv.apply_symm_apply (DFinsupp.equivFunOnFintype (β := fun i => ZMod (p i ^ e i))) h) i
        have hcast : ∀ {a b : Fin (Fintype.card ι)} (h1 : eqIdx.symm a = eqIdx.symm b) (h2 : a = b),
            h1 ▸ g a = g b := fun {_ _} _ h2 => by subst h2; rfl
        change (DFinsupp.equivFunOnFintype (β := fun i => ZMod (p i ^ e i))).symm _ (eqIdx.symm j) = g j
        rw [heval]; exact hcast (eqIdx.symm_apply_apply (eqIdx.symm j)) (eqIdx.apply_symm_apply j)
      right_inv := fun d => DFinsupp.ext fun i => by
        have heval : ∀ (h : ∀ i, ZMod (p i ^ e i)) (i : ι),
            (DFinsupp.equivFunOnFintype (β := fun i => ZMod (p i ^ e i))).symm h i = h i :=
          fun h i => congrFun (Equiv.apply_symm_apply (DFinsupp.equivFunOnFintype (β := fun i => ZMod (p i ^ e i))) h) i
        have hcast : ∀ {a b : ι} (h : a = b), h ▸ d a = d b := fun {_ _} h => by subst h; rfl
        change (DFinsupp.equivFunOnFintype (β := fun i => ZMod (p i ^ e i))).symm _ i = d i
        rw [heval]; exact hcast (eqIdx.symm_apply_apply i)
      map_add' := fun g₁ g₂ => DFinsupp.ext fun i => by
        have heval : ∀ (h : ∀ i, ZMod (p i ^ e i)) (i : ι),
            (DFinsupp.equivFunOnFintype (β := fun i => ZMod (p i ^ e i))).symm h i = h i :=
          fun h i => congrFun (Equiv.apply_symm_apply (DFinsupp.equivFunOnFintype (β := fun i => ZMod (p i ^ e i))) h) i
        have hcast : ∀ {a b : ι} (h : a = b) (x y : ZMod (p a ^ e a)),
            h ▸ (x + y) = h ▸ x + h ▸ y := fun {_ _} h _ _ => by subst h; rfl
        change (DFinsupp.equivFunOnFintype (β := fun i => ZMod (p i ^ e i))).symm _ i =
          (DFinsupp.equivFunOnFintype (β := fun i => ZMod (p i ^ e i))).symm _ i +
          (DFinsupp.equivFunOnFintype (β := fun i => ZMod (p i ^ e i))).symm _ i
        rw [heval, heval, heval]; exact hcast (eqIdx.symm_apply_apply i) (g₁ (eqIdx i)) (g₂ (eqIdx i)) }
  have hT := hEqv eT (hFinPi (Fintype.card ι) (fun j => p (eqIdx.symm j) ^ e (eqIdx.symm j))
    (fun j => pow_ne_zero _ (hp _).ne_zero))
  have hF : Module.Finite ℤ ((K.tensor (Fin k →₀ ℤ)).Homology r) :=
    hEqv (Finsupp.addEquivFunOnFinite : (Fin k →₀ ℤ) ≃+ (Fin k → ℤ)).symm (hFree k)
  exact hEqv f.symm (hProd hF hT)

end IntChainComplex

end SymmetryPhysics.Topology.GeometricBordism.HomologySerre
