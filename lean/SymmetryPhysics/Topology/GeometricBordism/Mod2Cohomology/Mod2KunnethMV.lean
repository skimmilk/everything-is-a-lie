/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2KunnethDelta

/-!
# Mayer–Vietoris Gluing for Compactly Supported Mod-2 Künneth

Building on `Mod2KunnethDelta`, this module proves `kunnethCompactMap_union_bijective`:
bijectivity of `kunnethCompactMap` on `U`, `V`, and `U ∩ V` implies bijectivity on `U ∪ V` via
`rTensor_exact` and `fiveLemma`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.Kunneth

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open scoped BigOperators TensorProduct

section Gluing

variable {M : Type} [TopologicalSpace M]

/-! ### Mayer–Vietoris Gluing -/

private lemma rTensor_prodLeft_decomp {A B V : Type*} [AddCommMonoid A] [Module (ZMod 2) A]
    [AddCommMonoid B] [Module (ZMod 2) B] [AddCommMonoid V] [Module (ZMod 2) V]
    (a : A ⊗[ZMod 2] V) (b : B ⊗[ZMod 2] V) :
    (TensorProduct.prodLeft (ZMod 2) (ZMod 2) A B V).symm (a, b) =
      (LinearMap.inl (ZMod 2) A B).rTensor V a + (LinearMap.inr (ZMod 2) A B).rTensor V b := by
  apply (TensorProduct.prodLeft (ZMod 2) (ZMod 2) A B V).injective
  rw [LinearEquiv.apply_symm_apply, map_add]
  have hL : ∀ w, TensorProduct.prodLeft (ZMod 2) (ZMod 2) A B V ((LinearMap.inl (ZMod 2) A B).rTensor V w) = (w, 0) :=
    fun w => TensorProduct.induction_on w (by simp; rfl) (fun _ _ => by simp [TensorProduct.prodLeft_tmul])
      (fun _ _ h1 h2 => by simp [map_add, h1, h2])
  have hR : ∀ w, TensorProduct.prodLeft (ZMod 2) (ZMod 2) A B V ((LinearMap.inr (ZMod 2) A B).rTensor V w) = (0, w) :=
    fun w => TensorProduct.induction_on w (by simp; rfl) (fun _ _ => by simp [TensorProduct.prodLeft_tmul])
      (fun _ _ h1 h2 => by simp [map_add, h1, h2])
  rw [hL, hR]; simp

private lemma prodLeft_rTensor_prod {A B C V : Type*} [AddCommMonoid A] [Module (ZMod 2) A]
    [AddCommMonoid B] [Module (ZMod 2) B] [AddCommMonoid C] [Module (ZMod 2) C]
    [AddCommMonoid V] [Module (ZMod 2) V] (f : A →ₗ[ZMod 2] B) (g : A →ₗ[ZMod 2] C)
    (w : A ⊗[ZMod 2] V) :
    TensorProduct.prodLeft (ZMod 2) (ZMod 2) B C V ((LinearMap.prod f g).rTensor V w) =
      (f.rTensor V w, g.rTensor V w) :=
  TensorProduct.induction_on w (by simp; rfl) (fun _ _ => by simp [TensorProduct.prodLeft_tmul])
    (fun _ _ h1 h2 => by simp [map_add, h1, h2])

private lemma coprod_rTensor_symm {A B C V : Type*} [AddCommMonoid A] [Module (ZMod 2) A]
    [AddCommMonoid B] [Module (ZMod 2) B] [AddCommMonoid C] [Module (ZMod 2) C]
    [AddCommMonoid V] [Module (ZMod 2) V] (f : A →ₗ[ZMod 2] C) (g : B →ₗ[ZMod 2] C)
    (p : (A ⊗[ZMod 2] V) × (B ⊗[ZMod 2] V)) :
    (LinearMap.coprod f g).rTensor V ((TensorProduct.prodLeft (ZMod 2) (ZMod 2) A B V).symm p) =
      f.rTensor V p.1 + g.rTensor V p.2 := by
  rw [rTensor_prodLeft_decomp, map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp,
    show f.coprod g ∘ₗ LinearMap.inl (ZMod 2) A B = f from LinearMap.ext fun _ => by simp,
    show f.coprod g ∘ₗ LinearMap.inr (ZMod 2) A B = g from LinearMap.ext fun _ => by simp]

private def mvDomInclGen {A B D V : ℕ → Type*}
    [∀ k, AddCommMonoid (A k)] [∀ k, Module (ZMod 2) (A k)]
    [∀ k, AddCommMonoid (B k)] [∀ k, Module (ZMod 2) (B k)]
    [∀ k, AddCommMonoid (D k)] [∀ k, Module (ZMod 2) (D k)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)]
    (iL : ∀ k, D k →ₗ[ZMod 2] A k) (iR : ∀ k, D k →ₗ[ZMod 2] B k) (m : ℕ) :
    (∀ i : Fin (m + 1), D i.val ⊗[ZMod 2] V (m - i.val)) →ₗ[ZMod 2]
      (∀ i : Fin (m + 1), A i.val ⊗[ZMod 2] V (m - i.val)) ×
      (∀ i : Fin (m + 1), B i.val ⊗[ZMod 2] V (m - i.val)) :=
  LinearMap.prod
    (LinearMap.pi fun i : Fin (m + 1) => ((iL i.val).rTensor (V (m - i.val))).comp (LinearMap.proj i))
    (LinearMap.pi fun i : Fin (m + 1) => ((iR i.val).rTensor (V (m - i.val))).comp (LinearMap.proj i))

private def mvDomSumGen {A B C V : ℕ → Type*}
    [∀ k, AddCommMonoid (A k)] [∀ k, Module (ZMod 2) (A k)]
    [∀ k, AddCommMonoid (B k)] [∀ k, Module (ZMod 2) (B k)]
    [∀ k, AddCommMonoid (C k)] [∀ k, Module (ZMod 2) (C k)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)]
    (jL : ∀ k, A k →ₗ[ZMod 2] C k) (jR : ∀ k, B k →ₗ[ZMod 2] C k) (m : ℕ) :
    ((∀ i : Fin (m + 1), A i.val ⊗[ZMod 2] V (m - i.val)) ×
     (∀ i : Fin (m + 1), B i.val ⊗[ZMod 2] V (m - i.val))) →ₗ[ZMod 2]
      (∀ i : Fin (m + 1), C i.val ⊗[ZMod 2] V (m - i.val)) :=
  LinearMap.coprod
    (LinearMap.pi fun i : Fin (m + 1) => ((jL i.val).rTensor (V (m - i.val))).comp (LinearMap.proj i))
    (LinearMap.pi fun i : Fin (m + 1) => ((jR i.val).rTensor (V (m - i.val))).comp (LinearMap.proj i))

private def mvDomDeltaGen {C D V : ℕ → Type*}
    [∀ k, AddCommMonoid (C k)] [∀ k, Module (ZMod 2) (C k)]
    [∀ k, AddCommMonoid (D k)] [∀ k, Module (ZMod 2) (D k)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)]
    (vCast : ∀ {a b : ℕ}, a = b → V a ≃ₗ[ZMod 2] V b)
    (δ : ∀ k, C k →ₗ[ZMod 2] D (k + 1)) (m : ℕ) :
    (∀ p : Fin (m + 1), C p.val ⊗[ZMod 2] V (m - p.val)) →ₗ[ZMod 2]
      (∀ i : Fin ((m + 1) + 1), D i.val ⊗[ZMod 2] V (m + 1 - i.val)) :=
  LinearMap.pi fun i =>
    Fin.cases (motive := fun j : Fin ((m + 1) + 1) => (∀ p : Fin (m + 1), C p.val ⊗[ZMod 2] V (m - p.val)) →ₗ[ZMod 2]
        D j.val ⊗[ZMod 2] V (m + 1 - j.val))
      0 (fun p => ((LinearEquiv.lTensor (D (p.val + 1)) (vCast (Nat.succ_sub_succ_eq_sub m p.val).symm)).toLinearMap.comp
        ((δ p.val).rTensor (V (m - p.val)))).comp (LinearMap.proj p)) i

private def topCohomologyCast {Y : Type} [TopologicalSpace Y] {a b : ℕ} (h : a = b) :
    topCohomology Y a ≃ₗ[ZMod 2] topCohomology Y b where
  toFun := Mod2CapProduct.cohomologyCast (topSSet Y) h
  invFun := Mod2CapProduct.cohomologyCast (topSSet Y) h.symm
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv z := by subst h; rfl
  right_inv z := by subst h; rfl

private abbrev mvDomIncl [T2Space M] {Y : Type} [TopologicalSpace Y] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (m : ℕ) :
    KunnethCompactDomain (U ∩ V) Y m →ₗ[ZMod 2] KunnethCompactDomain U Y m × KunnethCompactDomain V Y m :=
  mvDomInclGen (A := CompactCohomology U) (B := CompactCohomology V) (D := CompactCohomology (U ∩ V))
    (V := topCohomology Y)
    (fun k => compactCohomologyPush (hU.inter hV) Set.inter_subset_left k)
    (fun k => compactCohomologyPush (hU.inter hV) Set.inter_subset_right k) m

private abbrev mvDomSum [T2Space M] {Y : Type} [TopologicalSpace Y] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (m : ℕ) :
    KunnethCompactDomain U Y m × KunnethCompactDomain V Y m →ₗ[ZMod 2] KunnethCompactDomain (U ∪ V) Y m :=
  mvDomSumGen (A := CompactCohomology U) (B := CompactCohomology V) (C := CompactCohomology (U ∪ V))
    (V := topCohomology Y)
    (fun k => compactCohomologyPush hU Set.subset_union_left k)
    (fun k => compactCohomologyPush hV Set.subset_union_right k) m

private abbrev mvDomDelta [T2Space M] [LocallyCompactSpace M] {Y : Type} [TopologicalSpace Y]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (m : ℕ) :
    KunnethCompactDomain (U ∪ V) Y m →ₗ[ZMod 2] KunnethCompactDomain (U ∩ V) Y (m + 1) :=
  mvDomDeltaGen (C := CompactCohomology (U ∪ V)) (D := CompactCohomology (U ∩ V))
    (V := topCohomology Y) (topCohomologyCast (Y := Y)) (mvCompactDelta hU hV) m

private lemma mvDomDelta_zero [T2Space M] [LocallyCompactSpace M] {Y : Type} [TopologicalSpace Y]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (m : ℕ) (f : KunnethCompactDomain (U ∪ V) Y m) :
    mvDomDelta (Y := Y) hU hV m f 0 = 0 := rfl

private lemma mvDomDelta_succ [T2Space M] [LocallyCompactSpace M] {Y : Type} [TopologicalSpace Y]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (m : ℕ) (f : KunnethCompactDomain (U ∪ V) Y m)
    (p : Fin (m + 1)) :
    mvDomDelta (Y := Y) hU hV m f p.succ =
      (LinearEquiv.lTensor (CompactCohomology (U ∩ V) (p.val + 1))
        (topCohomologyCast (Y := Y) (Nat.succ_sub_succ_eq_sub m p.val).symm))
        ((mvCompactDelta hU hV p.val).rTensor (topCohomology Y (m - p.val)) (f p)) := rfl

private lemma mvDom_exact_j_gen {A B C D V : ℕ → Type*}
    [∀ k, AddCommMonoid (A k)] [∀ k, Module (ZMod 2) (A k)] [∀ k, AddCommMonoid (B k)] [∀ k, Module (ZMod 2) (B k)]
    [∀ k, AddCommMonoid (C k)] [∀ k, Module (ZMod 2) (C k)] [∀ k, AddCommMonoid (D k)] [∀ k, Module (ZMod 2) (D k)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)]
    (iL : ∀ k, D k →ₗ[ZMod 2] A k) (iR : ∀ k, D k →ₗ[ZMod 2] B k)
    (jL : ∀ k, A k →ₗ[ZMod 2] C k) (jR : ∀ k, B k →ₗ[ZMod 2] C k)
    (hex : ∀ k, LinearMap.ker (LinearMap.coprod (jL k) (jR k)) = LinearMap.range (LinearMap.prod (iL k) (iR k))) (m : ℕ) :
    LinearMap.ker (mvDomSumGen (V := V) jL jR m) = LinearMap.range (mvDomInclGen (V := V) iL iR m) := by
  ext ⟨f, g⟩; simp only [LinearMap.mem_ker, LinearMap.mem_range, funext_iff]; constructor
  · intro h0
    have hcoord : ∀ i : Fin (m + 1), ∃ z, (iL i.val).rTensor _ z = f i ∧ (iR i.val).rTensor _ z = g i := fun i => by
      let eP := TensorProduct.prodLeft (ZMod 2) (ZMod 2) (A i.val) (B i.val) (V (m - i.val))
      have hex' := rTensor_exact (LinearMap.prod (iL i.val) (iR i.val)) (LinearMap.coprod (jL i.val) (jR i.val)) (hex i.val) (V := V (m - i.val))
      have hker : eP.symm (f i, g i) ∈ LinearMap.ker ((LinearMap.coprod (jL i.val) (jR i.val)).rTensor _) := by
        change (LinearMap.coprod (jL i.val) (jR i.val)).rTensor _ (eP.symm (f i, g i)) = 0
        rw [coprod_rTensor_symm]; exact h0 i
      obtain ⟨z, hz⟩ := hex' ▸ hker
      have hz' := congrArg eP hz; rw [LinearEquiv.apply_symm_apply, prodLeft_rTensor_prod] at hz'
      exact ⟨z, congrArg Prod.fst hz', congrArg Prod.snd hz'⟩
    choose z hz1 hz2 using hcoord; exact ⟨z, Prod.ext (funext hz1) (funext hz2)⟩
  · rintro ⟨z, hz⟩ i
    have h1 : f i = (iL i.val).rTensor _ (z i) := (congrFun (congrArg Prod.fst hz) i).symm
    have h2 : g i = (iR i.val).rTensor _ (z i) := (congrFun (congrArg Prod.snd hz) i).symm
    have hex' := rTensor_exact (LinearMap.prod (iL i.val) (iR i.val)) (LinearMap.coprod (jL i.val) (jR i.val)) (hex i.val) (V := V (m - i.val))
    let eP := TensorProduct.prodLeft (ZMod 2) (ZMod 2) (A i.val) (B i.val) (V (m - i.val))
    have hmem : eP.symm (f i, g i) ∈ LinearMap.range ((LinearMap.prod (iL i.val) (iR i.val)).rTensor (V (m - i.val))) :=
      ⟨z i, eP.injective (by rw [LinearEquiv.apply_symm_apply, prodLeft_rTensor_prod, h1, h2])⟩
    have hker : (LinearMap.coprod (jL i.val) (jR i.val)).rTensor (V (m - i.val)) (eP.symm (f i, g i)) = 0 :=
      LinearMap.mem_ker.mp (hex'.symm ▸ hmem)
    rw [coprod_rTensor_symm] at hker; exact hker

private lemma mvDom_exact_δ_gen {A B C D V : ℕ → Type*}
    [∀ k, AddCommMonoid (A k)] [∀ k, Module (ZMod 2) (A k)] [∀ k, AddCommMonoid (B k)] [∀ k, Module (ZMod 2) (B k)]
    [∀ k, AddCommMonoid (C k)] [∀ k, Module (ZMod 2) (C k)] [∀ k, AddCommMonoid (D k)] [∀ k, Module (ZMod 2) (D k)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)]
    (vCast : ∀ {a b : ℕ}, a = b → V a ≃ₗ[ZMod 2] V b)
    (jL : ∀ k, A k →ₗ[ZMod 2] C k) (jR : ∀ k, B k →ₗ[ZMod 2] C k) (δ : ∀ k, C k →ₗ[ZMod 2] D (k + 1))
    (hex : ∀ k, LinearMap.ker (δ k) = LinearMap.range (LinearMap.coprod (jL k) (jR k))) (m : ℕ) :
    LinearMap.ker (mvDomDeltaGen (V := V) vCast δ m) = LinearMap.range (mvDomSumGen (V := V) jL jR m) := by
  ext f; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro h0
    have hcoord : ∀ p : Fin (m + 1), ∃ ab : (A p.val ⊗[ZMod 2] V (m - p.val)) × (B p.val ⊗[ZMod 2] V (m - p.val)),
        (jL p.val).rTensor _ ab.1 + (jR p.val).rTensor _ ab.2 = f p := fun p => by
      let eC := LinearEquiv.lTensor (D (p.val + 1)) (vCast (Nat.succ_sub_succ_eq_sub m p.val).symm)
      have hδp : (δ p.val).rTensor (V (m - p.val)) (f p) = 0 :=
        eC.injective ((congrFun h0 p.succ).trans (map_zero eC).symm)
      have hex' := rTensor_exact (LinearMap.coprod (jL p.val) (jR p.val)) (δ p.val) (hex p.val) (V := V (m - p.val))
      obtain ⟨z, hz⟩ := hex' ▸ LinearMap.mem_ker.mpr hδp
      let eP := TensorProduct.prodLeft (ZMod 2) (ZMod 2) (A p.val) (B p.val) (V (m - p.val))
      refine ⟨eP z, ?_⟩; rw [← coprod_rTensor_symm, LinearEquiv.symm_apply_apply]; exact hz
    choose ab hab using hcoord; exact ⟨(fun p => (ab p).1, fun p => (ab p).2), funext hab⟩
  · rintro ⟨⟨f, g⟩, rfl⟩; funext i; refine Fin.cases rfl (fun p => ?_) i
    change LinearEquiv.lTensor (D (p.val + 1)) (vCast (Nat.succ_sub_succ_eq_sub m p.val).symm)
      ((δ p.val).rTensor (V (m - p.val)) ((jL p.val).rTensor _ (f p) + (jR p.val).rTensor _ (g p))) = 0
    have hex' := rTensor_exact (LinearMap.coprod (jL p.val) (jR p.val)) (δ p.val) (hex p.val) (V := V (m - p.val))
    let eP := TensorProduct.prodLeft (ZMod 2) (ZMod 2) (A p.val) (B p.val) (V (m - p.val))
    have h0' : (δ p.val).rTensor (V (m - p.val)) ((jL p.val).rTensor _ (f p) + (jR p.val).rTensor _ (g p)) = 0 :=
      LinearMap.mem_ker.mp (hex'.symm ▸ ⟨eP.symm (f p, g p), coprod_rTensor_symm _ _ (f p, g p)⟩)
    rw [h0', map_zero]

private lemma rTensor_lTensor_comm {X₁ X₂ V₁ V₂ : Type*}
    [AddCommMonoid X₁] [Module (ZMod 2) X₁] [AddCommMonoid X₂] [Module (ZMod 2) X₂]
    [AddCommMonoid V₁] [Module (ZMod 2) V₁] [AddCommMonoid V₂] [Module (ZMod 2) V₂]
    (φ : X₁ →ₗ[ZMod 2] X₂) (e : V₁ ≃ₗ[ZMod 2] V₂) (z : X₁ ⊗[ZMod 2] V₁) :
    φ.rTensor V₂ (LinearEquiv.lTensor X₁ e z) = LinearEquiv.lTensor X₂ e (φ.rTensor V₁ z) :=
  TensorProduct.induction_on z (by simp) (fun _ _ => rfl) (fun _ _ h1 h2 => by simp [map_add, h1, h2])

private lemma mvDom_exact_i_gen {A B C D V : ℕ → Type*}
    [∀ k, AddCommMonoid (A k)] [∀ k, Module (ZMod 2) (A k)] [∀ k, AddCommMonoid (B k)] [∀ k, Module (ZMod 2) (B k)]
    [∀ k, AddCommMonoid (C k)] [∀ k, Module (ZMod 2) (C k)] [∀ k, AddCommMonoid (D k)] [∀ k, Module (ZMod 2) (D k)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)]
    (vCast : ∀ {a b : ℕ}, a = b → V a ≃ₗ[ZMod 2] V b)
    (iL : ∀ k, D k →ₗ[ZMod 2] A k) (iR : ∀ k, D k →ₗ[ZMod 2] B k) (δ : ∀ k, C k →ₗ[ZMod 2] D (k + 1))
    (hinj0 : Function.Injective (iL 0))
    (hex : ∀ k, LinearMap.ker (LinearMap.prod (iL (k + 1)) (iR (k + 1))) = LinearMap.range (δ k)) (m : ℕ) :
    LinearMap.ker (mvDomInclGen (V := V) iL iR (m + 1)) = LinearMap.range (mvDomDeltaGen (V := V) vCast δ m) := by
  ext g; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro h0
    have h0_zero : g 0 = 0 := by
      have h1 : (iL 0).rTensor (V (m + 1)) (g 0) = 0 := congrFun (congrArg Prod.fst h0) 0
      have hker0 : LinearMap.ker (iL 0) = LinearMap.range (0 : PUnit.{1} →ₗ[ZMod 2] D 0) := by
        ext w; simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.zero_apply, exists_const]
        exact ⟨fun h => (hinj0 (h.trans (map_zero _).symm)).symm, fun h => by rw [← h, map_zero]⟩
      obtain ⟨u, hu⟩ := (rTensor_exact (0 : PUnit.{1} →ₗ[ZMod 2] D 0) (iL 0) hker0 (V := V (m + 1))) ▸ LinearMap.mem_ker.mpr h1
      rw [show (0 : PUnit.{1} →ₗ[ZMod 2] D 0).rTensor (V (m + 1)) = 0 from by ext; simp] at hu; exact hu.symm
    have hcoord : ∀ p : Fin (m + 1), ∃ f,
        LinearEquiv.lTensor (D (p.val + 1)) (vCast (Nat.succ_sub_succ_eq_sub m p.val).symm)
          ((δ p.val).rTensor (V (m - p.val)) f) = g p.succ := fun p => by
      have hsub : m + 1 - p.succ.val = m - p.val := Nat.succ_sub_succ_eq_sub m p.val
      let eC := LinearEquiv.lTensor (D (p.val + 1)) (vCast hsub.symm)
      have hex' := rTensor_exact (δ p.val) (LinearMap.prod (iL (p.val + 1)) (iR (p.val + 1))) (hex p.val) (V := V (m - p.val))
      let eP := TensorProduct.prodLeft (ZMod 2) (ZMod 2) (A (p.val + 1)) (B (p.val + 1)) (V (m + 1 - p.succ.val))
      have hker' : (LinearMap.prod (iL (p.val + 1)) (iR (p.val + 1))).rTensor (V (m + 1 - p.succ.val)) (g p.succ) = 0 := by
        apply eP.injective; rw [map_zero, prodLeft_rTensor_prod]
        exact Prod.ext (congrFun (congrArg Prod.fst h0) p.succ) (congrFun (congrArg Prod.snd h0) p.succ)
      have hker : (LinearMap.prod (iL (p.val + 1)) (iR (p.val + 1))).rTensor (V (m - p.val)) (eC.symm (g p.succ)) = 0 := by
        let eP2 := LinearEquiv.lTensor (A (p.val + 1) × B (p.val + 1)) (vCast hsub.symm)
        apply eP2.injective; rw [map_zero]
        have hnat : ∀ w, eP2 ((LinearMap.prod (iL (p.val + 1)) (iR (p.val + 1))).rTensor _ (eC.symm w)) =
            (LinearMap.prod (iL (p.val + 1)) (iR (p.val + 1))).rTensor _ w := fun w =>
          TensorProduct.induction_on w (by simp) (fun a b => by
            change (LinearMap.prod (iL (p.val + 1)) (iR (p.val + 1)) a) ⊗ₜ[ZMod 2] vCast hsub.symm ((vCast hsub.symm).symm b) = _
            rw [LinearEquiv.apply_symm_apply]; rfl) (fun _ _ h1 h2 => by simp [map_add, h1, h2])
        rw [hnat, hker']
      obtain ⟨f, hf⟩ := hex' ▸ LinearMap.mem_ker.mpr hker
      exact ⟨f, by rw [hf, LinearEquiv.apply_symm_apply]⟩
    choose f hf using hcoord
    exact ⟨f, funext fun i => Fin.cases h0_zero.symm hf i⟩
  · rintro ⟨f, rfl⟩
    refine Prod.ext
      (funext fun i => Fin.cases (by change (iL 0).rTensor _ 0 = 0; exact map_zero _) (fun p => ?_) i)
      (funext fun i => Fin.cases (by change (iR 0).rTensor _ 0 = 0; exact map_zero _) (fun p => ?_) i)
    · have hc : ∀ z, iL (p.val + 1) (δ p.val z) = 0 := fun z =>
        congrArg Prod.fst (LinearMap.mem_ker.mp (by rw [hex p.val]; exact ⟨z, rfl⟩))
      change (iL (p.val + 1)).rTensor _ (LinearEquiv.lTensor (D (p.val + 1)) (vCast (Nat.succ_sub_succ_eq_sub m p.val).symm) ((δ p.val).rTensor _ (f p))) = 0
      rw [rTensor_lTensor_comm, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        show (iL (p.val + 1)).comp (δ p.val) = 0 from LinearMap.ext hc]; simp
    · have hc : ∀ z, iR (p.val + 1) (δ p.val z) = 0 := fun z =>
        congrArg Prod.snd (LinearMap.mem_ker.mp (by rw [hex p.val]; exact ⟨z, rfl⟩))
      change (iR (p.val + 1)).rTensor _ (LinearEquiv.lTensor (D (p.val + 1)) (vCast (Nat.succ_sub_succ_eq_sub m p.val).symm) ((δ p.val).rTensor _ (f p))) = 0
      rw [rTensor_lTensor_comm, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        show (iR (p.val + 1)).comp (δ p.val) = 0 from LinearMap.ext hc]; simp

private lemma kunnethCompactMap_apply {W : Set M} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (n : ℕ) (x : KunnethCompactDomain W Y n) :
    kunnethCompactMap W Y n x =
      ∑ i : Fin (n + 1), compactCohomologyCast (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))
        (TensorProduct.lift (compactCrossProd W Y) (x i)) := rfl

private lemma compactCohomologyCastSet_symm_cancel {X : Type} [TopologicalSpace X] {W₁ W₂ : Set X}
    (hW : W₁ = W₂) (k : ℕ) (z : CompactCohomology W₁ k) :
    compactCohomologyCastSet hW.symm k (compactCohomologyCastSet hW k z) = z := by subst hW; rfl

private lemma mvDomSum_apply [T2Space M] {Y : Type} [TopologicalSpace Y] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (m : ℕ) (f : KunnethCompactDomain U Y m) (g : KunnethCompactDomain V Y m)
    (i : Fin (m + 1)) :
    mvDomSum hU hV m (f, g) i =
      (compactCohomologyPush hU Set.subset_union_left i.val).rTensor _ (f i) +
      (compactCohomologyPush hV Set.subset_union_right i.val).rTensor _ (g i) := rfl

private lemma mvDomIncl_fst [T2Space M] {Y : Type} [TopologicalSpace Y] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (m : ℕ) (x : KunnethCompactDomain (U ∩ V) Y m) (i : Fin (m + 1)) :
    (mvDomIncl hU hV m x).1 i = (compactCohomologyPush (hU.inter hV) Set.inter_subset_left i.val).rTensor _ (x i) := rfl

private lemma mvDomIncl_snd [T2Space M] {Y : Type} [TopologicalSpace Y] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (m : ℕ) (x : KunnethCompactDomain (U ∩ V) Y m) (i : Fin (m + 1)) :
    (mvDomIncl hU hV m x).2 i = (compactCohomologyPush (hU.inter hV) Set.inter_subset_right i.val).rTensor _ (x i) := rfl

private lemma mvCompactSum_eq [T2Space M] {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    mvCompactSum hU hV k = LinearMap.coprod (compactCohomologyPush hU Set.subset_union_left k)
      (compactCohomologyPush hV Set.subset_union_right k) := rfl

private lemma mvCompactIncl_eq [T2Space M] {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    mvCompactIncl hU hV k = LinearMap.prod (compactCohomologyPush (hU.inter hV) Set.inter_subset_left k)
      (compactCohomologyPush (hU.inter hV) Set.inter_subset_right k) := rfl

private lemma lift_compactCrossProd_push [T2Space M] {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {W₁ W₂ : Set M} (h1 : IsOpen W₁) (h12 : W₁ ⊆ W₂) {p q : ℕ}
    (w : CompactCohomology W₁ p ⊗[ZMod 2] topCohomology Y q) :
    TensorProduct.lift (compactCrossProd W₂ Y) ((compactCohomologyPush h1 h12 p).rTensor _ w) =
      compactCohomologyPush (h1.prod isOpen_univ) (Set.prod_mono h12 Set.Subset.rfl) (p + q)
        (TensorProduct.lift (compactCrossProd W₁ Y) w) :=
  TensorProduct.induction_on w (by simp)
    (fun a b => by
      rw [LinearMap.rTensor_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      exact compactCrossProd_push h1 h12 a b)
    (fun _ _ h1 h2 => by simp [map_add, h1, h2])

private lemma kunnethCompactMap_comm_i [T2Space M] {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (m : ℕ) (x : KunnethCompactDomain (U ∩ V) Y m) :
    (LinearMap.prodMap (kunnethCompactMap U Y m) (kunnethCompactMap V Y m)) (mvDomIncl hU hV m x) =
      (mvCompactIncl (hU.prod isOpen_univ) (hV.prod isOpen_univ) m)
        (compactCohomologyCastSet (Set.inter_prod : (U ∩ V) ×ˢ (Set.univ : Set Y) = _) m (kunnethCompactMap (U ∩ V) Y m x)) := by
  have hcast_push : ∀ {W₁ W₂ W₃ : Set (M × Y)} (h1 : IsOpen W₁) (h12 : W₁ ⊆ W₂) (h13 : W₁ = W₃) {k l : ℕ} (hk : k = l) (z : CompactCohomology W₁ k),
      compactCohomologyPush (h13 ▸ h1) (h13 ▸ h12) l (compactCohomologyCastSet h13 l (compactCohomologyCast hk z)) =
        compactCohomologyCast hk (compactCohomologyPush h1 h12 k z) := by rintro _ _ _ _ _ rfl _ _ rfl _; rfl
  rw [LinearMap.prodMap_apply, mvCompactIncl_eq, LinearMap.prod_apply]
  refine Prod.ext ?_ ?_
  · dsimp only [Function.prod]
    rw [kunnethCompactMap_apply, kunnethCompactMap_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mvDomIncl_fst, hcast_push ((hU.inter hV).prod isOpen_univ) (Set.prod_mono Set.inter_subset_left Set.Subset.rfl) Set.inter_prod,
      lift_compactCrossProd_push (hU.inter hV) Set.inter_subset_left]
  · dsimp only [Function.prod]
    rw [kunnethCompactMap_apply, kunnethCompactMap_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mvDomIncl_snd, hcast_push ((hU.inter hV).prod isOpen_univ) (Set.prod_mono Set.inter_subset_right Set.Subset.rfl) Set.inter_prod,
      lift_compactCrossProd_push (hU.inter hV) Set.inter_subset_right]

set_option maxHeartbeats 400000 in
private lemma kunnethCompactMap_comm_j [T2Space M] {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (m : ℕ) (x : KunnethCompactDomain U Y m × KunnethCompactDomain V Y m) :
    kunnethCompactMap (U ∪ V) Y m (mvDomSum hU hV m x) =
      compactCohomologyCastSet (Set.union_prod : (U ∪ V) ×ˢ (Set.univ : Set Y) = _).symm m
        (mvCompactSum (hU.prod isOpen_univ) (hV.prod isOpen_univ) m
          ((LinearMap.prodMap (kunnethCompactMap U Y m) (kunnethCompactMap V Y m)) x)) := by
  rcases x with ⟨f, g⟩
  have hcast_push_tgt : ∀ {W₁ W₂ W₃ : Set (M × Y)} (h1 : IsOpen W₁) (h12 : W₁ ⊆ W₂) (h23 : W₂ = W₃) {k l : ℕ} (hk : k = l) (z : CompactCohomology W₁ k),
      compactCohomologyCastSet h23 l (compactCohomologyPush h1 h12 l (compactCohomologyCast hk z)) =
        compactCohomologyCast hk (compactCohomologyPush h1 (h23 ▸ h12) k z) := by rintro _ _ _ _ _ rfl _ _ rfl _; rfl
  let cUV := compactCohomologyCastSet (Set.union_prod : (U ∪ V) ×ˢ (Set.univ : Set Y) = _).symm m
  let pU := compactCohomologyPush (hU.prod isOpen_univ)
    (Set.subset_union_left : U ×ˢ (Set.univ : Set Y) ⊆ (U ×ˢ Set.univ) ∪ (V ×ˢ Set.univ)) m
  let pV := compactCohomologyPush (hV.prod isOpen_univ)
    (Set.subset_union_right : V ×ˢ (Set.univ : Set Y) ⊆ (U ×ˢ Set.univ) ∪ (V ×ˢ Set.univ)) m
  rw [LinearMap.prodMap_apply, mvCompactSum_eq, LinearMap.coprod_apply]
  change kunnethCompactMap (U ∪ V) Y m (mvDomSum hU hV m (f, g)) =
    cUV (pU (kunnethCompactMap U Y m f) + pV (kunnethCompactMap V Y m g))
  rw [map_add cUV, kunnethCompactMap_apply, kunnethCompactMap_apply, kunnethCompactMap_apply,
    map_sum pU, map_sum pV, map_sum cUV, map_sum cUV, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mvDomSum_apply, map_add, map_add,
    lift_compactCrossProd_push hU Set.subset_union_left,
    lift_compactCrossProd_push hV Set.subset_union_right]
  exact congrArg₂ (· + ·)
    (hcast_push_tgt (hU.prod isOpen_univ) Set.subset_union_left Set.union_prod.symm _ _).symm
    (hcast_push_tgt (hV.prod isOpen_univ) Set.subset_union_right Set.union_prod.symm _ _).symm

set_option maxHeartbeats 400000 in
private lemma kunnethCompactMap_comm_δ [T2Space M] [LocallyCompactSpace M]
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (m : ℕ) (x : KunnethCompactDomain (U ∪ V) Y m) :
    kunnethCompactMap (U ∩ V) Y (m + 1) (mvDomDelta hU hV m x) =
      compactCohomologyCastSet (Set.inter_prod : (U ∩ V) ×ˢ (Set.univ : Set Y) = _).symm (m + 1)
        (mvCompactDelta (hU.prod isOpen_univ) (hV.prod isOpen_univ) m
          (compactCohomologyCastSet (Set.union_prod : (U ∪ V) ×ˢ (Set.univ : Set Y) = _) m
            (kunnethCompactMap (U ∪ V) Y m x))) := by
  let δC : ∀ k, CompactCohomology ((U ∪ V) ×ˢ (Set.univ : Set Y)) k →ₗ[ZMod 2] CompactCohomology ((U ∩ V) ×ˢ (Set.univ : Set Y)) (k + 1) :=
    fun k => (compactCohomologyCastSet (Set.inter_prod : (U ∩ V) ×ˢ (Set.univ : Set Y) = _).symm (k + 1)).toLinearMap.comp
      ((mvCompactDelta (hU.prod isOpen_univ) (hV.prod isOpen_univ) k).comp
        (compactCohomologyCastSet (Set.union_prod : (U ∪ V) ×ˢ (Set.univ : Set Y) = _) k).toLinearMap)
  have hδ_cast : ∀ {k l : ℕ} (hk : k = l) (w : CompactCohomology ((U ∪ V) ×ˢ (Set.univ : Set Y)) k),
      δC l (compactCohomologyCast hk w) = compactCohomologyCast (congrArg (· + 1) hk) (δC k w) := by rintro _ _ rfl _; rfl
  have hcc : ∀ {k l r : ℕ} (h1 : k = l) (h2 : l = r) (w : CompactCohomology ((U ∩ V) ×ˢ (Set.univ : Set Y)) k),
      compactCohomologyCast h2 (compactCohomologyCast h1 w) = compactCohomologyCast (h1.trans h2) w := by rintro _ _ _ rfl rfl _; rfl
  have hcross_cast : ∀ {p q₁ q₂ : ℕ} (hq : q₁ = q₂) (a : CompactCohomology (U ∩ V) p) (b : topCohomology Y q₁),
      compactCrossProd (U ∩ V) Y a (topCohomologyCast hq b) =
        compactCohomologyCast (congrArg (p + ·) hq) (compactCrossProd (U ∩ V) Y a b) := by rintro _ _ _ rfl _ _; rfl
  change kunnethCompactMap (U ∩ V) Y (m + 1) (mvDomDelta hU hV m x) = δC m (kunnethCompactMap (U ∪ V) Y m x)
  rw [kunnethCompactMap_apply, kunnethCompactMap_apply, Fin.sum_univ_succ, map_sum (δC m),
    mvDomDelta_zero, map_zero, map_zero, zero_add]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mvDomDelta_succ]
  refine TensorProduct.induction_on (x p) (by simp) (fun a b => ?_) (fun _ _ h1 h2 => by simp [map_add, h1, h2])
  have hterm : TensorProduct.lift (compactCrossProd (U ∩ V) Y)
      (LinearEquiv.lTensor (CompactCohomology (U ∩ V) (p.val + 1)) (topCohomologyCast (Nat.succ_sub_succ_eq_sub m p.val).symm)
        ((mvCompactDelta hU hV p.val).rTensor (topCohomology Y (m - p.val)) (a ⊗ₜ[ZMod 2] b))) =
      compactCrossProd (U ∩ V) Y (mvCompactDelta hU hV p.val a) (topCohomologyCast (Nat.succ_sub_succ_eq_sub m p.val).symm b) := by
    rw [LinearMap.rTensor_tmul, LinearEquiv.lTensor_tmul, TensorProduct.lift.tmul]
  have hterm2 : TensorProduct.lift (compactCrossProd (U ∪ V) Y) (a ⊗ₜ[ZMod 2] b) = compactCrossProd (U ∪ V) Y a b :=
    TensorProduct.lift.tmul a b
  rw [hterm, hterm2, hcross_cast, hcc, hδ_cast, compactCrossProd_mvCompactDelta hU hV a b, hcc]; rfl

private lemma add_self_zmod2 {A : Type*} [AddCommMonoid A] [Module (ZMod 2) A] (x : A) : x + x = 0 := by
  have := congrArg (· • x) (show (1 : ZMod 2) + 1 = 0 by decide); simpa [add_smul] using this

private lemma eq_of_add_eq_zero_zmod2 {A : Type*} [AddCommMonoid A] [Module (ZMod 2) A] {x y : A} (h : x + y = 0) :
    x = y := by
  calc x = x + (y + y) := by rw [add_self_zmod2, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

private theorem fiveLemmaMod2 {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
    [AddCommMonoid A₁] [Module (ZMod 2) A₁] [AddCommMonoid A₂] [Module (ZMod 2) A₂]
    [AddCommMonoid A₃] [Module (ZMod 2) A₃] [AddCommMonoid A₄] [Module (ZMod 2) A₄]
    [AddCommMonoid A₅] [Module (ZMod 2) A₅] [AddCommMonoid B₁] [Module (ZMod 2) B₁]
    [AddCommMonoid B₂] [Module (ZMod 2) B₂] [AddCommMonoid B₃] [Module (ZMod 2) B₃]
    [AddCommMonoid B₄] [Module (ZMod 2) B₄] [AddCommMonoid B₅] [Module (ZMod 2) B₅]
    (a₁ : A₁ →ₗ[ZMod 2] A₂) (a₂ : A₂ →ₗ[ZMod 2] A₃) (a₃ : A₃ →ₗ[ZMod 2] A₄) (a₄ : A₄ →ₗ[ZMod 2] A₅)
    (b₁ : B₁ →ₗ[ZMod 2] B₂) (b₂ : B₂ →ₗ[ZMod 2] B₃) (b₃ : B₃ →ₗ[ZMod 2] B₄) (b₄ : B₄ →ₗ[ZMod 2] B₅)
    (f₁ : A₁ →ₗ[ZMod 2] B₁) (f₂ : A₂ →ₗ[ZMod 2] B₂) (f₃ : A₃ →ₗ[ZMod 2] B₃)
    (f₄ : A₄ →ₗ[ZMod 2] B₄) (f₅ : A₅ →ₗ[ZMod 2] B₅)
    (hc₁ : ∀ x, f₂ (a₁ x) = b₁ (f₁ x)) (hc₂ : ∀ x, f₃ (a₂ x) = b₂ (f₂ x))
    (hc₃ : ∀ x, f₄ (a₃ x) = b₃ (f₃ x)) (hc₄ : ∀ x, f₅ (a₄ x) = b₄ (f₄ x))
    (hexA₂ : LinearMap.ker a₂ = LinearMap.range a₁) (hexA₃ : LinearMap.ker a₃ = LinearMap.range a₂)
    (hexA₄ : LinearMap.ker a₄ = LinearMap.range a₃) (hexB₂ : LinearMap.ker b₂ = LinearMap.range b₁)
    (hexB₃ : LinearMap.ker b₃ = LinearMap.range b₂) (hexB₄ : LinearMap.ker b₄ = LinearMap.range b₃)
    (hf₁ : Function.Bijective f₁) (hf₂ : Function.Bijective f₂)
    (hf₄ : Function.Bijective f₄) (hf₅ : Function.Bijective f₅) : Function.Bijective f₃ := by
  refine ⟨fun x y hxy => eq_of_add_eq_zero_zmod2 ?_, fun y => ?_⟩
  · have h0 : f₃ (x + y) = 0 := by rw [map_add, hxy, add_self_zmod2]
    have ha₃ : a₃ (x + y) = 0 := hf₄.1 (by rw [hc₃, h0, map_zero, map_zero])
    obtain ⟨u, hu⟩ : x + y ∈ LinearMap.range a₂ := hexA₃ ▸ ha₃
    have hb₂ : f₂ u ∈ LinearMap.ker b₂ := by change b₂ (f₂ u) = 0; rw [← hc₂, hu, h0]
    obtain ⟨v, hv⟩ : f₂ u ∈ LinearMap.range b₁ := hexB₂ ▸ hb₂
    obtain ⟨w, rfl⟩ := hf₁.2 v
    have huw : u = a₁ w := hf₂.1 (by rw [hc₁, hv])
    rw [← hu, huw]; exact LinearMap.mem_ker.mp (hexA₂.symm ▸ ⟨w, rfl⟩)
  · obtain ⟨x₄, hx₄⟩ := hf₄.2 (b₃ y)
    have ha₄ : a₄ x₄ = 0 := hf₅.1 (by
      rw [hc₄, hx₄, map_zero]; exact LinearMap.mem_ker.mp (hexB₄.symm ▸ ⟨y, rfl⟩))
    obtain ⟨x₃, rfl⟩ : x₄ ∈ LinearMap.range a₃ := hexA₄ ▸ ha₄
    have hdiff : y + f₃ x₃ ∈ LinearMap.ker b₃ := by
      change b₃ (y + f₃ x₃) = 0; rw [map_add, ← hc₃, hx₄, add_self_zmod2]
    obtain ⟨u₂, hu₂⟩ : y + f₃ x₃ ∈ LinearMap.range b₂ := hexB₃ ▸ hdiff
    obtain ⟨x₂, rfl⟩ := hf₂.2 u₂
    refine ⟨x₃ + a₂ x₂, ?_⟩
    rw [map_add, hc₂, hu₂, add_comm y (f₃ x₃), ← add_assoc, add_self_zmod2, zero_add]

private lemma kunneth_fiveLemma_gen
    {A B C D V : ℕ → Type*}
    [∀ k, AddCommMonoid (A k)] [∀ k, Module (ZMod 2) (A k)]
    [∀ k, AddCommMonoid (B k)] [∀ k, Module (ZMod 2) (B k)]
    [∀ k, AddCommMonoid (C k)] [∀ k, Module (ZMod 2) (C k)]
    [∀ k, AddCommMonoid (D k)] [∀ k, Module (ZMod 2) (D k)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)]
    {TA TB TC TD : ℕ → Type*}
    [∀ k, AddCommMonoid (TA k)] [∀ k, Module (ZMod 2) (TA k)]
    [∀ k, AddCommMonoid (TB k)] [∀ k, Module (ZMod 2) (TB k)]
    [∀ k, AddCommMonoid (TC k)] [∀ k, Module (ZMod 2) (TC k)]
    [∀ k, AddCommMonoid (TD k)] [∀ k, Module (ZMod 2) (TD k)]
    (vCast : ∀ {a b : ℕ}, a = b → V a ≃ₗ[ZMod 2] V b)
    (iL : ∀ k, D k →ₗ[ZMod 2] A k) (iR : ∀ k, D k →ₗ[ZMod 2] B k)
    (jL : ∀ k, A k →ₗ[ZMod 2] C k) (jR : ∀ k, B k →ₗ[ZMod 2] C k)
    (δ : ∀ k, C k →ₗ[ZMod 2] D (k + 1))
    (hinj0 : Function.Injective (iL 0))
    (hexJ : ∀ k, LinearMap.ker (LinearMap.coprod (jL k) (jR k)) = LinearMap.range (LinearMap.prod (iL k) (iR k)))
    (hexΔ : ∀ k, LinearMap.ker (δ k) = LinearMap.range (LinearMap.coprod (jL k) (jR k)))
    (hexI : ∀ k, LinearMap.ker (LinearMap.prod (iL (k + 1)) (iR (k + 1))) = LinearMap.range (δ k))
    (n : ℕ)
    (b₁ : TD n →ₗ[ZMod 2] TA n × TB n) (b₂ : TA n × TB n →ₗ[ZMod 2] TC n)
    (b₃ : TC n →ₗ[ZMod 2] TD (n + 1)) (b₄ : TD (n + 1) →ₗ[ZMod 2] TA (n + 1) × TB (n + 1))
    (fD : ∀ m, (∀ i : Fin (m + 1), D i.val ⊗[ZMod 2] V (m - i.val)) →ₗ[ZMod 2] TD m)
    (fA : ∀ m, (∀ i : Fin (m + 1), A i.val ⊗[ZMod 2] V (m - i.val)) →ₗ[ZMod 2] TA m)
    (fB : ∀ m, (∀ i : Fin (m + 1), B i.val ⊗[ZMod 2] V (m - i.val)) →ₗ[ZMod 2] TB m)
    (fC : ∀ m, (∀ i : Fin (m + 1), C i.val ⊗[ZMod 2] V (m - i.val)) →ₗ[ZMod 2] TC m)
    (hc₁ : ∀ x, LinearMap.prodMap (fA n) (fB n) (mvDomInclGen (V := V) iL iR n x) = b₁ (fD n x))
    (hc₂ : ∀ x, fC n (mvDomSumGen (V := V) jL jR n x) = b₂ (LinearMap.prodMap (fA n) (fB n) x))
    (hc₃ : ∀ x, fD (n + 1) (mvDomDeltaGen (V := V) vCast δ n x) = b₃ (fC n x))
    (hc₄ : ∀ x, LinearMap.prodMap (fA (n + 1)) (fB (n + 1)) (mvDomInclGen (V := V) iL iR (n + 1) x) = b₄ (fD (n + 1) x))
    (hexB₂ : LinearMap.ker b₂ = LinearMap.range b₁)
    (hexB₃ : LinearMap.ker b₃ = LinearMap.range b₂)
    (hexB₄ : LinearMap.ker b₄ = LinearMap.range b₃)
    (hbA : ∀ m, Function.Bijective (fA m)) (hbB : ∀ m, Function.Bijective (fB m))
    (hbD : ∀ m, Function.Bijective (fD m)) :
    Function.Bijective (fC n) := by
  have hprod : ∀ m, Function.Bijective (LinearMap.prodMap (fA m) (fB m)) :=
    fun m => ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => Prod.ext ((hbA m).1 (congrArg Prod.fst h)) ((hbB m).1 (congrArg Prod.snd h)),
      fun ⟨x, y⟩ => let ⟨a, ha⟩ := (hbA m).2 x; let ⟨b, hb⟩ := (hbB m).2 y; ⟨(a, b), Prod.ext ha hb⟩⟩
  exact fiveLemmaMod2
    (mvDomInclGen (V := V) iL iR n) (mvDomSumGen (V := V) jL jR n)
    (mvDomDeltaGen (V := V) vCast δ n) (mvDomInclGen (V := V) iL iR (n + 1))
    b₁ b₂ b₃ b₄
    (fD n) (LinearMap.prodMap (fA n) (fB n)) (fC n) (fD (n + 1)) (LinearMap.prodMap (fA (n + 1)) (fB (n + 1)))
    hc₁ hc₂ hc₃ hc₄
    (mvDom_exact_j_gen (V := V) iL iR jL jR hexJ n)
    (mvDom_exact_δ_gen (V := V) vCast jL jR δ hexΔ n)
    (mvDom_exact_i_gen (V := V) vCast iL iR δ hinj0 hexI n)
    hexB₂ hexB₃ hexB₄ (hbD n) (hprod n) (hbD (n + 1)) (hprod (n + 1))

private lemma mvTarget_exact_j [T2Space M] [LocallyCompactSpace M] {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    LinearMap.ker ((compactCohomologyCastSet (Set.union_prod : (U ∪ V) ×ˢ (Set.univ : Set Y) = _).symm n).toLinearMap.comp
      (mvCompactSum (hU.prod isOpen_univ) (hV.prod isOpen_univ) n)) =
    LinearMap.range ((mvCompactIncl (hU.prod isOpen_univ) (hV.prod isOpen_univ) n).comp
      (compactCohomologyCastSet (Set.inter_prod : (U ∩ V) ×ˢ (Set.univ : Set Y) = _) n).toLinearMap) := by
  ext p; simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe, EmbeddingLike.map_eq_zero_iff]
  rw [← LinearMap.mem_ker, mvCompact_exact_j (hU.prod isOpen_univ) (hV.prod isOpen_univ) n]
  exact ⟨fun ⟨z, hz⟩ => ⟨(compactCohomologyCastSet Set.inter_prod n).symm z, by rw [LinearEquiv.apply_symm_apply]; exact hz⟩,
    fun ⟨z, hz⟩ => ⟨compactCohomologyCastSet Set.inter_prod n z, hz⟩⟩

private lemma mvTarget_exact_δ [T2Space M] [LocallyCompactSpace M] {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    LinearMap.ker ((compactCohomologyCastSet (Set.inter_prod : (U ∩ V) ×ˢ (Set.univ : Set Y) = _).symm (n + 1)).toLinearMap.comp
      ((mvCompactDelta (hU.prod isOpen_univ) (hV.prod isOpen_univ) n).comp
        (compactCohomologyCastSet (Set.union_prod : (U ∪ V) ×ˢ (Set.univ : Set Y) = _) n).toLinearMap)) =
    LinearMap.range ((compactCohomologyCastSet (Set.union_prod : (U ∪ V) ×ˢ (Set.univ : Set Y) = _).symm n).toLinearMap.comp
      (mvCompactSum (hU.prod isOpen_univ) (hV.prod isOpen_univ) n)) := by
  ext z; simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe, EmbeddingLike.map_eq_zero_iff]
  rw [← LinearMap.mem_ker, mvCompact_exact_δ (hU.prod isOpen_univ) (hV.prod isOpen_univ) n]
  exact ⟨fun ⟨p, hp⟩ => ⟨p, by rw [hp, compactCohomologyCastSet_symm_cancel Set.union_prod]⟩,
    fun ⟨p, hp⟩ => ⟨p, by rw [← hp, compactCohomologyCastSet_symm_cancel Set.union_prod.symm]⟩⟩

private lemma mvTarget_exact_i [T2Space M] [LocallyCompactSpace M] {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    LinearMap.ker ((mvCompactIncl (hU.prod isOpen_univ) (hV.prod isOpen_univ) (n + 1)).comp
      (compactCohomologyCastSet (Set.inter_prod : (U ∩ V) ×ˢ (Set.univ : Set Y) = _) (n + 1)).toLinearMap) =
    LinearMap.range ((compactCohomologyCastSet (Set.inter_prod : (U ∩ V) ×ˢ (Set.univ : Set Y) = _).symm (n + 1)).toLinearMap.comp
      ((mvCompactDelta (hU.prod isOpen_univ) (hV.prod isOpen_univ) n).comp
        (compactCohomologyCastSet (Set.union_prod : (U ∪ V) ×ˢ (Set.univ : Set Y) = _) n).toLinearMap)) := by
  ext z; simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← LinearMap.mem_ker, mvCompact_exact_i (hU.prod isOpen_univ) (hV.prod isOpen_univ) n]
  exact ⟨fun ⟨w, hw⟩ => ⟨compactCohomologyCastSet Set.union_prod.symm n w, by
      rw [compactCohomologyCastSet_symm_cancel Set.union_prod.symm, hw, compactCohomologyCastSet_symm_cancel Set.inter_prod]⟩,
    fun ⟨w, hw⟩ => ⟨compactCohomologyCastSet Set.union_prod n w, by
      rw [← hw, compactCohomologyCastSet_symm_cancel Set.inter_prod.symm]⟩⟩

/-- **Mayer–Vietoris Gluing for `kunnethCompactMap`:** if `kunnethCompactMap` is bijective on `U`,
`V`, and `U ∩ V` in all degrees, then it is bijective on `U ∪ V` in all degrees. -/
theorem kunnethCompactMap_union_bijective [T2Space M] [LocallyCompactSpace M]
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hbU : ∀ n, Function.Bijective (kunnethCompactMap U Y n))
    (hbV : ∀ n, Function.Bijective (kunnethCompactMap V Y n))
    (hbUV : ∀ n, Function.Bijective (kunnethCompactMap (U ∩ V) Y n)) (n : ℕ) :
    Function.Bijective (kunnethCompactMap (U ∪ V) Y n) := by
  let hInterProd : (U ∩ V) ×ˢ (Set.univ : Set Y) = (U ×ˢ Set.univ) ∩ (V ×ˢ Set.univ) := Set.inter_prod
  let hUnionProd : (U ∪ V) ×ˢ (Set.univ : Set Y) = (U ×ˢ Set.univ) ∪ (V ×ˢ Set.univ) := Set.union_prod
  let b₁ := (mvCompactIncl (hU.prod isOpen_univ) (hV.prod isOpen_univ) n).comp
    (compactCohomologyCastSet hInterProd n).toLinearMap
  let b₂ := (compactCohomologyCastSet hUnionProd.symm n).toLinearMap.comp
    (mvCompactSum (hU.prod isOpen_univ) (hV.prod isOpen_univ) n)
  let b₃ := (compactCohomologyCastSet hInterProd.symm (n + 1)).toLinearMap.comp
    ((mvCompactDelta (hU.prod isOpen_univ) (hV.prod isOpen_univ) n).comp
      (compactCohomologyCastSet hUnionProd n).toLinearMap)
  let b₄ := (mvCompactIncl (hU.prod isOpen_univ) (hV.prod isOpen_univ) (n + 1)).comp
    (compactCohomologyCastSet hInterProd (n + 1)).toLinearMap
  exact kunneth_fiveLemma_gen
    (A := CompactCohomology U) (B := CompactCohomology V)
    (C := CompactCohomology (U ∪ V)) (D := CompactCohomology (U ∩ V)) (V := topCohomology Y)
    (TA := CompactCohomology (U ×ˢ Set.univ)) (TB := CompactCohomology (V ×ˢ Set.univ))
    (TC := CompactCohomology ((U ∪ V) ×ˢ Set.univ)) (TD := CompactCohomology ((U ∩ V) ×ˢ Set.univ))
    (topCohomologyCast (Y := Y))
    (fun k => compactCohomologyPush (hU.inter hV) Set.inter_subset_left k)
    (fun k => compactCohomologyPush (hU.inter hV) Set.inter_subset_right k)
    (fun k => compactCohomologyPush hU Set.subset_union_left k)
    (fun k => compactCohomologyPush hV Set.subset_union_right k)
    (mvCompactDelta hU hV)
    (compactCohomologyPush_zero_injective (hU.inter hV) Set.inter_subset_left)
    (fun k => by rw [← mvCompactSum_eq, ← mvCompactIncl_eq]; exact mvCompact_exact_j hU hV k)
    (fun k => by rw [← mvCompactSum_eq]; exact mvCompact_exact_δ hU hV k)
    (fun k => by rw [← mvCompactIncl_eq]; exact mvCompact_exact_i hU hV k)
    n b₁ b₂ b₃ b₄
    (kunnethCompactMap (U ∩ V) Y) (kunnethCompactMap U Y) (kunnethCompactMap V Y) (kunnethCompactMap (U ∪ V) Y)
    (kunnethCompactMap_comm_i hU hV n) (kunnethCompactMap_comm_j hU hV n)
    (kunnethCompactMap_comm_δ hU hV n) (kunnethCompactMap_comm_i hU hV (n + 1))
    (mvTarget_exact_j hU hV n) (mvTarget_exact_δ hU hV n) (mvTarget_exact_i hU hV n)
    hbU hbV hbUV

end Gluing

end

end SymmetryPhysics.Topology.GeometricBordism.Kunneth
