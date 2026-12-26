/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Topology.VectorBundle.Riemannian
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.GrassmannianManifold

/-!
# Tautological Vector Bundles over Real Grassmannians and Real Projective Spaces

Building directly on Mathlib's `FiberBundle`, `VectorBundle ℝ`, `VectorBundle.pullback`, and
`IsContinuousRiemannianBundle`, this module constructs:

1. **Tautological `k`-plane bundle `TautFiber k N` over `Grassmannian k N`:**
   the fiber at `P ∈ Gr_k(ℝ^N)` is the `k`-dimensional subspace `{v ∈ ℝ^N | P v = v}` with the
   ambient Euclidean inner product, equipped with `FiberBundle`, `VectorBundle ℝ`, and
   `IsContinuousRiemannianBundle` instances over the graph charts of `GrassmannianManifold`.
2. **Tautological line bundle `TautLineFiber n` over `RealProjManifold n`:**
   defined as the Mathlib pullback `(realProjHomeomorphGrassmannian n) *ᵖ (TautFiber 1 (n + 1))`,
   inheriting `FiberBundle`, `VectorBundle ℝ`, and continuous fiber norm.
-/

noncomputable section

open Matrix Set Metric FiberBundle Topology
open scoped Manifold

namespace SymmetryPhysics.Topology.GeometricBordism.Thom

open SymmetryPhysics.Topology.GeometricBordism.Generators

/-! ### 1. Tautological Subspaces and Total Space Topology -/

/-- The `k`-dimensional subspace `range P = {v ∈ ℝ^N | P v = v}` associated to `P ∈ Gr_k(ℝ^N)`. -/
def TautSubmodule {k N : ℕ} (P : Grassmannian k N) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) where
  carrier := {v | P.1 *ᵥ v = v}
  add_mem' {u v} hu hv := by
    change P.1 *ᵥ (u + v : Fin N → ℝ) = (u + v : Fin N → ℝ)
    rw [Matrix.mulVec_add, hu, hv]
  zero_mem' := by
    change P.1 *ᵥ (0 : Fin N → ℝ) = 0
    exact Matrix.mulVec_zero _
  smul_mem' c {v} hv := by
    change P.1 *ᵥ (c • (v : Fin N → ℝ)) = c • (v : Fin N → ℝ)
    rw [Matrix.mulVec_smul, hv]

/-- Fiber of the tautological `k`-plane bundle over `P ∈ Gr_k(ℝ^N)`. -/
def TautFiber (k N : ℕ) (P : Grassmannian k N) : Type := ↥(TautSubmodule P)

instance instNormedAddCommGroupTautFiber (k N : ℕ) (P : Grassmannian k N) :
    NormedAddCommGroup (TautFiber k N P) :=
  inferInstanceAs (NormedAddCommGroup ↥(TautSubmodule P))

instance instInnerProductSpaceTautFiber (k N : ℕ) (P : Grassmannian k N) :
    InnerProductSpace ℝ (TautFiber k N P) :=
  inferInstanceAs (InnerProductSpace ℝ ↥(TautSubmodule P))

/-- Ambient embedding `TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N) → Gr_k(ℝ^N) × ℝ^N`. -/
def tautEmbed (k N : ℕ)
    (p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) :
    Grassmannian k N × EuclideanSpace ℝ (Fin N) :=
  (p.1, p.2.1)

instance instTopologicalSpaceTautTotal (k N : ℕ) :
    TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) :=
  TopologicalSpace.induced (tautEmbed k N) inferInstance

lemma isInducing_tautEmbed (k N : ℕ) : IsInducing (tautEmbed k N) := ⟨rfl⟩

lemma injective_tautEmbed (k N : ℕ) : Function.Injective (tautEmbed k N) := by
  rintro ⟨P₁, v₁⟩ ⟨P₂, v₂⟩ h
  have h1 : P₁ = P₂ := congrArg Prod.fst h
  subst h1
  have h2 : v₁.1 = v₂.1 := congrArg Prod.snd h
  exact congrArg (Bundle.TotalSpace.mk P₁) (Subtype.ext h2)

instance instT2SpaceTautTotal (k N : ℕ) :
    T2Space (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) :=
  T2Space.of_injective_continuous (injective_tautEmbed k N) (isInducing_tautEmbed k N).continuous

/-- The fiber norm on the tautological bundle is continuous on the total space. -/
lemma continuous_tautFiber_norm (k N : ℕ) :
    Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N) => ‖p.2‖) := by
  have heq : (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N) => ‖p.2‖) =
      fun p => ‖(tautEmbed k N p).2‖ := funext fun _ => rfl
  rw [heq]
  exact continuous_norm.comp (continuous_snd.comp (isInducing_tautEmbed k N).continuous)

/-! ### 2. Local Trivializations over Graph Charts -/

/-- Coordinate projection `ℝ^N → ℝ^k` extracting the `e(inl ·)` entries. -/
def tautProj {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N)
    (v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm (fun a => v (e (Sum.inl a)))

/-- Lift `w ∈ ℝ^k` into the fiber `TautFiber k N P` using `P *ᵥ (e_inl ((block11 e P)⁻¹ *ᵥ w))`. -/
def tautLift {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N) (P : Grassmannian k N)
    (w : EuclideanSpace ℝ (Fin k)) : TautFiber k N P :=
  let u : Fin N → ℝ := fun i =>
    match e.symm i with
    | Sum.inl a => ((block11 e P.1)⁻¹ *ᵥ w) a
    | Sum.inr _ => 0
  ⟨(EuclideanSpace.equiv (Fin N) ℝ).symm (P.1 *ᵥ u), by
    change P.1 *ᵥ (P.1 *ᵥ u) = P.1 *ᵥ u
    rw [Matrix.mulVec_mulVec, P.2.2.1]⟩

private lemma tautLift_val_eq_col {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N)
    (P : Grassmannian k N) (w : EuclideanSpace ℝ (Fin k)) (i : Fin N) :
    (tautLift e P w).1 i =
      ∑ a : Fin k, P.1 i (e (Sum.inl a)) * ((block11 e P.1)⁻¹ *ᵥ w) a := by
  change (P.1 *ᵥ fun j => match e.symm j with
    | Sum.inl a => ((block11 e P.1)⁻¹ *ᵥ w) a | Sum.inr _ => 0) i = _
  rw [Matrix.mulVec, dotProduct, ← e.sum_comp]
  simp [Fintype.sum_sum_type]

lemma tautProj_tautLift {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N)
    {P : Grassmannian k N} (hP : P ∈ grChartSource e) (w : EuclideanSpace ℝ (Fin k)) :
    tautProj e (tautLift e P w).1 = w := by
  apply PiLp.ext; intro a
  change (tautLift e P w).1 (e (Sum.inl a)) = w a
  rw [tautLift_val_eq_col]
  have hmul : ((block11 e P.1 * (block11 e P.1)⁻¹) *ᵥ w) a = w a := by
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP), Matrix.one_mulVec]
  rw [← hmul, ← Matrix.mulVec_mulVec]
  rfl

lemma tautLift_tautProj {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N)
    {P : Grassmannian k N} (hP : P ∈ grChartSource e) (v : TautFiber k N P) :
    tautLift e P (tautProj e v.1) = v := by
  set P₁₁ := block11 e P.1
  set A := block21 e P.1 * P₁₁⁻¹
  have hunit : IsUnit P₁₁.det := isUnit_iff_ne_zero.mpr hP
  have hinv_P₁₁ : P₁₁⁻¹ * P₁₁ = 1 := Matrix.nonsing_inv_mul P₁₁ hunit
  have hP_eq : P = graphProj e A := (graphProj_chart_eq e P hP).symm
  have hPv : (graphProj e A).1 *ᵥ v.1 = v.1 := by rw [← hP_eq]; exact v.2
  let u : Fin k → ℝ := (1 + Aᵀ * A)⁻¹ *ᵥ ((graphFrame e A)ᵀ *ᵥ v.1)
  have hv_eq : (v.1 : Fin N → ℝ) = graphFrame e A *ᵥ u := by
    rw [← hPv]
    change (graphFrame e A * (1 + Aᵀ * A)⁻¹ * (graphFrame e A)ᵀ) *ᵥ v.1 = _
    simp only [u, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hu_eq : u = (tautProj e v.1 : Fin k → ℝ) := by
    funext a
    have ha := congrFun hv_eq (e (Sum.inl a))
    simp only [Matrix.mulVec, dotProduct, graphFrame_inl, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at ha
    exact ha.symm
  have hlift_eq : ∀ i, (tautLift e P (tautProj e v.1)).1 i =
      (graphFrame e A *ᵥ (tautProj e v.1 : Fin k → ℝ)) i := fun i => by
    rw [tautLift_val_eq_col]
    have hCB : ∀ j a, P.1 j (e (Sum.inl a)) = (graphFrame e A * P₁₁) j a := fun j a => by
      rw [← e.apply_symm_apply j]
      cases e.symm j with
      | inl a' =>
        simp only [Matrix.mul_apply, graphFrame_inl, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, P₁₁, block11]
      | inr b =>
        simp only [Matrix.mul_apply, graphFrame_inr]
        change block21 e P.1 b a = (A * P₁₁) b a; simp [A, Matrix.mul_assoc, hinv_P₁₁]
    calc ∑ a : Fin k, P.1 i (e (Sum.inl a)) * (P₁₁⁻¹ *ᵥ (tautProj e v.1)) a
        = ((graphFrame e A * P₁₁) *ᵥ (P₁₁⁻¹ *ᵥ (tautProj e v.1))) i := by
          simp only [Matrix.mulVec, dotProduct, hCB]
      _ = (graphFrame e A *ᵥ (tautProj e v.1)) i := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv P₁₁ hunit,
            Matrix.mul_one]
  apply Subtype.ext; apply PiLp.ext; intro i
  rw [hlift_eq i, ← hu_eq]; exact (congrFun hv_eq i).symm

/-- Local linear trivialization of `TautFiber k N` over the graph chart `grChartSource e`. -/
def tautTriv {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N) :
    Bundle.Trivialization (EuclideanSpace ℝ (Fin k))
      (Bundle.TotalSpace.proj : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N) → Grassmannian k N) where
  toFun p := (p.1, tautProj e p.2.1)
  invFun q := Bundle.TotalSpace.mk q.1 (tautLift e q.1 q.2)
  source := Bundle.TotalSpace.proj ⁻¹' grChartSource e
  target := grChartSource e ×ˢ Set.univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' _ hq := hq.1
  left_inv' p hp := by
    rcases p with ⟨P, v⟩
    exact congrArg (Bundle.TotalSpace.mk P) (tautLift_tautProj e hp v)
  right_inv' q hq := Prod.ext rfl (tautProj_tautLift e hq.1 q.2)
  open_source := (isOpen_grChartSource e).preimage
    (continuous_fst.comp (isInducing_tautEmbed k N).continuous)
  open_target := (isOpen_grChartSource e).prod isOpen_univ
  continuousOn_toFun := by
    have h1 : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N) => p.1) :=
      continuous_fst.comp (isInducing_tautEmbed k N).continuous
    have h2 : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N) =>
        tautProj e p.2.1) :=
      (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp <|
        continuous_pi fun a =>
          (EuclideanSpace.proj (e (Sum.inl a))).continuous.comp
            (continuous_snd.comp (isInducing_tautEmbed k N).continuous)
    exact (h1.prodMk h2).continuousOn
  continuousOn_invFun := by
    rw [(isInducing_tautEmbed k N).continuousOn_iff]
    refine continuousOn_fst.prodMk ?_
    refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp_continuousOn ?_
    rw [continuousOn_pi]; intro i
    have hP : ∀ r c, ContinuousOn (fun q : Grassmannian k N × EuclideanSpace ℝ (Fin k) => q.1.1 r c)
        (grChartSource e ×ˢ Set.univ) := fun r c =>
      ((continuous_apply c).comp ((continuous_apply r).comp
        (continuous_grassmannian_val.comp continuous_fst))).continuousOn
    have hinv := continuousOn_matrix_inv
      (fun a₁ a₂ => hP (e (Sum.inl a₁)) (e (Sum.inl a₂))) (fun q hq => hq.1)
    have hw : ∀ a, ContinuousOn (fun q : Grassmannian k N × EuclideanSpace ℝ (Fin k) => q.2 a)
        (grChartSource e ×ˢ Set.univ) := fun a =>
      ((EuclideanSpace.proj a).continuous.comp continuous_snd).continuousOn
    have heq : EqOn (fun q : Grassmannian k N × EuclideanSpace ℝ (Fin k) => (tautLift e q.1 q.2).1 i)
        (fun q => ∑ a : Fin k, q.1.1 i (e (Sum.inl a)) *
          ∑ a' : Fin k, (block11 e q.1.1)⁻¹ a a' * q.2 a') (grChartSource e ×ˢ Set.univ) :=
      fun q _ => tautLift_val_eq_col e q.1 q.2 i
    exact (continuousOn_finsetSum _ fun a _ =>
      (hP i (e (Sum.inl a))).mul <| continuousOn_finsetSum _ fun a' _ =>
        (hinv a a').mul (hw a')).congr heq
  baseSet := grChartSource e
  open_baseSet := isOpen_grChartSource e
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

instance instTautTrivIsLinear {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N) :
    (tautTriv e).IsLinear ℝ where
  linear _ _ :=
    { map_add := fun u v => by apply PiLp.ext; intro a; rfl
      map_smul := fun c v => by apply PiLp.ext; intro a; rfl }

/-! ### 3. `FiberBundle`, `VectorBundle ℝ`, and `IsContinuousRiemannianBundle` Instances -/

instance instFiberBundleTautFiber (k N : ℕ) :
    FiberBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) where
  totalSpaceMk_isInducing' P := by
    rw [isInducing_iff_nhds]
    intro v
    rw [(isInducing_tautEmbed k N).nhds_eq_comap, Filter.comap_comap]
    have hcomp : tautEmbed k N ∘ Bundle.TotalSpace.mk P = fun w : TautFiber k N P => (P, w.1) := rfl
    rw [hcomp, nhds_prod_eq, Filter.comap_prod]
    dsimp only [Function.comp_def, tautEmbed]
    rw [Filter.comap_const_of_mem (fun _ ht => mem_of_mem_nhds ht), top_inf_eq]
    exact IsInducing.subtypeVal.nhds_eq_comap (x := (v : ↥(TautSubmodule P)))
  trivializationAtlas' := Set.range (tautTriv (k := k) (N := N))
  trivializationAt' P := tautTriv (Classical.choose (grChart_exists_mem P))
  mem_baseSet_trivializationAt' P := Classical.choose_spec (grChart_exists_mem P)
  trivialization_mem_atlas' _ := ⟨_, rfl⟩

/-- Linear map turning a `k × k` array into a continuous linear endomorphism of `ℝ^k`. -/
private def matToCLM (k : ℕ) :
    (Fin k → Fin k → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) where
  toFun A := LinearMap.toContinuousLinearMap
    { toFun := fun w => (EuclideanSpace.equiv (Fin k) ℝ).symm (Matrix.of A *ᵥ w)
      map_add' := fun u v => by
        apply PiLp.ext; intro i; exact congrFun (Matrix.mulVec_add (Matrix.of A) u v) i
      map_smul' := fun c v => by
        apply PiLp.ext; intro i; exact congrFun (Matrix.mulVec_smul (Matrix.of A) c v) i }
  map_add' A B := by
    ext w i
    change ((Matrix.of A + Matrix.of B) *ᵥ w) i = (Matrix.of A *ᵥ w) i + (Matrix.of B *ᵥ w) i
    rw [Matrix.add_mulVec]; rfl
  map_smul' c A := by
    ext w i
    change ((c • Matrix.of A) *ᵥ w) i = c * (Matrix.of A *ᵥ w) i
    rw [Matrix.smul_mulVec]; rfl

instance instVectorBundleTautFiber (k N : ℕ) :
    VectorBundle ℝ (EuclideanSpace ℝ (Fin k)) (TautFiber k N) where
  trivialization_linear' t ht := by rcases ht.out with ⟨e, rfl⟩; infer_instance
  continuousOn_coordChange' t₁ t₂ ht₁ ht₂ := by
    rcases ht₁.out with ⟨e₁, rfl⟩; rcases ht₂.out with ⟨e₂, rfl⟩
    let M : Grassmannian k N → (Fin k → Fin k → ℝ) := fun P a₂ a₁ =>
      ∑ l : Fin k, P.1 (e₂ (Sum.inl a₂)) (e₁ (Sum.inl l)) * (block11 e₁ P.1)⁻¹ l a₁
    have hM_cont : ContinuousOn M (grChartSource e₁ ∩ grChartSource e₂) := by
      rw [continuousOn_pi]; intro a₂; rw [continuousOn_pi]; intro a₁
      have hP : ∀ r c, ContinuousOn (fun P : Grassmannian k N => P.1 r c)
          (grChartSource e₁ ∩ grChartSource e₂) := fun r c =>
        ((continuous_apply c).comp ((continuous_apply r).comp continuous_grassmannian_val)).continuousOn
      have hinv := continuousOn_matrix_inv
        (fun r c => hP (e₁ (Sum.inl r)) (e₁ (Sum.inl c))) (fun P hP => hP.1)
      exact continuousOn_finsetSum _ fun l _ => (hP _ _).mul (hinv l a₁)
    have hcomp : ContinuousOn (fun P => matToCLM k (M P)) (grChartSource e₁ ∩ grChartSource e₂) :=
      (matToCLM k).continuous_of_finiteDimensional.comp_continuousOn hM_cont
    refine hcomp.congr fun P hP => ?_
    ext w a₂
    have hcc := congrArg (fun z : EuclideanSpace ℝ (Fin k) => z a₂)
      (Bundle.Trivialization.coordChangeL_apply' (R := ℝ) (tautTriv e₁) (tautTriv e₂) hP w)
    change (Bundle.Trivialization.coordChangeL ℝ (tautTriv e₁) (tautTriv e₂) P w) a₂ = (Matrix.of (M P) *ᵥ w) a₂
    rw [hcc]
    change (tautLift e₁ P w).1 (e₂ (Sum.inl a₂)) = _
    rw [tautLift_val_eq_col]
    simp only [M, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a₁ _ => by ring

/-- Linear map turning a `k × k` array into a continuous bilinear form on `ℝ^k`. -/
private def matToBilin (k : ℕ) :
    (Fin k → Fin k → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) where
  toFun A := LinearMap.toContinuousLinearMap
    { toFun := fun u => LinearMap.toContinuousLinearMap
        { toFun := fun v => dotProduct u.ofLp (Matrix.of A *ᵥ v.ofLp)
          map_add' := fun v₁ v₂ => by
            change dotProduct u.ofLp (Matrix.of A *ᵥ (v₁.ofLp + v₂.ofLp)) = _
            rw [Matrix.mulVec_add, dotProduct_add]
          map_smul' := fun c v => by
            change dotProduct u.ofLp (Matrix.of A *ᵥ (c • v.ofLp)) = _
            rw [Matrix.mulVec_smul, dotProduct_smul]; rfl }
      map_add' := fun u₁ u₂ => by
        ext v; change dotProduct (u₁.ofLp + u₂.ofLp) (Matrix.of A *ᵥ v.ofLp) = _
        exact add_dotProduct u₁.ofLp u₂.ofLp (Matrix.of A *ᵥ v.ofLp)
      map_smul' := fun c u => by
        ext v; change dotProduct (c • u.ofLp) (Matrix.of A *ᵥ v.ofLp) = _
        exact smul_dotProduct c u.ofLp (Matrix.of A *ᵥ v.ofLp) }
  map_add' A B := by
    ext u v
    change dotProduct u.ofLp ((Matrix.of A + Matrix.of B) *ᵥ v.ofLp) =
      dotProduct u.ofLp (Matrix.of A *ᵥ v.ofLp) + dotProduct u.ofLp (Matrix.of B *ᵥ v.ofLp)
    rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c A := by
    ext u v
    change dotProduct u.ofLp ((c • Matrix.of A) *ᵥ v.ofLp) = c * dotProduct u.ofLp (Matrix.of A *ᵥ v.ofLp)
    rw [Matrix.smul_mulVec, dotProduct_smul]; rfl

private lemma matToBilin_apply (k : ℕ) (A : Fin k → Fin k → ℝ) (u v : EuclideanSpace ℝ (Fin k)) :
    matToBilin k A u v = dotProduct u.ofLp (Matrix.of A *ᵥ v.ofLp) := rfl

private lemma continuous_linear_from_mat {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (L : (Fin k → Fin k → ℝ) →ₗ[ℝ] V) : Continuous L := by
  have heq : (L : (Fin k → Fin k → ℝ) → V) = fun A =>
      ∑ i : Fin k, ∑ j : Fin k, A i j • L (Pi.single i (Pi.single j 1)) := by
    ext A
    have hA : A = ∑ i : Fin k, ∑ j : Fin k, A i j • Pi.single i (Pi.single j (1 : ℝ)) := by
      ext i j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_apply]
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ i) h
    conv_lhs => rw [hA]
    simp only [map_sum, map_smul]
  rw [heq]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (show Continuous (fun A : Fin k → Fin k → ℝ => A i j) from
      (continuous_apply j).comp (continuous_apply i)).smul continuous_const

private lemma continuous_matToBilin (k : ℕ) : Continuous (matToBilin k) :=
  continuous_linear_from_mat (V := EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
    (matToBilin k)

/-- Helper to construct `IsContinuousRiemannianBundle` from local continuity of the pullback of
the fiber inner product through `trivializationAt`. -/
private lemma isContinuousRiemannianBundle_of_local_inner {B : Type*} [TopologicalSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    (h : ∀ x₀ : B, ∃ g : B → (F →L[ℝ] F →L[ℝ] ℝ), ContinuousAt g x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ u v : F, g x u v =
        inner ℝ ((trivializationAt F E x₀).symm x u) ((trivializationAt F E x₀).symm x v)) :
    IsContinuousRiemannianBundle F E := by
  refine ⟨fun x => innerSL ℝ, ?_, fun _ _ _ => rfl⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  rcases h x₀ with ⟨g, hg_cont, hg_eq⟩
  refine hg_cont.congr ?_
  have hmem : ∀ᶠ x in 𝓝 x₀, x ∈ (trivializationAt F E x₀).baseSet :=
    (trivializationAt F E x₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x₀)
  filter_upwards [hg_eq, hmem] with x hxeq hx
  ext u v
  rw [inCoordinates_apply_eq₂ hx hx (Set.mem_univ _)]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  exact hxeq u v

/-- The ambient Euclidean inner product makes `TautFiber k N` a continuous Riemannian bundle. -/
instance instIsContinuousRiemannianTautFiber (k N : ℕ) :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) := by
  refine isContinuousRiemannianBundle_of_local_inner fun P₀ => ?_
  set e := Classical.choose (grChart_exists_mem P₀)
  have hP₀ : P₀ ∈ grChartSource e := Classical.choose_spec (grChart_exists_mem P₀)
  let G : Grassmannian k N → (Fin k → Fin k → ℝ) := fun P a₁ a₂ => (block11 e P.1)⁻¹ a₁ a₂
  have hG_cont : ContinuousOn G (grChartSource e) := by
    rw [continuousOn_pi]; intro a₁; rw [continuousOn_pi]; intro a₂
    exact continuousOn_matrix_inv (fun r c =>
      ((continuous_apply (e (Sum.inl c))).comp
        ((continuous_apply (e (Sum.inl r))).comp continuous_grassmannian_val)).continuousOn)
      (fun _ hP => hP) a₁ a₂
  refine ⟨fun P => matToBilin k (G P),
    ((continuous_matToBilin k).comp_continuousOn hG_cont).continuousAt
      ((isOpen_grChartSource e).mem_nhds hP₀), ?_⟩
  filter_upwards [(isOpen_grChartSource e).mem_nhds hP₀] with P hP u v
  have hsymm : ∀ w : EuclideanSpace ℝ (Fin k),
      (trivializationAt (EuclideanSpace ℝ (Fin k)) (TautFiber k N) P₀).symm P w = tautLift e P w :=
    fun w => by
      change (tautTriv e).symm P w = tautLift e P w
      rw [Bundle.Trivialization.symm_apply _ hP]
      rfl
  rw [hsymm u, hsymm v, matToBilin_apply]
  change dotProduct u.ofLp ((block11 e P.1)⁻¹ *ᵥ v.ofLp) =
    inner ℝ (tautLift e P u).1 (tautLift e P v).1
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hsum : ∑ i : Fin N, (tautLift e P v).1 i * (tautLift e P u).1 i =
      dotProduct (tautLift e P u).1 (tautLift e P v).1 := by
    simp only [dotProduct]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hsum]
  let x : Fin N → ℝ := fun i => match e.symm i with | Sum.inl a => ((block11 e P.1)⁻¹ *ᵥ u) a | Sum.inr _ => 0
  let y : Fin N → ℝ := fun i => match e.symm i with | Sum.inl a => ((block11 e P.1)⁻¹ *ᵥ v) a | Sum.inr _ => 0
  have hdot : dotProduct (P.1 *ᵥ x) (P.1 *ᵥ y) = dotProduct x (P.1 *ᵥ y) := by
    rw [dotProduct_mulVec_left, P.2.1, Matrix.mulVec_mulVec, P.2.2.1]
  change dotProduct u.ofLp ((block11 e P.1)⁻¹ *ᵥ v.ofLp) = dotProduct (P.1 *ᵥ x) (P.1 *ᵥ y)
  rw [hdot]
  have hxPy : dotProduct x (P.1 *ᵥ y) = dotProduct ((block11 e P.1)⁻¹ *ᵥ u) v := by
    simp only [dotProduct, ← e.sum_comp, Fintype.sum_sum_type, x, Equiv.symm_apply_apply,
      zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun a _ => congrArg (((block11 e P.1)⁻¹ *ᵥ u) a * ·) ?_
    exact congrArg (fun z : EuclideanSpace ℝ (Fin k) => z a) (tautProj_tautLift e hP v)
  rw [hxPy, dotProduct_mulVec_left]
  have hinvT : ((block11 e P.1)⁻¹)ᵀ = (block11 e P.1)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1; ext a₁ a₂; exact congrFun (congrFun P.2.1 (e (Sum.inl a₁))) (e (Sum.inl a₂))
  rw [hinvT]

/-! ### 4. Tautological Line Bundle over `RealProjManifold n` -/

/-- Pullback of a bundle with continuous fiber norm has continuous fiber norm. -/
lemma continuous_pullback_norm {B B' F : Type*} [TopologicalSpace B] [TopologicalSpace B']
    [TopologicalSpace F] {E : B → Type*} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, Norm (E x)] (f : B' → B)
    (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) :
    Continuous (fun p : Bundle.TotalSpace F (Bundle.Pullback f E) =>
      ‖(Bundle.Pullback.lift f p).2‖) :=
  hnorm.comp (Pullback.continuous_lift F E f)

/-- The tautological line bundle `γ_1` over `ℝℙⁿ`, defined as the Mathlib pullback of
`TautFiber 1 (n + 1)` along `realProjHomeomorphGrassmannian n : ℝℙⁿ ≃ₜ Gr_1(ℝ^{n+1})`. -/
abbrev TautLineFiber (n : ℕ) : RealProjManifold n → Type :=
  Bundle.Pullback (realProjHomeomorphGrassmannian n) (TautFiber 1 (n + 1))

instance instNormTautLineFiber (n : ℕ) (p : RealProjManifold n) : Norm (TautLineFiber n p) :=
  inferInstanceAs (Norm (TautFiber 1 (n + 1) (realProjHomeomorphGrassmannian n p)))

lemma continuous_tautLineFiber_norm (n : ℕ) :
    Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n) => ‖p.2‖) :=
  continuous_pullback_norm (realProjHomeomorphGrassmannian n) (continuous_tautFiber_norm 1 (n + 1))

end SymmetryPhysics.Topology.GeometricBordism.Thom
