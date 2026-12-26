/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.SmoothBordismCore

/-!
# Bilinear Product Pairing on Unoriented Bordism Groups

Constructs the bilinear Cartesian product pairing on smooth unoriented bordism groups over a point:
`UnorientedBordismGroup.mul (m n : ℕ) :`
`UnorientedBordismGroup m PUnit →+ UnorientedBordismGroup n PUnit →+ UnorientedBordismGroup (m + n) PUnit`,
together with the concrete sanity check `[Unit] * [Unit] = [Unit]` in `UnorientedBordismGroup 0 PUnit`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### Euclidean Product Identification -/

/-- Canonical continuous linear equivalence identifying
`EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)` with `EuclideanSpace ℝ (Fin (m + n))`. -/
def finAddCLE (m n : ℕ) :
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + n)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ WithLp.toLp 2 (fun i ↦ Sum.elim p.1.ofLp p.2.ofLp (finSumFinEquiv.symm i))
      invFun := fun v ↦
        (WithLp.toLp 2 (fun i ↦ v.ofLp (finSumFinEquiv (.inl i))),
         WithLp.toLp 2 (fun j ↦ v.ofLp (finSumFinEquiv (.inr j))))
      map_add' := fun p q ↦ by
        ext i; simp only [PiLp.add_apply]
        cases finSumFinEquiv.symm i <;> rfl
      map_smul' := fun r p ↦ by
        ext i; simp only [PiLp.smul_apply, RingHom.id_apply]
        cases finSumFinEquiv.symm i <;> rfl
      left_inv := fun ⟨u, v⟩ ↦ Prod.ext (by ext i; simp) (by ext j; simp)
      right_inv := fun v ↦ by
        ext i; dsimp only
        cases h : finSumFinEquiv.symm i with
        | inl a => exact congrArg v.ofLp (by rw [← h, Equiv.apply_symm_apply])
        | inr b => exact congrArg v.ofLp (by rw [← h, Equiv.apply_symm_apply]) }

/-! ### Transporting Product Manifold Structures Along a CLE -/

section ProdTransport

variable {E₁ E₂ E' : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Wrapper equipping `M` with a `ChartedSpace E'` structure transported from
`ChartedSpace (ModelProd E₁ E₂) M` along `e : (E₁ × E₂) ≃L[ℝ] E'`. -/
def ProdModelTransport (_e : (E₁ × E₂) ≃L[ℝ] E') (M : Type*) := M

namespace ProdModelTransport

variable (e : (E₁ × E₂) ≃L[ℝ] E') (M : Type*)

instance [TopologicalSpace M] : TopologicalSpace (ProdModelTransport e M) :=
  inferInstanceAs (TopologicalSpace M)
instance [TopologicalSpace M] [CompactSpace M] : CompactSpace (ProdModelTransport e M) :=
  inferInstanceAs (CompactSpace M)
instance [TopologicalSpace M] [T2Space M] : T2Space (ProdModelTransport e M) :=
  inferInstanceAs (T2Space M)
instance [IsEmpty M] : IsEmpty (ProdModelTransport e M) := inferInstanceAs (IsEmpty M)

/-- Underlying homeomorphism `ModelProd E₁ E₂ ≃ₜ E'`. -/
def modelHomeo : ModelProd E₁ E₂ ≃ₜ E' := e.toHomeomorph

instance instChartedSpace [TopologicalSpace M] [ChartedSpace (ModelProd E₁ E₂) M] :
    ChartedSpace E' (ProdModelTransport e M) where
  atlas := (fun c : OpenPartialHomeomorph M (ModelProd E₁ E₂) ↦
    c.trans (modelHomeo e).toOpenPartialHomeomorph) '' atlas (ModelProd E₁ E₂) M
  chartAt x := (chartAt (H := ModelProd E₁ E₂) (M := M) x).trans (modelHomeo e).toOpenPartialHomeomorph
  mem_chart_source x := by
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source]
    exact ⟨mem_chart_source (H := ModelProd E₁ E₂) (M := M) x, mem_univ _⟩
  chart_mem_atlas x := ⟨chartAt (H := ModelProd E₁ E₂) (M := M) x,
    chart_mem_atlas (H := ModelProd E₁ E₂) (M := M) x, rfl⟩

instance instIsManifold {k : WithTop ℕ∞} [TopologicalSpace M]
    [ChartedSpace (ModelProd E₁ E₂) M] [IsManifold (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) k M] :
    IsManifold 𝓘(ℝ, E') k (ProdModelTransport e M) := by
  let I₁ := 𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)
  apply isManifold_of_contDiffOn
  intro c₁' c₂' hc₁' hc₂'
  rcases hc₁' with ⟨c₁, hc₁, rfl⟩; rcases hc₂' with ⟨c₂, hc₂, rfl⟩
  have hcomp : ContDiffOn ℝ k (I₁ ∘ (c₁.symm.trans c₂) ∘ I₁.symm)
      (I₁.symm ⁻¹' (c₁.symm.trans c₂).source ∩ range I₁) :=
    (StructureGroupoid.compatible (contDiffGroupoid k I₁) hc₁ hc₂).1
  have h1 : ContDiffOn ℝ k (fun x : E' ↦ e ((I₁ ∘ (c₁.symm.trans c₂) ∘ I₁.symm) (e.symm x)))
      ((c₁.trans (modelHomeo e).toOpenPartialHomeomorph).symm.trans
        (c₂.trans (modelHomeo e).toOpenPartialHomeomorph)).source :=
    e.contDiff.contDiffOn.comp (hcomp.comp e.symm.contDiff.contDiffOn fun x hx ↦ by
      refine ⟨⟨hx.1.2, hx.2.1⟩, ⟨e.symm x, rfl⟩⟩) (mapsTo_univ _ _)
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, Function.comp_id, Function.id_comp]
  exact h1.congr fun _ _ ↦ rfl

/-- The identity map is a `C^k` diffeomorphism `M ≃ₘ^k ProdModelTransport e M`. -/
def toDiffeomorph (k : WithTop ℕ∞) [TopologicalSpace M]
    [ChartedSpace (ModelProd E₁ E₂) M] [IsManifold (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) k M] :
    Diffeomorph (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E') M (ProdModelTransport e M) k where
  toEquiv := Equiv.refl M
  contMDiff_toFun := fun x ↦ by
    rw [contMDiffAt_iff]; refine ⟨continuousAt_id, ?_⟩
    have hsrc : x ∈ (chartAt (ModelProd E₁ E₂) x).source := mem_chart_source _ x
    refine e.contDiff.contDiffWithinAt.congr_of_eventuallyEq ?_ (by
      change e ((chartAt (ModelProd E₁ E₂) x) ((chartAt (ModelProd E₁ E₂) x).symm
        (chartAt (ModelProd E₁ E₂) x x))) = e (chartAt (ModelProd E₁ E₂) x x)
      rw [(chartAt (ModelProd E₁ E₂) x).left_inv hsrc])
    filter_upwards [nhdsWithin_le_nhds ((chartAt (ModelProd E₁ E₂) x).open_target.mem_nhds
      (mem_chart_target (ModelProd E₁ E₂) x))] with v hv
    change e ((chartAt (ModelProd E₁ E₂) x) ((chartAt (ModelProd E₁ E₂) x).symm v)) = e v
    rw [(chartAt (ModelProd E₁ E₂) x).right_inv hv]
  contMDiff_invFun := fun x ↦ by
    rw [contMDiffAt_iff]; refine ⟨continuousAt_id, ?_⟩
    let c := chartAt (H := ModelProd E₁ E₂) (M := M) x
    have hsrc : (x : M) ∈ c.source := mem_chart_source (H := ModelProd E₁ E₂) (M := M) x
    refine e.symm.contDiff.contDiffWithinAt.congr_of_eventuallyEq ?_ (by
      change c (c.symm (e.symm (e (c x)))) = e.symm (e (c x))
      rw [e.symm_apply_apply, c.left_inv hsrc])
    filter_upwards [nhdsWithin_le_nhds ((c.trans (modelHomeo e).toOpenPartialHomeomorph).open_target.mem_nhds
      (mem_chart_target E' x))] with v hv
    simp only [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      Homeomorph.toOpenPartialHomeomorph_symm_apply, mem_inter_iff, mem_preimage, mem_univ,
      true_and] at hv
    change c (c.symm ((modelHomeo e).symm v)) = (modelHomeo e).symm v
    exact c.right_inv hv

end ProdModelTransport

/-! ### Transporting Product-with-Boundary Manifolds Along a CLE -/

/-- Continuous linear equivalence `((E₁ × ℝ¹) × E₂) ≃L[ℝ] (E' × ℝ¹)` induced by `e : E₁ × E₂ ≃L[ℝ] E'`. -/
def bdyRightCLE (e : (E₁ × E₂) ≃L[ℝ] E') :
    ((E₁ × EuclideanSpace ℝ (Fin 1)) × E₂) ≃L[ℝ] (E' × EuclideanSpace ℝ (Fin 1)) where
  toFun := fun p ↦ (e (p.1.1, p.2), p.1.2)
  invFun := fun q ↦ (((e.symm q.1).1, q.2), (e.symm q.1).2)
  map_add' := fun p q ↦ Prod.ext (e.map_add (p.1.1, p.2) (q.1.1, q.2)) rfl
  map_smul' := fun r p ↦ Prod.ext (e.map_smul r (p.1.1, p.2)) rfl
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  continuous_toFun :=
    (e.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)
  continuous_invFun :=
    ((continuous_fst.comp (e.symm.continuous.comp continuous_fst)).prodMk continuous_snd).prodMk
      (continuous_snd.comp (e.symm.continuous.comp continuous_fst))

/-- Homeomorphism `ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂ ≃ₜ ModelProd E' (EuclideanHalfSpace 1)`. -/
def bdyRightModelHomeo (e : (E₁ × E₂) ≃L[ℝ] E') :
    ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂ ≃ₜ ModelProd E' (EuclideanHalfSpace 1) where
  toFun := fun p ↦ (e (p.1.1, p.2), p.1.2)
  invFun := fun q ↦ (((e.symm q.1).1, q.2), (e.symm q.1).2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  continuous_toFun :=
    (e.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)
  continuous_invFun :=
    ((continuous_fst.comp (e.symm.continuous.comp continuous_fst)).prodMk continuous_snd).prodMk
      (continuous_snd.comp (e.symm.continuous.comp continuous_fst))

/-- Wrapper transporting boundary charts from `ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂`
to `ModelProd E' (EuclideanHalfSpace 1)`. -/
def BdyRightTransport (_e : (E₁ × E₂) ≃L[ℝ] E') (W : Type*) := W

namespace BdyRightTransport

variable (e : (E₁ × E₂) ≃L[ℝ] E') (W : Type*)

instance [TopologicalSpace W] : TopologicalSpace (BdyRightTransport e W) :=
  inferInstanceAs (TopologicalSpace W)
instance [TopologicalSpace W] [CompactSpace W] : CompactSpace (BdyRightTransport e W) :=
  inferInstanceAs (CompactSpace W)
instance [TopologicalSpace W] [T2Space W] : T2Space (BdyRightTransport e W) :=
  inferInstanceAs (T2Space W)

instance instChartedSpace [TopologicalSpace W]
    [ChartedSpace (ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂) W] :
    ChartedSpace (ModelProd E' (EuclideanHalfSpace 1)) (BdyRightTransport e W) where
  atlas := (fun c : OpenPartialHomeomorph W (ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂) ↦
    c.trans (bdyRightModelHomeo e).toOpenPartialHomeomorph) ''
      atlas (ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂) W
  chartAt x := (chartAt (H := ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂) (M := W) x).trans
    (bdyRightModelHomeo e).toOpenPartialHomeomorph
  mem_chart_source x := by
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source]
    exact ⟨mem_chart_source (H := ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂) (M := W) x, mem_univ _⟩
  chart_mem_atlas x := ⟨chartAt (H := ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂) (M := W) x,
    chart_mem_atlas (H := ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂) (M := W) x, rfl⟩

instance instIsManifold {k : WithTop ℕ∞} [TopologicalSpace W]
    [ChartedSpace (ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂) W]
    [IsManifold ((𝓘(ℝ, E₁).prod (𝓡∂ 1)).prod 𝓘(ℝ, E₂)) k W] :
    IsManifold (𝓘(ℝ, E').prod (𝓡∂ 1)) k (BdyRightTransport e W) := by
  let I₁ := (𝓘(ℝ, E₁).prod (𝓡∂ 1)).prod 𝓘(ℝ, E₂)
  let I₂ := 𝓘(ℝ, E').prod (𝓡∂ 1)
  have : HasGroupoid (BdyRightTransport e W) (contDiffGroupoid k I₂) := ⟨fun {c₁' c₂'} hc₁' hc₂' ↦ by
    rcases hc₁' with ⟨c₁, hc₁, rfl⟩; rcases hc₂' with ⟨c₂, hc₂, rfl⟩
    have hdir : ∀ (a b : OpenPartialHomeomorph W (ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂)),
        a ∈ atlas _ W → b ∈ atlas _ W →
        ContDiffOn ℝ k
          (I₂ ∘ ((a.trans (bdyRightModelHomeo e).toOpenPartialHomeomorph).symm.trans
            (b.trans (bdyRightModelHomeo e).toOpenPartialHomeomorph)) ∘ I₂.symm)
          (I₂.symm ⁻¹' ((a.trans (bdyRightModelHomeo e).toOpenPartialHomeomorph).symm.trans
            (b.trans (bdyRightModelHomeo e).toOpenPartialHomeomorph)).source ∩ range I₂) := by
      intro a b ha hb
      have hab := (StructureGroupoid.compatible (contDiffGroupoid k I₁) ha hb).1
      have hsymmEq : ∀ (v' : E') (r : EuclideanSpace ℝ (Fin 1)), 0 ≤ r 0 →
          I₁.symm ((bdyRightCLE e).symm (v', r)) = (bdyRightModelHomeo e).symm (I₂.symm (v', r)) :=
        fun _ r _ ↦ Prod.ext (Prod.ext rfl (by ext i; rw [Subsingleton.elim i 0]; rfl)) rfl
      have h1 : ContDiffOn ℝ k
          (fun x : E' × EuclideanSpace ℝ (Fin 1) ↦
            bdyRightCLE e ((I₁ ∘ (a.symm.trans b) ∘ I₁.symm) ((bdyRightCLE e).symm x)))
          (I₂.symm ⁻¹' ((a.trans (bdyRightModelHomeo e).toOpenPartialHomeomorph).symm.trans
            (b.trans (bdyRightModelHomeo e).toOpenPartialHomeomorph)).source ∩ range I₂) := by
        refine (bdyRightCLE e).contDiff.contDiffOn.comp (hab.comp (bdyRightCLE e).symm.contDiff.contDiffOn ?_) (mapsTo_univ _ _)
        rintro ⟨v', r⟩ ⟨hsrc, hr⟩
        have hr0 : 0 ≤ r 0 := by
          rcases hr with ⟨⟨_, t⟩, ht⟩; have ht' : t.1 = r := congrArg Prod.snd ht
          rw [← ht']; exact t.2
        refine ⟨?_, ?_⟩
        · change I₁.symm ((bdyRightCLE e).symm (v', r)) ∈ (a.symm.trans b).source
          rw [hsymmEq v' r hr0]; exact ⟨hsrc.1.2, hsrc.2.1⟩
        · exact ⟨(((e.symm v').1, mkHalf (r 0) hr0), (e.symm v').2),
            Prod.ext (Prod.ext rfl (by ext i; rw [Subsingleton.elim i 0]; rfl)) rfl⟩
      refine h1.congr fun ⟨v', r⟩ ⟨_, hr⟩ ↦ ?_
      have hr0 : 0 ≤ r 0 := by
        rcases hr with ⟨⟨_, t⟩, ht⟩; have ht' : t.1 = r := congrArg Prod.snd ht
        rw [← ht']; exact t.2
      simp only [Function.comp_apply, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_symm_apply,
        Homeomorph.toOpenPartialHomeomorph_apply]
      rw [hsymmEq v' r hr0]; rfl
    exact ⟨hdir c₁ c₂ hc₁ hc₂, hdir c₂ c₁ hc₂ hc₁⟩⟩
  exact ⟨⟩

/-- The identity map is a `C^k` diffeomorphism `W ≃ₘ^k BdyRightTransport e W`. -/
def toDiffeomorph (k : WithTop ℕ∞) [TopologicalSpace W]
    [ChartedSpace (ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂) W]
    [IsManifold ((𝓘(ℝ, E₁).prod (𝓡∂ 1)).prod 𝓘(ℝ, E₂)) k W] :
    Diffeomorph ((𝓘(ℝ, E₁).prod (𝓡∂ 1)).prod 𝓘(ℝ, E₂)) (𝓘(ℝ, E').prod (𝓡∂ 1))
      W (BdyRightTransport e W) k where
  toEquiv := Equiv.refl W
  contMDiff_toFun := fun x ↦ by
    let I₁ := (𝓘(ℝ, E₁).prod (𝓡∂ 1)).prod 𝓘(ℝ, E₂)
    let I₂ := 𝓘(ℝ, E').prod (𝓡∂ 1)
    let c := chartAt (H := ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂) (M := W) x
    have hsrc : x ∈ c.source := mem_chart_source (H := ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂) (M := W) x
    rw [contMDiffAt_iff]; refine ⟨continuousAt_id, ?_⟩
    refine (bdyRightCLE e).contDiff.contDiffWithinAt.congr_of_eventuallyEq ?_ (by
      change I₂ (bdyRightModelHomeo e (c (c.symm (I₁.symm (I₁ (c x)))))) = bdyRightCLE e (I₁ (c x))
      rw [I₁.left_inv, c.left_inv hsrc]; rfl)
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I₁) x, self_mem_nhdsWithin] with p hp hpr
    rcases hpr with ⟨⟨⟨v₁, t⟩, v₂⟩, rfl⟩
    have hv : ((v₁, t), v₂) ∈ c.target := by
      have hp2 : I₁.symm (I₁ ((v₁, t), v₂)) ∈ c.target := hp.2
      rwa [I₁.left_inv] at hp2
    change I₂ (bdyRightModelHomeo e (c (c.symm (I₁.symm (I₁ ((v₁, t), v₂)))))) = bdyRightCLE e (I₁ ((v₁, t), v₂))
    rw [I₁.left_inv, c.right_inv hv]; rfl
  contMDiff_invFun := fun x ↦ by
    let I₁ := (𝓘(ℝ, E₁).prod (𝓡∂ 1)).prod 𝓘(ℝ, E₂)
    let I₂ := 𝓘(ℝ, E').prod (𝓡∂ 1)
    let c := chartAt (H := ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂) (M := W) x
    have hsrc : (x : W) ∈ c.source := mem_chart_source (H := ModelProd (ModelProd E₁ (EuclideanHalfSpace 1)) E₂) (M := W) x
    rw [contMDiffAt_iff]; refine ⟨continuousAt_id, ?_⟩
    refine (bdyRightCLE e).symm.contDiff.contDiffWithinAt.congr_of_eventuallyEq ?_ (by
      change I₁ (c (c.symm ((bdyRightModelHomeo e).symm (I₂.symm (I₂ (bdyRightModelHomeo e (c x))))))) =
        (bdyRightCLE e).symm (I₂ (bdyRightModelHomeo e (c x)))
      rw [I₂.left_inv, (bdyRightModelHomeo e).symm_apply_apply, c.left_inv hsrc]
      exact Prod.ext (Prod.ext (by change (c x).1.1 = (e.symm (e ((c x).1.1, (c x).2))).1; simp) rfl)
        (by change (c x).2 = (e.symm (e ((c x).1.1, (c x).2))).2; simp))
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I₂) x, self_mem_nhdsWithin] with p hp hpr
    rcases hpr with ⟨⟨v', t⟩, rfl⟩
    have hv : (bdyRightModelHomeo e).symm (v', t) ∈ c.target := by
      have hp2 : I₂.symm (I₂ (v', t)) ∈ (c.trans (bdyRightModelHomeo e).toOpenPartialHomeomorph).target := hp.2
      rw [I₂.left_inv] at hp2; exact hp2.2
    change I₁ (c (c.symm ((bdyRightModelHomeo e).symm (I₂.symm (I₂ (v', t)))))) = (bdyRightCLE e).symm (I₂ (v', t))
    rw [I₂.left_inv, c.right_inv hv]; rfl

/-- The boundary of `BdyRightTransport e (W × N)` equals `(∂W) ×ˢ univ`. -/
lemma boundary_prod [TopologicalSpace W] [ChartedSpace (ModelProd E₁ (EuclideanHalfSpace 1)) W]
    (N : Type*) [TopologicalSpace N] [ChartedSpace E₂ N] :
    (𝓘(ℝ, E').prod (𝓡∂ 1)).boundary (BdyRightTransport e (W × N)) =
      ((𝓘(ℝ, E₁).prod (𝓡∂ 1)).boundary W) ×ˢ (univ : Set N) := by
  ext p
  let q : W × N := p
  change (𝓘(ℝ, E').prod (𝓡∂ 1)).IsBoundaryPoint p ↔
    (𝓘(ℝ, E₁).prod (𝓡∂ 1)).IsBoundaryPoint q.1 ∧ q.2 ∈ (univ : Set N)
  rw [and_iff_left (mem_univ q.2)]
  simp only [ModelWithCorners.IsBoundaryPoint, extChartAt, OpenPartialHomeomorph.extend_coe,
    Function.comp_apply, ModelWithCorners.prod_apply, ModelWithCorners.range_prod,
    modelWithCornersSelf_coe, range_id, frontier_prod_eq, frontier_univ, empty_prod, union_empty,
    closure_univ, mem_prod, mem_univ, true_and]
  rfl

end BdyRightTransport

/-! ### Transported Boundary Collars on Products -/

section CollarProduct

variable {k : WithTop ℕ∞} (e : (E₁ × E₂) ≃L[ℝ] E')
  {M N W : Type*} [TopologicalSpace M] [ChartedSpace E₁ M] [IsManifold 𝓘(ℝ, E₁) k M]
  [TopologicalSpace N] [ChartedSpace E₂ N] [IsManifold 𝓘(ℝ, E₂) k N]
  [TopologicalSpace W] [ChartedSpace (ModelProd E₁ (EuclideanHalfSpace 1)) W]
  [IsManifold (𝓘(ℝ, E₁).prod (𝓡∂ 1)) k W]

/-- Transport a boundary collar `c` on `W` to `BdyRightTransport e (W × N)`. -/
def transportCollarRight (c : BoundaryCollar 𝓘(ℝ, E₁) k M W) :
    BoundaryCollar 𝓘(ℝ, E') k (ProdModelTransport e (M × N)) (BdyRightTransport e (W × N)) where
  targetOpen := ⟨c.target ×ˢ (univ : Set N), c.isOpen_target.prod isOpen_univ⟩
  toDiffeomorph :=
    { toEquiv :=
        { toFun := fun p ↦
            ⟨((c.toDiffeomorph ⟨(p.1.1.1, p.1.2), p.2⟩).1, p.1.1.2),
              ⟨(c.toDiffeomorph ⟨(p.1.1.1, p.1.2), p.2⟩).2, trivial⟩⟩
          invFun := fun q ↦
            ⟨(((c.toDiffeomorph.symm ⟨q.1.1, q.2.1⟩).1.1, q.1.2),
              (c.toDiffeomorph.symm ⟨q.1.1, q.2.1⟩).1.2),
              (c.toDiffeomorph.symm ⟨q.1.1, q.2.1⟩).2⟩
          left_inv := fun ⟨⟨⟨x, y⟩, t⟩, ht⟩ ↦ by
            ext1; refine Prod.ext (Prod.ext ?_ rfl) ?_
            · exact congrArg (fun p : collarOpen M ↦ p.1.1) (c.toDiffeomorph.left_inv ⟨(x, t), ht⟩)
            · exact congrArg (fun p : collarOpen M ↦ p.1.2) (c.toDiffeomorph.left_inv ⟨(x, t), ht⟩)
          right_inv := fun ⟨⟨w, y⟩, hw⟩ ↦ by
            ext1; exact Prod.ext (congrArg Subtype.val (c.toDiffeomorph.right_inv ⟨w, hw.1⟩)) rfl }
      contMDiff_toFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]
        rintro ⟨⟨p0, t⟩, ht⟩
        have hstep1 : ContMDiffAt (𝓘(ℝ, E').prod (𝓡∂ 1)) ((𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)).prod (𝓡∂ 1)) k
            (fun p : ProdModelTransport e (M × N) × EuclideanHalfSpace 1 ↦
              ((ProdModelTransport.toDiffeomorph e (M × N) k).symm p.1, p.2)) (p0, t) :=
          (((ProdModelTransport.toDiffeomorph e (M × N) k).symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
        have hstep2 : ContMDiffAt ((𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)).prod (𝓡∂ 1)) ((𝓘(ℝ, E₁).prod (𝓡∂ 1)).prod 𝓘(ℝ, E₂)) k
            (fun p : (M × N) × EuclideanHalfSpace 1 ↦ ((p.1.1, p.2), p.1.2)) ((p0 : M × N), t) :=
          (((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk (contMDiff_snd.comp contMDiff_fst)).contMDiffAt
        have ht0 : t.1 0 < 1 := ht
        have hc := (c.contMDiffOn_extendVal (c.bdy (p0 : M × N).1) ((p0 : M × N).1, t) ht0).contMDiffAt
          ((collarOpen M).isOpen.mem_nhds ht0)
        have hstep3 : ContMDiffAt ((𝓘(ℝ, E₁).prod (𝓡∂ 1)).prod 𝓘(ℝ, E₂)) ((𝓘(ℝ, E₁).prod (𝓡∂ 1)).prod 𝓘(ℝ, E₂)) k
            (fun q : (M × EuclideanHalfSpace 1) × N ↦ (c.extendVal (c.bdy (p0 : M × N).1) q.1, q.2))
            (((p0 : M × N).1, t), (p0 : M × N).2) :=
          (hc.comp (((p0 : M × N).1, t), (p0 : M × N).2) contMDiff_fst.contMDiffAt).prodMk contMDiff_snd.contMDiffAt
        have hcomp := (BdyRightTransport.toDiffeomorph e (W × N) k).contMDiff.contMDiffAt.comp (p0, t)
          (hstep3.comp (p0, t) (hstep2.comp (p0, t) hstep1))
        exact ((contMDiffAt_subtype_iff (U := collarOpen (ProdModelTransport e (M × N)))
          (x := ⟨(p0, t), ht⟩)).mpr hcomp).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun ⟨⟨_, t'⟩, ht'⟩ ↦
            Prod.ext (c.extendVal_of_lt (c.bdy (p0 : M × N).1) (show t'.1 0 < 1 from ht')).symm rfl)
      contMDiff_invFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]
        rintro ⟨q0, hw⟩
        let q : W × N := q0
        have hw1 : q.1 ∈ c.target := hw.1
        have hstep1 : ContMDiffAt (𝓘(ℝ, E').prod (𝓡∂ 1)) ((𝓘(ℝ, E₁).prod (𝓡∂ 1)).prod 𝓘(ℝ, E₂)) k
            (BdyRightTransport.toDiffeomorph e (W × N) k).symm q0 :=
          (BdyRightTransport.toDiffeomorph e (W × N) k).symm.contMDiff.contMDiffAt
        have hcs := (c.contMDiffOn_extendSymmVal (c.toDiffeomorph.symm ⟨q.1, hw1⟩).1
          q.1 hw1).contMDiffAt (c.isOpen_target.mem_nhds hw1)
        have hstep2 : ContMDiffAt ((𝓘(ℝ, E₁).prod (𝓡∂ 1)).prod 𝓘(ℝ, E₂)) ((𝓘(ℝ, E₁).prod (𝓡∂ 1)).prod 𝓘(ℝ, E₂)) k
            (fun r : W × N ↦ (c.extendSymmVal (c.toDiffeomorph.symm ⟨q.1, hw1⟩).1 r.1, r.2)) q :=
          (hcs.comp q contMDiff_fst.contMDiffAt).prodMk contMDiff_snd.contMDiffAt
        have hstep3 : ContMDiffAt ((𝓘(ℝ, E₁).prod (𝓡∂ 1)).prod 𝓘(ℝ, E₂)) ((𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)).prod (𝓡∂ 1)) k
            (fun r : (M × EuclideanHalfSpace 1) × N ↦ ((r.1.1, r.2), r.1.2))
            (c.extendSymmVal (c.toDiffeomorph.symm ⟨q.1, hw1⟩).1 q.1, q.2) :=
          (((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk (contMDiff_snd.comp contMDiff_fst)).contMDiffAt
        have hstep4 : ContMDiffAt ((𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)).prod (𝓡∂ 1)) (𝓘(ℝ, E').prod (𝓡∂ 1)) k
            (fun p : (M × N) × EuclideanHalfSpace 1 ↦ (ProdModelTransport.toDiffeomorph e (M × N) k p.1, p.2))
            (((c.extendSymmVal (c.toDiffeomorph.symm ⟨q.1, hw1⟩).1 q.1).1, q.2),
              (c.extendSymmVal (c.toDiffeomorph.symm ⟨q.1, hw1⟩).1 q.1).2) :=
          (((ProdModelTransport.toDiffeomorph e (M × N) k).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
        have hcomp := hstep4.comp q0 (hstep3.comp q0 (hstep2.comp q0 hstep1))
        exact ((contMDiffAt_subtype_iff
          (U := (⟨c.target ×ˢ (univ : Set N), c.isOpen_target.prod isOpen_univ⟩ : Opens (BdyRightTransport e (W × N))))
          (x := ⟨q0, hw⟩)).mpr hcomp).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun ⟨q', hw'⟩ ↦ by
            have h := c.extendSymmVal_of_mem (c.toDiffeomorph.symm ⟨q.1, hw1⟩).1 hw'.1
            exact Prod.ext (Prod.ext (congrArg Prod.fst h).symm rfl) (congrArg Prod.snd h).symm) }

end CollarProduct

/-! ### Auxiliary Diffeomorphisms for Product Algebra -/

section ProductDiffeos

variable {k : WithTop ℕ∞}

/-- Coordinate swap diffeomorphism `ProdModelTransport e (M × N) ≃ₘ^k ProdModelTransport (prodComm.trans e) (N × M)`. -/
def prodSwapDiffeo (e : (E₁ × E₂) ≃L[ℝ] E') (M N : Type*)
    [TopologicalSpace M] [ChartedSpace E₁ M] [IsManifold 𝓘(ℝ, E₁) k M]
    [TopologicalSpace N] [ChartedSpace E₂ N] [IsManifold 𝓘(ℝ, E₂) k N] :
    Diffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E')
      (ProdModelTransport e (M × N))
      (ProdModelTransport ((ContinuousLinearEquiv.prodComm ℝ E₂ E₁).trans e) (N × M)) k :=
  let e' := (ContinuousLinearEquiv.prodComm ℝ E₂ E₁).trans e
  let dSwap : Diffeomorph (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₁)) (M × N) (N × M) k :=
    { toEquiv := Equiv.prodComm M N
      contMDiff_toFun := contMDiff_snd.prodMk contMDiff_fst
      contMDiff_invFun := contMDiff_snd.prodMk contMDiff_fst }
  ((ProdModelTransport.toDiffeomorph e (M × N) k).symm.trans dSwap).trans
    (ProdModelTransport.toDiffeomorph e' (N × M) k)

/-- Left distributivity diffeomorphism `(M₁ ⊕ M₂) × N ≃ₘ^k (M₁ × N) ⊕ (M₂ × N)` over `𝓘(ℝ, E')`. -/
def sumProdDistribDiffeo (e : (E₁ × E₂) ≃L[ℝ] E') (M₁ M₂ N : Type*)
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℝ, E₁) k M₁]
    [TopologicalSpace M₂] [ChartedSpace E₁ M₂] [IsManifold 𝓘(ℝ, E₁) k M₂]
    [TopologicalSpace N] [ChartedSpace E₂ N] [IsManifold 𝓘(ℝ, E₂) k N] :
    Diffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E')
      (ProdModelTransport e ((M₁ ⊕ M₂) × N))
      (ProdModelTransport e (M₁ × N) ⊕ ProdModelTransport e (M₂ × N)) k :=
  let dRaw : Diffeomorph (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂))
      ((M₁ ⊕ M₂) × N) ((M₁ × N) ⊕ (M₂ × N)) k :=
    { toEquiv := Equiv.sumProdDistrib M₁ M₂ N
      contMDiff_toFun := by
        rintro ⟨a | b, y⟩
        · have hg : ContMDiff (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) k
              (fun p : (M₁ ⊕ M₂) × N ↦ (Sum.inl (Sum.elim id (fun _ ↦ a) p.1, p.2) : (M₁ × N) ⊕ (M₂ × N))) :=
            ContMDiff.inl.comp (((contMDiff_id.sumElim contMDiff_const).comp contMDiff_fst).prodMk contMDiff_snd)
          refine hg.contMDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [(isOpen_range_inl.preimage continuous_fst).mem_nhds ⟨a, rfl⟩] with p hp
          rcases p with ⟨_ | _, _⟩; · rfl
          · rcases hp with ⟨_, h⟩; exact False.elim (Sum.inl_ne_inr h)
        · have hg : ContMDiff (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) k
              (fun p : (M₁ ⊕ M₂) × N ↦ (Sum.inr (Sum.elim (fun _ ↦ b) id p.1, p.2) : (M₁ × N) ⊕ (M₂ × N))) :=
            ContMDiff.inr.comp (((contMDiff_const.sumElim contMDiff_id).comp contMDiff_fst).prodMk contMDiff_snd)
          refine hg.contMDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [(isOpen_range_inr.preimage continuous_fst).mem_nhds ⟨b, rfl⟩] with p hp
          rcases p with ⟨_ | _, _⟩
          · rcases hp with ⟨_, h⟩; exact False.elim (Sum.inr_ne_inl h)
          · rfl
      contMDiff_invFun :=
        ((ContMDiff.inl.comp contMDiff_fst).prodMk contMDiff_snd).sumElim
          ((ContMDiff.inr.comp contMDiff_fst).prodMk contMDiff_snd) }
  let dSum : Diffeomorph (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E')
      ((M₁ × N) ⊕ (M₂ × N)) (ProdModelTransport e (M₁ × N) ⊕ ProdModelTransport e (M₂ × N)) k :=
    { toEquiv := Equiv.sumCongr (ProdModelTransport.toDiffeomorph e (M₁ × N) k).toEquiv
        (ProdModelTransport.toDiffeomorph e (M₂ × N) k).toEquiv
      contMDiff_toFun :=
        (ContMDiff.inl.comp (ProdModelTransport.toDiffeomorph e (M₁ × N) k).contMDiff).sumElim
          (ContMDiff.inr.comp (ProdModelTransport.toDiffeomorph e (M₂ × N) k).contMDiff)
      contMDiff_invFun :=
        (ContMDiff.inl.comp (ProdModelTransport.toDiffeomorph e (M₁ × N) k).symm.contMDiff).sumElim
          (ContMDiff.inr.comp (ProdModelTransport.toDiffeomorph e (M₂ × N) k).symm.contMDiff) }
  ((ProdModelTransport.toDiffeomorph e ((M₁ ⊕ M₂) × N) k).symm.trans dRaw).trans dSum

/-- Diffeomorphism between any two empty manifolds over `𝓘(ℝ, E')`. -/
def emptyDiffeo {M₁ M₂ : Type*} [IsEmpty M₁] [IsEmpty M₂]
    [TopologicalSpace M₁] [ChartedSpace E' M₁] [TopologicalSpace M₂] [ChartedSpace E' M₂] :
    Diffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E') M₁ M₂ k where
  toEquiv := Equiv.equivOfIsEmpty M₁ M₂
  contMDiff_toFun := fun x ↦ IsEmpty.elim' inferInstance x
  contMDiff_invFun := fun y ↦ IsEmpty.elim' inferInstance y

end ProductDiffeos

end ProdTransport

/-! ### Product of Singular Manifolds and Bordisms over `PUnit` -/

section BordismProduct

variable {k : WithTop ℕ∞} {m n d : ℕ}

/-- Cartesian product of two Hausdorff singular manifolds over `PUnit`, transported along a CLE `e`. -/
abbrev prodSingular (e : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (s : HausdorffSingularManifold.{0} PUnit k (𝓡 m)) (t : HausdorffSingularManifold.{0} PUnit k (𝓡 n)) :
    HausdorffSingularManifold.{0} PUnit k (𝓡 d) where
  M := ProdModelTransport e (s.M × t.M); f := fun _ ↦ PUnit.unit; hf := continuous_const

/-- Right Cartesian product of a bordism `B : SmoothBordism s u` with a Hausdorff singular manifold `t`. -/
def prodRight (e : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {s u : HausdorffSingularManifold.{0} PUnit k (𝓡 m)} (B : SmoothBordism s u)
    (t : HausdorffSingularManifold.{0} PUnit k (𝓡 n)) :
    SmoothBordism (prodSingular e s t) (prodSingular e u t) where
  W := BdyRightTransport e (B.W × t.M); F := fun _ ↦ PUnit.unit; hF := continuous_const
  leftCollar := transportCollarRight e (N := t.M) B.leftCollar
  rightCollar := transportCollarRight e (N := t.M) B.rightCollar
  disjoint_collars := Set.disjoint_left.mpr fun _ hL hR ↦ Set.disjoint_left.mp B.disjoint_collars hL.1 hR.1
  boundary_eq := by
    rw [BdyRightTransport.boundary_prod e B.W t.M, B.boundary_eq]; ext ⟨w, y⟩; constructor
    · rintro ⟨⟨x, rfl⟩ | ⟨z, rfl⟩, _⟩; exacts [Or.inl ⟨(x, y), rfl⟩, Or.inr ⟨(z, y), rfl⟩]
    · rintro (⟨⟨x, y'⟩, h⟩ | ⟨⟨z, y'⟩, h⟩)
      · cases h; exact ⟨Or.inl ⟨x, rfl⟩, trivial⟩
      · cases h; exact ⟨Or.inr ⟨z, rfl⟩, trivial⟩
  left_compat := fun _ ↦ rfl; right_compat := fun _ ↦ rfl

/-- Left Cartesian product of a Hausdorff singular manifold `s` with a bordism `B : SmoothBordism t u`. -/
def prodLeft (e : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (s : HausdorffSingularManifold.{0} PUnit k (𝓡 m))
    {t u : HausdorffSingularManifold.{0} PUnit k (𝓡 n)} (B : SmoothBordism t u) :
    SmoothBordism (prodSingular e s t) (prodSingular e s u) :=
  let eSwap := (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).trans e
  let B' := prodRight eSwap B s
  let φt := prodSwapDiffeo (k := k) e s.M t.M
  let φu := prodSwapDiffeo (k := k) e s.M u.M
  { W := B'.W, F := B'.F, hF := B'.hF
    leftCollar := B'.leftCollar.preComp φt
    rightCollar := B'.rightCollar.preComp φu
    disjoint_collars := B'.disjoint_collars
    boundary_eq := by
      rw [B'.boundary_eq]; ext w; constructor
      · rintro (⟨p, rfl⟩ | ⟨q, rfl⟩)
        exacts [Or.inl ⟨φt.symm p, by simp [BoundaryCollar.preComp_bdy]⟩,
          Or.inr ⟨φu.symm q, by simp [BoundaryCollar.preComp_bdy]⟩]
      · rintro (⟨p, rfl⟩ | ⟨q, rfl⟩); exacts [Or.inl ⟨φt p, rfl⟩, Or.inr ⟨φu q, rfl⟩]
    left_compat := fun _ ↦ rfl, right_compat := fun _ ↦ rfl }

end BordismProduct

/-! ### Bilinear Product Pairing on `UnorientedBordismGroup` -/

namespace UnorientedBordismGroupK

variable {k : WithTop ℕ∞} {hk : k ≠ 0}

/-- Bilinear Cartesian product pairing `𝔑_m(pt) →+ 𝔑_n(pt) →+ 𝔑_{m+n}(pt)` at smoothness `k ≠ 0`. -/
def mul (m n : ℕ) :
    UnorientedBordismGroupK k hk m PUnit →+
      UnorientedBordismGroupK k hk n PUnit →+ UnorientedBordismGroupK k hk (m + n) PUnit where
  toFun a :=
    Quotient.liftOn' a
      (fun s ↦
        { toFun := Quotient.lift (fun t ↦ mk (prodSingular (finAddCLE m n) s t))
            fun _ _ ⟨B⟩ ↦ Quotient.sound ⟨prodLeft (finAddCLE m n) s B⟩
          map_zero' := Quotient.sound ⟨SmoothBordism.ofDiffeomorph
            (emptyDiffeo (E' := EuclideanSpace ℝ (Fin (m + n))) (k := k)) (fun _ ↦ rfl)⟩
          map_add' := fun b₁ b₂ ↦ Quotient.inductionOn₂' b₁ b₂ fun t₁ t₂ ↦ by
            let e := finAddCLE m n
            let eSwap := (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).trans e
            let d1 := prodSwapDiffeo (k := k) e s.M (t₁.M ⊕ t₂.M)
            let d2 := sumProdDistribDiffeo (k := k) eSwap t₁.M t₂.M s.M
            let d3 : Diffeomorph (𝓡 (m + n)) (𝓡 (m + n))
                (ProdModelTransport eSwap (t₁.M × s.M) ⊕ ProdModelTransport eSwap (t₂.M × s.M))
                (ProdModelTransport e (s.M × t₁.M) ⊕ ProdModelTransport e (s.M × t₂.M)) k :=
              { toEquiv := Equiv.sumCongr (prodSwapDiffeo (k := k) e s.M t₁.M).symm.toEquiv
                  (prodSwapDiffeo (k := k) e s.M t₂.M).symm.toEquiv
                contMDiff_toFun :=
                  (ContMDiff.inl.comp (prodSwapDiffeo (k := k) e s.M t₁.M).symm.contMDiff).sumElim
                    (ContMDiff.inr.comp (prodSwapDiffeo (k := k) e s.M t₂.M).symm.contMDiff)
                contMDiff_invFun :=
                  (ContMDiff.inl.comp (prodSwapDiffeo (k := k) e s.M t₁.M).contMDiff).sumElim
                    (ContMDiff.inr.comp (prodSwapDiffeo (k := k) e s.M t₂.M).contMDiff) }
            exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph ((d1.trans d2).trans d3) (fun _ ↦ rfl)⟩ })
      (fun _ _ ⟨B⟩ ↦ by ext b; exact Quotient.inductionOn' b fun t ↦ Quotient.sound ⟨prodRight (finAddCLE m n) B t⟩)
  map_zero' := by
    ext b; exact Quotient.inductionOn' b fun t ↦
      Quotient.sound ⟨SmoothBordism.ofDiffeomorph (emptyDiffeo (E' := EuclideanSpace ℝ (Fin (m + n))) (k := k)) (fun _ ↦ rfl)⟩
  map_add' a₁ a₂ := by
    ext b; exact Quotient.inductionOn₃' a₁ a₂ b fun s₁ s₂ t ↦
      Quotient.sound ⟨SmoothBordism.ofDiffeomorph (sumProdDistribDiffeo (k := k) (finAddCLE m n) s₁.M s₂.M t.M) (fun _ ↦ rfl)⟩

lemma mul_mk (m n : ℕ) (s : HausdorffSingularManifold.{0} PUnit k (𝓡 m))
    (t : HausdorffSingularManifold.{0} PUnit k (𝓡 n)) :
    (mul (k := k) (hk := hk) m n (mk s)) (mk t) = mk (prodSingular (finAddCLE m n) s t) := rfl

end UnorientedBordismGroupK

namespace UnorientedBordismGroup

/-- Bilinear Cartesian product pairing `𝔑_m(pt) →+ 𝔑_n(pt) →+ 𝔑_{m+n}(pt)` on smooth unoriented
bordism groups. -/
def mul (m n : ℕ) :
    UnorientedBordismGroup m PUnit →+ UnorientedBordismGroup n PUnit →+ UnorientedBordismGroup (m + n) PUnit :=
  UnorientedBordismGroupK.mul m n

end UnorientedBordismGroup

/-! ### Concrete Sanity Check: `[pt] * [pt] = [pt]` -/

/-- Sanity check: the product of two 0-dimensional point classes equals the point class in `𝔑_0(pt)`. -/
theorem mul_point_point :
    UnorientedBordismGroup.mul 0 0
      (UnorientedBordismGroupK.mk pointSingularManifold)
      (UnorientedBordismGroupK.mk pointSingularManifold) =
    UnorientedBordismGroupK.mk pointSingularManifold := by
  let d0 : Diffeomorph (𝓡 0) (𝓡 0) (ProdModelTransport (finAddCLE 0 0) (Unit × Unit)) Unit ∞ :=
    { toEquiv := Equiv.prodPUnit Unit
      contMDiff_toFun := fun _ ↦ by
        rw [contMDiffAt_iff]; refine ⟨continuousAt_const, ?_⟩
        exact contDiffWithinAt_id.congr (fun _ _ ↦ by ext i; exact i.elim0) (by ext i; exact i.elim0)
      contMDiff_invFun := fun _ ↦ by
        rw [contMDiffAt_iff]; refine ⟨continuousAt_const, ?_⟩
        exact contDiffWithinAt_id.congr (fun _ _ ↦ by ext i; exact i.elim0) (by ext i; exact i.elim0) }
  exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph d0 (fun _ ↦ rfl)⟩

end SymmetryPhysics.Topology.GeometricBordism
