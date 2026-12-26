/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismCore

/-!
# Cylinders, Diffeomorphism Invariance, and Symmetry of Collared `θ`-Bordisms

Constructs `ofDiffeomorphWithHeight`, `cylOfLength`, `refl`, `ofDiffeomorph` (straight cylinders of
arbitrary positive height `L > 0` on `ProdOpen s.M I`) and `ThetaBordism.symm` (reversing height
`τ ↦ L - τ` and lifting the reflection in `e_{n+k}` via `planarRot (n+k) (n+k+1)` continuously
damped to `1` on the collars).
-/

noncomputable section

open Set Function Filter Topology Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Open-Subtype Derivative Helpers and Cylinder Bordisms -/

section Cylinders

lemma hasMFDerivAt_opens_real_val (I : TopologicalSpace.Opens ℝ) (r : I) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : I → ℝ) r (ContinuousLinearMap.id ℝ ℝ) := by
  have : Nonempty I := ⟨r⟩
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hev : ∀ᶠ t : ℝ in 𝓝[Set.range (𝓘(ℝ, ℝ))] r.1,
      writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r (Subtype.val : I → ℝ) t = id t := by
    filter_upwards [nhdsWithin_le_nhds (I.isOpen.mem_nhds r.2)] with t ht
    have htgt : t ∈ (chartAt ℝ r).target := by
      have hsrc : (⟨t, ht⟩ : I) ∈ (chartAt ℝ r).source := by
        change (⟨t, ht⟩ : I) ∈ ((chartAt ℝ (r.1 : ℝ)).subtypeRestr (hs := ⟨r.1, r.2⟩)).source
        rw [OpenPartialHomeomorph.subtypeRestr_source]; exact mem_univ t
      have hmap := (chartAt ℝ r).map_source hsrc
      have hval : (chartAt ℝ r) ⟨t, ht⟩ = t := by
        change (chartAt ℝ (r.1 : ℝ)) t = t; simp [chartAt_self_eq]
      rwa [hval] at hmap
    have hri := (chartAt ℝ r).right_inv htgt
    have hch : ∀ u : I, (chartAt ℝ r) u = u.1 := fun u => by
      change (chartAt ℝ (r.1 : ℝ)) u.1 = u.1; simp [chartAt_self_eq]
    simpa [writtenInExtChartAt, extChartAt, chartAt_self_eq, hch] using hri
  have hval : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r (Subtype.val : I → ℝ) r.1 = id r.1 :=
    hev.self_of_nhdsWithin (mem_range_self r.1)
  exact (hasFDerivAt_id r.1).hasFDerivWithinAt.congr_of_eventuallyEq hev hval

/-- Straight cylinder `θ`-bordism of arbitrary positive height `L > 0` induced by a diffeomorphism
`φ : s.M ≃ₘ^∞ t.M` preserving `e`, `f`, and `lift`. -/
def ThetaBordism.ofDiffeomorphWithHeight {n k N : ℕ} {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold n k N hN θ X}
    (L : ℝ) (hL : 0 < L) (φ : Diffeomorph (𝓡 n) (𝓡 n) s.M t.M ∞)
    (he : ∀ x, t.e (φ x) = s.e x) (hf : ∀ x, t.f (φ x) = s.f x)
    (hlift : ∀ x, t.lift.lift (φ x) = s.lift.lift x) :
    ThetaBordism hN1 s t := by
  let δ := L / 4
  have hδ : 0 < δ := by positivity
  have hδlt : 2 * δ < L := by dsimp [δ]; linarith
  let I : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-δ) (L + δ), isOpen_Ioo⟩
  let U := ProdOpen s.M I
  let d : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) (s.M × I) U ∞ := ProdOpen.diffeo
  let E : U → EuclideanSpace ℝ (Fin (n + k + 1)) := fun p => snocVec (n + k) (s.e p.val.1, p.val.2.1)
  have hE_prod : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + 1)) ∞ (E ∘ d) :=
    (snocVec (n + k)).contDiff.contMDiff.comp
      ((s.e_smooth.comp contMDiff_fst).prodMk_space (contMDiff_subtype_val.comp contMDiff_snd))
  have hE_smooth : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E := by
    simpa [Function.comp_def, d, ProdOpen.diffeo, ProdOpen.toProdHomeo] using hE_prod.comp d.symm.contMDiff
  have hE_inj : Injective E := fun ⟨⟨x₁, r₁⟩⟩ ⟨⟨x₂, r₂⟩⟩ h => by
    have h1 := (snocVec (n + k)).injective h
    exact congrArg ProdOpen.mk (Prod.ext (s.e_inj (congrArg Prod.fst h1)) (Subtype.ext (congrArg Prod.snd h1)))
  have hE_imm : ∀ z : U, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z) := fun z => by
    rcases z with ⟨p⟩
    have hcomp : mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + 1)) (E ∘ d) p =
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E (d p)).comp (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) d p) :=
      mfderiv_comp p ((hE_smooth (d p)).mdifferentiableAt (by simp))
        (d.contMDiff.mdifferentiable (by simp) p)
    have hsurj : Surjective (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) d p) := by
      have hi := mfderiv_comp (d p) (d.contMDiff.mdifferentiable (by simp) p)
        (d.symm.contMDiff.mdifferentiable (by simp) (d p))
      rw [show (d ∘ d.symm) = id from funext d.apply_symm_apply, mfderiv_id] at hi
      exact fun v => ⟨mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) d.symm (d p) v,
        (DFunLike.congr_fun hi v).symm⟩
    have hinjP : Injective (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + 1)) (E ∘ d) p) := by
      let pr : EuclideanSpace ℝ (Fin (n + k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) :=
        projVec (Nat.le_succ (n + k))
      let lc : EuclideanSpace ℝ (Fin (n + k + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last (n + k))
      have h1 : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k)) (pr ∘ (E ∘ d)) p
          ((mfderiv (𝓡 n) (𝓡 (n + k)) s.e p.1).comp
            (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 n) p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2))) := by
        have heq : pr ∘ (E ∘ d) = fun q : s.M × I => s.e q.1 := funext fun q => projVec_snocVec _ _
        rw [heq]
        exact ((s.e_smooth p.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
          (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (x := p))
      have h2 : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (lc ∘ (E ∘ d)) p
          ((ContinuousLinearMap.id ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 n) p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2))) := by
        have heq : lc ∘ (E ∘ d) = fun q : s.M × I => q.2.1 := funext fun q => snocVec_last _ _
        rw [heq]
        exact (hasMFDerivAt_opens_real_val I p.2).comp p
          (hasMFDerivAt_snd (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (x := p))
      have hc1 := (pr.hasFDerivAt.hasMFDerivAt.comp p ((hE_prod p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      have hc2 := (lc.hasFDerivAt.hasMFDerivAt.comp p ((hE_prod p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      rw [h1.mfderiv] at hc1; rw [h2.mfderiv] at hc2
      intro ⟨v₁, t₁⟩ ⟨v₂, t₂⟩ hv
      have hfst : mfderiv (𝓡 n) (𝓡 (n + k)) s.e p.1 v₁ = mfderiv (𝓡 n) (𝓡 (n + k)) s.e p.1 v₂ :=
        (DFunLike.congr_fun hc1 (v₁, t₁)).trans ((congrArg pr hv).trans (DFunLike.congr_fun hc1 (v₂, t₂)).symm)
      have hsnd : t₁ = t₂ :=
        (DFunLike.congr_fun hc2 (v₁, t₁)).trans ((congrArg lc hv).trans (DFunLike.congr_fun hc2 (v₂, t₂)).symm)
      exact Prod.ext (s.e_imm p.1 hfst) hsnd
    intro v₁ v₂ hv
    obtain ⟨w₁, rfl⟩ := hsurj v₁; obtain ⟨w₂, rfl⟩ := hsurj v₂
    exact congrArg _ (hinjP (by rw [hcomp]; exact hv))
  have hnorm : ∀ z : U, ∀ v : EuclideanSpace ℝ (Fin (n + k + 1)),
      v ∈ normalSubspace (n + 1) E z ↔
        v (Fin.last (n + k)) = 0 ∧ projVec (Nat.le_succ (n + k)) v ∈ normalSubspace n s.e z.val.1 := by
    intro ⟨⟨x, r⟩⟩ v
    let ψ : s.M × ℝ → U := fun q =>
      if hq : q.2 ∈ Set.Ioo (-δ) (L + δ) then ⟨(q.1, ⟨q.2, hq⟩)⟩ else ⟨(q.1, r)⟩
    have hψ_at : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ ψ (x, r.1) := by
      have h2 : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q : s.M × ℝ => (ψ q).val.2) (x, r.1) :=
        contMDiffAt_opens_mk (f := fun q : s.M × ℝ => (ψ q).val.2) <|
          contMDiffAt_snd.congr_of_eventuallyEq
            (Filter.Eventually.mono ((isOpen_Ioo.preimage continuous_snd).mem_nhds r.2) fun q hq => by
              dsimp only [ψ]; rw [dif_pos hq])
      have hsub : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ (fun q => (ψ q).val) (x, r.1) :=
        (contMDiffAt_fst.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
          dsimp only [ψ]; split_ifs <;> rfl)).prodMk h2
      have hpt : (ψ (x, r.1)).val = (x, r) := by
        dsimp only [ψ]; rw [dif_pos (show r.1 ∈ Set.Ioo (-δ) (L + δ) from r.2)]
      exact (hpt ▸ d.contMDiff (x, r)).comp (x, r.1) hsub
    have hEψ : E ∘ ψ =ᶠ[𝓝 (x, r.1)] fun q => snocVec (n + k) (s.e q.1, q.2) :=
      Filter.Eventually.mono ((isOpen_Ioo.preimage continuous_snd).mem_nhds r.2) fun q hq => by
        dsimp only [Function.comp_apply, E, ψ]; rw [dif_pos hq]
    have hψ0 : ψ (x, r.1) = ⟨(x, r)⟩ := by
      dsimp only [ψ]; rw [dif_pos (show r.1 ∈ Set.Ioo (-δ) (L + δ) from r.2)]
    simpa [hψ0] using normalSubspace_of_straight_chart s.e_smooth s.e_imm hE_smooth hψ_at
      (hψ0 ▸ hE_imm ⟨(x, r)⟩) hEψ v
  have hgauss : ∀ z : U, bordismNormalGaussMap n E hE_imm hN1 z = normalGaussMap n s.e s.e_imm hN z.val.1 :=
    fun z => bordismNormalGaussMap_eq_normalGaussMap_of_straight s.e_imm hE_imm hN1 (hnorm z)
  let mkCollar : ∀ (a b : ℝ) (ha : -δ ≤ a) (hb : b ≤ L + δ) (S : TopologicalSpace.Opens U)
      (hS : ∀ z : U, z ∈ S ↔ a < z.val.2.1 ∧ z.val.2.1 < b),
      Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
        (s.M × (⟨Set.Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) S ∞ := fun a b ha hb S hS =>
    { toEquiv :=
        { toFun := fun q => ⟨⟨(q.1, ⟨q.2.1, lt_of_le_of_lt ha q.2.2.1, lt_of_lt_of_le q.2.2.2 hb⟩)⟩,
            (hS _).mpr q.2.2⟩
          invFun := fun q => (q.1.val.1, ⟨q.1.val.2.1, (hS q.1).mp q.2⟩)
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨⟨_, ⟨_, _⟩⟩⟩, _⟩ => rfl }
      contMDiff_toFun := contMDiff_opens_mk <| d.contMDiff.comp <|
        contMDiff_fst.prodMk (contMDiff_opens_mk (U := I)
          ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := ∞) (U := ⟨Set.Ioo a b, isOpen_Ioo⟩)).comp contMDiff_snd))
      contMDiff_invFun :=
        (contMDiff_fst.comp (d.symm.contMDiff.comp contMDiff_subtype_val)).prodMk
          (contMDiff_opens_mk (U := ⟨Set.Ioo a b, isOpen_Ioo⟩)
            (f := fun q : S => (⟨q.1.val.2.1, (hS q.1).mp q.2⟩ : (⟨Set.Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)))
            ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := ∞) (U := I)).comp
              (contMDiff_snd.comp (d.symm.contMDiff.comp contMDiff_subtype_val)))) }
  let leftC := mkCollar (-δ) δ le_rfl (by linarith)
    ⟨{z : U | (E z) (Fin.last (n + k)) < δ},
      isOpen_lt ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE_smooth.continuous) continuous_const⟩
    (fun z => by simp [E, z.val.2.2.1])
  let rightBase := mkCollar (L - δ) (L + δ) (by linarith) le_rfl
    ⟨{z : U | L - δ < (E z) (Fin.last (n + k))},
      isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE_smooth.continuous)⟩
    (fun z => by simp [E, z.val.2.2.2])
  let rightC : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (t.M × (⟨Set.Ioo (L - δ) (L + δ), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
      (⟨{z : U | L - δ < (E z) (Fin.last (n + k))},
        isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE_smooth.continuous)⟩ :
        TopologicalSpace.Opens U) ∞ :=
    { toEquiv := (φ.symm.toEquiv.prodCongr (Equiv.refl _)).trans rightBase.toEquiv
      contMDiff_toFun := rightBase.contMDiff.comp ((φ.symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
      contMDiff_invFun := (φ.contMDiff.comp (contMDiff_fst.comp rightBase.symm.contMDiff)).prodMk
        (contMDiff_snd.comp rightBase.symm.contMDiff) }
  exact
    { L := L, L_pos := hL, δ := δ, δ_pos := hδ, δ_lt := hδlt,
      U := U, E := E, E_smooth := hE_smooth, E_inj := hE_inj, E_imm := hE_imm,
      tau_bounds := fun z => by
        rw [show (E z) (Fin.last (n + k)) = z.val.2.1 from snocVec_last _ _]; exact z.val.2.2,
      slab_compact := by
        let f0 : s.M × Set.Icc (0 : ℝ) L → U := fun q =>
          ⟨(q.1, ⟨q.2.1, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩)⟩
        have hf0 : Continuous f0 := ProdOpen.toProdHomeo.symm.continuous.comp
          (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
        have himg : {z : U | 0 ≤ (E z) (Fin.last (n + k)) ∧ (E z) (Fin.last (n + k)) ≤ L} = Set.range f0 := by
          ext ⟨⟨x, r⟩⟩; simp only [mem_ofPred_eq, E, snocVec_last, mem_range, Prod.exists, Subtype.exists]
          exact ⟨fun hr => ⟨x, r.1, hr, rfl⟩, fun ⟨_, _, hr, h⟩ => by cases h; exact hr⟩
        rw [himg]; exact isCompact_range hf0,
      leftCollar := leftC, rightCollar := rightC,
      leftCollar_E := fun _ _ => rfl,
      rightCollar_E := fun y r => by
        change snocVec (n + k) (s.e (φ.symm y), r.1) = snocVec (n + k) (t.e y, r.1)
        rw [← he (φ.symm y), φ.apply_symm_apply],
      F := ⟨fun p => s.f p.val.1, s.f.continuous.comp (continuous_fst.comp ProdOpen.toProdHomeo.continuous)⟩,
      leftCollar_F := fun _ _ => rfl,
      rightCollar_F := fun y _ => by change s.f (φ.symm y) = t.f y; rw [← hf (φ.symm y), φ.apply_symm_apply],
      lift := ⟨⟨fun p => s.lift.lift p.val.1,
          s.lift.lift.continuous.comp (continuous_fst.comp ProdOpen.toProdHomeo.continuous)⟩,
        fun p => (s.lift.map_lift p.val.1).trans (hgauss p).symm⟩,
      leftCollar_lift := fun _ _ => rfl,
      rightCollar_lift := fun y _ => by
        change s.lift.lift (φ.symm y) = t.lift.lift y; rw [← hlift (φ.symm y), φ.apply_symm_apply] }

def ThetaBordism.cylOfLength {n k N : ℕ} {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (L : ℝ) (hL : 0 < L) (s : ThetaSingularManifold n k N hN θ X) : ThetaBordism hN1 s s :=
  ThetaBordism.ofDiffeomorphWithHeight hN1 L hL (Diffeomorph.refl (𝓡 n) s.M ∞)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

def ThetaBordism.refl {n k N : ℕ} {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X) : ThetaBordism hN1 s s :=
  ThetaBordism.cylOfLength hN1 1 zero_lt_one s

def ThetaBordism.ofDiffeomorph {n k N : ℕ} {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold n k N hN θ X} (φ : Diffeomorph (𝓡 n) (𝓡 n) s.M t.M ∞)
    (he : ∀ x, t.e (φ x) = s.e x) (hf : ∀ x, t.f (φ x) = s.f x)
    (hlift : ∀ x, t.lift.lift (φ x) = s.lift.lift x) : ThetaBordism hN1 s t :=
  ThetaBordism.ofDiffeomorphWithHeight hN1 1 zero_lt_one φ he hf hlift

end Cylinders

/-! ### 2. Symmetry of Collared `θ`-Bordisms -/

section Symmetry

lemma mfderiv_opens_subtype_val_bijective {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    (U : TopologicalSpace.Opens M) (z : U) :
    Bijective (mfderiv (𝓡 m) (𝓡 m) (Subtype.val : U → M) z) := by
  let inv : M → U := fun w => if hw : w ∈ U then ⟨w, hw⟩ else z
  have hinv : ContMDiffAt (𝓡 m) (𝓡 m) ∞ inv z.1 :=
    contMDiffAt_opens_mk (f := inv) <| contMDiffAt_id.congr_of_eventuallyEq
      (Filter.Eventually.mono (U.isOpen.mem_nhds z.2) fun w hw => by
        dsimp only [inv]; rw [dif_pos (show w ∈ U from hw)]; rfl)
  have hsub_md : MDifferentiableAt (𝓡 m) (𝓡 m) (Subtype.val : U → M) z :=
    (contMDiff_subtype_val (I := 𝓡 m) (n := ∞) z).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp z (hinv.mdifferentiableAt (by simp)) hsub_md
  rw [show (inv ∘ Subtype.val) = id from funext fun w => by
    dsimp only [Function.comp_apply, inv]; rw [dif_pos w.2]; rfl, mfderiv_id] at h1
  have hinv0 : inv z.1 = z := by dsimp only [inv]; rw [dif_pos z.2]
  have h2 := mfderiv_comp z.1 (hinv0.symm ▸ hsub_md) (hinv.mdifferentiableAt (by simp))
  have heq : (Subtype.val ∘ inv) =ᶠ[𝓝 z.1] id :=
    Filter.Eventually.mono (U.isOpen.mem_nhds z.2) fun w hw => by
      dsimp only [Function.comp_apply, inv]; rw [dif_pos (show w ∈ U from hw)]; rfl
  rw [heq.mfderiv_eq, mfderiv_id] at h2
  refine ⟨fun v₁ v₂ hv => (DFunLike.congr_fun h1 v₁).trans ((congrArg _ hv).trans (DFunLike.congr_fun h1 v₂).symm),
    fun v => ?_⟩
  have hsurj : ∀ {a : U} (ha : a = z), Surjective (mfderiv (𝓡 m) (𝓡 m) (Subtype.val : U → M) a) →
      Surjective (mfderiv (𝓡 m) (𝓡 m) (Subtype.val : U → M) z) := by rintro _ rfl h; exact h
  exact hsurj hinv0 (fun w => ⟨mfderiv (𝓡 m) (𝓡 m) inv z.1 w, (DFunLike.congr_fun h2 w).symm⟩) v

private def restrictCollarFlip {n : ℕ} {M U : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U]
    [IsManifold (𝓡 (n + 1)) ∞ U]
    {a b c d L : ℝ} {Oold : TopologicalSpace.Opens U} {U' : TopologicalSpace.Opens U}
    {Onew : TopologicalSpace.Opens U'}
    (C : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (M × (⟨Set.Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) Oold ∞)
    (h1 : ∀ r, r ∈ Set.Ioo c d → L - r ∈ Set.Ioo a b)
    (h2 : ∀ (x : M) (r : Set.Ioo c d), (C (x, ⟨L - r.1, h1 r.1 r.2⟩)).1 ∈ U')
    (h3 : ∀ (x : M) (r : Set.Ioo c d), (⟨(C (x, ⟨L - r.1, h1 r.1 r.2⟩)).1, h2 x r⟩ : U') ∈ Onew)
    (h4 : ∀ q : Onew, q.1.1 ∈ Oold)
    (h5 : ∀ q : Onew, L - (C.symm ⟨q.1.1, h4 q⟩).2.1 ∈ Set.Ioo c d) :
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (M × (⟨Set.Ioo c d, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) Onew ∞ :=
  let Iold : TopologicalSpace.Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  let Inew : TopologicalSpace.Opens ℝ := ⟨Set.Ioo c d, isOpen_Ioo⟩
  let toOld : Onew → Oold := fun q => ⟨q.1.1, h4 q⟩
  let flip : M × Inew → M × Iold := fun p => (p.1, ⟨L - p.2.1, h1 p.2.1 p.2.2⟩)
  { toEquiv :=
      { toFun := fun p => ⟨⟨(C (flip p)).1, h2 p.1 p.2⟩, h3 p.1 p.2⟩
        invFun := fun q => ((C.symm (toOld q)).1, ⟨L - (C.symm (toOld q)).2.1, h5 q⟩)
        left_inv := fun ⟨x, r⟩ => by
          dsimp only
          have hsub : toOld ⟨⟨(C (flip (x, r))).1, h2 x r⟩, h3 x r⟩ = C (flip (x, r)) := Subtype.ext rfl
          have hsym : C.symm (toOld ⟨⟨(C (flip (x, r))).1, h2 x r⟩, h3 x r⟩) = flip (x, r) := by
            rw [hsub, C.symm_apply_apply]
          apply Prod.ext
          · exact congrArg (fun p : M × Iold => p.1) hsym
          · apply Subtype.ext; change L - (C.symm _).2.1 = r.1
            rw [hsym]; change L - (L - r.1) = r.1; ring
        right_inv := fun q => Subtype.ext <| Subtype.ext <| by
          set p := C.symm (toOld q)
          have hpair : flip (p.1, ⟨L - p.2.1, h5 q⟩) = p := Prod.ext rfl (Subtype.ext (by ring))
          change (C (flip (p.1, ⟨L - p.2.1, h5 q⟩))).1 = q.1.1
          rw [hpair]; exact congrArg Subtype.val (C.apply_symm_apply (toOld q)) }
    contMDiff_toFun := by
      have hflip : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ flip :=
        contMDiff_fst.prodMk <| contMDiff_opens_mk (U := Iold) (f := fun p : M × Inew => (flip p).2)
          (contMDiff_const.sub ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := ∞) (U := Inew)).comp contMDiff_snd))
      exact contMDiff_opens_mk (U := Onew) <| contMDiff_opens_mk (U := U') <|
        (contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) (U := Oold)).comp (C.contMDiff.comp hflip)
    contMDiff_invFun := by
      have htoOld : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ toOld :=
        contMDiff_opens_mk (U := Oold) (f := toOld)
          ((contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) (U := U')).comp
            (contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) (U := Onew)))
      have hsym : ContMDiff (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ (fun q : Onew => C.symm (toOld q)) :=
        C.symm.contMDiff.comp htoOld
      exact (contMDiff_fst.comp hsym).prodMk <|
        contMDiff_opens_mk (U := Inew) (contMDiff_const.sub ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := ∞) (U := Iold)).comp (contMDiff_snd.comp hsym))) }

private lemma restrictCollarFlip_val {n : ℕ} {M U : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U]
    [IsManifold (𝓡 (n + 1)) ∞ U]
    {a b c d L : ℝ} {Oold : TopologicalSpace.Opens U} {U' : TopologicalSpace.Opens U}
    {Onew : TopologicalSpace.Opens U'}
    (C : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (M × (⟨Set.Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) Oold ∞)
    (h1 : ∀ r, r ∈ Set.Ioo c d → L - r ∈ Set.Ioo a b)
    (h2 : ∀ (x : M) (r : Set.Ioo c d), (C (x, ⟨L - r.1, h1 r.1 r.2⟩)).1 ∈ U')
    (h3 : ∀ (x : M) (r : Set.Ioo c d), (⟨(C (x, ⟨L - r.1, h1 r.1 r.2⟩)).1, h2 x r⟩ : U') ∈ Onew)
    (h4 : ∀ q : Onew, q.1.1 ∈ Oold)
    (h5 : ∀ q : Onew, L - (C.symm ⟨q.1.1, h4 q⟩).2.1 ∈ Set.Ioo c d)
    (x : M) (r : (⟨Set.Ioo c d, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :
    (restrictCollarFlip C h1 h2 h3 h4 h5 (x, r)).1.1 = (C (x, ⟨L - r.1, h1 r.1 r.2⟩)).1 := by
  rfl

/-- Symmetry of collared `θ`-bordism (`n + k + 2 ≤ N`, `[SOEquivariantStructure θ]`):
flips height `τ ↦ L - τ` and lifts the reflection via `planarRot (n+k) (n+k+1)` damped to `1`
on the collars. -/
def ThetaBordism.symm {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N} (hN2 : n + k + 2 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold n k N hN θ X} (B : ThetaBordism hN1 s t) :
    ThetaBordism hN1 t s := by
  let δ' := B.δ / 2
  have hδ'0 : 0 < δ' := by dsimp [δ']; linarith [B.δ_pos]
  have hδ'lt : 2 * δ' < B.L := by dsimp [δ']; linarith [B.δ_lt, B.δ_pos]
  let U' : TopologicalSpace.Opens B.U :=
    ⟨{z : B.U | -δ' < B.L - (B.E z) (Fin.last (n + k)) ∧ B.L - (B.E z) (Fin.last (n + k)) < B.L + δ'},
      (isOpen_lt continuous_const (continuous_const.sub
        ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp B.E_smooth.continuous))).inter
      (isOpen_lt (continuous_const.sub
        ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp B.E_smooth.continuous)) continuous_const)⟩
  let Q : EuclideanSpace ℝ (Fin (n + k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + k + 1)) :=
    { toFun := fun v => snocVec (n + k) (projVec (Nat.le_succ (n + k)) v, -v (Fin.last (n + k)))
      invFun := fun v => snocVec (n + k) (projVec (Nat.le_succ (n + k)) v, -v (Fin.last (n + k)))
      map_add' := fun _ _ => by ext i; refine Fin.lastCases (by simp; ring) (fun _ => by simp) i
      map_smul' := fun _ _ => by ext i; refine Fin.lastCases (by simp) (fun _ => by simp) i
      left_inv := fun _ => by ext i; refine Fin.lastCases (by simp) (fun _ => by simp; rfl) i
      right_inv := fun _ => by ext i; refine Fin.lastCases (by simp) (fun _ => by simp; rfl) i
      norm_map' := fun v => by
        change ‖snocVec (n + k) (projVec (Nat.le_succ (n + k)) v, -v (Fin.last (n + k)))‖ = ‖v‖
        have h1 : ‖snocVec (n + k) (projVec (Nat.le_succ (n + k)) v, -v (Fin.last (n + k)))‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [norm_sq_snocVec, neg_sq, ← norm_sq_snocVec]
          exact congrArg (‖·‖ ^ 2) ((snocVec (n + k)).apply_symm_apply v)
        nlinarith [norm_nonneg (snocVec (n + k) (projVec (Nat.le_succ (n + k)) v, -v (Fin.last (n + k)))), norm_nonneg v] }
  let c0 : EuclideanSpace ℝ (Fin (n + k + 1)) := snocVec (n + k) (0, B.L)
  let E' : U' → EuclideanSpace ℝ (Fin (n + k + 1)) := fun z => Q (B.E z.1) + c0
  have hE'_val : ∀ z : U', E' z =
      snocVec (n + k) (projVec (Nat.le_succ (n + k)) (B.E z.1), B.L - (B.E z.1) (Fin.last (n + k))) := fun z => by
    ext i; refine Fin.lastCases (by simp [E', Q, c0]; ring) (fun _ => by simp [E', Q, c0]) i
  have hE'_last : ∀ z : U', (E' z) (Fin.last (n + k)) = B.L - (B.E z.1) (Fin.last (n + k)) := fun z => by
    rw [hE'_val, snocVec_last]
  have hE'_smooth : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E' :=
    (Q.toContinuousLinearEquiv.contDiff.contMDiff.comp (B.E_smooth.comp contMDiff_subtype_val)).add contMDiff_const
  have hE'_inj : Injective E' := fun z₁ z₂ h => Subtype.ext (B.E_inj (Q.injective (add_right_cancel h)))
  have hE'_imm : ∀ z : U', Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E' z) := fun z => by
    have haff : HasFDerivAt (fun v => Q v + c0) Q.toContinuousLinearEquiv.toContinuousLinearMap (B.E z.1) := by
      simpa using (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).add_const c0
    have hcomp := (haff.hasMFDerivAt.comp z
      (((B.E_smooth z.1).comp z (contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) z)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    change mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E' z = _ at hcomp
    rw [hcomp, mfderiv_comp z ((B.E_smooth z.1).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) z).mdifferentiableAt (by simp))]
    exact Q.injective.comp ((B.E_imm z.1).comp (mfderiv_opens_subtype_val_bijective U' z).1)
  let i1 : Fin N := ⟨n + k, by omega⟩; let i2 : Fin N := ⟨n + k + 1, by omega⟩
  have hi12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have hAQ : ∀ v : EuclideanSpace ℝ (Fin (n + k + 1)),
      (planarRot i1 i2 hi12 Real.pi).1 *ᵥ padVec hN1 v = (padVec hN1 (Q v) : Fin N → ℝ) := fun v => by
    funext a; change (planarRotMat i1 i2 Real.pi *ᵥ padVec hN1 v) a = padVec hN1 (Q v) a
    rw [planarRotMat_mulVec i1 i2 hi12 Real.pi, Real.cos_pi, Real.sin_pi]
    by_cases ha1 : a = i1
    · subst ha1
      have hlast : (⟨i1.1, by dsimp [i1]; omega⟩ : Fin (n + k + 1)) = Fin.last (n + k) := Fin.ext rfl
      simp only [↓reduceIte, padVec_apply_lt hN1 _ (show i1.1 < n + k + 1 by dsimp [i1]; omega),
        padVec_apply_ge hN1 _ (show n + k + 1 ≤ i2.1 by dsimp [i2]; omega), hlast, Q]
      simp
    · by_cases ha2 : a = i2
      · subst ha2
        simp [ha1, padVec_apply_ge hN1 _ (show n + k + 1 ≤ i2.1 by dsimp [i2]; omega)]
      · simp only [ha1, ha2, ↓reduceIte]
        by_cases halt : a.1 < n + k
        · rw [padVec_apply_lt hN1 _ (by omega), padVec_apply_lt hN1 _ (by omega)]
          have hcast : (⟨a.1, by omega⟩ : Fin (n + k + 1)) = (⟨a.1, halt⟩ : Fin (n + k)).castSucc := Fin.ext rfl
          rw [hcast]; change v (⟨a.1, halt⟩ : Fin (n + k)).castSucc = (snocVec (n + k) (projVec _ v, -v (Fin.last (n + k)))) (⟨a.1, halt⟩ : Fin (n + k)).castSucc
          rw [snocVec_castSucc]; rfl
        · have hge : n + k + 1 ≤ a.1 := by
            by_contra hlt; push Not at hlt; exact ha1 (Fin.ext (by dsimp [i1]; omega))
          rw [padVec_apply_ge hN1 _ hge, padVec_apply_ge hN1 _ hge]
  let h : ℝ → ℝ := fun u =>
    min (max 0 (min 1 ((u - δ') / δ'))) (max 0 (min 1 (((B.L - δ') - u) / δ')))
  have hh_cont : Continuous h :=
    (continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const δ'))).min
      (continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const δ')))
  have hh_left : ∀ u, u ≤ δ' → h u = 0 := fun u hu => by
    have h2 : max (0 : ℝ) (min 1 ((u - δ') / δ')) = 0 :=
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hδ'0.le))
    simp [h, h2]
  have hh_right : ∀ u, B.L - δ' ≤ u → h u = 0 := fun u hu => by
    have h2 : max (0 : ℝ) (min 1 (((B.L - δ') - u) / δ')) = 0 :=
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hδ'0.le))
    simp [h, h2]
  have hh_mid : ∀ u, B.δ ≤ u → u ≤ B.L - B.δ → h u = 1 := fun u hu1 hu2 => by
    have h1 : 1 ≤ (u - δ') / δ' := (one_le_div hδ'0).mpr (by dsimp [δ']; linarith)
    have h2 : 1 ≤ ((B.L - δ') - u) / δ' := (one_le_div hδ'0).mpr (by dsimp [δ']; linarith)
    simp [h, min_eq_left h1, min_eq_left h2]
  have himm_sub : ∀ w : U', Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (B.E ∘ Subtype.val) w) := fun w => by
    rw [mfderiv_comp w ((B.E_smooth w.1).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) w).mdifferentiableAt (by simp))]
    exact (B.E_imm w.1).comp (mfderiv_opens_subtype_val_bijective U' w).1
  have hE'_gauss_pi : ∀ z : U',
      bordismNormalGaussMap n E' hE'_imm hN1 z =
        planarRot i1 i2 hi12 Real.pi • bordismNormalGaussMap n B.E B.E_imm hN1 z.1 := fun z => by
    refine (bordismNormalGaussMap_comp_isometry (B.E_smooth.comp contMDiff_subtype_val) himm_sub hN1
      Q c0 (planarRot i1 i2 hi12 Real.pi) hAQ hE'_imm z).trans (congrArg _ ?_)
    apply bordismNormalGaussMap_eq_of_normalSubspace_eq himm_sub B.E_imm hN1
    have htan : tangentSubspace (n + 1) (B.E ∘ Subtype.val) z = tangentSubspace (n + 1) B.E z.1 := by
      ext v; constructor
      · rintro ⟨w, rfl⟩
        rw [mfderiv_comp z ((B.E_smooth z.1).mdifferentiableAt (by simp))
          ((contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) z).mdifferentiableAt (by simp))]
        exact ⟨_, rfl⟩
      · rintro ⟨w, rfl⟩; obtain ⟨u, rfl⟩ := (mfderiv_opens_subtype_val_bijective U' z).2 w
        exact ⟨u, by rw [mfderiv_comp z ((B.E_smooth z.1).mdifferentiableAt (by simp))
          ((contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) z).mdifferentiableAt (by simp))]; rfl⟩
    unfold normalSubspace; rw [htan]
  have hfix_on_collar : ∀ z : B.U,
      ((B.E z) (Fin.last (n + k)) < B.δ ∨ B.L - B.δ < (B.E z) (Fin.last (n + k))) →
      ∀ α : ℝ, planarRot i1 i2 hi12 α • bordismNormalGaussMap n B.E B.E_imm hN1 z =
        bordismNormalGaussMap n B.E B.E_imm hN1 z := fun z hcol α => by
    rcases hcol with hL | hR
    · let p := B.leftCollar.symm ⟨z, hL⟩
      have hp : (B.leftCollar p).1 = z := congrArg Subtype.val (B.leftCollar.apply_symm_apply ⟨z, hL⟩)
      have hP : bordismNormalGaussMap n B.E B.E_imm hN1 z = normalGaussMap n s.e s.e_imm hN p.1 := by
        calc bordismNormalGaussMap n B.E B.E_imm hN1 z
            = bordismNormalGaussMap n B.E B.E_imm hN1 (B.leftCollar p).1 := by rw [hp]
          _ = θ.map (B.lift.lift (B.leftCollar p).1) := (B.lift.map_lift (B.leftCollar p).1).symm
          _ = θ.map (s.lift.lift p.1) := congrArg θ.map (B.leftCollar_lift p.1 p.2)
          _ = normalGaussMap n s.e s.e_imm hN p.1 := s.lift.map_lift p.1
      rw [hP]; exact planarRot_smul_eq_self_of_zero_rows hi12 α _
        (normalGaussMap_entry_eq_zero_of_ge s.e_imm hN p.1 (show n + k ≤ i1.1 by dsimp [i1]; omega))
        (normalGaussMap_entry_eq_zero_of_ge s.e_imm hN p.1 (show n + k ≤ i2.1 by dsimp [i2]; omega))
    · let p := B.rightCollar.symm ⟨z, hR⟩
      have hp : (B.rightCollar p).1 = z := congrArg Subtype.val (B.rightCollar.apply_symm_apply ⟨z, hR⟩)
      have hP : bordismNormalGaussMap n B.E B.E_imm hN1 z = normalGaussMap n t.e t.e_imm hN p.1 := by
        calc bordismNormalGaussMap n B.E B.E_imm hN1 z
            = bordismNormalGaussMap n B.E B.E_imm hN1 (B.rightCollar p).1 := by rw [hp]
          _ = θ.map (B.lift.lift (B.rightCollar p).1) := (B.lift.map_lift (B.rightCollar p).1).symm
          _ = θ.map (t.lift.lift p.1) := congrArg θ.map (B.rightCollar_lift p.1 p.2)
          _ = normalGaussMap n t.e t.e_imm hN p.1 := t.lift.map_lift p.1
      rw [hP]; exact planarRot_smul_eq_self_of_zero_rows hi12 α _
        (normalGaussMap_entry_eq_zero_of_ge t.e_imm hN p.1 (show n + k ≤ i1.1 by dsimp [i1]; omega))
        (normalGaussMap_entry_eq_zero_of_ge t.e_imm hN p.1 (show n + k ≤ i2.1 by dsimp [i2]; omega))
  let Lopen' : TopologicalSpace.Opens U' :=
    ⟨{z : U' | (E' z) (Fin.last (n + k)) < δ'},
      isOpen_lt ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE'_smooth.continuous) continuous_const⟩
  let Ropen' : TopologicalSpace.Opens U' :=
    ⟨{z : U' | B.L - δ' < (E' z) (Fin.last (n + k))},
      isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE'_smooth.continuous)⟩
  have hδ'def : δ' = B.δ / 2 := rfl
  let leftC' := restrictCollarFlip (c := -δ') (d := δ') (L := B.L) (U' := U') (Onew := Lopen') B.rightCollar
    (fun r hr => ⟨by linarith [hr.2, hδ'def, B.δ_pos], by linarith [hr.1, hδ'def, B.δ_pos]⟩)
    (fun y r => by
      have hr' : B.L - r.1 ∈ Set.Ioo (B.L - B.δ) (B.L + B.δ) :=
        ⟨by linarith [r.2.2, hδ'def, B.δ_pos], by linarith [r.2.1, hδ'def, B.δ_pos]⟩
      have hw : (B.E (B.rightCollar (y, ⟨B.L - r.1, hr'⟩)).1) (Fin.last (n + k)) = B.L - r.1 := by
        rw [B.rightCollar_E, snocVec_last]
      exact ⟨by linarith [r.2.1], by linarith [r.2.2]⟩)
    (fun y r => by
      change (E' ⟨_, _⟩) (Fin.last (n + k)) < δ'; rw [hE'_last]
      have hr' : B.L - r.1 ∈ Set.Ioo (B.L - B.δ) (B.L + B.δ) :=
        ⟨by linarith [r.2.2, hδ'def, B.δ_pos], by linarith [r.2.1, hδ'def, B.δ_pos]⟩
      have hw : (B.E (B.rightCollar (y, ⟨B.L - r.1, hr'⟩)).1) (Fin.last (n + k)) = B.L - r.1 := by
        rw [B.rightCollar_E, snocVec_last]
      linarith [r.2.2])
    (fun q => by
      have h1 : B.L - (B.E q.1.1) (Fin.last (n + k)) < δ' := by rw [← hE'_last q.1]; exact q.2
      change B.L - B.δ < (B.E q.1.1) (Fin.last (n + k)); linarith [h1, hδ'def, B.δ_pos])
    (fun q => by
      have hqR : B.L - B.δ < (B.E q.1.1) (Fin.last (n + k)) := by
        have h1 : B.L - (B.E q.1.1) (Fin.last (n + k)) < δ' := by rw [← hE'_last q.1]; exact q.2
        linarith [h1, hδ'def, B.δ_pos]
      have hp : (B.E q.1.1) (Fin.last (n + k)) = (B.rightCollar.symm ⟨q.1.1, hqR⟩).2.1 := by
        have h := congrArg (fun x : B.U => (B.E x) (Fin.last (n + k)))
          (congrArg Subtype.val (B.rightCollar.apply_symm_apply ⟨q.1.1, hqR⟩))
        rw [B.rightCollar_E, snocVec_last] at h; exact h.symm
      have h1 : -δ' < B.L - (B.E q.1.1) (Fin.last (n + k)) := q.1.2.1
      have h2 : B.L - (B.E q.1.1) (Fin.last (n + k)) < δ' := by rw [← hE'_last q.1]; exact q.2
      exact ⟨by linarith, by linarith⟩)
  let rightC' := restrictCollarFlip (c := B.L - δ') (d := B.L + δ') (L := B.L) (U' := U') (Onew := Ropen') B.leftCollar
    (fun r hr => ⟨by linarith [hr.2, hδ'def, B.δ_pos], by linarith [hr.1, hδ'def, B.δ_pos]⟩)
    (fun x r => by
      have hr' : B.L - r.1 ∈ Set.Ioo (-B.δ) B.δ :=
        ⟨by linarith [r.2.2, hδ'def, B.δ_pos], by linarith [r.2.1, hδ'def, B.δ_pos]⟩
      have hw : (B.E (B.leftCollar (x, ⟨B.L - r.1, hr'⟩)).1) (Fin.last (n + k)) = B.L - r.1 := by
        rw [B.leftCollar_E, snocVec_last]
      exact ⟨by linarith [r.2.1], by linarith [r.2.2]⟩)
    (fun x r => by
      change B.L - δ' < (E' ⟨_, _⟩) (Fin.last (n + k)); rw [hE'_last]
      have hr' : B.L - r.1 ∈ Set.Ioo (-B.δ) B.δ :=
        ⟨by linarith [r.2.2, hδ'def, B.δ_pos], by linarith [r.2.1, hδ'def, B.δ_pos]⟩
      have hw : (B.E (B.leftCollar (x, ⟨B.L - r.1, hr'⟩)).1) (Fin.last (n + k)) = B.L - r.1 := by
        rw [B.leftCollar_E, snocVec_last]
      linarith [r.2.1])
    (fun q => by
      have h1 : B.L - δ' < B.L - (B.E q.1.1) (Fin.last (n + k)) := by rw [← hE'_last q.1]; exact q.2
      change (B.E q.1.1) (Fin.last (n + k)) < B.δ; linarith [h1, hδ'def, B.δ_pos])
    (fun q => by
      have hqL : (B.E q.1.1) (Fin.last (n + k)) < B.δ := by
        have h1 : B.L - δ' < B.L - (B.E q.1.1) (Fin.last (n + k)) := by rw [← hE'_last q.1]; exact q.2
        linarith [h1, hδ'def, B.δ_pos]
      have hp : (B.E q.1.1) (Fin.last (n + k)) = (B.leftCollar.symm ⟨q.1.1, hqL⟩).2.1 := by
        have h := congrArg (fun x : B.U => (B.E x) (Fin.last (n + k)))
          (congrArg Subtype.val (B.leftCollar.apply_symm_apply ⟨q.1.1, hqL⟩))
        rw [B.leftCollar_E, snocVec_last] at h; exact h.symm
      have h1 : B.L - δ' < B.L - (B.E q.1.1) (Fin.last (n + k)) := by rw [← hE'_last q.1]; exact q.2
      have h2 : B.L - (B.E q.1.1) (Fin.last (n + k)) < B.L + δ' := q.1.2.2
      exact ⟨by linarith, by linarith⟩)
  let lift' : C(U', θ.B) :=
    ⟨fun z => SOEquivariantStructure.act
        (planarRot i1 i2 hi12 (Real.pi * h ((E' z) (Fin.last (n + k))))) (B.lift.lift z.1),
      SOEquivariantStructure.continuous_act.comp
        (((continuous_planarRot i1 i2 hi12).comp (continuous_const.mul
          (hh_cont.comp ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE'_smooth.continuous)))).prodMk
          (B.lift.lift.continuous.comp continuous_subtype_val))⟩
  have hLval : ∀ (y : t.M) (r : Set.Ioo (-δ') δ'),
      (leftC' (y, r)).1.1 = (B.rightCollar (y, ⟨B.L - r.1,
        by linarith [r.2.2, hδ'def, B.δ_pos], by linarith [r.2.1, hδ'def, B.δ_pos]⟩)).1 :=
    fun y r => restrictCollarFlip_val _ _ _ _ _ _ y r
  have hRval : ∀ (x : s.M) (r : Set.Ioo (B.L - δ') (B.L + δ')),
      (rightC' (x, r)).1.1 = (B.leftCollar (x, ⟨B.L - r.1,
        by linarith [r.2.2, hδ'def, B.δ_pos], by linarith [r.2.1, hδ'def, B.δ_pos]⟩)).1 :=
    fun x r => restrictCollarFlip_val _ _ _ _ _ _ x r
  exact
    { L := B.L, L_pos := B.L_pos, δ := δ', δ_pos := hδ'0, δ_lt := hδ'lt,
      U := U', E := E', E_smooth := hE'_smooth, E_inj := hE'_inj, E_imm := hE'_imm,
      tau_bounds := fun z => by rw [hE'_last]; exact z.2,
      slab_compact := by
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        have himg : Subtype.val '' {z : U' | 0 ≤ (E' z) (Fin.last (n + k)) ∧ (E' z) (Fin.last (n + k)) ≤ B.L} =
            {w : B.U | 0 ≤ (B.E w) (Fin.last (n + k)) ∧ (B.E w) (Fin.last (n + k)) ≤ B.L} := by
          ext w; constructor
          · rintro ⟨z, hz, rfl⟩
            change 0 ≤ (E' z) (Fin.last (n + k)) ∧ (E' z) (Fin.last (n + k)) ≤ B.L at hz
            rw [hE'_last] at hz; exact ⟨by linarith, by linarith⟩
          · intro hw
            exact ⟨⟨w, by linarith [hw.2, hδ'0], by linarith [hw.1, hδ'0]⟩,
              by change 0 ≤ (E' _) _ ∧ (E' _) _ ≤ B.L; rw [hE'_last]; exact ⟨by linarith [hw.2], by linarith [hw.1]⟩, rfl⟩
        exact himg ▸ B.slab_compact,
      leftCollar := leftC', rightCollar := rightC',
      leftCollar_E := fun y r => by
        rw [hE'_val, hLval y r, B.rightCollar_E, projVec_snocVec, snocVec_last]
        congr 1; exact Prod.ext rfl (by ring),
      rightCollar_E := fun x r => by
        rw [hE'_val, hRval x r, B.leftCollar_E, projVec_snocVec, snocVec_last]
        congr 1; exact Prod.ext rfl (by ring),
      F := B.F.comp ⟨Subtype.val, continuous_subtype_val⟩,
      leftCollar_F := fun y r => by change B.F (leftC' (y, r)).1.1 = t.f y; rw [hLval y r, B.rightCollar_F],
      rightCollar_F := fun x r => by change B.F (rightC' (x, r)).1.1 = s.f x; rw [hRval x r, B.leftCollar_F],
      lift := ⟨lift', fun z => by
        change θ.map (SOEquivariantStructure.act _ (B.lift.lift z.1)) = bordismNormalGaussMap n E' hE'_imm hN1 z
        rw [SOEquivariantStructure.map_act, B.lift.map_lift]
        change planarRot i1 i2 hi12 (Real.pi * h ((E' z) (Fin.last (n + k)))) •
            bordismNormalGaussMap n B.E B.E_imm hN1 z.1 = _
        rw [hE'_gauss_pi]
        by_cases h1 : (E' z) (Fin.last (n + k)) < B.δ
        · have hR : B.L - B.δ < (B.E z.1) (Fin.last (n + k)) := by rw [hE'_last] at h1; linarith
          rw [hfix_on_collar z.1 (Or.inr hR), hfix_on_collar z.1 (Or.inr hR)]
        · by_cases h2 : B.L - B.δ < (E' z) (Fin.last (n + k))
          · have hL : (B.E z.1) (Fin.last (n + k)) < B.δ := by rw [hE'_last] at h2; linarith
            rw [hfix_on_collar z.1 (Or.inl hL), hfix_on_collar z.1 (Or.inl hL)]
          · rw [hh_mid _ (not_lt.mp h1) (not_lt.mp h2), mul_one]⟩,
      leftCollar_lift := fun y r => by
        change SOEquivariantStructure.act (planarRot i1 i2 hi12 (Real.pi * h ((E' (leftC' (y, r)).1) (Fin.last (n + k)))))
          (B.lift.lift (leftC' (y, r)).1.1) = t.lift.lift y
        rw [hh_left _ (leftC' (y, r)).2.le, mul_zero, planarRot_zero, SOEquivariantStructure.one_act,
          hLval y r, B.rightCollar_lift],
      rightCollar_lift := fun x r => by
        change SOEquivariantStructure.act (planarRot i1 i2 hi12 (Real.pi * h ((E' (rightC' (x, r)).1) (Fin.last (n + k)))))
          (B.lift.lift (rightC' (x, r)).1.1) = s.lift.lift x
        rw [hh_right _ (rightC' (x, r)).2.le, mul_zero, planarRot_zero, SOEquivariantStructure.one_act,
          hRval x r, B.leftCollar_lift] }

end Symmetry

end SymmetryPhysics.Topology.GeometricBordism.Theta
