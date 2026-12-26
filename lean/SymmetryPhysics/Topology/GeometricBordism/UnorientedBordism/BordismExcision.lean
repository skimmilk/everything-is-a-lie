/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismExcisionSlice

/-!
# Excision for Smooth Unoriented Bordism `𝔑_n(X, A)`

Proves the Eilenberg–Steenrod excision axiom for smooth unoriented bordism in all dimensions:

- `bordism_excision_bijective`: whenever `closure U ⊆ interior A`, the pair inclusion
  `(X \ U, A \ U) ↪ (X, A)` induces a bijection `𝔑_n(X \ U, A \ U) →+ 𝔑_n(X, A)`.
- `bordismExcisionEquiv`: the resulting additive group isomorphism
  `UnorientedRelBordismGroup n (↥(Uᶜ)) (Subtype.val ⁻¹' A) ≃+ UnorientedRelBordismGroup n X A`.
- Non-vacuous sanity checks verifying nontriviality on `(PUnit, ∅)` with `U = ∅` and vanishing on
  `(X, Set.univ)`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

/-! ### 1. Unpacking a Positive-Dimensional Relative Null-Bordism -/

section ExcisionSucc

private lemma relBordantPos_empty_unpack {d : ℕ} {X : Type} [TopologicalSpace X] {A U : Set X}
    (s₁ : RelSingularManifoldPos d (↥(Uᶜ)) (Subtype.val ⁻¹' A))
    (hs : bordismExcisionMap (d + 1) X A U (UnorientedRelBordismGroup.mk s₁) = 0) :
    ∃ (N₁ V : Type) (_ : TopologicalSpace N₁) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁)
      (_ : IsManifold (𝓡 d) ∞ N₁) (_ : CompactSpace N₁) (_ : T2Space N₁)
      (_ : TopologicalSpace V) (_ : T2Space V) (_ : CompactSpace V)
      (_ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) V)
      (_ : IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ V)
      (gV : V → ↥A) (_ : Continuous gV)
      (c₁ : BoundaryCollar (𝓡 d) ∞ N₁ s₁.M) (cV : BoundaryCollar (𝓡 d) ∞ N₁ V)
      (h1r : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M)
      (hVr : Set.range cV.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary V)
      (hag : ∀ q : N₁, (s₁.f (c₁.bdy q)).1 = (gV (cV.bdy q)).1),
      gluedClosedClass c₁ cV h1r hVr (Subtype.val ∘ s₁.f) (Subtype.val ∘ gV)
        (continuous_subtype_val.comp s₁.hf) (continuous_subtype_val.comp ‹Continuous gV›) hag = 0 := by
  have hrel : RelBordantPos (s₁.map continuous_subtype_val (fun _ hx ↦ hx))
      (RelSingularManifoldPos.empty d X A) := Quotient.exact hs
  rcases hrel with ⟨V, _, _, _, _, _, gV, hgV, c₁, c₂, cV₀, h₁, h₂, hV, hag₁, _, hzero⟩
  have hE : IsEmpty (↥(((𝓡 d).prod (𝓡∂ 1)).boundary PEmpty)) := ⟨fun q ↦ q.1.elim⟩
  let N₁ := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M)
  let N₂ := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary PEmpty)
  have h1r : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M := by ext p; simp [h₁]
  have h2r : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary PEmpty := by ext e; exact e.elim
  let φN : Diffeomorph (𝓡 d) (𝓡 d) N₁ (N₁ ⊕ N₂) ∞ :=
    { toEquiv :=
        { toFun := Sum.inl, invFun := Sum.elim id isEmptyElim
          left_inv := fun _ ↦ rfl
          right_inv := fun | .inl _ => rfl | .inr e => isEmptyElim e }
      contMDiff_toFun := ContMDiff.inl
      contMDiff_invFun := contMDiff_id.sumElim (fun e ↦ isEmptyElim e) }
  let ΦM : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (s₁.M ⊕ PEmpty) s₁.M ∞ :=
    Diffeomorph.sumEmpty (I := (𝓡 d).prod (𝓡∂ 1)) (M := s₁.M) (M' := PEmpty) (n := ∞)
  let cV := cV₀.preComp φN
  have hVr : Set.range cV.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary V := (range_preComp_bdy cV₀ φN).trans hV
  refine ⟨N₁, V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    gV, hgV, c₁, cV, h1r, hVr, hag₁, ?_⟩
  have hrepar := gluedClosedClass_reparam_left φN ΦM (c₁.sum c₂) cV₀
    (range_sum_bdy_eq c₁ c₂ h1r h2r) hV c₁ cV h1r hVr
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (Sum.elim (Subtype.val ∘ s₁.f) PEmpty.elim) (Subtype.val ∘ s₁.f) (Subtype.val ∘ gV)
    ((continuous_subtype_val.comp s₁.hf).sumElim continuous_of_discreteTopology)
    (continuous_subtype_val.comp s₁.hf) (continuous_subtype_val.comp hgV)
    (fun | .inl q => hag₁ q | .inr e => isEmptyElim e) hag₁ (fun | .inl _ => rfl | .inr e => e.elim)
  exact hrepar.symm.trans hzero

/-! ### 2. Assembling the Excised Relative Null-Bordism in Degree `n = d + 1` -/

private lemma succ_split_regularLevel {d : ℕ} {X : Type} [TopologicalSpace X] {A U : Set X}
    {s₁ : RelSingularManifoldPos d (↥(Uᶜ)) (Subtype.val ⁻¹' A)}
    {N₁ V W S : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N₁]
    [IsManifold (𝓡 d) ∞ N₁] [CompactSpace N₁] [T2Space N₁]
    [TopologicalSpace V] [T2Space V] [CompactSpace V]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) V]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ V]
    [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ W]
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) S]
    [IsManifold (𝓡 (d + 1)) ∞ S] [CompactSpace S] [T2Space S]
    {gV : V → ↥A}
    {c₁ : BoundaryCollar (𝓡 d) ∞ N₁ s₁.M} {cV : BoundaryCollar (𝓡 d) ∞ N₁ V}
    {h1r : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M}
    {hVr : Set.range cV.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary V}
    {hag : ∀ q : N₁, (s₁.f (c₁.bdy q)).1 = (gV (cV.bdy q)).1}
    (cW : BoundaryCollar (𝓡 (d + 1)) ∞
      (EmptyBdyClosed d (fullGluingData c₁ cV h1r hVr).GluedManifold (boundary_fullGluingData c₁ cV h1r hVr)) W)
    (hcW_bdy : Set.range cW.bdy = ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary W)
    (F : W → X) (hF : Continuous F)
    (hF_bdy : ∀ z, F (cW.bdy z) = (fullGluingData c₁ cV h1r hVr).liftMap (Subtype.val ∘ s₁.f) (Subtype.val ∘ gV) hag z.val)
    {δ_s c₀ s₀ : ℝ} (hδ0 : 0 < δ_s) (hδ4 : δ_s < 1 / 4)
    (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) (hs₀ : s₀ ∈ Ioo ((1 : ℝ) / 32) (1 / 16))
    (hstep_s₀ : smoothStep (1 / 32) (1 / 16) s₀ = c₀)
    (hstep_uniq : ∀ s : ℝ, smoothStep (1 / 32) (1 / 16) s = c₀ ↔ s = s₀)
    {ρ : W → ℝ} {O₁ O₂ K₁ K₂ : Set W}
    (hK₁O₁ : K₁ ⊆ O₁) (hK₂O₂ : K₂ ⊆ O₂) (hρO₁ : ∀ w ∈ O₁, ρ w = 0) (hρO₂ : ∀ w ∈ O₂, ρ w = 1)
    (hK₁_eq : K₁ = (F ∘ collarRetract cW) ⁻¹' closure U)
    (hK₂_eq : K₂ = ((F ∘ collarRetract cW) ⁻¹' (interior A)ᶜ \
      (shrinkCollar cW (1 / 8) (by norm_num) (by norm_num)).target) ∪
      cW.val '' {p | p.1.1.val ∈ (fullGluingData c₁ cV h1r hVr).ι₁ '' Set.univ ∪
        (fullGluingData c₁ cV h1r hVr).ι₂ '' collarSlab cV δ_s ∧ p.1.2.1 0 ≤ 1 / 8})
    (hnotK₂_A : ∀ w ∉ K₂, (F ∘ collarRetract cW) w ∈ A)
    (ιS : S → W) (hιS_inj : Function.Injective ιS)
    (hS_G : ∀ p : S, collarStep cW (ιS p) * ρ (ιS p) = c₀)
    (hS_surj : ∀ w : W, w ∉ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary W →
      collarStep cW w * ρ w = c₀ → ∃ p : S, ιS p = w)
    (D_W : TwoSidedCollarData (d + 1) S W)
    (hPhi : D_W.P_hi = {w | c₀ ≤ collarStep cW w * ρ w})
    (hDψ : ∀ p : S, (D_W.ψ ⟨(p, mkHalfClamped 1), by
      change 0 < (mkHalfClamped 1).1 0 ∧ (mkHalfClamped 1).1 0 < 2; simp [mkHalfClamped_val_zero]⟩).1 = ιS p) :
    RelBordantPos s₁ (RelSingularManifoldPos.empty d (↥(Uᶜ)) (Subtype.val ⁻¹' A)) := by
  let D_Z := fullGluingData c₁ cV h1r hVr
  let F' : W → X := F ∘ collarRetract cW
  have hF' : Continuous F' := hF.comp (continuous_collarRetract cW)
  have hMext_O₂ : ∀ z (t : EuclideanHalfSpace 1) (ht : t.1 0 < 1),
      z.val ∈ D_Z.ι₁ '' Set.univ ∪ D_Z.ι₂ '' collarSlab cV δ_s → t.1 0 ≤ 1 / 8 → cW.val ⟨(z, t), ht⟩ ∈ O₂ :=
    fun z t ht hz hle ↦ hK₂O₂ (hK₂_eq ▸ Or.inr ⟨⟨(z, t), ht⟩, ⟨hz, hle⟩, rfl⟩)
  obtain ⟨D_S, Φ_M₁, hΦ_val, hΦ_bdy, hCutHi_notU₁⟩ := buildSliceTwoSided c₁ cV h1r hVr cW hδ0 hδ4 hs₀
    hstep_s₀ hstep_uniq hρO₂ hMext_O₂ ιS hιS_inj hS_G hS_surj D_W hDψ
  let W' := CutHi D_W
  have hW'_ge : ∀ w : W', c₀ ≤ collarStep cW w.val * ρ w.val := fun w ↦ by simpa [W', hPhi] using w.mem
  have hW'_notK₁ : ∀ w : W', w.val ∉ K₁ := fun w hK ↦ by
    have hρ0 := hρO₁ w.val (hK₁O₁ hK)
    linarith [hW'_ge w, hc₀.1, show collarStep cW w.val * ρ w.val = 0 by rw [hρ0, mul_zero]]
  have hW'_bdy : Set.range (CutHi.collar D_W).bdy = ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary W' := by
    rw [CutHi.boundary_eq D_W]; ext w; simp only [mem_union, mem_ofPred_eq]
    exact ⟨Or.inl, fun h ↦ h.elim id fun hb ↦ by
      rw [← hcW_bdy] at hb; rcases hb with ⟨z, hz⟩
      have hG0 : collarStep cW w.val * ρ w.val = 0 := by
        rw [← hz, collarStep_eq_zero_of_le cW (bdy_mem_collarSlab cW (by norm_num) z), zero_mul]
      linarith [hW'_ge w, hc₀.1]⟩
  have hS_notU : ∀ p : S, F' (ιS p) ∉ U := fun p hUm ↦ by
    have hGp := hS_G p; rw [hρO₁ _ (hK₁O₁ (hK₁_eq ▸ subset_closure hUm)), mul_zero] at hGp; linarith [hc₀.1]
  have hιS_cont : Continuous ιS := ((contMDiff_into_twoSidedSeam_iff D_W hDψ (h := id)).mp contMDiff_id).continuous
  -- Show `V' := CutHi D_S` maps into `A \ U`.
  let V' := CutHi D_S
  have hV'_A : ∀ p : V', F' (ιS p.val.val) ∈ A := fun p ↦ by
    by_cases hK : ιS p.val.val ∈ K₂
    · have hGp := hS_G p.val.val; rw [hρO₂ _ (hK₂O₂ hK), mul_one] at hGp
      have hslab : ιS p.val.val ∈ collarSlab cW (1 / 16) := by
        by_contra hnot; rw [collarStep_eq_one_of_notMem_slab cW hnot] at hGp; linarith [hc₀.2]
      have h18 : ιS p.val.val ∈ (shrinkCollar cW (1 / 8) (by norm_num) (by norm_num)).target :=
        ⟨hslab.1, lt_of_le_of_lt hslab.2 (by norm_num)⟩
      rw [hK₂_eq] at hK; rcases hK with ⟨_, hnot18⟩ | ⟨q, ⟨hqM, _⟩, hqEq⟩
      · exact False.elim (hnot18 h18)
      · have hsym : cW.symmVal ⟨ιS p.val.val, hslab.1⟩ = q.1 := by
          have := cW.symmVal_val q; convert this using 2; exact Subtype.ext hqEq.symm
        have hstep_q : smoothStep (1 / 32) (1 / 16) (q.1.2.1 0) = c₀ := by
          unfold collarStep at hGp; rw [dif_pos hslab.1, hsym] at hGp; exact hGp
        have hqs₀ : q.1.2.1 0 = s₀ := (hstep_uniq (q.1.2.1 0)).mp hstep_q
        have hnotU₁ : q.1.1.val ∉ D_Z.U₁ := by
          have := hCutHi_notU₁ p hslab.1 (by rw [hsym, hqs₀]; exact hs₀); rwa [hsym] at this
        have hι₂ : ∃ v : V, q.1.1.val = D_Z.ι₂ v := by
          rcases hqM with ⟨x, _, hx⟩ | ⟨v, _, hv⟩
          · have hx_bdy : x ∈ Set.range c₁.bdy := by
              by_contra hnb; exact hnotU₁ ⟨x, hnb, hx⟩
            rcases hx_bdy with ⟨n, rfl⟩
            exact ⟨cV.bdy n, hx.symm.trans (D_Z.ι₁_bdy_eq_ι₂_bdy n)⟩
          · exact ⟨v, hv.symm⟩
        rcases hι₂ with ⟨v, hv⟩
        change F (collarRetract cW (ιS p.val.val)) ∈ A
        rw [← hqEq, collarRetract_eq_bdy_of_le cW (by linarith [hqs₀, hs₀.2]), hF_bdy q.1.1]
        rw [hv]; exact (D_Z.liftMap_ι₂ (Subtype.val ∘ s₁.f) (Subtype.val ∘ gV) hag v).symm ▸ (gV v).2
    · exact hnotK₂_A _ hK
  have hV'_bdy : Set.range (CutHi.collar D_S).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary V' := by
    rw [CutHi.boundary_eq D_S]; ext p; simp only [mem_union, mem_ofPred_eq]
    rw [ClosedAsHalf.boundary_eq_empty]; simp
  let gV' : V' → ↥(Subtype.val ⁻¹' A : Set ↥(Uᶜ)) := fun p ↦ ⟨⟨F' (ιS p.val.val), hS_notU p.val.val⟩, hV'_A p⟩
  have hgV' : Continuous gV' :=
    (((hF'.comp (hιS_cont.comp (ClosedAsHalf.toHomeomorph.continuous.comp (CutHi.continuous_val D_S)))).subtype_mk _).subtype_mk _)
  have hΦ_f : ∀ p : CutLo D_S, (⟨F' (ιS p.val.val), hS_notU p.val.val⟩ : ↥(Uᶜ)) = s₁.f (Φ_M₁ p) := fun p ↦
    Subtype.ext <| by
      change F (collarRetract cW (ιS p.val.val)) = (s₁.f (Φ_M₁ p)).1
      rw [hΦ_val p, collarRetract_eq_bdy_of_le cW (by rw [mkHalfClamped_val_zero, max_eq_left (by linarith [hs₀.1])]; linarith [hs₀.2]),
        hF_bdy]
      exact D_Z.liftMap_ι₁ (Subtype.val ∘ s₁.f) (Subtype.val ∘ gV) hag (Φ_M₁ p)
  have hS_bdyEq : ∀ q : N₁, ((CutHi.collar D_S.flip).bdy q).val = ((CutHi.collar D_S).bdy q).val := fun q ↦ by
    rw [CutHi.collar_bdy_val D_S.flip q, CutHi.collar_bdy_val D_S q]
    change (D_S.ψ (seamFlipDiffeo (d := d) N₁ ⟨(q, mkHalfClamped 1), by
      change 0 < (mkHalfClamped 1).1 0 ∧ (mkHalfClamped 1).1 0 < 2; simp [mkHalfClamped_val_zero]⟩)).1 = _
    congr 2; apply Subtype.ext; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
    change (mkHalfClamped (2 - (mkHalfClamped 1).1 0)).1 0 = (mkHalfClamped 1).1 0; simp [mkHalfClamped_val_zero]; norm_num
  have hag' : ∀ q : N₁, s₁.f (c₁.bdy q) = (gV' ((CutHi.collar D_S).bdy q)).1 := fun q ↦ by
    rw [← hΦ_bdy q, ← hΦ_f ((CutHi.collar D_S.flip).bdy q)]
    exact Subtype.ext (congrArg (fun u : ClosedAsHalf d S ↦ F' (ιS u.val)) (hS_bdyEq q))
  -- Null-bordism of `s₁.M ∪_{N₁} V'` in `X \ U` via `W'`.
  have hglued_zero : gluedClosedClass c₁ (CutHi.collar D_S) h1r hV'_bdy s₁.f (Subtype.val ∘ gV')
      s₁.hf (continuous_subtype_val.comp hgV') hag' = 0 := by
    have hCutLo_bdy : Set.range (CutHi.collar D_S.flip).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary (CutLo D_S) := by
      rw [CutHi.boundary_eq D_S.flip]; ext p; simp only [mem_union, mem_ofPred_eq]
      rw [ClosedAsHalf.boundary_eq_empty]; simp
    have hrepar := gluedClosedClass_reparam_left (Diffeomorph.refl (𝓡 d) N₁ ∞) Φ_M₁
      (CutHi.collar D_S.flip) (CutHi.collar D_S) hCutLo_bdy hV'_bdy c₁ (CutHi.collar D_S) h1r hV'_bdy
      hΦ_bdy (fun _ ↦ rfl)
      (fun p : CutLo D_S ↦ (⟨F' (ιS p.val.val), hS_notU p.val.val⟩ : ↥(Uᶜ))) s₁.f (Subtype.val ∘ gV')
      ((hF'.comp (hιS_cont.comp (ClosedAsHalf.toHomeomorph.continuous.comp (CutHi.continuous_val D_S.flip)))).subtype_mk _)
      s₁.hf (continuous_subtype_val.comp hgV')
      (fun q ↦ Subtype.ext (congrArg (fun u : ClosedAsHalf d S ↦ F' (ιS u.val)) (hS_bdyEq q)))
      hag' hΦ_f
    rw [← hrepar]
    let Ψ : Diffeomorph (𝓡 (d + 1)) (𝓡 (d + 1))
        (EmptyBdyClosed d (fullGluingData (CutHi.collar D_S.flip) (CutHi.collar D_S) hCutLo_bdy hV'_bdy).GluedManifold
          (boundary_fullGluingData _ _ hCutLo_bdy hV'_bdy)) S ∞ :=
      (EmptyBdyClosed.ofDiffeomorph (twoSidedCutDiffeo D_S)).trans (ClosedAsHalf.equivSelf (d := d) (M := S))
    have hΨ_eq : gluedClosedClass (CutHi.collar D_S.flip) (CutHi.collar D_S) hCutLo_bdy hV'_bdy
        (fun p : CutLo D_S ↦ (⟨F' (ιS p.val.val), hS_notU p.val.val⟩ : ↥(Uᶜ))) (Subtype.val ∘ gV')
        ((hF'.comp (hιS_cont.comp (ClosedAsHalf.toHomeomorph.continuous.comp (CutHi.continuous_val D_S.flip)))).subtype_mk _)
        (continuous_subtype_val.comp hgV')
        (fun q ↦ Subtype.ext (congrArg (fun u : ClosedAsHalf d S ↦ F' (ιS u.val)) (hS_bdyEq q))) =
      UnorientedBordismGroupK.mk ⟨S, fun p ↦ ⟨F' (ιS p), hS_notU p⟩, (hF'.comp hιS_cont).subtype_mk _⟩ :=
      Quotient.sound ⟨SmoothBordism.ofDiffeomorph Ψ fun ⟨z⟩ ↦ Quotient.inductionOn' z fun
        | .inl _ => rfl | .inr _ => rfl⟩
    rw [hΨ_eq]
    refine Quotient.sound ⟨{
      W := W', F := fun w ↦ ⟨F' w.val, fun hUm ↦ hW'_notK₁ w (hK₁_eq ▸ subset_closure hUm)⟩
      hF := (hF'.comp (CutHi.continuous_val D_W)).subtype_mk _
      leftCollar := CutHi.collar D_W, rightCollar := BoundaryCollar.empty (I := 𝓡 (d + 1)) (k := ∞)
      disjoint_collars := Set.disjoint_right.mpr fun w hw ↦
        ((BoundaryCollar.empty (I := 𝓡 (d + 1)) (k := ∞) (M := PEmpty.{1}) (W := W')).symmVal ⟨w, hw⟩).1.elim
      boundary_eq := by
        rw [← hW'_bdy]; ext w; simp only [mem_union, mem_range]
        exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨e, _⟩ ↦ e.elim⟩
      left_compat := fun p ↦ Subtype.ext <| by
        change F' ((CutHi.collar D_W).bdy p).val = F' (ιS p)
        rw [CutHi.collar_bdy_val D_W p, hDψ p]
      right_compat := fun e ↦ e.elim }⟩
  -- Wrap into `RelBordantPos s₁ empty` via `Diffeomorph.sumEmpty`.
  let φE := Diffeomorph.sumEmpty (I := 𝓡 d) (M := N₁) (M' := PEmpty) (n := ∞)
  let ΦE := Diffeomorph.sumEmpty (I := (𝓡 d).prod (𝓡∂ 1)) (M := s₁.M) (M' := PEmpty) (n := ∞)
  let cV'_E := (CutHi.collar D_S).preComp φE
  have hV'_Ebdy : Set.range cV'_E.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary V' :=
    (range_preComp_bdy (CutHi.collar D_S) φE).trans hV'_bdy
  have hEr : Set.range (BoundaryCollar.empty (I := 𝓡 d) (k := ∞) (M := PEmpty) (W := PEmpty)).bdy =
      ((𝓡 d).prod (𝓡∂ 1)).boundary PEmpty := by ext e; exact e.elim
  refine relBordantPos_mk (N₁ := N₁) (N₂ := PEmpty) (V := V') gV' hgV'
    c₁ (BoundaryCollar.empty (I := 𝓡 d) (k := ∞)) cV'_E h1r hEr hV'_Ebdy hag' (fun e ↦ e.elim) ?_
  have hrepar := gluedClosedClass_reparam_left φE.symm ΦE (c₁.sum BoundaryCollar.empty) cV'_E
    (range_sum_bdy_eq c₁ BoundaryCollar.empty h1r hEr) hV'_Ebdy c₁ (CutHi.collar D_S) h1r hV'_bdy
    (fun _ ↦ rfl) (fun q ↦ by change (CutHi.collar D_S).bdy (φE (φE.symm q)) = _; rw [φE.apply_symm_apply])
    (Sum.elim s₁.f PEmpty.elim) s₁.f (Subtype.val ∘ gV')
    (s₁.hf.sumElim continuous_of_discreteTopology) s₁.hf (continuous_subtype_val.comp hgV')
    (fun | .inl q => hag' q | .inr e => e.elim) hag' (fun | .inl _ => rfl | .inr e => e.elim)
  exact hrepar.trans hglued_zero

/-! ### 3. Positive-Dimensional Excision Surjectivity and Injectivity -/

lemma bordismExcision_succ_surjective (d : ℕ) {X : Type} [TopologicalSpace X] {A U : Set X}
    (hU : closure U ⊆ interior A) : Function.Surjective (bordismExcisionMap (d + 1) X A U) := by
  intro y; refine Quotient.inductionOn' y fun s ↦ ?_
  obtain ⟨s', hrel, hav⟩ := exists_relBordantPos_avoiding_closed s isClosed_closure hU
  let s_exc : RelSingularManifoldPos d (↥(Uᶜ)) (Subtype.val ⁻¹' A) :=
    ⟨s'.M, fun x ↦ ⟨s'.f x, fun hUm ↦ hav x (subset_closure hUm)⟩, s'.hf.subtype_mk _, s'.mapsTo_bdy⟩
  refine ⟨UnorientedRelBordismGroup.mk s_exc, Quotient.sound ?_⟩
  exact relBordantPos_trans (relBordantPos_of_diffeo (Diffeomorph.refl _ _ _) (fun _ ↦ rfl)) hrel

lemma bordismExcision_succ_injective (d : ℕ) {X : Type} [TopologicalSpace X] {A U : Set X}
    (hU : closure U ⊆ interior A) : Function.Injective (bordismExcisionMap (d + 1) X A U) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  refine Quotient.inductionOn' x (fun s hs ↦ ?_) hx
  have hC'_sub : (Subtype.val ⁻¹' closure U : Set ↥(Uᶜ)) ⊆ interior (Subtype.val ⁻¹' A) :=
    subset_trans (preimage_mono hU)
      (interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage continuous_subtype_val))
  obtain ⟨s₁, hrel₁, hs₁_av⟩ :=
    exists_relBordantPos_avoiding_closed s (isClosed_closure.preimage continuous_subtype_val) hC'_sub
  have hs₁_eq : (UnorientedRelBordismGroup.mk s : UnorientedRelBordismGroup (d + 1) (↥(Uᶜ)) (Subtype.val ⁻¹' A)) =
      UnorientedRelBordismGroup.mk s₁ := (Quotient.sound hrel₁).symm
  change UnorientedRelBordismGroup.mk s = 0
  change (bordismExcisionMap (d + 1) X A U) (UnorientedRelBordismGroup.mk s) = 0 at hs
  rw [hs₁_eq] at hs ⊢
  obtain ⟨N₁, V, _, _, _, _, _, _, _, _, _, _, gV, hgV, c₁, cV, h1r, hVr, hag, hzero⟩ :=
    relBordantPos_empty_unpack s₁ hs
  obtain ⟨B⟩ := Quotient.exact hzero
  let D_Z := fullGluingData c₁ cV h1r hVr
  let Z := EmptyBdyClosed d D_Z.GluedManifold (boundary_fullGluingData c₁ cV h1r hVr)
  let cW : BoundaryCollar (𝓡 (d + 1)) ∞ Z B.W := B.leftCollar
  have hcW_bdy : Set.range cW.bdy = ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary B.W := by
    rw [B.boundary_eq]; ext w; simp only [mem_union, mem_range]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨e, _⟩ ↦ e.elim⟩
  have hdisj_bdyV : Disjoint (Set.range cV.bdy) ((Subtype.val ∘ gV) ⁻¹' closure U) :=
    Set.disjoint_left.mpr fun _ ⟨q, hq⟩ hcl ↦ by
      have h1 : (s₁.f (c₁.bdy q)).1 ∈ closure U := by rw [hag q, hq]; exact hcl
      exact hs₁_av (c₁.bdy q) h1
  obtain ⟨δ_V, hδV0, hδV2, hdisj_δV⟩ := exists_shrinkCollar_disjoint_closed cV
    (isClosed_closure.preimage (continuous_subtype_val.comp hgV)) hdisj_bdyV (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  let δ_s : ℝ := δ_V / 4
  have hδ0 : 0 < δ_s := div_pos hδV0 (by norm_num)
  have hδ4 : δ_s < 1 / 4 := by dsimp only [δ_s]; linarith
  have hMext_av : ∀ z : Z, z.val ∈ D_Z.ι₁ '' Set.univ ∪ D_Z.ι₂ '' collarSlab cV δ_s →
      D_Z.liftMap (Subtype.val ∘ s₁.f) (Subtype.val ∘ gV) hag z.val ∉ closure U := by
    rintro z (⟨x, _, hx⟩ | ⟨v, ⟨hvT, hvle⟩, hv⟩)
    · rw [← hx]; exact (D_Z.liftMap_ι₁ (Subtype.val ∘ s₁.f) (Subtype.val ∘ gV) hag x).symm ▸ hs₁_av x
    · rw [← hv]
      exact (D_Z.liftMap_ι₂ (Subtype.val ∘ s₁.f) (Subtype.val ∘ gV) hag v).symm ▸
        Set.disjoint_left.mp hdisj_δV ⟨hvT, lt_of_le_of_lt hvle (by dsimp only [δ_s]; linarith)⟩
  let F' : B.W → X := B.F ∘ collarRetract cW
  have hF' : Continuous F' := B.hF.comp (continuous_collarRetract cW)
  let c18 := shrinkCollar cW (1 / 8) (by norm_num) (by norm_num)
  let M₁_ext : Set Z := {z : Z | z.val ∈ D_Z.ι₁ '' Set.univ ∪ D_Z.ι₂ '' collarSlab cV δ_s}
  have hM₁_ext_cp : IsCompact M₁_ext := by
    have h1 : IsCompact (D_Z.ι₁ '' (Set.univ : Set s₁.M) ∪ D_Z.ι₂ '' collarSlab cV δ_s) :=
      (isCompact_univ.image D_Z.continuous_ι₁).union
        ((isClosed_collarSlab cV hδ0.le (by linarith)).isCompact.image D_Z.continuous_ι₂)
    exact EmptyBdyClosed.toHomeomorph.isClosedEmbedding.isCompact_preimage h1
  let embSlab : ↥M₁_ext × Icc (0 : ℝ) (1 / 8) → B.W := fun p ↦
    cW.val ⟨(p.1.1, mkHalfClamped p.2.1), by
      change (mkHalfClamped p.2.1).1 0 < 1; rw [mkHalfClamped_val_zero, max_eq_left p.2.2.1]; linarith [p.2.2.2]⟩
  have hembSlab_cont : Continuous embSlab :=
    (continuous_subtype_val.comp cW.toDiffeomorph.continuous).comp
      (((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_mkHalfClamped.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  have hslab_eq : cW.val '' {p : collarOpen Z | p.1.1 ∈ M₁_ext ∧ p.1.2.1 0 ≤ 1 / 8} = Set.range embSlab := by
    ext w; constructor
    · rintro ⟨p, ⟨hpM, hple⟩, rfl⟩
      refine ⟨(⟨p.1.1, hpM⟩, ⟨p.1.2.1 0, p.1.2.2, hple⟩), ?_⟩
      change cW.val _ = cW.val p; congr 1; exact Subtype.ext (Prod.ext rfl (mkHalfClamped_of_nonneg p.1.2))
    · rintro ⟨⟨⟨z, hz⟩, ⟨t, ht0, ht8⟩⟩, rfl⟩
      exact ⟨_, ⟨hz, by rw [mkHalfClamped_val_zero, max_eq_left ht0]; exact ht8⟩, rfl⟩
  let K₁ : Set B.W := F' ⁻¹' closure U
  let K₂ : Set B.W := (F' ⁻¹' (interior A)ᶜ \ c18.target) ∪
    cW.val '' {p : collarOpen Z | p.1.1 ∈ M₁_ext ∧ p.1.2.1 0 ≤ 1 / 8}
  have hK₁ : IsClosed K₁ := isClosed_closure.preimage hF'
  have hK₂ : IsClosed K₂ := by
    have _ : CompactSpace ↥M₁_ext := isCompact_iff_compactSpace.mp hM₁_ext_cp
    change IsClosed ((F' ⁻¹' (interior A)ᶜ \ c18.target) ∪ _)
    rw [hslab_eq]
    exact ((isOpen_interior.isClosed_compl.preimage hF').sdiff c18.isOpen_target).union
      (isCompact_range hembSlab_cont).isClosed
  have hFb : ∀ z : Z, B.F (cW.bdy z) = D_Z.liftMap (Subtype.val ∘ s₁.f) (Subtype.val ∘ gV) hag z.val :=
    fun z ↦ B.left_compat z
  have hdisjK : Disjoint K₁ K₂ := Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
    rcases hw₂ with ⟨hnotI, _⟩ | ⟨p, ⟨hpM, hple⟩, rfl⟩
    · exact hnotI (hU hw₁)
    · have hFw : F' (cW.val p) = D_Z.liftMap (Subtype.val ∘ s₁.f) (Subtype.val ∘ gV) hag p.1.1.val := by
        change B.F (collarRetract cW (cW.val p)) = _
        rw [collarRetract_eq_bdy_of_le cW (by linarith), hFb p.1.1]
      exact hMext_av p.1.1 hpM (hFw ▸ hw₁)
  have hnotK₂_A : ∀ w ∉ K₂, F' w ∈ A := fun w hw ↦ by
    by_cases h18 : w ∈ c18.target
    · rcases h18 with ⟨ht, hlt⟩
      set q := cW.symmVal ⟨w, ht⟩
      have hwEq : w = cW.val ⟨q, cW.symmVal_mem_collar ⟨w, ht⟩⟩ := (cW.val_symmVal ⟨w, ht⟩).symm
      have hnotM : q.1 ∉ M₁_ext := fun hM ↦ hw (Or.inr ⟨⟨q, cW.symmVal_mem_collar ⟨w, ht⟩⟩, ⟨hM, hlt.le⟩, hwEq.symm⟩)
      have hι₂ : ∃ v : V, q.1.val = D_Z.ι₂ v := by
        rcases Quotient.exists_rep q.1.val with ⟨x | v, hq⟩
        · exact False.elim (hnotM (Or.inl ⟨x, mem_univ _, hq⟩))
        · exact ⟨v, hq.symm⟩
      rcases hι₂ with ⟨v, hv⟩
      change B.F (collarRetract cW w) ∈ A
      rw [hwEq, collarRetract_eq_bdy_of_le cW (by linarith), hFb q.1, hv]
      exact (D_Z.liftMap_ι₂ (Subtype.val ∘ s₁.f) (Subtype.val ∘ gV) hag v).symm ▸ (gV v).2
    · by_contra hnotA; exact hw (Or.inl ⟨fun hI ↦ hnotA (interior_subset hI), h18⟩)
  obtain ⟨ρ, _, O₁, O₂, _, _, hK₁O₁, hK₂O₂, hρO₁, hρO₂⟩ :=
    exists_smooth_zero_one_on_bdy_manifold (d := d + 1) hK₁ hK₂ hdisjK
  let G : B.W → ℝ := fun w ↦ collarStep cW w * ρ w
  have hG : ContMDiff ((𝓡 (d + 1)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ G := (contMDiff_collarStep cW).mul ρ.contMDiff
  obtain ⟨c₀, hc₀, hreg⟩ := exists_regular_level_value hG (by norm_num : (0 : ℝ) < 1)
  obtain ⟨s₀, hs₀, hstep_s₀, hstep_uniq⟩ := exists_unique_smoothStep_eq hc₀
  have hbdyG : ∀ w ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary B.W, G w ≠ c₀ := fun w hw ↦ by
    rw [← hcW_bdy] at hw; rcases hw with ⟨z, rfl⟩
    change collarStep cW (cW.bdy z) * ρ (cW.bdy z) ≠ c₀
    rw [collarStep_eq_zero_of_le cW (bdy_mem_collarSlab cW (by norm_num) z), zero_mul]; exact hc₀.1.ne
  let S := Transversality.ManifoldRegularLevelSet (toEuclid1 (d + 1) G) (levelTarget c₀)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) S :=
    Transversality.chartedSpaceManifoldRegularLevelSet (Nat.succ_le_succ (Nat.zero_le (d + 1))) (contMDiff_toEuclid1 hG) hreg
  have _ : IsManifold (𝓡 (d + 1)) ∞ S :=
    Transversality.isManifold_manifoldRegularLevelSet (Nat.succ_le_succ (Nat.zero_le (d + 1))) (contMDiff_toEuclid1 hG) hreg
  have _ : CompactSpace S := compactSpace_regularLevel hG.continuous hbdyG
  obtain ⟨D_W, _, hPhi, hDψ⟩ := exists_twoSidedCollar_of_regularLevel hG hbdyG hreg
  exact Quotient.sound (succ_split_regularLevel (hag := hag) cW hcW_bdy B.F B.hF hFb hδ0 hδ4 hc₀ hs₀ hstep_s₀ hstep_uniq
    hK₁O₁ hK₂O₂ hρO₁ hρO₂ rfl rfl hnotK₂_A
    (fun p : S ↦ p.1.val.1)
    (fun _ _ h ↦ Subtype.ext (EmptyBdyClosed.ext (Subtype.ext h)))
    (fun p ↦ congrFun (congrArg WithLp.ofLp p.2) 0)
    (fun w hw hGw ↦ ⟨⟨⟨⟨w, hw⟩⟩, by ext i; rw [Subsingleton.elim i 0]; exact hGw⟩, rfl⟩)
    D_W hPhi hDψ)

end ExcisionSucc

end RelBordismAux

/-! ### 4. Main Excision Theorem and Sanity Checks -/

/-- **Excision Theorem for Smooth Unoriented Bordism:**
Whenever `closure U ⊆ interior A`, the inclusion of pairs `(X \ U, A \ U) ↪ (X, A)` induces a
bijection `𝔑_n(X \ U, A \ U) →+ 𝔑_n(X, A)` for every dimension `n : ℕ`. -/
theorem bordism_excision_bijective (n : ℕ) {X : Type} [TopologicalSpace X] {A U : Set X}
    (hU : closure U ⊆ interior A) : Function.Bijective (bordismExcisionMap n X A U) := by
  cases n with
  | zero => exact bordismExcision_zero_bijective hU
  | succ d => exact ⟨RelBordismAux.bordismExcision_succ_injective d hU,
      RelBordismAux.bordismExcision_succ_surjective d hU⟩

/-- The excision additive group isomorphism `𝔑_n(X \ U, A \ U) ≃+ 𝔑_n(X, A)` whenever
`closure U ⊆ interior A`. -/
def bordismExcisionEquiv (n : ℕ) {X : Type} [TopologicalSpace X] {A U : Set X}
    (hU : closure U ⊆ interior A) :
    UnorientedRelBordismGroup n (↥(Uᶜ)) (Subtype.val ⁻¹' A) ≃+ UnorientedRelBordismGroup n X A :=
  AddEquiv.ofBijective (bordismExcisionMap n X A U) (bordism_excision_bijective n hU)

/-- Non-vacuous sanity check: excision on `(PUnit, ∅)` with `U = ∅` gives an isomorphism between
nontrivial groups of exponent `2`. -/
theorem bordismExcisionEquiv_punit_empty_nontrivial :
    Nontrivial (UnorientedRelBordismGroup 0 (↥((∅ : Set PUnit)ᶜ)) (Subtype.val ⁻¹' (∅ : Set PUnit))) := by
  have _ := nontrivial_relBordism_zero_punit_empty
  exact (bordismExcisionEquiv 0 (X := PUnit) (A := ∅) (U := ∅) (by simp)).symm.injective.nontrivial

/-- Sanity check: excision on `(X, Set.univ)` with any `U ⊆ X` yields a subsingleton group. -/
theorem bordismExcisionEquiv_univ_subsingleton (n : ℕ) {X : Type} [TopologicalSpace X] (U : Set X) :
    Subsingleton (UnorientedRelBordismGroup n (↥(Uᶜ)) (Subtype.val ⁻¹' (Set.univ : Set X))) :=
  have _ := subsingleton_relBordism_univ n X
  (bordismExcisionEquiv n (A := Set.univ) (U := U) (by simp)).injective.subsingleton

end SymmetryPhysics.Topology.GeometricBordism
