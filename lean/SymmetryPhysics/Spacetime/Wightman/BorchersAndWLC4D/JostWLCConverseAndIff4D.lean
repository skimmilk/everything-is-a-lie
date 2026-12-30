/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.JostWLCForward4D

/-!
# Jost's Converse (`CPT ⟹ WLC`), Uniqueness of `Θ`, and Full `WLC ⟺ CPT` Biconditional

Proves Jost's converse unconditionally for any `StandardWightmanField4D ρ H` (zero locality
hypothesis) and packages the complete 4D Jost biconditional `WeakLocalCommutativity4D ⟺ CPT`:

1. **CPT Operator Predicates & Uniqueness (`IsCPTIsometryOn4D`, `IsCPTOperatorOn4D`,
   `cptOp_unique_4d`):**
   Any two conjugate-linear isometries `Θ₁, Θ₂ : H →ₗᵢ⋆[ℂ] H` fixing `F.Ω` and transforming fields
   and adjoints by the CPT rule on Borchers words coincide everywhere on `H`.
2. **Jost's Converse (`cpt_implies_wlc_4d`, `cpt_on_domain_implies_wlc_4d`):**
   Any antiunitary isometry `Θ : H →ₗᵢ⋆[ℂ] H` satisfying `Θ F.Ω = F.Ω` and the CPT field
   transformation rule on `evalPureStarWord` (a fortiori on all of `F.domain`) implies global
   distributional CPT symmetry, forward-tube CPT symmetry via `tubeLaplace_cutoff_indep`, global
   extended-tube CPT symmetry via `extendedTube_eqOn_of_forwardTube`, and hence
   `WeakLocalCommutativity4D F` at every real Jost point for every `m`, `b`, and `α`.
3. **Full 4D Jost Biconditional (`jost_wlc_iff_cpt_4d`):**
   Establishes the exact equivalence between `WeakLocalCommutativity4D F`, existence (and
   uniqueness) of a surjective antiunitary CPT operator `Θ : H ≃ₗᵢ⋆[ℂ] H` satisfying
   `IsCPTOperatorOn4D F Θ`, and existence of a conjugate-linear isometry `Θ : H →ₗᵢ⋆[ℂ] H`
   satisfying `IsCPTIsometryOn4D F Θ`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

section JostConverse
variable {d : ℕ} {ρ : SpinorRep d} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Section 1: Antiunitarity of Conjugate-Linear Isometries & CPT Operator Predicates -/

omit [CompleteSpace H] in
/-- Any conjugate-linear isometry `Θ : H →ₗᵢ⋆[ℂ] H` reverses complex inner products:
`⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ`. -/
theorem antiunitary_inner_of_linearIsometry (Θ : H →ₗᵢ⋆[ℂ] H) (ψ χ : H) :
    ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ := by
  have hre (u v : H) : (⟪Θ u, Θ v⟫_ℂ).re = (⟪u, v⟫_ℂ).re := by
    have h1 := norm_add_sq (𝕜 := ℂ) (Θ u) (Θ v)
    have h2 := norm_add_sq (𝕜 := ℂ) u v
    have hadd : ‖Θ u + Θ v‖ = ‖u + v‖ := by rw [← map_add, Θ.norm_map]
    rw [hadd, Θ.norm_map, Θ.norm_map] at h1
    simp only [RCLike.re_to_complex] at h1 h2
    linarith
  have him : (⟪Θ ψ, Θ χ⟫_ℂ).im = -(⟪ψ, χ⟫_ℂ).im := by
    have h1 := hre ψ (I • χ)
    rw [map_smulₛₗ, Complex.conj_I, inner_smul_right, inner_smul_right] at h1
    simp [Complex.mul_re] at h1
    linarith
  apply Complex.ext
  · rw [hre ψ χ, ← inner_conj_symm, Complex.conj_re]
  · rw [him, ← inner_conj_symm, Complex.conj_im, neg_neg]

/-- Weakest operator-level CPT condition: a conjugate-linear isometry `Θ : H →ₗᵢ⋆[ℂ] H` fixing
`F.Ω` and obeying the exact mixed field/adjoint CPT transformation rule on Borchers word vectors.
(Surjectivity, Poincaré CPT covariance, and `Θ² = (-1)^(ρ.parity * F)` are all automatic
consequences via `jost_wlc_iff_cpt_4d`.) -/
def IsCPTIsometryOn4D (F : StandardWightmanField4D ρ H) (Θ : H →ₗᵢ⋆[ℂ] H) : Prop :=
  Θ F.Ω = F.Ω ∧
  ∀ (b : Bool) (α : Fin d) (f : TestFn4D) (w : BorchersWord d),
    ∃ hmem : Θ (evalPureStarWord F.toPureWightmanField4D w : H) ∈ F.domain,
      Θ (pureFieldOrAdj F.toPureWightmanField4D b α f
          (evalPureStarWord F.toPureWightmanField4D w) : H) =
        ∑ β : Fin d, cptSpinorMatrix ρ b α β •
          (pureFieldOrAdj F.toPureWightmanField4D (!b) β (cptTestFn f)
            ⟨Θ (evalPureStarWord F.toPureWightmanField4D w : H), hmem⟩ : H)

/-- Full operator-level CPT condition for a surjective antiunitary `Θ : H ≃ₗᵢ⋆[ℂ] H`:
vacuum invariance, Poincaré CPT covariance, and exact mixed field/adjoint CPT transformation
on Borchers word vectors. -/
def IsCPTOperatorOn4D (F : StandardWightmanField4D ρ H) (Θ : H ≃ₗᵢ⋆[ℂ] H) : Prop :=
  Θ F.Ω = F.Ω ∧
  (∀ (g : PoincareCover) (ψ : H), Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
  ∀ (b : Bool) (α : Fin d) (f : TestFn4D) (w : BorchersWord d),
    ∃ hmem : Θ (evalPureStarWord F.toPureWightmanField4D w : H) ∈ F.domain,
      Θ (pureFieldOrAdj F.toPureWightmanField4D b α f
          (evalPureStarWord F.toPureWightmanField4D w) : H) =
        ∑ β : Fin d, cptSpinorMatrix ρ b α β •
          (pureFieldOrAdj F.toPureWightmanField4D (!b) β (cptTestFn f)
            ⟨Θ (evalPureStarWord F.toPureWightmanField4D w : H), hmem⟩ : H)

lemma isCPTIsometryOn4D_of_isCPTOperatorOn4D {F : StandardWightmanField4D ρ H}
    {Θ : H ≃ₗᵢ⋆[ℂ] H} (hΘ : IsCPTOperatorOn4D F Θ) :
    IsCPTIsometryOn4D F Θ.toLinearIsometry :=
  ⟨hΘ.1, hΘ.2.2⟩

/-- Domain-level CPT field transformation implies `IsCPTIsometryOn4D`. -/
lemma isCPTIsometryOn4D_of_domain {F : StandardWightmanField4D ρ H} (Θ : H →ₗᵢ⋆[ℂ] H)
    (hΩ : Θ F.Ω = F.Ω) (hdom : ∀ u : F.domain, Θ (u : H) ∈ F.domain)
    (hfield : ∀ (b : Bool) (α : Fin d) (f : TestFn4D) (u : F.domain),
      Θ (pureFieldOrAdj F.toPureWightmanField4D b α f u : H) =
        ∑ β : Fin d, cptSpinorMatrix ρ b α β •
          (pureFieldOrAdj F.toPureWightmanField4D (!b) β (cptTestFn f)
            ⟨Θ (u : H), hdom u⟩ : H)) :
    IsCPTIsometryOn4D F Θ :=
  ⟨hΩ, fun b α f _ => ⟨hdom _, hfield b α f _⟩⟩

/-- Any conjugate-linear isometry obeying `IsCPTIsometryOn4D F Θ` maps every Borchers word vector
`evalPureStarWord F w` to `pureCptWordEval F w`. -/
lemma isCPTIsometryOn4D_evalPureStarWord {F : StandardWightmanField4D ρ H}
    {Θ : H →ₗᵢ⋆[ℂ] H} (hΘ : IsCPTIsometryOn4D F Θ) (w : BorchersWord d) :
    Θ (evalPureStarWord F.toPureWightmanField4D w : H) =
      (pureCptWordEval F.toPureWightmanField4D w : H) := by
  induction w with
  | nil => exact hΘ.1
  | cons p w' ih =>
    rcases p with ⟨b, α, f⟩
    obtain ⟨hmem, heq⟩ := hΘ.2 b α f w'
    have hdom : (⟨Θ (evalPureStarWord F.toPureWightmanField4D w' : H), hmem⟩ : F.domain) =
        pureCptWordEval F.toPureWightmanField4D w' := Subtype.ext ih
    simpa only [evalPureStarWord, pureCptWordEval, hdom, Submodule.coe_sum,
      Submodule.coe_smul_of_tower] using heq

/-- **Uniqueness of the Antiunitary CPT Operator:** Any two conjugate-linear isometries obeying
`IsCPTIsometryOn4D F` coincide everywhere on `H`. -/
theorem cptOp_unique_4d {F : StandardWightmanField4D ρ H}
    {Θ₁ Θ₂ : H →ₗᵢ⋆[ℂ] H} (h₁ : IsCPTIsometryOn4D F Θ₁) (h₂ : IsCPTIsometryOn4D F Θ₂) :
    ∀ ψ : H, Θ₁ ψ = Θ₂ ψ := by
  have hde : DenseRange (pureBorchersSubmodule F.toPureWightmanField4D).subtypeL := by
    simpa [DenseRange, Submodule.coe_subtypeL, Subtype.range_coe] using dense_pureBorchersSubmodule F
  intro ψ
  refine hde.induction_on ψ (isClosed_eq Θ₁.continuous Θ₂.continuous) fun u => ?_
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp
    (v := fun w : BorchersWord d => (evalPureStarWord F.toPureWightmanField4D w : H))).mp u.2
  change Θ₁ u.1 = Θ₂ u.1
  rw [← hc, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun w _ => ?_
  dsimp only
  rw [map_smulₛₗ, map_smulₛₗ, isCPTIsometryOn4D_evalPureStarWord h₁ w,
    isCPTIsometryOn4D_evalPureStarWord h₂ w]

/-! ### Section 2: Jost's Converse (`CPT ⟹ WLC` Without Any Locality Hypothesis) -/

private def negTestFnConv (f : TestFn4D) : TestFn4D :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f

private lemma evalPureStarWord_vac_cpt_of_cpt (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) {Θ : H →ₗᵢ⋆[ℂ] H} (hΘ : IsCPTIsometryOn4D F Θ)
    {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d) (f : Fin (m + 1) → TestFn4D) :
    ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, f k)) : H)⟫_ℂ =
      cptPhaseScalar ρ ^ (m + 1) *
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), slotHoloRep ρ (b (Fin.rev k)) (-1, 1) (α (Fin.rev k)) (β k)) *
            ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D
              (List.ofFn fun k => (b (Fin.rev k), β k, negTestFnConv (f (Fin.rev k)))) : H)⟫_ℂ := by
  let w : BorchersWord d := List.ofFn fun k : Fin (m + 1) => (b k, α k, f k)
  have hanti : ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D w : H)⟫_ℂ =
      ⟪(pureCptWordEval F.toPureWightmanField4D w : H), F.Ω⟫_ℂ := by
    rw [← isCPTIsometryOn4D_evalPureStarWord hΘ w]
    conv_rhs => rw [← hΘ.1]
    exact (antiunitary_inner_of_linearIsometry Θ _ _).symm
  rw [hanti, pureCptWordEval_ofFn_wlc F.toPureWightmanField4D b α f, sum_inner]
  let eRev : (Fin (m + 1) → Fin d) ≃ (Fin (m + 1) → Fin d) :=
    { toFun := fun β k => β (Fin.rev k)
      invFun := fun β k => β (Fin.rev k)
      left_inv := fun β => funext fun k => by simp
      right_inv := fun β => funext fun k => by simp }
  rw [Finset.mul_sum]
  refine (Equiv.sum_comp eRev fun β : Fin (m + 1) → Fin d =>
    ⟪(∏ i : Fin (m + 1), cptSpinorMatrix ρ (b i) (α i) (β i)) •
      (evalPureStarWord F.toPureWightmanField4D
        (List.ofFn fun i : Fin (m + 1) => (!(b i), β i, cptTestFn (f i))) : H), F.Ω⟫_ℂ).symm.trans ?_
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [inner_smul_left]
  have hvac : ⟪(evalPureStarWord F.toPureWightmanField4D
        (List.ofFn fun k : Fin (m + 1) => (!(b k), eRev β k, cptTestFn (f k))) : H), F.Ω⟫_ℂ =
      ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D
        (List.ofFn fun k : Fin (m + 1) => (b (Fin.rev k), β k, negTestFnConv (f (Fin.rev k)))) : H)⟫_ℂ := by
    have h1 := inner_evalPureStarWord_eq_vac_wlc F.toPureWightmanField4D
      (List.ofFn fun k : Fin (m + 1) => (!(b k), eRev β k, cptTestFn (f k))) []
    rw [List.append_nil] at h1
    change ⟪(evalPureStarWord F.toPureWightmanField4D _ : H),
      (evalPureStarWord F.toPureWightmanField4D [] : H)⟫_ℂ = _
    rw [h1]; congr 3
    refine List.ext_getElem (by simp [wlcAdjWord]) fun i h1' h2' => ?_
    simp only [wlcAdjWord, List.getElem_map, List.getElem_reverse, List.length_ofFn,
      List.getElem_ofFn, Bool.not_not, eRev, Equiv.coe_fn_mk]
    have hfin : (⟨m + 1 - 1 - i, by omega⟩ : Fin (m + 1)) = Fin.rev ⟨i, by simpa using h2'⟩ := by
      ext; simp [Fin.rev]
    rw [hfin, Fin.rev_rev]
    congr 2; ext x; simp [conjTestFn_apply, cptTestFn_apply, negTestFnConv]
  have hcoeff : (starRingEnd ℂ) (∏ k : Fin (m + 1), cptSpinorMatrix ρ (b k) (α k) (eRev β k)) =
      cptPhaseScalar ρ ^ (m + 1) *
        ∏ k : Fin (m + 1), slotHoloRep ρ (b (Fin.rev k)) (-1, 1) (α (Fin.rev k)) (β k) := by
    rw [map_prod]
    simp_rw [show ∀ k : Fin (m + 1), (starRingEnd ℂ) (cptSpinorMatrix ρ (b k) (α k) (eRev β k)) =
        cptPhaseScalar ρ * slotHoloRep ρ (b k) (-1, 1) (α k) (eRev β k) from
      fun k => cptSpinorMatrix_star_eq hρ (b k) (α k) (eRev β k)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    simpa [eRev, Fin.rev_rev] using
      (Equiv.prod_comp Fin.revPerm fun k : Fin (m + 1) =>
        slotHoloRep ρ (b k) (-1, 1) (α k) (β (Fin.rev k))).symm
  rw [hvac, hcoeff, mul_assoc]

private lemma wightmanDist_cpt_of_cpt (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) {Θ : H →ₗᵢ⋆[ℂ] H} (hΘ : IsCPTIsometryOn4D F Θ)
    {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d) (Φ : SchwartzConfig (m + 1)) :
    wightmanDist F b α Φ =
      cptPhaseScalar ρ ^ (m + 1) *
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), slotHoloRep ρ (b (Fin.rev k)) (-1, 1) (α (Fin.rev k)) (β k)) *
            wightmanDist F (fun k => b (Fin.rev k)) β (cptRevSchwartz (m + 1) Φ) := by
  let T₁ : SchwartzConfig (m + 1) →L[ℂ] ℂ := wightmanDist F b α
  let T₂ : SchwartzConfig (m + 1) →L[ℂ] ℂ :=
    cptPhaseScalar ρ ^ (m + 1) •
      ∑ β : Fin (m + 1) → Fin d,
        (∏ k : Fin (m + 1), slotHoloRep ρ (b (Fin.rev k)) (-1, 1) (α (Fin.rev k)) (β k)) •
          (wightmanDist F (fun k => b (Fin.rev k)) β).comp (cptRevSchwartz (m + 1)).toContinuousLinearMap
  have heq : T₁ = T₂ := temperedDist_ext_prodSchwartz fun f => by
    simp only [T₁, T₂, _root_.smul_apply, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul]
    have hprod : cptRevSchwartz (m + 1) (prodSchwartz f) =
        prodSchwartz (fun k => negTestFnConv (f (Fin.rev k))) := by
      ext x; rw [cptRevSchwartz_apply]
      change (∏ k : Fin (m + 1), f k (-x (Fin.rev k))) = ∏ k : Fin (m + 1), f (Fin.rev k) (-x k)
      simpa [Fin.rev_rev] using
        (Equiv.prod_comp Fin.revPerm fun k : Fin (m + 1) => f k (-x (Fin.rev k))).symm
    rw [hprod, wightmanDist_prodSchwartz]
    simpa only [wightmanDist_prodSchwartz] using evalPureStarWord_vac_cpt_of_cpt F hρ hΘ b α f
  simpa [T₁, T₂] using congr_arg (fun T : SchwartzConfig (m + 1) →L[ℂ] ℂ => T Φ) heq

private lemma wightmanDiffDist_cpt_of_cpt (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) {Θ : H →ₗᵢ⋆[ℂ] H} (hΘ : IsCPTIsometryOn4D F Θ)
    {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d) (G : SchwartzConfig m) :
    wightmanDiffDist F b α G =
      cptPhaseScalar ρ ^ (m + 1) *
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), slotHoloRep ρ (b (Fin.rev k)) (-1, 1) (α (Fin.rev k)) (β k)) *
            wightmanDiffDist F (fun k => b (Fin.rev k)) β (revSchwartz m G) := by
  have hmarg : diffMarginal m (diffLift m unitGauss4D G) = G := by
    ext ξ; rw [diffMarginal_eq_integral]
    have hfn (u : Momentum) : diffLift m unitGauss4D G ((diffCoordEquiv m).symm (u, ξ)) =
        unitGauss4D u * G ξ := by
      rw [diffLift_apply]
      have hfst : ((diffCoordEquiv m).symm (u, ξ)) 0 = u :=
        congr_arg Prod.fst ((diffCoordEquiv m).apply_symm_apply (u, ξ))
      have hsnd : (fun j : Fin m => ((diffCoordEquiv m).symm (u, ξ)) j.succ -
          ((diffCoordEquiv m).symm (u, ξ)) j.castSucc) = ξ :=
        congr_arg Prod.snd ((diffCoordEquiv m).apply_symm_apply (u, ξ))
      rw [hfst, hsnd]
    simp_rw [hfn, MeasureTheory.integral_mul_const, integral_unitGauss4D, one_mul]
  have h := wightmanDist_cpt_of_cpt F hρ hΘ b α (diffLift m unitGauss4D G)
  simp_rw [wightmanDiffDist_marginal, diffMarginal_cptRevSchwartz, hmarg] at h
  exact h

private lemma nPointMinkFourierPosCLE_symm_revSchwartz {m : ℕ} (ψ : SchwartzConfig m) :
    revSchwartz m ((nPointMinkFourierPosCLE m).symm ψ) =
      (nPointMinkFourierPosCLE m).symm (revSchwartz m ψ) := by
  apply (nPointMinkFourierPosCLE m).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext p
  rw [nPointMinkFourierPosCLE_apply, nPointMinkFourierPos_revSchwartz, ← nPointMinkFourierPosCLE_apply,
    ContinuousLinearEquiv.apply_symm_apply, revSchwartz_apply]

/-- **Jost's Converse (`CPT ⟹ WLC`):**
For EVERY `F : StandardWightmanField4D ρ H` with `IsHolomorphicSpinorRep ρ` (NO locality
hypothesis at all!), if `F` admits a conjugate-linear isometry `Θ : H →ₗᵢ⋆[ℂ] H` satisfying
`IsCPTIsometryOn4D F Θ`, then `F` unconditionally satisfies `WeakLocalCommutativity4D F` at every
real Jost point for every `m`, every mixed field/adjoint word `b`, and every spinor index `α`. -/
theorem cpt_implies_wlc_4d (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    {Θ : H →ₗᵢ⋆[ℂ] H} (hΘ : IsCPTIsometryOn4D F Θ) :
    WeakLocalCommutativity4D F := by
  intro m b α ξ hξ
  let b_rev : Fin (m + 1) → Bool := fun k => b (Fin.rev k)
  let α_rev : Fin (m + 1) → Fin d := fun k => α (Fin.rev k)
  obtain ⟨hdh1, hft1, _, _⟩ := wightmanExt_bhw_package F hρ b
  obtain ⟨hdh2, hft2, _, hpt2⟩ := wightmanExt_bhw_package F hρ b_rev
  by_cases hcase : Even ρ.parity ∨ Even (m + 1)
  · have hft_eq : ∀ z ∈ Spacetime.WightmanTube.ForwardTube m,
        wightmanExt F b α z =
          cptPhaseScalar ρ ^ (m + 1) *
            ∑ β : Fin (m + 1) → Fin d,
              (∏ k : Fin (m + 1), slotHoloRep ρ (b_rev k) (-1, 1) (α_rev k) (β k)) *
                wightmanExt F b_rev β (revConfig z) := by
      intro z hz
      have hz_rev : revConfig z ∈ Spacetime.WightmanTube.ForwardTube m := fun k => hz (Fin.rev k)
      rw [hft1 α z hz, tubeLaplace, temperedLaplace, dif_pos hz,
        wightmanDiffDist_cpt_of_cpt F hρ hΘ b α]
      congr 1; refine Finset.sum_congr rfl fun β _ => ?_; congr 1
      rw [nPointMinkFourierPosCLE_symm_revSchwartz, hft2 β _ hz_rev]
      let U : Set (Fin m → Momentum) := (revRealConfig (m := m)) ⁻¹' coneOpenNbhd m 1
      have hU_open : IsOpen U := (isOpen_coneOpenNbhd m 1).preimage (revRealConfigCLE m).continuous
      have hU_sub : ClosedForwardConeConfig m ⊆ U := fun p hp k =>
        closedForwardCone_subset_coneOpenNbhd1 zero_lt_one (hp (Fin.rev k))
      have hψ_eq : ∀ p ∈ U, revSchwartz m (laplaceSchwartz m z hz) p =
          Complex.exp (phaseCLM (revConfig z) p) := fun p hp => by
        rw [revSchwartz_apply, laplaceSchwartz_apply, coneCutoff,
          coneCutoffScale_eq_one_of_mem_nbhd hp, one_mul]
        congr 1; rw [phaseCLM_apply, phaseCLM_apply]; congr 1
        simpa [revRealConfig, revConfig] using
          (Equiv.sum_comp Fin.revPerm fun k : Fin m =>
            minkowskiBilinC (ofRealVec (p k)) (z (Fin.rev k)))
      exact tubeLaplace_cutoff_indep (wightmanDiffDist_fourierSupport F b_rev β) hz_rev
        (revSchwartz m (laplaceSchwartz m z hz)) hU_open hU_sub hψ_eq
    have hdiff_rhs : DifferentiableOn ℂ (fun w : Fin m → (Fin 4 → ℂ) =>
        cptPhaseScalar ρ ^ (m + 1) *
          ∑ β : Fin (m + 1) → Fin d,
            (∏ k : Fin (m + 1), slotHoloRep ρ (b_rev k) (-1, 1) (α_rev k) (β k)) *
              wightmanExt F b_rev β (revConfig w)) (Spacetime.WightmanTube.ExtendedTube m) :=
      (DifferentiableOn.fun_sum fun β _ =>
        ((hdh2 β).comp (differentiable_revConfig m).differentiableOn fun _ hw =>
          revConfig_mem_extendedTube hw).const_mul _).const_mul _
    have hext := extendedTube_eqOn_of_forwardTube (hdh1 α) hdiff_rhs hft_eq
      (ofRealConfig ξ) ((mem_extendedTube_iff_isJostPoint ξ).mpr hξ)
    rw [hext, cptPhaseScalar_pow_eq_jostSign_of_even_or_even ρ hcase, Nat.add_sub_cancel,
      ofRealConfig_neg, hpt2 (ofRealConfig (revRealConfig ξ)) (revRealConfig_mem_extendedTube hξ) α_rev]
    rfl
  · rw [not_or, Nat.not_even_iff_odd, Nat.not_even_iff_odd] at hcase
    have hzero_ext (b' : Fin (m + 1) → Bool) (α' : Fin (m + 1) → Fin d)
        {z : Fin m → (Fin 4 → ℂ)} (hz : z ∈ Spacetime.WightmanTube.ExtendedTube m) :
        wightmanExt F b' α' z = 0 := by
      obtain ⟨hdh', hft', _, _⟩ := wightmanExt_bhw_package F hρ b'
      exact extendedTube_eqOn_of_forwardTube (hdh' α') (differentiableOn_const 0)
        (fun w hw => by
          rw [hft' α' w hw, tubeLaplace, temperedLaplace, dif_pos hw]
          exact wightmanDiffDist_eq_zero_of_odd_parity_odd_len F hcase.1 hcase.2 b' α' _) z hz
    rw [hzero_ext b α ((mem_extendedTube_iff_isJostPoint ξ).mpr hξ),
      hzero_ext b_rev α_rev (by rw [ofRealConfig_neg]; exact extendedTube_neg_invariant (revRealConfig_mem_extendedTube hξ)),
      mul_zero]

/-- Domain-level Jost Converse: any antiunitary `Θ : H →ₗᵢ⋆[ℂ] H` fixing `F.Ω`, preserving
`F.domain`, and obeying the CPT field rule on `F.domain` implies `WeakLocalCommutativity4D F`. -/
theorem cpt_on_domain_implies_wlc_4d (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) (Θ : H →ₗᵢ⋆[ℂ] H)
    (hΩ : Θ F.Ω = F.Ω) (hdom : ∀ u : F.domain, Θ (u : H) ∈ F.domain)
    (hfield : ∀ (b : Bool) (α : Fin d) (f : TestFn4D) (u : F.domain),
      Θ (pureFieldOrAdj F.toPureWightmanField4D b α f u : H) =
        ∑ β : Fin d, cptSpinorMatrix ρ b α β •
          (pureFieldOrAdj F.toPureWightmanField4D (!b) β (cptTestFn f)
            ⟨Θ (u : H), hdom u⟩ : H)) :
    WeakLocalCommutativity4D F :=
  cpt_implies_wlc_4d F hρ (isCPTIsometryOn4D_of_domain Θ hΩ hdom hfield)

/-! ### Section 3: Local Real Jost Neighborhood Sufficiency & Full 4D Jost Biconditional -/

/-- **Weak Local Commutativity near a Single Real Jost Point (All Mixed Words of Fields and Adjoints):**
For each `m : ℕ`, every mixed field/adjoint word `b : Fin (m + 1) → Bool`, and every spinor
multi-index `α : Fin (m + 1) → Fin d`, there exists a nonempty real open neighborhood `U` of
real Jost points (`∀ ξ ∈ U, IsJostPoint m ξ`) on which `wightmanExt F b α` obeys the Jost
reversal identity. -/
def WeakLocalCommutativityNearJost4D (F : StandardWightmanField4D ρ H) : Prop :=
  ∀ {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d),
    ∃ U : Set (Fin m → Momentum), IsOpen U ∧ U.Nonempty ∧
      (∀ ξ ∈ U, IsJostPoint m ξ) ∧
      ∀ ξ ∈ U,
        wightmanExt F b α (ofRealConfig ξ) =
          ((-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))) *
            wightmanExt F (fun k => b (Fin.rev k)) (fun k => α (Fin.rev k))
              (ofRealConfig (-revRealConfig ξ))

/-- Weak Local Commutativity on a nonempty real open neighborhood of ONE real Jost point (for
every `m` and every mixed field/adjoint word `(b, α)`) implies global `WeakLocalCommutativity4D F`
at EVERY real Jost point, by holomorphic continuation on the connected `ExtendedTube m`. -/
theorem weakLocalCommutativity_of_nearJost (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) (hnear : WeakLocalCommutativityNearJost4D F) :
    WeakLocalCommutativity4D F := by
  intro m b α ξ hξ
  obtain ⟨U, hU_open, hU_ne, hU_jost, hU_eq⟩ := hnear b α
  let b_rev : Fin (m + 1) → Bool := fun k => b (Fin.rev k)
  let σ : ℂ := (-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))
  obtain ⟨hdh1, _, _, _⟩ := wightmanExt_bhw_package F hρ b
  obtain ⟨hdh2, _, _, hpt2⟩ := wightmanExt_bhw_package F hρ b_rev
  let G : (Fin m → (Fin 4 → ℂ)) → ℂ := fun w =>
    wightmanExt F b α w -
      σ * ∑ β : Fin (m + 1) → Fin d,
        (∏ k : Fin (m + 1), slotHoloRep ρ (b_rev k) (-1, 1) (α (Fin.rev k)) (β k)) *
          wightmanExt F b_rev β (revConfig w)
  have hG_diff : DifferentiableOn ℂ G (Spacetime.WightmanTube.ExtendedTube m) :=
    (hdh1 α).sub ((DifferentiableOn.fun_sum fun β _ =>
      ((hdh2 β).comp (differentiable_revConfig m).differentiableOn fun _ hw =>
        revConfig_mem_extendedTube hw).const_mul _).const_mul σ)
  have hG0 := eqOn_zero_of_differentiableOn_real_open (isOpen_extendedTube m)
    (isConnected_extendedTube m).isPreconnected hG_diff hU_open hU_ne
    (fun _ ⟨η, hη, hx⟩ => hx ▸ (mem_extendedTube_iff_isJostPoint η).mpr (hU_jost η hη))
    (fun η hη => by
      dsimp only [G]
      rw [hU_eq η hη, ofRealConfig_neg,
        hpt2 (ofRealConfig (revRealConfig η)) (revRealConfig_mem_extendedTube (hU_jost η hη))
          (fun k => α (Fin.rev k))]
      exact sub_self _)
  have hξ_zero := hG0 (ofRealConfig ξ) ((mem_extendedTube_iff_isJostPoint ξ).mpr hξ)
  have heq := sub_eq_zero.mp hξ_zero
  rw [ofRealConfig_neg,
    hpt2 (ofRealConfig (revRealConfig ξ)) (revRealConfig_mem_extendedTube hξ)
      (fun k => α (Fin.rev k))]
  exact heq

/-- **Full 4D Jost `WLC ⟺ CPT` Biconditional Theorem:**
For EVERY `F : StandardWightmanField4D ρ H` transforming in an arbitrary holomorphic spinor
representation `ρ` (with NO locality hypothesis), the following four statements are equivalent:
1. `WeakLocalCommutativity4D F` (pointwise Jost reversal on all real Jost points for all mixed
   words of fields and adjoints);
2. `WeakLocalCommutativityNearJost4D F` (Jost reversal on a real open neighborhood of ONE real
   Jost point for each `m` and every mixed word of fields and adjoints);
3. Existence of a unique antiunitary equivalence `Θ : H ≃ₗᵢ⋆[ℂ] H` satisfying `IsCPTOperatorOn4D F Θ`
   (`Θ F.Ω = F.Ω`, `Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)`, exact mixed field/adjoint CPT
   transformation on Borchers words, and automatically `Θ² = 1` for bosons / `Θ² = (-1)^F` for
   fermions);
4. Existence of a conjugate-linear isometry `Θ : H →ₗᵢ⋆[ℂ] H` satisfying `IsCPTIsometryOn4D F Θ`. -/
theorem jost_wlc_iff_cpt_4d (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ) :
    (WeakLocalCommutativity4D F ↔ ∃ Θ : H ≃ₗᵢ⋆[ℂ] H, IsCPTOperatorOn4D F Θ) ∧
    (WeakLocalCommutativity4D F ↔ ∃! Θ : H ≃ₗᵢ⋆[ℂ] H, IsCPTOperatorOn4D F Θ) ∧
    (WeakLocalCommutativity4D F ↔ ∃ Θ : H →ₗᵢ⋆[ℂ] H, IsCPTIsometryOn4D F Θ) ∧
    (WeakLocalCommutativityNearJost4D F ↔ WeakLocalCommutativity4D F) := by
  have h1 : WeakLocalCommutativity4D F ↔ ∃ Θ : H ≃ₗᵢ⋆[ℂ] H, IsCPTOperatorOn4D F Θ :=
    ⟨fun hwlc =>
      have h := wlc_implies_cpt_4d F hρ hwlc
      ⟨cptOpOfWLC F hρ hwlc, h.2.1, h.2.2.1, h.2.2.2.1⟩,
     fun ⟨Θ, hΘ⟩ => cpt_implies_wlc_4d F hρ (isCPTIsometryOn4D_of_isCPTOperatorOn4D hΘ)⟩
  have h2 : WeakLocalCommutativity4D F ↔ ∃! Θ : H ≃ₗᵢ⋆[ℂ] H, IsCPTOperatorOn4D F Θ :=
    ⟨fun hwlc =>
      have h := wlc_implies_cpt_4d F hρ hwlc
      ⟨cptOpOfWLC F hρ hwlc, ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩, fun Θ' hΘ' =>
        LinearIsometryEquiv.ext fun ψ =>
          cptOp_unique_4d (isCPTIsometryOn4D_of_isCPTOperatorOn4D hΘ')
            (isCPTIsometryOn4D_of_isCPTOperatorOn4D ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩) ψ⟩,
     fun ⟨Θ, hΘ, _⟩ => h1.mpr ⟨Θ, hΘ⟩⟩
  have h3 : WeakLocalCommutativity4D F ↔ ∃ Θ : H →ₗᵢ⋆[ℂ] H, IsCPTIsometryOn4D F Θ :=
    ⟨fun hwlc => let ⟨Θ, hΘ⟩ := h1.mp hwlc; ⟨Θ.toLinearIsometry, isCPTIsometryOn4D_of_isCPTOperatorOn4D hΘ⟩,
     fun ⟨Θ, hΘ⟩ => cpt_implies_wlc_4d F hρ hΘ⟩
  have h4 : WeakLocalCommutativityNearJost4D F ↔ WeakLocalCommutativity4D F :=
    ⟨weakLocalCommutativity_of_nearJost F hρ, fun hwlc {m} b α =>
      let ξ₀ : Fin m → Momentum := fun _ => ![0, 1, 0, 0]
      have hξ₀ : IsJostPoint m ξ₀ := fun c hc_nn ⟨k, hk⟩ => by
        have hsum : (∑ j : Fin m, c j • ξ₀ j) = ![0, ∑ j : Fin m, c j, 0, 0] := by
          ext μ; fin_cases μ <;> simp [ξ₀, Finset.sum_apply]
        rw [hsum]; simp only [minkowskiQuad, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, sq]
        have hpos : 0 < ∑ j : Fin m, c j :=
          lt_of_lt_of_le hk (Finset.single_le_sum (fun j _ => hc_nn j) (Finset.mem_univ k))
        nlinarith
      ⟨{ ξ : Fin m → Momentum | ofRealConfig ξ ∈ Spacetime.WightmanTube.ExtendedTube m },
        isOpen_realPoints_extendedTube m,
        ⟨ξ₀, (mem_extendedTube_iff_isJostPoint ξ₀).mpr hξ₀⟩,
        fun ξ hξ => (mem_extendedTube_iff_isJostPoint ξ).mp hξ,
        fun ξ hξ => hwlc b α ξ ((mem_extendedTube_iff_isJostPoint ξ).mp hξ)⟩⟩
  exact ⟨h1, h2, h3, h4⟩

end JostConverse
end
end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
