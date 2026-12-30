/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ContinuousSpinIrredAndUniq

/-!
# Unconditional Massless Exhaustiveness & Full Causal-Cone (`p² ≥ 0`) Master Theorem

Assembles the separable direct-integral model (`WignerMackeyDirectIntegral`), massless unitary
cocycle reduction and gauge conjugation (`WignerMackeyMasslessGauge`), complete `ISO(2)`
irreducible unitary classification (`ISO2IrredClassification`), continuous-spin irreducibility and
`(ρ, ε)` uniqueness (`WignerContinuousSpinIrredAndUniq`), massive/zero exhaustiveness
(`WignerFullExhaustiveness`), and past-energy transfer (`WignerPastEnergyExhaustiveness`) into the
hypothesis-free classification of all irreducible unitary `PoincareCover` representations on the
entire causal cone `p² ≥ 0`:

1. **Positive-Energy Massless Full Exhaustiveness (`wigner_massless_pos_full_exhaustiveness`,
   `wigner_massless_pos_no_finite_mult_gt_one`):** Every topologically irreducible strongly
   continuous unitary representation on a separable complex Hilbert space `H` concentrated on
   `RegimeMasslessPos` is unitarily equivalent EITHER to `wignerMasslessL2Rep k` for a unique
   helicity `k / 2` (`k : ℤ`), OR to `wignerContinuousSpinL2Rep ρ ε` for a unique pair
   `(ρ > 0, ε : Fin 2)`, with mutual exclusion and no finite multiplicity `1 < d < ∞`.
2. **Past-Energy Massless Full Exhaustiveness (`wigner_massless_neg_full_exhaustiveness`):** Exact
   mirror on `RegimeMasslessNeg` into unique `wignerMasslessNegL2Rep k` or unique
   `wignerContinuousSpinNegL2Rep ρ ε`.
3. **Full Causal-Cone (`p² ≥ 0`) Master Theorem (`WignerCausalConeConclusion`,
   `wigner_causal_cone_full_exhaustiveness`):** Classifies every separable irreducible unitary
   representation across the entire causal cone `p² ≥ 0` unconditionally:
   - `futureMassive` / `pastMassive`: unique `(m > 0, j : ℕ)` (`wignerMassiveL2Rep hm j` /
     `wignerMassiveNegL2Rep hm j`);
   - `futureMassless` / `pastMassless`: disjoint union of unique `k : ℤ` or unique `(ρ > 0, ε)`;
   - `zero`: trivial translations and irreducible strongly continuous `SL(2, ℂ)` factorization
     (unitarily equivalent to `wignerZeroTrivialRep` when `FiniteDimensional ℂ H`);
   - `tachyonic`: unique `μ > 0` single-orbit concentration (`T_μ`).

## Scope Boundaries

The entire causal cone `p² ≥ 0` (future/past massive of all spins, future/past massless of both
finite helicity and continuous spin, and zero-momentum `SL(2, ℂ)` factorization with finite-
dimensional vacuum uniqueness) is classified unconditionally with no cyclicity, PVM, or cocycle
hypotheses. Infinite-dimensional irreducible unitary `SL(2, ℂ)` representations (settling the
entire `p = 0` orbit) and the tachyonic little group `SU(1, 1)` are classified unconditionally
downstream in `HarishChandraBridge/HarishChandraBridgeMaster.lean`, and unconditional spacelike
(`p² < 0`) Mackey induction from `SU(1, 1)` to `PoincareCover` (completing the all-four-orbit
classification) is proved downstream in `TachyonicMackey/TachyonicMackeyMaster.lean`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function TopologicalSpace MackeyPolar MackeyMassless
open scoped Matrix InnerProductSpace ENNReal Topology MackeyPolar MackeyMassless
noncomputable section

/-! ### Section 1: Positive-Energy Massless Full Exhaustiveness & Multiplicity Dichotomy -/

private lemma isUnitaryIrreducible_of_equiv' {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {U₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)} {U₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)}
    (hirr : IsTopologicallyIrreducible U₁) (W : H₁ ≃ₗᵢ[ℂ] H₂)
    (hW : ∀ g ψ, W (U₁ g ψ) = U₂ g (W ψ)) : IsUnitaryIrreducible U₂ := by
  have : Nontrivial H₁ := hirr.1
  refine ⟨W.injective.nontrivial, fun S hScl hSinv => ?_⟩
  let S₁ : Submodule ℂ H₁ := S.comap W.toLinearMap
  have hS₁inv : ∀ g : PoincareCover, ∀ ψ ∈ S₁, U₁ g ψ ∈ S₁ := fun g ψ hψ => by
    change W (U₁ g ψ) ∈ S; rw [hW g ψ]; exact hSinv g (W ψ) hψ
  rcases hirr.2 S₁ (hScl.preimage W.continuous) hS₁inv with hbot | htop
  · left; exact eq_bot_iff.mpr fun φ hφ => by
      have h0 : W.symm φ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ (by
        change W (W.symm φ) ∈ S; rwa [W.apply_symm_apply] : W.symm φ ∈ S₁))
      simpa [h0] using (W.apply_symm_apply φ).symm
  · right; exact eq_top_iff.mpr fun φ _ => by
      have hmem : W.symm φ ∈ S₁ := htop ▸ trivial
      change W (W.symm φ) ∈ S at hmem; rwa [W.apply_symm_apply] at hmem

/-- Core direct-integral massless classification returning both the canonical constant-rank model
(with rank `d = 1 ∨ d = ⊤`) and the unconditional finite-helicity vs. continuous-spin dichotomy. -/
private lemma wigner_massless_pos_direct_integral_dichotomy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hnull : (snagCovariantMomentumPVM U hU_trans).E RegimeMasslessPos = 1) :
    (∃ (d : ℕ∞) (W₁ : H ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 lorentzNullMeasure),
      (d = 1 ∨ d = ⊤) ∧
      (∀ s : Set Momentum, MeasurableSet s →
        W₁.toLinearIsometry.toContinuousLinearMap ∘L (snagCovariantMomentumPVM U hU_trans).E s =
          indMulOp (E := FiberHilb d) lorentzNullMeasure (lightConeVec ⁻¹' s) ∘L
            W₁.toLinearIsometry.toContinuousLinearMap)) ∧
    (((∃! k : ℤ, Nonempty (PoincareUnitaryEquiv U (wignerMasslessL2Rep k))) ∧
        (∀ (ρ : ℝ), 0 < ρ → ∀ ε : Fin 2, IsEmpty (PoincareUnitaryEquiv U (wignerContinuousSpinL2Rep ρ ε)))) ∨
      ((∃! p : {ρ : ℝ // 0 < ρ} × Fin 2,
          Nonempty (PoincareUnitaryEquiv U (wignerContinuousSpinL2Rep p.1.1 p.2))) ∧
        (∀ k : ℤ, IsEmpty (PoincareUnitaryEquiv U (wignerMasslessL2Rep k))))) := by
  let P := snagCovariantMomentumPVM U hU_trans
  let μ := lorentzNullMeasure
  have : Nontrivial H := hirr.1
  have horb : P.E (momentumOrbit masslessRep) = 1 := by rwa [momentumOrbit_masslessRep]
  obtain ⟨d, _, W₁, U', α, hW₁_U, hW₁_P, hU'_trans, _, hU'_rot, hα_coc_trans⟩ :=
    direct_integral_model_massless P hU_rot horb
  have hU'_cont (φ : Lp (FiberHilb d) 2 μ) : Continuous fun A : SL2C => U' (poincareRot A) φ := by
    have heq : (fun A : SL2C => U' (poincareRot A) φ) = fun A => W₁ (U (poincareRot A) (W₁.symm φ)) :=
      funext fun A => by rw [hW₁_U, W₁.apply_symm_apply]
    rw [heq]; exact W₁.continuous.comp (hU_rot (W₁.symm φ))
  have hα_coc (A B : SL2C) : ∀ᵐ q ∂μ, α (A * B) q = α A q * α B (boostSpatialNull A⁻¹ q) :=
    (hα_coc_trans A B).mono fun q hq => hq.trans (LinearIsometryEquiv.ext fun _ => rfl)
  obtain ⟨σ₀, M, hσ₀_cont, _, hM_conj⟩ :=
    massless_cocycle_gauge_conjugation hU'_cont hU'_trans hU'_rot hα_coc
  have hirr_σ₀ := iso2_rep_irreducible_of_massless_cocycle (isUnitaryIrreducible_of_equiv' hirr W₁ hW₁_U) hM_conj
  rcases iso2_irred_unitary_classification σ₀ hσ₀_cont hirr_σ₀ with
      ⟨_, hrank1, k, ⟨⟨W₀, hW₀⟩⟩, _⟩ | ⟨hnfin, ⟨⟨ρ, hρ⟩, ε⟩, ⟨⟨W₀, hW₀⟩⟩, _⟩
  · have hd_rank : d = 1 ∨ d = ⊤ := by
      cases d with
      | top => exact Or.inr rfl
      | coe n =>
        left
        have hn : n = 1 := by
          change Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = 1 at hrank1
          simpa only [finrank_euclideanSpace, Fintype.card_fin] using hrank1
        exact congr_arg Nat.cast hn
    let W : H ≃ₗᵢ[ℂ] WignerMasslessL2 := W₁.trans (M.trans (constMulLIE μ W₀))
    have hW_int (g : PoincareCover) (ψ : H) : W (U g ψ) = wignerMasslessL2Rep k g (W ψ) := by
      refine Lp.ext ?_
      have hconj := hM_conj g (M (W₁ ψ)); rw [M.symm_apply_apply] at hconj
      filter_upwards [constMulCLM_coeFn μ W₀.toLinearIsometry.toContinuousLinearMap (M (W₁ (U g ψ))),
        hconj, wignerMasslessL2Op_coeFn k g (W ψ), ae_ne_zero_null,
        (measurePreserving_boostSpatialNull g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp
          (constMulCLM_coeFn μ W₀.toLinearIsometry.toContinuousLinearMap (M (W₁ ψ)))] with q h1 h2 h3 hq0 h4
      simp only [Function.comp_apply] at h4
      change ((constMulCLM μ W₀.toLinearIsometry.toContinuousLinearMap) (M (W₁ (U g ψ)))) q =
        (wignerMasslessL2Op k g (W ψ)) q
      rw [h1, hW₁_U g ψ, h2, h3, map_smul]
      change Complex.exp (I * (minkDot g.trans (lightConeVec q) : ℂ)) •
          W₀ (σ₀ (wignerISO2Spatial g.rot (boostSpatialNull g.rot⁻¹ q)) ((M (W₁ ψ)) (boostSpatialNull g.rot⁻¹ q))) =
        wignerMasslessMultiplier k g q * (W ψ) (boostSpatialNull g.rot⁻¹ q)
      rw [hW₀]
      have hq1 := boostSpatialNull_ne_zero g.rot⁻¹ hq0
      have h4' : (W ψ) (boostSpatialNull g.rot⁻¹ q) = W₀ ((M (W₁ ψ)) (boostSpatialNull g.rot⁻¹ q)) := h4
      rw [← h4']
      simp only [wignerMasslessMultiplier, wignerISO2Spatial, hq0, hq1, ↓reduceDIte, lightConeChart,
        Circle.coe_zpow, smul_eq_mul, mul_assoc]; rfl
    refine ⟨⟨d, W₁, hd_rank, hW₁_P⟩, Or.inl ⟨⟨k, ⟨⟨W, hW_int⟩⟩, fun k' ⟨e'⟩ => ?_⟩, fun ρ hρ ε => ⟨fun e' => ?_⟩⟩⟩
    · exact massless_l2_equiv_imp_helicity_eq ⟨e'.1.symm.trans W,
        (poincareUnitaryEquiv_trans (poincareUnitaryEquiv_symm e') ⟨W, hW_int⟩).2⟩
    · exact (not_continuousSpin_massless_poincareRepEquiv hρ ε k).false
        ⟨e'.1.symm.trans W, (poincareUnitaryEquiv_trans (poincareUnitaryEquiv_symm e') ⟨W, hW_int⟩).2⟩
  · have hd_rank : d = 1 ∨ d = ⊤ := by
      cases d with
      | top => exact Or.inr rfl
      | coe n => exact absurd (inferInstance : FiniteDimensional ℂ (EuclideanSpace ℂ (Fin n))) hnfin
    let W : H ≃ₗᵢ[ℂ] WignerContinuousSpinL2 := W₁.trans (M.trans (constMulLIE μ W₀))
    have hW_int (g : PoincareCover) (ψ : H) : W (U g ψ) = wignerContinuousSpinL2Rep ρ ε g (W ψ) := by
      refine Lp.ext ?_
      have hconj := hM_conj g (M (W₁ ψ)); rw [M.symm_apply_apply] at hconj
      filter_upwards [constMulCLM_coeFn μ W₀.toLinearIsometry.toContinuousLinearMap (M (W₁ (U g ψ))),
        hconj, wignerContinuousSpinL2Op_coeFn ρ ε g (W ψ), ae_ne_zero_null,
        (measurePreserving_boostSpatialNull g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp
          (constMulCLM_coeFn μ W₀.toLinearIsometry.toContinuousLinearMap (M (W₁ ψ)))] with q h1 h2 h3 hq0 h4
      simp only [Function.comp_apply] at h4
      change ((constMulCLM μ W₀.toLinearIsometry.toContinuousLinearMap) (M (W₁ (U g ψ)))) q =
        (wignerContinuousSpinL2Op ρ ε g (W ψ)) q
      rw [h1, hW₁_U g ψ, h2, h3, map_smul]
      change Complex.exp (I * (minkDot g.trans (lightConeVec q) : ℂ)) •
          W₀ (σ₀ (wignerISO2Spatial g.rot (boostSpatialNull g.rot⁻¹ q)) ((M (W₁ ψ)) (boostSpatialNull g.rot⁻¹ q))) =
        wignerCSFiberOp ρ ε g q ((W ψ) (boostSpatialNull g.rot⁻¹ q))
      rw [hW₀]
      have hfib : wignerCSFiberOp ρ ε g q ((W ψ) (boostSpatialNull g.rot⁻¹ q)) =
          Complex.exp (I * (minkDot g.trans (lightConeVec q) : ℂ)) •
            iso2ContinuousSpinRep ρ ε (wignerISO2Spatial g.rot (boostSpatialNull g.rot⁻¹ q))
              ((W ψ) (boostSpatialNull g.rot⁻¹ q)) := by
        simp only [wignerCSFiberOp, hq0, ↓reduceDIte, lightConeChart]; rfl
      have h4' : (W ψ) (boostSpatialNull g.rot⁻¹ q) = W₀ ((M (W₁ ψ)) (boostSpatialNull g.rot⁻¹ q)) := h4
      rw [hfib, ← h4']
    refine ⟨⟨d, W₁, hd_rank, hW₁_P⟩, Or.inr ⟨⟨⟨⟨ρ, hρ⟩, ε⟩, ⟨⟨W, hW_int⟩⟩, fun p' ⟨e'⟩ => ?_⟩, fun k => ⟨fun e' => ?_⟩⟩⟩
    · obtain ⟨hρ_eq, hε_eq⟩ := continuousSpin_l2_equiv_imp_eq p'.1.2 hρ
        (poincareUnitaryEquiv_trans (poincareUnitaryEquiv_symm e') ⟨W, hW_int⟩)
      exact Prod.ext (Subtype.ext hρ_eq) hε_eq
    · exact (not_continuousSpin_massless_poincareRepEquiv hρ ε k).false
        ⟨W.symm.trans e'.1, (poincareUnitaryEquiv_trans (poincareUnitaryEquiv_symm ⟨W, hW_int⟩) e').2⟩

/-- **Unconditional Positive-Energy Massless Wigner Exhaustiveness:** Every topologically
irreducible strongly continuous unitary `PoincareCover` representation `U` on a separable complex
Hilbert space `H` whose unique SNAG momentum PVM concentrates on `RegimeMasslessPos` is unitarily
equivalent EITHER to `wignerMasslessL2Rep k` for a unique helicity `k / 2` (`k : ℤ`) OR to
`wignerContinuousSpinL2Rep ρ ε` for a unique pair `(ρ > 0, ε : Fin 2)`, with mutual exclusion and
no cyclicity, PVM, or cocycle hypotheses. -/
theorem wigner_massless_pos_full_exhaustiveness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hnull : (snagCovariantMomentumPVM U hU_trans).E RegimeMasslessPos = 1) :
    ((∃! k : ℤ, Nonempty (PoincareUnitaryEquiv U (wignerMasslessL2Rep k))) ∧
      (∀ (ρ : ℝ), 0 < ρ → ∀ ε : Fin 2, IsEmpty (PoincareUnitaryEquiv U (wignerContinuousSpinL2Rep ρ ε)))) ∨
    ((∃! p : {ρ : ℝ // 0 < ρ} × Fin 2,
      Nonempty (PoincareUnitaryEquiv U (wignerContinuousSpinL2Rep p.1.1 p.2))) ∧
      (∀ k : ℤ, IsEmpty (PoincareUnitaryEquiv U (wignerMasslessL2Rep k)))) :=
  (wigner_massless_pos_direct_integral_dichotomy hirr hU_trans hU_rot hnull).2

/-- **No Finite Multiplicity `1 < d < ∞` for Irreducible Massless Representations:** For any
constant-rank direct-integral equivalence `H ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 lorentzNullMeasure`
intertwining the unique SNAG momentum PVM with `indMulOp`, the fiber rank satisfies `d = 1 ∨ d = ⊤`. -/
theorem wigner_massless_pos_no_finite_mult_gt_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hnull : (snagCovariantMomentumPVM U hU_trans).E RegimeMasslessPos = 1)
    {d : ℕ∞} (W : H ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 lorentzNullMeasure)
    (hW_P : ∀ s : Set Momentum, MeasurableSet s →
      W.toLinearIsometry.toContinuousLinearMap ∘L (snagCovariantMomentumPVM U hU_trans).E s =
        indMulOp (E := FiberHilb d) lorentzNullMeasure (lightConeVec ⁻¹' s) ∘L
          W.toLinearIsometry.toContinuousLinearMap) :
    d = 1 ∨ d = ⊤ := by
  obtain ⟨⟨d₀, W₁, hd₀, hW₁_P⟩, _⟩ := wigner_massless_pos_direct_integral_dichotomy hirr hU_trans hU_rot hnull
  have hd_eq : d₀ = d := fiberHilb_rank_unique
    ⟨nullShell 1, measurableSet_nullShell 1, lorentzNullMeasure_nullShell1_pos, lorentzNullMeasure_nullShell_lt_top 1⟩
    (W₁.symm.trans W) fun t ht => by
      let s : Set Momentum := spatialProj ⁻¹' t
      have hs : MeasurableSet s := continuous_spatialProj.measurable ht
      have hpre : lightConeVec ⁻¹' s = t := Set.ext fun q => by
        have hsp : spatialProj (lightConeVec q) = q := by ext i; fin_cases i <;> rfl
        simp only [s, Set.mem_preimage, hsp]
      refine ContinuousLinearMap.ext fun φ => ?_
      have h1 := congr_arg (fun L : H →L[ℂ] Lp (FiberHilb d₀) 2 lorentzNullMeasure => L (W₁.symm φ)) (hW₁_P s hs)
      have h2 := congr_arg (fun L : H →L[ℂ] Lp (FiberHilb d) 2 lorentzNullMeasure => L (W₁.symm φ)) (hW_P s hs)
      rw [hpre] at h1 h2
      change W₁ ((snagCovariantMomentumPVM U hU_trans).E s (W₁.symm φ)) = indMulOp (E := FiberHilb d₀) lorentzNullMeasure t (W₁ (W₁.symm φ)) at h1
      rw [W₁.apply_symm_apply] at h1
      have h1' : W₁.symm (indMulOp (E := FiberHilb d₀) lorentzNullMeasure t φ) =
          (snagCovariantMomentumPVM U hU_trans).E s (W₁.symm φ) := W₁.injective (by rw [W₁.apply_symm_apply, h1])
      change W (W₁.symm (indMulOp (E := FiberHilb d₀) lorentzNullMeasure t φ)) =
        indMulOp (E := FiberHilb d) lorentzNullMeasure t (W (W₁.symm φ))
      rw [h1']; exact h2
  rwa [← hd_eq]

/-! ### Section 2: Unconditional Past-Energy Massless Exhaustiveness -/

/-- **Unconditional Past-Energy Massless Wigner Exhaustiveness:** Every topologically irreducible
strongly continuous unitary `PoincareCover` representation `U` on a separable complex Hilbert space
`H` whose unique SNAG momentum PVM concentrates on `RegimeMasslessNeg` is unitarily equivalent
EITHER to `wignerMasslessNegL2Rep k` for a unique helicity `k / 2` (`k : ℤ`) OR to
`wignerContinuousSpinNegL2Rep ρ ε` for a unique pair `(ρ > 0, ε : Fin 2)`, with mutual exclusion. -/
theorem wigner_massless_neg_full_exhaustiveness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hnull : (snagCovariantMomentumPVM U hU_trans).E RegimeMasslessNeg = 1) :
    ((∃! k : ℤ, Nonempty (PoincareUnitaryEquiv U (wignerMasslessNegL2Rep k))) ∧
      (∀ (ρ : ℝ), 0 < ρ → ∀ ε : Fin 2, IsEmpty (PoincareUnitaryEquiv U (wignerContinuousSpinNegL2Rep ρ ε)))) ∨
    ((∃! p : {ρ : ℝ // 0 < ρ} × Fin 2,
      Nonempty (PoincareUnitaryEquiv U (wignerContinuousSpinNegL2Rep p.1.1 p.2))) ∧
      (∀ k : ℤ, IsEmpty (PoincareUnitaryEquiv U (wignerMasslessNegL2Rep k)))) := by
  rcases wigner_massless_pos_full_exhaustiveness ((isTopologicallyIrreducible_comp_negTransAut U).mp hirr)
      (continuous_trans_comp_negTransAut hU_trans) (continuous_rot_comp_negTransAut hU_rot)
      ((snag_regimeMasslessNeg_iff U hU_trans).mp hnull) with ⟨⟨k, hk, hk_uniq⟩, hno_cs⟩ | ⟨⟨p, hp, hp_uniq⟩, hno_hel⟩
  · left
    refine ⟨⟨k, (poincareUnitaryEquiv_masslessNeg_iff U k).mpr hk,
        fun k' h' => hk_uniq k' ((poincareUnitaryEquiv_masslessNeg_iff U k').mp h')⟩,
      fun ρ hρ ε => ⟨fun e => (hno_cs ρ hρ ε).false ((poincareUnitaryEquiv_continuousSpinNeg_iff U ρ ε).mp ⟨e⟩).some⟩⟩
  · right
    refine ⟨⟨p, (poincareUnitaryEquiv_continuousSpinNeg_iff U p.1.1 p.2).mpr hp,
        fun p' h' => hp_uniq p' ((poincareUnitaryEquiv_continuousSpinNeg_iff U p'.1.1 p'.2).mp h')⟩,
      fun k => ⟨fun e => (hno_hel k).false ((poincareUnitaryEquiv_masslessNeg_iff U k).mp ⟨e⟩).some⟩⟩

/-! ### Section 3: Full Causal-Cone (`p² ≥ 0`) Wigner Stage 2 Master Theorem -/

/-- Regime-specific classification conclusion across the entire causal cone `p² ≥ 0` (plus exact
single-orbit concentration on the tachyonic sector `p² < 0`). -/
def WignerCausalConeConclusion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ) :
    WignerOrbitType → Prop
  | .futureMassive =>
      ∃ (m : ℝ) (hm : 0 < m) (j : ℕ),
        (∀ m' > 0, (snagCovariantMomentumPVM U hU_trans).E {p | minkNormSq p = m' ^ 2 ∧ 0 < p 0} = 1 → m' = m) ∧
        Nonempty (PoincareUnitaryEquiv U (wignerMassiveL2Rep hm j)) ∧
        (∀ (m' : ℝ) (hm' : 0 < m') (j' : ℕ), Nonempty (PoincareUnitaryEquiv U (wignerMassiveL2Rep hm' j')) → m' = m ∧ j' = j)
  | .pastMassive =>
      ∃ (m : ℝ) (hm : 0 < m) (j : ℕ),
        (∀ m' > 0, (snagCovariantMomentumPVM U hU_trans).E {p | minkNormSq p = m' ^ 2 ∧ p 0 < 0} = 1 → m' = m) ∧
        Nonempty (PoincareUnitaryEquiv U (wignerMassiveNegL2Rep hm j)) ∧
        (∀ (m' : ℝ) (hm' : 0 < m') (j' : ℕ), Nonempty (PoincareUnitaryEquiv U (wignerMassiveNegL2Rep hm' j')) → m' = m ∧ j' = j)
  | .futureMassless =>
      ((∃! k : ℤ, Nonempty (PoincareUnitaryEquiv U (wignerMasslessL2Rep k))) ∧
        (∀ (ρ : ℝ), 0 < ρ → ∀ ε : Fin 2, IsEmpty (PoincareUnitaryEquiv U (wignerContinuousSpinL2Rep ρ ε)))) ∨
      ((∃! p : {ρ : ℝ // 0 < ρ} × Fin 2,
        Nonempty (PoincareUnitaryEquiv U (wignerContinuousSpinL2Rep p.1.1 p.2))) ∧
        (∀ k : ℤ, IsEmpty (PoincareUnitaryEquiv U (wignerMasslessL2Rep k))))
  | .pastMassless =>
      ((∃! k : ℤ, Nonempty (PoincareUnitaryEquiv U (wignerMasslessNegL2Rep k))) ∧
        (∀ (ρ : ℝ), 0 < ρ → ∀ ε : Fin 2, IsEmpty (PoincareUnitaryEquiv U (wignerContinuousSpinNegL2Rep ρ ε)))) ∨
      ((∃! p : {ρ : ℝ // 0 < ρ} × Fin 2,
        Nonempty (PoincareUnitaryEquiv U (wignerContinuousSpinNegL2Rep p.1.1 p.2))) ∧
        (∀ k : ℤ, IsEmpty (PoincareUnitaryEquiv U (wignerMasslessNegL2Rep k))))
  | .zero =>
      (∀ a : Momentum, U (poincareTrans a) = 1) ∧
      (∃ ρ : SL2C →* (H →ₗᵢ[ℂ] H), (∀ g : PoincareCover, U g = ρ g.rot) ∧
        (∀ ψ : H, Continuous fun A : SL2C => ρ A ψ) ∧ IsUnitaryIrreducible ρ) ∧
      (FiniteDimensional ℂ H → Nonempty (PoincareUnitaryEquiv U wignerZeroTrivialRep))
  | .tachyonic =>
      ∃! μ : ℝ, 0 < μ ∧ (snagCovariantMomentumPVM U hU_trans).E (momentumOrbit (tachyonicRep μ)) = 1

/-- **Full Causal-Cone (`p² ≥ 0`) Wigner Stage 2 Master Theorem:** For ANY separable complex Hilbert
space `H` and ANY topologically irreducible strongly continuous unitary `PoincareCover`
representation `U : PoincareCover →* (H →ₗᵢ[ℂ] H)`:
1. `U` admits a unique covariant momentum PVM `P = snagCovariantMomentumPVM U hU_trans`;
2. `P` concentrates on a unique canonical `SL(2, ℂ)` orbit `momentumOrbit p₀` (`orbitRep p₀ = p₀`);
3. `P` concentrates on a unique `WignerOrbitType` regime `t` carrying `WignerCausalConeConclusion`:
   - `futureMassive` / `pastMassive`: unconditional all-spins classification into unique `(m > 0, j : ℕ)`;
   - `futureMassless` / `pastMassless`: unconditional classification into unique finite helicity
     `k / 2` (`k : ℤ`) OR unique continuous-spin `(ρ > 0, ε : Fin 2)`;
   - `zero`: trivial translations, irreducible strongly continuous `SL(2, ℂ)` factorization, and
     equivalence to `wignerZeroTrivialRep` when `FiniteDimensional ℂ H`;
   - `tachyonic`: unique `μ > 0` single-orbit concentration (`T_μ`). -/
theorem wigner_causal_cone_full_exhaustiveness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ) :
    let P := snagCovariantMomentumPVM U hU_trans
    (∀ P' : CovariantMomentumPVM U, ∀ {s : Set Momentum}, MeasurableSet s → P'.E s = P.E s) ∧
    (∃! p₀ : Momentum, orbitRep p₀ = p₀ ∧ P.E (momentumOrbit p₀) = 1) ∧
    (∃! t : WignerOrbitType, P.E (wignerRegime t) = 1 ∧
      (∀ t' : WignerOrbitType, t' ≠ t → P.E (wignerRegime t') = 0) ∧
      WignerCausalConeConclusion U hU_trans t) := by
  let P := snagCovariantMomentumPVM U hU_trans
  obtain ⟨horb, ⟨t, ⟨ht1, ht0⟩, ht_uniq⟩⟩ := wigner_snag_single_orbit_concentration hirr hU_trans
  refine ⟨fun P' {_} hs => covariantMomentumPVM_unique P' P hs, horb, t, ⟨ht1, ht0, ?_⟩,
    fun t' ⟨ht'1, ht'0, _⟩ => ht_uniq t' ⟨ht'1, ht'0⟩⟩
  cases t with
  | futureMassive =>
    obtain ⟨m, hm, j, hm_uniq, ⟨⟨W, hW_sys⟩⟩, hglob⟩ :=
      wigner_massive_pos_exhaustiveness_system hirr hU_trans hU_rot ht1
    exact ⟨m, hm, j, hm_uniq, ⟨⟨W, isSystemEquiv_intertwine hW_sys⟩⟩, hglob⟩
  | pastMassive =>
    exact wigner_massive_neg_exhaustiveness_global hirr hU_trans hU_rot ht1
  | futureMassless =>
    exact wigner_massless_pos_full_exhaustiveness hirr hU_trans hU_rot ht1
  | pastMassless =>
    exact wigner_massless_neg_full_exhaustiveness hirr hU_trans hU_rot ht1
  | zero =>
    obtain ⟨htriv, ρ, hfac, hρ_cont, hirr_ρ⟩ := wigner_zero_orbit_exhaustiveness hirr hU_trans hU_rot ht1
    exact ⟨htriv, ⟨ρ, hfac, hρ_cont, hirr_ρ⟩, fun _ =>
      wigner_zero_orbit_finiteDimensional_equiv_trivial hirr hU_trans hU_rot ht1⟩
  | tachyonic =>
    obtain ⟨μ, ⟨hμ, hμ1⟩, huniq⟩ := pvm_tachyonic_unique_mass P hirr ht1
    exact ⟨μ, ⟨hμ, by rwa [momentumOrbit_tachyonicRep hμ]⟩,
      fun μ' ⟨hμ', hμ'1⟩ => huniq μ' ⟨hμ', by rwa [momentumOrbit_tachyonicRep hμ'] at hμ'1⟩⟩

/-! ### Section 4: Concrete Non-Vacuity Sanity Checks -/

/-- **Concrete Sanity Check (Positive-Energy Massless Helicity):** Instantiates
`wigner_massless_pos_full_exhaustiveness` directly on `wignerMasslessL2Rep k` (`k : ℤ`). -/
theorem wigner_massless_pos_full_exhaustiveness_sanity_helicity (k : ℤ) :
    ((∃! j : ℤ, Nonempty (PoincareUnitaryEquiv (wignerMasslessL2Rep k) (wignerMasslessL2Rep j))) ∧
      (∀ (ρ : ℝ), 0 < ρ → ∀ ε : Fin 2, IsEmpty (PoincareUnitaryEquiv (wignerMasslessL2Rep k) (wignerContinuousSpinL2Rep ρ ε)))) ∨
    ((∃! p : {ρ : ℝ // 0 < ρ} × Fin 2,
      Nonempty (PoincareUnitaryEquiv (wignerMasslessL2Rep k) (wignerContinuousSpinL2Rep p.1.1 p.2))) ∧
      (∀ j : ℤ, IsEmpty (PoincareUnitaryEquiv (wignerMasslessL2Rep k) (wignerMasslessL2Rep j)))) := by
  have : SeparableSpace WignerMasslessL2 := wignerMasslessL2_separable
  exact wigner_massless_pos_full_exhaustiveness (wignerMasslessL2_isTopologicallyIrreducible k)
    (fun ψ => (wignerMasslessL2Rep_continuous k ψ).comp continuous_poincareTrans)
    (wignerMasslessL2Rep_boost_continuous k) (snag_wignerMasslessL2_regimePos k)

/-- **Concrete Sanity Check (Positive-Energy Massless Continuous-Spin):** Instantiates
`wigner_massless_pos_full_exhaustiveness` directly on `wignerContinuousSpinL2Rep ρ ε`
(`ρ > 0`, `ε : Fin 2`), using `wignerContinuousSpinL2_isTopologicallyIrreducible`. -/
theorem wigner_massless_pos_full_exhaustiveness_sanity_continuousSpin {ρ : ℝ} (hρ : 0 < ρ) (ε : Fin 2) :
    ((∃! k : ℤ, Nonempty (PoincareUnitaryEquiv (wignerContinuousSpinL2Rep ρ ε) (wignerMasslessL2Rep k))) ∧
      (∀ (r : ℝ), 0 < r → ∀ δ : Fin 2, IsEmpty (PoincareUnitaryEquiv (wignerContinuousSpinL2Rep ρ ε) (wignerContinuousSpinL2Rep r δ)))) ∨
    ((∃! p : {r : ℝ // 0 < r} × Fin 2,
      Nonempty (PoincareUnitaryEquiv (wignerContinuousSpinL2Rep ρ ε) (wignerContinuousSpinL2Rep p.1.1 p.2))) ∧
      (∀ k : ℤ, IsEmpty (PoincareUnitaryEquiv (wignerContinuousSpinL2Rep ρ ε) (wignerMasslessL2Rep k)))) := by
  have : SeparableSpace WignerContinuousSpinL2 := wignerContinuousSpinL2_separable
  exact wigner_massless_pos_full_exhaustiveness (wignerContinuousSpinL2_isTopologicallyIrreducible hρ ε)
    (fun ψ => (wignerContinuousSpinL2Rep_strongly_continuous ρ ε ψ).comp continuous_poincareTrans)
    (wignerContinuousSpinL2Rep_boost_continuous ρ ε) (snag_wignerContinuousSpinL2_regimePos ρ ε)

/-- **Concrete Sanity Check (Past-Energy Massless Continuous-Spin):** Instantiates
`wigner_massless_neg_full_exhaustiveness` directly on `wignerContinuousSpinNegL2Rep ρ ε`
(`ρ > 0`, `ε : Fin 2`). -/
theorem wigner_massless_neg_full_exhaustiveness_sanity_continuousSpin {ρ : ℝ} (hρ : 0 < ρ) (ε : Fin 2) :
    ((∃! k : ℤ, Nonempty (PoincareUnitaryEquiv (wignerContinuousSpinNegL2Rep ρ ε) (wignerMasslessNegL2Rep k))) ∧
      (∀ (r : ℝ), 0 < r → ∀ δ : Fin 2, IsEmpty (PoincareUnitaryEquiv (wignerContinuousSpinNegL2Rep ρ ε) (wignerContinuousSpinNegL2Rep r δ)))) ∨
    ((∃! p : {r : ℝ // 0 < r} × Fin 2,
      Nonempty (PoincareUnitaryEquiv (wignerContinuousSpinNegL2Rep ρ ε) (wignerContinuousSpinNegL2Rep p.1.1 p.2))) ∧
      (∀ k : ℤ, IsEmpty (PoincareUnitaryEquiv (wignerContinuousSpinNegL2Rep ρ ε) (wignerMasslessNegL2Rep k)))) := by
  have : SeparableSpace WignerContinuousSpinL2 := wignerContinuousSpinL2_separable
  exact wigner_massless_neg_full_exhaustiveness (wignerContinuousSpinNegL2_isTopologicallyIrreducible hρ ε)
    (fun ψ => (wignerContinuousSpinNegL2Rep_continuous ρ ε ψ).comp continuous_poincareTrans)
    (fun ψ => (wignerContinuousSpinNegL2Rep_continuous ρ ε ψ).comp continuous_poincareRot)
    (snag_wignerContinuousSpinNegL2_regimeNeg ρ ε)

end
end SymmetryPhysics.Spacetime.Wigner