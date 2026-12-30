/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicMackey.TachyonicIrredAndEquiv

/-!
# Unconditional Spacelike (`p² < 0`) Wigner Exhaustiveness

Assembles single-orbit concentration (`pvm_tachyonic_unique_mass`), separable constant-rank
direct-integral realization (`direct_integral_model_tachyonic`), non-abelian `SU(1, 1)` unitary
cocycle reduction and gauge conjugation (`tachyonic_cocycle_gauge_conjugation`), irreducibility
inheritance (`su11_rep_irreducible_of_tachyonic_induced`), the unconditional `SU(1, 1)`
Harish-Chandra classification (`su11_hilbert_complete_classification`), and the converse exact
`↔` global unitary equivalence (`wignerTachyonicInducedRep_bargmann_equiv_iff`) into the
hypothesis-free classification of all irreducible unitary `PoincareCover` representations on the
tachyonic sector `p² < 0`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner.TachyonicMackey
open Complex Matrix MeasureTheory Function TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology TachyonicMackey
noncomputable section

namespace TachyonicMackey

private lemma isTopologicallyIrreducible_of_equiv_tm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {U₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)} {U₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)}
    (hirr : IsTopologicallyIrreducible U₁) (W : H₁ ≃ₗᵢ[ℂ] H₂)
    (hW : ∀ g ψ, W (U₁ g ψ) = U₂ g (W ψ)) : IsTopologicallyIrreducible U₂ := by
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

/-- **Unconditional Spacelike (`p² < 0`) Wigner Exhaustiveness:**
For ANY separable complex Hilbert space `H` and ANY topologically irreducible strongly continuous
unitary representation `U : PoincareCover →* (H →ₗᵢ[ℂ] H)` whose unique SNAG momentum PVM
concentrates on `RegimeTachyonic`:
1. `P` concentrates on a unique tachyonic hyperboloid `momentumOrbit (tachyonicRep μ)` (`μ > 0`);
2. `U` is globally unitarily equivalent on `PoincareCover` to `wignerTachyonicInducedRep μ hμ ρ hρ_cont`
   for a strongly continuous topologically irreducible unitary `SU(1, 1)` representation `ρ` on a
   separable fiber `FiberHilb d` (`d ≠ 0`);
3. `ρ` is uniquely classified by `F : BargmannFamily` via its irreducible `(𝔰𝔲(1, 1), U(1))`-module;
4. Global `PoincareCover` unitary equivalence to any other irreducible tachyonic representation
   carrying `(μ', F')` holds if and only if `μ = μ' ∧ F = F'`. -/
theorem wigner_tachyonic_full_exhaustiveness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (htach : (snagCovariantMomentumPVM U hU_trans).E RegimeTachyonic = 1) :
    ∃ (μ : ℝ) (hμ : 0 < μ),
      (∀ μ' > 0, (snagCovariantMomentumPVM U hU_trans).E (momentumOrbit (tachyonicRep μ')) = 1 → μ' = μ) ∧
      (snagCovariantMomentumPVM U hU_trans).E (momentumOrbit (tachyonicRep μ)) = 1 ∧
      ∃ (d : ℕ∞) (_ : d ≠ 0) (ρ : SU11 →* (FiberHilb d →ₗᵢ[ℂ] FiberHilb d))
        (hρ_cont : ∀ v : FiberHilb d, Continuous fun h : SU11 => ρ h v)
        (hρ_irr : IsUnitaryIrreducible ρ),
        Nonempty (PoincareUnitaryEquiv U (wignerTachyonicInducedRep μ hμ ρ hρ_cont)) ∧
        (∃! F : BargmannFamily,
          Nonempty (SU11GKUnitaryEquiv (su11IrredToGKModule ρ hρ_cont hρ_irr) (bargmannModel F))) ∧
        (∀ {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
          {U' : PoincareCover →* (H' →ₗᵢ[ℂ] H')}
          {μ' : ℝ} (hμ' : 0 < μ')
          {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
          (ρ' : SU11 →* (E' →ₗᵢ[ℂ] E')) (hρ'_cont : ∀ v : E', Continuous fun h : SU11 => ρ' h v)
          (hρ'_irr : IsUnitaryIrreducible ρ')
          (_heq' : PoincareUnitaryEquiv U' (wignerTachyonicInducedRep μ' hμ' ρ' hρ'_cont))
          {F₁ F₂ : BargmannFamily},
          SU11GKUnitaryEquiv (su11IrredToGKModule ρ hρ_cont hρ_irr) (bargmannModel F₁) →
          SU11GKUnitaryEquiv (su11IrredToGKModule ρ' hρ'_cont hρ'_irr) (bargmannModel F₂) →
          (Nonempty (PoincareUnitaryEquiv U U') ↔ μ = μ' ∧ F₁ = F₂)) := by
  let P := snagCovariantMomentumPVM U hU_trans
  have : Nontrivial H := hirr.1
  obtain ⟨μ, ⟨hμ, hμ_orb⟩, hμ_uniq⟩ := pvm_tachyonic_unique_mass P hirr htach
  have horb : P.E (momentumOrbit (tachyonicRep μ)) = 1 := by rwa [momentumOrbit_tachyonicRep hμ]
  obtain ⟨d, hd, W₁, U₁, α, hW₁_U, _, hU₁_trans, _, hU₁_rot, hα_coc⟩ :=
    direct_integral_model_tachyonic P hU_rot hμ horb
  have hU₁_cont (φ : TachyonicInducedL2 μ (FiberHilb d)) : Continuous fun A : SL2C => U₁ (poincareRot A) φ := by
    have heq : (fun A : SL2C => U₁ (poincareRot A) φ) = fun A => W₁ (U (poincareRot A) (W₁.symm φ)) :=
      funext fun A => by rw [hW₁_U, W₁.apply_symm_apply]
    rw [heq]; exact W₁.continuous.comp (hU_rot (W₁.symm φ))
  obtain ⟨ρ, hρ_cont, M, _, hM_conj⟩ :=
    tachyonic_cocycle_gauge_conjugation hμ hU₁_cont hU₁_trans hU₁_rot hα_coc
  let W : H ≃ₗᵢ[ℂ] TachyonicInducedL2 μ (FiberHilb d) := W₁.trans M
  have hW_int (g : PoincareCover) (ψ : H) : W (U g ψ) = wignerTachyonicInducedRep μ hμ ρ hρ_cont g (W ψ) := by
    change M (W₁ (U g ψ)) = wignerTachyonicInducedRep μ hμ ρ hρ_cont g (M (W₁ ψ))
    rw [hW₁_U g ψ, hM_conj g (W₁ ψ)]
  have hirr_ind : IsTopologicallyIrreducible (wignerTachyonicInducedRep μ hμ ρ hρ_cont) :=
    isTopologicallyIrreducible_of_equiv_tm hirr W hW_int
  have hρ_irr : IsUnitaryIrreducible ρ := su11_rep_irreducible_of_tachyonic_induced hμ hρ_cont hirr_ind
  obtain ⟨_, _, hF_uniq, _⟩ := su11_hilbert_complete_classification.{0, 0} ρ hρ_cont hρ_irr
  refine ⟨μ, hμ, fun μ' hμ' h1 => hμ_uniq μ' ⟨hμ', by rwa [momentumOrbit_tachyonicRep hμ'] at h1⟩,
    horb, d, hd, ρ, hρ_cont, hρ_irr, ⟨⟨W, hW_int⟩⟩, hF_uniq, ?_⟩
  intro H' _ _ _ U' μ' hμ' E' _ _ _ ρ' hρ'_cont hρ'_irr heq' F₁ F₂ e₁ e₂
  have hiff := wignerTachyonicInducedRep_bargmann_equiv_iff hμ hμ' ρ hρ_cont hρ_irr ρ' hρ'_cont hρ'_irr e₁ e₂
  constructor
  · rintro ⟨⟨W₁₂, hW₁₂⟩⟩
    refine hiff.mp ⟨⟨(W.symm.trans W₁₂).trans heq'.1, fun g φ => ?_⟩⟩
    change heq'.1 (W₁₂ (W.symm (wignerTachyonicInducedRep μ hμ ρ hρ_cont g φ))) =
      wignerTachyonicInducedRep μ' hμ' ρ' hρ'_cont g (heq'.1 (W₁₂ (W.symm φ)))
    have hWs : W.symm (wignerTachyonicInducedRep μ hμ ρ hρ_cont g φ) = U g (W.symm φ) :=
      W.injective (by rw [W.apply_symm_apply, hW_int g (W.symm φ), W.apply_symm_apply])
    rw [hWs, hW₁₂, heq'.2]
  · intro hpair
    obtain ⟨⟨Wind, hWind⟩⟩ := hiff.mpr hpair
    refine ⟨⟨(W.trans Wind).trans heq'.1.symm, fun g ψ => ?_⟩⟩
    change heq'.1.symm (Wind (W (U g ψ))) = U' g (heq'.1.symm (Wind (W ψ)))
    have hqsymm (φ) : heq'.1.symm (wignerTachyonicInducedRep μ' hμ' ρ' hρ'_cont g φ) = U' g (heq'.1.symm φ) :=
      heq'.1.injective (by rw [heq'.1.apply_symm_apply, heq'.2 g (heq'.1.symm φ), heq'.1.apply_symm_apply])
    rw [hW_int, hWind, hqsymm]

end TachyonicMackey
end
end SymmetryPhysics.Spacetime.Wigner
