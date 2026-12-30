/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.SNAGExistence
import SymmetryPhysics.Spacetime.Wigner.MackeyDirectIntegral
import SymmetryPhysics.Spacetime.Wigner.MackeyMassiveAllSpins
import SymmetryPhysics.Spacetime.Wigner.MackeyMasslessCocycleReduction
import SymmetryPhysics.Spacetime.Wigner.AllSectorsInequivalence

/-!
# Complete Wigner Stage 2 Exhaustiveness for Irreducible Unitary Poincaré Representations

Assembles SNAG PVM existence and uniqueness (`WignerSNAGExistence`), single-orbit concentration
(`WignerTranslationSpectralMeasure`), separable constant-rank direct-integral realization
(`WignerMackeyDirectIntegral`), all-spins massive unitary-cocycle classification
(`WignerMackeyMassiveAllSpins`), unconditional cyclic massless cocycle reduction
(`WignerMackeyMasslessCocycleReduction`), and zero-momentum `SL(2, ℂ)` classification
(`WignerZeroOrbit`) into hypothesis-free exhaustiveness theorems for topologically irreducible
strongly continuous unitary representations `U : PoincareCover →* (H →ₗᵢ[ℂ] H)` on a separable
complex Hilbert space `H` — with no externally supplied momentum PVM, no multiplicity-1 assumption
for massive representations, and no cocycle-normalization hypothesis anywhere.

## Scope Boundaries

- **Positive-energy massive (`p² > 0, p₀ > 0`):** Unconditional across all separable complex
  Hilbert spaces `H` and all spins `j / 2` (`j : ℕ`), with global uniqueness of `(m, j)`.
- **Positive-energy massless (`p² = 0, p₀ > 0`):** Constant-rank direct-integral model of rank
  `d : ℕ∞` (`d ≠ 0`) on `lorentzNullMeasure` for every separable `H`, with unconditional
  exhaustiveness into unique finite-helicity `k / 2` (`k : ℤ`) whenever `d = 1` (equivalently,
  whenever the unique SNAG PVM admits a cyclic vector). Higher-multiplicity (`1 < d < ∞` no-go)
  and infinite-multiplicity continuous-spin massless classification is proved downstream in
  `MasslessFullExhaustiveness.lean`.
- **Zero-momentum (`p = 0`):** Translations act trivially and `U` factors through an irreducible
  strongly continuous unitary `SL(2, ℂ)` representation `ρ`, with unitary equivalence to the 1D
  trivial vacuum representation whenever `FiniteDimensional ℂ H`. Complete unconditional
  classification of infinite-dimensional irreducible unitary `SL(2, ℂ)` representations (and the
  full `p = 0` orbit) is proved downstream in `HarishChandraBridge/HarishChandraBridgeMaster.lean`.
- **Past-energy (`p₀ < 0`) and tachyonic (`p² < 0`):** Exact single-orbit concentration via SNAG
  is proved here; past-energy massive and massless sectors are classified in
  `MasslessFullExhaustiveness.lean`, the tachyonic little group `SU(1, 1)` is classified in
  `HarishChandraBridge/HarishChandraBridgeMaster.lean`, and unconditional spacelike Mackey
  induction from `SU(1, 1)` to `PoincareCover` (completing all four momentum orbits) is proved
  downstream in `TachyonicMackey/TachyonicMackeyMaster.lean`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology
noncomputable section

/-! ### Section 1: Pure Unitary Equivalence & System Equivalence Bridge -/

/-- Pure unitary equivalence between two unitary `PoincareCover` representations on Hilbert spaces. -/
abbrev PoincareUnitaryEquiv {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)) (U₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)) :=
  { W : H₁ ≃ₗᵢ[ℂ] H₂ // ∀ g ψ, W (U₁ g ψ) = U₂ g (W ψ) }

/-- A system-of-imprimitivity equivalence `IsSystemEquiv P₁ P₂ W` intertwines the underlying
unitary `PoincareCover` representations. -/
lemma isSystemEquiv_intertwine {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {U₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)} {U₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)}
    {P₁ : CovariantMomentumPVM U₁} {P₂ : CovariantMomentumPVM U₂}
    {W : H₁ ≃ₗᵢ[ℂ] H₂} (hW : IsSystemEquiv P₁ P₂ W) :
    ∀ g ψ, W (U₁ g ψ) = U₂ g (W ψ) := fun g ψ => congr_arg (fun L : H₁ →L[ℂ] H₂ => L ψ) (hW.1 g)

private lemma isUnitaryIrreducible_of_equiv {H₁ H₂ : Type*}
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

/-! ### Section 2: Hypothesis-Free SNAG Single-Orbit Concentration -/

/-- **Hypothesis-Free SNAG Single-Orbit Concentration:** For any topologically irreducible unitary
`PoincareCover` representation with strongly continuous translations, its unique SNAG covariant
momentum PVM concentrates on a unique canonical `SL(2, ℂ)` orbit `momentumOrbit p₀`
(`orbitRep p₀ = p₀`) and on a unique `WignerOrbitType` regime. -/
theorem wigner_snag_single_orbit_concentration
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ) :
    let P := snagCovariantMomentumPVM U hU_trans
    (∃! p₀ : Momentum, orbitRep p₀ = p₀ ∧ P.E (momentumOrbit p₀) = 1) ∧
    (∃! t : WignerOrbitType, P.E (wignerRegime t) = 1 ∧
      ∀ t' : WignerOrbitType, t' ≠ t → P.E (wignerRegime t') = 0) :=
  ⟨(pvm_concentrates_on_single_orbit (snagCovariantMomentumPVM U hU_trans) hirr).1,
   pvm_concentrates_on_unique_regime (snagCovariantMomentumPVM U hU_trans) hirr⟩

/-! ### Section 3: Unconditional Positive-Energy Massive Exhaustiveness (All Spins `j / 2`) -/

/-- **Unconditional Positive-Energy Massive Exhaustiveness (System-of-Imprimitivity Form):** Every
topologically irreducible strongly continuous unitary `PoincareCover` representation on a separable
complex Hilbert space `H` whose unique SNAG momentum PVM concentrates on `RegimeMassivePos` is
unitarily equivalent as a system of imprimitivity to `(wignerMassiveL2Rep hm j, wignerMassiveL2PVM hm j)`
for a globally unique pair `(m, j)` (`m > 0`, spin `j / 2`). -/
theorem wigner_massive_pos_exhaustiveness_system
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hpos : (snagCovariantMomentumPVM U hU_trans).E RegimeMassivePos = 1) :
    ∃ (m : ℝ) (hm : 0 < m) (j : ℕ),
      (∀ m' > 0, (snagCovariantMomentumPVM U hU_trans).E {p | minkNormSq p = m' ^ 2 ∧ 0 < p 0} = 1 → m' = m) ∧
      Nonempty { W : H ≃ₗᵢ[ℂ] WignerMassiveL2 m j //
        IsSystemEquiv (snagCovariantMomentumPVM U hU_trans) (wignerMassiveL2PVM hm j) W } ∧
      (∀ (m' : ℝ) (hm' : 0 < m') (j' : ℕ),
        Nonempty (PoincareUnitaryEquiv U (wignerMassiveL2Rep hm' j')) → m' = m ∧ j' = j) := by
  let P := snagCovariantMomentumPVM U hU_trans
  have : Nontrivial H := hirr.1
  obtain ⟨m, ⟨hm, hm_shell⟩, hm_uniq⟩ := pvm_massivePos_unique_mass P hirr hpos
  have horb : P.E (momentumOrbit (massiveRep m)) = 1 := by rwa [momentumOrbit_massiveRep_pos hm]
  obtain ⟨d, _, W₁, U', α, hW₁_U, hW₁_P, hU'_trans, _, hU'_rot, hα_coc_trans⟩ :=
    direct_integral_model_massive P hU_rot hm horb
  have hU'_cont (φ : Lp (FiberHilb d) 2 (lorentzInvMeasure m)) : Continuous fun A : SL2C => U' (poincareRot A) φ := by
    have heq : (fun A : SL2C => U' (poincareRot A) φ) = fun A => W₁ (U (poincareRot A) (W₁.symm φ)) :=
      funext fun A => by rw [hW₁_U, W₁.apply_symm_apply]
    rw [heq]; exact W₁.continuous.comp (hU_rot (W₁.symm φ))
  have hα_coc (A B : SL2C) : ∀ᵐ q ∂lorentzInvMeasure m, α (A * B) q = α A q * α B (boostSpatial hm A⁻¹ q) :=
    (hα_coc_trans A B).mono fun q hq => hq.trans (LinearIsometryEquiv.ext fun _ => rfl)
  obtain ⟨_, j, ⟨⟨W₂, hW₂⟩⟩, _⟩ :=
    massive_direct_integral_classification_of_unitaryIrreducible hm hU'_cont hU'_trans hU'_rot hα_coc
      (isUnitaryIrreducible_of_equiv hirr W₁ hW₁_U)
  let W : H ≃ₗᵢ[ℂ] WignerMassiveL2 m j := W₁.trans W₂
  have hW_sys : IsSystemEquiv P (wignerMassiveL2PVM hm j) W := by
    refine ⟨fun g => ContinuousLinearMap.ext fun ψ => ?_, fun s hs => ?_⟩
    · change W₂ (W₁ (U g ψ)) = wignerMassiveL2Rep hm j g (W₂ (W₁ ψ))
      rw [hW₁_U g ψ]; exact isSystemEquiv_intertwine hW₂ g (W₁ ψ)
    · change (W₂.toLinearIsometry.toContinuousLinearMap ∘L W₁.toLinearIsometry.toContinuousLinearMap) ∘L P.E s =
        (wignerMassiveL2PVM hm j).E s ∘L (W₂.toLinearIsometry.toContinuousLinearMap ∘L W₁.toLinearIsometry.toContinuousLinearMap)
      rw [ContinuousLinearMap.comp_assoc, hW₁_P s hs, ← ContinuousLinearMap.comp_assoc,
        show W₂.toLinearIsometry.toContinuousLinearMap ∘L
          indMulOp (E := FiberHilb d) (lorentzInvMeasure m) ((fun q => (massShellChart hm q).1) ⁻¹' s) =
          (wignerMassiveL2PVM hm j).E s ∘L W₂.toLinearIsometry.toContinuousLinearMap from hW₂.2 s hs,
        ContinuousLinearMap.comp_assoc]
  refine ⟨m, hm, j, fun m' hm' h1 => hm_uniq m' ⟨hm', h1⟩, ⟨⟨W, hW_sys⟩⟩, ?_⟩
  rintro m' hm' j' ⟨⟨W', hW'⟩⟩
  exact massive_l2_equiv_imp_eq ⟨W'.symm.trans W, fun g ψ => by
    have h1' : U g (W'.symm ψ) = W'.symm (wignerMassiveL2Rep hm' j' g ψ) := W'.injective (by
      rw [W'.apply_symm_apply, hW' g (W'.symm ψ), W'.apply_symm_apply])
    change W (W'.symm (wignerMassiveL2Rep hm' j' g ψ)) = wignerMassiveL2Rep hm j g (W (W'.symm ψ))
    rw [← h1']; exact isSystemEquiv_intertwine hW_sys g (W'.symm ψ)⟩

/-- **Unconditional Positive-Energy Massive Wigner Exhaustiveness:** Every topologically
irreducible strongly continuous unitary `PoincareCover` representation `U` on a separable complex
Hilbert space `H` whose unique SNAG momentum PVM concentrates on `RegimeMassivePos` has a unique
rest mass `m > 0` and a unique spin `j / 2` (`j : ℕ`) with `U ≃ wignerMassiveL2Rep hm j`. -/
theorem wigner_massive_pos_exhaustiveness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hpos : (snagCovariantMomentumPVM U hU_trans).E RegimeMassivePos = 1) :
    ∃ (m : ℝ) (hm : 0 < m),
      (∀ m' > 0, (snagCovariantMomentumPVM U hU_trans).E {p | minkNormSq p = m' ^ 2 ∧ 0 < p 0} = 1 → m' = m) ∧
      ∃! j : ℕ, Nonempty { W : H ≃ₗᵢ[ℂ] WignerMassiveL2 m j //
        ∀ g ψ, W (U g ψ) = wignerMassiveL2Rep hm j g (W ψ) } := by
  obtain ⟨m, hm, j, hm_uniq, ⟨⟨W, hW_sys⟩⟩, hglob⟩ :=
    wigner_massive_pos_exhaustiveness_system hirr hU_trans hU_rot hpos
  exact ⟨m, hm, hm_uniq, j, ⟨⟨W, isSystemEquiv_intertwine hW_sys⟩⟩, fun j' h => (hglob m hm j' h).2⟩

/-! ### Section 4: Positive-Energy Massless Direct-Integral & Cyclic Helicity Exhaustiveness -/

private def fiberHilbOneEquivComplex : FiberHilb ((1 : ℕ) : ℕ∞) ≃ₗᵢ[ℂ] ℂ :=
  let idx0 : FiberIdx ((1 : ℕ) : ℕ∞) := (0 : Fin 1)
  have h1 : fiberCoord ((1 : ℕ) : ℕ∞) (fiberBasis ((1 : ℕ) : ℕ∞) idx0) idx0 = 1 := by
    rw [← inner_fiberBasis_left ((1 : ℕ) : ℕ∞), fiberBasis_inner ((1 : ℕ) : ℕ∞)]; exact if_pos rfl
  { toLinearEquiv :=
      { toFun := fun v => fiberCoord ((1 : ℕ) : ℕ∞) v idx0
        invFun := fun z => z • fiberBasis ((1 : ℕ) : ℕ∞) idx0
        map_add' := fun u v => fiberCoord_add ((1 : ℕ) : ℕ∞) u v idx0
        map_smul' := fun c v => fiberCoord_smul ((1 : ℕ) : ℕ∞) c v idx0
        left_inv := fun v => fiberHilb_ext ((1 : ℕ) : ℕ∞) fun i => by
          have hi : i = idx0 := Fin.eq_zero (i : Fin 1)
          subst hi; dsimp only; rw [fiberCoord_smul ((1 : ℕ) : ℕ∞), h1, mul_one]
        right_inv := fun z => by dsimp only; rw [fiberCoord_smul ((1 : ℕ) : ℕ∞), h1, mul_one] }
    norm_map' := fun v => by
      have hts := fiberHilb_norm_sq_eq_tsum ((1 : ℕ) : ℕ∞) v
      have hsum : (∑' i : FiberIdx ((1 : ℕ) : ℕ∞), ENNReal.ofReal (‖fiberCoord ((1 : ℕ) : ℕ∞) v i‖ ^ 2)) =
          ENNReal.ofReal (‖fiberCoord ((1 : ℕ) : ℕ∞) v idx0‖ ^ 2) := by
        change (∑' i : Fin 1, ENNReal.ofReal (‖fiberCoord ((1 : ℕ) : ℕ∞) v i‖ ^ 2)) = _
        rw [tsum_fintype, Fin.sum_univ_one]
      rw [hsum] at hts
      have hsq : ‖v‖ ^ 2 = ‖fiberCoord ((1 : ℕ) : ℕ∞) v idx0‖ ^ 2 :=
        (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hts
      change ‖fiberCoord ((1 : ℕ) : ℕ∞) v idx0‖ = ‖v‖
      nlinarith [norm_nonneg v, norm_nonneg (fiberCoord ((1 : ℕ) : ℕ∞) v idx0)] }

private lemma isPVMCyclic_of_pvm_equiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {P₁ : MomentumPVM H₁} {P₂ : MomentumPVM H₂} (W : H₁ ≃ₗᵢ[ℂ] H₂)
    (hW : ∀ s, MeasurableSet s →
      W.toLinearIsometry.toContinuousLinearMap ∘L P₁.E s = P₂.E s ∘L W.toLinearIsometry.toContinuousLinearMap)
    {ψ₂ : H₂} (hcyc : IsPVMCyclic P₂ ψ₂) : IsPVMCyclic P₁ (W.symm ψ₂) := by
  let S₁ : Submodule ℂ H₁ :=
    (Submodule.span ℂ (Set.range fun s : {s : Set Momentum // MeasurableSet s} => P₁.E s.1 (W.symm ψ₂))).topologicalClosure
  let T : Submodule ℂ H₂ := S₁.comap W.symm.toLinearMap
  have hspan : Submodule.span ℂ (Set.range fun s : {s : Set Momentum // MeasurableSet s} => P₂.E s.1 ψ₂) ≤ T :=
    Submodule.span_le.mpr (by
      rintro _ ⟨⟨s, hs⟩, rfl⟩; change W.symm (P₂.E s ψ₂) ∈ S₁
      have hcomm : W (P₁.E s (W.symm ψ₂)) = P₂.E s ψ₂ := by
        simpa [W.apply_symm_apply] using congr_arg (fun L : H₁ →L[ℂ] H₂ => L (W.symm ψ₂)) (hW s hs)
      rw [← hcomm, W.symm_apply_apply]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩))
  have hT_top : T = ⊤ := eq_top_iff.mpr (hcyc ▸
    ((Submodule.isClosed_topologicalClosure _).preimage W.symm.continuous).closure_subset_iff.mpr hspan)
  exact eq_top_iff.mpr fun x _ => by have hx : W x ∈ T := hT_top ▸ trivial; simpa [T] using hx

/-- **Positive-Energy Massless Cyclic Exhaustiveness (System-of-Imprimitivity Form):** Every
topologically irreducible strongly continuous unitary `PoincareCover` representation whose unique
SNAG momentum PVM concentrates on `RegimeMasslessPos` and admits a cyclic vector is unitarily
equivalent as a system of imprimitivity to `(wignerMasslessL2Rep k, wignerMasslessL2PVM k)` for a
unique helicity `k / 2` (`k : ℤ`), with no cocycle-normalization hypothesis. -/
theorem wigner_massless_pos_cyclic_exhaustiveness_system
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hnull : (snagCovariantMomentumPVM U hU_trans).E RegimeMasslessPos = 1)
    (hcyc : ∃ ψ₀ : H, IsPVMCyclic (snagCovariantMomentumPVM U hU_trans).toMomentumPVM ψ₀) :
    ∃! k : ℤ, Nonempty { W : H ≃ₗᵢ[ℂ] WignerMasslessL2 //
      IsSystemEquiv (snagCovariantMomentumPVM U hU_trans) (wignerMasslessL2PVM k) W } := by
  have : Nontrivial H := hirr.1; obtain ⟨ψ₀, hψ₀⟩ := hcyc
  have horb : (snagCovariantMomentumPVM U hU_trans).E (momentumOrbit masslessRep) = 1 := by
    rwa [momentumOrbit_masslessRep]
  exact mackey_converse_cyclic_massless_unconditional (snagCovariantMomentumPVM U hU_trans) hU_rot horb hψ₀

/-- **Positive-Energy Massless Cyclic Exhaustiveness (Pure Unitary Equivalence Form):** Every
topologically irreducible strongly continuous unitary `PoincareCover` representation whose unique
SNAG momentum PVM concentrates on `RegimeMasslessPos` and admits a cyclic vector is unitarily
equivalent to `wignerMasslessL2Rep k` for a unique integer `k : ℤ` (helicity `k / 2`). -/
theorem wigner_massless_pos_cyclic_exhaustiveness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hnull : (snagCovariantMomentumPVM U hU_trans).E RegimeMasslessPos = 1)
    (hcyc : ∃ ψ₀ : H, IsPVMCyclic (snagCovariantMomentumPVM U hU_trans).toMomentumPVM ψ₀) :
    ∃! k : ℤ, Nonempty { W : H ≃ₗᵢ[ℂ] WignerMasslessL2 //
      ∀ g ψ, W (U g ψ) = wignerMasslessL2Rep k g (W ψ) } := by
  obtain ⟨k, ⟨⟨W, hW_sys⟩⟩, _⟩ :=
    wigner_massless_pos_cyclic_exhaustiveness_system hirr hU_trans hU_rot hnull hcyc
  refine ⟨k, ⟨⟨W, isSystemEquiv_intertwine hW_sys⟩⟩, ?_⟩
  rintro k' ⟨⟨W', hW'⟩⟩
  exact massless_l2_equiv_imp_helicity_eq ⟨W'.symm.trans W, fun g ψ => by
    have h1' : U g (W'.symm ψ) = W'.symm (wignerMasslessL2Rep k' g ψ) := W'.injective (by
      rw [W'.apply_symm_apply, hW' g (W'.symm ψ), W'.apply_symm_apply])
    change W (W'.symm (wignerMasslessL2Rep k' g ψ)) = wignerMasslessL2Rep k g (W (W'.symm ψ))
    rw [← h1']; exact isSystemEquiv_intertwine hW_sys g (W'.symm ψ)⟩

/-- **Positive-Energy Massless Direct-Integral Model & Multiplicity-1 Classification:** Every
topologically irreducible strongly continuous unitary `PoincareCover` representation on a
separable complex Hilbert space `H` whose unique SNAG momentum PVM concentrates on
`RegimeMasslessPos` admits a constant-rank direct-integral fiber model `Lp (FiberHilb d) 2
lorentzNullMeasure` (`d : ℕ∞`, `d ≠ 0`); whenever `d = 1`, `U` is unitarily equivalent to
`wignerMasslessL2Rep k` for a unique integer `k : ℤ` (helicity `k / 2`). -/
theorem wigner_massless_pos_direct_integral
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hnull : (snagCovariantMomentumPVM U hU_trans).E RegimeMasslessPos = 1) :
    ∃ (d : ℕ∞) (_ : d ≠ 0) (W : H ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 lorentzNullMeasure)
      (U' : PoincareCover →* (Lp (FiberHilb d) 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp (FiberHilb d) 2 lorentzNullMeasure))
      (α : SL2C → (Fin 3 → ℝ) → (FiberHilb d ≃ₗᵢ[ℂ] FiberHilb d)),
      (∀ g ψ, W (U g ψ) = U' g (W ψ)) ∧
      (∀ s, MeasurableSet s → W.toLinearIsometry.toContinuousLinearMap ∘L (snagCovariantMomentumPVM U hU_trans).E s =
        indMulOp (E := FiberHilb d) lorentzNullMeasure (lightConeVec ⁻¹' s) ∘L W.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzNullMeasure] fun q => Complex.exp (I * (minkDot a (lightConeVec q) : ℂ)) • φ q) ∧
      (∀ A (v : FiberHilb d), StronglyMeasurable fun q => α A q v) ∧
      (∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzNullMeasure] fun q => α A q (φ (boostSpatialNull A⁻¹ q))) ∧
      (∀ A B, ∀ᵐ q ∂lorentzNullMeasure, α (A * B) q = (α B (boostSpatialNull A⁻¹ q)).trans (α A q)) ∧
      (d = 1 → ∃! k : ℤ, Nonempty { W₀ : H ≃ₗᵢ[ℂ] WignerMasslessL2 //
        ∀ g ψ, W₀ (U g ψ) = wignerMasslessL2Rep k g (W₀ ψ) }) := by
  let P := snagCovariantMomentumPVM U hU_trans
  have : Nontrivial H := hirr.1
  have horb : P.E (momentumOrbit masslessRep) = 1 := by rwa [momentumOrbit_masslessRep]
  obtain ⟨d, hd, W, U', α, hW_U, hW_P, hU'_trans, hα_sm, hU'_rot, hα_coc⟩ :=
    direct_integral_model_massless P hU_rot horb
  refine ⟨d, hd, W, U', α, hW_U, hW_P, hU'_trans, hα_sm, hU'_rot, hα_coc, fun hd1 => ?_⟩
  have hd1' : d = ((1 : ℕ) : ℕ∞) := hd1; subst hd1'
  let Wc : H ≃ₗᵢ[ℂ] WignerMasslessL2 := W.trans (constMulLIE lorentzNullMeasure fiberHilbOneEquivComplex)
  have hWc_P (s : Set Momentum) (hs : MeasurableSet s) :
      Wc.toLinearIsometry.toContinuousLinearMap ∘L P.E s =
        (wignerMasslessL2PVM 0).E s ∘L Wc.toLinearIsometry.toContinuousLinearMap := by
    have hts : MeasurableSet (lightConeVec ⁻¹' s) := continuous_lightConeVec.measurable hs
    have hP0 : (wignerMasslessL2PVM 0).E s = indMulOp (E := ℂ) lorentzNullMeasure (lightConeVec ⁻¹' s) :=
      ContinuousLinearMap.ext fun φ => Lp.ext
        ((show (wignerMasslessL2PVM 0).E s φ =ᵐ[lorentzNullMeasure] (lightConeVec ⁻¹' s).indicator φ from
          indMulOp_coeFn (E := ℂ) hts φ).trans (indMulOp_coeFn (E := ℂ) hts φ).symm)
    rw [hP0]
    change (constMulCLM lorentzNullMeasure fiberHilbOneEquivComplex.toLinearIsometry.toContinuousLinearMap ∘L
      W.toLinearIsometry.toContinuousLinearMap) ∘L P.E s =
      indMulOp (E := ℂ) lorentzNullMeasure (lightConeVec ⁻¹' s) ∘L
        (constMulCLM lorentzNullMeasure fiberHilbOneEquivComplex.toLinearIsometry.toContinuousLinearMap ∘L
          W.toLinearIsometry.toContinuousLinearMap)
    rw [ContinuousLinearMap.comp_assoc, hW_P s hs, ← ContinuousLinearMap.comp_assoc,
      constMulCLM_comm_indMul lorentzNullMeasure fiberHilbOneEquivComplex.toLinearIsometry.toContinuousLinearMap hts,
      ContinuousLinearMap.comp_assoc]
  exact wigner_massless_pos_cyclic_exhaustiveness hirr hU_trans hU_rot hnull
    ⟨Wc.symm nullWavepacket, isPVMCyclic_of_pvm_equiv Wc hWc_P (wignerMasslessL2PVM_isPVMCyclic 0)⟩

/-! ### Section 5: Zero-Momentum Sector Exhaustiveness & Finite-Dimensional Vacuum Uniqueness -/

/-- **Zero-Momentum Orbit Exhaustiveness:** If the unique SNAG momentum PVM of a topologically
irreducible strongly continuous unitary `PoincareCover` representation `U` concentrates on
`RegimeZero = {0}`, then all spacetime translations act trivially (`U (poincareTrans a) = 1`) and
`U` factors through a topologically irreducible strongly continuous unitary `SL(2, ℂ)`
representation `ρ` (`U g = ρ g.rot`). -/
theorem wigner_zero_orbit_exhaustiveness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hzero : (snagCovariantMomentumPVM U hU_trans).E RegimeZero = 1) :
    (∀ a : Momentum, U (poincareTrans a) = 1) ∧
    ∃ ρ : SL2C →* (H →ₗᵢ[ℂ] H),
      (∀ g : PoincareCover, U g = ρ g.rot) ∧ (∀ ψ : H, Continuous fun A : SL2C => ρ A ψ) ∧
      IsUnitaryIrreducible ρ := by
  have htriv : ∀ a : Momentum, U (poincareTrans a) = 1 := fun a =>
    LinearIsometry.ext fun ψ => trans_trivial_of_concentrated_at_zero (snagCovariantMomentumPVM U hU_trans) hzero a ψ
  let rotHom : SL2C →* PoincareCover :=
    { toFun := poincareRot, map_one' := rfl
      map_mul' := fun A _ => PoincareCover.ext rfl (by change 0 = 0 + sl2Act A 0; rw [sl2Act_zero, add_zero]) }
  let ρ : SL2C →* (H →ₗᵢ[ℂ] H) := U.comp rotHom
  have hfac : ∀ g : PoincareCover, U g = ρ g.rot := fun g => by
    conv_lhs => rw [poincare_decomp g, map_mul]
    rw [htriv g.trans, one_mul]; rfl
  exact ⟨htriv, ρ, hfac, hU_rot,
    ⟨hirr.1, fun K hKcl hKinv => hirr.2 K hKcl fun g ψ hψ => by rw [hfac g]; exact hKinv g.rot ψ hψ⟩⟩

/-- **Finite-Dimensional Zero-Momentum Vacuum Uniqueness:** Every finite-dimensional topologically
irreducible strongly continuous unitary `PoincareCover` representation concentrated at zero momentum
is unitarily equivalent to the 1D trivial vacuum representation `wignerZeroTrivialRep` on `ℂ`. -/
theorem wigner_zero_orbit_finiteDimensional_equiv_trivial
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (hzero : (snagCovariantMomentumPVM U hU_trans).E RegimeZero = 1) :
    Nonempty { W : H ≃ₗᵢ[ℂ] ℂ // ∀ g ψ, W (U g ψ) = wignerZeroTrivialRep g (W ψ) } := by
  obtain ⟨_, ρ, hfac, hρ_cont, _⟩ := wigner_zero_orbit_exhaustiveness hirr hU_trans hU_rot hzero
  have hU_one : ∀ g : PoincareCover, U g = 1 := fun g => by
    rw [hfac g]; exact sl2c_finite_dim_unitary_trivial ρ hρ_cont g.rot
  have : Nontrivial H := hirr.1; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let e : H := (((‖v₀‖ : ℝ)⁻¹ : ℝ) : ℂ) • v₀
  have he_norm : ‖e‖ = 1 := by
    simp only [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)
  have he_ne : e ≠ 0 := fun h0 => by rw [h0, norm_zero] at he_norm; exact zero_ne_one he_norm
  have he_inner : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he_norm]; norm_num
  let K : Submodule ℂ H := Submodule.span ℂ ({e} : Set H)
  have hK_top : K = ⊤ := (hirr.2 K (Submodule.closed_of_finiteDimensional K) fun g ψ hψ => by
    rw [hU_one g]; exact hψ).resolve_left fun hbot =>
      he_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton e)))
  have hdecomp (v : H) : ⟪e, v⟫_ℂ • e = v := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hK_top ▸ trivial : v ∈ K)
    rw [inner_smul_right, he_inner, mul_one]
  let W : H ≃ₗᵢ[ℂ] ℂ :=
    { toLinearEquiv :=
        { toFun := fun v => ⟪e, v⟫_ℂ, invFun := fun z => z • e
          map_add' := fun u v => inner_add_right e u v, map_smul' := fun c v => inner_smul_right e v c
          left_inv := hdecomp
          right_inv := fun z => by dsimp only; rw [inner_smul_right, he_inner, mul_one] }
      norm_map' := fun v => by
        calc ‖⟪e, v⟫_ℂ‖ = ‖⟪e, v⟫_ℂ‖ * ‖e‖ := by rw [he_norm, mul_one]
          _ = ‖⟪e, v⟫_ℂ • e‖ := (norm_smul _ _).symm
          _ = ‖v‖ := by rw [hdecomp v] }
  exact ⟨⟨W, fun g ψ => by rw [hU_one g]; rfl⟩⟩

/-! ### Section 6: Master Stage 2 Wigner Exhaustiveness Theorem -/

/-- Regime-specific Stage 2 classification conclusion for a topologically irreducible strongly
continuous unitary `PoincareCover` representation `U`. -/
def WignerStage2RegimeConclusion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ) :
    WignerOrbitType → Prop
  | .futureMassive =>
      ∃ (m : ℝ) (hm : 0 < m) (j : ℕ),
        (∀ m' > 0, (snagCovariantMomentumPVM U hU_trans).E {p | minkNormSq p = m' ^ 2 ∧ 0 < p 0} = 1 → m' = m) ∧
        Nonempty (PoincareUnitaryEquiv U (wignerMassiveL2Rep hm j)) ∧
        (∀ (m' : ℝ) (hm' : 0 < m') (j' : ℕ), Nonempty (PoincareUnitaryEquiv U (wignerMassiveL2Rep hm' j')) → m' = m ∧ j' = j)
  | .futureMassless =>
      ∃ (d : ℕ∞), d ≠ 0 ∧
        Nonempty { W : H ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 lorentzNullMeasure //
          ∀ s, MeasurableSet s → W.toLinearIsometry.toContinuousLinearMap ∘L (snagCovariantMomentumPVM U hU_trans).E s =
            indMulOp (E := FiberHilb d) lorentzNullMeasure (lightConeVec ⁻¹' s) ∘L W.toLinearIsometry.toContinuousLinearMap } ∧
        (d = 1 → ∃! k : ℤ, Nonempty (PoincareUnitaryEquiv U (wignerMasslessL2Rep k)))
  | .zero =>
      (∀ a : Momentum, U (poincareTrans a) = 1) ∧
      (∃ ρ : SL2C →* (H →ₗᵢ[ℂ] H), (∀ g : PoincareCover, U g = ρ g.rot) ∧
        (∀ ψ : H, Continuous fun A : SL2C => ρ A ψ) ∧ IsUnitaryIrreducible ρ) ∧
      (FiniteDimensional ℂ H → Nonempty (PoincareUnitaryEquiv U wignerZeroTrivialRep))
  | .pastMassive =>
      ∃! m : ℝ, 0 < m ∧ (snagCovariantMomentumPVM U hU_trans).E (momentumOrbit (massiveRep (-m))) = 1
  | .pastMassless =>
      (snagCovariantMomentumPVM U hU_trans).E (momentumOrbit (-masslessRep)) = 1
  | .tachyonic =>
      ∃! μ : ℝ, 0 < μ ∧ (snagCovariantMomentumPVM U hU_trans).E (momentumOrbit (tachyonicRep μ)) = 1

/-- **Master Wigner Stage 2 Exhaustiveness Theorem:** For any separable complex Hilbert space `H`
and topologically irreducible strongly continuous unitary `U : PoincareCover →* (H →ₗᵢ[ℂ] H)`:
1. `U` admits a unique covariant momentum PVM `P = snagCovariantMomentumPVM U hU_trans`;
2. `P` concentrates on a unique canonical `SL(2, ℂ)` orbit `momentumOrbit p₀` (`orbitRep p₀ = p₀`);
3. `P` concentrates on a unique `WignerOrbitType` regime `t` carrying `WignerStage2RegimeConclusion`:
   - `futureMassive`: unconditional all-spins equivalence to `wignerMassiveL2Rep hm j` for globally
     unique `(m, j)` (`m > 0`, spin `j / 2`);
   - `futureMassless`: constant-rank direct-integral model of rank `d : ℕ∞` (`d ≠ 0`), with
     unconditional unique finite-helicity equivalence `wignerMasslessL2Rep k` when `d = 1`
     (`d > 1` no-go and continuous-spin classification proved in `MasslessFullExhaustiveness.lean`);
   - `zero`: trivial translations and irreducible `SL(2, ℂ)` factorization, with equivalence to
     `wignerZeroTrivialRep` when `FiniteDimensional ℂ H` (infinite-dimensional `SL(2, ℂ)`
     classified in `HarishChandraBridge/HarishChandraBridgeMaster.lean`);
   - `pastMassive / pastMassless / tachyonic`: exact single-orbit concentration (past-energy
     sectors classified in `MasslessFullExhaustiveness.lean`, `SU(1, 1)` classified in
     `HarishChandraBridge/HarishChandraBridgeMaster.lean`, and spacelike Mackey induction proved in
     `TachyonicMackey/TachyonicMackeyMaster.lean`). -/
theorem wigner_stage2_master_exhaustiveness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (hirr : IsTopologicallyIrreducible U)
    (hU_trans : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hU_rot : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ) :
    let P := snagCovariantMomentumPVM U hU_trans
    (∀ P' : CovariantMomentumPVM U, ∀ {s : Set Momentum}, MeasurableSet s → P'.E s = P.E s) ∧
    (∃! p₀ : Momentum, orbitRep p₀ = p₀ ∧ P.E (momentumOrbit p₀) = 1) ∧
    (∃! t : WignerOrbitType, P.E (wignerRegime t) = 1 ∧
      (∀ t' : WignerOrbitType, t' ≠ t → P.E (wignerRegime t') = 0) ∧
      WignerStage2RegimeConclusion U hU_trans t) := by
  let P := snagCovariantMomentumPVM U hU_trans
  obtain ⟨horb, ⟨t, ⟨ht1, ht0⟩, ht_uniq⟩⟩ := wigner_snag_single_orbit_concentration hirr hU_trans
  refine ⟨fun P' {_} hs => covariantMomentumPVM_unique P' P hs, horb, t, ⟨ht1, ht0, ?_⟩,
    fun t' ⟨ht'1, ht'0, _⟩ => ht_uniq t' ⟨ht'1, ht'0⟩⟩
  cases t with
  | futureMassive =>
    obtain ⟨m, hm, j, hm_uniq, ⟨⟨W, hW_sys⟩⟩, hglob⟩ := wigner_massive_pos_exhaustiveness_system hirr hU_trans hU_rot ht1
    exact ⟨m, hm, j, hm_uniq, ⟨⟨W, isSystemEquiv_intertwine hW_sys⟩⟩, hglob⟩
  | futureMassless =>
    obtain ⟨d, hd, W, _, _, _, hW_P, _, _, _, _, hd1⟩ := wigner_massless_pos_direct_integral hirr hU_trans hU_rot ht1
    exact ⟨d, hd, ⟨⟨W, hW_P⟩⟩, hd1⟩
  | zero =>
    obtain ⟨htriv, ρ, hfac, hρ_cont, hirr_ρ⟩ := wigner_zero_orbit_exhaustiveness hirr hU_trans hU_rot ht1
    exact ⟨htriv, ⟨ρ, hfac, hρ_cont, hirr_ρ⟩, fun _ => wigner_zero_orbit_finiteDimensional_equiv_trivial hirr hU_trans hU_rot ht1⟩
  | pastMassive =>
    obtain ⟨m, ⟨hm, hm1⟩, huniq⟩ := pvm_massiveNeg_unique_mass P hirr ht1
    exact ⟨m, ⟨hm, by rwa [momentumOrbit_massiveRep_neg hm]⟩,
      fun m' ⟨hm', hm'1⟩ => huniq m' ⟨hm', by rwa [momentumOrbit_massiveRep_neg hm'] at hm'1⟩⟩
  | pastMassless =>
    change P.E (momentumOrbit (-masslessRep)) = 1; rwa [momentumOrbit_neg_masslessRep]
  | tachyonic =>
    obtain ⟨μ, ⟨hμ, hμ1⟩, huniq⟩ := pvm_tachyonic_unique_mass P hirr ht1
    exact ⟨μ, ⟨hμ, by rwa [momentumOrbit_tachyonicRep hμ]⟩,
      fun μ' ⟨hμ', hμ'1⟩ => huniq μ' ⟨hμ', by rwa [momentumOrbit_tachyonicRep hμ'] at hμ'1⟩⟩

/-! ### Section 7: Concrete Non-Vacuity Sanity Checks -/

/-- **Concrete Sanity Check (Massive, All Spins):** Instantiates `wigner_massive_pos_exhaustiveness`
directly on `wignerMassiveL2Rep hm j` (`m > 0`, `j : ℕ`) and verifies `(m, j)` recovery. -/
theorem wigner_massive_pos_exhaustiveness_sanity {m : ℝ} (hm : 0 < m) (j : ℕ) :
    ∃ (m' : ℝ) (hm' : 0 < m'), m' = m ∧
      (∃! k : ℕ, Nonempty { W : WignerMassiveL2 m j ≃ₗᵢ[ℂ] WignerMassiveL2 m' k //
        ∀ g ψ, W (wignerMassiveL2Rep hm j g ψ) = wignerMassiveL2Rep hm' k g (W ψ) }) ∧
      Nonempty { W : WignerMassiveL2 m j ≃ₗᵢ[ℂ] WignerMassiveL2 m j //
        ∀ g ψ, W (wignerMassiveL2Rep hm j g ψ) = wignerMassiveL2Rep hm j g (W ψ) } := by
  have : SeparableSpace (WignerMassiveL2 m j) := wignerMassiveL2_separable m j
  let htrans := fun ψ => (wignerMassiveL2Rep_continuous hm j ψ).comp continuous_poincareTrans
  have hpos : (snagCovariantMomentumPVM (wignerMassiveL2Rep hm j) htrans).E RegimeMassivePos = 1 :=
    (snagCovariantMomentumPVM_massive_eq hm j (measurableSet_wignerRegime .futureMassive)).trans
      (pvm_mono_one (wignerMassiveL2PVM hm j) (measurableSet_momentumOrbit (massiveRep m))
        (measurableSet_wignerRegime .futureMassive)
        (fun p hp => by rw [momentumOrbit_massiveRep_pos hm] at hp; exact ⟨by rw [hp.1]; positivity, hp.2⟩)
        (wignerMassiveL2PVM_orbit hm j))
  obtain ⟨m', hm', hm'_uniq, hspin⟩ :=
    wigner_massive_pos_exhaustiveness (wignerMassiveL2_isTopologicallyIrreducible hm j)
      htrans (wignerMassiveL2Rep_boost_continuous hm j) hpos
  have hm_eq : m = m' := hm'_uniq m hm <|
    (snagCovariantMomentumPVM_massive_eq hm j (by
      rw [← momentumOrbit_massiveRep_pos hm]; exact measurableSet_momentumOrbit _)).trans
      (by rw [← momentumOrbit_massiveRep_pos hm]; exact wignerMassiveL2PVM_orbit hm j)
  exact ⟨m', hm', hm_eq.symm, hspin, ⟨⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩⟩⟩

/-- **Concrete Sanity Check (Massless Cyclic Helicity):** Instantiates
`wigner_massless_pos_cyclic_exhaustiveness` directly on `wignerMasslessL2Rep k` (`k : ℤ`). -/
theorem wigner_massless_pos_cyclic_exhaustiveness_sanity (k : ℤ) :
    (∃! j : ℤ, Nonempty { W : WignerMasslessL2 ≃ₗᵢ[ℂ] WignerMasslessL2 //
      ∀ g ψ, W (wignerMasslessL2Rep k g ψ) = wignerMasslessL2Rep j g (W ψ) }) ∧
    Nonempty { W : WignerMasslessL2 ≃ₗᵢ[ℂ] WignerMasslessL2 //
      ∀ g ψ, W (wignerMasslessL2Rep k g ψ) = wignerMasslessL2Rep k g (W ψ) } := by
  let htrans := fun ψ => (wignerMasslessL2Rep_continuous k ψ).comp continuous_poincareTrans
  have hnull : (snagCovariantMomentumPVM (wignerMasslessL2Rep k) htrans).E RegimeMasslessPos = 1 :=
    (snagCovariantMomentumPVM_massless_eq k (measurableSet_wignerRegime .futureMassless)).trans
      (by change (wignerMasslessL2PVM k).E RegimeMasslessPos = 1; rw [← momentumOrbit_masslessRep]; exact wignerMasslessL2PVM_orbit k)
  have hcyc : IsPVMCyclic (snagCovariantMomentumPVM (wignerMasslessL2Rep k) htrans).toMomentumPVM nullWavepacket := by
    have hEq : (fun s : {s : Set Momentum // MeasurableSet s} =>
        (snagCovariantMomentumPVM (wignerMasslessL2Rep k) htrans).E s.1 nullWavepacket) =
        fun s : {s : Set Momentum // MeasurableSet s} => (wignerMasslessL2PVM k).E s.1 nullWavepacket :=
      funext fun s => congr_arg (fun L : WignerMasslessL2 →L[ℂ] WignerMasslessL2 => L nullWavepacket)
        (snagCovariantMomentumPVM_massless_eq k s.2)
    simpa only [IsPVMCyclic, hEq] using wignerMasslessL2PVM_isPVMCyclic k
  exact ⟨wigner_massless_pos_cyclic_exhaustiveness (wignerMasslessL2_isTopologicallyIrreducible k)
    htrans (wignerMasslessL2Rep_boost_continuous k) hnull ⟨nullWavepacket, hcyc⟩,
    ⟨⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩⟩⟩

private def wignerZeroTrivialPVM : CovariantMomentumPVM wignerZeroTrivialRep :=
  let base : MomentumPVM ℂ :=
    { E := fun s => open Classical in if (0 : Momentum) ∈ s then 1 else 0
      idem := fun _ => ContinuousLinearMap.ext fun z => by classical split_ifs <;> simp
      selfAdj := fun _ => by classical split_ifs <;> [exact ContinuousLinearMap.adjoint_id; exact map_zero ContinuousLinearMap.adjoint]
      univ := by classical simp
      empty := by classical simp
      inter := fun {s t} _ _ => ContinuousLinearMap.ext fun z => by
        classical by_cases h1 : (0 : Momentum) ∈ s <;> by_cases h2 : (0 : Momentum) ∈ t <;> simp [h1, h2]
      sUnion_hasSum := fun f _ hd z => by
        classical
        by_cases h0 : (0 : Momentum) ∈ ⋃ n, f n
        · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp h0; rw [if_pos h0]
          have hterm (n : ℕ) : (if (0 : Momentum) ∈ f n then (1 : ℂ →L[ℂ] ℂ) else 0) z = if n = n₀ then z else 0 := by
            by_cases hn : n = n₀
            · subst hn; simp [hn₀]
            · simp [hn, show (0 : Momentum) ∉ f n from fun h => Set.disjoint_left.mp (hd hn) h hn₀]
          simp_rw [hterm]; exact hasSum_ite_eq n₀ z
        · rw [if_neg h0]
          have hterm (n : ℕ) : (if (0 : Momentum) ∈ f n then (1 : ℂ →L[ℂ] ℂ) else 0) z = 0 := by
            rw [if_neg fun h => h0 (Set.mem_iUnion.mpr ⟨n, h⟩)]; rfl
          simp_rw [hterm]; exact hasSum_zero }
  { toMomentumPVM := base
    comm_trans := fun _ _ => rfl
    covariant := fun A {s} _ => ContinuousLinearMap.ext fun z => by
      classical
      have h0 : (0 : Momentum) ∈ sl2Act A '' s ↔ (0 : Momentum) ∈ s := by
        rw [sl2Act_image_eq_preimage, Set.mem_preimage, sl2Act_zero]
      change (if (0 : Momentum) ∈ s then (1 : ℂ →L[ℂ] ℂ) else 0) z =
        (if (0 : Momentum) ∈ sl2Act A '' s then (1 : ℂ →L[ℂ] ℂ) else 0) z; simp [h0]
    trans_spectral := fun a z => by
      have hμ : base.spectralMeasure z = ENNReal.ofReal (‖z‖ ^ 2) • Measure.dirac 0 := Measure.ext fun s hs => by
        classical
        rw [base.spectralMeasure_apply z hs, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
        change ENNReal.ofReal (‖(if (0 : Momentum) ∈ s then (1 : ℂ →L[ℂ] ℂ) else 0) z‖ ^ 2) = _
        by_cases h0 : (0 : Momentum) ∈ s <;> simp [h0]
      change ⟪z, z⟫_ℂ = _
      rw [hμ, integral_smul_measure, integral_dirac, minkDot_comm, minkDot_zero_left]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, ENNReal.toReal_ofReal (sq_nonneg _),
        Complex.real_smul, mul_one, inner_self_eq_norm_sq_to_K]; norm_cast }

/-- **Concrete Sanity Check (Zero-Momentum Finite-Dimensional Vacuum):** Instantiates
`wigner_zero_orbit_finiteDimensional_equiv_trivial` directly on `wignerZeroTrivialRep` on `ℂ`. -/
theorem wigner_zero_orbit_finiteDimensional_sanity :
    Nonempty { W : ℂ ≃ₗᵢ[ℂ] ℂ // ∀ g ψ, W (wignerZeroTrivialRep g ψ) = wignerZeroTrivialRep g (W ψ) } := by
  have hirr : IsTopologicallyIrreducible wignerZeroTrivialRep :=
    ⟨inferInstance, fun K _ _ => by
      by_cases h : ∃ z ∈ K, z ≠ 0
      · obtain ⟨z, hzK, hz0⟩ := h
        right; exact eq_top_iff.mpr fun w _ => by
          simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz0] using K.smul_mem (w * z⁻¹) hzK
      · left; push Not at h; exact eq_bot_iff.mpr fun w hw => h w hw⟩
  have htriv : ∀ ψ : ℂ, Continuous fun a : Momentum => wignerZeroTrivialRep (poincareTrans a) ψ := fun _ => continuous_const
  have hzero : (snagCovariantMomentumPVM wignerZeroTrivialRep htriv).E RegimeZero = 1 :=
    (covariantMomentumPVM_unique (snagCovariantMomentumPVM wignerZeroTrivialRep htriv)
      wignerZeroTrivialPVM (measurableSet_wignerRegime .zero)).trans
      (by classical simp [wignerZeroTrivialPVM, wignerRegime, RegimeZero])
  exact wigner_zero_orbit_finiteDimensional_equiv_trivial hirr htriv (fun _ => continuous_const) hzero

end
end SymmetryPhysics.Spacetime.Wigner