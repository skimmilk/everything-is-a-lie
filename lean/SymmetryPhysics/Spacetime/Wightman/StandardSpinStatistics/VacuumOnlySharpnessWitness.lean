/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.StandardSpinStatistics.StandardSpinStatisticsCore

/-!
# 1-Dimensional Vacuum-Only Sharpness Witness for `StandardWightmanField4D`

Constructs an explicit 1-dimensional vacuum-only model (`H = ℂ`, `Ω = 1`, `U = 1`, `domain = ⊤`,
`field = 0`, `fieldAdj = 0`) instantiating `StandardWightmanField4D ρ ℂ` for every spinor
representation `ρ : SpinorRep d` (including all bosonic and fermionic `generalSpinorRep n₁ n₂` and
`scalarSpinorRep`).

The SNAG forward-cone spectral condition is discharged via an explicit Dirac-at-0 covariant
momentum PVM (`trivialDiracZeroPVM`) and SNAG uniqueness (`covariantMomentumPVM_unique`).
Because this witness satisfies both `PureStarOpSpacelikeComm` and `PureStarOpSpacelikeAnticomm`,
it shows that the hypotheses of the wrong-statistics theorems are consistent and that their
conclusions (`field = 0 ∧ fieldAdj = 0 ∧ ∀ v, v ∈ ℂ ∙ Ω ∧ Module.rank ℂ H = 1`) are sharp.
-/

namespace SymmetryPhysics.Spacetime.Wightman.StandardSpinStatistics

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
open MeasureTheory Filter Topology
open scoped Classical ENNReal InnerProductSpace

noncomputable section

/-! ### Section 1: Trivial 1D Poincaré Representation and Dirac-at-0 Covariant PVM -/

/-- The trivial unitary representation of `PoincareCover` on the 1-dimensional Hilbert space `ℂ`. -/
def trivialPoincareRep1D : PoincareCover →* (ℂ →ₗᵢ[ℂ] ℂ) where
  toFun _ := LinearIsometry.id
  map_one' := rfl
  map_mul' _ _ := rfl

lemma trivialPoincareRep1D_trans_cont (ψ : ℂ) :
    Continuous fun a : Momentum => trivialPoincareRep1D (poincareTrans a) ψ :=
  continuous_const

private lemma sl2Act_zero (A : SL2C) : sl2Act A (0 : Momentum) = 0 :=
  (sl2ActCLE A).map_zero

private lemma zero_mem_image_sl2Act_iff (A : SL2C) (s : Set Momentum) :
    (0 : Momentum) ∈ sl2Act A '' s ↔ (0 : Momentum) ∈ s := by
  constructor
  · rintro ⟨x, hx, hAx⟩
    have hx0 : x = 0 := by
      have h1 : sl2Act A⁻¹ (sl2Act A x) = sl2Act A⁻¹ 0 := congr_arg (sl2Act A⁻¹) hAx
      rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one, sl2Act_zero] at h1
      exact h1
    rwa [← hx0]
  · intro h0
    exact ⟨0, h0, sl2Act_zero A⟩

private def trivialDiracZeroMomentumPVM : MomentumPVM ℂ where
  E s := if (0 : Momentum) ∈ s then (1 : ℂ →L[ℂ] ℂ) else 0
  idem := fun _ => ContinuousLinearMap.ext fun ψ => by split_ifs <;> simp
  selfAdj := fun _ => by
    split_ifs
    · exact ContinuousLinearMap.adjoint_id
    · exact map_zero (ContinuousLinearMap.adjoint (E := ℂ) (F := ℂ))
  univ := if_pos (Set.mem_univ _)
  empty := if_neg (Set.notMem_empty _)
  inter := fun {s t} _ _ => ContinuousLinearMap.ext fun ψ => by
    by_cases h1 : (0 : Momentum) ∈ s <;> by_cases h2 : (0 : Momentum) ∈ t <;> simp [h1, h2]
  sUnion_hasSum := fun f _ hd ψ => by
    by_cases h : (0 : Momentum) ∈ ⋃ n, f n
    · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp h
      have hfun : (fun n => (if (0 : Momentum) ∈ f n then (1 : ℂ →L[ℂ] ℂ) else 0) ψ) =
          fun n => if n = n₀ then ψ else 0 := by
        funext n
        by_cases hne : n = n₀
        · subst hne; simp [hn₀]
        · have hnot : (0 : Momentum) ∉ f n := fun hn =>
            Set.disjoint_left.mp (hd hne) hn hn₀
          simp [hne, hnot]
      rw [hfun, if_pos h]
      exact hasSum_ite_eq n₀ ψ
    · have hfun : (fun n => (if (0 : Momentum) ∈ f n then (1 : ℂ →L[ℂ] ℂ) else 0) ψ) =
          fun _ => (0 : ℂ) := by
        funext n
        have hnot : (0 : Momentum) ∉ f n := fun hn => h (Set.mem_iUnion.mpr ⟨n, hn⟩)
        simp [hnot]
      rw [hfun, if_neg h]
      exact hasSum_zero

private lemma trivialDiracZeroMomentumPVM_spectralMeasure (ψ : ℂ) :
    trivialDiracZeroMomentumPVM.spectralMeasure ψ =
      ENNReal.ofReal (‖ψ‖ ^ 2) • Measure.dirac (0 : Momentum) := by
  refine Measure.ext fun s hs => ?_
  rw [trivialDiracZeroMomentumPVM.spectralMeasure_apply ψ hs, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' (0 : Momentum) hs]
  dsimp only [trivialDiracZeroMomentumPVM]
  by_cases h0 : (0 : Momentum) ∈ s
  · simp [h0]
  · simp [h0]

/-- Explicit Dirac-at-0 covariant momentum PVM for `trivialPoincareRep1D`. -/
def trivialDiracZeroPVM : CovariantMomentumPVM trivialPoincareRep1D where
  toMomentumPVM := trivialDiracZeroMomentumPVM
  comm_trans := fun _ _ => ContinuousLinearMap.ext fun ψ => by
    dsimp only [trivialDiracZeroMomentumPVM, trivialPoincareRep1D]
    split_ifs <;> simp
  covariant := fun A {s} _ => ContinuousLinearMap.ext fun ψ => by
    change (trivialPoincareRep1D (poincareRot A))
      ((if (0 : Momentum) ∈ s then (1 : ℂ →L[ℂ] ℂ) else 0)
        ((trivialPoincareRep1D (poincareRot A⁻¹)) ψ)) =
      (if (0 : Momentum) ∈ sl2Act A '' s then (1 : ℂ →L[ℂ] ℂ) else 0) ψ
    rw [zero_mem_image_sl2Act_iff]
    split_ifs <;> rfl
  trans_spectral := fun a ψ => by
    rw [trivialDiracZeroMomentumPVM_spectralMeasure ψ, integral_smul_measure,
      ENNReal.toReal_ofReal (sq_nonneg ‖ψ‖), integral_dirac' _ _
        (by
          have hc : Continuous fun p : Momentum => Complex.exp (Complex.I * (minkDot a p : ℂ)) := by
            unfold minkDot; fun_prop
          exact hc.stronglyMeasurable)]
    have hdot : minkDot a (0 : Momentum) = 0 := by simp [minkDot]
    rw [hdot, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.real_smul, mul_one]
    change ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ)
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

/-- The SNAG momentum PVM of `trivialPoincareRep1D` is supported on `ClosedForwardCone`. -/
theorem trivialPoincareRep1D_spectral_condition :
    (snagCovariantMomentumPVM trivialPoincareRep1D trivialPoincareRep1D_trans_cont).E
      ClosedForwardCone = 1 := by
  rw [covariantMomentumPVM_unique _ trivialDiracZeroPVM closedForwardCone_measurable]
  have h0 : (0 : Momentum) ∈ ClosedForwardCone := ⟨le_rfl, by simp [minkNormSq_eq]⟩
  exact if_pos h0

/-! ### Section 2: 1-Dimensional Vacuum-Only `StandardWightmanField4D` Witness -/

/-- Underlying 1-dimensional vacuum-only `PureWightmanField4D` on `ℂ` with zero fields. -/
def vacuumOnlyPureWightmanField {d : ℕ} (ρ : SpinorRep d) :
    PureWightmanField4D ρ ℂ where
  U := trivialPoincareRep1D
  U_trans_cont := trivialPoincareRep1D_trans_cont
  spectral_condition := trivialPoincareRep1D_spectral_condition
  Ω := (1 : ℂ)
  Ω_norm := norm_one
  Ω_inv := fun _ => rfl
  domain := ⊤
  domain_dense := by simp [dense_univ]
  Ω_mem_domain := trivial
  domain_poincare_inv := fun _ _ _ => trivial
  field := fun _ => 0
  fieldAdj := fun _ => 0
  field_adj_inner := fun _ _ _ _ => by simp
  poincare_covariant := fun _ _ _ _ => by simp [trivialPoincareRep1D]
  field_vac_continuous := fun _ => continuous_const
  fieldAdj_vac_continuous := fun _ => continuous_const

/-- **1-Dimensional Vacuum-Only `StandardWightmanField4D` Witness:**
For any spinor representation `ρ : SpinorRep d`, equips `H = ℂ` with `Ω = 1`, trivial Poincaré
action `U = 1`, `domain = ⊤`, and identically zero field and adjoint operators `field = 0`,
`fieldAdj = 0`. -/
def vacuumOnlyStandardWightmanField {d : ℕ} (ρ : SpinorRep d) :
    StandardWightmanField4D ρ ℂ where
  toPureWightmanField4D := vacuumOnlyPureWightmanField ρ
  field_weak_continuous := fun _ φ _ => by
    change Continuous fun _ : TestFn4D => ⟪(φ : ℂ), (0 : ℂ)⟫_ℂ
    exact continuous_const
  vacuum_cyclic := by
    have htop : Submodule.span ℂ
        (localPureStarFieldMonomials (vacuumOnlyPureWightmanField ρ) Set.univ) = ⊤ := by
      refine Submodule.eq_top_iff'.mpr fun z => ?_
      have h1 : (1 : ℂ) ∈ Submodule.span ℂ
          (localPureStarFieldMonomials (vacuumOnlyPureWightmanField ρ) Set.univ) :=
        Submodule.subset_span ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl⟩
      simpa only [smul_eq_mul, mul_one] using Submodule.smul_mem _ z h1
    rw [htop]
    simp [dense_univ]

/-- The 1D vacuum-only witness satisfies all-pair spacelike commutativity. -/
theorem vacuumOnlyStandardWightmanField_comm {d : ℕ} (ρ : SpinorRep d) :
    PureStarOpSpacelikeComm (vacuumOnlyStandardWightmanField ρ).toPureWightmanField4D := by
  intro b₁ b₂ α β f g _ ψ
  cases b₁ <;> cases b₂ <;> exact sub_self (0 : (vacuumOnlyStandardWightmanField ρ).domain)

/-- The 1D vacuum-only witness satisfies all-pair spacelike anticommutativity. -/
theorem vacuumOnlyStandardWightmanField_anticomm {d : ℕ} (ρ : SpinorRep d) :
    PureStarOpSpacelikeAnticomm (vacuumOnlyStandardWightmanField ρ).toPureWightmanField4D := by
  intro b₁ b₂ α β f g _ ψ
  cases b₁ <;> cases b₂ <;> exact add_zero (0 : (vacuumOnlyStandardWightmanField ρ).domain)

/-- **Sharpness Witness for Operator-Level 4D Spin–Statistics:**
For every holomorphic spinor representation `ρ : SpinorRep d` (both bosonic and fermionic),
`vacuumOnlyStandardWightmanField ρ` is a valid `StandardWightmanField4D ρ ℂ` satisfying both
`PureStarOpSpacelikeComm` and `PureStarOpSpacelikeAnticomm`, with identically zero fields and
`Module.rank ℂ ℂ = 1`. Thus `field = 0 ∧ fieldAdj = 0 ∧ Module.rank ℂ H = 1` is sharp and cannot
be strengthened to `False` without assuming non-triviality. -/
theorem standardWightman_spin_statistics_sharpness_witness {d : ℕ} (ρ : SpinorRep d)
    (_hρ : IsHolomorphicSpinorRep ρ) :
    ∃ F : StandardWightmanField4D ρ ℂ,
      PureStarOpSpacelikeComm F.toPureWightmanField4D ∧
      PureStarOpSpacelikeAnticomm F.toPureWightmanField4D ∧
      (∀ (α : Fin d) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0) ∧
      Module.rank ℂ ℂ = 1 :=
  ⟨vacuumOnlyStandardWightmanField ρ,
   vacuumOnlyStandardWightmanField_comm ρ,
   vacuumOnlyStandardWightmanField_anticomm ρ,
   fun _ _ => ⟨rfl, rfl⟩,
   Module.rank_self ℂ⟩

/-- Sharpness witness for every `(j₁, j₂)` spinor representation `generalSpinorRep n₁ n₂`. -/
theorem standardWightman_spin_statistics_general_sharpness (n₁ n₂ : ℕ) :
    ∃ F : StandardWightmanField4D (generalSpinorRep n₁ n₂) ℂ,
      PureStarOpSpacelikeComm F.toPureWightmanField4D ∧
      PureStarOpSpacelikeAnticomm F.toPureWightmanField4D ∧
      (∀ (α : Fin (2 ^ n₁ * 2 ^ n₂)) (f : TestFn4D), F.field α f = 0 ∧ F.fieldAdj α f = 0) ∧
      Module.rank ℂ ℂ = 1 :=
  standardWightman_spin_statistics_sharpness_witness (generalSpinorRep n₁ n₂)
    (isHolomorphicSpinorRep_general n₁ n₂)

end
end SymmetryPhysics.Spacetime.Wightman.StandardSpinStatistics
