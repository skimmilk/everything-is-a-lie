/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT.GeneralCPTOperator

/-!
# Unconditional General-Spinor Operator-Level Dynamical CPT Master Theorem & Free-Field Witnesses

Assembles the unconditional operator-level Dynamical CPT theorem directly from
`StandardWightmanField4D ρ H` + `IsHolomorphicSpinorRep ρ` + `RightStatisticsLocality F` (zero
spectral-measure, density, growth, or extended-tube axioms) and instantiates it on both 4D free
massive Klein–Gordon (`scalarSpinorRep`, `Θ² = 1`) and 4D free massive Dirac (`diracSpinorRep4D`,
`Θ² = (-1)^F`):

1. **Unconditional General-Spinor Dynamical CPT (`unconditional_general_spinor_dynamical_cpt`):**
   Delivers the antiunitary operator `Θ := generalCptOp F hρ hloc : H ≃ₗᵢ⋆[ℂ] H` proving:
   - antiunitarity `⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ`;
   - vacuum invariance `Θ F.Ω = F.Ω`;
   - Poincaré CPT covariance `Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)`;
   - exact mixed field/adjoint CPT transformation on every Borchers word vector with explicit
     spinor matrix `cptSpinorMatrix ρ b = cptPhaseScalar ρ • slotHoloRep ρ (!b) (-1, 1)`;
   - exact square law `Θ² = 1` for `Even ρ.parity` and `Θ² = (-1)^F` on every Borchers word for
     `Odd ρ.parity`.
2. **Free Massive Klein–Gordon Instantiation (`freeScalar_general_dynamical_cpt_instantiation`):**
   Direct instantiation on `freeScalarStandardWightmanField hm` (`m > 0`) with explicit non-zero
   1-particle state witness `ψ ≠ 0` obeying `Θ (Θ ψ) = ψ`.
3. **Free Massive Dirac Instantiation (`freeDirac_general_dynamical_cpt_instantiation`):**
   Direct instantiation on `freeDiracStandardWightmanField hm` (`m > 0`) with explicit non-zero
   1-particle state witness `ψ ≠ 0` obeying `Θ (Θ ψ) = -ψ`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

/-! ### Section 1: Unconditional General-Spinor Operator-Level Dynamical CPT Master Theorem -/

/-- **Unconditional General-Spinor Operator-Level Dynamical CPT Theorem:**
For EVERY `F : StandardWightmanField4D ρ H` transforming in an arbitrary holomorphic finite-
dimensional spinor representation `ρ : SpinorRep d` (`IsHolomorphicSpinorRep ρ`) and obeying
right-statistics all-pair operator locality (`RightStatisticsLocality F`), the antiunitary CPT
operator `Θ := generalCptOp F hρ hloc : H ≃ₗᵢ⋆[ℂ] H` satisfies:
1. Antiunitarity: `∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ`;
2. Vacuum invariance: `Θ F.Ω = F.Ω`;
3. Poincaré CPT covariance: `∀ g ψ, Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)`;
4. Exact field and adjoint CPT transformation on every Borchers word vector `evalPureStarWord F w`
   with explicit spinor matrix `cptSpinorMatrix ρ b = cptPhaseScalar ρ • slotHoloRep ρ (!b) (-1, 1)`;
5. Exact square law: `Θ (Θ ψ) = ψ` for `Even ρ.parity`, and
   `Θ (Θ (evalPureStarWord F w)) = ((-1 : ℂ) ^ w.length) • evalPureStarWord F w` (`Θ² = (-1)^F`)
   for `Odd ρ.parity`. -/
theorem unconditional_general_spinor_dynamical_cpt {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : RightStatisticsLocality F) :
    let Θ : H ≃ₗᵢ⋆[ℂ] H := generalCptOp F hρ hloc
    (∀ ψ χ : H, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
    Θ F.Ω = F.Ω ∧
    (∀ (g : PoincareCover) (ψ : H), Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
    (∀ (b : Bool) (α : Fin d) (f : TestFn4D) (w : BorchersWord d),
      ∃ hmem : Θ (evalPureStarWord F.toPureWightmanField4D w : H) ∈ F.domain,
        Θ (pureFieldOrAdj F.toPureWightmanField4D b α f
            (evalPureStarWord F.toPureWightmanField4D w) : H) =
          ∑ β : Fin d, cptSpinorMatrix ρ b α β •
            (pureFieldOrAdj F.toPureWightmanField4D (!b) β (cptTestFn f)
              ⟨Θ (evalPureStarWord F.toPureWightmanField4D w : H), hmem⟩ : H)) ∧
    (Even ρ.parity → ∀ ψ : H, Θ (Θ ψ) = ψ) ∧
    (Odd ρ.parity → ∀ w : BorchersWord d,
      Θ (Θ (evalPureStarWord F.toPureWightmanField4D w : H)) =
        ((-1 : ℂ) ^ w.length) • (evalPureStarWord F.toPureWightmanField4D w : H)) := by
  intro Θ
  have hde : DenseRange (pureBorchersSubmodule F.toPureWightmanField4D).subtypeL := by
    simpa [DenseRange, Submodule.coe_subtypeL, Subtype.range_coe] using dense_pureBorchersSubmodule F
  refine ⟨fun ψ χ => antiunitary_inner Θ ψ χ, ?_, fun g ψ => generalCptOp_poincare F hρ hloc g ψ,
    fun b α f w => ?_, fun hev ψ => ?_, fun hodd w => ?_⟩
  · change generalCptCLM F hρ hloc (evalPureStarWord F.toPureWightmanField4D [] : H) = F.Ω
    rw [generalCptCLM_evalPureStarWord]; rfl
  · have hmem : Θ (evalPureStarWord F.toPureWightmanField4D w : H) ∈ F.domain := by
      rw [generalCptOp_apply, generalCptCLM_evalPureStarWord]
      exact (pureCptWordEval F.toPureWightmanField4D w).2
    refine ⟨hmem, ?_⟩
    have hdom : (⟨Θ (evalPureStarWord F.toPureWightmanField4D w : H), hmem⟩ : F.domain) =
        pureCptWordEval F.toPureWightmanField4D w :=
      Subtype.ext (generalCptCLM_evalPureStarWord F hρ hloc w)
    rw [hdom, generalCptOp_apply]
    simpa [evalPureStarWord, pureCptWordEval, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      generalCptCLM_evalPureStarWord F hρ hloc ((b, α, f) :: w)
  · refine hde.induction_on ψ
      (isClosed_eq (Θ.continuous.comp Θ.continuous) continuous_id) fun u => ?_
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp
      (v := fun w : BorchersWord d => (evalPureStarWord F.toPureWightmanField4D w : H))).mp u.2
    change generalCptCLM F hρ hloc (generalCptCLM F hρ hloc u.1) = u.1
    rw [← hc, map_finsuppSum, map_finsuppSum]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only
    rw [map_smulₛₗ, map_smulₛₗ, starRingEnd_self_apply, generalCptCLM_sq_word F hρ hloc w,
      (hev.mul_right w.length).neg_one_pow, one_smul]
  · change generalCptCLM F hρ hloc (generalCptCLM F hρ hloc (evalPureStarWord F.toPureWightmanField4D w : H)) = _
    rw [generalCptCLM_sq_word F hρ hloc w, pow_mul, hodd.neg_one_pow]

/-! ### Section 2: Concrete Non-Vacuous Instantiations on Free Scalar and Free Dirac (`m > 0`) -/

/-- The 4D Dirac spinor representation `(1/2, 0) ⊕ (0, 1/2)` is holomorphic on `SL(2, ℂ)²`. -/
theorem isHolomorphicSpinorRep_dirac4D : IsHolomorphicSpinorRep diracSpinorRep4D := by
  refine ⟨fun u v => block4 (mat2OfVec u) 0 0 (mat2OfVec v), fun i j => ?_, fun A B => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp only [block4, mat2OfVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.zero_apply] <;>
      first
      | exact differentiable_const _
      | exact (differentiable_apply _).comp (ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) (Fin 4 → ℂ)).differentiable
      | exact (differentiable_apply _).comp (ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) (Fin 4 → ℂ)).differentiable
  · change block4 A.1 0 0 B.1 = block4 (mat2OfVec (vecOfMat2 A.1)) 0 0 (mat2OfVec (vecOfMat2 B.1))
    rw [mat2OfVec_vecOfMat2, mat2OfVec_vecOfMat2]

private lemma instantiate_even_cpt {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hev : Even ρ.parity) (hcomm : PureStarOpSpacelikeComm F.toPureWightmanField4D)
    (α₀ : Fin d) (f₀ : TestFn4D)
    (hpos : 0 < ‖(F.field α₀ f₀ ⟨F.Ω, F.Ω_mem_domain⟩ : H)‖) :
    ∃ Θ : H ≃ₗᵢ⋆[ℂ] H,
      (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
      Θ F.Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : H), Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
      (∀ (b : Bool) (α : Fin d) (f : TestFn4D) (w : BorchersWord d),
        ∃ hmem : Θ (evalPureStarWord F.toPureWightmanField4D w : H) ∈ F.domain,
          Θ (pureFieldOrAdj F.toPureWightmanField4D b α f
              (evalPureStarWord F.toPureWightmanField4D w) : H) =
            ∑ β : Fin d, cptSpinorMatrix ρ b α β •
              (pureFieldOrAdj F.toPureWightmanField4D (!b) β (cptTestFn f)
                ⟨Θ (evalPureStarWord F.toPureWightmanField4D w : H), hmem⟩ : H)) ∧
      (∀ ψ : H, Θ (Θ ψ) = ψ) ∧
      (∃ ψ : H, ψ ≠ 0 ∧ Θ (Θ ψ) = ψ) := by
  have hloc : RightStatisticsLocality F :=
    ⟨fun _ => hcomm, fun hodd => absurd hev (Nat.not_even_iff_odd.mpr hodd)⟩
  have hmst := unconditional_general_spinor_dynamical_cpt F hρ hloc
  have hsq := hmst.2.2.2.2.1 hev
  exact ⟨generalCptOp F hρ hloc, hmst.1, hmst.2.1, hmst.2.2.1, hmst.2.2.2.1, hsq,
    ⟨(F.field α₀ f₀ ⟨F.Ω, F.Ω_mem_domain⟩ : H), norm_pos_iff.mp hpos, hsq _⟩⟩

private lemma instantiate_odd_cpt {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hodd : Odd ρ.parity) (hanti : PureStarOpSpacelikeAnticomm F.toPureWightmanField4D)
    (α₀ : Fin d) (f₀ : TestFn4D)
    (hpos : 0 < ‖(F.field α₀ f₀ ⟨F.Ω, F.Ω_mem_domain⟩ : H)‖) :
    ∃ Θ : H ≃ₗᵢ⋆[ℂ] H,
      (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
      Θ F.Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : H), Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
      (∀ (b : Bool) (α : Fin d) (f : TestFn4D) (w : BorchersWord d),
        ∃ hmem : Θ (evalPureStarWord F.toPureWightmanField4D w : H) ∈ F.domain,
          Θ (pureFieldOrAdj F.toPureWightmanField4D b α f
              (evalPureStarWord F.toPureWightmanField4D w) : H) =
            ∑ β : Fin d, cptSpinorMatrix ρ b α β •
              (pureFieldOrAdj F.toPureWightmanField4D (!b) β (cptTestFn f)
                ⟨Θ (evalPureStarWord F.toPureWightmanField4D w : H), hmem⟩ : H)) ∧
      (∀ w : BorchersWord d,
        Θ (Θ (evalPureStarWord F.toPureWightmanField4D w : H)) =
          ((-1 : ℂ) ^ w.length) • (evalPureStarWord F.toPureWightmanField4D w : H)) ∧
      (∃ ψ : H, ψ ≠ 0 ∧ Θ (Θ ψ) = -ψ) := by
  have hloc : RightStatisticsLocality F :=
    ⟨fun hev => absurd hev (Nat.not_even_iff_odd.mpr hodd), fun _ => hanti⟩
  have hmst := unconditional_general_spinor_dynamical_cpt F hρ hloc
  have hsq := hmst.2.2.2.2.2 hodd
  let w₁ : BorchersWord d := [(false, α₀, f₀)]
  have hψ₁_sq : generalCptOp F hρ hloc
      (generalCptOp F hρ hloc (evalPureStarWord F.toPureWightmanField4D w₁ : H)) =
        -(evalPureStarWord F.toPureWightmanField4D w₁ : H) := by
    simpa [w₁] using hsq w₁
  exact ⟨generalCptOp F hρ hloc, hmst.1, hmst.2.1, hmst.2.2.1, hmst.2.2.2.1, hsq,
    ⟨(evalPureStarWord F.toPureWightmanField4D w₁ : H), norm_pos_iff.mp hpos, hψ₁_sq⟩⟩

/-- **Concrete Bosonic Instantiation — 4D Free Massive Klein–Gordon (`m > 0`, `Even parity`, `Θ² = 1`):**
Directly instantiates `unconditional_general_spinor_dynamical_cpt` on
`freeScalarStandardWightmanField hm` with an explicit non-zero 1-particle state witness `ψ ≠ 0`
obeying `Θ (Θ ψ) = ψ`. -/
theorem freeScalar_general_dynamical_cpt_instantiation {m : ℝ} (hm : 0 < m) :
    let F := freeScalarStandardWightmanField hm
    ∃ Θ : BosonicFockHilbert m ≃ₗᵢ⋆[ℂ] BosonicFockHilbert m,
      (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
      Θ F.Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : BosonicFockHilbert m),
        Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
      (∀ (b : Bool) (α : Fin 1) (f : TestFn4D) (w : BorchersWord 1),
        ∃ hmem : Θ (evalPureStarWord F.toPureWightmanField4D w : BosonicFockHilbert m) ∈ F.domain,
          Θ (pureFieldOrAdj F.toPureWightmanField4D b α f
              (evalPureStarWord F.toPureWightmanField4D w) : BosonicFockHilbert m) =
            ∑ β : Fin 1, cptSpinorMatrix scalarSpinorRep b α β •
              (pureFieldOrAdj F.toPureWightmanField4D (!b) β (cptTestFn f)
                ⟨Θ (evalPureStarWord F.toPureWightmanField4D w : BosonicFockHilbert m), hmem⟩ :
                BosonicFockHilbert m)) ∧
      (∀ ψ : BosonicFockHilbert m, Θ (Θ ψ) = ψ) ∧
      (∃ ψ : BosonicFockHilbert m, ψ ≠ 0 ∧ Θ (Θ ψ) = ψ) :=
  (freeScalarPureWightmanField_nontrivial hm).elim fun f₀ hpos =>
    instantiate_even_cpt (freeScalarStandardWightmanField hm) isHolomorphicSpinorRep_scalar
      ⟨0, rfl⟩ (freeScalarPureWightmanField_star_comm hm) 0 f₀ hpos

/-- **Concrete Fermionic Instantiation — 4D Free Massive Dirac (`m > 0`, `Odd parity`, `Θ² = (-1)^F`):**
Directly instantiates `unconditional_general_spinor_dynamical_cpt` on
`freeDiracStandardWightmanField hm` with an explicit non-zero 1-particle state witness `ψ ≠ 0`
obeying `Θ (Θ ψ) = -ψ`. -/
theorem freeDirac_general_dynamical_cpt_instantiation {m : ℝ} (hm : 0 < m) :
    let F := freeDiracStandardWightmanField hm
    ∃ Θ : FermionicFockHilbert m ≃ₗᵢ⋆[ℂ] FermionicFockHilbert m,
      (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
      Θ F.Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : FermionicFockHilbert m),
        Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
      (∀ (b : Bool) (α : Fin 4) (f : TestFn4D) (w : BorchersWord 4),
        ∃ hmem : Θ (evalPureStarWord F.toPureWightmanField4D w : FermionicFockHilbert m) ∈ F.domain,
          Θ (pureFieldOrAdj F.toPureWightmanField4D b α f
              (evalPureStarWord F.toPureWightmanField4D w) : FermionicFockHilbert m) =
            ∑ β : Fin 4, cptSpinorMatrix diracSpinorRep4D b α β •
              (pureFieldOrAdj F.toPureWightmanField4D (!b) β (cptTestFn f)
                ⟨Θ (evalPureStarWord F.toPureWightmanField4D w : FermionicFockHilbert m), hmem⟩ :
                FermionicFockHilbert m)) ∧
      (∀ w : BorchersWord 4,
        Θ (Θ (evalPureStarWord F.toPureWightmanField4D w : FermionicFockHilbert m)) =
          ((-1 : ℂ) ^ w.length) • (evalPureStarWord F.toPureWightmanField4D w : FermionicFockHilbert m)) ∧
      (∃ ψ : FermionicFockHilbert m, ψ ≠ 0 ∧ Θ (Θ ψ) = -ψ) :=
  (freeDiracPureWightmanField_nontrivial hm).elim fun f₀ hpos =>
    instantiate_odd_cpt (freeDiracStandardWightmanField hm) isHolomorphicSpinorRep_dirac4D
      ⟨0, rfl⟩ (freeDiracPureWightmanField_star_anticomm hm) 0 f₀ hpos

end
end SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
