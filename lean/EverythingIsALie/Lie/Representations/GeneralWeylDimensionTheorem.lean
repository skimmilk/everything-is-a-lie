/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Representations.FreudenthalMultiplicity
import EverythingIsALie.Lie.Representations.WeylDimensionFromCharacter
import EverythingIsALie.Lie.Representations.CasimirHighestWeight
import EverythingIsALie.Lie.Algebras.SLnSimplicity

/-!
# General All-Rank Weyl Character and Dimension Formula for Irreducible Representations

Combines Freudenthal's multiplicity formula (`FreudenthalMultiplicity.general_weyl_character_formula`)
with the exponential `t → 0` slope-limit reduction (`WeylDimensionFromCharacter.weyl_dimension_from_character`)
and the weight-space dimension sum (`WeylGroupWeightInvariance.formalChar_sum_eq_finrank`) to prove
the unconditional all-rank Weyl character and Weyl dimension formulas for every finite-dimensional
irreducible module `M` of any split semisimple `[LieAlgebra.IsKilling K L]` Lie algebra over an
ordered field `K` embedding into `ℝ` (including `ℚ` and `ℝ`):

* `general_weyl_character_and_dimension_formula`: simultaneously proves
  1. `weylAlt (IsKilling.rootSystem H) (weylRho b) * formalChar H M = weylAlt (IsKilling.rootSystem H) (lam + weylRho b)`
  2. `weylDenom (IsKilling.rootSystem H) b * formalChar H M = weylAlt (IsKilling.rootSystem H) (lam + weylRho b)`
  3. `(Module.finrank K M : K) = weylDim b lam`
* `general_weyl_dimension_formula`: standalone Weyl dimension formula `(Module.finrank K M : K) = weylDim b lam`.
* Concrete non-vacuity checks on `SpecialLinear.sl (Fin 2) ℚ` for the 1-dimensional trivial (`0`),
  2-dimensional fundamental (`ω₁`), and 3-dimensional adjoint (`α`) irreducible representations,
  and on the rank-2 algebra `SpecialLinear.sl (Fin 3) ℚ` for its 8-dimensional adjoint
  representation (`θ = α₁ + α₂`).
-/

namespace EverythingIsALie.Lie.GeneralWeylDimensionTheorem
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
noncomputable section

open scoped Matrix
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight
open EverythingIsALie.Lie.WeylDimension EverythingIsALie.Lie.WeylGroupWeightInvariance
open EverythingIsALie.Lie.WeylCharacterRing EverythingIsALie.Lie.WeylDimensionFromCharacter
open EverythingIsALie.Lie.FreudenthalMultiplicity

/-! ### 1. General All-Rank Weyl Character and Dimension Theorems -/

section GeneralTheorems

variable {K L M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra K ℝ]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (IsKilling.rootSystem H).Base)
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [LieRingModule L M] [LieModule K L M] [LieModule.IsIrreducible K L M]
  [IsTriangularizable K H M]

/-- **General All-Rank Weyl Character and Dimension Formula**: for any finite-dimensional
irreducible representation `M` of a split semisimple `[LieAlgebra.IsKilling K L]` Lie algebra over
an ordered field `K` embedding into `ℝ` (such as `ℚ` or `ℝ`), with highest-weight vector `v` of
weight `lam` relative to a base `b` of `IsKilling.rootSystem H`, the formal character satisfies
both forms of the Weyl character formula and the module dimension equals `weylDim b lam`. -/
theorem general_weyl_character_and_dimension_formula
    [Fintype (IsKilling.rootSystem H).weylGroup]
    {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) :
    weylAlt (IsKilling.rootSystem H) (weylRho b) * formalChar H M =
      weylAlt (IsKilling.rootSystem H) (lam + weylRho b) ∧
    weylDenom (IsKilling.rootSystem H) b * formalChar H M =
      weylAlt (IsKilling.rootSystem H) (lam + weylRho b) ∧
    (Module.finrank K M : K) = weylDim b lam := by
  classical
  obtain ⟨hchar, hdenom⟩ := general_weyl_character_formula b hv
  have hsum : ((formalChar H M).coeff.sum fun _ c => (c : K)) = (Module.finrank K M : K) := by
    rw [← charDim_cast (K := K), charDim, formalChar_sum_eq_finrank H M, Int.cast_natCast]
  exact ⟨hchar, hdenom, hsum.symm.trans (weyl_dimension_from_character hchar)⟩

/-- **General All-Rank Weyl Dimension Formula**: for every finite-dimensional irreducible
representation `M` of a split semisimple `[LieAlgebra.IsKilling K L]` Lie algebra over an ordered
field `K` embedding into `ℝ` (such as `ℚ` or `ℝ`), with highest-weight vector `v` of weight `lam`,
`(Module.finrank K M : K) = weylDim b lam`. -/
theorem general_weyl_dimension_formula
    {v : M} {lam : Dual K H} (hv : IsHighestWeightVector b v lam) :
    (Module.finrank K M : K) = weylDim b lam := by
  have : Finite (IsKilling.rootSystem H).weylGroup := finite_weylGroup (P := IsKilling.rootSystem H)
  let _ : Fintype (IsKilling.rootSystem H).weylGroup := Fintype.ofFinite (IsKilling.rootSystem H).weylGroup
  exact (general_weyl_character_and_dimension_formula b hv).2.2

end GeneralTheorems

/-! ### 2. Concrete Non-Vacuity Checks on `sl₂(ℚ)` (Trivial 1D, Fundamental 2D, Adjoint 3D) -/

section ConcreteSL2Checks

local instance : LieRingModule (SpecialLinear.sl (Fin 2) ℚ) (SL2Fund ℚ) := sl2FundLieRingModule ℚ
local instance : LieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) (SL2Fund ℚ) := sl2FundLieModule ℚ

private lemma rankOne_weylDim_eq {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    (h1 : Module.finrank K (Dual K H) = 1) (b : (IsKilling.rootSystem H).Base)
    {α : H.root} (hα : α ∈ b.support) (μ : Dual K H) :
    weylDim b μ = μ (IsKilling.coroot α.1) + 1 := by
  classical
  have hcard : b.support.card = 1 := by
    have hb := Module.finrank_eq_card_basis b.toWeightBasis; rw [Fintype.card_coe] at hb; omega
  have hsupp_eq : b.support = {α} := by
    obtain ⟨β, hβ⟩ := Finset.card_eq_one.mp hcard
    have hαβ : α = β := Finset.mem_singleton.mp (hβ ▸ hα); rwa [hαβ]
  have hpos_eq : posRoots b = {α} := by
    ext β; simp only [mem_posRoots, Finset.mem_singleton]
    refine ⟨fun hβ => ?_, fun h => h ▸ b.isPos_of_mem_support hα⟩
    obtain ⟨f, -, hf | hf⟩ := b.exists_root_eq_sum_nat_or_neg β
    · rw [hsupp_eq, Finset.sum_singleton] at hf
      have hlin : (IsKilling.rootSystem H).root β = (f α : K) • (IsKilling.rootSystem H).root α := by
        rw [hf, Nat.cast_smul_eq_nsmul]
      have hdep : ¬ LinearIndependent K ![(IsKilling.rootSystem H).root β, (IsKilling.rootSystem H).root α] :=
        fun hli => by
          have h0 := Fintype.linearIndependent_iff.mp hli ![(1 : K), -(f α : K)] (by simp [Fin.sum_univ_two, hlin]) 0
          norm_num at h0
      rcases RootPairing.IsReduced.eq_or_eq_neg (P := IsKilling.rootSystem H) β α hdep with heq | hneg
      · exact (IsKilling.rootSystem H).root.injective heq
      · exfalso
        have h0 : ((f α : K) + 1) • (IsKilling.rootSystem H).root α = 0 := by
          rw [add_smul, one_smul, ← hlin, hneg, neg_add_cancel]
        exact (IsKilling.rootSystem H).ne_zero α ((smul_eq_zero.mp h0).resolve_left (by positivity))
    · exfalso; rw [hsupp_eq, Finset.sum_singleton] at hf
      have hht := b.height_eq_sum (show (IsKilling.rootSystem H).root β =
          ∑ j ∈ b.support, (-(f j : ℤ)) • (IsKilling.rootSystem H).root j by
        rw [hsupp_eq, Finset.sum_singleton, hf, neg_smul, natCast_zsmul])
      rw [hsupp_eq, Finset.sum_singleton] at hht; have hpos : 0 < b.height β := hβ; omega
  have hρ1 := weylRho_pairing_simple (b := b) hα
  unfold weylDim; rw [hpos_eq, Finset.prod_singleton, map_add, LinearMap.add_apply, hρ1, div_one]; rfl

private instance : Nontrivial (TrivialLieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ) :=
  (TrivialLieModule.equiv ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ).symm.injective.nontrivial
private instance : LieModule.IsIrreducible ℚ (SpecialLinear.sl (Fin 2) ℚ)
    (TrivialLieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ) := by
  refine LieModule.IsIrreducible.mk fun N hN => ?_; rw [eq_top_iff]; intro w _
  obtain ⟨v, hvN, hv0⟩ : ∃ v ∈ N, v ≠ 0 := by by_contra! hall; exact hN (eq_bot_iff.mpr fun v hv => hall v hv)
  let e := TrivialLieModule.equiv ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ
  have hv_ne : e v ≠ 0 := fun h => hv0 (e.injective (by simpa [e] using h))
  rw [show w = (e w * (e v)⁻¹) • v from e.injective <| by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv_ne, mul_one]]
  exact N.smul_mem _ hvN
private instance : IsTriangularizable ℚ (sl2CartanLie ℚ)
    (TrivialLieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ) where
  maxGenEigenspace_eq_top _ := by
    rw [eq_top_iff]; intro v _
    exact Submodule.mem_iSup_of_mem (0 : ℚ) ((Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, by simp [IsTrivial.trivial]⟩)
private instance : IsTriangularizable ℚ (sl2CartanLie ℚ) (SL2Fund ℚ) where
  maxGenEigenspace_eq_top h := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h.2; rw [eq_top_iff]; intro v _
    have hH : (sl2GenHK ℚ).val = !![(1 : ℚ), 0; 0, -1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenHK]
    have h0 : ![(1 : ℚ), 0] ∈ Module.End.maxGenEigenspace (toEnd ℚ (sl2CartanLie ℚ) (SL2Fund ℚ) h) c :=
      (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, by
        ext i; change ((h : SpecialLinear.sl (Fin 2) ℚ).val *ᵥ ![(1 : ℚ), 0]) i - c * ![(1 : ℚ), 0] i = 0
        rw [← hc]; fin_cases i <;> simp [hH, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
    have h1 : ![(0 : ℚ), 1] ∈ Module.End.maxGenEigenspace (toEnd ℚ (sl2CartanLie ℚ) (SL2Fund ℚ) h) (-c) :=
      (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, by
        ext i; change ((h : SpecialLinear.sl (Fin 2) ℚ).val *ᵥ ![(0 : ℚ), 1]) i - (-c) * ![(0 : ℚ), 1] i = 0
        rw [← hc]; fin_cases i <;> simp [hH, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
    rw [show v = v 0 • ![(1 : ℚ), 0] + v 1 • ![(0 : ℚ), 1] by ext i; fin_cases i <;> simp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem c h0))
      (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (-c) h1))
private instance sl2Rat_nontrivial : Nontrivial (SpecialLinear.sl (Fin 2) ℚ) :=
  ⟨⟨sl2GenHK ℚ, 0, fun h => by have h00 := congrArg (fun M : SpecialLinear.sl (Fin 2) ℚ => M.val 0 0) h; simp [sl2GenHK] at h00⟩⟩

private instance sl2Rat_adjoint_isIrreducible :
    LieModule.IsIrreducible ℚ (SpecialLinear.sl (Fin 2) ℚ) (SpecialLinear.sl (Fin 2) ℚ) := by
  have hEF : ⁅sl2GenEK ℚ, sl2GenFK ℚ⁆ = sl2GenHK ℚ := Subtype.ext <| by
    rw [SpecialLinear.sl_bracket]; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenHK, sl2GenEK, sl2GenFK]
  have hHE : ⁅sl2GenHK ℚ, sl2GenEK ℚ⁆ = (2 : ℚ) • sl2GenEK ℚ := Subtype.ext <| by
    rw [SpecialLinear.sl_bracket]; ext i j; fin_cases i <;> fin_cases j <;> (simp [sl2GenHK, sl2GenEK]; try norm_num)
  have hHF : ⁅sl2GenHK ℚ, sl2GenFK ℚ⁆ = (-2 : ℚ) • sl2GenFK ℚ := Subtype.ext <| by
    rw [SpecialLinear.sl_bracket]; ext i j; fin_cases i <;> fin_cases j <;> (simp [sl2GenHK, sl2GenFK]; try norm_num)
  have hdec (A : SpecialLinear.sl (Fin 2) ℚ) :
      A = A.val 0 0 • sl2GenHK ℚ + A.val 0 1 • sl2GenEK ℚ + A.val 1 0 • sl2GenFK ℚ := by
    have htr : A.val 0 0 + A.val 1 1 = 0 := by
      simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp A.2
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenHK, sl2GenEK, sl2GenFK]; linarith
  refine LieModule.IsIrreducible.mk fun I hI => ?_; rw [eq_top_iff]
  have hH_top : sl2GenHK ℚ ∈ I → ∀ A : SpecialLinear.sl (Fin 2) ℚ, A ∈ I := fun hH A => by
    have hE : sl2GenEK ℚ ∈ I := by
      have h := I.smul_mem (-1 / 2 : ℚ) (I.lie_mem (x := sl2GenEK ℚ) hH)
      rw [← lie_skew, hHE, smul_neg, smul_smul] at h; simpa using h
    have hF : sl2GenFK ℚ ∈ I := by
      have h := I.smul_mem (1 / 2 : ℚ) (I.lie_mem (x := sl2GenFK ℚ) hH)
      rw [← lie_skew, hHF, smul_neg, smul_smul] at h; simpa using h
    rw [hdec A]; exact I.add_mem (I.add_mem (I.smul_mem _ hH) (I.smul_mem _ hE)) (I.smul_mem _ hF)
  obtain ⟨A, hAI, hA0⟩ : ∃ A ∈ I, A ≠ 0 := by by_contra! hall; exact hI (eq_bot_iff.mpr fun x hx => hall x hx)
  have h1 : ⁅sl2GenHK ℚ, A⁆ ∈ I := I.lie_mem hAI
  have h2 : ⁅sl2GenHK ℚ, ⁅sl2GenHK ℚ, A⁆⁆ ∈ I := I.lie_mem h1
  have h1eq : ⁅sl2GenHK ℚ, A⁆ = (2 * A.val 0 1) • sl2GenEK ℚ + (-2 * A.val 1 0) • sl2GenFK ℚ := by
    conv_lhs => rw [hdec A]
    simp only [lie_add, lie_smul, lie_self, smul_zero, zero_add, hHE, hHF, smul_smul]; ring_nf
  have h2eq : ⁅sl2GenHK ℚ, ⁅sl2GenHK ℚ, A⁆⁆ = (4 * A.val 0 1) • sl2GenEK ℚ + (4 * A.val 1 0) • sl2GenFK ℚ := by
    rw [h1eq]; simp only [lie_add, lie_smul, hHE, hHF, smul_smul]; ring_nf
  by_cases hb : A.val 0 1 ≠ 0
  · have hE : sl2GenEK ℚ ∈ I := by
      have hsum := I.add_mem h2 (I.smul_mem (2 : ℚ) h1); rw [h2eq, h1eq] at hsum
      have hsc := I.smul_mem (8 * A.val 0 1)⁻¹ ((show (8 * A.val 0 1) • sl2GenEK ℚ =
        ((4 * A.val 0 1) • sl2GenEK ℚ + (4 * A.val 1 0) • sl2GenFK ℚ) +
        (2 : ℚ) • ((2 * A.val 0 1) • sl2GenEK ℚ + (-2 * A.val 1 0) • sl2GenFK ℚ) by module) ▸ hsum)
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hb), one_smul] at hsc
    exact fun B _ => hH_top (by have h := I.neg_mem (I.lie_mem (x := sl2GenFK ℚ) hE); rwa [lie_skew, hEF] at h) B
  · push Not at hb
    by_cases hc : A.val 1 0 ≠ 0
    · have hF : sl2GenFK ℚ ∈ I := by
        rw [hb, mul_zero, zero_smul, zero_add] at h1eq
        have hsc := I.smul_mem (-2 * A.val 1 0)⁻¹ (h1eq ▸ h1)
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc), one_smul] at hsc
      exact fun B _ => hH_top (by have h := I.lie_mem (x := sl2GenEK ℚ) hF; rwa [hEF] at h) B
    · push Not at hc
      have ha : A.val 0 0 ≠ 0 := fun ha0 => hA0 <| by rw [hdec A, ha0, hb, hc]; simp
      have hH : sl2GenHK ℚ ∈ I := by
        have hsc := I.smul_mem (A.val 0 0)⁻¹ ((show A = A.val 0 0 • sl2GenHK ℚ by conv_lhs => rw [hdec A]; simp [hb, hc]) ▸ hAI)
        rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at hsc
      exact fun B _ => hH_top hH B

/-- **Non-Vacuity Check 1 (Trivial 1D Irrep of `sl₂(ℚ)`):** `general_weyl_character_and_dimension_formula`
applies to the 1-dimensional trivial representation, proving `finrank = 1 = weylDim b 0`. -/
theorem sl2_rat_trivial_weyl_dimension_check (b : (IsKilling.rootSystem (sl2CartanLie ℚ)).Base) :
    letI : Finite (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup := finite_weylGroup (P := IsKilling.rootSystem (sl2CartanLie ℚ))
    letI : Fintype (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup := Fintype.ofFinite (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup
    weylAlt (IsKilling.rootSystem (sl2CartanLie ℚ)) (weylRho b) * formalChar (sl2CartanLie ℚ) (TrivialLieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ) =
      weylAlt (IsKilling.rootSystem (sl2CartanLie ℚ)) (0 + weylRho b) ∧
    weylDenom (IsKilling.rootSystem (sl2CartanLie ℚ)) b * formalChar (sl2CartanLie ℚ) (TrivialLieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ) =
      weylAlt (IsKilling.rootSystem (sl2CartanLie ℚ)) (0 + weylRho b) ∧
    Module.finrank ℚ (TrivialLieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ) = 1 ∧
    (Module.finrank ℚ (TrivialLieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ) : ℚ) = weylDim b 0 ∧ weylDim b 0 = 1 := by
  have : Finite (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup := finite_weylGroup (P := IsKilling.rootSystem (sl2CartanLie ℚ))
  let _ : Fintype (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup := Fintype.ofFinite (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup
  obtain ⟨hchar, hdenom, hdim⟩ := general_weyl_character_and_dimension_formula b
    (isHighestWeightVector_trivial (K := ℚ) (L := SpecialLinear.sl (Fin 2) ℚ) b)
  have hfr : Module.finrank ℚ (TrivialLieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ) = 1 := by
    rw [(TrivialLieModule.equiv ℚ (SpecialLinear.sl (Fin 2) ℚ) ℚ).finrank_eq, Module.finrank_self]
  exact ⟨hchar, hdenom, hfr, hdim, by rw [← hdim, hfr]; norm_num⟩

/-- **Non-Vacuity Check 2 (Fundamental 2D Irrep `SL2Fund ℚ` of `sl₂(ℚ)`):**
`general_weyl_character_and_dimension_formula` applies to the irreducible 2-dimensional fundamental
representation with highest weight `ω₁` (`⟨ω₁, α^∨⟩ = 1`), proving `finrank = 2 = weylDim b ω₁`. -/
theorem sl2_rat_fund_weyl_dimension_check :
    letI : Finite (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup := finite_weylGroup (P := IsKilling.rootSystem (sl2CartanLie ℚ))
    letI : Fintype (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup := Fintype.ofFinite (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup
    ∃ (b : (IsKilling.rootSystem (sl2CartanLie ℚ)).Base) (ω₁ : Dual ℚ (sl2CartanLie ℚ)) (v : SL2Fund ℚ),
      IsHighestWeightVector b v ω₁ ∧ (∀ α ∈ b.support, ω₁ (coroot α.1) = 1) ∧
      weylAlt (IsKilling.rootSystem (sl2CartanLie ℚ)) (weylRho b) * formalChar (sl2CartanLie ℚ) (SL2Fund ℚ) =
        weylAlt (IsKilling.rootSystem (sl2CartanLie ℚ)) (ω₁ + weylRho b) ∧
      weylDenom (IsKilling.rootSystem (sl2CartanLie ℚ)) b * formalChar (sl2CartanLie ℚ) (SL2Fund ℚ) =
        weylAlt (IsKilling.rootSystem (sl2CartanLie ℚ)) (ω₁ + weylRho b) ∧
      Module.finrank ℚ (SL2Fund ℚ) = 2 ∧ (Module.finrank ℚ (SL2Fund ℚ) : ℚ) = weylDim b ω₁ ∧ weylDim b ω₁ = 2 := by
  have : Finite (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup := finite_weylGroup (P := IsKilling.rootSystem (sl2CartanLie ℚ))
  let _ : Fintype (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup := Fintype.ofFinite (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup
  have : LieModule.IsIrreducible ℚ (SpecialLinear.sl (Fin 2) ℚ) (SL2Fund ℚ) := sl2_fund_isIrreducible ℚ
  obtain ⟨b, ω₁, v, hv_ne, hwt, hpos, -⟩ := sl2_fund_highestWeight_formula_eq_three_eighths ℚ
  have hv : IsHighestWeightVector b v ω₁ := ⟨hv_ne, hwt, fun α hα => hpos α (mem_posRoots.mpr hα)⟩
  obtain ⟨hchar, hdenom, hdim⟩ := general_weyl_character_and_dimension_formula b hv
  have hfr : Module.finrank ℚ (SL2Fund ℚ) = 2 := by simp [SL2Fund]
  have hweyl2 : weylDim b ω₁ = 2 := by rw [← hdim, hfr]; norm_num
  have hdual : Module.finrank ℚ (Dual ℚ (sl2CartanLie ℚ)) = 1 := by
    let e : sl2CartanLie ℚ ≃ₗ[ℚ] ℚ :=
      { toFun := fun h => h.1.val 0 0
        invFun := fun c => ⟨c • sl2GenHK ℚ, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun ⟨A, hA⟩ => by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA; apply Subtype.ext; simp [sl2GenHK]
        right_inv := fun c => by simp [sl2GenHK] }
    rw [Subspace.dual_finrank_eq, e.finrank_eq, Module.finrank_self]
  exact ⟨b, ω₁, v, hv, fun α hα => by linarith [rankOne_weylDim_eq hdual b hα ω₁], hchar, hdenom, hfr, hdim, hweyl2⟩

/-- **Non-Vacuity Check 3 (Adjoint 3D Irrep of `sl₂(ℚ)`):**
`general_weyl_character_and_dimension_formula` applies to the irreducible 3-dimensional adjoint
representation with highest root `α`, proving `finrank = 3 = weylDim b α`. -/
theorem sl2_rat_adjoint_weyl_dimension_check (b : (IsKilling.rootSystem (sl2CartanLie ℚ)).Base) :
    letI : Finite (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup := finite_weylGroup (P := IsKilling.rootSystem (sl2CartanLie ℚ))
    letI : Fintype (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup := Fintype.ofFinite (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup
    ∃ (α : (sl2CartanLie ℚ).root) (v : SpecialLinear.sl (Fin 2) ℚ),
      b.IsPos α ∧ IsHighestWeightVector b v α.1.toLinear ∧
      weylAlt (IsKilling.rootSystem (sl2CartanLie ℚ)) (weylRho b) * formalChar (sl2CartanLie ℚ) (SpecialLinear.sl (Fin 2) ℚ) =
        weylAlt (IsKilling.rootSystem (sl2CartanLie ℚ)) (α.1.toLinear + weylRho b) ∧
      weylDenom (IsKilling.rootSystem (sl2CartanLie ℚ)) b * formalChar (sl2CartanLie ℚ) (SpecialLinear.sl (Fin 2) ℚ) =
        weylAlt (IsKilling.rootSystem (sl2CartanLie ℚ)) (α.1.toLinear + weylRho b) ∧
      Module.finrank ℚ (SpecialLinear.sl (Fin 2) ℚ) = 3 ∧
      (Module.finrank ℚ (SpecialLinear.sl (Fin 2) ℚ) : ℚ) = weylDim b α.1.toLinear ∧ weylDim b α.1.toLinear = 3 := by
  have : Finite (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup := finite_weylGroup (P := IsKilling.rootSystem (sl2CartanLie ℚ))
  let _ : Fintype (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup := Fintype.ofFinite (IsKilling.rootSystem (sl2CartanLie ℚ)).weylGroup
  obtain ⟨α, hα_pos, -, v, -, hv⟩ := exists_highestRoot (K := ℚ) (L := SpecialLinear.sl (Fin 2) ℚ) b
  obtain ⟨hchar, hdenom, hdim⟩ := general_weyl_character_and_dimension_formula b hv
  have hfr : Module.finrank ℚ (SpecialLinear.sl (Fin 2) ℚ) = 3 := by
    let e : SpecialLinear.sl (Fin 2) ℚ ≃ₗ[ℚ] (Fin 3 → ℚ) :=
      { toFun := fun A => ![A.val 0 0, A.val 0 1, A.val 1 0]
        invFun := fun v => ⟨!![v 0, v 1; v 2, -v 0], by change Matrix.trace !![v 0, v 1; v 2, -v 0] = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
        map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
        left_inv := fun A => by
          have htr : A.val 0 0 + A.val 1 1 = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp A.2
          apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp; linarith
        right_inv := fun _ => by ext i; fin_cases i <;> rfl }
    rw [e.finrank_eq, Module.finrank_fin_fun]
  exact ⟨α, v, hα_pos, hv, hchar, hdenom, hfr, hdim, by rw [← hdim, hfr]; norm_num⟩

end ConcreteSL2Checks

/-! ### 3. Concrete Rank-2 Non-Vacuity Check on `sl₃(ℚ)` (Adjoint 8D Irrep) -/

section ConcreteSL3Checks

/-- Diagonal Cartan Lie subalgebra `𝔥 ⊂ sl₃(ℚ)` of traceless diagonal rational `3 × 3` matrices. -/
def sl3CartanRat : LieSubalgebra ℚ (SpecialLinear.sl (Fin 3) ℚ) := slCartanLie 3 (by decide)
instance sl3CartanRat_isCartanSubalgebra : sl3CartanRat.IsCartanSubalgebra := slCartanLie_isCartanSubalgebra 3 (by decide)
instance sl3CartanRat_isTriangularizable : IsTriangularizable ℚ sl3CartanRat (SpecialLinear.sl (Fin 3) ℚ) := slCartanLie_isTriangularizable 3 (by decide)
private instance sl3Rat_isSimple : LieAlgebra.IsSimple ℚ (SpecialLinear.sl (Fin 3) ℚ) := sl_isSimple 3 (by decide)
private instance sl3Rat_nontrivial : Nontrivial (SpecialLinear.sl (Fin 3) ℚ) := LieAlgebra.IsSimple.nontrivial ℚ (L := SpecialLinear.sl (Fin 3) ℚ)
private instance sl3Rat_adjoint_isIrreducible : LieModule.IsIrreducible ℚ (SpecialLinear.sl (Fin 3) ℚ) (SpecialLinear.sl (Fin 3) ℚ) :=
  ⟨LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℚ)⟩
private def sl3RatE (i j : Fin 3) (hij : i ≠ j) : SpecialLinear.sl (Fin 3) ℚ := SpecialLinear.single i j hij (1 : ℚ)
private def sl3RatHijVal (i j : Fin 3) : SpecialLinear.sl (Fin 3) ℚ := SpecialLinear.singleSubSingle i j (1 : ℚ)
private lemma sl3RatE_val (i j : Fin 3) (hij : i ≠ j) : (sl3RatE i j hij).val = Matrix.single i j (1 : ℚ) := rfl
private lemma sl3RatHijVal_val (i j : Fin 3) : (sl3RatHijVal i j).val = Matrix.single i i (1 : ℚ) - Matrix.single j j (1 : ℚ) := rfl
private lemma sl3RatHijVal_mem (i j : Fin 3) : sl3RatHijVal i j ∈ sl3CartanRat := fun a b hab => by
  have h0 (k : Fin 3) : Matrix.single k k (1 : ℚ) a b = 0 := by simp [Matrix.single]; intro h1 h2; exact absurd (h1.symm.trans h2) hab
  rw [sl3RatHijVal_val, Matrix.sub_apply, h0 i, h0 j, sub_self]
private def sl3RatHij (i j : Fin 3) : sl3CartanRat := ⟨sl3RatHijVal i j, sl3RatHijVal_mem i j⟩
private def sl3RatH1 : sl3CartanRat := sl3RatHij 0 1
private def sl3RatH2 : sl3CartanRat := sl3RatHij 1 2
private lemma sl3RatHij_diag (i j k : Fin 3) : (sl3RatHij i j).1.val k k = (if i = k then (1 : ℚ) else 0) - (if j = k then 1 else 0) := by
  change (sl3RatHijVal i j).val k k = _; rw [sl3RatHijVal_val, Matrix.sub_apply]; simp [Matrix.single]

private def sl3RatRootFun (i j : Fin 3) : Dual ℚ sl3CartanRat where
  toFun h := h.1.val i i - h.1.val j j
  map_add' x y := by change (x.1.val i i + y.1.val i i) - (x.1.val j j + y.1.val j j) = (x.1.val i i - x.1.val j j) + (y.1.val i i - y.1.val j j); ring
  map_smul' _ _ := by simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
private lemma sl3RatE_ne_zero {i j : Fin 3} (hij : i ≠ j) : sl3RatE i j hij ≠ 0 := fun h => by
  have := congrArg (fun X : SpecialLinear.sl (Fin 3) ℚ => X.val i j) h
  rw [sl3RatE_val] at this; simp [Matrix.single] at this
private lemma sl3RatE_bracket (h : sl3CartanRat) {i j : Fin 3} (hij : i ≠ j) :
    ⁅(h : SpecialLinear.sl (Fin 3) ℚ), sl3RatE i j hij⁆ = sl3RatRootFun i j h • sl3RatE i j hij :=
  sl_diag_bracket_single h.1 h.2 i j hij
private lemma sl3RatE_mem_rootSpace {i j : Fin 3} (hij : i ≠ j) :
    sl3RatE i j hij ∈ rootSpace sl3CartanRat (⇑(sl3RatRootFun i j)) :=
  (LieModule.mem_genWeightSpace _ _ _).mpr fun h => ⟨1, by
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
    change ⁅(h : SpecialLinear.sl (Fin 3) ℚ), sl3RatE i j hij⁆ - sl3RatRootFun i j h • sl3RatE i j hij = 0
    rw [sl3RatE_bracket h hij, sub_self]⟩
private lemma sl3RatRootFun_ne_zero {i j : Fin 3} (hij : i ≠ j) :
    (⇑(sl3RatRootFun i j) : sl3CartanRat → ℚ) ≠ 0 := fun h0 => by
  have h := congrFun h0 (sl3RatHij i j); change (sl3RatHij i j).1.val i i - (sl3RatHij i j).1.val j j = 0 at h
  rw [sl3RatHij_diag, sl3RatHij_diag] at h; simp [hij, hij.symm] at h

/-- Off-diagonal root `α_{ij} = e_i - e_j` of `sl₃(ℚ)` relative to `sl3CartanRat`. -/
def sl3RatRoot (i j : Fin 3) (hij : i ≠ j) : sl3CartanRat.root :=
  ⟨⟨⇑(sl3RatRootFun i j), fun hbot => by
      have hm := sl3RatE_mem_rootSpace hij; rw [rootSpace, hbot] at hm; exact sl3RatE_ne_zero hij (by simpa using hm)⟩,
   by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]; exact sl3RatRootFun_ne_zero hij⟩
/-- Simple roots `α₁ = e₀ - e₁`, `α₂ = e₁ - e₂`, and highest root `α₁ + α₂ = e₀ - e₂` of `sl₃(ℚ)`. -/
def sl3RatAlpha1 : sl3CartanRat.root := sl3RatRoot 0 1 (by decide)
def sl3RatAlpha2 : sl3CartanRat.root := sl3RatRoot 1 2 (by decide)
def sl3RatAlpha12 : sl3CartanRat.root := sl3RatRoot 0 2 (by decide)

private lemma sl3Rat_isSl2Triple {i j : Fin 3} (hij : i ≠ j) :
    IsSl2Triple (sl3RatHijVal i j) (sl3RatE i j hij) (sl3RatE j i hij.symm) where
  h_ne_zero h := by
    have := congrArg (fun X : SpecialLinear.sl (Fin 3) ℚ => X.val i i) h
    change (sl3RatHij i j).1.val i i = 0 at this; rw [sl3RatHij_diag] at this; simp [hij.symm] at this
  lie_e_f := sl_single_bracket_opp j i hij.symm
  lie_h_e_nsmul := by rw [← Nat.cast_smul_eq_nsmul ℚ]; exact sl_cartan_bracket_single j i hij.symm
  lie_h_f_nsmul := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← neg_smul]
    change ⁅(sl3RatHij i j : SpecialLinear.sl (Fin 3) ℚ), sl3RatE j i hij.symm⁆ = _
    rw [sl3RatE_bracket (sl3RatHij i j) hij.symm]; congr 1
    change (sl3RatHij i j).1.val j j - (sl3RatHij i j).1.val i i = -2
    rw [sl3RatHij_diag, sl3RatHij_diag]; simp [hij, hij.symm]; norm_num
private lemma sl3RatRoot_coroot {i j : Fin 3} (hij : i ≠ j) :
    IsKilling.coroot (sl3RatRoot i j hij).1 = sl3RatHij i j := by
  have hneg : sl3RatE j i hij.symm ∈ rootSpace sl3CartanRat (-(sl3RatRoot i j hij).1 : sl3CartanRat → ℚ) := by
    convert sl3RatE_mem_rootSpace hij.symm using 2; funext h
    change -(h.1.val i i - h.1.val j j) = h.1.val j j - h.1.val i i; ring
  exact Subtype.ext ((sl3Rat_isSl2Triple hij).h_eq_coroot
    (LieSubalgebra.isNonZero_coe_root (sl3RatRoot i j hij)) (sl3RatE_mem_rootSpace hij) hneg).symm
private lemma sl3RatAlpha1_coroot : IsKilling.coroot sl3RatAlpha1.1 = sl3RatH1 := sl3RatRoot_coroot (by decide)
private lemma sl3RatAlpha2_coroot : IsKilling.coroot sl3RatAlpha2.1 = sl3RatH2 := sl3RatRoot_coroot (by decide)
private lemma sl3RatHij_02 : sl3RatHij 0 2 = sl3RatH1 + sl3RatH2 := by
  apply Subtype.ext; apply Subtype.ext; ext a b
  change (sl3RatHijVal 0 2).val a b = (sl3RatHijVal 0 1).val a b + (sl3RatHijVal 1 2).val a b; simp only [sl3RatHijVal_val, Matrix.sub_apply]; ring
private lemma sl3RatHij_swap (i j : Fin 3) : sl3RatHij j i = -sl3RatHij i j := by
  apply Subtype.ext; apply Subtype.ext; ext a b
  change (sl3RatHijVal j i).val a b = -((sl3RatHijVal i j).val a b); simp only [sl3RatHijVal_val, Matrix.sub_apply]; ring

private lemma sl3RatRoot_mem_six (α : sl3CartanRat.root) :
    α = sl3RatRoot 0 1 (by decide) ∨ α = sl3RatRoot 1 2 (by decide) ∨ α = sl3RatRoot 0 2 (by decide) ∨
    α = sl3RatRoot 1 0 (by decide) ∨ α = sl3RatRoot 2 1 (by decide) ∨ α = sl3RatRoot 2 0 (by decide) := by
  by_contra hnot; push Not at hnot; obtain ⟨h01, h12, h02, h10, h21, h20⟩ := hnot
  have hne (i j : Fin 3) (hij : i ≠ j) (hne' : α ≠ sl3RatRoot i j hij) :
      (⇑(sl3RatRootFun i j) : sl3CartanRat → ℚ) ≠ (α.1 : sl3CartanRat → ℚ) :=
    fun heq => hne' (Subtype.ext (by ext h; exact (congrFun heq h).symm))
  have h0ne : (0 : sl3CartanRat → ℚ) ≠ (α.1 : sl3CartanRat → ℚ) :=
    fun heq => LieSubalgebra.isNonZero_coe_root α (by ext h; exact (congrFun heq h).symm)
  set U := ⨆ (χ : sl3CartanRat → ℚ) (_ : χ ≠ (α.1 : sl3CartanRat → ℚ)),
    LieModule.genWeightSpace (SpecialLinear.sl (Fin 3) ℚ) χ
  have htop : U = ⊤ := by
    rw [eq_top_iff]; intro X _
    have htr : X.val 0 0 + X.val 1 1 + X.val 2 2 = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_three] using LinearMap.mem_ker.mp X.2
    let D : SpecialLinear.sl (Fin 3) ℚ := X.val 0 0 • sl3RatHijVal 0 2 + X.val 1 1 • sl3RatHijVal 1 2
    have hD_mem : D ∈ sl3CartanRat := sl3CartanRat.add_mem (sl3CartanRat.smul_mem _ (sl3RatHijVal_mem 0 2)) (sl3CartanRat.smul_mem _ (sl3RatHijVal_mem 1 2))
    have hdec : X = D + X.val 0 1 • sl3RatE 0 1 (by decide) + X.val 1 2 • sl3RatE 1 2 (by decide) +
        X.val 0 2 • sl3RatE 0 2 (by decide) + X.val 1 0 • sl3RatE 1 0 (by decide) +
        X.val 2 1 • sl3RatE 2 1 (by decide) + X.val 2 0 • sl3RatE 2 0 (by decide) := by
      apply Subtype.ext; ext a b
      fin_cases a <;> fin_cases b <;> (simp [D, sl3RatHijVal_val, sl3RatE_val, Matrix.single]; try linarith)
    have hD : D ∈ U := LieSubmodule.mem_iSup_of_mem 0 (LieSubmodule.mem_iSup_of_mem h0ne
      ((LieModule.mem_genWeightSpace _ _ _).mpr fun h => ⟨1, by
        rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
        change ⁅(h : SpecialLinear.sl (Fin 3) ℚ), D⁆ - (0 : ℚ) • D = 0
        rw [(slRootSpaceDecomp 3 (by decide)).H_abelian ⟨h.1, h.2⟩ ⟨D, hD_mem⟩, zero_smul, sub_self]⟩))
    have hR (i j : Fin 3) (hij : i ≠ j) (hne' : α ≠ sl3RatRoot i j hij) : X.val i j • sl3RatE i j hij ∈ U :=
      U.smul_mem _ (LieSubmodule.mem_iSup_of_mem _ (LieSubmodule.mem_iSup_of_mem (hne i j hij hne') (sl3RatE_mem_rootSpace hij)))
    rw [hdec]
    exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem hD (hR 0 1 (by decide) h01))
      (hR 1 2 (by decide) h12)) (hR 0 2 (by decide) h02)) (hR 1 0 (by decide) h10))
      (hR 2 1 (by decide) h21)) (hR 2 0 (by decide) h20)
  have hdisj := LieModule.iSupIndep_genWeightSpace ℚ sl3CartanRat (SpecialLinear.sl (Fin 3) ℚ) (α.1 : sl3CartanRat → ℚ)
  change Disjoint (LieModule.genWeightSpace (SpecialLinear.sl (Fin 3) ℚ) (α.1 : sl3CartanRat → ℚ)) U at hdisj
  rw [htop, disjoint_top] at hdisj; exact α.1.2 hdisj

local instance : DecidableEq sl3CartanRat.root := Classical.decEq _

private lemma sl3RatAlpha1_ne_sl3RatAlpha2 : sl3RatAlpha1 ≠ sl3RatAlpha2 := fun h => by
  have := congrFun (congrArg (fun r : sl3CartanRat.root => (r.1 : sl3CartanRat → ℚ)) h) sl3RatH1
  change sl3RatH1.1.val 0 0 - sl3RatH1.1.val 1 1 = sl3RatH1.1.val 1 1 - sl3RatH1.1.val 2 2 at this
  simp [sl3RatH1, sl3RatHij_diag] at this; norm_num at this

private lemma linearIndepOn_sl3RatPair {V : Type*} [AddCommGroup V] [Module ℚ V] (f : sl3CartanRat.root → V)
    (hf : ∀ a b : ℚ, a • f sl3RatAlpha1 + b • f sl3RatAlpha2 = 0 → a = 0 ∧ b = 0) :
    LinearIndepOn ℚ f ({sl3RatAlpha1, sl3RatAlpha2} : Finset sl3CartanRat.root) := by
  rw [Finset.coe_pair, linearIndepOn_iff]; intro l hl hsum
  have hsupp : l.support ⊆ {sl3RatAlpha1, sl3RatAlpha2} := fun x hx => by simpa using hl (Finset.mem_coe.mpr hx)
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset l hsupp (fun i a => a • f i) (fun _ _ => zero_smul _ _),
    Finset.sum_pair sl3RatAlpha1_ne_sl3RatAlpha2] at hsum
  obtain ⟨h1, h2⟩ := hf (l sl3RatAlpha1) (l sl3RatAlpha2) hsum
  ext x; by_cases hx : x ∈ l.support
  · rcases Finset.mem_insert.mp (hsupp hx) with rfl | hx2; · exact h1
    · rw [Finset.mem_singleton.mp hx2]; exact h2
  · exact Finsupp.notMem_support_iff.mp hx

private lemma sl3Rat_coroot_mem_or_neg_mem (α : sl3CartanRat.root) :
    (IsKilling.rootSystem sl3CartanRat).coroot α ∈ AddSubmonoid.closure ((IsKilling.rootSystem sl3CartanRat).coroot ''
        (({sl3RatAlpha1, sl3RatAlpha2} : Finset sl3CartanRat.root) : Set sl3CartanRat.root)) ∨
    -(IsKilling.rootSystem sl3CartanRat).coroot α ∈ AddSubmonoid.closure ((IsKilling.rootSystem sl3CartanRat).coroot ''
        (({sl3RatAlpha1, sl3RatAlpha2} : Finset sl3CartanRat.root) : Set sl3CartanRat.root)) := by
  set S := AddSubmonoid.closure ((IsKilling.rootSystem sl3CartanRat).coroot ''
    (({sl3RatAlpha1, sl3RatAlpha2} : Finset sl3CartanRat.root) : Set sl3CartanRat.root))
  have hm1 : sl3RatH1 ∈ S := sl3RatAlpha1_coroot ▸ AddSubmonoid.subset_closure ⟨sl3RatAlpha1, by simp, rfl⟩
  have hm2 : sl3RatH2 ∈ S := sl3RatAlpha2_coroot ▸ AddSubmonoid.subset_closure ⟨sl3RatAlpha2, by simp, rfl⟩
  have hm12 : sl3RatHij 0 2 ∈ S := sl3RatHij_02 ▸ AddSubmonoid.add_mem _ hm1 hm2
  change IsKilling.coroot α.1 ∈ S ∨ -(IsKilling.coroot α.1) ∈ S
  rcases sl3RatRoot_mem_six α with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by rw [sl3RatRoot_coroot]; exact hm1)
  · exact Or.inl (by rw [sl3RatRoot_coroot]; exact hm2)
  · exact Or.inl (by rw [sl3RatRoot_coroot]; exact hm12)
  · exact Or.inr (by rw [sl3RatRoot_coroot, sl3RatHij_swap, neg_neg]; exact hm1)
  · exact Or.inr (by rw [sl3RatRoot_coroot, sl3RatHij_swap, neg_neg]; exact hm2)
  · exact Or.inr (by rw [sl3RatRoot_coroot, sl3RatHij_swap, neg_neg]; exact hm12)

/-- Explicit rank-2 base `{α₁, α₂}` (`α₁ = e₀ - e₁`, `α₂ = e₁ - e₂`) of `IsKilling.rootSystem sl3CartanRat`. -/
def sl3RatPosBase : (IsKilling.rootSystem sl3CartanRat).Base where
  support := {sl3RatAlpha1, sl3RatAlpha2}
  linearIndepOn_root := linearIndepOn_sl3RatPair _ fun a b hab => by
    have h1 := LinearMap.congr_fun hab sl3RatH1; have h2 := LinearMap.congr_fun hab sl3RatH2
    change a * (sl3RatH1.1.val 0 0 - sl3RatH1.1.val 1 1) + b * (sl3RatH1.1.val 1 1 - sl3RatH1.1.val 2 2) = 0 at h1
    change a * (sl3RatH2.1.val 0 0 - sl3RatH2.1.val 1 1) + b * (sl3RatH2.1.val 1 1 - sl3RatH2.1.val 2 2) = 0 at h2
    simp [sl3RatH1, sl3RatH2, sl3RatHij_diag] at h1 h2; constructor <;> linarith
  linearIndepOn_coroot := linearIndepOn_sl3RatPair _ fun a b hab => by
    change a • IsKilling.coroot sl3RatAlpha1.1 + b • IsKilling.coroot sl3RatAlpha2.1 = 0 at hab
    rw [sl3RatAlpha1_coroot, sl3RatAlpha2_coroot] at hab
    have h0 := congrArg (fun x : sl3CartanRat => x.1.val 0 0) hab
    have h2 := congrArg (fun x : sl3CartanRat => x.1.val 2 2) hab
    simp [sl3RatH1, sl3RatH2, sl3RatHij_diag] at h0 h2; exact ⟨h0, h2⟩
  root_mem_or_neg_mem α := by
    set S := AddSubmonoid.closure ((IsKilling.rootSystem sl3CartanRat).root ''
      (({sl3RatAlpha1, sl3RatAlpha2} : Finset sl3CartanRat.root) : Set sl3CartanRat.root))
    have hm1 : (IsKilling.rootSystem sl3CartanRat).root sl3RatAlpha1 ∈ S := AddSubmonoid.subset_closure ⟨sl3RatAlpha1, by simp, rfl⟩
    have hm2 : (IsKilling.rootSystem sl3CartanRat).root sl3RatAlpha2 ∈ S := AddSubmonoid.subset_closure ⟨sl3RatAlpha2, by simp, rfl⟩
    have hm12 : (IsKilling.rootSystem sl3CartanRat).root sl3RatAlpha12 ∈ S :=
      (show (IsKilling.rootSystem sl3CartanRat).root sl3RatAlpha12 =
        (IsKilling.rootSystem sl3CartanRat).root sl3RatAlpha1 + (IsKilling.rootSystem sl3CartanRat).root sl3RatAlpha2 by
        ext h; change h.1.val 0 0 - h.1.val 2 2 = (h.1.val 0 0 - h.1.val 1 1) + (h.1.val 1 1 - h.1.val 2 2); ring) ▸
        AddSubmonoid.add_mem _ hm1 hm2
    have hneg (i j : Fin 3) (hij : i ≠ j) :
        -((IsKilling.rootSystem sl3CartanRat).root (sl3RatRoot j i hij.symm)) =
          (IsKilling.rootSystem sl3CartanRat).root (sl3RatRoot i j hij) := by
      ext h; change -(h.1.val j j - h.1.val i i) = h.1.val i i - h.1.val j j; ring
    rcases sl3RatRoot_mem_six α with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hm1
    · exact Or.inl hm2
    · exact Or.inl hm12
    · exact Or.inr (by rw [hneg 0 1 (by decide)]; exact hm1)
    · exact Or.inr (by rw [hneg 1 2 (by decide)]; exact hm2)
    · exact Or.inr (by rw [hneg 0 2 (by decide)]; exact hm12)
  coroot_mem_or_neg_mem := sl3Rat_coroot_mem_or_neg_mem

private lemma sl3RatPosBase_support : sl3RatPosBase.support = {sl3RatAlpha1, sl3RatAlpha2} := rfl
private lemma sl3RatE_comm_zero {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hli : l ≠ i) :
    ⁅sl3RatE i j hij, sl3RatE k l hkl⁆ = 0 := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket, sl3RatE_val, sl3RatE_val]; ext a b
  have hmul (r s t u : Fin 3) (hst : s ≠ t) :
      ((Matrix.single r s (1 : ℚ) : Matrix (Fin 3) (Fin 3) ℚ) * (Matrix.single t u (1 : ℚ) : Matrix (Fin 3) (Fin 3) ℚ)) a b = 0 := by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun x _ => by
      simp [Matrix.single]; intro ht _ _ hs; exact hst (hs.trans ht.symm)
  simp [Matrix.sub_apply, hmul i j k l hjk, hmul k l i j hli]
private lemma sl3RatE02_isHighestWeightVector :
    IsHighestWeightVector sl3RatPosBase (sl3RatE 0 2 (by decide)) sl3RatAlpha12.1.toLinear := by
  rw [isHighestWeightVector_iff_simple]
  refine ⟨sl3RatE_ne_zero (by decide), fun h => sl3RatE_bracket h (by decide), fun α hα x hx => ?_⟩
  have hkill {β : sl3CartanRat.root} {E : SpecialLinear.sl (Fin 3) ℚ}
      (hE_mem : E ∈ rootSpace sl3CartanRat β.1) (hE_ne : E ≠ 0) (hE_kill : ⁅E, sl3RatE 0 2 (by decide)⁆ = 0)
      {y : SpecialLinear.sl (Fin 3) ℚ} (hy : y ∈ rootSpace sl3CartanRat β.1) :
      ⁅y, sl3RatE 0 2 (by decide)⁆ = 0 := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨E, hE_mem⟩ : rootSpace sl3CartanRat β.1)
      (by simpa using hE_ne)).mp (finrank_rootSpace_eq_one β.1 (LieSubalgebra.isNonZero_coe_root β)) ⟨y, hy⟩
    have hcy : c • E = y := congrArg Subtype.val hc; rw [← hcy, smul_lie, hE_kill, smul_zero]
  rw [sl3RatPosBase_support] at hα
  rcases Finset.mem_insert.mp hα with rfl | hα2
  · exact hkill (β := sl3RatAlpha1) (sl3RatE_mem_rootSpace (i := 0) (j := 1) (by decide)) (sl3RatE_ne_zero (by decide))
      (sl3RatE_comm_zero (by decide) (by decide) (by decide) (by decide)) hx
  · rw [Finset.mem_singleton.mp hα2] at hx
    exact hkill (β := sl3RatAlpha2) (sl3RatE_mem_rootSpace (i := 1) (j := 2) (by decide)) (sl3RatE_ne_zero (by decide))
      (sl3RatE_comm_zero (by decide) (by decide) (by decide) (by decide)) hx

/-- **Non-Vacuity Check 4 (Rank-2 Adjoint 8D Irrep of `sl₃(ℚ)`):**
`general_weyl_character_and_dimension_formula` applies directly to the rank-2 split semisimple
Lie algebra `SpecialLinear.sl (Fin 3) ℚ` and its 8-dimensional irreducible adjoint representation
with highest root `θ = α₁ + α₂` (`E₀₂`), proving both forms of the Weyl character formula and
`finrank = 8 = weylDim sl3RatPosBase θ`. -/
theorem sl3_rat_adjoint_weyl_dimension_check :
    letI : Finite (IsKilling.rootSystem sl3CartanRat).weylGroup := finite_weylGroup (P := IsKilling.rootSystem sl3CartanRat)
    letI : Fintype (IsKilling.rootSystem sl3CartanRat).weylGroup := Fintype.ofFinite (IsKilling.rootSystem sl3CartanRat).weylGroup
    let θ : Dual ℚ sl3CartanRat := sl3RatAlpha12.1.toLinear
    Module.finrank ℚ sl3CartanRat = 2 ∧ sl3RatPosBase.support.card = 2 ∧
    sl3RatPosBase.IsPos sl3RatAlpha12 ∧ θ = sl3RatAlpha1.1.toLinear + sl3RatAlpha2.1.toLinear ∧
    θ (IsKilling.coroot sl3RatAlpha1.1) = 1 ∧ θ (IsKilling.coroot sl3RatAlpha2.1) = 1 ∧
    IsHighestWeightVector sl3RatPosBase (SpecialLinear.single (0 : Fin 3) 2 (by decide) (1 : ℚ)) θ ∧
    weylAlt (IsKilling.rootSystem sl3CartanRat) (weylRho sl3RatPosBase) * formalChar sl3CartanRat (SpecialLinear.sl (Fin 3) ℚ) =
      weylAlt (IsKilling.rootSystem sl3CartanRat) (θ + weylRho sl3RatPosBase) ∧
    weylDenom (IsKilling.rootSystem sl3CartanRat) sl3RatPosBase * formalChar sl3CartanRat (SpecialLinear.sl (Fin 3) ℚ) =
      weylAlt (IsKilling.rootSystem sl3CartanRat) (θ + weylRho sl3RatPosBase) ∧
    Module.finrank ℚ (SpecialLinear.sl (Fin 3) ℚ) = 8 ∧
    (Module.finrank ℚ (SpecialLinear.sl (Fin 3) ℚ) : ℚ) = weylDim sl3RatPosBase θ ∧ weylDim sl3RatPosBase θ = 8 := by
  have : Finite (IsKilling.rootSystem sl3CartanRat).weylGroup := finite_weylGroup (P := IsKilling.rootSystem sl3CartanRat)
  let _ : Fintype (IsKilling.rootSystem sl3CartanRat).weylGroup := Fintype.ofFinite (IsKilling.rootSystem sl3CartanRat).weylGroup
  have hθ_add : sl3RatAlpha12.1.toLinear = sl3RatAlpha1.1.toLinear + sl3RatAlpha2.1.toLinear := by
    ext h; change h.1.val 0 0 - h.1.val 2 2 = (h.1.val 0 0 - h.1.val 1 1) + (h.1.val 1 1 - h.1.val 2 2); ring
  have hpos12 : sl3RatPosBase.IsPos sl3RatAlpha12 := by
    rw [RootPairing.Base.isPos_iff, sl3RatPosBase.height_add hθ_add,
      sl3RatPosBase.height_one_of_mem_support (by rw [sl3RatPosBase_support]; simp),
      sl3RatPosBase.height_one_of_mem_support (by rw [sl3RatPosBase_support]; simp)]; norm_num
  have hcard : sl3RatPosBase.support.card = 2 := by
    rw [sl3RatPosBase_support]; exact Finset.card_pair sl3RatAlpha1_ne_sl3RatAlpha2
  have hrank : Module.finrank ℚ sl3CartanRat = 2 := by
    have hb := Module.finrank_eq_card_basis sl3RatPosBase.toWeightBasis
    rw [Subspace.dual_finrank_eq] at hb; rwa [hb, Fintype.card_coe]
  have hp1 : (sl3RatAlpha12.1.toLinear) (IsKilling.coroot sl3RatAlpha1.1) = 1 := by
    rw [sl3RatAlpha1_coroot]; change (sl3RatHij 0 1).1.val 0 0 - (sl3RatHij 0 1).1.val 2 2 = 1
    rw [sl3RatHij_diag, sl3RatHij_diag]; simp
  have hp2 : (sl3RatAlpha12.1.toLinear) (IsKilling.coroot sl3RatAlpha2.1) = 1 := by
    rw [sl3RatAlpha2_coroot]; change (sl3RatHij 1 2).1.val 0 0 - (sl3RatHij 1 2).1.val 2 2 = 1
    rw [sl3RatHij_diag, sl3RatHij_diag]; simp
  have hv : IsHighestWeightVector sl3RatPosBase (SpecialLinear.single (0 : Fin 3) 2 (by decide) (1 : ℚ))
      sl3RatAlpha12.1.toLinear := sl3RatE02_isHighestWeightVector
  obtain ⟨hchar, hdenom, hdim⟩ := general_weyl_character_and_dimension_formula sl3RatPosBase hv
  have hfr : Module.finrank ℚ (SpecialLinear.sl (Fin 3) ℚ) = 8 := by simpa using sl_finrank_eq 3 (by decide)
  exact ⟨hrank, hcard, hpos12, hθ_add, hp1, hp2, hv, hchar, hdenom, hfr, hdim, by rw [← hdim, hfr]; norm_num⟩

end ConcreteSL3Checks

end
end EverythingIsALie.Lie.GeneralWeylDimensionTheorem
