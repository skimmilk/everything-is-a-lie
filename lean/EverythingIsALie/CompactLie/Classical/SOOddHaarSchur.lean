/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SOOddGroupIrreps
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# All-Rank Compact `SO(2k + 1)` Torus Weyl Character Match, Group Schur, and Haar Vanishing

Establishes uniformly for every rank `k ≥ 1` and every dominant `SO(2k + 1)` weight
`lam : Fin k → ℕ` (`Antitone lam`):
1. Exact torus Weyl character identity (`soOddGroupIrrep_torus_weyl_character`):
   `soOddWeylDenom k θ * Tr(soOddGroupIrrep k lam (soOddTorus k θ)) = soOddWeylAlt k (fun i => lam i + soOddRhoWeight k i) θ`.
2. Lie-algebra differentiation of the planar rotation 1-parameter subgroups `soOddRot k a b hab`
   spanning all of `SOOddC k`, yielding group Schur's lemma `soOddGroupIrrep_schur`.
3. Exact Haar-measure character vanishing (`soOdd_haar_integral_irrep_char`) for any bi-invariant
   Borel probability measure `μ` on `CompactSO (2 * k + 1)` (parameterized over topological/Borel
   group instances so this module composes diamond-free with `CompactSOOddConjugacy.lean`).
4. Concrete sanity checks for `k = 1` (`SO(3)`) and `k = 2` (`SO(5)`).
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing MeasureTheory
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylDimension
  EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
  EverythingIsALie.Lie.SUNRepBridge EverythingIsALie.Lie.UniversalSUNCubicAnomalyBridge

noncomputable section

/-! ### 1. Exact All-Rank Torus Weyl Character Match -/

private def soOddTorusLie (k : ℕ) (θ : Fin k → ℝ) : soOddCartanLie k :=
  ∑ i : Fin k, ((θ i : ℂ) * Complex.I) • soOddCartanH i

private def evalSOOddTorus (k : ℕ) (θ : Fin k → ℝ) :
    AddMonoidAlgebra ℤ (Module.Dual ℂ (soOddCartanLie k)) →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ (Module.Dual ℂ (soOddCartanLie k))
    { toFun := fun μ => Complex.exp ((Multiplicative.toAdd μ) (soOddTorusLie k θ))
      map_one' := by simp
      map_mul' := fun μ ν => by simp [Complex.exp_add] }

private lemma evalSOOddTorus_single (k : ℕ) (θ : Fin k → ℝ) (μ : Module.Dual ℂ (soOddCartanLie k)) (c : ℤ) :
    evalSOOddTorus k θ (AddMonoidAlgebra.single μ c) = (c : ℂ) * Complex.exp (μ (soOddTorusLie k θ)) := by
  simp [evalSOOddTorus]

private lemma soOddWtFun_torusLie (k : ℕ) (c : Fin k → ℂ) (θ : Fin k → ℝ) :
    soOddWtFun c (soOddTorusLie k θ) = ∑ i : Fin k, c i * ((θ i : ℂ) * Complex.I) := by
  simp only [soOddTorusLie, map_sum, map_smul, soOddWtFun_H, smul_eq_mul, mul_comm]

private lemma evalSOOddTorus_weylAlt {k : ℕ} [Fintype (IsKilling.rootSystem (soOddCartanLie k)).weylGroup]
    (s : Fin k → ℕ) (θ : Fin k → ℝ) :
    evalSOOddTorus k θ (WeylDimension.weylAlt (IsKilling.rootSystem (soOddCartanLie k))
      (soOddWtFun fun i => ((2 * s i + 1 : ℕ) : ℂ) / 2)) = soOddWeylAlt k s θ := by
  let eSP : WeylBC k ≃ SignedPerm k :=
    { toFun := fun w => (w.perm.symm, w.flip), invFun := fun p => ⟨p.1.symm, p.2⟩
      left_inv := fun _ => WeylBC.ext (by simp) rfl, right_inv := fun _ => Prod.ext (by simp) rfl }
  let c : Fin k → ℂ := fun i => ((2 * s i + 1 : ℕ) : ℂ) / 2
  have halt : WeylDimension.weylAlt (IsKilling.rootSystem (soOddCartanLie k)) (soOddWtFun c) =
      ∑ w : WeylBC k, (signedPermSign (eSP w)) •
        AddMonoidAlgebra.single (soOddWtFun fun i => (if w.flip i then (-1 : ℂ) else 1) * c (w.perm.symm i)) (1 : ℤ) := by
    unfold WeylDimension.weylAlt; symm
    refine Fintype.sum_equiv (soOddWeylEquiv k).toEquiv _ _ fun w => ?_
    congr 1
    · exact (soOddWeylEquiv_sign w).symm
    · exact congrArg (fun μ => AddMonoidAlgebra.single μ (1 : ℤ)) (soOddWeylEquiv_smul w c).symm
  rw [halt, map_sum]; unfold soOddWeylAlt spAlt
  refine Fintype.sum_equiv eSP _ _ fun w => ?_
  rw [map_zsmul, evalSOOddTorus_single, zsmul_eq_mul, Int.cast_one, one_mul]
  congr 1; rw [soOddWtFun_torusLie, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => congrArg Complex.exp ?_
  change (if w.flip i then (-1 : ℂ) else 1) * (((2 * s (w.perm.symm i) + 1 : ℕ) : ℂ) / 2) * ((θ i : ℂ) * Complex.I) =
    (signedFreq k (w.perm.symm, w.flip) (fun j => 2 * (s j : ℤ) + 1) i : ℂ) * ((θ i / 2 : ℝ) : ℂ) * Complex.I
  unfold signedFreq; cases hb : w.flip i <;> (simp only [hb, ↓reduceIte, Bool.false_eq_true]; push_cast; ring)

private def soOddTorusDiagLieFin (k : ℕ) (θ : Fin k → ℝ) (c : Fin (2 * k + 1)) : ℂ :=
  if h : c.1 < k then (θ ⟨c.1, h⟩ : ℂ) * Complex.I
  else if h2 : c.1 = k then 0 else -((θ ⟨2 * k - c.1, by have := c.isLt; omega⟩ : ℂ) * Complex.I)

private lemma soOddStdMat_torusLie (k : ℕ) (θ : Fin k → ℝ) :
    soOddStdMat k (soOddTorusLie k θ).1 = Matrix.diagonal (soOddTorusDiagLieFin k θ) := by
  have hsum : (soOddTorusLie k θ).1 = ∑ i : Fin k, ((θ i : ℂ) * Complex.I) • soOddH i := by
    change (∑ i : Fin k, ((θ i : ℂ) * Complex.I) • soOddCartanH i : soOddCartanLie k).1 = _
    rw [AddSubmonoidClass.coe_finsetSum]; rfl
  ext a b
  have hstd_sum : soOddStdMat k (soOddTorusLie k θ).1 = ∑ i : Fin k, ((θ i : ℂ) * Complex.I) • soOddStdMat k (soOddH i) := by
    rw [hsum]; clear hsum
    have hlin : ∀ s : Finset (Fin k), soOddStdMat k (∑ i ∈ s, ((θ i : ℂ) * Complex.I) • soOddH i) =
        ∑ i ∈ s, ((θ i : ℂ) * Complex.I) • soOddStdMat k (soOddH i) := fun s => by
      classical induction s using Finset.induction with
      | empty => unfold soOddStdMat; simp
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, soOddStdMat_add, soOddStdMat_smul, ih]
    exact hlin Finset.univ
  rw [hstd_sum, Matrix.sum_apply]
  have hH_entry (i : Fin k) : soOddStdMat k (soOddH i) a b =
      (if a.1 = i.1 ∧ b.1 = i.1 then (1 : ℂ) else 0) + (if a.1 = 2 * k - i.1 ∧ b.1 = 2 * k - i.1 then (-1 : ℂ) else 0) := by
    change (Matrix.diagonal (soOddScaleDiag k) * (soOddH i).val * Matrix.diagonal (soOddScaleInvDiag k)) ((soOddIdxEquiv k).symm a) ((soOddIdxEquiv k).symm b) = _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hHval (p q : SOOddIdx k) : (soOddH i).val p q =
        (if p = Sum.inr (Sum.inl i) ∧ q = Sum.inr (Sum.inl i) then (1 : ℂ) else 0) +
        (if p = Sum.inr (Sum.inr i) ∧ q = Sum.inr (Sum.inr i) then (-1 : ℂ) else 0) := by
      rcases p with ⟨⟩ | p | p <;> rcases q with ⟨⟩ | q | q <;> simp [soOddH, soOddMk, Matrix.single_apply, eq_comm]; split_ifs <;> simp
    have h1 : (soOddIdxEquiv k).symm a = Sum.inr (Sum.inl i) ∧ (soOddIdxEquiv k).symm b = Sum.inr (Sum.inl i) ↔ a.1 = i.1 ∧ b.1 = i.1 := by
      simp only [Equiv.symm_apply_eq]; simp [soOddIdxEquiv, Fin.ext_iff]
    have h2 : (soOddIdxEquiv k).symm a = Sum.inr (Sum.inr i) ∧ (soOddIdxEquiv k).symm b = Sum.inr (Sum.inr i) ↔ a.1 = 2 * k - i.1 ∧ b.1 = 2 * k - i.1 := by
      simp only [Equiv.symm_apply_eq]; simp [soOddIdxEquiv, Fin.ext_iff]
    rw [hHval]; simp only [h1, h2]
    by_cases ha1 : a.1 = i.1 ∧ b.1 = i.1
    · simp [ha1, soOddIdxEquiv, soOddScaleDiag, soOddScaleInvDiag]
    · by_cases ha2 : a.1 = 2 * k - i.1 ∧ b.1 = 2 * k - i.1
      · simp [ha2, soOddIdxEquiv, soOddScaleDiag, soOddScaleInvDiag, show ¬(2 * k - i.1 < k) by omega, show 2 * k - i.1 ≠ k by omega]
      · simp [ha1, ha2]
  simp only [Matrix.smul_apply, smul_eq_mul, hH_entry, mul_add, Finset.sum_add_distrib]
  by_cases hab : a = b
  · subst hab; rw [Matrix.diagonal_apply_eq]; unfold soOddTorusDiagLieFin
    by_cases ha : a.1 < k
    · rw [dif_pos ha]
      have hs1 : ∑ i : Fin k, (θ i : ℂ) * Complex.I * (if a.1 = i.1 ∧ a.1 = i.1 then 1 else 0) = (θ ⟨a.1, ha⟩ : ℂ) * Complex.I := by
        rw [Finset.sum_eq_single ⟨a.1, ha⟩ (fun i _ hi => by simp [show a.1 ≠ i.1 from fun h => hi (Fin.ext h.symm)]) (fun h => absurd (Finset.mem_univ _) h)]; simp
      have hs2 : ∑ i : Fin k, (θ i : ℂ) * Complex.I * (if a.1 = 2 * k - i.1 ∧ a.1 = 2 * k - i.1 then -1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [show a.1 ≠ 2 * k - i.1 by omega]
      rw [hs1, hs2, add_zero]
    · rw [dif_neg ha]; by_cases hak : a.1 = k
      · rw [dif_pos hak]
        have hs1 : ∑ i : Fin k, (θ i : ℂ) * Complex.I * (if a.1 = i.1 ∧ a.1 = i.1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [show a.1 ≠ i.1 by omega]
        have hs2 : ∑ i : Fin k, (θ i : ℂ) * Complex.I * (if a.1 = 2 * k - i.1 ∧ a.1 = 2 * k - i.1 then -1 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [show a.1 ≠ 2 * k - i.1 by omega]
        rw [hs1, hs2, add_zero]
      · rw [dif_neg hak]
        have ha' : 2 * k - a.1 < k := by have := a.isLt; omega
        have hs1 : ∑ i : Fin k, (θ i : ℂ) * Complex.I * (if a.1 = i.1 ∧ a.1 = i.1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [show a.1 ≠ i.1 by omega]
        have hs2 : ∑ i : Fin k, (θ i : ℂ) * Complex.I * (if a.1 = 2 * k - i.1 ∧ a.1 = 2 * k - i.1 then -1 else 0) = -((θ ⟨2 * k - a.1, ha'⟩ : ℂ) * Complex.I) := by
          rw [Finset.sum_eq_single ⟨2 * k - a.1, ha'⟩ (fun i _ hi => by simp [show a.1 ≠ 2 * k - i.1 from fun h => hi (Fin.ext (by dsimp; omega))]) (fun h => absurd (Finset.mem_univ _) h)]
          simp [show 2 * k - (2 * k - a.1) = a.1 by have := a.isLt; omega]
        rw [hs1, hs2, zero_add]
  · rw [Matrix.diagonal_apply_ne _ hab]; have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    have hs1 : ∑ i : Fin k, (θ i : ℂ) * Complex.I * (if a.1 = i.1 ∧ b.1 = i.1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [show ¬(a.1 = i.1 ∧ b.1 = i.1) by omega]
    have hs2 : ∑ i : Fin k, (θ i : ℂ) * Complex.I * (if a.1 = 2 * k - i.1 ∧ b.1 = 2 * k - i.1 then -1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [show ¬(a.1 = 2 * k - i.1 ∧ b.1 = 2 * k - i.1) by omega]
    rw [hs1, hs2, add_zero]

private lemma soOddGroupIrrep_torus_on_weightSpace (k : ℕ) (lam : Fin k → ℕ) (θ : Fin k → ℝ)
    (μ : soOddCartanLie k → ℂ) (v : soOddGroupIrrepSpace k lam)
    (hv : v ∈ genWeightSpace (soOddGroupIrrepSpace k lam) μ) :
    soOddGroupIrrep k lam (soOddTorus k θ) v = Complex.exp (μ (soOddTorusLie k θ)) • v := by
  let ks := soOddFundFactors k lam
  let d : Fin (2 * k + 1) → ℂ := soOddTorusDiagLieFin k θ
  have hdiagL : soOddStdMat k (soOddTorusLie k θ).1 = Matrix.diagonal d := soOddStdMat_torusLie k θ
  have hexp_d : (fun c => Complex.exp (d c)) = soOddTorusDiagFin k θ := funext fun c => by
    unfold d soOddTorusDiagLieFin soOddTorusDiagFin
    by_cases h1 : c.1 < k; · simp [h1]
    · by_cases h2 : c.1 = k <;> simp [h1, h2]
  have hdiagG : (soOddToSU k (soOddTorus k θ)).1 = Matrix.diagonal (fun c => Complex.exp (d c)) := by
    rw [hexp_d]; exact soOddToSU_torus k θ
  let Hsl : slNCartanLie (2 * k + 1) := ⟨soOddToSL k (soOddTorusLie k θ).1, fun a b hab => by
    change soOddStdMat k (soOddTorusLie k θ).1 a b = 0; rw [hdiagL, Matrix.diagonal_apply_ne _ hab]⟩
  let w (α : TensorIdx (2 * k + 1) ks) : ℂ := ∑ r : Fin ks.length, ∑ x ∈ (α r).1, d x
  have hL_coord (u : soOddGroupIrrepSpace k lam) (α : TensorIdx (2 * k + 1) ks) :
      ((LieModule.toEnd ℂ (soOddCartanLie k) (soOddGroupIrrepSpace k lam) (soOddTorusLie k θ) u).1).ofLp α = w α * u.1.ofLp α := by
    change (tensorLieMat ks Hsl.1.val *ᵥ u.1.ofLp) α = _
    rw [tensorLieMat_cartan, Matrix.mulVec_diagonal]; congr 1
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => by change soOddStdMat k (soOddTorusLie k θ).1 x x = d x; rw [hdiagL, Matrix.diagonal_apply_eq]
  have hG_coord (α : TensorIdx (2 * k + 1) ks) :
      ((soOddGroupIrrep k lam (soOddTorus k θ) v).1).ofLp α = Complex.exp (w α) * v.1.ofLp α := by
    change (tensorGroupMat ks (soOddToSU k (soOddTorus k θ)).1 *ᵥ v.1.ofLp) α = _
    rw [hdiagG, tensorGroupMat_diagonal, Matrix.mulVec_diagonal]; congr 1
    simp only [w, Complex.exp_sum]
  obtain ⟨m, hm⟩ := (mem_genWeightSpace _ _ _).mp hv (soOddTorusLie k θ)
  have hpow (n : ℕ) (α : TensorIdx (2 * k + 1) ks) :
      ((((LieModule.toEnd ℂ (soOddCartanLie k) (soOddGroupIrrepSpace k lam) (soOddTorusLie k θ) -
        μ (soOddTorusLie k θ) • (1 : Module.End ℂ (soOddGroupIrrepSpace k lam))) ^ n) v).1).ofLp α =
        (w α - μ (soOddTorusLie k θ)) ^ n * v.1.ofLp α := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      let u := ((LieModule.toEnd ℂ (soOddCartanLie k) (soOddGroupIrrepSpace k lam) (soOddTorusLie k θ) -
        μ (soOddTorusLie k θ) • (1 : Module.End ℂ (soOddGroupIrrepSpace k lam))) ^ n) v
      change ((LieModule.toEnd ℂ (soOddCartanLie k) (soOddGroupIrrepSpace k lam) (soOddTorusLie k θ) u).1).ofLp α -
        μ (soOddTorusLie k θ) * u.1.ofLp α = _
      rw [hL_coord u α, ih]; ring
  apply Subtype.ext; apply WithLp.ofLp_injective; ext α
  rw [hG_coord]; change Complex.exp (w α) * v.1.ofLp α = Complex.exp (μ (soOddTorusLie k θ)) * v.1.ofLp α
  have h0 : (w α - μ (soOddTorusLie k θ)) ^ m * v.1.ofLp α = 0 := by rw [← hpow m α, hm]; rfl
  rcases mul_eq_zero.mp h0 with hw | hv0
  · rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hw)]
  · simp [hv0]

private lemma soOdd_trace_of_directSum_scalar {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (S : ι → Submodule ℂ M) (hds : DirectSum.IsInternal S) (T : Module.End ℂ M) (c : ι → ℂ)
    (hT : ∀ i (v : M), v ∈ S i → T v = c i • v) :
    LinearMap.trace ℂ M T = ∑ i : ι, (Module.finrank ℂ (S i) : ℂ) * c i := by
  let e : (∀ i : ι, S i) ≃ₗ[ℂ] M :=
    (DirectSum.linearEquivFunOnFintype ℂ ι fun i => S i).symm.trans (LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hds)
  let B := (Pi.basis fun i : ι => Module.finBasis ℂ (S i)).map e
  have hB (i : ι) (j : Fin (Module.finrank ℂ (S i))) : B ⟨i, j⟩ ∈ S i := by
    have he : B ⟨i, j⟩ = (Module.finBasis ℂ (S i) j : M) := by
      simp only [B, e, Basis.map_apply, LinearEquiv.trans_apply, Pi.basis_apply, DirectSum.linearEquivFunOnFintype_symm_single]
      exact DirectSum.coeLinearMap_of S i (Module.finBasis ℂ (S i) j)
    rw [he]; exact (Module.finBasis ℂ (S i) j).2
  rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd (j : Fin (Module.finrank ℂ (S i))) : LinearMap.toMatrix B B T ⟨i, j⟩ ⟨i, j⟩ = c i := by
    rw [LinearMap.toMatrix_apply, hT i (B ⟨i, j⟩) (hB i j), map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  simp [Matrix.diag_apply, hd]

private lemma evalSOOddTorus_formalChar_eq_groupChar (k : ℕ) (lam : Fin k → ℕ) (θ : Fin k → ℝ) :
    evalSOOddTorus k θ (formalChar (soOddCartanLie k) (soOddGroupIrrepSpace k lam)) =
      LinearMap.trace ℂ (soOddGroupIrrepSpace k lam) (soOddGroupIrrep k lam (soOddTorus k θ)) := by
  classical
  let M := soOddGroupIrrepSpace k lam
  have hds : DirectSum.IsInternal (fun χ : Weight ℂ (soOddCartanLie k) M => (genWeightSpace M χ).toSubmodule) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieSubmodule.iSupIndep_toSubmodule.mpr <| iSupIndep_genWeightSpace' ℂ (soOddCartanLie k) M)
      (LieSubmodule.iSup_toSubmodule_eq_top.mpr <| iSup_genWeightSpace_eq_top' ℂ (soOddCartanLie k) M)
  have htr : LinearMap.trace ℂ M (soOddGroupIrrep k lam (soOddTorus k θ)) =
      ∑ χ : Weight ℂ (soOddCartanLie k) M, (Module.finrank ℂ (genWeightSpace M χ) : ℂ) * Complex.exp ((χ : soOddCartanLie k → ℂ) (soOddTorusLie k θ)) :=
    soOdd_trace_of_directSum_scalar (fun χ : Weight ℂ (soOddCartanLie k) M => (genWeightSpace M χ).toSubmodule) hds
      (soOddGroupIrrep k lam (soOddTorus k θ)) (fun χ => Complex.exp ((χ : soOddCartanLie k → ℂ) (soOddTorusLie k θ)))
      (fun χ v hv => soOddGroupIrrep_torus_on_weightSpace k lam θ (⇑χ) v hv)
  rw [htr, evalSOOddTorus, AddMonoidAlgebra.lift_apply, Finsupp.sum]; symm
  refine Finset.sum_bij (fun χ _ => Weight.toLinear ℂ (soOddCartanLie k) M χ) (fun χ _ => ?_)
    (fun χ₁ _ χ₂ _ h => by ext H; exact LinearMap.congr_fun h H) (fun μ hμ => ?_) (fun χ _ => by simp [formalChar_apply]; rfl)
  · rw [formalChar_support_iff]; exact χ.2
  · have hne : genWeightSpace M (⇑μ) ≠ ⊥ := (formalChar_support_iff (H := soOddCartanLie k) M μ).mp hμ
    exact ⟨⟨⇑μ, hne⟩, Finset.mem_univ _, LinearMap.ext fun _ => rfl⟩

/-- **Exact All-Rank Torus Weyl Character Match for `CompactSO (2 * k + 1)`:** for every `k ≥ 1`,
every dominant `SO(2k + 1)` weight `lam : Fin k → ℕ` (`Antitone lam`), and every `θ : Fin k → ℝ`,
`soOddWeylDenom k θ * Tr(soOddGroupIrrep k lam (soOddTorus k θ)) = soOddWeylAlt k (lam + ρ) θ`. -/
theorem soOddGroupIrrep_torus_weyl_character {k : ℕ} (hk : 1 ≤ k) {lam : Fin k → ℕ} (hlam : Antitone lam) (θ : Fin k → ℝ) :
    soOddWeylDenom k θ * LinearMap.trace ℂ (soOddGroupIrrepSpace k lam) (soOddGroupIrrep k lam (soOddTorus k θ)) =
      soOddWeylAlt k (fun i => lam i + soOddRhoWeight k i) θ := by
  have : Finite (IsKilling.rootSystem (soOddCartanLie k)).weylGroup := finite_weylGroup_charZero (H := soOddCartanLie k)
  let _ : Fintype (IsKilling.rootSystem (soOddCartanLie k)).weylGroup := Fintype.ofFinite _
  have : LieModule.IsIrreducible ℂ (SOOddC k) (soOddGroupIrrepSpace k lam) := soOddGroupIrrepSpace_isIrreducible hk hlam
  have hW := (complex_weyl_character_and_dimension_formula (soOddPosBase k hk) (soOddIrrepHWVec_isHighestWeightVector hk hlam)).1
  have hev := congrArg (evalSOOddTorus k θ) hW
  rw [map_mul, soOdd_weylRho_eq k hk, evalSOOddTorus_formalChar_eq_groupChar] at hev
  have hsum : soOddWtFun (fun i => (lam i : ℂ)) + soOddWtFun (fun i => ((2 * soOddRhoWeight k i + 1 : ℕ) : ℂ) / 2) =
      soOddWtFun (fun i => ((2 * (lam i + soOddRhoWeight k i) + 1 : ℕ) : ℂ) / 2) :=
    LinearMap.ext fun H => by
      simp only [LinearMap.add_apply, soOddWtFun, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
  rw [hsum, evalSOOddTorus_weylAlt, evalSOOddTorus_weylAlt] at hev
  exact hev

/-! ### 2. Lie-Algebra Differentiation of Planar Rotations and Group Schur's Lemma -/

private lemma commute_soOddC_of_path {k : ℕ} {lam : Fin k → ℕ} (T : Module.End ℂ (soOddGroupIrrepSpace k lam))
    (γ : ℝ → CompactSO (2 * k + 1)) (X : SOOddC k) (h0 : γ 0 = 1)
    (hderiv : ∀ i j, HasDerivAt (fun t : ℝ => (soOddToSU k (γ t)).1 i j) (soOddStdMat k X i j) 0)
    (hcomm : ∀ t : ℝ, T.comp (soOddGroupIrrep k lam (γ t)) = (soOddGroupIrrep k lam (γ t)).comp T) :
    ∀ v : soOddGroupIrrepSpace k lam, T ⁅X, v⁆ = ⁅X, T v⁆ := fun v => by
  let V := soOddIrrepSubmodule k lam; let ks := soOddFundFactors k lam
  let toCLM : (TensorIdx (2 * k + 1) ks → TensorIdx (2 * k + 1) ks → ℂ) →ₗ[ℂ] (TensorSpace (2 * k + 1) ks →L[ℂ] TensorSpace (2 * k + 1) ks) :=
    { toFun := fun M => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of M))
      map_add' := fun M₁ M₂ => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) w = _; rw [map_add]; rfl
      map_smul' := fun c M => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (c • Matrix.of M) w = _; rw [map_smul]; rfl }
  have hP (w : TensorSpace (2 * k + 1) ks) :
      HasDerivAt (fun t : ℝ => tensorGroupAct ks (soOddToSU k (γ t)) w) (⁅X, w⁆) 0 := by
    have hM := hasDerivAt_pi.mpr fun α => hasDerivAt_pi.mpr fun β =>
      hasDerivAt_tensorGroupMat ks (by rw [h0, map_one]; rfl) hderiv α β
    exact (((ContinuousLinearMap.apply ℂ (TensorSpace (2 * k + 1) ks) w).comp (LinearMap.toContinuousLinearMap toCLM)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hM
  let T_ext : TensorSpace (2 * k + 1) ks →L[ℂ] TensorSpace (2 * k + 1) ks :=
    (V.toSubmodule.subtypeL.comp (LinearMap.toContinuousLinearMap T)).comp V.toSubmodule.orthogonalProjectionOnto
  have hT_ext (u : soOddGroupIrrepSpace k lam) : T_ext u.1 = (T u).1 := by
    change (T (V.toSubmodule.orthogonalProjectionOnto u.1)).1 = (T u).1
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u]
  have hL : HasDerivAt (fun t : ℝ => T_ext (tensorGroupAct ks (soOddToSU k (γ t)) v.1)) (T_ext ⁅X, v.1⁆) 0 :=
    (T_ext.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hP v.1)
  have hR : HasDerivAt (fun t : ℝ => tensorGroupAct ks (soOddToSU k (γ t)) (T v).1) (⁅X, (T v).1⁆) 0 := hP (T v).1
  have hfun : (fun t : ℝ => T_ext (tensorGroupAct ks (soOddToSU k (γ t)) v.1)) = fun t => tensorGroupAct ks (soOddToSU k (γ t)) (T v).1 := funext fun t => by
    have h1 := congrArg Subtype.val (LinearMap.congr_fun (hcomm t) v)
    change (T (soOddGroupIrrep k lam (γ t) v)).1 = tensorGroupAct ks (soOddToSU k (γ t)) (T v).1 at h1
    rw [← h1, ← hT_ext]; rfl
  rw [hfun] at hL
  exact Subtype.ext ((hT_ext ⁅X, v⁆).symm.trans (hL.unique hR))

private lemma soOdd_skew_E_symm {k : ℕ} (a b : Fin (2 * k + 1)) :
    (Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ))ᵀ = -(Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) := by
  ext r c; simp [Matrix.single_apply, and_comm]

private lemma soOdd_decomp_skew_basis {k : ℕ} (X : SOOddC k) :
    X = ∑ a : Fin (2 * k + 1), ∑ b : Fin (2 * k + 1),
      ((2 : ℂ)⁻¹ * (soOddWittMat k * soOddStdMat k X * (soOddWittMat k)ᴴ) a b) •
        soOddOfSkew k (Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) (soOdd_skew_E_symm a b) := by
  let E (a b : Fin (2 * k + 1)) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ := Matrix.single a b 1 - Matrix.single b a 1
  let A := soOddWittMat k * soOddStdMat k X * (soOddWittMat k)ᴴ
  have hAskew : Aᵀ = -A := soOdd_skew_of_stdMat k X
  have hA_decomp : A = ∑ a : Fin (2 * k + 1), ∑ b : Fin (2 * k + 1), ((2 : ℂ)⁻¹ * A a b) • E a b := Matrix.ext fun r c => by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.sub_apply, Matrix.single_apply, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ a : Fin (2 * k + 1), ∑ b : Fin (2 * k + 1), (2 : ℂ)⁻¹ * A a b * (if a = r ∧ b = c then 1 else 0) = (2 : ℂ)⁻¹ * A r c := by
      rw [Finset.sum_eq_single r (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha]) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    have h2 : ∑ a : Fin (2 * k + 1), ∑ b : Fin (2 * k + 1), (2 : ℂ)⁻¹ * A a b * (if b = r ∧ a = c then 1 else 0) = (2 : ℂ)⁻¹ * A c r := by
      rw [Finset.sum_eq_single c (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha]) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    have hcr : A c r = -A r c := congrFun (congrFun hAskew r) c
    rw [h1, h2, hcr]; ring
  have hStd_inj {Y Z : SOOddC k} (h : soOddStdMat k Y = soOddStdMat k Z) : Y = Z := by
    rw [← soOddOfSkew_stdMat k Y, ← soOddOfSkew_stdMat k Z]
    apply Subtype.ext
    change Matrix.diagonal (soOddScaleInvDiag k) * _ * Matrix.diagonal (soOddScaleDiag k) =
      Matrix.diagonal (soOddScaleInvDiag k) * _ * Matrix.diagonal (soOddScaleDiag k)
    rw [h]
  have hStd_sum (s : Finset (Fin (2 * k + 1))) (f : Fin (2 * k + 1) → SOOddC k) :
      soOddStdMat k (∑ i ∈ s, f i) = ∑ i ∈ s, soOddStdMat k (f i) := by
    induction s using Finset.induction with
    | empty => unfold soOddStdMat; simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, soOddStdMat_add, ih]
  apply hStd_inj
  rw [hStd_sum Finset.univ]
  have hinner (a : Fin (2 * k + 1)) : soOddStdMat k (∑ b : Fin (2 * k + 1), ((2 : ℂ)⁻¹ * A a b) • soOddOfSkew k (E a b) (soOdd_skew_E_symm a b)) =
      ∑ b : Fin (2 * k + 1), ((2 : ℂ)⁻¹ * A a b) • ((soOddWittMat k)ᴴ * E a b * soOddWittMat k) := by
    rw [hStd_sum Finset.univ]
    exact Finset.sum_congr rfl fun b _ => by simp only [soOddStdMat_smul, soOddStdMat_ofSkew]
  rw [Finset.sum_congr rfl fun a _ => hinner a]
  have hW : soOddStdMat k X = (soOddWittMat k)ᴴ * A * soOddWittMat k := by
    simp only [A, Matrix.mul_assoc]; rw [soOddWittMat_conjTranspose_mul, Matrix.mul_one, ← Matrix.mul_assoc, soOddWittMat_conjTranspose_mul, Matrix.one_mul]
  conv_lhs => rw [hW, hA_decomp]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Every `CompactSO (2 * k + 1)`-equivariant endomorphism of `soOddGroupIrrepSpace k lam` is `SOOddC k`-equivariant. -/
theorem commute_soOddC_of_commute_soOdd {k : ℕ} {lam : Fin k → ℕ} (T : Module.End ℂ (soOddGroupIrrepSpace k lam))
    (hcomm : ∀ O : CompactSO (2 * k + 1), T.comp (soOddGroupIrrep k lam O) = (soOddGroupIrrep k lam O).comp T)
    (X : SOOddC k) (v : soOddGroupIrrepSpace k lam) : T ⁅X, v⁆ = ⁅X, T v⁆ := by
  have hterm (a b : Fin (2 * k + 1)) (c : ℂ) (w : soOddGroupIrrepSpace k lam) :
      T ⁅c • soOddOfSkew k (Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) (soOdd_skew_E_symm a b), w⁆ =
      ⁅c • soOddOfSkew k (Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) (soOdd_skew_E_symm a b), T w⁆ := by
    by_cases hab : a = b
    · subst hab
      have h0 : soOddOfSkew k (Matrix.single a a (1 : ℂ) - Matrix.single a a (1 : ℂ)) (soOdd_skew_E_symm a a) = 0 := Subtype.ext <| by
        change Matrix.diagonal (soOddScaleInvDiag k) * ((Matrix.reindexAlgEquiv ℂ ℂ (soOddIdxEquiv k)).symm ((soOddWittMat k)ᴴ * (Matrix.single a a (1 : ℂ) - Matrix.single a a (1 : ℂ)) * soOddWittMat k)) * Matrix.diagonal (soOddScaleDiag k) = 0
        rw [sub_self, Matrix.mul_zero, Matrix.zero_mul, map_zero, Matrix.mul_zero, Matrix.zero_mul]
      rw [h0, smul_zero, zero_lie, zero_lie, map_zero]
    · have hbase := commute_soOddC_of_path T (soOddRot k a b hab)
        (soOddOfSkew k (Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) (soOdd_skew_E_symm a b))
        (soOddRot_zero k a b hab) (fun i j => by rw [soOddStdMat_ofSkew]; exact hasDerivAt_soOddToSU_rot k a b hab i j) (fun _ => hcomm _) w
      simp only [smul_lie, map_smul, hbase]
  rw [soOdd_decomp_skew_basis X]
  have hsum_comm (s : Finset (Fin (2 * k + 1))) (f : Fin (2 * k + 1) → SOOddC k) (hf : ∀ i ∈ s, T ⁅f i, v⁆ = ⁅f i, T v⁆) :
      T ⁅∑ i ∈ s, f i, v⁆ = ⁅∑ i ∈ s, f i, T v⁆ := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, add_lie, add_lie, map_add, hf i (Finset.mem_insert_self i s), ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]
  exact hsum_comm Finset.univ _ fun a _ => hsum_comm Finset.univ _ fun b _ => hterm a b _ v

/-- **All-Rank Group Schur's Lemma for `CompactSO (2 * k + 1)`:** every `CompactSO (2 * k + 1)`-equivariant
endomorphism of `soOddGroupIrrepSpace k lam` (`k ≥ 1`, `Antitone lam`) is a scalar multiple of the identity. -/
theorem soOddGroupIrrep_schur {k : ℕ} (hk : 1 ≤ k) {lam : Fin k → ℕ} (hlam : Antitone lam)
    (P : Module.End ℂ (soOddGroupIrrepSpace k lam))
    (hcomm : ∀ O : CompactSO (2 * k + 1), P.comp (soOddGroupIrrep k lam O) = (soOddGroupIrrep k lam O).comp P) :
    ∃ c : ℂ, P = c • LinearMap.id := by
  have : LieModule.IsIrreducible ℂ (SOOddC k) (soOddGroupIrrepSpace k lam) := soOddGroupIrrepSpace_isIrreducible hk hlam
  have hlie := commute_soOddC_of_commute_soOdd P hcomm
  have hv := soOddIrrepHWVec_isHighestWeightVector hk hlam
  have hPwt : P (soOddIrrepHWVec k lam) ∈ genWeightSpace (soOddGroupIrrepSpace k lam) (⇑(soOddWtFun fun i => (lam i : ℂ))) :=
    (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
      change ⁅(H : SOOddC k), P (soOddIrrepHWVec k lam)⁆ - soOddWtFun (fun i => (lam i : ℂ)) H • P (soOddIrrepHWVec k lam) = 0
      rw [← hlie (H : SOOddC k)]; change P ⁅H, soOddIrrepHWVec k lam⁆ - _ = 0; rw [hv.lie_cartan H, map_smul, sub_self]⟩
  have htop : LieSubmodule.lieSpan ℂ (SOOddC k) {soOddIrrepHWVec k lam} = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot =>
      hv.ne_zero (by have hm : soOddIrrepHWVec k lam ∈ LieSubmodule.lieSpan ℂ (SOOddC k) {soOddIrrepHWVec k lam} := LieSubmodule.subset_lieSpan rfl; rwa [hbot, LieSubmodule.mem_bot] at hm)
  have hspan := cyclic_inf_genWeightSpace_eq_span_singleton (soOddPosBase k hk) hv
  have hmem : P (soOddIrrepHWVec k lam) ∈ Submodule.span ℂ ({soOddIrrepHWVec k lam} : Set (soOddGroupIrrepSpace k lam)) := by
    rw [← hspan]; exact ⟨by rw [htop]; trivial, hPwt⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem; refine ⟨c, ?_⟩
  let Q : Module.End ℂ (soOddGroupIrrepSpace k lam) := P - c • LinearMap.id
  let K : LieSubmodule ℂ (SOOddC k) (soOddGroupIrrepSpace k lam) :=
    { toSubmodule := LinearMap.ker Q
      lie_mem := fun {X w} hw => by
        change Q w = 0 at hw; change Q ⁅X, w⁆ = 0
        have hQ : Q ⁅X, w⁆ = ⁅X, Q w⁆ := by simp only [Q, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hlie, lie_sub, lie_smul]
        rw [hQ, hw, lie_zero] }
  have hhwK : soOddIrrepHWVec k lam ∈ K := by change Q (soOddIrrepHWVec k lam) = 0; simp [Q, hc]
  have hKtop : K = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left fun hbot =>
    hv.ne_zero (by rwa [hbot, LieSubmodule.mem_bot] at hhwK)
  exact LinearMap.ext fun w => sub_eq_zero.mp (by rw [hKtop]; trivial : w ∈ K)

/-! ### 3. All-Rank Haar-Measure Character Vanishing -/

private lemma soOddFundFactors_zero (k : ℕ) : soOddFundFactors k 0 = [] := by
  unfold soOddFundFactors; simp

private lemma soOddGroupIrrep_trivial_char (k : ℕ) (O : CompactSO (2 * k + 1)) :
    LinearMap.trace ℂ (soOddGroupIrrepSpace k 0) (soOddGroupIrrep k 0 O) = 1 := by
  have hks : soOddFundFactors k 0 = [] := soOddFundFactors_zero k
  have hlen : (soOddFundFactors k 0).length = 0 := by rw [hks]; rfl
  have huniq : Unique (TensorIdx (2 * k + 1) (soOddFundFactors k 0)) :=
    ⟨⟨fun r => False.elim (by have := r.isLt; omega)⟩, fun f => funext fun r => False.elim (by have := r.isLt; omega)⟩
  let _ : Unique (TensorIdx (2 * k + 1) (soOddFundFactors k 0)) := huniq
  have hid : soOddGroupIrrep k 0 O = LinearMap.id := by
    apply LinearMap.ext; intro v; apply Subtype.ext; apply WithLp.ofLp_injective; ext α
    change (tensorGroupMat (soOddFundFactors k 0) (soOddToSU k O).1 *ᵥ v.1.ofLp) α = v.1.ofLp α
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, tensorGroupMat]
    have hprod : ∏ r : Fin (soOddFundFactors k 0).length, extMat (2 * k + 1) ((soOddFundFactors k 0).get r) (soOddToSU k O).1 (α r) (huniq.default r) = 1 :=
      Finset.prod_eq_one fun r _ => False.elim (by have := r.isLt; omega)
    rw [hprod, one_mul, huniq.uniq α]
  have hrank : Module.finrank ℂ (soOddGroupIrrepSpace k 0) = 1 := by
    have hle : Module.finrank ℂ (soOddGroupIrrepSpace k 0) ≤ 1 := by
      have h1 := Submodule.finrank_le (soOddIrrepSubmodule k 0).toSubmodule
      rw [finrank_euclideanSpace, Fintype.card_unique] at h1; exact h1
    have hne : soOddIrrepHWVec k 0 ≠ 0 := fun h0 => by
      have := congrArg (fun v : soOddGroupIrrepSpace k 0 => v.1.ofLp (soOddTopIdx k 0)) h0; simp [soOddIrrepHWVec, soOddHWVec] at this
    have hpos : 0 < Module.finrank ℂ (soOddGroupIrrepSpace k 0) :=
      Module.finrank_pos_iff.mpr ⟨⟨soOddIrrepHWVec k 0, 0, hne⟩⟩
    omega
  rw [hid, LinearMap.trace_id, hrank, Nat.cast_one]

private lemma soOddGroupIrrep_hwVec_neg_one {k : ℕ} (hk : 1 ≤ k) {lam : Fin k → ℕ} (hlam : Antitone lam) (hne : lam ≠ 0) :
    soOddGroupIrrep k lam (soOddTorus k (fun i => if i = ⟨0, hk⟩ then Real.pi / (lam ⟨0, hk⟩ : ℝ) else 0)) (soOddIrrepHWVec k lam) =
      (-1 : ℂ) • soOddIrrepHWVec k lam := by
  have hlam0_ne : lam ⟨0, hk⟩ ≠ 0 := by
    intro h0; apply hne; funext i
    have hle := hlam (show (⟨0, hk⟩ : Fin k) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le i.1))
    exact Nat.eq_zero_of_le_zero (h0 ▸ hle)
  have hlam0C : (lam ⟨0, hk⟩ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hlam0_ne
  let θ₀ : Fin k → ℝ := fun i => if i = ⟨0, hk⟩ then Real.pi / (lam ⟨0, hk⟩ : ℝ) else 0
  have h := soOddGroupIrrep_torus_on_weightSpace k lam θ₀ (⇑(soOddWtFun fun i => (lam i : ℂ)))
    (soOddIrrepHWVec k lam) ((soOddIrrepHWVec_isHighestWeightVector hk hlam).mem_genWeightSpace (soOddPosBase k hk))
  rw [h]; congr 1
  rw [soOddWtFun_torusLie, Finset.sum_eq_single ⟨0, hk⟩ (fun i _ hi => by simp [θ₀, hi]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [θ₀, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [show (lam ⟨0, hk⟩ : ℂ) * ((Real.pi : ℂ) / (lam ⟨0, hk⟩ : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I by field_simp [hlam0C],
    Complex.exp_pi_mul_I]

/-- **All-Rank Haar-Measure Schur Vanishing for `CompactSO (2 * k + 1)`:** for every `k ≥ 1`,
dominant weight `lam : Fin k → ℕ` (`Antitone lam`), and any bi-invariant Borel probability
measure `μ` on `CompactSO (2 * k + 1)`,
`∫ O, Tr(soOddGroupIrrep k lam O) ∂μ = if lam = 0 then 1 else 0`. -/
theorem soOdd_haar_integral_irrep_char {k : ℕ} (hk : 1 ≤ k) {lam : Fin k → ℕ} (hlam : Antitone lam)
    [IsTopologicalGroup (CompactSO (2 * k + 1))] [MeasurableSpace (CompactSO (2 * k + 1))]
    [BorelSpace (CompactSO (2 * k + 1))]
    (μ : Measure (CompactSO (2 * k + 1))) [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    [IsProbabilityMeasure μ] :
    ∫ O : CompactSO (2 * k + 1), LinearMap.trace ℂ (soOddGroupIrrepSpace k lam) (soOddGroupIrrep k lam O) ∂μ =
      if lam = 0 then (1 : ℂ) else 0 := by
  by_cases h0 : lam = 0
  · subst h0; rw [if_pos rfl]
    simp_rw [soOddGroupIrrep_trivial_char k]
    rw [integral_const, probReal_univ, one_smul]
  · rw [if_neg h0]
    let ρ : CompactSO (2 * k + 1) → (soOddGroupIrrepSpace k lam →L[ℂ] soOddGroupIrrepSpace k lam) :=
      fun O => LinearMap.toContinuousLinearMap (soOddGroupIrrep k lam O)
    have hρ_int : Integrable ρ μ :=
      (continuous_soOddGroupIrrep_clm k lam).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let Pclm : soOddGroupIrrepSpace k lam →L[ℂ] soOddGroupIrrepSpace k lam := ∫ O : CompactSO (2 * k + 1), ρ O ∂μ
    have hleft : ∀ h : CompactSO (2 * k + 1), (soOddGroupIrrep k lam h).comp Pclm.toLinearMap = Pclm.toLinearMap := fun h => by
      let L := ContinuousLinearMap.compL ℂ (soOddGroupIrrepSpace k lam) (soOddGroupIrrepSpace k lam) (soOddGroupIrrepSpace k lam) (ρ h)
      have hL_eq : (fun O : CompactSO (2 * k + 1) => L (ρ O)) = fun O => ρ (h * O) := funext fun O => by ext v; simp [L, ρ, map_mul]
      exact congrArg ContinuousLinearMap.toLinearMap
        (by rw [← L.integral_comp_comm hρ_int, hL_eq, integral_mul_left_eq_self ρ h] : L Pclm = Pclm)
    have hright : ∀ h : CompactSO (2 * k + 1), Pclm.toLinearMap.comp (soOddGroupIrrep k lam h) = Pclm.toLinearMap := fun h => by
      let R := (ContinuousLinearMap.compL ℂ (soOddGroupIrrepSpace k lam) (soOddGroupIrrepSpace k lam) (soOddGroupIrrepSpace k lam)).flip (ρ h)
      have hR_eq : (fun O : CompactSO (2 * k + 1) => R (ρ O)) = fun O => ρ (O * h) := funext fun O => by ext v; simp [R, ρ, map_mul]
      exact congrArg ContinuousLinearMap.toLinearMap
        (by rw [← R.integral_comp_comm hρ_int, hR_eq, integral_mul_right_eq_self ρ h] : R Pclm = Pclm)
    obtain ⟨c, hc⟩ := soOddGroupIrrep_schur hk hlam Pclm.toLinearMap fun h => by rw [hright h, hleft h]
    have hc0 : c = 0 := by
      let h₀ : CompactSO (2 * k + 1) := soOddTorus k (fun i => if i = ⟨0, hk⟩ then Real.pi / (lam ⟨0, hk⟩ : ℝ) else 0)
      have heq := LinearMap.congr_fun (hleft h₀) (soOddIrrepHWVec k lam); rw [hc] at heq
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul, h₀,
        soOddGroupIrrep_hwVec_neg_one hk hlam h0, smul_smul] at heq
      have h2 : (2 * c) • soOddIrrepHWVec k lam = 0 := by
        have hsub := sub_eq_zero.mpr heq
        rw [← sub_smul, show c * -1 - c = -(2 * c) by ring, neg_smul, neg_eq_zero] at hsub; exact hsub
      exact (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (soOddIrrepHWVec_isHighestWeightVector hk hlam).ne_zero)).resolve_left (by norm_num)
    let trL : (soOddGroupIrrepSpace k lam →L[ℂ] soOddGroupIrrepSpace k lam) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (soOddGroupIrrepSpace k lam)).comp (ContinuousLinearMap.coeLM ℂ))
    have htr_int : ∫ O : CompactSO (2 * k + 1), LinearMap.trace ℂ (soOddGroupIrrepSpace k lam) (soOddGroupIrrep k lam O) ∂μ = trL Pclm := by
      simpa [trL, ρ] using trL.integral_comp_comm hρ_int
    rw [htr_int]; change LinearMap.trace ℂ (soOddGroupIrrepSpace k lam) Pclm.toLinearMap = 0; rw [hc, hc0, zero_smul, map_zero]

/-! ### 4. Concrete Sanity Checks for `k = 1` (`SO(3)`) and `k = 2` (`SO(5)`) -/

/-- Concrete sanity checks for `SO(3)` (`k = 1`: trivial `![0]` and vector `![1]`) and `SO(5)`
(`k = 2`: trivial `![0, 0]`, vector `![1, 0]`, and adjoint `![1, 1]`). -/
theorem soOdd_haar_schur_sanity
    [IsTopologicalGroup (CompactSO 3)] [MeasurableSpace (CompactSO 3)] [BorelSpace (CompactSO 3)]
    [IsTopologicalGroup (CompactSO 5)] [MeasurableSpace (CompactSO 5)] [BorelSpace (CompactSO 5)]
    (μ₃ : Measure (CompactSO 3)) [Measure.IsMulLeftInvariant μ₃] [Measure.IsMulRightInvariant μ₃] [IsProbabilityMeasure μ₃]
    (μ₅ : Measure (CompactSO 5)) [Measure.IsMulLeftInvariant μ₅] [Measure.IsMulRightInvariant μ₅] [IsProbabilityMeasure μ₅]
    (θ₁ : Fin 1 → ℝ) (θ₂ : Fin 2 → ℝ) :
    (soOddWeylDenom 1 θ₁ * LinearMap.trace ℂ _ (soOddGroupIrrep 1 ![1] (soOddTorus 1 θ₁)) =
      soOddWeylAlt 1 (fun i => (![1] : Fin 1 → ℕ) i + soOddRhoWeight 1 i) θ₁) ∧
    (∫ O : CompactSO 3, LinearMap.trace ℂ _ (soOddGroupIrrep 1 (![0] : Fin 1 → ℕ) O) ∂μ₃ = 1) ∧
    (∫ O : CompactSO 3, LinearMap.trace ℂ _ (soOddGroupIrrep 1 (![1] : Fin 1 → ℕ) O) ∂μ₃ = 0) ∧
    (soOddWeylDenom 2 θ₂ * LinearMap.trace ℂ _ (soOddGroupIrrep 2 ![1, 0] (soOddTorus 2 θ₂)) =
      soOddWeylAlt 2 (fun i => (![1, 0] : Fin 2 → ℕ) i + soOddRhoWeight 2 i) θ₂) ∧
    (∫ O : CompactSO 5, LinearMap.trace ℂ _ (soOddGroupIrrep 2 (![0, 0] : Fin 2 → ℕ) O) ∂μ₅ = 1) ∧
    (∫ O : CompactSO 5, LinearMap.trace ℂ _ (soOddGroupIrrep 2 (![1, 0] : Fin 2 → ℕ) O) ∂μ₅ = 0) ∧
    (∫ O : CompactSO 5, LinearMap.trace ℂ _ (soOddGroupIrrep 2 (![1, 1] : Fin 2 → ℕ) O) ∂μ₅ = 0) := by
  have hA10 : Antitone (![0] : Fin 1 → ℕ) := fun i j _ => by fin_cases i; fin_cases j; exact le_rfl
  have hA11 : Antitone (![1] : Fin 1 → ℕ) := fun i j _ => by fin_cases i; fin_cases j; exact le_rfl
  have hA200 : Antitone (![0, 0] : Fin 2 → ℕ) := fun i j _ => by fin_cases i <;> fin_cases j <;> simp
  have hA210 : Antitone (![1, 0] : Fin 2 → ℕ) := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
  have hA211 : Antitone (![1, 1] : Fin 2 → ℕ) := fun i j _ => by fin_cases i <;> fin_cases j <;> simp
  have h01 : (![0] : Fin 1 → ℕ) = 0 := funext fun i => by fin_cases i; rfl
  have h11 : (![1] : Fin 1 → ℕ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have h002 : (![0, 0] : Fin 2 → ℕ) = 0 := funext fun i => by fin_cases i <;> rfl
  have h102 : (![1, 0] : Fin 2 → ℕ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have h112 : (![1, 1] : Fin 2 → ℕ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  refine ⟨soOddGroupIrrep_torus_weyl_character (k := 1) le_rfl hA11 θ₁,
    by rw [soOdd_haar_integral_irrep_char (k := 1) le_rfl hA10 μ₃, if_pos h01],
    by rw [soOdd_haar_integral_irrep_char (k := 1) le_rfl hA11 μ₃, if_neg h11],
    soOddGroupIrrep_torus_weyl_character (k := 2) (by omega) hA210 θ₂,
    by rw [soOdd_haar_integral_irrep_char (k := 2) (by omega) hA200 μ₅, if_pos h002],
    by rw [soOdd_haar_integral_irrep_char (k := 2) (by omega) hA210 μ₅, if_neg h102],
    by rw [soOdd_haar_integral_irrep_char (k := 2) (by omega) hA211 μ₅, if_neg h112]⟩

end
end EverythingIsALie.CompactLie