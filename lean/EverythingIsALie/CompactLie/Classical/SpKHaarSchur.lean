/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SpKGroupIrreps
import EverythingIsALie.CompactLie.Classical.Sp2HaarSchur
import Mathlib.MeasureTheory.Group.Integral

/-!
# All-Rank `CompactSp k` (`k ≥ 1`) Torus Weyl Character Match and Haar-Measure Schur Vanishing

For every `k ≥ 1` and every dominant weight `lam : Fin k → ℕ` (`Antitone lam`):
1. Proves the all-rank `C_k` torus Weyl character identity `spKGroupIrrep_torus_weyl_character`:
   `spWeylDenom k θ * Tr(spKGroupIrrep k hk lam hlam (spTorus k θ)) = spWeylAlt k (fun i => lam i + (k - i.1)) θ`.
2. Differentiates all `2k² + k` compact 1-parameter subgroups in `CompactSp k` to prove the
   all-rank group Schur's lemma `spKGroupIrrep_schur`.
3. Proves exact Haar-measure Schur vanishing `spK_haar_integral_irrep_char` against ANY bi-invariant
   Borel probability measure `μ` on `CompactSp k`, together with `compact_spK_haar_schur_master`
   and concrete sanity checks for `k = 1, 2, 3`.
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
open EverythingIsALie.Lie.SUNRepBridge EverythingIsALie.Lie.SUNExteriorAndSymRepBridge

noncomputable section

private abbrev Mat2kHS (k : ℕ) := Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ
local instance sp2kRoot_decEq_hs (k : ℕ) : DecidableEq (sp2kCartanLie k).root := Classical.decEq _

/-! ### 1. All-Rank Torus Weyl Character Match (`spKGroupIrrep_torus_weyl_character`) -/

/-- Cartan generator `∑ i, (θ i * I) • sp2kCartanH i` corresponding to `spTorus k θ`. -/
def spKTorusLie (k : ℕ) (θ : Fin k → ℝ) : sp2kCartanLie k :=
  ∑ i : Fin k, ((θ i : ℂ) * Complex.I) • sp2kCartanH i

/-- Ring homomorphism evaluating a formal character on the Cartan torus `spTorus k θ`. -/
def evalSpKTorus (k : ℕ) (θ : Fin k → ℝ) :
    AddMonoidAlgebra ℤ (Module.Dual ℂ (sp2kCartanLie k)) →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ (Module.Dual ℂ (sp2kCartanLie k))
    { toFun := fun μ => Complex.exp ((Multiplicative.toAdd μ) (spKTorusLie k θ))
      map_one' := by simp
      map_mul' := fun μ ν => by simp [Complex.exp_add] }

private lemma evalSpKTorus_single (k : ℕ) (θ : Fin k → ℝ) (μ : Module.Dual ℂ (sp2kCartanLie k)) (c : ℤ) :
    evalSpKTorus k θ (AddMonoidAlgebra.single μ c) = (c : ℂ) * Complex.exp (μ (spKTorusLie k θ)) := by
  simp [evalSpKTorus]

private lemma evalSpKTorus_weylAlt [Fintype (IsKilling.rootSystem (sp2kCartanLie k)).weylGroup]
    (m : Fin k → ℤ) (θ : Fin k → ℝ) :
    evalSpKTorus k θ (WeylDimension.weylAlt (IsKilling.rootSystem (sp2kCartanLie k)) (sp2kWtFun fun i => (m i : ℂ))) =
      spAlt k m θ := by
  let eSW : SignedPerm k ≃ WeylBC k :=
    { toFun := fun p => ⟨p.1.symm, p.2⟩, invFun := fun w => (w.perm.symm, w.flip)
      left_inv := fun _ => Prod.ext (by simp) rfl, right_inv := fun _ => WeylBC.ext (by simp) rfl }
  have halt : WeylDimension.weylAlt (IsKilling.rootSystem (sp2kCartanLie k)) (sp2kWtFun fun i => (m i : ℂ)) =
      ∑ p : SignedPerm k, (signedPermSign p) • AddMonoidAlgebra.single (sp2kWtFun fun i => (signedFreq k p m i : ℂ)) (1 : ℤ) := by
    unfold WeylDimension.weylAlt; symm
    refine Fintype.sum_equiv (eSW.trans (sp2kWeylEquiv k).toEquiv) _ _ fun p => ?_
    have h1 := sp2kWeylEquiv_sign (⟨p.1.symm, p.2⟩ : WeylBC k)
    have h2 := sp2kWeylEquiv_smul (⟨p.1.symm, p.2⟩ : WeylBC k) m
    simp only [Equiv.symm_symm] at h1 h2
    simp only [Equiv.trans_apply, eSW, Equiv.coe_fn_mk]
    exact congrArg₂ (· • ·) h1.symm (congrArg (fun μ => AddMonoidAlgebra.single μ (1 : ℤ)) h2.symm)
  rw [halt, map_sum]; unfold spAlt
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_zsmul, evalSpKTorus_single, zsmul_eq_mul, Int.cast_one, one_mul]
  congr 1
  have hval : sp2kWtFun (fun i => (signedFreq k p m i : ℂ)) (spKTorusLie k θ) =
      ∑ i : Fin k, (signedFreq k p m i : ℂ) * (θ i : ℂ) * Complex.I := by
    simp only [spKTorusLie, map_sum, map_smul, sp2kWtFun_H, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hval, Complex.exp_sum]

private lemma spKTorusLie_val {k : ℕ} (θ : Fin k → ℝ) (a b : Fin k ⊕ Fin k) :
    (spKTorusLie k θ).1.val a b =
      Matrix.diagonal (Sum.elim (fun i => (θ i : ℂ) * Complex.I) (fun i => -((θ i : ℂ) * Complex.I))) a b := by
  have hsum : (spKTorusLie k θ).1 = ∑ i : Fin k, ((θ i : ℂ) * Complex.I) • sp2kH i := by
    simp only [spKTorusLie, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]; rfl
  rw [hsum, sp2k_sum_val]
  rcases a with r | r <;> rcases b with c | c <;>
    simp only [Matrix.sum_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, sp2kH, sp2kMk,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.single, Matrix.of_apply,
      Matrix.diagonal_apply, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · by_cases hrc : r = c
    · subst hrc; rw [if_pos rfl, Finset.sum_eq_single r (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · rw [if_neg hrc]; exact Finset.sum_eq_zero fun l _ => by by_cases h : l = r <;> [ (subst h; simp [hrc]); simp [h] ]
  · by_cases hrc : r = c
    · subst hrc; rw [if_pos rfl, Finset.sum_eq_single r (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · rw [if_neg hrc]; exact Finset.sum_eq_zero fun l _ => by by_cases h : l = r <;> [ (subst h; simp [hrc]); simp [h] ]

private lemma spKGroupIrrep_torus_on_weightSpace {k : ℕ} (hk : 1 ≤ k) {lam : Fin k → ℕ} (hlam : Antitone lam)
    (θ : Fin k → ℝ) (χ : sp2kCartanLie k → ℂ) (v : spKGroupIrrepSpace k lam)
    (hv : v ∈ genWeightSpace (spKGroupIrrepSpace k lam) χ) :
    spKGroupIrrep k hk lam hlam (spTorus k θ) v = Complex.exp (χ (spKTorusLie k θ)) • v := by
  let ks := spKFundFactors k lam
  let H := spKTorusLie k θ; let c := χ H
  let d : TensorIdx (2 * k) ks → ℂ := fun α => ∑ r : Fin ks.length, ∑ x ∈ (α r).1, (sp2kCartanToSL H).1.val x x
  have hlie : tensorLieMat ks (sp2kCartanToSL H).1.val = Matrix.diagonal d := tensorLieMat_cartan ks (sp2kCartanToSL H)
  have hdiag : spKStdMat (spTorus k θ) = Matrix.diagonal fun x : Fin (2 * k) => Complex.exp ((sp2kCartanToSL H).1.val x x) := by
    ext a b; change (spTorus k θ).1.1 ((spKFinEquiv k).symm a) ((spKFinEquiv k).symm b) = _
    by_cases hab : a = b
    · subst hab; rw [Matrix.diagonal_apply_eq]
      change Matrix.diagonal (spTorusDiag k θ) ((spKFinEquiv k).symm a) ((spKFinEquiv k).symm a) =
        Complex.exp (H.1.val ((spKFinEquiv k).symm a) ((spKFinEquiv k).symm a))
      rw [Matrix.diagonal_apply_eq, spKTorusLie_val]
      rcases (spKFinEquiv k).symm a with i | i
      · rw [spTorusDiag_inl, Matrix.diagonal_apply_eq, Sum.elim_inl]
      · rw [spTorusDiag_inr, Matrix.diagonal_apply_eq, Sum.elim_inr]
    · have hne : (spKFinEquiv k).symm a ≠ (spKFinEquiv k).symm b := fun h => hab ((spKFinEquiv k).symm.injective h)
      change Matrix.diagonal (spTorusDiag k θ) ((spKFinEquiv k).symm a) ((spKFinEquiv k).symm b) = _
      rw [Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hab]
  have hgrp : tensorGroupMat ks (spKStdMat (spTorus k θ)) = Matrix.diagonal fun α => Complex.exp (d α) := by
    rw [hdiag, tensorGroupMat_diagonal]; congr 1; ext α; simp only [d, Complex.exp_sum]
  obtain ⟨n, hn⟩ := (mem_genWeightSpace _ _ _).mp hv H
  let L : Module.End ℂ (spKGroupIrrepSpace k lam) := LieModule.toEnd ℂ (sp2kCartanLie k) (spKGroupIrrepSpace k lam) H - c • 1
  have hpow : ∀ m : ℕ, ∀ u : spKGroupIrrepSpace k lam, ∀ α : TensorIdx (2 * k) ks,
      ((L ^ m) u).1.ofLp α = (d α - c) ^ m * u.1.ofLp α := fun m => by
    induction m with
    | zero => intro u α; simp
    | succ m ih =>
      intro u α; rw [pow_succ', Module.End.mul_apply, pow_succ]
      have h1 : ∀ w : spKGroupIrrepSpace k lam, (L w).1.ofLp α = (d α - c) * w.1.ofLp α := fun w => by
        change (tensorLieMat ks (sp2kCartanToSL H).1.val *ᵥ w.1.ofLp) α - c * w.1.ofLp α = _
        rw [hlie, Matrix.mulVec_diagonal]; ring
      rw [h1, ih]; ring
  apply Subtype.ext; apply WithLp.ofLp_injective; ext α
  change (tensorGroupMat ks (spKStdMat (spTorus k θ)) *ᵥ v.1.ofLp) α = Complex.exp c * v.1.ofLp α
  rw [hgrp, Matrix.mulVec_diagonal]
  have hw : (d α - c) ^ n * v.1.ofLp α = 0 := by rw [← hpow n v α, show (L ^ n) v = 0 from hn]; rfl
  rcases mul_eq_zero.mp hw with h0 | hv0
  · rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)]
  · simp [hv0]

private lemma spK_trace_of_directSum_scalar {ι M : Type*} [Fintype ι] [DecidableEq ι]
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

private lemma evalSpKTorus_formalChar_eq_groupChar {k : ℕ} (hk : 1 ≤ k) {lam : Fin k → ℕ} (hlam : Antitone lam)
    (θ : Fin k → ℝ) :
    evalSpKTorus k θ (formalChar (sp2kCartanLie k) (spKGroupIrrepSpace k lam)) =
      LinearMap.trace ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrep k hk lam hlam (spTorus k θ)) := by
  classical
  let M := spKGroupIrrepSpace k lam
  have hds : DirectSum.IsInternal (fun χ : Weight ℂ (sp2kCartanLie k) M => (genWeightSpace M χ).toSubmodule) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieSubmodule.iSupIndep_toSubmodule.mpr <| iSupIndep_genWeightSpace' ℂ (sp2kCartanLie k) M)
      (LieSubmodule.iSup_toSubmodule_eq_top.mpr <| iSup_genWeightSpace_eq_top' ℂ (sp2kCartanLie k) M)
  have htr : LinearMap.trace ℂ M (spKGroupIrrep k hk lam hlam (spTorus k θ)) =
      ∑ χ : Weight ℂ (sp2kCartanLie k) M, (Module.finrank ℂ (genWeightSpace M χ) : ℂ) * Complex.exp ((χ : sp2kCartanLie k → ℂ) (spKTorusLie k θ)) :=
    spK_trace_of_directSum_scalar (fun χ : Weight ℂ (sp2kCartanLie k) M => (genWeightSpace M χ).toSubmodule) hds
      (spKGroupIrrep k hk lam hlam (spTorus k θ)) (fun χ => Complex.exp ((χ : sp2kCartanLie k → ℂ) (spKTorusLie k θ)))
      (fun χ v hv => spKGroupIrrep_torus_on_weightSpace hk hlam θ (⇑χ) v hv)
  rw [htr, evalSpKTorus, AddMonoidAlgebra.lift_apply, Finsupp.sum]; symm
  refine Finset.sum_bij (fun χ _ => Weight.toLinear ℂ (sp2kCartanLie k) M χ) (fun χ _ => ?_)
    (fun χ₁ _ χ₂ _ h => by ext H; exact LinearMap.congr_fun h H) (fun μ hμ => ?_) (fun χ _ => by simp [formalChar_apply]; rfl)
  · rw [formalChar_support_iff]; exact χ.2
  · have hne : genWeightSpace M (⇑μ) ≠ ⊥ := (formalChar_support_iff (H := sp2kCartanLie k) M μ).mp hμ
    exact ⟨⟨⇑μ, hne⟩, Finset.mem_univ _, LinearMap.ext fun _ => rfl⟩

/-- **All-Rank Torus Weyl Character Match for `CompactSp k` (`k ≥ 1`):**
for every dominant weight `lam : Fin k → ℕ` (`Antitone lam`),
`spWeylDenom k θ * Tr(spKGroupIrrep k hk lam hlam (spTorus k θ)) = spWeylAlt k (fun i => lam i + (k - i.1)) θ`. -/
theorem spKGroupIrrep_torus_weyl_character {k : ℕ} (hk : 1 ≤ k) {lam : Fin k → ℕ} (hlam : Antitone lam)
    (θ : Fin k → ℝ) :
    spWeylDenom k θ * LinearMap.trace ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrep k hk lam hlam (spTorus k θ)) =
      spWeylAlt k (fun i => lam i + (k - i.1)) θ := by
  have : Finite (IsKilling.rootSystem (sp2kCartanLie k)).weylGroup := finite_weylGroup_charZero (H := sp2kCartanLie k)
  let _ : Fintype (IsKilling.rootSystem (sp2kCartanLie k)).weylGroup := Fintype.ofFinite _
  have : LieModule.IsIrreducible ℂ (Sp2kC k) (spKGroupIrrepSpace k lam) := spKGroupIrrepSpace_isIrreducible hk hlam
  have hW := (complex_weyl_character_and_dimension_formula (sp2kPosBase k hk) (spKIrrepHWVec_isHighestWeightVector hk hlam)).1
  have hev := congrArg (evalSpKTorus k θ) hW
  rw [map_mul, sp2k_weylRho_eq k hk, evalSpKTorus_formalChar_eq_groupChar hk hlam] at hev
  have hrho_cast : (fun i : Fin k => ((k - i.1 : ℕ) : ℂ)) = fun i => (((spRhoWeight k i : ℕ) : ℤ) : ℂ) :=
    funext fun i => by simp [spRhoWeight]
  have hsum : sp2kWtFun (fun i => (lam i : ℂ)) + sp2kWtFun (fun i => ((k - i.1 : ℕ) : ℂ)) =
      sp2kWtFun (fun i => (((lam i + (k - i.1) : ℕ) : ℤ) : ℂ)) :=
    LinearMap.ext fun H => by simp [sp2kWtFun, Finset.sum_add_distrib, add_mul]
  rw [hsum, hrho_cast, evalSpKTorus_weylAlt, evalSpKTorus_weylAlt] at hev
  exact hev

/-- Integer-weight form of `spKGroupIrrep_torus_weyl_character`. -/
theorem spKGroupIrrep_torus_weyl_character_int {k : ℕ} (hk : 1 ≤ k) {lam : Fin k → ℕ} (hlam : Antitone lam)
    (θ : Fin k → ℝ) :
    spWeylDenom k θ * LinearMap.trace ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrep k hk lam hlam (spTorus k θ)) =
      spAlt k (fun i => (lam i : ℤ) + ((k : ℤ) - (i.1 : ℤ))) θ := by
  rw [spKGroupIrrep_torus_weyl_character hk hlam θ, spWeylAlt]
  congr 1; funext i; omega

/-! ### 2. All-Rank Lie Equivariance and Group Schur's Lemma (`spKGroupIrrep_schur`) -/

private lemma spK_commute_pair {k : ℕ} {lam : Fin k → ℕ} {T : Module.End ℂ (spKGroupIrrepSpace k lam)} {A B : Sp2kC k}
    (hsub : ∀ w, T ⁅A - B, w⁆ = ⁅A - B, T w⁆) (hpl : ∀ w, T ⁅Complex.I • (A + B), w⁆ = ⁅Complex.I • (A + B), T w⁆) :
    (∀ w, T ⁅A, w⁆ = ⁅A, T w⁆) ∧ (∀ w, T ⁅B, w⁆ = ⁅B, T w⁆) := by
  have hadd {Y Z : Sp2kC k} (hY : ∀ w, T ⁅Y, w⁆ = ⁅Y, T w⁆) (hZ : ∀ w, T ⁅Z, w⁆ = ⁅Z, T w⁆) (w : spKGroupIrrepSpace k lam) :
      T ⁅Y + Z, w⁆ = ⁅Y + Z, T w⁆ := by rw [add_lie, add_lie, map_add, hY, hZ]
  have hsm {Y : Sp2kC k} (c : ℂ) (hY : ∀ w, T ⁅Y, w⁆ = ⁅Y, T w⁆) (w : spKGroupIrrepSpace k lam) :
      T ⁅c • Y, w⁆ = ⁅c • Y, T w⁆ := by rw [smul_lie, smul_lie, map_smul, hY]
  have hA : A = ((1 : ℂ) / 2) • (A - B) + ((-Complex.I) / 2) • (Complex.I • (A + B)) := by
    rw [smul_smul, show ((-Complex.I) / 2) * Complex.I = (1 : ℂ) / 2 by linear_combination -(1 / 2 : ℂ) * Complex.I_sq]; module
  have hB : B = (-(1 : ℂ) / 2) • (A - B) + ((-Complex.I) / 2) • (Complex.I • (A + B)) := by
    rw [smul_smul, show ((-Complex.I) / 2) * Complex.I = (1 : ℂ) / 2 by linear_combination -(1 / 2 : ℂ) * Complex.I_sq]; module
  exact ⟨fun w => by rw [hA]; exact hadd (hsm _ hsub) (hsm _ hpl) w, fun w => by rw [hB]; exact hadd (hsm _ hsub) (hsm _ hpl) w⟩

private lemma spK_commute_cartan_mix {k : ℕ} {hk : 1 ≤ k} {lam : Fin k → ℕ} {hlam : Antitone lam}
    (T : Module.End ℂ (spKGroupIrrepSpace k lam))
    (hcomm : ∀ U : CompactSp k, T.comp (spKGroupIrrep k hk lam hlam U) = (spKGroupIrrep k hk lam hlam U).comp T) :
    (∀ i : Fin k, ∀ w, T ⁅sp2kH i, w⁆ = ⁅sp2kH i, T w⁆) ∧
    (∀ (i j : Fin k), i ≠ j → ∀ w, T ⁅sp2kE i j, w⁆ = ⁅sp2kE i j, T w⁆) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have hI := spK_commute_of_path (hk := hk) (hlam := hlam) T (fun t => spTorus k (Pi.single i t)) (Complex.I • sp2kH i)
      (by simp [spK_oneParam_laws.2.1]) (fun a b => by
        change HasDerivAt (fun t : ℝ => (spTorus k (Pi.single i t)).1.1 a b) (Complex.I * (sp2kH i).val a b) 0
        rcases a with r | r <;> rcases b with c | c
        · by_cases hrc : r = c
          · subst hrc; simp only [spTorus, Matrix.diagonal_apply_eq, spTorusDiag_inl, sp2kH, sp2kMk, Matrix.fromBlocks_apply₁₁, Matrix.single, Matrix.of_apply, and_self]
            by_cases hri : i = r
            · subst hri; simp only [Pi.single_eq_same, ↓reduceIte, mul_one]; simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
            · simp only [Pi.single_eq_of_ne (Ne.symm hri), hri, ↓reduceIte, mul_zero]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)
          · simp [spTorus, sp2kH, sp2kMk, Matrix.single, hrc, show ¬(i = r ∧ i = c) from fun ⟨h1, h2⟩ => hrc (h1.symm.trans h2)]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)
        · simp [spTorus, sp2kH, sp2kMk]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)
        · simp [spTorus, sp2kH, sp2kMk]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)
        · by_cases hrc : r = c
          · subst hrc; simp only [spTorus, Matrix.diagonal_apply_eq, spTorusDiag_inr, sp2kH, sp2kMk, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.transpose_apply, Matrix.single, Matrix.of_apply, and_self]
            by_cases hri : i = r
            · subst hri; simp only [Pi.single_eq_same, ↓reduceIte, mul_neg, mul_one]; simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).fun_neg).cexp
            · simp only [Pi.single_eq_of_ne (Ne.symm hri), hri, ↓reduceIte, neg_zero, mul_zero]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)
          · simp [spTorus, sp2kH, sp2kMk, Matrix.single, hrc, show ¬(i = c ∧ i = r) from fun ⟨h1, h2⟩ => hrc (h2.symm.trans h1)]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ))
      (fun _ => hcomm _)
    intro w
    have h1 := congrArg (fun u => (-Complex.I) • u) (hI w)
    rw [← map_smul, ← smul_lie, ← smul_lie, smul_smul, show (-Complex.I) * Complex.I = 1 by linear_combination -Complex.I_sq, one_smul] at h1
    exact h1
  · have hsub := spK_commute_of_path (hk := hk) (hlam := hlam) T (spKMix i j hij) (sp2kE i j - sp2kE j i) (spK_oneParam_laws.2.2.2 i j hij).1 (fun a b => by
      rcases a with r | r <;> rcases b with c | c
      · simpa [spKMix, spKMkGroup, sp2kE, sp2kMk] using hasDerivAt_suNRot i j hij r c
      · simp [spKMix, spKMkGroup, sp2kE, sp2kMk]; exact hasDerivAt_const (0 : ℝ) _
      · simp [spKMix, spKMkGroup, sp2kE, sp2kMk]; exact hasDerivAt_const (0 : ℝ) _
      · exact (hasDerivAt_suNRot i j hij r c).congr_deriv (by simp [sp2kE, sp2kMk, Matrix.single, and_comm]; ring)) (fun _ => hcomm _)
    have hpl := spK_commute_of_path (hk := hk) (hlam := hlam) T (spKIMix i j hij) (Complex.I • (sp2kE i j + sp2kE j i))
      (Subtype.ext <| Subtype.ext <| by
        have h0 : (suNIRot i j hij 0).1 = 1 := Matrix.ext fun r c => by
          change (suNBlock i j hij (Real.cos 0) (Complex.I * Real.sin 0) (spK_imag_norm 0)).1 r c = _
          simp only [suNBlock, Matrix.of_apply, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, star_one, star_zero, neg_zero]
          by_cases hri : r = i <;> by_cases hrj : r = j <;> by_cases hci : c = i <;> by_cases hcj : c = j <;>
            simp [hri, hrj, hci, hcj, hij, hij.symm, Matrix.one_apply]
        change Matrix.fromBlocks (suNIRot i j hij 0).1 0 0 (suNIRot i j hij 0).1ᴴ = (1 : Mat2kHS k)
        rw [h0, Matrix.conjTranspose_one, ← Matrix.fromBlocks_one])
      (fun a b => by
        rcases a with r | r <;> rcases b with c | c
        · exact (spK_hasDerivAt_suNIRot i j hij r c).congr_deriv (by simp [sp2kE, sp2kMk, mul_add])
        · simp [spKIMix, spKMkGroup, sp2kE, sp2kMk]; exact hasDerivAt_const (0 : ℝ) _
        · simp [spKIMix, spKMkGroup, sp2kE, sp2kMk]; exact hasDerivAt_const (0 : ℝ) _
        · have hc := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (spK_hasDerivAt_suNIRot i j hij c r)
          exact hc.congr_deriv (by simp [sp2kE, sp2kMk, Matrix.single, Complex.conj_I, and_comm]; split_ifs <;> ring)) (fun _ => hcomm _)
    exact (spK_commute_pair hsub hpl).1

private lemma spK_commute_long {k : ℕ} {hk : 1 ≤ k} {lam : Fin k → ℕ} {hlam : Antitone lam}
    (T : Module.End ℂ (spKGroupIrrepSpace k lam))
    (hcomm : ∀ U : CompactSp k, T.comp (spKGroupIrrep k hk lam hlam U) = (spKGroupIrrep k hk lam hlam U).comp T) (i : Fin k) :
    (∀ w, T ⁅sp2kB i i, w⁆ = ⁅sp2kB i i, T w⁆) ∧ (∀ w, T ⁅sp2kC i i, w⁆ = ⁅sp2kC i i, T w⁆) := by
  have hsub := spK_commute_of_path (hk := hk) (hlam := hlam) T (spKRotLong i) (sp2kB i i - sp2kC i i) (spK_oneParam_laws.2.2.1 i).1 (fun a b => by
    change HasDerivAt (fun t : ℝ => (spKRotLong i t).1.1 a b) ((sp2kB i i).val a b - (sp2kC i i).val a b) 0
    rcases a with r | r <;> rcases b with c | c <;>
      simp only [spKRotLong, spKLong, spKMkGroup, sp2kB, sp2kC, sp2kMk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, sp2kSymSingle, Matrix.of_apply, Matrix.zero_apply,
        Matrix.neg_apply, Matrix.transpose_apply, Complex.star_def, Complex.conj_ofReal, neg_zero, or_self, sub_zero, zero_sub] <;>
      (by_cases hrc : r = c
       · subst hrc; by_cases hri : r = i
         · subst hri; simp only [↓reduceIte, and_self]; first | exact spK_hd_cos | exact spK_hd_sin | exact spK_hd_sin.fun_neg
         · simp only [↓reduceIte, hri, and_self, neg_zero]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)
       · simp only [hrc, ↓reduceIte, neg_zero, show ¬(r = i ∧ c = i) from fun ⟨h1, h2⟩ => hrc (h1.trans h2.symm)]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ))) (fun _ => hcomm _)
  have hpl := spK_commute_of_path (hk := hk) (hlam := hlam) T (spKIRotLong i) (Complex.I • (sp2kB i i + sp2kC i i))
    (Subtype.ext <| Subtype.ext <| by
      change Matrix.fromBlocks _ _ _ _ = (1 : Mat2kHS k); rw [← Matrix.fromBlocks_one]
      congr 1 <;> (ext r c; by_cases hrc : r = c <;> [ (subst hrc; by_cases hri : r = i <;> simp [hri]); simp [hrc] ]))
    (fun a b => by
      change HasDerivAt (fun t : ℝ => (spKIRotLong i t).1.1 a b) (Complex.I * ((sp2kB i i).val a b + (sp2kC i i).val a b)) 0
      rcases a with r | r <;> rcases b with c | c <;>
        simp only [spKIRotLong, spKLong, spKMkGroup, sp2kB, sp2kC, sp2kMk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, sp2kSymSingle, Matrix.of_apply, Matrix.zero_apply,
          Matrix.neg_apply, Matrix.transpose_apply, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul, neg_neg,
          neg_zero, or_self, add_zero, zero_add, mul_zero] <;>
        (by_cases hrc : r = c
         · subst hrc; by_cases hri : r = i
           · subst hri; simp only [↓reduceIte, and_self, mul_one]; first | exact spK_hd_cos | exact spK_hd_Isin
           · simp only [↓reduceIte, hri, and_self, mul_zero]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)
         · simp only [hrc, ↓reduceIte, mul_zero, show ¬(r = i ∧ c = i) from fun ⟨h1, h2⟩ => hrc (h1.trans h2.symm)]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ))) (fun _ => hcomm _)
  exact spK_commute_pair hsub hpl

private lemma spK_commute_short {k : ℕ} {hk : 1 ≤ k} {lam : Fin k → ℕ} {hlam : Antitone lam}
    (T : Module.End ℂ (spKGroupIrrepSpace k lam))
    (hcomm : ∀ U : CompactSp k, T.comp (spKGroupIrrep k hk lam hlam U) = (spKGroupIrrep k hk lam hlam U).comp T)
    (i j : Fin k) (hij : i ≠ j) :
    (∀ w, T ⁅sp2kB i j, w⁆ = ⁅sp2kB i j, T w⁆) ∧ (∀ w, T ⁅sp2kC i j, w⁆ = ⁅sp2kC i j, T w⁆) := by
  have hsub := spK_commute_of_path (hk := hk) (hlam := hlam) T (spKRotShort i j hij) (sp2kB i j - sp2kC i j)
    (Subtype.ext <| Subtype.ext <| by
      change Matrix.fromBlocks _ _ _ _ = (1 : Mat2kHS k); rw [← Matrix.fromBlocks_one]
      congr 1 <;> (ext r c; simp [Matrix.diagonal_apply, Matrix.one_apply]))
    (fun a b => by
      change HasDerivAt (fun t : ℝ => (spKRotShort i j hij t).1.1 a b) ((sp2kB i j).val a b - (sp2kC i j).val a b) 0
      rcases a with r | r <;> rcases b with c | c <;>
        simp only [spKRotShort, spKMkGroup, sp2kB, sp2kC, sp2kMk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
          sp2kSymSingle, Matrix.of_apply, Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply, neg_zero, sub_zero, zero_sub]
      · by_cases hrc : r = c
        · subst hrc; by_cases hrij : r = i ∨ r = j <;> [ (simp only [↓reduceIte, hrij]; exact spK_hd_cos); (simp only [↓reduceIte, hrij]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)) ]
        · simp only [hrc, ↓reduceIte]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)
      · by_cases h1 : (r = i ∧ c = j) ∨ (r = j ∧ c = i) <;> [ (simp only [h1, ↓reduceIte, mul_one]; exact spK_hd_sin); (simp only [h1, ↓reduceIte, mul_zero]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)) ]
      · by_cases h1 : (r = i ∧ c = j) ∨ (r = j ∧ c = i) <;> [ (simp only [h1, ↓reduceIte, mul_one]; exact spK_hd_sin.fun_neg); (simp only [h1, ↓reduceIte, mul_zero, neg_zero]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)) ]
      · by_cases hrc : r = c
        · subst hrc; by_cases hrij : r = i ∨ r = j <;> [ (simp only [↓reduceIte, hrij]; exact spK_hd_cos); (simp only [↓reduceIte, hrij]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)) ]
        · simp only [hrc, ↓reduceIte]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)) (fun _ => hcomm _)
  have hpl := spK_commute_of_path (hk := hk) (hlam := hlam) T (spKIRotShort i j hij) (Complex.I • (sp2kB i j + sp2kC i j))
    (Subtype.ext <| Subtype.ext <| by
      change Matrix.fromBlocks _ _ _ _ = (1 : Mat2kHS k); rw [← Matrix.fromBlocks_one]
      congr 1 <;> (ext r c; simp [Matrix.diagonal_apply, Matrix.one_apply]))
    (fun a b => by
      change HasDerivAt (fun t : ℝ => (spKIRotShort i j hij t).1.1 a b) (Complex.I * ((sp2kB i j).val a b + (sp2kC i j).val a b)) 0
      rcases a with r | r <;> rcases b with c | c <;>
        simp only [spKIRotShort, spKMkGroup, sp2kB, sp2kC, sp2kMk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
          sp2kSymSingle, Matrix.of_apply, Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply, neg_zero, add_zero, zero_add, mul_zero]
      · by_cases hrc : r = c
        · subst hrc; by_cases hrij : r = i ∨ r = j <;> [ (simp only [↓reduceIte, hrij]; exact spK_hd_cos); (simp only [↓reduceIte, hrij]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)) ]
        · simp only [hrc, ↓reduceIte]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)
      · by_cases h1 : (r = i ∧ c = j) ∨ (r = j ∧ c = i) <;> [ (simp only [h1, ↓reduceIte, mul_one]; exact spK_hd_Isin); (simp only [h1, ↓reduceIte, mul_zero]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)) ]
      · by_cases h1 : (r = i ∧ c = j) ∨ (r = j ∧ c = i) <;> [ (simp only [h1, ↓reduceIte, mul_one]; exact spK_hd_Isin); (simp only [h1, ↓reduceIte, mul_zero]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)) ]
      · by_cases hrc : r = c
        · subst hrc; by_cases hrij : r = i ∨ r = j <;> [ (simp only [↓reduceIte, hrij]; exact spK_hd_cos); (simp only [↓reduceIte, hrij]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)) ]
        · simp only [hrc, ↓reduceIte]; exact hasDerivAt_const (0 : ℝ) (_ : ℂ)) (fun _ => hcomm _)
  exact spK_commute_pair hsub hpl

private lemma spK_commute_of_gens {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (Sp2kC k) M] [LieModule ℂ (Sp2kC k) M] (T : Module.End ℂ M)
    (hH : ∀ i : Fin k, ∀ w, T ⁅sp2kH i, w⁆ = ⁅sp2kH i, T w⁆)
    (hE : ∀ i j : Fin k, i ≠ j → ∀ w, T ⁅sp2kE i j, w⁆ = ⁅sp2kE i j, T w⁆)
    (hBC : ∀ i j : Fin k, (∀ w, T ⁅sp2kB i j, w⁆ = ⁅sp2kB i j, T w⁆) ∧ (∀ w, T ⁅sp2kC i j, w⁆ = ⁅sp2kC i j, T w⁆))
    (X : Sp2kC k) (v : M) : T ⁅X, v⁆ = ⁅X, T v⁆ := by
  have hsm {Y : Sp2kC k} (c : ℂ) (hY : ∀ w, T ⁅Y, w⁆ = ⁅Y, T w⁆) (w : M) :
      T ⁅c • Y, w⁆ = ⁅c • Y, T w⁆ := by rw [smul_lie, smul_lie, map_smul, hY]
  have hsum {ι : Type} (s : Finset ι) (f : ι → Sp2kC k) (hf : ∀ a ∈ s, ∀ w, T ⁅f a, w⁆ = ⁅f a, T w⁆) :
      ∀ w, T ⁅∑ a ∈ s, f a, w⁆ = ⁅∑ a ∈ s, f a, T w⁆ := by
    classical induction s using Finset.induction with
    | empty => intro w; rw [Finset.sum_empty, zero_lie, zero_lie, map_zero]
    | insert a s ha ih =>
      intro w; rw [Finset.sum_insert ha, add_lie, add_lie, map_add, hf a (Finset.mem_insert_self a s) w,
        ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)) w]
  have hEall (p : Fin k × Fin k) : ∀ w, T ⁅sp2kE p.1 p.2, w⁆ = ⁅sp2kE p.1 p.2, T w⁆ := by
    by_cases hp : p.1 = p.2
    · have hEH : sp2kE p.1 p.2 = sp2kH p.1 := by rw [← hp]; exact Subtype.ext rfl
      rw [hEH]; exact hH p.1
    · exact hE p.1 p.2 hp
  have h1 := hsum (Finset.univ : Finset (Fin k × Fin k)) (fun p => X.val (Sum.inl p.1) (Sum.inl p.2) • sp2kE p.1 p.2)
    (fun p _ => hsm _ (hEall p))
  have h2 := hsum (Finset.univ : Finset (Sp2kLeIdx k)) (fun p => X.val (Sum.inl p.1.1) (Sum.inr p.1.2) • sp2kB p.1.1 p.1.2)
    (fun p _ => hsm _ (hBC p.1.1 p.1.2).1)
  have h3 := hsum (Finset.univ : Finset (Sp2kLeIdx k)) (fun p => X.val (Sum.inr p.1.1) (Sum.inl p.1.2) • sp2kC p.1.1 p.1.2)
    (fun p _ => hsm _ (hBC p.1.1 p.1.2).2)
  rw [sp2k_decomp X, add_lie, add_lie, add_lie, add_lie, map_add, map_add, h1, h2, h3]

/-- Any `CompactSp k`-equivariant endomorphism of `spKGroupIrrepSpace k lam` is `sp(2k, ℂ)`-equivariant. -/
theorem spK_commute_sp2k_of_commute_spK {k : ℕ} (hk : 1 ≤ k) {lam : Fin k → ℕ} (hlam : Antitone lam)
    (T : Module.End ℂ (spKGroupIrrepSpace k lam))
    (hcomm : ∀ U : CompactSp k, T.comp (spKGroupIrrep k hk lam hlam U) = (spKGroupIrrep k hk lam hlam U).comp T)
    (X : Sp2kC k) (v : spKGroupIrrepSpace k lam) : T ⁅X, v⁆ = ⁅X, T v⁆ := by
  obtain ⟨hH, hE⟩ := spK_commute_cartan_mix T hcomm
  exact spK_commute_of_gens T hH hE (fun i j => if hij : i = j then hij ▸ spK_commute_long T hcomm i else spK_commute_short T hcomm i j hij) X v

/-- **All-Rank Group Schur's Lemma for `CompactSp k` (`k ≥ 1`):** every `CompactSp k`-equivariant
endomorphism of `spKGroupIrrepSpace k lam` is a complex scalar multiple of the identity. -/
theorem spKGroupIrrep_schur {k : ℕ} (hk : 1 ≤ k) {lam : Fin k → ℕ} (hlam : Antitone lam)
    (P : Module.End ℂ (spKGroupIrrepSpace k lam))
    (hcomm : ∀ U : CompactSp k, P.comp (spKGroupIrrep k hk lam hlam U) = (spKGroupIrrep k hk lam hlam U).comp P) :
    ∃ c : ℂ, P = c • LinearMap.id := by
  have : LieModule.IsIrreducible ℂ (Sp2kC k) (spKGroupIrrepSpace k lam) := spKGroupIrrepSpace_isIrreducible hk hlam
  have hsp := spK_commute_sp2k_of_commute_spK hk hlam P hcomm
  have hv := spKIrrepHWVec_isHighestWeightVector hk hlam
  have hPwt : P (spKIrrepHWVec k lam) ∈ genWeightSpace (spKGroupIrrepSpace k lam) (⇑(sp2kWtFun fun i => (lam i : ℂ))) :=
    (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
      change ⁅(H : Sp2kC k), P (spKIrrepHWVec k lam)⁆ - sp2kWtFun (fun i => (lam i : ℂ)) H • P (spKIrrepHWVec k lam) = 0
      rw [← hsp (H : Sp2kC k)]; change P ⁅H, spKIrrepHWVec k lam⁆ - _ = 0; rw [hv.lie_cartan H, map_smul, sub_self]⟩
  have htop : LieSubmodule.lieSpan ℂ (Sp2kC k) {spKIrrepHWVec k lam} = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot =>
      hv.ne_zero (by have hm : spKIrrepHWVec k lam ∈ LieSubmodule.lieSpan ℂ (Sp2kC k) {spKIrrepHWVec k lam} := LieSubmodule.subset_lieSpan rfl; rwa [hbot, LieSubmodule.mem_bot] at hm)
  have hspan := cyclic_inf_genWeightSpace_eq_span_singleton (sp2kPosBase k hk) hv
  have hmem : P (spKIrrepHWVec k lam) ∈ Submodule.span ℂ ({spKIrrepHWVec k lam} : Set (spKGroupIrrepSpace k lam)) := by
    rw [← hspan]; exact ⟨by rw [htop]; trivial, hPwt⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem; refine ⟨c, ?_⟩
  let Q : Module.End ℂ (spKGroupIrrepSpace k lam) := P - c • LinearMap.id
  let K : LieSubmodule ℂ (Sp2kC k) (spKGroupIrrepSpace k lam) :=
    { toSubmodule := LinearMap.ker Q
      lie_mem := fun {X w} hw => by
        change Q w = 0 at hw; change Q ⁅X, w⁆ = 0
        have hQ : Q ⁅X, w⁆ = ⁅X, Q w⁆ := by simp only [Q, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hsp, lie_sub, lie_smul]
        rw [hQ, hw, lie_zero] }
  have hhwK : spKIrrepHWVec k lam ∈ K := by change Q (spKIrrepHWVec k lam) = 0; simp [Q, hc]
  have hKtop : K = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left fun hbot =>
    hv.ne_zero (by rwa [hbot, LieSubmodule.mem_bot] at hhwK)
  exact LinearMap.ext fun w => sub_eq_zero.mp (by rw [hKtop]; trivial : w ∈ K)

/-! ### 3. All-Rank Haar-Measure Schur Vanishing (`spK_haar_integral_irrep_char`) -/

private lemma spKFundFactors_zero (k : ℕ) : spKFundFactors k 0 = [] := by
  unfold spKFundFactors; rw [List.flatMap_eq_nil_iff]; intro j _; split_ifs <;> simp

private lemma spKGroupIrrep_trivial {k : ℕ} (hk : 1 ≤ k) (h0 : Antitone (0 : Fin k → ℕ)) (U : CompactSp k) :
    spKGroupIrrep k hk 0 h0 U = LinearMap.id := by
  apply LinearMap.ext; intro v; apply Subtype.ext; apply WithLp.ofLp_injective; ext α
  change (tensorGroupMat (spKFundFactors k 0) (spKStdMat U) *ᵥ v.1.ofLp) α = v.1.ofLp α
  have hlen : (spKFundFactors k 0).length = 0 := by rw [spKFundFactors_zero]; rfl
  have hsub : Subsingleton (TensorIdx (2 * k) (spKFundFactors k 0)) :=
    ⟨fun _ _ => funext fun r => by have := r.isLt; omega⟩
  simp only [Matrix.mulVec, dotProduct, tensorGroupMat]
  rw [Finset.sum_eq_single α (fun β _ hβα => absurd (Subsingleton.elim β α) hβα) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.prod_eq_one (fun r _ => by have := r.isLt; omega), one_mul]

private lemma spKGroupIrrepSpace_zero_finrank {k : ℕ} (hk : 1 ≤ k) (h0 : Antitone (0 : Fin k → ℕ)) :
    Module.finrank ℂ (spKGroupIrrepSpace k 0) = 1 := by
  have hlen : (spKFundFactors k 0).length = 0 := by rw [spKFundFactors_zero]; rfl
  have hcard : Fintype.card (TensorIdx (2 * k) (spKFundFactors k 0)) = 1 := by
    let _ : Unique (TensorIdx (2 * k) (spKFundFactors k 0)) :=
      ⟨⟨fun r => by have := r.isLt; omega⟩, fun _ => funext fun r => by have := r.isLt; omega⟩
    exact Fintype.card_unique
  have hle : Module.finrank ℂ (spKGroupIrrepSpace k 0) ≤ 1 := by
    calc Module.finrank ℂ (spKGroupIrrepSpace k 0) ≤ Module.finrank ℂ (TensorSpace (2 * k) (spKFundFactors k 0)) :=
          Submodule.finrank_le (spKIrrepSubmodule k 0).toSubmodule
      _ = Fintype.card (TensorIdx (2 * k) (spKFundFactors k 0)) := finrank_euclideanSpace
      _ = 1 := hcard
  have hpos : 0 < Module.finrank ℂ (spKGroupIrrepSpace k 0) :=
    Module.finrank_pos_iff.mpr ⟨⟨spKIrrepHWVec k 0, 0, (spKIrrepHWVec_isHighestWeightVector hk h0).ne_zero⟩⟩
  omega

/-- **Exact All-Rank Haar-Measure Schur Vanishing for `CompactSp k` (`k ≥ 1`):**
for ANY bi-invariant Borel probability measure `μ` on `CompactSp k` and every dominant weight
`lam : Fin k → ℕ` (`Antitone lam`), `∫ U, Tr(spKGroupIrrep k hk lam hlam U) ∂μ = 1` if `lam = 0`
and `0` otherwise. -/
theorem spK_haar_integral_irrep_char {k : ℕ} (hk : 1 ≤ k) {lam : Fin k → ℕ} (hlam : Antitone lam)
    (μ : Measure (CompactSp k)) [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    [IsProbabilityMeasure μ] :
    ∫ U : CompactSp k, LinearMap.trace ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrep k hk lam hlam U) ∂μ =
      if lam = 0 then (1 : ℂ) else 0 := by
  by_cases h0 : lam = 0
  · subst h0; rw [if_pos rfl]
    have hconst : (fun U : CompactSp k => LinearMap.trace ℂ (spKGroupIrrepSpace k 0) (spKGroupIrrep k hk 0 hlam U)) = fun _ => 1 :=
      funext fun U => by rw [spKGroupIrrep_trivial hk hlam U, LinearMap.trace_id, spKGroupIrrepSpace_zero_finrank hk hlam]; norm_num
    rw [hconst, integral_const, probReal_univ, one_smul]
  · rw [if_neg h0]
    let i₀ : Fin k := ⟨0, hk⟩
    have hl0 : lam i₀ ≠ 0 := fun hz => h0 (funext fun i => Nat.eq_zero_of_le_zero (hz ▸ hlam (Fin.mk_le_mk.mpr (Nat.zero_le i.1))))
    let ρ : CompactSp k → (spKGroupIrrepSpace k lam →L[ℂ] spKGroupIrrepSpace k lam) :=
      fun U => LinearMap.toContinuousLinearMap (spKGroupIrrep k hk lam hlam U)
    have hρ_int : Integrable ρ μ :=
      (continuous_spKGroupIrrep_clm k hk lam hlam).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let Pclm : spKGroupIrrepSpace k lam →L[ℂ] spKGroupIrrepSpace k lam := ∫ U : CompactSp k, ρ U ∂μ
    have hleft : ∀ h : CompactSp k, (spKGroupIrrep k hk lam hlam h).comp Pclm.toLinearMap = Pclm.toLinearMap := fun h => by
      let L := ContinuousLinearMap.compL ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrepSpace k lam) (spKGroupIrrepSpace k lam) (ρ h)
      have hL_eq : (fun U : CompactSp k => L (ρ U)) = fun U => ρ (h * U) := funext fun U => by ext v; simp [L, ρ, map_mul]
      exact congrArg ContinuousLinearMap.toLinearMap
        (by rw [← L.integral_comp_comm hρ_int, hL_eq, integral_mul_left_eq_self ρ h] : L Pclm = Pclm)
    have hright : ∀ h : CompactSp k, Pclm.toLinearMap.comp (spKGroupIrrep k hk lam hlam h) = Pclm.toLinearMap := fun h => by
      let R := (ContinuousLinearMap.compL ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrepSpace k lam) (spKGroupIrrepSpace k lam)).flip (ρ h)
      have hR_eq : (fun U : CompactSp k => R (ρ U)) = fun U => ρ (U * h) := funext fun U => by ext v; simp [R, ρ, map_mul]
      exact congrArg ContinuousLinearMap.toLinearMap
        (by rw [← R.integral_comp_comm hρ_int, hR_eq, integral_mul_right_eq_self ρ h] : R Pclm = Pclm)
    obtain ⟨c, hc⟩ := spKGroupIrrep_schur hk hlam Pclm.toLinearMap fun h => by rw [hright h, hleft h]
    have hc0 : c = 0 := by
      let θ₀ : Fin k → ℝ := Pi.single i₀ (Real.pi / (lam i₀ : ℝ))
      let h₀ : CompactSp k := spTorus k θ₀
      have hneg : spKGroupIrrep k hk lam hlam h₀ (spKIrrepHWVec k lam) = (-1 : ℂ) • spKIrrepHWVec k lam := by
        rw [spKGroupIrrep_torus_on_weightSpace hk hlam θ₀ (⇑(sp2kWtFun fun i => (lam i : ℂ))) (spKIrrepHWVec k lam)
          ((spKIrrepHWVec_isHighestWeightVector hk hlam).mem_genWeightSpace (sp2kPosBase k hk))]
        congr 1
        have hwt : sp2kWtFun (fun i => (lam i : ℂ)) (spKTorusLie k θ₀) = (Real.pi : ℂ) * Complex.I := by
          simp only [spKTorusLie, map_sum, map_smul, sp2kWtFun_H, smul_eq_mul]
          rw [Finset.sum_eq_single i₀ (fun j _ hj => by simp [θ₀, Pi.single_eq_of_ne hj]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [θ₀, Pi.single_eq_same]; push_cast
          have hl0C : (lam i₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl0
          field_simp [hl0C]
        rw [hwt, Complex.exp_pi_mul_I]
      have heq := LinearMap.congr_fun (hleft h₀) (spKIrrepHWVec k lam); rw [hc] at heq
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul, hneg, smul_smul] at heq
      have h2 : (2 * c) • spKIrrepHWVec k lam = 0 := by
        have hsub := sub_eq_zero.mpr heq
        rw [← sub_smul, show c * -1 - c = -(2 * c) by ring, neg_smul, neg_eq_zero] at hsub; exact hsub
      exact (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (spKIrrepHWVec_isHighestWeightVector hk hlam).ne_zero)).resolve_left (by norm_num)
    let trL : (spKGroupIrrepSpace k lam →L[ℂ] spKGroupIrrepSpace k lam) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (spKGroupIrrepSpace k lam)).comp (ContinuousLinearMap.coeLM ℂ))
    have htr_int : ∫ U : CompactSp k, LinearMap.trace ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrep k hk lam hlam U) ∂μ = trL Pclm := by
      simpa [trL, ρ] using trL.integral_comp_comm hρ_int
    rw [htr_int]; change LinearMap.trace ℂ (spKGroupIrrepSpace k lam) Pclm.toLinearMap = 0; rw [hc, hc0, zero_smul, map_zero]

/-! ### 4. Master Theorem and Concrete Sanity Checks (`k = 1, 2, 3`) -/

/-- **All-Rank Master Theorem for `CompactSp k` (`k ≥ 1`) Continuous Irreducible Representations,
Torus Weyl Character Match, and Haar-Measure Schur Vanishing.** -/
theorem compact_spK_haar_schur_master :
    (∀ (k : ℕ) (hk : 1 ≤ k) (lam : Fin k → ℕ) (hlam : Antitone lam),
      Continuous (fun U : CompactSp k => LinearMap.toContinuousLinearMap (spKGroupIrrep k hk lam hlam U))) ∧
    (∀ (k : ℕ) (hk : 1 ≤ k) (lam : Fin k → ℕ) (hlam : Antitone lam),
      Continuous (fun U : CompactSp k => LinearMap.trace ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrep k hk lam hlam U))) ∧
    (∀ (k : ℕ) (hk : 1 ≤ k) (lam : Fin k → ℕ) (hlam : Antitone lam) (θ : Fin k → ℝ),
      spWeylDenom k θ * LinearMap.trace ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrep k hk lam hlam (spTorus k θ)) =
        spWeylAlt k (fun i => lam i + (k - i.1)) θ) ∧
    (∀ (k : ℕ) (hk : 1 ≤ k) (lam : Fin k → ℕ) (hlam : Antitone lam)
      (P : Module.End ℂ (spKGroupIrrepSpace k lam)),
      (∀ U : CompactSp k, P.comp (spKGroupIrrep k hk lam hlam U) = (spKGroupIrrep k hk lam hlam U).comp P) →
        ∃ c : ℂ, P = c • LinearMap.id) ∧
    (∀ (k : ℕ) (hk : 1 ≤ k) (lam : Fin k → ℕ) (hlam : Antitone lam)
      (μ : Measure (CompactSp k)) [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
      [IsProbabilityMeasure μ],
      ∫ U : CompactSp k, LinearMap.trace ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrep k hk lam hlam U) ∂μ =
        if lam = 0 then (1 : ℂ) else 0) :=
  ⟨continuous_spKGroupIrrep_clm, continuous_spKGroupIrrep_char,
    fun _ hk _ hlam θ => spKGroupIrrep_torus_weyl_character hk hlam θ,
    fun _ hk _ hlam P hcomm => spKGroupIrrep_schur hk hlam P hcomm,
    fun _ hk _ hlam μ _ _ _ => spK_haar_integral_irrep_char hk hlam μ⟩

/-- Concrete sanity checks for `k = 1, 2, 3`: trivial (`lam = 0`) and fundamental (`ω₁`) irreps
satisfy exact Haar-Schur vanishing and the torus Weyl character identity. -/
theorem spK_haar_schur_sanity_1_2_3
    (μ₁ : Measure (CompactSp 1)) [Measure.IsMulLeftInvariant μ₁] [Measure.IsMulRightInvariant μ₁] [IsProbabilityMeasure μ₁]
    (μ₂ : Measure (CompactSp 2)) [Measure.IsMulLeftInvariant μ₂] [Measure.IsMulRightInvariant μ₂] [IsProbabilityMeasure μ₂]
    (μ₃ : Measure (CompactSp 3)) [Measure.IsMulLeftInvariant μ₃] [Measure.IsMulRightInvariant μ₃] [IsProbabilityMeasure μ₃] :
    let fund (k : ℕ) : Fin k → ℕ := fun i => if i.1 = 0 then 1 else 0
    have h0 : ∀ k : ℕ, Antitone (0 : Fin k → ℕ) := fun _ _ _ _ => le_rfl
    have hf : ∀ k : ℕ, Antitone (fund k) := fun _ a b hab => by
      dsimp only [fund]; have : a.1 ≤ b.1 := hab; split_ifs <;> omega
    (∫ U : CompactSp 1, LinearMap.trace ℂ _ (spKGroupIrrep 1 (by omega) 0 (h0 1) U) ∂μ₁ = 1 ∧
     ∫ U : CompactSp 1, LinearMap.trace ℂ _ (spKGroupIrrep 1 (by omega) (fund 1) (hf 1) U) ∂μ₁ = 0 ∧
     ∀ θ, spWeylDenom 1 θ * LinearMap.trace ℂ _ (spKGroupIrrep 1 (by omega) (fund 1) (hf 1) (spTorus 1 θ)) =
       spWeylAlt 1 (fun i => fund 1 i + (1 - i.1)) θ) ∧
    (∫ U : CompactSp 2, LinearMap.trace ℂ _ (spKGroupIrrep 2 (by omega) 0 (h0 2) U) ∂μ₂ = 1 ∧
     ∫ U : CompactSp 2, LinearMap.trace ℂ _ (spKGroupIrrep 2 (by omega) (fund 2) (hf 2) U) ∂μ₂ = 0 ∧
     ∀ θ, spWeylDenom 2 θ * LinearMap.trace ℂ _ (spKGroupIrrep 2 (by omega) (fund 2) (hf 2) (spTorus 2 θ)) =
       spWeylAlt 2 (fun i => fund 2 i + (2 - i.1)) θ) ∧
    (∫ U : CompactSp 3, LinearMap.trace ℂ _ (spKGroupIrrep 3 (by omega) 0 (h0 3) U) ∂μ₃ = 1 ∧
     ∫ U : CompactSp 3, LinearMap.trace ℂ _ (spKGroupIrrep 3 (by omega) (fund 3) (hf 3) U) ∂μ₃ = 0 ∧
     ∀ θ, spWeylDenom 3 θ * LinearMap.trace ℂ _ (spKGroupIrrep 3 (by omega) (fund 3) (hf 3) (spTorus 3 θ)) =
       spWeylAlt 3 (fun i => fund 3 i + (3 - i.1)) θ) := by
  intro fund h0 hf
  have hne (k : ℕ) (hk : 1 ≤ k) : fund k ≠ 0 := fun h => by
    have := congrFun h ⟨0, hk⟩; simp [fund] at this
  exact ⟨⟨by rw [spK_haar_integral_irrep_char (by omega) (h0 1) μ₁]; simp,
          by rw [spK_haar_integral_irrep_char (by omega) (hf 1) μ₁, if_neg (hne 1 (by omega))],
          fun θ => spKGroupIrrep_torus_weyl_character (by omega) (hf 1) θ⟩,
         ⟨by rw [spK_haar_integral_irrep_char (by omega) (h0 2) μ₂]; simp,
          by rw [spK_haar_integral_irrep_char (by omega) (hf 2) μ₂, if_neg (hne 2 (by omega))],
          fun θ => spKGroupIrrep_torus_weyl_character (by omega) (hf 2) θ⟩,
         ⟨by rw [spK_haar_integral_irrep_char (by omega) (h0 3) μ₃]; simp,
          by rw [spK_haar_integral_irrep_char (by omega) (hf 3) μ₃, if_neg (hne 3 (by omega))],
          fun θ => spKGroupIrrep_torus_weyl_character (by omega) (hf 3) θ⟩⟩

end
end EverythingIsALie.CompactLie