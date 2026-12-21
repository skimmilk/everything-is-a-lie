/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.SUNWilsonContinuumLimit
import EverythingIsALie.YangMills2D.Continuum.LieGroupHeatEquation
import EverythingIsALie.YangMills2D.Continuum.SUNRadialLaplacian

/-!
# Exact All-`N`, All-Representation Near-Identity Quadratic Expansion of `SU(N)` Characters

Establishes the exact second-order torus expansion and third-order remainder bound for every
irreducible representation `lam : SUNDomPart N` of `CompactSU N` (`N ≥ 2`):

1. **Torus One-Parameter Subgroups & Exact Quadratic Form (`suNCharQuadForm_eq`):**
   combines explicit `suNBlock` conjugations with `suNGroupLaplacian_suN_char` to prove
   `Tr(dρ_lam(diag(α))²) = (2 d_lam C₂(lam) / (N² - 1)) * ∑_j α_j²` for every zero-sum vector
   `α : Fin N → ℝ` (`∑_j α_j = 0`).
2. **Global Near-Identity Quadratic Expansion (`suN_char_re_quadratic_approx`):**
   uses third-order Taylor bounds along maximal-torus one-parameter subgroups to prove
   `|(d_lam - Re χ_lam(U)) - (2 d_lam C₂(lam) / (N² - 1)) * (N - Re Tr U)| ≤ C_lam * D(U) * √(D(U))`
   for all `U ∈ CompactSU N` with `D(U) = N - Re Tr U ≤ 1 / N²`.
-/

namespace EverythingIsALie.YangMills2D.SUN
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped BigOperators Matrix Real ENNReal
open Filter Topology LieAlgebra LieModule
open EverythingIsALie.Lie EverythingIsALie.Lie.SUNRepBridge
open EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.YangMills2D.FierzIdentities
open EverythingIsALie.YangMills2D.LieGroupHeatEquation
open EverythingIsALie.YangMills2D.GrossWittenWadia

noncomputable section

/-! ### 1. Torus One-Parameter Subgroups, `suNBlock` Conjugations, and Exact Quadratic Form -/

private def suNDiagSL (N : ℕ) (α : Fin N → ℝ) (hα : ∑ j : Fin N, α j = 0) : SL N :=
  ⟨Matrix.diagonal (fun j => (α j : ℂ)), LinearMap.mem_ker.mpr <| by
    change (Matrix.diagonal (fun j => (α j : ℂ))).trace = 0
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hα, Complex.ofReal_zero]⟩

private def suNDiagOneParam (N : ℕ) (α : Fin N → ℝ) (t : ℝ) : CompactSU N :=
  suNTorusProj N (fun j => t * α j)

private lemma suNDiagOneParam_val {N : ℕ} (hN : 1 ≤ N) {α : Fin N → ℝ} (hα : ∑ j : Fin N, α j = 0) (t : ℝ) :
    (suNDiagOneParam N α t).1 = Matrix.diagonal (fun j => Complex.exp ((t * α j : ℝ) * Complex.I)) := by
  have havg : suNAngleAvg N (fun j => t * α j) = 0 := by unfold suNAngleAvg; rw [← Finset.mul_sum, hα, mul_zero, zero_div]
  ext r c; change (suNTorus N (suNTorusProjAngles N (fun j => t * α j))).1 r c = _
  by_cases hrc : r = c
  · subst hrc; simp only [suNTorus, Matrix.diagonal_apply_eq, suNTorusDiag_eq, suNAngle_suNTorusProjAngles hN, havg, sub_zero]
  · simp [suNTorus, hrc]

private lemma suNDiagOneParam_zero {N : ℕ} (hN : 1 ≤ N) {α : Fin N → ℝ} (hα : ∑ j : Fin N, α j = 0) :
    suNDiagOneParam N α 0 = 1 := by
  apply Subtype.ext; rw [suNDiagOneParam_val hN hα 0]; ext r c; by_cases hrc : r = c <;> simp [hrc]

private lemma suNDiagOneParam_add {N : ℕ} (hN : 1 ≤ N) {α : Fin N → ℝ} (hα : ∑ j : Fin N, α j = 0) (s t : ℝ) :
    suNDiagOneParam N α (s + t) = suNDiagOneParam N α s * suNDiagOneParam N α t := by
  apply Subtype.ext; change (suNDiagOneParam N α (s + t)).1 = (suNDiagOneParam N α s).1 * (suNDiagOneParam N α t).1
  rw [suNDiagOneParam_val hN hα, suNDiagOneParam_val hN hα, suNDiagOneParam_val hN hα, Matrix.diagonal_mul_diagonal]
  congr 1; funext j; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma hasDerivAt_suNDiagOneParam {N : ℕ} (hN : 1 ≤ N) {α : Fin N → ℝ} (hα : ∑ j : Fin N, α j = 0) (r c : Fin N) :
    HasDerivAt (fun t : ℝ => (suNDiagOneParam N α t).1 r c) ((Complex.I • suNDiagSL N α hα).1 r c) 0 := by
  simp_rw [suNDiagOneParam_val hN hα]
  by_cases hrc : r = c
  · subst hrc; simp only [Matrix.diagonal_apply_eq, SetLike.val_smul, suNDiagSL, Matrix.smul_apply, smul_eq_mul]
    have hlin : HasDerivAt (fun t : ℝ => ((t * α r : ℝ) : ℂ) * Complex.I) (Complex.I * (α r : ℂ)) 0 :=
      (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (α r : ℂ)).mul_const Complex.I).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by push_cast; rfl) |>.congr_deriv (by simp [mul_comm])
    simpa [mul_comm] using hlin.cexp
  · simp only [Matrix.diagonal_apply_ne _ hrc, SetLike.val_smul, suNDiagSL, Matrix.smul_apply, smul_eq_mul, mul_zero]
    exact hasDerivAt_const (0 : ℝ) (0 : ℂ)

/-- Real quadratic form `Tr(dρ_lam(diag(α))²)` on the zero-sum Cartan hyperplane `∑ α_j = 0`. -/
def suNCharQuadForm {N : ℕ} (_hN : 2 ≤ N) (lam : SUNDomPart N) (α : Fin N → ℝ) (hα : ∑ j : Fin N, α j = 0) : ℝ :=
  (LinearMap.trace ℂ (SUNIrrepSpace N lam.val)
    (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (suNDiagSL N α hα) *
      LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (suNDiagSL N α hα))).re

private lemma suNCharQuadForm_eq_neg_second_deriv {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N)
    {α : Fin N → ℝ} (hα : ∑ j : Fin N, α j = 0) :
    deriv (fun s => deriv (fun t => ((suNYM2DSystem N hN).char lam (suNDiagOneParam N α (s + t))).re) 0) 0 =
      -suNCharQuadForm hN lam α hα := by
  have hd0 := hasDerivAt_suNDiagOneParam (by omega : 1 ≤ N) hα
  have h1 (s : ℝ) : deriv (fun t => ((suNYM2DSystem N hN).char lam (suNDiagOneParam N α (s + t))).re) 0 =
      (LinearMap.trace ℂ (SUNIrrepSpace N lam.val)
        (suNGroupIrrep N hN lam.val (lam.dom hN) (suNDiagOneParam N α s) *
          LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNDiagSL N α hα))).re := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_suN_char_oneParam hN lam (suNDiagOneParam_zero (by omega) hα)
        (suNDiagOneParam_add (by omega) hα) hd0 (suNDiagOneParam N α s) 0)
    change HasDerivAt (fun t => ((suNYM2DSystem N hN).char lam (suNDiagOneParam N α s * suNDiagOneParam N α t)).re) _ 0 at h
    have h' : HasDerivAt (fun t => ((suNYM2DSystem N hN).char lam (suNDiagOneParam N α (s + t))).re) _ 0 :=
      h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by dsimp only; rw [suNDiagOneParam_add (by omega) hα])
    rw [suNDiagOneParam_zero (by omega) hα, mul_one] at h'; exact h'.deriv
  simp_rw [h1]
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_suN_char_oneParam_second hN lam (suNDiagOneParam_zero (by omega) hα)
      (suNDiagOneParam_add (by omega) hα) hd0 1 0)
  change HasDerivAt (fun t => (LinearMap.trace ℂ _ (suNGroupIrrep N hN lam.val (lam.dom hN) (1 * suNDiagOneParam N α t) * _)).re) _ 0 at h2
  simp only [one_mul, suNDiagOneParam_zero (by omega) hα, map_one, one_mul] at h2
  rw [h2.deriv, suNCharQuadForm]; change (LinearMap.trace ℂ _ _).re = _
  rw [map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, Complex.neg_re]

private lemma suNBlock_mul_suNBlock_eq_diag_mul {N : ℕ} {p q : Fin N} (hpq : p ≠ q)
    {a₁ b₁ a₂ b₂ l₁ l₂ : ℂ} (h₁ : a₁ * star a₁ + b₁ * star b₁ = 1) (h₂ : a₂ * star a₂ + b₂ * star b₂ = 1)
    (e11 : a₁ * a₂ + b₁ * (-star b₂) = l₁ * a₁) (e12 : a₁ * b₂ + b₁ * star a₂ = l₁ * b₁)
    (e21 : (-star b₁) * a₂ + star a₁ * (-star b₂) = l₂ * (-star b₁)) (e22 : (-star b₁) * b₂ + star a₁ * star a₂ = l₂ * star a₁) :
    (suNBlock p q hpq a₁ b₁ h₁).1 * (suNBlock p q hpq a₂ b₂ h₂).1 =
      Matrix.diagonal (fun j => if j = p then l₁ else if j = q then l₂ else 1) * (suNBlock p q hpq a₁ b₁ h₁).1 := by
  ext r c; rw [Matrix.mul_apply, Matrix.diagonal_mul]
  by_cases hrp : r = p
  · subst hrp
    rw [← Finset.sum_subset (Finset.subset_univ ({r, q} : Finset (Fin N))) (fun k _ hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [suNBlock, hk.1, hk.2, Ne.symm hk.1]), Finset.sum_pair hpq]
    by_cases hcr : c = r; · subst hcr; simpa [suNBlock, hpq.symm] using e11
    by_cases hcq : c = q; · subst hcq; simpa [suNBlock, hpq.symm] using e12
    simp [suNBlock, hcr, hcq, Ne.symm hcr, Ne.symm hcq, hpq, hpq.symm]
  · by_cases hrq : r = q
    · subst hrq
      rw [← Finset.sum_subset (Finset.subset_univ ({p, r} : Finset (Fin N))) (fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [suNBlock, hrp, hk.1, hk.2, Ne.symm hk.2]), Finset.sum_pair hpq]
      by_cases hcp : c = p; · subst hcp; simpa [suNBlock, hpq, hpq.symm] using e21
      by_cases hcr : c = r; · subst hcr; simpa [suNBlock, hpq, hpq.symm] using e22
      simp [suNBlock, hcp, hcr, Ne.symm hcp, Ne.symm hcr, hpq, hpq.symm]
    · rw [Finset.sum_eq_single r (fun k _ hkr => by simp [suNBlock, hrp, hrq, Ne.symm hkr]) (fun h => absurd (Finset.mem_univ _) h)]
      by_cases hrc : r = c <;> [ (subst hrc; simp [suNBlock, hrp, hrq]); simp [suNBlock, hrp, hrq, hrc] ]

private lemma suNRot_pi_div_two_mul_diag {N : ℕ} (a b : Fin N) (hab : a ≠ b) (d : Fin N → ℂ) :
    (suNRot a b hab (Real.pi / 2)).1 * Matrix.diagonal d =
      Matrix.diagonal (d ∘ Equiv.swap a b) * (suNRot a b hab (Real.pi / 2)).1 := by
  ext r c; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [suNRot, suNBlock, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero,
    Complex.ofReal_one, star_one, star_zero, Matrix.of_apply, Function.comp_apply]
  by_cases h1 : r = a ∧ c = a; · rcases h1 with ⟨rfl, rfl⟩; simp
  by_cases h2 : r = a ∧ c = b; · rcases h2 with ⟨rfl, rfl⟩; simp [hab.symm]
  by_cases h3 : r = b ∧ c = a; · rcases h3 with ⟨rfl, rfl⟩; simp [hab, hab.symm]
  by_cases h4 : r = b ∧ c = b; · rcases h4 with ⟨rfl, rfl⟩; simp [hab.symm]
  by_cases hrc : r = c
  · subst hrc; simp [h2, h3, Equiv.swap_apply_of_ne_of_ne (fun h => h1 ⟨h, h⟩) (fun h => h4 ⟨h, h⟩)]
  · simp [h1, h2, h3, h4, hrc]

private lemma suNCharQuadForm_swap {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N)
    {α : Fin N → ℝ} (hα : ∑ j : Fin N, α j = 0) (a b : Fin N) (hab : a ≠ b) :
    suNCharQuadForm hN lam (α ∘ Equiv.swap a b) ((Equiv.sum_comp (Equiv.swap a b) α).trans hα) =
      suNCharQuadForm hN lam α hα := by
  let W := suNRot a b hab (Real.pi / 2)
  have hα' : ∑ j : Fin N, (α ∘ Equiv.swap a b) j = 0 := (Equiv.sum_comp (Equiv.swap a b) α).trans hα
  have hconj (u : ℝ) : W * suNDiagOneParam N α u * W⁻¹ = suNDiagOneParam N (α ∘ Equiv.swap a b) u := by
    rw [mul_inv_eq_iff_eq_mul]; apply Subtype.ext
    change W.1 * (suNDiagOneParam N α u).1 = (suNDiagOneParam N (α ∘ Equiv.swap a b) u).1 * W.1
    rw [suNDiagOneParam_val (by omega) hα u, suNDiagOneParam_val (by omega) hα' u]
    exact suNRot_pi_div_two_mul_diag a b hab _
  have hch (u : ℝ) : ((suNYM2DSystem N hN).char lam (suNDiagOneParam N (α ∘ Equiv.swap a b) u)).re =
      ((suNYM2DSystem N hN).char lam (suNDiagOneParam N α u)).re := by rw [← hconj u, (suNYM2DSystem N hN).char_conj]
  have h2 := suNCharQuadForm_eq_neg_second_deriv hN lam hα'; have h1 := suNCharQuadForm_eq_neg_second_deriv hN lam hα
  simp_rw [hch] at h2; linarith

private def suNElemDiag (N : ℕ) (j : Fin N) : Fin N → ℝ := fun k => (if k = j then (1 : ℝ) else 0) - 1 / (N : ℝ)

private lemma suNElemDiag_sum {N : ℕ} (hN : 1 ≤ N) (j : Fin N) : ∑ k : Fin N, suNElemDiag N j k = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [suNElemDiag, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN0]; ring

private lemma suNElemDiag_pair_sum {N : ℕ} (hN : 1 ≤ N) (j k : Fin N) :
    ∑ r : Fin N, (suNElemDiag N j + suNElemDiag N k) r = 0 := by simp [Finset.sum_add_distrib, suNElemDiag_sum hN]

private lemma slN_sum_coe {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SL N) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical induction s using Finset.induction with | empty => simp | insert x s hx ih => simp [Finset.sum_insert hx, ih]

private lemma suNCharQuadForm_eq_const_mul_sum_sq {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) :
    ∃ c : ℝ, ∀ (α : Fin N → ℝ) (hα : ∑ j : Fin N, α j = 0), suNCharQuadForm hN lam α hα = c * ∑ j : Fin N, α j ^ 2 := by
  have h1 : 1 ≤ N := by omega
  let dρ := LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val)
  let H : Fin N → SL N := fun j => suNDiagSL N (suNElemDiag N j) (suNElemDiag_sum h1 j)
  let M : Fin N → Fin N → ℝ := fun j k => (LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (dρ (H j) * dρ (H k))).re
  have hM_symm (j k : Fin N) : M j k = M k j := by dsimp only [M]; rw [LinearMap.trace_mul_comm]
  have hQ_expand (α : Fin N → ℝ) (hα : ∑ j : Fin N, α j = 0) : suNCharQuadForm hN lam α hα = ∑ j : Fin N, ∑ k : Fin N, α j * α k * M j k := by
    have hY : suNDiagSL N α hα = ∑ j : Fin N, (α j : ℂ) • H j := by
      apply Subtype.ext; ext r c; rw [slN_sum_coe, Matrix.sum_apply]; simp_rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
      by_cases hrc : r = c
      · subst hrc
        simp only [suNDiagSL, H, Matrix.diagonal_apply_eq, suNElemDiag, Complex.ofReal_sub, Complex.ofReal_div,
          Complex.ofReal_one, Complex.ofReal_natCast, mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hα, Complex.ofReal_zero, zero_mul, sub_zero,
          Finset.sum_eq_single r (fun j _ hjr => by simp [Ne.symm hjr]) (fun h => absurd (Finset.mem_univ _) h)]; simp
      · simp [suNDiagSL, H, hrc]
    unfold suNCharQuadForm; rw [hY, map_sum]
    simp only [map_smul, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      map_sum, map_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      change α j * (α k * M k j) = α j * α k * M j k; rw [hM_symm k j]; ring
  have hQ_pair (j k : Fin N) :
      suNCharQuadForm hN lam (suNElemDiag N j + suNElemDiag N k) (suNElemDiag_pair_sum h1 j k) = M j j + M k k + 2 * M j k := by
    have hsum : suNDiagSL N (suNElemDiag N j + suNElemDiag N k) (suNElemDiag_pair_sum h1 j k) = H j + H k := by
      apply Subtype.ext; ext r c; by_cases hrc : r = c <;> simp [suNDiagSL, H, hrc]
    unfold suNCharQuadForm; rw [hsum, map_add, add_mul, mul_add, mul_add, map_add, map_add, map_add,
      Complex.add_re, Complex.add_re, Complex.add_re]; change (M j j + M j k) + (M k j + M k k) = _; rw [hM_symm k j]; ring
  have hsw_elem (a b j : Fin N) : suNElemDiag N j ∘ Equiv.swap a b = suNElemDiag N (Equiv.swap a b j) :=
    funext fun k => by simp only [Function.comp_apply, suNElemDiag, Equiv.swap_apply_eq_iff]
  have hM_diag (a b : Fin N) : M a a = M b b := by
    by_cases hab : a = b; · subst hab; rfl
    have h := suNCharQuadForm_swap hN lam (suNElemDiag_sum h1 b) a b hab
    have hsw : suNElemDiag N b ∘ Equiv.swap a b = suNElemDiag N a := by rw [hsw_elem, Equiv.swap_apply_right]
    simp_rw [hsw] at h; exact h
  have hM_off_adj (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) : M i j = M i k := by
    by_cases hjk : j = k; · subst hjk; rfl
    have h := suNCharQuadForm_swap hN lam (suNElemDiag_pair_sum h1 i k) j k hjk
    have hsw : (suNElemDiag N i + suNElemDiag N k) ∘ Equiv.swap j k = suNElemDiag N i + suNElemDiag N j := by
      funext r; change suNElemDiag N i (Equiv.swap j k r) + suNElemDiag N k (Equiv.swap j k r) = _
      have h1' := congrFun (hsw_elem j k i) r; rw [Equiv.swap_apply_of_ne_of_ne hij hik] at h1'
      have h2' := congrFun (hsw_elem j k k) r; rw [Equiv.swap_apply_right] at h2'
      exact congrArg₂ (· + ·) h1' h2'
    simp_rw [hsw, hQ_pair] at h; linarith [hM_diag j k]
  let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h => by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hM_off (j k : Fin N) (hjk : j ≠ k) : M j k = M i₀ i₁ := by
    by_cases hj0 : j = i₀; · subst hj0; exact hM_off_adj i₀ k i₁ hjk h01
    by_cases hk0 : k = i₀; · subst hk0; rw [hM_symm]; exact hM_off_adj i₀ j i₁ hjk.symm h01
    calc M j k = M j i₀ := hM_off_adj j k i₀ hjk hj0
      _ = M i₀ j := hM_symm j i₀
      _ = M i₀ i₁ := hM_off_adj i₀ j i₁ (Ne.symm hj0) h01
  refine ⟨M i₀ i₀ - M i₀ i₁, fun α hα => ?_⟩; rw [hQ_expand α hα]
  have hpt (j k : Fin N) : α j * α k * M j k = (M i₀ i₀ - M i₀ i₁) * (if j = k then α j ^ 2 else 0) + M i₀ i₁ * (α j * α k) := by
    by_cases hjk : j = k; · subst hjk; rw [if_pos rfl, hM_diag j i₀]; ring
    · rw [if_neg hjk, hM_off j k hjk]; ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [hα]

private lemma cexp_pos_half (s : ℝ) :
    Complex.exp (((s * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) = (Real.cos (s / 2) : ℂ) + Complex.I * (Real.sin (s / 2) : ℂ) := by
  rw [show s * (1 / 2 : ℝ) = s / 2 by ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring

private lemma cexp_neg_half (s : ℝ) :
    Complex.exp (((s * (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) = (Real.cos (s / 2) : ℂ) - Complex.I * (Real.sin (s / 2) : ℂ) := by
  rw [show s * (-(1 / 2 : ℝ)) = -(s / 2) by ring, Complex.exp_mul_I, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring

private lemma pair_half_vec_props {N : ℕ} {p q : Fin N} (hpq : p ≠ q) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    let v : Fin N → ℝ := fun j => if j = p then σ * (1 / 2) else if j = q then -(σ * (1 / 2)) else 0
    (∑ j : Fin N, v j = 0) ∧ (∑ j : Fin N, v j ^ 2 = 1 / 2) := by
  intro v
  have hsub (f : ℝ → ℝ) (hf0 : f 0 = 0) : ∑ j : Fin N, f (v j) = f (σ * (1 / 2)) + f (-(σ * (1 / 2))) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset (Fin N))) (fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [v, hj.1, hj.2, hf0]),
      Finset.sum_pair hpq]; simp [v, hpq.symm]
  exact ⟨by simpa using hsub id rfl, by rw [hsub (fun x => x ^ 2) (by norm_num)]; nlinarith⟩

/-- **Exact Torus Quadratic Form Formula (`N ≥ 2`, all `lam : SUNDomPart N`):**
`Tr(dρ_lam(diag(α))²) = (2 d_lam C₂(lam) / (N² - 1)) * ∑_j α_j²` whenever `∑_j α_j = 0`. -/
theorem suNCharQuadForm_eq {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N)
    (α : Fin N → ℝ) (hα : ∑ j : Fin N, α j = 0) :
    suNCharQuadForm hN lam α hα =
      (2 * suNWeylDimReal N lam.val * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * ∑ j : Fin N, α j ^ 2 := by
  obtain ⟨c, hc⟩ := suNCharQuadForm_eq_const_mul_sum_sq hN lam
  have hcs : Real.cos (Real.pi / 4) = Real.sin (Real.pi / 4) := by rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsc (u : ℝ) : star (Real.cos u : ℂ) = (Real.cos u : ℂ) := Complex.conj_ofReal _
  have hss (u : ℝ) : star (Real.sin u : ℂ) = (Real.sin u : ℂ) := Complex.conj_ofReal _
  have hnis (u : ℝ) : -star (Complex.I * (Real.sin u : ℂ)) = Complex.I * (Real.sin u : ℂ) := by
    rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
  have hgen_eq (a : SUNGenIdx N) :
      (suNLeftDeriv N a (suNLeftDeriv N a ((suNYM2DSystem N hN).char lam)) 1).re = -(c / 2) := by
    have hL2 : (suNLeftDeriv N a (suNLeftDeriv N a ((suNYM2DSystem N hN).char lam)) 1).re =
        deriv (fun s => deriv (fun t => ((suNYM2DSystem N hN).char lam (suNExp N a (s + t))).re) 0) 0 := by
      have hd0 : ∀ i j, HasDerivAt (fun t => (suNExp N a t).1 i j) ((Complex.I • suNGenSL N a).1 i j) 0 := hasDerivAt_suNExp_zero N a
      have hL1 (U : CompactSU N) : suNLeftDeriv N a ((suNYM2DSystem N hN).char lam) U =
          LinearMap.trace ℂ (SUNIrrepSpace N lam.val)
            (suNGroupIrrep N hN lam.val (lam.dom hN) U * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a)) := by
        simpa [suNLeftDeriv, suNExp_zero] using (hasDerivAt_suN_char_oneParam hN lam (suNExp_zero N a) (suNExp_add N a) hd0 U 0).deriv
      have hL1_re (s : ℝ) : deriv (fun t => ((suNYM2DSystem N hN).char lam (suNExp N a (s + t))).re) 0 =
          (suNLeftDeriv N a ((suNYM2DSystem N hN).char lam) (suNExp N a s)).re := by
        rw [hL1]
        have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_suN_char_oneParam hN lam (suNExp_zero N a) (suNExp_add N a) hd0 (suNExp N a s) 0)
        change HasDerivAt (fun t => ((suNYM2DSystem N hN).char lam (suNExp N a s * suNExp N a t)).re) _ 0 at h
        have h' : HasDerivAt (fun t => ((suNYM2DSystem N hN).char lam (suNExp N a (s + t))).re) _ 0 :=
          h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by dsimp only; rw [suNExp_add N a])
        rw [suNExp_zero, mul_one] at h'; exact h'.deriv
      simp_rw [hL1_re, hL1]
      have h2 := hasDerivAt_suN_char_oneParam_second hN lam (suNExp_zero N a) (suNExp_add N a) hd0 1 0
      have h2re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h2
      change HasDerivAt (fun t => (LinearMap.trace ℂ _ (suNGroupIrrep N hN lam.val (lam.dom hN) (1 * suNExp N a t) * _)).re) _ 0 at h2re
      have hL2_val : suNLeftDeriv N a (suNLeftDeriv N a ((suNYM2DSystem N hN).char lam)) 1 =
          LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) 1 *
            (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a) *
             LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a))) := by
        rw [suNLeftDeriv]; simp_rw [hL1]; simpa [suNExp_zero, mul_one] using h2.deriv
      rw [hL2_val]; simpa [one_mul, suNExp_zero, mul_one] using h2re.deriv.symm
    rw [hL2]
    rcases a with m | pq | pq
    · let tm : Fin N → ℝ := fun j => (suNCartanGen m j j).re
      have htm_sum : ∑ j : Fin N, tm j = 0 := by
        simpa [suNGen, Matrix.trace, Matrix.diag, tm] using congrArg Complex.re (suNGen_trace_zero N (Sum.inl m))
      have htm_sq : ∑ j : Fin N, tm j ^ 2 = 1 / 2 := by
        have horth := congrArg Complex.re (suNGen_orthonormal N (Sum.inl m) (Sum.inl m))
        simp only [↓reduceIte, Complex.div_ofNat_re, Complex.one_re, suNGen, Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum] at horth
        rw [← horth]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j (fun k _ hkj => by rw [suNCartanGen_offdiag m hkj.symm, zero_mul, Complex.zero_re])
          (fun h => absurd (Finset.mem_univ _) h), ← suNCartanGen_diag_ofReal m j, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
      have hexp_eq (u : ℝ) : suNExp N (Sum.inl m) u = suNDiagOneParam N tm u := by
        apply Subtype.ext; rw [suNDiagOneParam_val (by omega) htm_sum u]
        ext r c; by_cases hrc : r = c
        · subst hrc; simp only [suNExp, suNTorus, Matrix.diagonal_apply_eq, suNTorusDiag_eq, tm]
          congr 2; exact_mod_cast (by
            have havg : suNAngleAvg N (fun j => u * (suNCartanGen m j j).re) = 0 := by unfold suNAngleAvg; rw [← Finset.mul_sum, htm_sum, mul_zero, zero_div]
            have h := suNAngle_suNTorusProjAngles (by omega : 1 ≤ N) (fun j => u * (suNCartanGen m j j).re) r; rw [havg, sub_zero] at h
            have heq : (fun k : Fin (N - 1) => u * (suNCartanGen m ⟨k.1, by omega⟩ ⟨k.1, by omega⟩).re) =
                suNTorusProjAngles N (fun j => u * (suNCartanGen m j j).re) := funext fun k => by simp [suNTorusProjAngles, havg]
            rw [heq, h])
        · simp [suNExp, suNTorus, hrc]
      simp_rw [hexp_eq]; rw [suNCharQuadForm_eq_neg_second_deriv hN lam htm_sum, hc tm htm_sum, htm_sq]; ring
    · have hpq : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
      obtain ⟨hv_sum, hv_sq⟩ := pair_half_vec_props hpq 1 (by norm_num); simp only [one_mul] at hv_sum hv_sq
      let v : Fin N → ℝ := fun j => if j = pq.1.1 then 1 / 2 else if j = pq.1.2 then -(1 / 2) else 0
      have hch (u : ℝ) : ((suNYM2DSystem N hN).char lam (suNExp N (Sum.inr (Sum.inl pq)) u)).re = ((suNYM2DSystem N hN).char lam (suNDiagOneParam N v u)).re := by
        let V := suNRot pq.1.1 pq.1.2 hpq (Real.pi / 4)
        have hconj : V * suNExp N (Sum.inr (Sum.inl pq)) u * V⁻¹ = suNDiagOneParam N v u := by
          rw [mul_inv_eq_iff_eq_mul]; apply Subtype.ext
          change V.1 * (suNIRot pq.1.1 pq.1.2 hpq (u / 2)).1 = (suNDiagOneParam N v u).1 * V.1
          rw [suNDiagOneParam_val (by omega) hv_sum u, show (fun j => Complex.exp ((u * v j : ℝ) * Complex.I)) =
            fun j => if j = pq.1.1 then Complex.exp (((u * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I)
              else if j = pq.1.2 then Complex.exp (((u * (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) else 1 from funext fun j => by dsimp only [v]; split_ifs <;> simp]
          exact suNBlock_mul_suNBlock_eq_diag_mul hpq _ _ (by simp only [hcs, hnis, cexp_pos_half]; ring)
            (by simp only [hcs, hsc, cexp_pos_half]; ring)
            (by simp only [hcs, hss, hnis, cexp_neg_half]; ring)
            (by simp only [hcs, hsc, hss, cexp_neg_half]; ring)
        rw [← hconj, (suNYM2DSystem N hN).char_conj]
      simp_rw [hch]; rw [suNCharQuadForm_eq_neg_second_deriv hN lam hv_sum, hc v hv_sum, hv_sq]; ring
    · have hpq : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
      obtain ⟨hv_sum, hv_sq⟩ := pair_half_vec_props hpq (-1) (by norm_num); simp only [neg_mul, one_mul, neg_neg] at hv_sum hv_sq
      let v : Fin N → ℝ := fun j => if j = pq.1.1 then -(1 / 2) else if j = pq.1.2 then 1 / 2 else 0
      have hch (u : ℝ) : ((suNYM2DSystem N hN).char lam (suNExp N (Sum.inr (Sum.inr pq)) u)).re = ((suNYM2DSystem N hN).char lam (suNDiagOneParam N v u)).re := by
        let V := suNIRot pq.1.1 pq.1.2 hpq (Real.pi / 4)
        have hconj : V * suNExp N (Sum.inr (Sum.inr pq)) u * V⁻¹ = suNDiagOneParam N v u := by
          rw [mul_inv_eq_iff_eq_mul]; apply Subtype.ext
          change V.1 * (suNRot pq.1.1 pq.1.2 hpq (u / 2)).1 = (suNDiagOneParam N v u).1 * V.1
          rw [suNDiagOneParam_val (by omega) hv_sum u, show (fun j => Complex.exp ((u * v j : ℝ) * Complex.I)) =
            fun j => if j = pq.1.1 then Complex.exp (((u * (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I)
              else if j = pq.1.2 then Complex.exp (((u * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) else 1 from funext fun j => by dsimp only [v]; split_ifs <;> simp]
          exact suNBlock_mul_suNBlock_eq_diag_mul hpq _ _ (by simp only [hcs, hss, cexp_neg_half]; ring)
            (by simp only [hcs, hsc, cexp_neg_half]; linear_combination (Real.sin (Real.pi / 4) : ℂ) * (Real.sin (u / 2) : ℂ) * Complex.I_sq)
            (by simp only [hcs, hss, hnis, cexp_pos_half]; linear_combination -(Real.sin (Real.pi / 4) : ℂ) * (Real.sin (u / 2) : ℂ) * Complex.I_sq)
            (by simp only [hcs, hsc, hss, hnis, cexp_pos_half]; ring)
        rw [← hconj, (suNYM2DSystem N hN).char_conj]
      simp_rw [hch]; rw [suNCharQuadForm_eq_neg_second_deriv hN lam hv_sum, hc v hv_sum, hv_sq]; ring
  have hcard : (Fintype.card (SUNGenIdx N) : ℝ) = (N : ℝ) ^ 2 - 1 := by
    have htr1 : ∑ a : SUNGenIdx N, (suNGen N a * suNGen N a).trace = (Fintype.card (SUNGenIdx N) : ℂ) * (1 / 2 : ℂ) := by
      simp_rw [suNGen_orthonormal N, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have htr2 : ∑ a : SUNGenIdx N, (suNGen N a * suNGen N a).trace = (((N : ℂ) ^ 2 - 1) / 2) := by
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Matrix.trace_sum, suN_fund_casimir (by omega : 1 ≤ N), Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; field_simp [hN0]
    exact_mod_cast (show (Fintype.card (SUNGenIdx N) : ℂ) = (N : ℂ) ^ 2 - 1 by linear_combination 2 * (htr1.symm.trans htr2))
  have hlap := congrArg Complex.re (suNGroupLaplacian_suN_char hN lam 1)
  rw [suNGroupLaplacian, Complex.re_sum, (suNYM2DSystem N hN).char_one lam, ← Complex.ofReal_natCast,
    suNYM2DSystem_dim_cast hN lam, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re] at hlap
  simp_rw [hgen_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hlap
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden : (N : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [hc α hα, show c = 2 * suNWeylDimReal N lam.val * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1) by field_simp [hden]; linarith]

/-! ### 2. Third-Order Taylor Bound and Global Near-Identity Character Expansion -/

private lemma taylor_cubic_bound {f f1 f2 f3 : ℝ → ℝ} {B : ℝ}
    (hf1 : ∀ t, HasDerivAt f (f1 t) t) (hf2 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hf3 : ∀ t, HasDerivAt f2 (f3 t) t) (h0 : f1 0 = 0)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f3 t| ≤ B) : |f 1 - f 0 - f2 0 / 2| ≤ B / 6 := by
  have hmono {u u' : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (u' t) t) (hu0 : u 0 = 0)
      (hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u' t) : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u t := fun t ht => by
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun s _ => (hu s).continuousAt.continuousWithinAt)
      (fun s _ => (hu s).differentiableAt.differentiableWithinAt) fun s hs => by rw [(hu s).deriv]; exact hnn s (interior_subset hs)
    linarith [hm (Set.left_mem_Icc.mpr zero_le_one) ht ht.1]
  have hside (σ : ℝ) (hσ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ B + σ * f3 t) : 0 ≤ B / 6 + σ * (f 1 - f 0 - f2 0 / 2) := by
    have h3 := hmono (u := fun t => B * t + σ * (f2 t - f2 0)) (u' := fun t => B + σ * f3 t)
      (fun t => (((hasDerivAt_id t).const_mul B).add (((hf3 t).sub (hasDerivAt_const t _)).const_mul σ)).congr_deriv (by ring)) (by ring) hσ
    have h2 := hmono (u := fun t => B * t ^ 2 / 2 + σ * (f1 t - f2 0 * t)) (u' := fun t => B * t + σ * (f2 t - f2 0))
      (fun t => ((((hasDerivAt_pow 2 t).const_mul B).div_const 2).add (((hf2 t).sub ((hasDerivAt_id t).const_mul (f2 0))).const_mul σ)).congr_deriv (by ring))
      (by simp [h0]) h3
    have h1 := hmono (u := fun t => B * t ^ 3 / 6 + σ * (f t - f 0 - f2 0 * t ^ 2 / 2)) (u' := fun t => B * t ^ 2 / 2 + σ * (f1 t - f2 0 * t))
      (fun t => ((((hasDerivAt_pow 3 t).const_mul B).div_const 6).add
        ((((hf1 t).sub (hasDerivAt_const t _)).sub (((hasDerivAt_pow 2 t).const_mul (f2 0)).div_const 2)).const_mul σ)).congr_deriv (by ring))
      (by ring) h2
    linarith [h1 1 (Set.right_mem_Icc.mpr zero_le_one)]
  rw [abs_le]; constructor
  · linarith [hside 1 fun t ht => by linarith [(abs_le.mp (hB t ht)).1]]
  · linarith [hside (-1) fun t ht => by linarith [(abs_le.mp (hB t ht)).2]]

private lemma one_sub_cos_approx (x : ℝ) : |x ^ 2 / 2 - (1 - Real.cos x)| ≤ |x| ^ 4 / 24 := by
  have hmono {u u' : ℝ → ℝ} (hu : ∀ s, HasDerivAt u (u' s) s) (hu0 : u 0 = 0) (hnn : ∀ s, 0 ≤ s → 0 ≤ u' s) : ∀ t, 0 ≤ t → 0 ≤ u t := fun t ht => by
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ => (hu s).continuousAt.continuousWithinAt)
      (fun s _ => (hu s).differentiableAt.differentiableWithinAt) fun s hs => by rw [(hu s).deriv]; exact hnn s (interior_subset hs)
    linarith [hm (Set.mem_Ici.mpr le_rfl) ht ht]
  have h1 := hmono (u := fun v => v - Real.sin v) (u' := fun v => 1 - Real.cos v) (fun s => (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)) (by simp) (fun s _ => by linarith [Real.cos_le_one s])
  have h2 := hmono (u := fun v => v ^ 2 / 2 - (1 - Real.cos v)) (u' := fun v => v - Real.sin v)
    (fun s => (((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_const s 1).sub (Real.hasDerivAt_cos s))).congr_deriv (by ring)) (by simp) h1
  have h3 := hmono (u := fun v => v ^ 3 / 6 - (v - Real.sin v)) (u' := fun v => v ^ 2 / 2 - (1 - Real.cos v))
    (fun s => (((hasDerivAt_pow 3 s).div_const 6).sub ((hasDerivAt_id s).sub (Real.hasDerivAt_sin s))).congr_deriv (by ring)) (by simp) h2
  have h4 := hmono (u := fun v => v ^ 4 / 24 - (v ^ 2 / 2 - (1 - Real.cos v))) (u' := fun v => v ^ 3 / 6 - (v - Real.sin v))
    (fun s => (((hasDerivAt_pow 4 s).div_const 24).sub (((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_const s 1).sub (Real.hasDerivAt_cos s)))).congr_deriv (by ring)) (by simp) h3
  have ha := h2 |x| (abs_nonneg x); have hb := h4 |x| (abs_nonneg x)
  rw [sq_abs, Real.cos_abs] at ha hb; rw [abs_of_nonneg ha]; linarith

private lemma suN_dρ_diag_op_bound {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N)
    (α : Fin N → ℝ) (hα : ∑ j : Fin N, α j = 0) (v : SUNIrrepSpace N lam.val) :
    ‖(LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNDiagSL N α hα) v).1‖ ≤
      (((∑ a : SUNGenIdx N, 2 * ∑ j : Fin N, ‖suNGen N a j j‖) * Real.sqrt (suNCasimir N lam.val)) *
        Real.sqrt (∑ j : Fin N, α j ^ 2)) * ‖v.1‖ := by
  let Y := suNDiagSL N α hα; let dρ := LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val)
  set r := Real.sqrt (∑ j : Fin N, α j ^ 2)
  have hdρX_eq : (dρ (Complex.I • Y) v).1 = Complex.I • ∑ a : SUNGenIdx N, (2 * (Y.1 * suNGen N a).trace) • (dρ (suNGenSL N a) v).1 := by
    rw [map_smul, LinearMap.smul_apply, SetLike.val_smul]; congr 1
    conv_lhs => rw [slN_eq_sum_suNGen (by omega : 1 ≤ N) Y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  rw [hdρX_eq, norm_smul, Complex.norm_I, one_mul]
  calc ‖∑ a : SUNGenIdx N, (2 * (Y.1 * suNGen N a).trace) • (dρ (suNGenSL N a) v).1‖
      ≤ ∑ a : SUNGenIdx N, ‖(2 * (Y.1 * suNGen N a).trace) • (dρ (suNGenSL N a) v).1‖ := norm_sum_le _ _
    _ ≤ ∑ a : SUNGenIdx N, ((2 * ∑ j : Fin N, ‖suNGen N a j j‖) * r) * (Real.sqrt (suNCasimir N lam.val) * ‖v.1‖) := by
        refine Finset.sum_le_sum fun a _ => ?_; rw [norm_smul]
        have hcoef : ‖2 * (Y.1 * suNGen N a).trace‖ ≤ (2 * ∑ j : Fin N, ‖suNGen N a j j‖) * r := by
          have htr : (Y.1 * suNGen N a).trace = ∑ j : Fin N, (α j : ℂ) * suNGen N a j j := by simp only [Y, suNDiagSL, Matrix.diagonal_mul, Matrix.trace, Matrix.diag_apply]
          rw [htr, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          calc ‖∑ j : Fin N, (α j : ℂ) * suNGen N a j j‖ ≤ ∑ j : Fin N, ‖(α j : ℂ) * suNGen N a j j‖ := norm_sum_le _ _
            _ ≤ ∑ j : Fin N, r * ‖suNGen N a j j‖ := Finset.sum_le_sum fun j _ => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
            _ = (∑ j : Fin N, ‖suNGen N a j j‖) * r := by rw [← Finset.mul_sum, mul_comm]
        have hv_b : ‖(dρ (suNGenSL N a) v).1‖ ≤ Real.sqrt (suNCasimir N lam.val) * ‖v.1‖ := by
          have hsq := suN_dρ_norm_le hN lam a v
          have hr2 : (Real.sqrt (suNCasimir N lam.val) * ‖v.1‖) ^ 2 = suNCasimir N lam.val * ‖v.1‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (suNCasimir_nonneg hN lam)]
          nlinarith [norm_nonneg (dρ (suNGenSL N a) v).1, mul_nonneg (Real.sqrt_nonneg (suNCasimir N lam.val)) (norm_nonneg v.1)]
        exact mul_le_mul hcoef hv_b (norm_nonneg _) (by positivity)
    _ = (((∑ a : SUNGenIdx N, 2 * ∑ j : Fin N, ‖suNGen N a j j‖) * Real.sqrt (suNCasimir N lam.val)) * r) * ‖v.1‖ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

private lemma suN_small_eigenangle_decomp {N : ℕ} (hN : 2 ≤ N) (U : CompactSU N)
    (hsmall : (N : ℝ) - (U.1.trace).re ≤ 1 / (N : ℝ) ^ 2) :
    ∃ (V : CompactSU N) (α : Fin N → ℝ), (∑ j : Fin N, α j = 0) ∧ suNDiagOneParam N α 1 = V * U * V⁻¹ ∧
      (N : ℝ) - (U.1.trace).re = ∑ j : Fin N, (1 - Real.cos (α j)) ∧ ∑ j : Fin N, α j ^ 2 ≤ (Real.pi ^ 2 / 2) * ((N : ℝ) - (U.1.trace).re) := by
  set D := (N : ℝ) - (U.1.trace).re; obtain ⟨V, θ, hV⟩ := suN_exists_conj_torus hN U
  let α : Fin N → ℝ := fun j => Complex.arg (suNTorusDiag N θ j)
  have hexp (j : Fin N) : Complex.exp ((α j : ℂ) * Complex.I) = suNTorusDiag N θ j := by
    have hnorm : ‖suNTorusDiag N θ j‖ = 1 := by change ‖Complex.exp (((1 : ℤ) : ℂ) * (suNAngle N θ j : ℂ) * Complex.I)‖ = 1; simp [Complex.norm_exp_ofReal_mul_I]
    simpa [α, hnorm] using Complex.norm_mul_exp_arg_mul_I (suNTorusDiag N θ j)
  have hα_le (j : Fin N) : |α j| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hD_eq : D = ∑ j : Fin N, (1 - Real.cos (α j)) := by
    have htr : (V * U * V⁻¹).1.trace = U.1.trace := by change (V.1 * U.1 * V⁻¹.1).trace = U.1.trace; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show V⁻¹.1 * V.1 = 1 from V.2.1.1, Matrix.one_mul]
    have hre : (U.1.trace).re = ∑ j : Fin N, Real.cos (α j) := by
      rw [← htr, hV, suNTorus, Matrix.trace_diagonal, Complex.re_sum]; exact Finset.sum_congr rfl fun j _ => by rw [← hexp j, Complex.exp_ofReal_mul_I_re]
    rw [show D = (N : ℝ) - (U.1.trace).re from rfl, hre, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hα_sq (j : Fin N) : α j ^ 2 ≤ (Real.pi ^ 2 / 2) * (1 - Real.cos (α j)) := by
    have hpi := Real.pi_pos
    have hsin := Real.mul_le_sin (by positivity : 0 ≤ |α j| / 2) (by linarith [hα_le j] : |α j| / 2 ≤ Real.pi / 2)
    rw [show 2 / Real.pi * (|α j| / 2) = |α j| / Real.pi by field_simp [Real.pi_ne_zero]] at hsin
    have hsq := (sq_le_sq₀ (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [hα_le j]))).mpr hsin
    have hcos : 1 - Real.cos (α j) = 2 * (Real.sin (|α j| / 2)) ^ 2 := by
      rw [show Real.cos (α j) = Real.cos (2 * (|α j| / 2)) by rw [show 2 * (|α j| / 2) = |α j| by ring, Real.cos_abs], Real.cos_two_mul', Real.cos_sq']; ring
    rw [div_pow, sq_abs] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Real.pi ^ 2)
    rw [show Real.pi ^ 2 * (α j ^ 2 / Real.pi ^ 2) = α j ^ 2 by field_simp [Real.pi_ne_zero]] at hmul; rw [hcos]; linarith
  have hsum_α_sq : ∑ j : Fin N, α j ^ 2 ≤ (Real.pi ^ 2 / 2) * D := by rw [hD_eq, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hα_sq j
  have hsum_α_zero : ∑ j : Fin N, α j = 0 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlt_pi (j : Fin N) : |α j| < Real.pi / (N : ℝ) := by
      have hsq : α j ^ 2 < (Real.pi / (N : ℝ)) ^ 2 := lt_of_le_of_lt
        ((hα_sq j).trans (mul_le_mul_of_nonneg_left ((hD_eq ▸ Finset.single_le_sum (fun k _ => sub_nonneg.mpr (Real.cos_le_one (α k))) (Finset.mem_univ j)).trans hsmall) (by positivity)))
        (by rw [div_pow, show (Real.pi ^ 2 / 2) * (1 / (N : ℝ) ^ 2) = (1 / 2) * (Real.pi ^ 2 / (N : ℝ) ^ 2) by ring]; linarith [show 0 < Real.pi ^ 2 / (N : ℝ) ^ 2 by positivity])
      rw [← sq_abs] at hsq; exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp hsq
    have hsum_lt : |∑ j : Fin N, α j| < Real.pi := (Finset.abs_sum_le_sum_abs _ _).trans_lt <|
      (Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun j _ => hlt_pi j).trans_eq (by simp [Finset.sum_const, mul_div_cancel₀ _ hNpos.ne'])
    have hexp1 : Complex.exp (((∑ j : Fin N, α j : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]; simp_rw [hexp]; exact Matrix.det_diagonal.symm.trans (suNTorus N θ).2.2
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hmr : ∑ j : Fin N, α j = (m : ℝ) * (2 * Real.pi) := by have him := congrArg Complex.im hm; simp at him; linarith
    rw [hmr, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hsum_lt
    have hm1 : |m| < 1 := by exact_mod_cast (show |(m : ℝ)| < 1 by nlinarith [Real.pi_pos])
    rw [hmr, show m = 0 by exact abs_lt.mp hm1 |> fun ⟨_, _⟩ => by omega]; simp
  refine ⟨V, α, hsum_α_zero, ?_, hD_eq, hsum_α_sq⟩
  apply Subtype.ext; rw [suNDiagOneParam_val (by omega) hsum_α_zero 1, hV]; simp only [suNTorus, one_mul, hexp]

/-- **Near-Identity Quadratic Expansion for Every Irreducible `SU(N)` Character (`N ≥ 2`):**
there exists `C ≥ 0` (depending only on `N` and `lam`) such that whenever `D(U) = N - Re Tr U ≤ 1 / N²`,
`|(d_lam - Re χ_lam(U)) - (2 d_lam C₂(lam) / (N² - 1)) * D(U)| ≤ C * D(U) * √(D(U))`. -/
theorem suN_char_re_quadratic_approx {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : CompactSU N, (N : ℝ) - (U.1.trace).re ≤ 1 / (N : ℝ) ^ 2 →
      |(suNWeylDimReal N lam.val - ((suNYM2DSystem N hN).char lam U).re) -
        (2 * suNWeylDimReal N lam.val * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1)) * ((N : ℝ) - (U.1.trace).re)| ≤
      C * (((N : ℝ) - (U.1.trace).re) * Real.sqrt ((N : ℝ) - (U.1.trace).re)) := by
  let d := suNWeylDimReal N lam.val; have hd_nn : 0 ≤ d := (suNWeylDimReal_pos lam.antitone).le
  let q := 2 * d * suNCasimir N lam.val / ((N : ℝ) ^ 2 - 1); have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq_nn : 0 ≤ q := div_nonneg (mul_nonneg (mul_nonneg zero_le_two hd_nn) (suNCasimir_nonneg hN lam)) (by nlinarith)
  obtain ⟨M_gen, hMg_nn, hMg_eq⟩ : ∃ M_gen : ℝ, 0 ≤ M_gen ∧
      M_gen = (∑ a : SUNGenIdx N, 2 * ∑ j : Fin N, ‖suNGen N a j j‖) * Real.sqrt (suNCasimir N lam.val) :=
    ⟨_, mul_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (Real.sqrt_nonneg _), rfl⟩
  let C : ℝ := (d * M_gen ^ 3 / 6) * (Real.pi / Real.sqrt 2) ^ 3 + q * (Real.pi ^ 4 / 48)
  refine ⟨C, add_nonneg (mul_nonneg (div_nonneg (mul_nonneg hd_nn (pow_nonneg hMg_nn 3)) (by norm_num)) (by positivity))
    (mul_nonneg hq_nn (by positivity)), fun U hsmall => ?_⟩
  set D := (N : ℝ) - (U.1.trace).re
  have hD_nn : 0 ≤ D := sub_nonneg.mpr ((abs_le.mp (abs_suNReTr_le N U)).2)
  have hD_le1 : D ≤ 1 := hsmall.trans ((div_le_one (by positivity)).mpr (by nlinarith))
  obtain ⟨V, α, hsum_α_zero, hγ1, hD_eq, hsum_α_sq⟩ := suN_small_eigenangle_decomp hN U hsmall
  let Y := suNDiagSL N α hsum_α_zero; let X : SL N := Complex.I • Y
  let dρ := LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val); let ρ := suNGroupIrrep N hN lam.val (lam.dom hN)
  let f : ℝ → ℝ := fun t => ((suNYM2DSystem N hN).char lam (suNDiagOneParam N α t)).re
  let f1 : ℝ → ℝ := fun t => (LinearMap.trace ℂ _ (ρ (suNDiagOneParam N α t) * dρ X)).re
  let f2 : ℝ → ℝ := fun t => (LinearMap.trace ℂ _ (ρ (suNDiagOneParam N α t) * (dρ X * dρ X))).re
  let f3 : ℝ → ℝ := fun t => (LinearMap.trace ℂ _ (ρ (suNDiagOneParam N α t) * (dρ X * (dρ X * dρ X)))).re
  have hd0 := hasDerivAt_suNDiagOneParam (by omega : 1 ≤ N) hsum_α_zero
  have htr_deriv (T : Module.End ℂ (SUNIrrepSpace N lam.val)) (s : ℝ) :
      HasDerivAt (fun t => (LinearMap.trace ℂ _ (ρ (suNDiagOneParam N α t) * T)).re)
        (LinearMap.trace ℂ _ (ρ (suNDiagOneParam N α s) * (dρ X * T))).re s := by
    let trT : (SUNIrrepSpace N lam.val →L[ℂ] SUNIrrepSpace N lam.val) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun g => LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (g.toLinearMap * T)
          map_add' := fun g₁ g₂ => by change LinearMap.trace ℂ _ ((g₁.toLinearMap + g₂.toLinearMap) * T) = _; rw [add_mul, map_add]
          map_smul' := fun c g => by change LinearMap.trace ℂ _ ((c • g.toLinearMap) * T) = _; rw [Algebra.smul_mul_assoc, map_smul]; rfl }
    have h := (Complex.reCLM.comp (trT.restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_suNGroupIrrep_oneParam hN (lam.dom hN) (suNDiagOneParam_zero (by omega) hsum_α_zero)
        (suNDiagOneParam_add (by omega) hsum_α_zero) hd0 1 s)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [trT, ρ])).congr_deriv
      (by change (LinearMap.trace ℂ _ (ρ (1 * suNDiagOneParam N α s) * dρ X * T)).re = _; rw [one_mul, mul_assoc])
  have hf1_d (t : ℝ) : HasDerivAt f (f1 t) t :=
    (htr_deriv 1 t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [f, ρ, suNYM2DSystem]) |>.congr_deriv (by simp [f1])
  have hf1_zero : f1 0 = 0 := by
    have hf_even (t : ℝ) : f (-t) = f t := by
      have hinv : suNDiagOneParam N α (-t) = (suNDiagOneParam N α t)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← suNDiagOneParam_add (by omega) hsum_α_zero, neg_add_cancel, suNDiagOneParam_zero (by omega) hsum_α_zero])
      simp only [f, hinv, (suNYM2DSystem N hN).char_inv, Complex.star_def, Complex.conj_re]
    have hneg : HasDerivAt (fun t => f (-t)) (-f1 0) 0 := by
      have h0 : HasDerivAt f (f1 0) (-(0 : ℝ)) := by rw [neg_zero]; exact hf1_d 0
      exact (h0.comp 0 (hasDerivAt_neg (0 : ℝ))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv (by ring)
    simp_rw [hf_even] at hneg; linarith [hneg.unique (hf1_d 0)]
  have hf0_val : f 0 = d := by simp only [f, suNDiagOneParam_zero (by omega) hsum_α_zero, (suNYM2DSystem N hN).char_one lam, Complex.natCast_re, suNYM2DSystem_dim_cast hN lam, d]
  have hf1_val : f 1 = ((suNYM2DSystem N hN).char lam U).re := by simp only [f, hγ1, (suNYM2DSystem N hN).char_conj]
  have hf2_zero : f2 0 = -(q * ∑ j : Fin N, α j ^ 2) := by
    simp only [f2, suNDiagOneParam_zero (by omega) hsum_α_zero, map_one, one_mul, X, map_smul,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, Complex.neg_re]
    exact congrArg Neg.neg (suNCharQuadForm_eq hN lam α hsum_α_zero)
  set r := Real.sqrt (∑ j : Fin N, α j ^ 2); have hMr_nn : 0 ≤ M_gen * r := mul_nonneg hMg_nn (Real.sqrt_nonneg _)
  have hr_le : r ≤ (Real.pi / Real.sqrt 2) * Real.sqrt D := by
    have h1 : (Real.pi / Real.sqrt 2 * Real.sqrt D) ^ 2 = (Real.pi ^ 2 / 2) * D := by rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hD_nn]
    rw [← h1] at hsum_α_sq; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum_α_sq⟩
  have hf3_bound (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) : |f3 t| ≤ d * (M_gen * r) ^ 3 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have hop (v : SUNIrrepSpace N lam.val) : ‖(dρ X v).1‖ ≤ (M_gen * r) * ‖v.1‖ := by
      rw [hMg_eq]; exact suN_dρ_diag_op_bound hN lam α hsum_α_zero v
    have htr := suN_trace_mul_norm_le hN lam (suNDiagOneParam N α t) (dρ X * (dρ X * dρ X)) (C := (M_gen * r) ^ 3) fun v => by
      change ‖(dρ X (dρ X (dρ X v))).1‖ ≤ _
      calc ‖(dρ X (dρ X (dρ X v))).1‖ ≤ (M_gen * r) * ‖(dρ X (dρ X v)).1‖ := hop _
        _ ≤ (M_gen * r) * ((M_gen * r) * ‖(dρ X v).1‖) := mul_le_mul_of_nonneg_left (hop _) hMr_nn
        _ ≤ (M_gen * r) * ((M_gen * r) * ((M_gen * r) * ‖v.1‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hop v) hMr_nn) hMr_nn
        _ = (M_gen * r) ^ 3 * ‖v.1‖ := by ring
    rw [suNYM2DSystem_dim_cast hN lam] at htr; exact htr
  have htay : |f 1 - f 0 - f2 0 / 2| ≤ d * (M_gen * r) ^ 3 / 6 :=
    taylor_cubic_bound hf1_d (htr_deriv (dρ X)) (htr_deriv (dρ X * dρ X)) hf1_zero hf3_bound
  rw [hf1_val, hf0_val, hf2_zero] at htay
  have hcos_err : |(∑ j : Fin N, α j ^ 2) / 2 - D| ≤ (Real.pi ^ 4 / 96) * (D * Real.sqrt D) := by
    rw [show (∑ j : Fin N, α j ^ 2) / 2 - D = ∑ j : Fin N, (α j ^ 2 / 2 - (1 - Real.cos (α j))) by
      dsimp only [D]; rw [hD_eq, Finset.sum_div, ← Finset.sum_sub_distrib]]
    calc |∑ j : Fin N, (α j ^ 2 / 2 - (1 - Real.cos (α j)))| ≤ ∑ j : Fin N, |α j ^ 2 / 2 - (1 - Real.cos (α j))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, |α j| ^ 4 / 24 := Finset.sum_le_sum fun j _ => one_sub_cos_approx (α j)
      _ ≤ (∑ j : Fin N, α j ^ 2) ^ 2 / 24 := by
          rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
          simp_rw [show ∀ j : Fin N, |α j| ^ 4 = α j ^ 2 * α j ^ 2 from fun j => by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq_abs]]
          exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) (sq_nonneg _)).trans_eq (by rw [← Finset.sum_mul, sq])
      _ ≤ ((Real.pi ^ 2 / 2) * D) ^ 2 / 24 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum_α_sq 2) (by positivity)
      _ = (Real.pi ^ 4 / 96) * D ^ 2 := by ring
      _ ≤ (Real.pi ^ 4 / 96) * (D * Real.sqrt D) := mul_le_mul_of_nonneg_left
          (by have hD_le_sq : D ≤ Real.sqrt D := by
                have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hD_le1) (Real.sqrt_nonneg D)
                rwa [one_mul, Real.mul_self_sqrt hD_nn] at h
              rw [sq]; exact mul_le_mul_of_nonneg_left hD_le_sq hD_nn) (by positivity)
  have htri : |(d - ((suNYM2DSystem N hN).char lam U).re) - q * D| ≤
      |((suNYM2DSystem N hN).char lam U).re - d - -(q * ∑ j : Fin N, α j ^ 2) / 2| + q * |(∑ j : Fin N, α j ^ 2) / 2 - D| := by
    rw [show (d - ((suNYM2DSystem N hN).char lam U).re) - q * D =
      -(((suNYM2DSystem N hN).char lam U).re - d - -(q * ∑ j : Fin N, α j ^ 2) / 2) + q * ((∑ j : Fin N, α j ^ 2) / 2 - D) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_mul, abs_of_nonneg hq_nn])
  have hr3 : d * (M_gen * r) ^ 3 / 6 ≤ (d * M_gen ^ 3 / 6) * (Real.pi / Real.sqrt 2) ^ 3 * (D * Real.sqrt D) := by
    have hcube := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_le 3
    rw [mul_pow, show (Real.sqrt D) ^ 3 = D * Real.sqrt D by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Real.sq_sqrt hD_nn]] at hcube
    have hdM3_nn : 0 ≤ d * M_gen ^ 3 / 6 := div_nonneg (mul_nonneg hd_nn (pow_nonneg hMg_nn 3)) (by norm_num)
    calc d * (M_gen * r) ^ 3 / 6 = (d * M_gen ^ 3 / 6) * r ^ 3 := by rw [mul_pow]; ring
      _ ≤ (d * M_gen ^ 3 / 6) * ((Real.pi / Real.sqrt 2) ^ 3 * (D * Real.sqrt D)) := mul_le_mul_of_nonneg_left hcube hdM3_nn
      _ = (d * M_gen ^ 3 / 6) * (Real.pi / Real.sqrt 2) ^ 3 * (D * Real.sqrt D) := by ring
  have h2 : q * |(∑ j : Fin N, α j ^ 2) / 2 - D| ≤ q * (Real.pi ^ 4 / 48) * (D * Real.sqrt D) :=
    (mul_le_mul_of_nonneg_left hcos_err hq_nn).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [pow_pos Real.pi_pos 4]) hq_nn)
        (mul_nonneg hD_nn (Real.sqrt_nonneg D))
  calc |(d - ((suNYM2DSystem N hN).char lam U).re) - q * D|
      ≤ d * (M_gen * r) ^ 3 / 6 + q * |(∑ j : Fin N, α j ^ 2) / 2 - D| := htri.trans (add_le_add htay le_rfl)
    _ ≤ (d * M_gen ^ 3 / 6) * (Real.pi / Real.sqrt 2) ^ 3 * (D * Real.sqrt D) + q * (Real.pi ^ 4 / 48) * (D * Real.sqrt D) := add_le_add hr3 h2
    _ = C * (D * Real.sqrt D) := (add_mul _ _ _).symm

end
end EverythingIsALie.YangMills2D.SUN
