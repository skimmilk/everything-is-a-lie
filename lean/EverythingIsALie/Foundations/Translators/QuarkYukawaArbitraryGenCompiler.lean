/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Arbitrary-`N_g` Quark Yukawa, Kobayashi–Maskawa Threshold, `U(1)_F` Texture, and GUT Compilers

Compiles arbitrary-generation quark Yukawa symmetries into output-side `paramsOn`, `predictionsOn`,
and `volume = 0` bounds on `Parameter.lean` and `ParameterBridge.lean`:
1. `U(N_g)^3` bi-unitary flavor action, trivial `U(1)_B` stabilizer, `2 N_g - 1` CKM phases,
   Kobayashi–Maskawa counts (`N_g^2 + 1`) and CP threshold (`3 ≤ N_g`), smooth quotient of
   `U(N_g) / T^{2 N_g - 1}` (`paramsOn ≤ N_g^2 + 1`), and direct `N_g = 2` zero-CP theorem (`≤ 5`).
2. `U(1)_F` quark texture-zero compiler (`u1QuarkFlavorMask`, `paramsOn ≤ 2*(a_u + a_d) - p`) and
   `N_g = 3` Hermitian Fritzsch 6-zero (`≤ 8`) and diagonal `U(1)_F` (`≤ 6`) compilations.
3. Minimal `SU(5)` (`Y_e = Y_dᵀ` ⇒ `paramsOn ≤ 2 N_g`, `N_g ≤ predictionsOn`) and minimal `SO(10)`
   single-`10_H` (`V_CKM = I`, `paramsOn ≤ N_g + 1`, `N_g^2 - N_g ≤ predictionsOn`).
-/

open MeasureTheory Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.Parameters
noncomputable section

/-! ## 0. Algebraic and Smoothness Primitives -/

private lemma finrank_real_complex : Module.finrank ℝ ℂ = 2 := by rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq]; simp [Module.finrank_prod]
private lemma re_star_mul_self (z : ℂ) : (star z * z).re = Complex.normSq z := by simp [Complex.normSq_apply]
private lemma re_mul_star_self (z : ℂ) : (z * star z).re = Complex.normSq z := by rw [mul_comm]; exact re_star_mul_self z
private lemma exp_I_mul_conj (x : ℝ) : star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) := by change (starRingEnd ℂ) _ = _; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
private lemma exp_I_mul_mul_conj (x : ℝ) : Complex.exp (Complex.I * (x : ℂ)) * star (Complex.exp (Complex.I * (x : ℂ))) = 1 := by rw [exp_I_mul_conj, ← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
private lemma exp_neg_arg_mul_eq_norm (z : ℂ) : Complex.exp (Complex.I * ((-z.arg : ℝ) : ℂ)) * z = (‖z‖ : ℂ) := by
  rw [show Complex.I * ((-z.arg : ℝ) : ℂ) = -(z.arg * Complex.I) by push_cast; ring]; nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I z]; rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
private lemma exp_neg_I_arg_mul (z : ℂ) : Complex.exp (-(Complex.I * (z.arg : ℂ))) * z = (‖z‖ : ℂ) := by simpa [mul_neg] using exp_neg_arg_mul_eq_norm z
private def matEntryCLM (n : ℕ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
private lemma matEntryCLM_apply (n : ℕ) (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) : matEntryCLM n i j M = M i j := rfl
private lemma diff_mat_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {f g : E → Matrix (Fin n) (Fin n) ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) : Differentiable ℝ (fun x => f x * g x) :=
  differentiable_pi.mpr fun i => differentiable_pi.mpr fun j => by simp_rw [Matrix.mul_apply]; exact Differentiable.fun_sum fun r _ => ((matEntryCLM n i r).differentiable.fun_comp hf).fun_mul ((matEntryCLM n r j).differentiable.fun_comp hg)
private lemma diff_mat_conjT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {f : E → Matrix (Fin n) (Fin n) ℂ} (hf : Differentiable ℝ f) : Differentiable ℝ (fun x => (f x)ᴴ) :=
  differentiable_pi.mpr fun i => differentiable_pi.mpr fun j => Complex.conjCLE.differentiable.fun_comp ((matEntryCLM n j i).differentiable.fun_comp hf)
private lemma unitary_row_normSq_sum {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) : ∑ j : Fin n, Complex.normSq (U.1 i j) = 1 := by
  have hre := congrArg Complex.re (congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) i) i)
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at hre; simpa only [re_mul_star_self] using hre
private lemma unitary_col_normSq_sum {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (j : Fin n) : ∑ i : Fin n, Complex.normSq (U.1 i j) = 1 := by
  have hre := congrArg Complex.re (congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) j) j)
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at hre; simpa only [re_star_mul_self] using hre
private lemma unitary_act_cancel {N_g : ℕ} (A : Matrix (Fin N_g) (Fin N_g) ℂ) (P1 P2 Q1 Q2 : Matrix.unitaryGroup (Fin N_g) ℂ) : (P1 * star Q1).1 * (Q1.1 * A * Q2.1ᴴ) * (P2 * star Q2).1ᴴ = P1.1 * A * P2.1ᴴ := by
  have h1 : (P1 * star Q1).1 = P1.1 * Q1.1ᴴ := rfl; have h2 : (P2 * star Q2).1ᴴ = Q2.1 * P2.1ᴴ := by change (P2.1 * Q2.1ᴴ)ᴴ = _; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h1, h2]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q1.1ᴴ Q1.1, show Q1.1ᴴ * Q1.1 = 1 from Matrix.mem_unitaryGroup_iff'.mp Q1.2, Matrix.one_mul, ← Matrix.mul_assoc Q2.1ᴴ Q2.1, show Q2.1ᴴ * Q2.1 = 1 from Matrix.mem_unitaryGroup_iff'.mp Q2.2, Matrix.one_mul]
private lemma two_mul_card_strictLT (N_g : ℕ) : 2 * (Finset.univ.filter fun p : Fin N_g × Fin N_g => p.1 < p.2).card + N_g = N_g * N_g := by
  set hi := Finset.univ.filter fun p : Fin N_g × Fin N_g => p.1 < p.2; set lo := Finset.univ.filter fun p : Fin N_g × Fin N_g => p.2 < p.1; set dg := Finset.univ.filter fun p : Fin N_g × Fin N_g => p.1 = p.2
  have hlo : lo.card = hi.card := Finset.card_bij (fun p _ => p.swap) (fun _ hp => by simpa [lo, hi] using hp) (fun _ _ _ _ h => Prod.swap_injective h) (fun p hp => ⟨p.swap, by simpa [lo, hi] using hp, Prod.swap_swap p⟩)
  have hdg : dg.card = N_g := (Finset.card_bij (fun (a : Fin N_g) _ => (a, a)) (fun _ _ => by simp) (fun _ _ _ _ h => (Prod.mk.inj h).1) (fun p hp => ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hp).2⟩)).symm.trans (by simp)
  have hun : (hi ∪ lo) ∪ dg = Finset.univ := by ext ⟨a, b⟩; simp only [hi, lo, dg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; rcases lt_trichotomy a b with h | h | h <;> [exact Or.inl (Or.inl h); exact Or.inr h; exact Or.inl (Or.inr h)]
  have hd1 : Disjoint hi lo := Finset.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hd2 : Disjoint (hi ∪ lo) dg := Finset.disjoint_left.mpr fun _ h1 h2 => by rcases Finset.mem_union.mp h1 with h1 | h1 <;> exact lt_irrefl _ ((Finset.mem_filter.mp h2).2 ▸ (Finset.mem_filter.mp h1).2)
  have htot := congrArg Finset.card hun; rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hlo, hdg, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot; omega

/-! ## 1. Arbitrary-`N_g` Quark Yukawa Flavor Action & Kobayashi–Maskawa Counts -/

abbrev YukPair (N_g : ℕ) := Matrix (Fin N_g) (Fin N_g) ℂ × Matrix (Fin N_g) (Fin N_g) ℂ
def diagPhase {N_g : ℕ} (α : Fin N_g → ℝ) : Matrix.unitaryGroup (Fin N_g) ℂ :=
  ⟨Matrix.diagonal fun j => Complex.exp (Complex.I * (α j : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> [ (subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]; exact exp_I_mul_mul_conj _); simp [hij] ]⟩
def baryonPhase {N_g : ℕ} (θ : ℝ) : Matrix.unitaryGroup (Fin N_g) ℂ := diagPhase (fun _ => θ)
def quarkFlavorAct {N_g : ℕ} (g : Matrix.unitaryGroup (Fin N_g) ℂ × Matrix.unitaryGroup (Fin N_g) ℂ × Matrix.unitaryGroup (Fin N_g) ℂ) (Y : YukPair N_g) : YukPair N_g := (g.1.1 * Y.1 * g.2.1.1ᴴ, g.1.1 * Y.2 * g.2.2.1ᴴ)
private lemma diagPhase_act_entry {N_g : ℕ} (a b : Fin N_g → ℝ) (M : Matrix (Fin N_g) (Fin N_g) ℂ) (i j : Fin N_g) : ((diagPhase a).1 * M * (diagPhase b).1ᴴ) i j = Complex.exp (Complex.I * ((a i - b j : ℝ) : ℂ)) * M i j := by
  change ((Matrix.diagonal fun k => Complex.exp (Complex.I * (a k : ℂ))) * M * (Matrix.diagonal fun k => Complex.exp (Complex.I * (b k : ℂ)))ᴴ) i j = _
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]; simp only [Pi.star_apply, exp_I_mul_conj]; rw [mul_right_comm, ← Complex.exp_add]; congr 2; push_cast; ring
theorem baryon_stabilizer_trivial {N_g : ℕ} (θ : ℝ) (Y : YukPair N_g) : quarkFlavorAct (baryonPhase θ, baryonPhase θ, baryonPhase θ) Y = Y :=
  Prod.ext (by ext i j; simp [quarkFlavorAct, baryonPhase, diagPhase_act_entry]) (by ext i j; simp [quarkFlavorAct, baryonPhase, diagPhase_act_entry])
def rephaseUnitary {N_g : ℕ} (α β : Fin N_g → ℝ) (V : Matrix.unitaryGroup (Fin N_g) ℂ) : Matrix.unitaryGroup (Fin N_g) ℂ := diagPhase α * V * star (diagPhase β)
theorem rephaseUnitary_apply {N_g : ℕ} (α β : Fin N_g → ℝ) (V : Matrix.unitaryGroup (Fin N_g) ℂ) (i j : Fin N_g) : (rephaseUnitary α β V).1 i j = Complex.exp (Complex.I * ((α i - β j : ℝ) : ℂ)) * V.1 i j := diagPhase_act_entry α β V.1 i j
theorem quarkFlavorAct_diag_ckm {N_g : ℕ} (α β r_u r_d : Fin N_g → ℝ) (V : Matrix.unitaryGroup (Fin N_g) ℂ) :
    quarkFlavorAct (diagPhase α, diagPhase α, diagPhase β) (Matrix.diagonal fun i => (r_u i : ℂ), V.1 * Matrix.diagonal fun i => (r_d i : ℂ)) =
    (Matrix.diagonal fun i => (r_u i : ℂ), (rephaseUnitary α β V).1 * Matrix.diagonal fun i => (r_d i : ℂ)) :=
  Prod.ext (by ext i j; simp only [quarkFlavorAct, diagPhase_act_entry]; by_cases h : i = j <;> [ (subst h; simp); simp [h] ]) (by ext i j; simp only [quarkFlavorAct, diagPhase_act_entry, Matrix.mul_diagonal, rephaseUnitary_apply]; ring)
theorem rephaseUnitary_uniform_shift {N_g : ℕ} (α β : Fin N_g → ℝ) (θ : ℝ) (V : Matrix.unitaryGroup (Fin N_g) ℂ) : rephaseUnitary (fun i => α i + θ) (fun i => β i + θ) V = rephaseUnitary α β V := by ext i j; simp only [rephaseUnitary_apply]; congr 3; push_cast; ring
def ckmPhaseMap (N_g : ℕ) : ((Fin N_g → ℝ) × (Fin N_g → ℝ)) →ₗ[ℝ] (Fin N_g × Fin N_g → ℝ) where
  toFun p ij := p.1 ij.1 - p.2 ij.2; map_add' _ _ := by funext _; simp; ring
  map_smul' _ _ := by funext _; simp [mul_sub]
theorem ckmPhaseMap_finrank (N_g : ℕ) (hN : 1 ≤ N_g) : Module.finrank ℝ (LinearMap.range (ckmPhaseMap N_g)) = 2 * N_g - 1 := by
  have hRN := LinearMap.finrank_range_add_finrank_ker (ckmPhaseMap N_g); have hDom : Module.finrank ℝ ((Fin N_g → ℝ) × (Fin N_g → ℝ)) = 2 * N_g := by simp [Module.finrank_prod]; ring
  let i0 : Fin N_g := ⟨0, by omega⟩
  let eKer : ℝ ≃ₗ[ℝ] LinearMap.ker (ckmPhaseMap N_g) :=
    { toFun := fun t => ⟨(fun _ => t, fun _ => t), by rw [LinearMap.mem_ker]; funext _; simp [ckmPhaseMap]⟩, invFun := fun p => p.1.1 i0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl
      right_inv := fun ⟨⟨α, β⟩, hp⟩ => by rw [LinearMap.mem_ker] at hp; have hEq : ∀ i j, α i = β j := fun i j => sub_eq_zero.mp (congrFun hp (i, j)); exact Subtype.ext (Prod.ext (funext fun i => (hEq i0 i0).trans (hEq i i0).symm) (funext fun j => hEq i0 j)) }
  have hKer : Module.finrank ℝ (LinearMap.ker (ckmPhaseMap N_g)) = 1 := by rw [← eKer.finrank_eq, Module.finrank_self]
  omega
def kmMasses (N_g : ℕ) : ℕ := 2 * N_g
def kmAngles (N_g : ℕ) : ℕ := N_g * (N_g - 1) / 2
def kmCPPhases (N_g : ℕ) : ℕ := (N_g - 1) * (N_g - 2) / 2
theorem km_count_identity (N_g : ℕ) (hN : 1 ≤ N_g) : kmMasses N_g + kmAngles N_g + kmCPPhases N_g = N_g ^ 2 + 1 := by
  induction N_g with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ k =>
      have hPrev := ih (by omega); unfold kmMasses kmAngles kmCPPhases at hPrev ⊢
      have h1 : (k + 2) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1) := by rw [show (k + 2) * (k + 1) = (k + 1) * k + (k + 1) * 2 by ring, Nat.add_mul_div_right _ _ (by norm_num)]
      have h2 : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by cases k with | zero => decide | succ m => rw [show (m + 2) * (m + 1) = (m + 1) * m + (m + 1) * 2 by ring, Nat.add_mul_div_right _ _ (by norm_num)]; simp
      have hP : 2 * (k + 1) + (k + 1) * k / 2 + k * (k - 1) / 2 = (k + 1) ^ 2 + 1 := by simpa [show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega] using hPrev
      change 2 * (k + 2) + (k + 2) * (k + 1) / 2 + (k + 1) * k / 2 = (k + 2) ^ 2 + 1; rw [h1, h2]; nlinarith
theorem km_cp_phase_pos_iff (N_g : ℕ) : 0 < kmCPPhases N_g ↔ 3 ≤ N_g := by
  unfold kmCPPhases; constructor
  · intro h; by_contra hlt; interval_cases N_g <;> simp at h
  · intro h; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; have : 2 ≤ (3 + k - 1) * (3 + k - 2) := (by rw [show 3 + k - 1 = k + 2 by omega, show 3 + k - 2 = k + 1 by omega]; nlinarith); omega
theorem km_cp_phase_values : kmCPPhases 1 = 0 ∧ kmCPPhases 2 = 0 ∧ kmCPPhases 3 = 1 ∧ kmCPPhases 4 = 3 := by decide

/-! ## 2. Smooth Quotient of `U(N_g) / T^{2 N_g - 1}` (`paramsOn ≤ N_g^2 + 1`) & `N_g = 2` Zero-CP Theorem -/

def IsQuarkFlavorInvariant {N_g m : ℕ} (Φ : YukPair N_g → Obs m) : Prop := ∀ g Y, Φ (quarkFlavorAct g Y) = Φ Y
def IsQuarkFlavorInvariantSet {N_g : ℕ} (Ω : Set (YukPair N_g)) : Prop := ∀ g Y, Y ∈ Ω → quarkFlavorAct g Y ∈ Ω
def BiUnitaryChart (N_g : ℕ) : Set (YukPair N_g) := {Y | ∃ (g : _) (r_u r_d : Fin N_g → ℝ) (V : Matrix.unitaryGroup (Fin N_g) ℂ), Y = quarkFlavorAct g (Matrix.diagonal fun i => (r_u i : ℂ), V.1 * Matrix.diagonal fun i => (r_d i : ℂ))}
def RegularBiUnitaryChart (N_g : ℕ) (hN : 1 ≤ N_g) : Set (YukPair N_g) :=
  {Y | ∃ (g : _) (r_u r_d : Fin N_g → ℝ) (V : Matrix.unitaryGroup (Fin N_g) ℂ), (∀ j, V.1 ⟨0, hN⟩ j ≠ 0) ∧ (∀ i, V.1 i ⟨0, hN⟩ ≠ 0) ∧ Y = quarkFlavorAct g (Matrix.diagonal fun i => (r_u i : ℂ), V.1 * Matrix.diagonal fun i => (r_d i : ℂ))}

private def gramFDerivCLM {N_g : ℕ} (V₀ : Matrix (Fin N_g) (Fin N_g) ℂ) (i j : Fin N_g) : Matrix (Fin N_g) (Fin N_g) ℂ →L[ℝ] ℂ :=
  ∑ r : Fin N_g, (star (V₀ r i) • matEntryCLM N_g r j + (V₀ r j) • (Complex.conjCLE.toContinuousLinearMap.comp (matEntryCLM N_g r i)))

private lemma gramFDerivCLM_apply {N_g : ℕ} (V₀ dV : Matrix (Fin N_g) (Fin N_g) ℂ) (i j : Fin N_g) : gramFDerivCLM V₀ i j dV = (V₀ᴴ * dV + dVᴴ * V₀) i j := by
  rw [gramFDerivCLM]; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_add_distrib, matEntryCLM_apply, mul_comm]

private lemma mat_gram_fderiv {N_g : ℕ} (V₀ : Matrix (Fin N_g) (Fin N_g) ℂ) (i j : Fin N_g) : HasFDerivAt (fun V : Matrix (Fin N_g) (Fin N_g) ℂ => (Vᴴ * V) i j) (gramFDerivCLM V₀ i j) V₀ := by
  have hsum : HasFDerivAt (fun V : Matrix (Fin N_g) (Fin N_g) ℂ => ∑ r : Fin N_g, star (V r i) * V r j) (gramFDerivCLM V₀ i j) V₀ :=
    HasFDerivAt.fun_sum fun r _ => ((Complex.conjCLE.toContinuousLinearMap.comp (matEntryCLM N_g r i)).hasFDerivAt (x := V₀)).mul ((matEntryCLM N_g r j).hasFDerivAt (x := V₀))
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun V => by simp [Matrix.mul_apply, Matrix.conjTranspose_apply])

private lemma unitary_slice_tangent_surj {N_g : ℕ} (hN : 1 ≤ N_g) {V₀ : Matrix (Fin N_g) (Fin N_g) ℂ}
    (hVU : V₀ ∈ Matrix.unitaryGroup (Fin N_g) ℂ) (hrow : ∀ j, (V₀ ⟨0, hN⟩ j).im = 0 ∧ 0 < (V₀ ⟨0, hN⟩ j).re) (hcol : ∀ i, (V₀ i ⟨0, hN⟩).im = 0 ∧ 0 < (V₀ i ⟨0, hN⟩).re)
    (d : Fin N_g → ℝ) (u : (Finset.univ.filter fun p : Fin N_g × Fin N_g => p.1 < p.2) → ℂ) (b : Fin N_g → ℝ) (a : Fin (N_g - 1) → ℝ) :
    ∃ dV : Matrix (Fin N_g) (Fin N_g) ℂ, (∀ i, ((V₀ᴴ * dV + dVᴴ * V₀) i i).re = d i) ∧ (∀ q, (V₀ᴴ * dV + dVᴴ * V₀) q.1.1 q.1.2 = u q) ∧
      (∀ j, (dV ⟨0, hN⟩ j).im = b j) ∧ (∀ i : Fin (N_g - 1), (dV ⟨i.1 + 1, by omega⟩ ⟨0, hN⟩).im = a i) := by
  let i0 : Fin N_g := ⟨0, hN⟩
  let H : Matrix (Fin N_g) (Fin N_g) ℂ := Matrix.of fun i j => if hlt : i < j then u ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    else if hgt : j < i then star (u ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩) else (d i : ℂ)
  have hHerm : Hᴴ = H := by ext i j; simp only [H, Matrix.conjTranspose_apply, Matrix.of_apply]; rcases lt_trichotomy i j with h | rfl | h <;> [simp [h, lt_asymm h]; simp; simp [h, lt_asymm h]]
  let B := V₀ * ((2⁻¹ : ℂ) • H); let β : Fin N_g → ℝ := fun j => -(b j - (B i0 j).im) / (V₀ i0 j).re
  let α : Fin N_g → ℝ := fun i => if h0 : i.1 = 0 then 0 else β i0 + (a ⟨i.1 - 1, by omega⟩ - (B i i0).im) / (V₀ i i0).re
  let A : Matrix (Fin N_g) (Fin N_g) ℂ := Complex.I • (V₀ᴴ * Matrix.diagonal (fun i => (α i : ℂ)) * V₀ - Matrix.diagonal (fun j => (β j : ℂ)))
  have hDiagR : ∀ f : Fin N_g → ℝ, (Matrix.diagonal fun i => (f i : ℂ))ᴴ = Matrix.diagonal fun i => (f i : ℂ) := fun f => by rw [Matrix.diagonal_conjTranspose]; ext i j; by_cases h : i = j <;> [ (subst h; simp); simp [h] ]
  have hAskew : Aᴴ = -A := by simp only [A, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDiagR, Matrix.mul_assoc]
  have hV0u1 : V₀ᴴ * V₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hVU; have hV0u2 : V₀ * V₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hVU
  let dV : Matrix (Fin N_g) (Fin N_g) ℂ := V₀ * ((2⁻¹ : ℂ) • H + A)
  have hUnit : V₀ᴴ * dV + dVᴴ * V₀ = H := by
    have h1 : V₀ᴴ * dV = (2⁻¹ : ℂ) • H + A := by simp only [dV, ← Matrix.mul_assoc, hV0u1, Matrix.one_mul]
    have h2 : dVᴴ * V₀ = (2⁻¹ : ℂ) • H - A := by simp only [dV, Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hHerm, hAskew, Matrix.mul_assoc, hV0u1, Matrix.mul_one]; rw [show star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) by simp, sub_eq_add_neg]
    rw [h1, h2]; ext i j; simp; ring
  have hImVA : ∀ i j, (V₀ i j).im = 0 → ((V₀ * A) i j).im = (α i - β j) * (V₀ i j).re := fun i j him => by
    rw [show V₀ * A = Complex.I • (Matrix.diagonal (fun i => (α i : ℂ)) * V₀ - V₀ * Matrix.diagonal (fun j => (β j : ℂ))) by simp only [A, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, hV0u2, Matrix.one_mul]]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.I_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him]; ring
  refine ⟨dV, fun i => by rw [hUnit]; simp [H], fun q => by rw [hUnit]; simp [H, (Finset.mem_filter.mp q.2).2], fun j => ?_, fun i => ?_⟩
  · have hdV : dV i0 j = B i0 j + (V₀ * A) i0 j := by simp [dV, B, Matrix.mul_add]
    change (dV i0 j).im = b j; rw [hdV, Complex.add_im, hImVA i0 j (hrow j).1, show α i0 = 0 by simp [α, i0]]; simp only [β]; have hre : (V₀ i0 j).re ≠ 0 := (hrow j).2.ne'; rw [zero_sub, neg_div, neg_neg, div_mul_cancel₀ _ hre, add_sub_cancel]
  · let ii : Fin N_g := ⟨i.1 + 1, by omega⟩; have hdV : dV ii i0 = B ii i0 + (V₀ * A) ii i0 := by simp [dV, B, Matrix.mul_add]
    change (dV ii i0).im = a i; rw [hdV, Complex.add_im, hImVA ii i0 (hcol ii).1]; simp only [α, ii, show i.1 + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel]
    have hre : (V₀ ii i0).re ≠ 0 := (hcol ii).2.ne'; change (B ii i0).im + (β i0 + (a i - (B ii i0).im) / (V₀ ii i0).re - β i0) * (V₀ ii i0).re = a i; rw [add_sub_cancel_left, div_mul_cancel₀ _ hre, add_sub_cancel]

/-- Phase-fixed positive-first-row/column unitary slice `U(N_g) / T^{2 N_g - 1}` swept by `(N_g - 1)^2` real coords. -/
theorem unitary_phase_quotient_swept (N_g : ℕ) (hN : 1 ≤ N_g) :
    ∃ (ι : Type) (_ : Countable ι) (s : ι → Set (Fin ((N_g - 1) ^ 2) → ℝ)) (W : ι → (Fin ((N_g - 1) ^ 2) → ℝ) → Matrix (Fin N_g) (Fin N_g) ℂ),
      (∀ idx, DifferentiableOn ℝ (W idx) (s idx)) ∧
      (∀ V : Matrix.unitaryGroup (Fin N_g) ℂ, (∀ j, V.1 ⟨0, hN⟩ j ≠ 0) → (∀ i, V.1 i ⟨0, hN⟩ ≠ 0) → ∃ idx x, x ∈ s idx ∧ ∃ α β, (rephaseUnitary α β V).1 = W idx x) := by
  let i0 : Fin N_g := ⟨0, hN⟩; set hi : Finset (Fin N_g × Fin N_g) := Finset.univ.filter fun p => p.1 < p.2
  have hMatDim : Module.finrank ℝ (Matrix (Fin N_g) (Fin N_g) ℂ) = Module.finrank ℝ (Obs (2 * N_g ^ 2)) := by
    change Module.finrank ℝ (Fin N_g → Fin N_g → ℂ) = _; simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, finrank_real_complex, Module.finrank_self]; ring
  obtain ⟨eMat⟩ : Nonempty (Matrix (Fin N_g) (Fin N_g) ℂ ≃L[ℝ] Obs (2 * N_g ^ 2)) := ⟨(LinearEquiv.ofFinrankEq _ _ hMatDim).toContinuousLinearEquiv⟩
  let EC := (Fin N_g → ℝ) × (hi → ℂ) × (Fin N_g → ℝ) × (Fin (N_g - 1) → ℝ)
  have hCstrDim : Module.finrank ℝ EC = Module.finrank ℝ (Fin (N_g ^ 2 + (2 * N_g - 1)) → ℝ) := by
    have hhi : 2 * hi.card + N_g = N_g * N_g := two_mul_card_strictLT N_g
    simp only [EC, Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe, smul_eq_mul, Module.finrank_self, finrank_real_complex]
    have hsq : N_g ^ 2 = N_g * N_g := sq N_g; omega
  obtain ⟨eC⟩ : Nonempty (EC ≃L[ℝ] (Fin (N_g ^ 2 + (2 * N_g - 1)) → ℝ)) := ⟨(LinearEquiv.ofFinrankEq _ _ hCstrDim).toContinuousLinearEquiv⟩
  let Fraw : Matrix (Fin N_g) (Fin N_g) ℂ → EC := fun V => (fun i => ((Vᴴ * V) i i).re - 1, fun q => (Vᴴ * V) q.1.1 q.1.2, fun j => (V i0 j).im, fun i => (V ⟨i.1 + 1, by omega⟩ i0).im)
  let F : Obs (2 * N_g ^ 2) → (Fin (N_g ^ 2 + (2 * N_g - 1)) → ℝ) := fun y => eC (Fraw (eMat.symm y))
  have hProdC1 : ∀ i j : Fin N_g, ContDiff ℝ 1 (fun V : Matrix (Fin N_g) (Fin N_g) ℂ => (Vᴴ * V) i j) := fun i j => by
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]; exact ContDiff.sum fun r _ => (Complex.conjCLE.contDiff.comp (matEntryCLM N_g r i).contDiff).mul (matEntryCLM N_g r j).contDiff
  have hF1 : ContDiff ℝ 1 (fun V : Matrix (Fin N_g) (Fin N_g) ℂ => fun i : Fin N_g => ((Vᴴ * V) i i).re - 1) := contDiff_pi.mpr fun i => (Complex.reCLM.contDiff.comp (hProdC1 i i)).sub contDiff_const
  have hF2 : ContDiff ℝ 1 (fun V : Matrix (Fin N_g) (Fin N_g) ℂ => fun q : hi => (Vᴴ * V) q.1.1 q.1.2) := contDiff_pi.mpr fun q => hProdC1 q.1.1 q.1.2
  have hF3 : ContDiff ℝ 1 (fun V : Matrix (Fin N_g) (Fin N_g) ℂ => fun j : Fin N_g => (V i0 j).im) := contDiff_pi.mpr fun j => Complex.imCLM.contDiff.comp (matEntryCLM N_g i0 j).contDiff
  have hF4 : ContDiff ℝ 1 (fun V : Matrix (Fin N_g) (Fin N_g) ℂ => fun i : Fin (N_g - 1) => (V ⟨i.1 + 1, by omega⟩ i0).im) := contDiff_pi.mpr fun i => Complex.imCLM.contDiff.comp (matEntryCLM N_g ⟨i.1 + 1, by omega⟩ i0).contDiff
  have hFC1 : ContDiff ℝ 1 F := eC.contDiff.comp ((hF1.prodMk (hF2.prodMk (hF3.prodMk hF4))).comp eMat.symm.contDiff)
  let Lraw (V₀ : Matrix (Fin N_g) (Fin N_g) ℂ) : Matrix (Fin N_g) (Fin N_g) ℂ →L[ℝ] EC :=
    (ContinuousLinearMap.pi fun i => Complex.reCLM.comp (gramFDerivCLM V₀ i i)).prod ((ContinuousLinearMap.pi fun q : hi => gramFDerivCLM V₀ q.1.1 q.1.2).prod
      ((ContinuousLinearMap.pi fun j => Complex.imCLM.comp (matEntryCLM N_g i0 j)).prod (ContinuousLinearMap.pi fun i : Fin (N_g - 1) => Complex.imCLM.comp (matEntryCLM N_g ⟨i.1 + 1, by omega⟩ i0))))
  have hFrawDeriv : ∀ V₀, HasFDerivAt Fraw (Lraw V₀) V₀ := fun V₀ => HasFDerivAt.prodMk (hasFDerivAt_pi.mpr fun i => (Complex.reCLM.hasFDerivAt.comp V₀ (mat_gram_fderiv V₀ i i)).sub_const 1)
    (HasFDerivAt.prodMk (hasFDerivAt_pi.mpr fun q => mat_gram_fderiv V₀ q.1.1 q.1.2)
      (HasFDerivAt.prodMk (hasFDerivAt_pi.mpr fun j => Complex.imCLM.hasFDerivAt.comp V₀ (matEntryCLM N_g i0 j).hasFDerivAt) (hasFDerivAt_pi.mpr fun i => Complex.imCLM.hasFDerivAt.comp V₀ (matEntryCLM N_g ⟨i.1 + 1, by omega⟩ i0).hasFDerivAt)))
  let S : Set (Matrix (Fin N_g) (Fin N_g) ℂ) := {V | V ∈ Matrix.unitaryGroup (Fin N_g) ℂ ∧ (∀ j, (V i0 j).im = 0 ∧ 0 < (V i0 j).re) ∧ (∀ i, (V i i0).im = 0 ∧ 0 < (V i i0).re)}
  have hS0 : ∀ y ∈ eMat '' S, F y = 0 := by
    rintro _ ⟨V, ⟨hVU, hrow, hcol⟩, rfl⟩; have hV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hVU
    have h0 : Fraw V = 0 := Prod.ext (funext fun i => by simp [Fraw, hV]) (Prod.ext (funext fun q => by simp [Fraw, hV, ne_of_lt (Finset.mem_filter.mp q.2).2]) (Prod.ext (funext fun j => (hrow j).1) (funext fun i => (hcol ⟨i.1 + 1, by omega⟩).1)))
    simp [F, h0]
  have hSreg : ∀ y ∈ eMat '' S, (fderiv ℝ F y).range = ⊤ := by
    rintro _ ⟨V₀, ⟨hVU, hrow, hcol⟩, rfl⟩
    have hD0 : HasFDerivAt Fraw (Lraw V₀) (eMat.symm (eMat V₀)) := by rw [eMat.symm_apply_apply]; exact hFrawDeriv V₀
    have hDF : HasFDerivAt F (eC.toContinuousLinearMap.comp ((Lraw V₀).comp eMat.symm.toContinuousLinearMap)) (eMat V₀) := eC.hasFDerivAt.comp _ (hD0.comp (eMat V₀) eMat.symm.hasFDerivAt)
    rw [hDF.fderiv, LinearMap.range_eq_top]; intro w; rcases hw : eC.symm w with ⟨d, u, b, a⟩; obtain ⟨dV, hd, hu, hb, ha⟩ := unitary_slice_tangent_surj hN hVU hrow hcol d u b a
    refine ⟨eMat dV, ?_⟩; show eC (Lraw V₀ (eMat.symm (eMat dV))) = w
    have hL : Lraw V₀ dV = (d, u, b, a) := Prod.ext
      (funext fun i => by change (gramFDerivCLM V₀ i i dV).re = d i; rw [gramFDerivCLM_apply]; exact hd i)
      (Prod.ext (funext fun q => by change gramFDerivCLM V₀ q.1.1 q.1.2 dV = u q; rw [gramFDerivCLM_apply]; exact hu q)
        (Prod.ext (funext fun j => by change (matEntryCLM N_g i0 j dV).im = b j; rw [matEntryCLM_apply]; exact hb j)
          (funext fun i => by change (matEntryCLM N_g ⟨i.1 + 1, by omega⟩ i0 dV).im = a i; rw [matEntryCLM_apply]; exact ha i)))
    rw [eMat.symm_apply_apply, hL, ← hw]; exact eC.apply_symm_apply w
  have hDimEq : 2 * N_g ^ 2 - (N_g ^ 2 + (2 * N_g - 1)) = (N_g - 1) ^ 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN; rw [show 2 * (1 + k) - 1 = 1 + 2 * k by omega, Nat.add_sub_cancel_left]; exact Nat.sub_eq_of_eq_add (by ring)
  have hPD : paramDim (eMat '' S) ≤ (N_g - 1) ^ 2 := hDimEq ▸ paramDim_le_of_regular_zeros (eMat '' S) hFC1 hS0 hSreg
  obtain ⟨ι, hι, s, g, hg, hcov⟩ := (paramDim_spec (eMat '' S)).mono_dim hPD
  refine ⟨ι, hι, s, fun idx x => eMat.symm (g idx x), fun idx => eMat.symm.differentiable.comp_differentiableOn (hg idx), fun V hrow hcol => ?_⟩
  let β : Fin N_g → ℝ := fun j => Complex.arg (V.1 i0 j); let α : Fin N_g → ℝ := fun i => if i = i0 then 0 else β i0 - Complex.arg (V.1 i i0)
  have hV'S : (rephaseUnitary α β V).1 ∈ S := ⟨(rephaseUnitary α β V).2,
    fun j => by rw [show (rephaseUnitary α β V).1 i0 j = (‖V.1 i0 j‖ : ℂ) by simp [rephaseUnitary_apply, α, β, exp_neg_I_arg_mul]]; exact ⟨Complex.ofReal_im _, norm_pos_iff.mpr (hrow j)⟩,
    fun i => by have hv : (rephaseUnitary α β V).1 i i0 = (‖V.1 i i0‖ : ℂ) := by by_cases hi0 : i = i0 <;> [ (subst hi0; simp [rephaseUnitary_apply, α, β, exp_neg_I_arg_mul]); simp [rephaseUnitary_apply, α, hi0, exp_neg_I_arg_mul] ]
                rw [hv]; exact ⟨Complex.ofReal_im _, norm_pos_iff.mpr (hcol i)⟩⟩
  obtain ⟨idx, x, hxs, hgx⟩ := mem_iUnion.1 (hcov ⟨(rephaseUnitary α β V).1, hV'S, rfl⟩); exact ⟨idx, x, hxs, α, β, by dsimp only; rw [hgx, eMat.symm_apply_apply]⟩

/-- **Arbitrary-`N_g` Quark Yukawa Parameter Bound (`quark_yukawa_paramsOn_le`).** -/
theorem quark_yukawa_paramsOn_le {N_g m : ℕ} (hN : 1 ≤ N_g) {Φ : YukPair N_g → Obs m} (hInv : IsQuarkFlavorInvariant Φ)
    {Ω : Set (YukPair N_g)} (hΩInv : IsQuarkFlavorInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω)
    {D : Set (YukPair N_g)} (hD : D ⊆ RegularBiUnitaryChart N_g hN) (hDΩ : D ⊆ Ω) : paramsOn Φ D ≤ N_g ^ 2 + 1 := by
  obtain ⟨ι, hι, s, W, hWdiff, hWcov⟩ := unitary_phase_quotient_swept N_g hN
  have hDim : 2 * N_g + (N_g - 1) ^ 2 = N_g ^ 2 + 1 := by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN; rw [Nat.add_sub_cancel_left]; ring
  let projW : (Fin (N_g ^ 2 + 1) → ℝ) →L[ℝ] (Fin ((N_g - 1) ^ 2) → ℝ) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨2 * N_g + i.1, by omega⟩
  let chart (idx : ι) (p : Fin (N_g ^ 2 + 1) → ℝ) : YukPair N_g := (Matrix.diagonal fun i => (p ⟨i.1, by omega⟩ : ℂ), W idx (projW p) * Matrix.diagonal fun i => (p ⟨N_g + i.1, by omega⟩ : ℂ))
  have hChartDiff : ∀ idx, DifferentiableOn ℝ (chart idx) (projW ⁻¹' s idx) := fun idx => by
    have hpr : ∀ j : Fin (N_g ^ 2 + 1), DifferentiableOn ℝ (fun p : Fin (N_g ^ 2 + 1) → ℝ => (p j : ℂ)) (projW ⁻¹' s idx) := fun j => (Complex.ofRealCLM.differentiable.fun_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N_g ^ 2 + 1) => ℝ) j).differentiable).differentiableOn
    have hw : DifferentiableOn ℝ (fun p => W idx (projW p)) (projW ⁻¹' s idx) := (hWdiff idx).comp projW.differentiableOn (mapsTo_preimage _ _)
    refine DifferentiableOn.prodMk (differentiableOn_pi.mpr fun i => differentiableOn_pi.mpr fun j => by by_cases hij : i = j <;> [ (subst hij; simpa [Matrix.diagonal_apply] using hpr _); simp [hij, differentiableOn_const] ])
      (differentiableOn_pi.mpr fun i => differentiableOn_pi.mpr fun j => by simp_rw [Matrix.mul_diagonal]; exact ((matEntryCLM N_g i j).differentiable.comp_differentiableOn hw).mul (hpr _))
  refine paramDim_le_of_sweptBy ⟨ι, hι, fun idx => (projW ⁻¹' s idx) ∩ (chart idx ⁻¹' Ω), fun idx => Φ ∘ chart idx, fun idx => hDiff.comp ((hChartDiff idx).mono inter_subset_left) fun _ h => h.2, ?_⟩
  rintro _ ⟨Y, hYD, rfl⟩; obtain ⟨g, ru, rd, V, hrow, hcol, rfl⟩ := hD hYD; obtain ⟨idx, w, hws, α, β, hW⟩ := hWcov V hrow hcol
  let p : Fin (N_g ^ 2 + 1) → ℝ := fun k => if h1 : k.1 < N_g then ru ⟨k.1, h1⟩ else if h2 : k.1 < 2 * N_g then rd ⟨k.1 - N_g, by omega⟩ else w ⟨k.1 - 2 * N_g, by omega⟩
  have hpw : projW p = w := funext fun i => by simp [projW, p, show ¬(2 * N_g + i.1 < N_g) by omega, show ¬(2 * N_g + i.1 < 2 * N_g) by omega]
  let gInv := (diagPhase α * star g.1, diagPhase α * star g.2.1, diagPhase β * star g.2.2)
  have hActEq : quarkFlavorAct gInv (quarkFlavorAct g (Matrix.diagonal fun i => (ru i : ℂ), V.1 * Matrix.diagonal fun i => (rd i : ℂ))) = chart idx p := by
    have h1 : quarkFlavorAct gInv (quarkFlavorAct g (Matrix.diagonal fun i => (ru i : ℂ), V.1 * Matrix.diagonal fun i => (rd i : ℂ))) =
        quarkFlavorAct (diagPhase α, diagPhase α, diagPhase β) (Matrix.diagonal fun i => (ru i : ℂ), V.1 * Matrix.diagonal fun i => (rd i : ℂ)) := Prod.ext (unitary_act_cancel _ _ _ _ _) (unitary_act_cancel _ _ _ _ _)
    rw [h1, quarkFlavorAct_diag_ckm, hW]; refine Prod.ext (by ext i j; by_cases h : i = j <;> [ (subst h; simp [chart, p]); simp [chart, h] ])
      (by simp only [chart, hpw]; congr 1; ext i j; by_cases h : i = j <;> [ (subst h; simp [p, show N_g + i.1 < 2 * N_g by omega]); simp [h] ])
  exact mem_iUnion.2 ⟨idx, p, ⟨by show projW p ∈ s idx; rw [hpw]; exact hws, by show chart idx p ∈ Ω; rw [← hActEq]; exact hΩInv gInv _ (hDΩ hYD)⟩, by simp only [Function.comp_apply, ← hActEq, hInv gInv]⟩

def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ![![(Real.cos θ : ℂ), (Real.sin θ : ℂ)], ![-(Real.sin θ : ℂ), (Real.cos θ : ℂ)]]
/-- **Explicit `N_g = 2` Zero-CP-Phase Theorem (`two_gen_ckm_real_orthogonal`).** -/
theorem two_gen_ckm_real_orthogonal (U : Matrix.unitaryGroup (Fin 2) ℂ) : ∃ (α β : Fin 2 → ℝ) (θ : ℝ), (rephaseUnitary α β U).1 = rot2 θ := by
  let β : Fin 2 → ℝ := ![Complex.arg (U.1 0 0), Complex.arg (U.1 0 1)]; let U1 := rephaseUnitary (fun _ => 0) β U; set c : ℝ := ‖U.1 0 0‖; set s : ℝ := ‖U.1 0 1‖
  have hU100 : U1.1 0 0 = (c : ℂ) := by simp [U1, rephaseUnitary_apply, β, exp_neg_I_arg_mul, c]
  have hU101 : U1.1 0 1 = (s : ℂ) := by simp [U1, rephaseUnitary_apply, β, exp_neg_I_arg_mul, s]
  have hcs : c ^ 2 + s ^ 2 = 1 := by have hr := unitary_row_normSq_sum U1 0; simp only [Fin.sum_univ_two, hU100, hU101, Complex.normSq_ofReal] at hr; nlinarith
  let θ : ℝ := Real.arccos c; have hcos : Real.cos θ = c := Real.cos_arccos (by linarith [norm_nonneg (U.1 0 0)]) (by nlinarith [norm_nonneg (U.1 0 0)])
  have hsin : Real.sin θ = s := by rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  have hOrth : (c : ℂ) * star (U1.1 1 0) + (s : ℂ) * star (U1.1 1 1) = 0 := by simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_two, hU100, hU101] using congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U1.2) 0) 1
  have hNorm10 : ‖U1.1 1 0‖ = s := by have hc0s := unitary_col_normSq_sum U1 0; simp only [Fin.sum_univ_two, hU100, Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ c from norm_nonneg _)] at hc0s; nlinarith [norm_nonneg (U1.1 1 0), norm_nonneg (U.1 0 1)]
  have hNorm11 : ‖U1.1 1 1‖ = c := by have hc1s := unitary_col_normSq_sum U1 1; simp only [Fin.sum_univ_two, hU101, Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ s from norm_nonneg _)] at hc1s; nlinarith [norm_nonneg (U1.1 1 1), norm_nonneg (U.1 0 0)]
  let φ : ℝ := if c = 0 then -Complex.arg (-U1.1 1 0) else -Complex.arg (U1.1 1 1); refine ⟨![0, φ], β, θ, ?_⟩
  have hStep : ∀ j : Fin 2, (rephaseUnitary ![0, φ] β U).1 1 j = Complex.exp (Complex.I * (φ : ℂ)) * U1.1 1 j := fun j => by
    simp only [U1, rephaseUnitary_apply, Matrix.cons_val_one, zero_sub]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hRow1 : (rephaseUnitary ![0, φ] β U).1 1 0 = -(s : ℂ) ∧ (rephaseUnitary ![0, φ] β U).1 1 1 = (c : ℂ) := by
    by_cases hcZ : c = 0
    · have h10 : Complex.exp (Complex.I * (φ : ℂ)) * U1.1 1 0 = -(s : ℂ) := by have h := exp_neg_arg_mul_eq_norm (-U1.1 1 0); simp only [norm_neg, hNorm10, mul_neg] at h; rw [show φ = -Complex.arg (-U1.1 1 0) from if_pos hcZ]; exact neg_eq_iff_eq_neg.mp h
      exact ⟨by rw [hStep 0, h10], by rw [hStep 1, norm_eq_zero.mp (hNorm11.trans hcZ), mul_zero, hcZ]; simp⟩
    · have h11 : Complex.exp (Complex.I * (φ : ℂ)) * U1.1 1 1 = (c : ℂ) := by rw [show φ = -Complex.arg (U1.1 1 1) from if_neg hcZ]; simpa [hNorm11] using exp_neg_arg_mul_eq_norm (U1.1 1 1)
      have hOrth' : (c : ℂ) * U1.1 1 0 + (s : ℂ) * U1.1 1 1 = 0 := by simpa [star_add, star_mul', Complex.star_def] using congrArg star hOrth
      have h10 : Complex.exp (Complex.I * (φ : ℂ)) * U1.1 1 0 = -(s : ℂ) := by
        have hmul : (c : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * U1.1 1 0) + (s : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * U1.1 1 1) = 0 := by linear_combination Complex.exp (Complex.I * (φ : ℂ)) * hOrth'
        rw [h11] at hmul; exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hcZ) (by linear_combination hmul)
      exact ⟨by rw [hStep 0, h10], by rw [hStep 1, h11]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp only [rot2, hcos, hsin] <;> first | exact hRow1.1 | exact hRow1.2 | simp [rephaseUnitary_apply, β, exp_neg_I_arg_mul, c, s]

/-- Direct `N_g = 2` bound on full `BiUnitaryChart 2`: `4` masses + `1` Cabibbo angle ≤ `5` parameters. -/
theorem two_gen_quark_paramsOn_le {m : ℕ} {Φ : YukPair 2 → Obs m} (hInv : IsQuarkFlavorInvariant Φ) {Ω : Set (YukPair 2)} (hΩInv : IsQuarkFlavorInvariantSet Ω)
    (hDiff : DifferentiableOn ℝ Φ Ω) {D : Set (YukPair 2)} (hD : D ⊆ BiUnitaryChart 2) (hDΩ : D ⊆ Ω) : paramsOn Φ D ≤ 5 := by
  let chart : (Fin 5 → ℝ) → YukPair 2 := fun p => (Matrix.diagonal ![((p 0 : ℝ) : ℂ), ((p 1 : ℝ) : ℂ)], rot2 (p 4) * Matrix.diagonal ![((p 2 : ℝ) : ℂ), ((p 3 : ℝ) : ℂ)])
  have hDiffC : Differentiable ℝ chart := by
    have hpr : ∀ k : Fin 5, Differentiable ℝ (fun p : Fin 5 → ℝ => (p k : ℂ)) := fun k => Complex.ofRealCLM.differentiable.fun_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).differentiable
    have hCos : Differentiable ℝ (fun p : Fin 5 → ℝ => (Real.cos (p 4) : ℂ)) := Complex.ofRealCLM.differentiable.fun_comp (Real.differentiable_cos.fun_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 4).differentiable)
    have hSin : Differentiable ℝ (fun p : Fin 5 → ℝ => (Real.sin (p 4) : ℂ)) := Complex.ofRealCLM.differentiable.fun_comp (Real.differentiable_sin.fun_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 4).differentiable)
    refine Differentiable.prodMk (differentiable_pi.mpr fun i => differentiable_pi.mpr fun j => by fin_cases i <;> fin_cases j <;> first | exact hpr _ | exact differentiable_const _)
      (differentiable_pi.mpr fun i => differentiable_pi.mpr fun j => by simp_rw [Matrix.mul_diagonal]; fin_cases i <;> fin_cases j <;> first | exact hCos.fun_mul (hpr _) | exact hSin.fun_mul (hpr _) | exact hSin.neg.fun_mul (hpr _))
  refine paramDim_le_of_sweptBy ⟨Unit, inferInstance, fun _ => chart ⁻¹' Ω, fun _ => Φ ∘ chart, fun _ => hDiff.comp hDiffC.differentiableOn (mapsTo_preimage _ _), ?_⟩
  rintro _ ⟨Y, hYD, rfl⟩; obtain ⟨g, ru, rd, V, rfl⟩ := hD hYD; obtain ⟨α, β, θ, hRot⟩ := two_gen_ckm_real_orthogonal V
  let gInv := (diagPhase α * star g.1, diagPhase α * star g.2.1, diagPhase β * star g.2.2)
  have hAct : quarkFlavorAct gInv (quarkFlavorAct g (Matrix.diagonal fun i => (ru i : ℂ), V.1 * Matrix.diagonal fun i => (rd i : ℂ))) = chart ![ru 0, ru 1, rd 0, rd 1, θ] := by
    have h1 : quarkFlavorAct gInv (quarkFlavorAct g (Matrix.diagonal fun i => (ru i : ℂ), V.1 * Matrix.diagonal fun i => (rd i : ℂ))) =
        quarkFlavorAct (diagPhase α, diagPhase α, diagPhase β) (Matrix.diagonal fun i => (ru i : ℂ), V.1 * Matrix.diagonal fun i => (rd i : ℂ)) := Prod.ext (unitary_act_cancel _ _ _ _ _) (unitary_act_cancel _ _ _ _ _)
    rw [h1, quarkFlavorAct_diag_ckm, hRot]; exact Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [chart]) (by ext i j; simp [chart, Matrix.mul_diagonal]; fin_cases j <;> simp)
  exact mem_iUnion.2 ⟨(), ![ru 0, ru 1, rd 0, rd 1, θ], by show chart _ ∈ Ω; rw [← hAct]; exact hΩInv gInv _ (hDΩ hYD), by simp only [Function.comp_apply, ← hAct, hInv gInv]⟩

/-! ## 3. Arbitrary-`N_g` `U(1)_F` Quark Texture-Zero Compiler -/

def u1UpMask {N_g : ℕ} (qQ qU : Fin N_g → ℤ) (qH : ℤ) (i j : Fin N_g) : Bool := decide (qQ i + qU j + qH ≠ 0)
def u1DownMask {N_g : ℕ} (qQ qD : Fin N_g → ℤ) (qH : ℤ) (i j : Fin N_g) : Bool := decide (qQ i + qD j - qH ≠ 0)
def u1QuarkFlavorMask {N_g : ℕ} (qQ qU qD : Fin N_g → ℤ) (qH : ℤ) : (Fin N_g → Fin N_g → Bool) × (Fin N_g → Fin N_g → Bool) := (u1UpMask qQ qU qH, u1DownMask qQ qD qH)
def quarkAllowed {N_g : ℕ} (mask : Fin N_g → Fin N_g → Bool) : Finset (Fin N_g × Fin N_g) := Finset.univ.filter fun p => mask p.1 p.2 = false
def quarkZeros {N_g : ℕ} (mask : Fin N_g → Fin N_g → Bool) : Finset (Fin N_g × Fin N_g) := Finset.univ.filter fun p => mask p.1 p.2 = true
def AllowedQuarkYukawa (N_g : ℕ) (maskU maskD : Fin N_g → Fin N_g → Bool) : Set (YukPair N_g) := {Y | (∀ i j, maskU i j = true → Y.1 i j = 0) ∧ (∀ i j, maskD i j = true → Y.2 i j = 0)}
def quarkRephase {N_g : ℕ} (φQ φU φD : Fin N_g → ℝ) (Y : YukPair N_g) : YukPair N_g := quarkFlavorAct (diagPhase φQ, diagPhase φU, diagPhase φD) Y
def quarkPhaseIncidence {N_g : ℕ} (P_u P_d : Finset (Fin N_g × Fin N_g)) : ((Fin N_g → ℝ) × (Fin N_g → ℝ) × (Fin N_g → ℝ)) →ₗ[ℝ] ((P_u → ℝ) × (P_d → ℝ)) where
  toFun φ := (fun e => φ.1 e.1.1 - φ.2.1 e.1.2, fun e => φ.1 e.1.1 - φ.2.2 e.1.2)
  map_add' _ _ := Prod.ext (funext fun _ => by simp; ring) (funext fun _ => by simp; ring)
  map_smul' _ _ := Prod.ext (funext fun _ => by simp [mul_sub]) (funext fun _ => by simp [mul_sub])
def IsQuarkPhaseFixing {N_g : ℕ} (maskU maskD : Fin N_g → Fin N_g → Bool) (P_u P_d : Finset (Fin N_g × Fin N_g)) : Prop := P_u ⊆ quarkAllowed maskU ∧ P_d ⊆ quarkAllowed maskD ∧ Function.Surjective (quarkPhaseIncidence P_u P_d)

/-- **Arbitrary-`N_g` Quark Texture-Zero Parameter Bound (`u1_quark_texture_paramsOn_le`).** -/
theorem u1_quark_texture_paramsOn_le {N_g m : ℕ} {maskU maskD : Fin N_g → Fin N_g → Bool} {P_u P_d : Finset (Fin N_g × Fin N_g)}
    (hFix : IsQuarkPhaseFixing maskU maskD P_u P_d) {Φ : YukPair N_g → Obs m} (hInv : IsQuarkFlavorInvariant Φ)
    {Ω : Set (YukPair N_g)} (hΩInv : IsQuarkFlavorInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω) {D : Set (YukPair N_g)} (hD : D ⊆ AllowedQuarkYukawa N_g maskU maskD) (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ 2 * ((quarkAllowed maskU).card + (quarkAllowed maskD).card) - (P_u.card + P_d.card) ∧
    m - (2 * ((quarkAllowed maskU).card + (quarkAllowed maskD).card) - (P_u.card + P_d.card)) ≤ predictionsOn Φ D ∧
    (2 * ((quarkAllowed maskU).card + (quarkAllowed maskD).card) - (P_u.card + P_d.card) < m → volume (Φ '' D) = 0) := by
  set Z_u := quarkZeros maskU; set Z_d := quarkZeros maskD; set r := 2 * ((quarkAllowed maskU).card + (quarkAllowed maskD).card) - (P_u.card + P_d.card)
  let L : YukPair N_g →ₗ[ℝ] (((Z_u → ℂ) × (Z_d → ℂ)) × ((P_u → ℝ) × (P_d → ℝ))) :=
    { toFun := fun Y => ((fun q => Y.1 q.1.1 q.1.2, fun q => Y.2 q.1.1 q.1.2), (fun q => (Y.1 q.1.1 q.1.2).im, fun q => (Y.2 q.1.1 q.1.2).im))
      map_add' := fun _ _ => Prod.ext (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)) (Prod.ext (funext fun _ => by simp) (funext fun _ => by simp))
      map_smul' := fun _ _ => Prod.ext (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)) (Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)) }
  have hDisj : ∀ (mask : Fin N_g → Fin N_g → Bool) (P : Finset (Fin N_g × Fin N_g)), P ⊆ quarkAllowed mask → ∀ p ∈ P, p ∉ quarkZeros mask := fun _ _ hP _ hp hZ => by have h1 := (Finset.mem_filter.mp (hP hp)).2; have h2 := (Finset.mem_filter.mp hZ).2; simp [h1] at h2
  have hLsurj : Function.Surjective L := fun ⟨⟨zu, zd⟩, ⟨pu, pd⟩⟩ =>
    ⟨(Matrix.of fun i j => if hZ : (i, j) ∈ Z_u then zu ⟨(i, j), hZ⟩ else if hP : (i, j) ∈ P_u then (pu ⟨(i, j), hP⟩ : ℂ) * Complex.I else 0,
      Matrix.of fun i j => if hZ : (i, j) ∈ Z_d then zd ⟨(i, j), hZ⟩ else if hP : (i, j) ∈ P_d then (pd ⟨(i, j), hP⟩ : ℂ) * Complex.I else 0),
      Prod.ext (Prod.ext (funext fun _ => by simp [L]) (funext fun _ => by simp [L])) (Prod.ext (funext fun q => by have hn : q.1 ∉ Z_u := hDisj maskU P_u hFix.1 q.1 q.2; simp [L, hn]) (funext fun q => by have hn : q.1 ∉ Z_d := hDisj maskD P_d hFix.2.1 q.1 q.2; simp [L, hn]))⟩
  have hDim : Module.finrank ℝ (Fin r → ℝ) = Module.finrank ℝ (LinearMap.ker L) := by
    have hRN := LinearMap.finrank_range_add_finrank_ker L; rw [LinearMap.range_eq_top.mpr hLsurj, finrank_top] at hRN
    have hMat : Module.finrank ℝ (Matrix (Fin N_g) (Fin N_g) ℂ) = 2 * (N_g * N_g) := by change Module.finrank ℝ (Fin N_g → Fin N_g → ℂ) = _; simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, finrank_real_complex]; ring
    have hDom : Module.finrank ℝ (YukPair N_g) = 4 * (N_g * N_g) := by rw [Module.finrank_prod, hMat]; ring
    have hTar : Module.finrank ℝ (((Z_u → ℂ) × (Z_d → ℂ)) × ((P_u → ℝ) × (P_d → ℝ))) = 2 * Z_u.card + 2 * Z_d.card + P_u.card + P_d.card := by simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, Module.finrank_self, finrank_real_complex]; ring
    have hPart : ∀ mask : Fin N_g → Fin N_g → Bool, (quarkAllowed mask).card + (quarkZeros mask).card = N_g * N_g := fun mask => by
      unfold quarkAllowed quarkZeros; simpa only [Bool.not_eq_false, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N_g × Fin N_g))) (p := fun p => mask p.1 p.2 = false)
    have hPu := Finset.card_le_card hFix.1; have hPd := Finset.card_le_card hFix.2.1; have h1 : (quarkAllowed maskU).card + Z_u.card = N_g * N_g := hPart maskU; have h2 : (quarkAllowed maskD).card + Z_d.card = N_g * N_g := hPart maskD; rw [Module.finrank_fin_fun]; omega
  let eK : (Fin r → ℝ) ≃ₗ[ℝ] LinearMap.ker L := LinearEquiv.ofFinrankEq _ _ hDim; let g : (Fin r → ℝ) →L[ℝ] YukPair N_g := LinearMap.toContinuousLinearMap ((LinearMap.ker L).subtype.comp eK.toLinearMap)
  have hPar : paramsOn Φ D ≤ r := by
    refine paramDim_le_of_sweptBy ⟨Unit, inferInstance, fun _ => g ⁻¹' Ω, fun _ => Φ ∘ g, fun _ => hDiff.comp g.differentiableOn (mapsTo_preimage g Ω), ?_⟩
    rintro _ ⟨Y, hYD, rfl⟩; obtain ⟨⟨φQ, φU, φD⟩, hφ⟩ := hFix.2.2 (fun e => -Complex.arg (Y.1 e.1.1 e.1.2), fun e => -Complex.arg (Y.2 e.1.1 e.1.2)); let Y' := quarkRephase φQ φU φD Y
    have hKer : Y' ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]; refine Prod.ext (Prod.ext (funext fun q => by simp [L, Y', quarkRephase, quarkFlavorAct, diagPhase_act_entry, (hD hYD).1 _ _ (Finset.mem_filter.mp q.2).2])
        (funext fun q => by simp [L, Y', quarkRephase, quarkFlavorAct, diagPhase_act_entry, (hD hYD).2 _ _ (Finset.mem_filter.mp q.2).2]))
        (Prod.ext
          (funext fun q => by have hq : φQ q.1.1 - φU q.1.2 = -Complex.arg (Y.1 q.1.1 q.1.2) := congrFun (congrArg Prod.fst hφ) q
                              have hv : Y'.1 q.1.1 q.1.2 = (‖Y.1 q.1.1 q.1.2‖ : ℂ) := by change ((diagPhase φQ).1 * Y.1 * (diagPhase φU).1ᴴ) q.1.1 q.1.2 = _; rw [diagPhase_act_entry, hq]; exact exp_neg_arg_mul_eq_norm _
                              simp [L, hv])
          (funext fun q => by have hq : φQ q.1.1 - φD q.1.2 = -Complex.arg (Y.2 q.1.1 q.1.2) := congrFun (congrArg Prod.snd hφ) q
                              have hv : Y'.2 q.1.1 q.1.2 = (‖Y.2 q.1.1 q.1.2‖ : ℂ) := by change ((diagPhase φQ).1 * Y.2 * (diagPhase φD).1ᴴ) q.1.1 q.1.2 = _; rw [diagPhase_act_entry, hq]; exact exp_neg_arg_mul_eq_norm _
                              simp [L, hv]))
    have hgv : g (eK.symm ⟨Y', hKer⟩) = Y' := congrArg Subtype.val (eK.apply_symm_apply ⟨Y', hKer⟩)
    exact mem_iUnion.2 ⟨(), eK.symm ⟨Y', hKer⟩, by show g _ ∈ Ω; rw [hgv]; exact hΩInv _ Y (hDΩ hYD), by show Φ (g _) = Φ Y; rw [hgv]; exact hInv _ Y⟩
  exact ⟨hPar, by unfold predictionsOn; omega, fun hlt => volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; omega)⟩

def HermitianFritzsch6Zero : Set (YukPair 3) := {Y | Y.1ᴴ = Y.1 ∧ Y.2ᴴ = Y.2 ∧ Y.1 0 0 = 0 ∧ Y.1 0 2 = 0 ∧ Y.1 1 1 = 0 ∧ Y.2 0 0 = 0 ∧ Y.2 0 2 = 0 ∧ Y.2 1 1 = 0}
private def fritzschChart : (Fin 8 → ℝ) →ₗ[ℝ] YukPair 3 where
  toFun v := (Matrix.of fun i j => match i.1, j.1 with | 0, 1 => (v 0 : ℂ) | 1, 0 => (v 0 : ℂ) | 1, 2 => (v 1 : ℂ) | 2, 1 => (v 1 : ℂ) | 2, 2 => (v 2 : ℂ) | _, _ => 0,
    Matrix.of fun i j => match i.1, j.1 with | 0, 1 => (v 3 : ℂ) + (v 4 : ℂ) * Complex.I | 1, 0 => (v 3 : ℂ) - (v 4 : ℂ) * Complex.I | 1, 2 => (v 5 : ℂ) + (v 6 : ℂ) * Complex.I | 2, 1 => (v 5 : ℂ) - (v 6 : ℂ) * Complex.I | 2, 2 => (v 7 : ℂ) | _, _ => 0)
  map_add' _ _ := Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp) (by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring)
  map_smul' _ _ := Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]) (by ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring)

theorem quark_texture_fin3_compilations {Φ : YukPair 3 → Obs 10} (hInv : IsQuarkFlavorInvariant Φ) {Ω : Set (YukPair 3)} (hΩInv : IsQuarkFlavorInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω) :
    ((quarkZeros (u1UpMask ![0, 1, 2] ![0, -1, -2] 0)).card = 6 ∧ (quarkZeros (u1DownMask ![0, 1, 2] ![0, -1, -2] 0)).card = 6 ∧
      ∀ D, D ⊆ AllowedQuarkYukawa 3 (u1UpMask ![0, 1, 2] ![0, -1, -2] 0) (u1DownMask ![0, 1, 2] ![0, -1, -2] 0) → D ⊆ Ω → paramsOn Φ D ≤ 6 ∧ 4 ≤ predictionsOn Φ D ∧ volume (Φ '' D) = 0) ∧
    (∀ D, D ⊆ HermitianFritzsch6Zero → D ⊆ Ω → paramsOn Φ D ≤ 8 ∧ 2 ≤ predictionsOn Φ D ∧ volume (Φ '' D) = 0) := by
  refine ⟨⟨by decide, by decide, fun D hD hDΩ => ?_⟩, fun D hD hDΩ => ?_⟩
  · let P : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
    have hFix : IsQuarkPhaseFixing (u1UpMask ![0, 1, 2] ![0, -1, -2] 0) (u1DownMask ![0, 1, 2] ![0, -1, -2] 0) P P :=
      ⟨by decide, by decide, fun ⟨u, d⟩ => ⟨(0, fun i => -u ⟨(i, i), by fin_cases i <;> decide⟩, fun i => -d ⟨(i, i), by fin_cases i <;> decide⟩),
        Prod.ext (funext fun ⟨e, he⟩ => by rcases (by simpa [P] using he : e = (0, 0) ∨ e = (1, 1) ∨ e = (2, 2)) with rfl | rfl | rfl <;> simp [quarkPhaseIncidence])
          (funext fun ⟨e, he⟩ => by rcases (by simpa [P] using he : e = (0, 0) ∨ e = (1, 1) ∨ e = (2, 2)) with rfl | rfl | rfl <;> simp [quarkPhaseIncidence])⟩⟩
    have hB := u1_quark_texture_paramsOn_le hFix hInv hΩInv hDiff hD hDΩ
    have ha1 : (quarkAllowed (u1UpMask ![0, 1, 2] ![0, -1, -2] 0)).card = 3 := by decide
    have ha2 : (quarkAllowed (u1DownMask ![0, 1, 2] ![0, -1, -2] 0)).card = 3 := by decide
    have hp : P.card = 3 := by decide
    rw [ha1, ha2, hp] at hB; exact ⟨hB.1, hB.2.1, hB.2.2 (by norm_num)⟩
  · let g := LinearMap.toContinuousLinearMap fritzschChart
    have hPar : paramsOn Φ D ≤ 8 := by
      refine paramDim_le_of_sweptBy ⟨Unit, inferInstance, fun _ => g ⁻¹' Ω, fun _ => Φ ∘ g, fun _ => hDiff.comp g.differentiableOn (mapsTo_preimage g Ω), ?_⟩
      rintro _ ⟨Y, hYD, rfl⟩; rcases hD hYD with ⟨hHu, hHd, hu00, hu02, hu11, hd00, hd02, hd11⟩
      let φ : Fin 3 → ℝ := ![-Complex.arg (Y.1 1 2) - Complex.arg (Y.1 0 1), -Complex.arg (Y.1 1 2), 0]; let Y' := quarkRephase φ φ φ Y
      have hH' : ∀ {M : Matrix (Fin 3) (Fin 3) ℂ}, Mᴴ = M → ((diagPhase φ).1 * M * (diagPhase φ).1ᴴ)ᴴ = (diagPhase φ).1 * M * (diagPhase φ).1ᴴ := fun {M} hM => by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM, Matrix.mul_assoc]
      have hHu' := hH' hHu; have hHd' := hH' hHd
      have hDiagR : ∀ {M : Matrix (Fin 3) (Fin 3) ℂ}, Mᴴ = M → ((M 2 2).re : ℂ) = M 2 2 := fun {M} hM => by
        have him : (M 2 2).im = 0 := by have := congrArg Complex.im (congrFun (congrFun hM 2) 2); simp at this; linarith
        apply Complex.ext <;> simp [him]
      have hu01 : ((diagPhase φ).1 * Y.1 * (diagPhase φ).1ᴴ) 0 1 = (‖Y.1 0 1‖ : ℂ) := by rw [diagPhase_act_entry, show φ 0 - φ 1 = -Complex.arg (Y.1 0 1) by simp [φ]; ring]; exact exp_neg_arg_mul_eq_norm _
      have hu12 : ((diagPhase φ).1 * Y.1 * (diagPhase φ).1ᴴ) 1 2 = (‖Y.1 1 2‖ : ℂ) := by rw [diagPhase_act_entry, show φ 1 - φ 2 = -Complex.arg (Y.1 1 2) by simp [φ]]; exact exp_neg_arg_mul_eq_norm _
      let v : Fin 8 → ℝ := ![‖Y.1 0 1‖, ‖Y.1 1 2‖, (Y'.1 2 2).re, (Y'.2 0 1).re, (Y'.2 0 1).im, (Y'.2 1 2).re, (Y'.2 1 2).im, (Y'.2 2 2).re]
      have hSym : ∀ {M : Matrix (Fin 3) (Fin 3) ℂ}, Mᴴ = M → ∀ i j, M j i = star (M i j) := fun {M} hM i j => (congrFun (congrFun hM j) i).symm
      have hCs : ∀ z : ℂ, (z.re : ℂ) - (z.im : ℂ) * Complex.I = star z := fun z => by apply Complex.ext <;> simp
      have hZ : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3), M i j = 0 → ((diagPhase φ).1 * M * (diagPhase φ).1ᴴ) i j = 0 := fun M i j h => by rw [diagPhase_act_entry, h, mul_zero]
      have hgv : g v = Y' := Prod.ext
        (by ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> change (fritzschChart v).1 _ _ = ((diagPhase φ).1 * Y.1 * (diagPhase φ).1ᴴ) _ _ <;> dsimp only [fritzschChart, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, v] <;>
          first | exact (hZ Y.1 0 0 hu00).symm | exact hu01.symm | exact (hZ Y.1 0 2 hu02).symm | exact (hZ Y.1 1 1 hu11).symm | exact hu12.symm | exact hDiagR hHu' |
            (rw [hSym hHu' 0 1, hu01]; simp) | (rw [hSym hHu' 0 2, hZ Y.1 0 2 hu02]; simp) | (rw [hSym hHu' 1 2, hu12]; simp))
        (by ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> change (fritzschChart v).2 _ _ = ((diagPhase φ).1 * Y.2 * (diagPhase φ).1ᴴ) _ _ <;> dsimp only [fritzschChart, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, v] <;>
          first | exact (hZ Y.2 0 0 hd00).symm | exact (hZ Y.2 0 2 hd02).symm | exact (hZ Y.2 1 1 hd11).symm | exact Complex.re_add_im _ | exact hDiagR hHd' |
            (rw [hSym hHd' 0 1]; exact hCs _) | (rw [hSym hHd' 0 2, hZ Y.2 0 2 hd02]; simp) | (rw [hSym hHd' 1 2]; exact hCs _))
      exact mem_iUnion.2 ⟨(), v, by show g v ∈ Ω; rw [hgv]; exact hΩInv _ Y (hDΩ hYD), by show Φ (g v) = Φ Y; rw [hgv]; exact hInv _ Y⟩
    exact ⟨hPar, by unfold predictionsOn; omega, volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; omega)⟩

/-! ## 4. Arbitrary-`N_g` Minimal `SU(5)` and Minimal `SO(10)` Unified Yukawa Compilers -/

def conjUnitary {N_g : ℕ} (U : Matrix.unitaryGroup (Fin N_g) ℂ) : Matrix.unitaryGroup (Fin N_g) ℂ :=
  ⟨U.1.map star, by rw [Matrix.mem_unitaryGroup_iff]; ext i j; simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply, map_sum, star_mul'] using congrArg star (congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) i) j)⟩
theorem su5_transpose_same_singular_decomp {N_g : ℕ} (U_L U_R : Matrix.unitaryGroup (Fin N_g) ℂ) (r : Fin N_g → ℝ) :
    (U_L.1 * Matrix.diagonal (fun i => (r i : ℂ)) * U_R.1ᴴ)ᵀ = (conjUnitary U_R).1 * Matrix.diagonal (fun i => (r i : ℂ)) * (conjUnitary U_L).1ᴴ := by
  have hM : ∀ (A B : Matrix (Fin N_g) (Fin N_g) ℂ) (i j : Fin N_g), (A * Matrix.diagonal (fun k => (r k : ℂ)) * B) i j = ∑ k, A i k * (r k : ℂ) * B k j := fun A B i j => by rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal]
  ext i j; rw [Matrix.transpose_apply, hM, hM]; refine Finset.sum_congr rfl fun k _ => by simp only [Matrix.conjTranspose_apply, conjUnitary, Matrix.map_apply, Complex.star_def, starRingEnd_self_apply]; ring
abbrev SU5YukTriple (N_g : ℕ) := Matrix (Fin N_g) (Fin N_g) ℂ × Matrix (Fin N_g) (Fin N_g) ℂ × Matrix (Fin N_g) (Fin N_g) ℂ
def MinimalSU5Domain (N_g : ℕ) : Set (SU5YukTriple N_g) :=
  {T | T.2.2 = T.2.1ᵀ ∧ ∃ (UuL UuR UdL UdR : Matrix.unitaryGroup (Fin N_g) ℂ) (r_u r_d : Fin N_g → ℝ), T.1 = UuL.1 * Matrix.diagonal (fun i => (r_u i : ℂ)) * UuR.1ᴴ ∧ T.2.1 = UdL.1 * Matrix.diagonal (fun i => (r_d i : ℂ)) * UdR.1ᴴ}
def IsMassBiUnitaryInvariant {N_g m : ℕ} (Φ : SU5YukTriple N_g → Obs m) : Prop :=
  ∀ (UuL UuR UdL UdR UeL UeR : Matrix.unitaryGroup (Fin N_g) ℂ) (T : SU5YukTriple N_g), Φ (UuL.1 * T.1 * UuR.1ᴴ, UdL.1 * T.2.1 * UdR.1ᴴ, UeL.1 * T.2.2 * UeR.1ᴴ) = Φ T

/-- **Arbitrary-`N_g` Minimal `SU(5)` Compiler (`minimal_su5_yukawa_compiler`).** -/
theorem minimal_su5_yukawa_compiler {N_g : ℕ} (hN : 1 ≤ N_g) {Φ : SU5YukTriple N_g → Obs (3 * N_g)} (hInv : IsMassBiUnitaryInvariant Φ) (hDiff : Differentiable ℝ Φ) {D : Set (SU5YukTriple N_g)} (hD : D ⊆ MinimalSU5Domain N_g) :
    paramsOn Φ D ≤ 2 * N_g ∧ N_g ≤ predictionsOn Φ D ∧ volume (Φ '' D) = 0 := by
  let gLin : (Fin (2 * N_g) → ℝ) →ₗ[ℝ] SU5YukTriple N_g :=
    { toFun := fun p => (Matrix.diagonal fun i => (p ⟨i.1, by omega⟩ : ℂ), Matrix.diagonal fun i => (p ⟨N_g + i.1, by omega⟩ : ℂ), Matrix.diagonal fun i => (p ⟨N_g + i.1, by omega⟩ : ℂ))
      map_add' := fun _ _ => Prod.ext (by ext i j; by_cases h : i = j <;> simp [h]) (Prod.ext (by ext i j; by_cases h : i = j <;> simp [h]) (by ext i j; by_cases h : i = j <;> simp [h]))
      map_smul' := fun _ _ => Prod.ext (by ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]) (Prod.ext (by ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]) (by ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul])) }
  let g := LinearMap.toContinuousLinearMap gLin
  have hPar : paramsOn Φ D ≤ 2 * N_g := by
    refine paramDim_le_of_sweptBy ⟨Unit, inferInstance, fun _ => univ, fun _ => Φ ∘ g, fun _ => (hDiff.comp g.differentiable).differentiableOn, ?_⟩
    rintro _ ⟨T, hTD, rfl⟩; rcases hD hTD with ⟨hYe, UuL, UuR, UdL, UdR, ru, rd, hYu, hYd⟩
    let p : Fin (2 * N_g) → ℝ := fun k => if hk : k.1 < N_g then ru ⟨k.1, hk⟩ else rd ⟨k.1 - N_g, by omega⟩
    have hp1 : (g p).1 = Matrix.diagonal fun i => (ru i : ℂ) := by ext i j; by_cases h : i = j <;> simp [g, gLin, p, h]
    have hp2 : (g p).2.1 = Matrix.diagonal fun i => (rd i : ℂ) := by ext i j; by_cases h : i = j <;> simp [g, gLin, p, h]
    have hT : (UuL.1 * (g p).1 * UuR.1ᴴ, UdL.1 * (g p).2.1 * UdR.1ᴴ, (conjUnitary UdR).1 * (g p).2.2 * (conjUnitary UdL).1ᴴ) = T :=
      Prod.ext (hp1 ▸ hYu.symm) (Prod.ext (hp2 ▸ hYd.symm) (by rw [show (g p).2.2 = Matrix.diagonal fun i => (rd i : ℂ) from hp2, ← su5_transpose_same_singular_decomp, ← hYd, ← hYe]))
    exact mem_iUnion.2 ⟨(), p, mem_univ _, by simp only [Function.comp_apply, ← hInv UuL UuR UdL UdR (conjUnitary UdR) (conjUnitary UdL) (g p), hT]⟩
  exact ⟨hPar, by unfold predictionsOn; omega, volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; omega)⟩

def MinimalSO10Domain (N_g : ℕ) : Set (YukPair N_g) :=
  {Y | ∃ (c_u c_d : ℂ) (U_L U_R : Matrix.unitaryGroup (Fin N_g) ℂ) (r_0 : Fin N_g → ℝ), Y.1 = c_u • (U_L.1 * Matrix.diagonal (fun i => (r_0 i : ℂ)) * U_R.1ᴴ) ∧ Y.2 = c_d • (U_L.1 * Matrix.diagonal (fun i => (r_0 i : ℂ)) * U_R.1ᴴ)}
theorem so10_simultaneous_diag {N_g : ℕ} {Y : YukPair N_g} (hY : Y ∈ MinimalSO10Domain N_g) :
    ∃ (g : _) (a b : ℝ) (r_0 : Fin N_g → ℝ), quarkFlavorAct g Y = (Matrix.diagonal fun i => ((a * r_0 i : ℝ) : ℂ), (1 : Matrix (Fin N_g) (Fin N_g) ℂ) * Matrix.diagonal fun i => ((b * r_0 i : ℝ) : ℂ)) := by
  rcases hY with ⟨cu, cd, UL, UR, r0, hYu, hYd⟩; let g := (star UL, baryonPhase (Complex.arg cu) * star UR, baryonPhase (Complex.arg cd) * star UR)
  have hSec : ∀ c : ℂ, (star UL).1 * (c • (UL.1 * Matrix.diagonal (fun i => (r0 i : ℂ)) * UR.1ᴴ)) * (baryonPhase (Complex.arg c) * star UR).1ᴴ = Matrix.diagonal fun i => ((‖c‖ * r0 i : ℝ) : ℂ) := fun c => by
    have h1 : (star UL).1 * (c • (UL.1 * Matrix.diagonal (fun i => (r0 i : ℂ)) * UR.1ᴴ)) * (baryonPhase (Complex.arg c) * star UR).1ᴴ = c • (Matrix.diagonal (fun i => (r0 i : ℂ)) * (baryonPhase (Complex.arg c)).1ᴴ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1; simpa using unitary_act_cancel (Matrix.diagonal fun i => (r0 i : ℂ)) 1 (baryonPhase (Complex.arg c)) UL UR
    have hD : (Matrix.diagonal fun k => (r0 k : ℂ)) * (baryonPhase (Complex.arg c)).1ᴴ = Matrix.diagonal fun k => (r0 k : ℂ) * star (Complex.exp (Complex.I * (Complex.arg c : ℂ))) := by
      change (Matrix.diagonal fun k => (r0 k : ℂ)) * (Matrix.diagonal fun k => Complex.exp (Complex.I * (Complex.arg c : ℂ)))ᴴ = _; rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]; rfl
    rw [h1, hD]; ext i j; simp only [Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j <;> [ (subst hij; simp only [Matrix.diagonal_apply_eq, exp_I_mul_conj, Complex.ofReal_mul]; rw [mul_left_comm, mul_comm c, exp_neg_arg_mul_eq_norm, mul_comm]); simp [hij] ]
  exact ⟨g, ‖cu‖, ‖cd‖, r0, Prod.ext (by show (star UL).1 * Y.1 * _ = _; rw [hYu]; exact hSec cu) (by show (star UL).1 * Y.2 * _ = _; rw [hYd, Matrix.one_mul]; exact hSec cd)⟩

/-- **Arbitrary-`N_g` Minimal `SO(10)` Single-`10_H` Compiler (`minimal_so10_yukawa_compiler`).** -/
theorem minimal_so10_yukawa_compiler {N_g : ℕ} {Φ : YukPair N_g → Obs (N_g ^ 2 + 1)} (hInv : IsQuarkFlavorInvariant Φ)
    {Ω : Set (YukPair N_g)} (hΩInv : IsQuarkFlavorInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω) {D : Set (YukPair N_g)} (hD : D ⊆ MinimalSO10Domain N_g) (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ N_g + 1 ∧ N_g ^ 2 - N_g ≤ predictionsOn Φ D ∧ (2 ≤ N_g → volume (Φ '' D) = 0) := by
  let chart (b : Bool) (p : Fin (N_g + 1) → ℝ) : YukPair N_g := if b then (Matrix.diagonal fun i => ((p ⟨N_g, by omega⟩ * p ⟨i.1, by omega⟩ : ℝ) : ℂ), Matrix.diagonal fun i => (p ⟨i.1, by omega⟩ : ℂ)) else (Matrix.diagonal fun i => (p ⟨i.1, by omega⟩ : ℂ), 0)
  have hChartDiff : ∀ b : Bool, Differentiable ℝ (chart b) := fun b => by
    have hp : ∀ k : Fin (N_g + 1), Differentiable ℝ (fun p : Fin (N_g + 1) → ℝ => (p k : ℂ)) := fun k => Complex.ofRealCLM.differentiable.fun_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N_g + 1) => ℝ) k).differentiable
    cases b
    · exact Differentiable.prodMk (differentiable_pi.mpr fun i => differentiable_pi.mpr fun j => by by_cases h : i = j <;> [ (subst h; simpa using hp _); simp [h, differentiable_const] ]) (differentiable_const _)
    · exact Differentiable.prodMk (differentiable_pi.mpr fun i => differentiable_pi.mpr fun j => by by_cases h : i = j <;> [ (subst h; simp only [↓reduceIte, Matrix.diagonal_apply, Complex.ofReal_mul]; exact (hp _).fun_mul (hp _)); simp [h, differentiable_const] ])
        (differentiable_pi.mpr fun i => differentiable_pi.mpr fun j => by by_cases h : i = j <;> [ (subst h; simpa using hp _); simp [h, differentiable_const] ])
  have hPar : paramsOn Φ D ≤ N_g + 1 := by
    refine paramDim_le_of_sweptBy ⟨Bool, inferInstance, fun b => chart b ⁻¹' Ω, fun b => Φ ∘ chart b, fun b => hDiff.comp (hChartDiff b).differentiableOn (mapsTo_preimage _ _), ?_⟩
    rintro _ ⟨Y, hYD, rfl⟩; obtain ⟨g, a, b, r0, hg⟩ := so10_simultaneous_diag (hD hYD); rw [Matrix.one_mul] at hg
    by_cases hb : b = 0
    · let p : Fin (N_g + 1) → ℝ := fun k => if hk : k.1 < N_g then a * r0 ⟨k.1, hk⟩ else 0
      have hcp : chart false p = quarkFlavorAct g Y := by rw [hg, hb]; exact Prod.ext (by ext i j; by_cases h : i = j <;> simp [chart, p, h]) (by ext i j; by_cases h : i = j <;> simp [chart, h])
      exact mem_iUnion.2 ⟨false, p, by show chart false p ∈ Ω; rw [hcp]; exact hΩInv g Y (hDΩ hYD), by simp only [Function.comp_apply, hcp, hInv g Y]⟩
    · let p : Fin (N_g + 1) → ℝ := fun k => if hk : k.1 < N_g then b * r0 ⟨k.1, hk⟩ else a / b
      have hcp : chart true p = quarkFlavorAct g Y := by
        rw [hg]; refine Prod.ext (by ext i j; by_cases h : i = j <;> [ (subst h; simp only [chart, ↓reduceIte, Matrix.diagonal_apply, p, lt_irrefl, i.isLt, ↓reduceDIte]; congr 1; rw [← mul_assoc, div_mul_cancel₀ _ hb]); simp [chart, h] ]) (by ext i j; by_cases h : i = j <;> simp [chart, p, h])
      exact mem_iUnion.2 ⟨true, p, by show chart true p ∈ Ω; rw [hcp]; exact hΩInv g Y (hDΩ hYD), by simp only [Function.comp_apply, hcp, hInv g Y]⟩
  exact ⟨hPar, by unfold predictionsOn; omega, fun h2 => volume_image_eq_zero_of_predictionsOn_pos (by have : N_g < N_g ^ 2 := (by nlinarith); unfold predictionsOn; omega)⟩

/-! ## 5. Non-Vacuous `U(3)^3`-Invariant Witness & Master Summary Theorem -/

def quarkInvObs10 (Y : YukPair 3) : Obs 10 :=
  let Hu := Y.1 * Y.1ᴴ; let Hd := Y.2 * Y.2ᴴ
  ![(Matrix.trace Hu).re, (Matrix.trace (Hu * Hu)).re, (Matrix.trace (Hu * Hu * Hu)).re, (Matrix.trace Hd).re, (Matrix.trace (Hd * Hd)).re,
    (Matrix.trace (Hd * Hd * Hd)).re, (Matrix.trace (Hu * Hd)).re, (Matrix.trace (Hu * Hu * Hd)).re, (Matrix.trace (Hu * Hd * Hd)).re, (Matrix.trace (Hu * Hu * Hd * Hd)).re]
theorem quarkInvObs10_invariant : IsQuarkFlavorInvariant quarkInvObs10 := by
  intro ⟨UQ, Uu, Ud⟩ ⟨Yu, Yd⟩
  have hH : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) (R : Matrix.unitaryGroup (Fin 3) ℂ), (UQ.1 * M * R.1ᴴ) * (UQ.1 * M * R.1ᴴ)ᴴ = UQ.1 * (M * Mᴴ) * UQ.1ᴴ := fun M R => by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]; rw [← Matrix.mul_assoc R.1ᴴ R.1, show R.1ᴴ * R.1 = 1 from Matrix.mem_unitaryGroup_iff'.mp R.2, Matrix.one_mul]
  have hUQ : UQ.1ᴴ * UQ.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp UQ.2
  have hConj : ∀ A B : Matrix (Fin 3) (Fin 3) ℂ, (UQ.1 * A * UQ.1ᴴ) * (UQ.1 * B * UQ.1ᴴ) = UQ.1 * (A * B) * UQ.1ᴴ := fun A B => by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc UQ.1ᴴ UQ.1, hUQ, Matrix.one_mul]
  have hTr : ∀ A : Matrix (Fin 3) (Fin 3) ℂ, Matrix.trace (UQ.1 * A * UQ.1ᴴ) = Matrix.trace A := fun A => by rw [Matrix.trace_mul_cycle, hUQ, Matrix.one_mul]
  funext k; fin_cases k <;> simp only [quarkInvObs10, quarkFlavorAct, hH, hConj, hTr]
theorem quarkInvObs10_differentiable : Differentiable ℝ quarkInvObs10 := by
  have hTr : ∀ {f : YukPair 3 → Matrix (Fin 3) (Fin 3) ℂ}, Differentiable ℝ f → Differentiable ℝ (fun Y => (Matrix.trace (f Y)).re) := fun {f} hf => by
    show Differentiable ℝ fun Y => Complex.reCLM (∑ i : Fin 3, matEntryCLM 3 i i (f Y)); exact Complex.reCLM.differentiable.fun_comp (Differentiable.fun_sum fun i _ => (matEntryCLM 3 i i).differentiable.fun_comp hf)
  have h1 : Differentiable ℝ (fun Y : YukPair 3 => Y.1) := (ContinuousLinearMap.fst ℝ (Matrix (Fin 3) (Fin 3) ℂ) (Matrix (Fin 3) (Fin 3) ℂ)).differentiable
  have h2 : Differentiable ℝ (fun Y : YukPair 3 => Y.2) := (ContinuousLinearMap.snd ℝ (Matrix (Fin 3) (Fin 3) ℂ) (Matrix (Fin 3) (Fin 3) ℂ)).differentiable
  have hHu := diff_mat_mul h1 (diff_mat_conjT h1); have hHd := diff_mat_mul h2 (diff_mat_conjT h2)
  refine differentiable_pi.mpr fun k => ?_; fin_cases k <;> simp only [quarkInvObs10] <;>
    exact hTr (by first | exact hHu | exact hHd | exact diff_mat_mul hHu hHu | exact diff_mat_mul hHd hHd | exact diff_mat_mul (diff_mat_mul hHu hHu) hHu |
      exact diff_mat_mul (diff_mat_mul hHd hHd) hHd | exact diff_mat_mul hHu hHd | exact diff_mat_mul (diff_mat_mul hHu hHu) hHd |
      exact diff_mat_mul (diff_mat_mul hHu hHd) hHd | exact diff_mat_mul (diff_mat_mul (diff_mat_mul hHu hHu) hHd) hHd)

/-- **Master Arbitrary-`N_g` Quark Yukawa Compiler Theorem (`quark_yukawa_arbitrary_gen_compiler_master`).** -/
theorem quark_yukawa_arbitrary_gen_compiler_master :
    (∀ N_g, 1 ≤ N_g → kmMasses N_g + kmAngles N_g + kmCPPhases N_g = N_g ^ 2 + 1 ∧ Module.finrank ℝ (LinearMap.range (ckmPhaseMap N_g)) = 2 * N_g - 1) ∧
    (∀ N_g, 0 < kmCPPhases N_g ↔ 3 ≤ N_g) ∧ (∀ (N_g : ℕ) (θ : ℝ) (Y : YukPair N_g), quarkFlavorAct (baryonPhase θ, baryonPhase θ, baryonPhase θ) Y = Y) ∧
    (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, ∃ α β θ, (rephaseUnitary α β U).1 = rot2 θ) ∧
    (IsQuarkFlavorInvariant quarkInvObs10 ∧ Differentiable ℝ quarkInvObs10 ∧ paramsOn quarkInvObs10 (RegularBiUnitaryChart 3 (by decide)) ≤ 10 ∧
      paramsOn quarkInvObs10 (AllowedQuarkYukawa 3 (u1UpMask ![0, 1, 2] ![0, -1, -2] 0) (u1DownMask ![0, 1, 2] ![0, -1, -2] 0)) ≤ 6 ∧
      4 ≤ predictionsOn quarkInvObs10 (AllowedQuarkYukawa 3 (u1UpMask ![0, 1, 2] ![0, -1, -2] 0) (u1DownMask ![0, 1, 2] ![0, -1, -2] 0)) ∧
      volume (quarkInvObs10 '' AllowedQuarkYukawa 3 (u1UpMask ![0, 1, 2] ![0, -1, -2] 0) (u1DownMask ![0, 1, 2] ![0, -1, -2] 0)) = 0 ∧
      paramsOn quarkInvObs10 HermitianFritzsch6Zero ≤ 8 ∧ 2 ≤ predictionsOn quarkInvObs10 HermitianFritzsch6Zero ∧ volume (quarkInvObs10 '' HermitianFritzsch6Zero) = 0 ∧
      paramsOn quarkInvObs10 (MinimalSO10Domain 3) ≤ 4 ∧ 6 ≤ predictionsOn quarkInvObs10 (MinimalSO10Domain 3) ∧ volume (quarkInvObs10 '' MinimalSO10Domain 3) = 0) ∧
    (∀ (N_g : ℕ), 1 ≤ N_g → ∀ (Φ : SU5YukTriple N_g → Obs (3 * N_g)), IsMassBiUnitaryInvariant Φ → Differentiable ℝ Φ → paramsOn Φ (MinimalSU5Domain N_g) ≤ 2 * N_g ∧ N_g ≤ predictionsOn Φ (MinimalSU5Domain N_g) ∧ volume (Φ '' MinimalSU5Domain N_g) = 0) ∧
    (∀ (N_g : ℕ), 2 ≤ N_g → ∀ (Φ : YukPair N_g → Obs (N_g ^ 2 + 1)), IsQuarkFlavorInvariant Φ → Differentiable ℝ Φ → paramsOn Φ (MinimalSO10Domain N_g) ≤ N_g + 1 ∧ N_g ^ 2 - N_g ≤ predictionsOn Φ (MinimalSO10Domain N_g) ∧ volume (Φ '' MinimalSO10Domain N_g) = 0) := by
  have hInv := quarkInvObs10_invariant; have hDiff := quarkInvObs10_differentiable; have hΩ : IsQuarkFlavorInvariantSet (univ : Set (YukPair 3)) := fun _ _ _ => mem_univ _
  have hTex := quark_texture_fin3_compilations hInv hΩ hDiff.differentiableOn; have hSO10 := minimal_so10_yukawa_compiler (N_g := 3) hInv hΩ hDiff.differentiableOn Subset.rfl (subset_univ _)
  exact ⟨fun N_g hN => ⟨km_count_identity N_g hN, ckmPhaseMap_finrank N_g hN⟩, km_cp_phase_pos_iff, fun _ => baryon_stabilizer_trivial, two_gen_ckm_real_orthogonal,
    ⟨hInv, hDiff, quark_yukawa_paramsOn_le (N_g := 3) (by decide) hInv hΩ hDiff.differentiableOn Subset.rfl (subset_univ _),
      (hTex.1.2.2 _ Subset.rfl (subset_univ _)).1, (hTex.1.2.2 _ Subset.rfl (subset_univ _)).2.1, (hTex.1.2.2 _ Subset.rfl (subset_univ _)).2.2,
      (hTex.2 _ Subset.rfl (subset_univ _)).1, (hTex.2 _ Subset.rfl (subset_univ _)).2.1, (hTex.2 _ Subset.rfl (subset_univ _)).2.2, hSO10.1, hSO10.2.1, hSO10.2.2 (by decide)⟩,
    fun N_g hN Φ hI hD => minimal_su5_yukawa_compiler hN hI hD Subset.rfl,
    fun N_g h2 Φ hI hD => by have h := minimal_so10_yukawa_compiler hI (fun _ _ _ => mem_univ _) hD.differentiableOn Subset.rfl (subset_univ _); exact ⟨h.1, h.2.1, h.2.2 h2⟩⟩

end
end EverythingIsALie.Foundations.Translators