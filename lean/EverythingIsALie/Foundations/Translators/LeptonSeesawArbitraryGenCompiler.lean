/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import EverythingIsALie.Foundations.Translators.QuarkYukawaArbitraryGenCompiler
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Arbitrary-`(N_g, N_R)` Type-I Seesaw & Lepton Parameter Compiler

Compiles arbitrary-generation `(N_g, N_R)` Type-I seesaw flavor symmetries and low-energy light
neutrino mass spectra into output-side `paramsOn`, `predictionsOn`, and `volume = 0` bounds on
`Parameter.lean` and `ParameterBridge.lean`:
1. Exact UV Type-I seesaw quotient dimension on `(Y_e, Y_ν, M_R)` under `U(N_g)_L × U(N_g)_e × U(N_R)_ν`:
   raw real dimension `2 N_g^2 + 2 N_g N_R + N_R (N_R + 1)`, flavor Lie algebra dimension
   `2 N_g^2 + N_R^2`, trivial generic stabilizer (`0`, broken `U(1)_L`), UV physical count
   `N_R + 2 N_g N_R`, smooth quotient bound `paramsOn ≤ N_R + 2 N_g N_R`, and contrast with
   arbitrary-`N_g` Dirac neutrinos (unbroken `U(1)_L` stabilizer `1`, count `N_g^2 + 1`).
2. Exact seesaw mass matrix `m_ν = -v² Y_ν M_R⁻¹ Y_νᵀ`: complex symmetry, flavor covariance,
   rank ceiling `≤ min N_g N_R`, massless-neutrino kernel floor `finrank ker ≥ N_g - N_R`,
   vanishing determinant for `N_R < N_g`, and vanishing of the `N_g - N_R` lightest Takagi masses.
3. Output-side `Foundations/Parameter.lean` predictivity dichotomy on the `N_g`-observable light
   neutrino mass spectrum (`paramsOn = min N_g N_R`, `predictionsOn = N_g - N_R`,
   `volume = 0 ↔ N_R < N_g`), explicit surjectivity onto `Ioo 0 1 ^ N_g` when `N_R ≥ N_g`,
   and exact IR-to-UV weak-basis parameter excess `N_R^2` (`N_R ≤ N_g`) and
   `N_g (2 N_R - N_g - 1) + N_R` (`N_g ≤ N_R`).
-/

open MeasureTheory Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.Parameters
noncomputable section

/-! ## 0. Real-Dimension & Unitary Matrix Primitives -/

private lemma finrank_R_C : Module.finrank ℝ ℂ = 2 := by
  rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq]; simp [Module.finrank_prod]
private lemma finrank_R_mat (m n : ℕ) : Module.finrank ℝ (Matrix (Fin m) (Fin n) ℂ) = 2 * m * n := by
  change Module.finrank ℝ (Fin m → Fin n → ℂ) = _
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, finrank_R_C]; ring
private lemma two_mul_card_strictLT_nat (n : ℕ) : 2 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card + n = n * n := by
  set hi := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2; set lo := Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1
  set dg := Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2
  have hlo : lo.card = hi.card := Finset.card_bij (fun p _ => p.swap) (fun _ hp => by simpa [lo, hi] using hp) (fun _ _ _ _ h => Prod.swap_injective h) (fun p hp => ⟨p.swap, by simpa [lo, hi] using hp, Prod.swap_swap p⟩)
  have hdg : dg.card = n := (Finset.card_bij (fun (a : Fin n) _ => (a, a)) (fun _ _ => by simp) (fun _ _ _ _ h => (Prod.mk.inj h).1) (fun p hp => ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hp).2⟩)).symm.trans (by simp)
  have hun : (hi ∪ lo) ∪ dg = Finset.univ := by ext ⟨a, b⟩; simp only [hi, lo, dg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; rcases lt_trichotomy a b with h | h | h <;> [exact Or.inl (Or.inl h); exact Or.inr h; exact Or.inl (Or.inr h)]
  have hd1 : Disjoint hi lo := Finset.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hd2 : Disjoint (hi ∪ lo) dg := Finset.disjoint_left.mpr fun _ h1 h2 => by rcases Finset.mem_union.mp h1 with h1 | h1 <;> exact lt_irrefl _ ((Finset.mem_filter.mp h2).2 ▸ (Finset.mem_filter.mp h1).2)
  have htot := congrArg Finset.card hun; rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hlo, hdg, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot; omega

/-- Real subspace of complex symmetric `n × n` matrices (`Mᵀ = M`). -/
def SymComplexMat (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {M | Mᵀ = M}; add_mem' ha hb := by show (_ + _)ᵀ = _; rw [Matrix.transpose_add, ha, hb]
  zero_mem' := by show (0 : Matrix (Fin n) (Fin n) ℂ)ᵀ = 0; simp
  smul_mem' c _ ha := by show (c • _)ᵀ = _; rw [Matrix.transpose_smul, ha]
/-- Real Lie algebra `u(n)` of skew-Hermitian `n × n` matrices (`Aᴴ = -A`). -/
def SkewHermitian (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | Aᴴ = -A}; add_mem' ha hb := by show (_ + _)ᴴ = _; rw [Matrix.conjTranspose_add, ha, hb, neg_add]
  zero_mem' := by show (0 : Matrix (Fin n) (Fin n) ℂ)ᴴ = -0; simp
  smul_mem' c x ha := by show (c • x)ᴴ = -(c • x); ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul, show star (x j i) = -x i j from congrFun (congrFun ha i) j]
theorem finrank_symComplexMat (n : ℕ) : Module.finrank ℝ (SymComplexMat n) = n * (n + 1) := by
  set hi := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
  let e : SymComplexMat n ≃ₗ[ℝ] ((Fin n → ℂ) × (hi → ℂ)) :=
    { toFun := fun M => (fun i => M.1 i i, fun q => M.1 q.1.1 q.1.2)
      invFun := fun p => ⟨Matrix.of fun i j => if h1 : i < j then p.2 ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
          else if h2 : j < i then p.2 ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩ else p.1 i,
        by ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]; rcases lt_trichotomy i j with h | rfl | h <;> [simp [h, lt_asymm h]; simp; simp [h, lt_asymm h]]⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun ⟨M, hM⟩ => by apply Subtype.ext; ext i j; simp only [Matrix.of_apply]; rcases lt_trichotomy i j with h | rfl | h <;> [simp [h]; simp; (simp [h, lt_asymm h]; exact congrFun (congrFun hM i) j)]
      right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => by simp) (funext fun q => by simp [(Finset.mem_filter.mp q.2).2]) }
  rw [e.finrank_eq, Module.finrank_prod]; simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe, smul_eq_mul, finrank_R_C]
  have hlt := two_mul_card_strictLT_nat n; nlinarith
theorem finrank_skewHermitian (n : ℕ) : Module.finrank ℝ (SkewHermitian n) = n ^ 2 := by
  set hi := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
  let e : SkewHermitian n ≃ₗ[ℝ] ((Fin n → ℝ) × (hi → ℂ)) :=
    { toFun := fun A => (fun i => (A.1 i i).im, fun q => A.1 q.1.1 q.1.2)
      invFun := fun p => ⟨Matrix.of fun i j => if h1 : i < j then p.2 ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
          else if h2 : j < i then -star (p.2 ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩) else (p.1 i : ℂ) * Complex.I,
        by ext i j; simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply]; rcases lt_trichotomy i j with h | rfl | h <;> [simp [h, lt_asymm h]; simp; simp [h, lt_asymm h]]⟩
      map_add' := fun _ _ => Prod.ext (funext fun _ => by simp) (funext fun _ => rfl)
      map_smul' := fun _ _ => Prod.ext (funext fun _ => by simp) (funext fun _ => rfl)
      left_inv := fun ⟨A, hA⟩ => by
        apply Subtype.ext; ext i j; simp only [Matrix.of_apply]
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h]
        · simp only [lt_irrefl, ↓reduceDIte]
          have hre : (A i i).re = 0 := by have := congrArg Complex.re (congrFun (congrFun hA i) i); simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_re, Complex.neg_re] at this; linarith
          apply Complex.ext <;> simp [hre]
        · simp only [lt_asymm h, ↓reduceDIte, h]; have hji : star (A j i) = -A i j := congrFun (congrFun hA i) j; rw [hji, neg_neg]
      right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => by simp) (funext fun q => by simp [(Finset.mem_filter.mp q.2).2]) }
  rw [e.finrank_eq, Module.finrank_prod]; simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe, smul_eq_mul, Module.finrank_self, finrank_R_C]
  have hlt := two_mul_card_strictLT_nat n; nlinarith

private lemma unitary_mul_conjT {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
private lemma conjT_mul_unitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
private lemma conjUnitary_transpose_eq_conjTranspose {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : (conjUnitary U).1ᵀ = U.1ᴴ := by ext i j; simp [conjUnitary, Matrix.conjTranspose_apply]
private lemma conjTranspose_transpose_eq_conjUnitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : (U.1ᴴ)ᵀ = (conjUnitary U).1 := by ext i j; simp [conjUnitary, Matrix.conjTranspose_apply]
private lemma conjUnitary_mul_transpose {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : (conjUnitary U).1 * U.1ᵀ = 1 := by
  have h : (U.1.map star) * U.1ᵀ = (U.1 * U.1ᴴ).map star := by ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, mul_comm]
  rw [unitary_mul_conjT] at h; simpa [conjUnitary, Matrix.map_one] using h
private lemma transpose_mul_conjUnitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : U.1ᵀ * (conjUnitary U).1 = 1 := by
  have h : U.1ᵀ * (U.1.map star) = (U.1ᴴ * U.1).map star := by ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, mul_comm]
  rw [conjT_mul_unitary] at h; simpa [conjUnitary, Matrix.map_one] using h
private lemma exp_neg_arg_mul_norm (z : ℂ) : Complex.exp (Complex.I * ((-z.arg : ℝ) : ℂ)) * z = (‖z‖ : ℂ) := by
  rw [show Complex.I * ((-z.arg : ℝ) : ℂ) = -(z.arg * Complex.I) by push_cast; ring]; nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I z]; rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
private lemma diagPhase_left_mul_entry {m n : ℕ} (α : Fin m → ℝ) (M : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) : ((diagPhase α).1 * M) i j = Complex.exp (Complex.I * (α i : ℂ)) * M i j := by
  change ((Matrix.diagonal fun k => Complex.exp (Complex.I * (α k : ℂ))) * M) i j = _; rw [Matrix.diagonal_mul]
private lemma diagPhase_conj_diag_eq {n : ℕ} (α r : Fin n → ℝ) : (diagPhase α).1 * Matrix.diagonal (fun i => (r i : ℂ)) * (diagPhase α).1ᴴ = Matrix.diagonal (fun i => (r i : ℂ)) := by
  change (Matrix.diagonal fun k => Complex.exp (Complex.I * (α k : ℂ))) * Matrix.diagonal (fun i => (r i : ℂ)) * (Matrix.diagonal fun k => Complex.exp (Complex.I * (α k : ℂ)))ᴴ = _
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j
  · subst h; simp only [Matrix.diagonal_apply_eq, Pi.star_apply]
    have hm : Complex.exp (Complex.I * (α i : ℂ)) * star (Complex.exp (Complex.I * (α i : ℂ))) = 1 := by
      change Complex.exp _ * (starRingEnd ℂ) (Complex.exp _) = 1; rw [← Complex.exp_conj, ← Complex.exp_add]; convert Complex.exp_zero using 2; simp [Complex.conj_ofReal]
    rw [mul_right_comm, hm, one_mul]
  · simp [h]

/-! ## 1. Arbitrary-`(N_g, N_R)` UV Type-I Seesaw Quotient vs. Dirac Neutrinos -/

abbrev SeesawSpace (N_g N_R : ℕ) := Matrix (Fin N_g) (Fin N_g) ℂ × Matrix (Fin N_g) (Fin N_R) ℂ × SymComplexMat N_R
abbrev SeesawFlavorGroup (N_g N_R : ℕ) := Matrix.unitaryGroup (Fin N_g) ℂ × Matrix.unitaryGroup (Fin N_g) ℂ × Matrix.unitaryGroup (Fin N_R) ℂ
abbrev SeesawFlavorLieAlg (N_g N_R : ℕ) := SkewHermitian N_g × SkewHermitian N_g × SkewHermitian N_R

def seesawFlavorAct {N_g N_R : ℕ} (g : SeesawFlavorGroup N_g N_R) (X : SeesawSpace N_g N_R) : SeesawSpace N_g N_R :=
  (g.1.1 * X.1 * g.2.1.1ᴴ, g.1.1 * X.2.1 * g.2.2.1ᴴ,
    ⟨(conjUnitary g.2.2).1 * X.2.2.1 * g.2.2.1ᴴ, by
      show ((conjUnitary g.2.2).1 * X.2.2.1 * g.2.2.1ᴴ)ᵀ = _
      rw [Matrix.transpose_mul, Matrix.transpose_mul, conjTranspose_transpose_eq_conjUnitary, conjUnitary_transpose_eq_conjTranspose, X.2.2.2, Matrix.mul_assoc]⟩)
/-- Total lepton-number phase `U(1)_L` leaves `Y_e, Y_ν` fixed but rotates `M_R` by `e^{-2 i θ}`. -/
theorem seesaw_lepton_number_action {N_g N_R : ℕ} (θ : ℝ) (X : SeesawSpace N_g N_R) :
    (seesawFlavorAct (baryonPhase θ, baryonPhase θ, baryonPhase θ) X).1 = X.1 ∧
    (seesawFlavorAct (baryonPhase θ, baryonPhase θ, baryonPhase θ) X).2.1 = X.2.1 ∧
    (seesawFlavorAct (baryonPhase θ, baryonPhase θ, baryonPhase θ) X).2.2.1 = Complex.exp (Complex.I * ((-2 * θ : ℝ) : ℂ)) • X.2.2.1 := by
  have hPhase : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ), (baryonPhase θ).1 * M * (baryonPhase θ).1ᴴ = M := fun M => by
    change (Matrix.diagonal fun _ => Complex.exp (Complex.I * (θ : ℂ))) * M * (Matrix.diagonal fun _ => Complex.exp (Complex.I * (θ : ℂ)))ᴴ = M
    rw [Matrix.diagonal_conjTranspose]; ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; rw [mul_right_comm, ← Complex.exp_add]; simp
  refine ⟨hPhase X.1, hPhase X.2.1, ?_⟩; change (conjUnitary (baryonPhase θ)).1 * X.2.2.1 * (baryonPhase θ).1ᴴ = _
  have hExp : (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-(Complex.I * (θ : ℂ))) := by rw [← Complex.exp_conj]; simp [Complex.conj_ofReal]
  have h1 : (conjUnitary (baryonPhase θ)).1 = Matrix.diagonal fun _ : Fin N_R => Complex.exp (-(Complex.I * (θ : ℂ))) := by
    ext i j; by_cases h : i = j <;> [ (subst h; simp [conjUnitary, baryonPhase, diagPhase, hExp]); simp [conjUnitary, baryonPhase, diagPhase, h] ]
  have h2 : (baryonPhase θ).1ᴴ = Matrix.diagonal fun _ : Fin N_R => Complex.exp (-(Complex.I * (θ : ℂ))) := by
    ext i j; by_cases h : i = j <;> [ (subst h; simp [baryonPhase, diagPhase, hExp]); simp [baryonPhase, diagPhase, h, Ne.symm h] ]
  rw [h1, h2]; ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; simp only [Matrix.smul_apply, smul_eq_mul]
  rw [mul_right_comm, ← Complex.exp_add]; congr 2; push_cast; ring
theorem finrank_seesawSpace (N_g N_R : ℕ) : Module.finrank ℝ (SeesawSpace N_g N_R) = 2 * N_g ^ 2 + 2 * N_g * N_R + N_R * (N_R + 1) := by
  rw [Module.finrank_prod, Module.finrank_prod, finrank_R_mat, finrank_R_mat, finrank_symComplexMat]; ring
theorem finrank_seesawFlavorLieAlg (N_g N_R : ℕ) : Module.finrank ℝ (SeesawFlavorLieAlg N_g N_R) = 2 * N_g ^ 2 + N_R ^ 2 := by
  rw [Module.finrank_prod, Module.finrank_prod, finrank_skewHermitian, finrank_skewHermitian]; ring
def seesawLieAct {N_g N_R : ℕ} (X : SeesawSpace N_g N_R) :
    SeesawFlavorLieAlg N_g N_R →ₗ[ℝ] (Matrix (Fin N_g) (Fin N_g) ℂ × Matrix (Fin N_g) (Fin N_R) ℂ × Matrix (Fin N_R) (Fin N_R) ℂ) where
  toFun A := (A.1.1 * X.1 - X.1 * A.2.1.1, A.1.1 * X.2.1 - X.2.1 * A.2.2.1, -(A.2.2.1ᵀ * X.2.2.1 + X.2.2.1 * A.2.2.1))
  map_add' _ _ := Prod.ext (by simp [Matrix.add_mul, Matrix.mul_add]; abel) (Prod.ext (by simp [Matrix.add_mul, Matrix.mul_add]; abel) (by simp [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel))
  map_smul' _ _ := Prod.ext (by simp [smul_sub]) (Prod.ext (by simp [smul_sub]) (by simp [Matrix.transpose_smul, smul_add, smul_neg]))
def seesawGenericPoint (N_g N_R : ℕ) : SeesawSpace N_g N_R :=
  (Matrix.diagonal fun i : Fin N_g => ((i.1 + 1 : ℝ) : ℂ), Matrix.of fun _ _ => (1 : ℂ),
    ⟨Matrix.diagonal fun a : Fin N_R => ((a.1 + 1 : ℝ) : ℂ), Matrix.diagonal_transpose _⟩)

private lemma skewHerm_eq_diag_of_intertwine {n : ℕ} {A B : SkewHermitian n}
    (h : A.1 * Matrix.diagonal (fun i : Fin n => ((i.1 + 1 : ℝ) : ℂ)) = Matrix.diagonal (fun i : Fin n => ((i.1 + 1 : ℝ) : ℂ)) * B.1) :
    (∀ i j, i ≠ j → A.1 i j = 0) ∧ A.1 = B.1 := by
  set D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n => ((i.1 + 1 : ℝ) : ℂ)
  have hA : A.1ᴴ = -A.1 := A.2; have hB : B.1ᴴ = -B.1 := B.2
  have hD : Dᴴ = D := by rw [Matrix.diagonal_conjTranspose]; ext i j; by_cases hij : i = j <;> [ (subst hij; simp [D]); simp [D, hij] ]
  have hH : D * A.1 = B.1 * D := by have hct := congrArg Matrix.conjTranspose h; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD, hA, hB, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at hct; exact hct
  have hComm : A.1 * (D * D) = (D * D) * A.1 := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, ← hH, ← Matrix.mul_assoc]
  have hOff : ∀ i j, i ≠ j → A.1 i j = 0 := fun i j hij => by
    have hij' := congrFun (congrFun hComm i) j; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij'
    have hne : (((j.1 + 1 : ℝ) : ℂ) * ((j.1 + 1 : ℝ) : ℂ) - ((i.1 + 1 : ℝ) : ℂ) * ((i.1 + 1 : ℝ) : ℂ)) ≠ 0 := by
      intro hz; have hre := congrArg Complex.re hz; simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
      have hpos : (0 : ℝ) < ((j.1 : ℝ) + 1) + ((i.1 : ℝ) + 1) := by positivity
      have hfac : (((j.1 : ℝ) + 1) - ((i.1 : ℝ) + 1)) * (((j.1 : ℝ) + 1) + ((i.1 : ℝ) + 1)) = 0 := by linarith
      exact hij (Fin.ext (by exact_mod_cast (by linarith [(mul_eq_zero.mp hfac).resolve_right hpos.ne'] : (i.1 : ℝ) = (j.1 : ℝ))))
    exact mul_right_cancel₀ hne (by linear_combination hij')
  refine ⟨hOff, ?_⟩; ext i j; have hij := congrFun (congrFun h i) j; simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  have hpos : (((i.1 + 1 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (i.1 : ℝ) + 1).ne'
  by_cases hEq : i = j
  · subst hEq; exact mul_left_cancel₀ hpos (by linear_combination hij)
  · have ha := hOff i j hEq; rw [ha, zero_mul] at hij; exact ha.trans ((mul_eq_zero.mp hij.symm).resolve_left hpos).symm

/-- **Exact Trivial Generic Stabilizer (`0`) of the Type-I Seesaw Flavor Action (`1 ≤ N_R`).** -/
theorem seesaw_generic_stabilizer_finrank_zero (N_g N_R : ℕ) (hR : 1 ≤ N_R) :
    Module.finrank ℝ (LinearMap.ker (seesawLieAct (seesawGenericPoint N_g N_R))) = 0 := by
  rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]; rintro ⟨AL, Ae, AR⟩ hker; rw [LinearMap.mem_ker] at hker
  have h1 : AL.1 * (seesawGenericPoint N_g N_R).1 = (seesawGenericPoint N_g N_R).1 * Ae.1 := sub_eq_zero.mp (congrArg Prod.fst hker)
  have h2 : AL.1 * (seesawGenericPoint N_g N_R).2.1 = (seesawGenericPoint N_g N_R).2.1 * AR.1 := sub_eq_zero.mp (congrArg (fun p => p.2.1) hker)
  have h3 : AR.1ᵀ * (seesawGenericPoint N_g N_R).2.2.1 + (seesawGenericPoint N_g N_R).2.2.1 * AR.1 = 0 := neg_eq_zero.mp (congrArg (fun p => p.2.2) hker)
  have hAR0 : AR.1 = 0 := by
    ext a b; simp only [Matrix.zero_apply]; have hab := congrFun (congrFun h3 a) b
    simp only [seesawGenericPoint, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.zero_apply] at hab
    have hskew : AR.1 b a = -star (AR.1 a b) := by have hba : star (AR.1 a b) = -AR.1 b a := congrFun (congrFun AR.2 b) a; rw [hba, neg_neg]
    by_cases hEq : a = b
    · subst hEq; exact mul_left_cancel₀ (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * ((a.1 : ℝ) + 1)).ne' : (2 * ((a.1 + 1 : ℝ) : ℂ)) ≠ 0) (by linear_combination hab)
    · rw [hskew] at hab; have hNorm := congrArg norm (show ((a.1 + 1 : ℝ) : ℂ) * AR.1 a b = ((b.1 + 1 : ℝ) : ℂ) * star (AR.1 a b) by linear_combination hab)
      have haN : ‖((a.1 + 1 : ℝ) : ℂ)‖ = (a.1 : ℝ) + 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hbN : ‖((b.1 + 1 : ℝ) : ℂ)‖ = (b.1 : ℝ) + 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp only [norm_mul, haN, hbN, Complex.star_def, Complex.norm_conj] at hNorm
      have hne : (a.1 : ℝ) + 1 ≠ (b.1 : ℝ) + 1 := fun h => hEq (Fin.ext (by exact_mod_cast (by linarith : (a.1 : ℝ) = (b.1 : ℝ))))
      exact norm_eq_zero.mp (by by_contra hnz; exact hne (mul_right_cancel₀ hnz hNorm))
  obtain ⟨hALoff, hALeq⟩ := skewHerm_eq_diag_of_intertwine h1
  have hAL0 : AL.1 = 0 := by
    ext i j; simp only [Matrix.zero_apply]; by_cases hEq : i = j
    · subst hEq; have hrow := congrFun (congrFun h2 i) ⟨0, hR⟩
      simp only [hAR0, Matrix.zero_apply, seesawGenericPoint, Matrix.mul_apply, Matrix.of_apply, mul_one, mul_zero, Finset.sum_const_zero] at hrow
      rw [Finset.sum_eq_single i (fun k _ hk => hALoff i k hk.symm) (by simp)] at hrow; exact hrow
    · exact hALoff i j hEq
  exact Prod.ext (Subtype.ext hAL0) (Prod.ext (Subtype.ext (hALeq.symm.trans hAL0)) (Subtype.ext hAR0))

def uvSeesawParams (N_g N_R : ℕ) : ℕ := N_R + 2 * N_g * N_R
def uvSeesawCPPhases (N_g N_R : ℕ) : ℕ := N_g * (N_R - 1)

theorem uv_seesaw_quotient_count (N_g N_R : ℕ) (hR : 1 ≤ N_R) :
    Module.finrank ℝ (SeesawSpace N_g N_R) - (Module.finrank ℝ (SeesawFlavorLieAlg N_g N_R) -
      Module.finrank ℝ (LinearMap.ker (seesawLieAct (seesawGenericPoint N_g N_R)))) = uvSeesawParams N_g N_R := by
  rw [finrank_seesawSpace, finrank_seesawFlavorLieAlg, seesaw_generic_stabilizer_finrank_zero N_g N_R hR]
  unfold uvSeesawParams; have hsq : N_R * (N_R + 1) = N_R ^ 2 + N_R := by ring
  rw [hsq]; omega
theorem uv_seesaw_parameter_decomposition (N_g N_R : ℕ) (hR : 1 ≤ N_R) : N_g + N_R + N_g * N_R + uvSeesawCPPhases N_g N_R = uvSeesawParams N_g N_R := by
  unfold uvSeesawCPPhases uvSeesawParams; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hR; rw [Nat.add_sub_cancel_left]; ring
theorem uv_seesaw_concrete_counts :
    uvSeesawParams 3 3 = 21 ∧ uvSeesawCPPhases 3 3 = 6 ∧ uvSeesawParams 3 2 = 14 ∧ uvSeesawCPPhases 3 2 = 3 ∧
    uvSeesawParams 3 1 = 7 ∧ uvSeesawCPPhases 3 1 = 0 ∧ uvSeesawParams 2 2 = 10 ∧ uvSeesawCPPhases 2 2 = 2 := by decide

def IsSeesawFlavorInvariant {N_g N_R m : ℕ} (Φ : SeesawSpace N_g N_R → Obs m) : Prop := ∀ g X, Φ (seesawFlavorAct g X) = Φ X
def IsSeesawFlavorInvariantSet {N_g N_R : ℕ} (Ω : Set (SeesawSpace N_g N_R)) : Prop := ∀ g X, X ∈ Ω → seesawFlavorAct g X ∈ Ω
def SeesawCanonicalChart (N_g N_R : ℕ) : Set (SeesawSpace N_g N_R) :=
  {X | ∃ (g : SeesawFlavorGroup N_g N_R) (r_e : Fin N_g → ℝ) (Y' : Matrix (Fin N_g) (Fin N_R) ℂ) (r_M : Fin N_R → ℝ),
    X = seesawFlavorAct g (Matrix.diagonal (fun i => (r_e i : ℂ)), Y', ⟨Matrix.diagonal (fun a => (r_M a : ℂ)), Matrix.diagonal_transpose _⟩)}

private abbrev SeesawCanCoords (N_g N_R : ℕ) := (Fin N_g → ℝ) × (Fin N_R → ℝ) × (Fin N_g → ℝ) × (Fin N_g × Fin (N_R - 1) → ℂ)

/-- **Output-side UV Seesaw Quotient Bound (`seesaw_uv_paramsOn_le`):** `paramsOn ≤ N_R + 2 N_g N_R`. -/
theorem seesaw_uv_paramsOn_le {N_g N_R m : ℕ} (hR : 1 ≤ N_R) {Φ : SeesawSpace N_g N_R → Obs m}
    (hInv : IsSeesawFlavorInvariant Φ) {Ω : Set (SeesawSpace N_g N_R)} (hΩInv : IsSeesawFlavorInvariantSet Ω)
    (hDiff : DifferentiableOn ℝ Φ Ω) {D : Set (SeesawSpace N_g N_R)} (hD : D ⊆ SeesawCanonicalChart N_g N_R) (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ uvSeesawParams N_g N_R := by
  let embLin : SeesawCanCoords N_g N_R →ₗ[ℝ] SeesawSpace N_g N_R :=
    { toFun := fun p => (Matrix.diagonal (fun i => (p.1 i : ℂ)),
        Matrix.of (fun i a => if ha : a.1 = 0 then (p.2.2.1 i : ℂ) else p.2.2.2 (i, ⟨a.1 - 1, by omega⟩)),
        ⟨Matrix.diagonal (fun a => (p.2.1 a : ℂ)), Matrix.diagonal_transpose _⟩)
      map_add' := fun ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ => Prod.ext (by ext i j; by_cases h : i = j <;> simp [h])
        (Prod.ext (by ext i a; by_cases ha : a.1 = 0 <;> simp [ha]) (Subtype.ext (by ext a b; by_cases h : a = b <;> simp [h])))
      map_smul' := fun r ⟨a1, b1, c1, d1⟩ => Prod.ext (by ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul])
        (Prod.ext (by ext i a; by_cases ha : a.1 = 0 <;> simp [ha, Complex.real_smul]) (Subtype.ext (by ext a b; by_cases h : a = b <;> simp [h, Complex.real_smul]))) }
  have hDim : Module.finrank ℝ (Fin (uvSeesawParams N_g N_R) → ℝ) = Module.finrank ℝ (SeesawCanCoords N_g N_R) := by
    rw [Module.finrank_fin_fun]; simp only [SeesawCanCoords, Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, smul_eq_mul, Module.finrank_self, finrank_R_C]
    unfold uvSeesawParams; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hR; rw [Nat.add_sub_cancel_left]; ring
  let eDim : (Fin (uvSeesawParams N_g N_R) → ℝ) ≃ₗ[ℝ] SeesawCanCoords N_g N_R := LinearEquiv.ofFinrankEq _ _ hDim
  let g : (Fin (uvSeesawParams N_g N_R) → ℝ) →L[ℝ] SeesawSpace N_g N_R := LinearMap.toContinuousLinearMap (embLin.comp eDim.toLinearMap)
  refine paramDim_le_of_sweptBy ⟨Unit, inferInstance, fun _ => g ⁻¹' Ω, fun _ => Φ ∘ g, fun _ => hDiff.comp g.differentiableOn (mapsTo_preimage g Ω), ?_⟩
  rintro _ ⟨X, hXD, rfl⟩; obtain ⟨⟨UL, Ue, UR⟩, re, Yv, rM, hX⟩ := hD hXD
  let α : Fin N_g → ℝ := fun i => -(Yv i ⟨0, hR⟩).arg; let gInv : SeesawFlavorGroup N_g N_R := (diagPhase α * star UL, diagPhase α * star Ue, star UR)
  have hCancel : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (P1 Q1 : Matrix.unitaryGroup (Fin m) ℂ) (P2 Q2 : Matrix.unitaryGroup (Fin n) ℂ),
      (P1 * star Q1).1 * (Q1.1 * A * Q2.1ᴴ) * (P2 * star Q2).1ᴴ = P1.1 * A * P2.1ᴴ := fun A P1 Q1 P2 Q2 => by
    have h1 : (P1 * star Q1).1 = P1.1 * Q1.1ᴴ := rfl; have h2 : (P2 * star Q2).1ᴴ = Q2.1 * P2.1ᴴ := by change (P2.1 * Q2.1ᴴ)ᴴ = _; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [h1, h2]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q1.1ᴴ Q1.1, conjT_mul_unitary Q1, Matrix.one_mul, ← Matrix.mul_assoc Q2.1ᴴ Q2.1, conjT_mul_unitary Q2, Matrix.one_mul]
  have hMRc : (conjUnitary (star UR)).1 * ((conjUnitary UR).1 * Matrix.diagonal (fun a => (rM a : ℂ)) * UR.1ᴴ) * (star UR).1ᴴ = Matrix.diagonal (fun a => (rM a : ℂ)) := by
    have h1 : (conjUnitary (star UR)).1 = UR.1ᵀ := by ext i j; simp [conjUnitary, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    have h2 : (star UR).1ᴴ = UR.1 := by change (UR.1ᴴ)ᴴ = UR.1; rw [Matrix.conjTranspose_conjTranspose]
    rw [h1, h2]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc UR.1ᵀ, transpose_mul_conjUnitary, Matrix.one_mul, conjT_mul_unitary UR, Matrix.mul_one]
  let X' := seesawFlavorAct gInv X; let pE : SeesawCanCoords N_g N_R := (re, rM, fun i => ‖Yv i ⟨0, hR⟩‖, fun q => ((diagPhase α).1 * Yv) q.1 ⟨q.2.1 + 1, by omega⟩)
  have hEq : embLin pE = X' := by
    have h1 : X'.1 = Matrix.diagonal (fun i => (re i : ℂ)) := by show (diagPhase α * star UL).1 * X.1 * (diagPhase α * star Ue).1ᴴ = _; rw [hX]; dsimp only [seesawFlavorAct]; rw [hCancel _ (diagPhase α) UL (diagPhase α) Ue, diagPhase_conj_diag_eq]
    have h2 : X'.2.1 = (diagPhase α).1 * Yv := by show (diagPhase α * star UL).1 * X.2.1 * (star UR).1ᴴ = _; rw [hX]; dsimp only [seesawFlavorAct]; simpa using hCancel Yv (diagPhase α) UL 1 UR
    have h3 : X'.2.2.1 = Matrix.diagonal (fun a => (rM a : ℂ)) := by show (conjUnitary (star UR)).1 * X.2.2.1 * (star UR).1ᴴ = _; rw [hX]; exact hMRc
    refine Prod.ext h1.symm (Prod.ext ?_ (Subtype.ext h3.symm)); rw [h2]; ext i a; simp only [embLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, pE]; by_cases ha : a.1 = 0
    · have ha0 : a = ⟨0, hR⟩ := Fin.ext ha; subst ha0; simp only [↓reduceDIte]; rw [diagPhase_left_mul_entry]; exact (exp_neg_arg_mul_norm _).symm
    · simp only [ha, ↓reduceDIte]; exact congrArg (((diagPhase α).1 * Yv) i) (Fin.ext (by dsimp; omega))
  have hgx : g (eDim.symm pE) = X' := by show embLin (eDim (eDim.symm pE)) = X'; rw [eDim.apply_symm_apply, hEq]
  exact mem_iUnion.2 ⟨(), eDim.symm pE, by show g _ ∈ Ω; rw [hgx]; exact hΩInv gInv X (hDΩ hXD), by show Φ (g _) = Φ X; rw [hgx]; exact hInv gInv X⟩

/-! ### Contrast: Arbitrary-`N_g` Dirac Neutrinos (`M_R = 0`, unbroken `U(1)_L`, count `N_g^2 + 1`) -/

abbrev DiracLeptonSpace (N_g : ℕ) := Matrix (Fin N_g) (Fin N_g) ℂ × Matrix (Fin N_g) (Fin N_g) ℂ
abbrev DiracFlavorLieAlg (N_g : ℕ) := SkewHermitian N_g × SkewHermitian N_g × SkewHermitian N_g

def diracLieAct {N_g : ℕ} (Y : DiracLeptonSpace N_g) : DiracFlavorLieAlg N_g →ₗ[ℝ] DiracLeptonSpace N_g where
  toFun A := (A.1.1 * Y.1 - Y.1 * A.2.1.1, A.1.1 * Y.2 - Y.2 * A.2.2.1)
  map_add' _ _ := Prod.ext (by simp [Matrix.add_mul, Matrix.mul_add]; abel) (by simp [Matrix.add_mul, Matrix.mul_add]; abel)
  map_smul' _ _ := Prod.ext (by simp [smul_sub]) (by simp [smul_sub])

def diracGenericPoint (N_g : ℕ) : DiracLeptonSpace N_g :=
  (Matrix.diagonal fun i : Fin N_g => ((i.1 + 1 : ℝ) : ℂ), (1 : Matrix (Fin N_g) (Fin N_g) ℂ) + Matrix.of fun _ _ => (1 : ℂ))

/-- **Exact Unbroken `U(1)_L` Stabilizer (`1`) for Dirac Neutrinos (`1 ≤ N_g`).** -/
theorem dirac_generic_stabilizer_finrank_one (N_g : ℕ) (hN : 1 ≤ N_g) :
    Module.finrank ℝ (LinearMap.ker (diracLieAct (diracGenericPoint N_g))) = 1 := by
  let J : Matrix (Fin N_g) (Fin N_g) ℂ := Matrix.of fun _ _ => 1
  have hJJ : J * J = (N_g : ℂ) • J := by ext i j; simp [J, Matrix.mul_apply]
  have hJH : Jᴴ = J := by ext i j; simp [J]
  set Y2 : Matrix (Fin N_g) (Fin N_g) ℂ := (diracGenericPoint N_g).2; have hY2eq : Y2 = 1 + J := rfl
  have hY2H : Y2ᴴ = Y2 := by rw [hY2eq, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hJH]
  have hY2sq : Y2 * Y2ᴴ = 1 + ((N_g : ℂ) + 2) • J := by rw [hY2H, hY2eq, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, hJJ]; ext i j; simp [J]; ring
  have hY2sq_ne : ∀ i j : Fin N_g, i ≠ j → (Y2 * Y2ᴴ) i j ≠ 0 := fun i j hij => by
    rw [hY2sq]; simp only [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, Matrix.smul_apply, J, Matrix.of_apply, smul_eq_mul, mul_one]
    intro hz; have := congrArg Complex.re hz; simp at this; linarith
  have hden : ((N_g : ℂ) + 1) ≠ 0 := fun hz => by have := congrArg Complex.re hz; simp at this; linarith
  let Y2inv : Matrix (Fin N_g) (Fin N_g) ℂ := 1 - ((N_g : ℂ) + 1)⁻¹ • J
  have hY2inv : Y2inv * Y2 = 1 := by
    rw [hY2eq]; simp only [Y2inv, sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, hJJ]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply, mul_one]
    have hinv : ((N_g : ℂ) + 1)⁻¹ + ((N_g : ℂ) + 1)⁻¹ * (N_g : ℂ) = 1 := by field_simp [hden]; ring
    linear_combination -hinv
  let i0 : Fin N_g := ⟨0, hN⟩
  let gen : ℝ → DiracFlavorLieAlg N_g := fun θ =>
    let S : SkewHermitian N_g := ⟨((θ : ℂ) * Complex.I) • (1 : Matrix (Fin N_g) (Fin N_g) ℂ), by ext i j; by_cases h : i = j <;> simp [h, Ne.symm]⟩; (S, S, S)
  let eKer : ℝ ≃ₗ[ℝ] LinearMap.ker (diracLieAct (diracGenericPoint N_g)) :=
    { toFun := fun θ => ⟨gen θ, by rw [LinearMap.mem_ker]; exact Prod.ext (by simp [diracLieAct, gen]) (by simp [diracLieAct, gen])⟩
      invFun := fun A => (A.1.1.1 i0 i0).im
      map_add' := fun _ _ => by apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (apply Subtype.ext; ext i j; by_cases h : i = j <;> [ (simp [gen, h]; ring); simp [gen, h] ])
      map_smul' := fun _ _ => by apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (apply Subtype.ext; ext i j; by_cases h : i = j <;> [ (simp [gen, h, Complex.real_smul]; ring); simp [gen, h] ])
      left_inv := fun _ => by simp [gen]
      right_inv := fun ⟨⟨AL, Ae, AR⟩, hker⟩ => by
        rw [LinearMap.mem_ker] at hker; have h1 : AL.1 * (diracGenericPoint N_g).1 = (diracGenericPoint N_g).1 * Ae.1 := sub_eq_zero.mp (congrArg Prod.fst hker)
        have h2 : AL.1 * Y2 = Y2 * AR.1 := sub_eq_zero.mp (congrArg Prod.snd hker); obtain ⟨hALoff, hALeq⟩ := skewHerm_eq_diag_of_intertwine h1
        have hAL : AL.1ᴴ = -AL.1 := AL.2; have hAR : AR.1ᴴ = -AR.1 := AR.2
        have h2H : Y2ᴴ * AL.1 = AR.1 * Y2ᴴ := by have := congrArg Matrix.conjTranspose h2; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAL, hAR, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at this; exact this
        set H := Y2 * Y2ᴴ; have hComm : AL.1 * H = H * AL.1 := by rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← h2H, ← Matrix.mul_assoc]
        have hDiagConst : ∀ i : Fin N_g, AL.1 i i = AL.1 i0 i0 := fun i => by
          by_cases hi : i = i0
          · subst hi; rfl
          · have hij := congrFun (congrFun hComm i) i0; simp only [Matrix.mul_apply] at hij
            rw [Finset.sum_eq_single i (fun k _ hk => by rw [hALoff i k hk.symm, zero_mul]) (by simp),
              Finset.sum_eq_single i0 (fun k _ hk => by rw [hALoff k i0 hk, mul_zero]) (by simp)] at hij
            exact mul_right_cancel₀ (hY2sq_ne i i0 hi) (by linear_combination hij)
        have hRe0 : (AL.1 i0 i0).re = 0 := by have := congrArg Complex.re (congrFun (congrFun AL.2 i0) i0); simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_re, Complex.neg_re] at this; linarith
        have hALscalar : AL.1 = (((AL.1 i0 i0).im : ℂ) * Complex.I) • (1 : Matrix (Fin N_g) (Fin N_g) ℂ) := by
          ext i j; by_cases h : i = j <;> [ (subst h; rw [hDiagConst i]; apply Complex.ext <;> simp [hRe0]); simp [h, hALoff i j h] ]
        have hAReq : AR.1 = AL.1 := by
          have hmul : Y2 * AR.1 = Y2 * AL.1 := by rw [← h2, hALscalar, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
          have := congrArg (fun M => Y2inv * M) hmul; simpa [← Matrix.mul_assoc, hY2inv] using this
        apply Subtype.ext; exact Prod.ext (Subtype.ext hALscalar.symm) (Prod.ext (Subtype.ext (hALeq.symm.trans hALscalar).symm) (Subtype.ext (hAReq.trans hALscalar).symm)) }
  rw [← eKer.finrank_eq, Module.finrank_self]

theorem dirac_lepton_quotient_count (N_g : ℕ) (hN : 1 ≤ N_g) :
    Module.finrank ℝ (DiracLeptonSpace N_g) - (Module.finrank ℝ (DiracFlavorLieAlg N_g) -
      Module.finrank ℝ (LinearMap.ker (diracLieAct (diracGenericPoint N_g)))) = N_g ^ 2 + 1 ∧
    kmMasses N_g + kmAngles N_g + kmCPPhases N_g = N_g ^ 2 + 1 := by
  have h1 : Module.finrank ℝ (DiracLeptonSpace N_g) = 4 * N_g ^ 2 := by rw [Module.finrank_prod, finrank_R_mat]; ring
  have h2 : Module.finrank ℝ (DiracFlavorLieAlg N_g) = 3 * N_g ^ 2 := by rw [Module.finrank_prod, Module.finrank_prod, finrank_skewHermitian]; ring
  have h3 := dirac_generic_stabilizer_finrank_one N_g hN; have hsq : 1 ≤ N_g ^ 2 := by nlinarith
  exact ⟨by rw [h1, h2, h3]; omega, km_count_identity N_g hN⟩

/-! ## 2. Arbitrary-`(N_g, N_R)` Seesaw Matrix, Rank Ceiling & Massless-Neutrino Floor -/

/-- Type-I seesaw light neutrino mass matrix `m_ν = -v² Y_ν M_R⁻¹ Y_νᵀ`. -/
def seesawMassMatrix {N_g N_R : ℕ} (v : ℝ) (Y : Matrix (Fin N_g) (Fin N_R) ℂ) (M_inv : Matrix (Fin N_R) (Fin N_R) ℂ) : Matrix (Fin N_g) (Fin N_g) ℂ :=
  (-((v : ℂ) ^ 2)) • (Y * M_inv * Yᵀ)
theorem seesawMassMatrix_transpose {N_g N_R : ℕ} (v : ℝ) (Y : Matrix (Fin N_g) (Fin N_R) ℂ) {M_inv : Matrix (Fin N_R) (Fin N_R) ℂ} (hSym : M_invᵀ = M_inv) :
    (seesawMassMatrix v Y M_inv)ᵀ = seesawMassMatrix v Y M_inv := by
  simp only [seesawMassMatrix, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hSym, Matrix.mul_assoc]
theorem seesawMassMatrix_flavor_covariant {N_g N_R : ℕ} (v : ℝ) (Y : Matrix (Fin N_g) (Fin N_R) ℂ) (M_inv : Matrix (Fin N_R) (Fin N_R) ℂ)
    (UL : Matrix.unitaryGroup (Fin N_g) ℂ) (UR : Matrix.unitaryGroup (Fin N_R) ℂ) :
    seesawMassMatrix v (UL.1 * Y * UR.1ᴴ) (UR.1 * M_inv * UR.1ᵀ) = UL.1 * seesawMassMatrix v Y M_inv * UL.1ᵀ := by
  simp only [seesawMassMatrix, Matrix.mul_smul, Matrix.smul_mul]; congr 1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, conjTranspose_transpose_eq_conjUnitary]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc UR.1ᴴ UR.1, conjT_mul_unitary UR, Matrix.one_mul, ← Matrix.mul_assoc UR.1ᵀ (conjUnitary UR).1, transpose_mul_conjUnitary UR, Matrix.one_mul]
theorem seesawMassMatrix_rank_le_right {N_g N_R : ℕ} (v : ℝ) (Y : Matrix (Fin N_g) (Fin N_R) ℂ) (M_inv : Matrix (Fin N_R) (Fin N_R) ℂ) :
    Matrix.rank (seesawMassMatrix v Y M_inv) ≤ N_R := by
  have hSub : LinearMap.range (Matrix.mulVecLin (seesawMassMatrix v Y M_inv)) ≤ LinearMap.range (Matrix.mulVecLin Y) := by
    rintro _ ⟨x, rfl⟩; refine ⟨(-((v : ℂ) ^ 2)) • (M_inv *ᵥ (Yᵀ *ᵥ x)), ?_⟩
    simp only [seesawMassMatrix, Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  calc Matrix.rank (seesawMassMatrix v Y M_inv) ≤ Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin Y)) := Submodule.finrank_mono hSub
    _ ≤ Module.finrank ℂ (Fin N_R → ℂ) := LinearMap.finrank_range_le (Matrix.mulVecLin Y)
    _ = N_R := by simp
theorem seesawMassMatrix_rank_le_min {N_g N_R : ℕ} (v : ℝ) (Y : Matrix (Fin N_g) (Fin N_R) ℂ) (M_inv : Matrix (Fin N_R) (Fin N_R) ℂ) :
    Matrix.rank (seesawMassMatrix v Y M_inv) ≤ min N_g N_R :=
  le_min ((Submodule.finrank_le _).trans_eq (by simp)) (seesawMassMatrix_rank_le_right v Y M_inv)
/-- **Exact Massless-Neutrino Kernel Floor (`seesaw_massless_neutrino_floor`):** `finrank ker ≥ N_g - N_R`. -/
theorem seesaw_massless_neutrino_floor {N_g N_R : ℕ} (v : ℝ) (Y : Matrix (Fin N_g) (Fin N_R) ℂ) (M_inv : Matrix (Fin N_R) (Fin N_R) ℂ) :
    N_g - N_R ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (seesawMassMatrix v Y M_inv))) := by
  have hRN := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (seesawMassMatrix v Y M_inv))
  have hRk : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (seesawMassMatrix v Y M_inv))) ≤ N_R := seesawMassMatrix_rank_le_right v Y M_inv
  simp only [Module.finrank_fin_fun] at hRN; omega
theorem seesawMassMatrix_det_eq_zero_of_lt {N_g N_R : ℕ} (h : N_R < N_g) (v : ℝ) (Y : Matrix (Fin N_g) (Fin N_R) ℂ) (M_inv : Matrix (Fin N_R) (Fin N_R) ℂ) :
    (seesawMassMatrix v Y M_inv).det = 0 := by
  have hKerPos : 0 < Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (seesawMassMatrix v Y M_inv))) := lt_of_lt_of_le (by omega) (seesaw_massless_neutrino_floor v Y M_inv)
  have hKerNe : LinearMap.ker (Matrix.toLin' (seesawMassMatrix v Y M_inv)) ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hKerPos; omega
  rw [← LinearMap.det_toLin', LinearMap.det_eq_zero_iff_ker_ne_bot]; exact hKerNe

theorem seesaw_takagi_zero_masses_floor {N_g N_R : ℕ} (v : ℝ) (Y : Matrix (Fin N_g) (Fin N_R) ℂ) (M_inv : Matrix (Fin N_R) (Fin N_R) ℂ)
    (U : Matrix.unitaryGroup (Fin N_g) ℂ) (m : Obs N_g) (hTak : seesawMassMatrix v Y M_inv = U.1 * Matrix.diagonal (fun i => (m i : ℂ)) * U.1ᵀ) :
    N_g - N_R ≤ (Finset.univ.filter fun i : Fin N_g => m i = 0).card := by
  set D : Matrix (Fin N_g) (Fin N_g) ℂ := Matrix.diagonal fun i => (m i : ℂ)
  let eKer : LinearMap.ker (Matrix.toLin' (seesawMassMatrix v Y M_inv)) ≃ₗ[ℂ] LinearMap.ker (Matrix.toLin' D) :=
    { toFun := fun x => ⟨U.1ᵀ *ᵥ x.1, by
        rw [LinearMap.mem_ker]; change D *ᵥ (U.1ᵀ *ᵥ x.1) = 0
        have hx : (U.1 * D * U.1ᵀ) *ᵥ x.1 = 0 := by rw [← hTak]; exact x.2
        have hmul := congrArg (fun w => U.1ᴴ *ᵥ w) hx; simp only [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at hmul
        rw [← Matrix.mul_assoc U.1ᴴ, ← Matrix.mul_assoc U.1ᴴ, conjT_mul_unitary U, Matrix.one_mul] at hmul
        exact (Matrix.mulVec_mulVec x.1 D U.1ᵀ).trans hmul⟩
      invFun := fun y => ⟨(conjUnitary U).1 *ᵥ y.1, by
        rw [LinearMap.mem_ker, hTak]; change (U.1 * D * U.1ᵀ) *ᵥ ((conjUnitary U).1 *ᵥ y.1) = 0
        have hy : D *ᵥ y.1 = 0 := y.2
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, transpose_mul_conjUnitary U, Matrix.mul_one, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]⟩
      map_add' := fun x y => Subtype.ext (by simpa using Matrix.mulVec_add U.1ᵀ x.1 y.1), map_smul' := fun c x => Subtype.ext (by simpa using Matrix.mulVec_smul U.1ᵀ c x.1)
      left_inv := fun x => Subtype.ext (by simp [Matrix.mulVec_mulVec, conjUnitary_mul_transpose])
      right_inv := fun y => Subtype.ext (by simp [Matrix.mulVec_mulVec, transpose_mul_conjUnitary]) }
  set Z := Finset.univ.filter fun i : Fin N_g => m i = 0
  let eZ : LinearMap.ker (Matrix.toLin' D) ≃ₗ[ℂ] (Z → ℂ) :=
    { toFun := fun y q => y.1 q.1
      invFun := fun z => ⟨fun i => if hi : i ∈ Z then z ⟨i, hi⟩ else 0, by
        rw [LinearMap.mem_ker]; funext i; simp only [Matrix.toLin'_apply, D, Matrix.mulVec_diagonal]; by_cases hi : i ∈ Z <;> [simp [(Finset.mem_filter.mp hi).2]; simp [hi]]⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext; funext i; by_cases hi : i ∈ Z
        · simp [hi]
        · simp only [hi, ↓reduceDIte]; have hne : (m i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa [Z] using hi)
          exact ((mul_eq_zero.mp (by simpa [D, Matrix.mulVec_diagonal] using congrFun hy i)).resolve_left hne).symm
      right_inv := fun z => funext fun q => by simp [q.2] }
  have hCard : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (seesawMassMatrix v Y M_inv))) = Z.card := by rw [eKer.finrank_eq, eZ.finrank_eq]; simp
  exact hCard ▸ seesaw_massless_neutrino_floor v Y M_inv

theorem seesaw_sorted_lightest_masses_zero {N_g N_R : ℕ} (v : ℝ) (Y : Matrix (Fin N_g) (Fin N_R) ℂ) (M_inv : Matrix (Fin N_R) (Fin N_R) ℂ)
    (U : Matrix.unitaryGroup (Fin N_g) ℂ) (m : Obs N_g) (hnn : ∀ i, 0 ≤ m i) (hmono : Monotone m)
    (hTak : seesawMassMatrix v Y M_inv = U.1 * Matrix.diagonal (fun i => (m i : ℂ)) * U.1ᵀ) : ∀ i : Fin N_g, i.1 < N_g - N_R → m i = 0 := by
  have hZ := seesaw_takagi_zero_masses_floor v Y M_inv U m hTak; intro i hi; by_contra hne
  have hpos : 0 < m i := lt_of_le_of_ne (hnn i) (Ne.symm hne)
  have hSub : (Finset.univ.filter fun k : Fin N_g => m k = 0) ⊆ Finset.univ.filter fun k : Fin N_g => k.1 < i.1 := by
    intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; by_contra hge; linarith [hmono (Fin.le_def.mpr (Nat.le_of_not_lt hge))]
  have hCardLt : (Finset.univ.filter fun k : Fin N_g => k.1 < i.1).card = i.1 := by
    have hb := Finset.card_bij (s := (Finset.univ : Finset (Fin i.1))) (t := Finset.univ.filter fun k : Fin N_g => k.1 < i.1)
      (fun a _ => (⟨a.1, lt_trans a.2 i.2⟩ : Fin N_g)) (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h)) (fun k hk => ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simpa using hb.symm
  have hle := (Finset.card_le_card hSub).trans_eq hCardLt; omega

/-! ## 3. Output-Side `Foundations/Parameter.lean` Predictivity Dichotomy & IR-to-UV Excess -/

abbrev SeesawRealization (N_g N_R : ℕ) := Matrix (Fin N_g) (Fin N_R) ℂ × Matrix (Fin N_R) (Fin N_R) ℂ × Matrix.unitaryGroup (Fin N_g) ℂ × Obs N_g
def SeesawUnsortedDomain (N_g N_R : ℕ) (v : ℝ) : Set (SeesawRealization N_g N_R) :=
  {p | p.2.1ᵀ = p.2.1 ∧ (∀ i, 0 ≤ p.2.2.2 i) ∧ seesawMassMatrix v p.1 p.2.1 = p.2.2.1.1 * Matrix.diagonal (fun i => (p.2.2.2 i : ℂ)) * p.2.2.1.1ᵀ}
def SeesawSortedDomain (N_g N_R : ℕ) (v : ℝ) : Set (SeesawRealization N_g N_R) := {p | p ∈ SeesawUnsortedDomain N_g N_R v ∧ Monotone p.2.2.2}
def seesawMassReadout {N_g N_R : ℕ} (p : SeesawRealization N_g N_R) : Obs N_g := p.2.2.2

private lemma sortedNonneg_mem_nhds (n : ℕ) : {x : Obs n | (∀ i, 0 ≤ x i) ∧ Monotone x} ∈ 𝓝 (fun i : Fin n => (i.1 : ℝ) + 1 / 2) := by
  let B : Set (Obs n) := Set.univ.pi fun i : Fin n => Set.Ioo ((i.1 : ℝ) + 1 / 4) ((i.1 : ℝ) + 3 / 4)
  have hB : IsOpen B := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  refine Filter.mem_of_superset (hB.mem_nhds (x := fun i : Fin n => (i.1 : ℝ) + 1 / 2) fun i _ => ⟨by dsimp; linarith, by dsimp; linarith⟩) fun x hx => ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h1 := (hx i (mem_univ i)).1; have h0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _; linarith
  · by_cases hEq : i = j
    · subst hEq; exact le_rfl
    · have hlt : i.1 < j.1 := lt_of_le_of_ne (Fin.le_def.mp hij) (Fin.val_ne_of_ne hEq)
      have h1 := (hx i (mem_univ i)).2; have h2 := (hx j (mem_univ j)).1; have h3 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast (by omega : i.1 + 1 ≤ j.1)
      linarith

private theorem exists_seesaw_realization_of_suffix {N_g N_R : ℕ} {v : ℝ} (hv : v ≠ 0)
    (m : Obs N_g) (hnn : ∀ i, 0 ≤ m i) (hzero : ∀ i : Fin N_g, i.1 < N_g - N_R → m i = 0) :
    m ∈ seesawMassReadout '' SeesawUnsortedDomain N_g N_R v := by
  let k := N_g - N_R; let Y : Matrix (Fin N_g) (Fin N_R) ℂ := Matrix.of fun i a => if i.1 = k + a.1 then Complex.I * ((Real.sqrt (m i) / v : ℝ) : ℂ) else 0
  refine ⟨(Y, 1, 1, m), ⟨Matrix.transpose_one, hnn, ?_⟩, rfl⟩
  show (-((v : ℂ) ^ 2)) • (Y * 1 * Yᵀ) = (1 : Matrix (Fin N_g) (Fin N_g) ℂ) * Matrix.diagonal (fun i => (m i : ℂ)) * (1 : Matrix (Fin N_g) (Fin N_g) ℂ)ᵀ
  rw [Matrix.mul_one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]; ext i j; rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, Matrix.transpose_apply]; by_cases hi : i.1 < k
    · rw [hzero i hi, Finset.sum_eq_zero fun a _ => by simp [Y, show i.1 ≠ k + a.1 by omega], mul_zero]; simp
    · let a0 : Fin N_R := ⟨i.1 - k, by omega⟩
      rw [Finset.sum_eq_single a0 (fun a _ hne => by simp [Y, show i.1 ≠ k + a.1 from fun h => hne (Fin.ext (by dsimp [a0]; omega))]) (by simp)]
      have ha0 : i.1 = k + a0.1 := by dsimp [a0]; omega
      simp only [Y, Matrix.of_apply, ha0, ↓reduceIte]
      have hsq : ((Real.sqrt (m i) / v : ℝ) : ℂ) ^ 2 = (m i : ℂ) / (v : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (hnn i), Complex.ofReal_div, Complex.ofReal_pow]
      have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
      calc -((v : ℂ) ^ 2) * ((Complex.I * ((Real.sqrt (m i) / v : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt (m i) / v : ℝ) : ℂ)))
          = -((v : ℂ) ^ 2) * (Complex.I ^ 2 * ((Real.sqrt (m i) / v : ℝ) : ℂ) ^ 2) := by ring
        _ = (v : ℂ) ^ 2 * ((m i : ℂ) / (v : ℂ) ^ 2) := by rw [Complex.I_sq, hsq]; ring
        _ = (m i : ℂ) := by field_simp [hvC]
  · simp only [hij, ↓reduceIte, Matrix.transpose_apply]
    rw [Finset.sum_eq_zero fun a _ => by by_cases h1 : i.1 = k + a.1 <;> [simp [Y, h1, show j.1 ≠ k + a.1 from fun h2 => hij (Fin.ext (by omega))]; simp [Y, h1]], mul_zero]

/-- **Unconstrained Surjectivity (`N_g ≤ N_R`):** the open unit box `Ioo 0 1 ^ N_g` is realized. -/
theorem seesaw_unconstrained_surjective_Ioo {N_g N_R : ℕ} (h : N_g ≤ N_R) {v : ℝ} (hv : v ≠ 0) :
    (Set.univ.pi fun _ : Fin N_g => Set.Ioo (0 : ℝ) 1) ⊆ seesawMassReadout '' SeesawUnsortedDomain N_g N_R v :=
  fun m hm => exists_seesaw_realization_of_suffix hv m (fun i => (hm i (mem_univ i)).1.le) (fun _ hi => by omega)
/-- **Unconstrained Seesaw (`N_g ≤ N_R`):** `paramsOn = N_g`, `predictionsOn = 0`, positive volume. -/
theorem seesaw_unconstrained_paramsOn_eq {N_g N_R : ℕ} (h : N_g ≤ N_R) {v : ℝ} (hv : v ≠ 0) :
    paramsOn seesawMassReadout (SeesawUnsortedDomain N_g N_R v) = N_g ∧ predictionsOn seesawMassReadout (SeesawUnsortedDomain N_g N_R v) = 0 ∧
    volume (seesawMassReadout '' SeesawUnsortedDomain N_g N_R v) ≠ 0 := by
  have hNhds : seesawMassReadout '' SeesawUnsortedDomain N_g N_R v ∈ 𝓝 (fun _ => (1 / 2 : ℝ)) :=
    Filter.mem_of_superset ((isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).mem_nhds (x := fun _ => (1 / 2 : ℝ)) fun _ _ => ⟨by norm_num, by norm_num⟩) (seesaw_unconstrained_surjective_Ioo h hv)
  have hPar : paramsOn seesawMassReadout (SeesawUnsortedDomain N_g N_R v) = N_g := paramDim_eq_of_mem_nhds hNhds
  exact ⟨hPar, by unfold predictionsOn; omega, (Measure.measure_pos_of_mem_nhds (μ := volume) hNhds).ne'⟩
/-- **Exact Arbitrary-`(N_g, N_R)` Output-Side Predictivity Dichotomy (`seesaw_predictivity_dichotomy`):**
`paramsOn = min N_g N_R`, `predictionsOn = N_g - N_R`, and `volume = 0 ↔ N_R < N_g`. -/
theorem seesaw_predictivity_dichotomy (N_g N_R : ℕ) {v : ℝ} (hv : v ≠ 0) :
    paramsOn seesawMassReadout (SeesawSortedDomain N_g N_R v) = min N_g N_R ∧
    predictionsOn seesawMassReadout (SeesawSortedDomain N_g N_R v) = N_g - N_R ∧
    (volume (seesawMassReadout '' SeesawSortedDomain N_g N_R v) = 0 ↔ N_R < N_g) := by
  set r := min N_g N_R; set k := N_g - N_R
  let emb : (Fin r → ℝ) →L[ℝ] Obs N_g := ContinuousLinearMap.pi fun i : Fin N_g => if hi : i.1 < k then 0 else ContinuousLinearMap.proj ⟨i.1 - k, by omega⟩
  have hUp : paramsOn seesawMassReadout (SeesawSortedDomain N_g N_R v) ≤ r := by
    refine paramDim_le_of_sweptBy ⟨Unit, inferInstance, fun _ => univ, fun _ => emb, fun _ => emb.differentiableOn, ?_⟩
    rintro _ ⟨⟨Y, Minv, U, m⟩, ⟨⟨_, hnn, hTak⟩, hmono⟩, rfl⟩; refine mem_iUnion.2 ⟨(), fun a => m ⟨k + a.1, by omega⟩, mem_univ _, ?_⟩
    funext i; by_cases hi : i.1 < k
    · simp only [emb, ContinuousLinearMap.pi_apply, hi, ↓reduceDIte, zero_apply]; exact (seesaw_sorted_lightest_masses_zero v Y Minv U m hnn hmono hTak i hi).symm
    · simp only [emb, ContinuousLinearMap.pi_apply, hi, ↓reduceDIte, ContinuousLinearMap.proj_apply]; congr 1; exact Fin.ext (by dsimp; omega)
  let proj : Obs N_g →L[ℝ] Obs r := ContinuousLinearMap.pi fun a : Fin r => ContinuousLinearMap.proj ⟨k + a.1, by omega⟩
  have hSub : {x : Obs r | (∀ a, 0 ≤ x a) ∧ Monotone x} ⊆ proj '' (seesawMassReadout '' SeesawSortedDomain N_g N_R v) := by
    rintro x ⟨hnn, hmono⟩; let m : Obs N_g := emb x
    have hm_nn : ∀ i : Fin N_g, 0 ≤ m i := fun i => by by_cases hi : i.1 < k <;> [simp [m, emb, hi]; simpa [m, emb, hi] using hnn ⟨i.1 - k, by omega⟩]
    have hm_zero : ∀ i : Fin N_g, i.1 < k → m i = 0 := fun i hi => by simp [m, emb, hi]
    have hm_mono : Monotone m := fun i j hij => by
      by_cases hi : i.1 < k
      · rw [hm_zero i hi]; exact hm_nn j
      · have hj : ¬ j.1 < k := by have := Fin.le_def.mp hij; omega
        simpa [m, emb, hi, hj] using hmono (Fin.le_def.mpr (by have := Fin.le_def.mp hij; dsimp; omega))
    obtain ⟨p, hpU, hpm⟩ := exists_seesaw_realization_of_suffix hv m hm_nn hm_zero
    refine ⟨m, ⟨p, ⟨hpU, by change Monotone (seesawMassReadout p); rw [hpm]; exact hm_mono⟩, hpm⟩, ?_⟩
    funext a; simp only [proj, m, emb, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, show ¬ (k + a.1 < k) by omega, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
  have hLow : r ≤ paramsOn seesawMassReadout (SeesawSortedDomain N_g N_R v) :=
    calc r = paramDim (proj '' (seesawMassReadout '' SeesawSortedDomain N_g N_R v)) := (paramDim_eq_of_mem_nhds (Filter.mem_of_superset (sortedNonneg_mem_nhds r) hSub)).symm
      _ ≤ paramsOn seesawMassReadout (SeesawSortedDomain N_g N_R v) := paramDim_image_le _ proj.differentiable
  have hPar : paramsOn seesawMassReadout (SeesawSortedDomain N_g N_R v) = r := le_antisymm hUp hLow
  have hPred : predictionsOn seesawMassReadout (SeesawSortedDomain N_g N_R v) = N_g - N_R := by unfold predictionsOn; omega
  refine ⟨hPar, hPred, ⟨fun hvol => ?_, fun hlt => volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩⟩
  by_contra hge; have hge' : N_g ≤ N_R := Nat.le_of_not_lt hge
  have hSub' : {m : Obs N_g | (∀ i, 0 ≤ m i) ∧ Monotone m} ⊆ seesawMassReadout '' SeesawSortedDomain N_g N_R v := by
    rintro m ⟨hnn, hmono⟩; obtain ⟨p, hpU, hpm⟩ := exists_seesaw_realization_of_suffix (N_R := N_R) hv m hnn (fun _ hi => by omega)
    exact ⟨p, ⟨hpU, by change Monotone (seesawMassReadout p); rw [hpm]; exact hmono⟩, hpm⟩
  exact (Measure.measure_pos_of_mem_nhds (μ := volume) (Filter.mem_of_superset (sortedNonneg_mem_nhds N_g) hSub')).ne' hvol

/-! ### Exact IR-to-UV Weak-Basis Parameter Excess -/

def irLeptonParams (N_g N_R : ℕ) : ℕ := min N_g N_R * (2 * N_g - min N_g N_R + 1)
theorem ir_le_uv_seesaw_params (N_g N_R : ℕ) : irLeptonParams N_g N_R ≤ uvSeesawParams N_g N_R := by
  unfold irLeptonParams uvSeesawParams; set r := min N_g N_R
  have h1 : r * (2 * N_g - r + 1) ≤ r * (2 * N_g + 1) := Nat.mul_le_mul_left r (by omega)
  have h2 : r * (2 * N_g + 1) ≤ N_R * (2 * N_g + 1) := Nat.mul_le_mul_right _ (min_le_right _ _)
  have h3 : N_R * (2 * N_g + 1) = N_R + 2 * N_g * N_R := by ring
  omega
theorem uv_minus_ir_of_le (N_g N_R : ℕ) (h : N_R ≤ N_g) : uvSeesawParams N_g N_R - irLeptonParams N_g N_R = N_R ^ 2 := by
  unfold uvSeesawParams irLeptonParams; rw [min_eq_right h]
  have hEq : N_R * (2 * N_g - N_R + 1) + N_R ^ 2 = N_R + 2 * N_g * N_R := by zify [show N_R ≤ 2 * N_g by omega]; ring
  omega
theorem uv_minus_ir_of_ge (N_g N_R : ℕ) (h : N_g ≤ N_R) :
    irLeptonParams N_g N_R = N_g * (N_g + 1) ∧ uvSeesawParams N_g N_R - irLeptonParams N_g N_R = N_g * (2 * N_R - N_g - 1) + N_R := by
  unfold uvSeesawParams irLeptonParams; rw [min_eq_left h]
  have hIR : N_g * (2 * N_g - N_g + 1) = N_g * (N_g + 1) := by congr 1; omega
  refine ⟨hIR, ?_⟩; rw [hIR]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; cases N_g with
  | zero => simp
  | succ m =>
    have hEq : (m + 1) * (m + 1 + 1) + ((m + 1) * (2 * (m + 1 + d) - (m + 1) - 1) + (m + 1 + d)) = (m + 1 + d) + 2 * (m + 1) * (m + 1 + d) := by
      rw [show 2 * (m + 1 + d) - (m + 1) - 1 = m + 2 * d by omega]; ring
    exact Nat.sub_eq_of_eq_add (by linarith)
theorem uv_ir_excess_concrete :
    uvSeesawParams 3 3 - irLeptonParams 3 3 = 9 ∧ uvSeesawParams 3 2 - irLeptonParams 3 2 = 4 ∧
    uvSeesawParams 3 1 - irLeptonParams 3 1 = 1 ∧ uvSeesawParams 2 2 - irLeptonParams 2 2 = 4 := by decide

/-! ## 4. Master Theorem & Concrete Instantiations -/

/-- **Master Arbitrary-`(N_g, N_R)` Type-I Seesaw & Lepton Parameter Compiler Theorem.** -/
theorem lepton_seesaw_arbitrary_gen_compiler_master :
    (∀ N_g N_R, 1 ≤ N_R →
      Module.finrank ℝ (SeesawSpace N_g N_R) = 2 * N_g ^ 2 + 2 * N_g * N_R + N_R * (N_R + 1) ∧
      Module.finrank ℝ (SeesawFlavorLieAlg N_g N_R) = 2 * N_g ^ 2 + N_R ^ 2 ∧
      Module.finrank ℝ (LinearMap.ker (seesawLieAct (seesawGenericPoint N_g N_R))) = 0 ∧
      N_g + N_R + N_g * N_R + uvSeesawCPPhases N_g N_R = uvSeesawParams N_g N_R) ∧
    (∀ N_g, 1 ≤ N_g → Module.finrank ℝ (LinearMap.ker (diracLieAct (diracGenericPoint N_g))) = 1 ∧ kmMasses N_g + kmAngles N_g + kmCPPhases N_g = N_g ^ 2 + 1) ∧
    (∀ (N_g N_R : ℕ) (v : ℝ) (Y : Matrix (Fin N_g) (Fin N_R) ℂ) (M_inv : Matrix (Fin N_R) (Fin N_R) ℂ),
      (M_invᵀ = M_inv → (seesawMassMatrix v Y M_inv)ᵀ = seesawMassMatrix v Y M_inv) ∧
      Matrix.rank (seesawMassMatrix v Y M_inv) ≤ min N_g N_R ∧
      N_g - N_R ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (seesawMassMatrix v Y M_inv))) ∧
      (N_R < N_g → (seesawMassMatrix v Y M_inv).det = 0)) ∧
    (∀ (N_g N_R : ℕ) (v : ℝ), v ≠ 0 →
      paramsOn seesawMassReadout (SeesawSortedDomain N_g N_R v) = min N_g N_R ∧
      predictionsOn seesawMassReadout (SeesawSortedDomain N_g N_R v) = N_g - N_R ∧
      (volume (seesawMassReadout '' SeesawSortedDomain N_g N_R v) = 0 ↔ N_R < N_g)) ∧
    (∀ N_g N_R, irLeptonParams N_g N_R ≤ uvSeesawParams N_g N_R ∧
      (N_R ≤ N_g → uvSeesawParams N_g N_R - irLeptonParams N_g N_R = N_R ^ 2) ∧
      (N_g ≤ N_R → uvSeesawParams N_g N_R - irLeptonParams N_g N_R = N_g * (2 * N_R - N_g - 1) + N_R)) ∧
    (uvSeesawParams 3 3 = 21 ∧ uvSeesawParams 3 2 = 14 ∧ uvSeesawParams 3 1 = 7 ∧ uvSeesawParams 2 2 = 10 ∧
      uvSeesawParams 3 3 - irLeptonParams 3 3 = 9 ∧ uvSeesawParams 3 2 - irLeptonParams 3 2 = 4 ∧
      paramsOn seesawMassReadout (SeesawSortedDomain 3 3 246) = 3 ∧ predictionsOn seesawMassReadout (SeesawSortedDomain 3 3 246) = 0 ∧
      paramsOn seesawMassReadout (SeesawSortedDomain 3 2 246) = 2 ∧ predictionsOn seesawMassReadout (SeesawSortedDomain 3 2 246) = 1 ∧
      volume (seesawMassReadout '' SeesawSortedDomain 3 2 246) = 0 ∧
      paramsOn seesawMassReadout (SeesawSortedDomain 3 1 246) = 1 ∧ predictionsOn seesawMassReadout (SeesawSortedDomain 3 1 246) = 2 ∧
      paramsOn seesawMassReadout (SeesawSortedDomain 2 2 246) = 2 ∧ predictionsOn seesawMassReadout (SeesawSortedDomain 2 2 246) = 0) := by
  have h33 := seesaw_predictivity_dichotomy 3 3 (v := 246) (by norm_num); have h32 := seesaw_predictivity_dichotomy 3 2 (v := 246) (by norm_num)
  have h31 := seesaw_predictivity_dichotomy 3 1 (v := 246) (by norm_num); have h22 := seesaw_predictivity_dichotomy 2 2 (v := 246) (by norm_num)
  refine ⟨fun N_g N_R hR => ⟨finrank_seesawSpace N_g N_R, finrank_seesawFlavorLieAlg N_g N_R,
      seesaw_generic_stabilizer_finrank_zero N_g N_R hR, uv_seesaw_parameter_decomposition N_g N_R hR⟩,
    fun N_g hN => ⟨dirac_generic_stabilizer_finrank_one N_g hN, km_count_identity N_g hN⟩,
    fun N_g N_R v Y M_inv => ⟨fun hS => seesawMassMatrix_transpose v Y hS,
      seesawMassMatrix_rank_le_min v Y M_inv, seesaw_massless_neutrino_floor v Y M_inv, fun hlt => seesawMassMatrix_det_eq_zero_of_lt hlt v Y M_inv⟩,
    fun N_g N_R v hv => seesaw_predictivity_dichotomy N_g N_R hv,
    fun N_g N_R => ⟨ir_le_uv_seesaw_params N_g N_R, uv_minus_ir_of_le N_g N_R, fun h => (uv_minus_ir_of_ge N_g N_R h).2⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      h33.1, h33.2.1, h32.1, h32.2.1, h32.2.2.mpr (by decide), h31.1, h31.2.1, h22.1, h22.2.1⟩⟩

end
end EverythingIsALie.Foundations.Translators