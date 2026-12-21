/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Real.Irrational

/-!
# Fibonacci Modular Tensor Category (`Fib`) and Doubled Fibonacci SymTFT (`Z(Fib)`)

Constructs the non-group-theoretical Fibonacci modular tensor category `Fib` and its Drinfeld
center `Z(Fib) = Fib ⊠ Fib̄` from first principles:
1. Golden ratio `φ = (1 + √5)/2`, irrationality of `φ` and `D² = 1 + φ²`, and `ζ₁₀ = exp(iπ/5)`.
2. Fusion ring `FibObj = {1, τ}`, unitary `F`-matrix `F^{τττ}_τ`, and full pentagon across `2⁹`
   labellings.
3. Braiding `R^{ττ}_1 = exp(-4πi/5)`, `R^{ττ}_τ = exp(3πi/5)`, twist `θ_τ = exp(4πi/5)`,
   balancing, and both Mac Lane hexagon equations.
4. Ribbon-derived `S`, `T`, Gauss sum `c_- = 14/5`, `(ST)³ = exp(2πi(14/5)/8) S²`, Verlinde
   integrality, and non-existence of any bosonic Lagrangian boundary vector for chiral `Fib`.
5. Doubled Fibonacci SymTFT `Z(Fib) = Fib ⊠ Fib̄` with `(ST)³ = S²`, Verlinde integrality across
   all `4³ = 64` triples, and exact uniqueness of the single Lagrangian boundary `L = 1 ⊕ ττ̄`.
-/

namespace EverythingIsALie.Gauge.NonGroupMTC

open scoped Matrix

/-! ### 1. Golden Ratio `φ` and Primitive 10th Root of Unity `ζ₁₀ = exp(iπ/5)` -/

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
theorem phi_pos : 0 < phi := by unfold phi; linarith [sqrt5_pos]
theorem phi_ne_zero : phi ≠ 0 := phi_pos.ne'
theorem phi_ne_zero_C : (phi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr phi_ne_zero
theorem phi_gt_one : 1 < phi := by
  have h : (1 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold phi; linarith
theorem phi_sq : phi ^ 2 = phi + 1 := by unfold phi; nlinarith [sqrt5_sq]
theorem phi_sq_C : (phi : ℂ) ^ 2 = (phi : ℂ) + 1 := by exact_mod_cast phi_sq
theorem phi_inv : phi⁻¹ = phi - 1 := inv_eq_of_mul_eq_one_right (by linarith [phi_sq])
lemma sqrt_phi_sq : Real.sqrt phi ^ 2 = phi := Real.sq_sqrt phi_pos.le

theorem irrational_sqrt_five : Irrational (Real.sqrt 5) := by
  have h : ¬ IsSquare (5 : ℕ) := by
    rintro ⟨n, hn⟩; have hlt : n < 3 := by nlinarith
    interval_cases n <;> norm_num at hn
  simpa using irrational_sqrt_natCast_iff.mpr h

theorem phi_irrational : Irrational phi := by
  intro ⟨q, hq⟩; apply irrational_sqrt_five; refine ⟨2 * q - 1, ?_⟩
  push_cast; have hq' : (q : ℝ) = (1 + Real.sqrt 5) / 2 := hq; linarith

theorem fibTotalDimSq_irrational : Irrational (1 + phi ^ 2) := by
  intro ⟨q, hq⟩; apply phi_irrational; refine ⟨q - 2, ?_⟩; push_cast; linarith [phi_sq, hq]

/-- Primitive 10th root of unity `ζ₁₀ = exp(iπ/5)`. -/
noncomputable def zeta10 : ℂ := Complex.exp (Real.pi * Complex.I / 5)

lemma zeta10_ne_zero : zeta10 ≠ 0 := Complex.exp_ne_zero _
lemma zeta10_pow_five : zeta10 ^ 5 = -1 := by
  unfold zeta10; rw [← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (Real.pi * Complex.I / 5) = Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_pi_mul_I]
lemma zeta10_star : star zeta10 = zeta10⁻¹ := by
  unfold zeta10; rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1; simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
lemma zeta10_mul_star : zeta10 * star zeta10 = 1 := by rw [zeta10_star, mul_inv_cancel₀ zeta10_ne_zero]
lemma zeta10_re : zeta10.re = phi / 2 := by
  have h : (Real.pi * Complex.I / 5 : ℂ) = ((Real.pi / 5 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  unfold zeta10; rw [h, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_five]; unfold phi; ring
lemma zeta10_im : zeta10.im = Real.sin (Real.pi / 5) := by
  have h : (Real.pi * Complex.I / 5 : ℂ) = ((Real.pi / 5 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  unfold zeta10; rw [h, Complex.exp_ofReal_mul_I_im]
lemma zeta10_im_pos : 0 < zeta10.im := by
  rw [zeta10_im]; exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
theorem zeta10_add_inv : zeta10 + zeta10⁻¹ = (phi : ℂ) := by
  rw [← zeta10_star, Complex.star_def, Complex.add_conj, zeta10_re]; push_cast; ring
lemma zeta10_sq_eq : zeta10 ^ 2 = (phi : ℂ) * zeta10 - 1 := by
  have h' : zeta10 * (zeta10 + zeta10⁻¹) = zeta10 * (phi : ℂ) := congrArg (zeta10 * ·) zeta10_add_inv
  have hz := zeta10_ne_zero; field_simp at h'; linear_combination h'
lemma zeta10_pow_three_eq : zeta10 ^ 3 = (phi : ℂ) * zeta10 - (phi : ℂ) := by
  linear_combination (zeta10 + (phi : ℂ)) * zeta10_sq_eq + zeta10 * phi_sq_C
lemma zeta10_pow_four_eq : zeta10 ^ 4 = zeta10 - (phi : ℂ) := by
  linear_combination zeta10 * zeta10_pow_three_eq + (phi : ℂ) * zeta10_sq_eq + zeta10 * phi_sq_C
theorem zeta10_cyclotomic : zeta10 ^ 4 - zeta10 ^ 3 + zeta10 ^ 2 - zeta10 + 1 = 0 := by
  linear_combination zeta10_pow_four_eq - zeta10_pow_three_eq + zeta10_sq_eq

/-! ### 2. Fibonacci Fusion Ring (`FibObj`) and Unitary `F`-Symbols -/

/-- Simple objects of `Fib`: vacuum `1` and Fibonacci anyon `τ`. -/
inductive FibObj where | one | tau deriving DecidableEq, Repr
instance : Fintype FibObj where elems := {.one, .tau}; complete := by intro x; cases x <;> decide
lemma sum_fibObj {α : Type*} [AddCommMonoid α] (f : FibObj → α) : ∑ x : FibObj, f x = f .one + f .tau := by
  change ({.one, .tau} : Finset FibObj).sum f = f .one + f .tau; simp [Finset.sum_insert]

/-- Multiplicity-free fusion coefficients `N_{a,b}^c` of `Fib` (`τ ⊗ τ = 1 ⊕ τ`). -/
def fibN : FibObj → FibObj → FibObj → ℕ
  | .one, b, c => if b = c then 1 else 0 | a, .one, c => if a = c then 1 else 0 | .tau, .tau, _ => 1
theorem fibN_le_one (a b c : FibObj) : fibN a b c ≤ 1 := by revert a b c; decide
theorem fibN_comm (a b c : FibObj) : fibN a b c = fibN b a c := by revert a b c; decide
theorem fibN_assoc (a b c d : FibObj) :
    ∑ e : FibObj, fibN a b e * fibN e c d = ∑ f : FibObj, fibN b c f * fibN a f d := by revert a b c d; decide

/-- Quantum dimensions `d_1 = 1`, `d_τ = φ`, and total dimension `D_Fib = √(1 + φ²) = √(2 + φ)`. -/
noncomputable def fibDim : FibObj → ℝ | .one => 1 | .tau => phi
noncomputable def fibTotalDimSq : ℝ := 1 + phi ^ 2
noncomputable def fibTotalDim : ℝ := Real.sqrt fibTotalDimSq
lemma fibTotalDimSq_eq : fibTotalDimSq = 2 + phi := by unfold fibTotalDimSq; linarith [phi_sq]
lemma fibTotalDimSq_pos : 0 < fibTotalDimSq := by unfold fibTotalDimSq; positivity
lemma fibTotalDim_pos : 0 < fibTotalDim := Real.sqrt_pos.mpr fibTotalDimSq_pos
lemma fibTotalDim_ne_zero_C : (fibTotalDim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fibTotalDim_pos.ne'
lemma fibTotalDim_sq : fibTotalDim ^ 2 = fibTotalDimSq := Real.sq_sqrt fibTotalDimSq_pos.le
lemma fibTotalDim_sq_C : (fibTotalDim : ℂ) ^ 2 = (fibTotalDimSq : ℂ) := by exact_mod_cast fibTotalDim_sq
theorem fibDim_mul (a b : FibObj) : fibDim a * fibDim b = ∑ c : FibObj, (fibN a b c : ℝ) * fibDim c := by
  cases a <;> cases b <;> simp [fibDim, fibN, sum_fibObj]; linarith [phi_sq]
theorem sum_fibDim_sq : ∑ a : FibObj, fibDim a ^ 2 = fibTotalDimSq := by simp [sum_fibObj, fibDim, fibTotalDimSq]
theorem fib_non_group_theoretical :
    (¬ ∃ x : FibObj, ∀ c : FibObj, fibN .tau x c = if c = .one then 1 else 0) ∧
    Irrational (fibDim .tau) ∧ Irrational fibTotalDimSq := by
  refine ⟨?_, phi_irrational, fibTotalDimSq_irrational⟩
  rintro ⟨x, hx⟩; cases x with | one => have h := hx .one; simp [fibN] at h | tau => have h := hx .tau; simp [fibN] at h

/-- Admissibility and unitary real `F`-symbols `[F^{a,b,c}_d]_{e,f}` of `Fib`. -/
def fibAdmissible (a b c d e f : FibObj) : Prop :=
  fibN a b e = 1 ∧ fibN e c d = 1 ∧ fibN b c f = 1 ∧ fibN a f d = 1
instance (a b c d e f : FibObj) : Decidable (fibAdmissible a b c d e f) := by unfold fibAdmissible; infer_instance
noncomputable def fibF (a b c d e f : FibObj) : ℝ :=
  if fibAdmissible a b c d e f then
    match a, b, c, d, e, f with
    | .tau, .tau, .tau, .tau, .one, .one => phi⁻¹ | .tau, .tau, .tau, .tau, .one, .tau => (Real.sqrt phi)⁻¹
    | .tau, .tau, .tau, .tau, .tau, .one => (Real.sqrt phi)⁻¹ | .tau, .tau, .tau, .tau, .tau, .tau => -phi⁻¹
    | _, _, _, _, _, _ => 1
  else 0
lemma fibF_eq_zero_of_not_admissible {a b c d e f : FibObj} (h : ¬ fibAdmissible a b c d e f) :
    fibF a b c d e f = 0 := by simp [fibF, h]
theorem fibF_triangle_norm {a b c d e f : FibObj} (hadm : fibAdmissible a b c d e f)
    (htriv : a = .one ∨ b = .one ∨ c = .one) : fibF a b c d e f = 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp [fibF, hadm] at htriv ⊢

private lemma inv_sqrt_phi_mul : (Real.sqrt phi)⁻¹ * (Real.sqrt phi)⁻¹ = phi⁻¹ := by
  rw [← mul_inv, ← sq, sqrt_phi_sq]
private lemma fib_inv_mul_add_inv : phi⁻¹ * phi⁻¹ + phi⁻¹ = 1 := by rw [phi_inv]; nlinarith [phi_sq]
private lemma fib_inv_add_inv_mul : phi⁻¹ + phi⁻¹ * phi⁻¹ = 1 := by linarith [fib_inv_mul_add_inv]

/-- Row and column orthogonality / unitarity of the Fibonacci `F`-matrices. -/
theorem fibF_orthogonal_left (a b c d e₁ e₂ : FibObj) :
    ∑ f : FibObj, fibF a b c d e₁ f * fibF a b c d e₂ f =
      if e₁ = e₂ ∧ fibN a b e₁ = 1 ∧ fibN e₁ c d = 1 then 1 else 0 := by
  rw [sum_fibObj]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e₁ <;> cases e₂ <;>
    simp [fibF, fibAdmissible, fibN, inv_sqrt_phi_mul, fib_inv_mul_add_inv, fib_inv_add_inv_mul] <;> ring

theorem fibF_orthogonal_right (a b c d f₁ f₂ : FibObj) :
    ∑ e : FibObj, fibF a b c d e f₁ * fibF a b c d e f₂ =
      if f₁ = f₂ ∧ fibN b c f₁ = 1 ∧ fibN a f₁ d = 1 then 1 else 0 := by
  rw [sum_fibObj]
  cases a <;> cases b <;> cases c <;> cases d <;> cases f₁ <;> cases f₂ <;>
    simp [fibF, fibAdmissible, fibN, inv_sqrt_phi_mul, fib_inv_mul_add_inv, fib_inv_add_inv_mul] <;> ring

private lemma fib_pent_identities :
    (phi⁻¹ * (Real.sqrt phi)⁻¹ + (Real.sqrt phi)⁻¹ * (-phi⁻¹) * (-phi⁻¹) = (Real.sqrt phi)⁻¹) ∧
    (phi⁻¹ + -(phi⁻¹ * phi⁻¹ * phi⁻¹) = phi⁻¹ * phi⁻¹) ∧
    (phi⁻¹ * phi⁻¹ + (Real.sqrt phi)⁻¹ * (-phi⁻¹) * (Real.sqrt phi)⁻¹ = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (phi⁻¹ + phi⁻¹ * phi⁻¹) * (Real.sqrt phi)⁻¹ = 1 * (Real.sqrt phi)⁻¹ := by rw [fib_inv_add_inv_mul]
    linarith
  · have h : phi⁻¹ * (phi⁻¹ * phi⁻¹ + phi⁻¹) = phi⁻¹ * 1 := by rw [fib_inv_mul_add_inv]
    linarith
  · calc phi⁻¹ * phi⁻¹ + (Real.sqrt phi)⁻¹ * (-phi⁻¹) * (Real.sqrt phi)⁻¹
        = phi⁻¹ * phi⁻¹ - ((Real.sqrt phi)⁻¹ * (Real.sqrt phi)⁻¹) * phi⁻¹ := by ring
      _ = 0 := by rw [inv_sqrt_phi_mul]; ring

/-- **Full Pentagon Theorem for `Fib`** across all `2⁹ = 512` labellings (`2⁵ = 32` external 5-tuples). -/
theorem fib_pentagon (a b c d e f g k l : FibObj) :
    fibF f c d e g l * fibF a b l e f k =
      ∑ h : FibObj, fibF a b c g f h * fibF a h d e g k * fibF b c d k h l := by
  by_cases hext :
      fibN a b f = 1 ∧ fibN f c g = 1 ∧ fibN g d e = 1 ∧
      fibN c d l = 1 ∧ fibN b l k = 1 ∧ fibN a k e = 1
  · rcases hext with ⟨h1, h2, h3, h4, h5, h6⟩; have ⟨hp1, hp2, hp3⟩ := fib_pent_identities
    cases a <;> cases b <;> cases c <;> cases d
    case tau.tau.tau.tau =>
      cases e <;> cases f <;> cases g <;> cases k <;> cases l <;>
        simp [sum_fibObj, fibF, fibAdmissible, fibN, inv_sqrt_phi_mul,
          fib_inv_mul_add_inv, fib_inv_add_inv_mul] at h1 h2 h3 h4 h5 h6 ⊢ <;>
        first | ring1 | linarith
    all_goals
      cases e <;> cases f <;> cases g <;> cases k <;> cases l <;>
        simp [sum_fibObj, fibF, fibAdmissible, fibN] at h1 h2 h3 h4 h5 h6 ⊢
  · rw [show fibF f c d e g l * fibF a b l e f k = 0 from by
      by_cases h1 : fibAdmissible f c d e g l
      · by_cases h2 : fibAdmissible a b l e f k
        · exact absurd ⟨h2.1, h1.1, h1.2.1, h1.2.2.1, h2.2.2.1, h2.2.2.2⟩ hext
        · rw [fibF_eq_zero_of_not_admissible h2, mul_zero]
      · rw [fibF_eq_zero_of_not_admissible h1, zero_mul], Finset.sum_eq_zero fun h _ => by
      by_cases h1 : fibAdmissible a b c g f h
      · by_cases h2 : fibAdmissible a h d e g k
        · by_cases h3 : fibAdmissible b c d k h l
          · exact absurd ⟨h1.1, h1.2.1, h2.2.1, h3.2.2.1, h3.2.2.2, h2.2.2.2⟩ hext
          · rw [fibF_eq_zero_of_not_admissible h3, mul_zero]
        · rw [fibF_eq_zero_of_not_admissible h2, mul_zero, zero_mul]
      · rw [fibF_eq_zero_of_not_admissible h1, zero_mul, zero_mul]]

/-! ### 3. `R`-Symbols, Ribbon Twists, Balancing, and Both Hexagon Equations -/

noncomputable def fibR (a b c : FibObj) : ℂ :=
  if fibN a b c = 1 then match a, b, c with
    | .tau, .tau, .one => Complex.exp (-4 * Real.pi * Complex.I / 5)
    | .tau, .tau, .tau => Complex.exp (3 * Real.pi * Complex.I / 5)
    | _, _, _ => 1
  else 0
noncomputable def fibTwist : FibObj → ℂ | .one => 1 | .tau => Complex.exp (4 * Real.pi * Complex.I / 5)
lemma fibR_tau_tau_one : fibR .tau .tau .one = -zeta10 := by
  simp only [fibR, fibN, ↓reduceIte]; unfold zeta10
  have harg : (-4 * Real.pi * Complex.I / 5 : ℂ) = Real.pi * Complex.I / 5 - Real.pi * Complex.I := by ring
  rw [harg, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
lemma fibR_tau_tau_tau : fibR .tau .tau .tau = zeta10 ^ 3 := by
  simp only [fibR, fibN, ↓reduceIte]; unfold zeta10; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
lemma fibTwist_tau : fibTwist .tau = zeta10 ^ 4 := by
  simp only [fibTwist]; unfold zeta10; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
lemma fibTwist_tau_ne_one : fibTwist .tau ≠ 1 := by
  rw [fibTwist_tau, zeta10_pow_four_eq]
  intro h; have him := congrArg Complex.im h; simp at him; linarith [zeta10_im_pos]

/-- Unitarity and ribbon balancing `R^{a,b}_c R^{b,a}_c = θ_c / (θ_a θ_b)` of `Fib`. -/
theorem fibR_unitary (a b c : FibObj) (h : fibN a b c = 1) :
    fibR a b c * star (fibR a b c) = 1 := by
  cases a <;> cases b <;> cases c <;> simp only [fibN] at h <;> try contradiction
  all_goals first
    | (simp [fibR, fibN]; done)
    | rw [fibR_tau_tau_one, star_neg, neg_mul_neg, zeta10_mul_star]
    | rw [fibR_tau_tau_tau, star_pow, ← mul_pow, zeta10_mul_star, one_pow]

theorem fib_balancing (a b c : FibObj) (h : fibN a b c = 1) :
    fibR a b c * fibR b a c = fibTwist c / (fibTwist a * fibTwist b) := by
  have hpow : zeta10 ^ 10 = 1 := by calc zeta10 ^ 10 = (zeta10 ^ 5) ^ 2 := by ring
                                      _ = 1 := by rw [zeta10_pow_five]; ring
  have hz4 : zeta10 ^ 4 ≠ 0 := pow_ne_zero 4 zeta10_ne_zero
  cases a <;> cases b <;> cases c <;> simp only [fibN] at h <;> try contradiction
  all_goals first
    | (simp [fibR, fibN, fibTwist]; done)
    | (rw [fibR_tau_tau_one, fibTwist, fibTwist_tau, eq_div_iff (mul_ne_zero hz4 hz4)]; linear_combination hpow)
    | (rw [fibR_tau_tau_tau, fibTwist_tau, eq_div_iff (mul_ne_zero hz4 hz4)]; linear_combination zeta10 ^ 4 * hpow)

private lemma fib_hex_identities :
    (zeta10 ^ 6 = -zeta10) ∧
    ((-zeta10) * (phi⁻¹ : ℂ) * (-zeta10) =
      (phi⁻¹ : ℂ) * 1 * (phi⁻¹ : ℂ) + ((Real.sqrt phi)⁻¹ : ℂ) * zeta10 ^ 3 * ((Real.sqrt phi)⁻¹ : ℂ)) ∧
    ((-zeta10) * ((Real.sqrt phi)⁻¹ : ℂ) * zeta10 ^ 3 =
      (phi⁻¹ : ℂ) * 1 * ((Real.sqrt phi)⁻¹ : ℂ) + ((Real.sqrt phi)⁻¹ : ℂ) * zeta10 ^ 3 * (-(phi⁻¹ : ℂ))) ∧
    (zeta10 ^ 3 * (-(phi⁻¹ : ℂ)) * zeta10 ^ 3 =
      ((Real.sqrt phi)⁻¹ : ℂ) * 1 * ((Real.sqrt phi)⁻¹ : ℂ) + (-(phi⁻¹ : ℂ)) * zeta10 ^ 3 * (-(phi⁻¹ : ℂ))) := by
  have hz6 : zeta10 ^ 6 = -zeta10 := by
    calc zeta10 ^ 6 = zeta10 ^ 5 * zeta10 := by ring
      _ = -zeta10 := by rw [zeta10_pow_five]; ring
  have hinv : (phi : ℂ)⁻¹ = (phi : ℂ) - 1 := by exact_mod_cast phi_inv
  have hsq : ((Real.sqrt phi : ℂ)⁻¹) * ((Real.sqrt phi : ℂ)⁻¹) = (phi : ℂ)⁻¹ := by
    exact_mod_cast inv_sqrt_phi_mul
  refine ⟨hz6, ?_, ?_, ?_⟩
  · calc (-zeta10) * (phi⁻¹ : ℂ) * (-zeta10) = ((phi : ℂ) - 1) * ((phi : ℂ) * zeta10 - 1) := by
          rw [← hinv, ← zeta10_sq_eq]; ring
      _ = (phi : ℂ)⁻¹ ^ 2 + (phi : ℂ)⁻¹ * zeta10 ^ 3 := by rw [hinv, zeta10_pow_three_eq]; ring
      _ = _ := by rw [← hsq]; ring
  · have hcore : -zeta10 ^ 4 = (phi : ℂ)⁻¹ - (phi : ℂ)⁻¹ * zeta10 ^ 3 := by
      rw [zeta10_pow_four_eq, zeta10_pow_three_eq, hinv]; linear_combination (zeta10 - 1) * phi_sq_C
    calc (-zeta10) * ((Real.sqrt phi)⁻¹ : ℂ) * zeta10 ^ 3 = (-zeta10 ^ 4) * ((Real.sqrt phi)⁻¹ : ℂ) := by ring
      _ = _ := by rw [hcore]; ring
  · calc zeta10 ^ 3 * (-(phi⁻¹ : ℂ)) * zeta10 ^ 3 = ((phi : ℂ) - 1) * zeta10 := by
          rw [← hinv]; linear_combination -(phi : ℂ)⁻¹ * hz6
      _ = ((phi : ℂ) - 1) + ((phi : ℂ) - 1) ^ 2 * ((phi : ℂ) * zeta10 - (phi : ℂ)) := by
          linear_combination ((phi : ℂ) - 1) * (1 - zeta10) * phi_sq_C
      _ = (phi : ℂ)⁻¹ + (phi : ℂ)⁻¹ ^ 2 * zeta10 ^ 3 := by rw [← hinv, ← zeta10_pow_three_eq]
      _ = _ := by rw [← hsq]; ring

/-- **First Mac Lane Hexagon Equation for `Fib`** across all `2⁶ = 64` labellings. -/
theorem fib_hexagon1 (a b c d e g : FibObj) :
    fibR a b e * (fibF b a c d e g : ℂ) * fibR a c g =
      ∑ f : FibObj, (fibF a b c d e f : ℂ) * fibR a f d * (fibF b c a d f g : ℂ) := by
  have ⟨hz6, h00, h01, h11⟩ := fib_hex_identities
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;>
    simp only [sum_fibObj, fibR_tau_tau_one, fibR_tau_tau_tau] <;>
    simp only [fibF, fibAdmissible, fibN, fibR, ↓reduceIte, reduceCtorEq,
      Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_inv,
      mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, and_self, and_true, and_false] <;>
    first | rfl | ring1 | linear_combination hz6 | linear_combination h00 | linear_combination h01 | linear_combination h11

/-- **Second Mac Lane Hexagon Equation for `Fib`** across all `2⁶ = 64` labellings. -/
theorem fib_hexagon2 (a b c d f g : FibObj) :
    fibR b c f * star (fibF a c b d g f : ℂ) * fibR a c g =
      ∑ e : FibObj, star (fibF a b c d e f : ℂ) * fibR e c d * star (fibF c a b d g e : ℂ) := by
  have ⟨hz6, h00, h01, h11⟩ := fib_hex_identities
  have hreal : ∀ x y z w u v, star (fibF x y z w u v : ℂ) = (fibF x y z w u v : ℂ) :=
    fun _ _ _ _ _ _ => Complex.conj_ofReal _
  simp_rw [hreal]
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;>
    simp only [sum_fibObj, fibR_tau_tau_one, fibR_tau_tau_tau] <;>
    simp only [fibF, fibAdmissible, fibN, fibR, ↓reduceIte, reduceCtorEq,
      Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_inv,
      mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, and_self, and_true, and_false] <;>
    first | rfl | ring1 | linear_combination hz6 | linear_combination h00 | linear_combination h01 | linear_combination h11

/-! ### 4. Modular `S`, `T`, Chiral Central Charge `c_- = 14/5`, Verlinde, & No Boundary -/

/-- Modular `S`-matrix (from ribbon formula) and `T`-matrix `diag(1, exp(4πi/5))` of `Fib`. -/
noncomputable def fibS : Matrix FibObj FibObj ℂ := Matrix.of fun a b =>
  (1 / (fibTotalDim : ℂ)) * ∑ c : FibObj, (fibN a b c : ℂ) * (fibDim c : ℂ) * (fibTwist c / (fibTwist a * fibTwist b))
noncomputable def fibT : Matrix FibObj FibObj ℂ := Matrix.diagonal fibTwist

/-- Exact evaluation `S = (1 / √(2 + φ)) !![1, φ; φ, -1]` from the ribbon definition. -/
theorem fibS_eval (a b : FibObj) :
    fibS a b = (1 / (fibTotalDim : ℂ)) *
      match a, b with
      | .one, .one => 1 | .one, .tau => (phi : ℂ) | .tau, .one => (phi : ℂ) | .tau, .tau => -1 := by
  unfold fibS; simp only [Matrix.of_apply, sum_fibObj]; congr 1
  cases a <;> cases b
  case tau.tau =>
    rw [fibTwist_tau]; simp only [fibN, Nat.cast_one, one_mul, fibDim, Complex.ofReal_one, fibTwist]
    have hz4 : zeta10 ^ 4 ≠ 0 := pow_ne_zero 4 zeta10_ne_zero
    have hz8 : zeta10 ^ 4 * zeta10 ^ 4 = -zeta10 ^ 3 := by linear_combination zeta10 ^ 3 * zeta10_pow_five
    have hnum : (1 : ℂ) + (phi : ℂ) * zeta10 ^ 4 = -(zeta10 ^ 4 * zeta10 ^ 4) := by
      rw [hz8, zeta10_pow_four_eq, zeta10_pow_three_eq]; linear_combination -phi_sq_C
    rw [← mul_div_assoc, ← add_div, div_eq_iff (mul_ne_zero hz4 hz4)]; linear_combination hnum
  all_goals simp [fibN, fibDim, fibTwist]

theorem fibS_symm : fibS.transpose = fibS := by
  ext a b; cases a <;> cases b <;> simp [Matrix.transpose_apply, fibS_eval]
theorem fibS_star_eq (a b : FibObj) : star (fibS a b) = fibS a b := by
  rw [fibS_eval]; cases a <;> cases b <;> simp [Complex.conj_ofReal]
theorem fibS_sq : fibS * fibS = 1 := by
  ext a b; rw [Matrix.mul_apply, sum_fibObj]; simp only [fibS_eval, Matrix.one_apply]
  have hDne := fibTotalDim_ne_zero_C
  have hD : (fibTotalDim : ℂ) ^ 2 = 1 + (phi : ℂ) ^ 2 := by
    rw [fibTotalDim_sq_C]; unfold fibTotalDimSq; push_cast; ring
  cases a <;> cases b <;> simp only [↓reduceIte, reduceCtorEq] <;> field_simp <;>
    first | ring1 | linear_combination -hD
theorem fibS_unitary : fibS.conjTranspose * fibS = 1 := by
  have hconj : fibS.conjTranspose = fibS := by
    ext a b; cases a <;> cases b <;> simp [Matrix.conjTranspose_apply, fibS_eval]
  rw [hconj, fibS_sq]

lemma fib_central_charge_phase :
    Complex.exp (2 * Real.pi * Complex.I * (14 / 5 : ℂ) / 8) = Complex.I * zeta10 := by
  unfold zeta10
  have harg : (2 * Real.pi * Complex.I * (14 / 5 : ℂ) / 8 : ℂ) =
      Real.pi * Complex.I / 2 + Real.pi * Complex.I / 5 := by ring
  rw [harg, Complex.exp_add]
  have hi : Complex.exp (Real.pi * Complex.I / 2) = Complex.I := by
    have h2 : (Real.pi * Complex.I / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h2, Complex.exp_mul_I]; simp
  rw [hi]

private lemma sin_pi_div_five_eq : Real.sin (Real.pi / 5) = Real.sqrt (3 - phi) / 2 := by
  have hsin_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos : 2 * Real.cos (Real.pi / 5) = phi := by rw [Real.cos_pi_div_five]; unfold phi; ring
  have hsq : (2 * Real.sin (Real.pi / 5)) ^ 2 = 3 - phi := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / 5); nlinarith [phi_sq, hcos, h1]
  have h2sin : 2 * Real.sin (Real.pi / 5) = Real.sqrt (3 - phi) := by rw [← hsq, Real.sqrt_sq (by linarith)]
  linarith

/-- Exact Gauss sum `τ_+ = ∑_a d_a² θ_a = D · exp(2πi · (14/5) / 8)` (`c_- = 14/5`). -/
theorem fib_gauss_sum :
    ∑ a : FibObj, (fibDim a : ℂ) ^ 2 * fibTwist a =
      (fibTotalDim : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (14 / 5 : ℂ) / 8) := by
  rw [sum_fibObj, fib_central_charge_phase]
  change (1 : ℂ) ^ 2 * 1 + (phi : ℂ) ^ 2 * fibTwist .tau = (fibTotalDim : ℂ) * (Complex.I * zeta10)
  rw [fibTwist_tau, zeta10_pow_four_eq]
  have hlhs : (1 : ℂ) ^ 2 * 1 + (phi : ℂ) ^ 2 * (zeta10 - (phi : ℂ)) =
      ((phi : ℂ) + 1) * zeta10 - 2 * (phi : ℂ) := by linear_combination (zeta10 - (phi : ℂ) - 1) * phi_sq_C
  rw [hlhs]
  have h3phi : 0 ≤ 3 - phi := by unfold phi; nlinarith [sqrt5_sq, sqrt5_pos]
  have hre : fibTotalDim * Real.sqrt (3 - phi) = Real.sqrt 5 := by
    unfold fibTotalDim; rw [fibTotalDimSq_eq, ← Real.sqrt_mul (by linarith [phi_pos]),
      show (2 + phi) * (3 - phi) = 5 by nlinarith [phi_sq]]
  have him : (phi + 1) * Real.sqrt (3 - phi) = fibTotalDim * phi := by
    have hsq : ((phi + 1) * Real.sqrt (3 - phi)) ^ 2 = (fibTotalDim * phi) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h3phi, fibTotalDim_sq, fibTotalDimSq_eq]; nlinarith [phi_sq]
    have hphi := phi_pos; have hD := fibTotalDim_pos
    have hl : 0 ≤ (phi + 1) * Real.sqrt (3 - phi) := by positivity
    have hr : 0 ≤ fibTotalDim * phi := by positivity
    nlinarith [sq_nonneg ((phi + 1) * Real.sqrt (3 - phi) - fibTotalDim * phi)]
  have h5 : 2 * phi - 1 = Real.sqrt 5 := by unfold phi; ring
  apply Complex.ext
  · simp [zeta10_re, zeta10_im, sin_pi_div_five_eq]; nlinarith [phi_sq, hre, h5]
  · simp [zeta10_re, zeta10_im, sin_pi_div_five_eq]; linarith [him]

private lemma fibST_apply (a b : FibObj) :
    (fibS * fibT) a b = (1 / (fibTotalDim : ℂ)) *
      match a, b with
      | .one, .one => 1 | .one, .tau => (phi : ℂ) * zeta10 ^ 4
      | .tau, .one => (phi : ℂ) | .tau, .tau => -zeta10 ^ 4 := by
  rw [Matrix.mul_apply, sum_fibObj]
  cases a <;> cases b <;>
    simp only [fibT, Matrix.diagonal_apply, ↓reduceIte, reduceCtorEq, mul_zero, add_zero, zero_add,
      fibS_eval, fibTwist_tau] <;> (try simp only [fibTwist]) <;> ring

/-- Projective modular relation `(S T)³ = exp(2πi · (14/5) / 8) · S²` (`c_- = 14/5`) for `Fib`. -/
theorem fib_modular_ST3 :
    (fibS * fibT) ^ 3 = Complex.exp (2 * Real.pi * Complex.I * (14 / 5 : ℂ) / 8) • (fibS * fibS) := by
  set A := fibS * fibT; set trA : ℂ := (1 - zeta10 ^ 4) / (fibTotalDim : ℂ); set detA : ℂ := -zeta10 ^ 4
  have hDne := fibTotalDim_ne_zero_C
  have hD : (fibTotalDim : ℂ) ^ 2 = 1 + (phi : ℂ) ^ 2 := by rw [fibTotalDim_sq_C]; unfold fibTotalDimSq; push_cast; ring
  have hz8 : zeta10 ^ 4 * zeta10 ^ 4 = -zeta10 ^ 3 := by linear_combination zeta10 ^ 3 * zeta10_pow_five
  have hCH : A * A = trA • A - detA • (1 : Matrix FibObj FibObj ℂ) := by
    ext a b; rw [Matrix.mul_apply, sum_fibObj]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, A, fibST_apply, trA, detA]
    cases a <;> cases b <;> simp only [↓reduceIte, reduceCtorEq, mul_one, mul_zero] <;> field_simp <;>
      first | ring1 | linear_combination -zeta10 ^ 4 * hD
  have htr2 : trA ^ 2 = detA := by
    simp only [trA, detA]; field_simp; rw [hD]
    have h0 : 1 + ((phi : ℂ) ^ 2 - 1) * zeta10 ^ 4 + zeta10 ^ 4 * zeta10 ^ 4 = 0 := by
      rw [hz8, zeta10_pow_four_eq, zeta10_pow_three_eq]; linear_combination (zeta10 - (phi : ℂ) - 1) * phi_sq_C
    linear_combination h0
  have hphase : -(trA * detA) = Complex.I * zeta10 := by
    have hgauss := fib_gauss_sum; rw [sum_fibObj, fib_central_charge_phase] at hgauss
    change (1 : ℂ) ^ 2 * 1 + (phi : ℂ) ^ 2 * fibTwist .tau = (fibTotalDim : ℂ) * (Complex.I * zeta10) at hgauss
    rw [fibTwist_tau] at hgauss; simp only [trA, detA]; field_simp
    calc zeta10 ^ 4 * (1 - zeta10 ^ 4) = zeta10 ^ 4 + zeta10 ^ 3 := by linear_combination -hz8
      _ = 1 ^ 2 * 1 + (phi : ℂ) ^ 2 * zeta10 ^ 4 := by
          rw [zeta10_pow_four_eq, zeta10_pow_three_eq]; linear_combination -(zeta10 - (phi : ℂ) - 1) * phi_sq_C
      _ = zeta10 * (fibTotalDim : ℂ) * Complex.I := by linear_combination hgauss
  rw [fibS_sq, fib_central_charge_phase]
  calc A ^ 3 = (trA • A - detA • 1) * A := by rw [pow_succ, pow_two, hCH]
    _ = trA • (trA • A - detA • 1) - detA • A := by simp [Matrix.sub_mul, hCH]
    _ = (trA ^ 2 - detA) • A + (-(trA * detA)) • (1 : Matrix FibObj FibObj ℂ) := by ext a b; simp [smul_eq_mul]; ring
    _ = (Complex.I * zeta10) • 1 := by rw [htr2, sub_self, zero_smul, zero_add, hphase]

/-- **Verlinde Formula and Integrality for `Fib`** across all `2³ = 8` fusion triples. -/
theorem fib_verlinde (a b c : FibObj) :
    ∑ x : FibObj, fibS a x * fibS b x * star (fibS c x) / fibS .one x = (fibN a b c : ℂ) := by
  have hDne := fibTotalDim_ne_zero_C; have hphne := phi_ne_zero_C
  have hD : (fibTotalDim : ℂ) ^ 2 = (phi : ℂ) + 2 := by rw [fibTotalDim_sq_C, fibTotalDimSq_eq]; push_cast; ring
  rw [sum_fibObj]; simp_rw [fibS_star_eq]; simp only [fibS_eval, fibN]
  cases a <;> cases b <;> cases c <;>
    simp only [↓reduceIte, reduceCtorEq, Nat.cast_one, Nat.cast_zero] <;> field_simp <;>
    first | ring1 | (rw [hD]; linear_combination phi_sq_C) | (rw [hD]; linear_combination ((phi : ℂ) ^ 2 + (phi : ℂ) + 1) * phi_sq_C)

/-- A bosonic modular-invariant Lagrangian boundary vector of `Fib`. -/
def IsLagrangianVectorFib (v : FibObj → ℕ) : Prop :=
  v .one = 1 ∧ (∀ a : FibObj, 0 < v a → fibTwist a = 1) ∧
  (∀ a : FibObj, ∑ b : FibObj, fibS a b * (v b : ℂ) = (v a : ℂ)) ∧
  ∑ a : FibObj, (v a : ℝ) * fibDim a = fibTotalDim

/-- Chiral `Fib` admits **no** bosonic Lagrangian boundary vector (`c_- = 14/5 ≠ 0 mod 8`). -/
theorem fib_no_lagrangian : ¬ ∃ v : FibObj → ℕ, IsLagrangianVectorFib v := by
  rintro ⟨v, hv1, hbos, _, hdim⟩
  have hvtau : v .tau = 0 := by by_contra hne; exact fibTwist_tau_ne_one (hbos .tau (Nat.pos_of_ne_zero hne))
  rw [sum_fibObj, hv1, hvtau] at hdim
  simp only [fibDim, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at hdim
  have hsq : (1 : ℝ) ^ 2 = fibTotalDim ^ 2 := congrArg (· ^ 2) hdim
  rw [fibTotalDim_sq, fibTotalDimSq_eq] at hsq; linarith [phi_gt_one]

/-! ### 5. Doubled Fibonacci SymTFT `Z(Fib) = Fib ⊠ Fib̄` -/

abbrev DFibObj := FibObj × FibObj
theorem card_dfibObj : Fintype.card DFibObj = 4 := by decide
def dfibN (a b c : DFibObj) : ℕ := fibN a.1 b.1 c.1 * fibN a.2 b.2 c.2
noncomputable def dfibDim (a : DFibObj) : ℝ := fibDim a.1 * fibDim a.2
noncomputable def dfibTotalDim : ℝ := fibTotalDimSq
noncomputable def dfibTwist (a : DFibObj) : ℂ := fibTwist a.1 * star (fibTwist a.2)
theorem sum_dfibDim_sq : ∑ a : DFibObj, dfibDim a ^ 2 = dfibTotalDim ^ 2 := by
  rw [Fintype.sum_prod_type, sum_fibObj, sum_fibObj, sum_fibObj]; simp only [dfibDim, fibDim, dfibTotalDim, fibTotalDimSq]; ring

def fibKron (A B : Matrix FibObj FibObj ℂ) : Matrix DFibObj DFibObj ℂ := Matrix.of fun x y => A x.1 y.1 * B x.2 y.2
private lemma fibKron_mul (A₁ B₁ A₂ B₂ : Matrix FibObj FibObj ℂ) :
    fibKron A₁ B₁ * fibKron A₂ B₂ = fibKron (A₁ * A₂) (B₁ * B₂) := by
  ext x y; simp only [Matrix.mul_apply, fibKron, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
private lemma fibKron_one : fibKron (1 : Matrix FibObj FibObj ℂ) 1 = 1 := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp only [fibKron, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]

noncomputable def dfibS : Matrix DFibObj DFibObj ℂ := fibKron fibS (fibS.map star)
noncomputable def dfibT : Matrix DFibObj DFibObj ℂ := Matrix.diagonal dfibTwist
private lemma dfibS_eq_kron : dfibS = fibKron fibS fibS := by
  ext x y; simp only [dfibS, fibKron, Matrix.of_apply, Matrix.map_apply]; rw [fibS_star_eq]
private lemma dfibT_eq_kron : dfibT = fibKron fibT (fibT.map star) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [dfibT, fibKron, Matrix.of_apply, Matrix.diagonal_apply, Matrix.map_apply, fibT, dfibTwist, Prod.mk.injEq]
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]

theorem dfibS_symm : dfibS.transpose = dfibS := by
  rw [dfibS_eq_kron]; ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp only [Matrix.transpose_apply, fibKron, Matrix.of_apply]
  have h1 := congrFun (congrFun fibS_symm a₁) b₁; have h2 := congrFun (congrFun fibS_symm a₂) b₂
  simp only [Matrix.transpose_apply] at h1 h2; rw [h1, h2]
theorem dfibS_sq : dfibS * dfibS = 1 := by rw [dfibS_eq_kron, fibKron_mul, fibS_sq, fibKron_one]
theorem dfibS_unitary : dfibS.conjTranspose * dfibS = 1 := by
  have hconj : dfibS.conjTranspose = dfibS := by
    rw [dfibS_eq_kron]; ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.conjTranspose_apply, fibKron, Matrix.of_apply, star_mul', fibS_star_eq]
    have h1 := congrFun (congrFun fibS_symm a₁) b₁; have h2 := congrFun (congrFun fibS_symm a₂) b₂
    simp only [Matrix.transpose_apply] at h1 h2; rw [h1, h2]
  rw [hconj, dfibS_sq]

private lemma i_zeta10_mul_star : (Complex.I * zeta10) * star (Complex.I * zeta10) = 1 := by
  rw [star_mul', Complex.star_def, Complex.conj_I]; have hs : (starRingEnd ℂ) zeta10 = star zeta10 := rfl; rw [hs]
  calc Complex.I * zeta10 * (-Complex.I * star zeta10) = (-(Complex.I * Complex.I)) * (zeta10 * star zeta10) := by ring
    _ = 1 := by rw [Complex.I_mul_I, zeta10_mul_star]; ring

/-- Exact Gauss sum `∑_a d_a² θ_a = D_{Z(Fib)}` (`c_- = 0`) for `Z(Fib)`. -/
theorem dfib_gauss_sum : ∑ a : DFibObj, (dfibDim a : ℂ) ^ 2 * dfibTwist a = (dfibTotalDim : ℂ) := by
  have hfactor : ∑ a : DFibObj, (dfibDim a : ℂ) ^ 2 * dfibTwist a =
      (∑ x : FibObj, (fibDim x : ℂ) ^ 2 * fibTwist x) * star (∑ y : FibObj, (fibDim y : ℂ) ^ 2 * fibTwist y) := by
    simp only [dfibDim, dfibTwist, Complex.ofReal_mul, mul_pow, Fintype.sum_prod_type,
      star_sum, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hfactor, fib_gauss_sum, fib_central_charge_phase, star_mul', show star (fibTotalDim : ℂ) = (fibTotalDim : ℂ) from Complex.conj_ofReal _]
  calc (fibTotalDim : ℂ) * (Complex.I * zeta10) * ((fibTotalDim : ℂ) * star (Complex.I * zeta10))
      = (fibTotalDim : ℂ) ^ 2 * ((Complex.I * zeta10) * star (Complex.I * zeta10)) := by ring
    _ = (dfibTotalDim : ℂ) := by rw [fibTotalDim_sq_C, i_zeta10_mul_star]; unfold dfibTotalDim; ring

/-- Exact non-anomalous `SL(2, ℤ)` modular relation `(S T)³ = S²` (`c_- = 0`) for `Z(Fib)`. -/
theorem dfib_modular_ST3 : (dfibS * dfibT) ^ 3 = dfibS * dfibS := by
  have hmap : ∀ A B : Matrix FibObj FibObj ℂ, (A * B).map star = A.map star * B.map star := fun A B => by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hST3 : (fibS * fibT) ^ 3 = (Complex.I * zeta10) • (1 : Matrix FibObj FibObj ℂ) := by
    rw [fib_modular_ST3, fibS_sq, fib_central_charge_phase]
  have hST3_conj : (fibS.map star * fibT.map star) ^ 3 = star (Complex.I * zeta10) • (1 : Matrix FibObj FibObj ℂ) := by
    have hpow := congrArg (fun M : Matrix FibObj FibObj ℂ => M.map star) hST3
    rw [pow_succ, pow_two, hmap, hmap, hmap] at hpow; rw [pow_succ, pow_two, hpow]
    ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  rw [dfibS_sq, dfibS, dfibT_eq_kron, fibKron_mul, pow_succ, pow_two, fibKron_mul, fibKron_mul,
    ← pow_two, ← pow_succ, ← pow_two, ← pow_succ, hST3, hST3_conj]
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp only [fibKron, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂
  · simp only [h1, h2, ↓reduceIte, mul_one, and_self]; exact i_zeta10_mul_star
  all_goals simp [h1, h2]

/-- **Verlinde Integrality for `Z(Fib)`** across all `4³ = 64` fusion triples. -/
theorem dfib_verlinde (a b c : DFibObj) :
    ∑ x : DFibObj, dfibS a x * dfibS b x * star (dfibS c x) / dfibS (.one, .one) x = (dfibN a b c : ℂ) := by
  have hfactor : ∑ x : DFibObj, dfibS a x * dfibS b x * star (dfibS c x) / dfibS (.one, .one) x =
      (∑ x₁ : FibObj, fibS a.1 x₁ * fibS b.1 x₁ * star (fibS c.1 x₁) / fibS .one x₁) *
      (∑ x₂ : FibObj, fibS a.2 x₂ * fibS b.2 x₂ * star (fibS c.2 x₂) / fibS .one x₂) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by
      simp only [dfibS_eq_kron, fibKron, Matrix.of_apply, star_mul']; ring
  rw [hfactor, fib_verlinde, fib_verlinde, dfibN, Nat.cast_mul]

/-- A bosonic modular-invariant Lagrangian boundary vector of `Z(Fib)` and its unique solution `1 ⊕ ττ̄`. -/
def IsLagrangianVectorDFib (v : DFibObj → ℕ) : Prop :=
  v (.one, .one) = 1 ∧ (∀ a : DFibObj, 0 < v a → dfibTwist a = 1) ∧
  (∀ a : DFibObj, ∑ b : DFibObj, dfibS a b * (v b : ℂ) = (v a : ℂ)) ∧
  ∑ a : DFibObj, (v a : ℝ) * dfibDim a = dfibTotalDim

def dfibCanonicalLagrangian : DFibObj → ℕ | (.one, .one) | (.tau, .tau) => 1 | _ => 0

theorem dfibCanonicalLagrangian_verlinde (a b : DFibObj) :
    dfibCanonicalLagrangian a * dfibCanonicalLagrangian b ≤
      ∑ c : DFibObj, dfibN a b c * dfibCanonicalLagrangian c := by revert a b; decide

theorem dfibCanonicalLagrangian_isLagrangian : IsLagrangianVectorDFib dfibCanonicalLagrangian := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro ⟨a₁, a₂⟩ hpos; cases a₁ <;> cases a₂ <;> simp [dfibCanonicalLagrangian] at hpos
    · simp [dfibTwist, fibTwist]
    · simp only [dfibTwist, fibTwist_tau, star_pow, ← mul_pow, zeta10_mul_star, one_pow]
  · intro ⟨a₁, a₂⟩; rw [Fintype.sum_prod_type, sum_fibObj, sum_fibObj, sum_fibObj]
    simp only [dfibCanonicalLagrangian, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero,
      add_zero, zero_add, dfibS_eq_kron, fibKron, Matrix.of_apply, fibS_eval]
    have hDne := fibTotalDim_ne_zero_C
    have hD : (fibTotalDim : ℂ) ^ 2 = 1 + (phi : ℂ) ^ 2 := by rw [fibTotalDim_sq_C]; unfold fibTotalDimSq; push_cast; ring
    cases a₁ <;> cases a₂ <;> field_simp <;> first | ring1 | (push_cast; linear_combination -hD)
  · rw [Fintype.sum_prod_type, sum_fibObj, sum_fibObj, sum_fibObj]
    simp [dfibCanonicalLagrangian, dfibDim, fibDim, dfibTotalDim, fibTotalDimSq, sq]

/-- **Exact Uniqueness of the Bosonic Lagrangian Boundary of `Z(Fib)`:** `L = 1 ⊕ ττ̄` is unique. -/
theorem dfib_lagrangian_unique (v : DFibObj → ℕ) :
    IsLagrangianVectorDFib v ↔ v = dfibCanonicalLagrangian := by
  refine ⟨fun ⟨hv00, hbos, _, hdim⟩ => ?_, fun h => h ▸ dfibCanonicalLagrangian_isLagrangian⟩
  have hv01 : v (.one, .tau) = 0 := by
    by_contra hne; have h1 := hbos (.one, .tau) (Nat.pos_of_ne_zero hne)
    simp only [dfibTwist, fibTwist, one_mul] at h1
    have h2 : fibTwist .tau = 1 := by have hs := congrArg star h1; simp only [star_star, star_one] at hs; exact hs
    exact fibTwist_tau_ne_one h2
  have hv10 : v (.tau, .one) = 0 := by
    by_contra hne; have h1 := hbos (.tau, .one) (Nat.pos_of_ne_zero hne)
    simp only [dfibTwist, fibTwist, star_one, mul_one] at h1; exact fibTwist_tau_ne_one h1
  rw [Fintype.sum_prod_type, sum_fibObj, sum_fibObj, sum_fibObj, hv00, hv01, hv10] at hdim
  simp only [dfibDim, fibDim, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero, zero_add, dfibTotalDim, fibTotalDimSq] at hdim
  have hv11_real : (v (.tau, .tau) : ℝ) = 1 := by
    have heq : ((v (.tau, .tau) : ℝ) - 1) * (phi * phi) = 0 := by nlinarith [hdim]
    linarith [(mul_eq_zero.mp heq).resolve_right (mul_ne_zero phi_ne_zero phi_ne_zero)]
  have hv11 : v (.tau, .tau) = 1 := by exact_mod_cast hv11_real
  funext ⟨a₁, a₂⟩; cases a₁ <;> cases a₂ <;> simp [dfibCanonicalLagrangian, hv00, hv01, hv10, hv11]

end EverythingIsALie.Gauge.NonGroupMTC
