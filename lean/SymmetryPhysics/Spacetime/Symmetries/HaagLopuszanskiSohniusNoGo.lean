/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Symmetries.HaagLopuszanskiSohniusBase

/-!
# Algebraic Haag–Łopuszański–Sohnius Spin-`> 1/2` Exclusion and Spin-`3/2` Obstruction

Formalizes the algebraic `ℤ₂`-graded super-Poincaré extension structure `PoincareSuperExt B F`
(extending 4D Poincaré `SuperEven = so(1, 3)_ℂ ⋉ ℂ⁴` plus internal symmetry `B` commuting with
Poincaré) and proves the Haag–Łopuszański–Sohnius (1975) higher-spin no-go theorem:

1. **Super-Poincaré Extension Axioms (`PoincareSuperExt`) & Real-Lorentz Weight Swap:**
   Proves from real-Lorentz equivariance of the conjugate-linear involution `conj` that
   `[H_L, Q†] = [H_R, Q]†` and `[H_R, Q†] = [H_L, Q]†`, so any `(H_L, H_R)`-weight-`(wL, wR)`
   supercharge `Q` (`wL, wR ∈ ℝ`) has conjugate `Q†` of weight `(wR, wL)`.
2. **Unconditional Spin-`> 1/2` Exclusion (`hls_no_higher_spin_supercharge`,
   `hls_allowed_half_integer_spins`):**
   Shows `{Q, Q†}` carries simultaneous weight `(wL + wR, wL + wR)` in `SuperEven × B`, hence
   vanishes identically whenever `wL + wR ∉ {0, 1, -1}`. Under anticommutator positivity
   (`{Q, Q†} = 0 → Q = 0`, verified automatically in Hilbert-space realizations by
   `hilbert_anticomm_pos`), NO nonzero highest-weight supercharge of spin `(m/2, n/2)` with
   `m + n ≥ 2` can exist; among half-integer spins (`Odd (m + n)`), ONLY `(1/2, 0)` and `(0, 1/2)`
   survive.
3. **Explicit Spin-`3/2` Counterexample (`spin_three_halves_supercharge_obstruction`):**
   Constructs the explicit 8-dimensional `(3/2, 0) ⊕ (0, 3/2)` Lorentz module with real-Lorentz
   conjugation and proves that NO positive-definite `PoincareSuperExt` can exist on it.
-/

namespace SymmetryPhysics.Spacetime.Symmetries

open SymmetryPhysics.Spacetime.Wigner
open Complex Matrix
open scoped Matrix BigOperators InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ### Section 1: `ℤ₂`-Graded Super-Poincaré Extension Structure & Weight-Swap Law -/

/-- A `ℤ₂`-graded complex Lie superalgebra `𝔤 = (SuperEven × B) ⊕ F` extending 4D complexified
Poincaré plus a commuting internal Lie algebra `B` by an odd sector `F` equipped with a
real-Lorentz-equivariant conjugate-linear involution `conj`. -/
structure PoincareSuperExt (B : Type*) [LieRing B] [LieAlgebra ℂ B]
    (F : Type*) [AddCommGroup F] [Module ℂ F] where
  bracketBF : (SuperEven × B) →ₗ[ℂ] F →ₗ[ℂ] F
  anticommFF : F →ₗ[ℂ] F →ₗ[ℂ] (SuperEven × B)
  anticommFF_symm : ∀ x y : F, anticommFF x y = anticommFF y x
  superJacobi_BBF : ∀ (X Y : SuperEven × B) (x : F),
    bracketBF X (bracketBF Y x) - bracketBF Y (bracketBF X x) = bracketBF (bracketEven X Y) x
  superJacobi_BFF : ∀ (X : SuperEven × B) (x y : F),
    bracketEven X (anticommFF x y) = anticommFF (bracketBF X x) y + anticommFF x (bracketBF X y)
  superJacobi_FFF : ∀ x y z : F,
    bracketBF (anticommFF y z) x + bracketBF (anticommFF z x) y + bracketBF (anticommFF x y) z = 0
  conj : F →ₗ⋆[ℂ] F
  conj_involutive : ∀ x : F, conj (conj x) = x
  conj_real_lorentz : ∀ (L : LorentzAlg) (x : F),
    bracketBF (evenM (lorentzOfReal L)) (conj x) = conj (bracketBF (evenM (lorentzOfReal L)) x)

/-- Hilbert-space operator justification of anticommutator positivity: if `Q Q† + Q† Q = 0` on a
complex inner-product space, then `Q = 0`. -/
theorem hilbert_anticomm_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {Q Qadj : Module.End ℂ V}
    (hadj : ∀ u v : V, inner ℂ u (Q v) = inner ℂ (Qadj u) v)
    (h0 : Q * Qadj + Qadj * Q = 0) :
    Q = 0 := by
  ext ψ
  have h1 : inner ℂ ψ (Q (Qadj ψ)) = ((‖Qadj ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hadj ψ (Qadj ψ), inner_self_eq_norm_sq_to_K]; simp
  have h2 : inner ℂ ψ (Qadj (Q ψ)) = ((‖Q ψ‖ ^ 2 : ℝ) : ℂ) := by
    have hsym : inner ℂ ψ (Qadj (Q ψ)) = inner ℂ (Q ψ) (Q ψ) := by
      calc inner ℂ ψ (Qadj (Q ψ)) = starRingEnd ℂ (inner ℂ (Qadj (Q ψ)) ψ) := (inner_conj_symm _ _).symm
        _ = starRingEnd ℂ (inner ℂ (Q ψ) (Q ψ)) := by rw [hadj]
        _ = inner ℂ (Q ψ) (Q ψ) := inner_conj_symm _ _
    rw [hsym, inner_self_eq_norm_sq_to_K]; simp
  have hsum : ((‖Qadj ψ‖ ^ 2 + ‖Q ψ‖ ^ 2 : ℝ) : ℂ) = 0 := by
    have h := congr_arg (fun T : Module.End ℂ V => inner ℂ ψ (T ψ)) h0
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply,
      inner_add_right, inner_zero_right, h1, h2] at h
    exact_mod_cast h
  have hre : ‖Qadj ψ‖ ^ 2 + ‖Q ψ‖ ^ 2 = 0 := by exact_mod_cast hsum
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖Qadj ψ‖, sq_nonneg ‖Q ψ‖]))

namespace PoincareSuperExt

variable {B : Type*} [LieRing B] [LieAlgebra ℂ B] {F : Type*} [AddCommGroup F] [Module ℂ F]
variable (S : PoincareSuperExt B F)

/-- Conjugation swaps the left and right Lorentz Cartan generators: `[H_L, Q†] = [H_R, Q]†`. -/
theorem bracketBF_lorentzHL_conj (x : F) :
    S.bracketBF (evenM lorentzHL) (S.conj x) = S.conj (S.bracketBF (evenM lorentzHR) x) := by
  have heL : (evenM lorentzHL : SuperEven × B) =
      evenM (lorentzOfReal (-lorentzK3)) + I • evenM (lorentzOfReal (-lorentzR3)) := by
    rw [lorentzHL_eq_real_imag]; exact Prod.ext (Prod.ext rfl (by simp [evenM])) (by simp [evenM])
  have heR : (evenM lorentzHR : SuperEven × B) =
      evenM (lorentzOfReal (-lorentzK3)) + (-I) • evenM (lorentzOfReal (-lorentzR3)) := by
    rw [lorentzHR_eq_real_imag]; exact Prod.ext (Prod.ext rfl (by simp [evenM])) (by simp [evenM])
  rw [heL, heR, map_add, map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smulₛₗ, S.conj_real_lorentz, S.conj_real_lorentz]
  simp [Complex.conj_I]

/-- Conjugation swaps the right and left Lorentz Cartan generators: `[H_R, Q†] = [H_L, Q]†`. -/
theorem bracketBF_lorentzHR_conj (x : F) :
    S.bracketBF (evenM lorentzHR) (S.conj x) = S.conj (S.bracketBF (evenM lorentzHL) x) := by
  have h := congr_arg S.conj (S.bracketBF_lorentzHL_conj (S.conj x))
  rw [S.conj_involutive, S.conj_involutive] at h
  exact h.symm

/-- Any `(H_L, H_R)`-weight-`(wL, wR)` supercharge (`wL, wR ∈ ℝ`) has conjugate of weight `(wR, wL)`. -/
lemma conj_weight {x : F} {wL wR : ℝ}
    (hL : S.bracketBF (evenM lorentzHL) x = (wL : ℂ) • x)
    (hR : S.bracketBF (evenM lorentzHR) x = (wR : ℂ) • x) :
    S.bracketBF (evenM lorentzHL) (S.conj x) = (wR : ℂ) • S.conj x ∧
    S.bracketBF (evenM lorentzHR) (S.conj x) = (wL : ℂ) • S.conj x :=
  ⟨by rw [S.bracketBF_lorentzHL_conj, hR, map_smulₛₗ, Complex.conj_ofReal],
   by rw [S.bracketBF_lorentzHR_conj, hL, map_smulₛₗ, Complex.conj_ofReal]⟩

/-- **HLS Anticommutator Vanishing for Weight Sum `∉ {0, 1, -1}`:**
For any supercharge `Q` of real `(H_L, H_R)`-weight `(wL, wR)` with `wL + wR ∉ {0, 1, -1}`,
the anticommutator `{Q, Q†}` vanishes identically in `SuperEven × B`. -/
theorem anticomm_conj_eq_zero_of_weight {Q : F} {wL wR : ℝ}
    (h0 : wL + wR ≠ 0) (h1 : wL + wR ≠ 1) (hm1 : wL + wR ≠ -1)
    (hL : S.bracketBF (evenM lorentzHL) Q = (wL : ℂ) • Q)
    (hR : S.bracketBF (evenM lorentzHR) Q = (wR : ℂ) • Q) :
    S.anticommFF Q (S.conj Q) = 0 := by
  obtain ⟨hcL, hcR⟩ := S.conj_weight hL hR
  have hEL : bracketEven (evenM lorentzHL) (S.anticommFF Q (S.conj Q)) =
      ((wL + wR : ℝ) : ℂ) • S.anticommFF Q (S.conj Q) := by
    rw [S.superJacobi_BFF, hL, hcL, map_smul, LinearMap.smul_apply, map_smul, ← add_smul, Complex.ofReal_add]
  have hER : bracketEven (evenM lorentzHR) (S.anticommFF Q (S.conj Q)) =
      ((wL + wR : ℝ) : ℂ) • S.anticommFF Q (S.conj Q) := by
    rw [S.superJacobi_BFF, hR, hcR, map_smul, LinearMap.smul_apply, map_smul, ← add_smul, add_comm, Complex.ofReal_add]
  exact even_simultaneous_weight_eq_zero
    (Complex.ofReal_ne_zero.mpr h0)
    (by exact_mod_cast h1)
    (by exact_mod_cast hm1) hEL hER

/-- **Haag–Łopuszański–Sohnius Spin-`> 1/2` Exclusion Theorem:**
Under anticommutator positivity (`∀ x, {x, x†} = 0 → x = 0`), NO nonzero supercharge `Q ∈ F`
can carry highest weight `(m, n)` (`m, n : ℕ`) with `m + n ≥ 2` (i.e., total spin
`j₁ + j₂ = (m + n) / 2 ≥ 1`, excluding `(1, 0), (0, 1), (1/2, 1/2), (3/2, 0), (1, 1/2), (0, 3/2), …`). -/
theorem hls_no_higher_spin_supercharge
    (hpos : ∀ x : F, S.anticommFF x (S.conj x) = 0 → x = 0)
    {m n : ℕ} (hge : 2 ≤ m + n) {Q : F}
    (hL : S.bracketBF (evenM lorentzHL) Q = (m : ℂ) • Q)
    (hR : S.bracketBF (evenM lorentzHR) Q = (n : ℂ) • Q) :
    Q = 0 := by
  refine hpos Q (S.anticomm_conj_eq_zero_of_weight (wL := (m : ℝ)) (wR := (n : ℝ)) ?_ ?_ ?_ ?_ ?_)
  · exact_mod_cast (by omega : m + n ≠ 0)
  · exact_mod_cast (by omega : m + n ≠ 1)
  · have : (0 : ℝ) ≤ (m : ℝ) + (n : ℝ) := by positivity
    linarith
  · simpa using hL
  · simpa using hR

/-- **HLS Spin-`1/2` Selection Corollary:**
Among all half-integer spin representations (`Odd (m + n)`), a nonzero highest-weight supercharge
can ONLY exist in `(m, n) = (1, 0)` (left-handed Weyl `(1/2, 0)`) or `(m, n) = (0, 1)`
(right-handed Weyl `(0, 1/2)`). -/
theorem hls_allowed_half_integer_spins
    (hpos : ∀ x : F, S.anticommFF x (S.conj x) = 0 → x = 0)
    {m n : ℕ} (hodd : Odd (m + n)) {Q : F} (hQ : Q ≠ 0)
    (hL : S.bracketBF (evenM lorentzHL) Q = (m : ℂ) • Q)
    (hR : S.bracketBF (evenM lorentzHR) Q = (n : ℂ) • Q) :
    (m = 1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) := by
  have hlt : m + n < 2 := by
    by_contra hnot
    exact hQ (S.hls_no_higher_spin_supercharge hpos (not_lt.mp hnot) hL hR)
  rcases hodd with ⟨k, hk⟩
  omega

end PoincareSuperExt

/-! ### Section 2: Explicit Spin-`3/2` Representation `(3/2, 0) ⊕ (0, 3/2)` & No-Go Counterexample -/

/-- Explicit 4-dimensional irreducible spin-`3/2` matrix representation of `sl(2, ℂ)` on `ℂ⁴`
(`H = diag(3, 1, -1, -3)`, raising `E` with superdiagonal `(3, 2, 1)`, lowering `F` with
subdiagonal `(1, 2, 3)`). -/
def spin32RepMat (X : sl2C) : Matrix (Fin 4) (Fin 4) ℂ :=
  let a := X.1 0 0; let b := X.1 0 1; let c := X.1 1 0
  !![3 * a, 3 * b, 0, 0;
     c,     a,     2 * b, 0;
     0,     2 * c, -a,    b;
     0,     0,     3 * c, -3 * a]

lemma spin32RepMat_add (X Y : sl2C) : spin32RepMat (X + Y) = spin32RepMat X + spin32RepMat Y := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [spin32RepMat]; try ring)

lemma spin32RepMat_smul (t : ℂ) (X : sl2C) : spin32RepMat (t • X) = t • spin32RepMat X := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [spin32RepMat]; try ring)

lemma spin32RepMat_lie (X Y : sl2C) :
    spin32RepMat ⁅X, Y⁆ = spin32RepMat X * spin32RepMat Y - spin32RepMat Y * spin32RepMat X := by
  have hXt : X.1.trace = 0 := X.2
  have hYt : Y.1.trace = 0 := Y.2
  have hX : X.1 1 1 = -X.1 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace_fin_two] using hXt)
  have hY : Y.1 1 1 = -Y.1 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace_fin_two] using hYt)
  have hbr : ⁅X, Y⁆.1 = X.1 * Y.1 - Y.1 * X.1 := rfl
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [spin32RepMat, hbr, Matrix.mul_apply, Fin.sum_univ_two, hX, hY]; try ring)

/-- 8-dimensional odd space carrying the `(3/2, 0) ⊕ (0, 3/2)` representation of `LorentzAlgC`. -/
abbrev Spin32Odd := (Fin 4 → ℂ) × (Fin 4 → ℂ)

/-- Explicit `LorentzAlgC` action on `(3/2, 0) ⊕ (0, 3/2)`. -/
def spin32LorentzAct (L : LorentzAlgC) (x : Spin32Odd) : Spin32Odd :=
  let p := lorentzAlgCEquivSL2Prod L
  let negTrL : sl2C := ⟨-p.1.1ᵀ, by
    change (-p.1.1ᵀ).trace = 0
    rw [Matrix.trace_neg, Matrix.trace_transpose, p.1.2, neg_zero]⟩
  (spin32RepMat negTrL *ᵥ x.1, spin32RepMat p.2 *ᵥ x.2)

/-- Conjugate-linear involution swapping `(3/2, 0) ↔ (0, 3/2)`. -/
def spin32Conj : Spin32Odd →ₗ⋆[ℂ] Spin32Odd where
  toFun x := (fun i => star (x.2 i), fun i => star (x.1 i))
  map_add' _ _ := Prod.ext (funext fun _ => star_add _ _) (funext fun _ => star_add _ _)
  map_smul' c _ := Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)

lemma spin32Conj_real_lorentz (L : LorentzAlg) (x : Spin32Odd) :
    spin32LorentzAct (lorentzOfReal L) (spin32Conj x) =
      spin32Conj (spin32LorentzAct (lorentzOfReal L) x) := by
  have hrel := weylR_lorentzOfReal_eq_star_neg_transpose_weylL L
  let p := lorentzAlgCEquivSL2Prod (lorentzOfReal L)
  let negTrL : sl2C := ⟨-p.1.1ᵀ, by
    change (-p.1.1ᵀ).trace = 0
    rw [Matrix.trace_neg, Matrix.trace_transpose, p.1.2, neg_zero]⟩
  have hmat1 : ∀ i j : Fin 4, spin32RepMat negTrL i j = star (spin32RepMat p.2 i j) := by
    intro i j
    have hent (a b : Fin 2) : negTrL.1 a b = star (p.2.1 a b) := by
      change (-(weylL (lorentzOfReal L))ᵀ) a b = star (weylR (lorentzOfReal L) a b)
      rw [hrel, Matrix.map_apply, star_star]
    fin_cases i <;> fin_cases j <;> simp [spin32RepMat, hent]
  have hmat2 : ∀ i j : Fin 4, spin32RepMat p.2 i j = star (spin32RepMat negTrL i j) := fun i j => by
    rw [hmat1 i j, star_star]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [spin32LorentzAct, spin32Conj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, star_sum, star_mul']
    exact Finset.sum_congr rfl fun j _ => by rw [hmat1 i j]
  · simp only [spin32LorentzAct, spin32Conj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, star_sum, star_mul']
    exact Finset.sum_congr rfl fun j _ => by rw [hmat2 i j]

/-- Highest-weight spin-`(3/2, 0)` generator `Q_{3/2} = (e₀, 0) ∈ Spin32Odd`. -/
def spin32HighestWeight : Spin32Odd := (Pi.single 0 1, 0)

lemma spin32HighestWeight_ne_zero : spin32HighestWeight ≠ 0 := by
  intro h; have := congr_fun (congr_arg Prod.fst h) 0; simp [spin32HighestWeight] at this

lemma spin32HighestWeight_weights :
    spin32LorentzAct lorentzHL spin32HighestWeight = (3 : ℂ) • spin32HighestWeight ∧
    spin32LorentzAct lorentzHR spin32HighestWeight = (0 : ℂ) • spin32HighestWeight := by
  have hL : (lorentzAlgCEquivSL2Prod lorentzHL) = (-sl2H, 0) :=
    lorentzAlgCEquivSL2Prod.apply_symm_apply (-sl2H, 0)
  have hR : (lorentzAlgCEquivSL2Prod lorentzHR) = (0, sl2H) :=
    lorentzAlgCEquivSL2Prod.apply_symm_apply (0, sl2H)
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · ext i; simp only [spin32LorentzAct, spin32HighestWeight, hL]
    fin_cases i <;> simp [spin32RepMat, sl2H, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext i; simp [spin32LorentzAct, spin32HighestWeight, hL]
  · ext i; simp only [spin32LorentzAct, spin32HighestWeight, hR]
    fin_cases i <;> simp [spin32RepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext i; simp [spin32LorentzAct, spin32HighestWeight, hR]

/-- **Explicit Spin-`3/2` Counterexample / Obstruction:**
For ANY complex internal Lie algebra `B` and ANY `ℤ₂`-graded super-Poincaré extension
`S : PoincareSuperExt B Spin32Odd` whose Lorentz action is `(3/2, 0) ⊕ (0, 3/2)` (`spin32LorentzAct`)
with conjugation `spin32Conj`:
1. the highest-weight spin-`3/2` generator satisfies `{Q_{3/2}, Q_{3/2}†} = 0` identically;
2. hence NO positive-definite `PoincareSuperExt B Spin32Odd` can exist. -/
theorem spin_three_halves_supercharge_obstruction {B : Type*} [LieRing B] [LieAlgebra ℂ B]
    (S : PoincareSuperExt B Spin32Odd)
    (hact : ∀ (L : LorentzAlgC) (x : Spin32Odd), S.bracketBF (evenM L) x = spin32LorentzAct L x) :
    S.anticommFF spin32HighestWeight (S.conj spin32HighestWeight) = 0 ∧
    ¬ (∀ x : Spin32Odd, S.anticommFF x (S.conj x) = 0 → x = 0) := by
  have hL : S.bracketBF (evenM lorentzHL) spin32HighestWeight = ((3 : ℕ) : ℂ) • spin32HighestWeight := by
    rw [hact]; simpa using spin32HighestWeight_weights.1
  have hR : S.bracketBF (evenM lorentzHR) spin32HighestWeight = ((0 : ℕ) : ℂ) • spin32HighestWeight := by
    rw [hact]; simpa using spin32HighestWeight_weights.2
  have hzero : S.anticommFF spin32HighestWeight (S.conj spin32HighestWeight) = 0 :=
    S.anticomm_conj_eq_zero_of_weight (wL := 3) (wR := 0) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using hL) (by simpa using hR)
  exact ⟨hzero, fun hpos => spin32HighestWeight_ne_zero (hpos spin32HighestWeight hzero)⟩

end
end SymmetryPhysics.Spacetime.Symmetries
