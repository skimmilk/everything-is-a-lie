/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.SUN.D4ReflectionPositivity
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# 4D Euclidean Dirac Algebra, Gauged Wilson Dirac Operator, Gauge Covariance & `γ₅`-Hermiticity

Constructs the concrete 4D Euclidean Dirac algebra and 4D gauged Wilson Dirac operator on finite
4D hypercubic lattices `Site4D L` coupled to arbitrary `SU(N)` gauge links:

1. **Concrete 4D Euclidean Dirac Algebra (`γE`, `γ5E`, `wilsonProjPlus`, `wilsonProjMinus`):**
   Hermitian Dirac matrices with `γE 3 = diag(I₂, -I₂)` aligned to Euclidean time (`μ = 3`),
   chirality `γ5E = γE 0 * γE 1 * γE 2 * γE 3`, exact Clifford relations, and orthogonal Wilson
   projectors `P_±(μ) = (1 ± γE μ)/2` of exact operator norm `1`.
2. **4D Gauged Wilson Dirac Operator (`wilsonHopping`, `wilsonDirac`):**
   `D_W(U, κ) = 1 - κ ∑_μ [(1 - γE μ) U_μ T_μ + (1 + γE μ) U_μ† T_μ†]` on `Site4D L × Fin 4 × Fin N`,
   with exact local `SU(N)` gauge covariance `D_W(U^g, κ) = G(g) D_W(U, κ) G(g)†`, determinant
   gauge invariance, exact `γ₅`-Hermiticity `Γ₅ D_W(U, κ) Γ₅ = D_W(U, κ)ᴴ`, determinant reality
   `(det D_W(U, κ)).im = 0`, and `det(D_Wᴴ D_W) = (det D_W).re ^ 2`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.Lie
open scoped BigOperators Matrix

noncomputable section

/-! ### 1. Concrete 4D Euclidean Dirac Matrices, Chirality & Wilson Projectors -/

/-- Concrete 4D Euclidean Hermitian Dirac matrices in the Dirac–Pauli basis, with `γE 3 = diag(I₂, -I₂)`
aligned to Euclidean time (`μ = 3`) and `γE j = [[0, i σ_{j+1}], [-i σ_{j+1}, 0]]` for `j = 0, 1, 2`. -/
def γE : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![0, 0, 0, Complex.I; 0, 0, Complex.I, 0; 0, -Complex.I, 0, 0; -Complex.I, 0, 0, 0]
  | 1 => !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0]
  | 2 => !![0, 0, Complex.I, 0; 0, 0, 0, -Complex.I; -Complex.I, 0, 0, 0; 0, Complex.I, 0, 0]
  | 3 => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- Euclidean chirality matrix `γ₅ = γ₀ γ₁ γ₂ γ₃`. -/
def γ5E : Matrix (Fin 4) (Fin 4) ℂ := γE 0 * γE 1 * γE 2 * γE 3

theorem γE_conjTranspose (μ : Fin 4) : (γE μ)ᴴ = γE μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [γE, Matrix.conjTranspose_apply]

theorem γE_sq (μ : Fin 4) : γE μ * γE μ = 1 := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [γE, Matrix.mul_apply, Fin.sum_univ_four]

private lemma γE_anticomm_lt {μ ν : Fin 4} (h : μ < ν) : γE μ * γE ν + γE ν * γE μ = 0 := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd h (by decide) |
    (ext i j; fin_cases i <;> fin_cases j <;> simp [γE])

theorem γE_clifford (μ ν : Fin 4) :
    γE μ * γE ν + γE ν * γE μ =
      if μ = ν then (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0 := by
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · rw [if_neg (ne_of_lt hlt)]; exact γE_anticomm_lt hlt
  · rw [if_pos rfl, γE_sq]; ext i j; simp; ring
  · rw [if_neg (ne_of_gt hgt), add_comm]; exact γE_anticomm_lt hgt

theorem γ5E_eq : γ5E = !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [γ5E, γE, Matrix.mul_apply, Fin.sum_univ_four]

theorem γ5E_conjTranspose : γ5Eᴴ = γ5E := by
  rw [γ5E_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

theorem γ5E_sq : γ5E * γ5E = 1 := by
  rw [γ5E_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

theorem γ5E_anticomm (μ : Fin 4) : γ5E * γE μ = -(γE μ * γ5E) := by
  rw [γ5E_eq]; fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [γE, Matrix.mul_apply, Fin.sum_univ_four]

/-- Orthogonal Wilson spin projectors `P_+(μ) = (1 + γE μ)/2` and `P_-(μ) = (1 - γE μ)/2`. -/
def wilsonProjPlus (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / 2 : ℂ)) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + γE μ)

def wilsonProjMinus (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / 2 : ℂ)) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) - γE μ)

theorem wilsonProjPlus_conjTranspose (μ : Fin 4) : (wilsonProjPlus μ)ᴴ = wilsonProjPlus μ := by
  simp [wilsonProjPlus, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, γE_conjTranspose]

theorem wilsonProjMinus_conjTranspose (μ : Fin 4) : (wilsonProjMinus μ)ᴴ = wilsonProjMinus μ := by
  simp [wilsonProjMinus, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, γE_conjTranspose]

theorem wilsonProjPlus_idem (μ : Fin 4) : wilsonProjPlus μ * wilsonProjPlus μ = wilsonProjPlus μ := by
  simp only [wilsonProjPlus, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one, γE_sq]
  ext i j; simp; ring

theorem wilsonProjMinus_idem (μ : Fin 4) : wilsonProjMinus μ * wilsonProjMinus μ = wilsonProjMinus μ := by
  simp only [wilsonProjMinus, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one, γE_sq]
  ext i j; simp; ring

theorem wilsonProjPlus_mul_minus (μ : Fin 4) : wilsonProjPlus μ * wilsonProjMinus μ = 0 := by
  simp only [wilsonProjPlus, wilsonProjMinus, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub, one_mul, mul_one, γE_sq]
  ext i j; simp; ring

theorem wilsonProjMinus_mul_plus (μ : Fin 4) : wilsonProjMinus μ * wilsonProjPlus μ = 0 := by
  simp only [wilsonProjPlus, wilsonProjMinus, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add, one_mul, mul_one, γE_sq]
  ext i j; simp; ring

theorem wilsonProj_add (μ : Fin 4) : wilsonProjPlus μ + wilsonProjMinus μ = 1 := by
  ext i j; simp [wilsonProjPlus, wilsonProjMinus]; ring

theorem γ5E_conj_one_add_γE (μ : Fin 4) :
    γ5E * ((1 : Matrix (Fin 4) (Fin 4) ℂ) + γE μ) * γ5E = 1 - γE μ := by
  rw [mul_add, mul_one, add_mul, γ5E_sq, γ5E_anticomm, neg_mul, mul_assoc, γ5E_sq, mul_one, sub_eq_add_neg]

theorem γ5E_conj_one_sub_γE (μ : Fin 4) :
    γ5E * ((1 : Matrix (Fin 4) (Fin 4) ℂ) - γE μ) * γ5E = 1 + γE μ := by
  rw [mul_sub, mul_one, sub_mul, γ5E_sq, γ5E_anticomm, neg_mul, mul_assoc, γ5E_sq, mul_one, sub_neg_eq_add]

theorem γ5E_conj_projPlus (μ : Fin 4) : γ5E * wilsonProjPlus μ * γ5E = wilsonProjMinus μ := by
  simp only [wilsonProjPlus, wilsonProjMinus, Matrix.mul_smul, Matrix.smul_mul, γ5E_conj_one_add_γE]

theorem γ5E_conj_projMinus (μ : Fin 4) : γ5E * wilsonProjMinus μ * γ5E = wilsonProjPlus μ := by
  simp only [wilsonProjPlus, wilsonProjMinus, Matrix.mul_smul, Matrix.smul_mul, γ5E_conj_one_sub_γE]

theorem sum_norm_sq_eq_re_dot {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    (∑ i : ι, ‖w i‖ ^ 2 : ℝ) = (dotProduct (star w) w).re := by
  simp only [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem dotProduct_star_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P Q : Matrix ι κ ℂ) (v w : κ → ℂ) :
    dotProduct (star (P *ᵥ v)) (Q *ᵥ w) = dotProduct (star v) ((Pᴴ * Q) *ᵥ w) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]

/-- Exact spin-space Pythagorean identity `‖P_+(μ) v‖₂² + ‖P_-(μ) v‖₂² = ‖v‖₂²`. -/
theorem wilsonProj_norm_sq_add (μ : Fin 4) (v : Fin 4 → ℂ) :
    (∑ α : Fin 4, ‖(wilsonProjPlus μ *ᵥ v) α‖ ^ 2) +
      (∑ α : Fin 4, ‖(wilsonProjMinus μ *ᵥ v) α‖ ^ 2) = ∑ α : Fin 4, ‖v α‖ ^ 2 := by
  rw [sum_norm_sq_eq_re_dot, sum_norm_sq_eq_re_dot, sum_norm_sq_eq_re_dot, ← Complex.add_re]
  congr 1
  rw [dotProduct_star_mulVec, dotProduct_star_mulVec, wilsonProjPlus_conjTranspose,
    wilsonProjPlus_idem, wilsonProjMinus_conjTranspose, wilsonProjMinus_idem,
    ← dotProduct_add, ← Matrix.add_mulVec, wilsonProj_add, Matrix.one_mulVec]

/-- Continuous linear map on `EuclideanSpace ℂ ι` induced by a square matrix. -/
def matOp {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  (Matrix.toLpLin 2 2 M).toContinuousLinearMap

theorem matOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) : matOp M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := by
  simp [matOp, Matrix.toLpLin_apply]

theorem matOp_one {ι : Type*} [Fintype ι] [DecidableEq ι] : matOp (1 : Matrix ι ι ℂ) = 1 := by
  ext v i; simp [matOp_apply]
theorem matOp_add {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    matOp (A + B) = matOp A + matOp B := by ext v i; simp [matOp_apply, Matrix.add_mulVec]
theorem matOp_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    matOp (A - B) = matOp A - matOp B := by ext v i; simp [matOp_apply, Matrix.sub_mulVec]
theorem matOp_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (A : Matrix ι ι ℂ) :
    matOp (c • A) = c • matOp A := by ext v i; simp [matOp_apply, Matrix.smul_mulVec]
theorem matOp_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    matOp (A * B) = matOp A * matOp B := by ext v i; simp [matOp_apply, Matrix.mulVec_mulVec]
theorem matOp_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ∀ n : ℕ, matOp (A ^ n) = (matOp A) ^ n
  | 0 => matOp_one
  | n + 1 => by rw [pow_succ, pow_succ, matOp_mul, matOp_pow A n]
theorem matOp_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] (s : Finset α)
    (f : α → Matrix ι ι ℂ) : matOp (∑ a ∈ s, f a) = ∑ a ∈ s, matOp (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext v i; simp [matOp_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, matOp_add, ih]

/-- Exact Euclidean operator norm `‖P_+(μ)‖_op = 1` and `‖P_-(μ)‖_op = 1`. -/
theorem wilsonProj_opNorm_eq_one (μ : Fin 4) :
    ‖matOp (wilsonProjPlus μ)‖ = 1 ∧ ‖matOp (wilsonProjMinus μ)‖ = 1 := by
  have hle : ∀ (P : Matrix (Fin 4) (Fin 4) ℂ),
      (∀ v : Fin 4 → ℂ, ∑ α, ‖(P *ᵥ v) α‖ ^ 2 ≤ ∑ α, ‖v α‖ ^ 2) → ‖matOp P‖ ≤ 1 := fun P hP => by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    have hsq : ‖matOp P v‖ ^ 2 ≤ ‖v‖ ^ 2 := by simpa [EuclideanSpace.norm_sq_eq, matOp_apply] using hP v.ofLp
    nlinarith [norm_nonneg (matOp P v), norm_nonneg v]
  have hge : ∀ (P : Matrix (Fin 4) (Fin 4) ℂ), P * P = P → P.trace = 2 → 1 ≤ ‖matOp P‖ := fun P hI htr => by
    have hne : P ≠ 0 := fun h0 => by rw [h0, Matrix.trace_zero] at htr; norm_num at htr
    have hex : ∃ i j : Fin 4, P i j ≠ 0 := by
      by_contra h; push Not at h; exact hne (by ext i j; exact h i j)
    rcases hex with ⟨i, j, hij⟩
    let w : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 (fun k => P k j)
    have hw : w ≠ 0 := fun h0 => hij (by simpa [w] using congrFun (congrArg WithLp.ofLp h0) i)
    have hfix : matOp P w = w := by
      ext k; simp only [matOp_apply, w, Matrix.mulVec, dotProduct]
      exact congrFun (congrFun hI k) j
    have h1 := ContinuousLinearMap.le_opNorm (matOp P) w
    rw [hfix] at h1; nlinarith [norm_pos_iff.mpr hw]
  have hleP : ‖matOp (wilsonProjPlus μ)‖ ≤ 1 := hle _ fun v => by
    have h := wilsonProj_norm_sq_add μ v
    have h0 : 0 ≤ ∑ α : Fin 4, ‖(wilsonProjMinus μ *ᵥ v) α‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hleM : ‖matOp (wilsonProjMinus μ)‖ ≤ 1 := hle _ fun v => by
    have h := wilsonProj_norm_sq_add μ v
    have h0 : 0 ≤ ∑ α : Fin 4, ‖(wilsonProjPlus μ *ᵥ v) α‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have htrP : (wilsonProjPlus μ).trace = 2 := by
    fin_cases μ <;> simp [wilsonProjPlus, γE, Matrix.trace, Fin.sum_univ_four] <;> ring
  have htrM : (wilsonProjMinus μ).trace = 2 := by
    fin_cases μ <;> simp [wilsonProjMinus, γE, Matrix.trace, Fin.sum_univ_four] <;> ring
  exact ⟨le_antisymm hleP (hge _ (wilsonProjPlus_idem μ) htrP),
    le_antisymm hleM (hge _ (wilsonProjMinus_idem μ) htrM)⟩

/-! ### 2. 4D Gauged Wilson Hopping Matrix, Dirac Operator, Gauge Covariance & `γ₅`-Hermiticity -/

/-- Spinor-color-site index type `Λ × Fin 4 × Fin N` on a finite 4D box `L`. -/
abbrev FermionIdx (L : Fin 4 → ℕ) (N : ℕ) := Site4D L × Fin 4 × Fin N

/-- Single-direction gauged Wilson hopping operator
`H_μ(U) = (1 - γE μ) U_μ T_μ + (1 + γE μ) U_μ† T_μ†`. -/
def wilsonHoppingDir {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) (μ : Fin 4) :
    Matrix (FermionIdx L N) (FermionIdx L N) ℂ :=
  fun ⟨x, α, a⟩ ⟨y, β, b⟩ =>
    (if h : (x μ).1 < L μ then
      if y = step4D x μ h then ((1 : Matrix (Fin 4) (Fin 4) ℂ) - γE μ) α β * (U (mkLink4D x μ h)).1 a b else 0
    else 0) +
    (if h : (y μ).1 < L μ then
      if x = step4D y μ h then ((1 : Matrix (Fin 4) (Fin 4) ℂ) + γE μ) α β * (star (U (mkLink4D y μ h)).1) a b else 0
    else 0)

/-- Total 4D gauged Wilson hopping matrix `H_W(U) = ∑_{μ=0}^3 H_μ(U)`. -/
def wilsonHopping {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) :
    Matrix (FermionIdx L N) (FermionIdx L N) ℂ := ∑ μ : Fin 4, wilsonHoppingDir U μ

/-- 4D gauged Wilson Dirac operator `D_W(U, κ) = 1 - κ H_W(U)`. -/
def wilsonDirac {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) (κ : ℝ) :
    Matrix (FermionIdx L N) (FermionIdx L N) ℂ := 1 - (κ : ℂ) • wilsonHopping U

/-- Block-diagonal chirality operator `Γ₅ = I_Λ ⊗ γ₅ ⊗ I_N`. -/
def gamma5Op (L : Fin 4 → ℕ) (N : ℕ) : Matrix (FermionIdx L N) (FermionIdx L N) ℂ :=
  fun ⟨x, α, a⟩ ⟨y, β, b⟩ => if x = y ∧ a = b then γ5E α β else 0

/-- Block-diagonal local `SU(N)` gauge transformation operator `G(g) = ⊕_x (I₄ ⊗ g(x))`. -/
def gaugeOp {N : ℕ} {L : Fin 4 → ℕ} (g : Site4D L → CompactSU N) :
    Matrix (FermionIdx L N) (FermionIdx L N) ℂ :=
  fun ⟨x, α, a⟩ ⟨y, β, b⟩ => if x = y ∧ α = β then (g x).1 a b else 0

theorem gamma5Op_conjTranspose (L : Fin 4 → ℕ) (N : ℕ) : (gamma5Op L N)ᴴ = gamma5Op L N := by
  ext ⟨x, α, a⟩ ⟨y, β, b⟩; simp only [Matrix.conjTranspose_apply, gamma5Op]
  by_cases h : y = x ∧ b = a
  · rcases h with ⟨rfl, rfl⟩; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun γ5E_conjTranspose α) β
  · simp [h, show ¬ (x = y ∧ a = b) from fun ⟨hx, ha⟩ => h ⟨hx.symm, ha.symm⟩]

theorem gamma5Op_sq (L : Fin 4 → ℕ) (N : ℕ) : gamma5Op L N * gamma5Op L N = 1 := by
  ext ⟨x, α, a⟩ ⟨y, β, b⟩; simp only [Matrix.mul_apply, gamma5Op, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · trans ∑ γ : Fin 4, if x = y ∧ a = b then γ5E α γ * γ5E γ β else 0
    · refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [Ne.symm hca]
      · intro h; exact absurd (Finset.mem_univ a) h
    · split_ifs with hxy
      · rcases hxy with ⟨rfl, rfl⟩; simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun γ5E_sq α) β
      · simp only [Finset.sum_const_zero, Matrix.one_apply]
        rw [if_neg]; rintro h; exact hxy ⟨congrArg Prod.fst h, congrArg (fun p => p.2.2) h⟩
  · intro z _ hzx; simp [Ne.symm hzx]
  · intro h; exact absurd (Finset.mem_univ x) h

theorem gaugeOp_mul_conjTranspose {N : ℕ} {L : Fin 4 → ℕ} (g : Site4D L → CompactSU N) :
    gaugeOp g * (gaugeOp g)ᴴ = 1 := by
  ext ⟨x, α, a⟩ ⟨y, β, b⟩; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gaugeOp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single α]
    · by_cases hxy : y = x ∧ β = α
      · rcases hxy with ⟨rfl, rfl⟩
        simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using congrFun (congrFun (g y).2.1.2 a) b
      · have hne : (x, α, a) ≠ (y, β, b) := fun h => hxy ⟨(congrArg Prod.fst h).symm, (congrArg (fun p => p.2.1) h).symm⟩
        simp [hxy, hne]
    · intro γ _ hγα; simp [Ne.symm hγα]
    · intro h; exact absurd (Finset.mem_univ α) h
  · intro z _ hzx; simp [Ne.symm hzx]
  · intro h; exact absurd (Finset.mem_univ x) h

theorem gaugeOp_conjTranspose_mul {N : ℕ} {L : Fin 4 → ℕ} (g : Site4D L → CompactSU N) :
    (gaugeOp g)ᴴ * gaugeOp g = 1 := by
  ext ⟨x, α, a⟩ ⟨y, β, b⟩; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gaugeOp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single α]
    · by_cases hxy : x = y ∧ α = β
      · rcases hxy with ⟨rfl, rfl⟩
        simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using congrFun (congrFun (g x).2.1.1 a) b
      · have hne : (x, α, a) ≠ (y, β, b) := fun h => hxy ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
        simp [hxy, hne]
    · intro γ _ hγα; simp [hγα]
    · intro h; exact absurd (Finset.mem_univ α) h
  · intro z _ hzx; simp [hzx]
  · intro h; exact absurd (Finset.mem_univ x) h

theorem gaugeOp_conj_apply {N : ℕ} {L : Fin 4 → ℕ} (g : Site4D L → CompactSU N)
    (M : Matrix (FermionIdx L N) (FermionIdx L N) ℂ) (x y : Site4D L) (α β : Fin 4) (a b : Fin N) :
    (gaugeOp g * M * (gaugeOp g)ᴴ) (x, α, a) (y, β, b) =
      ∑ c : Fin N, ∑ d : Fin N, (g x).1 a c * M (x, α, c) (y, β, d) * star ((g y).1 b d) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gaugeOp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single β]
    · simp only [and_self, ↓reduceIte]
      trans ∑ d : Fin N, (∑ c : Fin N, (g x).1 a c * M (x, α, c) (y, β, d)) * star ((g y).1 b d)
      · refine Finset.sum_congr rfl fun d _ => ?_; congr 1
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single α]
          · simp
          · intro γ _ hγα; simp [Ne.symm hγα]
          · intro h; exact absurd (Finset.mem_univ α) h
        · intro z _ hzx; simp [Ne.symm hzx]
        · intro h; exact absurd (Finset.mem_univ x) h
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
    · intro γ _ hγβ; simp [Ne.symm hγβ]
    · intro h; exact absurd (Finset.mem_univ β) h
  · intro z _ hzy; simp [Ne.symm hzy]
  · intro h; exact absurd (Finset.mem_univ y) h

/-- Exact local `SU(N)` gauge covariance of each directional Wilson hopping matrix. -/
theorem wilsonHoppingDir_gauge_covariant {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → CompactSU N) (U : SUNConfig4D N L) (μ : Fin 4) :
    wilsonHoppingDir (suNGaugeAct4D g U) μ = gaugeOp g * wilsonHoppingDir U μ * (gaugeOp g)ᴴ := by
  ext ⟨x, α, a⟩ ⟨y, β, b⟩; rw [gaugeOp_conj_apply]
  have hmul : ∀ (A B C : Matrix (Fin N) (Fin N) ℂ),
      (A * B * star C) a b = ∑ c : Fin N, ∑ d : Fin N, A a c * B c d * star (C b d) := fun A B C => by
    simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  simp only [wilsonHoppingDir, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · by_cases h : (x μ).1 < L μ
    · by_cases hy : y = step4D x μ h
      · simp only [h, ↓reduceDIte, hy, ↓reduceIte, suNGaugeAct4D, linkSrc4D, linkDst4D, mkLink4D]
        have hUg : (g x * U ⟨μ, ⟨x, h⟩⟩ * (g (step4D x μ h))⁻¹).1 a b =
            ∑ c, ∑ d, (g x).1 a c * (U ⟨μ, ⟨x, h⟩⟩).1 c d * star ((g (step4D x μ h)).1 b d) :=
          hmul (g x).1 (U ⟨μ, ⟨x, h⟩⟩).1 (g (step4D x μ h)).1
        rw [hUg, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
      · simp [h, hy]
    · simp [h]
  · by_cases h : (y μ).1 < L μ
    · by_cases hx : x = step4D y μ h
      · simp only [h, ↓reduceDIte, hx, ↓reduceIte, suNGaugeAct4D, linkSrc4D, linkDst4D, mkLink4D]
        have hs : star ((g y).1 * (U ⟨μ, ⟨y, h⟩⟩).1 * star (g (step4D y μ h)).1) =
            (g (step4D y μ h)).1 * star (U ⟨μ, ⟨y, h⟩⟩).1 * star (g y).1 := by simp [mul_assoc]
        have hUg : (star (g y * U ⟨μ, ⟨y, h⟩⟩ * (g (step4D y μ h))⁻¹).1) a b =
            ∑ c, ∑ d, (g (step4D y μ h)).1 a c * (star (U ⟨μ, ⟨y, h⟩⟩).1) c d * star ((g y).1 b d) := by
          change (star ((g y).1 * (U ⟨μ, ⟨y, h⟩⟩).1 * star (g (step4D y μ h)).1)) a b = _
          rw [hs]; exact hmul (g (step4D y μ h)).1 (star (U ⟨μ, ⟨y, h⟩⟩).1) (g y).1
        rw [hUg, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
      · simp [h, hx]
    · simp [h]

/-- **Exact Local `SU(N)` Gauge Covariance** `D_W(U^g, κ) = G(g) D_W(U, κ) G(g)†`. -/
theorem wilsonDirac_gauge_covariant {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → CompactSU N) (U : SUNConfig4D N L) (κ : ℝ) :
    wilsonDirac (suNGaugeAct4D g U) κ = gaugeOp g * wilsonDirac U κ * (gaugeOp g)ᴴ := by
  have hH : wilsonHopping (suNGaugeAct4D g U) = gaugeOp g * wilsonHopping U * (gaugeOp g)ᴴ := by
    simp only [wilsonHopping, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun μ _ => wilsonHoppingDir_gauge_covariant g U μ
  simp only [wilsonDirac, hH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, gaugeOp_mul_conjTranspose]

/-- **Exact Local `SU(N)` Gauge Invariance** of `det D_W(U, κ)`. -/
theorem wilsonDirac_det_gauge_invariant {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → CompactSU N) (U : SUNConfig4D N L) (κ : ℝ) :
    (wilsonDirac (suNGaugeAct4D g U) κ).det = (wilsonDirac U κ).det := by
  rw [wilsonDirac_gauge_covariant, Matrix.det_mul, Matrix.det_mul]
  have hdet : (gaugeOp g).det * (gaugeOp g)ᴴ.det = 1 := by
    rw [← Matrix.det_mul, gaugeOp_mul_conjTranspose, Matrix.det_one]
  calc (gaugeOp g).det * (wilsonDirac U κ).det * (gaugeOp g)ᴴ.det
      = ((gaugeOp g).det * (gaugeOp g)ᴴ.det) * (wilsonDirac U κ).det := by ring
    _ = (wilsonDirac U κ).det := by rw [hdet, one_mul]

theorem gamma5Op_conj_apply {N : ℕ} {L : Fin 4 → ℕ}
    (M : Matrix (FermionIdx L N) (FermionIdx L N) ℂ) (x y : Site4D L) (α β : Fin 4) (a b : Fin N) :
    (gamma5Op L N * M * gamma5Op L N) (x, α, a) (y, β, b) =
      ∑ γ : Fin 4, ∑ δ : Fin 4, γ5E α γ * M (x, γ, a) (y, δ, b) * γ5E δ β := by
  simp only [Matrix.mul_apply, gamma5Op, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y]
  · trans ∑ δ : Fin 4, (∑ γ : Fin 4, γ5E α γ * M (x, γ, a) (y, δ, b)) * γ5E δ β
    · refine Finset.sum_congr rfl fun δ _ => ?_
      rw [Finset.sum_eq_single b]
      · simp only [and_self, ↓reduceIte]; congr 1
        rw [Finset.sum_eq_single x]
        · refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hca; simp [Ne.symm hca]
          · intro h; exact absurd (Finset.mem_univ a) h
        · intro z _ hzx; simp [Ne.symm hzx]
        · intro h; exact absurd (Finset.mem_univ x) h
      · intro c _ hcb; simp [hcb]
      · intro h; exact absurd (Finset.mem_univ b) h
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun γ _ => by rw [Finset.sum_mul]
  · intro z _ hzy; simp [hzy]
  · intro h; exact absurd (Finset.mem_univ y) h

theorem wilsonHoppingDir_gamma5_hermitian {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) (μ : Fin 4) :
    gamma5Op L N * wilsonHoppingDir U μ * gamma5Op L N = (wilsonHoppingDir U μ)ᴴ := by
  have h1mH : ((1 : Matrix (Fin 4) (Fin 4) ℂ) - γE μ)ᴴ = 1 - γE μ := by
    simp [Matrix.conjTranspose_sub, γE_conjTranspose]
  have h1pH : ((1 : Matrix (Fin 4) (Fin 4) ℂ) + γE μ)ᴴ = 1 + γE μ := by
    simp [Matrix.conjTranspose_add, γE_conjTranspose]
  ext ⟨x, α, a⟩ ⟨y, β, b⟩
  rw [gamma5Op_conj_apply, Matrix.conjTranspose_apply]
  simp only [wilsonHoppingDir, mul_add, add_mul, Finset.sum_add_distrib, star_add]
  rw [add_comm]; congr 1
  · by_cases h : (y μ).1 < L μ
    · by_cases hx : x = step4D y μ h
      · simp only [h, ↓reduceDIte, hx, ↓reduceIte, star_mul']
        have hspin : (∑ γ : Fin 4, ∑ δ : Fin 4, γ5E α γ * ((1 + γE μ) γ δ * (star (U (mkLink4D y μ h)).1) a b) * γ5E δ β) =
            (γ5E * (1 + γE μ) * γ5E) α β * (star (U (mkLink4D y μ h)).1) a b := by
          simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
        rw [hspin, γ5E_conj_one_add_γE]
        have hst : star (((1 : Matrix (Fin 4) (Fin 4) ℂ) - γE μ) β α) = ((1 : Matrix (Fin 4) (Fin 4) ℂ) - γE μ) α β := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h1mH α) β
        rw [hst, Matrix.star_apply]
      · simp [h, hx]
    · simp [h]
  · by_cases h : (x μ).1 < L μ
    · by_cases hy : y = step4D x μ h
      · simp only [h, ↓reduceDIte, hy, ↓reduceIte, star_mul']
        have hspin : (∑ γ : Fin 4, ∑ δ : Fin 4, γ5E α γ * ((1 - γE μ) γ δ * (U (mkLink4D x μ h)).1 a b) * γ5E δ β) =
            (γ5E * (1 - γE μ) * γ5E) α β * (U (mkLink4D x μ h)).1 a b := by
          simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
        rw [hspin, γ5E_conj_one_sub_γE]
        have hst : star (((1 : Matrix (Fin 4) (Fin 4) ℂ) + γE μ) β α) = ((1 : Matrix (Fin 4) (Fin 4) ℂ) + γE μ) α β := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h1pH α) β
        rw [hst, Matrix.star_apply, star_star]
      · simp [h, hy]
    · simp [h]

/-- **Exact `γ₅`-Hermiticity** `Γ₅ D_W(U, κ) Γ₅ = D_W(U, κ)ᴴ` for all real `κ` and all `U`. -/
theorem wilsonDirac_gamma5_hermitian {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) (κ : ℝ) :
    gamma5Op L N * wilsonDirac U κ * gamma5Op L N = (wilsonDirac U κ)ᴴ := by
  have hH : gamma5Op L N * wilsonHopping U * gamma5Op L N = (wilsonHopping U)ᴴ := by
    simp only [wilsonHopping, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun μ _ => wilsonHoppingDir_gamma5_hermitian U μ
  simp only [wilsonDirac, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul, gamma5Op_sq, hH, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

/-- Reality of the Wilson determinant: `star (det D_W(U, κ)) = det D_W(U, κ)` and `.im = 0`. -/
theorem wilsonDirac_det_conj {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) (κ : ℝ) :
    star (wilsonDirac U κ).det = (wilsonDirac U κ).det := by
  rw [← Matrix.det_conjTranspose, ← wilsonDirac_gamma5_hermitian, Matrix.det_mul, Matrix.det_mul]
  have hsq : (gamma5Op L N).det * (gamma5Op L N).det = 1 := by
    rw [← Matrix.det_mul, gamma5Op_sq, Matrix.det_one]
  calc (gamma5Op L N).det * (wilsonDirac U κ).det * (gamma5Op L N).det
      = ((gamma5Op L N).det * (gamma5Op L N).det) * (wilsonDirac U κ).det := by ring
    _ = (wilsonDirac U κ).det := by rw [hsq, one_mul]

theorem wilsonDirac_det_im_eq_zero {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) (κ : ℝ) :
    (wilsonDirac U κ).det.im = 0 := by
  have h := congrArg Complex.im (wilsonDirac_det_conj U κ)
  simp only [Complex.star_def, Complex.conj_im] at h; linarith

theorem wilsonDirac_det_eq_ofReal {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) (κ : ℝ) :
    (wilsonDirac U κ).det = ((wilsonDirac U κ).det.re : ℂ) :=
  Complex.ext rfl (by simpa using wilsonDirac_det_im_eq_zero U κ)

/-- Exact two-flavor (`N_f = 2`) determinant identity `det(D_Wᴴ D_W) = (det D_W).re ^ 2`. -/
theorem wilsonDirac_two_flavor_det_eq {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) (κ : ℝ) :
    ((wilsonDirac U κ)ᴴ * wilsonDirac U κ).det = (((wilsonDirac U κ).det.re ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose, wilsonDirac_det_conj]
  conv_lhs => rw [wilsonDirac_det_eq_ofReal]
  push_cast; ring

end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
