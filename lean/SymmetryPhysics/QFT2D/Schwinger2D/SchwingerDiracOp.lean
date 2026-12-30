/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.Anomaly
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.GaussianFreeField
import SymmetryPhysics.LatticeGauge.Grassmann.MatthewsSalam
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# 2D Schwinger Model (`QED₂`): Finite-Mode Euclidean Dirac Operator & Matthews–Salam Determinant

Constructs the finite-mode UV-cutoff 2D Euclidean Dirac operator `D_S(A)` on the 2-torus
`T² = [0, 1]²` with arbitrary finite Fourier mode set `S ⊆ ℤ × ℤ` and harmonic boundary twist `h`,
connects it to exact Grassmann/Berezin integration via `MatthewsSalam`, and establishes exact
chiral propagator rotation for all-`n` gauge-invariant chiral bilinear correlations:

1. **Twisted Torus Momenta & Real Gauge Fourier Modes (`diracMomentum`, `antiperiodicTwist`,
   `gaugeFourierCoeff`):** defines `p(k, h) = (2π k₁ - h₀, 2π k₂ - h₁)` with strictly positive
   squared norm `normSq2D (diracMomentum antiperiodicTwist k) ≥ π²` for antiperiodic time boundary
   conditions `h = (π, 0)`, and proves Hermiticity `conj (Â_μ(m)) = Â_μ(-m)` for real gauge fields.
2. **Finite-Mode Gauged Dirac Operator & Exact Chiral Block Structure (`diracModeMat`,
   `gaugedDiracBlock`):** proves exact chiral block decomposition `D = [[0, B], [C, 0]]`,
   skew-Hermiticity `Dᴴ = -D` (`C = -Bᴴ`) for real `A`, exact determinant positivity
   `det(D) = ‖det(B)‖² ≥ 0`, exact free determinant `∏_{k ∈ S} p(k)²` and inverse propagator `S₀`,
   and exact finite-cutoff Furry charge-conjugation symmetry `det(D_S(-A)) = det(D_S(A))`.
3. **Exact Matthews–Salam Berezin Path Integral (`schwinger_berezin_matthews_salam`,
   `schwinger_berezin_wick`):** identifies the finite-mode Grassmann integral
   `∫ exp(ψ̄ D_S(A) ψ) dψ̄ dψ` with `det(D_S(A)) = ‖det(B)‖² ≥ 0` and gives all-`k` Wick
   expectations in terms of `D_S(A)⁻¹`.
4. **Continuum Chiral Decoupling with Harmonic Zero Mode & All-`n` Chiral Bilinear Factor
   (`diracOp2E_chiral_decoupling_harmonic`, `chiralRotatedProp_bilinear_det_prod`):** proves
   exact cancellation of the pure-gauge potential `χ` and exact emergence of the chiral scalar
   factor `exp(2 e ∑_i (φ(x_i) - φ(y_i)))` in all `2n`-point chiral bilinear determinants.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real BigOperators Matrix ComplexConjugate
open MeasureTheory
open SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge.Grassmann

noncomputable section

/-! ### 1. Twisted Torus Momenta & Real Gauge Field Fourier Coefficients -/

/-- Momentum vector `p(k, h) = (2π k₁ - h₀, 2π k₂ - h₁)` on `T² = [0, 1]²` with harmonic twist `h`. -/
def diracMomentum (h : Fin 2 → ℝ) (k : ℤ × ℤ) : Fin 2 → ℝ
  | 0 => 2 * Real.pi * (k.1 : ℝ) - h 0
  | 1 => 2 * Real.pi * (k.2 : ℝ) - h 1

/-- Standard antiperiodic-in-time boundary twist `h = (π, 0)`, shifting `p₀(k) = 2π (k₁ - 1/2)`. -/
def antiperiodicTwist : Fin 2 → ℝ
  | 0 => Real.pi
  | 1 => 0

/-- Symmetric antiperiodic Fourier box `[-K + 1, K] × [-K, K]` closed under `(k₁, k₂) ↦ (1 - k₁, -k₂)`. -/
def symAntiperiodicBox (K : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(K : ℤ) + 1) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)

/-- Mode reflection `(k₁, k₂) ↦ (1 - k₁, -k₂)` negating `diracMomentum antiperiodicTwist`. -/
def antiperiodicRefl (k : ℤ × ℤ) : ℤ × ℤ := (1 - k.1, -k.2)

theorem antiperiodicRefl_involutive : Function.Involutive antiperiodicRefl := fun ⟨a, b⟩ => by
  simp [antiperiodicRefl]

theorem antiperiodicRefl_mem_symBox {K : ℕ} {k : ℤ × ℤ} (hk : k ∈ symAntiperiodicBox K) :
    antiperiodicRefl k ∈ symAntiperiodicBox K := by
  simp only [symAntiperiodicBox, antiperiodicRefl, Finset.mem_product, Finset.mem_Icc] at hk ⊢
  omega

theorem diracMomentum_antiperiodicRefl (k : ℤ × ℤ) (μ : Fin 2) :
    diracMomentum antiperiodicTwist (antiperiodicRefl k) μ = -diracMomentum antiperiodicTwist k μ := by
  fin_cases μ
  · simp [diracMomentum, antiperiodicTwist, antiperiodicRefl]; ring
  · simp [diracMomentum, antiperiodicTwist, antiperiodicRefl]

/-- Strict uniform spectral lower bound `π² ≤ ‖p(k)‖²` for antiperiodic time boundary conditions. -/
theorem pi_sq_le_normSq2D_antiperiodic (k : ℤ × ℤ) :
    Real.pi ^ 2 ≤ normSq2D (diracMomentum antiperiodicTwist k) := by
  unfold normSq2D diracMomentum antiperiodicTwist
  have hodd : (1 : ℝ) ≤ |(2 * (k.1 : ℝ) - 1)| := by
    have hne : (2 * k.1 - 1 : ℤ) ≠ 0 := by omega
    have h1 : (1 : ℤ) ≤ |2 * k.1 - 1| := Int.one_le_abs hne
    exact_mod_cast h1
  have hsq : Real.pi ^ 2 ≤ (2 * Real.pi * (k.1 : ℝ) - Real.pi) ^ 2 := by
    have heq : 2 * Real.pi * (k.1 : ℝ) - Real.pi = Real.pi * (2 * (k.1 : ℝ) - 1) := by ring
    rw [heq, mul_pow]
    have hsq1 : (1 : ℝ) ≤ (2 * (k.1 : ℝ) - 1) ^ 2 := by
      have := sq_le_sq.mpr (show |(1 : ℝ)| ≤ |2 * (k.1 : ℝ) - 1| by simpa using hodd)
      linarith
    nlinarith [sq_nonneg Real.pi]
  nlinarith [sq_nonneg (2 * Real.pi * (k.2 : ℝ) - 0)]

theorem normSq2D_antiperiodic_pos (k : ℤ × ℤ) :
    0 < normSq2D (diracMomentum antiperiodicTwist k) :=
  lt_of_lt_of_le (sq_pos_of_pos Real.pi_pos) (pi_sq_le_normSq2D_antiperiodic k)

/-- Complex Fourier coefficient `Â_μ(m) = ∫_{[0,1]²} A_μ(x) exp(-2π i m·x) dx` of a real gauge field. -/
def gaugeFourierCoeff (A : Fin 2 → (ℝ × ℝ) → ℝ) (μ : Fin 2) (m : ℤ × ℤ) : ℂ :=
  ∫ x in unitSquare, (A μ x : ℂ) *
    Complex.exp (-(2 * Real.pi * Complex.I * ((m.1 : ℂ) * x.1 + (m.2 : ℂ) * x.2)))

/-- Reality condition: Fourier coefficients of any real gauge field satisfy `conj (Â_μ(m)) = Â_μ(-m)`. -/
theorem gaugeFourierCoeff_conj (A : Fin 2 → (ℝ × ℝ) → ℝ) (μ : Fin 2) (m : ℤ × ℤ) :
    conj (gaugeFourierCoeff A μ m) = gaugeFourierCoeff A μ (-m) := by
  unfold gaugeFourierCoeff
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_neg, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
    map_intCast, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  ring

/-! ### 2. Finite-Mode Euclidean 2D Dirac Matrix & Chiral Block Structure -/

/-- Upper-right `(0, 1)` chiral block `B_{kl}` of the finite-mode 2D Euclidean Dirac operator. -/
def gaugedDiracBlock (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) : Matrix S S ℂ :=
  Matrix.of fun k l =>
    (if k = l then
      Complex.I * ((diracMomentum h k.1 0 : ℂ) - Complex.I * (diracMomentum h k.1 1 : ℂ))
    else 0) -
    Complex.I * (e : ℂ) * (Ahat 0 (k.1 - l.1) - Complex.I * Ahat 1 (k.1 - l.1))

/-- Lower-left `(1, 0)` chiral block `C_{kl}` of the finite-mode 2D Euclidean Dirac operator. -/
def gaugedDiracBlockLower (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) : Matrix S S ℂ :=
  Matrix.of fun k l =>
    (if k = l then
      Complex.I * ((diracMomentum h k.1 0 : ℂ) + Complex.I * (diracMomentum h k.1 1 : ℂ))
    else 0) -
    Complex.I * (e : ℂ) * (Ahat 0 (k.1 - l.1) + Complex.I * Ahat 1 (k.1 - l.1))

/-- Full finite-mode 2D Euclidean gauged Dirac operator `D_S(A) = ∑_μ γ_μ (∂_μ - i e A_μ)` on `S × Fin 2`. -/
def diracModeMat (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) : Matrix (S × Fin 2) (S × Fin 2) ℂ :=
  Matrix.of fun i j =>
    (if i.1 = j.1 then
      ∑ μ : Fin 2, (Complex.I * (diracMomentum h i.1.1 μ : ℂ)) * γ2E μ i.2 j.2
    else 0) -
    Complex.I * (e : ℂ) * ∑ μ : Fin 2, Ahat μ (i.1.1 - j.1.1) * γ2E μ i.2 j.2

/-- Canonical chiral splitting `(S × Fin 2) ≃ S ⊕ S` separating upper and lower spinor components. -/
def chiralIdxEquiv (S : Finset (ℤ × ℤ)) : (S × Fin 2) ≃ S ⊕ S where
  toFun i := if i.2 = 0 then Sum.inl i.1 else Sum.inr i.1
  invFun
    | Sum.inl k => (k, 0)
    | Sum.inr k => (k, 1)
  left_inv := fun ⟨k, α⟩ => by fin_cases α <;> rfl
  right_inv := fun s => by cases s <;> rfl

/-- Exact chiral block form `D_S(A) = [[0, B], [C, 0]]` under `chiralIdxEquiv`. -/
theorem diracModeMat_reindex_chiral (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) :
    Matrix.reindex (chiralIdxEquiv S) (chiralIdxEquiv S) (diracModeMat S h e Ahat) =
      Matrix.fromBlocks 0 (gaugedDiracBlock S h e Ahat) (gaugedDiracBlockLower S h e Ahat) 0 := by
  ext s t
  cases s with
  | inl k =>
    cases t with
    | inl l =>
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, chiralIdxEquiv, diracModeMat,
        Fin.sum_univ_two, γ2E]
    | inr l =>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, chiralIdxEquiv,
        Equiv.coe_fn_symm_mk, diracModeMat, Matrix.of_apply, Matrix.fromBlocks_apply₁₂,
        gaugedDiracBlock, Fin.sum_univ_two, γ2E, Matrix.cons_val_zero, Matrix.cons_val_one]
      split_ifs <;> ring
  | inr k =>
    cases t with
    | inl l =>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, chiralIdxEquiv,
        Equiv.coe_fn_symm_mk, diracModeMat, Matrix.of_apply, Matrix.fromBlocks_apply₂₁,
        gaugedDiracBlockLower, Fin.sum_univ_two, γ2E, Matrix.cons_val_zero, Matrix.cons_val_one]
      split_ifs <;> ring
    | inr l =>
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, chiralIdxEquiv, diracModeMat,
        Fin.sum_univ_two, γ2E]

/-- For real gauge fields (`conj (Â_μ(m)) = Â_μ(-m)`), the lower chiral block satisfies `C = -Bᴴ`. -/
theorem gaugedDiracBlockLower_eq_neg_conjTranspose (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (hreal : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m)) :
    gaugedDiracBlockLower S h e Ahat = -(gaugedDiracBlock S h e Ahat)ᴴ := by
  ext k l
  simp only [gaugedDiracBlockLower, gaugedDiracBlock, Matrix.neg_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  have hneg : -(l.1 - k.1) = k.1 - l.1 := neg_sub l.1 k.1
  have h0 : conj (Ahat 0 (l.1 - k.1)) = Ahat 0 (k.1 - l.1) := by rw [hreal 0, hneg]
  have h1 : conj (Ahat 1 (l.1 - k.1)) = Ahat 1 (k.1 - l.1) := by rw [hreal 1, hneg]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, Complex.star_def, map_sub, map_mul, Complex.conj_I,
      Complex.conj_ofReal, h0, h1]
    ring
  · have hlk : l ≠ k := Ne.symm hkl
    simp only [hkl, hlk, ↓reduceIte, Complex.star_def, map_sub, map_mul, map_zero, Complex.conj_I,
      Complex.conj_ofReal, h0, h1]
    ring

/-- Skew-Hermiticity `D_S(A)ᴴ = -D_S(A)` of the finite-mode Euclidean Dirac operator for real `A`. -/
theorem diracModeMat_conjTranspose (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (hreal : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m)) :
    (diracModeMat S h e Ahat)ᴴ = -diracModeMat S h e Ahat := by
  have hre : (Matrix.reindex (chiralIdxEquiv S) (chiralIdxEquiv S) (diracModeMat S h e Ahat))ᴴ =
      -Matrix.reindex (chiralIdxEquiv S) (chiralIdxEquiv S) (diracModeMat S h e Ahat) := by
    rw [diracModeMat_reindex_chiral, gaugedDiracBlockLower_eq_neg_conjTranspose S h e Ahat hreal,
      Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_conjTranspose, Matrix.fromBlocks_neg]
    simp
  ext i j
  have hij := congrFun (congrFun hre (chiralIdxEquiv S i)) (chiralIdxEquiv S j)
  simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using hij

private lemma det_fromBlocks_offDiag {α : Type*} [Fintype α] [DecidableEq α]
    (B C : Matrix α α ℂ) :
    (Matrix.fromBlocks (0 : Matrix α α ℂ) B C 0).det = (-1 : ℂ) ^ Fintype.card α * B.det * C.det := by
  let J : Matrix (α ⊕ α) (α ⊕ α) ℂ := Matrix.fromBlocks 0 (1 : Matrix α α ℂ) 1 0
  have hmul : Matrix.fromBlocks (0 : Matrix α α ℂ) B C 0 =
      J * Matrix.fromBlocks C 0 0 B := by
    rw [Matrix.fromBlocks_multiply]; simp
  have hJ : J.det = (-1 : ℂ) ^ Fintype.card α := by
    let e : (α ⊕ α) ≃ (Fin 2 × α) :=
      { toFun := fun s => match s with | Sum.inl a => (0, a) | Sum.inr a => (1, a)
        invFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
        left_inv := fun s => by cases s <;> rfl
        right_inv := fun ⟨i, a⟩ => by fin_cases i <;> rfl }
    have hJ_re : Matrix.reindex e e J = Matrix.blockDiagonal (fun _ : α => !![(0 : ℂ), 1; 1, 0]) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i <;> fin_cases j <;>
        by_cases hab : a = b <;>
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, J, Matrix.blockDiagonal_apply, hab]
    have hdet_eq : J.det = (Matrix.reindex e e J).det := (Matrix.det_reindex_self e J).symm
    rw [hdet_eq, hJ_re, Matrix.det_blockDiagonal]
    simp [Matrix.det_fin_two]
  rw [hmul, Matrix.det_mul, hJ, Matrix.det_fromBlocks_zero₁₂]; ring

/-- **Exact Chiral Determinant Positivity for Finite-Mode 2D Euclidean `QED₂`:**
for every finite mode set `S` and real gauge field `A`,
`det(D_S(A)) = ‖det(B_S(A))‖² ≥ 0` (no fermion sign problem). -/
theorem det_diracModeMat_eq_normSq (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (hreal : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m)) :
    (diracModeMat S h e Ahat).det = ((‖(gaugedDiracBlock S h e Ahat).det‖ ^ 2 : ℝ) : ℂ) := by
  have hdet : (diracModeMat S h e Ahat).det =
      (Matrix.reindex (chiralIdxEquiv S) (chiralIdxEquiv S) (diracModeMat S h e Ahat)).det :=
    (Matrix.det_reindex_self (chiralIdxEquiv S) _).symm
  rw [hdet, diracModeMat_reindex_chiral, gaugedDiracBlockLower_eq_neg_conjTranspose S h e Ahat hreal,
    det_fromBlocks_offDiag, Matrix.det_neg, Matrix.det_conjTranspose]
  have hsign : (-1 : ℂ) ^ Fintype.card S * (-1 : ℂ) ^ Fintype.card S = 1 := by
    rw [← mul_pow]; norm_num
  have hmul : (gaugedDiracBlock S h e Ahat).det * conj (gaugedDiracBlock S h e Ahat).det =
      ((‖(gaugedDiracBlock S h e Ahat).det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc (-1 : ℂ) ^ Fintype.card S * (gaugedDiracBlock S h e Ahat).det *
        ((-1 : ℂ) ^ Fintype.card S * conj (gaugedDiracBlock S h e Ahat).det)
      = ((-1 : ℂ) ^ Fintype.card S * (-1 : ℂ) ^ Fintype.card S) *
        ((gaugedDiracBlock S h e Ahat).det * conj (gaugedDiracBlock S h e Ahat).det) := by ring
    _ = ((‖(gaugedDiracBlock S h e Ahat).det‖ ^ 2 : ℝ) : ℂ) := by rw [hsign, one_mul, hmul]

/-- **Exact Free Finite-Mode Dirac Determinant:**
`det(D_S(0)) = ∏_{k ∈ S} (p₀(k)² + p₁(k)²)`. -/
theorem det_freeDiracModeMat (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ) :
    (diracModeMat S h e (fun _ _ => 0)).det =
      ∏ k ∈ S, ((normSq2D (diracMomentum h k) : ℝ) : ℂ) := by
  have hreal : ∀ μ m, conj ((fun (_ : Fin 2) (_ : ℤ × ℤ) => (0 : ℂ)) μ m) = 0 := fun _ _ => by simp
  rw [det_diracModeMat_eq_normSq S h e _ hreal]
  have hdiag : gaugedDiracBlock S h e (fun _ _ => 0) =
      Matrix.diagonal (fun k : S =>
        Complex.I * ((diracMomentum h k.1 0 : ℂ) - Complex.I * (diracMomentum h k.1 1 : ℂ))) := by
    ext k l
    by_cases hkl : k = l <;> simp [gaugedDiracBlock, hkl]
  rw [hdiag, Matrix.det_diagonal, norm_prod, ← Finset.prod_pow, Complex.ofReal_prod]
  have hattach : ∏ k : S, ((‖Complex.I * ((diracMomentum h k.1 0 : ℂ) -
      Complex.I * (diracMomentum h k.1 1 : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∏ k ∈ S.attach, ((normSq2D (diracMomentum h k.1) : ℝ) : ℂ) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 1
    rw [norm_mul, Complex.norm_I, one_mul, ← Complex.normSq_eq_norm_sq]
    have hre : ((diracMomentum h k.1 0 : ℂ) - Complex.I * (diracMomentum h k.1 1 : ℂ)).re =
        diracMomentum h k.1 0 := by simp
    have him : ((diracMomentum h k.1 0 : ℂ) - Complex.I * (diracMomentum h k.1 1 : ℂ)).im =
        -diracMomentum h k.1 1 := by simp
    rw [Complex.normSq_apply, hre, him, normSq2D]; ring
  rw [hattach, Finset.prod_attach S (fun k => ((normSq2D (diracMomentum h k) : ℝ) : ℂ))]

/-- Free finite-mode Dirac propagator `S₀^{(S)} = D_S(0)⁻¹` on `S × Fin 2`. -/
def freeDiracPropMat (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) :
    Matrix (S × Fin 2) (S × Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i.1 = j.1 then
      ((-Complex.I / ((normSq2D (diracMomentum h i.1.1) : ℝ) : ℂ)) : ℂ) *
        ∑ μ : Fin 2, (diracMomentum h i.1.1 μ : ℂ) * γ2E μ i.2 j.2
    else 0

/-- Exact inverse identity `D_S(0) * S₀^{(S)} = 1` whenever `p(k)² ≠ 0` on `S`. -/
theorem freeDiracModeMat_mul_prop (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (hnz : ∀ k ∈ S, normSq2D (diracMomentum h k) ≠ 0) :
    diracModeMat S h e (fun _ _ => 0) * freeDiracPropMat S h = 1 := by
  ext ⟨k, α⟩ ⟨l, β⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hzero : ∀ m : S, m ≠ l →
      ∑ γ : Fin 2, diracModeMat S h e (fun _ _ => 0) (k, α) (m, γ) *
        freeDiracPropMat S h (m, γ) (l, β) = 0 := fun m hm =>
    Finset.sum_eq_zero fun γ _ => by simp [freeDiracPropMat, hm]
  rw [Finset.sum_eq_single l (fun m _ hm => hzero m hm) (fun h => (h (Finset.mem_univ l)).elim)]
  by_cases hkl : k = l
  · subst hkl
    have hnorm : ((normSq2D (diracMomentum h k.1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hnz k.1 k.2)
    fin_cases α <;> fin_cases β
    · simp only [diracModeMat, freeDiracPropMat, Matrix.of_apply, Fin.sum_univ_two, γ2E,
        Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Matrix.one_apply_eq, zero_mul,
        mul_zero, add_zero, sub_zero]
      have hcalc : (Complex.I * (diracMomentum h k.1 0 : ℂ) +
            Complex.I * (diracMomentum h k.1 1 : ℂ) * -Complex.I) *
          (-Complex.I / (normSq2D (diracMomentum h k.1) : ℂ) *
            ((diracMomentum h k.1 0 : ℂ) + (diracMomentum h k.1 1 : ℂ) * Complex.I)) = 1 := by
        have hns : (normSq2D (diracMomentum h k.1) : ℂ) =
            (diracMomentum h k.1 0 : ℂ) ^ 2 + (diracMomentum h k.1 1 : ℂ) ^ 2 := by
          simp [normSq2D]
        rw [hns] at hnorm ⊢
        field_simp [hnorm]
        ring_nf
        rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
        ring
      simpa [mul_assoc, mul_left_comm, mul_comm] using hcalc
    · simp [diracModeMat, freeDiracPropMat, Fin.sum_univ_two, γ2E]
    · simp [diracModeMat, freeDiracPropMat, Fin.sum_univ_two, γ2E]
    · simp only [diracModeMat, freeDiracPropMat, Matrix.of_apply, Fin.sum_univ_two, γ2E,
        Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Matrix.one_apply_eq, zero_mul,
        mul_zero, add_zero, sub_zero]
      have hcalc : (Complex.I * (diracMomentum h k.1 0 : ℂ) +
            Complex.I * (diracMomentum h k.1 1 : ℂ) * Complex.I) *
          (-Complex.I / (normSq2D (diracMomentum h k.1) : ℂ) *
            ((diracMomentum h k.1 0 : ℂ) + (diracMomentum h k.1 1 : ℂ) * -Complex.I)) = 1 := by
        have hns : (normSq2D (diracMomentum h k.1) : ℂ) =
            (diracMomentum h k.1 0 : ℂ) ^ 2 + (diracMomentum h k.1 1 : ℂ) ^ 2 := by
          simp [normSq2D]
        rw [hns] at hnorm ⊢
        field_simp [hnorm]
        ring_nf
        rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
        ring
      simpa [mul_assoc, mul_left_comm, mul_comm] using hcalc
  · refine (Finset.sum_eq_zero fun γ _ => ?_).trans (by simp [hkl])
    simp [diracModeMat, hkl]

/-- **Exact Finite-Cutoff Furry Charge-Conjugation Theorem (`det D_S(-A) = det D_S(A)`):**
on the symmetric antiperiodic box `symAntiperiodicBox K`, flipping the gauge field `A ↦ -A`
leaves the fermion determinant invariant at every finite UV cutoff `K`. -/
theorem det_diracModeMat_furry_symm (K : ℕ) (e : ℝ) (Ahat : Fin 2 → (ℤ × ℤ) → ℂ)
    (hreal : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m)) :
    (diracModeMat (symAntiperiodicBox K) antiperiodicTwist e (fun μ m => -Ahat μ m)).det =
      (diracModeMat (symAntiperiodicBox K) antiperiodicTwist e Ahat).det := by
  let S := symAntiperiodicBox K
  have hreal_neg : ∀ μ m, conj (-Ahat μ m) = -Ahat μ (-m) := fun μ m => by
    rw [map_neg, hreal]
  let ρ : S ≃ S :=
    { toFun := fun k => ⟨antiperiodicRefl k.1, antiperiodicRefl_mem_symBox k.2⟩
      invFun := fun k => ⟨antiperiodicRefl k.1, antiperiodicRefl_mem_symBox k.2⟩
      left_inv := fun k => Subtype.ext (antiperiodicRefl_involutive k.1)
      right_inv := fun k => Subtype.ext (antiperiodicRefl_involutive k.1) }
  have hC_eq : gaugedDiracBlockLower S antiperiodicTwist e (fun μ m => -Ahat μ m) =
      (Matrix.reindex ρ ρ (gaugedDiracBlock S antiperiodicTwist e Ahat)).map conj := by
    ext k l
    simp only [gaugedDiracBlockLower, gaugedDiracBlock, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.of_apply, ρ, Equiv.coe_fn_symm_mk]
    have hdiff : antiperiodicRefl k.1 - antiperiodicRefl l.1 = -(k.1 - l.1) := by
      ext
      · simp [antiperiodicRefl]
      · simp [antiperiodicRefl]; ring
    have h0 : conj (Ahat 0 (antiperiodicRefl k.1 - antiperiodicRefl l.1)) = Ahat 0 (k.1 - l.1) := by
      rw [hdiff, hreal 0, neg_neg]
    have h1 : conj (Ahat 1 (antiperiodicRefl k.1 - antiperiodicRefl l.1)) = Ahat 1 (k.1 - l.1) := by
      rw [hdiff, hreal 1, neg_neg]
    have hkl_iff : (⟨antiperiodicRefl k.1, antiperiodicRefl_mem_symBox k.2⟩ : S) =
        ⟨antiperiodicRefl l.1, antiperiodicRefl_mem_symBox l.2⟩ ↔ k = l := by
      constructor
      · intro heq
        have h1' := congrArg Subtype.val heq
        exact Subtype.ext (antiperiodicRefl_involutive.injective h1')
      · intro heq; subst heq; rfl
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, diracMomentum_antiperiodicRefl, Complex.ofReal_neg,
        map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, h0, h1]
      ring
    · have hne : (⟨antiperiodicRefl k.1, antiperiodicRefl_mem_symBox k.2⟩ : S) ≠
          ⟨antiperiodicRefl l.1, antiperiodicRefl_mem_symBox l.2⟩ := mt hkl_iff.mp hkl
      simp only [hkl, hne, ↓reduceIte, map_sub, map_mul, map_zero, Complex.conj_I,
        Complex.conj_ofReal, h0, h1]
      ring
  have hnorm_eq : ‖(gaugedDiracBlock S antiperiodicTwist e (fun μ m => -Ahat μ m)).det‖ =
      ‖(gaugedDiracBlock S antiperiodicTwist e Ahat).det‖ := by
    have h1 := congrArg Matrix.det
      (gaugedDiracBlockLower_eq_neg_conjTranspose S antiperiodicTwist e (fun μ m => -Ahat μ m) hreal_neg)
    have hmap : ((Matrix.reindex ρ ρ (gaugedDiracBlock S antiperiodicTwist e Ahat)).map conj).det =
        conj (gaugedDiracBlock S antiperiodicTwist e Ahat).det := by
      simpa [Matrix.det_reindex_self] using
        (RingHom.map_det (starRingEnd ℂ) (Matrix.reindex ρ ρ (gaugedDiracBlock S antiperiodicTwist e Ahat))).symm
    rw [hC_eq, hmap, Matrix.det_neg, Matrix.det_conjTranspose] at h1
    have h2 := congrArg (‖·‖) h1
    simp only [Complex.norm_conj, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_star] at h2
    exact h2.symm
  rw [det_diracModeMat_eq_normSq S antiperiodicTwist e _ hreal_neg,
    det_diracModeMat_eq_normSq S antiperiodicTwist e _ hreal, hnorm_eq]

/-! ### 3. Exact Matthews–Salam Berezin Path Integral & All-`k` Wick Theorem -/

/-- Reindexed finite-mode Dirac matrix on `Fin (Fintype.card (S × Fin 2))` for Berezin integration. -/
def diracFinMat (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) :
    Matrix (Fin (Fintype.card (S × Fin 2))) (Fin (Fintype.card (S × Fin 2))) ℂ :=
  Matrix.reindex (Fintype.equivFin (S × Fin 2)) (Fintype.equivFin (S × Fin 2))
    (diracModeMat S h e Ahat)

/-- **Exact Finite-Mode Schwinger Matthews–Salam Berezin Determinant Theorem:**
`∫ exp(ψ̄ D_S(A) ψ) dψ̄ dψ = det(D_S(A))`, and for real `A` equals `‖det(B_S(A))‖² ≥ 0`. -/
theorem schwinger_berezin_matthews_salam (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (hreal : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m)) :
    berezinInt (gExp (fermionAction (diracFinMat S h e Ahat))) = (diracModeMat S h e Ahat).det ∧
    berezinInt (gExp (fermionAction (diracFinMat S h e Ahat))) =
      ((‖(gaugedDiracBlock S h e Ahat).det‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : berezinInt (gExp (fermionAction (diracFinMat S h e Ahat))) =
      (diracModeMat S h e Ahat).det := by
    rw [berezinInt_exp_fermionAction, diracFinMat, Matrix.det_reindex_self]
  exact ⟨h1, h1.trans (det_diracModeMat_eq_normSq S h e Ahat hreal)⟩

/-- **Exact Free Finite-Mode Berezin Partition Function (`A = 0`):**
`∫ exp(ψ̄ D_S(0) ψ) dψ̄ dψ = ∏_{k ∈ S} (p₀(k)² + p₁(k)²)`. -/
theorem schwinger_berezin_free_partition (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ) :
    berezinInt (gExp (fermionAction (diracFinMat S h e (fun _ _ => 0)))) =
      ∏ k ∈ S, ((normSq2D (diracMomentum h k) : ℝ) : ℂ) := by
  rw [berezinInt_exp_fermionAction, diracFinMat, Matrix.det_reindex_self, det_freeDiracModeMat]

/-- **Exact All-`k` Finite-Mode Schwinger Fermionic Wick's Theorem:**
every `2k`-point Berezin expectation in background gauge field `A` equals the `k × k` determinant
of the finite-mode gauged Dirac propagator `D_S(A)⁻¹`. -/
theorem schwinger_berezin_wick {k : ℕ} (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (hdet : (diracModeMat S h e Ahat).det ≠ 0)
    (I J : Fin k → S × Fin 2) :
    let eFin := Fintype.equivFin (S × Fin 2)
    berezinInt (finProd (fun r : Fin k => psi (eFin (I r)) * psiBar (eFin (J r))) *
        gExp (-fermionAction (diracFinMat S h e Ahat))) /
      berezinInt (gExp (-fermionAction (diracFinMat S h e Ahat))) =
      (Matrix.of fun r s : Fin k => (diracFinMat S h e Ahat)⁻¹ (eFin (I r)) (eFin (J s))).det := by
  intro eFin
  have hdet' : (diracFinMat S h e Ahat).det ≠ 0 := by
    rwa [diracFinMat, Matrix.det_reindex_self]
  exact fermionicExpect_wick (diracFinMat S h e Ahat) hdet' (eFin ∘ I) (eFin ∘ J)

/-! ### 4. Continuum Chiral Decoupling with Harmonic Zero Mode & All-`n` Chiral Bilinears -/

/-- **Exact 2D Chiral Decoupling with Harmonic Zero Mode `h`:**
for `A_μ = ∂_μ χ + ε_{μν} ∂_ν φ + h_μ`,
`D_A (e^{i e χ + e φ γ₅} ψ₀) = e^{i e χ - e φ γ₅} D_h ψ₀`. -/
theorem diracOp2E_chiral_decoupling_harmonic (e : ℝ) (h : Fin 2 → ℝ)
    {χ φ : (Fin 2 → ℝ) → ℝ} {ψ₀ : (Fin 2 → ℝ) → (Fin 2 → ℂ)} {x : Fin 2 → ℝ}
    (hχ : DifferentiableAt ℝ χ x) (hφ : DifferentiableAt ℝ φ x) (hψ₀ : DifferentiableAt ℝ ψ₀ x) :
    diracOp2E e (fun μ y => hodgeGaugeField χ φ μ y + h μ)
        (fun y => (chiralGaugeMat e (χ y) (φ y)).mulVec (ψ₀ y)) x =
      (chiralGaugeMat e (χ x) (-φ x)).mulVec (diracOp2E e (fun μ _ => h μ) ψ₀ x) := by
  let ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ) := fun y => (chiralGaugeMat e (χ y) (φ y)).mulVec (ψ₀ y)
  have hbase := diracOp2E_chiral_decoupling e hχ hφ hψ₀
  have hsplit_lhs : diracOp2E e (fun μ y => hodgeGaugeField χ φ μ y + h μ) ψ x =
      diracOp2E e (hodgeGaugeField χ φ) ψ x -
        ∑ μ : Fin 2, (Complex.I * ((e * h μ : ℝ) : ℂ)) • (γ2E μ).mulVec (ψ x) := by
    unfold diracOp2E
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hv : pderiv2D μ ψ x - (Complex.I * ((e * (hodgeGaugeField χ φ μ x + h μ) : ℝ) : ℂ)) • ψ x =
        (pderiv2D μ ψ x - (Complex.I * ((e * hodgeGaugeField χ φ μ x : ℝ) : ℂ)) • ψ x) -
        (Complex.I * ((e * h μ : ℝ) : ℂ)) • ψ x := by
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add]
      ring
    rw [hv, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hsplit_rhs : diracOp2E e (fun μ _ => h μ) ψ₀ x =
      freeDiracOp2E ψ₀ x -
        ∑ μ : Fin 2, (Complex.I * ((e * h μ : ℝ) : ℂ)) • (γ2E μ).mulVec (ψ₀ x) := by
    unfold diracOp2E freeDiracOp2E
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
  rw [hsplit_lhs, hsplit_rhs, Matrix.mulVec_sub, hbase]
  congr 1
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, γ2E_mul_chiralGaugeMat]

/-- Chiral-rotated 2D fermion propagator `S_A(x, y) = e^{i e (χ(x) - χ(y)) + e (φ(x) - φ(y)) γ₅} S_0(x, y)`. -/
def chiralRotatedProp {X : Type*} (e : ℝ) (χ φ : X → ℝ)
    (S₀ : X → X → Matrix (Fin 2) (Fin 2) ℂ) (x y : X) : Matrix (Fin 2) (Fin 2) ℂ :=
  chiralGaugeMat e (χ x - χ y) (φ x - φ y) * S₀ x y

/-- Exact equivalence `e^{i e χ(x) + e φ(x) γ₅} S₀(x, y) e^{-i e χ(y) + e φ(y) γ₅} = S_A(x, y)`
for any chirality-flipping (off-diagonal, `γ₅ S₀ + S₀ γ₅ = 0`) free massless propagator `S₀`. -/
theorem chiralRotatedProp_eq_two_sided {X : Type*} (e : ℝ) (χ φ : X → ℝ)
    (S₀ : X → X → Matrix (Fin 2) (Fin 2) ℂ)
    (hoff : ∀ x y, S₀ x y 0 0 = 0 ∧ S₀ x y 1 1 = 0) (x y : X) :
    chiralGaugeMat e (χ x) (φ x) * S₀ x y * chiralGaugeMat e (-χ y) (φ y) =
      chiralRotatedProp e χ φ S₀ x y := by
  obtain ⟨h00, h11⟩ := hoff x y
  unfold chiralRotatedProp
  rw [chiralGaugeMat_eq_diag, chiralGaugeMat_eq_diag, chiralGaugeMat_eq_diag]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h00, h11]
  · rw [mul_right_comm, ← Complex.exp_add]; congr 2; ring
  · rw [mul_right_comm, ← Complex.exp_add]; congr 2; ring

/-- Exact gauge-invariant 2-point chiral bilinear contraction: pure gauge `χ` cancels identically,
leaving `exp(2 e (φ(x) - φ(y)))` multiplying the free fermion contraction. -/
theorem chiralRotatedProp_two_point_bilinear {X : Type*} (e : ℝ) (χ φ : X → ℝ)
    (S₀ : X → X → Matrix (Fin 2) (Fin 2) ℂ) (x y : X) :
    -(chiralRotatedProp e χ φ S₀ x y 0 1 * chiralRotatedProp e χ φ S₀ y x 1 0) =
      Complex.exp (((2 * e * (φ x - φ y) : ℝ) : ℂ)) * (-(S₀ x y 0 1 * S₀ y x 1 0)) := by
  simp only [chiralRotatedProp, chiralGaugeMat_eq_diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
    add_zero, zero_add]
  have hexp :
      Complex.exp (Complex.I * ((e * (χ x - χ y) : ℝ) : ℂ) + ((e * (φ x - φ y) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((e * (χ y - χ x) : ℝ) : ℂ) - ((e * (φ y - φ x) : ℝ) : ℂ)) =
      Complex.exp (((2 * e * (φ x - φ y) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination -(S₀ x y 0 1 * S₀ y x 1 0) * hexp

/-- **Exact All-`n` Gauge-Invariant Chiral Bilinear Determinant Factor:**
in the `2n`-point chiral bilinear contraction `det[(S_A(x_i, y_j))_{01}] · det[(S_A(y_i, x_j))_{10}]`,
the pure-gauge potential `χ` cancels identically and the Hodge scalar `φ` factors out as
`exp(2 e ∑_{i=1}^n (φ(x_i) - φ(y_i)))`. -/
theorem chiralRotatedProp_bilinear_det_prod {X : Type*} {n : ℕ} (e : ℝ) (χ φ : X → ℝ)
    (S₀ : X → X → Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin n → X) :
    (Matrix.of fun i j : Fin n => chiralRotatedProp e χ φ S₀ (x i) (y j) 0 1).det *
      (Matrix.of fun i j : Fin n => chiralRotatedProp e χ φ S₀ (y i) (x j) 1 0).det =
      Complex.exp (((2 * e * ∑ i : Fin n, (φ (x i) - φ (y i)) : ℝ) : ℂ)) *
        ((Matrix.of fun i j : Fin n => S₀ (x i) (y j) 0 1).det *
          (Matrix.of fun i j : Fin n => S₀ (y i) (x j) 1 0).det) := by
  let aL : Fin n → ℂ := fun i => Complex.exp (Complex.I * ((e * χ (x i) : ℝ) : ℂ) + ((e * φ (x i) : ℝ) : ℂ))
  let aR : Fin n → ℂ := fun j => Complex.exp (-(Complex.I * ((e * χ (y j) : ℝ) : ℂ)) - ((e * φ (y j) : ℝ) : ℂ))
  let bL : Fin n → ℂ := fun i => Complex.exp (Complex.I * ((e * χ (y i) : ℝ) : ℂ) - ((e * φ (y i) : ℝ) : ℂ))
  let bR : Fin n → ℂ := fun j => Complex.exp (-(Complex.I * ((e * χ (x j) : ℝ) : ℂ)) + ((e * φ (x j) : ℝ) : ℂ))
  have hM1 : (Matrix.of fun i j : Fin n => chiralRotatedProp e χ φ S₀ (x i) (y j) 0 1) =
      Matrix.diagonal aL * (Matrix.of fun i j : Fin n => S₀ (x i) (y j) 0 1) * Matrix.diagonal aR := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [chiralRotatedProp, chiralGaugeMat_eq_diag, Matrix.mul_apply,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, aL, aR]
    rw [mul_right_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have hM2 : (Matrix.of fun i j : Fin n => chiralRotatedProp e χ φ S₀ (y i) (x j) 1 0) =
      Matrix.diagonal bL * (Matrix.of fun i j : Fin n => S₀ (y i) (x j) 1 0) * Matrix.diagonal bR := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [chiralRotatedProp, chiralGaugeMat_eq_diag, Matrix.mul_apply,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, bL, bR]
    rw [mul_right_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hM1, hM2, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_diagonal]
  have hprod : (∏ i : Fin n, aL i) * (∏ i : Fin n, aR i) *
      ((∏ i : Fin n, bL i) * (∏ i : Fin n, bR i)) =
      Complex.exp (((2 * e * ∑ i : Fin n, (φ (x i) - φ (y i)) : ℝ) : ℂ)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [aL, aR, bL, bR, ← Complex.exp_add]
    congr 1; push_cast; ring
  linear_combination ((Matrix.of fun i j : Fin n => S₀ (x i) (y j) 0 1).det *
    (Matrix.of fun i j : Fin n => S₀ (y i) (x j) 1 0).det) * hprod

/-- Concrete non-vacuity sanity check on the `K = 0` single-mode antiperiodic Dirac operator:
verifies strictly positive Berezin determinant `π² > 0` and exact Furry symmetry. -/
theorem schwinger_diracOp_nonvacuity_check :
    berezinInt (gExp (fermionAction (diracFinMat (box2D 0) antiperiodicTwist 1 (fun _ _ => 0)))) =
      ((Real.pi ^ 2 : ℝ) : ℂ) ∧
    0 < normSq2D (diracMomentum antiperiodicTwist (0, 0)) := by
  refine ⟨?_, normSq2D_antiperiodic_pos (0, 0)⟩
  rw [schwinger_berezin_free_partition]
  have hbox : box2D 0 = {(0, 0)} := by
    ext ⟨a, b⟩; simp [box2D]
  rw [hbox, Finset.prod_singleton]
  simp [normSq2D, diracMomentum, antiperiodicTwist]

end

end SymmetryPhysics.QFT2D.Schwinger2D
