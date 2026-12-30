/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerCauchyDet
import SymmetryPhysics.QFT2D.Schwinger2D.ColemanBosonization
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.TorusDiracSpectrum
import SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi.CriticalThreshold4Pi

/-!
# Plane `β² = 4π` Cauchy-Determinant Neutral Gas, Twisted Torus Dirac Operator & Half-Period Obstruction

Establishes the exact plane-vs-torus algebraic and spectral foundations at `β² = 4π`:

1. **Plane `ℝ²` / `ℂ` Neutral `β² = 4π` Coulomb-Gas ↔ Squared Cauchy Determinant Identity
   (`planeCoulombGasWeight`, `planeCoulombGasWeight_eq_norm_det_cauchyMatrix_sq`,
   `planeCoulombGas_eq_freeDirac_bilinear_det`):**
   for every `n ≥ 0` and pairwise distinct `(x₁, ..., x_n; y₁, ..., y_n)` in `ℝ²`, proves the exact
   order-by-order identity matching the `2n`-point neutral `β² = 4π` Coulomb-gas Boltzmann weight
   `exp(-4π E(G₀; x, y)) = ∏_{i<j} |z_i - z_j|² |w_i - w_j|² / ∏_{i,j} |z_i - w_j|²`
   to the squared Cauchy determinant `|det(1 / (z_i - w_j))|²` and the `2n`-point free massless
   Dirac chiral-bilinear determinant on `ℝ²`.
2. **Twisted Massive 2D Dirac Operator & Berezin Ratio on `T²(L₁, L₂)` (`torusLapEig`,
   `apLapEig`, `apLapEig_ge_gap`, `torusMassiveDiracMat`, `det_torusMassiveDiracMat`,
   `berezin_massiveDirac_ratio`):**
   for every twist `β ∈ ℝ²` (in particular antiperiodic `apTwist = (1/2, 1/2)`, which has strict
   spectral gap `(π/L₁)² + (π/L₂)² > 0` and zero Dirac zero modes), constructs the finite-mode
   massive Dirac operator `D_S(m) = D_S(0) + m I` and proves the exact Berezin determinant ratio
   `det(D_S(m)) / det(D_S(0)) = ∏_{k ∈ S} (1 + m² / λ_k(β))`.
3. **Torus Half-Period Obstruction (`szegoKernelCutoff`,
   `szegoKernelCutoff_antiperiodic_halfPeriod_eq_zero`,
   `torus_single_antiperiodic_ne_bosonic_gas`):**
   proves that on `T²(L₁, L₂)` the single antiperiodic Szegő kernel vanishes identically at the
   half-period `(L₁/2, L₂/2)` for every inversion-symmetric cutoff `symAPBox N`, whereas
   `exp(4π unitGreenHeat m δ (1/2, 1/2) (0, 0)) > 0`.

**Scope honesty (Plane vs. Torus):** The plain Cauchy-determinant match with the Gaussian neutral
Coulomb gas holds strictly on the **plane `ℝ²`**. On the **torus `T²`**, the single antiperiodic
Dirac determinant does **not** equal the bosonic Gaussian neutral gas (as witnessed rigorously by
the half-period zero); on `T²`, bosonization matches the Gaussian neutral gas only after averaging
over all flat boundary twists `α ∈ [0, 1)²` weighted by the massless determinant `|ϑ₁/η|²`
(not formalized here), and boson vs. fermion momentum cutoffs differ by a finite factor `exp(c m²)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi

open scoped Real ENNReal BigOperators Matrix ComplexConjugate
open MeasureTheory
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.LatticeGauge.Grassmann

noncomputable section

/-! ### 1. Exact Plane `ℝ²` Neutral `β² = 4π` Coulomb-Gas ↔ Squared Cauchy Determinant -/

/-- Exact `2n`-point neutral `β² = 4π` Coulomb-gas Boltzmann weight on the Euclidean plane `ℝ²`:
`W_{2n}(x; y) = exp(-4π (∑_{i<j} G₀(x_i, x_j) + ∑_{i<j} G₀(y_i, y_j) - ∑_{i,j} G₀(x_i, y_j)))`. -/
def planeCoulombGasWeight {n : ℕ} (x y : Fin n → ℝ × ℝ) : ℝ :=
  Real.exp (-(colemanBeta ^ 2 * neutralPairEnergy masslessGreen2D x y))

/-- **Exact Order-by-Order (`n ≥ 0`) Plane `ℝ²` Cauchy–Coulomb-Gas Identity:**
for every `n : ℕ` and pairwise distinct `x, y : Fin n → ℝ × ℝ`, the neutral `β² = 4π` Coulomb-gas
Boltzmann weight equals the squared Cauchy determinant and the explicit cross-ratio product
`∏_{i<j} ‖z_i - z_j‖² ‖w_i - w_j‖² / ∏_{i,j} ‖z_i - w_j‖²`. -/
theorem planeCoulombGasWeight_eq_norm_det_cauchyMatrix_sq {n : ℕ} (x y : Fin n → ℝ × ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j : Fin n, x i ≠ y j) :
    planeCoulombGasWeight x y = ‖(cauchyMatrix (zOfPt ∘ x) (zOfPt ∘ y)).det‖ ^ 2 ∧
    planeCoulombGasWeight x y =
      (upperPairProd n (fun i j => ‖zOfPt (x i) - zOfPt (x j)‖ ^ 2) *
        upperPairProd n (fun i j => ‖zOfPt (y i) - zOfPt (y j)‖ ^ 2)) /
      (∏ i : Fin n, ∏ j : Fin n, ‖zOfPt (x i) - zOfPt (y j)‖ ^ 2) := by
  have hc := cauchyDet_mul_exp_masslessGreen2D x y hx hy hxy
  have h1 : planeCoulombGasWeight x y = ‖(cauchyMatrix (zOfPt ∘ x) (zOfPt ∘ y)).det‖ ^ 2 := by
    unfold planeCoulombGasWeight
    rw [colemanBeta_sq, Real.exp_neg]
    have hpos : Real.exp (4 * Real.pi * neutralPairEnergy masslessGreen2D x y) ≠ 0 :=
      (Real.exp_pos _).ne'
    calc (Real.exp (4 * Real.pi * neutralPairEnergy masslessGreen2D x y))⁻¹
        = (‖(cauchyMatrix (zOfPt ∘ x) (zOfPt ∘ y)).det‖ ^ 2 *
            Real.exp (4 * Real.pi * neutralPairEnergy masslessGreen2D x y)) *
          (Real.exp (4 * Real.pi * neutralPairEnergy masslessGreen2D x y))⁻¹ := by rw [hc, one_mul]
      _ = ‖(cauchyMatrix (zOfPt ∘ x) (zOfPt ∘ y)).det‖ ^ 2 := by field_simp [hpos]
  refine ⟨h1, h1.trans ?_⟩
  simpa [Function.comp_apply] using
    norm_det_cauchyMatrix_sq (zOfPt ∘ x) (zOfPt ∘ y) (fun i j => sub_ne_zero.mp (zOfPt_sub_ne_zero (hxy i j)))

/-- **Exact Order-by-Order (`n ≥ 0`) Plane `ℝ²` Free Massive Fermion ↔ Neutral `β² = 4π` Dipole Gas:**
for every `n : ℕ`, `m : ℝ`, and pairwise distinct `x, y : Fin n → ℝ × ℝ`, the `n`-dipole neutral
`β² = 4π` Coulomb-gas integrand with fugacity `m / (2π)` equals the `2n`-th order mass-perturbation
chiral-bilinear fermion determinant on `ℝ²`. -/
theorem planeCoulombGas_eq_freeDirac_bilinear_det {n : ℕ} (m : ℝ) (x y : Fin n → ℝ × ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j : Fin n, x i ≠ y j) :
    (((m / (2 * Real.pi)) ^ (2 * n) / ((n.factorial : ℝ) ^ 2) * planeCoulombGasWeight x y : ℝ) : ℂ) =
      ((m ^ (2 * n) / ((n.factorial : ℝ) ^ 2) : ℝ) : ℂ) *
        ((-1 : ℂ) ^ n *
          (Matrix.of fun i j : Fin n => freeDiracPropR2 (x i) (y j) 0 1).det *
          (Matrix.of fun i j : Fin n => freeDiracPropR2 (y i) (x j) 1 0).det) := by
  rw [(planeCoulombGasWeight_eq_norm_det_cauchyMatrix_sq x y hx hy hxy).1,
    freeDiracPropR2_bilinear_det x y hxy, ← Complex.ofReal_mul]
  congr 1
  rw [div_pow, div_pow, one_pow]; ring

/-! ### 2. Twisted Massive 2D Euclidean Dirac Operator & Berezin Determinant Ratio on `T²(L₁, L₂)` -/

/-- Antiperiodic spin structure `ν = (1/2, 1/2)` on `T²(L₁, L₂)` (no Dirac zero modes). -/
def apTwist : ℝ × ℝ := (1 / 2, 1 / 2)

/-- Twisted 2D Euclidean Laplacian eigenvalue `λ_k(β) = (2π(k₁ + β₁)/L₁)² + (2π(k₂ + β₂)/L₂)²`. -/
def torusLapEig (L₁ L₂ : ℝ) (β : ℝ × ℝ) (k : ℤ × ℤ) : ℝ :=
  (2 * Real.pi * ((k.1 : ℝ) + β.1) / L₁) ^ 2 + (2 * Real.pi * ((k.2 : ℝ) + β.2) / L₂) ^ 2

/-- Antiperiodic (`ν = (1/2, 1/2)`) 2D Euclidean Laplacian eigenvalue on `T²(L₁, L₂)`. -/
def apLapEig (L₁ L₂ : ℝ) (k : ℤ × ℤ) : ℝ := torusLapEig L₁ L₂ apTwist k

theorem torusLapEig_eq_normSq_diracEigRect (L₁ L₂ : ℝ) (β : ℝ × ℝ) (k : ℤ × ℤ) :
    torusLapEig L₁ L₂ β k = ‖diracEigRect L₁ L₂ β (0, 0) k.1 k.2‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [diracEigRect, add_zero, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add]
  unfold torusLapEig; ring

theorem torusLapEig_nonneg (L₁ L₂ : ℝ) (β : ℝ × ℝ) (k : ℤ × ℤ) : 0 ≤ torusLapEig L₁ L₂ β k := by
  unfold torusLapEig; positivity

theorem torusLapEig_swap (L₁ L₂ : ℝ) (β : ℝ × ℝ) (k : ℤ × ℤ) :
    torusLapEig L₂ L₁ (β.2, β.1) (k.2, k.1) = torusLapEig L₁ L₂ β k := by
  unfold torusLapEig; ring

/-- Strict uniform spectral gap `(π / L₁)² + (π / L₂)² ≤ apLapEig L₁ L₂ k` for all `k ∈ ℤ²`. -/
theorem apLapEig_ge_gap (L₁ L₂ : ℝ) (k : ℤ × ℤ) :
    (Real.pi / L₁) ^ 2 + (Real.pi / L₂) ^ 2 ≤ apLapEig L₁ L₂ k := by
  have hhalf : ∀ n : ℤ, (1 / 4 : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := fun n => by
    have hodd : (1 : ℝ) ≤ |(2 * (n : ℝ) + 1)| := by
      have hne : (2 * n + 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast Int.one_le_abs hne
    have hsq : (1 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ 2 := by
      have := sq_le_sq.mpr (show |(1 : ℝ)| ≤ |2 * (n : ℝ) + 1| by simpa using hodd)
      linarith
    nlinarith
  unfold apLapEig torusLapEig apTwist
  have h1 : (Real.pi / L₁) ^ 2 ≤ (2 * Real.pi * ((k.1 : ℝ) + 1 / 2) / L₁) ^ 2 := by
    have heq : (2 * Real.pi * ((k.1 : ℝ) + 1 / 2) / L₁) ^ 2 =
        4 * (Real.pi / L₁) ^ 2 * ((k.1 : ℝ) + 1 / 2) ^ 2 := by ring
    rw [heq]; nlinarith [hhalf k.1, sq_nonneg (Real.pi / L₁)]
  have h2 : (Real.pi / L₂) ^ 2 ≤ (2 * Real.pi * ((k.2 : ℝ) + 1 / 2) / L₂) ^ 2 := by
    have heq : (2 * Real.pi * ((k.2 : ℝ) + 1 / 2) / L₂) ^ 2 =
        4 * (Real.pi / L₂) ^ 2 * ((k.2 : ℝ) + 1 / 2) ^ 2 := by ring
    rw [heq]; nlinarith [hhalf k.2, sq_nonneg (Real.pi / L₂)]
  linarith

theorem apLapEig_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (k : ℤ × ℤ) :
    0 < apLapEig L₁ L₂ k :=
  lt_of_lt_of_le (by positivity) (apLapEig_ge_gap L₁ L₂ k)

/-- Finite-mode massive 2D Euclidean Dirac matrix `D_S(m) = D_S(0) + m · I` on `S × Fin 2` in the
orthonormal twisted Fourier chiral basis `torusChiralSpinor L₁ L₂ β` of `T²(L₁, L₂)`. -/
def torusMassiveDiracMat (L₁ L₂ : ℝ) (β : ℝ × ℝ) (S : Finset (ℤ × ℤ)) (m : ℝ) :
    Matrix (S × Fin 2) (S × Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i.1 = j.1 then
      let lam := diracEigRect L₁ L₂ β (0, 0) i.1.1.1 i.1.1.2
      (!![(m : ℂ), -Complex.I * conj lam; -Complex.I * lam, (m : ℂ)]) i.2 j.2
    else 0

/-- Exact finite-mode massive Dirac determinant: `det(D_S(m)) = ∏_{k ∈ S} (λ_k(β) + m²)`. -/
theorem det_torusMassiveDiracMat (L₁ L₂ : ℝ) (β : ℝ × ℝ) (S : Finset (ℤ × ℤ)) (m : ℝ) :
    (torusMassiveDiracMat L₁ L₂ β S m).det =
      ∏ k ∈ S, ((torusLapEig L₁ L₂ β k + m ^ 2 : ℝ) : ℂ) := by
  let B : S → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
    let lam := diracEigRect L₁ L₂ β (0, 0) k.1.1 k.1.2
    !![(m : ℂ), -Complex.I * conj lam; -Complex.I * lam, (m : ℂ)]
  let e := Equiv.prodComm (↥S) (Fin 2)
  have hblk : Matrix.reindex e e (torusMassiveDiracMat L₁ L₂ β S m) = Matrix.blockDiagonal B := by
    ext ⟨α, k⟩ ⟨γ, l⟩
    by_cases hkl : k = l
    · subst hkl; simp [e, torusMassiveDiracMat, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.blockDiagonal_apply, B]
    · simp [e, torusMassiveDiracMat, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.blockDiagonal_apply, hkl]
  rw [← Matrix.det_reindex_self e (torusMassiveDiracMat L₁ L₂ β S m), hblk, Matrix.det_blockDiagonal]
  have hattach : (∏ k : S, (B k).det) =
      ∏ k ∈ S.attach, ((torusLapEig L₁ L₂ β k.1 + m ^ 2 : ℝ) : ℂ) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [B, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hnorm : conj (diracEigRect L₁ L₂ β (0, 0) k.1.1 k.1.2) *
        diracEigRect L₁ L₂ β (0, 0) k.1.1 k.1.2 =
        ((torusLapEig L₁ L₂ β k.1 : ℝ) : ℂ) := by
      rw [torusLapEig_eq_normSq_diracEigRect, Complex.conj_mul', Complex.ofReal_pow]
    calc (m : ℂ) * (m : ℂ) - (-Complex.I * conj (diracEigRect L₁ L₂ β (0, 0) k.1.1 k.1.2)) *
          (-Complex.I * diracEigRect L₁ L₂ β (0, 0) k.1.1 k.1.2)
        = (m : ℂ) ^ 2 - (Complex.I ^ 2) *
          (conj (diracEigRect L₁ L₂ β (0, 0) k.1.1 k.1.2) *
            diracEigRect L₁ L₂ β (0, 0) k.1.1 k.1.2) := by ring
      _ = ((torusLapEig L₁ L₂ β k.1 + m ^ 2 : ℝ) : ℂ) := by
          rw [Complex.I_sq, hnorm]; push_cast; ring
  rw [hattach, Finset.prod_attach S (fun k => ((torusLapEig L₁ L₂ β k + m ^ 2 : ℝ) : ℂ))]

/-- Reindexed finite-mode massive Dirac matrix on `Fin (Fintype.card (S × Fin 2))` for Berezin
Grassmann integration. -/
def torusMassiveDiracFinMat (L₁ L₂ : ℝ) (β : ℝ × ℝ) (S : Finset (ℤ × ℤ)) (m : ℝ) :
    Matrix (Fin (Fintype.card (S × Fin 2))) (Fin (Fintype.card (S × Fin 2))) ℂ :=
  Matrix.reindex (Fintype.equivFin (S × Fin 2)) (Fintype.equivFin (S × Fin 2))
    (torusMassiveDiracMat L₁ L₂ β S m)

/-- **Exact Finite-Mode Berezin Massive/Massless Dirac Determinant Ratio on `T²(L₁, L₂)`:**
whenever `λ_k(β) ≠ 0` on `S`,
`(∫ exp(ψ̄ D_S(m) ψ) dψ̄ dψ) / (∫ exp(ψ̄ D_S(0) ψ) dψ̄ dψ) = ∏_{k ∈ S} (1 + m² / λ_k(β))`. -/
theorem berezin_massiveDirac_ratio (L₁ L₂ : ℝ) (β : ℝ × ℝ) (S : Finset (ℤ × ℤ)) (m : ℝ)
    (hnz : ∀ k ∈ S, torusLapEig L₁ L₂ β k ≠ 0) :
    berezinInt (gExp (fermionAction (torusMassiveDiracFinMat L₁ L₂ β S m))) /
      berezinInt (gExp (fermionAction (torusMassiveDiracFinMat L₁ L₂ β S 0))) =
      ((∏ k ∈ S, (1 + m ^ 2 / torusLapEig L₁ L₂ β k) : ℝ) : ℂ) := by
  rw [berezinInt_exp_fermionAction, berezinInt_exp_fermionAction,
    torusMassiveDiracFinMat, torusMassiveDiracFinMat, Matrix.det_reindex_self,
    Matrix.det_reindex_self, det_torusMassiveDiracMat, det_torusMassiveDiracMat,
    Complex.ofReal_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hne : (torusLapEig L₁ L₂ β k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hnz k hk)
  push_cast; field_simp [hne]; ring

/-! ### 3. UV-Cutoff Szegő Kernel & Torus Half-Period Obstruction Theorem -/

/-- UV-cutoff twisted Szegő kernel (chiral massless Dirac propagator) on `T²(L₁, L₂)`:
`S_S(x, y; β) = ∑_{k ∈ S} (i / λ_k(β)) e_k(x) conj(e_k(y))`. -/
def szegoKernelCutoff (L₁ L₂ : ℝ) (β : ℝ × ℝ) (S : Finset (ℤ × ℤ)) (x y : ℝ × ℝ) : ℂ :=
  ∑ k ∈ S, (Complex.I / diracEigRect L₁ L₂ β (0, 0) k.1 k.2) *
    torusFourierMode L₁ L₂ β k.1 k.2 ![x.1, x.2] *
    conj (torusFourierMode L₁ L₂ β k.1 k.2 ![y.1, y.2])

/-- Inversion-symmetric antiperiodic mode box `[-N - 1, N] × [-N - 1, N]`, closed under
`(k₁, k₂) ↦ (-1 - k₁, -1 - k₂)`. -/
def symAPBox (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ) - 1) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ) - 1) (N : ℤ)

/-- **Exact Half-Period Vanishing of the Antiperiodic Szegő Kernel on `T²(L₁, L₂)`:**
for every `L₁, L₂ > 0` and every inversion-symmetric cutoff `symAPBox N`,
`szegoKernelCutoff L₁ L₂ (1/2, 1/2) (symAPBox N) (L₁/2, L₂/2) (0, 0) = 0`. -/
theorem szegoKernelCutoff_antiperiodic_halfPeriod_eq_zero {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (N : ℕ) :
    szegoKernelCutoff L₁ L₂ apTwist (symAPBox N) (L₁ / 2, L₂ / 2) (0, 0) = 0 := by
  unfold szegoKernelCutoff
  let invK : ℤ × ℤ → ℤ × ℤ := fun k => (-1 - k.1, -1 - k.2)
  have hmem : ∀ k ∈ symAPBox N, invK k ∈ symAPBox N := fun k hk => by
    simp only [symAPBox, invK, Finset.mem_product, Finset.mem_Icc] at hk ⊢; omega
  have hinv : ∀ k : ℤ × ℤ, invK (invK k) = k := fun ⟨a, b⟩ => by simp [invK]
  have hneg_term : ∀ k : ℤ × ℤ,
      (Complex.I / diracEigRect L₁ L₂ apTwist (0, 0) (invK k).1 (invK k).2) *
        torusFourierMode L₁ L₂ apTwist (invK k).1 (invK k).2 ![L₁ / 2, L₂ / 2] *
        conj (torusFourierMode L₁ L₂ apTwist (invK k).1 (invK k).2 ![0, 0]) =
      -((Complex.I / diracEigRect L₁ L₂ apTwist (0, 0) k.1 k.2) *
        torusFourierMode L₁ L₂ apTwist k.1 k.2 ![L₁ / 2, L₂ / 2] *
        conj (torusFourierMode L₁ L₂ apTwist k.1 k.2 ![0, 0])) := fun k => by
    have heig : diracEigRect L₁ L₂ apTwist (0, 0) (invK k).1 (invK k).2 =
        -diracEigRect L₁ L₂ apTwist (0, 0) k.1 k.2 := by
      unfold diracEigRect apTwist invK; push_cast; ring
    have hmode0 : torusFourierMode L₁ L₂ apTwist (invK k).1 (invK k).2 ![0, 0] =
        torusFourierMode L₁ L₂ apTwist k.1 k.2 ![0, 0] := by
      simp [torusFourierMode]
    have hmodeH : torusFourierMode L₁ L₂ apTwist (invK k).1 (invK k).2 ![L₁ / 2, L₂ / 2] =
        torusFourierMode L₁ L₂ apTwist k.1 k.2 ![L₁ / 2, L₂ / 2] := by
      unfold torusFourierMode apTwist invK
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      congr 1
      have harg : -2 * (Real.pi : ℂ) * Complex.I *
          ((((((-1 - k.1 : ℤ) : ℝ) + 1 / 2) * (L₁ / 2) / L₁ +
            (((-1 - k.2 : ℤ) : ℝ) + 1 / 2) * (L₂ / 2) / L₂ : ℝ)) : ℂ) =
          -2 * (Real.pi : ℂ) * Complex.I *
          (((((k.1 : ℝ) + 1 / 2) * (L₁ / 2) / L₁ +
            ((k.2 : ℝ) + 1 / 2) * (L₂ / 2) / L₂ : ℝ)) : ℂ) +
          ((k.1 + k.2 + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have h1 : (L₁ / 2) / L₁ = (1 / 2 : ℝ) := by field_simp [hL₁.ne']
        have h2 : (L₂ / 2) / L₂ = (1 / 2 : ℝ) := by field_simp [hL₂.ne']
        rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc, h1, h2]
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    rw [heig, hmode0, hmodeH, div_neg]; ring
  have hsum_neg : (∑ k ∈ symAPBox N,
      (Complex.I / diracEigRect L₁ L₂ apTwist (0, 0) k.1 k.2) *
        torusFourierMode L₁ L₂ apTwist k.1 k.2 ![L₁ / 2, L₂ / 2] *
        conj (torusFourierMode L₁ L₂ apTwist k.1 k.2 ![0, 0])) =
      -(∑ k ∈ symAPBox N,
      (Complex.I / diracEigRect L₁ L₂ apTwist (0, 0) k.1 k.2) *
        torusFourierMode L₁ L₂ apTwist k.1 k.2 ![L₁ / 2, L₂ / 2] *
        conj (torusFourierMode L₁ L₂ apTwist k.1 k.2 ![0, 0])) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_nbij' invK invK hmem hmem (fun k _ => hinv k) (fun k _ => hinv k)
      (fun k _ => by rw [hneg_term k, neg_neg])
  have h2 : (2 : ℂ) * (∑ k ∈ symAPBox N,
      (Complex.I / diracEigRect L₁ L₂ apTwist (0, 0) k.1 k.2) *
        torusFourierMode L₁ L₂ apTwist k.1 k.2 ![L₁ / 2, L₂ / 2] *
        conj (torusFourierMode L₁ L₂ apTwist k.1 k.2 ![0, 0])) = 0 := by
    linear_combination hsum_neg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Formal Obstruction on `T²`:** at the half-period `(1/2, 1/2)` of the unit square torus,
the single antiperiodic fermion pair kernel vanishes identically while the bosonic neutral
Coulomb-gas weight `exp(4π unitGreenHeat m δ (1/2, 1/2) (0, 0))` is strictly positive. -/
theorem torus_single_antiperiodic_ne_bosonic_gas (m δ : ℝ) (N : ℕ) :
    ‖szegoKernelCutoff 1 1 apTwist (symAPBox N) (1 / 2, 1 / 2) (0, 0)‖ ^ 2 = 0 ∧
    0 < Real.exp (4 * Real.pi * unitGreenHeat m δ (1 / 2, 1 / 2) (0, 0)) := by
  refine ⟨?_, Real.exp_pos _⟩
  rw [szegoKernelCutoff_antiperiodic_halfPeriod_eq_zero zero_lt_one zero_lt_one N]
  simp

end

end SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi
