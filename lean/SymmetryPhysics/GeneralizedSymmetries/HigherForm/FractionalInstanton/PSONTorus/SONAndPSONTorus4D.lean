/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.PSONTorus.BasicCorootNorm

/-!
# Explicit Constant-Curvature `'t Hooft` Twisted `SO(N)` & `PSO(N)` Curvature Integrals on `T⁴`

This module constructs explicit smooth constant-curvature `'t Hooft` twisted connections on
`T⁴ = ℝ⁴ / ℤ⁴` across all four orthogonal families, proves their exact non-abelian Yang–Mills
curvature `F_{μν} = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]`, constructs smooth `SO(M)` transition matrices
and their explicit Clifford `CompactSpin M` double-cover lifts, proves exact gauge-transformation
laws and faithful twisted `Z(Spin(M))` cocycles reading off all center fluxes, and evaluates
their exact 4D Mathlib Lebesgue curvature integrals over `[0, 1]⁴`:

1. **`SO(3)` (`B_1`, `w₂ ∈ H²(T⁴; ℤ₂)`):** `SO(3)` cocycle `I₃`, faithful `CompactSpin 3` lift
   cocycle `(spinNegOne 3) ^ n_{μν}` (mapping to `n_{μν} mod 2` under `centerEquivZMod2`) and
   explicit `SU(2)` lift `(-1)^{n_{μν}} I₂`; 4D Lebesgue integral equals
   `-(1/4) 𝒫(B) = so3FracInstanton t4Form B`.
2. **`SO(2k + 1)` (`B_k`, `k ≥ 2`, `w₂ ∈ H²(T⁴; ℤ₂)`):** `SO(2k + 1)` cocycle `I_{2k+1}`, faithful
   `CompactSpin (2k + 1)` lift cocycle `(spinNegOne (2k + 1)) ^ n_{μν}` (mapping to `n_{μν} mod 2`
   under `centerEquivZMod2`); 4D Lebesgue integral equals `-(1/2) 𝒫(B) = soOddFracInstanton t4Form B`.
3. **`PSO(4k + 2)` (`D_{2k+1}`, `k ≥ 0`, `ℤ₄` center):** `SO(4k + 2)` cocycle
   `(-1)^{n_{μν}} I_{4k+2}`, faithful `CompactSpin (4k + 2)` lift cocycle
   `(volElem (2k + 1)) ^ n_{μν}` (mapping to `n_{μν} mod 4` under `centerEquivZMod4` for `k ≥ 1`);
   4D Lebesgue integral equals `-((2k + 1)/8) 𝒫(B) = pso4kPlus2FracInstanton k t4Form B`.
4. **`PSO(4k)` (`D_{2k}`, `k ≥ 1`, `ℤ₂ × ℤ₂` center with two independent fluxes `(B_s, B_c)`):**
   `SO(4k)` cocycle `(-1)^{n_s + n_c} I_{4k}`, faithful `CompactSpin (4k)` lift cocycle
   `(spinNegOne (4k)) ^ n_c * (volElem (2k)) ^ (n_s + n_c)` (mapping under `centerEquivKlein4` to
   `((n_c : ZMod 2), (n_s + n_c : ZMod 2))`, uniquely recovering both `B_s` and `B_c` mod 2);
   4D Lebesgue integral equals `pso4kFracInstanton k t4Form B_s B_c` identically in `ℝ`, matching
   `PSO(4) = SO(3) × SO(3)` at `k = 1`, `PSO(6) = PSU(4)`, and `PSO(8)` triality at `k = 2`.

Scope: This module derives actual 4D Lebesgue curvature integrals over `[0, 1]⁴` for explicit
constant-curvature maximal-torus `'t Hooft` twisted `SO(N)` / `PSO(N)` connections on `T⁴`.
General 4-manifolds and general non-abelian bundle difference-integrality remain outside this scope.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton

open Matrix Real MeasureTheory SymmetryPhysics.CompactLie.Spin
open SymmetryPhysics.GeneralizedSymmetries.GKKSAnomaly4D
open scoped Matrix BigOperators Real

noncomputable section

/-! ### 1. Family (a): `SO(3)` (`B_1`, `w₂ ∈ H²(T⁴; ℤ₂)`) -/

/-- Flux matrix `Φ₀(μ, ν) = 2π n_{μν}` for `SO(3)` on `T⁴`. -/
def so3FluxPhi (n : THooftFluxTensor) : Fin 1 → Fin 4 → Fin 4 → ℝ :=
  fun _ μ ν => 2 * π * (n.val μ ν : ℝ)

private lemma so3FluxPhi_skew (n : THooftFluxTensor) :
    ∀ a μ ν, so3FluxPhi n a ν μ = -so3FluxPhi n a μ ν := fun _ μ ν => by
  unfold so3FluxPhi; rw [n.skew]; push_cast; ring

def so3Potential (n : THooftFluxTensor) (ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  soCartanPotential (by omega : 2 * 1 ≤ 3) (so3FluxPhi n) ν x

def so3Curvature (n : THooftFluxTensor) (μ ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  soCartanCurvature (by omega : 2 * 1 ≤ 3) (so3FluxPhi n) μ ν x

def so3Transition (n : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  soCartanTransition (by omega : 2 * 1 ≤ 3) (so3FluxPhi n) μ x

def so3TransitionInv (n : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  soCartanTransitionInv (by omega : 2 * 1 ≤ 3) (so3FluxPhi n) μ x

def so3SpinTransition (n : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) : CompactSpin 3 :=
  soCartanSpinTransition (by omega : 2 * 1 ≤ 3) (so3FluxPhi n) μ x

theorem so3_connection_properties (n : THooftFluxTensor) :
    (∀ μ ν x, so3Curvature n μ ν x = -(2 * π * (n.val μ ν : ℝ)) • soBlockGen (by omega : 2 * 1 ≤ 3) 0) ∧
    (∀ μ x, (so3Transition n μ x)ᵀ * so3Transition n μ x = 1 ∧ (so3Transition n μ x).det = 1) ∧
    (∀ μ ν x, so3Potential n ν (shiftCoord x μ) =
      so3Transition n μ x * so3Potential n ν x * so3TransitionInv n μ x -
        coordDerivReal (so3Transition n μ) ν x * so3TransitionInv n μ x) ∧
    (∀ μ ν x, so3Transition n μ (shiftCoord x ν) * so3Transition n ν x =
      so3Transition n ν (shiftCoord x μ) * so3Transition n μ x) := by
  refine ⟨fun μ ν x => ?_, fun μ x => soCartanTransition_mem_SO _ _ μ x,
    fun μ ν x => soCartanPotential_gauge_transform _ _ μ ν x, fun μ ν x => ?_⟩
  · unfold so3Curvature
    rw [soCartanCurvature_eq_const _ _ (so3FluxPhi_skew n), soCartanElem, Fin.sum_univ_one]
    simp [so3FluxPhi, neg_smul]
  · unfold so3Transition
    rw [soCartanTransition_cocycle _ _ (so3FluxPhi_skew n),
      show (fun a : Fin 1 => so3FluxPhi n a μ ν) = fun _ => 2 * π * (n.val μ ν : ℝ) from rfl,
      soBlockRot_two_pi_int (by omega : 2 * 1 ≤ 3) (fun _ => n.val μ ν), one_mul]

/-- Faithful `Spin(3)` and `SU(2) ≅ Spin(3)` twisted cocycles for `SO(3)` reading off `w₂`:
- Clifford `CompactSpin 3` lift cocycle is `(spinNegOne 3) ^ n_{μν}` (mapping to `n_{μν} : ZMod 2`).
- Explicit `SU(2)` lift `thooftTransition 2 n` has cocycle `(-1)^{n_{μν}} • I₂`. -/
theorem so3_spin_and_su2_cocycles (n : THooftFluxTensor) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    (spinCoverHom 3 (so3SpinTransition n μ x)).1.1 = so3Transition n μ x ∧
    so3SpinTransition n μ (shiftCoord x ν) * so3SpinTransition n ν x =
      (spinNegOne 3 (by omega)) ^ (n.val μ ν) *
        (so3SpinTransition n ν (shiftCoord x μ) * so3SpinTransition n μ x) ∧
    thooftTransition 2 n μ (shiftCoord x ν) * thooftTransition 2 n ν x =
      ((-1 : ℂ) ^ (n.val μ ν)) •
        (thooftTransition 2 n ν (shiftCoord x μ) * thooftTransition 2 n μ x) := by
  refine ⟨spinCoverHom_soCartanSpinTransition _ _ μ x, ?_, ?_⟩
  · unfold so3SpinTransition
    rw [soCartanSpinTransition_cocycle _ _ (so3FluxPhi_skew n),
      show (fun a : Fin 1 => so3FluxPhi n a μ ν) = fun _ => 2 * π * (n.val μ ν : ℝ) from rfl,
      spinBlockRot_two_pi_int (by omega) (by omega) (fun _ => n.val μ ν)]
    simp
  · rw [thooftTransition_cocycle (by omega : 1 ≤ 2) n μ ν x]
    congr 1
    have harg : 2 * (π : ℂ) * Complex.I * (n.val μ ν : ℂ) / ((2 : ℕ) : ℂ) =
        (n.val μ ν : ℂ) * ((π : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- **Exact 4D Lebesgue Curvature Integral for `SO(3)` on `T⁴`:**
`Q_{SO(3)}(A) = -(1 / 4) 𝒫(B) = so3FracInstanton t4Form (fluxVecOfTensor n)`. -/
theorem so3InstantonIntegral_eq_so3FracInstanton (n : THooftFluxTensor) :
    so3InstantonIntegral (fun x μ ν => so3Curvature n μ ν x) =
      (so3FracInstanton t4Form (fluxVecOfTensor n) : ℝ) := by
  unfold so3InstantonIntegral so3Curvature
  rw [soCartanCurvature_integral_singleFlux _ _ (so3FluxPhi_skew n) n (4 * π ^ 2) (fun μ ν r σ => by
    rw [Fin.sum_univ_one]; unfold so3FluxPhi; ring)]
  unfold so3FracInstanton
  have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-! ### 2. Family (b): `SO(2k + 1)` (`B_k`, `k ≥ 2`, `w₂ ∈ H²(T⁴; ℤ₂)`) -/

/-- Single-block flux matrix `Φ₀(μ, ν) = 2π n_{μν}`, `Φ_a = 0` (`a ≥ 1`) for `SO(2k + 1)` on `T⁴`. -/
def soOddFluxPhi (k : ℕ) (n : THooftFluxTensor) : Fin k → Fin 4 → Fin 4 → ℝ :=
  fun a μ ν => if a.1 = 0 then 2 * π * (n.val μ ν : ℝ) else 0

private lemma soOddFluxPhi_skew (k : ℕ) (n : THooftFluxTensor) :
    ∀ a μ ν, soOddFluxPhi k n a ν μ = -soOddFluxPhi k n a μ ν := fun a μ ν => by
  unfold soOddFluxPhi; split_ifs <;> [ (rw [n.skew]; push_cast; ring); ring ]

def soOddPotential (k : ℕ) (n : THooftFluxTensor) (ν : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
  soCartanPotential (by omega : 2 * k ≤ 2 * k + 1) (soOddFluxPhi k n) ν x

def soOddCurvature (k : ℕ) (n : THooftFluxTensor) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
  soCartanCurvature (by omega : 2 * k ≤ 2 * k + 1) (soOddFluxPhi k n) μ ν x

def soOddTransition (k : ℕ) (n : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
  soCartanTransition (by omega : 2 * k ≤ 2 * k + 1) (soOddFluxPhi k n) μ x

def soOddTransitionInv (k : ℕ) (n : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
  soCartanTransitionInv (by omega : 2 * k ≤ 2 * k + 1) (soOddFluxPhi k n) μ x

def soOddSpinTransition (k : ℕ) (n : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) :
    CompactSpin (2 * k + 1) :=
  soCartanSpinTransition (by omega : 2 * k ≤ 2 * k + 1) (soOddFluxPhi k n) μ x

theorem soOdd_connection_and_spin_cocycle {k : ℕ} (hk : 2 ≤ k) (n : THooftFluxTensor) :
    (∀ μ ν x, soOddCurvature k n μ ν x =
      -(2 * π * (n.val μ ν : ℝ)) • soBlockGen (by omega : 2 * k ≤ 2 * k + 1) ⟨0, by omega⟩) ∧
    (∀ μ x, (soOddTransition k n μ x)ᵀ * soOddTransition k n μ x = 1 ∧
      (soOddTransition k n μ x).det = 1) ∧
    (∀ μ ν x, soOddPotential k n ν (shiftCoord x μ) =
      soOddTransition k n μ x * soOddPotential k n ν x * soOddTransitionInv k n μ x -
        coordDerivReal (soOddTransition k n μ) ν x * soOddTransitionInv k n μ x) ∧
    (∀ μ ν x, soOddTransition k n μ (shiftCoord x ν) * soOddTransition k n ν x =
      soOddTransition k n ν (shiftCoord x μ) * soOddTransition k n μ x) ∧
    (∀ μ x, (spinCoverHom (2 * k + 1) (soOddSpinTransition k n μ x)).1.1 = soOddTransition k n μ x) ∧
    (∀ μ ν x, soOddSpinTransition k n μ (shiftCoord x ν) * soOddSpinTransition k n ν x =
      (spinNegOne (2 * k + 1) (by omega)) ^ (n.val μ ν) *
        (soOddSpinTransition k n ν (shiftCoord x μ) * soOddSpinTransition k n μ x)) := by
  let a0 : Fin k := ⟨0, by omega⟩
  refine ⟨fun μ ν x => ?_, fun μ x => soCartanTransition_mem_SO _ _ μ x,
    fun μ ν x => soCartanPotential_gauge_transform _ _ μ ν x, fun μ ν x => ?_,
    fun μ x => spinCoverHom_soCartanSpinTransition _ _ μ x, fun μ ν x => ?_⟩
  · unfold soOddCurvature
    rw [soCartanCurvature_eq_const _ _ (soOddFluxPhi_skew k n), soCartanElem,
      Finset.sum_eq_single a0]
    · simp [soOddFluxPhi, a0, neg_smul]
    · intro b _ hb; have hne : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [soOddFluxPhi, hne]
    · intro h; exact absurd (Finset.mem_univ a0) h
  · unfold soOddTransition
    rw [soCartanTransition_cocycle _ _ (soOddFluxPhi_skew k n)]
    have hfn : (fun a : Fin k => soOddFluxPhi k n a μ ν) =
        fun a => 2 * π * ((if a.1 = 0 then n.val μ ν else 0 : ℤ) : ℝ) := by
      funext a; unfold soOddFluxPhi; split_ifs <;> simp
    rw [hfn, soBlockRot_two_pi_int, one_mul]
  · unfold soOddSpinTransition
    rw [soCartanSpinTransition_cocycle _ _ (soOddFluxPhi_skew k n)]
    have hfn : (fun a : Fin k => soOddFluxPhi k n a μ ν) =
        fun a => 2 * π * ((if a.1 = 0 then n.val μ ν else 0 : ℤ) : ℝ) := by
      funext a; unfold soOddFluxPhi; split_ifs <;> simp
    rw [hfn, spinBlockRot_two_pi_int (by omega) (by omega)]
    have hsum : (∑ a : Fin k, if a.1 = 0 then n.val μ ν else 0) = n.val μ ν := by
      rw [Finset.sum_eq_single a0]
      · simp [a0]
      · intro b _ hb; have hne : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ a0) h
    rw [hsum]

/-- **Exact 4D Lebesgue Curvature Integral for `SO(2k + 1)` (`k ≥ 2`) on `T⁴`:**
`Q_{SO}(A) = -(1 / 2) 𝒫(B) = soOddFracInstanton t4Form (fluxVecOfTensor n)`. -/
theorem soOddInstantonIntegral_eq_soOddFracInstanton {k : ℕ} (hk : 2 ≤ k) (n : THooftFluxTensor) :
    soInstantonIntegral (fun x μ ν => soOddCurvature k n μ ν x) =
      (soOddFracInstanton t4Form (fluxVecOfTensor n) : ℝ) := by
  let a0 : Fin k := ⟨0, by omega⟩
  unfold soInstantonIntegral soOddCurvature
  rw [soCartanCurvature_integral_singleFlux _ _ (soOddFluxPhi_skew k n) n (4 * π ^ 2)
    (fun μ ν r σ => by
      rw [Finset.sum_eq_single a0]
      · simp [soOddFluxPhi, a0]; ring
      · intro b _ hb; have hne : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [soOddFluxPhi, hne]
      · intro h; exact absurd (Finset.mem_univ a0) h)]
  unfold soOddFracInstanton
  have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-! ### 3. Family (c): `PSO(4k + 2) = SO(4k + 2)/{±I}` (`D_{2k+1}`, `ℤ₄` Center) -/

/-- Uniform half-flux matrix `Φ_a(μ, ν) = π n_{μν}` (`a : Fin (2k + 1)`) for `PSO(4k + 2)` on `T⁴`. -/
def pso4kPlus2FluxPhi (k : ℕ) (n : THooftFluxTensor) : Fin (2 * k + 1) → Fin 4 → Fin 4 → ℝ :=
  fun _ μ ν => π * (n.val μ ν : ℝ)

private lemma pso4kPlus2FluxPhi_skew (k : ℕ) (n : THooftFluxTensor) :
    ∀ a μ ν, pso4kPlus2FluxPhi k n a ν μ = -pso4kPlus2FluxPhi k n a μ ν := fun _ μ ν => by
  unfold pso4kPlus2FluxPhi; rw [n.skew]; push_cast; ring

def pso4kPlus2Potential (k : ℕ) (n : THooftFluxTensor) (ν : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin (2 * (2 * k + 1))) (Fin (2 * (2 * k + 1))) ℝ :=
  soCartanPotential (le_refl _) (pso4kPlus2FluxPhi k n) ν x

def pso4kPlus2Curvature (k : ℕ) (n : THooftFluxTensor) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin (2 * (2 * k + 1))) (Fin (2 * (2 * k + 1))) ℝ :=
  soCartanCurvature (le_refl _) (pso4kPlus2FluxPhi k n) μ ν x

def pso4kPlus2Transition (k : ℕ) (n : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin (2 * (2 * k + 1))) (Fin (2 * (2 * k + 1))) ℝ :=
  soCartanTransition (le_refl _) (pso4kPlus2FluxPhi k n) μ x

def pso4kPlus2TransitionInv (k : ℕ) (n : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin (2 * (2 * k + 1))) (Fin (2 * (2 * k + 1))) ℝ :=
  soCartanTransitionInv (le_refl _) (pso4kPlus2FluxPhi k n) μ x

def pso4kPlus2SpinTransition (k : ℕ) (n : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) :
    CompactSpin (2 * (2 * k + 1)) :=
  soCartanSpinTransition (le_refl _) (pso4kPlus2FluxPhi k n) μ x

theorem pso4kPlus2_connection_and_cocycles (k : ℕ) (n : THooftFluxTensor) :
    (∀ μ ν x, pso4kPlus2Curvature k n μ ν x =
      -soCartanElem (le_refl (2 * (2 * k + 1))) (fun _ => π * (n.val μ ν : ℝ))) ∧
    (∀ μ x, (pso4kPlus2Transition k n μ x)ᵀ * pso4kPlus2Transition k n μ x = 1 ∧
      (pso4kPlus2Transition k n μ x).det = 1) ∧
    (∀ μ ν x, pso4kPlus2Potential k n ν (shiftCoord x μ) =
      pso4kPlus2Transition k n μ x * pso4kPlus2Potential k n ν x * pso4kPlus2TransitionInv k n μ x -
        coordDerivReal (pso4kPlus2Transition k n μ) ν x * pso4kPlus2TransitionInv k n μ x) ∧
    (∀ μ ν x, pso4kPlus2Transition k n μ (shiftCoord x ν) * pso4kPlus2Transition k n ν x =
      ((-1 : ℝ) ^ (n.val μ ν)) •
        (pso4kPlus2Transition k n ν (shiftCoord x μ) * pso4kPlus2Transition k n μ x)) ∧
    (∀ μ x, (spinCoverHom (2 * (2 * k + 1)) (pso4kPlus2SpinTransition k n μ x)).1.1 =
      pso4kPlus2Transition k n μ x) ∧
    (∀ μ ν x, pso4kPlus2SpinTransition k n μ (shiftCoord x ν) * pso4kPlus2SpinTransition k n ν x =
      (volElem (2 * k + 1)) ^ (n.val μ ν) *
        (pso4kPlus2SpinTransition k n ν (shiftCoord x μ) * pso4kPlus2SpinTransition k n μ x)) := by
  refine ⟨fun μ ν x => soCartanCurvature_eq_const _ _ (pso4kPlus2FluxPhi_skew k n) μ ν x,
    fun μ x => soCartanTransition_mem_SO _ _ μ x,
    fun μ ν x => soCartanPotential_gauge_transform _ _ μ ν x, fun μ ν x => ?_,
    fun μ x => spinCoverHom_soCartanSpinTransition _ _ μ x, fun μ ν x => ?_⟩
  · unfold pso4kPlus2Transition
    rw [soCartanTransition_cocycle _ _ (pso4kPlus2FluxPhi_skew k n),
      show (fun a : Fin (2 * k + 1) => pso4kPlus2FluxPhi k n a μ ν) =
        fun _ => π * (n.val μ ν : ℝ) from rfl,
      soBlockRot_pi_same_parity (fun _ => n.val μ ν) (n.val μ ν) (fun _ => Int.ModEq.refl _),
      Matrix.smul_mul, one_mul]
  · unfold pso4kPlus2SpinTransition
    rw [soCartanSpinTransition_cocycle _ _ (pso4kPlus2FluxPhi_skew k n),
      show (fun a : Fin (2 * k + 1) => pso4kPlus2FluxPhi k n a μ ν) =
        fun _ => π * (n.val μ ν : ℝ) from rfl,
      spinBlockRot_pi_uniform (2 * k + 1) (n.val μ ν)]

/-- **Exact 4D Lebesgue Curvature Integral for `PSO(4k + 2)` on `T⁴`:**
`Q_{SO}(A) = -((2k + 1) / 8) 𝒫(B) = pso4kPlus2FracInstanton k t4Form (fluxVecOfTensor n)`. -/
theorem pso4kPlus2InstantonIntegral_eq_pso4kPlus2FracInstanton (k : ℕ) (n : THooftFluxTensor) :
    soInstantonIntegral (fun x μ ν => pso4kPlus2Curvature k n μ ν x) =
      (pso4kPlus2FracInstanton k t4Form (fluxVecOfTensor n) : ℝ) := by
  unfold soInstantonIntegral pso4kPlus2Curvature
  rw [soCartanCurvature_integral_singleFlux _ _ (pso4kPlus2FluxPhi_skew k n) n
    ((2 * (k : ℝ) + 1) * π ^ 2) (fun μ ν r σ => by
      unfold pso4kPlus2FluxPhi
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring)]
  unfold pso4kPlus2FracInstanton
  have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-! ### 4. Family (d): `PSO(4k) = SO(4k)/{±I}` (`D_{2k}`, `k ≥ 1`, `ℤ₂ × ℤ₂` Center) -/

/-- Chiral-split half-flux matrix for `PSO(4k)` (`k ≥ 1`) on `T⁴`: block `0` gets
`π (n_s - n_c)` and blocks `1, …, 2k - 1` get `π (n_s + n_c)`. -/
def pso4kFluxPhi (k : ℕ) (n_s n_c : THooftFluxTensor) : Fin (2 * k) → Fin 4 → Fin 4 → ℝ :=
  fun a μ ν =>
    if a.1 = 0 then π * ((n_s.val μ ν - n_c.val μ ν : ℤ) : ℝ)
    else π * ((n_s.val μ ν + n_c.val μ ν : ℤ) : ℝ)

private lemma pso4kFluxPhi_skew (k : ℕ) (n_s n_c : THooftFluxTensor) :
    ∀ a μ ν, pso4kFluxPhi k n_s n_c a ν μ = -pso4kFluxPhi k n_s n_c a μ ν := fun a μ ν => by
  unfold pso4kFluxPhi; split_ifs <;> rw [n_s.skew, n_c.skew] <;> push_cast <;> ring

def pso4kPotential (k : ℕ) (n_s n_c : THooftFluxTensor) (ν : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin (2 * (2 * k))) (Fin (2 * (2 * k))) ℝ :=
  soCartanPotential (le_refl _) (pso4kFluxPhi k n_s n_c) ν x

def pso4kCurvature (k : ℕ) (n_s n_c : THooftFluxTensor) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin (2 * (2 * k))) (Fin (2 * (2 * k))) ℝ :=
  soCartanCurvature (le_refl _) (pso4kFluxPhi k n_s n_c) μ ν x

def pso4kTransition (k : ℕ) (n_s n_c : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin (2 * (2 * k))) (Fin (2 * (2 * k))) ℝ :=
  soCartanTransition (le_refl _) (pso4kFluxPhi k n_s n_c) μ x

def pso4kTransitionInv (k : ℕ) (n_s n_c : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin (2 * (2 * k))) (Fin (2 * (2 * k))) ℝ :=
  soCartanTransitionInv (le_refl _) (pso4kFluxPhi k n_s n_c) μ x

def pso4kSpinTransition (k : ℕ) (n_s n_c : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) :
    CompactSpin (2 * (2 * k)) :=
  soCartanSpinTransition (le_refl _) (pso4kFluxPhi k n_s n_c) μ x

theorem pso4k_connection_and_cocycles {k : ℕ} (hk : 1 ≤ k) (n_s n_c : THooftFluxTensor) :
    (∀ μ ν x, pso4kCurvature k n_s n_c μ ν x =
      -soCartanElem (le_refl (2 * (2 * k))) (fun a => pso4kFluxPhi k n_s n_c a μ ν)) ∧
    (∀ μ x, (pso4kTransition k n_s n_c μ x)ᵀ * pso4kTransition k n_s n_c μ x = 1 ∧
      (pso4kTransition k n_s n_c μ x).det = 1) ∧
    (∀ μ ν x, pso4kPotential k n_s n_c ν (shiftCoord x μ) =
      pso4kTransition k n_s n_c μ x * pso4kPotential k n_s n_c ν x * pso4kTransitionInv k n_s n_c μ x -
        coordDerivReal (pso4kTransition k n_s n_c μ) ν x * pso4kTransitionInv k n_s n_c μ x) ∧
    (∀ μ ν x, pso4kTransition k n_s n_c μ (shiftCoord x ν) * pso4kTransition k n_s n_c ν x =
      ((-1 : ℝ) ^ (n_s.val μ ν + n_c.val μ ν)) •
        (pso4kTransition k n_s n_c ν (shiftCoord x μ) * pso4kTransition k n_s n_c μ x)) ∧
    (∀ μ x, (spinCoverHom (2 * (2 * k)) (pso4kSpinTransition k n_s n_c μ x)).1.1 =
      pso4kTransition k n_s n_c μ x) ∧
    (∀ μ ν x, pso4kSpinTransition k n_s n_c μ (shiftCoord x ν) * pso4kSpinTransition k n_s n_c ν x =
      ((spinNegOne (2 * (2 * k)) (by omega)) ^ (n_c.val μ ν) *
        (volElem (2 * k)) ^ (n_s.val μ ν + n_c.val μ ν)) *
      (pso4kSpinTransition k n_s n_c ν (shiftCoord x μ) * pso4kSpinTransition k n_s n_c μ x)) := by
  refine ⟨fun μ ν x => soCartanCurvature_eq_const _ _ (pso4kFluxPhi_skew k n_s n_c) μ ν x,
    fun μ x => soCartanTransition_mem_SO _ _ μ x,
    fun μ ν x => soCartanPotential_gauge_transform _ _ μ ν x, fun μ ν x => ?_,
    fun μ x => spinCoverHom_soCartanSpinTransition _ _ μ x, fun μ ν x => ?_⟩
  · unfold pso4kTransition
    rw [soCartanTransition_cocycle _ _ (pso4kFluxPhi_skew k n_s n_c)]
    let mVec : Fin (2 * k) → ℤ := fun a =>
      if a.1 = 0 then n_s.val μ ν - n_c.val μ ν else n_s.val μ ν + n_c.val μ ν
    have hfn : (fun a : Fin (2 * k) => pso4kFluxPhi k n_s n_c a μ ν) =
        fun a => π * (mVec a : ℝ) := by funext a; unfold pso4kFluxPhi; dsimp [mVec]; split_ifs <;> rfl
    have hpar : ∀ a : Fin (2 * k), mVec a ≡ n_s.val μ ν + n_c.val μ ν [ZMOD 2] := fun a => by
      dsimp [mVec]; split_ifs
      · rw [Int.modEq_iff_dvd]; exact ⟨n_c.val μ ν, by ring⟩
      · exact Int.ModEq.refl _
    rw [hfn, soBlockRot_pi_same_parity mVec (n_s.val μ ν + n_c.val μ ν) hpar,
      Matrix.smul_mul, one_mul]
  · unfold pso4kSpinTransition
    rw [soCartanSpinTransition_cocycle _ _ (pso4kFluxPhi_skew k n_s n_c)]
    have hrot := spinBlockRot_pi_pso4k hk (n_s.val μ ν) (n_c.val μ ν)
    simpa [pso4kFluxPhi] using congrArg
      (· * (soCartanSpinTransition (le_refl _) (pso4kFluxPhi k n_s n_c) ν (shiftCoord x μ) *
        soCartanSpinTransition (le_refl _) (pso4kFluxPhi k n_s n_c) μ x)) hrot

/-- **Exact 4D Lebesgue Curvature Integral for `PSO(4k)` (`k ≥ 1`) on `T⁴` (Exact Equality in `ℝ`):**
`Q_{SO}(A) = -(k / 4)(𝒫(B_s) + 𝒫(B_c)) - ((k - 1) / 2)(B_s ∪ B_c) = pso4kFracInstanton k t4Form B_s B_c`. -/
theorem pso4kInstantonIntegral_eq_pso4kFracInstanton {k : ℕ} (hk : 1 ≤ k)
    (n_s n_c : THooftFluxTensor) :
    soInstantonIntegral (fun x μ ν => pso4kCurvature k n_s n_c μ ν x) =
      (pso4kFracInstanton k t4Form (fluxVecOfTensor n_s) (fluxVecOfTensor n_c) : ℝ) := by
  let a0 : Fin (2 * k) := ⟨0, by omega⟩
  unfold soInstantonIntegral pso4kCurvature
  have hblk : ∀ μ ν r σ : Fin 4,
      (∑ a : Fin (2 * k), pso4kFluxPhi k n_s n_c a μ ν * pso4kFluxPhi k n_s n_c a r σ) =
        π ^ 2 * (2 * (k : ℝ) * (n_s.val μ ν : ℝ) * (n_s.val r σ : ℝ) +
          2 * (k : ℝ) * (n_c.val μ ν : ℝ) * (n_c.val r σ : ℝ) +
          2 * ((k : ℝ) - 1) * (n_s.val μ ν : ℝ) * (n_c.val r σ : ℝ) +
          2 * ((k : ℝ) - 1) * (n_c.val μ ν : ℝ) * (n_s.val r σ : ℝ)) := by
    intro μ ν r σ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
    have h0 : pso4kFluxPhi k n_s n_c a0 μ ν * pso4kFluxPhi k n_s n_c a0 r σ =
        π ^ 2 * ((n_s.val μ ν : ℝ) - (n_c.val μ ν : ℝ)) *
          ((n_s.val r σ : ℝ) - (n_c.val r σ : ℝ)) := by
      simp [pso4kFluxPhi, a0]; ring
    have hrest : ∑ a ∈ Finset.univ.erase a0,
        pso4kFluxPhi k n_s n_c a μ ν * pso4kFluxPhi k n_s n_c a r σ =
        (2 * (k : ℝ) - 1) * π ^ 2 * ((n_s.val μ ν : ℝ) + (n_c.val μ ν : ℝ)) *
          ((n_s.val r σ : ℝ) + (n_c.val r σ : ℝ)) := by
      have hterm : ∀ a ∈ Finset.univ.erase a0,
          pso4kFluxPhi k n_s n_c a μ ν * pso4kFluxPhi k n_s n_c a r σ =
            π ^ 2 * ((n_s.val μ ν : ℝ) + (n_c.val μ ν : ℝ)) *
              ((n_s.val r σ : ℝ) + (n_c.val r σ : ℝ)) := by
        intro a ha
        have hne : a.1 ≠ 0 := fun h => Finset.ne_of_mem_erase ha (Fin.ext h)
        simp [pso4kFluxPhi, hne]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
      rw [hsub]; ring
    rw [h0, hrest]; ring
  have hconst : ∀ x : Fin 4 → ℝ,
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν r σ : ℝ) *
          Matrix.trace (soCartanCurvature (le_refl _) (pso4kFluxPhi k n_s n_c) μ ν x *
            soCartanCurvature (le_refl _) (pso4kFluxPhi k n_s n_c) r σ x)) =
      -(16 * (k : ℝ) * π ^ 2) * (pontryaginSquareLift t4Form (fluxVecOfTensor n_s) : ℝ) -
      (16 * (k : ℝ) * π ^ 2) * (pontryaginSquareLift t4Form (fluxVecOfTensor n_c) : ℝ) -
      (32 * ((k : ℝ) - 1) * π ^ 2) *
        (intersectionPairing t4Form (fluxVecOfTensor n_s) (fluxVecOfTensor n_c) : ℝ) := by
    intro x
    simp_rw [soCartanCurvature_trace_mul _ _ (pso4kFluxPhi_skew k n_s n_c), hblk]
    have hfac : ∀ μ ν r σ : Fin 4,
        (leviCivita4 μ ν r σ : ℝ) *
          (-2 * (π ^ 2 * (2 * (k : ℝ) * (n_s.val μ ν : ℝ) * (n_s.val r σ : ℝ) +
            2 * (k : ℝ) * (n_c.val μ ν : ℝ) * (n_c.val r σ : ℝ) +
            2 * ((k : ℝ) - 1) * (n_s.val μ ν : ℝ) * (n_c.val r σ : ℝ) +
            2 * ((k : ℝ) - 1) * (n_c.val μ ν : ℝ) * (n_s.val r σ : ℝ)))) =
        -(4 * (k : ℝ) * π ^ 2) * ((leviCivita4 μ ν r σ * n_s.val μ ν * n_s.val r σ : ℤ) : ℝ) +
        -(4 * (k : ℝ) * π ^ 2) * ((leviCivita4 μ ν r σ * n_c.val μ ν * n_c.val r σ : ℤ) : ℝ) +
        -(4 * ((k : ℝ) - 1) * π ^ 2) * ((leviCivita4 μ ν r σ * n_s.val μ ν * n_c.val r σ : ℤ) : ℝ) +
        -(4 * ((k : ℝ) - 1) * π ^ 2) * ((leviCivita4 μ ν r σ * n_c.val μ ν * n_s.val r σ : ℤ) : ℝ) := by
      intro μ ν r σ; push_cast; ring
    simp_rw [hfac, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hss : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
        ((leviCivita4 μ ν r σ * n_s.val μ ν * n_s.val r σ : ℤ) : ℝ)) =
        4 * (pontryaginSquareLift t4Form (fluxVecOfTensor n_s) : ℝ) := by
      exact_mod_cast (by
        rw [sum_leviCivita4_skew n_s.val n_s.skew, pontryaginSquareLift_t4Form_fluxVecOfTensor]; ring :
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
          leviCivita4 μ ν r σ * n_s.val μ ν * n_s.val r σ =
        4 * pontryaginSquareLift t4Form (fluxVecOfTensor n_s))
    have hcc : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
        ((leviCivita4 μ ν r σ * n_c.val μ ν * n_c.val r σ : ℤ) : ℝ)) =
        4 * (pontryaginSquareLift t4Form (fluxVecOfTensor n_c) : ℝ) := by
      exact_mod_cast (by
        rw [sum_leviCivita4_skew n_c.val n_c.skew, pontryaginSquareLift_t4Form_fluxVecOfTensor]; ring :
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
          leviCivita4 μ ν r σ * n_c.val μ ν * n_c.val r σ =
        4 * pontryaginSquareLift t4Form (fluxVecOfTensor n_c))
    have hsc : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
        ((leviCivita4 μ ν r σ * n_s.val μ ν * n_c.val r σ : ℤ) : ℝ)) =
        4 * (intersectionPairing t4Form (fluxVecOfTensor n_s) (fluxVecOfTensor n_c) : ℝ) := by
      exact_mod_cast sum_leviCivita4_skew_bilin n_s n_c
    have hcs : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
        ((leviCivita4 μ ν r σ * n_c.val μ ν * n_s.val r σ : ℤ) : ℝ)) =
        4 * (intersectionPairing t4Form (fluxVecOfTensor n_s) (fluxVecOfTensor n_c) : ℝ) := by
      have hsym := intersectionPairing_symm t4Form_isSymm (fluxVecOfTensor n_c) (fluxVecOfTensor n_s)
      have hb := sum_leviCivita4_skew_bilin n_c n_s
      rw [hsym] at hb; exact_mod_cast hb
    rw [hss, hcc, hsc, hcs]; ring
  simp_rw [hconst]; rw [setIntegral_const_unitCube4]
  unfold pso4kFracInstanton
  have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-! ### 5. Low-Rank Isomorphisms (`PSO(4)`, `PSO(6)`), `PSO(8)` Triality, Benchmarks & Master -/

/-- Zero `'t Hooft` flux tensor on `T⁴`. -/
def zeroFluxTensor : THooftFluxTensor where
  val _ _ := 0
  skew _ _ := by norm_num

/-- `PSO(4) = SO(3) × SO(3)` and `PSO(6) = PSU(4)` exact 4D Lebesgue integral identities, plus
`PSO(8)` `S₃` triality invariance modulo `ℤ` directly on the 4D Lebesgue curvature integrals. -/
theorem pso_lowRank_isomorphisms_and_triality (n n_s n_c : THooftFluxTensor) :
    soInstantonIntegral (fun x μ ν => pso4kCurvature 1 n_s n_c μ ν x) =
      so3InstantonIntegral (fun x μ ν => so3Curvature n_s μ ν x) +
      so3InstantonIntegral (fun x μ ν => so3Curvature n_c μ ν x) ∧
    soInstantonIntegral (fun x μ ν => pso4kPlus2Curvature 1 n μ ν x) =
      thooftChernWeilIntegral 4 n ∧
    soInstantonIntegral (fun x μ ν => pso4kCurvature 2 n_c n_s μ ν x) =
      soInstantonIntegral (fun x μ ν => pso4kCurvature 2 n_s n_c μ ν x) ∧
    (∃ m : ℤ,
      let nSum : THooftFluxTensor :=
        ⟨fun μ ν => n_s.val μ ν + n_c.val μ ν, fun μ ν => by rw [n_s.skew, n_c.skew]; ring⟩
      soInstantonIntegral (fun x μ ν => pso4kCurvature 2 n_s nSum μ ν x) -
        soInstantonIntegral (fun x μ ν => pso4kCurvature 2 n_s n_c μ ν x) = (m : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pso4kInstantonIntegral_eq_pso4kFracInstanton (by omega),
      so3InstantonIntegral_eq_so3FracInstanton, so3InstantonIntegral_eq_so3FracInstanton]
    exact_mod_cast (pso4kFracInstanton_properties 1 t4Form_isSymm
      (fluxVecOfTensor n_s) (fluxVecOfTensor n_c) 0 0).2.1
  · rw [pso4kPlus2InstantonIntegral_eq_pso4kPlus2FracInstanton,
      thooftChernWeilIntegral_eq_psunFracInstanton (by omega)]
    exact_mod_cast (pso4kPlus2FracInstanton_properties 1 t4Form_isSymm (fluxVecOfTensor n) 0).2.1
  · rw [pso4kInstantonIntegral_eq_pso4kFracInstanton (by omega),
      pso4kInstantonIntegral_eq_pso4kFracInstanton (by omega)]
    exact_mod_cast (pso4kFracInstanton_properties 2 t4Form_isSymm
      (fluxVecOfTensor n_s) (fluxVecOfTensor n_c) 0 0).2.2.2.2.1
  · let nSum : THooftFluxTensor :=
      ⟨fun μ ν => n_s.val μ ν + n_c.val μ ν, fun μ ν => by rw [n_s.skew, n_c.skew]; ring⟩
    obtain ⟨m, hm⟩ := (pso4kFracInstanton_properties 2 t4Form_isSymm
      (fluxVecOfTensor n_s) (fluxVecOfTensor n_c) 0 0).2.2.2.1
    refine ⟨m, ?_⟩
    have hvec : fluxVecOfTensor nSum = fluxVecOfTensor n_s + fluxVecOfTensor n_c := by
      ext i; fin_cases i <;> rfl
    change soInstantonIntegral (fun x μ ν => pso4kCurvature 2 n_s nSum μ ν x) -
      soInstantonIntegral (fun x μ ν => pso4kCurvature 2 n_s n_c μ ν x) = (m : ℝ)
    rw [pso4kInstantonIntegral_eq_pso4kFracInstanton (by omega),
      pso4kInstantonIntegral_eq_pso4kFracInstanton (by omega), hvec]
    exact_mod_cast hm

/-- **Concrete Non-Vacuous `T⁴` Curvature-Integral Benchmarks:**
Evaluates exact 4D Lebesgue integrals for `SO(3)` (`-1/2`), `SO(5)` (`-1`), `PSO(6) = PSU(4)`
(`-3/4`), `PSO(4)` (`-1/2`), and `PSO(8)` (`-1` on `(B_unit, 0)` and `-1/2` on `(e₀₁, e₂₃)`). -/
theorem pson_torus_concrete_benchmarks :
    so3InstantonIntegral (fun x μ ν => so3Curvature t4UnitFluxTensor μ ν x) = -(1 / 2 : ℝ) ∧
    soInstantonIntegral (fun x μ ν => soOddCurvature 2 t4UnitFluxTensor μ ν x) = -1 ∧
    soInstantonIntegral (fun x μ ν => pso4kPlus2Curvature 1 t4UnitFluxTensor μ ν x) = -(3 / 4 : ℝ) ∧
    soInstantonIntegral (fun x μ ν => pso4kCurvature 1 t4UnitFluxTensor zeroFluxTensor μ ν x) = -(1 / 2 : ℝ) ∧
    soInstantonIntegral (fun x μ ν => pso4kCurvature 2 t4UnitFluxTensor zeroFluxTensor μ ν x) = -1 ∧
    soInstantonIntegral (fun x μ ν => pso4kCurvature 2 e01FluxTensor e23FluxTensor μ ν x) = -(1 / 2 : ℝ) := by
  have hzero : fluxVecOfTensor zeroFluxTensor = 0 := by decide
  have hP0 : pontryaginSquareLift t4Form (fluxVecOfTensor zeroFluxTensor) = 0 := by
    rw [hzero]; exact pontryaginSquareLift_zero t4Form
  have hPe01 : pontryaginSquareLift t4Form (fluxVecOfTensor e01FluxTensor) = 0 := by
    rw [pontryaginSquareLift_t4Form_fluxVecOfTensor]; decide
  have hPe23 : pontryaginSquareLift t4Form (fluxVecOfTensor e23FluxTensor) = 0 := by
    rw [pontryaginSquareLift_t4Form_fluxVecOfTensor]; decide
  have hI0 : intersectionPairing t4Form (fluxVecOfTensor t4UnitFluxTensor)
      (fluxVecOfTensor zeroFluxTensor) = 0 := by
    rw [hzero]; simp [intersectionPairing, Matrix.mulVec_zero, dotProduct_zero]
  have hI1 : intersectionPairing t4Form (fluxVecOfTensor e01FluxTensor)
      (fluxVecOfTensor e23FluxTensor) = 1 := by
    have h4 := sum_leviCivita4_skew_bilin e01FluxTensor e23FluxTensor
    have hval : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν r σ * e01FluxTensor.val μ ν * e23FluxTensor.val r σ = 4 := by decide
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [so3InstantonIntegral_eq_so3FracInstanton, fluxVecOfTensor_t4UnitFluxTensor]
    unfold so3FracInstanton; rw [t4_pontryagin_unit]; norm_num
  · rw [soOddInstantonIntegral_eq_soOddFracInstanton (by omega), fluxVecOfTensor_t4UnitFluxTensor]
    unfold soOddFracInstanton; rw [t4_pontryagin_unit]; norm_num
  · rw [pso4kPlus2InstantonIntegral_eq_pso4kPlus2FracInstanton, fluxVecOfTensor_t4UnitFluxTensor]
    unfold pso4kPlus2FracInstanton; rw [t4_pontryagin_unit]; norm_num
  · rw [pso4kInstantonIntegral_eq_pso4kFracInstanton (by omega)]
    unfold pso4kFracInstanton
    rw [fluxVecOfTensor_t4UnitFluxTensor, t4_pontryagin_unit, hP0,
      show intersectionPairing t4Form t4UnitFlux (fluxVecOfTensor zeroFluxTensor) = 0 from by
        rwa [← fluxVecOfTensor_t4UnitFluxTensor]]
    norm_num
  · rw [pso4kInstantonIntegral_eq_pso4kFracInstanton (by omega)]
    unfold pso4kFracInstanton
    rw [fluxVecOfTensor_t4UnitFluxTensor, t4_pontryagin_unit, hP0,
      show intersectionPairing t4Form t4UnitFlux (fluxVecOfTensor zeroFluxTensor) = 0 from by
        rwa [← fluxVecOfTensor_t4UnitFluxTensor]]
    norm_num
  · rw [pso4kInstantonIntegral_eq_pso4kFracInstanton (by omega)]
    unfold pso4kFracInstanton; rw [hPe01, hPe23, hI1]; norm_num

/-- **Master Summary Theorem: Explicit Constant-Curvature `'t Hooft` Twisted `SO(N)` & `PSO(N)`
Curvature Integrals on `T⁴`.** -/
theorem pson_torus_4d_master :
    -- 1. Independent unit-instanton normalization anchors (BPST on ℝ⁴ & 3-block Spin(6) on T⁴)
    (∀ {ρ : ℝ}, 0 < ρ →
      (1 / (128 * π ^ 2)) * ∫ x : Fin 4 → ℝ,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν r σ : ℝ) *
            Matrix.trace (bpstSO3Curvature true ρ μ ν x * bpstSO3Curvature true ρ r σ x) = -1) ∧
    (soInstantonIntegral (M := 6) (fun x μ ν =>
      soCartanCurvature (m := 3) (M := 6) (le_refl 6) (fun a μ' ν' =>
        if a.1 = 0 then 2 * π * (e01FluxTensor.val μ' ν' : ℝ)
        else if a.1 = 1 then 2 * π * (e23FluxTensor.val μ' ν' : ℝ)
        else if a.1 = 2 then -(2 * π * (t4UnitFluxTensor.val μ' ν' : ℝ))
        else 0) μ ν x) = -1) ∧
    -- 2. All four orthogonal families: exact 4D Lebesgue integrals over [0, 1]⁴
    (∀ n : THooftFluxTensor,
      so3InstantonIntegral (fun x μ ν => so3Curvature n μ ν x) =
        (so3FracInstanton t4Form (fluxVecOfTensor n) : ℝ)) ∧
    (∀ {k : ℕ}, 2 ≤ k → ∀ n : THooftFluxTensor,
      soInstantonIntegral (fun x μ ν => soOddCurvature k n μ ν x) =
        (soOddFracInstanton t4Form (fluxVecOfTensor n) : ℝ)) ∧
    (∀ (k : ℕ) (n : THooftFluxTensor),
      soInstantonIntegral (fun x μ ν => pso4kPlus2Curvature k n μ ν x) =
        (pso4kPlus2FracInstanton k t4Form (fluxVecOfTensor n) : ℝ)) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ n_s n_c : THooftFluxTensor,
      soInstantonIntegral (fun x μ ν => pso4kCurvature k n_s n_c μ ν x) =
        (pso4kFracInstanton k t4Form (fluxVecOfTensor n_s) (fluxVecOfTensor n_c) : ℝ)) :=
  ⟨fun hρ => (bpstSO3_instanton_integral hρ).1,
   (untwisted_spin_threeBlock_unit_instanton (m := 3) (M := 6) (le_refl 6) (by omega)).2,
   so3InstantonIntegral_eq_so3FracInstanton,
   fun hk => soOddInstantonIntegral_eq_soOddFracInstanton hk,
   pso4kPlus2InstantonIntegral_eq_pso4kPlus2FracInstanton,
   fun hk => pso4kInstantonIntegral_eq_pso4kFracInstanton hk⟩

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
