/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D.MultiFlavorTorusGaugeIntegral
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Multi-Flavor `QED₂` Bosonized Quadratic Mass Matrix & `(N_f - 1)` Massless Flavor Bosons

*Input structure:* this module takes the `N_f × N_f` bosonized quadratic mass-squared matrix
`M_{ab} = e² / π` (and the bosonized chiral phase sum `∑_a √(4π) φ_a`) as an input from abelian
bosonization of `N_f ≥ 1` massless Dirac flavors coupled to a single 2D `U(1)` gauge field.
Given that input mass matrix, Lean proves its exact linear-algebraic diagonalization:

1. **Flavor-Singlet Eigenmode (`multiFlavorBosonMassMatrix_mulVec_singlet`,
   `multiFlavorBosonQuadForm_eq`):**
   proves that `u_singlet = (1 / √N_f, ..., 1 / √N_f)` is an exact unit eigenvector of the input
   matrix `M` with eigenvalue `m_γ(N_f)² = N_f e² / π`, and decomposes
   `(1/2) φᵀ M φ = (1/2) m_γ(N_f)² Φ₀²`.
2. **`(N_f - 1)` Massless Neutral Flavor Bosons (`neutralFlavorSubspace`,
   `multiFlavorBosonMassMatrix_mulVec_neutral`, `finrank_neutralFlavorSubspace`,
   `multiFlavor_spectrum_dichotomy`):**
   proves `finrank ℝ (neutralFlavorSubspace Nf) = Nf - 1` and `M *ᵥ v = 0` for every neutral
   flavor vector `v` (`∑_a v_a = 0`). Thus, for this bosonized quadratic mass matrix at `N_f ≥ 2`,
   `m_γ(N_f) = |e| √(N_f / π)` is the mass of the photon / flavor-singlet boson ONLY, NOT a mass
   gap of the full `N_f`-boson quadratic spectrum.
3. **Single-Point `'t Hooft` Phase Decoupling (`thooftPhase_decouples_neutral`):**
   proves that the input single-point `'t Hooft` phase sum `∑_a √(4π) φ_a = √(4π N_f) Φ₀` is
   completely independent of all `(N_f - 1)` neutral flavor modes.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D

open scoped Real BigOperators Matrix
open SymmetryPhysics.QFT2D.Schwinger2D

noncomputable section

/-- Input `N_f × N_f` bosonized mass-squared matrix `M_{ab} = e² / π` (taken from abelian
bosonization of `N_f` massless Dirac flavors coupled to a single 2D `U(1)` gauge field):
`(1/2) φᵀ M φ = (e² / (2π)) (∑_{a=1}^{N_f} φ_a)²`. -/
def multiFlavorBosonMassMatrix (e : ℝ) (Nf : ℕ) : Matrix (Fin Nf) (Fin Nf) ℝ :=
  Matrix.of fun _ _ => e ^ 2 / Real.pi

/-- Normalized flavor-singlet unit vector `u_a = 1 / √N_f` in `ℝ^{N_f}`. -/
def singletUnitVec (Nf : ℕ) : Fin Nf → ℝ :=
  fun _ => 1 / Real.sqrt (Nf : ℝ)

/-- Flavor-sum linear functional `v ↦ ∑_{a : Fin Nf} v a`. -/
def flavorSumLinearMap (Nf : ℕ) : (Fin Nf → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ a : Fin Nf, v a
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- The `(N_f - 1)`-dimensional neutral flavor subspace `{v ∈ ℝ^{N_f} | ∑_a v_a = 0}` orthogonal
to the charged flavor-singlet mode. -/
def neutralFlavorSubspace (Nf : ℕ) : Submodule ℝ (Fin Nf → ℝ) :=
  LinearMap.ker (flavorSumLinearMap Nf)

/-- Exact action of the bosonized mass-squared matrix on the flavor-singlet mode:
`M *ᵥ u_singlet = m_γ(N_f)² • u_singlet` with `m_γ(N_f)² = N_f e² / π`. -/
theorem multiFlavorBosonMassMatrix_mulVec_singlet (e : ℝ) (Nf : ℕ) :
    (multiFlavorBosonMassMatrix e Nf).mulVec (singletUnitVec Nf) =
      (multiFlavorSchwingerMass e Nf ^ 2) • singletUnitVec Nf := by
  ext a
  simp only [Matrix.mulVec, dotProduct, multiFlavorBosonMassMatrix, Matrix.of_apply,
    singletUnitVec, Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, multiFlavorSchwingerMass_sq]
  ring

/-- Unit normalization `∑_a (u_singlet a)² = 1` for every `N_f ≥ 1`. -/
theorem singletUnitVec_norm_sq {Nf : ℕ} (hNf : 1 ≤ Nf) :
    ∑ a : Fin Nf, (singletUnitVec Nf a) ^ 2 = 1 := by
  have hN : (0 : ℝ) < (Nf : ℝ) := by exact_mod_cast hNf
  simp only [singletUnitVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    one_div, inv_pow, Real.sq_sqrt hN.le]
  exact mul_inv_cancel₀ hN.ne'

/-- Exact vanishing of the bosonized mass-squared matrix on EVERY neutral flavor mode:
`v ∈ neutralFlavorSubspace Nf → M *ᵥ v = 0`. -/
theorem multiFlavorBosonMassMatrix_mulVec_neutral (e : ℝ) (Nf : ℕ)
    {v : Fin Nf → ℝ} (hv : v ∈ neutralFlavorSubspace Nf) :
    (multiFlavorBosonMassMatrix e Nf).mulVec v = 0 := by
  have hsum : ∑ b : Fin Nf, v b = 0 := hv
  ext a
  simp only [Matrix.mulVec, dotProduct, multiFlavorBosonMassMatrix, Matrix.of_apply,
    Pi.zero_apply, ← Finset.mul_sum, hsum, mul_zero]

/-- Exact orthogonal quadratic-form decomposition:
`(1/2) ∑_{a,b} φ_a M_{ab} φ_b = (1/2) m_γ(N_f)² Φ₀²`, where `Φ₀ = (1 / √N_f) ∑_a φ_a` is the
single massive flavor-singlet boson and all orthogonal neutral modes enter with **zero mass**. -/
theorem multiFlavorBosonQuadForm_eq (e : ℝ) {Nf : ℕ} (hNf : 1 ≤ Nf) (φ : Fin Nf → ℝ) :
    (1 / 2 : ℝ) * ∑ a : Fin Nf, ∑ b : Fin Nf, φ a * multiFlavorBosonMassMatrix e Nf a b * φ b =
      (1 / 2 : ℝ) * multiFlavorSchwingerMass e Nf ^ 2 *
        ((1 / Real.sqrt (Nf : ℝ)) * ∑ a : Fin Nf, φ a) ^ 2 := by
  have hN : (0 : ℝ) < (Nf : ℝ) := by exact_mod_cast hNf
  simp only [multiFlavorBosonMassMatrix, Matrix.of_apply, multiFlavorSchwingerMass_sq]
  have hsum_prod : (∑ a : Fin Nf, ∑ b : Fin Nf, φ a * (e ^ 2 / Real.pi) * φ b) =
      (e ^ 2 / Real.pi) * (∑ a : Fin Nf, φ a) ^ 2 := by
    rw [sq (∑ a : Fin Nf, φ a), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hsum_prod, mul_pow, div_pow, one_pow, Real.sq_sqrt hN.le]
  field_simp [hN.ne', Real.pi_ne_zero]

/-- Exact dimension `finrank ℝ (neutralFlavorSubspace Nf) = Nf - 1` for every `N_f ≥ 1`. -/
theorem finrank_neutralFlavorSubspace {Nf : ℕ} (hNf : 1 ≤ Nf) :
    Module.finrank ℝ (neutralFlavorSubspace Nf) = Nf - 1 := by
  have hsurj : Function.Surjective (flavorSumLinearMap Nf) := by
    intro c
    refine ⟨fun a => if a.1 = 0 then c else 0, ?_⟩
    simp only [flavorSumLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (⟨0, hNf⟩ : Fin Nf)]
    · simp
    · intro b _ hb
      have hb0 : b.1 ≠ 0 := fun h => hb (Fin.ext h)
      simp [hb0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrange : LinearMap.range (flavorSumLinearMap Nf) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (flavorSumLinearMap Nf)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  unfold neutralFlavorSubspace
  omega

/-- **Exact Single-Point `'t Hooft` Phase Decoupling from Neutral Flavor Modes:**
writing `φ = Φ₀ • u_singlet + φ_⊥` with `φ_⊥ ∈ neutralFlavorSubspace Nf`, every neutral mode
cancels identically in `∑_a √(4π) φ_a = √(4π N_f) Φ₀`. -/
theorem thooftPhase_decouples_neutral {Nf : ℕ} (hNf : 1 ≤ Nf) (Φ₀ : ℝ)
    {φ_perp : Fin Nf → ℝ} (hperp : φ_perp ∈ neutralFlavorSubspace Nf) :
    ∑ a : Fin Nf, Real.sqrt (4 * Real.pi) * (Φ₀ * singletUnitVec Nf a + φ_perp a) =
      Real.sqrt (4 * Real.pi * (Nf : ℝ)) * Φ₀ := by
  have hN : (0 : ℝ) < (Nf : ℝ) := by exact_mod_cast hNf
  have hsum_perp : ∑ a : Fin Nf, φ_perp a = 0 := hperp
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_perp, mul_zero, add_zero]
  simp only [singletUnitVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (show (0 : ℝ) ≤ 4 * Real.pi by positivity) (Nf : ℝ)]
  have hsqrtN : (Nf : ℝ) * (1 / Real.sqrt (Nf : ℝ)) = Real.sqrt (Nf : ℝ) := by
    have hne : Real.sqrt (Nf : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
    field_simp [hne]; exact (Real.sq_sqrt hN.le).symm
  calc Real.sqrt (4 * Real.pi) * (Φ₀ * ((Nf : ℝ) * (1 / Real.sqrt (Nf : ℝ))))
      = Real.sqrt (4 * Real.pi) * ((Nf : ℝ) * (1 / Real.sqrt (Nf : ℝ))) * Φ₀ := by ring
    _ = Real.sqrt (4 * Real.pi) * Real.sqrt (Nf : ℝ) * Φ₀ := by rw [hsqrtN]

/-- **Sharp `N_f = 1` vs `N_f ≥ 2` Diagonalization Dichotomy of the Input Bosonized Mass Matrix:**
given the input `N_f × N_f` bosonized mass-squared matrix `multiFlavorBosonMassMatrix e Nf`:
- At `N_f = 1`: `finrank (neutralFlavorSubspace 1) = 0` (the single boson has mass `|e| / √π > 0`).
- At EVERY `N_f ≥ 2`: `finrank (neutralFlavorSubspace Nf) = Nf - 1 ≥ 1`, and there exists an
  explicit nonzero neutral flavor vector `v` (`v 0 = 1, v 1 = -1`) with `M *ᵥ v = 0`, proving that
  for this quadratic mass matrix `m_γ(N_f) = |e| √(N_f / π)` is the mass of the flavor-singlet /
  photon eigenmode ONLY and is NOT a mass gap of the full `N_f`-boson quadratic spectrum. -/
theorem multiFlavor_spectrum_dichotomy {e : ℝ} (he : e ≠ 0) :
    (Module.finrank ℝ (neutralFlavorSubspace 1) = 0 ∧ 0 < multiFlavorSchwingerMass e 1) ∧
    (∀ Nf : ℕ, 2 ≤ Nf →
      Module.finrank ℝ (neutralFlavorSubspace Nf) = Nf - 1 ∧
      0 < Module.finrank ℝ (neutralFlavorSubspace Nf) ∧
      ∃ v : Fin Nf → ℝ, v ≠ 0 ∧ v ∈ neutralFlavorSubspace Nf ∧
        (multiFlavorBosonMassMatrix e Nf).mulVec v = 0) := by
  refine ⟨⟨by simpa using finrank_neutralFlavorSubspace (Nf := 1) le_rfl,
      multiFlavorSchwingerMass_pos he le_rfl⟩, fun Nf hNf => ?_⟩
  have hdim := finrank_neutralFlavorSubspace (Nf := Nf) (by omega)
  refine ⟨hdim, by omega, ?_⟩
  let v : Fin Nf → ℝ := fun a => if a.1 = 0 then 1 else if a.1 = 1 then -1 else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, by omega⟩
    simp [v] at this
  have hv_mem : v ∈ neutralFlavorSubspace Nf := by
    change ∑ a : Fin Nf, v a = 0
    have h01 : (⟨0, by omega⟩ : Fin Nf) ≠ ⟨1, by omega⟩ := by
      intro h; have hval := congrArg Fin.val h; simp at hval
    rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin Nf) (⟨1, by omega⟩ : Fin Nf) h01]
    · simp [v]
    · intro c _ hc
      rcases hc with ⟨hc0, hc1⟩
      have h1 : c.1 ≠ 0 := fun h => hc0 (Fin.ext h)
      have h2 : c.1 ≠ 1 := fun h => hc1 (Fin.ext h)
      simp [v, h1, h2]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact ⟨v, hv_ne, hv_mem, multiFlavorBosonMassMatrix_mulVec_neutral e Nf hv_mem⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D
