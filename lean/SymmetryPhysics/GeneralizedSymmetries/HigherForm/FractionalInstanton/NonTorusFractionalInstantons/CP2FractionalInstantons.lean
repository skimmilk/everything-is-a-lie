/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.NonTorusFractionalInstantons.CP2BundleLift

/-!
# Exact 4D Fractional-Instanton Curvature Integrals & Non-Abelian Witnesses on `ℂℙ²`

Evaluates the exact 4D Lebesgue Chern–Weil curvature integrals of the smooth Fubini–Study
connections on `U₀ = ℂℙ² \ ℂℙ¹ ≅ ℝ⁴` for `SO(3)`, `SO(M)` (`M ≥ 5`), and `PSU(N)` (`N ≥ 2`),
constructs genuinely non-abelian witnesses with unchanged exact charge, and records the non-Spin
fermion coupling obstruction on `ℂℙ²`:

1. **`SO(3)` (`so3CP2_instanton_integral`, `so3CP2_unit_not_half_integer`):**
   `Q = -(1 / 4) m² = so3FracInstanton cp2Form ![m]` (`-1/4` at `m = 1` — proved **NOT
   half-integer**).
2. **`SO(M)` for `M ≥ 5` (`soHighCP2_instanton_integral`, `soHighCP2_unit_half_integer`):**
   `Q = -(1 / 2) m² = soOddFracInstanton cp2Form ![m]` (`-1/2 ∉ ℤ` at `m = 1` — **genuinely
   half-integer** on non-Spin `ℂℙ²`, unlike on Spin `T⁴` and `S² × S²`).
3. **`PSU(N)` for `N ≥ 2` (`psunCP2_instanton_integral`):**
   `Q = -((N - 1) / (2 N)) m² = psunFracInstanton N cp2Form ![m]` (`-1/4` for `PSU(2)`,
   `-1/3` for `PSU(3)`, `-3/8` for `PSU(4)`, `-2/5` for `PSU(5)` at `m = 1`).
4. **Abelian vs. Non-Abelian Scope & Concrete Non-Abelian Witnesses:**
   The baseline Fubini–Study connections are abelian (Cartan-valued). Adding any smooth (`C²`)
   compactly-supported `ad(P)`-valued 1-form perturbation preserves the exact 4D integral by
   `CompactTransgression4D`; explicit genuinely non-abelian witnesses `nonAbelianSO3CP2Conn`
   (`Q = -1/4`) and `nonAbelianPSU3CP2Conn` (`Q = -1/3`) satisfy `[A₁(0), A₂(0)] ≠ 0`.
5. **Non-Spin Fermion Coupling Note on `ℂℙ²`:**
   Because `ℂℙ²` is non-Spin (`w₂(Tℂℙ²) = x ≠ 0`, `¬ IsEvenIntersectionForm cp2Form`), coupling
   fermions on `ℂℙ²` requires a `Spinᶜ` or twisted `(Spin × G) / ℤ₂` structure (connecting
   directly to `CechW2Converse/CP2TwistedWitness.lean` and `SpinCBordism/`).
-/

open _root_.Topology

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons

open Matrix Complex Real MeasureTheory Filter Set
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
open SymmetryPhysics.GeneralizedSymmetries.GKKSAnomaly4D
open SymmetryPhysics.Topology.VanDerBlij
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise

noncomputable section

/-! ### 1. Exact Curvature Tensors and 4D Lebesgue Curvature Integrals on `ℂℙ²` -/

lemma soCP2Conn_ymCurvature {M : ℕ} (hM : 2 * 1 ≤ M) (m : ℤ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    ymCurvature (soCP2Conn hM m) μ ν x = cp2ScalarCurv m μ ν x • soBlockGen hM 0 := by
  unfold ymCurvature soCP2Conn
  rw [partialDeriv4_smul_mat ((contDiff_two_cp2ScalarConn m ν).differentiable (by norm_num) x),
    partialDeriv4_smul_mat ((contDiff_two_cp2ScalarConn m μ).differentiable (by norm_num) x)]
  have hcomm : (cp2ScalarConn m μ x • soBlockGen hM 0) * (cp2ScalarConn m ν x • soBlockGen hM 0) -
      (cp2ScalarConn m ν x • soBlockGen hM 0) * (cp2ScalarConn m μ x • soBlockGen hM 0) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm, sub_self]
  rw [hcomm, add_zero, ← sub_smul, cp2ScalarConn_curv]

lemma psunCP2Conn_ymCurvature (N : ℕ) (m : ℤ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    ymCurvature (psunCP2Conn N m) μ ν x =
      (((cp2ScalarCurv m μ ν x : ℂ) * I) / (N : ℂ)) • fundCocharacter N := by
  unfold ymCurvature psunCP2Conn
  have hd : ∀ α, DifferentiableAt ℝ (fun y =>
      ((cp2ScalarConn m α y : ℂ) * I) / (N : ℂ)) x := fun α =>
    (((Complex.ofRealCLM.contDiff.comp (contDiff_two_cp2ScalarConn m α)).mul
      contDiff_const).div_const _).differentiable (by norm_num) x
  rw [partialDeriv4_smul_mat (hd ν), partialDeriv4_smul_mat (hd μ)]
  have hcomm :
      ((((cp2ScalarConn m μ x : ℂ) * I) / (N : ℂ)) • fundCocharacter N) *
      ((((cp2ScalarConn m ν x : ℂ) * I) / (N : ℂ)) • fundCocharacter N) -
      ((((cp2ScalarConn m ν x : ℂ) * I) / (N : ℂ)) • fundCocharacter N) *
      ((((cp2ScalarConn m μ x : ℂ) * I) / (N : ℂ)) • fundCocharacter N) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm, sub_self]
  rw [hcomm, add_zero, ← sub_smul]
  have hpd_c : ∀ α β, partialDeriv4 (fun y => ((cp2ScalarConn m β y : ℂ) * I) / (N : ℂ)) α x =
      (((partialDeriv4 (cp2ScalarConn m β) α x : ℝ) : ℂ) * I) / (N : ℂ) := fun α β => by
    have h1 := ((contDiff_two_cp2ScalarConn m β).differentiable (by norm_num) x).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Fin 4 → ℝ => (cp2ScalarConn m β y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (cp2ScalarConn m β) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x h1
    have h3 : HasFDerivAt (fun y : Fin 4 → ℝ => ((cp2ScalarConn m β y : ℂ) * I) / (N : ℂ))
        ((I / (N : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ (cp2ScalarConn m β) x))) x := by
      have heq : (fun y : Fin 4 → ℝ => ((cp2ScalarConn m β y : ℂ) * I) / (N : ℂ)) =
          fun y => (I / (N : ℂ)) • (cp2ScalarConn m β y : ℂ) := by
        funext y; simp [smul_eq_mul]; ring
      rw [heq]; exact h2.const_smul (I / (N : ℂ))
    unfold partialDeriv4
    rw [h3.fderiv]; simp [smul_eq_mul]; ring
  rw [hpd_c μ ν, hpd_c ν μ, ← sub_div, ← sub_mul, ← Complex.ofReal_sub, cp2ScalarConn_curv]

lemma soCP2Conn_density_eq {M : ℕ} (hM : 2 * 1 ≤ M) (m : ℤ) (x : Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℝ) *
        Matrix.trace (ymCurvature (soCP2Conn hM m) μ ν x *
          ymCurvature (soCP2Conn hM m) ρ σ x)) =
    -(64 * (m : ℝ) ^ 2) * (1 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3) := by
  have htr : ∀ μ ν ρ σ,
      (leviCivita4 μ ν ρ σ : ℝ) *
        Matrix.trace (ymCurvature (soCP2Conn hM m) μ ν x * ymCurvature (soCP2Conn hM m) ρ σ x) =
      -2 * ((leviCivita4 μ ν ρ σ : ℝ) * cp2ScalarCurv m μ ν x * cp2ScalarCurv m ρ σ x) := fun μ ν ρ σ => by
    rw [soCP2Conn_ymCurvature, soCP2Conn_ymCurvature, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, soBlockGen_trace_mul, if_pos rfl]
    simp only [smul_eq_mul]; ring
  simp_rw [htr, ← Finset.mul_sum, sum_leviCivita4_cp2ScalarCurv]; ring

lemma psunCP2Conn_density_eq {N : ℕ} (hN : 1 ≤ N) (m : ℤ) (x : Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℂ) *
        Matrix.trace (ymCurvature (psunCP2Conn N m) μ ν x *
          ymCurvature (psunCP2Conn N m) ρ σ x)) =
    ((-32 * (((N : ℝ) - 1) / (N : ℝ)) * (m : ℝ) ^ 2 *
      (1 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3) : ℝ) : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htr : ∀ μ ν ρ σ,
      (leviCivita4 μ ν ρ σ : ℂ) *
        Matrix.trace (ymCurvature (psunCP2Conn N m) μ ν x * ymCurvature (psunCP2Conn N m) ρ σ x) =
      -(((N : ℂ) - 1) / (N : ℂ)) * (((leviCivita4 μ ν ρ σ : ℝ) * cp2ScalarCurv m μ ν x *
        cp2ScalarCurv m ρ σ x : ℝ) : ℂ) := fun μ ν ρ σ => by
    rw [psunCP2Conn_ymCurvature, psunCP2Conn_ymCurvature, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, fundCocharacter_trace_sq hN]
    simp only [smul_eq_mul]; push_cast
    have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    field_simp [hN0]; linear_combination
      (leviCivita4 μ ν ρ σ : ℂ) * (cp2ScalarCurv m μ ν x : ℂ) *
        (cp2ScalarCurv m ρ σ x : ℂ) * ((N : ℂ) - 1) * hI2
  simp_rw [htr, ← Finset.mul_sum]
  have hcast : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (((leviCivita4 μ ν ρ σ : ℝ) * cp2ScalarCurv m μ ν x * cp2ScalarCurv m ρ σ x : ℝ) : ℂ)) =
      ((32 * (m : ℝ) ^ 2 * (1 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3) : ℝ) : ℂ) := by
    rw [← sum_leviCivita4_cp2ScalarCurv m x]; push_cast; rfl
  rw [hcast]; push_cast; ring

/-- **Exact 4D `SO(3)` Curvature Integral on `ℂℙ²` (Quarter-Instanton, NOT Half-Integer):**
`Q_{SO(3)}(m) = -(1 / 4) m² = so3FracInstanton cp2Form ![m]`. -/
theorem so3CP2_instanton_integral (m : ℤ) :
    so3InstantonIntegralEuclid (so3CP2Conn m) = -(1 / 4 : ℝ) * (m : ℝ) ^ 2 ∧
    so3InstantonIntegralEuclid (so3CP2Conn m) = (so3FracInstanton cp2Form ![m] : ℝ) := by
  have hval : so3InstantonIntegralEuclid (so3CP2Conn m) = -(1 / 4 : ℝ) * (m : ℝ) ^ 2 := by
    unfold so3InstantonIntegralEuclid so3CP2Conn
    simp_rw [soCP2Conn_density_eq (by omega : 2 * 1 ≤ 3) m, integral_const_mul,
      integral_fubiniStudy_euclid4.2]
    field_simp [Real.pi_ne_zero]; ring
  refine ⟨hval, ?_⟩
  rw [hval]; unfold so3FracInstanton pontryaginSquareLift intersectionPairing cp2Form
  simp [dotProduct, Matrix.mulVec]; ring

/-- At generator flux `m = 1` on `ℂℙ²`, `SO(3)` has charge `-1/4`, which is NOT a half-integer. -/
theorem so3CP2_unit_not_half_integer :
    so3InstantonIntegralEuclid (so3CP2Conn 1) = -(1 / 4 : ℝ) ∧
    ∀ k : ℤ, so3InstantonIntegralEuclid (so3CP2Conn 1) ≠ (k : ℝ) / 2 := by
  have hval : so3InstantonIntegralEuclid (so3CP2Conn 1) = -(1 / 4 : ℝ) := by
    rw [(so3CP2_instanton_integral 1).1]; norm_num
  refine ⟨hval, fun k hk => ?_⟩
  rw [hval] at hk
  have hmul : (-1 : ℝ) = 2 * (k : ℝ) := by linarith
  have hint : (-1 : ℤ) = 2 * k := by exact_mod_cast hmul
  omega

/-- **Exact 4D `SO(M)` (`M ≥ 5`) Curvature Integral on `ℂℙ²` (Genuinely Half-Integer):**
`Q_{SO(M)}(m) = -(1 / 2) m² = soOddFracInstanton cp2Form ![m]`. -/
theorem soHighCP2_instanton_integral {M : ℕ} (hM : 5 ≤ M) (m : ℤ) :
    soInstantonIntegralEuclid (soCP2Conn (by omega : 2 * 1 ≤ M) m) = -(1 / 2 : ℝ) * (m : ℝ) ^ 2 ∧
    soInstantonIntegralEuclid (soCP2Conn (by omega : 2 * 1 ≤ M) m) =
      (soOddFracInstanton cp2Form ![m] : ℝ) := by
  have hval : soInstantonIntegralEuclid (soCP2Conn (by omega : 2 * 1 ≤ M) m) =
      -(1 / 2 : ℝ) * (m : ℝ) ^ 2 := by
    unfold soInstantonIntegralEuclid
    simp_rw [soCP2Conn_density_eq (by omega : 2 * 1 ≤ M) m, integral_const_mul,
      integral_fubiniStudy_euclid4.2]
    field_simp [Real.pi_ne_zero]
  refine ⟨hval, ?_⟩
  rw [hval]; unfold soOddFracInstanton pontryaginSquareLift intersectionPairing cp2Form
  simp [dotProduct, Matrix.mulVec]; ring

/-- At generator flux `m = 1` on `ℂℙ²`, every `SO(M)` (`M ≥ 5`) has genuine half-integer charge
`-1/2 ∉ ℤ`. -/
theorem soHighCP2_unit_half_integer {M : ℕ} (hM : 5 ≤ M) :
    soInstantonIntegralEuclid (soCP2Conn (by omega : 2 * 1 ≤ M) 1) = -(1 / 2 : ℝ) ∧
    ∀ k : ℤ, soInstantonIntegralEuclid (soCP2Conn (by omega : 2 * 1 ≤ M) 1) ≠ (k : ℝ) := by
  have hval : soInstantonIntegralEuclid (soCP2Conn (by omega : 2 * 1 ≤ M) 1) = -(1 / 2 : ℝ) := by
    rw [(soHighCP2_instanton_integral hM 1).1]; norm_num
  refine ⟨hval, fun k hk => ?_⟩
  rw [hval] at hk
  have hmul : (-1 : ℝ) = 2 * (k : ℝ) := by linarith
  have hint : (-1 : ℤ) = 2 * k := by exact_mod_cast hmul
  omega

/-- **Exact 4D `PSU(N)` (`N ≥ 2`) Curvature Integral on `ℂℙ²`:**
`Q_{PSU(N)}(m) = -((N - 1) / (2 N)) m² = psunFracInstanton N cp2Form ![m]`. -/
theorem psunCP2_instanton_integral {N : ℕ} (hN : 2 ≤ N) (m : ℤ) :
    psunInstantonIntegralEuclid (psunCP2Conn N m) =
      -(((N : ℝ) - 1) / (2 * (N : ℝ))) * (m : ℝ) ^ 2 ∧
    psunInstantonIntegralEuclid (psunCP2Conn N m) = (psunFracInstanton N cp2Form ![m] : ℝ) := by
  have hval : psunInstantonIntegralEuclid (psunCP2Conn N m) =
      -(((N : ℝ) - 1) / (2 * (N : ℝ))) * (m : ℝ) ^ 2 := by
    unfold psunInstantonIntegralEuclid
    have hre : ∀ x : Fin 4 → ℝ,
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : ℝ) *
            (Matrix.trace (ymCurvature (psunCP2Conn N m) μ ν x *
              ymCurvature (psunCP2Conn N m) ρ σ x)).re) =
        (-32 * (((N : ℝ) - 1) / (N : ℝ)) * (m : ℝ) ^ 2) *
          (1 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3) := fun x => by
      have hc := congrArg Complex.re (psunCP2Conn_density_eq (by omega : 1 ≤ N) m x)
      rw [Complex.ofReal_re] at hc
      simp only [Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        zero_mul, sub_zero] at hc
      rw [hc]
    simp_rw [hre, integral_const_mul, integral_fubiniStudy_euclid4.2]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [Real.pi_ne_zero, hN0]
  refine ⟨hval, ?_⟩
  rw [hval]; unfold psunFracInstanton pontryaginSquareLift intersectionPairing cp2Form
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.cons_val_zero,
    Rat.cast_div, Rat.cast_mul, Rat.cast_neg, Rat.cast_sub,
    Rat.cast_natCast, Rat.cast_intCast, Rat.cast_one, Rat.cast_ofNat]
  push_cast; field_simp [hN0]

/-! ### 2. Genuinely Non-Abelian Witnesses & Non-Spin Fermion Structure on `ℂℙ²` -/

/-- Genuinely non-abelian `C²` `SO(3)` connection on `ℂℙ²` (`w₂ = x`). -/
def nonAbelianSO3CP2Conn (ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  so3CP2Conn 1 ν x + nonAbelianSO3Perturb ν x

/-- Genuinely non-abelian `C²` `PSU(3)` connection on `ℂℙ²` (`m = 1`). -/
def nonAbelianPSU3CP2Conn (ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  psunCP2Conn 3 1 ν x + nonAbelianPSU3Perturb ν x

/-- **Genuinely Non-Abelian Fractional Witnesses & Non-Spin Structure on `ℂℙ²`:**
1. Adding compactly-supported smooth `ad(P)`-valued perturbations preserves the exact 4D curvature
   integrals (`Q_{SO(3)} = -1/4`, `Q_{PSU(3)} = -1/3`) while making `[A₁(0), A₂(0)] ≠ 0`.
2. `ℂℙ²` is non-Spin (`¬ IsEvenIntersectionForm cp2Form`, Wu characteristic vector `w₂ = ![1]`),
   so coupling fermions on `ℂℙ²` requires a `Spinᶜ` or twisted `(Spin × G) / ℤ₂` structure. -/
theorem nonabelian_cp2_witnesses_and_nonspin :
    so3InstantonIntegralEuclid nonAbelianSO3CP2Conn = -(1 / 4 : ℝ) ∧
    (nonAbelianSO3CP2Conn 1 0 * nonAbelianSO3CP2Conn 2 0 ≠
      nonAbelianSO3CP2Conn 2 0 * nonAbelianSO3CP2Conn 1 0) ∧
    psunInstantonIntegralEuclid nonAbelianPSU3CP2Conn = -(1 / 3 : ℝ) ∧
    (nonAbelianPSU3CP2Conn 1 0 * nonAbelianPSU3CP2Conn 2 0 ≠
      nonAbelianPSU3CP2Conn 2 0 * nonAbelianPSU3CP2Conn 1 0) ∧
    (¬ IsEvenIntersectionForm cp2Form ∧ IsCharacteristic cp2Form ![1]) := by
  have hpert_so3 : ∀ ν, ContDiff ℝ 2 (nonAbelianSO3Perturb ν) := fun ν => by
    fin_cases ν <;> first | exact contDiff_const | exact contDiff_two_bump4D.smul contDiff_const
  have hpert_psu3 : ∀ ν, ContDiff ℝ 2 (nonAbelianPSU3Perturb ν) := fun ν => by
    fin_cases ν <;>
      first | exact contDiff_const
            | exact (Complex.ofRealCLM.contDiff.comp contDiff_two_bump4D).smul contDiff_const
  have hsupp_so3 : ∀ ν x, (∃ μ : Fin 4, 1 ≤ |x μ|) → nonAbelianSO3Perturb ν x = 0 := fun ν x hx => by
    fin_cases ν <;> simp [nonAbelianSO3Perturb, bump4D_eq_zero_of_abs_ge hx]
  have hsupp_psu3 : ∀ ν x, (∃ μ : Fin 4, 1 ≤ |x μ|) → nonAbelianPSU3Perturb ν x = 0 := fun ν x hx => by
    fin_cases ν <;> simp [nonAbelianPSU3Perturb, bump4D_eq_zero_of_abs_ge hx]
  have hint_so3 : Integrable (fun x : Fin 4 → ℝ =>
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) *
          Matrix.trace (ymCurvature (so3CP2Conn 1) μ ν x *
            ymCurvature (so3CP2Conn 1) ρ σ x)) volume := by
    simp_rw [so3CP2Conn, soCP2Conn_density_eq (by omega : 2 * 1 ≤ 3) 1]
    exact integral_fubiniStudy_euclid4.1.const_mul _
  have hint_psu3 : Integrable (fun x : Fin 4 → ℝ =>
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℂ) *
          Matrix.trace (ymCurvature (psunCP2Conn 3 1) μ ν x *
            ymCurvature (psunCP2Conn 3 1) ρ σ x)) volume := by
    simp_rw [psunCP2Conn_density_eq (by omega : 1 ≤ 3) 1]
    exact Complex.ofRealCLM.integrable_comp (integral_fubiniStudy_euclid4.1.const_mul _)
  refine ⟨?_, ?_, ?_, ?_, cp2Form_not_isEven, cp2Form_char⟩
  · rw [show nonAbelianSO3CP2Conn = fun ν x => so3CP2Conn 1 ν x + nonAbelianSO3Perturb ν x from rfl,
      so3InstantonIntegralEuclid_add_compact zero_lt_one (A₀ := so3CP2Conn 1)
        (contDiff_two_soCP2Conn _ 1) hpert_so3 hsupp_so3 hint_so3,
      (so3CP2_instanton_integral 1).1]; norm_num
  · intro h
    have h01 : nonAbelianSO3CP2Conn 1 0 = so3AdjGen 0 := by
      simp [nonAbelianSO3CP2Conn, so3CP2Conn, soCP2Conn, cp2ScalarConn, nonAbelianSO3Perturb,
        bump4D_zero]
    have h02 : nonAbelianSO3CP2Conn 2 0 = so3AdjGen 1 := by
      simp [nonAbelianSO3CP2Conn, so3CP2Conn, soCP2Conn, cp2ScalarConn, nonAbelianSO3Perturb,
        bump4D_zero]
    rw [h01, h02] at h
    have hcomm := (so3AdjGen_properties 0 1).2.2
    rw [sub_eq_zero.mpr h, Fin.sum_univ_three] at hcomm
    have he0 : SymmetryPhysics.Gauge.BPSTInstanton4D.eps3 0 1 0 = 0 := by
      unfold SymmetryPhysics.Gauge.BPSTInstanton4D.eps3; norm_cast
    have he1 : SymmetryPhysics.Gauge.BPSTInstanton4D.eps3 0 1 1 = 0 := by
      unfold SymmetryPhysics.Gauge.BPSTInstanton4D.eps3; norm_cast
    have he2 : SymmetryPhysics.Gauge.BPSTInstanton4D.eps3 0 1 2 = 1 := by
      unfold SymmetryPhysics.Gauge.BPSTInstanton4D.eps3; norm_cast
    rw [he0, he1, he2, zero_smul, zero_smul, one_smul, zero_add, zero_add,
      (so3AdjGen_properties 2 2).1] at hcomm
    have hent := congrFun (congrFun hcomm 1) 0
    simp [soBlockGen, mkBlockDiag, so2Gen] at hent
  · rw [show nonAbelianPSU3CP2Conn = fun ν x => psunCP2Conn 3 1 ν x + nonAbelianPSU3Perturb ν x from rfl,
      psunInstantonIntegralEuclid_add_compact zero_lt_one (contDiff_two_psunCP2Conn 3 1)
        hpert_psu3 hsupp_psu3 hint_psu3, (psunCP2_instanton_integral (by omega) 1).1]; norm_num
  · intro h
    have h01 : nonAbelianPSU3CP2Conn 1 0 = su3Gen1 := by
      simp [nonAbelianPSU3CP2Conn, psunCP2Conn, cp2ScalarConn, nonAbelianPSU3Perturb, bump4D_zero]
    have h02 : nonAbelianPSU3CP2Conn 2 0 = su3Gen2 := by
      simp [nonAbelianPSU3CP2Conn, psunCP2Conn, cp2ScalarConn, nonAbelianPSU3Perturb, bump4D_zero]
    rw [h01, h02] at h
    have hent := congrFun (congrFun h 0) 0
    simp [su3Gen1, su3Gen2, Matrix.mul_apply, Fin.sum_univ_three] at hent
    exact Complex.I_ne_zero (by linear_combination -hent / 2)

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons
