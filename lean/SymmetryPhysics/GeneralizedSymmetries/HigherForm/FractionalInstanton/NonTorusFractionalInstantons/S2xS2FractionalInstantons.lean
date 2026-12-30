/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.NonTorusFractionalInstantons.S2xS2AtlasAndConn

/-!
# Exact 4D Fractional-Instanton Curvature Integrals and Non-Abelian Witnesses on `S² × S²`

Evaluates the exact 4D Lebesgue Chern–Weil curvature integrals of the smooth Hopf monopole
connections on `(S² \ {∞}) × (S² \ {∞}) ≅ ℝ⁴` for `SO(3)`, `SO(M)` (`M ≥ 5`), and `PSU(N)`
(`N ≥ 2`), and constructs genuinely non-abelian perturbations with unchanged exact charge:

1. **`SO(3)` (`so3S2xS2_instanton_integral`):** `Q = -(1 / 2) m₁ m₂ = so3FracInstanton s2xs2Form ![m₁, m₂]`
   (`-1/2 ≡ 1/2 (mod ℤ)` at unit flux `(1, 1)`).
2. **`SO(M)` for `M ≥ 5` (`soHighS2xS2_instanton_integral`):**
   `Q = -m₁ m₂ = soOddFracInstanton s2xs2Form ![m₁, m₂] ∈ ℤ` (`-1 ∈ ℤ` at `(1, 1)` — always an
   integer on Spin `S² × S²`, contrasting sharply with `SO(3)`).
3. **`PSU(N)` for `N ≥ 2` (`psunS2xS2_instanton_integral`):**
   `Q = -((N - 1) / N) m₁ m₂ = psunFracInstanton N s2xs2Form ![m₁, m₂]`
   (`-(N - 1) / N ≡ 1 / N (mod ℤ)` at `(1, 1)`).
4. **Abelian vs. Non-Abelian Scope & Concrete Non-Abelian Witnesses:**
   The baseline Hopf monopole connections are abelian (Cartan-valued). Adding any smooth (`C²`)
   compactly-supported `ad(P)`-valued 1-form perturbation preserves the exact 4D integral by
   `CompactTransgression4D`; explicit genuinely non-abelian witnesses `nonAbelianSO3S2xS2Conn`
   (`Q = -1/2`) and `nonAbelianPSU3S2xS2Conn` (`Q = -2/3`) satisfy `[A₁(0), A₂(0)] ≠ 0`.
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

/-! ### 1. Exact Curvature Tensors and 4D Lebesgue Curvature Integrals on `S² × S²` -/

lemma soS2xS2Conn_ymCurvature {M : ℕ} (hM : 2 * 1 ≤ M) (m₁ m₂ : ℤ) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) :
    ymCurvature (soS2xS2Conn hM m₁ m₂) μ ν x =
      s2xs2ScalarCurv m₁ m₂ μ ν x • soBlockGen hM 0 := by
  unfold ymCurvature soS2xS2Conn
  rw [partialDeriv4_smul_mat ((contDiff_two_s2xs2ScalarConn m₁ m₂ ν).differentiable (by norm_num) x),
    partialDeriv4_smul_mat ((contDiff_two_s2xs2ScalarConn m₁ m₂ μ).differentiable (by norm_num) x)]
  have hcomm : (s2xs2ScalarConn m₁ m₂ μ x • soBlockGen hM 0) *
      (s2xs2ScalarConn m₁ m₂ ν x • soBlockGen hM 0) -
      (s2xs2ScalarConn m₁ m₂ ν x • soBlockGen hM 0) *
      (s2xs2ScalarConn m₁ m₂ μ x • soBlockGen hM 0) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm, sub_self]
  rw [hcomm, add_zero, ← sub_smul, s2xs2ScalarConn_curv]

lemma psunS2xS2Conn_ymCurvature (N : ℕ) (m₁ m₂ : ℤ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    ymCurvature (psunS2xS2Conn N m₁ m₂) μ ν x =
      (((s2xs2ScalarCurv m₁ m₂ μ ν x : ℂ) * I) / (N : ℂ)) • fundCocharacter N := by
  unfold ymCurvature psunS2xS2Conn
  have hd : ∀ α, DifferentiableAt ℝ (fun y =>
      ((s2xs2ScalarConn m₁ m₂ α y : ℂ) * I) / (N : ℂ)) x := fun α =>
    (((Complex.ofRealCLM.contDiff.comp (contDiff_two_s2xs2ScalarConn m₁ m₂ α)).mul
      contDiff_const).div_const _).differentiable (by norm_num) x
  rw [partialDeriv4_smul_mat (hd ν), partialDeriv4_smul_mat (hd μ)]
  have hcomm :
      ((((s2xs2ScalarConn m₁ m₂ μ x : ℂ) * I) / (N : ℂ)) • fundCocharacter N) *
      ((((s2xs2ScalarConn m₁ m₂ ν x : ℂ) * I) / (N : ℂ)) • fundCocharacter N) -
      ((((s2xs2ScalarConn m₁ m₂ ν x : ℂ) * I) / (N : ℂ)) • fundCocharacter N) *
      ((((s2xs2ScalarConn m₁ m₂ μ x : ℂ) * I) / (N : ℂ)) • fundCocharacter N) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm, sub_self]
  rw [hcomm, add_zero, ← sub_smul]
  have hpd_c : ∀ α β, partialDeriv4 (fun y => ((s2xs2ScalarConn m₁ m₂ β y : ℂ) * I) / (N : ℂ)) α x =
      (((partialDeriv4 (s2xs2ScalarConn m₁ m₂ β) α x : ℝ) : ℂ) * I) / (N : ℂ) := fun α β => by
    have h1 := ((contDiff_two_s2xs2ScalarConn m₁ m₂ β).differentiable (by norm_num) x).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Fin 4 → ℝ => (s2xs2ScalarConn m₁ m₂ β y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (s2xs2ScalarConn m₁ m₂ β) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x h1
    have h3 : HasFDerivAt (fun y : Fin 4 → ℝ => ((s2xs2ScalarConn m₁ m₂ β y : ℂ) * I) / (N : ℂ))
        ((I / (N : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ (s2xs2ScalarConn m₁ m₂ β) x))) x := by
      have heq : (fun y : Fin 4 → ℝ => ((s2xs2ScalarConn m₁ m₂ β y : ℂ) * I) / (N : ℂ)) =
          fun y => (I / (N : ℂ)) • (s2xs2ScalarConn m₁ m₂ β y : ℂ) := by
        funext y; simp [smul_eq_mul]; ring
      rw [heq]; exact h2.const_smul (I / (N : ℂ))
    unfold partialDeriv4
    rw [h3.fderiv]; simp [smul_eq_mul]; ring
  rw [hpd_c μ ν, hpd_c ν μ, ← sub_div, ← sub_mul, ← Complex.ofReal_sub, s2xs2ScalarConn_curv]

lemma sum_leviCivita4_s2xs2ScalarCurv (m₁ m₂ : ℤ) (x : Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℝ) * s2xs2ScalarCurv m₁ m₂ μ ν x * s2xs2ScalarCurv m₁ m₂ ρ σ x) =
    32 * (m₁ : ℝ) * (m₂ : ℝ) *
      (1 / ((1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 * (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2)) := by
  rw [Fin.sum_univ_four]; simp only [Fin.sum_univ_four, s2xs2ScalarCurv]
  have hval : leviCivita4 0 1 2 3 = 1 ∧ leviCivita4 0 1 3 2 = -1 ∧
      leviCivita4 1 0 2 3 = -1 ∧ leviCivita4 1 0 3 2 = 1 ∧
      leviCivita4 2 3 0 1 = 1 ∧ leviCivita4 2 3 1 0 = -1 ∧
      leviCivita4 3 2 0 1 = -1 ∧ leviCivita4 3 2 1 0 = 1 ∧
      leviCivita4 0 1 0 1 = 0 ∧ leviCivita4 0 1 1 0 = 0 ∧
      leviCivita4 1 0 0 1 = 0 ∧ leviCivita4 1 0 1 0 = 0 ∧
      leviCivita4 2 3 2 3 = 0 ∧ leviCivita4 2 3 3 2 = 0 ∧
      leviCivita4 3 2 2 3 = 0 ∧ leviCivita4 3 2 3 2 = 0 := by decide
  simp only [hval, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, mul_zero,
    one_mul, neg_mul, add_zero, zero_add]
  have h1 : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h2 : 0 < 1 + x 2 ^ 2 + x 3 ^ 2 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  field_simp [h1.ne', h2.ne']; ring

lemma soS2xS2Conn_density_eq {M : ℕ} (hM : 2 * 1 ≤ M) (m₁ m₂ : ℤ) (x : Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℝ) *
        Matrix.trace (ymCurvature (soS2xS2Conn hM m₁ m₂) μ ν x *
          ymCurvature (soS2xS2Conn hM m₁ m₂) ρ σ x)) =
    -(64 * (m₁ : ℝ) * (m₂ : ℝ)) *
      (1 / ((1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 * (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2)) := by
  have htr : ∀ μ ν ρ σ,
      (leviCivita4 μ ν ρ σ : ℝ) *
        Matrix.trace (ymCurvature (soS2xS2Conn hM m₁ m₂) μ ν x *
          ymCurvature (soS2xS2Conn hM m₁ m₂) ρ σ x) =
      -2 * ((leviCivita4 μ ν ρ σ : ℝ) * s2xs2ScalarCurv m₁ m₂ μ ν x *
        s2xs2ScalarCurv m₁ m₂ ρ σ x) := fun μ ν ρ σ => by
    rw [soS2xS2Conn_ymCurvature, soS2xS2Conn_ymCurvature, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, soBlockGen_trace_mul, if_pos rfl]
    simp only [smul_eq_mul]; ring
  simp_rw [htr, ← Finset.mul_sum, sum_leviCivita4_s2xs2ScalarCurv]; ring

lemma psunS2xS2Conn_density_eq {N : ℕ} (hN : 1 ≤ N) (m₁ m₂ : ℤ) (x : Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℂ) *
        Matrix.trace (ymCurvature (psunS2xS2Conn N m₁ m₂) μ ν x *
          ymCurvature (psunS2xS2Conn N m₁ m₂) ρ σ x)) =
    ((-32 * (((N : ℝ) - 1) / (N : ℝ)) * (m₁ : ℝ) * (m₂ : ℝ) *
      (1 / ((1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 * (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2)) : ℝ) : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htr : ∀ μ ν ρ σ,
      (leviCivita4 μ ν ρ σ : ℂ) *
        Matrix.trace (ymCurvature (psunS2xS2Conn N m₁ m₂) μ ν x *
          ymCurvature (psunS2xS2Conn N m₁ m₂) ρ σ x) =
      -(((N : ℂ) - 1) / (N : ℂ)) * (((leviCivita4 μ ν ρ σ : ℝ) * s2xs2ScalarCurv m₁ m₂ μ ν x *
        s2xs2ScalarCurv m₁ m₂ ρ σ x : ℝ) : ℂ) := fun μ ν ρ σ => by
    rw [psunS2xS2Conn_ymCurvature, psunS2xS2Conn_ymCurvature, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, fundCocharacter_trace_sq hN]
    simp only [smul_eq_mul]; push_cast
    have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    field_simp [hN0]; linear_combination
      (leviCivita4 μ ν ρ σ : ℂ) * (s2xs2ScalarCurv m₁ m₂ μ ν x : ℂ) *
        (s2xs2ScalarCurv m₁ m₂ ρ σ x : ℂ) * ((N : ℂ) - 1) * hI2
  simp_rw [htr, ← Finset.mul_sum]
  have hcast : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (((leviCivita4 μ ν ρ σ : ℝ) * s2xs2ScalarCurv m₁ m₂ μ ν x *
        s2xs2ScalarCurv m₁ m₂ ρ σ x : ℝ) : ℂ)) =
      ((32 * (m₁ : ℝ) * (m₂ : ℝ) *
        (1 / ((1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 * (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2)) : ℝ) : ℂ) := by
    rw [← sum_leviCivita4_s2xs2ScalarCurv m₁ m₂ x]; push_cast; rfl
  rw [hcast]; push_cast; ring

/-- **Exact 4D `SO(3)` Curvature Integral on `S² × S²`:**
`Q_{SO(3)}(m₁, m₂) = -(1 / 2) m₁ m₂ = so3FracInstanton s2xs2Form ![m₁, m₂]`, yielding
`-1/2 ≡ 1/2 (mod ℤ)` at unit flux `(1, 1)`. -/
theorem so3S2xS2_instanton_integral (m₁ m₂ : ℤ) :
    so3InstantonIntegralEuclid (so3S2xS2Conn m₁ m₂) = -(1 / 2 : ℝ) * (m₁ : ℝ) * (m₂ : ℝ) ∧
    so3InstantonIntegralEuclid (so3S2xS2Conn m₁ m₂) =
      (so3FracInstanton s2xs2Form ![m₁, m₂] : ℝ) := by
  have hval : so3InstantonIntegralEuclid (so3S2xS2Conn m₁ m₂) =
      -(1 / 2 : ℝ) * (m₁ : ℝ) * (m₂ : ℝ) := by
    unfold so3InstantonIntegralEuclid so3S2xS2Conn
    simp_rw [soS2xS2Conn_density_eq (by omega : 2 * 1 ≤ 3) m₁ m₂, integral_const_mul,
      integral_prod_radial_euclid4.2]
    field_simp [Real.pi_ne_zero]; ring
  refine ⟨hval, ?_⟩
  rw [hval]; unfold so3FracInstanton pontryaginSquareLift intersectionPairing s2xs2Form
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

/-- **Exact 4D `SO(M)` (`M ≥ 5`) Curvature Integral on `S² × S²`:**
`Q_{SO(M)}(m₁, m₂) = -m₁ m₂ = soOddFracInstanton s2xs2Form ![m₁, m₂] ∈ ℤ` — always an integer
on Spin `S² × S²` (`-1 ∈ ℤ` at `(1, 1)`), contrasting sharply with `SO(3)` (`-1/2`). -/
theorem soHighS2xS2_instanton_integral {M : ℕ} (hM : 5 ≤ M) (m₁ m₂ : ℤ) :
    soInstantonIntegralEuclid (soS2xS2Conn (by omega : 2 * 1 ≤ M) m₁ m₂) =
      -((m₁ : ℝ) * (m₂ : ℝ)) ∧
    soInstantonIntegralEuclid (soS2xS2Conn (by omega : 2 * 1 ≤ M) m₁ m₂) =
      (soOddFracInstanton s2xs2Form ![m₁, m₂] : ℝ) ∧
    ∃ k : ℤ, soInstantonIntegralEuclid (soS2xS2Conn (by omega : 2 * 1 ≤ M) m₁ m₂) = (k : ℝ) := by
  have hval : soInstantonIntegralEuclid (soS2xS2Conn (by omega : 2 * 1 ≤ M) m₁ m₂) =
      -((m₁ : ℝ) * (m₂ : ℝ)) := by
    unfold soInstantonIntegralEuclid
    simp_rw [soS2xS2Conn_density_eq (by omega : 2 * 1 ≤ M) m₁ m₂, integral_const_mul,
      integral_prod_radial_euclid4.2]
    field_simp [Real.pi_ne_zero]
  refine ⟨hval, ?_, -(m₁ * m₂), by rw [hval]; push_cast; ring⟩
  rw [hval]; unfold soOddFracInstanton pontryaginSquareLift intersectionPairing s2xs2Form
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

/-- **Exact 4D `PSU(N)` (`N ≥ 2`) Curvature Integral on `S² × S²`:**
`Q_{PSU(N)}(m₁, m₂) = -((N - 1) / N) m₁ m₂ = psunFracInstanton N s2xs2Form ![m₁, m₂]`, yielding
`-(N - 1) / N ≡ 1 / N (mod ℤ)` at unit flux `(1, 1)`. -/
theorem psunS2xS2_instanton_integral {N : ℕ} (hN : 2 ≤ N) (m₁ m₂ : ℤ) :
    psunInstantonIntegralEuclid (psunS2xS2Conn N m₁ m₂) =
      -(((N : ℝ) - 1) / (N : ℝ)) * (m₁ : ℝ) * (m₂ : ℝ) ∧
    psunInstantonIntegralEuclid (psunS2xS2Conn N m₁ m₂) =
      (psunFracInstanton N s2xs2Form ![m₁, m₂] : ℝ) := by
  have hval : psunInstantonIntegralEuclid (psunS2xS2Conn N m₁ m₂) =
      -(((N : ℝ) - 1) / (N : ℝ)) * (m₁ : ℝ) * (m₂ : ℝ) := by
    unfold psunInstantonIntegralEuclid
    have hre : ∀ x : Fin 4 → ℝ,
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : ℝ) *
            (Matrix.trace (ymCurvature (psunS2xS2Conn N m₁ m₂) μ ν x *
              ymCurvature (psunS2xS2Conn N m₁ m₂) ρ σ x)).re) =
        (-32 * (((N : ℝ) - 1) / (N : ℝ)) * (m₁ : ℝ) * (m₂ : ℝ)) *
          (1 / ((1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 * (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2)) := fun x => by
      have hc := congrArg Complex.re (psunS2xS2Conn_density_eq (by omega : 1 ≤ N) m₁ m₂ x)
      rw [Complex.ofReal_re] at hc
      simp only [Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        zero_mul, sub_zero] at hc
      rw [hc]
    simp_rw [hre, integral_const_mul, integral_prod_radial_euclid4.2]
    field_simp [Real.pi_ne_zero]
  refine ⟨hval, ?_⟩
  rw [hval]; unfold psunFracInstanton pontryaginSquareLift intersectionPairing s2xs2Form
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; field_simp [hN0]; ring

/-! ### 2. Genuinely Non-Abelian Perturbations & Witnesses on `S² × S²` -/

/-- Compactly-supported smooth (`C²`) non-abelian `𝔰𝔬(3)` perturbation. -/
def nonAbelianSO3Perturb (ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  match ν with
  | 1 => bump4D x • so3AdjGen 0
  | 2 => bump4D x • so3AdjGen 1
  | _ => 0

/-- Compactly-supported smooth (`C²`) non-abelian `𝔰𝔲(3)` perturbation. -/
def nonAbelianPSU3Perturb (ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  match ν with
  | 1 => (bump4D x : ℂ) • su3Gen1
  | 2 => (bump4D x : ℂ) • su3Gen2
  | _ => 0

/-- Genuinely non-abelian `C²` `SO(3)` connection on `S² × S²` (`w₂ = (1, 1)`). -/
def nonAbelianSO3S2xS2Conn (ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  so3S2xS2Conn 1 1 ν x + nonAbelianSO3Perturb ν x

/-- Genuinely non-abelian `C²` `PSU(3)` connection on `S² × S²` (`m = (1, 1)`). -/
def nonAbelianPSU3S2xS2Conn (ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  psunS2xS2Conn 3 1 1 ν x + nonAbelianPSU3Perturb ν x

/-- **Genuinely Non-Abelian Fractional Witnesses on `S² × S²`:**
Adding compactly-supported smooth `ad(P)`-valued perturbations preserves the exact 4D curvature
integrals (`Q_{SO(3)} = -1/2`, `Q_{PSU(3)} = -2/3`) while making `[A₁(0), A₂(0)] ≠ 0`. -/
theorem nonabelian_s2xs2_witnesses :
    so3InstantonIntegralEuclid nonAbelianSO3S2xS2Conn = -(1 / 2 : ℝ) ∧
    (nonAbelianSO3S2xS2Conn 1 0 * nonAbelianSO3S2xS2Conn 2 0 ≠
      nonAbelianSO3S2xS2Conn 2 0 * nonAbelianSO3S2xS2Conn 1 0) ∧
    psunInstantonIntegralEuclid nonAbelianPSU3S2xS2Conn = -(2 / 3 : ℝ) ∧
    (nonAbelianPSU3S2xS2Conn 1 0 * nonAbelianPSU3S2xS2Conn 2 0 ≠
      nonAbelianPSU3S2xS2Conn 2 0 * nonAbelianPSU3S2xS2Conn 1 0) := by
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
          Matrix.trace (ymCurvature (so3S2xS2Conn 1 1) μ ν x *
            ymCurvature (so3S2xS2Conn 1 1) ρ σ x)) volume := by
    simp_rw [so3S2xS2Conn, soS2xS2Conn_density_eq (by omega : 2 * 1 ≤ 3) 1 1]
    exact integral_prod_radial_euclid4.1.const_mul _
  have hint_psu3 : Integrable (fun x : Fin 4 → ℝ =>
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℂ) *
          Matrix.trace (ymCurvature (psunS2xS2Conn 3 1 1) μ ν x *
            ymCurvature (psunS2xS2Conn 3 1 1) ρ σ x)) volume := by
    simp_rw [psunS2xS2Conn_density_eq (by omega : 1 ≤ 3) 1 1]
    exact Complex.ofRealCLM.integrable_comp (integral_prod_radial_euclid4.1.const_mul _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show nonAbelianSO3S2xS2Conn = fun ν x => so3S2xS2Conn 1 1 ν x + nonAbelianSO3Perturb ν x from rfl,
      so3InstantonIntegralEuclid_add_compact zero_lt_one (A₀ := so3S2xS2Conn 1 1)
        (contDiff_two_soS2xS2Conn _ 1 1) hpert_so3 hsupp_so3 hint_so3,
      (so3S2xS2_instanton_integral 1 1).1]; norm_num
  · intro h
    have h01 : nonAbelianSO3S2xS2Conn 1 0 = so3AdjGen 0 := by
      simp [nonAbelianSO3S2xS2Conn, so3S2xS2Conn, soS2xS2Conn, s2xs2ScalarConn, hopfAlpha1,
        nonAbelianSO3Perturb, bump4D_zero]
    have h02 : nonAbelianSO3S2xS2Conn 2 0 = so3AdjGen 1 := by
      simp [nonAbelianSO3S2xS2Conn, so3S2xS2Conn, soS2xS2Conn, s2xs2ScalarConn, hopfAlpha0,
        nonAbelianSO3Perturb, bump4D_zero]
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
  · rw [show nonAbelianPSU3S2xS2Conn = fun ν x => psunS2xS2Conn 3 1 1 ν x + nonAbelianPSU3Perturb ν x from rfl,
      psunInstantonIntegralEuclid_add_compact zero_lt_one (contDiff_two_psunS2xS2Conn 3 1 1)
        hpert_psu3 hsupp_psu3 hint_psu3, (psunS2xS2_instanton_integral (by omega) 1 1).1]; norm_num
  · intro h
    have h01 : nonAbelianPSU3S2xS2Conn 1 0 = su3Gen1 := by
      simp [nonAbelianPSU3S2xS2Conn, psunS2xS2Conn, s2xs2ScalarConn, hopfAlpha1,
        nonAbelianPSU3Perturb, bump4D_zero]
    have h02 : nonAbelianPSU3S2xS2Conn 2 0 = su3Gen2 := by
      simp [nonAbelianPSU3S2xS2Conn, psunS2xS2Conn, s2xs2ScalarConn, hopfAlpha0,
        nonAbelianPSU3Perturb, bump4D_zero]
    rw [h01, h02] at h
    have hent := congrFun (congrFun h 0) 0
    simp [su3Gen1, su3Gen2, Matrix.mul_apply, Fin.sum_univ_three] at hent
    exact Complex.I_ne_zero (by linear_combination -hent / 2)

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons
