/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeTorusNelsonWick

/-!
# Lattice Dirichlet Precision/Covariance Matrices and Gaussian Conditioning (`0 ≤ C_Ω ≤ C_T|_Ω`)

Constructs the discrete torus precision matrix `A_T = δ² (-Δ_δ + m²)`, its Dirichlet restriction
`A_Ω` on any subset `Ω : Finset (Fin N × Fin N)`, and the lattice Dirichlet GFF measure `μ_{δ,Ω}^D`
with covariance `C_Ω = A_Ω⁻¹`, proving:

1. **Exact spectral inversion and matrix conditioning (`latTorusPrecision_mul_cov`,
   `latDirCov_le_latTorusCov_psd`):** proves `A_T * C_T = 1`, `0 < C_Ω`, and the exact PSD
   conditioning inequality `0 ≤ C_Ω ≤ C_T|_Ω` via the variational quadratic form identity.
2. **Dirichlet GFF law and Gaussian conditioning (`latDirGFFMeasure`, `latDir_linear_law_eq`,
   `latDir_add_law_eq_latTorus`):** shows adding an independent Gaussian with covariance
   `C_T|_Ω - C_Ω` reproduces the exact marginal of `latTorusGFFMeasure` on `Ω`, and bounds linear
   functional variances by `m⁻² ‖f‖²_{L²_δ}`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology
open SymmetryPhysics.YangMills2D.WhiteNoise

noncomputable section

/-! ### 1. Periodic Lattice Precision Matrix `A_T` and Spectral Inversion `A_T * C_T = 1` -/

/-- Periodic `+1 (mod N)` step on `Fin N`. -/
def finInc {N : ℕ} (hN : 1 ≤ N) (i : Fin N) : Fin N := ⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩

/-- Periodic `-1 (mod N)` step on `Fin N`. -/
def finDec {N : ℕ} (hN : 1 ≤ N) (i : Fin N) : Fin N := ⟨(i.1 + N - 1) % N, Nat.mod_lt _ hN⟩

theorem finDec_finInc {N : ℕ} (hN : 1 ≤ N) (i : Fin N) : finDec hN (finInc hN i) = i := by
  ext; simp only [finInc, finDec]
  by_cases h : i.1 + 1 < N
  · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + N - 1 = i.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hi : i.1 + 1 = N := by omega
    rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

theorem finInc_finDec {N : ℕ} (hN : 1 ≤ N) (i : Fin N) : finInc hN (finDec hN i) = i := by
  ext; simp only [finInc, finDec]
  by_cases h : i.1 = 0
  · have hlt : N - 1 < N := by omega
    rw [h, zero_add, Nat.mod_eq_of_lt hlt, show N - 1 + 1 = N by omega, Nat.mod_self]
  · have hlt : i.1 - 1 < N := by omega
    rw [show i.1 + N - 1 = (i.1 - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.isLt]

theorem finInc_eq_iff {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) : finInc hN i = j ↔ i = finDec hN j :=
  ⟨fun h => by rw [← h, finDec_finInc], fun h => by rw [h, finInc_finDec]⟩

theorem finInc_ne_self {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : finInc (by omega) i ≠ i := by
  intro h; have hv := congrArg Fin.val h; simp only [finInc] at hv
  by_cases h1 : i.1 + 1 < N
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have : i.1 + 1 = N := by omega
    rw [this, Nat.mod_self] at hv; omega

/-- Torus nearest-neighbor adjacency multiplicity (counting wrap-around bonds for `N = 2`). -/
def latTorusAdj (N : ℕ) (hN : 1 ≤ N) (x y : Fin N × Fin N) : ℝ :=
  (if y = (finInc hN x.1, x.2) then 1 else 0) +
  (if y = (finDec hN x.1, x.2) then 1 else 0) +
  (if y = (x.1, finInc hN x.2) then 1 else 0) +
  (if y = (x.1, finDec hN x.2) then 1 else 0)

theorem latTorusAdj_nonneg (N : ℕ) (hN : 1 ≤ N) (x y : Fin N × Fin N) : 0 ≤ latTorusAdj N hN x y := by
  unfold latTorusAdj; positivity

theorem latTorusAdj_symm (N : ℕ) (hN : 1 ≤ N) (x y : Fin N × Fin N) :
    latTorusAdj N hN x y = latTorusAdj N hN y x := by
  unfold latTorusAdj
  have h1 : (y = (finInc hN x.1, x.2)) ↔ (x = (finDec hN y.1, y.2)) := by
    constructor <;> rintro rfl <;> exact Prod.ext (by simp [finDec_finInc, finInc_finDec]) rfl
  have h2 : (y = (finDec hN x.1, x.2)) ↔ (x = (finInc hN y.1, y.2)) := by
    constructor <;> rintro rfl <;> exact Prod.ext (by simp [finDec_finInc, finInc_finDec]) rfl
  have h3 : (y = (x.1, finInc hN x.2)) ↔ (x = (y.1, finDec hN y.2)) := by
    constructor <;> rintro rfl <;> exact Prod.ext rfl (by simp [finDec_finInc, finInc_finDec])
  have h4 : (y = (x.1, finDec hN x.2)) ↔ (x = (y.1, finInc hN y.2)) := by
    constructor <;> rintro rfl <;> exact Prod.ext rfl (by simp [finDec_finInc, finInc_finDec])
  simp only [h1, h2, h3, h4]; ring

theorem latTorusAdj_self_eq_zero {N : ℕ} (hN : 2 ≤ N) (x : Fin N × Fin N) :
    latTorusAdj N (by omega) x x = 0 := by
  have hN1 : 1 ≤ N := by omega
  have h1 : finInc hN1 x.1 ≠ x.1 := finInc_ne_self hN x.1
  have h2 : finInc hN1 x.2 ≠ x.2 := finInc_ne_self hN x.2
  have h1' : finDec hN1 x.1 ≠ x.1 := fun h => h1 (by simpa [finInc_finDec] using congrArg (finInc hN1) h.symm)
  have h2' : finDec hN1 x.2 ≠ x.2 := fun h => h2 (by simpa [finInc_finDec] using congrArg (finInc hN1) h.symm)
  unfold latTorusAdj
  simp [Prod.ext_iff, h1.symm, h2.symm, h1'.symm, h2'.symm]

/-- Discrete torus massive-Laplacian precision matrix `A_T = δ² (-Δ_δ + m²)`. -/
def latTorusPrecision (L m : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  Matrix.of fun x y => (if x = y then 4 + (latSpacing L N) ^ 2 * m ^ 2 else 0) - latTorusAdj N hN x y

/-- Full discrete torus covariance matrix `C_T(x, y) = latCov L m N N x y`. -/
def latTorusCovMat (L m : ℝ) (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  Matrix.of fun x y => latCov L m N N x y

theorem latTorusPrecision_isSymm (L m : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (latTorusPrecision L m N hN).IsSymm := by
  ext x y; simp only [Matrix.transpose_apply, latTorusPrecision, Matrix.of_apply, eq_comm, latTorusAdj_symm]

theorem latTorusPrecision_mulVec (L m : ℝ) (N : ℕ) (hN : 1 ≤ N) (u : Fin N × Fin N → ℝ)
    (x : Fin N × Fin N) :
    (latTorusPrecision L m N hN *ᵥ u) x =
      (4 + (latSpacing L N) ^ 2 * m ^ 2) * u x - u (finInc hN x.1, x.2) -
        u (finDec hN x.1, x.2) - u (x.1, finInc hN x.2) - u (x.1, finDec hN x.2) := by
  simp only [Matrix.mulVec, dotProduct, latTorusPrecision, Matrix.of_apply, latTorusAdj,
    sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_ite_eq Finset.univ x, if_pos (Finset.mem_univ x),
    Finset.sum_ite_eq' Finset.univ (finInc hN x.1, x.2), if_pos (Finset.mem_univ _),
    Finset.sum_ite_eq' Finset.univ (finDec hN x.1, x.2), if_pos (Finset.mem_univ _),
    Finset.sum_ite_eq' Finset.univ (x.1, finInc hN x.2), if_pos (Finset.mem_univ _),
    Finset.sum_ite_eq' Finset.univ (x.1, finDec hN x.2), if_pos (Finset.mem_univ _)]
  ring

theorem latTorusPrecision_quadForm (L m : ℝ) (N : ℕ) (hN : 1 ≤ N) (u : Fin N × Fin N → ℝ) :
    u ⬝ᵥ (latTorusPrecision L m N hN *ᵥ u) =
      (latSpacing L N) ^ 2 * m ^ 2 * ∑ x : Fin N × Fin N, (u x) ^ 2 +
        ∑ x : Fin N × Fin N, ((u (finInc hN x.1, x.2) - u x) ^ 2 + (u (x.1, finInc hN x.2) - u x) ^ 2) := by
  let e1 : (Fin N × Fin N) ≃ (Fin N × Fin N) :=
    ⟨fun x => (finInc hN x.1, x.2), fun x => (finDec hN x.1, x.2),
      fun x => Prod.ext (finDec_finInc hN x.1) rfl, fun x => Prod.ext (finInc_finDec hN x.1) rfl⟩
  let e2 : (Fin N × Fin N) ≃ (Fin N × Fin N) :=
    ⟨fun x => (x.1, finInc hN x.2), fun x => (x.1, finDec hN x.2),
      fun x => Prod.ext rfl (finDec_finInc hN x.2), fun x => Prod.ext rfl (finInc_finDec hN x.2)⟩
  have hs1 : ∑ x : Fin N × Fin N, (u (finInc hN x.1, x.2)) ^ 2 = ∑ x : Fin N × Fin N, (u x) ^ 2 :=
    Fintype.sum_equiv e1 _ _ fun _ => rfl
  have hs2 : ∑ x : Fin N × Fin N, (u (x.1, finInc hN x.2)) ^ 2 = ∑ x : Fin N × Fin N, (u x) ^ 2 :=
    Fintype.sum_equiv e2 _ _ fun _ => rfl
  have hc1 : ∑ x : Fin N × Fin N, u x * u (finDec hN x.1, x.2) =
      ∑ x : Fin N × Fin N, u (finInc hN x.1, x.2) * u x :=
    (Fintype.sum_equiv e1 (fun x => u (finInc hN x.1, x.2) * u x) (fun x => u x * u (finDec hN x.1, x.2))
      fun x => by simp [e1, finDec_finInc]).symm
  have hc2 : ∑ x : Fin N × Fin N, u x * u (x.1, finDec hN x.2) =
      ∑ x : Fin N × Fin N, u (x.1, finInc hN x.2) * u x :=
    (Fintype.sum_equiv e2 (fun x => u (x.1, finInc hN x.2) * u x) (fun x => u x * u (x.1, finDec hN x.2))
      fun x => by simp [e2, finDec_finInc]).symm
  simp only [dotProduct, latTorusPrecision_mulVec, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ x : Fin N × Fin N, u x * ((4 + (latSpacing L N) ^ 2 * m ^ 2) * u x) =
      (4 + (latSpacing L N) ^ 2 * m ^ 2) * ∑ x : Fin N × Fin N, (u x) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hrhs : ∑ x : Fin N × Fin N, ((u (finInc hN x.1, x.2) - u x) ^ 2 + (u (x.1, finInc hN x.2) - u x) ^ 2) =
      4 * (∑ x : Fin N × Fin N, (u x) ^ 2) - 2 * ∑ x : Fin N × Fin N, u x * u (finInc hN x.1, x.2) -
        2 * ∑ x : Fin N × Fin N, u x * u (x.1, finInc hN x.2) := by
    have hre : ∀ x : Fin N × Fin N, (u (finInc hN x.1, x.2) - u x) ^ 2 + (u (x.1, finInc hN x.2) - u x) ^ 2 =
        ((u (finInc hN x.1, x.2)) ^ 2 + (u (x.1, finInc hN x.2)) ^ 2 + 2 * (u x) ^ 2) -
          2 * (u x * u (finInc hN x.1, x.2)) - 2 * (u x * u (x.1, finInc hN x.2)) := fun _ => by ring
    simp_rw [hre, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2]; ring
  rw [h1, hc1, hc2, hrhs]
  have hcomm1 : ∑ x : Fin N × Fin N, u (finInc hN x.1, x.2) * u x = ∑ x : Fin N × Fin N, u x * u (finInc hN x.1, x.2) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hcomm2 : ∑ x : Fin N × Fin N, u (x.1, finInc hN x.2) * u x = ∑ x : Fin N × Fin N, u x * u (x.1, finInc hN x.2) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcomm1, hcomm2]; ring

theorem latTorusPrecision_posDef {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N) :
    (latTorusPrecision L m N hN).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (latTorusPrecision_isSymm L m N hN) fun u hu => ?_
  rw [star_trivial, latTorusPrecision_quadForm]
  have hsum_pos : 0 < ∑ x : Fin N × Fin N, (u x) ^ 2 := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, u x₀ ≠ 0 := Function.ne_iff.mp hu
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x₀, Finset.mem_univ _, sq_pos_of_ne_zero hx₀⟩
  have hgrad_nn : 0 ≤ ∑ x : Fin N × Fin N, ((u (finInc hN x.1, x.2) - u x) ^ 2 + (u (x.1, finInc hN x.2) - u x) ^ 2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hdm : 0 < (latSpacing L N) ^ 2 * m ^ 2 := mul_pos (sq_pos_of_pos (latSpacing_pos hL hN)) (sq_pos_of_pos hm)
  linarith [mul_pos hdm hsum_pos]

/-- Exact spectral inversion `A_T * C_T = 1` on `T²_{L,δ}`. -/
theorem latTorusPrecision_mul_cov {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N) :
    latTorusPrecision L m N hN * latTorusCovMat L m N = 1 := by
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNne
  have hexp_shift : ∀ (k : ℤ × ℤ) (x : Fin N × Fin N),
      latExp N k (finInc hN x.1, x.2) + latExp N k (finDec hN x.1, x.2) =
        (2 * Real.cos (2 * Real.pi * (k.1 : ℝ) / (N : ℝ)) : ℂ) * latExp N k x ∧
      latExp N k (x.1, finInc hN x.2) + latExp N k (x.1, finDec hN x.2) =
        (2 * Real.cos (2 * Real.pi * (k.2 : ℝ) / (N : ℝ)) : ℂ) * latExp N k x := fun k x => by
    have h1d : ∀ (a : ℤ) (j : Fin N),
        Complex.exp (((2 * Real.pi * ((a : ℝ) * ((finInc hN j).1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * (a : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((2 * Real.pi * ((a : ℝ) * (j.1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) ∧
        Complex.exp (((2 * Real.pi * ((a : ℝ) * ((finDec hN j).1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(((2 * Real.pi * (a : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((2 * Real.pi * ((a : ℝ) * (j.1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := fun a j => by
      constructor
      · rw [← Complex.exp_add]; simp only [finInc]
        let q : ℕ := (j.1 + 1) / N
        have hdR : (((j.1 + 1) % N : ℕ) : ℝ) = (j.1 : ℝ) + 1 - (N : ℝ) * (q : ℝ) := by
          have hcast : (((j.1 + 1) % N : ℕ) : ℝ) + (N : ℝ) * (q : ℝ) = (j.1 : ℝ) + 1 := by
            exact_mod_cast Nat.mod_add_div (j.1 + 1) N
          linarith
        have hR : 2 * Real.pi * ((a : ℝ) * (((j.1 + 1) % N : ℕ) : ℝ)) / (N : ℝ) =
            (2 * Real.pi * (a : ℝ) / (N : ℝ) + 2 * Real.pi * ((a : ℝ) * (j.1 : ℝ)) / (N : ℝ)) +
              ((-(a * (q : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [hdR]; push_cast; field_simp [hNne]; ring
        rw [hR, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_add, add_mul]
        have h2pi : ((((-(a * (q : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
            ((-(a * (q : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      · rw [← Complex.exp_add]; simp only [finDec]
        let q : ℕ := (j.1 + N - 1) / N
        have hnat : (j.1 + N - 1) % N + N * q + 1 = j.1 + N := by
          dsimp only [q]; have := Nat.mod_add_div (j.1 + N - 1) N; omega
        have hdR : (((j.1 + N - 1) % N : ℕ) : ℝ) = (j.1 : ℝ) - 1 + (N : ℝ) * (1 - (q : ℝ)) := by
          have hcast : (((j.1 + N - 1) % N : ℕ) : ℝ) + (N : ℝ) * (q : ℝ) + 1 = (j.1 : ℝ) + (N : ℝ) := by exact_mod_cast hnat
          linarith
        have hR : 2 * Real.pi * ((a : ℝ) * (((j.1 + N - 1) % N : ℕ) : ℝ)) / (N : ℝ) =
            (-(2 * Real.pi * (a : ℝ) / (N : ℝ)) + 2 * Real.pi * ((a : ℝ) * (j.1 : ℝ)) / (N : ℝ)) +
              ((a * (1 - (q : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) := by rw [hdR]; push_cast; field_simp [hNne]; ring
        rw [hR, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_add, add_mul, Complex.ofReal_neg, neg_mul]
        have h2pi : ((((a * (1 - (q : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
            ((a * (1 - (q : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hsplit : ∀ (p q : Fin N), latExp N k (p, q) =
        Complex.exp (((2 * Real.pi * ((k.1 : ℝ) * (p.1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * Real.pi * ((k.2 : ℝ) * (q.1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := fun p q => by
      unfold latExp latPhase; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hcos : ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
        (2 * Real.cos θ : ℂ) := fun θ => by
      rw [Complex.ofReal_cos, Complex.cos]; field_simp
    constructor
    · rw [hsplit, hsplit, hsplit x.1 x.2, (h1d k.1 x.1).1, (h1d k.1 x.1).2, ← add_mul, ← mul_assoc, ← add_mul, hcos, mul_assoc]
    · rw [hsplit, hsplit, hsplit x.1 x.2, (h1d k.2 x.2).1, (h1d k.2 x.2).2]
      rw [show ∀ a b c d : ℂ, a * (b * c) + a * (d * c) = (b + d) * (a * c) from fun _ _ _ _ => by ring, hcos]
  have heig_exp : ∀ (k : ℤ × ℤ) (x : Fin N × Fin N),
      ∑ y : Fin N × Fin N, (latTorusPrecision L m N hN x y : ℂ) * latExp N k y =
        ((((N : ℝ) ^ 2)⁻¹ * latTorusEig L m N k : ℝ) : ℂ) * latExp N k x := fun k x => by
    have hmv : ∑ y : Fin N × Fin N, (latTorusPrecision L m N hN x y : ℂ) * latExp N k y =
        ((4 + (latSpacing L N) ^ 2 * m ^ 2 : ℝ) : ℂ) * latExp N k x -
          (latExp N k (finInc hN x.1, x.2) + latExp N k (finDec hN x.1, x.2)) -
          (latExp N k (x.1, finInc hN x.2) + latExp N k (x.1, finDec hN x.2)) := by
      simp only [latTorusPrecision, Matrix.of_apply, latTorusAdj, Complex.ofReal_sub, Complex.ofReal_add,
        sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hite : ∀ (P : Fin N × Fin N → Prop) [DecidablePred P] (c : ℂ),
          ∑ y : Fin N × Fin N, ((if P y then (c : ℂ) else 0) * latExp N k y) =
            ∑ y : Fin N × Fin N, if P y then c * latExp N k y else 0 := fun _ _ _ =>
        Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one, hite, one_mul]
      rw [Finset.sum_ite_eq Finset.univ x, if_pos (Finset.mem_univ x),
        Finset.sum_ite_eq' Finset.univ (finInc hN x.1, x.2), if_pos (Finset.mem_univ _),
        Finset.sum_ite_eq' Finset.univ (finDec hN x.1, x.2), if_pos (Finset.mem_univ _),
        Finset.sum_ite_eq' Finset.univ (x.1, finInc hN x.2), if_pos (Finset.mem_univ _),
        Finset.sum_ite_eq' Finset.univ (x.1, finDec hN x.2), if_pos (Finset.mem_univ _)]
      push_cast; ring
    rw [hmv, (hexp_shift k x).1, (hexp_shift k x).2, ← sub_mul, ← sub_mul]
    congr 1
    have hR : 4 + (latSpacing L N) ^ 2 * m ^ 2 - 2 * Real.cos (2 * Real.pi * (k.1 : ℝ) / (N : ℝ)) -
        2 * Real.cos (2 * Real.pi * (k.2 : ℝ) / (N : ℝ)) = ((N : ℝ) ^ 2)⁻¹ * latTorusEig L m N k := by
      rw [latTorusEig_eq hL.ne', latSpacing]
      have hc1 : 2 - 2 * Real.cos (2 * Real.pi * (k.1 : ℝ) / (N : ℝ)) =
          4 * Real.sin (Real.pi * (k.1 : ℝ) / (N : ℝ)) ^ 2 := by
        rw [show 2 * Real.pi * (k.1 : ℝ) / (N : ℝ) = 2 * (Real.pi * (k.1 : ℝ) / (N : ℝ)) by ring,
          Real.cos_two_mul', Real.cos_sq']; ring
      have hc2 : 2 - 2 * Real.cos (2 * Real.pi * (k.2 : ℝ) / (N : ℝ)) =
          4 * Real.sin (Real.pi * (k.2 : ℝ) / (N : ℝ)) ^ 2 := by
        rw [show 2 * Real.pi * (k.2 : ℝ) / (N : ℝ) = 2 * (Real.pi * (k.2 : ℝ) / (N : ℝ)) by ring,
          Real.cos_two_mul', Real.cos_sq']; ring
      field_simp [hNne]; linear_combination (N : ℝ) ^ 2 * (hc1 + hc2)
    exact_mod_cast hR
  ext x z
  apply Complex.ofReal_injective
  simp only [Matrix.mul_apply, Matrix.one_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    latTorusCovMat, Matrix.of_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  simp_rw [latCov_ofReal_eq_sum_latExp hL m hN N, latCutoffModes_eq_full, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ k ∈ latFreq2D N,
      ∑ y : Fin N × Fin N, (latTorusPrecision L m N hN x y : ℂ) *
          (((latTorusEig L m N k)⁻¹ : ℂ) * (latExp N k y * starRingEnd ℂ (latExp N k z))) =
        ((N : ℂ) ^ 2)⁻¹ * (latExp N k x * starRingEnd ℂ (latExp N k z)) := fun k _ => by
    have hpull : ∑ y : Fin N × Fin N, (latTorusPrecision L m N hN x y : ℂ) *
          (((latTorusEig L m N k)⁻¹ : ℂ) * (latExp N k y * starRingEnd ℂ (latExp N k z))) =
        ((latTorusEig L m N k)⁻¹ : ℂ) * (∑ y : Fin N × Fin N, (latTorusPrecision L m N hN x y : ℂ) * latExp N k y) *
          starRingEnd ℂ (latExp N k z) := by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull, heig_exp k x]
    have hene : (latTorusEig L m N k : ℂ) ≠ 0 := by exact_mod_cast (latTorusEig_pos hL hm N k).ne'
    push_cast; field_simp [hene, hNC]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_latFreq2D_latExp_mul_conj hN]
  by_cases hxz : x = z
  · rw [if_pos hxz, if_pos hxz, inv_mul_cancel₀ (pow_ne_zero 2 hNC)]
  · rw [if_neg hxz, if_neg hxz, mul_zero]

/-! ### 2. Dirichlet Precision/Covariance Matrices and `0 ≤ C_{δ,Ω} ≤ C_{δ,T²_L}|_Ω` -/

/-- Discrete Dirichlet precision matrix `A_Ω` (principal submatrix of `A_T` on `Ω`). -/
def latDirPrecision (L m : ℝ) (N : ℕ) (hN : 1 ≤ N) (Ω : Finset (Fin N × Fin N)) :
    Matrix (↥Ω) (↥Ω) ℝ :=
  (latTorusPrecision L m N hN).submatrix Subtype.val Subtype.val

/-- Zero-extension of a vector `u : ↥Ω → ℝ` to the full discrete torus `Fin N × Fin N`. -/
def zeroExt (Ω : Finset (Fin N × Fin N)) (u : ↥Ω → ℝ) (x : Fin N × Fin N) : ℝ :=
  if hx : x ∈ Ω then u ⟨x, hx⟩ else 0

theorem latDirPrecision_quadForm_eq (L m : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (Ω : Finset (Fin N × Fin N)) (u : ↥Ω → ℝ) :
    u ⬝ᵥ (latDirPrecision L m N hN Ω *ᵥ u) =
      zeroExt Ω u ⬝ᵥ (latTorusPrecision L m N hN *ᵥ zeroExt Ω u) := by
  simp only [dotProduct, Matrix.mulVec, latDirPrecision, Matrix.submatrix_apply]
  have h1 : ∑ x : Fin N × Fin N, zeroExt Ω u x * ∑ y : Fin N × Fin N, latTorusPrecision L m N hN x y * zeroExt Ω u y =
      ∑ x ∈ Ω, zeroExt Ω u x * ∑ y : Fin N × Fin N, latTorusPrecision L m N hN x y * zeroExt Ω u y :=
    (Finset.sum_subset (Finset.subset_univ Ω) fun x _ hx => by simp [zeroExt, hx]).symm
  rw [h1, ← Finset.sum_coe_sort Ω]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zeroExt, i.2, ↓reduceDIte]; congr 1
  rw [(Finset.sum_subset (Finset.subset_univ Ω) fun y _ hy => by simp [hy]).symm, ← Finset.sum_coe_sort Ω]
  exact Finset.sum_congr rfl fun j _ => by simp [j.2]

theorem latDirPrecision_posDef {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N)
    (Ω : Finset (Fin N × Fin N)) : (latDirPrecision L m N hN Ω).PosDef := by
  have hsymm : (latDirPrecision L m N hN Ω).IsSymm := by
    ext i j; exact congrFun (congrFun (latTorusPrecision_isSymm L m N hN) i.1) j.1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun u hu => ?_
  rw [star_trivial, latDirPrecision_quadForm_eq]
  have hne : zeroExt Ω u ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    exact fun h => hi (by simpa [zeroExt, i.2] using congrFun h i.1)
  simpa [star_trivial] using (latTorusPrecision_posDef hL hm hN).dotProduct_mulVec_pos hne

/-- Discrete Dirichlet covariance matrix `C_{δ,Ω} = A_Ω⁻¹` on `↥Ω`. -/
def latDirCovMat (L m : ℝ) (N : ℕ) (hN : 1 ≤ N) (Ω : Finset (Fin N × Fin N)) :
    Matrix (↥Ω) (↥Ω) ℝ :=
  (latDirPrecision L m N hN Ω)⁻¹

theorem latDirPrecision_mul_cov {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N)
    (Ω : Finset (Fin N × Fin N)) :
    latDirPrecision L m N hN Ω * latDirCovMat L m N hN Ω = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (latDirPrecision_posDef hL hm hN Ω).det_pos.ne')

theorem latDirCov_mul_precision {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N)
    (Ω : Finset (Fin N × Fin N)) :
    latDirCovMat L m N hN Ω * latDirPrecision L m N hN Ω = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (latDirPrecision_posDef hL hm hN Ω).det_pos.ne')

theorem latDirCov_posDef {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N)
    (Ω : Finset (Fin N × Fin N)) : (latDirCovMat L m N hN Ω).PosDef :=
  (latDirPrecision_posDef hL hm hN Ω).inv

theorem latDirCov_posSemidef {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N)
    (Ω : Finset (Fin N × Fin N)) : (latDirCovMat L m N hN Ω).PosSemidef :=
  (latDirCov_posDef hL hm hN Ω).posSemidef

/-- **Lattice Gaussian Conditioning Matrix Inequality (`0 ≤ C_{δ,Ω} ≤ C_{δ,T²_L}|_Ω`):**
for every subset `Ω : Finset (Fin N × Fin N)`, `C_T|_Ω - C_Ω` is positive semidefinite. -/
theorem latDirCov_le_latTorusCov_psd {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N)
    (Ω : Finset (Fin N × Fin N)) :
    ((latTorusCovMat L m N).submatrix Subtype.val Subtype.val - latDirCovMat L m N hN Ω).PosSemidef := by
  have hCT_symm : (latTorusCovMat L m N).IsSymm := by
    ext x y; simp only [Matrix.transpose_apply, latTorusCovMat, Matrix.of_apply, latCov]
    exact Finset.sum_congr rfl fun k _ => by rw [← Real.cos_neg]; congr 2; ring
  have hsymm : ((latTorusCovMat L m N).submatrix Subtype.val Subtype.val - latDirCovMat L m N hN Ω).IsHermitian := by
    ext i j
    have h1 := congrFun (congrFun hCT_symm i.1) j.1
    have h2 := congrFun (congrFun (latDirCov_posDef hL hm hN Ω).isHermitian i) j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.submatrix_apply, star_trivial] at h1 h2 ⊢
    exact congrArg₂ (· - ·) h1 h2
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v => ?_
  let w : ↥Ω → ℝ := latDirCovMat L m N hN Ω *ᵥ v
  let u : Fin N × Fin N → ℝ := zeroExt Ω w
  let vt : Fin N × Fin N → ℝ := zeroExt Ω v
  let z : Fin N × Fin N → ℝ := u - latTorusCovMat L m N *ᵥ vt
  have hz : 0 ≤ z ⬝ᵥ (latTorusPrecision L m N hN *ᵥ z) := by
    simpa [star_trivial] using (latTorusPrecision_posDef hL hm hN).posSemidef.dotProduct_mulVec_nonneg z
  have hAC : latTorusPrecision L m N hN *ᵥ (latTorusCovMat L m N *ᵥ vt) = vt := by
    rw [Matrix.mulVec_mulVec, latTorusPrecision_mul_cov hL hm hN, Matrix.one_mulVec]
  have huAu : u ⬝ᵥ (latTorusPrecision L m N hN *ᵥ u) = v ⬝ᵥ w := by
    rw [← latDirPrecision_quadForm_eq, show latDirPrecision L m N hN Ω *ᵥ w = v by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, latDirPrecision_mul_cov hL hm hN, Matrix.one_mulVec],
      dotProduct_comm]
  have huv : u ⬝ᵥ vt = v ⬝ᵥ w := by
    simp only [dotProduct, u, vt]
    rw [(Finset.sum_subset (Finset.subset_univ Ω) fun x _ hx => by simp [zeroExt, hx]).symm,
      ← Finset.sum_coe_sort Ω]
    exact Finset.sum_congr rfl fun i _ => by simp [zeroExt, i.2, mul_comm]
  have hvCv : vt ⬝ᵥ (latTorusCovMat L m N *ᵥ vt) =
      v ⬝ᵥ ((latTorusCovMat L m N).submatrix Subtype.val Subtype.val *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, vt, Matrix.submatrix_apply]
    rw [(Finset.sum_subset (Finset.subset_univ Ω) fun x _ hx => by simp [zeroExt, hx]).symm,
      ← Finset.sum_coe_sort Ω]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [zeroExt, i.2, ↓reduceDIte]; congr 1
    rw [(Finset.sum_subset (Finset.subset_univ Ω) fun y _ hy => by simp [hy]).symm, ← Finset.sum_coe_sort Ω]
    exact Finset.sum_congr rfl fun j _ => by simp [j.2]
  have hCAu : (latTorusCovMat L m N *ᵥ vt) ⬝ᵥ (latTorusPrecision L m N hN *ᵥ u) = v ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, latTorusPrecision_isSymm L m N hN, hAC,
      dotProduct_comm, huv]
  have hexp : z ⬝ᵥ (latTorusPrecision L m N hN *ᵥ z) =
      v ⬝ᵥ (((latTorusCovMat L m N).submatrix Subtype.val Subtype.val - latDirCovMat L m N hN Ω) *ᵥ v) := by
    dsimp only [z]
    rw [Matrix.mulVec_sub, hAC, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      huAu, huv, hCAu, dotProduct_comm (latTorusCovMat L m N *ᵥ vt) vt, hvCv, Matrix.sub_mulVec, dotProduct_sub]
    dsimp only [w]; ring
  rw [star_trivial]; linarith

theorem latDirCov_diag_le {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N)
    (Ω : Finset (Fin N × Fin N)) (i : ↥Ω) :
    latDirCovMat L m N hN Ω i i ≤ latFullVar L m N := by
  have h : 0 ≤ Pi.single i (1 : ℝ) ⬝ᵥ
      (((latTorusCovMat L m N).submatrix Subtype.val Subtype.val - latDirCovMat L m N hN Ω) *ᵥ Pi.single i 1) := by
    simpa [star_trivial] using (latDirCov_le_latTorusCov_psd hL hm hN Ω).dotProduct_mulVec_nonneg (Pi.single i 1)
  have hdiag : Pi.single i (1 : ℝ) ⬝ᵥ
      (((latTorusCovMat L m N).submatrix Subtype.val Subtype.val - latDirCovMat L m N hN Ω) *ᵥ Pi.single i 1) =
      latFullVar L m N - latDirCovMat L m N hN Ω i i := by
    simp [Matrix.mulVec_single, latTorusCovMat, latCov_self, latFullVar]
  linarith

/-- Variance domination `vᵀ C_Ω v ≤ (δ² m²)⁻¹ ∑ v_i²` for every `v : ↥Ω → ℝ`. -/
theorem latDirCov_quadForm_le_l2 {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N)
    (Ω : Finset (Fin N × Fin N)) (v : ↥Ω → ℝ) :
    v ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ v) ≤ ((latSpacing L N) ^ 2 * m ^ 2)⁻¹ * ∑ i : ↥Ω, (v i) ^ 2 := by
  let w : ↥Ω → ℝ := latDirCovMat L m N hN Ω *ᵥ v
  have hdm : 0 < (latSpacing L N) ^ 2 * m ^ 2 := mul_pos (sq_pos_of_pos (latSpacing_pos hL hN)) (sq_pos_of_pos hm)
  have hvw_eq : v ⬝ᵥ w = w ⬝ᵥ (latDirPrecision L m N hN Ω *ᵥ w) := by
    rw [show latDirPrecision L m N hN Ω *ᵥ w = v by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, latDirPrecision_mul_cov hL hm hN, Matrix.one_mulVec], dotProduct_comm]
  have hlb : (latSpacing L N) ^ 2 * m ^ 2 * ∑ i : ↥Ω, (w i) ^ 2 ≤ v ⬝ᵥ w := by
    rw [hvw_eq, latDirPrecision_quadForm_eq, latTorusPrecision_quadForm]
    have hsum_eq : ∑ x : Fin N × Fin N, (zeroExt Ω w x) ^ 2 = ∑ i : ↥Ω, (w i) ^ 2 := by
      rw [(Finset.sum_subset (Finset.subset_univ Ω) fun x _ hx => by simp [zeroExt, hx]).symm, ← Finset.sum_coe_sort Ω]
      exact Finset.sum_congr rfl fun i _ => by simp [zeroExt, i.2]
    rw [hsum_eq]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun x _ => add_nonneg
      (sq_nonneg (zeroExt Ω w (finInc hN x.1, x.2) - zeroExt Ω w x))
      (sq_nonneg (zeroExt Ω w (x.1, finInc hN x.2) - zeroExt Ω w x))]
  have hcs : (v ⬝ᵥ w) ^ 2 ≤ (∑ i : ↥Ω, (v i) ^ 2) * ∑ i : ↥Ω, (w i) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  have hvw_nn : 0 ≤ v ⬝ᵥ w := by
    simpa [star_trivial] using (latDirCov_posSemidef hL hm hN Ω).dotProduct_mulVec_nonneg v
  by_cases h0 : v ⬝ᵥ w = 0
  · rw [show v ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ v) = 0 from h0]; positivity
  · have hpos : 0 < v ⬝ᵥ w := lt_of_le_of_ne hvw_nn (Ne.symm h0)
    have h1 : (latSpacing L N) ^ 2 * m ^ 2 * (v ⬝ᵥ w) ^ 2 ≤ (∑ i : ↥Ω, (v i) ^ 2) * (v ⬝ᵥ w) := by
      nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (v i)]
    have h2 : (latSpacing L N) ^ 2 * m ^ 2 * (v ⬝ᵥ w) ≤ ∑ i : ↥Ω, (v i) ^ 2 := by nlinarith
    exact (le_inv_mul_iff₀ hdm).mpr h2

/-! ### 3. Dirichlet GFF Measure `μ_{δ,Ω}^D`, Conditioning Law, and Lebesgue Density -/

/-- Matrix square root `R_Ω` satisfying `R_Ω * R_Ωᵀ = C_{δ,Ω}`. -/
def latDirSqrt (L : ℝ) (hL : 0 < L) (m : ℝ) (hm : 0 < m) (N : ℕ) (hN : 1 ≤ N)
    (Ω : Finset (Fin N × Fin N)) : Matrix (↥Ω) (↥Ω) ℝ :=
  Classical.choose (psd_exists_sqrt (latDirCov_posSemidef hL hm hN Ω))

theorem latDirSqrt_mul_transpose (L : ℝ) (hL : 0 < L) (m : ℝ) (hm : 0 < m) (N : ℕ) (hN : 1 ≤ N)
    (Ω : Finset (Fin N × Fin N)) :
    latDirSqrt L hL m hm N hN Ω * (latDirSqrt L hL m hm N hN Ω)ᵀ = latDirCovMat L m N hN Ω :=
  Classical.choose_spec (psd_exists_sqrt (latDirCov_posSemidef hL hm hN Ω))

/-- **Lattice Dirichlet GFF probability measure `μ_{δ,Ω}^D`** on `↥Ω → ℝ` with covariance `C_{δ,Ω}`. -/
def latDirGFFMeasure (L : ℝ) (hL : 0 < L) (m : ℝ) (hm : 0 < m) (N : ℕ) (hN : 1 ≤ N)
    (Ω : Finset (Fin N × Fin N)) : Measure (↥Ω → ℝ) :=
  (stdGaussianPi (↥Ω)).map (fun z => latDirSqrt L hL m hm N hN Ω *ᵥ z)

instance instIsProbabilityMeasure_latDirGFFMeasure (L : ℝ) (hL : 0 < L) (m : ℝ) (hm : 0 < m)
    (N : ℕ) (hN : 1 ≤ N) (Ω : Finset (Fin N × Fin N)) :
    IsProbabilityMeasure (latDirGFFMeasure L hL m hm N hN Ω) :=
  Measure.isProbabilityMeasure_map (by fun_prop : Continuous fun z : ↥Ω → ℝ => latDirSqrt L hL m hm N hN Ω *ᵥ z).measurable.aemeasurable

/-- Linear functional law under `latDirGFFMeasure`: `∑ a_i φ_i ~ N(0, aᵀ C_Ω a)`. -/
theorem latDir_linear_law_eq {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N)
    (Ω : Finset (Fin N × Fin N)) (a : ↥Ω → ℝ) :
    (latDirGFFMeasure L hL m hm N hN Ω).map (fun φ : ↥Ω → ℝ => ∑ i : ↥Ω, a i * φ i) =
      gaussianReal 0 (a ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ a)).toNNReal := by
  have hm1 : Measurable (fun z : ↥Ω → ℝ => latDirSqrt L hL m hm N hN Ω *ᵥ z) := by fun_prop
  have hm2 : Measurable (fun φ : ↥Ω → ℝ => ∑ i : ↥Ω, a i * φ i) := by fun_prop
  rw [latDirGFFMeasure, Measure.map_map hm2 hm1]
  have hlin : (fun z : ↥Ω → ℝ => ∑ i : ↥Ω, a i * (latDirSqrt L hL m hm N hN Ω *ᵥ z) i) =
      fun z => ∑ j : ↥Ω, ((latDirSqrt L hL m hm N hN Ω)ᵀ *ᵥ a) j * z j := funext fun z => by
    simpa [dotProduct, Matrix.mulVec_transpose, mul_comm] using
      Matrix.dotProduct_mulVec a (latDirSqrt L hL m hm N hN Ω) z
  rw [show (fun φ : ↥Ω → ℝ => ∑ i : ↥Ω, a i * φ i) ∘ (fun z => latDirSqrt L hL m hm N hN Ω *ᵥ z) = _ from hlin,
    stdGaussianPi_linear_map_eq]
  congr 1; congr 1
  rw [← latDirSqrt_mul_transpose L hL m hm N hN Ω, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]; simp only [dotProduct, sq]

/-- **Lattice Gaussian Conditioning Law Identity:** adding `S *ᵥ η` (`S * Sᵀ = C_T|_Ω - C_Ω`) to
`φ_D ~ latDirGFFMeasure` reproduces the exact marginal of `latTorusGFFMeasure` on `Ω`. -/
theorem latDir_add_law_eq_latTorus {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N)
    (Ω : Finset (Fin N × Fin N)) {S : Matrix (↥Ω) (↥Ω) ℝ}
    (hS : S * Sᵀ = (latTorusCovMat L m N).submatrix Subtype.val Subtype.val - latDirCovMat L m N hN Ω) :
    ((latDirGFFMeasure L hL m hm N hN Ω).prod (stdGaussianPi (↥Ω))).map (fun p => p.1 + S *ᵥ p.2) =
      (latTorusGFFMeasure L hL m hm N).map (Finset.restrict Ω) := by
  let e : (↥Ω → ℝ) ≃ₜ EuclideanSpace ℝ (↥Ω) :=
    { toEquiv := (WithLp.equiv 2 (↥Ω → ℝ)).symm
      continuous_toFun := PiLp.continuous_toLp 2 _
      continuous_invFun := PiLp.continuous_ofLp 2 _ }
  have hf1 : Measurable (fun p : (↥Ω → ℝ) × (↥Ω → ℝ) => p.1 + S *ᵥ p.2) := by fun_prop
  have hf2 : Measurable (Finset.restrict Ω : ((Fin N × Fin N) → ℝ) → ↥Ω → ℝ) := Finset.measurable_restrict Ω
  have : IsProbabilityMeasure (((latDirGFFMeasure L hL m hm N hN Ω).prod (stdGaussianPi (↥Ω))).map (e ∘ fun p => p.1 + S *ᵥ p.2)) :=
    Measure.isProbabilityMeasure_map (e.continuous.measurable.comp hf1).aemeasurable
  have : IsProbabilityMeasure ((latTorusGFFMeasure L hL m hm N).map (e ∘ Finset.restrict Ω)) :=
    Measure.isProbabilityMeasure_map (e.continuous.measurable.comp hf2).aemeasurable
  suffices hE : ((latDirGFFMeasure L hL m hm N hN Ω).prod (stdGaussianPi (↥Ω))).map (e ∘ fun p => p.1 + S *ᵥ p.2) =
      (latTorusGFFMeasure L hL m hm N).map (e ∘ Finset.restrict Ω) by
    have h1 := congrArg (Measure.map e.symm) hE
    rw [Measure.map_map e.symm.continuous.measurable (e.continuous.measurable.comp hf1),
      Measure.map_map e.symm.continuous.measurable (e.continuous.measurable.comp hf2)] at h1
    simpa [Function.comp_def] using h1
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, charFun_apply,
    integral_map (e.continuous.measurable.comp hf1).aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable,
    integral_map (e.continuous.measurable.comp hf2).aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
  let tv : ↥Ω → ℝ := fun i => t.ofLp i
  have hinner : ∀ v : ↥Ω → ℝ, @inner ℝ _ _ (e v) t = ∑ i : ↥Ω, tv i * v i := fun v => by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp only [RCLike.inner_apply, conj_trivial]; rfl
  have hLHS : ∫ p, Complex.exp ((@inner ℝ _ _ (e (p.1 + S *ᵥ p.2)) t : ℝ) * Complex.I)
        ∂((latDirGFFMeasure L hL m hm N hN Ω).prod (stdGaussianPi (↥Ω))) =
      Complex.exp (-((tv ⬝ᵥ ((latTorusCovMat L m N).submatrix Subtype.val Subtype.val *ᵥ tv) : ℝ) : ℂ) / 2) := by
    have hsplit : (fun p : (↥Ω → ℝ) × (↥Ω → ℝ) => Complex.exp ((@inner ℝ _ _ (e (p.1 + S *ᵥ p.2)) t : ℝ) * Complex.I)) =
        fun p => Complex.exp (((∑ i, tv i * p.1 i : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((∑ i, tv i * (S *ᵥ p.2) i : ℝ) : ℂ) * Complex.I) := funext fun p => by
      rw [hinner, ← Complex.exp_add]; congr 1; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; push_cast; ring
    rw [hsplit, integral_prod_mul (f := fun φ : ↥Ω → ℝ => Complex.exp (((∑ i, tv i * φ i : ℝ) : ℂ) * Complex.I))
      (g := fun z : ↥Ω → ℝ => Complex.exp (((∑ i, tv i * (S *ᵥ z) i : ℝ) : ℂ) * Complex.I))]
    have h1 : ∫ φ, Complex.exp (((∑ i, tv i * φ i : ℝ) : ℂ) * Complex.I) ∂latDirGFFMeasure L hL m hm N hN Ω =
        Complex.exp (-((tv ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ tv) : ℝ) : ℂ) / 2) := by
      have hcf := congrArg (fun ν => charFun ν (1 : ℝ)) (latDir_linear_law_eq hL hm hN Ω tv)
      rw [charFun_apply_real, charFun_gaussianReal, integral_map (by fun_prop : Continuous _).measurable.aemeasurable
        (by fun_prop : Continuous _).aestronglyMeasurable] at hcf
      simp only [Complex.ofReal_one, one_mul, one_pow, Complex.ofReal_zero, mul_zero] at hcf
      rw [hcf, Real.coe_toNNReal _ (by simpa [star_trivial] using (latDirCov_posSemidef hL hm hN Ω).dotProduct_mulVec_nonneg tv)]; congr 1; ring
    have h2 : ∫ z, Complex.exp (((∑ i, tv i * (S *ᵥ z) i : ℝ) : ℂ) * Complex.I) ∂stdGaussianPi (↥Ω) =
        Complex.exp (-((tv ⬝ᵥ (((latTorusCovMat L m N).submatrix Subtype.val Subtype.val - latDirCovMat L m N hN Ω) *ᵥ tv) : ℝ) : ℂ) / 2) := by
      let b : ↥Ω → ℝ := Sᵀ *ᵥ tv
      have hlin : ∀ z, ∑ i, tv i * (S *ᵥ z) i = ∑ j, b j * z j := fun z => by
        simpa [dotProduct, Matrix.mulVec_transpose, b, mul_comm] using Matrix.dotProduct_mulVec tv S z
      simp_rw [hlin]
      have hcf := congrArg (fun ν => charFun ν (1 : ℝ)) (stdGaussianPi_linear_map_eq b)
      rw [charFun_apply_real, charFun_gaussianReal, integral_map (by fun_prop : Continuous _).measurable.aemeasurable
        (by fun_prop : Continuous _).aestronglyMeasurable] at hcf
      simp only [Complex.ofReal_one, one_mul, one_pow, Complex.ofReal_zero, mul_zero] at hcf
      have hnorm : ∑ j : ↥Ω, (b j) ^ 2 = tv ⬝ᵥ (((latTorusCovMat L m N).submatrix Subtype.val Subtype.val - latDirCovMat L m N hN Ω) *ᵥ tv) := by
        rw [← hS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; simp only [dotProduct, b, sq]
      rw [hcf, Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _), hnorm]; congr 1; ring
    rw [h1, h2, ← Complex.exp_add]; congr 1; simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.ofReal_sub]; ring
  have hRHS : ∫ φ, Complex.exp ((@inner ℝ _ _ (e (Finset.restrict Ω φ)) t : ℝ) * Complex.I) ∂latTorusGFFMeasure L hL m hm N =
      Complex.exp (-((tv ⬝ᵥ ((latTorusCovMat L m N).submatrix Subtype.val Subtype.val *ᵥ tv) : ℝ) : ℂ) / 2) := by
    rw [latTorusGFFMeasure, integral_map (measurable_latTorusField L m N).aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
    let a : ℤ × ℤ → ℝ := fun k => latModeCoeff L m N k * ∑ i : ↥Ω, tv i * latBasis N k i.1
    have hlin : ∀ ω, @inner ℝ _ _ (e (Finset.restrict Ω (latTorusField L m N ω))) t = ∑ k ∈ latFreq2D N, a k * ω k := fun ω => by
      rw [hinner]; unfold latTorusField latFieldCutoff; rw [latCutoffModes_eq_full]
      simp_rw [Finset.restrict_def, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [a]; rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hlin]
    let F : (latFreq2D N → ℝ) → ℂ := fun z => ∏ k : latFreq2D N, Complex.exp (((a k.1 * z k : ℝ) : ℂ) * Complex.I)
    have hrew : (fun ω : GFFSample => Complex.exp (((∑ k ∈ latFreq2D N, a k * ω k : ℝ) : ℂ) * Complex.I)) =
        fun ω => F (Finset.restrict (latFreq2D N) ω) := funext fun ω => by
      dsimp only [F]; rw [← Complex.exp_sum]; congr 1
      rw [← Finset.sum_attach (latFreq2D N), ← Finset.univ_eq_attach]; push_cast; rw [Finset.sum_mul]; rfl
    rw [hrew, ← integral_map (Finset.measurable_restrict (latFreq2D N)).aemeasurable (by fun_prop : Continuous F).aestronglyMeasurable,
      show (gffMeasure 1 zero_lt_one).map (Finset.restrict (latFreq2D N)) =
        Measure.pi fun k : latFreq2D N => gaussianReal 0 (gffModeVar 1 zero_lt_one k.1) from
        Measure.infinitePi_map_restrict (I := latFreq2D N) (μ := fun k => gaussianReal 0 (gffModeVar 1 zero_lt_one k))]
    dsimp only [F]
    rw [integral_fintype_prod_eq_prod (E := fun _ => ℝ) (f := fun (k : ↥(latFreq2D N)) x => Complex.exp (((a k.1 * x : ℝ) : ℂ) * Complex.I)),
      Finset.univ_eq_attach, Finset.prod_attach (latFreq2D N) (fun k => ∫ x, Complex.exp (((a k * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 (gffModeVar 1 zero_lt_one k))]
    have h1k : ∀ k ∈ latFreq2D N, ∫ x, Complex.exp (((a k * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 (gffModeVar 1 zero_lt_one k) =
        Complex.exp (-((a k) ^ 2 * (gffEig 1 k)⁻¹ : ℂ) / 2) := fun k _ => by
      have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := gffModeVar 1 zero_lt_one k) (a k)
      rw [charFun_apply_real] at hcf
      have hv : ((gffModeVar 1 zero_lt_one k : ℝ) : ℂ) = ((gffEig 1 k : ℂ))⁻¹ := by
        change (((gffEig 1 k)⁻¹ : ℝ) : ℂ) = _; exact Complex.ofReal_inv _
      rw [hv] at hcf; simpa [mul_comm, neg_div] using hcf
    rw [Finset.prod_congr rfl h1k, ← Complex.exp_sum]; congr 1; rw [← Finset.sum_div, Finset.sum_neg_distrib]
    have hvar : ∑ k ∈ latFreq2D N, (a k) ^ 2 * (gffEig 1 k)⁻¹ =
        tv ⬝ᵥ ((latTorusCovMat L m N).submatrix Subtype.val Subtype.val *ᵥ tv) := by
      have hsq : ∀ k, (latModeCoeff L m N k) ^ 2 * (gffEig 1 k)⁻¹ = (latTorusEig L m N k)⁻¹ := fun k => by
        unfold latModeCoeff; rw [div_pow, Real.sq_sqrt (gffEig_pos zero_lt_one k).le, Real.sq_sqrt (latTorusEig_pos hL hm N k).le]
        field_simp [(gffEig_pos zero_lt_one k).ne', (latTorusEig_pos hL hm N k).ne']
      calc ∑ k ∈ latFreq2D N, (a k) ^ 2 * (gffEig 1 k)⁻¹
          = ∑ k ∈ latFreq2D N, ∑ i : ↥Ω, ∑ j : ↥Ω, tv i * tv j * ((latTorusEig L m N k)⁻¹ * (latBasis N k i.1 * latBasis N k j.1)) :=
            Finset.sum_congr rfl fun k _ => by
              dsimp only [a]; rw [mul_pow, mul_right_comm, hsq k, sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : ↥Ω, ∑ j : ↥Ω, tv i * tv j * ∑ k ∈ latFreq2D N, (latTorusEig L m N k)⁻¹ * (latBasis N k i.1 * latBasis N k j.1) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        _ = tv ⬝ᵥ ((latTorusCovMat L m N).submatrix Subtype.val Subtype.val *ᵥ tv) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, latTorusCovMat, Matrix.of_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum, sum_latBasis_mul_eq_cos hN Finset.Subset.rfl (fun _ hk => negMod_mem_latFreq2D hk) _
              (fun k => by rw [latTorusEig_negMod hL.ne' m N k]) i.1 j.1, ← latCutoffModes_eq_full]; unfold latCov; ring
    rw [← hvar, Complex.ofReal_sum]; congr 1; congr 1; exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  dsimp only [Function.comp_apply]; rw [hLHS, hRHS]

end

end SymmetryPhysics.QFT2D.Phi42D
